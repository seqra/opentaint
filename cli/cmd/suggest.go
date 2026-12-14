package cmd

import (
	"fmt"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"time"

	"github.com/seqra/opentaint/internal/analyzer"
	"github.com/seqra/opentaint/internal/globals"
	"github.com/seqra/opentaint/internal/loadreport"
	"github.com/seqra/opentaint/internal/output"
	"github.com/seqra/opentaint/internal/utils"
	"github.com/spf13/cobra"
)

const (
	maxRetryMemory  = 16
	maxRetryTimeout = 15 * time.Minute
)

// analyzerFailureSuggestions returns the next steps after a failed analyzer run: the log of the
// run, the analyzer log, and a retry with more memory or time, each when it helps.
func analyzerFailureSuggestions(failure *analyzer.Error, analyzerLog string, timeout time.Duration, maxMemory string) []output.Suggestion {
	var suggestions []output.Suggestion
	if logFile, ok := analyzerLogSuggestion(failure, analyzerLog); ok {
		suggestions = append(suggestions, logFile)
	}
	if retry, ok := retrySuggestion(failure.ExitCode, timeout, maxMemory); ok {
		suggestions = append(suggestions, retry)
	}
	return withLogSuggestion(suggestions...)
}

func retrySuggestion(exitCode int, timeout time.Duration, maxMemory string) (output.Suggestion, bool) {
	switch exitCode {
	case analyzer.ExitOOM:
		next, ok := doubledMemory(maxMemory)
		if !ok {
			return output.Suggestion{}, false
		}
		return output.Suggestion{
			Description: "To retry with more memory, run:",
			Command:     rerun("max-memory", "--max-memory", next),
		}, true
	case analyzer.ExitTimeout:
		// Past the default timeout, a longer one rarely helps: suggest it with no command.
		if timeout >= maxRetryTimeout {
			return output.Suggestion{Description: "To give the analysis more time, use a longer --timeout"}, true
		}
		next := timeout * 2
		if next <= timeout || next > maxRetryTimeout {
			next = maxRetryTimeout
		}
		return output.Suggestion{
			Description: "To retry with a longer timeout, run:",
			Command:     rerun("timeout", "--timeout", utils.ShortDuration(next)),
		}, true
	}
	return output.Suggestion{}, false
}

// joinUserPath joins elems to a path that the user wrote, and keeps its ./ prefix, so that the
// path in a next step looks like the one that the user wrote.
func joinUserPath(base string, elems ...string) string {
	joined := filepath.Join(append([]string{base}, elems...)...)
	if strings.HasPrefix(base, "./") && !filepath.IsAbs(joined) && !strings.HasPrefix(joined, "../") {
		joined = "./" + joined
	}
	return joined
}

// rerun returns the command line of this run for a next step: without the flag drop and its
// value, and with add at the end. A renamed command or flag is named by its new name.
// Omit the GitHub token because suggestions also go to the log.
func rerun(drop string, add ...string) string {
	cmd, rest, _ := rootCmd.Find(os.Args[1:])
	names := []string{"--" + drop}
	takesValue := false
	if flag := cmd.Flags().Lookup(drop); flag != nil {
		takesValue = flag.NoOptDefVal == ""
		if flag.Shorthand != "" {
			names = append(names, "-"+flag.Shorthand)
		}
	}
	words := []string{"opentaint"}
	args := os.Args[1:]
	if newPath := cmd.Annotations[renamedTo]; newPath != "" {
		words = strings.Fields(newPath)
		args = rest
	}
	for i := 0; i < len(args); i++ {
		name, _, hasValue := strings.Cut(args[i], "=")
		token := name == "--github-token"
		if token || slices.Contains(names, name) {
			if (token || takesValue) && !hasValue {
				i++
			}
			continue
		}
		words = append(words, utils.ShellQuote(currentFlagArg(cmd, args[i])))
	}
	for _, arg := range add {
		words = append(words, utils.ShellQuote(arg))
	}
	return strings.Join(words, " ")
}

// confirm asks the user before a change and reports whether to make it. When the user declines,
// it prints cancelled. Without a terminal there is nobody to ask: it warns that the command
// skipped the change, and gives the run with --yes as the step to goal.
func confirm(prompt, change, goal, cancelled string) bool {
	if !out.IsInteractive() {
		out.Blank()
		out.Warn("Skipped "+change, "there is no terminal to confirm on")
		out.Suggest(goal, rerun("yes", "--yes"))
		return false
	}
	if !out.Confirm(prompt, false) {
		out.Print(cancelled)
		return false
	}
	return true
}

// currentFlagArg returns arg, --name or --name=value, with the new name of a renamed flag.
func currentFlagArg(cmd *cobra.Command, arg string) string {
	name, value, hasValue := strings.Cut(arg, "=")
	if !strings.HasPrefix(name, "--") {
		return arg
	}
	flag := cmd.Flags().Lookup(strings.TrimPrefix(name, "--"))
	if flag == nil || len(flag.Annotations[renamedTo]) == 0 {
		return arg
	}
	arg = "--" + flag.Annotations[renamedTo][0]
	if hasValue {
		arg += "=" + value
	}
	return arg
}

// doubledMemory returns twice maxMemory, up to maxRetryMemory GiB, for a retry after the analyzer
// ran out of memory. It returns false when maxMemory is at that limit already.
func doubledMemory(maxMemory string) (string, bool) {
	limit := fmt.Sprintf("%dG", maxRetryMemory)
	n, unit, err := utils.SplitMemoryValue(maxMemory)
	if err != nil || n <= 0 {
		return limit, true
	}
	gib := n >> map[string]int{"g": 0, "m": 10, "k": 20, "": 30}[strings.ToLower(unit)]
	switch {
	case gib >= maxRetryMemory:
		return "", false
	case 2*gib >= maxRetryMemory:
		return limit, true
	}
	return fmt.Sprintf("%d%s", 2*n, unit), true
}

// analyzerLogSuggestion points at the analyzer log after an unhandled analyzer exception
// (exit code 252), whose details are only in that log. The second result is false for other
// outcomes, and when the run has its own log file, which already holds the analyzer output.
func analyzerLogSuggestion(fail *analyzer.Error, logsFile string) (output.Suggestion, bool) {
	if fail == nil || fail.ExitCode != analyzer.ExitException || logsFile == "" || globals.LogPath != "" {
		return output.Suggestion{}, false
	}
	return output.Suggestion{
		Description: "To see the analyzer exception, open the analyzer log:",
		Command:     logsFile,
	}, true
}

// withLogSuggestion puts the log file of the run before suggestions. A failure points at the log
// file whenever the run wrote one: fail and the failed analyzer runs add it here. out.Fatal adds
// none, for the errors that a log does not explain, such as a wrong flag value.
func withLogSuggestion(suggestions ...output.Suggestion) []output.Suggestion {
	if globals.LogPath == "" {
		return suggestions
	}
	logFile := output.Suggestion{Description: "To see the full details, open the log:", Command: globals.LogPath}
	return append([]output.Suggestion{logFile}, suggestions...)
}

// stoppedRunSuggestions returns the next steps after an error of the rule loading stopped the
// run: the log of the run, and the rule load report when the output shows its problems, whose
// causes it cuts.
func stoppedRunSuggestions(report *loadreport.RuleLoadReport, reportPath string) []output.Suggestion {
	var suggestions []output.Suggestion
	if report.HasProblems() {
		suggestions = append(suggestions, output.Suggestion{
			Description: "To see the full text of the problems, open the rule load report:",
			Command:     reportPath,
		})
	}
	return withLogSuggestion(suggestions...)
}

// fail prints the error with its causes from err, which may be nil, and the next steps, and exits
// with code 1.
func fail(message string, err error, suggestions ...output.Suggestion) {
	out.Error(message, err)
	out.FailureSuggestions(withLogSuggestion(suggestions...)...)
	os.Exit(1)
}
