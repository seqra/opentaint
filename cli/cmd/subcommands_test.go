package cmd

import (
	"errors"
	"strings"
	"testing"

	"github.com/spf13/cobra"
)

func TestUnknownSubcommand(t *testing.T) {
	requireKnownSubcommands(rootCmd)
	for _, tc := range []struct {
		args            []string
		wantError       string
		wantSuggestions []string
	}{
		{[]string{"test", "nonexistent"}, "unknown command `nonexistent` for `opentaint test`", nil},
		{[]string{"test", "rul"}, "unknown command `rul` for `opentaint test`", []string{"`opentaint test rule`"}},
		{[]string{"scna"}, "unknown command `scna` for `opentaint`", []string{"`opentaint scan`"}},
		{[]string{"test", "rule", "ini"}, "unknown command `ini` for `opentaint test rule`", []string{"`opentaint test rule init`"}},
	} {
		t.Run(strings.Join(tc.args, " "), func(t *testing.T) {
			cmd, rest, err := rootCmd.Find(tc.args)
			if err != nil {
				t.Fatalf("Find: %v", err)
			}
			err = cmd.ValidateArgs(rest)
			var unknown *unknownCommandError
			if !errors.As(err, &unknown) {
				t.Fatalf("error = %v, want an unknown command", err)
			}
			if err.Error() != tc.wantError {
				t.Errorf("error = %q, want %q", err, tc.wantError)
			}
			if got := unknown.suggestions(); strings.Join(got, ",") != strings.Join(tc.wantSuggestions, ",") {
				t.Errorf("suggestions = %v, want %v", got, tc.wantSuggestions)
			}
		})
	}
}

// A group run with no subcommand shows its help, so it must be runnable for cobra to check
// its arguments.
func TestCommandGroupsCheckTheirSubcommand(t *testing.T) {
	requireKnownSubcommands(rootCmd)
	var visit func(cmd *cobra.Command)
	visit = func(cmd *cobra.Command) {
		if cmd.HasSubCommands() && (!cmd.Runnable() || cmd.Args == nil) {
			t.Errorf("%s does not check its subcommand", cmd.CommandPath())
		}
		for _, sub := range cmd.Commands() {
			visit(sub)
		}
	}
	visit(rootCmd)
}

// A command that runs without a subcommand takes arguments of its own, so its usage shows them.
func TestUsageOfACommandThatAlsoHasSubcommands(t *testing.T) {
	requireKnownSubcommands(rootCmd)
	for _, tc := range []struct {
		cmd      *cobra.Command
		wantOwn  bool
		wantLine string
	}{
		{compileCmd, true, "  opentaint compile <source-path> [flags]\n  opentaint compile <command>\n"},
		{testCmd, false, "Usage:\n  opentaint test <command>\n"},
		{rootCmd, false, "Usage:\n  opentaint <command>\n"},
	} {
		if got := runsAlone(tc.cmd); got != tc.wantOwn {
			t.Errorf("runsAlone(%s) = %v, want %v", tc.cmd.CommandPath(), got, tc.wantOwn)
		}
		if usage := tc.cmd.UsageString(); !strings.Contains(usage, tc.wantLine) {
			t.Errorf("usage of %s lacks %q:\n%s", tc.cmd.CommandPath(), tc.wantLine, usage)
		}
	}
}

func TestHelpOfAnUnknownCommandFails(t *testing.T) {
	requireKnownSubcommands(rootCmd)
	requireKnownHelpTopic(rootCmd)
	help, _, err := rootCmd.Find([]string{"help"})
	if err != nil {
		t.Fatalf("Find: %v", err)
	}
	for args, want := range map[string]string{
		"scna":     "unknown command `scna` for `opentaint`",
		"test rul": "unknown command `rul` for `opentaint test`",
	} {
		err := help.RunE(help, strings.Fields(args))
		var unknown *unknownCommandError
		if !errors.As(err, &unknown) || err.Error() != want {
			t.Errorf("help %s: error = %v, want %q", args, err, want)
		}
	}
}
