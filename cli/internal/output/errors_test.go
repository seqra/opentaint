package output

import (
	"bytes"
	"errors"
	"fmt"
	"os"
	"strings"
	"testing"
)

func TestCausesSplitsFmtWrappersOnly(t *testing.T) {
	pathErr := &os.PathError{Op: "open", Path: "report.sarif", Err: errors.New("no such file or directory")}
	err := fmt.Errorf("failed to download analyzer: %w", fmt.Errorf("read checksums: %w", pathErr))

	got := Causes(err)

	want := []string{"failed to download analyzer", "read checksums", "open report.sarif: no such file or directory"}
	if fmt.Sprint(got) != fmt.Sprint(want) {
		t.Fatalf("Causes = %q, want %q", got, want)
	}
}

func TestCausesKeepsAWrapperWithTextAfterTheCause(t *testing.T) {
	err := fmt.Errorf("compile %w (build log: x.log)", errors.New("failed"))
	if got := Causes(err); len(got) != 1 || got[0] != err.Error() {
		t.Fatalf("Causes = %q", got)
	}
}

func TestPrinterErrorPrintsTheCausesUnderTheMessage(t *testing.T) {
	var buf bytes.Buffer
	p := NewWithWriter(&buf)
	_ = p.Configure("never", false)

	p.Error("Failed to load the SARIF report", fmt.Errorf("read: %w", errors.New("line 1\nline 2")))

	want := "Error: Failed to load the SARIF report\n  read\n  line 1\n  line 2\n"
	if buf.String() != want {
		t.Fatalf("output = %q, want %q", buf.String(), want)
	}
}

func TestPrinterErrorErrUsesTheFirstCauseAsTheMessage(t *testing.T) {
	var buf bytes.Buffer
	p := NewWithWriter(&buf)
	_ = p.Configure("never", false)

	p.ErrorErr(fmt.Errorf("invalid filter: %w", errors.New("unknown level")))

	if want := "Error: Invalid filter\n  unknown level\n"; buf.String() != want {
		t.Fatalf("output = %q, want %q", buf.String(), want)
	}
}

func TestPrinterWarnAddsThePrefix(t *testing.T) {
	var buf bytes.Buffer
	p := NewWithWriter(&buf)
	_ = p.Configure("never", false)

	p.Warnf("Replacing %s", "x")

	if want := "Warning: Replacing x\n"; buf.String() != want {
		t.Fatalf("output = %q, want %q", buf.String(), want)
	}
}

func TestConfigureRejectsAnUnknownColorMode(t *testing.T) {
	p := NewWithWriter(&bytes.Buffer{})
	err := p.Configure("sometimes", false)
	if want := "invalid --color value `sometimes`, use auto, always, or never"; err == nil || err.Error() != want {
		t.Fatalf("Configure = %v, want %q", err, want)
	}
}

func TestFailureSuggestionsGoWhereTheErrorIs(t *testing.T) {
	var stdout, stderr bytes.Buffer
	p := newPrinter(&stdout, &stderr)
	p.Error("Failed to run", nil)
	p.FailureSuggestions(Suggestion{Description: "To see the full details, open the log:", Command: "run.log"})

	if stdout.Len() != 0 {
		t.Errorf("stdout = %q, want nothing", stdout.String())
	}
	for _, want := range []string{"Error: Failed to run\n\n", "Suggestions", "run.log"} {
		if !strings.Contains(stderr.String(), want) {
			t.Errorf("stderr lacks %q:\n%s", want, stderr.String())
		}
	}

	p.Suggestions(Suggestion{Description: "To scan, run:", Command: "opentaint scan"})
	if !strings.Contains(stdout.String(), "opentaint scan") {
		t.Errorf("stdout lacks the next step of a success:\n%s", stdout.String())
	}
}
