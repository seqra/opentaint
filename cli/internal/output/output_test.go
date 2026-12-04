package output

import (
	"bytes"
	"errors"
	"regexp"
	"slices"
	"strings"
	"testing"
	"time"
)

func TestTruncated(t *testing.T) {
	items := func(n int) []any {
		var list []any
		for i := range n {
			list = append(list, i)
		}
		return list
	}
	for _, tc := range []struct {
		items, limit int
		want         []any
	}{
		{3, 0, []any{0, 1, 2}},
		{3, 3, []any{0, 1, 2}},
		{3, 2, []any{0, 1, 2}},
		{4, 2, []any{0, 1, "... and 2 more"}},
	} {
		if got := Truncated(items(tc.items), tc.limit); !slices.Equal(got, tc.want) {
			t.Errorf("Truncated(%d items, %d) = %v, want %v", tc.items, tc.limit, got, tc.want)
		}
	}
}

func TestPrinterPrint(t *testing.T) {
	var buf bytes.Buffer
	p := NewWithWriter(&buf)
	p.Print("hello world")

	got := buf.String()
	if !strings.Contains(got, "hello world") {
		t.Errorf("expected output to contain 'hello world', got %q", got)
	}
}

func TestPrinterPrintf(t *testing.T) {
	var buf bytes.Buffer
	p := NewWithWriter(&buf)
	p.Printf("hello %s", "world")

	got := buf.String()
	if !strings.Contains(got, "hello world") {
		t.Errorf("expected output to contain 'hello world', got %q", got)
	}
}

func TestPrinterQuietDoesNotSuppressTextOutput(t *testing.T) {
	var buf bytes.Buffer
	p := NewWithWriter(&buf)
	_ = p.Configure("never", true)

	p.Print("hello")
	p.Printf("value %d", 42)
	p.Warn("warning message")

	got := buf.String()
	if !strings.Contains(got, "hello") {
		t.Errorf("expected Print output in quiet mode, got %q", got)
	}
	if !strings.Contains(got, "value 42") {
		t.Errorf("expected Printf output in quiet mode, got %q", got)
	}
	if !strings.Contains(got, "warning message") {
		t.Errorf("expected Warn output in quiet mode, got %q", got)
	}
}

func TestPrinterErrorNotSuppressedByQuiet(t *testing.T) {
	var buf bytes.Buffer
	p := NewWithWriter(&buf)
	_ = p.Configure("never", true)

	p.Error("fatal problem", nil)

	got := buf.String()
	if !strings.Contains(got, "fatal problem") {
		t.Errorf("expected error output even in quiet mode, got %q", got)
	}
}

func TestSectionRender(t *testing.T) {
	var buf bytes.Buffer
	p := NewWithWriter(&buf)
	_ = p.Configure("never", false)

	p.Section("Test Section").
		Field("Key1", "Value1").
		Field("Key2", "Value2").
		Render()

	got := buf.String()
	if !strings.Contains(got, "Test Section") {
		t.Errorf("expected section title in output, got %q", got)
	}
	if !strings.Contains(got, "Key1") || !strings.Contains(got, "Value1") {
		t.Errorf("expected field Key1: Value1 in output, got %q", got)
	}
	if !strings.Contains(got, "Key2") || !strings.Contains(got, "Value2") {
		t.Errorf("expected field Key2: Value2 in output, got %q", got)
	}
}

func TestSectionWithGroup(t *testing.T) {
	var buf bytes.Buffer
	p := NewWithWriter(&buf)
	_ = p.Configure("never", false)

	p.Section("Grouped").
		Group("Items",
			"Alpha",
			"Beta",
		).
		Render()

	got := buf.String()
	if !strings.Contains(got, "Items") {
		t.Errorf("expected group name 'Items' in output, got %q", got)
	}
	if !strings.Contains(got, "Alpha") || !strings.Contains(got, "Beta") {
		t.Errorf("expected group children in output, got %q", got)
	}
}

func TestSectionFieldNodeRendersValueAsLeaf(t *testing.T) {
	var buf bytes.Buffer
	p := NewWithWriter(&buf)
	_ = p.Configure("never", false)

	p.Section("Paths").
		FieldNode("Project", "/home/me/projects/hertzbeat").
		Render()

	got := buf.String()
	if !strings.Contains(got, "Project") {
		t.Errorf("expected 'Project' parent node, got %q", got)
	}
	if !strings.Contains(got, "/home/me/projects/hertzbeat") {
		t.Errorf("expected path value in output, got %q", got)
	}
	keyLine := -1
	valLine := -1
	for i, line := range strings.Split(got, "\n") {
		if strings.Contains(line, "Project") {
			keyLine = i
		}
		if strings.Contains(line, "/home/me/projects/hertzbeat") {
			valLine = i
		}
	}
	if keyLine == -1 || valLine == -1 || valLine != keyLine+1 {
		t.Errorf("expected path on the line directly below 'Project', got key=%d val=%d in %q", keyLine, valLine, got)
	}
}

func TestSectionMirroredToLogWriter(t *testing.T) {
	var buf bytes.Buffer
	var logBuf bytes.Buffer
	p := NewWithWriter(&buf)
	_ = p.Configure("always", false)
	p.SetLogWriter(&logBuf)

	p.Section("Mirrored Section").
		StyledText("colored text", p.Theme().Success).
		Field("Key", "Value").
		Render()

	logged := logBuf.String()
	if !strings.Contains(logged, "Mirrored Section") {
		t.Errorf("expected mirrored section title in log output, got %q", logged)
	}
	if !strings.Contains(logged, "Key") || !strings.Contains(logged, "Value") {
		t.Errorf("expected mirrored field in log output, got %q", logged)
	}
	if regexp.MustCompile(`\x1b\[[0-9;?]*[ -/]*[@-~]`).MatchString(logged) {
		t.Errorf("expected mirrored log output without ANSI escapes, got %q", logged)
	}
}

func TestSectionQuietStillRenders(t *testing.T) {
	var buf bytes.Buffer
	p := NewWithWriter(&buf)
	_ = p.Configure("never", true)

	p.Section("Should Appear").
		Field("Key", "Value").
		Render()

	got := buf.String()
	if !strings.Contains(got, "Should Appear") {
		t.Errorf("expected section output in quiet mode, got %q", got)
	}
}

func TestFormatDuration(t *testing.T) {
	tests := []struct {
		seconds  int
		expected string
	}{
		{0, "0s"},
		{5, "5s"},
		{65, "1m 5s"},
		{3665, "1h 1m 5s"},
	}

	for _, tt := range tests {
		d := time.Duration(tt.seconds) * time.Second
		got := formatDuration(d)
		if got != tt.expected {
			t.Errorf("formatDuration(%ds) = %q, want %q", tt.seconds, got, tt.expected)
		}
	}
}

func TestFormatSize(t *testing.T) {
	tests := []struct {
		bytes    int64
		expected string
	}{
		{0, "0 B"},
		{500, "500 B"},
		{1024, "1.0 KB"},
		{1536, "1.5 KB"},
		{1048576, "1.0 MB"},
		{1073741824, "1.0 GB"},
	}

	for _, tt := range tests {
		got := FormatSize(tt.bytes)
		if got != tt.expected {
			t.Errorf("FormatSize(%d) = %q, want %q", tt.bytes, got, tt.expected)
		}
	}
}

func TestSuggest(t *testing.T) {
	var buf bytes.Buffer
	p := NewWithWriter(&buf)
	_ = p.Configure("never", false)

	p.Suggest("Try this approach", "opentaint scan --output result.sarif /project")

	got := buf.String()
	if !strings.Contains(got, "Suggestions") {
		t.Errorf("expected 'Suggestions' header in output, got %q", got)
	}
	if !strings.Contains(got, "Try this approach") {
		t.Errorf("expected suggestion description in output, got %q", got)
	}
	if !strings.Contains(got, "opentaint scan") {
		t.Errorf("expected command in output, got %q", got)
	}
}

func TestSuggestQuietSeparatesWithBlankLine(t *testing.T) {
	var buf bytes.Buffer
	p := NewWithWriter(&buf)
	_ = p.Configure("never", true)

	p.Print("Scan completed")
	p.Suggest("Try this approach", "opentaint scan --output result.sarif /project")

	got := buf.String()
	if !strings.HasPrefix(got, "Scan completed\n\n") {
		t.Errorf("expected a blank line before the suggestions in quiet mode, got %q", got)
	}
}

func TestBlankBeforeAnyOutputIsSkipped(t *testing.T) {
	var buf bytes.Buffer
	p := NewWithWriter(&buf)
	_ = p.Configure("never", false)

	p.Blank()
	p.Print("first")
	p.Blank()
	if got, want := buf.String(), "first\n\n"; got != want {
		t.Errorf("got %q, want %q", got, want)
	}
}

func TestSuggestionsRendersMultipleItemsInOneSection(t *testing.T) {
	var buf bytes.Buffer
	p := NewWithWriter(&buf)
	_ = p.Configure("never", false)

	p.Suggestions(
		Suggestion{Description: "First hint", Command: "opentaint scan ."},
		Suggestion{Description: "To see the full details, open the log:", Command: "/tmp/run.log"},
	)

	got := buf.String()
	if n := strings.Count(got, "Suggestions"); n != 1 {
		t.Errorf("expected exactly one 'Suggestions' header, got %d in %q", n, got)
	}
	for _, want := range []string{"First hint", "opentaint scan .", "To see the full details, open the log:", "/tmp/run.log"} {
		if !strings.Contains(got, want) {
			t.Errorf("expected output to contain %q, got %q", want, got)
		}
	}
}

func TestSuggestionsDescriptionOnly(t *testing.T) {
	var buf bytes.Buffer
	p := NewWithWriter(&buf)
	_ = p.Configure("never", false)

	p.Suggestions(Suggestion{Description: "Just a note"})

	got := buf.String()
	if !strings.Contains(got, "Just a note") {
		t.Errorf("expected description in output, got %q", got)
	}
}

func TestSuggestionsEmptyRendersNothing(t *testing.T) {
	var buf bytes.Buffer
	p := NewWithWriter(&buf)
	_ = p.Configure("never", false)

	p.Suggestions()

	if buf.String() != "" {
		t.Errorf("expected no output for empty suggestions, got %q", buf.String())
	}
}

func TestInteractiveBlank(t *testing.T) {
	var buf bytes.Buffer
	p := NewWithWriter(&buf)
	_ = p.Configure("never", false)

	p.InteractiveBlank()
	if buf.String() != "" {
		t.Errorf("expected no output for non-interactive UI, got %q", buf.String())
	}

	p.isTTY = true
	p.Print("first")
	p.InteractiveBlank()
	if buf.String() != "first\n\n" {
		t.Errorf("expected single blank line for interactive UI, got %q", buf.String())
	}
}

func TestFileLinkNonTTY(t *testing.T) {
	var buf bytes.Buffer
	p := NewWithWriter(&buf) // non-TTY since it's a buffer
	got := p.FileLink("/project", "src/Main.java", "Main.java", 42)
	if got != "Main.java:42" {
		t.Errorf("expected plain text link for non-TTY, got %q", got)
	}
}

func TestIsInteractiveUIDisabledOnDebug(t *testing.T) {
	var buf bytes.Buffer
	p := NewWithWriter(&buf)
	_ = p.Configure("never", false)
	p.isTTY = true
	p.SetDebug(true)

	if p.IsInteractiveUI() {
		t.Fatal("expected interactive UI to be disabled when debug is enabled")
	}
}

func TestIsInteractiveUIEnabledByDefault(t *testing.T) {
	var buf bytes.Buffer
	p := NewWithWriter(&buf)
	_ = p.Configure("never", false)
	p.isTTY = true
	p.SetDebug(false)

	if !p.IsInteractiveUI() {
		t.Fatal("expected interactive UI to be enabled in default (non-debug) mode")
	}
}

func TestStepWithoutTerminal(t *testing.T) {
	var buf bytes.Buffer
	p := NewWithWriter(&buf)
	_ = p.Configure("never", false)
	p.Print("header")

	step := p.NewStep("Compiling model projects")
	step.Start()
	step.Start()
	step.Finish(nil)
	if got, want := buf.String(), "header\n"; got != want {
		t.Errorf("a finished step without a terminal printed %q, want %q", got, want)
	}

	p.NewStep("Compiling model projects").Finish(errors.New("failed"))
	if got, want := buf.String(), "header\n\n"; got != want {
		t.Errorf("a failed step printed %q, want a blank line before the error: %q", got, want)
	}
}

func TestTrimTrailingSpacesKeepsColorCodes(t *testing.T) {
	for in, want := range map[string]string{
		"│  ":                        "│",
		"\x1b[2m│  \x1b[m":           "\x1b[2m│\x1b[m",
		"\x1b[2m├─ \x1b[mKey: value": "\x1b[2m├─ \x1b[mKey: value",
		"value":                      "value",
	} {
		if got := trimTrailingSpaces(in); got != want {
			t.Errorf("trimTrailingSpaces(%q) = %q, want %q", in, got, want)
		}
	}
}

func TestJoinOr(t *testing.T) {
	for _, tc := range []struct {
		items []string
		want  string
	}{
		{nil, ""},
		{[]string{"a"}, "a"},
		{[]string{"a", "b"}, "a or b"},
		{[]string{"a", "b", "c"}, "a, b, or c"},
	} {
		if got := JoinOr(tc.items); got != tc.want {
			t.Errorf("JoinOr(%v) = %q, want %q", tc.items, got, tc.want)
		}
	}
}
