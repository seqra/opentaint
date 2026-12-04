package output

import (
	"fmt"
	"io"
	"os"
	"regexp"
	"runtime"
	"strings"
	"sync/atomic"

	"github.com/charmbracelet/colorprofile"
	"golang.org/x/term"
)

// Printer is the central output abstraction. All user-facing output goes
// through a Printer instance. It holds the active theme, the output writer,
// and knows whether it's writing to a TTY.
type Printer struct {
	baseW io.Writer
	// baseErrW receives the errors and the warnings, so that they stay apart from the output
	// that a user redirects or pipes.
	baseErrW io.Writer
	w        io.Writer
	errW     io.Writer
	debugW   io.Writer
	logW     io.Writer
	debug    bool
	theme    *Theme
	isTTY    bool
	quiet    bool
	profile  colorprofile.Profile
	// started reports that the output has begun on any of the writers. A blank line separates
	// parts of the output, so none is printed before the first part. The spinner writes from its
	// own goroutine.
	started atomic.Bool
}

// startTracker forwards to its writer and records that the output has begun.
type startTracker struct {
	io.Writer
	started *atomic.Bool
}

func (t startTracker) Write(b []byte) (int, error) {
	if len(b) > 0 {
		t.started.Store(true)
	}
	return t.Writer.Write(b)
}

// setWriters makes w the writer of the output and errW the writer of the errors and warnings.
func (p *Printer) setWriters(w, errW io.Writer) {
	p.w = p.tracked(w)
	p.errW = p.tracked(errW)
}

// tracked returns w that records that the output has begun.
func (p *Printer) tracked(w io.Writer) io.Writer {
	return startTracker{Writer: w, started: &p.started}
}

var ansiEscapePattern = regexp.MustCompile(`\x1b\[[0-9;?]*[ -/]*[@-~]`)

// New creates a Printer that writes the output to os.Stdout and the errors to os.Stderr.
func New() *Printer {
	return newPrinter(os.Stdout, os.Stderr)
}

// NewWithWriter creates a Printer that writes all of its output, the errors too, to w.
func NewWithWriter(w io.Writer) *Printer {
	return newPrinter(w, w)
}

func newPrinter(w, errW io.Writer) *Printer {
	tty := false
	if f, ok := w.(*os.File); ok {
		tty = term.IsTerminal(int(f.Fd()))
	}
	cw := colorprofile.NewWriter(w, os.Environ())
	p := &Printer{
		baseW:    w,
		baseErrW: errW,
		theme:    DefaultTheme(cw.Profile),
		isTTY:    tty,
		profile:  cw.Profile,
	}
	p.debugW = p.tracked(colorprofile.NewWriter(os.Stderr, os.Environ()))
	p.setWriters(cw, colorprofile.NewWriter(errW, os.Environ()))
	return p
}

// defaultLineWidth is the width of a line of the output when stdout is not a terminal.
// minLineWidth keeps a narrow terminal from cutting lines that are short enough to read.
const (
	defaultLineWidth = 160
	minLineWidth     = 100
)

// lineWidth is the width that a line of the output fits in: the width of the terminal, or
// defaultLineWidth when stdout is not one, and not less than minLineWidth.
func (p *Printer) lineWidth() int {
	width := defaultLineWidth
	if f, ok := p.baseW.(*os.File); ok && p.isTTY {
		if w, _, err := term.GetSize(int(f.Fd())); err == nil && w > 0 {
			width = w
		}
	}
	return max(width, minLineWidth)
}

// Configure sets the color mode, auto, always, or never, and the quiet mode.
func (p *Printer) Configure(colorMode string, quiet bool) error {
	switch strings.ToLower(strings.TrimSpace(colorMode)) {
	case "", "auto":
		cw := colorprofile.NewWriter(p.baseW, os.Environ())
		p.profile = cw.Profile
		p.setWriters(cw, colorprofile.NewWriter(p.baseErrW, os.Environ()))
		p.theme = PlainTheme()
		if p.autoColor() {
			p.theme = DefaultTheme(p.profile)
		}
	case "always":
		p.setProfile(colorprofile.TrueColor)
		p.theme = DefaultTheme(p.profile)
	case "never":
		p.setProfile(colorprofile.NoTTY)
		p.theme = PlainTheme()
	default:
		return fmt.Errorf("invalid --color value `%s`, use auto, always, or never", colorMode)
	}
	p.quiet = quiet
	return nil
}

func (p *Printer) setProfile(profile colorprofile.Profile) {
	p.profile = profile
	p.setWriters(&colorprofile.Writer{Forward: p.baseW, Profile: profile},
		&colorprofile.Writer{Forward: p.baseErrW, Profile: profile})
}

func (p *Printer) autoColor() bool {
	if os.Getenv("NO_COLOR") != "" {
		return false
	}
	if os.Getenv("FORCE_COLOR") != "" {
		return true
	}
	if !p.isTTY {
		return false
	}
	if runtime.GOOS == "windows" {
		if os.Getenv("TERM") == "" && os.Getenv("WT_SESSION") == "" && os.Getenv("ANSICON") == "" {
			return false
		}
	}
	return true
}

// Theme returns the active theme.
func (p *Printer) Theme() *Theme {
	return p.theme
}

// IsInteractive returns true if the output is a TTY.
func (p *Printer) IsInteractive() bool {
	return p.isTTY
}

// SetLogWriter configures an additional writer for plain-text output mirroring.
// Mirrored output has ANSI escapes stripped and is useful for writing user-facing
// section output to log files.
func (p *Printer) SetLogWriter(w io.Writer) {
	p.logW = w
}

// SetDebug enables debug-mode console output: JAR streaming, debug-only
// fields in info sections, and suppression of spinners (which would conflict
// with streamed JAR output).
func (p *Printer) SetDebug(debug bool) {
	p.debug = debug
}

// IsDebug returns true when debug-mode console output is enabled.
func (p *Printer) IsDebug() bool {
	return p.debug
}

// IsInteractiveUI returns true when interactive UI components
// (spinners/progress bars) should be rendered.
func (p *Printer) IsInteractiveUI() bool {
	return p.IsInteractive() && !p.IsDebug() && !p.quiet
}

func (p *Printer) writeMirroredLine(line string) {
	if p.logW == nil {
		return
	}
	line = strings.ReplaceAll(line, "\r", "")
	line = ansiEscapePattern.ReplaceAllString(line, "")
	if !strings.HasSuffix(line, "\n") {
		line += "\n"
	}
	_, _ = io.WriteString(p.logW, line)
}

// Print writes a styled string followed by a newline.
func (p *Printer) Print(a ...any) {
	fmt.Fprintln(p.w, a...) //nolint:errcheck
}

// Printf writes a formatted string followed by a newline.
func (p *Printer) Printf(format string, a ...any) {
	fmt.Fprintf(p.w, format+"\n", a...) //nolint:errcheck
}

// Blank prints an empty line.
func (p *Printer) Blank() {
	if !p.started.Load() {
		return
	}
	fmt.Fprintln(p.w) //nolint:errcheck
}

// InteractiveBlank prints an empty line only when interactive UI
// components are enabled.
func (p *Printer) InteractiveBlank() {
	if p.IsInteractiveUI() {
		p.Blank()
	}
}

// Successf prints a formatted success message.
func (p *Printer) Successf(format string, a ...any) {
	text := fmt.Sprintf(format, a...)
	fmt.Fprintln(p.w, p.theme.Success.Render(text)) //nolint:errcheck
}

// WrapText wraps text to fit within the given column width, preserving
// existing newlines and splitting only on whitespace boundaries.
func WrapText(text string, width int) string {
	if width <= 0 {
		return text
	}
	var out strings.Builder
	for i, paragraph := range strings.Split(text, "\n") {
		if i > 0 {
			out.WriteByte('\n')
		}
		words := strings.Fields(paragraph)
		if len(words) == 0 {
			continue
		}
		lineLen := 0
		for j, word := range words {
			wLen := len([]rune(word))
			if j == 0 {
				out.WriteString(word)
				lineLen = wLen
			} else if lineLen+1+wLen > width {
				out.WriteByte('\n')
				out.WriteString(word)
				lineLen = wLen
			} else {
				out.WriteByte(' ')
				out.WriteString(word)
				lineLen += 1 + wLen
			}
		}
	}
	return out.String()
}
