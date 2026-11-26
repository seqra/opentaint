package load_trace

import "testing"

func TestPassThroughModelErrorText(t *testing.T) {
	tests := []struct {
		name string
		err  PassThroughModelError
		want string
	}{
		{
			name: "YAML syntax",
			err: PassThroughModelError{
				Message: "while parsing a flow node\n at line 3, column 3:\n      - {function: \n      ^\nexpected the node content, but found '-'\n at line 3, column 3:\n      - {function: \n      ^",
				Line:    3, Column: 3, Path: "passThrough",
			},
			want: "while parsing a flow node: expected the node content, but found '-' (passThrough, line 3, column 3)",
		},
		{
			name: "no place",
			err:  PassThroughModelError{Message: "Unexpected position: foo"},
			want: "Unexpected position: foo",
		},
	}
	for _, tc := range tests {
		t.Run(tc.name, func(t *testing.T) {
			if got := tc.err.text(); got != tc.want {
				t.Errorf("text() = %q, want %q", got, tc.want)
			}
		})
	}
}

func TestPassThroughLoadReportTotal(t *testing.T) {
	report := &PassThroughLoadReport{Files: []PassThroughModelFile{
		{Path: "/m/a.yaml", Language: "java", Models: 3},
		{Path: "/m/b.yaml", Language: "java", Models: 1, Warnings: []string{"sections other than passThrough are ignored: sink"}},
		{Path: "/m/c.yaml", Error: &PassThroughModelError{Message: "does not exist"}},
		{Path: "/m/d.yaml", Language: "go"},
	}}
	if got, want := report.total(), "4 models loaded, 1 file skipped, 1 warning"; got != want {
		t.Errorf("total() = %q, want %q", got, want)
	}
	if !report.HasIssues() {
		t.Error("HasIssues() = false, want true")
	}
	clean := &PassThroughLoadReport{Files: report.Files[:1]}
	if clean.HasIssues() {
		t.Error("HasIssues() = true for a clean report")
	}
	if got, want := clean.total(), "3 models loaded"; got != want {
		t.Errorf("total() = %q, want %q", got, want)
	}
}
