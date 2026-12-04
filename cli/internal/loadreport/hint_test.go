package loadreport

import "testing"

func TestHint(t *testing.T) {
	severities := []string{"CRITICAL", "ERROR", "HIGH", "INFO", "LOW", "MEDIUM", "NOTE", "WARNING"}
	ruleKeys := []string{
		"id", "join", "languages", "message", "metadata", "mode", "options", "pattern", "pattern-either",
		"pattern-propagators", "pattern-regex", "pattern-sanitizers", "pattern-sinks", "pattern-sources", "patterns",
		"severity", "tags",
	}
	patternsKeys := []string{
		"focus-metavariable", "metavariable-comparison", "metavariable-pattern", "metavariable-regex", "pattern",
		"pattern-either", "pattern-inside", "pattern-not", "pattern-not-inside", "pattern-not-regex", "pattern-regex",
		"patterns",
	}
	for _, tc := range []struct {
		name  string
		valid []string
		want  string
	}{
		{"focus-metavarible", patternsKeys, "did you mean `focus-metavariable`?"},
		{"EROR", severities, "did you mean `ERROR`?"},
		{"WARN", severities, "did you mean `WARNING`?"},
		{"cpoy", []string{"condition", "copy", "function", "signature"}, "did you mean `copy`?"},
		{
			"java/security/sqli.yaml:sql-injection-jbdc",
			[]string{"java/security/sqli.yaml:sql-injection-jdbc", "java/security/xss.yaml:xss-servlet-writer"},
			"did you mean `java/security/sqli.yaml:sql-injection-jdbc`?",
		},
		{"java/refs.yaml:tant", []string{"java/refs.yaml:join", "java/taint.yaml:taint"}, "did you mean `java/taint.yaml:taint`?"},
		{"bar", []string{"bat", "baz", "foo"}, "did you mean `bat` or `baz`?"},
		{"sql-injection", []string{"java.security.sql-injection", "java.security.xss"}, "did you mean `java.security.sql-injection`?"},
		{
			"sql-injection",
			[]string{"java/security/sqli.yaml:sql-injection", "java/security/xss.yaml:xss"},
			"did you mean `java/security/sqli.yaml:sql-injection`?",
		},
		{"java/security/sqli.yaml", []string{"java/security/sqli.yaml:jdbc", "java/security/sqli.yaml:jpa"}, "did you mean `java/security/sqli.yaml:jdbc` or `java/security/sqli.yaml:jpa`?"},
		{"java", []string{"java.a", "java.b", "java.c", "java.d"}, "use java.a, java.b, java.c, or java.d"},
		{"java", []string{"java.a", "java.b", "java.c", "java.d", "java.e", "java.f", "java.g", "java.h", "java.i"}, ""},
		{"", []string{"from", "taintKind", "to"}, "use from, taintKind, or to"},
		{"foo", []string{"from", "taintKind", "to"}, "use from, taintKind, or to"},
		{"BLOCKER", severities, "use CRITICAL, ERROR, HIGH, INFO, LOW, MEDIUM, NOTE, or WARNING"},
		{"confidence", ruleKeys, ""},
	} {
		if got := (UnknownName{tc.name, tc.valid}).hint(); got != tc.want {
			t.Errorf("hint of %q = %q, want %q", tc.name, got, tc.want)
		}
	}
}
