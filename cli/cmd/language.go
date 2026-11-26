package cmd

import (
	"errors"
	"fmt"
	"strings"

	"github.com/seqra/opentaint/internal/language"
	"github.com/seqra/opentaint/internal/testproject"
)

// parseLanguage returns the value of a --language flag. It stops the command on an unknown value.
func parseLanguage(value string) language.Language {
	switch lang := language.Language(strings.ToLower(strings.TrimSpace(value))); lang {
	case language.Java, language.Go:
		return lang
	}
	out.Fatalf("Invalid --language value `%s`, use java or go", value)
	return ""
}

// failUnsupportedLanguage stops the command on a language that it has no case for.
func failUnsupportedLanguage(lang language.Language) {
	out.Fatalf("Unsupported language `%s`", lang)
}

// existingProject reports whether dir holds a project in lang, so that init updates it. It fails
// when dir holds a project in another language: init would mix the two. The kind names the
// project in the error.
func existingProject(dir string, lang language.Language, kind string) (bool, error) {
	other, err := language.DetectProject(dir)
	switch {
	case err != nil:
		return false, err
	case other == "":
		return false, nil
	case other == lang:
		return true, nil
	}
	return false, fmt.Errorf("`%s` is a %s %s", dir, other.Name(), kind)
}

// checkGoDependencies stops the command on a --dependency value that is not a valid
// module@version.
func checkGoDependencies(dependencies []string) {
	for _, dependency := range dependencies {
		err := testproject.CheckGoDependency(dependency)
		if errors.Is(err, testproject.ErrNotModuleVersion) {
			out.Fatalf("Invalid --dependency value `%s`, use module@version", dependency)
		}
		if err != nil {
			out.Fatal(fmt.Sprintf("Invalid --dependency value `%s`", dependency), err)
		}
	}
}
