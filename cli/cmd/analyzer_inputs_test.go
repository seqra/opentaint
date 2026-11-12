package cmd

import (
	"errors"
	"reflect"
	"testing"

	"github.com/seqra/opentaint/internal/models"
	"github.com/seqra/opentaint/internal/output"
)

func TestModelProjectSuggestions(t *testing.T) {
	tests := []struct {
		name string
		err  error
		want []output.Suggestion
	}{
		{
			name: "no models",
			err:  &models.ProjectNeededError{Path: ".opentaint/dataflow", Reason: models.NoModels},
			want: []output.Suggestion{{
				Description: "To create a model project, run:",
				Command:     "opentaint model init .opentaint/dataflow --language <language> --dependency <library>",
			}},
		},
		{
			name: "plain classes",
			err:  &models.ProjectNeededError{Path: "models/classes", Reason: models.PlainClasses},
			want: []output.Suggestion{{
				Description: "To create a model project, run:",
				Command:     "opentaint model init <model-project> --language java --dependency <group:artifact:version>",
			}},
		},
		{
			name: "other error",
			err:  errors.New("`models` does not exist"),
			want: nil,
		},
	}
	for _, tc := range tests {
		t.Run(tc.name, func(t *testing.T) {
			if got := modelProjectSuggestions(tc.err); !reflect.DeepEqual(got, tc.want) {
				t.Errorf("modelProjectSuggestions() = %v, want %v", got, tc.want)
			}
		})
	}
}
