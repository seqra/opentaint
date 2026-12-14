package cmd

import (
	"errors"
	"reflect"
	"testing"
	"time"

	"github.com/seqra/opentaint/internal/models"
	"github.com/seqra/opentaint/internal/output"
)

func TestModelProjectSuggestions(t *testing.T) {
	initStep := func(path string) output.Suggestion {
		return output.Suggestion{
			Description: "To create a model project, run:",
			Command:     "opentaint model init " + path + " --dependency <group:artifact:version>",
		}
	}

	tests := []struct {
		name string
		err  error
		want []output.Suggestion
	}{
		{
			name: "no models",
			err:  &models.ProjectNeededError{Path: ".opentaint/dataflow", Reason: models.NoModels},
			want: []output.Suggestion{initStep(".opentaint/dataflow")},
		},
		{
			name: "plain classes",
			err:  &models.ProjectNeededError{Path: "models/classes", Reason: models.PlainClasses},
			want: []output.Suggestion{initStep("<model-project>")},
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

func TestCheckTimeout(t *testing.T) {
	for timeout, want := range map[time.Duration]string{
		time.Second:            "",
		20 * time.Minute:       "",
		500 * time.Millisecond: "invalid --timeout value `500ms`, use 1s or more",
		0:                      "invalid --timeout value `0s`, use 1s or more",
		-time.Minute:           "invalid --timeout value `-1m`, use 1s or more",
	} {
		got := ""
		if err := checkTimeout(timeout); err != nil {
			got = err.Error()
		}
		if got != want {
			t.Errorf("checkTimeout(%s) = %q, want %q", timeout, got, want)
		}
	}
}
