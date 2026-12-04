package cmd

import (
	"testing"

	"github.com/seqra/opentaint/internal/utils"
)

func TestPruneCategoriesListEveryCategory(t *testing.T) {
	var listed utils.PruneCategory
	for _, c := range pruneCategories {
		listed |= c.category
	}
	if listed != utils.PruneCategoriesAll {
		t.Fatalf("the categories of prune cover %b, want %b", listed, utils.PruneCategoriesAll)
	}
}
