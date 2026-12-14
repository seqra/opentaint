package cmd

// runDryRun ends a dry run: skippedAction is what the run did not do, and goal is what the same
// command does without --dry-run, as in "To <goal>, run:".
func runDryRun(skippedAction, goal string) {
	out.Printf("Dry run complete. Inputs validated, %s skipped.", skippedAction)
	out.Suggest("To "+goal+", run:", rerun("dry-run"))
}
