package utils

import (
	"fmt"
	"os"
)

// RemoveIfExists removes a previous output file. os.Remove alone would
// also delete an empty directory passed as the output path.
func RemoveIfExists(path string) error {
	info, err := os.Lstat(path)
	if err == nil {
		if info.IsDir() {
			return fmt.Errorf("`%s` is a directory", path)
		}
		err = os.Remove(path)
	}
	if os.IsNotExist(err) {
		return nil
	}
	return err
}
