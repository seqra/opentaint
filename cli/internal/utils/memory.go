package utils

import (
	"errors"
	"regexp"
	"strconv"
	"strings"
)

var memoryPattern = regexp.MustCompile(`^(\d+)([kmgKMG]?)$`)

// SplitMemoryValue splits a memory size such as 8G into its number and its unit: k, m, or g in
// either case, or "" for bytes.
func SplitMemoryValue(memory string) (int64, string, error) {
	if memory == "" {
		return 0, "", errors.New("memory value cannot be empty")
	}
	matches := memoryPattern.FindStringSubmatch(memory)
	if matches == nil {
		return 0, "", errors.New("invalid memory format, expected format like 1024m, 81920k, 8G, or 83886080")
	}
	value, err := strconv.ParseInt(matches[1], 10, 64)
	if err != nil {
		return 0, "", err
	}
	return value, matches[2], nil
}

// ParseMemoryValue returns the -Xmx option of Java for a memory size such as 8G.
func ParseMemoryValue(memory string) (string, error) {
	value, unit, err := SplitMemoryValue(memory)
	if err != nil {
		return "", err
	}
	return "-Xmx" + strconv.FormatInt(value, 10) + strings.ToLower(unit), nil
}
