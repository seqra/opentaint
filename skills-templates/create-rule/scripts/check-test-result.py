# /// script
# requires-python = ">=3.9"
# ///
"""Exit 0 for a passing suite, 1 for failed samples, 2 for missing or invalid results."""
import json
import sys
from pathlib import Path

FAILURES = ["falseNegative", "falsePositive", "skipped", "disabled"]


def sample_name(sample):
    if isinstance(sample, dict):
        return sample.get("methodName") or sample.get("function") or sample.get("className") or str(sample)
    return str(sample)


def count(samples):
    if isinstance(samples, list):
        return len(samples)
    if type(samples) is int and samples >= 0:
        return samples
    raise ValueError("expected a sample list or non-negative count")


def resolve(arg):
    if arg.endswith("test-result.json"):
        return Path(arg)
    return Path(".opentaint/test-results") / arg / "test-result.json"


def main():
    if len(sys.argv) != 2:
        print("usage: check-test-result.py <unit>/<side> | <batch> | <path-to-test-result.json>")
        return 2
    p = resolve(sys.argv[1])
    if not p.is_file():
        print(f"no test-result.json at {p}")
        return 2
    try:
        doc = json.loads(p.read_text(encoding="utf-8"))
        if not isinstance(doc, dict):
            raise ValueError("expected a JSON object")
        passed = count(doc.get("success", []))
        failures = {key: count(doc.get(key, [])) for key in FAILURES}
    except (OSError, ValueError) as e:
        print(f"cannot parse {p}: {e}")
        return 2

    failed = sum(failures.values())
    total = passed + failed
    if not total:
        print(f"{p}: no test samples")
        return 2

    print(f"{p}: {passed}/{total} passing"
          + (f", {failed} FAILING" if failed else " — all pass"))
    for key, n in failures.items():
        if n:
            print(f"\n{key} ({n}):")
            if isinstance(doc[key], list):
                for sample in doc[key]:
                    print(f"  {sample_name(sample)}")
    if not failed:
        print("\nnext: all samples pass — record tests_passing and return")
        return 0
    return 1


if __name__ == "__main__":
    sys.exit(main())
