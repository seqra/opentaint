# /// script
# requires-python = ">=3.9"
# ///
"""
Summarize an OpenTaint test-result.json so the agent never parses it by hand.
Prints pass/fail counts and names every failing sample by verdict.
Exit 0 when all samples pass, 1 when any fail, 2 on a bad/missing file.
Works for both `test rule run` and `test model run` outputs (same shape).
"""
import json
import sys
from pathlib import Path

BUCKETS = ["success", "falseNegative", "falsePositive", "skipped", "disabled"]


def one(x):
    # a Java sample entry is {className, methodName, ...}, a Go one {function, ...}; the method or
    # function name identifies it — the rule is already clear from the batch/unit being tested
    if isinstance(x, dict):
        return x.get("methodName") or x.get("function") or x.get("className") or str(x)
    return str(x)


def names(v):
    # a bucket may be a list of sample entries or a bare count; normalize to a printable list
    if isinstance(v, list):
        return len(v), [one(x) for x in v]
    if type(v) is int and v >= 0:
        return v, [f"<{v} sample(s)>"] if v else []
    raise ValueError("expected a sample list or non-negative count")


def resolve(arg):
    # accept either a full path to a test-result.json or a shorthand id under
    # .opentaint/test-results/: a rule `<unit>/<side>` or a model `<batch>`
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
        got = {b: names(doc.get(b, [])) for b in BUCKETS}
    except (OSError, ValueError) as e:
        print(f"cannot parse {p}: {e}")
        return 2

    passed, _ = got["success"]
    failed = sum(got[b][0] for b in BUCKETS[1:])
    total = passed + failed
    if not total:
        print(f"{p}: no test samples")
        return 2

    print(f"{p}: {passed}/{total} passing"
          + (f", {failed} FAILING" if failed else " — all pass"))
    for b in BUCKETS[1:]:
        count, samples = got[b]
        if count:
            print(f"\n{b} ({count}):")
            for n in samples:
                print(f"  {n}")
    if not failed:
        print("\nnext: all samples pass — record tests_passing and return")
        return 0
    return 1


if __name__ == "__main__":
    sys.exit(main())
