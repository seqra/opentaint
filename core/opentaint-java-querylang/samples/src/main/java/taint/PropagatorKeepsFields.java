package taint;

import base.RuleSample;
import base.RuleSet;

/**
 * The propagator `$RES = pass($*OBJ)` marks its result. It has the form of the shipped rule
 * `$RES = (Object $*OBJ).toString()`: `from` reads every field and `to` names the result only.
 * A mark in a field of the argument stays in that field of the result. No sample removes a mark.
 */
@RuleSet("taint/PropagatorKeepsFields.yaml")
public abstract class PropagatorKeepsFields implements RuleSample {
    static final class Box { public Box inner; public Box other; public String text; }

    String src() { return ""; }
    static Box pass(Box o) { return o; }
    void sink(Object x) {}

    /** The mark is at result.inner.text. */
    protected Box make(String s) {
        Box in = new Box();
        in.text = s;
        Box out = new Box();
        out.inner = in;
        return out;
    }

    protected Box render(Box b) { return pass(b); }
    protected Box plain(Box b) { return b; }

    /** No propagator on the path. */
    final static class PositivePlain extends PropagatorKeepsFields {
        @Override public void entrypoint() {
            Box r = plain(make(src()));
            sink(r.inner);
        }
    }

    /** The propagator in the same method. */
    final static class PositiveInline extends PropagatorKeepsFields {
        @Override public void entrypoint() {
            Box r = pass(make(src()));
            sink(r.inner);
        }
    }

    /** The propagator in a called method, as in Stirling `return html.toString();`. */
    final static class PositiveCalled extends PropagatorKeepsFields {
        @Override public void entrypoint() {
            Box r = render(make(src()));
            sink(r.inner);
        }
    }

    final static class NegativeOther extends PropagatorKeepsFields {
        @Override public void entrypoint() {
            Box r = render(make(src()));
            sink(r.inner.other);
        }
    }
}
