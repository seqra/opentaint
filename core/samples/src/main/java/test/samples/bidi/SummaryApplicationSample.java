package test.samples.bidi;

/**
 * Summary application soundness programs (docs/design/summary-application-strategy-20261208.md §5; proto branch
 * proto/sapp-ablation-20261208). Rules (SummaryApplicationSoundnessTest): {@code srcAll}: the mark T on the result
 * and on every field below it (a must region); {@code markBelowG}: the mark T on arg0.g and every field below it;
 * {@code observeBelow}: T on any field of arg0 (the broad observation); {@code observeAt}: T on arg0 itself (the
 * narrow control).
 */
public class SummaryApplicationSample {
    public static class Node {
        public Node f;
        public Node g;
        public Node h;
    }

    public static Node srcAll() { return new Node(); }

    public static Object src() { return new Object(); }

    public static Node srcN() { return new Node(); }

    public static void observeBelow2(Object o) { }

    public static void observeAt2(Object o) { }

    public static void markBelowG(Node x) { }

    public static void observeBelow(Object o) { }

    public static void observeAt(Object o) { }

    // ---- T1: the prefix-return program of docs/reports/bidirectional-prefix-return-soundness-gap-20261117.md ----
    // The concrete NORMAL route: x.g.MUST/T --read x.g.g--> a.MUST/T --keepF--> b.f.MUST/T --c.g=b--> c.g.f.MUST/T
    // --y.g=c--> y.g.g.f.MUST/T, so r.g.g.f carries T and the broad observation must report it.
    // The property it needs (H6, R34): a STAR caller leaf with no start in the callee must read a same-direction
    // record whose premise lies strictly below it (keepF's B record ret.f.* -> x.f.*, offered ret.* in B run 4).

    static Node wrap(Node x) {
        Node a = x.g.g;
        Node b = keepF(a);
        Node c = new Node();
        c.g = b;
        Node y = new Node();
        y.g = c;
        return y;
    }

    static Node keepF(Node x) {
        Node y = new Node();
        y.f = x.f;
        return y;
    }

    /** T1, the rule form of the report: markBelowG assigns T at x.g and all descendants. */
    public static void entryT1() {
        Node x = new Node();
        markBelowG(x);
        Node r = wrap(x);
        observeBelow(r);
    }

    /** T1 control: the named observation r.g.g.f (the report: one NORMAL finding at run 5). */
    public static void entryT1Named() {
        Node x = new Node();
        markBelowG(x);
        Node r = wrap(x);
        observeAt(r.g.g.f);
    }

    /** T1, the source-call form: x.g is a fresh must region of T. */
    public static void entryT1Src() {
        Node x = new Node();
        x.g = srcAll();
        Node r = wrap(x);
        observeBelow(r);
    }

    /** T1 source-call form, the named control. */
    public static void entryT1SrcNamed() {
        Node x = new Node();
        x.g = srcAll();
        Node r = wrap(x);
        observeAt(r.g.g.f);
    }

    // ---- Attempts against the X arms (plan §4 risks). Each entry has only true flows. ----

    static Node idN(Node y) { return y; }

    static Node getG(Node y) { return y.g; }

    static Node wrapG(Node y) { Node n = new Node(); n.g = y; return n; }

    static Node idChain(Node y) { return idN(idN(y)); }

    static Node setH(Node y) { y.h = null; return y; }

    static Node idAfterG(Node x) { x.g = null; return idN(x); }

    static Node idPlain(Node y) { return idN(y); }

    /** H4/H5 (X2, X3): a must fact at a call whose callee start is a TAINT STAR start (D, DS1, MD8); the saved
     * record of the callee (run 1, N) gives the N result. */
    public static void entryH4Id() { Node x = srcAll(); Node r = idN(x); observeBelow(r); }

    public static void entryH4IdAt() { Node x = srcAll(); Node r = idN(x); observeAt(r); }

    public static void entryH4Get() { Node x = srcAll(); Node r = getG(x); observeBelow(r); }

    public static void entryH4Wrap() { Node x = srcAll(); Node r = wrapG(x); observeBelow(r); }

    public static void entryH4Chain() { Node x = srcAll(); Node r = idChain(x); observeBelow(r); }

    public static void entryH4Set() { Node x = srcAll(); Node r = setH(x); observeBelow(r); }

    /** H2 (X1a): two callers of idN, one with the exclusion {g} on its STAR fact, one without: the own row of the
     * {g} start can leave the index under the row of the ∅ start (the aligned cover at the same path). */
    public static void entryH2a() {
        Node a = srcAll(); Node r1 = idAfterG(a); observeBelow(r1);
        Node b = srcAll(); Node r2 = idPlain(b); observeBelow2(r2);
    }

    /** H2 (X1a): a must fact (TAINT STAR start, D) and a FLOW fact of another caller (FLOW STAR start, N) at the
     * same callee path. */
    public static void entryH2b() {
        Node x = srcAll(); Node r = idN(x); observeBelow(r);
        Node b = srcAll(); Node r2 = idPlain(b); observeBelow2(r2);
    }

    // H3 (X1b): pj-pr.md §3.4.1 X2: S1 ret.f.* -> y.h.* covers S2 ret.f.g.* -> y.h.g.* (LJ5).
    static Node m8(Node y) { Node ret = new Node(); ret.f = y.h; return ret; }

    static Node k8(Node a) { Node r = m8(a); Node w = new Node(); w.f = r; return w; }

    static Node k8b(Node b) { Node r2 = m8(b); Node w = new Node(); w.g = r2.f.g; return w; }

    public static void entryH3X2() {
        Node a = new Node(); a.h = srcAll(); Node x = k8(a); observeBelow(x);
        Node b = new Node(); b.h = srcAll(); Node z = k8b(b); observeBelow2(z);
    }

    // H3 (X1b): pj-pr.md §3.4.1 X3: S1 a.* -> ret.* covers S2 a.r.* -> ret.r.* (LJ5), F.
    static Node w9(Node a) { Node ret = a; return ret; }

    static Node k9(Node x) { Node y = w9(x); return y; }

    static Node k9b(Node z) { Node v = w9(z); return v.f; }

    public static void entryH3X3() {
        Node x = srcAll(); Node y = k9(x); observeBelow(y);
        Node z = new Node(); z.f = srcAll(); Node v = k9b(z); observeBelow2(v);
    }

    // pj-pr.md §3.4.1 X1 (C1): a TAINT $ start of another caller below the leaf.
    static Node m7(Node y) { Node ret = new Node(); ret.f = y.h; return ret; }

    static Node k7(Node a) { Node r = m7(a); Node w = new Node(); w.f = r; return w; }

    static void k7b(Node b) { Node r2 = m7(b); observeAt2(r2.f); }

    public static void entryC1X1() {
        Node a = new Node(); a.h = srcAll(); Node x = k7(a); observeBelow(x);
        Node b = new Node(); b.h = srcAll(); k7b(b);
    }

    // X5 (targets): a sink inside the callee, read by a must caller fact; a second caller with a narrow fact.
    static void s10(Node a) { observeAt(a.f); }

    static Node k10(Node x) { s10(x); return x; }

    public static void entryX5() { Node x = srcAll(); k10(x); }

    public static void entryX5Two() {
        Node x = srcAll(); k10(x);
        Node y = new Node(); y.f = srcAll(); s10(y);
    }

    // AltEa1 M1-M4 shapes (a STAR added fact above a callee entry, B), with the must source.
    static Node m1(Node y) { Node ret = new Node(); Node t = y.h; ret.f = t; return ret; }

    static Node k1(Node a) { Node r = m1(a); Node w = new Node(); w.f = r; return w; }

    public static void entryM1() { Node a = new Node(); a.h = srcAll(); Node x = k1(a); observeBelow(x); }

    static Node m4(Node y) { Node ret = new Node(); ret.f = y.h; ret.g = y.g; return ret; }

    static Node k4(Node a) { Node r = m4(a); r.g = null; Node w = new Node(); w.f = r; return w; }

    public static void entryM4() {
        Node a = new Node(); a.g = srcAll(); a.h = srcAll(); Node x = k4(a); observeBelow(x);
    }

    // A field chain through two callers of one getter at different depths.
    static Node getF(Node y) { return y.f; }

    static Node kGetDeep(Node y) { return getF(y.g); }

    public static void entryGetTwo() {
        Node a = new Node(); a.f = srcAll(); Node r = getF(a); observeBelow(r);
        Node b = new Node(); b.g = new Node(); b.g.f = srcAll(); Node r2 = kGetDeep(b); observeBelow2(r2);
    }

    // ---- X4: a STAR caller leaf above the premise of an opposite view (found by the generated family SappGenTest,
    // g257-g270: wrapG twice in a caller). The true route: x.g.MUST/T -> r.g.g.g.MUST/T.

    static Node wrapGTwice(Node y) { return wrapG(wrapG(y)); }

    public static void entryX4Twice() { Node x = new Node(); x.g = srcAll(); Node r = wrapGTwice(x); observeBelow(r); }

    public static void entryX4TwiceAt() { Node x = new Node(); x.g = srcAll(); Node r = wrapGTwice(x); observeAt(r.g.g.g); }

    public static void entryX4TwiceDirect() { Node x = new Node(); x.g = srcAll(); Node r = wrapG(wrapG(x)); observeBelow(r); }

    public static void entryX4Once() { Node x = new Node(); x.g = srcAll(); Node r = wrapG(x); observeBelow(r); }

    /** X3 attempt: the X4 program plus a deep direct use of wrapG (the aim: a demand on wrapG, so the inner leaf ret.*
     * gets a C2 start and X3 skips its view; wrapG gets no demand, see the test). True flows: r.g.g.g, r2.g.g.g. */
    public static void entryX3TwiceDemand() {
        Node x = new Node(); x.g = srcAll(); Node r = wrapGTwice(x); observeBelow(r);
        Node z = new Node(); z.g = new Node(); z.g.g = srcN(); Node r2 = wrapG(z); observeAt2(r2.g.g.g);
    }
}
