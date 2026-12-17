package test.samples.bidi;

/**
 * E2V1 (spec/any-kinds.md §4.2.2), 4 Dec 2026. Rules (Ea1RecallE2V1Test):
 * {@code src}: the mark T on the result; {@code cond}: the mark T on every field of the result if arg0.g has T
 * (a TAINT-only edge with the same mark); {@code sink}: T on any field of arg0.
 */
public class E2V1Sample {
    public static class Obj {
        public Object g;
        public Object h;
        public Object f;
    }

    public static class Inner {
        public Object p;
        public Object q;
    }

    public static Object src() { return new Object(); }

    public static Obj cond(Obj y) { return null; }

    public static void sink(Object o) { }

    static Obj m(Obj y) {
        Obj ret = cond(y);
        Object t = y.h;
        ret.f = t;
        return ret;
    }

    /** The wrapper: the backward added fact at m is then STAR (w.f = r reversed), not [any]. */
    static Obj k(Obj a) {
        Obj r = m(a);
        Obj w = new Obj();
        w.f = r;
        return w;
    }

    public static void entry2() {
        Obj a = new Obj();
        Inner g = new Inner();
        g.p = src();
        a.g = g;
        Inner h = new Inner();
        h.q = src();
        a.h = h;
        Obj x = k(a);
        sink(x);
    }

    /** E2V1 without the cond rule: m3 has no TAINT-only edge, so no TAINT entry above its FLOW entry ret.f. */
    static Obj m3(Obj y) {
        Obj ret = new Obj();
        Object t = y.h;
        ret.f = t;
        return ret;
    }

    static Obj k3(Obj a) {
        Obj r = m3(a);
        Obj w = new Obj();
        w.f = r;
        return w;
    }

    public static void entry3() {
        Obj a = new Obj();
        Inner h = new Inner();
        h.q = src();
        a.h = h;
        Obj x = k3(a);
        sink(x);
    }

    public static void entry() {
        Obj a = new Obj();
        Inner g = new Inner();
        g.p = src();
        a.g = g;
        Inner h = new Inner();
        h.q = src();
        a.h = h;
        Obj r = m(a);
        sink(r);
    }
}
