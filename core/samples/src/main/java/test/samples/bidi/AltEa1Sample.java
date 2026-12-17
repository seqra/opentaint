package test.samples.bidi;

/**
 * Motivation examples for the EA1 alternative (docs/design/ea1-alternative-caller-side-20261208.md; spec/pj-pr.md §5).
 * Rules (AltEa1ExamplesTest): {@code src}: the mark T on the result; {@code sink}: T on any
 * field of arg0. In each k method the backward added fact at the call of m is the STAR fact r.* (from w.f = r
 * reversed), above the callee entry that the forward run 1 makes below ret.
 */
public class AltEa1Sample {
    public static class Obj {
        public Object f;
        public Object g;
        public Object h;
        public Object k;
        public Obj n;
    }

    public static class Inner {
        public Object p;
        public Object q;
    }

    public static Object src() { return new Object(); }

    /** A second source with the mark U, which the sink does not read. */
    public static Object srcU() { return new Object(); }

    public static void sink(Object o) { }

    // M1: the callee moves y.h into ret.f (an ro entry ret.f). True route: a.h.q -> x.f.f.q.
    static Obj m1(Obj y) { Obj ret = new Obj(); Object t = y.h; ret.f = t; return ret; }

    static Obj k1(Obj a) { Obj r = m1(a); Obj w = new Obj(); w.f = r; return w; }

    public static void entryM1() {
        Obj a = new Obj(); Inner h = new Inner(); h.q = src(); a.h = h;
        Obj x = k1(a);
        sink(x);
    }

    // M2: the callee writes below its result (the entry ret.n is cut at limit 1). True route: a.h.q -> x.f.n.h.q.
    static Obj m2(Obj y) { Obj ret = new Obj(); Obj mid = new Obj(); mid.h = y.h; ret.n = mid; return ret; }

    static Obj k2(Obj a) { Obj r = m2(a); Obj w = new Obj(); w.f = r; return w; }

    public static void entryM2() {
        Obj a = new Obj(); Inner h = new Inner(); h.q = src(); a.h = h;
        Obj x = k2(a);
        sink(x);
    }

    // M3: two entries ret.f and ret.g below one added fact. True routes: a.h.q -> x.f.f.q and a.k.q -> x.f.g.q.
    static Obj m3(Obj y) { Obj ret = new Obj(); ret.f = y.h; ret.g = y.k; return ret; }

    static Obj k3(Obj a) { Obj r = m3(a); Obj w = new Obj(); w.f = r; return w; }

    public static void entryM3() {
        Obj a = new Obj(); Inner h = new Inner(); h.q = src(); a.h = h; Inner k = new Inner(); k.q = src(); a.k = k;
        Obj x = k3(a);
        sink(x);
    }

    // M4: the caller overwrites r.g after the call, so the added fact is r.*/{g}. True route: a.h.q -> x.f.f.q.
    // The route a.k.q -> r.g.q is killed by the write.
    static Obj m4(Obj y) { Obj ret = new Obj(); ret.f = y.h; ret.g = y.k; return ret; }

    static Obj k4(Obj a) { Obj r = m4(a); r.g = new Object(); Obj w = new Obj(); w.f = r; return w; }

    public static void entryM4() {
        Obj a = new Obj(); Inner k = new Inner(); k.q = src(); a.k = k; Inner h = new Inner(); h.q = src(); a.h = h;
        Obj x = k4(a);
        sink(x);
    }

    // M5: the caller overwrites r.f after the call, so the added fact is r.*/{f}: it holds no location of the entry
    // ret.f. No true route (negative control).
    static Obj k5(Obj a) { Obj r = m4(a); r.f = new Object(); Obj w = new Obj(); w.f = r; return w; }

    public static void entryM5() {
        Obj a = new Obj(); Inner h = new Inner(); h.q = src(); a.h = h;
        Obj x = k5(a);
        sink(x);
    }

    // M6: a source inside the callee, outside its entry ret.f. The mark U at a.h.q gives m6 the forward run-1
    // entry ret.f (from y.h); the sink reads only T. True route: src() in m6 -> x.f.g (mark T).
    static Obj m6(Obj y) { Obj ret = new Obj(); ret.f = y.h; ret.g = src(); return ret; }

    static Obj k6(Obj a) { Obj r = m6(a); Obj w = new Obj(); w.f = r; return w; }

    public static void entryM6() {
        Obj a = new Obj(); Inner h = new Inner(); h.q = srcU(); a.h = h;
        Obj x = k6(a);
        sink(x);
    }

    public static boolean cond() { return System.nanoTime() % 2 == 0; }

    // M7 (spec pj-pr §9, HC13): a source inside the entry region ret.f of m7. In B run 2 the PJ start ret.f.$ meets
    // the source: a DemandTarget row of the PJ start, which PR binds as D at k7. True routes: a.h.q -> x.f.f.q and
    // src() in m7 -> x.f.f.
    static Obj m7(Obj y) { Obj ret = new Obj(); ret.f = cond() ? y.h : src(); return ret; }

    static Obj k7(Obj a) { Obj r = m7(a); Obj w = new Obj(); w.f = r; return w; }

    public static void entryM7() {
        Obj a = new Obj(); Inner h = new Inner(); h.q = src(); a.h = h;
        Obj x = k7(a);
        sink(x);
    }

    // M7s (spec pj-pr §9, §3.4 X5, HC13): a sink inside the entry region of s7, in F. B run 2 cuts the D row of k7s at
    // w.n (L = 1), so F run 3 starts k7s at w.n.*(T) and y = w.n gives the STAR fact y.*(T) above the entry y.f of s7:
    // the PJ start a.f.$(T) has a sink target row, which PR does not bind (D). True route: i.q -> sink(a.f).
    static void s7(Obj a) { sink(a.f); }

    static Obj k7s(Obj w) { Obj y = w.n; s7(y); return y; }

    public static void entryM7s() {
        Obj w = new Obj(); Obj a = new Obj(); Inner i = new Inner(); i.q = src(); a.f = i; w.n = a;
        k7s(w);
    }
}
