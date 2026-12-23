// Executable value model for PassGroupingSiblingOrderTest.
public final class SiblingOrder {
    static final class Box {
        Box value, outer, inner, right, left;
        boolean markedT;
    }

    static void markEmitter(Box box) {
        box.markedT = true;
    }

    // The example constructs an acyclic graph.
    static boolean markObserver(Box box) {
        return box != null && (box.markedT
                || markObserver(box.value)
                || markObserver(box.outer) || markObserver(box.inner)
                || markObserver(box.right) || markObserver(box.left));
    }

    static Box wrap(Box arg) {
        Box ret = new Box();
        ret.outer = new Box();
        ret.outer.inner = arg;
        return ret;
    }

    static Box pick(Box tmp, boolean right) {
        return right ? tmp.right : tmp.left;
    }

    static Box pickReordered(Box tmp, boolean right) {
        return !right ? tmp.left : tmp.right;
    }

    static Box prepare() {
        Box input = new Box();
        input.value = new Box();
        markEmitter(input.value);

        Box wrapped = wrap(input);
        Box tmp = new Box();
        tmp.right = wrapped.outer.inner;
        tmp.left = wrapped.outer.inner.value;
        return tmp;
    }

    public static void main(String[] args) {
        Box tmp = prepare();
        for (boolean right : new boolean[] {false, true}) {
            Box result = pick(tmp, right);
            if (result != pickReordered(tmp, right)) throw new AssertionError("Different references");
            boolean observed = markObserver(result);
            if (!observed || result.markedT == right) throw new AssertionError();
            System.out.println((right ? "right" : "left") + "  T at "
                    + (result.markedT ? "result" : "result.value")
                    + "  observed=" + observed);
        }
    }
}
