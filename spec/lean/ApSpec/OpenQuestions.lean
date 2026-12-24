/-
An open question is asked again in each forward run. Spec: ../../known-defect-fixes.md, section 1.8.

`OwnAnswers.lean` uses the hypothesis `Started`: a fact has its own start for each location that leads to a demanded result. This file
proves it for all runs from the rules of one pair of runs. The model has one mark and one flow at a time.

A route is the way of one true flow from the source to the observer. It goes into each callee whose row is still open, so the start of a
callee is a step `cut`. A callee whose row is complete is one step.
-/
namespace ApSpec.OpenQuestions

abbrev Region (L : Type) := L → Prop

variable {L : Type}

/-- One step of a route, as one forward run did it. -/
inductive Step (L : Type)
  /-- A statement, or a row that answers each location alone (`$`, `*`, FLOW). -/
  | move (m : L → L → Prop)
  /-- A start or an exit: only the demanded part of the fact stays. -/
  | cut
  /-- A saved region row (`[any-taint]`): from all of `P` to all of `Q`. Own records: only a fact that has all of `P` reads it. -/
  | region (P Q : Region L)
  /-- The place where the fact stops to be precise: its answer is DEMAND, for the start that the fact made itself. -/
  | asked (body : L → L → Prop)

/-- A step, the demand that the backward run found before it, and the location of the flow before it. -/
structure Stop (L : Type) where
  step : Step L
  demand : Region L
  loc : L

/-- The demand at the start of a route. `last` is the demand at its end. -/
def first (last : Region L) : List (Stop L) → Region L
  | [] => last
  | s :: _ => s.demand

/-- The location of the flow at the start of a route. `o` is the location of the observer. -/
def here (o : L) : List (Stop L) → L
  | [] => o
  | s :: _ => s.loc

/-- The backward law of one step. The line `region` is the important one: if one location of `Q` is demanded, ALL of `P` is demanded. -/
def back : Step L → Region L → Region L
  | .move m, D => fun x => ∃ y, m x y ∧ D y
  | .cut, D => D
  | .region P Q, D => fun x => P x ∧ ∃ y, Q y ∧ D y
  | .asked b, D => fun x => ∃ y, b x y ∧ D y

/-- The backward run finds at least the demand of the law. It can find more: a field limit makes a demand wider. -/
def Backward (last : Region L) : List (Stop L) → Prop
  | [] => True
  | s :: rest => (∀ x, back s.step (first last rest) x → s.demand x) ∧ Backward last rest

def image (m : L → L → Prop) (f : Region L) : Region L := fun y => ∃ x, f x ∧ m x y

/-- The next forward run: the fact after one step. `D` is the demand before the step, that is, the entry of the start. -/
def forward : Step L → Region L → Region L → Region L
  | .move m, _, f => image m f
  | .cut, D, f => fun x => f x ∧ D x
  | .region P Q, _, f => fun y => (∀ l, P l → f l) ∧ Q y
  | .asked b, D, f => fun y => ∃ x, (f x ∧ D x) ∧ b x y

/-- The fact that the next forward run has at the observer. -/
def atObserver : List (Stop L) → Region L → Region L
  | [], f => f
  | s :: rest, f => atObserver rest (forward s.step s.demand f)

/-- After the precise part of a route: the fact is DEMAND. It has the location of the flow and it reads no region row. -/
def Located (o : L) : List (Stop L) → Prop
  | [] => True
  | s :: rest => (match s.step with
      | .move m => m s.loc (here o rest)
      | .cut => s.loc = here o rest
      | .region _ _ => False
      | .asked b => b s.loc (here o rest)) ∧ Located o rest

/-- A forward run with the fact `f` at the start of the route followed the flow to the observer. In the precise part, each region row was
read by a fact that had all of its premise. -/
def Followed (o : L) : List (Stop L) → Region L → Prop
  | [], f => f o
  | s :: rest, f => f s.loc ∧ (match s.step with
      | .move m => m s.loc (here o rest) ∧ Followed o rest (image m f)
      | .cut => s.loc = here o rest ∧ ∃ g : Region L, (∀ l, g l → f l) ∧ Followed o rest g
      | .region P Q => (∀ l, P l → f l) ∧ P s.loc ∧ Q (here o rest) ∧ Followed o rest Q
      | .asked b => b s.loc (here o rest) ∧ Located o rest)

theorem located_demanded (o : L) (last : Region L) (ho : last o) :
    ∀ route : List (Stop L), Located o route → Backward last route → first last route (here o route)
  | [], _, _ => ho
  | ⟨.move _, _, _⟩ :: rest, h, hb => hb.1 _ ⟨_, h.1, located_demanded o last ho rest h.2 hb.2⟩
  | ⟨.cut, _, x⟩ :: rest, h, hb => hb.1 _ (let he : x = here o rest := h.1; he.symm ▸ located_demanded o last ho rest h.2 hb.2)
  | ⟨.region _ _, _, _⟩ :: _, h, _ => h.1.elim
  | ⟨.asked _, _, _⟩ :: rest, h, hb => hb.1 _ ⟨_, h.1, located_demanded o last ho rest h.2 hb.2⟩

/-- The backward run finds each location of the flow. -/
theorem followed_demanded (o : L) (last : Region L) (ho : last o) :
    ∀ (route : List (Stop L)) (f : Region L), Followed o route f → Backward last route → first last route (here o route)
  | [], _, _, _ => ho
  | ⟨.move _, _, _⟩ :: rest, _, h, hb => hb.1 _ ⟨_, h.2.1, followed_demanded o last ho rest _ h.2.2 hb.2⟩
  | ⟨.cut, _, x⟩ :: rest, _, ⟨_, he, g, _, hg⟩, hb =>
      hb.1 _ (let he : x = here o rest := he; he.symm ▸ followed_demanded o last ho rest g hg hb.2)
  | ⟨.region _ _, _, _⟩ :: rest, _, ⟨_, _, hP, hQ, hr⟩, hb => hb.1 _ ⟨hP, _, hQ, followed_demanded o last ho rest _ hr hb.2⟩
  | ⟨.asked _, _, _⟩ :: rest, _, h, hb => hb.1 _ ⟨_, h.2.1, located_demanded o last ho rest h.2.2 hb.2⟩

/-- THE LAW OF THE WHOLE REGION. If a precise fact read a region row on the way to an open question, the demand before the row has all of
the premise. So the next run brings a fact with all of the premise again. -/
theorem whole_region_demanded (o : L) (last : Region L) (ho : last o) (P Q D : Region L) (x : L) (rest : List (Stop L)) (f : Region L)
    (h : Followed o (⟨.region P Q, D, x⟩ :: rest) f) (hb : Backward last (⟨.region P Q, D, x⟩ :: rest)) : ∀ l, P l → D l :=
  fun _ hl => hb.1 _ ⟨hl, _, h.2.2.2.1, followed_demanded o last ho rest _ h.2.2.2.2 hb.2⟩

/-! ## The next run -/

theorem located_again (o : L) (last : Region L) (ho : last o) :
    ∀ (route : List (Stop L)) (f : Region L), Located o route → Backward last route → f (here o route) → atObserver route f o
  | [], _, _, _, hf => hf
  | ⟨.move _, _, x⟩ :: rest, _, h, hb, hf => located_again o last ho rest _ h.2 hb.2 ⟨x, hf, h.1⟩
  | ⟨.cut, D, x⟩ :: rest, f, h, hb, hf => located_again o last ho rest _ h.2 hb.2
      (show f (here o rest) ∧ D (here o rest) from h.1 ▸ ⟨hf, located_demanded o last ho (⟨.cut, D, x⟩ :: rest) h hb⟩)
  | ⟨.region _ _, _, _⟩ :: _, _, h, _, _ => h.1.elim
  | ⟨.asked b, D, x⟩ :: rest, _, h, hb, hf => located_again o last ho rest _ h.2 hb.2
      ⟨x, ⟨hf, located_demanded o last ho (⟨.asked b, D, x⟩ :: rest) h hb⟩, h.1⟩

/-- No flow is lost between two forward runs. `new` can be smaller than the old fact, but not at a demanded location. -/
theorem followed_again (o : L) (last : Region L) (ho : last o) :
    ∀ (route : List (Stop L)) (old new : Region L), Followed o route old → Backward last route →
      (∀ l, old l → first last route l → new l) → atObserver route new o
  | [], _, _, h, _, hn => hn _ h ho
  | ⟨.move _, _, _⟩ :: rest, _, _, h, hb, hn => followed_again o last ho rest _ _ h.2.2 hb.2
      fun y ⟨x, hx, hm⟩ hy => ⟨x, hn x hx (hb.1 _ ⟨y, hm, hy⟩), hm⟩
  | ⟨.cut, _, _⟩ :: rest, _, _, ⟨_, _, g, hg, hr⟩, hb, hn => followed_again o last ho rest g _ hr hb.2
      fun l hl hd => ⟨hn l (hg l hl) (hb.1 _ hd), hb.1 _ hd⟩
  | ⟨.region P Q, D, x⟩ :: rest, old, _, h, hb, hn => followed_again o last ho rest Q _ h.2.2.2.2 hb.2
      fun _ hy _ => ⟨fun l hl => hn l (h.2.1 l hl) (whole_region_demanded o last ho P Q D x rest old h hb l hl), hy⟩
  | ⟨.asked b, D, x⟩ :: rest, old, _, h, hb, hn => located_again o last ho rest _ h.2.2 hb.2
      ⟨x, ⟨hn x h.1 (followed_demanded o last ho (⟨.asked b, D, x⟩ :: rest) old h hb),
        followed_demanded o last ho (⟨.asked b, D, x⟩ :: rest) old h hb⟩, h.2.1⟩

/-! ## All runs -/

/-- How a DEMAND part of a route changes: an open step stays open, or it gets a row that answers each location alone. -/
def NextLocated (o : L) : List (Stop L) → List (Stop L) → Prop
  | [], [] => True
  | s :: rest, t :: rest' => t.loc = s.loc ∧ (match s.step, t.step with
      | .move m, .move m' => m' = m
      | .cut, .cut => True
      | .asked b, .asked b' => b' = b
      | .asked _, .move m => m s.loc (here o rest)
      | _, _ => False) ∧ NextLocated o rest rest'
  | _, _ => False

/-- How a route changes from one forward run to the next one. `f` is the fact of the next run. An open step can stay open, or its start gets a
complete answer: a row for each location alone, or a region row whose premise is in the start (`f` and `demand`). NOTHING is assumed about the
line `region`: that the new fact has all of `P` is the theorem. -/
def Next (o : L) : List (Stop L) → Region L → List (Stop L) → Prop
  | [], _, [] => True
  | s :: rest, f, t :: rest' => t.loc = s.loc ∧ (match s.step, t.step with
      | .move m, .move m' => m' = m ∧ Next o rest (image m f) rest'
      | .cut, .cut => Next o rest (fun l => f l ∧ s.demand l) rest'
      | .region P Q, .region P' Q' => P' = P ∧ Q' = Q ∧ Next o rest Q rest'
      | .asked b, .asked b' => b' = b ∧ NextLocated o rest rest'
      | .asked _, .move m => m s.loc (here o rest) ∧ Next o rest (image m f) rest'
      | .asked _, .region P Q => (∀ l, P l → f l ∧ s.demand l) ∧ P s.loc ∧ Q (here o rest) ∧ Next o rest Q rest'
      | _, _ => False)
  | _, _, _ => False

theorem next_located_here (o : L) : ∀ route route' : List (Stop L), NextLocated o route route' → here o route' = here o route
  | [], [], _ => rfl
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim
  | _ :: _, _ :: _, h => h.1

theorem next_here (o : L) : ∀ (route : List (Stop L)) (f : Region L) (route' : List (Stop L)), Next o route f route' → here o route' = here o route
  | [], _, [], _ => rfl
  | [], _, _ :: _, h => h.elim
  | _ :: _, _, [], h => h.elim
  | _ :: _, _, _ :: _, h => h.1

theorem located_next (o : L) : ∀ route route' : List (Stop L), Located o route → NextLocated o route route' → Located o route'
  | [], [], _, _ => trivial
  | [], _ :: _, _, h => h.elim
  | _ :: _, [], _, h => h.elim
  | ⟨s, D, x⟩ :: rest, ⟨t, D', x'⟩ :: rest', hl, hn => by
      obtain ⟨hx, hs, hr⟩ := hn
      have hh := next_located_here o rest rest' hr
      have hx' : x' = x := hx
      subst hx'
      refine ⟨?_, located_next o rest rest' hl.2 hr⟩
      cases s <;> cases t <;> first | exact hs.elim | skip
      · subst hs; exact hh.symm ▸ hl.1
      · exact hh.symm ▸ hl.1
      · exact hh.symm ▸ hs
      · subst hs; exact hh.symm ▸ hl.1

/-- The flow stays followed. The old fact and the new fact can differ, but not at a demanded location. -/
theorem followed_next (o : L) (last : Region L) (ho : last o) :
    ∀ (route : List (Stop L)) (old new : Region L) (route' : List (Stop L)), Followed o route old → Backward last route →
      (∀ l, old l → first last route l → new l) → Next o route new route' → Followed o route' new
  | [], _, _, [], h, _, hn, _ => hn _ h ho
  | [], _, _, _ :: _, _, _, _, h => h.elim
  | _ :: _, _, _, [], _, _, _, h => h.elim
  | ⟨s, D, x⟩ :: rest, old, new, ⟨t, D', x'⟩ :: rest', h, hb, hn, hnext => by
      obtain ⟨hx, hs⟩ := hnext
      have hx' : x' = x := hx
      subst hx'
      have hd := followed_demanded o last ho (⟨s, D, x'⟩ :: rest) old h hb
      have hnew : new x' := hn x' h.1 hd
      refine ⟨hnew, ?_⟩
      cases s <;> cases t <;> first | exact hs.elim | skip
      · obtain ⟨hm, hr⟩ := hs
        subst hm
        refine ⟨(next_here o rest _ rest' hr).symm ▸ h.2.1, followed_next o last ho rest _ _ rest' h.2.2 hb.2 ?_ hr⟩
        exact fun y ⟨z, hz, hm⟩ hy => ⟨z, hn z hz (hb.1 _ ⟨y, hm, hy⟩), hm⟩
      · obtain ⟨_, he, g, hg, hr⟩ := h
        refine ⟨(next_here o rest _ rest' hs).symm ▸ he, _, fun _ hl => hl.1, followed_next o last ho rest g _ rest' hr hb.2 ?_ hs⟩
        exact fun l hl hy => ⟨hn l (hg l hl) (hb.1 _ hy), hb.1 _ hy⟩
      · rename_i P Q P' Q'
        obtain ⟨hP, hQ, hr⟩ := hs
        subst hP; subst hQ
        refine ⟨fun l hl => hn l (h.2.1 l hl) (whole_region_demanded o last ho P' Q' D x' rest old h hb l hl), h.2.2.1,
          (next_here o rest _ rest' hr).symm ▸ h.2.2.2.1, followed_next o last ho rest _ _ rest' h.2.2.2.2 hb.2 (fun _ hy _ => hy) hr⟩
      · obtain ⟨hm, hr⟩ := hs
        exact ⟨(next_here o rest _ rest' hr).symm ▸ hm, located_followed o last ho rest _ rest' h.2.2 hb.2 ⟨x', hnew, hm⟩ hr⟩
      · obtain ⟨hP, hx, hQ, hr⟩ := hs
        exact ⟨fun l hl => (hP l hl).1, hx, (next_here o rest _ rest' hr).symm ▸ hQ, located_followed o last ho rest _ rest' h.2.2 hb.2 hQ hr⟩
      · obtain ⟨hm, hr⟩ := hs
        subst hm
        exact ⟨(next_located_here o rest rest' hr).symm ▸ h.2.1, located_next o rest rest' h.2.2 hr⟩
where
  /-- A step that was open has a complete answer now. The rest of the route was DEMAND, and it can become precise. -/
  located_followed (o : L) (last : Region L) (ho : last o) :
      ∀ (route : List (Stop L)) (f : Region L) (route' : List (Stop L)), Located o route → Backward last route →
        f (here o route) → Next o route f route' → Followed o route' f
    | [], _, [], _, _, hf, _ => hf
    | [], _, _ :: _, _, _, _, h => h.elim
    | _ :: _, _, [], _, _, _, h => h.elim
    | ⟨s, D, x⟩ :: rest, f, ⟨t, D', x'⟩ :: rest', h, hb, hf, hnext => by
        obtain ⟨hx, hs⟩ := hnext
        have hx' : x' = x := hx
        subst hx'
        have hd := located_demanded o last ho (⟨s, D, x'⟩ :: rest) h hb
        refine ⟨hf, ?_⟩
        cases s <;> cases t <;> first | exact hs.elim | exact h.1.elim | skip
        · obtain ⟨hm, hr⟩ := hs
          subst hm
          exact ⟨(next_here o rest _ rest' hr).symm ▸ h.1, located_followed o last ho rest _ rest' h.2 hb.2 ⟨x', hf, h.1⟩ hr⟩
        · have he : x' = here o rest := h.1
          exact ⟨(next_here o rest _ rest' hs).symm ▸ he, _, fun _ hl => hl.1,
            located_followed o last ho rest _ rest' h.2 hb.2 (he ▸ ⟨hf, hd⟩) hs⟩
        · obtain ⟨hm, hr⟩ := hs
          exact ⟨(next_here o rest _ rest' hr).symm ▸ hm, located_followed o last ho rest _ rest' h.2 hb.2 ⟨x', hf, hm⟩ hr⟩
        · obtain ⟨hP, hx, hQ, hr⟩ := hs
          exact ⟨fun l hl => (hP l hl).1, hx, (next_here o rest _ rest' hr).symm ▸ hQ, located_followed o last ho rest _ rest' h.2 hb.2 hQ hr⟩
        · obtain ⟨hm, hr⟩ := hs
          subst hm
          exact ⟨(next_located_here o rest rest' hr).symm ▸ h.1, located_next o rest rest' h.2 hr⟩

/-- NO FLOW IS LOST IN ANY RUN. The source makes the same fact in each run. -/
theorem followed_in_each_run (o : L) (last : Nat → Region L) (source : Region L) (route : Nat → List (Stop L))
    (h1 : Followed o (route 0) source) (ho : ∀ k, last k o) (hb : ∀ k, Backward (last k) (route k))
    (hn : ∀ k, Next o (route k) source (route (k + 1))) : ∀ k, Followed o (route k) source
  | 0 => h1
  | k + 1 => followed_next o (last k) (ho k) (route k) source source (route (k + 1))
      (followed_in_each_run o last source route h1 ho hb hn k) (hb k) (fun _ h _ => h) (hn k)

/-- THE INVARIANT. In each run, at each step of the route: a saved region row is read in full, or the location of the flow is in an entry. -/
def ReadOrAsked (last : Region L) (o : L) : List (Stop L) → Region L → Prop
  | [], _ => True
  | s :: rest, f => (match s.step with
      | .region P _ => ∀ l, P l → f l ∧ s.demand l
      | _ => s.demand s.loc) ∧ (match s.step with
      | .move m => ReadOrAsked last o rest (image m f)
      | .cut => ∃ g : Region L, (∀ l, g l → f l) ∧ ReadOrAsked last o rest g
      | .region _ Q => ReadOrAsked last o rest Q
      | .asked _ => ∀ t ∈ rest, t.demand t.loc)

theorem located_asked (o : L) (last : Region L) (ho : last o) :
    ∀ route : List (Stop L), Located o route → Backward last route → ∀ t ∈ route, t.demand t.loc
  | [], _, _, _, ht => nomatch ht
  | s :: rest, h, hb, t, ht => by
      cases ht with
      | head => exact located_demanded o last ho (s :: rest) h hb
      | tail _ ht => exact located_asked o last ho rest h.2 hb.2 t ht

theorem read_or_asked (o : L) (last : Region L) (ho : last o) :
    ∀ (route : List (Stop L)) (f : Region L), Followed o route f → Backward last route → ReadOrAsked last o route f
  | [], _, _, _ => trivial
  | ⟨s, D, x⟩ :: rest, f, h, hb => by
      have hd := followed_demanded o last ho (⟨s, D, x⟩ :: rest) f h hb
      cases s with
      | move m => exact ⟨hd, read_or_asked o last ho rest _ h.2.2 hb.2⟩
      | cut => exact ⟨hd, h.2.2.elim fun g hg => ⟨g, hg.1, read_or_asked o last ho rest g hg.2 hb.2⟩⟩
      | region P Q => exact ⟨fun l hl => ⟨h.2.1 l hl, whole_region_demanded o last ho P Q D x rest f h hb l hl⟩,
          read_or_asked o last ho rest Q h.2.2.2.2 hb.2⟩
      | asked b => exact ⟨hd, located_asked o last ho rest h.2.2 hb.2⟩

/-! ## The law of the whole region is necessary -/

/-- The start of a method, then a call with the saved region row `b.[any-taint] → ret.[any-taint]`. `true` is the location `b.f`, `false` is `b.h`. -/
def example' (demand : Region Bool) : List (Stop Bool) :=
  [⟨.cut, demand, true⟩, ⟨.region (fun _ => True) (fun _ => True), demand, true⟩]

/-- The observer reads `ret.f`. With the law, the demand before the call is the whole region, and the next run finds the flow. -/
theorem with_the_law : atObserver (example' fun _ => True) (fun _ => True) true :=
  ⟨fun _ _ => ⟨trivial, trivial⟩, trivial⟩

/-- An engine that takes only the asked location back: the next start is `b.f`, it does not have all of the premise, and nobody asks. -/
theorem without_the_law : ¬ atObserver (example' fun l => l = true) (fun _ => True) true :=
  fun h => Bool.noConfusion (h.1 false trivial).2

end ApSpec.OpenQuestions

#print axioms ApSpec.OpenQuestions.whole_region_demanded
#print axioms ApSpec.OpenQuestions.followed_again
#print axioms ApSpec.OpenQuestions.followed_next
#print axioms ApSpec.OpenQuestions.followed_in_each_run
#print axioms ApSpec.OpenQuestions.read_or_asked
#print axioms ApSpec.OpenQuestions.with_the_law
#print axioms ApSpec.OpenQuestions.without_the_law
