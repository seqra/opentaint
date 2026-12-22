import ApSpec.TreeCall

/-! Implementation proof for live admission at an ordinary restricted data call.
    The native query has already determined its starts and links. Admission can
    use callbacks from that query to identify successful bounded inputs. A search
    that stops early supplies only positive evidence. A pure singleton check is
    then needed for an original whose bounded input has no witness. -/

namespace ApSpec.TreeAdmissionImpl

structure Event (Query Key Link : Type) where
  query : Query
  key : Key
  links : List Link
  deriving DecidableEq, Repr

structure Native (Key Link : Type) where
  starts : List Key
  links : List Link
  deriving DecidableEq, Repr

def nativeOf [DecidableEq Key] [DecidableEq Link]
    (trace : List (Event Query Key Link)) : Native Key Link :=
  ⟨(trace.map Event.key).eraseDups, (trace.flatMap Event.links).eraseDups⟩

def positives [DecidableEq Query] (trace : List (Event Query Key Link)) : List Query :=
  (trace.map Event.query).eraseDups

def accepts [DecidableEq Query] (seen : List Query) (complete : Bool)
    (singleton : Query → Bool) (query : Query) : Bool :=
  if query ∈ seen then true else if complete then false else singleton query

def restore [DecidableEq Query] (inputs : List Original) (image : Original → Query)
    (seen : List Query) (complete : Bool) (singleton : Query → Bool) : List Original :=
  inputs.filter fun input => accepts seen complete singleton (image input)

theorem restore_correct [DecidableEq Query] (inputs : List Original) (image : Original → Query)
    (seen : List Query) (complete : Bool) (singleton : Query → Bool)
    (sound : ∀ q ∈ seen, singleton q = true)
    (coverage : complete = true → ∀ input ∈ inputs, singleton (image input) = true → image input ∈ seen) :
    restore inputs image seen complete singleton = inputs.filter (fun input => singleton (image input)) := by
  apply List.filter_congr
  intro input inInputs
  by_cases seenInput : image input ∈ seen
  · simp [accepts, seenInput, sound _ seenInput]
  · cases hComplete : complete with
    | false => simp [accepts, seenInput]
    | true =>
      cases hSingleton : singleton (image input) with
      | false => simp [accepts, seenInput]
      | true => exact (seenInput (coverage hComplete input inInputs hSingleton)).elim

structure Admission (Original Key Link : Type) where
  live : List Original
  native : Native Key Link

def finish [DecidableEq Query] (inputs : List Original) (image : Original → Query)
    (seen : List Query) (complete : Bool) (singleton : Query → Bool) (native : Native Key Link) :
    Admission Original Key Link :=
  ⟨restore inputs image seen complete singleton, native⟩

/-- Positive-only callbacks suffice with a singleton fallback, which cannot supply
    a start or a link to this implementation. The fallback runs only for an unseen image. -/
theorem partial_correct [DecidableEq Query] (inputs : List Original) (image : Original → Query)
    (seen : List Query) (singleton : Query → Bool) (native : Native Key Link)
    (sound : ∀ q ∈ seen, singleton q = true) :
    let result := finish inputs image seen false singleton native
    result.live = inputs.filter (fun input => singleton (image input)) ∧
    result.native.starts = native.starts ∧ result.native.links = native.links :=
  ⟨restore_correct inputs image seen false singleton sound (by intro h; cases h), rfl, rfl⟩

def localTrace (read : Query → List (Key × List Link)) (queries : List Query) :
    List (Event Query Key Link) :=
  queries.flatMap fun q => (read q).map fun emitted => ⟨q, emitted.1, emitted.2⟩

def singleton (read : Query → List (Key × List Link)) (query : Query) : Bool :=
  !(read query).isEmpty

theorem local_starts [DecidableEq Key] [DecidableEq Link]
    (read : Query → List (Key × List Link)) (queries : List Query) (key : Key) :
    key ∈ (nativeOf (localTrace read queries)).starts ↔
      ∃ q ∈ queries, ∃ emitted ∈ read q, emitted.1 = key := by
  simp only [nativeOf, localTrace, List.mem_eraseDups, List.mem_map, List.mem_flatMap]
  constructor
  · rintro ⟨_, ⟨q, hq, emitted, he, rfl⟩, hk⟩
    exact ⟨q, hq, emitted, he, hk⟩
  · rintro ⟨q, hq, emitted, he, hk⟩
    exact ⟨_, ⟨q, hq, emitted, he, rfl⟩, hk⟩

theorem local_links [DecidableEq Key] [DecidableEq Link]
    (read : Query → List (Key × List Link)) (queries : List Query) (link : Link) :
    link ∈ (nativeOf (localTrace read queries)).links ↔
      ∃ q ∈ queries, ∃ emitted ∈ read q, link ∈ emitted.2 := by
  simp only [nativeOf, localTrace, List.mem_eraseDups, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨_, ⟨q, hq, emitted, he, rfl⟩, hl⟩
    exact ⟨q, hq, emitted, he, hl⟩
  · rintro ⟨q, hq, emitted, he, hl⟩
    exact ⟨_, ⟨q, hq, emitted, he, rfl⟩, hl⟩

theorem local_positive [DecidableEq Query] (read : Query → List (Key × List Link))
    (queries : List Query) (q : Query) :
    q ∈ positives (localTrace read queries) ↔ q ∈ queries ∧ singleton read q = true := by
  simp only [positives, localTrace, List.mem_eraseDups, List.mem_map, List.mem_flatMap]
  constructor
  · rintro ⟨_, ⟨source, hsource, emitted, he, rfl⟩, rfl⟩
    refine ⟨hsource, ?_⟩
    cases hr : read source with
    | nil => simp [hr] at he
    | cons => simp [singleton, hr]
  · rintro ⟨hq, hs⟩
    cases hr : read q with
    | nil => simp [singleton, hr] at hs
    | cons e es => exact ⟨_, ⟨q, hq, e, by simp [hr], rfl⟩, rfl⟩

/-- A successful visit needs a singleton key witness. It need not expose an
    entire singleton trace, or even that query's complete links for the key. -/
theorem partial_trace_correct [DecidableEq Query] (inputs : List Original) (image : Original → Query)
    (read : Query → List (Key × List Link)) (visited : List (Event Query Key Link))
    (native : Native Key Link)
    (witness : ∀ event ∈ visited, ∃ emitted ∈ read event.query, emitted.1 = event.key) :
    let result := finish inputs image (positives visited) false (singleton read) native
    result.live = inputs.filter (fun input => singleton read (image input)) ∧
    result.native.starts = native.starts ∧ result.native.links = native.links := by
  apply partial_correct
  intro q hq
  simp only [positives, List.mem_eraseDups, List.mem_map] at hq
  obtain ⟨event, he, rfl⟩ := hq
  obtain ⟨emitted, hm, _⟩ := witness event he
  cases hr : read event.query with
  | nil => simp [hr] at hm
  | cons => simp [singleton, hr]

/-- An empty native result can take the existing fast path if successful
    singleton keys cannot be absent from the native packet's start set. -/
theorem empty_starts [DecidableEq Key] (inputs : List Original) (image : Original → Query)
    (read : Query → List (Key × List Link)) (native : Native Key Link)
    (covered : ∀ input ∈ inputs, ∀ emitted ∈ read (image input), emitted.1 ∈ native.starts)
    (empty : native.starts = []) : inputs.filter (fun input => singleton read (image input)) = [] := by
  calc
    _ = inputs.filter (fun _ => false) := by
      apply List.filter_congr
      intro input hi
      cases h : read (image input) with
      | nil => unfold singleton; rw [h]; rfl
      | cons head tail =>
        have inStarts := covered input hi head (h ▸ List.mem_cons_self)
        rw [empty] at inStarts
        cases inStarts
    _ = [] := by
      clear covered
      induction inputs with
      | nil => rfl
      | cons head tail ih => exact ih

/-- Observe each successful image even if a different image emitted the same key.
    This complete local trace supports the mask without another singleton query. -/
theorem local_correct [DecidableEq Query] (inputs : List Original) (image : Original → Query)
    (read : Query → List (Key × List Link)) :
    restore inputs image (positives (localTrace read (inputs.map image))) true (singleton read) =
      inputs.filter (fun input => singleton read (image input)) := by
  apply restore_correct
  · intro q hq
    exact ((local_positive read (inputs.map image) q).mp hq).2
  · intro _ input hi hs
    exact (local_positive read (inputs.map image) _).mpr ⟨List.mem_map_of_mem hi, hs⟩

section Scalar

open ApSpec.AnyKindsOps ApSpec.PjPrOps

/-- C2 at the bounded query, including carry. Attach both PJ keys to the
    event for the visiting entry. `links` in this model includes the query
    identity so a shared start key does not identify two link witnesses. -/
def scalarRead (call : TreeCall.Call) (image : Fact) : List (Fact × List (Fact × Pat)) :=
  let emit := fun entry kind => (emitPj call.policy entry kind image).map fun start =>
    let links := if pjApplies call.policy entry.forget image.toPat.forget then
      (ApSpec.SappImpl.linkKeys start.toPat).map (fun key => (image, key)) else []
    (start, links)
  (entriesOf call.pairs).flatMap (fun entry => emit entry (entryKindOf call.pairs entry)) ++
    if call.policy.carries image then emit (carryEntryNew image.toPat) .rw else []

theorem scalar_starts (call : TreeCall.Call) (input : TreeCall.Leaf Label) :
    dedup ((scalarRead call (TreeCall.imageOf call input)).map Prod.fst) =
      TreeCall.startsOf call input := by
  simp only [scalarRead, TreeCall.imageOf, TreeCall.startsOf, c2Pj, List.map_append,
    List.map_flatMap, List.map_map, Function.comp_def]
  split <;> simp_all [Function.comp_def]

private theorem dedup_cons_nonempty [BEq α] (head : α) (tail : List α) :
    dedup (head :: tail) ≠ [] := by
  have fold_nonempty (items : List α) (initial : List α) (h : initial ≠ []) :
      items.foldl (fun acc item => if acc.contains item then acc else acc ++ [item]) initial ≠ [] := by
    induction items generalizing initial with
    | nil => exact h
    | cons item items ih =>
      simp only [List.foldl_cons]
      apply ih
      split
      · exact h
      · simp
  exact fold_nonempty tail [head] (by simp)

theorem scalar_singleton (call : TreeCall.Call) (input : TreeCall.Leaf Label) :
    singleton (scalarRead call) (TreeCall.imageOf call input) = TreeCall.eligible call input := by
  unfold singleton TreeCall.eligible
  rw [← scalar_starts call input]
  cases scalarRead call (TreeCall.imageOf call input) with
  | nil => rfl
  | cons head tail => simp [dedup_cons_nonempty]

theorem scalar_live (call : TreeCall.Call) (inputs : List (TreeCall.Leaf Label)) :
    let image := TreeCall.imageOf (Label := Label) call
    let read := scalarRead call
    restore inputs image (positives (localTrace read (inputs.map image))) true (singleton read) =
      TreeCall.restore call inputs := by
  dsimp only
  rw [local_correct, TreeCall.restore_correct]
  exact List.filter_congr (fun _ _ => scalar_singleton call _)

end Scalar

namespace Examples

open TreeCall.Ex

/-- The native scalar cut collapses two different original paths. A single
    successful bounded input restores both originals with their labels. -/
theorem field_cut_collision :
    let inputs := [longF, longG, other]
    let image := TreeCall.imageOf (Label := Bool) cutCall
    let read := scalarRead cutCall
    let trace := localTrace read (inputs.map image)
    (positives trace).length = 1 ∧
    restore inputs image (positives trace) true (singleton read) = [longF, longG] := by decide

inductive Query where
  | left | right | miss
  deriving DecidableEq, Repr

def read : Query → List (Nat × List Query)
  | .left => [(7, [.left])]
  | .right => [(7, [.right])]
  | .miss => []

def inputs : List (Query × Nat) := [(.left, 11), (.left, 12), (.right, 13), (.miss, 14)]

/-- Two bounded inputs with different link witnesses yield the same native key. -/
theorem duplicate_start :
    let trace := localTrace read (inputs.map Prod.fst)
    let result := finish inputs Prod.fst (positives trace) true (singleton read) (nativeOf trace)
    result.native.starts = [7] ∧ result.native.links = [.left, .right] ∧
    result.live = [(.left, 11), (.left, 12), (.right, 13)] := by decide

/-- B2-shaped early stop after the shared key is found. The unwitnessed image
    remains eligible, but the live subset computation must not add its link. -/
theorem early_stop :
    let visited := localTrace read [.left]
    let result := finish inputs Prod.fst (positives visited) false (singleton read) (nativeOf visited)
    result.native.starts = [7] ∧ result.native.links = [.left] ∧
    result.live = [(.left, 11), (.left, 12), (.right, 13)] ∧
    restore inputs Prod.fst (positives visited) true (singleton read) = [(.left, 11), (.left, 12)] := by decide

end Examples

#print axioms local_correct
#print axioms partial_trace_correct
#print axioms empty_starts
#print axioms scalar_live
#print axioms Examples.field_cut_collision
#print axioms Examples.early_stop

end ApSpec.TreeAdmissionImpl
