import ApSpec.FlowPublicationIndex

/-! Concrete B4 history and finite controls for the publication contract.
The history comes from GroupingPublication. Other views are boundary
inputs, without an assertion of reachability in the whole driver. -/

namespace ApSpec.FlowPublication.Witness

open FlowGroupInc FocusedFlowGroup.Concrete GroupingPublication Index

def root : Key := ⟨0, [], 1⟩
def child : Key := ⟨0, [1], 2⟩
def peer : Key := ⟨0, [1], 3⟩
def other : Key := ⟨1, [1], 4⟩

abbrev Basis := View Key P Hd
abbrev BatchRows := List (Packet Key P Hd)
def empty : Basis := fun _ => []
def atKey (k : Key) (rs : List R) : Basis := fun j => if k = j then rs else []
def lookup (keys : List Key) (i : Key) := keys.filter (reaches i)

theorem directory (keys : List Key) : Directory keys (lookup keys) := by
  intro i k
  simp [lookup]

/-- At the DEMAND FLOW boundary normalize is the identity. Intersect
each pending row with the final paths under its own complete header. -/
def filtered (state : Batch) : BatchRows :=
  let (rows, pending) := state
  pending.filterMap fun r =>
    let ps := r.pos.filter fun p => decide ((r.hdr,p) ∈ atoms rows)
    if ps.isEmpty then none else some (root,{r with pos := ps})

def live (batch : List R) := filtered (process true false batch)

def repaired (batch : List R) : BatchRows :=
  indexed (lookup []) [root] empty (atKey root (process true false batch).1) (live batch)

theorem siblings :
    atoms (rowsAt root (live directBatch)) = deliver false directBatch ∧
    live packedBatch = [] ∧
    repaired directBatch = live directBatch ∧
    atoms (rowsAt root (repaired directBatch)) = finalAtoms ∧
    atoms (rowsAt root (repaired packedBatch)) = finalAtoms ∧
    (repaired directBatch).length = 2 ∧ (repaired packedBatch).length = 1 := by decide

/-- Close the first batch after n offers. Only the authoritative
store crosses the boundary. Drop the pending list from the first call. -/
def splitAt (n : Nat) :=
  let old := (process true false (packedBatch.take n)).1
  let next := (packedBatch.drop n).foldl (step true false) (old, [])
  let keys := if old.isEmpty then [] else [root]
  let existing := filtered next
  let fixed := indexed (lookup keys) [root] (atKey root old) (atKey root next.1) existing
  (existing, atoms (rowsAt root fixed))

theorem splits :
    splitAt 0 = ([], finalAtoms) ∧ splitAt 1 = ([], finalAtoms) ∧
    splitAt 2 = ([], finalAtoms) := ⟨rfl,rfl,rfl⟩

def whole : R := ⟨1,plain,fg⟩
def left : R := ⟨1,plain,[f]⟩
def right : R := ⟨1,plain,[g]⟩
def both := atKey root [whole]
def part : BatchRows := [(root,left)]

/-- A nonempty output can still miss a field. Subtract the old view
and the existing prefix, even if they cover different parts of a row. -/
theorem partial_batch :
    indexed (lookup []) [root] empty both part = part ++ [(root,right)] ∧
    indexed (lookup [root]) [root] (atKey root [left]) both [] = [(root,right)] ∧
    indexed (lookup [root]) [root] (atKey root [right]) both part = part ∧
    indexed (lookup [root]) [root] both both [] = [] ∧
    indexed (lookup [root]) [root,root] both both (part ++ part) = part ++ part ∧
    indexed (lookup [root]) [root] both empty [] = [] := by decide

/-- Two distinct keys share a position. A write at their prefix may
change both. An unrelated key needs no comparison. -/
def oldKeys := [child,peer,other]
def prior : Basis := fun k =>
  if k = child ∨ k = peer then [⟨2,u,fg⟩, ⟨1,t,fg⟩]
  else if k = other then [whole] else []
def later : Basis := fun k => if k = root then [left] else rebuild (prior k)
def original : BatchRows := [(root,left)]
def visits := visit (lookup oldKeys) [root,child,root]

theorem extensions :
    visits = [root,child,peer] ∧
    (order oldKeys [root,child,root] (lookup oldKeys)).length = 4 ∧
    indexed (lookup oldKeys) [root] prior later original =
      original ++ [(child,whole),(peer,whole)] ∧
    original ++ extra [root] prior later original = original ∧
    visit (lookup oldKeys) [child] = [child,peer] := by decide

/-- A change of kind or exclusion creates a new coordinate. A removed
child stays removed, even though its path extends the retained parent. -/
theorem coordinates :
    indexed (lookup [root]) [root] (atKey root [⟨1,ro [],fg⟩]) both [] = [(root,whole)] ∧
    indexed (lookup [root]) [root] (atKey root [⟨1,t,fg⟩]) both [] = [(root,whole)] ∧
    indexed (lookup [root]) [root] (atKey root [⟨1,plain,[[1,2]]⟩]) (atKey root [left]) [] =
      [(root,left)] := by decide

end ApSpec.FlowPublication.Witness
