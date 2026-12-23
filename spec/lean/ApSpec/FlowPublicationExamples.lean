import ApSpec.FlowPublicationOwner

/-! Native NORMAL STAR examples at the eligible-view boundary.
The only varying header field is the excluded mark set. -/
namespace ApSpec.FlowPublication.Examples

open Index Impl Trie Owner

def parent : Key := ⟨0, [], 0⟩
def peer : Key := ⟨0, [2], 1⟩
def child : Key := ⟨0, [2], 2⟩

def leaf : Root := ⟨.node true [], .node _ _ (by decide)
  (by intro a t h; cases h) (by simp [paths, below])⟩

def fields (a : Nat) (rest : List Nat) (nd : (a :: rest).Nodup) : Root := by
  let kids := (a :: rest).map fun x => (x, leaf.val)
  refine ⟨.node false kids, .node _ _ ?_ ?_ ?_⟩
  · simpa [kids, Function.comp_def] using nd
  · intro i t h
    obtain ⟨_,_,eq⟩ := List.mem_map.mp h
    cases eq
    exact leaf.property
  · simp [paths, kids, below, leaf]

abbrev Header := List Nat
abbrev E := Event Header Nat

def row (r : Root) (mx : Header := []) : Payload Header := ⟨0,mx,r.val,r.property⟩
def f := fields 1 [] (by decide)
def g := fields 2 [] (by decide)
def h := fields 3 [] (by decide)
def fg := fields 1 [2] (by decide)
def fgh := fields 1 [2,3] (by decide)
def atChild (rs : List (Payload Header)) : Stored Header := fun k => if k = child then rs else []
def before := atChild [row f [1],row fg [2]]
def after (p : Key) (r : Root) : Stored Header :=
  fun k => if p = k then [row r] else atChild [row f] k

/-- Only the provider is an input. An input-only comparison omits
the new row at the other identity. The retired g path stays absent. -/
def compare (p : Key) (r : Root) (lookup : Key → List Key) :=
  run lookup [p] before (after p r) ([.inl (p,row r)] : List E)

theorem ownership :
    compare peer g (extensions [child]) =
      [.inl (peer,flat (row g)),.inl (child,flat (row f))] ∧
    compare parent leaf (extensions [child]) =
      [.inl (parent,flat (row leaf)),.inl (child,flat (row f))] ∧
    compare peer g (fun _ => []) = [.inl (peer,flat (row g))] := ⟨rfl,rfl,rfl⟩

def partialRun (prior : List (Payload Header)) (es : List E) :=
  run (extensions [child]) [child] (atChild prior) (atChild [row fgh]) es

theorem partial_packets :
    partialRun [] [.inl (child,row h)] =
      [.inl (child,flat (row h)),.inl (child,flat (row fg))] ∧
    partialRun [row h] [] = [.inl (child,flat (row fg))] := by decide

/-- Keep two separate packets of the same header and all intervening
events. A last-write-wins table would also emit f. -/
theorem interleaving :
    partialRun [] [.inl (child,row f),.inr 7,.inl (child,row g),.inr 7] =
      [.inl (child,flat (row f)),.inr 7,.inl (child,flat (row g)),.inr 7,
       .inl (child,flat (row h))] := by decide

end ApSpec.FlowPublication.Examples
