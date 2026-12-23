import ApSpec.FlowPublicationCollect
import ApSpec.FlowPublicationTrie

/-! The two tables in one PublicationIndex.addAll call. One lookup keeps
every root for a complete premise and header. The output follows the
frozen key order and final row order. Opaque events pass through. -/

namespace ApSpec.FlowPublication.Impl

open FlowGroupInc Index Trie GroupingPublication

structure Payload (H : Type) where
  id : Nat
  hdr : H
  tree : T
  valid : Valid tree

variable {H O : Type}

abbrev Root := { t : T // Valid t }
abbrev Stored (H : Type) := Key → List (Payload H)
abbrev Event (H O : Type) := Sum (Key × Payload H) O
abbrev Table (H : Type) := Key → H → List Root

def flat (r : Payload H) : Row Path H := ⟨r.id,r.hdr,paths r.tree⟩
def view (s : Stored H) : View Key Path H := fun k => (s k).map flat
def project (es : List (Event H O)) : List (Packet Key Path H) :=
  es.filterMap fun e => match e with
    | .inl (k,r) => some (k,flat r)
    | .inr _ => none

variable [DecidableEq H]

/-- Insert one immutable root. No union on key collision. -/
def add (d : Table H) (i : Key) (r : Payload H) : Table H :=
  fun k h => if i = k ∧ r.hdr = h then d k h ++ [⟨r.tree,r.valid⟩] else d k h

def snapshot (keys : List Key) (old : Stored H) : Table H :=
  fun k => if k ∈ keys then
    ((old k).foldl (fun d r => add d k r) (fun _ _ => [])) k
  else fun _ => []

def record (keys : List Key) (d : Table H) : Event H O → Table H
  | .inl (i,r) => if i ∈ keys then add d i r else d
  | .inr _ => d

def blockers (d : Table H) (k : Key) (h : H) : List T := (d k h).map Subtype.val
def contains (d : Table H) (k : Key) (h : H) (p : Path) :=
  p ∈ (blockers d k h).flatMap paths

theorem add_mem (d : Table H) (i : Key) (r : Payload H) (k : Key) (h : H) (p : Path) :
    contains (add d i r) k h p ↔
      contains d k h p ∨ (i = k ∧ r.hdr = h ∧ p ∈ paths r.tree) := by
  by_cases e : i = k ∧ r.hdr = h
  · simp [contains, blockers, add, e]
  · rw [show contains (add d i r) k h p = contains d k h p by
          simp only [contains, blockers, add, e, ↓reduceIte]]
    exact ⟨Or.inl, fun z => z.elim id (fun a => (e ⟨a.1,a.2.1⟩).elim)⟩

omit [DecidableEq H] in
theorem cons_mem (r : Payload H) (rows : List (Row Path H)) (h : H) (p : Path) :
    (h,p) ∈ atoms (flat r :: rows) ↔
      (r.hdr = h ∧ p ∈ paths r.tree) ∨ (h,p) ∈ atoms rows := by
  simp [atoms, flat]
  rw [and_comm (a := p ∈ paths r.tree)]

theorem load_mem (rs : List (Payload H)) (d : Table H) (k : Key) (h : H) (p : Path) :
    contains (rs.foldl (fun acc r => add acc k r) d) k h p ↔
      contains d k h p ∨ (h,p) ∈ atoms (rs.map flat) := by
  induction rs generalizing d with
  | nil => simp [atoms]
  | cons r rs ih =>
    rw [List.foldl_cons, ih, add_mem]
    simp only [List.map_cons, cons_mem, true_and, or_assoc]

theorem snapshot_mem (ks : List Key) (old : Stored H) (k : Key) (hk : k ∈ ks)
    (h : H) (p : Path) :
    contains (snapshot ks old) k h p ↔ (h,p) ∈ atoms (view old k) := by
  have eq : contains (snapshot ks old) k h p ↔
      contains ((old k).foldl (fun d r => add d k r) (fun _ _ => [])) k h p := by
    simp only [contains, blockers, snapshot, hk, ↓reduceIte]
  rw [eq, load_mem]
  simp [contains, blockers, view]

theorem record_mem (ks : List Key) (es : List (Event H O)) (d : Table H)
    (k : Key) (hk : k ∈ ks) (h : H) (p : Path) :
    contains (es.foldl (record ks) d) k h p ↔
      contains d k h p ∨ (h,p) ∈ atoms (rowsAt k (project es)) := by
  induction es generalizing d with
  | nil => simp [project, rowsAt, atoms]
  | cons e es ih =>
    rw [List.foldl_cons, ih]
    cases e with
    | inr opaqueValue => rfl
    | inl pair =>
      obtain ⟨i,r⟩ := pair
      by_cases eq : i = k
      · subst i
        rw [record, if_pos hk, add_mem]
        have hx : rowsAt k (project (.inl (k,r) :: es)) = flat r :: rowsAt k (project es) := by
          simp [project, rowsAt]
        rw [hx, cons_mem, or_assoc]
        simp only [true_and]
      · by_cases hi : i ∈ ks
        · rw [record, if_pos hi, add_mem]
          simp [project, rowsAt, eq]
        · simp [record, hi, project, rowsAt, eq]

def prepare (ks : List Key) (old : Stored H) (es : List (Event H O)) :=
  es.foldl (record ks) (snapshot ks old)

theorem prepare_mem (ks : List Key) (old : Stored H) (es : List (Event H O))
    (k : Key) (hk : k ∈ ks) (h : H) (p : Path) :
    contains (prepare ks old es) k h p ↔
      (h,p) ∈ atoms (view old k ++ rowsAt k (project es)) := by
  rw [prepare, record_mem _ _ _ _ hk, snapshot_mem _ _ _ hk]
  unfold atoms
  rw [List.flatMap_append, List.mem_append]

/-- Each final row gives at most one packet with the same id and header.
The decoder observes the paths of the resulting trie. -/
def emit (d : Table H) (k : Key) (r : Payload H) : Option (Row Path H) :=
  (Trie.reduce (some r.tree) (blockers d k r.hdr)).map fun t => ⟨r.id,r.hdr,paths t⟩

theorem emit_eq (ks : List Key) (old : Stored H) (es : List (Event H O))
    (k : Key) (hk : k ∈ ks) (r : Payload H) :
    emit (prepare ks old es) k r =
      scalar (view old k ++ rowsAt k (project es)) (flat r) := by
  let d := prepare ks old es
  let bs := blockers d k r.hdr
  have valid : ∀ b ∈ bs, Valid b := by
    intro b hb
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hb
    exact v.property
  have hv : Good (some r.tree) := by
    intro v e
    cases e
    exact r.valid
  let result := Trie.reduce (some r.tree) bs
  have keep : Trie.read (Trie.reduce (some r.tree) bs) =
      (paths r.tree).filter (fun p => decide ((r.hdr,p) ∉ atoms (view old k ++ rowsAt k (project es)))) := by
    rw [reduce_eq _ _ valid, Trie.read]
    apply List.filter_congr
    intro p _
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq, decide_eq_true_eq]
    exact not_congr (prepare_mem ks old es k hk r.hdr p)
  have hg := good_reduce _ bs hv
  unfold emit scalar
  simp only [flat]
  have sub : ∀ (ps : List Path), ps = Trie.read result →
      result.map (fun t => Row.mk r.id r.hdr (paths t)) =
        if ps.isEmpty then none else some ⟨r.id,r.hdr,ps⟩ := by
    rintro ps rfl
    change Good result at hg
    cases he : result with
    | none => rfl
    | some t =>
      rw [he] at hg
      have ne := exists_path (hg t rfl)
      simp [Trie.read, List.isEmpty_iff, ne]
  apply sub
  rw [show Trie.read result = _ from keep]
  apply List.filter_congr
  intro p _
  congr 1

/-- Observation of the native list. The left arm decodes a FLOW
packet. The other arm retains each non-FLOW value in place. -/
abbrev Output (H O : Type) := Sum (Packet Key Path H) O

def observe : Event H O → Output H O
  | .inl (k,r) => .inl (k,flat r)
  | .inr o => .inr o

def appendRows (keys : List Key) (old now : Stored H) (es : List (Event H O)) :=
  let d := prepare keys old es
  keys.flatMap fun k => ((now k).filterMap (emit d k)).map (Prod.mk k)

theorem rows_eq (keys : List Key) (old now : Stored H) (es : List (Event H O)) :
    appendRows keys old now es = extra keys (view old) (view now) (project es) := by
  unfold appendRows extra
  simp only [List.flatMap_def]
  congr 1
  apply List.map_inj_left.mpr
  intro k hk
  unfold missing FlowGroupImpl.delta view
  rw [List.filterMap_map]
  congr 2
  funext r
  rw [emit_eq keys old es k hk, scalar_eq]
  rfl

def run (lookup : Key → List Key) (writes : List Key) (old now : Stored H)
    (es : List (Event H O)) : List (Output H O) :=
  es.map observe ++ (appendRows (Collect.plan lookup writes) old now es).map Sum.inl

/-- The oracle reads every key and tests every path. -/
def oracle (order : List Key) (old now : Stored H) (es : List (Event H O)) :
    List (Output H O) :=
  es.map observe ++ (order.flatMap fun k =>
    ((view now k).filterMap
      (scalar (view old k ++ rowsAt k (project es)))).map (Prod.mk k)).map Sum.inl

/-- Equal packet streams, including old events and row boundaries. -/
theorem implementation_eq (lookup : Key → List Key) (keys writes : List Key)
    (old now : Stored H) (es : List (Event H O))
    (hd : Directory keys lookup)
    (frame : Frame (watch writes) (view old) (view now)) :
    run lookup writes old now es = oracle (order keys writes lookup) old now es := by
  have eq := sparse_eq (order keys writes lookup) _ _ _ (project es) frame
  rw [sparse, filter_order keys writes lookup hd, reference] at eq
  rw [run, Collect.plan_eq, rows_eq, List.append_cancel_left eq]
  rfl

/-- One successful return contains one old prefix and no extra
non-FLOW events. -/
def flows (xs : List (Output H O)) := xs.filterMap Sum.getLeft?

theorem projection (lookup : Key → List Key) (writes : List Key) (old now : Stored H)
    (es : List (Event H O)) :
    flows (run lookup writes old now es) =
      indexed lookup writes (view old) (view now) (project es) := by
  rw [run, Collect.plan_eq, rows_eq, indexed, flows, List.filterMap_append]
  congr 1
  · rw [List.filterMap_map, project]
    congr 1
    funext e
    cases e <;> rfl
  · simp [List.filterMap_map, Function.comp_def]

end ApSpec.FlowPublication.Impl
