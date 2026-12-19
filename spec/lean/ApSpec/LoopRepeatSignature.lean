/-
  ApSpec.LoopRepeatSignature — K1-a spec round (Q1): which observation may replace the REPEAT family
  of the loop output restriction without losing a source/sink pair or a NORMAL (N) report.

  Rule under study (engine: `MethodBlockRuntime.onApplied` → `LoopOutputRestriction.restrict`).
  At a loop output (repeat port back to the head, or leave port to the after region AL) a growing raw
  value w is restricted: an empty observation Obs(w) drops w; otherwise the prefix cuts c_1, c_2, …
  (shortest first; c_j keeps the first j fields, ends in [any], layer DEMAND = D) are tried and the
  first cut with Obs(c_j) = Obs(w) replaces w; else w is kept. Variants of Obs (same search):
    CUR  ENC ∪ REPEAT, REPEAT = {(row, layer)} of the head rows that admit the value (C2);
    K1L  ENC only (K1-a as worded);
    K1S  ENC over the read-only closure of the value under the saved rules, plus saved in-loop sinks;
    V2N  ENC ∪ ExtObs of the own exit of each admitting row (int exits give nothing);
    V2   ENC ∪ ExtObs of the transitive exits of each admitting row (through int exits), start layer kept.
  ExtObs(extTarget t, ℓ) = {(t, ℓ)} unless suppressed (ℓ = N and t confirmed).
  ExtObs(extLeave γ, ℓ) = for each after consumer c meeting γ: (target c, layer) where the layer of a
  data consumer (C5 at B with budget b) is N iff ℓ = N and the shortest member of γ ∩ pat(c) has at
  most b fields. (Choice justified by CEX-4: reading γ as a value, ENC(γ, ℓ), gives D for an [any] γ
  and loses an N data result.)

  Abstraction steps (each one is a choice of this model, not an engine fact):
  A1  Value = (path, tail, layer). path = base variable then fields (Nat); tail exact | any;
      layer N | D. Denotation: exact {path}, any {path ++ s}. No marks, kinds, exclusions, ND
      premises, protection, statics, call context.
  A2  One original (source) per system: all initial values share it. `confirmed` is per target id
      (engine: per original and target, `hasSavedEnclosingTarget`).
  A3  The loop body is one traversal from the head, given as rules applied to the head VALUE:
      `move α β port` (x.α.* → x.β.* with the same tail and layer; an [any] value strictly above α is
      read from above and gives β.[any]/D) and `sink pat t` (an in-loop sink; reads before it are
      folded into pat). Engine: the body runs from admitted local starts and the value is composed at
      the boundary (MOLB §6); here a start only gates, it never changes the hit layer.
  A4  C2 at the head: a value is admitted iff its denotation meets a row entry; start = (row, value
      layer). Engine `admissionLayer` gives D to a STAR start of an N word (an [any] entry shorter than
      the word); NOT modeled, so the model's CUR never cuts an admitted N word.
  A5  Field limit FL (fields after the base): an output longer than FL becomes its FL-prefix, [any],
      D (`ops.limit`), before the restriction.
  A6  The restriction applies to outputs of growing moves (|β| > |α|); non-growing moves bypass it.
      ZERO premises are not modeled.
  A7  After region AL and enclosing exit B: consumers evaluated directly on leave values —
      `afterSink pat t` (a target in AL, layer of the value) and `afterData pat b t` (C5 at B: N iff
      the value is N, exact and has at most b fields; else D). The AL C2 family and saved AL records
      are folded into these consumers.
  A8  Reports are (target id, layer); a data result at B is (exit id, layer): its pattern is
      abstracted (one consumer per pattern gives per-pattern reports). NewN = N reports of targets
      not in `confirmed`.
  A9  Observations are finite lists compared as sets (`obsEq`); REPEAT items carry the row itself.
  A10 Demand rows are frozen for the run: entry pattern and exit (extTarget t | extLeave γ | int π).
  A11 Runs are least sets (inductive `InH`, `InLv`, `IsHit`); the reference run has no loop output
      restriction and the same C2 gate. Executable fuel iteration (`runFuel`) with a closedness check
      (`closedSt`) gives the exact sets for the examples (`inH_iff_of_closed`, `isHit_iff_of_closed`).
  A12 K1S: the saved records are a subset `savedRules` of the body rules, applied to the value without
      C2 (as `replaySaved`), iterated to a closure bounded by the field limit.
  A13 Not modeled: calls and callee records, nested loops, the backward direction, composition with
      publications of starts admitted by other values (record sharing), the probe, several runs (the
      frozen demand comes from the previous run), saved NormalTargets of the loop scope.

  Engine term → model:
    loop head / repeat port / leave port      → `InH` / `Port.rep` / `Port.leave` (`InLv`)
    `ops.limit(value, fieldLimit)`            → `limit FL`
    growing-row bypass                        → `grows`, `gateR`
    `restrictScalar` (drop, budgets 1..depth-1, first equal cut, raw fallback) → `restrict`, `firstCut`
    ENCLOSING + ADJACENT families              → `enc` (after consumers on the value as a leave value)
    REPEAT family (`repeatInitials`)          → `starts`, `obsCUR`
    L-scope frozen demand rows, `rowPorts`    → `Sys.rows`, `Row`, `Exit`
    saved NormalTarget suppression            → `suppressed`, `visible`
    B paired C5 with budget                   → `After.data`, `dataLayer`, `sigLayer`

  Results (all constructive; `#print axioms` at the end shows only propext / Quot.sound):
    gate_sound        T-gen: a gate with G1 (cover) G2 (drop only futures without unconfirmed hits)
                      G3 (keep raw every value whose future has a NewN report) loses no report of an
                      unconfirmed target and keeps every NewN report.
    restrict_gateOK   first-safe-cut restriction satisfies G1-G3 if Obs is drop-complete, N-complete,
                      and D values observe only D items.
    T_CUR             CUR is sound. No demand-completeness assumption: REPEAT is the C2 gate itself.
    S1, backClosed_S1 S1 (demand completeness) and a decidable certificate for it (pullback rows,
                      `pullbackRows`, including the read-from-above and field-limit preimages).
    S1_coarsen        coarser rows (supersets, [any] entries, wider exits) keep S1.
    S1_gate_complete  under S1 the C2 gate loses no chain.
    T_V2              S1 + a row table closed under int edges ⇒ V2 is sound.
    T_V2_coarser      CUR drop ⇒ V2 drop; every CUR-accepted cut depth is V2-accepted; V2's first
                      accepted depth ≤ CUR's.
    cex1_K1L_loses, cex1_V2N_loses            CEX-1 (K1L, also V2N, lose the pair)
    cex2_K1S_loses, cex2b_K1S_demotes         CEX-2 (K1S drops; with an unrelated D consumer, N → D)
    cex3_V2N_loses, cex3_V2_keeps             CEX-3
    cex4_naive_demotes                        CEX-4: naive ExtObs for an [any] leave exit
    cex5_V2_loses, cex5_not_S1, cex5_CUR_keeps CEX-5: rows without the field-limit preimage
    ki1i_*, ki1d_counts, ki1ii_*, ki1iii_*, ki1iiib_counts, ki1iiic_facts, ki1iv_*  KI1 shapes
-/

namespace ApSpec.LoopRepeatSignature

set_option autoImplicit false

inductive Tail | exact | any deriving DecidableEq, Repr
inductive Layer | N | D deriving DecidableEq, Repr

structure Pat where
  path : List Nat
  tail : Tail
deriving DecidableEq, Repr

structure Val where
  path : List Nat
  tail : Tail
  layer : Layer
deriving DecidableEq, Repr

def Val.pat (v : Val) : Pat := ⟨v.path, v.tail⟩

def depth (p : List Nat) : Nat := p.length - 1

def meetsP (P Q : Pat) : Bool :=
  match P.tail, Q.tail with
  | .exact, .exact => P.path == Q.path
  | .exact, .any => Q.path.isPrefixOf P.path
  | .any, .exact => P.path.isPrefixOf Q.path
  | .any, .any => P.path.isPrefixOf Q.path || Q.path.isPrefixOf P.path

def coversP (P Q : Pat) : Bool :=
  match P.tail, Q.tail with
  | .exact, .exact => P.path == Q.path
  | .exact, .any => false
  | .any, _ => P.path.isPrefixOf Q.path

def meetPath (P Q : Pat) : List Nat := if P.path.length ≤ Q.path.length then Q.path else P.path

inductive Port | rep | leave deriving DecidableEq, Repr

inductive Rule
  | move (α β : List Nat) (port : Port)
  | sink (pat : Pat) (t : Nat)
deriving DecidableEq, Repr

inductive After
  | sink (pat : Pat) (t : Nat)
  | data (pat : Pat) (budget : Nat) (t : Nat)
deriving DecidableEq, Repr

def After.pat : After → Pat
  | .sink p _ => p
  | .data p _ _ => p

inductive Exit
  | extTarget (t : Nat)
  | extLeave (γ : Pat)
  | int (π : Pat)
deriving DecidableEq, Repr

structure Row where
  entry : Pat
  exit : Exit
deriving DecidableEq, Repr

structure Hit where
  t : Nat
  ℓ : Layer
deriving DecidableEq, Repr

inductive Item
  | hit (t : Nat) (ℓ : Layer)
  | start (r : Row) (ℓ : Layer)
deriving DecidableEq, Repr

def Item.layer : Item → Layer
  | .hit _ ℓ => ℓ
  | .start _ ℓ => ℓ

structure Sys where
  body : List Rule
  after : List After
  rows : List Row
  confirmed : List Nat
  FL : Nat
  init : List Val

def applyMove (α β : List Nat) (v : Val) : Option Val :=
  if α.isPrefixOf v.path then some ⟨β ++ v.path.drop α.length, v.tail, v.layer⟩
  else match v.tail with
    | .any => if v.path.isPrefixOf α then some ⟨β, .any, .D⟩ else none
    | .exact => none

def limit (FL : Nat) (v : Val) : Val :=
  if FL + 1 < v.path.length then ⟨v.path.take (FL + 1), .any, .D⟩ else v

def grows : Rule → Bool
  | .move α β _ => decide (α.length < β.length)
  | .sink _ _ => false

def gateR (g : Val → Option Val) (r : Rule) (o : Val) : Option Val :=
  if grows r then g o else some o

def admitted (S : Sys) (v : Val) : Bool := S.rows.any (fun r => meetsP r.entry v.pat)

def dataLayer (b : Nat) (l : Val) : Layer :=
  match l.layer, l.tail with
  | .N, .exact => if depth l.path ≤ b then .N else .D
  | _, _ => .D

def afterHit1 (l : Val) : After → Option Hit
  | .sink pat t => if meetsP pat l.pat then some ⟨t, l.layer⟩ else none
  | .data pat b t => if meetsP pat l.pat then some ⟨t, dataLayer b l⟩ else none

def afterHits (S : Sys) (l : Val) : List Hit := S.after.filterMap (afterHit1 l)

def suppressed (S : Sys) (h : Hit) : Bool :=
  match h.ℓ with
  | .N => S.confirmed.contains h.t
  | .D => false

def visible (S : Sys) (h : Hit) : Option Item := if suppressed S h then none else some (.hit h.t h.ℓ)

/-- ENC family: after consumers seen by the value at the leave port (one step), N hits of confirmed
targets suppressed. -/
def enc (S : Sys) (v : Val) : List Item := (afterHits S v).filterMap (visible S)

def starts (S : Sys) (v : Val) : List (Row × Layer) :=
  (S.rows.filter (fun r => meetsP r.entry v.pat)).map (fun r => (r, v.layer))

/-- CUR: ENC ∪ REPEAT. -/
def obsCUR (S : Sys) (v : Val) : List Item := enc S v ++ (starts S v).map (fun s => .start s.1 s.2)

/-- K1L: ENC only. -/
def obsK1L (S : Sys) (v : Val) : List Item := enc S v

def sigLayer (ℓ : Layer) (b : Nat) (P Q : Pat) : Layer :=
  match ℓ with
  | .N => if depth (meetPath P Q) ≤ b then .N else .D
  | .D => .D

def sigHit1 (γ : Pat) (ℓ : Layer) : After → Option Hit
  | .sink pat t => if meetsP pat γ then some ⟨t, ℓ⟩ else none
  | .data pat b t => if meetsP pat γ then some ⟨t, sigLayer ℓ b pat γ⟩ else none

def encSig (S : Sys) (γ : Pat) (ℓ : Layer) : List Item := (S.after.filterMap (sigHit1 γ ℓ)).filterMap (visible S)

def extObs (S : Sys) (e : Exit) (ℓ : Layer) : List Item :=
  match e with
  | .extTarget t => (visible S ⟨t, ℓ⟩).toList
  | .extLeave γ => encSig S γ ℓ
  | .int _ => []

/-- V2N: own exit of each admitting row. -/
def obsV2N (S : Sys) (v : Val) : List Item :=
  enc S v ++ (starts S v).flatMap (fun s => extObs S s.1.exit s.2)

/-- V2: transitive exits through a row table `tbl` (closed under int edges). -/
def obsV2 (S : Sys) (tbl : Row → List Row) (v : Val) : List Item :=
  enc S v ++ (starts S v).flatMap (fun s => (tbl s.1).flatMap (fun r => extObs S r.exit s.2))

def succRows (rows : List Row) (r : Row) : List Row :=
  match r.exit with
  | .int π => rows.filter (fun r2 => meetsP r2.entry π)
  | _ => []

def addNew {α : Type} [DecidableEq α] (xs ys : List α) : List α :=
  ys.foldl (fun acc y => if acc.contains y then acc else acc ++ [y]) xs

def reachFuel (rows : List Row) : Nat → List Row → List Row
  | 0, acc => acc
  | n + 1, acc => reachFuel rows n (addNew acc (acc.flatMap (succRows rows)))

def reachTbl (rows : List Row) (r : Row) : List Row := reachFuel rows (rows.length + 1) [r]

def closedTable (rows : List Row) (tbl : Row → List Row) : Bool :=
  rows.all (fun r => (tbl r).contains r && (tbl r).all (fun r' => (succRows rows r').all (fun r2 => (tbl r).contains r2)))

/-! Cuts and the first-safe-cut restriction. -/
def cut (v : Val) (j : Nat) : Val := ⟨v.path.take (j + 1), .any, .D⟩

def obsEq (a b : List Item) : Bool := a.all (b.contains ·) && b.all (a.contains ·)

def firstAccepted (acc : Nat → Bool) : List Nat → Option Nat
  | [] => none
  | j :: js => if acc j then some j else firstAccepted acc js

def cutDepths (v : Val) : List Nat := List.range' 1 (depth v.path - 1)

def accepts (obs : Val → List Item) (v : Val) (j : Nat) : Bool := obsEq (obs (cut v j)) (obs v)

def firstCut (obs : Val → List Item) (v : Val) : Val :=
  match firstAccepted (accepts obs v) (cutDepths v) with
  | none => v
  | some j => cut v j

def restrict (obs : Val → List Item) (v : Val) : Option Val :=
  if (obs v).isEmpty then none else some (firstCut obs v)

/-! Executable run. -/
def outsRep (S : Sys) (g : Val → Option Val) (v : Val) : List Val :=
  if admitted S v then
    S.body.filterMap (fun r => match r with
      | .move α β .rep => (applyMove α β v).bind (fun o => gateR g r (limit S.FL o))
      | _ => none)
  else []

def outsLeave (S : Sys) (g : Val → Option Val) (v : Val) : List Val :=
  if admitted S v then
    S.body.filterMap (fun r => match r with
      | .move α β .leave => (applyMove α β v).bind (fun o => gateR g r (limit S.FL o))
      | _ => none)
  else []

def runFuel (S : Sys) (g : Val → Option Val) : Nat → List Val × List Val
  | 0 => (S.init, [])
  | n + 1 =>
      let st := runFuel S g n
      (addNew st.1 (st.1.flatMap (outsRep S g)), addNew st.2 (st.1.flatMap (outsLeave S g)))

def inLoopHits (S : Sys) (v : Val) : List Hit :=
  if admitted S v then
    S.body.filterMap (fun r => match r with
      | .sink pat t => if meetsP pat v.pat then some ⟨t, v.layer⟩ else none
      | _ => none)
  else []

def hitsOf (S : Sys) (st : List Val × List Val) : List Hit :=
  st.1.flatMap (inLoopHits S) ++ st.2.flatMap (afterHits S)

def closedSt (S : Sys) (g : Val → Option Val) (st : List Val × List Val) : Bool :=
  (st.1.flatMap (outsRep S g)).all (st.1.contains ·) &&
  (st.1.flatMap (outsLeave S g)).all (st.2.contains ·)

def refGate : Val → Option Val := some

/-! K1S: read-only closure under saved rules. -/
def repOutsU (S : Sys) (saved : List Rule) (v : Val) : List Val :=
  saved.filterMap (fun r => match r with
    | .move α β .rep => (applyMove α β v).map (limit S.FL)
    | _ => none)

def leaveOutsU (S : Sys) (saved : List Rule) (v : Val) : List Val :=
  saved.filterMap (fun r => match r with
    | .move α β .leave => (applyMove α β v).map (limit S.FL)
    | _ => none)

def closureFuel (S : Sys) (saved : List Rule) : Nat → List Val → List Val
  | 0, vs => vs
  | n + 1, vs => closureFuel S saved n (addNew vs (vs.flatMap (repOutsU S saved)))

def sinkItems (S : Sys) (saved : List Rule) (u : Val) : List Item :=
  saved.filterMap (fun r => match r with
    | .sink pat t => if meetsP pat u.pat then visible S ⟨t, u.layer⟩ else none
    | _ => none)

def obsK1S (S : Sys) (saved : List Rule) (v : Val) : List Item :=
  let cl := closureFuel S saved (2 * S.FL + 4) [v]
  cl.flatMap (enc S) ++ (cl.flatMap (leaveOutsU S saved)).flatMap (enc S) ++ cl.flatMap (sinkItems S saved)

/-! Backward pullback rows. -/
def limitPat (K : Nat) (P : Pat) : Pat := if K < P.path.length then ⟨P.path.take K, .any⟩ else P

def unlimitPats (K : Nat) (P : Pat) : List Pat :=
  if K ≤ P.path.length then [P, ⟨P.path.take K, .any⟩] else [P]

def prefixIdx (t : Tail) (s : List Nat) : List Nat :=
  (List.range (s.length + 1)).filter (fun i => match t with | .exact => true | .any => decide (i < s.length))

def preCover0 (α β : List Nat) (P : Pat) : List (Pat × Pat) :=
  (if β.isPrefixOf P.path then
     let s := P.path.drop β.length
     (⟨α ++ s, P.tail⟩, P) ::
       (prefixIdx P.tail s).map (fun i => (⟨α ++ s.take i, .exact⟩, ⟨β ++ s.take i, .any⟩))
   else []) ++
  (match P.tail with
   | .any => if P.path.isPrefixOf β && decide (P.path.length < β.length) then [(⟨α, .any⟩, ⟨β, .any⟩)] else []
   | .exact => []) ++
  (if meetsP P ⟨β, .any⟩ then [(⟨α, .exact⟩, ⟨β, .any⟩)] else [])

def preCover (FL : Nat) (α β : List Nat) (P : Pat) : List (Pat × Pat) :=
  (unlimitPats (FL + 1) P).flatMap (fun P' => (preCover0 α β P').map (fun q => (q.1, limitPat (FL + 1) q.2)))

def seedRows (body : List Rule) (after : List After) (FL : Nat) : List Row :=
  body.flatMap (fun r => match r with
    | .sink pat t => [⟨limitPat (FL + 1) pat, .extTarget t⟩]
    | .move α β .leave => after.flatMap (fun c => (preCover FL α β c.pat).map (fun q => ⟨limitPat (FL + 1) q.1, .extLeave q.2⟩))
    | .move _ _ .rep => [])

def stepRows (body : List Rule) (FL : Nat) (rows : List Row) : List Row :=
  body.flatMap (fun r => match r with
    | .move α β .rep => rows.flatMap (fun r2 => (preCover FL α β r2.entry).map (fun q => ⟨limitPat (FL + 1) q.1, .int q.2⟩))
    | _ => [])

def pullbackFuel (body : List Rule) (FL : Nat) : Nat → List Row → List Row
  | 0, rows => rows
  | n + 1, rows => pullbackFuel body FL n (addNew rows (stepRows body FL rows))

def pullbackRows (body : List Rule) (after : List After) (FL fuel : Nat) : List Row :=
  pullbackFuel body FL fuel (addNew [] (seedRows body after FL))

def backClosed (body : List Rule) (after : List After) (FL : Nat) (rows : List Row) : Bool :=
  body.all (fun r => match r with
    | .sink pat t => rows.any (fun row => coversP row.entry pat && decide (row.exit = .extTarget t))
    | .move α β .leave => after.all (fun c => (preCover FL α β c.pat).all (fun q =>
        rows.any (fun row => coversP row.entry q.1 && match row.exit with
          | .extLeave γ => coversP γ q.2
          | _ => false)))
    | .move α β .rep => rows.all (fun r2 => (preCover FL α β r2.entry).all (fun q =>
        rows.any (fun row => coversP row.entry q.1 && match row.exit with
          | .int π => coversP π q.2
          | _ => false))))

/-! ## Pattern semantics -/

def Pat.mem (P : Pat) (s : List Nat) : Prop :=
  match P.tail with
  | .exact => s = P.path
  | .any => P.path <+: s

theorem Pat.mem_prefix {P : Pat} {s : List Nat} (h : P.mem s) : P.path <+: s := by
  obtain ⟨p, tp⟩ := P
  cases tp
  · simp only [Pat.mem] at h; subst h; exact List.prefix_refl _
  · exact h

theorem Pat.mem_self (P : Pat) : P.mem P.path := by
  obtain ⟨p, tp⟩ := P
  cases tp
  · rfl
  · exact List.prefix_refl p

theorem meetsP_iff (P Q : Pat) : meetsP P Q = true ↔ ∃ s, P.mem s ∧ Q.mem s := by
  obtain ⟨p, tp⟩ := P
  obtain ⟨q, tq⟩ := Q
  cases tp <;> cases tq <;>
    simp only [meetsP, Pat.mem, beq_iff_eq, List.isPrefixOf_iff_prefix, Bool.or_eq_true]
  · constructor
    · intro h; exact ⟨p, rfl, h⟩
    · rintro ⟨s, h1, h2⟩; rw [← h1, ← h2]
  · constructor
    · intro h; exact ⟨p, rfl, h⟩
    · rintro ⟨s, h1, h2⟩; rw [h1] at h2; exact h2
  · constructor
    · intro h; exact ⟨q, h, rfl⟩
    · rintro ⟨s, h1, h2⟩; rw [h2] at h1; exact h1
  · constructor
    · rintro (h | h)
      · exact ⟨q, h, List.prefix_refl q⟩
      · exact ⟨p, List.prefix_refl p, h⟩
    · rintro ⟨s, h1, h2⟩; exact List.prefix_or_prefix_of_prefix h1 h2

theorem coversP_sound {P Q : Pat} (h : coversP P Q = true) : ∀ s, Q.mem s → P.mem s := by
  obtain ⟨p, tp⟩ := P
  obtain ⟨q, tq⟩ := Q
  intro s hs
  cases tp <;> cases tq <;>
    simp only [coversP, Pat.mem, beq_iff_eq, List.isPrefixOf_iff_prefix, Bool.false_eq_true] at h hs ⊢
  · rw [hs, h]
  · rw [hs]; exact h
  · exact h.trans hs

theorem coversP_refl (P : Pat) : coversP P P = true := by
  obtain ⟨p, tp⟩ := P
  cases tp
  · show (p == p) = true
    exact beq_iff_eq.mpr rfl
  · show p.isPrefixOf p = true
    exact List.isPrefixOf_iff_prefix.mpr (List.prefix_refl p)

theorem coversP_trans {A B C : Pat} (h1 : coversP A B = true) (h2 : coversP B C = true) :
    coversP A C = true := by
  obtain ⟨pa, ta⟩ := A
  obtain ⟨pb, tb⟩ := B
  obtain ⟨pc, tc⟩ := C
  cases ta <;> cases tb <;> cases tc <;>
    simp only [coversP, beq_iff_eq, List.isPrefixOf_iff_prefix, Bool.false_eq_true] at h1 h2 ⊢
  all_goals first | (rw [h1, h2]) | exact h1.trans h2 | (rw [← h2]; exact h1)

theorem meetsP_comm (P Q : Pat) : meetsP P Q = meetsP Q P := by
  apply Bool.eq_iff_iff.mpr
  rw [meetsP_iff, meetsP_iff]
  constructor <;> rintro ⟨s, h1, h2⟩ <;> exact ⟨s, h2, h1⟩

/-- Meeting is monotone in a covering pattern. -/
theorem meetsP_mono {P U V : Pat} (hc : coversP U V = true) (hm : meetsP P V = true) :
    meetsP P U = true := by
  rw [meetsP_iff] at hm ⊢
  obtain ⟨s, h1, h2⟩ := hm
  exact ⟨s, h1, coversP_sound hc s h2⟩

theorem meetsP_mono_left {P U V : Pat} (hc : coversP U V = true) (hm : meetsP V P = true) :
    meetsP U P = true := by
  rw [meetsP_comm] at hm ⊢; exact meetsP_mono hc hm

theorem coversP_exact_prefix {γ : Pat} {l : Val} (hc : coversP γ l.pat = true) (he : l.tail = .exact) :
    γ.path <+: l.path := by
  have hm : l.pat.mem l.path := by simp [Val.pat, Pat.mem, he]
  exact Pat.mem_prefix (coversP_sound hc _ hm)

theorem meetsP_exact_prefix {P : Pat} {l : Val} (hm : meetsP P l.pat = true) (he : l.tail = .exact) :
    P.path <+: l.path := by
  rw [meetsP_iff] at hm
  obtain ⟨s, h1, h2⟩ := hm
  have : s = l.path := by simpa [Val.pat, Pat.mem, he] using h2
  subst this; exact Pat.mem_prefix h1

/-! ## Limit -/

theorem limit_pat (FL : Nat) (v : Val) : (limit FL v).pat = limitPat (FL + 1) v.pat := by
  unfold limit limitPat Val.pat
  split <;> rfl

theorem take_prefix_take {q : List Nat} {m n : Nat} (h : m ≤ n) : q.take m <+: q.take n := by
  have : q.take m = (q.take n).take m := by rw [List.take_take, Nat.min_eq_left h]
  rw [this]; exact List.take_prefix _ _

theorem limitPat_covers (K : Nat) (P : Pat) : coversP (limitPat K P) P = true := by
  unfold limitPat
  split
  · simp [coversP, List.isPrefixOf_iff_prefix, List.take_prefix]
  · exact coversP_refl P

theorem limitPat_mono (K : Nat) {P Q : Pat} (h : coversP P Q = true) :
    coversP (limitPat K P) (limitPat K Q) = true := by
  obtain ⟨p, tp⟩ := P
  obtain ⟨q, tq⟩ := Q
  cases tp
  · cases tq
    · simp only [coversP, beq_iff_eq] at h
      subst h; exact coversP_refl _
    · simp [coversP] at h
  · simp only [coversP, List.isPrefixOf_iff_prefix] at h
    have hl := h.length_le
    unfold limitPat
    simp only
    by_cases hq : K < q.length <;> by_cases hp : K < p.length <;> simp only [hq, hp, ↓reduceIte]
    · simp only [coversP, List.isPrefixOf_iff_prefix]
      rw [List.prefix_iff_eq_take.mp h, List.take_take, Nat.min_eq_left (Nat.le_of_lt hp)]
      exact List.prefix_refl _
    · simp only [coversP, List.isPrefixOf_iff_prefix]
      exact List.prefix_take_iff.mpr ⟨h, Nat.le_of_not_lt hp⟩
    · exact absurd (Nat.lt_of_lt_of_le hp hl) hq
    · cases tq <;> simp only [coversP, List.isPrefixOf_iff_prefix] <;> exact h

theorem limit_covers (FL : Nat) (v : Val) : coversP (limit FL v).pat v.pat = true := by
  rw [limit_pat]; exact limitPat_covers _ _

theorem limit_mono (FL : Nat) {u v : Val} (h : coversP u.pat v.pat = true) :
    coversP (limit FL u).pat (limit FL v).pat = true := by
  rw [limit_pat, limit_pat]; exact limitPat_mono _ h

theorem limit_layer {FL : Nat} {o : Val} (h : (limit FL o).layer = .N) : o.layer = .N ∧ limit FL o = o := by
  unfold limit at h ⊢
  by_cases hc : FL + 1 < o.path.length
  · simp [hc] at h
  · simp only [hc, ↓reduceIte] at h ⊢; exact ⟨h, trivial⟩

/-! ## Moves -/

theorem applyMove_spec {α β : List Nat} {v o : Val} (h : applyMove α β v = some o) :
    (α <+: v.path ∧ o = ⟨β ++ v.path.drop α.length, v.tail, v.layer⟩) ∨
    (¬ α <+: v.path ∧ v.tail = .any ∧ v.path <+: α ∧ o = ⟨β, .any, .D⟩) := by
  unfold applyMove at h
  by_cases hp : α.isPrefixOf v.path = true
  · simp only [hp, ↓reduceIte, Option.some.injEq] at h
    exact Or.inl ⟨List.isPrefixOf_iff_prefix.mp hp, h.symm⟩
  · simp only [hp, Bool.false_eq_true, ↓reduceIte] at h
    have hp' : ¬ α <+: v.path := fun h' => hp (List.isPrefixOf_iff_prefix.mpr h')
    obtain ⟨vp, vt, vl⟩ := v
    cases vt
    · simp at h
    · simp only at h
      by_cases hq : vp.isPrefixOf α = true
      · simp only [hq, ↓reduceIte, Option.some.injEq] at h
        exact Or.inr ⟨hp', rfl, List.isPrefixOf_iff_prefix.mp hq, h.symm⟩
      · simp [hq] at h

theorem applyMove_layer {α β : List Nat} {v o : Val} (h : applyMove α β v = some o) (hN : o.layer = .N) :
    v.layer = .N := by
  rcases applyMove_spec h with ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩
  · exact hN
  · simp at hN

theorem applyMove_branch1 {α β : List Nat} {v : Val} (h : α <+: v.path) :
    applyMove α β v = some ⟨β ++ v.path.drop α.length, v.tail, v.layer⟩ := by
  unfold applyMove; simp [List.isPrefixOf_iff_prefix.mpr h]

theorem applyMove_branch2 {α β : List Nat} {v : Val} (h1 : ¬ α <+: v.path) (h2 : v.tail = .any)
    (h3 : v.path <+: α) : applyMove α β v = some ⟨β, .any, .D⟩ := by
  unfold applyMove
  have : α.isPrefixOf v.path = false := by
    cases hh : α.isPrefixOf v.path
    · rfl
    · exact absurd (List.isPrefixOf_iff_prefix.mp hh) h1
  obtain ⟨vp, vt, vl⟩ := v
  simp only at h2; subst h2
  simp [this, List.isPrefixOf_iff_prefix.mpr h3]

/-- Moves are monotone: a covering input has a covering output. -/
theorem apply_mono {α β : List Nat} {u v o : Val} (hc : coversP u.pat v.pat = true)
    (h : applyMove α β v = some o) : ∃ ou, applyMove α β u = some ou ∧ coversP ou.pat o.pat = true := by
  obtain ⟨up, ut, ul⟩ := u
  obtain ⟨vp, vt, vl⟩ := v
  cases ut
  · -- exact u: the same path and tail
    cases vt
    · simp only [Val.pat, coversP, beq_iff_eq] at hc
      subst hc
      rcases applyMove_spec h with ⟨h1, rfl⟩ | ⟨_, h2, _, _⟩
      · exact ⟨_, applyMove_branch1 (v := ⟨up, .exact, ul⟩) h1, coversP_refl _⟩
      · simp at h2
    · simp [Val.pat, coversP] at hc
  · simp only [Val.pat, coversP, List.isPrefixOf_iff_prefix] at hc
    rcases applyMove_spec h with ⟨h1, rfl⟩ | ⟨h1, h2, h3, rfl⟩
    · simp only at h1
      rcases List.prefix_or_prefix_of_prefix h1 hc with hαu | huα
      · refine ⟨_, applyMove_branch1 (v := ⟨up, .any, ul⟩) hαu, ?_⟩
        simp only [Val.pat, coversP, List.isPrefixOf_iff_prefix]
        obtain ⟨r, rfl⟩ := hαu
        obtain ⟨t, rfl⟩ := hc
        simp only [List.append_assoc, List.drop_left]
        exact (List.prefix_append_right_inj β).mpr (List.prefix_append _ _)
      · by_cases hαu : α <+: up
        · refine ⟨_, applyMove_branch1 (v := ⟨up, .any, ul⟩) hαu, ?_⟩
          simp only [Val.pat, coversP, List.isPrefixOf_iff_prefix]
          obtain ⟨r, rfl⟩ := hαu
          obtain ⟨t, rfl⟩ := hc
          simp only [List.append_assoc, List.drop_left]
          exact (List.prefix_append_right_inj β).mpr (List.prefix_append _ _)
        · refine ⟨_, applyMove_branch2 (v := ⟨up, .any, ul⟩) hαu rfl huα, ?_⟩
          simp only [Val.pat, coversP, List.isPrefixOf_iff_prefix]
          exact List.prefix_append _ _
    · simp only at h1 h2 h3
      have huα : up <+: α := hc.trans h3
      have hαu : ¬ α <+: up := fun h' => h1 (h'.trans hc)
      exact ⟨_, applyMove_branch2 (v := ⟨up, .any, ul⟩) hαu rfl huα, coversP_refl _⟩

/-! ## Run semantics (inductive) -/

/-- Head values of a run whose growing loop outputs pass the gate `g`. The C2 gate at the head
(`admitted`) applies in every run, also in the reference run. -/
inductive InH (S : Sys) (g : Val → Option Val) : Val → Prop
  | init (v : Val) : v ∈ S.init → InH S g v
  | rep (v : Val) (α β : List Nat) (o w : Val) : InH S g v → admitted S v = true →
      Rule.move α β .rep ∈ S.body → applyMove α β v = some o →
      gateR g (.move α β .rep) (limit S.FL o) = some w → InH S g w

/-- Leave-port values. -/
inductive InLv (S : Sys) (g : Val → Option Val) : Val → Prop
  | leave (v : Val) (α β : List Nat) (o w : Val) : InH S g v → admitted S v = true →
      Rule.move α β .leave ∈ S.body → applyMove α β v = some o →
      gateR g (.move α β .leave) (limit S.FL o) = some w → InLv S g w

/-- Reports: in-loop sink hits of admitted head values, after hits of leave values. -/
inductive IsHit (S : Sys) (g : Val → Option Val) : Hit → Prop
  | inLoop (v : Val) (pat : Pat) (t : Nat) : InH S g v → admitted S v = true →
      Rule.sink pat t ∈ S.body → meetsP pat v.pat = true → IsHit S g ⟨t, v.layer⟩
  | after (l : Val) (h : Hit) : InLv S g l → h ∈ afterHits S l → IsHit S g h

/-- The external hit at the end of a chain: an in-loop sink, or a leave value and its after hit. -/
inductive XHit
  | inSink (t : Nat) (ℓ : Layer)
  | leaveHit (l : Val) (h : Hit)

def XHit.hit : XHit → Hit
  | .inSink t ℓ => ⟨t, ℓ⟩
  | .leaveHit _ h => h

/-- Unrestricted chains from a head value. `gated = true`: every head value on the chain is
admitted by some row (the reference semantics). `gated = false`: no C2 gate (the semantics that S1
talks about). -/
inductive Reach (S : Sys) (gated : Bool) : Val → XHit → Prop
  | sink (v : Val) (pat : Pat) (t : Nat) : (gated = true → admitted S v = true) →
      Rule.sink pat t ∈ S.body → meetsP pat v.pat = true → Reach S gated v (.inSink t v.layer)
  | leave (v : Val) (α β : List Nat) (o : Val) (h : Hit) : (gated = true → admitted S v = true) →
      Rule.move α β .leave ∈ S.body → applyMove α β v = some o →
      h ∈ afterHits S (limit S.FL o) → Reach S gated v (.leaveHit (limit S.FL o) h)
  | step (v : Val) (α β : List Nat) (o : Val) (x : XHit) : (gated = true → admitted S v = true) →
      Rule.move α β .rep ∈ S.body → applyMove α β v = some o →
      Reach S gated (limit S.FL o) x → Reach S gated v x

/-- The future of a loop output, read port-independently (the engine's `observe` ignores the
port): its head future in the reference semantics and its after hits as a leave value. -/
def FutHit (S : Sys) (o : Val) (h : Hit) : Prop :=
  (∃ x, Reach S true o x ∧ x.hit = h) ∨ h ∈ afterHits S o

/-- The future holds a hit of an unconfirmed target (any layer). -/
def UFut (S : Sys) (o : Val) : Prop := ∃ h : Hit, h.t ∉ S.confirmed ∧ FutHit S o h

/-- The future holds an N hit of an unconfirmed target (a NewN report). -/
def NFut (S : Sys) (o : Val) : Prop := ∃ t, t ∉ S.confirmed ∧ FutHit S o ⟨t, .N⟩

/-- G1-G3: what a loop output gate must satisfy. -/
structure GateOK (S : Sys) (g : Val → Option Val) : Prop where
  covers : ∀ o w, g o = some w → coversP w.pat o.pat = true
  drop : ∀ o, g o = none → ¬ UFut S o
  keepN : ∀ o w, g o = some w → NFut S o → w = o

/-! ### Basic lemmas -/

theorem admitted_mono {S : Sys} {u v : Val} (hc : coversP u.pat v.pat = true)
    (h : admitted S v = true) : admitted S u = true := by
  unfold admitted at *
  rw [List.any_eq_true] at *
  obtain ⟨r, hr, hm⟩ := h
  exact ⟨r, hr, meetsP_mono hc hm⟩

def After.target : After → Nat
  | .sink _ t => t
  | .data _ _ t => t

theorem afterHit1_spec {l : Val} {c : After} {h : Hit} (hh : afterHit1 l c = some h) :
    meetsP c.pat l.pat = true ∧ h.t = c.target := by
  cases c with
  | sink pat t =>
    simp only [afterHit1] at hh
    split at hh
    · rename_i hm; simp only [Option.some.injEq] at hh; subst hh; exact ⟨hm, rfl⟩
    · cases hh
  | data pat b t =>
    simp only [afterHit1] at hh
    split at hh
    · rename_i hm; simp only [Option.some.injEq] at hh; subst hh; exact ⟨hm, rfl⟩
    · cases hh

theorem afterHit1_mono {u v : Val} {c : After} {h : Hit} (hc : coversP u.pat v.pat = true)
    (hh : afterHit1 v c = some h) : ∃ ℓ, afterHit1 u c = some ⟨h.t, ℓ⟩ := by
  obtain ⟨hm, ht⟩ := afterHit1_spec hh
  have hm' := meetsP_mono hc hm
  cases c with
  | sink pat t => exact ⟨u.layer, by simp only [After.pat] at hm'; simp [afterHit1, hm', ht, After.target]⟩
  | data pat b t => exact ⟨dataLayer b u, by simp only [After.pat] at hm'; simp [afterHit1, hm', ht, After.target]⟩

theorem afterHits_mono {S : Sys} {u v : Val} {h : Hit} (hc : coversP u.pat v.pat = true)
    (hh : h ∈ afterHits S v) : ∃ ℓ, (⟨h.t, ℓ⟩ : Hit) ∈ afterHits S u := by
  unfold afterHits at *
  rw [List.mem_filterMap] at hh
  obtain ⟨c, hcm, hc1⟩ := hh
  obtain ⟨ℓ, h1⟩ := afterHit1_mono hc hc1
  exact ⟨ℓ, List.mem_filterMap.mpr ⟨c, hcm, h1⟩⟩

theorem afterHit1_layer {l : Val} {c : After} {h : Hit} (hh : afterHit1 l c = some h)
    (hN : h.ℓ = .N) : l.layer = .N := by
  cases c with
  | sink pat t =>
    simp only [afterHit1] at hh
    split at hh
    · simp only [Option.some.injEq] at hh; subst hh; exact hN
    · cases hh
  | data pat b t =>
    simp only [afterHit1] at hh
    split at hh
    · simp only [Option.some.injEq] at hh; subst hh
      simp only [dataLayer] at hN
      obtain ⟨lp, lt, ll⟩ := l
      cases ll <;> cases lt <;> simp_all
    · cases hh

theorem afterHits_layer {S : Sys} {l : Val} {h : Hit} (hh : h ∈ afterHits S l) (hN : h.ℓ = .N) :
    l.layer = .N := by
  unfold afterHits at hh
  obtain ⟨c, _, hc1⟩ := List.mem_filterMap.mp hh
  exact afterHit1_layer hc1 hN

theorem reach_admitted {S : Sys} {v : Val} {x : XHit} (hR : Reach S true v x) : admitted S v = true := by
  cases hR with
  | sink _ _ _ h _ _ => exact h rfl
  | leave _ _ _ _ _ h _ _ _ => exact h rfl
  | step _ _ _ _ _ h _ _ _ => exact h rfl

theorem reach_ungate {S : Sys} {v : Val} {x : XHit} (hR : Reach S true v x) : Reach S false v x := by
  induction hR with
  | sink v pat t _ hmem hm => exact Reach.sink v pat t (fun h => by cases h) hmem hm
  | leave v α β o h _ hmem happ hh => exact Reach.leave v α β o h (fun h => by cases h) hmem happ hh
  | step v α β o x _ hmem happ _ ih => exact Reach.step v α β o x (fun h => by cases h) hmem happ ih

theorem reach_layer {S : Sys} {b : Bool} {v : Val} {x : XHit} (hR : Reach S b v x) :
    x.hit.ℓ = .N → v.layer = .N := by
  induction hR with
  | sink v pat t _ _ _ => intro h; exact h
  | leave v α β o h _ _ happ hh =>
    intro hN
    exact applyMove_layer happ (limit_layer (afterHits_layer hh hN)).1
  | step v α β o x _ _ happ _ ih =>
    intro hN
    exact applyMove_layer happ (limit_layer (ih hN)).1

theorem reach_leave_hit {S : Sys} {b : Bool} {v : Val} {x : XHit} (hR : Reach S b v x) :
    ∀ l h, x = .leaveHit l h → h ∈ afterHits S l := by
  induction hR with
  | sink => intro l h hx; cases hx
  | leave v α β o h _ _ _ hh => intro l h' hx; cases hx; exact hh
  | step v α β o x _ _ _ _ ih => exact ih

/-- Chains are monotone in a covering start value (the target is kept, the layer may drop). -/
theorem reach_mono {S : Sys} {v : Val} {x : XHit} (hR : Reach S true v x) :
    ∀ u, coversP u.pat v.pat = true → ∃ x', Reach S true u x' ∧ x'.hit.t = x.hit.t := by
  induction hR with
  | sink v pat t hadm hmem hm =>
    intro u hc
    exact ⟨_, Reach.sink u pat t (fun _ => admitted_mono hc (hadm rfl)) hmem (meetsP_mono hc hm), rfl⟩
  | leave v α β o h hadm hmem happ hh =>
    intro u hc
    obtain ⟨ou, hou, hcov⟩ := apply_mono hc happ
    obtain ⟨ℓ, hh'⟩ := afterHits_mono (limit_mono S.FL hcov) hh
    exact ⟨_, Reach.leave u α β ou _ (fun _ => admitted_mono hc (hadm rfl)) hmem hou hh', rfl⟩
  | step v α β o x hadm hmem happ _ ih =>
    intro u hc
    obtain ⟨ou, hou, hcov⟩ := apply_mono hc happ
    obtain ⟨x', hR', ht⟩ := ih _ (limit_mono S.FL hcov)
    exact ⟨x', Reach.step u α β ou x' (fun _ => admitted_mono hc (hadm rfl)) hmem hou hR', ht⟩

theorem gateR_none {g : Val → Option Val} {r : Rule} {o : Val} (h : gateR g r o = none) : g o = none := by
  unfold gateR at h
  split at h
  · exact h
  · cases h

theorem gateR_covers {S : Sys} {g : Val → Option Val} (hg : GateOK S g) {r : Rule} {o w : Val}
    (h : gateR g r o = some w) : coversP w.pat o.pat = true := by
  unfold gateR at h
  split at h
  · exact hg.covers o w h
  · cases h; exact coversP_refl _

theorem gateR_keepN {S : Sys} {g : Val → Option Val} (hg : GateOK S g) {r : Rule} {o w : Val}
    (h : gateR g r o = some w) (hn : NFut S o) : w = o := by
  unfold gateR at h
  split at h
  · exact hg.keepN o w h hn
  · cases h; rfl

theorem gateR_ref (r : Rule) (o : Val) : gateR refGate r o = some o := by
  unfold gateR refGate; split <;> rfl

/-! ### Generic soundness of a loop output gate (T-gen) -/

theorem soundA {S : Sys} {g : Val → Option Val} (hg : GateOK S g) {v : Val} {x : XHit}
    (hR : Reach S true v x) :
    x.hit.t ∉ S.confirmed → ∀ u, InH S g u → coversP u.pat v.pat = true →
      ∃ ℓ, IsHit S g ⟨x.hit.t, ℓ⟩ := by
  induction hR with
  | sink v pat t hadm hmem hm =>
    intro _ u hu hc
    exact ⟨u.layer, IsHit.inLoop u pat t hu (admitted_mono hc (hadm rfl)) hmem (meetsP_mono hc hm)⟩
  | leave v α β o h hadm hmem happ hh =>
    intro hconf u hu hc
    obtain ⟨ou, hou, hcov⟩ := apply_mono hc happ
    have hlc := limit_mono S.FL hcov
    obtain ⟨ℓ1, hh1⟩ := afterHits_mono hlc hh
    cases hgate : gateR g (.move α β .leave) (limit S.FL ou) with
    | none => exact absurd ⟨⟨h.t, ℓ1⟩, hconf, Or.inr hh1⟩ (hg.drop _ (gateR_none hgate))
    | some w =>
      obtain ⟨ℓ2, hh2⟩ := afterHits_mono (gateR_covers hg hgate) hh1
      exact ⟨ℓ2, IsHit.after w _ (InLv.leave u α β ou w hu (admitted_mono hc (hadm rfl)) hmem hou hgate) hh2⟩
  | step v α β o x hadm hmem happ hR ih =>
    intro hconf u hu hc
    obtain ⟨ou, hou, hcov⟩ := apply_mono hc happ
    have hlc := limit_mono S.FL hcov
    cases hgate : gateR g (.move α β .rep) (limit S.FL ou) with
    | none =>
      obtain ⟨x', hR', ht'⟩ := reach_mono hR _ hlc
      exact absurd ⟨x'.hit, by rw [ht']; exact hconf, Or.inl ⟨x', hR', rfl⟩⟩ (hg.drop _ (gateR_none hgate))
    | some w =>
      exact ih hconf w (InH.rep u α β ou w hu (admitted_mono hc (hadm rfl)) hmem hou hgate)
        (coversP_trans (gateR_covers hg hgate) hlc)

theorem soundB {S : Sys} {g : Val → Option Val} (hg : GateOK S g) {v : Val} {x : XHit}
    (hR : Reach S true v x) :
    ∀ t, x.hit = ⟨t, .N⟩ → t ∉ S.confirmed → InH S g v → IsHit S g ⟨t, .N⟩ := by
  induction hR with
  | sink v pat t' hadm hmem hm =>
    intro t hx _ hv
    simp only [XHit.hit, Hit.mk.injEq] at hx
    obtain ⟨rfl, hl⟩ := hx
    rw [← hl]; exact IsHit.inLoop v pat t' hv (hadm rfl) hmem hm
  | leave v α β o h hadm hmem happ hh =>
    intro t hx hconf hv
    simp only [XHit.hit] at hx; subst hx
    cases hgate : gateR g (.move α β .leave) (limit S.FL o) with
    | none => exact absurd ⟨⟨t, .N⟩, hconf, Or.inr hh⟩ (hg.drop _ (gateR_none hgate))
    | some w =>
      have hw : w = limit S.FL o := gateR_keepN hg hgate ⟨t, hconf, Or.inr hh⟩
      subst hw
      exact IsHit.after _ _ (InLv.leave v α β o _ hv (hadm rfl) hmem happ hgate) hh
  | step v α β o x hadm hmem happ hR ih =>
    intro t hx hconf hv
    cases hgate : gateR g (.move α β .rep) (limit S.FL o) with
    | none => exact absurd ⟨⟨t, .N⟩, hconf, Or.inl ⟨x, hR, hx⟩⟩ (hg.drop _ (gateR_none hgate))
    | some w =>
      have hw : w = limit S.FL o := gateR_keepN hg hgate ⟨t, hconf, Or.inl ⟨x, hR, hx⟩⟩
      subst hw
      exact ih t hx hconf (InH.rep v α β o _ hv (hadm rfl) hmem happ hgate)

theorem ref_inH_reach {S : Sys} {v : Val} (hv : InH S refGate v) :
    ∀ x, Reach S true v x → ∃ v0 ∈ S.init, Reach S true v0 x := by
  induction hv with
  | init v hv => intro x hR; exact ⟨v, hv, hR⟩
  | rep v α β o w _ hadm hmem happ hgate ih =>
    intro x hR
    rw [gateR_ref] at hgate
    obtain rfl : limit S.FL o = w := Option.some.inj hgate
    exact ih x (Reach.step v α β o x (fun _ => hadm) hmem happ hR)

theorem ref_hit_reach {S : Sys} {h : Hit} (hh : IsHit S refGate h) :
    ∃ v0 ∈ S.init, ∃ x, Reach S true v0 x ∧ x.hit = h := by
  cases hh with
  | inLoop v pat t hv hadm hmem hm =>
    obtain ⟨v0, h0, hR⟩ := ref_inH_reach hv _ (Reach.sink v pat t (fun _ => hadm) hmem hm)
    exact ⟨v0, h0, _, hR, rfl⟩
  | after l h hl hh =>
    cases hl with
    | leave v α β o w hv hadm hmem happ hgate =>
      rw [gateR_ref] at hgate
      obtain rfl : limit S.FL o = l := Option.some.inj hgate
      obtain ⟨v0, h0, hR⟩ := ref_inH_reach hv _ (Reach.leave v α β o h (fun _ => hadm) hmem happ hh)
      exact ⟨v0, h0, _, hR, rfl⟩

/-- **T-gen.** A gate with G1-G3 loses no report of an unconfirmed target (any layer), and keeps every
NewN report, relative to the reference run (no loop output restriction, same C2 gate). -/
theorem gate_sound {S : Sys} {g : Val → Option Val} (hg : GateOK S g) :
    (∀ h, IsHit S refGate h → h.t ∉ S.confirmed → ∃ ℓ, IsHit S g ⟨h.t, ℓ⟩) ∧
    (∀ t, IsHit S refGate ⟨t, .N⟩ → t ∉ S.confirmed → IsHit S g ⟨t, .N⟩) := by
  constructor
  · intro h hh hconf
    obtain ⟨v0, h0, x, hR, hx⟩ := ref_hit_reach hh
    subst hx
    exact soundA hg hR hconf v0 (InH.init v0 h0) (coversP_refl _)
  · intro t hh hconf
    obtain ⟨v0, h0, x, hR, hx⟩ := ref_hit_reach hh
    exact soundB hg hR t hx hconf (InH.init v0 h0)

/-! ### The first-safe-cut restriction -/

theorem firstAccepted_some {acc : Nat → Bool} {L : List Nat} {j : Nat}
    (h : firstAccepted acc L = some j) : acc j = true ∧ j ∈ L := by
  induction L with
  | nil => cases h
  | cons k L ih =>
    simp only [firstAccepted] at h
    split at h
    · rename_i hk; cases h; exact ⟨hk, List.mem_cons_self⟩
    · exact ⟨(ih h).1, List.mem_cons_of_mem _ (ih h).2⟩

theorem firstCut_cases (obs : Val → List Item) (v : Val) :
    firstCut obs v = v ∨ ∃ j, firstCut obs v = cut v j ∧ accepts obs v j = true := by
  unfold firstCut
  split
  · exact Or.inl rfl
  · rename_i j hj; exact Or.inr ⟨j, rfl, (firstAccepted_some hj).1⟩

theorem cut_covers (v : Val) (j : Nat) : coversP (cut v j).pat v.pat = true := by
  simp [cut, Val.pat, coversP, List.isPrefixOf_iff_prefix, List.take_prefix]

theorem obsEq_iff {a b : List Item} : obsEq a b = true ↔ (∀ i ∈ a, i ∈ b) ∧ (∀ i ∈ b, i ∈ a) := by
  simp [obsEq, List.all_eq_true]

theorem restrict_gateOK {S : Sys} (obs : Val → List Item)
    (hDrop : ∀ o, obs o = [] → ¬ UFut S o)
    (hN : ∀ o, NFut S o → ∃ i ∈ obs o, i.layer = .N)
    (hD : ∀ v, v.layer = .D → ∀ i ∈ obs v, i.layer = .D) : GateOK S (restrict obs) where
  covers := by
    intro o w h
    unfold restrict at h
    split at h
    · cases h
    · obtain rfl := Option.some.inj h
      rcases firstCut_cases obs o with h1 | ⟨j, h1, _⟩
      · rw [h1]; exact coversP_refl _
      · rw [h1]; exact cut_covers o j
  drop := by
    intro o h
    unfold restrict at h
    split at h
    · rename_i he; exact hDrop o (List.isEmpty_iff.mp he)
    · cases h
  keepN := by
    intro o w h hn
    unfold restrict at h
    split at h
    · cases h
    · obtain rfl := Option.some.inj h
      rcases firstCut_cases obs o with h1 | ⟨j, h1, hacc⟩
      · exact h1
      · exfalso
        obtain ⟨i, hi, hl⟩ := hN o hn
        have hi' : i ∈ obs (cut o j) := (obsEq_iff.mp hacc).2 i hi
        have := hD (cut o j) rfl i hi'
        rw [hl] at this; cases this

/-! ### ENC family -/

theorem suppressed_false {S : Sys} {h : Hit} (hc : h.t ∉ S.confirmed) : suppressed S h = false := by
  unfold suppressed
  cases h.ℓ
  · simp only [Bool.eq_false_iff]; intro hh; exact hc (List.contains_iff_mem.mp hh)
  · rfl

theorem visible_of {S : Sys} {h : Hit} (hc : h.t ∉ S.confirmed) : visible S h = some (.hit h.t h.ℓ) := by
  simp [visible, suppressed_false hc]

theorem visible_spec {S : Sys} {h : Hit} {i : Item} (hv : visible S h = some i) : i = .hit h.t h.ℓ := by
  unfold visible at hv
  split at hv
  · cases hv
  · exact (Option.some.inj hv).symm

theorem enc_of {S : Sys} {o : Val} {h : Hit} (hh : h ∈ afterHits S o) (hc : h.t ∉ S.confirmed) :
    Item.hit h.t h.ℓ ∈ enc S o :=
  List.mem_filterMap.mpr ⟨h, hh, visible_of hc⟩

theorem enc_spec {S : Sys} {v : Val} {i : Item} (hi : i ∈ enc S v) :
    ∃ h ∈ afterHits S v, i = .hit h.t h.ℓ := by
  obtain ⟨h, hh, hv⟩ := List.mem_filterMap.mp hi
  exact ⟨h, hh, visible_spec hv⟩

theorem enc_D {S : Sys} {v : Val} (hD : v.layer = .D) : ∀ i ∈ enc S v, i.layer = .D := by
  intro i hi
  obtain ⟨h, hh, rfl⟩ := enc_spec hi
  simp only [Item.layer]
  cases hl : h.ℓ
  · have := afterHits_layer hh hl; rw [hD] at this; cases this
  · rfl

theorem starts_of {S : Sys} {v : Val} (ha : admitted S v = true) : ∃ r ∈ S.rows, (r, v.layer) ∈ starts S v := by
  unfold admitted at ha
  obtain ⟨r, hr, hm⟩ := List.any_eq_true.mp ha
  exact ⟨r, hr, List.mem_map.mpr ⟨r, List.mem_filter.mpr ⟨hr, hm⟩, rfl⟩⟩

theorem starts_spec {S : Sys} {v : Val} {s : Row × Layer} (hs : s ∈ starts S v) :
    s.1 ∈ S.rows ∧ meetsP s.1.entry v.pat = true ∧ s.2 = v.layer := by
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hs
  obtain ⟨h1, h2⟩ := List.mem_filter.mp hr
  exact ⟨h1, h2, rfl⟩

/-! ## T-CUR -/

theorem cur_gateOK (S : Sys) : GateOK S (restrict (obsCUR S)) := by
  apply restrict_gateOK
  · rintro o hE ⟨h, hconf, hf⟩
    unfold obsCUR at hE
    obtain ⟨hE1, hE2⟩ := List.append_eq_nil_iff.mp hE
    rcases hf with ⟨x, hR, _⟩ | hh
    · obtain ⟨r, _, hs⟩ := starts_of (reach_admitted hR)
      rw [List.map_eq_nil_iff] at hE2
      rw [hE2] at hs; cases hs
    · have := enc_of hh hconf
      rw [hE1] at this; cases this
  · rintro o ⟨t, hconf, hf⟩
    rcases hf with ⟨x, hR, hx⟩ | hh
    · obtain ⟨r, _, hs⟩ := starts_of (reach_admitted hR)
      refine ⟨.start r o.layer, List.mem_append_right _ (List.mem_map.mpr ⟨_, hs, rfl⟩), ?_⟩
      exact reach_layer hR (by rw [hx])
    · exact ⟨_, List.mem_append_left _ (enc_of hh hconf), rfl⟩
  · intro v hD i hi
    rcases List.mem_append.mp hi with hi | hi
    · exact enc_D hD i hi
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hi
      rw [(starts_spec hs).2.2]; exact hD

/-- **T-CUR.** The current observation (ENC ∪ REPEAT) loses no report of an unconfirmed target and
keeps every NewN report. No demand-completeness assumption is needed: REPEAT is the C2 gate itself. -/
theorem T_CUR (S : Sys) :
    (∀ h, IsHit S refGate h → h.t ∉ S.confirmed → ∃ ℓ, IsHit S (restrict (obsCUR S)) ⟨h.t, ℓ⟩) ∧
    (∀ t, IsHit S refGate ⟨t, .N⟩ → t ∉ S.confirmed → IsHit S (restrict (obsCUR S)) ⟨t, .N⟩) :=
  gate_sound (cur_gateOK S)

/-! ## Demand completeness S1 and the row signature V2 -/

/-- Transitive exits of a row: its own exit, or (through an int exit π at the repeat port) the
transitive exits of any row whose entry meets π. -/
inductive TExit (rows : List Row) : Row → Exit → Prop
  | own (r : Row) : TExit rows r r.exit
  | via (r : Row) (π : Pat) (r2 : Row) (e : Exit) : r.exit = .int π → r2 ∈ rows →
      meetsP r2.entry π = true → TExit rows r2 e → TExit rows r e

/-- An exit describes an external hit: the same in-loop target, or a leave pattern that covers the
actual leave value. -/
def Matches : Exit → XHit → Prop
  | .extTarget t, .inSink t' _ => t = t'
  | .extLeave γ, .leaveHit l _ => coversP γ l.pat = true
  | _, _ => False

/-- **S1** (demand completeness): for every head value and every ungated chain to an external hit,
some row admits the value and has a transitive exit that describes the hit. -/
def S1 (S : Sys) : Prop :=
  ∀ v x, Reach S false v x →
    ∃ r ∈ S.rows, meetsP r.entry v.pat = true ∧ ∃ e, TExit S.rows r e ∧ Matches e x

/-- Under S1 the C2 gate at the head loses nothing: every ungated chain is a gated chain, so the
reference run (gated) has every hit of the ungated semantics. -/
theorem S1_gate_complete {S : Sys} (hS1 : S1 S) {v : Val} {x : XHit} (hR : Reach S false v x) :
    Reach S true v x := by
  have hadm : ∀ u y, Reach S false u y → admitted S u = true := by
    intro u y h
    obtain ⟨r, hr, hm, _⟩ := hS1 u y h
    exact List.any_eq_true.mpr ⟨r, hr, hm⟩
  induction hR with
  | sink v pat t h0 hmem hm =>
    exact Reach.sink v pat t (fun _ => hadm _ _ (Reach.sink v pat t h0 hmem hm)) hmem hm
  | leave v α β o h h0 hmem happ hh =>
    exact Reach.leave v α β o h (fun _ => hadm _ _ (Reach.leave v α β o h h0 hmem happ hh)) hmem happ hh
  | step v α β o x h0 hmem happ hR' ih =>
    exact Reach.step v α β o x (fun _ => hadm _ _ (Reach.step v α β o x h0 hmem happ hR')) hmem happ ih

theorem closedTable_spec {rows : List Row} {tbl : Row → List Row} (hc : closedTable rows tbl = true)
    {r0 : Row} (hr0 : r0 ∈ rows) :
    r0 ∈ tbl r0 ∧ ∀ r ∈ tbl r0, ∀ r2 ∈ succRows rows r, r2 ∈ tbl r0 := by
  unfold closedTable at hc
  have h := List.all_eq_true.mp hc r0 hr0
  simp only [Bool.and_eq_true, List.contains_iff_mem, List.all_eq_true] at h
  exact ⟨h.1, h.2⟩

theorem closedTable_texit {rows : List Row} {tbl : Row → List Row} (hc : closedTable rows tbl = true)
    {r0 : Row} (hr0 : r0 ∈ rows) {r : Row} {e : Exit} (ht : TExit rows r e) :
    r ∈ tbl r0 → ∃ r' ∈ tbl r0, r'.exit = e := by
  induction ht with
  | own r => intro hr; exact ⟨r, hr, rfl⟩
  | via r π r2 e hex hr2 hm _ ih =>
    intro hr
    apply ih
    apply (closedTable_spec hc hr0).2 r hr r2
    unfold succRows; rw [hex]; exact List.mem_filter.mpr ⟨hr2, hm⟩

theorem extObs_D {S : Sys} {e : Exit} : ∀ i ∈ extObs S e .D, i.layer = .D := by
  intro i hi
  cases e with
  | extTarget t =>
    simp only [extObs, Option.mem_toList] at hi
    rw [visible_spec hi]; rfl
  | extLeave γ =>
    simp only [extObs, encSig] at hi
    obtain ⟨h, hh, hv⟩ := List.mem_filterMap.mp hi
    obtain ⟨c, _, hc⟩ := List.mem_filterMap.mp hh
    rw [visible_spec hv]
    cases c with
    | sink pat t =>
      simp only [sigHit1] at hc; split at hc
      · cases hc; rfl
      · cases hc
    | data pat b t =>
      simp only [sigHit1] at hc; split at hc
      · cases hc; rfl
      · cases hc
  | int π => simp [extObs] at hi

/-- An exit that describes an unconfirmed external hit gives a non-empty signature, whatever the layer. -/
theorem extObs_nonempty {S : Sys} {e : Exit} {x : XHit} (hm : Matches e x)
    (hlh : ∀ l h, x = .leaveHit l h → h ∈ afterHits S l) (hconf : x.hit.t ∉ S.confirmed) (ℓ : Layer) :
    ∃ i, i ∈ extObs S e ℓ := by
  cases e with
  | extTarget t =>
    cases x with
    | inSink t' ℓ' =>
      simp only [Matches] at hm; subst hm
      exact ⟨_, Option.mem_toList.mpr (visible_of (h := ⟨t, ℓ⟩) hconf)⟩
    | leaveHit => simp [Matches] at hm
  | extLeave γ =>
    cases x with
    | inSink => simp [Matches] at hm
    | leaveHit l h =>
      simp only [Matches] at hm
      have hh := hlh l h rfl
      obtain ⟨c, hcm, hc1⟩ := List.mem_filterMap.mp hh
      obtain ⟨hmc, ht⟩ := afterHit1_spec hc1
      have hmg : meetsP c.pat γ = true := meetsP_mono hm hmc
      simp only [XHit.hit] at hconf
      cases c with
      | sink pat t =>
        have hs : sigHit1 γ ℓ (.sink pat t) = some ⟨t, ℓ⟩ := by
          simp only [After.pat] at hmg; simp [sigHit1, hmg]
        have ht' : h.t = t := ht
        have hv : visible S ⟨t, ℓ⟩ = some (.hit t ℓ) := visible_of (h := ⟨t, ℓ⟩) (by rw [ht'] at hconf; exact hconf)
        exact ⟨_, List.mem_filterMap.mpr ⟨_, List.mem_filterMap.mpr ⟨_, hcm, hs⟩, hv⟩⟩
      | data pat b t =>
        have hs : sigHit1 γ ℓ (.data pat b t) = some ⟨t, sigLayer ℓ b pat γ⟩ := by
          simp only [After.pat] at hmg; simp [sigHit1, hmg]
        have ht' : h.t = t := ht
        have hv : visible S ⟨t, sigLayer ℓ b pat γ⟩ = some (.hit t (sigLayer ℓ b pat γ)) :=
          visible_of (h := ⟨t, _⟩) (by rw [ht'] at hconf; exact hconf)
        exact ⟨_, List.mem_filterMap.mpr ⟨_, List.mem_filterMap.mpr ⟨_, hcm, hs⟩, hv⟩⟩
  | int π => cases x <;> simp [Matches] at hm

theorem meetPath_len {P Q : Pat} {s : List Nat} (h1 : P.path <+: s) (h2 : Q.path <+: s) :
    (meetPath P Q).length ≤ s.length := by
  unfold meetPath; split
  · exact h2.length_le
  · exact h1.length_le

/-- An exit that describes an unconfirmed N hit gives an N item for an N start. -/
theorem extObs_N {S : Sys} {e : Exit} {x : XHit} {t : Nat} (hm : Matches e x)
    (hlh : ∀ l h, x = .leaveHit l h → h ∈ afterHits S l) (hx : x.hit = ⟨t, .N⟩) (hconf : t ∉ S.confirmed) :
    ∃ i ∈ extObs S e .N, i.layer = .N := by
  cases e with
  | extTarget t0 =>
    cases x with
    | inSink t' ℓ' =>
      simp only [Matches] at hm; subst hm
      simp only [XHit.hit, Hit.mk.injEq] at hx
      obtain ⟨rfl, rfl⟩ := hx
      exact ⟨_, Option.mem_toList.mpr (visible_of (h := ⟨t0, .N⟩) hconf), rfl⟩
    | leaveHit => simp [Matches] at hm
  | extLeave γ =>
    cases x with
    | inSink => simp [Matches] at hm
    | leaveHit l h =>
      simp only [Matches] at hm
      simp only [XHit.hit] at hx; subst hx
      have hh := hlh l _ rfl
      obtain ⟨c, hcm, hc1⟩ := List.mem_filterMap.mp hh
      obtain ⟨hmc, ht⟩ := afterHit1_spec hc1
      have hmg : meetsP c.pat γ = true := meetsP_mono hm hmc
      cases c with
      | sink pat t1 =>
        simp only [After.target] at ht; subst ht
        have hs : sigHit1 γ .N (.sink pat t) = some ⟨t, .N⟩ := by
          simp only [After.pat] at hmg; simp [sigHit1, hmg]
        exact ⟨_, List.mem_filterMap.mpr ⟨_, List.mem_filterMap.mpr ⟨_, hcm, hs⟩,
          visible_of (h := ⟨t, .N⟩) hconf⟩, rfl⟩
      | data pat b t1 =>
        simp only [After.target] at ht; subst ht
        -- the leave value is N, exact and within budget
        simp only [afterHit1] at hc1
        split at hc1
        · rename_i hmp
          simp only [Option.some.injEq, Hit.mk.injEq] at hc1
          have hdl := hc1.2
          obtain ⟨lp, lt, ll⟩ := l
          cases ll <;> cases lt <;> simp only [dataLayer] at hdl
          · split at hdl
            · rename_i hb
              have hpat : pat.path <+: lp := meetsP_exact_prefix (l := ⟨lp, .exact, .N⟩) hmp rfl
              have hγ : γ.path <+: lp := coversP_exact_prefix (l := ⟨lp, .exact, .N⟩) hm rfl
              have hlen := meetPath_len hpat hγ
              have hsig : sigLayer .N b pat γ = .N := by
                simp only [sigLayer, depth] at hb ⊢
                have : (meetPath pat γ).length - 1 ≤ b := by omega
                simp [this]
              have hs : sigHit1 γ .N (.data pat b t) = some ⟨t, .N⟩ := by
                simp only [After.pat] at hmg; simp [sigHit1, hmg, hsig]
              exact ⟨_, List.mem_filterMap.mpr ⟨_, List.mem_filterMap.mpr ⟨_, hcm, hs⟩,
                visible_of (h := ⟨t, .N⟩) hconf⟩, rfl⟩
            · cases hdl
          all_goals cases hdl
        · cases hc1
  | int π => cases x <;> simp [Matches] at hm

theorem v2_gateOK (S : Sys) (tbl : Row → List Row) (hS1 : S1 S) (hc : closedTable S.rows tbl = true) :
    GateOK S (restrict (obsV2 S tbl)) := by
  apply restrict_gateOK
  · rintro o hE ⟨h, hconf, hf⟩
    unfold obsV2 at hE
    obtain ⟨hE1, hE2⟩ := List.append_eq_nil_iff.mp hE
    rcases hf with ⟨x, hR, hx⟩ | hh
    · obtain ⟨r, hr, hm, e, hte, hmatch⟩ := hS1 o x (reach_ungate hR)
      obtain ⟨r', hr', hre⟩ := closedTable_texit hc hr hte (closedTable_spec hc hr).1
      have hs : (r, o.layer) ∈ starts S o := List.mem_map.mpr ⟨r, List.mem_filter.mpr ⟨hr, hm⟩, rfl⟩
      obtain ⟨i, hi⟩ := extObs_nonempty hmatch (reach_leave_hit hR) (by rw [hx]; exact hconf) o.layer
      have h3 := List.flatMap_eq_nil_iff.mp hE2 _ hs
      have h4 : extObs S r'.exit o.layer = [] := List.flatMap_eq_nil_iff.mp h3 r' hr'
      rw [← hre, h4] at hi; cases hi
    · have := enc_of hh hconf
      rw [hE1] at this; cases this
  · rintro o ⟨t, hconf, hf⟩
    rcases hf with ⟨x, hR, hx⟩ | hh
    · obtain ⟨r, hr, hm, e, hte, hmatch⟩ := hS1 o x (reach_ungate hR)
      obtain ⟨r', hr', hre⟩ := closedTable_texit hc hr hte (closedTable_spec hc hr).1
      have hl : o.layer = .N := reach_layer hR (by rw [hx])
      have hs : (r, Layer.N) ∈ starts S o := by
        rw [← hl]; exact List.mem_map.mpr ⟨r, List.mem_filter.mpr ⟨hr, hm⟩, rfl⟩
      obtain ⟨i, hi, hiN⟩ := extObs_N hmatch (reach_leave_hit hR) hx hconf
      refine ⟨i, List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, hs, ?_⟩), hiN⟩
      exact List.mem_flatMap.mpr ⟨r', hr', by rw [hre]; exact hi⟩
    · exact ⟨_, List.mem_append_left _ (enc_of hh hconf), rfl⟩
  · intro v hD i hi
    rcases List.mem_append.mp hi with hi | hi
    · exact enc_D hD i hi
    · obtain ⟨s, hs, hi⟩ := List.mem_flatMap.mp hi
      obtain ⟨r, _, hi⟩ := List.mem_flatMap.mp hi
      rw [(starts_spec hs).2.2, hD] at hi
      exact extObs_D i hi

/-- **T-V2.** Under S1 (and a row table closed under int edges), V2 loses no report of an unconfirmed
target and keeps every NewN report. -/
theorem T_V2 (S : Sys) (tbl : Row → List Row) (hS1 : S1 S) (hc : closedTable S.rows tbl = true) :
    (∀ h, IsHit S refGate h → h.t ∉ S.confirmed → ∃ ℓ, IsHit S (restrict (obsV2 S tbl)) ⟨h.t, ℓ⟩) ∧
    (∀ t, IsHit S refGate ⟨t, .N⟩ → t ∉ S.confirmed → IsHit S (restrict (obsV2 S tbl)) ⟨t, .N⟩) :=
  gate_sound (v2_gateOK S tbl hS1 hc)

/-! ## T-V2-coarser: V2 accepts every cut and every drop that CUR accepts -/

theorem obsCUR_mem {S : Sys} {v : Val} {i : Item} :
    i ∈ obsCUR S v ↔ i ∈ enc S v ∨ ∃ s ∈ starts S v, i = .start s.1 s.2 := by
  unfold obsCUR
  rw [List.mem_append, List.mem_map]
  constructor
  · rintro (h | ⟨s, hs, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨s, hs, rfl⟩
  · rintro (h | ⟨s, hs, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨s, hs, rfl⟩

theorem cur_sub_parts {S : Sys} {c o : Val} (h : ∀ i ∈ obsCUR S c, i ∈ obsCUR S o) :
    (∀ i ∈ enc S c, i ∈ enc S o) ∧ (∀ s ∈ starts S c, s ∈ starts S o) := by
  constructor
  · intro i hi
    rcases obsCUR_mem.mp (h i (obsCUR_mem.mpr (Or.inl hi))) with h1 | ⟨s, _, rfl⟩
    · exact h1
    · obtain ⟨_, _, he⟩ := enc_spec hi; cases he
  · intro s hs
    rcases obsCUR_mem.mp (h _ (obsCUR_mem.mpr (Or.inr ⟨s, hs, rfl⟩))) with h1 | ⟨s', hs', he⟩
    · obtain ⟨_, _, he⟩ := enc_spec h1; cases he
    · simp only [Item.start.injEq] at he
      obtain ⟨h1, h2⟩ := he
      have : s = s' := Prod.ext h1 h2
      rw [this]; exact hs'

theorem v2_sub_of {S : Sys} {tbl : Row → List Row} {c o : Val}
    (he : ∀ i ∈ enc S c, i ∈ enc S o) (hs : ∀ s ∈ starts S c, s ∈ starts S o) :
    ∀ i ∈ obsV2 S tbl c, i ∈ obsV2 S tbl o := by
  intro i hi
  unfold obsV2 at hi ⊢
  rcases List.mem_append.mp hi with h1 | h1
  · exact List.mem_append_left _ (he i h1)
  · obtain ⟨s, hs1, hs2⟩ := List.mem_flatMap.mp h1
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨s, hs s hs1, hs2⟩)

theorem accepts_cur_v2 (S : Sys) (tbl : Row → List Row) (o : Val) (j : Nat)
    (h : accepts (obsCUR S) o j = true) : accepts (obsV2 S tbl) o j = true := by
  unfold accepts at h ⊢
  obtain ⟨h1, h2⟩ := obsEq_iff.mp h
  obtain ⟨he1, hs1⟩ := cur_sub_parts h1
  obtain ⟨he2, hs2⟩ := cur_sub_parts h2
  exact obsEq_iff.mpr ⟨v2_sub_of he1 hs1, v2_sub_of he2 hs2⟩

theorem obsV2_nil_of_cur {S : Sys} {tbl : Row → List Row} {o : Val} (h : obsCUR S o = []) :
    obsV2 S tbl o = [] := by
  unfold obsCUR at h
  obtain ⟨h1, h2⟩ := List.append_eq_nil_iff.mp h
  rw [List.map_eq_nil_iff] at h2
  unfold obsV2; rw [h1, h2]; rfl

theorem firstAccepted_le {p q : Nat → Bool} {L : List Nat} (hL : L.Pairwise (· < ·))
    (hpq : ∀ k ∈ L, p k = true → q k = true) {j : Nat} (h : firstAccepted p L = some j) :
    ∃ j', firstAccepted q L = some j' ∧ j' ≤ j := by
  induction L with
  | nil => cases h
  | cons k L ih =>
    obtain ⟨hk, hL'⟩ := List.pairwise_cons.mp hL
    have hjm := (firstAccepted_some h).2
    by_cases hq : q k = true
    · refine ⟨k, by simp [firstAccepted, hq], ?_⟩
      rcases List.mem_cons.mp hjm with rfl | hj
      · exact Nat.le_refl _
      · exact Nat.le_of_lt (hk j hj)
    · have hp : p k = false := by
        cases hpk : p k
        · rfl
        · exact absurd (hpq k List.mem_cons_self hpk) hq
      simp only [firstAccepted, hp, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨j', h1, h2⟩ := ih hL' (fun k' hk' => hpq k' (List.mem_cons_of_mem _ hk')) h
      refine ⟨j', ?_, h2⟩
      simp only [firstAccepted, Bool.eq_false_iff.mpr hq, Bool.false_eq_true, ↓reduceIte]; exact h1

theorem range'_sorted (s n : Nat) : (List.range' s n).Pairwise (· < ·) := by
  induction n generalizing s with
  | zero => exact List.Pairwise.nil
  | succ n ih =>
    rw [List.range'_succ]
    refine List.pairwise_cons.mpr ⟨?_, ih (s + 1)⟩
    intro m hm
    have := (List.mem_range'_1.mp hm).1
    omega

theorem cutDepths_sorted (v : Val) : (cutDepths v).Pairwise (· < ·) := range'_sorted _ _

/-- **T-V2-coarser.** (1) CUR drops ⇒ V2 drops. (2) Every cut depth that CUR accepts, V2 accepts.
(3) If CUR's first accepted cut depth is `j`, V2 has a first accepted cut depth `j' ≤ j`
(V2 then cuts at `j'` or drops when its observation is empty). The converse fails (see the
KI1-(i) example: V2 drops words that CUR keeps). -/
theorem T_V2_coarser (S : Sys) (tbl : Row → List Row) (o : Val) :
    (restrict (obsCUR S) o = none → restrict (obsV2 S tbl) o = none) ∧
    (∀ j, accepts (obsCUR S) o j = true → accepts (obsV2 S tbl) o j = true) ∧
    (∀ j, firstAccepted (accepts (obsCUR S) o) (cutDepths o) = some j →
      ∃ j', firstAccepted (accepts (obsV2 S tbl) o) (cutDepths o) = some j' ∧ j' ≤ j) := by
  refine ⟨?_, accepts_cur_v2 S tbl o, ?_⟩
  · intro h
    unfold restrict at h ⊢
    split at h
    · rename_i he
      rw [obsV2_nil_of_cur (List.isEmpty_iff.mp he)]; rfl
    · cases h
  · intro j hj
    exact firstAccepted_le (cutDepths_sorted o) (fun k _ hk => accepts_cur_v2 S tbl o k hk) hj

/-! ## S1 is kept by coarser rows -/

def ExitCoarser : Exit → Exit → Prop
  | .extTarget t', .extTarget t => t' = t
  | .extLeave γ', .extLeave γ => coversP γ' γ = true
  | .int π', .int π => coversP π' π = true
  | _, _ => False

/-- `r'` is coarser than `r`: a covering entry and a covering exit of the same kind. -/
def RowCoarser (r' r : Row) : Prop := coversP r'.entry r.entry = true ∧ ExitCoarser r'.exit r.exit

/-- Every row of `rows` has a coarser row in `rows'` (supersets, `[any]` entries, wider exits). -/
def RowsCoarser (rows' rows : List Row) : Prop := ∀ r ∈ rows, ∃ r' ∈ rows', RowCoarser r' r

theorem texit_coarsen {rows rows' : List Row} (hc : RowsCoarser rows' rows) {r : Row} {e : Exit}
    (ht : TExit rows r e) : ∀ r', RowCoarser r' r → ∃ e', TExit rows' r' e' ∧ ExitCoarser e' e := by
  induction ht with
  | own r => intro r' hr'; exact ⟨r'.exit, TExit.own r', hr'.2⟩
  | via r π r2 e hex hr2 hm _ ih =>
    intro r' ⟨hent, hexit⟩
    rw [hex] at hexit
    cases hx : r'.exit with
    | int π' =>
      rw [hx] at hexit
      simp only [ExitCoarser] at hexit
      obtain ⟨r2', hr2', hc2⟩ := hc r2 hr2
      have hm' : meetsP r2'.entry π' = true := meetsP_mono hexit (meetsP_mono_left hc2.1 hm)
      obtain ⟨e', ht', hec⟩ := ih r2' hc2
      exact ⟨e', TExit.via r' π' r2' e' hx hr2' hm' ht', hec⟩
    | extTarget _ => rw [hx] at hexit; simp [ExitCoarser] at hexit
    | extLeave _ => rw [hx] at hexit; simp [ExitCoarser] at hexit

theorem matches_coarsen {e e' : Exit} {x : XHit} (hc : ExitCoarser e' e) (hm : Matches e x) : Matches e' x := by
  cases e <;> cases e' <;> cases x <;> simp only [ExitCoarser, Matches] at hc hm ⊢
  · rw [hc]; exact hm
  · exact coversP_trans hc hm

theorem reach_ungated_transfer {S S' : Sys} (hb : S'.body = S.body) (ha : S'.after = S.after)
    (hf : S'.FL = S.FL) {v : Val} {x : XHit} (hR : Reach S false v x) : Reach S' false v x := by
  have hah : ∀ l, afterHits S' l = afterHits S l := fun l => by unfold afterHits; rw [ha]
  induction hR with
  | sink v pat t _ hmem hm => exact Reach.sink v pat t (fun h => by cases h) (hb ▸ hmem) hm
  | leave v α β o h _ hmem happ hh =>
    have := Reach.leave (S := S') (gated := false) v α β o h (fun h => by cases h) (hb ▸ hmem) happ
      (by rw [hah, hf]; exact hh)
    rw [hf] at this; exact this
  | step v α β o x _ hmem happ _ ih =>
    exact Reach.step v α β o x (fun h => by cases h) (hb ▸ hmem) happ (by rw [hf]; exact ih)

/-- **S1-coarser.** S1 holds for every coarser row set. -/
theorem S1_coarsen (S : Sys) (rows' : List Row) (hc : RowsCoarser rows' S.rows) (h : S1 S) :
    S1 { S with rows := rows' } := by
  intro v x hR
  have hR' : Reach S false v x :=
    reach_ungated_transfer (S := { S with rows := rows' }) (S' := S) rfl rfl rfl hR
  obtain ⟨r, hr, hm, e, hte, hmatch⟩ := h v x hR'
  obtain ⟨r', hr', hrc⟩ := hc r hr
  obtain ⟨e', hte', hec⟩ := texit_coarsen hc hte r' hrc
  exact ⟨r', hr', meetsP_mono_left hrc.1 hm, e', hte', matches_coarsen hec hmatch⟩

theorem rowsCoarser_superset {rows rows' : List Row} (h : ∀ r ∈ rows, r ∈ rows') : RowsCoarser rows' rows := by
  intro r hr
  refine ⟨r, h r hr, coversP_refl _, ?_⟩
  cases hx : r.exit <;> simp [ExitCoarser, coversP_refl]

/-! ## Backward pullback rows satisfy S1 -/

theorem meetsP_append (l a b : List Nat) (t1 t2 : Tail) :
    meetsP ⟨l ++ a, t1⟩ ⟨l ++ b, t2⟩ = meetsP ⟨a, t1⟩ ⟨b, t2⟩ := by
  apply Bool.eq_iff_iff.mpr
  cases t1 <;> cases t2 <;>
    simp [meetsP, List.isPrefixOf_iff_prefix, List.prefix_append_right_inj]

theorem coversP_append (l a b : List Nat) (t1 t2 : Tail) :
    coversP ⟨l ++ a, t1⟩ ⟨l ++ b, t2⟩ = coversP ⟨a, t1⟩ ⟨b, t2⟩ := by
  apply Bool.eq_iff_iff.mpr
  cases t1 <;> cases t2 <;>
    simp [coversP, List.isPrefixOf_iff_prefix, List.prefix_append_right_inj]

theorem mem_prefixIdx {t : Tail} {s : List Nat} {i : Nat} :
    i ∈ prefixIdx t s ↔ i ≤ s.length ∧ (t = .exact ∨ i < s.length) := by
  unfold prefixIdx
  rw [List.mem_filter, List.mem_range]
  cases t <;> simp [Nat.lt_succ_iff]

/-- Soundness of the one-move preimage cover (before the field limit). -/
theorem preCover0_sound {α β : List Nat} {P : Pat} {v o : Val} (happ : applyMove α β v = some o)
    (hm : meetsP P o.pat = true) :
    ∃ q ∈ preCover0 α β P, meetsP q.1 v.pat = true ∧ coversP q.2 o.pat = true := by
  obtain ⟨p, pt⟩ := P
  unfold preCover0
  rcases applyMove_spec happ with ⟨hαv, rfl⟩ | ⟨_, hvt, hvα, rfl⟩
  · obtain ⟨vp, vt, vl⟩ := v
    simp only at hαv
    obtain ⟨r, rfl⟩ := hαv
    simp only [Val.pat, List.drop_left] at hm ⊢
    by_cases hβp : β <+: p
    · obtain ⟨s, rfl⟩ := hβp
      have hpre : β.isPrefixOf (β ++ s) = true := List.isPrefixOf_iff_prefix.mpr (List.prefix_append _ _)
      simp only [hpre, ↓reduceIte, List.drop_left]
      rw [meetsP_append] at hm
      by_cases hcov : coversP ⟨s, pt⟩ ⟨r, vt⟩ = true
      · refine ⟨_, List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self), ?_, ?_⟩
        · simp only; rw [meetsP_append]; exact hm
        · simp only; rw [coversP_append]; exact hcov
      · -- the value is an [any] value strictly above P: use the prefix pair at |r|
        have key : r <+: s ∧ (pt = .exact ∨ r.length < s.length) := by
          cases pt <;> cases vt <;>
            simp only [meetsP, coversP, beq_iff_eq, List.isPrefixOf_iff_prefix, Bool.or_eq_true,
              Bool.false_eq_true] at hm hcov
          · exact absurd hm hcov
          · exact ⟨hm, Or.inl rfl⟩
          · exact absurd hm hcov
          · rcases hm with h1 | h1
            · exact absurd h1 hcov
            · refine ⟨h1, Or.inr ?_⟩
              rcases Nat.lt_or_ge r.length s.length with hl | hl
              · exact hl
              · have heq : r = s := h1.eq_of_length (Nat.le_antisymm h1.length_le hl)
                exact absurd (by rw [heq]; exact List.prefix_refl s) hcov
        obtain ⟨hrs, hlen⟩ := key
        have hidx : r.length ∈ prefixIdx pt s := mem_prefixIdx.mpr ⟨hrs.length_le, hlen⟩
        have htake : s.take r.length = r := (List.prefix_iff_eq_take.mp hrs).symm
        refine ⟨(⟨α ++ r, .exact⟩, ⟨β ++ r, .any⟩), ?_, ?_, ?_⟩
        · apply List.mem_append_left; apply List.mem_append_left
          apply List.mem_cons_of_mem
          exact List.mem_map.mpr ⟨r.length, hidx, by rw [htake]⟩
        · cases vt
          · exact beq_iff_eq.mpr rfl
          · exact List.isPrefixOf_iff_prefix.mpr (List.prefix_refl _)
        · cases vt
          · exact List.isPrefixOf_iff_prefix.mpr (List.prefix_refl _)
          · exact List.isPrefixOf_iff_prefix.mpr (List.prefix_refl _)
    · -- P lies strictly above β: only an [any] P can meet the output
      have hβp' : β.isPrefixOf p = false := by
        cases h : β.isPrefixOf p
        · rfl
        · exact absurd (List.isPrefixOf_iff_prefix.mp h) hβp
      simp only [hβp', Bool.false_eq_true, ↓reduceIte, List.nil_append]
      have key : pt = .any ∧ p <+: β ∧ p.length < β.length := by
        have hpo : pt = .any ∧ p <+: β ++ r := by
          cases pt <;> cases vt <;>
            simp only [meetsP, beq_iff_eq, List.isPrefixOf_iff_prefix, Bool.or_eq_true] at hm
          · exact absurd (hm ▸ List.prefix_append β r) hβp
          · exact absurd ((List.prefix_append β r).trans hm) hβp
          · exact ⟨rfl, hm⟩
          · rcases hm with h1 | h1
            · exact ⟨rfl, h1⟩
            · exact absurd ((List.prefix_append β r).trans h1) hβp
        obtain ⟨hpt, hpr⟩ := hpo
        rcases List.prefix_or_prefix_of_prefix hpr (List.prefix_append β r) with h1 | h1
        · refine ⟨hpt, h1, ?_⟩
          rcases Nat.lt_or_ge p.length β.length with hl | hl
          · exact hl
          · have heq : p = β := h1.eq_of_length (Nat.le_antisymm h1.length_le hl)
            exact absurd (by rw [heq]; exact List.prefix_refl β) hβp
        · exact absurd h1 hβp
      obtain ⟨rfl, hpβ, hlen⟩ := key
      have hc : (p.isPrefixOf β && decide (p.length < β.length)) = true := by
        rw [List.isPrefixOf_iff_prefix.mpr hpβ, decide_eq_true hlen]; rfl
      refine ⟨(⟨α, .any⟩, ⟨β, .any⟩), ?_, ?_, ?_⟩
      · apply List.mem_append_left
        show _ ∈ (if (p.isPrefixOf β && decide (p.length < β.length)) = true
          then [((⟨α, .any⟩ : Pat), (⟨β, .any⟩ : Pat))] else [])
        rw [if_pos hc]; exact List.mem_singleton_self _
      · cases vt
        · exact List.isPrefixOf_iff_prefix.mpr (List.prefix_append _ _)
        · show (α.isPrefixOf (α ++ r) || (α ++ r).isPrefixOf α) = true
          rw [List.isPrefixOf_iff_prefix.mpr (List.prefix_append _ _)]; rfl
      · exact List.isPrefixOf_iff_prefix.mpr (List.prefix_append _ _)
  · -- read from above: an [any] value strictly above α
    obtain ⟨vp, vt, vl⟩ := v
    simp only at hvt hvα; subst hvt
    simp only [Val.pat] at hm ⊢
    refine ⟨(⟨α, .exact⟩, ⟨β, .any⟩), ?_, ?_, coversP_refl _⟩
    · apply List.mem_append_right
      show _ ∈ (if meetsP ⟨p, pt⟩ ⟨β, .any⟩ = true
        then [((⟨α, .exact⟩ : Pat), (⟨β, .any⟩ : Pat))] else [])
      rw [if_pos hm]; exact List.mem_singleton_self _
    · exact List.isPrefixOf_iff_prefix.mpr hvα

theorem unlimit_sound {K : Nat} {P : Pat} {o : Val} (h : meetsP P (limitPat K o.pat) = true) :
    ∃ P' ∈ unlimitPats K P, meetsP P' o.pat = true := by
  have hP : P ∈ unlimitPats K P := by unfold unlimitPats; split <;> simp
  unfold limitPat at h
  split at h
  · rename_i hK
    simp only [Val.pat] at hK h
    rw [meetsP_iff] at h
    obtain ⟨s, hs1, hs2⟩ := h
    simp only [Pat.mem] at hs2
    have hps := Pat.mem_prefix hs1
    have hlt : (o.path.take K).length = K := by rw [List.length_take]; omega
    by_cases hKp : K ≤ P.path.length
    · refine ⟨⟨P.path.take K, .any⟩, by unfold unlimitPats; simp [hKp], ?_⟩
      have hl1 : (P.path.take K).length = K := by rw [List.length_take]; omega
      have h1 : P.path.take K <+: s := (List.take_prefix K P.path).trans hps
      have heq : P.path.take K = o.path.take K :=
        (List.prefix_of_prefix_length_le h1 hs2 (by rw [hl1, hlt]; exact Nat.le_refl K)).eq_of_length (by rw [hl1, hlt])
      rw [meetsP_iff]
      exact ⟨o.path, by simp only [Pat.mem]; rw [heq]; exact List.take_prefix _ _, Pat.mem_self o.pat⟩
    · refine ⟨P, hP, ?_⟩
      have hpo : P.path <+: o.path :=
        (List.prefix_of_prefix_length_le hps hs2 (by omega)).trans (List.take_prefix _ _)
      obtain ⟨pp, pt⟩ := P
      cases pt
      · simp only [Pat.mem] at hs1; subst hs1
        have := hs2.length_le; simp only at hKp this; omega
      · rw [meetsP_iff]; exact ⟨o.path, hpo, Pat.mem_self o.pat⟩
  · exact ⟨P, hP, h⟩

/-- Soundness of the preimage cover through one move and the field limit. -/
theorem preCover_sound {FL : Nat} {α β : List Nat} {P : Pat} {v o : Val} (happ : applyMove α β v = some o)
    (hm : meetsP P (limit FL o).pat = true) :
    ∃ q ∈ preCover FL α β P, meetsP q.1 v.pat = true ∧ coversP q.2 (limit FL o).pat = true := by
  rw [limit_pat] at hm ⊢
  obtain ⟨P', hP', hm'⟩ := unlimit_sound hm
  obtain ⟨q, hq, h1, h2⟩ := preCover0_sound happ hm'
  refine ⟨(q.1, limitPat (FL + 1) q.2), ?_, h1, limitPat_mono _ h2⟩
  exact List.mem_flatMap.mpr ⟨P', hP', List.mem_map.mpr ⟨q, hq, rfl⟩⟩

theorem backClosed_spec {body : List Rule} {after : List After} {FL : Nat} {rows : List Row}
    (h : backClosed body after FL rows = true) :
    (∀ pat t, Rule.sink pat t ∈ body → ∃ row ∈ rows, coversP row.entry pat = true ∧ row.exit = .extTarget t) ∧
    (∀ α β, Rule.move α β .leave ∈ body → ∀ c ∈ after, ∀ q ∈ preCover FL α β c.pat,
      ∃ row ∈ rows, coversP row.entry q.1 = true ∧ ∃ γ, row.exit = .extLeave γ ∧ coversP γ q.2 = true) ∧
    (∀ α β, Rule.move α β .rep ∈ body → ∀ r2 ∈ rows, ∀ q ∈ preCover FL α β r2.entry,
      ∃ row ∈ rows, coversP row.entry q.1 = true ∧ ∃ π, row.exit = .int π ∧ coversP π q.2 = true) := by
  unfold backClosed at h
  have hb := List.all_eq_true.mp h
  refine ⟨?_, ?_, ?_⟩
  · intro pat t hr
    have := hb _ hr
    simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at this
    obtain ⟨row, hrow, h1, h2⟩ := this
    exact ⟨row, hrow, h1, h2⟩
  · intro α β hr c hc q hq
    have := hb _ hr
    simp only [List.all_eq_true, List.any_eq_true, Bool.and_eq_true] at this
    obtain ⟨row, hrow, h1, h2⟩ := this c hc q hq
    refine ⟨row, hrow, h1, ?_⟩
    cases hx : row.exit with
    | extLeave γ => rw [hx] at h2; exact ⟨γ, rfl, h2⟩
    | extTarget _ => rw [hx] at h2; cases h2
    | int _ => rw [hx] at h2; cases h2
  · intro α β hr r2 hr2 q hq
    have := hb _ hr
    simp only [List.all_eq_true, List.any_eq_true, Bool.and_eq_true] at this
    obtain ⟨row, hrow, h1, h2⟩ := this r2 hr2 q hq
    refine ⟨row, hrow, h1, ?_⟩
    cases hx : row.exit with
    | int π => rw [hx] at h2; exact ⟨π, rfl, h2⟩
    | extTarget _ => rw [hx] at h2; cases h2
    | extLeave _ => rw [hx] at h2; cases h2

/-- **S1 for backward-closed rows.** The decidable certificate `backClosed` (sink rows, leave rows
through the leave-move preimage of every after consumer, int rows through the repeat-move preimage of
every row entry, with the field-limit preimage) implies S1. -/
theorem backClosed_S1 (S : Sys) (h : backClosed S.body S.after S.FL S.rows = true) : S1 S := by
  obtain ⟨hC1, hC2, hC3⟩ := backClosed_spec h
  intro v x hR
  induction hR with
  | sink v pat t _ hmem hm =>
    obtain ⟨row, hrow, hcov, hex⟩ := hC1 pat t hmem
    refine ⟨row, hrow, meetsP_mono_left hcov hm, row.exit, TExit.own row, ?_⟩
    rw [hex]; rfl
  | leave v α β o h _ hmem happ hh =>
    obtain ⟨c, hc, hc1⟩ := List.mem_filterMap.mp hh
    obtain ⟨hmc, _⟩ := afterHit1_spec hc1
    obtain ⟨q, hq, hq1, hq2⟩ := preCover_sound happ hmc
    obtain ⟨row, hrow, hcov, γ, hex, hγ⟩ := hC2 α β hmem c hc q hq
    refine ⟨row, hrow, meetsP_mono_left hcov hq1, row.exit, TExit.own row, ?_⟩
    rw [hex]; exact coversP_trans hγ hq2
  | step v α β o x _ hmem happ _ ih =>
    obtain ⟨r2, hr2, hm2, e, hte, hmatch⟩ := ih
    obtain ⟨q, hq, hq1, hq2⟩ := preCover_sound happ hm2
    obtain ⟨row, hrow, hcov, π, hex, hπ⟩ := hC3 α β hmem r2 hr2 q hq
    have hmπ : meetsP r2.entry π = true := meetsP_mono (coversP_trans hπ hq2) hm2
    exact ⟨row, hrow, meetsP_mono_left hcov hq1, e, TExit.via row π r2 e hex hr2 hmπ hte, hmatch⟩

/-! ## Executable runs agree with the inductive semantics -/

theorem mem_addNew {α : Type} [DecidableEq α] {xs ys : List α} {a : α} :
    a ∈ addNew xs ys ↔ a ∈ xs ∨ a ∈ ys := by
  unfold addNew
  induction ys generalizing xs with
  | nil => simp
  | cons y ys ih =>
    rw [List.foldl_cons, ih]
    split
    · rename_i hy
      have hy' := List.contains_iff_mem.mp hy
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (List.mem_cons_of_mem _ h)
      · rintro (h | h)
        · exact Or.inl h
        · rcases List.mem_cons.mp h with rfl | h
          · exact Or.inl hy'
          · exact Or.inr h
    · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro ((h | rfl) | h)
        · exact Or.inl h
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr h)
      · rintro (h | rfl | h)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr rfl)
        · exact Or.inr h

theorem mem_outsRep {S : Sys} {g : Val → Option Val} {v w : Val} :
    w ∈ outsRep S g v ↔ admitted S v = true ∧ ∃ α β o, Rule.move α β .rep ∈ S.body ∧
      applyMove α β v = some o ∧ gateR g (.move α β .rep) (limit S.FL o) = some w := by
  unfold outsRep
  by_cases ha : admitted S v = true
  · simp only [ha, ↓reduceIte, true_and, List.mem_filterMap]
    constructor
    · rintro ⟨r, hr, hw⟩
      cases r with
      | move α β port =>
        cases port with
        | rep =>
          obtain ⟨o, ho, hg⟩ := Option.bind_eq_some_iff.mp hw
          exact ⟨α, β, o, hr, ho, hg⟩
        | leave => cases hw
      | sink => cases hw
    · rintro ⟨α, β, o, hr, ho, hg⟩
      exact ⟨_, hr, Option.bind_eq_some_iff.mpr ⟨o, ho, hg⟩⟩
  · simp [ha]

theorem mem_outsLeave {S : Sys} {g : Val → Option Val} {v w : Val} :
    w ∈ outsLeave S g v ↔ admitted S v = true ∧ ∃ α β o, Rule.move α β .leave ∈ S.body ∧
      applyMove α β v = some o ∧ gateR g (.move α β .leave) (limit S.FL o) = some w := by
  unfold outsLeave
  by_cases ha : admitted S v = true
  · simp only [ha, ↓reduceIte, true_and, List.mem_filterMap]
    constructor
    · rintro ⟨r, hr, hw⟩
      cases r with
      | move α β port =>
        cases port with
        | leave =>
          obtain ⟨o, ho, hg⟩ := Option.bind_eq_some_iff.mp hw
          exact ⟨α, β, o, hr, ho, hg⟩
        | rep => cases hw
      | sink => cases hw
    · rintro ⟨α, β, o, hr, ho, hg⟩
      exact ⟨_, hr, Option.bind_eq_some_iff.mpr ⟨o, ho, hg⟩⟩
  · simp [ha]

theorem mem_inLoopHits {S : Sys} {v : Val} {h : Hit} :
    h ∈ inLoopHits S v ↔ admitted S v = true ∧ ∃ pat t, Rule.sink pat t ∈ S.body ∧
      meetsP pat v.pat = true ∧ h = ⟨t, v.layer⟩ := by
  unfold inLoopHits
  by_cases ha : admitted S v = true
  · simp only [ha, ↓reduceIte, true_and, List.mem_filterMap]
    constructor
    · rintro ⟨r, hr, hw⟩
      cases r with
      | sink pat t =>
        simp only at hw
        split at hw
        · rename_i hm; exact ⟨pat, t, hr, hm, (Option.some.inj hw).symm⟩
        · cases hw
      | move => cases hw
    · rintro ⟨pat, t, hr, hm, rfl⟩
      exact ⟨_, hr, by simp [hm]⟩
  · simp [ha]

/-- Every value and hit computed by the fuel iteration is derivable. -/
theorem runFuel_sound (S : Sys) (g : Val → Option Val) (n : Nat) :
    (∀ v ∈ (runFuel S g n).1, InH S g v) ∧ (∀ l ∈ (runFuel S g n).2, InLv S g l) := by
  induction n with
  | zero => exact ⟨fun v hv => InH.init v hv, fun l hl => by simp [runFuel] at hl⟩
  | succ n ih =>
    obtain ⟨ih1, ih2⟩ := ih
    constructor
    · intro w hw
      simp only [runFuel] at hw
      rcases mem_addNew.mp hw with h | h
      · exact ih1 w h
      · obtain ⟨v, hv, hw'⟩ := List.mem_flatMap.mp h
        obtain ⟨ha, α, β, o, hr, ho, hg⟩ := mem_outsRep.mp hw'
        exact InH.rep v α β o w (ih1 v hv) ha hr ho hg
    · intro w hw
      simp only [runFuel] at hw
      rcases mem_addNew.mp hw with h | h
      · exact ih2 w h
      · obtain ⟨v, hv, hw'⟩ := List.mem_flatMap.mp h
        obtain ⟨ha, α, β, o, hr, ho, hg⟩ := mem_outsLeave.mp hw'
        exact InLv.leave v α β o w (ih1 v hv) ha hr ho hg

theorem hit_of_mem (S : Sys) (g : Val → Option Val) (n : Nat) {h : Hit}
    (hm : h ∈ hitsOf S (runFuel S g n)) : IsHit S g h := by
  obtain ⟨s1, s2⟩ := runFuel_sound S g n
  unfold hitsOf at hm
  rcases List.mem_append.mp hm with hm | hm
  · obtain ⟨v, hv, hh⟩ := List.mem_flatMap.mp hm
    obtain ⟨ha, pat, t, hr, hmt, rfl⟩ := mem_inLoopHits.mp hh
    exact IsHit.inLoop v pat t (s1 v hv) ha hr hmt
  · obtain ⟨l, hl, hh⟩ := List.mem_flatMap.mp hm
    exact IsHit.after l h (s2 l hl) hh

/-- A closed state that contains the initial values contains the inductive closure. -/
theorem closed_complete (S : Sys) (g : Val → Option Val) (st : List Val × List Val)
    (hc : closedSt S g st = true) (hinit : ∀ v ∈ S.init, v ∈ st.1) :
    (∀ v, InH S g v → v ∈ st.1) ∧ (∀ l, InLv S g l → l ∈ st.2) := by
  unfold closedSt at hc
  simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hc
  obtain ⟨hc1, hc2⟩ := hc
  have hH : ∀ v, InH S g v → v ∈ st.1 := by
    intro v hv
    induction hv with
    | init v hv => exact hinit v hv
    | rep v α β o w _ ha hr ho hg ih =>
      exact hc1 w (List.mem_flatMap.mpr ⟨v, ih, mem_outsRep.mpr ⟨ha, α, β, o, hr, ho, hg⟩⟩)
  refine ⟨hH, ?_⟩
  intro l hl
  cases hl with
  | leave v α β o w hv ha hr ho hg =>
    exact hc2 l (List.mem_flatMap.mpr ⟨v, hH v hv, mem_outsLeave.mpr ⟨ha, α, β, o, hr, ho, hg⟩⟩)

theorem mem_of_hit (S : Sys) (g : Val → Option Val) (st : List Val × List Val)
    (hc : closedSt S g st = true) (hinit : ∀ v ∈ S.init, v ∈ st.1) {h : Hit} (hh : IsHit S g h) :
    h ∈ hitsOf S st := by
  obtain ⟨cH, cL⟩ := closed_complete S g st hc hinit
  unfold hitsOf
  cases hh with
  | inLoop v pat t hv ha hr hm =>
    exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨v, cH v hv, mem_inLoopHits.mpr ⟨ha, pat, t, hr, hm, rfl⟩⟩)
  | after l h hl hh =>
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨l, cL l hl, hh⟩)

/-- The head values of a run, when the fuel iteration closes: exactly the computed list. -/
theorem inH_iff_of_closed (S : Sys) (g : Val → Option Val) (n : Nat)
    (hc : closedSt S g (runFuel S g n) = true) (hinit : ∀ v ∈ S.init, v ∈ (runFuel S g n).1) (v : Val) :
    InH S g v ↔ v ∈ (runFuel S g n).1 :=
  ⟨(closed_complete S g _ hc hinit).1 v, (runFuel_sound S g n).1 v⟩

/-- Hits of a run, when the fuel iteration closes: exactly the computed list. -/
theorem isHit_iff_of_closed (S : Sys) (g : Val → Option Val) (n : Nat)
    (hc : closedSt S g (runFuel S g n) = true) (hinit : ∀ v ∈ S.init, v ∈ (runFuel S g n).1) (h : Hit) :
    IsHit S g h ↔ (hitsOf S (runFuel S g n)).contains h = true := by
  rw [List.contains_iff_mem]
  exact ⟨mem_of_hit S g _ hc hinit, hit_of_mem S g n⟩

set_option maxRecDepth 100000

/-! ## Examples

Field and target names: x = 0, a = 1, y = 2, f = 3, r = 4, z = 5, c = 6 (a path starts with its base
variable); targets T = 100, U = 101, d = 102 (d is a data exit at B). -/

abbrev fx := 0
abbrev fa := 1
abbrev fy := 2
abbrev ff := 3
abbrev fr := 4
abbrev fz := 5
abbrev fc := 6
abbrev tT := 100
abbrev tU := 101
abbrev td := 102

def ex (p : List Nat) : Pat := ⟨p, .exact⟩
def an (p : List Nat) : Pat := ⟨p, .any⟩
def vN (p : List Nat) : Val := ⟨p, .exact, .N⟩

/-- `y = new N(); y.a = x; x = y` : x.* → x.a.* at the repeat port (grows by one field). -/
def wrapA : Rule := .move [fx] [fx, fa] .rep

/-! ### CEX-1: K1-a literal (ENC only) drops the first feedback value; the pair is lost -/

/-- `t = x.a; u = t.a; v = u.a; sinkT(v); y.a = x; x = y` (the reads are folded into the sink
pattern x.a.a.a.$); x is dead after the loop: no leave move, no after consumer. -/
def cex1Body : List Rule := [wrapA, .sink (ex [fx, fa, fa, fa]) tT]

def cex1Rows : List Row :=
  [⟨ex [0, 1, 1, 1], .extTarget 100⟩,
   ⟨ex [0, 1, 1], .int (ex [0, 1, 1, 1])⟩,
   ⟨ex [0], .int (an [0, 1])⟩,
   ⟨ex [0, 1], .int (an [0, 1, 1])⟩,
   ⟨ex [0, 1, 1], .int (an [0, 1, 1, 1])⟩,
   ⟨an [0, 1, 1], .int (an [0, 1, 1, 1])⟩,
   ⟨ex [0, 1], .int (ex [0, 1, 1])⟩,
   ⟨ex [0], .int (ex [0, 1])⟩,
   ⟨an [0, 1], .int (an [0, 1, 1])⟩,
   ⟨an [0], .int (an [0, 1])⟩]

def cex1 : Sys := ⟨cex1Body, [], cex1Rows, [], 3, [vN [fx]]⟩

theorem cex1_rows_are_pullback : pullbackRows cex1Body [] 3 12 = cex1Rows := by decide
theorem cex1_S1 : S1 cex1 := backClosed_S1 cex1 (by decide)
theorem cex1_table : closedTable cex1Rows (reachTbl cex1Rows) = true := by decide

theorem cex1_ref : IsHit cex1 refGate ⟨tT, .N⟩ := hit_of_mem cex1 refGate 4 (by decide)

theorem cex1_K1L_loses (ℓ : Layer) : ¬ IsHit cex1 (restrict (obsK1L cex1)) ⟨tT, ℓ⟩ := by
  rw [isHit_iff_of_closed cex1 _ 2 (by decide) (by decide)]
  cases ℓ <;> decide

theorem cex1_V2N_loses (ℓ : Layer) : ¬ IsHit cex1 (restrict (obsV2N cex1)) ⟨tT, ℓ⟩ := by
  rw [isHit_iff_of_closed cex1 _ 2 (by decide) (by decide)]
  cases ℓ <;> decide

theorem cex1_V2_keeps : IsHit cex1 (restrict (obsV2 cex1 (reachTbl cex1Rows))) ⟨tT, .N⟩ :=
  (T_V2 cex1 _ cex1_S1 cex1_table).2 tT cex1_ref (by decide)

theorem cex1_CUR_keeps : IsHit cex1 (restrict (obsCUR cex1)) ⟨tT, .N⟩ :=
  (T_CUR cex1).2 tT cex1_ref (by decide)

/-! ### CEX-2: the read-only fixpoint over saved rules (K1S) -/

/-- The sink rule was never saved (the previous run reached it only in D): K1S drops the value. -/
theorem cex2_K1S_loses (ℓ : Layer) : ¬ IsHit cex1 (restrict (obsK1S cex1 [wrapA])) ⟨tT, ℓ⟩ := by
  rw [isHit_iff_of_closed cex1 _ 2 (by decide) (by decide)]
  cases ℓ <;> decide

/-- With the sink rule saved, K1S keeps the N report. -/
theorem cex2_K1S_saved_keeps : IsHit cex1 (restrict (obsK1S cex1 cex1Body)) ⟨tT, .N⟩ :=
  hit_of_mem cex1 _ 4 (by decide)

/-- CEX-2b: an unrelated always-D consumer makes both observations non-empty and equal, so K1S cuts
x.a.a.$ to x.a.[any]/D: the report goes from N (confirmed) to D (provisional). -/
def leaveZ : Rule := .move [fx] [fz] .leave
def cex2bBody : List Rule := [wrapA, .sink (ex [fx, fa, fa, fa]) tT, leaveZ]
def cex2bAfter : List After := [.data (an [fz]) 0 tU]

def cex2bRows : List Row :=
  [⟨ex [0, 1, 1, 1], .extTarget 100⟩,
   ⟨an [0], .extLeave (an [5])⟩,
   ⟨ex [0], .extLeave (an [5])⟩,
   ⟨ex [0, 1, 1], .int (ex [0, 1, 1, 1])⟩,
   ⟨ex [0], .int (an [0, 1])⟩,
   ⟨ex [0, 1], .int (an [0, 1, 1])⟩,
   ⟨ex [0, 1, 1], .int (an [0, 1, 1, 1])⟩,
   ⟨an [0, 1, 1], .int (an [0, 1, 1, 1])⟩,
   ⟨an [0], .int (an [0, 1])⟩,
   ⟨ex [0, 1], .int (ex [0, 1, 1])⟩,
   ⟨ex [0], .int (ex [0, 1])⟩,
   ⟨an [0, 1], .int (an [0, 1, 1])⟩]

def cex2b : Sys := ⟨cex2bBody, cex2bAfter, cex2bRows, [], 3, [vN [fx]]⟩

theorem cex2b_rows_are_pullback : pullbackRows cex2bBody cex2bAfter 3 12 = cex2bRows := by decide
theorem cex2b_S1 : S1 cex2b := backClosed_S1 cex2b (by decide)
theorem cex2b_ref : IsHit cex2b refGate ⟨tT, .N⟩ := hit_of_mem cex2b refGate 4 (by decide)

theorem cex2b_K1S_demotes :
    IsHit cex2b (restrict (obsK1S cex2b [wrapA, leaveZ])) ⟨tT, .D⟩ ∧
    ¬ IsHit cex2b (restrict (obsK1S cex2b [wrapA, leaveZ])) ⟨tT, .N⟩ := by
  rw [isHit_iff_of_closed cex2b _ 3 (by decide) (by decide),
      isHit_iff_of_closed cex2b _ 3 (by decide) (by decide)]
  decide

/-! ### CEX-3: V2 without transitivity (V2N) -/

/-- `sinkT(y); y = x.a.a; x = wrap(x)`: the start of x.a.$ has only int rows; the sink is reached
two iterations later through y. -/
def cex3Body : List Rule := [.sink (ex [fy]) tT, .move [fx, fa, fa] [fy] .rep, wrapA]

def cex3Rows : List Row :=
  [⟨ex [2], .extTarget 100⟩,
   ⟨ex [0, 1, 1], .int (ex [2])⟩,
   ⟨ex [0, 1, 1], .int (an [2])⟩,
   ⟨ex [0, 1], .int (ex [0, 1, 1])⟩,
   ⟨ex [0], .int (an [0, 1])⟩,
   ⟨ex [0, 1], .int (an [0, 1, 1])⟩,
   ⟨ex [0], .int (ex [0, 1])⟩]

def cex3 : Sys := ⟨cex3Body, [], cex3Rows, [], 3, [vN [fx]]⟩

theorem cex3_rows_are_pullback : pullbackRows cex3Body [] 3 12 = cex3Rows := by decide
theorem cex3_S1 : S1 cex3 := backClosed_S1 cex3 (by decide)
theorem cex3_table : closedTable cex3Rows (reachTbl cex3Rows) = true := by decide
theorem cex3_ref : IsHit cex3 refGate ⟨tT, .N⟩ := hit_of_mem cex3 refGate 4 (by decide)

theorem cex3_V2N_loses (ℓ : Layer) : ¬ IsHit cex3 (restrict (obsV2N cex3)) ⟨tT, ℓ⟩ := by
  rw [isHit_iff_of_closed cex3 _ 2 (by decide) (by decide)]
  cases ℓ <;> decide

theorem cex3_V2_keeps : IsHit cex3 (restrict (obsV2 cex3 (reachTbl cex3Rows))) ⟨tT, .N⟩ :=
  (T_V2 cex3 _ cex3_S1 cex3_table).2 tT cex3_ref (by decide)

/-! ### CEX-4: an `[any]` leave exit read as a value (naive ExtObs) loses an N data result -/

/-- The rejected choice for ExtObs(extLeave γ, ℓ): ENC of the representative value (γ, ℓ). For an
`[any]` γ, C5 then yields D, although exact members of γ within budget yield N. -/
def encSigNaive (S : Sys) (γ : Pat) (ℓ : Layer) : List Item := enc S ⟨γ.path, γ.tail, ℓ⟩

def extObsNaive (S : Sys) (e : Exit) (ℓ : Layer) : List Item :=
  match e with
  | .extTarget t => (visible S ⟨t, ℓ⟩).toList
  | .extLeave γ => encSigNaive S γ ℓ
  | .int _ => []

def obsV2naive (S : Sys) (tbl : Row → List Row) (v : Val) : List Item :=
  enc S v ++ (starts S v).flatMap (fun s => (tbl s.1).flatMap (fun r => extObsNaive S r.exit s.2))

/-- `while (..) { x = wrap(x) }; ret = x` with B demand on `ret.a.a.$` (budget 5); coarse
(`[any]`) rows, which still satisfy S1. -/
def leaveR : Rule := .move [fx] [fr] .leave
def cex4Body : List Rule := [wrapA, leaveR]
def cex4After : List After := [.data (ex [fr, fa, fa]) 5 td]
def cex4Rows : List Row := [⟨an [fx], .extLeave (an [fr])⟩, ⟨an [fx], .int (an [fx, fa])⟩]
def cex4 : Sys := ⟨cex4Body, cex4After, cex4Rows, [], 4, [vN [fx]]⟩

theorem cex4_S1 : S1 cex4 := backClosed_S1 cex4 (by decide)
theorem cex4_table : closedTable cex4Rows (reachTbl cex4Rows) = true := by decide
theorem cex4_ref : IsHit cex4 refGate ⟨td, .N⟩ := hit_of_mem cex4 refGate 4 (by decide)

theorem cex4_naive_demotes :
    IsHit cex4 (restrict (obsV2naive cex4 (reachTbl cex4Rows))) ⟨td, .D⟩ ∧
    ¬ IsHit cex4 (restrict (obsV2naive cex4 (reachTbl cex4Rows))) ⟨td, .N⟩ := by
  rw [isHit_iff_of_closed cex4 _ 3 (by decide) (by decide),
      isHit_iff_of_closed cex4 _ 3 (by decide) (by decide)]
  decide

theorem cex4_V2_keeps : IsHit cex4 (restrict (obsV2 cex4 (reachTbl cex4Rows))) ⟨td, .N⟩ :=
  (T_V2 cex4 _ cex4_S1 cex4_table).2 td cex4_ref (by decide)

/-! ### CEX-5: rows without the field-limit preimage (S1 fails); V2 drops, CUR keeps -/

/-- FL = 2. `x = wrap(x)`; in-loop sinks: T at x.a.a.c.$ (reached only through the field-limit
value x.a.a.[any]/D) and U on x.[any] (confirmed). The rows are an exact pullback that ignores the
field limit, plus the U row. -/
def cex5Body : List Rule := [wrapA, .sink (ex [fx, fa, fa, fc]) tT, .sink (an [fx]) tU]
def cex5Rows : List Row :=
  [⟨an [fx], .extTarget tU⟩, ⟨ex [fx, fa, fa, fc], .extTarget tT⟩,
   ⟨ex [fx, fa, fc], .int (ex [fx, fa, fa, fc])⟩, ⟨ex [fx, fc], .int (ex [fx, fa, fc])⟩]
def cex5 : Sys := ⟨cex5Body, [], cex5Rows, [tU], 2, [vN [fx]]⟩

theorem cex5_table : closedTable cex5Rows (reachTbl cex5Rows) = true := by decide
theorem cex5_not_backClosed : backClosed cex5Body [] 2 cex5Rows = false := by decide
theorem cex5_ref : IsHit cex5 refGate ⟨tT, .D⟩ := hit_of_mem cex5 refGate 4 (by decide)

theorem cex5_V2_loses (ℓ : Layer) : ¬ IsHit cex5 (restrict (obsV2 cex5 (reachTbl cex5Rows))) ⟨tT, ℓ⟩ := by
  rw [isHit_iff_of_closed cex5 _ 1 (by decide) (by decide)]
  cases ℓ <;> decide

theorem cex5_CUR_keeps : ∃ ℓ, IsHit cex5 (restrict (obsCUR cex5)) ⟨tT, ℓ⟩ :=
  (T_CUR cex5).1 _ cex5_ref (by decide)

/-- These rows violate S1 (otherwise T-V2 would keep the report). -/
theorem cex5_not_S1 : ¬ S1 cex5 := by
  intro h
  obtain ⟨ℓ, hh⟩ := (T_V2 cex5 _ h cex5_table).1 _ cex5_ref (by decide)
  exact cex5_V2_loses ℓ hh

/-- With the pullback rows (which include the field-limit preimage) S1 holds and V2 keeps it. -/
def cex5PRows : List Row :=
  [⟨an [0, 1, 1], .extTarget 100⟩, ⟨an [0], .extTarget 101⟩, ⟨an [0, 1], .int (an [0, 1, 1])⟩,
   ⟨ex [0], .int (an [0, 1])⟩, ⟨an [0], .int (an [0, 1])⟩]
def cex5P : Sys := { cex5 with rows := cex5PRows }
theorem cex5P_rows_are_pullback : pullbackRows cex5Body [] 2 12 = cex5PRows := by decide
theorem cex5P_S1 : S1 cex5P := backClosed_S1 cex5P (by decide)
theorem cex5P_ref : IsHit cex5P refGate ⟨tT, .D⟩ := hit_of_mem cex5P refGate 4 (by decide)
theorem cex5P_V2_keeps : ∃ ℓ, IsHit cex5P (restrict (obsV2 cex5P (reachTbl cex5PRows))) ⟨tT, ℓ⟩ :=
  (T_V2 cex5P (reachTbl cex5PRows) cex5P_S1 (by decide)).1 ⟨tT, .D⟩ cex5P_ref (by decide)

/-! ### KI1 shape: `x = wrap_f(x)` at the repeat port (one field per iteration), `ret = x` at the
leave port, consumers of `ret` after the loop. FL = 4 unless stated. -/

def wrapF : Rule := .move [fx] [fx, ff] .rep
def ki1Body : List Rule := [wrapF, leaveR]

def ki1Rows : List Row :=
  [⟨an [fx], .extLeave (an [fr])⟩, ⟨ex [fx], .extLeave (an [fr])⟩,
   ⟨an [fx], .int (an [fx, ff])⟩, ⟨ex [fx], .int (an [fx, ff])⟩]
def ki1Tbl : Row → List Row := reachTbl ki1Rows

/-- (i) AnyField sink on ret, target already confirmed. -/
def ki1i : Sys := ⟨ki1Body, [.sink (an [fr]) tT], ki1Rows, [tT], 4, [vN [fx]]⟩

theorem ki1i_rows_are_pullback : pullbackRows ki1Body [.sink (an [fr]) tT] 4 12 = ki1Rows := by decide
theorem ki1i_S1 : S1 ki1i := backClosed_S1 ki1i (by decide)

def chainF : List Val :=
  [vN [fx], vN [fx, ff], vN [fx, ff, ff], vN [fx, ff, ff, ff], vN [fx, ff, ff, ff, ff], ⟨[fx, ff], .any, .D⟩]

/-- CUR keeps every N word up to the field limit (6 head values for FL = 4). -/
theorem ki1i_CUR_heads (v : Val) : InH ki1i (restrict (obsCUR ki1i)) v ↔ v ∈ chainF := by
  rw [inH_iff_of_closed ki1i _ 6 (by decide) (by decide)]
  have : (runFuel ki1i (restrict (obsCUR ki1i)) 6).1 = chainF := by decide
  rw [this]

/-- V2 drops the N words: their only exits are N hits of the confirmed target (1 head value). -/
theorem ki1i_V2_heads (v : Val) : InH ki1i (restrict (obsV2 ki1i ki1Tbl)) v ↔ v ∈ [vN [fx]] := by
  rw [inH_iff_of_closed ki1i _ 1 (by decide) (by decide)]
  have : (runFuel ki1i (restrict (obsV2 ki1i ki1Tbl)) 1).1 = [vN [fx]] := by decide
  rw [this]

theorem ki1i_reports :
    IsHit ki1i refGate ⟨tT, .N⟩ ∧ IsHit ki1i refGate ⟨tT, .D⟩ ∧
    IsHit ki1i (restrict (obsV2 ki1i ki1Tbl)) ⟨tT, .N⟩ ∧
    ¬ IsHit ki1i (restrict (obsV2 ki1i ki1Tbl)) ⟨tT, .D⟩ := by
  rw [isHit_iff_of_closed ki1i _ 6 (by decide) (by decide),
      isHit_iff_of_closed ki1i _ 6 (by decide) (by decide),
      isHit_iff_of_closed ki1i _ 1 (by decide) (by decide),
      isHit_iff_of_closed ki1i _ 1 (by decide) (by decide)]
  decide

/-- (i') The same with hand-written `[any]` rows at every depth 0..3 (entry x.f^j.[any], exits
ret.f^j.[any] and x.f^(j+1).[any]); these coarsen the pullback, S1 holds. -/
def fs : Nat → List Nat
  | 0 => []
  | n + 1 => ff :: fs n
def depthRows (K : Nat) : List Row := (List.range (K + 1)).flatMap (fun j =>
  [⟨an (fx :: fs j), .extLeave (an (fr :: fs j))⟩, ⟨an (fx :: fs j), .int (an (fx :: fs (j + 1)))⟩])
def ki1d : Sys := { ki1i with rows := depthRows 3 }

theorem ki1d_S1 : S1 ki1d := backClosed_S1 ki1d (by decide)
theorem ki1d_counts :
    (runFuel ki1d (restrict (obsCUR ki1d)) 6).1.length = 6 ∧
    closedSt ki1d (restrict (obsCUR ki1d)) (runFuel ki1d (restrict (obsCUR ki1d)) 6) = true ∧
    (runFuel ki1d (restrict (obsV2 ki1d (reachTbl (depthRows 3)))) 1).1 = [vN [fx]] ∧
    closedSt ki1d (restrict (obsV2 ki1d (reachTbl (depthRows 3))))
      (runFuel ki1d (restrict (obsV2 ki1d (reachTbl (depthRows 3)))) 1) = true := by decide

/-- (ii) The target is not confirmed: V2 keeps the N chain to the field limit, as CUR does. -/
def ki1ii : Sys := { ki1i with confirmed := [] }
theorem ki1ii_V2_heads (v : Val) : InH ki1ii (restrict (obsV2 ki1ii ki1Tbl)) v ↔ v ∈ chainF := by
  rw [inH_iff_of_closed ki1ii _ 6 (by decide) (by decide)]
  have : (runFuel ki1ii (restrict (obsV2 ki1ii ki1Tbl)) 6).1 = chainF := by decide
  rw [this]

/-- (iii) B demand `ret.[any]` with C5 budget 1: deep words give D at B, but the row-level exit
`ret.[any]` has members within budget, so every N start signs (d, N): V2 does not cut. -/
def ki1iii : Sys := ⟨ki1Body, [.data (an [fr]) 1 td], ki1Rows, [], 4, [vN [fx]]⟩
theorem ki1iii_rows_are_pullback : pullbackRows ki1Body [.data (an [fr]) 1 td] 4 12 = ki1Rows := by decide
theorem ki1iii_S1 : S1 ki1iii := backClosed_S1 ki1iii (by decide)
theorem ki1iii_V2_heads (v : Val) : InH ki1iii (restrict (obsV2 ki1iii ki1Tbl)) v ↔ v ∈ chainF := by
  rw [inH_iff_of_closed ki1iii _ 6 (by decide) (by decide)]
  have : (runFuel ki1iii (restrict (obsV2 ki1iii ki1Tbl)) 6).1 = chainF := by decide
  rw [this]

/-- (iii-b) One exact B pattern per depth (`ret.f^j.$`, j ≤ 3, budget 1, same exit id), FL = 3.
The pullback contains `[any]` rows for D values (needed by S1); they also admit the exact N words
and reach the shallow exit ret.f.$ through `x.[any] → x.f.[any]`: V2 still does not cut. -/
def exactAfter (FL : Nat) : List After := (List.range (FL + 1)).map (fun j => .data (ex (fr :: fs j)) 1 td)
def ki1iiibRows : List Row :=
  [⟨ex [0], .extLeave (ex [4])⟩, ⟨ex [0], .extLeave (an [4])⟩,
   ⟨ex [0, 3], .extLeave (ex [4, 3])⟩, ⟨ex [0, 3], .extLeave (an [4, 3])⟩,
   ⟨ex [0, 3, 3], .extLeave (ex [4, 3, 3])⟩, ⟨ex [0, 3, 3], .extLeave (an [4, 3, 3])⟩,
   ⟨ex [0, 3, 3, 3], .extLeave (ex [4, 3, 3, 3])⟩, ⟨ex [0, 3, 3, 3], .extLeave (an [4, 3, 3, 3])⟩,
   ⟨an [0, 3, 3, 3], .extLeave (an [4, 3, 3, 3])⟩,
   ⟨ex [0], .int (ex [0, 3])⟩, ⟨ex [0], .int (an [0, 3])⟩,
   ⟨ex [0, 3], .int (ex [0, 3, 3])⟩, ⟨ex [0, 3], .int (an [0, 3, 3])⟩,
   ⟨ex [0, 3, 3], .int (ex [0, 3, 3, 3])⟩, ⟨ex [0, 3, 3], .int (an [0, 3, 3, 3])⟩,
   ⟨an [0, 3, 3], .int (an [0, 3, 3, 3])⟩, ⟨an [0, 3], .int (an [0, 3, 3])⟩,
   ⟨an [0], .int (an [0, 3])⟩]
def ki1iiib : Sys := ⟨ki1Body, exactAfter 3, ki1iiibRows, [], 3, [vN [fx]]⟩
theorem ki1iiib_rows_are_pullback : pullbackRows ki1Body (exactAfter 3) 3 12 = ki1iiibRows := by decide
theorem ki1iiib_S1 : S1 ki1iiib := backClosed_S1 ki1iiib (by decide)
theorem ki1iiib_counts :
    (runFuel ki1iiib (restrict (obsCUR ki1iiib)) 5).1.length = 5 ∧
    (runFuel ki1iiib (restrict (obsV2 ki1iiib (reachTbl ki1iiibRows))) 5).1.length = 5 ∧
    closedSt ki1iiib (restrict (obsV2 ki1iiib (reachTbl ki1iiibRows)))
      (runFuel ki1iiib (restrict (obsV2 ki1iiib (reachTbl ki1iiibRows))) 5) = true := by decide

/-- (iii-c) The same with exact-only rows. They are not backward closed (no rows for `[any]`
values), so T-V2 does not apply; V2 now cuts above the budget (3 head values), and in this example
the report set is still that of the reference. -/
def exactRows (FL : Nat) : List Row := (List.range (FL + 1)).flatMap (fun j =>
  [⟨ex (fx :: fs j), .extLeave (ex (fr :: fs j))⟩, ⟨ex (fx :: fs j), .int (ex (fx :: fs (j + 1)))⟩])
def ki1iiic : Sys := { ki1iiib with rows := exactRows 3 }
theorem ki1iiic_facts :
    backClosed ki1Body (exactAfter 3) 3 (exactRows 3) = false ∧
    (runFuel ki1iiic (restrict (obsV2 ki1iiic (reachTbl (exactRows 3)))) 5).1 =
      [vN [fx], vN [fx, ff], ⟨[fx, ff], .any, .D⟩] ∧
    closedSt ki1iiic (restrict (obsV2 ki1iiic (reachTbl (exactRows 3))))
      (runFuel ki1iiic (restrict (obsV2 ki1iiic (reachTbl (exactRows 3)))) 5) = true ∧
    closedSt ki1iiic refGate (runFuel ki1iiic refGate 5) = true ∧
    (hitsOf ki1iiic (runFuel ki1iiic refGate 5)).eraseDups = [⟨td, .N⟩, ⟨td, .D⟩] ∧
    (hitsOf ki1iiic (runFuel ki1iiic (restrict (obsV2 ki1iiic (reachTbl (exactRows 3)))) 5)).eraseDups =
      [⟨td, .N⟩, ⟨td, .D⟩] := by decide

/-- (iv) A confirmed AnyField target and an unconfirmed exact exit ret.f.f.$: the shallow
unconfirmed exit keeps every N word (V2 = CUR = 6 head values). -/
def ivAfter : List After := [.sink (an [fr]) tT, .sink (ex [fr, ff, ff]) tU]
def ki1ivRows : List Row :=
  [⟨an [0], .extLeave (an [4])⟩, ⟨ex [0], .extLeave (an [4])⟩,
   ⟨ex [0, 3, 3], .extLeave (ex [4, 3, 3])⟩, ⟨ex [0, 3], .extLeave (an [4, 3])⟩,
   ⟨ex [0, 3, 3], .extLeave (an [4, 3, 3])⟩, ⟨an [0], .int (an [0, 3])⟩,
   ⟨ex [0], .int (an [0, 3])⟩, ⟨ex [0, 3], .int (ex [0, 3, 3])⟩,
   ⟨ex [0, 3], .int (an [0, 3, 3])⟩, ⟨ex [0], .int (ex [0, 3])⟩]
def ki1iv : Sys := ⟨ki1Body, ivAfter, ki1ivRows, [tT], 4, [vN [fx]]⟩
theorem ki1iv_rows_are_pullback : pullbackRows ki1Body ivAfter 4 12 = ki1ivRows := by decide
theorem ki1iv_S1 : S1 ki1iv := backClosed_S1 ki1iv (by decide)
theorem ki1iv_V2_heads (v : Val) : InH ki1iv (restrict (obsV2 ki1iv (reachTbl ki1ivRows))) v ↔ v ∈ chainF := by
  rw [inH_iff_of_closed ki1iv _ 6 (by decide) (by decide)]
  have : (runFuel ki1iv (restrict (obsV2 ki1iv (reachTbl ki1ivRows))) 6).1 = chainF := by decide
  rw [this]

/-! ## Axiom audit -/

#print axioms gate_sound
#print axioms restrict_gateOK
#print axioms T_CUR
#print axioms T_V2
#print axioms T_V2_coarser
#print axioms S1_gate_complete
#print axioms S1_coarsen
#print axioms backClosed_S1
#print axioms preCover_sound
#print axioms inH_iff_of_closed
#print axioms isHit_iff_of_closed
#print axioms cex1_K1L_loses
#print axioms cex1_V2N_loses
#print axioms cex1_V2_keeps
#print axioms cex2_K1S_loses
#print axioms cex2b_K1S_demotes
#print axioms cex3_V2N_loses
#print axioms cex3_V2_keeps
#print axioms cex4_naive_demotes
#print axioms cex4_V2_keeps
#print axioms cex5_V2_loses
#print axioms cex5_not_S1
#print axioms cex5P_V2_keeps
#print axioms ki1i_CUR_heads
#print axioms ki1i_V2_heads
#print axioms ki1i_reports
#print axioms ki1d_counts
#print axioms ki1ii_V2_heads
#print axioms ki1iii_V2_heads
#print axioms ki1iiib_counts
#print axioms ki1iiic_facts
#print axioms ki1iv_V2_heads

end ApSpec.LoopRepeatSignature
