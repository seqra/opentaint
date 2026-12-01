/-
  ApSpec.O1Witness — target propagation after a removed DEMAND witness (O1 review, 1 Dec 2026). It answers review
  finding 6: `O1SaAnyPremise.saP` does not use its premise, so it says nothing about the targets of the premise.
  Here the premise is a list of members and the caller sites bind the members; the theorems compare the sites where
  a target row of the premise joins, for the native witness, for rule W, and for rule SA-P (O1 design §6, §10).

  Notation. `S` = call sites of the callee (one offer each). `M` = premise members (a single premise = one member; a
  `PremiseSet` = two or more). `bind s m` = the layer in which site `s` binds member `m` (`none` = not bound). In the
  code (RunMethodCallServices.applyTarget, KaryJoin, emitTargetBinding) the binding layer is DEMAND when the caller
  layer, the selected layer or the link layer is DEMAND; a NORMAL target needs every binding in NORMAL.

  Model.
  - `joinsD bind ms s`: a DEMAND target of premise `ms` joins at `s` (every member is bound).
  - `joinsN bind ms s`: a NORMAL target joins at `s` (every member is bound in NORMAL).
  - `armSites ... n d`: the sites where some target arm of one witness joins; `n` = a NORMAL arm exists (a NORMAL fact
    holds the sink, or a saved NORMAL target exists), `d` = a DEMAND arm exists.
  - Native: `n` and `d` as found. Rule W: `d := false` when a saved NORMAL target exists. Rule SA-P: the DEMAND
    reply that holds the sink goes; by `O1SaAnyPremise.removed_sink_normal` a NORMAL cover holds the sink, so the
    arm set is again `n = true, d = false` (unless another DEMAND fact holds the sink).

  This file proves:
  1. `joinsN_joinsD`: a NORMAL join is a DEMAND join (N sites ⊆ D sites).
  2. `native_sites`, `nOnly_sites`: with both arms the join sites are the DEMAND sites; with the NORMAL arm only they
     are the NORMAL sites. So W and SA-P lose exactly the sites that join in DEMAND and not in NORMAL (`lost_iff`).
  3. `anchor_keeps`: if some site joins in NORMAL (an ANCHOR), the NORMAL arm alone keeps a join: the sink stays
     reached upward. This is the only condition; the premise size is not one.
  4. Vectors: `Nd` (review finding 3, test MustCoverNdTargetAttackTest): members a, b; c1 binds a (N), c2 binds b (N),
     c3 binds a (N) and b (D). No NORMAL join, one DEMAND join (c3): W and SA-P under this premise lose every join.
     `Single`: one member, c1 (N), c3 (D): the NORMAL arm keeps c1, loses c3 (a second route; the sink stays
     reached). `SingleOrphan`: one member, only c3 (D): no anchor, so the single premise loses the join too.

  NOT CLAIMED: that the production code meets the anchor condition at each skip (a saved NORMAL target can come from
  an earlier run whose sites are not the sites of this run); report equality (it is measured, design §7).

  All proofs are constructive (see the `#print axioms` lines).
-/

namespace ApSpec.O1Witness

inductive Lay | n | d
  deriving DecidableEq, Repr

section Generic
variable {S M : Type} (bind : S → M → Option Lay)

def joinsD (ms : List M) (s : S) : Bool := ms.all (fun m => (bind s m).isSome)

def joinsN (ms : List M) (s : S) : Bool := ms.all (fun m => decide (bind s m = some Lay.n))

/-- The sites where an arm of one witness of premise `ms` joins. -/
def armSites (ms : List M) (sites : List S) (n d : Bool) : List S :=
  sites.filter (fun s => (n && joinsN bind ms s) || (d && joinsD bind ms s))

/-- 1. A NORMAL join is a DEMAND join. -/
theorem joinsN_joinsD {ms : List M} {s : S} (h : joinsN bind ms s = true) : joinsD bind ms s = true := by
  unfold joinsN at h; unfold joinsD
  rw [List.all_eq_true] at h ⊢
  intro m hm
  have hm' := of_decide_eq_true (h m hm)
  rw [hm']; rfl

/-- 2. Both arms: the DEMAND sites. -/
theorem native_sites (ms : List M) (sites : List S) :
    armSites bind ms sites true true = sites.filter (joinsD bind ms) := by
  unfold armSites
  apply List.filter_congr
  intro s _
  cases hN : joinsN bind ms s with
  | false => simp
  | true => simp [joinsN_joinsD bind hN]

/-- 2. The NORMAL arm only (rule W after a skip; rule SA-P after a removed DEMAND witness): the NORMAL sites. -/
theorem nOnly_sites (ms : List M) (sites : List S) :
    armSites bind ms sites true false = sites.filter (joinsN bind ms) := by
  unfold armSites
  apply List.filter_congr
  intro s _
  cases joinsN bind ms s <;> rfl

/-- 2. A site is lost exactly when it joins in DEMAND and not in NORMAL. -/
theorem lost_iff (ms : List M) (s : S) :
    (joinsD bind ms s = true ∧ joinsN bind ms s = false) ↔
      ((true && joinsN bind ms s) || (true && joinsD bind ms s)) = true ∧
        ((true && joinsN bind ms s) || (false && joinsD bind ms s)) = false := by
  cases joinsN bind ms s <;> cases joinsD bind ms s <;> simp

/-- 3. ANCHOR: if some site joins in NORMAL, the NORMAL arm alone keeps a join. -/
theorem anchor_keeps (ms : List M) (sites : List S) {s : S} (hs : s ∈ sites) (hN : joinsN bind ms s = true) :
    s ∈ armSites bind ms sites true false := by
  rw [nOnly_sites]
  exact List.mem_filter.mpr ⟨hs, hN⟩

end Generic

/-! ## 4. Vectors -/

namespace Nd
/-- Sites 1, 2, 3 = c1, c2, c3; members 0 = a, 1 = b. -/
def bind : Nat → Nat → Option Lay
  | 1, 0 => some .n
  | 2, 1 => some .n
  | 3, 0 => some .n
  | 3, 1 => some .d
  | _, _ => none
def sites : List Nat := [1, 2, 3]
theorem native : armSites bind [0, 1] sites true true = [3] := by decide
theorem nOnly : armSites bind [0, 1] sites true false = [] := by decide
end Nd

namespace Single
def bind : Nat → Nat → Option Lay
  | 1, 0 => some .n
  | 3, 0 => some .d
  | _, _ => none
def sites : List Nat := [1, 3]
theorem native : armSites bind [0] sites true true = [1, 3] := by decide
theorem nOnly : armSites bind [0] sites true false = [1] := by decide
end Single

namespace SingleOrphan
def bind : Nat → Nat → Option Lay
  | 3, 0 => some .d
  | _, _ => none
def sites : List Nat := [3]
theorem native : armSites bind [0] sites true true = [3] := by decide
theorem nOnly : armSites bind [0] sites true false = [] := by decide
end SingleOrphan

end ApSpec.O1Witness

#print axioms ApSpec.O1Witness.joinsN_joinsD
#print axioms ApSpec.O1Witness.native_sites
#print axioms ApSpec.O1Witness.nOnly_sites
#print axioms ApSpec.O1Witness.lost_iff
#print axioms ApSpec.O1Witness.anchor_keeps
#print axioms ApSpec.O1Witness.Nd.nOnly
#print axioms ApSpec.O1Witness.Single.nOnly
#print axioms ApSpec.O1Witness.SingleOrphan.nOnly
