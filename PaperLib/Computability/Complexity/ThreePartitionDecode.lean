module

public import PaperLib.Computability.Complexity.ThreePartition
public import PaperLib.Computability.Complexity.ThreePartitionReduction

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import all PaperLib.Computability.Complexity.ThreePartitionReduction

/-!
# Bucket Decoding for the 3-SAT to Restricted 3-Partition Reduction

Establishes mixed-radix digit extraction and Cauchy--Schwarz quadratic cancellation for the
closed-form reduction `Computability.threeSATToRestrictedThreePartition`, decoding every
three-element bucket of target sum `targetT` into either a uniform literal triple or a
vertex-incident `P`-`Q`-`L` triple.

## Main declarations

- `Computability.targetSum_threeSATToRestrictedThreePartition_pos`: positivity of `targetSum` on
  nonempty reduced instances (supporting internal `BucketClass` / `decode_bucket` bucket decoding
  for `PaperLib.Computability.Complexity.ThreePartitionSoundness`).

## References

* Thomas Garrison, Marijn J. H. Heule, Bernardo Subercaseaux, *PackIt! Gamified Rectangle
  Packing*, arXiv:2403.12195 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace Computability

/-- Positivity of `RestrictedThreePartition.targetSum` on `threeSATToRestrictedThreePartition Φ`
for every `Φ : ThreeSATInstance`. -/
public theorem targetSum_threeSATToRestrictedThreePartition_pos (Φ : ThreeSATInstance) :
    0 < RestrictedThreePartition.targetSum (threeSATToRestrictedThreePartition Φ) :=
  RestrictedThreePartition.targetSum_pos_of_isWellFormed
    (threeSATToRestrictedThreePartition_wellFormed Φ)

end Computability

end

namespace Computability

/-! ### Section 1: Internal Unfolding API and Clause Gadget Soundness -/

lemma digitPack_def (V m d5 d4 d3 d2 d1 d0 : ℕ) :
    digitPack V m d5 d4 d3 d2 d1 d0 =
      let m0 := 20; let m1 := m0 * (15 * m + 5); let m2 := m1 * (15 * m ^ 2 + 5)
      let m3 := m2 * (10 * V + 5); let m4 := m3 * (10 * V ^ 2 + 5)
      d5 * m4 + d4 * m3 + d3 * m2 + d2 * m1 + d1 * m0 + d0 := rfl

lemma clsVal_def (c : ℕ) : clsVal c = if c = 0 then 5 else if c = 1 then 6 else 8 := rfl

lemma edgeCnt_def (Φ : ThreeSATInstance) : edgeCnt Φ = 3 * Φ.clauses.length := rfl

lemma ringHalf_def (Φ : ThreeSATInstance) : ringHalf Φ = Φ.numVars * edgeCnt Φ := rfl

lemma numTriples_def (Φ : ThreeSATInstance) :
    numTriples Φ = (6 * Φ.numVars + 16) * Φ.clauses.length := rfl

lemma slotVar_def (Φ : ThreeSATInstance) (e : ℕ) : slotVar Φ e = match e % 3 with
    | 0 => clauseLit1Var Φ (e / 3) | 1 => clauseLit2Var Φ (e / 3)
    | _ => clauseLit3Var Φ (e / 3) := rfl

lemma slotPol_def (Φ : ThreeSATInstance) (e : ℕ) : slotPol Φ e = match e % 3 with
    | 0 => clauseLit1Pol Φ (e / 3) | 1 => clauseLit2Pol Φ (e / 3)
    | _ => clauseLit3Pol Φ (e / 3) := rfl

lemma vcls_def (n mcl u : ℕ) : vcls n mcl u =
    let E := 3 * mcl; let nE := n * E
    if u < nE then 2 else if u < 2 * nE then (if ((u - nE) % E) % 3 = 0 then 1 else 0)
    else if u < 3 * nE then (if ((u - 2 * nE) % E) % 3 = 0 then 0 else 1)
    else if u < 3 * nE + E then (if (u - 3 * nE) % 3 = 0 then 0 else 1)
    else let k := (u - (3 * nE + E)) % 15; if k < 5 then 0 else if k < 9 then 1 else 2 := rfl

lemma clauseIncLocal_def (k : ℕ) : clauseIncLocal k = match k with
    | 0 => [0, 1]      | 1 => [2, 3]      | 2 => [0, 2]      | 3 => [1, 3]
    | 4 => [13]        | 5 => [14, 15]    | 6 => [4, 5]      | 7 => [8, 10]
    | 8 => [6, 7]      | 9 => [9, 11, 12] | 10 => [13, 14, 15]| 11 => [4, 5]
    | 12 => [8, 11, 12]| 13 => [6, 7]     | 14 => [9, 10]    | 15 => [0, 5]
    | 16 => [1, 8, 12] | 17 => [2, 9, 11] | 18 => [3, 6]     | 19 => [7, 10, 14]
    | _ => [4, 13, 15] := rfl

lemma vertEdgeInfo_lt_r0 {Φ : ThreeSATInstance} {u : ℕ} (h : u < ringHalf Φ) :
    vertEdgeInfo Φ u = (false, 2 * u, 2 * (u / edgeCnt Φ * edgeCnt Φ +
      (if u % edgeCnt Φ = 0 then edgeCnt Φ - 1 else u % edgeCnt Φ - 1)) + 1, 0) := by
  change (if u < ringHalf Φ then _ else _) = _; rw [ite_eq_left h]

lemma vertEdgeInfo_lt_r1 {Φ : ThreeSATInstance} {u : ℕ} (h1 : ¬ u < ringHalf Φ)
    (h2 : u < 2 * ringHalf Φ) :
    vertEdgeInfo Φ u = (false, 2 * (u - ringHalf Φ), 2 * (u - ringHalf Φ) + 1, 0) := by
  change (if u < ringHalf Φ then _ else if u < 2 * ringHalf Φ then _ else _) = _
  rw [ite_eq_right h1, ite_eq_left h2]

lemma vertEdgeInfo_lt_r2 {Φ : ThreeSATInstance} {u : ℕ} (h1 : ¬ u < ringHalf Φ)
    (h2 : ¬ u < 2 * ringHalf Φ) (h3 : u < 3 * ringHalf Φ) :
    vertEdgeInfo Φ u =
      let u' := u - 2 * ringHalf Φ; let v := u' / edgeCnt Φ; let e := u' % edgeCnt Φ
      if v ≠ slotVar Φ e then (false, 2 * u', 2 * u' + 1, 0)
      else let re := 2 * u' + (if slotPol Φ e then 0 else 1)
        let cb := 2 * ringHalf Φ + 16 * (e / 3)
        if e % 3 = 0 then (true, re, cb, cb + 1)
        else if e % 3 = 1 then (true, re, cb, cb + 2) else (false, re, cb + 13, 0) := by
  change (if u < ringHalf Φ then _ else if u < 2 * ringHalf Φ then _ else
    if u < 3 * ringHalf Φ then _ else _) = _
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]

lemma vertEdgeInfo_lt_r3 {Φ : ThreeSATInstance} {u : ℕ} (h1 : ¬ u < ringHalf Φ)
    (h2 : ¬ u < 2 * ringHalf Φ) (h3 : ¬ u < 3 * ringHalf Φ)
    (h4 : u < 3 * ringHalf Φ + edgeCnt Φ) :
    vertEdgeInfo Φ u =
      let e := u - 3 * ringHalf Φ
      let re := 2 * (slotVar Φ e * edgeCnt Φ + e) + (if slotPol Φ e then 1 else 0)
      let cb := 2 * ringHalf Φ + 16 * (e / 3)
      if e % 3 = 0 then (true, re, cb + 2, cb + 3)
      else if e % 3 = 1 then (true, re, cb + 1, cb + 3) else (true, re, cb + 14, cb + 15) := by
  change (if u < ringHalf Φ then _ else if u < 2 * ringHalf Φ then _ else
    if u < 3 * ringHalf Φ then _ else if u < 3 * ringHalf Φ + edgeCnt Φ then _ else _) = _
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left h4]

lemma vertEdgeInfo_ge_r4 {Φ : ThreeSATInstance} {u : ℕ} (h1 : ¬ u < ringHalf Φ)
    (h2 : ¬ u < 2 * ringHalf Φ) (h3 : ¬ u < 3 * ringHalf Φ)
    (h4 : ¬ u < 3 * ringHalf Φ + edgeCnt Φ) :
    vertEdgeInfo Φ u =
      let u' := u - (3 * ringHalf Φ + edgeCnt Φ); let cb := 2 * ringHalf Φ + 16 * (u' / 15)
      let clL : List (Bool × ℕ × ℕ × ℕ) :=
        [(false,4,5,0),(false,8,10,0),(false,6,7,0),(true,9,11,12),(true,13,14,15),
         (false,4,5,0),(true,8,11,12),(false,6,7,0),(false,9,10,0),(false,0,5,0),
         (true,1,8,12),(true,2,9,11),(false,3,6,0),(true,7,10,14),(true,4,13,15)]
      let info := clL.getD (u' % 15) (false, 0, 0, 0)
      (info.1, cb + info.2.1, cb + info.2.2.1, cb + info.2.2.2) := by
  change (if u < ringHalf Φ then _ else if u < 2 * ringHalf Φ then _ else
    if u < 3 * ringHalf Φ then _ else if u < 3 * ringHalf Φ + edgeCnt Φ then _ else _) = _
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4]; rfl

lemma vertInc_def (Φ : ThreeSATInstance) (u : ℕ) : vertInc Φ u =
    let info := vertEdgeInfo Φ u
    if info.1 then [info.2.1, info.2.2.1, info.2.2.2] else [info.2.1, info.2.2.1] := rfl

lemma localVertToGlobal_def (Φ : ThreeSATInstance) (j k : ℕ) : localVertToGlobal Φ j k =
    if k < 6 then let e := 3 * j + k / 2
      if k % 2 = 0 then 2 * ringHalf Φ + slotVar Φ e * edgeCnt Φ + e else 3 * ringHalf Φ + e
    else 3 * ringHalf Φ + edgeCnt Φ + 15 * j + (k - 6) := rfl

lemma tvByCls_def (Φ : ThreeSATInstance) (t c : ℕ) : tvByCls Φ t c =
    if c = 0 then (tripleVerts Φ t).1
    else if c = 1 then (tripleVerts Φ t).2.1 else (tripleVerts Φ t).2.2 := rfl

lemma lItem_def (V m c t : ℕ) (isReal : Bool) : lItem V m c t isReal =
    let t1 := t + 1; let al := if c < 2 then 3 * m + t1 else 3 * m - 2 * t1
    let as_ := if c < 2 then 3 * m ^ 2 + t1 ^ 2 else 3 * m ^ 2 - 2 * t1 ^ 2
    digitPack V m (clsVal c) (2 * V ^ 2) (2 * V) as_ al
      (if isReal then 2 else if c = 0 then 4 else 1) := rfl

lemma pItem0_def (V m c u dt : ℕ) : pItem0 V m c u dt =
    let c1 := if c = 0 then 1 else 0; let u1 := u + 1
    digitPack V m (clsVal c1) (2 * V ^ 2 + u1 ^ 2) (2 * V + u1) (3 * m ^ 2) (3 * m) dt := rfl

lemma pItemDiff_def (V m c u e0 e1 dt : ℕ) : pItemDiff V m c u e0 e1 dt =
    let c1 := if c = 0 then 1 else 0; let u1 := u + 1
    let al := if c < 2 then 3 * m + (e0 + 1) - (e1 + 1) else 3 * m + 2 * (e1 + 1) - 2 * (e0 + 1)
    let as_ := if c < 2 then 3 * m ^ 2 + (e0 + 1) ^ 2 - (e1 + 1) ^ 2
      else 3 * m ^ 2 + 2 * (e1 + 1) ^ 2 - 2 * (e0 + 1) ^ 2
    digitPack V m (clsVal c1) (2 * V ^ 2 + u1 ^ 2) (2 * V + u1) as_ al dt := rfl

lemma qItem_def (V m c u e dt : ℕ) : qItem V m c u e dt =
    let c2 := if c = 2 then 1 else 2; let u1 := u + 1; let e1 := e + 1
    let al := if c < 2 then 3 * m - e1 else 3 * m + 2 * e1
    let as_ := if c < 2 then 3 * m ^ 2 - e1 ^ 2 else 3 * m ^ 2 + 2 * e1 ^ 2
    digitPack V m (clsVal c2) (2 * V ^ 2 - u1 ^ 2) (2 * V - u1) as_ al dt := rfl

lemma lChunk_def (Φ : ThreeSATInstance) (t : ℕ) : lChunk Φ t =
    let V := numVerts Φ; let m := numTriples Φ
    [lItem V m 0 t true, lItem V m 0 t false, lItem V m 1 t true,
     lItem V m 1 t false, lItem V m 2 t true, lItem V m 2 t false] := rfl

lemma vertChunk_def (Φ : ThreeSATInstance) (u : ℕ) : vertChunk Φ u =
    let V := numVerts Φ; let m := numTriples Φ
    let c := vcls Φ.numVars Φ.clauses.length u; let info := vertEdgeInfo Φ u
    if info.1 then
      [pItem0 V m c u (if c = 0 then 0 else 1), pItem0 V m c u (if c = 0 then 2 else 0),
       pItemDiff V m c u info.2.1 info.2.2.1 (if c = 0 then 2 else 0),
       qItem V m c u info.2.2.2 (if c = 0 then 2 else 4),
       qItem V m c u info.2.1 (if c = 0 then 2 else 4),
       qItem V m c u info.2.1 (if c = 0 then 0 else 5)]
    else [pItem0 V m c u (if c = 0 then 0 else 3), pItem0 V m c u 2,
       qItem V m c u info.2.1 2, qItem V m c u info.2.2.1 2] := rfl

lemma threeSATToRestrictedThreePartition_eq (Φ : ThreeSATInstance) :
    threeSATToRestrictedThreePartition Φ =
      if Φ.clauses.length = 0 then [10, 12, 17]
      else (List.range (numTriples Φ)).flatMap (lChunk Φ) ++
        (List.range (numVerts Φ)).flatMap (vertChunk Φ) := rfl

lemma targetT_def (V m : ℕ) :
    targetT V m = digitPack V m 19 (6 * V ^ 2) (6 * V) (9 * m ^ 2) (9 * m) 6 := rfl

lemma tValZ_def (c t : ℕ) : tValZ c t = if c < 2 then (t : ℤ) + 1 else -2 * ((t : ℤ) + 1) := rfl

lemma tSqZ_def (c t : ℕ) :
    tSqZ c t = if c < 2 then ((t : ℤ) + 1) ^ 2 else -2 * ((t : ℤ) + 1) ^ 2 := rfl

lemma clause_gadget_sound (p : Fin 16 → Bool)
    (h6 : ∀ k : Fin 21, 6 ≤ k.val →
      ((clauseIncLocal k.val).filter fun r ↦ if hr : r < 16 then p ⟨r, hr⟩ else false).length = 1)
    (h0 : ((clauseIncLocal 0).filter
      fun r ↦ if hr : r < 16 then p ⟨r, hr⟩ else false).length = 1)
    (_h1 : ((clauseIncLocal 1).filter
      fun r ↦ if hr : r < 16 then p ⟨r, hr⟩ else false).length = 0)
    (h3 : ((clauseIncLocal 3).filter
      fun r ↦ if hr : r < 16 then p ⟨r, hr⟩ else false).length = 0)
    (h4 : ((clauseIncLocal 4).filter
      fun r ↦ if hr : r < 16 then p ⟨r, hr⟩ else false).length = 1)
    (_h5 : ((clauseIncLocal 5).filter
      fun r ↦ if hr : r < 16 then p ⟨r, hr⟩ else false).length = 0) : False := by
  have hf15 := h6 ⟨15, by decide⟩ (by decide)
  have hf6 := h6 ⟨6, by decide⟩ (by decide)
  have hf20 := h6 ⟨20, by decide⟩ (by decide)
  rw [clauseIncLocal_def] at h0 h3 h4 hf15 hf6 hf20
  simp only [List.filter_cons, List.filter_nil] at h0 h3 h4 hf15 hf6 hf20
  cases hp0 : p 0 <;> cases hp1 : p 1 <;> cases hp4 : p 4 <;> cases hp5 : p 5 <;>
    cases hp13 : p 13 <;> cases hp15 : p 15 <;>
    simp_all [show (0 : ℕ) < 16 by decide, show (1 : ℕ) < 16 by decide,
      show (4 : ℕ) < 16 by decide, show (5 : ℕ) < 16 by decide,
      show (13 : ℕ) < 16 by decide, show (15 : ℕ) < 16 by decide]

lemma targetSum_xs_eq {Φ : ThreeSATInstance} (hpos : 0 < Φ.clauses.length) :
    RestrictedThreePartition.targetSum (threeSATToRestrictedThreePartition Φ) =
      targetT (numVerts Φ) (numTriples Φ) := by
  have hm : 0 < numTriples Φ := by rw [numTriples_def]; exact Nat.mul_pos (by omega) hpos
  rw [RestrictedThreePartition.targetSum_def, xs_length_eq hpos, xs_sum_eq hpos,
    show 12 * numTriples Φ / 3 = 4 * numTriples Φ by omega, Nat.mul_div_cancel_left _ (by omega)]

inductive XsItem (Φ : ThreeSATInstance) : Type
  | l (c t : ℕ) (b : Bool) (hc : c < 3) (ht : t < numTriples Φ)
  | p0 (u dt : ℕ) (hu : u < numVerts Φ) (hdt : dt ≤ 5)
      (hmem : pItem0 (numVerts Φ) (numTriples Φ) (vcls Φ.numVars Φ.clauses.length u) u dt ∈
        vertChunk Φ u)
  | pDiff (u e0 e1 dt : ℕ) (hu : u < numVerts Φ) (hd3 : (vertEdgeInfo Φ u).1 = true)
      (he0_eq : e0 = (vertEdgeInfo Φ u).2.1) (he1_eq : e1 = (vertEdgeInfo Φ u).2.2.1)
      (he0 : e0 < numTriples Φ) (he1 : e1 < numTriples Φ) (hne : e0 ≠ e1) (hdt : dt ≤ 5)
      (hmem : pItemDiff (numVerts Φ) (numTriples Φ) (vcls Φ.numVars Φ.clauses.length u) u e0 e1 dt ∈
        vertChunk Φ u)
  | q (u e dt : ℕ) (hu : u < numVerts Φ) (he_inc : e ∈ vertInc Φ u)
      (he : e < numTriples Φ) (hdt : dt ≤ 5)
      (hmem : qItem (numVerts Φ) (numTriples Φ) (vcls Φ.numVars Φ.clauses.length u) u e dt ∈
        vertChunk Φ u)

def XsItem.val {Φ : ThreeSATInstance} : XsItem Φ → ℕ
  | .l c t b _ _ => lItem (numVerts Φ) (numTriples Φ) c t b
  | .p0 u dt _ _ _ => pItem0 (numVerts Φ) (numTriples Φ) (vcls Φ.numVars Φ.clauses.length u) u dt
  | .pDiff u e0 e1 dt _ _ _ _ _ _ _ _ _ =>
      pItemDiff (numVerts Φ) (numTriples Φ) (vcls Φ.numVars Φ.clauses.length u) u e0 e1 dt
  | .q u e dt _ _ _ _ _ =>
      qItem (numVerts Φ) (numTriples Φ) (vcls Φ.numVars Φ.clauses.length u) u e dt

def XsItem.d5 {Φ : ThreeSATInstance} : XsItem Φ → ℕ
  | .l c _ _ _ _ => clsVal c
  | .p0 u _ _ _ _ => clsVal (if vcls Φ.numVars Φ.clauses.length u = 0 then 1 else 0)
  | .pDiff u _ _ _ _ _ _ _ _ _ _ _ _ =>
      clsVal (if vcls Φ.numVars Φ.clauses.length u = 0 then 1 else 0)
  | .q u _ _ _ _ _ _ _ => clsVal (if vcls Φ.numVars Φ.clauses.length u = 2 then 1 else 2)

def XsItem.d0 {Φ : ThreeSATInstance} : XsItem Φ → ℕ
  | .l c _ b _ _ => if b then 2 else if c = 0 then 4 else 1
  | .p0 _ dt _ _ _ | .pDiff _ _ _ dt _ _ _ _ _ _ _ _ _ | .q _ _ dt _ _ _ _ _ => dt

def XsItem.d3Z {Φ : ThreeSATInstance} : XsItem Φ → ℤ
  | .l _ _ _ _ _ => 0
  | .p0 u _ _ _ _ | .pDiff u _ _ _ _ _ _ _ _ _ _ _ _ => (u : ℤ) + 1
  | .q u _ _ _ _ _ _ _ => -((u : ℤ) + 1)

def XsItem.d4Z {Φ : ThreeSATInstance} : XsItem Φ → ℤ
  | .l _ _ _ _ _ => 0
  | .p0 u _ _ _ _ | .pDiff u _ _ _ _ _ _ _ _ _ _ _ _ => ((u : ℤ) + 1) ^ 2
  | .q u _ _ _ _ _ _ _ => -(((u : ℤ) + 1) ^ 2)

def XsItem.linZ (Φ : ThreeSATInstance) : XsItem Φ → ℤ
  | .l c t _ _ _ => tValZ c t
  | .p0 _ _ _ _ _ => 0
  | .pDiff u e0 e1 _ _ _ _ _ _ _ _ _ _ =>
      let vc := vcls Φ.numVars Φ.clauses.length u
      tValZ vc e0 - tValZ vc e1
  | .q u e _ _ _ _ _ _ => -(tValZ (vcls Φ.numVars Φ.clauses.length u) e)

def XsItem.sqZ (Φ : ThreeSATInstance) : XsItem Φ → ℤ
  | .l c t _ _ _ => tSqZ c t
  | .p0 _ _ _ _ _ => 0
  | .pDiff u e0 e1 _ _ _ _ _ _ _ _ _ _ =>
      let vc := vcls Φ.numVars Φ.clauses.length u
      tSqZ vc e0 - tSqZ vc e1
  | .q u e _ _ _ _ _ _ => -(tSqZ (vcls Φ.numVars Φ.clauses.length u) e)

lemma mem_xs_classify {Φ : ThreeSATInstance} (hpos : 0 < Φ.clauses.length) {a : ℕ}
    (ha : a ∈ threeSATToRestrictedThreePartition Φ) : ∃ it : XsItem Φ, it.val = a := by
  have hm0 : Φ.clauses.length ≠ 0 := by omega
  rw [threeSATToRestrictedThreePartition_eq] at ha
  simp only [hm0, ↓reduceIte, List.mem_append, List.mem_flatMap, List.mem_range] at ha
  rcases ha with ⟨t, ht, hmem⟩ | ⟨u, hu, hmem⟩
  · rw [lChunk_def] at hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨.l 0 t true (by omega) ht, rfl⟩
    · exact ⟨.l 0 t false (by omega) ht, rfl⟩
    · exact ⟨.l 1 t true (by omega) ht, rfl⟩
    · exact ⟨.l 1 t false (by omega) ht, rfl⟩
    · exact ⟨.l 2 t true (by omega) ht, rfl⟩
    · exact ⟨.l 2 t false (by omega) ht, rfl⟩
  · have ⟨hnd, _, hbd⟩ := vertInc_props hu
    rcases hinfo : (vertEdgeInfo Φ u).1 with _ | _
    · have hi0 : (vertEdgeInfo Φ u).2.1 ∈ vertInc Φ u := by rw [vertInc_def]; simp [hinfo]
      have hi1 : (vertEdgeInfo Φ u).2.2.1 ∈ vertInc Φ u := by rw [vertInc_def]; simp [hinfo]
      have he0 := hbd _ hi0; have he1 := hbd _ hi1
      have hmem' := hmem
      rw [vertChunk_def] at hmem
      simp only [hinfo, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil,
        or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl
      · exact ⟨.p0 u _ hu (by split_ifs <;> omega) hmem', rfl⟩
      · exact ⟨.p0 u 2 hu (by omega) hmem', rfl⟩
      · exact ⟨.q u _ 2 hu hi0 he0 (by omega) hmem', rfl⟩
      · exact ⟨.q u _ 2 hu hi1 he1 (by omega) hmem', rfl⟩
    · have hi0 : (vertEdgeInfo Φ u).2.1 ∈ vertInc Φ u := by rw [vertInc_def]; simp [hinfo]
      have hi1 : (vertEdgeInfo Φ u).2.2.1 ∈ vertInc Φ u := by rw [vertInc_def]; simp [hinfo]
      have hi2 : (vertEdgeInfo Φ u).2.2.2 ∈ vertInc Φ u := by rw [vertInc_def]; simp [hinfo]
      have he0 := hbd _ hi0; have he1 := hbd _ hi1; have he2 := hbd _ hi2
      have h01 : (vertEdgeInfo Φ u).2.1 ≠ (vertEdgeInfo Φ u).2.2.1 := by
        have hnd' := hnd
        rw [vertInc_def] at hnd'
        simp only [hinfo, ↓reduceIte, List.nodup_cons, List.mem_cons,
          List.not_mem_nil, or_false, not_or] at hnd'
        exact hnd'.1.1
      have hmem' := hmem
      rw [vertChunk_def] at hmem
      simp only [hinfo, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨.p0 u _ hu (by split_ifs <;> omega) hmem', rfl⟩
      · exact ⟨.p0 u _ hu (by split_ifs <;> omega) hmem', rfl⟩
      · exact ⟨.pDiff u _ _ _ hu hinfo rfl rfl he0 he1 h01 (by split_ifs <;> omega) hmem', rfl⟩
      · exact ⟨.q u _ _ hu hi2 he2 (by split_ifs <;> omega) hmem', rfl⟩
      · exact ⟨.q u _ _ hu hi0 he0 (by split_ifs <;> omega) hmem', rfl⟩
      · exact ⟨.q u _ _ hu hi0 he0 (by split_ifs <;> omega) hmem', rfl⟩

lemma xsItem_digits {Φ : ThreeSATInstance} (it : XsItem Φ) :
    let V := numVerts Φ; let m := numTriples Φ
    ∃ d4 d3 d2 d1 : ℕ, it.val = digitPack V m it.d5 d4 d3 d2 d1 it.d0 ∧
      digitBounds V m d4 d3 d2 d1 it.d0 ∧
      (it.d5 = 5 ∨ it.d5 = 6 ∨ it.d5 = 8) ∧ d4 ≤ 3 * V ^ 2 ∧ d3 ≤ 3 * V ∧
      d2 ≤ 5 * m ^ 2 ∧ d1 ≤ 5 * m ∧ it.d0 ≤ 5 ∧
      (d3 : ℤ) - 2 * V = it.d3Z ∧ (d4 : ℤ) - 2 * V ^ 2 = it.d4Z ∧
      (d1 : ℤ) - 3 * m = it.linZ Φ ∧ (d2 : ℤ) - 3 * m ^ 2 = it.sqZ Φ := by
  rcases it with ⟨c, t, b, hc, ht⟩ | ⟨u, dt, hu, hdt, _⟩ |
      ⟨u, e0, e1, dt, hu, _, _, _, he0, he1, _, hdt, _⟩ | ⟨u, e, dt, hu, _, he, hdt, _⟩
  · have hts := Nat.pow_le_pow_left (by omega : t + 1 ≤ numTriples Φ) 2
    dsimp only [XsItem.val, XsItem.d5, XsItem.d0]
    refine ⟨_, _, _, _, rfl, lItem_bounds ht b, clsVal_mem _, by omega, by omega,
      by split_ifs <;> omega, by split_ifs <;> omega, by split_ifs <;> omega,
      by push_cast; simp [XsItem.d3Z], by push_cast; simp [XsItem.d4Z], ?_, ?_⟩
    · dsimp only [XsItem.linZ]; rw [tValZ_def]; split_ifs with hc2
      · push_cast; ring
      · rw [Nat.cast_sub (by omega : 2 * (t + 1) ≤ 3 * numTriples Φ)]; push_cast; ring
    · dsimp only [XsItem.sqZ]; rw [tSqZ_def]; split_ifs with hc2
      · push_cast; ring
      · rw [Nat.cast_sub (by omega : 2 * (t + 1) ^ 2 ≤ 3 * numTriples Φ ^ 2)]; push_cast; ring
  · have hus := Nat.pow_le_pow_left (by omega : u + 1 ≤ numVerts Φ) 2
    refine ⟨_, _, _, _, rfl, p0_bounds hu hdt, clsVal_mem _, by omega, by omega, by omega,
      by omega, hdt, by dsimp [XsItem.d3Z]; ring,
      by dsimp [XsItem.d4Z]; ring, by dsimp [XsItem.linZ]; ring,
      by dsimp [XsItem.sqZ]; ring⟩
  · have hus := Nat.pow_le_pow_left (by omega : u + 1 ≤ numVerts Φ) 2
    have h0s := Nat.pow_le_pow_left (by omega : e0 + 1 ≤ numTriples Φ) 2
    have h1s := Nat.pow_le_pow_left (by omega : e1 + 1 ≤ numTriples Φ) 2
    refine ⟨_, _, _, _, rfl, pItemDiff_bounds hu he0 he1 hdt, clsVal_mem _, by omega, by omega,
      by split_ifs <;> omega, by split_ifs <;> omega, hdt,
      by dsimp [XsItem.d3Z]; ring, by dsimp [XsItem.d4Z]; ring, ?_, ?_⟩
    · dsimp only [XsItem.linZ]; rw [tValZ_def, tValZ_def]; split_ifs with hc2
      · rw [Nat.cast_sub (by omega : e1 + 1 ≤ 3 * numTriples Φ + (e0 + 1))]; push_cast; ring
      · rw [Nat.cast_sub (by omega : 2 * (e0 + 1) ≤ 3 * numTriples Φ + 2 * (e1 + 1))]
        push_cast; ring
    · dsimp only [XsItem.sqZ]; rw [tSqZ_def, tSqZ_def]; split_ifs with hc2
      · rw [Nat.cast_sub (by omega : (e1 + 1) ^ 2 ≤ 3 * numTriples Φ ^ 2 + (e0 + 1) ^ 2)]
        push_cast; ring
      · rw [Nat.cast_sub (by omega : 2 * (e0 + 1) ^ 2 ≤
          3 * numTriples Φ ^ 2 + 2 * (e1 + 1) ^ 2)]
        push_cast; ring
  · have hus := Nat.pow_le_pow_left (by omega : u + 1 ≤ numVerts Φ) 2
    have hes := Nat.pow_le_pow_left (by omega : e + 1 ≤ numTriples Φ) 2
    refine ⟨_, _, _, _, rfl, qItem_bounds hu he hdt, clsVal_mem _, by omega, by omega,
      by split_ifs <;> omega, by split_ifs <;> omega, hdt,
      by dsimp [XsItem.d3Z]; rw [Nat.cast_sub (by omega : u + 1 ≤ 2 * numVerts Φ)]
         push_cast; ring,
      by dsimp [XsItem.d4Z]; rw [Nat.cast_sub (by omega : (u + 1) ^ 2 ≤ 2 * numVerts Φ ^ 2)]
         push_cast; ring, ?_, ?_⟩
    · dsimp only [XsItem.linZ]; rw [tValZ_def]; split_ifs with hc2
      · rw [Nat.cast_sub (by omega : e + 1 ≤ 3 * numTriples Φ)]; push_cast; ring
      · push_cast; ring
    · dsimp only [XsItem.sqZ]; rw [tSqZ_def]; split_ifs with hc2
      · rw [Nat.cast_sub (by omega : (e + 1) ^ 2 ≤ 3 * numTriples Φ ^ 2)]; push_cast; ring
      · push_cast; ring

private lemma xsItem_d3Z_pyth {Φ : ThreeSATInstance} (it : XsItem Φ) :
    (it.d3Z = 0 ∧ it.d4Z = 0) ∨ (0 < it.d3Z ∧ it.d4Z = it.d3Z ^ 2) ∨
      (it.d3Z < 0 ∧ it.d4Z = -(it.d3Z ^ 2)) := by
  rcases it with ⟨c, t, b, hc, ht⟩ | ⟨u, dt, hu, hdt, _⟩ |
      ⟨u, e0, e1, dt, hu, _, _, _, he0, he1, _, hdt, _⟩ | ⟨u, e, dt, hu, _, he, hdt, _⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr (Or.inl ⟨by dsimp [XsItem.d3Z]; omega, by dsimp [XsItem.d3Z, XsItem.d4Z]⟩)
  · exact Or.inr (Or.inl ⟨by dsimp [XsItem.d3Z]; omega, by dsimp [XsItem.d3Z, XsItem.d4Z]⟩)
  · exact Or.inr (Or.inr ⟨by dsimp [XsItem.d3Z]; omega, by dsimp [XsItem.d3Z, XsItem.d4Z]; ring⟩)

lemma lItem_d3_ne_pq {Φ : ThreeSATInstance} {u : ℕ} (hu : u < numVerts Φ)
    {c t : ℕ} (ht : t < numTriples Φ) (b : Bool) {x : ℕ} (hx : x ∈ vertChunk Φ u) :
    lItem (numVerts Φ) (numTriples Φ) c t b ≠ x := by
  intro heq
  obtain ⟨_, d4, d3, d2, d1, d0, hx_eq, _, h4, h3, h2, h1, h0, hd⟩ := vertChunk_digits hu hx
  have hd3 := ((digitPack_eq_iff (lItem_bounds ht b) (digitBounds_of_le h4 h3 h2 h1 h0)).mp
    (heq.trans hx_eq)).2.2.1
  omega

lemma vertChunk_d3_inj {Φ : ThreeSATInstance} {u₁ u₂ : ℕ}
    (hu1 : u₁ < numVerts Φ) (hu2 : u₂ < numVerts Φ)
    {x : ℕ} (hx1 : x ∈ vertChunk Φ u₁) (hx2 : x ∈ vertChunk Φ u₂) : u₁ = u₂ := by
  obtain ⟨_, d4a, d3a, d2a, d1a, d0a, hxa, _, h4a, h3a, h2a, h1a, h0a, _⟩ :=
    vertChunk_digits hu1 hx1
  obtain ⟨_, d4b, d3b, d2b, d1b, d0b, hxb, _, h4b, h3b, h2b, h1b, h0b, _⟩ :=
    vertChunk_digits hu2 hx2
  have hd3 := ((digitPack_eq_iff (digitBounds_of_le h4a h3a h2a h1a h0a)
    (digitBounds_of_le h4b h3b h2b h1b h0b)).mp (hxa.symm.trans hxb)).2.2.1
  omega

/-! ### Section 2: Mixed-Radix Bucket Decoding -/

lemma bucket_digit_sums {Φ : ThreeSATInstance} (it₁ it₂ it₃ : XsItem Φ)
    (hsum : it₁.val + it₂.val + it₃.val = targetT (numVerts Φ) (numTriples Φ)) :
    it₁.d5 + it₂.d5 + it₃.d5 = 19 ∧
      it₁.d3Z + it₂.d3Z + it₃.d3Z = 0 ∧ it₁.d4Z + it₂.d4Z + it₃.d4Z = 0 ∧
      it₁.linZ Φ + it₂.linZ Φ + it₃.linZ Φ = 0 ∧ it₁.sqZ Φ + it₂.sqZ Φ + it₃.sqZ Φ = 0 ∧
      it₁.d0 + it₂.d0 + it₃.d0 = 6 := by
  obtain ⟨a4, a3, a2, a1, ha_eq, _, _, ha4, ha3, ha2, ha1, ha0, ha3z, ha4z, ha1z, ha2z⟩ :=
    xsItem_digits it₁
  obtain ⟨b4, b3, b2, b1, hb_eq, _, _, hb4, hb3, hb2, hb1, hb0, hb3z, hb4z, hb1z, hb2z⟩ :=
    xsItem_digits it₂
  obtain ⟨c4, c3, c2, c1, hc_eq, _, _, hc4, hc3, hc2, hc1, hc0, hc3z, hc4z, hc1z, hc2z⟩ :=
    xsItem_digits it₃
  rw [ha_eq, hb_eq, hc_eq, digitPack_add3] at hsum
  have hbd_sum : digitBounds (numVerts Φ) (numTriples Φ) (a4 + b4 + c4) (a3 + b3 + c3)
      (a2 + b2 + c2) (a1 + b1 + c1) (it₁.d0 + it₂.d0 + it₃.d0) :=
    ⟨by omega, by omega, by omega, by omega, by omega⟩
  have hbd_T : digitBounds (numVerts Φ) (numTriples Φ) (6 * numVerts Φ ^ 2) (6 * numVerts Φ)
      (9 * numTriples Φ ^ 2) (9 * numTriples Φ) 6 :=
    ⟨by omega, by omega, by omega, by omega, by omega⟩
  obtain ⟨h5, h4, h3, h2, h1, h0⟩ := (digitPack_eq_iff hbd_sum hbd_T).mp hsum
  refine ⟨h5, by linarith, by linarith, by linarith, by linarith, h0⟩

private lemma set_rot3 (a b c : ℕ) : ({a, b, c} : Finset ℕ) = {b, c, a} := by
  ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

private lemma set_perm_132 (a b c : ℕ) : ({a, c, b} : Finset ℕ) = {a, b, c} := by
  ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

private lemma set_perm_213 (a b c : ℕ) : ({b, a, c} : Finset ℕ) = {a, b, c} := by
  ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

private lemma set_perm_312 (a b c : ℕ) : ({c, a, b} : Finset ℕ) = {a, b, c} := by
  ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

private lemma set_perm_231 (a b c : ℕ) : ({b, c, a} : Finset ℕ) = {a, b, c} := by
  ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

private lemma set_perm_321 (a b c : ℕ) : ({c, b, a} : Finset ℕ) = {a, b, c} := by
  ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

private lemma l_bucket_triple_eq (c₁ c₂ c₃ t₁ t₂ t₃ : ℕ) (b₁ b₂ b₃ : Bool)
    (hc1 : c₁ = 0) (hc2 : c₂ = 1) (hc3 : c₃ = 2)
    (hlin : tValZ c₁ t₁ + tValZ c₂ t₂ + tValZ c₃ t₃ = 0)
    (hsq : tSqZ c₁ t₁ + tSqZ c₂ t₂ + tSqZ c₃ t₃ = 0)
    (hd0 : (if b₁ then 2 else if c₁ = 0 then 4 else 1) +
      (if b₂ then 2 else if c₂ = 0 then 4 else 1) +
      (if b₃ then 2 else if c₃ = 0 then 4 else 1) = 6) :
    t₁ = t₂ ∧ t₂ = t₃ ∧ b₁ = b₂ ∧ b₂ = b₃ := by
  subst hc1 hc2 hc3
  rw [tValZ_def, tValZ_def, tValZ_def] at hlin
  rw [tSqZ_def, tSqZ_def, tSqZ_def] at hsq
  simp only [show (0 : ℕ) < 2 by omega, show (1 : ℕ) < 2 by omega,
    show ¬(2 : ℕ) < 2 by omega, ↓reduceIte] at hlin hsq
  have hcs := cs_three_L_eq (a := (t₁ : ℤ) + 1) (b := (t₂ : ℤ) + 1) (c := (t₃ : ℤ) + 1)
    (by linarith) (by linarith)
  have ht12 : t₁ = t₂ := by omega
  have ht23 : t₂ = t₃ := by omega
  cases b₁ <;> cases b₂ <;> cases b₃ <;> simp at hd0 <;> exact ⟨ht12, ht23, rfl, rfl⟩

private lemma decode_L_bucket {Φ : ThreeSATInstance} (it₁ it₂ it₃ : XsItem Φ)
    (hz1 : it₁.d3Z = 0) (hz2 : it₂.d3Z = 0) (hz3 : it₃.d3Z = 0)
    (hs5 : it₁.d5 + it₂.d5 + it₃.d5 = 19)
    (hs1 : it₁.linZ Φ + it₂.linZ Φ + it₃.linZ Φ = 0)
    (hs2 : it₁.sqZ Φ + it₂.sqZ Φ + it₃.sqZ Φ = 0)
    (hs0 : it₁.d0 + it₂.d0 + it₃.d0 = 6) :
    ∃ t < numTriples Φ, ∃ b : Bool,
      ({it₁.val, it₂.val, it₃.val} : Finset ℕ) =
        {lItem (numVerts Φ) (numTriples Φ) 0 t b, lItem (numVerts Φ) (numTriples Φ) 1 t b,
         lItem (numVerts Φ) (numTriples Φ) 2 t b} := by
  have isL {it : XsItem Φ} (hz : it.d3Z = 0) :
      ∃ c t b hc ht, it = .l c t b hc ht := by
    rcases it with ⟨c, t, b, hc, ht⟩ | ⟨u, dt, hu, hdt, _⟩ |
        ⟨u, e0, e1, dt, hu, _, _, _, he0, he1, _, hdt, _⟩ | ⟨u, e, dt, hu, _, he, hdt, _⟩
    · exact ⟨c, t, b, hc, ht, rfl⟩
    all_goals (dsimp [XsItem.d3Z] at hz; omega)
  obtain ⟨c₁, t₁, b₁, hc1, ht1, rfl⟩ := isL hz1
  obtain ⟨c₂, t₂, b₂, hc2, ht2, rfl⟩ := isL hz2
  obtain ⟨c₃, t₃, b₃, hc3, ht3, rfl⟩ := isL hz3
  dsimp only [XsItem.d5, XsItem.linZ, XsItem.sqZ, XsItem.d0] at *
  rw [clsVal_def, clsVal_def, clsVal_def] at hs5
  rcases (by omega : c₁ = 0 ∨ c₁ = 1 ∨ c₁ = 2) with rfl | rfl | rfl <;>
    rcases (by omega : c₂ = 0 ∨ c₂ = 1 ∨ c₂ = 2) with rfl | rfl | rfl <;>
    rcases (by omega : c₃ = 0 ∨ c₃ = 1 ∨ c₃ = 2) with rfl | rfl | rfl <;>
    norm_num at hs5
  · obtain ⟨rfl, rfl, rfl, rfl⟩ :=
      l_bucket_triple_eq 0 1 2 t₁ t₂ t₃ b₁ b₂ b₃ rfl rfl rfl hs1 hs2 hs0
    exact ⟨t₁, ht1, b₁, rfl⟩
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := l_bucket_triple_eq 0 1 2 t₁ t₃ t₂ b₁ b₃ b₂
      rfl rfl rfl (by linarith) (by linarith) (by linarith)
    refine ⟨t₁, ht1, b₁, ?_⟩; dsimp only [XsItem.val]
    generalize lItem (numVerts Φ) (numTriples Φ) = L; exact set_perm_132 _ _ _
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := l_bucket_triple_eq 0 1 2 t₂ t₁ t₃ b₂ b₁ b₃
      rfl rfl rfl (by linarith) (by linarith) (by linarith)
    refine ⟨t₂, ht2, b₂, ?_⟩; dsimp only [XsItem.val]
    generalize lItem (numVerts Φ) (numTriples Φ) = L; exact set_perm_213 _ _ _
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := l_bucket_triple_eq 0 1 2 t₃ t₁ t₂ b₃ b₁ b₂
      rfl rfl rfl (by linarith) (by linarith) (by linarith)
    refine ⟨t₃, ht3, b₃, ?_⟩; dsimp only [XsItem.val]
    generalize lItem (numVerts Φ) (numTriples Φ) = L; exact set_perm_231 _ _ _
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := l_bucket_triple_eq 0 1 2 t₂ t₃ t₁ b₂ b₃ b₁
      rfl rfl rfl (by linarith) (by linarith) (by linarith)
    refine ⟨t₂, ht2, b₂, ?_⟩; dsimp only [XsItem.val]
    generalize lItem (numVerts Φ) (numTriples Φ) = L; exact set_perm_312 _ _ _
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := l_bucket_triple_eq 0 1 2 t₃ t₂ t₁ b₃ b₂ b₁
      rfl rfl rfl (by linarith) (by linarith) (by linarith)
    refine ⟨t₃, ht3, b₃, ?_⟩; dsimp only [XsItem.val]
    generalize lItem (numVerts Φ) (numTriples Φ) = L; exact set_perm_321 _ _ _

private lemma decode_pql_bucket {Φ : ThreeSATInstance} (itL itP itQ : XsItem Φ)
    (hzL : itL.d3Z = 0) (hpP : 0 < itP.d3Z) (hnQ : itQ.d3Z < 0)
    (hs5 : itL.d5 + itP.d5 + itQ.d5 = 19)
    (hs3 : itL.d3Z + itP.d3Z + itQ.d3Z = 0)
    (hs1 : itL.linZ Φ + itP.linZ Φ + itQ.linZ Φ = 0)
    (hs2 : itL.sqZ Φ + itP.sqZ Φ + itQ.sqZ Φ = 0) :
    ∃ (u : ℕ) (_hu : u < numVerts Φ) (t : ℕ) (b : Bool) (xp xq : ℕ),
      t ∈ vertInc Φ u ∧ xp ∈ vertChunk Φ u ∧ xq ∈ vertChunk Φ u ∧
      ((∃ dt ≤ 5, xq = qItem (numVerts Φ) (numTriples Φ)
          (vcls Φ.numVars Φ.clauses.length u) u t dt) ∨
        ((vertEdgeInfo Φ u).1 = true ∧ t = (vertEdgeInfo Φ u).2.2.1 ∧
          ∃ dtq ≤ 5, xq = qItem (numVerts Φ) (numTriples Φ)
            (vcls Φ.numVars Φ.clauses.length u) u (vertEdgeInfo Φ u).2.1 dtq ∧
          ∃ dtp ≤ 5, xp = pItemDiff (numVerts Φ) (numTriples Φ)
            (vcls Φ.numVars Φ.clauses.length u) u
            (vertEdgeInfo Φ u).2.1 (vertEdgeInfo Φ u).2.2.1 dtp)) ∧
      ({itL.val, itP.val, itQ.val} : Finset ℕ) =
        {xp, xq, lItem (numVerts Φ) (numTriples Φ) (vcls Φ.numVars Φ.clauses.length u) t b} := by
  have isL : ∃ c t b hc ht, itL = .l c t b hc ht := by
    rcases itL with ⟨c, t, b, hc, ht⟩ | ⟨u, dt, hu, hdt, _⟩ |
        ⟨u, e0, e1, dt, hu, _, _, _, he0, he1, _, hdt, _⟩ | ⟨u, e, dt, hu, _, he, hdt, _⟩
    · exact ⟨c, t, b, hc, ht, rfl⟩
    all_goals (dsimp [XsItem.d3Z] at hzL; omega)
  have isQ : ∃ uq e dt huq he_inc he hdt hmem, itQ = .q uq e dt huq he_inc he hdt hmem := by
    rcases itQ with ⟨c, t, b, hc, ht⟩ | ⟨u, dt, hu, hdt, _⟩ |
        ⟨u, e0, e1, dt, hu, _, _, _, he0, he1, _, hdt, _⟩ | ⟨u, e, dt, hu, he_inc, he, hdt, hmem⟩
    · dsimp [XsItem.d3Z] at hnQ; omega
    · dsimp [XsItem.d3Z] at hnQ; omega
    · dsimp [XsItem.d3Z] at hnQ; omega
    · exact ⟨u, e, dt, hu, he_inc, he, hdt, hmem, rfl⟩
  obtain ⟨c, t, b, hc, ht, rfl⟩ := isL
  obtain ⟨uq, e, dtq, huq, he_inc, he, hdtq, hmemq, rfl⟩ := isQ
  have hu_eq : ∀ (up : ℕ), (up : ℤ) + 1 = itP.d3Z → up = uq := by
    intro up hup
    rcases itP with ⟨_, _, _, _, _⟩ | ⟨u', _, _, _, _⟩ |
        ⟨u', _, _, _, _, _, _, _, _, _, _, _, _⟩ | ⟨_, _, _, _, _, _, _, _⟩
    all_goals (dsimp [XsItem.d3Z] at hs3 hup; omega)
  have hc_eq : ∀ (up : ℕ), up = uq → c = vcls Φ.numVars Φ.clauses.length uq := by
    intro up hup; subst up
    have hc3 := vcls_lt_three Φ.numVars Φ.clauses.length uq
    have hd5p : itP.d5 = clsVal (if vcls Φ.numVars Φ.clauses.length uq = 0 then 1 else 0) := by
      rcases itP with ⟨_, _, _, _, _⟩ | ⟨u', _, _, _, _⟩ |
          ⟨u', _, _, _, _, _, _, _, _, _, _, _, _⟩ | ⟨_, _, _, _, _, _, _, _⟩
      · dsimp [XsItem.d3Z] at hpP; omega
      · obtain rfl := hu_eq u' rfl; rfl
      · obtain rfl := hu_eq u' rfl; rfl
      · dsimp [XsItem.d3Z] at hpP; omega
    rw [hd5p] at hs5; dsimp only [XsItem.d5] at hs5
    rw [clsVal_def, clsVal_def, clsVal_def] at hs5
    rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2) with rfl | rfl | rfl <;>
      rcases (by omega : vcls Φ.numVars Φ.clauses.length uq = 0 ∨
        vcls Φ.numVars Φ.clauses.length uq = 1 ∨
        vcls Φ.numVars Φ.clauses.length uq = 2) with hv | hv | hv <;>
      simp [hv] at hs5 ⊢
  rcases itP with ⟨_, _, _, _, _⟩ | ⟨up, dtp, hup, hdtp, hmemp⟩ |
      ⟨up, e0, e1, dtp, hup, hd3, he0_eq, he1_eq, he0, he1, hne, hdtp, hmemp⟩ |
      ⟨_, _, _, _, _, _, _, _⟩
  · dsimp [XsItem.d3Z] at hpP; omega
  · obtain rfl := hu_eq up rfl
    obtain rfl := hc_eq up rfl
    dsimp only [XsItem.linZ, XsItem.sqZ] at hs1 hs2
    have ht_eq : t = e := by
      rw [tValZ_def, tValZ_def] at hs1
      split_ifs at hs1 <;> omega
    subst ht_eq
    refine ⟨up, hup, t, b,
      pItem0 (numVerts Φ) (numTriples Φ) (vcls Φ.numVars Φ.clauses.length up) up dtp,
      qItem (numVerts Φ) (numTriples Φ) (vcls Φ.numVars Φ.clauses.length up) up t dtq,
      he_inc, hmemp, hmemq, Or.inl ⟨dtq, hdtq, rfl⟩, ?_⟩
    dsimp only [XsItem.val]; exact set_rot3 _ _ _
  · obtain rfl := hu_eq up rfl
    obtain rfl := hc_eq up rfl
    dsimp only [XsItem.linZ, XsItem.sqZ] at hs1 hs2
    have hcs : ((t : ℤ) + 1 = (e1 : ℤ) + 1 ∧ (e0 : ℤ) + 1 = (e : ℤ) + 1) ∨
        ((t : ℤ) + 1 = (e : ℤ) + 1 ∧ (e0 : ℤ) + 1 = (e1 : ℤ) + 1) := by
      rw [tValZ_def, tValZ_def, tValZ_def, tValZ_def] at hs1
      rw [tSqZ_def, tSqZ_def, tSqZ_def, tSqZ_def] at hs2
      split_ifs at hs1 hs2
      · exact cs_pair_cancel (by linarith) (by linarith)
      · exact cs_pair_cancel (by linarith) (by linarith)
    rcases hcs with ⟨ht1, he0e⟩ | ⟨_, he01⟩
    · have ht_eq : t = e1 := by omega
      have he_eq : e0 = e := by omega
      subst ht_eq he_eq
      have he1_inc : t ∈ vertInc Φ up := by rw [vertInc_def]; simp [hd3, he1_eq]
      refine ⟨up, hup, t, b,
        pItemDiff (numVerts Φ) (numTriples Φ) (vcls Φ.numVars Φ.clauses.length up) up e0 t dtp,
        qItem (numVerts Φ) (numTriples Φ) (vcls Φ.numVars Φ.clauses.length up) up e0 dtq,
        he1_inc, hmemp, hmemq,
        Or.inr ⟨hd3, he1_eq, dtq, hdtq, he0_eq ▸ rfl, dtp, hdtp, he0_eq ▸ he1_eq ▸ rfl⟩, ?_⟩
      dsimp only [XsItem.val]; exact set_rot3 _ _ _
    · exfalso; omega
  · dsimp [XsItem.d3Z] at hpP; omega

/-- Canonical classification of any three-element bucket of target sum `targetT` in
`threeSATToRestrictedThreePartition Φ`. -/
inductive BucketClass (Φ : ThreeSATInstance) : Type
  | lTriple (t : ℕ) (ht : t < numTriples Φ) (b : Bool)
  | pql (u : ℕ) (hu : u < numVerts Φ) (t : ℕ) (b : Bool) (xp xq : ℕ)
      (ht : t ∈ vertInc Φ u) (hxp : xp ∈ vertChunk Φ u) (hxq : xq ∈ vertChunk Φ u)
      (hpair : (∃ dt ≤ 5, xq = qItem (numVerts Φ) (numTriples Φ)
          (vcls Φ.numVars Φ.clauses.length u) u t dt) ∨
        ((vertEdgeInfo Φ u).1 = true ∧ t = (vertEdgeInfo Φ u).2.2.1 ∧
          ∃ dtq ≤ 5, xq = qItem (numVerts Φ) (numTriples Φ)
            (vcls Φ.numVars Φ.clauses.length u) u (vertEdgeInfo Φ u).2.1 dtq ∧
          ∃ dtp ≤ 5, xp = pItemDiff (numVerts Φ) (numTriples Φ)
            (vcls Φ.numVars Φ.clauses.length u) u
            (vertEdgeInfo Φ u).2.1 (vertEdgeInfo Φ u).2.2.1 dtp))

/-- The three-element `Finset ℕ` represented by a `BucketClass`. -/
def BucketClass.toFinset {Φ : ThreeSATInstance} : BucketClass Φ → Finset ℕ
  | .lTriple t _ b =>
      {lItem (numVerts Φ) (numTriples Φ) 0 t b, lItem (numVerts Φ) (numTriples Φ) 1 t b,
       lItem (numVerts Φ) (numTriples Φ) 2 t b}
  | .pql u _ t b xp xq _ _ _ _ =>
      {xp, xq, lItem (numVerts Φ) (numTriples Φ) (vcls Φ.numVars Φ.clauses.length u) t b}

@[simp] lemma BucketClass.toFinset_lTriple {Φ : ThreeSATInstance} (t : ℕ) (ht : t < numTriples Φ)
    (b : Bool) :
    (BucketClass.lTriple t ht b).toFinset =
      {lItem (numVerts Φ) (numTriples Φ) 0 t b, lItem (numVerts Φ) (numTriples Φ) 1 t b,
       lItem (numVerts Φ) (numTriples Φ) 2 t b} := rfl

@[simp] lemma BucketClass.toFinset_pql {Φ : ThreeSATInstance} (u : ℕ) (hu : u < numVerts Φ)
    (t : ℕ) (b : Bool) (xp xq : ℕ) (ht : t ∈ vertInc Φ u) (hxp : xp ∈ vertChunk Φ u)
    (hxq : xq ∈ vertChunk Φ u) (hpair) :
    (BucketClass.pql u hu t b xp xq ht hxp hxq hpair).toFinset =
      {xp, xq, lItem (numVerts Φ) (numTriples Φ) (vcls Φ.numVars Φ.clauses.length u) t b} := rfl

@[simp] lemma XsItem.d3Z_l {Φ : ThreeSATInstance} (c t : ℕ) (b : Bool) (hc ht) :
    (XsItem.l (Φ := Φ) c t b hc ht).d3Z = 0 := rfl

@[simp] lemma XsItem.d3Z_q {Φ : ThreeSATInstance} (u e dt : ℕ) (hu he_inc he hdt hmem) :
    (XsItem.q (Φ := Φ) u e dt hu he_inc he hdt hmem).d3Z = -((u : ℤ) + 1) := rfl

@[simp] lemma XsItem.linZ_l {Φ : ThreeSATInstance} (c t : ℕ) (b : Bool) (hc ht) :
    (XsItem.l (Φ := Φ) c t b hc ht).linZ Φ = tValZ c t := rfl

@[simp] lemma XsItem.linZ_pDiff {Φ : ThreeSATInstance} (u e0 e1 dt : ℕ)
    (hu hd3 he0_eq he1_eq he0 he1 hne hdt hmem) :
    (XsItem.pDiff (Φ := Φ) u e0 e1 dt hu hd3 he0_eq he1_eq he0 he1 hne hdt hmem).linZ Φ =
      tValZ (vcls Φ.numVars Φ.clauses.length u) e0 -
        tValZ (vcls Φ.numVars Φ.clauses.length u) e1 := rfl

@[simp] lemma XsItem.linZ_q {Φ : ThreeSATInstance} (u e dt : ℕ) (hu he_inc he hdt hmem) :
    (XsItem.q (Φ := Φ) u e dt hu he_inc he hdt hmem).linZ Φ =
      -(tValZ (vcls Φ.numVars Φ.clauses.length u) e) := rfl

@[simp] lemma XsItem.sqZ_l {Φ : ThreeSATInstance} (c t : ℕ) (b : Bool) (hc ht) :
    (XsItem.l (Φ := Φ) c t b hc ht).sqZ Φ = tSqZ c t := rfl

@[simp] lemma XsItem.sqZ_pDiff {Φ : ThreeSATInstance} (u e0 e1 dt : ℕ)
    (hu hd3 he0_eq he1_eq he0 he1 hne hdt hmem) :
    (XsItem.pDiff (Φ := Φ) u e0 e1 dt hu hd3 he0_eq he1_eq he0 he1 hne hdt hmem).sqZ Φ =
      tSqZ (vcls Φ.numVars Φ.clauses.length u) e0 -
        tSqZ (vcls Φ.numVars Φ.clauses.length u) e1 := rfl

@[simp] lemma XsItem.sqZ_q {Φ : ThreeSATInstance} (u e dt : ℕ) (hu he_inc he hdt hmem) :
    (XsItem.q (Φ := Φ) u e dt hu he_inc he hdt hmem).sqZ Φ =
      -(tSqZ (vcls Φ.numVars Φ.clauses.length u) e) := rfl

/-- Every three-element subset `B` of `threeSATToRestrictedThreePartition Φ` summing to
`targetT` decodes into a `BucketClass Φ`. -/
lemma decode_bucket {Φ : ThreeSATInstance} (hpos : 0 < Φ.clauses.length)
    {B : Finset ℕ} (hsub : B ⊆ (threeSATToRestrictedThreePartition Φ).toFinset)
    (hcard : B.card = 3) (hsum : B.sum id = targetT (numVerts Φ) (numTriples Φ)) :
    ∃ bc : BucketClass Φ, B = bc.toFinset := by
  obtain ⟨a₁, a₂, a₃, h12, h13, h23, rfl⟩ := Finset.card_eq_three.mp hcard
  have ha1 : a₁ ∈ threeSATToRestrictedThreePartition Φ :=
    List.mem_toFinset.mp (hsub (by simp))
  have ha2 : a₂ ∈ threeSATToRestrictedThreePartition Φ :=
    List.mem_toFinset.mp (hsub (by simp))
  have ha3 : a₃ ∈ threeSATToRestrictedThreePartition Φ :=
    List.mem_toFinset.mp (hsub (by simp))
  obtain ⟨it₁, rfl⟩ := mem_xs_classify hpos ha1
  obtain ⟨it₂, rfl⟩ := mem_xs_classify hpos ha2
  obtain ⟨it₃, rfl⟩ := mem_xs_classify hpos ha3
  rw [Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simp [h23]),
    Finset.sum_singleton] at hsum
  dsimp only [id_eq] at hsum
  rw [← add_assoc] at hsum
  obtain ⟨hs5, hs3, hs4, hs1, hs2, hs0⟩ := bucket_digit_sums it₁ it₂ it₃ hsum
  rcases pythagoras_three_cancel hs3 hs4 (xsItem_d3Z_pyth it₁) (xsItem_d3Z_pyth it₂)
      (xsItem_d3Z_pyth it₃) with
    ⟨hz1, hz2, hz3⟩ | ⟨hz1, _, hy2⟩ | ⟨hz2, _, hx1⟩ | ⟨hz3, _, hx1⟩
  · obtain ⟨t, ht, b, heq⟩ := decode_L_bucket it₁ it₂ it₃ hz1 hz2 hz3 hs5 hs1 hs2 hs0
    exact ⟨.lTriple t ht b, heq⟩
  · rcases lt_trichotomy it₂.d3Z 0 with hn2 | hz2 | hp2
    · obtain ⟨u, hu, t, b, xp, xq, ht, hxp, hxq, hpair, heq⟩ :=
        decode_pql_bucket it₁ it₃ it₂ hz1 (by omega) hn2 (by omega) (by linarith)
          (by linarith) (by linarith)
      exact ⟨.pql u hu t b xp xq ht hxp hxq hpair, (set_perm_132 _ _ _).trans heq⟩
    · omega
    · obtain ⟨u, hu, t, b, xp, xq, ht, hxp, hxq, hpair, heq⟩ :=
        decode_pql_bucket it₁ it₂ it₃ hz1 hp2 (by omega) hs5 hs3 hs1 hs2
      exact ⟨.pql u hu t b xp xq ht hxp hxq hpair, heq⟩
  · rcases lt_trichotomy it₁.d3Z 0 with hn1 | hz1 | hp1
    · obtain ⟨u, hu, t, b, xp, xq, ht, hxp, hxq, hpair, heq⟩ :=
        decode_pql_bucket it₂ it₃ it₁ hz2 (by omega) hn1 (by omega) (by linarith)
          (by linarith) (by linarith)
      exact ⟨.pql u hu t b xp xq ht hxp hxq hpair, (set_perm_231 _ _ _).symm.trans heq⟩
    · omega
    · obtain ⟨u, hu, t, b, xp, xq, ht, hxp, hxq, hpair, heq⟩ :=
        decode_pql_bucket it₂ it₁ it₃ hz2 hp1 (by omega) (by omega) (by linarith)
          (by linarith) (by linarith)
      exact ⟨.pql u hu t b xp xq ht hxp hxq hpair, (set_perm_213 _ _ _).trans heq⟩
  · rcases lt_trichotomy it₁.d3Z 0 with hn1 | hz1 | hp1
    · obtain ⟨u, hu, t, b, xp, xq, ht, hxp, hxq, hpair, heq⟩ :=
        decode_pql_bucket it₃ it₂ it₁ hz3 (by omega) hn1 (by omega) (by linarith)
          (by linarith) (by linarith)
      exact ⟨.pql u hu t b xp xq ht hxp hxq hpair, (set_perm_321 _ _ _).trans heq⟩
    · omega
    · obtain ⟨u, hu, t, b, xp, xq, ht, hxp, hxq, hpair, heq⟩ :=
        decode_pql_bucket it₃ it₁ it₂ hz3 hp1 (by omega) (by omega) (by linarith)
          (by linarith) (by linarith)
      exact ⟨.pql u hu t b xp xq ht hxp hxq hpair, (set_perm_231 _ _ _).trans heq⟩

end Computability
