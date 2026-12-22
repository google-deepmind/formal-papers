/-
Copyright (c) 2026 The FormalPapers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Rat.Defs
public import Mathlib.Logic.Embedding.Basic
public import PaperLib.Computability.Complexity.DominatingSet
public import PaperLib.Computability.Complexity.KarpReduction.Basic
public import PaperLib.Computability.Complexity.PolynomialTime.CslibBridge
public import PaperLib.Computability.Complexity.PolynomialTime.ExtendedGCD

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PaperLib.Computability.Complexity.CookLevin.Reduction
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.BinaryDivision
import PaperLib.Computability.Complexity.PolynomialTime.BinaryNatList
import PaperLib.Computability.Complexity.PolynomialTime.Combinators
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import PaperLib.Computability.Complexity.PolynomialTime.SignedBinaryArithmetic

/-!
# NP-Completeness of Uncapacitated Facility Location

This module establishes NP-completeness (under standard Lean axioms) on multi-stack Turing machines
(`Computability.InNP`, `Computability.IsNPHard`, `Computability.IsNPComplete`) for
**Uncapacitated Facility Location (`UncapacitatedFacilityLocation`)**: deciding whether a rational
facility-opening and client-service instance admits a nonempty open facility set and client
assignment within budget `B`. NP-hardness is proved via a polynomial-time Karp reduction from
`Computability.dominatingSetLanguage`.

## Main definitions

- `PaperLib.Computability.Complexity.UFLInstance`,
  `PaperLib.Computability.Complexity.uflServiceEntry`,
  `PaperLib.Computability.Complexity.encUFL`,
  `PaperLib.Computability.Complexity.UncapacitatedFacilityLocation`: uncapacitated facility location
  decision problem and canonical binary encoding.

## Main results

- `PaperLib.Computability.Complexity.UncapacitatedFacilityLocation.mem_NP`,
  `PaperLib.Computability.Complexity.UncapacitatedFacilityLocation.fromDominatingSet_mem_iff`,
  `PaperLib.Computability.Complexity.polyTimeReducible_DominatingSet_UncapacitatedFacilityLocation`,
  `PaperLib.Computability.Complexity.UncapacitatedFacilityLocation_npHard`,
  `PaperLib.Computability.Complexity.UncapacitatedFacilityLocation_npComplete`.

## References

- G. Cornuéjols, G. L. Nemhauser, and L. A. Wolsey, *The uncapacitated facility location problem*,
  in *Discrete Location Theory*, Wiley, New York, 1990, pp. 119–171.
- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
  NP-Completeness*, W. H. Freeman, San Francisco, 1979, ISBN 978-0-7167-1045-5.

## Tags

computational complexity, NP-completeness, uncapacitated facility location, dominating set
-/

public section

namespace PaperLib.Computability.Complexity

open Finset _root_.Computability PaperLib.Computability PaperLib.Computability.PolyCombinators

/-! ### 1. Service-Cost Accessor, Instance, Encoding, and Language -/

/-- Entry `(i, j)` of a client-to-facility rational service-cost matrix, defaulting to `0`. -/
@[expose]
def uflServiceEntry (serviceCosts : List (List ℚ)) (i j : ℕ) : ℚ :=
  (serviceCosts.getD i []).getD j 0

/-- An instance `(numFacilities, numClients, openingCosts, serviceCosts, budget)` of
**Uncapacitated Facility Location (UFL)**. -/
@[ext]
structure UFLInstance where
  /-- Number of candidate facilities `|F|`, encoded in unary. -/
  numFacilities : ℕ
  /-- Number of demand clients `|D|`, encoded in unary. -/
  numClients : ℕ
  /-- Facility opening costs `f_j` (`j < numFacilities`). -/
  openingCosts : List ℚ
  /-- Client-to-facility service cost matrix `c_{i, j}` (`numClients × numFacilities`). -/
  serviceCosts : List (List ℚ)
  /-- Upper bound `B` on total opening plus service cost. -/
  budget : ℚ
  deriving DecidableEq, Repr

private def uflEncodeRatList (xs : List ℚ) : List ℕ :=
  xs.flatMap fun q ↦ [intToNatCode q.num, q.den]
private def uflEncodeRectRat (m n : ℕ) (mat : List (List ℚ)) : List ℕ :=
  (List.range (m * n)).flatMap fun idx ↦
    let q := uflServiceEntry mat (idx / n) (idx % n); [intToNatCode q.num, q.den]
private def uflEncodeRatMat (mat : List (List ℚ)) : List ℕ :=
  mat.flatMap fun row ↦ row.length :: uflEncodeRatList row
private lemma ufl_intToNatCode_injective : Function.Injective intToNatCode := fun _ _ h ↦ by
  simpa using congrArg natCodeToInt h
private lemma ufl_encodeRatList_injective : Function.Injective uflEncodeRatList := by
  intro xs ys h; induction xs generalizing ys with
  | nil => cases ys with | nil => rfl | cons _ _ => simp [uflEncodeRatList] at h
  | cons q qs ih =>
    cases ys with
    | nil => simp [uflEncodeRatList] at h
    | cons r rs =>
      simp only [uflEncodeRatList, List.flatMap_cons, List.cons_append, List.nil_append,
        List.cons.injEq] at h
      exact congrArg₂ List.cons (Rat.ext (ufl_intToNatCode_injective h.1) h.2.1) (ih h.2.2)
private lemma length_uflEncodeRatList (row : List ℚ) :
    (uflEncodeRatList row).length = 2 * row.length := by
  induction row with
  | nil => simp [uflEncodeRatList]
  | cons _ _ ih =>
    simp only [uflEncodeRatList, List.flatMap_cons, List.length_append,
      List.length_cons, List.length_nil] at ih ⊢; omega
private lemma ufl_encodeRatMat_injective : Function.Injective uflEncodeRatMat := by
  intro m₁ m₂ h; induction m₁ generalizing m₂ with
  | nil => cases m₂ with | nil => rfl | cons _ _ => simp [uflEncodeRatMat] at h
  | cons r₁ rs₁ ih =>
    cases m₂ with
    | nil => simp [uflEncodeRatMat] at h
    | cons r₂ rs₂ =>
      simp only [uflEncodeRatMat, List.flatMap_cons, List.cons_append, List.cons.injEq] at h
      have h1 : (uflEncodeRatList r₁).length = 2 * r₁.length := length_uflEncodeRatList r₁
      have h2 : (uflEncodeRatList r₂).length = 2 * r₁.length := by
        rw [length_uflEncodeRatList, h.1]
      have htake := congrArg (List.take (2 * r₁.length)) h.2
      have hdrop := congrArg (List.drop (2 * r₁.length)) h.2
      rw [List.take_left' h1, List.take_left' h2] at htake
      rw [List.drop_left' h1, List.drop_left' h2] at hdrop
      exact congrArg₂ List.cons (ufl_encodeRatList_injective htake) (ih hdrop)
private abbrev uflBinNatListEmb : List ℕ ↪ List Bool :=
  ⟨encodeBinaryNatList, encodeBinaryNatList_injective⟩
private abbrev UFLRaw : Type := ℕ × ℕ × List ℕ × List ℕ × List ℕ × List ℕ
private abbrev encUFLRaw : UFLRaw ↪ List Bool :=
  encPair encUnary (encPair encUnary (encPair uflBinNatListEmb
    (encPair uflBinNatListEmb (encPair uflBinNatListEmb uflBinNatListEmb))))
private abbrev encUFLProd : UFLRaw → List (Unit ⊕ Unit ⊕ Bool ⊕ Bool ⊕ Bool ⊕ Bool) :=
  encodeProdList unaryUnit (encodeProdList unaryUnit (encodeProdList encodeBinaryNatList
    (encodeProdList encodeBinaryNatList
      (encodeProdList encodeBinaryNatList encodeBinaryNatList))))
private def toUFLRaw (x : UFLInstance) : UFLRaw :=
  (x.numFacilities, x.numClients, uflEncodeRectRat x.numClients x.numFacilities x.serviceCosts,
    uflEncodeRatMat x.serviceCosts, uflEncodeRatList x.openingCosts,
    [intToNatCode x.budget.num, x.budget.den])

/-- Canonical injective binary encoding of `UFLInstance`. -/
def encUFL : UFLInstance ↪ List Bool where
  toFun x := encUFLRaw (toUFLRaw x)
  inj' x y h := by
    have hr := encUFLRaw.injective h
    simp only [toUFLRaw, Prod.mk.injEq, List.cons.injEq, and_true] at hr
    exact UFLInstance.ext hr.1 hr.2.1
      (ufl_encodeRatList_injective hr.2.2.2.2.1)
      (ufl_encodeRatMat_injective hr.2.2.2.1)
      (Rat.ext (ufl_intToNatCode_injective hr.2.2.2.2.2.1) hr.2.2.2.2.2.2)

/-- **Uncapacitated Facility Location (UFL)**: nonnegative rational facility-location instances
admitting a nonempty subset of open facilities `F' ⊆ Fin numFacilities` and a client assignment
`π : Fin numClients → F'` with `∑_{j ∈ F'} f_j + ∑_{i} c_{i, π(i)} ≤ budget`. -/
@[expose]
def UncapacitatedFacilityLocation : Set UFLInstance :=
  {x | (∀ j : Fin x.numFacilities, 0 ≤ x.openingCosts.getD j.val 0) ∧
    (∀ (i : Fin x.numClients) (j : Fin x.numFacilities),
      0 ≤ uflServiceEntry x.serviceCosts i.val j.val) ∧
    ∃ (F' : Finset (Fin x.numFacilities)), F'.Nonempty ∧
      ∃ assign : Fin x.numClients → F',
        (∑ j ∈ F', x.openingCosts.getD j.val 0) +
          (∑ i : Fin x.numClients, uflServiceEntry x.serviceCosts i.val (assign i).val.val) ≤
            x.budget}

namespace UncapacitatedFacilityLocation

/-! ### 2. Polynomial-Time Verification and `NP` Membership -/

private lemma hasCslib_uflRaw : HasCslibEncoding encUFLProd encUFLRaw := by
  let _ : HasCslibEncoding encodeBinaryNatList uflBinNatListEmb :=
    HasCslibEncoding.of_eq fun _ ↦ rfl
  infer_instance

private lemma computableInPolyTime_toUFLRaw :
    ComputableInPolyTime encUFL encUFLProd toUFLRaw :=
  computableInPolyTime_reencode_along hasCslib_uflRaw.of_cslib toUFLRaw
    (fun _ ↦ rfl) (fun _ ↦ rfl)

private lemma ufl_rat_scale_nonneg {q : ℚ} {D : ℕ} (hq : 0 ≤ q) (hD : q.den ∣ D) :
    (((natCodeToInt (intToNatCode q.num)).toNat * (D / q.den) : ℕ) : ℚ) = (D : ℚ) * q := by
  have hnum_nn : 0 ≤ q.num := Rat.num_nonneg.mpr hq
  have htoNat : ((q.num.toNat : ℕ) : ℚ) = (q.num : ℚ) := by
    have hZ : ((q.num.toNat : ℕ) : ℤ) = q.num := Int.toNat_of_nonneg hnum_nn
    exact_mod_cast hZ
  have hmul : (q.den : ℚ) * ((D / q.den : ℕ) : ℚ) = (D : ℚ) := by
    exact_mod_cast Nat.mul_div_cancel' hD
  have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.pos.ne'
  rw [natCodeToInt_intToNatCode, Nat.cast_mul, htoNat]
  calc
    (q.num : ℚ) * ((D / q.den : ℕ) : ℚ)
      = ((q.den : ℚ) * ((D / q.den : ℕ) : ℚ)) * ((q.num : ℚ) / (q.den : ℚ)) := by
        field_simp [hden_ne]
    _ = (D : ℚ) * q := by rw [hmul, q.num_div_den]

private def rawVecNumCode (L : List ℕ) (i : ℕ) : ℕ :=
  if decide (2 * i + 1 < L.length) then L.getD (2 * i) 0 else 0

private def rawVecDen (L : List ℕ) (i : ℕ) : ℕ :=
  if decide (2 * i + 1 < L.length) then L.getD (2 * i + 1) 1 else 1

private lemma vecEntry_from_uflEncodeRatList (v : List ℚ) (i : ℕ) :
    rawVecNumCode (uflEncodeRatList v) i = intToNatCode (v.getD i 0).num ∧
    rawVecDen (uflEncodeRatList v) i = (v.getD i 0).den := by
  unfold rawVecNumCode rawVecDen
  rw [length_uflEncodeRatList]
  by_cases hi : i < v.length
  · have h2 : 2 * i + 1 < 2 * v.length := by omega
    simp only [h2, decide_true, ↓reduceIte]
    have h0 := getD_flatMap_const (f := fun q : ℚ ↦ [intToNatCode q.num, q.den]) (m := 2)
      (fun _ ↦ rfl) v 0 (k := i) (j := 0) hi (by omega)
    have h1 := getD_flatMap_const (f := fun q : ℚ ↦ [intToNatCode q.num, q.den]) (m := 2)
      (fun _ ↦ rfl) v 1 (k := i) (j := 1) hi (by omega)
    simp only [mul_comm i 2, add_zero] at h0 h1
    have hget : v.getD i 0 = v[i] := by simp [List.getD_eq_getElem?_getD, hi]
    rw [hget]
    exact ⟨by simpa [uflEncodeRatList] using h0, by simpa [uflEncodeRatList] using h1⟩
  · have h2 : ¬ 2 * i + 1 < 2 * v.length := by omega
    simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hget : v.getD i 0 = 0 := List.getD_eq_default _ _ (Nat.le_of_not_lt hi)
    rw [hget]; simp [intToNatCode_zero]

private lemma getD_uflEncodeRectRat {m n t : ℕ} (mat : List (List ℚ)) (ht : t < m * n) :
    (uflEncodeRectRat m n mat).getD (2 * t) 0 =
      intToNatCode (uflServiceEntry mat (t / n) (t % n)).num ∧
    (uflEncodeRectRat m n mat).getD (2 * t + 1) 1 =
      (uflServiceEntry mat (t / n) (t % n)).den := by
  have h0 := getD_flatMap_const
    (f := fun idx : ℕ ↦
      let q := uflServiceEntry mat (idx / n) (idx % n); [intToNatCode q.num, q.den])
    (m := 2) (fun _ ↦ rfl) (List.range (m * n)) 0 (k := t) (j := 0) (by simp [ht]) (by omega)
  have h1 := getD_flatMap_const
    (f := fun idx : ℕ ↦
      let q := uflServiceEntry mat (idx / n) (idx % n); [intToNatCode q.num, q.den])
    (m := 2) (fun _ ↦ rfl) (List.range (m * n)) 1 (k := t) (j := 1) (by simp [ht]) (by omega)
  simp only [List.getElem_range, mul_comm t 2, add_zero] at h0 h1
  exact ⟨by simpa [uflEncodeRectRat] using h0, by simpa [uflEncodeRectRat] using h1⟩

private lemma prod_max_one_le_two_pow_len (ds : List ℕ) :
    (ds.map fun d ↦ max 1 d).prod ≤ 2 ^ (encodeBinaryNatList ds).length := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    have hd : max 1 d ≤ 2 ^ (encodeBinaryNat d).length := by
      rcases eq_or_ne d 0 with rfl | hne
      · simp
      · rw [Nat.max_eq_right (Nat.pos_of_ne_zero hne)]
        exact (lt_two_pow_length_encodeBinaryNat d).le
    have hlen : (encodeBinaryNatList (d :: ds)).length =
        2 * (encodeBinaryNat d).length + 2 + (encodeBinaryNatList ds).length := by
      have hfm : ∀ bs : List Bool, (bs.flatMap fun b ↦ [true, b]).length = 2 * bs.length := by
        intro bs; induction bs with | nil => rfl | cons _ _ ihb => simp; omega
      rw [encodeBinaryNatList_cons, List.length_append, List.length_append, hfm]; simp
    rw [List.map_cons, List.prod_cons, hlen, pow_add]
    exact Nat.mul_le_mul (hd.trans (Nat.pow_le_pow_right (by omega) (by omega))) ih

private lemma list_prod_le_of_inj {ι : Type*} (s : Finset ι) (L : List ℕ) (f : ι → ℕ)
    (hinj : ∀ a ∈ s, ∀ b ∈ s, f a = f b → a = b) (hlt : ∀ a ∈ s, f a < L.length) :
    (∏ a ∈ s, max 1 (L.getD (f a) 0)) ≤ (L.map fun d ↦ max 1 d).prod := by
  have h1 : (∏ a ∈ s, max 1 (L.getD (f a) 0)) = ∏ k ∈ s.image f, max 1 (L.getD k 0) :=
    (Finset.prod_image (f := fun k ↦ max 1 (L.getD k 0)) (g := f)
      (fun a ha b hb h ↦ hinj a ha b hb h)).symm
  have hsub : s.image f ⊆ Finset.range L.length := fun k hk ↦ by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hk; exact Finset.mem_range.mpr (hlt a ha)
  have h2 : (∏ k ∈ s.image f, max 1 (L.getD k 0)) ≤
      ∏ k ∈ Finset.range L.length, max 1 (L.getD k 0) :=
    Finset.prod_le_prod_of_subset_of_one_le hsub fun _ _ _ ↦ le_max_left _ _
  have h3 : ∀ l : List ℕ, (∏ k ∈ Finset.range l.length, max 1 (l.getD k 0)) =
      (l.map fun d ↦ max 1 d).prod := by
    intro l; induction l with
    | nil => simp
    | cons d ds ih =>
      rw [List.length_cons, Finset.prod_range_succ', List.map_cons, List.prod_cons, mul_comm]
      simpa using congrArg (max 1 d * ·) ih
  rw [h1, ← h3 L]; exact h2

private lemma length_encBinNatList_le_of_singleton (v B : ℕ) (hv : v < 2 ^ B) :
    (encodeBinaryNatList [v]).length ≤ 2 * B + 2 := by
  have hfm : ∀ bs : List Bool, (bs.flatMap fun b ↦ [true, b]).length = 2 * bs.length := by
    intro bs; induction bs with | nil => rfl | cons _ _ ih => simp; omega
  have h1 := length_encodeBinaryNat_le_of_lt_two_pow v B hv
  rw [encodeBinaryNatList_cons, encodeBinaryNatList_nil, List.append_nil, List.length_append, hfm]
  simp; omega

private lemma length_encUFL_ge_components (x : UFLInstance) :
    x.numFacilities ≤ (encUFL x).length ∧
    x.numClients ≤ (encUFL x).length ∧
    (encodeBinaryNatList
      (uflEncodeRectRat x.numClients x.numFacilities x.serviceCosts)).length ≤ (encUFL x).length ∧
    (encodeBinaryNatList (uflEncodeRatList x.openingCosts)).length ≤ (encUFL x).length ∧
    (encodeBinaryNatList [intToNatCode x.budget.num, x.budget.den]).length ≤
      (encUFL x).length := by
  have hframe : ∀ w : List Bool, (frameBits w).length = 2 * w.length + 1 := by
    intro w; induction w with
    | nil => rfl
    | cons _ _ ih =>
      rw [frameBits_cons, List.length_cons, List.length_cons, ih, List.length_cons]; omega
  have hlen : (encUFL x).length =
      (frameBits (encUnary x.numFacilities)).length +
        ((frameBits (encUnary x.numClients)).length +
          ((frameBits (encodeBinaryNatList
              (uflEncodeRectRat x.numClients x.numFacilities x.serviceCosts))).length +
            ((frameBits (encodeBinaryNatList (uflEncodeRatMat x.serviceCosts))).length +
              ((frameBits (encodeBinaryNatList (uflEncodeRatList x.openingCosts))).length +
                (encodeBinaryNatList [intToNatCode x.budget.num, x.budget.den]).length)))) := by
    change (encUFLRaw (toUFLRaw x)).length = _
    simp only [encUFLRaw, toUFLRaw, encPair_apply, List.length_append]; rfl
  rw [hlen, hframe, hframe, hframe, hframe, hframe]
  simp only [encUnary_apply, List.length_replicate]; omega

private def uflOpenDenStep (p : (UFLInstance × ℕ) × List ℕ) : List ℕ :=
  [p.2.headD 1 * rawVecDen (uflEncodeRatList p.1.1.openingCosts) p.1.2]

private def uflOpenDenProd (x : UFLInstance) : ℕ :=
  (iterNatList uflOpenDenStep (fun y ↦ [y.budget.den]) x x.numFacilities).headD 1

private lemma iterNatList_uflOpenDenStep (x : UFLInstance) (k : ℕ) :
    iterNatList uflOpenDenStep (fun y ↦ [y.budget.den]) x k =
      [x.budget.den * ∏ j ∈ Finset.range k, (x.openingCosts.getD j 0).den] := by
  induction k with
  | zero => simp [iterNatList_zero]
  | succ k ih =>
    rw [iterNatList_succ, ih]
    simp only [uflOpenDenStep, List.headD_cons, Finset.prod_range_succ,
      (vecEntry_from_uflEncodeRatList x.openingCosts k).2, mul_assoc]

private def uflAllDenStep (p : (UFLInstance × ℕ) × List ℕ) : List ℕ :=
  [p.2.headD 1 *
    (uflEncodeRectRat p.1.1.numClients p.1.1.numFacilities p.1.1.serviceCosts).getD
      (2 * p.1.2 + 1) 1]

private def uflAllDenProd (x : UFLInstance) : ℕ :=
  (iterNatList uflAllDenStep (fun y ↦ [uflOpenDenProd y]) x
    (x.numClients * x.numFacilities)).headD 1

private lemma iterNatList_uflAllDenStep (x : UFLInstance) (k : ℕ)
    (hk : k ≤ x.numClients * x.numFacilities) :
    iterNatList uflAllDenStep (fun y ↦ [uflOpenDenProd y]) x k =
      [uflOpenDenProd x *
        ∏ t ∈ Finset.range k,
          (uflServiceEntry x.serviceCosts (t / x.numFacilities) (t % x.numFacilities)).den] := by
  induction k with
  | zero => simp [iterNatList_zero]
  | succ k ih =>
    have hlt : k < x.numClients * x.numFacilities := by omega
    rw [iterNatList_succ, ih (by omega)]
    simp only [uflAllDenStep, List.headD_cons, Finset.prod_range_succ,
      (getD_uflEncodeRectRat x.serviceCosts hlt).2, mul_assoc]

private lemma uflAllDenProd_eq (x : UFLInstance) :
    uflAllDenProd x =
      x.budget.den * (∏ j ∈ Finset.range x.numFacilities, (x.openingCosts.getD j 0).den) *
        ∏ t ∈ Finset.range (x.numClients * x.numFacilities),
          (uflServiceEntry x.serviceCosts (t / x.numFacilities) (t % x.numFacilities)).den := by
  rw [uflAllDenProd, iterNatList_uflAllDenStep x _ le_rfl, uflOpenDenProd,
    iterNatList_uflOpenDenStep]
  simp only [List.headD_cons]

private lemma uflAllDenProd_pos (x : UFLInstance) : 0 < uflAllDenProd x := by
  rw [uflAllDenProd_eq]
  exact Nat.mul_pos (Nat.mul_pos x.budget.pos (Finset.prod_pos fun _ _ ↦ Rat.pos _))
    (Finset.prod_pos fun _ _ ↦ Rat.pos _)

private lemma ufl_budget_den_le (x : UFLInstance) :
    x.budget.den ≤ 2 ^ (encodeBinaryNatList [intToNatCode x.budget.num, x.budget.den]).length := by
  set L := [intToNatCode x.budget.num, x.budget.den]
  have h1 : x.budget.den ≤ max 1 (L.getD 1 0) := by simp [L]
  have h2 := list_prod_le_of_inj ({()} : Finset Unit) L (fun _ ↦ 1)
    (fun _ _ _ _ _ ↦ rfl) (fun _ _ ↦ by simp [L])
  simp only [Finset.prod_singleton] at h2
  exact (h1.trans h2).trans (prod_max_one_le_two_pow_len L)

private lemma ufl_openDen_prod_le (x : UFLInstance) (k : ℕ) :
    (∏ j ∈ Finset.range k, (x.openingCosts.getD j 0).den) ≤
      2 ^ (encodeBinaryNatList (uflEncodeRatList x.openingCosts)).length := by
  set L := uflEncodeRatList x.openingCosts
  set s := (Finset.range k).filter fun j ↦ j < x.openingCosts.length
  have hsplit : (∏ j ∈ Finset.range k, (x.openingCosts.getD j 0).den) =
      ∏ j ∈ s, (x.openingCosts.getD j 0).den := by
    rw [← Finset.prod_filter_mul_prod_filter_not (Finset.range k)
      (fun j ↦ j < x.openingCosts.length)]
    have hrest : (∏ j ∈ (Finset.range k).filter (fun j ↦ ¬ j < x.openingCosts.length),
        (x.openingCosts.getD j 0).den) = 1 :=
      Finset.prod_eq_one fun j hj ↦ by
        have hge : x.openingCosts.length ≤ j := Nat.le_of_not_lt (Finset.mem_filter.mp hj).2
        rw [List.getD_eq_default _ _ hge]; rfl
    rw [hrest, mul_one]
  rw [hsplit]
  have hlt : ∀ j ∈ s, 2 * j + 1 < L.length := fun j hj ↦ by
    have := (Finset.mem_filter.mp hj).2
    rw [length_uflEncodeRatList]; omega
  have hle : (∏ j ∈ s, (x.openingCosts.getD j 0).den) ≤
      ∏ j ∈ s, max 1 (L.getD (2 * j + 1) 0) :=
    Finset.prod_le_prod fun j hj ↦ by
      have hltj : 2 * j + 1 < (uflEncodeRatList x.openingCosts).length := hlt j hj
      have hden := (vecEntry_from_uflEncodeRatList x.openingCosts j).2
      rw [rawVecDen, decide_eq_true hltj] at hden
      simp only [↓reduceIte] at hden
      rw [← hden, List.getD_eq_getElem _ _ hltj, List.getD_eq_getElem _ _ hltj]
      exact le_max_right _ _
  exact hle.trans ((list_prod_le_of_inj s L (fun j ↦ 2 * j + 1)
    (fun _ _ _ _ h ↦ by omega) hlt).trans (prod_max_one_le_two_pow_len L))

private lemma ufl_rectDen_prod_le (x : UFLInstance) (k : ℕ)
    (hk : k ≤ x.numClients * x.numFacilities) :
    (∏ t ∈ Finset.range k,
        (uflServiceEntry x.serviceCosts (t / x.numFacilities) (t % x.numFacilities)).den) ≤
      2 ^ (encodeBinaryNatList
        (uflEncodeRectRat x.numClients x.numFacilities x.serviceCosts)).length := by
  set L := uflEncodeRectRat x.numClients x.numFacilities x.serviceCosts
  have hLlen : L.length = 2 * (x.numClients * x.numFacilities) := by
    simp [L, uflEncodeRectRat, length_flatMap_const
      (f := fun idx : ℕ ↦
        let q := uflServiceEntry x.serviceCosts (idx / x.numFacilities) (idx % x.numFacilities)
        [intToNatCode q.num, q.den])
      (m := 2) (fun _ ↦ rfl), mul_comm]
  have hlt : ∀ t ∈ Finset.range k, 2 * t + 1 < L.length := fun t ht ↦ by
    have := (Finset.mem_range.mp ht).trans_le hk; omega
  have hle : (∏ t ∈ Finset.range k,
        (uflServiceEntry x.serviceCosts (t / x.numFacilities) (t % x.numFacilities)).den) ≤
      ∏ t ∈ Finset.range k, max 1 (L.getD (2 * t + 1) 0) :=
    Finset.prod_le_prod fun t ht ↦ by
      have hlt' : t < x.numClients * x.numFacilities := (Finset.mem_range.mp ht).trans_le hk
      have hltL := hlt t ht
      rw [← (getD_uflEncodeRectRat x.serviceCosts hlt').2,
        List.getD_eq_getElem _ _ hltL, List.getD_eq_getElem _ _ hltL]
      exact le_max_right _ _
  exact hle.trans ((list_prod_le_of_inj (Finset.range k) L (fun t ↦ 2 * t + 1)
    (fun _ _ _ _ h ↦ by omega) hlt).trans (prod_max_one_le_two_pow_len L))

private lemma computableInPolyTime_getD_default1 {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fL : α → List ℕ} {fi : α → ℕ}
    (hL : ComputableInPolyTime ea encodeBinaryNatList fL)
    (hi : ComputableInPolyTime ea unaryUnit fi) :
    ComputableInPolyTime ea encodeBinaryNat (fun x ↦ (fL x).getD (fi x) 1) :=
  (ComputableInPolyTime.ite (plt hi (hL.comp computableInPolyTime_length_binNatList))
    ((hL.prodMk hi).comp computableInPolyTime_getD_binNatList) (pconst 1)).of_eq fun x ↦ by
      by_cases h : fi x < (fL x).length <;> simp [h, List.getD_eq_getElem?_getD]

private lemma computableInPolyTime_headD_default1 {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fL : α → List ℕ} (hL : ComputableInPolyTime ea encodeBinaryNatList fL) :
    ComputableInPolyTime ea encodeBinaryNat (fun x ↦ (fL x).headD 1) :=
  (computableInPolyTime_getD_default1 hL (pconst 0)).of_eq fun x ↦ by cases fL x <;> rfl

private lemma computableInPolyTime_rawVecNum :
    ComputableInPolyTime (encodeProdList encodeBinaryNatList unaryUnit) encodeBinaryNat
      (fun q : List ℕ × ℕ ↦ rawVecNumCode q.1 q.2) := by
  have hcond := plt (padd (pmul (pconst 2) psnd) (pconst 1))
    (pfst.comp computableInPolyTime_length_binNatList)
  have hval := (pfst.prodMk (pmul (pconst 2) psnd)).comp computableInPolyTime_getD_binNatList
  exact (ComputableInPolyTime.ite hcond hval (pconst 0)).of_eq fun _ ↦ rfl

private lemma computableInPolyTime_rawVecDen :
    ComputableInPolyTime (encodeProdList encodeBinaryNatList unaryUnit) encodeBinaryNat
      (fun q : List ℕ × ℕ ↦ rawVecDen q.1 q.2) := by
  have hcond := plt (padd (pmul (pconst 2) psnd) (pconst 1))
    (pfst.comp computableInPolyTime_length_binNatList)
  have hval := computableInPolyTime_getD_default1 pfst (padd (pmul (pconst 2) psnd) (pconst 1))
  exact (ComputableInPolyTime.ite hcond hval (pconst 1)).of_eq fun _ ↦ rfl

private lemma computableInPolyTime_uflOpenDenProd :
    ComputableInPolyTime encUFL encodeBinaryNat uflOpenDenProd := by
  let Est := encodeProdList (encodeProdList encUFL unaryUnit) encodeBinaryNatList
  have hraw := computableInPolyTime_toUFLRaw
  have hF : ComputableInPolyTime encUFL unaryUnit (fun x ↦ x.numFacilities) := hraw.comp pfst
  have hBlist : ComputableInPolyTime encUFL encodeBinaryNatList
      (fun x ↦ [intToNatCode x.budget.num, x.budget.den]) :=
    hraw.comp (psnd.comp (psnd.comp (psnd.comp (psnd.comp psnd))))
  have hinit : ComputableInPolyTime encUFL encodeBinaryNatList (fun x ↦ [x.budget.den]) :=
    (computableInPolyTime_getD_default1 hBlist (pconst 1)).comp
      computableInPolyTime_singleton_binNatList
  have hraw_st : ComputableInPolyTime Est encUFLProd (fun q ↦ toUFLRaw q.1.1) :=
    (pfst.comp pfst).comp hraw
  have hLopen_st : ComputableInPolyTime Est encodeBinaryNatList
      (fun q ↦ uflEncodeRatList q.1.1.openingCosts) :=
    hraw_st.comp (psnd.comp (psnd.comp (psnd.comp (psnd.comp pfst))))
  have hden_st := (hLopen_st.prodMk (pfst.comp psnd)).comp computableInPolyTime_rawVecDen
  have hacc := computableInPolyTime_headD_default1 (ea := Est) (fL := Prod.snd) psnd
  have hstep : ComputableInPolyTime Est encodeBinaryNatList uflOpenDenStep :=
    ((hacc.prodMk hden_st).comp computableInPolyTime_mul_nat_binary).comp
      computableInPolyTime_singleton_binNatList
  have hiter := computableInPolyTime_iterate_natList hF hinit hstep
    (Polynomial.C 4 * Polynomial.X + Polynomial.C 4) fun x k _ ↦ by
      rw [iterNatList_uflOpenDenStep]
      have h1 := ufl_budget_den_le x
      have h2 := ufl_openDen_prod_le x k
      have h3 := length_encUFL_ge_components x
      have hsum : (encodeBinaryNatList [intToNatCode x.budget.num, x.budget.den]).length +
          (encodeBinaryNatList (uflEncodeRatList x.openingCosts)).length ≤
          2 * (encUFL x).length := by omega
      have hpow : x.budget.den * ∏ j ∈ Finset.range k, (x.openingCosts.getD j 0).den <
          2 ^ (2 * (encUFL x).length + 1) := by
        have hmul : x.budget.den * ∏ j ∈ Finset.range k, (x.openingCosts.getD j 0).den ≤
            2 ^ ((encodeBinaryNatList [intToNatCode x.budget.num, x.budget.den]).length +
              (encodeBinaryNatList (uflEncodeRatList x.openingCosts)).length) := by
          rw [pow_add]; exact Nat.mul_le_mul h1 h2
        exact (hmul.trans (Nat.pow_le_pow_right (by omega) hsum)).trans_lt
          (Nat.pow_lt_pow_right (by omega) (by omega))
      have hb := length_encBinNatList_le_of_singleton _ (2 * (encUFL x).length + 1) hpow
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      omega
  exact computableInPolyTime_headD_default1 hiter

private lemma computableInPolyTime_uflAllDenProd :
    ComputableInPolyTime encUFL encodeBinaryNat uflAllDenProd := by
  let Est := encodeProdList (encodeProdList encUFL unaryUnit) encodeBinaryNatList
  have hraw := computableInPolyTime_toUFLRaw
  have hF : ComputableInPolyTime encUFL unaryUnit (fun x ↦ x.numFacilities) := hraw.comp pfst
  have hC : ComputableInPolyTime encUFL unaryUnit (fun x ↦ x.numClients) :=
    hraw.comp (psnd.comp pfst)
  have hinit : ComputableInPolyTime encUFL encodeBinaryNatList (fun x ↦ [uflOpenDenProd x]) :=
    computableInPolyTime_uflOpenDenProd.comp computableInPolyTime_singleton_binNatList
  have hraw_st : ComputableInPolyTime Est encUFLProd (fun q ↦ toUFLRaw q.1.1) :=
    (pfst.comp pfst).comp hraw
  have hLrect_st : ComputableInPolyTime Est encodeBinaryNatList
      (fun q ↦ uflEncodeRectRat q.1.1.numClients q.1.1.numFacilities q.1.1.serviceCosts) :=
    hraw_st.comp (psnd.comp (psnd.comp pfst))
  have hden_st := computableInPolyTime_getD_default1 hLrect_st
    (padd (pmul (pconst 2) (pfst.comp psnd)) (pconst 1))
  have hacc := computableInPolyTime_headD_default1 (ea := Est) (fL := Prod.snd) psnd
  have hstep : ComputableInPolyTime Est encodeBinaryNatList uflAllDenStep :=
    ((hacc.prodMk hden_st).comp computableInPolyTime_mul_nat_binary).comp
      computableInPolyTime_singleton_binNatList
  have hiter := computableInPolyTime_iterate_natList (pmul hC hF) hinit hstep
    (Polynomial.C 6 * Polynomial.X + Polynomial.C 4) fun x k hk ↦ by
      rw [iterNatList_uflAllDenStep x k hk]
      have h0 : uflOpenDenProd x =
          x.budget.den * ∏ j ∈ Finset.range x.numFacilities, (x.openingCosts.getD j 0).den := by
        simp [uflOpenDenProd, iterNatList_uflOpenDenStep]
      rw [h0]
      have h1 := ufl_budget_den_le x
      have h2 := ufl_openDen_prod_le x x.numFacilities
      have h3 := ufl_rectDen_prod_le x k hk
      have h4 := length_encUFL_ge_components x
      have hsum : (encodeBinaryNatList [intToNatCode x.budget.num, x.budget.den]).length +
          (encodeBinaryNatList (uflEncodeRatList x.openingCosts)).length +
          (encodeBinaryNatList
            (uflEncodeRectRat x.numClients x.numFacilities x.serviceCosts)).length ≤
          3 * (encUFL x).length := by omega
      have hpow : x.budget.den *
          (∏ j ∈ Finset.range x.numFacilities, (x.openingCosts.getD j 0).den) *
          (∏ t ∈ Finset.range k,
            (uflServiceEntry x.serviceCosts (t / x.numFacilities) (t % x.numFacilities)).den) <
          2 ^ (3 * (encUFL x).length + 1) := by
        have hmul : x.budget.den *
            (∏ j ∈ Finset.range x.numFacilities, (x.openingCosts.getD j 0).den) *
            (∏ t ∈ Finset.range k,
              (uflServiceEntry x.serviceCosts (t / x.numFacilities) (t % x.numFacilities)).den) ≤
            2 ^ ((encodeBinaryNatList [intToNatCode x.budget.num, x.budget.den]).length +
              (encodeBinaryNatList (uflEncodeRatList x.openingCosts)).length +
              (encodeBinaryNatList
                (uflEncodeRectRat x.numClients x.numFacilities x.serviceCosts)).length) := by
          rw [pow_add, pow_add]; exact Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
        exact (hmul.trans (Nat.pow_le_pow_right (by omega) hsum)).trans_lt
          (Nat.pow_lt_pow_right (by omega) (by omega))
      have hb := length_encBinNatList_le_of_singleton _ (3 * (encUFL x).length + 1) hpow
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      omega
  exact computableInPolyTime_headD_default1 hiter

private def uflVerifier (p : UFLInstance × List Bool) : Bool :=
  let x := p.1
  let w := p.2
  let F := x.numFacilities
  let C := x.numClients
  let Lopen := uflEncodeRatList x.openingCosts
  let Lrect := uflEncodeRectRat C F x.serviceCosts
  let D := uflAllDenProd x
  let hnnOpen := (List.range F).all fun j ↦ decide (0 ≤ natCodeToInt (rawVecNumCode Lopen j))
  let hnnSvc := (List.range (C * F)).all fun t ↦ decide (0 ≤ natCodeToInt (Lrect.getD (2 * t) 0))
  let hnnB := decide (0 ≤ natCodeToInt (intToNatCode x.budget.num))
  let hne := (List.range F).any fun j ↦ w.getD j false
  let hassign := (List.range C).all fun i ↦
    decide (((List.range F).filter fun j ↦ w.getD (F + i * F + j) false).length = 1) &&
    ((List.range F).all fun j ↦ !(w.getD (F + i * F + j) false) || w.getD j false)
  let openCost := ∑ j ∈ Finset.range F,
    if w.getD j false then
      (natCodeToInt (rawVecNumCode Lopen j)).toNat * (D / rawVecDen Lopen j)
    else 0
  let svcCost := ∑ t ∈ Finset.range (C * F),
    if w.getD (F + t) false then
      (natCodeToInt (Lrect.getD (2 * t) 0)).toNat * (D / Lrect.getD (2 * t + 1) 1)
    else 0
  let rhs := (natCodeToInt (intToNatCode x.budget.num)).toNat * (D / x.budget.den)
  hnnOpen && hnnSvc && hnnB && hne && hassign && decide (openCost + svcCost ≤ rhs)

private lemma computableInPolyTime_uflVerifier :
    ComputableInPolyTime (encodeProdList encUFL (id : List Bool → List Bool))
      encodeBool uflVerifier := by
  let E := encodeProdList encUFL (id : List Bool → List Bool)
  let E1 := encodeProdList E unaryUnit
  let E2 := encodeProdList E1 unaryUnit
  have hx : ComputableInPolyTime E encUFL Prod.fst := pfst
  have hw : ComputableInPolyTime E (id : List Bool → List Bool) Prod.snd := psnd
  have hraw := hx.comp computableInPolyTime_toUFLRaw
  have hF : ComputableInPolyTime E unaryUnit (fun p ↦ p.1.numFacilities) := hraw.comp pfst
  have hC : ComputableInPolyTime E unaryUnit (fun p ↦ p.1.numClients) :=
    hraw.comp (psnd.comp pfst)
  have hLrect : ComputableInPolyTime E encodeBinaryNatList
      (fun p ↦ uflEncodeRectRat p.1.numClients p.1.numFacilities p.1.serviceCosts) :=
    hraw.comp (psnd.comp (psnd.comp pfst))
  have hLopen : ComputableInPolyTime E encodeBinaryNatList
      (fun p ↦ uflEncodeRatList p.1.openingCosts) :=
    hraw.comp (psnd.comp (psnd.comp (psnd.comp (psnd.comp pfst))))
  have hBlist : ComputableInPolyTime E encodeBinaryNatList
      (fun p ↦ [intToNatCode p.1.budget.num, p.1.budget.den]) :=
    hraw.comp (psnd.comp (psnd.comp (psnd.comp (psnd.comp psnd))))
  have hBnum : ComputableInPolyTime E encodeBinaryNat (fun p ↦ intToNatCode p.1.budget.num) :=
    (hBlist.prodMk (pconst 0)).comp computableInPolyTime_getD_binNatList
  have hBden : ComputableInPolyTime E encodeBinaryNat (fun p ↦ p.1.budget.den) :=
    computableInPolyTime_getD_default1 hBlist (pconst 1)
  have hD : ComputableInPolyTime E encodeBinaryNat (fun p ↦ uflAllDenProd p.1) :=
    hx.comp computableInPolyTime_uflAllDenProd
  have h01 : ComputableInPolyTime E1 E Prod.fst := pfst
  have hi1 : ComputableInPolyTime E1 unaryUnit Prod.snd := psnd
  have h02 : ComputableInPolyTime E2 E1 Prod.fst := pfst
  have hj2 : ComputableInPolyTime E2 unaryUnit Prod.snd := psnd
  have hopenNum1 := (((h01.comp hLopen).prodMk hi1).comp computableInPolyTime_rawVecNum).comp
    computableInPolyTime_natCodeToInt
  have hsvcNum1 := (((h01.comp hLrect).prodMk (pmul (pconst 2) hi1)).comp
    computableInPolyTime_getD_binNatList).comp computableInPolyTime_natCodeToInt
  have hBnumZ := hBnum.comp computableInPolyTime_natCodeToInt
  have hnnOpen := hF.forall_lt
    (((pconst (0 : ℤ)).prodMk hopenNum1).comp computableInPolyTime_le_int)
  have hnnSvc := (pmul hC hF).forall_lt
    (((pconst (0 : ℤ)).prodMk hsvcNum1).comp computableInPolyTime_le_int)
  have hnnB := ((pconst (0 : ℤ)).prodMk hBnumZ).comp computableInPolyTime_le_int
  have hne := hF.exists_lt (pget_d (h01.comp hw) hi1)
  have hbit2 := pget_d ((h02.comp h01).comp hw)
    (padd (padd ((h02.comp h01).comp hF) (pmul (h02.comp hi1) ((h02.comp h01).comp hF))) hj2)
  have hassign := hC.forall_lt
    ((peq ((h01.comp hF).count_lt hbit2) (pconst 1)).and
      ((h01.comp hF).forall_lt (hbit2.not.or (pget_d ((h02.comp h01).comp hw) hj2))))
  have hopenTerm : ComputableInPolyTime E1 encodeBinaryNat (fun q ↦
      if q.1.2.getD q.2 false then
        (natCodeToInt (rawVecNumCode (uflEncodeRatList q.1.1.openingCosts) q.2)).toNat *
          (uflAllDenProd q.1.1 / rawVecDen (uflEncodeRatList q.1.1.openingCosts) q.2)
      else 0) :=
    ComputableInPolyTime.ite (pget_d (h01.comp hw) hi1)
      (((hopenNum1.comp computableInPolyTime_toNat_int).prodMk
        (((h01.comp hD).prodMk (((h01.comp hLopen).prodMk hi1).comp
          computableInPolyTime_rawVecDen)).comp computableInPolyTime_div_nat_binary)).comp
        computableInPolyTime_mul_nat_binary)
      (pconst 0)
  have hopenCost := computableInPolyTime_sum_range_binNat hF hopenTerm
  have hsvcTerm : ComputableInPolyTime E1 encodeBinaryNat (fun q ↦
      if q.1.2.getD (q.1.1.numFacilities + q.2) false then
        (natCodeToInt
          ((uflEncodeRectRat q.1.1.numClients q.1.1.numFacilities q.1.1.serviceCosts).getD
            (2 * q.2) 0)).toNat *
          (uflAllDenProd q.1.1 /
            (uflEncodeRectRat q.1.1.numClients q.1.1.numFacilities q.1.1.serviceCosts).getD
              (2 * q.2 + 1) 1)
      else 0) :=
    ComputableInPolyTime.ite (pget_d (h01.comp hw) (padd (h01.comp hF) hi1))
      (((hsvcNum1.comp computableInPolyTime_toNat_int).prodMk
        (((h01.comp hD).prodMk
          (computableInPolyTime_getD_default1 (h01.comp hLrect)
            (padd (pmul (pconst 2) hi1) (pconst 1)))).comp
          computableInPolyTime_div_nat_binary)).comp
        computableInPolyTime_mul_nat_binary)
      (pconst 0)
  have hsvcCost := computableInPolyTime_sum_range_binNat (pmul hC hF) hsvcTerm
  have hrhs : ComputableInPolyTime E encodeBinaryNat
      (fun p ↦ (natCodeToInt (intToNatCode p.1.budget.num)).toNat *
        (uflAllDenProd p.1 / p.1.budget.den)) :=
    ((hBnumZ.comp computableInPolyTime_toNat_int).prodMk
      ((hD.prodMk hBden).comp computableInPolyTime_div_nat_binary)).comp
      computableInPolyTime_mul_nat_binary
  have hcost := (((hopenCost.prodMk hsvcCost).comp computableInPolyTime_add_nat_binary).prodMk
    hrhs).comp computableInPolyTime_le_nat_binary
  exact (((((hnnOpen.and hnnSvc).and hnnB).and hne).and hassign).and hcost).of_eq fun _ ↦ rfl

private lemma dvd_uflAllDenProd_open (x : UFLInstance) {j : ℕ} (hj : j < x.numFacilities) :
    (x.openingCosts.getD j 0).den ∣ uflAllDenProd x := by
  rw [uflAllDenProd_eq]
  exact dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr hj)) _) _

private lemma dvd_uflAllDenProd_svc (x : UFLInstance) {i j : ℕ}
    (hi : i < x.numClients) (hj : j < x.numFacilities) :
    (uflServiceEntry x.serviceCosts i j).den ∣ uflAllDenProd x := by
  rw [uflAllDenProd_eq]
  have ht : i * x.numFacilities + j < x.numClients * x.numFacilities :=
    (Nat.add_lt_add_left hj _).trans_le (by
      rw [show i * x.numFacilities + x.numFacilities = (i + 1) * x.numFacilities by ring]
      exact Nat.mul_le_mul_right _ hi)
  have hdiv : (i * x.numFacilities + j) / x.numFacilities = i := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hj, zero_add]
  have hmod : (i * x.numFacilities + j) % x.numFacilities = j := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
  have hdvd := Finset.dvd_prod_of_mem
    (fun t ↦ (uflServiceEntry x.serviceCosts (t / x.numFacilities) (t % x.numFacilities)).den)
    (Finset.mem_range.mpr ht)
  rw [hdiv, hmod] at hdvd
  exact dvd_mul_of_dvd_right hdvd _

private lemma dvd_uflAllDenProd_budget (x : UFLInstance) :
    x.budget.den ∣ uflAllDenProd x := by
  rw [uflAllDenProd_eq]
  exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _

private lemma sum_range_mul_split (C F : ℕ) (g : ℕ → ℕ) :
    ∑ t ∈ Finset.range (C * F), g t =
      ∑ i ∈ Finset.range C, ∑ j ∈ Finset.range F, g (i * F + j) := by
  induction C with
  | zero => simp
  | succ C ih =>
    rw [Nat.add_one_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

/-- `UncapacitatedFacilityLocation` belongs to `Computability.InNP encUFL`. -/
theorem mem_NP : InNP encUFL UncapacitatedFacilityLocation := by
  refine inNP_iff.mpr ⟨Polynomial.X + Polynomial.X * Polynomial.X, uflVerifier,
    computableInPolyTime_uflVerifier, fun x ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨hnn1, hnn2, F', hF'ne, assign, hcost⟩
    let wOpen : List Bool := (List.range x.numFacilities).map fun j ↦
      if h : j < x.numFacilities then decide (⟨j, h⟩ ∈ F') else false
    let wAssign : List Bool := (List.range (x.numClients * x.numFacilities)).map fun t ↦
      if h : t / x.numFacilities < x.numClients then
        decide ((assign ⟨t / x.numFacilities, h⟩).val.val = t % x.numFacilities)
      else false
    let w : List Bool := wOpen ++ wAssign
    have hcomp := length_encUFL_ge_components x
    have hw_len : w.length ≤ (Polynomial.X + Polynomial.X * Polynomial.X).eval (encUFL x).length :=
      by
      simp only [w, wOpen, wAssign, List.length_append, List.length_map, List.length_range,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X]
      nlinarith [hcomp.1, hcomp.2.1]
    have hw_open : ∀ j (hj : j < x.numFacilities), w.getD j false = decide (⟨j, hj⟩ ∈ F') := by
      intro j hj
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [wOpen, hj])]
      simp [wOpen, hj]
    have hw_asgn : ∀ i (hi : i < x.numClients) j (_ : j < x.numFacilities),
        w.getD (x.numFacilities + (i * x.numFacilities + j)) false =
          decide ((assign ⟨i, hi⟩).val.val = j) := by
      intro i hi j hj
      have ht : i * x.numFacilities + j < x.numClients * x.numFacilities :=
        (Nat.add_lt_add_left hj _).trans_le (by
          rw [show i * x.numFacilities + x.numFacilities = (i + 1) * x.numFacilities by ring]
          exact Nat.mul_le_mul_right _ hi)
      have hdiv : (i * x.numFacilities + j) / x.numFacilities = i := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hj, zero_add]
      have hmod : (i * x.numFacilities + j) % x.numFacilities = j := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp [wOpen])]
      simp [wOpen, wAssign, ht, hdiv, hmod, hi]
    have hB_nn : 0 ≤ x.budget := le_trans
      (add_nonneg (Finset.sum_nonneg fun j _ ↦ hnn1 j)
        (Finset.sum_nonneg fun i _ ↦ hnn2 i (assign i).val)) hcost
    refine ⟨w, hw_len, ?_⟩
    unfold uflVerifier
    simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true, List.mem_range,
      decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true']
    refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · intro j hj
      rw [(vecEntry_from_uflEncodeRatList x.openingCosts j).1, natCodeToInt_intToNatCode]
      exact Rat.num_nonneg.mpr (hnn1 ⟨j, hj⟩)
    · intro t ht
      have hFpos : 0 < x.numFacilities := by
        rcases Nat.eq_zero_or_pos x.numFacilities with h0 | hp
        · simp [h0] at ht
        · exact hp
      have hi : t / x.numFacilities < x.numClients := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
      have hj : t % x.numFacilities < x.numFacilities := Nat.mod_lt t hFpos
      rw [(getD_uflEncodeRectRat x.serviceCosts ht).1, natCodeToInt_intToNatCode]
      exact Rat.num_nonneg.mpr (hnn2 ⟨t / x.numFacilities, hi⟩ ⟨t % x.numFacilities, hj⟩)
    · rw [natCodeToInt_intToNatCode]; exact Rat.num_nonneg.mpr hB_nn
    · obtain ⟨j₀, hj₀⟩ := hF'ne
      exact ⟨j₀.val, j₀.isLt, by rw [hw_open j₀.val j₀.isLt]; exact decide_eq_true hj₀⟩
    · intro i hi
      refine ⟨?_, ?_⟩
      · have hflt : ((List.range x.numFacilities).filter fun j ↦
            w.getD (x.numFacilities + i * x.numFacilities + j) false) =
              [(assign ⟨i, hi⟩).val.val] := by
          have hcongr : ((List.range x.numFacilities).filter fun j ↦
              w.getD (x.numFacilities + i * x.numFacilities + j) false) =
              (List.range x.numFacilities).filter (fun j ↦ decide ((assign ⟨i, hi⟩).val.val = j)) :=
            List.filter_congr fun j hj ↦ by
              rw [add_assoc, hw_asgn i hi j (List.mem_range.mp hj)]
          rw [hcongr]
          have hnd := (List.nodup_range (n := x.numFacilities)).filter
            (fun j ↦ decide ((assign ⟨i, hi⟩).val.val = j))
          have hmem : ∀ a, a ∈ (List.range x.numFacilities).filter
              (fun j ↦ decide ((assign ⟨i, hi⟩).val.val = j)) ↔ a = (assign ⟨i, hi⟩).val.val :=
            fun a ↦ by
            simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
            exact ⟨fun h ↦ h.2.symm, fun h ↦ ⟨h ▸ (assign ⟨i, hi⟩).val.isLt, h.symm⟩⟩
          cases hl : (List.range x.numFacilities).filter
              (fun j ↦ decide ((assign ⟨i, hi⟩).val.val = j)) with
          | nil => exact ((hmem _).mpr rfl |> (hl ▸ ·) |> List.not_mem_nil).elim
          | cons a rest =>
            have ha : a = (assign ⟨i, hi⟩).val.val := (hmem a).mp (hl ▸ List.mem_cons_self)
            subst ha
            cases rest with
            | nil => rfl
            | cons b bs =>
              have hb : b = (assign ⟨i, hi⟩).val.val :=
                (hmem b).mp (hl ▸ List.mem_cons_of_mem _ List.mem_cons_self)
              rw [hl] at hnd
              exact ((List.nodup_cons.mp hnd).1 (hb ▸ List.mem_cons_self)).elim
        rw [hflt]; rfl
      · intro j hj
        by_cases hEq : (assign ⟨i, hi⟩).val.val = j
        · right
          rw [hw_open j hj, decide_eq_true_eq]
          have hfin : (⟨j, hj⟩ : Fin x.numFacilities) = (assign ⟨i, hi⟩).val := Fin.ext hEq.symm
          rw [hfin]; exact (assign ⟨i, hi⟩).property
        · left; rw [add_assoc, hw_asgn i hi j hj]; exact decide_eq_false hEq
    · set D := uflAllDenProd x
      have hDpos : (0 : ℚ) < (D : ℚ) := Nat.cast_pos.mpr (uflAllDenProd_pos x)
      have hopenEq : (((∑ j ∈ Finset.range x.numFacilities,
          if w.getD j false then
            (natCodeToInt (rawVecNumCode (uflEncodeRatList x.openingCosts) j)).toNat *
              (D / rawVecDen (uflEncodeRatList x.openingCosts) j)
          else 0 : ℕ) : ℚ)) = (D : ℚ) * ∑ j ∈ F', x.openingCosts.getD j.val 0 := by
        rw [Nat.cast_sum, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
        have h1 : ∑ j : Fin x.numFacilities, ((if w.getD j.val false then
              (natCodeToInt (rawVecNumCode (uflEncodeRatList x.openingCosts) j.val)).toNat *
                (D / rawVecDen (uflEncodeRatList x.openingCosts) j.val)
            else 0 : ℕ) : ℚ) =
            ∑ j : Fin x.numFacilities, if j ∈ F' then
              (D : ℚ) * x.openingCosts.getD j.val 0 else 0 := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hw_open j.val j.isLt]
          by_cases hjF : j ∈ F'
          · simp only [hjF, decide_true, ↓reduceIte,
              (vecEntry_from_uflEncodeRatList x.openingCosts j.val).1,
              (vecEntry_from_uflEncodeRatList x.openingCosts j.val).2]
            exact ufl_rat_scale_nonneg (hnn1 j) (dvd_uflAllDenProd_open x j.isLt)
          · simp [hjF]
        rw [h1, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      have hsvcEq : (((∑ t ∈ Finset.range (x.numClients * x.numFacilities),
          if w.getD (x.numFacilities + t) false then
            (natCodeToInt
              ((uflEncodeRectRat x.numClients x.numFacilities x.serviceCosts).getD
                (2 * t) 0)).toNat *
              (D / (uflEncodeRectRat x.numClients x.numFacilities x.serviceCosts).getD
                (2 * t + 1) 1)
          else 0 : ℕ) : ℚ)) =
          (D : ℚ) * ∑ i : Fin x.numClients,
            uflServiceEntry x.serviceCosts i.val (assign i).val.val := by
        rw [sum_range_mul_split x.numClients x.numFacilities, Nat.cast_sum, Finset.mul_sum,
          ← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Nat.cast_sum, ← Fin.sum_univ_eq_sum_range]
        have hrow : ∑ j : Fin x.numFacilities,
            ((if w.getD (x.numFacilities + (i.val * x.numFacilities + j.val)) false then
              (natCodeToInt
                ((uflEncodeRectRat x.numClients x.numFacilities x.serviceCosts).getD
                  (2 * (i.val * x.numFacilities + j.val)) 0)).toNat *
                (D / (uflEncodeRectRat x.numClients x.numFacilities x.serviceCosts).getD
                  (2 * (i.val * x.numFacilities + j.val) + 1) 1)
            else 0 : ℕ) : ℚ) =
            ∑ j : Fin x.numFacilities, if j = (assign i).val then
              (D : ℚ) * uflServiceEntry x.serviceCosts i.val j.val else 0 := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hw_asgn i.val i.isLt j.val j.isLt]
          by_cases hEq : j = (assign i).val
          · have hval : (assign i).val.val = j.val := congrArg Fin.val hEq.symm
            have ht : i.val * x.numFacilities + j.val < x.numClients * x.numFacilities :=
              (Nat.add_lt_add_left j.isLt _).trans_le (by
                rw [show i.val * x.numFacilities + x.numFacilities =
                  (i.val + 1) * x.numFacilities by ring]
                exact Nat.mul_le_mul_right _ i.isLt)
            have hdiv : (i.val * x.numFacilities + j.val) / x.numFacilities = i.val := by
              rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega),
                Nat.div_eq_of_lt j.isLt, zero_add]
            have hmod : (i.val * x.numFacilities + j.val) % x.numFacilities = j.val := by
              rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]
            simp only [hval, hEq, decide_true, ↓reduceIte,
              (getD_uflEncodeRectRat x.serviceCosts ht).1,
              (getD_uflEncodeRectRat x.serviceCosts ht).2, hdiv, hmod]
            exact ufl_rat_scale_nonneg (hnn2 i j) (dvd_uflAllDenProd_svc x i.isLt j.isLt)
          · have hval : (assign i).val.val ≠ j.val := fun h ↦ hEq (Fin.ext h.symm)
            simp [hEq, hval]
        rw [hrow, Finset.sum_ite_eq' Finset.univ (assign i).val]
        simp
      have hrhsEq : (((natCodeToInt (intToNatCode x.budget.num)).toNat *
          (D / x.budget.den) : ℕ) : ℚ) = (D : ℚ) * x.budget :=
        ufl_rat_scale_nonneg hB_nn (dvd_uflAllDenProd_budget x)
      suffices hq : (((∑ j ∈ Finset.range x.numFacilities,
            if w.getD j false then
              (natCodeToInt (rawVecNumCode (uflEncodeRatList x.openingCosts) j)).toNat *
                (D / rawVecDen (uflEncodeRatList x.openingCosts) j)
            else 0) +
          ∑ t ∈ Finset.range (x.numClients * x.numFacilities),
            if w.getD (x.numFacilities + t) false then
              (natCodeToInt
                ((uflEncodeRectRat x.numClients x.numFacilities x.serviceCosts).getD
                  (2 * t) 0)).toNat *
                (D / (uflEncodeRectRat x.numClients x.numFacilities x.serviceCosts).getD
                  (2 * t + 1) 1)
            else 0 : ℕ) : ℚ) ≤
          (((natCodeToInt (intToNatCode x.budget.num)).toNat * (D / x.budget.den) : ℕ) : ℚ) by
        exact_mod_cast hq
      rw [Nat.cast_add, hopenEq, hsvcEq, hrhsEq, ← mul_add]
      exact mul_le_mul_of_nonneg_left hcost hDpos.le
  · rintro ⟨w, _, hV⟩
    unfold uflVerifier at hV
    simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true, List.mem_range,
      decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true'] at hV
    rcases hV with ⟨⟨⟨⟨⟨hnnOpen, hnnSvc⟩, hnnB⟩, ⟨j₀, hj₀lt, hj₀⟩⟩, hassign⟩, hcost⟩
    have hnn1 : ∀ j : Fin x.numFacilities, 0 ≤ x.openingCosts.getD j.val 0 := fun j ↦ by
      have h := hnnOpen j.val j.isLt
      rw [(vecEntry_from_uflEncodeRatList x.openingCosts j.val).1, natCodeToInt_intToNatCode] at h
      exact Rat.num_nonneg.mp h
    have hnn2 : ∀ (i : Fin x.numClients) (j : Fin x.numFacilities),
        0 ≤ uflServiceEntry x.serviceCosts i.val j.val := fun i j ↦ by
      have ht : i.val * x.numFacilities + j.val < x.numClients * x.numFacilities :=
        (Nat.add_lt_add_left j.isLt _).trans_le (by
          rw [show i.val * x.numFacilities + x.numFacilities =
            (i.val + 1) * x.numFacilities by ring]
          exact Nat.mul_le_mul_right _ i.isLt)
      have hdiv : (i.val * x.numFacilities + j.val) / x.numFacilities = i.val := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt j.isLt, zero_add]
      have hmod : (i.val * x.numFacilities + j.val) % x.numFacilities = j.val := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]
      have h := hnnSvc (i.val * x.numFacilities + j.val) ht
      rw [(getD_uflEncodeRectRat x.serviceCosts ht).1, hdiv, hmod, natCodeToInt_intToNatCode] at h
      exact Rat.num_nonneg.mp h
    have hB_nn : 0 ≤ x.budget := Rat.num_nonneg.mp (by rwa [natCodeToInt_intToNatCode] at hnnB)
    let F' : Finset (Fin x.numFacilities) := Finset.univ.filter fun j ↦ w.getD j.val false = true
    have hF'ne : F'.Nonempty := ⟨⟨j₀, hj₀lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₀⟩⟩
    have hex_assign : ∀ i : Fin x.numClients,
        ∃! j : Fin x.numFacilities,
          w.getD (x.numFacilities + i.val * x.numFacilities + j.val) false = true := by
      intro i
      have hlen1 := (hassign i.val i.isLt).1
      obtain ⟨jVal, hfl⟩ := List.length_eq_one_iff.mp hlen1
      have hmem : jVal ∈ (List.range x.numFacilities).filter
          (fun j ↦ w.getD (x.numFacilities + i.val * x.numFacilities + j) false) := by
        rw [hfl]; simp
      rw [List.mem_filter, List.mem_range] at hmem
      refine ⟨⟨jVal, hmem.1⟩, hmem.2, fun j' hj' ↦ ?_⟩
      have hm' : j'.val ∈ (List.range x.numFacilities).filter
          (fun j ↦ w.getD (x.numFacilities + i.val * x.numFacilities + j) false) :=
        List.mem_filter.mpr ⟨List.mem_range.mpr j'.isLt, hj'⟩
      rw [hfl, List.mem_singleton] at hm'
      exact Fin.ext hm'
    let assign (i : Fin x.numClients) : F' :=
      ⟨Classical.choose (hex_assign i), by
        have hspec := (Classical.choose_spec (hex_assign i)).1
        have hopen := (hassign i.val i.isLt).2 (Classical.choose (hex_assign i)).val
          (Classical.choose (hex_assign i)).isLt
        rcases hopen with hfalse | htrue
        · exact (Bool.false_ne_true (hfalse.symm.trans hspec)).elim
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, htrue⟩⟩
    refine ⟨hnn1, hnn2, F', hF'ne, assign, ?_⟩
    set D := uflAllDenProd x
    have hDpos : (0 : ℚ) < (D : ℚ) := Nat.cast_pos.mpr (uflAllDenProd_pos x)
    have hopenEq : (((∑ j ∈ Finset.range x.numFacilities,
        if w.getD j false then
          (natCodeToInt (rawVecNumCode (uflEncodeRatList x.openingCosts) j)).toNat *
            (D / rawVecDen (uflEncodeRatList x.openingCosts) j)
        else 0 : ℕ) : ℚ)) = (D : ℚ) * ∑ j ∈ F', x.openingCosts.getD j.val 0 := by
      rw [Nat.cast_sum, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
      have h1 : ∑ j : Fin x.numFacilities, ((if w.getD j.val false then
            (natCodeToInt (rawVecNumCode (uflEncodeRatList x.openingCosts) j.val)).toNat *
              (D / rawVecDen (uflEncodeRatList x.openingCosts) j.val)
          else 0 : ℕ) : ℚ) =
          ∑ j : Fin x.numFacilities, if w.getD j.val false = true then
            (D : ℚ) * x.openingCosts.getD j.val 0 else 0 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        cases hwj : w.getD j.val false
        · simp
        · simp only [↓reduceIte,
            (vecEntry_from_uflEncodeRatList x.openingCosts j.val).1,
            (vecEntry_from_uflEncodeRatList x.openingCosts j.val).2]
          exact ufl_rat_scale_nonneg (hnn1 j) (dvd_uflAllDenProd_open x j.isLt)
      rw [h1, ← Finset.sum_filter]
    have hsvcEq : (((∑ t ∈ Finset.range (x.numClients * x.numFacilities),
        if w.getD (x.numFacilities + t) false then
          (natCodeToInt
            ((uflEncodeRectRat x.numClients x.numFacilities x.serviceCosts).getD
              (2 * t) 0)).toNat *
            (D / (uflEncodeRectRat x.numClients x.numFacilities x.serviceCosts).getD
              (2 * t + 1) 1)
        else 0 : ℕ) : ℚ)) =
        (D : ℚ) * ∑ i : Fin x.numClients,
          uflServiceEntry x.serviceCosts i.val (assign i).val.val := by
      rw [sum_range_mul_split x.numClients x.numFacilities, Nat.cast_sum, Finset.mul_sum,
        ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Nat.cast_sum, ← Fin.sum_univ_eq_sum_range]
      have huniq := Classical.choose_spec (hex_assign i)
      have hrow : ∑ j : Fin x.numFacilities,
          ((if w.getD (x.numFacilities + (i.val * x.numFacilities + j.val)) false then
            (natCodeToInt
              ((uflEncodeRectRat x.numClients x.numFacilities x.serviceCosts).getD
                (2 * (i.val * x.numFacilities + j.val)) 0)).toNat *
              (D / (uflEncodeRectRat x.numClients x.numFacilities x.serviceCosts).getD
                (2 * (i.val * x.numFacilities + j.val) + 1) 1)
          else 0 : ℕ) : ℚ) =
          ∑ j : Fin x.numFacilities, if j = (assign i).val then
            (D : ℚ) * uflServiceEntry x.serviceCosts i.val j.val else 0 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hEq : j = (assign i).val
        · have hbit : w.getD (x.numFacilities + (i.val * x.numFacilities + j.val)) false = true :=
            by rw [← add_assoc, hEq]; exact huniq.1
          have ht : i.val * x.numFacilities + j.val < x.numClients * x.numFacilities :=
            (Nat.add_lt_add_left j.isLt _).trans_le (by
              rw [show i.val * x.numFacilities + x.numFacilities =
                (i.val + 1) * x.numFacilities by ring]
              exact Nat.mul_le_mul_right _ i.isLt)
          have hdiv : (i.val * x.numFacilities + j.val) / x.numFacilities = i.val := by
            rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega),
              Nat.div_eq_of_lt j.isLt, zero_add]
          have hmod : (i.val * x.numFacilities + j.val) % x.numFacilities = j.val := by
            rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]
          rw [hbit, (getD_uflEncodeRectRat x.serviceCosts ht).1,
            (getD_uflEncodeRectRat x.serviceCosts ht).2, hdiv, hmod]
          simp only [hEq, ↓reduceIte]
          have hscale := ufl_rat_scale_nonneg (hnn2 i j) (dvd_uflAllDenProd_svc x i.isLt j.isLt)
          simpa [hEq] using hscale
        · have hbit : w.getD (x.numFacilities + (i.val * x.numFacilities + j.val)) false = false :=
            by
            cases h : w.getD (x.numFacilities + (i.val * x.numFacilities + j.val)) false with
            | false => rfl
            | true =>
              rw [← add_assoc] at h
              exact (hEq (huniq.2 j h)).elim
          rw [hbit]; simp [hEq]
      rw [hrow, Finset.sum_ite_eq' Finset.univ (assign i).val]
      simp
    have hrhsEq : (((natCodeToInt (intToNatCode x.budget.num)).toNat *
        (D / x.budget.den) : ℕ) : ℚ) = (D : ℚ) * x.budget :=
      ufl_rat_scale_nonneg hB_nn (dvd_uflAllDenProd_budget x)
    have hq : (D : ℚ) * ((∑ j ∈ F', x.openingCosts.getD j.val 0) +
        ∑ i : Fin x.numClients, uflServiceEntry x.serviceCosts i.val (assign i).val.val) ≤
        (D : ℚ) * x.budget := by
      rw [mul_add, ← hopenEq, ← hsvcEq, ← hrhsEq, ← Nat.cast_add]
      exact_mod_cast hcost
    exact le_of_mul_le_mul_left hq hDpos

/-! ### 3. Karp Reduction from Dominating Set -/

/-- Fixed accepted `UFL` instance (`1` facility of cost `0`, `0` clients, `budget = 0`). -/
def yesInstance : UFLInstance :=
  ⟨1, 0, [0], [], 0⟩

private theorem yesInstance_mem : yesInstance ∈ UncapacitatedFacilityLocation := by
  change (∀ j : Fin 1, 0 ≤ ([0] : List ℚ).getD j.val 0) ∧
    (∀ (i : Fin 0) (j : Fin 1), 0 ≤ uflServiceEntry [] i.val j.val) ∧
    ∃ (F' : Finset (Fin 1)), F'.Nonempty ∧
      ∃ assign : Fin 0 → F',
        (∑ j ∈ F', ([0] : List ℚ).getD j.val 0) +
          (∑ i : Fin 0, uflServiceEntry [] i.val (assign i).val.val) ≤ 0
  refine ⟨fun j ↦ ?_, fun i ↦ Fin.elim0 i, {⟨0, Nat.one_pos⟩}, singleton_nonempty _,
    fun i ↦ Fin.elim0 i, ?_⟩
  · fin_cases j; simp
  · simp

/-- Fixed rejected `UFL` instance (`0` facilities, `0` clients, `budget = 0`). -/
def noInstance : UFLInstance :=
  ⟨0, 0, [], [], 0⟩

private theorem noInstance_notMem : noInstance ∉ UncapacitatedFacilityLocation := by
  rintro ⟨_, _, F', ⟨j, _⟩, _, _⟩
  exact Fin.elim0 j

/-- Polynomial-time reduction from `Computability.dominatingSetLanguage` to
`UncapacitatedFacilityLocation`. -/
noncomputable def fromDominatingSet (I : DominatingSetInstance) : UFLInstance :=
  let n := I.1.1
  let k := I.2
  let bits := SimpleGraph.encodeFinGraph I.1
  if n = 0 then yesInstance
  else if k = 0 then noInstance
  else
    ⟨n, n, List.replicate n (1 : ℚ),
      (List.range n).map fun i ↦
        (List.range n).map fun j ↦
          if decide (i = j) || bits.getD (i * n + j) false then (0 : ℚ)
          else ((k + 1 : ℕ) : ℚ),
      (k : ℚ)⟩

private lemma ufl_encodeFinGraph_getD_iff (G : SimpleGraph.FinGraph) {u v : ℕ}
    (hu : u < G.1) (hv : v < G.1) :
    (SimpleGraph.encodeFinGraph G).getD (u * G.1 + v) false = true ↔
      G.2.Adj ⟨u, hu⟩ ⟨v, hv⟩ := by
  rw [List.getD_eq_getElem?_getD, SimpleGraph.encodeFinGraph_def,
    getElem?_flatMap_const (m := G.1) (fun _ ↦ by simp) _ u v hv]
  have h1 : (List.finRange G.1)[u]? = some ⟨u, hu⟩ := by simp [hu]
  have h2 : ((List.finRange G.1).map fun j ↦
      let _ := Classical.decRel G.2.Adj; decide (G.2.Adj ⟨u, hu⟩ j))[v]? =
      some (let _ := Classical.decRel G.2.Adj; decide (G.2.Adj ⟨u, hu⟩ ⟨v, hv⟩)) := by
    simp [hv]
  rw [h1, Option.bind_some, h2, Option.getD_some]
  let _ := Classical.decRel G.2.Adj
  exact decide_eq_true_iff

private lemma uflEncodeRectRat_fromDom (n k : ℕ) (bits : List Bool) :
    uflEncodeRectRat n n
      ((List.range n).map fun i ↦ (List.range n).map fun j ↦
        if decide (i = j) || bits.getD (i * n + j) false then (0 : ℚ)
        else ((k + 1 : ℕ) : ℚ)) =
    (List.range (2 * (n * n))).map fun t ↦
      if t % 2 = 1 then 1
      else
        let idx := t / 2
        if decide (idx / n = idx % n) || bits.getD idx false then 0
        else intToNatCode ((k + 1 : ℕ) : ℤ) := by
  set mat := (List.range n).map fun i ↦ (List.range n).map fun j ↦
    if decide (i = j) || bits.getD (i * n + j) false then (0 : ℚ) else ((k + 1 : ℕ) : ℚ)
  refine List.ext_getElem ?_ fun t ht1 ht2 ↦ ?_
  · simp [uflEncodeRectRat, length_flatMap_const
      (f := fun idx : ℕ ↦
        let q := uflServiceEntry mat (idx / n) (idx % n); [intToNatCode q.num, q.den])
      (m := 2) (fun _ ↦ rfl), mul_comm]
  · simp only [List.length_map, List.length_range] at ht2
    have hidx : t / 2 < n * n := by omega
    have hn_pos : 0 < n := by
      rcases Nat.eq_zero_or_pos n with rfl | hp
      · simp at hidx
      · exact hp
    have hi : (t / 2) / n < n := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    have hj : (t / 2) % n < n := Nat.mod_lt _ hn_pos
    have hrecon : (t / 2) / n * n + (t / 2) % n = t / 2 := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod (t / 2) n
    have hentry : uflServiceEntry mat ((t / 2) / n) ((t / 2) % n) =
        if decide ((t / 2) / n = (t / 2) % n) || bits.getD (t / 2) false then (0 : ℚ)
        else ((k + 1 : ℕ) : ℚ) := by
      simp [mat, uflServiceEntry, List.getD_eq_getElem?_getD, hi, hj, hrecon]
    have hget := getD_uflEncodeRectRat mat hidx
    rw [List.getElem_map, List.getElem_range]
    rcases Nat.mod_two_eq_zero_or_one t with hmod | hmod
    · have htEq : 2 * (t / 2) = t := by omega
      have h0 : (uflEncodeRectRat n n mat)[t] =
          intToNatCode (uflServiceEntry mat ((t / 2) / n) ((t / 2) % n)).num :=
        ((List.getD_eq_getElem _ 0 ht1).symm.trans (by rw [htEq])).trans hget.1
      have hne : t % 2 ≠ 1 := by omega
      rw [h0, hentry]; simp only [hne, ↓reduceIte]
      split_ifs
      · simp [intToNatCode_zero]
      · congr 1
    · have htEq : 2 * (t / 2) + 1 = t := by omega
      have h1 : (uflEncodeRectRat n n mat)[t] =
          (uflServiceEntry mat ((t / 2) / n) ((t / 2) % n)).den :=
        ((List.getD_eq_getElem _ 1 ht1).symm.trans (by rw [htEq])).trans hget.2
      rw [h1, hentry]; simp only [hmod, ↓reduceIte]
      split_ifs <;> simp

private lemma uflEncodeRatMat_fromDom (n k : ℕ) (bits : List Bool) :
    uflEncodeRatMat
      ((List.range n).map fun i ↦ (List.range n).map fun j ↦
        if decide (i = j) || bits.getD (i * n + j) false then (0 : ℚ)
        else ((k + 1 : ℕ) : ℚ)) =
    (List.range (n * (2 * n + 1))).map fun t ↦
      let i := t / (2 * n + 1)
      let r := t % (2 * n + 1)
      if r = 0 then n
      else if (r - 1) % 2 = 1 then 1
      else
        let j := (r - 1) / 2
        if decide (i = j) || bits.getD (i * n + j) false then 0
        else intToNatCode ((k + 1 : ℕ) : ℤ) := by
  have hrowLen : ∀ row : List ℚ, row.length = n → (row.length :: uflEncodeRatList row).length =
      2 * n + 1 := fun row hr ↦ by rw [List.length_cons, length_uflEncodeRatList, hr]
  set mat := (List.range n).map fun i ↦ (List.range n).map fun j ↦
    if decide (i = j) || bits.getD (i * n + j) false then (0 : ℚ) else ((k + 1 : ℕ) : ℚ)
  refine List.ext_getElem ?_ fun t ht1 ht2 ↦ ?_
  · rw [uflEncodeRatMat, List.flatMap_map, length_flatMap_const (m := 2 * n + 1)
      (fun _ ↦ hrowLen _ (by simp))]
    simp
  · simp only [List.length_map, List.length_range] at ht2
    set w := 2 * n + 1
    have hw_pos : 0 < w := by omega
    have hi : t / w < n := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    have hr : t % w < w := Nat.mod_lt t hw_pos
    have hrecon : t / w * w + t % w = t := by rw [Nat.mul_comm]; exact Nat.div_add_mod t w
    set row := (List.range n).map fun j ↦
      if decide (t / w = j) || bits.getD (t / w * n + j) false then (0 : ℚ)
      else ((k + 1 : ℕ) : ℚ)
    have hgetM : (uflEncodeRatMat mat)[t]? = (row.length :: uflEncodeRatList row)[t % w]? := by
      rw [← hrecon, uflEncodeRatMat, List.flatMap_map,
        getElem?_flatMap_const (m := w) (fun _ ↦ hrowLen _ (by simp)) _ (t / w) (t % w) hr]
      simp [row, hi]
    rw [List.getElem_map, List.getElem_range]
    have hsome : some ((uflEncodeRatMat mat)[t]'ht1) =
        (row.length :: uflEncodeRatList row)[t % w]? :=
      (List.getElem?_eq_getElem ht1).symm.trans hgetM
    rcases Nat.eq_zero_or_pos (t % w) with hr0 | hrpos
    · dsimp only
      have hr0' : t % (2 * n + 1) = 0 := hr0
      rw [hr0] at hsome
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hsome
      simp only [hr0', ↓reduceIte, hsome, row, List.length_map, List.length_range]
    · obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero hrpos.ne'
      have hs_eq : t % (2 * n + 1) - 1 = s := by change t % w - 1 = s; omega
      have hrne : t % (2 * n + 1) ≠ 0 := hrpos.ne'
      have hj : s / 2 < n := by omega
      rw [hs, List.getElem?_cons_succ] at hsome
      have hvec := vecEntry_from_uflEncodeRatList row (s / 2)
      have hLlen : (uflEncodeRatList row).length = 2 * n := by
        rw [length_uflEncodeRatList]; simp [row]
      have hval_entry : row.getD (s / 2) 0 =
          if decide (t / w = s / 2) || bits.getD (t / w * n + s / 2) false then (0 : ℚ)
          else ((k + 1 : ℕ) : ℚ) := by simp [row, List.getD_eq_getElem?_getD, hj]
      dsimp only
      simp only [hrne, ↓reduceIte, hs_eq]
      rcases Nat.mod_two_eq_zero_or_one s with hs0 | hs1
      · have hsEq : 2 * (s / 2) = s := by omega
        have hlt : 2 * (s / 2) + 1 < (uflEncodeRatList row).length := by omega
        have h0 := hvec.1
        rw [hval_entry, rawVecNumCode, decide_eq_true hlt] at h0
        simp only [↓reduceIte, List.getD_eq_getElem?_getD, hsEq, ← hsome, Option.getD_some] at h0
        have hne : s % 2 ≠ 1 := by omega
        simp only [hne, ↓reduceIte, h0]
        change intToNatCode (if (decide (t / (2 * n + 1) = s / 2) ||
            bits.getD (t / (2 * n + 1) * n + s / 2) false) = true then (0 : ℚ)
          else ((k + 1 : ℕ) : ℚ)).num = _
        split_ifs
        · simp [intToNatCode_zero]
        · congr 1
      · have hsEq : 2 * (s / 2) + 1 = s := by omega
        have hlt : 2 * (s / 2) + 1 < (uflEncodeRatList row).length := by omega
        have h1 := hvec.2
        rw [hval_entry, rawVecDen, decide_eq_true hlt] at h1
        simp only [↓reduceIte, List.getD_eq_getElem?_getD, hsEq, ← hsome, Option.getD_some] at h1
        simp only [hs1, ↓reduceIte, h1]
        split_ifs <;> simp

private lemma uflEncodeRatList_replicate_one (n : ℕ) :
    uflEncodeRatList (List.replicate n (1 : ℚ)) =
      (List.range (2 * n)).map fun t ↦ if t % 2 = 1 then 1 else intToNatCode 1 := by
  induction n with
  | zero => simp [uflEncodeRatList]
  | succ n ih =>
    rw [List.replicate_succ', uflEncodeRatList, List.flatMap_append, List.flatMap_singleton]
    change uflEncodeRatList (List.replicate n (1 : ℚ)) ++ [intToNatCode 1, 1] = _
    rw [ih, show 2 * (n + 1) = 2 * n + 2 by omega, List.range_succ, List.range_succ,
      List.map_append, List.map_append, List.map_singleton, List.map_singleton, List.append_assoc]
    simp

private theorem computableInPolyTime_fromDominatingSet :
    ComputableInPolyTime encodeDominatingSet encUFL fromDominatingSet := by
  let E := encodeDominatingSet
  let EI := encodeProdList E unaryUnit
  have hbits0 : ComputableInPolyTime SimpleGraph.encodeFinGraph (id : List Bool → List Bool)
      SimpleGraph.encodeFinGraph :=
    (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl
  have hbits : ComputableInPolyTime E id
      (fun I : DominatingSetInstance ↦ SimpleGraph.encodeFinGraph I.1) :=
    computableInPolyTime_graph_dominatingSet.comp hbits0
  have hn : ComputableInPolyTime E unaryUnit (fun I ↦ I.1.1) :=
    computableInPolyTime_numVertices_dominatingSet
  have hk : ComputableInPolyTime E unaryUnit (fun I ↦ I.2) :=
    computableInPolyTime_target_dominatingSet
  have hbitsI : ComputableInPolyTime EI id (fun q ↦ SimpleGraph.encodeFinGraph q.1.1) :=
    pfst.comp hbits
  have hnI : ComputableInPolyTime EI unaryUnit (fun q ↦ q.1.1.1) := pfst.comp hn
  have hkI : ComputableInPolyTime EI unaryUnit (fun q ↦ q.1.2) := pfst.comp hk
  have htI : ComputableInPolyTime EI unaryUnit Prod.snd := psnd
  have hk1CodeI : ComputableInPolyTime EI encodeBinaryNat
      (fun q ↦ intToNatCode ((q.1.2 + 1 : ℕ) : ℤ)) :=
    (((padd hkI (pconst 1)).comp computableInPolyTime_unary_to_binary).comp
      computableInPolyTime_natCast_int).comp computableInPolyTime_intToNatCode
  have hrectEntry : ComputableInPolyTime EI encodeBinaryNat
      (fun q ↦
        if q.2 % 2 = 1 then 1
        else
          let idx := q.2 / 2
          if decide (idx / q.1.1.1 = idx % q.1.1.1) ||
              (SimpleGraph.encodeFinGraph q.1.1).getD idx false then 0
          else intToNatCode ((q.1.2 + 1 : ℕ) : ℤ)) :=
    (ComputableInPolyTime.ite (peq (pmod htI (pconst 2)) (pconst 1)) (pconst 1)
      (ComputableInPolyTime.ite
        ((peq (pdiv (pdiv htI (pconst 2)) hnI) (pmod (pdiv htI (pconst 2)) hnI)).or
          (pget_d hbitsI (pdiv htI (pconst 2))))
        (pconst 0) hk1CodeI)).of_eq fun q ↦ by
      by_cases h1 : q.2 % 2 = 1 <;> simp [h1]
  have hrectBuild := computableInPolyTime_build_binNatList (pmul (pconst 2) (pmul hn hn)) hrectEntry
  have hwI := padd (pmul (pconst 2) hnI) (pconst 1)
  have hiMat := pdiv htI hwI
  have hrMat := pmod htI hwI
  have hjMat := pdiv (psub hrMat (pconst 1)) (pconst 2)
  have hmatEntry : ComputableInPolyTime EI encodeBinaryNat
      (fun q ↦
        let w := 2 * q.1.1.1 + 1
        let i := q.2 / w
        let r := q.2 % w
        if r = 0 then q.1.1.1
        else if (r - 1) % 2 = 1 then 1
        else
          let j := (r - 1) / 2
          if decide (i = j) || (SimpleGraph.encodeFinGraph q.1.1).getD (i * q.1.1.1 + j) false
          then 0
          else intToNatCode ((q.1.2 + 1 : ℕ) : ℤ)) :=
    (ComputableInPolyTime.ite (peq hrMat (pconst 0)) (hnI.comp computableInPolyTime_unary_to_binary)
      (ComputableInPolyTime.ite (peq (pmod (psub hrMat (pconst 1)) (pconst 2)) (pconst 1))
        (pconst 1)
        (ComputableInPolyTime.ite
          ((peq hiMat hjMat).or (pget_d hbitsI (padd (pmul hiMat hnI) hjMat)))
          (pconst 0) hk1CodeI))).of_eq fun q ↦ by
      dsimp only
      by_cases h1 : q.2 % (2 * q.1.1.1 + 1) = 0
      · simp [h1]
      · by_cases h2 : (q.2 % (2 * q.1.1.1 + 1) - 1) % 2 = 1 <;> simp [h1, h2]
  have hmatBuild := computableInPolyTime_build_binNatList
    (pmul hn (padd (pmul (pconst 2) hn) (pconst 1))) hmatEntry
  have hopenEntry : ComputableInPolyTime EI encodeBinaryNat
      (fun q : DominatingSetInstance × ℕ ↦ if q.2 % 2 = 1 then 1 else intToNatCode 1) :=
    (ComputableInPolyTime.ite (peq (pmod htI (pconst 2)) (pconst 1))
      (pconst 1) (pconst (intToNatCode 1))).of_eq fun q ↦ by
      by_cases h : q.2 % 2 = 1 <;> simp [h]
  have hopenBuild := computableInPolyTime_build_binNatList (pmul (pconst 2) hn) hopenEntry
  have hkCodeI : ComputableInPolyTime EI encodeBinaryNat
      (fun q ↦ intToNatCode (q.1.2 : ℤ)) :=
    ((hkI.comp computableInPolyTime_unary_to_binary).comp computableInPolyTime_natCast_int).comp
      computableInPolyTime_intToNatCode
  have hbudEntry : ComputableInPolyTime EI encodeBinaryNat
      (fun q : DominatingSetInstance × ℕ ↦ if q.2 = 0 then intToNatCode (q.1.2 : ℤ) else 1) :=
    (ComputableInPolyTime.ite (peq htI (pconst 0)) hkCodeI (pconst 1)).of_eq fun q ↦ by
      by_cases h : q.2 = 0 <;> simp [h]
  have hbudBuild : ComputableInPolyTime E encodeBinaryNatList
      (fun I : DominatingSetInstance ↦ [intToNatCode (I.2 : ℤ), 1]) :=
    (computableInPolyTime_build_binNatList (pconst 2) hbudEntry).of_eq fun I ↦ by
      simp [List.range_succ]
  have hconsRaw := hn.prodMk (hn.prodMk (hrectBuild.prodMk
    (hmatBuild.prodMk (hopenBuild.prodMk hbudBuild))))
  have hrawAll : ComputableInPolyTime E encUFLProd (fun I ↦ toUFLRaw (fromDominatingSet I)) :=
    (ComputableInPolyTime.ite (peq hn (pconst 0)) (pconst (toUFLRaw yesInstance))
      (ComputableInPolyTime.ite (peq hk (pconst 0)) (pconst (toUFLRaw noInstance))
        hconsRaw)).of_eq fun I ↦ by
      unfold fromDominatingSet
      by_cases hn0 : I.1.1 = 0
      · simp [hn0]
      · by_cases hk0 : I.2 = 0
        · simp [hn0, hk0]
        · simp only [hn0, hk0, decide_false, Bool.false_eq_true, ↓reduceIte, toUFLRaw]
          exact Prod.ext rfl (Prod.ext rfl (Prod.ext (uflEncodeRectRat_fromDom _ _ _).symm
            (Prod.ext (uflEncodeRatMat_fromDom _ _ _).symm
              (Prod.ext (uflEncodeRatList_replicate_one _).symm (by simp)))))
  exact computableInPolyTime_of_encode_eq (hrawAll.comp hasCslib_uflRaw.to_cslib) fun _ ↦ rfl

theorem fromDominatingSet_mem_iff (I : DominatingSetInstance) :
    fromDominatingSet I ∈ UncapacitatedFacilityLocation ↔ I ∈ dominatingSetLanguage := by
  rcases I with ⟨⟨n, G⟩, k⟩
  unfold fromDominatingSet
  dsimp only
  by_cases hn0 : n = 0
  · subst hn0
    simp only [↓reduceIte, mem_dominatingSetLanguage_iff]
    refine ⟨fun _ ↦ ⟨∅, fun v ↦ Fin.elim0 v, Nat.zero_le k⟩, fun _ ↦ yesInstance_mem⟩
  · simp only [hn0, ↓reduceIte]
    have hnpos : 0 < n := Nat.pos_of_ne_zero hn0
    by_cases hk0 : k = 0
    · subst hk0
      simp only [↓reduceIte, mem_dominatingSetLanguage_iff]
      refine ⟨fun h ↦ (noInstance_notMem h).elim, ?_⟩
      rintro ⟨D, hD, hDcard⟩
      have hDemp : D = ∅ := card_eq_zero.mp (Nat.le_zero.mp hDcard)
      have hv := hD ⟨0, hnpos⟩
      simp [hDemp] at hv
    · simp only [hk0, ↓reduceIte, mem_dominatingSetLanguage_iff]
      let _ := Classical.decRel G.Adj
      set bits := SimpleGraph.encodeFinGraph (⟨n, G⟩ : SimpleGraph.FinGraph)
      set svc := (List.range n).map fun i ↦
        (List.range n).map fun j ↦
          if decide (i = j) || bits.getD (i * n + j) false then (0 : ℚ)
          else ((k + 1 : ℕ) : ℚ)
      have hsvc_entry : ∀ i j : Fin n,
          uflServiceEntry svc i.val j.val =
            if i = j ∨ G.Adj i j then (0 : ℚ) else ((k + 1 : ℕ) : ℚ) := by
        intro i j
        have hbit := ufl_encodeFinGraph_getD_iff (⟨n, G⟩ : SimpleGraph.FinGraph) i.isLt j.isLt
        unfold uflServiceEntry
        simp only [svc, List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_range i.isLt, Option.map_some, Option.getD_some,
          List.getElem?_range j.isLt]
        by_cases hij : i = j
        · subst hij; simp
        · have hne : i.val ≠ j.val := Fin.val_ne_of_ne hij
          simp only [hij, hne, decide_false, Bool.false_or, false_or]
          by_cases hadj : G.Adj i j
          · have hbt : bits.getD (i.val * n + j.val) false = true := hbit.mpr hadj
            simp only [hadj, ↓reduceIte, ← List.getD_eq_getElem?_getD, hbt]
          · have hbf : bits.getD (i.val * n + j.val) false = false := by
              cases h : bits.getD (i.val * n + j.val) false
              · rfl
              · exact (hadj (hbit.mp h)).elim
            simp only [hadj, ↓reduceIte, ← List.getD_eq_getElem?_getD, hbf, Bool.false_eq_true]
      have hopen_entry : ∀ j : Fin n, (List.replicate n (1 : ℚ)).getD j.val 0 = 1 := fun j ↦ by
        simp [List.getD_eq_getElem?_getD, j.isLt]
      constructor
      · rintro ⟨_, _, F', hF'ne, assign, hcost⟩
        dsimp only at F' hF'ne assign hcost
        have hopen_sum : ∑ j ∈ F', (List.replicate n (1 : ℚ)).getD j.val 0 = (F'.card : ℚ) := by
          rw [sum_congr rfl fun j _ ↦ hopen_entry j]; simp
        have hsvc_nn : ∀ i : Fin n, 0 ≤ uflServiceEntry svc i.val (assign i).val.val := fun i ↦ by
          rw [hsvc_entry]; split_ifs <;> positivity
        have hF'_le : F'.card ≤ k := by
          have : (F'.card : ℚ) ≤ (k : ℚ) := by
            calc
              (F'.card : ℚ) = ∑ j ∈ F', (List.replicate n (1 : ℚ)).getD j.val 0 := hopen_sum.symm
              _ ≤ (∑ j ∈ F', (List.replicate n (1 : ℚ)).getD j.val 0) +
                    ∑ i : Fin n, uflServiceEntry svc i.val (assign i).val.val :=
                le_add_of_nonneg_right (sum_nonneg fun i _ ↦ hsvc_nn i)
              _ ≤ (k : ℚ) := hcost
          exact_mod_cast this
        refine ⟨F', fun i ↦ ?_, hF'_le⟩
        by_contra hnot
        have hnot' : ¬ (i = (assign i).val ∨ G.Adj i (assign i).val) := by
          rintro (hEq | hadj)
          · exact hnot (Or.inl (hEq ▸ (assign i).property))
          · exact hnot (Or.inr ⟨(assign i).val, (assign i).property, hadj⟩)
        have hval : uflServiceEntry svc i.val (assign i).val.val = ((k + 1 : ℕ) : ℚ) := by
          rw [hsvc_entry]; simp only [hnot', ↓reduceIte]
        have hF'1 : (1 : ℚ) ≤ (F'.card : ℚ) := by exact_mod_cast hF'ne.card_pos
        have hsingle : ((k + 1 : ℕ) : ℚ) ≤
            ∑ i' : Fin n, uflServiceEntry svc i'.val (assign i').val.val := by
          rw [← hval]
          exact single_le_sum (fun i' _ ↦ hsvc_nn i') (mem_univ i)
        rw [hopen_sum] at hcost
        push_cast at hsingle
        linarith
      · rintro ⟨D, hD, hDcard⟩
        have hDne : D.Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty] at hemp
          have hv := hD ⟨0, hnpos⟩
          simp [hemp] at hv
        have hdom : ∀ i : Fin n, ∃ j ∈ D, i = j ∨ G.Adj i j := fun i ↦ by
          rcases hD i with hiD | ⟨j, hjD, hadj⟩
          · exact ⟨i, hiD, Or.inl rfl⟩
          · exact ⟨j, hjD, Or.inr hadj⟩
        let assign (i : Fin n) : D :=
          ⟨Classical.choose (hdom i), (Classical.choose_spec (hdom i)).1⟩
        refine ⟨fun j ↦ by rw [hopen_entry]; norm_num,
          fun i j ↦ by rw [hsvc_entry]; split_ifs <;> positivity,
          D, hDne, assign, ?_⟩
        have h1 : ∑ j ∈ D, (List.replicate n (1 : ℚ)).getD j.val 0 = (D.card : ℚ) := by
          rw [sum_congr rfl fun j _ ↦ hopen_entry j]; simp
        have h2 : ∑ i : Fin n, uflServiceEntry svc i.val (assign i).val.val = 0 :=
          sum_eq_zero fun i _ ↦ by
            rw [hsvc_entry]; dsimp only [assign]
            simp only [(Classical.choose_spec (hdom i)).2, ↓reduceIte]
        rw [h1, h2, add_zero]
        change (D.card : ℚ) ≤ (k : ℚ)
        exact_mod_cast hDcard

end UncapacitatedFacilityLocation

/-- `Computability.dominatingSetLanguage` reduces in polynomial time to
`UncapacitatedFacilityLocation`. -/
theorem polyTimeReducible_DominatingSet_UncapacitatedFacilityLocation :
    PolyTimeManyOneReducible encodeDominatingSet encUFL
      dominatingSetLanguage UncapacitatedFacilityLocation :=
  polyTimeManyOneReducible_iff.mpr
    ⟨UncapacitatedFacilityLocation.fromDominatingSet,
      UncapacitatedFacilityLocation.computableInPolyTime_fromDominatingSet,
      fun I ↦ (UncapacitatedFacilityLocation.fromDominatingSet_mem_iff I).symm⟩

/-- `UncapacitatedFacilityLocation` is `NP`-hard. -/
theorem UncapacitatedFacilityLocation_npHard :
    IsNPHard encUFL UncapacitatedFacilityLocation :=
  IsNPHard.of_threeSAT_reducible
    (polyTimeManyOneReducible_threeSAT_dominatingSet.trans
      polyTimeReducible_DominatingSet_UncapacitatedFacilityLocation)

/-- **Uncapacitated Facility Location (UFL) is `NP`-complete.** -/
theorem UncapacitatedFacilityLocation_npComplete :
    IsNPComplete encUFL UncapacitatedFacilityLocation :=
  isNPComplete_iff.mpr ⟨UncapacitatedFacilityLocation.mem_NP, UncapacitatedFacilityLocation_npHard⟩

-- Non-vacuity witness: `yesInstance` is accepted and `noInstance` is rejected.
private example :
    UncapacitatedFacilityLocation.yesInstance ∈ UncapacitatedFacilityLocation ∧
      UncapacitatedFacilityLocation.noInstance ∉ UncapacitatedFacilityLocation :=
  ⟨UncapacitatedFacilityLocation.yesInstance_mem,
    UncapacitatedFacilityLocation.noInstance_notMem⟩

end PaperLib.Computability.Complexity
