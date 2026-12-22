module

public import Mathlib.Algebra.DualNumber
public import TauCeti.InformationTheory.Coding.Binary.Basic
public import TauCeti.InformationTheory.Coding.Weight.Enumerator

import Mathlib.FieldTheory.Finiteness

/-!
# Lee Weight, Gray Map, and Binary Images over $\mathbb{Z}_2[u]$

The finite chain ring $\mathbb{Z}_2[u] = \mathbb{F}_2[u]/(u^2)$, realized canonically in Mathlib
as `DualNumber (ZMod 2)` with nilpotent generator `u = DualNumber.eps` (`u^2 = 0`), carries the
Lee weight and the $\mathbb{Z}_2$-linear Gray map into $\mathbb{Z}_2^2$. Sending each coordinate
`r + s u` (`r, s ∈ ZMod 2`) to the pair `(s, r + s)` maps the four ring elements
`0, 1, u, 1 + u` to `(0, 0), (0, 1), (1, 1), (1, 0)` of Hamming weights `0, 1, 2, 1`.

This module develops the Lee metric, Gray map, binary Gray image, Lee weight enumerator, and
character-sum identities over `DualNumber (ZMod 2)`:

1. **Elementwise and word-level Lee weight and Lee distance**: `TauCeti.leeWeightElem` on
   `DualNumber (ZMod 2)`, `TauCeti.leeWeight` on `ι → DualNumber (ZMod 2)`, and `TauCeti.leeDist`
   as a metric on finite word spaces.
2. **Gray map and isometry**: `TauCeti.grayMap ι` as a `(ZMod 2)`-linear equivalence
   `(ι → DualNumber (ZMod 2)) ≃ₗ[ZMod 2] (ι ⊕ ι → ZMod 2)` with explicit inverse, proving
   `TauCeti.hammingNorm_grayMap` (`hammingNorm (grayMap ι w) = leeWeight w`) and
   `TauCeti.hammingDist_grayMap`.
3. **Binary Gray images and doubly-even self-orthogonality**: `TauCeti.grayImage C` as a binary
   code of length `2 * Fintype.card ι`, cardinality preservation (`TauCeti.natCard_grayImage`),
   binary dimension `k` when `Nat.card C = 2 ^ k`
   (`TauCeti.finrank_grayImage_eq_of_natCard_eq`), and
   `TauCeti.isSelfOrthogonal_grayImage_of_four_dvd_leeWeight` showing that if every codeword
   of `C` has Lee weight divisible by `4`, then `grayImage C` is doubly even and hence Euclidean
   self-orthogonal.
4. **Lee weight distribution and homogeneous Lee weight enumerator**: `Set.leeWeightDistribution`,
   `Set.leeWeightEnumerator`, the codeword-sum formula `Set.leeWeightEnumerator_eq_sum`, and exact
   preservation under the Gray map (`TauCeti.weightDistribution_grayImage` and
   `TauCeti.weightEnumerator_grayImage`).
5. **Character-sum identities and non-vacuity witnesses**: `TauCeti.negOnePow_zmod2_add`,
   `TauCeti.negOnePow_zmod2_mul`, `TauCeti.two_mul_leeWeightElem_eq`, and
   `TauCeti.two_mul_leeWeight_eq`, together with concrete witnesses on `Fin 2` and `Fin 4`.

## Main declarations

* `TauCeti.leeWeightElem`, `TauCeti.leeWeightElem_def`, `TauCeti.leeWeightElem_zero`,
  `TauCeti.leeWeightElem_one`, `TauCeti.leeWeightElem_eps`, `TauCeti.leeWeightElem_one_add_eps`,
  `TauCeti.leeWeightElem_neg`, `TauCeti.leeWeightElem_le_two`,
  `TauCeti.leeWeightElem_eq_zero_iff`.
* `TauCeti.leeWeight`, `TauCeti.leeWeight_def`, `TauCeti.leeWeight_zero`, `TauCeti.leeWeight_neg`,
  `TauCeti.leeWeight_eq_zero_iff`, `TauCeti.leeWeight_le_two_mul_card`.
* `TauCeti.leeDist`, `TauCeti.leeDist_def`, `TauCeti.leeDist_self`, `TauCeti.leeDist_comm`,
  `TauCeti.leeDist_triangle`, `TauCeti.leeDist_eq_zero_iff`.
* `TauCeti.grayMap`, `TauCeti.grayMap_def`, `TauCeti.grayMap_apply_inl`,
  `TauCeti.grayMap_apply_inr`, `TauCeti.grayMap_symm_apply_fst`,
  `TauCeti.grayMap_symm_apply_snd`, `TauCeti.hammingNorm_grayMap`,
  `TauCeti.hammingDist_grayMap`.
* `TauCeti.grayImage`, `TauCeti.grayImage_def`, `TauCeti.mem_grayImage_iff`,
  `TauCeti.natCard_grayImage`, `TauCeti.finrank_grayImage_eq_of_natCard_eq`,
  `TauCeti.isSelfOrthogonal_grayImage_of_four_dvd_leeWeight`.
* `Set.leeWeightDistribution`, `Set.leeWeightDistribution_def`,
  `Set.leeWeightDistribution_eq_card_filter`, `Set.leeWeightEnumerator`,
  `Set.leeWeightEnumerator_def`, `Set.leeWeightEnumerator_eq_sum`,
  `TauCeti.weightDistribution_grayImage`, `TauCeti.weightEnumerator_grayImage`.
* `TauCeti.negOnePow_zmod2_add`, `TauCeti.negOnePow_zmod2_mul`,
  `TauCeti.two_mul_leeWeightElem_eq`, `TauCeti.two_mul_leeWeight_eq`.
* `TauCeti.leeWeight_grayMap_witness`, `TauCeti.isSelfOrthogonal_grayImage_witness`.

## References

* Pramod Kumar Kewat, Nilay Kumar Mondal, *A class of few-Lee weight $\mathbb{Z}_2[u]$-linear
  codes using simplicial complexes and minimal codes via Gray map*, arXiv:2205.06470 (2022)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset

namespace TauCeti

/-! ### 1. Elementwise Lee weight over `DualNumber (ZMod 2)` -/

/-- The Lee weight of an element `a = r + s u` of `DualNumber (ZMod 2)` is the sum of the
`0`/`1` lifts of `s` and `r + s`, assigning weights `0, 1, 2, 1` to `0, 1, u, 1 + u`. -/
def leeWeightElem (a : DualNumber (ZMod 2)) : ℕ :=
  (a.snd).val + (a.fst + a.snd).val

/-- Definitional unfolding of `leeWeightElem`. -/
theorem leeWeightElem_def (a : DualNumber (ZMod 2)) :
    leeWeightElem a = (a.snd).val + (a.fst + a.snd).val :=
  rfl

/-- The Lee weight of `0 : DualNumber (ZMod 2)` is `0`. -/
@[simp, grind =]
theorem leeWeightElem_zero : leeWeightElem 0 = 0 := by
  decide

/-- The Lee weight of `1 : DualNumber (ZMod 2)` is `1`. -/
@[simp, grind =]
theorem leeWeightElem_one : leeWeightElem 1 = 1 := by
  decide

/-- The Lee weight of `DualNumber.eps` (`u`) is `2`. -/
@[simp, grind =]
theorem leeWeightElem_eps : leeWeightElem DualNumber.eps = 2 := by
  decide

/-- The Lee weight of `1 + DualNumber.eps` (`1 + u`) is `1`. -/
@[simp, grind =]
theorem leeWeightElem_one_add_eps : leeWeightElem (1 + DualNumber.eps) = 1 := by
  decide

private theorem dualNumber_zmod2_forall {P : DualNumber (ZMod 2) → Prop}
    (h : ∀ r s : ZMod 2, P (TrivSqZeroExt.inl r + TrivSqZeroExt.inr s)) :
    ∀ a : DualNumber (ZMod 2), P a := fun a ↦ by
  rw [← TrivSqZeroExt.inl_fst_add_inr_snd_eq a]
  exact h a.fst a.snd

/-- Negation preserves elementwise Lee weight in `DualNumber (ZMod 2)`. -/
@[simp, grind =]
theorem leeWeightElem_neg (a : DualNumber (ZMod 2)) :
    leeWeightElem (-a) = leeWeightElem a := by
  revert a
  refine dualNumber_zmod2_forall ?_
  decide

/-- Every element of `DualNumber (ZMod 2)` has Lee weight at most `2`. -/
theorem leeWeightElem_le_two (a : DualNumber (ZMod 2)) : leeWeightElem a ≤ 2 := by
  revert a
  refine dualNumber_zmod2_forall ?_
  decide

/-- An element of `DualNumber (ZMod 2)` has Lee weight `0` if and only if it is `0`. -/
@[simp, grind =]
theorem leeWeightElem_eq_zero_iff (a : DualNumber (ZMod 2)) :
    leeWeightElem a = 0 ↔ a = 0 := by
  revert a
  refine dualNumber_zmod2_forall fun r s ↦ ?_
  rw [TrivSqZeroExt.ext_iff]
  revert r s
  decide

private theorem leeWeightElem_add_le (a b : DualNumber (ZMod 2)) :
    leeWeightElem (a + b) ≤ leeWeightElem a + leeWeightElem b := by
  revert a b
  refine dualNumber_zmod2_forall fun r₁ s₁ ↦ dualNumber_zmod2_forall fun r₂ s₂ ↦ ?_
  revert r₁ s₁ r₂ s₂
  decide

/-! ### 2. Word-level Lee weight and Lee distance -/

section WordLee

variable {ι : Type*} [Fintype ι]

/-- The Lee weight of a finite-length word over `DualNumber (ZMod 2)` is the sum of the
elementwise Lee weights of its coordinates. -/
def leeWeight (w : ι → DualNumber (ZMod 2)) : ℕ :=
  ∑ i : ι, leeWeightElem (w i)

/-- Definitional unfolding of `leeWeight`. -/
theorem leeWeight_def (w : ι → DualNumber (ZMod 2)) :
    leeWeight w = ∑ i : ι, leeWeightElem (w i) :=
  rfl

/-- The zero word has Lee weight `0`. -/
@[simp, grind =]
theorem leeWeight_zero : leeWeight (0 : ι → DualNumber (ZMod 2)) = 0 := by
  simp [leeWeight_def]

/-- Negating a word preserves its Lee weight. -/
@[simp, grind =]
theorem leeWeight_neg (w : ι → DualNumber (ZMod 2)) : leeWeight (-w) = leeWeight w := by
  simp [leeWeight_def]

/-- A word over `DualNumber (ZMod 2)` has Lee weight `0` if and only if it is the zero word. -/
@[simp, grind =]
theorem leeWeight_eq_zero_iff (w : ι → DualNumber (ZMod 2)) : leeWeight w = 0 ↔ w = 0 := by
  rw [leeWeight_def, Finset.sum_eq_zero_iff]
  simp [funext_iff]

/-- The Lee weight of a word of length `n` is at most `2 * n`. -/
theorem leeWeight_le_two_mul_card (w : ι → DualNumber (ZMod 2)) :
    leeWeight w ≤ 2 * Fintype.card ι := by
  calc
    leeWeight w = ∑ i : ι, leeWeightElem (w i) := leeWeight_def w
    _ ≤ ∑ _i : ι, 2 := Finset.sum_le_sum fun i _ ↦ leeWeightElem_le_two (w i)
    _ = 2 * Fintype.card ι := by simp [mul_comm]

/-- The Lee distance between two words over `DualNumber (ZMod 2)` is the Lee weight of their
difference. -/
def leeDist (w₁ w₂ : ι → DualNumber (ZMod 2)) : ℕ :=
  leeWeight (w₁ - w₂)

/-- Definitional unfolding of `leeDist`. -/
theorem leeDist_def (w₁ w₂ : ι → DualNumber (ZMod 2)) :
    leeDist w₁ w₂ = leeWeight (w₁ - w₂) :=
  rfl

/-- The Lee distance from a word to itself is `0`. -/
@[simp, grind =]
theorem leeDist_self (w : ι → DualNumber (ZMod 2)) : leeDist w w = 0 := by
  simp [leeDist_def]

/-- Lee distance is symmetric. -/
theorem leeDist_comm (w₁ w₂ : ι → DualNumber (ZMod 2)) : leeDist w₁ w₂ = leeDist w₂ w₁ := by
  rw [leeDist_def, leeDist_def, ← neg_sub w₂ w₁, leeWeight_neg]

/-- Lee distance satisfies the triangle inequality. -/
theorem leeDist_triangle (w₁ w₂ w₃ : ι → DualNumber (ZMod 2)) :
    leeDist w₁ w₃ ≤ leeDist w₁ w₂ + leeDist w₂ w₃ := by
  rw [leeDist_def, leeDist_def, leeDist_def, leeWeight_def, leeWeight_def, leeWeight_def,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Pi.sub_apply, Pi.sub_apply, Pi.sub_apply,
    show w₁ i - w₃ i = (w₁ i - w₂ i) + (w₂ i - w₃ i) by ring]
  exact leeWeightElem_add_le _ _

/-- Two words have Lee distance `0` if and only if they are equal. -/
@[simp, grind =]
theorem leeDist_eq_zero_iff (w₁ w₂ : ι → DualNumber (ZMod 2)) :
    leeDist w₁ w₂ = 0 ↔ w₁ = w₂ := by
  rw [leeDist_def, leeWeight_eq_zero_iff, sub_eq_zero]

end WordLee

/-! ### 3. The Gray map and Lee-to-Hamming isometry -/

private theorem zmod2_add_cancel_right (a b : ZMod 2) : b + (a + b) = a :=
  (by decide : ∀ x y : ZMod 2, y + (x + y) = x) a b

private theorem zmod2_add_add_left (a b : ZMod 2) : (a + b) + a = b :=
  (by decide : ∀ x y : ZMod 2, (x + y) + x = y) a b

/-- The `(ZMod 2)`-linear Gray map sending a word `w` over `DualNumber (ZMod 2)` to the binary
word `(w_i.snd)_{i} ⊕ (w_i.fst + w_i.snd)_{i}` of double length. -/
def grayMap (ι : Type*) : (ι → DualNumber (ZMod 2)) ≃ₗ[ZMod 2] (ι ⊕ ι → ZMod 2) where
  toFun := fun w ↦ Sum.elim (fun i ↦ (w i).snd) (fun i ↦ (w i).fst + (w i).snd)
  invFun := fun v i ↦
    TrivSqZeroExt.inl (v (Sum.inl i) + v (Sum.inr i)) + TrivSqZeroExt.inr (v (Sum.inl i))
  left_inv := fun w ↦ by
    ext i
    · simp [zmod2_add_cancel_right]
    · simp
  right_inv := fun v ↦ by
    ext x
    cases x with
    | inl i => simp
    | inr i => simp [zmod2_add_add_left]
  map_add' := fun w₁ w₂ ↦ by
    ext x
    cases x with
    | inl i => simp
    | inr i => simp [add_add_add_comm]
  map_smul' := fun c w ↦ by
    ext x
    cases x with
    | inl i => simp
    | inr i => simp [mul_add]

/-- Definitional unfolding of `grayMap` on a word. -/
theorem grayMap_def {ι : Type*} (w : ι → DualNumber (ZMod 2)) :
    grayMap ι w = Sum.elim (fun i ↦ (w i).snd) (fun i ↦ (w i).fst + (w i).snd) :=
  rfl

/-- Evaluation of `grayMap` on the left summand `Sum.inl i` extracts `(w i).snd`. -/
@[simp, grind =]
theorem grayMap_apply_inl {ι : Type*} (w : ι → DualNumber (ZMod 2)) (i : ι) :
    grayMap ι w (Sum.inl i) = (w i).snd :=
  rfl

/-- Evaluation of `grayMap` on the right summand `Sum.inr i` extracts `(w i).fst + (w i).snd`. -/
@[simp, grind =]
theorem grayMap_apply_inr {ι : Type*} (w : ι → DualNumber (ZMod 2)) (i : ι) :
    grayMap ι w (Sum.inr i) = (w i).fst + (w i).snd :=
  rfl

/-- The `fst` coordinate of the inverse Gray map on `v` at `i` is
`v (Sum.inl i) + v (Sum.inr i)`. -/
@[simp, grind =]
theorem grayMap_symm_apply_fst {ι : Type*} (v : ι ⊕ ι → ZMod 2) (i : ι) :
    ((grayMap ι).symm v i).fst = v (Sum.inl i) + v (Sum.inr i) := by
  simp [grayMap]

/-- The `snd` coordinate of the inverse Gray map on `v` at `i` is `v (Sum.inl i)`. -/
@[simp, grind =]
theorem grayMap_symm_apply_snd {ι : Type*} (v : ι ⊕ ι → ZMod 2) (i : ι) :
    ((grayMap ι).symm v i).snd = v (Sum.inl i) := by
  simp [grayMap]

/-- The Gray map is a weight-preserving isometry from Lee weight to binary Hamming weight. -/
theorem hammingNorm_grayMap {ι : Type*} [Fintype ι] (w : ι → DualNumber (ZMod 2)) :
    hammingNorm (grayMap ι w) = leeWeight w := by
  rw [← sum_val_eq_hammingNorm, Fintype.sum_sum_type, leeWeight_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [leeWeightElem_def]

/-- The Gray map preserves distance from the Lee metric to the binary Hamming metric. -/
theorem hammingDist_grayMap {ι : Type*} [Fintype ι] (w₁ w₂ : ι → DualNumber (ZMod 2)) :
    hammingDist (grayMap ι w₁) (grayMap ι w₂) = leeDist w₁ w₂ := by
  rw [hammingDist_eq_hammingNorm, neg_add_eq_sub, ← map_sub, hammingNorm_grayMap,
    ← leeDist_def, leeDist_comm]

/-! ### 4. Binary Gray image of a linear code over `DualNumber (ZMod 2)` -/

/-- The binary Gray image of a linear code over `DualNumber (ZMod 2)`, obtained by restricting
scalars to `ZMod 2` and mapping along `grayMap ι`. -/
def grayImage {ι : Type*} (C : LinearCode (DualNumber (ZMod 2)) ι) :
    LinearCode (ZMod 2) (ι ⊕ ι) :=
  (C.restrictScalars (ZMod 2)).map (grayMap ι).toLinearMap

/-- Definitional unfolding of `grayImage`. -/
theorem grayImage_def {ι : Type*} (C : LinearCode (DualNumber (ZMod 2)) ι) :
    grayImage C = (C.restrictScalars (ZMod 2)).map (grayMap ι).toLinearMap :=
  rfl

/-- A binary word belongs to `grayImage C` if and only if its Gray preimage belongs to `C`. -/
@[simp, grind =]
theorem mem_grayImage_iff {ι : Type*} (C : LinearCode (DualNumber (ZMod 2)) ι)
    (v : ι ⊕ ι → ZMod 2) :
    v ∈ grayImage C ↔ (grayMap ι).symm v ∈ C := by
  rw [grayImage_def, Submodule.mem_map_equiv]
  rfl

/-- The binary Gray image has the same cardinality as the original code over
`DualNumber (ZMod 2)`. -/
theorem natCard_grayImage {ι : Type*} (C : LinearCode (DualNumber (ZMod 2)) ι) :
    Nat.card (grayImage C) = Nat.card C := by
  let e₁ : C ≃ C.restrictScalars (ZMod 2) :=
    { toFun := fun x ↦ ⟨x.val, x.property⟩
      invFun := fun x ↦ ⟨x.val, x.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let e₂ : C.restrictScalars (ZMod 2) ≃ grayImage C :=
    (Submodule.equivMapOfInjective (grayMap ι).toLinearMap (grayMap ι).injective
      (C.restrictScalars (ZMod 2))).toEquiv
  exact (Nat.card_congr (e₁.trans e₂)).symm

/-- If a code `C` over `DualNumber (ZMod 2)` has cardinality `2 ^ k`, then its binary Gray image
has `ZMod 2`-dimension `k`. -/
theorem finrank_grayImage_eq_of_natCard_eq {ι : Type*} (C : LinearCode (DualNumber (ZMod 2)) ι)
    {k : ℕ} (hk : Nat.card C = 2 ^ k) :
    Module.finrank (ZMod 2) (grayImage C) = k := by
  have hfin : Finite (grayImage C) :=
    Nat.finite_of_card_ne_zero (by rw [natCard_grayImage, hk]; positivity)
  let _ := Fintype.ofFinite (grayImage C)
  have hcard := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := grayImage C)
  rw [natCard_grayImage, hk, Nat.card_zmod] at hcard
  exact (Nat.pow_right_injective (by decide : 1 < 2) hcard).symm

/-- If every codeword of a linear code `C` over `DualNumber (ZMod 2)` has Lee weight divisible by
`4`, then `grayImage C` is doubly even and therefore Euclidean self-orthogonal. -/
theorem isSelfOrthogonal_grayImage_of_four_dvd_leeWeight {ι : Type*} [Fintype ι]
    (C : LinearCode (DualNumber (ZMod 2)) ι) (hC : ∀ c ∈ C, 4 ∣ leeWeight c) :
    (grayImage C).IsSelfOrthogonal := by
  refine BinaryCode.IsDoublyEven.isSelfOrthogonal ?_
  rw [BinaryCode.isDoublyEven_iff]
  intro v hv
  rw [mem_grayImage_iff] at hv
  have hwt : hammingNorm v = leeWeight ((grayMap ι).symm v) := by
    simpa using hammingNorm_grayMap ((grayMap ι).symm v)
  rw [hwt]
  exact hC _ hv

end TauCeti

/-! ### 5. Lee weight distribution and homogeneous Lee weight enumerator -/

namespace Set

open TauCeti

/-- The Lee weight distribution of a set of words over `DualNumber (ZMod 2)` at weight `w`: the
number of codewords of Lee weight `w`. -/
noncomputable def leeWeightDistribution {ι : Type*} [Fintype ι]
    (C : Set (ι → DualNumber (ZMod 2))) (w : ℕ) : ℕ :=
  Nat.card {x // x ∈ C ∧ leeWeight x = w}

/-- Definitional unfolding of `Set.leeWeightDistribution`. -/
theorem leeWeightDistribution_def {ι : Type*} [Fintype ι]
    (C : Set (ι → DualNumber (ZMod 2))) (w : ℕ) :
    C.leeWeightDistribution w = Nat.card {x // x ∈ C ∧ leeWeight x = w} :=
  rfl

/-- For a finite set of words over `DualNumber (ZMod 2)`, the Lee weight distribution counts a
finite filter. -/
theorem leeWeightDistribution_eq_card_filter {ι : Type*} [Fintype ι]
    {C : Set (ι → DualNumber (ZMod 2))} (hC : C.Finite) (w : ℕ) :
    C.leeWeightDistribution w = #{x ∈ hC.toFinset | leeWeight x = w} := by
  refine (Nat.card_eq_card_finite_toFinset
    (hC.subset (t := {x | x ∈ C ∧ leeWeight x = w}) fun _ hx ↦ hx.1)).trans ?_
  congr 1
  ext x
  simp

/-- The homogeneous Lee weight enumerator of a set of words of length `n` over
`DualNumber (ZMod 2)`: `∑ w ≤ 2n, A_w^L(C) X^(2n - w) Y^w`. -/
noncomputable def leeWeightEnumerator {ι : Type*} [Fintype ι]
    (C : Set (ι → DualNumber (ZMod 2))) : MvPolynomial (Fin 2) ℤ :=
  ∑ w ∈ Finset.range (2 * Fintype.card ι + 1),
    MvPolynomial.C (C.leeWeightDistribution w : ℤ) *
      MvPolynomial.X 0 ^ (2 * Fintype.card ι - w) * MvPolynomial.X 1 ^ w

/-- Definitional unfolding of `Set.leeWeightEnumerator`. -/
theorem leeWeightEnumerator_def {ι : Type*} [Fintype ι]
    (C : Set (ι → DualNumber (ZMod 2))) :
    C.leeWeightEnumerator =
      ∑ w ∈ Finset.range (2 * Fintype.card ι + 1),
        MvPolynomial.C (C.leeWeightDistribution w : ℤ) *
          MvPolynomial.X 0 ^ (2 * Fintype.card ι - w) * MvPolynomial.X 1 ^ w :=
  rfl

/-- The homogeneous Lee weight enumerator of a finite set of words equals the sum over codewords
`c` of `X^(2n - wt_L(c)) Y^(wt_L(c))`. -/
theorem leeWeightEnumerator_eq_sum {ι : Type*} [Fintype ι]
    {C : Set (ι → DualNumber (ZMod 2))} (hC : C.Finite) :
    C.leeWeightEnumerator =
      ∑ c ∈ hC.toFinset,
        MvPolynomial.X 0 ^ (2 * Fintype.card ι - leeWeight c) *
          MvPolynomial.X 1 ^ leeWeight c := by
  classical
  rw [leeWeightEnumerator_def, ← Finset.sum_fiberwise_of_maps_to (g := leeWeight)
    (t := Finset.range (2 * Fintype.card ι + 1))
    fun x _ ↦ Finset.mem_range_succ_iff.mpr (leeWeight_le_two_mul_card x)]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [Finset.sum_congr rfl fun c hc ↦ by rw [(Finset.mem_filter.mp hc).2],
    Finset.sum_const, nsmul_eq_mul, leeWeightDistribution_eq_card_filter hC,
    map_natCast, mul_assoc]

end Set

namespace TauCeti

/-- The binary Hamming weight distribution of `grayImage C` coincides with the Lee weight
distribution of `C`. -/
theorem weightDistribution_grayImage {ι : Type*} [Fintype ι]
    (C : LinearCode (DualNumber (ZMod 2)) ι) (w : ℕ) :
    (grayImage C : Set (ι ⊕ ι → ZMod 2)).weightDistribution w =
      (C : Set (ι → DualNumber (ZMod 2))).leeWeightDistribution w := by
  rw [Set.weightDistribution_def, Set.leeWeightDistribution_def]
  refine Nat.card_congr
    { toFun := fun v ↦ ⟨(grayMap ι).symm v.val, (mem_grayImage_iff C v.val).mp v.property.1, by
        have h := hammingNorm_grayMap ((grayMap ι).symm v.val)
        simp only [LinearEquiv.apply_symm_apply] at h
        exact h.symm.trans v.property.2⟩
      invFun := fun c ↦ ⟨grayMap ι c.val, (mem_grayImage_iff C (grayMap ι c.val)).mpr
        (by simpa using c.property.1), (hammingNorm_grayMap c.val).trans c.property.2⟩
      left_inv := fun v ↦ Subtype.ext ((grayMap ι).apply_symm_apply v.val)
      right_inv := fun c ↦ Subtype.ext ((grayMap ι).symm_apply_apply c.val) }

/-- The homogeneous binary Hamming weight enumerator of `grayImage C` equals the homogeneous Lee
weight enumerator of `C`. -/
theorem weightEnumerator_grayImage {ι : Type*} [Fintype ι]
    (C : LinearCode (DualNumber (ZMod 2)) ι) :
    (grayImage C : Set (ι ⊕ ι → ZMod 2)).weightEnumerator =
      (C : Set (ι → DualNumber (ZMod 2))).leeWeightEnumerator := by
  rw [Set.weightEnumerator_def, Set.leeWeightEnumerator_def, Fintype.card_sum, two_mul]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [weightDistribution_grayImage]

/-! ### 6. Character-sum Lee weight identities in `ℤ` -/

/-- Multiplicativity of the sign character `a ↦ (-1)^a.val` under addition in `ZMod 2`. -/
theorem negOnePow_zmod2_add (a b : ZMod 2) :
    (-1 : ℤ) ^ (a + b).val = (-1 : ℤ) ^ a.val * (-1 : ℤ) ^ b.val :=
  (by decide : ∀ x y : ZMod 2, (-1 : ℤ) ^ (x + y).val = (-1 : ℤ) ^ x.val * (-1 : ℤ) ^ y.val) a b

/-- Evaluation of `(-1)^(a * b).val` in `ZMod 2`. -/
theorem negOnePow_zmod2_mul (a b : ZMod 2) :
    (-1 : ℤ) ^ (a * b).val = if a = 0 ∨ b = 0 then 1 else -1 :=
  (by decide : ∀ x y : ZMod 2, (-1 : ℤ) ^ (x * y).val = if x = 0 ∨ y = 0 then 1 else -1) a b

/-- Character-sum formula for twice the elementwise Lee weight of `a : DualNumber (ZMod 2)`. -/
theorem two_mul_leeWeightElem_eq (a : DualNumber (ZMod 2)) :
    2 * (leeWeightElem a : ℤ) =
      2 - (-1 : ℤ) ^ a.snd.val - (-1 : ℤ) ^ (a.fst + a.snd).val := by
  revert a
  refine dualNumber_zmod2_forall ?_
  decide

/-- Character-sum formula for twice the Lee weight of a finite-length word over
`DualNumber (ZMod 2)`. -/
theorem two_mul_leeWeight_eq {ι : Type*} [Fintype ι] (w : ι → DualNumber (ZMod 2)) :
    2 * (leeWeight w : ℤ) =
      2 * Fintype.card ι - ∑ i : ι, (-1 : ℤ) ^ (w i).snd.val -
        ∑ i : ι, (-1 : ℤ) ^ ((w i).fst + (w i).snd).val := by
  rw [leeWeight_def, Nat.cast_sum, Finset.mul_sum]
  simp_rw [two_mul_leeWeightElem_eq, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_comm (Fintype.card ι : ℤ) 2]

/-! ### 7. Concrete non-vacuity witnesses -/

/-- Concrete Gray-isometry witness on `Fin 2` exercising all four elements `0, 1, u, 1 + u` of
`DualNumber (ZMod 2)`. -/
theorem leeWeight_grayMap_witness :
    let w₁ : Fin 2 → DualNumber (ZMod 2) := ![1 + DualNumber.eps, DualNumber.eps]
    let w₂ : Fin 2 → DualNumber (ZMod 2) := ![1, 0]
    leeWeight w₁ = 3 ∧
      hammingNorm (grayMap (Fin 2) w₁) = 3 ∧
      leeDist w₁ w₂ = 4 ∧
      hammingDist (grayMap (Fin 2) w₁) (grayMap (Fin 2) w₂) = 4 := by
  let w₁ : Fin 2 → DualNumber (ZMod 2) := ![1 + DualNumber.eps, DualNumber.eps]
  let w₂ : Fin 2 → DualNumber (ZMod 2) := ![1, 0]
  have hwt₁ : leeWeight w₁ = 3 := by
    simp [w₁, leeWeight_def, Fin.sum_univ_two]
  have hham₁ : hammingNorm (grayMap (Fin 2) w₁) = 3 := by
    rw [← sum_val_eq_hammingNorm, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Fin.isValue, grayMap_apply_inl, grayMap_apply_inr]
    dsimp [w₁]
    decide
  have hdist : leeDist w₁ w₂ = 4 := by
    simp [w₁, w₂, leeDist_def, leeWeight_def, Fin.sum_univ_two]
  have hhamdist : hammingDist (grayMap (Fin 2) w₁) (grayMap (Fin 2) w₂) = 4 := by
    rw [hammingDist_eq_hammingNorm, ← sum_val_eq_hammingNorm, Fintype.sum_sum_type,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Fin.isValue, Pi.add_apply, Pi.neg_apply, grayMap_apply_inl,
      ZMod.neg_eq_self_mod_two, grayMap_apply_inr, neg_add_rev]
    dsimp [w₁, w₂]
    decide
  exact ⟨hwt₁, hham₁, hdist, hhamdist⟩

/-- Concrete doubly-even self-orthogonal Gray-image witness: the length-`4` repetition code over
`DualNumber (ZMod 2)` has cardinality `4`, all Lee weights divisible by `4` (`0, 4, 8`), and a
`[8, 2, 4]_2` doubly-even self-orthogonal binary Gray image with `2` words of weight `4`. -/
theorem isSelfOrthogonal_grayImage_witness :
    let C : LinearCode (DualNumber (ZMod 2)) (Fin 4) :=
      repetitionCode (DualNumber (ZMod 2)) (Fin 4)
    Nat.card C = 4 ∧
      Module.finrank (ZMod 2) (grayImage C) = 2 ∧
      (grayImage C).IsSelfOrthogonal ∧
      (grayImage C : Set (Fin 4 ⊕ Fin 4 → ZMod 2)).weightDistribution 4 = 2 := by
  classical
  let C : LinearCode (DualNumber (ZMod 2)) (Fin 4) :=
    repetitionCode (DualNumber (ZMod 2)) (Fin 4)
  let eRing : DualNumber (ZMod 2) ≃ ZMod 2 × ZMod 2 :=
    { toFun := fun a ↦ (a.fst, a.snd)
      invFun := fun p ↦ TrivSqZeroExt.inl p.1 + TrivSqZeroExt.inr p.2
      left_inv := fun a ↦ TrivSqZeroExt.inl_fst_add_inr_snd_eq a
      right_inv := fun p ↦ Prod.ext (by simp) (by simp) }
  let _ : Finite (DualNumber (ZMod 2)) := Finite.of_equiv _ eRing.symm
  have hcard : Nat.card C = 4 := by
    rw [natCard_repetitionCode, Nat.card_congr eRing, Nat.card_prod, Nat.card_zmod]
  have hfinrank : Module.finrank (ZMod 2) (grayImage C) = 2 :=
    finrank_grayImage_eq_of_natCard_eq C (k := 2) (by simpa using hcard)
  have hdvd : ∀ c ∈ C, 4 ∣ leeWeight c := by
    intro c hc
    obtain ⟨a, rfl⟩ := (mem_repetitionCode (DualNumber (ZMod 2)) (Fin 4)).mp hc
    refine ⟨leeWeightElem a, ?_⟩
    simp [leeWeight_def, Finset.sum_const]
  have horth : (grayImage C).IsSelfOrthogonal :=
    isSelfOrthogonal_grayImage_of_four_dvd_leeWeight C hdvd
  have hwt4 : (grayImage C : Set (Fin 4 ⊕ Fin 4 → ZMod 2)).weightDistribution 4 = 2 := by
    rw [weightDistribution_grayImage, Set.leeWeightDistribution_eq_card_filter (Set.toFinite _)]
    have hbij :
        #{c ∈ (Set.toFinite (C : Set (Fin 4 → DualNumber (ZMod 2)))).toFinset |
            leeWeight c = 4} =
          #(Finset.univ.filter fun p : ZMod 2 × ZMod 2 ↦
            4 * (p.2.val + (p.1 + p.2).val) = 4) := by
      refine Finset.card_bij (fun c _ ↦ ((c 0).fst, (c 0).snd)) ?_ ?_ ?_
      · intro c hc
        simp only [Finset.mem_filter, Set.Finite.mem_toFinset, SetLike.mem_coe] at hc ⊢
        obtain ⟨a, rfl⟩ := (mem_repetitionCode (DualNumber (ZMod 2)) (Fin 4)).mp hc.1
        refine ⟨Finset.mem_univ _, ?_⟩
        simpa [leeWeight_def, leeWeightElem_def, Finset.sum_const] using hc.2
      · intro c₁ hc₁ c₂ hc₂ heq
        simp only [Finset.mem_filter, Set.Finite.mem_toFinset, SetLike.mem_coe] at hc₁ hc₂
        obtain ⟨a₁, rfl⟩ := (mem_repetitionCode (DualNumber (ZMod 2)) (Fin 4)).mp hc₁.1
        obtain ⟨a₂, rfl⟩ := (mem_repetitionCode (DualNumber (ZMod 2)) (Fin 4)).mp hc₂.1
        have ha : a₁ = a₂ := TrivSqZeroExt.ext (Prod.ext_iff.mp heq).1 (Prod.ext_iff.mp heq).2
        subst ha
        rfl
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        refine ⟨Function.const (Fin 4) (TrivSqZeroExt.inl p.1 + TrivSqZeroExt.inr p.2), ?_, ?_⟩
        · simp only [Finset.mem_filter, Set.Finite.mem_toFinset, SetLike.mem_coe]
          refine ⟨(mem_repetitionCode (DualNumber (ZMod 2)) (Fin 4)).mpr ⟨_, rfl⟩, ?_⟩
          simpa [leeWeight_def, leeWeightElem_def, Finset.sum_const] using hp
        · ext <;> simp
    rw [hbij]
    decide
  exact ⟨hcard, hfinrank, horth, hwt4⟩

end TauCeti
