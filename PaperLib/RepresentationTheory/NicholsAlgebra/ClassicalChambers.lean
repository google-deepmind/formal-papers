/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.NicholsAlgebra.ArithmeticRootSystem

import PaperLib.RepresentationTheory.NicholsAlgebra.FiniteChamberArithmetic
import Mathlib.Tactic

/-!
# Classical Bicharacter Lattices and Type $A$ Simple-Chain Arithmeticity

This module develops a bicharacter-lattice arithmeticity criterion for generalized Dynkin diagrams
of diagonal type and applies it to prove unconditional arithmeticity
(`NicholsAlgebra.GeneralizedDynkinDiagram.IsArithmetic`) under standard Lean axioms for all
Heckenberger simple chains `simpleChainGDD m q S` (`q ≠ 1`, Type $A_m$ / $A(k, l)$ in
Heckenberger's Table C, *Adv. Math.* **220**, 2009):

1. **Bicharacter-lattice arithmeticity criterion**: a multiplicative bicharacter `χ : L × L → Kˣ`
   on an additive abelian group `L` turns any `ℤ`-linearly independent tuple `B₀ : I → L` lying in
   a reflection-closed family of admissible tuples inside a finite ambient set `Φ ⊆ L` into an
   arithmetic diagonal braiding (`isArithmeticBraiding_bicharMatrix`), with exact reflection
   compatibility `reflMatrix_bicharMatrix` and permutation equivariance `reflectBasis_comp_equiv`.
2. **Serre-factor Cartan integer criteria**: reusable unit-group criteria
   `cartan_zero_of_edge_one`, `cartan_neg_one_of_mul_eq_one`, `cartan_neg_one_of_sq_eq_one`, and
   `cartan_neg_two_of_sq_mul_or_cube`.
3. **Type $A_m$ / $A(k, l)$ simple chains**: `isArithmetic_simpleChainGDD`.

## Main declarations

* `PaperLib.NicholsAlgebra.LatticeBicharacter`, `PaperLib.NicholsAlgebra.bicharMatrix`,
  `PaperLib.NicholsAlgebra.reflectBasis`, `PaperLib.NicholsAlgebra.reflMatrix_bicharMatrix`,
  `PaperLib.NicholsAlgebra.reflectBasis_comp_equiv`,
  `PaperLib.NicholsAlgebra.isArithmeticBraiding_bicharMatrix`
* `PaperLib.NicholsAlgebra.cartan_zero_of_edge_one`,
  `PaperLib.NicholsAlgebra.cartan_neg_one_of_mul_eq_one`,
  `PaperLib.NicholsAlgebra.cartan_neg_one_of_sq_eq_one`,
  `PaperLib.NicholsAlgebra.cartan_neg_two_of_sq_mul_or_cube`
* `PaperLib.NicholsAlgebra.isArithmetic_simpleChainGDD`

## References

* I. Heckenberger, *The Weyl groupoid of a Nichols algebra of diagonal type*,
  Invent. Math. **164** (2006), 175–188.
* I. Heckenberger, *Classification of arithmetic root systems*,
  Adv. Math. **220** (2009), 59–124, Table C.
* Zhengtang Tan, Shouchuan Zhang, *Classification of quasi-affine Generalized Dynkin Diagrams
  with Rank 3 and Rank 2*, arXiv:2406.12867 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.NicholsAlgebra

open _root_.NicholsAlgebra _root_.NicholsAlgebra.GeneralizedDynkinDiagram

/-! ### 1. Bicharacter-lattice arithmeticity criterion -/

section BicharacterCriterion

/-- A multiplicative bicharacter `χ : L × L → G` from an additive abelian group `L` to a
commutative group `G`. -/
@[ext]
structure LatticeBicharacter (L G : Type*) [AddCommGroup L] [CommGroup G] where
  /-- Underlying pairing `L → L → G`. -/
  toFun : L → L → G
  /-- Additivity in the first argument. -/
  map_add_left' : ∀ x y z : L, toFun (x + y) z = toFun x z * toFun y z
  /-- Additivity in the second argument. -/
  map_add_right' : ∀ x y z : L, toFun x (y + z) = toFun x y * toFun x z

namespace LatticeBicharacter

variable {L G : Type*} [AddCommGroup L] [CommGroup G]

instance : CoeFun (LatticeBicharacter L G) (fun _ ↦ L → L → G) := ⟨LatticeBicharacter.toFun⟩

theorem map_add_left (χ : LatticeBicharacter L G) (x y z : L) :
    χ (x + y) z = χ x z * χ y z := χ.map_add_left' x y z

theorem map_add_right (χ : LatticeBicharacter L G) (x y z : L) :
    χ x (y + z) = χ x y * χ x z := χ.map_add_right' x y z

theorem map_zero_left (χ : LatticeBicharacter L G) (z : L) : χ 0 z = 1 := by
  have h := χ.map_add_left 0 0 z
  simpa using h.symm

theorem map_zero_right (χ : LatticeBicharacter L G) (x : L) : χ x 0 = 1 := by
  have h := χ.map_add_right x 0 0
  simpa using h.symm

theorem map_neg_left (χ : LatticeBicharacter L G) (x z : L) : χ (-x) z = (χ x z)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← χ.map_add_left, neg_add_cancel, χ.map_zero_left]

theorem map_neg_right (χ : LatticeBicharacter L G) (x z : L) : χ x (-z) = (χ x z)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← χ.map_add_right, neg_add_cancel, χ.map_zero_right]

theorem map_sub_left (χ : LatticeBicharacter L G) (x y z : L) :
    χ (x - y) z = χ x z * (χ y z)⁻¹ := by
  rw [sub_eq_add_neg, χ.map_add_left, χ.map_neg_left]

theorem map_sub_right (χ : LatticeBicharacter L G) (x y z : L) :
    χ x (y - z) = χ x y * (χ x z)⁻¹ := by
  rw [sub_eq_add_neg, χ.map_add_right, χ.map_neg_right]

theorem map_nsmul_left (χ : LatticeBicharacter L G) (n : ℕ) (x z : L) :
    χ (n • x) z = χ x z ^ n := by
  induction n with
  | zero => simp [χ.map_zero_left]
  | succ k ih => rw [succ_nsmul, χ.map_add_left, ih, pow_succ]

theorem map_nsmul_right (χ : LatticeBicharacter L G) (n : ℕ) (x z : L) :
    χ x (n • z) = χ x z ^ n := by
  induction n with
  | zero => simp [χ.map_zero_right]
  | succ k ih => rw [succ_nsmul, χ.map_add_right, ih, pow_succ]

theorem map_zsmul_left (χ : LatticeBicharacter L G) (k : ℤ) (x z : L) :
    χ (k • x) z = χ x z ^ k := by
  cases k with
  | ofNat n => simpa using χ.map_nsmul_left n x z
  | negSucc n =>
    rw [negSucc_zsmul, χ.map_neg_left, χ.map_nsmul_left, zpow_negSucc]

theorem map_zsmul_right (χ : LatticeBicharacter L G) (k : ℤ) (x z : L) :
    χ x (k • z) = χ x z ^ k := by
  cases k with
  | ofNat n => simpa using χ.map_nsmul_right n x z
  | negSucc n =>
    rw [negSucc_zsmul, χ.map_neg_right, χ.map_nsmul_right, zpow_negSucc]

end LatticeBicharacter

/-- Diagonal unit braiding matrix `q_B(i, j) = χ(B i, B j)` realized by a lattice bicharacter `χ`
and a tuple `B : I → L`. -/
@[expose]
def bicharMatrix {I L K : Type*} [AddCommGroup L] [Field K]
    (χ : LatticeBicharacter L Kˣ) (B : I → L) : Matrix I I Kˣ :=
  Matrix.of fun i j ↦ χ (B i) (B j)

/-- Reflected tuple `R_i(B)(j) = B j - c_{i,j}(q_B) • B i` along the braided Cartan row of
`bicharMatrix χ B` at vertex `i`. -/
@[expose]
noncomputable def reflectBasis {I L K : Type*} [AddCommGroup L] [Field K]
    (χ : LatticeBicharacter L Kˣ) (B : I → L) (i : I) : I → L :=
  fun j ↦ B j - braidedCartanInt (valMatrix (bicharMatrix χ B)) i j • B i

/-- Heckenberger reflection of `bicharMatrix χ B` at `i` coincides identically with
`bicharMatrix χ (reflectBasis χ B i)`. -/
theorem reflMatrix_bicharMatrix {I L K : Type*} [AddCommGroup L] [Field K]
    (χ : LatticeBicharacter L Kˣ) (B : I → L) (i : I) :
    reflMatrix (bicharMatrix χ B) i = bicharMatrix χ (reflectBasis χ B i) := by
  refine Matrix.ext fun k j ↦ ?_
  by_cases hki : k = i
  · subst hki
    by_cases hji : j = k
    · subst hji
      rw [reflMatrix_self_self]
      change χ (B j) (B j) = χ (reflectBasis χ B j j) (reflectBasis χ B j j)
      simp only [reflectBasis, braidedCartanInt_self]
      have hsub : B j - (2 : ℤ) • B j = -B j := by
        rw [two_zsmul, sub_add_eq_sub_sub, sub_self, zero_sub]
      rw [hsub, χ.map_neg_left, χ.map_neg_right, inv_inv]
    · have hij : k ≠ j := Ne.symm hji
      rw [reflMatrix_self_left_of_ne _ hij]
      change (χ (B k) (B k) ^ rootStringLen (valMatrix (bicharMatrix χ B)) k j *
        χ (B k) (B j))⁻¹ = χ (reflectBasis χ B k k) (reflectBasis χ B k j)
      simp only [reflectBasis, braidedCartanInt_self, braidedCartanInt_of_ne _ hij]
      have h1 : B k - (2 : ℤ) • B k = -B k := by
        rw [two_zsmul, sub_add_eq_sub_sub, sub_self, zero_sub]
      have h2 : B j - (-(rootStringLen (valMatrix (bicharMatrix χ B)) k j : ℤ)) • B k =
          B j + (rootStringLen (valMatrix (bicharMatrix χ B)) k j : ℤ) • B k := by
        rw [neg_smul, sub_neg_eq_add]
      rw [h1, h2, χ.map_neg_left, χ.map_add_right, χ.map_zsmul_right, zpow_natCast, mul_comm]
  · by_cases hji : j = i
    · subst hji
      have hik : j ≠ k := Ne.symm hki
      rw [reflMatrix_self_right_of_ne _ hik]
      change (χ (B j) (B j) ^ rootStringLen (valMatrix (bicharMatrix χ B)) j k *
        χ (B k) (B j))⁻¹ = χ (reflectBasis χ B j k) (reflectBasis χ B j j)
      simp only [reflectBasis, braidedCartanInt_self, braidedCartanInt_of_ne _ hik]
      have h1 : B j - (2 : ℤ) • B j = -B j := by
        rw [two_zsmul, sub_add_eq_sub_sub, sub_self, zero_sub]
      have h2 : B k - (-(rootStringLen (valMatrix (bicharMatrix χ B)) j k : ℤ)) • B j =
          B k + (rootStringLen (valMatrix (bicharMatrix χ B)) j k : ℤ) • B j := by
        rw [neg_smul, sub_neg_eq_add]
      rw [h1, h2, χ.map_neg_right, χ.map_add_left, χ.map_zsmul_left, zpow_natCast, mul_comm]
    · have hik : i ≠ k := Ne.symm hki
      have hij : i ≠ j := Ne.symm hji
      rw [reflMatrix_of_ne_ne _ hik hij]
      set mk := rootStringLen (valMatrix (bicharMatrix χ B)) i k
      set mj := rootStringLen (valMatrix (bicharMatrix χ B)) i j
      change (χ (B i) (B i) ^ mj * χ (B i) (B j)) ^ mk *
        (χ (B k) (B i) ^ mj * χ (B k) (B j)) =
        χ (reflectBasis χ B i k) (reflectBasis χ B i j)
      simp only [reflectBasis, braidedCartanInt_of_ne _ hik, braidedCartanInt_of_ne _ hij]
      change (χ (B i) (B i) ^ mj * χ (B i) (B j)) ^ mk *
        (χ (B k) (B i) ^ mj * χ (B k) (B j)) =
        χ (B k - (-(mk : ℤ)) • B i) (B j - (-(mj : ℤ)) • B i)
      have hk : B k - (-(mk : ℤ)) • B i = B k + mk • B i := by
        rw [neg_smul, sub_neg_eq_add, natCast_zsmul]
      have hj : B j - (-(mj : ℤ)) • B i = B j + mj • B i := by
        rw [neg_smul, sub_neg_eq_add, natCast_zsmul]
      rw [hk, hj, χ.map_add_left, χ.map_add_right, χ.map_add_right,
        χ.map_nsmul_left, χ.map_nsmul_left, χ.map_nsmul_right, χ.map_nsmul_right,
        mul_pow, ← pow_mul, mul_comm mj mk, pow_mul]
      exact Units.ext (by simp only [Units.val_mul]; ring)

private lemma evalBasis_reflectVec {I L K : Type*} [AddCommGroup L] [Field K]
    (χ : LatticeBicharacter L Kˣ) (B : I → L) (i : I) (v : I →₀ ℤ) :
    Finsupp.linearCombination ℤ B
        (reflectVec i (braidedCartanMatrix (valMatrix (bicharMatrix χ B)) i) v) =
      Finsupp.linearCombination ℤ (reflectBasis χ B i) v := by
  have hrow : ∀ j, braidedCartanMatrix (valMatrix (bicharMatrix χ B)) i j =
      braidedCartanInt (valMatrix (bicharMatrix χ B)) i j := fun _ ↦ rfl
  simp only [reflectVec, map_sub, map_smul, Finsupp.linearCombination_single, one_smul]
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, reflectBasis]
  rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [smul_sub, hrow a, mul_smul]

private noncomputable def reflectBasisWord {I L K : Type*} [AddCommGroup L] [Field K]
    (χ : LatticeBicharacter L Kˣ) : (I → L) → List I → (I → L)
  | B, [] => B
  | B, i :: w => reflectBasisWord χ (reflectBasis χ B i) w

private lemma reflMatrixWord_bicharMatrix {I L K : Type*} [AddCommGroup L] [Field K]
    (χ : LatticeBicharacter L Kˣ) (B : I → L) (w : List I) :
    reflMatrixWord (bicharMatrix χ B) w = bicharMatrix χ (reflectBasisWord χ B w) := by
  induction w generalizing B with
  | nil => rfl
  | cons i w ih =>
    simp only [reflMatrixWord_cons, reflectBasisWord, reflMatrix_bicharMatrix]
    exact ih _

private lemma evalBasis_reflectVecWord {I L K : Type*} [AddCommGroup L] [Field K]
    (χ : LatticeBicharacter L Kˣ) (B : I → L) (w : List I) (v : I →₀ ℤ) :
    Finsupp.linearCombination ℤ B (reflectVecWord (bicharMatrix χ B) w v) =
      Finsupp.linearCombination ℤ (reflectBasisWord χ B w) v := by
  induction w generalizing B v with
  | nil => rfl
  | cons i w ih =>
    simp only [reflectVecWord_cons, reflectBasisWord]
    rw [evalBasis_reflectVec, reflMatrix_bicharMatrix]
    exact ih _ _

/-- **Bicharacter-Lattice Arithmeticity Criterion**: if `B₀ : I → L` is `ℤ`-linearly independent
and belongs to a reflection-closed family `P` of admissible, non-unit-diagonal tuples contained in
a finite ambient set `Φ ⊆ L`, then `bicharMatrix χ B₀` is an arithmetic diagonal braiding. -/
theorem isArithmeticBraiding_bicharMatrix {I L K : Type*} [AddCommGroup L] [Field K]
    (χ : LatticeBicharacter L Kˣ) (Φ : Set L) (hΦ : Φ.Finite)
    (P : (I → L) → Prop) (B₀ : I → L)
    (hB₀ : P B₀)
    (hinj : Function.Injective (Finsupp.linearCombination ℤ B₀))
    (hmem : ∀ B, P B → ∀ i, B i ∈ Φ)
    (hdiag : ∀ B, P B → ∀ i, χ (B i) (B i) ≠ 1)
    (hadm : ∀ B, P B → ∀ i j, IsAdmissibleAt (valMatrix (bicharMatrix χ B)) i j)
    (hstep : ∀ B, P B → ∀ i, P (reflectBasis χ B i)) :
    IsArithmeticBraiding (bicharMatrix χ B₀) := by
  have hword : ∀ w : List I, P (reflectBasisWord χ B₀ w) := by
    intro w
    suffices ∀ B, P B → P (reflectBasisWord χ B w) from this B₀ hB₀
    induction w with
    | nil => intro B hB; exact hB
    | cons i w ih => intro B hB; exact ih _ (hstep B hB i)
  rw [isArithmeticBraiding_iff]
  refine ⟨fun w i j ↦ ?_, fun w i ↦ ?_, ?_⟩
  · rw [reflMatrixWord_bicharMatrix]
    exact hadm _ (hword w) i j
  · rw [reflMatrixWord_bicharMatrix]
    exact hdiag _ (hword w) i
  · refine (hΦ.preimage hinj.injOn).subset ?_
    intro v hv
    rcases mem_weylRealRoots_iff.mp hv with ⟨w, j, rfl⟩
    change Finsupp.linearCombination ℤ B₀
      (reflectVecWord (bicharMatrix χ B₀) w (Finsupp.single j 1)) ∈ Φ
    rw [evalBasis_reflectVecWord, Finsupp.linearCombination_single, one_smul]
    exact hmem _ (hword w) j

/-- Basis reflection `reflectBasis` is equivariant under index permutations `σ : I ≃ I`. -/
theorem reflectBasis_comp_equiv {I L K : Type*} [AddCommGroup L] [Field K]
    (χ : LatticeBicharacter L Kˣ) (B : I → L) (σ : I ≃ I) (i : I) :
    reflectBasis χ (B ∘ σ) i = reflectBasis χ B (σ i) ∘ σ := by
  funext j
  simp only [reflectBasis, Function.comp_apply]
  have hcart : braidedCartanInt (valMatrix (bicharMatrix χ (B ∘ σ))) i j =
      braidedCartanInt (valMatrix (bicharMatrix χ B)) (σ i) (σ j) := by
    by_cases hij : i = j
    · subst hij; simp [braidedCartanInt_self]
    · have hσ : σ i ≠ σ j := fun h ↦ hij (σ.injective h)
      rw [braidedCartanInt_of_ne _ hij, braidedCartanInt_of_ne _ hσ]
      congr 2
      have hsf : ∀ m : ℕ, serreFactor (valMatrix (bicharMatrix χ (B ∘ σ))) i j m =
          serreFactor (valMatrix (bicharMatrix χ B)) (σ i) (σ j) m := by
        intro m
        simp [serreFactor_def, mutualBraiding_def, valMatrix_apply, bicharMatrix]
      simp only [rootStringLen]
      by_cases hex : ∃ m, serreFactor (valMatrix (bicharMatrix χ B)) (σ i) (σ j) m = 0
      · have hex' : ∃ m, serreFactor (valMatrix (bicharMatrix χ (B ∘ σ))) i j m = 0 := by
          simpa [hsf] using hex
        rw [dite_eq_left ⟨hij, hex'⟩, dite_eq_left ⟨hσ, hex⟩]
        classical
        exact le_antisymm
          (Nat.find_min' _ (by rw [hsf]; exact Nat.find_spec hex))
          (Nat.find_min' _ (by rw [← hsf]; exact Nat.find_spec hex'))
      · have hex' : ¬ ∃ m, serreFactor (valMatrix (bicharMatrix χ (B ∘ σ))) i j m = 0 := by
          simpa [hsf] using hex
        rw [dite_eq_right (fun h ↦ hex' h.2), dite_eq_right (fun h ↦ hex h.2)]
  rw [hcart]

/-! ### 2. Serre-factor Cartan integer criteria -/

private lemma serreFactor_valMatrix_iff {I K : Type*} [Field K] {q : Matrix I I Kˣ}
    {i j : I} (hdi : q i i ≠ 1) (m : ℕ) :
    serreFactor (valMatrix q) i j m = 0 ↔
      q i i ^ (m + 1) = 1 ∨ q i i ^ m * mutualBraiding q i j = 1 := by
  have hdi_val : valMatrix q i i ≠ 1 := fun h ↦ hdi (Units.ext h)
  rw [serreFactor_eq_zero_iff_pow_or_mul hdi_val m]
  simp only [valMatrix_apply, mutualBraiding_valMatrix]
  constructor
  · rintro (h | h)
    · exact Or.inl (Units.ext (by simpa using h))
    · exact Or.inr (Units.ext (by simpa using h))
  · rintro (h | h)
    · exact Or.inl (by simpa using congrArg Units.val h)
    · exact Or.inr (by simpa using congrArg Units.val h)

/-- When `i ≠ j`, `q i i ≠ 1`, and `mutualBraiding q i j = 1`, `valMatrix q` is admissible at
`(i, j)` with Cartan integer `0`. -/
theorem cartan_zero_of_edge_one {I K : Type*} [Field K] {q : Matrix I I Kˣ}
    {i j : I} (hij : i ≠ j) (hdi : q i i ≠ 1) (he : mutualBraiding q i j = 1) :
    IsAdmissibleAt (valMatrix q) i j ∧ braidedCartanInt (valMatrix q) i j = 0 := by
  have h0 : serreFactor (valMatrix q) i j 0 = 0 :=
    (serreFactor_valMatrix_iff hdi 0).mpr (Or.inr (by simpa using he))
  exact isAdmissibleAt_and_braidedCartanInt_of_serreFactor hij h0 (fun s hs ↦ by omega)

/-- When `i ≠ j`, `q i i ≠ 1`, `mutualBraiding q i j ≠ 1`, and `q i i * mutualBraiding q i j = 1`,
`valMatrix q` is admissible at `(i, j)` with Cartan integer `-1`. -/
theorem cartan_neg_one_of_mul_eq_one {I K : Type*} [Field K] {q : Matrix I I Kˣ}
    {i j : I} (hij : i ≠ j) (hdi : q i i ≠ 1) (he : mutualBraiding q i j ≠ 1)
    (hmul : q i i * mutualBraiding q i j = 1) :
    IsAdmissibleAt (valMatrix q) i j ∧ braidedCartanInt (valMatrix q) i j = -1 := by
  have h0 : serreFactor (valMatrix q) i j 0 ≠ 0 := by
    rw [ne_eq, serreFactor_valMatrix_iff (j := j) hdi 0]
    simpa using ⟨hdi, he⟩
  have h1 : serreFactor (valMatrix q) i j 1 = 0 :=
    (serreFactor_valMatrix_iff hdi 1).mpr (Or.inr (by simpa using hmul))
  exact isAdmissibleAt_and_braidedCartanInt_of_serreFactor hij h1 fun s hs ↦ by
    have hs0 : s = 0 := Nat.lt_one_iff.mp hs
    subst hs0; exact h0

/-- When `i ≠ j`, `q i i ≠ 1`, `mutualBraiding q i j ≠ 1`, and `q i i ^ 2 = 1`, `valMatrix q` is
admissible at `(i, j)` with Cartan integer `-1`. -/
theorem cartan_neg_one_of_sq_eq_one {I K : Type*} [Field K] {q : Matrix I I Kˣ}
    {i j : I} (hij : i ≠ j) (hdi : q i i ≠ 1) (he : mutualBraiding q i j ≠ 1)
    (hsq : q i i ^ 2 = 1) :
    IsAdmissibleAt (valMatrix q) i j ∧ braidedCartanInt (valMatrix q) i j = -1 := by
  have h0 : serreFactor (valMatrix q) i j 0 ≠ 0 := by
    rw [ne_eq, serreFactor_valMatrix_iff (j := j) hdi 0]
    simpa using ⟨hdi, he⟩
  have h1 : serreFactor (valMatrix q) i j 1 = 0 :=
    (serreFactor_valMatrix_iff hdi 1).mpr (Or.inl hsq)
  exact isAdmissibleAt_and_braidedCartanInt_of_serreFactor hij h1 fun s hs ↦ by
    have hs0 : s = 0 := Nat.lt_one_iff.mp hs
    subst hs0; exact h0

/-- Minimal vanishing at `m = 2` (`q i i ^ 3 = 1` or `q i i ^ 2 * mutualBraiding q i j = 1`) yields
admissibility with Cartan integer `-2`. -/
theorem cartan_neg_two_of_sq_mul_or_cube {I K : Type*} [Field K] {q : Matrix I I Kˣ}
    {i j : I} (hij : i ≠ j) (hdi : q i i ≠ 1) (hdi2 : q i i ^ 2 ≠ 1)
    (he : mutualBraiding q i j ≠ 1) (hdie : q i i * mutualBraiding q i j ≠ 1)
    (h2 : q i i ^ 3 = 1 ∨ q i i ^ 2 * mutualBraiding q i j = 1) :
    IsAdmissibleAt (valMatrix q) i j ∧ braidedCartanInt (valMatrix q) i j = -2 := by
  have h0 : serreFactor (valMatrix q) i j 0 ≠ 0 := by
    rw [ne_eq, serreFactor_valMatrix_iff (j := j) hdi 0]
    simpa using ⟨hdi, he⟩
  have h1 : serreFactor (valMatrix q) i j 1 ≠ 0 := by
    rw [ne_eq, serreFactor_valMatrix_iff (j := j) hdi 1]
    simpa using ⟨hdi2, hdie⟩
  have h2' : serreFactor (valMatrix q) i j 2 = 0 :=
    (serreFactor_valMatrix_iff hdi 2).mpr h2
  exact isAdmissibleAt_and_braidedCartanInt_of_serreFactor hij h2' fun s hs ↦ by
    interval_cases s
    · exact h0
    · exact h1

private lemma mutualBraiding_bicharMatrix {I L K : Type*} [AddCommGroup L] [Field K]
    (χ : LatticeBicharacter L Kˣ) (B : I → L) (i j : I) :
    mutualBraiding (bicharMatrix χ B) i j = χ (B i) (B j) * χ (B j) (B i) := rfl

private def coordBox (N : ℕ) : Set (Fin N → ℤ) :=
  Set.pi Set.univ fun _ ↦ ({-2, -1, 0, 1, 2} : Set ℤ)

private lemma coordBox_finite (N : ℕ) : (coordBox N).Finite :=
  Set.Finite.pi fun _ ↦ by simp

private lemma mem_coordBox_of_abs_le_two {N : ℕ} {v : Fin N → ℤ}
    (hv : ∀ a : Fin N, -2 ≤ v a ∧ v a ≤ 2) : v ∈ coordBox N := by
  intro a _
  have ⟨h1, h2⟩ := hv a
  change v a = -2 ∨ v a = -1 ∨ v a = 0 ∨ v a = 1 ∨ v a = 2
  omega

private def stdVec {N : ℕ} (a : Fin N) : Fin N → ℤ :=
  fun k ↦ if k = a then 1 else 0

@[simp]
private lemma stdVec_apply {N : ℕ} (a k : Fin N) :
    stdVec a k = if k = a then 1 else 0 := rfl

private lemma neg_one_ne_one_units {K : Type*} [Field K] [CharZero K] :
    (-1 : Kˣ) ≠ 1 := by
  intro h
  have hval : (-1 : K) = 1 := congrArg Units.val h
  have h2 : (2 : K) = 0 := by linear_combination -hval
  exact two_ne_zero h2

end BicharacterCriterion

/-! ### 3. Type $A_m$ / $A(k, l)$ simple chains -/

section TypeA

private def typeADiag {K : Type*} [CommRing K] {N : ℕ} (q : Kˣ) (s : Fin N → Bool)
    (a : Fin N) : Kˣ :=
  if s a then -1 else q

private def typeAMat {K : Type*} [CommRing K] {N : ℕ} (q : Kˣ) (s : Fin N → Bool)
    (a b : Fin N) : Kˣ :=
  if a < b then q else if b < a then 1 else typeADiag q s a

private def typeABichar {K : Type*} [CommRing K] {N : ℕ} (q : Kˣ) (s : Fin N → Bool) :
    LatticeBicharacter (Fin N → ℤ) Kˣ where
  toFun x y := ∏ a : Fin N, ∏ b : Fin N, typeAMat q s a b ^ (x a * y b)
  map_add_left' x y z := by
    simp only [Pi.add_apply, add_mul, zpow_add, Finset.prod_mul_distrib]
  map_add_right' x y z := by
    simp only [Pi.add_apply, mul_add, zpow_add, Finset.prod_mul_distrib]

private lemma typeABichar_stdVec {K : Type*} [CommRing K] {N : ℕ} (q : Kˣ) (s : Fin N → Bool)
    (a b : Fin N) : typeABichar q s (stdVec a) (stdVec b) = typeAMat q s a b := by
  simp only [typeABichar, stdVec]
  rw [Finset.prod_eq_single a]
  · rw [Finset.prod_eq_single b]
    · simp
    · intro c _ hcb; simp [hcb]
    · intro hb; exact absurd (Finset.mem_univ b) hb
  · intro c _ hca
    refine Finset.prod_eq_one fun d _ ↦ ?_
    simp [hca]
  · intro ha; exact absurd (Finset.mem_univ a) ha

private lemma typeAMat_symm_of_ne {K : Type*} [CommRing K] {N : ℕ} (q : Kˣ) (s : Fin N → Bool)
    {a b : Fin N} (hab : a ≠ b) :
    typeAMat q s a b * typeAMat q s b a = q := by
  rcases lt_or_gt_of_ne hab with h | h
  · simp [typeAMat, h, not_lt.mpr h.le]
  · simp [typeAMat, h, not_lt.mpr h.le]

private lemma typeABichar_diff_self {K : Type*} [CommRing K] {N : ℕ} (q : Kˣ) (s : Fin N → Bool)
    {a b : Fin N} (hab : a ≠ b) :
    typeABichar q s (stdVec a - stdVec b) (stdVec a - stdVec b) =
      typeADiag q s a * typeADiag q s b * q⁻¹ := by
  set χ := typeABichar q s
  rw [χ.map_sub_left, χ.map_sub_right, χ.map_sub_right]
  have haa : χ (stdVec a) (stdVec a) = typeADiag q s a := by
    rw [typeABichar_stdVec]; simp [typeAMat]
  have hbb : χ (stdVec b) (stdVec b) = typeADiag q s b := by
    rw [typeABichar_stdVec]; simp [typeAMat]
  have hmul : χ (stdVec a) (stdVec b) * χ (stdVec b) (stdVec a) = q := by
    rw [typeABichar_stdVec, typeABichar_stdVec, typeAMat_symm_of_ne q s hab]
  rw [haa, hbb, mul_inv, inv_inv]
  calc typeADiag q s a * (χ (stdVec a) (stdVec b))⁻¹ *
        ((χ (stdVec b) (stdVec a))⁻¹ * typeADiag q s b)
      = typeADiag q s a * typeADiag q s b *
        (χ (stdVec a) (stdVec b) * χ (stdVec b) (stdVec a))⁻¹ := by
          rw [mul_inv]; ac_rfl
    _ = typeADiag q s a * typeADiag q s b * q⁻¹ := by rw [hmul]

private lemma typeABichar_symm_stdVec_of_ne {K : Type*} [CommRing K] {N : ℕ}
    (q : Kˣ) (s : Fin N → Bool) {a b : Fin N} (hab : a ≠ b) :
    typeABichar q s (stdVec a) (stdVec b) * typeABichar q s (stdVec b) (stdVec a) = q := by
  rw [typeABichar_stdVec, typeABichar_stdVec, typeAMat_symm_of_ne q s hab]

private lemma typeABichar_symm_diff_disjoint {K : Type*} [CommRing K] {N : ℕ}
    (q : Kˣ) (s : Fin N → Bool) {a b c d : Fin N}
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    typeABichar q s (stdVec a - stdVec b) (stdVec c - stdVec d) *
      typeABichar q s (stdVec c - stdVec d) (stdVec a - stdVec b) = 1 := by
  set χ := typeABichar q s
  rw [χ.map_sub_left, χ.map_sub_right, χ.map_sub_right,
    χ.map_sub_left, χ.map_sub_right, χ.map_sub_right]
  have h1 := typeABichar_symm_stdVec_of_ne q s hac
  have h2 := typeABichar_symm_stdVec_of_ne q s had
  have h3 := typeABichar_symm_stdVec_of_ne q s hbc
  have h4 := typeABichar_symm_stdVec_of_ne q s hbd
  have hcomb :
      (χ (stdVec a) (stdVec c) * (χ (stdVec a) (stdVec d))⁻¹ *
        (χ (stdVec b) (stdVec c) * (χ (stdVec b) (stdVec d))⁻¹)⁻¹) *
      (χ (stdVec c) (stdVec a) * (χ (stdVec c) (stdVec b))⁻¹ *
        (χ (stdVec d) (stdVec a) * (χ (stdVec d) (stdVec b))⁻¹)⁻¹) =
      (χ (stdVec a) (stdVec c) * χ (stdVec c) (stdVec a)) *
      (χ (stdVec b) (stdVec d) * χ (stdVec d) (stdVec b)) *
      (χ (stdVec a) (stdVec d) * χ (stdVec d) (stdVec a))⁻¹ *
      (χ (stdVec b) (stdVec c) * χ (stdVec c) (stdVec b))⁻¹ := by
    simp only [mul_inv, inv_inv]
    exact Units.ext (by simp only [Units.val_mul]; ring)
  rw [hcomb, h1, h2, h3, h4]
  simp

private lemma typeABichar_symm_diff_adj {K : Type*} [CommRing K] {N : ℕ}
    (q : Kˣ) (s : Fin N → Bool) {a b c : Fin N}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    typeABichar q s (stdVec a - stdVec b) (stdVec b - stdVec c) *
      typeABichar q s (stdVec b - stdVec c) (stdVec a - stdVec b) =
      q * (typeADiag q s b ^ 2)⁻¹ := by
  set χ := typeABichar q s
  rw [χ.map_sub_left, χ.map_sub_right, χ.map_sub_right,
    χ.map_sub_left, χ.map_sub_right, χ.map_sub_right]
  have h1 := typeABichar_symm_stdVec_of_ne q s hab
  have h2 := typeABichar_symm_stdVec_of_ne q s hbc
  have h3 := typeABichar_symm_stdVec_of_ne q s hac
  have hbb : χ (stdVec b) (stdVec b) = typeADiag q s b := by
    rw [typeABichar_stdVec]; simp [typeAMat]
  have hcomb :
      (χ (stdVec a) (stdVec b) * (χ (stdVec a) (stdVec c))⁻¹ *
        (χ (stdVec b) (stdVec b) * (χ (stdVec b) (stdVec c))⁻¹)⁻¹) *
      (χ (stdVec b) (stdVec a) * (χ (stdVec b) (stdVec b))⁻¹ *
        (χ (stdVec c) (stdVec a) * (χ (stdVec c) (stdVec b))⁻¹)⁻¹) =
      (χ (stdVec a) (stdVec b) * χ (stdVec b) (stdVec a)) *
      (χ (stdVec b) (stdVec c) * χ (stdVec c) (stdVec b)) *
      (χ (stdVec a) (stdVec c) * χ (stdVec c) (stdVec a))⁻¹ *
      (χ (stdVec b) (stdVec b) ^ 2)⁻¹ := by
    simp only [mul_inv, inv_inv, sq]
    exact Units.ext (by simp only [Units.val_mul]; ring)
  rw [hcomb, h1, h2, h3, hbb]
  simp

private def typeABasis {m : ℕ} (π : Equiv.Perm (Fin (m + 1))) : Fin m → (Fin (m + 1) → ℤ) :=
  fun k ↦ stdVec (π k.castSucc) - stdVec (π k.succ)

private lemma typeADiag_values {K : Type*} [CommRing K] {N : ℕ} (q : Kˣ) (s : Fin N → Bool)
    (a b : Fin N) :
    (s a = false ∧ s b = false → typeADiag q s a * typeADiag q s b * q⁻¹ = q) ∧
    (s a = true ∧ s b = true → typeADiag q s a * typeADiag q s b * q⁻¹ = q⁻¹) ∧
    (s a ≠ s b → typeADiag q s a * typeADiag q s b * q⁻¹ = -1) := by
  refine ⟨fun ⟨ha, hb⟩ ↦ by simp [typeADiag, ha, hb],
    fun ⟨ha, hb⟩ ↦ by simp [typeADiag, ha, hb],
    fun hab ↦ ?_⟩
  cases ha : s a <;> cases hb : s b <;> simp_all [typeADiag]

private lemma typeABichar_edge_val {K : Type*} [CommRing K] {N : ℕ} (q : Kˣ) (s : Fin N → Bool)
    (b : Fin N) :
    q * (typeADiag q s b ^ 2)⁻¹ = if s b then q else q⁻¹ := by
  cases hb : s b <;> simp [typeADiag, hb, sq]

private lemma typeABasis_diag_ne_one {K : Type*} [Field K] [CharZero K] {m : ℕ}
    {q : Kˣ} (hq : q ≠ 1) (s : Fin (m + 1) → Bool) (π : Equiv.Perm (Fin (m + 1))) (i : Fin m) :
    typeABichar q s (typeABasis π i) (typeABasis π i) ≠ 1 := by
  have hne : π i.castSucc ≠ π i.succ := fun h ↦ by
    have := π.injective h
    simp [Fin.ext_iff] at this
  rw [typeABasis, typeABichar_diff_self q s hne]
  have hvals := typeADiag_values q s (π i.castSucc) (π i.succ)
  cases ha : s (π i.castSucc) <;> cases hb : s (π i.succ)
  · rw [hvals.1 ⟨ha, hb⟩]; exact hq
  · rw [hvals.2.2 (by simp [ha, hb])]; exact neg_one_ne_one_units
  · rw [hvals.2.2 (by simp [ha, hb])]; exact neg_one_ne_one_units
  · rw [hvals.2.1 ⟨ha, hb⟩]; exact inv_ne_one.mpr hq

private lemma typeABasis_cartan {K : Type*} [Field K] [CharZero K] {m : ℕ}
    {q : Kˣ} (hq : q ≠ 1) (s : Fin (m + 1) → Bool) (π : Equiv.Perm (Fin (m + 1)))
    (i j : Fin m) (hij : i ≠ j) :
    IsAdmissibleAt (valMatrix (bicharMatrix (typeABichar q s) (typeABasis π))) i j ∧
    braidedCartanInt (valMatrix (bicharMatrix (typeABichar q s) (typeABasis π))) i j =
      if j.val = i.val + 1 ∨ i.val = j.val + 1 then -1 else 0 := by
  have hdi : bicharMatrix (typeABichar q s) (typeABasis π) i i ≠ 1 :=
    typeABasis_diag_ne_one hq s π i
  have hne_i : π i.castSucc ≠ π i.succ := fun h ↦ by
    have := π.injective h; simp [Fin.ext_iff] at this
  have hdi_eq : bicharMatrix (typeABichar q s) (typeABasis π) i i =
      typeADiag q s (π i.castSucc) * typeADiag q s (π i.succ) * q⁻¹ :=
    typeABichar_diff_self q s hne_i
  have hvals := typeADiag_values q s (π i.castSucc) (π i.succ)
  by_cases h1 : j.val = i.val + 1
  · have hcast : j.castSucc = i.succ := Fin.ext h1
    have hne1 : π i.castSucc ≠ π j.succ := fun h ↦ by
      have := congrArg Fin.val (π.injective h); simp at this; omega
    have hne2 : π i.succ ≠ π j.succ := fun h ↦ by
      have := congrArg Fin.val (π.injective h); simp at this; omega
    have hedge : mutualBraiding (bicharMatrix (typeABichar q s) (typeABasis π)) i j =
        if s (π i.succ) then q else q⁻¹ := by
      rw [mutualBraiding_bicharMatrix, typeABasis, typeABasis, hcast,
        typeABichar_symm_diff_adj q s hne_i hne2 hne1, typeABichar_edge_val]
    have hedge_ne : mutualBraiding (bicharMatrix (typeABichar q s) (typeABasis π)) i j ≠ 1 := by
      rw [hedge]; split_ifs <;> [exact hq; exact inv_ne_one.mpr hq]
    simp only [h1, true_or, ↓reduceIte]
    cases ha : s (π i.castSucc) <;> cases hb : s (π i.succ)
    · refine cartan_neg_one_of_mul_eq_one hij hdi hedge_ne ?_
      rw [hdi_eq, hvals.1 ⟨ha, hb⟩, hedge, hb]; simp
    · refine cartan_neg_one_of_sq_eq_one hij hdi hedge_ne ?_
      rw [hdi_eq, hvals.2.2 (by simp [ha, hb])]; simp
    · refine cartan_neg_one_of_sq_eq_one hij hdi hedge_ne ?_
      rw [hdi_eq, hvals.2.2 (by simp [ha, hb])]; simp
    · refine cartan_neg_one_of_mul_eq_one hij hdi hedge_ne ?_
      rw [hdi_eq, hvals.2.1 ⟨ha, hb⟩, hedge, hb]; simp
  · by_cases h2 : i.val = j.val + 1
    · have hcast : i.castSucc = j.succ := Fin.ext h2
      have hne1 : π j.castSucc ≠ π j.succ := fun h ↦ by
        have := congrArg Fin.val (π.injective h); simp at this
      have hne2 : π j.castSucc ≠ π i.succ := fun h ↦ by
        have := congrArg Fin.val (π.injective h); simp at this; omega
      have hedge : mutualBraiding (bicharMatrix (typeABichar q s) (typeABasis π)) i j =
          if s (π i.castSucc) then q else q⁻¹ := by
        rw [mutualBraiding_symm, mutualBraiding_bicharMatrix, typeABasis, typeABasis, hcast,
          typeABichar_symm_diff_adj q s hne1 (by simpa [hcast] using hne_i) hne2,
          typeABichar_edge_val]
      have hedge_ne : mutualBraiding (bicharMatrix (typeABichar q s) (typeABasis π)) i j ≠ 1 := by
        rw [hedge]; split_ifs <;> [exact hq; exact inv_ne_one.mpr hq]
      simp only [h2, or_true, ↓reduceIte]
      cases ha : s (π i.castSucc) <;> cases hb : s (π i.succ)
      · refine cartan_neg_one_of_mul_eq_one hij hdi hedge_ne ?_
        rw [hdi_eq, hvals.1 ⟨ha, hb⟩, hedge, ha]; simp
      · refine cartan_neg_one_of_sq_eq_one hij hdi hedge_ne ?_
        rw [hdi_eq, hvals.2.2 (by simp [ha, hb])]; simp
      · refine cartan_neg_one_of_sq_eq_one hij hdi hedge_ne ?_
        rw [hdi_eq, hvals.2.2 (by simp [ha, hb])]; simp
      · refine cartan_neg_one_of_mul_eq_one hij hdi hedge_ne ?_
        rw [hdi_eq, hvals.2.1 ⟨ha, hb⟩, hedge, ha]; simp
    · simp only [h1, h2, or_self, ↓reduceIte]
      have hne_ij : i.val ≠ j.val := Fin.val_ne_of_ne hij
      refine cartan_zero_of_edge_one hij hdi ?_
      rw [mutualBraiding_bicharMatrix, typeABasis, typeABasis]
      refine typeABichar_symm_diff_disjoint q s ?_ ?_ ?_ ?_ <;>
        (intro h; have := congrArg Fin.val (π.injective h); simp at this; omega)

private lemma typeABasis_reflect {K : Type*} [Field K] [CharZero K] {m : ℕ}
    {q : Kˣ} (hq : q ≠ 1) (s : Fin (m + 1) → Bool) (π : Equiv.Perm (Fin (m + 1))) (i : Fin m) :
    reflectBasis (typeABichar q s) (typeABasis π) i =
      typeABasis (π * Equiv.swap i.castSucc i.succ) := by
  funext j
  simp only [reflectBasis, typeABasis]
  by_cases hji : j = i
  · subst hji
    rw [braidedCartanInt_self, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      Equiv.swap_apply_left, Equiv.swap_apply_right]
    funext a; simp; ring
  · have hij : i ≠ j := Ne.symm hji
    rw [(typeABasis_cartan hq s π i j hij).2]
    have hval_ne : i.val ≠ j.val := Fin.val_ne_of_ne hij
    by_cases h1 : j.val = i.val + 1
    · have hcast : j.castSucc = i.succ := Fin.ext h1
      have hsucc_ne1 : j.succ ≠ i.castSucc := fun h ↦ by
        have := congrArg Fin.val h; simp at this; omega
      have hsucc_ne2 : j.succ ≠ i.succ := fun h ↦ by
        have := congrArg Fin.val h; simp at this; omega
      simp only [h1, true_or, ↓reduceIte, neg_smul, one_smul, sub_neg_eq_add,
        Equiv.Perm.mul_apply, hcast, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne hsucc_ne1 hsucc_ne2]
      funext a; simp
    · by_cases h2 : i.val = j.val + 1
      · have hsucc : j.succ = i.castSucc := Fin.ext h2.symm
        have hcast_ne1 : j.castSucc ≠ i.castSucc := fun h ↦ by
          have := congrArg Fin.val h; simp at this; omega
        have hcast_ne2 : j.castSucc ≠ i.succ := fun h ↦ by
          have := congrArg Fin.val h; simp at this; omega
        simp only [h2, or_true, ↓reduceIte, neg_smul, one_smul, sub_neg_eq_add,
          Equiv.Perm.mul_apply, hsucc, Equiv.swap_apply_left,
          Equiv.swap_apply_of_ne_of_ne hcast_ne1 hcast_ne2]
        funext a; simp
      · have hne1 : j.castSucc ≠ i.castSucc := fun h ↦ by
          have := congrArg Fin.val h; simp at this; omega
        have hne2 : j.castSucc ≠ i.succ := fun h ↦ by
          have := congrArg Fin.val h; simp at this; omega
        have hne3 : j.succ ≠ i.castSucc := fun h ↦ by
          have := congrArg Fin.val h; simp at this; omega
        have hne4 : j.succ ≠ i.succ := fun h ↦ by
          have := congrArg Fin.val h; simp at this; omega
        simp only [h1, h2, or_self, ↓reduceIte, zero_smul, sub_zero,
          Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hne1 hne2,
          Equiv.swap_apply_of_ne_of_ne hne3 hne4]

private lemma typeABasis_id_injective (m : ℕ) :
    Function.Injective (Finsupp.linearCombination ℤ (typeABasis (m := m) 1)) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  have hcoord : ∀ a : Fin (m + 1),
      (∑ k : Fin m, v k * (stdVec k.castSucc a - stdVec k.succ a)) = 0 := by
    intro a
    have ha := congrFun hv a
    simpa [Finsupp.linearCombination_apply, typeABasis, Finsupp.sum_fintype,
      Finset.sum_apply, smul_eq_mul] using ha
  have hzero : ∀ n : ℕ, (hn : n < m) → v ⟨n, hn⟩ = 0 := by
    intro n
    induction n with
    | zero =>
      intro hn
      have h0 := hcoord 0
      rw [Finset.sum_eq_single ⟨0, hn⟩] at h0
      · simpa [stdVec, Fin.ext_iff] using h0
      · intro k _ hk
        have hk0 : k.val ≠ 0 := fun h ↦ hk (Fin.ext h)
        simp [stdVec, Fin.ext_iff, Ne.symm hk0]
      · intro h; exact absurd (Finset.mem_univ _) h
    | succ k ih =>
      intro hkm
      have hkprev : v ⟨k, by omega⟩ = 0 := ih (by omega)
      have ha := hcoord ⟨k + 1, by omega⟩
      have hsum : ∑ j : Fin m, v j * (stdVec j.castSucc ⟨k + 1, by omega⟩ -
          stdVec j.succ ⟨k + 1, by omega⟩) =
          v ⟨k + 1, hkm⟩ - v ⟨k, by omega⟩ := by
        have hsplit : ∀ j : Fin m,
            v j * (stdVec j.castSucc ⟨k + 1, by omega⟩ -
              stdVec j.succ ⟨k + 1, by omega⟩) =
            (if j = ⟨k + 1, hkm⟩ then v j else 0) - (if j = ⟨k, by omega⟩ then v j else 0) := by
          intro j
          by_cases hj1 : j = ⟨k + 1, hkm⟩
          · subst hj1
            have hj2 : (⟨k + 1, hkm⟩ : Fin m) ≠ ⟨k, by omega⟩ := by simp [Fin.ext_iff]
            simp [hj2, stdVec, Fin.ext_iff]
          · by_cases hj2 : j = ⟨k, by omega⟩
            · subst hj2
              simp [hj1, stdVec, Fin.ext_iff]
            · have h1 : j.val ≠ k + 1 := fun h ↦ hj1 (Fin.ext h)
              have h2 : j.val + 1 ≠ k + 1 := fun h ↦ hj2 (Fin.ext (by dsimp; omega))
              have h3 : k ≠ j.val := fun h ↦ h2 (by omega)
              simp [hj1, hj2, stdVec, Fin.ext_iff, Ne.symm h1, h3]
        simp_rw [hsplit]
        simp [Finset.sum_sub_distrib]
      rw [hsum, hkprev, sub_zero] at ha
      exact ha
  ext k
  exact hzero k.val k.isLt

/-- Every Heckenberger simple chain `simpleChainGDD m q S` (`q ≠ 1`) over a characteristic-zero
field is arithmetic under standard Lean axioms. -/
theorem isArithmetic_simpleChainGDD {K : Type*} [Field K] [CharZero K] {m : ℕ}
    {q : Kˣ} (hq : q ≠ 1) (S : Finset (Fin m)) :
    (simpleChainGDD m q S).IsArithmetic := by
  classical
  let s : Fin (m + 1) → Bool := fun a ↦
    if ha : a.val < m then decide ((⟨a.val, ha⟩ : Fin m) ∈ S) else false
  let χ := typeABichar q s
  have harith : IsArithmeticBraiding (bicharMatrix χ (typeABasis (m := m) 1)) := by
    refine isArithmeticBraiding_bicharMatrix χ (coordBox (m + 1)) (coordBox_finite (m + 1))
      (fun B ↦ ∃ π : Equiv.Perm (Fin (m + 1)), B = typeABasis π)
      (typeABasis 1) ⟨1, rfl⟩ (typeABasis_id_injective m) ?_ ?_ ?_ ?_
    · rintro _ ⟨π, rfl⟩ i
      refine mem_coordBox_of_abs_le_two fun a ↦ ?_
      simp only [typeABasis, Pi.sub_apply, stdVec_apply]
      split_ifs <;> omega
    · rintro _ ⟨π, rfl⟩ i
      exact typeABasis_diag_ne_one hq s π i
    · rintro _ ⟨π, rfl⟩ i j
      by_cases hij : i = j
      · subst hij; exact isAdmissibleAt_self _ _
      · exact (typeABasis_cartan hq s π i j hij).1
    · rintro _ ⟨π, rfl⟩ i
      exact ⟨π * Equiv.swap i.castSucc i.succ, typeABasis_reflect hq s π i⟩
  have hdiag : ofBraiding (bicharMatrix χ (typeABasis (m := m) 1)) = simpleChainGDD m q S := by
    refine GeneralizedDynkinDiagram.ext (funext fun k ↦ ?_) (funext₂ fun i j ↦ ?_)
    · simp only [ofBraiding_vertexLabel, bicharMatrix, Matrix.of_apply]
      have hne : k.castSucc ≠ k.succ := by simp [Fin.ext_iff]
      rw [typeABasis, Equiv.Perm.one_apply, Equiv.Perm.one_apply, typeABichar_diff_self q s hne]
      have hvals := typeADiag_values q s k.castSucc k.succ
      by_cases hk : k.val + 1 < m
      · rw [simpleChainGDD_vertexLabel_of_lt q S hk]
        have hs1 : s k.castSucc = decide (k ∈ S) := by simp [s, k.isLt]
        have hs2 : s k.succ = decide ((⟨k.val + 1, hk⟩ : Fin m) ∈ S) := by simp [s, hk]
        by_cases h1 : k ∈ S <;> by_cases h2 : (⟨k.val + 1, hk⟩ : Fin m) ∈ S
        · simp [h1, h2, hvals.2.1 ⟨by simpa [h1] using hs1, by simpa [h2] using hs2⟩]
        · have hne_s : s k.castSucc ≠ s k.succ := by simp [hs1, hs2, h1, h2]
          rw [hvals.2.2 hne_s]
          by_cases hqq : q = q⁻¹
          · have hqm1 : q = -1 := by
              have hmul : q * q = 1 := by simpa [eq_inv_iff_mul_eq_one] using hqq
              have hsq : (q : K) ^ 2 = 1 := by simpa [sq] using congrArg Units.val hmul
              rcases sq_eq_one_iff.mp hsq with h1' | hm1
              · exact absurd (Units.ext h1') hq
              · exact Units.ext hm1
            simp [h1, h2, hqm1]
          · simp [h1, h2, hqq]
        · have hne_s : s k.castSucc ≠ s k.succ := by simp [hs1, hs2, h1, h2]
          rw [hvals.2.2 hne_s]
          by_cases hqq : q⁻¹ = q
          · have hqm1 : q = -1 := by
              have hmul : q * q = 1 := by simpa [eq_inv_iff_mul_eq_one] using hqq.symm
              have hsq : (q : K) ^ 2 = 1 := by simpa [sq] using congrArg Units.val hmul
              rcases sq_eq_one_iff.mp hsq with h1' | hm1
              · exact absurd (Units.ext h1') hq
              · exact Units.ext hm1
            simp [h1, h2, hqm1]
          · simp [h1, h2, hqq]
        · simp [h1, h2, hvals.1 ⟨by simpa [h1] using hs1, by simpa [h2] using hs2⟩]
      · rw [simpleChainGDD_vertexLabel_of_not_lt q S hk]
        have hs1 : s k.castSucc = decide (k ∈ S) := by simp [s, k.isLt]
        have hs2 : s k.succ = false := by simp [s, hk]
        by_cases h1 : k ∈ S
        · simp [h1, hvals.2.2 (by simp [hs1, hs2, h1])]
        · simp [h1, hvals.1 ⟨by simpa [h1] using hs1, hs2⟩]
    · by_cases hij : i = j
      · subst hij; simp
      · rw [ofBraiding_edgeLabel_of_ne _ hij]
        by_cases h1 : j.val = i.val + 1
        · rw [simpleChainGDD_edgeLabel_succ q S h1]
          have hcast : j.castSucc = i.succ := Fin.ext h1
          have hne1 : i.castSucc ≠ i.succ := by simp [Fin.ext_iff]
          have hne2 : i.succ ≠ j.succ := by simp [Fin.ext_iff]; omega
          have hne3 : i.castSucc ≠ j.succ := by simp [Fin.ext_iff]; omega
          rw [mutualBraiding_bicharMatrix, typeABasis, typeABasis]
          simp only [Equiv.Perm.one_apply, hcast]
          rw [typeABichar_symm_diff_adj q s hne1 hne2 hne3, typeABichar_edge_val]
          have hsj : s i.succ = decide (j ∈ S) := by
            have hlt : i.succ.val < m := by simp; omega
            have heq : (⟨i.succ.val, hlt⟩ : Fin m) = j := Fin.ext (by simp; omega)
            simp only [s, hlt, ↓reduceDIte, heq]
          rw [hsj]; by_cases hj : j ∈ S <;> simp [hj]
        · by_cases h2 : i.val = j.val + 1
          · rw [(simpleChainGDD m q S).edgeLabel_symm, simpleChainGDD_edgeLabel_succ q S h2]
            have hcast : i.castSucc = j.succ := Fin.ext h2
            have hne1 : j.castSucc ≠ j.succ := by simp [Fin.ext_iff]
            have hne2 : j.succ ≠ i.succ := by simp [Fin.ext_iff]; omega
            have hne3 : j.castSucc ≠ i.succ := by simp [Fin.ext_iff]; omega
            rw [mutualBraiding_symm, mutualBraiding_bicharMatrix, typeABasis, typeABasis]
            simp only [Equiv.Perm.one_apply, hcast]
            rw [typeABichar_symm_diff_adj q s hne1 hne2 hne3, typeABichar_edge_val]
            have hsi : s j.succ = decide (i ∈ S) := by
              have hlt : j.succ.val < m := by simp; omega
              have heq : (⟨j.succ.val, hlt⟩ : Fin m) = i := Fin.ext (by simp; omega)
              simp only [s, hlt, ↓reduceDIte, heq]
            rw [hsi]; by_cases hi : i ∈ S <;> simp [hi]
          · rw [simpleChainGDD_edgeLabel_of_not_adj q S h1 h2]
            have hne_ij : i.val ≠ j.val := Fin.val_ne_of_ne hij
            rw [mutualBraiding_bicharMatrix, typeABasis, typeABasis]
            simp only [Equiv.Perm.one_apply]
            refine typeABichar_symm_diff_disjoint q s ?_ ?_ ?_ ?_ <;>
              (simp [Fin.ext_iff]; omega)
  exact hdiag ▸ (isArithmetic_ofBraiding_iff _).mpr harith

end TypeA

end PaperLib.NicholsAlgebra
