/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.DiophantineApproximation.EssMinkowskiTwo
public import PaperLib.NumberTheory.DiophantineApproximation.EssVectorBalance

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.Algebra.Order.BigOperators.GroupWithZero.Finset
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic

/-!
# General `n`-dimensional Roy–Thunder theorem

This module proves coordinate-change invariance of twisted heights, determinants, and absolute
successive infima, and establishes the general `n`-dimensional Roy–Thunder product upper bound
by induction on `n` using the `n = 2` theorem (`EssMinkowskiTwo`) and a 2-plane lifting argument:

1. `twistedDelta_mulMatrix`, `twistedHeight_mulMatrix`, `absSuccessiveInf_mulMatrix`:
   invariance under right-multiplication of the form matrices by an invertible matrix `P`.
2. `prod_absSuccessiveInf_le_sixteen_pow` and `prod_absSuccessiveInf_le`:
   `∏ j : Fin n, absSuccessiveInf L c Q (j.1 + 1) ≤ 16 ^ (n * (n - 1) / 2) * twistedDelta L c Q`
   and hence `≤ 32 ^ (n ^ 2) * twistedDelta L c Q`.
3. `exists_extension_basis_prod_twistedHeight_le`:
   simultaneous realization over a finite extension `E / K` of an `E`-basis whose heights are within
   `1 + ε` of the absolute successive infima and whose height product satisfies the Roy–Thunder
   upper bound.
-/

public noncomputable section

open Finset Function IsDedekindDomain Matrix Module NumberField
open TauCeti TauCeti.GlobalNumberFields

namespace TauCeti

/-! ### Coordinate-Change Invariance -/

section CoordinateChange

variable {K : Type*} [Field K] [NumberField K]

omit [NumberField K] in
private theorem mulMatrix_eq_vecMul {n : ℕ} (L : Place K → Fin n → Fin n → K)
    (P : Matrix (Fin n) (Fin n) K) :
    (fun v i j ↦ (Matrix.of (L v) * P) i j) = (fun v i ↦ L v i ᵥ* P) := by
  ext v i j
  simp [Matrix.mul_apply, vecMul, dotProduct]

/-- Local twisted height under a common linear change of coordinates `P`. -/
theorem twistedLocalHeight_mulMatrix {n : ℕ} (L : Place K → Fin n → Fin n → K)
    (c : Place K → Fin n → ℝ) (Q : ℝ) (P : Matrix (Fin n) (Fin n) K)
    (v : Place K) (z : Fin n → K) :
    twistedLocalHeight (fun w i j ↦ (Matrix.of (L w) * P) i j) c Q v z =
      twistedLocalHeight L c Q v (P *ᵥ z) := by
  rw [mulMatrix_eq_vecMul, twistedLocalHeight_vecMul]

/-- Twisted height under an invertible coordinate change `P`. -/
theorem twistedHeight_mulMatrix {n : ℕ} (L : Place K → Fin n → Fin n → K)
    (c : Place K → Fin n → ℝ) (Q : ℝ) {P : Matrix (Fin n) (Fin n) K} (hP : IsUnit P)
    (z : Fin n → K) :
    twistedHeight (fun v i j ↦ (Matrix.of (L v) * P) i j) c Q z =
      twistedHeight L c Q (P *ᵥ z) := by
  rw [mulMatrix_eq_vecMul, twistedHeight_vecMul hP]

/-- Determinant-weight normalization `twistedDelta` is invariant under an invertible coordinate
change `P`. -/
theorem twistedDelta_mulMatrix {n : ℕ} (L : Place K → Fin n → Fin n → K)
    (c : Place K → Fin n → ℝ) (Q : ℝ) {P : Matrix (Fin n) (Fin n) K} (hP : IsUnit P) :
    twistedDelta (fun v i j ↦ (Matrix.of (L v) * P) i j) c Q = twistedDelta L c Q := by
  rw [twistedDelta_def, twistedDelta_def]
  have hof : (fun v ↦ Matrix.of fun i j ↦ (Matrix.of (L v) * P) i j) =
      (fun v ↦ Matrix.of (L v) * P) := by
    ext v i j; simp
  rw [hof, deltaL_mul _ hP]

theorem linearIndependent_mulMatrix {n : ℕ} {L : Place K → Fin n → Fin n → K}
    (hL : ∀ v, LinearIndependent K (L v)) {P : Matrix (Fin n) (Fin n) K} (hP : IsUnit P)
    (v : Place K) :
    LinearIndependent K (fun i j ↦ (Matrix.of (L v) * P) i j) := by
  have hLv : IsUnit (Matrix.of (L v)) :=
    (Matrix.linearIndependent_row_iff_isUnit (A := Matrix.of (L v))).mp (hL v)
  have hEq : Matrix.of (fun i j ↦ (Matrix.of (L v) * P) i j) = Matrix.of (L v) * P := by
    ext i j; simp
  exact (Matrix.linearIndependent_row_iff_isUnit
    (A := Matrix.of (fun i j ↦ (Matrix.of (L v) * P) i j))).mpr (hEq ▸ hLv.mul hP)

omit [NumberField K] in
theorem finite_range_mulMatrix {n : ℕ} {L : Place K → Fin n → Fin n → K}
    (hLfin : (Set.range L).Finite) (P : Matrix (Fin n) (Fin n) K) :
    (Set.range fun v i j ↦ (Matrix.of (L v) * P) i j).Finite := by
  let f : (Fin n → Fin n → K) → (Fin n → Fin n → K) := fun M i j ↦ (Matrix.of M * P) i j
  refine (hLfin.image f).subset ?_
  rintro _ ⟨v, rfl⟩
  exact ⟨L v, Set.mem_range_self v, rfl⟩

/-- Rational successive infima are invariant under an invertible coordinate change `P`. -/
theorem rationalSuccessiveInfimum_mulMatrix {n : ℕ} (L : Place K → Fin n → Fin n → K)
    (c : Place K → Fin n → ℝ) (Q : ℝ) {P : Matrix (Fin n) (Fin n) K}
    (hP : IsUnit P) (k : ℕ) :
    rationalSuccessiveInfimum (fun v i j ↦ (Matrix.of (L v) * P) i j) c Q k =
      rationalSuccessiveInfimum L c Q k := by
  let L' : Place K → Fin n → Fin n → K := fun v i j ↦ (Matrix.of (L v) * P) i j
  have hPdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
  let e : (Fin n → K) ≃ₗ[K] (Fin n → K) :=
    LinearEquiv.ofLinearMap (Matrix.mulVecLin P) (Matrix.mulVecLin P⁻¹)
      (by rw [← Matrix.mulVecLin_mul, Matrix.mul_nonsing_inv P hPdet, Matrix.mulVecLin_one])
      (by rw [← Matrix.mulVecLin_mul, Matrix.nonsing_inv_mul P hPdet, Matrix.mulVecLin_one])
  have hspan : ∀ r : ℝ,
      Submodule.map e.toLinearMap (twistedHeightSpan L' c Q r) = twistedHeightSpan L c Q r := by
    intro r
    apply le_antisymm
    · rw [Submodule.map_le_iff_le_comap, twistedHeightSpan_le]
      intro z hz
      change e z ∈ twistedHeightSpan L c Q r
      apply mem_twistedHeightSpan_of_le
      have hez : e z = P *ᵥ z := rfl
      rw [hez, ← twistedHeight_mulMatrix L c Q hP z]
      exact hz
    · rw [twistedHeightSpan_le]
      intro w hw
      refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
      apply mem_twistedHeightSpan_of_le
      rw [twistedHeight_mulMatrix L c Q hP (e.symm w)]
      have hew : P *ᵥ e.symm w = w := e.apply_symm_apply w
      rw [hew]
      exact hw
  have hdim : ∀ r : ℝ,
      Module.finrank K (twistedHeightSpan L' c Q r) =
        Module.finrank K (twistedHeightSpan L c Q r) := by
    intro r
    rw [← hspan r, LinearEquiv.finrank_map_eq]
  change rationalSuccessiveInfimum L' c Q k = rationalSuccessiveInfimum L c Q k
  rw [rationalSuccessiveInfimum_def, rationalSuccessiveInfimum_def]
  congr 1; ext r; simp only [Set.mem_ofPred_eq, hdim r]

/-- Absolute successive infima are invariant under an invertible coordinate change `P`. -/
theorem absSuccessiveInf_mulMatrix {n : ℕ} (L : Place K → Fin n → Fin n → K)
    (c : Place K → Fin n → ℝ) (Q : ℝ) {P : Matrix (Fin n) (Fin n) K}
    (hP : IsUnit P) (k : ℕ) :
    absSuccessiveInf (fun v i j ↦ (Matrix.of (L v) * P) i j) c Q k =
      absSuccessiveInf L c Q k := by
  have hrat : ∀ (E : IntermediateField K (AlgebraicClosure K)) (_ : FiniteDimensional K E),
      let _ : NumberField E := numberField_of_finiteDimensional (K := K) (E := E)
      rationalSuccessiveInfimum
          (pullbackForms K E fun v i j ↦ (Matrix.of (L v) * P) i j)
          (pullbackWeights K E c) Q k =
        rationalSuccessiveInfimum (pullbackForms K E L) (pullbackWeights K E c) Q k := by
    intro E _
    let _ : NumberField E := numberField_of_finiteDimensional (K := K) (E := E)
    let PE : Matrix (Fin n) (Fin n) E := P.map (algebraMap K E)
    have hPE : IsUnit PE := hP.map (RingHom.mapMatrix (algebraMap K E))
    have hpull : pullbackForms K E (fun v i j ↦ (Matrix.of (L v) * P) i j) =
        (fun u i j ↦ (Matrix.of (pullbackForms K E L u) * PE) i j) := by
      ext u i j
      simp [pullbackForms_def, Matrix.mul_apply, PE, map_sum, map_mul]
    dsimp only
    rw [hpull, rationalSuccessiveInfimum_mulMatrix _ _ _ hPE]
  rw [absSuccessiveInf_def, absSuccessiveInf_def]
  congr 1; ext r
  constructor <;> rintro ⟨E, hfinE, rfl⟩
  · exact ⟨E, hfinE, hrat E hfinE⟩
  · exact ⟨E, hfinE, (hrat E hfinE).symm⟩

end CoordinateChange

/-! ### Basis Upper Bound, Row-Elimination Determinant, and Quotient System -/

section Helpers

variable {K : Type*} [Field K] [NumberField K]

private theorem absSuccessiveInf_le_of_linearIndependent {E : Type*} [Field E] [NumberField E]
    [Algebra K E] {n : ℕ} {L : Place K → Fin n → Fin n → K}
    (hL : ∀ v, LinearIndependent K (L v)) (hLfin : (Set.range L).Finite)
    {c : Place K → Fin n → ℝ} (hc : HasFiniteSupport c) {Q : ℝ} (hQ : 0 < Q)
    {k : ℕ} (hk : k ≤ n) {v : Fin k → Fin n → E} (hv : LinearIndependent E v) {r : ℝ}
    (hr : 0 ≤ r)
    (hvr : ∀ j : Fin k,
      twistedHeight (pullbackForms K E L) (pullbackWeights K E c) Q (v j) ≤ r) :
    absSuccessiveInf L c Q k ≤ r := by
  let LE := pullbackForms K E L
  let cE := pullbackWeights K E c
  have hrat : rationalSuccessiveInfimum LE cE Q k ≤ r := by
    refine rationalSuccessiveInfimum_le LE cE Q hr ?_
    let w : Fin k → twistedHeightSpan LE cE Q r :=
      fun j ↦ ⟨v j, mem_twistedHeightSpan_of_le LE cE Q (hvr j)⟩
    have hw : LinearIndependent E w :=
      LinearIndependent.of_comp (twistedHeightSpan LE cE Q r).subtype hv
    simpa [Fintype.card_fin] using hw.fintype_card_le_finrank
  exact (absSuccessiveInf_le_rationalSuccessiveInfimum hL hLfin hc hQ hk).trans hrat

private theorem prod_absSuccessiveInf_le_prod_twistedHeight {E : Type*} [Field E] [NumberField E]
    [Algebra K E] {n : ℕ} {L : Place K → Fin n → Fin n → K}
    (hL : ∀ v, LinearIndependent K (L v)) (hLfin : (Set.range L).Finite)
    {c : Place K → Fin n → ℝ} (hc : HasFiniteSupport c) {Q : ℝ} (hQ : 0 < Q)
    {x : Fin n → Fin n → E} (hx : LinearIndependent E x) :
    ∏ j : Fin n, absSuccessiveInf L c Q (j.val + 1) ≤
      ∏ j : Fin n, twistedHeight (pullbackForms K E L) (pullbackWeights K E c) Q (x j) := by
  let f : Fin n → ℝ :=
    fun j ↦ twistedHeight (pullbackForms K E L) (pullbackWeights K E c) Q (x j)
  let σ : Equiv.Perm (Fin n) := Tuple.sort f
  have hmono : Monotone (f ∘ σ) := Tuple.monotone_sort f
  calc ∏ j : Fin n, absSuccessiveInf L c Q (j.val + 1)
      ≤ ∏ j : Fin n, f (σ j) := by
        refine Finset.prod_le_prod_of_nonneg_of_le
          (fun j _ ↦ absSuccessiveInf_nonneg L c Q (j.val + 1)) fun j _ ↦ ?_
        let ι : Fin (j.val + 1) → Fin n := fun i ↦ σ ⟨i.val, by omega⟩
        have hι : Function.Injective ι := fun a b hab ↦
          Fin.ext (by simpa using congrArg Fin.val (σ.injective hab))
        exact absSuccessiveInf_le_of_linearIndependent hL hLfin hc hQ j.isLt
          (hx.comp ι hι) (twistedHeight_nonneg hQ.le _) fun i ↦
            hmono (show (⟨i.val, by omega⟩ : Fin n) ≤ j by exact Fin.mk_le_mk.mpr (by omega))
    _ = ∏ j : Fin n, f j := Equiv.prod_comp σ f

/-- Row-elimination determinant identity for eliminating column `0` using pivot row `i₀`. -/
private theorem det_submatrix_elimination {F : Type*} [Field F] {m : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) F) (i₀ : Fin (m + 1)) (h0 : A i₀ 0 ≠ 0) :
    A.det = (-1 : F) ^ (i₀ : ℕ) * A i₀ 0 *
      (Matrix.of fun j k : Fin m ↦
        A (i₀.succAbove j) k.succ - (A (i₀.succAbove j) 0 / A i₀ 0) * A i₀ k.succ).det := by
  classical
  let U : Matrix (Fin (m + 1)) (Fin (m + 1)) F :=
    Matrix.of fun i j ↦
      (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) F) i j -
        if i = i₀ then 0 else if j = i₀ then A i 0 / A i₀ 0 else 0
  have hUdet : U.det = 1 := by
    rw [Matrix.det_apply]
    have hsingle : ∀ σ : Equiv.Perm (Fin (m + 1)), σ ≠ 1 →
        Equiv.Perm.sign σ • ∏ i : Fin (m + 1), U (σ i) i = 0 := by
      intro σ hσ
      suffices hprod : ∏ i : Fin (m + 1), U (σ i) i = 0 by simp [hprod]
      have hex : ∃ i : Fin (m + 1), σ i ≠ i := by
        by_contra hall; push Not at hall; exact hσ (Equiv.ext hall)
      obtain ⟨i₁, hi₁⟩ := hex
      by_cases h1 : i₁ = i₀
      · rw [h1] at hi₁
        refine Finset.prod_eq_zero (Finset.mem_univ (σ.symm i₀)) ?_
        have hne : i₀ ≠ σ.symm i₀ := by
          intro h
          have h2 : σ (σ.symm i₀) = i₀ := σ.apply_symm_apply i₀
          rw [← h] at h2
          exact hi₁ h2
        rw [σ.apply_symm_apply]
        simp [U, Matrix.one_apply, hne]
      · refine Finset.prod_eq_zero (Finset.mem_univ i₁) ?_
        by_cases h2 : σ i₁ = i₀
        · simp [U, Matrix.one_apply, h2, Ne.symm h1]
        · simp [U, Matrix.one_apply, hi₁, h2, h1]
    rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin (m + 1))) (fun σ _ hσ ↦ hsingle σ hσ)
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    have hdiag : ∀ i : Fin (m + 1), U i i = 1 := fun i ↦ by
      by_cases hi : i = i₀ <;> simp [U, hi]
    simp [hdiag]
  have hUA_i0 : ∀ k : Fin (m + 1), (U * A) i₀ k = A i₀ k := fun k ↦ by
    rw [Matrix.mul_apply, Finset.sum_eq_single i₀]
    · simp [U]
    · intro j _ hj; simp [U, Matrix.one_apply, hj.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hUA_ne : ∀ i : Fin (m + 1), i ≠ i₀ → ∀ k : Fin (m + 1),
      (U * A) i k = A i k - (A i 0 / A i₀ 0) * A i₀ k := by
    intro i hi k
    rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hi.symm, Finset.mem_univ i₀⟩)]
    have hrest : ∑ j ∈ (Finset.univ.erase i).erase i₀, U i j * A j k = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj0 : j ≠ i₀ := (Finset.mem_erase.mp hj).1
      have hji : j ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
      simp [U, Matrix.one_apply, hi, hj0, hji.symm]
    rw [hrest, add_zero]
    simp [U, Matrix.one_apply, hi, sub_eq_add_neg]
  have hUA_col0 : ∀ i : Fin (m + 1), i ≠ i₀ → (U * A) i 0 = 0 := fun i hi ↦ by
    rw [hUA_ne i hi 0, div_mul_cancel₀ _ h0, sub_self]
  have hsub : (U * A).submatrix i₀.succAbove Fin.succ =
      Matrix.of fun j k : Fin m ↦
        A (i₀.succAbove j) k.succ - (A (i₀.succAbove j) 0 / A i₀ 0) * A i₀ k.succ := by
    ext j k; exact hUA_ne (i₀.succAbove j) (Fin.succAbove_ne i₀ j) k.succ
  have hdetUA : (U * A).det = A.det := by rw [Matrix.det_mul, hUdet, one_mul]
  rw [← hdetUA, Matrix.det_succ_column_zero, Finset.sum_eq_single i₀]
  · rw [hUA_i0 0, hsub]
  · intro i _ hi; simp [hUA_col0 i hi]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Local archimedean factor `1` at finite places and `2 ^ (w.mult / [E : ℚ])` at infinite places.
-/
private def archTwoFactor {E : Type*} [Field E] [NumberField E] (w : Place E) : ℝ :=
  match w with
  | Sum.inl _ => 1
  | Sum.inr wp => (2 : ℝ) ^ ((wp.mult : ℝ) / (Module.finrank ℚ E : ℝ))

private theorem one_le_archTwoFactor {E : Type*} [Field E] [NumberField E] (w : Place E) :
    1 ≤ archTwoFactor w := by
  cases w with
  | inl _ => simp [archTwoFactor]
  | inr wp => exact Real.one_le_rpow one_le_two (by positivity)

private theorem hasFiniteMulSupport_archTwoFactor {E : Type*} [Field E] [NumberField E] :
    HasFiniteMulSupport (archTwoFactor (E := E)) := by
  refine ((Set.finite_univ (α := InfinitePlace E)).image Sum.inr).subset ?_
  rintro (p | wp) hw
  · exact absurd rfl hw
  · exact ⟨wp, Set.mem_univ wp, rfl⟩

private theorem finprod_archTwoFactor {E : Type*} [Field E] [NumberField E] :
    ∏ᶠ w : Place E, archTwoFactor w = 2 := by
  classical
  have hsub : Function.mulSupport (archTwoFactor (E := E)) ⊆
      ((Finset.univ.image (Sum.inr : InfinitePlace E → Place E) : Finset (Place E)) :
        Set (Place E)) := by
    rintro (p | wp) hw
    · exact absurd rfl hw
    · simp
  have hDpos : (0 : ℝ) < (Module.finrank ℚ E : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  rw [finprod_eq_prod_of_mulSupport_subset _ hsub,
    Finset.prod_image (fun _ _ _ _ h ↦ Sum.inr.inj h)]
  simp only [archTwoFactor]
  rw [← Real.rpow_sum_of_pos zero_lt_two, ← Finset.sum_div]
  have hsum : (∑ wp : InfinitePlace E, (wp.mult : ℝ)) = (Module.finrank ℚ E : ℝ) := by
    exact_mod_cast InfinitePlace.sum_mult_eq (K := E)
  rw [hsum, div_self hDpos.ne', Real.rpow_one]

private theorem normAbs_add_le_archTwoFactor_mul_max {E : Type*} [Field E] [NumberField E]
    (w : Place E) (a b : E) :
    normAbs w (a + b) ≤ archTwoFactor w * max (normAbs w a) (normAbs w b) := by
  have hmax_rpow : ∀ {x y δ : ℝ}, 0 ≤ x → 0 ≤ y → 0 ≤ δ →
      (max x y) ^ δ = max (x ^ δ) (y ^ δ) := by
    intro x y δ hx hy hδ
    rcases le_total x y with h | h
    · rw [max_eq_right h, max_eq_right (Real.rpow_le_rpow hx h hδ)]
    · rw [max_eq_left h, max_eq_left (Real.rpow_le_rpow hy h hδ)]
  cases w with
  | inl p =>
    simp only [archTwoFactor, one_mul, normAbs_inl]
    have hna : HeightOneSpectrum.adicAbv E p (a + b) ≤
        max (HeightOneSpectrum.adicAbv E p a) (HeightOneSpectrum.adicAbv E p b) := by
      have hle := (FinitePlace.mk p).add_le a b
      simpa only [FinitePlace.mk_apply, ← FinitePlace.norm_embedding_eq,
        FinitePlace.norm_embedding, FinitePlace.maximalIdeal_mk] using hle
    have hpow := Real.rpow_le_rpow (apply_nonneg _ _) hna
      (show (0 : ℝ) ≤ 1 / (Module.finrank ℚ E : ℝ) by positivity)
    rwa [hmax_rpow (apply_nonneg _ _) (apply_nonneg _ _) (by positivity)] at hpow
  | inr wp =>
    simp only [archTwoFactor, normAbs_inr]
    set δ : ℝ := (wp.mult : ℝ) / (Module.finrank ℚ E : ℝ)
    have hδ : 0 ≤ δ := by positivity
    have htri : wp (a + b) ≤ 2 * max (wp a) (wp b) := by
      have h1 : wp (a + b) ≤ wp a + wp b := wp.val.add_le a b
      linarith [le_max_left (wp a) (wp b), le_max_right (wp a) (wp b)]
    calc (wp (a + b)) ^ δ
        ≤ (2 * max (wp a) (wp b)) ^ δ := Real.rpow_le_rpow (apply_nonneg wp _) htri hδ
      _ = 2 ^ δ * (max (wp a) (wp b)) ^ δ :=
          Real.mul_rpow zero_le_two (le_max_of_le_left (apply_nonneg wp a))
      _ = 2 ^ δ * max ((wp a) ^ δ) ((wp b) ^ δ) := by
          rw [hmax_rpow (apply_nonneg wp a) (apply_nonneg wp b) hδ]

/-- Quotient linear forms obtained by eliminating coordinate `0` using pivot row `piv v`. -/
private def quotForms {m : ℕ} (L : Place K → Fin (m + 1) → Fin (m + 1) → K)
    (piv : Place K → Fin (m + 1)) : Place K → Fin m → Fin m → K :=
  fun v j k ↦
    L v ((piv v).succAbove j) k.succ -
      (L v ((piv v).succAbove j) 0 / L v (piv v) 0) * L v (piv v) k.succ

/-- Quotient weights obtained by dropping the pivot row `piv v`. -/
private def quotWeights {m : ℕ} (c : Place K → Fin (m + 1) → ℝ)
    (piv : Place K → Fin (m + 1)) : Place K → Fin m → ℝ :=
  fun v j ↦ c v ((piv v).succAbove j)

omit [NumberField K] in
private theorem hasFiniteSupport_quotWeights {m : ℕ} {c : Place K → Fin (m + 1) → ℝ}
    (hc : HasFiniteSupport c) (piv : Place K → Fin (m + 1)) :
    HasFiniteSupport (quotWeights c piv) := by
  refine hc.subset fun v hv h0 ↦ hv ?_
  ext j; simp [quotWeights, h0]

omit [NumberField K] in
private theorem finite_range_quotForms {m : ℕ} {L : Place K → Fin (m + 1) → Fin (m + 1) → K}
    (hLfin : (Set.range L).Finite) (piv : Place K → Fin (m + 1)) :
    (Set.range (quotForms L piv)).Finite := by
  let g : (Fin (m + 1) → Fin (m + 1) → K) × Fin (m + 1) → (Fin m → Fin m → K) :=
    fun p j k ↦ p.1 (p.2.succAbove j) k.succ -
      (p.1 (p.2.succAbove j) 0 / p.1 p.2 0) * p.1 p.2 k.succ
  refine ((hLfin.prod (Set.finite_univ (α := Fin (m + 1)))).image g).subset ?_
  rintro _ ⟨v, rfl⟩
  exact ⟨(L v, piv v), ⟨Set.mem_range_self v, Set.mem_univ _⟩, rfl⟩

private theorem linearIndependent_quotForms {m : ℕ}
    {L : Place K → Fin (m + 1) → Fin (m + 1) → K} (hL : ∀ v, LinearIndependent K (L v))
    {piv : Place K → Fin (m + 1)} (hpiv0 : ∀ v, L v (piv v) 0 ≠ 0) (v : Place K) :
    LinearIndependent K (quotForms L piv v) := by
  have hdetA : (Matrix.of (L v)).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp
      ((Matrix.linearIndependent_row_iff_isUnit (A := Matrix.of (L v))).mp (hL v))).ne_zero
  have hrel := det_submatrix_elimination (Matrix.of (L v)) (piv v) (hpiv0 v)
  have hdetB : (Matrix.of (quotForms L piv v)).det ≠ 0 := by
    intro h0
    apply hdetA
    rw [hrel]
    change (-1 : K) ^ (piv v : ℕ) * L v (piv v) 0 * (Matrix.of (quotForms L piv v)).det = 0
    simp [h0]
  exact (Matrix.linearIndependent_row_iff_isUnit (A := Matrix.of (quotForms L piv v))).mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdetB))

private theorem twistedDelta_quot_mul_twistedHeight_e0 {m : ℕ}
    {L : Place K → Fin (m + 1) → Fin (m + 1) → K} (hL : ∀ v, LinearIndependent K (L v))
    (hLfin : (Set.range L).Finite) {c : Place K → Fin (m + 1) → ℝ} (hc : HasFiniteSupport c)
    {Q : ℝ} (hQ : 0 < Q) {piv : Place K → Fin (m + 1)}
    (hpiv : ∀ v i, normAbs v (L v i 0) * Q ^ (-c v i) ≤
      normAbs v (L v (piv v) 0) * Q ^ (-c v (piv v)))
    (hpiv0 : ∀ v, L v (piv v) 0 ≠ 0) :
    twistedDelta (quotForms L piv) (quotWeights c piv) Q *
        twistedHeight L c Q (Pi.single 0 1) =
      twistedDelta L c Q := by
  let e₀ : Fin (m + 1) → K := Pi.single 0 1
  have he₀ : e₀ ≠ 0 := fun h ↦ one_ne_zero (α := K) (by simpa [e₀] using congrFun h 0)
  have hloc_e0 : ∀ v : Place K,
      twistedLocalHeight L c Q v e₀ = normAbs v (L v (piv v) 0) * Q ^ (-c v (piv v)) := by
    intro v
    rw [twistedLocalHeight_def]
    have hdot : ∀ i : Fin (m + 1), L v i ⬝ᵥ e₀ = L v i 0 := fun i ↦ by simp [e₀]
    simp_rw [hdot]
    exact le_antisymm (ciSup_le fun i ↦ hpiv v i)
      (le_ciSup (f := fun i ↦ normAbs v (L v i 0) * Q ^ (-c v i))
        (Set.finite_range _).bddAbove (piv v))
  have hdet_v : ∀ v : Place K,
      normAbs v (Matrix.of (quotForms L piv v)).det * normAbs v (L v (piv v) 0) =
        normAbs v (Matrix.of (L v)).det := by
    intro v
    have hrel := det_submatrix_elimination (Matrix.of (L v)) (piv v) (hpiv0 v)
    have hnorm := congrArg (normAbs v) hrel
    simp only [map_mul, map_pow, normAbs_neg, map_one, one_pow, one_mul] at hnorm
    rw [hnorm, mul_comm]; rfl
  have hL' := linearIndependent_quotForms hL hpiv0
  have hL'fin := finite_range_quotForms hLfin piv
  have hc' := hasFiniteSupport_quotWeights hc piv
  have hunitL : ∀ v, IsUnit (Matrix.of (L v)) := fun v ↦
    (Matrix.linearIndependent_row_iff_isUnit (A := Matrix.of (L v))).mp (hL v)
  have hunitL' : ∀ v, IsUnit (Matrix.of (quotForms L piv v)) := fun v ↦
    (Matrix.linearIndependent_row_iff_isUnit (A := Matrix.of (quotForms L piv v))).mp (hL' v)
  have hfinL : HasFiniteMulSupport (fun v : Place K ↦ normAbs v (Matrix.of (L v)).det) :=
    hasFiniteMulSupport_normAbs_det hunitL (by
      rw [show (fun v ↦ Matrix.of (L v)) = Matrix.of ∘ L from rfl, Set.range_comp]
      exact hLfin.image Matrix.of)
  have hfinL' :
      HasFiniteMulSupport (fun v : Place K ↦ normAbs v (Matrix.of (quotForms L piv v)).det) :=
    hasFiniteMulSupport_normAbs_det hunitL' (by
      rw [show (fun v ↦ Matrix.of (quotForms L piv v)) = Matrix.of ∘ quotForms L piv from rfl,
        Set.range_comp]
      exact hL'fin.image Matrix.of)
  have hfinC : HasFiniteMulSupport (fun v : Place K ↦ Q ^ (-(∑ i : Fin (m + 1), c v i))) :=
    hc.subset fun v hv h0 ↦ hv (by simp [h0])
  have hfinC' :
      HasFiniteMulSupport (fun v : Place K ↦ Q ^ (-(∑ j : Fin m, quotWeights c piv v j))) :=
    hc'.subset fun v hv h0 ↦ hv (by simp [h0])
  have hfinL'C' : HasFiniteMulSupport
      (fun v : Place K ↦ normAbs v (Matrix.of (quotForms L piv v)).det *
        Q ^ (-(∑ j : Fin m, quotWeights c piv v j))) :=
    hfinL'.mul hfinC'
  have hfinH : HasFiniteMulSupport (fun v : Place K ↦ twistedLocalHeight L c Q v e₀) :=
    hasFiniteMulSupport_twistedLocalHeight hL hLfin hc he₀
  have hprodC : Q ^ (-(∑ᶠ v : Place K, ∑ i : Fin (m + 1), c v i)) =
      ∏ᶠ v : Place K, Q ^ (-(∑ i : Fin (m + 1), c v i)) := by
    have hsupp : HasFiniteSupport (fun v : Place K ↦ -(∑ i : Fin (m + 1), c v i)) :=
      hc.subset fun v hv h0 ↦ hv (by simp [h0])
    rw [← finsum_neg_distrib, Real.rpow_finsum_of_pos hQ hsupp]
  have hprodC' : Q ^ (-(∑ᶠ v : Place K, ∑ j : Fin m, quotWeights c piv v j)) =
      ∏ᶠ v : Place K, Q ^ (-(∑ j : Fin m, quotWeights c piv v j)) := by
    have hsupp : HasFiniteSupport (fun v : Place K ↦ -(∑ j : Fin m, quotWeights c piv v j)) :=
      hc'.subset fun v hv h0 ↦ hv (by simp [h0])
    rw [← finsum_neg_distrib, Real.rpow_finsum_of_pos hQ hsupp]
  rw [twistedDelta_def, twistedDelta_def, deltaL_def, deltaL_def, twistedHeight_of_ne_zero he₀,
    hprodC, hprodC', ← finprod_mul_distrib hfinL' hfinC', ← finprod_mul_distrib hfinL'C' hfinH,
    ← finprod_mul_distrib hfinL hfinC]
  refine finprod_congr fun v ↦ ?_
  rw [hloc_e0 v]
  have hsum : ∑ i : Fin (m + 1), c v i = c v (piv v) + ∑ j : Fin m, quotWeights c piv v j := by
    simpa [quotWeights] using Fin.sum_univ_succAbove (fun i ↦ c v i) (piv v)
  rw [hsum, neg_add, Real.rpow_add hQ, ← hdet_v v]
  ring

end Helpers

/-! ### Two-Plane Lifting Lemma -/

section TwoPlaneLift

variable {K : Type*} [Field K] [NumberField K]

/-- Auxiliary 2-dimensional linear forms over `F` associated to a pivot `piv` and vector `y`. -/
private def twoPlaneForms {F : Type*} [Field F] [Algebra K F] {m : ℕ}
    (L : Place K → Fin (m + 1) → Fin (m + 1) → K)
    (piv : Place K → Fin (m + 1)) (y : Fin m → F) :
    Place F → Fin 2 → Fin 2 → F :=
  fun u ↦
    let v := placeComap K F u
    ![![1, (∑ k : Fin m, algebraMap K F (L v (piv v) k.succ) * y k) /
        algebraMap K F (L v (piv v) 0)], ![0, 1]]

/-- Auxiliary 2-dimensional weights over `F` encoding the local heights of `e₀` and `y`. -/
private def twoPlaneWeights {F : Type*} [Field F] [NumberField F] [Algebra K F] {m : ℕ}
    (L : Place K → Fin (m + 1) → Fin (m + 1) → K)
    (c : Place K → Fin (m + 1) → ℝ) (Q : ℝ)
    (piv : Place K → Fin (m + 1)) (y : Fin m → F) : Place F → Fin 2 → ℝ :=
  fun u ↦
    ![-(Real.log (twistedLocalHeight (pullbackForms K F L) (pullbackWeights K F c) Q u
        (Pi.single 0 1)) / Real.log 2),
      -(Real.log (twistedLocalHeight (pullbackForms K F (quotForms L piv))
        (pullbackWeights K F (quotWeights c piv)) Q u y) / Real.log 2)]

omit [NumberField K] in
private theorem linearIndependent_twoPlaneForms {F : Type*} [Field F] [Algebra K F] {m : ℕ}
    (L : Place K → Fin (m + 1) → Fin (m + 1) → K) (piv : Place K → Fin (m + 1))
    (y : Fin m → F) (u : Place F) :
    LinearIndependent F (twoPlaneForms L piv y u) := by
  have hdet : (Matrix.of (twoPlaneForms L piv y u)).det = 1 := by
    simp [twoPlaneForms, Matrix.det_fin_two]
  exact (Matrix.linearIndependent_row_iff_isUnit (A := Matrix.of (twoPlaneForms L piv y u))).mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (by rw [hdet]; exact isUnit_one))

omit [NumberField K] in
private theorem finite_range_twoPlaneForms {F : Type*} [Field F] [Algebra K F] {m : ℕ}
    {L : Place K → Fin (m + 1) → Fin (m + 1) → K} (hLfin : (Set.range L).Finite)
    (piv : Place K → Fin (m + 1)) (y : Fin m → F) :
    (Set.range (twoPlaneForms L piv y)).Finite := by
  let g : (Fin (m + 1) → Fin (m + 1) → K) × Fin (m + 1) → Fin 2 → Fin 2 → F := fun p ↦
    ![![1, (∑ k : Fin m, algebraMap K F (p.1 p.2 k.succ) * y k) /
        algebraMap K F (p.1 p.2 0)], ![0, 1]]
  refine ((hLfin.prod (Set.finite_univ (α := Fin (m + 1)))).image g).subset ?_
  rintro _ ⟨u, rfl⟩
  exact ⟨(L (placeComap K F u), piv (placeComap K F u)),
    ⟨Set.mem_range_self _, Set.mem_univ _⟩, rfl⟩

private theorem hasFiniteSupport_twoPlaneWeights {F : Type*} [Field F] [NumberField F]
    [Algebra K F] {m : ℕ} {L : Place K → Fin (m + 1) → Fin (m + 1) → K}
    (hL : ∀ v, LinearIndependent K (L v)) (hLfin : (Set.range L).Finite)
    {c : Place K → Fin (m + 1) → ℝ} (hc : HasFiniteSupport c)
    {piv : Place K → Fin (m + 1)} (hpiv0 : ∀ v, L v (piv v) 0 ≠ 0)
    (Q : ℝ) {y : Fin m → F} (hy : y ≠ 0) :
    HasFiniteSupport (twoPlaneWeights L c Q piv y) := by
  have he₀F : (Pi.single 0 1 : Fin (m + 1) → F) ≠ 0 :=
    fun h ↦ one_ne_zero (α := F) (by simpa using congrFun h 0)
  have hh0 : HasFiniteMulSupport (fun u : Place F ↦
      twistedLocalHeight (pullbackForms K F L) (pullbackWeights K F c) Q u (Pi.single 0 1)) :=
    hasFiniteMulSupport_twistedLocalHeight (linearIndependent_pullbackForms K F hL)
      (finite_range_pullbackForms K F hLfin) (hasFiniteSupport_pullbackWeights K F hc) he₀F
  have hh' : HasFiniteMulSupport (fun u : Place F ↦
      twistedLocalHeight (pullbackForms K F (quotForms L piv))
        (pullbackWeights K F (quotWeights c piv)) Q u y) :=
    hasFiniteMulSupport_twistedLocalHeight
      (linearIndependent_pullbackForms K F (linearIndependent_quotForms hL hpiv0))
      (finite_range_pullbackForms K F (finite_range_quotForms hLfin piv))
      (hasFiniteSupport_pullbackWeights K F (hasFiniteSupport_quotWeights hc piv)) hy
  refine (hh0.union hh').subset fun u hu ↦ ?_
  by_contra hnot
  rw [Set.mem_union, not_or, Function.notMem_mulSupport, Function.notMem_mulSupport] at hnot
  apply hu; ext i
  fin_cases i <;> simp [twoPlaneWeights, hnot.1, hnot.2]

private theorem two_rpow_neg_twoPlaneWeights_zero {F : Type*} [Field F] [NumberField F]
    [Algebra K F] {m : ℕ} {L : Place K → Fin (m + 1) → Fin (m + 1) → K}
    (hL : ∀ v, LinearIndependent K (L v)) (c : Place K → Fin (m + 1) → ℝ)
    {Q : ℝ} (hQ : 0 < Q) (piv : Place K → Fin (m + 1)) (y : Fin m → F) (u : Place F) :
    (2 : ℝ) ^ (-twoPlaneWeights L c Q piv y u 0) =
      twistedLocalHeight (pullbackForms K F L) (pullbackWeights K F c) Q u (Pi.single 0 1) := by
  have he₀F : (Pi.single 0 1 : Fin (m + 1) → F) ≠ 0 :=
    fun h ↦ one_ne_zero (α := F) (by simpa using congrFun h 0)
  have hpos : 0 < twistedLocalHeight (pullbackForms K F L) (pullbackWeights K F c) Q u
      (Pi.single 0 1) :=
    twistedLocalHeight_pos hQ (linearIndependent_pullbackForms K F hL u) he₀F
  simp only [twoPlaneWeights, Matrix.cons_val_zero, neg_neg, Real.rpow_def_of_pos zero_lt_two]
  rw [mul_div_cancel₀ _ (Real.log_pos one_lt_two).ne', Real.exp_log hpos]

private theorem two_rpow_neg_twoPlaneWeights_one {F : Type*} [Field F] [NumberField F]
    [Algebra K F] {m : ℕ} {L : Place K → Fin (m + 1) → Fin (m + 1) → K}
    (hL : ∀ v, LinearIndependent K (L v)) (c : Place K → Fin (m + 1) → ℝ)
    {Q : ℝ} (hQ : 0 < Q) {piv : Place K → Fin (m + 1)} (hpiv0 : ∀ v, L v (piv v) 0 ≠ 0)
    {y : Fin m → F} (hy : y ≠ 0) (u : Place F) :
    (2 : ℝ) ^ (-twoPlaneWeights L c Q piv y u 1) =
      twistedLocalHeight (pullbackForms K F (quotForms L piv))
        (pullbackWeights K F (quotWeights c piv)) Q u y := by
  have hpos : 0 < twistedLocalHeight (pullbackForms K F (quotForms L piv))
      (pullbackWeights K F (quotWeights c piv)) Q u y :=
    twistedLocalHeight_pos hQ
      (linearIndependent_pullbackForms K F (linearIndependent_quotForms hL hpiv0) u) hy
  simp only [twoPlaneWeights, Matrix.cons_val_one, Matrix.cons_val_zero, neg_neg,
    Real.rpow_def_of_pos zero_lt_two]
  rw [mul_div_cancel₀ _ (Real.log_pos one_lt_two).ne', Real.exp_log hpos]

private theorem twistedDelta_twoPlane {F : Type*} [Field F] [NumberField F] [Algebra K F] {m : ℕ}
    {L : Place K → Fin (m + 1) → Fin (m + 1) → K} (hL : ∀ v, LinearIndependent K (L v))
    (hLfin : (Set.range L).Finite) {c : Place K → Fin (m + 1) → ℝ} (hc : HasFiniteSupport c)
    {Q : ℝ} (hQ : 0 < Q) {piv : Place K → Fin (m + 1)} (hpiv0 : ∀ v, L v (piv v) 0 ≠ 0)
    {y : Fin m → F} (hy : y ≠ 0) :
    twistedDelta (twoPlaneForms L piv y) (twoPlaneWeights L c Q piv y) 2 =
      twistedHeight L c Q (Pi.single 0 1) *
        twistedHeight (pullbackForms K F (quotForms L piv))
          (pullbackWeights K F (quotWeights c piv)) Q y := by
  have he₀F : (Pi.single 0 1 : Fin (m + 1) → F) ≠ 0 :=
    fun h ↦ one_ne_zero (α := F) (by simpa using congrFun h 0)
  have he₀_eq : (Pi.single 0 1 : Fin (m + 1) → F) =
      algebraMap K F ∘ (Pi.single 0 1 : Fin (m + 1) → K) := by
    ext i; refine Fin.cases ?_ (fun _ ↦ ?_) i <;> simp
  have hdet1 : ∀ u : Place F, (Matrix.of (twoPlaneForms L piv y u)).det = 1 :=
    fun u ↦ by simp [twoPlaneForms, Matrix.det_fin_two]
  have hcM := hasFiniteSupport_twoPlaneWeights hL hLfin hc hpiv0 Q hy
  have hh0_fin : HasFiniteMulSupport (fun u : Place F ↦
      twistedLocalHeight (pullbackForms K F L) (pullbackWeights K F c) Q u (Pi.single 0 1)) :=
    hasFiniteMulSupport_twistedLocalHeight (linearIndependent_pullbackForms K F hL)
      (finite_range_pullbackForms K F hLfin) (hasFiniteSupport_pullbackWeights K F hc) he₀F
  have hh'_fin : HasFiniteMulSupport (fun u : Place F ↦
      twistedLocalHeight (pullbackForms K F (quotForms L piv))
        (pullbackWeights K F (quotWeights c piv)) Q u y) :=
    hasFiniteMulSupport_twistedLocalHeight
      (linearIndependent_pullbackForms K F (linearIndependent_quotForms hL hpiv0))
      (finite_range_pullbackForms K F (finite_range_quotForms hLfin piv))
      (hasFiniteSupport_pullbackWeights K F (hasFiniteSupport_quotWeights hc piv)) hy
  rw [twistedDelta_def, deltaL_def]
  have hd1 : ∏ᶠ u : Place F, normAbs u (Matrix.of (twoPlaneForms L piv y u)).det = 1 := by
    simp [hdet1]
  rw [hd1, one_mul]
  have hsupp :
      HasFiniteSupport (fun u : Place F ↦ -(∑ i : Fin 2, twoPlaneWeights L c Q piv y u i)) :=
    hcM.subset fun u hu h0 ↦ hu (by simp [h0])
  rw [← finsum_neg_distrib, Real.rpow_finsum_of_pos zero_lt_two hsupp]
  have hpt : ∀ u : Place F,
      (2 : ℝ) ^ (-(∑ i : Fin 2, twoPlaneWeights L c Q piv y u i)) =
        twistedLocalHeight (pullbackForms K F L) (pullbackWeights K F c) Q u (Pi.single 0 1) *
          twistedLocalHeight (pullbackForms K F (quotForms L piv))
            (pullbackWeights K F (quotWeights c piv)) Q u y := fun u ↦ by
    rw [Fin.sum_univ_two, neg_add, Real.rpow_add zero_lt_two,
      two_rpow_neg_twoPlaneWeights_zero hL c hQ piv y u,
      two_rpow_neg_twoPlaneWeights_one hL c hQ hpiv0 hy u]
  simp_rw [hpt]
  rw [finprod_mul_distrib hh0_fin hh'_fin, ← twistedHeight_of_ne_zero he₀F,
    ← twistedHeight_of_ne_zero hy, he₀_eq, twistedHeight_pullback K F hL hLfin hc hQ]

/-- Height comparison between `Fin.cons t (s • y)` for `(L, c, Q)` and `![t, s]` for the
auxiliary 2-plane system `(twoPlaneForms, twoPlaneWeights, 2)` over any extension `F' / F`. -/
private theorem twistedHeight_cons_le_two_mul_twoPlane {F F' : Type*} [Field F] [NumberField F]
    [Field F'] [NumberField F'] [Algebra K F] [Algebra F F'] [Algebra K F'] [IsScalarTower K F F']
    {m : ℕ} {L : Place K → Fin (m + 1) → Fin (m + 1) → K}
    (hL : ∀ v, LinearIndependent K (L v))
    (hLfin : (Set.range L).Finite) {c : Place K → Fin (m + 1) → ℝ} (hc : HasFiniteSupport c)
    {Q : ℝ} (hQ : 0 < Q) {piv : Place K → Fin (m + 1)}
    (hpiv : ∀ v i, normAbs v (L v i 0) * Q ^ (-c v i) ≤
      normAbs v (L v (piv v) 0) * Q ^ (-c v (piv v)))
    (hpiv0 : ∀ v, L v (piv v) 0 ≠ 0) {y : Fin m → F} (hy : y ≠ 0) (t s : F') :
    twistedHeight (pullbackForms K F' L) (pullbackWeights K F' c) Q
        (Fin.cons t (s • (algebraMap F F' ∘ y))) ≤
      2 * twistedHeight (pullbackForms F F' (twoPlaneForms L piv y))
        (pullbackWeights F F' (twoPlaneWeights L c Q piv y)) 2 ![t, s] := by
  let z : Fin (m + 1) → F' := Fin.cons t (s • (algebraMap F F' ∘ y))
  rcases eq_or_ne (![t, s] : Fin 2 → F') 0 with hts0 | hts
  · have ht0 : t = 0 := by simpa using congrFun hts0 0
    have hs0 : s = 0 := by simpa using congrFun hts0 1
    have hz0 : z = 0 := by ext i; refine Fin.cases ?_ (fun _ ↦ ?_) i <;> simp [z, ht0, hs0]
    simp [z, hz0, hts0]
  · have hz_ne : z ≠ 0 := by
      intro hz0
      apply hts
      have ht0 : t = 0 := by simpa [z] using congrFun hz0 0
      have hs0 : s = 0 := by
        obtain ⟨k, hk⟩ := Function.ne_iff.mp hy
        have hzk : s * algebraMap F F' (y k) = 0 := by simpa [z] using congrFun hz0 k.succ
        exact (mul_eq_zero.mp hzk).resolve_right ((map_ne_zero (algebraMap F F')).mpr hk)
      ext i; fin_cases i <;> simp [ht0, hs0]
    have hloc_le : ∀ w : Place F',
        twistedLocalHeight (pullbackForms K F' L) (pullbackWeights K F' c) Q w z ≤
          archTwoFactor w *
            twistedLocalHeight (pullbackForms F F' (twoPlaneForms L piv y))
              (pullbackWeights F F' (twoPlaneWeights L c Q piv y)) 2 w ![t, s] := by
      intro w
      let u : Place F := placeComap F F' w
      let v : Place K := placeComap K F u
      have hwv : placeComap K F' w = v := (placeComap_trans K F F' w).symm
      let β : ℝ := (placeLocalDeg K F' w : ℝ) / (Module.finrank K F' : ℝ)
      let γ : ℝ := (placeLocalDeg F F' w : ℝ) / (Module.finrank F F' : ℝ)
      let αu : F := (∑ k : Fin m, algebraMap K F (L v (piv v) k.succ) * y k) /
        algebraMap K F (L v (piv v) 0)
      have h2w0 : (2 : ℝ) ^ (-pullbackWeights F F' (twoPlaneWeights L c Q piv y) w 0) =
          normAbs w (pullbackForms K F' L w (piv v) 0) *
            Q ^ (-pullbackWeights K F' c w (piv v)) := by
        have he₀_eq : algebraMap F F' ∘ (Pi.single 0 1 : Fin (m + 1) → F) =
            algebraMap K F' ∘ (Pi.single 0 1 : Fin (m + 1) → K) := by
          ext i; refine Fin.cases ?_ (fun _ ↦ ?_) i <;> simp
        have h1 : (2 : ℝ) ^ (-pullbackWeights F F' (twoPlaneWeights L c Q piv y) w 0) =
            twistedLocalHeight (pullbackForms K F L) (pullbackWeights K F c) Q u
              (Pi.single 0 1) ^ γ := by
          rw [pullbackWeights_def, neg_mul_eq_mul_neg, mul_comm, Real.rpow_mul zero_le_two,
            two_rpow_neg_twoPlaneWeights_zero hL c hQ piv y u]
        have h2 : twistedLocalHeight (pullbackForms K F L) (pullbackWeights K F c) Q u
              (Pi.single 0 1) ^ γ =
            twistedLocalHeight (pullbackForms K F' L) (pullbackWeights K F' c) Q w
              (algebraMap K F' ∘ (Pi.single 0 1 : Fin (m + 1) → K)) := by
          rw [← he₀_eq, ← pullbackForms_trans K F F' L, ← pullbackWeights_trans K F F' c,
            twistedLocalHeight_pullback F F' _ _ hQ w (Pi.single 0 1)]
        have h3 : twistedLocalHeight L c Q v (Pi.single 0 1) =
            normAbs v (L v (piv v) 0) * Q ^ (-c v (piv v)) := by
          rw [twistedLocalHeight_def]
          have hdot : ∀ i : Fin (m + 1), L v i ⬝ᵥ Pi.single 0 1 = L v i 0 := fun i ↦ by simp
          simp_rw [hdot]
          exact le_antisymm (ciSup_le fun i ↦ hpiv v i)
            (le_ciSup (f := fun i ↦ normAbs v (L v i 0) * Q ^ (-c v i))
              (Set.finite_range _).bddAbove (piv v))
        rw [h1, h2, twistedLocalHeight_pullback K F' L c hQ w (Pi.single 0 1), hwv, h3,
          Real.mul_rpow (normAbs_nonneg _ _) (Real.rpow_nonneg hQ.le _), ← Real.rpow_mul hQ.le,
          pullbackForms_def, pullbackWeights_def, normAbs_algebraMap, hwv]
        congr 2; ring
      have h2w1 : (2 : ℝ) ^ (-pullbackWeights F F' (twoPlaneWeights L c Q piv y) w 1) =
          twistedLocalHeight (pullbackForms K F' (quotForms L piv))
            (pullbackWeights K F' (quotWeights c piv)) Q w (algebraMap F F' ∘ y) := by
        rw [pullbackWeights_def, neg_mul_eq_mul_neg, mul_comm, Real.rpow_mul zero_le_two,
          two_rpow_neg_twoPlaneWeights_one hL c hQ hpiv0 hy u,
          ← pullbackForms_trans K F F' (quotForms L piv),
          ← pullbackWeights_trans K F F' (quotWeights c piv),
          twistedLocalHeight_pullback F F' _ _ hQ w y]
      have hpiv_w : ∀ i : Fin (m + 1),
          normAbs w (pullbackForms K F' L w i 0) * Q ^ (-pullbackWeights K F' c w i) ≤
            normAbs w (pullbackForms K F' L w (piv v) 0) *
              Q ^ (-pullbackWeights K F' c w (piv v)) := by
        intro i
        have hrew : ∀ j : Fin (m + 1),
            normAbs w (pullbackForms K F' L w j 0) * Q ^ (-pullbackWeights K F' c w j) =
              (normAbs v (L v j 0) * Q ^ (-c v j)) ^ β := fun j ↦ by
          rw [pullbackForms_def, pullbackWeights_def, normAbs_algebraMap, hwv,
            Real.mul_rpow (normAbs_nonneg _ _) (Real.rpow_nonneg hQ.le _), ← Real.rpow_mul hQ.le]
          congr 2; ring
        rw [hrew i, hrew (piv v)]
        exact Real.rpow_le_rpow
          (mul_nonneg (normAbs_nonneg _ _) (Real.rpow_nonneg hQ.le _)) (hpiv v i) (by positivity)
      have hM0_le :
          normAbs w (t + algebraMap F F' αu * s) *
              (2 : ℝ) ^ (-pullbackWeights F F' (twoPlaneWeights L c Q piv y) w 0) ≤
            twistedLocalHeight (pullbackForms F F' (twoPlaneForms L piv y))
              (pullbackWeights F F' (twoPlaneWeights L c Q piv y)) 2 w ![t, s] := by
        have hdot0 : pullbackForms F F' (twoPlaneForms L piv y) w 0 ⬝ᵥ ![t, s] =
            t + algebraMap F F' αu * s := by
          simp [pullbackForms_def, twoPlaneForms, dotProduct, Fin.sum_univ_two, αu, v, u]
        rw [← hdot0, twistedLocalHeight_def]
        exact le_ciSup
          (f := fun i : Fin 2 ↦
            normAbs w (pullbackForms F F' (twoPlaneForms L piv y) w i ⬝ᵥ ![t, s]) *
              2 ^ (-pullbackWeights F F' (twoPlaneWeights L c Q piv y) w i))
          (Set.finite_range _).bddAbove 0
      have hM1_le :
          normAbs w s *
              twistedLocalHeight (pullbackForms K F' (quotForms L piv))
                (pullbackWeights K F' (quotWeights c piv)) Q w (algebraMap F F' ∘ y) ≤
            twistedLocalHeight (pullbackForms F F' (twoPlaneForms L piv y))
              (pullbackWeights F F' (twoPlaneWeights L c Q piv y)) 2 w ![t, s] := by
        have hdot1 : pullbackForms F F' (twoPlaneForms L piv y) w 1 ⬝ᵥ ![t, s] = s := by
          simp [pullbackForms_def, twoPlaneForms, dotProduct, Fin.sum_univ_two]
        conv_lhs => rw [← hdot1, ← h2w1]
        rw [twistedLocalHeight_def]
        exact le_ciSup
          (f := fun i : Fin 2 ↦
            normAbs w (pullbackForms F F' (twoPlaneForms L piv y) w i ⬝ᵥ ![t, s]) *
              2 ^ (-pullbackWeights F F' (twoPlaneWeights L c Q piv y) w i))
          (Set.finite_range _).bddAbove 1
      have hpiv_dot : pullbackForms K F' L w (piv v) ⬝ᵥ z =
          pullbackForms K F' L w (piv v) 0 * (t + algebraMap F F' αu * s) := by
        have hpivF0 : algebraMap K F (L v (piv v) 0) ≠ 0 :=
          (map_ne_zero (algebraMap K F)).mpr (hpiv0 v)
        have hαmul : pullbackForms K F' L w (piv v) 0 * algebraMap F F' αu =
            ∑ k : Fin m, pullbackForms K F' L w (piv v) k.succ * algebraMap F F' (y k) := by
          simp only [pullbackForms_def, hwv, αu]
          rw [IsScalarTower.algebraMap_apply K F F', ← map_mul,
            mul_div_cancel₀ _ hpivF0, map_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [map_mul, ← IsScalarTower.algebraMap_apply K F F']
        rw [dotProduct, Fin.sum_univ_succ]
        simp only [z, Fin.cons_zero, Fin.cons_succ, Pi.smul_apply, smul_eq_mul,
          Function.comp_apply, mul_add, ← mul_assoc, hαmul, Finset.sum_mul]
        congr 1; refine Finset.sum_congr rfl fun k _ ↦ by ring
      have hbound_piv :
          normAbs w (pullbackForms K F' L w (piv v) ⬝ᵥ z) *
              Q ^ (-pullbackWeights K F' c w (piv v)) ≤
            twistedLocalHeight (pullbackForms F F' (twoPlaneForms L piv y))
              (pullbackWeights F F' (twoPlaneWeights L c Q piv y)) 2 w ![t, s] := by
        rw [hpiv_dot, map_mul, mul_right_comm, ← h2w0, mul_comm]
        exact hM0_le
      rw [twistedLocalHeight_def]
      refine ciSup_le fun i ↦ Fin.succAboveCases (piv v) ?_ (fun j ↦ ?_) i
      · exact hbound_piv.trans (le_mul_of_one_le_left
          (twistedLocalHeight_nonneg zero_le_two _ _) (one_le_archTwoFactor w))
      · let a : F' := pullbackForms K F' L w ((piv v).succAbove j) 0
        let a₀ : F' := pullbackForms K F' L w (piv v) 0
        have ha₀ : a₀ ≠ 0 := by
          simpa [a₀, pullbackForms_def, hwv] using (map_ne_zero (algebraMap K F')).mpr (hpiv0 v)
        let T₁ : F' := (a / a₀) * (pullbackForms K F' L w (piv v) ⬝ᵥ z)
        let T₂ : F' :=
          s * (pullbackForms K F' (quotForms L piv) w j ⬝ᵥ (algebraMap F F' ∘ y))
        have hdecomp : pullbackForms K F' L w ((piv v).succAbove j) ⬝ᵥ z = T₁ + T₂ := by
          rw [dotProduct, Fin.sum_univ_succ]
          simp only [T₁, T₂, dotProduct, Fin.sum_univ_succ, z, Fin.cons_zero, Fin.cons_succ,
            Pi.smul_apply, smul_eq_mul, Function.comp_apply, mul_add, Finset.mul_sum]
          have h0term : (a / a₀) * (a₀ * t) = a * t := by
            rw [← mul_assoc, div_mul_cancel₀ _ ha₀]
          dsimp only [a, a₀] at h0term
          rw [add_assoc, h0term]
          congr 1; rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hq : pullbackForms K F' (quotForms L piv) w j k =
              pullbackForms K F' L w ((piv v).succAbove j) k.succ -
                (a / a₀) * pullbackForms K F' L w (piv v) k.succ := by
            simp [quotForms, pullbackForms_def, hwv, a, a₀, map_sub, map_mul, map_div₀]
          rw [hq]; ring
        have hc_eq : pullbackWeights K F' c w ((piv v).succAbove j) =
            pullbackWeights K F' (quotWeights c piv) w j := by
          simp [quotWeights, pullbackWeights_def, hwv]
        have hT₁_le :
            normAbs w T₁ * Q ^ (-pullbackWeights K F' c w ((piv v).succAbove j)) ≤
              twistedLocalHeight (pullbackForms F F' (twoPlaneForms L piv y))
                (pullbackWeights F F' (twoPlaneWeights L c Q piv y)) 2 w ![t, s] := by
          have h1 : normAbs w a * Q ^ (-pullbackWeights K F' c w ((piv v).succAbove j)) /
              normAbs w a₀ ≤ Q ^ (-pullbackWeights K F' c w (piv v)) := by
            rw [div_le_iff₀ (normAbs_pos w ha₀), mul_comm (Q ^ _)]
            exact hpiv_w ((piv v).succAbove j)
          calc normAbs w T₁ * Q ^ (-pullbackWeights K F' c w ((piv v).succAbove j))
              = (normAbs w a * Q ^ (-pullbackWeights K F' c w ((piv v).succAbove j)) /
                  normAbs w a₀) * normAbs w (pullbackForms K F' L w (piv v) ⬝ᵥ z) := by
                simp only [T₁, map_mul, map_div₀]; ring
            _ ≤ Q ^ (-pullbackWeights K F' c w (piv v)) *
                  normAbs w (pullbackForms K F' L w (piv v) ⬝ᵥ z) :=
                mul_le_mul_of_nonneg_right h1 (normAbs_nonneg _ _)
            _ = normAbs w (pullbackForms K F' L w (piv v) ⬝ᵥ z) *
                  Q ^ (-pullbackWeights K F' c w (piv v)) := mul_comm _ _
            _ ≤ _ := hbound_piv
        have hT₂_le :
            normAbs w T₂ * Q ^ (-pullbackWeights K F' c w ((piv v).succAbove j)) ≤
              twistedLocalHeight (pullbackForms F F' (twoPlaneForms L piv y))
                (pullbackWeights F F' (twoPlaneWeights L c Q piv y)) 2 w ![t, s] := by
          have hle_j :
              normAbs w (pullbackForms K F' (quotForms L piv) w j ⬝ᵥ (algebraMap F F' ∘ y)) *
                  Q ^ (-pullbackWeights K F' (quotWeights c piv) w j) ≤
                twistedLocalHeight (pullbackForms K F' (quotForms L piv))
                  (pullbackWeights K F' (quotWeights c piv)) Q w (algebraMap F F' ∘ y) := by
            rw [twistedLocalHeight_def]
            exact le_ciSup
              (f := fun k : Fin m ↦
                normAbs w (pullbackForms K F' (quotForms L piv) w k ⬝ᵥ
                  (algebraMap F F' ∘ y)) *
                  Q ^ (-pullbackWeights K F' (quotWeights c piv) w k))
              (Set.finite_range _).bddAbove j
          calc normAbs w T₂ * Q ^ (-pullbackWeights K F' c w ((piv v).succAbove j))
              = normAbs w s *
                  (normAbs w (pullbackForms K F' (quotForms L piv) w j ⬝ᵥ
                    (algebraMap F F' ∘ y)) *
                    Q ^ (-pullbackWeights K F' (quotWeights c piv) w j)) := by
                rw [hc_eq]; simp only [T₂, map_mul]; ring
            _ ≤ normAbs w s * twistedLocalHeight (pullbackForms K F' (quotForms L piv))
                  (pullbackWeights K F' (quotWeights c piv)) Q w (algebraMap F F' ∘ y) :=
                mul_le_mul_of_nonneg_left hle_j (normAbs_nonneg _ _)
            _ ≤ _ := hM1_le
        rw [hdecomp]
        calc normAbs w (T₁ + T₂) * Q ^ (-pullbackWeights K F' c w ((piv v).succAbove j))
            ≤ (archTwoFactor w * max (normAbs w T₁) (normAbs w T₂)) *
                Q ^ (-pullbackWeights K F' c w ((piv v).succAbove j)) :=
              mul_le_mul_of_nonneg_right (normAbs_add_le_archTwoFactor_mul_max w T₁ T₂)
                (Real.rpow_nonneg hQ.le _)
          _ = archTwoFactor w *
                max (normAbs w T₁ * Q ^ (-pullbackWeights K F' c w ((piv v).succAbove j)))
                  (normAbs w T₂ * Q ^ (-pullbackWeights K F' c w ((piv v).succAbove j))) := by
              rw [mul_assoc, max_mul_of_nonneg _ _ (Real.rpow_nonneg hQ.le _)]
          _ ≤ _ :=
              mul_le_mul_of_nonneg_left (max_le hT₁_le hT₂_le)
                (le_trans zero_le_one (one_le_archTwoFactor w))
    have hsuppL : HasFiniteMulSupport
        (fun w : Place F' ↦ twistedLocalHeight (pullbackForms K F' L)
          (pullbackWeights K F' c) Q w z) :=
      hasFiniteMulSupport_twistedLocalHeight (linearIndependent_pullbackForms K F' hL)
        (finite_range_pullbackForms K F' hLfin) (hasFiniteSupport_pullbackWeights K F' hc) hz_ne
    have hsuppM : HasFiniteMulSupport
        (fun w : Place F' ↦ twistedLocalHeight (pullbackForms F F' (twoPlaneForms L piv y))
          (pullbackWeights F F' (twoPlaneWeights L c Q piv y)) 2 w ![t, s]) :=
      hasFiniteMulSupport_twistedLocalHeight
        (linearIndependent_pullbackForms F F' (linearIndependent_twoPlaneForms L piv y))
        (finite_range_pullbackForms F F' (finite_range_twoPlaneForms hLfin piv y))
        (hasFiniteSupport_pullbackWeights F F'
          (hasFiniteSupport_twoPlaneWeights hL hLfin hc hpiv0 Q hy)) hts
    rw [twistedHeight_of_ne_zero hz_ne, twistedHeight_of_ne_zero hts]
    calc ∏ᶠ w : Place F', twistedLocalHeight (pullbackForms K F' L)
            (pullbackWeights K F' c) Q w z
        ≤ ∏ᶠ w : Place F', (archTwoFactor w *
            twistedLocalHeight (pullbackForms F F' (twoPlaneForms L piv y))
              (pullbackWeights F F' (twoPlaneWeights L c Q piv y)) 2 w ![t, s]) :=
          finprod_le_finprod₀ hsuppL (fun w ↦ twistedLocalHeight_nonneg hQ.le w z)
            (hasFiniteMulSupport_archTwoFactor.mul hsuppM) hloc_le
      _ = (∏ᶠ w : Place F', archTwoFactor w) *
            ∏ᶠ w : Place F', twistedLocalHeight (pullbackForms F F' (twoPlaneForms L piv y))
              (pullbackWeights F F' (twoPlaneWeights L c Q piv y)) 2 w ![t, s] :=
          finprod_mul_distrib hasFiniteMulSupport_archTwoFactor hsuppM
      _ = 2 * ∏ᶠ w : Place F', twistedLocalHeight (pullbackForms F F' (twoPlaneForms L piv y))
            (pullbackWeights F F' (twoPlaneWeights L c Q piv y)) 2 w ![t, s] := by
          rw [finprod_archTwoFactor]

/-- Lower bound on the first absolute successive infimum of the auxiliary 2-plane system. -/
private theorem absSuccessiveInf_le_two_mul_twoPlane {m : ℕ}
    {L : Place K → Fin (m + 1) → Fin (m + 1) → K} (hL : ∀ v, LinearIndependent K (L v))
    (hLfin : (Set.range L).Finite) {c : Place K → Fin (m + 1) → ℝ} (hc : HasFiniteSupport c)
    {Q : ℝ} (hQ : 0 < Q) {piv : Place K → Fin (m + 1)}
    (hpiv : ∀ v i, normAbs v (L v i 0) * Q ^ (-c v i) ≤
      normAbs v (L v (piv v) 0) * Q ^ (-c v (piv v)))
    (hpiv0 : ∀ v, L v (piv v) 0 ≠ 0)
    (F : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K F]
    (y : Fin m → F) (hy : y ≠ 0) :
    let _ : NumberField F := numberField_of_finiteDimensional (K := K) (E := F)
    absSuccessiveInf L c Q 1 ≤
      2 * absSuccessiveInf (twoPlaneForms L piv y) (twoPlaneWeights L c Q piv y) 2 1 := by
  classical
  let _ : NumberField F := numberField_of_finiteDimensional (K := K) (E := F)
  let M := twoPlaneForms L piv y
  let cM := twoPlaneWeights L c Q piv y
  rw [show absSuccessiveInf L c Q 1 ≤ 2 * absSuccessiveInf M cM 2 1 ↔
    absSuccessiveInf L c Q 1 / 2 ≤ absSuccessiveInf M cM 2 1 by
    rw [div_le_iff₀ zero_lt_two, mul_comm]]
  rw [absSuccessiveInf_def (L := M)]
  refine le_csInf ?_ ?_
  · let _ : FiniteDimensional F (⊥ : IntermediateField F (AlgebraicClosure F)) := inferInstance
    let _ : NumberField (⊥ : IntermediateField F (AlgebraicClosure F)) :=
      numberField_of_finiteDimensional (K := F)
    exact ⟨_, ⊥, inferInstance, rfl⟩
  · rintro r ⟨F', hfinF', rfl⟩
    let _ : NumberField F' := numberField_of_finiteDimensional (K := F) (E := F')
    let _ : Algebra K F' := ((algebraMap F F').comp (algebraMap K F)).toAlgebra
    have _ : IsScalarTower K F F' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    rw [rationalSuccessiveInfimum_def]
    refine le_csInf ?_ ?_
    · obtain ⟨t, ht, htop⟩ := exists_twistedHeightSpan_eq_top
        (pullbackForms F F' M) (pullbackWeights F F' cM) 2
      refine ⟨t, ht, ?_⟩
      rw [htop, finrank_top, Module.finrank_fin_fun]; omega
    · rintro r₀ ⟨hr₀, hdim⟩
      have hnotbot : ¬ twistedHeightSpan (pullbackForms F F' M)
          (pullbackWeights F F' cM) 2 r₀ ≤ ⊥ := by
        intro hle
        have h0 : Module.finrank F'
            (twistedHeightSpan (pullbackForms F F' M) (pullbackWeights F F' cM) 2 r₀) = 0 := by
          rw [le_bot_iff.mp hle, finrank_bot]
        omega
      rw [twistedHeightSpan_le] at hnotbot
      push Not at hnotbot
      obtain ⟨v, hv_le, hv_ne⟩ := hnotbot
      have hv_ne0 : v ≠ 0 := by simpa using hv_ne
      have hv_eq : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
      let z : Fin (m + 1) → F' := Fin.cons (v 0) (v 1 • (algebraMap F F' ∘ y))
      have hz_ne : z ≠ 0 := by
        intro hz0
        apply hv_ne0
        have h0 : v 0 = 0 := by simpa [z] using congrFun hz0 0
        have h1 : v 1 = 0 := by
          obtain ⟨k, hk⟩ := Function.ne_iff.mp hy
          have hzk : v 1 * algebraMap F F' (y k) = 0 := by simpa [z] using congrFun hz0 k.succ
          exact (mul_eq_zero.mp hzk).resolve_right ((map_ne_zero (algebraMap F F')).mpr hk)
        funext i; fin_cases i <;> assumption
      have hz_le : twistedHeight (pullbackForms K F' L) (pullbackWeights K F' c) Q z ≤
          2 * r₀ := by
        calc twistedHeight (pullbackForms K F' L) (pullbackWeights K F' c) Q z
            ≤ 2 * twistedHeight (pullbackForms F F' M) (pullbackWeights F F' cM) 2
                ![v 0, v 1] :=
              twistedHeight_cons_le_two_mul_twoPlane hL hLfin hc hQ hpiv hpiv0 hy (v 0) (v 1)
          _ = 2 * twistedHeight (pullbackForms F F' M) (pullbackWeights F F' cM) 2 v := by
              rw [← hv_eq]
          _ ≤ 2 * r₀ := mul_le_mul_of_nonneg_left hv_le zero_le_two
      have hli1 : LinearIndependent F' (fun _ : Fin 1 ↦ z) := by
        rw [Fintype.linearIndependent_iff]
        intro g hg i; fin_cases i
        obtain ⟨k, hk⟩ := Function.ne_iff.mp hz_ne
        have hgk : g 0 * z k = 0 := by simpa using congrFun hg k
        exact (mul_eq_zero.mp hgk).resolve_right hk
      have hl1_z := absSuccessiveInf_le_of_linearIndependent hL hLfin hc hQ
        (show 1 ≤ m + 1 by omega) hli1 (by linarith) (fun _ ↦ hz_le)
      linarith

omit [NumberField K] in
/-- Embeds a finite intermediate field `F' / F` (inside `AlgebraicClosure F`) into
`AlgebraicClosure K` as a finite intermediate field `E' / K` extending `F`. -/
private theorem exists_embed_over_intermediateField
    (F : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K F]
    (F' : IntermediateField F (AlgebraicClosure F)) [FiniteDimensional F F'] :
    ∃ (E' : IntermediateField K (AlgebraicClosure K)) (_ : FiniteDimensional K E')
      (hFE' : F ≤ E'),
      let _ : Algebra F E' := (IntermediateField.inclusion hFE').toRingHom.toAlgebra
      Nonempty (F' →ₐ[F] E') := by
  let ψ : AlgebraicClosure F →ₐ[F] AlgebraicClosure K := IsAlgClosed.lift
  let φ : F' →ₐ[F] AlgebraicClosure K := ψ.comp F'.val
  let EF' : IntermediateField F (AlgebraicClosure K) := φ.fieldRange
  let e : F' ≃ₐ[F] EF' := AlgEquiv.ofInjectiveField φ
  let E' : IntermediateField K (AlgebraicClosure K) := EF'.restrictScalars K
  have hFE' : F ≤ E' := fun a ha ↦ by
    change a ∈ (EF' : Set (AlgebraicClosure K))
    exact ⟨algebraMap F F' ⟨a, ha⟩, φ.commutes ⟨a, ha⟩⟩
  have _ : FiniteDimensional F EF' := e.toLinearEquiv.finiteDimensional
  have hfinE' : FiniteDimensional K E' := by
    have _ : FiniteDimensional K EF' := Module.Finite.trans F EF'
    exact LinearEquiv.finiteDimensional
      ({ toFun := fun x ↦ ⟨x.val, x.property⟩
         invFun := fun x ↦ ⟨x.val, x.property⟩
         map_add' := fun _ _ ↦ rfl
         map_smul' := fun _ _ ↦ rfl } : EF' ≃ₗ[K] E')
  let _ : Algebra F E' := (IntermediateField.inclusion hFE').toRingHom.toAlgebra
  refine ⟨E', hfinE', hFE', ⟨{
    toFun := fun x ↦ ⟨φ x, ⟨x, rfl⟩⟩
    map_one' := Subtype.ext (map_one φ)
    map_mul' := fun x y ↦ Subtype.ext (map_mul φ x y)
    map_zero' := Subtype.ext (map_zero φ)
    map_add' := fun x y ↦ Subtype.ext (map_add φ x y)
    commutes' := fun a ↦ Subtype.ext (φ.commutes a) }⟩⟩

/-- Given a nonzero vector `y : Fin m → F` over a finite extension `F / K`, lifts `y` to a vector
`Fin.cons t y` over a further finite extension `E' / F` inside `AlgebraicClosure K` whose twisted
height is bounded by `16 * (1 + ε) ^ 2` times the quotient twisted height of `y`. -/
private theorem exists_lift_vector_twistedHeight_le {m : ℕ}
    {L : Place K → Fin (m + 1) → Fin (m + 1) → K} (hL : ∀ v, LinearIndependent K (L v))
    (hLfin : (Set.range L).Finite) {c : Place K → Fin (m + 1) → ℝ} (hc : HasFiniteSupport c)
    {Q : ℝ} (hQ : 0 < Q) {ε : ℝ} (hε : 0 < ε)
    (he₀ : twistedHeight L c Q (Pi.single 0 1) ≤ (1 + ε) * absSuccessiveInf L c Q 1)
    {piv : Place K → Fin (m + 1)}
    (hpiv : ∀ v i, normAbs v (L v i 0) * Q ^ (-c v i) ≤
      normAbs v (L v (piv v) 0) * Q ^ (-c v (piv v)))
    (hpiv0 : ∀ v, L v (piv v) 0 ≠ 0)
    (F : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K F]
    (y : Fin m → F) (hy : y ≠ 0) :
    let _ : NumberField F := numberField_of_finiteDimensional (K := K) (E := F)
    ∃ (E' : IntermediateField K (AlgebraicClosure K)) (_ : FiniteDimensional K E')
      (hFE' : F ≤ E'),
      let _ : NumberField E' := numberField_of_finiteDimensional (K := K) (E := E')
      ∃ t : E',
        twistedHeight (pullbackForms K E' L) (pullbackWeights K E' c) Q
          (Fin.cons t (fun k ↦ IntermediateField.inclusion hFE' (y k))) ≤
          16 * (1 + ε) ^ 2 *
            twistedHeight (pullbackForms K F (quotForms L piv))
              (pullbackWeights K F (quotWeights c piv)) Q y := by
  classical
  let _ : NumberField F := numberField_of_finiteDimensional (K := K) (E := F)
  let M := twoPlaneForms L piv y
  let cM := twoPlaneWeights L c Q piv y
  have hM := linearIndependent_twoPlaneForms L piv y
  have hMfin := finite_range_twoPlaneForms hLfin piv y
  have hcM := hasFiniteSupport_twoPlaneWeights hL hLfin hc hpiv0 Q hy
  have hΔM := twistedDelta_twoPlane hL hLfin hc hQ hpiv0 hy
  have hl1_le := absSuccessiveInf_le_two_mul_twoPlane hL hLfin hc hQ hpiv hpiv0 F y hy
  -- Apply `absSuccessiveInf_two_mul_le` to `(M, cM, 2)` to bound `λ₂(M, cM, 2)`.
  have hRT2 := absSuccessiveInf_two_mul_le hM hMfin hcM zero_lt_two
  rw [hΔM] at hRT2
  have hM1_pos : 0 < absSuccessiveInf M cM 2 1 :=
    absSuccessiveInf_pos hM hMfin hcM zero_lt_two one_pos (by omega)
  let Hy : ℝ := twistedHeight (pullbackForms K F (quotForms L piv))
    (pullbackWeights K F (quotWeights c piv)) Q y
  have hHy_pos : 0 < Hy := twistedHeight_pos hQ
    (linearIndependent_pullbackForms K F (linearIndependent_quotForms hL hpiv0)) hy
  have hM2_le : absSuccessiveInf M cM 2 2 ≤ 8 * (1 + ε) * Hy := by
    have hprod : absSuccessiveInf M cM 2 1 * absSuccessiveInf M cM 2 2 ≤
        absSuccessiveInf M cM 2 1 * (8 * (1 + ε) * Hy) := by
      calc absSuccessiveInf M cM 2 1 * absSuccessiveInf M cM 2 2
          ≤ 4 * (twistedHeight L c Q (Pi.single 0 1) * Hy) := hRT2
        _ ≤ 4 * (((1 + ε) * absSuccessiveInf L c Q 1) * Hy) := by gcongr
        _ ≤ 4 * (((1 + ε) * (2 * absSuccessiveInf M cM 2 1)) * Hy) := by gcongr
        _ = absSuccessiveInf M cM 2 1 * (8 * (1 + ε) * Hy) := by ring
    exact le_of_mul_le_mul_left hprod hM1_pos
  -- Realize a 2-basis of `(M, cM, 2)` over `F' / F`, then rescale to `![t', 1]`.
  let B : ℝ := 8 * (1 + ε) ^ 2 * Hy
  have hltB : ∀ j : Fin 2, absSuccessiveInf M cM 2 (j.val + 1) < B := fun j ↦ by
    have hle := (absSuccessiveInf_mono M cM 2 (show j.val + 1 ≤ 2 by omega) le_rfl).trans hM2_le
    exact lt_of_le_of_lt hle (by dsimp only [B]; nlinarith [mul_pos hε hHy_pos])
  obtain ⟨F', hfinF', w, hwli, hwh⟩ := exists_extension_basis_twistedHeight_le hM hMfin hcM
    zero_lt_two hltB
  let _ : NumberField F' := numberField_of_finiteDimensional (K := F) (E := F')
  have hex_j : ∃ j : Fin 2, w j 1 ≠ 0 := by
    by_contra hall; push Not at hall
    have hdet0 : (Matrix.of w).det = 0 := by simp [Matrix.det_fin_two, hall 0, hall 1]
    have hunit : IsUnit (Matrix.of w) :=
      (Matrix.linearIndependent_row_iff_isUnit (A := Matrix.of w)).mp hwli
    exact ((Matrix.isUnit_iff_isUnit_det _).mp hunit).ne_zero hdet0
  obtain ⟨j, hj1⟩ := hex_j
  let t' : F' := w j 0 / w j 1
  have hwj_eq : w j = w j 1 • ![t', 1] := by
    funext i; fin_cases i
    · simp [t', mul_div_cancel₀ _ hj1]
    · simp
  have ht'_M : twistedHeight (pullbackForms F F' M) (pullbackWeights F F' cM) 2 ![t', 1] ≤ B := by
    have hsm := twistedHeight_smul (L := pullbackForms F F' M) (c := pullbackWeights F F' cM)
      (Q := 2) hj1 ![t', 1]
    rw [← hwj_eq] at hsm
    exact hsm.symm.le.trans (hwh j)
  obtain ⟨E', hfinE', hFE', ⟨eE'⟩⟩ := exists_embed_over_intermediateField F F'
  let _ : NumberField E' := numberField_of_finiteDimensional (K := K) (E := E')
  let _ : Algebra F E' := (IntermediateField.inclusion hFE').toRingHom.toAlgebra
  have _ : IsScalarTower K F E' := IsScalarTower.of_algebraMap_eq fun _ ↦ Subtype.ext rfl
  let _ : Algebra F' E' := eE'.toRingHom.toAlgebra
  have _ : IsScalarTower F F' E' := IsScalarTower.of_algebraMap_eq fun a ↦ (eE'.commutes a).symm
  let t : E' := eE' t'
  have ht_M : twistedHeight (pullbackForms F E' M) (pullbackWeights F E' cM) 2 ![t, 1] ≤ B := by
    have hvec : (![t, 1] : Fin 2 → E') = algebraMap F' E' ∘ ![t', 1] := by
      funext i; fin_cases i
      · rfl
      · exact (map_one eE').symm
    rw [hvec, ← pullbackForms_trans F F' E' M, ← pullbackWeights_trans F F' E' cM,
      twistedHeight_pullback F' E' (linearIndependent_pullbackForms F F' hM)
        (finite_range_pullbackForms F F' hMfin)
        (hasFiniteSupport_pullbackWeights F F' hcM) zero_lt_two]
    exact ht'_M
  refine ⟨E', hfinE', hFE', t, ?_⟩
  have h1 := twistedHeight_cons_le_two_mul_twoPlane (F' := E') hL hLfin hc hQ hpiv hpiv0 hy t 1
  simp only [one_smul] at h1
  calc twistedHeight (pullbackForms K E' L) (pullbackWeights K E' c) Q
          (Fin.cons t (fun k ↦ IntermediateField.inclusion hFE' (y k)))
      ≤ 2 * twistedHeight (pullbackForms F E' M) (pullbackWeights F E' cM) 2 ![t, 1] := h1
    _ ≤ 2 * B := mul_le_mul_of_nonneg_left ht_M zero_le_two
    _ = 16 * (1 + ε) ^ 2 * Hy := by dsimp only [B]; ring

end TwoPlaneLift

/-! ### General `n`-Dimensional Roy–Thunder Theorem -/

section RoyThunder

private theorem prod_absSuccessiveInf_step_aligned {K : Type*} [Field K] [NumberField K]
    {m : ℕ} {C Q : ℝ} (hQ : 0 < Q)
    (ih : ∀ (L' : Place K → Fin m → Fin m → K), (∀ v, LinearIndependent K (L' v)) →
      (Set.range L').Finite → ∀ (c' : Place K → Fin m → ℝ), HasFiniteSupport c' →
      ∏ j : Fin m, absSuccessiveInf L' c' Q (j.val + 1) ≤ C * twistedDelta L' c' Q)
    {L : Place K → Fin (m + 1) → Fin (m + 1) → K} (hL : ∀ v, LinearIndependent K (L v))
    (hLfin : (Set.range L).Finite) {c : Place K → Fin (m + 1) → ℝ} (hc : HasFiniteSupport c)
    {ε : ℝ} (hε : 0 < ε)
    (he₀ : twistedHeight L c Q (Pi.single 0 1) ≤ (1 + ε) * absSuccessiveInf L c Q 1) :
    ∏ j : Fin (m + 1), absSuccessiveInf L c Q (j.val + 1) ≤
      (1 + ε) ^ (3 * m) * (16 : ℝ) ^ m * C * twistedDelta L c Q := by
  classical
  let e₀ : Fin (m + 1) → K := Pi.single 0 1
  have he₀_ne : e₀ ≠ 0 := fun h ↦ one_ne_zero (α := K) (by simpa [e₀] using congrFun h 0)
  have hex_piv : ∀ v : Place K, ∃ i₀ : Fin (m + 1),
      ∀ i : Fin (m + 1), normAbs v (L v i 0) * Q ^ (-c v i) ≤
        normAbs v (L v i₀ 0) * Q ^ (-c v i₀) := fun v ↦
    Finite.exists_max fun i : Fin (m + 1) ↦ normAbs v (L v i 0) * Q ^ (-c v i)
  choose piv hpiv using hex_piv
  have hpiv0 : ∀ v : Place K, L v (piv v) 0 ≠ 0 := by
    intro v h0
    have hpos : 0 < twistedLocalHeight L c Q v e₀ := twistedLocalHeight_pos hQ (hL v) he₀_ne
    have hle : twistedLocalHeight L c Q v e₀ ≤ 0 := by
      rw [twistedLocalHeight_def]
      refine ciSup_le fun i ↦ ?_
      have hdot : L v i ⬝ᵥ e₀ = L v i 0 := by simp [e₀]
      rw [hdot]; exact (hpiv v i).trans (by simp [h0])
    linarith
  let L' := quotForms L piv
  let c' := quotWeights c piv
  have hL' : ∀ v, LinearIndependent K (L' v) := linearIndependent_quotForms hL hpiv0
  have hL'fin : (Set.range L').Finite := finite_range_quotForms hLfin piv
  have hc' : HasFiniteSupport c' := hasFiniteSupport_quotWeights hc piv
  have hΔ_eq : twistedDelta L' c' Q * twistedHeight L c Q e₀ = twistedDelta L c Q :=
    twistedDelta_quot_mul_twistedHeight_e0 hL hLfin hc hQ hpiv hpiv0
  have hih := ih L' hL' hL'fin c' hc'
  have hr : ∀ j : Fin m, absSuccessiveInf L' c' Q (j.val + 1) <
      (1 + ε) * absSuccessiveInf L' c' Q (j.val + 1) := fun j ↦ by
    have hpos := absSuccessiveInf_pos hL' hL'fin hc' hQ (Nat.succ_pos j.val) j.isLt
    nlinarith
  obtain ⟨F, hfinF, y, hyli, hyh⟩ :=
    exists_extension_basis_twistedHeight_le hL' hL'fin hc' hQ hr
  let _ : NumberField F := numberField_of_finiteDimensional (K := K) (E := F)
  have hlift : ∀ j : Fin m,
      ∃ (Ej : IntermediateField K (AlgebraicClosure K)) (_ : FiniteDimensional K Ej)
        (hFEj : F ≤ Ej),
        let _ : NumberField Ej := numberField_of_finiteDimensional (K := K) (E := Ej)
        ∃ t : Ej,
          twistedHeight (pullbackForms K Ej L) (pullbackWeights K Ej c) Q
            (Fin.cons t (fun k ↦ IntermediateField.inclusion hFEj (y j k))) ≤
            16 * (1 + ε) ^ 2 *
              twistedHeight (pullbackForms K F L') (pullbackWeights K F c') Q (y j) := fun j ↦
    exists_lift_vector_twistedHeight_le hL hLfin hc hQ hε he₀ hpiv hpiv0 F (y j) (hyli.ne_zero j)
  choose Ej hfinEj hFEj tj htj using hlift
  let E : IntermediateField K (AlgebraicClosure K) := F ⊔ ⨆ j : Fin m, Ej j
  have _ : FiniteDimensional K ↥(⨆ j : Fin m, Ej j) := compositum_finiteDimensional Ej hfinEj
  have _ : FiniteDimensional K E := IntermediateField.finiteDimensional_sup F (⨆ j : Fin m, Ej j)
  let _ : NumberField E := numberField_of_finiteDimensional (K := K) (E := E)
  let inclF : F →ₐ[K] E := IntermediateField.inclusion le_sup_left
  let inclj : ∀ j : Fin m, Ej j →ₐ[K] E :=
    fun j ↦ IntermediateField.inclusion ((le_iSup Ej j).trans le_sup_right)
  let basis : Fin (m + 1) → Fin (m + 1) → E :=
    Fin.cons (algebraMap K E ∘ e₀)
      (fun j ↦ Fin.cons (inclj j (tj j)) (fun k ↦ inclF (y j k)))
  have hbasis_li : LinearIndependent E basis := by
    have hdetY : (Matrix.of y).det ≠ 0 :=
      ((Matrix.isUnit_iff_isUnit_det _).mp
        ((Matrix.linearIndependent_row_iff_isUnit (A := Matrix.of y)).mp hyli)).ne_zero
    have hdetB : (Matrix.of basis).det = inclF (Matrix.of y).det := by
      rw [Matrix.det_succ_row_zero, Finset.sum_eq_single (0 : Fin (m + 1))]
      · have h00 : Matrix.of basis 0 0 = 1 := by simp [basis, e₀]
        have hsub : (Matrix.of basis).submatrix Fin.succ (0 : Fin (m + 1)).succAbove =
            inclF.toRingHom.mapMatrix (Matrix.of y) := by
          ext j k; simp [basis]
        rw [h00, hsub, ← RingHom.map_det]; simp
      · intro k _ hk
        have h0k : Matrix.of basis 0 k = 0 := by simp [basis, e₀, Pi.single_eq_of_ne hk]
        simp [h0k]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hdetB_ne : (Matrix.of basis).det ≠ 0 := by
      rw [hdetB]; exact (map_ne_zero inclF).mpr hdetY
    exact (Matrix.linearIndependent_row_iff_isUnit (A := Matrix.of basis)).mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdetB_ne))
  have hH0 : twistedHeight (pullbackForms K E L) (pullbackWeights K E c) Q (basis 0) =
      twistedHeight L c Q e₀ := by
    simpa [basis] using twistedHeight_pullback K E hL hLfin hc hQ e₀
  have hHj : ∀ j : Fin m,
      twistedHeight (pullbackForms K E L) (pullbackWeights K E c) Q (basis j.succ) ≤
        16 * (1 + ε) ^ 2 *
          twistedHeight (pullbackForms K F L') (pullbackWeights K F c') Q (y j) := by
    intro j
    have _ := hfinEj j
    let _ : NumberField (Ej j) := numberField_of_finiteDimensional (K := K) (E := Ej j)
    let _ : Algebra (Ej j) E := (inclj j).toRingHom.toAlgebra
    have _ : IsScalarTower K (Ej j) E := IsScalarTower.of_algebraMap_eq fun x ↦ by
      change algebraMap K E x = inclj j (algebraMap K (Ej j) x)
      exact ((inclj j).commutes x).symm
    have hvec : basis j.succ =
        algebraMap (Ej j) E ∘
          Fin.cons (tj j) (fun k ↦ IntermediateField.inclusion (hFEj j) (y j k)) := by
      ext i; refine Fin.cases rfl (fun _ ↦ rfl) i
    rw [hvec, ← pullbackForms_trans K (Ej j) E L, ← pullbackWeights_trans K (Ej j) E c,
      twistedHeight_pullback (Ej j) E (linearIndependent_pullbackForms K (Ej j) hL)
        (finite_range_pullbackForms K (Ej j) hLfin)
        (hasFiniteSupport_pullbackWeights K (Ej j) hc) hQ]
    exact htj j
  have hprod_y : ∏ j : Fin m,
      twistedHeight (pullbackForms K F L') (pullbackWeights K F c') Q (y j) ≤
      (1 + ε) ^ m * C * twistedDelta L' c' Q := by
    calc ∏ j : Fin m, twistedHeight (pullbackForms K F L') (pullbackWeights K F c') Q (y j)
        ≤ ∏ j : Fin m, ((1 + ε) * absSuccessiveInf L' c' Q (j.val + 1)) :=
          Finset.prod_le_prod_of_nonneg_of_le (fun j _ ↦ twistedHeight_nonneg hQ.le _)
            (fun j _ ↦ hyh j)
      _ = (1 + ε) ^ m * ∏ j : Fin m, absSuccessiveInf L' c' Q (j.val + 1) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ (1 + ε) ^ m * (C * twistedDelta L' c' Q) :=
          mul_le_mul_of_nonneg_left hih (by positivity)
      _ = (1 + ε) ^ m * C * twistedDelta L' c' Q := by ring
  calc ∏ j : Fin (m + 1), absSuccessiveInf L c Q (j.val + 1)
      ≤ ∏ j : Fin (m + 1),
          twistedHeight (pullbackForms K E L) (pullbackWeights K E c) Q (basis j) :=
        prod_absSuccessiveInf_le_prod_twistedHeight hL hLfin hc hQ hbasis_li
    _ = twistedHeight (pullbackForms K E L) (pullbackWeights K E c) Q (basis 0) *
          ∏ j : Fin m,
            twistedHeight (pullbackForms K E L) (pullbackWeights K E c) Q (basis j.succ) :=
        Fin.prod_univ_succ _
    _ ≤ twistedHeight L c Q e₀ *
          ∏ j : Fin m, (16 * (1 + ε) ^ 2 *
            twistedHeight (pullbackForms K F L') (pullbackWeights K F c') Q (y j)) := by
        rw [hH0]
        refine mul_le_mul_of_nonneg_left ?_ (twistedHeight_nonneg hQ.le e₀)
        exact Finset.prod_le_prod_of_nonneg_of_le (fun j _ ↦ twistedHeight_nonneg hQ.le _)
          (fun j _ ↦ hHj j)
    _ = twistedHeight L c Q e₀ * (16 * (1 + ε) ^ 2) ^ m *
          ∏ j : Fin m, twistedHeight (pullbackForms K F L') (pullbackWeights K F c') Q (y j) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          mul_assoc]
    _ ≤ twistedHeight L c Q e₀ * (16 * (1 + ε) ^ 2) ^ m *
          ((1 + ε) ^ m * C * twistedDelta L' c' Q) :=
        mul_le_mul_of_nonneg_left hprod_y
          (mul_nonneg (twistedHeight_nonneg hQ.le e₀) (by positivity))
    _ = (1 + ε) ^ (3 * m) * (16 : ℝ) ^ m * C *
          (twistedDelta L' c' Q * twistedHeight L c Q e₀) := by
        rw [mul_pow, ← pow_mul]
        have hexp : (1 + ε) ^ (2 * m) * (1 + ε) ^ m = (1 + ε) ^ (3 * m) := by
          rw [← pow_add]; congr 1; omega
        calc twistedHeight L c Q e₀ * ((16 : ℝ) ^ m * (1 + ε) ^ (2 * m)) *
              ((1 + ε) ^ m * C * twistedDelta L' c' Q)
            = ((1 + ε) ^ (2 * m) * (1 + ε) ^ m) * (16 : ℝ) ^ m * C *
                (twistedDelta L' c' Q * twistedHeight L c Q e₀) := by ring
          _ = (1 + ε) ^ (3 * m) * (16 : ℝ) ^ m * C *
                (twistedDelta L' c' Q * twistedHeight L c Q e₀) := by rw [hexp]
    _ = (1 + ε) ^ (3 * m) * (16 : ℝ) ^ m * C * twistedDelta L c Q := by rw [hΔ_eq]

/-- **Sharp `n`-dimensional Roy–Thunder theorem**: the product of the `n` absolute successive
infima of any `n`-dimensional twisted height system over a number field is at most
`16 ^ (n * (n - 1) / 2) * twistedDelta L c Q`. -/
theorem prod_absSuccessiveInf_le_sixteen_pow {K : Type*} [Field K] [NumberField K] {n : ℕ}
    {L : Place K → Fin n → Fin n → K} (hL : ∀ v, LinearIndependent K (L v))
    (hLfin : (Set.range L).Finite) {c : Place K → Fin n → ℝ} (hc : HasFiniteSupport c)
    {Q : ℝ} (hQ : 0 < Q) :
    ∏ j : Fin n, absSuccessiveInf L c Q (j.val + 1) ≤
      (16 : ℝ) ^ (n * (n - 1) / 2) * twistedDelta L c Q := by
  induction n generalizing K with
  | zero =>
    rw [Fin.prod_univ_zero, twistedDelta_def, deltaL_def]
    simp
  | succ m ih =>
    have hε : ∀ ε : ℝ, 0 < ε →
        ∏ j : Fin (m + 1), absSuccessiveInf L c Q (j.val + 1) ≤
          (1 + ε) ^ (3 * m) * (16 : ℝ) ^ ((m + 1) * m / 2) * twistedDelta L c Q := by
      intro ε hε_pos
      have hr : ∀ j : Fin (m + 1), absSuccessiveInf L c Q (j.val + 1) <
          (1 + ε) * absSuccessiveInf L c Q (j.val + 1) := fun j ↦ by
        have hpos := absSuccessiveInf_pos hL hLfin hc hQ (Nat.succ_pos j.val) j.isLt
        nlinarith
      obtain ⟨E₀, hfinE₀, b, hbli, hbh⟩ :=
        exists_extension_basis_twistedHeight_le hL hLfin hc hQ hr
      let _ : NumberField E₀ := numberField_of_finiteDimensional (K := K) (E := E₀)
      let L₀ := pullbackForms K E₀ L
      let c₀ := pullbackWeights K E₀ c
      let P : Matrix (Fin (m + 1)) (Fin (m + 1)) E₀ := (Matrix.of b)ᵀ
      have hP : IsUnit P := by
        have hB : IsUnit (Matrix.of b) :=
          (Matrix.linearIndependent_row_iff_isUnit (A := Matrix.of b)).mp hbli
        rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose]
        exact (Matrix.isUnit_iff_isUnit_det _).mp hB
      let L1 : Place E₀ → Fin (m + 1) → Fin (m + 1) → E₀ :=
        fun v i j ↦ (Matrix.of (L₀ v) * P) i j
      have hL₀ := linearIndependent_pullbackForms K E₀ hL
      have hL₀fin := finite_range_pullbackForms K E₀ hLfin
      have hc₀ := hasFiniteSupport_pullbackWeights K E₀ hc
      have hL1 := linearIndependent_mulMatrix hL₀ hP
      have hL1fin := finite_range_mulMatrix hL₀fin P
      have hPe₀ : P *ᵥ (Pi.single 0 1 : Fin (m + 1) → E₀) = b 0 := by
        funext i; simp [P, mulVec, dotProduct, Pi.single_apply]
      have he₀ : twistedHeight L1 c₀ Q (Pi.single 0 1) ≤
          (1 + ε) * absSuccessiveInf L1 c₀ Q 1 := by
        rw [twistedHeight_mulMatrix L₀ c₀ Q hP, hPe₀,
          absSuccessiveInf_mulMatrix L₀ c₀ Q hP,
          absSuccessiveInf_pullback hL hLfin hc hQ (show 1 ≤ m + 1 by omega)]
        exact hbh 0
      have hstep := prod_absSuccessiveInf_step_aligned (K := E₀)
        (C := (16 : ℝ) ^ (m * (m - 1) / 2)) hQ
        (fun _ hL' hL'fin _ hc' ↦ ih hL' hL'fin hc') hL1 hL1fin hc₀ hε_pos he₀
      have hprod_eq : ∏ j : Fin (m + 1), absSuccessiveInf L1 c₀ Q (j.val + 1) =
          ∏ j : Fin (m + 1), absSuccessiveInf L c Q (j.val + 1) := by
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        rw [absSuccessiveInf_mulMatrix L₀ c₀ Q hP, absSuccessiveInf_pullback hL hLfin hc hQ j.isLt]
      have hΔ_eq : twistedDelta L1 c₀ Q = twistedDelta L c Q := by
        rw [twistedDelta_mulMatrix L₀ c₀ Q hP, twistedDelta_pullback hL hLfin hc Q]
      have hexp : m + m * (m - 1) / 2 = (m + 1) * m / 2 := by
        rcases m with _ | k
        · simp
        · have h : (k + 1 + 1) * (k + 1) = (k + 1) * k + 2 * (k + 1) := by ring
          rw [Nat.add_sub_cancel, h, Nat.add_mul_div_left _ _ zero_lt_two, add_comm]
      rw [hprod_eq, hΔ_eq] at hstep
      refine hstep.trans_eq ?_
      rw [mul_assoc ((1 + ε) ^ (3 * m)), ← pow_add, hexp, mul_assoc]
    have hlim : Filter.Tendsto
        (fun ε : ℝ ↦ (1 + ε) ^ (3 * m) * (16 : ℝ) ^ ((m + 1) * m / 2) * twistedDelta L c Q)
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds ((16 : ℝ) ^ ((m + 1) * m / 2) * twistedDelta L c Q)) := by
      have hcont : Continuous (fun ε : ℝ ↦
          (1 + ε) ^ (3 * m) * (16 : ℝ) ^ ((m + 1) * m / 2) * twistedDelta L c Q) := by
        fun_prop
      simpa only [add_zero, one_pow, one_mul] using
        (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa only [Nat.add_sub_cancel] using
      ge_of_tendsto hlim
        (Filter.eventually_of_mem self_mem_nhdsWithin fun ε hε_pos ↦ hε ε hε_pos)

/-- **General `n`-dimensional Roy–Thunder theorem**: the product of the `n` absolute successive
infima of any `n`-dimensional twisted height system over a number field is at most
`32 ^ (n ^ 2) * twistedDelta L c Q`. -/
theorem prod_absSuccessiveInf_le {K : Type*} [Field K] [NumberField K] {n : ℕ}
    {L : Place K → Fin n → Fin n → K} (hL : ∀ v, LinearIndependent K (L v))
    (hLfin : (Set.range L).Finite) {c : Place K → Fin n → ℝ} (hc : HasFiniteSupport c)
    {Q : ℝ} (hQ : 0 < Q) :
    ∏ j : Fin n, absSuccessiveInf L c Q (j.val + 1) ≤
      (32 : ℝ) ^ (n ^ 2) * twistedDelta L c Q := by
  refine (prod_absSuccessiveInf_le_sixteen_pow hL hLfin hc hQ).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (twistedDelta_pos hL c hQ).le
  have hexp : n * (n - 1) / 2 ≤ n ^ 2 := by
    calc n * (n - 1) / 2 ≤ n * (n - 1) := Nat.div_le_self _ _
      _ ≤ n * n := Nat.mul_le_mul_left n (Nat.sub_le n 1)
      _ = n ^ 2 := (sq n).symm
  exact (pow_le_pow_left₀ (by norm_num) (by norm_num : (16 : ℝ) ≤ 32) _).trans
    (pow_le_pow_right₀ (by norm_num) hexp)

/-- **Extension-basis Roy–Thunder corollary**: for every `ε > 0`, there exist a finite extension
`E / K` inside `AlgebraicClosure K` and an `E`-linearly independent basis `x` whose individual
heights are within `1 + ε` of the absolute successive infima and whose height product is at most
`(1 + ε) ^ n * 32 ^ (n ^ 2) * twistedDelta L c Q`. -/
theorem exists_extension_basis_prod_twistedHeight_le {K : Type*} [Field K] [NumberField K]
    {n : ℕ} {L : Place K → Fin n → Fin n → K} (hL : ∀ v, LinearIndependent K (L v))
    (hLfin : (Set.range L).Finite) {c : Place K → Fin n → ℝ} (hc : HasFiniteSupport c)
    {Q : ℝ} (hQ : 0 < Q) {ε : ℝ} (hε : 0 < ε) :
    ∃ (E : IntermediateField K (AlgebraicClosure K)) (_ : FiniteDimensional K E),
      let _ : NumberField E := numberField_of_finiteDimensional (K := K) (E := E)
      ∃ x : Fin n → Fin n → E,
        LinearIndependent E x ∧
        (∀ j : Fin n,
          twistedHeight (pullbackForms K E L) (pullbackWeights K E c) Q (x j) ≤
            (1 + ε) * absSuccessiveInf L c Q (j.val + 1)) ∧
        ∏ j : Fin n,
          twistedHeight (pullbackForms K E L) (pullbackWeights K E c) Q (x j) ≤
            (1 + ε) ^ n * (32 : ℝ) ^ (n ^ 2) * twistedDelta L c Q := by
  have hr : ∀ j : Fin n, absSuccessiveInf L c Q (j.val + 1) <
      (1 + ε) * absSuccessiveInf L c Q (j.val + 1) := fun j ↦ by
    have hpos := absSuccessiveInf_pos hL hLfin hc hQ (Nat.succ_pos j.val) j.isLt
    nlinarith
  obtain ⟨E, hfinE, x, hxli, hxh⟩ := exists_extension_basis_twistedHeight_le hL hLfin hc hQ hr
  let _ : NumberField E := numberField_of_finiteDimensional (K := K) (E := E)
  refine ⟨E, hfinE, x, hxli, hxh, ?_⟩
  calc ∏ j : Fin n, twistedHeight (pullbackForms K E L) (pullbackWeights K E c) Q (x j)
      ≤ ∏ j : Fin n, ((1 + ε) * absSuccessiveInf L c Q (j.val + 1)) :=
        Finset.prod_le_prod_of_nonneg_of_le (fun j _ ↦ twistedHeight_nonneg hQ.le _)
          (fun j _ ↦ hxh j)
    _ = (1 + ε) ^ n * ∏ j : Fin n, absSuccessiveInf L c Q (j.val + 1) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ ≤ (1 + ε) ^ n * ((32 : ℝ) ^ (n ^ 2) * twistedDelta L c Q) :=
        mul_le_mul_of_nonneg_left (prod_absSuccessiveInf_le hL hLfin hc hQ) (by positivity)
    _ = (1 + ε) ^ n * (32 : ℝ) ^ (n ^ 2) * twistedDelta L c Q := by ring

end RoyThunder

end TauCeti
