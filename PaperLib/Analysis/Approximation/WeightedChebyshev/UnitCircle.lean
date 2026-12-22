module

public import PaperLib.Analysis.Approximation.WeightedChebyshev.Alternation
public import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevKinds

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Weighted Chebyshev Polynomials on the Unit Circle, Pólya–Szegő, and Joukowsky Lift

This submodule develops the complex-analytic and unit-circle theory of weighted Chebyshev
polynomials and their relation to weighted Chebyshev problems on `[-1, 1]`:
* Real-coefficient symmetry and uniqueness on the unit circle `Metric.sphere (0 : ℂ) 1` for
  conjugate-symmetric weights (`Polynomial.exists_real_coeffs_of_isComplexWeightedChebyshev_sphere`,
  `Polynomial.eq_map_real_of_isComplexWeightedChebyshev_sphere`).
* Fejér's root-location theorem: all roots of a weighted Chebyshev polynomial on the unit circle
  lie in the closed unit disk `‖z₀‖ ≤ 1`
  (`Polynomial.norm_root_le_one_of_isComplexWeightedChebyshev_sphere`).
* Pólya–Szegő's theorem on the roots of conjugate-reciprocal combinations
  `z ^ m ∏ (z - a_k) + u ∏ (1 - star a_k * z)` (`Polynomial.polyaSzegoPoly`,
  `Polynomial.norm_eval_eq_one_of_isRoot_polyaSzegoPoly`,
  `Polynomial.norm_eval_eq_one_of_isRoot_polyaSzegoPoly_of_lt`).
* The polynomial Joukowsky lift `Polynomial.joukowskyLift` sending monic real polynomials of degree
  `n` on `[-1, 1]` to monic real polynomials of degree `2 * n` on `Metric.sphere (0 : ℂ) 1`
  (`Polynomial.joukowskyLift_monic`, `Polynomial.joukowskyLift_natDegree`,
  `Polynomial.norm_joukowskyLift_eval_of_mem_sphere`,
  `Polynomial.complexWeightedChebyshevNorm_sphere_le_joukowsky`,
  `Polynomial.joukowskyLift_mul`, `Polynomial.exists_joukowskyLift_of_sphere_roots`).
* Classical unweighted Chebyshev norm witnesses `2 ^ (1 - n)` on `[-1, 1]`
  (`Polynomial.weightedChebyshevNorm_one_Icc_pos`,
  `Polynomial.isWeightedChebyshev_one_Icc_monicChebyshevT`) and hypothesis-sharpness counterexamples
  (`Polynomial.not_unique_isWeightedChebyshev_zero_weight`,
  `Polynomial.not_unique_isWeightedChebyshev_singleton`).
-/

@[expose] public section

open Filter Metric Set Topology
open scoped Polynomial

namespace Polynomial

/-! ### 1. Conjugate Symmetry on the Unit Circle -/

section UnitCircleSymmetry

private lemma sphere_conj_mem {z : ℂ} (hz : z ∈ Metric.sphere (0 : ℂ) 1) :
    star z ∈ Metric.sphere (0 : ℂ) 1 := by
  simpa only [mem_sphere_iff_norm, sub_zero, norm_star] using hz

/-- For a continuous conjugate-symmetric weight `w : ℂ → ℝ` on the unit circle
`Metric.sphere (0 : ℂ) 1`, there exists a complex weighted Chebyshev polynomial of degree `n` with
real coefficients. -/
theorem exists_real_coeffs_of_isComplexWeightedChebyshev_sphere {w : ℂ → ℝ}
    (hw : ContinuousOn w (Metric.sphere (0 : ℂ) 1))
    (hw_sym : ∀ z ∈ Metric.sphere (0 : ℂ) 1, w (star z) = w z) (n : ℕ) :
    ∃ (P : ℂ[X]) (p : ℝ[X]), IsComplexWeightedChebyshev w (Metric.sphere (0 : ℂ) 1) n P ∧
      p.Monic ∧ p.natDegree = n ∧ P = p.map (algebraMap ℝ ℂ) := by
  obtain ⟨P₀, hP₀⟩ := exists_isComplexWeightedChebyshev (isCompact_sphere (0 : ℂ) 1) hw n
  obtain ⟨p, hp_mon, hp_deg, hmap⟩ := exists_real_poly_symmetrizeConjPoly hP₀.1 hP₀.2.1
  let P : ℂ[X] := symmetrizeConjPoly P₀
  have hP_mon : P.Monic := by
    change (symmetrizeConjPoly P₀).Monic
    rw [← hmap]
    exact hp_mon.map (algebraMap ℝ ℂ)
  have hP_deg : P.natDegree = n := by
    change (symmetrizeConjPoly P₀).natDegree = n
    rw [← hmap, natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective, hp_deg]
  have hsym_le := complexWeightedSupNorm_symmetrizeConjPoly_le
    (fun _ hz ↦ sphere_conj_mem hz) (fun z hz ↦ by rw [hw_sym z hz])
    (isCompact_sphere (0 : ℂ) 1) hw P₀
  have hmin_le := complexWeightedChebyshevNorm_le (w := w) (E := Metric.sphere (0 : ℂ) 1)
    hP_mon hP_deg
  have hP_norm : complexWeightedSupNorm w (Metric.sphere (0 : ℂ) 1) P =
      complexWeightedChebyshevNorm w (Metric.sphere (0 : ℂ) 1) n :=
    le_antisymm (hsym_le.trans_eq hP₀.2.2) hmin_le
  exact ⟨P, p, ⟨hP_mon, hP_deg, hP_norm⟩, hp_mon, hp_deg, hmap.symm⟩

/-- If `w : ℂ → ℝ` is continuous and conjugate-symmetric on `Metric.sphere (0 : ℂ) 1` and nonzero
at least `n` points on the unit circle, then the unique complex weighted Chebyshev polynomial of
degree `n` has real coefficients. -/
theorem eq_map_real_of_isComplexWeightedChebyshev_sphere {w : ℂ → ℝ}
    (hw : ContinuousOn w (Metric.sphere (0 : ℂ) 1))
    (hw_sym : ∀ z ∈ Metric.sphere (0 : ℂ) 1, w (star z) = w z) {n : ℕ}
    (hsupp : ∃ z : Fin n → ℂ, Function.Injective z ∧
      ∀ j, z j ∈ Metric.sphere (0 : ℂ) 1 ∧ w (z j) ≠ 0)
    {P : ℂ[X]} (hP : IsComplexWeightedChebyshev w (Metric.sphere (0 : ℂ) 1) n P) :
    ∃ p : ℝ[X], p.Monic ∧ p.natDegree = n ∧ P = p.map (algebraMap ℝ ℂ) := by
  obtain ⟨P', p, hP', hp_mon, hp_deg, hmap⟩ :=
    exists_real_coeffs_of_isComplexWeightedChebyshev_sphere hw hw_sym n
  have heq := eq_of_isComplexWeightedChebyshev (isCompact_sphere (0 : ℂ) 1) hw hsupp hP hP'
  exact ⟨p, hp_mon, hp_deg, heq.trans hmap⟩

/-- Non-real roots of `p.map (algebraMap ℝ ℂ)` come in complex conjugate pairs. -/
theorem isRoot_star_of_isRoot_map_real (p : ℝ[X]) {z : ℂ}
    (hz : (p.map (algebraMap ℝ ℂ)).IsRoot z) :
    (p.map (algebraMap ℝ ℂ)).IsRoot (star z) := by
  rw [IsRoot.def] at hz ⊢
  have hstar : ∀ q : ℝ[X], (q.map (algebraMap ℝ ℂ)).eval (star z) =
      star ((q.map (algebraMap ℝ ℂ)).eval z) := by
    intro q
    induction q using Polynomial.induction_on' with
    | add f g ihf ihg =>
        simp only [Polynomial.map_add, eval_add, star_add, ihf, ihg]
    | monomial m c =>
        simp [Complex.conj_ofReal]
  rw [hstar p, hz, star_zero]

end UnitCircleSymmetry

/-! ### 2. Fejér's Root-Location Theorem on the Unit Circle -/

section FejerDiskBound

/-- **Fejér's theorem on the unit circle**: if `w : ℂ → ℝ` is continuous on
`Metric.sphere (0 : ℂ) 1` and `0 < complexWeightedChebyshevNorm w (Metric.sphere (0 : ℂ) 1) n`
(in particular whenever `w` is nonzero at least `n + 1` points of `Metric.sphere (0 : ℂ) 1`),
then every complex root `z₀` of a complex weighted Chebyshev polynomial `P` of degree `n` satisfies
`‖z₀‖ ≤ 1`. -/
theorem norm_root_le_one_of_isComplexWeightedChebyshev_sphere {w : ℂ → ℝ}
    (hw : ContinuousOn w (Metric.sphere (0 : ℂ) 1)) {n : ℕ}
    (hpos : 0 < complexWeightedChebyshevNorm w (Metric.sphere (0 : ℂ) 1) n)
    {P : ℂ[X]} (hP : IsComplexWeightedChebyshev w (Metric.sphere (0 : ℂ) 1) n P)
    {z₀ : ℂ} (hroot : P.IsRoot z₀) : ‖z₀‖ ≤ 1 := by
  by_contra hlt
  rw [not_le] at hlt
  have hz₀_ne : z₀ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hlt; linarith
  obtain ⟨Q, hPQ⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
  have hQ_mon : Q.Monic := by
    have hlc : (X - C z₀).leadingCoeff * Q.leadingCoeff = P.leadingCoeff := by
      rw [← leadingCoeff_mul, ← hPQ]
    rw [(monic_X_sub_C z₀).leadingCoeff, one_mul, hP.1.leadingCoeff] at hlc
    exact hlc
  have hQ_deg : Q.natDegree + 1 = n := by
    have hnd : P.natDegree = (X - C z₀).natDegree + Q.natDegree := by
      rw [hPQ]; exact natDegree_mul' (by simp [hQ_mon.leadingCoeff])
    rw [hP.2.1, natDegree_X_sub_C] at hnd
    omega
  let w₀ : ℂ := (star z₀)⁻¹
  let P' : ℂ[X] := (X - C w₀) * Q
  have hP'_mon : P'.Monic := (monic_X_sub_C w₀).mul hQ_mon
  have hP'_deg : P'.natDegree = n := by
    rw [natDegree_mul' (by simp [hQ_mon.leadingCoeff]), natDegree_X_sub_C]
    omega
  have hpoint : ∀ z ∈ Metric.sphere (0 : ℂ) 1,
      |w z| * ‖P'.eval z‖ = ‖z₀‖⁻¹ * (|w z| * ‖P.eval z‖) := fun z hz ↦ by
    have hz1 : ‖z‖ = 1 := by simpa using hz
    have hz_mul : z * star z = 1 := by
      have hns := Complex.normSq_eq_norm_sq z
      rw [hz1, one_pow, Complex.normSq_apply] at hns
      apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> linarith
    have hstar_ne : star z₀ ≠ 0 := star_ne_zero.mpr hz₀_ne
    have hid : (z - w₀) * star z₀ = z * star (z₀ - z) := by
      calc (z - w₀) * star z₀ = z * star z₀ - 1 := by rw [sub_mul, inv_mul_cancel₀ hstar_ne]
        _ = z * star z₀ - z * star z := by rw [hz_mul]
        _ = z * star (z₀ - z) := by rw [star_sub, mul_sub]
    have hnorm_fac : ‖z₀‖ * ‖z - w₀‖ = ‖z - z₀‖ := by
      have h1 := congrArg norm hid
      rw [norm_mul, norm_mul, norm_star, hz1, one_mul, mul_comm, norm_star,
        norm_sub_rev z₀ z] at h1
      exact h1
    have hnorm_fac' : ‖z - w₀‖ = ‖z₀‖⁻¹ * ‖z - z₀‖ :=
      (eq_inv_mul_iff_mul_eq₀ (norm_ne_zero_iff.mpr hz₀_ne)).mpr hnorm_fac
    have hP'_eval : ‖P'.eval z‖ = ‖z₀‖⁻¹ * ‖P.eval z‖ := by
      rw [hPQ, eval_mul, eval_mul, eval_sub, eval_X, eval_C, eval_sub, eval_X, eval_C,
        norm_mul, norm_mul, hnorm_fac', mul_assoc]
    rw [hP'_eval]; ring
  set M : ℝ := complexWeightedChebyshevNorm w (Metric.sphere (0 : ℂ) 1) n
  have hP'_le : complexWeightedSupNorm w (Metric.sphere (0 : ℂ) 1) P' ≤ ‖z₀‖⁻¹ * M := by
    refine complexWeightedSupNorm_le (by positivity) fun z hz ↦ ?_
    rw [hpoint z hz]
    exact mul_le_mul_of_nonneg_left
      ((le_complexWeightedSupNorm_of_continuousOn
        (isCompact_sphere (0 : ℂ) 1) hw P hz).trans_eq hP.2.2)
      (by positivity)
  have hinv_lt : ‖z₀‖⁻¹ < 1 := inv_lt_one_of_one_lt₀ hlt
  have hstrict : complexWeightedSupNorm w (Metric.sphere (0 : ℂ) 1) P' < M := by
    calc complexWeightedSupNorm w (Metric.sphere (0 : ℂ) 1) P'
        ≤ ‖z₀‖⁻¹ * M := hP'_le
      _ < 1 * M := mul_lt_mul_of_pos_right hinv_lt hpos
      _ = M := one_mul M
  exact hstrict.not_ge (complexWeightedChebyshevNorm_le hP'_mon hP'_deg)

/-- **Fejér's theorem on the unit circle (nodal form)**: if `w : ℂ → ℝ` is continuous on
`Metric.sphere (0 : ℂ) 1` and nonzero at least `n + 1` points on `Metric.sphere (0 : ℂ) 1`, then
every complex root `z₀` of `P` with `IsComplexWeightedChebyshev w (Metric.sphere (0 : ℂ) 1) n P`
satisfies `‖z₀‖ ≤ 1`. -/
theorem norm_root_le_one_of_isComplexWeightedChebyshev_sphere_of_inj {w : ℂ → ℝ}
    (hw : ContinuousOn w (Metric.sphere (0 : ℂ) 1)) {n : ℕ}
    (hsupp : ∃ z : Fin (n + 1) → ℂ, Function.Injective z ∧
      ∀ j, z j ∈ Metric.sphere (0 : ℂ) 1 ∧ w (z j) ≠ 0)
    {P : ℂ[X]} (hP : IsComplexWeightedChebyshev w (Metric.sphere (0 : ℂ) 1) n P)
    {z₀ : ℂ} (hroot : P.IsRoot z₀) : ‖z₀‖ ≤ 1 := by
  refine norm_root_le_one_of_isComplexWeightedChebyshev_sphere hw ?_ hP hroot
  obtain ⟨z, hz_inj, hz_spec⟩ := hsupp
  by_contra hle
  have hM0 : complexWeightedChebyshevNorm w (Metric.sphere (0 : ℂ) 1) n = 0 :=
    le_antisymm (not_lt.mp hle) (complexWeightedChebyshevNorm_nonneg _ _ _)
  have hP_eval0 : ∀ j : Fin (n + 1), P.eval (z j) = 0 := fun j ↦ by
    have hle_sup := le_complexWeightedSupNorm_of_continuousOn
      (isCompact_sphere (0 : ℂ) 1) hw P (hz_spec j).1
    rw [hP.2.2, hM0] at hle_sup
    have hmul0 : |w (z j)| * ‖P.eval (z j)‖ = 0 :=
      le_antisymm hle_sup (by positivity)
    rcases mul_eq_zero.mp hmul0 with hw0 | hp0
    · exact False.elim ((hz_spec j).2 (abs_eq_zero.mp hw0))
    · exact norm_eq_zero.mp hp0
  have hsub : Finset.image z Finset.univ ⊆ P.roots.toFinset := fun a ha ↦ by
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp ha
    exact Multiset.mem_toFinset.mpr ((mem_roots hP.1.ne_zero).mpr (hP_eval0 k))
  have hcard : n + 1 ≤ P.roots.card := by
    calc n + 1 = (Finset.univ : Finset (Fin (n + 1))).card := (Finset.card_fin (n + 1)).symm
      _ = (Finset.image z Finset.univ).card := (Finset.card_image_of_injective _ hz_inj).symm
      _ ≤ P.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ P.roots.card := Multiset.toFinset_card_le P.roots
  have hle_deg : P.roots.card ≤ n := hP.2.1 ▸ card_roots' P
  omega

end FejerDiskBound

/-! ### 3. Pólya–Szegő Unit-Circle Root Theorem -/

section PolyaSzego

/-- The Pólya–Szegő conjugate-reciprocal combination
`X ^ m * ∏ k, (X - C (a k)) + C u * ∏ k, (1 - C (star (a k)) * X)`. -/
noncomputable def polyaSzegoPoly (m n : ℕ) (a : Fin n → ℂ) (u : ℂ) : ℂ[X] :=
  X ^ m * (∏ k : Fin n, (X - C (a k))) + C u * ∏ k : Fin n, (1 - C (star (a k)) * X)

/-- Definitional unfolding of `polyaSzegoPoly`. -/
theorem polyaSzegoPoly_def (m n : ℕ) (a : Fin n → ℂ) (u : ℂ) :
    polyaSzegoPoly m n a u =
      X ^ m * (∏ k : Fin n, (X - C (a k))) + C u * ∏ k : Fin n, (1 - C (star (a k)) * X) :=
  rfl

@[simp]
theorem polyaSzegoPoly_eval (m n : ℕ) (a : Fin n → ℂ) (u z : ℂ) :
    (polyaSzegoPoly m n a u).eval z =
      z ^ m * (∏ k : Fin n, (z - a k)) + u * ∏ k : Fin n, (1 - star (a k) * z) := by
  simp [polyaSzegoPoly, eval_prod]

/-- For `0 < m`, `polyaSzegoPoly m n a u` is monic. -/
theorem polyaSzegoPoly_monic_of_pos {m : ℕ} (hm : 0 < m) (n : ℕ) (a : Fin n → ℂ) (u : ℂ) :
    (polyaSzegoPoly m n a u).Monic := by
  have h1 : (X ^ m * ∏ k : Fin n, (X - C (a k))).Monic :=
    (monic_X_pow m).mul (monic_prod_of_monic _ _ fun k _ ↦ monic_X_sub_C (a k))
  have hdeg1 : (X ^ m * ∏ k : Fin n, (X - C (a k))).degree = ((m + n : ℕ) : WithBot ℕ) := by
    rw [degree_mul, degree_X_pow, degree_prod_of_monic _ _ fun k _ ↦ monic_X_sub_C (a k)]
    simp [Nat.cast_add]
  have hdeg2 : (C u * ∏ k : Fin n, (1 - C (star (a k)) * X)).degree ≤ (n : WithBot ℕ) := by
    refine ((degree_mul_le _ _).trans (add_le_add degree_C_le (degree_prod_le _ _))).trans ?_
    have hterm : ∀ k : Fin n, (1 - C (star (a k)) * X).degree ≤ 1 := fun k ↦
      (degree_sub_le _ _).trans (max_le (degree_one_le.trans zero_le_one)
        ((degree_mul_le (C (star (a k))) X).trans
          (by
            have h1 : (C (star (a k)) : ℂ[X]).degree + (X : ℂ[X]).degree ≤ (0 : WithBot ℕ) + 1 :=
              add_le_add degree_C_le degree_X_le
            simpa using h1)))
    have hsum : ∑ k : Fin n, (1 - C (star (a k)) * X).degree ≤ (n : WithBot ℕ) :=
      (Finset.sum_le_sum fun k _ ↦ hterm k).trans_eq (by simp)
    have hle := add_le_add (le_rfl : (0 : WithBot ℕ) ≤ 0) hsum
    simpa using hle
  refine h1.add_of_left (hdeg2.trans_lt ?_)
  rw [hdeg1]
  exact Nat.cast_lt.mpr (by omega)

/-- For `0 < m`, `(polyaSzegoPoly m n a u).natDegree = m + n`. -/
theorem polyaSzegoPoly_natDegree_of_pos {m : ℕ} (hm : 0 < m) (n : ℕ) (a : Fin n → ℂ) (u : ℂ) :
    (polyaSzegoPoly m n a u).natDegree = m + n := by
  have hmon : (X ^ m * ∏ k : Fin n, (X - C (a k))).Monic :=
    (monic_X_pow m).mul (monic_prod_of_monic _ _ fun k _ ↦ monic_X_sub_C (a k))
  have hdeg1 : (X ^ m * ∏ k : Fin n, (X - C (a k))).natDegree = m + n := by
    rw [natDegree_mul' (by simp [(monic_prod_of_monic _ _ fun k _ ↦
      monic_X_sub_C (a k)).leadingCoeff]), natDegree_X_pow,
      natDegree_prod_of_monic _ _ fun k _ ↦ monic_X_sub_C (a k)]
    simp
  have hdeg2 : (C u * ∏ k : Fin n, (1 - C (star (a k)) * X)).degree <
      (X ^ m * ∏ k : Fin n, (X - C (a k))).degree := by
    rw [degree_eq_natDegree hmon.ne_zero, hdeg1]
    refine ((degree_mul_le _ _).trans (add_le_add degree_C_le (degree_prod_le _ _))).trans_lt ?_
    have hterm : ∀ k : Fin n, (1 - C (star (a k)) * X).degree ≤ 1 := fun k ↦
      (degree_sub_le _ _).trans (max_le (degree_one_le.trans zero_le_one)
        ((degree_mul_le (C (star (a k))) X).trans
          (by
            have h1 : (C (star (a k)) : ℂ[X]).degree + (X : ℂ[X]).degree ≤ (0 : WithBot ℕ) + 1 :=
              add_le_add degree_C_le degree_X_le
            simpa using h1)))
    have hsum : ∑ k : Fin n, (1 - C (star (a k)) * X).degree ≤ (n : WithBot ℕ) :=
      (Finset.sum_le_sum fun k _ ↦ hterm k).trans_eq (by simp)
    have hlt : ((0 : WithBot ℕ) + ∑ k : Fin n, (1 - C (star (a k)) * X).degree) ≤ (n : WithBot ℕ) :=
      by simpa using hsum
    exact hlt.trans_lt (Nat.cast_lt.mpr (by omega))
  rw [polyaSzegoPoly, natDegree_add_eq_left_of_degree_lt hdeg2, hdeg1]

/-- Fundamental Blaschke squared-norm identity on `ℂ`:
`‖1 - star a * z‖^2 - ‖z - a‖^2 = (1 - ‖a‖^2) * (1 - ‖z‖^2)`. -/
theorem blaschke_norm_sq_sub (a z : ℂ) :
    ‖1 - star a * z‖ ^ 2 - ‖z - a‖ ^ 2 = (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have hre : (star a).re = a.re := rfl
  have him : (star a).im = -a.im := rfl
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
    Complex.mul_re, Complex.mul_im, hre, him]
  ring

/-- **Pólya–Szegő theorem** (`m ≥ 1`): if `‖a k‖ ≤ 1` for all `k`, `1 ≤ m`, and `‖u‖ = 1`, then
every complex root of `polyaSzegoPoly m n a u` lies on the unit circle `Metric.sphere (0 : ℂ) 1`. -/
theorem norm_eval_eq_one_of_isRoot_polyaSzegoPoly {m : ℕ} (hm : 1 ≤ m) {n : ℕ}
    {a : Fin n → ℂ} (ha : ∀ k, ‖a k‖ ≤ 1) {u : ℂ} (hu : ‖u‖ = 1)
    {z : ℂ} (hroot : (polyaSzegoPoly m n a u).IsRoot z) :
    z ∈ Metric.sphere (0 : ℂ) 1 := by
  rw [mem_sphere_iff_norm, sub_zero]
  rw [IsRoot.def, polyaSzegoPoly_eval] at hroot
  have heq : z ^ m * ∏ k : Fin n, (z - a k) = -(u * ∏ k : Fin n, (1 - star (a k) * z)) :=
    eq_neg_of_add_eq_zero_left hroot
  have hnorm_eq : ‖z‖ ^ m * ∏ k : Fin n, ‖z - a k‖ =
      ∏ k : Fin n, ‖1 - star (a k) * z‖ := by
    have h1 := congrArg norm heq
    simpa only [norm_mul, norm_neg, norm_pow, hu, one_mul, norm_prod] using h1
  rcases lt_trichotomy ‖z‖ 1 with hz_lt | hz_eq | hz_gt
  · have hprod_lt : ∏ k : Fin n, ‖z - a k‖ ≤ ∏ k : Fin n, ‖1 - star (a k) * z‖ := by
      refine Finset.prod_le_prod₀ (fun k _ ↦ norm_nonneg _) fun k _ ↦ ?_
      have hid := blaschke_norm_sq_sub (a k) z
      have h1a : 0 ≤ 1 - ‖a k‖ ^ 2 := by nlinarith [ha k, norm_nonneg (a k)]
      have h1z : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [hz_lt, norm_nonneg z]
      have hsq : ‖z - a k‖ ^ 2 ≤ ‖1 - star (a k) * z‖ ^ 2 := by nlinarith
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    have hprod_pos : 0 < ∏ k : Fin n, ‖1 - star (a k) * z‖ := by
      refine Finset.prod_pos fun k _ ↦ norm_pos_iff.mpr fun h0 ↦ ?_
      have hmul1 : star (a k) * z = 1 := (sub_eq_zero.mp h0).symm
      have hnm : ‖a k‖ * ‖z‖ = 1 := by simpa [norm_mul, norm_star] using congrArg norm hmul1
      nlinarith [ha k, norm_nonneg (a k), norm_nonneg z]
    have hpow_lt : ‖z‖ ^ m < 1 := pow_lt_one₀ (norm_nonneg z) hz_lt (by omega)
    have hmul_lt : ‖z‖ ^ m * ∏ k : Fin n, ‖z - a k‖ < ∏ k : Fin n, ‖1 - star (a k) * z‖ :=
      calc ‖z‖ ^ m * ∏ k : Fin n, ‖z - a k‖
          ≤ ‖z‖ ^ m * ∏ k : Fin n, ‖1 - star (a k) * z‖ :=
            mul_le_mul_of_nonneg_left hprod_lt (by positivity)
        _ < 1 * ∏ k : Fin n, ‖1 - star (a k) * z‖ :=
            mul_lt_mul_of_pos_right hpow_lt hprod_pos
        _ = ∏ k : Fin n, ‖1 - star (a k) * z‖ := one_mul _
    linarith
  · exact hz_eq
  · have hprod_le : ∏ k : Fin n, ‖1 - star (a k) * z‖ ≤ ∏ k : Fin n, ‖z - a k‖ := by
      refine Finset.prod_le_prod₀ (fun k _ ↦ norm_nonneg _) fun k _ ↦ ?_
      have hid := blaschke_norm_sq_sub (a k) z
      have h1a : 0 ≤ 1 - ‖a k‖ ^ 2 := by nlinarith [ha k, norm_nonneg (a k)]
      have h1z : 1 - ‖z‖ ^ 2 < 0 := by nlinarith [hz_gt, norm_nonneg z]
      have hsq : ‖1 - star (a k) * z‖ ^ 2 ≤ ‖z - a k‖ ^ 2 := by nlinarith
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    have hprod_pos : 0 < ∏ k : Fin n, ‖z - a k‖ := by
      refine Finset.prod_pos fun k _ ↦ norm_pos_iff.mpr fun h0 ↦ ?_
      have hza : z = a k := sub_eq_zero.mp h0
      linarith [ha k, hza ▸ hz_gt]
    have hpow_gt : 1 < ‖z‖ ^ m := one_lt_pow₀ hz_gt (by omega)
    have hmul_lt : ∏ k : Fin n, ‖1 - star (a k) * z‖ < ‖z‖ ^ m * ∏ k : Fin n, ‖z - a k‖ :=
      calc ∏ k : Fin n, ‖1 - star (a k) * z‖
          ≤ ∏ k : Fin n, ‖z - a k‖ := hprod_le
        _ = 1 * ∏ k : Fin n, ‖z - a k‖ := (one_mul _).symm
        _ < ‖z‖ ^ m * ∏ k : Fin n, ‖z - a k‖ := mul_lt_mul_of_pos_right hpow_gt hprod_pos
    linarith

/-- **Pólya–Szegő theorem** (`m = 0`): if `0 < n`, `‖a k‖ < 1` strictly for all `k`, and `‖u‖ = 1`,
then every complex root of `polyaSzegoPoly 0 n a u` lies on `Metric.sphere (0 : ℂ) 1`. -/
theorem norm_eval_eq_one_of_isRoot_polyaSzegoPoly_of_lt {n : ℕ} (hn : 0 < n)
    {a : Fin n → ℂ} (ha : ∀ k, ‖a k‖ < 1) {u : ℂ} (hu : ‖u‖ = 1)
    {z : ℂ} (hroot : (polyaSzegoPoly 0 n a u).IsRoot z) :
    z ∈ Metric.sphere (0 : ℂ) 1 := by
  rw [mem_sphere_iff_norm, sub_zero]
  rw [IsRoot.def, polyaSzegoPoly_eval] at hroot
  have heq : ∏ k : Fin n, (z - a k) = -(u * ∏ k : Fin n, (1 - star (a k) * z)) :=
    eq_neg_of_add_eq_zero_left (by simpa using hroot)
  have hnorm_eq : ∏ k : Fin n, ‖z - a k‖ = ∏ k : Fin n, ‖1 - star (a k) * z‖ := by
    have h1 := congrArg norm heq
    simpa only [norm_mul, norm_neg, hu, one_mul, norm_prod] using h1
  let k₀ : Fin n := ⟨0, hn⟩
  rcases lt_trichotomy ‖z‖ 1 with hz_lt | hz_eq | hz_gt
  · have hle : ∀ k : Fin n, ‖z - a k‖ ≤ ‖1 - star (a k) * z‖ := fun k ↦ by
      have hid := blaschke_norm_sq_sub (a k) z
      have h1a : 0 ≤ 1 - ‖a k‖ ^ 2 := by nlinarith [ha k, norm_nonneg (a k)]
      have h1z : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [hz_lt, norm_nonneg z]
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by nlinarith)
    have hstrict₀ : ‖z - a k₀‖ < ‖1 - star (a k₀) * z‖ := by
      have hid := blaschke_norm_sq_sub (a k₀) z
      have h1a : 0 < 1 - ‖a k₀‖ ^ 2 := by nlinarith [ha k₀, norm_nonneg (a k₀)]
      have h1z : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [hz_lt, norm_nonneg z]
      exact (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by nlinarith)
    have hrem : ∏ k ∈ Finset.univ.erase k₀, ‖z - a k‖ ≤
        ∏ k ∈ Finset.univ.erase k₀, ‖1 - star (a k) * z‖ :=
      Finset.prod_le_prod₀ (fun k _ ↦ norm_nonneg _) (fun k _ ↦ hle k)
    have hrem_pos : 0 < ∏ k ∈ Finset.univ.erase k₀, ‖1 - star (a k) * z‖ := by
      refine Finset.prod_pos fun k _ ↦ norm_pos_iff.mpr fun h0 ↦ ?_
      have hmul1 : star (a k) * z = 1 := (sub_eq_zero.mp h0).symm
      have hnm : ‖a k‖ * ‖z‖ = 1 := by simpa [norm_mul, norm_star] using congrArg norm hmul1
      nlinarith [ha k, norm_nonneg (a k), norm_nonneg z]
    have hprod_lt : ∏ k : Fin n, ‖z - a k‖ < ∏ k : Fin n, ‖1 - star (a k) * z‖ := by
      rw [← Finset.mul_prod_erase Finset.univ (fun k ↦ ‖z - a k‖) (Finset.mem_univ k₀),
        ← Finset.mul_prod_erase Finset.univ (fun k ↦ ‖1 - star (a k) * z‖) (Finset.mem_univ k₀)]
      exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hstrict₀ hrem (norm_nonneg _) hrem_pos
    linarith
  · exact hz_eq
  · have hle : ∀ k : Fin n, ‖1 - star (a k) * z‖ ≤ ‖z - a k‖ := fun k ↦ by
      have hid := blaschke_norm_sq_sub (a k) z
      have h1a : 0 ≤ 1 - ‖a k‖ ^ 2 := by nlinarith [ha k, norm_nonneg (a k)]
      have h1z : 1 - ‖z‖ ^ 2 < 0 := by nlinarith [hz_gt, norm_nonneg z]
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by nlinarith)
    have hstrict₀ : ‖1 - star (a k₀) * z‖ < ‖z - a k₀‖ := by
      have hid := blaschke_norm_sq_sub (a k₀) z
      have h1a : 0 < 1 - ‖a k₀‖ ^ 2 := by nlinarith [ha k₀, norm_nonneg (a k₀)]
      have h1z : 1 - ‖z‖ ^ 2 < 0 := by nlinarith [hz_gt, norm_nonneg z]
      exact (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by nlinarith)
    have hrem : ∏ k ∈ Finset.univ.erase k₀, ‖1 - star (a k) * z‖ ≤
        ∏ k ∈ Finset.univ.erase k₀, ‖z - a k‖ :=
      Finset.prod_le_prod₀ (fun k _ ↦ norm_nonneg _) (fun k _ ↦ hle k)
    have hrem_pos : 0 < ∏ k ∈ Finset.univ.erase k₀, ‖z - a k‖ := by
      refine Finset.prod_pos fun k _ ↦ norm_pos_iff.mpr fun h0 ↦ ?_
      have hza : z = a k := sub_eq_zero.mp h0
      linarith [ha k, hza ▸ hz_gt]
    have hprod_lt : ∏ k : Fin n, ‖1 - star (a k) * z‖ < ∏ k : Fin n, ‖z - a k‖ := by
      rw [← Finset.mul_prod_erase Finset.univ (fun k ↦ ‖1 - star (a k) * z‖) (Finset.mem_univ k₀),
        ← Finset.mul_prod_erase Finset.univ (fun k ↦ ‖z - a k‖) (Finset.mem_univ k₀)]
      exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hstrict₀ hrem (norm_nonneg _) hrem_pos
    linarith

/-- For real nodes `a k = (b k : ℂ)` and `u = -1`, `polyaSzegoPoly m n a (-1)` vanishes at `z = 1`,
and when `m + n` is even (e.g., `m = 1` and `n` odd) it also vanishes at `z = -1`. -/
theorem isRoot_one_polyaSzegoPoly_real (m n : ℕ) (b : Fin n → ℝ) :
    (polyaSzegoPoly m n (fun k ↦ (b k : ℂ)) (-1)).IsRoot 1 := by
  simp [IsRoot.def, polyaSzegoPoly_eval, Complex.conj_ofReal]

theorem isRoot_neg_one_polyaSzegoPoly_even_real {m n : ℕ} (hmn : Even (m + n)) (b : Fin n → ℝ) :
    (polyaSzegoPoly m n (fun k ↦ (b k : ℂ)) (-1)).IsRoot (-1) := by
  rw [IsRoot.def, polyaSzegoPoly_eval]
  have hprod : ∏ k : Fin n, ((-1 : ℂ) - (b k : ℂ)) =
      (-1 : ℂ) ^ n * ∏ k : Fin n, (1 + (b k : ℂ)) := by
    have hterm : ∀ k : Fin n, ((-1 : ℂ) - (b k : ℂ)) = (-1 : ℂ) * (1 + (b k : ℂ)) :=
      fun k ↦ by ring
    simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hprod2 : ∏ k : Fin n, (1 - star (b k : ℂ) * (-1 : ℂ)) =
      ∏ k : Fin n, (1 + (b k : ℂ)) := by
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    simp [Complex.conj_ofReal, add_comm]
  rw [hprod, hprod2, ← mul_assoc, ← pow_add, hmn.neg_one_pow, one_mul]
  ring

end PolyaSzego

/-! ### 4. Polynomial Joukowsky Lift and Unit-Circle-to-Interval Correspondence -/

section JoukowskyLift

/-- The degree-`2 * n` polynomial Joukowsky lift of a real polynomial `p` of degree `≤ n`, defined
by `J_n(p)(X) = ∑ k ≤ n, p.coeff k * (X ^ 2 + 1) ^ k * (2 * X) ^ (n - k)`. -/
noncomputable def joukowskyLift (n : ℕ) (p : ℝ[X]) : ℝ[X] :=
  ∑ k ∈ Finset.range (n + 1), C (p.coeff k) * (X ^ 2 + 1) ^ k * (2 * X) ^ (n - k)

/-- Definitional unfolding of `joukowskyLift`. -/
theorem joukowskyLift_def (n : ℕ) (p : ℝ[X]) :
    joukowskyLift n p =
      ∑ k ∈ Finset.range (n + 1), C (p.coeff k) * (X ^ 2 + 1) ^ k * (2 * X) ^ (n - k) :=
  rfl

@[simp]
theorem joukowskyLift_zero (p : ℝ[X]) : joukowskyLift 0 p = C (p.coeff 0) := by
  simp [joukowskyLift]

private lemma degree_joukowskyTerm_le (p : ℝ[X]) {n k : ℕ} (hk : k ≤ n) :
    (C (p.coeff k) * (X ^ 2 + 1) ^ k * (2 * X) ^ (n - k)).degree ≤ ((n + k : ℕ) : WithBot ℕ) := by
  have hd1 : (C (p.coeff k) * (X ^ 2 + 1) ^ k).degree ≤ ((2 * k : ℕ) : WithBot ℕ) := by
    refine ((degree_mul_le _ _).trans (add_le_add degree_C_le (degree_pow_le _ _))).trans ?_
    have h2 : (X ^ 2 + 1 : ℝ[X]).degree ≤ 2 :=
      (degree_add_le _ _).trans
        (max_le (degree_X_pow_le (n := 2)) (degree_one_le.trans zero_le_two))
    have hk2 : k • (X ^ 2 + 1 : ℝ[X]).degree ≤ ((2 * k : ℕ) : WithBot ℕ) :=
      (nsmul_le_nsmul_right h2 k).trans_eq (by simp [mul_comm])
    simpa using add_le_add (le_rfl : (0 : WithBot ℕ) ≤ 0) hk2
  have hd2 : ((2 * X : ℝ[X]) ^ (n - k)).degree ≤ ((n - k : ℕ) : WithBot ℕ) := by
    refine (degree_pow_le _ _).trans ?_
    have h2x : (2 * X : ℝ[X]) = C 2 * X := by
      rw [show (2 : ℝ[X]) = C (2 : ℝ) from rfl]
    have h1 : (2 * X : ℝ[X]).degree ≤ 1 := by
      rw [h2x]
      exact (degree_mul_le (C 2 : ℝ[X]) X).trans
        ((add_le_add degree_C_le degree_X_le).trans_eq (zero_add _))
    calc (n - k) • (2 * X : ℝ[X]).degree ≤ (n - k) • (1 : WithBot ℕ) :=
        nsmul_le_nsmul_right h1 (n - k)
      _ = ((n - k : ℕ) : WithBot ℕ) := by simp
  refine (degree_mul_le _ _).trans ?_
  calc (C (p.coeff k) * (X ^ 2 + 1) ^ k).degree + ((2 * X : ℝ[X]) ^ (n - k)).degree
      ≤ ((2 * k : ℕ) : WithBot ℕ) + ((n - k : ℕ) : WithBot ℕ) := add_le_add hd1 hd2
    _ = ((2 * k + (n - k) : ℕ) : WithBot ℕ) := by norm_cast
    _ ≤ ((n + k : ℕ) : WithBot ℕ) := by
      exact_mod_cast (by omega : 2 * k + (n - k) ≤ n + k)

/-- The Joukowsky lift `joukowskyLift n p` has degree at most `2 * n`. -/
theorem joukowskyLift_degree_le (n : ℕ) (p : ℝ[X]) :
    (joukowskyLift n p).degree ≤ ((2 * n : ℕ) : WithBot ℕ) := by
  refine (degree_sum_le _ _).trans (Finset.sup_le fun k hk ↦ ?_)
  have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  refine (degree_joukowskyTerm_le p hk_le).trans ?_
  exact_mod_cast (by omega : n + k ≤ 2 * n)

/-- The `2 * n` coefficient of `joukowskyLift n p` equals `p.coeff n`. -/
theorem joukowskyLift_coeff_two_mul (n : ℕ) (p : ℝ[X]) :
    (joukowskyLift n p).coeff (2 * n) = p.coeff n := by
  have hsum : (joukowskyLift n p).coeff (2 * n) = ∑ k ∈ Finset.range (n + 1),
      (C (p.coeff k) * (X ^ 2 + 1) ^ k * (2 * X) ^ (n - k)).coeff (2 * n) := by
    rw [joukowskyLift, ← Polynomial.lcoeff_apply, map_sum]; rfl
  rw [hsum, Finset.sum_eq_single n]
  · simp only [Nat.sub_self, pow_zero, mul_one, coeff_C_mul]
    have h1_lt_2 : (1 : ℝ[X]).degree < (X ^ 2 : ℝ[X]).degree := by
      rw [degree_one, degree_X_pow]; norm_num
    have hmon : (X ^ 2 + 1 : ℝ[X]).Monic := (monic_X_pow 2).add_of_left h1_lt_2
    have hdeg : (X ^ 2 + 1 : ℝ[X]).natDegree = 2 := by
      rw [natDegree_add_eq_left_of_degree_lt h1_lt_2, natDegree_X_pow]
    have hpow_deg : ((X ^ 2 + 1 : ℝ[X]) ^ n).natDegree = 2 * n := by
      rw [hmon.natDegree_pow, hdeg, mul_comm]
    rw [← hpow_deg, (hmon.pow n).coeff_natDegree, mul_one]
  · intro k hk hne
    have hk_lt : k < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hne
    refine coeff_eq_zero_of_degree_lt ((degree_joukowskyTerm_le p hk_lt.le).trans_lt ?_)
    exact_mod_cast (by omega : n + k < 2 * n)
  · intro h; exact False.elim (h (Finset.self_mem_range_succ n))

/-- The Joukowsky lift `joukowskyLift n p` of a monic real polynomial `p` of degree `n` is monic. -/
theorem joukowskyLift_monic {n : ℕ} {p : ℝ[X]} (hp : p.Monic) (hdeg : p.natDegree = n) :
    (joukowskyLift n p).Monic := by
  refine monic_of_natDegree_le_of_coeff_eq_one (2 * n)
    (natDegree_le_of_degree_le (joukowskyLift_degree_le n p)) ?_
  rw [joukowskyLift_coeff_two_mul, ← hdeg, hp.coeff_natDegree]

/-- The Joukowsky lift `joukowskyLift n p` of a monic real polynomial `p` of degree `n` has degree
`2 * n`. -/
theorem joukowskyLift_natDegree {n : ℕ} {p : ℝ[X]} (hp : p.Monic) (hdeg : p.natDegree = n) :
    (joukowskyLift n p).natDegree = 2 * n := by
  have hne : (joukowskyLift n p).coeff (2 * n) ≠ 0 := by
    rw [joukowskyLift_coeff_two_mul, ← hdeg, hp.coeff_natDegree]; exact one_ne_zero
  exact natDegree_eq_of_degree_eq_some
    (le_antisymm (joukowskyLift_degree_le n p) (le_degree_of_ne_zero hne))

/-- Complex evaluation identity for the Joukowsky lift: for `p.natDegree ≤ n` and `z ≠ 0`,
`(joukowskyLift n p).eval z = (2 * z) ^ n * p.eval ((z + z⁻¹) / 2)`. -/
theorem joukowskyLift_eval_complex {n : ℕ} {p : ℝ[X]} (hdeg : p.natDegree ≤ n)
    {z : ℂ} (hz : z ≠ 0) :
    ((joukowskyLift n p).map (algebraMap ℝ ℂ)).eval z =
      (2 * z) ^ n * (p.map (algebraMap ℝ ℂ)).eval ((z + z⁻¹) / 2) := by
  rw [eval_map, eval₂_eq_eval_map, joukowskyLift]
  simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_pow,
    Polynomial.map_C, Polynomial.map_X, Polynomial.map_one, Polynomial.map_ofNat]
  rw [← coe_evalRingHom z, map_sum]
  simp only [coe_evalRingHom, eval_mul, eval_pow, eval_add, eval_X, eval_one, eval_C, eval_ofNat]
  have hp_eq : (p.map (algebraMap ℝ ℂ)).eval ((z + z⁻¹) / 2) =
      ∑ k ∈ Finset.range (n + 1), (p.coeff k : ℂ) * ((z + z⁻¹) / 2) ^ k := by
    rw [eval_eq_sum_range' (lt_of_le_of_lt natDegree_map_le (Nat.lt_succ_of_le hdeg))]
    refine Finset.sum_congr rfl fun k _ ↦ by simp [coeff_map]
  rw [hp_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hterm : ((z ^ 2 + 1) ^ k * (2 * z) ^ (n - k) : ℂ) =
      (2 * z) ^ n * ((z + z⁻¹) / 2) ^ k := by
    have h1 : (2 * z : ℂ) ^ n = (2 * z) ^ k * (2 * z) ^ (n - k) := by
      rw [← pow_add, Nat.add_sub_cancel' hk_le]
    have h2 : z ^ 2 + 1 = (2 * z) * ((z + z⁻¹) / 2) := by field_simp [hz]
    rw [h1, h2, mul_pow]
    ring
  calc (algebraMap ℝ ℂ) (p.coeff k) * (z ^ 2 + 1) ^ k * (2 * z) ^ (n - k)
      = (p.coeff k : ℂ) * ((z ^ 2 + 1) ^ k * (2 * z) ^ (n - k)) := by simp [mul_assoc]
    _ = (p.coeff k : ℂ) * ((2 * z) ^ n * ((z + z⁻¹) / 2) ^ k) := by rw [hterm]
    _ = (2 * z) ^ n * ((p.coeff k : ℂ) * ((z + z⁻¹) / 2) ^ k) := by ring

/-- Unit-circle norm identity for the Joukowsky lift: for `p.natDegree ≤ n` and
`z ∈ Metric.sphere (0 : ℂ) 1`, `‖(joukowskyLift n p).eval z‖ = 2 ^ n * |p.eval z.re|`. -/
theorem norm_joukowskyLift_eval_of_mem_sphere {n : ℕ} {p : ℝ[X]} (hdeg : p.natDegree ≤ n)
    {z : ℂ} (hz : z ∈ Metric.sphere (0 : ℂ) 1) :
    ‖((joukowskyLift n p).map (algebraMap ℝ ℂ)).eval z‖ = 2 ^ n * |p.eval z.re| := by
  have hz1 : ‖z‖ = 1 := by simpa using hz
  have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz1]; exact one_ne_zero)
  rw [joukowskyLift_eval_complex hdeg hz_ne, norm_mul, norm_pow, norm_mul,
    show ‖(2 : ℂ)‖ = 2 by norm_num, hz1, mul_one]
  have hz_inv : z⁻¹ = star z := by
    refine inv_eq_of_mul_eq_one_right ?_
    have hns := Complex.normSq_eq_norm_sq z
    rw [hz1, one_pow, Complex.normSq_apply] at hns
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> linarith
  have hre : (z + z⁻¹) / 2 = (z.re : ℂ) := by
    rw [hz_inv]
    apply Complex.ext <;> simp
  rw [hre, eval_map, ← aeval_def]
  have hae : aeval (z.re : ℂ) p = ((p.eval z.re : ℝ) : ℂ) := by
    rw [← Complex.coe_algebraMap, aeval_algebraMap_apply_eq_algebraMap_eval]
  rw [hae, Complex.norm_real, Real.norm_eq_abs]

/-- Supremum-norm comparison between `[-1, 1]` and the unit circle under the Joukowsky lift. -/
theorem complexWeightedSupNorm_sphere_joukowskyLift_le {W : ℂ → ℝ} {w : ℝ → ℝ}
    {n : ℕ} {p : ℝ[X]}
    (hWw : ∀ z ∈ Metric.sphere (0 : ℂ) 1, |W z| ≤ |w z.re|)
    (hbdd : BddAbove ((fun x ↦ |w x * p.eval x|) '' Set.Icc (-1 : ℝ) 1))
    (hdeg : p.natDegree ≤ n) :
    complexWeightedSupNorm W (Metric.sphere (0 : ℂ) 1)
      ((joukowskyLift n p).map (algebraMap ℝ ℂ)) ≤
      2 ^ n * weightedSupNorm w (Set.Icc (-1 : ℝ) 1) p := by
  refine complexWeightedSupNorm_le (mul_nonneg (by positivity)
    (weightedSupNorm_nonneg w (Set.Icc (-1 : ℝ) 1) p)) fun z hz ↦ ?_
  rw [norm_joukowskyLift_eval_of_mem_sphere hdeg hz]
  have hz_re_Icc : z.re ∈ Set.Icc (-1 : ℝ) 1 :=
    abs_le.mp ((Complex.abs_re_le_norm z).trans_eq (by simpa using hz))
  have hle_sup : |w z.re| * |p.eval z.re| ≤ weightedSupNorm w (Set.Icc (-1 : ℝ) 1) p := by
    simpa [abs_mul] using le_weightedSupNorm hbdd hz_re_Icc
  calc |W z| * (2 ^ n * |p.eval z.re|)
      = 2 ^ n * (|W z| * |p.eval z.re|) := by ring
    _ ≤ 2 ^ n * (|w z.re| * |p.eval z.re|) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hWw z hz) (abs_nonneg _))
          (by positivity)
    _ ≤ 2 ^ n * weightedSupNorm w (Set.Icc (-1 : ℝ) 1) p :=
        mul_le_mul_of_nonneg_left hle_sup (by positivity)

/-- Upper bound for the degree-`2 * n` complex weighted Chebyshev constant on the unit circle in
terms of the degree-`n` real weighted Chebyshev constant on `[-1, 1]`. -/
theorem complexWeightedChebyshevNorm_sphere_le_joukowsky {W : ℂ → ℝ} {w : ℝ → ℝ}
    (hw : ContinuousOn w (Set.Icc (-1 : ℝ) 1))
    (hWw : ∀ z ∈ Metric.sphere (0 : ℂ) 1, |W z| ≤ |w z.re|) (n : ℕ) :
    complexWeightedChebyshevNorm W (Metric.sphere (0 : ℂ) 1) (2 * n) ≤
      2 ^ n * weightedChebyshevNorm w (Set.Icc (-1 : ℝ) 1) n := by
  obtain ⟨p, hp⟩ := exists_isWeightedChebyshev isCompact_Icc hw n
  have hJ_mon : ((joukowskyLift n p).map (algebraMap ℝ ℂ)).Monic :=
    (joukowskyLift_monic hp.1 hp.2.1).map (algebraMap ℝ ℂ)
  have hJ_deg : ((joukowskyLift n p).map (algebraMap ℝ ℂ)).natDegree = 2 * n := by
    rw [natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective,
      joukowskyLift_natDegree hp.1 hp.2.1]
  have hmin := complexWeightedChebyshevNorm_le (w := W) (E := Metric.sphere (0 : ℂ) 1) hJ_mon hJ_deg
  have hsup := complexWeightedSupNorm_sphere_joukowskyLift_le hWw
    (Polynomial.bddAbove_weightedSupNorm isCompact_Icc hw p) hp.2.1.le
  rw [hp.2.2] at hsup
  exact hmin.trans hsup

@[simp]
theorem joukowskyLift_X_sub_C (c : ℝ) :
    joukowskyLift 1 (X - C c) = X ^ 2 - C (2 * c) * X + 1 := by
  simp only [joukowskyLift, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.sub_zero, Nat.sub_self, pow_zero, pow_one, mul_one, coeff_sub, coeff_X_zero, coeff_C_zero,
    zero_sub, coeff_X_one, coeff_C_succ, sub_zero, map_neg, map_one, one_mul]
  rw [show (2 : ℝ[X]) * X = C 2 * X by rw [show (2 : ℝ[X]) = C (2 : ℝ) from rfl],
    show C (2 * c) = C c * C 2 from by rw [← map_mul, mul_comm]]
  ring

/-- Multiplicativity of the Joukowsky lift: for `p.natDegree ≤ n₁` and `q.natDegree ≤ n₂`,
`joukowskyLift (n₁ + n₂) (p * q) = joukowskyLift n₁ p * joukowskyLift n₂ q`. -/
theorem joukowskyLift_mul {n₁ n₂ : ℕ} {p q : ℝ[X]}
    (hp : p.natDegree ≤ n₁) (hq : q.natDegree ≤ n₂) :
    joukowskyLift (n₁ + n₂) (p * q) = joukowskyLift n₁ p * joukowskyLift n₂ q := by
  apply Polynomial.map_injective (algebraMap ℝ ℂ) (algebraMap ℝ ℂ).injective
  apply Polynomial.eq_of_infinite_eval_eq
  have hS : ({z : ℂ | z ≠ 0}).Infinite :=
    (Set.infinite_univ.sdiff (Set.finite_singleton (0 : ℂ))).mono
      fun z hz ↦ by simpa using hz.2
  refine hS.mono fun z hz ↦ ?_
  have hz0 : z ≠ 0 := hz
  have hpq : (p * q).natDegree ≤ n₁ + n₂ := (natDegree_mul_le).trans (add_le_add hp hq)
  simp only [Set.mem_ofPred_eq, Polynomial.map_mul, eval_mul]
  rw [joukowskyLift_eval_complex hpq hz0, joukowskyLift_eval_complex hp hz0,
    joukowskyLift_eval_complex hq hz0, pow_add, Polynomial.map_mul, eval_mul]
  ring

/-- **Joukowsky decomposition of unit-circle real polynomials**: if `P : ℝ[X]` is monic of degree
`2 * n`, all complex roots of `P.map (algebraMap ℝ ℂ)` lie on `Metric.sphere (0 : ℂ) 1`, and
`P` has no roots at `± 1`, then `P = joukowskyLift n p` for a monic real polynomial `p` of
degree `n` whose real roots all lie in `(-1, 1)`. -/
theorem exists_joukowskyLift_of_sphere_roots :
    ∀ (n : ℕ) (P : ℝ[X]), P.Monic → P.natDegree = 2 * n →
      (∀ z : ℂ, (P.map (algebraMap ℝ ℂ)).IsRoot z → z ∈ Metric.sphere (0 : ℂ) 1) →
      ¬ P.IsRoot 1 → ¬ P.IsRoot (-1) →
      ∃ p : ℝ[X], p.Monic ∧ p.natDegree = n ∧ P = joukowskyLift n p ∧
        ∀ x : ℝ, p.IsRoot x → x ∈ Set.Ioo (-1 : ℝ) 1
  | 0, P, hP_mon, hP_deg, _, _, _ => by
      have hP1 : P = 1 := Polynomial.eq_one_of_monic_natDegree_zero hP_mon (by simpa using hP_deg)
      exact ⟨1, monic_one, natDegree_one, by subst hP1; simp, fun x hx ↦ by simp at hx⟩
  | m + 1, P, hP_mon, hP_deg, hsphere, h1, hm1 => by
      let Pc : ℂ[X] := P.map (algebraMap ℝ ℂ)
      have hPc_deg : Pc.natDegree = 2 * m + 2 := by
        rw [natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective]; omega
      have hPc_deg_ne : Pc.degree ≠ 0 := fun h0 ↦ by
        have hnd : Pc.natDegree = 0 := natDegree_eq_zero_iff_degree_le_zero.mpr h0.le
        omega
      obtain ⟨z₀, hz₀⟩ := IsAlgClosed.exists_root Pc hPc_deg_ne
      have hz₀_norm : ‖z₀‖ = 1 := by simpa using hsphere z₀ hz₀
      have hz₀_im : z₀.im ≠ 0 := by
        intro him
        have hz₀_real : z₀ = (z₀.re : ℂ) := Complex.ext rfl (by simp [him])
        have habs1 : |z₀.re| = 1 := by
          rw [hz₀_real, Complex.norm_real, Real.norm_eq_abs] at hz₀_norm
          exact hz₀_norm
        have hP_re0 : P.IsRoot z₀.re := by
          rw [IsRoot.def]
          have hmap0 : ((P.eval z₀.re : ℝ) : ℂ) = 0 := by
            rw [IsRoot.def] at hz₀
            dsimp only [Pc] at hz₀
            rw [eval_map, hz₀_real, ← aeval_def] at hz₀
            simpa [← Complex.coe_algebraMap, aeval_algebraMap_apply_eq_algebraMap_eval] using hz₀
          exact Complex.ofReal_eq_zero.mp hmap0
        rcases abs_eq zero_le_one |>.mp habs1 with hr1 | hrm1
        · exact h1 (hr1 ▸ hP_re0)
        · exact hm1 (hrm1 ▸ hP_re0)
      let D : ℝ[X] := X ^ 2 - C (2 * z₀.re) * X + 1
      have hD_sub : (C (-(2 * z₀.re)) * X + 1 : ℝ[X]).degree < (X ^ 2 : ℝ[X]).degree := by
        rw [degree_X_pow]
        refine (degree_add_le _ _).trans_lt (max_lt ?_ (by simp))
        exact ((degree_mul_le _ _).trans (add_le_add degree_C_le degree_X_le)).trans_lt
          (by norm_num)
      have hD_eq : D = X ^ 2 + (C (-(2 * z₀.re)) * X + 1) := by
        simp only [D, map_neg, neg_mul]; ring
      have hD_mon : D.Monic := hD_eq ▸ (monic_X_pow 2).add_of_left hD_sub
      have hD_deg : D.natDegree = 2 := by
        rw [hD_eq, natDegree_add_eq_left_of_degree_lt hD_sub, natDegree_X_pow]
      have hD_map : D.map (algebraMap ℝ ℂ) = (X - C z₀) * (X - C (star z₀)) := by
        have hsum : z₀ + star z₀ = ((2 * z₀.re : ℝ) : ℂ) := by
          apply Complex.ext <;> simp
          ring
        have hmul : z₀ * star z₀ = 1 := by
          have hns := Complex.normSq_eq_norm_sq z₀
          rw [hz₀_norm, one_pow, Complex.normSq_apply] at hns
          apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> linarith
        calc D.map (algebraMap ℝ ℂ)
            = X ^ 2 - C (z₀ + star z₀) * X + C (z₀ * star z₀) := by
                simp only [D, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow,
                  Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, Polynomial.map_one,
                  hsum, hmul, Complex.coe_algebraMap, map_one]
          _ = (X - C z₀) * (X - C (star z₀)) := by
                rw [map_add, map_mul]; ring
      have hDc_dvd : (D.map (algebraMap ℝ ℂ)) ∣ Pc := by
        rw [hD_map]
        have hdvd1 : X - C z₀ ∣ Pc := Polynomial.dvd_iff_isRoot.mpr hz₀
        have hdvd2 : X - C (star z₀) ∣ Pc :=
          Polynomial.dvd_iff_isRoot.mpr (isRoot_star_of_isRoot_map_real P hz₀)
        have hcop : IsCoprime (X - C z₀) (X - C (star z₀)) := by
          have hne : z₀ - star z₀ ≠ 0 := fun h ↦ by
            have hconj : star z₀ = z₀ := (sub_eq_zero.mp h).symm
            have : -z₀.im = z₀.im := by simpa using congrArg Complex.im hconj
            exact hz₀_im (by linarith)
          refine ⟨-C (z₀ - star z₀)⁻¹, C (z₀ - star z₀)⁻¹, ?_⟩
          calc (-C (z₀ - star z₀)⁻¹) * (X - C z₀) + C (z₀ - star z₀)⁻¹ * (X - C (star z₀))
              = C ((z₀ - star z₀)⁻¹ * (z₀ - star z₀)) := by rw [map_mul, map_sub]; ring
            _ = 1 := by rw [inv_mul_cancel₀ hne, map_one]
        exact hcop.mul_dvd hdvd1 hdvd2
      let Q : ℝ[X] := P /ₘ D
      have hPQ : P = D * Q := by
        have hdiv := Polynomial.modByMonic_add_div P D
        have hmod_map : (P %ₘ D).map (algebraMap ℝ ℂ) = 0 := by
          have hdvd : D.map (algebraMap ℝ ℂ) ∣ (P %ₘ D).map (algebraMap ℝ ℂ) := by
            have hsub_eq : (P %ₘ D).map (algebraMap ℝ ℂ) =
                Pc - D.map (algebraMap ℝ ℂ) * Q.map (algebraMap ℝ ℂ) := by
              have hdiv_map := congrArg (Polynomial.map (algebraMap ℝ ℂ)) hdiv
              simp only [Polynomial.map_add, Polynomial.map_mul] at hdiv_map
              exact eq_sub_of_add_eq hdiv_map
            rw [hsub_eq]
            exact dvd_sub hDc_dvd (dvd_mul_right _ _)
          have hlt : ((P %ₘ D).map (algebraMap ℝ ℂ)).degree <
              (D.map (algebraMap ℝ ℂ)).degree := by
            rw [Polynomial.degree_map_eq_of_injective (algebraMap ℝ ℂ).injective,
              Polynomial.degree_map_eq_of_injective (algebraMap ℝ ℂ).injective]
            exact Polynomial.degree_modByMonic_lt P hD_mon
          exact Polynomial.eq_zero_of_dvd_of_degree_lt hdvd hlt
        have hmod0 : P %ₘ D = 0 :=
          (Polynomial.map_eq_zero_iff (algebraMap ℝ ℂ).injective).mp hmod_map
        rw [hmod0, zero_add] at hdiv
        exact hdiv.symm
      have hQ_mon : Q.Monic := by
        have hlc : D.leadingCoeff * Q.leadingCoeff = P.leadingCoeff := by
          rw [← leadingCoeff_mul, ← hPQ]
        rw [hD_mon.leadingCoeff, one_mul, hP_mon.leadingCoeff] at hlc
        exact hlc
      have hQ_deg : Q.natDegree = 2 * m := by
        have hnd : P.natDegree = D.natDegree + Q.natDegree := by
          rw [hPQ]; exact natDegree_mul hD_mon.ne_zero hQ_mon.ne_zero
        rw [hP_deg, hD_deg] at hnd
        omega
      have hQ_sphere : ∀ z : ℂ, (Q.map (algebraMap ℝ ℂ)).IsRoot z →
          z ∈ Metric.sphere (0 : ℂ) 1 := fun z hz ↦ by
        apply hsphere z
        rw [IsRoot.def, hPQ, Polynomial.map_mul, eval_mul, IsRoot.def.mp hz, mul_zero]
      have hQ1 : ¬ Q.IsRoot 1 := fun hq ↦
        h1 (by rw [IsRoot.def, hPQ, eval_mul, IsRoot.def.mp hq, mul_zero])
      have hQm1 : ¬ Q.IsRoot (-1) := fun hq ↦
        hm1 (by rw [IsRoot.def, hPQ, eval_mul, IsRoot.def.mp hq, mul_zero])
      obtain ⟨q, hq_mon, hq_deg, hQ_lift, hq_roots⟩ :=
        exists_joukowskyLift_of_sphere_roots m Q hQ_mon hQ_deg hQ_sphere hQ1 hQm1
      refine ⟨(X - C z₀.re) * q, (monic_X_sub_C z₀.re).mul hq_mon, ?_, ?_, fun x hx ↦ ?_⟩
      · rw [natDegree_mul' (by simp [hq_mon.leadingCoeff]), natDegree_X_sub_C, hq_deg]; ring
      · have hDJ : D = joukowskyLift 1 (X - C z₀.re) := (joukowskyLift_X_sub_C z₀.re).symm
        rw [hPQ, hQ_lift, hDJ, ← joukowskyLift_mul (natDegree_X_sub_C z₀.re).le hq_deg.le,
          add_comm 1 m]
      · rw [IsRoot.def, eval_mul, eval_sub, eval_X, eval_C] at hx
        rcases mul_eq_zero.mp hx with hx0 | hqx
        · have hx_eq : x = z₀.re := sub_eq_zero.mp hx0
          have hre_sq : z₀.re ^ 2 + z₀.im ^ 2 = 1 := by
            have hns := Complex.normSq_eq_norm_sq z₀
            rw [hz₀_norm, one_pow, Complex.normSq_apply] at hns
            nlinarith [sq z₀.re, sq z₀.im]
          have hre_lt : z₀.re ^ 2 < 1 := by nlinarith [sq_pos_of_ne_zero hz₀_im]
          rw [hx_eq]
          exact ⟨by nlinarith, by nlinarith⟩
        · exact hq_roots x hqx

end JoukowskyLift

/-! ### 5. Classical Unweighted Chebyshev Witness and Sharpness Counterexamples -/

section ConcreteWitnesses

/-- The unweighted uniform norm of `Polynomial.Chebyshev.monicChebyshevT ℝ n` on `[-1, 1]` equals
`((2 : ℝ) ^ (n - 1))⁻¹`. -/
theorem weightedSupNorm_one_Icc_monicChebyshevT (n : ℕ) :
    weightedSupNorm (fun _ ↦ 1) (Set.Icc (-1 : ℝ) 1) (Polynomial.Chebyshev.monicChebyshevT ℝ n) =
      ((2 : ℝ) ^ (n - 1))⁻¹ := by
  have hle : weightedSupNorm (fun _ ↦ 1) (Set.Icc (-1 : ℝ) 1)
      (Polynomial.Chebyshev.monicChebyshevT ℝ n) ≤ ((2 : ℝ) ^ (n - 1))⁻¹ := by
    refine weightedSupNorm_le (by positivity) fun x hx ↦ ?_
    rw [Polynomial.Chebyshev.monicChebyshevT_def, one_mul, eval_mul, eval_C, abs_mul,
      abs_of_pos (inv_pos.mpr (by positivity))]
    obtain ⟨θ, rfl⟩ : ∃ θ : ℝ, Real.cos θ = x := ⟨Real.arccos x, Real.cos_arccos hx.1 hx.2⟩
    have hcos : |(Polynomial.Chebyshev.T ℝ (n : ℤ)).eval (Real.cos θ)| ≤ 1 := by
      rw [Polynomial.Chebyshev.T_real_cos]; exact Real.abs_cos_le_one _
    calc ((2 : ℝ) ^ (n - 1))⁻¹ * |(Polynomial.Chebyshev.T ℝ (n : ℤ)).eval (Real.cos θ)|
        ≤ ((2 : ℝ) ^ (n - 1))⁻¹ * 1 := mul_le_mul_of_nonneg_left hcos (by positivity)
      _ = ((2 : ℝ) ^ (n - 1))⁻¹ := mul_one _
  have hge : ((2 : ℝ) ^ (n - 1))⁻¹ ≤
      weightedSupNorm (fun _ ↦ 1) (Set.Icc (-1 : ℝ) 1)
        (Polynomial.Chebyshev.monicChebyshevT ℝ n) := by
    have h1c : ContinuousOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Icc (-1 : ℝ) 1) := continuousOn_const
    have h1 := le_weightedSupNorm_of_continuousOn isCompact_Icc h1c
      (Polynomial.Chebyshev.monicChebyshevT ℝ n) (right_mem_Icc.mpr (by norm_num : (-1 : ℝ) ≤ 1))
    simpa [Polynomial.Chebyshev.monicChebyshevT_def, Polynomial.Chebyshev.T_eval_one] using h1
  exact le_antisymm hle hge

/-- `Polynomial.Chebyshev.monicChebyshevT ℝ n` is the unique weighted Chebyshev polynomial of
degree `n` on `[-1, 1]` for the constant weight `w = 1`. -/
theorem isWeightedChebyshev_one_Icc_monicChebyshevT (n : ℕ) :
    IsWeightedChebyshev (fun _ ↦ 1) (Set.Icc (-1 : ℝ) 1) n
      (Polynomial.Chebyshev.monicChebyshevT ℝ n) := by
  rcases eq_or_ne n 0 with rfl | hn
  · refine ⟨Polynomial.Chebyshev.monic_monicChebyshevT ℝ 0,
        Polynomial.Chebyshev.natDegree_monicChebyshevT ℝ 0, le_antisymm ?_ ?_⟩
    · refine le_weightedChebyshevNorm fun q hq hqdeg ↦ ?_
      have h1c : ContinuousOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Icc (-1 : ℝ) 1) := continuousOn_const
      have hq1 : q = 1 := eq_one_of_monic_natDegree_zero hq hqdeg
      simp [hq1]
    · exact weightedChebyshevNorm_le (Polynomial.Chebyshev.monic_monicChebyshevT ℝ 0)
        (Polynomial.Chebyshev.natDegree_monicChebyshevT ℝ 0)
  · let x : Fin (n + 1) → ℝ := fun k ↦ -Real.cos ((k : ℝ) * Real.pi / (n : ℝ))
    have hx_mono : StrictMono x := by
      intro i j hij
      dsimp [x]
      refine neg_lt_neg (Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) ?_ ?_)
      · refine div_le_of_le_mul₀ (by positivity) Real.pi_pos.le ?_
        have hj_le : (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : j.val ≤ n)
        nlinarith [Real.pi_pos]
      · exact div_lt_div_of_pos_right
          (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) Real.pi_pos) (by positivity)
    have hx_Icc : ∀ k : Fin (n + 1), x k ∈ Set.Icc (-1 : ℝ) 1 := fun k ↦
      ⟨neg_le_neg (Real.cos_le_one _), neg_le.mpr (Real.neg_one_le_cos _)⟩
    have hx_nonneg : ∀ k : Fin (n + 1), (0 : ℝ) ≤ (fun _ ↦ 1) (x k) := fun _ ↦ zero_le_one
    let s : ℝ := (-1 : ℝ) ^ n
    have hs_mem : s ∈ ({-1, 1} : Set ℝ) := by
      rcases Nat.even_or_odd n with hn_even | hn_odd
      · exact Or.inr hn_even.neg_one_pow
      · exact Or.inl hn_odd.neg_one_pow
    have h1c : ContinuousOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Icc (-1 : ℝ) 1) := continuousOn_const
    refine isWeightedChebyshev_of_alternating isCompact_Icc h1c
      (Polynomial.Chebyshev.monic_monicChebyshevT ℝ n)
      (Polynomial.Chebyshev.natDegree_monicChebyshevT ℝ n) hx_mono hx_Icc hx_nonneg hs_mem
      fun k ↦ ?_
    have hk_le : (k : ℕ) ≤ n := Nat.lt_succ_iff.mp k.isLt
    have hcos_eq : x k = Real.cos (((n - k : ℕ) : ℝ) * Real.pi / (n : ℝ)) := by
      have harg : (((n - k : ℕ) : ℝ) * Real.pi / (n : ℝ)) =
          Real.pi - (k : ℝ) * Real.pi / (n : ℝ) := by
        rw [Nat.cast_sub hk_le]
        have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
        field_simp [hn_ne]
      rw [harg, Real.cos_pi_sub]
    have heval : (Polynomial.Chebyshev.T ℝ (n : ℤ)).eval (x k) = (-1 : ℝ) ^ (n - (k : ℕ)) := by
      rw [hcos_eq]
      have harg2 : (n : ℤ) * ((((n - k : ℕ) : ℝ) * Real.pi / (n : ℝ))) =
          ((n - k : ℕ) : ℝ) * Real.pi := by
        push_cast
        have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
        field_simp [hn_ne]
      rw [Polynomial.Chebyshev.T_real_cos, harg2, Real.cos_nat_mul_pi]
    have hpow_eq : s * (-1 : ℝ) ^ (k : ℕ) = (-1 : ℝ) ^ (n - (k : ℕ)) := by
      dsimp [s]
      have hsq : ((-1 : ℝ) ^ (k : ℕ)) * ((-1 : ℝ) ^ (k : ℕ)) = 1 := by
        rw [← pow_add, ← two_mul, (even_two_mul _).neg_one_pow]
      calc (-1 : ℝ) ^ n * (-1 : ℝ) ^ (k : ℕ)
          = (-1 : ℝ) ^ (n - (k : ℕ) + (k : ℕ)) * (-1 : ℝ) ^ (k : ℕ) := by
              rw [Nat.sub_add_cancel hk_le]
        _ = (-1 : ℝ) ^ (n - (k : ℕ)) * (((-1 : ℝ) ^ (k : ℕ)) * ((-1 : ℝ) ^ (k : ℕ))) := by
              rw [pow_add, mul_assoc]
        _ = (-1 : ℝ) ^ (n - (k : ℕ)) := by rw [hsq, mul_one]
    rw [weightedSupNorm_one_Icc_monicChebyshevT, Polynomial.Chebyshev.monicChebyshevT_def,
      one_mul, eval_mul, eval_C, heval]
    calc ((2 : ℝ) ^ (n - 1))⁻¹ * (-1 : ℝ) ^ (n - (k : ℕ))
        = (-1 : ℝ) ^ (n - (k : ℕ)) * ((2 : ℝ) ^ (n - 1))⁻¹ := by ring
      _ = s * (-1 : ℝ) ^ (k : ℕ) * ((2 : ℝ) ^ (n - 1))⁻¹ := by rw [hpow_eq]

/-- Exact value of the unweighted Chebyshev constant on `[-1, 1]` for degree `0`. -/
theorem weightedChebyshevNorm_one_Icc_zero :
    weightedChebyshevNorm (fun _ ↦ 1) (Set.Icc (-1 : ℝ) 1) 0 = 1 := by
  have h1 := (isWeightedChebyshev_one_Icc_monicChebyshevT 0).2.2
  rw [weightedSupNorm_one_Icc_monicChebyshevT] at h1
  simpa using h1.symm

/-- Exact value `2 ^ (1 - n)` of the unweighted Chebyshev constant on `[-1, 1]` for `1 ≤ n`. -/
theorem weightedChebyshevNorm_one_Icc_pos {n : ℕ} (hn : 1 ≤ n) :
    weightedChebyshevNorm (fun _ ↦ 1) (Set.Icc (-1 : ℝ) 1) n = (2 : ℝ) ^ (1 - (n : ℤ)) := by
  have h1 := (isWeightedChebyshev_one_Icc_monicChebyshevT n).2.2
  rw [weightedSupNorm_one_Icc_monicChebyshevT] at h1
  rw [← h1, zpow_sub₀ (by norm_num), zpow_one, zpow_natCast, div_eq_inv_mul]
  have hpow : (2 : ℝ) ^ n = (2 : ℝ) ^ (n - 1) * 2 := by
    rw [← pow_succ, Nat.sub_add_cancel hn]
  rw [hpow]
  field_simp

/-- Sharpness witness: when the weight vanishes identically on `[-1, 1]`, uniqueness of weighted
Chebyshev polynomials fails for every positive degree `n ≥ 1`. -/
theorem not_unique_isWeightedChebyshev_zero_weight {n : ℕ} (hn : 1 ≤ n) :
    ∃ p q : ℝ[X], p ≠ q ∧
      IsWeightedChebyshev (fun _ ↦ 0) (Set.Icc (-1 : ℝ) 1) n p ∧
      IsWeightedChebyshev (fun _ ↦ 0) (Set.Icc (-1 : ℝ) 1) n q := by
  refine ⟨X ^ n, X ^ n + 1, fun heq ↦ by simpa using congrArg (fun f ↦ f.eval 0) heq, ?_, ?_⟩
  · refine ⟨monic_X_pow n, natDegree_X_pow n, ?_⟩
    simp [weightedSupNorm_zero_weight]
  · have hlt : (1 : ℝ[X]).degree < (X ^ n : ℝ[X]).degree := by
      rw [degree_one, degree_X_pow]; exact_mod_cast hn
    have hdeg : (X ^ n + 1 : ℝ[X]).degree = (n : WithBot ℕ) := by
      rw [degree_add_eq_left_of_degree_lt hlt, degree_X_pow]
    have hmon : (X ^ n + 1 : ℝ[X]).Monic := (monic_X_pow n).add_of_left hlt
    refine ⟨hmon, natDegree_eq_of_degree_eq_some hdeg, ?_⟩
    simp [weightedSupNorm_zero_weight]

/-- Sharpness witness: when the support `{x ∈ K | w x ≠ 0}` has strictly fewer than `n` points
(e.g., `K = {0}` and `n = 2`), uniqueness of weighted Chebyshev polynomials fails. -/
theorem not_unique_isWeightedChebyshev_singleton :
    ∃ p q : ℝ[X], p ≠ q ∧
      IsWeightedChebyshev (fun _ ↦ 1) ({(0 : ℝ)} : Set ℝ) 2 p ∧
      IsWeightedChebyshev (fun _ ↦ 1) ({(0 : ℝ)} : Set ℝ) 2 q := by
  refine ⟨X ^ 2, X ^ 2 + X, fun heq ↦ by simpa using congrArg (fun f ↦ f.eval 1) heq, ?_, ?_⟩
  · refine ⟨monic_X_pow 2, natDegree_X_pow 2, ?_⟩
    refine le_antisymm ?_ ?_
    · rw [show weightedSupNorm (fun _ ↦ 1) ({(0 : ℝ)} : Set ℝ) (X ^ 2) = 0 by
        rw [weightedSupNorm_def]; simp]
      exact weightedChebyshevNorm_nonneg _ _ _
    · exact weightedChebyshevNorm_le (monic_X_pow 2) (natDegree_X_pow 2)
  · have hdeg1 : (X : ℝ[X]).degree < (X ^ 2 : ℝ[X]).degree := by
      rw [degree_X, degree_X_pow]; norm_num
    have hmon : (X ^ 2 + X : ℝ[X]).Monic := (monic_X_pow 2).add_of_left hdeg1
    have hdeg : (X ^ 2 + X : ℝ[X]).natDegree = 2 :=
      natDegree_eq_of_degree_eq_some (by rw [degree_add_eq_left_of_degree_lt hdeg1, degree_X_pow])
    refine ⟨hmon, hdeg, le_antisymm ?_ (weightedChebyshevNorm_le hmon hdeg)⟩
    rw [show weightedSupNorm (fun _ ↦ 1) ({(0 : ℝ)} : Set ℝ) (X ^ 2 + X) = 0 by
      rw [weightedSupNorm_def]; simp]
    exact weightedChebyshevNorm_nonneg _ _ _

end ConcreteWitnesses

end Polynomial
