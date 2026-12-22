module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Algebra.Order.Monovary
public import Mathlib.Probability.Moments.Covariance

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.Order.Chebyshev
import PaperLib.Probability.Moments.Gruss
import TauCeti.Analysis.Matrix.Spectrum
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Basic.Real.Star
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# Kantorovich, Pólya–Szegő, Cassels, Chebyshev, Popoviciu, and Grüss Inequalities

This module develops classical reverse Cauchy–Schwarz, rearrangement, variance, and covariance
inequalities for finite weighted sums, Hermitian positive-definite matrices, Lebesgue interval
integrals, and general probability spaces, together with exact sharpness witnesses.

## Main declarations

- **Kantorovich inequalities**:
  `PaperLib.Analysis.MajorizationEquicont.kantorovich_reverseCauchySchwarz`,
  `PaperLib.Analysis.MajorizationEquicont.kantorovich_reverseCauchySchwarz_unweighted`,
  `PaperLib.Analysis.MajorizationEquicont.kantorovich_reverseCauchySchwarz_mean_unweighted`,
  `PaperLib.Analysis.MajorizationEquicont.kantorovich_reverseCauchySchwarz_sharpness`.
- **Matrix Kantorovich inequalities**:
  `PaperLib.Analysis.MajorizationEquicont.kantorovich_hermitianPosDef_euclidean_of_bounds`,
  `PaperLib.Analysis.MajorizationEquicont.kantorovich_hermitianPosDef_euclidean`,
  `PaperLib.Analysis.MajorizationEquicont.kantorovich_hermitianPosDef_dotProduct`,
  `PaperLib.Analysis.MajorizationEquicont.kantorovich_hermitianPosDef_fin2_sharpness`.
- **Cassels & Pólya–Szegő inequalities**:
  `PaperLib.Analysis.MajorizationEquicont.cassels_reverseCauchySchwarz`,
  `PaperLib.Analysis.MajorizationEquicont.polyaSzego_reverseCauchySchwarz`,
  `PaperLib.Analysis.MajorizationEquicont.polyaSzego_reverseCauchySchwarz_unweighted`,
  `PaperLib.Analysis.MajorizationEquicont.polyaSzego_reverseCauchySchwarz_sharpness`,
  `PaperLib.Analysis.MajorizationEquicont.polyaSzego_reverseCauchySchwarz_unweighted_sharpness`.
- **Chebyshev rearrangement**:
  `PaperLib.Analysis.MajorizationEquicont.chebyshev_weighted_sum_identity`,
  `PaperLib.Analysis.MajorizationEquicont.chebyshev_weighted_sum_le`,
  `PaperLib.Analysis.MajorizationEquicont.chebyshev_weighted_sum_ge`,
  `PaperLib.Analysis.MajorizationEquicont.chebyshev_sum_le`,
  `PaperLib.Analysis.MajorizationEquicont.chebyshev_sum_ge`,
  `PaperLib.Analysis.MajorizationEquicont.chebyshev_normalized_sum_le`,
  `PaperLib.Analysis.MajorizationEquicont.chebyshev_normalized_sum_ge`.
- **Discrete moments, Bhatia–Davis & Popoviciu**:
  `PaperLib.Analysis.MajorizationEquicont.discreteMean`,
  `PaperLib.Analysis.MajorizationEquicont.discreteCovariance`,
  `PaperLib.Analysis.MajorizationEquicont.discreteVariance`,
  `PaperLib.Analysis.MajorizationEquicont.bhatiaDavis_discreteVariance_le`,
  `PaperLib.Analysis.MajorizationEquicont.popoviciu_discreteVariance_le`,
  `PaperLib.Analysis.MajorizationEquicont.bhatiaDavis_intervalIntegral_variance_le`,
  `PaperLib.Analysis.MajorizationEquicont.popoviciu_intervalIntegral_variance_le`,
  `PaperLib.Analysis.MajorizationEquicont.popoviciu_intervalIntegral_variance_le_of_continuousOn`.
- **Grüss covariance bounds & sharpness**:
  `PaperLib.Analysis.MajorizationEquicont.gruss_discreteChebyshev_covBound`,
  `PaperLib.Analysis.MajorizationEquicont.gruss_intervalIntegral_covBound`,
  `PaperLib.Analysis.MajorizationEquicont.gruss_intervalIntegral_covBound_of_continuousOn`,
  `PaperLib.Analysis.MajorizationEquicont.gruss_probabilityMeasure_covBound`,
  `PaperLib.Analysis.MajorizationEquicont.gruss_probabilityMeasure_integral_covBound`,
  `PaperLib.Analysis.MajorizationEquicont.popoviciu_discreteVariance_sharpness`,
  `PaperLib.Analysis.MajorizationEquicont.popoviciu_intervalIntegral_variance_sharpness`,
  `PaperLib.Analysis.MajorizationEquicont.gruss_discreteChebyshev_sharpness`,
  `PaperLib.Analysis.MajorizationEquicont.gruss_intervalIntegral_sharpness`.

## References

- L. V. Kantorovich, *Functional analysis and applied mathematics*, Uspekhi Mat. Nauk 3 (1948).
- G. Pólya and G. Szegő, *Problems and Theorems in Analysis I*, Springer (1972).
- J. W. S. Cassels, Appendix to M. Marcus and H. Minc, *A Survey of Matrix Theory* (1964).
- T. Popoviciu, *Sur les équations algébriques ayant toutes leurs racines réelles*, Mathematica 9
  (1935), and R. Bhatia and C. Davis, *A better bound on the variance*, Amer. Math. Monthly (2000).
- G. Grüss, *Über das Maximum des absoluten Betrages von
  $\frac{1}{b-a}\int_a^b f(x)g(x)\,dx - \frac{1}{(b-a)^2}\int_a^b f(x)\,dx \int_a^b g(x)\,dx$*,
  Math. Z. 39 (1935).
* Jakub Kružík, David Horák, *Accelerating MPGP-type Methods Through Preconditioning*,
  arXiv:2507.00617 (2026) (source licensed under CC BY 4.0).
-/

public section

open Matrix MeasureTheory Set Filter
open scoped BigOperators ComplexOrder InnerProductSpace ProbabilityTheory

namespace PaperLib.Analysis.MajorizationEquicont

/-! ### 1. Sharp Weighted and Unweighted Kantorovich Inequalities -/

section Kantorovich

/-- **Weighted Kantorovich reverse Cauchy–Schwarz inequality**: for nonnegative weights `w` on `s`
summing to `1` and positive values `a` bounded in `[m, M]` with `0 < m`,
`(∑ i ∈ s, w i * a i) * (∑ i ∈ s, w i * (a i)⁻¹) ≤ (M + m) ^ 2 / (4 * M * m)`. -/
theorem kantorovich_reverseCauchySchwarz
    {ι : Type*} {s : Finset ι} {w a : ι → ℝ} {m M : ℝ}
    (hm : 0 < m) (hw : ∀ i ∈ s, 0 ≤ w i) (hw_sum : ∑ i ∈ s, w i = 1)
    (ha_lo : ∀ i ∈ s, m ≤ a i) (ha_hi : ∀ i ∈ s, a i ≤ M) :
    (∑ i ∈ s, w i * a i) * (∑ i ∈ s, w i * (a i)⁻¹) ≤ (M + m) ^ 2 / (4 * M * m) := by
  have hs_ne : s.Nonempty := by
    by_contra h_empty
    rw [Finset.not_nonempty_iff_eq_empty.mp h_empty, Finset.sum_empty] at hw_sum
    linarith
  obtain ⟨i₀, hi₀⟩ := hs_ne
  have hmM : m ≤ M := (ha_lo i₀ hi₀).trans (ha_hi i₀ hi₀)
  have hM : 0 < M := lt_of_lt_of_le hm hmM
  have h_pt : ∀ i ∈ s, w i * (a i + M * m * (a i)⁻¹) ≤ w i * (M + m) := by
    intro i hi
    have hai_pos : 0 < a i := lt_of_lt_of_le hm (ha_lo i hi)
    have h_diff_nonneg : 0 ≤ (M - a i) * (a i - m) / a i :=
      div_nonneg (mul_nonneg (sub_nonneg.mpr (ha_hi i hi)) (sub_nonneg.mpr (ha_lo i hi)))
        hai_pos.le
    have h_id : a i + M * m * (a i)⁻¹ = M + m - (M - a i) * (a i - m) / a i := by
      have hai_ne : a i ≠ 0 := hai_pos.ne'
      field_simp; ring
    exact mul_le_mul_of_nonneg_left (by linarith) (hw i hi)
  have h_sum_le :
      (∑ i ∈ s, w i * a i) + M * m * (∑ i ∈ s, w i * (a i)⁻¹) ≤ M + m := by
    have h1 := Finset.sum_le_sum h_pt
    have h_lhs :
        ∑ i ∈ s, w i * (a i + M * m * (a i)⁻¹) =
          (∑ i ∈ s, w i * a i) + M * m * (∑ i ∈ s, w i * (a i)⁻¹) := by
      simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      exact congrArg (_ + ·) (Finset.sum_congr rfl fun i _ ↦ by ring)
    have h_rhs : ∑ i ∈ s, w i * (M + m) = M + m := by
      rw [← Finset.sum_mul, hw_sum, one_mul]
    linarith
  set S₁ : ℝ := ∑ i ∈ s, w i * a i
  set S₂ : ℝ := ∑ i ∈ s, w i * (a i)⁻¹
  have hS₁ : 0 ≤ S₁ :=
    Finset.sum_nonneg fun i hi ↦ mul_nonneg (hw i hi) (lt_of_lt_of_le hm (ha_lo i hi)).le
  have hS₂ : 0 ≤ S₂ :=
    Finset.sum_nonneg fun i hi ↦
      mul_nonneg (hw i hi) (inv_nonneg.mpr (lt_of_lt_of_le hm (ha_lo i hi)).le)
  have h_sum_nonneg : 0 ≤ S₁ + M * m * S₂ := by positivity
  have h_sq_le : (S₁ + M * m * S₂) ^ 2 ≤ (M + m) ^ 2 := by nlinarith
  have h_amgm : 4 * M * m * (S₁ * S₂) ≤ (S₁ + M * m * S₂) ^ 2 := by
    nlinarith [sq_nonneg (S₁ - M * m * S₂)]
  rw [le_div_iff₀ (by positivity)]
  linarith [h_amgm.trans h_sq_le]

/-- **Unweighted Kantorovich reverse Cauchy–Schwarz inequality** (sum form): for a nonempty finite
set `s` and `0 < m ≤ a i ≤ M` on `s`,
`(∑ i ∈ s, a i) * (∑ i ∈ s, (a i)⁻¹) ≤ ((M + m) ^ 2 / (4 * M * m)) * (s.card : ℝ) ^ 2`. -/
theorem kantorovich_reverseCauchySchwarz_unweighted
    {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {a : ι → ℝ} {m M : ℝ}
    (hm : 0 < m) (ha_lo : ∀ i ∈ s, m ≤ a i) (ha_hi : ∀ i ∈ s, a i ≤ M) :
    (∑ i ∈ s, a i) * (∑ i ∈ s, (a i)⁻¹) ≤ (M + m) ^ 2 / (4 * M * m) * (s.card : ℝ) ^ 2 := by
  have hcard_pos : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
  let w : ι → ℝ := fun _ ↦ (s.card : ℝ)⁻¹
  have hk := kantorovich_reverseCauchySchwarz hm (fun _ _ ↦ inv_nonneg.mpr hcard_pos.le)
    (by simp [hcard_pos.ne']) ha_lo ha_hi
  have h1 : ∑ i ∈ s, w i * a i = (s.card : ℝ)⁻¹ * ∑ i ∈ s, a i := by simp [w, Finset.mul_sum]
  have h2 : ∑ i ∈ s, w i * (a i)⁻¹ = (s.card : ℝ)⁻¹ * ∑ i ∈ s, (a i)⁻¹ := by
    simp [w, Finset.mul_sum]
  rw [h1, h2] at hk
  have h_mul := mul_le_mul_of_nonneg_left hk (sq_nonneg (s.card : ℝ))
  have hcard_ne : (s.card : ℝ) ≠ 0 := hcard_pos.ne'
  have h_lhs :
      (s.card : ℝ) ^ 2 * (((s.card : ℝ)⁻¹ * ∑ i ∈ s, a i) *
        ((s.card : ℝ)⁻¹ * ∑ i ∈ s, (a i)⁻¹)) =
        (∑ i ∈ s, a i) * (∑ i ∈ s, (a i)⁻¹) := by field_simp
  linarith [show (s.card : ℝ) ^ 2 * ((M + m) ^ 2 / (4 * M * m)) =
    (M + m) ^ 2 / (4 * M * m) * (s.card : ℝ) ^ 2 by ring]

/-- **Unweighted Kantorovich reverse Cauchy–Schwarz inequality** (arithmetic mean form): for a
nonempty finite set `s` and `0 < m ≤ a i ≤ M` on `s`,
`((s.card : ℝ)⁻¹ * ∑ i ∈ s, a i) * ((s.card : ℝ)⁻¹ * ∑ i ∈ s, (a i)⁻¹) ≤
  (M + m) ^ 2 / (4 * M * m)`. -/
theorem kantorovich_reverseCauchySchwarz_mean_unweighted
    {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {a : ι → ℝ} {m M : ℝ}
    (hm : 0 < m) (ha_lo : ∀ i ∈ s, m ≤ a i) (ha_hi : ∀ i ∈ s, a i ≤ M) :
    ((s.card : ℝ)⁻¹ * ∑ i ∈ s, a i) * ((s.card : ℝ)⁻¹ * ∑ i ∈ s, (a i)⁻¹) ≤
      (M + m) ^ 2 / (4 * M * m) := by
  have hcard_pos : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
  let w : ι → ℝ := fun _ ↦ (s.card : ℝ)⁻¹
  have hk := kantorovich_reverseCauchySchwarz hm (fun _ _ ↦ inv_nonneg.mpr hcard_pos.le)
    (by simp [hcard_pos.ne']) ha_lo ha_hi
  simpa [w, Finset.mul_sum] using hk

/-- **Sharpness witness for the weighted Kantorovich inequality** on `Fin 2` with equal weights
`1 / 2, 1 / 2` and values `m, M` (`0 < m ≤ M`), achieving exact equality. -/
theorem kantorovich_reverseCauchySchwarz_sharpness {m M : ℝ} (hm : 0 < m) (hmM : m ≤ M) :
    let w : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let a : Fin 2 → ℝ := fun i ↦ if i = 0 then m else M
    (∀ i ∈ (Finset.univ : Finset (Fin 2)), 0 ≤ w i) ∧
      (∑ i ∈ (Finset.univ : Finset (Fin 2)), w i = 1) ∧
      (∀ i ∈ (Finset.univ : Finset (Fin 2)), m ≤ a i) ∧
      (∀ i ∈ (Finset.univ : Finset (Fin 2)), a i ≤ M) ∧
      (∑ i ∈ (Finset.univ : Finset (Fin 2)), w i * a i) *
        (∑ i ∈ (Finset.univ : Finset (Fin 2)), w i * (a i)⁻¹) =
        (M + m) ^ 2 / (4 * M * m) := by
  intro w a
  have hm_ne : m ≠ 0 := hm.ne'
  have hM_ne : M ≠ 0 := (lt_of_lt_of_le hm hmM).ne'
  refine ⟨fun _ _ ↦ by norm_num, by simp [w], ?_, ?_, ?_⟩
  · intro i _; fin_cases i <;> simp [a, hmM]
  · intro i _; fin_cases i <;> simp [a, hmM]
  · simp only [w, a, Fin.sum_univ_two, ↓reduceIte, Fin.reduceEq]
    field_simp; ring

end Kantorovich

/-! ### 2. Hermitian Positive-Definite Matrix Kantorovich Inequality -/

section MatrixKantorovich

private lemma re_inner_sum_smul_eq
    {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n]
    (b : OrthonormalBasis n 𝕜 (EuclideanSpace 𝕜 n))
    (T : EuclideanSpace 𝕜 n →ₗ[𝕜] EuclideanSpace 𝕜 n)
    (μ : n → ℝ) (hT : ∀ j : n, T (b j) = (μ j : 𝕜) • b j) (x : EuclideanSpace 𝕜 n) :
    RCLike.re (@inner 𝕜 _ _ (T x) x) = ∑ j : n, μ j * ‖@inner 𝕜 _ _ (b j) x‖ ^ 2 := by
  let c : n → 𝕜 := fun j ↦ @inner 𝕜 _ _ (b j) x
  have h_inner : @inner 𝕜 _ _ x (T x) = ∑ j : n, (μ j : 𝕜) * (‖c j‖ : 𝕜) ^ 2 := by
    conv_lhs => rw [(b.sum_repr' x).symm]
    rw [map_sum]
    simp_rw [map_smul, hT, smul_smul]
    rw [b.orthonormal.inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← mul_assoc, RCLike.conj_mul]; ring
  rw [← RCLike.conj_re, inner_conj_symm, h_inner, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h1 : (μ j : 𝕜) = RCLike.ofReal (μ j) := rfl
  have h2 : (‖c j‖ : 𝕜) ^ 2 = RCLike.ofReal (‖c j‖ ^ 2) := by simp
  rw [h1, h2, ← RCLike.ofReal_mul, RCLike.ofReal_re]

private lemma norm_sq_eq_sum_sq_norm_inner
    {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n]
    (b : OrthonormalBasis n 𝕜 (EuclideanSpace 𝕜 n)) (x : EuclideanSpace 𝕜 n) :
    ‖x‖ ^ 2 = ∑ j : n, ‖@inner 𝕜 _ _ (b j) x‖ ^ 2 := by
  have h := re_inner_sum_smul_eq b LinearMap.id (fun _ ↦ 1) (fun j ↦ by simp) x
  simpa [inner_self_eq_norm_sq] using h

private lemma re_inner_toEuclideanLin_eq_dotProduct
    {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n 𝕜) (x : n → 𝕜) :
    RCLike.re (@inner 𝕜 _ _ (Matrix.toEuclideanLin A (WithLp.toLp 2 x)) (WithLp.toLp 2 x)) =
      RCLike.re (dotProduct (star x) (A *ᵥ x)) := by
  rw [← RCLike.conj_re, inner_conj_symm, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  rfl

/-- **Hermitian positive-definite matrix Kantorovich inequality on `EuclideanSpace`** with explicit
spectral bounds `0 < m ≤ λ_i ≤ M`:
`Re ⟪A x, x⟫ * Re ⟪A⁻¹ x, x⟫ ≤ ((M + m) ^ 2 / (4 * M * m)) * ‖x‖ ^ 4`. -/
theorem kantorovich_hermitianPosDef_euclidean_of_bounds
    {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n 𝕜} (hA : A.PosDef) {m M : ℝ} (hm : 0 < m)
    (ha_lo : ∀ i, m ≤ hA.isHermitian.eigenvalues i)
    (ha_hi : ∀ i, hA.isHermitian.eigenvalues i ≤ M) (x : EuclideanSpace 𝕜 n) :
    RCLike.re (@inner 𝕜 _ _ (Matrix.toEuclideanLin A x) x) *
      RCLike.re (@inner 𝕜 _ _ (Matrix.toEuclideanLin A⁻¹ x) x) ≤
      (M + m) ^ 2 / (4 * M * m) * ‖x‖ ^ 4 := by
  by_cases hx : x = 0
  · subst hx; simp
  have hx_sq_ne : ‖x‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr hx)).ne'
  let b := hA.isHermitian.eigenvectorBasis
  let ev := hA.isHermitian.eigenvalues
  have hA_unit : A⁻¹ * A = 1 :=
    Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit)
  have hb_inv : ∀ j : n, Matrix.toEuclideanLin A⁻¹ (b j) = (((ev j)⁻¹ : ℝ) : 𝕜) • b j := by
    intro j
    have hev_ne : (ev j : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr (hA.eigenvalues_pos j).ne'
    have h_comp : Matrix.toEuclideanLin A⁻¹ (Matrix.toEuclideanLin A (b j)) = b j := by
      ext i; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec, hA_unit]
    rw [hA.isHermitian.toEuclideanLin_eigenvectorBasis j, map_smul] at h_comp
    have h_scaled : ((ev j : 𝕜)⁻¹) • ((ev j : 𝕜) • Matrix.toEuclideanLin A⁻¹ (b j)) =
        ((ev j : 𝕜)⁻¹) • b j := congrArg (((ev j : 𝕜)⁻¹) • ·) h_comp
    rw [smul_smul, inv_mul_cancel₀ hev_ne, one_smul] at h_scaled
    simpa [RCLike.ofReal_inv] using h_scaled
  let w : n → ℝ := fun j ↦ ‖@inner 𝕜 _ _ (b j) x‖ ^ 2 / ‖x‖ ^ 2
  have hw_sum : ∑ j ∈ Finset.univ, w j = 1 := by
    simp_rw [w, div_eq_mul_inv, ← Finset.sum_mul, ← norm_sq_eq_sum_sq_norm_inner b x]
    exact mul_inv_cancel₀ hx_sq_ne
  have hk := kantorovich_reverseCauchySchwarz hm (fun _ _ ↦ by positivity) hw_sum
    (fun j _ ↦ ha_lo j) (fun j _ ↦ ha_hi j)
  rw [re_inner_sum_smul_eq b (Matrix.toEuclideanLin A) ev
      hA.isHermitian.toEuclideanLin_eigenvectorBasis x,
    re_inner_sum_smul_eq b (Matrix.toEuclideanLin A⁻¹) (fun j ↦ (ev j)⁻¹) hb_inv x]
  have h1 : ∑ j ∈ Finset.univ, w j * ev j =
      (∑ j : n, ev j * ‖@inner 𝕜 _ _ (b j) x‖ ^ 2) / ‖x‖ ^ 2 := by
    simp_rw [w, Finset.sum_div]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have h2 : ∑ j ∈ Finset.univ, w j * (ev j)⁻¹ =
      (∑ j : n, (ev j)⁻¹ * ‖@inner 𝕜 _ _ (b j) x‖ ^ 2) / ‖x‖ ^ 2 := by
    simp_rw [w, Finset.sum_div]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h1, h2] at hk
  have h_mul := mul_le_mul_of_nonneg_right hk (sq_nonneg (‖x‖ ^ 2))
  have h_lhs :
      ((∑ j : n, ev j * ‖@inner 𝕜 _ _ (b j) x‖ ^ 2) / ‖x‖ ^ 2) *
        ((∑ j : n, (ev j)⁻¹ * ‖@inner 𝕜 _ _ (b j) x‖ ^ 2) / ‖x‖ ^ 2) * (‖x‖ ^ 2) ^ 2 =
        (∑ j : n, ev j * ‖@inner 𝕜 _ _ (b j) x‖ ^ 2) *
          (∑ j : n, (ev j)⁻¹ * ‖@inner 𝕜 _ _ (b j) x‖ ^ 2) := by field_simp
  have h_rhs :
      (M + m) ^ 2 / (4 * M * m) * (‖x‖ ^ 2) ^ 2 = (M + m) ^ 2 / (4 * M * m) * ‖x‖ ^ 4 := by ring
  linarith [h_mul, h_lhs, h_rhs]

/-- **Hermitian positive-definite matrix Kantorovich inequality on `EuclideanSpace`** in terms of
the minimum and maximum eigenvalues over a nonempty index type `n`:
`Re ⟪A x, x⟫ * Re ⟪A⁻¹ x, x⟫ ≤ ((lamMax + lamMin) ^ 2 / (4 * lamMax * lamMin)) * ‖x‖ ^ 4`. -/
theorem kantorovich_hermitianPosDef_euclidean
    {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {A : Matrix n n 𝕜} (hA : A.PosDef) (x : EuclideanSpace 𝕜 n) :
    let lamMin := Finset.univ.inf' Finset.univ_nonempty hA.isHermitian.eigenvalues
    let lamMax := Finset.univ.sup' Finset.univ_nonempty hA.isHermitian.eigenvalues
    RCLike.re (@inner 𝕜 _ _ (Matrix.toEuclideanLin A x) x) *
      RCLike.re (@inner 𝕜 _ _ (Matrix.toEuclideanLin A⁻¹ x) x) ≤
      (lamMax + lamMin) ^ 2 / (4 * lamMax * lamMin) * ‖x‖ ^ 4 := by
  intro lamMin lamMax
  have hm : 0 < lamMin :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hA.eigenvalues_pos i
  exact kantorovich_hermitianPosDef_euclidean_of_bounds hA hm
    (fun i ↦ Finset.inf'_le _ (Finset.mem_univ i))
    (fun i ↦ Finset.le_sup' _ (Finset.mem_univ i)) x

/-- **Hermitian positive-definite matrix Kantorovich inequality in dot-product form**: for any
positive-definite matrix `A` with eigenvalues in `[m, M]` (`0 < m`) and any vector `x : n → 𝕜`,
`Re (star x ⬝ᵥ (A *ᵥ x)) * Re (star x ⬝ᵥ (A⁻¹ *ᵥ x)) ≤
  ((M + m) ^ 2 / (4 * M * m)) * (Re (star x ⬝ᵥ x)) ^ 2`. -/
theorem kantorovich_hermitianPosDef_dotProduct
    {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n 𝕜} (hA : A.PosDef) {m M : ℝ} (hm : 0 < m)
    (ha_lo : ∀ i, m ≤ hA.isHermitian.eigenvalues i)
    (ha_hi : ∀ i, hA.isHermitian.eigenvalues i ≤ M) (x : n → 𝕜) :
    RCLike.re (dotProduct (star x) (A *ᵥ x)) *
      RCLike.re (dotProduct (star x) (A⁻¹ *ᵥ x)) ≤
      (M + m) ^ 2 / (4 * M * m) * (RCLike.re (dotProduct (star x) x)) ^ 2 := by
  let xE : EuclideanSpace 𝕜 n := WithLp.toLp 2 x
  have hk := kantorovich_hermitianPosDef_euclidean_of_bounds hA hm ha_lo ha_hi xE
  have hx_eq : ‖xE‖ ^ 2 = RCLike.re (dotProduct (star x) x) := by
    rw [← inner_self_eq_norm_sq (𝕜 := 𝕜) xE, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct_comm]
  rw [re_inner_toEuclideanLin_eq_dotProduct A x, re_inner_toEuclideanLin_eq_dotProduct A⁻¹ x,
    show ‖xE‖ ^ 4 = (‖xE‖ ^ 2) ^ 2 by ring, hx_eq] at hk
  exact hk

/-- **Parametric `2 × 2` diagonal positive-definite matrix sharpness witness** for the matrix
Kantorovich inequality: for any `0 < m ≤ M`, the diagonal matrix `diag(m, M)` has extremal
eigenvalues `m` and `M` and achieves exact equality at `x = (1, 1)` in both the Euclidean
inner-product form and the dot-product form. -/
theorem kantorovich_hermitianPosDef_fin2_sharpness {m M : ℝ} (hm : 0 < m) (hmM : m ≤ M) :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal (fun i ↦ if i = 0 then m else M)
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ ↦ 1)
    ∃ hA : A.PosDef,
      (∀ i, m ≤ hA.isHermitian.eigenvalues i ∧ hA.isHermitian.eigenvalues i ≤ M) ∧
      Finset.univ.inf' Finset.univ_nonempty hA.isHermitian.eigenvalues = m ∧
      Finset.univ.sup' Finset.univ_nonempty hA.isHermitian.eigenvalues = M ∧
      RCLike.re (@inner ℝ _ _ (Matrix.toEuclideanLin A x) x) *
        RCLike.re (@inner ℝ _ _ (Matrix.toEuclideanLin A⁻¹ x) x) =
        (M + m) ^ 2 / (4 * M * m) * ‖x‖ ^ 4 ∧
      RCLike.re (dotProduct (star x.ofLp) (A *ᵥ x.ofLp)) *
        RCLike.re (dotProduct (star x.ofLp) (A⁻¹ *ᵥ x.ofLp)) =
        (M + m) ^ 2 / (4 * M * m) * (RCLike.re (dotProduct (star x.ofLp) x.ofLp)) ^ 2 := by
  intro A x
  have hM : 0 < M := lt_of_lt_of_le hm hmM
  have hA : A.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> simp [hm, hM]
  have h_bounds : ∀ i, m ≤ hA.isHermitian.eigenvalues i ∧ hA.isHermitian.eigenvalues i ≤ M := by
    intro i
    rw [hA.isHermitian.eigenvalues_eq i]
    let v : EuclideanSpace ℝ (Fin 2) := hA.isHermitian.eigenvectorBasis i
    have hv_sq : v 0 ^ 2 + v 1 ^ 2 = 1 := by
      have h_inner := inner_self_eq_norm_sq (𝕜 := ℝ) v
      rw [hA.isHermitian.eigenvectorBasis.orthonormal.1 i, one_pow,
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two] at h_inner
      simp only [RCLike.re_to_real, star_trivial] at h_inner
      linarith
    have h_quad :
        RCLike.re (dotProduct (star ⇑v) (A *ᵥ ⇑v)) = m * v 0 ^ 2 + M * v 1 ^ 2 := by
      simp only [A, RCLike.re_to_real, star_trivial, dotProduct, Matrix.mulVec_diagonal,
        Fin.sum_univ_two, ↓reduceIte, Fin.reduceEq]
      ring
    rw [h_quad]
    have hv0 : 0 ≤ v 0 ^ 2 := sq_nonneg _
    have hv1 : 0 ≤ v 1 ^ 2 := sq_nonneg _
    constructor <;> nlinarith [hv0, hv1]
  have h_mem_spec : ∀ j : Fin 2, (if j = 0 then m else M) ∈ spectrum ℝ A := by
    intro j
    have h_det :
        Matrix.det (algebraMap ℝ (Matrix (Fin 2) (Fin 2) ℝ) (if j = 0 then m else M) - A) = 0 := by
      fin_cases j <;> simp [A, Algebra.algebraMap_eq_smul_one, Matrix.det_fin_two]
    rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, h_det]
    exact not_isUnit_zero
  obtain ⟨i₀, hi₀⟩ :=
    (hA.isHermitian.spectrum_real_eq_range_eigenvalues ▸ h_mem_spec 0 :
      m ∈ Set.range hA.isHermitian.eigenvalues)
  obtain ⟨i₁, hi₁⟩ :=
    (hA.isHermitian.spectrum_real_eq_range_eigenvalues ▸ h_mem_spec 1 :
      M ∈ Set.range hA.isHermitian.eigenvalues)
  have h_min : Finset.univ.inf' Finset.univ_nonempty hA.isHermitian.eigenvalues = m := by
    apply le_antisymm
    · rw [← hi₀]; exact Finset.inf'_le _ (Finset.mem_univ i₀)
    · exact (Finset.le_inf'_iff Finset.univ_nonempty hA.isHermitian.eigenvalues).mpr
        fun i _ ↦ (h_bounds i).1
  have h_max : Finset.univ.sup' Finset.univ_nonempty hA.isHermitian.eigenvalues = M := by
    apply le_antisymm
    · exact (Finset.sup'_le_iff Finset.univ_nonempty hA.isHermitian.eigenvalues).mpr
        fun i _ ↦ (h_bounds i).2
    · rw [← hi₁]; exact Finset.le_sup' _ (Finset.mem_univ i₁)
  have hA_inv : A⁻¹ = Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then m⁻¹ else M⁻¹) := by
    rw [Matrix.inv_eq_right_inv]
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, hm.ne', hM.ne']
  have h_dot1 : RCLike.re (dotProduct (star x.ofLp) (A *ᵥ x.ofLp)) = m + M := by
    simp [A, x, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two]
  have h_dot2 : RCLike.re (dotProduct (star x.ofLp) (A⁻¹ *ᵥ x.ofLp)) = m⁻¹ + M⁻¹ := by
    simp [hA_inv, x, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two]
  have h_dotx : RCLike.re (dotProduct (star x.ofLp) x.ofLp) = 2 := by
    simp [x, dotProduct]
  have h_normx : ‖x‖ ^ 2 = 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℝ) x, EuclideanSpace.inner_eq_star_dotProduct]
    exact h_dotx
  have h_dot_eq :
      RCLike.re (dotProduct (star x.ofLp) (A *ᵥ x.ofLp)) *
        RCLike.re (dotProduct (star x.ofLp) (A⁻¹ *ᵥ x.ofLp)) =
        (M + m) ^ 2 / (4 * M * m) * (RCLike.re (dotProduct (star x.ofLp) x.ofLp)) ^ 2 := by
    rw [h_dot1, h_dot2, h_dotx]
    have hm_ne : m ≠ 0 := hm.ne'
    have hM_ne : M ≠ 0 := hM.ne'
    field_simp; ring
  have h_euc_eq :
      RCLike.re (@inner ℝ _ _ (Matrix.toEuclideanLin A x) x) *
        RCLike.re (@inner ℝ _ _ (Matrix.toEuclideanLin A⁻¹ x) x) =
        (M + m) ^ 2 / (4 * M * m) * ‖x‖ ^ 4 := by
    rw [re_inner_toEuclideanLin_eq_dotProduct A x.ofLp,
      re_inner_toEuclideanLin_eq_dotProduct A⁻¹ x.ofLp,
      show ‖x‖ ^ 4 = (‖x‖ ^ 2) ^ 2 by ring, h_normx, ← h_dotx]
    exact h_dot_eq
  exact ⟨hA, h_bounds, h_min, h_max, h_euc_eq, h_dot_eq⟩

/-- **Concrete `2 × 2` diagonal positive-definite matrix sharpness witness** (`diag(1, 3)` at
`x = (1, 1)`) achieving exact equality in the Hermitian positive-definite matrix Kantorovich
inequality. -/
private theorem kantorovich_hermitianPosDef_concrete_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal (fun i ↦ if i = 0 then (1 : ℝ) else 3)
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ ↦ 1)
    ∃ hA : A.PosDef,
      Finset.univ.inf' Finset.univ_nonempty hA.isHermitian.eigenvalues = 1 ∧
      Finset.univ.sup' Finset.univ_nonempty hA.isHermitian.eigenvalues = 3 ∧
      RCLike.re (@inner ℝ _ _ (Matrix.toEuclideanLin A x) x) *
        RCLike.re (@inner ℝ _ _ (Matrix.toEuclideanLin A⁻¹ x) x) =
        (3 + 1 : ℝ) ^ 2 / (4 * 3 * 1) * ‖x‖ ^ 4 := by
  obtain ⟨hA, _, h_min, h_max, h_euc, _⟩ :=
    kantorovich_hermitianPosDef_fin2_sharpness (m := 1) (M := 3) (by norm_num) (by norm_num)
  exact ⟨hA, h_min, h_max, h_euc⟩

end MatrixKantorovich

/-! ### 3. Cassels and Pólya–Szegő Reverse Cauchy–Schwarz Inequalities -/

section CasselsPolyaSzego

/-- **Cassels's reverse Cauchy–Schwarz inequality**: for nonnegative weights `w` on `s`, positive
`b`, and two-sided linear ratio bounds `m * b i ≤ a i ≤ M * b i` (`0 < m`),
`(∑ i ∈ s, w i * a i ^ 2) * (∑ i ∈ s, w i * b i ^ 2) ≤
  ((M + m) ^ 2 / (4 * M * m)) * (∑ i ∈ s, w i * a i * b i) ^ 2`. -/
theorem cassels_reverseCauchySchwarz
    {ι : Type*} {s : Finset ι} {w a b : ι → ℝ} {m M : ℝ}
    (hm : 0 < m) (hw : ∀ i ∈ s, 0 ≤ w i) (hb : ∀ i ∈ s, 0 < b i)
    (hab : ∀ i ∈ s, m * b i ≤ a i ∧ a i ≤ M * b i) :
    (∑ i ∈ s, w i * a i ^ 2) * (∑ i ∈ s, w i * b i ^ 2) ≤
      ((M + m) ^ 2 / (4 * M * m)) * (∑ i ∈ s, w i * a i * b i) ^ 2 := by
  by_cases hs : s.Nonempty
  · set S : ℝ := ∑ i ∈ s, w i * a i * b i
    have h_term_nonneg : ∀ i ∈ s, 0 ≤ w i * a i * b i := fun i hi ↦
      mul_nonneg (mul_nonneg (hw i hi) ((mul_pos hm (hb i hi)).le.trans (hab i hi).1))
        (hb i hi).le
    have hS_nonneg : 0 ≤ S := Finset.sum_nonneg h_term_nonneg
    rcases eq_or_lt_of_le hS_nonneg with hS0 | hS_pos
    · have hw_zero : ∀ i ∈ s, w i = 0 := by
        intro i hi
        have h_eq := (Finset.sum_eq_zero_iff_of_nonneg h_term_nonneg).mp hS0.symm i hi
        have hai_pos : 0 < a i := lt_of_lt_of_le (mul_pos hm (hb i hi)) (hab i hi).1
        rcases mul_eq_zero.mp h_eq with hwa | hbi
        · rcases mul_eq_zero.mp hwa with hwi | hai
          · exact hwi
          · exact absurd hai hai_pos.ne'
        · exact absurd hbi (hb i hi).ne'
      have h1 : ∑ i ∈ s, w i * a i ^ 2 = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by rw [hw_zero i hi, zero_mul]
      have h2 : ∑ i ∈ s, w i * b i ^ 2 = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by rw [hw_zero i hi, zero_mul]
      rw [h1, h2, ← hS0]; norm_num
    · let u : ι → ℝ := fun i ↦ (w i * a i * b i) / S
      let x : ι → ℝ := fun i ↦ a i / b i
      have hu : ∀ i ∈ s, 0 ≤ u i := fun i hi ↦ div_nonneg (h_term_nonneg i hi) hS_pos.le
      have hu_sum : ∑ i ∈ s, u i = 1 := by
        simp_rw [u, ← Finset.sum_div]; exact div_self hS_pos.ne'
      have hk := kantorovich_reverseCauchySchwarz hm hu hu_sum
        (fun i hi ↦ (le_div_iff₀ (hb i hi)).mpr (hab i hi).1)
        (fun i hi ↦ (div_le_iff₀ (hb i hi)).mpr (hab i hi).2)
      have h1 : ∑ i ∈ s, u i * x i = (∑ i ∈ s, w i * a i ^ 2) / S := by
        simp_rw [u, x, Finset.sum_div]
        exact Finset.sum_congr rfl fun i hi ↦ by have hbi := (hb i hi).ne'; field_simp
      have h2 : ∑ i ∈ s, u i * (x i)⁻¹ = (∑ i ∈ s, w i * b i ^ 2) / S := by
        simp_rw [u, x, inv_div, Finset.sum_div]
        exact Finset.sum_congr rfl fun i hi ↦ by
          have hai := (lt_of_lt_of_le (mul_pos hm (hb i hi)) (hab i hi).1).ne'; field_simp
      rw [h1, h2] at hk
      have h_mul := mul_le_mul_of_nonneg_right hk (sq_nonneg S)
      have h_lhs :
          ((∑ i ∈ s, w i * a i ^ 2) / S) * ((∑ i ∈ s, w i * b i ^ 2) / S) * S ^ 2 =
            (∑ i ∈ s, w i * a i ^ 2) * (∑ i ∈ s, w i * b i ^ 2) := by
        have hS_ne := hS_pos.ne'; field_simp
      linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs]; simp

/-- **Weighted Pólya–Szegő reverse Cauchy–Schwarz inequality**: for nonnegative weights `w` on `s`
and sequences `a, b` bounded in `[m₁, M₁]` and `[m₂, M₂]` (`0 < m₁, m₂`),
`(∑ i ∈ s, w i * a i ^ 2) * (∑ i ∈ s, w i * b i ^ 2) ≤
  ((M₁ * M₂ + m₁ * m₂) ^ 2 / (4 * m₁ * M₁ * m₂ * M₂)) * (∑ i ∈ s, w i * a i * b i) ^ 2`. -/
theorem polyaSzego_reverseCauchySchwarz
    {ι : Type*} {s : Finset ι} {w a b : ι → ℝ} {m₁ M₁ m₂ M₂ : ℝ}
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hw : ∀ i ∈ s, 0 ≤ w i)
    (ha : ∀ i ∈ s, m₁ ≤ a i ∧ a i ≤ M₁) (hb : ∀ i ∈ s, m₂ ≤ b i ∧ b i ≤ M₂) :
    (∑ i ∈ s, w i * a i ^ 2) * (∑ i ∈ s, w i * b i ^ 2) ≤
      ((M₁ * M₂ + m₁ * m₂) ^ 2 / (4 * m₁ * M₁ * m₂ * M₂)) *
        (∑ i ∈ s, w i * a i * b i) ^ 2 := by
  by_cases hs : s.Nonempty
  · obtain ⟨i₀, hi₀⟩ := hs
    have hM₁ : 0 < M₁ := lt_of_lt_of_le hm₁ ((ha i₀ hi₀).1.trans (ha i₀ hi₀).2)
    have hM₂ : 0 < M₂ := lt_of_lt_of_le hm₂ ((hb i₀ hi₀).1.trans (hb i₀ hi₀).2)
    have hm : 0 < m₁ / M₂ := div_pos hm₁ hM₂
    have hb_pos : ∀ i ∈ s, 0 < b i := fun i hi ↦ lt_of_lt_of_le hm₂ (hb i hi).1
    have hab : ∀ i ∈ s, (m₁ / M₂) * b i ≤ a i ∧ a i ≤ (M₁ / m₂) * b i := by
      intro i hi
      constructor
      · calc (m₁ / M₂) * b i = m₁ * (b i / M₂) := by ring
          _ ≤ m₁ * 1 := mul_le_mul_of_nonneg_left ((div_le_one hM₂).mpr (hb i hi).2) hm₁.le
          _ = m₁ := mul_one m₁
          _ ≤ a i := (ha i hi).1
      · calc a i ≤ M₁ := (ha i hi).2
          _ = M₁ * 1 := (mul_one M₁).symm
          _ ≤ M₁ * (b i / m₂) := mul_le_mul_of_nonneg_left ((one_le_div hm₂).mpr (hb i hi).1) hM₁.le
          _ = (M₁ / m₂) * b i := by ring
    have hc := cassels_reverseCauchySchwarz hm hw hb_pos hab
    have h_const :
        (M₁ / m₂ + m₁ / M₂) ^ 2 / (4 * (M₁ / m₂) * (m₁ / M₂)) =
          (M₁ * M₂ + m₁ * m₂) ^ 2 / (4 * m₁ * M₁ * m₂ * M₂) := by
      have hm₁_ne := hm₁.ne'; have hM₁_ne := hM₁.ne'
      have hm₂_ne := hm₂.ne'; have hM₂_ne := hM₂.ne'
      field_simp
    rwa [h_const] at hc
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs]; simp

/-- **Unweighted Pólya–Szegő reverse Cauchy–Schwarz inequality**: for sequences `a, b` bounded in
`[m₁, M₁]` and `[m₂, M₂]` (`0 < m₁, m₂`) on `s`,
`(∑ i ∈ s, a i ^ 2) * (∑ i ∈ s, b i ^ 2) ≤
  ((M₁ * M₂ + m₁ * m₂) ^ 2 / (4 * m₁ * M₁ * m₂ * M₂)) * (∑ i ∈ s, a i * b i) ^ 2`. -/
theorem polyaSzego_reverseCauchySchwarz_unweighted
    {ι : Type*} {s : Finset ι} {a b : ι → ℝ} {m₁ M₁ m₂ M₂ : ℝ}
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (ha : ∀ i ∈ s, m₁ ≤ a i ∧ a i ≤ M₁) (hb : ∀ i ∈ s, m₂ ≤ b i ∧ b i ≤ M₂) :
    (∑ i ∈ s, a i ^ 2) * (∑ i ∈ s, b i ^ 2) ≤
      ((M₁ * M₂ + m₁ * m₂) ^ 2 / (4 * m₁ * M₁ * m₂ * M₂)) *
        (∑ i ∈ s, a i * b i) ^ 2 := by
  simpa using polyaSzego_reverseCauchySchwarz (w := fun _ ↦ 1) hm₁ hm₂
    (fun _ _ ↦ zero_le_one) ha hb

/-- **Sharpness witness for the weighted Pólya–Szegő inequality** on `Fin 2` for arbitrary
`0 < m₁ ≤ M₁` and `0 < m₂ ≤ M₂`, achieved with `a = (m₁, M₁)`, `b = (M₂, m₂)`, and weights
`w = (M₁ * m₂, m₁ * M₂)`. -/
theorem polyaSzego_reverseCauchySchwarz_sharpness
    {m₁ M₁ m₂ M₂ : ℝ} (hm₁ : 0 < m₁) (hmM₁ : m₁ ≤ M₁) (hm₂ : 0 < m₂) (hmM₂ : m₂ ≤ M₂) :
    let w : Fin 2 → ℝ := fun i ↦ if i = 0 then M₁ * m₂ else m₁ * M₂
    let a : Fin 2 → ℝ := fun i ↦ if i = 0 then m₁ else M₁
    let b : Fin 2 → ℝ := fun i ↦ if i = 0 then M₂ else m₂
    (∀ i ∈ (Finset.univ : Finset (Fin 2)), 0 ≤ w i) ∧
      (∀ i ∈ (Finset.univ : Finset (Fin 2)), m₁ ≤ a i ∧ a i ≤ M₁) ∧
      (∀ i ∈ (Finset.univ : Finset (Fin 2)), m₂ ≤ b i ∧ b i ≤ M₂) ∧
      (∑ i ∈ (Finset.univ : Finset (Fin 2)), w i * a i ^ 2) *
        (∑ i ∈ (Finset.univ : Finset (Fin 2)), w i * b i ^ 2) =
        ((M₁ * M₂ + m₁ * m₂) ^ 2 / (4 * m₁ * M₁ * m₂ * M₂)) *
          (∑ i ∈ (Finset.univ : Finset (Fin 2)), w i * a i * b i) ^ 2 := by
  intro w a b
  have hM₁ : 0 < M₁ := lt_of_lt_of_le hm₁ hmM₁
  have hM₂ : 0 < M₂ := lt_of_lt_of_le hm₂ hmM₂
  refine ⟨fun i _ ↦ by
      fin_cases i <;>
        simp only [w, Fin.zero_eta, Fin.mk_one, Fin.isValue, ↓reduceIte, Fin.reduceEq] <;>
        positivity,
    fun i _ ↦ by fin_cases i <;> simp [a, hmM₁],
    fun i _ ↦ by fin_cases i <;> simp [b, hmM₂], ?_⟩
  simp only [w, a, b, Fin.sum_univ_two, ↓reduceIte, Fin.reduceEq]
  have hm₁_ne : m₁ ≠ 0 := hm₁.ne'
  have hM₁_ne : M₁ ≠ 0 := hM₁.ne'
  have hm₂_ne : m₂ ≠ 0 := hm₂.ne'
  have hM₂_ne : M₂ ≠ 0 := hM₂.ne'
  field_simp; ring

/-- **Sharpness witness for the unweighted Pólya–Szegő inequality** on `Fin 2` for symmetric
bounds `0 < m ≤ M`, achieved with `a = (m, M)` and `b = (M, m)`. -/
theorem polyaSzego_reverseCauchySchwarz_unweighted_sharpness
    {m M : ℝ} (hm : 0 < m) (hmM : m ≤ M) :
    let a : Fin 2 → ℝ := fun i ↦ if i = 0 then m else M
    let b : Fin 2 → ℝ := fun i ↦ if i = 0 then M else m
    (∀ i ∈ (Finset.univ : Finset (Fin 2)), m ≤ a i ∧ a i ≤ M) ∧
      (∀ i ∈ (Finset.univ : Finset (Fin 2)), m ≤ b i ∧ b i ≤ M) ∧
      (∑ i ∈ (Finset.univ : Finset (Fin 2)), a i ^ 2) *
        (∑ i ∈ (Finset.univ : Finset (Fin 2)), b i ^ 2) =
        ((M * M + m * m) ^ 2 / (4 * m * M * m * M)) *
          (∑ i ∈ (Finset.univ : Finset (Fin 2)), a i * b i) ^ 2 := by
  intro a b
  have hM : 0 < M := lt_of_lt_of_le hm hmM
  refine ⟨fun i _ ↦ by fin_cases i <;> simp [a, hmM],
    fun i _ ↦ by fin_cases i <;> simp [b, hmM], ?_⟩
  simp only [a, b, Fin.sum_univ_two, ↓reduceIte, Fin.reduceEq]
  have hm_ne : m ≠ 0 := hm.ne'
  have hM_ne : M ≠ 0 := hM.ne'
  field_simp; ring

end CasselsPolyaSzego

/-! ### 4. Chebyshev's Algebraic Rearrangement Inequality -/

section ChebyshevRearrangement

/-- **Chebyshev's algebraic double-sum identity** over any commutative ring `R`:
`2 * ((∑ i ∈ s, w i) * (∑ i ∈ s, w i * f i * g i) - (∑ i ∈ s, w i * f i) * (∑ i ∈ s, w i * g i)) =
  ∑ i ∈ s, ∑ j ∈ s, w i * w j * (f i - f j) * (g i - g j)`. -/
theorem chebyshev_weighted_sum_identity
    {ι : Type*} {R : Type*} [CommRing R] (s : Finset ι) (w f g : ι → R) :
    2 * ((∑ i ∈ s, w i) * (∑ i ∈ s, w i * f i * g i) -
      (∑ i ∈ s, w i * f i) * (∑ i ∈ s, w i * g i)) =
      ∑ i ∈ s, ∑ j ∈ s, w i * w j * (f i - f j) * (g i - g j) := by
  have h_expand : ∀ i j : ι,
      w i * w j * (f i - f j) * (g i - g j) =
        (w i * f i * g i) * w j - (w i * f i) * (w j * g j) -
          (w i * g i) * (w j * f j) + w i * (w j * f j * g j) := fun i j ↦ by ring
  simp_rw [h_expand, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul]
  ring

/-- **Weighted Chebyshev rearrangement inequality (monovarying case)**: for nonnegative weights `w`
on `s` and `MonovaryOn f g s`,
`(∑ i ∈ s, w i * f i) * (∑ i ∈ s, w i * g i) ≤ (∑ i ∈ s, w i) * (∑ i ∈ s, w i * f i * g i)`. -/
theorem chebyshev_weighted_sum_le
    {ι : Type*} {s : Finset ι} {w f g : ι → ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hfg : MonovaryOn f g s) :
    (∑ i ∈ s, w i * f i) * (∑ i ∈ s, w i * g i) ≤
      (∑ i ∈ s, w i) * (∑ i ∈ s, w i * f i * g i) := by
  have h_id := chebyshev_weighted_sum_identity s w f g
  have h_nonneg : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, w i * w j * (f i - f j) * (g i - g j) := by
    refine Finset.sum_nonneg fun i hi ↦ Finset.sum_nonneg fun j hj ↦ ?_
    have h_pair : 0 ≤ (f i - f j) * (g i - g j) :=
      monovaryOn_iff_forall_mul_nonneg.mp hfg hj hi
    rw [show w i * w j * (f i - f j) * (g i - g j) =
      (w i * w j) * ((f i - f j) * (g i - g j)) by ring]
    exact mul_nonneg (mul_nonneg (hw i hi) (hw j hj)) h_pair
  linarith

/-- **Weighted Chebyshev rearrangement inequality (antivarying case)**: for nonnegative weights `w`
on `s` and `AntivaryOn f g s`,
`(∑ i ∈ s, w i) * (∑ i ∈ s, w i * f i * g i) ≤ (∑ i ∈ s, w i * f i) * (∑ i ∈ s, w i * g i)`. -/
theorem chebyshev_weighted_sum_ge
    {ι : Type*} {s : Finset ι} {w f g : ι → ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hfg : AntivaryOn f g s) :
    (∑ i ∈ s, w i) * (∑ i ∈ s, w i * f i * g i) ≤
      (∑ i ∈ s, w i * f i) * (∑ i ∈ s, w i * g i) := by
  have h_id := chebyshev_weighted_sum_identity s w f g
  have h_nonpos : ∑ i ∈ s, ∑ j ∈ s, w i * w j * (f i - f j) * (g i - g j) ≤ 0 := by
    refine Finset.sum_nonpos fun i hi ↦ Finset.sum_nonpos fun j hj ↦ ?_
    have h_pair : (f i - f j) * (g i - g j) ≤ 0 :=
      antivaryOn_iff_forall_mul_nonpos.mp hfg hj hi
    rw [show w i * w j * (f i - f j) * (g i - g j) =
      (w i * w j) * ((f i - f j) * (g i - g j)) by ring]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hw i hi) (hw j hj)) h_pair
  linarith

/-- **Unweighted Chebyshev rearrangement inequality (monovarying case)**:
`(∑ i ∈ s, f i) * (∑ i ∈ s, g i) ≤ (s.card : ℝ) * (∑ i ∈ s, f i * g i)`. -/
theorem chebyshev_sum_le {ι : Type*} {s : Finset ι} {f g : ι → ℝ} (hfg : MonovaryOn f g s) :
    (∑ i ∈ s, f i) * (∑ i ∈ s, g i) ≤ (s.card : ℝ) * (∑ i ∈ s, f i * g i) := by
  simpa using chebyshev_weighted_sum_le (w := fun _ ↦ (1 : ℝ)) (fun _ _ ↦ zero_le_one) hfg

/-- **Unweighted Chebyshev rearrangement inequality (antivarying case)**:
`(s.card : ℝ) * (∑ i ∈ s, f i * g i) ≤ (∑ i ∈ s, f i) * (∑ i ∈ s, g i)`. -/
theorem chebyshev_sum_ge {ι : Type*} {s : Finset ι} {f g : ι → ℝ} (hfg : AntivaryOn f g s) :
    (s.card : ℝ) * (∑ i ∈ s, f i * g i) ≤ (∑ i ∈ s, f i) * (∑ i ∈ s, g i) := by
  simpa using chebyshev_weighted_sum_ge (w := fun _ ↦ (1 : ℝ)) (fun _ _ ↦ zero_le_one) hfg

/-- **Normalized-weight Chebyshev inequality (monovarying case)**: when `∑ i ∈ s, w i = 1` and
`0 ≤ w i`, `(∑ i ∈ s, w i * f i) * (∑ i ∈ s, w i * g i) ≤ ∑ i ∈ s, w i * f i * g i`. -/
theorem chebyshev_normalized_sum_le {ι : Type*} {s : Finset ι} {w f g : ι → ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hw_sum : ∑ i ∈ s, w i = 1) (hfg : MonovaryOn f g s) :
    (∑ i ∈ s, w i * f i) * (∑ i ∈ s, w i * g i) ≤ ∑ i ∈ s, w i * f i * g i := by
  simpa [hw_sum] using chebyshev_weighted_sum_le hw hfg

/-- **Normalized-weight Chebyshev inequality (antivarying case)**: when `∑ i ∈ s, w i = 1` and
`0 ≤ w i`, `∑ i ∈ s, w i * f i * g i ≤ (∑ i ∈ s, w i * f i) * (∑ i ∈ s, w i * g i)`. -/
theorem chebyshev_normalized_sum_ge {ι : Type*} {s : Finset ι} {w f g : ι → ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hw_sum : ∑ i ∈ s, w i = 1) (hfg : AntivaryOn f g s) :
    ∑ i ∈ s, w i * f i * g i ≤ (∑ i ∈ s, w i * f i) * (∑ i ∈ s, w i * g i) := by
  simpa [hw_sum] using chebyshev_weighted_sum_ge hw hfg

end ChebyshevRearrangement

/-! ### 5. Discrete Moments, Bhatia–Davis & Popoviciu's Variance Bound -/

section DiscreteMomentsPopoviciu

/-- Weighted discrete mean `∑ i ∈ s, w i * f i` of `f` on `s` with weights `w`. -/
@[expose] def discreteMean {ι : Type*} (s : Finset ι) (w f : ι → ℝ) : ℝ :=
  ∑ i ∈ s, w i * f i

/-- Unapplied definitional equality for `discreteMean`. -/
theorem discreteMean_def {ι : Type*} :
    (discreteMean : Finset ι → (ι → ℝ) → (ι → ℝ) → ℝ) =
      fun s w f ↦ ∑ i ∈ s, w i * f i := rfl

/-- Evaluation lemma for `discreteMean`. -/
theorem discreteMean_apply {ι : Type*} (s : Finset ι) (w f : ι → ℝ) :
    discreteMean s w f = ∑ i ∈ s, w i * f i := rfl

@[simp] theorem discreteMean_empty {ι : Type*} (w f : ι → ℝ) :
    discreteMean (∅ : Finset ι) w f = 0 := by simp [discreteMean_apply]

@[simp] theorem discreteMean_zero {ι : Type*} (s : Finset ι) (w : ι → ℝ) :
    discreteMean s w 0 = 0 := by simp [discreteMean_apply]

@[simp] theorem discreteMean_const {ι : Type*} (s : Finset ι) {w : ι → ℝ}
    (hw : ∑ i ∈ s, w i = 1) (c : ℝ) :
    discreteMean s w (fun _ ↦ c) = c := by simp [discreteMean_apply, ← Finset.sum_mul, hw]

theorem discreteMean_add {ι : Type*} (s : Finset ι) (w f g : ι → ℝ) :
    discreteMean s w (f + g) = discreteMean s w f + discreteMean s w g := by
  simp [discreteMean_apply, mul_add, Finset.sum_add_distrib]

theorem discreteMean_sub {ι : Type*} (s : Finset ι) (w f g : ι → ℝ) :
    discreteMean s w (f - g) = discreteMean s w f - discreteMean s w g := by
  simp [discreteMean_apply, mul_sub, Finset.sum_sub_distrib]

theorem discreteMean_smul {ι : Type*} (s : Finset ι) (w : ι → ℝ) (c : ℝ) (f : ι → ℝ) :
    discreteMean s w (fun i ↦ c * f i) = c * discreteMean s w f := by
  simp_rw [discreteMean_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

theorem discreteMean_nonneg {ι : Type*} (s : Finset ι) {w f : ι → ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hf : ∀ i ∈ s, 0 ≤ f i) : 0 ≤ discreteMean s w f :=
  Finset.sum_nonneg fun i hi ↦ mul_nonneg (hw i hi) (hf i hi)

theorem discreteMean_mono {ι : Type*} (s : Finset ι) {w f g : ι → ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    discreteMean s w f ≤ discreteMean s w g :=
  Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (hfg i hi) (hw i hi)

theorem discreteMean_mem_Icc {ι : Type*} (s : Finset ι) {w f : ι → ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hw_sum : ∑ i ∈ s, w i = 1)
    {m M : ℝ} (hlo : ∀ i ∈ s, m ≤ f i) (hhi : ∀ i ∈ s, f i ≤ M) :
    discreteMean s w f ∈ Set.Icc m M :=
  ⟨(discreteMean_const s hw_sum m).symm.trans_le (discreteMean_mono s hw hlo),
    (discreteMean_mono s hw hhi).trans_eq (discreteMean_const s hw_sum M)⟩

/-- Weighted discrete covariance
`∑ i ∈ s, w i * f i * g i - discreteMean s w f * discreteMean s w g` of `f` and `g` on `s`. -/
@[expose] def discreteCovariance {ι : Type*} (s : Finset ι) (w f g : ι → ℝ) : ℝ :=
  ∑ i ∈ s, w i * f i * g i - discreteMean s w f * discreteMean s w g

/-- Unapplied definitional equality for `discreteCovariance`. -/
theorem discreteCovariance_def {ι : Type*} :
    (discreteCovariance : Finset ι → (ι → ℝ) → (ι → ℝ) → (ι → ℝ) → ℝ) =
      fun s w f g ↦ ∑ i ∈ s, w i * f i * g i - discreteMean s w f * discreteMean s w g := rfl

/-- Evaluation lemma for `discreteCovariance`. -/
theorem discreteCovariance_apply {ι : Type*} (s : Finset ι) (w f g : ι → ℝ) :
    discreteCovariance s w f g =
      ∑ i ∈ s, w i * f i * g i - discreteMean s w f * discreteMean s w g := rfl

theorem discreteCovariance_symm {ι : Type*} (s : Finset ι) (w f g : ι → ℝ) :
    discreteCovariance s w f g = discreteCovariance s w g f := by
  simp only [discreteCovariance_apply]
  have h_sum : ∑ i ∈ s, w i * f i * g i = ∑ i ∈ s, w i * g i * f i :=
    Finset.sum_congr rfl fun i _ ↦ by ring
  rw [h_sum, mul_comm (discreteMean s w f) (discreteMean s w g)]

@[simp] theorem discreteCovariance_empty {ι : Type*} (w f g : ι → ℝ) :
    discreteCovariance (∅ : Finset ι) w f g = 0 := by simp [discreteCovariance_apply]

@[simp] theorem discreteCovariance_zero_left {ι : Type*} (s : Finset ι) (w g : ι → ℝ) :
    discreteCovariance s w 0 g = 0 := by simp [discreteCovariance_apply]

@[simp] theorem discreteCovariance_zero_right {ι : Type*} (s : Finset ι) (w f : ι → ℝ) :
    discreteCovariance s w f 0 = 0 := by simp [discreteCovariance_apply]

@[simp] theorem discreteCovariance_const_left {ι : Type*} (s : Finset ι) {w : ι → ℝ}
    (hw : ∑ i ∈ s, w i = 1) (c : ℝ) (g : ι → ℝ) :
    discreteCovariance s w (fun _ ↦ c) g = 0 := by
  simp only [discreteCovariance_apply, discreteMean_const s hw c]
  have h_sum : ∑ i ∈ s, w i * c * g i = c * discreteMean s w g := by
    simp_rw [discreteMean_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [h_sum, sub_self]

@[simp] theorem discreteCovariance_const_right {ι : Type*} (s : Finset ι) {w : ι → ℝ}
    (hw : ∑ i ∈ s, w i = 1) (f : ι → ℝ) (c : ℝ) :
    discreteCovariance s w f (fun _ ↦ c) = 0 := by
  rw [discreteCovariance_symm, discreteCovariance_const_left s hw c f]

/-- Centred sum representation of `discreteCovariance` under normalized weights
`∑ i ∈ s, w i = 1`. -/
theorem discreteCovariance_eq_sum_centered {ι : Type*} (s : Finset ι) {w : ι → ℝ}
    (hw : ∑ i ∈ s, w i = 1) (f g : ι → ℝ) :
    discreteCovariance s w f g =
      ∑ i ∈ s, w i * (f i - discreteMean s w f) * (g i - discreteMean s w g) := by
  set μf := discreteMean s w f
  set μg := discreteMean s w g
  have h_exp : ∀ i : ι, w i * (f i - μf) * (g i - μg) =
      w i * f i * g i - μg * (w i * f i) - μf * (w i * g i) + (μf * μg) * w i := fun i ↦ by ring
  simp_rw [h_exp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hw, mul_one, ← discreteMean_apply s w f, ← discreteMean_apply s w g]
  simp only [discreteCovariance_apply]; ring

/-- Discrete Korkine symmetrization identity for `discreteCovariance` under normalized weights. -/
theorem discreteCovariance_eq_half_sum_sq_diff {ι : Type*} (s : Finset ι) {w : ι → ℝ}
    (hw : ∑ i ∈ s, w i = 1) (f g : ι → ℝ) :
    discreteCovariance s w f g =
      (1 / 2 : ℝ) * ∑ i ∈ s, ∑ j ∈ s, w i * w j * (f i - f j) * (g i - g j) := by
  have h_id := chebyshev_weighted_sum_identity s w f g
  rw [hw, one_mul] at h_id
  simp only [discreteCovariance_apply, discreteMean_apply]; linarith

/-- Shift invariance of `discreteCovariance` under normalized weights `∑ i ∈ s, w i = 1`. -/
theorem discreteCovariance_sub_const {ι : Type*} (s : Finset ι) {w : ι → ℝ}
    (hw : ∑ i ∈ s, w i = 1) (f g : ι → ℝ) (a b : ℝ) :
    discreteCovariance s w (fun i ↦ f i - a) (fun i ↦ g i - b) =
      discreteCovariance s w f g := by
  rw [discreteCovariance_eq_half_sum_sq_diff s hw, discreteCovariance_eq_half_sum_sq_diff s hw]
  exact congrArg ((1 / 2 : ℝ) * ·) (Finset.sum_congr rfl fun i _ ↦
    Finset.sum_congr rfl fun j _ ↦ by ring)

/-- Normalized-weight covariance sign for monovarying functions (`MonovaryOn f g s`). -/
theorem discreteCovariance_nonneg_of_monovaryOn {ι : Type*} (s : Finset ι) {w f g : ι → ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hw_sum : ∑ i ∈ s, w i = 1) (hfg : MonovaryOn f g s) :
    0 ≤ discreteCovariance s w f g := by
  rw [discreteCovariance_apply, discreteMean_apply, discreteMean_apply, sub_nonneg]
  exact chebyshev_normalized_sum_le hw hw_sum hfg

/-- Normalized-weight covariance sign for antivarying functions (`AntivaryOn f g s`). -/
theorem discreteCovariance_nonpos_of_antivaryOn {ι : Type*} (s : Finset ι) {w f g : ι → ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hw_sum : ∑ i ∈ s, w i = 1) (hfg : AntivaryOn f g s) :
    discreteCovariance s w f g ≤ 0 := by
  rw [discreteCovariance_apply, discreteMean_apply, discreteMean_apply, sub_nonpos]
  exact chebyshev_normalized_sum_ge hw hw_sum hfg

/-- Weighted discrete variance `discreteCovariance s w f f` of `f` on `s`. -/
@[expose] def discreteVariance {ι : Type*} (s : Finset ι) (w f : ι → ℝ) : ℝ :=
  discreteCovariance s w f f

/-- Unapplied definitional equality for `discreteVariance`. -/
theorem discreteVariance_def {ι : Type*} :
    (discreteVariance : Finset ι → (ι → ℝ) → (ι → ℝ) → ℝ) =
      fun s w f ↦ discreteCovariance s w f f := rfl

/-- Evaluation lemma for `discreteVariance`. -/
theorem discreteVariance_apply {ι : Type*} (s : Finset ι) (w f : ι → ℝ) :
    discreteVariance s w f = discreteCovariance s w f f := rfl

/-- Uncentred expansion
`discreteVariance s w f = ∑ i ∈ s, w i * f i ^ 2 - discreteMean s w f ^ 2`. -/
theorem discreteVariance_eq_sum_sq_sub {ι : Type*} (s : Finset ι) (w f : ι → ℝ) :
    discreteVariance s w f = ∑ i ∈ s, w i * f i ^ 2 - discreteMean s w f ^ 2 := by
  simp only [discreteVariance_apply, discreteCovariance_apply, sq]
  exact congrArg (· - discreteMean s w f * discreteMean s w f)
    (Finset.sum_congr rfl fun i _ ↦ by ring)

/-- Centred square sum representation of `discreteVariance` under normalized weights. -/
theorem discreteVariance_eq_sum_centered_sq {ι : Type*} (s : Finset ι) {w : ι → ℝ}
    (hw : ∑ i ∈ s, w i = 1) (f : ι → ℝ) :
    discreteVariance s w f = ∑ i ∈ s, w i * (f i - discreteMean s w f) ^ 2 := by
  rw [discreteVariance_apply, discreteCovariance_eq_sum_centered s hw f f]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Nonnegativity of `discreteVariance` for nonnegative weights summing to `1`. -/
theorem discreteVariance_nonneg {ι : Type*} (s : Finset ι) {w : ι → ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hw_sum : ∑ i ∈ s, w i = 1) (f : ι → ℝ) :
    0 ≤ discreteVariance s w f := by
  rw [discreteVariance_eq_sum_centered_sq s hw_sum f]
  exact Finset.sum_nonneg fun i hi ↦ mul_nonneg (hw i hi) (sq_nonneg _)

@[simp] theorem discreteVariance_empty {ι : Type*} (w f : ι → ℝ) :
    discreteVariance (∅ : Finset ι) w f = 0 := by simp [discreteVariance_apply]

@[simp] theorem discreteVariance_zero {ι : Type*} (s : Finset ι) (w : ι → ℝ) :
    discreteVariance s w 0 = 0 := by simp [discreteVariance_apply]

@[simp] theorem discreteVariance_const {ι : Type*} (s : Finset ι) {w : ι → ℝ}
    (hw : ∑ i ∈ s, w i = 1) (c : ℝ) : discreteVariance s w (fun _ ↦ c) = 0 := by
  rw [discreteVariance_apply, discreteCovariance_const_left s hw c (fun _ ↦ c)]

theorem discreteVariance_sub_const {ι : Type*} (s : Finset ι) {w : ι → ℝ}
    (hw : ∑ i ∈ s, w i = 1) (f : ι → ℝ) (c : ℝ) :
    discreteVariance s w (fun i ↦ f i - c) = discreteVariance s w f :=
  discreteCovariance_sub_const s hw f f c c

theorem discreteVariance_smul {ι : Type*} (s : Finset ι) (w : ι → ℝ) (c : ℝ) (f : ι → ℝ) :
    discreteVariance s w (fun i ↦ c * f i) = c ^ 2 * discreteVariance s w f := by
  simp only [discreteVariance_eq_sum_sq_sub, discreteMean_smul]
  have h_sum : ∑ i ∈ s, w i * (c * f i) ^ 2 = c ^ 2 * ∑ i ∈ s, w i * f i ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [h_sum]; ring

/-- **Discrete Cauchy–Schwarz inequality for `discreteCovariance`**:
`|discreteCovariance s w f g| ≤ √(discreteVariance s w f) * √(discreteVariance s w g)`. -/
theorem abs_discreteCovariance_le_sqrt_mul_sqrt {ι : Type*} (s : Finset ι) {w : ι → ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hw_sum : ∑ i ∈ s, w i = 1) (f g : ι → ℝ) :
    |discreteCovariance s w f g| ≤
      Real.sqrt (discreteVariance s w f) * Real.sqrt (discreteVariance s w g) := by
  let u : ι → ℝ := fun i ↦ f i - discreteMean s w f
  let v : ι → ℝ := fun i ↦ g i - discreteMean s w g
  have h_lagrange :
      2 * ((∑ i ∈ s, w i * u i ^ 2) * (∑ i ∈ s, w i * v i ^ 2) -
        (∑ i ∈ s, w i * u i * v i) ^ 2) =
        ∑ i ∈ s, ∑ j ∈ s, w i * w j * (u i * v j - u j * v i) ^ 2 := by
    have h_exp : ∀ i j : ι,
        w i * w j * (u i * v j - u j * v i) ^ 2 =
          (w i * u i ^ 2) * (w j * v j ^ 2) - 2 * (w i * u i * v i) * (w j * u j * v j) +
            (w i * v i ^ 2) * (w j * u j ^ 2) := fun i j ↦ by ring
    simp_rw [h_exp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, ← Finset.mul_sum]
    ring
  have h_nonneg : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, w i * w j * (u i * v j - u j * v i) ^ 2 :=
    Finset.sum_nonneg fun i hi ↦ Finset.sum_nonneg fun j hj ↦
      mul_nonneg (mul_nonneg (hw i hi) (hw j hj)) (sq_nonneg _)
  have h_sq_cs :
      (∑ i ∈ s, w i * u i * v i) ^ 2 ≤
        (∑ i ∈ s, w i * u i ^ 2) * (∑ i ∈ s, w i * v i ^ 2) := by linarith
  rw [← discreteCovariance_eq_sum_centered s hw_sum f g,
    ← discreteVariance_eq_sum_centered_sq s hw_sum f,
    ← discreteVariance_eq_sum_centered_sq s hw_sum g] at h_sq_cs
  have h_prod_nonneg : 0 ≤ discreteVariance s w f * discreteVariance s w g :=
    mul_nonneg (discreteVariance_nonneg s hw hw_sum f) (discreteVariance_nonneg s hw hw_sum g)
  rw [← Real.sq_sqrt h_prod_nonneg] at h_sq_cs
  rw [← Real.sqrt_mul (discreteVariance_nonneg s hw hw_sum f)]
  exact abs_le.mpr (abs_le_of_sq_le_sq' h_sq_cs (Real.sqrt_nonneg _))

/-- **Bhatia–Davis discrete variance inequality**: for nonnegative weights `w` on `s` summing to
`1` and `m ≤ f i ≤ M` on `s`,
`discreteVariance s w f ≤ (M - discreteMean s w f) * (discreteMean s w f - m)`. -/
theorem bhatiaDavis_discreteVariance_le
    {ι : Type*} {s : Finset ι} {w f : ι → ℝ} {m M : ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hw_sum : ∑ i ∈ s, w i = 1)
    (hf_lo : ∀ i ∈ s, m ≤ f i) (hf_hi : ∀ i ∈ s, f i ≤ M) :
    discreteVariance s w f ≤ (M - discreteMean s w f) * (discreteMean s w f - m) := by
  have h_pt : ∀ i ∈ s, w i * f i ^ 2 ≤ w i * ((m + M) * f i - m * M) := by
    intro i hi
    have h_nonneg : 0 ≤ (M - f i) * (f i - m) :=
      mul_nonneg (sub_nonneg.mpr (hf_hi i hi)) (sub_nonneg.mpr (hf_lo i hi))
    exact mul_le_mul_of_nonneg_left (by linarith) (hw i hi)
  have h_sum : ∑ i ∈ s, w i * f i ^ 2 ≤ (m + M) * discreteMean s w f - m * M := by
    have h1 := Finset.sum_le_sum h_pt
    have h_rhs :
        ∑ i ∈ s, w i * ((m + M) * f i - m * M) = (m + M) * discreteMean s w f - m * M := by
      have h_term : ∀ i : ι,
          w i * ((m + M) * f i - m * M) = (m + M) * (w i * f i) - (m * M) * w i :=
        fun i ↦ by ring
      simp_rw [h_term, Finset.sum_sub_distrib, ← Finset.mul_sum, hw_sum, mul_one,
        ← discreteMean_apply s w f]
    linarith
  rw [discreteVariance_eq_sum_sq_sub]; linarith

/-- **Popoviciu's discrete variance inequality**: for nonnegative weights `w` on `s` summing to `1`
and `m ≤ f i ≤ M` on `s`, `discreteVariance s w f ≤ (M - m) ^ 2 / 4`. -/
theorem popoviciu_discreteVariance_le
    {ι : Type*} {s : Finset ι} {w f : ι → ℝ} {m M : ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hw_sum : ∑ i ∈ s, w i = 1)
    (hf_lo : ∀ i ∈ s, m ≤ f i) (hf_hi : ∀ i ∈ s, f i ≤ M) :
    discreteVariance s w f ≤ (M - m) ^ 2 / 4 := by
  calc discreteVariance s w f
      ≤ (M - discreteMean s w f) * (discreteMean s w f - m) :=
        bhatiaDavis_discreteVariance_le hw hw_sum hf_lo hf_hi
    _ ≤ (M - m) ^ 2 / 4 := by
        nlinarith [sq_nonneg ((M - discreteMean s w f) - (discreteMean s w f - m))]

private noncomputable def uniformIocMeasure (a b : ℝ) : Measure ℝ :=
  (ENNReal.ofReal (b - a)⁻¹) • (volume.restrict (Set.Ioc a b))

private lemma isProbabilityMeasure_uniformIoc {a b : ℝ} (hab : a < b) :
    IsProbabilityMeasure (uniformIocMeasure a b) := by
  refine ⟨?_⟩
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  rw [uniformIocMeasure, smul_apply, smul_eq_mul, Measure.restrict_apply MeasurableSet.univ,
    Set.univ_inter, Real.volume_Ioc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hba_pos.le),
    inv_mul_cancel₀ hba_pos.ne', ENNReal.ofReal_one]

private lemma uniformIocMeasure_integral_eq {a b : ℝ} (hab : a < b) (h : ℝ → ℝ) :
    ∫ x, h x ∂(uniformIocMeasure a b) = (b - a)⁻¹ * ∫ x in a..b, h x := by
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  rw [uniformIocMeasure, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr hba_pos.le), smul_eq_mul,
    intervalIntegral.integral_of_le hab.le]

private lemma uniformIocMeasure_integrable_of_intervalIntegrable
    {a b : ℝ} (hab : a < b) {h : ℝ → ℝ} (hh : IntervalIntegrable h volume a b) :
    Integrable h (uniformIocMeasure a b) :=
  ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mp hh).smul_measure
    ENNReal.ofReal_ne_top

private lemma uniformIocMeasure_ae_mem_Icc
    {a b m M : ℝ} {h : ℝ → ℝ} (hh : ∀ x ∈ Set.Icc a b, h x ∈ Set.Icc m M) :
    ∀ᵐ x ∂(uniformIocMeasure a b), h x ∈ Set.Icc m M := by
  have h_ioc : ∀ᵐ x ∂(volume.restrict (Set.Ioc a b)), h x ∈ Set.Icc m M := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact hh x (Set.Ioc_subset_Icc_self hx)
  rw [ae_iff, uniformIocMeasure, smul_apply, ae_iff.mp h_ioc, smul_zero]

/-- **Interval-integral Bhatia–Davis variance inequality**: for `a < b` and `f` integrable with
square integrable on `[a, b]` satisfying `m ≤ f x ≤ M` on `[a, b]`,
`(b - a)⁻¹ * (∫ x in a..b, f x ^ 2) - ((b - a)⁻¹ * ∫ x in a..b, f x) ^ 2 ≤
  (M - (b - a)⁻¹ * ∫ x in a..b, f x) * (((b - a)⁻¹ * ∫ x in a..b, f x) - m)`. -/
theorem bhatiaDavis_intervalIntegral_variance_le
    {a b m M : ℝ} {f : ℝ → ℝ} (hab : a < b)
    (hf_lo : ∀ x ∈ Set.Icc a b, m ≤ f x) (hf_hi : ∀ x ∈ Set.Icc a b, f x ≤ M)
    (hf_int : IntervalIntegrable f volume a b)
    (hf2_int : IntervalIntegrable (fun x ↦ f x ^ 2) volume a b) :
    (b - a)⁻¹ * (∫ x in a..b, f x ^ 2) - ((b - a)⁻¹ * ∫ x in a..b, f x) ^ 2 ≤
      (M - (b - a)⁻¹ * ∫ x in a..b, f x) * (((b - a)⁻¹ * ∫ x in a..b, f x) - m) := by
  let P := uniformIocMeasure a b
  have : IsProbabilityMeasure P := isProbabilityMeasure_uniformIoc hab
  have hfP : Integrable f P := uniformIocMeasure_integrable_of_intervalIntegrable hab hf_int
  have hf2P : Integrable (f * f) P := by
    have h_eq : f * f = fun x ↦ f x ^ 2 := by ext x; simp [sq]
    rw [h_eq]
    exact uniformIocMeasure_integrable_of_intervalIntegrable hab hf2_int
  have hbdd : ∀ᵐ x ∂P, f x ∈ Set.Icc m M :=
    uniformIocMeasure_ae_mem_Icc fun x hx ↦ ⟨hf_lo x hx, hf_hi x hx⟩
  have h_bd := (ProbabilityTheory.variance_le_sub_mul_sub_and_quarter_sq
    hfP.aemeasurable hbdd).1
  rw [← ProbabilityTheory.covariance_self hfP.aemeasurable,
    ProbabilityTheory.covariance_eq_sub_of_integrable_mul hfP hfP hf2P] at h_bd
  have h_mean : P[f] = (b - a)⁻¹ * ∫ x in a..b, f x := uniformIocMeasure_integral_eq hab f
  have h_sq_mean : P[f * f] = (b - a)⁻¹ * ∫ x in a..b, f x ^ 2 := by
    have h_eq : f * f = fun x ↦ f x ^ 2 := by ext x; simp [sq]
    rw [h_eq]
    exact uniformIocMeasure_integral_eq hab (fun x ↦ f x ^ 2)
  rw [h_mean, h_sq_mean, ← sq] at h_bd
  exact h_bd

/-- **Interval-integral Popoviciu variance inequality**: for `a < b` and `f` integrable with square
integrable on `[a, b]` satisfying `m ≤ f x ≤ M` on `[a, b]`,
`(b - a)⁻¹ * (∫ x in a..b, f x ^ 2) - ((b - a)⁻¹ * ∫ x in a..b, f x) ^ 2 ≤ (M - m) ^ 2 / 4`. -/
theorem popoviciu_intervalIntegral_variance_le
    {a b m M : ℝ} {f : ℝ → ℝ} (hab : a < b)
    (hf_lo : ∀ x ∈ Set.Icc a b, m ≤ f x) (hf_hi : ∀ x ∈ Set.Icc a b, f x ≤ M)
    (hf_int : IntervalIntegrable f volume a b)
    (hf2_int : IntervalIntegrable (fun x ↦ f x ^ 2) volume a b) :
    (b - a)⁻¹ * (∫ x in a..b, f x ^ 2) - ((b - a)⁻¹ * ∫ x in a..b, f x) ^ 2 ≤
      (M - m) ^ 2 / 4 := by
  have h_bd := bhatiaDavis_intervalIntegral_variance_le hab hf_lo hf_hi hf_int hf2_int
  set μ : ℝ := (b - a)⁻¹ * ∫ x in a..b, f x
  nlinarith [sq_nonneg ((M - μ) - (μ - m))]

/-- **Continuous-function interval-integral Popoviciu variance inequality** on `[a, b]`
(`a < b`). -/
theorem popoviciu_intervalIntegral_variance_le_of_continuousOn
    {a b m M : ℝ} {f : ℝ → ℝ} (hab : a < b)
    (hf_cont : ContinuousOn f (Set.Icc a b))
    (hf_lo : ∀ x ∈ Set.Icc a b, m ≤ f x) (hf_hi : ∀ x ∈ Set.Icc a b, f x ≤ M) :
    (b - a)⁻¹ * (∫ x in a..b, f x ^ 2) - ((b - a)⁻¹ * ∫ x in a..b, f x) ^ 2 ≤
      (M - m) ^ 2 / 4 :=
  popoviciu_intervalIntegral_variance_le hab hf_lo hf_hi
    (hf_cont.intervalIntegrable_of_Icc hab.le)
    ((hf_cont.pow 2).intervalIntegrable_of_Icc hab.le)

end DiscreteMomentsPopoviciu

/-! ### 6. Sharp Discrete, Interval-Integral, and Probability-Measure Grüss Bounds -/

section GrussBounds

/-- **Sharp discrete Grüss–Chebyshev covariance inequality**: for nonnegative weights `w` on `s`
summing to `1` and bounded functions `m_f ≤ f i ≤ M_f` and `m_g ≤ g i ≤ M_g` on `s`,
`|discreteCovariance s w f g| ≤ (1 / 4) * (M_f - m_f) * (M_g - m_g)`. -/
theorem gruss_discreteChebyshev_covBound
    {ι : Type*} {s : Finset ι} {w f g : ι → ℝ} {m_f M_f m_g M_g : ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hw_sum : ∑ i ∈ s, w i = 1)
    (hf_lo : ∀ i ∈ s, m_f ≤ f i) (hf_hi : ∀ i ∈ s, f i ≤ M_f)
    (hg_lo : ∀ i ∈ s, m_g ≤ g i) (hg_hi : ∀ i ∈ s, g i ≤ M_g) :
    |discreteCovariance s w f g| ≤ (1 / 4 : ℝ) * (M_f - m_f) * (M_g - m_g) := by
  have hs_ne : s.Nonempty := by
    by_contra h_empty
    rw [Finset.not_nonempty_iff_eq_empty.mp h_empty, Finset.sum_empty] at hw_sum
    linarith
  obtain ⟨i₀, hi₀⟩ := hs_ne
  have hMf_nonneg : 0 ≤ M_f - m_f := sub_nonneg.mpr ((hf_lo i₀ hi₀).trans (hf_hi i₀ hi₀))
  have hMg_nonneg : 0 ≤ M_g - m_g := sub_nonneg.mpr ((hg_lo i₀ hi₀).trans (hg_hi i₀ hi₀))
  have h_cs := abs_discreteCovariance_le_sqrt_mul_sqrt s hw hw_sum f g
  have h_vf : Real.sqrt (discreteVariance s w f) ≤ (M_f - m_f) / 2 := by
    have h_pop := popoviciu_discreteVariance_le hw hw_sum hf_lo hf_hi
    rw [show (M_f - m_f) ^ 2 / 4 = ((M_f - m_f) / 2) ^ 2 by ring] at h_pop
    exact (Real.sqrt_le_sqrt h_pop).trans_eq (Real.sqrt_sq (by positivity))
  have h_vg : Real.sqrt (discreteVariance s w g) ≤ (M_g - m_g) / 2 := by
    have h_pop := popoviciu_discreteVariance_le hw hw_sum hg_lo hg_hi
    rw [show (M_g - m_g) ^ 2 / 4 = ((M_g - m_g) / 2) ^ 2 by ring] at h_pop
    exact (Real.sqrt_le_sqrt h_pop).trans_eq (Real.sqrt_sq (by positivity))
  calc |discreteCovariance s w f g|
      ≤ Real.sqrt (discreteVariance s w f) * Real.sqrt (discreteVariance s w g) := h_cs
    _ ≤ ((M_f - m_f) / 2) * ((M_g - m_g) / 2) :=
        mul_le_mul h_vf h_vg (Real.sqrt_nonneg _) (by positivity)
    _ = (1 / 4 : ℝ) * (M_f - m_f) * (M_g - m_g) := by ring

/-- **Sharp interval-integral Grüss inequality**: for `a < b` and integrable `f`, `g`, `f * g` on
`[a, b]` with `m_f ≤ f x ≤ M_f` and `m_g ≤ g x ≤ M_g` on `[a, b]`,
`|(b - a)⁻¹ * (∫ x in a..b, f x * g x) - ((b - a)⁻¹ * ∫ x in a..b, f x) * ((b -
  a)⁻¹ * ∫ x in a..b, g x)| ≤ (1 / 4) * (M_f - m_f) * (M_g - m_g)`. -/
theorem gruss_intervalIntegral_covBound
    {a b m_f M_f m_g M_g : ℝ} {f g : ℝ → ℝ} (hab : a < b)
    (hf_lo : ∀ x ∈ Set.Icc a b, m_f ≤ f x) (hf_hi : ∀ x ∈ Set.Icc a b, f x ≤ M_f)
    (hg_lo : ∀ x ∈ Set.Icc a b, m_g ≤ g x) (hg_hi : ∀ x ∈ Set.Icc a b, g x ≤ M_g)
    (hf_int : IntervalIntegrable f volume a b)
    (hg_int : IntervalIntegrable g volume a b)
    (hfg_int : IntervalIntegrable (fun x ↦ f x * g x) volume a b) :
    |(b - a)⁻¹ * (∫ x in a..b, f x * g x) -
      ((b - a)⁻¹ * ∫ x in a..b, f x) * ((b - a)⁻¹ * ∫ x in a..b, g x)| ≤
      (1 / 4 : ℝ) * (M_f - m_f) * (M_g - m_g) := by
  let P := uniformIocMeasure a b
  have : IsProbabilityMeasure P := isProbabilityMeasure_uniformIoc hab
  have hfP : Integrable f P := uniformIocMeasure_integrable_of_intervalIntegrable hab hf_int
  have hgP : Integrable g P := uniformIocMeasure_integrable_of_intervalIntegrable hab hg_int
  have hfgP : Integrable (f * g) P :=
    uniformIocMeasure_integrable_of_intervalIntegrable hab hfg_int
  have hfbdd : ∀ᵐ x ∂P, f x ∈ Set.Icc m_f M_f :=
    uniformIocMeasure_ae_mem_Icc fun x hx ↦ ⟨hf_lo x hx, hf_hi x hx⟩
  have hgbdd : ∀ᵐ x ∂P, g x ∈ Set.Icc m_g M_g :=
    uniformIocMeasure_ae_mem_Icc fun x hx ↦ ⟨hg_lo x hx, hg_hi x hx⟩
  have h_gruss := ProbabilityTheory.abs_covariance_le_quarter_mul
    hfP.aemeasurable hfbdd hgP.aemeasurable hgbdd
  rw [ProbabilityTheory.covariance_eq_sub_of_integrable_mul hfP hgP hfgP,
    uniformIocMeasure_integral_eq hab f, uniformIocMeasure_integral_eq hab g] at h_gruss
  have h_prod : P[f * g] = (b - a)⁻¹ * ∫ x in a..b, f x * g x :=
    uniformIocMeasure_integral_eq hab (fun x ↦ f x * g x)
  rwa [h_prod] at h_gruss

/-- **Continuous-function interval-integral Grüss inequality** on `[a, b]` (`a < b`). -/
theorem gruss_intervalIntegral_covBound_of_continuousOn
    {a b m_f M_f m_g M_g : ℝ} {f g : ℝ → ℝ} (hab : a < b)
    (hf_cont : ContinuousOn f (Set.Icc a b)) (hg_cont : ContinuousOn g (Set.Icc a b))
    (hf_lo : ∀ x ∈ Set.Icc a b, m_f ≤ f x) (hf_hi : ∀ x ∈ Set.Icc a b, f x ≤ M_f)
    (hg_lo : ∀ x ∈ Set.Icc a b, m_g ≤ g x) (hg_hi : ∀ x ∈ Set.Icc a b, g x ≤ M_g) :
    |(b - a)⁻¹ * (∫ x in a..b, f x * g x) -
      ((b - a)⁻¹ * ∫ x in a..b, f x) * ((b - a)⁻¹ * ∫ x in a..b, g x)| ≤
      (1 / 4 : ℝ) * (M_f - m_f) * (M_g - m_g) :=
  gruss_intervalIntegral_covBound hab hf_lo hf_hi hg_lo hg_hi
    (hf_cont.intervalIntegrable_of_Icc hab.le)
    (hg_cont.intervalIntegrable_of_Icc hab.le)
    ((hf_cont.mul hg_cont).intervalIntegrable_of_Icc hab.le)

/-- **General probability-measure Grüss covariance inequality** (covariance form): for
`P`-almost everywhere measurable `f, g` bounded almost everywhere in `[m_f, M_f]` and `[m_g, M_g]`,
`|cov[f, g; P]| ≤ (1 / 4) * (M_f - m_f) * (M_g - m_g)`. -/
theorem gruss_probabilityMeasure_covBound
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m_f M_f m_g M_g : ℝ} {f g : Ω → ℝ}
    (hf : AEMeasurable f P) (hfbdd : ∀ᵐ ω ∂P, f ω ∈ Set.Icc m_f M_f)
    (hg : AEMeasurable g P) (hgbdd : ∀ᵐ ω ∂P, g ω ∈ Set.Icc m_g M_g) :
    |cov[f, g; P]| ≤ (1 / 4 : ℝ) * (M_f - m_f) * (M_g - m_g) :=
  ProbabilityTheory.abs_covariance_le_quarter_mul hf hfbdd hg hgbdd

/-- **General probability-measure Grüss covariance inequality** (uncentred integral form):
for `P`-integrable `f, g, f * g` bounded almost everywhere in `[m_f, M_f]` and `[m_g, M_g]`,
`|∫ ω, f ω * g ω ∂P - (∫ ω, f ω ∂P) * (∫ ω, g ω ∂P)| ≤ (1 / 4) * (M_f - m_f) * (M_g - m_g)`. -/
theorem gruss_probabilityMeasure_integral_covBound
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m_f M_f m_g M_g : ℝ} {f g : Ω → ℝ}
    (hf : Integrable f P) (hfbdd : ∀ᵐ ω ∂P, f ω ∈ Set.Icc m_f M_f)
    (hg : Integrable g P) (hgbdd : ∀ᵐ ω ∂P, g ω ∈ Set.Icc m_g M_g)
    (hfg : Integrable (fun ω ↦ f ω * g ω) P) :
    |∫ ω, f ω * g ω ∂P - (∫ ω, f ω ∂P) * (∫ ω, g ω ∂P)| ≤
      (1 / 4 : ℝ) * (M_f - m_f) * (M_g - m_g) := by
  have h_gruss := ProbabilityTheory.abs_covariance_le_quarter_mul
    hf.aemeasurable hfbdd hg.aemeasurable hgbdd
  have hfg' : Integrable (f * g) P := hfg
  rwa [ProbabilityTheory.covariance_eq_sub_of_integrable_mul hf hg hfg'] at h_gruss

/-- **Sharpness witness for Popoviciu's discrete variance inequality** on `Fin 2` with equal
weights `1 / 2, 1 / 2` and values `m, M` (`m ≤ M`). -/
theorem popoviciu_discreteVariance_sharpness {m M : ℝ} (hmM : m ≤ M) :
    let w : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let f : Fin 2 → ℝ := fun i ↦ if i = 0 then m else M
    (∀ i ∈ (Finset.univ : Finset (Fin 2)), 0 ≤ w i) ∧
      (∑ i ∈ (Finset.univ : Finset (Fin 2)), w i = 1) ∧
      (∀ i ∈ (Finset.univ : Finset (Fin 2)), m ≤ f i ∧ f i ≤ M) ∧
      discreteVariance (Finset.univ : Finset (Fin 2)) w f = (M - m) ^ 2 / 4 := by
  intro w f
  refine ⟨fun _ _ ↦ by norm_num, by simp [w], fun i _ ↦ by fin_cases i <;> simp [f, hmM], ?_⟩
  simp only [discreteVariance_eq_sum_sq_sub, discreteMean_apply, w, f, Fin.sum_univ_two,
    ↓reduceIte, Fin.reduceEq]
  ring

/-- **Sharpness witness for the discrete Grüss–Chebyshev inequality** on `Fin 2` with equal weights
`1 / 2, 1 / 2`, achieving exact equality `(1 / 4) * (M_f - m_f) * (M_g - m_g)`. -/
theorem gruss_discreteChebyshev_sharpness
    {m_f M_f m_g M_g : ℝ} (hmMf : m_f ≤ M_f) (hmMg : m_g ≤ M_g) :
    let w : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let f : Fin 2 → ℝ := fun i ↦ if i = 0 then m_f else M_f
    let g : Fin 2 → ℝ := fun i ↦ if i = 0 then m_g else M_g
    (∀ i ∈ (Finset.univ : Finset (Fin 2)), 0 ≤ w i) ∧
      (∑ i ∈ (Finset.univ : Finset (Fin 2)), w i = 1) ∧
      (∀ i ∈ (Finset.univ : Finset (Fin 2)), m_f ≤ f i ∧ f i ≤ M_f) ∧
      (∀ i ∈ (Finset.univ : Finset (Fin 2)), m_g ≤ g i ∧ g i ≤ M_g) ∧
      |discreteCovariance (Finset.univ : Finset (Fin 2)) w f g| =
        (1 / 4 : ℝ) * (M_f - m_f) * (M_g - m_g) := by
  intro w f g
  refine ⟨fun _ _ ↦ by norm_num, by simp [w],
    fun i _ ↦ by fin_cases i <;> simp [f, hmMf],
    fun i _ ↦ by fin_cases i <;> simp [g, hmMg], ?_⟩
  have h_cov :
      discreteCovariance (Finset.univ : Finset (Fin 2)) w f g =
        (1 / 4 : ℝ) * (M_f - m_f) * (M_g - m_g) := by
    simp only [discreteCovariance_apply, discreteMean_apply, w, f, g, Fin.sum_univ_two,
      ↓reduceIte, Fin.reduceEq]
    ring
  rw [h_cov, abs_of_nonneg (by positivity)]

private lemma step_half_eq_indicator :
    (fun x : ℝ ↦ if x < 1 / 2 then (0 : ℝ) else 1) =
      (Set.Ici (1 / 2 : ℝ)).indicator (1 : ℝ → ℝ) := by
  ext x
  split_ifs with hx
  · rw [Set.indicator_of_notMem (not_le.mpr hx)]
  · rw [Set.indicator_of_mem (le_of_not_gt hx)]; rfl

private lemma indicator_Ici_half_integral_unit :
    ∫ x in (0 : ℝ)..1, (Set.Ici (1 / 2 : ℝ)).indicator (1 : ℝ → ℝ) x = 1 / 2 := by
  rw [intervalIntegral.integral_of_le zero_le_one]
  change ∫ x, (Set.Ici (1 / 2 : ℝ)).indicator (1 : ℝ → ℝ) x ∂(volume.restrict (Set.Ioc 0 1)) = 1 / 2
  rw [integral_indicator_one measurableSet_Ici, Measure.real,
    Measure.restrict_apply measurableSet_Ici]
  have h_inter : Set.Ici (1 / 2 : ℝ) ∩ Set.Ioc (0 : ℝ) 1 = Set.Icc (1 / 2 : ℝ) 1 := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Ioc, Set.mem_Icc]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2.2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith, h2⟩⟩
  rw [h_inter, Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)]
  norm_num

private lemma indicator_Ici_half_intervalIntegrable_unit :
    IntervalIntegrable ((Set.Ici (1 / 2 : ℝ)).indicator (1 : ℝ → ℝ)) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  exact (integrableOn_const (by simp)).indicator measurableSet_Ici

/-- **Sharpness witness for the interval-integral Popoviciu variance inequality** via the step
function `x ↦ if x < 1 / 2 then 0 else 1` on `[0, 1]`, achieving exact variance `1 / 4`. -/
theorem popoviciu_intervalIntegral_variance_sharpness :
    let f : ℝ → ℝ := fun x ↦ if x < 1 / 2 then 0 else 1
    (∀ x ∈ Set.Icc (0 : ℝ) 1, (0 : ℝ) ≤ f x ∧ f x ≤ 1) ∧
      IntervalIntegrable f volume 0 1 ∧
      IntervalIntegrable (fun x ↦ f x ^ 2) volume 0 1 ∧
      (1 - 0 : ℝ)⁻¹ * (∫ x in (0 : ℝ)..1, f x ^ 2) -
        ((1 - 0 : ℝ)⁻¹ * ∫ x in (0 : ℝ)..1, f x) ^ 2 = (1 - 0 : ℝ) ^ 2 / 4 := by
  intro f
  have hf2_eq : (fun x ↦ f x ^ 2) = f := by ext x; dsimp only [f]; split_ifs <;> norm_num
  refine ⟨fun x _ ↦ by dsimp only [f]; split_ifs <;> norm_num, ?_, ?_, ?_⟩
  · rw [show f = (Set.Ici (1 / 2 : ℝ)).indicator (1 : ℝ → ℝ) from step_half_eq_indicator]
    exact indicator_Ici_half_intervalIntegrable_unit
  · rw [hf2_eq, show f = (Set.Ici (1 / 2 : ℝ)).indicator (1 : ℝ → ℝ) from step_half_eq_indicator]
    exact indicator_Ici_half_intervalIntegrable_unit
  · rw [hf2_eq, show f = (Set.Ici (1 / 2 : ℝ)).indicator (1 : ℝ → ℝ) from step_half_eq_indicator,
      indicator_Ici_half_integral_unit]
    norm_num

/-- **Sharpness witness for the interval-integral Grüss inequality** via the step function
`x ↦ if x < 1 / 2 then 0 else 1` on `[0, 1]`, achieving exact covariance `1 / 4`. -/
theorem gruss_intervalIntegral_sharpness :
    let f : ℝ → ℝ := fun x ↦ if x < 1 / 2 then 0 else 1
    (∀ x ∈ Set.Icc (0 : ℝ) 1, (0 : ℝ) ≤ f x ∧ f x ≤ 1) ∧
      IntervalIntegrable f volume 0 1 ∧
      IntervalIntegrable (fun x ↦ f x * f x) volume 0 1 ∧
      |(1 - 0 : ℝ)⁻¹ * (∫ x in (0 : ℝ)..1, f x * f x) -
        ((1 - 0 : ℝ)⁻¹ * ∫ x in (0 : ℝ)..1, f x) *
          ((1 - 0 : ℝ)⁻¹ * ∫ x in (0 : ℝ)..1, f x)| =
        (1 / 4 : ℝ) * (1 - 0) * (1 - 0) := by
  intro f
  have hff_eq : (fun x ↦ f x * f x) = f := by ext x; dsimp only [f]; split_ifs <;> norm_num
  refine ⟨fun x _ ↦ by dsimp only [f]; split_ifs <;> norm_num, ?_, ?_, ?_⟩
  · rw [show f = (Set.Ici (1 / 2 : ℝ)).indicator (1 : ℝ → ℝ) from step_half_eq_indicator]
    exact indicator_Ici_half_intervalIntegrable_unit
  · rw [hff_eq, show f = (Set.Ici (1 / 2 : ℝ)).indicator (1 : ℝ → ℝ) from step_half_eq_indicator]
    exact indicator_Ici_half_intervalIntegrable_unit
  · rw [hff_eq, show f = (Set.Ici (1 / 2 : ℝ)).indicator (1 : ℝ → ℝ) from step_half_eq_indicator,
      indicator_Ici_half_integral_unit]
    norm_num

end GrussBounds

end PaperLib.Analysis.MajorizationEquicont
