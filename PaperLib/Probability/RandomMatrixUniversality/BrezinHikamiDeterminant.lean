module

public import PaperLib.Probability.RandomMatrixUniversality.GueJointDensity
public import PaperLib.Probability.RandomMatrixUniversality.BulkCorrelation

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Basic
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Linear
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Multivariate

/-!
# Brézin–Hikami Biorthogonal System and Determinantal Eigenvalue Correlations

This module develops the biorthogonal kernel representation of the exact joint eigenvalue density
for `A + √t GUE(N)` when `A` is an `N × N` Hermitian matrix with distinct eigenvalues:

* `bhPhi`, `bhLagrange`, `bhPsi`, `brezinHikamiKernel`: the Brézin–Hikami biorthogonal family
  and correlation kernel `K_N(u, v) = ∑ j, Φ_j(u) Ψ_j(v)`;
* `integral_bhPsi_mul_bhPhi`: biorthogonality `∫ Ψ_k(x) Φ_j(x) dx = δ_{k, j}`;
* `det_bhPsi_eq_vandermonde_div`: Vandermonde determinant identity
  `det(Ψ_j(x_i)) = Δ(x) / Δ(a)`;
* `mehta_integral_brezinHikamiKernel`: Mehta's integration lemma reducing the `N × N` correlation
  determinant to `(N - k)!` times the `k × k` determinant;
* `integral_empiricalCorrelationSum_add_gue_of_injective`: exact `k`-point determinantal
  correlation formula for `empiricalCorrelationSum` against any bounded continuous test function.
-/

public section
noncomputable section

open Complex Filter Function MeasureTheory Polynomial ProbabilityTheory Set TauCeti.Probability
open scoped ComplexConjugate Matrix NNReal Topology

namespace ProbabilityTheory

/-! ### Biorthogonal system, Vandermonde identity, and kernel properties -/

section BiorthogonalSystem

/-- Gaussian basis function `Φ_j(u) = (2 π t / N)^{-1/2} exp(-N (u - a_j)^2 / (2 t))`. -/
def bhPhi {N : ℕ} (a : Fin N → ℝ) (t : ℝ) (j : Fin N) (u : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi * (t / (N : ℝ))))⁻¹ *
    Real.exp (-(N : ℝ) / (2 * t) * (u - a j) ^ 2)

/-- Definitional expansion of `bhPhi`. -/
theorem bhPhi_def {N : ℕ} (a : Fin N → ℝ) (t : ℝ) (j : Fin N) (u : ℝ) :
    bhPhi a t j u = (Real.sqrt (2 * Real.pi * (t / (N : ℝ))))⁻¹ *
      Real.exp (-(N : ℝ) / (2 * t) * (u - a j) ^ 2) := by rfl

/-- Complex Lagrange interpolation polynomial `L_j(z) = ∏_{m ≠ j} (z - a_m) / (a_j - a_m)`. -/
def bhLagrange {N : ℕ} (a : Fin N → ℝ) (j : Fin N) (z : ℂ) : ℂ :=
  ∏ m ∈ Finset.univ.erase j, (z - (a m : ℂ)) / ((a j : ℂ) - (a m : ℂ))

/-- Definitional expansion of `bhLagrange`. -/
theorem bhLagrange_def {N : ℕ} (a : Fin N → ℝ) (j : Fin N) (z : ℂ) :
    bhLagrange a j z =
      ∏ m ∈ Finset.univ.erase j, (z - (a m : ℂ)) / ((a j : ℂ) - (a m : ℂ)) := by rfl

/-- `bhLagrange a j (a j) = 1` when `a` is injective. -/
@[simp] theorem bhLagrange_self {N : ℕ} {a : Fin N → ℝ} (ha : Function.Injective a) (j : Fin N) :
    bhLagrange a j (a j : ℂ) = 1 := by
  rw [bhLagrange_def]
  refine Finset.prod_eq_one fun m hm ↦ div_self (sub_ne_zero.mpr <|
    Complex.ofReal_injective.ne fun h ↦ Finset.ne_of_mem_erase hm (ha h.symm))

/-- `bhLagrange a j (a k) = 0` for `k ≠ j`. -/
theorem bhLagrange_of_ne {N : ℕ} (a : Fin N → ℝ) {j k : Fin N} (hjk : k ≠ j) :
    bhLagrange a j (a k : ℂ) = 0 := by
  rw [bhLagrange_def]
  exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ k⟩) (by simp)

/-- Kronecker delta property `bhLagrange a j (a k) = if j = k then 1 else 0`. -/
theorem bhLagrange_eq_ite {N : ℕ} {a : Fin N → ℝ} (ha : Function.Injective a) (j k : Fin N) :
    bhLagrange a j (a k : ℂ) = if j = k then 1 else 0 := by
  by_cases h : j = k
  · subst h; simp [bhLagrange_self ha]
  · simp [h, bhLagrange_of_ne a (Ne.symm h)]

/-- Real polynomial representation of `bhLagrange a j`. -/
private def bhLagrangePoly {N : ℕ} (a : Fin N → ℝ) (j : Fin N) : ℝ[X] :=
  ∏ m ∈ Finset.univ.erase j,
    Polynomial.C (a j - a m)⁻¹ * (Polynomial.X - Polynomial.C (a m))

private lemma aeval_bhLagrangePoly {N : ℕ} (a : Fin N → ℝ) (j : Fin N) (z : ℂ) :
    Polynomial.aeval z (bhLagrangePoly a j) = bhLagrange a j z := by
  rw [bhLagrangePoly, bhLagrange_def, map_prod]
  refine Finset.prod_congr rfl fun m _ ↦ ?_
  simp only [map_mul, map_sub, Polynomial.aeval_C, Polynomial.aeval_X, Complex.coe_algebraMap,
    ofReal_inv, ofReal_sub, div_eq_inv_mul]

private lemma eval_bhLagrangePoly {N : ℕ} (a : Fin N → ℝ) (j : Fin N) (x : ℝ) :
    (bhLagrangePoly a j).eval x =
      ∏ m ∈ Finset.univ.erase j, (x - a m) / (a j - a m) := by
  rw [bhLagrangePoly, Polynomial.eval_prod]
  exact Finset.prod_congr rfl fun m _ ↦ by simp [div_eq_inv_mul]

private lemma eval_bhLagrangePoly_eq_ite {N : ℕ} {a : Fin N → ℝ} (ha : Function.Injective a)
    (j k : Fin N) : (bhLagrangePoly a j).eval (a k) = if j = k then 1 else 0 := by
  rw [eval_bhLagrangePoly]
  by_cases h : j = k
  · subst h; simp only [↓reduceIte]
    exact Finset.prod_eq_one fun m hm ↦ div_self (sub_ne_zero.mpr fun heq ↦
      Finset.ne_of_mem_erase hm (ha heq.symm))
  · simp only [h, ↓reduceIte]
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm h, Finset.mem_univ k⟩) (by simp)

private lemma natDegree_bhLagrangePoly_lt {N : ℕ} (hN : 0 < N) (a : Fin N → ℝ) (j : Fin N) :
    (bhLagrangePoly a j).natDegree < N := by
  have h1 := Polynomial.natDegree_prod_le (Finset.univ.erase j)
    (fun m ↦ Polynomial.C (a j - a m)⁻¹ * (Polynomial.X - Polynomial.C (a m)))
  have h2 : ∀ m ∈ Finset.univ.erase j,
      (Polynomial.C (a j - a m)⁻¹ * (Polynomial.X - Polynomial.C (a m))).natDegree ≤ 1 :=
    fun m _ ↦ (Polynomial.natDegree_mul_le).trans (by
      rw [Polynomial.natDegree_C, zero_add]; exact Polynomial.natDegree_X_sub_C_le _)
  have h3 : (bhLagrangePoly a j).natDegree ≤ (Finset.univ.erase j).card :=
    h1.trans ((Finset.sum_le_sum h2).trans (by simp))
  rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin] at h3
  omega

/-- Lagrange interpolation partition of unity: `∑ j, bhLagrange a j z = 1`. -/
theorem sum_bhLagrange_eq_one {N : ℕ} (hN : 0 < N) {a : Fin N → ℝ} (ha : Function.Injective a)
    (z : ℂ) : ∑ j : Fin N, bhLagrange a j z = 1 := by
  let P : ℝ[X] := (∑ j : Fin N, bhLagrangePoly a j) - 1
  have hdeg : P.natDegree < N := by
    refine (Polynomial.natDegree_sub_le _ _).trans_lt (max_lt ?_ (by simpa using hN))
    have hle : (∑ j : Fin N, bhLagrangePoly a j).natDegree ≤ N - 1 :=
      Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ ↦
        Nat.le_sub_one_of_lt (natDegree_bhLagrangePoly_lt hN a j)
    omega
  have hP0 : P = 0 := by
    by_contra hne
    have hroots : Finset.univ.image a ⊆ P.roots.toFinset := by
      intro x hx; obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def]
      change (Polynomial.evalRingHom (a k)) P = 0
      simp only [P, map_sub, map_sum, map_one, Polynomial.coe_evalRingHom,
        eval_bhLagrangePoly_eq_ite ha, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, sub_self]
    have hcard_le : (Finset.univ.image a).card ≤ P.natDegree :=
      (Finset.card_le_card hroots).trans
        ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' P))
    rw [Finset.card_image_of_injective _ ha, Finset.card_univ, Fintype.card_fin] at hcard_le
    omega
  have hev := congrArg (Polynomial.aeval z) (sub_eq_zero.mp hP0)
  simpa only [map_sum, map_one, aeval_bhLagrangePoly] using hev

/-- Biorthogonal polynomial `Ψ_j(v)` defined via the inverse-heat integral of `bhLagrange a j`. -/
def bhPsi {N : ℕ} (a : Fin N → ℝ) (t : ℝ) (j : Fin N) (v : ℝ) : ℝ :=
  ((Real.sqrt (2 * Real.pi * (t / (N : ℝ))))⁻¹ *
    ∫ y : ℝ, bhLagrange a j ((v : ℂ) + (y : ℂ) * Complex.I) *
      ((Real.exp (-(N : ℝ) / (2 * t) * y ^ 2) : ℝ) : ℂ)).re

/-- Definitional expansion of `bhPsi`. -/
theorem bhPsi_def {N : ℕ} (a : Fin N → ℝ) (t : ℝ) (j : Fin N) (v : ℝ) :
    bhPsi a t j v = ((Real.sqrt (2 * Real.pi * (t / (N : ℝ))))⁻¹ *
      ∫ y : ℝ, bhLagrange a j ((v : ℂ) + (y : ℂ) * Complex.I) *
        ((Real.exp (-(N : ℝ) / (2 * t) * y ^ 2) : ℝ) : ℂ)).re := by rfl

/-- The Brézin–Hikami correlation kernel `K_N(u, v) = ∑ j, Φ_j(u) Ψ_j(v)`. -/
def brezinHikamiKernel {N : ℕ} (a : Fin N → ℝ) (t u v : ℝ) : ℝ :=
  ∑ j : Fin N, bhPhi a t j u * bhPsi a t j v

/-- Definitional expansion of `brezinHikamiKernel`. -/
theorem brezinHikamiKernel_def {N : ℕ} (a : Fin N → ℝ) (t u v : ℝ) :
    brezinHikamiKernel a t u v = ∑ j : Fin N, bhPhi a t j u * bhPsi a t j v := by rfl

private def bhVar (N : ℕ) {t : ℝ} (ht : 0 < t) : ℝ≥0 :=
  ⟨t / (N : ℝ), div_nonneg ht.le (Nat.cast_nonneg N)⟩

private lemma bhVar_coe (N : ℕ) {t : ℝ} (ht : 0 < t) : (bhVar N ht : ℝ) = t / (N : ℝ) := rfl

private lemma bhVar_ne_zero {N : ℕ} (hN : 0 < N) {t : ℝ} (ht : 0 < t) : bhVar N ht ≠ 0 :=
  fun h ↦ (div_pos ht (Nat.cast_pos.mpr hN)).ne' (congrArg NNReal.toReal h)

private lemma bhPhi_eq_gaussianPDFReal {N : ℕ} (hN : 0 < N) (a : Fin N → ℝ)
    {t : ℝ} (ht : 0 < t) (j : Fin N) (u : ℝ) :
    bhPhi a t j u = gaussianPDFReal (a j) (bhVar N ht) u := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [bhPhi_def, gaussianPDFReal_def, bhVar_coe]
  dsimp only
  congr 2; field_simp [hNpos.ne', ht.ne']

private lemma bhLagrange_conj {N : ℕ} (a : Fin N → ℝ) (j : Fin N) (z : ℂ) :
    bhLagrange a j (conj z) = conj (bhLagrange a j z) := by
  simp only [bhLagrange_def, map_prod, map_div₀, map_sub, Complex.conj_ofReal]

/-- The complex integral defining `bhPsi` is purely real (`Im = 0`). -/
theorem bhPsi_ofReal {N : ℕ} (a : Fin N → ℝ) (t : ℝ) (j : Fin N) (v : ℝ) :
    ((Real.sqrt (2 * Real.pi * (t / (N : ℝ))))⁻¹ : ℂ) *
        (∫ y : ℝ, bhLagrange a j ((v : ℂ) + (y : ℂ) * Complex.I) *
          ((Real.exp (-(N : ℝ) / (2 * t) * y ^ 2) : ℝ) : ℂ)) =
      (bhPsi a t j v : ℂ) := by
  let Ival : ℂ := (((Real.sqrt (2 * Real.pi * (t / (N : ℝ))))⁻¹ : ℝ) : ℂ) *
    ∫ y : ℝ, bhLagrange a j ((v : ℂ) + (y : ℂ) * Complex.I) *
      ((Real.exp (-(N : ℝ) / (2 * t) * y ^ 2) : ℝ) : ℂ)
  have hconj : conj Ival = Ival := by
    simp only [Ival, map_mul, Complex.conj_ofReal]
    congr 1
    rw [← integral_conj, ← integral_neg_eq_self (fun y : ℝ ↦
      conj (bhLagrange a j ((v : ℂ) + (y : ℂ) * Complex.I) *
        ((Real.exp (-(N : ℝ) / (2 * t) * y ^ 2) : ℝ) : ℂ))) volume]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    rw [map_mul, ← bhLagrange_conj, Complex.conj_ofReal]
    congr 1
    · congr 1; simp [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    · simp
  have him : Ival.im = 0 := by
    have h := congrArg Complex.im hconj
    simp only [Complex.conj_im] at h; linarith
  rw [bhPsi_def, ← Complex.ofReal_inv]
  change Ival = (Ival.re : ℂ)
  exact Complex.ext rfl (by simp [him])

private lemma integrable_pow_mul_exp_neg_sq {c : ℝ} (hc : 0 < c) (n : ℕ) :
    Integrable (fun y : ℝ ↦ |y| ^ n * Real.exp (-c * y ^ 2)) volume := by
  let v : ℝ≥0 := ⟨(2 * c)⁻¹, by positivity⟩
  have hv : v ≠ 0 := fun h ↦ (by positivity : (0 : ℝ) < (2 * c)⁻¹).ne' (congrArg NNReal.toReal h)
  have hv_val : (v : ℝ) = (2 * c)⁻¹ := rfl
  have hmem : MemLp (fun u : ℝ ↦ |u|) (n : ℝ≥0) (gaussianReal 0 v) :=
    (memLp_id_gaussianReal (n : ℝ≥0)).norm
  have h1 : Integrable (fun u : ℝ ↦ |u| ^ n) (gaussianReal 0 v) :=
    hmem.integrable_norm_rpow'.congr (ae_of_all _ fun u ↦ by
      dsimp only
      rw [ENNReal.coe_toReal, NNReal.coe_natCast, Real.rpow_natCast, Real.norm_eq_abs, abs_abs])
  have hpdf := (integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul hv).mp h1
  have hconst : 0 < Real.sqrt (2 * Real.pi * (2 * c)⁻¹) := by positivity
  refine (hpdf.const_mul (Real.sqrt (2 * Real.pi * (2 * c)⁻¹))).congr (ae_of_all _ fun y ↦ ?_)
  dsimp only [smul_eq_mul]; rw [gaussianPDFReal_def, hv_val]; dsimp only
  have hexp : -((y - 0) ^ 2) / (2 * (2 * c)⁻¹) = -c * y ^ 2 := by field_simp [hc.ne']; ring
  rw [hexp]; field_simp [hconst.ne']

private lemma bhPsi_eq_integral_gaussianReal {N : ℕ} (hN : 0 < N) (a : Fin N → ℝ)
    {t : ℝ} (ht : 0 < t) (j : Fin N) (v : ℝ) :
    (bhPsi a t j v : ℂ) =
      ∫ y : ℝ, bhLagrange a j ((v : ℂ) + (y : ℂ) * Complex.I)
        ∂gaussianReal 0 (bhVar N ht) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [← bhPsi_ofReal, integral_gaussianReal_eq_integral_smul (bhVar_ne_zero hN ht),
    ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only; rw [Complex.real_smul, gaussianPDFReal_def, bhVar_coe]; dsimp only
  have hexp : -((y - 0) ^ 2) / (2 * (t / (N : ℝ))) = -(N : ℝ) / (2 * t) * y ^ 2 := by
    field_simp [hNpos.ne', ht.ne']; ring
  rw [hexp]; push_cast; ring

private lemma integrable_complex_gaussian_pow {v : ℝ≥0} (n : ℕ) :
    Integrable (fun u : ℝ ↦ ((u : ℂ)) ^ n) (gaussianReal 0 v) := by
  have h1 := (memLp_id_gaussianReal (μ := (0 : ℝ)) (v := v) (n : ℝ≥0)).integrable_norm_rpow'
  refine h1.mono' (by fun_prop : Continuous _).aestronglyMeasurable (ae_of_all _ fun u ↦ ?_)
  simp [Real.rpow_natCast]

private lemma iMoment_eq {N : ℕ} (hN : 0 < N) {t : ℝ} (ht : 0 < t) (m : ℕ) :
    (∫ y : ℝ, ((y : ℂ) * Complex.I) ^ m ∂gaussianReal 0 (bhVar N ht)) =
      ((∫ y : ℝ, ((y : ℂ) * Complex.I) ^ m ∂gaussianReal 0 (bhVar N ht)).re : ℂ) := by
  let Ival : ℂ := ∫ y : ℝ, ((y : ℂ) * Complex.I) ^ m ∂gaussianReal 0 (bhVar N ht)
  have hconj : conj Ival = Ival := by
    simp only [Ival, ← integral_conj, integral_gaussianReal_eq_integral_smul (bhVar_ne_zero hN ht)]
    rw [← integral_neg_eq_self (fun y : ℝ ↦
      conj (gaussianPDFReal 0 (bhVar N ht) y • ((y : ℂ) * Complex.I) ^ m)) volume]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only; rw [Complex.real_smul, Complex.real_smul, gaussianPDFReal_def]
    simp only [sub_zero, neg_sq, map_mul, map_pow, ofReal_neg, map_neg, Complex.conj_ofReal,
      Complex.conj_I]
    congr 1
    rw [show -((y : ℂ)) * -Complex.I = (y : ℂ) * Complex.I by ring]
  have him : Ival.im = 0 := by
    have h := congrArg Complex.im hconj
    simp only [Complex.conj_im] at h; linarith
  change Ival = (Ival.re : ℂ)
  exact Complex.ext rfl (by simp [him])

private lemma bhPsi_eq_sum_monomial {N : ℕ} (hN : 0 < N) (a : Fin N → ℝ)
    {t : ℝ} (ht : 0 < t) (j : Fin N) (v : ℝ) :
    bhPsi a t j v = ∑ d : Fin N, (bhLagrangePoly a j).coeff d *
      ∑ r ∈ Finset.range (d.val + 1), (d.val.choose r : ℝ) * v ^ r *
        (∫ y : ℝ, ((y : ℂ) * Complex.I) ^ (d.val - r) ∂gaussianReal 0 (bhVar N ht)).re := by
  suffices hC : (bhPsi a t j v : ℂ) =
      ((∑ d : Fin N, (bhLagrangePoly a j).coeff d *
        ∑ r ∈ Finset.range (d.val + 1), (d.val.choose r : ℝ) * v ^ r *
          (∫ y : ℝ, ((y : ℂ) * Complex.I) ^ (d.val -
              r) ∂gaussianReal 0 (bhVar N ht)).re : ℝ) : ℂ) by
    exact Complex.ofReal_injective hC
  rw [bhPsi_eq_integral_gaussianReal hN a ht j v]
  have hP (y : ℝ) : bhLagrange a j ((v : ℂ) + (y : ℂ) * Complex.I) =
      ∑ d : Fin N, ((bhLagrangePoly a j).coeff d : ℂ) *
        ∑ r ∈ Finset.range (d.val + 1), ((d.val.choose r : ℕ) : ℂ) * (v : ℂ) ^ r *
          ((y : ℂ) * Complex.I) ^ (d.val - r) := by
    rw [← aeval_bhLagrangePoly, Polynomial.aeval_eq_sum_range'
      (natDegree_bhLagrangePoly_lt hN a j), ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [add_pow, Complex.real_smul]
    congr 1; exact Finset.sum_congr rfl fun r _ ↦ by ring
  simp_rw [hP]
  have hint_term (d r : ℕ) : Integrable (fun y : ℝ ↦
      ((d.choose r : ℕ) : ℂ) * (v : ℂ) ^ r * ((y : ℂ) * Complex.I) ^ (d - r))
      (gaussianReal 0 (bhVar N ht)) := by
    have : (fun y : ℝ ↦ ((d.choose r : ℕ) : ℂ) * (v : ℂ) ^ r *
        ((y : ℂ) * Complex.I) ^ (d - r)) = fun y : ℝ ↦
        (((d.choose r : ℕ) : ℂ) * (v : ℂ) ^ r * Complex.I ^ (d - r)) * (y : ℂ) ^ (d - r) := by
      ext y; rw [mul_pow]; ring
    rw [this]; exact (integrable_complex_gaussian_pow (d - r)).const_mul _
  rw [integral_finsetSum _ fun d _ ↦
    (integrable_finsetSum _ fun r _ ↦ hint_term d.val r).const_mul _]
  push_cast
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [integral_const_mul, integral_finsetSum _ fun r _ ↦ hint_term d.val r]
  congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [integral_const_mul]
  exact congrArg _ (iMoment_eq hN ht (d.val - r))

/-- Continuity of `bhPhi a t j`. -/
theorem continuous_bhPhi {N : ℕ} (a : Fin N → ℝ) (t : ℝ) (j : Fin N) :
    Continuous (bhPhi a t j) := by
  have heq : bhPhi a t j = fun u ↦ (Real.sqrt (2 * Real.pi * (t / (N : ℝ))))⁻¹ *
      Real.exp (-(N : ℝ) / (2 * t) * (u - a j) ^ 2) := rfl
  rw [heq]; fun_prop

/-- Continuity of `bhPsi a t j`. -/
theorem continuous_bhPsi {N : ℕ} (hN : 0 < N) (a : Fin N → ℝ) {t : ℝ} (ht : 0 < t) (j : Fin N) :
    Continuous (bhPsi a t j) := by
  have heq : bhPsi a t j = fun v ↦ ∑ d : Fin N, (bhLagrangePoly a j).coeff d *
      ∑ r ∈ Finset.range (d.val + 1), (d.val.choose r : ℝ) * v ^ r *
        (∫ y : ℝ, ((y : ℂ) * Complex.I) ^ (d.val - r) ∂gaussianReal 0 (bhVar N ht)).re :=
    funext (bhPsi_eq_sum_monomial hN a ht j)
  rw [heq]; fun_prop

/-- Joint continuity of `brezinHikamiKernel a t`. -/
theorem continuous_brezinHikamiKernel {N : ℕ} (hN : 0 < N) (a : Fin N → ℝ)
    {t : ℝ} (ht : 0 < t) :
    Continuous (fun p : ℝ × ℝ ↦ brezinHikamiKernel a t p.1 p.2) := by
  have heq : (fun p : ℝ × ℝ ↦ brezinHikamiKernel a t p.1 p.2) =
      fun p ↦ ∑ j : Fin N, bhPhi a t j p.1 * bhPsi a t j p.2 := rfl
  rw [heq]
  exact continuous_finsetSum _ fun j _ ↦
    ((continuous_bhPhi a t j).comp continuous_fst).mul
      ((continuous_bhPsi hN a ht j).comp continuous_snd)

/-- Complex Gaussian moments vanish for positive degree via 2D rotation invariance:
`∫ u, ∫ y, (u + i y)^n ∂N(0, v) ∂N(0, v) = if n = 0 then 1 else 0`. -/
private lemma integral_complex_gaussian_pow {v : ℝ≥0} (hv : v ≠ 0) (n : ℕ) :
    (∫ u : ℝ, (∫ y : ℝ, ((u : ℂ) + (y : ℂ) * Complex.I) ^ n ∂gaussianReal 0 v)
      ∂gaussianReal 0 v) = if n = 0 then 1 else 0 := by
  rcases n with _ | m
  · simp
  · simp only [Nat.succ_ne_zero, ↓reduceIte]
    have hv_pos : (0 : ℝ) < v := lt_of_le_of_ne v.val_nonneg (Ne.symm (NNReal.coe_ne_zero.mpr hv))
    let c : ℝ := (2 * (v : ℝ))⁻¹
    have hc : 0 < c := by positivity
    let f2 : (Fin 2 → ℝ) → ℂ := fun p ↦
      ((Real.exp (-c * (p 0 ^ 2 + p 1 ^ 2)) : ℝ) : ℂ) *
        ((p 0 : ℂ) + (p 1 : ℂ) * Complex.I) ^ (m + 1)
    let C0 : ℂ := ((Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ : ℂ) ^ 2
    have hint1d : Integrable (fun u : ℝ ↦ (1 + |u|) ^ (m + 1) * Real.exp (-c * u ^ 2)) volume := by
      have hsum : ∀ u : ℝ, (1 + |u|) ^ (m + 1) * Real.exp (-c * u ^ 2) =
          ∑ k ∈ Finset.range (m + 2),
            ((m + 1).choose k : ℝ) * (|u| ^ k * Real.exp (-c * u ^ 2)) := fun u ↦ by
        rw [add_comm 1 |u|, add_pow, Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      simp_rw [hsum]
      exact integrable_finsetSum _ fun k _ ↦ (integrable_pow_mul_exp_neg_sq hc k).const_mul _
    have hf2_int : Integrable f2 (volume : Measure (Fin 2 → ℝ)) := by
      have hprod : Integrable (fun p : Fin 2 → ℝ ↦
          ∏ i : Fin 2, ((1 + |p i|) ^ (m + 1) * Real.exp (-c * p i ^ 2))) volume :=
        Integrable.fintype_prod (μ := fun _ : Fin 2 ↦ (volume : Measure ℝ)) fun _ ↦ hint1d
      refine (hprod.const_mul ((2 : ℝ) ^ (m + 1))).mono'
        (by unfold f2; fun_prop : Continuous f2).aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
      have h1 : ‖(p 0 : ℂ) + (p 1 : ℂ) * Complex.I‖ ≤ |p 0| + |p 1| :=
        (norm_add_le _ _).trans (by simp)
      have h2 : |p 0| + |p 1| ≤ 2 * ((1 + |p 0|) * (1 + |p 1|)) := by
        nlinarith [abs_nonneg (p 0), abs_nonneg (p 1)]
      rw [Fin.prod_univ_two, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _), show -c * (p 0 ^ 2 + p 1 ^ 2) =
          -c * p 0 ^ 2 + -c * p 1 ^ 2 by ring, Real.exp_add]
      calc Real.exp (-c * p 0 ^ 2) * Real.exp (-c * p 1 ^ 2) *
              ‖(p 0 : ℂ) + (p 1 : ℂ) * Complex.I‖ ^ (m + 1)
          ≤ Real.exp (-c * p 0 ^ 2) * Real.exp (-c * p 1 ^ 2) *
              (2 * ((1 + |p 0|) * (1 + |p 1|))) ^ (m + 1) := by gcongr; exact h1.trans h2
        _ = _ := by rw [mul_pow, mul_pow]; ring
    have hlhs : (∫ u : ℝ, (∫ y : ℝ, ((u : ℂ) + (y : ℂ) * Complex.I) ^ (m + 1) ∂gaussianReal 0 v)
        ∂gaussianReal 0 v) = C0 * ∫ p : Fin 2 → ℝ, f2 p := by
      let e : (ℝ × ℝ) ≃ᵐ (Fin 2 → ℝ) := (MeasurableEquiv.finTwoArrow (α := ℝ)).symm
      have hmp : MeasurePreserving e (volume : Measure (ℝ × ℝ))
          (volume : Measure (Fin 2 → ℝ)) := (volume_preserving_finTwoArrow ℝ).symm
      have hf2_prod : Integrable (fun q : ℝ × ℝ ↦ f2 (e q)) (volume : Measure (ℝ × ℝ)) :=
        (hmp.integrable_comp_emb e.measurableEmbedding).mpr hf2_int
      rw [← hmp.integral_comp' (g := f2), Measure.volume_eq_prod, integral_prod _ hf2_prod,
        ← integral_const_mul, integral_gaussianReal_eq_integral_smul hv]
      refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
      dsimp only
      rw [integral_gaussianReal_eq_integral_smul hv, Complex.real_smul, ← integral_const_mul,
        ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      dsimp only; rw [Complex.real_smul]
      simp only [C0, f2, e, gaussianPDFReal_def, sub_zero, MeasurableEquiv.finTwoArrow_symm_apply,
        Fin.cons_zero, Fin.cons_one, sq]
      rw [show -c * (u * u + y * y) = -(u * u) / (2 * (v : ℝ)) + -(y * y) / (2 * (v : ℝ)) by
        simp only [c]; field_simp [hv_pos.ne']; ring, Real.exp_add]
      push_cast; ring
    rw [hlhs]
    suffices h0 : ∫ p : Fin 2 → ℝ, f2 p = 0 by rw [h0, mul_zero]
    let θ : ℝ := Real.pi / ((m + 1 : ℕ) : ℝ)
    let R : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) :=
      { toFun := fun p ↦ ![Real.cos θ * p 0 - Real.sin θ * p 1,
          Real.sin θ * p 0 + Real.cos θ * p 1]
        invFun := fun p ↦ ![Real.cos θ * p 0 + Real.sin θ * p 1,
          -Real.sin θ * p 0 + Real.cos θ * p 1]
        map_add' := fun p q ↦ by ext i; fin_cases i <;> simp <;> ring
        map_smul' := fun r p ↦ by ext i; fin_cases i <;> simp <;> ring
        left_inv := fun p ↦ by
          ext i; fin_cases i <;> simp
          · linear_combination p 0 * Real.cos_sq_add_sin_sq θ
          · linear_combination p 1 * Real.cos_sq_add_sin_sq θ
        right_inv := fun p ↦ by
          ext i; fin_cases i <;> simp
          · linear_combination p 0 * Real.cos_sq_add_sin_sq θ
          · linear_combination p 1 * Real.cos_sq_add_sin_sq θ }
    have hdet : LinearMap.det (R.symm : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) = 1 := by
      rw [← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin 2)), Matrix.det_fin_two]
      have h00 : LinearMap.toMatrix (Pi.basisFun ℝ (Fin 2)) (Pi.basisFun ℝ (Fin 2))
          (R.symm : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) 0 0 = Real.cos θ := by simp [R]
      have h01 : LinearMap.toMatrix (Pi.basisFun ℝ (Fin 2)) (Pi.basisFun ℝ (Fin 2))
          (R.symm : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) 0 1 = Real.sin θ := by simp [R]
      have h10 : LinearMap.toMatrix (Pi.basisFun ℝ (Fin 2)) (Pi.basisFun ℝ (Fin 2))
          (R.symm : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) 1 0 = -Real.sin θ := by simp [R]
      have h11 : LinearMap.toMatrix (Pi.basisFun ℝ (Fin 2)) (Pi.basisFun ℝ (Fin 2))
          (R.symm : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) 1 1 = Real.cos θ := by simp [R]
      rw [h00, h01, h10, h11]; linear_combination Real.cos_sq_add_sin_sq θ
    have hmeas_R : Measurable R := R.toContinuousLinearEquiv.continuous.measurable
    have hmp_R : MeasurePreserving R volume volume :=
      ⟨hmeas_R, by
        ext s hs
        rw [Measure.map_apply hmeas_R hs,
          Measure.addHaar_preimage_linearEquiv, hdet, abs_one, ENNReal.ofReal_one, one_mul]⟩
    have hf2_rot (p : Fin 2 → ℝ) : f2 (R p) = -f2 p := by
      have hp0 : R p 0 = Real.cos θ * p 0 - Real.sin θ * p 1 := rfl
      have hp1 : R p 1 = Real.sin θ * p 0 + Real.cos θ * p 1 := rfl
      have hsq : R p 0 ^ 2 + R p 1 ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
        rw [hp0, hp1]; linear_combination (p 0 ^ 2 + p 1 ^ 2) * Real.cos_sq_add_sin_sq θ
      have hcx : ((R p 0 : ℂ) + (R p 1 : ℂ) * Complex.I) =
          Complex.exp ((θ : ℂ) * Complex.I) * ((p 0 : ℂ) + (p 1 : ℂ) * Complex.I) := by
        rw [hp0, hp1, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        push_cast; ring_nf; rw [Complex.I_sq]; ring
      have hexp_pow : (Complex.exp ((θ : ℂ) * Complex.I)) ^ (m + 1) = -1 := by
        rw [← exp_natCast_mul]
        have harg : ((m + 1 : ℕ) : ℂ) * ((θ : ℂ) * Complex.I) = (Real.pi : ℂ) * Complex.I := by
          simp only [θ]; push_cast
          have hne : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
          field_simp [hne]
        rw [harg, Complex.exp_pi_mul_I]
      simp only [f2, hsq, hcx, mul_pow, hexp_pow]; ring
    have hcomp : ∫ p : Fin 2 → ℝ, f2 (R p) = ∫ p : Fin 2 → ℝ, f2 p :=
      hmp_R.integral_comp R.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding f2
    have hneg : ∫ p : Fin 2 → ℝ, f2 p = -(∫ p : Fin 2 → ℝ, f2 p) :=
      calc ∫ p : Fin 2 → ℝ, f2 p
          = ∫ p : Fin 2 → ℝ, f2 (R p) := hcomp.symm
        _ = ∫ p : Fin 2 → ℝ, -f2 p := integral_congr_ae (ae_of_all _ hf2_rot)
        _ = -(∫ p : Fin 2 → ℝ, f2 p) := integral_neg _
    have h2 : (2 : ℂ) * ∫ p : Fin 2 → ℝ, f2 p = 0 := by linear_combination hneg
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

private lemma exists_bound_bhPsi {N : ℕ} (hN : 0 < N) (a : Fin N → ℝ) {t : ℝ} (ht : 0 < t)
    (j : Fin N) : ∃ C : ℝ, 0 ≤ C ∧ ∀ v : ℝ, |bhPsi a t j v| ≤ C * (1 + |v|) ^ N := by
  let mCoeff : ℕ → ℝ := fun m ↦ (∫ y : ℝ, ((y : ℂ) * Complex.I) ^ m
    ∂gaussianReal 0 (bhVar N ht)).re
  let C : ℝ := ∑ d : Fin N, |(bhLagrangePoly a j).coeff d| *
    ∑ r ∈ Finset.range (d.val + 1), (d.val.choose r : ℝ) * |mCoeff (d.val - r)|
  refine ⟨C, Finset.sum_nonneg fun d _ ↦ mul_nonneg (abs_nonneg _)
    (Finset.sum_nonneg fun r _ ↦ by positivity), fun v ↦ ?_⟩
  rw [bhPsi_eq_sum_monomial hN a ht j v]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun d _ ↦ ?_
  rw [abs_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (abs_nonneg _)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun r hr ↦ ?_
  have hrN : r ≤ N := le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)) d.isLt.le
  rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow]
  have hpow : |v| ^ r ≤ (1 + |v|) ^ N :=
    (pow_le_pow_left₀ (abs_nonneg v) (by linarith) r).trans
      (pow_le_pow_right₀ (by linarith [abs_nonneg v]) hrN)
  calc (d.val.choose r : ℝ) * |v| ^ r * |mCoeff (d.val - r)|
      = (d.val.choose r : ℝ) * |mCoeff (d.val - r)| * |v| ^ r := by ring
    _ ≤ (d.val.choose r : ℝ) * |mCoeff (d.val - r)| * (1 + |v|) ^ N := by gcongr

private lemma exists_bound_brezinHikamiKernel {N : ℕ} (hN : 0 < N) (a : Fin N → ℝ)
    {t : ℝ} (ht : 0 < t) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧
      ∀ u v : ℝ, |brezinHikamiKernel a t u v| ≤ C * Real.exp (-c * u ^ 2) * (1 + |v|) ^ N := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let c : ℝ := (N : ℝ) / (4 * t)
  have hc : 0 < c := by positivity
  have hquad (j : Fin N) (u : ℝ) :
      -(N : ℝ) / (2 * t) * (u - a j) ^ 2 ≤ (N : ℝ) / (2 * t) * (a j) ^ 2 - c * u ^ 2 := by
    have h2 : -(u - a j) ^ 2 ≤ (a j) ^ 2 - u ^ 2 / 2 := by nlinarith [sq_nonneg (u - 2 * a j)]
    calc -(N : ℝ) / (2 * t) * (u - a j) ^ 2
        = (N : ℝ) / (2 * t) * (-(u - a j) ^ 2) := by ring
      _ ≤ (N : ℝ) / (2 * t) * ((a j) ^ 2 - u ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (N : ℝ) / (2 * t) * (a j) ^ 2 - c * u ^ 2 := by simp only [c]; ring
  choose Cψ hCψ_nn hCψ using fun j : Fin N ↦ exists_bound_bhPsi hN a ht j
  let C : ℝ := ∑ j : Fin N, (Real.sqrt (2 * Real.pi * (t / (N : ℝ))))⁻¹ *
    Real.exp ((N : ℝ) / (2 * t) * (a j) ^ 2) * Cψ j
  refine ⟨C, c, Finset.sum_nonneg fun j _ ↦ by have := hCψ_nn j; positivity, hc, fun u v ↦ ?_⟩
  rw [brezinHikamiKernel_def]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [abs_mul, bhPhi_def, abs_mul, abs_of_nonneg (by positivity), abs_of_pos (Real.exp_pos _)]
  have hexp : Real.exp (-(N : ℝ) / (2 * t) * (u - a j) ^ 2) ≤
      Real.exp ((N : ℝ) / (2 * t) * (a j) ^ 2) * Real.exp (-c * u ^ 2) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith [hquad j u])
  have hphi_le : (Real.sqrt (2 * Real.pi * (t / (N : ℝ))))⁻¹ *
      Real.exp (-(N : ℝ) / (2 * t) * (u - a j) ^ 2) ≤
      (Real.sqrt (2 * Real.pi * (t / (N : ℝ))))⁻¹ *
        (Real.exp ((N : ℝ) / (2 * t) * (a j) ^ 2) * Real.exp (-c * u ^ 2)) :=
    mul_le_mul_of_nonneg_left hexp (inv_nonneg.mpr (Real.sqrt_nonneg _))
  have hmul := mul_le_mul hphi_le (hCψ j v) (abs_nonneg _) (by positivity)
  exact hmul.trans_eq (by ring)

private lemma integrable_bhPsi_mul_bhPhi {N : ℕ} (hN : 0 < N) (a : Fin N → ℝ)
    {t : ℝ} (ht : 0 < t) (k j : Fin N) :
    Integrable (fun x : ℝ ↦ bhPsi a t k x * bhPhi a t j x) volume := by
  obtain ⟨C, _, hC⟩ := exists_bound_bhPsi hN a ht k
  have hmem : MemLp (fun u : ℝ ↦ 1 + |u|) (N : ℝ≥0) (gaussianReal (a j) (bhVar N ht)) :=
    (memLp_const 1).add (memLp_id_gaussianReal (N : ℝ≥0)).norm
  have h1 : Integrable (fun u : ℝ ↦ (1 + |u|) ^ N) (gaussianReal (a j) (bhVar N ht)) :=
    hmem.integrable_norm_rpow'.congr (ae_of_all _ fun u ↦ by
      dsimp only
      rw [ENNReal.coe_toReal, NNReal.coe_natCast, Real.rpow_natCast, Real.norm_eq_abs,
        abs_of_nonneg (by positivity)])
  have hpdf := (integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
    (bhVar_ne_zero hN ht)).mp h1
  refine (hpdf.const_mul C).mono'
    ((continuous_bhPsi hN a ht k).mul (continuous_bhPhi a t j)).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, bhPhi_eq_gaussianPDFReal hN a ht j x,
    abs_of_nonneg (gaussianPDFReal_nonneg _ _ _), smul_eq_mul]
  calc |bhPsi a t k x| * gaussianPDFReal (a j) (bhVar N ht) x
      ≤ (C * (1 + |x|) ^ N) * gaussianPDFReal (a j) (bhVar N ht) x :=
        mul_le_mul_of_nonneg_right (hC x) (gaussianPDFReal_nonneg _ _ _)
    _ = _ := by ring

/-- **Biorthogonality**: `∫ x, Ψ_k(x) Φ_j(x) dx = if k = j then 1 else 0`. -/
theorem integral_bhPsi_mul_bhPhi {N : ℕ} (hN : 0 < N) {a : Fin N → ℝ}
    (ha : Function.Injective a) {t : ℝ} (ht : 0 < t) (k j : Fin N) :
    ∫ x : ℝ, bhPsi a t k x * bhPhi a t j x = if k = j then 1 else 0 := by
  have hvs : bhVar N ht ≠ 0 := bhVar_ne_zero hN ht
  suffices hC : ((∫ x : ℝ, bhPsi a t k x * bhPhi a t j x : ℝ) : ℂ) =
      ((if k = j then (1 : ℝ) else 0 : ℝ) : ℂ) by
    exact Complex.ofReal_injective hC
  have h1 : ((∫ x : ℝ, bhPsi a t k x * bhPhi a t j x : ℝ) : ℂ) =
      ∫ x : ℝ, (bhPsi a t k x : ℂ) ∂gaussianReal (a j) (bhVar N ht) := by
    change Complex.ofRealCLM (∫ x : ℝ, bhPsi a t k x * bhPhi a t j x) = _
    rw [← Complex.ofRealCLM.integral_comp_comm (integrable_bhPsi_mul_bhPhi hN a ht k j),
      integral_gaussianReal_eq_integral_smul hvs]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only [Complex.ofRealCLM_apply]
    rw [Complex.real_smul, bhPhi_eq_gaussianPDFReal hN a ht j x]; push_cast; ring
  rw [h1]
  have hshift : gaussianReal (a j) (bhVar N ht) =
      (gaussianReal 0 (bhVar N ht)).map (fun u ↦ u + a j) := by
    simpa [zero_add] using (gaussianReal_map_add_const (μ := 0) (v := bhVar N ht) (a j)).symm
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ (bhPsi a t k x : ℂ))
      ((gaussianReal 0 (bhVar N ht)).map (fun u ↦ u + a j)) :=
    (Complex.continuous_ofReal.comp (continuous_bhPsi hN a ht k)).aestronglyMeasurable
  rw [hshift, integral_map (by fun_prop) hmeas]
  simp_rw [bhPsi_eq_integral_gaussianReal hN a ht k]
  let Q : ℂ[X] := ((bhLagrangePoly a k).map (algebraMap ℝ ℂ)).comp
    (Polynomial.X + Polynomial.C (a j : ℂ))
  have hQ_eval (u y : ℝ) : bhLagrange a k (((u + a j : ℝ) : ℂ) + (y : ℂ) * Complex.I) =
      ∑ n ∈ Finset.range (Q.natDegree + 1),
        Q.coeff n * ((u : ℂ) + (y : ℂ) * Complex.I) ^ n := by
    rw [← aeval_bhLagrangePoly, Polynomial.aeval_def, ← Polynomial.eval_map,
      show (((u + a j : ℝ) : ℂ) + (y : ℂ) * Complex.I) =
        ((u : ℂ) + (y : ℂ) * Complex.I) + (a j : ℂ) by push_cast; ring,
      ← Polynomial.eval_eq_sum_range]
    simp [Q, Polynomial.eval_comp]
  simp_rw [hQ_eval]
  have hint_inner (u : ℝ) (n : ℕ) : Integrable (fun y : ℝ ↦
      Q.coeff n * ((u : ℂ) + (y : ℂ) * Complex.I) ^ n) (gaussianReal 0 (bhVar N ht)) := by
    have hsplit : (fun y : ℝ ↦ Q.coeff n * ((u : ℂ) + (y : ℂ) * Complex.I) ^ n) =
        fun y : ℝ ↦ ∑ r ∈ Finset.range (n + 1),
          (Q.coeff n * (n.choose r : ℂ) * (u : ℂ) ^ r * Complex.I ^ (n - r)) *
            (y : ℂ) ^ (n - r) := by
      ext y; rw [add_pow, Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ ↦ by rw [mul_pow]; ring
    rw [hsplit]
    exact integrable_finsetSum _ fun r _ ↦ (integrable_complex_gaussian_pow (n - r)).const_mul _
  have hint_outer (n : ℕ) : Integrable (fun u : ℝ ↦
      ∫ y : ℝ, Q.coeff n * ((u : ℂ) + (y : ℂ) * Complex.I) ^ n ∂gaussianReal 0 (bhVar N ht))
      (gaussianReal 0 (bhVar N ht)) := by
    have heq (u : ℝ) : (∫ y : ℝ, Q.coeff n * ((u : ℂ) + (y : ℂ) * Complex.I) ^ n
        ∂gaussianReal 0 (bhVar N ht)) =
        ∑ r ∈ Finset.range (n + 1),
          (Q.coeff n * (n.choose r : ℂ) * Complex.I ^ (n - r) *
            ∫ y : ℝ, (y : ℂ) ^ (n - r) ∂gaussianReal 0 (bhVar N ht)) * (u : ℂ) ^ r := by
      have hsplit : (fun y : ℝ ↦ Q.coeff n * ((u : ℂ) + (y : ℂ) * Complex.I) ^ n) =
          fun y : ℝ ↦ ∑ r ∈ Finset.range (n + 1),
            (Q.coeff n * (n.choose r : ℂ) * (u : ℂ) ^ r * Complex.I ^ (n - r)) *
              (y : ℂ) ^ (n - r) := by
        ext y; rw [add_pow, Finset.mul_sum]
        exact Finset.sum_congr rfl fun r _ ↦ by rw [mul_pow]; ring
      rw [hsplit, integral_finsetSum _ fun r _ ↦
        (integrable_complex_gaussian_pow (n - r)).const_mul _]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [integral_const_mul]; ring
    simp_rw [heq]
    exact integrable_finsetSum _ fun r _ ↦ (integrable_complex_gaussian_pow r).const_mul _
  simp_rw [integral_finsetSum _ fun n _ ↦ hint_inner _ n]
  rw [integral_finsetSum _ fun n _ ↦ hint_outer n]
  have hterm (n : ℕ) : (∫ u : ℝ, (∫ y : ℝ, Q.coeff n * ((u : ℂ) + (y : ℂ) * Complex.I) ^ n
      ∂gaussianReal 0 (bhVar N ht)) ∂gaussianReal 0 (bhVar N ht)) =
      if n = 0 then Q.coeff 0 else 0 := by
    simp_rw [integral_const_mul]
    rw [integral_complex_gaussian_pow hvs n]
    split_ifs with h0
    · subst h0; simp
    · simp
  simp_rw [hterm]
  rw [Finset.sum_ite_eq' _ 0, ite_eq_left (Finset.mem_range.mpr (Nat.succ_pos _)),
    Polynomial.coeff_zero_eq_eval_zero]
  simp only [Q, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
    zero_add, Polynomial.eval_map, ← Polynomial.aeval_def, aeval_bhLagrangePoly,
    bhLagrange_eq_ite ha]
  split_ifs <;> simp

/-- **Vandermonde determinant identity**:
`det(Ψ_j(x_i)) = vandermondeProd x / vandermondeProd a`. -/
theorem det_bhPsi_eq_vandermonde_div {N : ℕ} (hN : 0 < N) {a : Fin N → ℝ}
    (ha : Function.Injective a) {t : ℝ} (ht : 0 < t) (x : Fin N → ℝ) :
    (Matrix.of fun i j : Fin N ↦ bhPsi a t j (x i)).det =
      vandermondeProd x / vandermondeProd a := by
  let mCoeff : ℕ → ℝ := fun m ↦ (∫ y : ℝ, ((y : ℂ) * Complex.I) ^ m
    ∂gaussianReal 0 (bhVar N ht)).re
  let U : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun r d ↦
    if r ≤ d then (d.val.choose r.val : ℝ) * mCoeff (d.val - r.val) else 0
  let C : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun d j ↦ (bhLagrangePoly a j).coeff d
  have hfac : (Matrix.of fun i j : Fin N ↦ bhPsi a t j (x i)) =
      Matrix.vandermonde x * U * C := by
    ext i j
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.vandermonde_apply, U, C]
    rw [bhPsi_eq_sum_monomial hN a ht j (x i)]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [mul_comm]; congr 1
    have hfin : (∑ r : Fin N, x i ^ r.val *
        (if r ≤ d then (d.val.choose r.val : ℝ) * mCoeff (d.val - r.val) else 0)) =
        ∑ r ∈ Finset.univ.filter (· ≤ d),
          x i ^ r.val * ((d.val.choose r.val : ℝ) * mCoeff (d.val - r.val)) := by
      rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
    rw [hfin]
    symm
    refine Finset.sum_bij (fun (r : Fin N) _ ↦ (r : ℕ))
      (fun r hr ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hr).2))
      (fun r₁ _ r₂ _ h ↦ Fin.ext h)
      (fun r hr ↦ ⟨⟨r, lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)) d.isLt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)⟩,
        rfl⟩)
      (fun r _ ↦ by ring)
  have hU_tri : U.IsUpperTriangular := fun r d hlt ↦ by
    dsimp only [id_eq] at hlt
    simp only [U, Matrix.of_apply]; rw [ite_eq_right (not_le.mpr hlt)]
  have hU_det : U.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hU_tri]
    exact Finset.prod_eq_one fun d _ ↦ by simp [U, mCoeff]
  have hVC : Matrix.vandermonde a * C = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.vandermonde_apply, C, Matrix.of_apply, Matrix.one_apply]
    have hev : (bhLagrangePoly a j).eval (a i) =
        ∑ d : Fin N, a i ^ d.val * (bhLagrangePoly a j).coeff d := by
      rw [Polynomial.eval_eq_sum_range' (natDegree_bhLagrangePoly_lt hN a j),
        ← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun d _ ↦ mul_comm _ _
    rw [← hev, eval_bhLagrangePoly_eq_ite ha j i]
    by_cases h : i = j <;> simp [h, eq_comm]
  have hC_det : C.det = ((Matrix.vandermonde a).det)⁻¹ := by
    have h1 := congrArg Matrix.det hVC
    rw [Matrix.det_mul, Matrix.det_one] at h1
    exact eq_inv_of_mul_eq_one_right h1
  have hvand_sign (y : Fin N → ℝ) :
      vandermondeProd y =
        (∏ i : Fin N, ∏ _j ∈ Finset.Ioi i, (-1 : ℝ)) * (Matrix.vandermonde y).det := by
    rw [vandermondeProd_eq_prod, Matrix.det_vandermonde, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hset : Finset.univ.filter (i < ·) = Finset.Ioi i := by ext j; simp
    rw [hset, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ by ring
  have hsign_ne : (∏ i : Fin N, ∏ _j ∈ Finset.Ioi i, (-1 : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Finset.prod_ne_zero_iff.mpr fun _ _ ↦ by norm_num
  rw [hfac, Matrix.det_mul, Matrix.det_mul, hU_det, mul_one, hC_det, ← div_eq_mul_inv,
    hvand_sign x, hvand_sign a, mul_div_mul_left _ _ hsign_ne]

/-- **Reproducing property** of the Brézin–Hikami kernel:
`∫ x, K_N(u, x) * K_N(x, v) dx = K_N(u, v)`. -/
theorem integral_brezinHikamiKernel_mul {N : ℕ} (hN : 0 < N) {a : Fin N → ℝ}
    (ha : Function.Injective a) {t : ℝ} (ht : 0 < t) (u v : ℝ) :
    ∫ x : ℝ, brezinHikamiKernel a t u x * brezinHikamiKernel a t x v =
      brezinHikamiKernel a t u v := by
  have hexp (x : ℝ) : brezinHikamiKernel a t u x * brezinHikamiKernel a t x v =
      ∑ j : Fin N, ∑ k : Fin N, (bhPhi a t j u * bhPsi a t k v) *
        (bhPsi a t j x * bhPhi a t k x) := by
    simp only [brezinHikamiKernel_def, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  simp_rw [hexp]
  rw [integral_finsetSum _ fun j _ ↦
    integrable_finsetSum _ fun k _ ↦ (integrable_bhPsi_mul_bhPhi hN a ht j k).const_mul _]
  rw [brezinHikamiKernel_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_finsetSum _ fun k _ ↦ (integrable_bhPsi_mul_bhPhi hN a ht j k).const_mul _]
  simp_rw [integral_const_mul, integral_bhPsi_mul_bhPhi hN ha ht]
  simp

/-- **Trace** of the Brézin–Hikami kernel: `∫ x, K_N(x, x) dx = N`. -/
theorem integral_brezinHikamiKernel_diag {N : ℕ} (hN : 0 < N) {a : Fin N → ℝ}
    (ha : Function.Injective a) {t : ℝ} (ht : 0 < t) :
    ∫ x : ℝ, brezinHikamiKernel a t x x = (N : ℝ) := by
  simp_rw [brezinHikamiKernel_def, mul_comm (bhPhi a t _ _)]
  rw [integral_finsetSum _ fun j _ ↦ integrable_bhPsi_mul_bhPhi hN a ht j j]
  simp [integral_bhPsi_mul_bhPhi hN ha ht]

end BiorthogonalSystem

/-! ### Mehta's integration lemma for reproducing determinantal kernels -/

section MehtaIntegration

private def extendPermLast {m : ℕ} (τ : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (m + 1)) where
  toFun := Fin.lastCases (Fin.last m) fun r ↦ (τ r).castSucc
  invFun := Fin.lastCases (Fin.last m) fun r ↦ (τ.symm r).castSucc
  left_inv i := by refine Fin.lastCases ?_ ?_ i <;> simp
  right_inv i := by refine Fin.lastCases ?_ ?_ i <;> simp

private lemma extendPermLast_castSucc {m : ℕ} (τ : Equiv.Perm (Fin m)) (r : Fin m) :
    extendPermLast τ r.castSucc = (τ r).castSucc := by simp [extendPermLast]

private lemma extendPermLast_last {m : ℕ} (τ : Equiv.Perm (Fin m)) :
    extendPermLast τ (Fin.last m) = Fin.last m := by simp [extendPermLast]

private lemma sign_extendPermLast {m : ℕ} (τ : Equiv.Perm (Fin m)) :
    Equiv.Perm.sign (extendPermLast τ) = Equiv.Perm.sign τ := by
  have heq : extendPermLast τ =
      Equiv.Perm.extendDomain τ (Fin.castSuccEmb (n := m)).toEquivRange := by
    ext i; refine Fin.lastCases ?_ (fun r ↦ ?_) i
    · rw [extendPermLast_last, Equiv.Perm.extendDomain_apply_not_subtype]
      rintro ⟨r, hr⟩; exact (Fin.castSucc_ne_last r) hr
    · have h1 : (τ.extendDomain (Fin.castSuccEmb (n := m)).toEquivRange)
          ((Fin.castSuccEmb (n := m)).toEquivRange r) =
          (Fin.castSuccEmb (n := m)).toEquivRange (τ r) :=
        Equiv.Perm.extendDomain_apply_image τ _ r
      rw [extendPermLast_castSucc]; exact congrArg Fin.val h1.symm
  rw [heq, Equiv.Perm.sign_extendDomain]

private def restrictPermLast {m : ℕ} (σ' : Equiv.Perm (Fin (m + 1)))
    (hfix : σ' (Fin.last m) = Fin.last m) : Equiv.Perm (Fin m) where
  toFun r := ⟨(σ' r.castSucc).val, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp
      (σ' r.castSucc).isLt) fun h ↦
    (Fin.castSucc_ne_last r) (σ'.injective ((Fin.ext h).trans hfix.symm))⟩
  invFun r := ⟨(σ'⁻¹ r.castSucc).val, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (σ'⁻¹ r.castSucc).isLt)
    fun h ↦ (Fin.castSucc_ne_last r) (σ'⁻¹.injective ((Fin.ext h).trans
      ((Equiv.Perm.inv_eq_iff_eq.mpr hfix.symm).symm)))⟩
  left_inv r := Fin.ext (by
    change (σ'⁻¹ (⟨(σ' r.castSucc).val, _⟩ : Fin m).castSucc).val = r.val
    rw [show (⟨(σ' r.castSucc).val, _⟩ : Fin m).castSucc = σ' r.castSucc from Fin.ext rfl]; simp)
  right_inv r := Fin.ext (by
    change (σ' (⟨(σ'⁻¹ r.castSucc).val, _⟩ : Fin m).castSucc).val = r.val
    rw [show (⟨(σ'⁻¹ r.castSucc).val, _⟩ : Fin m).castSucc =
        σ'⁻¹ r.castSucc from Fin.ext rfl]; simp)

private def permFinSuccEquiv (m : ℕ) :
    Fin (m + 1) × Equiv.Perm (Fin m) ≃ Equiv.Perm (Fin (m + 1)) where
  toFun p := extendPermLast p.2 * Equiv.swap p.1 (Fin.last m)
  invFun σ := ⟨σ⁻¹ (Fin.last m), restrictPermLast (σ * Equiv.swap (σ⁻¹ (Fin.last m)) (Fin.last m))
    (by simp)⟩
  left_inv := fun ⟨i, τ⟩ ↦ by
    have hi : (extendPermLast τ * Equiv.swap i (Fin.last m))⁻¹ (Fin.last m) = i := by
      rw [Equiv.Perm.inv_eq_iff_eq]; simp [extendPermLast_last]
    refine Prod.ext hi (Equiv.ext fun r ↦ Fin.ext ?_)
    change (((extendPermLast τ * Equiv.swap i (Fin.last m)) *
      Equiv.swap ((extendPermLast τ * Equiv.swap i (Fin.last m))⁻¹ (Fin.last m)) (Fin.last m))
        r.castSucc).val = (τ r).val
    rw [hi, mul_assoc, Equiv.swap_mul_self, mul_one, extendPermLast_castSucc]; rfl
  right_inv σ := by
    ext x
    have hext : extendPermLast (restrictPermLast
        (σ * Equiv.swap (σ⁻¹ (Fin.last m)) (Fin.last m)) (by simp)) =
        σ * Equiv.swap (σ⁻¹ (Fin.last m)) (Fin.last m) := by
      ext k; refine Fin.lastCases ?_ (fun r ↦ ?_) k
      · rw [extendPermLast_last]; simp
      · rw [extendPermLast_castSucc]; rfl
    dsimp only [Equiv.coe_fn_mk]
    rw [hext, mul_assoc, Equiv.swap_mul_self, mul_one]

private lemma integrable_poly_mul_exp {c : ℝ} (hc : 0 < c) (d : ℕ) :
    Integrable (fun u : ℝ ↦ (1 + |u|) ^ d * Real.exp (-c * u ^ 2)) volume := by
  have hsum : ∀ u : ℝ, (1 + |u|) ^ d * Real.exp (-c * u ^ 2) =
      ∑ k ∈ Finset.range (d + 1), (d.choose k : ℝ) * (|u| ^ k * Real.exp (-c * u ^ 2)) :=
    fun u ↦ by
      rw [add_comm 1 |u|, add_pow, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
  simp_rw [hsum]
  exact integrable_finsetSum _ fun k _ ↦ (integrable_pow_mul_exp_neg_sq hc k).const_mul _

private lemma integrable_perm_prod_of_bound (K : ℝ → ℝ → ℝ)
    (hK_cont : Continuous (fun p : ℝ × ℝ ↦ K p.1 p.2))
    {C c : ℝ} (hc : 0 < c) (d : ℕ)
    (hbd : ∀ u v : ℝ, |K u v| ≤ C * Real.exp (-c * u ^ 2) * (1 + |v|) ^ d)
    (m : ℕ) (σ : Equiv.Perm (Fin m)) :
    Integrable (fun x : Fin m → ℝ ↦ ∏ r : Fin m, K (x r) (x (σ r))) volume := by
  have hprod : Integrable (fun x : Fin m → ℝ ↦
      ∏ r : Fin m, ((1 + |x r|) ^ d * Real.exp (-c * x r ^ 2)))
      (Measure.pi fun _ : Fin m ↦ (volume : Measure ℝ)) :=
    Integrable.fintype_prod (μ := fun _ : Fin m ↦ (volume : Measure ℝ)) fun _ ↦
      integrable_poly_mul_exp hc d
  have hcont : Continuous (fun x : Fin m → ℝ ↦ ∏ r : Fin m, K (x r) (x (σ r))) :=
    continuous_finsetProd _ fun r _ ↦
      hK_cont.comp ((continuous_apply (A := fun _ : Fin m ↦ ℝ) r).prodMk
        (continuous_apply (A := fun _ : Fin m ↦ ℝ) (σ r)))
  have hdom : Integrable (fun x : Fin m → ℝ ↦
      C ^ m * ∏ r : Fin m, ((1 + |x r|) ^ d * Real.exp (-c * x r ^ 2))) volume :=
    hprod.const_mul (C ^ m)
  refine hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, Finset.abs_prod]
  have hle : (∏ r : Fin m, |K (x r) (x (σ r))|) ≤
      ∏ r : Fin m, (C * Real.exp (-c * x r ^ 2) * (1 + |x (σ r)|) ^ d) := by
    gcongr with r _
    exact hbd (x r) (x (σ r))
  refine hle.trans_eq ?_
  have h1 : (∏ r : Fin m, (C * Real.exp (-c * x r ^ 2) * (1 + |x (σ r)|) ^ d)) =
      (∏ _r : Fin m, C) * (∏ r : Fin m, Real.exp (-c * x r ^ 2)) *
        (∏ r : Fin m, (1 + |x (σ r)|) ^ d) := by
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  have h2 : (∏ _r : Fin m, C) = C ^ m := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h3 : (∏ r : Fin m, (1 + |x (σ r)|) ^ d) = ∏ r : Fin m, (1 + |x r|) ^ d :=
    Equiv.prod_comp σ fun r ↦ (1 + |x r|) ^ d
  have h4 : (∏ r : Fin m, Real.exp (-c * x r ^ 2)) * (∏ r : Fin m, (1 + |x r|) ^ d) =
      ∏ r : Fin m, ((1 + |x r|) ^ d * Real.exp (-c * x r ^ 2)) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun r _ ↦ mul_comm _ _
  rw [h1, h2, h3, mul_assoc, h4]

/-- Integrability of each permutation summand in the `m × m` Brézin–Hikami determinant. -/
private lemma integrable_perm_prod_brezinHikamiKernel {N : ℕ} (hN : 0 < N) (a : Fin N → ℝ)
    {t : ℝ} (ht : 0 < t) (m : ℕ) (σ : Equiv.Perm (Fin m)) :
    Integrable (fun x : Fin m → ℝ ↦
      ∏ r : Fin m, brezinHikamiKernel a t (x r) (x (σ r))) volume := by
  obtain ⟨_, _, _, hc, hbd⟩ := exists_bound_brezinHikamiKernel hN a ht
  exact integrable_perm_prod_of_bound (brezinHikamiKernel a t)
    (continuous_brezinHikamiKernel hN a ht) hc N hbd m σ

/-- Lebesgue integrability of the `m × m` Brézin–Hikami determinant on `ℝ^m`. -/
theorem integrable_det_brezinHikamiKernel {N : ℕ} (hN : 0 < N) (a : Fin N → ℝ)
    {t : ℝ} (ht : 0 < t) (m : ℕ) :
    Integrable (fun x : Fin m → ℝ ↦
      (Matrix.of fun r s : Fin m ↦ brezinHikamiKernel a t (x r) (x s)).det) volume := by
  have hexp (x : Fin m → ℝ) :
      (Matrix.of fun r s : Fin m ↦ brezinHikamiKernel a t (x r) (x s)).det =
        ∑ σ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ : ℝ) *
          ∏ r : Fin m, brezinHikamiKernel a t (x (σ r)) (x r) := by
    rw [Matrix.det_apply]
    exact Finset.sum_congr rfl fun σ _ ↦ by simp [Units.smul_def, zsmul_eq_mul]
  simp_rw [hexp]
  refine integrable_finsetSum _ fun σ _ ↦ ?_
  have hsym (x : Fin m → ℝ) : (∏ r : Fin m, brezinHikamiKernel a t (x (σ r)) (x r)) =
      ∏ r : Fin m, brezinHikamiKernel a t (x r) (x (σ⁻¹ r)) :=
    (Finset.prod_congr rfl fun r _ ↦ by simp).trans
      (Equiv.prod_comp σ fun r ↦ brezinHikamiKernel a t (x r) (x (σ⁻¹ r)))
  simp_rw [hsym]
  exact (integrable_perm_prod_brezinHikamiKernel hN a ht m σ⁻¹).const_mul _

/-- One-step Mehta integration lemma for `brezinHikamiKernel`. -/
private lemma mehta_step {N : ℕ} (hN : 0 < N) {a : Fin N → ℝ} (ha : Function.Injective a)
    {t : ℝ} (ht : 0 < t) (m : ℕ) (x : Fin m → ℝ) :
    ∫ y : ℝ, (Matrix.of fun r s : Fin (m + 1) ↦
        brezinHikamiKernel a t (Fin.snoc (α := fun _ ↦ ℝ) x y r)
          (Fin.snoc (α := fun _ ↦ ℝ) x y s)).det =
      ((N : ℝ) - (m : ℝ)) *
        (Matrix.of fun r s : Fin m ↦ brezinHikamiKernel a t (x r) (x s)).det := by
  let K := brezinHikamiKernel a t
  let sn (y : ℝ) : Fin (m + 1) → ℝ := Fin.snoc (α := fun _ ↦ ℝ) x y
  obtain ⟨C, c, hC_nn, hc, hbd⟩ := exists_bound_brezinHikamiKernel hN a ht
  have h1d_K (u v : ℝ) : Integrable (fun y : ℝ ↦ K u y * K y v) volume := by
    refine ((integrable_poly_mul_exp hc N).const_mul
      (C * Real.exp (-c * u ^ 2) * (C * (1 + |v|) ^ N))).mono'
      (((continuous_brezinHikamiKernel hN a ht).comp (continuous_const.prodMk continuous_id)).mul
        ((continuous_brezinHikamiKernel hN a ht).comp
          (continuous_id.prodMk continuous_const))).aestronglyMeasurable
      (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    calc |K u y| * |K y v|
        ≤ (C * Real.exp (-c * u ^ 2) * (1 + |y|) ^ N) *
            (C * Real.exp (-c * y ^ 2) * (1 + |v|) ^ N) :=
          mul_le_mul (hbd u y) (hbd y v) (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have h1d_diag : Integrable (fun y : ℝ ↦ K y y) volume := by
    refine ((integrable_poly_mul_exp hc N).const_mul C).mono'
      ((continuous_brezinHikamiKernel hN a ht).comp
        (continuous_id.prodMk continuous_id)).aestronglyMeasurable
      (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; exact (hbd y y).trans_eq (by ring))
  have hdet_eq (y : ℝ) :
      (Matrix.of fun r s : Fin (m + 1) ↦ K (sn y r) (sn y s)).det =
        ∑ p : Fin (m + 1) × Equiv.Perm (Fin m),
          (Equiv.Perm.sign (permFinSuccEquiv m p) : ℝ) *
            ∏ i : Fin (m + 1), K (sn y i) (sn y (permFinSuccEquiv m p i)) := by
    rw [Matrix.det_apply]
    have hT : (∑ σ : Equiv.Perm (Fin (m + 1)),
        (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin (m + 1), K (sn y (σ i)) (sn y i)) =
        ∑ σ : Equiv.Perm (Fin (m + 1)),
        (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin (m + 1), K (sn y i) (sn y (σ i)) := by
      refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin (m + 1)))) _ _ fun σ ↦ ?_
      simp only [Equiv.inv_apply, Equiv.Perm.sign_inv]
      congr 1
      exact (Finset.prod_congr rfl fun i _ ↦ by simp).trans
        (Equiv.prod_comp σ fun i ↦ K (sn y i) (sn y (σ⁻¹ i)))
    have hrew : (∑ σ : Equiv.Perm (Fin (m + 1)),
        (Equiv.Perm.sign σ : ℤˣ) • ∏ i : Fin (m + 1),
          (Matrix.of fun r s : Fin (m + 1) ↦ K (sn y r) (sn y s)) (σ i) i) =
        ∑ σ : Equiv.Perm (Fin (m + 1)), (Equiv.Perm.sign σ : ℝ) *
          ∏ i : Fin (m + 1), K (sn y (σ i)) (sn y i) :=
      Finset.sum_congr rfl fun σ _ ↦ by simp [Matrix.of_apply, Units.smul_def, zsmul_eq_mul]
    rw [hrew, hT]
    exact (Fintype.sum_equiv (permFinSuccEquiv m) _ _ fun _ ↦ rfl).symm
  have hterm_eq (p : Fin (m + 1) × Equiv.Perm (Fin m)) (y : ℝ) :
      (Equiv.Perm.sign (permFinSuccEquiv m p) : ℝ) *
        ∏ i : Fin (m + 1), K (sn y i) (sn y (permFinSuccEquiv m p i)) =
        Fin.lastCases
          ((Equiv.Perm.sign p.2 : ℝ) * (∏ r : Fin m, K (x r) (x (p.2 r))) * K y y)
          (fun q ↦ -(Equiv.Perm.sign p.2 : ℝ) *
            (∏ r ∈ Finset.univ.erase q, K (x r) (x (p.2 r))) *
              (K (x q) y * K y (x (p.2 q)))) p.1 := by
    rcases p with ⟨i, τ⟩
    refine Fin.lastCases ?_ (fun q ↦ ?_) i
    · have hsw : Equiv.swap (Fin.last m) (Fin.last m) = (1 : Equiv.Perm (Fin (m + 1))) :=
        Equiv.swap_self _
      simp only [sn, Fin.lastCases_last, permFinSuccEquiv, Equiv.coe_fn_mk, hsw, mul_one,
        sign_extendPermLast, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
        extendPermLast_castSucc, extendPermLast_last]
      ring
    · simp only [sn, Fin.lastCases_castSucc, permFinSuccEquiv, Equiv.coe_fn_mk, map_mul,
        sign_extendPermLast, Equiv.Perm.sign_swap (Fin.castSucc_ne_last q), Units.val_mul,
        Units.val_neg, Units.val_one, Int.cast_mul, Int.cast_neg, Int.cast_one,
        Fin.prod_univ_castSucc, Fin.snoc_last, Equiv.Perm.mul_apply, Equiv.swap_apply_right,
        extendPermLast_castSucc, Fin.snoc_castSucc]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ q)]
      simp only [Equiv.swap_apply_left, extendPermLast_last, Fin.snoc_last]
      have hrest : (∏ r ∈ Finset.univ.erase q,
          K (x r) (Fin.snoc (α := fun _ ↦ ℝ) x y
            (extendPermLast τ (Equiv.swap q.castSucc (Fin.last m) r.castSucc)))) =
          ∏ r ∈ Finset.univ.erase q, K (x r) (x (τ r)) :=
        Finset.prod_congr rfl fun r hr ↦ by
          have hne : r.castSucc ≠ q.castSucc := fun h ↦
            Finset.ne_of_mem_erase hr (Fin.castSucc_injective m h)
          rw [Equiv.swap_apply_of_ne_of_ne hne (Fin.castSucc_ne_last r),
            extendPermLast_castSucc, Fin.snoc_castSucc]
      rw [hrest]; ring
  have hint_p (p : Fin (m + 1) × Equiv.Perm (Fin m)) : Integrable (fun y : ℝ ↦
      (Equiv.Perm.sign (permFinSuccEquiv m p) : ℝ) *
        ∏ i : Fin (m + 1), K (sn y i) (sn y (permFinSuccEquiv m p i))) volume := by
    rcases p with ⟨i, τ⟩
    refine Fin.lastCases ?_ (fun q ↦ ?_) i
    · simp_rw [hterm_eq (Fin.last m, τ), Fin.lastCases_last]; exact h1d_diag.const_mul _
    · simp_rw [hterm_eq (q.castSucc, τ), Fin.lastCases_castSucc]
      exact (h1d_K (x q) (x (τ q))).const_mul _
  have hdet_m : (∑ τ : Equiv.Perm (Fin m),
      (Equiv.Perm.sign τ : ℝ) * ∏ r : Fin m, K (x r) (x (τ r))) =
      (Matrix.of fun r s : Fin m ↦ K (x r) (x s)).det := by
    rw [Matrix.det_apply]
    refine (Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin m)))
      (fun τ ↦ (Equiv.Perm.sign τ : ℝ) * ∏ r : Fin m, K (x r) (x (τ r)))
      (fun τ ↦ (Equiv.Perm.sign τ : ℝ) * ∏ r : Fin m, K (x (τ r)) (x r)) fun τ ↦ ?_).trans
      (Finset.sum_congr rfl fun τ _ ↦ by simp [Matrix.of_apply, Units.smul_def, zsmul_eq_mul])
    simp only [Equiv.inv_apply, Equiv.Perm.sign_inv]
    congr 1
    exact (Equiv.prod_comp τ⁻¹ fun r ↦ K (x r) (x (τ r))).symm.trans
      (Finset.prod_congr rfl fun r _ ↦ by simp)
  change ∫ y : ℝ, (Matrix.of fun r s : Fin (m + 1) ↦ K (sn y r) (sn y s)).det = _
  simp_rw [hdet_eq]
  rw [integral_finsetSum _ fun p _ ↦ hint_p p, Fintype.sum_prod_type, Fin.sum_univ_castSucc]
  have hlast_sum : (∑ τ : Equiv.Perm (Fin m), ∫ y : ℝ,
      (Equiv.Perm.sign (permFinSuccEquiv m (Fin.last m, τ)) : ℝ) *
        ∏ i : Fin (m + 1), K (sn y i) (sn y (permFinSuccEquiv m (Fin.last m, τ) i))) =
      (N : ℝ) * (Matrix.of fun r s : Fin m ↦ K (x r) (x s)).det := by
    have hτ (τ : Equiv.Perm (Fin m)) :
        (∫ y : ℝ, (Equiv.Perm.sign (permFinSuccEquiv m (Fin.last m, τ)) : ℝ) *
          ∏ i : Fin (m + 1), K (sn y i) (sn y (permFinSuccEquiv m (Fin.last m, τ) i))) =
          (N : ℝ) * ((Equiv.Perm.sign τ : ℝ) * ∏ r : Fin m, K (x r) (x (τ r))) := by
      simp_rw [hterm_eq (Fin.last m, τ), Fin.lastCases_last]
      rw [integral_const_mul, integral_brezinHikamiKernel_diag hN ha ht]; ring
    simp_rw [hτ, ← Finset.mul_sum, hdet_m]
  have hcast_sum (q : Fin m) : (∑ τ : Equiv.Perm (Fin m), ∫ y : ℝ,
      (Equiv.Perm.sign (permFinSuccEquiv m (q.castSucc, τ)) : ℝ) *
        ∏ i : Fin (m + 1), K (sn y i) (sn y (permFinSuccEquiv m (q.castSucc, τ) i))) =
      -((Matrix.of fun r s : Fin m ↦ K (x r) (x s)).det) := by
    have hτ (τ : Equiv.Perm (Fin m)) :
        (∫ y : ℝ, (Equiv.Perm.sign (permFinSuccEquiv m (q.castSucc, τ)) : ℝ) *
          ∏ i : Fin (m + 1), K (sn y i) (sn y (permFinSuccEquiv m (q.castSucc, τ) i))) =
          -((Equiv.Perm.sign τ : ℝ) * ∏ r : Fin m, K (x r) (x (τ r))) := by
      simp_rw [hterm_eq (q.castSucc, τ), Fin.lastCases_castSucc]
      rw [integral_const_mul, integral_brezinHikamiKernel_mul hN ha ht (x q) (x (τ q)),
        ← Finset.mul_prod_erase Finset.univ (fun r ↦ K (x r) (x (τ r))) (Finset.mem_univ q)]
      ring
    simp_rw [hτ, Finset.sum_neg_distrib, hdet_m]
  simp_rw [hcast_sum, hlast_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- **Mehta's integration lemma** for `brezinHikamiKernel`: for `k ≤ N` and any bounded continuous
function `F : (Fin k → ℝ) → ℝ`, integrating out the remaining `N - k` coordinates of the `N × N`
Brézin–Hikami determinant produces `(N - k)!` times the `k × k` determinant integral. -/
theorem mehta_integral_brezinHikamiKernel {N : ℕ} (hN : 0 < N) {a : Fin N → ℝ}
    (ha : Function.Injective a) {t : ℝ} (ht : 0 < t) {k : ℕ} (hk : k ≤ N)
    {F : (Fin k → ℝ) → ℝ} (hF_cont : Continuous F) {M : ℝ} (hF_bdd : ∀ x, |F x| ≤ M) :
    ∫ x : Fin N → ℝ, F (fun r : Fin k ↦ x (Fin.castLE hk r)) *
        (Matrix.of fun i j : Fin N ↦ brezinHikamiKernel a t (x i) (x j)).det =
      (Nat.factorial (N - k) : ℝ) *
        ∫ u : Fin k → ℝ, F u *
          (Matrix.of fun r s : Fin k ↦ brezinHikamiKernel a t (u r) (u s)).det := by
  have hind : ∀ (d : ℕ) (hd : k + d ≤ N),
      ∫ x : Fin (k + d) → ℝ, F (fun r : Fin k ↦ x (Fin.castLE (Nat.le_add_right k d) r)) *
          (Matrix.of fun i j : Fin (k + d) ↦ brezinHikamiKernel a t (x i) (x j)).det =
        (∏ j ∈ Finset.range d, ((N : ℝ) - ((k + j : ℕ) : ℝ))) *
          ∫ u : Fin k → ℝ, F u *
            (Matrix.of fun r s : Fin k ↦ brezinHikamiKernel a t (u r) (u s)).det := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hd
      let m := k + d
      have hmp := (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ)
        (Fin.last m)).symm
      let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) (Fin.last m)).symm
      have hint_m1 : Integrable (fun x : Fin (m + 1) → ℝ ↦
          F (fun r : Fin k ↦ x (Fin.castLE (Nat.le_add_right k (d + 1)) r)) *
            (Matrix.of fun i j : Fin (m + 1) ↦ brezinHikamiKernel a t (x i) (x j)).det) volume := by
        have hcont : Continuous (fun x : Fin (m + 1) → ℝ ↦
            F (fun r : Fin k ↦ x (Fin.castLE (Nat.le_add_right k (d + 1)) r)) *
              (Matrix.of fun i j : Fin (m + 1) ↦ brezinHikamiKernel a t (x i) (x j)).det) :=
          (hF_cont.comp (continuous_pi fun r ↦ continuous_apply _)).mul
            ((continuous_pi fun i ↦ continuous_pi fun j ↦
              (continuous_brezinHikamiKernel hN a ht).comp
                ((continuous_apply i).prodMk (continuous_apply j))).matrix_det)
        refine ((integrable_det_brezinHikamiKernel hN a ht (m + 1)).norm.const_mul
          (|M|)).mono' hcont.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right ((hF_bdd _).trans (le_abs_self M)) (abs_nonneg _)
      have hint_prod : Integrable (fun p : ℝ × (Fin m → ℝ) ↦
          F (fun r : Fin k ↦ e p (Fin.castLE (Nat.le_add_right k (d + 1)) r)) *
            (Matrix.of fun i j : Fin (m + 1) ↦
              brezinHikamiKernel a t (e p i) (e p j)).det) (volume.prod volume) :=
        (hmp.integrable_comp_emb e.measurableEmbedding).mpr hint_m1
      have he_snoc (p : ℝ × (Fin m → ℝ)) : e p = Fin.snoc (α := fun _ ↦ ℝ) p.2 p.1 := by
        ext i; refine Fin.lastCases ?_ (fun r ↦ ?_) i <;> simp [e]
      change ∫ x : Fin (m + 1) → ℝ,
        F (fun r : Fin k ↦ x (Fin.castLE (Nat.le_add_right k (d + 1)) r)) *
          (Matrix.of fun i j : Fin (m + 1) ↦ brezinHikamiKernel a t (x i) (x j)).det = _
      rw [← hmp.integral_comp' (g := fun x : Fin (m + 1) → ℝ ↦
        F (fun r : Fin k ↦ x (Fin.castLE (Nat.le_add_right k (d + 1)) r)) *
          (Matrix.of fun i j : Fin (m + 1) ↦ brezinHikamiKernel a t (x i) (x j)).det),
        Measure.volume_eq_prod, integral_prod_symm _ hint_prod]
      have hinner (x : Fin m → ℝ) :
          (∫ y : ℝ, F (fun r : Fin k ↦ e (y, x) (Fin.castLE (Nat.le_add_right k (d + 1)) r)) *
              (Matrix.of fun i j : Fin (m + 1) ↦
                brezinHikamiKernel a t (e (y, x) i) (e (y, x) j)).det) =
            ((N : ℝ) - (m : ℝ)) *
              (F (fun r : Fin k ↦ x (Fin.castLE (Nat.le_add_right k d) r)) *
                (Matrix.of fun i j : Fin m ↦ brezinHikamiKernel a t (x i) (x j)).det) := by
        have hF_eq (y : ℝ) :
            (fun r : Fin k ↦ e (y, x) (Fin.castLE (Nat.le_add_right k (d + 1)) r)) =
              fun r : Fin k ↦ x (Fin.castLE (Nat.le_add_right k d) r) := by
          ext r; rw [he_snoc]
          have hcs : Fin.castLE (Nat.le_add_right k (d + 1)) r =
              (Fin.castLE (Nat.le_add_right k d) r).castSucc := Fin.ext rfl
          rw [hcs, Fin.snoc_castSucc]
        simp_rw [hF_eq, he_snoc, integral_const_mul, mehta_step hN ha ht m x]; ring
      simp_rw [hinner]
      rw [integral_const_mul, ih (Nat.le_of_succ_le hd), Finset.prod_range_succ]; ring
  have hspec := hind (N - k) (by omega)
  have hfact : (∏ j ∈ Finset.range (N - k), ((N : ℝ) - ((k + j : ℕ) : ℝ))) =
      (Nat.factorial (N - k) : ℝ) := by
    have hnat : ∀ d : ℕ, (∏ j ∈ Finset.range d, (((k : ℝ) + (d : ℝ)) - ((k + j : ℕ) : ℝ))) =
        (Nat.factorial d : ℝ) := fun d ↦ by
      induction d with
      | zero => simp
      | succ d ihd =>
        rw [Finset.prod_range_succ', Nat.factorial_succ, Nat.cast_mul]
        have hhead : ((k : ℝ) + ((d + 1 : ℕ) : ℝ)) - ((k + 0 : ℕ) : ℝ) = ((d + 1 : ℕ) : ℝ) := by
          push_cast; ring
        have htail : (∏ j ∈ Finset.range d,
            (((k : ℝ) + ((d + 1 : ℕ) : ℝ)) - ((k + (j + 1) : ℕ) : ℝ))) =
            ∏ j ∈ Finset.range d, (((k : ℝ) + (d : ℝ)) - ((k + j : ℕ) : ℝ)) :=
          Finset.prod_congr rfl fun j _ ↦ by push_cast; ring
        rw [hhead, htail, ihd]; ring
    have hN_eq : (N : ℝ) = (k : ℝ) + ((N - k : ℕ) : ℝ) := by
      exact_mod_cast (Nat.add_sub_cancel' hk).symm
    rw [hN_eq]; exact hnat (N - k)
  rw [hfact] at hspec
  let castE : Fin (k + (N - k)) ≃ Fin N := finCongr (Nat.add_sub_cancel' hk)
  let pe : (Fin (k + (N - k)) → ℝ) ≃ᵐ (Fin N → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) castE
  have hmp_pe : MeasurePreserving pe volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ ↦ ℝ) castE
  rw [← hmp_pe.integral_comp' (g := fun x : Fin N → ℝ ↦
      F (fun r : Fin k ↦ x (Fin.castLE hk r)) *
        (Matrix.of fun i j : Fin N ↦ brezinHikamiKernel a t (x i) (x j)).det), ← hspec]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  have hpe (i : Fin N) : pe x i = x (castE.symm i) := by
    simp [pe, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft]
  have harg : (fun r : Fin k ↦ pe x (Fin.castLE hk r)) =
      fun r : Fin k ↦ x (Fin.castLE (Nat.le_add_right k (N - k)) r) := by
    ext r; rw [hpe]; congr 1
  have hmat : (Matrix.of fun i j : Fin N ↦ brezinHikamiKernel a t (pe x i) (pe x j)) =
      (Matrix.of fun i j : Fin (k + (N - k)) ↦ brezinHikamiKernel a t (x i) (x j)).submatrix
        castE.symm castE.symm := by
    ext i j; simp [hpe]
  rw [harg, hmat, Matrix.det_submatrix_equiv_self]

end MehtaIntegration

/-! ### Exact determinantal `k`-point correlation for `A + √t GUE(N)` -/

section DeterminantalCorrelation

/-- Rewriting `GueJointDensity` directly as `(N!)⁻¹` times the integral against the `N × N`
Brézin–Hikami correlation determinant. -/
theorem integral_symmetric_eigenvalues_add_gue_eq_det_kernel
    {N : ℕ} (hN : 0 < N) {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    (hinj : Function.Injective fun j : Fin N ↦
      hA.eigenvalues₀ (j.cast (Fintype.card_fin N).symm))
    {t : ℝ} (ht : 0 < t) {φ : (Fin N → ℝ) → ℝ} (hφ_cont : Continuous φ)
    (hφ_symm : ∀ (σ : Equiv.Perm (Fin N)) (x : Fin N → ℝ), φ (x ∘ σ) = φ x)
    {M : ℝ} (hφ_bdd : ∀ x : Fin N → ℝ, |φ x| ≤ M) :
    ∫ g, φ (fun j : Fin N ↦
        (hA.add ((isHermitian_gaussianEnsemble 2 N g).smul
          (Complex.conj_ofReal (Real.sqrt t)))).eigenvalues₀ (j.cast (Fintype.card_fin N).symm))
      ∂gaussianMatrixMeasure N =
      (Nat.factorial N : ℝ)⁻¹ *
        ∫ x : Fin N → ℝ, φ x *
          (Matrix.of fun i j : Fin N ↦
            brezinHikamiKernel
              (fun r : Fin N ↦ hA.eigenvalues₀ (r.cast (Fintype.card_fin N).symm))
              t (x i) (x j)).det := by
  let a : Fin N → ℝ := fun r ↦ hA.eigenvalues₀ (r.cast (Fintype.card_fin N).symm)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [integral_symmetric_eigenvalues_add_gue_of_injective hN hA hinj ht hφ_cont hφ_symm hφ_bdd]
  change ((Nat.factorial N : ℝ) * vandermondeProd a)⁻¹ *
      ((N : ℝ) / (2 * Real.pi * t)) ^ ((N : ℝ) / 2) *
      (∫ x : Fin N → ℝ, vandermondeProd x *
        (Matrix.of fun i j : Fin N ↦
          Real.exp (-(N : ℝ) / (2 * t) * (x i - a j) ^ 2)).det * φ x) = _
  rw [mul_inv, mul_assoc (Nat.factorial N : ℝ)⁻¹, mul_assoc (Nat.factorial N : ℝ)⁻¹,
    mul_assoc (vandermondeProd a)⁻¹,
    ← integral_const_mul (((N : ℝ) / (2 * Real.pi * t)) ^ ((N : ℝ) / 2)),
    ← integral_const_mul (vandermondeProd a)⁻¹]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  have hpow : ((N : ℝ) / (2 * Real.pi * t)) ^ ((N : ℝ) / 2) =
      ((Real.sqrt (2 * Real.pi * (t / (N : ℝ))))⁻¹) ^ N := by
    have hpos : 0 < (N : ℝ) / (2 * Real.pi * t) := by positivity
    rw [show 2 * Real.pi * (t / (N : ℝ)) = ((N : ℝ) / (2 * Real.pi * t))⁻¹ by
        field_simp [hNpos.ne', ht.ne', Real.pi_ne_zero],
      Real.sqrt_inv, inv_inv, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
      ← Real.rpow_mul hpos.le, one_div_mul_eq_div]
  have hdet_phi : ((Real.sqrt (2 * Real.pi * (t / (N : ℝ))))⁻¹) ^ N *
      (Matrix.of fun i j : Fin N ↦
        Real.exp (-(N : ℝ) / (2 * t) * (x i - a j) ^ 2)).det =
      (Matrix.of fun i j : Fin N ↦ bhPhi a t j (x i)).det := by
    have hsm : (Matrix.of fun i j : Fin N ↦ bhPhi a t j (x i)) =
        (Real.sqrt (2 * Real.pi * (t / (N : ℝ))))⁻¹ •
          (Matrix.of fun i j : Fin N ↦ Real.exp (-(N : ℝ) / (2 * t) * (x i - a j) ^ 2)) := by
      ext i j; simp [bhPhi_def]
    rw [hsm, Matrix.det_smul, Fintype.card_fin]
  have hdet_prod : (Matrix.of fun i j : Fin N ↦ bhPhi a t j (x i)).det *
      (Matrix.of fun i j : Fin N ↦ bhPsi a t j (x i)).det =
      (Matrix.of fun i j : Fin N ↦ brezinHikamiKernel a t (x i) (x j)).det := by
    rw [← Matrix.det_transpose (Matrix.of fun i j : Fin N ↦ bhPsi a t j (x i)), ← Matrix.det_mul]
    congr 1
  have hdet_psi := det_bhPsi_eq_vandermonde_div hN hinj ht x
  calc (vandermondeProd a)⁻¹ * (((N : ℝ) / (2 * Real.pi * t)) ^ ((N : ℝ) / 2) *
          (vandermondeProd x *
            (Matrix.of fun i j : Fin N ↦
              Real.exp (-(N : ℝ) / (2 * t) * (x i - a j) ^ 2)).det * φ x))
      = φ x * (((Real.sqrt (2 * Real.pi * (t / (N : ℝ))))⁻¹) ^ N *
            (Matrix.of fun i j : Fin N ↦
              Real.exp (-(N : ℝ) / (2 * t) * (x i - a j) ^ 2)).det) *
          (vandermondeProd x / vandermondeProd a) := by rw [hpow, div_eq_mul_inv]; ring
    _ = φ x * ((Matrix.of fun i j : Fin N ↦ bhPhi a t j (x i)).det *
          (Matrix.of fun i j : Fin N ↦ bhPsi a t j (x i)).det) := by
        rw [hdet_phi, ← hdet_psi]; ring
    _ = _ := by rw [hdet_prod]

private lemma exists_perm_extending_embedding {k N : ℕ} (hk : k ≤ N) (f : Fin k ↪ Fin N) :
    ∃ σ : Equiv.Perm (Fin N), ∀ r : Fin k, σ (Fin.castLE hk r) = f r := by
  let S : Finset (Fin N) := Finset.univ.image (Fin.castLE hk)
  let T : Finset (Fin N) := Finset.univ.image f
  have hcardS : S.card = k := by
    rw [Finset.card_image_of_injective _ (Fin.castLE_injective hk), Finset.card_univ,
      Fintype.card_fin]
  have hcardT : T.card = k := by
    rw [Finset.card_image_of_injective _ f.injective, Finset.card_univ, Fintype.card_fin]
  have hcard_compl : Fintype.card {x : Fin N // x ∉ S} = Fintype.card {y : Fin N // y ∉ T} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_coe,
      hcardS, hcardT]
  let eCompl : {x : Fin N // x ∉ S} ≃ {y : Fin N // y ∉ T} := Fintype.equivOfCardEq hcard_compl
  let eS : Fin k ≃ {x : Fin N // x ∈ S} :=
    Equiv.ofBijective (fun r ↦ ⟨Fin.castLE hk r, Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩⟩)
      ⟨fun r₁ r₂ h ↦ Fin.castLE_injective hk (congrArg Subtype.val h),
        fun ⟨x, hx⟩ ↦ by obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hx; exact ⟨r, rfl⟩⟩
  let eT : Fin k ≃ {y : Fin N // y ∈ T} :=
    Equiv.ofBijective (fun r ↦ ⟨f r, Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩⟩)
      ⟨fun r₁ r₂ h ↦ f.injective (congrArg Subtype.val h),
        fun ⟨y, hy⟩ ↦ by obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hy; exact ⟨r, rfl⟩⟩
  let eST : {x : Fin N // x ∈ S} ≃ {y : Fin N // y ∈ T} := eS.symm.trans eT
  let σ : Equiv.Perm (Fin N) :=
    (Equiv.sumCompl (· ∈ S)).symm.trans ((Equiv.sumCongr eST eCompl).trans
      (Equiv.sumCompl (· ∈ T)))
  refine ⟨σ, fun r ↦ ?_⟩
  have hrS : Fin.castLE hk r ∈ S := Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩
  have heS : eS.symm ⟨Fin.castLE hk r, hrS⟩ = r := eS.symm_apply_apply r
  have heT : (eT r).val = f r := rfl
  simp only [σ, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos hrS, Equiv.sumCongr_apply,
    Sum.map_inl, Equiv.sumCompl_apply_inl, eST, heS, heT]

private lemma integral_det_kernel_affine_rescale (K : ℝ → ℝ → ℝ) (k : ℕ) (E : ℝ)
    {s : ℝ} (hs : 0 < s) (O : (Fin k → ℝ) → ℝ) :
    ∫ u : Fin k → ℝ, O (fun r ↦ s * (u r - E)) *
        (Matrix.of fun r q : Fin k ↦ K (u r) (u q)).det =
      ∫ x : Fin k → ℝ, O x *
        (Matrix.of fun r q : Fin k ↦ s⁻¹ * K (E + x r / s) (E + x q / s)).det := by
  let c : ℝ := s⁻¹
  have hc_pos : 0 < c := inv_pos.mpr hs
  have htrans := integral_add_left_eq_self (μ := (volume : Measure (Fin k → ℝ)))
    (fun y : Fin k → ℝ ↦ O (fun r ↦ s * (y r - E)) *
      (Matrix.of fun r q : Fin k ↦ K (y r) (y q)).det)
    (fun _ : Fin k ↦ E)
  rw [← htrans]
  have hscale := Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure (Fin k → ℝ)))
    (fun y : Fin k → ℝ ↦ O (fun r ↦ s * (E + y r - E)) *
      (Matrix.of fun r q : Fin k ↦ K (E + y r) (E + y q)).det) c (hR := hc_pos.le)
  simp only [Module.finrank_pi, Fintype.card_fin, smul_eq_mul, Pi.smul_apply] at hscale
  have hcov : (∫ y : Fin k → ℝ, O (fun r ↦ s * (E + y r - E)) *
      (Matrix.of fun r q : Fin k ↦ K (E + y r) (E + y q)).det) =
      c ^ k * ∫ x : Fin k → ℝ, O (fun r ↦ s * (E + c * x r - E)) *
        (Matrix.of fun r q : Fin k ↦ K (E + c * x r) (E + c * x q)).det := by
    have h1 := congrArg (c ^ k * ·) hscale
    rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero k hc_pos.ne'), one_mul] at h1
    exact h1.symm
  simp only [Pi.add_apply]
  rw [hcov, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  have hO_arg : (fun r ↦ s * (E + c * x r - E)) = x := by
    ext r; simp only [c]; field_simp [hs.ne']; ring
  have hdet_c : (Matrix.of fun r q : Fin k ↦ c * K (E + c * x r) (E + c * x q)).det =
      c ^ k * (Matrix.of fun r q : Fin k ↦ K (E + c * x r) (E + c * x q)).det := by
    have hsm : (Matrix.of fun r q : Fin k ↦ c * K (E + c * x r) (E + c * x q)) =
        c • (Matrix.of fun r q : Fin k ↦ K (E + c * x r) (E + c * x q)) := by ext r q; rfl
    rw [hsm, Matrix.det_smul, Fintype.card_fin]
  have harg (r : Fin k) : E + c * x r = E + x r / s := by simp only [c]; ring
  dsimp only; rw [hO_arg]
  calc c ^ k * (O x * (Matrix.of fun r q : Fin k ↦ K (E + c * x r) (E + c * x q)).det)
      = O x * (c ^ k * (Matrix.of fun r q : Fin k ↦ K (E + c * x r) (E + c * x q)).det) := by ring
    _ = O x * (Matrix.of fun r q : Fin k ↦ c * K (E + c * x r) (E + c * x q)).det := by
        rw [← hdet_c]
    _ = _ := by simp_rw [harg]; rfl

/-- **Main Determinantal Correlation Theorem** for `A + √t GUE(N)`:
for any `0 < N`, `k ≤ N`, Hermitian matrix `A` with distinct eigenvalues, `0 < t`, `E : ℝ`,
`0 < ρ`, and any bounded continuous test function `O : (Fin k → ℝ) → ℝ`, the expected empirical
`k`-point correlation equals the `k`-point Brézin–Hikami determinantal integral. -/
theorem integral_empiricalCorrelationSum_add_gue_of_injective
    {N : ℕ} (hN : 0 < N) {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    (hinj : Function.Injective fun j : Fin N ↦
      hA.eigenvalues₀ (j.cast (Fintype.card_fin N).symm))
    {k : ℕ} (hk : k ≤ N) {t : ℝ} (ht : 0 < t) (E : ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    {O : (Fin k → ℝ) → ℝ} (hO_cont : Continuous O) {M : ℝ} (hO_bdd : ∀ x, |O x| ≤ M) :
    ∫ g, empiricalCorrelationSum
        (A + (Real.sqrt t : ℂ) • gaussianEnsemble 2 N g)
        (hA.add ((isHermitian_gaussianEnsemble 2 N g).smul (Complex.conj_ofReal (Real.sqrt t))))
        k E ρ O ∂gaussianMatrixMeasure N =
      ∫ x : Fin k → ℝ, O x *
        (Matrix.of fun r s : Fin k ↦
          ((N : ℝ) * ρ)⁻¹ *
            brezinHikamiKernel
              (fun j : Fin N ↦ hA.eigenvalues₀ (j.cast (Fintype.card_fin N).symm))
              t (E + x r / ((N : ℝ) * ρ)) (E + x s / ((N : ℝ) * ρ))).det := by
  let a : Fin N → ℝ := fun j ↦ hA.eigenvalues₀ (j.cast (Fintype.card_fin N).symm)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hNρ : 0 < (N : ℝ) * ρ := mul_pos hNpos hρ
  let F : (Fin k → ℝ) → ℝ := fun u ↦ O fun r ↦ (N : ℝ) * ρ * (u r - E)
  have hF_cont : Continuous F := hO_cont.comp (continuous_pi fun r ↦
    continuous_const.mul ((continuous_apply r).sub continuous_const))
  have hF_bdd : ∀ u, |F u| ≤ M := fun _ ↦ hO_bdd _
  let φ : (Fin N → ℝ) → ℝ := fun x ↦ ∑ f : Fin k ↪ Fin N, F (x ∘ f)
  have hφ_cont : Continuous φ := continuous_finsetSum _ fun f _ ↦
    hF_cont.comp (continuous_pi fun r ↦ continuous_apply (f r))
  have hφ_symm (σ : Equiv.Perm (Fin N)) (x : Fin N → ℝ) : φ (x ∘ σ) = φ x := by
    simp only [φ]
    let eEmb : (Fin k ↪ Fin N) ≃ (Fin k ↪ Fin N) :=
      ⟨fun f ↦ f.trans σ.toEmbedding, fun f ↦ f.trans σ.symm.toEmbedding,
        fun f ↦ by ext r; simp, fun f ↦ by ext r; simp⟩
    exact Fintype.sum_equiv eEmb _ _ fun f ↦ by rfl
  have hφ_bdd : ∀ x, |φ x| ≤ (Fintype.card (Fin k ↪ Fin N) : ℝ) * |M| := fun x ↦
    (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum fun f _ ↦
      (hF_bdd _).trans (le_abs_self M)).trans_eq (by simp)
  have hcor_eq : (∫ g, empiricalCorrelationSum
      (A + (Real.sqrt t : ℂ) • gaussianEnsemble 2 N g)
      (hA.add ((isHermitian_gaussianEnsemble 2 N g).smul (Complex.conj_ofReal (Real.sqrt t))))
      k E ρ O ∂gaussianMatrixMeasure N) =
      ∫ g, φ (fun j : Fin N ↦
        (hA.add ((isHermitian_gaussianEnsemble 2 N g).smul
          (Complex.conj_ofReal (Real.sqrt t)))).eigenvalues₀
            (j.cast (Fintype.card_fin N).symm)) ∂gaussianMatrixMeasure N := by
    refine integral_congr_ae (ae_of_all _ fun g ↦ ?_)
    dsimp only; rw [empiricalCorrelationSum_def]; rfl
  rw [hcor_eq, integral_symmetric_eigenvalues_add_gue_eq_det_kernel hN hA hinj ht hφ_cont
    hφ_symm hφ_bdd]
  have hint_f (f : Fin k ↪ Fin N) : Integrable (fun x : Fin N → ℝ ↦
      F (x ∘ f) * (Matrix.of fun i j : Fin N ↦ brezinHikamiKernel a t (x i) (x j)).det) volume := by
    have hcont : Continuous (fun x : Fin N → ℝ ↦
        F (x ∘ f) * (Matrix.of fun i j : Fin N ↦ brezinHikamiKernel a t (x i) (x j)).det) :=
      (hF_cont.comp (continuous_pi fun r ↦ continuous_apply (f r))).mul
        ((continuous_pi fun i ↦ continuous_pi fun j ↦
          (continuous_brezinHikamiKernel hN a ht).comp
            ((continuous_apply i).prodMk (continuous_apply j))).matrix_det)
    refine ((integrable_det_brezinHikamiKernel hN a ht N).norm.const_mul |M|).mono'
      hcont.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right ((hF_bdd _).trans (le_abs_self M)) (abs_nonneg _)
  simp_rw [φ, Finset.sum_mul]
  rw [integral_finsetSum _ fun f _ ↦ hint_f f]
  have hterm_eq (f : Fin k ↪ Fin N) :
      (∫ x : Fin N → ℝ, F (x ∘ f) *
          (Matrix.of fun i j : Fin N ↦ brezinHikamiKernel a t (x i) (x j)).det) =
        ∫ x : Fin N → ℝ, F (fun r : Fin k ↦ x (Fin.castLE hk r)) *
          (Matrix.of fun i j : Fin N ↦ brezinHikamiKernel a t (x i) (x j)).det := by
    obtain ⟨σ, hσ⟩ := exists_perm_extending_embedding hk f
    let pe := MeasurableEquiv.piCongrLeft (fun _ : Fin N ↦ ℝ) σ
    have hmp := volume_measurePreserving_piCongrLeft (fun _ : Fin N ↦ ℝ) σ
    rw [← hmp.integral_comp' (g := fun x : Fin N → ℝ ↦ F (x ∘ f) *
      (Matrix.of fun i j : Fin N ↦ brezinHikamiKernel a t (x i) (x j)).det)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    have hpe (i : Fin N) : pe x i = x (σ.symm i) := by
      simp [pe, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft]
    have harg : (pe x ∘ f) = fun r : Fin k ↦ x (Fin.castLE hk r) := by
      ext r; simp only [Function.comp_apply, hpe, ← hσ r, Equiv.symm_apply_apply]
    have hmat : (Matrix.of fun i j : Fin N ↦ brezinHikamiKernel a t (pe x i) (pe x j)) =
        (Matrix.of fun i j : Fin N ↦ brezinHikamiKernel a t (x i) (x j)).submatrix
          σ.symm σ.symm := by
      ext i j; simp [hpe]
    change F (pe x ∘ f) *
      (Matrix.of fun i j : Fin N ↦ brezinHikamiKernel a t (pe x i) (pe x j)).det = _
    rw [harg, hmat, Matrix.det_submatrix_equiv_self]
  have hsum_eq : (∑ f : Fin k ↪ Fin N, ∫ x : Fin N → ℝ,
      F (x ∘ f) * (Matrix.of fun i j : Fin N ↦ brezinHikamiKernel a t (x i) (x j)).det) =
      (Fintype.card (Fin k ↪ Fin N) : ℝ) * ((Nat.factorial (N - k) : ℝ) *
        ∫ u : Fin k → ℝ, F u *
          (Matrix.of fun r s : Fin k ↦ brezinHikamiKernel a t (u r) (u s)).det) := by
    simp_rw [hterm_eq]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mehta_integral_brezinHikamiKernel hN hinj ht hk hF_cont hF_bdd]
  rw [hsum_eq]
  have hcard : (Fintype.card (Fin k ↪ Fin N) : ℝ) * (Nat.factorial (N - k) : ℝ) =
      (Nat.factorial N : ℝ) := by
    rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin, mul_comm]
    exact_mod_cast Nat.factorial_mul_descFactorial hk
  have hfac_ne : (Nat.factorial N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  rw [show (Nat.factorial N : ℝ)⁻¹ * ((Fintype.card (Fin k ↪ Fin N) : ℝ) *
      ((Nat.factorial (N - k) : ℝ) * ∫ u : Fin k → ℝ, F u *
        (Matrix.of fun r s : Fin k ↦ brezinHikamiKernel a t (u r) (u s)).det)) =
      ((Nat.factorial N : ℝ)⁻¹ * ((Fintype.card (Fin k ↪ Fin N) : ℝ) *
        (Nat.factorial (N - k) : ℝ))) * ∫ u : Fin k → ℝ, F u *
          (Matrix.of fun r s : Fin k ↦ brezinHikamiKernel a t (u r) (u s)).det by ring,
    hcard, inv_mul_cancel₀ hfac_ne, one_mul]
  exact integral_det_kernel_affine_rescale (brezinHikamiKernel a t) k E hNρ O

/-- Compactly supported special case of `integral_empiricalCorrelationSum_add_gue_of_injective`. -/
theorem integral_empiricalCorrelationSum_add_gue_of_hasCompactSupport
    {N : ℕ} (hN : 0 < N) {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    (hinj : Function.Injective fun j : Fin N ↦
      hA.eigenvalues₀ (j.cast (Fintype.card_fin N).symm))
    {k : ℕ} (hk : k ≤ N) {t : ℝ} (ht : 0 < t) (E : ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    {O : (Fin k → ℝ) → ℝ} (hO_cont : Continuous O) (hO_supp : HasCompactSupport O) :
    ∫ g, empiricalCorrelationSum
        (A + (Real.sqrt t : ℂ) • gaussianEnsemble 2 N g)
        (hA.add ((isHermitian_gaussianEnsemble 2 N g).smul (Complex.conj_ofReal (Real.sqrt t))))
        k E ρ O ∂gaussianMatrixMeasure N =
      ∫ x : Fin k → ℝ, O x *
        (Matrix.of fun r s : Fin k ↦
          ((N : ℝ) * ρ)⁻¹ *
            brezinHikamiKernel
              (fun j : Fin N ↦ hA.eigenvalues₀ (j.cast (Fintype.card_fin N).symm))
              t (E + x r / ((N : ℝ) * ρ)) (E + x s / ((N : ℝ) * ρ))).det := by
  obtain ⟨M, hM⟩ := hO_cont.bounded_above_of_compact_support hO_supp
  exact integral_empiricalCorrelationSum_add_gue_of_injective hN hA hinj hk ht E hρ hO_cont
    (M := M) fun x ↦ by simpa [Real.norm_eq_abs] using hM x

/-- Unscaled `1`-point eigenvalue expectation `E[∑ j, f(λ_j(A + √t G))] = ∫ f(u) K_N(u, u) du`
for any bounded continuous `f : ℝ → ℝ`. -/
theorem integral_sum_eigenvalues_add_gue_of_injective
    {N : ℕ} (hN : 0 < N) {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    (hinj : Function.Injective fun j : Fin N ↦
      hA.eigenvalues₀ (j.cast (Fintype.card_fin N).symm))
    {t : ℝ} (ht : 0 < t) {f : ℝ → ℝ} (hf_cont : Continuous f) {M : ℝ} (hf_bdd : ∀ u, |f u| ≤ M) :
    ∫ g, ∑ j : Fin N, f ((hA.add ((isHermitian_gaussianEnsemble 2 N g).smul
        (Complex.conj_ofReal (Real.sqrt t)))).eigenvalues₀ (j.cast (Fintype.card_fin N).symm))
      ∂gaussianMatrixMeasure N =
      ∫ u : ℝ, f u *
        brezinHikamiKernel
          (fun j : Fin N ↦ hA.eigenvalues₀ (j.cast (Fintype.card_fin N).symm)) t u u := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have h := integral_empiricalCorrelationSum_add_gue_of_injective hN hA hinj hN ht 0
    (inv_pos.mpr hNpos) (O := fun x : Fin 1 → ℝ ↦ f (x 0))
    (hf_cont.comp (continuous_apply 0)) (fun x ↦ hf_bdd (x 0))
  have hN1 : (N : ℝ) * (N : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hNpos.ne'
  simp_rw [empiricalCorrelationSum_one, hN1, one_mul, sub_zero] at h
  rw [h]
  let e1 : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
  have hmp1 : MeasurePreserving e1 volume volume := volume_preserving_funUnique (Fin 1) ℝ
  rw [← hmp1.integral_comp' (g := fun u : ℝ ↦ f u *
    brezinHikamiKernel (fun j : Fin N ↦ hA.eigenvalues₀ (j.cast (Fintype.card_fin N).symm)) t u u)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp [e1]

end DeterminantalCorrelation

end ProbabilityTheory
