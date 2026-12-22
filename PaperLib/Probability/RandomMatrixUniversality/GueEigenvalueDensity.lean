module

public import PaperLib.Probability.RandomMatrixUniversality.DeterminantalCorrelation
public import PaperLib.Probability.RandomMatrixUniversality.GueTridiagonalLaw
public import PaperLib.Probability.RandomMatrixUniversality.SpectralMomentMap
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Basic

import all PaperLib.Probability.RandomMatrixUniversality.DeterminantalCorrelation
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.RingTheory.Polynomial.Hermite.Basic

/-!
# Exact Joint Eigenvalue Density of the Complex GUE

Pure-proof under standard Lean axioms of the exact joint eigenvalue density of the `N × N`
Gaussian Unitary Ensemble
(`ProbabilityTheory.unscaledGueMatrix N` and `TauCeti.Probability.gaussianEnsemble 2 N` under
`ProbabilityTheory.gaussianMatrixMeasure N`), obtained via the Dumitriu--Edelman tridiagonal
reduction (`GueTridiagonalLaw`) and the moment-map Jacobian change of variables
(`TridiagonalMomentMap` and `SpectralMomentMap`), and identified with the Hermite determinantal
probability density `ProbabilityTheory.detDensity (fun j : Fin N ↦ TauCeti.hermiteFunction j.val)`.

## Main declarations

* `ProbabilityTheory.gueUnscaledNormConst`, `ProbabilityTheory.gueUnscaledNormConst_def`,
  `ProbabilityTheory.gueUnscaledOrderedDensity`, `ProbabilityTheory.gueUnscaledOrderedDensity_def`,
  `ProbabilityTheory.gueUnscaledOrderedDensity_eq_prod_lt`: exact ordered joint eigenvalue density
  on the Weyl chamber `{λ : Fin N → ℝ | StrictAnti λ}` for the unscaled GUE `√N · GUE_N`.
* `ProbabilityTheory.detDensity_hermiteFunction_eq`: exact algebraic identity between
  `detDensity (fun j : Fin N ↦ TauCeti.hermiteFunction j.val) x` and
  `(N!)⁻¹ · (√2)^N · gueUnscaledOrderedDensity N (√2 • x)`.
* `ProbabilityTheory.map_eigenvalues₀_unscaledGueMatrix_eq_withDensity`: exact ordered joint
  eigenvalue distribution of `unscaledGueMatrix N`.
* `ProbabilityTheory.map_rescaled_eigenvalues₀_unscaledGueMatrix_eq_withDensity` and
  `ProbabilityTheory.map_rescaled_eigenvalues₀_gaussianEnsemble_two_eq_withDensity`: exact ordered
  joint distribution of the Hermite-rescaled GUE eigenvalues `x_i = λ_i / √2 = √(N / 2) μ_i`.
* `ProbabilityTheory.lintegral_gue_rescaled_eigenvalues_eq_detDensity`,
  `ProbabilityTheory.measure_gue_rescaled_eigenvalues_eq_detDensity`, and
  `ProbabilityTheory.measureReal_gue_rescaled_eigenvalues_eq_integral_detDensity`: symmetrization
  from the Weyl chamber to `ℝ^N`, identifying every permutation-invariant GUE eigenvalue observable
  with its expectation under the Hermite determinantal density `detDensity`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Matrix ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal NNReal Polynomial Topology

namespace ProbabilityTheory

/-! ### Exact GUE joint eigenvalue density definitions -/

/-- Exact normalization constant `((√(2π))^N · ∏_{j < N} j!)⁻¹` for the ordered eigenvalue density
of the unscaled `N × N` complex GUE. -/
def gueUnscaledNormConst (N : ℕ) : ℝ :=
  ((Real.sqrt (2 * Real.pi)) ^ N * ∏ j : Fin N, (j.val.factorial : ℝ))⁻¹

/-- Definitional expansion of `gueUnscaledNormConst`. -/
theorem gueUnscaledNormConst_def (N : ℕ) :
    gueUnscaledNormConst N =
      ((Real.sqrt (2 * Real.pi)) ^ N * ∏ j : Fin N, (j.val.factorial : ℝ))⁻¹ := by
  rfl

/-- Exact ordered joint eigenvalue density of `unscaledGueMatrix N` on `{λ | StrictAnti λ}`:
`gueUnscaledNormConst N * exp(- (∑ λ_i²) / 2) * (tmVdmProd λ)²`. -/
def gueUnscaledOrderedDensity (N : ℕ) (lam : Fin N → ℝ) : ℝ :=
  gueUnscaledNormConst N * Real.exp (-(∑ i : Fin N, lam i ^ 2) / 2) *
    (tmVdmProd lam) ^ 2

/-- Definitional expansion of `gueUnscaledOrderedDensity`. -/
theorem gueUnscaledOrderedDensity_def (N : ℕ) (lam : Fin N → ℝ) :
    gueUnscaledOrderedDensity N lam =
      gueUnscaledNormConst N * Real.exp (-(∑ i : Fin N, lam i ^ 2) / 2) *
        (tmVdmProd lam) ^ 2 := by
  rfl

/-- Explicit product-over-pairs formula for `gueUnscaledOrderedDensity`. -/
theorem gueUnscaledOrderedDensity_eq_prod_lt (N : ℕ) (lam : Fin N → ℝ) :
    gueUnscaledOrderedDensity N lam =
      ((Real.sqrt (2 * Real.pi)) ^ N * ∏ j : Fin N, (j.val.factorial : ℝ))⁻¹ *
        Real.exp (-(∑ i : Fin N, lam i ^ 2) / 2) *
        ∏ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2), (lam p.1 - lam p.2) ^ 2 := by
  rw [gueUnscaledOrderedDensity_def, gueUnscaledNormConst_def]
  congr 1
  rw [vandermondeProd_eq_prod_Ioi, ← Finset.prod_pow]
  simp_rw [← Finset.prod_pow]
  rw [← Finset.prod_sigma Finset.univ (fun i : Fin N ↦ Finset.Ioi i)
    fun p ↦ (lam p.1 - lam p.2) ^ 2]
  exact Finset.prod_bij (fun (p : Σ _ : Fin N, Fin N) _ ↦ (p.1, p.2))
    (fun _ hp ↦ by simpa using hp)
    (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ by simp only [Prod.mk.injEq] at h; rw [h.1, h.2])
    (fun q hq ↦ ⟨⟨q.1, q.2⟩, by simpa using hq, rfl⟩)
    (fun _ _ ↦ rfl)

theorem gueUnscaledNormConst_pos (N : ℕ) : 0 < gueUnscaledNormConst N := by
  unfold gueUnscaledNormConst
  have hpi : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hfac : 0 < ∏ j : Fin N, (j.val.factorial : ℝ) :=
    Finset.prod_pos fun j _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos j.val)
  exact inv_pos.mpr (mul_pos (pow_pos hpi N) hfac)

theorem gueUnscaledOrderedDensity_nonneg (N : ℕ) (lam : Fin N → ℝ) :
    0 ≤ gueUnscaledOrderedDensity N lam := by
  unfold gueUnscaledOrderedDensity
  exact mul_nonneg (mul_nonneg (gueUnscaledNormConst_pos N).le (Real.exp_nonneg _)) (sq_nonneg _)

@[fun_prop]
theorem measurable_gueUnscaledOrderedDensity (N : ℕ) :
    Measurable (gueUnscaledOrderedDensity N) := by
  unfold gueUnscaledOrderedDensity
  refine (measurable_const.mul (Real.continuous_exp.measurable.comp
    (((Finset.measurable_sum Finset.univ fun i _ ↦
      (measurable_pi_apply i).pow_const 2).neg).div_const 2))).mul
    ((continuous_tm_vdmProd N).measurable.pow_const 2)

/-! ### Lebesgue density of the packed Dumitriu--Edelman tridiagonal law -/

private lemma lintegral_fin_prod {n : ℕ} (g : Fin n → ℝ → ℝ≥0∞)
    (hg : ∀ i, Measurable (g i)) :
    ∫⁻ x : Fin n → ℝ, ∏ i : Fin n, g i (x i) ∂volume =
      ∏ i : Fin n, ∫⁻ t : ℝ, g i t ∂volume := by
  induction n with
  | zero =>
    change ∫⁻ _ : Fin 0 → ℝ, (1 : ℝ≥0∞) ∂(Measure.pi fun _ : Fin 0 ↦ (volume : Measure ℝ)) = 1
    simp
  | succ n ih =>
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm
    have hmp : MeasurePreserving e volume volume :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm
    have hcomp : ∫⁻ x : Fin (n + 1) → ℝ, ∏ i : Fin (n + 1), g i (x i) ∂volume =
        ∫⁻ p : ℝ × (Fin n → ℝ), g 0 p.1 * ∏ j : Fin n, g j.succ (p.2 j) ∂volume := by
      rw [← hmp.lintegral_comp_emb e.measurableEmbedding]
      refine lintegral_congr fun p ↦ ?_
      simp [e, Fin.prod_univ_succ]
    rw [hcomp]
    have hmeas_tail : Measurable (fun y : Fin n → ℝ ↦ ∏ j : Fin n, g j.succ (y j)) :=
      Finset.measurable_prod Finset.univ fun (j : Fin n) _ ↦
        (hg j.succ).comp (measurable_pi_apply j)
    have hprod_mul := lintegral_prod_mul (μ := (volume : Measure ℝ))
      (ν := (volume : Measure (Fin n → ℝ))) (hg 0).aemeasurable hmeas_tail.aemeasurable
    change ∫⁻ p : ℝ × (Fin n → ℝ), g 0 p.1 * ∏ j : Fin n, g j.succ (p.2 j)
        ∂(volume.prod volume) = _
    rw [hprod_mul, ih (fun j ↦ g j.succ) (fun j ↦ hg j.succ), Fin.prod_univ_succ]

private lemma pi_withDensity_eq_withDensity_prod {n : ℕ} (f : Fin n → ℝ → ℝ≥0∞)
    (hf : ∀ i, Measurable (f i))
    (hprob : ∀ i, IsProbabilityMeasure (volume.withDensity (f i))) :
    Measure.pi (fun i ↦ volume.withDensity (f i)) =
      volume.withDensity (fun x : Fin n → ℝ ↦ ∏ i : Fin n, f i (x i)) := by
  refine Measure.pi_eq (μ := fun i ↦ volume.withDensity (f i)) fun s hs ↦ ?_
  have hmeas_prod : Measurable (fun x : Fin n → ℝ ↦ ∏ i : Fin n, f i (x i)) :=
    Finset.measurable_prod Finset.univ fun i _ ↦ (hf i).comp (measurable_pi_apply i)
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
    ← lintegral_indicator (MeasurableSet.univ_pi hs)]
  have hind : ∀ x : Fin n → ℝ,
      (Set.univ.pi s).indicator (fun y ↦ ∏ i : Fin n, f i (y i)) x =
        ∏ i : Fin n, (s i).indicator (f i) (x i) := by
    intro x
    by_cases hx : x ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hx]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [Set.indicator_of_mem (hx i (Set.mem_univ i))]
    · rw [Set.indicator_of_notMem hx]
      simp only [Set.mem_pi, Set.mem_univ, true_implies, not_forall] at hx
      rcases hx with ⟨i₀, hi₀⟩
      exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (Set.indicator_of_notMem hi₀ _)).symm
  simp_rw [hind]
  rw [lintegral_fin_prod (fun i ↦ (s i).indicator (f i)) fun i ↦ (hf i).indicator (hs i)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [lintegral_indicator (hs i), withDensity_apply _ (hs i)]

/-- Real-valued Lebesgue density of the packed Dumitriu--Edelman tridiagonal law on `triDomain`. -/
private def tridiagDensityReal (m : ℕ) (v : Fin (2 * m + 1) → ℝ) : ℝ :=
  let a := ((packTri m).symm v).1
  let b := ((packTri m).symm v).2
  2 ^ m * (m.factorial : ℝ) * gueUnscaledNormConst (m + 1) *
    (∏ j : Fin m, b j ^ (2 * (m - j.val) - 1)) *
    Real.exp (-((∑ i : Fin (m + 1), a i ^ 2) + 2 * ∑ j : Fin m, b j ^ 2) / 2)

private lemma prod_gaussian_chi_eq_tridiagDensityReal (m : ℕ) {v : Fin (2 * m + 1) → ℝ}
    (hv : v ∈ triDomain m) :
    (∏ i : Fin (m + 1), gaussianPDFReal 0 1 (((packTri m).symm v).1 i)) *
      (∏ j : Fin m, chiPDFReal (2 * ((m - j.val : ℕ) : ℝ)) (Real.sqrt 2)⁻¹
        (((packTri m).symm v).2 j)) =
      tridiagDensityReal m v := by
  set a := ((packTri m).symm v).1
  set b := ((packTri m).symm v).2
  have hb : ∀ j : Fin m, 0 < b j := mem_triDomain.mp hv
  have hgauss : ∏ i : Fin (m + 1), gaussianPDFReal 0 1 (a i) =
      ((Real.sqrt (2 * Real.pi)) ^ (m + 1))⁻¹ * Real.exp (-(∑ i : Fin (m + 1), a i ^ 2) / 2) := by
    have hterm (i : Fin (m + 1)) :
        gaussianPDFReal 0 1 (a i) = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(a i ^ 2) / 2) := by
      rw [gaussianPDFReal_def]
      simp only [NNReal.coe_one, mul_one, sub_zero]
    simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      inv_pow, ← Real.exp_sum, ← Finset.sum_div, ← Finset.sum_neg_distrib]
  have hchi : ∏ j : Fin m, chiPDFReal (2 * ((m - j.val : ℕ) : ℝ)) (Real.sqrt 2)⁻¹ (b j) =
      2 ^ m * (∏ j : Fin m, (j.val.factorial : ℝ))⁻¹ *
        (∏ j : Fin m, b j ^ (2 * (m - j.val) - 1)) * Real.exp (-(∑ j : Fin m, b j ^ 2)) := by
    have hterm (j : Fin m) :
        chiPDFReal (2 * ((m - j.val : ℕ) : ℝ)) (Real.sqrt 2)⁻¹ (b j) =
          (2 * ((m - 1 - j.val).factorial : ℝ)⁻¹) * b j ^ (2 * (m - j.val) - 1) *
            Real.exp (-(b j ^ 2)) := by
      have hk_pos : (0 : ℝ) < 2 * ((m - j.val : ℕ) : ℝ) := by
        have : 0 < m - j.val := Nat.sub_pos_of_lt j.isLt; positivity
      have hs_pos : (0 : ℝ) < (Real.sqrt 2)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr two_pos)
      rw [chiPDFReal_of_pos hk_pos hs_pos (hb j)]
      have hhalf : 2 * ((m - j.val : ℕ) : ℝ) / 2 = ((m - j.val : ℕ) : ℝ) := by ring
      have hgam : Real.Gamma (2 * ((m - j.val : ℕ) : ℝ) / 2) = ((m - 1 - j.val).factorial : ℝ) := by
        rw [hhalf, show m - j.val = (m - 1 - j.val) + 1 by omega, Nat.cast_add, Nat.cast_one,
          Real.Gamma_nat_eq_factorial]
      have hexp_arg : -((b j / (Real.sqrt 2)⁻¹) ^ 2) / 2 = -(b j ^ 2) := by
        rw [div_inv_eq_mul, mul_pow, Real.sq_sqrt two_pos.le]; ring
      have hrpow : (b j / (Real.sqrt 2)⁻¹) ^ (2 * ((m - j.val : ℕ) : ℝ) - 1) =
          (b j * Real.sqrt 2) ^ (2 * (m - j.val) - 1) := by
        rw [div_inv_eq_mul, ← Real.rpow_natCast]
        congr 1
        have h1 : 1 ≤ 2 * (m - j.val) := by omega
        rw [Nat.cast_sub h1, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      have hpow2 : (2 : ℝ) ^ (1 - 2 * ((m - j.val : ℕ) : ℝ) / 2) *
          (Real.sqrt 2) ^ (2 * (m - j.val) - 1) / (Real.sqrt 2)⁻¹ = 2 := by
        rw [hhalf, div_inv_eq_mul, mul_assoc, ← pow_succ,
          show 2 * (m - j.val) - 1 + 1 = 2 * (m - j.val) by omega, pow_mul, Real.sq_sqrt two_pos.le]
        rw [Real.rpow_sub two_pos, Real.rpow_one, Real.rpow_natCast]
        have hne : (2 : ℝ) ^ (m - j.val) ≠ 0 := pow_ne_zero _ two_ne_zero
        field_simp
      rw [hgam, hexp_arg, hrpow, mul_pow]
      calc (2 : ℝ) ^ (1 - 2 * ((m - j.val : ℕ) : ℝ) / 2) / ((m - 1 - j.val).factorial : ℝ) *
            (b j ^ (2 * (m - j.val) - 1) * Real.sqrt 2 ^ (2 * (m - j.val) - 1)) *
            Real.exp (-b j ^ 2) / (Real.sqrt 2)⁻¹
          = ((2 : ℝ) ^ (1 - 2 * ((m - j.val : ℕ) : ℝ) / 2) *
              Real.sqrt 2 ^ (2 * (m - j.val) - 1) / (Real.sqrt 2)⁻¹) *
              ((m - 1 - j.val).factorial : ℝ)⁻¹ * b j ^ (2 * (m - j.val) - 1) *
              Real.exp (-b j ^ 2) := by ring
        _ = (2 * ((m - 1 - j.val).factorial : ℝ)⁻¹) * b j ^ (2 * (m - j.val) - 1) *
              Real.exp (-(b j ^ 2)) := by rw [hpow2]
    have hfac_rev : ∏ j : Fin m, ((m - 1 - j.val).factorial : ℝ) =
        ∏ j : Fin m, (j.val.factorial : ℝ) := by
      have hbij := Equiv.prod_comp (Fin.revPerm (n := m)) (fun j : Fin m ↦ (j.val.factorial : ℝ))
      convert hbij using 1
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      simp only [Fin.revPerm_apply, Fin.val_rev]
      rw [show m - 1 - j.val = m - (j.val + 1) by omega]
    simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.prod_inv_distrib, hfac_rev, ← Real.exp_sum, Finset.sum_neg_distrib]
  have hnorm : ((Real.sqrt (2 * Real.pi)) ^ (m + 1))⁻¹ * (∏ j : Fin m, (j.val.factorial : ℝ))⁻¹ =
      (m.factorial : ℝ) * gueUnscaledNormConst (m + 1) := by
    unfold gueUnscaledNormConst
    rw [Fin.prod_univ_castSucc, Fin.val_last]
    have hfac_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hpi_ne : (Real.sqrt (2 * Real.pi)) ^ (m + 1) ≠ 0 :=
      pow_ne_zero _ (Real.sqrt_pos.mpr (by positivity)).ne'
    have hprod_ne : (∏ j : Fin m, (j.val.factorial : ℝ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j.val)
    simp only [Fin.val_castSucc]
    field_simp
  rw [hgauss, hchi]
  unfold tridiagDensityReal
  dsimp only [a, b]
  have hexp : Real.exp (-(∑ i : Fin (m + 1), a i ^ 2) / 2) * Real.exp (-(∑ j : Fin m, b j ^ 2)) =
      Real.exp (-((∑ i : Fin (m + 1), a i ^ 2) + 2 * ∑ j : Fin m, b j ^ 2) / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  calc ((Real.sqrt (2 * Real.pi)) ^ (m + 1))⁻¹ * Real.exp (-(∑ i : Fin (m + 1), a i ^ 2) / 2) *
        (2 ^ m * (∏ j : Fin m, (j.val.factorial : ℝ))⁻¹ *
          (∏ j : Fin m, b j ^ (2 * (m - j.val) - 1)) * Real.exp (-(∑ j : Fin m, b j ^ 2)))
      = 2 ^ m * (((Real.sqrt (2 * Real.pi)) ^ (m + 1))⁻¹ *
          (∏ j : Fin m, (j.val.factorial : ℝ))⁻¹) *
          (∏ j : Fin m, b j ^ (2 * (m - j.val) - 1)) *
          (Real.exp (-(∑ i : Fin (m + 1), a i ^ 2) / 2) * Real.exp (-(∑ j : Fin m, b j ^ 2))) := by
        ring
    _ = 2 ^ m * (m.factorial : ℝ) * gueUnscaledNormConst (m + 1) *
          (∏ j : Fin m, b j ^ (2 * (m - j.val) - 1)) *
          Real.exp (-((∑ i : Fin (m + 1), a i ^ 2) + 2 * ∑ j : Fin m, b j ^ 2) / 2) := by
        rw [hnorm, hexp]; ring

private lemma map_packTri_tridiagMeasure (m : ℕ) :
    (tridiagMeasure (m + 1)).map (packTri m) =
      volume.withDensity (fun v ↦
        (triDomain m).indicator (fun v ↦ ENNReal.ofReal (tridiagDensityReal m v)) v) := by
  have hG : (Measure.pi fun _ : Fin (m + 1) ↦ gaussianReal 0 1) =
      volume.withDensity (fun a : Fin (m + 1) → ℝ ↦ ∏ i : Fin (m + 1), gaussianPDF 0 1 (a i)) := by
    have hfun : (fun _ : Fin (m + 1) ↦ gaussianReal 0 1) =
        fun _ ↦ volume.withDensity (gaussianPDF 0 1) :=
      funext fun _ ↦ gaussianReal_of_var_ne_zero 0 one_ne_zero
    rw [hfun]
    exact pi_withDensity_eq_withDensity_prod (fun _ ↦ gaussianPDF 0 1)
      (fun _ ↦ measurable_gaussianPDF 0 1)
      (fun _ ↦ by rw [← gaussianReal_of_var_ne_zero 0 one_ne_zero]; infer_instance)
  have hC : (Measure.pi fun j : Fin m ↦
        chiMeasure (2 * ((m - j.val : ℕ) : ℝ)) (Real.sqrt 2)⁻¹) =
      volume.withDensity (fun b : Fin m → ℝ ↦
        ∏ j : Fin m, chiPDF (2 * ((m - j.val : ℕ) : ℝ)) (Real.sqrt 2)⁻¹ (b j)) := by
    have hfun : (fun j : Fin m ↦ chiMeasure (2 * ((m - j.val : ℕ) : ℝ)) (Real.sqrt 2)⁻¹) =
        fun j ↦ volume.withDensity (chiPDF (2 * ((m - j.val : ℕ) : ℝ)) (Real.sqrt 2)⁻¹) :=
      funext fun j ↦ chiMeasure_eq_withDensity
        (by have : 0 < m - j.val := Nat.sub_pos_of_lt j.isLt; positivity)
    rw [hfun]
    refine pi_withDensity_eq_withDensity_prod _
      (fun j ↦ measurable_chiPDF _ _) (fun j ↦ ?_)
    rw [← congrFun hfun j]
    exact isProbabilityMeasure_chiMeasure (by positivity) (by positivity)
  have hprod : tridiagMeasure (m + 1) =
      volume.withDensity (fun p : (Fin (m + 1) → ℝ) × (Fin m → ℝ) ↦
        (∏ i : Fin (m + 1), gaussianPDF 0 1 (p.1 i)) *
          (∏ j : Fin m, chiPDF (2 * ((m - j.val : ℕ) : ℝ)) (Real.sqrt 2)⁻¹ (p.2 j))) := by
    have hdef : tridiagMeasure (m + 1) =
        (Measure.pi fun _ : Fin (m + 1) ↦ gaussianReal 0 1).prod
          (Measure.pi fun j : Fin m ↦ chiMeasure (2 * ((m - j.val : ℕ) : ℝ)) (Real.sqrt 2)⁻¹) := by
      simpa [Nat.add_sub_cancel] using tridiagMeasure_def (m + 1)
    have hmf1 : Measurable (fun a : Fin (m + 1) → ℝ ↦ ∏ i : Fin (m + 1), gaussianPDF 0 1 (a i)) :=
      Finset.measurable_prod Finset.univ fun i _ ↦
        (measurable_gaussianPDF 0 1).comp (measurable_pi_apply i)
    have hmf2 : Measurable (fun b : Fin m → ℝ ↦
        ∏ j : Fin m, chiPDF (2 * ((m - j.val : ℕ) : ℝ)) (Real.sqrt 2)⁻¹ (b j)) :=
      Finset.measurable_prod Finset.univ fun j _ ↦
        (measurable_chiPDF _ _).comp (measurable_pi_apply j)
    rw [hdef, hG, hC, prod_withDensity hmf1 hmf2]
    rfl
  rw [hprod]
  let φ : (Fin (m + 1) → ℝ) × (Fin m → ℝ) → ℝ≥0∞ := fun p ↦
    (∏ i : Fin (m + 1), gaussianPDF 0 1 (p.1 i)) *
      (∏ j : Fin m, chiPDF (2 * ((m - j.val : ℕ) : ℝ)) (Real.sqrt 2)⁻¹ (p.2 j))
  have hmp := volume_preserving_packTri m
  ext s hs
  rw [Measure.map_apply (packTri m).measurable hs,
    withDensity_apply _ ((packTri m).measurable hs),
    withDensity_apply _ hs]
  have hchange : ∫⁻ p in (packTri m) ⁻¹' s, φ p ∂volume =
      ∫⁻ v in s, φ ((packTri m).symm v) ∂volume := by
    rw [← lintegral_indicator ((packTri m).measurable hs), ← lintegral_indicator hs,
      ← hmp.lintegral_comp_emb (packTri m).measurableEmbedding]
    refine lintegral_congr fun p ↦ ?_
    by_cases hp : packTri m p ∈ s <;> simp [hp]
  rw [hchange]
  refine setLIntegral_congr_fun hs fun v _ ↦ ?_
  by_cases hv : v ∈ triDomain m
  · rw [Set.indicator_of_mem hv]
    simp only [φ, gaussianPDF_def, chiPDF_eq_ofReal]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ gaussianPDFReal_nonneg 0 1 _),
      ← ENNReal.ofReal_prod_of_nonneg (fun j _ ↦ chiPDFReal_nonneg _ _ _),
      ← ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ ↦ gaussianPDFReal_nonneg 0 1 _),
      prod_gaussian_chi_eq_tridiagDensityReal m hv]
  · rw [Set.indicator_of_notMem hv]
    simp only [mem_triDomain, not_forall, not_lt] at hv
    rcases hv with ⟨j₀, hj₀⟩
    have h0 : chiPDF (2 * ((m - j₀.val : ℕ) : ℝ)) (Real.sqrt 2)⁻¹ (((packTri m).symm v).2 j₀) = 0 :=
      chiPDF_of_nonpos hj₀
    simp only [φ]
    rw [Finset.prod_eq_zero (Finset.mem_univ j₀) h0, mul_zero]

/-! ### Dumitriu--Edelman change of variables via moment maps -/

/-- Real and complex versions of a symmetric tridiagonal matrix have the same `eigenvalues₀`. -/
private lemma eigenvalues₀_realTridiagMatrix_eq_triEigenvalues (m : ℕ)
    (a : Fin (m + 1) → ℝ) (b : Fin m → ℝ) (i : Fin (m + 1)) :
    (isHermitian_realTridiagMatrix (m + 1) a b).eigenvalues₀
        (finCongr (Fintype.card_fin (m + 1)).symm i) =
      triEigenvalues m (packTri m (a, b)) i := by
  have hmat : realTridiagMatrixReal (m + 1) a b = triMat m (packTri m (a, b)) := by
    ext r c
    rw [realTridiagMatrixReal_apply, triMat_apply]
    by_cases hrc : r = c
    · subst hrc
      have hv : packTri m (a, b) ⟨2 * r.val, by omega⟩ = a r := by
        rw [← packTri_symm_fst m (packTri m (a, b)) r, MeasurableEquiv.symm_apply_apply]
      simp [hv]
    · rw [ite_eq_right hrc, ite_eq_right hrc]
      by_cases h1 : r.val + 1 = c.val
      · rw [dite_eq_left h1, dite_eq_left h1]
        have hv : packTri m (a, b) ⟨2 * r.val + 1, by omega⟩ = b ⟨r.val, by omega⟩ := by
          rw [← packTri_symm_snd m (packTri m (a, b)) ⟨r.val, by omega⟩,
            MeasurableEquiv.symm_apply_apply]
        exact hv.symm
      · rw [dite_eq_right h1, dite_eq_right h1]
        by_cases h2 : c.val + 1 = r.val
        · rw [dite_eq_left h2, dite_eq_left h2]
          have hv : packTri m (a, b) ⟨2 * c.val + 1, by omega⟩ = b ⟨c.val, by omega⟩ := by
            rw [← packTri_symm_snd m (packTri m (a, b)) ⟨c.val, by omega⟩,
              MeasurableEquiv.symm_apply_apply]
          exact hv.symm
        · rw [dite_eq_right h2, dite_eq_right h2]
  set A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := triMat m (packTri m (a, b))
  have hA : A.IsHermitian := isHermitian_triMat m (packTri m (a, b))
  have hmatℂ : realTridiagMatrix (m + 1) a b = A.map Complex.ofReal := by
    ext r c
    rw [realTridiagMatrix_apply, Matrix.map_apply, hmat]
  have hAℂ : (A.map Complex.ofReal).IsHermitian := by
    rw [← hmatℂ]; exact isHermitian_realTridiagMatrix (m + 1) a b
  have hcp_eq : (A.map Complex.ofReal).charpoly = A.charpoly.map (algebraMap ℝ ℂ) := by
    have h := Matrix.charpoly_map A (algebraMap ℝ ℂ)
    simpa [Complex.coe_algebraMap] using h
  have hroots : (A.map Complex.ofReal).charpoly.roots =
      (Finset.univ.val.map fun k ↦ (hA.eigenvalues₀ k : ℂ)) := by
    rw [hcp_eq, hA.charpoly_eq, Polynomial.map_prod]
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, RCLike.ofReal_real_eq_id,
      id_eq, Complex.coe_algebraMap]
    rw [Polynomial.roots_prod]
    · simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
      have hperm := hA.roots_charpoly_eq_eigenvalues
      have hperm0 := hA.roots_charpoly_eq_eigenvalues₀
      have heq : (Finset.univ.val.map hA.eigenvalues) = Finset.univ.val.map hA.eigenvalues₀ := by
        simpa [RCLike.ofReal_real_eq_id] using hperm.symm.trans hperm0
      calc Finset.univ.val.map (fun k ↦ (hA.eigenvalues k : ℂ))
          = (Finset.univ.val.map hA.eigenvalues).map Complex.ofReal := by
              rw [Multiset.map_map]; rfl
        _ = (Finset.univ.val.map hA.eigenvalues₀).map Complex.ofReal := by rw [heq]
        _ = Finset.univ.val.map (fun k ↦ (hA.eigenvalues₀ k : ℂ)) := by
              rw [Multiset.map_map]; rfl
    · exact Finset.prod_ne_zero_iff.mpr fun k _ ↦ Polynomial.X_sub_C_ne_zero _
  have hms : (Finset.univ.val.map hAℂ.eigenvalues₀) = Finset.univ.val.map hA.eigenvalues₀ := by
    have h1 := hAℂ.roots_charpoly_eq_eigenvalues₀
    rw [hroots] at h1
    have h2 : (Finset.univ.val.map hAℂ.eigenvalues₀).map Complex.ofReal =
        (Finset.univ.val.map hA.eigenvalues₀).map Complex.ofReal := by
      simpa [Multiset.map_map, Function.comp_def, RCLike.ofReal_eq_complex_ofReal] using h1.symm
    exact Multiset.map_injective Complex.ofReal_injective h2
  have hev0 : hAℂ.eigenvalues₀ = hA.eigenvalues₀ := by
    have hsort (f : Fin (Fintype.card (Fin (m + 1))) → ℝ) (hf : Antitone f) :
        (Finset.univ.val.map f).sort (· ≥ ·) = List.ofFn f := by
      rw [Fin.univ_val_map, Multiset.coe_sort]
      apply List.mergeSort_of_pairwise
      simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
      exact hf.sortedGE_ofFn
    have hlist : List.ofFn hAℂ.eigenvalues₀ = List.ofFn hA.eigenvalues₀ :=
      (hsort hAℂ.eigenvalues₀ hAℂ.eigenvalues₀_antitone).symm.trans
        ((congrArg (fun s : Multiset ℝ ↦ s.sort (· ≥ ·)) hms).trans
          (hsort hA.eigenvalues₀ hA.eigenvalues₀_antitone))
    exact List.ofFn_inj.mp hlist
  have hcongr : (isHermitian_realTridiagMatrix (m + 1) a b).eigenvalues₀ = hAℂ.eigenvalues₀ :=
    eigenvalues₀_eq_of_charpoly_eq _ _ (congrArg Matrix.charpoly hmatℂ)
  rw [hcongr, hev0, triEigenvalues_apply]

/-- **Master Dumitriu--Edelman change of variables**: pushing forward `tridiagMeasure (m + 1)` by
the ordered eigenvalues `triEigenvalues m ∘ packTri m` yields the exact Vandermonde--Gaussian
density `gueUnscaledOrderedDensity (m + 1)` on the open Weyl chamber `{λ | StrictAnti λ}`. -/
private lemma lintegral_tridiagMeasure_eigenvalues (m : ℕ)
    (F : (Fin (m + 1) → ℝ) → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ p, F (triEigenvalues m (packTri m p)) ∂(tridiagMeasure (m + 1)) =
      ∫⁻ lam in {lam : Fin (m + 1) → ℝ | StrictAnti lam},
        ENNReal.ofReal (gueUnscaledOrderedDensity (m + 1) lam) * F lam ∂volume := by
  have hmeas_eig : Measurable (triEigenvalues m) := by
    refine measurable_pi_iff.mpr fun i ↦ ?_
    have hfn : (fun v ↦ triEigenvalues m v i) = fun v ↦
        (isHermitian_triMat m v).eigenvalues₀ (finCongr (Fintype.card_fin (m + 1)).symm i) :=
      funext fun v ↦ triEigenvalues_apply m v i
    rw [hfn]
    have hcont_mat : Continuous (triMat m) := by
      refine continuous_matrix fun r c ↦ ?_
      simp only [triMat_apply]
      split_ifs <;> fun_prop
    exact ((continuous_apply _).comp (Matrix.continuous_eigenvalues₀.comp
      (Continuous.subtype_mk (f := triMat m) hcont_mat (isHermitian_triMat m)))).measurable
  change ∫⁻ p : (Fin (m + 1) → ℝ) × (Fin m → ℝ),
      (F ∘ triEigenvalues m) (packTri m p) ∂(tridiagMeasure (m + 1)) = _
  rw [← lintegral_map (hF.comp hmeas_eig) (packTri m).measurable, map_packTri_tridiagMeasure m,
    lintegral_withDensity_eq_lintegral_mul₀
      (Measurable.aemeasurable (Measurable.indicator
        (by unfold tridiagDensityReal; fun_prop) (measurableSet_triDomain m)))
      (hF.comp hmeas_eig).aemeasurable]
  have hind : (fun v ↦ (triDomain m).indicator
        (fun v ↦ ENNReal.ofReal (tridiagDensityReal m v)) v * F (triEigenvalues m v)) =
      (triDomain m).indicator
        (fun v ↦ ENNReal.ofReal (tridiagDensityReal m v) * F (triEigenvalues m v)) := by
    funext v; by_cases hv : v ∈ triDomain m <;> simp [hv]
  simp only [Pi.mul_apply, Function.comp_apply]
  rw [hind, lintegral_indicator (measurableSet_triDomain m)]
  -- Define `G` on moment space via the unique preimage in `specDomain m`.
  let G : (Fin (2 * m + 1) → ℝ) → ℝ≥0∞ := fun y ↦
    @dite _ (∃ u ∈ specDomain m, specMomentMap m u = y) (Classical.propDecidable _)
      (fun h ↦
        let u := Classical.choose h
        let lam := ((packSpec m).symm u).1
        let w' := ((packSpec m).symm u).2
        ENNReal.ofReal ((m.factorial : ℝ) * gueUnscaledNormConst (m + 1) *
          Real.exp (-(∑ r : Fin (m + 1), lam r ^ 2) / 2) *
          ((∏ r : Fin (m + 1), fullWeights w' r) * (tmVdmProd lam) ^ 2)⁻¹) * F lam)
      (fun _ ↦ 0)
  have hG_at_spec {u : Fin (2 * m + 1) → ℝ} (hu : u ∈ specDomain m) :
      G (specMomentMap m u) =
        ENNReal.ofReal ((m.factorial : ℝ) * gueUnscaledNormConst (m + 1) *
          Real.exp (-(∑ r : Fin (m + 1), ((packSpec m).symm u).1 r ^ 2) / 2) *
          ((∏ r : Fin (m + 1), fullWeights ((packSpec m).symm u).2 r) *
            (tmVdmProd ((packSpec m).symm u).1) ^ 2)⁻¹) *
        F ((packSpec m).symm u).1 := by
    have hex : ∃ u' ∈ specDomain m, specMomentMap m u' = specMomentMap m u := ⟨u, hu, rfl⟩
    have hch_eq : Classical.choose hex = u :=
      injOn_specMomentMap m (Classical.choose_spec hex).1 hu (Classical.choose_spec hex).2
    simp only [G, dite_eq_left hex, hch_eq]
  -- Evaluate `∫⁻ y in M, G y` via `triMomentMap m` and via `specMomentMap m`.
  have htri_side :
      ∫⁻ y in triMomentMap m '' triDomain m, G y ∂volume =
        ∫⁻ v in triDomain m,
          ENNReal.ofReal (tridiagDensityReal m v) * F (triEigenvalues m v) ∂volume := by
    rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (measurableSet_triDomain m)
      (fun v _ ↦ (differentiable_triMomentMap m v).hasFDerivAt.hasFDerivWithinAt)
      (injOn_triMomentMap m) G]
    refine setLIntegral_congr_fun (measurableSet_triDomain m) fun v hv ↦ ?_
    rcases exists_specDomain_of_triDomain m hv with ⟨w', hu, hmom, hkrylov, htrace⟩
    set u := packSpec m (triEigenvalues m v, w')
    rw [← hmom, hG_at_spec hu, abs_det_fderiv_triMomentMap m hv]
    simp only [u, MeasurableEquiv.symm_apply_apply]
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by
      have hb : ∀ j : Fin m, 0 < ((packTri m).symm v).2 j := mem_triDomain.mp hv
      exact mul_nonneg (pow_nonneg two_pos.le m)
        (Finset.prod_nonneg fun j _ ↦ pow_nonneg (hb j).le _))]
    congr 2
    rw [← hkrylov, ← htrace]
    unfold tridiagDensityReal
    set b := ((packTri m).symm v).2
    have hb : ∀ j : Fin m, 0 < b j := mem_triDomain.mp hv
    have hpow_cancel :
        (∏ j : Fin m, b j ^ (4 * (m - j.val) - 1)) * (∏ j : Fin m, b j ^ (2 * (m - j.val)))⁻¹ =
          ∏ j : Fin m, b j ^ (2 * (m - j.val) - 1) := by
      rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hbj : b j ≠ 0 := (hb j).ne'
      have hadd : 4 * (m - j.val) - 1 = (2 * (m - j.val) - 1) + 2 * (m - j.val) := by omega
      rw [hadd, pow_add, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hbj), mul_one]
    calc 2 ^ m * (∏ j : Fin m, b j ^ (4 * (m - j.val) - 1)) *
          ((m.factorial : ℝ) * gueUnscaledNormConst (m + 1) *
            Real.exp (-((∑ i : Fin (m + 1), ((packTri m).symm v).1 i ^ 2) +
              2 * ∑ j : Fin m, b j ^ 2) / 2) *
            (∏ j : Fin m, b j ^ (2 * (m - j.val)))⁻¹)
        = 2 ^ m * (m.factorial : ℝ) * gueUnscaledNormConst (m + 1) *
            ((∏ j : Fin m, b j ^ (4 * (m - j.val) - 1)) *
              (∏ j : Fin m, b j ^ (2 * (m - j.val)))⁻¹) *
            Real.exp (-((∑ i : Fin (m + 1), ((packTri m).symm v).1 i ^ 2) +
              2 * ∑ j : Fin m, b j ^ 2) / 2) := by ring
      _ = 2 ^ m * (m.factorial : ℝ) * gueUnscaledNormConst (m + 1) *
            (∏ j : Fin m, b j ^ (2 * (m - j.val) - 1)) *
            Real.exp (-((∑ i : Fin (m + 1), ((packTri m).symm v).1 i ^ 2) +
              2 * ∑ j : Fin m, b j ^ 2) / 2) := by rw [hpow_cancel]
  have hspec_side :
      ∫⁻ y in specMomentMap m '' specDomain m, G y ∂volume =
        ∫⁻ lam in {lam : Fin (m + 1) → ℝ | StrictAnti lam},
          ENNReal.ofReal (gueUnscaledOrderedDensity (m + 1) lam) * F lam ∂volume := by
    rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (measurableSet_specDomain m)
      (fun u _ ↦ (differentiable_specMomentMap m u).hasFDerivAt.hasFDerivWithinAt)
      (injOn_specMomentMap m) G]
    have hcongr :
        ∫⁻ u in specDomain m,
          ENNReal.ofReal |(fderiv ℝ (specMomentMap m) u).det| * G (specMomentMap m u) ∂volume =
        ∫⁻ u in specDomain m,
          ENNReal.ofReal ((m.factorial : ℝ) *
            gueUnscaledOrderedDensity (m + 1) ((packSpec m).symm u).1) *
            F ((packSpec m).symm u).1 ∂volume := by
      refine setLIntegral_congr_fun (measurableSet_specDomain m) fun u hu ↦ ?_
      rw [hG_at_spec hu, abs_det_fderiv_specMomentMap m hu]
      set lam := ((packSpec m).symm u).1
      set w' := ((packSpec m).symm u).2
      have hus := mem_specDomain.mp hu
      have hw_pos : ∀ r : Fin (m + 1), 0 < fullWeights w' r := fullWeights_pos hus.2
      have hprod_w_pos : 0 < ∏ r : Fin (m + 1), fullWeights w' r :=
        Finset.prod_pos fun r _ ↦ hw_pos r
      have hvand_ne : tmVdmProd lam ≠ 0 :=
        vandermondeProd_ne_zero_iff.mpr hus.1.injective
      have hdenom_ne : (∏ r : Fin (m + 1), fullWeights w' r) * (tmVdmProd lam) ^ 2 ≠ 0 :=
        mul_ne_zero hprod_w_pos.ne' (pow_ne_zero 2 hvand_ne)
      rw [← mul_assoc, ← ENNReal.ofReal_mul (mul_nonneg hprod_w_pos.le (by positivity))]
      congr 2
      unfold gueUnscaledOrderedDensity
      have hpow4 : (tmVdmProd lam) ^ 4 =
          (tmVdmProd lam) ^ 2 * (tmVdmProd lam) ^ 2 := by ring
      calc (∏ r : Fin (m + 1), fullWeights w' r) * (tmVdmProd lam) ^ 4 *
            ((m.factorial : ℝ) * gueUnscaledNormConst (m + 1) *
              Real.exp (-(∑ r : Fin (m + 1), lam r ^ 2) / 2) *
              ((∏ r : Fin (m + 1), fullWeights w' r) * (tmVdmProd lam) ^ 2)⁻¹)
          = (m.factorial : ℝ) * gueUnscaledNormConst (m + 1) *
              Real.exp (-(∑ r : Fin (m + 1), lam r ^ 2) / 2) * (tmVdmProd lam) ^ 2 *
              (((∏ r : Fin (m + 1), fullWeights w' r) * (tmVdmProd lam) ^ 2) *
                ((∏ r : Fin (m + 1), fullWeights w' r) * (tmVdmProd lam) ^ 2)⁻¹) := by
            rw [hpow4]; ring
        _ = (m.factorial : ℝ) *
              (gueUnscaledNormConst (m + 1) * Real.exp (-(∑ r : Fin (m + 1), lam r ^ 2) / 2) *
                (tmVdmProd lam) ^ 2) := by
            rw [mul_inv_cancel₀ hdenom_ne, mul_one]; ring
    rw [hcongr]
    let S_lam : Set (Fin (m + 1) → ℝ) := {lam | StrictAnti lam}
    have hS_lam_meas : MeasurableSet S_lam := by
      have : S_lam = ⋂ i : Fin (m + 1), ⋂ j : Fin (m + 1),
          if i < j then {lam | lam j < lam i} else Set.univ := by
        ext lam
        simp only [S_lam, Set.mem_ofPred_eq, Set.mem_iInter]
        constructor
        · intro h i j; split_ifs with hij
          · exact h hij
          · exact Set.mem_univ _
        · intro h i j hij
          have := h i j; rwa [ite_eq_left hij] at this
      rw [this]
      refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ ?_
      split_ifs
      · exact measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply i)
      · exact MeasurableSet.univ
    have hmp := volume_preserving_packSpec m
    rw [← lintegral_indicator (measurableSet_specDomain m),
      ← hmp.lintegral_comp_emb (packSpec m).measurableEmbedding]
    have hind2 : ∀ p : (Fin (m + 1) → ℝ) × (Fin m → ℝ),
        (specDomain m).indicator (fun u ↦
          ENNReal.ofReal ((m.factorial : ℝ) *
            gueUnscaledOrderedDensity (m + 1) ((packSpec m).symm u).1) *
            F ((packSpec m).symm u).1) (packSpec m p) =
        (S_lam.indicator (fun lam ↦
          ENNReal.ofReal ((m.factorial : ℝ) * gueUnscaledOrderedDensity (m + 1) lam) * F lam) p.1) *
        ((openSimplex m).indicator (fun _ ↦ (1 : ℝ≥0∞)) p.2) := by
      rintro ⟨lam, w'⟩
      by_cases hp : packSpec m (lam, w') ∈ specDomain m
      · have hp' : lam ∈ S_lam ∧ w' ∈ openSimplex m := by
          have := mem_specDomain.mp hp; simpa [S_lam] using this
        simp [hp, hp'.1, hp'.2]
      · have hp' : ¬ (lam ∈ S_lam ∧ w' ∈ openSimplex m) := by
          intro h; apply hp; exact mem_specDomain.mpr (by simpa [S_lam] using h)
        by_cases h1 : lam ∈ S_lam
        · have h2 : w' ∉ openSimplex m := fun h ↦ hp' ⟨h1, h⟩
          simp [hp, h1, h2]
        · simp [hp, h1]
    simp_rw [hind2]
    change ∫⁻ p : (Fin (m + 1) → ℝ) × (Fin m → ℝ),
        (S_lam.indicator (fun lam ↦
          ENNReal.ofReal ((m.factorial : ℝ) * gueUnscaledOrderedDensity (m + 1) lam) * F lam) p.1) *
        ((openSimplex m).indicator (fun _ ↦ (1 : ℝ≥0∞)) p.2) ∂(volume.prod volume) = _
    have hmeas1 : Measurable (S_lam.indicator fun lam ↦
        ENNReal.ofReal ((m.factorial : ℝ) * gueUnscaledOrderedDensity (m + 1) lam) * F lam) :=
      ((ENNReal.measurable_ofReal.comp
        (measurable_const.mul (measurable_gueUnscaledOrderedDensity (m + 1)))).mul hF).indicator
        hS_lam_meas
    have hmeas2 : Measurable ((openSimplex m).indicator (fun _ : Fin m → ℝ ↦ (1 : ℝ≥0∞))) :=
      measurable_const.indicator (measurableSet_openSimplex m)
    rw [lintegral_prod_mul hmeas1.aemeasurable hmeas2.aemeasurable,
      lintegral_indicator (measurableSet_openSimplex m), setLIntegral_one, volume_openSimplex m,
      lintegral_indicator hS_lam_meas, ← lintegral_mul_const _ (by fun_prop)]
    refine setLIntegral_congr_fun hS_lam_meas fun lam _ ↦ ?_
    rw [mul_right_comm, ← ENNReal.ofReal_mul (by
      have := gueUnscaledOrderedDensity_nonneg (m + 1) lam; positivity)]
    congr 2
    have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    field_simp
  rw [← htri_side, image_triMomentMap_eq_image_specMomentMap m, hspec_side]

/-- **Exact ordered joint eigenvalue law of the unscaled complex GUE `unscaledGueMatrix N`**:
the ordered eigenvalues `λ_0 > λ_1 > ⋯ > λ_{N-1}` have Lebesgue density
`gueUnscaledOrderedDensity N λ = ((√(2π))^N ∏ j!)⁻¹ exp(-∑ λ_i² / 2) (∏_{i < j} (λ_i - λ_j))²`
on `{λ : Fin N → ℝ | StrictAnti λ}`. -/
theorem map_eigenvalues₀_unscaledGueMatrix_eq_withDensity (N : ℕ) (hN : 1 ≤ N) :
    (gaussianMatrixMeasure N).map (fun g i ↦
        (isHermitian_unscaledGueMatrix N g).eigenvalues₀
          (finCongr (Fintype.card_fin N).symm i)) =
      volume.withDensity (fun lam ↦
        {lam : Fin N → ℝ | StrictAnti lam}.indicator
          (fun lam ↦ ENNReal.ofReal (gueUnscaledOrderedDensity N lam)) lam) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  let cF : (Fin (Fintype.card (Fin (m + 1))) → ℝ) → (Fin (m + 1) → ℝ) :=
    fun v i ↦ v (finCongr (Fintype.card_fin (m + 1)).symm i)
  have hcF_meas : Measurable cF := by fun_prop
  have hmeas_un : Measurable (fun g ↦ (isHermitian_unscaledGueMatrix (m + 1) g).eigenvalues₀) :=
    (Matrix.continuous_eigenvalues₀.comp
      (Continuous.subtype_mk (f := unscaledGueMatrix (m + 1))
        (continuous_unscaledGueMatrix (m + 1))
        (isHermitian_unscaledGueMatrix (m + 1)))).measurable
  have hmeas_tr : Measurable (fun p : (Fin (m + 1) → ℝ) × (Fin m → ℝ) ↦
      (isHermitian_realTridiagMatrix (m + 1) p.1 p.2).eigenvalues₀) :=
    (Matrix.continuous_eigenvalues₀.comp
      (Continuous.subtype_mk (f := fun p : (Fin (m + 1) → ℝ) × (Fin m → ℝ) ↦
          realTridiagMatrix (m + 1) p.1 p.2)
        (continuous_realTridiagMatrix (m + 1))
        (fun p ↦ isHermitian_realTridiagMatrix (m + 1) p.1 p.2))).measurable
  have hstep1 :
      (gaussianMatrixMeasure (m + 1)).map (fun g i ↦
          (isHermitian_unscaledGueMatrix (m + 1) g).eigenvalues₀
            (finCongr (Fintype.card_fin (m + 1)).symm i)) =
        (tridiagMeasure (m + 1)).map (fun p ↦ triEigenvalues m (packTri m p)) := by
    change (gaussianMatrixMeasure (m + 1)).map
        (cF ∘ fun g ↦ (isHermitian_unscaledGueMatrix (m + 1) g).eigenvalues₀) = _
    rw [← Measure.map_map hcF_meas hmeas_un,
      map_eigenvalues₀_unscaledGueMatrix_eq_tridiag (m + 1) hN]
    change ((tridiagMeasure (m + 1)).map (fun p : (Fin (m + 1) → ℝ) × (Fin m → ℝ) ↦
        (isHermitian_realTridiagMatrix (m + 1) p.1 p.2).eigenvalues₀)).map cF = _
    rw [Measure.map_map hcF_meas hmeas_tr]
    congr 1
    funext ⟨a, b⟩ i
    exact eigenvalues₀_realTridiagMatrix_eq_triEigenvalues m a b i
  rw [hstep1]
  have hmeas_tri_eig : Measurable (fun p : (Fin (m + 1) → ℝ) × (Fin m → ℝ) ↦
      triEigenvalues m (packTri m p)) := by
    have heq : (fun p : (Fin (m + 1) → ℝ) × (Fin m → ℝ) ↦ triEigenvalues m (packTri m p)) =
        cF ∘ fun p ↦ (isHermitian_realTridiagMatrix (m + 1) p.1 p.2).eigenvalues₀ := by
      funext ⟨a, b⟩ i
      exact (eigenvalues₀_realTridiagMatrix_eq_triEigenvalues m a b i).symm
    rw [heq]; exact hcF_meas.comp hmeas_tr
  ext s hs
  rw [Measure.map_apply hmeas_tri_eig hs, withDensity_apply _ hs]
  have h1 := lintegral_tridiagMeasure_eigenvalues m (s.indicator (fun _ ↦ (1 : ℝ≥0∞)))
    (measurable_const.indicator hs)
  have hlhs : ∫⁻ p, s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (triEigenvalues m (packTri m p))
      ∂(tridiagMeasure (m + 1)) =
      tridiagMeasure (m + 1) ((fun p : (Fin (m + 1) → ℝ) × (Fin m → ℝ) ↦
        triEigenvalues m (packTri m p)) ⁻¹' s) := by
    have hEq : (fun p : (Fin (m + 1) → ℝ) × (Fin m → ℝ) ↦
          s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (triEigenvalues m (packTri m p))) =
        ((fun p : (Fin (m + 1) → ℝ) × (Fin m → ℝ) ↦
          triEigenvalues m (packTri m p)) ⁻¹' s).indicator (fun _ ↦ 1) := by
      funext p; by_cases hp : triEigenvalues m (packTri m p) ∈ s <;> simp [hp]
    change ∫⁻ p : (Fin (m + 1) → ℝ) × (Fin m → ℝ),
        s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (triEigenvalues m (packTri m p))
        ∂(tridiagMeasure (m + 1)) = _
    rw [hEq, lintegral_indicator (hmeas_tri_eig hs), setLIntegral_one]
  have hrhs :
      ∫⁻ lam in {lam : Fin (m + 1) → ℝ | StrictAnti lam},
        ENNReal.ofReal (gueUnscaledOrderedDensity (m + 1) lam) *
          s.indicator (fun _ ↦ (1 : ℝ≥0∞)) lam ∂volume =
      ∫⁻ lam in s, {lam : Fin (m + 1) → ℝ | StrictAnti lam}.indicator
        (fun lam ↦ ENNReal.ofReal (gueUnscaledOrderedDensity (m + 1) lam)) lam ∂volume := by
    have hS : MeasurableSet {lam : Fin (m + 1) → ℝ | StrictAnti lam} := by
      have : {lam : Fin (m + 1) → ℝ | StrictAnti lam} =
          ⋂ i : Fin (m + 1), ⋂ j : Fin (m + 1),
            if i < j then {lam | lam j < lam i} else Set.univ := by
        ext lam; simp only [Set.mem_ofPred_eq, Set.mem_iInter]
        constructor
        · intro h i j; split_ifs with hij
          · exact h hij
          · exact Set.mem_univ _
        · intro h i j hij; have := h i j; rwa [ite_eq_left hij] at this
      rw [this]
      refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ ?_
      split_ifs
      · exact measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply i)
      · exact MeasurableSet.univ
    rw [← lintegral_indicator hS, ← lintegral_indicator hs]
    refine lintegral_congr fun lam ↦ ?_
    by_cases h1 : lam ∈ s <;> by_cases h2 : StrictAnti lam <;> simp [h1, h2]
  exact (hlhs.symm.trans (h1.trans hrhs))

/-! ### Identification with the Hermite determinantal density `detDensity` -/

/-- **Exact algebraic identity** between the `N`-particle Hermite determinantal probability density
`detDensity (fun j : Fin N ↦ TauCeti.hermiteFunction j.val) x` and the rescaled GUE Vandermonde
density `(N!)⁻¹ · (√2)^N · gueUnscaledOrderedDensity N (√2 • x)`. -/
theorem detDensity_hermiteFunction_eq (N : ℕ) (x : Fin N → ℝ) :
    detDensity (fun j : Fin N ↦ TauCeti.hermiteFunction j.val) x =
      (N.factorial : ℝ)⁻¹ * (Real.sqrt 2) ^ N *
        gueUnscaledOrderedDensity N (fun i ↦ Real.sqrt 2 * x i) := by
  let y : Fin N → ℝ := fun i ↦ Real.sqrt 2 * x i
  let P : Matrix (Fin N) (Fin N) ℝ :=
    Matrix.of fun i j ↦ Polynomial.aeval (y i) (Polynomial.hermite j.val)
  let U : Matrix (Fin N) (Fin N) ℝ :=
    Matrix.of fun k j ↦ ((Polynomial.hermite j.val).coeff k.val : ℝ)
  have hU_upper : U.IsUpperTriangular := by
    intro k j hjk
    simp only [U, of_apply]
    have hgt : (Polynomial.hermite j.val).natDegree < k.val := by
      rw [Polynomial.natDegree_hermite]; exact hjk
    exact_mod_cast Polynomial.coeff_eq_zero_of_natDegree_lt hgt
  have hU_det : U.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hU_upper]
    refine Finset.prod_eq_one fun j _ ↦ ?_
    simp only [U, of_apply]
    exact_mod_cast Polynomial.coeff_hermite_self j.val
  have hP_eq : P = Matrix.vandermonde y * U := by
    ext i j
    simp only [P, U, of_apply, Matrix.mul_apply, Matrix.vandermonde_apply]
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range' (algebraMap ℤ ℝ) (n := N) (by
      rw [Polynomial.natDegree_hermite]; exact j.isLt),
      Fin.sum_univ_eq_sum_range (fun k ↦ y i ^ k * ((Polynomial.hermite j.val).coeff k : ℝ))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [eq_intCast, mul_comm]
  have hP_det : P.det = (Matrix.vandermonde y).det := by
    rw [hP_eq, Matrix.det_mul, hU_det, mul_one]
  let Drow : Matrix (Fin N) (Fin N) ℝ := Matrix.diagonal fun i ↦ Real.exp (-(x i ^ 2 / 2))
  let Dcol : Matrix (Fin N) (Fin N) ℝ :=
    Matrix.diagonal fun j ↦ (Real.sqrt ((j.val.factorial : ℝ) * Real.sqrt Real.pi))⁻¹
  let M : Matrix (Fin N) (Fin N) ℝ :=
    Matrix.of fun i j ↦ TauCeti.hermiteFunction j.val (x i)
  have hM_eq : M = Drow * P * Dcol := by
    ext i j
    simp only [M, Drow, Dcol, P, of_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
      TauCeti.hermiteFunction_def, y]
    rw [mul_comm (x i) (Real.sqrt 2), div_eq_mul_inv]
    ring
  have hM_det_sq : M.det ^ 2 =
      Real.exp (-(∑ i : Fin N, y i ^ 2) / 2) *
        ((Real.sqrt Real.pi) ^ N * ∏ j : Fin N, (j.val.factorial : ℝ))⁻¹ *
        (tmVdmProd y) ^ 2 := by
    rw [hM_eq, Matrix.det_mul, Matrix.det_mul, hP_det, Matrix.det_diagonal, Matrix.det_diagonal,
      mul_pow, mul_pow, ← vandermondeProd_sq_eq_det_vandermonde_sq]
    have hrow : (∏ i : Fin N, Real.exp (-(x i ^ 2 / 2))) ^ 2 =
        Real.exp (-(∑ i : Fin N, y i ^ 2) / 2) := by
      rw [← Real.exp_sum, ← Real.exp_natCast_mul]
      congr 1
      have hy2 : ∀ i : Fin N, y i ^ 2 = 2 * x i ^ 2 := fun i ↦ by
        simp only [y, mul_pow, Real.sq_sqrt two_pos.le]
      simp_rw [hy2, ← Finset.mul_sum, Finset.sum_neg_distrib, ← Finset.sum_div]
      ring
    have hcol : (∏ j : Fin N, (Real.sqrt ((j.val.factorial : ℝ) * Real.sqrt Real.pi))⁻¹) ^ 2 =
        ((Real.sqrt Real.pi) ^ N * ∏ j : Fin N, (j.val.factorial : ℝ))⁻¹ := by
      rw [← Finset.prod_pow]
      have hterm (j : Fin N) :
          ((Real.sqrt ((j.val.factorial : ℝ) * Real.sqrt Real.pi))⁻¹) ^ 2 =
            ((j.val.factorial : ℝ) * Real.sqrt Real.pi)⁻¹ := by
        rw [inv_pow, Real.sq_sqrt (by positivity)]
      simp_rw [hterm, Finset.prod_inv_distrib, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]
      rw [mul_comm]
    rw [hrow, hcol]
    ring
  unfold gueUnscaledOrderedDensity gueUnscaledNormConst
  change ((N.factorial : ℕ) : ℝ)⁻¹ * M.det ^ 2 = _
  rw [hM_det_sq]
  have hsqrt2pi : (Real.sqrt (2 * Real.pi)) ^ N = (Real.sqrt 2) ^ N * (Real.sqrt Real.pi) ^ N := by
    rw [Real.sqrt_mul two_pos.le, mul_pow]
  rw [hsqrt2pi]
  have h2ne : (Real.sqrt 2) ^ N ≠ 0 := pow_ne_zero N (Real.sqrt_pos.mpr two_pos).ne'
  have hpine : (Real.sqrt Real.pi) ^ N ≠ 0 :=
    pow_ne_zero N (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hfacne : (∏ j : Fin N, (j.val.factorial : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j.val)
  simp only [y]
  field_simp

private lemma measurable_detDensity_hermiteFunction (N : ℕ) :
    Measurable (detDensity (fun j : Fin N ↦ TauCeti.hermiteFunction j.val)) := by
  have heq : detDensity (fun j : Fin N ↦ TauCeti.hermiteFunction j.val) =
      fun x ↦ (N.factorial : ℝ)⁻¹ * (Real.sqrt 2) ^ N *
        gueUnscaledOrderedDensity N (fun i ↦ Real.sqrt 2 * x i) :=
    funext (detDensity_hermiteFunction_eq N)
  rw [heq]
  exact measurable_const.mul ((measurable_gueUnscaledOrderedDensity N).comp
    (measurable_pi_iff.mpr fun i ↦ measurable_const.mul (measurable_pi_apply i)))

/-- **Exact ordered Hermite-rescaled eigenvalue distribution of `unscaledGueMatrix N`**:
rescaling `λ ↦ (√2)⁻¹ • λ` produces the ordered Hermite determinantal density
`N! · detDensity (fun j : Fin N ↦ TauCeti.hermiteFunction j.val)` on `{x | StrictAnti x}`. -/
theorem map_rescaled_eigenvalues₀_unscaledGueMatrix_eq_withDensity (N : ℕ) (hN : 1 ≤ N) :
    (gaussianMatrixMeasure N).map (fun g i ↦
        (Real.sqrt 2)⁻¹ * (isHermitian_unscaledGueMatrix N g).eigenvalues₀
          (finCongr (Fintype.card_fin N).symm i)) =
      volume.withDensity (fun x ↦
        {x : Fin N → ℝ | StrictAnti x}.indicator
          (fun x ↦ ENNReal.ofReal ((N.factorial : ℝ) *
            detDensity (fun j : Fin N ↦ TauCeti.hermiteFunction j.val) x)) x) := by
  let scale : (Fin N → ℝ) → (Fin N → ℝ) := fun lam i ↦ (Real.sqrt 2)⁻¹ * lam i
  have hscale_meas : Measurable scale := by fun_prop
  have hmeas_un : Measurable (fun g i ↦ (isHermitian_unscaledGueMatrix N g).eigenvalues₀
      (finCongr (Fintype.card_fin N).symm i)) := by
    refine measurable_pi_iff.mpr fun i ↦ ?_
    exact ((continuous_apply _).comp (Matrix.continuous_eigenvalues₀.comp
      (Continuous.subtype_mk (f := unscaledGueMatrix N) (continuous_unscaledGueMatrix N)
        (isHermitian_unscaledGueMatrix N)))).measurable
  change (gaussianMatrixMeasure N).map (scale ∘ fun g i ↦
      (isHermitian_unscaledGueMatrix N g).eigenvalues₀ (finCongr (Fintype.card_fin N).symm i)) = _
  rw [← Measure.map_map hscale_meas hmeas_un,
    map_eigenvalues₀_unscaledGueMatrix_eq_withDensity N hN]
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  let f : (Fin N → ℝ) → (Fin N → ℝ) := fun x ↦ Real.sqrt 2 • x
  have hf_fderiv : ∀ x : Fin N → ℝ,
      HasFDerivAt f (Real.sqrt 2 • ContinuousLinearMap.id ℝ (Fin N → ℝ)) x :=
    fun x ↦ (hasFDerivAt_id x).const_smul (Real.sqrt 2)
  have hf_det : (Real.sqrt 2 • ContinuousLinearMap.id ℝ (Fin N → ℝ)).det = (Real.sqrt 2) ^ N := by
    change LinearMap.det (Real.sqrt 2 • LinearMap.id (R := ℝ) (M := Fin N → ℝ)) = _
    rw [LinearMap.det_smul, LinearMap.det_id, mul_one, Module.finrank_fin_fun]
  have hf_inj : Function.Injective f := fun x y h ↦ by
    ext i
    have hi := congrFun h i
    simp only [f, Pi.smul_apply, smul_eq_mul] at hi
    exact mul_left_cancel₀ hs2.ne' hi
  ext s hs
  rw [Measure.map_apply hscale_meas hs, withDensity_apply _ (hscale_meas hs),
    withDensity_apply _ hs]
  have himg : f '' s = scale ⁻¹' s := by
    ext lam
    simp only [Set.mem_image, Set.mem_preimage, f, scale]
    constructor
    · rintro ⟨x, hx, rfl⟩
      convert hx using 1; ext i; simp [hs2.ne']
    · intro hlam
      refine ⟨fun i ↦ (Real.sqrt 2)⁻¹ * lam i, hlam, ?_⟩
      ext i; simp [hs2.ne']
  rw [← himg, lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs
    (fun x _ ↦ (hf_fderiv x).hasFDerivWithinAt) hf_inj.injOn]
  refine setLIntegral_congr_fun hs fun x _ ↦ ?_
  rw [hf_det, abs_of_pos (pow_pos hs2 N)]
  have hanti : StrictAnti (f x) ↔ StrictAnti x := by
    constructor
    · intro h i j hij
      have := h hij
      simp only [f, Pi.smul_apply, smul_eq_mul] at this
      exact (mul_lt_mul_iff_right₀ hs2).mp this
    · intro h i j hij
      simp only [f, Pi.smul_apply, smul_eq_mul]
      exact mul_lt_mul_of_pos_left (h hij) hs2
  by_cases hx : StrictAnti x
  · have hfx : StrictAnti (f x) := hanti.mpr hx
    simp only [Set.mem_ofPred_eq, hx, hfx, Set.indicator_of_mem]
    rw [← ENNReal.ofReal_mul (pow_nonneg hs2.le N)]
    congr 1
    rw [detDensity_hermiteFunction_eq N x]
    have hNfac : (N.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
    have hfx_eq : f x = fun i ↦ Real.sqrt 2 * x i := rfl
    rw [hfx_eq]
    field_simp
  · have hfx : ¬ StrictAnti (f x) := fun h ↦ hx (hanti.mp h)
    simp [hx, hfx]

/-- **Exact ordered Hermite-rescaled eigenvalue distribution of `gaussianEnsemble 2 N`**:
rescaling `μ ↦ √(N / 2) • μ` produces the ordered Hermite determinantal density
`N! · detDensity (fun j : Fin N ↦ TauCeti.hermiteFunction j.val)` on `{x | StrictAnti x}`. -/
theorem map_rescaled_eigenvalues₀_gaussianEnsemble_two_eq_withDensity (N : ℕ) (hN : 1 ≤ N) :
    (gaussianMatrixMeasure N).map (fun g i ↦
        Real.sqrt ((N : ℝ) / 2) * (isHermitian_gaussianEnsemble 2 N g).eigenvalues₀
          (finCongr (Fintype.card_fin N).symm i)) =
      volume.withDensity (fun x ↦
        {x : Fin N → ℝ | StrictAnti x}.indicator
          (fun x ↦ ENNReal.ofReal ((N.factorial : ℝ) *
            detDensity (fun j : Fin N ↦ TauCeti.hermiteFunction j.val) x)) x) := by
  have hpos : (0 : ℝ) < (Real.sqrt N)⁻¹ := by
    have : (0 : ℝ) < N := Nat.cast_pos.mpr hN; positivity
  have hfn :
      (fun g (i : Fin N) ↦ Real.sqrt ((N : ℝ) / 2) *
          (isHermitian_gaussianEnsemble 2 N g).eigenvalues₀
            (finCongr (Fintype.card_fin N).symm i)) =
      (fun g (i : Fin N) ↦ (Real.sqrt 2)⁻¹ *
          (isHermitian_unscaledGueMatrix N g).eigenvalues₀
            (finCongr (Fintype.card_fin N).symm i)) := by
    funext g i
    have hsmul : gaussianEnsemble 2 N g =
        (((Real.sqrt N)⁻¹ : ℝ) : ℂ) • unscaledGueMatrix N g := by
      rw [gaussianEnsemble_two_eq_smul_unscaled N g]; ext a b; simp [Complex.real_smul]
    have hev : (isHermitian_gaussianEnsemble 2 N g).eigenvalues₀
          (finCongr (Fintype.card_fin N).symm i) =
        (Real.sqrt N)⁻¹ * (isHermitian_unscaledGueMatrix N g).eigenvalues₀
          (finCongr (Fintype.card_fin N).symm i) := by
      have hcongr : (isHermitian_gaussianEnsemble 2 N g).eigenvalues₀ =
          ((isHermitian_unscaledGueMatrix N g).smul
            (Complex.conj_ofReal (Real.sqrt N)⁻¹)).eigenvalues₀ :=
        eigenvalues₀_eq_of_charpoly_eq _ _ (congrArg Matrix.charpoly hsmul)
      rw [hcongr]
      exact Matrix.IsHermitian.eigenvalues₀_smul_of_pos (isHermitian_unscaledGueMatrix N g) hpos _
    rw [hev, ← mul_assoc, Real.sqrt_div (Nat.cast_nonneg N) 2]
    have hsN : Real.sqrt N ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)).ne'
    have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
    field_simp
  rw [hfn]
  exact map_rescaled_eigenvalues₀_unscaledGueMatrix_eq_withDensity N hN

/-! ### Symmetrization from the Weyl chamber to `ℝ^N` -/

/-- The hyperplane `{x : Fin N → ℝ | x i = x j}` (`i ≠ j`) has Lebesgue measure zero. -/
private lemma volume_diag_eq_zero {N : ℕ} {i j : Fin N} (hij : i ≠ j) :
    volume {x : Fin N → ℝ | x i = x j} = 0 := by
  let L : Submodule ℝ (Fin N → ℝ) :=
    { carrier := {x | x i = x j}
      add_mem' := fun hx hy ↦ by
        simp only [Set.mem_ofPred_eq, Pi.add_apply] at hx hy ⊢; linarith
      zero_mem' := by simp
      smul_mem' := fun c _ hx ↦ by
        simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul] at hx ⊢; rw [hx] }
  have hproper : L ≠ ⊤ := by
    intro htop
    have hmem : (Pi.single i (1 : ℝ) : Fin N → ℝ) ∈ L := by rw [htop]; trivial
    simp only [L, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
      Set.mem_ofPred_eq, Pi.single_eq_same, Pi.single_eq_of_ne hij.symm] at hmem
    exact one_ne_zero hmem
  exact Measure.addHaar_submodule volume L hproper

/-- The non-injective locus `{x : Fin N → ℝ | ¬ Function.Injective x}` has Lebesgue measure zero. -/
private lemma volume_not_injective_eq_zero (N : ℕ) :
    volume {x : Fin N → ℝ | ¬ Function.Injective x} = 0 := by
  let idx : Set (Fin N × Fin N) := {p | p.1 ≠ p.2}
  have hsub : {x : Fin N → ℝ | ¬ Function.Injective x} ⊆
      ⋃ p ∈ idx, {x : Fin N → ℝ | x p.1 = x p.2} := by
    intro x hx
    simp only [Set.mem_ofPred_eq, Function.Injective, not_forall] at hx
    rcases hx with ⟨i, j, hxy, hij⟩
    exact Set.mem_biUnion (x := (i, j)) hij (by simpa using hxy)
  refine measure_mono_null hsub ?_
  rw [measure_biUnion_null_iff idx.to_countable]
  intro p hp
  exact volume_diag_eq_zero hp

/-- Every injective tuple `x : Fin N → ℝ` is sorted strictly decreasingly by a unique
permutation. -/
private lemma existsUnique_perm_strictAnti {N : ℕ} {x : Fin N → ℝ} (hx : Function.Injective x) :
    ∃! σ : Equiv.Perm (Fin N), StrictAnti (x ∘ σ) := by
  let σ₀ : Equiv.Perm (Fin N) := (Fin.revPerm (n := N)).trans (Tuple.sort x)
  have hanti : StrictAnti (x ∘ σ₀) := by
    have ha : Antitone (x ∘ σ₀) := fun i j hij ↦
      Tuple.monotone_sort x (Fin.rev_le_rev.mpr hij)
    exact ha.strictAnti_of_injective (hx.comp σ₀.injective)
  have hcard (τ : Equiv.Perm (Fin N)) (hτ : StrictAnti (x ∘ τ)) (i : Fin N) :
      (Finset.univ.filter fun k : Fin N ↦ x (τ i) < x k).card = i.val := by
    have hbij : Finset.univ.filter (fun k : Fin N ↦ x (τ i) < x k) =
        (Finset.Iio i).image τ := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_Iio]
      constructor
      · intro hk
        refine ⟨τ.symm k, ?_, τ.apply_symm_apply k⟩
        exact hτ.lt_iff_gt.mp (by simpa using hk)
      · rintro ⟨j, hj, rfl⟩
        exact hτ hj
    rw [hbij, Finset.card_image_of_injective _ τ.injective, Fin.card_Iio]
  refine ⟨σ₀, hanti, fun τ hτ ↦ ?_⟩
  ext i
  set j : Fin N := σ₀.symm (τ i)
  have hj_eq : σ₀ j = τ i := σ₀.apply_symm_apply (τ i)
  have hval : j.val = i.val := by
    rw [← hcard σ₀ hanti j, hj_eq, hcard τ hτ i]
  have hji : j = i := Fin.ext hval
  rw [← hj_eq, hji]

private lemma measurable_rescaled_gaussianEnsemble_two_eigenvalues (N : ℕ) :
    Measurable (fun g (i : Fin N) ↦ Real.sqrt ((N : ℝ) / 2) *
        (isHermitian_gaussianEnsemble 2 N g).eigenvalues₀
          (finCongr (Fintype.card_fin N).symm i)) := by
  have hcont_ge : Continuous (gaussianEnsemble 2 N) := by
    have heq : gaussianEnsemble 2 N =
        fun g ↦ ((Real.sqrt N)⁻¹ : ℝ) • unscaledGueMatrix N g :=
      funext (gaussianEnsemble_two_eq_smul_unscaled N)
    rw [heq]
    exact (continuous_const (y := ((Real.sqrt N)⁻¹ : ℝ))).smul (continuous_unscaledGueMatrix N)
  refine measurable_pi_iff.mpr fun i ↦ ?_
  exact measurable_const.mul ((continuous_apply _).comp (Matrix.continuous_eigenvalues₀.comp
    (Continuous.subtype_mk (f := gaussianEnsemble 2 N) hcont_ge
      (isHermitian_gaussianEnsemble 2 N)))).measurable

/-- **Symmetrization identity**: for any permutation-invariant measurable `F : (Fin N → ℝ) → ℝ≥0∞`,
the GUE expectation of `F` on the Hermite-rescaled eigenvalues equals the full-space integral
against the Hermite determinantal probability density `detDensity`. -/
theorem lintegral_gue_rescaled_eigenvalues_eq_detDensity (N : ℕ) (hN : 1 ≤ N)
    {F : (Fin N → ℝ) → ℝ≥0∞} (hF_meas : Measurable F)
    (hF_symm : ∀ (σ : Equiv.Perm (Fin N)) (x : Fin N → ℝ), F (x ∘ σ) = F x) :
    ∫⁻ g, F (fun i ↦ Real.sqrt ((N : ℝ) / 2) *
        (isHermitian_gaussianEnsemble 2 N g).eigenvalues₀
          (finCongr (Fintype.card_fin N).symm i)) ∂(gaussianMatrixMeasure N) =
      ∫⁻ x : Fin N → ℝ,
        ENNReal.ofReal (detDensity (fun j : Fin N ↦ TauCeti.hermiteFunction j.val) x) *
          F x ∂volume := by
  let ψ : Fin N → ℝ → ℝ := fun j ↦ TauCeti.hermiteFunction j.val
  have hmeas_res := measurable_rescaled_gaussianEnsemble_two_eigenvalues N
  have hS_meas : MeasurableSet {x : Fin N → ℝ | StrictAnti x} := by
    have : {x : Fin N → ℝ | StrictAnti x} =
        ⋂ i : Fin N, ⋂ j : Fin N, if i < j then {x | x j < x i} else Set.univ := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      constructor
      · intro h i j; split_ifs with hij
        · exact h hij
        · exact Set.mem_univ _
      · intro h i j hij; have := h i j; rwa [ite_eq_left hij] at this
    rw [this]
    refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ ?_
    split_ifs
    · exact measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply i)
    · exact MeasurableSet.univ
  have hdet_meas : Measurable (detDensity ψ) := measurable_detDensity_hermiteFunction N
  have hdens_meas : Measurable (fun x : Fin N → ℝ ↦
      {x : Fin N → ℝ | StrictAnti x}.indicator
        (fun x ↦ ENNReal.ofReal ((N.factorial : ℝ) * detDensity ψ x)) x) :=
    (ENNReal.measurable_ofReal.comp (measurable_const.mul hdet_meas)).indicator hS_meas
  rw [← lintegral_map hF_meas hmeas_res,
    map_rescaled_eigenvalues₀_gaussianEnsemble_two_eq_withDensity N hN]
  change ∫⁻ a : Fin N → ℝ, F a ∂(volume.withDensity fun x : Fin N → ℝ ↦
      {x : Fin N → ℝ | StrictAnti x}.indicator
        (fun x ↦ ENNReal.ofReal ((N.factorial : ℝ) * detDensity ψ x)) x) =
    ∫⁻ x : Fin N → ℝ, ENNReal.ofReal (detDensity ψ x) * F x ∂volume
  rw [lintegral_withDensity_eq_lintegral_mul₀ hdens_meas.aemeasurable hF_meas.aemeasurable]
  have hlhs_ind :
      ∫⁻ x : Fin N → ℝ,
        {x : Fin N → ℝ | StrictAnti x}.indicator
          (fun x ↦ ENNReal.ofReal ((N.factorial : ℝ) * detDensity ψ x)) x * F x ∂volume =
      (N.factorial : ℝ≥0∞) *
        ∫⁻ x in {x : Fin N → ℝ | StrictAnti x}, ENNReal.ofReal (detDensity ψ x) * F x ∂volume := by
    have h1 : (fun x : Fin N → ℝ ↦
          {x : Fin N → ℝ | StrictAnti x}.indicator
            (fun x ↦ ENNReal.ofReal ((N.factorial : ℝ) * detDensity ψ x)) x * F x) =
        {x : Fin N → ℝ | StrictAnti x}.indicator
          (fun x ↦ (N.factorial : ℝ≥0∞) * (ENNReal.ofReal (detDensity ψ x) * F x)) := by
      funext x
      by_cases hx : StrictAnti x
      · simp only [Set.mem_ofPred_eq, hx, Set.indicator_of_mem, ← mul_assoc]
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      · simp [hx]
    rw [h1, lintegral_indicator hS_meas,
      lintegral_const_mul' (N.factorial : ℝ≥0∞) _ (ENNReal.natCast_ne_top _)]
  simp only [Pi.mul_apply]
  rw [hlhs_ind]
  -- Partition `{x | Function.Injective x}` into the `N!` Weyl chambers `C σ`.
  let C : Equiv.Perm (Fin N) → Set (Fin N → ℝ) := fun σ ↦ {x | StrictAnti (x ∘ σ)}
  have hC_meas (σ : Equiv.Perm (Fin N)) : MeasurableSet (C σ) := by
    have hpre : C σ = (fun x : Fin N → ℝ ↦ x ∘ σ) ⁻¹' {x | StrictAnti x} := rfl
    rw [hpre]
    exact hS_meas.preimage (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (σ i))
  have hC_disj : Pairwise (Function.onFun Disjoint C) := by
    intro σ τ hne
    change Disjoint (C σ) (C τ)
    rw [Set.disjoint_left]
    intro x hσ hτ
    have hinj : Function.Injective x := fun a b hab ↦ by
      by_contra hne'
      have h1 : σ.symm a ≠ σ.symm b := fun h ↦ hne' (σ.symm.injective h)
      rcases lt_or_gt_of_ne h1 with hlt | hgt
      · have := hσ hlt; simp [hab] at this
      · have := hσ hgt; simp [hab] at this
    exact hne ((existsUnique_perm_strictAnti hinj).unique hσ hτ)
  have hC_union : (⋃ σ : Equiv.Perm (Fin N), C σ) = {x : Fin N → ℝ | Function.Injective x} := by
    ext x
    simp only [Set.mem_iUnion, C, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨σ, hσ⟩ a b hab
      by_contra hne
      have h1 : σ.symm a ≠ σ.symm b := fun h ↦ hne (σ.symm.injective h)
      rcases lt_or_gt_of_ne h1 with hlt | hgt
      · have := hσ hlt; simp [hab] at this
      · have := hσ hgt; simp [hab] at this
    · intro hx
      obtain ⟨σ, hσ, _⟩ := existsUnique_perm_strictAnti hx
      exact ⟨σ, hσ⟩
  have hC_each (σ : Equiv.Perm (Fin N)) :
      ∫⁻ x in C σ, ENNReal.ofReal (detDensity ψ x) * F x ∂volume =
        ∫⁻ x in {x : Fin N → ℝ | StrictAnti x},
          ENNReal.ofReal (detDensity ψ x) * F x ∂volume := by
    let e := MeasurableEquiv.piCongrLeft (fun _ : Fin N ↦ ℝ) σ
    have hmp : MeasurePreserving e volume volume :=
      volume_measurePreserving_piCongrLeft (fun _ : Fin N ↦ ℝ) σ
    have he_eq (x : Fin N → ℝ) : e x = x ∘ σ.symm := by
      ext j
      change Equiv.piCongrLeft (fun _ : Fin N ↦ ℝ) σ x j = x (σ.symm j)
      simpa using Equiv.piCongrLeft_apply_apply (fun _ : Fin N ↦ ℝ) σ x (σ.symm j)
    have hcomp_eq (x : Fin N → ℝ) : (e x) ∘ σ = x := by
      rw [he_eq x]; ext i; simp
    rw [← lintegral_indicator (hC_meas σ), ← lintegral_indicator hS_meas,
      ← hmp.lintegral_comp_emb e.measurableEmbedding]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : StrictAnti x
    · have hex : e x ∈ C σ := by
        change StrictAnti ((e x) ∘ σ); rw [hcomp_eq x]; exact hx
      rw [Set.indicator_of_mem hex, Set.indicator_of_mem (show x ∈ {x | StrictAnti x} from hx),
        he_eq x, detDensity_comp_perm ψ σ.symm x, hF_symm σ.symm x]
    · have hex : e x ∉ C σ := by
        change ¬ StrictAnti ((e x) ∘ σ); rw [hcomp_eq x]; exact hx
      rw [Set.indicator_of_notMem hex,
        Set.indicator_of_notMem (show x ∉ {x | StrictAnti x} from hx)]
  have hfull :
      ∫⁻ x : Fin N → ℝ, ENNReal.ofReal (detDensity ψ x) * F x ∂volume =
        ∫⁻ x in ⋃ σ : Equiv.Perm (Fin N), C σ,
          ENNReal.ofReal (detDensity ψ x) * F x ∂volume := by
    rw [hC_union]
    have hU_meas : MeasurableSet {x : Fin N → ℝ | Function.Injective x} := by
      rw [← hC_union]; exact MeasurableSet.iUnion hC_meas
    rw [← lintegral_indicator hU_meas]
    refine lintegral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr (volume_not_injective_eq_zero N)] with x hx
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_not] at hx
    symm
    exact Set.indicator_of_mem (show x ∈ {x : Fin N → ℝ | Function.Injective x} from hx) _
  rw [hfull, lintegral_iUnion hC_meas hC_disj]
  simp_rw [hC_each, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, nsmul_eq_mul]

/-- **Exact probability of any permutation-invariant GUE eigenvalue event** equals the integral of
the Hermite determinantal density `detDensity` over `E`. -/
theorem measure_gue_rescaled_eigenvalues_eq_detDensity (N : ℕ) (hN : 1 ≤ N)
    {E : Set (Fin N → ℝ)} (hE_meas : MeasurableSet E)
    (hE_symm : ∀ (σ : Equiv.Perm (Fin N)) (x : Fin N → ℝ), x ∘ σ ∈ E ↔ x ∈ E) :
    gaussianMatrixMeasure N {g | (fun i : Fin N ↦
        Real.sqrt ((N : ℝ) / 2) *
          (isHermitian_gaussianEnsemble 2 N g).eigenvalues₀
            (finCongr (Fintype.card_fin N).symm i)) ∈ E} =
      ∫⁻ x in E, ENNReal.ofReal
        (detDensity (fun j : Fin N ↦ TauCeti.hermiteFunction j.val) x) ∂volume := by
  let res : (Fin N × Fin N → ℝ) → (Fin N → ℝ) := fun g i ↦ Real.sqrt ((N : ℝ) / 2) *
      (isHermitian_gaussianEnsemble 2 N g).eigenvalues₀ (finCongr (Fintype.card_fin N).symm i)
  have h1 := lintegral_gue_rescaled_eigenvalues_eq_detDensity N hN
    (F := E.indicator (fun _ ↦ (1 : ℝ≥0∞))) (measurable_const.indicator hE_meas)
    (fun σ x ↦ by by_cases hx : x ∈ E <;> simp [hE_symm σ x, hx])
  have hlhs :
      ∫⁻ g, E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (res g) ∂(gaussianMatrixMeasure N) =
        gaussianMatrixMeasure N (res ⁻¹' E) := by
    have hmeas_res : Measurable res := measurable_rescaled_gaussianEnsemble_two_eigenvalues N
    have hEq : (fun g ↦ E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (res g)) =
        (res ⁻¹' E).indicator (fun _ ↦ 1) := by
      funext g
      by_cases hg : res g ∈ E
      · rw [Set.indicator_of_mem hg, Set.indicator_of_mem (show g ∈ res ⁻¹' E from hg)]
      · rw [Set.indicator_of_notMem hg, Set.indicator_of_notMem (show g ∉ res ⁻¹' E from hg)]
    rw [hEq, lintegral_indicator (hmeas_res hE_meas), setLIntegral_one]
  have hrhs :
      ∫⁻ x : Fin N → ℝ,
        ENNReal.ofReal (detDensity (fun j : Fin N ↦ TauCeti.hermiteFunction j.val) x) *
          E.indicator (fun _ ↦ (1 : ℝ≥0∞)) x ∂volume =
      ∫⁻ x in E, ENNReal.ofReal
        (detDensity (fun j : Fin N ↦ TauCeti.hermiteFunction j.val) x) ∂volume := by
    rw [← lintegral_indicator hE_meas]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : x ∈ E <;> simp [hx]
  exact hlhs.symm.trans (h1.trans hrhs)

/-- Real-valued probability of any permutation-invariant GUE eigenvalue event equals the Bochner
integral of `E.indicator (detDensity (fun j : Fin N ↦ TauCeti.hermiteFunction j.val))`. -/
theorem measureReal_gue_rescaled_eigenvalues_eq_integral_detDensity (N : ℕ) (hN : 1 ≤ N)
    {E : Set (Fin N → ℝ)} (hE_meas : MeasurableSet E)
    (hE_symm : ∀ (σ : Equiv.Perm (Fin N)) (x : Fin N → ℝ), x ∘ σ ∈ E ↔ x ∈ E) :
    (gaussianMatrixMeasure N).real {g | (fun i : Fin N ↦
        Real.sqrt ((N : ℝ) / 2) *
          (isHermitian_gaussianEnsemble 2 N g).eigenvalues₀
            (finCongr (Fintype.card_fin N).symm i)) ∈ E} =
      ∫ x : Fin N → ℝ, E.indicator
        (detDensity (fun j : Fin N ↦ TauCeti.hermiteFunction j.val)) x ∂volume := by
  let ψ : Fin N → ℝ → ℝ := fun j ↦ TauCeti.hermiteFunction j.val
  rw [Measure.real, measure_gue_rescaled_eigenvalues_eq_detDensity N hN hE_meas hE_symm]
  have hdet_meas : Measurable (detDensity ψ) := measurable_detDensity_hermiteFunction N
  change (∫⁻ x in E, ENNReal.ofReal (detDensity ψ x) ∂volume).toReal =
    ∫ x : Fin N → ℝ, E.indicator (detDensity ψ) x ∂volume
  rw [integral_eq_lintegral_of_nonneg_ae
    (.of_forall fun x ↦ Set.indicator_nonneg (fun y _ ↦ detDensity_nonneg ψ y) x)
    (hdet_meas.indicator hE_meas).aestronglyMeasurable]
  congr 1
  rw [← lintegral_indicator hE_meas]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : x ∈ E <;> simp [hx]

end ProbabilityTheory
