module

public import PaperLib.Order.Partition.Pairing
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.Permanent
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.Matrix.PosDef
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Basic
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Linear
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Multivariate
import Mathlib.Algebra.Group.Pointwise.Set.Basic

/-!
# General Complex Wick Identities and Complex-Symmetric Gaussian Integrals

This module develops the multivariate standard real Gaussian product measure
`ProbabilityTheory.stdRealGaussianPi`, the arbitrary-order complex Wick/Isserlis moment formula and
its bipartite permanent specialization, and the complex-symmetric multivariate Gaussian integral
formula for matrices with positive-definite real part.

## Main declarations

- **Standard real Gaussian product measure**: `ProbabilityTheory.stdRealGaussianPi`,
  `stdRealGaussianPi_def`, `instIsProbabilityMeasureStdRealGaussianPi`,
  `integrable_prod_linForm_stdRealGaussianPi`, `integrable_exp_half_sq_add_sq_stdRealGaussianPi`,
  `integral_exp_half_sq_add_sq_stdRealGaussianPi`,
  `integrable_exp_sum_half_sq_add_sq_stdRealGaussianPi`,
  `integral_exp_sum_half_sq_add_sq_stdRealGaussianPi`.
- **General complex Wick / Isserlis formula & permanent**: `ProbabilityTheory.linForm`,
  `linForm_def`, `linForm_apply`, `ProbabilityTheory.pairCov`, `pairCov_def`, `pairCov_apply`,
  `pairCov_comm`, `ProbabilityTheory.blockPairCov`, `blockPairCov_def`, `blockPairCov_pair`,
  `integral_prod_linForm_stdRealGaussianPi_of_odd`, `integral_prod_linForm_stdRealGaussianPi_even`,
  `card_isPairing_fin_two_mul`, `integral_mul_prod_linForm_eq_zero_of_card_ne`,
  `integral_mul_prod_linForm_eq_permanent`.
- **Complex-symmetric Gaussian integrals**: `Matrix.HasPosDefRealPart`, `hasPosDefRealPart_def`,
  `hasPosDefRealPart_iff`, `hasPosDefRealPart_one_sub_of_l2_opNorm_lt_one`,
  `HasPosDefRealPart.exists_congruence_diagonal`, `HasPosDefRealPart.det_ne_zero`,
  `HasPosDefRealPart.isSymm_inv`, `Matrix.gaussianDetInvSqrt`, `gaussianDetInvSqrt_def`,
  `HasPosDefRealPart.integrable_cexp_neg_half_quadForm_add_linear`,
  `HasPosDefRealPart.integral_cexp_neg_half_quadForm_add_linear`,
  `HasPosDefRealPart.gaussianDetInvSqrt_sq`, `HasPosDefRealPart.gaussianDetInvSqrt_ne_zero`,
  `gaussianDetInvSqrt_one`, `PosDef.gaussianDetInvSqrt_map_ofReal`,
  `ProbabilityTheory.integral_cexp_linear_add_half_sq_stdRealGaussianPi`,
  `ProbabilityTheory.integral_cexp_linear_sub_half_sq_stdRealGaussianPi`.
- **Non-vacuity & sharpness witnesses**: `Matrix.hasPosDefRealPart_one_add_I_fin_two`,
  `Matrix.not_hasPosDefRealPart_neg_one_fin_two`, `Matrix.gaussianDetInvSqrt_two_smul_one_fin_two`,
  `ProbabilityTheory.wick_fourth_moment_stdRealGaussianPi_one`.
-/

@[expose] public section
open scoped Pointwise

open Finset MeasureTheory Matrix
open scoped BigOperators Nat Real

namespace ProbabilityTheory

/-! ### 1. Standard Real Gaussian Product Measure -/

section StdRealGaussianPi

/-- The standard `r`-dimensional real Gaussian product measure
`Measure.pi (fun _ : Fin r ↦ gaussianReal 0 1)` on `Fin r → ℝ`. -/
noncomputable def stdRealGaussianPi (r : ℕ) : Measure (Fin r → ℝ) :=
  Measure.pi (fun _ : Fin r ↦ gaussianReal 0 1)

theorem stdRealGaussianPi_def (r : ℕ) :
    stdRealGaussianPi r = Measure.pi (fun _ : Fin r ↦ gaussianReal 0 1) := rfl

/-- `stdRealGaussianPi r` is a probability measure on `Fin r → ℝ`. -/
instance instIsProbabilityMeasureStdRealGaussianPi (r : ℕ) :
    IsProbabilityMeasure (stdRealGaussianPi r) := by
  rw [stdRealGaussianPi_def]
  infer_instance

private lemma lintegral_fin_prod_volume_eq_prod :
    ∀ {r : ℕ} (f : Fin r → ℝ → ENNReal), (∀ i, Measurable (f i)) →
      ∫⁻ x : Fin r → ℝ, ∏ i, f i (x i) = ∏ i, ∫⁻ x : ℝ, f i x
  | 0, _, _ => by
      simp only [Finset.univ_eq_empty, Finset.prod_empty, lintegral_const, one_mul]
      exact Measure.pi_empty_univ (fun _ : Fin 0 ↦ (volume : Measure ℝ))
  | r + 1, f, hf => by
    have hmp := (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (r + 1) ↦ ℝ) 0).symm
    rw [← hmp.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
    have hrew : (fun p : ℝ × (Fin r → ℝ) ↦
        ∏ i : Fin (r + 1), f i ((MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) 0).symm p i)) =
        fun p ↦ f 0 p.1 * ∏ j : Fin r, f j.succ (p.2 j) := by
      ext p; simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.prod_univ_succ]
    rw [hrew, Measure.volume_eq_prod, lintegral_prod_mul (f := f 0)
      (g := fun y : Fin r → ℝ ↦ ∏ j : Fin r, f j.succ (y j)) (hf 0).aemeasurable
      (Measurable.aemeasurable (Finset.measurable_prod _ fun j _ ↦
        (hf j.succ).comp (measurable_pi_apply j))),
      lintegral_fin_prod_volume_eq_prod (fun j ↦ f j.succ) (fun j ↦ hf j.succ),
      Fin.prod_univ_succ]

private lemma stdRealGaussianPi_eq_withDensity (r : ℕ) :
    stdRealGaussianPi r = volume.withDensity (fun x : Fin r → ℝ ↦
        ∏ a : Fin r, ENNReal.ofReal (gaussianPDFReal 0 1 (x a))) := by
  rw [stdRealGaussianPi_def]
  refine Measure.pi_eq (μ := fun _ : Fin r ↦ gaussianReal 0 1) fun s hs ↦ ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
    ← lintegral_indicator (MeasurableSet.univ_pi hs)]
  have hind : ∀ x : Fin r → ℝ,
      (Set.univ.pi s).indicator (fun x ↦ ∏ a, ENNReal.ofReal (gaussianPDFReal 0 1 (x a))) x =
      ∏ a, (s a).indicator (fun t ↦ ENNReal.ofReal (gaussianPDFReal 0 1 t)) (x a) := fun x ↦ by
    by_cases hx : x ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hx]
      exact Finset.prod_congr rfl fun a _ ↦
        (Set.indicator_of_mem (hx a (Set.mem_univ a))
          (fun t ↦ ENNReal.ofReal (gaussianPDFReal 0 1 t))).symm
    · rw [Set.indicator_of_notMem hx]
      obtain ⟨a, ha⟩ := by simpa only [Set.mem_univ_pi, not_forall] using hx
      exact (Finset.prod_eq_zero (Finset.mem_univ a) (Set.indicator_of_notMem ha _)).symm
  simp_rw [hind]
  rw [lintegral_fin_prod_volume_eq_prod _ fun a ↦
    (measurable_gaussianPDFReal 0 1).ennreal_ofReal.indicator (hs a)]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  rw [lintegral_indicator (hs a), gaussianReal_of_var_ne_zero 0 one_ne_zero,
    withDensity_apply _ (hs a)]
  exact setLIntegral_congr_fun (hs a) fun t _ ↦ by simp [gaussianPDF]

private lemma integrable_abs_pow_gaussianReal (k : ℕ) :
    Integrable (fun x : ℝ ↦ |x| ^ k) (gaussianReal 0 1) := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · simpa [id, Real.norm_eq_abs] using
      (memLp_id_gaussianReal' (μ := 0) (v := 1) (k : ENNReal) (by simp)).integrable_norm_pow hk

private lemma integrable_prod_coord_stdRealGaussianPi {r m : ℕ} (idx : Fin m → Fin r) :
    Integrable (fun g : Fin r → ℝ ↦ ∏ j : Fin m, (g (idx j) : ℂ)) (stdRealGaussianPi r) := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  have hcont : Continuous (fun g : Fin r → ℝ ↦ ∏ j : Fin m, (g (idx j) : ℂ)) := by fun_prop
  have hdom : Integrable (fun g : Fin r → ℝ ↦ ∑ j : Fin m, |g (idx j)| ^ m)
      (stdRealGaussianPi r) :=
    integrable_finsetSum Finset.univ fun j _ ↦ by
      rw [stdRealGaussianPi_def]
      exact (MeasureTheory.measurePreserving_eval (fun _ : Fin r ↦ gaussianReal 0 1)
        (idx j)).integrable_comp_of_integrable (integrable_abs_pow_gaussianReal m)
  refine hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun g ↦ ?_)
  rw [norm_prod]; simp only [Complex.norm_real, Real.norm_eq_abs]
  have hsum_nn : (0 : ℝ) ≤ ∑ k : Fin m, |g (idx k)| ^ m :=
    Finset.sum_nonneg fun k _ ↦ by positivity
  calc ∏ j : Fin m, |g (idx j)|
      ≤ ∏ _j : Fin m, (∑ k : Fin m, |g (idx k)| ^ m) ^ (1 / (m : ℝ)) := by
        gcongr with j _
        have h1 : |g (idx j)| ^ m ≤ ∑ k : Fin m, |g (idx k)| ^ m :=
          Finset.single_le_sum (f := fun k : Fin m ↦ |g (idx k)| ^ m)
            (fun _ _ ↦ by positivity) (Finset.mem_univ j)
        have h2 := Real.rpow_le_rpow (by positivity) h1 (show (0 : ℝ) ≤ 1 / (m : ℝ) by positivity)
        rwa [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _),
          mul_one_div_cancel (Nat.cast_ne_zero.mpr hm), Real.rpow_one] at h2
    _ = ((∑ k : Fin m, |g (idx k)| ^ m) ^ (1 / (m : ℝ))) ^ m := by simp [Finset.prod_const]
    _ = ∑ k : Fin m, |g (idx k)| ^ m := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hsum_nn,
          one_div_mul_cancel (Nat.cast_ne_zero.mpr hm), Real.rpow_one]

/-- Complex linear functional `g ↦ ∑ a, c j a * g a` of a real Gaussian vector `g : Fin r → ℝ`. -/
def linForm {m r : ℕ} (c : Fin m → Fin r → ℂ) (j : Fin m) (g : Fin r → ℝ) : ℂ :=
  ∑ a : Fin r, c j a * (g a : ℂ)

theorem linForm_def {m r : ℕ} (c : Fin m → Fin r → ℂ) (j : Fin m) :
    linForm c j = fun g ↦ ∑ a : Fin r, c j a * (g a : ℂ) := rfl

@[simp, grind =]
theorem linForm_apply {m r : ℕ} (c : Fin m → Fin r → ℂ) (j : Fin m) (g : Fin r → ℝ) :
    linForm c j g = ∑ a : Fin r, c j a * (g a : ℂ) := rfl

/-- Any finite product of complex linear functionals of a standard real Gaussian vector is
integrable under `stdRealGaussianPi r`. -/
theorem integrable_prod_linForm_stdRealGaussianPi {m r : ℕ} (c : Fin m → Fin r → ℂ) :
    Integrable (fun g : Fin r → ℝ ↦ ∏ j : Fin m, linForm c j g) (stdRealGaussianPi r) := by
  have hexp : (fun g : Fin r → ℝ ↦ ∏ j : Fin m, linForm c j g) =
      fun g ↦ ∑ idx : Fin m → Fin r, (∏ j, c j (idx j)) * ∏ j, (g (idx j) : ℂ) := by
    ext g; simp only [linForm_apply, Fintype.prod_sum]
    exact Finset.sum_congr rfl fun idx _ ↦ Finset.prod_mul_distrib
  rw [hexp]
  exact integrable_finsetSum Finset.univ fun idx _ ↦
    (integrable_prod_coord_stdRealGaussianPi idx).const_mul _

private lemma integrable_prod_finset_linForm_stdRealGaussianPi {α : Type*} {r : ℕ}
    (s : Finset α) (c : α → Fin r → ℂ) :
    Integrable (fun g : Fin r → ℝ ↦ ∏ j ∈ s, ∑ a : Fin r, c j a * (g a : ℂ))
      (stdRealGaussianPi r) := by
  classical
  let e : Fin #s ≃ s := (Finset.equivFin s).symm
  refine (integrable_prod_linForm_stdRealGaussianPi (fun k : Fin #s ↦ c (e k).val)).congr
    (ae_of_all _ fun g ↦ ?_)
  simp only [linForm_apply]
  rw [← Finset.prod_attach s (fun j ↦ ∑ a : Fin r, c j a * (g a : ℂ))]
  exact Fintype.prod_equiv e _ _ fun _ ↦ rfl

private lemma exp_half_sq_density_eq (a : ℝ) (g : Fin 2 → ℝ) :
    (∏ i : Fin 2, ENNReal.ofReal (gaussianPDFReal 0 1 (g i))).toReal •
      Real.exp (a * (g 0 ^ 2 + g 1 ^ 2) / 2) =
    (Real.sqrt (2 * π))⁻¹ ^ 2 *
      ∏ i : Fin 2, Real.exp (-((1 - a) / 2) * (g i) ^ 2) := by
  rw [ENNReal.toReal_prod]
  simp only [smul_eq_mul, Fin.prod_univ_two]
  rw [ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 (g 0)),
    ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 (g 1)),
    TauCeti.Probability.gaussianPDFReal_zero_one, TauCeti.Probability.gaussianPDFReal_zero_one]
  rw [show (√(2 * π))⁻¹ * Real.exp (-(g 0 ^ 2 / 2)) *
      ((√(2 * π))⁻¹ * Real.exp (-(g 1 ^ 2 / 2))) * Real.exp (a * (g 0 ^ 2 + g 1 ^ 2) / 2) =
      (√(2 * π))⁻¹ ^ 2 * (Real.exp (-(g 0 ^ 2 / 2)) * Real.exp (-(g 1 ^ 2 / 2)) *
        Real.exp (a * (g 0 ^ 2 + g 1 ^ 2) / 2)) by ring,
    ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  congr 2; ring

/-- For `a < 1`, the function `g ↦ exp (a * (g 0 ^ 2 + g 1 ^ 2) / 2)` is integrable under
`stdRealGaussianPi 2`. -/
theorem integrable_exp_half_sq_add_sq_stdRealGaussianPi {a : ℝ} (ha : a < 1) :
    Integrable (fun g : Fin 2 → ℝ ↦ Real.exp (a * (g 0 ^ 2 + g 1 ^ 2) / 2))
      (stdRealGaussianPi 2) := by
  rw [stdRealGaussianPi_eq_withDensity,
    integrable_withDensity_iff_integrable_smul'
      (by fun_prop) (ae_of_all _ fun _ ↦ ENNReal.prod_lt_top fun _ _ ↦ ENNReal.ofReal_lt_top)]
  exact ((Integrable.fintype_prod (f := fun (_ : Fin 2) (x : ℝ) ↦ Real.exp (-((1 - a) / 2) * x ^ 2))
    (fun _ ↦ integrable_exp_neg_mul_sq (by linarith))).const_mul ((Real.sqrt (2 * π))⁻¹ ^ 2)).congr
      (ae_of_all _ fun g ↦ (exp_half_sq_density_eq a g).symm)

/-- Complex chi-squared / exponential moment identity on `stdRealGaussianPi 2`: for `a < 1`,
`∫ g, exp (a * (g 0 ^ 2 + g 1 ^ 2) / 2) ∂(stdRealGaussianPi 2) = (1 - a)⁻¹`. -/
theorem integral_exp_half_sq_add_sq_stdRealGaussianPi {a : ℝ} (ha : a < 1) :
    ∫ g : Fin 2 → ℝ, Real.exp (a * (g 0 ^ 2 + g 1 ^ 2) / 2) ∂(stdRealGaussianPi 2) =
      (1 - a)⁻¹ := by
  have hpos : 0 < 1 - a := by linarith
  rw [stdRealGaussianPi_eq_withDensity,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (ae_of_all _ fun _ ↦ ENNReal.prod_lt_top fun _ _ ↦ ENNReal.ofReal_lt_top)]
  simp_rw [exp_half_sq_density_eq]
  rw [integral_const_mul, integral_fintype_prod_volume_eq_prod
    (f := fun (_ : Fin 2) (x : ℝ) ↦ Real.exp (-((1 - a) / 2) * x ^ 2))]
  simp only [Fin.prod_univ_two, integral_gaussian]
  rw [← sq, Real.sq_sqrt (by positivity), inv_pow, Real.sq_sqrt (by positivity)]
  field_simp [Real.pi_ne_zero, hpos.ne']

/-- Product-form integrability of `g ↦ exp (∑ k, a k * (g k 0 ^ 2 + g k 1 ^ 2) / 2)` under the
product measure `Measure.pi (fun _ : Fin r ↦ stdRealGaussianPi 2)` whenever `∀ k, a k < 1`. -/
theorem integrable_exp_sum_half_sq_add_sq_stdRealGaussianPi {r : ℕ} {a : Fin r → ℝ}
    (ha : ∀ k, a k < 1) :
    Integrable
      (fun g : Fin r → Fin 2 → ℝ ↦ Real.exp (∑ k : Fin r, a k * (g k 0 ^ 2 + g k 1 ^ 2) / 2))
      (Measure.pi fun _ : Fin r ↦ stdRealGaussianPi 2) := by
  simp_rw [Real.exp_sum]
  exact Integrable.fintype_prod
    (f := fun k (x : Fin 2 → ℝ) ↦ Real.exp (a k * (x 0 ^ 2 + x 1 ^ 2) / 2))
    (fun k ↦ integrable_exp_half_sq_add_sq_stdRealGaussianPi (ha k))

/-- Product-form exponential moment identity: for `a : Fin r → ℝ` with `∀ k, a k < 1`,
`∫ g, exp (∑ k, a k * (g k 0 ^ 2 + g k 1 ^ 2) / 2) = ∏ k, (1 - a k)⁻¹`. -/
theorem integral_exp_sum_half_sq_add_sq_stdRealGaussianPi {r : ℕ} {a : Fin r → ℝ}
    (ha : ∀ k, a k < 1) :
    ∫ g : Fin r → Fin 2 → ℝ,
        Real.exp (∑ k : Fin r, a k * (g k 0 ^ 2 + g k 1 ^ 2) / 2)
      ∂(Measure.pi fun _ : Fin r ↦ stdRealGaussianPi 2) =
      ∏ k : Fin r, (1 - a k)⁻¹ := by
  simp_rw [Real.exp_sum]
  rw [integral_fintype_prod_eq_prod
    (f := fun k (x : Fin 2 → ℝ) ↦ Real.exp (a k * (x 0 ^ 2 + x 1 ^ 2) / 2))]
  exact Finset.prod_congr rfl fun k _ ↦ integral_exp_half_sq_add_sq_stdRealGaussianPi (ha k)

end StdRealGaussianPi

/-! ### 2. General Complex Wick Identities and Bipartite Permanent -/

section WickComplex

/-- Pairwise bilinear covariance `∑ a, c i a * c j a` of two complex coefficient vectors. -/
def pairCov {α : Type*} {r : ℕ} (c : α → Fin r → ℂ) (i j : α) : ℂ :=
  ∑ a : Fin r, c i a * c j a

theorem pairCov_def {α : Type*} {r : ℕ} (c : α → Fin r → ℂ) (i j : α) :
    pairCov c i j = ∑ a : Fin r, c i a * c j a := rfl

@[simp, grind =]
theorem pairCov_apply {α : Type*} {r : ℕ} (c : α → Fin r → ℂ) (i j : α) :
    pairCov c i j = ∑ a : Fin r, c i a * c j a := rfl

/-- Symmetry of the bilinear pair covariance: `pairCov c i j = pairCov c j i`. -/
theorem pairCov_comm {α : Type*} {r : ℕ} (c : α → Fin r → ℂ) (i j : α) :
    pairCov c i j = pairCov c j i := by
  simp only [pairCov_apply, mul_comm]

/-- Pair covariance evaluated on a 2-element block `B : Finset α`, returning `pairCov c i j`
when `B = {i, j}` with `i ≠ j` and `0` otherwise. -/
noncomputable def blockPairCov {α : Type*} {r : ℕ} (c : α → Fin r → ℂ) (B : Finset α) : ℂ :=
  (1 / 2 : ℂ) * ∑ p ∈ B.offDiag, pairCov c p.1 p.2

theorem blockPairCov_def {α : Type*} {r : ℕ} (c : α → Fin r → ℂ) (B : Finset α) :
    blockPairCov c B = (1 / 2 : ℂ) * ∑ p ∈ B.offDiag, pairCov c p.1 p.2 := rfl

/-- On any two-element finset `{i, j}` with `i ≠ j`, `blockPairCov c {i, j} = pairCov c i j`. -/
@[simp, grind =]
theorem blockPairCov_pair {α : Type*} [DecidableEq α] {r : ℕ}
    (c : α → Fin r → ℂ) {i j : α} (hij : i ≠ j) :
    blockPairCov c {i, j} = pairCov c i j := by
  rw [blockPairCov_def]
  have hoff : ({i, j} : Finset α).offDiag = {(i, j), (j, i)} := by
    ext ⟨u, v⟩
    simp only [Finset.mem_offDiag, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    grind
  rw [hoff, Finset.sum_pair (fun h ↦ hij (Prod.mk.inj h).1), pairCov_comm c j i]; ring

private lemma measurePreserving_neg_stdRealGaussianPi (r : ℕ) :
    MeasurePreserving (fun g : Fin r → ℝ ↦ -g) (stdRealGaussianPi r) (stdRealGaussianPi r) := by
  rw [stdRealGaussianPi_def]; refine ⟨measurable_neg, Eq.symm <| Measure.pi_eq fun s hs ↦ ?_⟩
  rw [Measure.map_apply measurable_neg (MeasurableSet.univ_pi hs),
    show (fun g : Fin r → ℝ ↦ -g) ⁻¹' Set.univ.pi s = Set.univ.pi (fun i ↦ -s i) by
      ext g; simp [Set.mem_neg], Measure.pi_pi]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have h1 : (gaussianReal 0 1).map (fun x : ℝ ↦ -x) = gaussianReal 0 1 := by
    rw [gaussianReal_map_neg, neg_zero]
  conv_rhs => rw [← h1]
  rw [Measure.map_apply measurable_neg (hs i)]; rfl

private lemma integral_prod_finset_linForm_of_odd_card {α : Type*} {r : ℕ}
    (s : Finset α) (hs : Odd #s) (c : α → Fin r → ℂ) :
    ∫ g : Fin r → ℝ, (∏ j ∈ s, ∑ a : Fin r, c j a * (g a : ℂ)) ∂(stdRealGaussianPi r) = 0 := by
  have hneg :
      ∫ g : Fin r → ℝ, (∏ j ∈ s, ∑ a : Fin r, c j a * (g a : ℂ)) ∂(stdRealGaussianPi r) =
      ∫ g : Fin r → ℝ, (∏ j ∈ s, ∑ a : Fin r, c j a * ((-g) a : ℂ)) ∂(stdRealGaussianPi r) := by
    simpa [Function.comp_def] using
      ((measurePreserving_neg_stdRealGaussianPi r).integral_comp
        (MeasurableEquiv.neg (Fin r → ℝ)).measurableEmbedding
        (fun g : Fin r → ℝ ↦ ∏ j ∈ s, ∑ a : Fin r, c j a * (g a : ℂ))).symm
  have hsign : ∀ g : Fin r → ℝ,
      (∏ j ∈ s, ∑ a : Fin r, c j a * ((-g) a : ℂ)) =
        -(∏ j ∈ s, ∑ a : Fin r, c j a * (g a : ℂ)) := fun g ↦ by
    have hterm : ∀ j ∈ s, (∑ a : Fin r, c j a * ((-g) a : ℂ)) =
        -(∑ a : Fin r, c j a * (g a : ℂ)) := fun j _ ↦ by
      simp [Pi.neg_apply, Finset.sum_neg_distrib]
    rw [Finset.prod_congr rfl hterm, Finset.prod_neg, hs.neg_one_pow, neg_one_mul]
  simp_rw [hsign, integral_neg] at hneg
  exact CharZero.eq_neg_self_iff.mp hneg

/-- **Wick's odd-moment vanishing**: for any `E : ℕ` and complex coefficients
`c : Fin (2 * E + 1) → Fin r → ℂ`, the expectation of the product of `2 * E + 1` complex linear
functionals under `stdRealGaussianPi r` is zero. -/
theorem integral_prod_linForm_stdRealGaussianPi_of_odd {E r : ℕ}
    (c : Fin (2 * E + 1) → Fin r → ℂ) :
    ∫ g : Fin r → ℝ, (∏ j : Fin (2 * E + 1), linForm c j g) ∂(stdRealGaussianPi r) = 0 := by
  simpa only [linForm_apply] using
    integral_prod_finset_linForm_of_odd_card Finset.univ (by simp) c

private lemma integrable_coord_mul_prod_linForm {α : Type*} {r : ℕ}
    (s : Finset α) (c : α → Fin r → ℂ) (a : Fin r) :
    Integrable (fun g : Fin r → ℝ ↦ (g a : ℂ) * ∏ j ∈ s, ∑ b : Fin r, c j b * (g b : ℂ))
      (stdRealGaussianPi r) := by
  classical
  let cext : Option α → Fin r → ℂ := fun o b ↦
    match o with | none => if b = a then 1 else 0 | some j => c j b
  refine (integrable_prod_finset_linForm_stdRealGaussianPi (insert none (s.image some)) cext).congr
    (ae_of_all _ fun g ↦ ?_)
  dsimp only
  rw [Finset.prod_insert (by simp), Finset.prod_image (fun _ _ _ _ h ↦ Option.some_injective _ h)]
  simp [cext]

private lemma integrable_pow_mul_prod_affine_gaussianReal {α : Type*} (t : Finset α) (p : ℕ)
    (u v : α → ℂ) :
    Integrable (fun x : ℝ ↦ (x : ℂ) ^ p * ∏ j ∈ t, (u j * (x : ℂ) + v j)) (gaussianReal 0 1) := by
  let M : ℝ := 1 + ∑ j ∈ t, (‖u j‖ + ‖v j‖)
  have hdom : Integrable (fun x : ℝ ↦ M ^ #t * (1 + |x|) ^ (p + #t)) (gaussianReal 0 1) := by
    rw [show (fun x : ℝ ↦ M ^ #t * (1 + |x|) ^ (p + #t)) =
        fun x ↦ ∑ k ∈ Finset.range (p + #t + 1), (M ^ #t * ((p + #t).choose k : ℝ)) * |x| ^ k by
      ext x; rw [add_comm (1 : ℝ) |x|, add_pow |x| 1 (p + #t), Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring]
    exact integrable_finsetSum _ fun k _ ↦ (integrable_abs_pow_gaussianReal k).const_mul _
  refine hdom.mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, norm_prod]
  have hprod : ∏ j ∈ t, ‖u j * (x : ℂ) + v j‖ ≤ (M * (1 + |x|)) ^ #t := by
    calc ∏ j ∈ t, ‖u j * (x : ℂ) + v j‖ ≤ ∏ _j ∈ t, (M * (1 + |x|)) := by
          gcongr with j hj
          have h1 : ‖u j * (x : ℂ) + v j‖ ≤ ‖u j‖ * |x| + ‖v j‖ :=
            (norm_add_le _ _).trans (by simp [Complex.norm_real, Real.norm_eq_abs])
          have hjM : ‖u j‖ + ‖v j‖ ≤ M := by
            have := Finset.single_le_sum (f := fun i ↦ ‖u i‖ + ‖v i‖) (fun _ _ ↦ by positivity) hj
            linarith
          nlinarith [abs_nonneg x, norm_nonneg (u j), norm_nonneg (v j)]
      _ = (M * (1 + |x|)) ^ #t := by simp [Finset.prod_const]
  calc |x| ^ p * ∏ j ∈ t, ‖u j * (x : ℂ) + v j‖
      ≤ (1 + |x|) ^ p * (M * (1 + |x|)) ^ #t :=
        mul_le_mul (by gcongr; linarith) hprod
          (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (by positivity)
    _ = M ^ #t * (1 + |x|) ^ (p + #t) := by rw [mul_pow, pow_add]; ring

private lemma integral_coord_mul_prod_linForm_stdRealGaussianPi {α : Type*} [DecidableEq α] {r : ℕ}
    (s : Finset α) (c : α → Fin r → ℂ) (a : Fin r) :
    ∫ g : Fin r → ℝ, (g a : ℂ) * (∏ j ∈ s, ∑ b : Fin r, c j b * (g b : ℂ))
        ∂(stdRealGaussianPi r) =
      ∑ y ∈ s, c y a *
        ∫ g : Fin r → ℝ, (∏ j ∈ s.erase y, ∑ b : Fin r, c j b * (g b : ℂ))
          ∂(stdRealGaussianPi r) := by
  cases r with
  | zero => exact Fin.elim0 a
  | succ r' =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r' + 1) ↦ ℝ) a
    have hmp : MeasurePreserving e.symm
        ((gaussianReal 0 1).prod (Measure.pi fun _ : Fin r' ↦ gaussianReal 0 1))
        (stdRealGaussianPi (r' + 1)) := by
      rw [stdRealGaussianPi_def]
      exact (MeasureTheory.measurePreserving_piFinSuccAbove
        (fun _ : Fin (r' + 1) ↦ gaussianReal 0 1) a).symm
    let Φ : (Fin (r' + 1) → ℝ) → ℂ := fun g ↦
      (g a : ℂ) * ∏ j ∈ s, ∑ b : Fin (r' + 1), c j b * (g b : ℂ)
    have hlhs : ∫ g, Φ g ∂(stdRealGaussianPi (r' + 1)) =
        ∫ y : Fin r' → ℝ, ∫ x : ℝ, Φ (e.symm (x, y)) ∂(gaussianReal 0 1)
          ∂(Measure.pi fun _ : Fin r' ↦ gaussianReal 0 1) := by
      rw [← hmp.integral_comp e.symm.measurableEmbedding Φ]
      exact integral_prod_symm _
        (hmp.integrable_comp_of_integrable (integrable_coord_mul_prod_linForm s c a))
    have hinner : ∀ y : Fin r' → ℝ,
        ∫ x : ℝ, Φ (e.symm (x, y)) ∂(gaussianReal 0 1) =
          ∑ k ∈ s, c k a *
            ∫ x : ℝ, (∏ j ∈ s.erase k, ∑ b : Fin (r' + 1), c j b * (e.symm (x, y) b : ℂ))
              ∂(gaussianReal 0 1) := fun y ↦ by
      let v : α → ℂ := fun j ↦ ∑ b ∈ Finset.univ.erase a, c j b * (e.symm (0, y) b : ℂ)
      have haff : ∀ j : α, ∀ t : ℝ,
          ∑ b : Fin (r' + 1), c j b * (e.symm (t, y) b : ℂ) = c j a * (t : ℂ) + v j := fun j t ↦ by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
        simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
          Equiv.coe_fn_mk, Fin.insertNth_apply_same]
        congr 1; refine Finset.sum_congr rfl fun b hb ↦ ?_
        obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq (Finset.mem_erase.mp hb).1; simp [e]
      let F : ℝ → ℂ := fun x ↦ ∏ j ∈ s, (c j a * (x : ℂ) + v j)
      have hF_deriv : ∀ x : ℝ, HasDerivAt F
          (∑ k ∈ s, c k a * ∏ j ∈ s.erase k, (c j a * (x : ℂ) + v j)) x := fun x ↦
        (HasDerivAt.fun_finsetProd (u := s) (f := fun j (t : ℝ) ↦ c j a * (t : ℂ) + v j)
          (f' := fun j ↦ c j a) (x := x) fun j _ ↦ by
            simpa using
              (Complex.ofRealCLM.hasDerivAt.const_mul (c j a)).add_const (v j)).congr_deriv
          (Finset.sum_congr rfl fun k _ ↦ by simp [smul_eq_mul, mul_comm])
      have hF_eq : deriv F =
          fun x : ℝ ↦ ∑ k ∈ s, c k a * ∏ j ∈ s.erase k, (c j a * (x : ℂ) + v j) :=
        funext fun x ↦ (hF_deriv x).deriv
      have hterm_int : ∀ k ∈ s, Integrable (fun x : ℝ ↦
          c k a * ∏ j ∈ s.erase k, (c j a * (x : ℂ) + v j)) (gaussianReal 0 1) := fun k _ ↦ by
        simpa [pow_zero, one_mul] using
          (integrable_pow_mul_prod_affine_gaussianReal (s.erase k) 0 (fun j ↦ c j a) v).const_mul _
      have hibp := TauCeti.Probability.integral_sub_smul_eq_smul_integral_deriv_gaussianReal
        (E := ℂ) 0 1 F (fun x ↦ (hF_deriv x).differentiableAt)
        (by simpa [sub_zero, Complex.real_smul, pow_one, F] using
          integrable_pow_mul_prod_affine_gaussianReal s 1 (fun j ↦ c j a) v)
        (by rw [hF_eq]; exact integrable_finsetSum s hterm_int)
      have hΦ_eq : (fun x : ℝ ↦ Φ (e.symm (x, y))) = fun x ↦ (x - 0) • F x := by
        ext x; simp only [Φ, F, sub_zero, Complex.real_smul, haff]; simp [e]
      rw [hΦ_eq, hibp, NNReal.coe_one, one_smul, hF_eq, integral_finsetSum s hterm_int]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [integral_const_mul]; congr 1
      exact integral_congr_ae (ae_of_all _ fun x ↦ by simp [haff])
    rw [hlhs]; simp_rw [hinner]
    have hcomp_int : ∀ k ∈ s, Integrable (fun p : ℝ × (Fin r' → ℝ) ↦
        ∏ j ∈ s.erase k, ∑ b : Fin (r' + 1), c j b * (e.symm p b : ℂ))
        ((gaussianReal 0 1).prod (Measure.pi fun _ : Fin r' ↦ gaussianReal 0 1)) := fun k _ ↦
      hmp.integrable_comp_of_integrable
        (integrable_prod_finset_linForm_stdRealGaussianPi (s.erase k) c)
    rw [integral_finsetSum s fun k hk ↦ (hcomp_int k hk).integral_prod_right.const_mul (c k a)]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [integral_const_mul, ← integral_prod_symm _ (hcomp_int k hk)]
    exact congrArg (c k a * ·) (hmp.integral_comp e.symm.measurableEmbedding
      (fun g : Fin (r' + 1) → ℝ ↦ ∏ j ∈ s.erase k, ∑ b : Fin (r' + 1), c j b * (g b : ℂ)))

private lemma integral_prod_finset_linForm_eq_sum_isPairing {α : Type*} [DecidableEq α] {r : ℕ} :
    ∀ (n : ℕ) (s : Finset α), #s = n → ∀ (c : α → Fin r → ℂ),
      ∫ g : Fin r → ℝ, (∏ j ∈ s, ∑ b : Fin r, c j b * (g b : ℂ)) ∂(stdRealGaussianPi r) =
        ∑ P ∈ Finset.univ.filter (fun P : Finpartition s ↦ P.IsPairing),
          ∏ B ∈ P.parts, blockPairCov c B
  | 0, s, hs, c => by
    obtain rfl : s = ∅ := Finset.card_eq_zero.mp hs
    have huniq : (Finset.univ.filter fun P : Finpartition (∅ : Finset α) ↦ P.IsPairing) =
        {Finpartition.empty (Finset α)} := by
      ext P; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      have hP : P = Finpartition.empty (Finset α) := by
        ext B; simp [Finpartition.parts_eq_empty_iff.mpr rfl]
      subst hP; simp [Finpartition.isPairing_iff]
    rw [huniq]; simp
  | 1, s, hs, c => by
    rw [integral_prod_finset_linForm_of_odd_card s (by rw [hs]; exact ⟨0, rfl⟩) c,
      Finset.filter_eq_empty_iff.mpr fun P _ ↦
        Finpartition.not_isPairing_of_not_even (by rw [hs]; exact Nat.not_even_one),
      Finset.sum_empty]
  | n + 2, s, hs, c => by
    have hne : s.Nonempty := Finset.card_pos.mp (by omega)
    let x := hne.choose; have hx : x ∈ s := hne.choose_spec
    have hstep : ∫ g : Fin r → ℝ, (∏ j ∈ s, ∑ b : Fin r, c j b * (g b : ℂ)) ∂(stdRealGaussianPi r) =
        ∑ y ∈ s.erase x, pairCov c x y *
          ∫ g : Fin r → ℝ, (∏ j ∈ (s.erase x).erase y, ∑ b : Fin r, c j b * (g b : ℂ))
            ∂(stdRealGaussianPi r) := by
      have hsplit : (fun g : Fin r → ℝ ↦ ∏ j ∈ s, ∑ b : Fin r, c j b * (g b : ℂ)) =
          fun g ↦ ∑ a : Fin r, c x a *
            ((g a : ℂ) * ∏ j ∈ s.erase x, ∑ b : Fin r, c j b * (g b : ℂ)) := by
        ext g; rw [← Finset.mul_prod_erase s _ hx, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hsplit, integral_finsetSum Finset.univ fun a _ ↦
        (integrable_coord_mul_prod_linForm (s.erase x) c a).const_mul (c x a)]
      simp_rw [integral_const_mul, integral_coord_mul_prod_linForm_stdRealGaussianPi (s.erase x) c,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun y _ ↦ by simp_rw [← mul_assoc, ← Finset.sum_mul, pairCov_apply]
    rw [hstep, Finpartition.sum_filter_isPairing_eq_sum_erase hx (blockPairCov c)]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    rw [blockPairCov_pair c (Finset.mem_erase.mp hy).1.symm]
    exact congrArg (pairCov c x y * ·) <|
      integral_prod_finset_linForm_eq_sum_isPairing n ((s.erase x).erase y)
        (by rw [Finset.card_erase_of_mem hy, Finset.card_erase_of_mem hx, hs]; omega) c

/-- **General Complex Wick / Isserlis Formula (Even Order)**: for every `E : ℕ` and complex
coefficients `c : Fin (2 * E) → Fin r → ℂ`, the expectation of `∏ j, linForm c j g` under
`stdRealGaussianPi r` equals the sum over all pair partitions `P` of `Fin (2 * E)` of the product
of `blockPairCov c B` over `B ∈ P.parts`. -/
theorem integral_prod_linForm_stdRealGaussianPi_even {E r : ℕ}
    (c : Fin (2 * E) → Fin r → ℂ) :
    ∫ g : Fin r → ℝ, (∏ j : Fin (2 * E), linForm c j g) ∂(stdRealGaussianPi r) =
      ∑ P ∈ Finset.univ.filter (fun P : Finpartition (Finset.univ : Finset (Fin (2 * E))) ↦
          P.IsPairing),
        ∏ B ∈ P.parts, blockPairCov c B := by
  simpa only [linForm_apply] using
    integral_prod_finset_linForm_eq_sum_isPairing (2 * E) Finset.univ (by simp) c

/-- The number of pair partitions of `univ : Finset (Fin (2 * E))` equals `(2 * E - 1)‼`. -/
theorem card_isPairing_fin_two_mul (E : ℕ) :
    (Finset.univ.filter fun P : Finpartition (Finset.univ : Finset (Fin (2 * E))) ↦
      P.IsPairing).card = (2 * E - 1)‼ := by
  rw [Finpartition.card_filter_isPairing_fin, ite_eq_left_iff]
  exact fun h ↦ (h (even_two_mul E)).elim

/-! ### Bipartite Permanent Wick Formula -/

private lemma integral_mul_prod_linForm_eq_sum_isPairing {ι κ : Type*} [DecidableEq ι]
    [DecidableEq κ] {r : ℕ} (cX : ι → Fin r → ℂ) (cY : κ → Fin r → ℂ)
    (I : Finset ι) (J : Finset κ) :
    ∫ g : Fin r → ℝ,
        (∏ i ∈ I, ∑ a : Fin r, cX i a * (g a : ℂ)) *
        (∏ j ∈ J, ∑ a : Fin r, cY j a * (g a : ℂ)) ∂(stdRealGaussianPi r) =
      ∑ P ∈ Finset.univ.filter (fun P : Finpartition (I.disjSum J) ↦ P.IsPairing),
        ∏ B ∈ P.parts, blockPairCov (Sum.elim cX cY) B := by
  have hprod : ∀ g : Fin r → ℝ,
      (∏ i ∈ I, ∑ a : Fin r, cX i a * (g a : ℂ)) *
      (∏ j ∈ J, ∑ a : Fin r, cY j a * (g a : ℂ)) =
      ∏ z ∈ I.disjSum J, ∑ a : Fin r, Sum.elim cX cY z a * (g a : ℂ) := fun g ↦ by
    rw [Finset.prod_disjSum]; rfl
  simp_rw [hprod]
  exact integral_prod_finset_linForm_eq_sum_isPairing #(I.disjSum J) (I.disjSum J) rfl
    (Sum.elim cX cY)

private lemma prod_blockPairCov_eq_zero_of_not_cross {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    {r : ℕ} {cX : ι → Fin r → ℂ} {cY : κ → Fin r → ℂ}
    (hXX : ∀ i i', ∑ a : Fin r, cX i a * cX i' a = 0)
    (hYY : ∀ j j', ∑ a : Fin r, cY j a * cY j' a = 0)
    {I : Finset ι} {J : Finset κ} {P : Finpartition (I.disjSum J)} (hP : P.IsPairing)
    (hnot : ¬ ∀ C ∈ P.parts, ∃ i ∈ I, ∃ j ∈ J, C = {Sum.inl i, Sum.inr j}) :
    ∏ C ∈ P.parts, blockPairCov (Sum.elim cX cY) C = 0 := by
  push Not at hnot; obtain ⟨C, hC, hCnot⟩ := hnot
  obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp (Finpartition.isPairing_iff.mp hP C hC)
  cases u with
  | inl i =>
    cases v with
    | inl i' =>
      exact Finset.prod_eq_zero hC (by rw [blockPairCov_pair _ huv, pairCov_apply]; exact hXX i i')
    | inr j => exact (hCnot i (Finset.inl_mem_disjSum.mp (P.le hC (Finset.mem_insert_self _ _)))
        j (Finset.inr_mem_disjSum.mp (P.le hC (by simp))) rfl).elim
  | inr j =>
    cases v with
    | inl i => exact (hCnot i (Finset.inl_mem_disjSum.mp (P.le hC (by simp)))
        j (Finset.inr_mem_disjSum.mp (P.le hC (Finset.mem_insert_self _ _)))
        (Finset.pair_comm _ _)).elim
    | inr j' =>
      exact Finset.prod_eq_zero hC (by rw [blockPairCov_pair _ huv, pairCov_apply]; exact hYY j j')

private lemma cross_pairing_existsUnique_partner {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    {I : Finset ι} {J : Finset κ} {P : Finpartition (I.disjSum J)}
    (hcross : ∀ C ∈ P.parts, ∃ i ∈ I, ∃ j ∈ J, C = {Sum.inl i, Sum.inr j}) (i : I) :
    ∃! j : J, ({Sum.inl i.val, Sum.inr j.val} : Finset (ι ⊕ κ)) ∈ P.parts := by
  obtain ⟨C, hC, hiC⟩ := P.exists_mem (Finset.inl_mem_disjSum.mpr i.property)
  obtain ⟨i', _, j, hj, rfl⟩ := hcross C hC
  have hii' : i.val = i' := by simpa using hiC
  refine ⟨⟨j, hj⟩, by simpa [hii'] using hC, fun k hk ↦ Subtype.ext ?_⟩
  have heq := P.eq_of_mem_parts hk (by simpa [hii'] using hC)
    (Finset.mem_insert_self _ _) (Finset.mem_insert_self _ _)
  have hk' : (Sum.inr k.val : ι ⊕ κ) ∈ ({Sum.inl i.val, Sum.inr j} : Finset (ι ⊕ κ)) :=
    heq ▸ by simp
  simpa using hk'

private lemma cross_pairing_bijection {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    {I : Finset ι} {J : Finset κ} {P : Finpartition (I.disjSum J)}
    (hcross : ∀ C ∈ P.parts, ∃ i ∈ I, ∃ j ∈ J, C = {Sum.inl i, Sum.inr j}) :
    Function.Bijective (fun i : I ↦ (cross_pairing_existsUnique_partner hcross i).choose) := by
  refine ⟨fun i₁ i₂ hEq ↦ Subtype.ext ?_, fun j ↦ ?_⟩
  · dsimp only at hEq
    have h1 : ({Sum.inl i₁.val, Sum.inr (cross_pairing_existsUnique_partner hcross i₁).choose.val} :
        Finset (ι ⊕ κ)) ∈ P.parts :=
      (cross_pairing_existsUnique_partner hcross i₁).choose_spec.1
    have h2 : ({Sum.inl i₂.val, Sum.inr (cross_pairing_existsUnique_partner hcross i₂).choose.val} :
        Finset (ι ⊕ κ)) ∈ P.parts :=
      (cross_pairing_existsUnique_partner hcross i₂).choose_spec.1
    rw [← hEq] at h2
    have heq := P.eq_of_mem_parts h1 h2
      (a := Sum.inr (cross_pairing_existsUnique_partner hcross i₁).choose.val) (by simp) (by simp)
    have hi1 : (Sum.inl i₁.val : ι ⊕ κ) ∈
        ({Sum.inl i₂.val, Sum.inr (cross_pairing_existsUnique_partner hcross i₁).choose.val} :
          Finset (ι ⊕ κ)) := heq ▸ by simp
    simpa using hi1
  · obtain ⟨C, hC, hjC⟩ := P.exists_mem (Finset.inr_mem_disjSum.mpr j.property)
    obtain ⟨i, hi, j', _, rfl⟩ := hcross C hC
    have hjj' : j.val = j' := by simpa using hjC
    exact ⟨⟨i, hi⟩, ((cross_pairing_existsUnique_partner hcross ⟨i, hi⟩).choose_spec.2
      j (by simpa [hjj'] using hC)).symm⟩

/-- **Bipartite Wick vanishing for unequal sizes**: if `cX` and `cY` are each self-isotropic
(`∑ a, cX i a * cX i' a = 0` and `∑ a, cY j a * cY j' a = 0`) and `#I ≠ #J`, then the expectation
of `(∏ i ∈ I, ∑ a, cX i a * g a) * (∏ j ∈ J, ∑ a, cY j a * g a)` under `stdRealGaussianPi r`
equals `0`. -/
theorem integral_mul_prod_linForm_eq_zero_of_card_ne {ι κ : Type*} {r : ℕ}
    (cX : ι → Fin r → ℂ) (cY : κ → Fin r → ℂ)
    (hXX : ∀ i i', ∑ a : Fin r, cX i a * cX i' a = 0)
    (hYY : ∀ j j', ∑ a : Fin r, cY j a * cY j' a = 0)
    (I : Finset ι) (J : Finset κ) (hcard : #I ≠ #J) :
    ∫ g : Fin r → ℝ,
        (∏ i ∈ I, ∑ a : Fin r, cX i a * (g a : ℂ)) *
        (∏ j ∈ J, ∑ a : Fin r, cY j a * (g a : ℂ)) ∂(stdRealGaussianPi r) = 0 := by
  classical
  rw [integral_mul_prod_linForm_eq_sum_isPairing]
  refine Finset.sum_eq_zero fun P hP ↦ ?_
  by_cases hcross : ∀ C ∈ P.parts, ∃ i ∈ I, ∃ j ∈ J, C = {Sum.inl i, Sum.inr j}
  · exact (hcard (by simpa only [Fintype.card_coe] using
      Fintype.card_of_bijective (cross_pairing_bijection hcross))).elim
  · exact prod_blockPairCov_eq_zero_of_not_cross hXX hYY (Finset.mem_filter.mp hP).2 hcross

private def pairingOfEquiv {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (I : Finset ι) (J : Finset κ) (e : I ≃ J) (σ : Equiv.Perm I) :
    Finpartition (I.disjSum J) where
  parts := Finset.univ.image fun i : I ↦ ({Sum.inl i.val, Sum.inr (e (σ i)).val} : Finset (ι ⊕ κ))
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro B₁ hB₁ B₂ hB₂ hne
    obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp hB₁
    obtain ⟨i₂, _, rfl⟩ := Finset.mem_image.mp hB₂
    have hi : i₁ ≠ i₂ := fun h ↦ hne (by subst h; rfl)
    change Disjoint ({Sum.inl i₁.val, Sum.inr (e (σ i₁)).val} : Finset (ι ⊕ κ))
      ({Sum.inl i₂.val, Sum.inr (e (σ i₂)).val} : Finset (ι ⊕ κ))
    rw [Finset.disjoint_left]; intro z hz₁ hz₂
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz₁ hz₂
    rcases hz₁ with rfl | rfl <;> rcases hz₂ with h | h
    · exact hi (Subtype.ext (Sum.inl.inj h))
    · exact Sum.inl_ne_inr h
    · exact Sum.inr_ne_inl h
    · exact hi (σ.injective (e.injective (Subtype.ext (Sum.inr.inj h))))
  sup_parts := by
    ext z; simp only [Finset.mem_sup, Finset.mem_image, Finset.mem_univ, true_and, id_eq]
    refine ⟨?_, fun hz ↦ ?_⟩
    · rintro ⟨_, ⟨i, rfl⟩, hz⟩; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.inl_mem_disjSum.mpr i.property
      · exact Finset.inr_mem_disjSum.mpr (e (σ i)).property
    · cases z with
      | inl i => exact ⟨_, ⟨⟨i, Finset.inl_mem_disjSum.mp hz⟩, rfl⟩, by simp⟩
      | inr j => exact ⟨_, ⟨σ.symm (e.symm ⟨j, Finset.inr_mem_disjSum.mp hz⟩), rfl⟩, by simp⟩
  bot_notMem := by simp [Finset.bot_eq_empty]

/-- **Bipartite Permanent Wick Formula**: if `cX` and `cY` are each self-isotropic
(`∑ a, cX i a * cX i' a = 0` and `∑ a, cY j a * cY j' a = 0`), `B : Matrix ι κ ℂ` satisfies
`B i j = ∑ a, cX i a * cY j a`, and `e : I ≃ J`, then the expectation of
`(∏ i ∈ I, ∑ a, cX i a * g a) * (∏ j ∈ J, ∑ a, cY j a * g a)` under `stdRealGaussianPi r`
equals the permanent of the `I × I` matrix `(i, j) ↦ B i.1 (e j).1`. -/
theorem integral_mul_prod_linForm_eq_permanent {ι κ : Type*} [DecidableEq ι] {r : ℕ}
    (cX : ι → Fin r → ℂ) (cY : κ → Fin r → ℂ)
    (hXX : ∀ i i', ∑ a : Fin r, cX i a * cX i' a = 0)
    (hYY : ∀ j j', ∑ a : Fin r, cY j a * cY j' a = 0)
    (B : Matrix ι κ ℂ) (hB : ∀ i j, B i j = ∑ a : Fin r, cX i a * cY j a)
    (I : Finset ι) (J : Finset κ) (e : I ≃ J) :
    ∫ g : Fin r → ℝ,
        (∏ i ∈ I, ∑ a : Fin r, cX i a * (g a : ℂ)) *
        (∏ j ∈ J, ∑ a : Fin r, cY j a * (g a : ℂ)) ∂(stdRealGaussianPi r) =
      (Matrix.of fun i : I ↦ fun j : I ↦ B i.val (e j).val).permanent := by
  classical
  rw [integral_mul_prod_linForm_eq_sum_isPairing]
  let S : Finset (Finpartition (I.disjSum J)) := Finset.univ.filter fun P ↦ P.IsPairing ∧
      ∀ C ∈ P.parts, ∃ i ∈ I, ∃ j ∈ J, C = {Sum.inl i, Sum.inr j}
  have hfilter :
      (∑ P ∈ Finset.univ.filter (fun P : Finpartition (I.disjSum J) ↦ P.IsPairing),
        ∏ C ∈ P.parts, blockPairCov (Sum.elim cX cY) C) =
      ∑ P ∈ S, ∏ C ∈ P.parts, blockPairCov (Sum.elim cX cY) C :=
    (Finset.sum_subset (fun P hP ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hP).2.1⟩)
    fun P hP hnot ↦ prod_blockPairCov_eq_zero_of_not_cross hXX hYY (Finset.mem_filter.mp hP).2
      fun hc ↦ hnot (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp hP).2, hc⟩)).symm
  rw [hfilter, ← Matrix.permanent_transpose, Matrix.permanent]
  symm; refine Finset.sum_bij (fun σ _ ↦ pairingOfEquiv I J e σ) ?_ ?_ ?_ ?_
  · intro σ _
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finpartition.isPairing_iff.mpr fun C hC ↦ ?_,
      fun C hC ↦ ?_⟩
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hC; exact Finset.card_pair Sum.inl_ne_inr
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hC
      exact ⟨i.val, i.property, (e (σ i)).val, (e (σ i)).property, rfl⟩
  · intro σ₁ _ σ₂ _ hEq; ext i
    have hmem : ({Sum.inl i.val, Sum.inr (e (σ₁ i)).val} : Finset (ι ⊕ κ)) ∈
        (pairingOfEquiv I J e σ₂).parts := hEq ▸ Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
    obtain ⟨i', _, hpair⟩ := Finset.mem_image.mp hmem
    have hii' : i' = i := Subtype.ext <| by
      simpa using (hpair ▸ Finset.mem_insert_self _ _ :
        (Sum.inl i'.val : ι ⊕ κ) ∈ ({Sum.inl i.val, Sum.inr (e (σ₁ i)).val} : Finset (ι ⊕ κ)))
    rw [hii'] at hpair
    have hj : (Sum.inr (e (σ₂ i)).val : ι ⊕ κ) ∈
        ({Sum.inl i.val, Sum.inr (e (σ₁ i)).val} : Finset (ι ⊕ κ)) := hpair ▸ by simp
    have hj' : (e (σ₂ i)).val = (e (σ₁ i)).val := by simpa using hj
    exact congrArg Subtype.val (e.injective (Subtype.ext hj'.symm))
  · intro P hP
    obtain ⟨_, _, hcross⟩ := Finset.mem_filter.mp hP
    let f : I → I := fun i ↦ e.symm (cross_pairing_existsUnique_partner hcross i).choose
    have hf_spec : ∀ i : I, ({Sum.inl i.val, Sum.inr (e (f i)).val} : Finset (ι ⊕ κ)) ∈ P.parts :=
      fun i ↦ by simpa [f] using (cross_pairing_existsUnique_partner hcross i).choose_spec.1
    let σ : Equiv.Perm I := Equiv.ofBijective f
      (e.symm.bijective.comp (cross_pairing_bijection hcross))
    refine ⟨σ, Finset.mem_univ _, Finpartition.ext (Finset.ext fun C ↦ ?_)⟩
    simp only [pairingOfEquiv, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨by rintro ⟨i, rfl⟩; exact hf_spec i, fun hC ↦ ?_⟩
    obtain ⟨i, hi, j, hj, rfl⟩ := hcross C hC
    have hfeq : f ⟨i, hi⟩ = e.symm ⟨j, hj⟩ := congrArg e.symm
      (((cross_pairing_existsUnique_partner hcross ⟨i, hi⟩).choose_spec.2 ⟨j, hj⟩ hC).symm)
    refine ⟨⟨i, hi⟩, ?_⟩
    change ({Sum.inl i, Sum.inr (e (f ⟨i, hi⟩)).val} : Finset (ι ⊕ κ)) = {Sum.inl i, Sum.inr j}
    rw [hfeq, Equiv.apply_symm_apply]
  · intro σ _
    have hinj : Set.InjOn (fun i : I ↦ ({Sum.inl i.val, Sum.inr (e (σ i)).val} : Finset (ι ⊕ κ)))
        (Finset.univ : Finset I) := fun i₁ _ i₂ _ hpair ↦ Subtype.ext <| by
      dsimp only at hpair
      simpa using (hpair ▸ Finset.mem_insert_self _ _ :
        (Sum.inl i₁.val : ι ⊕ κ) ∈ ({Sum.inl i₂.val, Sum.inr (e (σ i₂)).val} : Finset (ι ⊕ κ)))
    change ∏ i : I, B i.val (e (σ i)).val =
      ∏ C ∈ Finset.univ.image (fun i : I ↦ ({Sum.inl i.val, Sum.inr (e (σ i)).val} : Finset
          (ι ⊕ κ))),
        blockPairCov (Sum.elim cX cY) C
    rw [Finset.prod_image hinj]
    exact Finset.prod_congr rfl fun i _ ↦ by
      rw [blockPairCov_pair _ Sum.inl_ne_inr, pairCov_apply, hB]; rfl

end WickComplex

end ProbabilityTheory

/-! ### 3. Complex-Symmetric Gaussian Integrals -/

namespace Matrix

section ComplexGaussian

/-- A complex square matrix `S` has positive-definite real part if it is complex-symmetric
(`Sᵀ = S`) and its entrywise real part `S.map Complex.re` is positive definite. -/
def HasPosDefRealPart {d : ℕ} (S : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  S.IsSymm ∧ (S.map Complex.re).PosDef

theorem hasPosDefRealPart_def {d : ℕ} (S : Matrix (Fin d) (Fin d) ℂ) :
    S.HasPosDefRealPart = (S.IsSymm ∧ (S.map Complex.re).PosDef) := rfl

@[simp, grind =]
theorem hasPosDefRealPart_iff {d : ℕ} (S : Matrix (Fin d) (Fin d) ℂ) :
    S.HasPosDefRealPart ↔ S.IsSymm ∧ (S.map Complex.re).PosDef := Iff.rfl

open scoped Matrix.Norms.L2Operator in
/-- If `M : Matrix (Fin d) (Fin d) ℂ` is complex-symmetric with `L²` operator norm `‖M‖ < 1`, then
`1 - M` has positive-definite real part. -/
theorem hasPosDefRealPart_one_sub_of_l2_opNorm_lt_one {d : ℕ} {M : Matrix (Fin d) (Fin d) ℂ}
    (hSymm : M.IsSymm) (hNorm : ‖M‖ < 1) : (1 - M).HasPosDefRealPart := by
  have h1mSymm : (1 - M).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_one, hSymm.eq]
  refine ⟨h1mSymm, Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun x hx ↦ ?_⟩⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.map_apply, star_trivial]
    have h := congrFun (congrFun h1mSymm.eq i) j
    simpa [Matrix.transpose_apply] using congrArg Complex.re h
  · let y : EuclideanSpace ℂ (Fin d) := WithLp.toLp 2 (Complex.ofReal ∘ x)
    have hy_norm_sq : ‖y‖ ^ 2 = ∑ i : Fin d, (x i) ^ 2 := by
      simp [y, EuclideanSpace.norm_sq_eq, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hy_pos : 0 < ‖y‖ ^ 2 := by
      rw [hy_norm_sq]
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
      exact Finset.sum_pos' (fun i _ ↦ sq_nonneg (x i))
        ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩
    have hq_re : star x ⬝ᵥ ((1 - M).map Complex.re *ᵥ x) =
        ‖y‖ ^ 2 - (inner ℂ y (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) M y)).re := by
      rw [hy_norm_sq, PiLp.inner_apply, Complex.re_sum]
      simp only [dotProduct, mulVec, star_trivial, Matrix.map_apply, Matrix.sub_apply,
        Complex.sub_re, Matrix.ofLp_toEuclideanCLM, RCLike.inner_apply, y, Function.comp_apply,
        Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
        sub_zero, Complex.re_sum]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      have h1 : (x i) ^ 2 = ∑ j : Fin d, x i * (((1 : Matrix (Fin d) (Fin d) ℂ) i j).re * x j) := by
        have : ∀ j : Fin d, (((1 : Matrix (Fin d) (Fin d) ℂ) i j).re) = if i = j then 1 else 0 :=
          fun j ↦ by by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
        simp [this, sq]
      rw [h1, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hcs : (inner ℂ y (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) M y)).re ≤
        ‖M‖ * ‖y‖ ^ 2 := by
      calc (inner ℂ y (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) M y)).re
          ≤ ‖inner ℂ y (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) M y)‖ := Complex.re_le_norm _
        _ ≤ ‖y‖ * ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) M y‖ := norm_inner_le_norm _ _
        _ ≤ ‖y‖ * (‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) M‖ * ‖y‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ = ‖M‖ * ‖y‖ ^ 2 := by rw [Matrix.l2_opNorm_toEuclideanCLM]; ring
    rw [hq_re]; nlinarith

private lemma map_ofReal_mul {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := by
  ext i j; simp [Matrix.mul_apply, Complex.ofReal_sum]

private lemma map_ofReal_re_add_im {d : ℕ} (S : Matrix (Fin d) (Fin d) ℂ) :
    S = (S.map Complex.re).map Complex.ofReal +
      Complex.I • (S.map Complex.im).map Complex.ofReal := by
  ext i j; simpa [mul_comm] using (Complex.re_add_im (S i j)).symm

private lemma det_map_ofReal {d : ℕ} (W : Matrix (Fin d) (Fin d) ℝ) :
    (W.map Complex.ofReal).det = (W.det : ℂ) :=
  (Complex.ofRealHom.map_det W).symm

private lemma exists_real_whitening {d : ℕ} {P : Matrix (Fin d) (Fin d) ℝ} (hP : P.PosDef) :
    ∃ A : Matrix (Fin d) (Fin d) ℝ, A.det ≠ 0 ∧ Aᵀ * P * A = 1 := by
  set U : Matrix (Fin d) (Fin d) ℝ := (hP.1.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
  have hUT_mul : Uᵀ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hP.1.eigenvectorUnitary
  have hP_spec : Uᵀ * P * U = Matrix.diagonal hP.1.eigenvalues := by
    simpa [U, Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using
      hP.1.conjStarAlgAut_star_eigenvectorUnitary
  set Dinv : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal fun i ↦ (Real.sqrt (hP.1.eigenvalues i))⁻¹
  refine ⟨U * Dinv, ?_, ?_⟩
  · have hUdet : U.det ≠ 0 := fun h0 ↦ by have := congrArg Matrix.det hUT_mul; simp [h0] at this
    have hDdet : Dinv.det ≠ 0 := by
      rw [Matrix.det_diagonal, Finset.prod_ne_zero_iff]
      exact fun i _ ↦ inv_ne_zero (Real.sqrt_pos.mpr (hP.eigenvalues_pos i)).ne'
    simp [hUdet, hDdet]
  · calc (U * Dinv)ᵀ * P * (U * Dinv) = Dinv * (Uᵀ * P * U) * Dinv := by
          simp [Dinv, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Dinv * Matrix.diagonal hP.1.eigenvalues * Dinv := by rw [hP_spec]
      _ = 1 := by
          rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
          ext i j; by_cases hij : i = j
          · subst hij
            have hpos := hP.eigenvalues_pos i
            simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
            have hsq : Real.sqrt (hP.1.eigenvalues i) * Real.sqrt (hP.1.eigenvalues i) =
                hP.1.eigenvalues i := Real.mul_self_sqrt hpos.le
            have hne : Real.sqrt (hP.1.eigenvalues i) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
            field_simp [hne]; linarith
          · simp [hij]

/-- **Simultaneous real congruence diagonalization**: every complex-symmetric matrix `S` with
positive-definite real part is real-congruent to `diagonal (fun a ↦ 1 + I * μ a)` via an invertible
real matrix `W`. -/
theorem HasPosDefRealPart.exists_congruence_diagonal {d : ℕ} {S : Matrix (Fin d) (Fin d) ℂ}
    (hS : S.HasPosDefRealPart) :
    ∃ (W : Matrix (Fin d) (Fin d) ℝ) (μ : Fin d → ℝ),
      W.det ≠ 0 ∧
      Wᵀ.map Complex.ofReal * S * W.map Complex.ofReal =
        Matrix.diagonal (fun a ↦ (1 : ℂ) + Complex.I * (μ a : ℂ)) := by
  set P : Matrix (Fin d) (Fin d) ℝ := S.map Complex.re
  set R : Matrix (Fin d) (Fin d) ℝ := S.map Complex.im
  have hR_symm : Rᵀ = R := by
    ext i j; have h := congrFun (congrFun hS.1.eq i) j
    simpa [R, Matrix.transpose_apply] using congrArg Complex.im h
  obtain ⟨A, hA_det, hA_P⟩ := exists_real_whitening hS.2
  have hB_herm : (Aᵀ * R * A).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hR_symm,
      Matrix.mul_assoc]
  set Q : Matrix (Fin d) (Fin d) ℝ := (hB_herm.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
  have hQT_mul : Qᵀ * Q = 1 := by
    simpa [Q, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hB_herm.eigenvectorUnitary
  have hB_spec : Qᵀ * (Aᵀ * R * A) * Q = Matrix.diagonal hB_herm.eigenvalues := by
    simpa [Q, Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using
      hB_herm.conjStarAlgAut_star_eigenvectorUnitary
  refine ⟨A * Q, hB_herm.eigenvalues, ?_, ?_⟩
  · have hQdet : Q.det ≠ 0 := fun h0 ↦ by have := congrArg Matrix.det hQT_mul; simp [h0] at this
    simp [hA_det, hQdet]
  · have hWPW : (A * Q)ᵀ * P * (A * Q) = 1 := by
      calc (A * Q)ᵀ * P * (A * Q) = Qᵀ * (Aᵀ * P * A) * Q := by
            simp [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = Qᵀ * 1 * Q := by rw [hA_P]
        _ = 1 := by simpa using hQT_mul
    have hWRW : (A * Q)ᵀ * R * (A * Q) = Matrix.diagonal hB_herm.eigenvalues := by
      simpa [Matrix.transpose_mul, Matrix.mul_assoc] using hB_spec
    rw [map_ofReal_re_add_im S, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      ← map_ofReal_mul, ← map_ofReal_mul, ← map_ofReal_mul, ← map_ofReal_mul]
    change ((A * Q)ᵀ * P * (A * Q)).map Complex.ofReal +
      Complex.I • ((A * Q)ᵀ * R * (A * Q)).map Complex.ofReal = _
    rw [hWPW, hWRW]
    ext i j; by_cases hij : i = j <;> simp [hij]

/-- Every complex-symmetric matrix with positive-definite real part is nonsingular. -/
theorem HasPosDefRealPart.det_ne_zero {d : ℕ} {S : Matrix (Fin d) (Fin d) ℂ}
    (hS : S.HasPosDefRealPart) : S.det ≠ 0 := by
  obtain ⟨W, μ, _, hdiag⟩ := hS.exists_congruence_diagonal
  have hdet := congrArg Matrix.det hdiag
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal] at hdet
  have hprod : (∏ a : Fin d, ((1 : ℂ) + Complex.I * (μ a : ℂ))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun a _ h0 ↦ by have := congrArg Complex.re h0; simp at this
  intro hS0; rw [hS0, mul_zero, zero_mul] at hdet; exact hprod hdet.symm

/-- The inverse of a complex-symmetric matrix with positive-definite real part is symmetric. -/
theorem HasPosDefRealPart.isSymm_inv {d : ℕ} {S : Matrix (Fin d) (Fin d) ℂ}
    (hS : S.HasPosDefRealPart) : S⁻¹.IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hS.1.eq]

/-- The canonical inverse square-root determinant `(det S)^{-1/2}` defined by the normalized
complex Gaussian integral `(2π)^{-d/2} ∫ exp(-1/2 xᵀ S x) dx`. -/
noncomputable def gaussianDetInvSqrt {d : ℕ} (S : Matrix (Fin d) (Fin d) ℂ) : ℂ :=
  ((2 * π : ℝ) : ℂ) ^ (-(d : ℂ) / 2) *
    ∫ x : Fin d → ℝ, Complex.exp (-(1 / 2 : ℂ) * ∑ i, ∑ j, (x i : ℂ) * S i j * (x j : ℂ))

theorem gaussianDetInvSqrt_def {d : ℕ} (S : Matrix (Fin d) (Fin d) ℂ) :
    S.gaussianDetInvSqrt =
      ((2 * π : ℝ) : ℂ) ^ (-(d : ℂ) / 2) *
        ∫ x : Fin d → ℝ,
          Complex.exp (-(1 / 2 : ℂ) * ∑ i, ∑ j, (x i : ℂ) * S i j * (x j : ℂ)) := rfl

private lemma map_mulVecLin_volume {d : ℕ} (W : Matrix (Fin d) (Fin d) ℝ) (hW : W.det ≠ 0) :
    Measure.map W.mulVecLin (volume : Measure (Fin d → ℝ)) =
      ENNReal.ofReal |W.det⁻¹| • (volume : Measure (Fin d → ℝ)) := by
  have hdet : LinearMap.det W.mulVecLin ≠ 0 := by rwa [Matrix.det_mulVecLin]
  simpa [Matrix.det_mulVecLin] using
    Measure.map_linearMap_addHaar_pi_eq_smul_addHaar hdet (volume : Measure (Fin d → ℝ))

private lemma integrable_comp_mulVec_iff {d : ℕ} (W : Matrix (Fin d) (Fin d) ℝ) (hW : W.det ≠ 0)
    (f : (Fin d → ℝ) → ℂ) :
    Integrable (fun y : Fin d → ℝ ↦ f (W *ᵥ y)) volume ↔ Integrable f volume := by
  have hdet : LinearMap.det W.mulVecLin ≠ 0 := by rwa [Matrix.det_mulVecLin]
  let e := (W.mulVecLin.equivOfDetNeZero hdet).toContinuousLinearEquiv
    |>.toHomeomorph.toMeasurableEquiv
  have hmap : Measure.map e (volume : Measure (Fin d → ℝ)) =
      ENNReal.ofReal |W.det⁻¹| • (volume : Measure (Fin d → ℝ)) := map_mulVecLin_volume W hW
  have hne0 : ENNReal.ofReal |W.det⁻¹| ≠ 0 := by simp [hW]
  change Integrable (f ∘ e) volume ↔ Integrable f volume
  rw [← integrable_map_equiv e, hmap, integrable_smul_measure hne0 ENNReal.ofReal_ne_top]

private lemma integral_eq_abs_det_mul_integral_mulVec {d : ℕ} (W : Matrix (Fin d) (Fin d) ℝ)
    (hW : W.det ≠ 0) (f : (Fin d → ℝ) → ℂ) :
    ∫ x : Fin d → ℝ, f x = |W.det| • ∫ y : Fin d → ℝ, f (W *ᵥ y) := by
  have hdet : LinearMap.det W.mulVecLin ≠ 0 := by rwa [Matrix.det_mulVecLin]
  let e := (W.mulVecLin.equivOfDetNeZero hdet).toContinuousLinearEquiv
    |>.toHomeomorph.toMeasurableEquiv
  have hmap : Measure.map e (volume : Measure (Fin d → ℝ)) =
      ENNReal.ofReal |W.det⁻¹| • (volume : Measure (Fin d → ℝ)) := map_mulVecLin_volume W hW
  have h := integral_map_equiv (μ := (volume : Measure (Fin d → ℝ))) e f
  rw [hmap, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _), abs_inv] at h
  have hpos : |W.det| ≠ 0 := (abs_pos.mpr hW).ne'
  calc ∫ x, f x = |W.det| • (|W.det|⁻¹ • ∫ x, f x) := by
        rw [smul_smul, mul_inv_cancel₀ hpos, one_smul]
    _ = |W.det| • ∫ y, f (W *ᵥ y) := by rw [h]; rfl

private lemma quadForm_mulVec {d : ℕ} (S : Matrix (Fin d) (Fin d) ℂ)
    (W : Matrix (Fin d) (Fin d) ℝ) (y : Fin d → ℝ) :
    (∑ i, ∑ j, ((W *ᵥ y) i : ℂ) * S i j * ((W *ᵥ y) j : ℂ)) =
      ∑ a, ∑ b, (y a : ℂ) * (Wᵀ.map Complex.ofReal * S * W.map Complex.ofReal) a b * (y b : ℂ) := by
  have hWy : ∀ i, ((W *ᵥ y) i : ℂ) = ∑ a, (W i a : ℂ) * (y a : ℂ) := fun i ↦ by
    simp [mulVec, dotProduct, Complex.ofReal_sum]
  simp_rw [hWy]
  have h1 : ∀ a b,
      (y a : ℂ) * (Wᵀ.map Complex.ofReal * S * W.map Complex.ofReal) a b * (y b : ℂ) =
        ∑ i, ∑ j, (W i a : ℂ) * (y a : ℂ) * S i j * ((W j b : ℂ) * (y b : ℂ)) := fun a b ↦ by
    simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.transpose_apply, Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [h1]
  trans ∑ i, ∑ j, ∑ a, ∑ b, (W i a : ℂ) * (y a : ℂ) * S i j * ((W j b : ℂ) * (y b : ℂ))
  · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp_rw [Finset.sum_mul, Finset.mul_sum]
  · symm
    rw [Finset.sum_comm]
    trans ∑ b, ∑ i, ∑ a, ∑ j, (W i a : ℂ) * (y a : ℂ) * S i j * ((W j b : ℂ) * (y b : ℂ))
    · refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_comm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    trans ∑ a, ∑ j, ∑ b, (W i a : ℂ) * (y a : ℂ) * S i j * ((W j b : ℂ) * (y b : ℂ))
    · refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
    exact Finset.sum_comm

private lemma linear_mulVec {d : ℕ} (v : Fin d → ℂ) (W : Matrix (Fin d) (Fin d) ℝ)
    (y : Fin d → ℝ) :
    (∑ i, v i * ((W *ᵥ y) i : ℂ)) =
      ∑ a, (Wᵀ.map Complex.ofReal *ᵥ v) a * (y a : ℂ) := by
  have hWy : ∀ i, ((W *ᵥ y) i : ℂ) = ∑ a, (W i a : ℂ) * (y a : ℂ) := fun i ↦ by
    simp [mulVec, dotProduct, Complex.ofReal_sum]
  simp_rw [hWy, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [mulVec, dotProduct, Matrix.map_apply, Matrix.transpose_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma quadForm_diagonal_eq {d : ℕ} (α : Fin d → ℂ) (y : Fin d → ℝ) :
    -(1 / 2 : ℂ) * (∑ a, ∑ b, (y a : ℂ) * Matrix.diagonal α a b * (y b : ℂ)) =
      -∑ a, (α a / 2) * (y a : ℂ) ^ 2 := by
  rw [neg_mul, Finset.mul_sum]; congr 1
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp [Matrix.diagonal_apply, sq]; ring

/-- For any complex-symmetric matrix `S` with positive-definite real part and any linear shift
`v : Fin d → ℂ`, the complex Gaussian function `x ↦ exp (-1/2 xᵀ S x + vᵀ x)` is Lebesgue
integrable on `Fin d → ℝ`. -/
theorem HasPosDefRealPart.integrable_cexp_neg_half_quadForm_add_linear {d : ℕ}
    {S : Matrix (Fin d) (Fin d) ℂ} (hS : S.HasPosDefRealPart) (v : Fin d → ℂ) :
    Integrable (fun x : Fin d → ℝ ↦
      Complex.exp (-(1 / 2 : ℂ) * (∑ i, ∑ j, (x i : ℂ) * S i j * (x j : ℂ)) +
        ∑ i, v i * (x i : ℂ))) volume := by
  obtain ⟨W, μ, hW, hdiag⟩ := hS.exists_congruence_diagonal
  rw [← integrable_comp_mulVec_iff W hW]
  let b : Fin d → ℂ := fun a ↦ ((1 : ℂ) + Complex.I * (μ a : ℂ)) / 2
  have hb : ∀ a, 0 < (b a).re := fun a ↦ by simp [b, div_eq_mul_inv]
  have hrew : (fun y : Fin d → ℝ ↦
      Complex.exp (-(1 / 2 : ℂ) * (∑ i, ∑ j, ((W *ᵥ y) i : ℂ) * S i j * ((W *ᵥ y) j : ℂ)) +
        ∑ i, v i * ((W *ᵥ y) i : ℂ))) =
      fun y ↦ Complex.exp (-∑ a, b a * (y a : ℂ) ^ 2 +
        ∑ a, (Wᵀ.map Complex.ofReal *ᵥ v) a * (y a : ℂ)) := by
    ext y; rw [quadForm_mulVec, hdiag, quadForm_diagonal_eq, linear_mulVec]
  rw [hrew]
  exact GaussianFourier.integrable_cexp_neg_sum_mul_add hb (Wᵀ.map Complex.ofReal *ᵥ v)

private lemma integral_cexp_congruence_eval {d : ℕ} {S : Matrix (Fin d) (Fin d) ℂ}
    {W : Matrix (Fin d) (Fin d) ℝ} {μ : Fin d → ℝ} (hW : W.det ≠ 0)
    (hdiag : Wᵀ.map Complex.ofReal * S * W.map Complex.ofReal =
      Matrix.diagonal (fun a ↦ (1 : ℂ) + Complex.I * (μ a : ℂ))) (w : Fin d → ℂ) :
    ∫ x : Fin d → ℝ,
        Complex.exp (-(1 / 2 : ℂ) * (∑ i, ∑ j, (x i : ℂ) * S i j * (x j : ℂ)) +
          ∑ i, w i * (x i : ℂ)) =
      ((|W.det| : ℝ) : ℂ) *
        (∏ a : Fin d, ((π : ℂ) / (((1 : ℂ) + Complex.I * (μ a : ℂ)) / 2)) ^ (1 / 2 : ℂ)) *
        Complex.exp (∑ a : Fin d,
          ((Wᵀ.map Complex.ofReal *ᵥ w) a) ^ 2 / (2 * ((1 : ℂ) + Complex.I * (μ a : ℂ)))) := by
  let b : Fin d → ℂ := fun a ↦ ((1 : ℂ) + Complex.I * (μ a : ℂ)) / 2
  have hb : ∀ a, 0 < (b a).re := fun a ↦ by simp [b, div_eq_mul_inv]
  rw [integral_eq_abs_det_mul_integral_mulVec W hW, Complex.real_smul]
  have hrew : (fun y : Fin d → ℝ ↦
      Complex.exp (-(1 / 2 : ℂ) * (∑ i, ∑ j, ((W *ᵥ y) i : ℂ) * S i j * ((W *ᵥ y) j : ℂ)) +
        ∑ i, w i * ((W *ᵥ y) i : ℂ))) =
      fun y ↦ Complex.exp (-∑ a, b a * (y a : ℂ) ^ 2 +
        ∑ a, (Wᵀ.map Complex.ofReal *ᵥ w) a * (y a : ℂ)) := by
    ext y; rw [quadForm_mulVec, hdiag, quadForm_diagonal_eq, linear_mulVec]
  rw [hrew, GaussianFourier.integral_cexp_neg_sum_mul_add hb (Wᵀ.map Complex.ofReal *ᵥ w),
    Finset.prod_mul_distrib, ← Complex.exp_sum, mul_assoc]
  have h4b : ∀ a, 4 * b a = 2 * ((1 : ℂ) + Complex.I * (μ a : ℂ)) := fun a ↦ by simp [b]; ring
  simp_rw [h4b]
  dsimp [b]

/-- **Complex-symmetric multivariate Gaussian integral formula**: for every complex-symmetric
matrix `S` with positive-definite real part and every `v : Fin d → ℂ`,
`(2π)^{-d/2} ∫ exp(-1/2 xᵀ S x + vᵀ x) dx = S.gaussianDetInvSqrt * exp(1/2 vᵀ S⁻¹ v)`. -/
theorem HasPosDefRealPart.integral_cexp_neg_half_quadForm_add_linear {d : ℕ}
    {S : Matrix (Fin d) (Fin d) ℂ} (hS : S.HasPosDefRealPart) (v : Fin d → ℂ) :
    ((2 * π : ℝ) : ℂ) ^ (-(d : ℂ) / 2) *
        ∫ x : Fin d → ℝ,
          Complex.exp (-(1 / 2 : ℂ) * (∑ i, ∑ j, (x i : ℂ) * S i j * (x j : ℂ)) +
            ∑ i, v i * (x i : ℂ)) =
      S.gaussianDetInvSqrt *
        Complex.exp ((1 / 2 : ℂ) * ∑ i, ∑ j, v i * S⁻¹ i j * v j) := by
  obtain ⟨W, μ, hW, hdiag⟩ := hS.exists_congruence_diagonal
  have hb_ne : ∀ a, (1 : ℂ) + Complex.I * (μ a : ℂ) ≠ 0 := fun a h0 ↦ by
    have := congrArg Complex.re h0; simp at this
  let Dinv : Matrix (Fin d) (Fin d) ℂ :=
    Matrix.diagonal fun a ↦ ((1 : ℂ) + Complex.I * (μ a : ℂ))⁻¹
  have hS_inv : S⁻¹ = W.map Complex.ofReal * Dinv * Wᵀ.map Complex.ofReal := by
    have hWT_ne : (Wᵀ.map Complex.ofReal).det ≠ 0 := by
      rw [det_map_ofReal, Matrix.det_transpose]; exact Complex.ofReal_ne_zero.mpr hW
    have hWT_inv := Matrix.nonsing_inv_mul (Wᵀ.map Complex.ofReal) (isUnit_iff_ne_zero.mpr hWT_ne)
    have h1 : Wᵀ.map Complex.ofReal * (S * (W.map Complex.ofReal * Dinv * Wᵀ.map Complex.ofReal)) =
        Wᵀ.map Complex.ofReal * 1 := by
      calc Wᵀ.map Complex.ofReal * (S * (W.map Complex.ofReal * Dinv * Wᵀ.map Complex.ofReal))
          = (Wᵀ.map Complex.ofReal * S * W.map Complex.ofReal) * Dinv * Wᵀ.map Complex.ofReal := by
            simp [Matrix.mul_assoc]
        _ = Matrix.diagonal (fun a ↦ (1 : ℂ) + Complex.I * (μ a : ℂ)) * Dinv *
            Wᵀ.map Complex.ofReal := by rw [hdiag]
        _ = 1 * Wᵀ.map Complex.ofReal := by
            rw [Matrix.diagonal_mul_diagonal]
            congr 1; ext a c; by_cases hac : a = c
            · subst hac; simp [Matrix.one_apply_eq, mul_inv_cancel₀ (hb_ne a)]
            · simp [Matrix.one_apply_ne hac, hac]
        _ = Wᵀ.map Complex.ofReal * 1 := by simp
    have hmul : S * (W.map Complex.ofReal * Dinv * Wᵀ.map Complex.ofReal) = 1 := by
      have := congrArg ((Wᵀ.map Complex.ofReal)⁻¹ * ·) h1
      simpa only [← Matrix.mul_assoc, hWT_inv, Matrix.one_mul, Matrix.mul_one] using this
    exact Matrix.inv_eq_right_inv hmul
  have hexp_eq :
      (∑ a : Fin d, ((Wᵀ.map Complex.ofReal *ᵥ v) a) ^ 2 /
          (2 * ((1 : ℂ) + Complex.I * (μ a : ℂ)))) =
      (1 / 2 : ℂ) * ∑ i, ∑ j, v i * S⁻¹ i j * v j := by
    rw [hS_inv]
    have hrhs : (∑ i, ∑ j, v i * (W.map Complex.ofReal * Dinv * Wᵀ.map Complex.ofReal) i j * v j) =
        ∑ a, ((Wᵀ.map Complex.ofReal *ᵥ v) a) ^ 2 * ((1 : ℂ) + Complex.I * (μ a : ℂ))⁻¹ := by
      have hentry : ∀ i j, (W.map Complex.ofReal * Dinv * Wᵀ.map Complex.ofReal) i j =
          ∑ a : Fin d, (W i a : ℂ) * ((1 : ℂ) + Complex.I * (μ a : ℂ))⁻¹ * (W j a : ℂ) :=
        fun i j ↦ by
          rw [Matrix.mul_apply]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          simp [Dinv, Matrix.mul_diagonal]
      simp_rw [hentry, Finset.mul_sum, Finset.sum_mul]
      trans ∑ a, ∑ i, ∑ j,
          v i * ((W i a : ℂ) * ((1 : ℂ) + Complex.I * (μ a : ℂ))⁻¹ * (W j a : ℂ)) * v j
      · trans ∑ i, ∑ a, ∑ j,
            v i * ((W i a : ℂ) * ((1 : ℂ) + Complex.I * (μ a : ℂ))⁻¹ * (W j a : ℂ)) * v j
        · exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
        · exact Finset.sum_comm
      · refine Finset.sum_congr rfl fun a _ ↦ ?_
        simp only [sq, mulVec, dotProduct, Matrix.map_apply, Matrix.transpose_apply,
          Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hrhs, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ by
      rw [div_eq_mul_inv, mul_inv]; ring
  rw [integral_cexp_congruence_eval hW hdiag v, gaussianDetInvSqrt_def]
  have h0 := integral_cexp_congruence_eval hW hdiag 0
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, Matrix.mulVec_zero,
    zero_pow two_ne_zero, zero_div, Complex.exp_zero, mul_one] at h0
  rw [h0, hexp_eq]; ring

/-- **Square identity**: `(S.gaussianDetInvSqrt) ^ 2 = S.det⁻¹` for every complex-symmetric matrix
`S` with positive-definite real part. -/
theorem HasPosDefRealPart.gaussianDetInvSqrt_sq {d : ℕ} {S : Matrix (Fin d) (Fin d) ℂ}
    (hS : S.HasPosDefRealPart) : (S.gaussianDetInvSqrt) ^ 2 = S.det⁻¹ := by
  obtain ⟨W, μ, hW, hdiag⟩ := hS.exists_congruence_diagonal
  have hb_ne : ∀ a, (1 : ℂ) + Complex.I * (μ a : ℂ) ≠ 0 := fun a h0 ↦ by
    have := congrArg Complex.re h0; simp at this
  have h0 := integral_cexp_congruence_eval hW hdiag 0
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, Matrix.mulVec_zero,
    zero_pow two_ne_zero, zero_div, Complex.exp_zero, mul_one] at h0
  rw [gaussianDetInvSqrt_def, h0, mul_pow, mul_pow, ← Finset.prod_pow]
  have hpref : (((2 * π : ℝ) : ℂ) ^ (-(d : ℂ) / 2)) ^ 2 = (((2 * π : ℝ) : ℂ) ^ d)⁻¹ := by
    rw [← Complex.cpow_nat_mul, show (2 : ℕ) * (-(d : ℂ) / 2) = -(d : ℂ) by push_cast; ring,
      Complex.cpow_neg, Complex.cpow_natCast]
  have hfac : ∀ a : Fin d,
      (((π : ℂ) / (((1 : ℂ) + Complex.I * (μ a : ℂ)) / 2)) ^ (1 / 2 : ℂ)) ^ 2 =
      ((2 * π : ℝ) : ℂ) * ((1 : ℂ) + Complex.I * (μ a : ℂ))⁻¹ := fun a ↦ by
    rw [← Complex.cpow_nat_mul, show (2 : ℕ) * (1 / 2 : ℂ) = 1 by push_cast; ring,
      Complex.cpow_one]
    simp only [Complex.ofReal_mul, Complex.ofReal_ofNat]
    field_simp [hb_ne a]
  simp_rw [hfac]
  rw [hpref, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hWsq : (((|W.det| : ℝ) : ℂ) ^ 2) = (W.det : ℂ) ^ 2 := by norm_cast; exact sq_abs W.det
  rw [hWsq]
  have hdet_eq : S.det * (W.det : ℂ) ^ 2 = ∏ a : Fin d, ((1 : ℂ) + Complex.I * (μ a : ℂ)) := by
    have hd := congrArg Matrix.det hdiag
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, det_map_ofReal, det_map_ofReal,
      Matrix.det_transpose] at hd
    linear_combination hd
  have hprod_inv : (∏ a : Fin d, ((1 : ℂ) + Complex.I * (μ a : ℂ))⁻¹) =
      (S.det * (W.det : ℂ) ^ 2)⁻¹ := by rw [Finset.prod_inv_distrib, hdet_eq]
  rw [hprod_inv, mul_inv]
  have h2pi_ne : (((2 * π : ℝ) : ℂ) ^ d) ≠ 0 :=
    pow_ne_zero d (Complex.ofReal_ne_zero.mpr (mul_ne_zero two_ne_zero Real.pi_ne_zero))
  have hW_ne : (W.det : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hW
  have hS_ne : S.det ≠ 0 := hS.det_ne_zero
  field_simp [h2pi_ne, hW_ne, hS_ne]

/-- `S.gaussianDetInvSqrt` is nonzero whenever `S` has positive-definite real part. -/
theorem HasPosDefRealPart.gaussianDetInvSqrt_ne_zero {d : ℕ} {S : Matrix (Fin d) (Fin d) ℂ}
    (hS : S.HasPosDefRealPart) : S.gaussianDetInvSqrt ≠ 0 := by
  intro h0
  have hsq := hS.gaussianDetInvSqrt_sq
  rw [h0, zero_pow two_ne_zero] at hsq
  exact inv_ne_zero hS.det_ne_zero hsq.symm

/-- For every real positive-definite matrix `P`, `(P.map Complex.ofReal).gaussianDetInvSqrt`
equals `(Real.sqrt P.det)⁻¹`. -/
theorem PosDef.gaussianDetInvSqrt_map_ofReal {d : ℕ} {P : Matrix (Fin d) (Fin d) ℝ}
    (hP : P.PosDef) :
    (P.map Complex.ofReal).gaussianDetInvSqrt = ((Real.sqrt P.det)⁻¹ : ℂ) := by
  obtain ⟨W, hW_det, hWPW⟩ := exists_real_whitening hP
  have hWabs : |W.det| = (Real.sqrt P.det)⁻¹ := by
    have hd := congrArg Matrix.det hWPW
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at hd
    have hPpos : 0 < P.det := by
      rw [hP.1.det_eq_prod_eigenvalues]
      exact Finset.prod_pos fun i _ ↦ hP.eigenvalues_pos i
    have hsq : |W.det| ^ 2 = ((Real.sqrt P.det)⁻¹) ^ 2 := by
      rw [sq_abs, inv_pow, Real.sq_sqrt hPpos.le]; field_simp [hPpos.ne']; linarith
    have h1 : 0 ≤ |W.det| := abs_nonneg _
    have h2 : 0 ≤ (Real.sqrt P.det)⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
    nlinarith
  have hdiag : Wᵀ.map Complex.ofReal * P.map Complex.ofReal * W.map Complex.ofReal =
      Matrix.diagonal (fun _ : Fin d ↦ (1 : ℂ) + Complex.I * ((0 : ℝ) : ℂ)) := by
    rw [← map_ofReal_mul, ← map_ofReal_mul, hWPW]
    ext i j; by_cases hij : i = j
    · subst hij; simp [Matrix.one_apply_eq]
    · simp [Matrix.one_apply_ne hij, hij]
  have h0 := integral_cexp_congruence_eval hW_det hdiag 0
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, Matrix.mulVec_zero,
    zero_pow two_ne_zero, zero_div, Complex.exp_zero, mul_one, Complex.ofReal_zero, mul_zero] at h0
  rw [gaussianDetInvSqrt_def, h0, hWabs, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hdiv : (π : ℂ) / (1 / 2 : ℂ) = ((2 * π : ℝ) : ℂ) := by push_cast; ring
  rw [hdiv, ← Complex.cpow_nat_mul, show (d : ℕ) * (1 / 2 : ℂ) = (d : ℂ) / 2 by ring]
  have h2pi_ne : ((2 * π : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (mul_ne_zero two_ne_zero Real.pi_ne_zero)
  rw [mul_left_comm, ← Complex.cpow_add _ _ h2pi_ne,
    show -(d : ℂ) / 2 + (d : ℂ) / 2 = 0 by ring, Complex.cpow_zero, mul_one, Complex.ofReal_inv]

private lemma posDef_one_real (d : ℕ) : (1 : Matrix (Fin d) (Fin d) ℝ).PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨Matrix.isHermitian_one, fun x hx ↦ ?_⟩
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  simpa [dotProduct, sq] using
    Finset.sum_pos' (fun i _ ↦ sq_nonneg (x i)) ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩

/-- Normalization at the identity matrix:
`(1 : Matrix (Fin d) (Fin d) ℂ).gaussianDetInvSqrt = 1`. -/
@[simp]
theorem gaussianDetInvSqrt_one (d : ℕ) :
    (1 : Matrix (Fin d) (Fin d) ℂ).gaussianDetInvSqrt = 1 := by
  have h1 : (1 : Matrix (Fin d) (Fin d) ℝ).map Complex.ofReal = 1 := by
    ext i j; by_cases hij : i = j
    · subst hij; simp [Matrix.one_apply_eq]
    · simp [Matrix.one_apply_ne hij]
  rw [← h1, (posDef_one_real d).gaussianDetInvSqrt_map_ofReal]
  simp

end ComplexGaussian

end Matrix

namespace ProbabilityTheory

section QuadraticMGF

private lemma stdRealGaussianPi_integral_eq_cexp_volume {r : ℕ} (f : (Fin r → ℝ) → ℂ) :
    ∫ g : Fin r → ℝ, f g ∂(stdRealGaussianPi r) =
      ((2 * π : ℝ) : ℂ) ^ (-(r : ℂ) / 2) *
        ∫ g : Fin r → ℝ,
          Complex.exp (-(1 / 2 : ℂ) * ∑ k : Fin r, (g k : ℂ) ^ 2) * f g := by
  rw [stdRealGaussianPi_eq_withDensity,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (ae_of_all _ fun _ ↦ ENNReal.prod_lt_top fun _ _ ↦ ENNReal.ofReal_lt_top),
    ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun g ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_prod, Complex.real_smul, Complex.ofReal_prod]
  have hprod : (∏ k : Fin r, ((ENNReal.ofReal (gaussianPDFReal 0 1 (g k))).toReal : ℂ)) =
      ((2 * π : ℝ) : ℂ) ^ (-(r : ℂ) / 2) *
        Complex.exp (-(1 / 2 : ℂ) * ∑ k : Fin r, (g k : ℂ) ^ 2) := by
    have hfac : ∀ k : Fin r, ((ENNReal.ofReal (gaussianPDFReal 0 1 (g k))).toReal : ℂ) =
        ((Real.sqrt (2 * π))⁻¹ : ℂ) * Complex.exp (-(1 / 2 : ℂ) * (g k : ℂ) ^ 2) := fun k ↦ by
      rw [ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 (g k)),
        TauCeti.Probability.gaussianPDFReal_zero_one, Complex.ofReal_mul, Complex.ofReal_inv,
        Complex.ofReal_exp]
      congr 1; exact congrArg Complex.exp (by push_cast; ring)
    simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Complex.exp_sum, ← Finset.mul_sum]
    congr 1
    have h2pi : (0 : ℝ) ≤ 2 * π := by positivity
    rw [← Complex.ofReal_inv, ← Complex.ofReal_pow, Real.sqrt_eq_rpow,
      ← Real.rpow_neg h2pi, ← Real.rpow_mul_natCast h2pi, Complex.ofReal_cpow h2pi]
    congr 1; push_cast; ring
  rw [hprod, mul_assoc]

private lemma sum_lin_and_sq_mulVec {d r : ℕ} (L : Matrix (Fin d) (Fin r) ℂ) (u : Fin d → ℂ)
    (g : Fin r → ℝ) :
    (∑ a : Fin d, u a * (L *ᵥ (Complex.ofReal ∘ g)) a) =
        ∑ i : Fin r, (Lᵀ *ᵥ u) i * (g i : ℂ) ∧
    (∑ a : Fin d, ((L *ᵥ (Complex.ofReal ∘ g)) a) ^ 2) =
        ∑ i : Fin r, ∑ j : Fin r, (g i : ℂ) * (Lᵀ * L) i j * (g j : ℂ) := by
  refine ⟨?_, ?_⟩
  · simp only [mulVec, dotProduct, Function.comp_apply, Matrix.transpose_apply, Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring
  · simp only [sq, mulVec, dotProduct, Function.comp_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
    trans ∑ a, ∑ i, ∑ j, L a i * (g i : ℂ) * (L a j * (g j : ℂ))
    · refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring

private lemma quadForm_L_inv_LT {d r : ℕ} (L : Matrix (Fin d) (Fin r) ℂ)
    (A : Matrix (Fin r) (Fin r) ℂ) (u : Fin d → ℂ) :
    (∑ i : Fin r, ∑ j : Fin r, (Lᵀ *ᵥ u) i * A i j * (Lᵀ *ᵥ u) j) =
      ∑ a : Fin d, ∑ b : Fin d, u a * (L * A * Lᵀ) a b * u b := by
  simp only [mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul,
    Finset.mul_sum]
  trans ∑ a, ∑ b, ∑ j, ∑ i, u a * (L a i * A i j * L b j) * u b
  · trans ∑ i, ∑ j, ∑ a, ∑ b, u a * (L a i * A i j * L b j) * u b
    · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    · rw [Finset.sum_comm]
      trans ∑ j, ∑ a, ∑ i, ∑ b, u a * (L a i * A i j * L b j) * u b
      · exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      trans ∑ j, ∑ b, ∑ i, u a * (L a i * A i j * L b j) * u b
      · exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
      exact Finset.sum_comm
  · rfl

private lemma integral_cexp_linear_signed_half_sq_stdRealGaussianPi {d r : ℕ} (s : ℂ)
    {L : Matrix (Fin d) (Fin r) ℂ} (hL : (1 - s • (Lᵀ * L)).HasPosDefRealPart) (u : Fin d → ℂ) :
    ∫ g : Fin r → ℝ,
        Complex.exp (∑ a : Fin d, u a * (L *ᵥ (Complex.ofReal ∘ g)) a +
          s * ((1 / 2 : ℂ) * ∑ a : Fin d, ((L *ᵥ (Complex.ofReal ∘ g)) a) ^ 2))
      ∂(stdRealGaussianPi r) =
      (1 - s • (Lᵀ * L)).gaussianDetInvSqrt *
        Complex.exp ((1 / 2 : ℂ) *
          ∑ a : Fin d, ∑ b : Fin d,
            u a * (L * (1 - s • (Lᵀ * L))⁻¹ * Lᵀ : Matrix (Fin d) (Fin d) ℂ) a b * u b) := by
  rw [stdRealGaussianPi_integral_eq_cexp_volume]
  have hrew : (fun g : Fin r → ℝ ↦
      Complex.exp (-(1 / 2 : ℂ) * ∑ k : Fin r, (g k : ℂ) ^ 2) *
        Complex.exp (∑ a : Fin d, u a * (L *ᵥ (Complex.ofReal ∘ g)) a +
          s * ((1 / 2 : ℂ) * ∑ a : Fin d, ((L *ᵥ (Complex.ofReal ∘ g)) a) ^ 2))) =
      fun g ↦ Complex.exp (-(1 / 2 : ℂ) *
        (∑ i : Fin r, ∑ j : Fin r,
          (g i : ℂ) * ((1 - s • (Lᵀ * L)) : Matrix (Fin r) (Fin r) ℂ) i j * (g j : ℂ)) +
        ∑ i : Fin r, (Lᵀ *ᵥ u) i * (g i : ℂ)) := by
    ext g; rw [← Complex.exp_add]; congr 1
    obtain ⟨hlin, hquad⟩ := sum_lin_and_sq_mulVec L u g
    have h1 : (∑ i : Fin r, ∑ j : Fin r,
          (g i : ℂ) * ((1 - s • (Lᵀ * L)) : Matrix (Fin r) (Fin r) ℂ) i j * (g j : ℂ)) =
        (∑ k : Fin r, (g k : ℂ) ^ 2) -
          s * ∑ i : Fin r, ∑ j : Fin r, (g i : ℂ) * (Lᵀ * L) i j * (g j : ℂ) := by
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, mul_sub, sub_mul,
        Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ ?_; simp [Matrix.one_apply, sq]
      · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hlin, hquad, h1]; ring
  rw [hrew, hL.integral_cexp_neg_half_quadForm_add_linear (Lᵀ *ᵥ u), quadForm_L_inv_LT]

/-- **Standard Gaussian quadratic MGF (plus sign)**: for `L : Matrix (Fin d) (Fin r) ℂ` with
`(1 - Lᵀ * L).HasPosDefRealPart` and `u : Fin d → ℂ`, the expectation of
`exp (uᵀ (L g) + 1/2 ∑ (L g)_a^2)` under `stdRealGaussianPi r` equals
`(1 - Lᵀ * L).gaussianDetInvSqrt * exp (1/2 uᵀ L (1 - Lᵀ L)⁻¹ Lᵀ u)`. -/
theorem integral_cexp_linear_add_half_sq_stdRealGaussianPi {d r : ℕ}
    {L : Matrix (Fin d) (Fin r) ℂ} (hL : (1 - Lᵀ * L).HasPosDefRealPart) (u : Fin d → ℂ) :
    ∫ g : Fin r → ℝ,
        Complex.exp (∑ a : Fin d, u a * (L *ᵥ (Complex.ofReal ∘ g)) a +
          (1 / 2 : ℂ) * ∑ a : Fin d, ((L *ᵥ (Complex.ofReal ∘ g)) a) ^ 2)
      ∂(stdRealGaussianPi r) =
      (1 - Lᵀ * L).gaussianDetInvSqrt *
        Complex.exp ((1 / 2 : ℂ) *
          ∑ a : Fin d, ∑ b : Fin d,
            u a * (L * (1 - Lᵀ * L)⁻¹ * Lᵀ : Matrix (Fin d) (Fin d) ℂ) a b * u b) := by
  simpa only [one_smul, one_mul] using
    integral_cexp_linear_signed_half_sq_stdRealGaussianPi (1 : ℂ) (by simpa using hL) u

/-- **Standard Gaussian quadratic MGF (minus sign)**: for `L : Matrix (Fin d) (Fin r) ℂ` with
`(1 + Lᵀ * L).HasPosDefRealPart` and `u : Fin d → ℂ`, the expectation of
`exp (uᵀ (L g) - 1/2 ∑ (L g)_a^2)` under `stdRealGaussianPi r` equals
`(1 + Lᵀ * L).gaussianDetInvSqrt * exp (1/2 uᵀ L (1 + Lᵀ L)⁻¹ Lᵀ u)`. -/
theorem integral_cexp_linear_sub_half_sq_stdRealGaussianPi {d r : ℕ}
    {L : Matrix (Fin d) (Fin r) ℂ} (hL : (1 + Lᵀ * L).HasPosDefRealPart) (u : Fin d → ℂ) :
    ∫ g : Fin r → ℝ,
        Complex.exp (∑ a : Fin d, u a * (L *ᵥ (Complex.ofReal ∘ g)) a -
          (1 / 2 : ℂ) * ∑ a : Fin d, ((L *ᵥ (Complex.ofReal ∘ g)) a) ^ 2)
      ∂(stdRealGaussianPi r) =
      (1 + Lᵀ * L).gaussianDetInvSqrt *
        Complex.exp ((1 / 2 : ℂ) *
          ∑ a : Fin d, ∑ b : Fin d,
            u a * (L * (1 + Lᵀ * L)⁻¹ * Lᵀ : Matrix (Fin d) (Fin d) ℂ) a b * u b) := by
  have h1 : (1 - (-1 : ℂ) • (Lᵀ * L)) = 1 + Lᵀ * L := by
    rw [neg_one_smul, sub_neg_eq_add]
  have h := integral_cexp_linear_signed_half_sq_stdRealGaussianPi (-1 : ℂ) (by rwa [h1]) u
  rw [h1] at h
  simpa only [neg_one_mul, ← sub_eq_add_neg] using h

end QuadraticMGF

end ProbabilityTheory

/-! ### 4. Non-Vacuity and Sharpness Witnesses -/

namespace Matrix

/-- Non-vacuity witness: `1 + I • 1` on `Fin 2` has positive-definite real part. -/
theorem hasPosDefRealPart_one_add_I_fin_two :
    ((1 : Matrix (Fin 2) (Fin 2) ℂ) +
      Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ)).HasPosDefRealPart := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one]
  · have hre : ((1 : Matrix (Fin 2) (Fin 2) ℂ) +
        Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ)).map Complex.re = 1 := by
      ext i j; by_cases hij : i = j
      · subst hij; simp [Matrix.one_apply_eq]
      · simp [Matrix.one_apply_ne hij]
    rw [hre]
    exact posDef_one_real 2

/-- Sharpness / negative witness: `-1` on `Fin 2` does not have positive-definite real part. -/
theorem not_hasPosDefRealPart_neg_one_fin_two :
    ¬ (-1 : Matrix (Fin 2) (Fin 2) ℂ).HasPosDefRealPart := by
  intro h
  have hpos := h.2.diag_pos (i := (0 : Fin 2))
  simp at hpos; linarith

/-- Concrete evaluation witness: `(2 • 1).gaussianDetInvSqrt = 2⁻¹` on `Fin 2`. -/
theorem gaussianDetInvSqrt_two_smul_one_fin_two :
    ((2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).gaussianDetInvSqrt = (2 : ℂ)⁻¹ := by
  have hmap : ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).map Complex.ofReal =
      (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j; by_cases hij : i = j
    · subst hij; simp [Matrix.one_apply_eq]
    · simp [Matrix.one_apply_ne hij]
  have hpos : ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef := by
    refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun x hx ↦ ?_⟩
    · ext i j; by_cases hij : i = j
      · subst hij; simp [Matrix.conjTranspose_apply]
      · simp [Matrix.conjTranspose_apply, Matrix.one_apply_ne hij,
          Matrix.one_apply_ne (Ne.symm hij)]
    · obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
      have hsum : 0 < ∑ i : Fin 2, (x i) ^ 2 :=
        Finset.sum_pos' (fun i _ ↦ sq_nonneg (x i)) ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩
      have heq : star x ⬝ᵥ (((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ x) =
          2 * ∑ i : Fin 2, (x i) ^ 2 := by
        simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct, Pi.smul_apply, smul_eq_mul,
          star_trivial, Finset.mul_sum, sq]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [heq]; linarith
  rw [← hmap, hpos.gaussianDetInvSqrt_map_ofReal]
  have hdet : ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = 4 := by
    rw [Matrix.det_smul, Matrix.det_one, Fintype.card_fin]; norm_num
  rw [hdet, show Real.sqrt 4 = 2 by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)]
  push_cast; rfl

end Matrix

namespace ProbabilityTheory

/-- Concrete Wick witness at order `4` (`E = 2`): the fourth moment of a standard normal
coordinate under `stdRealGaussianPi 1` equals `3`. -/
theorem wick_fourth_moment_stdRealGaussianPi_one :
    ∫ g : Fin 1 → ℝ, (g 0 : ℂ) ^ 4 ∂(stdRealGaussianPi 1) = 3 := by
  have h := integral_prod_linForm_stdRealGaussianPi_even (E := 2) (r := 1) (fun _ _ ↦ (1 : ℂ))
  have hlhs : (fun g : Fin 1 → ℝ ↦ ∏ j : Fin (2 * 2), linForm (fun _ _ ↦ (1 : ℂ)) j g) =
      fun g ↦ (g 0 : ℂ) ^ 4 := by ext g; simp [linForm_apply]
  rw [hlhs] at h; rw [h]
  have hterm : ∀ P ∈ Finset.univ.filter
      (fun P : Finpartition (Finset.univ : Finset (Fin (2 * 2))) ↦ P.IsPairing),
      ∏ B ∈ P.parts, blockPairCov (fun (_ : Fin (2 * 2)) (_ : Fin 1) ↦ (1 : ℂ)) B = 1 := by
    intro P hP
    refine Finset.prod_eq_one fun B hB ↦ ?_
    obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp
      (Finpartition.isPairing_iff.mp (Finset.mem_filter.mp hP).2 B hB)
    simp [blockPairCov_pair _ hij]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one,
    card_isPairing_fin_two_mul 2]
  norm_num [Nat.doubleFactorial]

end ProbabilityTheory
