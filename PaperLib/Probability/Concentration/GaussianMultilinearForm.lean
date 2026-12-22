module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real

import PaperLib.Probability.Concentration.GaussianLinearForm
import PaperLib.Probability.Concentration.SubWeibullBernstein
import PaperLib.Probability.Moments.SubGaussianMoments
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Variance
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Multilinear Tensor-Product Gaussian Forms and $L^p$ Decoupling

Universe-polymorphic probability foundations for linear and $d$-mode multilinear forms in
independent standard Gaussian random variables under standard Lean axioms, establishing exact
isometric second moments, sub-Gaussian linear $L^p$ bounds, inductive $d$-mode tensor-product
$L^p$ decoupling, flat `Sigma`-indexed product bridges, and non-vacuity and mode-independence
sharpness witnesses.

## Main declarations

- `ProbabilityTheory.gaussianSubgaussianConst`: universal sub-Gaussian $L^p$ moment constant
  ($C = 2$).
- `ProbabilityTheory.integral_sq_gaussian_linearForm`,
  `ProbabilityTheory.rpow_integral_abs_gaussian_linearForm_le`: exact second moment and $L^p$
  moment bound for linear forms in independent standard Gaussians.
- `ProbabilityTheory.integrable_abs_rpow_multilinear_gaussian`,
  `ProbabilityTheory.integral_sq_multilinear_gaussian`,
  `ProbabilityTheory.rpow_integral_abs_multilinear_gaussian_le`: integrability, isometric second
  moment, and $(C\sqrt{p})^d \|y\|_2$ $L^p$ bound for $d$-mode tensor-product Gaussian forms.
- `ProbabilityTheory.integral_sq_multilinear_gaussian_sigma`,
  `ProbabilityTheory.rpow_integral_abs_multilinear_gaussian_sigma_le`: flat `Sigma`-indexed
  product Gaussian bridges.
- `ProbabilityTheory.gaussianMultilinearForm_bilinear_fin_two_witness`,
  `ProbabilityTheory.gaussian_coupled_vs_decoupled_second_moment`: non-vacuity and
  mode-independence sharpness witnesses.

## References

* Hussam Al Daas, Grey Ballard, Laura Grigori, Mariana Martinez Aguilar, Arvind K. Saibaba, et
  al., *Adaptive Randomized Tensor Train Rounding Using Khatri–Rao Products*, arXiv:2511.03598
  (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Finset Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

private lemma integrable_sum_finset {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (mem_insert_self a s)).add (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

private lemma integral_sum_finset {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (mem_insert_self a s))
      (integrable_sum_finset s fun i hi ↦ hf i (mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (mem_insert_of_mem hi)]

private lemma memLp_sum_finset {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p : ℝ≥0∞} (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, MemLp (f i) p μ) :
    MemLp (∑ i ∈ s, f i) p μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (mem_insert_self a s)).add (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

private lemma rpow_cancel_one_div_le {a b p : ℝ} (ha : 0 ≤ a) (hp : 0 < p)
    (h : a ^ (1 / p) ≤ b) : a ≤ b ^ p := by
  have h1 := Real.rpow_le_rpow (Real.rpow_nonneg ha _) h hp.le
  rwa [← Real.rpow_mul ha, one_div_mul_cancel hp.ne', Real.rpow_one] at h1

section MultilinearGaussianDecoupling

/-- Explicit universal sub-Gaussian $L^p$ moment constant ($C = 2 \ge 1$) for Gaussian linear
and multilinear forms. -/
def gaussianSubgaussianConst : ℝ := 2

/-- Definitional value of `gaussianSubgaussianConst`. -/
theorem gaussianSubgaussianConst_def : gaussianSubgaussianConst = 2 := by rfl

/-- Constant-evaluation simp bridge for `gaussianSubgaussianConst`. -/
@[simp, grind =]
theorem gaussianSubgaussianConst_eq_two : gaussianSubgaussianConst = 2 := by rfl

/-- Positivity of `gaussianSubgaussianConst`. -/
theorem gaussianSubgaussianConst_pos : 0 < gaussianSubgaussianConst := by
  rw [gaussianSubgaussianConst_def]; norm_num

/-- `gaussianSubgaussianConst` is at least `1`. -/
theorem one_le_gaussianSubgaussianConst : 1 ≤ gaussianSubgaussianConst := by
  rw [gaussianSubgaussianConst_def]; norm_num

private lemma factorial_le_pow_pred : ∀ k : ℕ, 1 ≤ k → (k.factorial : ℝ) ≤ (k : ℝ) ^ (k - 1)
  | 0, hk => absurd hk (by omega)
  | 1, _ => by simp
  | k + 2, _ => by
      have ih := factorial_le_pow_pred (k + 1) (by omega)
      simp only [Nat.add_sub_cancel] at ih ⊢
      rw [Nat.factorial_succ, Nat.cast_mul, show k + 2 - 1 = k + 1 by omega, pow_succ']
      exact mul_le_mul_of_nonneg_left (ih.trans (pow_le_pow_left₀ (by positivity)
        (by exact_mod_cast (by omega : k + 1 ≤ k + 2)) k)) (by positivity)

private lemma gamma_half_add_one_le_rpow {p : ℝ} (hp : 2 ≤ p) :
    Real.Gamma (p / 2 + 1) ≤ p ^ (p / 2) := by
  set k : ℕ := ⌈p / 2⌉₊
  have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by linarith)).ne'
  have hlt : (k : ℝ) < p / 2 + 1 := Nat.ceil_lt_add_one (by positivity)
  calc Real.Gamma (p / 2 + 1)
      ≤ Real.Gamma ((k : ℝ) + 1) :=
        gamma_le_gamma_of_one_le (by linarith) (by linarith [Nat.le_ceil (p / 2)])
          (by exact_mod_cast (by omega : 2 ≤ k + 1))
    _ = (k.factorial : ℝ) := Real.Gamma_nat_eq_factorial k
    _ ≤ p ^ (k - 1) := (factorial_le_pow_pred k hk1).trans
        (pow_le_pow_left₀ (by positivity) (by linarith) (k - 1))
    _ = p ^ ((k - 1 : ℕ) : ℝ) := (Real.rpow_natCast p (k - 1)).symm
    _ ≤ p ^ (p / 2) := Real.rpow_le_rpow_of_exponent_le (by linarith)
        (by rw [Nat.cast_sub hk1, Nat.cast_one]; linarith)

/-- Exact second moment of a linear form in independent standard Gaussian coordinates:
$\int (\sum_j u_j x_j)^2\,d\gamma^{\otimes \alpha}(x) = \sum_j u_j^2$. -/
theorem integral_sq_gaussian_linearForm {α : Type*} [Fintype α] (u : α → ℝ) :
    ∫ x, (∑ j : α, u j * x j) ^ 2 ∂Measure.pi (fun _ : α ↦ gaussianReal 0 1) =
      ∑ j : α, u j ^ 2 := by
  classical
  set μ : Measure (α → ℝ) := Measure.pi (fun _ : α ↦ gaussianReal 0 1)
  let Y : α → (α → ℝ) → ℝ := fun j x ↦ u j * x j
  have hlaw : ∀ j : α, HasLaw (fun x : α → ℝ ↦ x j) (gaussianReal 0 1) μ := fun j ↦
    ⟨(measurable_pi_apply j).aemeasurable,
      (MeasureTheory.measurePreserving_eval (fun _ : α ↦ gaussianReal 0 1) j).map_eq⟩
  have hindep : iIndepFun Y μ :=
    (iIndepFun_pi (μ := fun _ : α ↦ gaussianReal 0 1) fun _ ↦ aemeasurable_id).comp
      (fun j z ↦ u j * z) fun _ ↦ measurable_const.mul measurable_id
  have hmem2 : ∀ j : α, MemLp (Y j) 2 μ := fun j ↦ by
    simpa using ((hlaw j).hasSubgaussianMGF_gaussianReal_zero.const_mul (u j)).memLp 2
  have hsum_mean0 : ∫ x, (∑ j : α, Y j x) ∂μ = 0 := by
    rw [integral_sum_finset Finset.univ fun j _ ↦ (hmem2 j).integrable one_le_two]
    exact Finset.sum_eq_zero fun j _ ↦ by
      change ∫ x, u j * (fun x : α → ℝ ↦ x j) x ∂μ = 0
      rw [integral_const_mul, (hlaw j).integral_eq, integral_id_gaussianReal, mul_zero]
  have hvar_sum : Var[∑ j : α, Y j; μ] = ∑ j : α, u j ^ 2 := by
    rw [IndepFun.variance_sum (fun j _ ↦ hmem2 j) (fun _ _ _ _ hij ↦ hindep.indepFun hij)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change Var[fun x ↦ u j * (fun x : α → ℝ ↦ x j) x; μ] = u j ^ 2
    rw [variance_const_mul, (hlaw j).variance_eq, variance_id_gaussianReal, NNReal.coe_one,
      mul_one]
  rw [show (∑ j : α, Y j) = fun x ↦ ∑ j : α, Y j x by ext; simp,
    variance_eq_integral (Finset.aemeasurable_fun_sum Finset.univ fun j _ ↦
      (hmem2 j).aestronglyMeasurable.aemeasurable)] at hvar_sum
  simpa only [hsum_mean0, sub_zero] using hvar_sum

/-- **Sub-Gaussian $L^p$ bound for standard Gaussian linear forms**: for every finite index type
$\alpha$, weights $u \colon \alpha \to \mathbb{R}$, and real $p \ge 1$,
$(\int |\sum_j u_j x_j|^p\,d\gamma^{\otimes \alpha}(x))^{1/p} \le
C \sqrt{p} (\sum_j u_j^2)^{1/2}$. -/
theorem rpow_integral_abs_gaussian_linearForm_le {α : Type*} [Fintype α] (u : α → ℝ)
    {p : ℝ} (hp : 1 ≤ p) :
    (∫ x, |∑ j : α, u j * x j| ^ p ∂Measure.pi (fun _ : α ↦ gaussianReal 0 1)) ^ (1 / p) ≤
      gaussianSubgaussianConst * Real.sqrt p * Real.sqrt (∑ j : α, u j ^ 2) := by
  set μ : Measure (α → ℝ) := Measure.pi (fun _ : α ↦ gaussianReal 0 1)
  have hlaw : ∀ j : α, HasLaw (fun x : α → ℝ ↦ x j) (gaussianReal 0 1) μ := fun j ↦
    ⟨(measurable_pi_apply j).aemeasurable,
      (MeasureTheory.measurePreserving_eval (fun _ : α ↦ gaussianReal 0 1) j).map_eq⟩
  have hsub := hasSubgaussianMGF_sum_mul_of_hasLaw_gaussianReal
    (iIndepFun_pi (μ := fun _ : α ↦ gaussianReal 0 1) fun _ ↦ aemeasurable_id) hlaw u Finset.univ
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  rcases le_total p 2 with hp2 | hp2
  · have h2 : (∫ x, |∑ j : α, u j * x j| ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) =
        Real.sqrt (∑ j : α, u j ^ 2) := by
      rw [← Real.sqrt_eq_rpow, show (fun x : α → ℝ ↦ |∑ j : α, u j * x j| ^ (2 : ℝ)) =
        fun x ↦ (∑ j : α, u j * x j) ^ 2 from by ext x; rw [Real.rpow_two, sq_abs],
        integral_sq_gaussian_linearForm]
    have hge1 : 1 ≤ gaussianSubgaussianConst * Real.sqrt p := by
      nlinarith [one_le_gaussianSubgaussianConst, Real.one_le_sqrt.mpr hp]
    exact ((rpow_integral_abs_rpow_le_of_le hp0 hp2
      (by simpa using hsub.memLp 2)).trans_eq h2).trans
      ((one_mul _).symm.trans_le (mul_le_mul_of_nonneg_right hge1 (Real.sqrt_nonneg _)))
  · have hmgf := hsub.rpow_integral_abs_rpow_le hp0
    simp only [id_eq, NNReal.coe_sum] at hmgf
    have h1 : (2 * Real.Gamma (p / 2 + 1)) ^ (1 / p) ≤ Real.sqrt 2 * Real.sqrt p := by
      calc (2 * Real.Gamma (p / 2 + 1)) ^ (1 / p)
          ≤ (2 * p ^ (p / 2)) ^ (1 / p) := Real.rpow_le_rpow (by positivity)
            (mul_le_mul_of_nonneg_left (gamma_half_add_one_le_rpow hp2) zero_le_two)
              (by positivity)
        _ = (2 : ℝ) ^ (1 / p) * (p ^ (p / 2)) ^ (1 / p) :=
            Real.mul_rpow zero_le_two (Real.rpow_nonneg hp0.le _)
        _ ≤ Real.sqrt 2 * Real.sqrt p := by
            rw [← Real.rpow_mul hp0.le, show p / 2 * (1 / p) = 1 / 2 by field_simp [hp0.ne'],
              ← Real.sqrt_eq_rpow, Real.sqrt_eq_rpow 2]
            exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le one_le_two
              (one_div_le_one_div_of_le zero_lt_two hp2)) (Real.sqrt_nonneg p)
    refine hmgf.trans ?_
    rw [Real.sqrt_mul zero_le_two, ← mul_assoc, gaussianSubgaussianConst_def]
    exact mul_le_mul
      ((mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg 2)).trans_eq
        (by rw [mul_right_comm, Real.mul_self_sqrt zero_le_two]))
      (Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ ↦ (mul_one (u j ^ 2)).le))
      (Real.sqrt_nonneg _) (by positivity)

private lemma finset_prod_rpow_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (r : ℝ) : (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, (f i) ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Real.mul_rpow (hf a (mem_insert_self a s))
      (Finset.prod_nonneg fun i hi ↦ hf i (mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (mem_insert_of_mem hi)]

private lemma memLp_multilinear_gaussian {d : ℕ} {α : Fin d → Type*} [∀ k, Fintype (α k)]
    (y : ((k : Fin d) → α k) → ℝ) (q : ℝ≥0) :
    MemLp (fun ω : (k : Fin d) → α k → ℝ ↦
      ∑ idx : ((k : Fin d) → α k), y idx * ∏ k : Fin d, ω k (idx k)) (q : ℝ≥0∞)
      (Measure.pi fun k : Fin d ↦ Measure.pi fun _ : α k ↦ gaussianReal 0 1) := by
  set ν : (k : Fin d) → Measure (α k → ℝ) := fun k ↦ Measure.pi fun _ : α k ↦ gaussianReal 0 1
  rw [show (fun ω : (k : Fin d) → α k → ℝ ↦ ∑ idx, y idx * ∏ k, ω k (idx k)) =
      ∑ idx : ((k : Fin d) → α k), fun ω ↦ y idx * ∏ k : Fin d, ω k (idx k) from by ext; simp]
  refine memLp_sum_finset Finset.univ fun idx _ ↦ MemLp.const_mul ?_ (y idx)
  have hmeas : Measurable (fun ω : (k : Fin d) → α k → ℝ ↦ ∏ k : Fin d, ω k (idx k)) :=
    Finset.measurable_prod Finset.univ fun k _ ↦
      (measurable_pi_apply (idx k)).comp (measurable_pi_apply k)
  rcases eq_or_ne q 0 with rfl | hq0
  · exact memLp_zero_iff.mpr ⟨hmeas.aestronglyMeasurable, measure_lt_top _ _⟩
  · rw [← integrable_norm_rpow_iff hmeas.aestronglyMeasurable
      (ENNReal.coe_ne_zero.mpr hq0) ENNReal.coe_ne_top]
    refine ⟨(hmeas.norm.pow_const _).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ by positivity)).mpr ?_⟩
    let g : (k : Fin d) → (α k → ℝ) → ℝ≥0∞ :=
      fun k f ↦ ENNReal.ofReal (|f (idx k)| ^ (q : ℝ))
    rw [show (fun ω : (k : Fin d) → α k → ℝ ↦
        ENNReal.ofReal (‖∏ k : Fin d, ω k (idx k)‖ ^ ((q : ℝ≥0∞).toReal))) =
        fun ω ↦ ∏ k : Fin d, g k (ω k) from by
          ext ω
          rw [ENNReal.coe_toReal, Real.norm_eq_abs, Finset.abs_prod,
            finset_prod_rpow_nonneg _ _ (fun _ _ ↦ abs_nonneg _),
            ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ by positivity],
      TauCeti.lintegral_fintype_prod_eq_prod ν (f := g) fun k ↦
        ((continuous_abs.measurable.comp
          (measurable_pi_apply (idx k) : Measurable fun x : α k → ℝ ↦ x (idx k))).pow_const
            (q : ℝ)).ennreal_ofReal]
    refine ENNReal.prod_lt_top fun k _ ↦ ?_
    have hlaw : HasLaw (fun x : α k → ℝ ↦ x (idx k)) (gaussianReal 0 1) (ν k) :=
      ⟨(measurable_pi_apply (idx k)).aemeasurable,
        (MeasureTheory.measurePreserving_eval (fun _ : α k ↦ gaussianReal 0 1) (idx k)).map_eq⟩
    rw [← hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ by positivity)]
    exact (((hlaw.hasSubgaussianMGF_gaussianReal_zero.memLp q).integrable_norm_rpow
      (ENNReal.coe_ne_zero.mpr hq0) ENNReal.coe_ne_top).congr (ae_of_all _ fun x ↦ by
        change ‖x (idx k)‖ ^ (q : ℝ≥0∞).toReal = |x (idx k)| ^ (q : ℝ)
        rw [ENNReal.coe_toReal, Real.norm_eq_abs])).hasFiniteIntegral

/-- Integrability of $|M_d(y)|^p$ for every $p \ge 0$ on the $d$-mode product Gaussian space. -/
theorem integrable_abs_rpow_multilinear_gaussian {d : ℕ} {α : Fin d → Type*}
    [∀ k, Fintype (α k)] (y : ((k : Fin d) → α k) → ℝ) {p : ℝ} (hp : 0 ≤ p) :
    Integrable (fun ω : (k : Fin d) → α k → ℝ ↦
      |∑ idx : ((k : Fin d) → α k), y idx * ∏ k : Fin d, ω k (idx k)| ^ p)
      (Measure.pi fun k : Fin d ↦ Measure.pi fun _ : α k ↦ gaussianReal 0 1) := by
  rcases eq_or_lt_of_le hp with rfl | hp_pos
  · simp
  · let pNN : ℝ≥0 := ⟨p, hp_pos.le⟩
    exact ((memLp_multilinear_gaussian y pNN).integrable_norm_rpow
      (ENNReal.coe_ne_zero.mpr (NNReal.coe_ne_zero.mp hp_pos.ne')) ENNReal.coe_ne_top).congr
      (ae_of_all _ fun ω ↦ by
        change ‖∑ idx, y idx * ∏ k, ω k (idx k)‖ ^ (pNN : ℝ≥0∞).toReal =
          |∑ idx, y idx * ∏ k, ω k (idx k)| ^ p
        rw [ENNReal.coe_toReal, Real.norm_eq_abs]; rfl)

private lemma multilinear_piFinSuccAbove_eq {d : ℕ} {α : Fin (d + 1) → Type*}
    [∀ k, Fintype (α k)] (y : ((k : Fin (d + 1)) → α k) → ℝ)
    (x₀ : α 0 → ℝ) (ω' : (j : Fin d) → α (Fin.succAbove 0 j) → ℝ) :
    (∑ idx : ((k : Fin (d + 1)) → α k), y idx *
      ∏ k : Fin (d + 1),
        (MeasurableEquiv.piFinSuccAbove (fun k : Fin (d + 1) ↦ α k → ℝ) 0).symm (x₀, ω') k
          (idx k)) =
      ∑ i₀ : α 0, (∑ idx' : ((j : Fin d) → α (Fin.succAbove 0 j)),
        y (Fin.insertNthEquiv α 0 (i₀, idx')) * ∏ j : Fin d, ω' j (idx' j)) * x₀ i₀ := by
  rw [← (Fin.insertNthEquiv α 0).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i₀ _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun idx' _ ↦ ?_
  rw [Fin.prod_univ_succAbove _ 0, MeasurableEquiv.piFinSuccAbove_symm_apply,
    Fin.insertNthEquiv_apply, Fin.insertNthEquiv_apply, Fin.insertNth_apply_same,
    Fin.insertNth_apply_same, Finset.prod_congr rfl fun j _ ↦ by
      rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]]
  ring

/-- **Exact second moment of a $d$-linear tensor-product Gaussian form**:
$\int (\sum_{\mathrm{idx}} y_{\mathrm{idx}} \prod_{k < d} \omega_k(\mathrm{idx}_k))^2\,d\mu =
\sum_{\mathrm{idx}} y_{\mathrm{idx}}^2$. -/
theorem integral_sq_multilinear_gaussian {d : ℕ} {α : Fin d → Type*} [∀ k, Fintype (α k)]
    (y : ((k : Fin d) → α k) → ℝ) :
    ∫ ω, (∑ idx : ((k : Fin d) → α k), y idx * ∏ k : Fin d, ω k (idx k)) ^ 2
      ∂Measure.pi (fun k : Fin d ↦ Measure.pi fun _ : α k ↦ gaussianReal 0 1) =
      ∑ idx : ((k : Fin d) → α k), (y idx) ^ 2 := by
  induction d with
  | zero =>
    simp_rw [show ∀ ω : (k : Fin 0) → α k → ℝ,
      (∑ idx : ((k : Fin 0) → α k), y idx * ∏ k : Fin 0, ω k (idx k)) = y default from fun _ ↦ by
        rw [Fintype.sum_unique, Finset.univ_eq_empty, Finset.prod_empty, mul_one],
      integral_const, probReal_univ, one_smul]
    rw [Fintype.sum_unique]
  | succ d ih =>
    set ν : (k : Fin (d + 1)) → Measure (α k → ℝ) :=
      fun k ↦ Measure.pi fun _ : α k ↦ gaussianReal 0 1
    have hint_sq : Integrable (fun ω : (k : Fin (d + 1)) → α k → ℝ ↦
        (∑ idx, y idx * ∏ k, ω k (idx k)) ^ 2) (Measure.pi ν) :=
      (integrable_abs_rpow_multilinear_gaussian y zero_le_two).congr
        (ae_of_all _ fun ω ↦
          show |∑ idx, y idx * ∏ k, ω k (idx k)| ^ (2 : ℝ) =
            (∑ idx, y idx * ∏ k, ω k (idx k)) ^ 2 by rw [Real.rpow_two, sq_abs])
    rw [TauCeti.integral_pi_succ ν, integral_prod_symm _ (TauCeti.integrable_pi_succ ν hint_sq)]
    simp_rw [show ∀ ω' : (j : Fin d) → α (Fin.succAbove 0 j) → ℝ,
      ∫ x₀ : α 0 → ℝ, (∑ idx, y idx * ∏ k,
        (MeasurableEquiv.piFinSuccAbove (fun k : Fin (d + 1) ↦ α k → ℝ) 0).symm
          (x₀, ω') k (idx k)) ^ 2 ∂ν 0 =
      ∑ i₀ : α 0, (∑ idx', y (Fin.insertNthEquiv α 0 (i₀, idx')) *
        ∏ j : Fin d, ω' j (idx' j)) ^ 2 from fun ω' ↦ by
      rw [integral_congr_ae (ae_of_all _ fun x₀ ↦
        congrArg (· ^ 2) (multilinear_piFinSuccAbove_eq (α := α) y x₀ ω')),
        integral_sq_gaussian_linearForm]]
    rw [integral_sum_finset Finset.univ fun i₀ _ ↦
      (integrable_abs_rpow_multilinear_gaussian (α := fun j : Fin d ↦ α (Fin.succAbove 0 j))
        (fun idx' ↦ y (Fin.insertNthEquiv α 0 (i₀, idx'))) zero_le_two).congr
        (ae_of_all _ fun ω' ↦
          show |∑ idx', y (Fin.insertNthEquiv α 0 (i₀, idx')) * ∏ j, ω' j (idx' j)| ^ (2 : ℝ) =
            (∑ idx', y (Fin.insertNthEquiv α 0 (i₀, idx')) * ∏ j, ω' j (idx' j)) ^ 2 by
            rw [Real.rpow_two, sq_abs])]
    simp_rw [ih (α := fun j : Fin d ↦ α (Fin.succAbove 0 j))]
    rw [← Fintype.sum_prod_type (f := fun p ↦ (y (Fin.insertNthEquiv α 0 p)) ^ 2)]
    exact Equiv.sum_comp (Fin.insertNthEquiv α 0) (fun idx ↦ (y idx) ^ 2)

private lemma rpow_integral_abs_multilinear_gaussian_le_of_two_le :
    ∀ {d : ℕ} {α : Fin d → Type*} [∀ k, Fintype (α k)] (y : ((k : Fin d) → α k) → ℝ)
      {p : ℝ} (_ : 2 ≤ p),
      (∫ ω, |∑ idx : ((k : Fin d) → α k), y idx * ∏ k : Fin d, ω k (idx k)| ^ p
        ∂Measure.pi (fun k : Fin d ↦ Measure.pi fun _ : α k ↦ gaussianReal 0 1)) ^ (1 / p) ≤
        (gaussianSubgaussianConst * Real.sqrt p) ^ d *
          Real.sqrt (∑ idx : ((k : Fin d) → α k), (y idx) ^ 2)
  | 0, α, _, y, p, hp => by
    have hp0 : 0 < p := by linarith
    simp_rw [show ∀ ω : (k : Fin 0) → α k → ℝ,
      (∑ idx : ((k : Fin 0) → α k), y idx * ∏ k : Fin 0, ω k (idx k)) = y default from fun _ ↦ by
        rw [Fintype.sum_unique, Finset.univ_eq_empty, Finset.prod_empty, mul_one],
      integral_const, probReal_univ, one_smul, pow_zero, one_mul]
    rw [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one,
      Fintype.sum_unique, Real.sqrt_sq_eq_abs]
  | d + 1, α, _, y, p, hp => by
    have hp0 : 0 < p := by linarith
    set ν : (k : Fin (d + 1)) → Measure (α k → ℝ) :=
      fun k ↦ Measure.pi fun _ : α k ↦ gaussianReal 0 1
    set μ' : Measure ((j : Fin d) → α (Fin.succAbove 0 j) → ℝ) :=
      Measure.pi fun j : Fin d ↦ ν (Fin.succAbove 0 j)
    let u : ((j : Fin d) → α (Fin.succAbove 0 j) → ℝ) → α 0 → ℝ := fun ω' i₀ ↦
      ∑ idx' : ((j : Fin d) → α (Fin.succAbove 0 j)),
        y (Fin.insertNthEquiv α 0 (i₀, idx')) * ∏ j : Fin d, ω' j (idx' j)
    set C : ℝ := gaussianSubgaussianConst * Real.sqrt p
    have hC0 : 0 ≤ C := mul_nonneg gaussianSubgaussianConst_pos.le (Real.sqrt_nonneg p)
    set q : ℝ := p / 2
    have hq1 : 1 ≤ q := by dsimp [q]; linarith
    have hq0 : 0 < q := zero_lt_one.trans_le hq1
    let g : α 0 → ((j : Fin d) → α (Fin.succAbove 0 j) → ℝ) → ℝ := fun i₀ ω' ↦ (u ω' i₀) ^ 2
    have hsq_p : ∀ i₀ ω', |(u ω' i₀) ^ 2| ^ q = |u ω' i₀| ^ p := fun i₀ ω' ↦ by
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs, ← Real.rpow_natCast |u ω' i₀| 2,
        ← Real.rpow_mul (abs_nonneg _), show ((2 : ℕ) : ℝ) * q = p by dsimp [q]; ring]
    have hg_mem : ∀ i₀ : α 0, MemLp (g i₀) (ENNReal.ofReal q) μ' := fun i₀ ↦ by
      have hmeas : Measurable (g i₀) :=
        (Finset.measurable_sum Finset.univ fun idx' _ ↦
          measurable_const.mul (Finset.measurable_prod Finset.univ fun j _ ↦
            (measurable_pi_apply (idx' j)).comp (measurable_pi_apply j))).pow_const 2
      rw [← integrable_norm_rpow_iff hmeas.aestronglyMeasurable
        (by simp [hq0]) ENNReal.ofReal_ne_top]
      exact (integrable_abs_rpow_multilinear_gaussian (α := fun j : Fin d ↦ α (Fin.succAbove 0 j))
        (fun idx' ↦ y (Fin.insertNthEquiv α 0 (i₀, idx'))) hp0.le).congr (ae_of_all _ fun ω' ↦ by
          change |u ω' i₀| ^ p = ‖g i₀ ω'‖ ^ (ENNReal.ofReal q).toReal
          rw [ENNReal.toReal_ofReal hq0.le, Real.norm_eq_abs, hsq_p])
    have hsum_mem : MemLp (∑ i₀ : α 0, g i₀) (ENNReal.ofReal q) μ' :=
      memLp_sum_finset Finset.univ fun i₀ _ ↦ hg_mem i₀
    have hstep1 : ∫ ω, |∑ idx, y idx * ∏ k, ω k (idx k)| ^ p ∂Measure.pi ν ≤
        C ^ p * ∫ ω', (∑ i₀ : α 0, (u ω' i₀) ^ 2) ^ q ∂μ' := by
      have hpi := TauCeti.integrable_pi_succ ν (integrable_abs_rpow_multilinear_gaussian y hp0.le)
      rw [TauCeti.integral_pi_succ ν, integral_prod_symm _ hpi, ← integral_const_mul]
      refine integral_mono hpi.integral_prod_right (Integrable.const_mul
        ((hsum_mem.integrable_norm_rpow (by simp [hq0]) ENNReal.ofReal_ne_top).congr
          (ae_of_all _ fun ω' ↦ by
            simp only [Finset.sum_apply, g, ENNReal.toReal_ofReal hq0.le,
              Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]))
        (C ^ p)) fun ω' ↦ ?_
      rw [integral_congr_ae (ae_of_all _ fun x₀ ↦
        congrArg (fun z ↦ |z| ^ p) (multilinear_piFinSuccAbove_eq (α := α) y x₀ ω'))]
      have h := rpow_cancel_one_div_le (integral_nonneg fun _ ↦ by positivity) hp0
        (rpow_integral_abs_gaussian_linearForm_le (u ω') (by linarith))
      rwa [Real.mul_rpow hC0 (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
        ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), one_div_mul_eq_div] at h
    have htri : (∫ ω', (∑ i₀ : α 0, (u ω' i₀) ^ 2) ^ q ∂μ') ^ (1 / q) ≤
        ∑ i₀ : α 0, ((∫ ω', |u ω' i₀| ^ p ∂μ') ^ (1 / p)) ^ 2 := by
      have htoReal := lpNorm_sum_le (s := Finset.univ) (f := g)
        (fun i₀ _ ↦ hg_mem i₀) (ENNReal.one_le_ofReal.mpr hq1)
      rw [lpNorm_eq_integral_norm_rpow_toReal (by simp [hq0]) ENNReal.ofReal_ne_top
        hsum_mem.aestronglyMeasurable, ENNReal.toReal_ofReal hq0.le, ← one_div,
        show ∫ x, ‖(∑ i₀ : α 0, g i₀) x‖ ^ q ∂μ' = ∫ ω', (∑ i₀ : α 0, (u ω' i₀) ^ 2) ^ q ∂μ' from
          integral_congr_ae (ae_of_all _ fun ω' ↦ by
            simp only [Finset.sum_apply, g,
              Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)])] at htoReal
      refine htoReal.trans (Finset.sum_le_sum fun i₀ _ ↦ ?_)
      rw [lpNorm_eq_integral_norm_rpow_toReal (by simp [hq0]) ENNReal.ofReal_ne_top
        (hg_mem i₀).aestronglyMeasurable, ENNReal.toReal_ofReal hq0.le,
        show ∫ x, ‖g i₀ x‖ ^ q ∂μ' = ∫ ω', |u ω' i₀| ^ p ∂μ' from
          integral_congr_ae (ae_of_all _ fun ω' ↦ by
            dsimp only [g]; rw [Real.norm_eq_abs, hsq_p]),
        ← Real.rpow_natCast _ 2, ← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity),
        show q⁻¹ = 1 / p * (2 : ℕ) by dsimp [q]; field_simp [hp0.ne']]
    have hih_sum : ∑ i₀ : α 0, ((∫ ω', |u ω' i₀| ^ p ∂μ') ^ (1 / p)) ^ 2 ≤
        (C ^ d) ^ 2 * ∑ idx : ((k : Fin (d + 1)) → α k), (y idx) ^ 2 := by
      refine (Finset.sum_le_sum fun i₀ _ ↦ ?_).trans_eq (by
        rw [← Finset.mul_sum,
          ← Fintype.sum_prod_type (f := fun p ↦ (y (Fin.insertNthEquiv α 0 p)) ^ 2),
          Equiv.sum_comp (Fin.insertNthEquiv α 0) (fun idx ↦ (y idx) ^ 2)])
      have hsq := pow_le_pow_left₀ (by positivity)
        (rpow_integral_abs_multilinear_gaussian_le_of_two_le
          (α := fun j : Fin d ↦ α (Fin.succAbove 0 j))
          (fun idx' ↦ y (Fin.insertNthEquiv α 0 (i₀, idx'))) hp) 2
      rwa [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hsq
    have hIp : (∫ ω', (∑ i₀ : α 0, (u ω' i₀) ^ 2) ^ q ∂μ') ^ (1 / p) ≤
        C ^ d * Real.sqrt (∑ idx, (y idx) ^ 2) := by
      have hsqrt := Real.sqrt_le_sqrt (htri.trans hih_sum)
      rwa [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (pow_nonneg hC0 d),
        Real.sqrt_eq_rpow ((∫ ω', (∑ i₀ : α 0, (u ω' i₀) ^ 2) ^ q ∂μ') ^ (1 / q)),
        ← Real.rpow_mul (integral_nonneg fun _ ↦
          Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) q),
        show 1 / q * (1 / 2) = 1 / p by dsimp [q]; field_simp [hp0.ne']] at hsqrt
    calc (∫ ω, |∑ idx, y idx * ∏ k, ω k (idx k)| ^ p ∂Measure.pi ν) ^ (1 / p)
        ≤ (C ^ p * ∫ ω', (∑ i₀ : α 0, (u ω' i₀) ^ 2) ^ q ∂μ') ^ (1 / p) := Real.rpow_le_rpow
          (integral_nonneg fun _ ↦ by positivity) hstep1 (by positivity)
      _ = C * (∫ ω', (∑ i₀ : α 0, (u ω' i₀) ^ 2) ^ q ∂μ') ^ (1 / p) := by
          rw [Real.mul_rpow (by positivity) (integral_nonneg fun _ ↦
            Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) q),
            ← Real.rpow_mul hC0, mul_one_div_cancel hp0.ne', Real.rpow_one]
      _ ≤ C ^ (d + 1) * Real.sqrt (∑ idx, (y idx) ^ 2) :=
          (mul_le_mul_of_nonneg_left hIp hC0).trans_eq (by rw [pow_succ']; ring)

/-- **Multilinear tensor-product Gaussian $L^p$ decoupling**: for every order $d \in \mathbb{N}$,
finite mode types $\alpha_0, \dots, \alpha_{d-1}$, coefficient array $y$, and real $p \ge 1$,
$(\int |\sum_{\mathrm{idx}} y_{\mathrm{idx}} \prod_{k < d} \omega_k(\mathrm{idx}_k)|^p\,d\mu)^{1/p}
\le (C \sqrt{p})^d (\sum_{\mathrm{idx}} y_{\mathrm{idx}}^2)^{1/2}$. -/
theorem rpow_integral_abs_multilinear_gaussian_le {d : ℕ} {α : Fin d → Type*}
    [∀ k, Fintype (α k)] (y : ((k : Fin d) → α k) → ℝ) {p : ℝ} (hp : 1 ≤ p) :
    (∫ ω, |∑ idx : ((k : Fin d) → α k), y idx * ∏ k : Fin d, ω k (idx k)| ^ p
      ∂Measure.pi (fun k : Fin d ↦ Measure.pi fun _ : α k ↦ gaussianReal 0 1)) ^ (1 / p) ≤
      (gaussianSubgaussianConst * Real.sqrt p) ^ d *
        Real.sqrt (∑ idx : ((k : Fin d) → α k), (y idx) ^ 2) := by
  rcases le_total p 2 with hp2 | hp2
  · have h2 : (∫ ω, |∑ idx, y idx * ∏ k, ω k (idx k)| ^ (2 : ℝ)
        ∂Measure.pi (fun k : Fin d ↦ Measure.pi fun _ : α k ↦ gaussianReal 0 1)) ^
          (1 / (2 : ℝ)) = Real.sqrt (∑ idx, (y idx) ^ 2) := by
      rw [← Real.sqrt_eq_rpow, show (fun ω : (k : Fin d) → α k → ℝ ↦
        |∑ idx, y idx * ∏ k, ω k (idx k)| ^ (2 : ℝ)) =
        fun ω ↦ (∑ idx, y idx * ∏ k, ω k (idx k)) ^ 2 from by ext ω; rw [Real.rpow_two, sq_abs],
        integral_sq_multilinear_gaussian]
    have hge1 : 1 ≤ (gaussianSubgaussianConst * Real.sqrt p) ^ d :=
      one_le_pow₀ (by nlinarith [one_le_gaussianSubgaussianConst, Real.one_le_sqrt.mpr hp])
    exact ((rpow_integral_abs_rpow_le_of_le (zero_lt_one.trans_le hp) hp2
      (by simpa using memLp_multilinear_gaussian y 2)).trans_eq h2).trans
        ((one_mul _).symm.trans_le (mul_le_mul_of_nonneg_right hge1 (Real.sqrt_nonneg _)))
  · exact rpow_integral_abs_multilinear_gaussian_le_of_two_le y hp2

/-- Flat `Sigma`-indexed product Gaussian bridge for the exact multilinear second moment. -/
theorem integral_sq_multilinear_gaussian_sigma {d : ℕ} {α : Fin d → Type*}
    [∀ k, Fintype (α k)] (y : ((k : Fin d) → α k) → ℝ) :
    ∫ ω, (∑ idx : ((k : Fin d) → α k), y idx * ∏ k : Fin d, ω ⟨k, idx k⟩) ^ 2
      ∂Measure.pi (fun _ : (k : Fin d) × α k ↦ gaussianReal 0 1) =
      ∑ idx : ((k : Fin d) → α k), (y idx) ^ 2 := by
  have hmp := TauCeti.measurePreserving_piCurry (X := fun (_ : Fin d) (_ : _) ↦ ℝ)
    (fun (k : Fin d) (_ : α k) ↦ gaussianReal 0 1)
  rw [← integral_sq_multilinear_gaussian y, ← hmp.integral_comp']; rfl

/-- Flat `Sigma`-indexed product Gaussian bridge for multilinear $L^p$ decoupling ($p \ge 1$). -/
theorem rpow_integral_abs_multilinear_gaussian_sigma_le {d : ℕ} {α : Fin d → Type*}
    [∀ k, Fintype (α k)] (y : ((k : Fin d) → α k) → ℝ) {p : ℝ} (hp : 1 ≤ p) :
    (∫ ω, |∑ idx : ((k : Fin d) → α k), y idx * ∏ k : Fin d, ω ⟨k, idx k⟩| ^ p
      ∂Measure.pi (fun _ : (k : Fin d) × α k ↦ gaussianReal 0 1)) ^ (1 / p) ≤
      (gaussianSubgaussianConst * Real.sqrt p) ^ d *
        Real.sqrt (∑ idx : ((k : Fin d) → α k), (y idx) ^ 2) := by
  have hmp := TauCeti.measurePreserving_piCurry (X := fun (_ : Fin d) (_ : _) ↦ ℝ)
    (fun (k : Fin d) (_ : α k) ↦ gaussianReal 0 1)
  rw [show ∫ ω, |∑ idx, y idx * ∏ k, ω ⟨k, idx k⟩| ^ p
      ∂Measure.pi (fun _ : (k : Fin d) × α k ↦ gaussianReal 0 1) =
      ∫ ω, |∑ idx, y idx * ∏ k, ω k (idx k)| ^ p
        ∂Measure.pi (fun k : Fin d ↦ Measure.pi fun _ : α k ↦ gaussianReal 0 1) from by
      rw [← hmp.integral_comp']; rfl]
  exact rpow_integral_abs_multilinear_gaussian_le y hp

end MultilinearGaussianDecoupling

section Witnesses

/-- **Non-vacuity witness on a rank-2 bilinear Gaussian form (`d = 2`, `Fin 2 × Fin 2`)**:
the diagonal indicator tensor $y_{\mathrm{idx}} = \mathbf{1}_{\{\mathrm{idx}_0 = \mathrm{idx}_1\}}$
on the flat 4-coordinate standard Gaussian space has exact second moment $2$ and $L^4$ norm at
most $16\sqrt{2}$. -/
theorem gaussianMultilinearForm_bilinear_fin_two_witness :
    let y : (Fin 2 → Fin 2) → ℝ := fun idx ↦ if idx 0 = idx 1 then 1 else 0
    let μ := Measure.pi (fun _ : (_ : Fin 2) × Fin 2 ↦ gaussianReal 0 1)
    (∫ ω, (∑ idx : Fin 2 → Fin 2, y idx * ∏ k : Fin 2, ω ⟨k, idx k⟩) ^ 2 ∂μ = 2) ∧
      ((∫ ω, |∑ idx : Fin 2 → Fin 2, y idx * ∏ k : Fin 2, ω ⟨k, idx k⟩| ^ (4 : ℝ) ∂μ) ^
        (1 / (4 : ℝ)) ≤ 16 * Real.sqrt 2) := by
  dsimp only
  let y : (Fin 2 → Fin 2) → ℝ := fun idx ↦ if idx 0 = idx 1 then 1 else 0
  have hsum : ∑ idx : Fin 2 → Fin 2, (y idx) ^ 2 = 2 := by
    have hnat : ∑ idx : Fin 2 → Fin 2, (if idx 0 = idx 1 then (1 : ℕ) else 0) ^ 2 = 2 := by decide
    dsimp only [y]
    exact_mod_cast hnat
  refine ⟨(integral_sq_multilinear_gaussian_sigma (d := 2) (α := fun _ ↦ Fin 2) y).trans hsum, ?_⟩
  refine (rpow_integral_abs_multilinear_gaussian_sigma_le (d := 2) (α := fun _ ↦ Fin 2) y
    (by norm_num : (1 : ℝ) ≤ 4)).trans_eq ?_
  rw [hsum, gaussianSubgaussianConst_eq_two,
    show Real.sqrt (4 : ℝ) = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
  ring

/-- **Sharpness witness for cross-mode independence**: a coupled single-mode Gaussian square
$G^2$ ($G \sim \mathcal{N}(0, 1)$) has second moment $\int (x^2)^2\,d\gamma(x) = 3$, strictly
exceeding the isometric second moment $\int (G_0 G_1)^2\,d(\gamma \otimes \gamma) = 1$ of a
decoupled 2-mode Gaussian monomial with identical unit coefficient. -/
theorem gaussian_coupled_vs_decoupled_second_moment :
    let μ₂ := Measure.pi (fun _ : Fin 2 ↦ Measure.pi fun _ : Unit ↦ gaussianReal 0 1)
    (∫ ω, (∏ k : Fin 2, ω k ()) ^ 2 ∂μ₂ = 1) ∧
      (∫ x : ℝ, (x ^ 2) ^ 2 ∂gaussianReal 0 1 = 3) ∧
      (∫ ω, (∏ k : Fin 2, ω k ()) ^ 2 ∂μ₂ < ∫ x : ℝ, (x ^ 2) ^ 2 ∂gaussianReal 0 1) := by
  dsimp only
  have hdec : ∫ ω, (∏ k : Fin 2, ω k ()) ^ 2
      ∂Measure.pi (fun _ : Fin 2 ↦ Measure.pi fun _ : Unit ↦ gaussianReal 0 1) = 1 := by
    simpa [Fintype.sum_unique] using
      integral_sq_multilinear_gaussian (d := 2) (α := fun _ ↦ Unit) (fun _ ↦ (1 : ℝ))
  have hcoup : ∫ x : ℝ, (x ^ 2) ^ 2 ∂gaussianReal 0 1 = 3 := by
    have h4 := TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 1
    simpa [sub_zero, show ∀ x : ℝ, (x ^ 2) ^ 2 = x ^ 4 from fun x ↦ by ring] using h4
  exact ⟨hdec, hcoup, by linarith⟩

end Witnesses

end ProbabilityTheory

end
