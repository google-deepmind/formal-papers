module

public import PaperLib.InformationTheory.Entropy.Differential

import PaperLib.InformationTheory.FisherInformation.StamInequality
import PaperLib.Probability.Distributions.Scheffe
import Mathlib.Probability.CentralLimitTheorem
import TauCeti.InformationTheory.KullbackLeibler.Basic
import TauCeti.InformationTheory.KullbackLeibler.Variational
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Gaussian-Channel Entropy Calculus, Barron's Integral Identity, and Smoothed CLTs

Non-Gaussianness KL divergence `gaussianKLDiv`, standardized Fisher information
`standardizedFisherInfo`, Barron's integral de Bruijn identity, and Gaussian-smoothed CLTs.

## Main declarations
- `InformationTheory.gaussianKLDiv`, `InformationTheory.standardizedFisherInfo`,
  `InformationTheory.diffEntropy_le_diffEntropy_conv`, `InformationTheory.gaussianKLDiv_conv_le`.
- `InformationTheory.toReal_gaussianKLDiv_eq_add_setIntegral_standardizedFisherInfo`,
  `InformationTheory.tendsto_locationFisherInfo_iid_sum_conv_gaussianReal`,
  `InformationTheory.tendsto_gaussianKLDiv_iid_sum_conv_gaussianReal`.

## References

* Lampros Gavalakis, Ioannis Kontoyiannis, *Entropy and the Discrete Central Limit Theorem*,
  arXiv:2106.00514 (2021) (source licensed under CC0 1.0).
-/

@[expose] public section
open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology BoundedContinuousFunction
namespace InformationTheory
section ConvolutionMoments
private lemma klDiv_map_equiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ ν : Measure α} [IsFiniteMeasure μ] [IsFiniteMeasure ν] (e : α ≃ᵐ β) :
    klDiv (μ.map e) (ν.map e) = klDiv μ ν :=
  le_antisymm (klDiv_map_le μ ν e.measurable) (by
    simpa [Measure.map_map e.symm.measurable e.measurable, e.symm_comp_self] using
      klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable)

private lemma conv_map_const_mul (μ ν : Measure ℝ) [SFinite ν] (c : ℝ) : (μ ∗ ν).map
    (fun z ↦ c * z) = (μ.map (fun x ↦ c * x)) ∗ (ν.map (fun y ↦ c * y)) := by
  rw [Measure.conv, Measure.conv, Measure.map_prod_map μ ν (measurable_const_mul c)
    (measurable_const_mul c), Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map
    (by fun_prop) (by fun_prop)]
  exact congrArg (Measure.map · (μ.prod ν)) (funext fun p ↦ mul_add c p.1 p.2)

private lemma conv_map_add_const (μ ν : Measure ℝ) [SFinite ν] (a b : ℝ) : (μ.map (fun x
    ↦ x + a)) ∗ (ν.map (fun y ↦ y + b)) = (μ ∗ ν).map (fun z ↦ z + (a + b)) := by
  rw [Measure.conv, Measure.conv, Measure.map_prod_map μ ν (measurable_add_const a)
    (measurable_add_const b), Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map
    (by fun_prop) (by fun_prop)]
  exact congrArg (Measure.map · (μ.prod ν)) (funext fun p ↦
    (by dsimp only [Function.comp_apply, Prod.map_fst, Prod.map_snd]; ring))

private lemma gaussianReal_map_const_mul_toNNReal (m c : ℝ) {v : ℝ} (hv : 0 ≤ v) : (gaussianReal m
    v.toNNReal).map (fun x ↦ c * x) = gaussianReal (c * m) (c ^ 2 * v).toNNReal := by
  rw [gaussianReal_map_const_mul]; congr 1; rw [← NNReal.coe_inj]
  simp [Real.coe_toNNReal _ hv, Real.coe_toNNReal _ (mul_nonneg (sq_nonneg c) hv)]

private noncomputable def shiftKernel (μ : Measure ℝ) [IsProbabilityMeasure μ] : Kernel ℝ ℝ where
  toFun y := μ.map (fun x ↦ x + y)
  measurable' := Measure.measurable_of_measurable_coe _ fun s hs ↦ by
    simp_rw [show ∀ y : ℝ, (μ.map (fun x ↦ x + y)) s =
        ∫⁻ x, s.indicator 1 (x + y) ∂μ from fun y ↦ by
      rw [Measure.map_apply (measurable_add_const y) hs,
        ← lintegral_indicator_one ((measurable_add_const y) hs)]; rfl]
    exact Measurable.lintegral_prod_left' ((measurable_const.indicator hs).comp measurable_add)

private instance (μ : Measure ℝ) [IsProbabilityMeasure μ] : IsMarkovKernel (shiftKernel μ) :=
  ⟨fun y ↦ by dsimp [shiftKernel]; infer_instance⟩

private lemma shiftKernel_bind (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    shiftKernel μ ∘ₘ ν = μ ∗ ν := by
  ext s hs; rw [Measure.bind_apply hs (shiftKernel μ).aemeasurable, Measure.conv,
    Measure.map_apply measurable_add hs, Measure.prod_apply_symm (measurable_add hs)]
  refine lintegral_congr fun y ↦ ?_; dsimp [shiftKernel]
  rw [Measure.map_apply (measurable_add_const y) hs]; rfl

private lemma conv_dirac_zero (P : Measure ℝ) [IsProbabilityMeasure P] : P ∗ Measure.dirac (0 : ℝ) =
    P := by
  ext s hs; rw [← shiftKernel_bind P (Measure.dirac 0),
    Measure.bind_apply hs (shiftKernel P).aemeasurable, lintegral_dirac]; dsimp [shiftKernel]; simp
section ProbMoments
variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
private lemma integral_id_map_affine (h1 : Integrable id μ) (a b : ℝ) : ∫ y, y ∂(μ.map fun x ↦ a * x
    + b) = a * (∫ x, x ∂μ) + b := by
  rw [integral_map (by fun_prop) (f := fun y : ℝ ↦ y) aestronglyMeasurable_id, integral_add ((show
    Integrable (fun x : ℝ ↦ x) μ from h1).const_mul a) (integrable_const b), integral_const_mul,
    integral_const, probReal_univ, smul_eq_mul, one_mul]

private lemma variance_id_map_affine (a b : ℝ) : Var[id; μ.map fun x ↦ a * x + b] = a ^ 2 * Var[id;
  μ] := (variance_id_map (by fun_prop)).trans ((variance_add_const (μ := μ) (X := fun x : ℝ ↦ a * x)
  (aestronglyMeasurable_id.const_mul a) b).trans (variance_const_mul a id μ))

/-- Square-integrability of `id` is preserved under additive convolution of probability measures. -/
theorem memLp_id_two_conv (hμ2 : MemLp id 2 μ) (hν2 : MemLp id 2 ν) : MemLp id 2 (μ ∗ ν) := by
  rw [Measure.conv, memLp_map_measure_iff aestronglyMeasurable_id measurable_add.aemeasurable]
  exact (hμ2.comp_measurePreserving measurePreserving_fst).add (hν2.comp_measurePreserving
    measurePreserving_snd)

/-- Additivity of expectation under additive convolution of integrable probability measures. -/
theorem integral_id_conv (hμ1 : Integrable id μ) (hν1 : Integrable id ν) : ∫ z, z ∂(μ ∗ ν) = (∫ x, x
    ∂μ) + ∫ y, y ∂ν := by
  rw [Measure.conv, integral_map measurable_add.aemeasurable (f := fun z : ℝ ↦ z)
    aestronglyMeasurable_id, integral_add (show Integrable (fun p : ℝ × ℝ ↦ p.1) (μ.prod ν) from
    measurePreserving_fst.integrable_comp_of_integrable hμ1) (show Integrable (fun p : ℝ × ℝ ↦ p.2)
    (μ.prod ν) from measurePreserving_snd.integrable_comp_of_integrable hν1), show ∫ p : ℝ × ℝ, p.1
    ∂μ.prod ν = ∫ p : ℝ × ℝ, p.1 * (1 : ℝ) ∂μ.prod ν from (by simp), show ∫ p : ℝ × ℝ, p.2 ∂μ.prod ν
    = ∫ p : ℝ × ℝ, (1 : ℝ) * p.2 ∂μ.prod ν from (by simp), integral_prod_mul (f := fun x : ℝ ↦ x) (g
    := fun _ : ℝ ↦ (1 : ℝ)), integral_prod_mul (f := fun _ : ℝ ↦ (1 : ℝ)) (g := fun y : ℝ ↦ y)];
    simp

/-- Additivity of variance under additive convolution of square-integrable probability measures. -/
theorem variance_id_conv (hμ2 : MemLp id 2 μ) (hν2 : MemLp id 2 ν) : Var[id; μ ∗ ν] = Var[id; μ] +
    Var[id; ν] := by
  have hind := indepFun_prod (μ := μ) (ν := ν) (X := id) (Y := id) measurable_id measurable_id
  rw [Measure.conv]; refine (variance_id_map measurable_add.aemeasurable).trans
    ((hind.variance_fun_add (hμ2.comp_measurePreserving measurePreserving_fst)
    (hν2.comp_measurePreserving measurePreserving_snd)).trans ?_)
  exact congrArg₂ (· + ·) (measurePreserving_fst.variance_fun_comp (f := id)
    measurable_id.aemeasurable) (measurePreserving_snd.variance_fun_comp (f := id)
    measurable_id.aemeasurable)
end ProbMoments
private lemma variance_id_map_const_mul (μ : Measure ℝ) (c : ℝ) : Var[id; μ.map fun x ↦ c * x] = c ^
  2 * Var[id; μ] := (variance_id_map (measurable_const_mul c).aemeasurable).trans
  (variance_const_mul c id μ)
end ConvolutionMoments
section StandardizedFunctionals
/-- The *non-Gaussianness Kullback–Leibler divergence* `D(μ ‖ N(m_μ, σ_μ²))` of `μ` on `ℝ`. -/
noncomputable def gaussianKLDiv (μ : Measure ℝ) : ℝ≥0∞ := klDiv μ (gaussianReal (∫ x, x ∂μ) (Var[id;
  μ]).toNNReal)

/-- Definitional unfolding of `gaussianKLDiv`. -/
theorem gaussianKLDiv_def (μ : Measure ℝ) : gaussianKLDiv μ = klDiv μ (gaussianReal (∫ x, x ∂μ)
  (Var[id; μ]).toNNReal) := rfl

/-- Every univariate Gaussian law `gaussianReal m v` has zero `gaussianKLDiv`. -/
@[simp, grind =] theorem gaussianKLDiv_gaussianReal (m : ℝ) (v : ℝ≥0) :
    gaussianKLDiv (gaussianReal m v) = 0 := by simp [gaussianKLDiv_def]

/-- Every Dirac point mass `Measure.dirac m` has zero `gaussianKLDiv`. -/
@[simp, grind =] theorem gaussianKLDiv_dirac (m : ℝ) : gaussianKLDiv (Measure.dirac m) = 0 := by
  simpa using gaussianKLDiv_gaussianReal m 0

/-- For finite `μ`, `gaussianKLDiv μ = 0` holds iff `μ = gaussianReal m v` for some `m, v`. -/
theorem gaussianKLDiv_eq_zero_iff {μ : Measure ℝ} [IsFiniteMeasure μ] :
    gaussianKLDiv μ = 0 ↔ ∃ (m : ℝ) (v : ℝ≥0), μ = gaussianReal m v :=
  ⟨fun h ↦ ⟨∫ x, x ∂μ, (Var[id; μ]).toNNReal, klDiv_eq_zero_iff.mp h⟩,
    fun ⟨m, v, hμ⟩ ↦ by simp [hμ]⟩

private lemma klDiv_dirac_eq_top_of_not_memLp_two {μ : Measure ℝ} [IsFiniteMeasure μ] (hnot : ¬
    MemLp id 2 μ) (c : ℝ) : klDiv μ (Measure.dirac c) = ⊤ := by
  refine klDiv_of_not_ac fun hac ↦ hnot ?_; have h0 : μ {x | ¬ x = c} = 0 := hac (by simp)
  exact (memLp_const c).congr_norm aestronglyMeasurable_id (ae_iff.mpr h0 |>.mono fun _ hx ↦
    (by simp [hx]))
section ProbGaussianKL
variable {μ : Measure ℝ} [IsProbabilityMeasure μ]
/-- Unconditional affine invariance of `gaussianKLDiv` on probability measures for `a ≠ 0`. -/
theorem gaussianKLDiv_map_affine {a : ℝ} (ha : a ≠ 0) (b : ℝ) : gaussianKLDiv (μ.map fun x ↦ a * x +
    b) = gaussianKLDiv μ := by
  let e : ℝ ≃ᵐ ℝ := (MeasurableEquiv.mulLeft₀ a ha).trans (MeasurableEquiv.addRight b)
  have he : (e : ℝ → ℝ) = fun x ↦ a * x + b := funext fun _ ↦ rfl
  have hvar_map := variance_id_map_affine (μ := μ) a b; by_cases h2 : MemLp id 2 μ
  · have hg_map : (gaussianReal (∫ x, x ∂μ) (Var[id; μ]).toNNReal).map e =
        gaussianReal (a * (∫ x, x ∂μ) + b) (a ^ 2 * Var[id; μ]).toNNReal := by
      rw [show (e : ℝ → ℝ) = (· + b) ∘ (a * ·) from funext fun _ ↦ rfl, ← Measure.map_map
        (by fun_prop) (by fun_prop), gaussianReal_map_const_mul_toNNReal _ a (variance_nonneg id μ),
        gaussianReal_map_add_const]
    rw [gaussianKLDiv_def, gaussianKLDiv_def, integral_id_map_affine (h2.integrable one_le_two) a b,
      hvar_map, ← hg_map, ← he, klDiv_map_equiv e]
  · have hnot_map : ¬ MemLp id 2 (μ.map fun x ↦ a * x + b) := fun hmap ↦ h2 <| by
      rw [memLp_map_measure_iff aestronglyMeasurable_id (by fun_prop)] at hmap
      exact ((hmap.sub (memLp_const b)).const_mul a⁻¹).congr_norm aestronglyMeasurable_id (ae_of_all
        _ fun _ ↦ (by simp [ha]))
    rw [gaussianKLDiv_def, gaussianKLDiv_def, hvar_map, variance_of_not_memLp
      aestronglyMeasurable_id h2, mul_zero, Real.toNNReal_zero, gaussianReal_zero_var,
      gaussianReal_zero_var, klDiv_dirac_eq_top_of_not_memLp_two hnot_map _,
      klDiv_dirac_eq_top_of_not_memLp_two h2 _]

/-- Translation invariance of `gaussianKLDiv`. -/
@[simp] theorem gaussianKLDiv_map_add_const (b : ℝ) : gaussianKLDiv (μ.map fun x ↦ x + b) =
    gaussianKLDiv μ := by simpa using gaussianKLDiv_map_affine (μ := μ) one_ne_zero b

/-- Scale invariance of `gaussianKLDiv` for `c ≠ 0`. -/
theorem gaussianKLDiv_map_const_mul {c : ℝ} (hc : c ≠ 0) : gaussianKLDiv (μ.map fun x ↦ c * x) =
    gaussianKLDiv μ := by simpa using gaussianKLDiv_map_affine (μ := μ) hc 0

/-- Reflection invariance of `gaussianKLDiv`. -/
@[simp, grind =] theorem gaussianKLDiv_map_neg : gaussianKLDiv (μ.map fun x ↦ -x) = gaussianKLDiv μ
    := by
  rw [show (fun x : ℝ ↦ -x) = fun x : ℝ ↦ (-1 : ℝ) * x from funext fun _ ↦ (by ring),
    gaussianKLDiv_map_const_mul (by norm_num : (-1 : ℝ) ≠ 0)]

/-- **Differential-entropy / non-Gaussianness KL identity** when `0 < Var[id; μ]`. -/
theorem diffEntropy_eq_gaussian_sub_gaussianKLDiv (h2 : MemLp id 2 μ) (hvar : 0 < Var[id; μ]) :
  diffEntropy μ = ((2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * Var[id; μ]) : ℝ) : EReal) -
  (gaussianKLDiv μ : EReal) := diffEntropy_eq_gaussian_sub_klDiv h2 hvar

/-- Under `MemLp id 2 μ` and `0 < Var[id; μ]`, `gaussianKLDiv μ ≠ ⊤ ↔ diffEntropy μ ≠ ⊥`. -/
theorem gaussianKLDiv_ne_top_iff_diffEntropy_ne_bot (h2 : MemLp id 2 μ) (hvar : 0 < Var[id; μ]) :
    gaussianKLDiv μ ≠ ⊤ ↔ diffEntropy μ ≠ ⊥ := by
  rw [diffEntropy_eq_gaussian_sub_gaussianKLDiv h2 hvar]
  rcases eq_or_ne (gaussianKLDiv μ) ⊤ with htop | hne
  · simp [htop]
  · rw [← EReal.coe_ennreal_toReal hne, ← EReal.coe_sub]
    exact ⟨fun _ ↦ EReal.coe_ne_bot _, fun _ ↦ hne⟩

/-- Real evaluation of `gaussianKLDiv μ` when `0 < Var[id; μ]` and `gaussianKLDiv μ ≠ ⊤`. -/
theorem toReal_gaussianKLDiv_eq (h2 : MemLp id 2 μ) (hvar : 0 < Var[id; μ]) (hfin : gaussianKLDiv μ
    ≠ ⊤) : (gaussianKLDiv μ).toReal = 2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * Var[id; μ]) -
    (diffEntropy μ).toReal := by
  have heq := diffEntropy_eq_gaussian_sub_gaussianKLDiv h2 hvar
  rw [← EReal.coe_ennreal_toReal hfin, ← EReal.coe_sub] at heq; rw [heq, EReal.toReal_coe]; ring

private lemma gaussianKLDiv_conv_gaussianReal_eq (h2 : MemLp id 2 μ) {t : ℝ} (ht : 0 < t) :
    gaussianKLDiv (μ ∗ gaussianReal 0 t.toNNReal) =
      klDiv (μ ∗ gaussianReal 0 t.toNNReal) (gaussianReal (∫ x, x ∂μ) (Var[id; μ] + t).toNNReal) :=
        by
  rw [gaussianKLDiv_def, integral_id_conv (h2.integrable one_le_two) ((memLp_id_gaussianReal
    2).integrable one_le_two), integral_id_gaussianReal, add_zero, variance_id_conv h2
    (memLp_id_gaussianReal 2), variance_id_gaussianReal, Real.coe_toNNReal _ ht.le]

/-- Gaussian-channel upper bound `gaussianKLDiv (μ ∗ N(0, t)) ≤ ofReal (Var[id; μ] / (2 * t))`. -/
theorem gaussianKLDiv_conv_gaussianReal_le (h2 : MemLp id 2 μ) {t : ℝ} (ht : 0 < t) : gaussianKLDiv
  (μ ∗ gaussianReal 0 t.toNNReal) ≤ ENNReal.ofReal (Var[id; μ] / (2 * t)) :=
  gaussianKLDiv_conv_gaussianReal_eq h2 ht ▸ klDiv_conv_gaussianReal_add_le h2 ht

/-- Square-integrable `μ` smoothed by `N(0, t)` (`t > 0`) has `gaussianKLDiv ≠ ⊤`. -/
theorem gaussianKLDiv_conv_gaussianReal_ne_top (h2 : MemLp id 2 μ) {t : ℝ} (ht : 0 < t) :
  gaussianKLDiv (μ ∗ gaussianReal 0 t.toNNReal) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
  (gaussianKLDiv_conv_gaussianReal_le h2 ht)
end ProbGaussianKL
/-- The *standardized location Fisher information* `J_std(μ) = Var[id; μ] · J(μ) - 1 ∈ [0, ∞]`. -/
noncomputable def standardizedFisherInfo (μ : Measure ℝ) : ℝ≥0∞ := if Var[id; μ] = 0 then 0 else if
  locationFisherInfo μ = ⊤ then ⊤ else ENNReal.ofReal (Var[id; μ] * (locationFisherInfo μ).toReal -
  1)

/-- Definitional unfolding of `standardizedFisherInfo`. -/
theorem standardizedFisherInfo_def (μ : Measure ℝ) : standardizedFisherInfo μ = if Var[id; μ] = 0
  then 0 else if locationFisherInfo μ = ⊤ then ⊤ else ENNReal.ofReal (Var[id; μ] *
  (locationFisherInfo μ).toReal - 1) := rfl

/-- When `Var[id; μ] = 0`, `standardizedFisherInfo μ` vanishes. -/
theorem standardizedFisherInfo_of_variance_eq_zero {μ : Measure ℝ} (hvar : Var[id; μ] = 0) :
    standardizedFisherInfo μ = 0 := by simp [standardizedFisherInfo_def, hvar]

/-- Under `HasLocationScore μ ρ`, `standardizedFisherInfo μ = ofReal (Var[id; μ] * J_ℝ(μ) - 1)`. -/
theorem standardizedFisherInfo_of_hasLocationScore {μ : Measure ℝ} {ρ : Lp ℝ 2 μ} (hρ :
    HasLocationScore μ ρ) : standardizedFisherInfo μ = ENNReal.ofReal (Var[id; μ] *
    (locationFisherInfo μ).toReal - 1) := by
  rw [standardizedFisherInfo_def]
  split_ifs with hv htop <;> simp_all [ENNReal.ofReal_of_nonpos, hρ.locationFisherInfo_ne_top]

/-- Admitting a Stein location score implies finite `standardizedFisherInfo`. -/
theorem standardizedFisherInfo_ne_top_of_hasLocationScore {μ : Measure ℝ} {ρ : Lp ℝ 2 μ} (hρ :
  HasLocationScore μ ρ) : standardizedFisherInfo μ ≠ ⊤ := standardizedFisherInfo_of_hasLocationScore
  hρ ▸ ENNReal.ofReal_ne_top

/-- Real evaluation `(standardizedFisherInfo μ).toReal = Var[id; μ] * J_ℝ(μ) - 1` (Cramér–Rao). -/
theorem toReal_standardizedFisherInfo {μ : Measure ℝ} {ρ : Lp ℝ 2 μ} (hρ : HasLocationScore μ ρ) (h2
    : MemLp id 2 μ) : (standardizedFisherInfo μ).toReal = Var[id; μ] * (locationFisherInfo μ).toReal
    - 1 := by
  have hcr := hρ.one_le_locationFisherInfo_mul_variance h2
  rw [standardizedFisherInfo_of_hasLocationScore hρ, ENNReal.toReal_ofReal
    (by linarith : 0 ≤ Var[id; μ] * (locationFisherInfo μ).toReal - 1)]

/-- Every univariate Gaussian law `gaussianReal m v` has zero `standardizedFisherInfo`. -/
@[simp, grind =] theorem standardizedFisherInfo_gaussianReal (m : ℝ) (v : ℝ≥0) :
    standardizedFisherInfo (gaussianReal m v) = 0 := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp [standardizedFisherInfo_def]
  · rw [standardizedFisherInfo_of_hasLocationScore (hasLocationScore_gaussianReal m hv),
      variance_id_gaussianReal, locationFisherInfo_gaussianReal, ENNReal.toReal_inv,
      ENNReal.coe_toReal, mul_inv_cancel₀ (NNReal.coe_ne_zero.mpr hv), sub_self,
      ENNReal.ofReal_zero]

/-- Every Dirac point mass `Measure.dirac m` has zero `standardizedFisherInfo`. -/
@[simp, grind =] theorem standardizedFisherInfo_dirac (m : ℝ) :
    standardizedFisherInfo (Measure.dirac m) = 0 := by simp [standardizedFisherInfo_def]

/-- Unconditional scale invariance of `standardizedFisherInfo` for `c ≠ 0`. -/
theorem standardizedFisherInfo_map_const_mul (μ : Measure ℝ) {c : ℝ} (hc : c ≠ 0) :
    standardizedFisherInfo (μ.map fun x ↦ c * x) = standardizedFisherInfo μ := by
  have hcinv : 0 < ENNReal.ofReal (c⁻¹ ^ 2) := ENNReal.ofReal_pos.mpr (sq_pos_of_ne_zero
    (inv_ne_zero hc))
  rw [standardizedFisherInfo_def, standardizedFisherInfo_def, variance_id_map_const_mul μ c, show
    locationFisherInfo (μ.map fun x ↦ c * x) = ENNReal.ofReal (c⁻¹ ^ 2) * locationFisherInfo μ from
    (by simpa using locationFisherInfo_map_affine μ hc 0)]
  by_cases hv0 : Var[id; μ] = 0
  · simp [hv0]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (mul_ne_zero (pow_ne_zero 2 hc) hv0),
      ite_eq_right_iff.mpr fun h ↦ absurd h hv0]
    by_cases htop : locationFisherInfo μ = ⊤
    · rw [htop, ENNReal.mul_top hcinv.ne']; simp
    · have htop' : ENNReal.ofReal (c⁻¹ ^ 2) * locationFisherInfo μ ≠ ⊤ := ENNReal.mul_ne_top
        ENNReal.ofReal_ne_top htop
      simp only [htop', htop, ↓reduceIte, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _)]
      congr 1; field_simp [hc]

/-- Reflection invariance of `standardizedFisherInfo`. -/
@[simp, grind =] theorem standardizedFisherInfo_map_neg (μ : Measure ℝ) : standardizedFisherInfo
    (μ.map fun x ↦ -x) = standardizedFisherInfo μ := by
  rw [show (fun x : ℝ ↦ -x) = fun x : ℝ ↦ (-1 : ℝ) * x from funext fun _ ↦ (by ring),
    standardizedFisherInfo_map_const_mul μ (by norm_num : (-1 : ℝ) ≠ 0)]

/-- **Variance-weighted convolution bound for `standardizedFisherInfo`** in `ℝ`. -/
theorem toReal_standardizedFisherInfo_conv_le {μ ν : Measure ℝ} [IsProbabilityMeasure ν] {ρ : Lp ℝ 2
    μ} (hρ : HasLocationScore μ ρ) (hμ2 : MemLp id 2 μ) (hν2 : MemLp id 2 ν) :
    (standardizedFisherInfo (μ ∗ ν)).toReal ≤ (1 + Var[id; ν] / Var[id; μ]) *
    (standardizedFisherInfo μ).toReal + Var[id; ν] / Var[id; μ] := by
  let _ := hρ.isProbabilityMeasure; have hμ_pos : 0 < Var[id; μ] := hρ.variance_id_pos hμ2; have
    hJ_le := ENNReal.toReal_mono hρ.locationFisherInfo_ne_top (locationFisherInfo_conv_le_left μ ν)
  rw [toReal_standardizedFisherInfo (hρ.conv ν) (memLp_id_two_conv hμ2 hν2),
    toReal_standardizedFisherInfo hρ hμ2, variance_id_conv hμ2 hν2]
  have hmul := mul_le_mul_of_nonneg_left hJ_le (add_nonneg hμ_pos.le (variance_nonneg id ν))
  have hid : (Var[id; μ] + Var[id; ν]) * (locationFisherInfo μ).toReal - 1 =
      (1 + Var[id; ν] / Var[id; μ]) * (Var[id; μ] * (locationFisherInfo μ).toReal - 1) +
        Var[id; ν] / Var[id; μ] := by field_simp [hμ_pos.ne']; ring
  linarith

/-- **Unconditional variance-weighted convolution bound for `standardizedFisherInfo`** in `ℝ≥0∞`. -/
theorem standardizedFisherInfo_conv_le {μ ν : Measure ℝ} [IsProbabilityMeasure ν] (hμ2 : MemLp id 2
    μ) (hν2 : MemLp id 2 ν) (hμ_pos : 0 < Var[id; μ]) : standardizedFisherInfo (μ ∗ ν) ≤
    ENNReal.ofReal (1 + Var[id; ν] / Var[id; μ]) * standardizedFisherInfo μ + ENNReal.ofReal
    (Var[id; ν] / Var[id; μ]) := by
  have hc_pos : 0 < 1 + Var[id; ν] / Var[id; μ] := add_pos_of_pos_of_nonneg one_pos (div_nonneg
    (variance_nonneg id ν) hμ_pos.le)
  by_cases hJ : locationFisherInfo μ = ⊤
  · rw [show standardizedFisherInfo μ = ⊤ from
    (by simp [standardizedFisherInfo_def, hμ_pos.ne', hJ]),
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc_pos).ne', top_add]; exact le_top
  · obtain ⟨ρ, hρ⟩ := locationFisherInfo_ne_top_iff.mp hJ
    rw [← ENNReal.ofReal_toReal (standardizedFisherInfo_ne_top_of_hasLocationScore (hρ.conv ν)), ←
      ENNReal.ofReal_toReal (standardizedFisherInfo_ne_top_of_hasLocationScore hρ), ←
      ENNReal.ofReal_mul hc_pos.le, ← ENNReal.ofReal_add (mul_nonneg hc_pos.le
      ENNReal.toReal_nonneg) (div_nonneg (variance_nonneg id ν) hμ_pos.le)]
    exact ENNReal.ofReal_le_ofReal (toReal_standardizedFisherInfo_conv_le hρ hμ2 hν2)
section ProbFisher
variable {μ : Measure ℝ} [IsProbabilityMeasure μ]
/-- **Gaussian characterization of `standardizedFisherInfo`** under `MemLp id 2 μ`. -/
theorem standardizedFisherInfo_eq_zero_iff (h2 : MemLp id 2 μ) : standardizedFisherInfo μ = 0 ↔ ∃ (m
    : ℝ) (v : ℝ≥0), μ = gaussianReal m v := by
  refine ⟨fun h0 ↦ ?_, fun ⟨m, v, hμ⟩ ↦ by simp [hμ]⟩
  rw [standardizedFisherInfo_def] at h0; split_ifs at h0 with hvar htop
  · exact ⟨∫ x, x ∂μ, 0, gaussianReal_zero_var _ ▸ eq_dirac_of_variance_id_eq_zero h2 hvar⟩
  · exact absurd h0 ENNReal.top_ne_zero
  · obtain ⟨ρ, hρ⟩ := locationFisherInfo_ne_top_iff.mp htop
    have hle : Var[id; μ] * (locationFisherInfo μ).toReal - 1 ≤ 0 := ENNReal.ofReal_eq_zero.mp h0
    have hcr := hρ.one_le_locationFisherInfo_mul_variance h2
    obtain ⟨v, _, hμ⟩ := (hρ.locationFisherInfo_mul_variance_eq_one_iff h2).mp (by linarith)
    exact ⟨∫ x, x ∂μ, v, hμ⟩

/-- Translation invariance of `standardizedFisherInfo`. -/
@[simp] theorem standardizedFisherInfo_map_add_const (b : ℝ) : standardizedFisherInfo (μ.map fun x ↦
    x + b) = standardizedFisherInfo μ := by
  rw [standardizedFisherInfo_def, standardizedFisherInfo_def, show Var[id; μ.map fun x ↦ x + b] =
    Var[id; μ] from (by simpa using variance_id_map_affine (μ := μ) 1 b),
    locationFisherInfo_map_add_const]

/-- Unconditional affine invariance of `standardizedFisherInfo` on probability laws (`a ≠ 0`). -/
theorem standardizedFisherInfo_map_affine {a : ℝ} (ha : a ≠ 0) (b : ℝ) : standardizedFisherInfo
    (μ.map fun x ↦ a * x + b) = standardizedFisherInfo μ := by
  rw [show (fun x : ℝ ↦ a * x + b) = (· + b) ∘ (a * ·) from rfl, ← Measure.map_map (by fun_prop)
    (by fun_prop), standardizedFisherInfo_map_add_const, standardizedFisherInfo_map_const_mul μ ha]
end ProbFisher
end StandardizedFunctionals
section ConvolutionMonotonicity
variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
/-- **Convolution monotonicity of differential entropy**: `diffEntropy μ ≤ diffEntropy (μ ∗ ν)`. -/
theorem diffEntropy_le_diffEntropy_conv (hμ2 : MemLp id 2 μ) (hν2 : MemLp id 2 ν) : diffEntropy μ ≤
    diffEntropy (μ ∗ ν) := by
  rcases eq_or_ne (diffEntropy μ) ⊥ with hbot | hbot
  · rw [hbot]; exact bot_le
  have hμ_pos : 0 < Var[id; μ] := (variance_nonneg id μ).lt_of_ne' fun h0 ↦ hbot
    (diffEntropy_of_variance_id_eq_zero hμ2 h0)
  have hkl_μ := (gaussianKLDiv_ne_top_iff_diffEntropy_ne_bot hμ2 hμ_pos).mpr hbot
  set m₁ := ∫ x, x ∂μ; set m₂ := ∫ y, y ∂ν; set v : ℝ≥0 := (Var[id; μ]).toNNReal
  have hv : v ≠ 0 := (Real.toNNReal_pos.mpr hμ_pos).ne'
  have hv_coe : (v : ℝ) = Var[id; μ] := Real.coe_toNNReal _ hμ_pos.le
  let η : Kernel ℝ ℝ := Kernel.const ℝ (gaussianReal (m₁ + m₂) v)
  have hkl_le : klDiv (μ ∗ ν) (gaussianReal (m₁ + m₂) v) ≤ gaussianKLDiv μ + ENNReal.ofReal (Var[id;
      ν] / (2 * v)) := by
    rw [← shiftKernel_bind μ ν, show gaussianReal (m₁ + m₂) v = η ∘ₘ ν from (by simp [η])]
    refine klDiv_comp_same_le_lintegral.trans ?_
    have hpt (y : ℝ) : klDiv (shiftKernel μ y) (η y) = gaussianKLDiv μ + ENNReal.ofReal ((y - m₂) ^
        2 / (2 * v)) := by
      dsimp [shiftKernel, η]
      have hmap2 : MemLp id 2 (μ.map fun x ↦ x + y) := (memLp_map_measure_iff
        aestronglyMeasurable_id (measurable_add_const y).aemeasurable).mpr (hμ2.add (memLp_const y))
      have hm_y : ∫ z, z ∂(μ.map fun x ↦ x + y) = m₁ + y :=
        (by simpa [m₁] using integral_id_map_affine (hμ2.integrable one_le_two) 1 y)
      have hv_y : Var[id; μ.map fun x ↦ x + y] = v :=
        (by simpa [hv_coe] using variance_id_map_affine (μ := μ) 1 y)
      rw [klDiv_eq_klDiv_gaussianReal_add hmap2 hv hm_y hv_y (m₁ + m₂) hv, show klDiv (μ.map fun x ↦
        x + y) (gaussianReal (m₁ + y) v) = gaussianKLDiv (μ.map fun x ↦ x + y) from
        (by rw [gaussianKLDiv_def, hm_y, hv_y]; simp), gaussianKLDiv_map_add_const,
        klDiv_gaussianReal_same_var (m₁ + y) (m₁ + m₂) hv]; congr 2; ring
    simp_rw [hpt]; rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
      ← ofReal_integral_eq_lintegral_ofReal ((integrable_sub_sq_of_memLp_two hν2 m₂).div_const (2 *
      (v : ℝ))) (ae_of_all _ fun _ ↦ div_nonneg (sq_nonneg _) (by positivity)), integral_div, show ∫
      y, (y - m₂) ^ 2 ∂ν = Var[id; ν] from (variance_eq_integral hν2.aemeasurable).symm]
  have hkl_conv_ne := ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hkl_μ, ENNReal.ofReal_ne_top⟩)
    hkl_le; have hμν2 := memLp_id_two_conv hμ2 hν2
  have hm_conv := integral_id_conv (hμ2.integrable one_le_two) (hν2.integrable one_le_two)
  have hbridge_conv := klDiv_gaussianReal_eq_neg_diffEntropy_add hμν2 (m₁ + m₂) hv
  have hsq_conv : ∫ z, (z - (m₁ + m₂)) ^ 2 ∂(μ ∗ ν) = (v : ℝ) + Var[id; ν] := by
    have hveq := (variance_eq_integral hμν2.aemeasurable).symm
    simp only [id_eq, hm_conv] at hveq; rw [hveq, variance_id_conv hμ2 hν2, hv_coe]
  rw [hsq_conv, ← EReal.coe_ennreal_toReal hkl_conv_ne] at hbridge_conv
  have hμν_eq := congrArg Neg.neg (EReal.sub_coe_eq_iff_eq_add_coe.mpr hbridge_conv)
  rw [EReal.neg_sub_coe, neg_neg, ← EReal.coe_sub] at hμν_eq
  have hμ_eq := diffEntropy_eq_gaussian_sub_gaussianKLDiv hμ2 hμ_pos
  rw [← EReal.coe_ennreal_toReal hkl_μ, ← EReal.coe_sub] at hμ_eq
  rw [hμ_eq, hμν_eq.symm, EReal.coe_le_coe_iff]; have htoReal_le := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨hkl_μ, ENNReal.ofReal_ne_top⟩) hkl_le
  rw [ENNReal.toReal_add hkl_μ ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (div_nonneg
    (variance_nonneg id ν) (by positivity))] at htoReal_le
  have hlog_id : (2 * (v : ℝ))⁻¹ * ((v : ℝ) + Var[id; ν]) + 2⁻¹ * Real.log (2 * Real.pi * v) =
      2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * Var[id; μ]) + Var[id; ν] / (2 * v) := by
    rw [hv_coe, show 2 * Real.pi * Real.exp 1 * Var[id; μ] = (2 * Real.pi * Var[id; μ]) * Real.exp 1
      from (by ring), Real.log_mul (by positivity) (Real.exp_pos 1).ne', Real.log_exp]
    field_simp [hμ_pos.ne']; ring
  linarith

/-- Real-valued convolution monotonicity of `diffEntropy` when `diffEntropy μ ≠ ⊥`. -/
theorem toReal_diffEntropy_le_toReal_diffEntropy_conv (hμ2 : MemLp id 2 μ) (hν2 : MemLp id 2 ν)
  (hbot : diffEntropy μ ≠ ⊥) : (diffEntropy μ).toReal ≤ (diffEntropy (μ ∗ ν)).toReal :=
  EReal.toReal_le_toReal (diffEntropy_le_diffEntropy_conv hμ2 hν2) hbot
  (diffEntropy_ne_top_of_memLp_two (memLp_id_two_conv hμ2 hν2))

private lemma gaussianKLDiv_conv_ne_top (hμ2 : MemLp id 2 μ) (hν2 : MemLp id 2 ν) (hμ_pos : 0 <
    Var[id; μ]) (hfin : gaussianKLDiv μ ≠ ⊤) : gaussianKLDiv (μ ∗ ν) ≠ ⊤ := by
  have hbot_μ := (gaussianKLDiv_ne_top_iff_diffEntropy_ne_bot hμ2 hμ_pos).mp hfin
  have hμν_pos : 0 < Var[id; μ ∗ ν] := by
    rw [variance_id_conv hμ2 hν2]; exact add_pos_of_pos_of_nonneg hμ_pos (variance_nonneg id ν)
  exact (gaussianKLDiv_ne_top_iff_diffEntropy_ne_bot (memLp_id_two_conv hμ2 hν2) hμν_pos).mpr fun h0
    ↦ hbot_μ (le_bot_iff.mp (h0 ▸ diffEntropy_le_diffEntropy_conv hμ2 hν2))

/-- **Real-valued convolution perturbation bound on `gaussianKLDiv`** when `gaussianKLDiv μ ≠ ⊤`. -/
theorem toReal_gaussianKLDiv_conv_le (hμ2 : MemLp id 2 μ) (hν2 : MemLp id 2 ν) (hμ_pos : 0 < Var[id;
    μ]) (hfin : gaussianKLDiv μ ≠ ⊤) : (gaussianKLDiv (μ ∗ ν)).toReal ≤ (gaussianKLDiv μ).toReal +
    2⁻¹ * Real.log (1 + Var[id; ν] / Var[id; μ]) := by
  have hμν_pos : 0 < Var[id; μ ∗ ν] := by
    rw [variance_id_conv hμ2 hν2]; exact add_pos_of_pos_of_nonneg hμ_pos (variance_nonneg id ν)
  have hent := toReal_diffEntropy_le_toReal_diffEntropy_conv hμ2 hν2
    ((gaussianKLDiv_ne_top_iff_diffEntropy_ne_bot hμ2 hμ_pos).mp hfin)
  rw [toReal_gaussianKLDiv_eq (memLp_id_two_conv hμ2 hν2) hμν_pos (gaussianKLDiv_conv_ne_top hμ2 hν2
    hμ_pos hfin), toReal_gaussianKLDiv_eq hμ2 hμ_pos hfin, variance_id_conv hμ2 hν2]
  have hratio_pos : 0 < 1 + Var[id; ν] / Var[id; μ] := add_pos_of_pos_of_nonneg one_pos (div_nonneg
    (variance_nonneg id ν) hμ_pos.le)
  have hlog_eq : 2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * (Var[id; μ] + Var[id; ν])) =
      2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * Var[id; μ]) +
        2⁻¹ * Real.log (1 + Var[id; ν] / Var[id; μ]) := by
    rw [show 2 * Real.pi * Real.exp 1 * (Var[id; μ] + Var[id; ν]) = (2 * Real.pi * Real.exp 1 *
      Var[id; μ]) * (1 + Var[id; ν] / Var[id; μ]) from (by field_simp [hμ_pos.ne']), Real.log_mul
      (by positivity) hratio_pos.ne']; ring
  linarith

/-- **Unconditional convolution perturbation bound on `gaussianKLDiv`** in `ℝ≥0∞`. -/
theorem gaussianKLDiv_conv_le (hμ2 : MemLp id 2 μ) (hν2 : MemLp id 2 ν) (hμ_pos : 0 < Var[id; μ]) :
    gaussianKLDiv (μ ∗ ν) ≤ gaussianKLDiv μ + ENNReal.ofReal (2⁻¹ * Real.log (1 + Var[id; ν] /
    Var[id; μ])) := by
  by_cases hfin : gaussianKLDiv μ = ⊤
  · simp [hfin]
  have hnn : 0 ≤ 2⁻¹ * Real.log (1 + Var[id; ν] / Var[id; μ]) := mul_nonneg (by positivity)
    (Real.log_nonneg (by linarith [div_nonneg (variance_nonneg id ν) hμ_pos.le]))
  rw [← ENNReal.ofReal_toReal (gaussianKLDiv_conv_ne_top hμ2 hν2 hμ_pos hfin), ←
    ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_add ENNReal.toReal_nonneg hnn]
  exact ENNReal.ofReal_le_ofReal (toReal_gaussianKLDiv_conv_le hμ2 hν2 hμ_pos hfin)
end ConvolutionMonotonicity
section BarronDeBruijn
private noncomputable def barronG (P : Measure ℝ) (t : ℝ) : ℝ := -(gaussianKLDiv (P ∗ gaussianReal 0
  (t / (1 - t) * Var[id; P]).toNNReal)).toReal

private noncomputable def barronF (P : Measure ℝ) (t : ℝ) : ℝ := (standardizedFisherInfo ((P.map
  (fun x ↦ Real.sqrt (1 - t) * x)) ∗ gaussianReal 0 (t * Var[id; P]).toNNReal)).toReal / (2 * (1 -
  t))

private lemma klDiv_conv_le_left (μ₁ μ₂ ν : Measure ℝ) [IsProbabilityMeasure μ₁]
    [IsProbabilityMeasure μ₂] [IsProbabilityMeasure ν] : klDiv (μ₁ ∗ ν) (μ₂ ∗ ν) ≤ klDiv μ₁ μ₂ := by
  rw [Measure.conv_comm μ₁ ν, Measure.conv_comm μ₂ ν, ← shiftKernel_bind ν μ₁, ← shiftKernel_bind ν
    μ₂]
  simpa using klDiv_comp_le_klDiv_add_lintegral (μ := μ₁) (ν := μ₂) (κ := shiftKernel ν) (η :=
    shiftKernel ν)
variable {P : Measure ℝ} [IsProbabilityMeasure P]
private lemma toReal_gaussianKLDiv_conv_gaussianReal_eq_sub (h2 : MemLp id 2 P) {t : ℝ} (ht : 0 < t)
    : (gaussianKLDiv (P ∗ gaussianReal 0 t.toNNReal)).toReal = 2⁻¹ * Real.log (2 * Real.pi *
    Real.exp 1 * (Var[id; P] + t)) - (diffEntropy (P ∗ gaussianReal 0 t.toNNReal)).toReal := by
  rw [gaussianKLDiv_conv_gaussianReal_eq h2 ht]
  linarith [toReal_diffEntropy_conv_gaussianReal_eq_sub_klDiv h2 ht]

/-- **Relative-entropy de Bruijn derivative identity** for `t > 0`. -/
theorem hasDerivAt_toReal_gaussianKLDiv_conv_gaussianReal (h2 : MemLp id 2 P) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ (gaussianKLDiv (P ∗ gaussianReal 0 s.toNNReal)).toReal)
    (-(standardizedFisherInfo (P ∗ gaussianReal 0 t.toNNReal)).toReal / (2 * (Var[id; P] + t))) t :=
    by
  set σ2 := Var[id; P]; have hσt : 0 < σ2 + t := add_pos_of_nonneg_of_pos (variance_nonneg id P) ht
  have hev : (fun s : ℝ ↦ 2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * (σ2 + s)) - (diffEntropy (P ∗
      gaussianReal 0 s.toNNReal)).toReal) =ᶠ[𝓝 t] fun s : ℝ ↦ (gaussianKLDiv (P ∗ gaussianReal 0
      s.toNNReal)).toReal := by
    filter_upwards [Ioi_mem_nhds ht] with s hs using (toReal_gaussianKLDiv_conv_gaussianReal_eq_sub
      h2 hs).symm
  have hlog_deriv := ((((hasDerivAt_id' t).const_add σ2).const_mul (2 * Real.pi * Real.exp 1)
    |>.log (by positivity)).const_mul (2⁻¹ : ℝ)).congr_deriv (by
      field_simp [hσt.ne', Real.pi_ne_zero, (Real.exp_pos 1).ne'] :
      _ = (2 * (σ2 + t))⁻¹)
  have hstd := toReal_standardizedFisherInfo (hasLocationScore_gaussianSmoothedScore P
    (Real.toNNReal_pos.mpr ht).ne') (memLp_id_two_conv_gaussianReal h2 t.toNNReal)
  rw [variance_id_conv h2 (memLp_id_gaussianReal 2), variance_id_gaussianReal, Real.coe_toNNReal _
    ht.le] at hstd
  refine ((hlog_deriv.sub (hasDerivAt_toReal_diffEntropy_conv_gaussianReal h2 ht))
    |>.congr_of_eventuallyEq hev.symm).congr_deriv ?_; rw [hstd]; field_simp [hσt.ne']; ring

/-- **Additive-noise integral form of de Bruijn's identity** for `0 < a ≤ b`. -/
theorem toReal_gaussianKLDiv_conv_gaussianReal_sub_eq_intervalIntegral (h2 : MemLp id 2 P) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) : (gaussianKLDiv (P ∗ gaussianReal 0 a.toNNReal)).toReal -
    (gaussianKLDiv (P ∗ gaussianReal 0 b.toNNReal)).toReal = ∫ u in a..b, (standardizedFisherInfo (P
    ∗ gaussianReal 0 u.toNNReal)).toReal / (2 * (Var[id; P] + u)) := by
  have hderiv : ∀ u ∈ Set.uIcc a b, HasDerivAt
      (fun s ↦ -(gaussianKLDiv (P ∗ gaussianReal 0 s.toNNReal)).toReal)
      ((standardizedFisherInfo (P ∗ gaussianReal 0 u.toNNReal)).toReal /
        (2 * (Var[id; P] + u))) u := fun u hu ↦ by
    rw [Set.uIcc_of_le hab] at hu; exact (hasDerivAt_toReal_gaussianKLDiv_conv_gaussianReal h2
      (ha.trans_le hu.1)).neg.congr_deriv (by ring)
  have hint := intervalIntegral.intervalIntegrable_deriv_of_nonneg
    (fun u hu ↦ (hderiv u hu).continuousAt.continuousWithinAt)
    (fun u hu ↦ by rw [min_eq_left hab, max_eq_right hab] at hu
                   exact hderiv u (Set.uIcc_of_le hab ▸ Set.Ioo_subset_Icc_self hu))
    (fun u hu ↦ by rw [min_eq_left hab] at hu; exact div_nonneg ENNReal.toReal_nonneg
                     (mul_nonneg zero_le_two (add_pos_of_nonneg_of_pos (variance_nonneg id P)
                       (ha.trans hu.1)).le))
  linarith [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]

private lemma tendsto_gaussianKLDiv_conv_gaussianReal_nhdsWithin_zero (h2 : MemLp id 2 P) : Tendsto
    (fun ε : ℝ ↦ gaussianKLDiv (P ∗ gaussianReal 0 ε.toNNReal)) (𝓝[>] 0) (𝓝 (gaussianKLDiv P)) := by
  set m := ∫ x, x ∂P; set v := Var[id; P]; have hv : 0 ≤ v := variance_nonneg id P
  have hpair := (tendsto_conv_gaussianReal_nhdsWithin_zero P).prodMk_nhds
    (tendsto_gaussianReal_add_nhdsWithin_zero m hv)
  have hlsc := TauCeti.lowerSemicontinuous_klDiv_probabilityMeasure (α := ℝ)
  have heq : ∀ᶠ ε : ℝ in 𝓝[>] 0, gaussianKLDiv (P ∗ gaussianReal 0 ε.toNNReal) = klDiv (P ∗
      gaussianReal 0 ε.toNNReal) (gaussianReal m (v + ε).toNNReal) := by
    filter_upwards [self_mem_nhdsWithin] with _ hε using gaussianKLDiv_conv_gaussianReal_eq h2 hε
  have hdp : ∀ᶠ ε : ℝ in 𝓝[>] 0, klDiv (P ∗ gaussianReal 0 ε.toNNReal) (gaussianReal m (v +
      ε).toNNReal) ≤ gaussianKLDiv P := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [gaussianKLDiv_def, show gaussianReal m (v + ε).toNNReal = gaussianReal m v.toNNReal ∗
      gaussianReal 0 ε.toNNReal from
      (by rw [gaussianReal_conv_gaussianReal, add_zero, Real.toNNReal_add hv hε.le])]
    exact klDiv_conv_le_left P (gaussianReal m v.toNNReal) (gaussianReal 0 ε.toNNReal)
  exact (tendsto_order.mpr ⟨fun a ha ↦ hpair.eventually (hlsc.lowerSemicontinuousAt
    (P.toProbabilityMeasure, (gaussianReal m v.toNNReal).toProbabilityMeasure) a ha), fun b hb ↦
    hdp.mono fun _ hε ↦ hε.trans_lt hb⟩ : Tendsto (fun ε : ℝ ↦ klDiv (P ∗ gaussianReal 0 ε.toNNReal)
    (gaussianReal m (v + ε).toNNReal)) _ _).congr' (heq.mono fun _ h ↦ h.symm)

private lemma barron_rescaled_deriv_and_cont (h2 : MemLp id 2 P) (hvar : 0 < Var[id; P]) (hfin :
    gaussianKLDiv P ≠ ⊤) : ContinuousOn (barronG P) (Set.Icc 0 (1 / 2)) ∧ (∀ t ∈ Set.Ioo (0 : ℝ) 1,
    HasDerivAt (barronG P) (barronF P t) t) ∧ barronG P 0 = -(gaussianKLDiv P).toReal ∧ barronG P (1
    / 2) = -(gaussianKLDiv ((P.map (fun x ↦ (Real.sqrt 2)⁻¹ * x)) ∗ gaussianReal 0 (Var[id; P] /
    2).toNNReal)).toReal := by
  set σ2 := Var[id; P]; let u : ℝ → ℝ := fun t ↦ t / (1 - t) * σ2
  have hu_deriv : ∀ t : ℝ, t < 1 → HasDerivAt u (σ2 / (1 - t) ^ 2) t := fun t ht1 ↦ by
    have h1t : 0 < 1 - t := sub_pos.mpr ht1
    exact (((hasDerivAt_id' t).div ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t))
      h1t.ne').mul_const σ2).congr_deriv (by dsimp only [Pi.sub_apply]; field_simp [h1t.ne']; ring)
  have hG_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (barronG P) (barronF P t) t := fun t ht ↦ by
    have h1t : 0 < 1 - t := sub_pos.mpr ht.2
    have hut_pos : 0 < u t := mul_pos (div_pos ht.1 h1t) hvar
    have hscale : standardizedFisherInfo (P ∗ gaussianReal 0 (u t).toNNReal) =
        standardizedFisherInfo ((P.map (fun x ↦ Real.sqrt (1 - t) * x)) ∗ gaussianReal 0 (t *
        σ2).toNNReal) := by
      rw [← standardizedFisherInfo_map_const_mul _ (Real.sqrt_pos.mpr h1t).ne', conv_map_const_mul,
        gaussianReal_map_const_mul_toNNReal 0 _ hut_pos.le, mul_zero, Real.sq_sqrt h1t.le, show (1 -
        t) * u t = t * σ2 from (by dsimp only [u]; field_simp [h1t.ne'])]
    refine (((hasDerivAt_toReal_gaussianKLDiv_conv_gaussianReal h2 hut_pos).neg).comp t (hu_deriv t
      ht.2)).congr_deriv ?_
    have hsum : σ2 + u t = σ2 / (1 - t) := (by dsimp only [u]; field_simp [h1t.ne']; ring)
    change _ = barronF P t; rw [barronF, ← hscale, hsum]; field_simp [h1t.ne', hvar.ne']
  have hG0 : barronG P 0 = -(gaussianKLDiv P).toReal := by
    rw [barronG, zero_div, zero_mul, Real.toNNReal_zero, gaussianReal_zero_var, conv_dirac_zero]
  refine ⟨fun t ht ↦ ?_, hG_deriv, hG0, by
    rw [barronG, show (1 / 2 : ℝ) / (1 - 1 / 2) * σ2 = σ2 from (by ring), ←
      gaussianKLDiv_map_const_mul (inv_ne_zero (Real.sqrt_pos.mpr two_pos).ne'), conv_map_const_mul,
      gaussianReal_map_const_mul_toNNReal 0 _ hvar.le, mul_zero, inv_pow, Real.sq_sqrt zero_le_two,
      inv_mul_eq_div]⟩
  rcases ht.1.eq_or_lt with rfl | ht_pos
  · have hu0 : Tendsto u (𝓝[>] 0) (𝓝 0) := by
      simpa [u] using (hu_deriv 0 zero_lt_one).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hu_pos : ∀ᶠ s : ℝ in 𝓝[>] 0, u s ∈ Set.Ioi (0 : ℝ) := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs using mul_pos (div_pos hs.1 (sub_pos.mpr
        hs.2)) hvar
    have hGt0 : Tendsto (barronG P) (𝓝[>] 0) (𝓝 (barronG P 0)) := hG0 ▸
      (((ENNReal.continuousAt_toReal hfin).tendsto.comp
      (tendsto_gaussianKLDiv_conv_gaussianReal_nhdsWithin_zero h2)).neg.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hu0 hu_pos))
    rw [ContinuousWithinAt, Filter.tendsto_iff_forall_eventually_mem]; intro U hU
    rw [eventually_nhdsWithin_iff]
    filter_upwards [eventually_nhdsWithin_iff.mp (hGt0.eventually hU)] with s hs hsIcc
    exact hsIcc.1.eq_or_lt.elim (fun h0 ↦ h0 ▸ mem_of_mem_nhds hU) fun hs_pos ↦ hs hs_pos
  · exact (hG_deriv t ⟨ht_pos, ht.2.trans_lt (by norm_num)⟩).continuousAt.continuousWithinAt

/-- Integrability on `(0, 1 / 2)` of the standardized Fisher integrand in **Barron's identity**. -/
theorem integrableOn_standardizedFisherInfo_barron (h2 : MemLp id 2 P) (hvar : 0 < Var[id; P]) (hfin
    : gaussianKLDiv P ≠ ⊤) : IntegrableOn (fun t : ℝ ↦ (standardizedFisherInfo ((P.map (fun x ↦
    Real.sqrt (1 - t) * x)) ∗ gaussianReal 0 (t * Var[id; P]).toNNReal)).toReal / (2 * (1 - t)))
    (Set.Ioo 0 (1 / 2)) volume := by
  obtain ⟨hcont, hderiv, _, _⟩ := barron_rescaled_deriv_and_cont h2 hvar hfin
  rw [← integrableOn_Ioc_iff_integrableOn_Ioo]; exact intervalIntegral.integrableOn_deriv_of_nonneg
    hcont (fun t ht ↦ hderiv t ⟨ht.1, ht.2.trans (by norm_num)⟩) (fun t ht ↦ div_nonneg
    ENNReal.toReal_nonneg (mul_nonneg zero_le_two (by linarith [ht.2])))

/-- **Barron's integral form of de Bruijn's identity** on `Set.Ioo 0 (1 / 2)`. -/
theorem toReal_gaussianKLDiv_eq_add_setIntegral_standardizedFisherInfo (h2 : MemLp id 2 P) (hvar : 0
    < Var[id; P]) (hfin : gaussianKLDiv P ≠ ⊤) : (gaussianKLDiv P).toReal = (gaussianKLDiv ((P.map
    (fun x ↦ (Real.sqrt 2)⁻¹ * x)) ∗ gaussianReal 0 (Var[id; P] / 2).toNNReal)).toReal + ∫ t in
    Set.Ioo (0 : ℝ) (1 / 2), (standardizedFisherInfo ((P.map (fun x ↦ Real.sqrt (1 - t) * x)) ∗
    gaussianReal 0 (t * Var[id; P]).toNNReal)).toReal / (2 * (1 - t)) := by
  obtain ⟨hcont, hderiv, hG0, hG_half⟩ := barron_rescaled_deriv_and_cont h2 hvar hfin
  have hint_ivl : IntervalIntegrable (barronF P) volume 0 (1 / 2) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2),
      integrableOn_Ioc_iff_integrableOn_Ioo]
    exact integrableOn_standardizedFisherInfo_barron h2 hvar hfin
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)
    hcont (fun t ht ↦ hderiv t ⟨ht.1, ht.2.trans (by norm_num)⟩) hint_ivl
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2),
    MeasureTheory.integral_Ioc_eq_integral_Ioo, hG_half, hG0] at hftc
  dsimp only [barronF] at hftc; linarith
end BarronDeBruijn
section WeakContinuity
private lemma mul_exp_neg_le_one (u : ℝ) : u * Real.exp (-u) ≤ 1 := (mul_le_mul_of_nonneg_right
  ((by linarith : u ≤ u + 1).trans (Real.add_one_le_exp u)) (Real.exp_pos _).le).trans_eq
  (by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero])

private lemma gaussianPDFReal_le {σ : ℝ} (hσ : 0 < σ) (x y : ℝ) : gaussianPDFReal x σ.toNNReal y ≤
    (Real.sqrt (2 * Real.pi * σ))⁻¹ := by
  rw [gaussianPDFReal_toNNReal_of_pos hσ]
  exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))

private lemma sq_div_mul_gaussianPDFReal_le_two_tau {τ : ℝ} (hτ : 0 < τ) (x y : ℝ) : (x - y) ^ 2 / τ
    ^ 2 * gaussianPDFReal x τ.toNNReal y ≤ (4 * Real.sqrt 2 / τ) * gaussianPDFReal x (2 *
    τ).toNNReal y := by
  have h2τ : 0 < 2 * τ := (by positivity); set u := (y - x) ^ 2 / (4 * τ)
  have hsqrt : (Real.sqrt (2 * Real.pi * τ))⁻¹ = Real.sqrt 2 * (Real.sqrt (2 * Real.pi * (2 * τ)))⁻¹
      := by
    rw [show 2 * Real.pi * (2 * τ) = 2 * (2 * Real.pi * τ) from (by ring), Real.sqrt_mul
      zero_le_two, mul_inv]; field_simp [(Real.sqrt_pos.mpr two_pos).ne']
  rw [gaussianPDFReal_toNNReal_of_pos hτ, gaussianPDFReal_toNNReal_of_pos h2τ, hsqrt, show -(y - x)
    ^ 2 / (2 * τ) = -u + -u from (by dsimp [u]; ring), show -(y - x) ^ 2 / (2 * (2 * τ)) = -u from
    (by dsimp [u]; ring), Real.exp_add, show (x - y) ^ 2 / τ ^ 2 = (4 / τ) * u from
    (by dsimp [u]; field_simp [hτ.ne']; ring)]
  have hle := mul_le_mul_of_nonneg_left (mul_exp_neg_le_one u) (by positivity :
    0 ≤ (4 * Real.sqrt 2 / τ) * ((Real.sqrt (2 * Real.pi * (2 * τ)))⁻¹ * Real.exp (-u)))
  linarith [show (4 / τ * u) * (Real.sqrt 2 * (Real.sqrt (2 * Real.pi * (2 * τ)))⁻¹ * (Real.exp (-u)
    * Real.exp (-u))) = (4 * Real.sqrt 2 / τ) * ((Real.sqrt (2 * Real.pi * (2 * τ)))⁻¹ * Real.exp
    (-u)) * (u * Real.exp (-u)) from (by ring)]

private noncomputable def bcfOfBound (f : ℝ → ℝ) (hf : Continuous f) (C : ℝ) (hb : ∀ x, ‖f x‖ ≤ C) :
  ℝ →ᵇ ℝ := BoundedContinuousFunction.mkOfBound ⟨f, hf⟩ (2 * C) fun x₁ x₂ ↦ (dist_le_norm_add_norm _
  _).trans (by change ‖f x₁‖ + ‖f x₂‖ ≤ 2 * C; linarith [hb x₁, hb x₂])

/-- **Pratt's generalized dominated-convergence theorem** for `AEStronglyMeasurable` sequences. -/
theorem tendsto_integral_of_abs_le_of_tendsto_integral {α : Type*} [MeasurableSpace α] {μ : Measure
    α} {f g : ℕ → α → ℝ} {f₀ g₀ : α → ℝ} (hf : ∀ n, AEStronglyMeasurable (f n) μ) (hg : ∀ n,
    Integrable (g n) μ) (hg_lim : Integrable g₀ μ) (hdom : ∀ n, ∀ᵐ y ∂μ, |f n y| ≤ g n y) (hf_ae :
    ∀ᵐ y ∂μ, Tendsto (fun n ↦ f n y) atTop (𝓝 (f₀ y))) (hg_ae : ∀ᵐ y ∂μ, Tendsto (fun n ↦ g n y)
    atTop (𝓝 (g₀ y))) (hint_g : Tendsto (fun n ↦ ∫ y, g n y ∂μ) atTop (𝓝 (∫ y, g₀ y ∂μ))) : Tendsto
    (fun n ↦ ∫ y, f n y ∂μ) atTop (𝓝 (∫ y, f₀ y ∂μ)) := by
  have hg_nn : ∀ n, 0 ≤ᵐ[μ] g n := fun n ↦ (hdom n).mono fun _ hy ↦ (abs_nonneg _).trans hy
  have hf_int : ∀ n, Integrable (f n) μ := fun n ↦ (hg n).mono' (hf n) ((hdom n).mono fun _ hy ↦
    (Real.norm_eq_abs _).trans_le hy)
  have hf_lim_meas := aestronglyMeasurable_of_tendsto_ae atTop hf hf_ae
  have hdom_lim : ∀ᵐ y ∂μ, |f₀ y| ≤ g₀ y := by
    filter_upwards [hf_ae, hg_ae, ae_all_iff.mpr hdom] with _ hfy hgy hny
    exact le_of_tendsto_of_tendsto hfy.abs hgy (Eventually.of_forall hny)
  have hg_lim_nn : 0 ≤ᵐ[μ] g₀ := hdom_lim.mono fun _ hy ↦ (abs_nonneg _).trans hy; have hf_lim_int
    := hg_lim.mono' hf_lim_meas (hdom_lim.mono fun _ hy ↦ (Real.norm_eq_abs _).trans_le hy)
  have hL1_g := MeasureTheory.tendsto_integral_abs_sub_of_tendsto_ae hg hg_lim hg_nn hg_lim_nn hg_ae
    hint_g
  have hmin_meas : ∀ n, AEStronglyMeasurable (fun y ↦ min |f n y - f₀ y| (2 * g₀ y)) μ := fun n ↦
    (continuous_min.comp_aestronglyMeasurable (((hf n).sub hf_lim_meas).norm.prodMk
    (hg_lim.const_mul 2).aestronglyMeasurable)).congr (ae_of_all _ fun _ ↦
    (by simp [Real.norm_eq_abs]))
  have hmin_dom : ∀ n, ∀ᵐ y ∂μ, ‖min |f n y - f₀ y| (2 * g₀ y)‖ ≤ 2 * g₀ y := fun n ↦ hg_lim_nn.mono
    fun _ hy ↦ (Real.norm_of_nonneg (le_min (abs_nonneg _) (mul_nonneg zero_le_two hy))).trans_le
    (min_le_right _ _)
  have hlim : Tendsto (fun n ↦ ∫ y, min |f n y - f₀ y| (2 * g₀ y) ∂μ)
      atTop (𝓝 (∫ _ : α, (0 : ℝ) ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun y ↦ 2 * g₀ y) hmin_meas (hg_lim.const_mul 2)
      hmin_dom ((hf_ae.and hg_lim_nn).mono fun y ⟨hfy, hgy⟩ ↦ by
        simpa [min_eq_left (mul_nonneg zero_le_two hgy)] using
          ((hfy.sub_const (f₀ y)).abs).min (tendsto_const_nhds (x := 2 * g₀ y)))
  simp only [integral_zero] at hlim; rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (by simpa using hlim.add hL1_g)
  have hmin_int := (hg_lim.const_mul 2).mono' (hmin_meas n) (hmin_dom n)
  have hg_diff_int : Integrable (fun y ↦ |g n y - g₀ y|) μ := ((hg n).sub hg_lim).abs
  rw [← integral_sub (hf_int n) hf_lim_int, ← integral_add hmin_int hg_diff_int]
  refine (norm_integral_le_integral_norm _).trans (integral_mono_ae ((hf_int n).sub hf_lim_int).norm
    (hmin_int.add hg_diff_int) ?_)
  filter_upwards [hdom n, hdom_lim] with y hfn hfl
  rw [Real.norm_eq_abs]; change |f n y - f₀ y| ≤ min |f n y - f₀ y| (2 * g₀ y) + |g n y - g₀ y|
  rcases le_or_gt |f n y - f₀ y| (2 * g₀ y) with hle | hgt
  · rw [min_eq_left hle]; linarith [abs_nonneg (g n y - g₀ y)]
  · rw [min_eq_right hgt.le]; linarith [abs_sub (f n y) (f₀ y), le_abs_self (g n y - g₀ y)]
variable {P : ℕ → ProbabilityMeasure ℝ} {P₀ : ProbabilityMeasure ℝ} {τ : ℝ}
private lemma tendsto_gaussianSmoothedPDF_and_deriv_of_tendsto (hP : Tendsto P atTop (𝓝 P₀)) (hτ : 0
    < τ) (y : ℝ) : Tendsto (fun n ↦ gaussianSmoothedPDF (P n : Measure ℝ) τ y) atTop (𝓝
    (gaussianSmoothedPDF (P₀ : Measure ℝ) τ y)) ∧ Tendsto (fun n ↦ deriv (gaussianSmoothedPDF (P n :
    Measure ℝ) τ) y) atTop (𝓝 (deriv (gaussianSmoothedPDF (P₀ : Measure ℝ) τ) y)) := by
  have h2τ : 0 < 2 * τ := (by positivity)
  have hlim_all := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hP
  let φ₀ := bcfOfBound (fun x ↦ gaussianPDFReal x τ.toNNReal y)
    (by simp only [gaussianPDFReal_def]; fun_prop) (Real.sqrt (2 * Real.pi * τ))⁻¹ fun x ↦
    (Real.norm_of_nonneg (gaussianPDFReal_nonneg _ _ _)).trans_le (gaussianPDFReal_le hτ x y)
  let φ₁ := bcfOfBound (fun x ↦ (x - y) / τ * gaussianPDFReal x τ.toNNReal y)
    (by simp only [gaussianPDFReal_def]; fun_prop)
    ((4 * Real.sqrt 2 / τ) * (Real.sqrt (2 * Real.pi * (2 * τ)))⁻¹ +
      (Real.sqrt (2 * Real.pi * τ))⁻¹) fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hτ, abs_of_nonneg (gaussianPDFReal_nonneg _
        _ _)]; have h1 : 0 ≤ (|x - y| / τ - 1) ^ 2 := sq_nonneg _
      rw [sub_sq, div_pow, sq_abs] at h1; have hq : |x - y| / τ ≤ (x - y) ^ 2 / τ ^ 2 + 1 :=
        (by linarith [div_nonneg (abs_nonneg (x - y)) hτ.le])
      have hmul := mul_le_mul_of_nonneg_right hq (gaussianPDFReal_nonneg x τ.toNNReal y)
      have hdom := sq_div_mul_gaussianPDFReal_le_two_tau hτ x y
      have hb2 := mul_le_mul_of_nonneg_left (gaussianPDFReal_le h2τ x y)
        (by positivity : 0 ≤ 4 * Real.sqrt 2 / τ); linarith [gaussianPDFReal_le hτ x y]
  exact ⟨(by simpa [gaussianSmoothedPDF_def, φ₀, bcfOfBound] using hlim_all φ₀),
    (by simpa [← deriv_gaussianSmoothedPDF _ hτ y, φ₁, bcfOfBound] using hlim_all φ₁)⟩

private lemma fisher_score_dom_two_tau (μ : Measure ℝ) [IsProbabilityMeasure μ] (hτ : 0 < τ) (y : ℝ)
    : |(deriv (gaussianSmoothedPDF μ τ) y) ^ 2 / gaussianSmoothedPDF μ τ y| ≤ (4 * Real.sqrt 2 / τ)
    * gaussianSmoothedPDF μ (2 * τ) y := by
  have h2τ : 0 < 2 * τ := (by positivity)
  rw [abs_of_nonneg (div_nonneg (sq_nonneg _) (gaussianSmoothedPDF_pos μ hτ y).le)]
  have hint_lhs : Integrable (fun x ↦ (x - y) ^ 2 / τ ^ 2 * gaussianPDFReal x τ.toNNReal y) μ :=
    ((integrable_gaussianPDFReal_left μ h2τ y).const_mul (4 * Real.sqrt 2 / τ)).mono'
    (Continuous.measurable (by simp only [gaussianPDFReal_def]; fun_prop)).aestronglyMeasurable
    (ae_of_all _ fun x ↦ (Real.norm_of_nonneg (mul_nonneg (by positivity) (gaussianPDFReal_nonneg _
    _ _))).trans_le (sq_div_mul_gaussianPDFReal_le_two_tau hτ x y))
  exact (deriv_gaussianSmoothedPDF_sq_div_le μ hτ y).trans ((integral_mono hint_lhs
    ((integrable_gaussianPDFReal_left μ h2τ y).const_mul _) fun x ↦
    sq_div_mul_gaussianPDFReal_le_two_tau hτ x y).trans_eq
    (by rw [integral_const_mul, gaussianSmoothedPDF_def]))

/-- **Weak-convergence continuity of Gaussian-smoothed location Fisher information** (`0 < τ`). -/
theorem tendsto_toReal_locationFisherInfo_conv_gaussianReal (hP : Tendsto P atTop (𝓝 P₀)) (hτ : 0 <
    τ) : Tendsto (fun n ↦ (locationFisherInfo ((P n : Measure ℝ) ∗ gaussianReal 0
    τ.toNNReal)).toReal) atTop (𝓝 (locationFisherInfo ((P₀ : Measure ℝ) ∗ gaussianReal 0
    τ.toNNReal)).toReal) := by
  have h2τ : 0 < 2 * τ := (by positivity); have hnn (μ : Measure ℝ) [IsProbabilityMeasure μ] : 0 ≤
    gaussianSmoothedFisherInfo μ τ := gaussianSmoothedFisherInfo_def μ τ ▸ integral_nonneg fun y ↦
    div_nonneg (sq_nonneg _) (gaussianSmoothedPDF_pos μ hτ y).le
  simp_rw [locationFisherInfo_conv_gaussianReal_eq_smoothedFisherInfo hτ, ENNReal.toReal_ofReal (hnn
    _), gaussianSmoothedFisherInfo_def]
  refine tendsto_integral_of_abs_le_of_tendsto_integral (fun n ↦
    (integrable_gaussianSmoothedFisherInfo (P n : Measure ℝ) hτ).aestronglyMeasurable) (fun n ↦
    (integrable_gaussianSmoothedPDF (P n : Measure ℝ) h2τ).const_mul _)
    ((integrable_gaussianSmoothedPDF (P₀ : Measure ℝ) h2τ).const_mul _) (fun n ↦ ae_of_all _
    (fisher_score_dom_two_tau (P n : Measure ℝ) hτ)) (ae_of_all _ fun y ↦ ?_) (ae_of_all _ fun y ↦
    (tendsto_gaussianSmoothedPDF_and_deriv_of_tendsto hP h2τ y).1.const_mul _) ?_
  · obtain ⟨hq, hd⟩ := tendsto_gaussianSmoothedPDF_and_deriv_of_tendsto hP hτ y
    exact (hd.pow 2).div hq (gaussianSmoothedPDF_pos (P₀ : Measure ℝ) hτ y).ne'
  · simp_rw [integral_const_mul, integral_gaussianSmoothedPDF_eq_one _ h2τ, mul_one]
    exact tendsto_const_nhds

/-- **Weak-convergence continuity of Gaussian-smoothed `diffEntropy`** (`0 < τ`). -/
theorem tendsto_toReal_diffEntropy_conv_gaussianReal_of_tendsto (hP : Tendsto P atTop (𝓝 P₀)) (h2 :
    ∀ n, MemLp id 2 (P n : Measure ℝ)) (h2₀ : MemLp id 2 (P₀ : Measure ℝ)) (hm2 : Tendsto (fun n ↦ ∫
    x, x ^ 2 ∂(P n : Measure ℝ)) atTop (𝓝 (∫ x, x ^ 2 ∂(P₀ : Measure ℝ)))) (hτ : 0 < τ) : Tendsto
    (fun n ↦ (diffEntropy ((P n : Measure ℝ) ∗ gaussianReal 0 τ.toNNReal)).toReal) atTop (𝓝
    (diffEntropy ((P₀ : Measure ℝ) ∗ gaussianReal 0 τ.toNNReal)).toReal) := by
  simp_rw [diffEntropy_conv_gaussianReal_eq_neg_smoothedNegentropy (h2 _) hτ,
    diffEntropy_conv_gaussianReal_eq_neg_smoothedNegentropy h2₀ hτ, EReal.toReal_coe]
  refine Tendsto.neg ?_; simp_rw [gaussianSmoothedNegentropy_def]
  have hc_tend : Tendsto (fun n ↦ smoothedLogDomConst (P n : Measure ℝ) τ τ + 1) atTop (𝓝
      (smoothedLogDomConst (P₀ : Measure ℝ) τ τ + 1)) := by
    simp_rw [smoothedLogDomConst_def]
    exact (((tendsto_const_nhds.add hm2).div_const τ).const_add _).add_const 1 |>.add_const 1
  have hdom_log (μ : Measure ℝ) [IsProbabilityMeasure μ] (hm : MemLp id 2 μ) (y : ℝ) :
      |gaussianSmoothedPDF μ τ y * Real.log (gaussianSmoothedPDF μ τ y)| ≤ (smoothedLogDomConst μ τ
      τ + 1) * ((1 + y ^ 2) * gaussianSmoothedPDF μ τ y) := by
    have hq_nn := (gaussianSmoothedPDF_pos μ hτ y).le
    have hlog1 := abs_log_gaussianSmoothedPDF_add_one_le μ hm hτ le_rfl le_rfl y
    have hsub : |Real.log (gaussianSmoothedPDF μ τ y)| ≤ |Real.log (gaussianSmoothedPDF μ τ y) + 1|
      + 1 := (by simpa using abs_sub (Real.log (gaussianSmoothedPDF μ τ y) + 1) 1)
    have hlog_le : |Real.log (gaussianSmoothedPDF μ τ y)| ≤
        (smoothedLogDomConst μ τ τ + 1) * (1 + y ^ 2) := by nlinarith [sq_nonneg y]
    rw [abs_mul, abs_of_nonneg hq_nn, mul_comm (gaussianSmoothedPDF μ τ y)]
    exact (mul_le_mul_of_nonneg_right hlog_le hq_nn).trans_eq (by ring)
  refine tendsto_integral_of_abs_le_of_tendsto_integral (fun n ↦
    (integrable_gaussianSmoothedNegentropy (P n : Measure ℝ) (h2 n) hτ) |>.aestronglyMeasurable)
    (fun n ↦ (integrable_one_add_sq_mul_gaussianSmoothedPDF (P n : Measure ℝ) (h2 n) hτ)
    |>.const_mul _) ((integrable_one_add_sq_mul_gaussianSmoothedPDF (P₀ : Measure ℝ) h2₀
    hτ).const_mul _) (fun n ↦ ae_of_all _ (hdom_log (P n : Measure ℝ) (h2 n))) (ae_of_all _ fun y ↦
    ?_) (ae_of_all _ fun y ↦ hc_tend.mul ((tendsto_gaussianSmoothedPDF_and_deriv_of_tendsto hP hτ
    y).1.const_mul (1 + y ^ 2))) ?_
  · have hq := (tendsto_gaussianSmoothedPDF_and_deriv_of_tendsto hP hτ y).1; exact hq.mul
      ((Real.continuousAt_log (gaussianSmoothedPDF_pos (P₀ : Measure ℝ) hτ y).ne').tendsto.comp hq)
  · have hint_val (μ : Measure ℝ) [IsProbabilityMeasure μ] (hm : MemLp id 2 μ) : ∫ y,
        (smoothedLogDomConst μ τ τ + 1) * ((1 + y ^ 2) * gaussianSmoothedPDF μ τ y) =
        (smoothedLogDomConst μ τ τ + 1) * (1 + ((∫ x, x ^ 2 ∂μ) + τ)) := by
      rw [integral_const_mul, show (fun y : ℝ ↦ (1 + y ^ 2) * gaussianSmoothedPDF μ τ y) = fun y ↦
        gaussianSmoothedPDF μ τ y + y ^ 2 * gaussianSmoothedPDF μ τ y from funext fun _ ↦ (by ring),
        integral_add (integrable_gaussianSmoothedPDF μ hτ) (integrable_sq_mul_gaussianSmoothedPDF μ
        hm hτ), integral_gaussianSmoothedPDF_eq_one μ hτ, integral_sq_mul_gaussianSmoothedPDF μ hm
        hτ]
    simp_rw [hint_val (P _ : Measure ℝ) (h2 _), hint_val (P₀ : Measure ℝ) h2₀]
    exact hc_tend.mul (tendsto_const_nhds.add (hm2.add_const τ))

/-- **Weak-convergence continuity of Gaussian-smoothed `gaussianKLDiv`** (`0 < τ`). -/
theorem tendsto_toReal_gaussianKLDiv_conv_gaussianReal_of_tendsto (hP : Tendsto P atTop (𝓝 P₀)) (h2
    : ∀ n, MemLp id 2 (P n : Measure ℝ)) (h2₀ : MemLp id 2 (P₀ : Measure ℝ)) (hm1 : Tendsto (fun n ↦
    ∫ x, x ∂(P n : Measure ℝ)) atTop (𝓝 (∫ x, x ∂(P₀ : Measure ℝ)))) (hm2 : Tendsto (fun n ↦ ∫ x, x
    ^ 2 ∂(P n : Measure ℝ)) atTop (𝓝 (∫ x, x ^ 2 ∂(P₀ : Measure ℝ)))) (hτ : 0 < τ) : Tendsto (fun n
    ↦ (gaussianKLDiv ((P n : Measure ℝ) ∗ gaussianReal 0 τ.toNNReal)).toReal) atTop (𝓝
    (gaussianKLDiv ((P₀ : Measure ℝ) ∗ gaussianReal 0 τ.toNNReal)).toReal) := by
  have hvar_tend : Tendsto (fun n ↦ Var[id; (P n : Measure ℝ)])
      atTop (𝓝 Var[id; (P₀ : Measure ℝ)]) := by
    simp_rw [variance_eq_sub (h2 _), variance_eq_sub h2₀]; exact hm2.sub (hm1.pow 2)
  have hpos₀ : 0 < 2 * Real.pi * Real.exp 1 * (Var[id; (P₀ : Measure ℝ)] + τ) := mul_pos
    (by positivity) (add_pos_of_nonneg_of_pos (variance_nonneg id _) hτ)
  have hlog_tend := ((Real.continuousAt_log hpos₀.ne').tendsto.comp ((hvar_tend.add_const
    τ).const_mul (2 * Real.pi * Real.exp 1))).const_mul (2⁻¹ : ℝ)
  simp_rw [toReal_gaussianKLDiv_conv_gaussianReal_eq_sub (h2 _) hτ,
    toReal_gaussianKLDiv_conv_gaussianReal_eq_sub h2₀ hτ]
  exact hlog_tend.sub (tendsto_toReal_diffEntropy_conv_gaussianReal_of_tendsto hP h2 h2₀ hm2 hτ)
end WeakContinuity
section IIDCLT
variable {Ω : Type*} [MeasurableSpace Ω]
private noncomputable def iidCenteredNormSum (P : Measure Ω) (X : ℕ → Ω → ℝ) (a : ℝ) (n : ℕ) (ω : Ω)
  : ℝ := a * ((Real.sqrt n)⁻¹ * (∑ i ∈ Finset.range n, X i ω - n * P[X 0]))

private lemma memLp_fun_finsetSum {P : Measure Ω} {X : ℕ → Ω → ℝ} (hX : ∀ i, MemLp (X i) 2 P) (n :
  ℕ) : MemLp (fun ω ↦ ∑ i ∈ Finset.range n, X i ω) 2 P := (memLp_finsetSum' (Finset.range n) fun i _
  ↦ hX i).congr_norm (Finset.aemeasurable_fun_sum _ fun i _ ↦ (hX
  i).aemeasurable).aestronglyMeasurable (ae_of_all _ fun _ ↦ (by simp))

private lemma variance_iid_range_sum {P : Measure Ω} {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (h2 : MemLp (X 0) 2 P) (n : ℕ) : Var[fun ω ↦ ∑ i ∈
    Finset.range n, X i ω; P] = n * Var[X 0; P] := by
  have hXi : ∀ i, MemLp (X i) 2 P := fun i ↦ (hident i).memLp_iff.mpr h2
  rw [show (fun ω ↦ ∑ i ∈ Finset.range n, X i ω) = ∑ i ∈ Finset.range n, X i from funext fun ω ↦
    (Finset.sum_apply ω (Finset.range n) X).symm, IndepFun.variance_sum (fun i _ ↦ hXi i) (fun i _ j
    _ hij ↦ hindep.indepFun hij), Finset.sum_congr rfl fun i _ ↦ (hident i).variance_eq,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]
variable {P : Measure Ω} [IsProbabilityMeasure P]
private lemma isProb_map {f : Ω → ℝ} (hf : AEMeasurable f P) : IsProbabilityMeasure (P.map f) :=
  ⟨by rw [Measure.map_apply_of_aemeasurable hf MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

private lemma iidCenteredNormSum_clt_and_shift {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P) (hident : ∀
    i, IdentDistrib (X i) (X 0) P P) (h2 : MemLp (X 0) 2 P) (a : ℝ) : ∃ P_seq : ℕ →
    ProbabilityMeasure ℝ, (∀ n, MemLp id 2 (P_seq n : Measure ℝ)) ∧ (∀ n, ∫ x, x ∂(P_seq n : Measure
    ℝ) = 0) ∧ (∀ n, 1 ≤ n → Var[id; (P_seq n : Measure ℝ)] = a ^ 2 * Var[X 0; P]) ∧ (∀ (n : ℕ) (m :
    ℝ) (v : ℝ≥0), (P.map (fun ω ↦ a * (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, X i ω)) ∗ gaussianReal
    m v = ((P_seq n : Measure ℝ) ∗ gaussianReal 0 v).map (fun z ↦ z + (a * (Real.sqrt n)⁻¹ * (n *
    P[X 0]) + m))) ∧ Tendsto P_seq atTop (𝓝 (gaussianReal 0 (a ^ 2 * Var[X 0;
    P]).toNNReal).toProbabilityMeasure) := by
  have hXi : ∀ i, MemLp (X i) 2 P := fun i ↦ (hident i).memLp_iff.mpr h2
  have hW_lp (n : ℕ) : MemLp (iidCenteredNormSum P X a n) 2 P := (((memLp_fun_finsetSum hXi n).sub
    (memLp_const _)).const_mul _).const_mul a
  let P_seq : ℕ → ProbabilityMeasure ℝ := fun n ↦ ⟨P.map (iidCenteredNormSum P X a n), isProb_map
    (hW_lp n).aemeasurable⟩
  have hcoe (n : ℕ) : (P_seq n : Measure ℝ) = P.map (iidCenteredNormSum P X a n) := rfl
  have hmap_lp (n : ℕ) : MemLp id 2 (P_seq n : Measure ℝ) := (memLp_map_measure_iff
    aestronglyMeasurable_id (hW_lp n).aemeasurable).mpr (hW_lp n)
  have hm1 (n : ℕ) : ∫ x, x ∂(P_seq n : Measure ℝ) = 0 := by
    rw [hcoe, integral_map (hW_lp n).aemeasurable (f := fun x : ℝ ↦ x) aestronglyMeasurable_id]
    dsimp only [iidCenteredNormSum]; rw [integral_const_mul, integral_const_mul, integral_sub
      ((memLp_fun_finsetSum hXi n).integrable one_le_two) (integrable_const _), integral_finsetSum _
      fun i _ ↦ (hXi i).integrable one_le_two, Finset.sum_congr rfl fun i _ ↦ (hident
      i).integral_eq, Finset.sum_const, Finset.card_range, nsmul_eq_mul, integral_const,
      probReal_univ, smul_eq_mul, one_mul, sub_self, mul_zero, mul_zero]
  have hv (n : ℕ) (hn : 1 ≤ n) : Var[id; (P_seq n : Measure ℝ)] = a ^ 2 * Var[X 0; P] := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [hcoe, variance_id_map (hW_lp n).aemeasurable]
    change Var[fun ω ↦ a * ((Real.sqrt n)⁻¹ * (∑ i ∈ Finset.range n, X i ω - n * P[X 0])); P] = _
    rw [variance_const_mul, variance_const_mul, variance_sub_const (Finset.aemeasurable_fun_sum _
      fun i _ ↦ (hident i).aemeasurable_fst).aestronglyMeasurable, inv_pow, Real.sq_sqrt hn_pos.le,
      variance_iid_range_sum hindep hident h2 n]; field_simp [hn_pos.ne']
  have hsh (n : ℕ) (m : ℝ) (v : ℝ≥0) : (P.map (fun ω ↦ a * (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, X
      i ω)) ∗ gaussianReal m v = ((P_seq n : Measure ℝ) ∗ gaussianReal 0 v).map (fun z ↦ z + (a *
      (Real.sqrt n)⁻¹ * (n * P[X 0]) + m)) := by
    have hmap : P.map (fun ω ↦ a * (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, X i ω) = (P_seq n :
        Measure ℝ).map (fun x ↦ x + a * (Real.sqrt n)⁻¹ * (n * P[X 0])) := by
      rw [hcoe, AEMeasurable.map_map_of_aemeasurable (measurable_add_const _).aemeasurable (hW_lp
        n).aemeasurable]
      exact Measure.map_congr (ae_of_all _ fun _ ↦
        (by dsimp only [Function.comp_apply, iidCenteredNormSum]; ring))
    simpa [hmap, gaussianReal_map_add_const] using conv_map_add_const (P_seq n : Measure ℝ)
      (gaussianReal 0 v) (a * (Real.sqrt n)⁻¹ * (n * P[X 0])) m
  have hclt := (ProbabilityTheory.tendstoInDistribution_inv_sqrt_mul_sum_sub (P' := gaussianReal 0
    (Var[X 0; P]).toNNReal) (Y := id) ⟨aemeasurable_id, Measure.map_id⟩ h2 hindep
    hident).continuous_comp (g := fun x : ℝ ↦ a * x) (by fun_prop)
  refine ⟨P_seq, hmap_lp, hm1, hv, hsh, ?_⟩
  refine hclt.tendsto.congr' (Eventually.of_forall fun _ ↦ rfl) |>.trans_eq ?_
  congr 1; apply ProbabilityMeasure.toMeasure_injective; simp only
    [Measure.coe_toProbabilityMeasure]
  change (gaussianReal 0 (Var[X 0; P]).toNNReal).map (fun x : ℝ ↦ a * x) = _
  rw [gaussianReal_map_const_mul_toNNReal 0 a (variance_nonneg _ _), mul_zero]

/-- **Brown–Barron Gaussian-smoothed Fisher CLT** (`t ∈ (0, 1)`). -/
theorem tendsto_locationFisherInfo_iid_sum_conv_gaussianReal {Y : ℕ → Ω → ℝ} (hindep : iIndepFun Y
    P) (hident : ∀ i, IdentDistrib (Y i) (Y 0) P P) (h2 : MemLp (Y 0) 2 P) (hvar : 0 < Var[Y 0; P])
    {t : ℝ} (ht : t ∈ Set.Ioo 0 1) (m : ℕ → ℝ) : Tendsto (fun n : ℕ ↦ (locationFisherInfo ((P.map
    (fun ω ↦ Real.sqrt ((1 - t) / n) * ∑ i ∈ Finset.range n, Y i ω)) ∗ gaussianReal (m n) (t * Var[Y
    0; P]).toNNReal)).toReal) atTop (𝓝 (Var[Y 0; P])⁻¹) := by
  have h1t : 0 < 1 - t := sub_pos.mpr ht.2; have hτ : 0 < t * Var[Y 0; P] := mul_pos ht.1 hvar
  obtain ⟨P_seq, _, _, _, hsh, hP_tend⟩ := iidCenteredNormSum_clt_and_shift hindep hident h2
    (Real.sqrt (1 - t))
  have hJ_tend := tendsto_toReal_locationFisherInfo_conv_gaussianReal hP_tend hτ
  have hlim_eq : (locationFisherInfo ((gaussianReal 0 ((Real.sqrt (1 - t)) ^ 2 * Var[Y 0;
      P]).toNNReal : Measure ℝ) ∗ gaussianReal 0 (t * Var[Y 0; P]).toNNReal)).toReal = (Var[Y 0;
      P])⁻¹ := by
    rw [Real.sq_sqrt h1t.le, gaussianReal_conv_gaussianReal, add_zero, ← Real.toNNReal_add (mul_pos
      h1t hvar).le hτ.le, show (1 - t) * Var[Y 0; P] + t * Var[Y 0; P] = Var[Y 0; P] from (by ring),
      locationFisherInfo_gaussianReal, ENNReal.toReal_inv, ENNReal.coe_toReal, Real.coe_toNNReal _
      hvar.le]
  simp only [Measure.coe_toProbabilityMeasure] at hJ_tend; rw [hlim_eq] at hJ_tend
  refine hJ_tend.congr fun n ↦ ?_
  rw [show (fun ω ↦ Real.sqrt ((1 - t) / n) * ∑ i ∈ Finset.range n, Y i ω) = fun ω ↦ Real.sqrt (1 -
    t) * (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, Y i ω from funext fun _ ↦
    (by rw [Real.sqrt_div h1t.le, div_eq_mul_inv]), hsh n (m n), locationFisherInfo_map_add_const]

/-- **Standardized Fisher CLT** (`t ∈ (0, 1)`): `standardizedFisherInfo` tends to `0`. -/
theorem tendsto_standardizedFisherInfo_iid_sum_conv_gaussianReal {Y : ℕ → Ω → ℝ} (hindep : iIndepFun
    Y P) (hident : ∀ i, IdentDistrib (Y i) (Y 0) P P) (h2 : MemLp (Y 0) 2 P) (hvar : 0 < Var[Y 0;
    P]) {t : ℝ} (ht : t ∈ Set.Ioo 0 1) (m : ℕ → ℝ) : Tendsto (fun n : ℕ ↦ (standardizedFisherInfo
    ((P.map (fun ω ↦ Real.sqrt ((1 - t) / n) * ∑ i ∈ Finset.range n, Y i ω)) ∗ gaussianReal (m n) (t
    * Var[Y 0; P]).toNNReal)).toReal) atTop (𝓝 0) := by
  have h1t : 0 < 1 - t := sub_pos.mpr ht.2; have hτ : 0 < t * Var[Y 0; P] := mul_pos ht.1 hvar
  obtain ⟨P_seq, hmap_lp, _, hv_W, hsh, _⟩ := iidCenteredNormSum_clt_and_shift hindep hident h2
    (Real.sqrt (1 - t))
  have hlim0 : Tendsto (fun n : ℕ ↦ Var[Y 0; P] *
      (locationFisherInfo ((P.map (fun ω ↦ Real.sqrt ((1 - t) / n) * ∑ i ∈ Finset.range n, Y i ω)) ∗
        gaussianReal (m n) (t * Var[Y 0; P]).toNNReal)).toReal - 1) atTop (𝓝 0) := by
    simpa [mul_inv_cancel₀ hvar.ne'] using ((tendsto_locationFisherInfo_iid_sum_conv_gaussianReal
      hindep hident h2 hvar ht m).const_mul (Var[Y 0; P])).sub_const 1
  refine hlim0.congr' ?_; filter_upwards [eventually_ge_atTop 1] with n hn; have hscore :=
    hasLocationScore_gaussianSmoothedScore (P_seq n : Measure ℝ) (Real.toNNReal_pos.mpr hτ).ne'
  rw [show (fun ω ↦ Real.sqrt ((1 - t) / n) * ∑ i ∈ Finset.range n, Y i ω) = fun ω ↦ Real.sqrt (1 -
    t) * (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, Y i ω from funext fun _ ↦
    (by rw [Real.sqrt_div h1t.le, div_eq_mul_inv]), hsh n (m n),
    standardizedFisherInfo_map_add_const, locationFisherInfo_map_add_const,
    toReal_standardizedFisherInfo hscore (memLp_id_two_conv_gaussianReal (hmap_lp n) _),
    variance_id_conv (hmap_lp n) (memLp_id_gaussianReal 2), hv_W n hn, Real.sq_sqrt h1t.le,
    variance_id_gaussianReal, Real.coe_toNNReal _ hτ.le, show (1 - t) * Var[Y 0; P] + t * Var[Y 0;
    P] = Var[Y 0; P] from (by ring)]

/-- **Gaussian-smoothed Entropic CLT** (`.toReal` form): `(gaussianKLDiv ...).toReal → 0`. -/
theorem tendsto_gaussianKLDiv_iid_sum_conv_gaussianReal {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (h2 : MemLp (X 0) 2 P) {τ : ℝ} (hτ : 0 < τ) (m : ℕ
    → ℝ) : Tendsto (fun n : ℕ ↦ (gaussianKLDiv ((P.map (fun ω ↦ (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range
    n, X i ω)) ∗ gaussianReal (m n) τ.toNNReal)).toReal) atTop (𝓝 0) := by
  obtain ⟨P_seq, hmap_lp, hm1_W, hv_W, hsh, hP_tend⟩ := iidCenteredNormSum_clt_and_shift hindep
    hident h2 1
  have hm2 : Tendsto (fun n ↦ ∫ x, x ^ 2 ∂(P_seq n : Measure ℝ)) atTop (𝓝 (∫ x, x ^ 2
      ∂((gaussianReal 0 (1 ^ 2 * Var[X 0; P]).toNNReal).toProbabilityMeasure : Measure ℝ))) := by
    simp only [Measure.coe_toProbabilityMeasure]; rw [TauCeti.Probability.integral_sq_gaussianReal,
      zero_pow two_ne_zero, add_zero, one_pow, one_mul, Real.coe_toNNReal _ (variance_nonneg _ _)]
    refine tendsto_const_nhds.congr' ?_; filter_upwards [eventually_ge_atTop 1] with n hn
    have hv_eq := variance_eq_sub (hmap_lp n)
    simp only [id_eq, Pi.pow_apply, hm1_W n, zero_pow two_ne_zero, sub_zero] at hv_eq
    rw [← hv_eq, hv_W n hn, one_pow, one_mul]
  have hkl_tend := tendsto_toReal_gaussianKLDiv_conv_gaussianReal_of_tendsto hP_tend hmap_lp
    (by simpa using memLp_id_gaussianReal 2) (by simp_rw [hm1_W]; simp) hm2 hτ
  simp only [Measure.coe_toProbabilityMeasure, gaussianReal_conv_gaussianReal,
    gaussianKLDiv_gaussianReal, ENNReal.toReal_zero] at hkl_tend
  refine hkl_tend.congr fun n ↦ ?_; rw [show (fun ω ↦ (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, X i ω)
    = fun ω ↦ 1 * (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, X i ω from funext fun _ ↦ (by ring), hsh n
    (m n), gaussianKLDiv_map_add_const]

/-- **Gaussian-smoothed Entropic CLT** (`ℝ≥0∞` form): `gaussianKLDiv ... → 0`. -/
theorem tendsto_gaussianKLDiv_iid_sum_conv_gaussianReal_ennreal {X : ℕ → Ω → ℝ} (hindep : iIndepFun
    X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (h2 : MemLp (X 0) 2 P) {τ : ℝ} (hτ : 0 < τ) (m
    : ℕ → ℝ) : Tendsto (fun n : ℕ ↦ gaussianKLDiv ((P.map (fun ω ↦ (Real.sqrt n)⁻¹ * ∑ i ∈
    Finset.range n, X i ω)) ∗ gaussianReal (m n) τ.toNNReal)) atTop (𝓝 0) := by
  obtain ⟨P_seq, hmap_lp, _, _, hsh, _⟩ := iidCenteredNormSum_clt_and_shift hindep hident h2 1
  have hofReal := (ENNReal.continuous_ofReal.tendsto 0).comp
    (tendsto_gaussianKLDiv_iid_sum_conv_gaussianReal hindep hident h2 hτ m)
  rw [ENNReal.ofReal_zero] at hofReal; refine hofReal.congr fun n ↦ ?_
  dsimp only [Function.comp_apply]; refine ENNReal.ofReal_toReal ?_
  rw [show (fun ω ↦ (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, X i ω) = fun ω ↦ 1 * (Real.sqrt n)⁻¹ * ∑
    i ∈ Finset.range n, X i ω from funext fun _ ↦ (by ring), hsh n (m n),
    gaussianKLDiv_map_add_const]; exact gaussianKLDiv_conv_gaussianReal_ne_top (hmap_lp n) hτ
end IIDCLT
section Witnesses
private lemma symmetricGaussianMixture_eq_bimodalGaussianMixture : symmetricGaussianMixture =
    bimodalGaussianMixture := by
  rw [symmetricGaussianMixture_def, bimodalGaussianMixture_def, ← Measure.coe_nnreal_smul, ←
    Measure.coe_nnreal_smul]; simp [one_div]

private lemma symmetricGaussianMixture_kl_and_std_ne_top : gaussianKLDiv symmetricGaussianMixture ≠
    ⊤ ∧ standardizedFisherInfo symmetricGaussianMixture ≠ ⊤ := by
  obtain ⟨ρ, hρ⟩ := exists_hasLocationScore_bimodalGaussianMixture
  rw [symmetricGaussianMixture_eq_bimodalGaussianMixture, gaussianKLDiv_def]
  exact ⟨hρ.klDiv_gaussianReal_variance_ne_top memLp_id_two_bimodalGaussianMixture,
    standardizedFisherInfo_ne_top_of_hasLocationScore hρ⟩

/-- `symmetricGaussianMixture` has strictly positive real `standardizedFisherInfo`. -/
theorem standardizedFisherInfo_symmetricGaussianMixture_pos : 0 < (standardizedFisherInfo
    symmetricGaussianMixture).toReal := by
  obtain ⟨ρ, hρ⟩ := exists_hasLocationScore_bimodalGaussianMixture
  rw [symmetricGaussianMixture_eq_bimodalGaussianMixture, toReal_standardizedFisherInfo hρ
    memLp_id_two_bimodalGaussianMixture]
  linarith [one_lt_locationFisherInfo_mul_variance_bimodalGaussianMixture]

/-- `symmetricGaussianMixture` has strictly positive real `gaussianKLDiv`. -/
theorem gaussianKLDiv_symmetricGaussianMixture_pos : 0 < (gaussianKLDiv
    symmetricGaussianMixture).toReal := by
  refine ENNReal.toReal_pos ?_ symmetricGaussianMixture_kl_and_std_ne_top.1
  rw [gaussianKLDiv_def, integral_id_symmetricGaussianMixture, variance_id_symmetricGaussianMixture,
    show (2 : ℝ).toNNReal = 2 from (by norm_num), ne_eq, klDiv_eq_zero_iff]
  exact symmetricGaussianMixture_ne_gaussianReal

/-- Separation witness contrasting `gaussianReal 0 1` and `symmetricGaussianMixture`. -/
theorem exists_standardizedFisherInfo_eq_zero_and_pos_lt_top : (∃ P₀ : Measure ℝ,
  IsProbabilityMeasure P₀ ∧ MemLp id 2 P₀ ∧ 0 < Var[id; P₀] ∧ standardizedFisherInfo P₀ = 0 ∧
  gaussianKLDiv P₀ = 0) ∧ (∃ P₁ : Measure ℝ, IsProbabilityMeasure P₁ ∧ MemLp id 2 P₁ ∧ 0 < Var[id;
  P₁] ∧ standardizedFisherInfo P₁ < ⊤ ∧ gaussianKLDiv P₁ < ⊤ ∧ 0 < (standardizedFisherInfo
  P₁).toReal ∧ 0 < (gaussianKLDiv P₁).toReal) := ⟨⟨gaussianReal 0 1, inferInstance,
  memLp_id_gaussianReal 2, (by simp), standardizedFisherInfo_gaussianReal 0 1,
  gaussianKLDiv_gaussianReal 0 1⟩, ⟨symmetricGaussianMixture, inferInstance,
  memLp_id_symmetricGaussianMixture, (by rw [variance_id_symmetricGaussianMixture]; positivity),
  symmetricGaussianMixture_kl_and_std_ne_top.2.lt_top,
  symmetricGaussianMixture_kl_and_std_ne_top.1.lt_top,
  standardizedFisherInfo_symmetricGaussianMixture_pos, gaussianKLDiv_symmetricGaussianMixture_pos⟩⟩
end Witnesses
end InformationTheory
