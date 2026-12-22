module

public import PaperLib.Probability.LevyProcess.InfinitelyDivisible
public import TauCeti.Probability.Distributions.CompoundPoisson.Basic
public import TauCeti.Probability.Distributions.Gamma.Basic

import PaperLib.Probability.LevyProcess.LevyKhintchineDecomp
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Normed.Lp.MeasurableSpace
import TauCeti.Probability.Distributions.Gamma.CharFun

/-!
# Quasi-Infinitely Divisible Probability Measures

Algebraic and Fourier-analytic foundations of quasi-infinitely divisible probability measures under
standard Lean axioms (`IsConvQuasiInfinitelyDivisible`, 1D Euclidean bridges, compound Poisson and
Gamma laws, continuous Bernoulli laws and separation witnesses, and Lévy–Khintchine
second-difference and bounded-step modulus lower bounds).
-/

public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### Core definition and algebraic closure -/

section Basic
variable {E : Type*} [AddCommMonoid E] [MeasurableSpace E]

/-- A measure $\mu$ on $E$ is *quasi-infinitely divisible* if it is a probability measure and
admits infinitely divisible measures $\mu_1, \mu_2$ satisfying $\mu \ast \mu_2 = \mu_1$. -/
def IsConvQuasiInfinitelyDivisible (μ : Measure E) : Prop :=
  IsProbabilityMeasure μ ∧
    ∃ μ₁ μ₂ : Measure E, IsInfinitelyDivisible μ₁ ∧ IsInfinitelyDivisible μ₂ ∧ μ ∗ μ₂ = μ₁

/-- Defining equivalence for `ProbabilityTheory.IsConvQuasiInfinitelyDivisible`. -/
theorem isConvQuasiInfinitelyDivisible_def (μ : Measure E) :
    IsConvQuasiInfinitelyDivisible μ ↔ IsProbabilityMeasure μ ∧
      ∃ μ₁ μ₂ : Measure E, IsInfinitelyDivisible μ₁ ∧ IsInfinitelyDivisible μ₂ ∧ μ ∗ μ₂ = μ₁ := by
  rfl

@[simp, grind =] theorem isConvQuasiInfinitelyDivisible_iff (μ : Measure E) :
    IsConvQuasiInfinitelyDivisible μ ↔ IsProbabilityMeasure μ ∧
      ∃ μ₁ μ₂ : Measure E, IsInfinitelyDivisible μ₁ ∧ IsInfinitelyDivisible μ₂ ∧ μ ∗ μ₂ = μ₁ := by
  rfl

/-- Every quasi-infinitely divisible measure is a probability measure. -/
theorem IsConvQuasiInfinitelyDivisible.isProbabilityMeasure {μ : Measure E}
    (hμ : IsConvQuasiInfinitelyDivisible μ) : IsProbabilityMeasure μ := hμ.1

/-- Infinitely divisible convolution quotient factors of a quasi-infinitely divisible measure. -/
theorem IsConvQuasiInfinitelyDivisible.exists_infinitelyDivisible_conv {μ : Measure E}
    (hμ : IsConvQuasiInfinitelyDivisible μ) :
    ∃ μ₁ μ₂ : Measure E, IsInfinitelyDivisible μ₁ ∧ IsInfinitelyDivisible μ₂ ∧ μ ∗ μ₂ = μ₁ := hμ.2

/-- Every infinitely divisible probability measure is quasi-infinitely divisible. -/
theorem IsInfinitelyDivisible.isConvQuasiInfinitelyDivisible [MeasurableAdd₂ E] {μ : Measure E}
    (hμ : IsInfinitelyDivisible μ) : IsConvQuasiInfinitelyDivisible μ := by
  let := hμ.isProbabilityMeasure
  exact ⟨inferInstance, μ, Measure.dirac 0, hμ, isInfinitelyDivisible_dirac_zero,
    by rw [Measure.conv_comm, Measure.dirac_zero_conv]⟩

/-- The Dirac mass at zero is quasi-infinitely divisible. -/
theorem isQuasiInfinitelyDivisible_dirac_zero [MeasurableAdd₂ E] :
    IsConvQuasiInfinitelyDivisible (Measure.dirac (0 : E)) :=
  isInfinitelyDivisible_dirac_zero.isConvQuasiInfinitelyDivisible

/-- The convolution of two quasi-infinitely divisible measures is quasi-infinitely divisible. -/
theorem IsConvQuasiInfinitelyDivisible.conv [MeasurableAdd₂ E] {μ ν : Measure E}
    (hμ : IsConvQuasiInfinitelyDivisible μ) (hν : IsConvQuasiInfinitelyDivisible ν) :
    IsConvQuasiInfinitelyDivisible (μ ∗ ν) := by
  let := hμ.isProbabilityMeasure; let := hν.isProbabilityMeasure
  obtain ⟨μ₁, μ₂, hμ₁, hμ₂, hμeq⟩ := hμ.exists_infinitelyDivisible_conv
  obtain ⟨ν₁, ν₂, hν₁, hν₂, hνeq⟩ := hν.exists_infinitelyDivisible_conv
  let := hμ₂.isProbabilityMeasure; let := hν₂.isProbabilityMeasure
  refine ⟨inferInstance, μ₁ ∗ ν₁, μ₂ ∗ ν₂, hμ₁.conv hν₁, hμ₂.conv hν₂, ?_⟩
  rw [Measure.conv_assoc, ← Measure.conv_assoc ν μ₂ ν₂, Measure.conv_comm ν μ₂,
    Measure.conv_assoc μ₂ ν ν₂, ← Measure.conv_assoc μ μ₂, hμeq, hνeq]

/-- Measurable additive homomorphisms preserve quasi-infinite divisibility. -/
theorem IsConvQuasiInfinitelyDivisible.map [MeasurableAdd₂ E] {F : Type*} [AddCommMonoid F]
    [MeasurableSpace F] [MeasurableAdd₂ F] {μ : Measure E} (hμ : IsConvQuasiInfinitelyDivisible μ)
    (f : E →+ F) (hf : Measurable f) : IsConvQuasiInfinitelyDivisible (μ.map f) := by
  let := hμ.isProbabilityMeasure
  obtain ⟨μ₁, μ₂, hμ₁, hμ₂, heq⟩ := hμ.exists_infinitelyDivisible_conv
  let := hμ₂.isProbabilityMeasure
  exact ⟨(Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance, μ₁.map f,
    μ₂.map f, hμ₁.map f hf, hμ₂.map f hf, by rw [← Measure.map_conv_addMonoidHom f hf, heq]⟩

/-- Measurable additive equivalences preserve infinite divisibility in both directions. -/
theorem isInfinitelyDivisible_map_addEquiv_iff [MeasurableAdd₂ E] {F : Type*} [AddCommMonoid F]
    [MeasurableSpace F] [MeasurableAdd₂ F] (μ : Measure E) (e : E ≃+ F)
    (he : Measurable e) (hes : Measurable e.symm) :
    IsInfinitelyDivisible (μ.map e) ↔ IsInfinitelyDivisible μ :=
  ⟨fun h ↦ by simpa [Measure.map_map hes he, Function.comp_def] using
    IsInfinitelyDivisible.map h e.symm.toAddMonoidHom hes, fun h ↦ h.map e.toAddMonoidHom he⟩

/-- Measurable additive equivalences preserve quasi-infinite divisibility in both directions. -/
theorem isQuasiInfinitelyDivisible_map_addEquiv_iff [MeasurableAdd₂ E] {F : Type*}
    [AddCommMonoid F] [MeasurableSpace F] [MeasurableAdd₂ F] (μ : Measure E) (e : E ≃+ F)
    (he : Measurable e) (hes : Measurable e.symm) :
    IsConvQuasiInfinitelyDivisible (μ.map e) ↔ IsConvQuasiInfinitelyDivisible μ :=
  ⟨fun h ↦ by simpa [Measure.map_map hes he, Function.comp_def] using
    IsConvQuasiInfinitelyDivisible.map h e.symm.toAddMonoidHom hes,
    fun h ↦ h.map e.toAddMonoidHom he⟩
end Basic
/-- Point masses on a real vector space with measurable addition are infinitely divisible. -/
theorem isInfinitelyDivisible_dirac_of_module {E : Type*} [AddCommMonoid E] [Module ℝ E]
    [MeasurableSpace E] [MeasurableAdd₂ E] (a : E) : IsInfinitelyDivisible (Measure.dirac a) := by
  refine ⟨inferInstance, fun n hn ↦ ⟨Measure.dirac ((n : ℝ)⁻¹ • a), inferInstance, ?_⟩⟩
  rw [Measure.convolutionPower_dirac, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), one_smul]

/-- Point masses on a real vector space with measurable addition are quasi-infinitely divisible. -/
theorem isQuasiInfinitelyDivisible_dirac {E : Type*} [AddCommMonoid E] [Module ℝ E]
    [MeasurableSpace E] [MeasurableAdd₂ E] (a : E) :
    IsConvQuasiInfinitelyDivisible (Measure.dirac a) :=
  (isInfinitelyDivisible_dirac_of_module a).isConvQuasiInfinitelyDivisible

private lemma dirac_conv_eq_map_add (a : ℝ) (ρ : Measure ℝ) [SFinite ρ] :
    Measure.dirac a ∗ ρ = ρ.map (fun x ↦ a + x) :=
  Measure.ext_of_lintegral _ fun _ hf ↦ by
    rw [Measure.lintegral_conv hf, lintegral_dirac' _ (by fun_prop), lintegral_map hf (by fun_prop)]

/-- Real affine maps $x \mapsto a + b x$ preserve infinite divisibility. -/
theorem IsInfinitelyDivisible.affineMap {μ : Measure ℝ} (hμ : IsInfinitelyDivisible μ)
    (a b : ℝ) : IsInfinitelyDivisible (μ.map fun x ↦ a + b * x) := by
  have hmul := hμ.map (LinearMap.mulLeft ℝ b).toAddMonoidHom (show Measurable (b * ·) by fun_prop)
  let := hμ.isProbabilityMeasure; let := hmul.isProbabilityMeasure
  have hmap : Measure.dirac a ∗ μ.map (b * ·) = μ.map (fun x ↦ a + b * x) := by
    rw [dirac_conv_eq_map_add, Measure.map_map (by fun_prop) (by fun_prop)]; rfl
  exact hmap ▸ (isInfinitelyDivisible_dirac_of_module a).conv hmul

/-- Real affine maps $x \mapsto a + b x$ preserve quasi-infinite divisibility. -/
theorem IsConvQuasiInfinitelyDivisible.affineMap {μ : Measure ℝ}
    (hμ : IsConvQuasiInfinitelyDivisible μ) (a b : ℝ) :
    IsConvQuasiInfinitelyDivisible (μ.map fun x ↦ a + b * x) := by
  have hmul := hμ.map (LinearMap.mulLeft ℝ b).toAddMonoidHom (show Measurable (b * ·) by fun_prop)
  let := hμ.isProbabilityMeasure; let := hmul.isProbabilityMeasure
  have hmap : Measure.dirac a ∗ μ.map (b * ·) = μ.map (fun x ↦ a + b * x) := by
    rw [dirac_conv_eq_map_add, Measure.map_map (by fun_prop) (by fun_prop)]; rfl
  exact hmap ▸ (isQuasiInfinitelyDivisible_dirac a).conv hmul

/-! ### One-dimensional Euclidean bridges and nonvanishing characteristic functions -/

private def realToEucOneAddEquiv : ℝ ≃+ EuclideanSpace ℝ (Fin 1) where
  toFun := EuclideanSpace.single (0 : Fin 1); invFun x := x 0; left_inv _ := by simp
  right_inv x := by ext i; fin_cases i; simp
  map_add' _ _ := by ext i; fin_cases i; simp

private lemma charFun_map_single_zero (μ : Measure ℝ) (t : ℝ) :
    charFun (μ.map (EuclideanSpace.single (0 : Fin 1))) (EuclideanSpace.single (0 : Fin 1) t) =
      charFun μ t := by
  have hmeas : Measurable (EuclideanSpace.single (0 : Fin 1) : ℝ → EuclideanSpace ℝ (Fin 1)) :=
    PiLp.measurable_single 0
  rw [charFun_apply, integral_map hmeas.aemeasurable (by fun_prop), charFun_apply_real]
  exact integral_congr_ae (ae_of_all _ fun _ ↦ by simp [EuclideanSpace.inner_single_left, mul_comm])

/-- Equivalence of infinite divisibility between $\mathbb{R}$ and `EuclideanSpace ℝ (Fin 1)`. -/
theorem isInfinitelyDivisible_real_iff_euclideanSpace (μ : Measure ℝ) :
    IsInfinitelyDivisible μ ↔ IsInfinitelyDivisible (μ.map (EuclideanSpace.single (0 : Fin 1))) :=
  (isInfinitelyDivisible_map_addEquiv_iff μ realToEucOneAddEquiv
    (PiLp.measurable_single (p := 2) (0 : Fin 1)) (PiLp.continuous_apply 2 _ 0).measurable).symm

/-- Equivalence of quasi-infinite divisibility between $\mathbb{R}$ and 1D Euclidean space. -/
theorem isQuasiInfinitelyDivisible_real_iff_euclideanSpace (μ : Measure ℝ) :
    IsConvQuasiInfinitelyDivisible μ ↔
      IsConvQuasiInfinitelyDivisible (μ.map (EuclideanSpace.single (0 : Fin 1))) :=
  (isQuasiInfinitelyDivisible_map_addEquiv_iff μ realToEucOneAddEquiv
    (PiLp.measurable_single (p := 2) (0 : Fin 1)) (PiLp.continuous_apply 2 _ 0).measurable).symm

/-- Characteristic functions of quasi-infinitely divisible laws on $\mathbb{R}^d$ never vanish. -/
theorem IsConvQuasiInfinitelyDivisible.charFun_ne_zero {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (hμ : IsConvQuasiInfinitelyDivisible μ)
    (u : EuclideanSpace ℝ (Fin d)) : charFun μ u ≠ 0 := by
  let := hμ.isProbabilityMeasure
  obtain ⟨μ₁, μ₂, hμ₁, hμ₂, heq⟩ := hμ.exists_infinitelyDivisible_conv
  let := hμ₂.isProbabilityMeasure
  exact left_ne_zero_of_mul (b := charFun μ₂ u)
    (by rw [← charFun_conv, heq]; exact hμ₁.charFun_ne_zero u)

/-- Characteristic functions of infinitely divisible measures on $\mathbb{R}$ never vanish. -/
theorem IsInfinitelyDivisible.charFun_real_ne_zero {μ : Measure ℝ}
    (hμ : IsInfinitelyDivisible μ) (t : ℝ) : charFun μ t ≠ 0 :=
  charFun_map_single_zero μ t ▸ ((isInfinitelyDivisible_real_iff_euclideanSpace μ).mp
    hμ).charFun_ne_zero _

/-- Characteristic functions of quasi-infinitely divisible measures on $\mathbb{R}$ never vanish. -/
theorem IsConvQuasiInfinitelyDivisible.charFun_real_ne_zero {μ : Measure ℝ}
    (hμ : IsConvQuasiInfinitelyDivisible μ) (t : ℝ) : charFun μ t ≠ 0 :=
  charFun_map_single_zero μ t ▸ ((isQuasiInfinitelyDivisible_real_iff_euclideanSpace μ).mp
    hμ).charFun_ne_zero _

/-! ### Compound Poisson and Gamma laws -/

/-- Compound Poisson probability measures `compoundPoissonMeasure r ν` are infinitely divisible. -/
theorem isInfinitelyDivisible_compoundPoisson {E : Type*} [AddCommMonoid E]
    [MeasurableSpace E] [MeasurableAdd₂ E] (r : ℝ≥0) (ν : Measure E) [IsProbabilityMeasure ν] :
    IsInfinitelyDivisible (TauCeti.Probability.compoundPoissonMeasure r ν) := by
  refine ⟨inferInstance, fun n hn ↦
    ⟨TauCeti.Probability.compoundPoissonMeasure (r / n) ν, inferInstance, ?_⟩⟩
  have hpow : ∀ k : ℕ, (TauCeti.Probability.compoundPoissonMeasure (r / n) ν).convolutionPower k =
      TauCeti.Probability.compoundPoissonMeasure (k * (r / n)) ν := fun k ↦ by
    induction k with
    | zero => simp [TauCeti.Probability.compoundPoissonMeasure_zero]
    | succ k ih => rw [Measure.convolutionPower_succ, ih,
        TauCeti.Probability.compoundPoissonMeasure_conv_compoundPoissonMeasure,
        Nat.cast_succ, add_mul, one_mul]
  rw [hpow n, mul_div_cancel₀ r (Nat.cast_ne_zero.mpr hn.ne')]

/-- Gamma probability measures `gammaMeasure a r` ($a > 0$, $r > 0$) are infinitely divisible. -/
theorem isInfinitelyDivisible_gammaMeasure {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    IsInfinitelyDivisible (gammaMeasure a r) := by
  let := isProbabilityMeasure_gammaMeasure ha hr
  refine ⟨inferInstance, fun n hn ↦ ?_⟩
  have han : 0 < a / n := div_pos ha (Nat.cast_pos.mpr hn)
  let := isProbabilityMeasure_gammaMeasure han hr
  refine ⟨gammaMeasure (a / n) r, inferInstance, ?_⟩
  have hpow : ∀ k : ℕ, (gammaMeasure (a / n) r).convolutionPower (k + 1) =
      gammaMeasure (((k + 1 : ℕ) : ℝ) * (a / n)) r := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Measure.convolutionPower_succ, ih,
        TauCeti.Probability.gammaMeasure_conv_gammaMeasure (by positivity) han hr]
      congr 1; push_cast; ring
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [hpow m, mul_div_cancel₀ a (Nat.cast_ne_zero.mpr hn.ne')]

/-! ### Continuous Bernoulli distribution and quasi-infinite divisibility -/

/-- Probability density function of the continuous Bernoulli distribution on $[0, 1]$. -/
def continuousBernoulliPDFReal (q x : ℝ) : ℝ :=
  if x ∈ Set.Icc (0 : ℝ) 1 then
    if q = 1 / 2 then 1 else Real.log (q / (1 - q)) / (2 * q - 1) * q ^ x * (1 - q) ^ (1 - x)
  else 0

/-- Defining equation for `ProbabilityTheory.continuousBernoulliPDFReal`. -/
theorem continuousBernoulliPDFReal_def (q x : ℝ) :
    continuousBernoulliPDFReal q x = if x ∈ Set.Icc (0 : ℝ) 1 then
      if q = 1 / 2 then 1 else Real.log (q / (1 - q)) / (2 * q - 1) * q ^ x * (1 - q) ^ (1 - x)
      else 0 := by rfl

/-- Outside $[0, 1]$, `continuousBernoulliPDFReal q` vanishes. -/
theorem continuousBernoulliPDFReal_of_notMem_Icc (q : ℝ) {x : ℝ} (hx : x ∉ Set.Icc (0 : ℝ) 1) :
    continuousBernoulliPDFReal q x = 0 := by simp [continuousBernoulliPDFReal_def, hx]

/-- On $[0, 1]$ at $q = 1/2$, `continuousBernoulliPDFReal (1 / 2) x = 1`. -/
theorem continuousBernoulliPDFReal_half_of_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    continuousBernoulliPDFReal (1 / 2) x = 1 := by
  simp only [continuousBernoulliPDFReal_def, hx, ↓reduceIte]

/-- On $[0, 1]$ for $q \ne 1/2$, `continuousBernoulliPDFReal q x` is the log-odds power density. -/
theorem continuousBernoulliPDFReal_of_mem_Icc_of_ne_half {q x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hne : q ≠ 1 / 2) :
    continuousBernoulliPDFReal q x =
      Real.log (q / (1 - q)) / (2 * q - 1) * q ^ x * (1 - q) ^ (1 - x) := by
  simp only [continuousBernoulliPDFReal_def, hx, hne, ↓reduceIte]

private lemma log_div_one_sub_ne_zero {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) (hne : q ≠ 1 / 2) :
    Real.log (q / (1 - q)) ≠ 0 := fun hlog ↦ by
  have h1q : 0 < 1 - q := sub_pos.mpr hq.2
  have hexp := congrArg Real.exp hlog
  rw [Real.exp_log (div_pos hq.1 h1q), Real.exp_zero, div_eq_one_iff_eq h1q.ne'] at hexp
  exact hne (by linarith)

private lemma continuousBernoulliPDFReal_eq_exp {q x : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    (hne : q ≠ 1 / 2) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    continuousBernoulliPDFReal q x =
      Real.log (q / (1 - q)) / (Real.exp (Real.log (q / (1 - q))) - 1) *
        Real.exp (Real.log (q / (1 - q)) * x) := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq.2
  rw [continuousBernoulliPDFReal_of_mem_Icc_of_ne_half hx hne, Real.rpow_def_of_pos hq.1,
    Real.rpow_def_of_pos h1q, Real.exp_log (div_pos hq.1 h1q), Real.log_div hq.1.ne' h1q.ne']
  have hpow : Real.exp (Real.log q * x) * Real.exp (Real.log (1 - q) * (1 - x)) =
      (1 - q) * Real.exp ((Real.log q - Real.log (1 - q)) * x) := by
    rw [← Real.exp_add, show Real.log q * x + Real.log (1 - q) * (1 - x) =
      Real.log (1 - q) + (Real.log q - Real.log (1 - q)) * x by ring,
      Real.exp_add, Real.exp_log h1q]
  rw [mul_assoc, hpow]; field_simp [h1q.ne', show 2 * q - 1 ≠ 0 from fun h ↦ hne (by linarith)]
  ring

/-- Nonnegativity of the continuous Bernoulli density for $q \in (0, 1)$. -/
theorem continuousBernoulliPDFReal_nonneg {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) (x : ℝ) :
    0 ≤ continuousBernoulliPDFReal q x := by
  by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
  · by_cases hne : q = 1 / 2
    · rw [hne, continuousBernoulliPDFReal_half_of_mem_Icc hx]; exact zero_le_one
    · have h1q : 0 < 1 - q := sub_pos.mpr hq.2
      rw [continuousBernoulliPDFReal_of_mem_Icc_of_ne_half hx hne]
      have hcoef : 0 < Real.log (q / (1 - q)) / (2 * q - 1) := by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact div_pos_of_neg_of_neg
            (Real.log_neg (div_pos hq.1 h1q) ((div_lt_one h1q).mpr (by linarith))) (by linarith)
        · exact div_pos (Real.log_pos ((one_lt_div h1q).mpr (by linarith))) (by linarith)
      exact mul_nonneg (mul_nonneg hcoef.le (Real.rpow_nonneg hq.1.le x))
        (Real.rpow_nonneg h1q.le (1 - x))
  · exact (continuousBernoulliPDFReal_of_notMem_Icc q hx).ge

/-- Measurability of `continuousBernoulliPDFReal q`. -/
@[fun_prop]
theorem measurable_continuousBernoulliPDFReal (q : ℝ) :
    Measurable (continuousBernoulliPDFReal q) := by
  refine Measurable.ite measurableSet_Icc ?_ measurable_const
  by_cases hne : q = 1 / 2 <;> simp only [hne, ↓reduceIte]
  · exact measurable_const
  · fun_prop

/-- The continuous Bernoulli measure on $\mathbb{R}$ with parameter $q$. -/
def continuousBernoulliMeasure (q : ℝ) : Measure ℝ :=
  volume.withDensity fun x ↦ ENNReal.ofReal (continuousBernoulliPDFReal q x)

/-- Defining equation for `ProbabilityTheory.continuousBernoulliMeasure`. -/
theorem continuousBernoulliMeasure_def (q : ℝ) : continuousBernoulliMeasure q =
    volume.withDensity fun x ↦ ENNReal.ofReal (continuousBernoulliPDFReal q x) := by rfl

private lemma continuousBernoulliMeasure_eq_restrict (q : ℝ) :
    continuousBernoulliMeasure q =
      (volume.restrict (Set.Icc (0 : ℝ) 1)).withDensity fun x ↦
        ENNReal.ofReal (continuousBernoulliPDFReal q x) := by
  rw [continuousBernoulliMeasure_def, ← withDensity_indicator measurableSet_Icc]
  congr 1; ext x; by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
  · rw [Set.indicator_of_mem hx]
  · rw [Set.indicator_of_notMem hx, continuousBernoulliPDFReal_of_notMem_Icc _ hx,
      ENNReal.ofReal_zero]

/-- At $q = 1/2$, `continuousBernoulliMeasure (1 / 2)` is `volume.restrict (Set.Icc 0 1)`. -/
theorem continuousBernoulliMeasure_half :
    continuousBernoulliMeasure (1 / 2) = volume.restrict (Set.Icc (0 : ℝ) 1) := by
  rw [continuousBernoulliMeasure_def, ← withDensity_indicator_one measurableSet_Icc]
  congr 1; ext x; by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
  · rw [Set.indicator_of_mem hx, Pi.one_apply, continuousBernoulliPDFReal_half_of_mem_Icc hx,
      ENNReal.ofReal_one]
  · rw [Set.indicator_of_notMem hx, continuousBernoulliPDFReal_of_notMem_Icc _ hx,
      ENNReal.ofReal_zero]

/-- For every $q \in (0, 1)$, `continuousBernoulliMeasure q` is a probability measure. -/
theorem isProbabilityMeasure_continuousBernoulliMeasure {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    IsProbabilityMeasure (continuousBernoulliMeasure q) := by
  constructor; by_cases hne : q = 1 / 2
  · rw [hne, continuousBernoulliMeasure_half, Measure.restrict_apply_univ, Real.volume_Icc]
    norm_num
  · rw [continuousBernoulliMeasure_eq_restrict, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ]
    set lam : ℝ := Real.log (q / (1 - q))
    have hexp_ne : Real.exp lam - 1 ≠ 0 := by
      have h1q : 0 < 1 - q := sub_pos.mpr hq.2; rw [Real.exp_log (div_pos hq.1 h1q)]
      exact fun h ↦ hne (by have := (div_eq_one_iff_eq h1q.ne').mp (sub_eq_zero.mp h); linarith)
    let g : ℝ → ℝ := fun x ↦ lam / (Real.exp lam - 1) * Real.exp (lam * x)
    have hg_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ g x := fun x hx ↦ by
      dsimp only [g, lam]; rw [← continuousBernoulliPDFReal_eq_exp hq hne hx]
      exact continuousBernoulliPDFReal_nonneg hq x
    rw [setLIntegral_congr_fun measurableSet_Icc (g := fun x ↦ ENNReal.ofReal (g x)) fun x hx ↦ by
        dsimp only [g, lam]; rw [continuousBernoulliPDFReal_eq_exp hq hne hx],
      ← ofReal_integral_eq_lintegral_ofReal (Continuous.integrableOn_Icc (by fun_prop))
        (ae_restrict_of_forall_mem measurableSet_Icc hg_nn),
      Measure.restrict_congr_set Ioc_ae_eq_Icc.symm, ← intervalIntegral.integral_of_le zero_le_one]
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun y ↦ (Real.exp lam - 1)⁻¹ * Real.exp (lam * y)) (g x) x := fun x _ ↦
      ((((hasDerivAt_id x).const_mul lam).exp).const_mul (Real.exp lam - 1)⁻¹).congr_deriv
        (by dsimp only [g, id]; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) _ _),
      show (Real.exp lam - 1)⁻¹ * Real.exp (lam * 1) - (Real.exp lam - 1)⁻¹ * Real.exp (lam * 0) =
        1 by rw [mul_one, mul_zero, Real.exp_zero]; field_simp [hexp_ne], ENNReal.ofReal_one]

private lemma integral_cexp_Icc_zero_one {w : ℂ} (hw : w ≠ 0) :
    ∫ x in (0 : ℝ)..1, Complex.exp (w * (x : ℂ)) = (Complex.exp w - 1) / w := by
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun y : ℝ ↦ Complex.exp (w * (y : ℂ)) / w) (Complex.exp (w * (x : ℂ))) x :=
    fun x _ ↦ ((((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul w).cexp).div_const
      w).congr_deriv (by simp [mul_div_cancel_right₀ _ hw])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) _ _)]; simp [sub_div]

private lemma ofReal_add_I_mul_ne_zero {a : ℝ} (ha : a ≠ 0) (t : ℝ) :
    (a : ℂ) + Complex.I * (t : ℂ) ≠ 0 :=
  fun h ↦ ha (by simpa using congrArg Complex.re h)

/-- Characteristic function of `continuousBernoulliMeasure q` for $q \in (0, 1)$, $q \ne 1/2$. -/
theorem charFun_continuousBernoulliMeasure_of_ne_half {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    (hne : q ≠ 1 / 2) (t : ℝ) :
    charFun (continuousBernoulliMeasure q) t =
      (Real.log (q / (1 - q)) : ℂ) / (2 * (q : ℂ) - 1) *
        (((q : ℂ) * Complex.exp (Complex.I * (t : ℂ)) - (1 - (q : ℂ))) /
          ((Real.log (q / (1 - q)) : ℂ) + Complex.I * (t : ℂ))) := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq.2
  set lam : ℝ := Real.log (q / (1 - q))
  have hw_ne := ofReal_add_I_mul_ne_zero (a := lam) (log_div_one_sub_ne_zero hq hne) t
  rw [charFun_apply_real, continuousBernoulliMeasure_eq_restrict,
    integral_withDensity_eq_integral_toReal_smul
      (measurable_continuousBernoulliPDFReal q).ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
    setIntegral_congr_fun measurableSet_Icc
      (g := fun x : ℝ ↦ ((lam / (Real.exp lam - 1) : ℝ) : ℂ) * Complex.exp
        (((lam : ℂ) + Complex.I * (t : ℂ)) * (x : ℂ))) fun x hx ↦ by
        dsimp only [lam]; rw [ENNReal.toReal_ofReal (continuousBernoulliPDFReal_nonneg hq x),
          continuousBernoulliPDFReal_eq_exp hq hne hx, Complex.real_smul, Complex.ofReal_mul,
          mul_assoc, Complex.ofReal_exp, ← Complex.exp_add]
        congr 2; simp; ring,
    Measure.restrict_congr_set Ioc_ae_eq_Icc.symm, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_const_mul, integral_cexp_Icc_zero_one hw_ne]
  have hexp_lam : Real.exp lam = q / (1 - q) := Real.exp_log (div_pos hq.1 h1q)
  have hcexp_lam : Complex.exp (lam : ℂ) = (q : ℂ) / (1 - (q : ℂ)) := by
    rw [← Complex.ofReal_exp, hexp_lam, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one]
  have h1qc : (1 : ℂ) - (q : ℂ) ≠ 0 := by exact_mod_cast h1q.ne'
  have h2qc : 2 * (q : ℂ) - 1 ≠ 0 := by
    exact_mod_cast (fun h0 ↦ hne (by linarith) : 2 * q - 1 ≠ 0)
  rw [Complex.exp_add, hcexp_lam, hexp_lam]
  simp only [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one]
  field_simp [hw_ne, h1qc, h2qc]; ring

private lemma isProbabilityMeasure_sum_dirac {f : ℕ → ℝ} {x : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n)
    (hsum : HasSum f 1) :
    IsProbabilityMeasure (Measure.sum fun n ↦ ENNReal.ofReal (f n) • Measure.dirac (x n)) := by
  constructor; rw [Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
    Pi.one_apply, smul_eq_mul, mul_one, ← ENNReal.ofReal_tsum_of_nonneg hf hsum.summable,
    hsum.tsum_eq, ENNReal.ofReal_one]

private lemma charFun_sum_dirac {f : ℕ → ℝ} {x : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n)
    (hsum : HasSum f 1) (t : ℝ) :
    charFun (Measure.sum fun n ↦ ENNReal.ofReal (f n) • Measure.dirac (x n)) t =
      ∑' n, (f n : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (x n : ℂ)) := by
  let μ := Measure.sum fun n ↦ ENNReal.ofReal (f n) • Measure.dirac (x n)
  let : IsProbabilityMeasure μ := isProbabilityMeasure_sum_dirac hf hsum
  rw [charFun_apply_real, integral_sum_measure (Integrable.of_bound (by fun_prop) 1
    (ae_of_all _ fun _ ↦ by rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]))]
  refine tsum_congr fun n ↦ ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hf n), Complex.real_smul]
  congr 2; ring

private lemma norm_mul_cexp_lt_one {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) (t : ℝ) :
    ‖(r : ℂ) * Complex.exp (Complex.I * (t : ℂ))‖ < 1 := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le, mul_comm Complex.I,
    Complex.norm_exp_ofReal_mul_I, mul_one]; exact hr.2

private def geomRealMeasure (r : ℝ) : Measure ℝ :=
  Measure.sum fun k : ℕ ↦ ENNReal.ofReal ((1 - r) * r ^ k) • Measure.dirac (k : ℝ)

private lemma hasSum_geomReal {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    HasSum (fun k : ℕ ↦ (1 - r) * r ^ k) 1 := by
  simpa [mul_inv_cancel₀ (sub_pos.mpr hr.2).ne'] using
    (hasSum_geometric_of_lt_one hr.1.le hr.2).mul_left (1 - r)

private lemma charFun_geomRealMeasure {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) (t : ℝ) :
    charFun (geomRealMeasure r) t =
      (1 - (r : ℂ)) / (1 - (r : ℂ) * Complex.exp (Complex.I * (t : ℂ))) := by
  set z : ℂ := (r : ℂ) * Complex.exp (Complex.I * (t : ℂ))
  have hz : ‖z‖ < 1 := norm_mul_cexp_lt_one hr t
  rw [geomRealMeasure, charFun_sum_dirac (fun k ↦ mul_nonneg (sub_pos.mpr hr.2).le
    (pow_nonneg hr.1.le k)) (hasSum_geomReal hr) t]
  have hterm : ∀ k : ℕ, (((1 - r) * r ^ k : ℝ) : ℂ) *
      Complex.exp (Complex.I * (t : ℂ) * ((k : ℝ) : ℂ)) = (1 - (r : ℂ)) * z ^ k := fun k ↦ by
    rw [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow, mul_assoc]
    congr 1; rw [mul_pow, ← Complex.exp_natCast_mul]; congr 2; push_cast; ring
  simp_rw [hterm, tsum_mul_left, (hasSum_geometric_of_norm_lt_one hz).tsum_eq, div_eq_mul_inv]

private lemma isInfinitelyDivisible_geomRealMeasure {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    IsInfinitelyDivisible (geomRealMeasure r) := by
  let : IsProbabilityMeasure (geomRealMeasure r) :=
    isProbabilityMeasure_sum_dirac (fun k ↦ mul_nonneg (sub_pos.mpr hr.2).le (pow_nonneg hr.1.le k))
      (hasSum_geomReal hr)
  have h1r : 0 < 1 - r := sub_pos.mpr hr.2
  set c : ℝ := -Real.log (1 - r)
  have hc : 0 < c := neg_pos.mpr (Real.log_neg h1r (by linarith [hr.1]))
  let ν : Measure ℝ := Measure.sum fun n : ℕ ↦
    ENNReal.ofReal ((r ^ (n + 1) / (n + 1 : ℝ)) / c) • Measure.dirac ((n + 1 : ℕ) : ℝ)
  have hsum_ν : HasSum (fun n : ℕ ↦ (r ^ (n + 1) / (n + 1 : ℝ)) / c) 1 := by
    simpa [div_self hc.ne'] using (show HasSum _ c from Real.hasSum_pow_div_log_of_abs_lt_one
      (by rw [abs_of_pos hr.1]; exact hr.2)).div_const c
  let : IsProbabilityMeasure ν := isProbabilityMeasure_sum_dirac
    (fun n ↦ div_nonneg (div_nonneg (pow_nonneg hr.1.le _) (by positivity)) hc.le) hsum_ν
  have heq : geomRealMeasure r = TauCeti.Probability.compoundPoissonMeasure c.toNNReal ν := by
    refine Measure.ext_of_charFun <| funext fun t ↦ ?_
    set z : ℂ := (r : ℂ) * Complex.exp (Complex.I * (t : ℂ))
    have hz : ‖z‖ < 1 := norm_mul_cexp_lt_one hr t
    have h1z : 1 - z ≠ 0 := fun h0 ↦ by have h1 : z = 1 := (sub_eq_zero.mp h0).symm; simp [h1] at hz
    have hc_ne : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
    have hcf_log : charFun ν t = (-Complex.log (1 - z)) / (c : ℂ) := by
      rw [charFun_sum_dirac (fun n ↦ div_nonneg (div_nonneg (pow_nonneg hr.1.le _) (by positivity))
        hc.le) hsum_ν t]
      have hterm : ∀ n : ℕ, (((r ^ (n + 1) / ((n : ℝ) + 1)) / c : ℝ) : ℂ) *
          Complex.exp (Complex.I * (t : ℂ) * (((n + 1 : ℕ) : ℝ) : ℂ)) =
          (c : ℂ)⁻¹ * (z ^ (n + 1) / ((n : ℂ) + 1)) := fun n ↦ by
        have hpow : (r : ℂ) ^ (n + 1) *
            Complex.exp (Complex.I * (t : ℂ) * (((n + 1 : ℕ) : ℝ) : ℂ)) = z ^ (n + 1) := by
          rw [mul_pow, ← Complex.exp_natCast_mul]; congr 2; push_cast; ring
        rw [show (((r ^ (n + 1) / ((n : ℝ) + 1)) / c : ℝ) : ℂ) =
          (c : ℂ)⁻¹ * ((r : ℂ) ^ (n + 1) / ((n : ℂ) + 1)) by push_cast; ring,
          mul_assoc, div_mul_eq_mul_div, hpow]
      simp_rw [hterm, tsum_mul_left, (Complex.hasSum_taylorSeries_neg_log' hz).tsum_eq,
        inv_mul_eq_div]
    rw [charFun_geomRealMeasure hr t, TauCeti.Probability.charFun_compoundPoissonMeasure,
      hcf_log, Real.coe_toNNReal c hc.le,
      show (c : ℂ) * ((-Complex.log (1 - z)) / (c : ℂ) - 1) =
        -Complex.log (1 - z) + ((Real.log (1 - r) : ℝ) : ℂ) by
          have hcc : -(c : ℂ) = ((Real.log (1 - r) : ℝ) : ℂ) := by dsimp only [c]; push_cast; ring
          rw [show (c : ℂ) * ((-Complex.log (1 - z)) / (c : ℂ) - 1) =
            -Complex.log (1 - z) - (c : ℂ) by field_simp [hc_ne], ← hcc]; ring,
      Complex.exp_add, Complex.exp_neg, Complex.exp_log h1z, ← Complex.ofReal_exp,
      Real.exp_log h1r, Complex.ofReal_sub, Complex.ofReal_one, inv_mul_eq_div]
  exact heq ▸ isInfinitelyDivisible_compoundPoisson c.toNNReal ν

private lemma isQuasiInfinitelyDivisible_continuousBernoulliMeasure_of_lt_half {q : ℝ}
    (hq : q ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    IsConvQuasiInfinitelyDivisible (continuousBernoulliMeasure q) := by
  have hq01 : q ∈ Set.Ioo (0 : ℝ) 1 := ⟨hq.1, by linarith [hq.2]⟩
  have h1q : 0 < 1 - q := sub_pos.mpr hq01.2
  let := isProbabilityMeasure_continuousBernoulliMeasure hq01
  set r : ℝ := q / (1 - q)
  have hr : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨div_pos hq.1 h1q, (div_lt_one h1q).mpr (by linarith [hq.2])⟩
  let : IsProbabilityMeasure (geomRealMeasure r) :=
    isProbabilityMeasure_sum_dirac (fun k ↦ mul_nonneg (sub_pos.mpr hr.2).le (pow_nonneg hr.1.le k))
      (hasSum_geomReal hr)
  set μ_rate : ℝ := -Real.log r
  have hμ_rate : 0 < μ_rate := neg_pos.mpr (Real.log_neg hr.1 hr.2)
  let := isProbabilityMeasure_gammaMeasure zero_lt_one hμ_rate
  refine ⟨inferInstance, gammaMeasure 1 μ_rate, geomRealMeasure r,
    isInfinitelyDivisible_gammaMeasure zero_lt_one hμ_rate,
    isInfinitelyDivisible_geomRealMeasure hr, Measure.ext_of_charFun <| funext fun t ↦ ?_⟩
  have hμ_ne : (μ_rate : ℂ) ≠ 0 := by exact_mod_cast hμ_rate.ne'
  rw [charFun_conv, charFun_continuousBernoulliMeasure_of_ne_half hq01 hq.2.ne t,
    charFun_geomRealMeasure hr t, TauCeti.Probability.charFun_gammaMeasure zero_lt_one hμ_rate t,
    Complex.ofReal_one, Complex.cpow_neg_one, one_sub_div hμ_ne, inv_div]
  have hz := norm_mul_cexp_lt_one hr t
  have hz_ne : 1 - (r : ℂ) * Complex.exp (Complex.I * (t : ℂ)) ≠ 0 :=
    fun h0 ↦ by have h1 := (sub_eq_zero.mp h0).symm; simp [h1] at hz
  have hw1 := ofReal_add_I_mul_ne_zero (Real.log_neg hr.1 hr.2).ne t
  have hw2 : -(Real.log r : ℂ) - Complex.I * (t : ℂ) ≠ 0 := fun h0 ↦ hw1 (by linear_combination -h0)
  have h1qc : (1 : ℂ) - (q : ℂ) ≠ 0 := by exact_mod_cast h1q.ne'
  have h2qc : 2 * (q : ℂ) - 1 ≠ 0 := by exact_mod_cast (by linarith [hq.2] : 2 * q - 1 ≠ 0)
  have hrc : (r : ℂ) = (q : ℂ) / (1 - (q : ℂ)) := by dsimp only [r]; simp [Complex.ofReal_div]
  have hμc : (μ_rate : ℂ) = -(Real.log r : ℂ) := by dsimp only [μ_rate]; push_cast; ring
  have hden : 1 - (q : ℂ) - (q : ℂ) * Complex.exp (Complex.I * (t : ℂ)) ≠ 0 := fun h0 ↦ hz_ne (by
    rw [hrc]; field_simp [h1qc]; linear_combination h0)
  simp only [show q / (1 - q) = r from rfl]
  rw [hμc, hrc]; field_simp [hw1, hw2, h1qc, h2qc, hden]; ring

private lemma continuousBernoulliMeasure_eq_map_one_sub {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    (hne : q ≠ 1 / 2) :
    continuousBernoulliMeasure q =
      (continuousBernoulliMeasure (1 - q)).map (fun x ↦ 1 + (-1) * x) := by
  have h1q : 1 - q ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hq.2], by linarith [hq.1]⟩
  have hne' : 1 - q ≠ 1 / 2 := fun h0 ↦ hne (by linarith)
  let := isProbabilityMeasure_continuousBernoulliMeasure hq
  let := isProbabilityMeasure_continuousBernoulliMeasure h1q
  let : IsProbabilityMeasure ((continuousBernoulliMeasure (1 - q)).map (fun x ↦ 1 + (-1) * x)) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  refine Measure.ext_of_charFun <| funext fun t ↦ ?_
  have hmap_cf : charFun ((continuousBernoulliMeasure (1 - q)).map (fun x ↦ 1 + (-1) * x)) t =
      Complex.exp (Complex.I * (t : ℂ)) * charFun (continuousBernoulliMeasure (1 - q)) (-t) := by
    rw [charFun_apply_real, integral_map (by fun_prop) (by fun_prop), charFun_apply_real,
      ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ by
      dsimp only; rw [← Complex.exp_add]; congr 1; push_cast; ring)
  rw [hmap_cf, charFun_continuousBernoulliMeasure_of_ne_half hq hne t,
    charFun_continuousBernoulliMeasure_of_ne_half h1q hne' (-t)]
  set L : ℝ := Real.log (q / (1 - q))
  have hlog : Real.log ((1 - q) / (1 - (1 - q))) = -L := by
    dsimp only [L]; rw [sub_sub_cancel,
      show (1 - q) / q = (q / (1 - q))⁻¹ by field_simp [hq.1.ne', h1q.1.ne'], Real.log_inv]
  have hw1 := ofReal_add_I_mul_ne_zero (a := L) (log_div_one_sub_ne_zero hq hne) t
  have hw2 : -(L : ℂ) - Complex.I * (t : ℂ) ≠ 0 := fun h0 ↦ hw1 (by linear_combination -h0)
  have h2q : 2 * (q : ℂ) - 1 ≠ 0 := by exact_mod_cast (fun h0 ↦ hne (by linarith) : 2 * q - 1 ≠ 0)
  have h2q' : 2 * (1 - (q : ℂ)) - 1 ≠ 0 := by
    exact_mod_cast (fun h0 ↦ hne (by linarith) : 2 * (1 - q) - 1 ≠ 0)
  rw [hlog, Complex.ofReal_neg, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_neg,
    mul_neg Complex.I, Complex.exp_neg, ← sub_eq_add_neg]
  field_simp [hw1, hw2, h2q, h2q', Complex.exp_ne_zero (Complex.I * (t : ℂ))]; ring

/-- **Quasi-infinite divisibility of the continuous Bernoulli distribution**: for every
$q \in (0, 1) \setminus \{1/2\}$, `continuousBernoulliMeasure q` is quasi-infinitely divisible. -/
theorem isQuasiInfinitelyDivisible_continuousBernoulliMeasure {q : ℝ}
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (hne : q ≠ 1 / 2) :
    IsConvQuasiInfinitelyDivisible (continuousBernoulliMeasure q) := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact isQuasiInfinitelyDivisible_continuousBernoulliMeasure_of_lt_half ⟨hq.1, hlt⟩
  · rw [continuousBernoulliMeasure_eq_map_one_sub hq hne]
    exact (isQuasiInfinitelyDivisible_continuousBernoulliMeasure_of_lt_half
      ⟨by linarith [hq.2], by linarith [hgt]⟩).affineMap 1 (-1)

/-- Concrete witness: `continuousBernoulliMeasure (2 / 3)` is quasi-infinitely divisible. -/
theorem isQuasiInfinitelyDivisible_continuousBernoulliMeasure_two_thirds :
    IsConvQuasiInfinitelyDivisible (continuousBernoulliMeasure (2 / 3)) :=
  isQuasiInfinitelyDivisible_continuousBernoulliMeasure (by norm_num) (by norm_num)

/-- At $q = 1/2$, `continuousBernoulliMeasure (1 / 2)` has vanishing `charFun` at $2 \pi$. -/
theorem charFun_continuousBernoulliMeasure_half_two_pi :
    charFun (continuousBernoulliMeasure (1 / 2)) (2 * Real.pi) = 0 := by
  set w : ℂ := (2 * (Real.pi : ℂ)) * Complex.I
  have hw_ne : w ≠ 0 := mul_ne_zero (by exact_mod_cast (mul_pos zero_lt_two Real.pi_pos).ne')
    Complex.I_ne_zero
  rw [charFun_apply_real, continuousBernoulliMeasure_half,
    Measure.restrict_congr_set Ioc_ae_eq_Icc.symm, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_congr fun x _ ↦ show
      Complex.exp (((2 * Real.pi : ℝ) : ℂ) * (x : ℂ) * Complex.I) = Complex.exp (w * (x : ℂ)) by
        congr 1; simp [w]; ring, integral_cexp_Icc_zero_one hw_ne]
  simp [w, Complex.exp_two_pi_mul_I]

/-- The uniform measure `continuousBernoulliMeasure (1 / 2)` is not quasi-infinitely divisible. -/
theorem not_isQuasiInfinitelyDivisible_continuousBernoulliMeasure_half :
    ¬ IsConvQuasiInfinitelyDivisible (continuousBernoulliMeasure (1 / 2)) :=
  fun h ↦ h.charFun_real_ne_zero (2 * Real.pi) charFun_continuousBernoulliMeasure_half_two_pi

/-! ### Lévy–Khintchine modulus inequalities and second-difference bound on `ℝ` -/

private lemma neg_re_levyKhintchineKernel_single (s : ℝ) (z : EuclideanSpace ℝ (Fin 1)) :
    -(levyKhintchineKernel (EuclideanSpace.single (0 : Fin 1) s) z).re =
      1 - Real.cos (z 0 * s) := by
  rw [levyKhintchineKernel_def, show ⟪z, EuclideanSpace.single (0 : Fin 1) s⟫ = z 0 * s by
    simp [EuclideanSpace.inner_single_right, mul_comm]]
  simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, Complex.exp_ofReal_mul_I_re]; ring

private lemma integrable_one_sub_cos_single (T : LevyTriplet 1) (s : ℝ) :
    Integrable (fun z : EuclideanSpace ℝ (Fin 1) ↦ 1 - Real.cos (z 0 * s)) T.levyMeasure :=
  ((Complex.reCLM.integrable_comp
    (integrable_levyKhintchineKernel T.isLevyMeasure (EuclideanSpace.single (0 : Fin 1) s))).neg
      ).congr (ae_of_all _ (neg_re_levyKhintchineKernel_single s))

private lemma cov_zero_zero_nonneg (T : LevyTriplet 1) : 0 ≤ T.cov 0 0 := by
  simpa [dotProduct, Matrix.mulVec] using
    (Matrix.posSemidef_iff_dotProduct_mulVec.mp T.cov_posSemidef).2 (fun _ : Fin 1 ↦ 1)

private lemma log_norm_charFun_eq_levyKhintchine {ρ : Measure ℝ} (hρ : IsInfinitelyDivisible ρ) :
    ∃ T : LevyTriplet 1, ∀ s : ℝ, Real.log ‖charFun ρ s‖ =
      -(1 / 2 : ℝ) * T.cov 0 0 * s ^ 2 - ∫ z, (1 - Real.cos (z 0 * s)) ∂T.levyMeasure := by
  have hρ' := (isInfinitelyDivisible_real_iff_euclideanSpace ρ).mp hρ
  refine ⟨LevyTriplet.ofInfinitelyDivisible hρ', fun s ↦ ?_⟩
  set T := LevyTriplet.ofInfinitelyDivisible hρ'
  set u := EuclideanSpace.single (0 : Fin 1) s
  rw [show charFun ρ s = Complex.exp (levyKhintchineExponent T u) by
      rw [← charFun_map_single_zero ρ s, charFun_eq_exp_ofInfinitelyDivisible hρ' u],
    Complex.norm_exp, Real.log_exp, levyKhintchineExponent_def]
  have hre_int : (∫ z, levyKhintchineKernel u z ∂T.levyMeasure).re =
      -∫ z, (1 - Real.cos (z 0 * s)) ∂T.levyMeasure := by
    rw [← Complex.reCLM_apply,
      ← Complex.reCLM.integral_comp_comm (integrable_levyKhintchineKernel T.isLevyMeasure u),
      ← integral_neg]
    exact integral_congr_ae (ae_of_all _ fun z ↦ by
      simp only [Complex.reCLM_apply, u]; linarith [neg_re_levyKhintchineKernel_single s z])
  have hquad : u.ofLp ⬝ᵥ T.cov.mulVec u.ofLp = T.cov 0 0 * s ^ 2 := by
    simp [u, dotProduct, Matrix.mulVec, EuclideanSpace.single]; ring
  simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_sub]
  rw [hquad, hre_int]; ring

/-- For every infinitely divisible measure $\mu$ on $\mathbb{R}$ and every $t \in \mathbb{R}$,
$\|\widehat{\mu}(t)\|^4 \le \|\widehat{\mu}(2 t)\|$. -/
theorem IsInfinitelyDivisible.pow_four_norm_charFun_le {μ : Measure ℝ}
    (hμ : IsInfinitelyDivisible μ) (t : ℝ) : ‖charFun μ t‖ ^ 4 ≤ ‖charFun μ (2 * t)‖ := by
  obtain ⟨T, hT⟩ := log_norm_charFun_eq_levyKhintchine hμ
  rw [← Real.exp_log (pow_pos (norm_pos_iff.mpr (hμ.charFun_real_ne_zero t)) 4),
    ← Real.exp_log (norm_pos_iff.mpr (hμ.charFun_real_ne_zero (2 * t))), Real.log_pow,
    Real.exp_le_exp, hT t, hT (2 * t)]
  have hint_le : ∫ z, (1 - Real.cos (z 0 * (2 * t))) ∂T.levyMeasure ≤
      4 * ∫ z, (1 - Real.cos (z 0 * t)) ∂T.levyMeasure := by
    rw [← integral_const_mul]
    refine integral_mono (integrable_one_sub_cos_single T (2 * t))
      ((integrable_one_sub_cos_single T t).const_mul 4) fun z ↦ ?_
    have hc : Real.cos (z 0 * (2 * t)) = 2 * Real.cos (z 0 * t) ^ 2 - 1 := by
      rw [show z 0 * (2 * t) = 2 * (z 0 * t) by ring, Real.cos_two_mul]
    nlinarith [Real.cos_le_one (z 0 * t), Real.neg_one_le_cos (z 0 * t)]
  nlinarith [cov_zero_zero_nonneg T, sq_nonneg t]

/-- Strict separation: `continuousBernoulliMeasure (2 / 3)` is not infinitely divisible. -/
theorem not_isInfinitelyDivisible_continuousBernoulliMeasure_two_thirds :
    ¬ IsInfinitelyDivisible (continuousBernoulliMeasure (2 / 3)) := by
  intro h
  have hpow := pow_le_pow_left₀ (by positivity) (h.pow_four_norm_charFun_le Real.pi) 2
  rw [← pow_mul] at hpow
  set lam : ℝ := Real.log 2
  have hlam_gt : (0.69 : ℝ) < lam := by linarith [Real.log_two_gt_d9]
  have hlam_lt : lam < (0.7 : ℝ) := by linarith [Real.log_two_lt_d9]
  have hlam_ne : lam ≠ 0 := by linarith
  have hnorm_add : ∀ s : ℝ, ‖(lam : ℂ) + Complex.I * (s : ℂ)‖ ^ 2 = lam ^ 2 + s ^ 2 := fun s ↦ by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have hlhs : ‖charFun (continuousBernoulliMeasure (2 / 3)) Real.pi‖ ^ 8 =
      6561 * lam ^ 8 / (lam ^ 2 + Real.pi ^ 2) ^ 4 := by
    have hcf : charFun (continuousBernoulliMeasure (2 / 3)) Real.pi =
        (-(3 : ℂ) * (lam : ℂ)) / ((lam : ℂ) + Complex.I * (Real.pi : ℂ)) := by
      rw [charFun_continuousBernoulliMeasure_of_ne_half (by norm_num) (by norm_num) Real.pi,
        show (2 / 3 : ℝ) / (1 - 2 / 3) = 2 by norm_num, show Real.log (2 : ℝ) = lam from rfl,
        mul_comm Complex.I, Complex.exp_pi_mul_I]
      push_cast; field_simp [ofReal_add_I_mul_ne_zero hlam_ne Real.pi]; ring
    have hsq : ‖charFun (continuousBernoulliMeasure (2 / 3)) Real.pi‖ ^ 2 =
        9 * lam ^ 2 / (lam ^ 2 + Real.pi ^ 2) := by
      rw [hcf, norm_div, div_pow, hnorm_add, norm_mul, norm_neg, Complex.norm_ofNat,
        Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]; norm_num
    rw [show ‖charFun (continuousBernoulliMeasure (2 / 3)) Real.pi‖ ^ 8 =
      (‖charFun (continuousBernoulliMeasure (2 / 3)) Real.pi‖ ^ 2) ^ 4 by ring, hsq, div_pow]; ring
  have hrhs : ‖charFun (continuousBernoulliMeasure (2 / 3)) (2 * Real.pi)‖ ^ 2 =
      lam ^ 2 / (lam ^ 2 + 4 * Real.pi ^ 2) := by
    have hexp : Complex.exp (Complex.I * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      rw [show Complex.I * ((2 * Real.pi : ℝ) : ℂ) = 2 * (Real.pi : ℂ) * Complex.I by
        push_cast; ring, Complex.exp_two_pi_mul_I]
    have hcf : charFun (continuousBernoulliMeasure (2 / 3)) (2 * Real.pi) =
        (lam : ℂ) / ((lam : ℂ) + Complex.I * ((2 * Real.pi : ℝ) : ℂ)) := by
      rw [charFun_continuousBernoulliMeasure_of_ne_half (by norm_num) (by norm_num) (2 * Real.pi),
        show (2 / 3 : ℝ) / (1 - 2 / 3) = 2 by norm_num, show Real.log (2 : ℝ) = lam from rfl, hexp,
        show ((2 / 3 : ℝ) : ℂ) = 2 / 3 by push_cast; rfl]
      field_simp [ofReal_add_I_mul_ne_zero hlam_ne (2 * Real.pi)]; ring
    rw [hcf, norm_div, div_pow, hnorm_add, Complex.norm_real, Real.norm_eq_abs, sq_abs]; ring
  rw [hlhs, hrhs, div_le_div_iff₀ (by positivity) (by positivity)] at hpow
  have hcancel : 6561 * lam ^ 6 * (lam ^ 2 + 4 * Real.pi ^ 2) ≤ (lam ^ 2 + Real.pi ^ 2) ^ 4 :=
    le_of_mul_le_mul_left (by linear_combination hpow :
      lam ^ 2 * (6561 * lam ^ 6 * (lam ^ 2 + 4 * Real.pi ^ 2)) ≤
        lam ^ 2 * (lam ^ 2 + Real.pi ^ 2) ^ 4) (by positivity : 0 < lam ^ 2)
  have hlow : (20000 : ℝ) < 6561 * lam ^ 6 * (lam ^ 2 + 4 * Real.pi ^ 2) := by
    have h1 : (0.69 : ℝ) ^ 6 ≤ lam ^ 6 := pow_le_pow_left₀ (by norm_num) hlam_gt.le 6
    have h2 : 4 * (3.14 : ℝ) ^ 2 ≤ lam ^ 2 + 4 * Real.pi ^ 2 := by
      have := pow_le_pow_left₀ (by norm_num) Real.pi_gt_d2.le 2; nlinarith [sq_nonneg lam]
    exact lt_of_lt_of_le (by norm_num : _ < 6561 * (0.69 : ℝ) ^ 6 * (4 * 3.14 ^ 2)) (by gcongr)
  have hhigh : (lam ^ 2 + Real.pi ^ 2) ^ 4 < (15000 : ℝ) :=
    lt_of_le_of_lt (pow_le_pow_left₀ (by positivity) (add_le_add
      (pow_le_pow_left₀ (by linarith) hlam_lt.le 2)
      (pow_le_pow_left₀ (by linarith [Real.pi_gt_d2]) Real.pi_lt_d2.le 2)) 4) (by norm_num)
  linarith

private lemma exists_bound_infDiv_second_diff {ρ : Measure ℝ} (hρ : IsInfinitelyDivisible ρ)
    (t₀ : ℝ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ τ : ℝ,
      |2 * Real.log ‖charFun ρ τ‖ - Real.log ‖charFun ρ (τ + t₀)‖ -
        Real.log ‖charFun ρ (τ - t₀)‖| ≤ M := by
  obtain ⟨T, hT⟩ := log_norm_charFun_eq_levyKhintchine hρ
  have hcov := cov_zero_zero_nonneg T; have hint_t0 := integrable_one_sub_cos_single T t₀
  set M : ℝ := T.cov 0 0 * t₀ ^ 2 + 2 * ∫ z, (1 - Real.cos (z 0 * t₀)) ∂T.levyMeasure
  refine ⟨M, add_nonneg (by positivity) (mul_nonneg zero_le_two
    (integral_nonneg fun _ ↦ sub_nonneg.mpr (Real.cos_le_one _))), fun τ ↦ ?_⟩
  have h1 := integrable_one_sub_cos_single T τ
  have h2 := integrable_one_sub_cos_single T (τ + t₀)
  have h3 := integrable_one_sub_cos_single T (τ - t₀)
  have hident : 2 * Real.log ‖charFun ρ τ‖ - Real.log ‖charFun ρ (τ + t₀)‖ -
      Real.log ‖charFun ρ (τ - t₀)‖ = T.cov 0 0 * t₀ ^ 2 +
        ∫ z, (2 * Real.cos (z 0 * τ) * (1 - Real.cos (z 0 * t₀))) ∂T.levyMeasure := by
    rw [hT τ, hT (τ + t₀), hT (τ - t₀)]
    have hint_comb : ∫ z, (2 * Real.cos (z 0 * τ) * (1 - Real.cos (z 0 * t₀))) ∂T.levyMeasure =
        (-2 : ℝ) * (∫ z, (1 - Real.cos (z 0 * τ)) ∂T.levyMeasure) +
          (∫ z, (1 - Real.cos (z 0 * (τ + t₀))) ∂T.levyMeasure) +
          (∫ z, (1 - Real.cos (z 0 * (τ - t₀))) ∂T.levyMeasure) := by
      have heq (z : EuclideanSpace ℝ (Fin 1)) : 2 * Real.cos (z 0 * τ) * (1 - Real.cos (z 0 * t₀)) =
          ((-2 : ℝ) * (1 - Real.cos (z 0 * τ)) + (1 - Real.cos (z 0 * (τ + t₀)))) +
            (1 - Real.cos (z 0 * (τ - t₀))) := by
        rw [mul_add (z 0), mul_sub (z 0), Real.cos_add, Real.cos_sub]; ring
      have h12 : Integrable (fun z : EuclideanSpace ℝ (Fin 1) ↦
          (-2 : ℝ) * (1 - Real.cos (z 0 * τ)) + (1 - Real.cos (z 0 * (τ + t₀)))) T.levyMeasure :=
        (h1.const_mul (-2)).add h2
      simp_rw [heq]
      rw [integral_add h12 h3, integral_add (h1.const_mul (-2)) h2, integral_const_mul]
    linear_combination -hint_comb
  have hdom (z : EuclideanSpace ℝ (Fin 1)) :
      |2 * Real.cos (z 0 * τ) * (1 - Real.cos (z 0 * t₀))| ≤ 2 * (1 - Real.cos (z 0 * t₀)) := by
    have hcs := sub_nonneg.mpr (Real.cos_le_one (z 0 * t₀))
    rw [abs_mul, abs_mul, abs_of_nonneg zero_le_two, abs_of_nonneg hcs]
    nlinarith [Real.abs_cos_le_one (z 0 * τ)]
  have hint_abs : Integrable
      (fun z : EuclideanSpace ℝ (Fin 1) ↦ |2 * Real.cos (z 0 * τ) * (1 - Real.cos (z 0 * t₀))|)
      T.levyMeasure := (hint_t0.const_mul 2).mono' (by fun_prop)
    (ae_of_all _ fun z ↦ by rw [Real.norm_eq_abs, abs_abs]; exact hdom z)
  rw [hident]
  refine ((abs_add_le _ _).trans ?_).trans ((add_le_add le_rfl
    (integral_mono hint_abs (hint_t0.const_mul 2) hdom)).trans (by rw [integral_const_mul]))
  rw [abs_of_nonneg (by positivity)]; exact add_le_add le_rfl abs_integral_le_integral_abs

/-- **Lévy–Khintchine second-difference bound for quasi-infinitely divisible laws on $\mathbb{R}$**:
for every quasi-infinitely divisible measure $\mu$ on $\mathbb{R}$ and step $t_0 \in \mathbb{R}$,
$2 \log|\widehat{\mu}(\tau)| - \log|\widehat{\mu}(\tau + t_0)| - \log|\widehat{\mu}(\tau - t_0)|$
is uniformly bounded over $\tau \in \mathbb{R}$. -/
theorem IsConvQuasiInfinitelyDivisible.exists_bound_two_mul_log_norm_charFun_sub
    {μ : Measure ℝ} (hμ : IsConvQuasiInfinitelyDivisible μ) (t₀ : ℝ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ τ : ℝ,
      |2 * Real.log ‖charFun μ τ‖ - Real.log ‖charFun μ (τ + t₀)‖ -
        Real.log ‖charFun μ (τ - t₀)‖| ≤ M := by
  let := hμ.isProbabilityMeasure
  obtain ⟨μ₁, μ₂, hμ₁, hμ₂, heq⟩ := hμ.exists_infinitelyDivisible_conv
  let := hμ₂.isProbabilityMeasure
  obtain ⟨M₁, hM₁_nn, hM₁⟩ := exists_bound_infDiv_second_diff hμ₁ t₀
  obtain ⟨M₂, hM₂_nn, hM₂⟩ := exists_bound_infDiv_second_diff hμ₂ t₀
  have hl (s : ℝ) : Real.log ‖charFun μ s‖ = Real.log ‖charFun μ₁ s‖ - Real.log ‖charFun μ₂ s‖ := by
    rw [show ‖charFun μ₁ s‖ = ‖charFun μ s‖ * ‖charFun μ₂ s‖ by rw [← heq, charFun_conv, norm_mul],
      Real.log_mul (norm_pos_iff.mpr (hμ.charFun_real_ne_zero s)).ne'
        (norm_pos_iff.mpr (hμ₂.charFun_real_ne_zero s)).ne']; ring
  have hsub (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) :
      |2 * (a₁ - b₁) - (a₂ - b₂) - (a₃ - b₃)| ≤ |2 * a₁ - a₂ - a₃| + |2 * b₁ - b₂ - b₃| := by
    convert abs_sub (2 * a₁ - a₂ - a₃) (2 * b₁ - b₂ - b₃) using 2; ring
  refine ⟨M₁ + M₂, add_nonneg hM₁_nn hM₂_nn, fun τ ↦ ?_⟩
  rw [hl τ, hl (τ + t₀), hl (τ - t₀)]; exact (hsub _ _ _ _ _ _).trans (add_le_add (hM₁ τ) (hM₂ τ))

private lemma one_sub_cos_mul_le_min {L : ℝ} (hL : 0 ≤ L) {a : ℝ} (ha : |a| ≤ L)
    (z : EuclideanSpace ℝ (Fin 1)) :
    1 - Real.cos (z 0 * a) ≤ (2 + L ^ 2) * min (1 : ℝ) (‖z‖ ^ 2) := by
  have hz_sq : (z 0) ^ 2 = ‖z‖ ^ 2 := by simp [EuclideanSpace.norm_sq_eq]
  by_cases hz : ‖z‖ ≤ 1
  · rw [min_eq_right (by nlinarith [norm_nonneg z]), ← hz_sq]
    have hcos : 1 - Real.cos (z 0 * a) ≤ (z 0 * a) ^ 2 / 2 := by
      have h1 := Real.cos_two_mul' (z 0 * a / 2)
      rw [show 2 * (z 0 * a / 2) = z 0 * a by ring] at h1
      have h2 := pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_abs (x := z 0 * a / 2)) 2
      rw [sq_abs, sq_abs] at h2
      nlinarith [Real.sin_sq_add_cos_sq (z 0 * a / 2)]
    have ha_sq : a ^ 2 ≤ L ^ 2 := sq_le_sq.mpr (by rwa [abs_of_nonneg hL])
    have hmul : (z 0) ^ 2 * a ^ 2 ≤ (z 0) ^ 2 * L ^ 2 :=
      mul_le_mul_of_nonneg_left ha_sq (sq_nonneg _)
    nlinarith [sq_nonneg (z 0)]
  · rw [min_eq_left (by nlinarith [not_le.mp hz]), mul_one]
    nlinarith [Real.neg_one_le_cos (z 0 * a), sq_nonneg L]

private lemma exists_bound_infDiv_second_diff_on_Icc {ρ : Measure ℝ} (hρ : IsInfinitelyDivisible ρ)
    {L : ℝ} (hL : 0 ≤ L) : ∃ M : ℝ, 0 ≤ M ∧ ∀ τ a : ℝ, |a| ≤ L →
      |2 * Real.log ‖charFun ρ τ‖ - Real.log ‖charFun ρ (τ + a)‖ -
        Real.log ‖charFun ρ (τ - a)‖| ≤ M := by
  obtain ⟨T, hT⟩ := log_norm_charFun_eq_levyKhintchine hρ
  have hcov := cov_zero_zero_nonneg T
  have hint_min := T.isLevyMeasure.integrable_min_one_norm_sq
  set M : ℝ := T.cov 0 0 * L ^ 2 + 2 * (2 + L ^ 2) * ∫ z, min (1 : ℝ) (‖z‖ ^ 2) ∂T.levyMeasure
  refine ⟨M, add_nonneg (by positivity) (mul_nonneg (by positivity)
    (integral_nonneg fun _ ↦ le_min zero_le_one (sq_nonneg _))), fun τ a ha ↦ ?_⟩
  have h1 := integrable_one_sub_cos_single T τ
  have h2 := integrable_one_sub_cos_single T (τ + a)
  have h3 := integrable_one_sub_cos_single T (τ - a)
  have hident : 2 * Real.log ‖charFun ρ τ‖ - Real.log ‖charFun ρ (τ + a)‖ -
      Real.log ‖charFun ρ (τ - a)‖ = T.cov 0 0 * a ^ 2 +
        ∫ z, (2 * Real.cos (z 0 * τ) * (1 - Real.cos (z 0 * a))) ∂T.levyMeasure := by
    rw [hT τ, hT (τ + a), hT (τ - a)]
    have hint_comb : ∫ z, (2 * Real.cos (z 0 * τ) * (1 - Real.cos (z 0 * a))) ∂T.levyMeasure =
        (-2 : ℝ) * (∫ z, (1 - Real.cos (z 0 * τ)) ∂T.levyMeasure) +
          (∫ z, (1 - Real.cos (z 0 * (τ + a))) ∂T.levyMeasure) +
          (∫ z, (1 - Real.cos (z 0 * (τ - a))) ∂T.levyMeasure) := by
      have heq (z : EuclideanSpace ℝ (Fin 1)) :
          2 * Real.cos (z 0 * τ) * (1 - Real.cos (z 0 * a)) =
            ((-2 : ℝ) * (1 - Real.cos (z 0 * τ)) + (1 - Real.cos (z 0 * (τ + a)))) +
              (1 - Real.cos (z 0 * (τ - a))) := by
        rw [mul_add (z 0), mul_sub (z 0), Real.cos_add, Real.cos_sub]; ring
      have h12 : Integrable (fun z : EuclideanSpace ℝ (Fin 1) ↦
          (-2 : ℝ) * (1 - Real.cos (z 0 * τ)) + (1 - Real.cos (z 0 * (τ + a)))) T.levyMeasure :=
        (h1.const_mul (-2)).add h2
      simp_rw [heq]
      rw [integral_add h12 h3, integral_add (h1.const_mul (-2)) h2, integral_const_mul]
    linear_combination -hint_comb
  have hdom (z : EuclideanSpace ℝ (Fin 1)) :
      |2 * Real.cos (z 0 * τ) * (1 - Real.cos (z 0 * a))| ≤
        2 * ((2 + L ^ 2) * min (1 : ℝ) (‖z‖ ^ 2)) := by
    have hcs := sub_nonneg.mpr (Real.cos_le_one (z 0 * a))
    rw [abs_mul, abs_mul, abs_of_nonneg zero_le_two, abs_of_nonneg hcs]
    have hle1 : 2 * |Real.cos (z 0 * τ)| * (1 - Real.cos (z 0 * a)) ≤
        2 * (1 - Real.cos (z 0 * a)) := by nlinarith [Real.abs_cos_le_one (z 0 * τ)]
    exact hle1.trans (mul_le_mul_of_nonneg_left (one_sub_cos_mul_le_min hL ha z) zero_le_two)
  have hint_abs : Integrable
      (fun z : EuclideanSpace ℝ (Fin 1) ↦ |2 * Real.cos (z 0 * τ) * (1 - Real.cos (z 0 * a))|)
      T.levyMeasure := (hint_min.const_mul (2 * (2 + L ^ 2))).mono' (by fun_prop)
    (ae_of_all _ fun z ↦ by
      rw [Real.norm_eq_abs, abs_abs]; exact (hdom z).trans_eq (mul_assoc _ _ _).symm)
  have ha_sq : a ^ 2 ≤ L ^ 2 := sq_le_sq.mpr (by rwa [abs_of_nonneg hL])
  have hcov_le : T.cov 0 0 * a ^ 2 ≤ T.cov 0 0 * L ^ 2 :=
    mul_le_mul_of_nonneg_left ha_sq hcov
  rw [hident]
  calc |T.cov 0 0 * a ^ 2 +
          ∫ z, (2 * Real.cos (z 0 * τ) * (1 - Real.cos (z 0 * a))) ∂T.levyMeasure|
      ≤ |T.cov 0 0 * a ^ 2| +
          |∫ z, (2 * Real.cos (z 0 * τ) * (1 - Real.cos (z 0 * a))) ∂T.levyMeasure| :=
        abs_add_le _ _
    _ ≤ T.cov 0 0 * L ^ 2 +
          ∫ z, |2 * Real.cos (z 0 * τ) * (1 - Real.cos (z 0 * a))| ∂T.levyMeasure := by
        rw [abs_of_nonneg (by positivity)]
        exact add_le_add hcov_le abs_integral_le_integral_abs
    _ ≤ T.cov 0 0 * L ^ 2 +
          ∫ z, (2 * (2 + L ^ 2)) * min (1 : ℝ) (‖z‖ ^ 2) ∂T.levyMeasure := by
        refine add_le_add le_rfl (integral_mono hint_abs (hint_min.const_mul _) fun z ↦ ?_)
        simpa only [mul_assoc] using hdom z
    _ = M := by rw [integral_const_mul]

/-- **Bounded-step modulus lower bound for quasi-infinitely divisible laws on $\mathbb{R}$**:
for every quasi-infinitely divisible measure $\mu$ on $\mathbb{R}$ and bound $L \ge 0$, there
exists $\kappa > 0$ such that $\kappa \|\widehat{\mu}(\tau + a)\|^2 \le \|\widehat{\mu}(\tau)\|$
for all $\tau \in \mathbb{R}$ and all $a \in [-L, L]$. -/
theorem IsConvQuasiInfinitelyDivisible.exists_pos_mul_sq_norm_charFun_le
    {μ : Measure ℝ} (hμ : IsConvQuasiInfinitelyDivisible μ) {L : ℝ} (hL : 0 ≤ L) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ τ a : ℝ, |a| ≤ L →
      κ * ‖charFun μ (τ + a)‖ ^ 2 ≤ ‖charFun μ τ‖ := by
  let := hμ.isProbabilityMeasure
  obtain ⟨μ₁, μ₂, hμ₁, hμ₂, heq⟩ := hμ.exists_infinitelyDivisible_conv
  let := hμ₂.isProbabilityMeasure
  obtain ⟨M₁, hM₁_nn, hM₁⟩ := exists_bound_infDiv_second_diff_on_Icc hμ₁ hL
  obtain ⟨M₂, hM₂_nn, hM₂⟩ := exists_bound_infDiv_second_diff_on_Icc hμ₂ hL
  have hl (s : ℝ) : Real.log ‖charFun μ s‖ = Real.log ‖charFun μ₁ s‖ - Real.log ‖charFun μ₂ s‖ := by
    rw [show ‖charFun μ₁ s‖ = ‖charFun μ s‖ * ‖charFun μ₂ s‖ by rw [← heq, charFun_conv, norm_mul],
      Real.log_mul (norm_pos_iff.mpr (hμ.charFun_real_ne_zero s)).ne'
        (norm_pos_iff.mpr (hμ₂.charFun_real_ne_zero s)).ne']; ring
  have hsub (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) :
      |2 * (a₁ - b₁) - (a₂ - b₂) - (a₃ - b₃)| ≤ |2 * a₁ - a₂ - a₃| + |2 * b₁ - b₂ - b₃| := by
    convert abs_sub (2 * a₁ - a₂ - a₃) (2 * b₁ - b₂ - b₃) using 2; ring
  let M : ℝ := M₁ + M₂
  refine ⟨Real.exp (-M), Real.exp_pos _, fun τ a ha ↦ ?_⟩
  have hdiff : |2 * Real.log ‖charFun μ (τ + a)‖ - Real.log ‖charFun μ (τ + a + a)‖ -
      Real.log ‖charFun μ (τ + a - a)‖| ≤ M := by
    rw [hl (τ + a), hl (τ + a + a), hl (τ + a - a)]
    exact (hsub _ _ _ _ _ _).trans (add_le_add (hM₁ (τ + a) a ha) (hM₂ (τ + a) a ha))
  rw [add_sub_cancel_right] at hdiff
  have hle_M : 2 * Real.log ‖charFun μ (τ + a)‖ - Real.log ‖charFun μ (τ + a + a)‖ -
      Real.log ‖charFun μ τ‖ ≤ M := (le_abs_self _).trans hdiff
  have hlog_nonpos : Real.log ‖charFun μ (τ + a + a)‖ ≤ 0 :=
    Real.log_nonpos (norm_nonneg _) (norm_charFun_le_one _)
  have hlog_ge : -M + 2 * Real.log ‖charFun μ (τ + a)‖ ≤ Real.log ‖charFun μ τ‖ := by linarith
  have hpos_ta : 0 < ‖charFun μ (τ + a)‖ := norm_pos_iff.mpr (hμ.charFun_real_ne_zero (τ + a))
  have hpos_t : 0 < ‖charFun μ τ‖ := norm_pos_iff.mpr (hμ.charFun_real_ne_zero τ)
  have hexp := Real.exp_le_exp.mpr hlog_ge
  rwa [Real.exp_add, show (2 : ℝ) * Real.log ‖charFun μ (τ + a)‖ =
      Real.log (‖charFun μ (τ + a)‖ ^ 2) by rw [Real.log_pow]; push_cast; rfl,
    Real.exp_log (pow_pos hpos_ta 2), Real.exp_log hpos_t] at hexp

end ProbabilityTheory
