module

public import PaperLib.Probability.Diffusion.OverdampedLangevin
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Probability.Kernel.Composition.Comp

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.MapComap
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.Probability.Kernel.MeasurableIntegral
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Pi
import TauCeti.Probability.Kernel.Composition.Power

/-!
# Euler--Maruyama Discretization and ULA Kernel Bounds

This module develops the discrete-time Unadjusted Langevin Algorithm (ULA) and Euler--Maruyama
approximations for overdamped Langevin diffusions on $\mathbb{R}^d$ under standard Lean axioms:

1. **ULA Gaussian proposal kernel and explicit Lebesgue transition density**
   (`ProbabilityTheory.ulaGaussianNoise`, `ProbabilityTheory.ulaDensity`,
   `ProbabilityTheory.eulerMaruyamaUlaKernel`, `ProbabilityTheory.eulerMaruyamaUlaKernel_apply`,
   `ProbabilityTheory.eulerMaruyamaUlaKernel_eq_withDensity`).
2. **Euler--Maruyama grid discretization and strong $L^2$ convergence**
   (`ProbabilityTheory.emGridTime`, `ProbabilityTheory.emState`,
   `ProbabilityTheory.map_emState_euclideanWienerMeasure`,
   `ProbabilityTheory.integral_norm_emState_sub_overdampedLangevinStep_sq_le`): exact law
   identification $(P_{\mathrm{ULA}, 1/N})^k(x_0, \cdot)$ on `euclideanWienerMeasure d` and
   $O(1/N)$ strong $L^2$ convergence to `overdampedLangevinStep`.

## References

* Austin Brown, Jeffrey S. Rosenthal, *Weak convergence of adaptive Markov chain Monte Carlo*,
  arXiv:2406.00820 (2024) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Filter Set Real
open scoped NNReal ENNReal Topology InnerProductSpace ProbabilityTheory

namespace ProbabilityTheory

section SharedHelpers

private lemma integral_comp_mp {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {μ : Measure Ω} {ν : Measure β} {φ : Ω → β} (hφ : MeasurePreserving φ μ ν)
    {g : β → ℝ} (hg : AEStronglyMeasurable g ν) : (∫ ω, g (φ ω) ∂μ) = ∫ y, g y ∂ν := by
  rw [← hφ.map_eq] at hg ⊢; exact (integral_map hφ.measurable.aemeasurable hg).symm

private lemma sq_intervalIntegral_shift_le {g : ℝ → ℝ} (hg : Continuous g) {a b : ℝ}
    (hab : a ≤ b) : (∫ r in a..b, g r) ^ 2 ≤ (b - a) * ∫ r in a..b, (g r) ^ 2 := by
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
    (μ := volume.restrict (Ioc a b)) (memLp_const (1 : ℝ))
    ((memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mpr ((hg.pow 2).integrableOn_Ioc))
  have hvol : (volume.restrict (Ioc a b)).real Set.univ = b - a := by
    rw [Measure.real_def, Measure.restrict_apply .univ, univ_inter, Real.volume_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
  simp only [one_mul, one_pow, integral_const, smul_eq_mul, mul_one, hvol] at hcs
  rwa [← intervalIntegral.integral_of_le hab, ← intervalIntegral.integral_of_le hab] at hcs

private lemma wiener_fubini_intervalIntegral_eq {d : ℕ}
    (F : (Fin d → C(unitInterval, ℝ)) → ℝ → ℝ) {a b C : ℝ} (hab : a ≤ b)
    (hcont : Continuous (Function.uncurry F)) (hnonneg : ∀ w s, 0 ≤ F w s)
    (hinner : ∀ s ∈ Ioc a b, Integrable (fun w ↦ F w s) (euclideanWienerMeasure d) ∧
      (∫ w, F w s ∂euclideanWienerMeasure d) ≤ C) :
    Integrable (fun w ↦ ∫ s in a..b, F w s) (euclideanWienerMeasure d) ∧
    (∫ w, (∫ s in a..b, F w s) ∂euclideanWienerMeasure d) ≤ C * (b - a) := by
  have hmeas : AEStronglyMeasurable (Function.uncurry F)
      ((euclideanWienerMeasure d).prod (volume.restrict (Ioc a b))) := hcont.aestronglyMeasurable
  have hprod : Integrable (Function.uncurry F)
      ((euclideanWienerMeasure d).prod (volume.restrict (Ioc a b))) := by
    refine ⟨hmeas, hasFiniteIntegral_iff_eNorm.mpr ?_⟩
    rw [MeasureTheory.lintegral_prod_symm _ hmeas.eNorm]
    calc ∫⁻ s in Ioc a b, ∫⁻ w, ‖F w s‖ₑ ∂euclideanWienerMeasure d
        ≤ ∫⁻ _ in Ioc a b, ENNReal.ofReal C := setLIntegral_mono' measurableSet_Ioc fun s hs ↦ by
          rw [show (fun w ↦ ‖F w s‖ₑ) = fun w ↦ ENNReal.ofReal (F w s) from
              funext fun _ ↦ Real.eNorm_eq_ofReal (hnonneg _ s),
            ← ofReal_integral_eq_lintegral_ofReal (hinner s hs).1
              (Filter.Eventually.of_forall fun _ ↦ hnonneg _ s)]
          exact ENNReal.ofReal_le_ofReal (hinner s hs).2
      _ < ⊤ := by
        simp only [setLIntegral_const, Real.volume_Ioc]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  simp_rw [intervalIntegral.integral_of_le hab]
  have hle : (∫ s in Ioc a b, ∫ w, F w s ∂euclideanWienerMeasure d) ≤ C * (b - a) :=
    (setIntegral_mono_on hprod.integral_prod_right
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc
      fun s hs ↦ (hinner s hs).2).trans_eq (by
        rw [setIntegral_const, Real.volume_real_Ioc_of_le hab, smul_eq_mul, mul_comm])
  exact ⟨hprod.integral_prod_left, (integral_integral_swap hprod) ▸ hle⟩

private lemma gronwall_unit_exp {u A : ℝ → ℝ} (hu : Continuous u) (hA : Continuous A)
    (hnn : ∀ s, 0 ≤ A s) {K' : ℝ} (hK' : 0 ≤ K')
    (hle : ∀ r ∈ Icc (0 : ℝ) 1, u r ≤ A r + K' * ∫ s in (0 : ℝ)..r, u s)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    u t ≤ A t + K' * Real.exp K' * ∫ s in (0 : ℝ)..t, A s := by
  let I : ℝ → ℝ := fun r ↦ ∫ s in (0 : ℝ)..r, u s
  let F : ℝ → ℝ := fun r ↦ Real.exp (-K' * r) * I r
  have hF' : ∀ r : ℝ, HasDerivAt F (Real.exp (-K' * r) * (u r - K' * I r)) r := fun r ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ Real.exp (-K' * x)) (Real.exp (-K' * r) * (-K')) r := by
      simpa using ((hasDerivAt_id r).const_mul (-K')).exp
    convert h1.mul (hu.integral_hasStrictDerivAt 0 r).hasDerivAt using 1; ring
  have hFc : Continuous (fun r ↦ Real.exp (-K' * r) * (u r - K' * I r)) := by fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hF' r)
    (hFc.intervalIntegrable 0 t)
  have hmono : ∫ s in (0 : ℝ)..t, Real.exp (-K' * s) * (u s - K' * I s) ≤
      ∫ s in (0 : ℝ)..t, A s := intervalIntegral.integral_mono_on ht.1
    (hFc.intervalIntegrable 0 t) (hA.intervalIntegrable 0 t) fun s hs ↦
      (mul_le_mul_of_nonneg_left (by linarith [hle s ⟨hs.1, hs.2.trans ht.2⟩])
        (Real.exp_nonneg _)).trans ((mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (by linarith) hs.1)) (hnn s)).trans_eq (one_mul _))
  have hFt : Real.exp (-(K' * t)) * I t ≤ ∫ s in (0 : ℝ)..t, A s := by
    have hFeq : Real.exp (-(K' * t)) * I t = F t - F 0 := by simp [F, I, neg_mul]
    linarith
  have hIt : I t ≤ Real.exp K' * ∫ s in (0 : ℝ)..t, A s := by
    have hm := mul_le_mul_of_nonneg_left hFt (Real.exp_nonneg (K' * t))
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hm
    exact hm.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith [ht.2]))
      (intervalIntegral.integral_nonneg ht.1 fun s _ ↦ hnn s))
  have hut := hle t ht; dsimp [I] at hIt; nlinarith

private lemma norm_add_lip_le {d : ℕ} {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {K : ℝ≥0} (hb : LipschitzWith K b) (x : EuclideanSpace ℝ (Fin d)) :
    ‖b x‖ ≤ ‖b 0‖ + (K : ℝ) * ‖x‖ := by
  have ha := norm_add_le (b 0) (b x - b 0); rw [add_sub_cancel] at ha
  have hl : ‖b x - b 0‖ ≤ (K : ℝ) * ‖x‖ := by simpa [dist_eq_norm] using hb.dist_le_mul x 0
  linarith

private lemma norm_add_sq_le {E : Type*} [SeminormedAddCommGroup E] (x y : E) :
    ‖x + y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  have := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2; nlinarith [sq_nonneg (‖x‖ - ‖y‖)]

private lemma sq_sum_three_le (x₁ x₂ x₃ : ℝ) :
    (x₁ + x₂ + x₃) ^ 2 ≤ 3 * (x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2) := by
  nlinarith [sq_nonneg (x₁ - x₂), sq_nonneg (x₂ - x₃), sq_nonneg (x₁ - x₃)]

private lemma integrable_nonneg_of_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : AEStronglyMeasurable f μ) (hg : Integrable g μ)
    (hnn : ∀ x, 0 ≤ f x) (hle : ∀ x, f x ≤ g x) : Integrable f μ :=
  hg.mono' hf (Filter.Eventually.of_forall fun x ↦ by rw [Real.norm_of_nonneg (hnn x)]; exact hle x)

private lemma integral_lin2_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f₁ f₂ g : α → ℝ} {c₁ c₂ : ℝ} (hg : Integrable g μ) (h₁ : Integrable f₁ μ)
    (h₂ : Integrable f₂ μ) (hle : ∀ x, g x ≤ c₁ * f₁ x + c₂ * f₂ x) :
    (∫ x, g x ∂μ) ≤ c₁ * (∫ x, f₁ x ∂μ) + c₂ * (∫ x, f₂ x ∂μ) :=
  (integral_mono hg ((h₁.const_mul c₁).add (h₂.const_mul c₂)) hle).trans_eq <| by
    simpa [integral_const_mul] using integral_add (h₁.const_mul c₁) (h₂.const_mul c₂)

private lemma integral_lin3_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f₁ f₂ f₃ g : α → ℝ} {c₁ c₂ c₃ : ℝ} (hg : Integrable g μ) (h₁ : Integrable f₁ μ)
    (h₂ : Integrable f₂ μ) (h₃ : Integrable f₃ μ)
    (hle : ∀ x, g x ≤ c₁ * f₁ x + c₂ * f₂ x + c₃ * f₃ x) :
    (∫ x, g x ∂μ) ≤ c₁ * (∫ x, f₁ x ∂μ) + c₂ * (∫ x, f₂ x ∂μ) + c₃ * (∫ x, f₃ x ∂μ) := by
  have h12 := (h₁.const_mul c₁).add (h₂.const_mul c₂)
  refine (integral_mono hg (h12.add (h₃.const_mul c₃)) hle).trans_eq ?_
  calc (∫ x, (c₁ * f₁ x + c₂ * f₂ x) + c₃ * f₃ x ∂μ)
      = (∫ x, c₁ * f₁ x + c₂ * f₂ x ∂μ) + ∫ x, c₃ * f₃ x ∂μ := integral_add h12 (h₃.const_mul c₃)
    _ = c₁ * (∫ x, f₁ x ∂μ) + c₂ * (∫ x, f₂ x ∂μ) + c₃ * (∫ x, f₃ x ∂μ) := by
        rw [integral_add (h₁.const_mul c₁) (h₂.const_mul c₂)]; simp [integral_const_mul]

private lemma intervalIntegral_const_add_mul {f : ℝ → ℝ} (hf : Continuous f) {a b c₁ c₂ : ℝ} :
    (∫ r in a..b, (c₁ + c₂ * f r)) = c₁ * (b - a) + c₂ * ∫ r in a..b, f r := by
  rw [intervalIntegral.integral_add intervalIntegrable_const
      ((hf.const_mul c₂).intervalIntegrable _ _),
    intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul]; ring

end SharedHelpers

/-! ### 1. ULA Gaussian proposal kernel and explicit Lebesgue transition density -/

section ULAKernel

/-- Variance parameter `⟨max 0 (2 * h), ...⟩ : ℝ≥0` for ULA Gaussian increments. -/
@[expose] noncomputable def ulaNoiseVar (h : ℝ) : ℝ≥0 := ⟨max 0 (2 * h), le_max_left 0 (2 * h)⟩

/-- Definitional expansion of `ProbabilityTheory.ulaNoiseVar`. -/
lemma ulaNoiseVar_def (h : ℝ) : ulaNoiseVar h = ⟨max 0 (2 * h), le_max_left 0 (2 * h)⟩ := rfl

/-- When $0 < h$, `ProbabilityTheory.ulaNoiseVar h` equals `⟨2 * h, ...⟩` and is positive. -/
lemma ulaNoiseVar_of_pos {h : ℝ} (hh : 0 < h) :
    (ulaNoiseVar h : ℝ) = 2 * h ∧ ulaNoiseVar h ≠ 0 := by
  refine ⟨max_eq_right (by linarith), fun hz ↦ ?_⟩
  have hcoe : (ulaNoiseVar h : ℝ) = 0 := by simp [hz]
  change max 0 (2 * h) = 0 at hcoe; rw [max_eq_right (by linarith)] at hcoe; linarith

/-- Isotropic $d$-dimensional Gaussian noise measure $\mathcal{N}(0, 2h I_d)$ on
`EuclideanSpace ℝ (Fin d)`. -/
@[expose] noncomputable def ulaGaussianNoise (d : ℕ) (h : ℝ) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  (Measure.pi fun _ : Fin d ↦ gaussianReal 0 (ulaNoiseVar h)).map (WithLp.toLp 2)

/-- Definitional expansion of `ProbabilityTheory.ulaGaussianNoise`. -/
lemma ulaGaussianNoise_def (d : ℕ) (h : ℝ) : ulaGaussianNoise d h =
    (Measure.pi fun _ : Fin d ↦ gaussianReal 0 (ulaNoiseVar h)).map (WithLp.toLp 2) := rfl

/-- `ProbabilityTheory.ulaGaussianNoise d h` is a probability measure. -/
instance instIsProbabilityMeasureUlaGaussianNoise (d : ℕ) (h : ℝ) :
    IsProbabilityMeasure (ulaGaussianNoise d h) := by
  rw [ulaGaussianNoise_def]; exact inferInstance

/-- Scaled-standard-normal pushforward representation of `ProbabilityTheory.ulaGaussianNoise`:
when $0 \le h$, `ulaGaussianNoise d h` is the pushforward of standard Gaussian noise
$\mathcal{N}(0, I_d)$ under $z \mapsto \sqrt{2 h} \cdot z$. -/
lemma ulaGaussianNoise_eq_map_sqrt {d : ℕ} {h : ℝ} (hh : 0 ≤ h) :
    ulaGaussianNoise d h =
      ((Measure.pi fun _ : Fin d ↦ gaussianReal 0 1).map (WithLp.toLp 2)).map
        (fun z : EuclideanSpace ℝ (Fin d) ↦ Real.sqrt (2 * h) • z) := by
  have hpi : (Measure.pi fun _ : Fin d ↦ gaussianReal 0 (ulaNoiseVar h)) =
      (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1).map
        (fun x : Fin d → ℝ ↦ fun i ↦ Real.sqrt (2 * h) * x i) := by
    rw [show (fun (x : Fin d → ℝ) (i : Fin d) ↦ Real.sqrt (2 * h) * x i) =
        fun x i ↦ (fun (_ : Fin d) (y : ℝ) ↦ Real.sqrt (2 * h) * y) i (x i) from rfl,
      Measure.pi_map_pi (fun _ ↦ (measurable_const_mul _).aemeasurable)]
    congr 1; ext i; rw [gaussianReal_map_const_mul (Real.sqrt (2 * h)), mul_zero, mul_one,
      show ulaNoiseVar h = NNReal.mk (Real.sqrt (2 * h) ^ 2) (sq_nonneg _) from by
        ext; change max 0 (2 * h) = Real.sqrt (2 * h) ^ 2
        rw [max_eq_right (by linarith), Real.sq_sqrt (by linarith)]]
  rw [ulaGaussianNoise_def, hpi,
    Measure.map_map (PiLp.continuous_toLp 2 _).measurable (by fun_prop),
    show ((WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) ∘
        (fun x : Fin d → ℝ ↦ fun i ↦ Real.sqrt (2 * h) * x i)) =
      (fun z : EuclideanSpace ℝ (Fin d) ↦ Real.sqrt (2 * h) • z) ∘ WithLp.toLp 2 from
      funext fun _ ↦ by ext; simp,
    ← Measure.map_map (continuous_const_smul _).measurable (PiLp.continuous_toLp 2 _).measurable]

/-- Moment formulas for `ProbabilityTheory.ulaGaussianNoise d h` ($0 \le h$): exact second moment
$2 d h$, fourth moment bound $\le 12 d^2 h^2$, and first-moment bound $\le \sqrt{2 d h}$. -/
lemma ulaGaussianNoise_moments {d : ℕ} {h : ℝ} (hh : 0 ≤ h) :
    Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖) (ulaGaussianNoise d h) ∧
    Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ 2) (ulaGaussianNoise d h) ∧
    Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ 4) (ulaGaussianNoise d h) ∧
    (∫ z : EuclideanSpace ℝ (Fin d), ‖z‖ ∂ulaGaussianNoise d h) ≤ Real.sqrt (2 * (d : ℝ) * h) ∧
    (∫ z : EuclideanSpace ℝ (Fin d), ‖z‖ ^ 2 ∂ulaGaussianNoise d h) = 2 * (d : ℝ) * h ∧
    (∫ z : EuclideanSpace ℝ (Fin d), ‖z‖ ^ 4 ∂ulaGaussianNoise d h) ≤
      12 * (d : ℝ) ^ 2 * h ^ 2 := by
  let μ := Measure.pi fun _ : Fin d ↦ gaussianReal 0 (ulaNoiseVar h)
  have hvar : (ulaNoiseVar h : ℝ) = 2 * h := max_eq_right (by linarith)
  have hmp := measurePreserving_eval (fun _ : Fin d ↦ gaussianReal 0 (ulaNoiseVar h))
  have hcoord : ∀ (p : ℝ≥0) (i : Fin d), MemLp (fun x : Fin d → ℝ ↦ x i) p μ := fun p i ↦
    (memLp_id_gaussianReal p).comp_measurePreserving (hmp i)
  have hc4_int : ∀ i : Fin d, Integrable (fun x : Fin d → ℝ ↦ (d : ℝ) * x i ^ 4) μ := fun i ↦
    (((hcoord 4 i).integrable_norm_pow (by norm_num)).congr (Filter.Eventually.of_forall fun x ↦
      by change ‖x i‖ ^ 4 = x i ^ 4; rw [Real.norm_eq_abs, Even.pow_abs (by decide)])).const_mul _
  have hn2_eq : ∀ x : Fin d → ℝ, ‖WithLp.toLp 2 x‖ ^ 2 = ∑ i : Fin d, x i ^ 2 := fun _ ↦ by
    simp [EuclideanSpace.real_norm_sq_eq]
  have hn4 : ∀ x : Fin d → ℝ, ‖WithLp.toLp 2 x‖ ^ 4 ≤ ∑ i : Fin d, (d : ℝ) * x i ^ 4 := fun x ↦ by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d))
      (fun _ ↦ (1 : ℝ)) (fun i ↦ x i ^ 2)
    rw [show ‖WithLp.toLp 2 x‖ ^ 4 = (∑ i : Fin d, 1 * x i ^ 2) ^ 2 by
      simp only [one_mul, ← hn2_eq]; ring]
    exact hcs.trans_eq (by
      simp [Finset.mul_sum, show ∀ y : ℝ, (y ^ 2) ^ 2 = y ^ 4 from fun _ ↦ by ring])
  have hm_lp : AEMeasurable (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) μ :=
    (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable.aemeasurable
  have hint2 : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ 2) (ulaGaussianNoise d h) := by
    rw [ulaGaussianNoise_def, integrable_map_measure (by fun_prop) hm_lp]
    exact (integrable_finsetSum Finset.univ fun i _ ↦ (hcoord 2 i).integrable_sq).congr
      (Filter.Eventually.of_forall fun x ↦ (hn2_eq x).symm)
  have hint4 : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ 4) (ulaGaussianNoise d h) := by
    rw [ulaGaussianNoise_def, integrable_map_measure (by fun_prop) hm_lp]
    exact integrable_nonneg_of_le (by fun_prop)
      (integrable_finsetSum Finset.univ fun i _ ↦ hc4_int i)
      (fun _ ↦ pow_nonneg (norm_nonneg _) 4) hn4
  have hint1 : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖) (ulaGaussianNoise d h) :=
    integrable_nonneg_of_le (by fun_prop) ((integrable_const (1 : ℝ)).add hint2)
      (fun _ ↦ norm_nonneg _) fun z ↦ by
        change ‖z‖ ≤ 1 + ‖z‖ ^ 2; nlinarith [sq_nonneg (‖z‖ - 1)]
  have hsq : (∫ z : EuclideanSpace ℝ (Fin d), ‖z‖ ^ 2 ∂ulaGaussianNoise d h) =
      2 * (d : ℝ) * h := by
    rw [ulaGaussianNoise_def, integral_map hm_lp (by fun_prop),
      show (fun x : Fin d → ℝ ↦ ‖WithLp.toLp 2 x‖ ^ 2) = fun x ↦ ∑ i : Fin d, x i ^ 2 from
        funext hn2_eq,
      integral_finsetSum Finset.univ fun i _ ↦ (hcoord 2 i).integrable_sq]
    have hc2 : ∀ i : Fin d, (∫ x : Fin d → ℝ, x i ^ 2 ∂μ) = 2 * h := fun i ↦ by
      rw [integral_comp_mp (hmp i) (continuous_pow 2).aestronglyMeasurable,
        TauCeti.Probability.integral_sq_gaussianReal 0 (ulaNoiseVar h), hvar]; ring
    simp [hc2]; ring
  have hpow4 : (∫ z : EuclideanSpace ℝ (Fin d), ‖z‖ ^ 4 ∂ulaGaussianNoise d h) ≤
      12 * (d : ℝ) ^ 2 * h ^ 2 := by
    rw [ulaGaussianNoise_def, integral_map hm_lp (by fun_prop)]
    have hc4 : ∀ i : Fin d, (∫ x : Fin d → ℝ, x i ^ 4 ∂μ) = 3 * (2 * h) ^ 2 := fun i ↦ by
      rw [integral_comp_mp (hmp i) (continuous_pow 4).aestronglyMeasurable]
      simpa [hvar] using TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 (ulaNoiseVar h)
    refine (integral_mono (by
        rwa [ulaGaussianNoise_def, integrable_map_measure (by fun_prop) hm_lp] at hint4)
      (integrable_finsetSum Finset.univ fun i _ ↦ hc4_int i) hn4).trans_eq ?_
    rw [integral_finsetSum Finset.univ fun i _ ↦ hc4_int i]; simp [integral_const_mul, hc4]; ring
  have h1_le : (∫ z : EuclideanSpace ℝ (Fin d), ‖z‖ ∂ulaGaussianNoise d h) ≤
      Real.sqrt (2 * (d : ℝ) * h) := by
    have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq (memLp_const (1 : ℝ))
      ((memLp_two_iff_integrable_sq (by fun_prop)).mpr hint2) (μ := ulaGaussianNoise d h)
    simp only [one_mul, one_pow, integral_const, probReal_univ, one_smul, hsq] at hcs
    rw [← Real.sqrt_sq (integral_nonneg fun z ↦ norm_nonneg z)]; exact Real.sqrt_le_sqrt hcs
  exact ⟨hint1, hint2, hint4, h1_le, hsq, hpow4⟩

/-- Explicit ULA transition density
$q_h(x, y) = (4\pi h)^{-d/2} \exp(-\|y - x + h\nabla U(x)\|^2 / (4h))$ on
`EuclideanSpace ℝ (Fin d)`. -/
@[expose] noncomputable def ulaDensity (d : ℕ)
    (gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (h : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (4 * Real.pi * h) ^ (-(d : ℝ) / 2) * Real.exp (-‖y - x + h • gradU x‖ ^ 2 / (4 * h))

/-- Definitional expansion of `ProbabilityTheory.ulaDensity`. -/
lemma ulaDensity_def (d : ℕ)
    (gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (h : ℝ) :
    ulaDensity d gradU h = fun x y ↦
      (4 * Real.pi * h) ^ (-(d : ℝ) / 2) * Real.exp (-‖y - x + h • gradU x‖ ^ 2 / (4 * h)) := rfl

/-- Positivity of `ProbabilityTheory.ulaDensity d gradU h x y` when $0 < h$. -/
lemma ulaDensity_pos {d : ℕ} (gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {h : ℝ} (hh : 0 < h) (x y : EuclideanSpace ℝ (Fin d)) :
    0 < ulaDensity d gradU h x y := by rw [ulaDensity_def]; positivity

/-- Nonnegativity of `ProbabilityTheory.ulaDensity d gradU h x y` when $0 \le h$. -/
lemma ulaDensity_nonneg {d : ℕ} (gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {h : ℝ} (hh : 0 ≤ h) (x y : EuclideanSpace ℝ (Fin d)) :
    0 ≤ ulaDensity d gradU h x y := by
  rw [ulaDensity_def]; exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_nonneg _)

/-- Joint measurability of `ProbabilityTheory.ulaDensity d gradU h` when `gradU` is measurable. -/
lemma measurable_ulaDensity {d : ℕ} {gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hgrad : Measurable gradU) (h : ℝ) :
    Measurable (Function.uncurry (ulaDensity d gradU h)) :=
  measurable_const.mul (((((measurable_snd.sub measurable_fst).add
    ((hgrad.comp measurable_fst).const_smul h)).norm.pow_const 2).neg.div_const (4 * h)).exp)

/-- One-step Unadjusted Langevin Algorithm (ULA) map $x + (-h \nabla U(x) + z)$. -/
@[expose] noncomputable def ulaStep {d : ℕ}
    (gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (h : ℝ)
    (x z : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) := x - h • gradU x + z

/-- Definitional expansion of `ProbabilityTheory.ulaStep`. -/
lemma ulaStep_def {d : ℕ} (gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (h : ℝ) :
    ulaStep gradU h = fun x z ↦ x - h • gradU x + z := rfl

/-- ULA Markov transition kernel $Q_h(x, \cdot)$ pushing `ulaGaussianNoise d h` forward along
`ulaStep gradU h x` when `gradU` is measurable (and defaulting to `Kernel.id` otherwise). -/
@[expose] noncomputable def eulerMaruyamaUlaKernel {d : ℕ}
    (gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (h : ℝ) :
    Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) := by
  classical
  exact if Measurable gradU then
    (Kernel.id ×ₖ Kernel.const (EuclideanSpace ℝ (Fin d)) (ulaGaussianNoise d h)).map
      (fun p ↦ ulaStep gradU h p.1 p.2)
  else Kernel.id

/-- Definitional expansion of `ProbabilityTheory.eulerMaruyamaUlaKernel`. -/
lemma eulerMaruyamaUlaKernel_def {d : ℕ}
    (gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (h : ℝ) :
    eulerMaruyamaUlaKernel gradU h = by
      classical
      exact if Measurable gradU then
        (Kernel.id ×ₖ Kernel.const (EuclideanSpace ℝ (Fin d)) (ulaGaussianNoise d h)).map
          (fun p ↦ ulaStep gradU h p.1 p.2)
      else Kernel.id := rfl

/-- `ProbabilityTheory.eulerMaruyamaUlaKernel gradU h` is unconditionally a Markov kernel. -/
instance instIsMarkovKernelEulerMaruyamaUlaKernel {d : ℕ}
    (gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (h : ℝ) :
    IsMarkovKernel (eulerMaruyamaUlaKernel gradU h) := by
  classical
  rw [eulerMaruyamaUlaKernel_def]; split_ifs with hm
  · exact Kernel.IsMarkovKernel.map _
      ((measurable_fst.sub ((hm.comp measurable_fst).const_smul h)).add measurable_snd)
  · infer_instance

/-- Pushforward characterization of `ProbabilityTheory.eulerMaruyamaUlaKernel` when `gradU` is
measurable. -/
theorem eulerMaruyamaUlaKernel_apply {d : ℕ} {gradU : EuclideanSpace ℝ (Fin d) →
    EuclideanSpace ℝ (Fin d)}
    (hgrad : Measurable gradU) (h : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    eulerMaruyamaUlaKernel gradU h x = (ulaGaussianNoise d h).map (ulaStep gradU h x) := by
  classical
  have hmeas : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ulaStep gradU h p.1 p.2) :=
    (measurable_fst.sub ((hgrad.comp measurable_fst).const_smul h)).add measurable_snd
  rw [eulerMaruyamaUlaKernel_def]; split; swap
  · next hn => exact False.elim (hn hgrad)
  rw [Kernel.map_apply _ hmeas, Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply]
  have hprod : (Measure.dirac x).prod (ulaGaussianNoise d h) =
      (ulaGaussianNoise d h).map (fun z ↦ (x, z)) := by
    ext s hs; rw [Measure.prod_apply hs, lintegral_dirac, Measure.map_apply (by fun_prop) hs]
  rw [hprod, Measure.map_map hmeas (by fun_prop)]; rfl

/-- Explicit Lebesgue density representation of `ProbabilityTheory.eulerMaruyamaUlaKernel gradU h x`
for measurable `gradU` and $0 < h$. -/
theorem eulerMaruyamaUlaKernel_eq_withDensity {d : ℕ}
    {gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hgrad : Measurable gradU) {h : ℝ} (hh : 0 < h) (x : EuclideanSpace ℝ (Fin d)) :
    eulerMaruyamaUlaKernel gradU h x =
      volume.withDensity (fun y ↦ ENNReal.ofReal (ulaDensity d gradU h x y)) := by
  rw [eulerMaruyamaUlaKernel_apply hgrad h x, ulaGaussianNoise_eq_map_sqrt hh.le]
  have hγ_dens : ((Measure.pi fun _ : Fin d ↦ gaussianReal 0 1).map (WithLp.toLp 2)) =
      volume.withDensity (fun x : EuclideanSpace ℝ (Fin d) ↦
        ENNReal.ofReal ((2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 2))) := by
    rw [TauCeti.Probability.pi_gaussianReal_eq_withDensity (Fin d),
      show (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) =
        ⇑(MeasurableEquiv.toLp 2 (Fin d → ℝ)) from rfl,
      MeasurableEquiv.map_withDensity, ← volume_pi,
      show (volume : Measure (Fin d → ℝ)).map ⇑(MeasurableEquiv.toLp 2 (Fin d → ℝ)) = volume from
        (PiLp.volume_preserving_toLp (Fin d)).map_eq]
    refine withDensity_congr_ae (Filter.Eventually.of_forall fun z ↦ congrArg ENNReal.ofReal ?_)
    rw [TauCeti.Probability.prod_gaussianPDFReal_zero_one]
    simp [EuclideanSpace.real_norm_sq_eq, Fintype.card_fin]
  let c : ℝ := Real.sqrt (2 * h); have hc_pos : 0 < c := Real.sqrt_pos.mpr (by positivity)
  let A : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
    ContinuousLinearEquiv.smulLeft (Units.mk0 c hc_pos.ne')
  have hA_det : LinearMap.det
      (A : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) = c ^ d := by
    rw [show (A : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) = c • LinearMap.id from
      by ext; rfl, LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin]
  have hstep_m : Measurable (ulaStep gradU h x) :=
    (continuous_const.add continuous_id : Continuous (ulaStep gradU h x)).measurable
  rw [Measure.map_map hstep_m (continuous_const_smul _).measurable, hγ_dens,
    show (ulaStep gradU h x ∘ fun z : EuclideanSpace ℝ (Fin d) ↦ Real.sqrt (2 * h) • z) =
      fun z ↦ (x - h • gradU x) + A z from rfl,
    MeasureTheory.Measure.map_affine_withDensity (volume : Measure (EuclideanSpace ℝ (Fin d)))
      A (x - h • gradU x)]
  refine withDensity_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  change ENNReal.ofReal |(LinearMap.det (A : EuclideanSpace ℝ (Fin d) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin d)))⁻¹| * ENNReal.ofReal ((2 * Real.pi) ^ (-(d : ℝ) / 2) *
        Real.exp (-‖A.symm (y - (x - h • gradU x))‖ ^ 2 / 2)) =
    ENNReal.ofReal (ulaDensity d gradU h x y)
  rw [← ENNReal.ofReal_mul (by positivity)]; refine congrArg ENNReal.ofReal ?_
  rw [hA_det, show ∀ w : EuclideanSpace ℝ (Fin d), A.symm w = c⁻¹ • w from fun _ ↦ rfl, norm_smul,
    Real.norm_eq_abs, abs_inv, abs_inv, abs_of_pos hc_pos, abs_of_pos (pow_pos hc_pos d),
    ulaDensity_def, ← mul_assoc]
  congr 1
  · rw [← Real.rpow_natCast c d, ← Real.rpow_neg hc_pos.le]
    dsimp [c]; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
      show (1 / 2 : ℝ) * -(d : ℝ) = -(d : ℝ) / 2 from by ring,
      ← Real.mul_rpow (by positivity) (by positivity)]
    congr 1; ring
  · rw [show y - (x - h • gradU x) = y - x + h • gradU x from by abel,
      mul_pow, inv_pow, Real.sq_sqrt (by positivity)]; ring_nf

/-- Integral against `ProbabilityTheory.eulerMaruyamaUlaKernel gradU h x` equals expectation under
`ProbabilityTheory.ulaGaussianNoise d h` (for measurable `gradU`). -/
lemma integral_eulerMaruyamaUlaKernel {d : ℕ} {gradU : EuclideanSpace ℝ (Fin d) →
    EuclideanSpace ℝ (Fin d)}
    (hgrad : Measurable gradU) (h : ℝ) (x : EuclideanSpace ℝ (Fin d))
    {f : EuclideanSpace ℝ (Fin d) →
      ℝ} (hf : AEStronglyMeasurable f (eulerMaruyamaUlaKernel gradU h x)) :
    (∫ y, f y ∂eulerMaruyamaUlaKernel gradU h x) =
      ∫ z, f (ulaStep gradU h x z) ∂ulaGaussianNoise d h := by
  rw [eulerMaruyamaUlaKernel_apply hgrad h x] at hf ⊢
  exact integral_map (continuous_const.add continuous_id).measurable.aemeasurable hf

/-- Integral against `ProbabilityTheory.eulerMaruyamaUlaKernel gradU h x` expressed via `ulaDensity`
when $0 < h$. -/
lemma integral_eulerMaruyamaUlaKernel_eq_integral_ulaDensity {d : ℕ}
    {gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hgrad : Measurable gradU) {h : ℝ} (hh : 0 < h) (x : EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    (∫ y, f y ∂eulerMaruyamaUlaKernel gradU h x) = ∫ y, ulaDensity d gradU h x y * f y := by
  have hm_dens : Measurable (fun y ↦ ENNReal.ofReal (ulaDensity d gradU h x y)) :=
    ((measurable_ulaDensity hgrad h).comp
      (Measurable.prodMk (measurable_const (a := x)) measurable_id)).ennreal_ofReal
  rw [eulerMaruyamaUlaKernel_eq_withDensity hgrad hh x,
    integral_withDensity_eq_integral_toReal_smul hm_dens
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top) f]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  change (ENNReal.ofReal (ulaDensity d gradU h x y)).toReal • f y = _
  rw [ENNReal.toReal_ofReal (ulaDensity_nonneg gradU hh.le x y), smul_eq_mul]

end ULAKernel

/-! ### 2. Euler--Maruyama discretization, grid law identity, and strong $L^2$ convergence -/

section EulerMaruyama

/-- Grid time $t_k = \min(1, k / N) \in [0, 1]$ for $N$-step Euler--Maruyama discretization. -/
@[expose] noncomputable def emGridTime (N k : ℕ) : unitInterval :=
  clampUnitInterval ((k : ℝ) / (N : ℝ))

/-- Definitional expansion of `ProbabilityTheory.emGridTime`. -/
lemma emGridTime_def (N k : ℕ) :
    emGridTime N k = clampUnitInterval ((k : ℝ) / (N : ℝ)) := rfl

/-- At $k \le N$ with $1 \le N$, `(emGridTime N k : ℝ) = (k : ℝ) / (N : ℝ)`. -/
lemma coe_emGridTime {N k : ℕ} (hN : 1 ≤ N) (hk : k ≤ N) :
    (emGridTime N k : ℝ) = (k : ℝ) / (N : ℝ) :=
  coe_clampUnitInterval_of_mem ⟨by positivity,
    (div_le_one (Nat.cast_pos.mpr hN)).mpr (Nat.cast_le.mpr hk)⟩

/-- Monotonicity of `ProbabilityTheory.emGridTime N k` in $k$. -/
lemma emGridTime_mono {N k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    emGridTime N k₁ ≤ emGridTime N k₂ :=
  Set.monotone_projIcc zero_le_one
    (div_le_div_of_nonneg_right (Nat.cast_le (α := ℝ).mpr hk) (Nat.cast_nonneg N))

/-- At $k = 0$, `emGridTime N 0 = 0`. -/
lemma emGridTime_zero (N : ℕ) : emGridTime N 0 = 0 := by
  ext; simp [emGridTime, coe_clampUnitInterval_of_mem]

/-- At $k = N$ with $1 \le N$, `emGridTime N N = 1`. -/
lemma emGridTime_self {N : ℕ} (hN : 1 ≤ N) : emGridTime N N = 1 := by
  ext; rw [coe_emGridTime hN le_rfl, div_self (Nat.cast_ne_zero.mpr (by omega))]; rfl

/-- Discrete-time Euler--Maruyama iterate $X_k^{\mathrm{EM}}$ driven by a continuous path
$w : \mathrm{Fin}\,d \to C([0, 1], \mathbb{R})$ with step size $1 / N$. -/
@[expose] noncomputable def emState {d : ℕ} (N : ℕ)
    (gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x₀ : EuclideanSpace ℝ (Fin d)) (w : Fin d → C(unitInterval, ℝ)) :
    ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => x₀
  | k + 1 =>
      emState N gradU x₀ w k - (1 / (N : ℝ)) • gradU (emState N gradU x₀ w k) +
        Real.sqrt 2 • (euclideanWienerPath d w (emGridTime N (k + 1)) -
          euclideanWienerPath d w (emGridTime N k))

/-- Recursion base case for `ProbabilityTheory.emState`. -/
@[simp] lemma emState_zero {d : ℕ} (N : ℕ)
    (gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x₀ : EuclideanSpace ℝ (Fin d)) (w : Fin d → C(unitInterval, ℝ)) :
    emState N gradU x₀ w 0 = x₀ := rfl

/-- Step identity for `ProbabilityTheory.emState` in terms of `ulaStep`. -/
lemma emState_succ {d : ℕ} (N : ℕ)
    (gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x₀ : EuclideanSpace ℝ (Fin d)) (w : Fin d → C(unitInterval, ℝ)) (k : ℕ) :
    emState N gradU x₀ w (k + 1) =
      ulaStep gradU (1 / (N : ℝ)) (emState N gradU x₀ w k)
        (Real.sqrt 2 • (euclideanWienerPath d w (emGridTime N (k + 1)) -
          euclideanWienerPath d w (emGridTime N k))) := rfl

private lemma measurable_emState_evalFinset {d : ℕ} (N : ℕ)
    {gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hgrad : Measurable gradU) (x₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    ∃ (J : Finset unitInterval) (Φ : (Fin d → (J → ℝ)) → EuclideanSpace ℝ (Fin d)),
      Measurable Φ ∧ (∀ u ∈ J, u ≤ emGridTime N k) ∧
        ∀ w : Fin d → C(unitInterval, ℝ),
          emState N gradU x₀ w k = Φ (fun i ↦ ContinuousMap.evalFinset J (w i)) := by
  induction k with
  | zero => exact ⟨∅, fun _ ↦ x₀, measurable_const, fun _ h ↦ by simp at h, fun _ ↦ rfl⟩
  | succ k ih =>
    rcases ih with ⟨J, Φ, hΦ_meas, hJk, hΦ_eq⟩
    let J' := insert (emGridTime N (k + 1)) (insert (emGridTime N k) J)
    let projJ : (Fin d → (J' → ℝ)) → (Fin d → (J → ℝ)) := fun g i u ↦
      g i ⟨u.val, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem u.property)⟩
    let inc : (Fin d → (J' → ℝ)) → EuclideanSpace ℝ (Fin d) := fun g ↦ Real.sqrt 2 •
      WithLp.toLp 2 (fun i ↦ g i ⟨emGridTime N (k + 1), Finset.mem_insert_self _ _⟩ -
        g i ⟨emGridTime N k, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩)
    have h1 : Measurable (fun g ↦ Φ (projJ g)) := hΦ_meas.comp (measurable_pi_iff.mpr fun i ↦
      measurable_pi_iff.mpr fun _ ↦ (measurable_pi_apply _).comp (measurable_pi_apply i))
    refine ⟨J', fun g ↦ (Φ (projJ g) - (1 / (N : ℝ)) • gradU (Φ (projJ g))) + inc g,
      (h1.sub ((hgrad.comp h1).const_smul (1 / (N : ℝ)))).add (by fun_prop), fun u hu ↦ ?_,
      fun w ↦ ?_⟩
    · rcases Finset.mem_insert.mp hu with rfl | hu1
      · exact le_rfl
      · rcases Finset.mem_insert.mp hu1 with rfl | hu2
        · exact emGridTime_mono (Nat.le_succ k)
        · exact (hJk u hu2).trans (emGridTime_mono (Nat.le_succ k))
    · have hp : projJ (fun i ↦ ContinuousMap.evalFinset J' (w i)) =
          fun i ↦ ContinuousMap.evalFinset J (w i) := by
        ext i u; simp [projJ, ContinuousMap.evalFinset_apply]
      have hi : inc (fun i ↦ ContinuousMap.evalFinset J' (w i)) = Real.sqrt 2 •
          (euclideanWienerPath d w (emGridTime N (k + 1)) -
            euclideanWienerPath d w (emGridTime N k)) := by
        ext i; simp [inc, ContinuousMap.evalFinset_apply]
      rw [emState_succ, ulaStep_def, hΦ_eq w]
      change _ = (Φ (projJ _) - (1 / (N : ℝ)) • gradU (Φ (projJ _))) + inc _; rw [hp, hi]

private lemma measurable_emState {d : ℕ} (N : ℕ)
    {gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hgrad : Measurable gradU) (x₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    Measurable (fun w : Fin d → C(unitInterval, ℝ) ↦ emState N gradU x₀ w k) := by
  rcases measurable_emState_evalFinset N hgrad x₀ k with ⟨J, Φ, hΦ, -, heq⟩
  rw [show (fun w : Fin d → C(unitInterval, ℝ) ↦ emState N gradU x₀ w k) =
    fun w ↦ Φ (fun i ↦ ContinuousMap.evalFinset J (w i)) from funext heq]
  exact hΦ.comp (measurable_pi_iff.mpr fun i ↦
    (ContinuousMap.measurable_evalFinset J).comp (measurable_pi_apply i))

private lemma indepFun_wiener_inc_emState {d N : ℕ} (hN : 1 ≤ N)
    {gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hgrad : Measurable gradU) (x₀ : EuclideanSpace ℝ (Fin d)) {k : ℕ} (hk : k + 1 ≤ N) :
    IndepFun
      (fun w : Fin d → C(unitInterval, ℝ) ↦ Real.sqrt 2 •
        (euclideanWienerPath d w (emGridTime N (k + 1)) -
          euclideanWienerPath d w (emGridTime N k)))
      (fun w ↦ emState N gradU x₀ w k) (euclideanWienerMeasure d) ∧
    HasLaw
      (fun w : Fin d → C(unitInterval, ℝ) ↦ Real.sqrt 2 •
        (euclideanWienerPath d w (emGridTime N (k + 1)) -
          euclideanWienerPath d w (emGridTime N k)))
      (ulaGaussianNoise d (1 / (N : ℝ))) (euclideanWienerMeasure d) := by
  rcases measurable_emState_evalFinset N hgrad x₀ k with ⟨J, Φ, hΦ_meas, hJk, hΦ_eq⟩
  let W := (stdWienerMeasure : Measure C(unitInterval, ℝ))
  let s := emGridTime N k; let t := emGridTime N (k + 1)
  have hst : s ≤ t := emGridTime_mono (Nat.le_succ k)
  have hinc_m : Measurable (fun γ : C(unitInterval, ℝ) ↦ Real.sqrt 2 * (γ t - γ s)) := by
    fun_prop
  have hinc_law : HasLaw (fun γ : C(unitInterval, ℝ) ↦ Real.sqrt 2 * (γ t - γ s))
      (gaussianReal 0 (ulaNoiseVar (1 / (N : ℝ)))) W := by
    have hmul := gaussianReal_const_mul (hasLaw_sub_eval_wienerMeasure 1 hst) (Real.sqrt 2)
    have hsub : (t : ℝ) - (s : ℝ) = 1 / (N : ℝ) := by
      dsimp [s, t]; rw [coe_emGridTime hN hk, coe_emGridTime hN (Nat.le_of_succ_le hk)]
      push_cast; ring
    have hvar_eq : NNReal.mk (Real.sqrt 2 ^ 2) (sq_nonneg _) *
        (1 * ⟨(t : ℝ) - (s : ℝ), sub_nonneg.mpr hst⟩) = ulaNoiseVar (1 / (N : ℝ)) := by
      ext; change Real.sqrt 2 ^ 2 * (1 * ((t : ℝ) - (s : ℝ))) = max 0 (2 * (1 / (N : ℝ)))
      rw [Real.sq_sqrt zero_le_two, one_mul, hsub, max_eq_right (by positivity)]
    change HasLaw _ _ (wienerMeasure 1 : Measure C(unitInterval, ℝ)) at hmul
    rwa [mul_zero, hvar_eq] at hmul
  have hpi_map : ∀ {β : Type} [MeasurableSpace β] {φ : C(unitInterval, ℝ) → β}, Measurable φ →
      ∀ i : Fin d, (Measure.pi fun _ : Fin d ↦ W).map
        (φ ∘ fun w : Fin d → C(unitInterval, ℝ) ↦ w i) = W.map φ := fun hφ i ↦ by
    rw [← Measure.map_map hφ (measurable_pi_apply i), (measurePreserving_eval _ i).map_eq]
  have hlaw_inc : HasLaw (fun w : Fin d → C(unitInterval, ℝ) ↦
      Real.sqrt 2 • (euclideanWienerPath d w t - euclideanWienerPath d w s))
      (ulaGaussianNoise d (1 / (N : ℝ))) (euclideanWienerMeasure d) := by
    have hpi_law := (iIndepFun_pi (μ := fun _ : Fin d ↦ W) fun _ ↦
      hinc_m.aemeasurable).hasLaw_pi fun i ↦
        ⟨(hinc_m.comp (measurable_pi_apply i)).aemeasurable,
          (hpi_map hinc_m i).trans hinc_law.map_eq⟩
    have hcomp := (⟨(PiLp.continuous_toLp 2 _).measurable.aemeasurable, rfl⟩ :
      HasLaw (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d))
        (ulaGaussianNoise d (1 / (N : ℝ))) _).comp hpi_law
    rw [← euclideanWienerMeasure_def] at hcomp; convert hcomp using 1; ext w i; simp
  refine ⟨?_, hlaw_inc⟩
  let F : (Fin d → C(unitInterval, ℝ)) → (Fin d → ℝ) := fun w i ↦ Real.sqrt 2 * (w i t - w i s)
  let G : (Fin d → C(unitInterval, ℝ)) → (Fin d → (J → ℝ)) :=
    fun w i ↦ ContinuousMap.evalFinset J (w i)
  have hmG : Measurable (ContinuousMap.evalFinset (T := unitInterval) (E := ℝ) J) :=
    ContinuousMap.measurable_evalFinset J
  have hFm : Measurable F := measurable_pi_iff.mpr fun i ↦ hinc_m.comp (measurable_pi_apply i)
  have hGm : Measurable G := measurable_pi_iff.mpr fun i ↦ hmG.comp (measurable_pi_apply i)
  let φ_pair : C(unitInterval, ℝ) → ℝ × (J → ℝ) :=
    fun γ ↦ (Real.sqrt 2 * (γ t - γ s), ContinuousMap.evalFinset J γ)
  have hm_φ : Measurable φ_pair := hinc_m.prodMk hmG
  have hpair_eq := (indepFun_iff_map_prod_eq_prod_map_map hinc_m.aemeasurable hmG.aemeasurable).mp
    ((indepFun_sub_eval_evalFinset_wienerMeasure 1 hst J hJk).comp
      (measurable_const_mul (Real.sqrt 2)) measurable_id)
  have hpi_pair := (iIndepFun_pi (μ := fun _ : Fin d ↦ W) fun _ ↦ hm_φ.aemeasurable).hasLaw_pi
    fun i ↦ ⟨(hm_φ.comp (measurable_pi_apply i)).aemeasurable, (hpi_map hm_φ i).trans hpair_eq⟩
  let ψ := MeasurableEquiv.arrowProdEquivProdArrow ℝ (J → ℝ) (Fin d)
  have hFG : IndepFun F G (euclideanWienerMeasure d) := by
    have hm_pair : Measurable
        (fun (w : Fin d → C(unitInterval, ℝ)) (i : Fin d) ↦ φ_pair (w i)) :=
      measurable_pi_iff.mpr fun i ↦ hm_φ.comp (measurable_pi_apply i)
    rw [indepFun_iff_map_prod_eq_prod_map_map hFm.aemeasurable hGm.aemeasurable,
      show (fun w ↦ (F w, G w)) = ⇑ψ ∘ (fun w i ↦ φ_pair (w i)) from rfl,
      ← Measure.map_map ψ.measurable hm_pair, euclideanWienerMeasure_def]
    change Measure.map (⇑ψ) (Measure.map (fun ω i ↦ (φ_pair ∘ fun w ↦ w i) ω)
        (Measure.pi fun _ ↦ W)) = _
    rw [hpi_pair.map_eq, Measure.pi_map_pi (fun _ ↦ hinc_m.aemeasurable),
      Measure.pi_map_pi (fun _ ↦ hmG.aemeasurable)]
    exact (measurePreserving_arrowProdEquivProdArrow ℝ (J → ℝ) (Fin d) _ _).map_eq
  have hcomp := hFG.comp (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable hΦ_meas
  rwa [show (WithLp.toLp 2 ∘ F) = (fun w : Fin d → C(unitInterval, ℝ) ↦
      Real.sqrt 2 • (euclideanWienerPath d w t - euclideanWienerPath d w s)) from
      funext fun w ↦ by ext i; simp [F],
    show (Φ ∘ G) = (fun w ↦ emState N gradU x₀ w k) from funext fun w ↦ (hΦ_eq w).symm] at hcomp

/-- Exact law identification: for measurable drift $\nabla U$, $1 \le N$, and $k \le N$, the law
of the Euler--Maruyama iterate $X_k^{\mathrm{EM}}$ under `euclideanWienerMeasure d` is the
$k$-fold ULA Markov kernel $(Q_{1/N})^k(x_0, \cdot)$. -/
theorem map_emState_euclideanWienerMeasure {d N : ℕ} (hN : 1 ≤ N)
    {gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hgrad : Measurable gradU) (x₀ : EuclideanSpace ℝ (Fin d)) {k : ℕ} (hk : k ≤ N) :
    (euclideanWienerMeasure d).map (fun w ↦ emState N gradU x₀ w k) =
      (eulerMaruyamaUlaKernel gradU (1 / (N : ℝ)) ^ k) x₀ := by
  induction k with
  | zero => simp [emState_zero, pow_zero, Kernel.one_def, Kernel.id_apply]
  | succ k ih =>
    rcases indepFun_wiener_inc_emState hN hgrad x₀ hk with ⟨hindep, hlaw⟩
    let X := fun w ↦ emState N gradU x₀ w k
    let Z := fun w ↦ Real.sqrt 2 • (euclideanWienerPath d w (emGridTime N (k + 1)) -
      euclideanWienerPath d w (emGridTime N k))
    have hX_m : Measurable X := measurable_emState N hgrad x₀ k
    have hZ_m : Measurable Z := (continuous_const_smul _).measurable.comp
      ((measurable_euclideanWienerPath d _).sub (measurable_euclideanWienerPath d _))
    have hstep_m : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ulaStep gradU (1 / (N : ℝ)) p.2 p.1) :=
      (measurable_snd.sub ((hgrad.comp measurable_snd).const_smul (1 / (N : ℝ)))).add
        measurable_fst
    have hmap_succ : (euclideanWienerMeasure d).map (fun w ↦ emState N gradU x₀ w (k + 1)) =
        ((ulaGaussianNoise d (1 / (N : ℝ))).prod
          ((eulerMaruyamaUlaKernel gradU (1 / (N : ℝ)) ^ k) x₀)).map
          (fun p ↦ ulaStep gradU (1 / (N : ℝ)) p.2 p.1) := by
      rw [show (fun w ↦ emState N gradU x₀ w (k + 1)) =
          (fun p ↦ ulaStep gradU (1 / (N : ℝ)) p.2 p.1) ∘ fun w ↦ (Z w, X w) from rfl,
        ← Measure.map_map hstep_m (hZ_m.prodMk hX_m),
        (indepFun_iff_map_prod_eq_prod_map_map hZ_m.aemeasurable hX_m.aemeasurable).mp hindep,
        hlaw.map_eq, ih (Nat.le_of_succ_le hk)]
    ext s hs
    have hμ_prod : (((ulaGaussianNoise d (1 / (N : ℝ))).prod
        ((eulerMaruyamaUlaKernel gradU (1 / (N : ℝ)) ^ k) x₀)).map
        (fun p ↦ ulaStep gradU (1 / (N : ℝ)) p.2 p.1)) s =
        ∫⁻ z : EuclideanSpace ℝ (Fin d), ∫⁻ y : EuclideanSpace ℝ (Fin d),
            ((fun p ↦ ulaStep gradU (1 / (N : ℝ)) p.2 p.1) ⁻¹' s).indicator 1 (y, z)
              ∂ulaGaussianNoise d (1 / (N : ℝ))
              ∂(eulerMaruyamaUlaKernel gradU (1 / (N : ℝ)) ^ k) x₀ := by
      rw [Measure.map_apply hstep_m hs, ← lintegral_indicator_one (hstep_m hs)]
      exact MeasureTheory.lintegral_prod_symm _
        (measurable_const.indicator (hstep_m hs)).aemeasurable
    rw [hmap_succ, hμ_prod, Kernel.pow_succ_apply_eq_lintegral _ _ _ hs]
    refine lintegral_congr fun y ↦ ?_
    have hm_y : Measurable (ulaStep gradU (1 / (N : ℝ)) y) :=
      (continuous_const.add continuous_id).measurable
    rw [eulerMaruyamaUlaKernel_apply hgrad (1 / (N : ℝ)) y, Measure.map_apply hm_y hs,
      ← lintegral_indicator_one (hm_y hs)]; rfl

private lemma integrable_norm_sq_wiener_inc (d : ℕ) (s t : unitInterval) (hst : s ≤ t) :
    Integrable (fun w : Fin d → C(unitInterval, ℝ) ↦
        ‖euclideanWienerPath d w t - euclideanWienerPath d w s‖ ^ 2) (euclideanWienerMeasure d) ∧
    (∫ w : Fin d → C(unitInterval, ℝ),
        ‖euclideanWienerPath d w t - euclideanWienerPath d w s‖ ^ 2 ∂euclideanWienerMeasure d) =
      (d : ℝ) * ((t : ℝ) - (s : ℝ)) := by
  let W := (stdWienerMeasure : Measure C(unitInterval, ℝ))
  let v : ℝ≥0 := ⟨(t : ℝ) - (s : ℝ), sub_nonneg.mpr hst⟩
  have hlaw : HasLaw (fun γ : C(unitInterval, ℝ) ↦ γ t - γ s) (gaussianReal 0 v) W := by
    convert hasLaw_sub_eval_wienerMeasure 1 hst using 2; exact (one_mul v).symm
  have hinc_m : Measurable (fun γ : C(unitInterval, ℝ) ↦ γ t - γ s) := by fun_prop
  have hcoord : ∀ i : Fin d,
      MemLp (fun w : Fin d → C(unitInterval, ℝ) ↦ w i t - w i s) 2 (euclideanWienerMeasure d) :=
    fun i ↦ ((memLp_id_gaussianReal 2).comp_measurePreserving
      (hlaw.measurePreserving hinc_m)).comp_measurePreserving
        (measurePreserving_eval (fun _ : Fin d ↦ W) i)
  have hnorm_sq : ∀ w : Fin d → C(unitInterval, ℝ),
      ‖euclideanWienerPath d w t - euclideanWienerPath d w s‖ ^ 2 =
        ∑ i : Fin d, (w i t - w i s) ^ 2 := fun w ↦ by
    rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs]
  simp_rw [hnorm_sq]
  refine ⟨integrable_finsetSum Finset.univ fun i _ ↦ (hcoord i).integrable_sq, ?_⟩
  rw [integral_finsetSum Finset.univ fun i _ ↦ (hcoord i).integrable_sq]
  have hc_int : ∀ i : Fin d,
      (∫ w : Fin d → C(unitInterval, ℝ), (w i t - w i s) ^ 2 ∂euclideanWienerMeasure d) =
        (t : ℝ) - (s : ℝ) := fun i ↦ by
    rw [euclideanWienerMeasure_def, integral_comp_mp (measurePreserving_eval (fun _ : Fin d ↦ W) i)
        (hinc_m.pow_const 2).aestronglyMeasurable,
      integral_comp_mp (hlaw.measurePreserving hinc_m) (continuous_pow 2).aestronglyMeasurable,
      TauCeti.Probability.integral_sq_gaussianReal 0 v]; simp; rfl
  simp [hc_int]; ring

private lemma discrete_gronwall {a : ℕ → ℝ} {r c : ℝ} (hr : 0 ≤ r) (hc : 0 ≤ c)
    (ha0 : a 0 = 0) (hstep : ∀ k, a (k + 1) ≤ (1 + r) * a k + c) :
    ∀ k : ℕ, a k ≤ Real.exp ((k : ℝ) * r) * (k : ℝ) * c := by
  intro k; induction k with
  | zero => simp [ha0]
  | succ k ih =>
    have hb := (mul_le_mul_of_nonneg_left ih (by linarith)).trans
      (mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp r] :
        1 + r ≤ Real.exp r) (by positivity))
    have hc_le := le_mul_of_one_le_left hc
      (Real.one_le_exp (by positivity : 0 ≤ ((k + 1 : ℕ) : ℝ) * r))
    have hexp_mul : Real.exp r * (Real.exp ((k : ℝ) * r) * (k : ℝ) * c) =
        Real.exp (((k + 1 : ℕ) : ℝ) * r) * (k : ℝ) * c := by
      rw [← mul_assoc (Real.exp r), ← mul_assoc (Real.exp r), ← Real.exp_add]
      congr 3; push_cast; ring
    have hlast : Real.exp (((k + 1 : ℕ) : ℝ) * r) * (k : ℝ) * c +
        Real.exp (((k + 1 : ℕ) : ℝ) * r) * c =
        Real.exp (((k + 1 : ℕ) : ℝ) * r) * ((k + 1 : ℕ) : ℝ) * c := by push_cast; ring
    linarith [hstep k]

private lemma integrable_emState_sq {d N : ℕ}
    {gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {K : ℝ≥0}
    (hlip : LipschitzWith K gradU) (x₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    Integrable (fun w ↦ ‖emState N gradU x₀ w k‖ ^ 2) (euclideanWienerMeasure d) := by
  let h : ℝ := 1 / (N : ℝ); induction k with
  | zero => simp [emState_zero]
  | succ k ih =>
    have hinc := (integrable_norm_sq_wiener_inc d (emGridTime N k)
      (emGridTime N (k + 1)) (emGridTime_mono (Nat.le_succ k))).1
    refine integrable_nonneg_of_le
      ((measurable_emState N hlip.continuous.measurable x₀
        (k + 1)).norm.pow_const 2).aestronglyMeasurable
      ((((ih.const_mul (1 + 2 * (K : ℝ) ^ 2 * h ^ 2)).add
        (integrable_const (2 * h ^ 2 * ‖gradU 0‖ ^ 2))).add (hinc.const_mul 2)).const_mul 3)
      (fun _ ↦ sq_nonneg _) fun w ↦ ?_
    have h1 := norm_add_le (emState N gradU x₀ w k - h • gradU (emState N gradU x₀ w k))
      (Real.sqrt 2 • (euclideanWienerPath d w (emGridTime N (k + 1)) -
        euclideanWienerPath d w (emGridTime N k)))
    have h2 := norm_sub_le (emState N gradU x₀ w k) (h • gradU (emState N gradU x₀ w k))
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg 2)] at h1
    rw [norm_smul, Real.norm_of_nonneg (by positivity)] at h2
    set n₁ := ‖emState N gradU x₀ w k‖; set n₂ := h * ‖gradU (emState N gradU x₀ w k)‖
    set n₃ := Real.sqrt 2 * ‖euclideanWienerPath d w (emGridTime N (k + 1)) -
      euclideanWienerPath d w (emGridTime N k)‖
    have hsq1 := (pow_le_pow_left₀ (norm_nonneg _) (by rw [emState_succ, ulaStep_def]; linarith :
      ‖emState N gradU x₀ w (k + 1)‖ ≤ n₁ + n₂ + n₃) 2).trans (sq_sum_three_le n₁ n₂ n₃)
    have hnl := mul_le_mul_of_nonneg_left (norm_add_lip_le hlip (emState N gradU x₀ w k))
      (by positivity : 0 ≤ h)
    have hsq2 : n₂ ^ 2 ≤ 2 * h ^ 2 * ‖gradU 0‖ ^ 2 + 2 * (K : ℝ) ^ 2 * h ^ 2 * n₁ ^ 2 := by
      have ha := pow_le_pow_left₀ (by dsimp [n₂]; positivity)
        (by nlinarith : n₂ ≤ h * ‖gradU 0‖ + h * ((K : ℝ) * n₁)) 2
      nlinarith [sq_nonneg (h * ‖gradU 0‖ - h * ((K : ℝ) * n₁))]
    have hsq3 : n₃ ^ 2 = 2 * ‖euclideanWienerPath d w (emGridTime N (k + 1)) -
        euclideanWienerPath d w (emGridTime N k)‖ ^ 2 := by
      dsimp [n₃]; rw [mul_pow, Real.sq_sqrt zero_le_two]
    change ‖emState N gradU x₀ w (k + 1)‖ ^ 2 ≤ 3 * (((1 + 2 * (K : ℝ) ^ 2 * h ^ 2) * n₁ ^ 2 +
      2 * h ^ 2 * ‖gradU 0‖ ^ 2) + 2 * ‖euclideanWienerPath d w (emGridTime N (k + 1)) -
        euclideanWienerPath d w (emGridTime N k)‖ ^ 2); linarith

private lemma em_one_step_pt_bound {d : ℕ}
    {gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {K : ℝ≥0}
    (hlip : LipschitzWith K gradU) (X : C(unitInterval, EuclideanSpace ℝ (Fin d)))
    (e_prev x_em : EuclideanSpace ℝ (Fin d)) {tk tk1 : unitInterval} {h : ℝ}
    (hh_pos : 0 < h) (hh_le_one : h ≤ 1)
    (htk_le : (tk : ℝ) ≤ (tk1 : ℝ)) (hdt : (tk1 : ℝ) - (tk : ℝ) = h)
    (heq : x_em = e_prev + ∫ s in (tk : ℝ)..(tk1 : ℝ),
      (gradU (X (clampUnitInterval s)) - gradU (e_prev + X tk))) :
    ‖x_em‖ ^ 2 ≤ (1 + (3 * (K : ℝ) + (K : ℝ) ^ 2) * h) * ‖e_prev‖ ^ 2 +
        ((K : ℝ) * (1 + (K : ℝ)) ^ 2 + (K : ℝ) ^ 2) *
          ∫ s in (tk : ℝ)..(tk1 : ℝ), ‖X (clampUnitInterval s) - X tk‖ ^ 2 := by
  set I := ∫ s in (tk : ℝ)..(tk1 : ℝ), (gradU (X (clampUnitInterval s)) - gradU (e_prev + X tk))
  set J := ∫ s in (tk : ℝ)..(tk1 : ℝ), ‖X (clampUnitInterval s) - X tk‖
  set B := ∫ s in (tk : ℝ)..(tk1 : ℝ), ‖X (clampUnitInterval s) - X tk‖ ^ 2
  have hcX : Continuous (fun r : ℝ ↦ ‖X (clampUnitInterval r) - X tk‖) := by fun_prop
  have hI_tri : ‖I‖ ≤ (K : ℝ) * h * ‖e_prev‖ + (K : ℝ) * J := by
    have h2 : ∫ s in (tk : ℝ)..(tk1 : ℝ),
          ‖gradU (X (clampUnitInterval s)) - gradU (e_prev + X tk)‖ ≤
        ∫ s in (tk : ℝ)..(tk1 : ℝ),
          ((K : ℝ) * ‖e_prev‖ + (K : ℝ) * ‖X (clampUnitInterval s) - X tk‖) := by
      refine intervalIntegral.integral_mono_on htk_le
        (((hlip.continuous.comp (X.continuous.comp continuous_clampUnitInterval)).sub
          continuous_const).norm.intervalIntegrable _ _)
        ((continuous_const.add (continuous_const.mul hcX)).intervalIntegrable _ _) fun s _ ↦ ?_
      have hl : ‖gradU (X (clampUnitInterval s)) - gradU (e_prev + X tk)‖ ≤
          (K : ℝ) * ‖X (clampUnitInterval s) - (e_prev + X tk)‖ := by
        simpa [dist_eq_norm] using hlip.dist_le_mul (X (clampUnitInterval s)) (e_prev + X tk)
      have htri : ‖X (clampUnitInterval s) - (e_prev + X tk)‖ ≤
          ‖e_prev‖ + ‖X (clampUnitInterval s) - X tk‖ := by
        rw [show X (clampUnitInterval s) - (e_prev + X tk) =
          (X (clampUnitInterval s) - X tk) - e_prev from by abel]
        linarith [norm_sub_le (X (clampUnitInterval s) - X tk) e_prev]
      exact hl.trans (by nlinarith [K.coe_nonneg])
    rw [intervalIntegral_const_add_mul hcX, hdt] at h2
    exact (intervalIntegral.norm_integral_le_integral_norm htk_le).trans (h2.trans_eq (by ring))
  have hJ_sq : J ^ 2 ≤ h * B := by simpa [hdt] using sq_intervalIntegral_shift_le hcX htk_le
  have hsq_le := pow_le_pow_left₀ (norm_nonneg _)
    (by linarith [norm_add_le e_prev I] :
      ‖e_prev + I‖ ≤ (1 + (K : ℝ) * h) * ‖e_prev‖ + (K : ℝ) * J) 2
  have hcross : 2 * ((1 + (K : ℝ) * h) * ‖e_prev‖) * ((K : ℝ) * J) ≤
      (K : ℝ) * h * ‖e_prev‖ ^ 2 + (K : ℝ) * (1 + (K : ℝ) * h) ^ 2 / h * J ^ 2 := by
    have h1 : (K : ℝ) * h * ‖e_prev‖ ^ 2 + (K : ℝ) * (1 + (K : ℝ) * h) ^ 2 / h * J ^ 2 -
        2 * ((1 + (K : ℝ) * h) * ‖e_prev‖) * ((K : ℝ) * J) =
        ((K : ℝ) / h) * (h * ‖e_prev‖ - (1 + (K : ℝ) * h) * J) ^ 2 := by
      field_simp [hh_pos.ne']; ring
    linarith [show 0 ≤ ((K : ℝ) / h) * (h * ‖e_prev‖ - (1 + (K : ℝ) * h) * J) ^ 2 from
      by positivity]
  have hJ_elim : ((K : ℝ) * (1 + (K : ℝ) * h) ^ 2 / h + (K : ℝ) ^ 2) * J ^ 2 ≤
      ((K : ℝ) * (1 + (K : ℝ) * h) ^ 2 + (K : ℝ) ^ 2 * h) * B :=
    (mul_le_mul_of_nonneg_left hJ_sq (by positivity)).trans_eq (by field_simp [hh_pos.ne'])
  have hK_e : (1 + (K : ℝ) * h) ^ 2 + (K : ℝ) * h ≤ 1 + (3 * (K : ℝ) + (K : ℝ) ^ 2) * h := by
    nlinarith [sq_nonneg (K : ℝ), show h ^ 2 ≤ h from by nlinarith [hh_pos.le, hh_le_one]]
  have hK_B : (K : ℝ) * (1 + (K : ℝ) * h) ^ 2 + (K : ℝ) ^ 2 * h ≤
      (K : ℝ) * (1 + (K : ℝ)) ^ 2 + (K : ℝ) ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + (K : ℝ) * h)
      (by nlinarith [K.coe_nonneg, hh_le_one] : 1 + (K : ℝ) * h ≤ 1 + (K : ℝ)) 2
    nlinarith [K.coe_nonneg, sq_nonneg (K : ℝ), hh_le_one]
  have h2 := mul_le_mul_of_nonneg_right hK_e (sq_nonneg ‖e_prev‖)
  have h3 := mul_le_mul_of_nonneg_right hK_B
    (intervalIntegral.integral_nonneg htk_le fun _ _ ↦ sq_nonneg _ : 0 ≤ B)
  change ‖x_em‖ ^ 2 ≤ _ + _ * B; rw [heq]; linarith

private lemma overdamped_path_sub {d : ℕ}
    {gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {K : ℝ≥0}
    (hlip : LipschitzWith K gradU) (x₀ : EuclideanSpace ℝ (Fin d))
    (w : Fin d → C(unitInterval, ℝ)) (t₁ t₂ : unitInterval) :
    let X := overdampedLangevinPath (-gradU) (Real.sqrt 2) x₀ w
    X t₂ - X t₁ = -(∫ r in (t₁ : ℝ)..(t₂ : ℝ), gradU (X (clampUnitInterval r))) +
      Real.sqrt 2 • (euclideanWienerPath d w t₂ - euclideanWienerPath d w t₁) := by
  intro X; have hblip : LipschitzWith K (-gradU) := hlip.neg
  have hsol := solvesOverdampedLangevin_overdampedLangevinPath hblip (Real.sqrt 2) x₀ w
  have hint : ∀ t : unitInterval, IntervalIntegrable
      (fun r ↦ (-gradU) (X (clampUnitInterval r))) volume 0 (t : ℝ) := fun t ↦
    (hblip.continuous.comp (X.continuous.comp
      continuous_clampUnitInterval)).intervalIntegrable _ _
  rw [hsol.eq_at t₂, hsol.eq_at t₁, show ∀ (a₁ a₂ b₁ b₂ c₁ c₂ : EuclideanSpace ℝ (Fin d)),
      ((a₁ + b₁) + Real.sqrt 2 • (c₁ - a₂)) - ((a₁ + b₂) + Real.sqrt 2 • (c₂ - a₂)) =
        (b₁ - b₂) + Real.sqrt 2 • (c₁ - c₂) from fun _ _ _ _ _ _ ↦ by
      rw [smul_sub, smul_sub, smul_sub]; abel,
    intervalIntegral.integral_interval_sub_left (hint t₂) (hint t₁)]; simp

private lemma intervalIntegral_lip_norm_sq_le {d : ℕ}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {K : ℝ≥0}
    (hb : LipschitzWith K b) (X : C(unitInterval, EuclideanSpace ℝ (Fin d)))
    {a r c : ℝ} (har : a ≤ r) (hrc : r ≤ c) :
    (∫ s in a..r, ‖b (X (clampUnitInterval s))‖) ^ 2 ≤ (c - a) *
      (2 * ‖b 0‖ ^ 2 * (c - a) +
        2 * (K : ℝ) ^ 2 * ∫ s in a..c, ‖X (clampUnitInterval s)‖ ^ 2) := by
  have hbX := hb.continuous.comp (X.continuous.comp continuous_clampUnitInterval)
  have hcX2 : Continuous (fun s : ℝ ↦ ‖X (clampUnitInterval s)‖ ^ 2) := by fun_prop
  have hi_c : Continuous
      (fun s : ℝ ↦ 2 * ‖b 0‖ ^ 2 + 2 * (K : ℝ) ^ 2 * ‖X (clampUnitInterval s)‖ ^ 2) := by
    fun_prop
  have hmono : (∫ s in a..r, ‖b (X (clampUnitInterval s))‖ ^ 2) ≤
      2 * ‖b 0‖ ^ 2 * (c - a) + 2 * (K : ℝ) ^ 2 * ∫ s in a..c, ‖X (clampUnitInterval s)‖ ^ 2 := by
    refine ((intervalIntegral.integral_mono_on har
        (((continuous_norm.comp hbX).pow 2).intervalIntegrable _ _)
        (hi_c.intervalIntegrable _ _) fun s _ ↦ ?_).trans
      (intervalIntegral.integral_mono_interval le_rfl har hrc
        (Filter.Eventually.of_forall fun _ ↦ by positivity)
        (hi_c.intervalIntegrable _ _))).trans_eq (intervalIntegral_const_add_mul hcX2)
    have htri := norm_add_lip_le hb (X (clampUnitInterval s))
    change ‖b (X (clampUnitInterval s))‖ ^ 2 ≤ _
    nlinarith [norm_nonneg (b (X (clampUnitInterval s))), norm_nonneg (b 0),
      norm_nonneg (X (clampUnitInterval s)), K.coe_nonneg,
      sq_nonneg (‖b 0‖ - (K : ℝ) * ‖X (clampUnitInterval s)‖)]
  exact (sq_intervalIntegral_shift_le (continuous_norm.comp hbX) har).trans
    (mul_le_mul (by linarith) hmono
      (intervalIntegral.integral_nonneg har fun _ _ ↦ sq_nonneg _) (by linarith))

private lemma continuous_wiener_inc_sq_uncurry (d : ℕ) (tk : unitInterval) :
    Continuous (Function.uncurry fun (w : Fin d → C(unitInterval, ℝ)) (s : ℝ) ↦
      ‖euclideanWienerPath d w (clampUnitInterval s) - euclideanWienerPath d w tk‖ ^ 2) :=
  (((continuous_euclideanWienerPath_uncurry d).comp (continuous_fst.prodMk
    (continuous_clampUnitInterval.comp continuous_snd))).sub
    ((continuous_euclideanWienerPath_uncurry d).comp
      (continuous_fst.prodMk continuous_const))).norm.pow 2

private lemma overdamped_inc_fubini_le {d : ℕ}
    {gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {K : ℝ≥0}
    (hlip : LipschitzWith K gradU) (x₀ : EuclideanSpace ℝ (Fin d))
    {tk tk1 : unitInterval} {h M₂ : ℝ} (htk_le : (tk : ℝ) ≤ (tk1 : ℝ))
    (hdt : (tk1 : ℝ) - (tk : ℝ) = h) (hh_pos : 0 < h) (hh_le_one : h ≤ 1)
    (hX_sq_int : ∀ t : unitInterval,
      Integrable (fun w ↦ ‖overdampedLangevinPath (-gradU) (Real.sqrt 2) x₀ w t‖ ^ 2)
        (euclideanWienerMeasure d) ∧
      (∫ w, ‖overdampedLangevinPath (-gradU) (Real.sqrt 2) x₀ w t‖ ^ 2
        ∂euclideanWienerMeasure d) ≤ M₂) :
    let X := overdampedLangevinPath (-gradU) (Real.sqrt 2) x₀
    let B_w : (Fin d → C(unitInterval, ℝ)) → ℝ := fun w ↦
      ∫ s in (tk : ℝ)..(tk1 : ℝ), ‖X w (clampUnitInterval s) - X w tk‖ ^ 2
    Integrable B_w (euclideanWienerMeasure d) ∧
    (∫ w, B_w w ∂euclideanWienerMeasure d) ≤
      (6 * M₂ * (K : ℝ) ^ 2 + 6 * ‖gradU 0‖ ^ 2 + 6 * (d : ℝ)) * h ^ 2 := by
  intro X B_w; have hblip : LipschitzWith K (-gradU) := hlip.neg
  let g₁ : (Fin d → C(unitInterval, ℝ)) → ℝ := fun w ↦
    ∫ r in (tk : ℝ)..(tk1 : ℝ), (‖gradU 0‖ ^ 2 + (K : ℝ) ^ 2 * ‖X w (clampUnitInterval r)‖ ^ 2)
  let g₂ : (Fin d → C(unitInterval, ℝ)) → ℝ := fun w ↦
    ∫ s in (tk : ℝ)..(tk1 : ℝ),
      ‖euclideanWienerPath d w (clampUnitInterval s) - euclideanWienerPath d w tk‖ ^ 2
  have hcont_X : Continuous (Function.uncurry fun (w : Fin d → C(unitInterval, ℝ)) (r : ℝ) ↦
      X w (clampUnitInterval r)) :=
    ((continuous_overdampedLangevinPath hblip (Real.sqrt 2)).comp
      (continuous_const.prodMk continuous_fst)).eval
      (continuous_clampUnitInterval.comp continuous_snd)
  have hX_inc_pt : ∀ w (s : ℝ), s ∈ Icc (tk : ℝ) (tk1 : ℝ) →
      ‖X w (clampUnitInterval s) - X w tk‖ ^ 2 ≤ 6 * h * g₁ w + 6 *
        ‖euclideanWienerPath d w (clampUnitInterval s) - euclideanWienerPath d w tk‖ ^ 2 :=
    fun w s hs ↦ by
      have hmem : s ∈ Icc (0 : ℝ) 1 := ⟨(unitInterval.nonneg tk).trans hs.1,
        hs.2.trans (unitInterval.le_one tk1)⟩
      let ts : unitInterval := ⟨s, hmem⟩
      have hts : clampUnitInterval s = ts := by ext; exact coe_clampUnitInterval_of_mem hmem
      have hnorm_s : ‖X w ts - X w tk‖ ≤
          (∫ r in (tk : ℝ)..(ts : ℝ), ‖gradU (X w (clampUnitInterval r))‖) +
            Real.sqrt 2 * ‖euclideanWienerPath d w ts - euclideanWienerPath d w tk‖ := by
        rw [overdamped_path_sub hlip x₀ w tk ts]
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_neg]; exact intervalIntegral.norm_integral_le_integral_norm hs.1
        · rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
      have hcs_s := intervalIntegral_lip_norm_sq_le hlip (X w) hs.1 hs.2
      have hg1_eq : 2 * ‖gradU 0‖ ^ 2 * h + 2 * (K : ℝ) ^ 2 *
          ∫ r in (tk : ℝ)..(tk1 : ℝ), ‖X w (clampUnitInterval r)‖ ^ 2 = 2 * g₁ w := by
        dsimp [g₁]; rw [intervalIntegral_const_add_mul (by fun_prop), hdt]; ring
      rw [hdt, hg1_eq] at hcs_s
      have hsq_2 : ‖X w ts - X w tk‖ ^ 2 ≤
          2 * (∫ r in (tk : ℝ)..(ts : ℝ), ‖gradU (X w (clampUnitInterval r))‖) ^ 2 +
          4 * ‖euclideanWienerPath d w ts - euclideanWienerPath d w tk‖ ^ 2 := by
        have h2 := pow_le_pow_left₀ (norm_nonneg _) hnorm_s 2
        nlinarith [Real.sq_sqrt zero_le_two, sq_nonneg
          ((∫ r in (tk : ℝ)..(ts : ℝ), ‖gradU (X w (clampUnitInterval r))‖) -
            Real.sqrt 2 * ‖euclideanWienerPath d w ts - euclideanWienerPath d w tk‖)]
      have hg1_nn : 0 ≤ h * g₁ w := mul_nonneg hh_pos.le
        (intervalIntegral.integral_nonneg htk_le fun _ _ ↦ by positivity)
      rw [hts]; linarith [sq_nonneg ‖euclideanWienerPath d w ts - euclideanWienerPath d w tk‖]
  have hB_w_bound : ∀ w, B_w w ≤ 6 * h ^ 2 * g₁ w + 6 * g₂ w := fun w ↦ by
    have hc2 : Continuous fun s : ℝ ↦
        ‖euclideanWienerPath d w (clampUnitInterval s) - euclideanWienerPath d w tk‖ ^ 2 := by
      fun_prop
    have hm := intervalIntegral.integral_mono_on (μ := volume) htk_le
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      ((continuous_const.add (continuous_const.mul hc2)).intervalIntegrable _ _) (hX_inc_pt w)
    change B_w w ≤ ∫ u in (tk : ℝ)..(tk1 : ℝ), (6 * h * g₁ w +
      6 * ‖euclideanWienerPath d w (clampUnitInterval u) - euclideanWienerPath d w tk‖ ^ 2) at hm
    rw [intervalIntegral_const_add_mul hc2, hdt] at hm
    change B_w w ≤ _ + 6 * g₂ w at hm; linarith
  have hcont_g1 : Continuous (Function.uncurry fun w (r : ℝ) ↦
      ‖gradU 0‖ ^ 2 + (K : ℝ) ^ 2 * ‖X w (clampUnitInterval r)‖ ^ 2) :=
    continuous_const.add (continuous_const.mul (hcont_X.norm.pow 2))
  have hg₁_fub := wiener_fubini_intervalIntegral_eq
    (fun w (r : ℝ) ↦ ‖gradU 0‖ ^ 2 + (K : ℝ) ^ 2 * ‖X w (clampUnitInterval r)‖ ^ 2) htk_le
    hcont_g1 (fun _ _ ↦ by positivity) fun r _ ↦
      ⟨(integrable_const _).add ((hX_sq_int _).1.const_mul _), by
        rw [integral_add (integrable_const _) ((hX_sq_int _).1.const_mul _), integral_const,
          integral_const_mul, probReal_univ, one_smul]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hX_sq_int _).2 (sq_nonneg _))⟩
  have hg₂_fub := wiener_fubini_intervalIntegral_eq (C := (d : ℝ) * h)
    (fun w (s : ℝ) ↦ ‖euclideanWienerPath d w (clampUnitInterval s) -
      euclideanWienerPath d w tk‖ ^ 2) htk_le (continuous_wiener_inc_sq_uncurry d tk)
    (fun _ _ ↦ sq_nonneg _) fun s hs ↦ by
      have hmem : s ∈ Icc (0 : ℝ) 1 := ⟨(unitInterval.nonneg tk).trans hs.1.le,
        hs.2.trans (unitInterval.le_one tk1)⟩
      have hinc := integrable_norm_sq_wiener_inc d tk (clampUnitInterval s)
        (by change (tk : ℝ) ≤ _; rw [coe_clampUnitInterval_of_mem hmem]; exact hs.1.le)
      refine ⟨hinc.1, hinc.2.trans_le (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg d))⟩
      rw [coe_clampUnitInterval_of_mem hmem]; linarith [hs.2, hdt]
  have hB_int : Integrable B_w (euclideanWienerMeasure d) := by
    have hmeas_B : AEStronglyMeasurable B_w (euclideanWienerMeasure d) := by
      dsimp [B_w]; simp_rw [intervalIntegral.integral_of_le htk_le]
      exact ((hcont_X.sub ((continuous_overdampedLangevinPath hblip (Real.sqrt 2)).comp
        (continuous_const.prodMk continuous_fst) |>.eval continuous_const)).norm.pow
          2).aestronglyMeasurable.integral_prod_right'
    exact integrable_nonneg_of_le hmeas_B
      ((hg₁_fub.1.const_mul (6 * h ^ 2)).add (hg₂_fub.1.const_mul 6))
      (fun _ ↦ intervalIntegral.integral_nonneg htk_le fun _ _ ↦ sq_nonneg _) hB_w_bound
  have hmono := integral_lin2_le hB_int hg₁_fub.1 hg₂_fub.1 hB_w_bound
  have hg1_le : (∫ w, g₁ w ∂euclideanWienerMeasure d) ≤ (‖gradU 0‖ ^ 2 + (K : ℝ) ^ 2 * M₂) * h :=
    by simpa [g₁, hdt] using hg₁_fub.2
  have hg2_le : (∫ w, g₂ w ∂euclideanWienerMeasure d) ≤ (d : ℝ) * h ^ 2 := by
    have h2 := hg₂_fub.2; rw [hdt, mul_assoc, ← sq] at h2; exact h2
  have hM₂ : 0 ≤ M₂ := le_trans (integral_nonneg fun _ ↦ sq_nonneg _) (hX_sq_int 0).2
  have h1 := mul_le_mul_of_nonneg_left hg1_le (by positivity : 0 ≤ 6 * h ^ 2)
  have h2 := mul_le_mul_of_nonneg_left hg2_le (by positivity : 0 ≤ (6 : ℝ))
  have h3 := mul_le_mul_of_nonneg_left hh_le_one
    (by positivity : 0 ≤ 6 * (‖gradU 0‖ ^ 2 + (K : ℝ) ^ 2 * M₂) * h ^ 2)
  exact ⟨hB_int, by linarith⟩

private lemma integrable_norm_sq_overdamped {d : ℕ}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {K : ℝ≥0}
    (hb : LipschitzWith K b) (σ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (t : unitInterval) :
    Integrable (fun w ↦ ‖overdampedLangevinPath b σ x₀ w t‖ ^ 2) (euclideanWienerMeasure d) := by
  let K' : ℝ := 6 * (K : ℝ) ^ 2
  let A : ℝ → (Fin d → C(unitInterval, ℝ)) → ℝ := fun r w ↦ 3 * ‖x₀‖ ^ 2 + 6 * ‖b 0‖ ^ 2 +
    3 * σ ^ 2 * ‖euclideanWienerPath d w (clampUnitInterval r) - euclideanWienerPath d w 0‖ ^ 2
  have hA_int : ∀ r : ℝ, Integrable (A r) (euclideanWienerMeasure d) := fun r ↦
    (integrable_const _).add ((integrable_norm_sq_euclideanWienerPath_sub_zero d
      (clampUnitInterval r)).const_mul _)
  have hA_le : ∀ r : ℝ, (∫ w, A r w ∂euclideanWienerMeasure d) ≤
      3 * ‖x₀‖ ^ 2 + 6 * ‖b 0‖ ^ 2 + 3 * σ ^ 2 * (d : ℝ) := fun r ↦ by
    change (∫ w, (3 * ‖x₀‖ ^ 2 + 6 * ‖b 0‖ ^ 2) + 3 * σ ^ 2 *
      ‖euclideanWienerPath d w (clampUnitInterval r) - euclideanWienerPath d w 0‖ ^ 2
      ∂euclideanWienerMeasure d) ≤ _
    rw [integral_add (integrable_const _) ((integrable_norm_sq_euclideanWienerPath_sub_zero d
        (clampUnitInterval r)).const_mul _), integral_const, integral_const_mul, probReal_univ,
      one_smul, integral_norm_sq_euclideanWienerPath_sub_zero]
    nlinarith [mul_le_of_le_one_right (by positivity : 0 ≤ 3 * σ ^ 2 * (d : ℝ))
      (unitInterval.le_one (clampUnitInterval r))]
  have hFub := (wiener_fubini_intervalIntegral_eq (fun w r ↦ A r w) t.property.1
    (continuous_const.add (continuous_const.mul ((continuous_wiener_inc_sq_uncurry d 0).comp
      (continuous_fst.prodMk continuous_snd))))
    (fun _ _ ↦ by dsimp [A]; positivity) fun r _ ↦ ⟨hA_int r, hA_le r⟩).1
  refine integrable_nonneg_of_le
    (((continuous_eval_const t).comp ((continuous_overdampedLangevinPath hb σ).comp
      (continuous_const.prodMk continuous_id))).norm.pow 2).aestronglyMeasurable
    ((hA_int (t : ℝ)).add (hFub.const_mul (K' * Real.exp K'))) (fun _ ↦ sq_nonneg _) fun w ↦ ?_
  let X := overdampedLangevinPath b σ x₀ w; let u : ℝ → ℝ := fun r ↦ ‖X (clampUnitInterval r)‖ ^ 2
  have hu_le : ∀ r ∈ Icc (0 : ℝ) 1, u r ≤ A r w + K' * ∫ s in (0 : ℝ)..r, u s := fun r hr ↦ by
    let tr : unitInterval := ⟨r, hr⟩
    have htr : clampUnitInterval r = tr := by ext; exact coe_clampUnitInterval_of_mem hr
    have hcs := intervalIntegral_lip_norm_sq_le hb X hr.1 le_rfl; rw [sub_zero] at hcs
    have hint_sq : ‖∫ s in (0 : ℝ)..r, b (X (clampUnitInterval s))‖ ^ 2 ≤
        2 * ‖b 0‖ ^ 2 + 2 * (K : ℝ) ^ 2 * ∫ s in (0 : ℝ)..r, u s := by
      refine ((pow_le_pow_left₀ (norm_nonneg _) (intervalIntegral.norm_integral_le_integral_norm
        hr.1 (f := fun s ↦ b (X (clampUnitInterval s))) (μ := volume)) 2).trans hcs).trans ?_
      have hnn : 0 ≤ ∫ s in (0 : ℝ)..r, u s :=
        intervalIntegral.integral_nonneg hr.1 fun _ _ ↦ sq_nonneg _
      have hm := mul_le_mul hr.2 (by nlinarith [hr.1, hr.2, sq_nonneg ‖b 0‖] :
        2 * ‖b 0‖ ^ 2 * r + 2 * (K : ℝ) ^ 2 * ∫ s in (0 : ℝ)..r, u s ≤
          2 * ‖b 0‖ ^ 2 * 1 + 2 * (K : ℝ) ^ 2 * ∫ s in (0 : ℝ)..r, u s)
        (add_nonneg (mul_nonneg (by positivity) hr.1) (mul_nonneg (by positivity) hnn))
        zero_le_one; linarith
    have htri : ‖X tr‖ ≤ ‖x₀‖ + ‖∫ s in (0 : ℝ)..r, b (X (clampUnitInterval s))‖ +
        ‖σ • (euclideanWienerPath d w tr - euclideanWienerPath d w 0)‖ := by
      rw [(solvesOverdampedLangevin_overdampedLangevinPath hb σ x₀ w).eq_at tr]
      linarith [norm_add_le (x₀ + ∫ s in (0 : ℝ)..r, b (X (clampUnitInterval s)))
          (σ • (euclideanWienerPath d w tr - euclideanWienerPath d w 0)),
        norm_add_le x₀ (∫ s in (0 : ℝ)..r, b (X (clampUnitInterval s)))]
    have hsq := (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans (sq_sum_three_le _ _ _)
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hsq
    dsimp [u, A, K']; rw [htr]; linarith
  simpa [u, clampUnitInterval_coe] using gronwall_unit_exp (by dsimp [u]; fun_prop)
    (by dsimp [A]; fun_prop) (fun _ ↦ by dsimp [A]; positivity)
    (by dsimp [K']; positivity) hu_le t.property

private lemma em_step_err_eq {d N : ℕ} (hN : 1 ≤ N)
    {gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {K : ℝ≥0}
    (hlip : LipschitzWith K gradU) (x₀ : EuclideanSpace ℝ (Fin d))
    (w : Fin d → C(unitInterval, ℝ)) {k : ℕ} (hk : k + 1 ≤ N) :
    let tk := emGridTime N k; let tk1 := emGridTime N (k + 1)
    let X := overdampedLangevinPath (-gradU) (Real.sqrt 2) x₀ w
    emState N gradU x₀ w (k + 1) - X tk1 = (emState N gradU x₀ w k - X tk) +
      ∫ s in (tk : ℝ)..(tk1 : ℝ),
        (gradU (X (clampUnitInterval s)) - gradU ((emState N gradU x₀ w k - X tk) + X tk)) := by
  intro tk tk1 X
  have hdt : (tk1 : ℝ) - (tk : ℝ) = 1 / (N : ℝ) := by
    dsimp [tk, tk1]; rw [coe_emGridTime hN hk, coe_emGridTime hN (Nat.le_of_succ_le hk)]
    push_cast; ring
  have hX_diff := overdamped_path_sub hlip x₀ w tk tk1
  have hEM_diff : emState N gradU x₀ w (k + 1) - emState N gradU x₀ w k =
      -(∫ _ in (tk : ℝ)..(tk1 : ℝ), gradU (emState N gradU x₀ w k)) +
        Real.sqrt 2 • (euclideanWienerPath d w tk1 - euclideanWienerPath d w tk) := by
    rw [emState_succ, ulaStep_def, intervalIntegral.integral_const, hdt]
    change (emState N gradU x₀ w k - (1 / (N : ℝ)) • gradU (emState N gradU x₀ w k) +
      Real.sqrt 2 • (euclideanWienerPath d w tk1 - euclideanWienerPath d w tk)) -
      emState N gradU x₀ w k = _; abel
  have hint_sub : (∫ s in (tk : ℝ)..(tk1 : ℝ),
        gradU (X (clampUnitInterval s)) - gradU (emState N gradU x₀ w k)) =
      (∫ s in (tk : ℝ)..(tk1 : ℝ), gradU (X (clampUnitInterval s))) -
        ∫ _ in (tk : ℝ)..(tk1 : ℝ), gradU (emState N gradU x₀ w k) :=
    intervalIntegral.integral_sub ((hlip.continuous.comp (X.continuous.comp
      continuous_clampUnitInterval)).intervalIntegrable _ _) intervalIntegrable_const
  rw [show emState N gradU x₀ w k - X tk + X tk = emState N gradU x₀ w k from by abel, hint_sub,
    show emState N gradU x₀ w (k + 1) - X tk1 = (emState N gradU x₀ w k - X tk) +
      ((emState N gradU x₀ w (k + 1) - emState N gradU x₀ w k) - (X tk1 - X tk)) from by abel,
    hEM_diff, hX_diff]; abel

/-- Strong $L^2$ error bound between the $N$-step Euler--Maruyama iterate `emState N gradU x₀ w N`
and the exact unit-time overdamped Langevin SDE solution
`overdampedLangevinStep (-gradU) √2 x₀ w`. -/
theorem integral_norm_emState_sub_overdampedLangevinStep_sq_le {d N : ℕ} (hN : 1 ≤ N)
    {gradU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {K : ℝ≥0}
    (hlip : LipschitzWith K gradU) (x₀ : EuclideanSpace ℝ (Fin d)) :
    (∫ w, ‖emState N gradU x₀ w N -
        overdampedLangevinStep (-gradU) (Real.sqrt 2) x₀ w‖ ^ 2
      ∂euclideanWienerMeasure d) ≤
      (Real.exp (3 * (K : ℝ) + (K : ℝ) ^ 2) *
        (((K : ℝ) * (1 + (K : ℝ)) ^ 2 + (K : ℝ) ^ 2) *
          (6 * ((1 + 6 * (K : ℝ) ^ 2 * Real.exp (6 * (K : ℝ) ^ 2)) *
            (3 * ‖x₀‖ ^ 2 + 6 * ‖gradU 0‖ ^ 2 + 6 * (d : ℝ))) * (K : ℝ) ^ 2 +
              6 * ‖gradU 0‖ ^ 2 + 6 * (d : ℝ)))) / (N : ℝ) := by
  let b := -gradU; have hblip : LipschitzWith K b := hlip.neg
  let X := overdampedLangevinPath b (Real.sqrt 2) x₀; let h : ℝ := 1 / (N : ℝ)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hh_pos : 0 < h := by dsimp [h]; positivity
  have hh_le_one : h ≤ 1 := by dsimp [h]; exact (div_le_one hN_pos).mpr (by exact_mod_cast hN)
  let M₂ : ℝ := (1 + 6 * (K : ℝ) ^ 2 * Real.exp (6 * (K : ℝ) ^ 2)) *
    (3 * ‖x₀‖ ^ 2 + 6 * ‖gradU 0‖ ^ 2 + 6 * (d : ℝ))
  have hX_sq_int : ∀ t : unitInterval,
      Integrable (fun w ↦ ‖X w t‖ ^ 2) (euclideanWienerMeasure d) ∧
      (∫ w, ‖X w t‖ ^ 2 ∂euclideanWienerMeasure d) ≤ M₂ := fun t ↦ by
    have hb := integral_norm_sq_overdampedLangevinPath_le hblip (Real.sqrt 2) x₀ t
    rw [show ‖b 0‖ = ‖gradU 0‖ from norm_neg _, Real.sq_sqrt zero_le_two] at hb
    exact ⟨integrable_norm_sq_overdamped hblip (Real.sqrt 2) x₀ t,
      hb.trans_eq (by dsimp [M₂]; ring)⟩
  have herr_int : ∀ k : ℕ, Integrable (fun w ↦ ‖emState N gradU x₀ w k -
      X w (emGridTime N k)‖ ^ 2) (euclideanWienerMeasure d) := fun k ↦ by
    have hmX : Continuous (fun w : Fin d → C(unitInterval, ℝ) ↦ X w (emGridTime N k)) :=
      (continuous_eval_const _).comp ((continuous_overdampedLangevinPath hblip (Real.sqrt 2)).comp
        (continuous_const.prodMk continuous_id))
    exact integrable_nonneg_of_le (((measurable_emState N hlip.continuous.measurable x₀ k).sub
        hmX.measurable).norm.pow_const 2).aestronglyMeasurable (((integrable_emState_sq (N := N)
        hlip x₀ k).const_mul 2).add ((hX_sq_int (emGridTime N k)).1.const_mul 2))
      (fun _ ↦ sq_nonneg _) fun w ↦ by
      simpa [sub_eq_add_neg, norm_neg] using
        norm_add_sq_le (emState N gradU x₀ w k) (-X w (emGridTime N k))
  let a : ℕ → ℝ := fun k ↦
    ∫ w, ‖emState N gradU x₀ w k - X w (emGridTime N k)‖ ^ 2 ∂euclideanWienerMeasure d
  have ha0 : a 0 = 0 := by
    simp [a, emState_zero, emGridTime_zero, show ∀ w, X w 0 = x₀ from
      fun w ↦ overdampedLangevinPath_apply_zero hblip _ _ _]
  let C_inc : ℝ := 6 * M₂ * (K : ℝ) ^ 2 + 6 * ‖gradU 0‖ ^ 2 + 6 * (d : ℝ)
  let C' : ℝ := ((K : ℝ) * (1 + (K : ℝ)) ^ 2 + (K : ℝ) ^ 2) * C_inc
  have hstep_rec : ∀ k : ℕ, k + 1 ≤ N →
      a (k + 1) ≤ (1 + (3 * (K : ℝ) + (K : ℝ) ^ 2) * h) * a k + C' * h ^ 2 := fun k hk ↦ by
    let tk := emGridTime N k; let tk1 := emGridTime N (k + 1)
    have htk_le : (tk : ℝ) ≤ (tk1 : ℝ) := emGridTime_mono (Nat.le_succ k)
    have hdt : (tk1 : ℝ) - (tk : ℝ) = h := by
      dsimp [tk, tk1, h]; rw [coe_emGridTime hN hk, coe_emGridTime hN (Nat.le_of_succ_le hk)]
      push_cast; ring
    rcases overdamped_inc_fubini_le hlip x₀ htk_le hdt hh_pos hh_le_one hX_sq_int with
      ⟨hB_int, hB_exp⟩
    let c₂ : ℝ := (K : ℝ) * (1 + (K : ℝ)) ^ 2 + (K : ℝ) ^ 2
    have hmono := integral_lin2_le (herr_int (k + 1)) (herr_int k) hB_int fun w ↦
      em_one_step_pt_bound hlip (X w) (emState N gradU x₀ w k - X w tk)
        (emState N gradU x₀ w (k + 1) - X w tk1) hh_pos hh_le_one htk_le hdt
        (em_step_err_eq hN hlip x₀ w hk)
    have := mul_le_mul_of_nonneg_left hB_exp (show 0 ≤ c₂ from by dsimp [c₂]; positivity)
    change a (k + 1) ≤ _ * a k + c₂ * C_inc * h ^ 2; linarith
  let a_clamp : ℕ → ℝ := fun k ↦ if k ≤ N then a k else 0
  have ha_step : ∀ k : ℕ,
      a_clamp (k + 1) ≤ (1 + (3 * (K : ℝ) + (K : ℝ) ^ 2) * h) * a_clamp k + C' * h ^ 2 := by
    intro k; by_cases hk : k + 1 ≤ N
    · simp only [a_clamp, hk, ↓reduceIte, Nat.le_of_succ_le hk]; exact hstep_rec k hk
    · have ha_nn : 0 ≤ a_clamp k := by
        dsimp [a_clamp]; split_ifs
        · exact integral_nonneg fun _ ↦ sq_nonneg _
        · exact le_rfl
      simp only [a_clamp, hk, ↓reduceIte]
      exact add_nonneg (mul_nonneg (by positivity) ha_nn) (by dsimp [C', C_inc, M₂]; positivity)
  have hgron := discrete_gronwall (a := a_clamp) (r := (3 * (K : ℝ) + (K : ℝ) ^ 2) * h)
    (c := C' * h ^ 2) (by positivity) (by dsimp [C', C_inc, M₂]; positivity)
    (by simp [a_clamp, ha0]) ha_step N
  rw [show a_clamp N = a N from ite_eq_left_iff.mpr fun hn ↦ False.elim (hn le_rfl)] at hgron
  have heq_goal : a N = ∫ w, ‖emState N gradU x₀ w N -
      overdampedLangevinStep (-gradU) (Real.sqrt 2) x₀ w‖ ^ 2 ∂euclideanWienerMeasure d :=
    integral_congr_ae (Filter.Eventually.of_forall fun w ↦ by rw [emGridTime_self hN]; rfl)
  have hN1 : (N : ℝ) * ((3 * (K : ℝ) + (K : ℝ) ^ 2) * h) = 3 * (K : ℝ) + (K : ℝ) ^ 2 := by
    dsimp [h]; field_simp [hN_pos.ne']
  have hN2 : (N : ℝ) * (C' * h ^ 2) = C' / (N : ℝ) := by dsimp [h]; field_simp [hN_pos.ne']
  rw [← heq_goal]
  calc a N ≤ Real.exp ((N : ℝ) * ((3 * (K : ℝ) + (K : ℝ) ^ 2) * h)) * (N : ℝ) * (C' * h ^ 2) :=
        hgron
    _ = Real.exp (3 * (K : ℝ) + (K : ℝ) ^ 2) * (C' / (N : ℝ)) := by rw [hN1, mul_assoc, hN2]
    _ = _ := by dsimp [C', C_inc, M₂]; ring

end EulerMaruyama

end ProbabilityTheory
