module

public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.MeasureTheory.Integral.SchurTest

/-!
# Right-Sided Riemann–Liouville and Caputo Fractional Calculus, $L^2$ Duality, and Caputo IBP

Develops right-sided Riemann–Liouville and Caputo fractional operators on real normed spaces,
causal Young convolution and $L^p(0, T)$ / $L^2(0, T)$ fractional integral boundedness,
almost-everywhere fractional semigroup and injectivity laws on $L^2(0, T; E)$, Hilbert-space
Fubini fractional adjointness, and $C^1([0, T], H)$ Caputo integration by parts.

## Main declarations

- `MeasureTheory.timeReversal`, `MeasureTheory.rightRiemannLiouvilleIntegral`,
  `MeasureTheory.RightRiemannLiouvilleIntegrable`, `MeasureTheory.rightRiemannLiouvilleDeriv`,
  `MeasureTheory.rightCaputoDeriv`: time-reversal involution and right-sided Riemann–Liouville and
  Caputo fractional operators.
- `MeasureTheory.rightRiemannLiouvilleIntegral_eq_riemannLiouvilleIntegral_timeReversal`,
  `MeasureTheory.rightCaputoDeriv_eq_caputoDeriv_timeReversal`,
  `MeasureTheory.continuousOn_rightRiemannLiouvilleIntegral`,
  `MeasureTheory.rightRiemannLiouvilleIntegral_rightRiemannLiouvilleIntegral`: time-reversal
  duality, continuity, Euler Beta power rules, and fractional semigroup identity.
- `MeasureTheory.MemLp.causalConv_Ioo`, `MeasureTheory.integral_norm_sq_causalConv_le`,
  `MeasureTheory.MemLp.riemannLiouvilleIntegral_Ioo`,
  `MeasureTheory.MemLp.rightRiemannLiouvilleIntegral`,
  `MeasureTheory.riemannLiouvilleIntegral_riemannLiouvilleIntegral_ae`,
  `MeasureTheory.ae_eq_zero_of_riemannLiouvilleIntegral_ae_eq_zero`,
  `MeasureTheory.integral_inner_riemannLiouvilleIntegral_Ioo_eq`,
  `MeasureTheory.integral_inner_caputoDeriv_sub_rightCaputoDeriv`: causal Young $L^p$/$L^2$
  estimates, $L^2$ fractional integral boundedness, a.e. semigroup and injectivity, Fubini
  fractional adjointness, and $C^1([0, T], H)$ Caputo integration by parts.

## References

* Kedarnath Buda, B. V. Rathish Kumar, Anil Rathi, *Nash Equilibrium of Bi-objective Optimal
  Control of Fractional Space-Time Parabolic PDE*, arXiv:2512.07327 (2025) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped ContDiff ENNReal NNReal Topology

namespace MeasureTheory

/-! ### Part 1: Right-Sided Riemann–Liouville and Caputo Fractional Calculus -/

/-- Time-reversal involution $(\mathcal{R}_T f)(t) = f(T - t)$ anchored at $T \in \mathbb{R}$. -/
def timeReversal {E : Type*} (T : ℝ) (f : ℝ → E) (t : ℝ) : E := f (T - t)

/-- Definitional unfolding of `MeasureTheory.timeReversal`. -/
lemma timeReversal_def {E : Type*} (T : ℝ) (f : ℝ → E) (t : ℝ) :
    timeReversal T f t = f (T - t) := rfl

/-- Pointwise evaluation of `MeasureTheory.timeReversal`. -/
@[simp, grind =] theorem timeReversal_apply {E : Type*} (T : ℝ) (f : ℝ → E) (t : ℝ) :
    timeReversal T f t = f (T - t) := rfl

/-- `timeReversal T` is an involution on functions `ℝ → E`. -/
@[simp] theorem timeReversal_timeReversal {E : Type*} (T : ℝ) (f : ℝ → E) :
    timeReversal T (timeReversal T f) = f := by ext t; simp

section RightFractionalDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Derivative of a time-reversed function: $(\mathcal{R}_T f)'(t) = -f'(T - t)$. -/
theorem deriv_timeReversal (T : ℝ) (f : ℝ → E) (t : ℝ) :
    deriv (timeReversal T f) t = -deriv f (T - t) := by
  have hsub : HasDerivAt (fun s : ℝ ↦ T - s) (-1) t := by
    have h0 := (hasDerivAt_const t T).sub (hasDerivAt_id' t); rwa [zero_sub] at h0
  by_cases hdf : DifferentiableAt ℝ f (T - t)
  · have hcomp := hdf.hasDerivAt.scomp t hsub
    rw [neg_smul, one_smul] at hcomp; exact hcomp.deriv
  · have hd_rev : ¬ DifferentiableAt ℝ (timeReversal T f) t := fun h ↦ hdf <| by
      have hcomp : DifferentiableAt ℝ ((timeReversal T f) ∘ fun s ↦ T - s) (T - t) :=
        DifferentiableAt.comp (T - t) (by simpa [sub_sub_cancel] using h)
          ((differentiableAt_const T).sub differentiableAt_id)
      rwa [show ((timeReversal T f) ∘ fun s ↦ T - s) = f by ext s; simp] at hcomp
    rw [deriv_zero_of_not_differentiableAt hd_rev, deriv_zero_of_not_differentiableAt hdf, neg_zero]

/-- Right-sided Riemann–Liouville fractional integral
$(I_{b^-}^\alpha f)(x) =
\int_{(x, b)} \frac{(t - x)^{\alpha - 1}}{\Gamma(\alpha)} f(t)\,\mathrm{d}t$. -/
noncomputable def rightRiemannLiouvilleIntegral (α b : ℝ) (f : ℝ → E) (x : ℝ) : E :=
  ∫ t in Ioo x b, ((t - x) ^ (α - 1) / Real.Gamma α) • f t

/-- Definitional unfolding of `MeasureTheory.rightRiemannLiouvilleIntegral`. -/
lemma rightRiemannLiouvilleIntegral_def (α b : ℝ) (f : ℝ → E) (x : ℝ) :
    rightRiemannLiouvilleIntegral α b f x =
      ∫ t in Ioo x b, ((t - x) ^ (α - 1) / Real.Gamma α) • f t := rfl

/-- Integrability predicate for the right-sided Riemann–Liouville fractional integral. -/
def RightRiemannLiouvilleIntegrable (α b : ℝ) (f : ℝ → E) (x : ℝ) : Prop :=
  IntegrableOn (fun t ↦ ((t - x) ^ (α - 1) / Real.Gamma α) • f t) (Ioo x b)

/-- Unfolding equivalence for `MeasureTheory.RightRiemannLiouvilleIntegrable`. -/
@[simp, grind =] theorem rightRiemannLiouvilleIntegrable_iff {α b : ℝ} {f : ℝ → E} {x : ℝ} :
    RightRiemannLiouvilleIntegrable α b f x ↔
      IntegrableOn (fun t ↦ ((t - x) ^ (α - 1) / Real.Gamma α) • f t) (Ioo x b) := Iff.rfl

/-- Right-sided Riemann–Liouville fractional derivative
$(D_{b^-}^\alpha f)(x) = -\frac{\mathrm{d}}{\mathrm{d}x}(I_{b^-}^{1 - \alpha} f)(x)$. -/
noncomputable def rightRiemannLiouvilleDeriv (α b : ℝ) (f : ℝ → E) (x : ℝ) : E :=
  -deriv (rightRiemannLiouvilleIntegral (1 - α) b f) x

/-- Definitional unfolding of `MeasureTheory.rightRiemannLiouvilleDeriv`. -/
lemma rightRiemannLiouvilleDeriv_def (α b : ℝ) (f : ℝ → E) (x : ℝ) :
    rightRiemannLiouvilleDeriv α b f x = -deriv (rightRiemannLiouvilleIntegral (1 - α) b f) x := rfl

/-- Right-sided Caputo fractional derivative
$({}^C D_{b^-}^\alpha f)(x) = -(I_{b^-}^{1 - \alpha} f')(x)$. -/
noncomputable def rightCaputoDeriv (α b : ℝ) (f : ℝ → E) (x : ℝ) : E :=
  -rightRiemannLiouvilleIntegral (1 - α) b (deriv f) x

/-- Definitional unfolding of `MeasureTheory.rightCaputoDeriv`. -/
lemma rightCaputoDeriv_def (α b : ℝ) (f : ℝ → E) (x : ℝ) :
    rightCaputoDeriv α b f x = -rightRiemannLiouvilleIntegral (1 - α) b (deriv f) x := rfl

private lemma preimage_sub_left_Ioo (T a b : ℝ) :
    (fun u : ℝ ↦ T - u) ⁻¹' Ioo a b = Ioo (T - b) (T - a) := by
  ext u; simp only [mem_preimage, mem_Ioo]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;>
    linarith

private lemma measurePreserving_sub_left_Ioo (T a b : ℝ) :
    MeasurePreserving (fun u : ℝ ↦ T - u)
      (volume.restrict (Ioo (T - b) (T - a))) (volume.restrict (Ioo a b)) := by
  rw [← preimage_sub_left_Ioo T a b]
  exact (volume.measurePreserving_sub_left T).restrict_preimage_emb
    (Homeomorph.subLeft T).isClosedEmbedding.measurableEmbedding (Ioo a b)

/-- Exact time-reversal bridge:
$(I_{T^-}^\alpha f)(t) = (I_{0^+}^\alpha (\mathcal{R}_T f))(T - t)$. -/
theorem rightRiemannLiouvilleIntegral_eq_riemannLiouvilleIntegral_timeReversal
    (α T : ℝ) (f : ℝ → E) (t : ℝ) :
    rightRiemannLiouvilleIntegral α T f t =
      riemannLiouvilleIntegral α 0 (timeReversal T f) (T - t) := by
  rw [rightRiemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def]
  have hmp := (volume.measurePreserving_sub_left T).setIntegral_preimage_emb
    (Homeomorph.subLeft T).isClosedEmbedding.measurableEmbedding
    (fun s ↦ ((s - t) ^ (α - 1) / Real.Gamma α) • f s) (Ioo t T)
  rw [preimage_sub_left_Ioo T t T, sub_self] at hmp; rw [← hmp]
  exact setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ by
    simp only [timeReversal_apply, show T - u - t = T - t - u by ring]

/-- Converse time-reversal bridge:
$(I_{0^+}^\alpha (\mathcal{R}_T f))(t) = (I_{T^-}^\alpha f)(T - t)$. -/
theorem riemannLiouvilleIntegral_timeReversal_eq (α T : ℝ) (f : ℝ → E) (t : ℝ) :
    riemannLiouvilleIntegral α 0 (timeReversal T f) t =
      rightRiemannLiouvilleIntegral α T f (T - t) := by
  rw [rightRiemannLiouvilleIntegral_eq_riemannLiouvilleIntegral_timeReversal, sub_sub_cancel]

/-- Time-reversal characterization of `RightRiemannLiouvilleIntegrable`. -/
theorem rightRiemannLiouvilleIntegrable_iff_riemannLiouvilleIntegrable_timeReversal
    {α T t : ℝ} {f : ℝ → E} :
    RightRiemannLiouvilleIntegrable α T f t ↔
      RiemannLiouvilleIntegrable α 0 (timeReversal T f) (T - t) := by
  rw [rightRiemannLiouvilleIntegrable_iff, riemannLiouvilleIntegrable_iff, IntegrableOn,
    IntegrableOn]
  have hmp := measurePreserving_sub_left_Ioo T t T; rw [sub_self] at hmp
  rw [← hmp.integrable_comp_emb (Homeomorph.subLeft T).isClosedEmbedding.measurableEmbedding]
  exact integrable_congr (Eventually.of_forall fun u ↦ by
    simp only [Function.comp_apply, timeReversal_apply, show T - u - t = T - t - u by ring])

/-- Exact time-reversal bridge:
$(D_{T^-}^\alpha f)(t) = (D_{0^+}^\alpha (\mathcal{R}_T f))(T - t)$. -/
theorem rightRiemannLiouvilleDeriv_eq_riemannLiouvilleDeriv_timeReversal
    (α T : ℝ) (f : ℝ → E) (t : ℝ) :
    rightRiemannLiouvilleDeriv α T f t =
      riemannLiouvilleDeriv α 0 (timeReversal T f) (T - t) := by
  rw [rightRiemannLiouvilleDeriv_def, riemannLiouvilleDeriv_def]
  have hfun : rightRiemannLiouvilleIntegral (1 - α) T f =
      timeReversal T (riemannLiouvilleIntegral (1 - α) 0 (timeReversal T f)) := by
    ext s; exact rightRiemannLiouvilleIntegral_eq_riemannLiouvilleIntegral_timeReversal _ _ _ _
  rw [hfun, deriv_timeReversal, neg_neg]

/-- Exact time-reversal bridge:
$({}^C D_{T^-}^\alpha f)(t) = ({}^C D_{0^+}^\alpha (\mathcal{R}_T f))(T - t)$. -/
theorem rightCaputoDeriv_eq_caputoDeriv_timeReversal (α T : ℝ) (f : ℝ → E) (t : ℝ) :
    rightCaputoDeriv α T f t = caputoDeriv α 0 (timeReversal T f) (T - t) := by
  rw [rightCaputoDeriv_def, caputoDeriv_def,
    rightRiemannLiouvilleIntegral_eq_riemannLiouvilleIntegral_timeReversal,
    ← riemannLiouvilleIntegral_neg]
  exact riemannLiouvilleIntegral_congr fun u _ ↦ by simp [deriv_timeReversal]

/-- Whenever $b \le x$, every function is vacuously right-sided Riemann–Liouville integrable. -/
theorem rightRiemannLiouvilleIntegrable_of_le {α b x : ℝ} (h : b ≤ x) (f : ℝ → E) :
    RightRiemannLiouvilleIntegrable α b f x := by
  rw [rightRiemannLiouvilleIntegrable_iff_riemannLiouvilleIntegrable_timeReversal]
  exact riemannLiouvilleIntegrable_of_le (by linarith) _

/-- The zero function is right-sided Riemann–Liouville integrable at every $(\alpha, b, x)$. -/
theorem rightRiemannLiouvilleIntegrable_zero (α b x : ℝ) :
    RightRiemannLiouvilleIntegrable α b (0 : ℝ → E) x := by simp [RightRiemannLiouvilleIntegrable]

/-- `RightRiemannLiouvilleIntegrable` is closed under negation. -/
theorem RightRiemannLiouvilleIntegrable.neg {α b x : ℝ} {f : ℝ → E}
    (hf : RightRiemannLiouvilleIntegrable α b f x) :
    RightRiemannLiouvilleIntegrable α b (-f) x := by
  rw [rightRiemannLiouvilleIntegrable_iff] at hf ⊢; simp_rw [Pi.neg_apply, smul_neg]; exact hf.neg

/-- `RightRiemannLiouvilleIntegrable` is closed under real scalar multiplication. -/
theorem RightRiemannLiouvilleIntegrable.smul {α b x : ℝ} {f : ℝ → E} (c : ℝ)
    (hf : RightRiemannLiouvilleIntegrable α b f x) :
    RightRiemannLiouvilleIntegrable α b (c • f) x := by
  rw [rightRiemannLiouvilleIntegrable_iff] at hf ⊢
  simp_rw [Pi.smul_apply, smul_comm _ c]; exact hf.smul c

/-- `RightRiemannLiouvilleIntegrable` is closed under addition. -/
theorem RightRiemannLiouvilleIntegrable.add {α b x : ℝ} {f g : ℝ → E}
    (hf : RightRiemannLiouvilleIntegrable α b f x) (hg : RightRiemannLiouvilleIntegrable α b g x) :
    RightRiemannLiouvilleIntegrable α b (f + g) x := by
  rw [rightRiemannLiouvilleIntegrable_iff] at hf hg ⊢
  simp_rw [Pi.add_apply, smul_add]; exact hf.add hg

/-- `RightRiemannLiouvilleIntegrable` is closed under subtraction. -/
theorem RightRiemannLiouvilleIntegrable.sub {α b x : ℝ} {f g : ℝ → E}
    (hf : RightRiemannLiouvilleIntegrable α b f x) (hg : RightRiemannLiouvilleIntegrable α b g x) :
    RightRiemannLiouvilleIntegrable α b (f - g) x := by
  rw [rightRiemannLiouvilleIntegrable_iff] at hf hg ⊢
  simp_rw [Pi.sub_apply, smul_sub]; exact hf.sub hg

/-- For $\alpha > 0$, every function continuous on $[x, b]$ is right-sided integrable at $x$. -/
theorem ContinuousOn.rightRiemannLiouvilleIntegrable {α b x : ℝ} {f : ℝ → E} (hα : 0 < α)
    (hf : ContinuousOn f (Icc x b)) : RightRiemannLiouvilleIntegrable α b f x := by
  rw [rightRiemannLiouvilleIntegrable_iff_riemannLiouvilleIntegrable_timeReversal]
  have hc : Continuous (fun u : ℝ ↦ b - u) := by fun_prop
  exact ContinuousOn.riemannLiouvilleIntegrable hα
    (hf.comp hc.continuousOn fun u hu ↦ ⟨by linarith [hu.2], by linarith [hu.1]⟩)

/-- `rightRiemannLiouvilleIntegral α b f x` depends only on the values of `f` on `Set.Ioo x b`. -/
theorem rightRiemannLiouvilleIntegral_congr {α b x : ℝ} {f g : ℝ → E} (h : EqOn f g (Ioo x b)) :
    rightRiemannLiouvilleIntegral α b f x = rightRiemannLiouvilleIntegral α b g x :=
  setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by rw [h ht]

/-- Whenever $b \le x$, `rightRiemannLiouvilleIntegral α b f x = 0`. -/
@[grind =] theorem rightRiemannLiouvilleIntegral_of_le {α b x : ℝ} (h : b ≤ x) (f : ℝ → E) :
    rightRiemannLiouvilleIntegral α b f x = 0 := by
  rw [rightRiemannLiouvilleIntegral_def, Ioo_eq_empty_of_le h, setIntegral_empty]

/-- At the upper anchor $x = b$, `rightRiemannLiouvilleIntegral α b f b = 0`. -/
@[simp, grind =] theorem rightRiemannLiouvilleIntegral_same (α b : ℝ) (f : ℝ → E) :
    rightRiemannLiouvilleIntegral α b f b = 0 := rightRiemannLiouvilleIntegral_of_le le_rfl f

/-- `rightRiemannLiouvilleIntegral` maps the zero function to `0`. -/
@[simp, grind =] theorem rightRiemannLiouvilleIntegral_zero (α b x : ℝ) :
    rightRiemannLiouvilleIntegral α b (0 : ℝ → E) x = 0 := by simp [rightRiemannLiouvilleIntegral]

/-- `rightRiemannLiouvilleIntegral` commutes with negation. -/
@[simp, grind =] theorem rightRiemannLiouvilleIntegral_neg (α b : ℝ) (f : ℝ → E) (x : ℝ) :
    rightRiemannLiouvilleIntegral α b (-f) x = -rightRiemannLiouvilleIntegral α b f x := by
  simp [rightRiemannLiouvilleIntegral_def, integral_neg]

/-- `rightRiemannLiouvilleIntegral` commutes with real scalar multiplication. -/
@[simp, grind =] theorem rightRiemannLiouvilleIntegral_const_smul
    (α b c : ℝ) (f : ℝ → E) (x : ℝ) :
    rightRiemannLiouvilleIntegral α b (c • f) x = c • rightRiemannLiouvilleIntegral α b f x := by
  rw [rightRiemannLiouvilleIntegral_def, rightRiemannLiouvilleIntegral_def, ← integral_smul]
  exact setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ smul_comm _ c (f t)

/-- Additivity of `rightRiemannLiouvilleIntegral` on right-sided integrable functions. -/
theorem rightRiemannLiouvilleIntegral_add {α b x : ℝ} {f g : ℝ → E}
    (hf : RightRiemannLiouvilleIntegrable α b f x) (hg : RightRiemannLiouvilleIntegrable α b g x) :
    rightRiemannLiouvilleIntegral α b (f + g) x =
      rightRiemannLiouvilleIntegral α b f x + rightRiemannLiouvilleIntegral α b g x := by
  simp only [rightRiemannLiouvilleIntegral_def, Pi.add_apply, smul_add]; exact integral_add hf hg

/-- Subtractivity of `rightRiemannLiouvilleIntegral` on right-sided integrable functions. -/
theorem rightRiemannLiouvilleIntegral_sub {α b x : ℝ} {f g : ℝ → E}
    (hf : RightRiemannLiouvilleIntegrable α b f x) (hg : RightRiemannLiouvilleIntegrable α b g x) :
    rightRiemannLiouvilleIntegral α b (f - g) x =
      rightRiemannLiouvilleIntegral α b f x - rightRiemannLiouvilleIntegral α b g x := by
  simp only [rightRiemannLiouvilleIntegral_def, Pi.sub_apply, smul_sub]; exact integral_sub hf hg

/-- At order $\alpha = 1$, `rightRiemannLiouvilleIntegral` reduces to $\int_{(x, b)} f$. -/
@[simp, grind =] theorem rightRiemannLiouvilleIntegral_one (b : ℝ) (f : ℝ → E) (x : ℝ) :
    rightRiemannLiouvilleIntegral 1 b f x = ∫ t in Ioo x b, f t := by
  simp [rightRiemannLiouvilleIntegral_def]

/-- Quantitative $L^\infty$ norm bound $\|I_{b^-}^\alpha f(x)\| \le M (b - x)^\alpha /
\Gamma(\alpha + 1)$ for $\alpha > 0$ and $x \le b$. -/
theorem norm_rightRiemannLiouvilleIntegral_le {α b x M : ℝ} {f : ℝ → E}
    (hα : 0 < α) (hxb : x ≤ b) (hM : ∀ t ∈ Ioo x b, ‖f t‖ ≤ M) :
    ‖rightRiemannLiouvilleIntegral α b f x‖ ≤ M * (b - x) ^ α / Real.Gamma (α + 1) := by
  rw [rightRiemannLiouvilleIntegral_eq_riemannLiouvilleIntegral_timeReversal]
  have h := norm_riemannLiouvilleIntegral_le (f := timeReversal b f) hα (sub_nonneg.mpr hxb)
    fun u hu ↦ hM (b - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
  rwa [sub_zero] at h

/-- For $\alpha > 0$, `rightRiemannLiouvilleIntegral` preserves nonnegativity on $(x, b)$. -/
theorem rightRiemannLiouvilleIntegral_nonneg {α b x : ℝ} {f : ℝ → ℝ}
    (hα : 0 < α) (hf : ∀ t ∈ Ioo x b, 0 ≤ f t) :
    0 ≤ rightRiemannLiouvilleIntegral α b f x := by
  rw [rightRiemannLiouvilleIntegral_eq_riemannLiouvilleIntegral_timeReversal]
  exact riemannLiouvilleIntegral_nonneg hα fun u hu ↦
    hf (b - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩

/-- Monotonicity of `rightRiemannLiouvilleIntegral` on right-sided integrable real functions. -/
theorem rightRiemannLiouvilleIntegral_mono_on {α b x : ℝ} {f g : ℝ → ℝ}
    (hα : 0 < α) (hf : RightRiemannLiouvilleIntegrable α b f x)
    (hg : RightRiemannLiouvilleIntegrable α b g x) (hfg : ∀ t ∈ Ioo x b, f t ≤ g t) :
    rightRiemannLiouvilleIntegral α b f x ≤ rightRiemannLiouvilleIntegral α b g x := by
  rw [← sub_nonneg, ← rightRiemannLiouvilleIntegral_sub hg hf]
  exact rightRiemannLiouvilleIntegral_nonneg hα fun t ht ↦ sub_nonneg.mpr (hfg t ht)

/-- Continuity of $x \mapsto (I_{b^-}^\alpha f)(x)$ on $[a, b]$ for $\alpha > 0$ and
$f \in C([a, b], E)$. -/
theorem continuousOn_rightRiemannLiouvilleIntegral {α a b : ℝ} {f : ℝ → E}
    (hα : 0 < α) (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) :
    ContinuousOn (rightRiemannLiouvilleIntegral α b f) (Icc a b) := by
  have hc : Continuous (fun u : ℝ ↦ b - u) := by fun_prop
  have hrev : ContinuousOn (timeReversal b f) (Icc 0 (b - a)) :=
    hf.comp hc.continuousOn fun u hu ↦ ⟨by linarith [hu.2], by linarith [hu.1]⟩
  exact ((continuousOn_riemannLiouvilleIntegral hα (sub_nonneg.mpr hab) hrev).comp hc.continuousOn
    fun x hx ↦ ⟨by linarith [hx.2], by linarith [hx.1]⟩).congr fun x _ ↦
      rightRiemannLiouvilleIntegral_eq_riemannLiouvilleIntegral_timeReversal α b f x

/-- Right-sided Euler Beta power rule on $(-\infty, b)$ for $\alpha > 0$ and $\beta > -1$. -/
theorem rightRiemannLiouvilleIntegral_sub_rpow {α β b x : ℝ}
    (hα : 0 < α) (hβ : -1 < β) (hxb : x < b) :
    rightRiemannLiouvilleIntegral α b (fun t ↦ (b - t) ^ β) x =
      Real.Gamma (β + 1) / Real.Gamma (α + β + 1) * (b - x) ^ (α + β) := by
  rw [rightRiemannLiouvilleIntegral_eq_riemannLiouvilleIntegral_timeReversal]
  have hc : riemannLiouvilleIntegral α 0 (timeReversal b fun t ↦ (b - t) ^ β) (b - x) =
      riemannLiouvilleIntegral α 0 (fun u ↦ (u - 0) ^ β) (b - x) :=
    riemannLiouvilleIntegral_congr fun u _ ↦ by simp
  rw [hc, riemannLiouvilleIntegral_sub_rpow hα hβ (sub_pos.mpr hxb), sub_zero]

/-- Constant-function evaluation for `rightRiemannLiouvilleIntegral` on a real Banach space. -/
theorem rightRiemannLiouvilleIntegral_const [CompleteSpace E] {α b x : ℝ}
    (hα : 0 < α) (hxb : x ≤ b) (c : E) :
    rightRiemannLiouvilleIntegral α b (fun _ ↦ c) x =
      ((b - x) ^ α / Real.Gamma (α + 1)) • c := by
  rw [rightRiemannLiouvilleIntegral_eq_riemannLiouvilleIntegral_timeReversal]
  change riemannLiouvilleIntegral α 0 (fun _ ↦ c) (b - x) = _
  rw [riemannLiouvilleIntegral_const hα (sub_nonneg.mpr hxb) c, sub_zero]

/-- The right-sided Caputo derivative of a constant function vanishes identically. -/
@[simp] theorem rightCaputoDeriv_const (α b : ℝ) (c : E) (x : ℝ) :
    rightCaputoDeriv α b (fun _ ↦ c) x = 0 := by
  rw [rightCaputoDeriv_eq_caputoDeriv_timeReversal]; exact caputoDeriv_const α 0 c (b - x)

/-- Power rule for `rightCaputoDeriv` ($\alpha < 1$, $\beta > 0$, $x < b$). -/
theorem rightCaputoDeriv_sub_rpow {α β b x : ℝ} (hα1 : α < 1) (hβ : 0 < β) (hxb : x < b) :
    rightCaputoDeriv α b (fun t ↦ (b - t) ^ β) x =
      Real.Gamma (β + 1) / Real.Gamma (β + 1 - α) * (b - x) ^ (β - α) := by
  rw [rightCaputoDeriv_eq_caputoDeriv_timeReversal,
    show (timeReversal b fun t : ℝ ↦ (b - t) ^ β) = fun u : ℝ ↦ (u - 0) ^ β by ext u; simp,
    caputoDeriv_sub_rpow hα1 hβ (sub_pos.mpr hxb), sub_zero]

/-- Singular kernel annihilation $(D_{b^-}^\alpha (t \mapsto (b - t)^{\alpha - 1}))(x) = 0$
for $0 < \alpha < 1$ and $x < b$. -/
theorem rightRiemannLiouvilleDeriv_sub_rpow_self {α b x : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hxb : x < b) :
    rightRiemannLiouvilleDeriv α b (fun t ↦ (b - t) ^ (α - 1)) x = 0 := by
  rw [rightRiemannLiouvilleDeriv_eq_riemannLiouvilleDeriv_timeReversal,
    show (timeReversal b fun t : ℝ ↦ (b - t) ^ (α - 1)) = fun u : ℝ ↦ (u - 0) ^ (α - 1) by
      ext u; simp,
    riemannLiouvilleDeriv_sub_rpow_self hα0 hα1 (sub_pos.mpr hxb)]

/-- **Right-sided Riemann–Liouville fractional semigroup theorem** on $C([a, b], E)$. -/
theorem rightRiemannLiouvilleIntegral_rightRiemannLiouvilleIntegral [CompleteSpace E]
    {α β a b x : ℝ} {f : ℝ → E}
    (hα : 0 < α) (hβ : 0 < β) (hf : ContinuousOn f (Icc a b)) (hx : x ∈ Icc a b) :
    rightRiemannLiouvilleIntegral α b (rightRiemannLiouvilleIntegral β b f) x =
      rightRiemannLiouvilleIntegral (α + β) b f x := by
  rw [rightRiemannLiouvilleIntegral_eq_riemannLiouvilleIntegral_timeReversal,
    rightRiemannLiouvilleIntegral_eq_riemannLiouvilleIntegral_timeReversal,
    show timeReversal b (rightRiemannLiouvilleIntegral β b f) =
      riemannLiouvilleIntegral β 0 (timeReversal b f) by
      ext u; simp [riemannLiouvilleIntegral_timeReversal_eq]]
  have hc : ContinuousOn (fun u : ℝ ↦ b - u) (Icc 0 (b - a)) :=
    (continuous_const.sub continuous_id).continuousOn
  exact riemannLiouvilleIntegral_riemannLiouvilleIntegral hα hβ
    (hf.comp hc fun u hu ↦ ⟨by linarith [hu.2], by linarith [hu.1]⟩)
    ⟨by linarith [hx.2], by linarith [hx.1]⟩

end RightFractionalDefs

/-! ### Part 2: $L^2(0, T)$ Boundedness, Adjointness, Injectivity, and $C^1$ Caputo IBP -/

section LpAndAdjoint

private theorem causalKernel_row_col_le {K : ℝ → ℝ} {T C : ℝ}
    (hK_nn : ∀ u ∈ Ioo 0 T, 0 ≤ K u) (hK_int : IntegrableOn K (Ioo 0 T))
    (hK_le : ∫ u in Ioo 0 T, K u ≤ C) :
    let μ := volume.restrict (Ioo 0 T)
    let k : ℝ → ℝ → ℝ≥0∞ := fun t s ↦ if s < t then ENNReal.ofReal (K (t - s)) else 0
    (∀ᵐ t ∂μ, ∫⁻ s, k t s ∂μ ≤ ENNReal.ofReal C) ∧
      (∀ᵐ s ∂μ, ∫⁻ t, k t s ∂μ ≤ ENNReal.ofReal C) := by
  dsimp only
  let μ : Measure ℝ := volume.restrict (Ioo 0 T)
  let k : ℝ → ℝ → ℝ≥0∞ := fun t s ↦ if s < t then ENNReal.ofReal (K (t - s)) else 0
  refine ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hsub : Ioo 0 t ⊆ Ioo 0 T := Ioo_subset_Ioo_right ht.2.le
    have h1 : ∫⁻ s, k t s ∂μ = ∫⁻ s in Ioo 0 t, ENNReal.ofReal (K (t - s)) := by
      calc ∫⁻ s, k t s ∂μ = ∫⁻ s, (Ioo 0 t).indicator (fun s ↦ ENNReal.ofReal (K (t - s))) s ∂μ :=
            lintegral_congr_ae <| (ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ by
              by_cases hst : s < t
              · have hmem : s ∈ Ioo 0 t := ⟨hs.1, hst⟩
                rw [indicator_of_mem hmem]; simp [k, hst]
              · have hnot : s ∉ Ioo 0 t := fun h ↦ hst h.2
                rw [indicator_of_notMem hnot]; simp [k, hst]
        _ = ∫⁻ s in Ioo 0 t, ENNReal.ofReal (K (t - s)) := by
            rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict_of_subset hsub]
    have hemb := (Homeomorph.subLeft t).isClosedEmbedding.measurableEmbedding
    have hmp := measurePreserving_sub_left_Ioo t 0 t; rw [sub_zero, sub_self] at hmp
    have hint_sub : IntegrableOn (fun s ↦ K (t - s)) (Ioo 0 t) :=
      (hmp.integrable_comp_emb hemb).mpr (hK_int.mono_set hsub)
    have hcov : ∫ s in Ioo 0 t, K (t - s) = ∫ u in Ioo 0 t, K u := by
      have h2 := (volume.measurePreserving_sub_left t).setIntegral_preimage_emb hemb K (Ioo 0 t)
      rwa [preimage_sub_left_Ioo t 0 t, sub_zero, sub_self] at h2
    rw [h1, ← ofReal_integral_eq_lintegral_ofReal hint_sub
      ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦
        hK_nn (t - s) ⟨sub_pos.mpr hs.2, by linarith [hs.1, ht.2]⟩), hcov]
    exact ENNReal.ofReal_le_ofReal ((setIntegral_mono_set hK_int
      ((ae_restrict_mem measurableSet_Ioo).mono fun u hu ↦ hK_nn u hu)
      (Eventually.of_forall hsub)).trans hK_le)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hsub : Ioo s T ⊆ Ioo 0 T := Ioo_subset_Ioo_left hs.1.le
    have h1 : ∫⁻ t, k t s ∂μ = ∫⁻ t in Ioo s T, ENNReal.ofReal (K (t - s)) := by
      calc ∫⁻ t, k t s ∂μ = ∫⁻ t, (Ioo s T).indicator (fun t ↦ ENNReal.ofReal (K (t - s))) t ∂μ :=
            lintegral_congr_ae <| (ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ by
              by_cases hst : s < t
              · have hmem : t ∈ Ioo s T := ⟨hst, ht.2⟩
                rw [indicator_of_mem hmem]; simp [k, hst]
              · have hnot : t ∉ Ioo s T := fun h ↦ hst h.1
                rw [indicator_of_notMem hnot]; simp [k, hst]
        _ = ∫⁻ t in Ioo s T, ENNReal.ofReal (K (t - s)) := by
            rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict_of_subset hsub]
    have hpre : (fun t : ℝ ↦ t - s) ⁻¹' Ioo 0 (T - s) = Ioo s T := by
      ext t; simp only [mem_preimage, mem_Ioo]; constructor <;> intro ⟨h1, h2⟩ <;>
        constructor <;> linarith
    have hemb := (Homeomorph.subRight s).isClosedEmbedding.measurableEmbedding
    have hmp := (measurePreserving_sub_right volume s).restrict_preimage_emb hemb (Ioo 0 (T - s))
    rw [hpre] at hmp
    have hsub' : Ioo 0 (T - s) ⊆ Ioo 0 T := Ioo_subset_Ioo_right (by linarith [hs.1])
    have hint_col : IntegrableOn (fun t ↦ K (t - s)) (Ioo s T) :=
      (hmp.integrable_comp_emb hemb).mpr (hK_int.mono_set hsub')
    have hcov : ∫ t in Ioo s T, K (t - s) = ∫ u in Ioo 0 (T - s), K u := by
      have h2 := (measurePreserving_sub_right volume s).setIntegral_preimage_emb hemb K
        (Ioo 0 (T - s))
      rwa [hpre] at h2
    rw [h1, ← ofReal_integral_eq_lintegral_ofReal hint_col
      ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦
        hK_nn (t - s) ⟨sub_pos.mpr ht.1, by linarith [hs.1, ht.2]⟩), hcov]
    exact ENNReal.ofReal_le_ofReal ((setIntegral_mono_set hK_int
      ((ae_restrict_mem measurableSet_Ioo).mono fun u hu ↦ hK_nn u hu)
      (Eventually.of_forall hsub')).trans hK_le)

private theorem causalConv_eLpNorm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ℝ → ℝ} {T C : ℝ} {p : ℝ≥0∞} {f : ℝ → E}
    (hp : 1 ≤ p) (hK_meas : Measurable K) (hK_nn : ∀ u ∈ Ioo 0 T, 0 ≤ K u)
    (hK_int : IntegrableOn K (Ioo 0 T)) (hK_le : ∫ u in Ioo 0 T, K u ≤ C)
    (hf : AEStronglyMeasurable f (volume.restrict (Ioo 0 T))) :
    AEStronglyMeasurable (fun t ↦ ∫ s in Ioo 0 t, K (t - s) • f s) (volume.restrict (Ioo 0 T)) ∧
      eLpNorm (fun t ↦ ∫ s in Ioo 0 t, K (t - s) • f s) p (volume.restrict (Ioo 0 T)) ≤
        ENNReal.ofReal C * eLpNorm f p (volume.restrict (Ioo 0 T)) := by
  let μ : Measure ℝ := volume.restrict (Ioo 0 T)
  let S : Set (ℝ × ℝ) := {q : ℝ × ℝ | q.2 < q.1}
  have hS : MeasurableSet S := (isOpen_lt continuous_snd continuous_fst).measurableSet
  let F : ℝ × ℝ → E := S.indicator fun q ↦ K (q.1 - q.2) • f q.2
  have hF_meas : AEStronglyMeasurable F (μ.prod μ) :=
    AEStronglyMeasurable.indicator
      ((hK_meas.comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable.smul hf.comp_snd) hS
  have heq : EqOn (fun t ↦ ∫ s, F (t, s) ∂μ)
      (fun t ↦ ∫ s in Ioo 0 t, K (t - s) • f s) (Ioo 0 T) := fun t ht ↦ by
    dsimp only
    have hsub : Ioo 0 t ⊆ Ioo 0 T := Ioo_subset_Ioo_right ht.2.le
    rw [← Measure.restrict_restrict_of_subset hsub]
    rw [← integral_indicator measurableSet_Ioo (f := fun s ↦ K (t - s) • f s)]
    exact integral_congr_ae <| (ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ by
      by_cases hst : s < t
      · have hmem : s ∈ Ioo 0 t := ⟨hs.1, hst⟩
        rw [indicator_of_mem hmem]; simp [F, S, hst]
      · have hnot : s ∉ Ioo 0 t := fun h ↦ hst h.2
        rw [indicator_of_notMem hnot]; simp [F, S, hst]
  have hmeas_out : AEStronglyMeasurable (fun t ↦ ∫ s in Ioo 0 t, K (t - s) • f s) μ :=
    hF_meas.integral_prod_right'.congr ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ heq ht)
  refine ⟨hmeas_out, ?_⟩
  let k : ℝ → ℝ → ℝ≥0∞ := fun t s ↦ if s < t then ENNReal.ofReal (K (t - s)) else 0
  have hk_meas : Measurable (Function.uncurry k) :=
    Measurable.ite hS ((hK_meas.comp (measurable_fst.sub measurable_snd)).ennreal_ofReal)
      measurable_const
  obtain ⟨hrow, hcol⟩ := causalKernel_row_col_le hK_nn hK_int hK_le
  have hschur := TauCeti.eLpNorm_lintegral_mul_le (μ := μ) (ν := μ) hk_meas.aemeasurable
    hf.eNorm hp hrow hcol
  have hexp : ENNReal.ofReal C ^ (1 - p.toReal⁻¹) * ENNReal.ofReal C ^ p.toReal⁻¹ =
      ENNReal.ofReal C := by
    have h0 : 0 ≤ 1 - p.toReal⁻¹ := by
      rcases eq_or_ne p ⊤ with rfl | hp_top
      · simp
      · exact sub_nonneg.mpr (inv_le_one_of_one_le₀ (by simpa using ENNReal.toReal_mono hp_top hp))
    rw [← ENNReal.rpow_add_of_nonneg _ _ h0 (by positivity), sub_add_cancel, ENNReal.rpow_one]
  rw [hexp, eLpNorm_eNorm f hf] at hschur
  refine (eLpNorm_mono_eNorm_ae hmeas_out ?_).trans hschur
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have hsub : Ioo 0 t ⊆ Ioo 0 T := Ioo_subset_Ioo_right ht.2.le
  calc ‖∫ s in Ioo 0 t, K (t - s) • f s‖ₑ
      ≤ ∫⁻ s in Ioo 0 t, ‖K (t - s) • f s‖ₑ := eNorm_integral_le_lintegral_eNorm _
    _ = ∫⁻ s, (Ioo 0 t).indicator (fun s ↦ ‖K (t - s) • f s‖ₑ) s ∂μ := by
          rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict_of_subset hsub]
    _ = ∫⁻ s, k t s * ‖f s‖ₑ ∂μ :=
          lintegral_congr_ae <| (ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ by
            by_cases hst : s < t
            · have hmem : s ∈ Ioo 0 t := ⟨hs.1, hst⟩
              rw [indicator_of_mem hmem, eNorm_smul,
                Real.eNorm_eq_ofReal (hK_nn (t - s) ⟨sub_pos.mpr hst, by linarith [hs.1, ht.2]⟩)]
              simp [k, hst]
            · have hnot : s ∉ Ioo 0 t := fun h ↦ hst h.2
              rw [indicator_of_notMem hnot]; simp [k, hst]
    _ = ‖∫⁻ s, k t s * ‖f s‖ₑ ∂μ‖ₑ := by simp

private lemma integrableOn_rpow_div_gamma_Ioo {α T : ℝ} (hα : 0 < α) (hT : 0 < T) :
    IntegrableOn (fun u : ℝ ↦ u ^ (α - 1) / Real.Gamma α) (Ioo 0 T) ∧
      (∫ u in Ioo 0 T, u ^ (α - 1) / Real.Gamma α) = T ^ α / Real.Gamma (α + 1) := by
  have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
  have hivl : IntervalIntegrable (fun u : ℝ ↦ u ^ (α - 1)) volume 0 T :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  refine ⟨((intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mp hivl).div_const _, ?_⟩
  rw [integral_div, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hT.le,
    integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow hα.ne', sub_zero,
    Real.Gamma_add_one hα.ne']
  field_simp [hα.ne', hG.ne']

private lemma integral_norm_sq_eq_eLpNorm_two_sq {W : Type*} [NormedAddCommGroup W]
    {μ : Measure ℝ} {u : ℝ → W} (hu : MemLp u 2 μ) :
    ∫ t, ‖u t‖ ^ 2 ∂μ = (eLpNorm u 2 μ).toReal ^ 2 := by
  have h1 := MemLp.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top hu
  rw [ENNReal.toReal_ofNat] at h1
  have hnn : 0 ≤ ∫ t, ‖u t‖ ^ (2 : ℝ) ∂μ := integral_nonneg fun _ ↦ by positivity
  have h2 : (eLpNorm u 2 μ).toReal ^ (2 : ℝ) = ∫ t, ‖u t‖ ^ (2 : ℝ) ∂μ := by
    rw [h1, ENNReal.toReal_ofReal (Real.rpow_nonneg hnn _), ← Real.rpow_mul hnn]; norm_num
  simpa [Real.rpow_two] using h2.symm

private lemma integral_sq_le_of_eLpNorm_two_le
    {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {μ : Measure ℝ} {g : ℝ → F} {f : ℝ → E} {C : ℝ}
    (hC : 0 ≤ C) (hg : MemLp g 2 μ) (hf : MemLp f 2 μ)
    (hle : eLpNorm g 2 μ ≤ ENNReal.ofReal C * eLpNorm f 2 μ) :
    ∫ t, ‖g t‖ ^ 2 ∂μ ≤ C ^ 2 * ∫ t, ‖f t‖ ^ 2 ∂μ := by
  have hfin : ENNReal.ofReal C * eLpNorm f 2 μ ≠ ⊤ :=
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top).ne
  have htoReal : (eLpNorm g 2 μ).toReal ≤ C * (eLpNorm f 2 μ).toReal := by
    simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC] using ENNReal.toReal_mono hfin hle
  rw [integral_norm_sq_eq_eLpNorm_two_sq hg, integral_norm_sq_eq_eLpNorm_two_sq hf, ← mul_pow]
  exact pow_le_pow_left₀ ENNReal.toReal_nonneg htoReal 2

section NormedLp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Causal Young's convolution inequality on `Ioo 0 T`: if `K : ℝ → ℝ` is measurable, nonnegative on
`Ioo 0 T`, and satisfies `∫ u in Ioo 0 T, K u ≤ C`, then `t ↦ ∫ s in Ioo 0 t, K (t - s) • f s` maps
`L^p(0, T; E)` into `L^p(0, T; E)` for `1 ≤ p ≤ ∞`. -/
theorem MemLp.causalConv_Ioo {K : ℝ → ℝ} {T C : ℝ} {p : ℝ≥0∞} {f : ℝ → E}
    (hp : 1 ≤ p) (hK_meas : Measurable K) (hK_nn : ∀ u ∈ Ioo 0 T, 0 ≤ K u)
    (hK_int : IntegrableOn K (Ioo 0 T)) (hK_le : ∫ u in Ioo 0 T, K u ≤ C)
    (hf : MemLp f p (volume.restrict (Ioo 0 T))) :
    MemLp (fun t ↦ ∫ s in Ioo 0 t, K (t - s) • f s) p (volume.restrict (Ioo 0 T)) :=
  (memLp_iff_eLpNorm_of_pos (zero_lt_one.trans_le hp)).2 <|
    (causalConv_eLpNorm_le hp hK_meas hK_nn hK_int hK_le hf.aestronglyMeasurable).2.trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top)

/-- Squared $L^2(0, T)$ Young bound for causal convolution `t ↦ ∫ s in Ioo 0 t, K (t - s) • f s`. -/
theorem integral_norm_sq_causalConv_le {K : ℝ → ℝ} {T C : ℝ} {f : ℝ → E}
    (hC : 0 ≤ C) (hK_meas : Measurable K) (hK_nn : ∀ u ∈ Ioo 0 T, 0 ≤ K u)
    (hK_int : IntegrableOn K (Ioo 0 T)) (hK_le : ∫ u in Ioo 0 T, K u ≤ C)
    (hf : MemLp f 2 (volume.restrict (Ioo 0 T))) :
    ∫ t in Ioo 0 T, ‖∫ s in Ioo 0 t, K (t - s) • f s‖ ^ 2 ≤
      C ^ 2 * ∫ t in Ioo 0 T, ‖f t‖ ^ 2 :=
  integral_sq_le_of_eLpNorm_two_le hC
    (hf.causalConv_Ioo one_le_two hK_meas hK_nn hK_int hK_le) hf
    (causalConv_eLpNorm_le one_le_two hK_meas hK_nn hK_int hK_le hf.aestronglyMeasurable).2

/-- `eLpNorm` bound for `riemannLiouvilleIntegral α 0 f` on `Ioo 0 T` (`0 < α`, `0 < T`,
`1 ≤ p ≤ ∞`). -/
theorem eLpNorm_riemannLiouvilleIntegral_Ioo_le {α T : ℝ} {p : ℝ≥0∞} {f : ℝ → E}
    (hα : 0 < α) (hT : 0 < T) (hp : 1 ≤ p)
    (hf : AEStronglyMeasurable f (volume.restrict (Ioo 0 T))) :
    eLpNorm (riemannLiouvilleIntegral α 0 f) p (volume.restrict (Ioo 0 T)) ≤
      ENNReal.ofReal (T ^ α / Real.Gamma (α + 1)) *
        eLpNorm f p (volume.restrict (Ioo 0 T)) := by
  obtain ⟨hK_int, hK_val⟩ := integrableOn_rpow_div_gamma_Ioo hα hT
  have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
  exact (causalConv_eLpNorm_le hp ((measurable_id.pow_const _).div_const _)
    (fun u hu ↦ div_nonneg (Real.rpow_nonneg hu.1.le _) hG.le) hK_int hK_val.le hf).2

/-- `MemLp` boundedness of `riemannLiouvilleIntegral α 0 f` on `Ioo 0 T` (`0 < α`, `0 < T`,
`1 ≤ p ≤ ∞`). -/
theorem MemLp.riemannLiouvilleIntegral_Ioo {α T : ℝ} {p : ℝ≥0∞} {f : ℝ → E}
    (hα : 0 < α) (hT : 0 < T) (hp : 1 ≤ p) (hf : MemLp f p (volume.restrict (Ioo 0 T))) :
    MemLp (MeasureTheory.riemannLiouvilleIntegral α 0 f) p (volume.restrict (Ioo 0 T)) :=
  (memLp_iff_eLpNorm_of_pos (zero_lt_one.trans_le hp)).2 <|
    (eLpNorm_riemannLiouvilleIntegral_Ioo_le hα hT hp hf.aestronglyMeasurable).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top)

/-- `eLpNorm` bound for `rightRiemannLiouvilleIntegral α T f` on `Ioo 0 T` (`0 < α`, `0 < T`,
`1 ≤ p ≤ ∞`). -/
theorem eLpNorm_rightRiemannLiouvilleIntegral_le {α T : ℝ} {p : ℝ≥0∞} {f : ℝ → E}
    (hα : 0 < α) (hT : 0 < T) (hp : 1 ≤ p)
    (hf : AEStronglyMeasurable f (volume.restrict (Ioo 0 T))) :
    eLpNorm (rightRiemannLiouvilleIntegral α T f) p (volume.restrict (Ioo 0 T)) ≤
      ENNReal.ofReal (T ^ α / Real.Gamma (α + 1)) *
        eLpNorm f p (volume.restrict (Ioo 0 T)) := by
  let μ : Measure ℝ := volume.restrict (Ioo 0 T)
  have hmp : MeasurePreserving (fun u : ℝ ↦ T - u) μ μ := by
    simpa [μ, sub_self, sub_zero] using measurePreserving_sub_left_Ioo T 0 T
  obtain ⟨hK_int, hK_val⟩ := integrableOn_rpow_div_gamma_Ioo hα hT
  have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
  obtain ⟨hmeas_rl, hle⟩ := causalConv_eLpNorm_le (K := fun u : ℝ ↦ u ^ (α - 1) / Real.Gamma α)
    hp ((measurable_id.pow_const _).div_const _)
    (fun u hu ↦ div_nonneg (Real.rpow_nonneg hu.1.le _) hG.le)
    hK_int hK_val.le (hf.comp_measurePreserving hmp)
  change AEStronglyMeasurable (riemannLiouvilleIntegral α 0 (timeReversal T f)) μ at hmeas_rl
  change eLpNorm (riemannLiouvilleIntegral α 0 (timeReversal T f)) p μ ≤ _ at hle
  have hfun : rightRiemannLiouvilleIntegral α T f =
      (riemannLiouvilleIntegral α 0 (timeReversal T f)) ∘ (fun u : ℝ ↦ T - u) := by
    ext t; exact rightRiemannLiouvilleIntegral_eq_riemannLiouvilleIntegral_timeReversal α T f t
  rw [hfun, eLpNorm_comp_measurePreserving hmeas_rl hmp]
  have heq_f : eLpNorm (f ∘ fun u ↦ T - u) p μ = eLpNorm f p μ :=
    eLpNorm_comp_measurePreserving hf hmp
  rwa [heq_f] at hle

/-- `MemLp` boundedness of `rightRiemannLiouvilleIntegral α T f` on `Ioo 0 T` (`0 < α`, `0 < T`,
`1 ≤ p ≤ ∞`). -/
theorem MemLp.rightRiemannLiouvilleIntegral {α T : ℝ} {p : ℝ≥0∞} {f : ℝ → E}
    (hα : 0 < α) (hT : 0 < T) (hp : 1 ≤ p) (hf : MemLp f p (volume.restrict (Ioo 0 T))) :
    MemLp (MeasureTheory.rightRiemannLiouvilleIntegral α T f) p (volume.restrict (Ioo 0 T)) :=
  (memLp_iff_eLpNorm_of_pos (zero_lt_one.trans_le hp)).2 <|
    (eLpNorm_rightRiemannLiouvilleIntegral_le hα hT hp hf.aestronglyMeasurable).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top)

/-- Explicit squared $L^2(0, T)$ norm bound for `riemannLiouvilleIntegral α 0 f`. -/
theorem integral_norm_sq_riemannLiouvilleIntegral_le {α T : ℝ} {f : ℝ → E}
    (hα : 0 < α) (hT : 0 < T) (hf : MemLp f 2 (volume.restrict (Ioo 0 T))) :
    ∫ t in Ioo 0 T, ‖riemannLiouvilleIntegral α 0 f t‖ ^ 2 ≤
      (T ^ α / Real.Gamma (α + 1)) ^ 2 * ∫ t in Ioo 0 T, ‖f t‖ ^ 2 := by
  have hG1 : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
  exact integral_sq_le_of_eLpNorm_two_le (by positivity)
    (hf.riemannLiouvilleIntegral_Ioo hα hT one_le_two) hf
    (eLpNorm_riemannLiouvilleIntegral_Ioo_le hα hT one_le_two hf.aestronglyMeasurable)

/-- Explicit squared $L^2(0, T)$ norm bound for `rightRiemannLiouvilleIntegral α T f`. -/
theorem integral_norm_sq_rightRiemannLiouvilleIntegral_le {α T : ℝ} {f : ℝ → E}
    (hα : 0 < α) (hT : 0 < T) (hf : MemLp f 2 (volume.restrict (Ioo 0 T))) :
    ∫ t in Ioo 0 T, ‖rightRiemannLiouvilleIntegral α T f t‖ ^ 2 ≤
      (T ^ α / Real.Gamma (α + 1)) ^ 2 * ∫ t in Ioo 0 T, ‖f t‖ ^ 2 := by
  have hG1 : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
  exact integral_sq_le_of_eLpNorm_two_le (by positivity)
    (hf.rightRiemannLiouvilleIntegral hα hT one_le_two) hf
    (eLpNorm_rightRiemannLiouvilleIntegral_le hα hT one_le_two hf.aestronglyMeasurable)

/-- `riemannLiouvilleIntegral α 0` preserves `=ᵐ[volume.restrict (Ioo 0 T)]` everywhere on
`Icc 0 T`. -/
theorem riemannLiouvilleIntegral_congr_ae_Ioo {α T x : ℝ} {f₁ f₂ : ℝ → E}
    (hx : x ∈ Icc 0 T) (h : f₁ =ᵐ[volume.restrict (Ioo 0 T)] f₂) :
    riemannLiouvilleIntegral α 0 f₁ x = riemannLiouvilleIntegral α 0 f₂ x := by
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · simp
  · rw [riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def]
    exact integral_congr_ae <| (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hx.2)
      h).mono fun s hs ↦ by dsimp only; rw [hs]

/-- For a.e. `t ∈ Ioo 0 T`, an $L^1(0, T)$ function is Riemann–Liouville integrable at `t`. -/
theorem ae_riemannLiouvilleIntegrable_of_integrableOn {α T : ℝ} {f : ℝ → E}
    (hα : 0 < α) (hT : 0 < T) (hf : IntegrableOn f (Ioo 0 T)) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), RiemannLiouvilleIntegrable α 0 f t := by
  let μ : Measure ℝ := volume.restrict (Ioo 0 T)
  obtain ⟨hK_int, hK_val⟩ := integrableOn_rpow_div_gamma_Ioo hα hT
  have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
  let k : ℝ → ℝ → ℝ≥0∞ := fun t s ↦
    if s < t then ENNReal.ofReal ((t - s) ^ (α - 1) / Real.Gamma α) else 0
  have hk_meas : Measurable (Function.uncurry k) :=
    Measurable.ite (isOpen_lt continuous_snd continuous_fst).measurableSet
      ((((measurable_fst.sub measurable_snd).pow_const _).div_const _).ennreal_ofReal)
      measurable_const
  obtain ⟨-, hcol⟩ := causalKernel_row_col_le
    (fun u hu ↦ div_nonneg (Real.rpow_nonneg hu.1.le _) hG.le) hK_int hK_val.le
  have hjoint : AEMeasurable (fun p : ℝ × ℝ ↦ k p.1 p.2 * ‖f p.2‖ₑ) (μ.prod μ) :=
    hk_meas.aemeasurable.mul hf.aestronglyMeasurable.eNorm.comp_snd
  have htot : ∫⁻ t, ∫⁻ s, k t s * ‖f s‖ₑ ∂μ ∂μ < ⊤ := by
    rw [lintegral_lintegral_swap hjoint]
    have hpull : ∀ s, ∫⁻ t, k t s * ‖f s‖ₑ ∂μ = (∫⁻ t, k t s ∂μ) * ‖f s‖ₑ := fun s ↦
      lintegral_mul_const _ (hk_meas.comp measurable_prodMk_right)
    simp_rw [hpull]
    calc ∫⁻ s, (∫⁻ t, k t s ∂μ) * ‖f s‖ₑ ∂μ
        ≤ ∫⁻ s, ENNReal.ofReal (T ^ α / Real.Gamma (α + 1)) * ‖f s‖ₑ ∂μ :=
          lintegral_mono_ae (hcol.mono fun s hs ↦ by gcongr)
      _ = ENNReal.ofReal (T ^ α / Real.Gamma (α + 1)) * ∫⁻ s, ‖f s‖ₑ ∂μ :=
          lintegral_const_mul'' _ hf.aestronglyMeasurable.eNorm
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.2
  filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_lt_top' hjoint.lintegral_prod_right'
    htot.ne] with t ht hfin
  have hsub : Ioo 0 t ⊆ Ioo 0 T := Ioo_subset_Ioo_right ht.2.le
  refine ⟨(((measurable_const.sub measurable_id).pow_const _).div_const _).aestronglyMeasurable.smul
    (hf.aestronglyMeasurable.mono_set hsub), lt_of_le_of_lt ?_ hfin⟩
  rw [← Measure.restrict_restrict_of_subset hsub, ← lintegral_indicator measurableSet_Ioo]
  refine lintegral_mono_ae <| (ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ ?_
  by_cases hst : s < t
  · have hmem : s ∈ Ioo 0 t := ⟨hs.1, hst⟩
    rw [indicator_of_mem hmem, eNorm_smul,
      Real.eNorm_eq_ofReal (div_nonneg (Real.rpow_nonneg (sub_pos.mpr hst).le _) hG.le)]
    simp [k, hst]
  · have hnot : s ∉ Ioo 0 t := fun h ↦ hst h.2
    rw [indicator_of_notMem hnot]; simp [k, hst]

end NormedLp

section BanachLpCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Almost-everywhere Riemann–Liouville semigroup theorem** on $L^1(0, T; E)$. -/
theorem riemannLiouvilleIntegral_riemannLiouvilleIntegral_ae_of_integrableOn {α β T : ℝ}
    {f : ℝ → E} (hα : 0 < α) (hβ : 0 < β) (hT : 0 < T) (hf : IntegrableOn f (Ioo 0 T)) :
    riemannLiouvilleIntegral α 0 (riemannLiouvilleIntegral β 0 f) =ᵐ[volume.restrict (Ioo 0 T)]
      riemannLiouvilleIntegral (α + β) 0 f := by
  have hGα : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
  have hGβ : 0 < Real.Gamma β := Real.Gamma_pos_of_pos hβ
  have hGαβ : 0 < Real.Gamma (α + β) := Real.Gamma_pos_of_pos (by linarith)
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
    ae_riemannLiouvilleIntegrable_of_integrableOn (by linarith : 0 < α + β) hT hf] with x hx hx_int
  let μx : Measure ℝ := volume.restrict (Ioo 0 x)
  have hf_meas : AEStronglyMeasurable f μx :=
    hf.aestronglyMeasurable.mono_set (Ioo_subset_Ioo_right hx.2.le)
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 < p.1}
  have hS : MeasurableSet S := (isOpen_lt continuous_snd continuous_fst).measurableSet
  let K : ℝ × ℝ → E := S.indicator fun p ↦
    (((x - p.1) ^ (α - 1) / Real.Gamma α) * ((p.1 - p.2) ^ (β - 1) / Real.Gamma β)) • f p.2
  have hK_meas : AEStronglyMeasurable K (μx.prod μx) :=
    AEStronglyMeasurable.indicator
      (((((measurable_const.sub measurable_fst).pow_const _).div_const _).mul
        (((measurable_fst.sub measurable_snd).pow_const _).div_const _)).aestronglyMeasurable.smul
        hf_meas.comp_snd) hS
  have hbeta : ∀ s ∈ Ioo 0 x,
      (∫ t in Ioo s x,
        ((x - t) ^ (α - 1) / Real.Gamma α) * ((t - s) ^ (β - 1) / Real.Gamma β)) =
        (x - s) ^ (α + β - 1) / Real.Gamma (α + β) := fun s hs ↦ by
    have hpull : (∫ t in Ioo s x,
        ((x - t) ^ (α - 1) / Real.Gamma α) * ((t - s) ^ (β - 1) / Real.Gamma β)) =
        (Real.Gamma β)⁻¹ * riemannLiouvilleIntegral α s (fun t ↦ (t - s) ^ (β - 1)) x := by
      rw [riemannLiouvilleIntegral_def, ← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by rw [smul_eq_mul]; ring
    rw [hpull, riemannLiouvilleIntegral_sub_rpow hα (by linarith) hs.2,
      show β - 1 + 1 = β by ring, show α + (β - 1) + 1 = α + β by ring,
      show α + (β - 1) = α + β - 1 by ring]
    field_simp [hGβ.ne']
  have hK_int : IntegrableOn K (Ioo 0 x ×ˢ Ioo 0 x) (volume.prod volume) := by
    rw [IntegrableOn, ← Measure.prod_restrict]; refine ⟨hK_meas, ?_⟩; rw [HasFiniteIntegral]
    let k : ℝ → ℝ → ℝ≥0∞ := fun t s ↦ if s < t then ENNReal.ofReal
      (((x - t) ^ (α - 1) / Real.Gamma α) * ((t - s) ^ (β - 1) / Real.Gamma β)) else 0
    have hk_meas : Measurable (Function.uncurry k) := Measurable.ite hS
      (((((measurable_const.sub measurable_fst).pow_const _).div_const _).mul
        (((measurable_fst.sub measurable_snd).pow_const _).div_const _)).ennreal_ofReal)
      measurable_const
    have hjoint : AEMeasurable (fun p : ℝ × ℝ ↦ k p.1 p.2 * ‖f p.2‖ₑ) (μx.prod μx) :=
      hk_meas.aemeasurable.mul hf_meas.eNorm.comp_snd
    have hle_prod : ∫⁻ p, ‖K p‖ₑ ∂(μx.prod μx) ≤ ∫⁻ s, ∫⁻ t, k t s * ‖f s‖ₑ ∂μx ∂μx := by
      rw [← lintegral_lintegral_swap hjoint, ← lintegral_prod _ hjoint]
      have hae_mem : ∀ᵐ p ∂(μx.prod μx), p ∈ Ioo 0 x ×ˢ Ioo 0 x := by
        rw [Measure.prod_restrict]; exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)
      refine lintegral_mono_ae <| hae_mem.mono fun p hp ↦ ?_
      dsimp only [K]
      by_cases hst : p.2 < p.1
      · have hnn : 0 ≤ ((x - p.1) ^ (α - 1) / Real.Gamma α) *
            ((p.1 - p.2) ^ (β - 1) / Real.Gamma β) :=
          mul_nonneg (div_nonneg (Real.rpow_nonneg (sub_pos.mpr hp.1.2).le _) hGα.le)
            (div_nonneg (Real.rpow_nonneg (sub_pos.mpr hst).le _) hGβ.le)
        have hmem : p ∈ S := hst
        rw [indicator_of_mem hmem, eNorm_smul, Real.eNorm_eq_ofReal hnn]; simp [k, hst]
      · have hnot : p ∉ S := hst
        rw [indicator_of_notMem hnot]; simp [k, hst]
    refine lt_of_le_of_lt hle_prod ?_
    have hcongr_s : ∫⁻ s, ∫⁻ t, k t s * ‖f s‖ₑ ∂μx ∂μx =
        ∫⁻ s, ‖((x - s) ^ (α + β - 1) / Real.Gamma (α + β)) • f s‖ₑ ∂μx := by
      refine lintegral_congr_ae <| (ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ ?_
      dsimp only
      have hmul : ∫⁻ t, k t s * ‖f s‖ₑ ∂μx = (∫⁻ t, k t s ∂μx) * ‖f s‖ₑ :=
        lintegral_mul_const _ (hk_meas.comp measurable_prodMk_right)
      rw [hmul]
      have hsub_s : Ioo s x ⊆ Ioo 0 x := Ioo_subset_Ioo_left hs.1.le
      have hk_int_s : IntegrableOn
          (fun t ↦ ((x - t) ^ (α - 1) / Real.Gamma α) * ((t - s) ^ (β - 1) / Real.Gamma β))
          (Ioo s x) := by
        by_contra hni
        linarith [hbeta s hs, integral_undef hni,
          div_pos (Real.rpow_pos_of_pos (sub_pos.mpr hs.2) (α + β - 1)) hGαβ]
      have h1 : ∫⁻ t, k t s ∂μx = ∫⁻ t in Ioo s x, ENNReal.ofReal
          (((x - t) ^ (α - 1) / Real.Gamma α) * ((t - s) ^ (β - 1) / Real.Gamma β)) := by
        calc ∫⁻ t, k t s ∂μx = ∫⁻ t, (Ioo s x).indicator (fun t ↦ ENNReal.ofReal
              (((x - t) ^ (α - 1) / Real.Gamma α) * ((t - s) ^ (β - 1) / Real.Gamma β))) t ∂μx :=
              lintegral_congr_ae <| (ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ by
                by_cases hst : s < t
                · have hmem : t ∈ Ioo s x := ⟨hst, ht.2⟩
                  rw [indicator_of_mem hmem]; simp [k, hst]
                · have hnot : t ∉ Ioo s x := fun h ↦ hst h.1
                  rw [indicator_of_notMem hnot]; simp [k, hst]
          _ = _ := by
              rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict_of_subset hsub_s]
      rw [h1, ← ofReal_integral_eq_lintegral_ofReal hk_int_s
        ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦
          mul_nonneg (div_nonneg (Real.rpow_nonneg (sub_pos.mpr ht.2).le _) hGα.le)
            (div_nonneg (Real.rpow_nonneg (sub_pos.mpr ht.1).le _) hGβ.le)),
        hbeta s hs, eNorm_smul,
        Real.eNorm_eq_ofReal (div_nonneg (Real.rpow_nonneg (sub_pos.mpr hs.2).le _) hGαβ.le)]
    rw [hcongr_s]; exact hx_int.2
  have hlhs : riemannLiouvilleIntegral α 0 (riemannLiouvilleIntegral β 0 f) x =
      ∫ t in Ioo 0 x, ∫ s in Ioo 0 x, K (t, s) := by
    rw [riemannLiouvilleIntegral_def]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have hslice : ∫ s in Ioo 0 x, K (t, s) = ∫ s in Ioo 0 x, (Ioo 0 t).indicator
        (fun s ↦ ((x - t) ^ (α - 1) / Real.Gamma α) •
          (((t - s) ^ (β - 1) / Real.Gamma β) • f s)) s :=
      setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
        dsimp only [K]; by_cases hst : s < t
        · have hmemS : (t, s) ∈ S := hst
          have hmem : s ∈ Ioo 0 t := ⟨hs.1, hst⟩
          rw [indicator_of_mem hmemS, indicator_of_mem hmem, smul_smul]
        · have hnotS : (t, s) ∉ S := hst
          have hnot : s ∉ Ioo 0 t := fun h ↦ hst h.2
          rw [indicator_of_notMem hnotS, indicator_of_notMem hnot]
    rw [hslice, integral_indicator measurableSet_Ioo,
      Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_right ht.2.le),
      integral_smul, riemannLiouvilleIntegral_def]
  have hrhs : ∫ s in Ioo 0 x, ∫ t in Ioo 0 x, K (t, s) =
      riemannLiouvilleIntegral (α + β) 0 f x := by
    rw [riemannLiouvilleIntegral_def]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have hslice : ∫ t in Ioo 0 x, K (t, s) = ∫ t in Ioo 0 x, (Ioo s x).indicator
        (fun t ↦ (((x - t) ^ (α - 1) / Real.Gamma α) *
          ((t - s) ^ (β - 1) / Real.Gamma β)) • f s) t :=
      setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by
        dsimp only [K]; by_cases hst : s < t
        · have hmemS : (t, s) ∈ S := hst
          have hmem : t ∈ Ioo s x := ⟨hst, ht.2⟩
          rw [indicator_of_mem hmemS, indicator_of_mem hmem]
        · have hnotS : (t, s) ∉ S := hst
          have hnot : t ∉ Ioo s x := fun h ↦ hst h.1
          rw [indicator_of_notMem hnotS, indicator_of_notMem hnot]
    rw [hslice, integral_indicator measurableSet_Ioo,
      Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_left hs.1.le),
      integral_smul_const, hbeta s hs]
  rw [hlhs, ← setIntegral_prod K hK_int, ← setIntegral_prod_swap,
    setIntegral_prod (fun p : ℝ × ℝ ↦ K p.swap) hK_int.swap]; exact hrhs

/-- **Almost-everywhere Riemann–Liouville semigroup theorem** on $L^2(0, T; E)$. -/
theorem riemannLiouvilleIntegral_riemannLiouvilleIntegral_ae {α β T : ℝ} {f : ℝ → E}
    (hα : 0 < α) (hβ : 0 < β) (hT : 0 < T) (hf : MemLp f 2 (volume.restrict (Ioo 0 T))) :
    riemannLiouvilleIntegral α 0 (riemannLiouvilleIntegral β 0 f) =ᵐ[volume.restrict (Ioo 0 T)]
      riemannLiouvilleIntegral (α + β) 0 f :=
  riemannLiouvilleIntegral_riemannLiouvilleIntegral_ae_of_integrableOn hα hβ hT
    (hf.integrable one_le_two)

/-- **Almost-everywhere right-sided Riemann–Liouville semigroup theorem** on $L^2(0, T; E)$. -/
theorem rightRiemannLiouvilleIntegral_rightRiemannLiouvilleIntegral_ae {α β T : ℝ} {f : ℝ → E}
    (hα : 0 < α) (hβ : 0 < β) (hT : 0 < T) (hf : MemLp f 2 (volume.restrict (Ioo 0 T))) :
    rightRiemannLiouvilleIntegral α T (rightRiemannLiouvilleIntegral β T f)
      =ᵐ[volume.restrict (Ioo 0 T)] rightRiemannLiouvilleIntegral (α + β) T f := by
  let μ : Measure ℝ := volume.restrict (Ioo 0 T)
  have hmp : MeasurePreserving (fun u : ℝ ↦ T - u) μ μ := by
    simpa [μ, sub_self, sub_zero] using measurePreserving_sub_left_Ioo T 0 T
  have hcomp := hmp.quasiMeasurePreserving.ae_eq_comp
    (riemannLiouvilleIntegral_riemannLiouvilleIntegral_ae hα hβ hT (hf.comp_measurePreserving hmp))
  refine hcomp.mp (Eventually.of_forall fun t ht ↦ ?_)
  dsimp only [Function.comp_apply] at ht
  rw [rightRiemannLiouvilleIntegral_eq_riemannLiouvilleIntegral_timeReversal,
    rightRiemannLiouvilleIntegral_eq_riemannLiouvilleIntegral_timeReversal,
    show timeReversal T (rightRiemannLiouvilleIntegral β T f) =
      riemannLiouvilleIntegral β 0 (timeReversal T f) by
      ext u; simp [riemannLiouvilleIntegral_timeReversal_eq]]
  exact ht

/-- If $f$ is integrable on `Ioo 0 T` and $\int_{(0, t)} f = 0$ a.e. on `Ioo 0 T`, then
$f = 0$ a.e. on `Ioo 0 T`. -/
theorem ae_eq_zero_of_setIntegral_Ioo_ae_eq_zero {T : ℝ} {f : ℝ → E}
    (hf : IntegrableOn f (Ioo 0 T))
    (hzero : (fun t ↦ ∫ s in Ioo 0 t, f s) =ᵐ[volume.restrict (Ioo 0 T)] 0) :
    f =ᵐ[volume.restrict (Ioo 0 T)] 0 := by
  let g : ℝ → E := (Ioo 0 T).indicator f
  have hg : Integrable g volume := (integrable_indicator_iff measurableSet_Ioo).mpr hf
  have hprim_cont : Continuous (fun t ↦ ∫ s in (0 : ℝ)..t, g s) :=
    intervalIntegral.continuous_primitive (fun a b ↦ hg.intervalIntegrable) 0
  have hae_eq : (fun t ↦ ∫ s in (0 : ℝ)..t, g s) =ᵐ[volume.restrict (Ioo 0 T)]
      (fun t ↦ ∫ s in Ioo 0 t, f s) :=
    (ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ by
      dsimp only
      rw [intervalIntegral.integral_of_le ht.1.le, integral_Ioc_eq_integral_Ioo]
      exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦
        indicator_of_mem (⟨hs.1, hs.2.trans ht.2⟩ : s ∈ Ioo 0 T) f
  have hall_zero : ∀ t ∈ Ioo 0 T, ∫ s in (0 : ℝ)..t, g s = 0 :=
    Measure.eqOn_open_of_ae_eq (EventuallyEq.trans hae_eq hzero) isOpen_Ioo
      hprim_cont.continuousOn continuousOn_const
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
    ae_restrict_of_ae (LocallyIntegrable.ae_hasDerivAt_integral hg.locallyIntegrable)] with
    x hx hx_deriv
  have hmem_nhds : Ioo 0 T ∈ 𝓝 x := Ioo_mem_nhds hx.1 hx.2
  have hd0 : HasDerivAt (fun t ↦ ∫ s in (0 : ℝ)..t, g s) 0 x :=
    (hasDerivAt_const x (0 : E)).congr_of_eventuallyEq <|
      Filter.eventually_of_mem hmem_nhds fun t ht ↦ hall_zero t ht
  simpa [g, indicator_of_mem hx] using (hx_deriv 0).unique hd0

/-- **Almost-everywhere injectivity of `riemannLiouvilleIntegral α 0`** on $L^2(0, T; E)$ for
$0 < \alpha < 1$. -/
theorem ae_eq_zero_of_riemannLiouvilleIntegral_ae_eq_zero {α T : ℝ} {f : ℝ → E}
    (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T) (hf : MemLp f 2 (volume.restrict (Ioo 0 T)))
    (hzero : riemannLiouvilleIntegral α 0 f =ᵐ[volume.restrict (Ioo 0 T)] 0) :
    f =ᵐ[volume.restrict (Ioo 0 T)] 0 := by
  have hsemi := riemannLiouvilleIntegral_riemannLiouvilleIntegral_ae (by linarith : 0 < 1 - α)
    hα0 hT hf
  rw [sub_add_cancel] at hsemi
  refine ae_eq_zero_of_setIntegral_Ioo_ae_eq_zero (hf.integrable one_le_two) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hsemi] with t ht ht_eq
  dsimp only [Pi.zero_apply]
  rw [← riemannLiouvilleIntegral_one, ← ht_eq,
    riemannLiouvilleIntegral_congr_ae_Ioo (Ioo_subset_Icc_self ht) hzero,
    riemannLiouvilleIntegral_zero]

/-- **Almost-everywhere injectivity of `rightRiemannLiouvilleIntegral α T`** on $L^2(0, T; E)$ for
$0 < \alpha < 1$. -/
theorem ae_eq_zero_of_rightRiemannLiouvilleIntegral_ae_eq_zero {α T : ℝ} {f : ℝ → E}
    (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T) (hf : MemLp f 2 (volume.restrict (Ioo 0 T)))
    (hzero : rightRiemannLiouvilleIntegral α T f =ᵐ[volume.restrict (Ioo 0 T)] 0) :
    f =ᵐ[volume.restrict (Ioo 0 T)] 0 := by
  let μ : Measure ℝ := volume.restrict (Ioo 0 T)
  have hmp : MeasurePreserving (fun u : ℝ ↦ T - u) μ μ := by
    simpa [μ, sub_self, sub_zero] using measurePreserving_sub_left_Ioo T 0 T
  have hrl_zero : riemannLiouvilleIntegral α 0 (timeReversal T f) =ᵐ[μ] 0 :=
    (hmp.quasiMeasurePreserving.ae_eq_comp hzero).mp (Eventually.of_forall fun u hu ↦ by
      simpa [riemannLiouvilleIntegral_timeReversal_eq] using hu)
  exact (hmp.quasiMeasurePreserving.ae_eq_comp
    (ae_eq_zero_of_riemannLiouvilleIntegral_ae_eq_zero hα0 hα1 hT
      (hf.comp_measurePreserving hmp) hrl_zero)).mp
    (Eventually.of_forall fun t ht ↦ by simpa [timeReversal_apply] using ht)

end BanachLpCalculus

section HilbertAdjointAndIBP

/-- **Fubini fractional adjointness on real inner-product spaces**: for $\alpha > 0$, $T > 0$, and
$f, g \in L^2(0, T; H)$,
$\int_{(0, T)} \langle (I_{0^+}^\alpha f)(t), g(t) \rangle\,\mathrm{d}t =
\int_{(0, T)} \langle f(t), (I_{T^-}^\alpha g)(t) \rangle\,\mathrm{d}t$. -/
theorem integral_inner_riemannLiouvilleIntegral_Ioo_eq
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {α T : ℝ} {f g : ℝ → H} (hα : 0 < α) (hT : 0 < T)
    (hf : MemLp f 2 (volume.restrict (Ioo 0 T))) (hg : MemLp g 2 (volume.restrict (Ioo 0 T))) :
    (∫ t in Ioo 0 T, inner ℝ (riemannLiouvilleIntegral α 0 f t) (g t)) =
      ∫ t in Ioo 0 T, inner ℝ (f t) (rightRiemannLiouvilleIntegral α T g t) := by
  by_cases hH : CompleteSpace H
  swap
  · simp [riemannLiouvilleIntegral_def, rightRiemannLiouvilleIntegral_def,
      integral_of_not_completeSpace hH]
  let μ : Measure ℝ := volume.restrict (Ioo 0 T)
  have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 < p.1}
  have hS : MeasurableSet S := (isOpen_lt continuous_snd continuous_fst).measurableSet
  let Φ : ℝ × ℝ → ℝ := S.indicator fun p ↦
    ((p.1 - p.2) ^ (α - 1) / Real.Gamma α) * inner ℝ (f p.2) (g p.1)
  have hΦ_meas : AEStronglyMeasurable Φ (μ.prod μ) := AEStronglyMeasurable.indicator
    ((((measurable_fst.sub measurable_snd).pow_const _).div_const _).aestronglyMeasurable.mul
      (continuous_inner.comp_aestronglyMeasurable
        (hf.aestronglyMeasurable.comp_snd.prodMk hg.aestronglyMeasurable.comp_fst))) hS
  have hΦ_int : IntegrableOn Φ (Ioo 0 T ×ˢ Ioo 0 T) (volume.prod volume) := by
    rw [IntegrableOn, ← Measure.prod_restrict]; refine ⟨hΦ_meas, ?_⟩; rw [HasFiniteIntegral]
    let k : ℝ → ℝ → ℝ≥0∞ := fun t s ↦
      if s < t then ENNReal.ofReal ((t - s) ^ (α - 1) / Real.Gamma α) else 0
    have hk_meas : Measurable (Function.uncurry k) := Measurable.ite hS
      ((((measurable_fst.sub measurable_snd).pow_const _).div_const _).ennreal_ofReal)
      measurable_const
    have hjoint : AEMeasurable (fun p : ℝ × ℝ ↦ k p.1 p.2 * ‖f p.2‖ₑ * ‖g p.1‖ₑ) (μ.prod μ) :=
      (hk_meas.aemeasurable.mul hf.aestronglyMeasurable.eNorm.comp_snd).mul
        hg.aestronglyMeasurable.eNorm.comp_fst
    have hle1 : ∫⁻ p, ‖Φ p‖ₑ ∂(μ.prod μ) ≤ ∫⁻ t, (∫⁻ s, k t s * ‖f s‖ₑ ∂μ) * ‖g t‖ₑ ∂μ := by
      have hpull : ∀ t, ∫⁻ s, k t s * ‖f s‖ₑ * ‖g t‖ₑ ∂μ =
          (∫⁻ s, k t s * ‖f s‖ₑ ∂μ) * ‖g t‖ₑ := fun t ↦
        lintegral_mul_const'' _ ((hk_meas.comp measurable_prodMk_left).aemeasurable.mul
          hf.aestronglyMeasurable.eNorm)
      simp_rw [← hpull]
      rw [← lintegral_prod _ hjoint]
      refine lintegral_mono_ae (Eventually.of_forall fun p ↦ ?_)
      dsimp only [Φ]
      by_cases hst : p.2 < p.1
      · have hnn : 0 ≤ (p.1 - p.2) ^ (α - 1) / Real.Gamma α :=
          div_nonneg (Real.rpow_nonneg (sub_pos.mpr hst).le _) hG.le
        have hmemS : p ∈ S := hst
        rw [indicator_of_mem hmemS, eNorm_mul, Real.eNorm_eq_ofReal hnn]
        simp only [k, hst, ↓reduceIte]
        calc ENNReal.ofReal ((p.1 - p.2) ^ (α - 1) / Real.Gamma α) * ‖inner ℝ (f p.2) (g p.1)‖ₑ
            ≤ ENNReal.ofReal ((p.1 - p.2) ^ (α - 1) / Real.Gamma α) * (‖f p.2‖ₑ * ‖g p.1‖ₑ) := by
              gcongr
              calc ‖inner ℝ (f p.2) (g p.1)‖ₑ
                  = ENNReal.ofReal ‖inner ℝ (f p.2) (g p.1)‖ := (ofReal_norm _).symm
                _ ≤ ENNReal.ofReal (‖f p.2‖ * ‖g p.1‖) :=
                    ENNReal.ofReal_le_ofReal (norm_inner_le_norm _ _)
                _ = ‖f p.2‖ₑ * ‖g p.1‖ₑ := by
                    rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm]
          _ = ENNReal.ofReal ((p.1 - p.2) ^ (α - 1) / Real.Gamma α) * ‖f p.2‖ₑ * ‖g p.1‖ₑ := by
              ring
      · have hnotS : p ∉ S := hst
        rw [indicator_of_notMem hnotS]; simp [k, hst]
    refine lt_of_le_of_lt hle1 ?_
    obtain ⟨hK_int, hK_val⟩ := integrableOn_rpow_div_gamma_Ioo hα hT
    obtain ⟨hrow, hcol⟩ := causalKernel_row_col_le
      (fun u hu ↦ div_nonneg (Real.rpow_nonneg hu.1.le _) hG.le) hK_int hK_val.le
    let U : ℝ → ℝ≥0∞ := fun t ↦ ∫⁻ s, k t s * ‖f s‖ₑ ∂μ
    have hU_meas : AEMeasurable U μ :=
      (hk_meas.aemeasurable.mul hf.aestronglyMeasurable.eNorm.comp_snd).lintegral_prod_right'
    have hU_L2 : eLpNorm U 2 μ < ⊤ := by
      refine (TauCeti.eLpNorm_lintegral_mul_le hk_meas.aemeasurable
        hf.aestronglyMeasurable.eNorm one_le_two hrow hcol).trans_lt ?_
      rw [eLpNorm_eNorm f hf.aestronglyMeasurable]
      exact ENNReal.mul_lt_top
        (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
          (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)) hf.eLpNorm_lt_top
    refine lt_of_le_of_lt (ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
      hU_meas hg.aestronglyMeasurable.eNorm) ?_
    have h1 : (∫⁻ t, U t ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) = eLpNorm U 2 μ := by
      simpa using (eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        hU_meas.aestronglyMeasurable).symm
    have h2 : (∫⁻ t, ‖g t‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) = eLpNorm g 2 μ := by
      simpa using (eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        hg.aestronglyMeasurable).symm
    rw [h1, h2]; exact ENNReal.mul_lt_top hU_L2 hg.eLpNorm_lt_top
  have hae_g : ∀ᵐ s ∂μ, RightRiemannLiouvilleIntegrable α T g s := by
    have hmp : MeasurePreserving (fun u : ℝ ↦ T - u) μ μ := by
      simpa [μ, sub_self, sub_zero] using measurePreserving_sub_left_Ioo T 0 T
    exact (hmp.quasiMeasurePreserving.ae (ae_riemannLiouvilleIntegrable_of_integrableOn hα hT
      ((hg.comp_measurePreserving hmp).integrable one_le_two))).mono fun s hs ↦
      rightRiemannLiouvilleIntegrable_iff_riemannLiouvilleIntegrable_timeReversal.mpr hs
  have hlhs : (∫ t in Ioo 0 T, inner ℝ (riemannLiouvilleIntegral α 0 f t) (g t)) =
      ∫ t in Ioo 0 T, ∫ s in Ioo 0 T, Φ (t, s) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_riemannLiouvilleIntegrable_of_integrableOn hα hT (hf.integrable one_le_two)] with
      t ht ht_int
    have hclm := ContinuousLinearMap.integral_comp_comm (innerSLFlip ℝ (g t)) ht_int
    change ∫ s in Ioo 0 t, inner ℝ (((t - s) ^ (α - 1) / Real.Gamma α) • f s) (g t) =
      inner ℝ (riemannLiouvilleIntegral α 0 f t) (g t) at hclm
    have hslice : ∫ s in Ioo 0 T, Φ (t, s) = ∫ s in Ioo 0 T, (Ioo 0 t).indicator
        (fun s ↦ inner ℝ (((t - s) ^ (α - 1) / Real.Gamma α) • f s) (g t)) s :=
      setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
        dsimp only [Φ]; by_cases hst : s < t
        · have hmemS : (t, s) ∈ S := hst
          have hmem : s ∈ Ioo 0 t := ⟨hs.1, hst⟩
          rw [indicator_of_mem hmemS, indicator_of_mem hmem, real_inner_smul_left]
        · have hnotS : (t, s) ∉ S := hst
          have hnot : s ∉ Ioo 0 t := fun h ↦ hst h.2
          rw [indicator_of_notMem hnotS, indicator_of_notMem hnot]
    rw [← hclm, hslice, integral_indicator measurableSet_Ioo,
      Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_right ht.2.le)]
  have hrhs : ∫ s in Ioo 0 T, ∫ t in Ioo 0 T, Φ (t, s) =
      ∫ s in Ioo 0 T, inner ℝ (f s) (rightRiemannLiouvilleIntegral α T g s) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hae_g] with s hs hs_int
    have hclm := ContinuousLinearMap.integral_comp_comm (innerSL ℝ (f s)) hs_int
    change ∫ t in Ioo s T, inner ℝ (f s) (((t - s) ^ (α - 1) / Real.Gamma α) • g t) =
      inner ℝ (f s) (rightRiemannLiouvilleIntegral α T g s) at hclm
    have hslice : ∫ t in Ioo 0 T, Φ (t, s) = ∫ t in Ioo 0 T, (Ioo s T).indicator
        (fun t ↦ inner ℝ (f s) (((t - s) ^ (α - 1) / Real.Gamma α) • g t)) t :=
      setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by
        dsimp only [Φ]; by_cases hst : s < t
        · have hmemS : (t, s) ∈ S := hst
          have hmem : t ∈ Ioo s T := ⟨hst, ht.2⟩
          rw [indicator_of_mem hmemS, indicator_of_mem hmem, real_inner_smul_right]
        · have hnotS : (t, s) ∉ S := hst
          have hnot : t ∉ Ioo s T := fun h ↦ hst h.1
          rw [indicator_of_notMem hnotS, indicator_of_notMem hnot]
    rw [← hclm, hslice, integral_indicator measurableSet_Ioo,
      Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_left hs.1.le)]
  rw [hlhs, ← setIntegral_prod Φ hΦ_int, ← setIntegral_prod_swap,
    setIntegral_prod (fun p : ℝ × ℝ ↦ Φ p.swap) hΦ_int.swap]; exact hrhs

/-- Scalar specialization of Fubini fractional adjointness on $L^2(0, T)$. -/
theorem integral_riemannLiouvilleIntegral_mul_eq {α T : ℝ} {f g : ℝ → ℝ}
    (hα : 0 < α) (hT : 0 < T)
    (hf : MemLp f 2 (volume.restrict (Ioo 0 T))) (hg : MemLp g 2 (volume.restrict (Ioo 0 T))) :
    (∫ t in Ioo 0 T, riemannLiouvilleIntegral α 0 f t * g t) =
      ∫ t in Ioo 0 T, f t * rightRiemannLiouvilleIntegral α T g t := by
  simpa [mul_comm] using integral_inner_riemannLiouvilleIntegral_Ioo_eq hα hT hf hg

private lemma memLp_of_continuousOn_Icc {F : Type*} [NormedAddCommGroup F]
    {T : ℝ} {f : ℝ → F} (hf : ContinuousOn f (Icc 0 T)) (p : ℝ≥0∞) :
    MemLp f p (volume.restrict (Ioo 0 T)) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  exact MemLp.of_bound ((hf.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo) C
    ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ hC t (Ioo_subset_Icc_self ht))

/-- **$C^1([0, T], H)$ Caputo integration by parts** (for `ContDiffOn ℝ 1` on `Icc 0 T`). -/
theorem integral_inner_caputoDeriv_sub_rightCaputoDeriv_of_contDiffOn
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {γ T : ℝ} {v w : ℝ → H} (hγ1 : γ < 1) (hT : 0 < T)
    (hv : ContDiffOn ℝ 1 v (Icc 0 T)) (hw : ContDiffOn ℝ 1 w (Icc 0 T)) :
    (∫ t in Ioo 0 T,
        (inner ℝ (caputoDeriv γ 0 v t) (w t) - inner ℝ (rightCaputoDeriv γ T w t) (v t))) =
      inner ℝ (w T) (riemannLiouvilleIntegral (1 - γ) 0 v T) -
        inner ℝ (v 0) (rightRiemannLiouvilleIntegral (1 - γ) T w 0) := by
  have h1γ : 0 < 1 - γ := by linarith
  let gv : ℝ → H := derivWithin v (Icc 0 T)
  let gw : ℝ → H := derivWithin w (Icc 0 T)
  have hgv_cont : ContinuousOn gv (Icc 0 T) :=
    hv.continuousOn_derivWithin (uniqueDiffOn_Icc hT) le_rfl
  have hgw_cont : ContinuousOn gw (Icc 0 T) :=
    hw.continuousOn_derivWithin (uniqueDiffOn_Icc hT) le_rfl
  have hgv_eq : ∀ s ∈ Ioo 0 T, gv s = deriv v s :=
    fun s hs ↦ derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)
  have hgw_eq : ∀ s ∈ Ioo 0 T, gw s = deriv w s :=
    fun s hs ↦ derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)
  have hv_ftc : ∀ t ∈ Icc 0 T, v t = v 0 + riemannLiouvilleIntegral 1 0 gv t := fun t ht ↦ by
    rw [riemannLiouvilleIntegral_one,
      setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ hgv_eq s ⟨hs.1, hs.2.trans_le ht.2⟩,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.1,
      intervalIntegral.integral_deriv_of_contDiffOn_Icc (hv.mono (Icc_subset_Icc_right ht.2)) ht.1,
      add_sub_cancel]
  have hw_ftc : ∀ t ∈ Icc 0 T, w t = w T - rightRiemannLiouvilleIntegral 1 T gw t := fun t ht ↦ by
    rw [rightRiemannLiouvilleIntegral_one,
      setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ hgw_eq s ⟨ht.1.trans_lt hs.1, hs.2⟩,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.2,
      intervalIntegral.integral_deriv_of_contDiffOn_Icc (hw.mono (Icc_subset_Icc_left ht.1)) ht.2,
      sub_sub_cancel]
  let Lv : ℝ → H := riemannLiouvilleIntegral (1 - γ) 0 gv
  let Rw : ℝ → H := rightRiemannLiouvilleIntegral (1 - γ) T gw
  have hLv_cont : ContinuousOn Lv (Icc 0 T) :=
    continuousOn_riemannLiouvilleIntegral h1γ hT.le hgv_cont
  have hRw_cont : ContinuousOn Rw (Icc 0 T) :=
    continuousOn_rightRiemannLiouvilleIntegral h1γ hT.le hgw_cont
  have hI1v_cont : ContinuousOn (riemannLiouvilleIntegral 1 0 gv) (Icc 0 T) :=
    continuousOn_riemannLiouvilleIntegral one_pos hT.le hgv_cont
  have hR1w_cont : ContinuousOn (rightRiemannLiouvilleIntegral 1 T gw) (Icc 0 T) :=
    continuousOn_rightRiemannLiouvilleIntegral one_pos hT.le hgw_cont
  have hcap_v : ∀ t ∈ Ioo 0 T, caputoDeriv γ 0 v t = Lv t := fun t ht ↦ by
    rw [caputoDeriv_def]
    exact riemannLiouvilleIntegral_congr fun s hs ↦ (hgv_eq s ⟨hs.1, hs.2.trans ht.2⟩).symm
  have hcap_w : ∀ t ∈ Ioo 0 T, rightCaputoDeriv γ T w t = -Rw t := fun t ht ↦ by
    rw [rightCaputoDeriv_def, neg_inj]
    exact rightRiemannLiouvilleIntegral_congr fun s hs ↦ (hgw_eq s ⟨ht.1.trans hs.1, hs.2⟩).symm
  have hint1 : IntegrableOn (fun t ↦ inner ℝ (Lv t) (w T)) (Ioo 0 T) :=
    (memLp_of_continuousOn_Icc (hLv_cont.inner continuousOn_const) 1).integrable le_rfl
  have hint2 : IntegrableOn
      (fun t ↦ inner ℝ (Lv t) (rightRiemannLiouvilleIntegral 1 T gw t)) (Ioo 0 T) :=
    (memLp_of_continuousOn_Icc (hLv_cont.inner hR1w_cont) 1).integrable le_rfl
  have hint3 : IntegrableOn (fun t ↦ inner ℝ (Rw t) (v 0)) (Ioo 0 T) :=
    (memLp_of_continuousOn_Icc (hRw_cont.inner continuousOn_const) 1).integrable le_rfl
  have hint4 : IntegrableOn
      (fun t ↦ inner ℝ (Rw t) (riemannLiouvilleIntegral 1 0 gv t)) (Ioo 0 T) :=
    (memLp_of_continuousOn_Icc (hRw_cont.inner hI1v_cont) 1).integrable le_rfl
  have hint_lhs : (∫ t in Ioo 0 T,
      (inner ℝ (caputoDeriv γ 0 v t) (w t) - inner ℝ (rightCaputoDeriv γ T w t) (v t))) =
      ((∫ t in Ioo 0 T, inner ℝ (Lv t) (w T)) -
        ∫ t in Ioo 0 T, inner ℝ (Lv t) (rightRiemannLiouvilleIntegral 1 T gw t)) +
      ((∫ t in Ioo 0 T, inner ℝ (Rw t) (v 0)) +
        ∫ t in Ioo 0 T, inner ℝ (Rw t) (riemannLiouvilleIntegral 1 0 gv t)) := by
    have h12 : (∫ t in Ioo 0 T, (inner ℝ (Lv t) (w T) -
        inner ℝ (Lv t) (rightRiemannLiouvilleIntegral 1 T gw t))) =
        (∫ t in Ioo 0 T, inner ℝ (Lv t) (w T)) -
          ∫ t in Ioo 0 T, inner ℝ (Lv t) (rightRiemannLiouvilleIntegral 1 T gw t) :=
      integral_sub hint1 hint2
    have h34 : (∫ t in Ioo 0 T, (inner ℝ (Rw t) (v 0) +
        inner ℝ (Rw t) (riemannLiouvilleIntegral 1 0 gv t))) =
        (∫ t in Ioo 0 T, inner ℝ (Rw t) (v 0)) +
          ∫ t in Ioo 0 T, inner ℝ (Rw t) (riemannLiouvilleIntegral 1 0 gv t) :=
      integral_add hint3 hint4
    have hall : (∫ t in Ioo 0 T, ((inner ℝ (Lv t) (w T) -
        inner ℝ (Lv t) (rightRiemannLiouvilleIntegral 1 T gw t)) +
        (inner ℝ (Rw t) (v 0) + inner ℝ (Rw t) (riemannLiouvilleIntegral 1 0 gv t)))) =
        (∫ t in Ioo 0 T, (inner ℝ (Lv t) (w T) -
          inner ℝ (Lv t) (rightRiemannLiouvilleIntegral 1 T gw t))) +
          ∫ t in Ioo 0 T, (inner ℝ (Rw t) (v 0) +
            inner ℝ (Rw t) (riemannLiouvilleIntegral 1 0 gv t)) :=
      integral_add (hint1.sub hint2) (hint3.add hint4)
    rw [← h12, ← h34, ← hall]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    rw [hcap_v t ht, hcap_w t ht, hv_ftc t (Ioo_subset_Icc_self ht),
      hw_ftc t (Ioo_subset_Icc_self ht), inner_neg_left, sub_neg_eq_add,
      inner_sub_right, inner_add_right]
  have hI1 : (∫ t in Ioo 0 T, inner ℝ (Lv t) (w T)) =
      inner ℝ (w T) (riemannLiouvilleIntegral (1 - γ) 0 v T) -
        (T ^ (1 - γ) / Real.Gamma (2 - γ)) * inner ℝ (v 0) (w T) := by
    have hclm := ContinuousLinearMap.integral_comp_comm (innerSLFlip ℝ (w T))
      (memLp_of_continuousOn_Icc hLv_cont 1 |>.integrable le_rfl)
    change ∫ t in Ioo 0 T, inner ℝ (Lv t) (w T) = inner ℝ (∫ t in Ioo 0 T, Lv t) (w T) at hclm
    rw [hclm, ← riemannLiouvilleIntegral_one,
      riemannLiouvilleIntegral_riemannLiouvilleIntegral one_pos h1γ hgv_cont ⟨hT.le, le_rfl⟩,
      add_comm 1 (1 - γ),
      ← riemannLiouvilleIntegral_riemannLiouvilleIntegral h1γ one_pos hgv_cont ⟨hT.le, le_rfl⟩]
    have hsub_v : riemannLiouvilleIntegral (1 - γ) 0 (riemannLiouvilleIntegral 1 0 gv) T =
        riemannLiouvilleIntegral (1 - γ) 0 v T -
          ((T - 0) ^ (1 - γ) / Real.Gamma (1 - γ + 1)) • v 0 := by
      rw [riemannLiouvilleIntegral_congr (g := v - fun _ ↦ v 0) fun s hs ↦ by
        simp [hv_ftc s (Ioo_subset_Icc_self hs)],
        riemannLiouvilleIntegral_sub (ContinuousOn.riemannLiouvilleIntegrable h1γ hv.continuousOn)
          (ContinuousOn.riemannLiouvilleIntegrable h1γ continuousOn_const),
        riemannLiouvilleIntegral_const h1γ hT.le (v 0)]
    rw [hsub_v, sub_zero, show 1 - γ + 1 = 2 - γ by ring, inner_sub_left, real_inner_smul_left,
      real_inner_comm (riemannLiouvilleIntegral (1 - γ) 0 v T) (w T)]
  have hI2 : (∫ t in Ioo 0 T, inner ℝ (Rw t) (v 0)) =
      (T ^ (1 - γ) / Real.Gamma (2 - γ)) * inner ℝ (v 0) (w T) -
        inner ℝ (v 0) (rightRiemannLiouvilleIntegral (1 - γ) T w 0) := by
    have hclm := ContinuousLinearMap.integral_comp_comm (innerSLFlip ℝ (v 0))
      (memLp_of_continuousOn_Icc hRw_cont 1 |>.integrable le_rfl)
    change ∫ t in Ioo 0 T, inner ℝ (Rw t) (v 0) = inner ℝ (∫ t in Ioo 0 T, Rw t) (v 0) at hclm
    rw [hclm, ← rightRiemannLiouvilleIntegral_one,
      rightRiemannLiouvilleIntegral_rightRiemannLiouvilleIntegral one_pos h1γ hgw_cont
        ⟨le_rfl, hT.le⟩, add_comm 1 (1 - γ),
      ← rightRiemannLiouvilleIntegral_rightRiemannLiouvilleIntegral h1γ one_pos hgw_cont
        ⟨le_rfl, hT.le⟩]
    have hsub_w : rightRiemannLiouvilleIntegral (1 - γ) T
          (rightRiemannLiouvilleIntegral 1 T gw) 0 =
        ((T - 0) ^ (1 - γ) / Real.Gamma (1 - γ + 1)) • w T -
          rightRiemannLiouvilleIntegral (1 - γ) T w 0 := by
      rw [rightRiemannLiouvilleIntegral_congr (g := (fun _ ↦ w T) - w) fun s hs ↦ by
        simp [hw_ftc s (Ioo_subset_Icc_self hs)],
        rightRiemannLiouvilleIntegral_sub
          (ContinuousOn.rightRiemannLiouvilleIntegrable h1γ continuousOn_const)
          (ContinuousOn.rightRiemannLiouvilleIntegrable h1γ hw.continuousOn),
        rightRiemannLiouvilleIntegral_const h1γ hT.le (w T)]
    rw [hsub_w, sub_zero, show 1 - γ + 1 = 2 - γ by ring, inner_sub_left, real_inner_smul_left,
      real_inner_comm (w T) (v 0),
      real_inner_comm (rightRiemannLiouvilleIntegral (1 - γ) T w 0) (v 0)]
  have hcross : (∫ t in Ioo 0 T, inner ℝ (Lv t) (rightRiemannLiouvilleIntegral 1 T gw t)) =
      ∫ t in Ioo 0 T, inner ℝ (Rw t) (riemannLiouvilleIntegral 1 0 gv t) := by
    rw [integral_inner_riemannLiouvilleIntegral_Ioo_eq h1γ hT
      (memLp_of_continuousOn_Icc hgv_cont 2) (memLp_of_continuousOn_Icc hR1w_cont 2)]
    have hc1 : (∫ t in Ioo 0 T,
        inner ℝ (gv t) (rightRiemannLiouvilleIntegral (1 - γ) T
          (rightRiemannLiouvilleIntegral 1 T gw) t)) =
        ∫ t in Ioo 0 T, inner ℝ (gv t) (rightRiemannLiouvilleIntegral 1 T Rw t) :=
      setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by
        rw [rightRiemannLiouvilleIntegral_rightRiemannLiouvilleIntegral h1γ one_pos hgw_cont
          (Ioo_subset_Icc_self ht), add_comm (1 - γ) 1,
          ← rightRiemannLiouvilleIntegral_rightRiemannLiouvilleIntegral one_pos h1γ hgw_cont
            (Ioo_subset_Icc_self ht)]
    rw [hc1, ← integral_inner_riemannLiouvilleIntegral_Ioo_eq one_pos hT
      (memLp_of_continuousOn_Icc hgv_cont 2) (memLp_of_continuousOn_Icc hRw_cont 2)]
    exact setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ real_inner_comm _ _
  rw [hint_lhs, hI1, hI2, hcross]; ring

/-- **$C^1([0, T], H)$ Caputo integration by parts** (for globally `ContDiff ℝ 1` functions). -/
theorem integral_inner_caputoDeriv_sub_rightCaputoDeriv
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {γ T : ℝ} {v w : ℝ → H} (hγ1 : γ < 1) (hT : 0 < T)
    (hv : ContDiff ℝ 1 v) (hw : ContDiff ℝ 1 w) :
    (∫ t in Ioo 0 T,
        (inner ℝ (caputoDeriv γ 0 v t) (w t) - inner ℝ (rightCaputoDeriv γ T w t) (v t))) =
      inner ℝ (w T) (riemannLiouvilleIntegral (1 - γ) 0 v T) -
        inner ℝ (v 0) (rightRiemannLiouvilleIntegral (1 - γ) T w 0) :=
  integral_inner_caputoDeriv_sub_rightCaputoDeriv_of_contDiffOn hγ1 hT
    hv.contDiffOn hw.contDiffOn

end HilbertAdjointAndIBP

end LpAndAdjoint

end MeasureTheory
