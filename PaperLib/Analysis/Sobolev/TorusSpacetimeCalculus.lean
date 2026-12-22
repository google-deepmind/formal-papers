module

public import PaperLib.Analysis.Sobolev.VerticalAverageOscillation
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Instances.AddCircle.Real

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Basic.Real.Pointwise
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
import TauCeti.Topology.Circle.AddCircle

/-!
# Periodic 1D Torus Spacetime Calculus, $L^\infty$ Norm, and Sobolev/Poincaré Estimates

This module develops 1D periodic calculus on `UnitAddCircle = ℝ / ℤ` and time-dependent fields
on `ℝ × UnitAddCircle`, reusing `VerticalOscillation.circleDeriv 1` for spatial derivatives and
`MeasureTheory.eLpNorm` for the `L^∞(𝕋)` norm, under standard Lean axioms.

## Main declarations

* `UnitAddCircle.torusLInfNorm`: `L^∞(𝕋)` essential supremum norm `(eLpNorm g ⊤ volume).toReal`,
  equivalence with `C(UnitAddCircle, ℝ)` and `sSup`, algebraic/integral bounds, and continuity.
* `UnitAddCircle.spaceTimeLift`, `UnitAddCircle.spaceDeriv`, `UnitAddCircle.timeDeriv`:
  spacetime lift, partial derivatives, and characteristic chain rule on `ℝ × UnitAddCircle`.
* `UnitAddCircle.hasDerivAt_timeDeriv_eq_timeDeriv_spaceDeriv`,
  `UnitAddCircle.spaceDeriv_timeDeriv_eq_timeDeriv_spaceDeriv`: Clairaut mixed-partial commutation
  on `Ioi 0 ×ˢ univ` without requiring `∂_{tt} f`.
* `UnitAddCircle.integral_mul_circleDeriv`, `UnitAddCircle.exists_eq_zero_of_integral_eq_zero`,
  `UnitAddCircle.abs_sub_le_integral_abs_circleDeriv`,
  `UnitAddCircle.torusLInfNorm_le_torusLInfNorm_circleDeriv_of_integral_eq_zero`,
  `UnitAddCircle.abs_le_sqrt_integral_sq_circleDeriv_of_exists_zero`,
  `UnitAddCircle.torusLInfNorm_le_sqrt_integral_sq_add_circleDeriv`,
  `UnitAddCircle.integral_sub_integral_sq_le_quarter_integral_sq_circleDeriv`: circle integration
  by parts, mean-zero root existence, and 1D Sobolev/Poincaré estimates.
* `UnitAddCircle.hasDerivAt_integral`, `UnitAddCircle.continuousOn_integral`,
  `UnitAddCircle.spaceDeriv_timeDeriv_cos_witness`: parametric differentiation/continuity under the
  circle integral and active cosine–exponential mixed-partial witness.

## References

* Young-Pil Choi, Dong-ha Kim, Dowan Koo, Eitan Tadmor, *Large-time behavior of pressureless
  Euler--Poisson equations with background states*, arXiv:2506.07812 (2025) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ContDiff Pointwise Real

namespace UnitAddCircle

private instance instFactPosOne : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩

private lemma integrable_circle {g : UnitAddCircle → ℝ} (hg : Continuous g) : Integrable g :=
  hg.integrable_of_hasCompactSupport (.of_compactSpace _)

private lemma intervalIntegral_unitAddCircle_eq (f : UnitAddCircle → ℝ) :
    ∫ s in (0 : ℝ)..1, f (s : UnitAddCircle) = ∫ x : UnitAddCircle, f x := by
  simpa only [zero_add] using UnitAddCircle.intervalIntegral_preimage 0 f

private lemma integral_abs_le_sqrt_integral_sq {g : UnitAddCircle → ℝ} (hg : Continuous g) :
    ∫ x : UnitAddCircle, |g x| ≤ √(∫ x : UnitAddCircle, g x ^ 2) := by
  have hm2 : MemLp (fun x : UnitAddCircle ↦ |g x|) 2 :=
    hg.abs.memLp_of_hasCompactSupport (.of_compactSpace _) (p := 2)
  have hw := VerticalOscillation.mul_norm_vertMean_sq_le_integral (T := 1) hm2
  rw [VerticalOscillation.vertMean_eq_inv_smul_integral, inv_one, one_smul, one_mul] at hw
  simp only [Real.norm_eq_abs, sq_abs] at hw
  exact Real.le_sqrt_of_sq_le hw

private lemma differentiableAt_circleShift_of_lift {g : UnitAddCircle → ℝ} {y : ℝ}
    (hg : DifferentiableAt ℝ (fun s : ℝ ↦ g (s : UnitAddCircle)) y) :
    DifferentiableAt ℝ (fun s : ℝ ↦ g ((y : UnitAddCircle) + (s : UnitAddCircle))) 0 := by
  rw [show (fun s : ℝ ↦ g ((y : UnitAddCircle) + (s : UnitAddCircle))) =
      fun s ↦ g ((y + s : ℝ) : UnitAddCircle) from funext fun s ↦ by rw [QuotientAddGroup.mk_add]]
  have h0 : HasDerivAt (fun s : ℝ ↦ g (s : UnitAddCircle))
      (VerticalOscillation.circleDeriv 1 g (y : UnitAddCircle)) (y + 0) := by
    rw [add_zero, VerticalOscillation.circleDeriv_coe]
    exact hg.hasDerivAt
  simpa only [Function.comp_def] using
    (h0.comp 0 ((hasDerivAt_id (0 : ℝ)).const_add y)).differentiableAt

private lemma circleDeriv_mul {f g : UnitAddCircle → ℝ} {x : UnitAddCircle}
    (hf : DifferentiableAt ℝ (fun s : ℝ ↦ f (x + (s : UnitAddCircle))) 0)
    (hg : DifferentiableAt ℝ (fun s : ℝ ↦ g (x + (s : UnitAddCircle))) 0) :
    VerticalOscillation.circleDeriv 1 (fun z ↦ f z * g z) x =
      VerticalOscillation.circleDeriv 1 f x * g x +
        f x * VerticalOscillation.circleDeriv 1 g x := by
  have h0 : x + ((0 : ℝ) : UnitAddCircle) = x := by simp
  simpa only [VerticalOscillation.circleDeriv_apply, h0] using deriv_fun_mul hf hg

/-! ### `L^∞` norm on `UnitAddCircle` -/

section TorusLInfNorm

/-- The `L^∞(𝕋)` essential supremum norm of `g : UnitAddCircle → ℝ`. -/
def torusLInfNorm (g : UnitAddCircle → ℝ) : ℝ :=
  (MeasureTheory.eLpNorm g ⊤ volume).toReal

/-- Definitional unfolding of `torusLInfNorm`. -/
theorem torusLInfNorm_def (g : UnitAddCircle → ℝ) :
    torusLInfNorm g = (MeasureTheory.eLpNorm g ⊤ volume).toReal := by rfl

/-- `torusLInfNorm g` is always nonnegative. -/
theorem torusLInfNorm_nonneg (g : UnitAddCircle → ℝ) : 0 ≤ torusLInfNorm g :=
  ENNReal.toReal_nonneg

/-- Upper bound `torusLInfNorm g ≤ C` from a uniform pointwise bound. -/
theorem torusLInfNorm_le {g : UnitAddCircle → ℝ} {C : ℝ}
    (h : ∀ x : UnitAddCircle, |g x| ≤ C) : torusLInfNorm g ≤ C := by
  have hC : 0 ≤ C := (abs_nonneg (g 0)).trans (h 0)
  rw [torusLInfNorm_def]
  by_cases hg : AEStronglyMeasurable g volume
  · rw [eLpNorm_exponent_top hg]
    exact ENNReal.toReal_le_of_le_ofReal hC (eLpNormEssSup_le_of_ae_bound (Eventually.of_forall h))
  · rw [eLpNorm_of_not_aestronglyMeasurable hg, ENNReal.toReal_top]
    exact hC

/-- Pointwise bound `|g x| ≤ torusLInfNorm g` for a continuous function on `UnitAddCircle`. -/
theorem abs_le_torusLInfNorm {g : UnitAddCircle → ℝ} (hg : Continuous g) (x : UnitAddCircle) :
    |g x| ≤ torusLInfNorm g := by
  have htop : eLpNorm g ⊤ volume < ⊤ := by
    rw [eLpNorm_exponent_top hg.aestronglyMeasurable]
    exact eLpNormEssSup_lt_top_of_ae_bound
      (Eventually.of_forall (ContinuousMap.norm_coe_le_norm ⟨g, hg⟩))
  have hvol : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
    rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]
  have hae : ∀ᵐ y ∂AddCircle.haarAddCircle, |g y| ≤ torusLInfNorm g := by
    have h1 := eNorm_ae_le_eLpNormEssSup g volume
    rw [← eLpNorm_exponent_top hg.aestronglyMeasurable, ← ENNReal.ofReal_toReal htop.ne,
      ← torusLInfNorm_def, hvol] at h1
    refine h1.mono fun y hy ↦ ?_
    rwa [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff (torusLInfNorm_nonneg g)] at hy
  have hempty : {y : UnitAddCircle | torusLInfNorm g < |g y|} = ∅ :=
    ((isOpen_lt continuous_const hg.abs).measure_eq_zero_iff AddCircle.haarAddCircle).1
      (by rw [ae_iff] at hae; simpa only [not_le] using hae)
  by_contra hlt
  push Not at hlt
  have hmem : x ∈ ({y : UnitAddCircle | torusLInfNorm g < |g y|} : Set UnitAddCircle) := hlt
  rw [hempty] at hmem
  exact hmem

/-- Characterization of `torusLInfNorm g ≤ C` for continuous functions on `UnitAddCircle`. -/
theorem torusLInfNorm_le_iff {g : UnitAddCircle → ℝ} (hg : Continuous g) {C : ℝ} :
    torusLInfNorm g ≤ C ↔ ∀ x : UnitAddCircle, |g x| ≤ C :=
  ⟨fun h x ↦ (abs_le_torusLInfNorm hg x).trans h, torusLInfNorm_le⟩

/-- For continuous `g : UnitAddCircle → ℝ`, `torusLInfNorm g` equals the `C(UnitAddCircle, ℝ)`
supremum norm. -/
theorem torusLInfNorm_eq_norm_continuousMap {g : UnitAddCircle → ℝ} (hg : Continuous g) :
    torusLInfNorm g = ‖(⟨g, hg⟩ : C(UnitAddCircle, ℝ))‖ :=
  le_antisymm
    ((torusLInfNorm_le_iff hg).2 fun x ↦ ContinuousMap.norm_coe_le_norm ⟨g, hg⟩ x)
    ((ContinuousMap.norm_le ⟨g, hg⟩ (torusLInfNorm_nonneg g)).2 (abs_le_torusLInfNorm hg))

/-- For continuous `g : UnitAddCircle → ℝ`, `torusLInfNorm g` equals `sSup` of `|g x|`. -/
theorem torusLInfNorm_eq_sSup {g : UnitAddCircle → ℝ} (hg : Continuous g) :
    torusLInfNorm g = sSup (Set.range fun x : UnitAddCircle ↦ |g x|) := by
  rw [torusLInfNorm_eq_norm_continuousMap hg, ContinuousMap.norm_eq_iSup_norm]
  rfl

/-- `torusLInfNorm` of a constant function is `|c|`. -/
@[simp]
theorem torusLInfNorm_const (c : ℝ) : torusLInfNorm (fun _ : UnitAddCircle ↦ c) = |c| := by
  rw [torusLInfNorm_eq_sSup continuous_const, Set.range_const, csSup_singleton]

/-- `torusLInfNorm` of the zero function is `0`. -/
@[simp]
theorem torusLInfNorm_zero : torusLInfNorm 0 = 0 := by
  rw [torusLInfNorm_def, eLpNorm_zero, ENNReal.toReal_zero]

/-- `torusLInfNorm` is invariant under negation. -/
theorem torusLInfNorm_neg (g : UnitAddCircle → ℝ) :
    torusLInfNorm (fun x ↦ -g x) = torusLInfNorm g := by
  simp only [torusLInfNorm_def]
  exact congrArg ENNReal.toReal (eLpNorm_neg g ⊤ volume)

/-- Triangle inequality for `torusLInfNorm` of continuous functions. -/
theorem torusLInfNorm_add_le {f g : UnitAddCircle → ℝ} (hf : Continuous f) (hg : Continuous g) :
    torusLInfNorm (fun x ↦ f x + g x) ≤ torusLInfNorm f + torusLInfNorm g :=
  torusLInfNorm_le fun x ↦
    (abs_add_le (f x) (g x)).trans (add_le_add (abs_le_torusLInfNorm hf x)
      (abs_le_torusLInfNorm hg x))

/-- Difference triangle inequality for `torusLInfNorm` of continuous functions. -/
theorem torusLInfNorm_sub_le {f g : UnitAddCircle → ℝ} (hf : Continuous f) (hg : Continuous g) :
    torusLInfNorm (fun x ↦ f x - g x) ≤ torusLInfNorm f + torusLInfNorm g := by
  simpa only [sub_eq_add_neg, torusLInfNorm_neg] using
    torusLInfNorm_add_le hf (show Continuous fun x ↦ -g x from hg.neg)

/-- Homogeneous scaling of `torusLInfNorm` under scalar multiplication by `c : ℝ`. -/
theorem torusLInfNorm_smul (c : ℝ) (g : UnitAddCircle → ℝ) :
    torusLInfNorm (c • g) = |c| * torusLInfNorm g := by
  rw [torusLInfNorm_def, torusLInfNorm_def, eLpNorm_const_smul, ENNReal.toReal_mul,
    Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg c)]

/-- Homogeneous scaling of `torusLInfNorm` under pointwise multiplication by `c : ℝ`. -/
theorem torusLInfNorm_const_mul (c : ℝ) (g : UnitAddCircle → ℝ) :
    torusLInfNorm (fun x ↦ c * g x) = |c| * torusLInfNorm g :=
  torusLInfNorm_smul c g

/-- Submultiplicativity of `torusLInfNorm` for continuous functions. -/
theorem torusLInfNorm_mul_le {f g : UnitAddCircle → ℝ} (hf : Continuous f) (hg : Continuous g) :
    torusLInfNorm (fun x ↦ f x * g x) ≤ torusLInfNorm f * torusLInfNorm g :=
  torusLInfNorm_le fun x ↦ (abs_mul (f x) (g x)).trans_le
    (mul_le_mul (abs_le_torusLInfNorm hf x) (abs_le_torusLInfNorm hg x) (abs_nonneg _)
      (torusLInfNorm_nonneg f))

/-- `L^1` integral bound by `torusLInfNorm` for continuous functions on `UnitAddCircle`. -/
theorem integral_abs_le_torusLInfNorm {g : UnitAddCircle → ℝ} (hg : Continuous g) :
    ∫ x : UnitAddCircle, |g x| ≤ torusLInfNorm g := by
  have hle := integral_mono (integrable_circle hg.abs) (integrable_const (torusLInfNorm g))
    (abs_le_torusLInfNorm hg)
  simpa only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul] using hle

/-- Bound on `|∫ g|` by `torusLInfNorm g` for continuous functions on `UnitAddCircle`. -/
theorem abs_integral_le_torusLInfNorm {g : UnitAddCircle → ℝ} (hg : Continuous g) :
    |∫ x : UnitAddCircle, g x| ≤ torusLInfNorm g :=
  abs_integral_le_integral_abs.trans (integral_abs_le_torusLInfNorm hg)

/-- `L^2` integral bound by `torusLInfNorm` for continuous functions on `UnitAddCircle`. -/
theorem integral_sq_le_torusLInfNorm_sq {g : UnitAddCircle → ℝ} (hg : Continuous g) :
    ∫ x : UnitAddCircle, g x ^ 2 ≤ torusLInfNorm g ^ 2 := by
  have hle := integral_mono (f := fun x ↦ g x ^ 2) (g := fun _ ↦ torusLInfNorm g ^ 2)
    (integrable_circle (hg.pow 2)) (integrable_const (torusLInfNorm g ^ 2)) fun x ↦ by
      dsimp only; rw [← sq_abs (g x)]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_le_torusLInfNorm hg x) 2
  simpa only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul] using hle

end TorusLInfNorm

/-! ### Spacetime lift, partial derivatives, characteristics, and mixed partials -/

section SpaceTimeCalculus

/-- The spacetime lift of `f : ℝ → UnitAddCircle → ℝ` to `ℝ × ℝ`. -/
def spaceTimeLift (f : ℝ → UnitAddCircle → ℝ) (p : ℝ × ℝ) : ℝ :=
  f p.1 (p.2 : UnitAddCircle)

/-- Definitional unfolding of `spaceTimeLift`. -/
theorem spaceTimeLift_def (f : ℝ → UnitAddCircle → ℝ) :
    spaceTimeLift f = fun p ↦ f p.1 (p.2 : UnitAddCircle) := by rfl

/-- Pointwise evaluation formula for `spaceTimeLift`. -/
@[simp, grind =]
theorem spaceTimeLift_apply (f : ℝ → UnitAddCircle → ℝ) (p : ℝ × ℝ) :
    spaceTimeLift f p = f p.1 (p.2 : UnitAddCircle) := by rfl

/-- Spatial derivative of `f : ℝ → UnitAddCircle → ℝ` at `(t, x)`. -/
def spaceDeriv (f : ℝ → UnitAddCircle → ℝ) (t : ℝ) (x : UnitAddCircle) : ℝ :=
  VerticalOscillation.circleDeriv 1 (f t) x

/-- Definitional unfolding of `spaceDeriv`. -/
theorem spaceDeriv_def (f : ℝ → UnitAddCircle → ℝ) :
    spaceDeriv f = fun t x ↦ VerticalOscillation.circleDeriv 1 (f t) x := by rfl

/-- Pointwise evaluation formula for `spaceDeriv`. -/
@[simp, grind =]
theorem spaceDeriv_apply (f : ℝ → UnitAddCircle → ℝ) (t : ℝ) (x : UnitAddCircle) :
    spaceDeriv f t x = VerticalOscillation.circleDeriv 1 (f t) x := by rfl

/-- Temporal derivative of `f : ℝ → UnitAddCircle → ℝ` at `(t, x)`. -/
def timeDeriv (f : ℝ → UnitAddCircle → ℝ) (t : ℝ) (x : UnitAddCircle) : ℝ :=
  deriv (fun τ : ℝ ↦ f τ x) t

/-- Definitional unfolding of `timeDeriv`. -/
theorem timeDeriv_def (f : ℝ → UnitAddCircle → ℝ) :
    timeDeriv f = fun t x ↦ deriv (fun τ : ℝ ↦ f τ x) t := by rfl

/-- Pointwise evaluation formula for `timeDeriv`. -/
@[simp, grind =]
theorem timeDeriv_apply (f : ℝ → UnitAddCircle → ℝ) (t : ℝ) (x : UnitAddCircle) :
    timeDeriv f t x = deriv (fun τ : ℝ ↦ f τ x) t := by rfl

private lemma continuous_spaceTimeLift_slice {F : ℝ → UnitAddCircle → ℝ} {s : Set ℝ} {t : ℝ}
    (hF : ContinuousOn (spaceTimeLift F) (s ×ˢ univ)) (ht : t ∈ s) :
    Continuous fun x : ℝ ↦ F t (x : UnitAddCircle) := by
  simpa only [Function.comp_def, id_eq, spaceTimeLift_apply] using
    hF.comp_continuous (continuous_const.prodMk continuous_id) fun x ↦ ⟨ht, mem_univ x⟩

/-- In the spatial variable, `spaceTimeLift f` is `1`-periodic. -/
theorem periodic_spaceTimeLift (f : ℝ → UnitAddCircle → ℝ) (t : ℝ) :
    Function.Periodic (fun x : ℝ ↦ spaceTimeLift f (t, x)) 1 :=
  fun x ↦ by simp only [spaceTimeLift_apply, AddCircle.coe_add_period]

/-- Continuity of `spaceTimeLift f` on `s ×ˢ univ` descends to `ℝ × UnitAddCircle`. -/
theorem continuousOn_of_continuousOn_spaceTimeLift {f : ℝ → UnitAddCircle → ℝ} {s : Set ℝ}
    (hf : ContinuousOn (spaceTimeLift f) (s ×ˢ univ)) :
    ContinuousOn (fun p : ℝ × UnitAddCircle ↦ f p.1 p.2) (s ×ˢ univ) := by
  let q : ℝ × ℝ → ℝ × UnitAddCircle := fun p ↦ (p.1, (p.2 : UnitAddCircle))
  have hq : IsOpenQuotientMap q :=
    IsOpenQuotientMap.id.prodMap QuotientAddGroup.isOpenQuotientMap_mk
  intro p hp
  obtain ⟨y, hy⟩ := QuotientAddGroup.mk_surjective p.2
  have hcont : ContinuousWithinAt (spaceTimeLift f) (s ×ˢ univ) (p.1, y) :=
    hf (p.1, y) ⟨(mem_prod.1 hp).1, mem_univ _⟩
  rw [ContinuousWithinAt, show spaceTimeLift f (p.1, y) = f p.1 p.2 by
    simp [spaceTimeLift_apply, hy]] at hcont
  intro U hU
  obtain ⟨W, hW_open, hW_mem, hWU⟩ := mem_nhdsWithin.1 (hcont hU)
  refine mem_nhdsWithin.2 ⟨q '' W, hq.isOpenMap _ hW_open,
    ⟨(p.1, y), hW_mem, by ext <;> simp [q, hy]⟩, ?_⟩
  rintro ⟨t', x'⟩ ⟨⟨⟨t, y'⟩, hW', hqt⟩, ht', _⟩
  have htt' : t = t' := congrArg Prod.fst hqt
  have hyx' : (y' : UnitAddCircle) = x' := congrArg Prod.snd hqt
  simpa only [mem_preimage, spaceTimeLift_apply, htt', hyx'] using
    hWU ⟨hW', ⟨htt' ▸ ht', mem_univ _⟩⟩

/-- Continuity of `t ↦ torusLInfNorm (F t)` on any set `s : Set ℝ` whenever `spaceTimeLift F`
is continuous on `s ×ˢ univ`. -/
theorem continuousOn_torusLInfNorm {F : ℝ → UnitAddCircle → ℝ} {s : Set ℝ}
    (hF : ContinuousOn (spaceTimeLift F) (s ×ˢ univ)) :
    ContinuousOn (fun t ↦ torusLInfNorm (F t)) s := by
  have hF_quot := continuousOn_of_continuousOn_spaceTimeLift hF
  have hcont_sub : Continuous fun p : s × UnitAddCircle ↦ |F p.1.val p.2| :=
    ((continuousOn_iff_continuous_domRestrict.1 hF_quot).comp
      (Continuous.subtype_mk ((continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd)
        fun p ↦ ⟨p.1.property, mem_univ p.2⟩)).abs
  have hcongr : EqOn (fun t ↦ torusLInfNorm (F t))
      (fun t ↦ sSup (Set.range fun x : UnitAddCircle ↦ |F t x|)) s := fun t ht ↦ by
    have hFt : Continuous (F t) := by
      simpa only [Function.comp_def, id_eq] using
        hF_quot.comp_continuous (continuous_const.prodMk continuous_id) fun x ↦ ⟨ht, mem_univ x⟩
    exact torusLInfNorm_eq_sSup hFt
  refine (continuousOn_iff_continuous_domRestrict.2 ?_).congr hcongr
  simpa only [Set.domRestrict_def, image_univ] using isCompact_univ.continuous_sSup hcont_sub

private lemma spaceDeriv_coe_eq_fderiv {f : ℝ → UnitAddCircle → ℝ} {t x : ℝ}
    (hf : DifferentiableAt ℝ (spaceTimeLift f) (t, x)) :
    spaceDeriv f t (x : UnitAddCircle) = fderiv ℝ (spaceTimeLift f) (t, x) (0, 1) := by
  rw [spaceDeriv_apply, VerticalOscillation.circleDeriv_coe]
  exact (hf.hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_const x t).prodMk (hasDerivAt_id x))).deriv

private lemma timeDeriv_coe_eq_fderiv {f : ℝ → UnitAddCircle → ℝ} {t x : ℝ}
    (hf : DifferentiableAt ℝ (spaceTimeLift f) (t, x)) :
    timeDeriv f t (x : UnitAddCircle) = fderiv ℝ (spaceTimeLift f) (t, x) (1, 0) := by
  rw [timeDeriv_apply]
  exact (hf.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))).deriv

/-- Spatial slice derivative of `spaceTimeLift f` at `(t, x)`. -/
theorem hasDerivAt_spaceTimeLift_space {f : ℝ → UnitAddCircle → ℝ} {t x : ℝ}
    (hf : DifferentiableAt ℝ (spaceTimeLift f) (t, x)) :
    HasDerivAt (fun y : ℝ ↦ f t (y : UnitAddCircle)) (spaceDeriv f t (x : UnitAddCircle)) x := by
  rw [spaceDeriv_coe_eq_fderiv hf]
  exact hf.hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_const x t).prodMk (hasDerivAt_id x))

/-- Temporal slice derivative of `spaceTimeLift f` at `(t, x)`. -/
theorem hasDerivAt_spaceTimeLift_time {f : ℝ → UnitAddCircle → ℝ} {t x : ℝ}
    (hf : DifferentiableAt ℝ (spaceTimeLift f) (t, x)) :
    HasDerivAt (fun τ : ℝ ↦ f τ (x : UnitAddCircle)) (timeDeriv f t (x : UnitAddCircle)) t := by
  rw [timeDeriv_coe_eq_fderiv hf]
  exact hf.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))

/-- Chain rule along a differentiable characteristic curve `γ : ℝ → ℝ`. -/
theorem hasDerivAt_spaceTimeLift_along_curve {f : ℝ → UnitAddCircle → ℝ} {γ : ℝ → ℝ}
    {t x v : ℝ} (hf : DifferentiableAt ℝ (spaceTimeLift f) (t, x))
    (hγ : HasDerivAt γ v t) (hγt : γ t = x) :
    HasDerivAt (fun τ ↦ f τ (γ τ : UnitAddCircle))
      (timeDeriv f t (x : UnitAddCircle) + v * spaceDeriv f t (x : UnitAddCircle)) t := by
  have hf' : HasFDerivAt (spaceTimeLift f) (fderiv ℝ (spaceTimeLift f) (t, x)) (t, γ t) := by
    simpa only [hγt] using hf.hasFDerivAt
  have hlin : fderiv ℝ (spaceTimeLift f) (t, x) (1, v) =
      timeDeriv f t (x : UnitAddCircle) + v * spaceDeriv f t (x : UnitAddCircle) := by
    rw [show ((1 : ℝ), v) = ((1 : ℝ), (0 : ℝ)) + v • ((0 : ℝ), (1 : ℝ)) by ext <;> simp,
      map_add, map_smul, smul_eq_mul, timeDeriv_coe_eq_fderiv hf, spaceDeriv_coe_eq_fderiv hf]
  simpa only [Function.comp_def, id_eq, spaceTimeLift_apply, hlin] using
    hf'.comp_hasDerivAt t ((hasDerivAt_id t).prodMk hγ)

/-- A `C¹` function on `Ioi 0 ×ˢ univ` is differentiable at every `(t, x)` with `t > 0`. -/
theorem differentiableAt_spaceTimeLift_of_contDiffOn {f : ℝ → UnitAddCircle → ℝ} {t x : ℝ}
    (hf : ContDiffOn ℝ 1 (spaceTimeLift f) (Ioi 0 ×ˢ univ)) (ht : 0 < t) :
    DifferentiableAt ℝ (spaceTimeLift f) (t, x) :=
  (hf.contDiffAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨mem_Ioi.2 ht,
    mem_univ x⟩)).differentiableAt one_ne_zero

/-- If `spaceTimeLift f` is `C¹` on `Ioi 0 ×ˢ univ`, then `spaceTimeLift (spaceDeriv f)` is
continuous on `Ioi 0 ×ˢ univ`. -/
theorem continuousOn_spaceTimeLift_spaceDeriv {f : ℝ → UnitAddCircle → ℝ}
    (hf : ContDiffOn ℝ 1 (spaceTimeLift f) (Ioi 0 ×ˢ univ)) :
    ContinuousOn (spaceTimeLift (spaceDeriv f)) (Ioi 0 ×ˢ univ) :=
  ((hf.continuousOn_fderiv_of_isOpen (isOpen_Ioi.prod isOpen_univ) le_rfl).clm_apply
    (continuousOn_const (c := ((0 : ℝ), (1 : ℝ))))).congr fun _ hp ↦
    spaceDeriv_coe_eq_fderiv
      (differentiableAt_spaceTimeLift_of_contDiffOn hf (mem_Ioi.1 (mem_prod.1 hp).1))

/-- If `spaceTimeLift f` is `C¹` on `Ioi 0 ×ˢ univ`, then `spaceTimeLift (timeDeriv f)` is
continuous on `Ioi 0 ×ˢ univ`. -/
theorem continuousOn_spaceTimeLift_timeDeriv {f : ℝ → UnitAddCircle → ℝ}
    (hf : ContDiffOn ℝ 1 (spaceTimeLift f) (Ioi 0 ×ˢ univ)) :
    ContinuousOn (spaceTimeLift (timeDeriv f)) (Ioi 0 ×ˢ univ) :=
  ((hf.continuousOn_fderiv_of_isOpen (isOpen_Ioi.prod isOpen_univ) le_rfl).clm_apply
    (continuousOn_const (c := ((1 : ℝ), (0 : ℝ))))).congr fun _ hp ↦
    timeDeriv_coe_eq_fderiv
      (differentiableAt_spaceTimeLift_of_contDiffOn hf (mem_Ioi.1 (mem_prod.1 hp).1))

/-- For `t > 0`, a `C¹` function on `Ioi 0 ×ˢ univ` has `C¹` spatial lift
`x ↦ f t (x : UnitAddCircle)`. -/
theorem contDiff_circleLift_of_contDiffOn_spaceTimeLift {f : ℝ → UnitAddCircle → ℝ} {t : ℝ}
    (hf : ContDiffOn ℝ 1 (spaceTimeLift f) (Ioi 0 ×ˢ univ)) (ht : 0 < t) :
    ContDiff ℝ 1 (fun x : ℝ ↦ f t (x : UnitAddCircle)) :=
  hf.comp_contDiff (contDiff_const.prodMk contDiff_id) fun x ↦ ⟨mem_Ioi.2 ht, mem_univ x⟩

/-- For `t > 0`, a `C¹` spacetime function on `Ioi 0 ×ˢ univ` has continuous spatial slice `f t`. -/
theorem continuous_of_contDiffOn_spaceTimeLift {f : ℝ → UnitAddCircle → ℝ} {t : ℝ}
    (hf : ContDiffOn ℝ 1 (spaceTimeLift f) (Ioi 0 ×ˢ univ)) (ht : 0 < t) :
    Continuous (f t) :=
  VerticalOscillation.continuous_of_continuous_lift
    (contDiff_circleLift_of_contDiffOn_spaceTimeLift hf ht).continuous

/-- For `t > 0`, a `C¹` spacetime function on `Ioi 0 ×ˢ univ` has continuous `spaceDeriv f t`. -/
theorem continuous_spaceDeriv_of_contDiffOn {f : ℝ → UnitAddCircle → ℝ} {t : ℝ}
    (hf : ContDiffOn ℝ 1 (spaceTimeLift f) (Ioi 0 ×ˢ univ)) (ht : 0 < t) :
    Continuous (spaceDeriv f t) :=
  VerticalOscillation.continuous_circleDeriv
    (contDiff_circleLift_of_contDiffOn_spaceTimeLift hf ht)

/-- For `t > 0`, a `C¹` spacetime function on `Ioi 0 ×ˢ univ` has continuous `timeDeriv f t`. -/
theorem continuous_timeDeriv_of_contDiffOn {f : ℝ → UnitAddCircle → ℝ} {t : ℝ}
    (hf : ContDiffOn ℝ 1 (spaceTimeLift f) (Ioi 0 ×ˢ univ)) (ht : 0 < t) :
    Continuous (timeDeriv f t) :=
  VerticalOscillation.continuous_of_continuous_lift
    (continuous_spaceTimeLift_slice (continuousOn_spaceTimeLift_timeDeriv hf) (mem_Ioi.2 ht))

/-- Explicit Clairaut/Schwarz mixed-partial lemma on `Ioi 0 ×ˢ univ` (without assuming `∂_{tt} f`):
under explicit `HasDerivAt` and `ContinuousOn` regularity on `f` and `spaceDeriv f`, the spatial
derivative of `timeDeriv f` exists and equals `timeDeriv (spaceDeriv f)`. -/
theorem hasDerivAt_timeDeriv_eq_timeDeriv_spaceDeriv_of_hasDerivAt {f : ℝ → UnitAddCircle → ℝ}
    {t x : ℝ} (ht : 0 < t)
    (h_time : ∀ y : ℝ,
      HasDerivAt (fun τ : ℝ ↦ f τ (y : UnitAddCircle)) (timeDeriv f t (y : UnitAddCircle)) t)
    (h_space : ∀ τ : ℝ, 0 < τ → ∀ y : ℝ,
      HasDerivAt (fun s : ℝ ↦ f τ (s : UnitAddCircle)) (spaceDeriv f τ (y : UnitAddCircle)) y)
    (h_space_cont : ∀ τ : ℝ, 0 < τ → Continuous fun y : ℝ ↦ spaceDeriv f τ (y : UnitAddCircle))
    (h_mixed_diff : ∀ τ : ℝ, 0 < τ → ∀ y : ℝ,
      HasDerivAt (fun s : ℝ ↦ spaceDeriv f s (y : UnitAddCircle))
        (timeDeriv (spaceDeriv f) τ (y : UnitAddCircle)) τ)
    (h_mixed_cont : ContinuousOn (spaceTimeLift (timeDeriv (spaceDeriv f))) (Ioi 0 ×ˢ univ)) :
    HasDerivAt (fun y : ℝ ↦ timeDeriv f t (y : UnitAddCircle))
      (timeDeriv (spaceDeriv f) t (x : UnitAddCircle)) x := by
  have hg_cont := continuous_spaceTimeLift_slice h_mixed_cont (mem_Ioi.2 ht)
  have hrepr : ∀ y : ℝ, timeDeriv f t (y : UnitAddCircle) - timeDeriv f t (x : UnitAddCircle) =
      ∫ ξ in x..y, timeDeriv (spaceDeriv f) t (ξ : UnitAddCircle) := fun y ↦ by
    have hK_sub : Icc (t / 2) (t + 1) ×ˢ uIcc x y ⊆ Ioi (0 : ℝ) ×ˢ univ := fun p hp ↦
      ⟨mem_Ioi.2 (by linarith [(mem_Icc.1 (mem_prod.1 hp).1).1]), mem_univ _⟩
    obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_uIcc).exists_bound_of_continuousOn
      (h_mixed_cont.mono hK_sub)
    have hIoo_mem : Ioo (t / 2) (t + 1) ∈ 𝓝 t := Ioo_mem_nhds (by linarith) (by linarith)
    have h_int_deriv := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume) (F := fun τ ξ ↦ spaceDeriv f τ (ξ : UnitAddCircle))
      (F' := fun τ ξ ↦ timeDeriv (spaceDeriv f) τ (ξ : UnitAddCircle))
      (bound := fun _ ↦ B) (s := Ioo (t / 2) (t + 1)) hIoo_mem
      (by
        filter_upwards [hIoo_mem] with τ hτ
        exact (h_space_cont τ (by linarith [(mem_Ioo.1 hτ).1])).aestronglyMeasurable)
      ((h_space_cont t ht).intervalIntegrable x y) hg_cont.aestronglyMeasurable
      (Eventually.of_forall fun ξ hξ τ hτ ↦
        hB (τ, ξ) ⟨⟨(mem_Ioo.1 hτ).1.le, (mem_Ioo.1 hτ).2.le⟩, uIoc_subset_uIcc hξ⟩)
      intervalIntegrable_const
      (Eventually.of_forall fun ξ _ τ hτ ↦
        h_mixed_diff τ (by linarith [(mem_Ioo.1 hτ).1]) ξ)).2
    have h_ev : (fun τ : ℝ ↦ f τ (y : UnitAddCircle) - f τ (x : UnitAddCircle)) =ᶠ[𝓝 t]
        fun τ : ℝ ↦ ∫ ξ in x..y, spaceDeriv f τ (ξ : UnitAddCircle) := by
      filter_upwards [hIoo_mem] with τ hτ
      have hτ : 0 < τ := by linarith [(mem_Ioo.1 hτ).1]
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun ξ _ ↦ h_space τ hτ ξ)
        ((h_space_cont τ hτ).intervalIntegrable x y)).symm
    exact ((h_time y).sub (h_time x)).unique (h_int_deriv.congr_of_eventuallyEq h_ev)
  refine ((intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable x x)
    hg_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hg_cont.continuousAt).add_const
    (timeDeriv f t (x : UnitAddCircle))).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)
  dsimp only; rw [← hrepr y]; ring

/-- Equality form of `hasDerivAt_timeDeriv_eq_timeDeriv_spaceDeriv_of_hasDerivAt`. -/
theorem spaceDeriv_timeDeriv_eq_timeDeriv_spaceDeriv_of_hasDerivAt {f : ℝ → UnitAddCircle → ℝ}
    {t x : ℝ} (ht : 0 < t)
    (h_time : ∀ y : ℝ,
      HasDerivAt (fun τ : ℝ ↦ f τ (y : UnitAddCircle)) (timeDeriv f t (y : UnitAddCircle)) t)
    (h_space : ∀ τ : ℝ, 0 < τ → ∀ y : ℝ,
      HasDerivAt (fun s : ℝ ↦ f τ (s : UnitAddCircle)) (spaceDeriv f τ (y : UnitAddCircle)) y)
    (h_space_cont : ∀ τ : ℝ, 0 < τ → Continuous fun y : ℝ ↦ spaceDeriv f τ (y : UnitAddCircle))
    (h_mixed_diff : ∀ τ : ℝ, 0 < τ → ∀ y : ℝ,
      HasDerivAt (fun s : ℝ ↦ spaceDeriv f s (y : UnitAddCircle))
        (timeDeriv (spaceDeriv f) τ (y : UnitAddCircle)) τ)
    (h_mixed_cont : ContinuousOn (spaceTimeLift (timeDeriv (spaceDeriv f))) (Ioi 0 ×ˢ univ)) :
    spaceDeriv (timeDeriv f) t (x : UnitAddCircle) =
      timeDeriv (spaceDeriv f) t (x : UnitAddCircle) := by
  rw [spaceDeriv_apply, VerticalOscillation.circleDeriv_coe]
  exact (hasDerivAt_timeDeriv_eq_timeDeriv_spaceDeriv_of_hasDerivAt ht h_time h_space
    h_space_cont h_mixed_diff h_mixed_cont).deriv

/-- Clairaut/Schwarz mixed-partial lemma on `Ioi 0 ×ˢ univ` without requiring `∂_{tt} f`: if
`spaceTimeLift f` and `spaceTimeLift (spaceDeriv f)` are `C¹` on `Ioi 0 ×ˢ univ`, then for
`t > 0` and `x : ℝ`, `y ↦ timeDeriv f t (y : UnitAddCircle)` has derivative
`timeDeriv (spaceDeriv f) t (x : UnitAddCircle)` at `x`. -/
theorem hasDerivAt_timeDeriv_eq_timeDeriv_spaceDeriv {f : ℝ → UnitAddCircle → ℝ} {t x : ℝ}
    (hf : ContDiffOn ℝ 1 (spaceTimeLift f) (Ioi 0 ×ˢ univ))
    (hfx : ContDiffOn ℝ 1 (spaceTimeLift (spaceDeriv f)) (Ioi 0 ×ˢ univ)) (ht : 0 < t) :
    HasDerivAt (fun y : ℝ ↦ timeDeriv f t (y : UnitAddCircle))
      (timeDeriv (spaceDeriv f) t (x : UnitAddCircle)) x :=
  hasDerivAt_timeDeriv_eq_timeDeriv_spaceDeriv_of_hasDerivAt ht
    (fun _ ↦ hasDerivAt_spaceTimeLift_time (differentiableAt_spaceTimeLift_of_contDiffOn hf ht))
    (fun _ hτ _ ↦
      hasDerivAt_spaceTimeLift_space (differentiableAt_spaceTimeLift_of_contDiffOn hf hτ))
    (fun _ hτ ↦
      continuous_spaceTimeLift_slice (continuousOn_spaceTimeLift_spaceDeriv hf) (mem_Ioi.2 hτ))
    (fun _ hτ _ ↦
      hasDerivAt_spaceTimeLift_time (differentiableAt_spaceTimeLift_of_contDiffOn hfx hτ))
    (continuousOn_spaceTimeLift_timeDeriv hfx)

/-- Mixed partial commutation `∂_x ∂_t f = ∂_t ∂_x f` on `Ioi 0 ×ˢ univ` without requiring
`∂_{tt} f`. -/
theorem spaceDeriv_timeDeriv_eq_timeDeriv_spaceDeriv {f : ℝ → UnitAddCircle → ℝ} {t x : ℝ}
    (hf : ContDiffOn ℝ 1 (spaceTimeLift f) (Ioi 0 ×ˢ univ))
    (hfx : ContDiffOn ℝ 1 (spaceTimeLift (spaceDeriv f)) (Ioi 0 ×ˢ univ)) (ht : 0 < t) :
    spaceDeriv (timeDeriv f) t (x : UnitAddCircle) =
      timeDeriv (spaceDeriv f) t (x : UnitAddCircle) := by
  rw [spaceDeriv_apply, VerticalOscillation.circleDeriv_coe]
  exact (hasDerivAt_timeDeriv_eq_timeDeriv_spaceDeriv hf hfx ht).deriv

end SpaceTimeCalculus

/-! ### Circle integration, Poincaré/Sobolev bounds, parametric differentiation, and witness -/

section CircleIntegrationAndSobolev

/-- Integration by parts on `UnitAddCircle`. -/
theorem integral_mul_circleDeriv {f g : UnitAddCircle → ℝ}
    (hf : ContDiff ℝ 1 fun s : ℝ ↦ f (s : UnitAddCircle))
    (hg : ContDiff ℝ 1 fun s : ℝ ↦ g (s : UnitAddCircle)) :
    ∫ x : UnitAddCircle, f x * VerticalOscillation.circleDeriv 1 g x =
      -∫ x : UnitAddCircle, VerticalOscillation.circleDeriv 1 f x * g x := by
  have h0 :=
    VerticalOscillation.integral_circleDeriv_eq_zero (T := 1) (f := fun x ↦ f x * g x) (hf.mul hg)
  have hf_cont := VerticalOscillation.continuous_of_continuous_lift hf.continuous
  have hg_cont := VerticalOscillation.continuous_of_continuous_lift hg.continuous
  have hderiv_mul : (fun x ↦ VerticalOscillation.circleDeriv 1 (fun z ↦ f z * g z) x) =
      fun x ↦ VerticalOscillation.circleDeriv 1 f x * g x +
        f x * VerticalOscillation.circleDeriv 1 g x := funext fun x ↦ by
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
    exact circleDeriv_mul
      (differentiableAt_circleShift_of_lift (hf.differentiable one_ne_zero y))
      (differentiableAt_circleShift_of_lift (hg.differentiable one_ne_zero y))
  rw [hderiv_mul, integral_add (f := fun x ↦ VerticalOscillation.circleDeriv 1 f x * g x)
      (g := fun x ↦ f x * VerticalOscillation.circleDeriv 1 g x)
      (integrable_circle ((VerticalOscillation.continuous_circleDeriv hf).mul hg_cont))
      (integrable_circle (hf_cont.mul (VerticalOscillation.continuous_circleDeriv hg)))] at h0
  linarith

/-- A continuous mean-zero function on `UnitAddCircle` attains `0` at some point. -/
theorem exists_eq_zero_of_integral_eq_zero {g : UnitAddCircle → ℝ}
    (hg : Continuous g) (hmean : ∫ x : UnitAddCircle, g x = 0) :
    ∃ x₀ : UnitAddCircle, g x₀ = 0 := by
  by_contra hne
  push Not at hne
  have hcont_lift : Continuous fun s : ℝ ↦ g (s : UnitAddCircle) :=
    hg.comp (AddCircle.continuous_mk' 1)
  by_cases h0 : 0 < g 0
  · have hpos : ∀ x : UnitAddCircle, 0 < g x := fun x ↦ by
      by_contra hle; push Not at hle
      obtain ⟨z, hz⟩ := intermediate_value_univ x (0 : UnitAddCircle) hg ⟨hle, h0.le⟩
      exact hne z hz
    have hint_pos := intervalIntegral.intervalIntegral_pos_of_pos
      (hcont_lift.intervalIntegrable 0 1) (fun s ↦ hpos _) zero_lt_one
    rw [intervalIntegral_unitAddCircle_eq, hmean] at hint_pos
    exact lt_irrefl 0 hint_pos
  · have h0lt : g 0 < 0 := lt_of_le_of_ne (not_lt.1 h0) (hne 0)
    have hneg : ∀ x : UnitAddCircle, g x < 0 := fun x ↦ by
      by_contra hge; push Not at hge
      obtain ⟨z, hz⟩ := intermediate_value_univ (0 : UnitAddCircle) x hg ⟨h0lt.le, hge⟩
      exact hne z hz
    have hint_pos := intervalIntegral.intervalIntegral_pos_of_pos
      (hcont_lift.neg.intervalIntegrable 0 1) (fun s ↦ neg_pos.2 (hneg _)) zero_lt_one
    change 0 < ∫ s in (0 : ℝ)..1, -g (s : UnitAddCircle) at hint_pos
    rw [intervalIntegral.integral_neg, intervalIntegral_unitAddCircle_eq, hmean,
      neg_zero] at hint_pos
    exact lt_irrefl 0 hint_pos

/-- Oscillation bound `|g x - g y| ≤ ∫ z, |circleDeriv 1 g z|` on `UnitAddCircle`. -/
theorem abs_sub_le_integral_abs_circleDeriv {g : UnitAddCircle → ℝ}
    (hg : ContDiff ℝ 1 fun s : ℝ ↦ g (s : UnitAddCircle)) (x y : UnitAddCircle) :
    |g x - g y| ≤ ∫ z : UnitAddCircle, |VerticalOscillation.circleDeriv 1 g z| := by
  obtain ⟨s₁, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨d, hd⟩ := QuotientAddGroup.mk_surjective (y - (s₁ : UnitAddCircle))
  let r : ℝ := Int.fract d
  have hr0 : 0 ≤ r := Int.fract_nonneg d
  have hr1 : r ≤ 1 := (Int.fract_lt_one d).le
  have hy : y = ((s₁ + r : ℝ) : UnitAddCircle) := by
    have hr_coe : (r : UnitAddCircle) = y - (s₁ : UnitAddCircle) := by
      rw [← hd, QuotientAddGroup.eq]
      exact ⟨⌊d⌋, by simp only [r, Int.fract, zsmul_eq_mul, mul_one]; ring⟩
    rw [QuotientAddGroup.mk_add, hr_coe, add_sub_cancel]
  have hcont_deriv := hg.continuous_deriv le_rfl
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s (_ : s ∈ uIcc s₁ (s₁ + r)) ↦ (hg.differentiable one_ne_zero s).hasDerivAt)
    (hcont_deriv.intervalIntegrable s₁ (s₁ + r))
  have hle1 : |g (s₁ : UnitAddCircle) - g y| ≤
      ∫ s in s₁..(s₁ + r), |deriv (fun u : ℝ ↦ g (u : UnitAddCircle)) s| := by
    rw [show g (s₁ : UnitAddCircle) - g y =
        -(g ((s₁ + r : ℝ) : UnitAddCircle) - g (s₁ : UnitAddCircle)) by simp only [hy, neg_sub],
      abs_neg, ← hftc]
    exact intervalIntegral.abs_integral_le_integral_abs (by linarith)
  have hle2 : ∫ s in s₁..(s₁ + r), |deriv (fun u : ℝ ↦ g (u : UnitAddCircle)) s| ≤
      ∫ s in s₁..(s₁ + 1), |deriv (fun u : ℝ ↦ g (u : UnitAddCircle)) s| := by
    rw [intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_of_le (by linarith)]
    exact setIntegral_mono_set
      (hcont_deriv.abs.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      (Eventually.of_forall fun _ ↦ abs_nonneg _)
      (Eventually.of_forall fun s hs ↦ ⟨hs.1, hs.2.trans (by linarith)⟩)
  have heq3 : ∫ s in s₁..(s₁ + 1), |deriv (fun u : ℝ ↦ g (u : UnitAddCircle)) s| =
      ∫ z : UnitAddCircle, |VerticalOscillation.circleDeriv 1 g z| := by
    simp_rw [← VerticalOscillation.circleDeriv_coe 1 g]
    exact UnitAddCircle.intervalIntegral_preimage s₁
      (fun z : UnitAddCircle ↦ |VerticalOscillation.circleDeriv 1 g z|)
  exact (hle1.trans hle2).trans_eq heq3

/-- `L^∞` bound by `∫ |circleDeriv 1 g|` for mean-zero `C¹` functions on `UnitAddCircle`. -/
theorem torusLInfNorm_le_integral_abs_circleDeriv_of_integral_eq_zero {g : UnitAddCircle → ℝ}
    (hg : ContDiff ℝ 1 fun s : ℝ ↦ g (s : UnitAddCircle))
    (hmean : ∫ x : UnitAddCircle, g x = 0) :
    torusLInfNorm g ≤ ∫ x : UnitAddCircle, |VerticalOscillation.circleDeriv 1 g x| := by
  obtain ⟨x₀, hx₀⟩ := exists_eq_zero_of_integral_eq_zero
    (VerticalOscillation.continuous_of_continuous_lift hg.continuous) hmean
  refine torusLInfNorm_le fun x ↦ ?_
  simpa only [hx₀, sub_zero] using abs_sub_le_integral_abs_circleDeriv hg x x₀

/-- `L^∞` bound by `torusLInfNorm (circleDeriv 1 g)` for mean-zero `C¹` functions on
`UnitAddCircle`. -/
theorem torusLInfNorm_le_torusLInfNorm_circleDeriv_of_integral_eq_zero {g : UnitAddCircle → ℝ}
    (hg : ContDiff ℝ 1 fun s : ℝ ↦ g (s : UnitAddCircle))
    (hmean : ∫ x : UnitAddCircle, g x = 0) :
    torusLInfNorm g ≤ torusLInfNorm (VerticalOscillation.circleDeriv 1 g) :=
  (torusLInfNorm_le_integral_abs_circleDeriv_of_integral_eq_zero hg hmean).trans
    (integral_abs_le_torusLInfNorm (VerticalOscillation.continuous_circleDeriv hg))

/-- Pointwise bound by `L²` norm of `circleDeriv 1 g` when `g x₀ = 0`. -/
theorem abs_le_sqrt_integral_sq_circleDeriv_of_exists_zero {g : UnitAddCircle → ℝ}
    (hg : ContDiff ℝ 1 fun s : ℝ ↦ g (s : UnitAddCircle)) {x₀ : UnitAddCircle}
    (hx₀ : g x₀ = 0) (x : UnitAddCircle) :
    |g x| ≤ √(∫ y : UnitAddCircle, VerticalOscillation.circleDeriv 1 g y ^ 2) := by
  have h1 : |g x| ≤ ∫ y : UnitAddCircle, |VerticalOscillation.circleDeriv 1 g y| := by
    simpa only [hx₀, sub_zero] using abs_sub_le_integral_abs_circleDeriv hg x x₀
  exact h1.trans (integral_abs_le_sqrt_integral_sq (VerticalOscillation.continuous_circleDeriv hg))

/-- Sobolev `L^∞ ≤ L^2 + ‖∂_x g‖_{L^∞}` inequality on `UnitAddCircle`. -/
theorem torusLInfNorm_le_sqrt_integral_sq_add_circleDeriv {g : UnitAddCircle → ℝ}
    (hg : ContDiff ℝ 1 fun s : ℝ ↦ g (s : UnitAddCircle)) :
    torusLInfNorm g ≤
      √(∫ y : UnitAddCircle, g y ^ 2) + torusLInfNorm (VerticalOscillation.circleDeriv 1 g) := by
  have hg_cont := VerticalOscillation.continuous_of_continuous_lift hg.continuous
  have hderiv_bound := integral_abs_le_torusLInfNorm (VerticalOscillation.continuous_circleDeriv hg)
  refine torusLInfNorm_le fun x ↦ ?_
  have hpt : ∀ y : UnitAddCircle,
      |g x| ≤ |g y| + torusLInfNorm (VerticalOscillation.circleDeriv 1 g) := fun y ↦ by
    calc |g x| = |(g x - g y) + g y| := by ring_nf
      _ ≤ |g x - g y| + |g y| := abs_add_le _ _
      _ ≤ (∫ z : UnitAddCircle, |VerticalOscillation.circleDeriv 1 g z|) + |g y| :=
          add_le_add (abs_sub_le_integral_abs_circleDeriv hg x y) le_rfl
      _ ≤ torusLInfNorm (VerticalOscillation.circleDeriv 1 g) + |g y| :=
          add_le_add hderiv_bound le_rfl
      _ = |g y| + torusLInfNorm (VerticalOscillation.circleDeriv 1 g) := add_comm _ _
  have hint := integral_mono (f := fun _ ↦ |g x|)
    (g := fun y ↦ |g y| + torusLInfNorm (VerticalOscillation.circleDeriv 1 g))
    (integrable_const |g x|) (integrable_circle (hg_cont.abs.add continuous_const)) hpt
  rw [integral_const, integral_add (f := fun y ↦ |g y|)
      (g := fun _ ↦ torusLInfNorm (VerticalOscillation.circleDeriv 1 g))
      (integrable_circle hg_cont.abs) (integrable_const _),
    integral_const] at hint
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul] at hint
  exact hint.trans (add_le_add (integral_abs_le_sqrt_integral_sq hg_cont) le_rfl)

/-- `L^2` Poincaré inequality on `UnitAddCircle` with constant `1 / 4`, derived from
`VerticalOscillation.integral_norm_vertOsc_sq_le_wirtinger`. -/
theorem integral_sub_integral_sq_le_quarter_integral_sq_circleDeriv {g : UnitAddCircle → ℝ}
    (hg : ContDiff ℝ 1 fun s : ℝ ↦ g (s : UnitAddCircle)) :
    ∫ x : UnitAddCircle, (g x - ∫ y : UnitAddCircle, g y) ^ 2 ≤
      (1 / 4 : ℝ) * ∫ x : UnitAddCircle, VerticalOscillation.circleDeriv 1 g x ^ 2 := by
  have hw := VerticalOscillation.integral_norm_vertOsc_sq_le_wirtinger (T := 1) hg
  have hmean : VerticalOscillation.vertMean 1 g = ∫ y : UnitAddCircle, g y := by
    rw [VerticalOscillation.vertMean_eq_inv_smul_integral, inv_one, one_smul]
  simp_rw [VerticalOscillation.vertOsc_apply, hmean, Real.norm_eq_abs, sq_abs] at hw
  have hpi : (4 : ℝ) ≤ (2 * π) ^ 2 := by have h2pi := Real.two_le_pi; nlinarith
  have hinv : (1 / (2 * π)) ^ 2 ≤ (1 / 4 : ℝ) := by
    rw [one_div_pow]; exact one_div_le_one_div_of_le (by norm_num) hpi
  exact hw.trans (mul_le_mul_of_nonneg_right hinv (integral_nonneg fun _ ↦ sq_nonneg _))

/-- Differentiation under the circle integral on `Ioo a b`. -/
theorem hasDerivAt_integral {F : ℝ → UnitAddCircle → ℝ} {a b t : ℝ}
    (ht : t ∈ Ioo a b)
    (hF_cont : ContinuousOn (spaceTimeLift F) (Ioo a b ×ˢ univ))
    (hFt_cont : ContinuousOn (spaceTimeLift (timeDeriv F)) (Ioo a b ×ˢ univ))
    (hF_diff : ∀ τ ∈ Ioo a b, ∀ x : ℝ,
      HasDerivAt (fun s : ℝ ↦ F s (x : UnitAddCircle)) (timeDeriv F τ (x : UnitAddCircle)) τ) :
    HasDerivAt (fun τ : ℝ ↦ ∫ x : UnitAddCircle, F τ x)
      (∫ x : UnitAddCircle, timeDeriv F t x) t := by
  obtain ⟨hat, htb⟩ := mem_Ioo.1 ht
  let c : ℝ := (a + t) / 2
  let d : ℝ := (t + b) / 2
  have hc_def : c = (a + t) / 2 := rfl
  have hd_def : d = (t + b) / 2 := rfl
  have hcd_sub : Icc c d ⊆ Ioo a b := fun τ hτ ↦
    mem_Ioo.2 ⟨by linarith [(mem_Icc.1 hτ).1], by linarith [(mem_Icc.1 hτ).2]⟩
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (hFt_cont.mono fun p hp ↦ ⟨hcd_sub (mem_prod.1 hp).1, mem_univ _⟩)
  have hs_mem : Ioo c d ∈ 𝓝 t := Ioo_mem_nhds (by linarith) (by linarith)
  have h_int := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := (0 : ℝ)) (b := 1)
    (F := fun τ s ↦ F τ (s : UnitAddCircle))
    (F' := fun τ s ↦ timeDeriv F τ (s : UnitAddCircle))
    (bound := fun _ ↦ B) hs_mem
    (by
      filter_upwards [hs_mem] with τ hτ
      exact (continuous_spaceTimeLift_slice hF_cont
        (hcd_sub (mem_Icc.2 ⟨(mem_Ioo.1 hτ).1.le, (mem_Ioo.1 hτ).2.le⟩))).aestronglyMeasurable)
    ((continuous_spaceTimeLift_slice hF_cont ht).intervalIntegrable 0 1)
    (continuous_spaceTimeLift_slice hFt_cont ht).aestronglyMeasurable
    (Eventually.of_forall fun s hs τ hτ ↦
      hB (τ, s) ⟨mem_Icc.2 ⟨(mem_Ioo.1 hτ).1.le, (mem_Ioo.1 hτ).2.le⟩,
        by simpa only [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using uIoc_subset_uIcc hs⟩)
    intervalIntegrable_const
    (Eventually.of_forall fun s _ τ hτ ↦
      hF_diff τ (hcd_sub (mem_Icc.2 ⟨(mem_Ioo.1 hτ).1.le, (mem_Ioo.1 hτ).2.le⟩)) s)).2
  have h_eq_fn : (fun τ : ℝ ↦ ∫ s in (0 : ℝ)..1, F τ (s : UnitAddCircle)) =
      fun τ : ℝ ↦ ∫ x : UnitAddCircle, F τ x :=
    funext fun τ ↦ intervalIntegral_unitAddCircle_eq (F τ)
  rw [h_eq_fn, intervalIntegral_unitAddCircle_eq (timeDeriv F t)] at h_int
  exact h_int

/-- Continuity of `t ↦ ∫ x : UnitAddCircle, F t x` on `Ici 0` when `spaceTimeLift F` is
continuous on `Ici 0 ×ˢ univ`. -/
theorem continuousOn_integral {F : ℝ → UnitAddCircle → ℝ}
    (hF : ContinuousOn (spaceTimeLift F) (Ici 0 ×ˢ univ)) :
    ContinuousOn (fun t : ℝ ↦ ∫ x : UnitAddCircle, F t x) (Ici 0) := by
  intro t₀ ht₀
  have ht₀_ge : 0 ≤ t₀ := mem_Ici.1 ht₀
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (hF.mono fun p hp ↦ ⟨mem_Ici.2 (mem_Icc.1 (mem_prod.1 hp).1).1, mem_univ _⟩)
  have h_cont : ContinuousOn (fun t : ℝ ↦ ∫ s in Ioc (0 : ℝ) 1, F t (s : UnitAddCircle))
      (Icc 0 (t₀ + 1)) := by
    refine continuousOn_of_dominated (bound := fun _ ↦ B)
      (fun t ht ↦
        (continuous_spaceTimeLift_slice hF (mem_Ici.2 (mem_Icc.1 ht).1)).aestronglyMeasurable)
      (fun t ht ↦ (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦
        hB (t, s) ⟨ht, Ioc_subset_Icc_self hs⟩)
      (integrableOn_const (by simp))
      (Eventually.of_forall fun s ↦ by
        simpa only [Function.comp_def, id_eq, spaceTimeLift_apply] using
          hF.comp (continuous_id.prodMk continuous_const).continuousOn
            fun t ht ↦ ⟨mem_Ici.2 (mem_Icc.1 ht).1, mem_univ s⟩)
  have h_eq : (fun t : ℝ ↦ ∫ s in Ioc (0 : ℝ) 1, F t (s : UnitAddCircle)) =
      fun t : ℝ ↦ ∫ x : UnitAddCircle, F t x := funext fun t ↦ by
    simpa only [zero_add] using UnitAddCircle.integral_preimage 0 (F t)
  rw [h_eq] at h_cont
  exact (h_cont t₀ (mem_Icc.2 ⟨ht₀_ge, by linarith⟩)).mono_of_mem_nhdsWithin
    (mem_nhdsWithin.2 ⟨Iio (t₀ + 1), isOpen_Iio, mem_Iio.2 (by linarith),
      fun t ht ↦ mem_Icc.2 ⟨mem_Ici.1 ht.2, (mem_Iio.1 ht.1).le⟩⟩)

/-- Active non-vacuity witness for spacetime regularity and Clairaut mixed-partial commutation on
`Ioi 0 ×ˢ univ`: `f t x = Real.exp (-t) * (AddCircle.toCircle x : ℂ).re` satisfies both `C¹`
hypotheses of `spaceDeriv_timeDeriv_eq_timeDeriv_spaceDeriv` and has mixed partial
`2 * Real.pi * Real.exp (-t) * (AddCircle.toCircle x : ℂ).im`. -/
theorem spaceDeriv_timeDeriv_cos_witness :
    let f : ℝ → UnitAddCircle → ℝ := fun t x ↦ Real.exp (-t) * (AddCircle.toCircle x : ℂ).re
    ContDiffOn ℝ 1 (spaceTimeLift f) (Ioi 0 ×ˢ univ) ∧
      ContDiffOn ℝ 1 (spaceTimeLift (spaceDeriv f)) (Ioi 0 ×ˢ univ) ∧
      ∀ (t : ℝ) (x : UnitAddCircle), 0 < t →
        spaceDeriv (timeDeriv f) t x = timeDeriv (spaceDeriv f) t x ∧
          spaceDeriv (timeDeriv f) t x =
            2 * Real.pi * Real.exp (-t) * (AddCircle.toCircle x : ℂ).im := by
  intro f
  have hre : ∀ y : ℝ, (AddCircle.toCircle (y : UnitAddCircle) : ℂ).re =
      Real.cos (2 * Real.pi * y) := fun y ↦ by
    simpa only [div_one] using AddCircle.re_toCircle_coe 1 y
  have him : ∀ y : ℝ, (AddCircle.toCircle (y : UnitAddCircle) : ℂ).im =
      Real.sin (2 * Real.pi * y) := fun y ↦ by
    simpa only [div_one] using AddCircle.im_toCircle_coe 1 y
  have hspace_coe : ∀ (τ y : ℝ), spaceDeriv f τ (y : UnitAddCircle) =
      -2 * Real.pi * Real.exp (-τ) * Real.sin (2 * Real.pi * y) := fun τ y ↦ by
    rw [spaceDeriv_apply, VerticalOscillation.circleDeriv_coe,
      show (fun s : ℝ ↦ f τ (s : UnitAddCircle)) =
        fun s : ℝ ↦ Real.exp (-τ) * Real.cos (2 * Real.pi * s) from
        funext fun s ↦ by simp only [f, hre]]
    have h1 : HasDerivAt (fun s : ℝ ↦ 2 * Real.pi * s) (2 * Real.pi) y := by
      simpa using (hasDerivAt_id y).const_mul (2 * Real.pi)
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-τ) * Real.cos (2 * Real.pi * s))
        (Real.exp (-τ) * (-Real.sin (2 * Real.pi * y) * (2 * Real.pi))) y := by
      simpa only [Function.comp_def] using
        ((Real.hasDerivAt_cos (2 * Real.pi * y)).comp y h1).const_mul (Real.exp (-τ))
    rw [h2.deriv]
    ring
  have hcd_f : ContDiffOn ℝ 1 (spaceTimeLift f) (Ioi 0 ×ˢ univ) := by
    rw [show spaceTimeLift f = fun p : ℝ × ℝ ↦ Real.exp (-p.1) * Real.cos (2 * Real.pi * p.2) from
      funext fun p ↦ by simp only [spaceTimeLift_apply, f, hre]]
    exact (contDiff_fst.neg.exp.mul (contDiff_const.mul contDiff_snd).cos).contDiffOn
  have hcd_fx : ContDiffOn ℝ 1 (spaceTimeLift (spaceDeriv f)) (Ioi 0 ×ˢ univ) := by
    rw [show spaceTimeLift (spaceDeriv f) =
        fun p : ℝ × ℝ ↦ -2 * Real.pi * Real.exp (-p.1) * Real.sin (2 * Real.pi * p.2) from
      funext fun p ↦ by simp only [spaceTimeLift_apply, hspace_coe]]
    exact ((contDiff_const.mul contDiff_fst.neg.exp).mul
      (contDiff_const.mul contDiff_snd).sin).contDiffOn
  refine ⟨hcd_f, hcd_fx, fun t x ht ↦ ?_⟩
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
  have hcomm := spaceDeriv_timeDeriv_eq_timeDeriv_spaceDeriv hcd_f hcd_fx ht (x := y)
  refine ⟨hcomm, ?_⟩
  rw [hcomm, timeDeriv_apply,
    show (fun τ : ℝ ↦ spaceDeriv f τ (y : UnitAddCircle)) =
      fun τ : ℝ ↦ (-2 * Real.pi * Real.sin (2 * Real.pi * y)) * Real.exp (-τ) from
      funext fun τ ↦ by rw [hspace_coe]; ring]
  have hdt : HasDerivAt (fun τ : ℝ ↦ Real.exp (-τ)) (-Real.exp (-t)) t := by
    simpa only [Function.comp_def, mul_neg, mul_one] using
      (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg
  rw [(hdt.const_mul (-2 * Real.pi * Real.sin (2 * Real.pi * y))).deriv, him]
  ring

end CircleIntegrationAndSobolev

end UnitAddCircle

end
