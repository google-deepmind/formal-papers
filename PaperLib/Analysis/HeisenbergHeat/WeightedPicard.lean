/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Weighted Measurable Bounded Spaces, Power-Law Contractions, and Volterra Uniqueness

Domain-agnostic functional-analytic infrastructure for Picard iteration in weighted $L^\infty$
spaces of measurable real-valued functions, mean-value Lipschitz bounds for superlinear power
nonlinearities, closed-ball Banach fixed-point theorems in supercritical, subcritical, and critical
lifespan regimes, and measurability-free iterated Volterra uniqueness.

## Main declarations

* `MeasureTheory.IsPosWeight`: typeclass asserting pointwise positivity `∀ x, 0 < w x` of a real
  weight `w : Ω → ℝ`, with `isPosWeight_iff` and `isPosWeight_pos`.
* `MeasureTheory.WeightedBoundedFun`: bundled space of measurable functions `f : Ω → ℝ` satisfying
  `∃ C ≥ 0, ∀ x, w x * |f x| ≤ C`, equipped with `FunLike`, `AddCommGroup`, `Module ℝ`,
  `NormedAddCommGroup`, `NormedSpace ℝ`, and `CompleteSpace` (for `[IsPosWeight w]`), together with
  `ofFun`, `norm_def`, `weight_mul_abs_le_norm`, `norm_le_iff`, and `abs_le_norm_div_weight`.
* `Real.abs_rpow_sub_rpow_le_of_nonneg`, `Real.abs_abs_rpow_sub_abs_rpow_le`: Lagrange mean-value
  Lipschitz inequalities for `x ↦ x ^ p` and `a ↦ |a| ^ p` with `1 < p`.
* `existsUnique_fixedPoint_closedBall_of_power_bound`: closed-ball Banach contraction for operators
  satisfying superlinear power growth and Lipschitz bounds.
* `exists_eps_fixedPoint_supercritical`, `exists_time_fixedPoint_subcritical`,
  `exists_time_fixedPoint_critical`: parameter-regime specializations yielding global small-data
  existence, algebraic subcritical lifespan `T ≤ C * ε ^ (-(p - 1) / (1 - θ))`, and exponential
  critical lifespan `T ≤ exp (C * ε ^ (-(p - 1)))`.
* `MeasureTheory.eq_zero_of_volterra_poly_bound`,
  `MeasureTheory.eq_zero_of_volterra_poly_bound_Ici`: measurability-free iterated-polynomial
  Volterra uniqueness on `[0, T)` and `[0, ∞)`.
* Concrete positive and negative witnesses on `ℝ`: `MeasureTheory.isPosWeight_one_add_sq`,
  `MeasureTheory.not_isPosWeight_sq`, `MeasureTheory.invOneAddSqWeightedFun`,
  `MeasureTheory.norm_invOneAddSqWeightedFun`, `MeasureTheory.not_weightedBounded_const_one`, and
  `existsUnique_fixedPoint_real_power_witness`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped NNReal Topology

/-! ### Positive Weights and Weighted Measurable Bounded Functions -/

namespace MeasureTheory

section PosWeight

/-- A real-valued weight `w : Ω → ℝ` is strictly positive pointwise. -/
class IsPosWeight {Ω : Type*} (w : Ω → ℝ) : Prop where
  /-- Pointwise positivity of the weight. -/
  pos : ∀ x, 0 < w x

@[simp, grind =]
theorem isPosWeight_iff {Ω : Type*} {w : Ω → ℝ} : IsPosWeight w ↔ ∀ x, 0 < w x :=
  ⟨fun h ↦ h.pos, fun h ↦ ⟨h⟩⟩

/-- Pointwise positivity extracted from `IsPosWeight w`. -/
theorem isPosWeight_pos {Ω : Type*} (w : Ω → ℝ) [hw : IsPosWeight w] (x : Ω) : 0 < w x :=
  hw.pos x

end PosWeight

/-- The space of measurable functions `f : Ω → ℝ` with finite weighted supremum norm
`sup_x w(x) * |f(x)|`. -/
structure WeightedBoundedFun (Ω : Type*) [MeasurableSpace Ω] (w : Ω → ℝ) where
  /-- The underlying real-valued function. -/
  toFun : Ω → ℝ
  /-- Measurability of the underlying function. -/
  measurable_toFun : Measurable toFun
  /-- Uniform boundedness of the weighted magnitude `x ↦ w x * |toFun x|`. -/
  bdd_weighted : ∃ C ≥ 0, ∀ x, w x * |toFun x| ≤ C

namespace WeightedBoundedFun

section Basic

variable {Ω : Type*} [MeasurableSpace Ω] {w : Ω → ℝ}

/-- `FunLike` coercion of a `WeightedBoundedFun` to its underlying function `Ω → ℝ`. -/
instance instFunLike : FunLike (WeightedBoundedFun Ω w) Ω ℝ where
  coe f := f.toFun
  coe_injective f g h := by
    cases f
    cases g
    congr

@[ext]
theorem ext {f g : WeightedBoundedFun Ω w} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- Equational characterization of the underlying function of a `WeightedBoundedFun`. -/
theorem toFun_eq_coe (f : WeightedBoundedFun Ω w) : f.toFun = f := rfl

/-- Measurability of a `WeightedBoundedFun`. -/
protected theorem measurable (f : WeightedBoundedFun Ω w) : Measurable f :=
  f.measurable_toFun

/-- Weighted boundedness witness of a `WeightedBoundedFun`. -/
protected theorem bdd (f : WeightedBoundedFun Ω w) : ∃ C ≥ 0, ∀ x, w x * |f x| ≤ C :=
  f.bdd_weighted

/-- Construct a `WeightedBoundedFun` from a measurable function and an explicit weighted bound. -/
def ofFun (f : Ω → ℝ) (hf : Measurable f) {C : ℝ} (hC : 0 ≤ C) (hb : ∀ x, w x * |f x| ≤ C) :
    WeightedBoundedFun Ω w :=
  ⟨f, hf, ⟨C, hC, hb⟩⟩

/-- Equational unfolding of `ofFun`. -/
theorem ofFun_def (f : Ω → ℝ) (hf : Measurable f) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ x, w x * |f x| ≤ C) :
    (ofFun f hf hC hb : Ω → ℝ) = f := rfl

@[simp, grind =]
theorem ofFun_apply (f : Ω → ℝ) (hf : Measurable f) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ x, w x * |f x| ≤ C) (x : Ω) :
    ofFun f hf hC hb x = f x := rfl

/-- Zero element of `WeightedBoundedFun Ω w`. -/
instance instZero : Zero (WeightedBoundedFun Ω w) where
  zero :=
    ⟨0, measurable_const, ⟨0, le_rfl, fun x ↦ by simp⟩⟩

@[simp, grind =]
theorem coe_zero (x : Ω) : ((0 : WeightedBoundedFun Ω w) : Ω → ℝ) x = 0 := rfl

/-- Pointwise negation on `WeightedBoundedFun Ω w`. -/
instance instNeg : Neg (WeightedBoundedFun Ω w) where
  neg f :=
    ⟨fun x ↦ -f x, f.measurable.neg, by
      obtain ⟨C, hC, hb⟩ := f.bdd
      exact ⟨C, hC, fun x ↦ by simpa only [abs_neg] using hb x⟩⟩

@[simp, grind =]
theorem coe_neg (f : WeightedBoundedFun Ω w) (x : Ω) :
    ((-f : WeightedBoundedFun Ω w) : Ω → ℝ) x = -f x := rfl

/-- Pointwise real scalar multiplication on `WeightedBoundedFun Ω w`. -/
instance instSMul : SMul ℝ (WeightedBoundedFun Ω w) where
  smul c f :=
    ⟨fun x ↦ c * f x, measurable_const.mul f.measurable, by
      obtain ⟨C, hC, hb⟩ := f.bdd
      refine ⟨|c| * C, mul_nonneg (abs_nonneg c) hC, fun x ↦ ?_⟩
      calc
        w x * |c * f x| = |c| * (w x * |f x|) := by
          rw [abs_mul]
          ring
        _ ≤ |c| * C := mul_le_mul_of_nonneg_left (hb x) (abs_nonneg c)⟩

@[simp, grind =]
theorem coe_smul (c : ℝ) (f : WeightedBoundedFun Ω w) (x : Ω) :
    ((c • f : WeightedBoundedFun Ω w) : Ω → ℝ) x = c * f x := rfl

/-- Weighted supremum norm on `WeightedBoundedFun Ω w`:
`‖f‖ = sSup (Set.range fun x ↦ w x * |f x|)`. -/
noncomputable instance instNorm : Norm (WeightedBoundedFun Ω w) where
  norm f := sSup (Set.range fun x ↦ w x * |f x|)

/-- Equational unfolding of the norm on `WeightedBoundedFun Ω w`. -/
theorem norm_def (f : WeightedBoundedFun Ω w) :
    ‖f‖ = sSup (Set.range fun x ↦ w x * |f x|) := rfl

private theorem bddAbove_range_weight_mul_abs (f : WeightedBoundedFun Ω w) :
    BddAbove (Set.range fun x ↦ w x * |f x|) := by
  obtain ⟨C, -, hb⟩ := f.bdd
  exact ⟨C, by rintro _ ⟨x, rfl⟩; exact hb x⟩

/-- Pointwise bound `w x * |f x| ≤ ‖f‖`. -/
theorem weight_mul_abs_le_norm (f : WeightedBoundedFun Ω w) (x : Ω) :
    w x * |f x| ≤ ‖f‖ :=
  le_csSup (bddAbove_range_weight_mul_abs f) ⟨x, rfl⟩

/-- Characterization of `‖f‖ ≤ C` for `0 ≤ C` by the pointwise weighted inequality. -/
theorem norm_le_iff {f : WeightedBoundedFun Ω w} {C : ℝ} (hC : 0 ≤ C) :
    ‖f‖ ≤ C ↔ ∀ x, w x * |f x| ≤ C := by
  constructor
  · intro h x
    exact (weight_mul_abs_le_norm f x).trans h
  · intro h
    rw [norm_def]
    exact Real.sSup_le (by rintro _ ⟨x, rfl⟩; exact h x) hC

end Basic

section Algebra

variable {Ω : Type*} [MeasurableSpace Ω] {w : Ω → ℝ} [IsPosWeight w]

/-- Pointwise addition on `WeightedBoundedFun Ω w`. -/
instance instAdd : Add (WeightedBoundedFun Ω w) where
  add f g :=
    ⟨fun x ↦ f x + g x, f.measurable.add g.measurable, by
      obtain ⟨Cf, hCf, hbf⟩ := f.bdd
      obtain ⟨Cg, hCg, hbg⟩ := g.bdd
      refine ⟨Cf + Cg, add_nonneg hCf hCg, fun x ↦ ?_⟩
      have hw : 0 ≤ w x := (isPosWeight_pos w x).le
      calc
        w x * |f x + g x| ≤ w x * (|f x| + |g x|) :=
          mul_le_mul_of_nonneg_left (abs_add_le _ _) hw
        _ = w x * |f x| + w x * |g x| := mul_add _ _ _
        _ ≤ Cf + Cg := add_le_add (hbf x) (hbg x)⟩

@[simp, grind =]
theorem coe_add (f g : WeightedBoundedFun Ω w) (x : Ω) :
    ((f + g : WeightedBoundedFun Ω w) : Ω → ℝ) x = f x + g x := rfl

/-- Pointwise subtraction on `WeightedBoundedFun Ω w`. -/
instance instSub : Sub (WeightedBoundedFun Ω w) where
  sub f g :=
    ⟨fun x ↦ f x - g x, f.measurable.sub g.measurable, by
      obtain ⟨Cf, hCf, hbf⟩ := f.bdd
      obtain ⟨Cg, hCg, hbg⟩ := g.bdd
      refine ⟨Cf + Cg, add_nonneg hCf hCg, fun x ↦ ?_⟩
      have hw : 0 ≤ w x := (isPosWeight_pos w x).le
      calc
        w x * |f x - g x| ≤ w x * (|f x| + |g x|) :=
          mul_le_mul_of_nonneg_left (abs_sub _ _) hw
        _ = w x * |f x| + w x * |g x| := mul_add _ _ _
        _ ≤ Cf + Cg := add_le_add (hbf x) (hbg x)⟩

@[simp, grind =]
theorem coe_sub (f g : WeightedBoundedFun Ω w) (x : Ω) :
    ((f - g : WeightedBoundedFun Ω w) : Ω → ℝ) x = f x - g x := rfl

/-- Additive commutative group structure on `WeightedBoundedFun Ω w`. -/
instance instAddCommGroup : AddCommGroup (WeightedBoundedFun Ω w) where
  add_assoc f g h := ext fun x ↦ add_assoc (f x) (g x) (h x)
  zero_add f := ext fun x ↦ zero_add (f x)
  add_zero f := ext fun x ↦ add_zero (f x)
  add_comm f g := ext fun x ↦ add_comm (f x) (g x)
  sub_eq_add_neg f g := ext fun x ↦ sub_eq_add_neg (f x) (g x)
  neg_add_cancel f := ext fun x ↦ neg_add_cancel (f x)
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- Real vector space structure on `WeightedBoundedFun Ω w`. -/
instance instModule : Module ℝ (WeightedBoundedFun Ω w) where
  one_smul f := ext fun x ↦ one_mul (f x)
  mul_smul a b f := ext fun x ↦ mul_assoc a b (f x)
  smul_zero a := ext fun _ ↦ mul_zero a
  smul_add a f g := ext fun x ↦ mul_add a (f x) (g x)
  add_smul a b f := ext fun x ↦ add_mul a b (f x)
  zero_smul f := ext fun x ↦ zero_mul (f x)

end Algebra

section NormedSpace

variable {Ω : Type*} [MeasurableSpace Ω] {w : Ω → ℝ} [IsPosWeight w]

/-- Nonnegativity of the weighted supremum norm. -/
theorem norm_nonneg (f : WeightedBoundedFun Ω w) : 0 ≤ ‖f‖ := by
  by_cases hΩ : Nonempty Ω
  · obtain ⟨x⟩ := hΩ
    have h0 : 0 ≤ w x * |f x| := mul_nonneg (isPosWeight_pos w x).le (abs_nonneg _)
    exact h0.trans (le_csSup (bddAbove_range_weight_mul_abs f) ⟨x, rfl⟩)
  · rw [norm_def, Set.range_eq_empty_iff.mpr (not_nonempty_iff.mp hΩ), Real.sSup_empty]

/-- Pointwise unweighted bound `|f x| ≤ ‖f‖ / w x`. -/
theorem abs_le_norm_div_weight (f : WeightedBoundedFun Ω w) (x : Ω) :
    |f x| ≤ ‖f‖ / w x := by
  rw [le_div_iff₀ (isPosWeight_pos w x), mul_comm]
  exact weight_mul_abs_le_norm f x

private theorem norm_zero_aux : ‖(0 : WeightedBoundedFun Ω w)‖ = 0 := by
  apply le_antisymm
  · exact (norm_le_iff le_rfl).mpr fun x ↦ by simp
  · exact norm_nonneg 0

private theorem norm_smul_aux (c : ℝ) (f : WeightedBoundedFun Ω w) :
    ‖c • f‖ = |c| * ‖f‖ := by
  apply le_antisymm
  · refine (norm_le_iff (mul_nonneg (abs_nonneg c) (norm_nonneg f))).mpr fun x ↦ ?_
    calc
      w x * |(c • f) x| = |c| * (w x * |f x|) := by
        rw [coe_smul, abs_mul]
        ring
      _ ≤ |c| * ‖f‖ := mul_le_mul_of_nonneg_left (weight_mul_abs_le_norm f x) (abs_nonneg c)
  · by_cases hc : c = 0
    · simp [hc, norm_zero_aux]
    · have hc_pos : 0 < |c| := abs_pos.mpr hc
      rw [← le_div_iff₀' hc_pos]
      refine (norm_le_iff (div_nonneg (norm_nonneg (c • f)) hc_pos.le)).mpr fun x ↦ ?_
      rw [le_div_iff₀' hc_pos]
      have h := weight_mul_abs_le_norm (c • f) x
      rw [coe_smul, abs_mul] at h
      linarith

private theorem norm_add_le_aux (f g : WeightedBoundedFun Ω w) :
    ‖f + g‖ ≤ ‖f‖ + ‖g‖ := by
  refine (norm_le_iff (add_nonneg (norm_nonneg f) (norm_nonneg g))).mpr fun x ↦ ?_
  calc
    w x * |(f + g) x| ≤ w x * (|f x| + |g x|) :=
      mul_le_mul_of_nonneg_left (abs_add_le (f x) (g x)) (isPosWeight_pos w x).le
    _ = w x * |f x| + w x * |g x| := mul_add _ _ _
    _ ≤ ‖f‖ + ‖g‖ := add_le_add (weight_mul_abs_le_norm f x) (weight_mul_abs_le_norm g x)

private theorem eq_zero_of_norm_eq_zero_aux (f : WeightedBoundedFun Ω w) (hf : ‖f‖ = 0) :
    f = 0 := by
  ext x
  have h1 : w x * |f x| ≤ 0 := hf ▸ weight_mul_abs_le_norm f x
  have h2 : 0 ≤ w x * |f x| := mul_nonneg (isPosWeight_pos w x).le (abs_nonneg _)
  have h3 : w x * |f x| = 0 := le_antisymm h1 h2
  have h4 : |f x| = 0 := (mul_eq_zero.mp h3).resolve_left (isPosWeight_pos w x).ne'
  exact abs_eq_zero.mp h4

/-- Core normed-space axioms for `WeightedBoundedFun Ω w`. -/
theorem normedSpaceCore : NormedSpace.Core ℝ (WeightedBoundedFun Ω w) where
  norm_nonneg := norm_nonneg
  norm_eq_zero_iff f := ⟨eq_zero_of_norm_eq_zero_aux f, fun h ↦ h ▸ norm_zero_aux⟩
  norm_smul c f := by simpa [Real.norm_eq_abs] using norm_smul_aux c f
  norm_triangle := norm_add_le_aux

/-- Normed additive commutative group structure on `WeightedBoundedFun Ω w`. -/
noncomputable instance instNormedAddCommGroup :
    NormedAddCommGroup (WeightedBoundedFun Ω w) :=
  NormedAddCommGroup.ofCore normedSpaceCore

/-- Real normed space structure on `WeightedBoundedFun Ω w`. -/
noncomputable instance instNormedSpace : NormedSpace ℝ (WeightedBoundedFun Ω w) :=
  NormedSpace.ofCore normedSpaceCore

/-- Completeness of `WeightedBoundedFun Ω w` for any pointwise positive weight `w`. -/
instance instCompleteSpace : CompleteSpace (WeightedBoundedFun Ω w) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hpt_cauchy : ∀ x : Ω, CauchySeq fun n ↦ u n x := by
    intro x
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu (w x * ε) (mul_pos (isPosWeight_pos w x) hε)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hdist : ‖u m - u n‖ < w x * ε := by
      simpa [dist_eq_norm] using hN m hm n hn
    have hle : w x * |u m x - u n x| ≤ ‖u m - u n‖ := by
      simpa [coe_sub] using weight_mul_abs_le_norm (u m - u n) x
    have hlt : w x * |u m x - u n x| < w x * ε := hle.trans_lt hdist
    have hlt' : |u m x - u n x| < ε := (mul_lt_mul_iff_right₀ (isPosWeight_pos w x)).mp hlt
    simpa [Real.dist_eq] using hlt'
  choose g hg using fun x ↦ cauchySeq_tendsto_of_complete (hpt_cauchy x)
  have hg_meas : Measurable g :=
    measurable_of_tendsto_metrizable (fun n ↦ (u n).measurable) (tendsto_pi_nhds.mpr hg)
  have hbound : ∃ C ≥ 0, ∀ x, w x * |g x| ≤ C := by
    rw [Metric.cauchySeq_iff] at hu
    obtain ⟨N, hN⟩ := hu 1 zero_lt_one
    refine ⟨‖u N‖ + 1, add_nonneg (norm_nonneg (u N)) zero_le_one, fun x ↦ ?_⟩
    have hlim : Tendsto (fun n ↦ w x * |u n x|) atTop (𝓝 (w x * |g x|)) :=
      (continuous_const.mul continuous_abs).continuousAt.tendsto.comp (hg x)
    refine le_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    have hdiff : w x * |u n x - u N x| ≤ 1 := by
      have h1 : w x * |u n x - u N x| ≤ ‖u n - u N‖ := by
        simpa [coe_sub] using weight_mul_abs_le_norm (u n - u N) x
      have h2 : ‖u n - u N‖ < 1 := by simpa [dist_eq_norm] using hN n hn N le_rfl
      exact h1.trans h2.le
    have htri : |u n x| ≤ |u N x| + |u n x - u N x| := by
      have := abs_add_le (u N x) (u n x - u N x)
      simpa [add_sub_cancel] using this
    calc
      w x * |u n x| ≤ w x * (|u N x| + |u n x - u N x|) :=
        mul_le_mul_of_nonneg_left htri (isPosWeight_pos w x).le
      _ = w x * |u N x| + w x * |u n x - u N x| := mul_add _ _ _
      _ ≤ ‖u N‖ + 1 := add_le_add (weight_mul_abs_le_norm (u N) x) hdiff
  let f : WeightedBoundedFun Ω w := ⟨g, hg_meas, hbound⟩
  refine ⟨f, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  rw [Metric.cauchySeq_iff] at hu
  obtain ⟨N, hN⟩ := hu (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_eq_norm]
  have hle : ‖u n - f‖ ≤ ε / 2 := by
    refine (norm_le_iff (half_pos hε).le).mpr fun x ↦ ?_
    have hlim : Tendsto (fun m ↦ w x * |u n x - u m x|) atTop (𝓝 (w x * |u n x - g x|)) := by
      have hsub : Tendsto (fun m ↦ u n x - u m x) atTop (𝓝 (u n x - g x)) :=
        tendsto_const_nhds.sub (hg x)
      exact (continuous_const.mul continuous_abs).continuousAt.tendsto.comp hsub
    change w x * |u n x - g x| ≤ ε / 2
    refine le_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop N] with m hm
    have h1 : w x * |u n x - u m x| ≤ ‖u n - u m‖ := by
      simpa [coe_sub] using weight_mul_abs_le_norm (u n - u m) x
    have h2 : ‖u n - u m‖ < ε / 2 := by simpa [dist_eq_norm] using hN n hn m hm
    exact h1.trans h2.le
  linarith

end NormedSpace

end WeightedBoundedFun

end MeasureTheory

/-! ### Power Nonlinearity Mean-Value Lipschitz Inequalities -/

namespace Real

/-- Lagrange mean-value Lipschitz inequality for `x ↦ x ^ p` on `[0, ∞)` when `1 < p`:
`|x ^ p - y ^ p| ≤ p * |x - y| * (x ^ (p - 1) + y ^ (p - 1))`. -/
theorem abs_rpow_sub_rpow_le_of_nonneg {p x y : ℝ} (hp : 1 < p) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |x ^ p - y ^ p| ≤ p * |x - y| * (x ^ (p - 1) + y ^ (p - 1)) := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hp1_nonneg : 0 ≤ p - 1 := sub_nonneg.mpr hp.le
  have h_le : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b →
      b ^ p - a ^ p ≤ p * (b - a) * (a ^ (p - 1) + b ^ (p - 1)) := by
    intro a b ha hab
    rcases hab.eq_or_lt with rfl | hlt
    · simp
    · have hcont : ContinuousOn (fun t : ℝ ↦ t ^ p) (Icc a b) :=
        fun t ht ↦ (Real.continuousAt_rpow_const t p (Or.inr hp_pos.le)).continuousWithinAt
      have hderiv : ∀ t ∈ Ioo a b, HasDerivAt (fun s : ℝ ↦ s ^ p) (p * t ^ (p - 1)) t := by
        intro t ht
        exact Real.hasDerivAt_rpow_const (Or.inl (ha.trans_lt ht.1).ne')
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ p)
        (fun t : ℝ ↦ p * t ^ (p - 1)) hlt hcont hderiv
      have hba : 0 < b - a := sub_pos.mpr hlt
      have heq : b ^ p - a ^ p = p * c ^ (p - 1) * (b - a) := by
        rw [hslope, div_mul_cancel₀ _ hba.ne']
      have hc_le_b : c ^ (p - 1) ≤ b ^ (p - 1) :=
        Real.rpow_le_rpow (ha.trans hc.1.le) hc.2.le hp1_nonneg
      have ha_nonneg : 0 ≤ a ^ (p - 1) := Real.rpow_nonneg ha _
      rw [heq]
      nlinarith [mul_pos hp_pos hba]
  rcases le_total x y with hxy | hyx
  · have hpow : x ^ p ≤ y ^ p := Real.rpow_le_rpow hx hxy hp_pos.le
    rw [abs_of_nonpos (sub_nonpos.mpr hpow), neg_sub, abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub]
    exact h_le hx hxy
  · have hpow : y ^ p ≤ x ^ p := Real.rpow_le_rpow hy hyx hp_pos.le
    rw [abs_of_nonneg (sub_nonneg.mpr hpow), abs_of_nonneg (sub_nonneg.mpr hyx)]
    simpa [add_comm] using h_le hy hyx

/-- Mean-value Lipschitz inequality for `a ↦ |a| ^ p` on `ℝ` when `1 < p`:
`|(|a| ^ p) - (|b| ^ p)| ≤ p * |a - b| * (|a| ^ (p - 1) + |b| ^ (p - 1))`. -/
theorem abs_abs_rpow_sub_abs_rpow_le {p a b : ℝ} (hp : 1 < p) :
    |(|a| ^ p) - |b| ^ p| ≤ p * |a - b| * (|a| ^ (p - 1) + |b| ^ (p - 1)) := by
  have h1 := abs_rpow_sub_rpow_le_of_nonneg hp (abs_nonneg a) (abs_nonneg b)
  have h2 : |(|a|) - (|b|)| ≤ |a - b| := abs_abs_sub_abs_le_abs_sub a b
  have h3 : 0 ≤ |a| ^ (p - 1) + |b| ^ (p - 1) :=
    add_nonneg (Real.rpow_nonneg (abs_nonneg a) _) (Real.rpow_nonneg (abs_nonneg b) _)
  have hp_nonneg : 0 ≤ p := (zero_lt_one.trans hp).le
  exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hp_nonneg) h3)

end Real

/-! ### Abstract Closed-Ball Contractions for Superlinear Power Equations -/

section PowerContraction

variable {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]

/-- Closed-ball Banach fixed-point theorem for an operator `Φ : E → E` obeying superlinear power
growth `‖Φ u‖ ≤ A + B * ‖u‖ ^ p` and difference Lipschitz bound
`‖Φ u - Φ v‖ ≤ p * B * ‖u - v‖ * (‖u‖ ^ (p - 1) + ‖v‖ ^ (p - 1))` on `Metric.closedBall 0 R`
with `1 < p`. -/
theorem existsUnique_fixedPoint_closedBall_of_power_bound {Φ : E → E} {p A B R : ℝ}
    (hp : 1 < p) (hB : 0 ≤ B) (hR : 0 < R)
    (h_self : ∀ u ∈ Metric.closedBall (0 : E) R, ‖Φ u‖ ≤ A + B * ‖u‖ ^ p)
    (h_lip : ∀ u ∈ Metric.closedBall (0 : E) R, ∀ v ∈ Metric.closedBall (0 : E) R,
      ‖Φ u - Φ v‖ ≤ p * B * ‖u - v‖ * (‖u‖ ^ (p - 1) + ‖v‖ ^ (p - 1)))
    (hA_le : A ≤ R / 2) (hBR_le : B * R ^ p ≤ R / 2) (hcontr : 2 * p * B * R ^ (p - 1) ≤ 1 / 2) :
    ∃! u : E, u ∈ Metric.closedBall (0 : E) R ∧ Φ u = u := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hp1_nonneg : 0 ≤ p - 1 := sub_nonneg.mpr hp.le
  let s : Set E := Metric.closedBall (0 : E) R
  have hmaps : MapsTo Φ s s := by
    intro u hu
    have hu_norm : ‖u‖ ≤ R := by simpa [s, Metric.mem_closedBall, dist_zero_right] using hu
    rw [Metric.mem_closedBall, dist_zero_right]
    have hpow : ‖u‖ ^ p ≤ R ^ p := Real.rpow_le_rpow (norm_nonneg u) hu_norm hp_pos.le
    calc
      ‖Φ u‖ ≤ A + B * ‖u‖ ^ p := h_self u hu
      _ ≤ R / 2 + B * R ^ p := add_le_add hA_le (mul_le_mul_of_nonneg_left hpow hB)
      _ ≤ R / 2 + R / 2 := add_le_add le_rfl hBR_le
      _ = R := add_halves R
  let K : ℝ≥0 := ⟨(1 / 2 : ℝ), by norm_num⟩
  have hK_lt : K < 1 := by
    change ((1 / 2 : ℝ) : ℝ) < 1
    norm_num
  have hcontract : ContractingWith K (hmaps.restrict Φ s s) := by
    refine ⟨hK_lt, LipschitzWith.of_dist_le_mul fun u v ↦ ?_⟩
    have hu : ‖(u : E)‖ ≤ R := by
      have hmem : (u : E) ∈ Metric.closedBall (0 : E) R := u.property
      rwa [Metric.mem_closedBall, dist_zero_right] at hmem
    have hv : ‖(v : E)‖ ≤ R := by
      have hmem : (v : E) ∈ Metric.closedBall (0 : E) R := v.property
      rwa [Metric.mem_closedBall, dist_zero_right] at hmem
    have hu_pow : ‖(u : E)‖ ^ (p - 1) ≤ R ^ (p - 1) :=
      Real.rpow_le_rpow (norm_nonneg _) hu hp1_nonneg
    have hv_pow : ‖(v : E)‖ ^ (p - 1) ≤ R ^ (p - 1) :=
      Real.rpow_le_rpow (norm_nonneg _) hv hp1_nonneg
    change dist (Φ u) (Φ v) ≤ (1 / 2 : ℝ) * dist (u : E) (v : E)
    rw [dist_eq_norm, dist_eq_norm]
    calc
      ‖Φ u - Φ v‖ ≤ p * B * ‖(u : E) - v‖ * (‖(u : E)‖ ^ (p - 1) + ‖(v : E)‖ ^ (p - 1)) :=
        h_lip u u.property v v.property
      _ ≤ p * B * ‖(u : E) - v‖ * (R ^ (p - 1) + R ^ (p - 1)) :=
        mul_le_mul_of_nonneg_left (add_le_add hu_pow hv_pow)
          (mul_nonneg (mul_nonneg hp_pos.le hB) (norm_nonneg _))
      _ = (2 * p * B * R ^ (p - 1)) * ‖(u : E) - v‖ := by ring
      _ ≤ (1 / 2 : ℝ) * ‖(u : E) - v‖ := mul_le_mul_of_nonneg_right hcontr (norm_nonneg _)
  have h0_mem : (0 : E) ∈ s := Metric.mem_closedBall_self hR.le
  obtain ⟨u, hu_mem, hu_fix, -, -⟩ :=
    hcontract.exists_fixedPoint' Metric.isClosed_closedBall.isComplete hmaps h0_mem
      (edist_ne_top _ _)
  refine ⟨u, ⟨hu_mem, hu_fix⟩, ?_⟩
  rintro v ⟨hv_mem, hv_fix⟩
  have hsub : (⟨v, hv_mem⟩ : s) = ⟨u, hu_mem⟩ :=
    hcontract.fixedPoint_unique' (Subtype.ext hv_fix) (Subtype.ext hu_fix)
  exact congrArg Subtype.val hsub

private theorem mul_rpow_le_half_of_two_mul_p {p B R : ℝ} (hp : 1 < p) (hR : 0 < R)
    (hcontr : 2 * p * B * R ^ (p - 1) ≤ 1 / 2) :
    B * R ^ p ≤ R / 2 := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hBR_nonneg : 0 ≤ R ^ (p - 1) := Real.rpow_nonneg hR.le _
  have hpow : R ^ p = R ^ (p - 1) * R := by
    rw [← Real.rpow_add_one hR.ne', sub_add_cancel]
  have h1 : B * R ^ (p - 1) ≤ 1 / 2 := by
    by_cases hB : 0 ≤ B
    · have : B * R ^ (p - 1) ≤ 2 * p * B * R ^ (p - 1) := by
        have h2p : (1 : ℝ) ≤ 2 * p := by linarith
        nlinarith [mul_nonneg hB hBR_nonneg]
      exact this.trans hcontr
    · have : B * R ^ (p - 1) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hB) hBR_nonneg
      linarith
  rw [hpow, ← mul_assoc]
  nlinarith

/-- Supercritical small-data Picard contraction: for any `C₀, C₁ > 0`, `R₀ ≥ 0`, `p > 1`, there
exists `ε₀ > 0` such that for all `ε ∈ (0, ε₀]` every operator `Φ : E → E` with growth bound
`C₀ * R₀ * ε + C₁ * ‖u‖ ^ p` and matching power Lipschitz constant on
`Metric.closedBall 0 (2 * C₀ * R₀ * ε)` has a unique fixed point in that ball. -/
theorem exists_eps_fixedPoint_supercritical {C₀ C₁ R₀ p : ℝ}
    (hC₀ : 0 < C₀) (hC₁ : 0 < C₁) (hR₀ : 0 ≤ R₀) (hp : 1 < p) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioc 0 ε₀, ∀ Φ : E → E,
      (∀ u ∈ Metric.closedBall (0 : E) (2 * C₀ * R₀ * ε), ‖Φ u‖ ≤ C₀ * R₀ * ε + C₁ * ‖u‖ ^ p) →
      (∀ u ∈ Metric.closedBall (0 : E) (2 * C₀ * R₀ * ε),
        ∀ v ∈ Metric.closedBall (0 : E) (2 * C₀ * R₀ * ε),
        ‖Φ u - Φ v‖ ≤ p * C₁ * ‖u - v‖ * (‖u‖ ^ (p - 1) + ‖v‖ ^ (p - 1))) →
      ∃! u : E, u ∈ Metric.closedBall (0 : E) (2 * C₀ * R₀ * ε) ∧ Φ u = u := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hp1_pos : 0 < p - 1 := sub_pos.mpr hp
  rcases hR₀.eq_or_lt with rfl | hR₀_pos
  · refine ⟨1, zero_lt_one, fun ε _ Φ hself _ ↦ ?_⟩
    have hΦ0 : Φ 0 = 0 := by
      have h0 : ‖Φ 0‖ ≤ 0 := by simpa [Real.zero_rpow hp_pos.ne'] using hself 0 (by simp)
      exact norm_le_zero_iff.mp h0
    refine ⟨0, ⟨by simp, hΦ0⟩, ?_⟩
    rintro v ⟨hv, -⟩
    simpa [Metric.mem_closedBall, dist_zero_right] using hv
  · let M : ℝ := 2 * C₀ * R₀
    have hM_pos : 0 < M := by positivity
    let c : ℝ := (1 / (4 * p * C₁)) ^ ((p - 1)⁻¹)
    have hc_pos : 0 < c := Real.rpow_pos_of_pos (by positivity) _
    refine ⟨c / M, div_pos hc_pos hM_pos, fun ε hε Φ hself hlip ↦ ?_⟩
    have hR_pos : 0 < M * ε := mul_pos hM_pos hε.1
    have hR_le_c : M * ε ≤ c := by
      calc
        M * ε ≤ M * (c / M) := mul_le_mul_of_nonneg_left hε.2 hM_pos.le
        _ = c := mul_div_cancel₀ c hM_pos.ne'
    have hR_pow : (M * ε) ^ (p - 1) ≤ 1 / (4 * p * C₁) := by
      calc
        (M * ε) ^ (p - 1) ≤ c ^ (p - 1) := Real.rpow_le_rpow hR_pos.le hR_le_c hp1_pos.le
        _ = 1 / (4 * p * C₁) := by
          dsimp only [c]
          rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hp1_pos.ne', Real.rpow_one]
    have hcontr : 2 * p * C₁ * (M * ε) ^ (p - 1) ≤ 1 / 2 := by
      have h1 : 2 * p * C₁ * (M * ε) ^ (p - 1) ≤ 2 * p * C₁ * (1 / (4 * p * C₁)) :=
        mul_le_mul_of_nonneg_left hR_pow (by positivity)
      have h2 : 2 * p * C₁ * (1 / (4 * p * C₁)) = 1 / 2 := by field_simp; ring
      linarith
    have hBR : C₁ * (M * ε) ^ p ≤ (M * ε) / 2 :=
      mul_rpow_le_half_of_two_mul_p hp hR_pos hcontr
    have hA : C₀ * R₀ * ε ≤ (M * ε) / 2 := by dsimp only [M]; linarith
    exact existsUnique_fixedPoint_closedBall_of_power_bound hp hC₁.le hR_pos hself hlip hA hBR
      hcontr

/-- Subcritical algebraic-lifespan Picard contraction: for `C₀, Cθ, R₀ > 0`, `p > 1`, and
`θ ∈ [0, 1)`, there exists `C > 0` such that for all `ε > 0` and
`0 < T ≤ C * ε ^ (-(p - 1) / (1 - θ))`, any operator `Φ : E → E` with coefficient
`B = Cθ * T ^ (1 - θ)` on `Metric.closedBall 0 (2 * C₀ * R₀ * ε)` has a unique fixed point in
that ball. -/
theorem exists_time_fixedPoint_subcritical {C₀ Cθ R₀ p θ : ℝ}
    (hC₀ : 0 < C₀) (hCθ : 0 < Cθ) (hR₀ : 0 < R₀) (hp : 1 < p) (hθ : θ ∈ Ico 0 1) :
    ∃ C > 0, ∀ ε > 0, ∀ T : ℝ, 0 < T → T ≤ C * ε ^ (-(p - 1) / (1 - θ)) →
      ∀ Φ : E → E,
        (∀ u ∈ Metric.closedBall (0 : E) (2 * C₀ * R₀ * ε),
          ‖Φ u‖ ≤ C₀ * R₀ * ε + (Cθ * T ^ (1 - θ)) * ‖u‖ ^ p) →
        (∀ u ∈ Metric.closedBall (0 : E) (2 * C₀ * R₀ * ε),
          ∀ v ∈ Metric.closedBall (0 : E) (2 * C₀ * R₀ * ε),
          ‖Φ u - Φ v‖ ≤
            p * (Cθ * T ^ (1 - θ)) * ‖u - v‖ * (‖u‖ ^ (p - 1) + ‖v‖ ^ (p - 1))) →
        ∃! u : E, u ∈ Metric.closedBall (0 : E) (2 * C₀ * R₀ * ε) ∧ Φ u = u := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hp1_pos : 0 < p - 1 := sub_pos.mpr hp
  have h1θ_pos : 0 < 1 - θ := sub_pos.mpr hθ.2
  let M : ℝ := 2 * C₀ * R₀
  have hM_pos : 0 < M := by positivity
  let K0 : ℝ := 1 / (4 * p * Cθ * M ^ (p - 1))
  have hK0_pos : 0 < K0 := by positivity
  let C : ℝ := K0 ^ ((1 - θ)⁻¹)
  have hC_pos : 0 < C := Real.rpow_pos_of_pos hK0_pos _
  refine ⟨C, hC_pos, fun ε hε T hT hT_le Φ hself hlip ↦ ?_⟩
  have hR_pos : 0 < M * ε := mul_pos hM_pos hε
  have hB_nonneg : 0 ≤ Cθ * T ^ (1 - θ) := mul_nonneg hCθ.le (Real.rpow_nonneg hT.le _)
  have hT_pow : T ^ (1 - θ) ≤ K0 * ε ^ (-(p - 1)) := by
    calc
      T ^ (1 - θ) ≤ (C * ε ^ (-(p - 1) / (1 - θ))) ^ (1 - θ) :=
        Real.rpow_le_rpow hT.le hT_le h1θ_pos.le
      _ = C ^ (1 - θ) * (ε ^ (-(p - 1) / (1 - θ))) ^ (1 - θ) :=
        Real.mul_rpow hC_pos.le (Real.rpow_nonneg hε.le _)
      _ = K0 * ε ^ (-(p - 1)) := by
        congr 1
        · dsimp only [C]
          rw [← Real.rpow_mul hK0_pos.le, inv_mul_cancel₀ h1θ_pos.ne', Real.rpow_one]
        · rw [← Real.rpow_mul hε.le, div_mul_cancel₀ _ h1θ_pos.ne']
  have hR_pow : (M * ε) ^ (p - 1) = M ^ (p - 1) * ε ^ (p - 1) :=
    Real.mul_rpow hM_pos.le hε.le
  have hcontr : 2 * p * (Cθ * T ^ (1 - θ)) * (M * ε) ^ (p - 1) ≤ 1 / 2 := by
    have h1 : 2 * p * (Cθ * T ^ (1 - θ)) * (M * ε) ^ (p - 1)
        ≤ 2 * p * (Cθ * (K0 * ε ^ (-(p - 1)))) * (M ^ (p - 1) * ε ^ (p - 1)) := by
      rw [hR_pow]
      have hcoeff : 0 ≤ 2 * p * Cθ * (M ^ (p - 1) * ε ^ (p - 1)) := by positivity
      have hmul := mul_le_mul_of_nonneg_left hT_pow hcoeff
      linarith
    have heps : ε ^ (-(p - 1)) * ε ^ (p - 1) = 1 := by
      rw [← Real.rpow_add hε, neg_add_cancel, Real.rpow_zero]
    have h2 : 2 * p * (Cθ * (K0 * ε ^ (-(p - 1)))) * (M ^ (p - 1) * ε ^ (p - 1))
        = (2 * p * Cθ * K0 * M ^ (p - 1)) * (ε ^ (-(p - 1)) * ε ^ (p - 1)) := by ring
    rw [h2, heps, mul_one] at h1
    have hK0_eq : 2 * p * Cθ * K0 * M ^ (p - 1) = 1 / 2 := by
      dsimp only [K0]
      have hMpow : M ^ (p - 1) ≠ 0 := (Real.rpow_pos_of_pos hM_pos _).ne'
      field_simp
      ring
    linarith
  have hBR : (Cθ * T ^ (1 - θ)) * (M * ε) ^ p ≤ (M * ε) / 2 :=
    mul_rpow_le_half_of_two_mul_p hp hR_pos hcontr
  have hA : C₀ * R₀ * ε ≤ (M * ε) / 2 := by dsimp only [M]; linarith
  exact existsUnique_fixedPoint_closedBall_of_power_bound hp hB_nonneg hR_pos hself hlip hA hBR
    hcontr

/-- Critical exponential-lifespan Picard contraction: for `C₀, C₂, R₀ > 0` and `p > 1`, there
exist `ε₀ > 0` and `C > 0` such that for all `ε ∈ (0, ε₀]` and
`0 < T ≤ Real.exp (C * ε ^ (-(p - 1)))`, any operator `Φ : E → E` with logarithmic coefficient
`B = C₂ * Real.log (Real.exp 1 + T)` on `Metric.closedBall 0 (2 * C₀ * R₀ * ε)` has a unique fixed
point in that ball. -/
theorem exists_time_fixedPoint_critical {C₀ C₂ R₀ p : ℝ}
    (hC₀ : 0 < C₀) (hC₂ : 0 < C₂) (hR₀ : 0 < R₀) (hp : 1 < p) :
    ∃ ε₀ > 0, ∃ C > 0, ∀ ε ∈ Ioc 0 ε₀, ∀ T : ℝ, 0 < T →
      T ≤ Real.exp (C * ε ^ (-(p - 1))) →
      ∀ Φ : E → E,
        (∀ u ∈ Metric.closedBall (0 : E) (2 * C₀ * R₀ * ε),
          ‖Φ u‖ ≤ C₀ * R₀ * ε + (C₂ * Real.log (Real.exp 1 + T)) * ‖u‖ ^ p) →
        (∀ u ∈ Metric.closedBall (0 : E) (2 * C₀ * R₀ * ε),
          ∀ v ∈ Metric.closedBall (0 : E) (2 * C₀ * R₀ * ε),
          ‖Φ u - Φ v‖ ≤
            p * (C₂ * Real.log (Real.exp 1 + T)) * ‖u - v‖ * (‖u‖ ^ (p - 1) + ‖v‖ ^ (p - 1))) →
        ∃! u : E, u ∈ Metric.closedBall (0 : E) (2 * C₀ * R₀ * ε) ∧ Φ u = u := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hp1_pos : 0 < p - 1 := sub_pos.mpr hp
  let M : ℝ := 2 * C₀ * R₀
  have hM_pos : 0 < M := by positivity
  let K0 : ℝ := 1 / (4 * p * C₂ * M ^ (p - 1))
  have hK0_pos : 0 < K0 := by positivity
  let C : ℝ := K0 / 2
  have hC_pos : 0 < C := half_pos hK0_pos
  let ε₀ : ℝ := (K0 / 4) ^ ((p - 1)⁻¹)
  have hε₀_pos : 0 < ε₀ := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨ε₀, hε₀_pos, C, hC_pos, fun ε hε T hT hT_le Φ hself hlip ↦ ?_⟩
  have hR_pos : 0 < M * ε := mul_pos hM_pos hε.1
  have he_gt : 1 < Real.exp 1 + T := by
    have : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    linarith
  have hlog_nonneg : 0 ≤ Real.log (Real.exp 1 + T) := Real.log_nonneg he_gt.le
  have hB_nonneg : 0 ≤ C₂ * Real.log (Real.exp 1 + T) := mul_nonneg hC₂.le hlog_nonneg
  have hε_pow : ε ^ (p - 1) ≤ K0 / 4 := by
    calc
      ε ^ (p - 1) ≤ ε₀ ^ (p - 1) := Real.rpow_le_rpow hε.1.le hε.2 hp1_pos.le
      _ = K0 / 4 := by
        dsimp only [ε₀]
        rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hp1_pos.ne', Real.rpow_one]
  have h_inv_ge : 4 / K0 ≤ ε ^ (-(p - 1)) := by
    rw [Real.rpow_neg hε.1.le]
    have h1 : 0 < ε ^ (p - 1) := Real.rpow_pos_of_pos hε.1 _
    rw [div_le_iff₀ hK0_pos]
    have h2 : 4 ≤ (ε ^ (p - 1))⁻¹ * K0 := by
      rw [inv_mul_eq_div, le_div_iff₀ h1]
      linarith
    exact h2
  have hC_eps_ge : 2 ≤ C * ε ^ (-(p - 1)) := by
    have h1 : C * (4 / K0) ≤ C * ε ^ (-(p - 1)) := mul_le_mul_of_nonneg_left h_inv_ge hC_pos.le
    have h2 : C * (4 / K0) = 2 := by dsimp only [C]; field_simp; ring
    linarith
  have hsum_le : Real.exp 1 + T ≤ Real.exp (C * ε ^ (-(p - 1)) + 2) := by
    have h_e_le : Real.exp 1 ≤ Real.exp (C * ε ^ (-(p - 1))) :=
      Real.exp_le_exp.mpr (by linarith)
    have h2_le_e2 : (2 : ℝ) ≤ Real.exp 2 := by
      have := Real.add_one_le_exp (2 : ℝ)
      linarith
    calc
      Real.exp 1 + T ≤ Real.exp (C * ε ^ (-(p - 1))) + Real.exp (C * ε ^ (-(p - 1))) :=
        add_le_add h_e_le hT_le
      _ = 2 * Real.exp (C * ε ^ (-(p - 1))) := by ring
      _ ≤ Real.exp 2 * Real.exp (C * ε ^ (-(p - 1))) :=
        mul_le_mul_of_nonneg_right h2_le_e2 (Real.exp_pos _).le
      _ = Real.exp (C * ε ^ (-(p - 1)) + 2) := by rw [← Real.exp_add, add_comm]
  have hlog_le : Real.log (Real.exp 1 + T) ≤ K0 * ε ^ (-(p - 1)) := by
    have h1 : Real.log (Real.exp 1 + T) ≤ Real.log (Real.exp (C * ε ^ (-(p - 1)) + 2)) :=
      Real.log_le_log (by linarith) hsum_le
    rw [Real.log_exp] at h1
    have h2 : C * ε ^ (-(p - 1)) + 2 ≤ 2 * (C * ε ^ (-(p - 1))) := by linarith
    have h3 : 2 * (C * ε ^ (-(p - 1))) = K0 * ε ^ (-(p - 1)) := by dsimp only [C]; ring
    linarith
  have hR_pow : (M * ε) ^ (p - 1) = M ^ (p - 1) * ε ^ (p - 1) :=
    Real.mul_rpow hM_pos.le hε.1.le
  have hcontr : 2 * p * (C₂ * Real.log (Real.exp 1 + T)) * (M * ε) ^ (p - 1) ≤ 1 / 2 := by
    have h1 : 2 * p * (C₂ * Real.log (Real.exp 1 + T)) * (M * ε) ^ (p - 1)
        ≤ 2 * p * (C₂ * (K0 * ε ^ (-(p - 1)))) * (M ^ (p - 1) * ε ^ (p - 1)) := by
      rw [hR_pow]
      have hε_pos : 0 < ε := hε.1
      have hcoeff : 0 ≤ 2 * p * C₂ * (M ^ (p - 1) * ε ^ (p - 1)) := by positivity
      have hmul := mul_le_mul_of_nonneg_left hlog_le hcoeff
      linarith
    have heps : ε ^ (-(p - 1)) * ε ^ (p - 1) = 1 := by
      rw [← Real.rpow_add hε.1, neg_add_cancel, Real.rpow_zero]
    have h2 : 2 * p * (C₂ * (K0 * ε ^ (-(p - 1)))) * (M ^ (p - 1) * ε ^ (p - 1))
        = (2 * p * C₂ * K0 * M ^ (p - 1)) * (ε ^ (-(p - 1)) * ε ^ (p - 1)) := by ring
    rw [h2, heps, mul_one] at h1
    have hK0_eq : 2 * p * C₂ * K0 * M ^ (p - 1) = 1 / 2 := by
      dsimp only [K0]
      have hMpow : M ^ (p - 1) ≠ 0 := (Real.rpow_pos_of_pos hM_pos _).ne'
      field_simp
      ring
    linarith
  have hBR : (C₂ * Real.log (Real.exp 1 + T)) * (M * ε) ^ p ≤ (M * ε) / 2 :=
    mul_rpow_le_half_of_two_mul_p hp hR_pos hcontr
  have hA : C₀ * R₀ * ε ≤ (M * ε) / 2 := by dsimp only [M]; linarith
  exact existsUnique_fixedPoint_closedBall_of_power_bound hp hB_nonneg hR_pos hself hlip hA hBR
    hcontr

end PowerContraction

/-! ### Measurability-Free Volterra Uniqueness -/

namespace MeasureTheory

/-- Measurability-free Volterra uniqueness on `[0, T)`: if `δ : ℝ → ℝ` is bounded in `[0, M]` on
`[0, T)` and dominated by `K * ∫ s in 0..t, g s` for every continuous majorant `g` of `δ` on
`(0, t)`, then `δ` vanishes identically on `[0, T)`. -/
theorem eq_zero_of_volterra_poly_bound {T M K : ℝ} {δ : ℝ → ℝ}
    (hδ_bdd : ∀ t ∈ Ico 0 T, 0 ≤ δ t ∧ δ t ≤ M)
    (h_step : ∀ t ∈ Ico 0 T, ∀ g : ℝ → ℝ, ContinuousOn g (Icc 0 t) →
      (∀ s ∈ Ioo 0 t, δ s ≤ g s) → δ t ≤ K * ∫ s in (0 : ℝ)..t, g s) :
    ∀ t ∈ Ico 0 T, δ t = 0 := by
  have hiter : ∀ n : ℕ, ∀ t ∈ Ico 0 T, δ t ≤ M * (K * t) ^ n / (n.factorial : ℝ) := by
    intro n
    induction n with
    | zero =>
      intro t ht
      simpa using (hδ_bdd t ht).2
    | succ n ih =>
      intro t ht
      let g : ℝ → ℝ := fun s ↦ M * (K * s) ^ n / (n.factorial : ℝ)
      have hg_cont : ContinuousOn g (Icc 0 t) := by
        dsimp only [g]
        fun_prop
      have hg_dom : ∀ s ∈ Ioo 0 t, δ s ≤ g s := fun s hs ↦
        ih s ⟨hs.1.le, hs.2.trans ht.2⟩
      have h1 : δ t ≤ K * ∫ s in (0 : ℝ)..t, g s := h_step t ht g hg_cont hg_dom
      have hint : ∫ s in (0 : ℝ)..t, g s =
          (M * K ^ n / (n.factorial : ℝ)) * (t ^ (n + 1) / (n + 1 : ℝ)) := by
        have hrew : ∀ s : ℝ, g s = (M * K ^ n / (n.factorial : ℝ)) * s ^ n := by
          intro s
          dsimp only [g]
          rw [mul_pow]
          ring
        simp_rw [hrew]
        rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero n),
          sub_zero]
      rw [hint] at h1
      have heq : K * ((M * K ^ n / (n.factorial : ℝ)) * (t ^ (n + 1) / (n + 1 : ℝ))) =
          M * (K * t) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
        have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
        have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_pow]
        field_simp
        ring
      exact h1.trans_eq heq
  intro t ht
  apply le_antisymm _ (hδ_bdd t ht).1
  have htend : Tendsto (fun n : ℕ ↦ M * (K * t) ^ n / (n.factorial : ℝ)) atTop (𝓝 0) := by
    have h0 := (Real.summable_pow_div_factorial (K * t)).tendsto_atTop_zero.const_mul M
    simpa [mul_div_assoc] using h0
  exact ge_of_tendsto htend (Eventually.of_forall fun n ↦ hiter n t ht)

/-- Global measurability-free Volterra uniqueness on `[0, ∞)`: if `δ : ℝ → ℝ` is nonnegative and
locally bounded on `[0, ∞)` (bounded on each `[0, T)` with `T > 0`) and satisfies the continuous
majorant Volterra inequality for all `t ≥ 0`, then `δ` vanishes identically on `[0, ∞)`. -/
theorem eq_zero_of_volterra_poly_bound_Ici {K : ℝ} {δ : ℝ → ℝ}
    (hδ_bdd : ∀ T > 0, ∃ M, ∀ t ∈ Ico 0 T, 0 ≤ δ t ∧ δ t ≤ M)
    (h_step : ∀ t ≥ 0, ∀ g : ℝ → ℝ, ContinuousOn g (Icc 0 t) →
      (∀ s ∈ Ioo 0 t, δ s ≤ g s) → δ t ≤ K * ∫ s in (0 : ℝ)..t, g s) :
    ∀ t ≥ 0, δ t = 0 := by
  intro t ht
  obtain ⟨M, hbdd⟩ := hδ_bdd (t + 1) (by linarith)
  exact eq_zero_of_volterra_poly_bound hbdd
    (fun s hs g hg hdom ↦ h_step s hs.1 g hg hdom) t ⟨ht, lt_add_one t⟩

end MeasureTheory

/-! ### Nontrivial Positive and Negative Witnesses -/

namespace MeasureTheory

/-- Positive witness for `IsPosWeight`: `x ↦ 1 + x ^ 2` is strictly positive on `ℝ`. -/
theorem isPosWeight_one_add_sq : IsPosWeight (fun x : ℝ ↦ 1 + x ^ 2) :=
  ⟨fun x ↦ by positivity⟩

/-- Negative witness for `IsPosWeight`: `x ↦ x ^ 2` vanishes at `0`. -/
theorem not_isPosWeight_sq : ¬ IsPosWeight (fun x : ℝ ↦ x ^ 2) := by
  intro h
  have h0 : 0 < (0 : ℝ) ^ 2 := h.pos 0
  norm_num at h0

/-- Nontrivial witness in `WeightedBoundedFun ℝ (fun x ↦ 1 + x ^ 2)`:
the rational decay function `x ↦ (1 + x ^ 2)⁻¹`. -/
noncomputable def invOneAddSqWeightedFun : WeightedBoundedFun ℝ (fun x : ℝ ↦ 1 + x ^ 2) :=
  WeightedBoundedFun.ofFun (fun x : ℝ ↦ (1 + x ^ 2)⁻¹)
    (by fun_prop) zero_le_one (fun x ↦ by
      have hpos : 0 < 1 + x ^ 2 := by positivity
      rw [abs_of_pos (inv_pos.mpr hpos), mul_inv_cancel₀ hpos.ne'])

@[simp, grind =]
theorem invOneAddSqWeightedFun_apply (x : ℝ) :
    invOneAddSqWeightedFun x = (1 + x ^ 2)⁻¹ := rfl

/-- The weighted norm of `invOneAddSqWeightedFun` equals `1`. -/
theorem norm_invOneAddSqWeightedFun : ‖invOneAddSqWeightedFun‖ = 1 := by
  have : IsPosWeight (fun x : ℝ ↦ 1 + x ^ 2) := isPosWeight_one_add_sq
  apply le_antisymm
  · refine (WeightedBoundedFun.norm_le_iff zero_le_one).mpr fun x ↦ ?_
    have hpos : 0 < 1 + x ^ 2 := by positivity
    rw [invOneAddSqWeightedFun_apply, abs_of_pos (inv_pos.mpr hpos), mul_inv_cancel₀ hpos.ne']
  · have h0 := WeightedBoundedFun.weight_mul_abs_le_norm invOneAddSqWeightedFun 0
    simpa [invOneAddSqWeightedFun_apply] using h0

/-- Negative boundedness witness: the constant function `1` is not bounded with respect to
the polynomial weight `x ↦ 1 + x ^ 2`. -/
theorem not_weightedBounded_const_one :
    ¬ ∃ C ≥ 0, ∀ x : ℝ, (1 + x ^ 2) * |(1 : ℝ)| ≤ C := by
  rintro ⟨C, hC, h⟩
  have h1 := h (Real.sqrt C + 1)
  have hsq : C < 1 + (Real.sqrt C + 1) ^ 2 := by
    have hnn : 0 ≤ Real.sqrt C := Real.sqrt_nonneg C
    nlinarith [Real.sq_sqrt hC]
  simp only [abs_one, mul_one] at h1
  linarith

end MeasureTheory

/-- Active witness instantiating `existsUnique_fixedPoint_closedBall_of_power_bound` on `ℝ` for
`Φ x = 1 / 4 + (1 / 32) * |x| ^ (2 : ℝ)` on `closedBall 0 1`. -/
theorem existsUnique_fixedPoint_real_power_witness :
    ∃! u : ℝ, u ∈ Metric.closedBall (0 : ℝ) 1 ∧ (1 / 4 : ℝ) + (1 / 32 : ℝ) * |u| ^ (2 : ℝ) = u := by
  refine existsUnique_fixedPoint_closedBall_of_power_bound
    (p := (2 : ℝ)) (A := 1 / 4) (B := 1 / 32) (R := 1)
    (by norm_num) (by norm_num) zero_lt_one ?_ ?_ (by norm_num) (by norm_num) (by norm_num)
  · intro u _
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    rfl
  · intro u _ v _
    rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
    have hsub : ((1 / 4 : ℝ) + (1 / 32 : ℝ) * |u| ^ (2 : ℝ)) -
        ((1 / 4 : ℝ) + (1 / 32 : ℝ) * |v| ^ (2 : ℝ)) =
        (1 / 32 : ℝ) * (|u| ^ (2 : ℝ) - |v| ^ (2 : ℝ)) := by ring
    rw [hsub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 32)]
    have hlip := Real.abs_abs_rpow_sub_abs_rpow_le (p := (2 : ℝ)) (a := u) (b := v) (by norm_num)
    have hmul := mul_le_mul_of_nonneg_left hlip (by norm_num : (0 : ℝ) ≤ 1 / 32)
    linarith
