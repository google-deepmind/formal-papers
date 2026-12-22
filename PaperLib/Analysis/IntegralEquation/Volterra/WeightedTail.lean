module

public import PaperLib.Analysis.IntegralEquation.Volterra.Resolvent
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Exponentially Weighted Spaces and Tail-Contraction Continuation for Scalar Volterra Equations

This module develops half-line continuation and exponential-growth theory for scalar linear
Volterra integral equations of the second kind
$$u(t) + \int_a^t K(t, v)\,u(v)\,dv = g(t) \qquad (t \in [a, \infty)):$$
* `MeasureTheory.IsExpWeightedOn`: the class of functions continuous on $[V, \infty)$ with finite
  exponentially weighted supremum norm $\sup_{u \ge V} e^{-\kappa(u - V)} |h(u)| < \infty$, with
  vector-space closure, rate monotonicity, and isometric bridge (`toExpWeightedBCF`,
  `fromExpWeightedBCF`) to `BoundedContinuousFunction (Set.Ici V) ℝ`.
* `MeasureTheory.IsScalarVolterraSolOn`: continuous scalar second-kind Volterra solutions, bridged
  on compact intervals $[a, b]$ to `MeasureTheory.IsVolterraSecondKindSolutionOn` for
  $(t, v) \mapsto (-K(t, v))\,\mathrm{id}_{\mathbb{R}}$, yielding compact-interval solvability and
  unconditional half-line uniqueness without growth hypotheses.
* `MeasureTheory.exists_isScalarVolterraSolOn_tail_of_contraction`: Banach contraction solvability
  on $[V, \infty)$ under the weighted $L^1$ tail bound
  $\int_V^u e^{-\kappa(u - v)} |K(u, v)|\,dv \le \theta < 1$.
* `MeasureTheory.exists_unique_isScalarVolterraSolOn_Ici_of_tail_contraction`,
  `MeasureTheory.exists_unique_isScalarVolterraSolOn_Ici_of_tail_contraction'`, and
  `MeasureTheory.exists_unique_isScalarVolterraSolOn_Ici_of_expWeightedOn`: compact--tail
  continuation from $[a, V]$ to $[a, \infty)$ with explicit tail and global exponential bounds.
* Constant-kernel positive and negative witnesses (`K = -1`, `g = 1`, `u = Real.exp`).

## Main declarations

* `MeasureTheory.IsExpWeightedOn`, `MeasureTheory.isExpWeightedOn_iff`,
  `MeasureTheory.IsExpWeightedOn.continuousOn`, `MeasureTheory.IsExpWeightedOn.add`,
  `MeasureTheory.IsExpWeightedOn.sub`, `MeasureTheory.IsExpWeightedOn.neg`,
  `MeasureTheory.IsExpWeightedOn.const_mul`, `MeasureTheory.IsExpWeightedOn.zero`,
  `MeasureTheory.IsExpWeightedOn.mono_rate`, `MeasureTheory.toExpWeightedBCF`,
  `MeasureTheory.fromExpWeightedBCF`, `MeasureTheory.isExpWeightedOn_fromExpWeightedBCF`,
  `MeasureTheory.toExpWeightedBCF_fromExpWeightedBCF`,
  `MeasureTheory.fromExpWeightedBCF_toExpWeightedBCF`.
* `MeasureTheory.IsScalarVolterraSolOn`, `MeasureTheory.isScalarVolterraSolOn_iff`,
  `MeasureTheory.exists_isScalarVolterraSolOn_Icc`, `MeasureTheory.IsScalarVolterraSolOn.eqOn_Icc`,
  `MeasureTheory.IsScalarVolterraSolOn.eqOn_Ici`,
  `MeasureTheory.IsScalarVolterraSolOn.eq_zero_of_zero_Ici`.
* `MeasureTheory.exists_isScalarVolterraSolOn_tail_of_contraction`.
* `MeasureTheory.exists_unique_isScalarVolterraSolOn_Ici_of_tail_contraction`,
  `MeasureTheory.exists_unique_isScalarVolterraSolOn_Ici_of_tail_contraction'`,
  `MeasureTheory.exists_unique_isScalarVolterraSolOn_Ici_of_expWeightedOn`.
* `MeasureTheory.isScalarVolterraSolOn_neg_one_exp`, `MeasureTheory.isExpWeightedOn_exp`,
  `MeasureTheory.tail_contraction_neg_one_witness`, `MeasureTheory.not_isExpWeightedOn_half_exp`,
  `MeasureTheory.not_isScalarVolterraSolOn_zero_one`.
-/

@[expose] public section

open Set Filter intervalIntegral
open scoped NNReal Topology

namespace MeasureTheory

/-! ### 1. Exponentially Weighted Spaces on `[V, ∞)` -/

section ExpWeighted

/-- A function `h : ℝ → ℝ` is exponentially `κ`-weighted on `[V, ∞)` if it is continuous on
`[V, ∞)` and `u ↦ Real.exp (-κ * (u - V)) * |h u|` is bounded on `[V, ∞)`. -/
def IsExpWeightedOn (κ V : ℝ) (h : ℝ → ℝ) : Prop :=
  ContinuousOn h (Ici V) ∧ ∃ M : ℝ, 0 ≤ M ∧ ∀ u ∈ Ici V, Real.exp (-κ * (u - V)) * |h u| ≤ M

@[simp, grind =]
theorem isExpWeightedOn_iff {κ V : ℝ} {h : ℝ → ℝ} :
    IsExpWeightedOn κ V h ↔
      ContinuousOn h (Ici V) ∧
        ∃ M : ℝ, 0 ≤ M ∧ ∀ u ∈ Ici V, Real.exp (-κ * (u - V)) * |h u| ≤ M :=
  Iff.rfl

/-- Continuity on `[V, ∞)` extracted from `MeasureTheory.IsExpWeightedOn`. -/
theorem IsExpWeightedOn.continuousOn {κ V : ℝ} {h : ℝ → ℝ} (hh : IsExpWeightedOn κ V h) :
    ContinuousOn h (Ici V) :=
  hh.1

/-- The zero function belongs to `MeasureTheory.IsExpWeightedOn κ V`. -/
theorem IsExpWeightedOn.zero (κ V : ℝ) : IsExpWeightedOn κ V 0 :=
  ⟨continuousOn_const, 0, le_rfl, fun _ _ ↦ by simp⟩

/-- Sum of two functions in `MeasureTheory.IsExpWeightedOn κ V`. -/
theorem IsExpWeightedOn.add {κ V : ℝ} {h₁ h₂ : ℝ → ℝ}
    (hh₁ : IsExpWeightedOn κ V h₁) (hh₂ : IsExpWeightedOn κ V h₂) :
    IsExpWeightedOn κ V (h₁ + h₂) := by
  refine ⟨hh₁.1.add hh₂.1, ?_⟩
  obtain ⟨M₁, hM₁, hb₁⟩ := hh₁.2
  obtain ⟨M₂, hM₂, hb₂⟩ := hh₂.2
  refine ⟨M₁ + M₂, add_nonneg hM₁ hM₂, fun u hu ↦ ?_⟩
  calc Real.exp (-κ * (u - V)) * |h₁ u + h₂ u|
      ≤ Real.exp (-κ * (u - V)) * (|h₁ u| + |h₂ u|) :=
        mul_le_mul_of_nonneg_left (abs_add_le _ _) (Real.exp_pos _).le
    _ = Real.exp (-κ * (u - V)) * |h₁ u| + Real.exp (-κ * (u - V)) * |h₂ u| := mul_add _ _ _
    _ ≤ M₁ + M₂ := add_le_add (hb₁ u hu) (hb₂ u hu)

/-- Negation preserves `MeasureTheory.IsExpWeightedOn κ V`. -/
theorem IsExpWeightedOn.neg {κ V : ℝ} {h : ℝ → ℝ} (hh : IsExpWeightedOn κ V h) :
    IsExpWeightedOn κ V (-h) := by
  refine ⟨hh.1.neg, ?_⟩
  obtain ⟨M, hM, hb⟩ := hh.2
  exact ⟨M, hM, fun u hu ↦ by simpa using hb u hu⟩

/-- Difference of two functions in `MeasureTheory.IsExpWeightedOn κ V`. -/
theorem IsExpWeightedOn.sub {κ V : ℝ} {h₁ h₂ : ℝ → ℝ}
    (hh₁ : IsExpWeightedOn κ V h₁) (hh₂ : IsExpWeightedOn κ V h₂) :
    IsExpWeightedOn κ V (h₁ - h₂) := by
  rw [sub_eq_add_neg]
  exact hh₁.add hh₂.neg

/-- Scalar multiplication preserves `MeasureTheory.IsExpWeightedOn κ V`. -/
theorem IsExpWeightedOn.const_mul {κ V : ℝ} (c : ℝ) {h : ℝ → ℝ} (hh : IsExpWeightedOn κ V h) :
    IsExpWeightedOn κ V (fun u ↦ c * h u) := by
  refine ⟨continuousOn_const.mul hh.1, ?_⟩
  obtain ⟨M, hM, hb⟩ := hh.2
  refine ⟨|c| * M, mul_nonneg (abs_nonneg c) hM, fun u hu ↦ ?_⟩
  calc Real.exp (-κ * (u - V)) * |c * h u|
      = |c| * (Real.exp (-κ * (u - V)) * |h u|) := by rw [abs_mul]; ring
    _ ≤ |c| * M := mul_le_mul_of_nonneg_left (hb u hu) (abs_nonneg c)

/-- Rate monotonicity for `MeasureTheory.IsExpWeightedOn`: increasing `κ` weakens the decay factor
`Real.exp (-κ * (u - V))` on `[V, ∞)`. -/
theorem IsExpWeightedOn.mono_rate {κ₁ κ₂ V : ℝ} (hκ : κ₁ ≤ κ₂) {h : ℝ → ℝ}
    (hh : IsExpWeightedOn κ₁ V h) : IsExpWeightedOn κ₂ V h := by
  refine ⟨hh.1, ?_⟩
  obtain ⟨M, hM, hb⟩ := hh.2
  refine ⟨M, hM, fun u hu ↦ ?_⟩
  have huV : 0 ≤ u - V := sub_nonneg.2 hu
  have hexp : Real.exp (-κ₂ * (u - V)) ≤ Real.exp (-κ₁ * (u - V)) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (neg_le_neg hκ) huV)
  exact (mul_le_mul_of_nonneg_right hexp (abs_nonneg _)).trans (hb u hu)

/-- Convert an exponentially `κ`-weighted function on `[V, ∞)` into a bounded continuous function
on `Set.Ici V`. -/
noncomputable def toExpWeightedBCF (κ V : ℝ) {h : ℝ → ℝ} (hh : IsExpWeightedOn κ V h) :
    BoundedContinuousFunction (Ici V) ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x : Ici V ↦ Real.exp (-κ * ((x : ℝ) - V)) * h x)
    (Continuous.mul (by fun_prop) (continuousOn_iff_continuous_domRestrict.1 hh.1))
    (Classical.choose hh.2)
    (fun x ↦ by
      simpa only [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)] using
        (Classical.choose_spec hh.2).2 x x.property)

@[simp, grind =]
theorem toExpWeightedBCF_apply (κ V : ℝ) {h : ℝ → ℝ} (hh : IsExpWeightedOn κ V h) (x : Ici V) :
    toExpWeightedBCF κ V hh x = Real.exp (-κ * ((x : ℝ) - V)) * h x := rfl

/-- Norm bound for `MeasureTheory.toExpWeightedBCF` from an explicit exponential weight bound. -/
theorem norm_toExpWeightedBCF_le {κ V M : ℝ} (hM : 0 ≤ M) {h : ℝ → ℝ} (hh : IsExpWeightedOn κ V h)
    (hb : ∀ u ∈ Ici V, Real.exp (-κ * (u - V)) * |h u| ≤ M) :
    ‖toExpWeightedBCF κ V hh‖ ≤ M := by
  refine (BoundedContinuousFunction.norm_le hM).2 fun x ↦ ?_
  simpa [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)] using hb x x.property

/-- Convert a bounded continuous function `φ` on `Set.Ici V` into an exponentially `κ`-weighted
function on `ℝ` (extended by `0` below `V`). -/
noncomputable def fromExpWeightedBCF (κ V : ℝ) (φ : BoundedContinuousFunction (Ici V) ℝ)
    (u : ℝ) : ℝ :=
  if hu : u ∈ Ici V then Real.exp (κ * (u - V)) * φ ⟨u, hu⟩ else 0

/-- Definitional equation for `MeasureTheory.fromExpWeightedBCF`. -/
theorem fromExpWeightedBCF_def (κ V : ℝ) (φ : BoundedContinuousFunction (Ici V) ℝ) :
    fromExpWeightedBCF κ V φ =
      fun u ↦ if hu : u ∈ Ici V then Real.exp (κ * (u - V)) * φ ⟨u, hu⟩ else 0 := rfl

@[simp, grind =]
theorem fromExpWeightedBCF_of_mem {κ V : ℝ} (φ : BoundedContinuousFunction (Ici V) ℝ)
    {u : ℝ} (hu : u ∈ Ici V) :
    fromExpWeightedBCF κ V φ u = Real.exp (κ * (u - V)) * φ ⟨u, hu⟩ := by
  simp [fromExpWeightedBCF, hu]

@[simp, grind =]
theorem fromExpWeightedBCF_of_notMem {κ V : ℝ} (φ : BoundedContinuousFunction (Ici V) ℝ)
    {u : ℝ} (hu : u ∉ Ici V) :
    fromExpWeightedBCF κ V φ u = 0 := by
  simp [fromExpWeightedBCF, hu]

/-- Every function induced by `MeasureTheory.fromExpWeightedBCF` is exponentially `κ`-weighted on
`[V, ∞)`. -/
theorem isExpWeightedOn_fromExpWeightedBCF (κ V : ℝ) (φ : BoundedContinuousFunction (Ici V) ℝ) :
    IsExpWeightedOn κ V (fromExpWeightedBCF κ V φ) := by
  refine ⟨continuousOn_iff_continuous_domRestrict.2 ?_, ‖φ‖, norm_nonneg _, fun u hu ↦ ?_⟩
  · have hfun : (Ici V).domRestrict (fromExpWeightedBCF κ V φ) =
        fun x : Ici V ↦ Real.exp (κ * ((x : ℝ) - V)) * φ x := by
      ext x
      exact fromExpWeightedBCF_of_mem φ x.property
    rw [hfun]
    exact Continuous.mul (by fun_prop) φ.continuous
  · rw [fromExpWeightedBCF_of_mem φ hu, abs_mul, abs_of_pos (Real.exp_pos _), ← mul_assoc,
      ← Real.exp_add, show -κ * (u - V) + κ * (u - V) = 0 by ring, Real.exp_zero, one_mul]
    exact φ.norm_coe_le_norm ⟨u, hu⟩

@[simp, grind =]
theorem toExpWeightedBCF_fromExpWeightedBCF (κ V : ℝ)
    (φ : BoundedContinuousFunction (Ici V) ℝ) :
    toExpWeightedBCF κ V (isExpWeightedOn_fromExpWeightedBCF κ V φ) = φ := by
  ext x
  rw [toExpWeightedBCF_apply, fromExpWeightedBCF_of_mem φ x.property, ← mul_assoc, ← Real.exp_add,
    show -κ * ((x : ℝ) - V) + κ * ((x : ℝ) - V) = 0 by ring, Real.exp_zero, one_mul]

/-- Round-trip recovery on `[V, ∞)` for `MeasureTheory.fromExpWeightedBCF` after
`MeasureTheory.toExpWeightedBCF`. -/
theorem fromExpWeightedBCF_toExpWeightedBCF (κ V : ℝ) {h : ℝ → ℝ} (hh : IsExpWeightedOn κ V h) :
    EqOn (fromExpWeightedBCF κ V (toExpWeightedBCF κ V hh)) h (Ici V) := by
  intro u hu
  rw [fromExpWeightedBCF_of_mem _ hu, toExpWeightedBCF_apply, ← mul_assoc, ← Real.exp_add,
    show κ * (u - V) + -κ * (u - V) = 0 by ring, Real.exp_zero, one_mul]

end ExpWeighted

/-! ### 2. Scalar Second-Kind Volterra Equations and Global Half-Line Uniqueness -/

section ScalarVolterra

private noncomputable def scalarVolterraKernel (K : ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ →L[ℝ] ℝ :=
  fun t v ↦ (-K t v) • ContinuousLinearMap.id ℝ ℝ

private lemma continuousOn_scalarVolterraKernel {K : ℝ → ℝ → ℝ} {s : Set ℝ}
    (hK : ContinuousOn K.uncurry (s ×ˢ s)) :
    ContinuousOn (scalarVolterraKernel K).uncurry (s ×ˢ s) :=
  hK.neg.smul continuousOn_const

/-- A function `u : ℝ → ℝ` is a continuous scalar Volterra solution on `s` with kernel `K`,
anchor `a`, and forcing `g` if `u` is continuous on `s` and
`u t + ∫ v in a..t, K t v * u v = g t` for all `t ∈ s`. -/
def IsScalarVolterraSolOn (K : ℝ → ℝ → ℝ) (a : ℝ) (s : Set ℝ) (g u : ℝ → ℝ) : Prop :=
  ContinuousOn u s ∧ ∀ t ∈ s, u t + ∫ v in a..t, K t v * u v = g t

@[simp, grind =]
theorem isScalarVolterraSolOn_iff {K : ℝ → ℝ → ℝ} {a : ℝ} {s : Set ℝ} {g u : ℝ → ℝ} :
    IsScalarVolterraSolOn K a s g u ↔
      ContinuousOn u s ∧ ∀ t ∈ s, u t + ∫ v in a..t, K t v * u v = g t :=
  Iff.rfl

/-- Continuity extracted from `MeasureTheory.IsScalarVolterraSolOn`. -/
theorem IsScalarVolterraSolOn.continuousOn {K : ℝ → ℝ → ℝ} {a : ℝ} {s : Set ℝ} {g u : ℝ → ℝ}
    (hu : IsScalarVolterraSolOn K a s g u) : ContinuousOn u s :=
  hu.1

/-- Restriction of a scalar Volterra solution to a subset `s' ⊆ s`. -/
theorem IsScalarVolterraSolOn.mono {K : ℝ → ℝ → ℝ} {a : ℝ} {s s' : Set ℝ} {g u : ℝ → ℝ}
    (hu : IsScalarVolterraSolOn K a s g u) (hs : s' ⊆ s) :
    IsScalarVolterraSolOn K a s' g u :=
  ⟨hu.1.mono hs, fun t ht ↦ hu.2 t (hs ht)⟩

/-- At the anchor `a ∈ s`, any scalar Volterra solution agrees with the forcing `g`. -/
theorem IsScalarVolterraSolOn.eq_at_left {K : ℝ → ℝ → ℝ} {a : ℝ} {s : Set ℝ} {g u : ℝ → ℝ}
    (hu : IsScalarVolterraSolOn K a s g u) (ha : a ∈ s) : u a = g a := by
  simpa using hu.2 a ha

private lemma isScalarVolterraSolOn_Icc_iff {K : ℝ → ℝ → ℝ} {a b : ℝ} {g u : ℝ → ℝ} :
    IsScalarVolterraSolOn K a (Icc a b) g u ↔
      IsVolterraSecondKindSolutionOn (scalarVolterraKernel K) a b g u := by
  rw [isScalarVolterraSolOn_iff, isVolterraSecondKindSolutionOn_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun t _ ↦ ?_
  have hv : volterraOp (scalarVolterraKernel K) a u t = -∫ v in a..t, K t v * u v := by
    rw [volterraOp_apply, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun v _ ↦ ?_
    simp [scalarVolterraKernel]
  rw [hv, sub_neg_eq_add]

/-- **Compact-interval existence and uniqueness** for scalar second-kind Volterra equations,
obtained by reducing to `MeasureTheory.exists_isVolterraSecondKindSolutionOn_and_eqOn`. -/
theorem exists_isScalarVolterraSolOn_Icc {K : ℝ → ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hK : ContinuousOn K.uncurry (Icc a b ×ˢ Icc a b))
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc a b)) :
    ∃ u : ℝ → ℝ, IsScalarVolterraSolOn K a (Icc a b) g u ∧
      ∀ v : ℝ → ℝ, IsScalarVolterraSolOn K a (Icc a b) g v → EqOn v u (Icc a b) := by
  obtain ⟨u, hu, huniq⟩ := exists_isVolterraSecondKindSolutionOn_and_eqOn hab
    (continuousOn_scalarVolterraKernel hK) hg
  exact ⟨u, isScalarVolterraSolOn_Icc_iff.2 hu,
    fun v hv ↦ huniq v (isScalarVolterraSolOn_Icc_iff.1 hv)⟩

/-- **Uniqueness on compact intervals** for scalar second-kind Volterra equations. -/
theorem IsScalarVolterraSolOn.eqOn_Icc {K : ℝ → ℝ → ℝ} {a b : ℝ}
    (hK : ContinuousOn K.uncurry (Icc a b ×ˢ Icc a b)) {g u₁ u₂ : ℝ → ℝ}
    (hu₁ : IsScalarVolterraSolOn K a (Icc a b) g u₁)
    (hu₂ : IsScalarVolterraSolOn K a (Icc a b) g u₂) :
    EqOn u₁ u₂ (Icc a b) :=
  (isScalarVolterraSolOn_Icc_iff.1 hu₁).eqOn (continuousOn_scalarVolterraKernel hK)
    (isScalarVolterraSolOn_Icc_iff.1 hu₂)

/-- **Unconditional half-line uniqueness** for scalar second-kind Volterra equations: any two
continuous solutions on `[a, ∞)` for a jointly continuous kernel agree on `[a, ∞)`, without any
exponential-growth assumption. -/
theorem IsScalarVolterraSolOn.eqOn_Ici {K : ℝ → ℝ → ℝ} {a : ℝ}
    (hK : ContinuousOn K.uncurry (Ici a ×ˢ Ici a)) {g u₁ u₂ : ℝ → ℝ}
    (hu₁ : IsScalarVolterraSolOn K a (Ici a) g u₁)
    (hu₂ : IsScalarVolterraSolOn K a (Ici a) g u₂) :
    EqOn u₁ u₂ (Ici a) := by
  intro t ht
  have hsub : Icc a t ⊆ Ici a := fun _ hx ↦ hx.1
  have hKt : ContinuousOn K.uncurry (Icc a t ×ˢ Icc a t) := hK.mono (Set.prod_mono hsub hsub)
  exact (hu₁.mono hsub).eqOn_Icc hKt (hu₂.mono hsub) ⟨ht, le_rfl⟩

/-- **Homogeneous half-line uniqueness**: if `g` vanishes on `[a, ∞)`, any continuous scalar
Volterra solution on `[a, ∞)` vanishes on `[a, ∞)`. -/
theorem IsScalarVolterraSolOn.eq_zero_of_zero_Ici {K : ℝ → ℝ → ℝ} {a : ℝ}
    (hK : ContinuousOn K.uncurry (Ici a ×ˢ Ici a)) {g u : ℝ → ℝ}
    (hu : IsScalarVolterraSolOn K a (Ici a) g u) (hg : ∀ t ∈ Ici a, g t = 0) :
    EqOn u 0 (Ici a) := by
  have hzero : IsScalarVolterraSolOn K a (Ici a) g 0 :=
    ⟨continuousOn_const, fun t ht ↦ by simp [hg t ht]⟩
  exact hu.eqOn_Ici hK hzero

end ScalarVolterra

/-! ### 3. Tail Contraction Solvability on `[V, ∞)` -/

section TailContraction

private lemma continuousOn_Ici_of_forall_Icc {F : ℝ → ℝ} {V : ℝ}
    (hF : ∀ b ≥ V, ContinuousOn F (Icc V b)) : ContinuousOn F (Ici V) := by
  intro u hu
  have hmem : Icc V (u + 1) ∈ 𝓝[Ici V] u :=
    Filter.mem_of_superset (inter_mem_nhdsWithin _ (Iio_mem_nhds (by linarith)))
      fun x hx ↦ ⟨hx.1, hx.2.le⟩
  exact (hF (u + 1) (by linarith [show V ≤ u from hu]) u ⟨hu, by linarith⟩).mono_of_mem_nhdsWithin
    hmem

private noncomputable def tailKernelCLM (K : ℝ → ℝ → ℝ) (κ : ℝ) : ℝ → ℝ → ℝ →L[ℝ] ℝ :=
  fun u v ↦ (Real.exp (-κ * (u - v)) * K u v) • ContinuousLinearMap.id ℝ ℝ

private noncomputable def tailExtension {V : ℝ} (φ : BoundedContinuousFunction (Ici V) ℝ)
    (v : ℝ) : ℝ :=
  φ ⟨max V v, le_max_left V v⟩

private lemma continuous_tailExtension {V : ℝ} (φ : BoundedContinuousFunction (Ici V) ℝ) :
    Continuous (tailExtension φ) :=
  φ.continuous.comp ((continuous_const.max continuous_id).subtype_mk _)

private lemma tailExtension_of_mem {V : ℝ} (φ : BoundedContinuousFunction (Ici V) ℝ)
    {v : ℝ} (hv : v ∈ Ici V) : tailExtension φ v = φ ⟨v, hv⟩ := by
  simp only [tailExtension, max_eq_right (show V ≤ v from hv)]

private lemma continuousOn_tailIntegral {K : ℝ → ℝ → ℝ} {V κ : ℝ}
    (hK : ContinuousOn K.uncurry (Ici V ×ˢ Ici V)) (φ : BoundedContinuousFunction (Ici V) ℝ) :
    ContinuousOn (fun u ↦ ∫ v in V..u, Real.exp (-κ * (u - v)) * K u v * tailExtension φ v)
      (Ici V) := by
  refine continuousOn_Ici_of_forall_Icc fun b hb ↦ ?_
  have hsub : Icc V b ⊆ Ici V := fun _ hx ↦ hx.1
  have hK' : ContinuousOn (tailKernelCLM K κ).uncurry (Icc V b ×ˢ Icc V b) := by
    have h1 : ContinuousOn (fun p : ℝ × ℝ ↦ Real.exp (-κ * (p.1 - p.2)) * K p.1 p.2)
        (Icc V b ×ˢ Icc V b) :=
      Continuous.continuousOn (by fun_prop) |>.mul (hK.mono (Set.prod_mono hsub hsub))
    exact h1.smul continuousOn_const
  have hcont := continuousOn_volterraOp hb hK' (continuous_tailExtension φ).continuousOn
  refine hcont.congr fun u _ ↦ ?_
  rw [volterraOp_apply]
  refine intervalIntegral.integral_congr fun v _ ↦ ?_
  simp [tailKernelCLM, mul_assoc]

/-- **Tail contraction solvability on `[V, ∞)`**: under the exponentially weighted $L^1$ tail
contraction `∫ v in V..u, Real.exp (-κ * (u - v)) * |K u v| ≤ θ` (`0 ≤ θ < 1`) and forcing bound
`Real.exp (-κ * (u - V)) * |f u| ≤ M` (`0 ≤ M`), the scalar Volterra equation on `[V, ∞)` admits a
unique continuous solution `h`, satisfying `Real.exp (-κ * (u - V)) * |h u| ≤ M / (1 - θ)`. -/
theorem exists_isScalarVolterraSolOn_tail_of_contraction {K : ℝ → ℝ → ℝ} {V κ θ M : ℝ}
    (hK : ContinuousOn K.uncurry (Ici V ×ˢ Ici V))
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hM0 : 0 ≤ M)
    (htail : ∀ u ∈ Ici V, ∫ v in V..u, Real.exp (-κ * (u - v)) * |K u v| ≤ θ)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Ici V))
    (hfM : ∀ u ∈ Ici V, Real.exp (-κ * (u - V)) * |f u| ≤ M) :
    ∃ h : ℝ → ℝ, IsScalarVolterraSolOn K V (Ici V) f h ∧
      (∀ u ∈ Ici V, Real.exp (-κ * (u - V)) * |h u| ≤ M / (1 - θ)) ∧
      (∀ h' : ℝ → ℝ, IsScalarVolterraSolOn K V (Ici V) f h' → EqOn h' h (Ici V)) := by
  have hint_weight : ∀ (u : ℝ) (hu : u ∈ Ici V) (φ : BoundedContinuousFunction (Ici V) ℝ),
      IntervalIntegrable (fun v ↦ Real.exp (-κ * (u - v)) * K u v * tailExtension φ v)
        volume V u := by
    intro u hu φ
    have hsub : uIcc V u ⊆ Ici V := fun x hx ↦ (uIcc_of_le hu ▸ hx).1
    have hKu : ContinuousOn (K u) (Ici V) :=
      hK.comp (continuousOn_const.prodMk continuousOn_id) fun v hv ↦ ⟨hu, hv⟩
    exact (((Continuous.continuousOn (by fun_prop)).mul hKu).mul
      (continuous_tailExtension φ).continuousOn).mono hsub |>.intervalIntegrable
  have hint_abs : ∀ (u : ℝ) (hu : u ∈ Ici V),
      IntervalIntegrable (fun v ↦ Real.exp (-κ * (u - v)) * |K u v|) volume V u := by
    intro u hu
    have hsub : uIcc V u ⊆ Ici V := fun x hx ↦ (uIcc_of_le hu ▸ hx).1
    have hKu : ContinuousOn (K u) (Ici V) :=
      hK.comp (continuousOn_const.prodMk continuousOn_id) fun v hv ↦ ⟨hu, hv⟩
    exact ((Continuous.continuousOn (by fun_prop)).mul hKu.abs).mono hsub |>.intervalIntegrable
  have hT_cont : ∀ φ : BoundedContinuousFunction (Ici V) ℝ,
      Continuous fun x : Ici V ↦ Real.exp (-κ * ((x : ℝ) - V)) * f x -
        ∫ v in V..(x : ℝ), Real.exp (-κ * ((x : ℝ) - v)) * K x v * tailExtension φ v := by
    intro φ
    have h1 : Continuous fun x : Ici V ↦ Real.exp (-κ * ((x : ℝ) - V)) * f x :=
      (by fun_prop : Continuous fun x : Ici V ↦ Real.exp (-κ * ((x : ℝ) - V))).mul
        (continuousOn_iff_continuous_domRestrict.1 hf)
    exact h1.sub (continuousOn_iff_continuous_domRestrict.1 (continuousOn_tailIntegral hK φ))
  let T : BoundedContinuousFunction (Ici V) ℝ → BoundedContinuousFunction (Ici V) ℝ := fun φ ↦
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun x : Ici V ↦ Real.exp (-κ * ((x : ℝ) - V)) * f x -
        ∫ v in V..(x : ℝ), Real.exp (-κ * ((x : ℝ) - v)) * K x v * tailExtension φ v)
      (hT_cont φ)
      (M + θ * ‖φ‖)
      (fun x ↦ by
        have hx : (x : ℝ) ∈ Ici V := x.property
        have hI :
            |∫ v in V..(x : ℝ),
                Real.exp (-κ * ((x : ℝ) - v)) * K x v * tailExtension φ v| ≤
              θ * ‖φ‖ := by
          calc |∫ v in V..(x : ℝ),
                  Real.exp (-κ * ((x : ℝ) - v)) * K x v * tailExtension φ v|
              ≤ ∫ v in V..(x : ℝ),
                  |Real.exp (-κ * ((x : ℝ) - v)) * K (x : ℝ) v * tailExtension φ v| := by
                have hle :
                    ‖∫ v in V..(x : ℝ),
                        Real.exp (-κ * ((x : ℝ) - v)) * K (x : ℝ) v * tailExtension φ v‖ ≤
                      ∫ v in V..(x : ℝ),
                        ‖Real.exp (-κ * ((x : ℝ) - v)) * K (x : ℝ) v * tailExtension φ v‖ :=
                  intervalIntegral.norm_integral_le_integral_norm hx
                simpa only [Real.norm_eq_abs] using hle
            _ ≤ ∫ v in V..(x : ℝ), (Real.exp (-κ * ((x : ℝ) - v)) * |K x v|) * ‖φ‖ := by
                refine intervalIntegral.integral_mono_on hx
                  (hint_weight x hx φ).abs ((hint_abs x hx).mul_const ‖φ‖) fun v _ ↦ ?_
                rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
                exact mul_le_mul_of_nonneg_left (φ.norm_coe_le_norm _)
                  (mul_nonneg (Real.exp_pos _).le (abs_nonneg _))
            _ = (∫ v in V..(x : ℝ), Real.exp (-κ * ((x : ℝ) - v)) * |K x v|) * ‖φ‖ :=
                intervalIntegral.integral_mul_const _ _
            _ ≤ θ * ‖φ‖ := mul_le_mul_of_nonneg_right (htail x hx) (norm_nonneg _)
        have h1 : |Real.exp (-κ * ((x : ℝ) - V)) * f x| ≤ M := by
          simpa only [abs_mul, abs_of_pos (Real.exp_pos _)] using hfM x hx
        rw [Real.norm_eq_abs]
        exact (abs_sub _ _).trans (add_le_add h1 hI))
  let θ₀ : ℝ≥0 := ⟨θ, hθ0⟩
  have hT_contr : ContractingWith θ₀ T := by
    refine ⟨NNReal.coe_lt_one.1 hθ1, LipschitzWith.of_dist_le_mul fun φ₁ φ₂ ↦ ?_⟩
    refine (BoundedContinuousFunction.dist_le (mul_nonneg hθ0 dist_nonneg)).2 fun x ↦ ?_
    have hx : (x : ℝ) ∈ Ici V := x.property
    have hdiff : (T φ₁) x - (T φ₂) x =
        -(∫ v in V..(x : ℝ),
            Real.exp (-κ * ((x : ℝ) - v)) * K x v *
              (tailExtension φ₁ v - tailExtension φ₂ v)) := by
      have hsub := intervalIntegral.integral_sub (hint_weight x hx φ₁) (hint_weight x hx φ₂)
      have hcongr :
          (∫ v in V..(x : ℝ),
            Real.exp (-κ * ((x : ℝ) - v)) * K x v * tailExtension φ₁ v -
              Real.exp (-κ * ((x : ℝ) - v)) * K x v * tailExtension φ₂ v) =
            ∫ v in V..(x : ℝ),
              Real.exp (-κ * ((x : ℝ) - v)) * K x v *
                (tailExtension φ₁ v - tailExtension φ₂ v) :=
        intervalIntegral.integral_congr fun v _ ↦ (mul_sub _ _ _).symm
      change (Real.exp (-κ * ((x : ℝ) - V)) * f x -
          ∫ v in V..(x : ℝ), Real.exp (-κ * ((x : ℝ) - v)) * K x v * tailExtension φ₁ v) -
        (Real.exp (-κ * ((x : ℝ) - V)) * f x -
          ∫ v in V..(x : ℝ), Real.exp (-κ * ((x : ℝ) - v)) * K x v * tailExtension φ₂ v) = _
      linarith [hsub, hcongr]
    rw [Real.dist_eq, hdiff, abs_neg]
    calc |∫ v in V..(x : ℝ),
            Real.exp (-κ * ((x : ℝ) - v)) * K x v * (tailExtension φ₁ v - tailExtension φ₂ v)|
        ≤ ∫ v in V..(x : ℝ),
            |Real.exp (-κ * ((x : ℝ) - v)) * K x v *
              (tailExtension φ₁ v - tailExtension φ₂ v)| := by
          have hle :
              ‖∫ v in V..(x : ℝ),
                  Real.exp (-κ * ((x : ℝ) - v)) * K (x : ℝ) v *
                    (tailExtension φ₁ v - tailExtension φ₂ v)‖ ≤
                ∫ v in V..(x : ℝ),
                  ‖Real.exp (-κ * ((x : ℝ) - v)) * K (x : ℝ) v *
                    (tailExtension φ₁ v - tailExtension φ₂ v)‖ :=
            intervalIntegral.norm_integral_le_integral_norm hx
          simpa only [Real.norm_eq_abs] using hle
      _ ≤ ∫ v in V..(x : ℝ), (Real.exp (-κ * ((x : ℝ) - v)) * |K x v|) * dist φ₁ φ₂ := by
          have hint_diff : IntervalIntegrable
              (fun v ↦ |Real.exp (-κ * ((x : ℝ) - v)) * K x v *
                (tailExtension φ₁ v - tailExtension φ₂ v)|) volume V x :=
            (((hint_weight x hx φ₁).sub (hint_weight x hx φ₂)).congr_ae
              (ae_of_all _ fun v ↦ (mul_sub _ _ _).symm)).abs
          refine intervalIntegral.integral_mono_on hx hint_diff ((hint_abs x hx).mul_const _)
            fun v _ ↦ ?_
          rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (Real.exp_pos _).le (abs_nonneg _))
          dsimp only [tailExtension]
          simpa only [Real.dist_eq] using
            BoundedContinuousFunction.dist_coe_le_dist (f := φ₁) (g := φ₂)
              ⟨max V v, le_max_left V v⟩
      _ = (∫ v in V..(x : ℝ), Real.exp (-κ * ((x : ℝ) - v)) * |K x v|) * dist φ₁ φ₂ :=
          intervalIntegral.integral_mul_const _ _
      _ ≤ θ₀ * dist φ₁ φ₂ := mul_le_mul_of_nonneg_right (htail x hx) dist_nonneg
  let _ : Nonempty (Ici V) := ⟨⟨V, le_rfl⟩⟩
  let φs := hT_contr.fixedPoint T
  let h := fromExpWeightedBCF κ V φs
  have hT0 : ‖T 0‖ ≤ M := by
    refine (BoundedContinuousFunction.norm_le hM0).2 fun x ↦ ?_
    have h0 : ∀ v : ℝ, tailExtension (0 : BoundedContinuousFunction (Ici V) ℝ) v = 0 := fun _ ↦ rfl
    simp only [T, BoundedContinuousFunction.coe_ofNormedAddCommGroup, h0, mul_zero,
      intervalIntegral.integral_zero, sub_zero, Real.norm_eq_abs, abs_mul,
      abs_of_pos (Real.exp_pos _)]
    exact hfM x x.property
  have hφ_norm : ‖φs‖ ≤ M / (1 - θ) := by
    have hle := hT_contr.dist_fixedPoint_le 0
    rw [dist_zero_left] at hle
    exact hle.trans
      (div_le_div_of_nonneg_right (by simpa [dist_zero_left] using hT0) (sub_pos.2 hθ1).le)
  have hsol : IsScalarVolterraSolOn K V (Ici V) f h := by
    refine ⟨(isExpWeightedOn_fromExpWeightedBCF κ V φs).continuousOn, fun u hu ↦ ?_⟩
    have hfp : Real.exp (-κ * (u - V)) * f u -
        ∫ v in V..u, Real.exp (-κ * (u - v)) * K u v * tailExtension φs v = φs ⟨u, hu⟩ := by
      have hfp_u := congrFun (congrArg DFunLike.coe hT_contr.fixedPoint_isFixedPt) ⟨u, hu⟩
      change Real.exp (-κ * (u - V)) * f u -
        ∫ v in V..u, Real.exp (-κ * (u - v)) * K u v * tailExtension φs v = φs ⟨u, hu⟩ at hfp_u
      exact hfp_u
    have hcongr :
        (∫ v in V..u, Real.exp (κ * (u - V)) *
            (Real.exp (-κ * (u - v)) * K u v * tailExtension φs v)) =
          ∫ v in V..u, K u v * h v := by
      refine intervalIntegral.integral_congr fun v hv ↦ ?_
      have hv_mem : v ∈ Ici V := (uIcc_of_le hu ▸ hv).1
      dsimp only [h]
      rw [tailExtension_of_mem φs hv_mem, fromExpWeightedBCF_of_mem φs hv_mem]
      calc Real.exp (κ * (u - V)) * (Real.exp (-κ * (u - v)) * K u v * φs ⟨v, hv_mem⟩)
          = K u v * ((Real.exp (κ * (u - V)) * Real.exp (-κ * (u - v))) * φs ⟨v, hv_mem⟩) := by
            ring
        _ = K u v * (Real.exp (κ * (v - V)) * φs ⟨v, hv_mem⟩) := by
            rw [← Real.exp_add, show κ * (u - V) + -κ * (u - v) = κ * (v - V) by ring]
    have hmul := congrArg (fun z ↦ Real.exp (κ * (u - V)) * z) hfp
    rw [mul_sub, ← mul_assoc, ← Real.exp_add, show κ * (u - V) + -κ * (u - V) = 0 by ring,
      Real.exp_zero, one_mul, ← intervalIntegral.integral_const_mul, hcongr] at hmul
    dsimp only [h] at hmul ⊢
    rw [← fromExpWeightedBCF_of_mem φs hu] at hmul
    linarith [hmul]
  refine ⟨h, hsol, fun u hu ↦ ?_, fun h' hh' ↦ hh'.eqOn_Ici hK hsol⟩
  dsimp only [h]
  rw [fromExpWeightedBCF_of_mem φs hu, abs_mul, abs_of_pos (Real.exp_pos _), ← mul_assoc,
    ← Real.exp_add, show -κ * (u - V) + κ * (u - V) = 0 by ring, Real.exp_zero, one_mul]
  exact (φs.norm_coe_le_norm ⟨u, hu⟩).trans hφ_norm

end TailContraction

/-! ### 4. Compact–Tail Continuation Theorem -/

section Continuation

private lemma continuousOn_fixedIntegral_Ici {K : ℝ → ℝ → ℝ} {a V : ℝ} (haV : a ≤ V)
    (hK : ContinuousOn K.uncurry (Ici a ×ˢ Ici a))
    {u₀ : ℝ → ℝ} (hu₀ : ContinuousOn u₀ (Icc a V)) :
    ContinuousOn (fun u ↦ ∫ v in a..V, K u v * u₀ v) (Ici V) := by
  let proj := Set.projIcc a V haV
  have hmapK : Continuous (fun p : (Ici V) × ℝ ↦ ((p.1 : ℝ), (proj p.2 : ℝ))) := by fun_prop
  have hmapu : Continuous (fun p : (Ici V) × ℝ ↦ (proj p.2 : ℝ)) := by fun_prop
  have hK_proj : Continuous (fun p : (Ici V) × ℝ ↦ K (p.1 : ℝ) (proj p.2)) :=
    hK.comp_continuous hmapK fun p ↦ ⟨haV.trans p.1.property, (proj p.2).property.1⟩
  have hu₀_proj : Continuous (fun p : (Ici V) × ℝ ↦ u₀ (proj p.2)) :=
    hu₀.comp_continuous hmapu fun p ↦ (proj p.2).property
  have hprim : Continuous (fun x : Ici V ↦ ∫ v in a..V, K (x : ℝ) (proj v) * u₀ (proj v)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (hK_proj.mul hu₀_proj) a V
  refine continuousOn_iff_continuous_domRestrict.2 (hprim.congr fun x ↦ ?_)
  refine intervalIntegral.integral_congr fun v hv ↦ ?_
  rw [uIcc_of_le haV] at hv
  simp [proj, Set.projIcc_of_mem haV hv]

/-- **Compact–Tail Continuation Theorem**: given a compact-interval scalar Volterra solution `u₀`
on `[a, V]` whose induced tail forcing `g u - ∫ v in a..V, K u v * u₀ v` satisfies an
exponentially `κ`-weighted bound `M` on `[V, ∞)` together with the tail contraction condition
`∫ v in V..u, Real.exp (-κ * (u - v)) * |K u v| ≤ θ < 1`, there exists a unique continuous scalar
Volterra solution `u` on `[a, ∞)`. Moreover, `u` is exponentially `κ`-weighted on `[V, ∞)` with
explicit bound `|u t| ≤ (M / (1 - θ)) * Real.exp (κ * (t - V))` and satisfies
`|u t| ≤ C * Real.exp (κ * t)` globally on `[a, ∞)` for some `C > 0`. -/
theorem exists_unique_isScalarVolterraSolOn_Ici_of_tail_contraction {K : ℝ → ℝ → ℝ}
    {a V κ θ M : ℝ} (haV : a ≤ V) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hM0 : 0 ≤ M)
    (hK : ContinuousOn K.uncurry (Ici a ×ˢ Ici a))
    {g : ℝ → ℝ} (hg : ContinuousOn g (Ici a))
    {u₀ : ℝ → ℝ} (hu₀ : IsScalarVolterraSolOn K a (Icc a V) g u₀)
    (htail : ∀ u ∈ Ici V, ∫ v in V..u, Real.exp (-κ * (u - v)) * |K u v| ≤ θ)
    (hforce : ∀ u ∈ Ici V, Real.exp (-κ * (u - V)) * |g u - ∫ v in a..V, K u v * u₀ v| ≤ M) :
    ∃ u : ℝ → ℝ, IsScalarVolterraSolOn K a (Ici a) g u ∧
      (∀ v : ℝ → ℝ, IsScalarVolterraSolOn K a (Ici a) g v → EqOn v u (Ici a)) ∧
      IsExpWeightedOn κ V u ∧
      (∀ t ∈ Ici V, |u t| ≤ (M / (1 - θ)) * Real.exp (κ * (t - V))) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ici a, |u t| ≤ C * Real.exp (κ * t)) := by
  let f : ℝ → ℝ := fun u ↦ g u - ∫ v in a..V, K u v * u₀ v
  have hf_cont : ContinuousOn f (Ici V) :=
    (hg.mono (Ici_subset_Ici.2 haV)).sub (continuousOn_fixedIntegral_Ici haV hK hu₀.1)
  have hK_tail : ContinuousOn K.uncurry (Ici V ×ˢ Ici V) :=
    hK.mono (Set.prod_mono (Ici_subset_Ici.2 haV) (Ici_subset_Ici.2 haV))
  obtain ⟨h, hh_sol, hh_bound, _⟩ :=
    exists_isScalarVolterraSolOn_tail_of_contraction hK_tail hθ0 hθ1 hM0 htail hf_cont hforce
  let u : ℝ → ℝ := fun t ↦ if t ≤ V then u₀ t else h t
  have hV_eq : u₀ V = h V := by
    have h1 := hu₀.2 V ⟨haV, le_rfl⟩
    have h2 := hh_sol.2 V le_rfl
    simp only [intervalIntegral.integral_same, add_zero] at h2
    linarith [h1, h2]
  have hu_Icc : EqOn u u₀ (Icc a V) := fun t ht ↦ by simp [u, ht.2]
  have hu_Ici : EqOn u h (Ici V) := fun t ht ↦ by
    by_cases hle : t ≤ V
    · simp [u, le_antisymm hle ht, hV_eq]
    · simp [u, hle]
  have hu_cont : ContinuousOn u (Ici a) := by
    have hunion : Ici a = Icc a V ∪ Ici V := by
      ext t
      refine ⟨fun ht ↦ ?_, fun ht ↦ ht.elim (fun h ↦ h.1) (fun h ↦ haV.trans h)⟩
      by_cases hle : t ≤ V
      · exact Or.inl ⟨ht, hle⟩
      · exact Or.inr (le_of_not_ge hle)
    rw [hunion]
    exact (hu₀.1.congr hu_Icc).union_of_isClosed (hh_sol.1.congr hu_Ici) isClosed_Icc isClosed_Ici
  have hu_sol : IsScalarVolterraSolOn K a (Ici a) g u := by
    refine ⟨hu_cont, fun t ht ↦ ?_⟩
    by_cases hle : t ≤ V
    · have ht_Icc : t ∈ Icc a V := ⟨ht, hle⟩
      have hcongr : (∫ v in a..t, K t v * u v) = ∫ v in a..t, K t v * u₀ v :=
        intervalIntegral.integral_congr fun v hv ↦ by
          rw [hu_Icc ⟨(uIcc_of_le ht ▸ hv).1, (uIcc_of_le ht ▸ hv).2.trans hle⟩]
      rw [hu_Icc ht_Icc, hcongr, hu₀.2 t ht_Icc]
    · have ht_Ici : t ∈ Ici V := le_of_not_ge hle
      have hKt : ContinuousOn (K t) (Ici a) :=
        hK.comp (continuousOn_const.prodMk continuousOn_id) fun v hv ↦ ⟨ht, hv⟩
      have hint1 : IntervalIntegrable (fun v ↦ K t v * u v) volume a V :=
        ((hKt.mul hu_cont).mono fun _ hx ↦ (uIcc_of_le haV ▸ hx).1).intervalIntegrable
      have hint2 : IntervalIntegrable (fun v ↦ K t v * u v) volume V t :=
        ((hKt.mul hu_cont).mono fun _ hx ↦ haV.trans (uIcc_of_le ht_Ici ▸ hx).1).intervalIntegrable
      have hcongr1 : (∫ v in a..V, K t v * u v) = ∫ v in a..V, K t v * u₀ v :=
        intervalIntegral.integral_congr fun v hv ↦ by rw [hu_Icc (uIcc_of_le haV ▸ hv)]
      have hcongr2 : (∫ v in V..t, K t v * u v) = ∫ v in V..t, K t v * h v :=
        intervalIntegral.integral_congr fun v hv ↦ by rw [hu_Ici (uIcc_of_le ht_Ici ▸ hv).1]
      rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, hcongr1, hcongr2,
        hu_Ici ht_Ici]
      have htail_eq := hh_sol.2 t ht_Ici
      dsimp only [f] at htail_eq
      linarith [htail_eq]
  have hu_exp : IsExpWeightedOn κ V u :=
    ⟨hu_cont.mono (Ici_subset_Ici.2 haV), M / (1 - θ), div_nonneg hM0 (sub_pos.2 hθ1).le,
      fun t ht ↦ by simpa [hu_Ici ht] using hh_bound t ht⟩
  have hu_tail_bd : ∀ t ∈ Ici V, |u t| ≤ (M / (1 - θ)) * Real.exp (κ * (t - V)) := by
    intro t ht
    have h1 := hh_bound t ht
    rw [← hu_Ici ht] at h1
    have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (κ * (t - V))).le
    rwa [← mul_assoc, ← Real.exp_add, show κ * (t - V) + -κ * (t - V) = 0 by ring,
      Real.exp_zero, one_mul, mul_comm (Real.exp _)] at hmul
  have hu_global : ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ici a, |u t| ≤ C * Real.exp (κ * t) := by
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((hu_cont.mono Icc_subset_Ici_self).abs.mul
        ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-κ * t)).continuousOn))
    let C := max (max B ((M / (1 - θ)) * Real.exp (-κ * V))) 1
    refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun t ht ↦ ?_⟩
    by_cases hle : t ≤ V
    · have hBt : |u t| * Real.exp (-κ * t) ≤ B := by
        simpa [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)] using hB t ⟨ht, hle⟩
      have hBtC : |u t| * Real.exp (-κ * t) ≤ C :=
        hBt.trans ((le_max_left _ _).trans (le_max_left _ _))
      have hmul := mul_le_mul_of_nonneg_right hBtC (Real.exp_pos (κ * t)).le
      rwa [mul_assoc, ← Real.exp_add, show -κ * t + κ * t = 0 by ring, Real.exp_zero,
        mul_one] at hmul
    · have ht_Ici : t ∈ Ici V := le_of_not_ge hle
      calc |u t| ≤ (M / (1 - θ)) * Real.exp (κ * (t - V)) := hu_tail_bd t ht_Ici
        _ = ((M / (1 - θ)) * Real.exp (-κ * V)) * Real.exp (κ * t) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        _ ≤ C * Real.exp (κ * t) :=
          mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _))
            (Real.exp_pos _).le
  exact ⟨u, hu_sol, fun v hv ↦ hv.eqOn_Ici hK hu_sol, hu_exp, hu_tail_bd, hu_global⟩

/-- Convenience version of
`MeasureTheory.exists_unique_isScalarVolterraSolOn_Ici_of_tail_contraction` that constructs the
compact-interval solution `u₀` on `[a, V]` internally. -/
theorem exists_unique_isScalarVolterraSolOn_Ici_of_tail_contraction' {K : ℝ → ℝ → ℝ}
    {a V κ θ : ℝ} (haV : a ≤ V) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hK : ContinuousOn K.uncurry (Ici a ×ˢ Ici a))
    {g : ℝ → ℝ} (hg : ContinuousOn g (Ici a))
    (htail : ∀ u ∈ Ici V, ∫ v in V..u, Real.exp (-κ * (u - v)) * |K u v| ≤ θ)
    (hforce : ∀ u₀ : ℝ → ℝ, IsScalarVolterraSolOn K a (Icc a V) g u₀ →
      ∃ M : ℝ, 0 ≤ M ∧ ∀ u ∈ Ici V,
        Real.exp (-κ * (u - V)) * |g u - ∫ v in a..V, K u v * u₀ v| ≤ M) :
    ∃ u : ℝ → ℝ, IsScalarVolterraSolOn K a (Ici a) g u ∧
      (∀ v : ℝ → ℝ, IsScalarVolterraSolOn K a (Ici a) g v → EqOn v u (Ici a)) ∧
      IsExpWeightedOn κ V u ∧
      (∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ici a, |u t| ≤ C * Real.exp (κ * t)) := by
  have hsub : Icc a V ⊆ Ici a := Icc_subset_Ici_self
  obtain ⟨u₀, hu₀, _⟩ := exists_isScalarVolterraSolOn_Icc haV
    (hK.mono (Set.prod_mono hsub hsub)) (hg.mono hsub)
  obtain ⟨M, hM0, hM⟩ := hforce u₀ hu₀
  obtain ⟨u, h1, h2, h3, _, h4⟩ :=
    exists_unique_isScalarVolterraSolOn_Ici_of_tail_contraction haV hθ0 hθ1 hM0 hK hg hu₀ htail hM
  exact ⟨u, h1, h2, h3, h4⟩

/-- **Global exponential-type corollary**: if `g` is exponentially `κ`-weighted on `[V, ∞)`,
the tail kernel satisfies `∫ v in V..u, Real.exp (-κ * (u - v)) * |K u v| ≤ θ < 1`, and the
compact history satisfies `∫ v in a..V, Real.exp (-κ * (u - V)) * |K u v| ≤ M_K` for all
`u ∈ [V, ∞)`, then the unique continuous scalar Volterra solution on `[a, ∞)` is exponentially
`κ`-weighted on `[V, ∞)` and grows at most like `C * Real.exp (κ * t)` on `[a, ∞)`. -/
theorem exists_unique_isScalarVolterraSolOn_Ici_of_expWeightedOn {K : ℝ → ℝ → ℝ}
    {a V κ θ M_K : ℝ} (haV : a ≤ V) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hK : ContinuousOn K.uncurry (Ici a ×ˢ Ici a))
    {g : ℝ → ℝ} (hg : ContinuousOn g (Ici a)) (hg_exp : IsExpWeightedOn κ V g)
    (htail : ∀ u ∈ Ici V, ∫ v in V..u, Real.exp (-κ * (u - v)) * |K u v| ≤ θ)
    (hhist : ∀ u ∈ Ici V, ∫ v in a..V, Real.exp (-κ * (u - V)) * |K u v| ≤ M_K) :
    ∃ u : ℝ → ℝ, IsScalarVolterraSolOn K a (Ici a) g u ∧
      (∀ v : ℝ → ℝ, IsScalarVolterraSolOn K a (Ici a) g v → EqOn v u (Ici a)) ∧
      IsExpWeightedOn κ V u ∧
      (∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ici a, |u t| ≤ C * Real.exp (κ * t)) := by
  have hMK0 : 0 ≤ M_K := by
    have hnn : 0 ≤ ∫ v in a..V, Real.exp (-κ * (V - V)) * |K V v| :=
      intervalIntegral.integral_nonneg haV fun v _ ↦ mul_nonneg (Real.exp_pos _).le (abs_nonneg _)
    exact hnn.trans (hhist V le_rfl)
  refine exists_unique_isScalarVolterraSolOn_Ici_of_tail_contraction' haV hθ0 hθ1 hK hg htail
    fun u₀ hu₀ ↦ ?_
  obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hu₀.1
  have hC₀0 : 0 ≤ C₀ := (norm_nonneg (u₀ a)).trans (hC₀ a ⟨le_rfl, haV⟩)
  obtain ⟨M_g, hM_g0, hM_g⟩ := hg_exp.2
  refine ⟨M_g + C₀ * M_K, add_nonneg hM_g0 (mul_nonneg hC₀0 hMK0), fun u hu ↦ ?_⟩
  have hKu : ContinuousOn (K u) (Icc a V) :=
    hK.comp (continuousOn_const.prodMk continuousOn_id) fun v hv ↦ ⟨haV.trans hu, hv.1⟩
  have hint_abs : IntervalIntegrable (fun v ↦ Real.exp (-κ * (u - V)) * |K u v|) volume a V :=
    (uIcc_of_le haV ▸ (continuousOn_const.mul hKu.abs)).intervalIntegrable
  have hint_prod :
      IntervalIntegrable (fun v ↦ Real.exp (-κ * (u - V)) * |K u v * u₀ v|) volume a V :=
    (uIcc_of_le haV ▸ (continuousOn_const.mul (hKu.mul hu₀.1).abs)).intervalIntegrable
  have hI : Real.exp (-κ * (u - V)) * |∫ v in a..V, K u v * u₀ v| ≤ C₀ * M_K := by
    calc Real.exp (-κ * (u - V)) * |∫ v in a..V, K u v * u₀ v|
        ≤ Real.exp (-κ * (u - V)) * ∫ v in a..V, |K u v * u₀ v| := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          have hle : ‖∫ v in a..V, K u v * u₀ v‖ ≤ ∫ v in a..V, ‖K u v * u₀ v‖ :=
            intervalIntegral.norm_integral_le_integral_norm haV
          simpa only [Real.norm_eq_abs] using hle
      _ = ∫ v in a..V, Real.exp (-κ * (u - V)) * |K u v * u₀ v| :=
          (intervalIntegral.integral_const_mul _ _).symm
      _ ≤ ∫ v in a..V, (Real.exp (-κ * (u - V)) * |K u v|) * C₀ := by
          refine intervalIntegral.integral_mono_on haV hint_prod (hint_abs.mul_const C₀)
            fun v hv ↦ ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using hC₀ v hv)
              (abs_nonneg _)) (Real.exp_pos _).le |>.trans_eq (by ring)
      _ = (∫ v in a..V, Real.exp (-κ * (u - V)) * |K u v|) * C₀ :=
          intervalIntegral.integral_mul_const _ _
      _ ≤ M_K * C₀ := mul_le_mul_of_nonneg_right (hhist u hu) hC₀0
      _ = C₀ * M_K := mul_comm _ _
  calc Real.exp (-κ * (u - V)) * |g u - ∫ v in a..V, K u v * u₀ v|
      ≤ Real.exp (-κ * (u - V)) * (|g u| + |∫ v in a..V, K u v * u₀ v|) :=
        mul_le_mul_of_nonneg_left (abs_sub _ _) (Real.exp_pos _).le
    _ = Real.exp (-κ * (u - V)) * |g u| + Real.exp (-κ * (u - V)) * |∫ v in a..V, K u v * u₀ v| :=
        mul_add _ _ _
    _ ≤ M_g + C₀ * M_K := add_le_add (hM_g u hu) hI

end Continuation

/-! ### 5. Non-Vacuity Positive and Negative Witnesses -/

section Witnesses

/-- **Positive solution witness**: `Real.exp` solves the constant-kernel scalar Volterra equation
`u t + ∫ v in 0..t, (-1) * u v = 1` on `[0, ∞)`. -/
theorem isScalarVolterraSolOn_neg_one_exp :
    IsScalarVolterraSolOn (fun _ _ : ℝ ↦ -1) 0 (Ici 0) (fun _ ↦ 1) Real.exp := by
  refine ⟨Real.continuous_exp.continuousOn, fun t _ ↦ ?_⟩
  simp only [neg_one_mul, intervalIntegral.integral_neg, integral_exp, Real.exp_zero]
  ring

/-- **Positive weighted-space witness**: `Real.exp` belongs to
`MeasureTheory.IsExpWeightedOn 2 0`. -/
theorem isExpWeightedOn_exp : IsExpWeightedOn 2 0 Real.exp := by
  refine ⟨Real.continuous_exp.continuousOn, 1, zero_le_one, fun u hu ↦ ?_⟩
  rw [sub_zero, abs_of_pos (Real.exp_pos u), ← Real.exp_add,
    show -(2 : ℝ) * u + u = -u by ring]
  exact Real.exp_le_one_iff.2 (neg_nonpos.2 hu)

/-- **Positive continuation witness**: for `K _ _ = -1`, `g _ = 1`, `a = V = 0`, `κ = 2`, and
`θ = 1 / 2`, the tail contraction hypothesis holds on `[0, ∞)` and the unique solution `Real.exp`
satisfies both `IsScalarVolterraSolOn` and `IsExpWeightedOn 2 0`. -/
theorem tail_contraction_neg_one_witness :
    (∀ u ∈ Ici (0 : ℝ),
        ∫ v in (0 : ℝ)..u, Real.exp (-2 * (u - v)) * |(-1 : ℝ)| ≤ 1 / 2) ∧
      IsScalarVolterraSolOn (fun _ _ : ℝ ↦ -1) 0 (Ici 0) (fun _ ↦ 1) Real.exp ∧
      IsExpWeightedOn 2 0 Real.exp := by
  refine ⟨fun u hu ↦ ?_, isScalarVolterraSolOn_neg_one_exp, isExpWeightedOn_exp⟩
  have hderiv : ∀ v : ℝ,
      HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * Real.exp (-2 * (u - x)))
        (Real.exp (-2 * (u - v))) v := by
    intro v
    have hd : HasDerivAt (fun x : ℝ ↦ -2 * (u - x)) 2 v := by
      simpa using ((hasDerivAt_id v).const_sub u).const_mul (-2 : ℝ)
    simpa [mul_comm] using ((Real.hasDerivAt_exp _).comp v hd).const_mul (1 / 2 : ℝ)
  have hint :
      (∫ v in (0 : ℝ)..u, Real.exp (-2 * (u - v)) * |(-1 : ℝ)|) =
        (1 / 2 : ℝ) * Real.exp 0 - (1 / 2 : ℝ) * Real.exp (-2 * u) := by
    simp only [abs_neg, abs_one, mul_one]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ ↦ hderiv v)
      ((by fun_prop : Continuous fun v : ℝ ↦ Real.exp (-2 * (u - v))).intervalIntegrable _ _)]
    simp [sub_self, sub_zero]
  rw [hint, Real.exp_zero, mul_one]
  linarith [Real.exp_pos (-2 * u)]

/-- **Negative weighted-space witness (rate sharpness)**: `Real.exp` does not belong to
`MeasureTheory.IsExpWeightedOn (1 / 2) 0`. -/
theorem not_isExpWeightedOn_half_exp : ¬ IsExpWeightedOn (1 / 2) 0 Real.exp := by
  intro ⟨_, M, hM, hb⟩
  let u := 2 * max 0 (Real.log (M + 1))
  have hu : u ∈ Ici (0 : ℝ) := mul_nonneg zero_le_two (le_max_left _ _)
  have hle := hb u hu
  rw [sub_zero, abs_of_pos (Real.exp_pos u), ← Real.exp_add,
    show -(1 / 2 : ℝ) * u + u = max 0 (Real.log (M + 1)) by simp [u]; ring] at hle
  have hlog : Real.log (M + 1) ≤ max 0 (Real.log (M + 1)) := le_max_right _ _
  have hM1 : M + 1 ≤ Real.exp (max 0 (Real.log (M + 1))) := by
    conv_lhs => rw [← Real.exp_log (by linarith : 0 < M + 1)]
    exact Real.exp_le_exp.2 hlog
  linarith

/-- **Negative solution witness**: the zero function is not a solution of the constant-kernel
scalar Volterra equation with unit forcing on `[0, ∞)`. -/
theorem not_isScalarVolterraSolOn_zero_one :
    ¬ IsScalarVolterraSolOn (fun _ _ : ℝ ↦ -1) 0 (Ici 0) (fun _ ↦ 1) 0 := by
  intro h
  have h0 := h.eq_at_left le_rfl
  norm_num at h0

end Witnesses

end MeasureTheory
