/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.FisherKPP.Nonlinearity
public import Mathlib.Analysis.InnerProductSpace.Laplacian

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.ODE.GlobalSolution

/-!
# Fisher--KPP Traveling Fronts and Retracting Finite-Sum Supersolutions

This module develops the one-dimensional traveling-front theory for Fisher--KPP reaction
nonlinearities `f: ℝ → ℝ` (`IsFisherKPP f`, only `C¹([0, 1])`) and constructs finite-sum
retracting parabolic supersolutions in `ℝ^N`.

A traveling front with speed `c` is a `C²` strictly decreasing profile `φ: ℝ → (0, 1)` connecting
`1` at `-∞` to `0` at `+∞` and solving `φ'' + c φ' + kppExt f (φ) = 0`. For every Fisher--KPP
nonlinearity `f`, we prove via a planar autonomous Lipschitz shooting argument on the invariant
wedge `{0 < u ≤ 1 / 2, 0 < v ≤ (c* / 2) u}` and connectedness of `(0, c* / 4]` that a traveling
front exists at the minimal speed `c* = kppMinimalSpeed f` normalized by `φ 0 = 1 / 2`. We also
prove uniqueness up to translation via phase-plane slope comparison, export the canonical front
`kppFront f` and its inverse `kppFrontInv f`, and construct the finite-sum retracting parabolic
supersolutions on `EuclideanSpace ℝ (Fin N)` needed for uniform spreading-speed upper bounds.

## Main declarations

* `TauCeti.PDE.IsTravelingFront`: 1D Fisher--KPP traveling-front predicate.
* `TauCeti.PDE.IsTravelingFront.deriv_neg`: strict negativity of the front derivative.
* `TauCeti.PDE.IsTravelingFront.shift`: translation invariance of traveling fronts.
* `TauCeti.PDE.IsTravelingFront.range_eq_Ioo`: the range of a traveling front is `(0, 1)`.
* `TauCeti.PDE.exists_isTravelingFront_minimalSpeed`: proved under standard Lean axioms, existence
  of a minimal-speed
  traveling front normalized by `φ 0 = 1 / 2`.
* `TauCeti.PDE.kppFront`: canonical minimal-speed Fisher--KPP traveling front.
* `TauCeti.PDE.kppFrontInv`: inverse of `kppFront f` on `(0, 1)`.
* `TauCeti.PDE.eq_shift_kppFront_of_isTravelingFront`: uniqueness of the minimal-speed front up
  to translation.
* `TauCeti.PDE.retractingFrontSum`: finite sum of shifted minimal-speed planar traveling fronts
  along directions in a finite set `S`.
* `TauCeti.PDE.exists_retracting_finite_front_sum`: existence of `C²` positive retracting
  parabolic supersolutions for every speed `c > kppMinimalSpeed f` and threshold `λ > 0`.

## Source correspondence

* Traveling fronts: `TauCeti.PDE.IsTravelingFront`, `TauCeti.PDE.kppFront`,
  `TauCeti.PDE.exists_isTravelingFront_minimalSpeed`,
  `TauCeti.PDE.eq_shift_kppFront_of_isTravelingFront`.
* Finite-sum retracting supersolutions:
  `TauCeti.PDE.retractingFrontSum`, `TauCeti.PDE.exists_retracting_finite_front_sum`.
-/

public section

noncomputable section

namespace TauCeti

namespace PDE

open Set Filter InnerProductSpace
open scoped NNReal Topology RealInnerProductSpace Laplacian Gradient

/-! ### 1D Fisher--KPP traveling fronts -/

/-- A function `φ : ℝ → ℝ` is a traveling front of speed `c` for the Fisher--KPP nonlinearity `f`
if it is of class `C²`, takes values in `(0, 1)`, is strictly decreasing with `φ (-∞) = 1` and
`φ (+∞) = 0`, and solves `φ'' + c φ' + kppExt f (φ) = 0` everywhere on `ℝ`. -/
def IsTravelingFront (f : ℝ → ℝ) (c : ℝ) (φ : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 φ ∧
    (∀ s, φ s ∈ Ioo 0 1) ∧
    StrictAnti φ ∧
    Tendsto φ atBot (𝓝 1) ∧
    Tendsto φ atTop (𝓝 0) ∧
    (∀ s, deriv (deriv φ) s + c * deriv φ s + kppExt f (φ s) = 0)

theorem isTravelingFront_def (f : ℝ → ℝ) (c : ℝ) (φ : ℝ → ℝ) :
    IsTravelingFront f c φ =
      (ContDiff ℝ 2 φ ∧
        (∀ s, φ s ∈ Ioo 0 1) ∧
        StrictAnti φ ∧
        Tendsto φ atBot (𝓝 1) ∧
        Tendsto φ atTop (𝓝 0) ∧
        (∀ s, deriv (deriv φ) s + c * deriv φ s + kppExt f (φ s) = 0)) := by
  rfl

@[simp, grind =]
theorem isTravelingFront_iff (f : ℝ → ℝ) (c : ℝ) (φ : ℝ → ℝ) :
    IsTravelingFront f c φ ↔
      ContDiff ℝ 2 φ ∧
        (∀ s, φ s ∈ Ioo 0 1) ∧
        StrictAnti φ ∧
        Tendsto φ atBot (𝓝 1) ∧
        Tendsto φ atTop (𝓝 0) ∧
        (∀ s, deriv (deriv φ) s + c * deriv φ s + kppExt f (φ s) = 0) :=
  Iff.rfl

section TravelingFrontAPI

variable {f : ℝ → ℝ} {c : ℝ} {φ : ℝ → ℝ}

theorem IsTravelingFront.contDiff (hφ : IsTravelingFront f c φ) : ContDiff ℝ 2 φ :=
  hφ.1

theorem IsTravelingFront.continuous (hφ : IsTravelingFront f c φ) : Continuous φ :=
  hφ.1.continuous

theorem IsTravelingFront.differentiable (hφ : IsTravelingFront f c φ) : Differentiable ℝ φ :=
  hφ.1.differentiable (by norm_num)

theorem IsTravelingFront.differentiable_deriv (hφ : IsTravelingFront f c φ) :
    Differentiable ℝ (deriv φ) := by
  have h2 : ContDiff ℝ ((1 : ℕ) + 1) φ := by exact_mod_cast hφ.1
  exact (contDiff_succ_iff_deriv.mp h2).2.2.differentiable (by norm_num)

theorem IsTravelingFront.mem_Ioo (hφ : IsTravelingFront f c φ) (s : ℝ) : φ s ∈ Ioo 0 1 :=
  hφ.2.1 s

theorem IsTravelingFront.strictAnti (hφ : IsTravelingFront f c φ) : StrictAnti φ :=
  hφ.2.2.1

theorem IsTravelingFront.tendsto_atBot (hφ : IsTravelingFront f c φ) :
    Tendsto φ atBot (𝓝 1) :=
  hφ.2.2.2.1

theorem IsTravelingFront.tendsto_atTop (hφ : IsTravelingFront f c φ) :
    Tendsto φ atTop (𝓝 0) :=
  hφ.2.2.2.2.1

theorem IsTravelingFront.ode (hφ : IsTravelingFront f c φ) (s : ℝ) :
    deriv (deriv φ) s + c * deriv φ s + kppExt f (φ s) = 0 :=
  hφ.2.2.2.2.2 s

/-- For a Fisher--KPP nonlinearity `f`, any traveling front has strictly negative derivative
everywhere on `ℝ`. -/
theorem IsTravelingFront.deriv_neg (hφ : IsTravelingFront f c φ) (hf : IsFisherKPP f) (s : ℝ) :
    deriv φ s < 0 := by
  have hnonpos : ∀ t : ℝ, deriv φ t ≤ 0 := by
    intro t
    have hslope := hasDerivAt_iff_tendsto_slope.mp (hφ.differentiable t).hasDerivAt
    refine le_of_tendsto hslope ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [slope_def_field]
    rcases lt_or_gt_of_ne (mem_compl_singleton_iff.mp hx) with hlt | hgt
    · exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hφ.strictAnti.antitone hlt.le))
        (sub_nonpos.mpr hlt.le)
    · exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hφ.strictAnti.antitone hgt.le))
        (sub_nonneg.mpr hgt.le)
  by_contra hnot
  push Not at hnot
  have hzero : deriv φ s = 0 := le_antisymm (hnonpos s) hnot
  have hmax : IsLocalMax (deriv φ) s :=
    Eventually.of_forall fun t ↦ (hnonpos t).trans_eq hzero.symm
  have hd2 : deriv (deriv φ) s = 0 := hmax.deriv_eq_zero
  have hode := hφ.ode s
  rw [hd2, hzero, mul_zero, add_zero, zero_add,
    kppExt_of_mem_Icc (Ioo_subset_Icc_self (hφ.mem_Ioo s))] at hode
  linarith [hf.pos_of_mem_Ioo (hφ.mem_Ioo s)]

/-- Translating the argument of a traveling front yields another traveling front of the same
speed. -/
theorem IsTravelingFront.shift (hφ : IsTravelingFront f c φ) (a : ℝ) :
    IsTravelingFront f c (fun s ↦ φ (s + a)) := by
  have hcd : ContDiff ℝ 2 (fun s ↦ φ (s + a)) :=
    hφ.contDiff.comp (contDiff_id.add contDiff_const)
  have hd1 : deriv (fun s ↦ φ (s + a)) = fun s ↦ deriv φ (s + a) := by
    funext s
    have h := (hφ.differentiable (s + a)).hasDerivAt.comp s ((hasDerivAt_id s).add_const a)
    simpa [Function.comp_def] using h.deriv
  have hd2 : ∀ s, deriv (deriv (fun t ↦ φ (t + a))) s = deriv (deriv φ) (s + a) := by
    intro s
    rw [hd1]
    have h := (hφ.differentiable_deriv (s + a)).hasDerivAt.comp s ((hasDerivAt_id s).add_const a)
    simpa [Function.comp_def] using h.deriv
  refine ⟨hcd, fun s ↦ hφ.mem_Ioo (s + a), fun s₁ s₂ hlt ↦ hφ.strictAnti (by linarith),
    hφ.tendsto_atBot.comp (tendsto_id.atBot_add tendsto_const_nhds),
    hφ.tendsto_atTop.comp (tendsto_id.atTop_add tendsto_const_nhds), fun s ↦ ?_⟩
  rw [hd2 s, congrFun hd1 s]
  exact hφ.ode (s + a)

/-- The range of a traveling front is the open unit interval `(0, 1)`. -/
theorem IsTravelingFront.range_eq_Ioo (hφ : IsTravelingFront f c φ) :
    range φ = Ioo 0 1 := by
  ext y
  constructor
  · rintro ⟨s, rfl⟩
    exact hφ.mem_Ioo s
  · intro hy
    obtain ⟨a, ha⟩ := (hφ.tendsto_atBot.eventually (Ioi_mem_nhds hy.2)).exists
    obtain ⟨b, hb⟩ := (hφ.tendsto_atTop.eventually (Iio_mem_nhds hy.1)).exists
    have hab : a ≤ b := by
      by_contra hba
      push Not at hba
      linarith [hφ.strictAnti hba]
    obtain ⟨s, -, hs⟩ := intermediate_value_Icc' hab hφ.continuous.continuousOn ⟨hb.le, ha.le⟩
    exact ⟨s, hs⟩

end TravelingFrontAPI

/-! ### Analytic helpers and planar KPP ODE -/

section PlanarODE

/-- If a continuous function `g` on `[a, b]` starts strictly positive at `a` and reaches `≤ 0`
somewhere in `[a, b]`, it has a first zero `x₀ ∈ (a, b]` with `g ≥ 0` on `[a, x₀]`. -/
private theorem exists_first_zero_of_continuousOn {g : ℝ → ℝ} {a b : ℝ}
    (hg : ContinuousOn g (Icc a b)) (ha : 0 < g a) (hneg : ∃ x ∈ Icc a b, g x ≤ 0) :
    ∃ x₀ ∈ Ioc a b, g x₀ = 0 ∧ ∀ x ∈ Icc a x₀, 0 ≤ g x := by
  let S : Set ℝ := Icc a b ∩ g ⁻¹' Iic 0
  have hSne : S.Nonempty := hneg
  have hSbdd : BddBelow S := ⟨a, fun x hx ↦ hx.1.1⟩
  have hSclosed : IsClosed S := hg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  set x₀ := sInf S
  have hx₀ : x₀ ∈ S := hSclosed.csInf_mem hSne hSbdd
  have hx₀_gt : a < x₀ := lt_of_le_of_ne hx₀.1.1 fun h ↦ by
    have : g a ≤ 0 := h ▸ hx₀.2
    linarith
  have hnn_lt : ∀ x ∈ Ico a x₀, 0 < g x := fun x hx ↦ by
    by_contra h
    push Not at h
    exact not_le_of_gt hx.2 (csInf_le hSbdd ⟨⟨hx.1, hx.2.le.trans hx₀.1.2⟩, h⟩)
  have hgx₀_nn : 0 ≤ g x₀ := by
    have hcont : ContinuousWithinAt g (Icc a b) x₀ := hg x₀ hx₀.1
    have htend : Tendsto g (𝓝[Ico a x₀] x₀) (𝓝 (g x₀)) :=
      hcont.tendsto.mono_left (nhdsWithin_mono x₀ fun x hx ↦ ⟨hx.1, hx.2.le.trans hx₀.1.2⟩)
    have hne : (𝓝[Ico a x₀] x₀).NeBot := by
      rw [nhdsWithin_Ico_eq_nhdsLT hx₀_gt]
      infer_instance
    refine ge_of_tendsto htend ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (hnn_lt x hx).le
  refine ⟨x₀, ⟨hx₀_gt, hx₀.1.2⟩, le_antisymm hx₀.2 hgx₀_nn, fun x hx ↦ ?_⟩
  rcases eq_or_lt_of_le hx.2 with rfl | hlt
  · exact hgx₀_nn
  · exact (hnn_lt x ⟨hx.1, hlt⟩).le

/-- Positive uniform lower bound of `kppExt f` on any compact subinterval `[a, b] ⊆ (0, 1)`. -/
private theorem exists_pos_lower_bound_kppExt {f : ℝ → ℝ} (hf : IsFisherKPP f) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) :
    ∃ m > 0, ∀ s ∈ Icc a b, m ≤ kppExt f s := by
  have hsub : Icc a b ⊆ Ioo 0 1 := fun s hs ↦ ⟨ha.trans_le hs.1, hs.2.trans_lt hb⟩
  obtain ⟨s₀, hs₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨a, left_mem_Icc.mpr hab⟩
    (hf.continuousOn.mono fun s hs ↦ Ioo_subset_Icc_self (hsub hs))
  refine ⟨f s₀, hf.pos_of_mem_Ioo (hsub hs₀), fun s hs ↦ ?_⟩
  rw [kppExt_of_mem_Icc (Ioo_subset_Icc_self (hsub hs))]
  exact hmin hs

/-- For a Fisher--KPP nonlinearity `f`, `kppExt f s ≤ kppDerivZero f` for every `s ∈ ℝ`. -/
private theorem kppExt_le_kppDerivZero {f : ℝ → ℝ} (hf : IsFisherKPP f) (s : ℝ) :
    kppExt f s ≤ kppDerivZero f := by
  by_cases hs : s ∈ Icc 0 1
  · calc kppExt f s ≤ kppDerivZero f * s := hf.kppExt_le_mul_derivZero hs.1
      _ ≤ kppDerivZero f * 1 := mul_le_mul_of_nonneg_left hs.2 hf.derivWithin_pos.le
      _ = kppDerivZero f := mul_one _
  · rw [kppExt_def, ite_eq_right hs]
    exact hf.derivWithin_pos.le

/-- The planar autonomous vector field `(u, v) ↦ (-v, kppExt f u - c * v)` equivalent to the
traveling-front ODE `u'' + c u' + kppExt f u = 0` via `v = -u'`. -/
private def kppField (f : ℝ → ℝ) (c : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (-p.2, kppExt f p.1 - c * p.2)

private theorem lipschitzWith_kppField {f : ℝ → ℝ} (hf : IsFisherKPP f) (c : ℝ) :
    ∃ K : ℝ≥0, LipschitzWith K (kppField f c) := by
  obtain ⟨L, hL⟩ := hf.exists_lipschitzWith_kppExt
  refine ⟨L + ‖c‖₊ + 1, LipschitzWith.of_dist_le_mul fun p q ↦ ?_⟩
  rw [Prod.dist_eq, Prod.dist_eq]
  have hm : 0 ≤ max (dist p.1 q.1) (dist p.2 q.2) := le_max_of_le_left dist_nonneg
  have h1 : dist (-p.2) (-q.2) ≤ ((L : ℝ) + ‖c‖ + 1) * max (dist p.1 q.1) (dist p.2 q.2) := by
    rw [dist_neg_neg]
    have hle : dist p.2 q.2 ≤ max (dist p.1 q.1) (dist p.2 q.2) := le_max_right _ _
    nlinarith [L.coe_nonneg, norm_nonneg c]
  have hL' : |kppExt f p.1 - kppExt f q.1| ≤ (L : ℝ) * dist p.1 q.1 := by
    simpa [Real.dist_eq] using hL.dist_le_mul p.1 q.1
  have h2 : dist (kppExt f p.1 - c * p.2) (kppExt f q.1 - c * q.2) ≤
      ((L : ℝ) + ‖c‖ + 1) * max (dist p.1 q.1) (dist p.2 q.2) := by
    rw [Real.dist_eq]
    have hsub : (kppExt f p.1 - c * p.2) - (kppExt f q.1 - c * q.2) =
        (kppExt f p.1 - kppExt f q.1) - c * (p.2 - q.2) := by ring
    rw [hsub]
    calc |(kppExt f p.1 - kppExt f q.1) - c * (p.2 - q.2)|
        ≤ |kppExt f p.1 - kppExt f q.1| + |c * (p.2 - q.2)| := abs_sub _ _
      _ = |kppExt f p.1 - kppExt f q.1| + ‖c‖ * dist p.2 q.2 := by
          rw [abs_mul, Real.norm_eq_abs, Real.dist_eq]
      _ ≤ (L : ℝ) * dist p.1 q.1 + ‖c‖ * dist p.2 q.2 := by linarith
      _ ≤ (L : ℝ) * max (dist p.1 q.1) (dist p.2 q.2) +
            ‖c‖ * max (dist p.1 q.1) (dist p.2 q.2) := by
          gcongr <;> [exact le_max_left _ _; exact le_max_right _ _]
      _ ≤ ((L : ℝ) + ‖c‖ + 1) * max (dist p.1 q.1) (dist p.2 q.2) := by nlinarith
  simpa [kppField, NNReal.coe_add, NNReal.coe_one, coe_nnNorm] using max_le h1 h2

private theorem hasDerivAt_fst_kppFlow {f : ℝ → ℝ} {c : ℝ} {K : ℝ≥0}
    (hK : LipschitzWith K (kppField f c)) (p₀ : ℝ × ℝ) (t : ℝ) :
    HasDerivAt (fun s ↦ (ODE.globalSolution (kppField f c) hK p₀ s).1)
      (-(ODE.globalSolution (kppField f c) hK p₀ t).2) t :=
  (ODE.hasDerivAt_globalSolution (kppField f c) hK p₀ t).fst

private theorem hasDerivAt_snd_kppFlow {f : ℝ → ℝ} {c : ℝ} {K : ℝ≥0}
    (hK : LipschitzWith K (kppField f c)) (p₀ : ℝ × ℝ) (t : ℝ) :
    HasDerivAt (fun s ↦ (ODE.globalSolution (kppField f c) hK p₀ s).2)
      (kppExt f (ODE.globalSolution (kppField f c) hK p₀ t).1 -
        c * (ODE.globalSolution (kppField f c) hK p₀ t).2) t :=
  (ODE.hasDerivAt_globalSolution (kppField f c) hK p₀ t).snd

private theorem contDiff_fst_kppFlow {f : ℝ → ℝ} (hf : IsFisherKPP f) {c : ℝ} {K : ℝ≥0}
    (hK : LipschitzWith K (kppField f c)) (p₀ : ℝ × ℝ) :
    ContDiff ℝ 2 (fun s ↦ (ODE.globalSolution (kppField f c) hK p₀ s).1) := by
  let u := fun s ↦ (ODE.globalSolution (kppField f c) hK p₀ s).1
  let v := fun s ↦ (ODE.globalSolution (kppField f c) hK p₀ s).2
  have hu : Differentiable ℝ u := fun t ↦ (hasDerivAt_fst_kppFlow hK p₀ t).differentiableAt
  have hu' : deriv u = fun t ↦ -v t := funext fun t ↦ (hasDerivAt_fst_kppFlow hK p₀ t).deriv
  have hv_deriv : ∀ t, HasDerivAt (fun s ↦ -v s) (-(kppExt f (u t) - c * v t)) t :=
    fun t ↦ (hasDerivAt_snd_kppFlow hK p₀ t).neg
  have hcd1 : ContDiff ℝ 1 (deriv u) := by
    rw [hu', contDiff_one_iff_deriv]
    refine ⟨fun t ↦ (hv_deriv t).differentiableAt, ?_⟩
    rw [show deriv (fun s ↦ -v s) = fun t ↦ -(kppExt f (u t) - c * v t) from
      funext fun t ↦ (hv_deriv t).deriv]
    exact ((hf.continuous_kppExt.comp (ODE.continuous_globalSolution_apply _ hK p₀).fst).sub
      (continuous_const.mul (ODE.continuous_globalSolution_apply _ hK p₀).snd)).neg
  have h2 : ContDiff ℝ ((1 : ℕ) + 1) u := by
    rw [contDiff_succ_iff_deriv]
    exact ⟨hu, by simp, hcd1⟩
  exact_mod_cast h2

private theorem ode_fst_kppFlow {f : ℝ → ℝ} {c : ℝ} {K : ℝ≥0}
    (hK : LipschitzWith K (kppField f c)) (p₀ : ℝ × ℝ) (t : ℝ) :
    deriv (deriv (fun s ↦ (ODE.globalSolution (kppField f c) hK p₀ s).1)) t +
      c * deriv (fun s ↦ (ODE.globalSolution (kppField f c) hK p₀ s).1) t +
      kppExt f (ODE.globalSolution (kppField f c) hK p₀ t).1 = 0 := by
  let u := fun s ↦ (ODE.globalSolution (kppField f c) hK p₀ s).1
  let v := fun s ↦ (ODE.globalSolution (kppField f c) hK p₀ s).2
  have hu' : deriv u = fun s ↦ -v s := funext fun s ↦ (hasDerivAt_fst_kppFlow hK p₀ s).deriv
  have hd2 : deriv (deriv u) t = -(kppExt f (u t) - c * v t) := by
    rw [hu']; exact (hasDerivAt_snd_kppFlow hK p₀ t).neg.deriv
  rw [hd2, congrFun hu' t]
  ring

private theorem monotone_exp_mul_snd_kppFlow {f : ℝ → ℝ} (hf : IsFisherKPP f) {c : ℝ} {K : ℝ≥0}
    (hK : LipschitzWith K (kppField f c)) (p₀ : ℝ × ℝ) :
    Monotone (fun t ↦ Real.exp (c * t) * (ODE.globalSolution (kppField f c) hK p₀ t).2) := by
  have hderiv : ∀ t, HasDerivAt
      (fun s ↦ Real.exp (c * s) * (ODE.globalSolution (kppField f c) hK p₀ s).2)
      (Real.exp (c * t) * kppExt f (ODE.globalSolution (kppField f c) hK p₀ t).1) t := by
    intro t
    have hexp : HasDerivAt (fun s ↦ Real.exp (c * s)) (Real.exp (c * t) * c) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul c).exp
    convert hexp.mul (hasDerivAt_snd_kppFlow hK p₀ t) using 1
    ring
  exact monotone_of_deriv_nonneg (fun t ↦ (hderiv t).differentiableAt) fun t ↦ by
    rw [(hderiv t).deriv]
    exact mul_nonneg (Real.exp_pos _).le (kppExt_nonneg hf _)

private theorem hasDerivAt_snd_sub_mul_fst_kppFlow {f : ℝ → ℝ} {c : ℝ} {K : ℝ≥0}
    (hK : LipschitzWith K (kppField f c)) (p₀ : ℝ × ℝ) (t : ℝ) :
    HasDerivAt
      (fun s ↦ (ODE.globalSolution (kppField f c) hK p₀ s).2 -
        c * (ODE.globalSolution (kppField f c) hK p₀ s).1)
      (kppExt f (ODE.globalSolution (kppField f c) hK p₀ t).1) t := by
  convert (hasDerivAt_snd_kppFlow hK p₀ t).sub
    ((hasDerivAt_fst_kppFlow hK p₀ t).const_mul c) using 1
  ring

/-- Uniform continuous-dependence bound on `[t, 0]` (`t < 0`) for the initial-slope family
`α ↦ (1 / 2, α)`. -/
private theorem dist_kppFlow_lt {f : ℝ → ℝ} {c : ℝ} {K : ℝ≥0}
    (hK : LipschitzWith K (kppField f c)) {t gap α₀ α : ℝ} (ht : t < 0)
    (hα : dist α α₀ < gap / Real.exp ((K : ℝ) * |t|)) {r : ℝ} (hr : r ∈ Icc t 0) :
    dist (ODE.globalSolution (kppField f c) hK (1 / 2, α) r)
      (ODE.globalSolution (kppField f c) hK (1 / 2, α₀) r) < gap := by
  have habs : |r| ≤ |t| := by
    rw [abs_of_nonpos hr.2, abs_of_neg ht]; linarith [hr.1]
  have h1 := ODE.dist_globalSolution_le (kppField f c) hK (1 / 2, α) (1 / 2, α₀) r
  have hinit : dist ((1 / 2 : ℝ), α) ((1 / 2 : ℝ), α₀) = dist α α₀ := by
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
  rw [hinit] at h1
  have hE : 0 < Real.exp ((K : ℝ) * |t|) := Real.exp_pos _
  have h2 : Real.exp ((K : ℝ) * |r|) ≤ Real.exp ((K : ℝ) * |t|) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left habs K.coe_nonneg)
  exact h1.trans_lt ((mul_le_mul_of_nonneg_left h2 dist_nonneg).trans_lt ((lt_div_iff₀ hE).mp hα))

/-- Forward invariance of `{0 < u ≤ 1 / 2, 0 < v ≤ (c* / 2) u}` and `u(t) → 0` as `t → +∞`
for every initial slope `α ∈ (0, c* / 4]`. -/
private theorem kppFlow_forward_behavior {f : ℝ → ℝ} (hf : IsFisherKPP f) {K : ℝ≥0}
    (hK : LipschitzWith K (kppField f (kppMinimalSpeed f)))
    {α : ℝ} (hα : α ∈ Ioc 0 (kppMinimalSpeed f / 4)) :
    (∀ t ≥ 0,
        0 < (ODE.globalSolution (kppField f (kppMinimalSpeed f)) hK (1 / 2, α) t).1 ∧
        (ODE.globalSolution (kppField f (kppMinimalSpeed f)) hK (1 / 2, α) t).1 ≤ 1 / 2 ∧
        0 < (ODE.globalSolution (kppField f (kppMinimalSpeed f)) hK (1 / 2, α) t).2 ∧
        (ODE.globalSolution (kppField f (kppMinimalSpeed f)) hK (1 / 2, α) t).2 ≤
          kppMinimalSpeed f / 2 *
            (ODE.globalSolution (kppField f (kppMinimalSpeed f)) hK (1 / 2, α) t).1) ∧
    Tendsto (fun t ↦ (ODE.globalSolution (kppField f (kppMinimalSpeed f)) hK (1 / 2, α) t).1)
      atTop (𝓝 0) := by
  set c := kppMinimalSpeed f
  set a := c / 2
  have hc_pos : 0 < c := hf.minimalSpeed_pos
  have ha_sq : a ^ 2 = kppDerivZero f := by
    have := kppMinimalSpeed_sq hf.derivWithin_pos.le
    dsimp only [a, c]; nlinarith
  let u := fun s ↦ (ODE.globalSolution (kppField f c) hK (1 / 2, α) s).1
  let v := fun s ↦ (ODE.globalSolution (kppField f c) hK (1 / 2, α) s).2
  have hu0 : u 0 = 1 / 2 := by simp [u]
  have hv0 : v 0 = α := by simp [v]
  have hu_cont : Continuous u := (ODE.continuous_globalSolution_apply _ hK _).fst
  have hv_pos : ∀ t ≥ 0, 0 < v t := fun t ht ↦ by
    have hmono := monotone_exp_mul_snd_kppFlow hf hK (1 / 2, α) ht
    simp only [mul_zero, Real.exp_zero, one_mul, ODE.globalSolution_zero] at hmono
    have hexp : 0 < Real.exp (c * t) := Real.exp_pos _
    change Real.exp (c * t) * v t ≥ α at hmono
    nlinarith [hα.1]
  have hg_deriv : ∀ t, HasDerivAt (fun s ↦ Real.exp (a * s) * (a * u s - v s))
      (Real.exp (a * t) * (a ^ 2 * u t - kppExt f (u t))) t := fun t ↦ by
    have hexp : HasDerivAt (fun s ↦ Real.exp (a * s)) (Real.exp (a * t) * a) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul a).exp
    have hw : HasDerivAt (fun s ↦ a * u s - v s)
        (a * (-v t) - (kppExt f (u t) - c * v t)) t :=
      ((hasDerivAt_fst_kppFlow hK (1 / 2, α) t).const_mul a).fun_sub
        (hasDerivAt_snd_kppFlow hK (1 / 2, α) t)
    convert hexp.mul hw using 1
    dsimp only [a, u, v]; ring
  have hg_mono : ∀ {T : ℝ}, 0 ≤ T → (∀ t ∈ Icc 0 T, 0 ≤ u t) →
      ∀ t ∈ Icc 0 T, v t ≤ a * u t := by
    intro T hT hu_nn t ht
    have hmono : MonotoneOn (fun s ↦ Real.exp (a * s) * (a * u s - v s)) (Icc 0 T) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 T)
        (fun s _ ↦ (hg_deriv s).continuousAt.continuousWithinAt)
        (fun s _ ↦ (hg_deriv s).differentiableAt.differentiableWithinAt) fun s hs ↦ by
          rw [(hg_deriv s).deriv]
          have hlin := hf.kppExt_le_mul_derivZero (hu_nn s (interior_subset hs))
          rw [← ha_sq] at hlin
          exact mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr hlin)
    have h0t := hmono (left_mem_Icc.mpr hT) ht ht.1
    simp only [mul_zero, Real.exp_zero, one_mul, hu0, hv0] at h0t
    have hg0 : 0 ≤ a * (1 / 2) - α := by dsimp only [a, c]; linarith [hα.2]
    have hexp : 0 < Real.exp (a * t) := Real.exp_pos _
    nlinarith
  have hu_pos : ∀ t ≥ 0, 0 < u t := by
    intro T hT
    by_contra hnot
    push Not at hnot
    obtain ⟨t₀, ht₀, hu_zero, hu_nn⟩ := exists_first_zero_of_continuousOn
      hu_cont.continuousOn (by rw [hu0]; norm_num) ⟨T, right_mem_Icc.mpr hT, hnot⟩
    have hv_le := hg_mono ht₀.1.le hu_nn t₀ (right_mem_Icc.mpr ht₀.1.le)
    rw [hu_zero, mul_zero] at hv_le
    linarith [hv_pos t₀ ht₀.1.le]
  have hu_anti : AntitoneOn u (Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0) hu_cont.continuousOn
      (fun t _ ↦ (hasDerivAt_fst_kppFlow hK _ t).differentiableAt.differentiableWithinAt)
      fun t ht ↦ by
        rw [(hasDerivAt_fst_kppFlow hK _ t).deriv]
        exact neg_nonpos.mpr (hv_pos t (interior_subset ht)).le
  have hwedge : ∀ t ≥ 0, 0 < u t ∧ u t ≤ 1 / 2 ∧ 0 < v t ∧ v t ≤ a * u t := fun t ht ↦
    ⟨hu_pos t ht, (hu_anti self_mem_Ici ht ht).trans_eq hu0, hv_pos t ht,
      hg_mono ht (fun s hs ↦ (hu_pos s hs.1).le) t (right_mem_Icc.mpr ht)⟩
  refine ⟨hwedge, ?_⟩
  have hbdd : BddBelow (u '' Ici 0) := ⟨0, by rintro _ ⟨t, ht, rfl⟩; exact (hu_pos t ht).le⟩
  set L := sInf (u '' Ici 0)
  have htendL : Tendsto u atTop (𝓝 L) := by
    have ht := tendsto_atTop_ciInf (f := fun t : Ici (0 : ℝ) ↦ u t)
      (fun s t hst ↦ hu_anti s.property t.property hst)
      ⟨0, by rintro _ ⟨t, rfl⟩; exact (hu_pos t.val t.property).le⟩
    have hrange : range (fun t : Ici (0 : ℝ) ↦ u t) = u '' Ici 0 := by ext y; simp [mem_image]
    rw [iInf, hrange, Metric.tendsto_atTop] at ht
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨⟨N, hN⟩, hN'⟩ := ht ε hε
    exact ⟨N, fun t ht' ↦ hN' ⟨t, hN.trans ht'⟩ ht'⟩
  have hL_nn : 0 ≤ L := le_csInf ⟨u 0, ⟨0, self_mem_Ici, rfl⟩⟩
    (by rintro _ ⟨t, ht, rfl⟩; exact (hu_pos t ht).le)
  have hL_le : L ≤ 1 / 2 := hu0 ▸ csInf_le hbdd ⟨0, self_mem_Ici, rfl⟩
  have hL_zero : L = 0 := by
    by_contra hne
    obtain ⟨m, hm_pos, hm⟩ := exists_pos_lower_bound_kppExt hf
      (lt_of_le_of_ne hL_nn (Ne.symm hne)) hL_le (by norm_num)
    set T := (c + 1) / m
    have hT_pos : 0 < T := by positivity
    obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope (fun r ↦ v r - c * u r)
      (fun r ↦ kppExt f (u r)) hT_pos
      (fun s _ ↦ (hasDerivAt_snd_sub_mul_fst_kppFlow hK _ s).continuousAt.continuousWithinAt)
      (fun s _ ↦ hasDerivAt_snd_sub_mul_fst_kppFlow hK _ s)
    have hge : m ≤ kppExt f (u ξ) := hm (u ξ)
      ⟨csInf_le hbdd ⟨ξ, hξ.1.le, rfl⟩, (hwedge ξ hξ.1.le).2.1⟩
    rw [hξeq, le_div_iff₀ (by linarith : (0 : ℝ) < T - 0), hv0, hu0] at hge
    have hmT : m * (T - 0) = c + 1 := by dsimp only [T]; field_simp [hm_pos.ne']; ring
    have hTw := hwedge T hT_pos.le
    dsimp only [a] at hTw
    nlinarith [hα.1]
  rwa [hL_zero] at htendL

end PlanarODE

/-! ### Shooting proof of minimal-speed front existence -/

section MinimalSpeedShooting

private def kppShootA {f : ℝ → ℝ} {c : ℝ} {K : ℝ≥0}
    (hK : LipschitzWith K (kppField f c)) : Set ℝ :=
  {α | ∃ t < 0, (ODE.globalSolution (kppField f c) hK (1 / 2, α) t).2 < 0 ∧
    ∀ r ∈ Icc t 0, (ODE.globalSolution (kppField f c) hK (1 / 2, α) r).1 < 1}

private def kppShootB {f : ℝ → ℝ} {c : ℝ} {K : ℝ≥0}
    (hK : LipschitzWith K (kppField f c)) : Set ℝ :=
  {α | ∃ t < 0, 1 < (ODE.globalSolution (kppField f c) hK (1 / 2, α) t).1 ∧
    ∀ r ∈ Icc t 0, 0 < (ODE.globalSolution (kppField f c) hK (1 / 2, α) r).2}

private theorem disjoint_kppShootA_kppShootB {f : ℝ → ℝ} {c : ℝ} {K : ℝ≥0}
    (hK : LipschitzWith K (kppField f c)) :
    Disjoint (kppShootA hK) (kppShootB hK) := by
  rw [Set.disjoint_left]
  rintro α ⟨t₁, ht₁, hv₁, hu₁⟩ ⟨t₂, ht₂, hu₂, hv₂⟩
  rcases le_total t₁ t₂ with h12 | h21
  · linarith [hu₁ t₂ ⟨h12, ht₂.le⟩]
  · linarith [hv₂ t₁ ⟨h21, ht₁.le⟩]

private theorem isOpen_kppShootA {f : ℝ → ℝ} {c : ℝ} {K : ℝ≥0}
    (hK : LipschitzWith K (kppField f c)) : IsOpen (kppShootA hK) := by
  rw [Metric.isOpen_iff]
  rintro α₀ ⟨t, ht, hv_neg, hu_lt⟩
  obtain ⟨r₀, hr₀, hrmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, right_mem_Icc.mpr ht.le⟩
    (ODE.continuous_globalSolution_apply _ hK (1 / 2, α₀)).fst.continuousOn
  set M := (ODE.globalSolution (kppField f c) hK (1 / 2, α₀) r₀).1
  set gap := min (1 - M) (-(ODE.globalSolution (kppField f c) hK (1 / 2, α₀) t).2)
  have hgap : 0 < gap := lt_min (sub_pos.mpr (hu_lt r₀ hr₀)) (neg_pos.mpr hv_neg)
  refine ⟨gap / Real.exp ((K : ℝ) * |t|), div_pos hgap (Real.exp_pos _), fun α hα ↦ ?_⟩
  rw [Metric.mem_ball] at hα
  refine ⟨t, ht, ?_, fun r hr ↦ ?_⟩
  · have hd := dist_kppFlow_lt hK ht hα (left_mem_Icc.mpr ht.le)
    rw [Prod.dist_eq] at hd
    have hvd : dist (ODE.globalSolution (kppField f c) hK (1 / 2, α) t).2
        (ODE.globalSolution (kppField f c) hK (1 / 2, α₀) t).2 < gap :=
      (le_max_right _ _).trans_lt hd
    rw [Real.dist_eq, abs_lt] at hvd
    linarith [min_le_right (1 - M) (-(ODE.globalSolution (kppField f c) hK (1 / 2, α₀) t).2)]
  · have hd := dist_kppFlow_lt hK ht hα hr
    rw [Prod.dist_eq] at hd
    have hud : dist (ODE.globalSolution (kppField f c) hK (1 / 2, α) r).1
        (ODE.globalSolution (kppField f c) hK (1 / 2, α₀) r).1 < gap :=
      (le_max_left _ _).trans_lt hd
    rw [Real.dist_eq, abs_lt] at hud
    have hle1 : (ODE.globalSolution (kppField f c) hK (1 / 2, α₀) r).1 ≤ M := hrmax hr
    linarith [min_le_left (1 - M) (-(ODE.globalSolution (kppField f c) hK (1 / 2, α₀) t).2)]

private theorem isOpen_kppShootB {f : ℝ → ℝ} {c : ℝ} {K : ℝ≥0}
    (hK : LipschitzWith K (kppField f c)) : IsOpen (kppShootB hK) := by
  rw [Metric.isOpen_iff]
  rintro α₀ ⟨t, ht, hu_gt, hv_pos⟩
  obtain ⟨r₀, hr₀, hrmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, right_mem_Icc.mpr ht.le⟩
    (ODE.continuous_globalSolution_apply _ hK (1 / 2, α₀)).snd.continuousOn
  set m := (ODE.globalSolution (kppField f c) hK (1 / 2, α₀) r₀).2
  set gap := min ((ODE.globalSolution (kppField f c) hK (1 / 2, α₀) t).1 - 1) m
  have hgap : 0 < gap := lt_min (sub_pos.mpr hu_gt) (hv_pos r₀ hr₀)
  refine ⟨gap / Real.exp ((K : ℝ) * |t|), div_pos hgap (Real.exp_pos _), fun α hα ↦ ?_⟩
  rw [Metric.mem_ball] at hα
  refine ⟨t, ht, ?_, fun r hr ↦ ?_⟩
  · have hd := dist_kppFlow_lt hK ht hα (left_mem_Icc.mpr ht.le)
    rw [Prod.dist_eq] at hd
    have hud : dist (ODE.globalSolution (kppField f c) hK (1 / 2, α) t).1
        (ODE.globalSolution (kppField f c) hK (1 / 2, α₀) t).1 < gap :=
      (le_max_left _ _).trans_lt hd
    rw [Real.dist_eq, abs_lt] at hud
    linarith [min_le_left ((ODE.globalSolution (kppField f c) hK (1 / 2, α₀) t).1 - 1) m]
  · have hd := dist_kppFlow_lt hK ht hα hr
    rw [Prod.dist_eq] at hd
    have hvd : dist (ODE.globalSolution (kppField f c) hK (1 / 2, α) r).2
        (ODE.globalSolution (kppField f c) hK (1 / 2, α₀) r).2 < gap :=
      (le_max_right _ _).trans_lt hd
    rw [Real.dist_eq, abs_lt] at hvd
    have hle1 : m ≤ (ODE.globalSolution (kppField f c) hK (1 / 2, α₀) r).2 := hrmin hr
    linarith [min_le_right ((ODE.globalSolution (kppField f c) hK (1 / 2, α₀) t).1 - 1) m]

private theorem kppShootA_inter_nonempty {f : ℝ → ℝ} (hf : IsFisherKPP f) {K : ℝ≥0}
    (hK : LipschitzWith K (kppField f (kppMinimalSpeed f))) :
    (Ioc 0 (kppMinimalSpeed f / 4) ∩ kppShootA hK).Nonempty := by
  set c := kppMinimalSpeed f
  have hc_pos : 0 < c := hf.minimalSpeed_pos
  obtain ⟨m, hm_pos, hm⟩ := exists_pos_lower_bound_kppExt hf
    (a := 1 / 2) (b := 3 / 4) (by norm_num) (by norm_num) (by norm_num)
  set α := min (c / 4) (min (Real.exp (-c) / 4) (Real.exp (-c) * m / 2))
  have hα_pos : 0 < α := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hα_exp : α * Real.exp c ≤ 1 / 4 := by
    have h1 : α ≤ Real.exp (-c) / 4 := (min_le_right _ _).trans (min_le_left _ _)
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos c).le
    rwa [div_mul_eq_mul_div, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
  have hα_m : α < Real.exp (-c) * m := by
    have h1 : α ≤ Real.exp (-c) * m / 2 := (min_le_right _ _).trans (min_le_right _ _)
    have h2 : 0 < Real.exp (-c) * m := by positivity
    linarith
  let u := fun s ↦ (ODE.globalSolution (kppField f c) hK (1 / 2, α) s).1
  let v := fun s ↦ (ODE.globalSolution (kppField f c) hK (1 / 2, α) s).2
  have hu0 : u 0 = 1 / 2 := by simp [u]
  have hv0 : v 0 = α := by simp [v]
  have hv_ub : ∀ s ∈ Icc (-1 : ℝ) 0, v s ≤ α * Real.exp c := fun s hs ↦ by
    have hmono := monotone_exp_mul_snd_kppFlow hf hK (1 / 2, α) hs.2
    simp only [mul_zero, Real.exp_zero, one_mul, ODE.globalSolution_zero] at hmono
    change Real.exp (c * s) * v s ≤ α at hmono
    have h1 : v s ≤ α * Real.exp (-(c * s)) := by
      rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
      linarith
    have h2 : Real.exp (-(c * s)) ≤ Real.exp c :=
      Real.exp_le_exp.mpr (by nlinarith [hs.1, hc_pos])
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hα_pos.le)
  have hu_ub : ∀ r ∈ Icc (-1 : ℝ) 0, u r ≤ 3 / 4 := fun r hr ↦ by
    rcases eq_or_lt_of_le hr.2 with rfl | hlt
    · rw [hu0]; norm_num
    · obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope u (fun s ↦ -v s) hlt
        (fun s _ ↦ (hasDerivAt_fst_kppFlow hK _ s).continuousAt.continuousWithinAt)
        (fun s _ ↦ hasDerivAt_fst_kppFlow hK _ s)
      have hslope : -(α * Real.exp c) ≤ (u 0 - u r) / (0 - r) := by
        rw [← hξeq]; linarith [hv_ub ξ ⟨hr.1.trans hξ.1.le, hξ.2.le⟩]
      rw [le_div_iff₀ (by linarith : (0 : ℝ) < 0 - r), hu0] at hslope
      have hprod : α * Real.exp c * (-r) ≤ α * Real.exp c := by
        have hpos : 0 < α * Real.exp c := mul_pos hα_pos (Real.exp_pos c)
        nlinarith [hr.1]
      linarith
  have hex_neg : ∃ t ∈ Icc (-1 : ℝ) 0, v t < 0 := by
    by_contra hnot
    push Not at hnot
    have hanti : AntitoneOn u (Icc (-1) 0) :=
      antitoneOn_of_deriv_nonpos (convex_Icc (-1) 0)
        (ODE.continuous_globalSolution_apply _ hK _).fst.continuousOn
        (fun s _ ↦ (hasDerivAt_fst_kppFlow hK _ s).differentiableAt.differentiableWithinAt)
        fun s hs ↦ by
          rw [(hasDerivAt_fst_kppFlow hK _ s).deriv]
          exact neg_nonpos.mpr (hnot s (interior_subset hs))
    have hderiv_w : ∀ s, HasDerivAt (fun r ↦ Real.exp (c * r) * v r)
        (Real.exp (c * s) * kppExt f (u s)) s := fun s ↦ by
      have hexp : HasDerivAt (fun r ↦ Real.exp (c * r)) (Real.exp (c * s) * c) s := by
        simpa [mul_comm] using ((hasDerivAt_id s).const_mul c).exp
      convert hexp.mul (hasDerivAt_snd_kppFlow hK _ s) using 1
      ring
    obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope (fun r ↦ Real.exp (c * r) * v r)
      (fun s ↦ Real.exp (c * s) * kppExt f (u s)) (by norm_num : (-1 : ℝ) < 0)
      (fun s _ ↦ (hderiv_w s).continuousAt.continuousWithinAt)
      (fun s _ ↦ hderiv_w s)
    have hξmem : ξ ∈ Icc (-1 : ℝ) 0 := Ioo_subset_Icc_self hξ
    have hfξ : m ≤ kppExt f (u ξ) := hm (u ξ)
      ⟨hu0 ▸ hanti hξmem (right_mem_Icc.mpr (by norm_num)) hξmem.2, hu_ub ξ hξmem⟩
    have hexpξ : Real.exp (-c) ≤ Real.exp (c * ξ) :=
      Real.exp_le_exp.mpr (by nlinarith [hξmem.1, hc_pos])
    have hprod : Real.exp (-c) * m ≤ Real.exp (c * ξ) * kppExt f (u ξ) :=
      mul_le_mul hexpξ hfξ hm_pos.le (Real.exp_pos _).le
    rw [hξeq] at hprod
    simp only [mul_zero, Real.exp_zero, one_mul, hv0, mul_neg_one, sub_neg_eq_add,
      zero_add, div_one] at hprod
    have hv_nn : 0 ≤ Real.exp (-c) * v (-1) :=
      mul_nonneg (Real.exp_pos _).le (hnot (-1) (left_mem_Icc.mpr (by norm_num)))
    linarith
  obtain ⟨t, ht, hvt⟩ := hex_neg
  have ht_neg : t < 0 := lt_of_le_of_ne ht.2 fun h0 ↦ by rw [h0, hv0] at hvt; linarith
  exact ⟨α, ⟨hα_pos, min_le_left _ _⟩, t, ht_neg, hvt,
    fun r hr ↦ (hu_ub r ⟨ht.1.trans hr.1, hr.2⟩).trans_lt (by norm_num)⟩

private theorem kppShootB_inter_nonempty {f : ℝ → ℝ} (hf : IsFisherKPP f) {K : ℝ≥0}
    (hK : LipschitzWith K (kppField f (kppMinimalSpeed f))) :
    (Ioc 0 (kppMinimalSpeed f / 4) ∩ kppShootB hK).Nonempty := by
  set c := kppMinimalSpeed f
  have hc_pos : 0 < c := hf.minimalSpeed_pos
  let u := fun s ↦ (ODE.globalSolution (kppField f c) hK (1 / 2, c / 4) s).1
  let v := fun s ↦ (ODE.globalSolution (kppField f c) hK (1 / 2, c / 4) s).2
  have hu0 : u 0 = 1 / 2 := by simp [u]
  have hv0 : v 0 = c / 4 := by simp [v]
  have hderiv_q : ∀ t, HasDerivAt (fun s ↦ Real.exp (c * s) * (v s - c / 4))
      (Real.exp (c * t) * (kppExt f (u t) - kppDerivZero f)) t := fun t ↦ by
    have hexp : HasDerivAt (fun s ↦ Real.exp (c * s)) (Real.exp (c * t) * c) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul c).exp
    have hsq : kppDerivZero f = c ^ 2 / 4 := by
      have := kppMinimalSpeed_sq hf.derivWithin_pos.le
      linarith
    convert hexp.mul ((hasDerivAt_snd_kppFlow hK _ t).sub_const (c / 4)) using 1
    rw [hsq]; ring
  have hanti_q : Antitone (fun s ↦ Real.exp (c * s) * (v s - c / 4)) :=
    antitone_of_deriv_nonpos (fun t ↦ (hderiv_q t).differentiableAt) fun t ↦ by
      rw [(hderiv_q t).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
        (sub_nonpos.mpr (kppExt_le_kppDerivZero hf _))
  have hv_lb : ∀ r ≤ 0, c / 4 ≤ v r := fun r hr ↦ by
    have h1 := hanti_q hr
    simp only [mul_zero, Real.exp_zero, hv0, sub_self, mul_zero] at h1
    nlinarith [Real.exp_pos (c * r)]
  set t₀ := -(4 / c)
  have ht₀_neg : t₀ < 0 := neg_neg_of_pos (by positivity)
  obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope u (fun s ↦ -v s) ht₀_neg
    (fun s _ ↦ (hasDerivAt_fst_kppFlow hK _ s).continuousAt.continuousWithinAt)
    (fun s _ ↦ hasDerivAt_fst_kppFlow hK _ s)
  have hslope : (u 0 - u t₀) / (0 - t₀) ≤ -(c / 4) := by
    rw [← hξeq]; linarith [hv_lb ξ hξ.2.le]
  rw [div_le_iff₀ (by linarith : (0 : ℝ) < 0 - t₀), hu0] at hslope
  have hprod : -(c / 4) * (0 - t₀) = -1 := by dsimp only [t₀]; field_simp [hc_pos.ne']; ring
  rw [hprod] at hslope
  refine ⟨c / 4, ⟨by positivity, le_rfl⟩, t₀, ht₀_neg, by linarith, fun r hr ↦ ?_⟩
  exact (by positivity : (0 : ℝ) < c / 4).trans_le (hv_lb r hr.2)

/-- For a shooting parameter `α ∈ (0, c* / 4]` outside `kppShootA ∪ kppShootB`, the backward
orbit stays strictly in `{u < 1, v > 0}` for all `t ≤ 0`. -/
private theorem kppFlow_backward_invariance {f : ℝ → ℝ} (hf : IsFisherKPP f) {K : ℝ≥0}
    (hK : LipschitzWith K (kppField f (kppMinimalSpeed f)))
    {α : ℝ} (hα : α ∈ Ioc 0 (kppMinimalSpeed f / 4))
    (hαA : α ∉ kppShootA hK) (hαB : α ∉ kppShootB hK) :
    ∀ t ≤ 0,
      0 < (ODE.globalSolution (kppField f (kppMinimalSpeed f)) hK (1 / 2, α) t).2 ∧
      (ODE.globalSolution (kppField f (kppMinimalSpeed f)) hK (1 / 2, α) t).1 < 1 := by
  set c := kppMinimalSpeed f
  let u := fun s ↦ (ODE.globalSolution (kppField f c) hK (1 / 2, α) s).1
  let v := fun s ↦ (ODE.globalSolution (kppField f c) hK (1 / 2, α) s).2
  have hu0 : u 0 = 1 / 2 := by simp [u]
  have hv0 : v 0 = α := by simp [v]
  have hu_cont : Continuous u := (ODE.continuous_globalSolution_apply _ hK _).fst
  have hv_cont : Continuous v := (ODE.continuous_globalSolution_apply _ hK _).snd
  by_contra hnot
  push Not at hnot
  let S : Set ℝ := {t | t ≤ 0 ∧ (v t ≤ 0 ∨ 1 ≤ u t)}
  have hSne : S.Nonempty := by
    obtain ⟨t, ht, hbad⟩ := hnot
    refine ⟨t, ht, ?_⟩
    by_cases hv : v t ≤ 0
    · exact Or.inl hv
    · push Not at hv; exact Or.inr (hbad hv)
  have hSbdd : BddAbove S := ⟨0, fun t ht ↦ ht.1⟩
  have hSclosed : IsClosed S :=
    isClosed_Iic.inter
      ((isClosed_le hv_cont continuous_const).union (isClosed_le continuous_const hu_cont))
  set t₀ := sSup S
  have ht₀_mem : t₀ ∈ S := hSclosed.csSup_mem hSne hSbdd
  have ht₀_neg : t₀ < 0 := lt_of_le_of_ne ht₀_mem.1 fun h0 ↦ by
    rcases ht₀_mem.2 with hv | hu
    · rw [h0, hv0] at hv; linarith [hα.1]
    · rw [h0, hu0] at hu; norm_num at hu
  have hgood : ∀ r ∈ Ioc t₀ 0, 0 < v r ∧ u r < 1 := fun r hr ↦ by
    have hr_not : r ∉ S := fun hmem ↦ not_le_of_gt hr.1 (le_csSup hSbdd hmem)
    simp only [S, mem_ofPred_eq, not_and, not_or, not_le] at hr_not
    exact hr_not hr.2
  have hv₀_nn : 0 ≤ v t₀ := ge_of_tendsto
    (hv_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (by filter_upwards [Ioc_mem_nhdsGT ht₀_neg] with r hr; exact (hgood r hr).1.le)
  have hu₀_le : u t₀ ≤ 1 := le_of_tendsto
    (hu_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (by filter_upwards [Ioc_mem_nhdsGT ht₀_neg] with r hr; exact (hgood r hr).2.le)
  have hu_anti_seg : AntitoneOn u (Icc t₀ 0) :=
    antitoneOn_of_deriv_nonpos (convex_Icc t₀ 0) hu_cont.continuousOn
      (fun s _ ↦ (hasDerivAt_fst_kppFlow hK _ s).differentiableAt.differentiableWithinAt)
      fun s hs ↦ by
        rw [interior_Icc] at hs
        rw [(hasDerivAt_fst_kppFlow hK _ s).deriv]
        exact neg_nonpos.mpr (hgood s ⟨hs.1, hs.2.le⟩).1.le
  have hu₀_ge : 1 / 2 ≤ u t₀ :=
    hu0 ▸ hu_anti_seg (left_mem_Icc.mpr ht₀_neg.le) (right_mem_Icc.mpr ht₀_neg.le) ht₀_neg.le
  by_cases hv_zero : v t₀ = 0
  · by_cases hu_one : u t₀ = 1
    · have hconst : ∀ s : ℝ,
          HasDerivAt (fun _ : ℝ ↦ ((1 : ℝ), (0 : ℝ))) (kppField f c (1, 0)) s := fun s ↦ by
        rw [show kppField f c (1, 0) = (0, 0) by simp [kppField, hf.map_one]]
        exact hasDerivAt_const s ((1 : ℝ), (0 : ℝ))
      have hsol_const := ODE.eq_globalSolution (kppField f c) hK hconst
      have hflow := ODE.globalSolution_add (kppField f c) hK (1 / 2, α) t₀ (-t₀)
      rw [add_neg_cancel, ODE.globalSolution_zero,
        show ODE.globalSolution (kppField f c) hK (1 / 2, α) t₀ = (1, 0) from
          Prod.ext hu_one hv_zero, ← hsol_const] at hflow
      have := congrArg Prod.fst hflow
      norm_num at this
    · have hu₀_lt : u t₀ < 1 := lt_of_le_of_ne hu₀_le hu_one
      have hv'_pos : 0 < kppExt f (u t₀) - c * v t₀ := by
        rw [hv_zero, mul_zero, sub_zero, kppExt_of_mem_Icc ⟨by linarith, hu₀_lt.le⟩]
        exact hf.pos_of_mem_Ioo ⟨by linarith, hu₀_lt⟩
      have hslope_v : Tendsto (fun t ↦ (v t - v t₀) / (t - t₀)) (𝓝[<] t₀)
          (𝓝 (kppExt f (u t₀) - c * v t₀)) := by
        have h := hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_snd_kppFlow hK (1 / 2, α) t₀)
        exact (h.mono_left (nhdsWithin_mono t₀ fun x hx ↦ ne_of_lt hx)).congr fun x ↦
          slope_def_field _ _ _
      have hev_v : ∀ᶠ t in 𝓝[<] t₀, v t < 0 := by
        filter_upwards [hslope_v.eventually (Ioi_mem_nhds hv'_pos), self_mem_nhdsWithin]
          with t ht hlt
        rw [hv_zero, sub_zero] at ht
        exact ((div_pos_iff.mp ht).resolve_left fun h ↦ not_lt_of_gt (sub_neg.mpr hlt) h.2).1
      obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
        (hu_cont.continuousAt.eventually (Iio_mem_nhds hu₀_lt))
      obtain ⟨t, ⟨hv_t, ht_gt⟩, ht_lt⟩ :=
        ((hev_v.and (Ioo_mem_nhdsLT (a := t₀ - δ) (by linarith))).and self_mem_nhdsWithin).exists
      refine hαA ⟨t, ht_lt.trans ht₀_neg, hv_t, fun r hr ↦ ?_⟩
      rcases le_or_gt r t₀ with hle | hgt
      · exact hball (by
          rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hle)]
          linarith [hr.1, ht_gt.1])
      · exact (hgood r ⟨hgt, hr.2⟩).2
  · have hv₀_pos : 0 < v t₀ := lt_of_le_of_ne hv₀_nn (Ne.symm hv_zero)
    have hu_one : u t₀ = 1 :=
      le_antisymm hu₀_le (ht₀_mem.2.resolve_left (not_le_of_gt hv₀_pos))
    have hslope_u : Tendsto (fun t ↦ (u t - u t₀) / (t - t₀)) (𝓝[<] t₀) (𝓝 (-v t₀)) := by
      have h := hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_fst_kppFlow hK (1 / 2, α) t₀)
      exact (h.mono_left (nhdsWithin_mono t₀ fun x hx ↦ ne_of_lt hx)).congr fun x ↦
        slope_def_field _ _ _
    have hev_u : ∀ᶠ t in 𝓝[<] t₀, 1 < u t := by
      filter_upwards [hslope_u.eventually (Iio_mem_nhds (neg_neg_of_pos hv₀_pos)),
        self_mem_nhdsWithin] with t ht hlt
      rw [hu_one] at ht
      have := ((div_neg_iff.mp ht).resolve_right fun h ↦ not_lt_of_gt (sub_neg.mpr hlt) h.2).1
      linarith
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
      (hv_cont.continuousAt.eventually (Ioi_mem_nhds hv₀_pos))
    obtain ⟨t, ⟨hu_t, ht_gt⟩, ht_lt⟩ :=
      ((hev_u.and (Ioo_mem_nhdsLT (a := t₀ - δ) (by linarith))).and self_mem_nhdsWithin).exists
    refine hαB ⟨t, ht_lt.trans ht₀_neg, hu_t, fun r hr ↦ ?_⟩
    rcases le_or_gt r t₀ with hle | hgt
    · exact hball (by
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hle)]
        linarith [hr.1, ht_gt.1])
    · exact (hgood r ⟨hgt, hr.2⟩).1

/-- **Under standard Lean axioms, existence of a minimal-speed Fisher--KPP traveling front.**
Every Fisher--KPP nonlinearity `f` (only `C¹([0, 1])`) admits a `C²` traveling front `φ` of
minimal speed `kppMinimalSpeed f` normalized by `φ 0 = 1 / 2`. -/
theorem exists_isTravelingFront_minimalSpeed {f : ℝ → ℝ} (hf : IsFisherKPP f) :
    ∃ φ : ℝ → ℝ, IsTravelingFront f (kppMinimalSpeed f) φ ∧ φ 0 = 1 / 2 := by
  set c := kppMinimalSpeed f
  obtain ⟨K, hK⟩ := lipschitzWith_kppField hf c
  have hex_star : ∃ α ∈ Ioc 0 (c / 4), α ∉ kppShootA hK ∧ α ∉ kppShootB hK := by
    by_contra hnot
    push Not at hnot
    have hcov : Ioc 0 (c / 4) ⊆ kppShootA hK ∪ kppShootB hK := fun α hα ↦ by
      by_cases hA : α ∈ kppShootA hK
      · exact Or.inl hA
      · exact Or.inr (hnot α hα hA)
    obtain ⟨α, -, hαA, hαB⟩ := isPreconnected_Ioc (a := (0 : ℝ)) (b := c / 4) _ _
      (isOpen_kppShootA hK) (isOpen_kppShootB hK) hcov
      (kppShootA_inter_nonempty hf hK) (kppShootB_inter_nonempty hf hK)
    exact Set.disjoint_left.mp (disjoint_kppShootA_kppShootB hK) hαA hαB
  obtain ⟨α, hα, hαA, hαB⟩ := hex_star
  let u := fun s ↦ (ODE.globalSolution (kppField f c) hK (1 / 2, α) s).1
  let v := fun s ↦ (ODE.globalSolution (kppField f c) hK (1 / 2, α) s).2
  have hu0 : u 0 = 1 / 2 := by simp [u]
  have hv0 : v 0 = α := by simp [v]
  obtain ⟨hfwd, htend_top⟩ := kppFlow_forward_behavior hf hK hα
  have hbwd := kppFlow_backward_invariance hf hK hα hαA hαB
  have hv_all : ∀ t : ℝ, 0 < v t := fun t ↦
    if ht : 0 ≤ t then (hfwd t ht).2.2.1 else (hbwd t (le_of_not_ge ht)).1
  have hu_strictAnti : StrictAnti u := strictAnti_of_deriv_neg fun t ↦ by
    rw [(hasDerivAt_fst_kppFlow hK _ t).deriv]; exact neg_neg_of_pos (hv_all t)
  have hu_Ioo : ∀ t : ℝ, u t ∈ Ioo 0 1 := fun t ↦ by
    rcases le_total 0 t with ht | ht
    · exact ⟨(hfwd t ht).1, (hfwd t ht).2.1.trans_lt (by norm_num)⟩
    · exact ⟨by linarith [hu0 ▸ hu_strictAnti.antitone ht], (hbwd t ht).2⟩
  have htend_bot : Tendsto u atBot (𝓝 1) := by
    have hbdd_top : BddAbove (u '' Iic 0) := ⟨1, by rintro _ ⟨t, -, rfl⟩; exact (hu_Ioo t).2.le⟩
    set L := sSup (u '' Iic 0)
    have htendL : Tendsto u atBot (𝓝 L) := by
      have ht := tendsto_atTop_ciSup (f := fun t : Ici (0 : ℝ) ↦ u (-t))
        (fun s t hst ↦ hu_strictAnti.antitone (neg_le_neg hst))
        ⟨1, by rintro _ ⟨t, rfl⟩; exact (hu_Ioo (-t)).2.le⟩
      have hrange : range (fun t : Ici (0 : ℝ) ↦ u (-t)) = u '' Iic 0 := by
        ext y
        simp only [mem_range, mem_image, mem_Iic, Subtype.exists, mem_Ici]
        exact ⟨fun ⟨t, ht, h⟩ ↦ ⟨-t, neg_nonpos.mpr ht, h⟩,
          fun ⟨t, ht, h⟩ ↦ ⟨-t, neg_nonneg.mpr ht, by simpa using h⟩⟩
      rw [iSup, hrange] at ht
      have ht' : Tendsto (fun t : ℝ ↦ u (-t)) atTop (𝓝 L) := by
        rw [Metric.tendsto_atTop] at ht ⊢
        intro ε hε
        obtain ⟨⟨N, hN⟩, hN'⟩ := ht ε hε
        exact ⟨N, fun t ht' ↦ hN' ⟨t, hN.trans ht'⟩ ht'⟩
      simpa [Function.comp_def] using ht'.comp tendsto_neg_atBot_atTop
    have hL_ge : 1 / 2 ≤ L := hu0 ▸ le_csSup hbdd_top ⟨0, self_mem_Iic, rfl⟩
    have hL_le : L ≤ 1 := csSup_le ⟨u 0, ⟨0, self_mem_Iic, rfl⟩⟩
      (by rintro _ ⟨t, -, rfl⟩; exact (hu_Ioo t).2.le)
    have hL_one : L = 1 := by
      by_contra hne
      obtain ⟨m, hm_pos, hm⟩ := exists_pos_lower_bound_kppExt hf
        (by norm_num) hL_ge (lt_of_le_of_ne hL_le hne)
      set T := -((c + α + 1) / m)
      have hc_pos : 0 < c := hf.minimalSpeed_pos
      have hT_neg : T < 0 := neg_neg_of_pos (div_pos (by linarith [hα.1]) hm_pos)
      obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope (fun r ↦ v r - c * u r)
        (fun s ↦ kppExt f (u s)) hT_neg
        (fun s _ ↦ (hasDerivAt_snd_sub_mul_fst_kppFlow hK _ s).continuousAt.continuousWithinAt)
        (fun s _ ↦ hasDerivAt_snd_sub_mul_fst_kppFlow hK _ s)
      have hfξ : m ≤ kppExt f (u ξ) := hm (u ξ)
        ⟨hu0 ▸ hu_strictAnti.antitone hξ.2.le, le_csSup hbdd_top ⟨ξ, hξ.2.le, rfl⟩⟩
      rw [hξeq, le_div_iff₀ (by linarith : (0 : ℝ) < 0 - T), hv0, hu0] at hfξ
      have hmT : m * (0 - T) = c + α + 1 := by dsimp only [T]; field_simp [hm_pos.ne']; ring
      nlinarith [(hu_Ioo T).2, hv_all T]
    rwa [hL_one] at htendL
  exact ⟨u, ⟨contDiff_fst_kppFlow hf hK _, hu_Ioo, hu_strictAnti, htend_bot, htend_top,
    ode_fst_kppFlow hK _⟩, hu0⟩

end MinimalSpeedShooting

/-! ### Canonical minimal-speed front and its inverse -/

/-- The canonical minimal-speed Fisher--KPP traveling front `φ` associated with `f`, normalized by
`kppFront f 0 = 1 / 2` when `IsFisherKPP f`, and identically `0` otherwise. -/
def kppFront (f : ℝ → ℝ) : ℝ → ℝ :=
  @dite _ (IsFisherKPP f) (Classical.propDecidable _)
    (fun hf ↦ (exists_isTravelingFront_minimalSpeed hf).choose) (fun _ ↦ fun _ ↦ 0)

section KppFrontAPI

variable {f : ℝ → ℝ}

/-- For a Fisher--KPP nonlinearity `f`, `kppFront f` is a traveling front of speed
`kppMinimalSpeed f`. -/
theorem isTravelingFront_kppFront (hf : IsFisherKPP f) :
    IsTravelingFront f (kppMinimalSpeed f) (kppFront f) := by
  rw [kppFront, dite_eq_left hf]
  exact (exists_isTravelingFront_minimalSpeed hf).choose_spec.1

/-- Normalization of the canonical traveling front: `kppFront f 0 = 1 / 2`. -/
@[grind =]
theorem kppFront_zero (hf : IsFisherKPP f) : kppFront f 0 = 1 / 2 := by
  rw [kppFront, dite_eq_left hf]
  exact (exists_isTravelingFront_minimalSpeed hf).choose_spec.2

theorem kppFront_mem_Ioo (hf : IsFisherKPP f) (s : ℝ) : kppFront f s ∈ Ioo 0 1 :=
  (isTravelingFront_kppFront hf).mem_Ioo s

theorem kppFront_deriv_neg (hf : IsFisherKPP f) (s : ℝ) : deriv (kppFront f) s < 0 :=
  (isTravelingFront_kppFront hf).deriv_neg hf s

theorem strictAnti_kppFront (hf : IsFisherKPP f) : StrictAnti (kppFront f) :=
  (isTravelingFront_kppFront hf).strictAnti

theorem tendsto_kppFront_atBot (hf : IsFisherKPP f) : Tendsto (kppFront f) atBot (𝓝 1) :=
  (isTravelingFront_kppFront hf).tendsto_atBot

theorem tendsto_kppFront_atTop (hf : IsFisherKPP f) : Tendsto (kppFront f) atTop (𝓝 0) :=
  (isTravelingFront_kppFront hf).tendsto_atTop

theorem kppFront_ode (hf : IsFisherKPP f) (s : ℝ) :
    deriv (deriv (kppFront f)) s + kppMinimalSpeed f * deriv (kppFront f) s +
      kppExt f (kppFront f s) = 0 :=
  (isTravelingFront_kppFront hf).ode s

/-- The inverse of the canonical traveling front `kppFront f` on `(0, 1)`. -/
def kppFrontInv (f : ℝ → ℝ) : ℝ → ℝ :=
  Function.invFun (kppFront f)

theorem kppFrontInv_def (f : ℝ → ℝ) : kppFrontInv f = Function.invFun (kppFront f) := by
  rfl

/-- Right-inverse identity on `(0, 1)`: `kppFront f (kppFrontInv f y) = y`. -/
@[grind =]
theorem kppFront_kppFrontInv (hf : IsFisherKPP f) {y : ℝ} (hy : y ∈ Ioo 0 1) :
    kppFront f (kppFrontInv f y) = y :=
  Function.invFun_eq (show y ∈ range (kppFront f) by
    rwa [(isTravelingFront_kppFront hf).range_eq_Ioo])

/-- Left-inverse identity on `ℝ`: `kppFrontInv f (kppFront f s) = s`. -/
@[grind =]
theorem kppFrontInv_kppFront (hf : IsFisherKPP f) (s : ℝ) :
    kppFrontInv f (kppFront f s) = s :=
  Function.leftInverse_invFun (strictAnti_kppFront hf).injective s

/-- The inverse front `kppFrontInv f` is strictly decreasing on `(0, 1)`. -/
theorem strictAntiOn_kppFrontInv (hf : IsFisherKPP f) :
    StrictAntiOn (kppFrontInv f) (Ioo 0 1) := by
  intro y₁ hy₁ y₂ hy₂ hlt
  by_contra hnot
  push Not at hnot
  have hle := (strictAnti_kppFront hf).antitone hnot
  rw [kppFront_kppFrontInv hf hy₁, kppFront_kppFrontInv hf hy₂] at hle
  linarith

end KppFrontAPI

/-! ### Uniqueness up to translation -/

section Uniqueness

/-- Continuous inverse of any traveling front on `(0, 1)`. -/
private theorem continuousAt_invFun_front {f : ℝ → ℝ} {c : ℝ} {φ : ℝ → ℝ}
    (hφ : IsTravelingFront f c φ) {y : ℝ} (hy : y ∈ Ioo 0 1) :
    ContinuousAt (Function.invFun φ) y := by
  set g := Function.invFun φ
  have hfg : ∀ z ∈ Ioo 0 1, φ (g z) = z := fun z hz ↦
    Function.invFun_eq (show z ∈ range φ by rwa [hφ.range_eq_Ioo])
  rw [Metric.continuousAt_iff]
  intro ε hε
  set t := g y
  have ht : φ t = y := hfg y hy
  have hlo : φ (t + ε / 2) < y := ht ▸ hφ.strictAnti (by linarith)
  have hhi : y < φ (t - ε / 2) := ht ▸ hφ.strictAnti (by linarith)
  set δ := min (y - φ (t + ε / 2)) (φ (t - ε / 2) - y)
  refine ⟨δ, lt_min (sub_pos.mpr hlo) (sub_pos.mpr hhi), fun z hz ↦ ?_⟩
  rw [Real.dist_eq, abs_lt] at hz ⊢
  have hz_lo : φ (t + ε / 2) < z := by
    linarith [min_le_left (y - φ (t + ε / 2)) (φ (t - ε / 2) - y)]
  have hz_hi : z < φ (t - ε / 2) := by
    linarith [min_le_right (y - φ (t + ε / 2)) (φ (t - ε / 2) - y)]
  have hz_mem : z ∈ Ioo 0 1 := ⟨(hφ.mem_Ioo _).1.trans hz_lo, hz_hi.trans (hφ.mem_Ioo _).2⟩
  have hgz_lt : g z < t + ε / 2 := by
    by_contra hnot; push Not at hnot
    linarith [hfg z hz_mem ▸ hφ.strictAnti.antitone hnot]
  have hgz_gt : t - ε / 2 < g z := by
    by_contra hnot; push Not at hnot
    linarith [hfg z hz_mem ▸ hφ.strictAnti.antitone hnot]
  constructor <;> linarith

/-- Phase-plane speed `V(u) = -φ'(φ⁻¹(u))` solves `V'(u) = c - f(u) / V(u)` on `(0, 1)`. -/
private theorem hasDerivAt_phaseSpeed {f : ℝ → ℝ} (hf : IsFisherKPP f) {c : ℝ} {φ : ℝ → ℝ}
    (hφ : IsTravelingFront f c φ) {u : ℝ} (hu : u ∈ Ioo 0 1) :
    HasDerivAt (fun y ↦ -deriv φ (Function.invFun φ y))
      (c - f u / (-deriv φ (Function.invFun φ u))) u := by
  set g := Function.invFun φ
  have hfg : ∀ᶠ y in 𝓝 u, φ (g y) = y :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hu) fun y hy ↦
      Function.invFun_eq (show y ∈ range φ by rwa [hφ.range_eq_Ioo])
  have hgu : φ (g u) = u := Function.invFun_eq (show u ∈ range φ by rwa [hφ.range_eq_Ioo])
  have hd_neg : deriv φ (g u) < 0 := hφ.deriv_neg hf (g u)
  have hg_deriv : HasDerivAt g (deriv φ (g u))⁻¹ u :=
    (hφ.differentiable (g u)).hasDerivAt.of_local_left_inverse
      (continuousAt_invFun_front hφ hu) hd_neg.ne hfg
  have hcomp : HasDerivAt (fun y ↦ -deriv φ (g y)) (-deriv (deriv φ) (g u) * (deriv φ (g u))⁻¹) u :=
    (hφ.differentiable_deriv (g u)).hasDerivAt.neg.comp u hg_deriv
  have hode := hφ.ode (g u)
  rw [hgu, kppExt_of_mem_Icc (Ioo_subset_Icc_self hu)] at hode
  have hval : -deriv (deriv φ) (g u) * (deriv φ (g u))⁻¹ = c - f u / (-deriv φ (g u)) := by
    have hne : deriv φ (g u) ≠ 0 := hd_neg.ne
    have hne' : -deriv φ (g u) ≠ 0 := neg_ne_zero.mpr hne
    field_simp [hne, hne']
    linarith
  rwa [hval] at hcomp

/-- Slope comparison at `1 / 2`: two traveling fronts of the same speed normalized by
`ψ₁ 0 = ψ₂ 0 = 1 / 2` must have `-ψ₁'(0) ≤ -ψ₂'(0)`. -/
private theorem neg_deriv_zero_le_of_isTravelingFront {f : ℝ → ℝ} (hf : IsFisherKPP f) {c : ℝ}
    {ψ₁ ψ₂ : ℝ → ℝ} (hψ₁ : IsTravelingFront f c ψ₁) (hψ₂ : IsTravelingFront f c ψ₂)
    (hz₁ : ψ₁ 0 = 1 / 2) (hz₂ : ψ₂ 0 = 1 / 2) :
    -deriv ψ₁ 0 ≤ -deriv ψ₂ 0 := by
  by_contra hlt
  push Not at hlt
  let V₁ : ℝ → ℝ := fun u ↦ -deriv ψ₁ (Function.invFun ψ₁ u)
  let V₂ : ℝ → ℝ := fun u ↦ -deriv ψ₂ (Function.invFun ψ₂ u)
  let D : ℝ → ℝ := fun u ↦ V₁ u - V₂ u
  have hV_pos : ∀ u ∈ Ioo 0 1, 0 < V₁ u ∧ 0 < V₂ u := fun u _ ↦
    ⟨neg_pos.mpr (hψ₁.deriv_neg hf _), neg_pos.mpr (hψ₂.deriv_neg hf _)⟩
  have hD_half : 0 < D (1 / 2) := by
    have h1 : Function.invFun ψ₁ (1 / 2) = 0 :=
      hz₁ ▸ Function.leftInverse_invFun hψ₁.strictAnti.injective 0
    have h2 : Function.invFun ψ₂ (1 / 2) = 0 :=
      hz₂ ▸ Function.leftInverse_invFun hψ₂.strictAnti.injective 0
    dsimp only [D, V₁, V₂]
    rw [h1, h2]; linarith
  have hD_deriv : ∀ u ∈ Ioo 0 1, HasDerivAt D (f u / (V₁ u * V₂ u) * D u) u := fun u hu ↦ by
    have hsub : HasDerivAt D (c - f u / V₁ u - (c - f u / V₂ u)) u :=
      (hasDerivAt_phaseSpeed hf hψ₁ hu).fun_sub (hasDerivAt_phaseSpeed hf hψ₂ hu)
    have hval : c - f u / V₁ u - (c - f u / V₂ u) = f u / (V₁ u * V₂ u) * D u := by
      have h1 : V₁ u ≠ 0 := (hV_pos u hu).1.ne'
      have h2 : V₂ u ≠ 0 := (hV_pos u hu).2.ne'
      dsimp only [D]
      field_simp [h1, h2]
      ring
    rwa [hval] at hsub
  have hD_cont : ContinuousOn D (Ico (1 / 2) 1) := fun u hu ↦
    (hD_deriv u ⟨by linarith [hu.1], hu.2⟩).continuousAt.continuousWithinAt
  have hD_pos : ∀ u ∈ Ico (1 / 2) 1, 0 < D u := by
    intro u₁ hu₁
    by_contra hnot
    push Not at hnot
    have hsub : Icc (1 / 2) u₁ ⊆ Ico (1 / 2) 1 := fun u hu ↦ ⟨hu.1, hu.2.trans_lt hu₁.2⟩
    obtain ⟨u₀, hu₀, hDu₀, hDnn⟩ := exists_first_zero_of_continuousOn
      (hD_cont.mono hsub) hD_half ⟨u₁, right_mem_Icc.mpr hu₁.1, hnot⟩
    have hmono : MonotoneOn D (Icc (1 / 2) u₀) :=
      monotoneOn_of_deriv_nonneg (convex_Icc (1 / 2) u₀)
        (hD_cont.mono fun u hu ↦ hsub ⟨hu.1, hu.2.trans hu₀.2⟩)
        (fun u hu ↦
          (hD_deriv u ⟨by linarith [(interior_subset hu).1],
            ((interior_subset hu).2.trans hu₀.2).trans_lt hu₁.2⟩
          ).differentiableAt.differentiableWithinAt) fun u hu ↦ by
          have hum := interior_subset hu
          have huoo : u ∈ Ioo 0 1 := ⟨by linarith [hum.1], (hum.2.trans hu₀.2).trans_lt hu₁.2⟩
          rw [(hD_deriv u huoo).deriv]
          exact mul_nonneg (div_nonneg (hf.pos_of_mem_Ioo huoo).le
            (mul_pos (hV_pos u huoo).1 (hV_pos u huoo).2).le) (hDnn u hum)
    linarith [hmono (left_mem_Icc.mpr hu₀.1.le) (right_mem_Icc.mpr hu₀.1.le) hu₀.1.le]
  have hD_mono : MonotoneOn D (Ico (1 / 2) 1) :=
    monotoneOn_of_deriv_nonneg (convex_Ico (1 / 2) 1) hD_cont
      (fun u hu ↦ (hD_deriv u ⟨by linarith [(interior_subset hu).1], (interior_subset hu).2⟩
        ).differentiableAt.differentiableWithinAt) fun u hu ↦ by
        have hum := interior_subset hu
        have huoo : u ∈ Ioo 0 1 := ⟨by linarith [hum.1], hum.2⟩
        rw [(hD_deriv u huoo).deriv]
        exact mul_nonneg (div_nonneg (hf.pos_of_mem_Ioo huoo).le
          (mul_pos (hV_pos u huoo).1 (hV_pos u huoo).2).le) (hD_pos u hum).le
  set d := D (1 / 2)
  have hslope_le : ∀ t ≤ 0, deriv ψ₁ t ≤ -d := fun t ht ↦ by
    have hut : ψ₁ t ∈ Ico (1 / 2) 1 := ⟨hz₁ ▸ hψ₁.strictAnti.antitone ht, (hψ₁.mem_Ioo t).2⟩
    have hDt : d ≤ D (ψ₁ t) := hD_mono ⟨le_rfl, by norm_num⟩ hut hut.1
    have hV1t : V₁ (ψ₁ t) = -deriv ψ₁ t := by
      dsimp only [V₁]; rw [Function.leftInverse_invFun hψ₁.strictAnti.injective t]
    have hV2t : 0 < V₂ (ψ₁ t) := (hV_pos (ψ₁ t) ⟨by linarith [hut.1], hut.2⟩).2
    dsimp only [D] at hDt
    linarith
  set T := -(1 / d)
  have hT_neg : T < 0 := neg_neg_of_pos (by positivity)
  obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope ψ₁ (deriv ψ₁) hT_neg
    hψ₁.continuous.continuousOn (fun s _ ↦ (hψ₁.differentiable s).hasDerivAt)
  have h1 : (ψ₁ 0 - ψ₁ T) / (0 - T) ≤ -d := hξeq ▸ hslope_le ξ hξ.2.le
  rw [div_le_iff₀ (by linarith : (0 : ℝ) < 0 - T), hz₁] at h1
  have hprod : -d * (0 - T) = -1 := by dsimp only [T]; field_simp [hD_half.ne']; ring
  rw [hprod] at h1
  linarith [(hψ₁.mem_Ioo T).2]

/-- **Uniqueness up to translation** of the minimal-speed Fisher--KPP traveling front: any
traveling front `ψ` of speed `kppMinimalSpeed f` satisfying `ψ s₀ = 1 / 2` coincides with the
translate of `kppFront f` by `s₀`. -/
theorem eq_shift_kppFront_of_isTravelingFront {f : ℝ → ℝ} (hf : IsFisherKPP f)
    {ψ : ℝ → ℝ} (hψ : IsTravelingFront f (kppMinimalSpeed f) ψ) {s₀ : ℝ}
    (hs₀ : ψ s₀ = 1 / 2) (s : ℝ) :
    ψ (s + s₀) = kppFront f s := by
  set c := kppMinimalSpeed f
  let φ₁ := fun t ↦ ψ (t + s₀)
  let φ₂ := kppFront f
  have h₁ : IsTravelingFront f c φ₁ := hψ.shift s₀
  have h₂ : IsTravelingFront f c φ₂ := isTravelingFront_kppFront hf
  have h0₁ : φ₁ 0 = 1 / 2 := by simpa [φ₁] using hs₀
  have h0₂ : φ₂ 0 = 1 / 2 := kppFront_zero hf
  have hderiv_eq : deriv φ₁ 0 = deriv φ₂ 0 := by
    linarith [neg_deriv_zero_le_of_isTravelingFront hf h₁ h₂ h0₁ h0₂,
      neg_deriv_zero_le_of_isTravelingFront hf h₂ h₁ h0₂ h0₁]
  obtain ⟨K, hK⟩ := lipschitzWith_kppField hf c
  have hsol : ∀ {φ : ℝ → ℝ}, IsTravelingFront f c φ →
      ∀ t, HasDerivAt (fun r ↦ (φ r, -deriv φ r)) (kppField f c (φ t, -deriv φ t)) t := by
    intro φ hφ t
    have h1 : HasDerivAt φ (kppField f c (φ t, -deriv φ t)).1 t := by
      simpa [kppField] using (hφ.differentiable t).hasDerivAt
    have h2 : HasDerivAt (fun r ↦ -deriv φ r) (kppField f c (φ t, -deriv φ t)).2 t := by
      convert (hφ.differentiable_deriv t).hasDerivAt.neg using 1
      dsimp only [kppField]
      linarith [hφ.ode t]
    exact h1.prodMk h2
  have heq₁ := ODE.eq_globalSolution (kppField f c) hK (hsol h₁)
  have heq₂ := ODE.eq_globalSolution (kppField f c) hK (hsol h₂)
  have hinit : (φ₁ 0, -deriv φ₁ 0) = (φ₂ 0, -deriv φ₂ 0) :=
    Prod.ext (h0₁.trans h0₂.symm) (by rw [hderiv_eq])
  rw [hinit, ← heq₂] at heq₁
  exact congrArg Prod.fst (congrFun heq₁ s)

end Uniqueness

/-! ### Finite-sum retracting parabolic supersolutions -/

section RetractingSupersolutions

/-- Finite sum of shifted minimal-speed Fisher--KPP planar traveling fronts along directions in
`S`, multiplied by `2`: `v^T(t, x) = 2 ∑_{e' ∈ S} φ(⟪x, e'⟫ - c* (t - T) + R / 2)`. -/
def retractingFrontSum (f : ℝ → ℝ) {N : ℕ} (S : Finset (EuclideanSpace ℝ (Fin N)))
    (R T t : ℝ) (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  2 * ∑ e' ∈ S, kppFront f (⟪x, e'⟫_ℝ - kppMinimalSpeed f * (t - T) + R / 2)

theorem retractingFrontSum_def (f : ℝ → ℝ) {N : ℕ} (S : Finset (EuclideanSpace ℝ (Fin N)))
    (R T t : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    retractingFrontSum f S R T t x =
      2 * ∑ e' ∈ S, kppFront f (⟪x, e'⟫_ℝ - kppMinimalSpeed f * (t - T) + R / 2) := by
  rfl

private theorem kppExt_sum_le {f : ℝ → ℝ} (hf : IsFisherKPP f) {ι : Type*} (S : Finset ι)
    (g : ι → ℝ) (hg : ∀ i ∈ S, 0 ≤ g i) :
    kppExt f (∑ i ∈ S, g i) ≤ ∑ i ∈ S, kppExt f (g i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [hf.map_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have ha_nn : 0 ≤ g a := hg a (Finset.mem_insert_self a s)
    have hs_nn : 0 ≤ ∑ i ∈ s, g i :=
      Finset.sum_nonneg fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    have ih' := ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    exact (hf.kppExt_add_le ha_nn hs_nn).trans (add_le_add le_rfl ih')

private theorem laplacian_finset_sum {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {ι : Type*} (S : Finset ι) (g : ι → E → ℝ) (x : E)
    (hg : ∀ i ∈ S, ContDiffAt ℝ 2 (g i) x) :
    Δ (fun y ↦ ∑ i ∈ S, g i y) x = ∑ i ∈ S, Δ (g i) x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hcd_a : ContDiffAt ℝ 2 (g a) x := hg a (Finset.mem_insert_self a s)
    have hcd_s : ContDiffAt ℝ 2 (fun y ↦ ∑ i ∈ s, g i y) x :=
      ContDiffAt.sum fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    have hfun : (fun y ↦ ∑ i ∈ insert a s, g i y) = g a + (fun y ↦ ∑ i ∈ s, g i y) :=
      funext fun y ↦ Finset.sum_insert ha
    rw [hfun, hcd_a.laplacian_add hcd_s, Finset.sum_insert ha,
      ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)]

private theorem planar_wave_pde {f : ℝ → ℝ} (hf : IsFisherKPP f) {N : ℕ}
    {e' : EuclideanSpace ℝ (Fin N)} (he' : ‖e'‖ = 1) (R T t : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    deriv (fun s ↦ kppFront f (⟪x, e'⟫_ℝ - kppMinimalSpeed f * (s - T) + R / 2)) t -
      Δ (fun y ↦ kppFront f (⟪y, e'⟫_ℝ - kppMinimalSpeed f * (t - T) + R / 2)) x =
      kppExt f (kppFront f (⟪x, e'⟫_ℝ - kppMinimalSpeed f * (t - T) + R / 2)) := by
  set φ := kppFront f
  set c := kppMinimalSpeed f
  set θ := ⟪x, e'⟫_ℝ - c * (t - T) + R / 2
  have hφ : IsTravelingFront f c φ := isTravelingFront_kppFront hf
  have htime_inner : HasDerivAt (fun s ↦ ⟪x, e'⟫_ℝ - c * (s - T) + R / 2) (-c) t := by
    have h2 : HasDerivAt (fun s ↦ c * (s - T)) (c * 1) t :=
      ((hasDerivAt_id t).sub_const T).const_mul c
    simpa using ((hasDerivAt_const t _).sub h2).add_const (R / 2)
  have htime : deriv (fun s ↦ φ (⟪x, e'⟫_ℝ - c * (s - T) + R / 2)) t = -c * deriv φ θ := by
    simpa [Function.comp_def, mul_comm] using
      ((hφ.differentiable θ).hasDerivAt.comp t htime_inner).deriv
  let q : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ ⟪y, e'⟫_ℝ - c * (t - T) + R / 2
  have hq_eq : q = fun y ↦ innerSL ℝ e' y + (-c * (t - T) + R / 2) := funext fun y ↦ by
    simp only [q, innerSL_apply_apply, real_inner_comm]; ring
  have hq_cd : ContDiff ℝ 2 q := by rw [hq_eq]; exact (innerSL ℝ e').contDiff.add contDiff_const
  have hq_fderiv : fderiv ℝ q = fun _ ↦ innerSL ℝ e' := funext fun y ↦ by
    rw [hq_eq]; exact ((innerSL ℝ e').hasFDerivAt.add_const _).fderiv
  have hq_grad : ∇ q x = e' := by
    apply ext_inner_right ℝ; intro v
    rw [inner_gradient_left, hq_fderiv, innerSL_apply_apply, real_inner_comm]
  have hq_lap : Δ q x = 0 := by
    rw [TauCeti.laplacian_eq_traceL, hq_fderiv, fderiv_const_apply]
    simp
  have hlap : Δ (fun y ↦ φ (⟪y, e'⟫_ℝ - c * (t - T) + R / 2)) x = deriv (deriv φ) θ := by
    change Δ (φ ∘ q) x = deriv (deriv φ) θ
    rw [hφ.contDiff.contDiffAt.laplacian_comp hq_cd.contDiffAt, hq_grad, he', hq_lap]
    simp [q, θ]
  rw [htime, hlap]
  linarith [hφ.ode θ]

/-- Joint `C²` regularity of `retractingFrontSum` on `ℝ × ℝ^N`. -/
theorem contDiff_retractingFrontSum {f : ℝ → ℝ} (hf : IsFisherKPP f) {N : ℕ}
    (S : Finset (EuclideanSpace ℝ (Fin N))) (R T : ℝ) :
    ContDiff ℝ 2
      (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦ retractingFrontSum f S R T p.1 p.2) := by
  have hφ : ContDiff ℝ 2 (kppFront f) := (isTravelingFront_kppFront hf).contDiff
  have hsum : ContDiff ℝ 2 (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦
      ∑ e' ∈ S, kppFront f (⟪p.2, e'⟫_ℝ - kppMinimalSpeed f * (p.1 - T) + R / 2)) := by
    refine ContDiff.sum fun e' _ ↦ hφ.comp ?_
    have hlin : ContDiff ℝ 2 (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦ ⟪p.2, e'⟫_ℝ) := by
      rw [show (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦ ⟪p.2, e'⟫_ℝ) =
          fun p ↦ innerSL ℝ e' p.2 from funext fun p ↦ by
            simp [innerSL_apply_apply, real_inner_comm]]
      exact (innerSL ℝ e').contDiff.comp contDiff_snd
    exact (hlin.sub (contDiff_const.mul (contDiff_fst.sub contDiff_const))).add contDiff_const
  simpa [retractingFrontSum_def] using contDiff_const.mul hsum

/-- Strict positivity of `retractingFrontSum` whenever `S` is nonempty. -/
theorem retractingFrontSum_pos {f : ℝ → ℝ} (hf : IsFisherKPP f) {N : ℕ}
    {S : Finset (EuclideanSpace ℝ (Fin N))} (hS : S.Nonempty) (R T t : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    0 < retractingFrontSum f S R T t x := by
  rw [retractingFrontSum_def]
  exact mul_pos two_pos (Finset.sum_pos (fun e' _ ↦ (kppFront_mem_Ioo hf _).1) hS)

/-- Uniform upper bound `retractingFrontSum < 2 * S.card` whenever `S` is nonempty. -/
theorem retractingFrontSum_lt_two_mul_card {f : ℝ → ℝ} (hf : IsFisherKPP f) {N : ℕ}
    {S : Finset (EuclideanSpace ℝ (Fin N))} (hS : S.Nonempty) (R T t : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    retractingFrontSum f S R T t x < 2 * (S.card : ℝ) := by
  rw [retractingFrontSum_def]
  have hsum : ∑ e' ∈ S, kppFront f (⟪x, e'⟫_ℝ - kppMinimalSpeed f * (t - T) + R / 2) <
      ∑ _ ∈ S, (1 : ℝ) :=
    Finset.sum_lt_sum_of_nonempty hS fun e' _ ↦ (kppFront_mem_Ioo hf _).2
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
  linarith

/-- Parabolic supersolution inequality for `retractingFrontSum` when every direction in `S` is a
unit vector. -/
theorem kppExt_le_deriv_sub_laplacian_retractingFrontSum {f : ℝ → ℝ} (hf : IsFisherKPP f)
    {N : ℕ} {S : Finset (EuclideanSpace ℝ (Fin N))} (hS : ∀ e' ∈ S, ‖e'‖ = 1)
    (R T t : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    kppExt f (retractingFrontSum f S R T t x) ≤
      deriv (fun s ↦ retractingFrontSum f S R T s x) t -
        Δ (retractingFrontSum f S R T t) x := by
  let w : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N) → ℝ :=
    fun e' s y ↦ kppFront f (⟪y, e'⟫_ℝ - kppMinimalSpeed f * (s - T) + R / 2)
  have hφ : IsTravelingFront f (kppMinimalSpeed f) (kppFront f) := isTravelingFront_kppFront hf
  have hw_time : ∀ e' ∈ S, DifferentiableAt ℝ (fun s ↦ w e' s x) t := fun e' _ ↦
    (hφ.differentiable _).comp t (((differentiableAt_const _).sub
      ((differentiableAt_id.sub (differentiableAt_const T)).const_mul _)).add
      (differentiableAt_const _))
  have hw_space : ∀ e' ∈ S, ContDiffAt ℝ 2 (fun y ↦ w e' t y) x := fun e' _ ↦ by
    have hlin : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin N) ↦ ⟪y, e'⟫_ℝ) := by
      rw [show (fun y : EuclideanSpace ℝ (Fin N) ↦ ⟪y, e'⟫_ℝ) = fun y ↦ innerSL ℝ e' y from
        funext fun y ↦ by simp [innerSL_apply_apply, real_inner_comm]]
      exact (innerSL ℝ e').contDiff
    exact hφ.contDiff.contDiffAt.comp x
      ((hlin.sub contDiff_const).add contDiff_const).contDiffAt
  have hdt : deriv (fun s ↦ retractingFrontSum f S R T s x) t =
      2 * ∑ e' ∈ S, deriv (fun s ↦ w e' s x) t := by
    change deriv (fun s ↦ (2 : ℝ) * ∑ e' ∈ S, w e' s x) t = _
    rw [deriv_const_mul _ (DifferentiableAt.fun_sum hw_time), deriv_fun_sum hw_time]
  have hlap : Δ (retractingFrontSum f S R T t) x = 2 * ∑ e' ∈ S, Δ (fun y ↦ w e' t y) x := by
    rw [show retractingFrontSum f S R T t = (2 : ℝ) • fun y ↦ ∑ e' ∈ S, w e' t y from
        funext fun y ↦ by simp [retractingFrontSum_def, w],
      laplacian_smul (2 : ℝ) (ContDiffAt.sum hw_space), smul_eq_mul,
      laplacian_finset_sum S (fun e' y ↦ w e' t y) x hw_space]
  have hdiff : deriv (fun s ↦ retractingFrontSum f S R T s x) t -
      Δ (retractingFrontSum f S R T t) x = 2 * ∑ e' ∈ S, kppExt f (w e' t x) := by
    rw [hdt, hlap, ← mul_sub, ← Finset.sum_sub_distrib]
    exact congrArg (2 * ·)
      (Finset.sum_congr rfl fun e' he' ↦ planar_wave_pde hf (hS e' he') R T t x)
  rw [hdiff, retractingFrontSum_def]
  have hsum_nn : 0 ≤ ∑ e' ∈ S, w e' t x :=
    Finset.sum_nonneg fun e' _ ↦ (kppFront_mem_Ioo hf _).1.le
  have hsub1 : kppExt f (2 * ∑ e' ∈ S, w e' t x) ≤
      kppExt f (∑ e' ∈ S, w e' t x) + kppExt f (∑ e' ∈ S, w e' t x) := by
    rw [two_mul]; exact hf.kppExt_add_le hsum_nn hsum_nn
  have hsub2 : kppExt f (∑ e' ∈ S, w e' t x) ≤ ∑ e' ∈ S, kppExt f (w e' t x) :=
    kppExt_sum_le hf S (fun e' ↦ w e' t x) fun e' _ ↦ (kppFront_mem_Ioo hf _).1.le
  linarith

/-- **Existence of finite-sum retracting parabolic supersolutions (`lem:super`).**
For any dimension `N > 0`, Fisher--KPP nonlinearity `f`, speed `c > kppMinimalSpeed f`, and
threshold `lam > 0`, there exist `R > 0` and a family `v` indexed by `T > 0` of `C²`, strictly
positive parabolic supersolutions to `∂ₜ v - Δ v ≥ kppExt f v` on `ℝ × ℝ^N` satisfying
`1 ≤ v T 0 x` whenever `R + c * T ≤ ‖x‖` and `v T t 0 < lam` for all `t ∈ [0, T]`. -/
theorem exists_retracting_finite_front_sum {N : ℕ} (hN : 0 < N) {f : ℝ → ℝ} (hf : IsFisherKPP f)
    {c lam : ℝ} (hc : kppMinimalSpeed f < c) (hlam : 0 < lam) :
    ∃ R > 0, ∃ v : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → ℝ,
      ∀ T > 0,
        ContDiff ℝ 2 (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦ v T p.1 p.2) ∧
        (∀ t x, 0 < v T t x) ∧
        (∀ t x, kppExt f (v T t x) ≤
          deriv (fun s ↦ v T s x) t - Laplacian.laplacian (v T t) x) ∧
        (∀ x, R + c * T ≤ ‖x‖ → 1 ≤ v T 0 x) ∧
        (∀ t ∈ Icc 0 T, v T t 0 < lam) := by
  classical
  set cstar := kppMinimalSpeed f
  have hcstar_pos : 0 < cstar := hf.minimalSpeed_pos
  have hc_pos : 0 < c := hcstar_pos.trans hc
  set ε := min (1 / 4 : ℝ) ((c - cstar) / (2 * c))
  have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos (sub_pos.mpr hc) (by positivity))
  have hε_lt : ε < 1 / 2 := (min_le_left _ _).trans_lt (by norm_num)
  have hε_speed : cstar < (1 - ε) * c := by
    have h1 : ε ≤ (c - cstar) / (2 * c) := min_le_right _ _
    have h2 : ε * c ≤ (c - cstar) / 2 := by
      have := mul_le_mul_of_nonneg_right h1 hc_pos.le
      rwa [div_mul_eq_mul_div, mul_div_mul_right _ _ hc_pos.ne'] at this
    linarith
  obtain ⟨S₀, hS₀_sub, hS₀_fin, hS₀_cov⟩ :=
    (isCompact_sphere (0 : EuclideanSpace ℝ (Fin N)) 1).finite_cover_balls hε_pos
  let S : Finset (EuclideanSpace ℝ (Fin N)) := hS₀_fin.toFinset
  have hS_unit : ∀ e' ∈ S, ‖e'‖ = 1 := fun e' he' ↦ by
    simpa [Metric.mem_sphere] using hS₀_sub (hS₀_fin.mem_toFinset.mp he')
  have hS_net : ∀ e : EuclideanSpace ℝ (Fin N), ‖e‖ = 1 → ∃ e' ∈ S, ‖e - e'‖ < ε := by
    intro e he
    have hmem := hS₀_cov (by simpa [Metric.mem_sphere] using he)
    simp only [mem_iUnion, Metric.mem_ball] at hmem
    obtain ⟨e', he', hdist⟩ := hmem
    exact ⟨e', hS₀_fin.mem_toFinset.mpr he', by simpa [dist_eq_norm] using hdist⟩
  have hS_ne : S.Nonempty := by
    obtain ⟨e', he', -⟩ := hS_net (EuclideanSpace.single ⟨0, hN⟩ 1) (by simp)
    exact ⟨e', he'⟩
  have hcard_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS_ne.card_pos
  have hev := (tendsto_kppFront_atTop hf).eventually
    (Iio_mem_nhds (by positivity : 0 < lam / (2 * (S.card : ℝ))))
  rw [eventually_atTop] at hev
  obtain ⟨M, hM⟩ := hev
  set R := 2 * max M 1
  have hR_pos : 0 < R := by linarith [le_max_right M 1]
  have hR_front : kppFront f (R / 2) < lam / (2 * (S.card : ℝ)) :=
    hM _ (by dsimp only [R]; linarith [le_max_left M 1])
  refine ⟨R, hR_pos, fun T ↦ retractingFrontSum f S R T, fun T hT ↦ ?_⟩
  refine ⟨contDiff_retractingFrontSum hf S R T,
    fun t x ↦ retractingFrontSum_pos hf hS_ne R T t x,
    fun t x ↦ kppExt_le_deriv_sub_laplacian_retractingFrontSum hf hS_unit R T t x, ?_, ?_⟩
  · intro x hx
    have hx_pos : 0 < ‖x‖ := by nlinarith
    let e : EuclideanSpace ℝ (Fin N) := -(‖x‖⁻¹ • x)
    have he : ‖e‖ = 1 := by simp [e, norm_smul, inv_mul_cancel₀ hx_pos.ne']
    obtain ⟨e', he'S, hdist⟩ := hS_net e he
    have hinner_e : ⟪x, e⟫_ℝ = -‖x‖ := by
      dsimp only [e]
      rw [inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [hx_pos.ne']
    have hinner_diff : ⟪x, e' - e⟫_ℝ ≤ ε * ‖x‖ := by
      have hnorm : ‖e' - e‖ < ε := by rwa [norm_sub_rev]
      nlinarith [real_inner_le_norm x (e' - e), norm_nonneg x]
    have hinner_le : ⟪x, e'⟫_ℝ ≤ (ε - 1) * ‖x‖ := by
      have : ⟪x, e'⟫_ℝ = ⟪x, e' - e⟫_ℝ + ⟪x, e⟫_ℝ := by rw [inner_sub_right]; ring
      linarith
    have harg_neg : ⟪x, e'⟫_ℝ - cstar * (0 - T) + R / 2 < 0 := by
      have h1 := mul_le_mul_of_nonpos_left hx (by linarith : ε - 1 ≤ 0)
      have h2 := mul_neg_of_neg_of_pos (by linarith : ε - 1 / 2 < 0) hR_pos
      have h3 := mul_neg_of_neg_of_pos (by linarith : cstar - (1 - ε) * c < 0) hT
      linarith
    have hterm : 1 / 2 ≤ kppFront f (⟪x, e'⟫_ℝ - cstar * (0 - T) + R / 2) :=
      kppFront_zero hf ▸ (strictAnti_kppFront hf harg_neg).le
    have hsum_ge : kppFront f (⟪x, e'⟫_ℝ - cstar * (0 - T) + R / 2) ≤
        ∑ e'' ∈ S, kppFront f (⟪x, e''⟫_ℝ - cstar * (0 - T) + R / 2) :=
      Finset.single_le_sum (f := fun e'' ↦ kppFront f (⟪x, e''⟫_ℝ - cstar * (0 - T) + R / 2))
        (fun e'' _ ↦ (kppFront_mem_Ioo hf _).1.le) he'S
    dsimp only
    rw [retractingFrontSum_def]
    linarith
  · intro t ht
    dsimp only
    rw [retractingFrontSum_def]
    have hterm : ∀ e' ∈ S,
        kppFront f (⟪(0 : EuclideanSpace ℝ (Fin N)), e'⟫_ℝ - cstar * (t - T) + R / 2) <
          lam / (2 * (S.card : ℝ)) := fun e' _ ↦
      ((strictAnti_kppFront hf).antitone (by rw [inner_zero_left]; nlinarith [ht.2, hcstar_pos])
        ).trans_lt hR_front
    have hsum := Finset.sum_lt_sum_of_nonempty hS_ne hterm
    simp only [Finset.sum_const, nsmul_eq_mul] at hsum
    have hmul : 2 * ((S.card : ℝ) * (lam / (2 * (S.card : ℝ)))) = lam := by
      field_simp [hcard_pos.ne']
    linarith

end RetractingSupersolutions

/-! ### Non-vacuity witness -/

section Witness

/-- Concrete non-vacuity witness on the classical logistic reaction `s ↦ s * (1 - s)`: the
canonical traveling front has speed `2`, takes value `1 / 2` at `0`, and yields retracting
finite-sum parabolic supersolutions in `ℝ²` for speed `3 > 2` and threshold `1 / 10`. -/
theorem logistic_travelingFront_and_retractingSum_witness :
    IsTravelingFront (fun s : ℝ ↦ s * (1 - s)) 2 (kppFront (fun s : ℝ ↦ s * (1 - s))) ∧
      kppFront (fun s : ℝ ↦ s * (1 - s)) 0 = 1 / 2 ∧
      ∃ R > 0, ∃ v : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ,
        ∀ T > 0,
          ContDiff ℝ 2 (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ v T p.1 p.2) ∧
          (∀ t x, 0 < v T t x) ∧
          (∀ t x, kppExt (fun s : ℝ ↦ s * (1 - s)) (v T t x) ≤
            deriv (fun s ↦ v T s x) t - Laplacian.laplacian (v T t) x) ∧
          (∀ x, R + 3 * T ≤ ‖x‖ → 1 ≤ v T 0 x) ∧
          (∀ t ∈ Icc 0 T, v T t 0 < 1 / 10) := by
  have hf := isFisherKPP_logistic
  have hspeed := kppMinimalSpeed_logistic
  refine ⟨?_, kppFront_zero hf, ?_⟩
  · simpa [hspeed] using isTravelingFront_kppFront hf
  · exact exists_retracting_finite_front_sum (N := 2) (by norm_num) hf
      (by rw [hspeed]; norm_num) (by norm_num)

end Witness

end PDE

end TauCeti
