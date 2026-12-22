/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Convex.ParametricStability.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quasi-Subdifferentials, Hölder Growth, and Kiwiel–Hu Subgradient Bounds

Foundational theory for nonsmooth quasiconvex optimization on real inner product and metric
spaces:

1. **Strict-sublevel characterization of quasiconvexity**
   (`Convex.quasiconvexOn_iff_convex_lt`, `Convex.quasiconvexOn_univ_iff_convex_lt`): equivalence
   between Mathlib's non-strict sublevel convexity `QuasiconvexOn ℝ s f` and convexity of all
   strict sublevels `{x ∈ s | f x < r}`.
2. **Greenberg–Pierskalla / Plastria quasi-subdifferential** (`Optimization.quasiSubdiff`):
   `{g | ∀ w', f w' < f w → ⟪g, w' - w⟫_ℝ ≤ 0}`, together with cone closure, convexity, and
   closedness.
3. **Optimal value helpers and upper Hölder growth condition** (`Optimization.HasHolderGrowth`):
   the upper Hölder bound `f w - sInf (f '' Ω) ≤ L * dist(w, Optimization.argminOn Ω f)^p`
   (`p, L > 0`, `(Optimization.argminOn Ω f).Nonempty`), together with strict-sublevel ball
   inclusions.
4. **Kiwiel (2001) Lemma 6 and Hu–Yu–Li (2016) Lemma 2.4**
   (`Optimization.inner_sub_div_norm_ge_of_closedBall_subset_sublevel`,
   `Optimization.inner_sub_div_norm_ge_of_ball_subset_sublevel`,
   `Optimization.IsUnitNoisyQuasiSubgrad`, `Optimization.ae_inner_sub_ge_of_hasHolderGrowth`,
   `Optimization.le_condExp_inner_sub_of_hasHolderGrowth`): deterministic and stochastic lower
   bounds on `⟪g / ‖g‖, w - w^*⟫` from sublevel ball inclusions and upper Hölder growth.
5. **Radial power examples** (`c * ‖w‖ ^ p`), establishing quasiconvexity, upper Hölder growth,
   and radial quasi-subgradients.

## Main declarations

* `Convex.quasiconvexOn_iff_convex_lt`, `Convex.quasiconvexOn_univ_iff_convex_lt`
* `Optimization.quasiSubdiff`, `Optimization.quasiSubdiff_def`, `Optimization.mem_quasiSubdiff_iff`,
  `Optimization.zero_mem_quasiSubdiff`, `Optimization.smul_mem_quasiSubdiff`,
  `Optimization.convex_quasiSubdiff`, `Optimization.isClosed_quasiSubdiff`
* `Optimization.isMinOn_of_mem_argminOn`, `Optimization.eq_of_mem_argminOn`,
  `Optimization.bddBelow_image_of_nonempty_argminOn`, `Optimization.sInf_image_eq_of_mem_argminOn`,
  `Optimization.sInf_image_le_of_mem`
* `Optimization.HasHolderGrowth`, `Optimization.hasHolderGrowth_def`,
  `Optimization.hasHolderGrowth_iff`, `Optimization.HasHolderGrowth.nonempty_argminOn`,
  `Optimization.HasHolderGrowth.pos_exp`, `Optimization.HasHolderGrowth.pos_const`,
  `Optimization.HasHolderGrowth.sub_sInf_le`, `Optimization.HasHolderGrowth.sub_sInf_le_dist`,
  `Optimization.HasHolderGrowth.closedBall_subset_strictSublevel`,
  `Optimization.HasHolderGrowth.ball_subset_strictSublevel`
* `Optimization.inner_sub_div_norm_ge_of_closedBall_subset_sublevel`,
  `Optimization.inner_sub_div_norm_ge_of_ball_subset_sublevel`,
  `Optimization.inner_sub_ge_of_mem_quasiSubdiff_of_hasHolderGrowth`
* `Optimization.IsUnitNoisyQuasiSubgrad`, `Optimization.isUnitNoisyQuasiSubgrad_def`,
  `Optimization.isUnitNoisyQuasiSubgrad_iff`,
  `Optimization.isUnitNoisyQuasiSubgrad_iff_ae_mem_quasiSubdiff`,
  `Optimization.ae_inner_sub_ge_of_hasHolderGrowth`,
  `Optimization.le_condExp_inner_sub_of_hasHolderGrowth`
* `Optimization.quasiconvexOn_const_mul_norm_rpow`,
  `Optimization.hasHolderGrowth_const_mul_norm_rpow`,
  `Optimization.inv_norm_smul_mem_quasiSubdiff_norm_rpow`

## References

* Matteo Cacciola, Antonio Frangioni, Masoud Asgharian, Alireza Ghaffari, Vahid Partovi Nia, *On
  the Convergence of Stochastic Gradient Descent in Low-precision Number Formats*,
  arXiv:2301.01651 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open PaperLib.Optimization (argminOn mem_argminOn_iff)
open scoped InnerProductSpace

namespace Convex

section StrictSublevel

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- A real-valued function `f : E → ℝ` is quasiconvex on `s` if and only if `s` is convex and
every strict sublevel `{x ∈ s | f x < r}` is convex. -/
theorem quasiconvexOn_iff_convex_lt {s : Set E} {f : E → ℝ} :
    QuasiconvexOn ℝ s f ↔ Convex ℝ s ∧ ∀ r : ℝ, Convex ℝ {x ∈ s | f x < r} := by
  refine ⟨fun hf ↦ ⟨hf.convex, hf.convex_lt⟩, ?_⟩
  rintro ⟨hs, hlt⟩
  rw [quasiconvexOn_iff_le_max]
  refine ⟨hs, fun x hx y hy a b ha hb hab ↦ ?_⟩
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  have hmem := hlt (max (f x) (f y) + ε)
    ⟨hx, (le_max_left _ _).trans_lt (lt_add_of_pos_right _ hε)⟩
    ⟨hy, (le_max_right _ _).trans_lt (lt_add_of_pos_right _ hε)⟩ ha hb hab
  exact hmem.2

/-- A real-valued function `f : E → ℝ` is quasiconvex on `Set.univ` if and only if every strict
sublevel `{x | f x < r}` is convex. -/
theorem quasiconvexOn_univ_iff_convex_lt {f : E → ℝ} :
    QuasiconvexOn ℝ Set.univ f ↔ ∀ r : ℝ, Convex ℝ {x | f x < r} := by
  rw [quasiconvexOn_iff_convex_lt]
  simp only [convex_univ, mem_univ, true_and]

end StrictSublevel

end Convex

namespace Optimization

/-! ### Quasi-subdifferentials -/

section QuasiSubdiff

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The Greenberg–Pierskalla / Plastria quasi-subdifferential of `f : H → ℝ` at `w : H`,
consisting of vectors `g` satisfying `⟪g, w' - w⟫_ℝ ≤ 0` for all `w'` with `f w' < f w`. -/
def quasiSubdiff (f : H → ℝ) (w : H) : Set H :=
  {g : H | ∀ w' : H, f w' < f w → ⟪g, w' - w⟫_ℝ ≤ 0}

/-- Definitional expansion of `Optimization.quasiSubdiff`. -/
theorem quasiSubdiff_def (f : H → ℝ) (w : H) :
    quasiSubdiff f w = {g : H | ∀ w' : H, f w' < f w → ⟪g, w' - w⟫_ℝ ≤ 0} := by rfl

/-- Membership characterization for `Optimization.quasiSubdiff`. -/
theorem mem_quasiSubdiff_iff {f : H → ℝ} {w g : H} :
    g ∈ quasiSubdiff f w ↔ ∀ w' : H, f w' < f w → ⟪g, w' - w⟫_ℝ ≤ 0 := by rfl

/-- Zero always belongs to the quasi-subdifferential. -/
theorem zero_mem_quasiSubdiff (f : H → ℝ) (w : H) : (0 : H) ∈ quasiSubdiff f w := by
  intro w' _
  simp only [inner_zero_left, le_refl]

/-- Positive scalar homogeneity of `Optimization.quasiSubdiff`. -/
theorem smul_mem_quasiSubdiff {f : H → ℝ} {w g : H} {c : ℝ}
    (hc : 0 ≤ c) (hg : g ∈ quasiSubdiff f w) : c • g ∈ quasiSubdiff f w := by
  intro w' hw'
  rw [real_inner_smul_left]
  exact mul_nonpos_of_nonneg_of_nonpos hc (hg w' hw')

/-- The quasi-subdifferential `quasiSubdiff f w` is a convex cone (in particular convex). -/
theorem convex_quasiSubdiff (f : H → ℝ) (w : H) : Convex ℝ (quasiSubdiff f w) := by
  intro g₁ hg₁ g₂ hg₂ a b ha hb _ w' hw'
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha (hg₁ w' hw'))
    (mul_nonpos_of_nonneg_of_nonpos hb (hg₂ w' hw'))

/-- The quasi-subdifferential `quasiSubdiff f w` is norm-closed. -/
theorem isClosed_quasiSubdiff (f : H → ℝ) (w : H) : IsClosed (quasiSubdiff f w) := by
  have heq : quasiSubdiff f w =
      ⋂ (w' : {u : H // f u < f w}), {g : H | ⟪g, w'.val - w⟫_ℝ ≤ 0} := by
    ext g
    simp only [mem_quasiSubdiff_iff, mem_iInter, mem_ofPred_eq, Subtype.forall]
  rw [heq]
  refine isClosed_iInter fun w' ↦ isClosed_le ?_ continuous_const
  exact continuous_id.inner continuous_const

end QuasiSubdiff

/-! ### Optimal sets and Hölder growth condition -/

section HolderGrowth

variable {E : Type*}

/-- Every point of `Optimization.argminOn Ω f` minimizes `f` on `Ω`. -/
theorem isMinOn_of_mem_argminOn {f : E → ℝ} {Ω : Set E} {w : E} (hw : w ∈ argminOn Ω f) :
    IsMinOn f Ω w := hw.2

/-- All minimizers in `Optimization.argminOn Ω f` share the same objective value. -/
theorem eq_of_mem_argminOn {f : E → ℝ} {Ω : Set E} {w₁ w₂ : E}
    (hw₁ : w₁ ∈ argminOn Ω f) (hw₂ : w₂ ∈ argminOn Ω f) : f w₁ = f w₂ :=
  le_antisymm (hw₁.2 hw₂.1) (hw₂.2 hw₁.1)

/-- If `Optimization.argminOn Ω f` is nonempty, then `f '' Ω` is bounded below. -/
theorem bddBelow_image_of_nonempty_argminOn {f : E → ℝ} {Ω : Set E}
    (hne : (argminOn Ω f).Nonempty) : BddBelow (f '' Ω) := by
  obtain ⟨w, hw⟩ := hne
  exact ⟨f w, by rintro _ ⟨u, hu, rfl⟩; exact hw.2 hu⟩

/-- The infimum `sInf (f '' Ω)` equals `f w` at any minimizer `w ∈ Optimization.argminOn Ω f`. -/
theorem sInf_image_eq_of_mem_argminOn {f : E → ℝ} {Ω : Set E} {w : E}
    (hw : w ∈ argminOn Ω f) : sInf (f '' Ω) = f w := by
  apply le_antisymm
  · exact csInf_le (bddBelow_image_of_nonempty_argminOn ⟨w, hw⟩) ⟨w, hw.1, rfl⟩
  · refine le_csInf ⟨f w, w, hw.1, rfl⟩ ?_
    rintro _ ⟨u, hu, rfl⟩
    exact hw.2 hu

/-- If `Optimization.argminOn Ω f` is nonempty, then `sInf (f '' Ω) ≤ f w` for every `w ∈ Ω`. -/
theorem sInf_image_le_of_mem {f : E → ℝ} {Ω : Set E}
    (hne : (argminOn Ω f).Nonempty) {w : E} (hw : w ∈ Ω) : sInf (f '' Ω) ≤ f w := by
  obtain ⟨w₀, hw₀⟩ := hne
  rw [sInf_image_eq_of_mem_argminOn hw₀]
  exact hw₀.2 hw

variable [PseudoMetricSpace E]

/-- `f : E → ℝ` satisfies the upper Hölder growth condition of order `p > 0` and constant `L > 0`
relative to `Ω : Set E` (an upper bound on objective excess in terms of distance to the optimal
set, rather than a lower error-bound inequality) if `Optimization.argminOn Ω f` is nonempty and
`f w - sInf (f '' Ω) ≤ L * (Metric.infDist w (Optimization.argminOn Ω f)) ^ p` for all `w : E`.
-/
def HasHolderGrowth (f : E → ℝ) (Ω : Set E) (p L : ℝ) : Prop :=
  (argminOn Ω f).Nonempty ∧ 0 < p ∧ 0 < L ∧
    ∀ w : E, f w - sInf (f '' Ω) ≤ L * (Metric.infDist w (argminOn Ω f)) ^ p

/-- Definitional expansion of `Optimization.HasHolderGrowth`. -/
theorem hasHolderGrowth_def (f : E → ℝ) (Ω : Set E) (p L : ℝ) :
    HasHolderGrowth f Ω p L =
      ((argminOn Ω f).Nonempty ∧ 0 < p ∧ 0 < L ∧
        ∀ w : E, f w - sInf (f '' Ω) ≤ L * (Metric.infDist w (argminOn Ω f)) ^ p) := by rfl

/-- Characterization of `Optimization.HasHolderGrowth`. -/
theorem hasHolderGrowth_iff {f : E → ℝ} {Ω : Set E} {p L : ℝ} :
    HasHolderGrowth f Ω p L ↔
      (argminOn Ω f).Nonempty ∧ 0 < p ∧ 0 < L ∧
        ∀ w : E, f w - sInf (f '' Ω) ≤ L * (Metric.infDist w (argminOn Ω f)) ^ p := by rfl

/-- Nonemptiness of the optimal set from `Optimization.HasHolderGrowth`. -/
theorem HasHolderGrowth.nonempty_argminOn {f : E → ℝ} {Ω : Set E} {p L : ℝ}
    (hf : HasHolderGrowth f Ω p L) : (argminOn Ω f).Nonempty := hf.1

/-- Positivity of the exponent `p` from `Optimization.HasHolderGrowth`. -/
theorem HasHolderGrowth.pos_exp {f : E → ℝ} {Ω : Set E} {p L : ℝ}
    (hf : HasHolderGrowth f Ω p L) : 0 < p := hf.2.1

/-- Positivity of the constant `L` from `Optimization.HasHolderGrowth`. -/
theorem HasHolderGrowth.pos_const {f : E → ℝ} {Ω : Set E} {p L : ℝ}
    (hf : HasHolderGrowth f Ω p L) : 0 < L := hf.2.2.1

/-- Pointwise Hölder growth bound `f w - sInf (f '' Ω) ≤ L * (infDist w (argminOn Ω f)) ^ p`. -/
theorem HasHolderGrowth.sub_sInf_le {f : E → ℝ} {Ω : Set E} {p L : ℝ}
    (hf : HasHolderGrowth f Ω p L) (w : E) :
    f w - sInf (f '' Ω) ≤ L * (Metric.infDist w (argminOn Ω f)) ^ p := hf.2.2.2 w

/-- Distance-to-minimizer bound `f w - sInf (f '' Ω) ≤ L * (dist w w^*) ^ p` for any
`w^* ∈ argminOn Ω f`. -/
theorem HasHolderGrowth.sub_sInf_le_dist {f : E → ℝ} {Ω : Set E} {p L : ℝ}
    (hf : HasHolderGrowth f Ω p L) {w wStar : E} (hwStar : wStar ∈ argminOn Ω f) :
    f w - sInf (f '' Ω) ≤ L * (dist w wStar) ^ p := by
  refine (hf.sub_sInf_le w).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ hf.pos_const.le
  exact Real.rpow_le_rpow Metric.infDist_nonneg (Metric.infDist_le_dist_of_mem hwStar)
    hf.pos_exp.le

/-- If `sInf (f '' Ω) + L * M ^ p < f w`, then the closed ball `closedBall w^* M` lies inside
the strict sublevel `{w' | f w' < f w}`. -/
theorem HasHolderGrowth.closedBall_subset_strictSublevel {f : E → ℝ} {Ω : Set E} {p L : ℝ}
    (hf : HasHolderGrowth f Ω p L) {w wStar : E} (hwStar : wStar ∈ argminOn Ω f)
    {M : ℝ} (hfw : sInf (f '' Ω) + L * M ^ p < f w) :
    Metric.closedBall wStar M ⊆ {w' : E | f w' < f w} := by
  intro w' hw'
  have hdist : dist w' wStar ≤ M := Metric.mem_closedBall.mp hw'
  have h1 : f w' - sInf (f '' Ω) ≤ L * M ^ p := by
    refine (hf.sub_sInf_le_dist hwStar).trans ?_
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow dist_nonneg hdist hf.pos_exp.le) hf.pos_const.le
  change f w' < f w
  linarith

/-- If `sInf (f '' Ω) + L * M ^ p ≤ f w`, then the open ball `ball w^* M` lies inside the strict
sublevel `{w' | f w' < f w}`. -/
theorem HasHolderGrowth.ball_subset_strictSublevel {f : E → ℝ} {Ω : Set E} {p L : ℝ}
    (hf : HasHolderGrowth f Ω p L) {w wStar : E} (hwStar : wStar ∈ argminOn Ω f)
    {M : ℝ} (hfw : sInf (f '' Ω) + L * M ^ p ≤ f w) :
    Metric.ball wStar M ⊆ {w' : E | f w' < f w} := by
  intro w' hw'
  have hdist : dist w' wStar < M := Metric.mem_ball.mp hw'
  have hpow : (dist w' wStar) ^ p < M ^ p := Real.rpow_lt_rpow dist_nonneg hdist hf.pos_exp
  have h1 : f w' - sInf (f '' Ω) < L * M ^ p :=
    (hf.sub_sInf_le_dist hwStar).trans_lt (mul_lt_mul_of_pos_left hpow hf.pos_const)
  change f w' < f w
  linarith

end HolderGrowth

/-! ### Kiwiel (2001) Lemma 6 and Hu–Yu–Li (2016) Lemma 2.4 -/

section SublevelBounds

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Kiwiel (2001), Lemma 6 (closed ball form)**: if `closedBall w^* M` (`0 ≤ M`) lies in the
strict sublevel `{w' | f w' < f w}` and `g ∈ quasiSubdiff f w` is nonzero, then
`⟪w - w^*, ‖g‖⁻¹ • g⟫_ℝ ≥ M`. -/
theorem inner_sub_div_norm_ge_of_closedBall_subset_sublevel {f : H → ℝ} {w wStar g : H} {M : ℝ}
    (hM : 0 ≤ M) (hsub : Metric.closedBall wStar M ⊆ {w' : H | f w' < f w})
    (hg : g ∈ quasiSubdiff f w) (hg0 : g ≠ 0) :
    M ≤ ⟪w - wStar, (‖g‖⁻¹) • g⟫_ℝ := by
  have hgn : 0 < ‖g‖ := norm_pos_iff.mpr hg0
  let w' : H := wStar + (M / ‖g‖) • g
  have hw'_mem : w' ∈ Metric.closedBall wStar M := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hdiff : w' - wStar = (M / ‖g‖) • g := by simp only [w', add_sub_cancel_left]
    rw [hdiff, norm_smul, Real.norm_of_nonneg (div_nonneg hM hgn.le), div_mul_cancel₀ _ hgn.ne']
  have hin : ⟪g, w' - w⟫_ℝ ≤ 0 := hg w' (hsub hw'_mem)
  have heq : w' - w = (M / ‖g‖) • g - (w - wStar) := by
    simp only [w']
    abel
  rw [heq, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at hin
  have hmul : M * ‖g‖ ≤ ⟪w - wStar, g⟫_ℝ := by
    have hcalc : (M / ‖g‖) * ‖g‖ ^ 2 = M * ‖g‖ := by
      field_simp [hgn.ne']
    rw [real_inner_comm]
    linarith
  rw [real_inner_smul_right, ← div_eq_inv_mul, le_div_iff₀ hgn]
  exact hmul

/-- **Kiwiel (2001), Lemma 6 (open ball form)**: if `ball w^* M` (`0 < M`) lies in the strict
sublevel `{w' | f w' < f w}` and `g ∈ quasiSubdiff f w` is nonzero, then
`⟪w - w^*, ‖g‖⁻¹ • g⟫_ℝ ≥ M`. -/
theorem inner_sub_div_norm_ge_of_ball_subset_sublevel {f : H → ℝ} {w wStar g : H} {M : ℝ}
    (hM : 0 < M) (hsub : Metric.ball wStar M ⊆ {w' : H | f w' < f w})
    (hg : g ∈ quasiSubdiff f w) (hg0 : g ≠ 0) :
    M ≤ ⟪w - wStar, (‖g‖⁻¹) • g⟫_ℝ := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  by_cases hMε : M ≤ ε
  · have hsub0 : Metric.closedBall wStar 0 ⊆ {w' : H | f w' < f w} := by
      intro x hx
      rw [Metric.mem_closedBall] at hx
      exact hsub (Metric.mem_ball.mpr (hx.trans_lt hM))
    have h0 : 0 ≤ ⟪w - wStar, (‖g‖⁻¹) • g⟫_ℝ :=
      inner_sub_div_norm_ge_of_closedBall_subset_sublevel le_rfl hsub0 hg hg0
    linarith
  · push Not at hMε
    have hsub' : Metric.closedBall wStar (M - ε) ⊆ {w' : H | f w' < f w} :=
      (Metric.closedBall_subset_ball (sub_lt_self M hε)).trans hsub
    have hle := inner_sub_div_norm_ge_of_closedBall_subset_sublevel (sub_nonneg.mpr hMε.le)
      hsub' hg hg0
    linarith

/-- Deterministic/pointwise version of Hu–Yu–Li Lemma 2.4: if `f` satisfies Hölder growth with
parameters `(p, L)` relative to `Ω`, `w^* ∈ argminOn Ω f`, `sInf (f '' Ω) < f w`, and `g` is a
unit quasi-subgradient of `f` at `w`, then `((f w - sInf (f '' Ω)) / L) ^ (1 / p) ≤ ⟪g, w - w^*⟫_ℝ`.
-/
theorem inner_sub_ge_of_mem_quasiSubdiff_of_hasHolderGrowth {f : H → ℝ} {Ω : Set H} {p L : ℝ}
    (hf : HasHolderGrowth f Ω p L) {w wStar g : H} (hwStar : wStar ∈ argminOn Ω f)
    (hfw : sInf (f '' Ω) < f w) (hg : g ∈ quasiSubdiff f w) (hgn : ‖g‖ = 1) :
    ((f w - sInf (f '' Ω)) / L) ^ (1 / p) ≤ ⟪g, w - wStar⟫_ℝ := by
  let M : ℝ := ((f w - sInf (f '' Ω)) / L) ^ (1 / p)
  have hM : 0 < M := Real.rpow_pos_of_pos (div_pos (sub_pos.mpr hfw) hf.pos_const) _
  have hMp : sInf (f '' Ω) + L * M ^ p ≤ f w := by
    have hpow : M ^ p = (f w - sInf (f '' Ω)) / L := by
      simp only [M, ← Real.rpow_mul (div_nonneg (sub_nonneg.mpr hfw.le) hf.pos_const.le)]
      rw [one_div_mul_cancel hf.pos_exp.ne', Real.rpow_one]
    rw [hpow, mul_div_cancel₀ _ hf.pos_const.ne', add_sub_cancel]
  have hball := hf.ball_subset_strictSublevel hwStar hMp
  have hg0 : g ≠ 0 := fun h ↦ by simp only [h, norm_zero, zero_ne_one] at hgn
  have hkiw := inner_sub_div_norm_ge_of_ball_subset_sublevel hM hball hg hg0
  simpa only [hgn, inv_one, one_smul, real_inner_comm g (w - wStar)] using hkiw

section Stochastic

variable {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀}

/-- A random vector `g : Ω₀ → H` is a *unit noisy quasi-subgradient* of `f : H → ℝ` at `w : Ω₀ → H`
with respect to measure `P` if `‖g ω‖ = 1` almost surely and the strict sublevel
`{w' | f w' < f (w ω)}` is almost surely disjoint from `{w' | 0 < ⟪g ω, w' - w ω⟫_ℝ}`. -/
def IsUnitNoisyQuasiSubgrad (P : Measure Ω₀) (f : H → ℝ) (w g : Ω₀ → H) : Prop :=
  (∀ᵐ ω ∂P, ‖g ω‖ = 1) ∧
    P {ω : Ω₀ | ({w' : H | f w' < f (w ω)} ∩ {w' : H | 0 < ⟪g ω, w' - w ω⟫_ℝ}).Nonempty} = 0

/-- Definitional expansion of `Optimization.IsUnitNoisyQuasiSubgrad`. -/
theorem isUnitNoisyQuasiSubgrad_def (P : Measure Ω₀) (f : H → ℝ) (w g : Ω₀ → H) :
    IsUnitNoisyQuasiSubgrad P f w g =
      ((∀ᵐ ω ∂P, ‖g ω‖ = 1) ∧
        P {ω : Ω₀ |
          ({w' : H | f w' < f (w ω)} ∩ {w' : H | 0 < ⟪g ω, w' - w ω⟫_ℝ}).Nonempty} = 0) :=
  by rfl

/-- Characterization of `Optimization.IsUnitNoisyQuasiSubgrad`. -/
theorem isUnitNoisyQuasiSubgrad_iff {P : Measure Ω₀} {f : H → ℝ} {w g : Ω₀ → H} :
    IsUnitNoisyQuasiSubgrad P f w g ↔
      (∀ᵐ ω ∂P, ‖g ω‖ = 1) ∧
        P {ω : Ω₀ |
          ({w' : H | f w' < f (w ω)} ∩ {w' : H | 0 < ⟪g ω, w' - w ω⟫_ℝ}).Nonempty} = 0 :=
  by rfl

/-- Equivalence between `Optimization.IsUnitNoisyQuasiSubgrad` and almost-sure membership in
`Optimization.quasiSubdiff` with unit norm. -/
theorem isUnitNoisyQuasiSubgrad_iff_ae_mem_quasiSubdiff {P : Measure Ω₀} {f : H → ℝ}
    {w g : Ω₀ → H} :
    IsUnitNoisyQuasiSubgrad P f w g ↔ ∀ᵐ ω ∂P, ‖g ω‖ = 1 ∧ g ω ∈ quasiSubdiff f (w ω) := by
  rw [isUnitNoisyQuasiSubgrad_iff, eventually_and]
  refine and_congr_right fun _ ↦ ?_
  have heq : {ω : Ω₀ | ¬ g ω ∈ quasiSubdiff f (w ω)} =
      {ω : Ω₀ | ({w' : H | f w' < f (w ω)} ∩ {w' : H | 0 < ⟪g ω, w' - w ω⟫_ℝ}).Nonempty} := by
    ext ω
    simp only [mem_ofPred_eq, mem_quasiSubdiff_iff, not_forall, not_le, Set.Nonempty,
      mem_inter_iff, exists_prop]
  rw [ae_iff, heq]

/-- Almost-sure lower bound on `⟪g, w - w^*⟫_ℝ` for a unit noisy quasi-subgradient under Hölder
growth. -/
theorem ae_inner_sub_ge_of_hasHolderGrowth {P : Measure Ω₀} {f : H → ℝ} {Ω : Set H} {p L : ℝ}
    (hf : HasHolderGrowth f Ω p L) {wStar : H} (hwStar : wStar ∈ argminOn Ω f)
    {w g : Ω₀ → H} (hg : IsUnitNoisyQuasiSubgrad P f w g)
    (hfw : ∀ᵐ ω ∂P, sInf (f '' Ω) < f (w ω)) :
    ∀ᵐ ω ∂P, ((f (w ω) - sInf (f '' Ω)) / L) ^ (1 / p) ≤ ⟪g ω, w ω - wStar⟫_ℝ := by
  have hmem := isUnitNoisyQuasiSubgrad_iff_ae_mem_quasiSubdiff.mp hg
  filter_upwards [hmem, hfw] with ω ⟨hgn, hgq⟩ hgt
  exact inner_sub_ge_of_mem_quasiSubdiff_of_hasHolderGrowth hf hwStar hgt hgq hgn

/-- **Hu–Yu–Li (2016), Lemma 2.4 (conditional expectation form)**: for a unit noisy
quasi-subgradient `g` of `f` at an `m`-measurable random vector `w`, if `f (w ω) > inf_Ω f` a.e.,
then `((f (w ω) - inf_Ω f) / L) ^ (1 / p) ≤ E[⟪g, w - w^*⟫ | m]` almost surely. -/
theorem le_condExp_inner_sub_of_hasHolderGrowth {P : Measure Ω₀} [IsFiniteMeasure P]
    {m : MeasurableSpace Ω₀} (hm : m ≤ mΩ₀)
    {f : H → ℝ} {Ω : Set H} {p L : ℝ} (hf : HasHolderGrowth f Ω p L)
    {wStar : H} (hwStar : wStar ∈ argminOn Ω f) {w g : Ω₀ → H}
    (hg : IsUnitNoisyQuasiSubgrad P f w g)
    (hfw : ∀ᵐ ω ∂P, sInf (f '' Ω) < f (w ω))
    (hlhs_sm : StronglyMeasurable[m] (fun ω ↦ ((f (w ω) - sInf (f '' Ω)) / L) ^ (1 / p)))
    (hint : Integrable (fun ω ↦ ⟪g ω, w ω - wStar⟫_ℝ) P) :
    (fun ω ↦ ((f (w ω) - sInf (f '' Ω)) / L) ^ (1 / p)) ≤ᵐ[P]
      P[fun ω ↦ ⟪g ω, w ω - wStar⟫_ℝ | m] := by
  have hae := ae_inner_sub_ge_of_hasHolderGrowth hf hwStar hg hfw
  have hlhs_int : Integrable (fun ω ↦ ((f (w ω) - sInf (f '' Ω)) / L) ^ (1 / p)) P := by
    refine Integrable.mono' hint (hlhs_sm.mono hm).aestronglyMeasurable ?_
    filter_upwards [hae, hfw] with ω hle hgt
    have hnonneg : 0 ≤ ((f (w ω) - sInf (f '' Ω)) / L) ^ (1 / p) :=
      Real.rpow_nonneg (div_nonneg (sub_nonneg.mpr hgt.le) hf.pos_const.le) _
    rw [Real.norm_of_nonneg hnonneg]
    exact hle
  have hmono : P[fun ω ↦ ((f (w ω) - sInf (f '' Ω)) / L) ^ (1 / p) | m] ≤ᵐ[P]
      P[fun ω ↦ ⟪g ω, w ω - wStar⟫_ℝ | m] :=
    condExp_mono hlhs_int hint hae
  have heq : P[fun ω ↦ ((f (w ω) - sInf (f '' Ω)) / L) ^ (1 / p) | m] =ᵐ[P]
      fun ω ↦ ((f (w ω) - sInf (f '' Ω)) / L) ^ (1 / p) :=
    EventuallyEq.of_eq (condExp_of_stronglyMeasurable hm hlhs_sm hlhs_int)
  exact heq.symm.trans_le hmono

end Stochastic

end SublevelBounds

/-! ### Radial power examples -/

section RadialPower

/-- Every radial power function `x ↦ c * ‖x‖ ^ p` (`0 ≤ c`, `0 ≤ p`) is quasiconvex on any real
seminormed space. -/
theorem quasiconvexOn_const_mul_norm_rpow {H : Type*} [SeminormedAddCommGroup H] [NormedSpace ℝ H]
    {c p : ℝ} (hc : 0 ≤ c) (hp : 0 ≤ p) :
    QuasiconvexOn ℝ Set.univ (fun x : H ↦ c * ‖x‖ ^ p) := by
  have hnorm : QuasiconvexOn ℝ Set.univ (fun x : H ↦ ‖x‖) :=
    (convexOn_univ_norm (E := H)).quasiconvexOn
  have heq : (fun x : H ↦ c * ‖x‖ ^ p) = (fun t : ℝ ↦ c * (max t 0) ^ p) ∘ fun x : H ↦ ‖x‖ := by
    ext x
    simp only [Function.comp_apply, max_eq_left (norm_nonneg x)]
  rw [heq]
  refine hnorm.monotone_comp fun a b hab ↦ ?_
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (le_max_right _ _) (max_le_max_right 0 hab) hp) hc

/-- A radial power function `x ↦ c * ‖x‖ ^ p` (`0 < c`, `0 < p`) satisfies `HasHolderGrowth` on
any set `Ω` containing `0`, with exponent `p` and constant `c`. -/
theorem hasHolderGrowth_const_mul_norm_rpow {H : Type*} [NormedAddCommGroup H] {Ω : Set H}
    (h0 : (0 : H) ∈ Ω) {c p : ℝ} (hc : 0 < c) (hp : 0 < p) :
    HasHolderGrowth (fun x : H ↦ c * ‖x‖ ^ p) Ω p c := by
  have hmin : (0 : H) ∈ argminOn Ω (fun x : H ↦ c * ‖x‖ ^ p) := by
    refine ⟨h0, fun y _ ↦ ?_⟩
    simp only [norm_zero, Real.zero_rpow hp.ne', mul_zero]
    exact mul_nonneg hc.le (Real.rpow_nonneg (norm_nonneg y) p)
  have hargmin : argminOn Ω (fun x : H ↦ c * ‖x‖ ^ p) = {0} := by
    ext y
    simp only [mem_argminOn_iff, mem_singleton_iff]
    refine ⟨fun hy ↦ ?_, fun hy ↦ hy ▸ hmin⟩
    have hle := hy.2 0 h0
    simp only [norm_zero, Real.zero_rpow hp.ne', mul_zero] at hle
    have hpow : ‖y‖ ^ p ≤ 0 := nonpos_of_mul_nonpos_right hle hc
    have hnorm0 : ‖y‖ = 0 := by
      by_contra hne
      have hpos : 0 < ‖y‖ ^ p :=
        Real.rpow_pos_of_pos (lt_of_le_of_ne (norm_nonneg y) (Ne.symm hne)) p
      linarith
    exact norm_eq_zero.mp hnorm0
  have hinf : sInf ((fun x : H ↦ c * ‖x‖ ^ p) '' Ω) = 0 := by
    rw [sInf_image_eq_of_mem_argminOn hmin, norm_zero, Real.zero_rpow hp.ne', mul_zero]
  refine ⟨⟨0, hmin⟩, hp, hc, fun w ↦ ?_⟩
  rw [hinf, sub_zero, hargmin, Metric.infDist_singleton, dist_zero_right]

/-- The normalized radial vector `‖w‖⁻¹ • w` belongs to the quasi-subdifferential of
`x ↦ c * ‖x‖ ^ p` (`0 < c`, `0 < p`) at `w`. -/
theorem inv_norm_smul_mem_quasiSubdiff_norm_rpow {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {c p : ℝ} (hc : 0 < c) (hp : 0 < p) (w : H) :
    ((‖w‖⁻¹) • w) ∈ quasiSubdiff (fun x : H ↦ c * ‖x‖ ^ p) w := by
  intro w' hw'
  have hlt_pow : ‖w'‖ ^ p < ‖w‖ ^ p := (mul_lt_mul_iff_right₀ hc).mp hw'
  have hlt : ‖w'‖ < ‖w‖ := by
    by_contra hle
    push Not at hle
    exact hlt_pow.not_ge (Real.rpow_le_rpow (norm_nonneg w) hle hp.le)
  have hcs : ⟪w, w'⟫_ℝ ≤ ‖w‖ * ‖w'‖ := real_inner_le_norm w w'
  have hinner : ⟪w, w' - w⟫_ℝ ≤ 0 := by
    rw [inner_sub_right, real_inner_self_eq_norm_sq]
    have hmul : ‖w‖ * ‖w'‖ ≤ ‖w‖ ^ 2 := by
      nlinarith [norm_nonneg w]
    linarith
  rw [real_inner_smul_left]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (norm_nonneg w)) hinner

end RadialPower

end Optimization
