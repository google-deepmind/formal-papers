module

public import TauCeti.Analysis.PDE.HeatKernel.CauchyPotential
public import TauCeti.Analysis.PDE.HeatKernel.DuhamelPotential.Basic

import PaperLib.Analysis.PDE.DirichletSemigroup.WholeSpaceRegularity
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.PDE.HeatKernel.DuhamelPotential.Gradient
import TauCeti.Analysis.PDE.HeatKernel.DuhamelPotential.HeatEquation
import TauCeti.Analysis.PDE.HeatKernel.DuhamelPotential.Holder
import TauCeti.Analysis.PDE.MaximumPrinciple.Parabolic.WholeSpace

/-!
# Whole-Space Semilinear Parabolic Bootstrap Regularity

This module develops positive-time parabolic bootstrap regularity, mixed space-time gradient
commutation, and quantitative global derivative bounds on `EuclideanSpace ℝ (Fin N)` for classical
solutions of semilinear heat equations `∂_t u(t, x) = Δ (u t) x + F (u t x)` on `(0, T) × ℝ^N`,
assuming only standard Cauchy-problem hypotheses (`IsClassicalSemilinearHeatSol` and
`HasLocallyHolderDeriv`, with no a priori global bounds assumed on `∇u`, `D²u`, or `D³u`).

## Main declarations

* `PDE.HasLocallyHolderDeriv`, `PDE.HasLocallyHolderDeriv.of_contDiff_two`,
  `PDE.hasLocallyHolderDeriv_mul_abs_rpow`: locally `α`-Hölder reaction derivatives,
  `C²` sufficiency, and subquadratic power reactions `s ↦ s * |s| ^ (α : ℝ)`.
* `PDE.IsClassicalSemilinearHeatSol`: Cauchy-problem classical solution predicate on
  `(0, T) × ℝ^N` requiring only subslab `L^∞` bounds.
* `PDE.eqOn_of_isClassicalSemilinearHeatSol_of_eqOn`,
  `PDE.exists_shortTime_isClassicalSemilinearHeatSol`,
  `PDE.eq_heatCauchyPotential_add_heatDuhamelPotential_of_isClassicalSemilinearHeatSol`:
  closed-subslab uniqueness, short-time classical existence, and subslab Duhamel representation.
* `PDE.contDiff_three_of_isClassicalSemilinearHeatSol`,
  `PDE.hasDerivAt_gradient_of_isClassicalSemilinearHeatSol`,
  `PDE.exists_uniform_deriv_bounds_of_isClassicalSemilinearHeatSol`,
  `PDE.exists_global_deriv_bounds_of_isClassicalSemilinearHeatSol`: spatial `C³` upgrade,
  `∂_t (∇ u) = ∇ (∂_t u)`, and uniform global derivative bounds and joint continuity.

## References

* Mohamed Ali Hamza, Hatem Zaag, *The Blow-Up Rate for a Non-Scaling Invariant Semilinear Heat
  Equation*, arXiv:2102.00768 (2021) (source licensed under CC0 1.0).
-/

public section

noncomputable section

namespace PDE

open Filter Gradient InnerProductSpace Laplacian MeasureTheory Metric Module Real Set TauCeti.PDE
  Topology
open scoped ContDiff Convolution Interval NNReal RealInnerProductSpace

/-! ### Reaction regularity (`HasLocallyHolderDeriv`) and classical solution predicate -/

section ReactionAndSolution

/-- A scalar reaction `F: ℝ → ℝ` has a locally `α`-Hölder derivative when `F` is `C¹` on `ℝ` and
`deriv F` is `α`-Hölder on `[-M, M]` for every `M ≥ 0`
. -/
def HasLocallyHolderDeriv (α : ℝ≥0) (F : ℝ → ℝ) : Prop :=
  ContDiff ℝ 1 F ∧ ∀ M ≥ 0, ∃ H : ℝ≥0, HolderOnWith H α (deriv F) (Icc (-M) M)

/-- Definitional unfolding of `HasLocallyHolderDeriv`. -/
theorem hasLocallyHolderDeriv_def (α : ℝ≥0) (F : ℝ → ℝ) :
    HasLocallyHolderDeriv α F =
      (ContDiff ℝ 1 F ∧ ∀ M ≥ 0, ∃ H : ℝ≥0, HolderOnWith H α (deriv F) (Icc (-M) M)) := by rfl

@[simp, grind =]
theorem hasLocallyHolderDeriv_iff (α : ℝ≥0) (F : ℝ → ℝ) :
    HasLocallyHolderDeriv α F ↔
      ContDiff ℝ 1 F ∧ ∀ M ≥ 0, ∃ H : ℝ≥0, HolderOnWith H α (deriv F) (Icc (-M) M) := by rfl

/-- A reaction satisfying `HasLocallyHolderDeriv` is `C¹` on `ℝ`. -/
theorem HasLocallyHolderDeriv.contDiff {α : ℝ≥0} {F : ℝ → ℝ} (hF : HasLocallyHolderDeriv α F) :
    ContDiff ℝ 1 F := hF.1

/-- A reaction satisfying `HasLocallyHolderDeriv` is continuous on `ℝ`. -/
theorem HasLocallyHolderDeriv.continuous {α : ℝ≥0} {F : ℝ → ℝ} (hF : HasLocallyHolderDeriv α F) :
    Continuous F := hF.1.continuous

/-- The derivative of a reaction satisfying `HasLocallyHolderDeriv` is continuous on `ℝ`. -/
theorem HasLocallyHolderDeriv.continuous_deriv {α : ℝ≥0} {F : ℝ → ℝ}
    (hF : HasLocallyHolderDeriv α F) : Continuous (deriv F) := hF.1.continuous_deriv le_rfl

/-- Local `α`-Hölder bound on `deriv F` over `[-M, M]`. -/
theorem HasLocallyHolderDeriv.exists_holderOnWith {α : ℝ≥0} {F : ℝ → ℝ}
    (hF : HasLocallyHolderDeriv α F) {M : ℝ} (hM : 0 ≤ M) :
    ∃ H : ℝ≥0, HolderOnWith H α (deriv F) (Icc (-M) M) := hF.2 M hM

/-- Every `C²` scalar reaction has a locally `α`-Hölder derivative for every `α ≤ 1`
. -/
theorem HasLocallyHolderDeriv.of_contDiff_two {α : ℝ≥0} {F : ℝ → ℝ}
    (hα : α ≤ 1) (hF : ContDiff ℝ 2 F) : HasLocallyHolderDeriv α F := by
  refine ⟨hF.of_le one_le_two, fun M _ ↦ ?_⟩
  have hd1 : ContDiff ℝ 1 (deriv F) := by simpa using hF.iterate_deriv' 1 1
  obtain ⟨B₁, hB₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hd1.continuous.continuousOn
  obtain ⟨B₂, hB₂⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn (hd1.continuous_deriv le_rfl).continuousOn
  have hlip : LipschitzOnWith (max B₂ 0).toNNReal (deriv F) (Icc (-M) M) :=
    (convex_Icc (-M) M).lipschitzOnWith_of_nnNorm_deriv_le
      (fun r _ ↦ hd1.differentiable one_ne_zero r) fun r hr ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (le_max_right _ _)]
        exact (hB₂ r hr).trans (le_max_left _ _)
  refine ⟨_, hlip.holderOnWith_of_norm_le (M := (max B₁ 0).toNNReal) (fun r hr ↦ ?_) hα⟩
  rw [Real.coe_toNNReal _ (le_max_right _ _)]; exact (hB₁ r hr).trans (le_max_left _ _)

/-- Pointwise derivative formula `d/ds (s * |s| ^ β) = (1 + β) * |s| ^ β` for `0 < β`. -/
private lemma hasDerivAt_mul_abs_rpow {β : ℝ} (hβ : 0 < β) (s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ r * |r| ^ β) ((1 + β) * |s| ^ β) s := by
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · have heq : (fun r : ℝ ↦ r * |r| ^ β) =ᶠ[𝓝 s] fun r ↦ -((-r) ^ (1 + β)) := by
      filter_upwards [eventually_lt_nhds hs] with r hr
      rw [abs_of_neg hr, rpow_add (neg_pos.mpr hr), rpow_one]; ring
    have h1 : HasDerivAt (fun r : ℝ ↦ (-r) ^ (1 + β)) ((-1) * (1 + β) * (-s) ^ (1 + β - 1)) s :=
      (hasDerivAt_id s).neg.rpow_const (p := 1 + β) (Or.inl (neg_pos.mpr hs).ne')
    rw [abs_of_neg hs]
    exact (h1.neg.congr_deriv (by rw [add_sub_cancel_left]; ring)).congr_of_eventuallyEq heq
  · rw [abs_zero, zero_rpow hβ.ne', mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have hlim : Tendsto (fun t : ℝ ↦ |t| ^ β) (𝓝[≠] 0) (𝓝 0) := by
      simpa [zero_rpow hβ.ne'] using
        ((continuous_abs.rpow_const fun _ ↦ Or.inr hβ.le).tendsto 0).mono_left nhdsWithin_le_nhds
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    filter_upwards [hlim.eventually (Metric.ball_mem_nhds 0 hε), self_mem_nhdsWithin] with t ht ht0
    simpa [smul_eq_mul, inv_mul_cancel_left₀ ht0] using ht
  · have heq : (fun r : ℝ ↦ r * |r| ^ β) =ᶠ[𝓝 s] fun r ↦ r ^ (1 + β) := by
      filter_upwards [eventually_gt_nhds hs] with r hr; rw [abs_of_pos hr, rpow_add hr, rpow_one]
    have hd : HasDerivAt (fun r : ℝ ↦ r ^ (1 + β)) ((1 + β) * s ^ β) s := by
      simpa [add_sub_cancel_left] using (hasDerivAt_id s).rpow_const (p := 1 + β) (Or.inl hs.ne')
    rw [abs_of_pos hs]; exact hd.congr_of_eventuallyEq heq

/-- The signed subquadratic power nonlinearity `s ↦ s * |s| ^ (α: ℝ)` (`0 < α ≤ 1`) is `C¹` with
globally `α`-Hölder derivative, hence satisfies `HasLocallyHolderDeriv α`
. -/
theorem hasLocallyHolderDeriv_mul_abs_rpow {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α ≤ 1) :
    HasLocallyHolderDeriv α (fun s : ℝ ↦ s * |s| ^ (α : ℝ)) := by
  have hderiv_eq : deriv (fun s : ℝ ↦ s * |s| ^ (α : ℝ)) =
      fun s : ℝ ↦ (1 + (α : ℝ)) * |s| ^ (α : ℝ) :=
    funext fun s ↦ (hasDerivAt_mul_abs_rpow hα₀ s).deriv
  refine ⟨contDiff_one_iff_deriv.mpr ⟨fun s ↦ (hasDerivAt_mul_abs_rpow hα₀ s).differentiableAt,
    hderiv_eq ▸ continuous_const.mul (continuous_abs.rpow_const fun _ ↦ Or.inr α.coe_nonneg)⟩,
    fun _ _ ↦ ⟨1 + α, ?_⟩⟩
  rw [hderiv_eq]
  have hcusp : HolderWith 1 α (fun s : ℝ ↦ |s| ^ (α : ℝ)) := by
    simpa [Real.norm_eq_abs] using TauCeti.holderWith_norm_rpow (E := ℝ) hα₁
  refine HolderOnWith.of_dist_le fun x _ y _ ↦ ?_
  have hd := hcusp.dist_le x y
  rw [Real.dist_eq, NNReal.coe_one, one_mul] at hd
  rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 + α)]
  push_cast; exact mul_le_mul_of_nonneg_left hd (by positivity)

/-- Uniform `C⁰` and `C¹`/Lipschitz bounds for a `C¹` scalar reaction on `[-M, M]`. -/
private lemma exists_bounds_on_Icc_of_contDiff_one {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ 1 Φ) (M : ℝ) :
    ∃ M_F ≥ 0, ∃ L_F : ℝ≥0, (∀ r ∈ Icc (-M) M, |Φ r| ≤ M_F) ∧
      (∀ r ∈ Icc (-M) M, |deriv Φ r| ≤ (L_F : ℝ)) ∧ LipschitzOnWith L_F Φ (Icc (-M) M) := by
  obtain ⟨B₀, hB₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hΦ.continuous.continuousOn
  obtain ⟨B₁, hB₁⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn (hΦ.continuous_deriv le_rfl).continuousOn
  have hLF_eq : ((max B₁ 0).toNNReal : ℝ) = max B₁ 0 := Real.coe_toNNReal _ (le_max_right _ _)
  refine ⟨max B₀ 0, le_max_right _ _, (max B₁ 0).toNNReal, fun r hr ↦ ?_, fun r hr ↦ ?_, ?_⟩
  · have h0 := hB₀ r hr; rw [Real.norm_eq_abs] at h0; exact h0.trans (le_max_left _ _)
  · rw [hLF_eq]; have h1 := hB₁ r hr; rw [Real.norm_eq_abs] at h1; exact h1.trans (le_max_left _ _)
  · refine (convex_Icc (-M) M).lipschitzOnWith_of_nnNorm_deriv_le
      (fun r _ ↦ hΦ.differentiable one_ne_zero r) fun r hr ↦ ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, hLF_eq]; exact (hB₁ r hr).trans (le_max_left _ _)

variable {N : ℕ}

/-- A function `u: ℝ → EuclideanSpace ℝ (Fin N) → ℝ` is a classical solution of the semilinear
heat equation `∂_t u = Δ u + F(u)` on `(0, T) × ℝ^N` when `0 < T`, `u` is jointly continuous on
`(0, T) × ℝ^N`, each spatial slice `u t` is `C²`, `u` is uniformly bounded on every compact
interior time subslab `[t₁, t₂] × ℝ^N` (`0 < t₁ ≤ t₂ < T`), and `∂_t u = Δ u + F(u)` holds
pointwise on `(0, T) × ℝ^N`. -/
def IsClassicalSemilinearHeatSol (F : ℝ → ℝ) (T : ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  0 < T ∧
    ContinuousOn (Function.uncurry u) (Ioo 0 T ×ˢ univ) ∧
    (∀ t ∈ Ioo 0 T, ContDiff ℝ 2 (u t)) ∧
    (∀ ⦃t₁ t₂ : ℝ⦄, 0 < t₁ → t₁ ≤ t₂ → t₂ < T →
      ∃ M ≥ 0, ∀ t ∈ Icc t₁ t₂, ∀ x, |u t x| ≤ M) ∧
    (∀ t ∈ Ioo 0 T, ∀ x, HasDerivAt (fun s ↦ u s x) (Δ (u t) x + F (u t x)) t)

/-- Definitional unfolding of `IsClassicalSemilinearHeatSol`. -/
theorem isClassicalSemilinearHeatSol_def (F : ℝ → ℝ) (T : ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ) :
    IsClassicalSemilinearHeatSol F T u =
      (0 < T ∧ ContinuousOn (Function.uncurry u) (Ioo 0 T ×ˢ univ) ∧
        (∀ t ∈ Ioo 0 T, ContDiff ℝ 2 (u t)) ∧
        (∀ ⦃t₁ t₂ : ℝ⦄, 0 < t₁ → t₁ ≤ t₂ → t₂ < T →
          ∃ M ≥ 0, ∀ t ∈ Icc t₁ t₂, ∀ x, |u t x| ≤ M) ∧
        (∀ t ∈ Ioo 0 T, ∀ x, HasDerivAt (fun s ↦ u s x) (Δ (u t) x + F (u t x)) t)) := by rfl

@[simp, grind =]
theorem isClassicalSemilinearHeatSol_iff (F : ℝ → ℝ) (T : ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ) :
    IsClassicalSemilinearHeatSol F T u ↔
      0 < T ∧ ContinuousOn (Function.uncurry u) (Ioo 0 T ×ˢ univ) ∧
        (∀ t ∈ Ioo 0 T, ContDiff ℝ 2 (u t)) ∧
        (∀ ⦃t₁ t₂ : ℝ⦄, 0 < t₁ → t₁ ≤ t₂ → t₂ < T →
          ∃ M ≥ 0, ∀ t ∈ Icc t₁ t₂, ∀ x, |u t x| ≤ M) ∧
        (∀ t ∈ Ioo 0 T, ∀ x, HasDerivAt (fun s ↦ u s x) (Δ (u t) x + F (u t x)) t) := by rfl

variable {F : ℝ → ℝ} {T : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ}

/-- The horizon `T` of a classical semilinear heat solution is positive. -/
theorem IsClassicalSemilinearHeatSol.pos (hu : IsClassicalSemilinearHeatSol F T u) : 0 < T := hu.1

/-- Joint continuity of a classical semilinear heat solution on `(0, T) × ℝ^N`. -/
theorem IsClassicalSemilinearHeatSol.continuousOn (hu : IsClassicalSemilinearHeatSol F T u) :
    ContinuousOn (Function.uncurry u) (Ioo 0 T ×ˢ univ) := hu.2.1

/-- Spatial `C²` regularity of each interior time slice `u t`. -/
theorem IsClassicalSemilinearHeatSol.contDiff_two (hu : IsClassicalSemilinearHeatSol F T u)
    {t : ℝ} (ht : t ∈ Ioo 0 T) : ContDiff ℝ 2 (u t) := hu.2.2.1 t ht

/-- Uniform `L^∞` bound of a classical semilinear heat solution on any compact interior subslab. -/
theorem IsClassicalSemilinearHeatSol.exists_abs_le (hu : IsClassicalSemilinearHeatSol F T u)
    {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂ : t₂ < T) :
    ∃ M ≥ 0, ∀ t ∈ Icc t₁ t₂, ∀ x, |u t x| ≤ M := hu.2.2.2.1 ht₁ ht₁₂ ht₂

/-- Pointwise time-derivative relation `∂_t u = Δ u + F(u)` on `(0, T) × ℝ^N`. -/
theorem IsClassicalSemilinearHeatSol.hasDerivAt (hu : IsClassicalSemilinearHeatSol F T u)
    {t : ℝ} (ht : t ∈ Ioo 0 T) (x : EuclideanSpace ℝ (Fin N)) :
    HasDerivAt (fun s ↦ u s x) (Δ (u t) x + F (u t x)) t := hu.2.2.2.2 t ht x

/-- Time differentiability of a classical semilinear heat solution on `(0, T) × ℝ^N`. -/
theorem IsClassicalSemilinearHeatSol.differentiableAt (hu : IsClassicalSemilinearHeatSol F T u)
    {t : ℝ} (ht : t ∈ Ioo 0 T) (x : EuclideanSpace ℝ (Fin N)) :
    DifferentiableAt ℝ (fun s ↦ u s x) t := (hu.hasDerivAt ht x).differentiableAt

/-- Pointwise identity `deriv (u · x) t = Δ (u t) x + F (u t x)` on `(0, T) × ℝ^N`. -/
theorem IsClassicalSemilinearHeatSol.deriv_eq (hu : IsClassicalSemilinearHeatSol F T u)
    {t : ℝ} (ht : t ∈ Ioo 0 T) (x : EuclideanSpace ℝ (Fin N)) :
    deriv (fun s ↦ u s x) t = Δ (u t) x + F (u t x) := (hu.hasDerivAt ht x).deriv

end ReactionAndSolution

/-! ### Closed-slab uniqueness, short-time existence, and subslab Duhamel formula -/

section UniquenessExistenceDuhamel

/-- Joint continuity of `TauCeti.heatDuhamelPotential g` on `Icc 0 η ×ˢ univ` for any bounded,
jointly continuous forcing `g : ℝ → E → ℝ`, requiring no spatial Hölder assumption. -/
private lemma continuousOn_heatDuhamelPotential_of_continuous
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {g : ℝ → E → ℝ} {M η : ℝ} (hη : 0 ≤ η)
    (hg : Continuous (Function.uncurry g)) (hM : ∀ r y, |g r y| ≤ M) :
    ContinuousOn (Function.uncurry (TauCeti.heatDuhamelPotential g)) (Icc 0 η ×ˢ univ) := by
  set Ψ : ℝ × ℝ × E → ℝ := fun q ↦ TauCeti.heatCauchyPotential (g q.1) (q.2.1 - q.1) q.2.2
  have hΨ_cont : Continuous Ψ := by
    have heq : Ψ = fun q : ℝ × ℝ × E ↦
        ∫ y : E, TauCeti.heatKernel 1 y * g q.1 (q.2.2 - √(q.2.1 - q.1) • y) :=
      funext fun q ↦ TauCeti.heatCauchyPotential_def (g q.1) (q.2.1 - q.1) q.2.2
    rw [heq]
    refine continuous_of_dominated (bound := fun y : E ↦ TauCeti.heatKernel 1 y * M)
      (fun q ↦ ((TauCeti.contDiff_heatKernel (k := 0) 1).continuous.mul
        (hg.comp (show Continuous fun y : E ↦ (q.1, q.2.2 - √(q.2.1 - q.1) • y)
          by fun_prop))).aestronglyMeasurable)
      (fun q ↦ ae_of_all _ fun y ↦ ?_)
      ((TauCeti.integrable_heatKernel (E := E) one_pos).mul_const M)
      (ae_of_all _ fun y ↦ continuous_const.mul
        (hg.comp (show Continuous fun q : ℝ × ℝ × E ↦ (q.1, q.2.2 - √(q.2.1 - q.1) • y)
          by fun_prop)))
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (TauCeti.heatKernel_pos one_pos y)]
    exact mul_le_mul_of_nonneg_left (hM _ _) (TauCeti.heatKernel_pos one_pos y).le
  have hΨ_bd : ∀ q : ℝ × ℝ × E, |Ψ q| ≤ M := fun q ↦ by
    rw [← Real.norm_eq_abs]
    exact TauCeti.norm_heatCauchyPotential_le
      (fun y ↦ by rw [Real.norm_eq_abs]; exact hM q.1 y) (q.2.1 - q.1) q.2.2
  set Φ : (ℝ × E) → ℝ → ℝ := fun p r ↦ (Iic p.1).indicator (fun r ↦ Ψ (r, p.1, p.2)) r
  have hΦ_cont : Continuous (fun p : ℝ × E ↦ ∫ r in 0..η, Φ p r) := by
    rw [continuous_iff_continuousAt]
    intro p₀
    refine intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ ↦ M)
      (Eventually.of_forall fun p ↦ ((hΨ_cont.comp (by fun_prop : Continuous fun r : ℝ ↦
        (r, p.1, p.2))).stronglyMeasurable.indicator measurableSet_Iic).aestronglyMeasurable)
      (Eventually.of_forall fun p ↦ ae_of_all _ fun r _ ↦ by
        simpa [Φ, Real.norm_eq_abs] using
          (norm_indicator_le_norm_self (fun r ↦ Ψ (r, p.1, p.2)) r).trans (hΨ_bd (r, p.1, p.2)))
      intervalIntegrable_const ?_
    filter_upwards [Measure.ae_ne volume p₀.1] with r hr _
    rcases hr.lt_or_gt with hlt | hlt
    · refine (hΨ_cont.comp (by fun_prop : Continuous fun p : ℝ × E ↦ (r, p.1, p.2))
        ).continuousAt.congr_of_eventuallyEq ?_
      filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds hlt)] with p hp
      exact indicator_of_mem (mem_Iic.mpr hp.le) _
    · refine (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [continuous_fst.continuousAt.eventually (gt_mem_nhds hlt)] with p hp
      exact indicator_of_notMem (notMem_Iic.mpr hp) _
  refine hΦ_cont.continuousOn.congr fun p hp ↦ ?_
  dsimp only
  rw [Function.uncurry_apply_pair,
    TauCeti.heatDuhamelPotential_eq_integral_heatCauchyPotential hp.1.1 p.2,
    intervalIntegral.integral_of_le hp.1.1, intervalIntegral.integral_of_le hη]
  simp only [Φ, Ψ]
  rw [setIntegral_indicator measurableSet_Iic, Ioc_inter_Iic, inf_eq_right.mpr hp.1.2]

variable {N : ℕ}

/-- Coordinate expansion of the Laplacian on `EuclideanSpace ℝ (Fin N)` against `1`. -/
private lemma sum_sum_one_mul_fderiv_fderiv_eq_laplacian
    (g : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    ∑ i : Fin N, ∑ j : Fin N, (1 : Matrix (Fin N) (Fin N) ℝ) i j *
        fderiv ℝ (fderiv ℝ g) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      Δ g x := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis g (EuclideanSpace.basisFun (Fin N) ℝ)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · simp [Matrix.one_apply_eq, iteratedFDeriv_two_apply, EuclideanSpace.basisFun_apply]
  · intro j _ hji; simp [Matrix.one_apply_ne hji.symm]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- **Closed-subslab uniqueness for classical semilinear heat solutions** without spatial
derivative growth assumptions. -/
theorem eqOn_of_isClassicalSemilinearHeatSol_of_eqOn
    {F : ℝ → ℝ} {T : ℝ} {u v : ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
    (hF : ContDiff ℝ 1 F) (hu : IsClassicalSemilinearHeatSol F T u)
    (hv : IsClassicalSemilinearHeatSol F T v)
    {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂ : t₂ < T)
    (hinit : ∀ x, u t₁ x = v t₁ x) :
    EqOn (Function.uncurry u) (Function.uncurry v) (Icc t₁ t₂ ×ˢ univ) := by
  obtain ⟨Mu, _, hMu⟩ := hu.exists_abs_le ht₁ ht₁₂ ht₂
  obtain ⟨Mv, _, hMv⟩ := hv.exists_abs_le ht₁ ht₁₂ ht₂
  set M : ℝ := max Mu Mv
  obtain ⟨_, _, L_F, _, _, hLip⟩ := exists_bounds_on_Icc_of_contDiff_one hF M
  set L : ℝ := t₂ - t₁
  set U : ℝ → EuclideanSpace ℝ (Fin N) → ℝ := fun s x ↦ u (t₁ + s) x
  set V : ℝ → EuclideanSpace ℝ (Fin N) → ℝ := fun s x ↦ v (t₁ + s) x
  set c : ℝ → EuclideanSpace ℝ (Fin N) → ℝ := fun s x ↦
    if U s x = V s x then 0 else (F (U s x) - F (V s x)) / (U s x - V s x)
  have hc_le : ∀ ⦃s : ℝ⦄, s ∈ Ioo 0 L → ∀ x, c s x ≤ (L_F : ℝ) := by
    intro s hs x; dsimp only [c]; split_ifs with h
    · exact L_F.coe_nonneg
    · have ht_mem : t₁ + s ∈ Icc t₁ t₂ := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      refine (le_abs_self _).trans ?_
      rw [abs_div, div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr h))]
      simpa [Real.dist_eq] using hLip.dist_le_mul
        (U s x) (abs_le.mp ((hMu _ ht_mem x).trans (le_max_left _ _)))
        (V s x) (abs_le.mp ((hMv _ ht_mem x).trans (le_max_right _ _)))
  have hc_mul : ∀ s x, c s x * (U s x - V s x) = F (U s x) - F (V s x) := fun s x ↦ by
    dsimp only [c]; split_ifs with h <;> [simp [h]; exact div_mul_cancel₀ _ (sub_ne_zero.mpr h)]
  have hmap : MapsTo (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦ (t₁ + p.1, p.2))
      (Icc 0 L ×ˢ univ) (Ioo 0 T ×ˢ univ) := fun p hp ↦
    ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, mem_univ _⟩
  have hshift_c : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦ (t₁ + p.1, p.2)) := by
    fun_prop
  have hbdd : Bornology.IsBounded (Function.uncurry (U - V) '' (Icc 0 L ×ˢ univ)) := by
    rw [isBounded_iff_bddBelow_bddAbove]
    refine ⟨⟨-(2 * M), ?_⟩, ⟨2 * M, ?_⟩⟩ <;>
    · rintro _ ⟨⟨s, x⟩, ⟨hs, -⟩, rfl⟩
      have ht_mem : t₁ + s ∈ Icc t₁ t₂ := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have h1 : |U s x| ≤ M := (hMu _ ht_mem x).trans (le_max_left _ _)
      have h2 : |V s x| ≤ M := (hMv _ ht_mem x).trans (le_max_right _ _)
      simp only [Function.uncurry_apply_pair, Pi.sub_apply]
      linarith [(abs_le.mp h1).1, (abs_le.mp h1).2, (abs_le.mp h2).1, (abs_le.mp h2).2]
  have heq := eqOn_of_deriv_sub_sum_mul_fderiv_fderiv_add_fderiv_add_mul_eq_of_eqOn_initial
    (a := fun _ _ ↦ (1 : Matrix (Fin N) (Fin N) ℝ))
    (b := fun _ _ ↦ (0 : EuclideanSpace ℝ (Fin N))) (c := c)
    (Lam := (N : ℝ)) (β := 0) (γ := (L_F : ℝ)) (T := L) (u := U) (v := V)
    (fun _ _ _ ξ ↦ by
      simp only [Matrix.toQuadraticForm'_apply, Matrix.one_mulVec]
      exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (ξ i))
    (fun _ _ x ↦ by simp only [Matrix.trace_one, Fintype.card_fin]; nlinarith [sq_nonneg ‖x‖])
    (fun _ _ _ ↦ by simp) hc_le
    (hu.continuousOn.comp hshift_c.continuousOn hmap)
    (hv.continuousOn.comp hshift_c.continuousOn hmap) hbdd
    (fun s hs x ↦ (hu.contDiff_two ⟨by linarith [hs.1], by linarith [hs.2]⟩).contDiffAt)
    (fun s hs x ↦ (hv.contDiff_two ⟨by linarith [hs.1], by linarith [hs.2]⟩).contDiffAt)
    (fun s hs x ↦ (hu.hasDerivAt ⟨by linarith [hs.1], by linarith [hs.2]⟩ x).comp_const_add t₁ s
      |>.differentiableAt)
    (fun s hs x ↦ (hv.hasDerivAt ⟨by linarith [hs.1], by linarith [hs.2]⟩ x).comp_const_add t₁ s
      |>.differentiableAt)
    (fun s hs x ↦ by
      have ht_mem : t₁ + s ∈ Ioo 0 T := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      rw [((hu.hasDerivAt ht_mem x).comp_const_add t₁ s).deriv,
        ((hv.hasDerivAt ht_mem x).comp_const_add t₁ s).deriv,
        sum_sum_one_mul_fderiv_fderiv_eq_laplacian (U s) x,
        sum_sum_one_mul_fderiv_fderiv_eq_laplacian (V s) x, map_zero, map_zero, add_zero, add_zero]
      linarith [hc_mul s x])
    (fun x _ ↦ by simpa [U, V] using hinit x)
  rintro ⟨t, x⟩ ⟨ht, -⟩
  have hmem_L : (t - t₁, x) ∈ Icc 0 L ×ˢ (univ : Set (EuclideanSpace ℝ (Fin N))) :=
    ⟨⟨sub_nonneg.mpr ht.1, sub_le_sub_right ht.2 t₁⟩, mem_univ x⟩
  simpa only [Function.uncurry_apply_pair, U, V, add_sub_cancel] using heq hmem_L

/-- **Short-time classical Cauchy existence on `ℝ^N`** for `∂_t u = Δ u + F(u)` from any bounded
continuous initial datum `u₀`, proved via reaction clamping, Banach contraction on bounded
continuous slab functions, and mild-to-classical smoothing
. -/
theorem exists_shortTime_isClassicalSemilinearHeatSol
    {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F)
    {u₀ : EuclideanSpace ℝ (Fin N) → ℝ} (hu₀_cont : Continuous u₀)
    {M₀ : ℝ} (hM₀_nn : 0 ≤ M₀) (hu₀_bd : ∀ x, |u₀ x| ≤ M₀) :
    ∃ η > 0, ∃ U : ℝ → EuclideanSpace ℝ (Fin N) → ℝ,
      ContinuousOn (Function.uncurry U) (Icc 0 η ×ˢ univ) ∧
      (∀ t ∈ Icc 0 η, ∀ x, |U t x| ≤ 2 * M₀ + 1) ∧
      (∀ x, U 0 x = u₀ x) ∧
      IsClassicalSemilinearHeatSol F η U := by
  set R : ℝ := 2 * M₀ + 1
  have hR_nn : 0 ≤ R := by positivity
  obtain ⟨M_F, hMF_nn, L_F, hF_bd, _, hF_lip⟩ := exists_bounds_on_Icc_of_contDiff_one hF R
  set clR : ℝ → ℝ := fun r ↦ max (-R) (min R r)
  have hclR_mem : ∀ r, clR r ∈ Icc (-R) R := fun r ↦
    ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hclR_eq : ∀ {r}, r ∈ Icc (-R) R → clR r = r := fun hr ↦ by
    simp [clR, min_eq_right hr.2, max_eq_right hr.1]
  have hclR_lip : LipschitzWith 1 clR :=
    LipschitzWith.const_max (LipschitzWith.const_min LipschitzWith.id R) (-R)
  set Fcut : ℝ → ℝ := fun r ↦ F (clR r)
  have hFcut_bd : ∀ r, |Fcut r| ≤ M_F := fun r ↦ hF_bd (clR r) (hclR_mem r)
  have hFcut_lip : LipschitzWith L_F Fcut := by
    refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
    have h1 := hF_lip.dist_le_mul (clR a) (hclR_mem a) (clR b) (hclR_mem b)
    have h2 := hclR_lip.dist_le_mul a b
    rw [NNReal.coe_one, one_mul] at h2
    exact h1.trans (mul_le_mul_of_nonneg_left h2 L_F.coe_nonneg)
  have hFcut_cont : Continuous Fcut := hFcut_lip.continuous
  set η : ℝ := min 1 (min ((M₀ + 1) / (M_F + 1)) (1 / (2 * ((L_F : ℝ) + 1))))
  have hη_pos : 0 < η := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
  have hη_MF : η * M_F ≤ M₀ + 1 := by
    have h1 : η ≤ (M₀ + 1) / (M_F + 1) := (min_le_right _ _).trans (min_le_left _ _)
    nlinarith [(le_div_iff₀ (by positivity : 0 < M_F + 1)).mp h1, hη_pos]
  have hη_LF : (L_F : ℝ) * η ≤ 1 / 2 := by
    have h1 : η ≤ 1 / (2 * ((L_F : ℝ) + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    nlinarith [(le_div_iff₀ (by positivity : 0 < 2 * ((L_F : ℝ) + 1))).mp h1, hη_pos,
      L_F.coe_nonneg]
  let X := BoundedContinuousFunction (Icc (0 : ℝ) η × EuclideanSpace ℝ (Fin N)) ℝ
  let clT : ℝ → Icc (0 : ℝ) η := fun r ↦
    ⟨max 0 (min η r), le_max_left _ _, max_le hη_pos.le (min_le_left _ _)⟩
  have hclT_cont : Continuous clT :=
    Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _
  have hclT_eq : ∀ {r : ℝ}, r ∈ Icc (0 : ℝ) η → (clT r : ℝ) = r := fun hr ↦ by
    simp [clT, min_eq_right hr.2, max_eq_right hr.1]
  let extU : X → ℝ → EuclideanSpace ℝ (Fin N) → ℝ := fun w r y ↦ Fcut (w (clT r, y))
  have hextU_cont : ∀ w : X, Continuous (Function.uncurry (extU w)) := fun w ↦
    hFcut_cont.comp (w.continuous.comp (hclT_cont.prodMap continuous_id))
  have hextU_bd : ∀ w : X, ∀ r y, |extU w r y| ≤ M_F := fun _ _ _ ↦ hFcut_bd _
  let rawΦ : X → (Icc (0 : ℝ) η × EuclideanSpace ℝ (Fin N)) → ℝ := fun w q ↦
    TauCeti.heatCauchyPotential u₀ (q.1 : ℝ) q.2 +
      TauCeti.heatDuhamelPotential (extU w) (q.1 : ℝ) q.2
  have hrawΦ_cont : ∀ w : X, Continuous (rawΦ w) := fun w ↦
    ((TauCeti.continuous_heatCauchyPotential hu₀_cont
      (fun y ↦ by rw [Real.norm_eq_abs]; exact hu₀_bd y)).comp
      ((continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd)).add
      ((continuousOn_heatDuhamelPotential_of_continuous hη_pos.le (hextU_cont w)
        (hextU_bd w)).comp_continuous
        ((continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd)
        fun q ↦ ⟨q.1.property, mem_univ q.2⟩)
  have hrawΦ_bd : ∀ w : X, ∀ q, |rawΦ w q| ≤ R := fun w q ↦ by
    have h1 : |TauCeti.heatCauchyPotential u₀ (q.1 : ℝ) q.2| ≤ M₀ := by
      rw [← Real.norm_eq_abs]
      exact TauCeti.norm_heatCauchyPotential_le
        (fun y ↦ by rw [Real.norm_eq_abs]; exact hu₀_bd y) (q.1 : ℝ) q.2
    have h2 : |TauCeti.heatDuhamelPotential (extU w) (q.1 : ℝ) q.2| ≤ M_F * (q.1 : ℝ) := by
      rw [← Real.norm_eq_abs]
      exact TauCeti.norm_heatDuhamelPotential_le q.1.property.1
        (ae_of_all _ fun r ↦ ae_of_all _ fun y ↦ by
          rw [Real.norm_eq_abs]; exact hextU_bd w r y) q.2
    exact (abs_add_le _ _).trans
      (by nlinarith [mul_le_mul_of_nonneg_left q.1.property.2 hMF_nn, hη_MF, h1, h2])
  let Φ : X → X := fun w ↦ BoundedContinuousFunction.ofNormedAddCommGroup (rawΦ w)
    (hrawΦ_cont w) R (fun q ↦ by rw [Real.norm_eq_abs]; exact hrawΦ_bd w q)
  have hcontr : ContractingWith (1 / 2 : ℝ≥0) Φ := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_⟩
    rw [BoundedContinuousFunction.dist_le (by positivity)]; intro q; rw [Real.dist_eq]
    have hΦ_eval : ∀ w : X, Φ w q = rawΦ w q := fun _ ↦ rfl
    rw [hΦ_eval w₁, hΦ_eval w₂]; dsimp only [rawΦ]; rw [add_sub_add_left_eq_sub]
    have ht0 : 0 ≤ (q.1 : ℝ) := q.1.property.1
    have hi1 := TauCeti.intervalIntegrable_heatDuhamelPotential_integrand (T := η) (M := M_F)
      (hextU_cont w₁).stronglyMeasurable
      (fun r _ y ↦ by rw [Real.norm_eq_abs]; exact hextU_bd w₁ r y) q.1.property (q.1 : ℝ) q.2
    have hi2 := TauCeti.intervalIntegrable_heatDuhamelPotential_integrand (T := η) (M := M_F)
      (hextU_cont w₂).stronglyMeasurable
      (fun r _ y ↦ by rw [Real.norm_eq_abs]; exact hextU_bd w₂ r y) q.1.property (q.1 : ℝ) q.2
    rw [TauCeti.heatDuhamelPotential_eq_integral_heatCauchyPotential ht0 q.2,
      TauCeti.heatDuhamelPotential_eq_integral_heatCauchyPotential ht0 q.2,
      ← intervalIntegral.integral_sub hi1 hi2, ← Real.norm_eq_abs]
    have hpt : ∀ r, r ∈ Ioc 0 (q.1 : ℝ) →
        ‖TauCeti.heatCauchyPotential (extU w₁ r) ((q.1 : ℝ) - r) q.2 -
          TauCeti.heatCauchyPotential (extU w₂ r) ((q.1 : ℝ) - r) q.2‖ ≤
          (L_F : ℝ) * dist w₁ w₂ := by
      intro r _
      have hc_r1 : Continuous (extU w₁ r) :=
        hFcut_cont.comp (w₁.continuous.comp (continuous_const.prodMk continuous_id))
      have hc_r2 : Continuous ((-1 : ℝ) • extU w₂ r) :=
        (hFcut_cont.comp (w₂.continuous.comp (continuous_const.prodMk continuous_id))).const_smul _
      rw [show TauCeti.heatCauchyPotential (extU w₁ r) ((q.1 : ℝ) - r) q.2 -
          TauCeti.heatCauchyPotential (extU w₂ r) ((q.1 : ℝ) - r) q.2 =
          TauCeti.heatCauchyPotential (extU w₁ r + (-1 : ℝ) • extU w₂ r) ((q.1 : ℝ) - r) q.2 by
        rw [TauCeti.heatCauchyPotential_add hc_r1
            (fun y ↦ by rw [Real.norm_eq_abs]; exact hextU_bd w₁ r y) hc_r2
            (fun y ↦ by
              rw [Pi.smul_apply, smul_eq_mul, neg_one_mul, norm_neg, Real.norm_eq_abs]
              exact hextU_bd w₂ r y), TauCeti.heatCauchyPotential_smul]; ring]
      refine TauCeti.norm_heatCauchyPotential_le (fun y ↦ ?_) ((q.1 : ℝ) - r) q.2
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, neg_one_mul, ← sub_eq_add_neg, extU,
        Real.norm_eq_abs]
      have hlip_y := hFcut_lip.dist_le_mul (w₁ (clT r, y)) (w₂ (clT r, y))
      rw [Real.dist_eq] at hlip_y
      exact hlip_y.trans (mul_le_mul_of_nonneg_left
        (BoundedContinuousFunction.dist_coe_le_dist (clT r, y)) L_F.coe_nonneg)
    have hint_le := intervalIntegral.norm_integral_le_of_norm_le ht0
      (g := fun _ ↦ (L_F : ℝ) * dist w₁ w₂) (ae_of_all volume hpt)
      (intervalIntegrable_const (μ := volume))
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint_le
    have hqη : (q.1 : ℝ) * (L_F : ℝ) ≤ (L_F : ℝ) * η := by
      linarith [mul_le_mul_of_nonneg_right q.1.property.2 L_F.coe_nonneg]
    refine hint_le.trans ((show (q.1 : ℝ) * ((L_F : ℝ) * dist w₁ w₂) ≤
        ((L_F : ℝ) * η) * dist w₁ w₂ by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hqη dist_nonneg).trans ?_)
    push_cast; exact mul_le_mul_of_nonneg_right hη_LF dist_nonneg
  let w_fp : X := hcontr.fixedPoint Φ
  have hw_eq : Φ w_fp = w_fp := hcontr.fixedPoint_isFixedPt
  let U : ℝ → EuclideanSpace ℝ (Fin N) → ℝ := fun t x ↦ w_fp (clT t, x)
  have hU_cont : Continuous (Function.uncurry U) :=
    w_fp.continuous.comp (hclT_cont.prodMap continuous_id)
  have hU_bd : ∀ t x, |U t x| ≤ R := fun t x ↦ by
    have h := hrawΦ_bd w_fp (clT t, x)
    rwa [show rawΦ w_fp (clT t, x) = U t x from congrArg (fun z : X ↦ z (clT t, x)) hw_eq] at h
  have hU_mild : ∀ t ∈ Icc (0 : ℝ) η, ∀ x,
      U t x = heatMildExpr u₀ (fun s y ↦ F (U s y)) 0 t x := fun t ht x ↦ by
    have hfp : w_fp (clT t, x) = rawΦ w_fp (clT t, x) :=
      congrArg (fun z : X ↦ z (clT t, x)) hw_eq.symm
    have hct : clT t = ⟨t, ht⟩ := Subtype.ext (hclT_eq ht)
    change w_fp (clT t, x) = _
    rw [hfp]; dsimp only [rawΦ]
    rw [hct, heatMildExpr_def, sub_zero,
      TauCeti.heatDuhamelPotential_eq_integral_heatCauchyPotential ht.1 x]
    congr 1; refine intervalIntegral.integral_congr fun s _ ↦ ?_
    have hslice : extU w_fp s = fun y ↦ F (U s y) := funext fun y ↦ by
      dsimp only [extU, Fcut, U]; rw [hclR_eq (abs_le.mp (hU_bd s y))]
    rw [hslice]
  have hU_zero : ∀ x, U 0 x = u₀ x := fun x ↦ by
    rw [hU_mild 0 ⟨le_rfl, hη_pos.le⟩ x, heatMildExpr_self]
  have hclass := isClassical_of_heatMildExpr_lipschitz hη_pos hR_nn hF_lip
    hU_cont.stronglyMeasurable (fun t _ x ↦ hU_bd t x) (by simpa [funext hU_zero] using hU_mild)
  refine ⟨η, hη_pos, U, hU_cont.continuousOn, fun t _ x ↦ hU_bd t x, hU_zero,
    hη_pos, hclass.1, fun t ht ↦ (hclass.2 t ht 0).2.1,
    fun _ _ _ _ _ ↦ ⟨R, hR_nn, fun t _ x ↦ hU_bd t x⟩, fun t ht x ↦ ?_⟩
  obtain ⟨hdiff, _, hpde⟩ := hclass.2 t ht x
  exact (show deriv (fun s ↦ U s x) t = Δ (U t) x + F (U t x) by linarith) ▸ hdiff.hasDerivAt

/-- **Exact subslab Duhamel representation** for any classical semilinear heat solution on
`(0, T) × ℝ^N`: for `0 < t₁ ≤ t < T`, `u t` decomposes into the Cauchy potential of `u t₁` plus
the Duhamel potential of `r ↦ F (u (t₁ + r) ·)`
. -/
theorem eq_heatCauchyPotential_add_heatDuhamelPotential_of_isClassicalSemilinearHeatSol
    {F : ℝ → ℝ} {T : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
    (hF : Continuous F) (hu : IsClassicalSemilinearHeatSol F T u)
    {t₁ t : ℝ} (ht₁ : 0 < t₁) (htt₁ : t₁ ≤ t) (htT : t < T)
    (x : EuclideanSpace ℝ (Fin N)) :
    u t x = TauCeti.heatCauchyPotential (u t₁) (t - t₁) x +
      TauCeti.heatDuhamelPotential (fun r y ↦ F (u (t₁ + r) y)) (t - t₁) x := by
  rcases htt₁.eq_or_lt with rfl | ht₁t
  · simp
  obtain ⟨M, _, hM⟩ := hu.exists_abs_le ht₁ htt₁ htT
  obtain ⟨B_F, hBF⟩ := isCompact_Icc.exists_bound_of_continuousOn hF.continuousOn
  have hu_cont : ContinuousOn (Function.uncurry u) (Icc t₁ t ×ˢ univ) :=
    hu.continuousOn.mono (prod_mono (fun s hs ↦ ⟨ht₁.trans_le hs.1, hs.2.trans_lt htT⟩)
      (subset_univ _))
  set f : ℝ → EuclideanSpace ℝ (Fin N) → ℝ := fun s y ↦ F (u s y)
  have hf_cont : ContinuousOn (Function.uncurry f) (Icc t₁ t ×ˢ univ) :=
    hF.comp_continuousOn hu_cont
  have hf_bd : ∀ s ∈ Icc t₁ t, ∀ y, |f s y| ≤ max B_F 0 := fun s hs y ↦ by
    have h0 := hBF (u s y) (abs_le.mp (hM s hs y))
    rw [Real.norm_eq_abs] at h0; exact h0.trans (le_max_left _ _)
  have hmild := heatMildExpr_of_bounded_classical ht₁t hu_cont hM hf_cont
    hf_bd (fun s hs y ↦ hu.differentiableAt ⟨ht₁.trans hs.1, hs.2.trans htT⟩ y)
    (fun s hs y ↦ (hu.contDiff_two ⟨ht₁.trans hs.1, hs.2.trans htT⟩).contDiffAt)
    (fun s hs y ↦ by rw [hu.deriv_eq ⟨ht₁.trans hs.1, hs.2.trans htT⟩ y]; ring)
    t ⟨htt₁, le_rfl⟩ x
  rw [hmild, heatMildExpr_def]
  congr 1
  rw [TauCeti.heatDuhamelPotential_def]
  have hshift := intervalIntegral.integral_comp_add_left
    (f := fun s ↦ TauCeti.heatCauchyPotential (f s) (t - s) x) (a := 0) (b := t - t₁) t₁
  simp only [add_zero, add_sub_cancel] at hshift
  rw [← hshift]
  refine intervalIntegral.integral_congr_ae_restrict ?_
  rw [uIoc_of_le (sub_nonneg.mpr htt₁), ← restrict_Ioo_eq_restrict_Ioc]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  rw [show t - (t₁ + r) = t - t₁ - r by ring]
  exact TauCeti.heatCauchyPotential_eq_convolution (f (t₁ + r)) (sub_pos.mpr hr.2) x

end UniquenessExistenceDuhamel

/-! ### Duhamel spatial derivative and Schauder subslab engine -/

section BootstrapHelpers

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- Spatial Fréchet derivative of a Duhamel potential passes onto the spatial Fréchet derivative of
the forcing when each positive slice is `C¹` with uniformly bounded derivative
. -/
theorem fderiv_heatDuhamelPotential_eq_fderiv
    {f : ℝ → E → ℝ} {M₀ M₁ τ : ℝ} (hτ : 0 ≤ τ)
    (hf : StronglyMeasurable (Function.uncurry f))
    (hfM₀ : ∀ r ∈ Ioo 0 τ, ∀ y, |f r y| ≤ M₀)
    (hf_cd : ∀ r ∈ Ioo 0 τ, ContDiff ℝ 1 (f r))
    (hfM₁ : ∀ r ∈ Ioo 0 τ, ∀ y, ‖fderiv ℝ (f r) y‖ ≤ M₁) (x : E) :
    fderiv ℝ (TauCeti.heatDuhamelPotential f τ) x =
      TauCeti.heatDuhamelPotential (fun r y ↦ fderiv ℝ (f r) y) τ x := by
  rcases hτ.eq_or_lt with rfl | hτ_pos
  · simp
  have hae₀ : ∀ᵐ r ∂volume.restrict (Ioo 0 τ), ∀ᵐ y, ‖f r y‖ ≤ M₀ :=
    (ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun r hr ↦
      ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; exact hfM₀ r hr y)
  let curry1 : ContinuousMultilinearMap ℝ (fun _ : Fin 1 ↦ E) ℝ →L[ℝ] (E →L[ℝ] ℝ) :=
    (continuousMultilinearCurryFin1 ℝ E ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  have hcurry : ∀ (g : E → ℝ) (z : E), fderiv ℝ g z = curry1 (iteratedFDeriv ℝ 1 g z) := by
    intro g z; ext v; simp [curry1]
  have hint := TauCeti.intervalIntegrable_iteratedFDeriv_heatKernel_convolution
    hf hae₀ hτ_pos le_rfl x
  rw [hcurry, congrFun (TauCeti.iteratedFDeriv_heatDuhamelPotential hf hae₀ hτ_pos le_rfl) x,
    ← curry1.intervalIntegral_comp_comm hint, TauCeti.heatDuhamelPotential_def]
  refine intervalIntegral.integral_congr_ae_restrict ?_
  rw [uIoc_of_le hτ, ← restrict_Ioo_eq_restrict_Ioc]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  have hpos : 0 < τ - r := sub_pos.mpr hr.2
  rw [← hcurry (TauCeti.heatKernel (τ - r) ⋆ f r) x,
    ← TauCeti.heatCauchyPotential_eq_convolution_fun (f r) hpos,
    ← TauCeti.heatCauchyPotential_eq_convolution (fun y ↦ fderiv ℝ (f r) y) hpos x,
    congrFun (TauCeti.fderiv_heatCauchyPotential (hf_cd r hr) (hfM₁ r hr) (τ - r)) x]

omit [MeasurableSpace E] [BorelSpace E] [CompleteSpace V] in
/-- Joint continuity of `Δ (w p.1) p.2` from that of `iteratedFDeriv ℝ 2 (w p.1) p.2`. -/
private lemma continuousOn_laplacian_of_iteratedFDeriv_two {S : Set (ℝ × E)} {w : ℝ → E → V}
    (h : ContinuousOn (fun p : ℝ × E ↦ iteratedFDeriv ℝ 2 (w p.1) p.2) S) :
    ContinuousOn (fun p : ℝ × E ↦ Δ (w p.1) p.2) S := by
  let trMap : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ E) V →L[ℝ] V :=
    ∑ i, ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ E) V
      ![stdOrthonormalBasis ℝ E i, stdOrthonormalBasis ℝ E i]
  exact (trMap.continuous.comp_continuousOn h).congr fun p _ ↦
    TauCeti.laplacian_eq_traceL_iteratedFDeriv (w p.1) p.2

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Spatial `α`-Hölder estimate for `y ↦ deriv Φ (w y) • fderiv ℝ w y` when `|w| ≤ M`,
`‖fderiv w‖ ≤ C₁`, `‖fderiv (fderiv w)‖ ≤ C₂`, and `deriv Φ` is bounded by `L_F` and `H_F`-Hölder
on `[-M, M]`. -/
private lemma holderWith_deriv_smul_fderiv
    {α L_F H_F : ℝ≥0} (hα₁ : α ≤ 1)
    {Φ : ℝ → ℝ} {M C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hF_bd : ∀ r ∈ Icc (-M) M, |deriv Φ r| ≤ (L_F : ℝ))
    (hF_hol : HolderOnWith H_F α (deriv Φ) (Icc (-M) M))
    {w : E → ℝ} (hw_cd : ContDiff ℝ 2 w) (hw_bd : ∀ y, |w y| ≤ M)
    (hw_d1 : ∀ y, ‖fderiv ℝ w y‖ ≤ C₁) (hw_d2 : ∀ y, ‖fderiv ℝ (fderiv ℝ w) y‖ ≤ C₂) :
    HolderWith (H_F * C₁.toNNReal ^ (1 + (α : ℝ)) + L_F * C₂.toNNReal +
      2 * L_F * C₁.toNNReal) α (fun y : E ↦ deriv Φ (w y) • fderiv ℝ w y) := by
  have hα_le : (α : ℝ) ≤ 1 := hα₁
  have hC₁_eq : (C₁.toNNReal : ℝ) = C₁ := Real.coe_toNNReal C₁ hC₁
  have hC₂_eq : (C₂.toNNReal : ℝ) = C₂ := Real.coe_toNNReal C₂ hC₂
  set K_near : ℝ≥0 := H_F * C₁.toNNReal ^ (1 + (α : ℝ)) + L_F * C₂.toNNReal
  set D_osc : ℝ≥0 := 2 * L_F * C₁.toNNReal
  rw [← holderOnWith_univ]
  have h := HolderOnWith.of_dist_lt_of_dist_le
    (f := fun y : E ↦ deriv Φ (w y) • fderiv ℝ w y)
    (K := K_near) (D := D_osc) (δ := 1) (r := α) (s := univ) zero_lt_one
    (fun x _ y _ hxy ↦ ?_) (fun x _ y _ ↦ ?_)
  · simpa [one_rpow] using h
  · rw [dist_eq_norm] at hxy ⊢
    have hw_diff : |w x - w y| ≤ C₁ * ‖x - y‖ := by
      have hm := Convex.norm_image_sub_le_of_norm_fderiv_le
        (fun z _ ↦ (hw_cd.of_le one_le_two).differentiable one_ne_zero z)
        (fun z _ ↦ hw_d1 z) convex_univ (mem_univ y) (mem_univ x)
      rwa [Real.norm_eq_abs] at hm
    have hfd_diff : ‖fderiv ℝ w x - fderiv ℝ w y‖ ≤ C₂ * ‖x - y‖ :=
      Convex.norm_image_sub_le_of_norm_fderiv_le
        (fun z _ ↦ (hw_cd.fderiv_right (by norm_num)).differentiable one_ne_zero z)
        (fun z _ ↦ hw_d2 z) convex_univ (mem_univ y) (mem_univ x)
    have hdF_diff : |deriv Φ (w x) - deriv Φ (w y)| ≤
        (H_F : ℝ) * C₁ ^ (α : ℝ) * ‖x - y‖ ^ (α : ℝ) := by
      have h1 := hF_hol.dist_le (abs_le.mp (hw_bd x)) (abs_le.mp (hw_bd y))
      rw [Real.dist_eq, Real.dist_eq] at h1
      calc |deriv Φ (w x) - deriv Φ (w y)|
          ≤ (H_F : ℝ) * |w x - w y| ^ (α : ℝ) := h1
        _ ≤ (H_F : ℝ) * (C₁ * ‖x - y‖) ^ (α : ℝ) := by gcongr
        _ = (H_F : ℝ) * C₁ ^ (α : ℝ) * ‖x - y‖ ^ (α : ℝ) := by
            rw [mul_rpow hC₁ (norm_nonneg _), mul_assoc]
    have hpow_le : ‖x - y‖ ≤ ‖x - y‖ ^ (α : ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg _) hxy.le α.coe_nonneg hα_le
    have hsplit : deriv Φ (w x) • fderiv ℝ w x - deriv Φ (w y) • fderiv ℝ w y =
        (deriv Φ (w x) - deriv Φ (w y)) • fderiv ℝ w x +
          deriv Φ (w y) • (fderiv ℝ w x - fderiv ℝ w y) := by rw [sub_smul, smul_sub]; abel
    rw [hsplit]
    have ht1 : ‖(deriv Φ (w x) - deriv Φ (w y)) • fderiv ℝ w x‖ ≤
        (H_F : ℝ) * C₁ ^ (1 + (α : ℝ)) * ‖x - y‖ ^ (α : ℝ) := by
      rw [norm_smul, Real.norm_eq_abs]
      have hpow_c1 : C₁ ^ (α : ℝ) * C₁ = C₁ ^ (1 + (α : ℝ)) := by
        rcases hC₁.eq_or_lt with rfl | hpos
        · rw [mul_zero, zero_rpow (by positivity)]
        · rw [add_comm, rpow_add_one hpos.ne']
      calc |deriv Φ (w x) - deriv Φ (w y)| * ‖fderiv ℝ w x‖
          ≤ ((H_F : ℝ) * C₁ ^ (α : ℝ) * ‖x - y‖ ^ (α : ℝ)) * C₁ :=
            mul_le_mul hdF_diff (hw_d1 x) (norm_nonneg _) (by positivity)
        _ = (H_F : ℝ) * C₁ ^ (1 + (α : ℝ)) * ‖x - y‖ ^ (α : ℝ) := by rw [← hpow_c1]; ring
    have ht2 : ‖deriv Φ (w y) • (fderiv ℝ w x - fderiv ℝ w y)‖ ≤
        (L_F : ℝ) * C₂ * ‖x - y‖ ^ (α : ℝ) := by
      rw [norm_smul, Real.norm_eq_abs]
      calc |deriv Φ (w y)| * ‖fderiv ℝ w x - fderiv ℝ w y‖
          ≤ (L_F : ℝ) * (C₂ * ‖x - y‖) :=
            mul_le_mul (hF_bd (w y) (abs_le.mp (hw_bd y))) hfd_diff (norm_nonneg _) L_F.coe_nonneg
        _ ≤ (L_F : ℝ) * C₂ * ‖x - y‖ ^ (α : ℝ) := by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_left hpow_le (mul_nonneg L_F.coe_nonneg hC₂)
    calc ‖(deriv Φ (w x) - deriv Φ (w y)) • fderiv ℝ w x +
            deriv Φ (w y) • (fderiv ℝ w x - fderiv ℝ w y)‖
        ≤ (H_F : ℝ) * C₁ ^ (1 + (α : ℝ)) * ‖x - y‖ ^ (α : ℝ) +
            (L_F : ℝ) * C₂ * ‖x - y‖ ^ (α : ℝ) := (norm_add_le _ _).trans (add_le_add ht1 ht2)
      _ = (K_near : ℝ) * dist x y ^ (α : ℝ) := by
          rw [dist_eq_norm]; simp only [K_near]; push_cast; rw [hC₁_eq, hC₂_eq]; ring
  · rw [dist_eq_norm]
    have hx_bd : ‖deriv Φ (w x) • fderiv ℝ w x‖ ≤ (L_F : ℝ) * C₁ := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (hF_bd (w x) (abs_le.mp (hw_bd x))) (hw_d1 x) (norm_nonneg _) L_F.coe_nonneg
    have hy_bd : ‖deriv Φ (w y) • fderiv ℝ w y‖ ≤ (L_F : ℝ) * C₁ := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (hF_bd (w y) (abs_le.mp (hw_bd y))) (hw_d1 y) (norm_nonneg _) L_F.coe_nonneg
    calc ‖deriv Φ (w x) • fderiv ℝ w x - deriv Φ (w y) • fderiv ℝ w y‖
        ≤ (L_F : ℝ) * C₁ + (L_F : ℝ) * C₁ := (norm_sub_le _ _).trans (add_le_add hx_bd hy_bd)
      _ = (D_osc : ℝ) := by simp only [D_osc]; push_cast; rw [hC₁_eq]; ring

/-- Joint continuity of `iteratedFDeriv ℝ 2 (heatCauchyPotential g τ) x` on `Ici δ ×ˢ univ`
(`δ > 0`) for bounded measurable `g : E → V`. -/
private lemma continuousOn_iteratedFDeriv_two_heatCauchyPotential
    {g : E → V} {M δ : ℝ} (hδ : 0 < δ)
    (hg : AEStronglyMeasurable g) (hM : ∀ y, ‖g y‖ ≤ M) :
    ContinuousOn
      (fun p : ℝ × E ↦ iteratedFDeriv ℝ 2 (TauCeti.heatCauchyPotential g p.1) p.2)
      (Ici δ ×ˢ univ) := by
  set ε : ℝ := δ / 2
  have hε : 0 < ε := half_pos hδ
  set φ : E → V := TauCeti.heatKernel ε ⋆ g
  have hφ_cd3 : ContDiff ℝ 3 φ :=
    (TauCeti.contDiff_heatKernel_convolution hε (ae_of_all _ hM)).of_le (by simp)
  have hφ_cd2 : ContDiff ℝ 2 φ := hφ_cd3.of_le (by norm_num)
  have hφ_d1 : ∀ y, ‖fderiv ℝ φ y‖ ≤
      (∫ z : E, ‖iteratedFDeriv ℝ 1 (TauCeti.heatKernel ε) z‖) * M := fun y ↦ by
    rw [← norm_iteratedFDeriv_one]
    exact TauCeti.norm_iteratedFDeriv_heatKernel_convolution_le hε (ae_of_all _ hM) 1 y
  have hφ_d2 : ∀ y, ‖fderiv ℝ (fderiv ℝ φ) y‖ ≤
      (∫ z : E, ‖iteratedFDeriv ℝ 2 (TauCeti.heatKernel ε) z‖) * M := fun y ↦ by
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    exact TauCeti.norm_iteratedFDeriv_heatKernel_convolution_le hε (ae_of_all _ hM) 2 y
  have hshift_ε : Continuous (fun p : ℝ × E ↦ (p.1 - ε, p.2)) := by fun_prop
  have hcont_fd2 : Continuous
      (fun p : ℝ × E ↦ TauCeti.heatCauchyPotential (fderiv ℝ (fderiv ℝ φ)) (p.1 - ε) p.2) :=
    (TauCeti.continuous_heatCauchyPotential
      ((hφ_cd3.fderiv_right (by norm_num)).continuous_fderiv one_ne_zero) hφ_d2).comp hshift_ε
  have hcont_iso : Continuous
      (fun p : ℝ × E ↦ (TauCeti.continuousMultilinearCurryFin2 ℝ E V).symm
        (TauCeti.heatCauchyPotential (fderiv ℝ (fderiv ℝ φ)) (p.1 - ε) p.2)) :=
    (TauCeti.continuousMultilinearCurryFin2 ℝ E V).symm.continuous.comp hcont_fd2
  refine hcont_iso.continuousOn.congr fun p hp ↦ ?_
  have hp_ge : δ ≤ p.1 := hp.1
  have hp_pos : 0 < p.1 := hδ.trans_le hp_ge
  have hpε_pos : 0 < p.1 - ε := by dsimp [ε]; linarith
  have hslice : TauCeti.heatCauchyPotential g p.1 = TauCeti.heatCauchyPotential φ (p.1 - ε) := by
    rw [TauCeti.heatCauchyPotential_eq_convolution_fun g hp_pos,
      TauCeti.heatCauchyPotential_eq_convolution_fun φ hpε_pos]
    have hassoc := MeasureTheory.convolution_assoc_of_integrable_of_ae_norm_le
      (ContinuousLinearMap.lsmul ℝ ℝ) (ContinuousLinearMap.lsmul ℝ ℝ)
      (ContinuousLinearMap.lsmul ℝ ℝ) (ContinuousLinearMap.lsmul ℝ ℝ) (fun a b c ↦ mul_smul a b c)
      (TauCeti.integrable_heatKernel hpε_pos) (TauCeti.integrable_heatKernel hε) hg
      (ae_of_all _ hM)
    rw [TauCeti.heatKernel_convolution_heatKernel hpε_pos hε, sub_add_cancel] at hassoc
    exact hassoc
  have hfd2_eq : fderiv ℝ (fderiv ℝ (TauCeti.heatCauchyPotential g p.1)) p.2 =
      TauCeti.heatCauchyPotential (fderiv ℝ (fderiv ℝ φ)) (p.1 - ε) p.2 := by
    rw [hslice, TauCeti.fderiv_heatCauchyPotential (hφ_cd2.of_le one_le_two) hφ_d1,
      TauCeti.fderiv_heatCauchyPotential (hφ_cd2.fderiv_right (by norm_num)) hφ_d2]
  dsimp only
  rw [← hfd2_eq, ← TauCeti.continuousMultilinearCurryFin2_iteratedFDeriv_two,
    LinearIsometryEquiv.symm_apply_apply]

/-- **Banach-space-valued Schauder subslab step:** for `t₀ < t₁ ≤ t₂`, `0 < α < 1`, and a mild sum
`w t = heatCauchyPotential w₀ (t - t₀) + heatDuhamelPotential g (t - t₀)` valued in `V`, there is a
constant `C > 0` depending only on `(E, V, α, H, t₁ - t₀, t₂ - t₀, M₀)` such that on `[t₁, t₂]`
each slice `w t` is `C²` with `‖D²(w t)‖ ≤ C`, `D² w` is jointly continuous on `[t₁, t₂] × E`, and
`∂_t w = Δ w + g(· - t₀)` holds on `(t₁, t₂) × E`. -/
private lemma exists_c2_duhamel_subslab {α H : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {t₀ t₁ t₂ M₀ : ℝ} (ht₀₁ : t₀ < t₁) (ht₁₂ : t₁ ≤ t₂) (hM₀ : 0 ≤ M₀) :
    ∃ C > 0, ∀ {w₀ : E → V} {g w : ℝ → E → V} {M_g : ℝ},
      AEStronglyMeasurable w₀ → (∀ y, ‖w₀ y‖ ≤ M₀) →
      Continuous (Function.uncurry g) → (∀ r y, ‖g r y‖ ≤ M_g) →
      (∀ r ∈ Ioo 0 (t₂ - t₀), HolderWith H α (g r)) →
      (∀ t ∈ Icc t₀ t₂, ∀ x,
        w t x = TauCeti.heatCauchyPotential w₀ (t - t₀) x +
          TauCeti.heatDuhamelPotential g (t - t₀) x) →
      (∀ t ∈ Icc t₁ t₂, ContDiff ℝ 2 (w t) ∧ ∀ x, ‖iteratedFDeriv ℝ 2 (w t) x‖ ≤ C) ∧
      ContinuousOn (fun p : ℝ × E ↦ iteratedFDeriv ℝ 2 (w p.1) p.2) (Icc t₁ t₂ ×ˢ univ) ∧
      (∀ t ∈ Ioo t₁ t₂, ∀ x, HasDerivAt (fun s ↦ w s x) (Δ (w t) x + g (t - t₀) x) t) := by
  obtain ⟨K₂_raw, hK₂⟩ := TauCeti.exists_integral_norm_iteratedFDeriv_heatKernel_le (E := E) 2
  obtain ⟨Kd₂_raw, hKd₂⟩ :=
    TauCeti.exists_norm_iteratedFDeriv_two_heatDuhamelPotential_le (E := E) (F := V) hα₀
  set K₂ : ℝ := max K₂_raw 0; set Kd₂ : ℝ := max Kd₂_raw 0
  have hK₂_nn : 0 ≤ K₂ := le_max_right _ _
  set δ : ℝ := t₁ - t₀; set L : ℝ := t₂ - t₀
  have hδ : 0 < δ := sub_pos.mpr ht₀₁
  have hL : 0 < L := sub_pos.mpr (ht₀₁.trans_le ht₁₂)
  set C : ℝ := K₂ * δ ^ (-(2 : ℝ) / 2) * M₀ + Kd₂ * (H : ℝ) * L ^ ((α : ℝ) / 2) + 1
  refine ⟨C, by positivity, fun {w₀ g w M_g} hw₀ hw₀_bd hg_cont hg_bd hg_hol hw_eq ↦ ?_⟩
  have hae_bd_L : ∀ᵐ r ∂volume.restrict (Ioo 0 L), ∀ᵐ y, ‖g r y‖ ≤ M_g :=
    ae_of_all _ fun r ↦ ae_of_all _ fun y ↦ hg_bd r y
  have hae_hol_L : ∀ᵐ r ∂volume.restrict (Ioo 0 L), HolderWith H α (g r) :=
    (ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ hg_hol)
  have hparts_cd2 : ∀ t ∈ Icc t₁ t₂, ContDiff ℝ 2 (TauCeti.heatCauchyPotential w₀ (t - t₀)) ∧
      ContDiff ℝ 2 (TauCeti.heatDuhamelPotential g (t - t₀)) := fun t ht ↦ by
    have hpos : 0 < t - t₀ := by linarith [ht.1]
    have hle_L : t - t₀ ≤ L := sub_le_sub_right ht.2 t₀
    refine ⟨?_, TauCeti.contDiff_heatDuhamelPotential_of_holderWith hg_cont.stronglyMeasurable
      (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hle_L) hae_bd_L)
      (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hle_L) hae_hol_L) hα₀ hpos⟩
    rw [TauCeti.heatCauchyPotential_eq_convolution_fun w₀ hpos]
    exact (TauCeti.contDiff_heatKernel_convolution hpos (ae_of_all _ hw₀_bd)).of_le (by simp)
  have hbound : ∀ t ∈ Icc t₁ t₂, ContDiff ℝ 2 (w t) ∧ ∀ x, ‖iteratedFDeriv ℝ 2 (w t) x‖ ≤ C := by
    intro t ht
    have hpos : 0 < t - t₀ := by linarith [ht.1]
    have hδ_le : δ ≤ t - t₀ := sub_le_sub_right ht.1 t₀
    have hle_L : t - t₀ ≤ L := sub_le_sub_right ht.2 t₀
    obtain ⟨hcd_c, hcd_d⟩ := hparts_cd2 t ht
    have hslice : w t = TauCeti.heatCauchyPotential w₀ (t - t₀) +
        TauCeti.heatDuhamelPotential g (t - t₀) := funext (hw_eq t ⟨ht₀₁.le.trans ht.1, ht.2⟩)
    refine ⟨hslice ▸ hcd_c.add hcd_d, fun x ↦ ?_⟩
    rw [hslice, iteratedFDeriv_add_apply hcd_c.contDiffAt hcd_d.contDiffAt]
    have hb1 : ‖iteratedFDeriv ℝ 2 (TauCeti.heatCauchyPotential w₀ (t - t₀)) x‖ ≤
        K₂ * δ ^ (-(2 : ℝ) / 2) * M₀ := by
      rw [TauCeti.heatCauchyPotential_eq_convolution_fun w₀ hpos]
      have h1 := TauCeti.norm_iteratedFDeriv_heatKernel_convolution_le hpos
        (ae_of_all _ hw₀_bd) 2 x
      have h2 := (hK₂ (t - t₀) hpos).trans
        (mul_le_mul_of_nonneg_right (le_max_left K₂_raw 0) (by positivity))
      have hpow : (t - t₀) ^ (-(2 : ℝ) / 2) ≤ δ ^ (-(2 : ℝ) / 2) :=
        rpow_le_rpow_of_nonpos hδ hδ_le (by norm_num)
      exact h1.trans ((mul_le_mul_of_nonneg_right (by simpa using h2) hM₀).trans
        (by nlinarith [mul_le_mul_of_nonneg_left hpow hK₂_nn]))
    have hb2 : ‖iteratedFDeriv ℝ 2 (TauCeti.heatDuhamelPotential g (t - t₀)) x‖ ≤
        Kd₂ * (H : ℝ) * L ^ ((α : ℝ) / 2) := by
      have h1 := hKd₂ hg_cont.stronglyMeasurable
        (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hle_L) hae_bd_L)
        (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hle_L) hae_hol_L) hpos x
      have hpow : (t - t₀) ^ ((α : ℝ) / 2) ≤ L ^ ((α : ℝ) / 2) :=
        rpow_le_rpow hpos.le hle_L (by positivity)
      exact (h1.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) H.coe_nonneg) (by positivity))).trans
        (mul_le_mul_of_nonneg_left hpow (by positivity))
    exact (norm_add_le _ _).trans ((add_le_add hb1 hb2).trans (by dsimp [C]; linarith))
  have hcont_d2 :
      ContinuousOn (fun p : ℝ × E ↦ iteratedFDeriv ℝ 2 (w p.1) p.2) (Icc t₁ t₂ ×ˢ univ) := by
    let shift0 : ℝ × E → ℝ × E := fun p ↦ (p.1 - t₀, p.2)
    have hshift0 : Continuous shift0 := by dsimp [shift0]; fun_prop
    have hc1 : ContinuousOn
        (fun p : ℝ × E ↦ iteratedFDeriv ℝ 2 (TauCeti.heatCauchyPotential w₀ (p.1 - t₀)) p.2)
        (Icc t₁ t₂ ×ˢ univ) :=
      ((continuousOn_iteratedFDeriv_two_heatCauchyPotential hδ hw₀ hw₀_bd).comp
        (hshift0.continuousOn (s := Icc t₁ t₂ ×ˢ univ))
        fun p hp ↦ ⟨sub_le_sub_right hp.1.1 t₀, mem_univ p.2⟩).congr fun _ _ ↦ rfl
    obtain ⟨_, h_hol_s⟩ :=
      TauCeti.exists_holderWith_iteratedFDeriv_two_heatDuhamelPotential_slab (E := E) (F := V)
        hα₀ hα₁
    let L_nn : ℝ≥0 := ⟨L, hL.le⟩
    have hslab := h_hol_s (T := (L_nn : ℝ)) (M := M_g) (H := H) hg_cont.stronglyMeasurable
      hae_bd_L hae_hol_L
    let ψ : (Icc t₁ t₂ ×ˢ (univ : Set E)) → TauCeti.ParabolicSpaceTime.slab (E := E) 0 L_nn :=
      fun p ↦ TauCeti.ParabolicSpaceTime.slabMk p.val.2
        ⟨p.val.1 - t₀, sub_nonneg.mpr
            (ht₀₁.le.trans p.property.1.1), sub_le_sub_right p.property.1.2 t₀⟩
    have hψ : Continuous ψ := TauCeti.ParabolicSpaceTime.continuous_slabMk.comp
      ((continuous_snd.comp continuous_subtypeVal).prodMk
        (Continuous.subtype_mk ((continuous_fst.comp continuous_subtypeVal).sub continuous_const)
          _))
    have hc2 : ContinuousOn
        (fun p : ℝ × E ↦ iteratedFDeriv ℝ 2 (TauCeti.heatDuhamelPotential g (p.1 - t₀)) p.2)
        (Icc t₁ t₂ ×ˢ univ) :=
      continuousOn_iff_continuous_domRestrict.mpr <| ((hslab.continuous hα₀).comp hψ).congr fun p ↦
        by simp [ψ, TauCeti.ParabolicSpaceTime.time_slabMk, TauCeti.ParabolicSpaceTime.space_slabMk]
    refine (hc1.add hc2).congr fun p hp ↦ ?_
    obtain ⟨hcd_c, hcd_d⟩ := hparts_cd2 p.1 hp.1
    dsimp only [Pi.add_apply]
    rw [funext (hw_eq p.1 ⟨ht₀₁.le.trans hp.1.1, hp.1.2⟩)]
    exact iteratedFDeriv_add_apply hcd_c.contDiffAt hcd_d.contDiffAt
  refine ⟨hbound, hcont_d2, fun t ht x ↦ ?_⟩
  have ht_pos : t - t₀ ∈ Ioo 0 L := ⟨sub_pos.mpr (ht₀₁.trans ht.1), sub_lt_sub_right ht.2 t₀⟩
  have hd_c := (TauCeti.hasDerivAt_heatCauchyPotential_of_ae_norm_le
    (ae_of_all _ hw₀_bd) ht_pos.1 x).comp_sub_const t t₀
  have hd_d := (TauCeti.hasDerivAt_heatDuhamelPotential hg_cont.stronglyMeasurable hae_bd_L
    hae_hol_L hα₀ (hα₁.trans (by norm_num)) ht_pos
    (hg_cont.comp (by fun_prop : Continuous fun r : ℝ ↦ (r, x))).continuousAt).comp_sub_const t t₀
  obtain ⟨hcd_c, hcd_d⟩ := hparts_cd2 t ⟨ht.1.le, ht.2.le⟩
  have hlap : Δ (w t) x = Δ (TauCeti.heatCauchyPotential w₀ (t - t₀)) x +
      Δ (TauCeti.heatDuhamelPotential g (t - t₀)) x := by
    rw [funext (hw_eq t ⟨ht₀₁.le.trans ht.1.le, ht.2.le⟩)]
    exact hcd_c.contDiffAt.laplacian_add hcd_d.contDiffAt
  rw [hlap, add_assoc]
  refine (hd_c.add hd_d).congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds (ht₀₁.trans ht.1) ht.2] with s hs; exact hw_eq s hs x

end BootstrapHelpers

/-! ### Three-step parabolic bootstrap regularity and global derivative bounds -/

section BootstrapEngine

variable {N : ℕ}

/-- **Core quantitative three-step parabolic bootstrap on `[t_a, t_b] × ℝ^N`.**
Given `0 < α < 1`, `HasLocallyHolderDeriv α F`, `IsClassicalSemilinearHeatSol F T u`, and a bound
`|u| ≤ M` on `[t_a / 2, t_b] × ℝ^N` (`0 < t_a ≤ t_b < T`), there is a constant `B > 0` depending
**only** on `(N, α, F, t_a, t_b, M)` such that on `[t_a, t_b]`, `u t` is `C³`,
`∂_t (∇ u) = ∇ (∂_t u)` on `(t_a, t_b) × ℝ^N`, all derivatives up to `D³ u` and `∇(∂_t u)` are
bounded by `B`, and `u`, `∇u`, `Δu`, `∂_t u`, `∇(∂_t u)` are jointly continuous on
`Icc t_a t_b ×ˢ univ`. -/
theorem exists_uniform_deriv_bounds_of_isClassicalSemilinearHeatSol
    (N : ℕ) {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {F : ℝ → ℝ} (hF : HasLocallyHolderDeriv α F)
    {t_a t_b M : ℝ} (hta : 0 < t_a) (htab : t_a ≤ t_b) (hM : 0 ≤ M) :
    ∃ B > 0, ∀ {T : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ},
      t_b < T →
      IsClassicalSemilinearHeatSol F T u →
      (∀ t ∈ Icc (t_a / 2) t_b, ∀ x, |u t x| ≤ M) →
      (∀ t ∈ Icc t_a t_b, ContDiff ℝ 3 (u t)) ∧
      (∀ t ∈ Ioo t_a t_b, ∀ x,
        HasDerivAt (fun s ↦ ∇ (u s) x) (∇ (fun y ↦ deriv (fun s ↦ u s y) t) x) t) ∧
      (∀ t ∈ Icc t_a t_b, ∀ x,
        |u t x| ≤ B ∧ ‖∇ (u t) x‖ ≤ B ∧ ‖iteratedFDeriv ℝ 2 (u t) x‖ ≤ B ∧
        |Δ (u t) x| ≤ B ∧ ‖iteratedFDeriv ℝ 3 (u t) x‖ ≤ B ∧
        |deriv (fun s ↦ u s x) t| ≤ B ∧ ‖∇ (fun y ↦ deriv (fun s ↦ u s y) t) x‖ ≤ B) ∧
      ContinuousOn (Function.uncurry u) (Icc t_a t_b ×ˢ univ) ∧
      ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦ ∇ (u p.1) p.2)
        (Icc t_a t_b ×ˢ univ) ∧
      ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦ Δ (u p.1) p.2)
        (Icc t_a t_b ×ˢ univ) ∧
      ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦ deriv (fun s ↦ u s p.2) p.1)
        (Icc t_a t_b ×ˢ univ) ∧
      ContinuousOn
        (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦ ∇ (fun y ↦ deriv (fun s ↦ u s y) p.1) p.2)
        (Icc t_a t_b ×ˢ univ) := by
  set τ₀ : ℝ := t_a / 2; set τ₁ : ℝ := 2 * t_a / 3; set τ₂ : ℝ := 5 * t_a / 6
  have hτ₀_pos : 0 < τ₀ := half_pos hta
  have hτ₀₁ : τ₀ < τ₁ := by dsimp [τ₀, τ₁]; linarith
  have hτ₁₂ : τ₁ < τ₂ := by dsimp [τ₁, τ₂]; linarith
  have hτ₂a : τ₂ < t_a := by dsimp [τ₂]; linarith
  obtain ⟨M_F, hMF_nn, L_F, hF_bd, hFd_bd, hF_lip⟩ :=
    exists_bounds_on_Icc_of_contDiff_one hF.contDiff M
  obtain ⟨H_F, hF_hol⟩ := hF.exists_holderOnWith hM
  obtain ⟨C₁, hC₁_pos, _, hStep1_gen⟩ :=
    exists_uniform_spatial_fderiv_and_parabolic_holder_of_heatMildExpr
      (E := EuclideanSpace ℝ (Fin N)) hτ₀₁ (hτ₁₂.le.trans (hτ₂a.le.trans htab)) hM hMF_nn
  set H₁ : ℝ≥0 := L_F * C₁.toNNReal + 2 * M_F.toNNReal
  obtain ⟨C₂, hC₂_pos, hStep2_gen⟩ :=
    exists_c2_duhamel_subslab (E := EuclideanSpace ℝ (Fin N)) (V := ℝ) (H := H₁)
      hα₀ hα₁ hτ₁₂ (hτ₂a.le.trans htab) hM
  set H₂ : ℝ≥0 := H_F * C₁.toNNReal ^ (1 + (α : ℝ)) + L_F * C₂.toNNReal + 2 * L_F * C₁.toNNReal
  obtain ⟨C₃, hC₃_pos, hStep3_gen⟩ :=
    exists_c2_duhamel_subslab (E := EuclideanSpace ℝ (Fin N))
      (V := EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ) (H := H₂) hα₀ hα₁ hτ₂a htab hC₁_pos.le
  set B : ℝ := M + C₁ + C₂ + (N : ℝ) * C₂ + C₃ + ((N : ℝ) * C₂ + M_F) +
    ((N : ℝ) * C₃ + (L_F : ℝ) * C₁) + 1
  refine ⟨B, by positivity, fun {T u} htbT hu hu_bd ↦ ?_⟩
  have hfin : (Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) : ℝ) = N := by simp
  let cl0 : ℝ → ℝ := fun s ↦ max τ₀ (min t_b s)
  have hcl0_mem : ∀ s, cl0 s ∈ Icc τ₀ t_b := fun s ↦
    ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hcl0_eq : ∀ {s}, s ∈ Icc τ₀ t_b → cl0 s = s := fun hs ↦ by
    simp [cl0, min_eq_right hs.2, max_eq_right hs.1]
  have hcl0_cont : Continuous cl0 := continuous_const.max (continuous_const.min continuous_id)
  have hu_cont_0 : ContinuousOn (Function.uncurry u) (Icc τ₀ t_b ×ˢ univ) :=
    hu.continuousOn.mono (prod_mono (fun s hs ↦ ⟨hτ₀_pos.trans_le hs.1, hs.2.trans_lt htbT⟩)
      (subset_univ _))
  set f_cl : ℝ → EuclideanSpace ℝ (Fin N) → ℝ := fun s y ↦ F (u (cl0 s) y)
  have hf_cl_cont : Continuous (Function.uncurry f_cl) :=
    hF.continuous.comp (hu_cont_0.comp_continuous (hcl0_cont.prodMap continuous_id)
      fun p ↦ ⟨hcl0_mem p.1, mem_univ p.2⟩)
  have hf_cl_bd : ∀ s y, |f_cl s y| ≤ M_F := fun s y ↦
    hF_bd _ (abs_le.mp (hu_bd (cl0 s) (hcl0_mem s) y))
  have hmild_cl : ∀ {t_s t : ℝ}, τ₀ ≤ t_s → t_s ≤ t → t ≤ t_b → ∀ x : EuclideanSpace ℝ (Fin N),
      u t x = TauCeti.heatCauchyPotential (u t_s) (t - t_s) x +
        TauCeti.heatDuhamelPotential (fun r y ↦ f_cl (t_s + r) y) (t - t_s) x := by
    intro t_s t hts0 htst httb x
    rw [eq_heatCauchyPotential_add_heatDuhamelPotential_of_isClassicalSemilinearHeatSol
      hF.continuous hu (hτ₀_pos.trans_le hts0) htst (httb.trans_lt htbT) x]
    congr 1; rw [TauCeti.heatDuhamelPotential_def, TauCeti.heatDuhamelPotential_def]
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le (sub_nonneg.mpr htst)] at hr
    have hm : t_s + r ∈ Icc τ₀ t_b := ⟨by linarith [hr.1], by linarith [hr.2, httb]⟩
    have hslice : (fun y ↦ F (u (t_s + r) y)) = fun y ↦ f_cl (t_s + r) y :=
      funext fun y ↦ by simp [f_cl, hcl0_eq hm]
    rw [hslice]
  have hu_τ₀_cont : Continuous (u τ₀) := hu_cont_0.comp_continuous
    (continuous_const.prodMk continuous_id) fun y ↦ ⟨⟨le_rfl, by linarith⟩, mem_univ y⟩
  have hStep1 : ∀ t ∈ Icc τ₁ t_b, ContDiff ℝ 1 (u t) ∧ ∀ x, ‖fderiv ℝ (u t) x‖ ≤ C₁ := by
    refine (hStep1_gen hu_τ₀_cont.stronglyMeasurable (fun x ↦ hu_bd τ₀ ⟨le_rfl, by linarith⟩ x)
      hf_cl_cont.stronglyMeasurable (fun s _ y ↦ hf_cl_bd s y) fun t ht x ↦ ?_).1
    rw [hmild_cl le_rfl ht.1 ht.2 x, heatMildExpr_def,
      TauCeti.heatDuhamelPotential_eq_integral_heatCauchyPotential (sub_nonneg.mpr ht.1) x]
    congr 1
    have hshift := intervalIntegral.integral_comp_add_left
      (f := fun s ↦ TauCeti.heatCauchyPotential (f_cl s) (t - s) x) (a := 0) (b := t - τ₀) τ₀
    simp only [add_zero, add_sub_cancel] at hshift; rw [← hshift]
    exact intervalIntegral.integral_congr fun r _ ↦ by
      rw [show t - (τ₀ + r) = t - τ₀ - r by ring]
  set g₁ : ℝ → EuclideanSpace ℝ (Fin N) → ℝ := fun r y ↦ f_cl (τ₁ + r) y
  have hg₁_cont : Continuous (Function.uncurry g₁) :=
    hf_cl_cont.comp (by fun_prop : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦
      (τ₁ + p.1, p.2))
  have hg₁_bd : ∀ r y, ‖g₁ r y‖ ≤ M_F := fun r y ↦ by
    rw [Real.norm_eq_abs]; exact hf_cl_bd (τ₁ + r) y
  have hg₁_hol : ∀ r ∈ Ioo 0 (t_b - τ₁), HolderWith H₁ α (g₁ r) := fun r hr ↦ by
    have hs_mem : τ₁ + r ∈ Icc τ₁ t_b := ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have hs_mem0 : τ₁ + r ∈ Icc τ₀ t_b := ⟨hτ₀₁.le.trans hs_mem.1, hs_mem.2⟩
    have hslice_eq : g₁ r = fun y ↦ F (u (τ₁ + r) y) :=
      funext fun y ↦ by simp [g₁, f_cl, hcl0_eq hs_mem0]
    rw [hslice_eq, ← holderOnWith_univ]
    have hlip_g : LipschitzOnWith (L_F * C₁.toNNReal) (fun y ↦ F (u (τ₁ + r) y)) univ := by
      rw [lipschitzOnWith_univ]; refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
      have hu_lip : |u (τ₁ + r) y₁ - u (τ₁ + r) y₂| ≤ C₁ * ‖y₁ - y₂‖ := by
        have hm := Convex.norm_image_sub_le_of_norm_fderiv_le
          (fun z _ ↦ (hStep1 _ hs_mem).1.differentiable one_ne_zero z)
          (fun z _ ↦ (hStep1 _ hs_mem).2 z) convex_univ (mem_univ y₂) (mem_univ y₁)
        rwa [Real.norm_eq_abs] at hm
      have hFl := hF_lip.dist_le_mul (u (τ₁ + r) y₁) (abs_le.mp (hu_bd _ hs_mem0 y₁))
        (u (τ₁ + r) y₂) (abs_le.mp (hu_bd _ hs_mem0 y₂))
      rw [Real.dist_eq, Real.dist_eq] at hFl
      rw [Real.dist_eq, dist_eq_norm, NNReal.coe_mul, Real.coe_toNNReal C₁ hC₁_pos.le]
      exact hFl.trans ((mul_le_mul_of_nonneg_left hu_lip L_F.coe_nonneg).trans_eq (by ring))
    exact hlip_g.holderOnWith_of_norm_le (M := M_F.toNNReal)
      (fun y _ ↦ by
        rw [Real.norm_eq_abs, Real.coe_toNNReal M_F hMF_nn]
        exact hF_bd _ (abs_le.mp (hu_bd _ hs_mem0 y))) hα₁.le
  have hu_τ₁_cont : Continuous (u τ₁) := hu_cont_0.comp_continuous
    (continuous_const.prodMk continuous_id) fun y ↦ ⟨⟨hτ₀₁.le, by linarith⟩, mem_univ y⟩
  have hu_τ₁_bd : ∀ y, ‖u τ₁ y‖ ≤ M := fun y ↦ by
    rw [Real.norm_eq_abs]; exact hu_bd τ₁ ⟨hτ₀₁.le, by linarith⟩ y
  obtain ⟨hStep2_cd2, hcont_d2_τ₂, -⟩ :=
    hStep2_gen hu_τ₁_cont.aestronglyMeasurable hu_τ₁_bd hg₁_cont hg₁_bd hg₁_hol
      (fun t ht x ↦ hmild_cl hτ₀₁.le ht.1 ht.2 x)
  have hStep2_fderiv_cont :
      ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦ fderiv ℝ (u p.1) p.2)
        (Icc τ₂ t_b ×ˢ univ) := by
    let shift1 : ℝ × EuclideanSpace ℝ (Fin N) → ℝ × EuclideanSpace ℝ (Fin N) :=
      fun p ↦ (p.1 - τ₁, p.2)
    have hshift1 : Continuous shift1 := by dsimp [shift1]; fun_prop
    have hc_cauchy : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦
        TauCeti.heatCauchyPotential (fderiv ℝ (u τ₁)) (p.1 - τ₁) p.2) :=
      (TauCeti.continuous_heatCauchyPotential
        ((hStep1 τ₁ ⟨le_rfl, by linarith⟩).1.continuous_fderiv one_ne_zero)
        (hStep1 τ₁ ⟨le_rfl, by linarith⟩).2).comp hshift1
    have hc_duh : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦
        fderiv ℝ (TauCeti.heatDuhamelPotential g₁ (p.1 - τ₁)) p.2) (Icc τ₂ t_b ×ˢ univ) :=
      ((TauCeti.continuousOn_fderiv_heatDuhamelPotential hg₁_cont hg₁_bd).comp
        (hshift1.continuousOn (s := Icc τ₂ t_b ×ˢ univ))
        fun p hp ↦ ⟨sub_nonneg.mpr (hτ₁₂.le.trans hp.1.1), mem_univ p.2⟩).congr fun _ _ ↦ rfl
    refine (hc_cauchy.continuousOn.add hc_duh).congr fun p hp ↦ ?_
    have hpos : 0 < p.1 - τ₁ := sub_pos.mpr (hτ₁₂.trans_le hp.1.1)
    have hcd1 : ContDiff ℝ 1 (TauCeti.heatCauchyPotential (u τ₁) (p.1 - τ₁)) := by
      rw [TauCeti.heatCauchyPotential_eq_convolution_fun (u τ₁) hpos]
      exact (TauCeti.contDiff_heatKernel_convolution hpos (ae_of_all _ hu_τ₁_bd)).of_le (by simp)
    have hcd2 : ContDiff ℝ 1 (TauCeti.heatDuhamelPotential g₁ (p.1 - τ₁)) :=
      TauCeti.contDiff_heatDuhamelPotential hg₁_cont.stronglyMeasurable
        (ae_of_all _ fun r ↦ ae_of_all _ fun y ↦ hg₁_bd r y) hpos
    dsimp only [Pi.add_apply]
    rw [funext (hmild_cl hτ₀₁.le (hτ₁₂.le.trans hp.1.1) hp.1.2),
      fderiv_fun_add (hcd1.differentiable one_ne_zero p.2) (hcd2.differentiable one_ne_zero p.2),
      TauCeti.fderiv_heatCauchyPotential (hStep1 τ₁ ⟨le_rfl, by linarith⟩).1
        (hStep1 τ₁ ⟨le_rfl, by linarith⟩).2]
  let cl2 : ℝ → ℝ := fun s ↦ max τ₂ (min t_b s)
  have hcl2_mem : ∀ s, cl2 s ∈ Icc τ₂ t_b := fun s ↦
    ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hcl2_eq : ∀ {s}, s ∈ Icc τ₂ t_b → cl2 s = s := fun hs ↦ by
    simp [cl2, min_eq_right hs.2, max_eq_right hs.1]
  have hcl2_cont : Continuous cl2 := continuous_const.max (continuous_const.min continuous_id)
  set G₂ : ℝ → EuclideanSpace ℝ (Fin N) → (EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ) :=
    fun r y ↦ deriv F (u (cl2 (τ₂ + r)) y) • fderiv ℝ (u (cl2 (τ₂ + r))) y
  have hG₂_cont : Continuous (Function.uncurry G₂) := by
    let map2 : ℝ × EuclideanSpace ℝ (Fin N) → ℝ × EuclideanSpace ℝ (Fin N) :=
      fun p ↦ (cl2 (τ₂ + p.1), p.2)
    have hmap2 : Continuous map2 :=
      (hcl2_cont.comp (continuous_const.add continuous_fst)).prodMk continuous_snd
    exact (hF.continuous_deriv.comp (hu_cont_0.comp_continuous hmap2
      fun p ↦ ⟨⟨(hτ₀₁.le.trans hτ₁₂.le).trans (hcl2_mem _).1, (hcl2_mem _).2⟩, mem_univ p.2⟩)).smul
      (hStep2_fderiv_cont.comp_continuous hmap2 fun p ↦ ⟨hcl2_mem _, mem_univ p.2⟩)
  have hG₂_bd : ∀ r y, ‖G₂ r y‖ ≤ (L_F : ℝ) * C₁ := fun r y ↦ by
    set s := cl2 (τ₂ + r); have hs₂ := hcl2_mem (τ₂ + r)
    have hs₁ : s ∈ Icc τ₁ t_b := ⟨hτ₁₂.le.trans hs₂.1, hs₂.2⟩
    dsimp only [G₂]; rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (hFd_bd (u s y) (abs_le.mp (hu_bd s ⟨hτ₀₁.le.trans hs₁.1, hs₁.2⟩ y)))
      ((hStep1 s hs₁).2 y) (norm_nonneg _) L_F.coe_nonneg
  have hG₂_hol : ∀ r : ℝ, HolderWith H₂ α (G₂ r) := fun r ↦ by
    set s := cl2 (τ₂ + r); have hs₂ := hcl2_mem (τ₂ + r)
    have hs₁ : s ∈ Icc τ₁ t_b := ⟨hτ₁₂.le.trans hs₂.1, hs₂.2⟩
    exact holderWith_deriv_smul_fderiv hα₁.le hC₁_pos.le hC₂_pos.le hFd_bd hF_hol
      (hStep2_cd2 s hs₂).1 (hu_bd s ⟨hτ₀₁.le.trans hs₁.1, hs₁.2⟩) (hStep1 s hs₁).2 fun y ↦ by
        rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]; exact (hStep2_cd2 s hs₂).2 y
  have hfderiv_duhamel : ∀ t ∈ Icc τ₂ t_b, ∀ x : EuclideanSpace ℝ (Fin N),
      fderiv ℝ (u t) x = TauCeti.heatCauchyPotential (fderiv ℝ (u τ₂)) (t - τ₂) x +
        TauCeti.heatDuhamelPotential G₂ (t - τ₂) x := by
    intro t ht x; rcases ht.1.eq_or_lt with rfl | ht_gt; · simp
    have hpos : 0 < t - τ₂ := sub_pos.mpr ht_gt
    set f₂ : ℝ → EuclideanSpace ℝ (Fin N) → ℝ := fun r y ↦ f_cl (τ₂ + r) y
    have hf₂_cont : Continuous (Function.uncurry f₂) := hf_cl_cont.comp
      (by fun_prop : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦ (τ₂ + p.1, p.2))
    have hf₂_eq : ∀ r ∈ Ioo 0 (t - τ₂), f₂ r = fun y ↦ F (u (τ₂ + r) y) := fun r hr ↦
      funext fun y ↦ by
        have hm : τ₂ + r ∈ Icc τ₀ t_b := ⟨by linarith [hr.1], by linarith [hr.2, ht.2]⟩
        simp [f₂, f_cl, hcl0_eq hm]
    have hu_τ₂_cd1 := (hStep1 τ₂ ⟨hτ₁₂.le, by linarith⟩).1
    have hu_τ₂_d1 := (hStep1 τ₂ ⟨hτ₁₂.le, by linarith⟩).2
    have hcd1_c : ContDiff ℝ 1 (TauCeti.heatCauchyPotential (u τ₂) (t - τ₂)) := by
      rw [TauCeti.heatCauchyPotential_eq_convolution_fun (u τ₂) hpos]
      exact (TauCeti.contDiff_heatKernel_convolution hpos (ae_of_all _ fun y ↦ by
        rw [Real.norm_eq_abs]; exact hu_bd τ₂ ⟨(hτ₀₁.trans hτ₁₂).le, by linarith⟩ y)).of_le
        (by simp)
    have hcd1_d : ContDiff ℝ 1 (TauCeti.heatDuhamelPotential f₂ (t - τ₂)) :=
      TauCeti.contDiff_heatDuhamelPotential hf₂_cont.stronglyMeasurable
        (ae_of_all _ fun r ↦ ae_of_all _ fun y ↦ by
          rw [Real.norm_eq_abs]; exact hf_cl_bd (τ₂ + r) y) hpos
    rw [funext (hmild_cl (hτ₀₁.le.trans hτ₁₂.le) ht.1 ht.2),
      fderiv_fun_add (hcd1_c.differentiable one_ne_zero x) (hcd1_d.differentiable one_ne_zero x),
      congrFun (TauCeti.fderiv_heatCauchyPotential hu_τ₂_cd1 hu_τ₂_d1 (t - τ₂)) x,
      fderiv_heatDuhamelPotential_eq_fderiv (M₀ := M_F) (M₁ := (L_F : ℝ) * C₁) hpos.le
        hf₂_cont.stronglyMeasurable (fun r _ y ↦ hf_cl_bd (τ₂ + r) y)
        (fun r hr ↦ by
          rw [hf₂_eq r hr]
          exact hF.contDiff.comp (hStep1 (τ₂ + r) ⟨by linarith [hr.1], by linarith [hr.2, ht.2]⟩).1)
        (fun r hr y ↦ by
          have hs₁ : τ₂ + r ∈ Icc τ₁ t_b := ⟨by linarith [hr.1], by linarith [hr.2, ht.2]⟩
          have hch : fderiv ℝ (fun z ↦ F (u (τ₂ + r) z)) y =
              deriv F (u (τ₂ + r) y) • fderiv ℝ (u (τ₂ + r)) y :=
            ((hF.contDiff.differentiable one_ne_zero _).hasDerivAt.comp_hasFDerivAt y
              ((hStep1 _ hs₁).1.differentiable one_ne_zero y).hasFDerivAt).fderiv
          rw [hf₂_eq r hr, hch, norm_smul, Real.norm_eq_abs]
          exact mul_le_mul (hFd_bd _ (abs_le.mp (hu_bd _ ⟨hτ₀₁.le.trans hs₁.1, hs₁.2⟩ y)))
            ((hStep1 _ hs₁).2 y) (norm_nonneg _) L_F.coe_nonneg) x]
    congr 1; rw [TauCeti.heatDuhamelPotential_def, TauCeti.heatDuhamelPotential_def]
    refine intervalIntegral.integral_congr_ae_restrict ?_
    rw [uIoc_of_le hpos.le, ← restrict_Ioo_eq_restrict_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    have hs₂ : τ₂ + r ∈ Icc τ₂ t_b := ⟨by linarith [hr.1], by linarith [hr.2, ht.2]⟩
    have hs₁ : τ₂ + r ∈ Icc τ₁ t_b := ⟨hτ₁₂.le.trans hs₂.1, hs₂.2⟩
    have hslice_fd : (fun y ↦ fderiv ℝ (f₂ r) y) = G₂ r := funext fun y ↦ by
      rw [hf₂_eq r hr]; dsimp only [G₂]; rw [hcl2_eq hs₂]
      exact ((hF.contDiff.differentiable one_ne_zero _).hasDerivAt.comp_hasFDerivAt y
        ((hStep1 _ hs₁).1.differentiable one_ne_zero y).hasFDerivAt).fderiv
    rw [hslice_fd]
  have hfd_τ₂_cont : Continuous (fderiv ℝ (u τ₂)) := hStep2_fderiv_cont.comp_continuous
    (continuous_const.prodMk continuous_id) fun y ↦ ⟨⟨le_rfl, by linarith⟩, mem_univ y⟩
  obtain ⟨hStep3_fd2, hcont_d2_fd_on, hStep3_dt_fd⟩ :=
    hStep3_gen hfd_τ₂_cont.aestronglyMeasurable (hStep1 τ₂ ⟨hτ₁₂.le, by linarith⟩).2
      hG₂_cont hG₂_bd (fun r _ ↦ hG₂_hol r) hfderiv_duhamel
  have hcd3_on : ∀ t ∈ Icc t_a t_b,
      ContDiff ℝ 3 (u t) ∧ ∀ x, ‖iteratedFDeriv ℝ 3 (u t) x‖ ≤ C₃ := fun t ht ↦ by
    refine ⟨contDiff_succ_iff_fderiv.mpr
      ⟨(hStep1 t ⟨(hτ₁₂.trans hτ₂a).le.trans ht.1, ht.2⟩).1.differentiable one_ne_zero,
        by simp, (hStep3_fd2 t ht).1⟩, fun x ↦ ?_⟩
    rw [show (3 : ℕ) = 2 + 1 from rfl, ← norm_iteratedFDeriv_fderiv]; exact (hStep3_fd2 t ht).2 x
  have hfd_dt_eq : ∀ t ∈ Icc t_a t_b, ∀ x : EuclideanSpace ℝ (Fin N),
      fderiv ℝ (fun y ↦ deriv (fun s ↦ u s y) t) x =
        Δ (fderiv ℝ (u t)) x + deriv F (u t x) • fderiv ℝ (u t) x := fun t ht x ↦ by
    have hcd3_t := (hcd3_on t ht).1
    have hpde_slice : (fun y ↦ deriv (fun s ↦ u s y) t) = fun y ↦ Δ (u t) y + F (u t y) :=
      funext fun y ↦ hu.deriv_eq ⟨hta.trans_le ht.1, ht.2.trans_lt htbT⟩ y
    have hd_lap := (hcd3_t.laplacian (m := 1) (by norm_num)).differentiable one_ne_zero x
    have hd_F : DifferentiableAt ℝ (fun y ↦ F (u t y)) x :=
      (hF.contDiff.differentiable one_ne_zero _).comp x
        ((hcd3_t.of_le (by norm_num)).differentiable one_ne_zero x)
    have hF_fd : fderiv ℝ (fun y ↦ F (u t y)) x = deriv F (u t x) • fderiv ℝ (u t) x :=
      ((hF.contDiff.differentiable one_ne_zero _).hasDerivAt.comp_hasFDerivAt x
        ((hcd3_t.of_le (by norm_num)).differentiable one_ne_zero x).hasFDerivAt).fderiv
    rw [hpde_slice, fderiv_fun_add hd_lap hd_F, ← hcd3_t.contDiffAt.laplacian_fderiv, hF_fd]
  have hgrad_deriv : ∀ t ∈ Ioo t_a t_b, ∀ x : EuclideanSpace ℝ (Fin N),
      HasDerivAt (fun s ↦ ∇ (u s) x) (∇ (fun y ↦ deriv (fun s ↦ u s y) t) x) t := fun t ht x ↦ by
    have hd_fd := hStep3_dt_fd t ht x
    have hG₂_val : G₂ (t - τ₂) x = deriv F (u t x) • fderiv ℝ (u t) x := by
      dsimp only [G₂]; rw [add_sub_cancel, hcl2_eq ⟨hτ₂a.le.trans ht.1.le, ht.2.le⟩]
    rw [hG₂_val, ← hfd_dt_eq t ⟨ht.1.le, ht.2.le⟩ x] at hd_fd
    exact (toDual ℝ (EuclideanSpace ℝ (Fin N))).symm.toContinuousLinearEquiv.toContinuousLinearMap
      |>.hasFDerivAt.comp_hasDerivAt t hd_fd
  have hsub_ab : Icc t_a t_b ×ˢ (univ : Set (EuclideanSpace ℝ (Fin N))) ⊆ Icc τ₂ t_b ×ˢ univ :=
    prod_mono (fun s hs ↦ ⟨hτ₂a.le.trans hs.1, hs.2⟩) (subset_univ _)
  have hcont_u : ContinuousOn (Function.uncurry u) (Icc t_a t_b ×ˢ univ) :=
    hu_cont_0.mono (prod_mono (fun s hs ↦ ⟨(hτ₀₁.trans (hτ₁₂.trans hτ₂a)).le.trans hs.1, hs.2⟩)
      (subset_univ _))
  have hcont_fd : ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦ fderiv ℝ (u p.1) p.2) (Icc t_a t_b ×ˢ univ) :=
    hStep2_fderiv_cont.mono hsub_ab
  have hcont_grad := (toDual ℝ (EuclideanSpace ℝ (Fin N))).symm.continuous.comp_continuousOn
    hcont_fd
  have hcont_lap := continuousOn_laplacian_of_iteratedFDeriv_two (hcont_d2_τ₂.mono hsub_ab)
  have hcont_dt : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦ deriv (fun s ↦ u s p.2) p.1)
      (Icc t_a t_b ×ˢ univ) :=
    (hcont_lap.add (hF.continuous.comp_continuousOn hcont_u)).congr fun p hp ↦
      hu.deriv_eq ⟨hta.trans_le hp.1.1, hp.1.2.trans_lt htbT⟩ p.2
  have hcont_grad_dt : ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦ ∇ (fun y ↦ deriv (fun s ↦ u s y) p.1) p.2)
      (Icc t_a t_b ×ˢ univ) :=
    (toDual ℝ (EuclideanSpace ℝ (Fin N))).symm.continuous.comp_continuousOn <|
      ((continuousOn_laplacian_of_iteratedFDeriv_two (w := fun s ↦ fderiv ℝ (u s))
        hcont_d2_fd_on).add ((hF.continuous_deriv.comp_continuousOn hcont_u).smul hcont_fd)).congr
        fun p hp ↦ hfd_dt_eq p.1 hp.1 p.2
  refine ⟨fun t ht ↦ (hcd3_on t ht).1, hgrad_deriv, fun t ht x ↦ ?_,
    hcont_u, hcont_grad, hcont_lap, hcont_dt, hcont_grad_dt⟩
  have ht_0 : t ∈ Icc τ₀ t_b := ⟨(hτ₀₁.trans (hτ₁₂.trans hτ₂a)).le.trans ht.1, ht.2⟩
  have ht_1 : t ∈ Icc τ₁ t_b := ⟨(hτ₁₂.trans hτ₂a).le.trans ht.1, ht.2⟩
  have ht_2 : t ∈ Icc τ₂ t_b := ⟨hτ₂a.le.trans ht.1, ht.2⟩
  have hb_u : |u t x| ≤ M := hu_bd t ht_0 x
  have hb_grad : ‖∇ (u t) x‖ ≤ C₁ := by
    rw [gradient, LinearIsometryEquiv.norm_map]; exact (hStep1 t ht_1).2 x
  have hb_d2 : ‖iteratedFDeriv ℝ 2 (u t) x‖ ≤ C₂ := (hStep2_cd2 t ht_2).2 x
  have hb_lap : |Δ (u t) x| ≤ (N : ℝ) * C₂ := by
    have h1 := TauCeti.norm_laplacian_le (u t) x
    rw [Real.norm_eq_abs, hfin, ← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hb_d2 (Nat.cast_nonneg N))
  have hb_d3 : ‖iteratedFDeriv ℝ 3 (u t) x‖ ≤ C₃ := (hcd3_on t ht).2 x
  have hb_dt : |deriv (fun s ↦ u s x) t| ≤ (N : ℝ) * C₂ + M_F := by
    rw [hu.deriv_eq ⟨hta.trans_le ht.1, ht.2.trans_lt htbT⟩ x]
    exact (abs_add_le _ _).trans (add_le_add hb_lap (hF_bd _ (abs_le.mp hb_u)))
  have hb_grad_dt : ‖∇ (fun y ↦ deriv (fun s ↦ u s y) t) x‖ ≤ (N : ℝ) * C₃ + (L_F : ℝ) * C₁ := by
    rw [gradient, LinearIsometryEquiv.norm_map, hfd_dt_eq t ht x]
    have h1 := TauCeti.norm_laplacian_le (fderiv ℝ (u t)) x
    rw [hfin, ← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv,
      norm_iteratedFDeriv_fderiv] at h1
    have hlap_fd_le := h1.trans (mul_le_mul_of_nonneg_left hb_d3 (Nat.cast_nonneg N))
    have hsmul_le : ‖deriv F (u t x) • fderiv ℝ (u t) x‖ ≤ (L_F : ℝ) * C₁ := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (hFd_bd _ (abs_le.mp hb_u)) ((hStep1 t ht_1).2 x)
        (norm_nonneg _) L_F.coe_nonneg
    exact (norm_add_le _ _).trans (add_le_add hlap_fd_le hsmul_le)
  have hNN_C2 : 0 ≤ (N : ℝ) * C₂ := by positivity
  have hNN_C3 : 0 ≤ (N : ℝ) * C₃ + (L_F : ℝ) * C₁ := by positivity
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only [B] <;>
    linarith [hM, hC₁_pos, hC₂_pos, hC₃_pos, hMF_nn, hb_u, hb_grad, hb_d2, hb_lap, hb_d3, hb_dt,
      hb_grad_dt]

/-- **Spatial `C³` bootstrap regularity** at every positive time `t ∈ (0, T)` for any classical
semilinear heat solution with `HasLocallyHolderDeriv α F` (`0 < α < 1`)
. -/
theorem contDiff_three_of_isClassicalSemilinearHeatSol
    {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1) {F : ℝ → ℝ} (hF : HasLocallyHolderDeriv α F)
    {T : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : IsClassicalSemilinearHeatSol F T u) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    ContDiff ℝ 3 (u t) := by
  obtain ⟨M, hM₀, hM⟩ := hu.exists_abs_le (half_pos ht.1) (half_le_self ht.1.le) ht.2
  obtain ⟨_, _, hboot⟩ := exists_uniform_deriv_bounds_of_isClassicalSemilinearHeatSol
    N hα₀ hα₁ hF ht.1 le_rfl hM₀
  exact (hboot ht.2 hu hM).1 t ⟨le_rfl, le_rfl⟩

/-- **Commutation of temporal differentiation and spatial gradient**
`∂_t (∇ u)(t, x) = ∇ (∂_t u)(t, x)` at every `(t, x) ∈ (0, T) × ℝ^N` for any classical semilinear
heat solution with `HasLocallyHolderDeriv α F` (`0 < α < 1`)
. -/
theorem hasDerivAt_gradient_of_isClassicalSemilinearHeatSol
    {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1) {F : ℝ → ℝ} (hF : HasLocallyHolderDeriv α F)
    {T : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : IsClassicalSemilinearHeatSol F T u)
    {t : ℝ} (ht : t ∈ Ioo 0 T) (x : EuclideanSpace ℝ (Fin N)) :
    HasDerivAt (fun s ↦ ∇ (u s) x) (∇ (fun y ↦ deriv (fun s ↦ u s y) t) x) t := by
  set t_a : ℝ := t / 2; set t_b : ℝ := (t + T) / 2
  have hta : 0 < t_a := half_pos ht.1
  have htab : t_a ≤ t_b := by dsimp [t_a, t_b]; linarith [ht.1, ht.2]
  have htbT : t_b < T := by dsimp [t_b]; linarith [ht.2]
  obtain ⟨M, hM₀, hM⟩ := hu.exists_abs_le (half_pos hta) ((half_le_self hta.le).trans htab) htbT
  obtain ⟨_, _, hboot⟩ := exists_uniform_deriv_bounds_of_isClassicalSemilinearHeatSol
    N hα₀ hα₁ hF hta htab hM₀
  exact (hboot htbT hu hM).2.1 t
    ⟨by dsimp [t_a]; linarith [ht.1], by dsimp [t_b]; linarith [ht.2]⟩ x

/-- **Global derivative bounds and joint continuity on compact interior subslabs `[t_a, t_b]`.**
For any `IsClassicalSemilinearHeatSol F T u` with `HasLocallyHolderDeriv α F` (`0 < α < 1`) and any
`0 < t_a ≤ t_b < T`, there exists `B > 0` uniformly bounding `|u|`, `‖∇u‖`, `‖D²u‖`, `|Δu|`,
`‖D³u‖`, `|∂_t u|`, and `‖∇(∂_t u)‖` over `[t_a, t_b] × ℝ^N`, with `u`, `∇u`, `Δu`, `∂_t u`, and
`∇(∂_t u)` jointly continuous on `Icc t_a t_b ×ˢ univ`
. -/
theorem exists_global_deriv_bounds_of_isClassicalSemilinearHeatSol
    {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1) {F : ℝ → ℝ} (hF : HasLocallyHolderDeriv α F)
    {T : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ} (hu : IsClassicalSemilinearHeatSol F T u)
    {t_a t_b : ℝ} (hta : 0 < t_a) (htab : t_a ≤ t_b) (htb : t_b < T) :
    ∃ B > 0, (∀ t ∈ Icc t_a t_b, ∀ x,
        |u t x| ≤ B ∧ ‖∇ (u t) x‖ ≤ B ∧ ‖iteratedFDeriv ℝ 2 (u t) x‖ ≤ B ∧
        |Δ (u t) x| ≤ B ∧ ‖iteratedFDeriv ℝ 3 (u t) x‖ ≤ B ∧
        |deriv (fun s ↦ u s x) t| ≤ B ∧ ‖∇ (fun y ↦ deriv (fun s ↦ u s y) t) x‖ ≤ B) ∧
      ContinuousOn (Function.uncurry u) (Icc t_a t_b ×ˢ univ) ∧
      ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦ ∇ (u p.1) p.2) (Icc t_a t_b ×ˢ univ) ∧
      ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦ Δ (u p.1) p.2) (Icc t_a t_b ×ˢ univ) ∧
      ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦ deriv (fun s ↦ u s p.2) p.1)
        (Icc t_a t_b ×ˢ univ) ∧
      ContinuousOn
        (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦ ∇ (fun y ↦ deriv (fun s ↦ u s y) p.1) p.2)
        (Icc t_a t_b ×ˢ univ) := by
  obtain ⟨M, hM₀, hM⟩ := hu.exists_abs_le (half_pos hta) ((half_le_self hta.le).trans htab) htb
  obtain ⟨B, hB_pos, hboot⟩ := exists_uniform_deriv_bounds_of_isClassicalSemilinearHeatSol
    N hα₀ hα₁ hF hta htab hM₀
  obtain ⟨_, _, hbds, hc1, hc2, hc3, hc4, hc5⟩ := hboot htb hu hM
  exact ⟨B, hB_pos, hbds, hc1, hc2, hc3, hc4, hc5⟩

end BootstrapEngine

/-! ### Domain-authentic non-vacuity witnesses and sharpness of the subslab `L^∞` hypothesis -/

section WitnessesAndSharpness

variable {N : ℕ}

/-- **Gaussian heat-kernel non-vacuity witness:** for `0 < T`, the shifted Gauss–Weierstrass kernel
`u(t, x) = K_{t + 1}(x)` is a strictly positive classical solution of `∂_t u = Δ u` on
`(0, T) × ℝ^N`. -/
theorem isClassicalSemilinearHeatSol_heatKernel_shift {T : ℝ} (hT : 0 < T) :
    IsClassicalSemilinearHeatSol (fun _ ↦ 0) T
      (fun t (x : EuclideanSpace ℝ (Fin N)) ↦ TauCeti.heatKernel (t + 1) x) ∧
    ∀ t ∈ Ioo 0 T, ∀ x : EuclideanSpace ℝ (Fin N), 0 < TauCeti.heatKernel (t + 1) x := by
  refine ⟨⟨hT, ?_, fun t _ ↦ TauCeti.contDiff_heatKernel (t + 1), ?_, ?_⟩,
    fun t ht x ↦ TauCeti.heatKernel_pos (by linarith [ht.1]) x⟩
  · rintro ⟨t, x⟩ ⟨ht, -⟩
    have ht1 : (0 : ℝ) < t + 1 := by linarith [ht.1]
    have h4π : (0 : ℝ) < 4 * π * (t + 1) := by positivity
    have hcont_at : ContinuousAt
        (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦
          (4 * π * (p.1 + 1)) ^ (-(Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) : ℝ) / 2) *
            Real.exp (-‖p.2‖ ^ 2 / (4 * (p.1 + 1)))) (t, x) := by
      refine ContinuousAt.mul
        (((continuous_const.mul (continuous_fst.add continuous_const)).continuousAt).rpow
          continuousAt_const (Or.inl h4π.ne'))
        (Real.continuous_exp.continuousAt.comp
          (((continuous_norm.comp continuous_snd).pow 2).neg.continuousAt.div
            (continuous_const.mul (continuous_fst.add continuous_const)).continuousAt
            (by linarith)))
    exact (hcont_at.congr (Eventually.of_forall fun p ↦ (TauCeti.heatKernel_apply _ _).symm)
      ).continuousWithinAt
  · intro t₁ _ ht₁ _ _
    set C₀ : ℝ := (4 * π * 1) ^ (-(Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) : ℝ) / 2)
    refine ⟨C₀, by positivity, fun t ht x ↦ ?_⟩
    have hpos : 0 < t + 1 := by linarith [ht.1, ht₁]
    have hexp_np : -(Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) : ℝ) / 2 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) zero_le_two
    rw [abs_of_pos (TauCeti.heatKernel_pos hpos x)]
    exact (TauCeti.heatKernel_le hpos x).trans
      (rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [pi_pos, ht.1, ht₁]) hexp_np)
  · intro t ht x
    rw [add_zero]
    simpa using (TauCeti.hasDerivAt_heatKernel (by linarith [ht.1] : 0 < t + 1) x).comp_add_const
      t 1

/-- **Genuine nonlinear power-law non-vacuity witness:** for `N ≥ 1` and `0 < α < 1`, the Cauchy
problem `∂_t u = Δ u + u |u|^α` starting from the nonconstant Gaussian `x ↦ exp(-‖x‖²)` admits a
spatially nonconstant classical solution on `(0, η) × ℝ^N` (`η > 0`) satisfying both
`HasLocallyHolderDeriv α` and `IsClassicalSemilinearHeatSol`
. -/
theorem exists_inhomogeneous_power_isClassicalSemilinearHeatSol
    {N : ℕ} (hN : 1 ≤ N) {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1) :
    HasLocallyHolderDeriv α (fun s : ℝ ↦ s * |s| ^ (α : ℝ)) ∧
    ∃ η > 0, ∃ U : ℝ → EuclideanSpace ℝ (Fin N) → ℝ,
      IsClassicalSemilinearHeatSol (fun s : ℝ ↦ s * |s| ^ (α : ℝ)) η U ∧
      U 0 0 ≠ U 0 ((EuclideanSpace.basisFun (Fin N) ℝ) ⟨0, hN⟩) := by
  have hF := hasLocallyHolderDeriv_mul_abs_rpow hα₀ hα₁.le
  set u₀ : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ Real.exp (-‖x‖ ^ 2)
  have hu₀_cont : Continuous u₀ := Real.continuous_exp.comp ((continuous_norm.pow 2).neg)
  have hu₀_bd : ∀ x, |u₀ x| ≤ 1 := fun x ↦ by
    rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖x‖])
  obtain ⟨η, hη, U, _, _, hU0, hU_sol⟩ :=
    exists_shortTime_isClassicalSemilinearHeatSol hF.contDiff hu₀_cont zero_le_one hu₀_bd
  refine ⟨hF, η, hη, U, hU_sol, ?_⟩
  rw [hU0 0, hU0 ((EuclideanSpace.basisFun (Fin N) ℝ) ⟨0, hN⟩)]
  dsimp only [u₀]
  rw [norm_zero, (EuclideanSpace.basisFun (Fin N) ℝ).norm_eq_one ⟨0, hN⟩]
  intro heq; have hlin := Real.exp_injective heq; norm_num at hlin

/-- **Sharpness of the subslab `L^∞` hypothesis:** for `N ≥ 1` and `0 < T`, `u(t, x) = ‖x‖² + 2 N t`
solves `∂_t u = Δ u` classically on `(0, T) × ℝ^N` (satisfying all clauses of
`IsClassicalSemilinearHeatSol (fun _ ↦ 0) T u` except the subslab `L^∞` bound), yet `∇(u t)(x) = 2x`
is globally unbounded at every `t ∈ (0, T)`. -/
theorem unbounded_gradient_quadratic_heat_without_slab_bound
    {N : ℕ} (hN : 1 ≤ N) {T : ℝ} (hT : 0 < T) :
    let u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ := fun t x ↦ ‖x‖ ^ 2 + 2 * (N : ℝ) * t
    (Ioo 0 T).Nonempty ∧ Continuous (Function.uncurry u) ∧ (∀ t, ContDiff ℝ ∞ (u t)) ∧
      (∀ t ∈ Ioo 0 T, ∀ x, HasDerivAt (fun s ↦ u s x) (Δ (u t) x + 0) t) ∧
      (∀ t x, ∇ (u t) x = (2 : ℝ) • x) ∧
      (∀ t ∈ Ioo 0 T, ∀ B : ℝ, ∃ x : EuclideanSpace ℝ (Fin N), B < ‖∇ (u t) x‖) := by
  intro u
  have hgrad : ∀ t (x : EuclideanSpace ℝ (Fin N)), ∇ (u t) x = (2 : ℝ) • x := fun t x ↦ by
    have h1 := (((hasFDerivAt_id x).sub_const (0 : EuclideanSpace ℝ (Fin N))).norm_sq).add_const
      (2 * (N : ℝ) * t)
    have hfd : HasFDerivAt (u t) (toDual ℝ (EuclideanSpace ℝ (Fin N)) ((2 : ℝ) • x)) x :=
      (h1.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by simp [u])).congr_fderiv
        (by ext v; simp [two_smul])
    exact (hasGradientAt_iff_hasFDerivAt.mpr hfd).gradient
  refine ⟨⟨T / 2, half_pos hT, half_lt_self hT⟩,
    ((continuous_norm.comp continuous_snd).pow 2).add (continuous_const.mul continuous_fst),
    fun _ ↦ (contDiff_norm_sq ℝ).add contDiff_const, fun t _ x ↦ ?_, hgrad, fun t _ B ↦ ?_⟩
  · have h1 : Δ (u t) x = Δ (fun y : EuclideanSpace ℝ (Fin N) ↦ ‖y‖ ^ 2) x +
        Δ (fun _ : EuclideanSpace ℝ (Fin N) ↦ 2 * (N : ℝ) * t) x :=
      (contDiff_norm_sq ℝ).contDiffAt.laplacian_add contDiffAt_const
    rw [h1, TauCeti.laplacian_norm_sq, finrank_euclideanSpace, Fintype.card_fin,
      congrFun InnerProductSpace.laplacian_const x, Pi.zero_apply, add_zero, add_zero]
    have hd : HasDerivAt (fun s : ℝ ↦ 2 * (N : ℝ) * s) (2 * (N : ℝ)) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * (N : ℝ))
    simpa [u] using hd.const_add (‖x‖ ^ 2)
  · let e₀ : EuclideanSpace ℝ (Fin N) := (EuclideanSpace.basisFun (Fin N) ℝ) ⟨0, hN⟩
    set R : ℝ := max B 0 + 1
    have hR : 0 < R := by positivity
    refine ⟨R • e₀, ?_⟩
    rw [hgrad t (R • e₀), norm_smul, norm_smul, Real.norm_ofNat, Real.norm_of_nonneg hR.le,
      (EuclideanSpace.basisFun (Fin N) ℝ).norm_eq_one ⟨0, hN⟩, mul_one]
    linarith [le_max_left B 0]

end WitnessesAndSharpness

end PDE

end
