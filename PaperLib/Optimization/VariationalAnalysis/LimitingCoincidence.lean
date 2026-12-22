/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.VariationalAnalysis.ClarkeCalculus
public import PaperLib.Optimization.VariationalAnalysis.HighOrderMoreau
public import PaperLib.Optimization.VariationalAnalysis.HorizonClarke
public import PaperLib.Optimization.VariationalAnalysis.LojasiewiczExponent
public import PaperLib.Optimization.VariationalAnalysis.MordukhovichSubdiff
public import PaperLib.Optimization.VariationalAnalysis.NormalConeCalculus

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Finite-Dimensional Limiting Coincidence, Scaling, Norm, and Convex Calculus

Finite-dimensional Mordukhovich limiting calculus in real Hilbert spaces:

1. **Coincidence of analytic $\varepsilon$-limiting and Fréchet-limiting constructions**:
   hyperboloid perturbation of $\varepsilon$-normals and analytic $\varepsilon$-subgradients,
   equality `mordukhovichNormalCone S xBar = limitingNormalCone S xBar` on locally closed sets,
   equality `mordukhovichSubdiff f xBar = limitingSubdiff f xBar` at locally lower semicontinuous
   points, and the `WithLp 2` epigraphical normal-cone identification.
2. **Locality and characteristic indicators**: invariance of `innerLimitingSubdiff` under local
   eventual equality and lower semicontinuity of characteristic indicators.
3. **Nonnegative scaling, norm subdifferential, and convex coincidence**: nonemptiness and exact
   nonnegative scaling for locally Lipschitz functions, exact formula
   `innerLimitingSubdiff (fun z ↦ (‖z - xBar‖ : EReal)) xBar = Metric.closedBall 0 1`, and convex
   coincidence for `innerLimitingSubdiff`.

## Main declarations

- `VariationalAnalysis.exists_innerFrechetNormalCone_of_epsNormalSet`,
  `VariationalAnalysis.exists_innerFrechetSubdiff_of_analyticEpsSubdiff_real`,
  `VariationalAnalysis.mordukhovichNormalCone_eq_limitingNormalCone_of_isLocallyClosed`,
  `VariationalAnalysis.mem_limitingNormalCone_iff_exists_eps_pos`,
  `VariationalAnalysis.mem_innerLimitingNormalCone_iff_exists_eps_pos`,
  `VariationalAnalysis.mordukhovichSubdiff_eq_limitingSubdiff_of_isLocallyLowerSemicontinuousAt`,
  `VariationalAnalysis.mem_innerLimitingSubdiff_iff_prodLp_mem_innerLimitingNormalCone_epigraph`.
- `VariationalAnalysis.innerLimitingSubdiff_congr_nhds`,
  `VariationalAnalysis.isClosed_lowerSemicontinuous_charIndicator`,
  `VariationalAnalysis.isLocallyLowerSemicontinuousAt_charIndicator`.
- `VariationalAnalysis.nonempty_innerLimitingSubdiff_of_isLocallyLipschitzAt`,
  `VariationalAnalysis.innerLimitingSubdiff_smul_of_pos`,
  `VariationalAnalysis.innerLimitingSubdiff_smul_of_nonneg`,
  `VariationalAnalysis.innerLimitingSubdiff_norm_sub_self_eq_closedBall`,
  `VariationalAnalysis.innerLimitingSubdiff_coe_eq_subdifferential_of_convexOn`.

## References

* Nguyen Huy Hung, Hoang Ngoc Tuan, Nguyen Van Tuyen, *On approximate quasi Pareto solutions in
  nonsmooth semi-infinite interval-valued vector optimization problems*, arXiv:2201.09000 (2022)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped Topology NNReal Pointwise InnerProductSpace

namespace VariationalAnalysis

/-! ### Private Helpers -/

private lemma inv_nat_pos (k : ℕ) : (0 : ℝ) < (1 : ℝ) / ((k : ℝ) + 1) := by positivity

private lemma tendsto_inv_nat : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

private lemma tendsto_of_dist_lt_one_div {α : Type*} [PseudoMetricSpace α]
    {a b : ℕ → α} {c : α}
    (hab : ∀ k, dist (a k) (b k) < (1 : ℝ) / ((k : ℝ) + 1)) (hbc : Tendsto b atTop (𝓝 c)) :
    Tendsto a atTop (𝓝 c) :=
  tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero (fun _ ↦ dist_nonneg)
    (fun k ↦ (dist_triangle (a k) (b k) c).trans (add_le_add (hab k).le le_rfl))
    (by simpa using tendsto_inv_nat.add (tendsto_iff_dist_tendsto_zero.1 hbc))

private lemma toDual_eq_innerSL {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (g : H) : InnerProductSpace.toDual ℝ H g = innerSL ℝ g := by
  ext v; rfl

private lemma innerSL_toDual_symm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (ξ : H →L[ℝ] ℝ) :
    innerSL ℝ ((InnerProductSpace.toDual ℝ H).symm ξ) = ξ := by
  rw [← toDual_eq_innerSL, LinearIsometryEquiv.apply_symm_apply]

private lemma tendsto_finset_sum_nhds {ι α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    [ContinuousAdd α] (s : Finset ι) {f : ι → ℕ → α} {a : ι → α}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert i s hi ih =>
    have h1 := hf i (Finset.mem_insert_self i s)
    have h2 := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    simpa [Finset.sum_insert hi] using h1.add h2

private lemma hasFDerivAt_hyperboloid {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {x₀ z₀ : H} {β : ℝ} (hβ : 0 < β) :
    HasFDerivAt (fun z : H ↦ Real.sqrt (‖z - x₀‖ ^ 2 + β ^ 2))
      (innerSL ℝ ((Real.sqrt (‖z₀ - x₀‖ ^ 2 + β ^ 2))⁻¹ • (z₀ - x₀))) z₀ := by
  have hden : 0 < ‖z₀ - x₀‖ ^ 2 + β ^ 2 := by positivity
  refine ((Real.hasDerivAt_sqrt hden.ne').comp_hasFDerivAt z₀
    (((hasStrictFDerivAt_norm_sq (z₀ - x₀)).hasFDerivAt.comp z₀
      ((hasFDerivAt_id z₀).sub_const x₀)).add_const (β ^ 2))).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, smul_apply,
    innerSL_apply_apply, real_inner_smul_left, smul_eq_mul]
  ring

private lemma norm_hyperboloid_grad_le_one {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {x₀ z₀ : H} {β : ℝ} (hβ : 0 < β) :
    ‖(Real.sqrt (‖z₀ - x₀‖ ^ 2 + β ^ 2))⁻¹ • (z₀ - x₀)‖ ≤ 1 := by
  have hθ : 0 < Real.sqrt (‖z₀ - x₀‖ ^ 2 + β ^ 2) := Real.sqrt_pos.2 (by positivity)
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hθ.le), inv_mul_le_iff₀ hθ, mul_one]
  exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt (by linarith [sq_nonneg β]))

private lemma tendsto_strongDual_of_weakDual {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [FiniteDimensional ℝ X] {η : ℕ → StrongDual ℝ X} {ξ : StrongDual ℝ X}
    (hweak : Tendsto (fun n ↦ WeakDual.toStrongDual.symm (η n)) atTop
      (𝓝 (WeakDual.toStrongDual.symm ξ))) :
    Tendsto η atTop (𝓝 ξ) := by
  let b := Module.finBasis ℝ X
  let T : X →L[ℝ] (Fin (Module.finrank ℝ X) → ℝ) := b.equivFun.toLinearMap.toContinuousLinearMap
  have hbound : ∀ n, ‖η n - ξ‖ ≤ ∑ i : Fin (Module.finrank ℝ X), ‖T‖ * ‖(η n - ξ) (b i)‖ :=
    fun n ↦ by
      refine ContinuousLinearMap.opNorm_le_bound _
        (Finset.sum_nonneg fun i _ ↦ mul_nonneg (norm_nonneg T) (norm_nonneg _)) fun x ↦ ?_
      have hsum : (η n - ξ) x = ∑ i, b.equivFun x i * (η n - ξ) (b i) := by
        conv_lhs => rw [← b.sum_repr x]
        rw [map_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul]; rfl
      calc ‖(η n - ξ) x‖ = ‖∑ i, b.equivFun x i * (η n - ξ) (b i)‖ := by rw [hsum]
        _ ≤ ∑ i, ‖b.equivFun x i * (η n - ξ) (b i)‖ := norm_sum_le _ _
        _ ≤ ∑ i, (‖T‖ * ‖(η n - ξ) (b i)‖) * ‖x‖ := Finset.sum_le_sum fun i _ ↦ by
          rw [norm_mul]
          have hc := (norm_le_pi_norm (T x) i).trans (T.le_opNorm x)
          calc ‖b.equivFun x i‖ * ‖(η n - ξ) (b i)‖
              ≤ (‖T‖ * ‖x‖) * ‖(η n - ξ) (b i)‖ :=
                mul_le_mul_of_nonneg_right hc (norm_nonneg _)
            _ = (‖T‖ * ‖(η n - ξ) (b i)‖) * ‖x‖ := by ring
        _ = (∑ i, ‖T‖ * ‖(η n - ξ) (b i)‖) * ‖x‖ := by rw [Finset.sum_mul]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun n ↦ norm_nonneg (η n - ξ)) hbound ?_
  have hterm : ∀ i : Fin (Module.finrank ℝ X),
      Tendsto (fun n ↦ ‖T‖ * ‖(η n - ξ) (b i)‖) atTop (𝓝 0) := fun i ↦ by
    have hev : Tendsto (fun n ↦ η n (b i)) atTop (𝓝 (ξ (b i))) :=
      WeakDual.tendsto_iff_forall_eval_tendsto.1 hweak (b i)
    have hsub : Tendsto (fun n ↦ (η n - ξ) (b i)) atTop (𝓝 0) := by
      simpa [sub_self] using hev.sub_const (ξ (b i))
    simpa using hsub.norm.const_mul ‖T‖
  simpa using tendsto_finset_sum_nhds Finset.univ fun i _ ↦ hterm i

private lemma frechetSubdiff_congr_nhds {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {f g : E → EReal} {x : E} (hfg : f =ᶠ[𝓝 x] g) :
    frechetSubdiff f x = frechetSubdiff g x := by
  ext ξ; simp only [mem_frechetSubdiff_iff, hfg.eq_of_nhds]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun _ _ ↦
    eventually_congr (hfg.mono fun _ hy ↦ by rw [hy])

private lemma limitingSubdiff_congr_nhds {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {f g : E → EReal} {x : E} (hfg : f =ᶠ[𝓝 x] g) :
    limitingSubdiff f x = limitingSubdiff g x := by
  suffices hsub : ∀ {a b : E → EReal}, a =ᶠ[𝓝 x] b → limitingSubdiff a x ⊆ limitingSubdiff b x from
    Subset.antisymm (hsub hfg) (hsub hfg.symm)
  intro a b hab ξ ⟨hb, ht, u, η, hmem, hu, hval, hη⟩
  obtain ⟨s, hs_eq, hs_open, hxs⟩ := eventually_nhds_iff.1 hab
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hu.eventually (hs_open.mem_nhds hxs))
  have hxab : a x = b x := hs_eq x hxs
  refine ⟨hxab ▸ hb, hxab ▸ ht, fun n ↦ u (n + N), fun n ↦ η (n + N), fun n ↦ ?_,
    hu.comp (tendsto_add_atTop_nat N), ?_, hη.comp (tendsto_add_atTop_nat N)⟩
  · exact frechetSubdiff_congr_nhds (eventually_nhds_iff.2
      ⟨s, hs_eq, hs_open, hN _ (Nat.le_add_left N n)⟩) ▸ hmem (n + N)
  · exact (hxab ▸ hval.comp (tendsto_add_atTop_nat N)).congr fun n ↦ by
      dsimp only [Function.comp_apply]; rw [hs_eq _ (hN _ (Nat.le_add_left N n))]

/-! ### Coincidence of Analytic $\varepsilon$-Limiting and Fréchet-Limiting Constructions -/

section Coincidence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- Hyperboloid perturbation of an $\varepsilon$-normal to a locally closed set `S` produces a
nearby Fréchet normal in `innerFrechetNormalCone S z₀`. -/
theorem exists_innerFrechetNormalCone_of_epsNormalSet {S : Set H} {x₀ u₀ : H}
    {r r' ε η : ℝ} (hx₀ : x₀ ∈ S) (hS_cl : IsClosed (S ∩ Metric.closedBall x₀ r))
    (hr' : 0 < r') (hr'_le : r' ≤ r) (hε : 0 ≤ ε) (hη : 0 < η)
    (hu₀ : innerSL ℝ u₀ ∈ epsNormalSet ε S x₀) :
    ∃ z₀ w₀ : H, z₀ ∈ S ∧ ‖z₀ - x₀‖ < r' ∧
      w₀ ∈ innerFrechetNormalCone S z₀ ∧ ‖w₀ - u₀‖ ≤ 2 * (ε + η) := by
  obtain ⟨δ, hδ, hball⟩ := (mem_epsNormalSet_iff_exists_pos.1 hu₀).2.2 (η / 2) (half_pos hη)
  let η' : ℝ := ε + η
  have hη' : 0 < η' := by dsimp [η']; linarith
  let ρ : ℝ := min r' (δ / 2)
  have hρ : 0 < ρ := lt_min hr' (half_pos hδ)
  let β : ℝ := min 1 ((η' * ρ) / (2 * (η' + 1)))
  have hβ : 0 < β := lt_min zero_lt_one (div_pos (mul_pos hη' hρ) (by positivity))
  let θ : H → ℝ := fun z ↦ Real.sqrt (‖z - x₀‖ ^ 2 + β ^ 2)
  let ψ : H → ℝ := fun z ↦ -⟪u₀, z - x₀⟫_ℝ + 2 * η' * θ z
  let K : Set H := S ∩ Metric.closedBall x₀ ρ
  have hK_eq : K = (S ∩ Metric.closedBall x₀ r) ∩ Metric.closedBall x₀ ρ := by
    ext z
    simp only [K, mem_inter_iff, Metric.mem_closedBall]
    exact ⟨fun ⟨hzS, hzρ⟩ ↦ ⟨⟨hzS, hzρ.trans ((min_le_left _ _).trans hr'_le)⟩, hzρ⟩,
      fun ⟨⟨hzS, _⟩, hzρ⟩ ↦ ⟨hzS, hzρ⟩⟩
  have hK_cpt : IsCompact K := by
    rw [hK_eq]
    exact (isCompact_closedBall x₀ ρ).of_isClosed_subset
      (hS_cl.inter Metric.isClosed_closedBall) inter_subset_right
  have hψ_cont : Continuous ψ :=
    ((continuous_const.inner (continuous_id.sub continuous_const)).neg).add
      (continuous_const.mul ((((continuous_id.sub continuous_const).norm.pow 2).add
        continuous_const).sqrt))
  obtain ⟨z₀, hz₀_K, hz₀_min⟩ :=
    hK_cpt.exists_isMinOn ⟨x₀, hx₀, Metric.mem_closedBall_self hρ.le⟩ hψ_cont.continuousOn
  have hz₀_lt : ‖z₀ - x₀‖ < ρ := by
    have hmin_x : ψ z₀ ≤ ψ x₀ := hz₀_min ⟨hx₀, Metric.mem_closedBall_self hρ.le⟩
    have hx_val : θ x₀ = β := by simp [θ, Real.sqrt_sq hβ.le]
    have hz_ge : ‖z₀ - x₀‖ ≤ θ z₀ :=
      (Real.sqrt_sq (norm_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt (by linarith [sq_nonneg β]))
    have hz_δ : ‖z₀ - x₀‖ < δ := by
      have hz_cb : ‖z₀ - x₀‖ ≤ ρ := by
        simpa [dist_eq_norm] using Metric.mem_closedBall.1 hz₀_K.2
      exact hz_cb.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδ))
    have hineq : ⟪u₀, z₀ - x₀⟫_ℝ ≤ (ε + η / 2) * ‖z₀ - x₀‖ := by
      simpa [innerSL_apply_apply] using hball z₀ hz₀_K.1 hz_δ
    have hbd : η' * ‖z₀ - x₀‖ ≤ 2 * η' * β := by
      dsimp [ψ] at hmin_x
      rw [sub_self, inner_zero_right, neg_zero, zero_add, hx_val] at hmin_x
      have hge' : 2 * η' * ‖z₀ - x₀‖ ≤ 2 * η' * θ z₀ :=
        mul_le_mul_of_nonneg_left hz_ge (by positivity)
      have hineq' : ⟪u₀, z₀ - x₀⟫_ℝ ≤ η' * ‖z₀ - x₀‖ :=
        hineq.trans (mul_le_mul_of_nonneg_right (by dsimp [η']; linarith) (norm_nonneg _))
      linarith
    have hle : ‖z₀ - x₀‖ ≤ 2 * β := (mul_le_mul_iff_right₀ hη').1 (by linarith)
    refine hle.trans_lt (calc
      2 * β ≤ 2 * ((η' * ρ) / (2 * (η' + 1))) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) zero_le_two
      _ = ρ * (η' / (η' + 1)) := by field_simp [show η' + 1 ≠ 0 by positivity]
      _ < ρ := mul_lt_of_lt_one_right hρ ((div_lt_one (by positivity)).2 (by linarith)))
  let gθ : H := (θ z₀)⁻¹ • (z₀ - x₀)
  let w₀ : H := u₀ - (2 * η') • gθ
  have hw₀_bd : ‖w₀ - u₀‖ ≤ 2 * η' := by
    rw [show w₀ - u₀ = -((2 * η') • gθ) by dsimp [w₀]; abel, norm_neg, norm_smul,
      Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (norm_hyperboloid_grad_le_one hβ)
  refine ⟨z₀, w₀, hz₀_K.1, hz₀_lt.trans_le (min_le_left _ _), ?_, hw₀_bd⟩
  have hloc : IsLocalMinOn ψ S z₀ := by
    filter_upwards [nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds
      (Metric.mem_ball.2 (by rwa [dist_eq_norm]))), self_mem_nhdsWithin] with y hyB hyS
    exact hz₀_min ⟨hyS, Metric.ball_subset_closedBall hyB⟩
  have hlin : HasFDerivAt (fun z ↦ -⟪u₀, z - x₀⟫_ℝ) (-(innerSL ℝ u₀)) z₀ :=
    (((innerSL ℝ u₀).hasFDerivAt.comp z₀ ((hasFDerivAt_id z₀).sub_const x₀)).neg).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp)
  have hsm : HasFDerivAt ψ (innerSL ℝ (-w₀)) z₀ :=
    (hlin.add ((hasFDerivAt_hyperboloid hβ).const_mul (2 * η'))).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp [w₀, gθ, θ]; ring)
  rw [mem_innerFrechetNormalCone_iff]
  simpa using neg_mem_frechetNormalCone_of_isLocalMinOn_hasFDerivAt hz₀_K.1 hloc hsm

/-- Hyperboloid perturbation of an analytic $\varepsilon$-subgradient of a continuous real
function produces a nearby Fréchet subgradient in `innerFrechetSubdiff`. -/
theorem exists_innerFrechetSubdiff_of_analyticEpsSubdiff_real {φ : H → ℝ} {x₀ u₀ : H}
    {r₀ ε η : ℝ} (hr₀ : 0 < r₀) (hε : 0 ≤ ε) (hη : 0 < η)
    (hcont : ContinuousOn φ (Metric.closedBall x₀ r₀))
    (hineq : ∀ z ∈ Metric.closedBall x₀ r₀,
      φ x₀ + ⟪u₀, z - x₀⟫_ℝ - (ε + η) * ‖z - x₀‖ ≤ φ z) :
    ∃ z₀ w₀ : H, ‖z₀ - x₀‖ < r₀ ∧
      w₀ ∈ innerFrechetSubdiff (fun z ↦ (φ z : EReal)) z₀ ∧ ‖w₀ - u₀‖ ≤ 2 * (ε + η) := by
  let η' : ℝ := ε + η
  have hη' : 0 < η' := by dsimp [η']; linarith
  let β : ℝ := min 1 ((η' * r₀) / (2 * (η' + 1)))
  have hβ : 0 < β := lt_min zero_lt_one (div_pos (mul_pos hη' hr₀) (by positivity))
  let θ : H → ℝ := fun z ↦ Real.sqrt (‖z - x₀‖ ^ 2 + β ^ 2)
  let ψ : H → ℝ := fun z ↦ φ z - ⟪u₀, z - x₀⟫_ℝ + 2 * η' * θ z
  have hψ_cont : ContinuousOn ψ (Metric.closedBall x₀ r₀) :=
    (hcont.sub (continuous_const.inner (continuous_id.sub continuous_const)).continuousOn).add
      (continuous_const.mul ((((continuous_id.sub continuous_const).norm.pow 2).add
        continuous_const).sqrt)).continuousOn
  obtain ⟨z₀, hz₀_cb, hz₀_min⟩ := (isCompact_closedBall x₀ r₀).exists_isMinOn
    ⟨x₀, Metric.mem_closedBall_self hr₀.le⟩ hψ_cont
  have hz₀_lt : ‖z₀ - x₀‖ < r₀ := by
    have hmin_x : ψ z₀ ≤ ψ x₀ := hz₀_min (Metric.mem_closedBall_self hr₀.le)
    have hx_val : θ x₀ = β := by simp [θ, Real.sqrt_sq hβ.le]
    have hz_ge : ‖z₀ - x₀‖ ≤ θ z₀ :=
      (Real.sqrt_sq (norm_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt (by linarith [sq_nonneg β]))
    have hineq_z := hineq z₀ hz₀_cb
    have hbd : η' * ‖z₀ - x₀‖ ≤ 2 * η' * β := by
      dsimp [ψ] at hmin_x
      rw [sub_self, inner_zero_right, hx_val] at hmin_x
      nlinarith
    have hle : ‖z₀ - x₀‖ ≤ 2 * β := (mul_le_mul_iff_right₀ hη').1 (by linarith)
    refine hle.trans_lt (calc
      2 * β ≤ 2 * ((η' * r₀) / (2 * (η' + 1))) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) zero_le_two
      _ = r₀ * (η' / (η' + 1)) := by field_simp [show η' + 1 ≠ 0 by positivity]
      _ < r₀ := mul_lt_of_lt_one_right hr₀ ((div_lt_one (by positivity)).2 (by linarith)))
  let gθ : H := (θ z₀)⁻¹ • (z₀ - x₀)
  let w₀ : H := u₀ - (2 * η') • gθ
  have hw₀_bd : ‖w₀ - u₀‖ ≤ 2 * η' := by
    rw [show w₀ - u₀ = -((2 * η') • gθ) by dsimp [w₀]; abel, norm_neg, norm_smul,
      Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (norm_hyperboloid_grad_le_one hβ)
  refine ⟨z₀, w₀, hz₀_lt, ?_, hw₀_bd⟩
  rw [mem_innerFrechetSubdiff_iff_exists_pos]
  refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun δ hδ ↦ ?_⟩
  have hlin : HasFDerivAt (fun z ↦ -⟪u₀, z - x₀⟫_ℝ) (-(innerSL ℝ u₀)) z₀ :=
    (((innerSL ℝ u₀).hasFDerivAt.comp z₀ ((hasFDerivAt_id z₀).sub_const x₀)).neg).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp)
  have hsm : HasFDerivAt (fun z ↦ -⟪u₀, z - x₀⟫_ℝ + 2 * η' * θ z) (innerSL ℝ (-w₀)) z₀ :=
    (hlin.add ((hasFDerivAt_hyperboloid hβ).const_mul (2 * η'))).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp [w₀, gθ, θ]; ring)
  obtain ⟨δ₁, hδ₁, hsm_b⟩ := Metric.mem_nhds_iff.1 (hsm.isLittleO.bound hδ)
  refine ⟨min (r₀ - ‖z₀ - x₀‖) δ₁, lt_min (sub_pos.2 hz₀_lt) hδ₁, fun y hy ↦ ?_⟩
  rw [EReal.toReal_coe, EReal.coe_le_coe_iff]
  have hy_cb : y ∈ Metric.closedBall x₀ r₀ := Metric.mem_closedBall.2 <| by
    rw [dist_eq_norm]
    linarith [norm_sub_le_norm_sub_add_norm_sub y z₀ x₀, hy.le.trans (min_le_left _ _)]
  have hmin_y : ψ z₀ ≤ ψ y := hz₀_min hy_cb
  have herr : ‖-⟪u₀, y - x₀⟫_ℝ + 2 * η' * θ y - (-⟪u₀, z₀ - x₀⟫_ℝ + 2 * η' * θ z₀) -
      (innerSL ℝ (-w₀)) (y - z₀)‖ ≤ δ * ‖y - z₀‖ :=
    hsm_b (Metric.mem_ball.2 (by rw [dist_eq_norm]; exact hy.trans_le (min_le_right _ _)))
  rw [Real.norm_eq_abs, innerSL_apply_apply, inner_neg_left] at herr
  dsimp [ψ] at hmin_y
  linarith [(abs_le.1 herr).2]

/-- In a finite-dimensional real Hilbert space, `mordukhovichNormalCone S xBar` equals
`limitingNormalCone S xBar` whenever `S` is locally closed at `xBar ∈ S`. -/
theorem mordukhovichNormalCone_eq_limitingNormalCone_of_isLocallyClosed {S : Set H} {xBar : H}
    (hxBar : xBar ∈ S) (hS_cl : ∃ r > (0 : ℝ), IsClosed (S ∩ Metric.closedBall xBar r)) :
    mordukhovichNormalCone S xBar = limitingNormalCone S xBar := by
  refine Subset.antisymm ?_ (limitingNormalCone_subset_mordukhovichNormalCone hxBar)
  obtain ⟨r, hr, hcl⟩ := hS_cl
  intro ξ hξ
  rcases mem_mordukhovichNormalCone_iff.1 hξ with ⟨_, u, ε, η, hε0, hε, huS, hu, hmem, hweak⟩
  have hη_lim : Tendsto η atTop (𝓝 ξ) := tendsto_strongDual_of_weakDual hweak
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hu.eventually (Metric.ball_mem_nhds xBar (half_pos hr)))
  let Φ := (InnerProductSpace.toDual ℝ H).symm
  have hstep (n : ℕ) : ∃ z w : H, z ∈ S ∧ dist z (u (n + N)) < (1 : ℝ) / ((n : ℝ) + 1) ∧
      w ∈ innerFrechetNormalCone S z ∧
      dist (innerSL ℝ w) (η (n + N)) ≤ 2 * (ε (n + N) + (1 : ℝ) / ((n : ℝ) + 1)) := by
    let un := u (n + N)
    let u₀ : H := Φ (η (n + N))
    have hun_b : un ∈ Metric.ball xBar (r / 2) := hN (n + N) (Nat.le_add_left N n)
    have hcl_un : IsClosed (S ∩ Metric.closedBall un (r / 2)) := by
      have hsub : Metric.closedBall un (r / 2) ⊆ Metric.closedBall xBar r := fun z hz ↦ by
        rw [Metric.mem_closedBall] at hz ⊢
        linarith [dist_triangle z un xBar, Metric.mem_ball.1 hun_b]
      rw [show S ∩ Metric.closedBall un (r / 2) =
          (S ∩ Metric.closedBall xBar r) ∩ Metric.closedBall un (r / 2) by
        ext z; exact ⟨fun h ↦ ⟨⟨h.1, hsub h.2⟩, h.2⟩, fun h ↦ ⟨h.1.1, h.2⟩⟩]
      exact hcl.inter Metric.isClosed_closedBall
    have hu₀ : innerSL ℝ u₀ ∈ epsNormalSet (ε (n + N)) S un := by
      have heq : innerSL ℝ u₀ = η (n + N) := innerSL_toDual_symm (η (n + N))
      rw [heq]; exact hmem (n + N)
    obtain ⟨z₀, w₀, hz₀_S, hz₀_lt, hw₀_mem, hw₀_bd⟩ :=
      exists_innerFrechetNormalCone_of_epsNormalSet (huS (n + N)) hcl_un
        (lt_min (half_pos hr) (inv_nat_pos n)) (min_le_left _ _) (hε0 (n + N))
        (inv_nat_pos n) hu₀
    refine ⟨z₀, w₀, hz₀_S, by rw [dist_eq_norm]; exact hz₀_lt.trans_le (min_le_right _ _),
      hw₀_mem, ?_⟩
    rw [dist_eq_norm, ← innerSL_toDual_symm (η (n + N)), ← map_sub (innerSL ℝ),
      innerSL_apply_norm]
    exact hw₀_bd
  choose z w hzS hz_dist hw_mem hw_dist using hstep
  have hz_lim := tendsto_of_dist_lt_one_div hz_dist (hu.comp (tendsto_add_atTop_nat N))
  have hw_lim : Tendsto (fun n ↦ innerSL ℝ (w n)) atTop (𝓝 ξ) := by
    have hdiff0 : Tendsto (fun n ↦ dist (innerSL ℝ (w n)) (η (n + N))) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ dist_nonneg) hw_dist
        (by simpa using ((hε.comp (tendsto_add_atTop_nat N)).add tendsto_inv_nat).const_mul 2)
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ ↦ dist_nonneg)
      (fun n ↦ dist_triangle (innerSL ℝ (w n)) (η (n + N)) ξ) ?_
    simpa using hdiff0.add
      ((tendsto_iff_dist_tendsto_zero.1 hη_lim).comp (tendsto_add_atTop_nat N))
  exact ⟨z, fun n ↦ innerSL ℝ (w n), hw_mem, hz_lim, hw_lim⟩

/-- Equivalent strictly-positive $\varepsilon_k$-normal characterization of `limitingNormalCone` on
locally closed subsets of a finite-dimensional real Hilbert space. -/
theorem mem_limitingNormalCone_iff_exists_eps_pos {S : Set H} {xBar : H} {ξ : H →L[ℝ] ℝ}
    (hxBar : xBar ∈ S) (hS_cl : ∃ r > (0 : ℝ), IsClosed (S ∩ Metric.closedBall xBar r)) :
    ξ ∈ limitingNormalCone S xBar ↔
      ∃ (u : ℕ → H) (ε : ℕ → ℝ) (η : ℕ → H →L[ℝ] ℝ),
        (∀ n, 0 < ε n) ∧ Tendsto ε atTop (𝓝 0) ∧ (∀ n, u n ∈ S) ∧ Tendsto u atTop (𝓝 xBar) ∧
        (∀ n, η n ∈ epsNormalSet (ε n) S (u n)) ∧ Tendsto η atTop (𝓝 ξ) := by
  constructor
  · rintro ⟨u, η, hmem, hu, hη⟩
    exact ⟨u, fun n ↦ (1 : ℝ) / ((n : ℝ) + 1), η, inv_nat_pos, tendsto_inv_nat,
      fun n ↦ (hmem n).1, hu, fun n ↦ epsNormalSet_mono (inv_nat_pos n).le S (u n)
        (by simpa [epsNormalSet_zero_eq_frechetNormalCone] using hmem n), hη⟩
  · rintro ⟨u, ε, η, hε_pos, hε, huS, hu, hmem, hη⟩
    rw [← mordukhovichNormalCone_eq_limitingNormalCone_of_isLocallyClosed hxBar hS_cl,
      mem_mordukhovichNormalCone_iff]
    exact ⟨hxBar, u, ε, η, fun n ↦ (hε_pos n).le, hε, huS, hu, hmem,
      (NormedSpace.Dual.toWeakDual_continuous.tendsto ξ).comp hη⟩

/-- Equivalent strictly-positive $\varepsilon_k$-normal characterization of
`innerLimitingNormalCone` on locally closed subsets of a finite-dimensional real Hilbert space. -/
theorem mem_innerLimitingNormalCone_iff_exists_eps_pos {S : Set H} {xBar v : H}
    (hxBar : xBar ∈ S) (hS_cl : ∃ r > (0 : ℝ), IsClosed (S ∩ Metric.closedBall xBar r)) :
    v ∈ innerLimitingNormalCone S xBar ↔
      ∃ (u w : ℕ → H) (ε : ℕ → ℝ),
        (∀ n, 0 < ε n) ∧ Tendsto ε atTop (𝓝 0) ∧ (∀ n, u n ∈ S) ∧ Tendsto u atTop (𝓝 xBar) ∧
        (∀ n, innerSL ℝ (w n) ∈ epsNormalSet (ε n) S (u n)) ∧ Tendsto w atTop (𝓝 v) := by
  rw [mem_innerLimitingNormalCone_iff, mem_limitingNormalCone_iff_exists_eps_pos hxBar hS_cl]
  let Φ := (InnerProductSpace.toDual ℝ H).symm
  constructor
  · rintro ⟨u, ε, η, hε_pos, hε, huS, hu, hmem, hη⟩
    refine ⟨u, fun n ↦ Φ (η n), ε, hε_pos, hε, huS, hu,
      fun n ↦ by simpa [Φ, innerSL_toDual_symm] using hmem n, ?_⟩
    simpa [Φ, Function.comp_def, ← toDual_eq_innerSL] using
      (Φ.continuous.tendsto (innerSL ℝ v)).comp hη
  · rintro ⟨u, w, ε, hε_pos, hε, huS, hu, hmem, hw⟩
    exact ⟨u, ε, fun n ↦ innerSL ℝ (w n), hε_pos, hε, huS, hu, hmem,
      ((innerSL ℝ).continuous.tendsto v).comp hw⟩

private lemma mordukhovichNormalCone_preimage_le_equiv {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃L[ℝ] F) {S : Set F}
    {x : E} {ξ : E →L[ℝ] ℝ} (hξ : ξ ∈ mordukhovichNormalCone (e ⁻¹' S) x) :
    ξ.comp (e.symm : F →L[ℝ] E) ∈ mordukhovichNormalCone S (e x) := by
  rcases mem_mordukhovichNormalCone_iff.1 hξ with ⟨hx, u, ε, η, hε0, hε, huS, hu, hmem, hweak⟩
  let M : ℝ := ‖(e.symm : F →L[ℝ] E)‖ + 1
  have hM : 0 < M := by positivity
  refine mem_mordukhovichNormalCone_iff.2 ⟨hx, fun n ↦ e (u n), fun n ↦ M * ε n,
    fun n ↦ (η n).comp (e.symm : F →L[ℝ] E), fun n ↦ mul_nonneg hM.le (hε0 n),
    by simpa using hε.const_mul M, huS, (e.continuous.tendsto x).comp hu, fun n ↦ ?_, ?_⟩
  · have hmem_n := mem_epsNormalSet_iff_exists_pos.1 (hmem n)
    rw [mem_epsNormalSet_iff_exists_pos]
    refine ⟨mul_nonneg hM.le (hε0 n), huS n, fun τ hτ ↦ ?_⟩
    obtain ⟨δ, hδ, hball⟩ := hmem_n.2.2 (τ / M) (div_pos hτ hM)
    refine ⟨δ / M, div_pos hδ hM, fun y hy hynorm ↦ ?_⟩
    have hsub : e.symm y - u n = e.symm (y - e (u n)) := by rw [map_sub, e.symm_apply_apply]
    have hnorm_le : ‖e.symm y - u n‖ ≤ M * ‖y - e (u n)‖ := by
      rw [hsub]
      exact ((e.symm : F →L[ℝ] E).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (by dsimp [M]; linarith) (norm_nonneg _))
    have hlt : ‖e.symm y - u n‖ < δ :=
      hnorm_le.trans_lt (by rwa [lt_div_iff₀ hM, mul_comm] at hynorm)
    calc ((η n).comp (e.symm : F →L[ℝ] E)) (y - e (u n)) = η n (e.symm y - u n) := by
          rw [hsub]; rfl
      _ ≤ (ε n + τ / M) * ‖e.symm y - u n‖ := hball (e.symm y) (by simpa using hy) hlt
      _ ≤ (ε n + τ / M) * (M * ‖y - e (u n)‖) :=
          mul_le_mul_of_nonneg_left hnorm_le (add_nonneg (hε0 n) (div_pos hτ hM).le)
      _ = (M * ε n + τ) * ‖y - e (u n)‖ := by field_simp
  · rw [WeakDual.tendsto_iff_forall_eval_tendsto]
    intro y
    exact WeakDual.tendsto_iff_forall_eval_tendsto.1 hweak (e.symm y)

/-- In a finite-dimensional real Hilbert space `H`, `mordukhovichSubdiff f xBar` equals
`limitingSubdiff f xBar` whenever `IsLocallyLowerSemicontinuousAt f xBar`. -/
theorem mordukhovichSubdiff_eq_limitingSubdiff_of_isLocallyLowerSemicontinuousAt
    {f : H → EReal} {xBar : H} (hf : IsLocallyLowerSemicontinuousAt f xBar) :
    mordukhovichSubdiff f xBar = limitingSubdiff f xBar := by
  refine Subset.antisymm ?_ (limitingSubdiff_subset_mordukhovichSubdiff f xBar)
  have hbot := hf.ne_bot
  have htop := hf.ne_top
  set r : ℝ := (f xBar).toReal
  have hr : f xBar = (r : EReal) := (EReal.coe_toReal htop hbot).symm
  obtain ⟨_, _, ε₀, hε₀, hcl_prod⟩ :=
    isLocallyLowerSemicontinuousAt_iff_isClosed_epigraph_inter.1 hf
  intro ξ hξ
  rcases mem_mordukhovichSubdiff_iff.1 hξ with ⟨_, _, u, ε, η, hε0, hε, hu, hfu, hmem, hweak⟩
  have hη_lim : Tendsto η atTop (𝓝 ξ) := tendsto_strongDual_of_weakDual hweak
  have hfu_real : Tendsto (fun n ↦ (f (u n)).toReal) atTop (𝓝 r) :=
    (EReal.tendsto_toReal htop hbot).comp hfu
  have hepi_norm : ∀ n, epigraphLinear (η n) ∈
      epsNormalSet (ε n) (epigraph f) (u n, (f (u n)).toReal) := fun n ↦ by
    have hn_mem := mem_analyticEpsSubdiff_iff.1 (hmem n)
    rw [mem_epsNormalSet_iff_exists_pos]
    refine ⟨hn_mem.1, by simp [EReal.coe_toReal hn_mem.2.2.1 hn_mem.2.1], fun τ hτ ↦ ?_⟩
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (hn_mem.2.2.2 τ hτ)
    refine ⟨δ, hδ, fun p hp hpnorm ↦ ?_⟩
    have hfst : ‖p.1 - u n‖ ≤ ‖p - (u n, (f (u n)).toReal)‖ :=
      norm_fst_le (p - (u n, (f (u n)).toReal))
    have h1 := (hball (y := p.1) (by rw [dist_eq_norm]; exact hfst.trans_lt hpnorm)).trans hp
    rw [EReal.coe_le_coe_iff] at h1
    change η n (p.1 - u n) - (p.2 - (f (u n)).toReal) ≤ (ε n + τ) * _
    linarith [mul_le_mul_of_nonneg_left hfst (add_nonneg hn_mem.1 hτ.le)]
  let e : WithLp 2 (H × ℝ) ≃L[ℝ] (H × ℝ) := WithLp.prodContinuousLinearEquiv 2 ℝ H ℝ
  have hEpi_mem_mord : epigraphLinear ξ ∈ mordukhovichNormalCone (epigraph f) (xBar, r) := by
    rw [mem_mordukhovichNormalCone_iff]
    refine ⟨by simp [hr], fun n ↦ (u n, (f (u n)).toReal), ε, fun n ↦ epigraphLinear (η n),
      hε0, hε, fun n ↦ (mem_epsNormalSet_iff.1 (hepi_norm n)).2.1, hu.prodMk_nhds hfu_real,
      hepi_norm, ?_⟩
    have hc : Continuous (epigraphLinear : (H →L[ℝ] ℝ) → (H × ℝ) →L[ℝ] ℝ) :=
      (((ContinuousLinearMap.compL ℝ (H × ℝ) H ℝ).flip (.fst ℝ H ℝ)).continuous).sub
        continuous_const
    exact (NormedSpace.Dual.toWeakDual_continuous.tendsto (epigraphLinear ξ)).comp
      ((hc.tendsto ξ).comp hη_lim)
  have hLp_mord : (epigraphLinear ξ).comp (e : WithLp 2 (H × ℝ) →L[ℝ] (H × ℝ)) ∈
      mordukhovichNormalCone (e ⁻¹' epigraph f) (WithLp.toLp 2 (xBar, r)) := by
    have hpre_eq : epigraph f = e.symm ⁻¹' (e ⁻¹' epigraph f) := by ext p; simp
    have h1 := mordukhovichNormalCone_preimage_le_equiv e.symm
      (S := e ⁻¹' epigraph f) (x := (xBar, r)) (by simpa [← hpre_eq] using hEpi_mem_mord)
    simpa [e] using h1
  have hLp_cl : ∃ ρ > (0 : ℝ),
      IsClosed ((e ⁻¹' epigraph f) ∩ Metric.closedBall (WithLp.toLp 2 (xBar, r)) ρ) := by
    refine ⟨ε₀, hε₀, ?_⟩
    have hcb : (e ⁻¹' epigraph f) ∩ Metric.closedBall (WithLp.toLp 2 (xBar, r)) ε₀ =
        (e ⁻¹' (epigraph f ∩ (Metric.closedBall xBar ε₀ ×ˢ Metric.closedBall r ε₀))) ∩
          Metric.closedBall (WithLp.toLp 2 (xBar, r)) ε₀ := by
      ext p
      simp only [mem_inter_iff, mem_preimage, mem_prod, Metric.mem_closedBall]
      refine ⟨fun ⟨hp1, hp2⟩ ↦ ⟨⟨hp1, ?_, ?_⟩, hp2⟩, fun ⟨⟨hp1, _⟩, hp2⟩ ↦ ⟨hp1, hp2⟩⟩
      · have hfst : ‖(p - WithLp.toLp 2 (xBar, r)).fst‖ ≤ ‖p - WithLp.toLp 2 (xBar, r)‖ := by
          refine le_of_sq_le_sq ?_ (norm_nonneg _)
          rw [WithLp.prod_norm_sq_eq_of_L2]
          linarith [sq_nonneg ‖(p - WithLp.toLp 2 (xBar, r)).snd‖]
        rw [dist_eq_norm]
        exact hfst.trans (by simpa [dist_eq_norm] using hp2)
      · have hsnd : ‖(p - WithLp.toLp 2 (xBar, r)).snd‖ ≤ ‖p - WithLp.toLp 2 (xBar, r)‖ := by
          refine le_of_sq_le_sq ?_ (norm_nonneg _)
          rw [WithLp.prod_norm_sq_eq_of_L2]
          linarith [sq_nonneg ‖(p - WithLp.toLp 2 (xBar, r)).fst‖]
        rw [dist_eq_norm]
        exact hsnd.trans (by simpa [dist_eq_norm] using hp2)
    rw [hcb]
    exact (hcl_prod.preimage e.continuous).inter Metric.isClosed_closedBall
  rw [mordukhovichNormalCone_eq_limitingNormalCone_of_isLocallyClosed
    (by simp [e, hr]) hLp_cl] at hLp_mord
  have hEpi_lim : epigraphLinear ξ ∈ limitingNormalCone (epigraph f) (xBar, r) := by
    have h1 := (mem_limitingNormalCone_preimage_iff e (S := epigraph f)
      (x := WithLp.toLp 2 (xBar, r))).1 hLp_mord
    have heq : (((epigraphLinear ξ).comp (e : WithLp 2 (H × ℝ) →L[ℝ] (H × ℝ))).comp
        (e.symm : (H × ℝ) →L[ℝ] WithLp 2 (H × ℝ))) = epigraphLinear ξ :=
      ContinuousLinearMap.ext fun p ↦ by simp
    simpa [heq, e] using h1
  exact (mem_limitingSubdiff_iff_epigraphLinear_mem_limitingNormalCone hr).2 hEpi_lim

end Coincidence

/-- Primal Hilbert `WithLp 2 (H × ℝ)` epigraphical normal-cone identification for
`innerLimitingSubdiff`. -/
theorem mem_innerLimitingSubdiff_iff_prodLp_mem_innerLimitingNormalCone_epigraph
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f : H → EReal} {x : H} {r : ℝ} {g : H} (hr : f x = (r : EReal)) :
    g ∈ innerLimitingSubdiff f x ↔
      WithLp.toLp 2 (g, (-1 : ℝ)) ∈
        innerLimitingNormalCone (WithLp.ofLp ⁻¹' epigraph f) (WithLp.toLp 2 (x, r)) := by
  let e : WithLp 2 (H × ℝ) ≃L[ℝ] (H × ℝ) := WithLp.prodContinuousLinearEquiv 2 ℝ H ℝ
  have hlin : (innerSL ℝ (WithLp.toLp 2 (g, (-1 : ℝ)))).comp
      (e.symm : (H × ℝ) →L[ℝ] WithLp 2 (H × ℝ)) = epigraphLinear (innerSL ℝ g) :=
    ContinuousLinearMap.ext fun ⟨u, t⟩ ↦ by
      simp [e, WithLp.prod_inner_apply, epigraphLinear_apply]
      ring
  rw [mem_innerLimitingSubdiff_iff, mem_innerLimitingNormalCone_iff,
    mem_limitingSubdiff_iff_epigraphLinear_mem_limitingNormalCone hr]
  change _ ↔ innerSL ℝ (WithLp.toLp 2 (g, (-1 : ℝ))) ∈
    limitingNormalCone (e ⁻¹' epigraph f) (WithLp.toLp 2 (x, r))
  rw [mem_limitingNormalCone_preimage_iff e, hlin]; rfl

/-! ### Locality and Characteristic Indicators -/

section LocalityAndIndicators

variable {H : Type*} [NormedAddCommGroup H]

/-- Locality of `innerLimitingSubdiff` under eventual equality on a neighborhood of `x`. -/
theorem innerLimitingSubdiff_congr_nhds [InnerProductSpace ℝ H] {f g : H → EReal} {x : H}
    (hfg : f =ᶠ[𝓝 x] g) :
    innerLimitingSubdiff f x = innerLimitingSubdiff g x := by
  ext v; simp [mem_innerLimitingSubdiff_iff, limitingSubdiff_congr_nhds hfg]

/-- Characteristic indicator of a closed set is globally lower semicontinuous. -/
theorem isClosed_lowerSemicontinuous_charIndicator {S : Set H} (hS : IsClosed S) :
    LowerSemicontinuous (charIndicator S) := fun x a ha ↦ by
  change a < charIndicator S x at ha
  by_cases hx : x ∈ S
  · rw [charIndicator_of_mem hx] at ha
    exact Eventually.of_forall fun y ↦ ha.trans_le (charIndicator_nonneg S y)
  · filter_upwards [hS.isOpen_compl.mem_nhds hx] with y hy
    change a < charIndicator S y
    rwa [charIndicator_of_notMem hy, ← charIndicator_of_notMem hx]

/-- Characteristic indicator of a locally closed set is locally lower semicontinuous at `x ∈ S`. -/
theorem isLocallyLowerSemicontinuousAt_charIndicator {S : Set H} {x : H} (hx : x ∈ S)
    (hS : ∃ r > (0 : ℝ), IsClosed (S ∩ Metric.closedBall x r)) :
    IsLocallyLowerSemicontinuousAt (charIndicator S) x := by
  obtain ⟨r, hr, hcl⟩ := hS
  refine ⟨charIndicator_ne_bot S x, by simp [hx], r, hr, fun α _ ↦ ?_⟩
  by_cases hα : 0 ≤ α
  · rw [show {v : H | ‖v - x‖ ≤ r ∧ charIndicator S v ≤ (α : EReal)} =
        S ∩ Metric.closedBall x r by
      ext v; simp only [mem_ofPred_eq, mem_inter_iff, Metric.mem_closedBall, dist_eq_norm]
      by_cases hv : v ∈ S
      · simp [hv, hα]
      · simp [hv, mt top_le_iff.1 (EReal.coe_ne_top α)]]
    exact hcl
  · push Not at hα
    rw [show {v : H | ‖v - x‖ ≤ r ∧ charIndicator S v ≤ (α : EReal)} = ∅ by
      refine eq_empty_of_forall_notMem fun v ⟨_, hv⟩ ↦ ?_
      have h0 := (charIndicator_nonneg S v).trans hv
      rw [← EReal.coe_zero, EReal.coe_le_coe_iff] at h0
      linarith]
    exact isClosed_empty

end LocalityAndIndicators

/-! ### Nonnegative Scaling, Norm Subdifferential, and Convex Coincidence -/

section ScalingNormConvex

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- Every real function `f : H → ℝ` locally Lipschitz at `xBar` has nonempty
`innerLimitingSubdiff` at `xBar`. -/
theorem nonempty_innerLimitingSubdiff_of_isLocallyLipschitzAt {f : H → ℝ} {xBar : H}
    (hf : IsLocallyLipschitzAt f xBar) :
    (innerLimitingSubdiff (fun z ↦ (f z : EReal)) xBar).Nonempty := by
  obtain ⟨K, hK0, U₀, hU₀, hlip₀⟩ := hf
  have hcoe : IsLocallyLipschitzWithAt ((K.toNNReal : ℝ≥0) : ℝ) f xBar :=
    ⟨K.toNNReal.coe_nonneg, U₀, hU₀, fun y hy z hz ↦ by
      simpa [Real.coe_toNNReal K hK0] using hlip₀ y hy z hz⟩
  obtain ⟨U, hU, hlip⟩ := isLocallyLipschitzWithAt_coe_iff_exists_lipschitzOnWith.1 hcoe
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hU
  obtain ⟨ξ, hξ⟩ := nonempty_limitingSubdiff_of_lipschitzOnWith (half_pos hr)
    (hlip.mono ((Metric.closedBall_subset_ball (half_lt_self hr)).trans hball))
  exact ⟨(InnerProductSpace.toDual ℝ H).symm ξ, by
    simpa [mem_innerLimitingSubdiff_iff, innerSL_toDual_symm] using hξ⟩

private lemma ereal_toReal_coe_mul {c : ℝ} (hc : 0 < c) (z : EReal) :
    ((c : EReal) * z).toReal = c * z.toReal := by
  cases z with
  | bot => simp [EReal.coe_mul_bot_of_pos hc]
  | top => simp [EReal.coe_mul_top_of_pos hc]
  | coe r => rw [← EReal.coe_mul, EReal.toReal_coe, EReal.toReal_coe]

private lemma ereal_coe_mul_eq_bot_iff {c : ℝ} (hc : 0 < c) (z : EReal) :
    (c : EReal) * z = ⊥ ↔ z = ⊥ := by
  cases z with
  | bot => simp [EReal.coe_mul_bot_of_pos hc]
  | top => simp [EReal.coe_mul_top_of_pos hc, top_ne_bot]
  | coe r => simp [← EReal.coe_mul]

private lemma ereal_coe_mul_eq_top_iff {c : ℝ} (hc : 0 < c) (z : EReal) :
    (c : EReal) * z = ⊤ ↔ z = ⊤ := by
  cases z with
  | bot => simp [EReal.coe_mul_bot_of_pos hc]
  | top => simp [EReal.coe_mul_top_of_pos hc]
  | coe r => simp [← EReal.coe_mul]

/-- Positive scaling of `innerLimitingSubdiff` for extended-real functionals. -/
theorem innerLimitingSubdiff_smul_of_pos {f : H → EReal} {xBar : H} {c : ℝ} (hc : 0 < c) :
    innerLimitingSubdiff (fun z ↦ (c : EReal) * f z) xBar = c • innerLimitingSubdiff f xBar := by
  have hfre_iff : ∀ (z g : H),
      g ∈ innerFrechetSubdiff (fun w ↦ (c : EReal) * f w) z ↔
        c⁻¹ • g ∈ innerFrechetSubdiff f z := fun z g ↦ by
    rw [mem_innerFrechetSubdiff_iff_exists_pos, mem_innerFrechetSubdiff_iff_exists_pos]
    refine and_congr (not_congr (ereal_coe_mul_eq_bot_iff hc (f z)))
      (and_congr (not_congr (ereal_coe_mul_eq_top_iff hc (f z))) ⟨fun h δ hδ ↦ ?_, fun h δ hδ ↦ ?_⟩)
    · obtain ⟨r, hr, hball⟩ := h (c * δ) (mul_pos hc hδ)
      refine ⟨r, hr, fun y hy ↦ ?_⟩
      have h1 := hball y hy
      cases hfy : f y with
      | bot =>
        rw [hfy, EReal.coe_mul_bot_of_pos hc] at h1
        exact False.elim (not_le.2 (EReal.bot_lt_coe _) h1)
      | top => exact le_top
      | coe s =>
        rw [hfy, ← EReal.coe_mul, EReal.coe_le_coe_iff, ereal_toReal_coe_mul hc] at h1
        rw [EReal.coe_le_coe_iff, real_inner_smul_left]
        have hc_inv : 0 < c⁻¹ := inv_pos.2 hc
        have hm := mul_le_mul_of_nonneg_left h1 hc_inv.le
        have heq1 : c⁻¹ * (c * (f z).toReal + ⟪g, y - z⟫_ℝ - c * δ * ‖y - z‖) =
            (f z).toReal + c⁻¹ * ⟪g, y - z⟫_ℝ - δ * ‖y - z‖ := by
          field_simp [hc.ne']
        have heq2 : c⁻¹ * (c * s) = s := by field_simp [hc.ne']
        linarith
    · obtain ⟨r, hr, hball⟩ := h (δ / c) (div_pos hδ hc)
      refine ⟨r, hr, fun y hy ↦ ?_⟩
      have h1 := hball y hy
      cases hfy : f y with
      | bot => rw [hfy] at h1; exact False.elim (not_le.2 (EReal.bot_lt_coe _) h1)
      | top => rw [EReal.coe_mul_top_of_pos hc]; exact le_top
      | coe s =>
        rw [hfy, EReal.coe_le_coe_iff, real_inner_smul_left] at h1
        rw [← EReal.coe_mul, EReal.coe_le_coe_iff, ereal_toReal_coe_mul hc]
        have hm := mul_le_mul_of_nonneg_left h1 hc.le
        have heq1 : c * ((f z).toReal + c⁻¹ * ⟪g, y - z⟫_ℝ - δ / c * ‖y - z‖) =
            c * (f z).toReal + ⟪g, y - z⟫_ℝ - δ * ‖y - z‖ := by
          field_simp [hc.ne']
        linarith
  ext g
  simp only [Set.mem_smul_set, mem_innerLimitingSubdiff_iff_exists_seq]
  constructor
  · rintro ⟨hbot, htop, u, d, hmem, hu, hval, hd⟩
    have hbot' : f xBar ≠ ⊥ := mt (ereal_coe_mul_eq_bot_iff hc (f xBar)).2 hbot
    have htop' : f xBar ≠ ⊤ := mt (ereal_coe_mul_eq_top_iff hc (f xBar)).2 htop
    refine ⟨c⁻¹ • g, ⟨hbot', htop', u, fun n ↦ c⁻¹ • d n, fun n ↦ (hfre_iff _ _).1 (hmem n),
      hu, ?_, hd.const_smul c⁻¹⟩, smul_inv_smul₀ hc.ne' g⟩
    have hm := hval.const_mul c⁻¹
    rw [ereal_toReal_coe_mul hc, inv_mul_cancel_left₀ hc.ne'] at hm
    exact hm.congr fun n ↦ by
      rw [ereal_toReal_coe_mul hc, inv_mul_cancel_left₀ hc.ne']
  · rintro ⟨w, ⟨hbot, htop, u, d, hmem, hu, hval, hd⟩, rfl⟩
    have hbot' : (c : EReal) * f xBar ≠ ⊥ := mt (ereal_coe_mul_eq_bot_iff hc (f xBar)).1 hbot
    have htop' : (c : EReal) * f xBar ≠ ⊤ := mt (ereal_coe_mul_eq_top_iff hc (f xBar)).1 htop
    refine ⟨hbot', htop', u, fun n ↦ c • d n, fun n ↦ (hfre_iff _ _).2 ?_, hu, ?_, hd.const_smul c⟩
    · simpa [smul_smul, inv_mul_cancel₀ hc.ne'] using hmem n
    · rw [ereal_toReal_coe_mul hc]
      exact (hval.const_mul c).congr fun n ↦ (ereal_toReal_coe_mul hc (f (u n))).symm

/-- Nonnegative scaling of `innerLimitingSubdiff` for locally Lipschitz real functions. -/
theorem innerLimitingSubdiff_smul_of_nonneg {f : H → ℝ} {xBar : H} {c : ℝ} (hc : 0 ≤ c)
    (hf : IsLocallyLipschitzAt f xBar) :
    innerLimitingSubdiff (fun z ↦ ((c * f z : ℝ) : EReal)) xBar =
      c • innerLimitingSubdiff (fun z ↦ (f z : EReal)) xBar := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · obtain ⟨w₀, hw₀⟩ := nonempty_innerLimitingSubdiff_of_isLocallyLipschitzAt hf
    ext g
    simp only [zero_mul, EReal.coe_zero, Set.mem_smul_set, zero_smul]
    have hzero : (fun _ : H ↦ (0 : EReal)) = fun z : H ↦ ((0 : ℝ) : EReal) := rfl
    rw [mem_innerLimitingSubdiff_iff, hzero,
      limitingSubdiff_coe_eq_singleton_of_contDiffAt (contDiffAt_const (c := (0 : ℝ))),
      mem_singleton_iff, (hasFDerivAt_const (0 : ℝ) xBar).fderiv]
    constructor
    · intro hg
      have hg0 : g = 0 := by
        simpa [innerSL_apply_apply] using DFunLike.congr_fun hg g
      exact ⟨w₀, hw₀, hg0.symm⟩
    · rintro ⟨_, _, rfl⟩; simp
  · simp_rw [EReal.coe_mul]
    exact innerLimitingSubdiff_smul_of_pos hc_pos

/-- Exact limiting subdifferential of the shifted Euclidean norm `z ↦ ‖z - xBar‖` at `xBar`. -/
theorem innerLimitingSubdiff_norm_sub_self_eq_closedBall (xBar : H) :
    innerLimitingSubdiff (fun z : H ↦ (‖z - xBar‖ : EReal)) xBar = Metric.closedBall (0 : H) 1 := by
  have hconv : ConvexOn ℝ Set.univ (fun z : H ↦ ‖z - xBar‖) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have hsplit : a • x + b • y - xBar = a • (x - xBar) + b • (y - xBar) := by
      rw [smul_sub, smul_sub, ← add_sub_add_comm, ← add_smul, hab, one_smul]
    change ‖a • x + b • y - xBar‖ ≤ a * ‖x - xBar‖ + b * ‖y - xBar‖
    rw [hsplit]
    exact (norm_add_le _ _).trans (by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
  have hepi : Convex ℝ {p : H × ℝ | (‖p.1 - xBar‖ : EReal) ≤ (p.2 : EReal)} := by
    simpa [EReal.coe_le_coe_iff] using hconv.convex_epigraph
  ext v
  rw [mem_innerLimitingSubdiff_iff, ← toDual_eq_innerSL,
    toDual_mem_limitingSubdiff_iff_mem_subdifferential hepi, TauCeti.mem_subdifferential_iff,
    Metric.mem_closedBall, dist_zero_right]
  simp only [sub_self, norm_zero, EReal.coe_zero, innerₗ_apply_apply, zero_add,
    EReal.coe_le_coe_iff, EReal.zero_ne_bot, EReal.zero_ne_top, ne_eq, not_false_eq_true,
    true_and]
  refine ⟨fun h ↦ ?_, fun hv y ↦ (real_inner_le_norm (y - xBar) v).trans
    (mul_le_of_le_one_right (norm_nonneg _) hv)⟩
  by_cases hv0 : v = 0
  · simp [hv0]
  · have hpos : 0 < ‖v‖ := norm_pos_iff.2 hv0
    have h1 := h (xBar + v)
    rw [add_sub_cancel_left, real_inner_self_eq_norm_sq, sq] at h1
    exact le_of_mul_le_mul_right (h1.trans_eq (one_mul ‖v‖).symm) hpos

/-- Convex coincidence for `innerLimitingSubdiff` of a continuous convex real function. -/
theorem innerLimitingSubdiff_coe_eq_subdifferential_of_convexOn {f : H → ℝ} {xBar : H}
    (hf_conv : ConvexOn ℝ Set.univ f) :
    innerLimitingSubdiff (fun z ↦ (f z : EReal)) xBar =
      TauCeti.subdifferential (innerₗ H) (fun z ↦ (f z : EReal)) xBar := by
  have hepi : Convex ℝ {p : H × ℝ | (f p.1 : EReal) ≤ (p.2 : EReal)} := by
    simpa [EReal.coe_le_coe_iff] using hf_conv.convex_epigraph
  ext v
  rw [mem_innerLimitingSubdiff_iff, ← toDual_eq_innerSL,
    toDual_mem_limitingSubdiff_iff_mem_subdifferential hepi]

end ScalingNormConvex

end VariationalAnalysis
