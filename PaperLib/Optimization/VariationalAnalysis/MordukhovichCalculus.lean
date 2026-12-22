/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.VariationalAnalysis.ClarkeCalculus
public import PaperLib.Optimization.VariationalAnalysis.HorizonClarke
public import PaperLib.Optimization.VariationalAnalysis.MordukhovichSubdiff

import PaperLib.Optimization.VariationalAnalysis.Coderivative
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Mordukhovich Subdifferential Calculus on Finite-Dimensional Hilbert Spaces

Finite-dimensional subdifferential calculus for the weak-* Mordukhovich subdifferential
`VariationalAnalysis.mordukhovichSubdiffReal` and upper Mordukhovich subdifferential
`VariationalAnalysis.upperMordukhovichSubdiffReal` of locally Lipschitz functions on real
inner-product spaces:

- **Upper subdifferential & basic calculus** (
 ): `VariationalAnalysis.upperMordukhovichSubdiffReal`,
  constant, zero, positive/nonnegative/negative scalar multiplication, Fermat local-minimum
  rule, and strict-Fréchet remainder invariance.
- **Finite-dimensional coincidence & nonemptiness**
: equality of `mordukhovichSubdiffReal` and
  `limitingSubdiff` at locally Lipschitz points, Hilbert-space Riesz equivalence with
  `innerLimitingSubdiff`, and nonemptiness.
- **Sum, finite pointwise maximum & quotient rules**:
  binary/finite sum rules, active-index convex-combination inclusion for `Finset.sup'`, and
  locally Lipschitz quotient rule.
- **`[Nontrivial]` separation witnesses**:
  strictness and non-singleton witnesses for the norm, finite maximum, and quotient rules.
## References
* Nguyen Huy Hung, Nguyen Van Tuyen, *Optimality conditions and duality relations in nonsmooth
  fractional interval-valued multiobjective optimization*, arXiv:2212.12235 (2022) (CC BY 4.0). -/

open Filter Set
open scoped Topology NNReal Pointwise InnerProductSpace

namespace VariationalAnalysis

/-! ### Private Helpers -/

private lemma inv_nat_pos (n : ℕ) : (0 : ℝ) < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
private lemma tendsto_inv_nat : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat
private lemma tendsto_of_dist_lt_one_div {α : Type*} [PseudoMetricSpace α] {a b : ℕ → α} {c : α}
    (hab : ∀ n, dist (a n) (b n) < (1 : ℝ) / ((n : ℝ) + 1)) (hbc : Tendsto b atTop (𝓝 c)) :
    Tendsto a atTop (𝓝 c) :=
  tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero (fun _ ↦ dist_nonneg)
    (fun n ↦ (dist_triangle (a n) (b n) c).trans (add_le_add (hab n).le le_rfl))
    (by simpa using tendsto_inv_nat.add (tendsto_iff_dist_tendsto_zero.1 hbc))
private lemma opNorm_innerSL_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (v : H) : ‖innerSL ℝ v‖ = ‖v‖ :=
  (show innerSL ℝ v = InnerProductSpace.toDual ℝ H v by ext _; rfl) ▸
    (InnerProductSpace.toDual ℝ H).norm_map v
private lemma tendsto_finset_sum_zero {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) : Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simpa [Finset.sum_insert hi] using
      (hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
private lemma tendsto_norm_zero_of_weakDual_tendsto_zero {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [FiniteDimensional ℝ H] {η : ℕ → StrongDual ℝ H}
    (hη : Tendsto (fun n ↦ WeakDual.toStrongDual.symm (η n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ‖η n‖) atTop (𝓝 0) := by
  let b := Module.finBasis ℝ H
  let T : H →L[ℝ] (Fin (Module.finrank ℝ H) → ℝ) := b.equivFun.toLinearMap.toContinuousLinearMap
  have hbound : ∀ n, ‖η n‖ ≤ ∑ i : Fin (Module.finrank ℝ H), ‖T‖ * ‖η n (b i)‖ := fun n ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _
      (Finset.sum_nonneg fun i _ ↦ mul_nonneg (norm_nonneg T) (norm_nonneg _)) fun x ↦ ?_
    have hsum : η n x = ∑ i, b.equivFun x i * η n (b i) := by
      conv_lhs => rw [← b.sum_repr x]
      rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul]; rfl
    calc ‖η n x‖ = ‖∑ i, b.equivFun x i * η n (b i)‖ := by rw [hsum]
      _ ≤ ∑ i, ‖b.equivFun x i * η n (b i)‖ := norm_sum_le _ _
      _ ≤ ∑ i, (‖T‖ * ‖η n (b i)‖) * ‖x‖ := Finset.sum_le_sum fun i _ ↦ by
        rw [norm_mul]; have hc := (norm_le_pi_norm (T x) i).trans (T.le_opNorm x)
        exact (mul_le_mul_of_nonneg_right hc (norm_nonneg _)).trans_eq (by ring)
      _ = (∑ i, ‖T‖ * ‖η n (b i)‖) * ‖x‖ := by rw [Finset.sum_mul]
  refine squeeze_zero (fun n ↦ norm_nonneg (η n)) hbound (tendsto_finset_sum_zero Finset.univ ?_)
  intro i _
  simpa [show (0 : WeakDual ℝ H) (b i) = 0 from rfl] using ((WeakDual.continuous_eval
    continuous_id (b i)).tendsto (0 : WeakDual ℝ H)).comp hη |>.norm.const_mul ‖T‖
private lemma tendsto_of_weakDual_tendsto_finiteDim {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [FiniteDimensional ℝ H] {η : ℕ → StrongDual ℝ H} {ξ : StrongDual ℝ H}
    (hη : Tendsto (fun n ↦ WeakDual.toStrongDual.symm (η n)) atTop
      (𝓝 (WeakDual.toStrongDual.symm ξ))) : Tendsto η atTop (𝓝 ξ) := by
  have hsub : Tendsto (fun n ↦ WeakDual.toStrongDual.symm (η n - ξ)) atTop (𝓝 0) := by
    simpa using hη.sub_const (WeakDual.toStrongDual.symm ξ)
  exact tendsto_iff_norm_sub_tendsto_zero.2 (tendsto_norm_zero_of_weakDual_tendsto_zero hsub)

private lemma hasFDerivAt_hyperboloid {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {x₀ z₀ : H} {β : ℝ} (hβ : 0 < β) :
    HasFDerivAt (fun z : H ↦ Real.sqrt (‖z - x₀‖ ^ 2 + β ^ 2))
      (innerSL ℝ ((Real.sqrt (‖z₀ - x₀‖ ^ 2 + β ^ 2))⁻¹ • (z₀ - x₀))) z₀ := by
  have hden : 0 < ‖z₀ - x₀‖ ^ 2 + β ^ 2 := by positivity
  refine ((Real.hasDerivAt_sqrt hden.ne').comp_hasFDerivAt z₀
    (((hasStrictFDerivAt_norm_sq (z₀ - x₀)).hasFDerivAt.comp z₀
      ((hasFDerivAt_id z₀).sub_const x₀)).add_const (β ^ 2))).congr_fderiv
    (ContinuousLinearMap.ext fun _ ↦ ?_)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, smul_apply,
    innerSL_apply_apply, real_inner_smul_left, smul_eq_mul]; ring

private lemma norm_hyperboloid_grad_le_one {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {x₀ z₀ : H} {β : ℝ} (hβ : 0 < β) :
    ‖(Real.sqrt (‖z₀ - x₀‖ ^ 2 + β ^ 2))⁻¹ • (z₀ - x₀)‖ ≤ 1 := by
  have hθ : 0 < Real.sqrt (‖z₀ - x₀‖ ^ 2 + β ^ 2) := Real.sqrt_pos.2 (by positivity)
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hθ.le), inv_mul_le_iff₀ hθ, mul_one]
  exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le
    (Real.sqrt_le_sqrt (by linarith [sq_nonneg β]))

private lemma frechetSubdiff_of_eps_frechet {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {φ : H → ℝ} {x₀ : H}
    {η₀ : StrongDual ℝ H} {r₀ μ : ℝ}
    (hr₀ : 0 < r₀) (hμ : 0 < μ) (hcont : ContinuousOn φ (Metric.closedBall x₀ r₀))
    (hineq : ∀ z ∈ Metric.closedBall x₀ r₀, φ x₀ + η₀ (z - x₀) - μ * ‖z - x₀‖ ≤ φ z) :
    ∃ (z₀ : H) (ζ₀ : StrongDual ℝ H), ‖z₀ - x₀‖ < r₀ ∧
      ζ₀ ∈ frechetSubdiff (fun z ↦ (φ z : EReal)) z₀ ∧ ‖ζ₀ - η₀‖ ≤ 2 * μ := by
  let β : ℝ := min 1 ((μ * r₀) / (2 * (μ + 1)))
  have hβ : 0 < β := lt_min zero_lt_one (div_pos (mul_pos hμ hr₀) (by positivity))
  let θ : H → ℝ := fun z ↦ Real.sqrt (‖z - x₀‖ ^ 2 + β ^ 2)
  let ψ : H → ℝ := fun z ↦ φ z - η₀ (z - x₀) + 2 * μ * θ z
  have hψ_cont : ContinuousOn ψ (Metric.closedBall x₀ r₀) :=
    (hcont.sub (η₀.continuous.comp (continuous_id.sub continuous_const)).continuousOn).add
      (continuous_const.mul ((((continuous_id.sub continuous_const).norm.pow 2).add
        continuous_const).sqrt)).continuousOn
  obtain ⟨z₀, hz₀_cb, hz₀_min⟩ := (isCompact_closedBall x₀ r₀).exists_isMinOn
    ⟨x₀, Metric.mem_closedBall_self hr₀.le⟩ hψ_cont
  have hz₀_lt : ‖z₀ - x₀‖ < r₀ := by
    have hmin_x := hz₀_min (Metric.mem_closedBall_self hr₀.le)
    have hx_val : θ x₀ = β := by simp [θ, Real.sqrt_sq hβ.le]
    have hz_ge : ‖z₀ - x₀‖ ≤ θ z₀ := (Real.sqrt_sq (norm_nonneg _)).symm.trans_le
      (Real.sqrt_le_sqrt (by linarith [sq_nonneg β]))
    have hineq_z := hineq z₀ hz₀_cb
    have hbd : μ * ‖z₀ - x₀‖ ≤ 2 * μ * β := by
      dsimp [ψ] at hmin_x; rw [sub_self, map_zero, hx_val] at hmin_x; nlinarith
    have hle : ‖z₀ - x₀‖ ≤ 2 * β := (mul_le_mul_iff_right₀ hμ).1 (by linarith)
    refine hle.trans_lt (calc
      2 * β ≤ 2 * ((μ * r₀) / (2 * (μ + 1))) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) zero_le_two
      _ = r₀ * (μ / (μ + 1)) := by field_simp [show μ + 1 ≠ 0 by positivity]
      _ < r₀ := mul_lt_of_lt_one_right hr₀ ((div_lt_one (by positivity)).2 (by linarith)))
  let gθ : H := (θ z₀)⁻¹ • (z₀ - x₀); let ζ₀ : StrongDual ℝ H := η₀ - (2 * μ) • innerSL ℝ gθ
  have hζ₀_bd : ‖ζ₀ - η₀‖ ≤ 2 * μ := by
    rw [show ζ₀ - η₀ = -((2 * μ) • innerSL ℝ gθ) by dsimp [ζ₀]; abel, norm_neg, norm_smul,
      Real.norm_of_nonneg (by positivity), opNorm_innerSL_eq]
    exact mul_le_of_le_one_right (by positivity) (norm_hyperboloid_grad_le_one hβ)
  refine ⟨z₀, ζ₀, hz₀_lt, ?_, hζ₀_bd⟩
  rw [mem_frechetSubdiff_coe_iff]; intro ε hε
  have hlin : HasFDerivAt (fun z ↦ -η₀ (z - x₀)) (-η₀) z₀ :=
    ((η₀.hasFDerivAt.comp z₀ ((hasFDerivAt_id z₀).sub_const x₀)).neg).congr_fderiv
      (ContinuousLinearMap.ext fun _ ↦ by simp)
  have hsm : HasFDerivAt (fun z ↦ -η₀ (z - x₀) + 2 * μ * θ z) (-ζ₀) z₀ :=
    (hlin.add ((hasFDerivAt_hyperboloid hβ).const_mul (2 * μ))).congr_fderiv
      (ContinuousLinearMap.ext fun _ ↦ by simp [ζ₀, gθ, θ]; ring)
  obtain ⟨δ₁, hδ₁, hsm_b⟩ := Metric.mem_nhds_iff.1 (hsm.isLittleO.bound hε)
  rw [Metric.eventually_nhds_iff]
  refine ⟨min (r₀ - ‖z₀ - x₀‖) δ₁, lt_min (sub_pos.2 hz₀_lt) hδ₁, fun {y} hy ↦ ?_⟩
  have hy_cb : y ∈ Metric.closedBall x₀ r₀ := Metric.mem_closedBall.2 <| by
    rw [dist_eq_norm] at hy ⊢
    linarith [norm_sub_le_norm_sub_add_norm_sub y z₀ x₀, hy.le.trans (min_le_left _ _)]
  have hmin_y := hz₀_min hy_cb
  have herr := hsm_b (Metric.mem_ball.2 (hy.trans_le (min_le_right _ _)))
  dsimp only [Set.mem_ofPred_eq] at hmin_y herr
  rw [Real.norm_eq_abs, neg_apply] at herr; dsimp [ψ] at hmin_y; linarith [(abs_le.1 herr).2]

private lemma smul_mem_analyticEpsSubdiff_coe {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] {ε c : ℝ} (hc : 0 ≤ c) {f : X → ℝ} {x : X} {ξ : StrongDual ℝ X}
    (hξ : ξ ∈ analyticEpsSubdiff ε (fun z ↦ (f z : EReal)) x) :
    c • ξ ∈ analyticEpsSubdiff (c * ε) (fun z ↦ ((c • f) z : EReal)) x := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · rw [mem_analyticEpsSubdiff_coe_iff]
    refine ⟨by simp, fun η hη ↦ Filter.Eventually.of_forall fun y ↦ ?_⟩
    simp only [zero_smul, Pi.zero_apply, zero_apply, add_zero, zero_mul, sub_nonpos]
    exact mul_nonneg (by linarith) (norm_nonneg _)
  · rw [mem_analyticEpsSubdiff_coe_iff] at hξ ⊢
    refine ⟨mul_nonneg hc hξ.1, fun η hη ↦ ?_⟩
    filter_upwards [hξ.2 (η / c) (div_pos hη hc_pos)] with y hy
    simp only [Pi.smul_apply, smul_eq_mul, smul_apply]
    have hmul := mul_le_mul_of_nonneg_left hy hc
    linarith [show c * ((ε + η / c) * ‖y - x‖) = (c * ε + η) * ‖y - x‖ by field_simp]

private lemma isLocallyLipschitzAt_const {X : Type*} [SeminormedAddCommGroup X]
    (c : ℝ) (x : X) : IsLocallyLipschitzAt (fun _ : X ↦ c) x :=
  ⟨0, le_rfl, univ, univ_mem, fun _ _ _ _ ↦ by simp⟩
private lemma isLocallyLipschitzAt_smul {X : Type*} [SeminormedAddCommGroup X]
    {f : X → ℝ} {x : X} (hf : IsLocallyLipschitzAt f x) (c : ℝ) :
    IsLocallyLipschitzAt (fun z ↦ c * f z) x := by
  obtain ⟨K, hK, U, hU, hLip⟩ := hf
  refine ⟨|c| * K, mul_nonneg (abs_nonneg c) hK, U, hU, fun y hy z hz ↦ ?_⟩
  rw [← mul_sub, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hLip y hy z hz) (abs_nonneg c)
private lemma isLocallyLipschitzAt_finset_sum {X : Type*} [SeminormedAddCommGroup X]
    {ι : Type*} (s : Finset ι) {φ : ι → X → ℝ} {x : X}
    (hφ : ∀ l ∈ s, IsLocallyLipschitzAt (φ l) x) :
    IsLocallyLipschitzAt (fun z ↦ ∑ l ∈ s, φ l z) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isLocallyLipschitzAt_const 0 x
  | insert a s ha ih =>
    have hfun : (fun z ↦ ∑ l ∈ insert a s, φ l z) = φ a + fun z ↦ ∑ l ∈ s, φ l z := by
      ext z; simp [Finset.sum_insert ha]
    rw [hfun]; exact (hφ a (Finset.mem_insert_self a s)).add
      (ih fun l hl ↦ hφ l (Finset.mem_insert_of_mem hl))
private lemma exists_uniform_lipschitz_finset {X : Type*} [NormedAddCommGroup X]
    {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {φ : ι → X → ℝ} {xBar : X}
    (hφ : ∀ l ∈ s, IsLocallyLipschitzAt (φ l) xBar) :
    ∃ (K R : ℝ), 0 ≤ K ∧ 0 < R ∧
      ∀ l ∈ s, ∀ x ∈ Metric.ball xBar R, ∀ y ∈ Metric.ball xBar R,
        |φ l x - φ l y| ≤ K * ‖x - y‖ := by
  choose K₀ hK₀ U₀ hU₀ hLip₀ using fun i : s ↦ hφ i.val i.property
  choose r₀ hr₀ hball₀ using fun i : s ↦ Metric.mem_nhds_iff.1 (hU₀ i)
  have hs_att : s.attach.Nonempty := hs.attach
  let K : ℝ := s.attach.sup' hs_att K₀; let R : ℝ := s.attach.inf' hs_att r₀
  refine ⟨K, R, (hK₀ hs_att.choose).trans (Finset.le_sup' K₀ hs_att.choose_spec),
    (Finset.lt_inf'_iff hs_att).2 fun i _ ↦ hr₀ i, fun l hl x hx y hy ↦ ?_⟩
  let i : s := ⟨l, hl⟩; have hR_le : R ≤ r₀ i := Finset.inf'_le r₀ (Finset.mem_attach s i)
  exact (hLip₀ i x (hball₀ i (Metric.mem_ball.2 ((Metric.mem_ball.1 hx).trans_le hR_le))) y
    (hball₀ i (Metric.mem_ball.2 ((Metric.mem_ball.1 hy).trans_le hR_le)))).trans
    (mul_le_mul_of_nonneg_right (Finset.le_sup' K₀ (Finset.mem_attach s i)) (norm_nonneg _))
private lemma isLocallyLipschitzAt_finsetSup' {X : Type*} [NormedAddCommGroup X]
    {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {φ : ι → X → ℝ} {xBar : X}
    (hφ : ∀ l ∈ s, IsLocallyLipschitzAt (φ l) xBar) :
    IsLocallyLipschitzAt (fun x ↦ s.sup' hs (fun l ↦ φ l x)) xBar := by
  obtain ⟨K, R, hK, hR, hLip⟩ := exists_uniform_lipschitz_finset hs hφ
  refine ⟨K, hK, Metric.ball xBar R, Metric.ball_mem_nhds xBar hR, fun x hx y hy ↦ ?_⟩
  have hle : ∀ u ∈ Metric.ball xBar R, ∀ v ∈ Metric.ball xBar R,
      s.sup' hs (fun l ↦ φ l u) - s.sup' hs (fun l ↦ φ l v) ≤ K * ‖u - v‖ := fun u hu v hv ↦ by
    rw [sub_le_iff_le_add]; refine Finset.sup'_le hs _ fun l hl ↦ ?_
    linarith [(le_abs_self _).trans (hLip l hl u hu v hv), Finset.le_sup' (fun k ↦ φ k v) hl]
  rw [abs_le]; refine ⟨?_, hle x hx y hy⟩
  have h2 := hle y hy x hx; rw [norm_sub_rev] at h2; linarith
private lemma supAtt_update_sub_le {ι : Type*} [DecidableEq ι] {s : Finset ι}
    (hs : s.attach.Nonempty) (y : s → ℝ) (i : s) {t : ℝ} (ht : 0 ≤ t) :
    s.attach.sup' hs (Function.update y i (y i - t)) ≤ s.attach.sup' hs y :=
  Finset.sup'_le hs _ fun j _ ↦ by
    by_cases hji : j = i
    · subst hji; simp only [Function.update_self]
      exact (sub_le_self _ ht).trans (Finset.le_sup' y (Finset.mem_attach s j))
    · simp only [Function.update_of_ne hji]; exact Finset.le_sup' y (Finset.mem_attach s j)
private lemma supAtt_update_add_le_of_lt {ι : Type*} [DecidableEq ι] {s : Finset ι}
    (hs : s.attach.Nonempty) (y : s → ℝ) (i : s) {t : ℝ} (ht : t ≤ s.attach.sup' hs y - y i) :
    s.attach.sup' hs (Function.update y i (y i + t)) ≤ s.attach.sup' hs y :=
  Finset.sup'_le hs _ fun j _ ↦ by
    by_cases hji : j = i
    · subst hji; simp only [Function.update_self]; linarith
    · simp only [Function.update_of_ne hji]; exact Finset.le_sup' y (Finset.mem_attach s j)
private lemma supAtt_add_const {ι : Type*} {s : Finset ι} (hs : s.attach.Nonempty)
    (y : s → ℝ) (t : ℝ) : s.attach.sup' hs (fun j ↦ y j + t) = s.attach.sup' hs y + t :=
  le_antisymm
    (Finset.sup'_le hs _ fun j _ ↦ by linarith [Finset.le_sup' y (Finset.mem_attach s j)])
    (le_sub_iff_add_le.1 (Finset.sup'_le hs _ fun j _ ↦
      le_sub_iff_add_le.2 (Finset.le_sup' (fun k ↦ y k + t) (Finset.mem_attach s j))))
private lemma quad_update_diff {ι : Type*} [Fintype ι] [DecidableEq ι] (v y : ι → ℝ) (i : ι)
    (val : ℝ) : (∑ j : ι, (v j - Function.update y i val j) ^ 2) - (∑ j : ι, (v j - y j) ^ 2) =
      (v i - val) ^ 2 - (v i - y i) ^ 2 := by
  have herase : ∑ j ∈ Finset.univ.erase i, (v j - Function.update y i val j) ^ 2 =
      ∑ j ∈ Finset.univ.erase i, (v j - y j) ^ 2 :=
    Finset.sum_congr rfl fun j hj ↦ by simp [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), herase, Function.update_self]; ring

private lemma finsetSup'_quad_penalized_multipliers {ι : Type*} {s : Finset ι}
    (hs : s.attach.Nonempty) {c M : ℝ} (hc : 0 < c) {v y : s → ℝ}
    (hy_ioo : ∀ i : s, y i ∈ Set.Ioo (-M) M)
    (hy_min : ∀ y' ∈ Set.pi univ (fun _ : s ↦ Set.Icc (-M) M),
      s.attach.sup' hs y + (c / 2) * ∑ i : s, (v i - y i) ^ 2 ≤
        s.attach.sup' hs y' + (c / 2) * ∑ i : s, (v i - y' i) ^ 2) :
    (∀ i : s, 0 ≤ c * (v i - y i)) ∧ (∑ i : s, c * (v i - y i)) = 1 ∧
      (∀ i : s, y i < s.attach.sup' hs y → c * (v i - y i) = 0) := by
  classical
  let mk : ℝ := s.attach.sup' hs y; let μ : s → ℝ := fun i ↦ c * (v i - y i)
  have hnonneg : ∀ i : s, 0 ≤ μ i := fun i ↦ by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let t : ℝ := min ((y i - (-M)) / 2) (ε / c)
    have ht_pos : 0 < t := lt_min (half_pos (sub_pos.2 (hy_ioo i).1)) (div_pos hε hc)
    let y' : s → ℝ := Function.update y i (y i - t)
    have hy'_mem : y' ∈ Set.pi univ (fun _ : s ↦ Set.Icc (-M) M) := fun j _ ↦ by
      by_cases hji : j = i
      · subst hji; simp only [y', Function.update_self, Set.mem_Icc]
        exact ⟨by linarith [min_le_left ((y j - (-M)) / 2) (ε / c)], by linarith [(hy_ioo j).2]⟩
      · simp only [y', Function.update_of_ne hji]; exact ⟨(hy_ioo j).1.le, (hy_ioo j).2.le⟩
    have hq : (c / 2) * (∑ j : s, (v j - y' j) ^ 2) - (c / 2) * (∑ j : s, (v j - y j) ^ 2) =
        t * (c * (v i - y i) + (c / 2) * t) := by
      rw [← mul_sub, quad_update_diff v y i (y i - t)]; ring
    have hdiv : 0 ≤ μ i + (c / 2) * t := (mul_nonneg_iff_of_pos_left ht_pos).1
      (by dsimp [μ]; linarith [hy_min y' hy'_mem, supAtt_update_sub_le hs y i ht_pos.le, hq])
    have ht2 : (c / 2) * t ≤ ε := (mul_le_mul_of_nonneg_right (by linarith) ht_pos.le).trans
      ((mul_le_mul_of_nonneg_left (min_le_right _ _) hc.le).trans_eq (mul_div_cancel₀ _ hc.ne'))
    linarith
  have hslack : ∀ i : s, y i < mk → μ i = 0 := fun i hi_lt ↦ by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (hnonneg i)
    let t : ℝ := min ((M - y i) / 2) (min ((mk - y i) / 2) (ε / c))
    have ht_pos : 0 < t := lt_min (half_pos (sub_pos.2 (hy_ioo i).2))
      (lt_min (half_pos (sub_pos.2 hi_lt)) (div_pos hε hc))
    let y' : s → ℝ := Function.update y i (y i + t)
    have hy'_mem : y' ∈ Set.pi univ (fun _ : s ↦ Set.Icc (-M) M) := fun j _ ↦ by
      by_cases hji : j = i
      · subst hji; simp only [y', Function.update_self, Set.mem_Icc]
        exact ⟨by linarith [(hy_ioo j).1],
          by linarith [min_le_left ((M - y j) / 2) (min ((mk - y j) / 2) (ε / c))]⟩
      · simp only [y', Function.update_of_ne hji]; exact ⟨(hy_ioo j).1.le, (hy_ioo j).2.le⟩
    have hsup_le : s.attach.sup' hs y' ≤ mk := supAtt_update_add_le_of_lt hs y i
      ((min_le_right _ _).trans ((min_le_left _ _).trans (half_le_self (sub_pos.2 hi_lt).le)))
    have hq : (c / 2) * (∑ j : s, (v j - y' j) ^ 2) - (c / 2) * (∑ j : s, (v j - y j) ^ 2) =
        -t * (c * (v i - y i) - (c / 2) * t) := by
      rw [← mul_sub, quad_update_diff v y i (y i + t)]; ring
    have hdiv : 0 ≤ (c / 2) * t - μ i := (mul_nonneg_iff_of_pos_left ht_pos).1
      (by dsimp [μ]; linarith [hy_min y' hy'_mem, hsup_le, hq])
    have ht2 : (c / 2) * t ≤ ε := (mul_le_mul_of_nonneg_right (by linarith) ht_pos.le).trans
      ((mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _)) hc.le).trans_eq
        (mul_div_cancel₀ _ hc.ne'))
    linarith
  have hsum : (∑ i : s, μ i) = 1 := by
    let margin : ℝ := s.attach.inf' hs fun i ↦ min (M - y i) (y i - (-M))
    have hmargin_pos : 0 < margin := (Finset.lt_inf'_iff hs).2 fun i _ ↦
      lt_min (sub_pos.2 (hy_ioo i).2) (sub_pos.2 (hy_ioo i).1)
    have hshift : ∀ t : ℝ, |t| ≤ margin / 2 →
        0 ≤ t * (1 - ∑ i : s, μ i) + (c / 2) * (s.card : ℝ) * t ^ 2 := fun t ht ↦ by
      let y' : s → ℝ := fun j ↦ y j + t
      have hy'_mem : y' ∈ Set.pi univ (fun _ : s ↦ Set.Icc (-M) M) := fun j _ ↦ by
        have hm1 : margin ≤ min (M - y j) (y j - (-M)) := Finset.inf'_le _ (Finset.mem_attach s j)
        rw [abs_le] at ht
        exact ⟨by linarith [hm1.trans (min_le_right _ _), half_le_self hmargin_pos.le],
          by linarith [hm1.trans (min_le_left _ _), half_le_self hmargin_pos.le]⟩
      have hquad_diff : (c / 2) * (∑ j : s, (v j - y' j) ^ 2) -
          (c / 2) * (∑ j : s, (v j - y j) ^ 2) =
          -t * (∑ j : s, μ j) + (c / 2) * (s.card : ℝ) * t ^ 2 := by
        rw [← mul_sub, ← Finset.sum_sub_distrib]
        have hs1 : ∑ j : s, ((v j - (y j + t)) ^ 2 - (v j - y j) ^ 2) =
            -2 * t * (∑ j : s, (v j - y j)) + (s.card : ℝ) * t ^ 2 := by
          simp_rw [show ∀ j : s, (v j - (y j + t)) ^ 2 - (v j - y j) ^ 2 =
            -2 * t * (v j - y j) + t ^ 2 by intro j; ring]
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            Fintype.card_coe, nsmul_eq_mul]
        rw [hs1, ← Finset.mul_sum]; ring
      have hmin_t := hy_min y' hy'_mem; rw [supAtt_add_const hs y t] at hmin_t; linarith
    let C : ℝ := (c / 2) * (s.card : ℝ) + 1
    have hsign : ∀ sgn : ℝ, sgn ^ 2 = 1 → 0 ≤ sgn * (1 - ∑ i : s, μ i) := fun sgn hsgn ↦ by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      let t : ℝ := min (margin / 2) (ε / C)
      have ht_pos : 0 < t := lt_min (half_pos hmargin_pos) (div_pos hε (by positivity))
      have habs_st : |sgn * t| ≤ margin / 2 := by
        rw [abs_mul, abs_of_pos ht_pos,
          show |sgn| = 1 by nlinarith [sq_abs sgn, abs_nonneg sgn], one_mul]
        exact min_le_left _ _
      have hs0 := hshift (sgn * t) habs_st
      rw [show (sgn * t) ^ 2 = t ^ 2 by rw [mul_pow, hsgn, one_mul]] at hs0
      have hs1 : 0 ≤ t * (sgn * (1 - ∑ i : s, μ i) + (c / 2) * (s.card : ℝ) * t) := by
        linarith [show sgn * t * (1 - ∑ i : s, μ i) + (c / 2) * (s.card : ℝ) * t ^ 2 =
          t * (sgn * (1 - ∑ i : s, μ i) + (c / 2) * (s.card : ℝ) * t) by ring]
      have h1 := (mul_nonneg_iff_of_pos_left ht_pos).1 hs1
      have h2 : (c / 2) * (s.card : ℝ) * t ≤ ε :=
        (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) ht_pos.le).trans
          ((mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans_eq
            (mul_div_cancel₀ _ (by positivity)))
      linarith
    have hge1 : 0 ≤ 1 - ∑ i : s, μ i := by simpa using hsign 1 (by norm_num)
    have hle1 : 1 - ∑ i : s, μ i ≤ 0 := by have h := hsign (-1) (by norm_num); linarith
    linarith
  exact ⟨hnonneg, hsum, hslack⟩

private lemma continuousOn_of_lipschitzBound {H : Type*} [NormedAddCommGroup H] {f : H → ℝ}
    {S : Set H} {K : ℝ} (hK : 0 ≤ K)
    (hLip : ∀ x ∈ S, ∀ y ∈ S, |f x - f y| ≤ K * ‖x - y‖) : ContinuousOn f S :=
  Metric.continuousOn_iff.2 fun x hx ε hε ↦ ⟨ε / (K + 1), div_pos hε (by positivity),
    fun y hy hxy ↦ (Real.dist_eq _ _).trans_lt ((hLip y hy x hx).trans_lt
      (((dist_eq_norm y x) ▸ mul_lt_mul'' (lt_add_one K) hxy (by positivity)
        (by positivity)).trans_eq (mul_div_cancel₀ ε (by positivity))))⟩

private lemma finsetSup'_approx_step {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {φ : ι → H → ℝ}
    {xBar un dn : H} {K R tol : ℝ} (hK : 0 ≤ K) (hR : 0 < R) (htol : 0 < tol)
    (hLip : ∀ l ∈ s, ∀ x ∈ Metric.ball xBar R, ∀ y ∈ Metric.ball xBar R,
      |φ l x - φ l y| ≤ K * ‖x - y‖)
    (hun_b : un ∈ Metric.ball xBar (R / 2))
    (hdn : dn ∈ innerFrechetSubdiff (fun x ↦ ((s.sup' hs fun l ↦ φ l x : ℝ) : EReal)) un) :
    ∃ (a : H) (μ : s → ℝ) (w : H),
      dist a un < tol ∧ (∀ i : s, 0 ≤ μ i) ∧ (∑ i : s, μ i) = 1 ∧
      (∀ i : s, μ i * (s.sup' hs (fun k ↦ φ k a) - φ i.val a) ≤ tol) ∧
      w ∈ innerFrechetSubdiff (fun x ↦ ((∑ i : s, μ i * φ i.val x : ℝ) : EReal)) a ∧
      dist w dn < tol := by
  let Φ : H → ℝ := fun x ↦ s.sup' hs (fun l ↦ φ l x); have hs_att : s.attach.Nonempty := hs.attach
  obtain ⟨U, h, hU, hc1, hx_eq, hgrad_h, hle⟩ :=
    (mem_innerFrechetSubdiff_iff_exists_contDiff (f := fun x ↦ (Φ x : EReal))
      (EReal.coe_ne_bot _) (EReal.coe_ne_top _)).1 hdn
  rw [EReal.toReal_coe] at hx_eq
  have hgrad_cont : Continuous (gradient h) :=
    (InnerProductSpace.toDual ℝ H).symm.continuous.comp (hc1.continuous_fderiv one_ne_zero)
  have hgrad_un : gradient h un = dn := hgrad_h.gradient
  obtain ⟨r₀, hr₀, hr₀U⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem hU
    ((hgrad_cont.tendsto un).eventually (Metric.ball_mem_nhds (gradient h un) (half_pos htol))))
  let δ : ℝ := min (R / 2) (min (r₀ / 2) (tol / 2))
  have hδ : 0 < δ := lt_min (half_pos hR) (lt_min (half_pos hr₀) (half_pos htol))
  have hcb_sub : Metric.closedBall un δ ⊆ Metric.ball xBar R := fun z hz ↦ Metric.mem_ball.2 <| by
    linarith [dist_triangle z un xBar, Metric.mem_ball.1 hun_b,
      (Metric.mem_closedBall.1 hz).trans (min_le_left _ _)]
  have hcb_r₀ : Metric.closedBall un δ ⊆ Metric.ball un r₀ := fun z hz ↦ Metric.mem_ball.2 <|
    (Metric.mem_closedBall.1 hz).trans_lt
      ((min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hr₀)))
  let M : ℝ := (s.attach.sup' hs_att fun i ↦ |φ i.val un|) + K * δ + 1
  have hM_pos : 0 < M := by
    have h0 : 0 ≤ s.attach.sup' hs_att fun i ↦ |φ i.val un| :=
      (abs_nonneg _).trans (Finset.le_sup' (fun i : s ↦ |φ i.val un|) hs_att.choose_spec)
    positivity
  have hφ_bd : ∀ i : s, ∀ x ∈ Metric.closedBall un δ, |φ i.val x| ≤ M - 1 := fun i x hx ↦ by
    have h1 := hLip i.val i.property x (hcb_sub hx) un
      (hcb_sub (Metric.mem_closedBall_self hδ.le))
    have h2 : |φ i.val un| ≤ s.attach.sup' hs_att fun j ↦ |φ j.val un| :=
      Finset.le_sup' (fun j : s ↦ |φ j.val un|) (Finset.mem_attach s i)
    have h3 : ‖x - un‖ ≤ δ := by simpa [dist_eq_norm] using Metric.mem_closedBall.1 hx
    linarith [show |φ i.val x| ≤ |φ i.val x - φ i.val un| + |φ i.val un| by
      simpa using abs_add_le (φ i.val x - φ i.val un) (φ i.val un),
      mul_le_mul_of_nonneg_left h3 hK, show K * δ + (s.attach.sup' hs_att fun j ↦ |φ j.val un|) =
        M - 1 by dsimp [M]; ring]
  let Ybox : Set (s → ℝ) := Set.pi univ fun _ ↦ Set.Icc (-M) M
  let S : Set (H × (s → ℝ)) := Metric.closedBall un δ ×ˢ Ybox
  let Ψ : ℕ → H × (s → ℝ) → ℝ := fun k p ↦ (s.attach.sup' hs_att p.2) - h p.1 +
    (((k : ℝ) + 1) / 2) * (∑ i : s, (φ i.val p.1 - p.2 i) ^ 2) + (1 / 2 : ℝ) * ‖p.1 - un‖ ^ 2
  have hφ_cont (i : s) : ContinuousOn (fun q : H × (s → ℝ) ↦ φ i.val q.1) S :=
    (continuousOn_of_lipschitzBound hK fun x hx y hy ↦
      hLip i.val i.property x (hcb_sub hx) y (hcb_sub hy)).comp continuousOn_fst fun _ hq ↦ hq.1
  have hsum_cont : ContinuousOn (fun q : H × (s → ℝ) ↦ ∑ i : s, (φ i.val q.1 - q.2 i) ^ 2) S := by
    classical
    have hgen : ∀ t : Finset s,
        ContinuousOn (fun q : H × (s → ℝ) ↦ ∑ i ∈ t, (φ i.val q.1 - q.2 i) ^ 2) S := fun t ↦ by
      induction t using Finset.induction_on with
      | empty => simpa using continuousOn_const
      | @insert a t ha ih =>
        have hstep : ContinuousOn (fun q : H × (s → ℝ) ↦ (φ a.val q.1 - q.2 a) ^ 2) S :=
          ((hφ_cont a).sub ((continuous_apply a).comp continuous_snd).continuousOn).pow 2
        have hsum_ins : (fun q : H × (s → ℝ) ↦ ∑ i ∈ insert a t, (φ i.val q.1 - q.2 i) ^ 2) =
            fun q : H × (s → ℝ) ↦
              (φ a.val q.1 - q.2 a) ^ 2 + ∑ i ∈ t, (φ i.val q.1 - q.2 i) ^ 2 := by
          ext q; exact Finset.sum_insert ha
        rw [hsum_ins]; exact hstep.add ih
    exact hgen Finset.univ
  have hΨ_cont (k : ℕ) : ContinuousOn (Ψ k) S := by
    have hsup_c : Continuous (fun y : s → ℝ ↦ s.attach.sup' hs_att y) :=
      (Continuous.finset_sup' hs_att fun i _ ↦ continuous_apply i).congr fun y ↦
        Finset.sup'_apply hs_att (fun i (p : s → ℝ) ↦ p i) y
    have h1 : ContinuousOn (fun q : H × (s → ℝ) ↦ (s.attach.sup' hs_att q.2) - h q.1) S :=
      ((hsup_c.comp continuous_snd).sub (hc1.continuous.comp continuous_fst)).continuousOn
    have h2 : ContinuousOn (fun q : H × (s → ℝ) ↦ (1 / 2 : ℝ) * ‖q.1 - un‖ ^ 2) S :=
      (continuous_const.mul ((continuous_fst.sub continuous_const).norm.pow 2)).continuousOn
    exact (h1.add (continuousOn_const.mul hsum_cont)).add h2
  let p₀ : H × (s → ℝ) := (un, fun i : s ↦ φ i.val un)
  have hp₀_mem : p₀ ∈ S := ⟨Metric.mem_closedBall_self hδ.le, fun i _ ↦ by
    have hb := abs_le.1 (hφ_bd i un (Metric.mem_closedBall_self hδ.le))
    exact ⟨by linarith, by linarith⟩⟩
  choose p hpS hp_min using fun k : ℕ ↦
    ((isCompact_closedBall un δ).prod (isCompact_univ_pi fun _ ↦ isCompact_Icc)).exists_isMinOn
      ⟨p₀, hp₀_mem⟩ (hΨ_cont k)
  have hΦ_att : ∀ x : H, Φ x = s.attach.sup' hs_att (fun i : s ↦ φ i.val x) := fun x ↦
    le_antisymm (Finset.sup'_le hs _ fun l hl ↦
        Finset.le_sup' (fun i : s ↦ φ i.val x) (Finset.mem_attach s ⟨l, hl⟩))
      (Finset.sup'_le hs_att _ fun i _ ↦ Finset.le_sup' (fun l ↦ φ l x) i.property)
  have hdiff_bd (k : ℕ) : (1 / 2 : ℝ) * ‖(p k).1 - un‖ ^ 2 +
      (((k : ℝ) + 1) / 2) * (∑ i : s, (φ i.val (p k).1 - (p k).2 i) ^ 2) ≤
      ∑ i : s, |φ i.val (p k).1 - (p k).2 i| := by
    have h0 := isMinOn_iff.1 (hp_min k) p₀ hp₀_mem
    have hΨ₀ : Ψ k p₀ = 0 := by dsimp [Ψ, p₀]; rw [← hΦ_att un, hx_eq, sub_self, zero_add]; simp
    rw [hΨ₀] at h0
    have h1 : h (p k).1 ≤ Φ (p k).1 := EReal.coe_le_coe_iff.1 (hle _ (hr₀U (hcb_r₀ (hpS k).1)).1)
    have h2 : Φ (p k).1 - s.attach.sup' hs_att (p k).2 ≤
        ∑ i : s, |φ i.val (p k).1 - (p k).2 i| := by
      rw [hΦ_att (p k).1, sub_le_iff_le_add]; refine Finset.sup'_le hs_att _ fun i _ ↦ ?_
      have hi1 := (le_abs_self (φ i.val (p k).1 - (p k).2 i)).trans (Finset.single_le_sum
        (f := fun j : s ↦ |φ j.val (p k).1 - (p k).2 j|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i))
      linarith [Finset.le_sup' (p k).2 (Finset.mem_attach s i)]
    change (s.attach.sup' hs_att (p k).2) - h (p k).1 +
      (((k : ℝ) + 1) / 2) * (∑ i : s, (φ i.val (p k).1 - (p k).2 i) ^ 2) +
      (1 / 2 : ℝ) * ‖(p k).1 - un‖ ^ 2 ≤ 0 at h0
    linarith
  have hcard_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.2 hs.card_pos
  have hsqrt_le (k : ℕ) : ((k : ℝ) + 1) * Real.sqrt (∑ i : s, (φ i.val (p k).1 - (p k).2 i) ^ 2) ≤
      2 * Real.sqrt (s.card : ℝ) := by
    have hcs_sqrt : ∑ i : s, |φ i.val (p k).1 - (p k).2 i| ≤
        Real.sqrt (s.card : ℝ) * Real.sqrt (∑ i : s, (φ i.val (p k).1 - (p k).2 i) ^ 2) := by
      simpa [Finset.sum_const, Fintype.card_coe, mul_comm] using Real.sum_mul_le_sqrt_mul_sqrt
        (Finset.univ : Finset s) (fun i : s ↦ |φ i.val (p k).1 - (p k).2 i|) (fun _ : s ↦ (1 : ℝ))
    have hnonneg : 0 ≤ (1 / 2 : ℝ) * ‖(p k).1 - un‖ ^ 2 := by positivity
    set S_k := ∑ i : s, (φ i.val (p k).1 - (p k).2 i) ^ 2
    have hS_nonneg : 0 ≤ S_k := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    rcases eq_or_lt_of_le hS_nonneg with h0 | hpos
    · rw [← h0, Real.sqrt_zero, mul_zero]; positivity
    · have h1 : ((((k : ℝ) + 1) / 2) * Real.sqrt S_k) * Real.sqrt S_k ≤
          Real.sqrt (s.card : ℝ) * Real.sqrt S_k := by
        rw [mul_assoc, Real.mul_self_sqrt hS_nonneg]; linarith [hdiff_bd k]
      have h2 := le_of_mul_le_mul_right h1 (Real.sqrt_pos.2 hpos); linarith
  have hcomp_div (k : ℕ) (i : s) :
      |φ i.val (p k).1 - (p k).2 i| ≤ 2 * Real.sqrt (s.card : ℝ) * ((1 : ℝ) / ((k : ℝ) + 1)) := by
    rw [mul_one_div, le_div_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1), mul_comm]
    have hi : |φ i.val (p k).1 - (p k).2 i| ≤
        Real.sqrt (∑ j : s, (φ j.val (p k).1 - (p k).2 j) ^ 2) := by
      rw [← Real.sqrt_sq (abs_nonneg _), sq_abs]
      exact Real.sqrt_le_sqrt (Finset.single_le_sum
        (f := fun j : s ↦ (φ j.val (p k).1 - (p k).2 j) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))
    exact (mul_le_mul_of_nonneg_left hi (by positivity)).trans (hsqrt_le k)
  have hxu_sq (k : ℕ) : (1 / 2 : ℝ) * ‖(p k).1 - un‖ ^ 2 ≤
      2 * (s.card : ℝ) * Real.sqrt (s.card : ℝ) * ((1 : ℝ) / ((k : ℝ) + 1)) := by
    have hsum_le : ∑ i : s, |φ i.val (p k).1 - (p k).2 i| ≤
        2 * (s.card : ℝ) * Real.sqrt (s.card : ℝ) * ((1 : ℝ) / ((k : ℝ) + 1)) :=
      (Finset.sum_le_sum fun i _ ↦ hcomp_div k i).trans_eq (by simp [Finset.sum_const]; ring)
    have hnonneg2 : 0 ≤ (((k : ℝ) + 1) / 2) * (∑ i : s, (φ i.val (p k).1 - (p k).2 i) ^ 2) := by
      positivity
    linarith [hdiff_bd k]
  let Bconst : ℝ := 4 * Real.sqrt (s.card : ℝ) +
    2 * (s.card : ℝ) * Real.sqrt (s.card : ℝ) + 4 * (s.card : ℝ) + 1
  have hB_pos : 0 < Bconst := by positivity
  have hlim_x : Tendsto (fun k : ℕ ↦ ‖(p k).1 - un‖) atTop (𝓝 0) := by
    have hsq_lim : Tendsto (fun k : ℕ ↦ ‖(p k).1 - un‖ ^ 2) atTop (𝓝 0) := squeeze_zero
      (g := fun k : ℕ ↦ 4 * (s.card : ℝ) * Real.sqrt (s.card : ℝ) * ((1 : ℝ) / ((k : ℝ) + 1)))
      (fun _ ↦ sq_nonneg _) (fun k ↦ by have h := hxu_sq k; linarith)
      (by simpa [mul_zero] using
        tendsto_inv_nat.const_mul (4 * (s.card : ℝ) * Real.sqrt (s.card : ℝ)))
    simpa [Real.sqrt_sq (norm_nonneg _)] using hsq_lim.sqrt
  let η_tol : ℝ := min (δ / 2) (min (1 / 2) tol)
  have hη_tol : 0 < η_tol := lt_min (half_pos hδ) (lt_min (by positivity) htol)
  obtain ⟨k, hk_x, hk_err⟩ := ((hlim_x.eventually (Iio_mem_nhds hη_tol)).and
    ((by simpa using tendsto_inv_nat.const_mul Bconst :
      Tendsto (fun k : ℕ ↦ Bconst * ((1 : ℝ) / ((k : ℝ) + 1))) atTop (𝓝 0)).eventually
      (Iio_mem_nhds hη_tol))).exists
  let a := (p k).1; let yk := (p k).2
  have ha_lt : ‖a - un‖ < δ := hk_x.trans_le ((min_le_left _ _).trans (half_le_self hδ.le))
  have ha_ball : a ∈ Metric.ball un δ := Metric.mem_ball.2 (by rwa [dist_eq_norm])
  have hyk_ioo : ∀ i : s, yk i ∈ Set.Ioo (-M) M := fun i ↦ by
    have h2 : |φ i.val a - yk i| < 1 / 2 := (hcomp_div k i).trans_lt (lt_of_le_of_lt (by
      dsimp [Bconst]
      have hnn : 0 ≤ (2 * Real.sqrt (s.card : ℝ) + 2 * (s.card : ℝ) * Real.sqrt (s.card : ℝ) +
          4 * (s.card : ℝ) + 1) * ((1 : ℝ) / ((k : ℝ) + 1)) := by positivity
      linarith) (hk_err.trans_le ((min_le_right _ _).trans (min_le_left _ _))))
    have h3 := abs_le.1 (hφ_bd i a (hpS k).1); rw [abs_lt] at h2; exact ⟨by linarith, by linarith⟩
  let mk : ℝ := s.attach.sup' hs_att yk
  let μk : s → ℝ := fun i ↦ ((k : ℝ) + 1) * (φ i.val a - yk i)
  obtain ⟨hμk_nonneg, hμk_sum, hμk_slack⟩ :=
    finsetSup'_quad_penalized_multipliers (v := fun i : s ↦ φ i.val a) hs_att
      (by positivity : (0 : ℝ) < (k : ℝ) + 1) hyk_ioo fun y' hy' ↦ by
        have hmin := isMinOn_iff.1 (hp_min k) (a, y') ⟨(hpS k).1, hy'⟩
        change (s.attach.sup' hs_att yk) - h a +
          (((k : ℝ) + 1) / 2) * (∑ i : s, (φ i.val a - yk i) ^ 2) + (1 / 2 : ℝ) * ‖a - un‖ ^ 2 ≤
          (s.attach.sup' hs_att y') - h a +
          (((k : ℝ) + 1) / 2) * (∑ i : s, (φ i.val a - y' i) ^ 2) +
          (1 / 2 : ℝ) * ‖a - un‖ ^ 2 at hmin
        linarith
  have hμk_slack' : ∀ i : s, μk i * (Φ a - φ i.val a) ≤ tol := fun i ↦ by
    have hcomp_prod : μk i * (mk - yk i) = 0 := by
      rcases eq_or_lt_of_le (Finset.le_sup' yk (Finset.mem_attach s i)) with heq | hlt
      · rw [heq, sub_self, mul_zero]
      · dsimp [μk]; rw [hμk_slack i hlt, zero_mul]
    have hcard_ge1 : (1 : ℝ) ≤ (s.card : ℝ) := Nat.one_le_cast.2 hs.card_pos
    have hsr_le : Real.sqrt (s.card : ℝ) ≤ (s.card : ℝ) :=
      Real.sqrt_le_iff.2 ⟨hcard_pos.le, by nlinarith⟩
    have habs_k (j : s) : |φ j.val a - yk j| ≤ 2 * (s.card : ℝ) * ((1 : ℝ) / ((k : ℝ) + 1)) :=
      (hcomp_div k j).trans (by nlinarith [inv_nat_pos k])
    have hΦ_mk : Φ a - mk ≤ 2 * (s.card : ℝ) * ((1 : ℝ) / ((k : ℝ) + 1)) := by
      rw [hΦ_att a, sub_le_iff_le_add]; refine Finset.sup'_le hs_att _ fun j _ ↦ ?_
      linarith [(le_abs_self _).trans (habs_k j), Finset.le_sup' yk (Finset.mem_attach s j)]
    have hy_φ : yk i - φ i.val a ≤ 2 * (s.card : ℝ) * ((1 : ℝ) / ((k : ℝ) + 1)) := by
      rw [← neg_sub]; exact (neg_le_abs _).trans (habs_k i)
    have hμ_le1 : μk i ≤ 1 := by
      rw [← hμk_sum]; exact Finset.single_le_sum (fun j _ ↦ hμk_nonneg j) (Finset.mem_univ i)
    have hnn : 0 ≤ 4 * Real.sqrt (s.card : ℝ) +
        2 * (s.card : ℝ) * Real.sqrt (s.card : ℝ) + 1 := by positivity
    calc μk i * (Φ a - φ i.val a)
        = μk i * ((Φ a - mk) + (mk - yk i) + (yk i - φ i.val a)) := by ring
      _ = μk i * (Φ a - mk) + μk i * (yk i - φ i.val a) := by linear_combination hcomp_prod
      _ ≤ 4 * (s.card : ℝ) * ((1 : ℝ) / ((k : ℝ) + 1)) := by
          linarith [mul_le_mul_of_nonneg_left hΦ_mk (hμk_nonneg i),
            mul_le_mul_of_nonneg_left hy_φ (hμk_nonneg i),
            mul_le_mul_of_nonneg_right hμ_le1
              (by positivity : (0 : ℝ) ≤ 2 * (s.card : ℝ) * ((1 : ℝ) / ((k : ℝ) + 1)))]
      _ ≤ Bconst * ((1 : ℝ) / ((k : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right (by dsimp [Bconst]; linarith) (inv_nat_pos k).le
      _ ≤ tol := hk_err.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  let w : H := gradient h a - (a - un)
  have hw_mem : w ∈ innerFrechetSubdiff (fun x ↦ ((∑ i : s, μk i * φ i.val x : ℝ) : EReal)) a := by
    rw [mem_innerFrechetSubdiff_iff_exists_pos]
    refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun ε hε ↦ ?_⟩
    let c₀ : ℝ := (((k : ℝ) + 1) / 2) * (s.card : ℝ) * K ^ 2
    have hdh := (hasGradientAt_iff_hasFDerivAt.1
      (hc1.differentiable one_ne_zero a).hasGradientAt).congr_fderiv
      (ContinuousLinearMap.ext fun _ ↦ rfl)
    have hdq : HasFDerivAt (fun x : H ↦ (1 / 2 : ℝ) * ‖x - un‖ ^ 2) (innerSL ℝ (a - un)) a :=
      (((hasStrictFDerivAt_norm_sq (a - un)).hasFDerivAt.comp a
        ((hasFDerivAt_id a).sub_const un)).const_mul (1 / 2)).congr_fderiv
        (ContinuousLinearMap.ext fun _ ↦ by simp)
    have hdψ : HasFDerivAt (fun x : H ↦ -h x + (1 / 2 : ℝ) * ‖x - un‖ ^ 2) (innerSL ℝ (-w)) a :=
      (hdh.neg.add hdq).congr_fderiv (ContinuousLinearMap.ext fun _ ↦ by simp [w]; ring)
    obtain ⟨r₁, hr₁, hψ_b⟩ := Metric.mem_nhds_iff.1
      (Filter.inter_mem (Metric.isOpen_ball.mem_nhds ha_ball) (hdψ.isLittleO.bound (half_pos hε)))
    refine ⟨min r₁ ((ε / 2) / (c₀ + 1)),
      lt_min hr₁ (div_pos (half_pos hε) (by positivity)), fun x hx ↦ ?_⟩
    rw [EReal.toReal_coe, EReal.coe_le_coe_iff]
    obtain ⟨hx_ball, hx_err⟩ := hψ_b (Metric.mem_ball.2
      (by rw [dist_eq_norm]; exact hx.trans_le (min_le_left _ _)))
    have hmin_x := isMinOn_iff.1 (hp_min k) (x, yk)
      ⟨Metric.ball_subset_closedBall hx_ball, (hpS k).2⟩
    have hquad_step : ∑ i : s, μk i * φ i.val a ≤ (∑ i : s, μk i * φ i.val x) -
        (((k : ℝ) + 1) / 2) * ((∑ i : s, (φ i.val x - yk i) ^ 2) -
          (∑ i : s, (φ i.val a - yk i) ^ 2)) + c₀ * ‖x - a‖ ^ 2 := by
      rw [← Finset.sum_sub_distrib]
      have hterm : ∀ i : s, μk i * φ i.val a ≤ μk i * φ i.val x -
          (((k : ℝ) + 1) / 2) * ((φ i.val x - yk i) ^ 2 - (φ i.val a - yk i) ^ 2) +
          (((k : ℝ) + 1) / 2) * K ^ 2 * ‖x - a‖ ^ 2 := fun i ↦ by
        have hlip_i := hLip i.val i.property x (hcb_sub (Metric.ball_subset_closedBall hx_ball))
          a (hcb_sub (hpS k).1)
        have hsq_i : (φ i.val x - φ i.val a) ^ 2 ≤ K ^ 2 * ‖x - a‖ ^ 2 := by
          rw [← sq_abs]
          exact (pow_le_pow_left₀ (abs_nonneg _) hlip_i 2).trans_eq (mul_pow K ‖x - a‖ 2)
        have hmul_sq :=
          mul_le_mul_of_nonneg_left hsq_i (by positivity : (0 : ℝ) ≤ ((k : ℝ) + 1) / 2)
        linarith [show (((k : ℝ) + 1) / 2) * ((φ i.val x - yk i) ^ 2 - (φ i.val a - yk i) ^ 2) =
          μk i * φ i.val x - μk i * φ i.val a +
            (((k : ℝ) + 1) / 2) * (φ i.val x - φ i.val a) ^ 2 by
          dsimp [μk]; ring]
      refine (Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq ?_
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]; dsimp [c₀]; ring
    have herr_real : (-h x + (1 / 2 : ℝ) * ‖x - un‖ ^ 2) - (-h a + (1 / 2 : ℝ) * ‖a - un‖ ^ 2) +
        (innerSL ℝ w) (x - a) ≤ (ε / 2) * ‖x - a‖ := by
      have h0 := ((le_abs_self _).trans_eq (Real.norm_eq_abs _).symm).trans hx_err
      rwa [map_neg, neg_apply, sub_neg_eq_add] at h0
    have hq_le : c₀ * ‖x - a‖ ^ 2 ≤ (ε / 2) * ‖x - a‖ := by
      have h1 : c₀ * ‖x - a‖ ≤ ε / 2 :=
        (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)).trans
          ((mul_le_mul_of_nonneg_left
            (hx.trans_le (min_le_right _ _)).le (by positivity)).trans_eq
            (mul_div_cancel₀ _ (by positivity)))
      rw [sq, ← mul_assoc]; exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    change (s.attach.sup' hs_att yk) - h a +
      (((k : ℝ) + 1) / 2) * (∑ i : s, (φ i.val a - yk i) ^ 2) + (1 / 2 : ℝ) * ‖a - un‖ ^ 2 ≤
      (s.attach.sup' hs_att yk) - h x +
      (((k : ℝ) + 1) / 2) * (∑ i : s, (φ i.val x - yk i) ^ 2) + (1 / 2 : ℝ) * ‖x - un‖ ^ 2 at hmin_x
    rw [← innerSL_apply_apply]; linarith [hquad_step, hmin_x, herr_real, hq_le, add_halves ε]
  have hw_dist : dist w dn < tol := by
    have hgd : dist (gradient h a) (gradient h un) < tol / 2 :=
      Metric.mem_ball.1 (hr₀U (hcb_r₀ (Metric.ball_subset_closedBall ha_ball))).2
    rw [hgrad_un, dist_eq_norm] at hgd
    rw [dist_eq_norm, show w - dn = (gradient h a - dn) - (a - un) by dsimp [w]; abel]
    linarith [norm_sub_le (gradient h a - dn) (a - un), add_halves tol,
      show ‖a - un‖ < tol / 2 from ha_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _))]
  have ha_dist : dist a un < tol := (dist_eq_norm a un).symm ▸ ha_lt.trans_le
    ((min_le_right _ _).trans ((min_le_right _ _).trans (half_le_self htol.le)))
  exact ⟨a, μk, w, ha_dist, hμk_nonneg, hμk_sum, hμk_slack', hw_mem, hw_dist⟩

end VariationalAnalysis

public section

namespace VariationalAnalysis

/-! ### Part 1: Upper Mordukhovich Subdifferential and Basic Calculus -/

section BasicCalculus

variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]

/-- Upper Mordukhovich subdifferential `-mordukhovichSubdiffReal (-f) xBar` of `f : X → ℝ` at
`xBar : X`. -/
@[expose]
def upperMordukhovichSubdiffReal (f : X → ℝ) (xBar : X) : Set (StrongDual ℝ X) :=
  -mordukhovichSubdiffReal (-f) xBar

/-- Definitional unfolding of `VariationalAnalysis.upperMordukhovichSubdiffReal`. -/
theorem upperMordukhovichSubdiffReal_def (f : X → ℝ) (xBar : X) :
    upperMordukhovichSubdiffReal f xBar = -mordukhovichSubdiffReal (-f) xBar := rfl

/-- Membership characterization for `VariationalAnalysis.upperMordukhovichSubdiffReal`. -/
@[simp, grind =]
theorem mem_upperMordukhovichSubdiffReal_iff {f : X → ℝ} {xBar : X} {ξ : StrongDual ℝ X} :
    ξ ∈ upperMordukhovichSubdiffReal f xBar ↔ -ξ ∈ mordukhovichSubdiffReal (-f) xBar := Iff.rfl
/-- Equivalence between `-ξ ∈ mordukhovichSubdiffReal (-f) xBar` and
`ξ ∈ upperMordukhovichSubdiffReal f xBar`. -/
theorem neg_mem_mordukhovichSubdiffReal_neg_iff {f : X → ℝ} {xBar : X} {ξ : StrongDual ℝ X} :
    -ξ ∈ mordukhovichSubdiffReal (-f) xBar ↔ ξ ∈ upperMordukhovichSubdiffReal f xBar := Iff.rfl
/-- Upper Mordukhovich subdifferential of `-f`. -/
@[simp]
theorem upperMordukhovichSubdiffReal_neg (f : X → ℝ) (xBar : X) :
    upperMordukhovichSubdiffReal (-f) xBar = -mordukhovichSubdiffReal f xBar := by
  simp [upperMordukhovichSubdiffReal]
/-- Positive scalar multiplication rule for `mordukhovichSubdiffReal`. -/
theorem mordukhovichSubdiffReal_smul_of_pos {f : X → ℝ} {xBar : X} {c : ℝ} (hc : 0 < c) :
    mordukhovichSubdiffReal (c • f) xBar = c • mordukhovichSubdiffReal f xBar := by
  have hsub : ∀ {g : X → ℝ} {a : ℝ}, 0 < a →
      a • mordukhovichSubdiffReal g xBar ⊆ mordukhovichSubdiffReal (a • g) xBar := by
    rintro g a ha _ ⟨ξ, hξ, rfl⟩
    rcases mem_mordukhovichSubdiffReal_iff.1 hξ with ⟨u, ε, η, hε0, hε, hu, hgu, hmem, hweak⟩
    refine mem_mordukhovichSubdiffReal_iff.2 ⟨u, fun n ↦ a * ε n, fun n ↦ a • η n,
      fun n ↦ mul_nonneg ha.le (hε0 n), by simpa using hε.const_mul a, hu,
      by simpa [Pi.smul_apply, smul_eq_mul] using hgu.const_mul a,
      fun n ↦ smul_mem_analyticEpsSubdiff_coe ha.le (hmem n),
      by simpa only [← map_smul] using hweak.const_smul a⟩
  refine Subset.antisymm (fun ζ hζ ↦ ?_) (hsub hc)
  have hmem : c⁻¹ • ζ ∈ mordukhovichSubdiffReal (c⁻¹ • (c • f)) xBar :=
    hsub (inv_pos.2 hc) ⟨ζ, hζ, rfl⟩
  rw [inv_smul_smul₀ hc.ne'] at hmem; exact ⟨c⁻¹ • ζ, hmem, smul_inv_smul₀ hc.ne' ζ⟩
/-- Negative scalar multiplication rule for `mordukhovichSubdiffReal` via
`upperMordukhovichSubdiffReal`. -/
theorem mordukhovichSubdiffReal_smul_of_neg {f : X → ℝ} {xBar : X} {c : ℝ} (hc : c < 0) :
    mordukhovichSubdiffReal (c • f) xBar = c • upperMordukhovichSubdiffReal f xBar := by
  have hfun : c • f = (-c) • (-f) := by ext x; simp
  rw [hfun, mordukhovichSubdiffReal_smul_of_pos (neg_pos.2 hc), upperMordukhovichSubdiffReal_def]
  ext ξ; simp only [Set.mem_smul_set, Set.mem_neg, neg_smul]
  exact ⟨fun ⟨ζ, hζ, h⟩ ↦ ⟨-ζ, by simpa using hζ, by simpa using h⟩,
    fun ⟨ζ, hζ, h⟩ ↦ ⟨-ζ, hζ, by simpa using h⟩⟩
/-- Fermat necessary optimality rule: `0 ∈ mordukhovichSubdiffReal f xBar` at any local
minimum. -/
theorem zero_mem_mordukhovichSubdiffReal_of_isLocalMin {f : X → ℝ} {xBar : X}
    (hmin : IsLocalMin f xBar) : (0 : StrongDual ℝ X) ∈ mordukhovichSubdiffReal f xBar :=
  limitingSubdiff_subset_mordukhovichSubdiff (fun x ↦ (f x : EReal)) xBar
    (zero_mem_limitingSubdiff_of_isLocalMin (EReal.coe_ne_bot _) (EReal.coe_ne_top _)
      (hmin.mono fun _ hy ↦ EReal.coe_le_coe_iff.2 hy))
end BasicCalculus
section NormedBasicCalculus
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
/-- The Mordukhovich subdifferential of a constant real function is `{0}`. -/
theorem mordukhovichSubdiffReal_const (c : ℝ) (xBar : X) :
    mordukhovichSubdiffReal (fun _ : X ↦ c) xBar = {0} := by
  refine Subset.antisymm (fun ξ hξ ↦ ?_)
    (singleton_subset_iff.2 (hasFDerivAt_const c xBar).mem_mordukhovichSubdiffReal)
  rcases mem_mordukhovichSubdiffReal_iff.1 hξ with ⟨u, ε, η, _, hε, _, _, hmem, hweak⟩
  have hle_eps : ∀ n (v : X), η n v ≤ ε n * ‖v‖ := fun n v ↦ by
    by_cases hv : v = 0
    · simp [hv]
    · have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv
      refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1
        ((mem_analyticEpsSubdiff_coe_iff.1 (hmem n)).2 (δ / ‖v‖) (div_pos hδ hv_pos))
      let t : ℝ := r / (2 * ‖v‖); have ht_pos : 0 < t := div_pos hr (by positivity)
      have hy_ball : dist (u n + t • v) (u n) < r := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le,
          show t * ‖v‖ = r / 2 by dsimp [t]; field_simp]
        exact half_lt_self hr
      have hineq := hball hy_ball
      rw [add_sub_cancel_left, (η n).map_smul, smul_eq_mul, norm_smul,
        Real.norm_of_nonneg ht_pos.le] at hineq
      have h1 := (mul_le_mul_iff_right₀ ht_pos).1
        (by linarith : t * η n v ≤ t * ((ε n + δ / ‖v‖) * ‖v‖))
      linarith [show (ε n + δ / ‖v‖) * ‖v‖ = ε n * ‖v‖ + δ by field_simp]
  have hξ_le_zero : ∀ v : X, ξ v ≤ 0 := fun v ↦ le_of_tendsto_of_tendsto
    (((WeakDual.continuous_eval continuous_id v).tendsto (WeakDual.toStrongDual.symm ξ)).comp
      hweak) (by simpa using hε.mul_const ‖v‖) (Eventually.of_forall fun n ↦ hle_eps n v)
  rw [mem_singleton_iff]; ext v
  have hneg := hξ_le_zero (-v); rw [ξ.map_neg] at hneg
  simp only [zero_apply]; linarith [hξ_le_zero v]

/-- The Mordukhovich subdifferential of the zero function is `{0}`. -/
theorem mordukhovichSubdiffReal_zero (xBar : X) :
    mordukhovichSubdiffReal (0 : X → ℝ) xBar = {0} :=
  mordukhovichSubdiffReal_const 0 xBar

/-- Nonnegative scalar multiplication rule for `mordukhovichSubdiffReal` when
`(mordukhovichSubdiffReal f xBar).Nonempty`. -/
theorem mordukhovichSubdiffReal_smul_of_nonneg {f : X → ℝ} {xBar : X}
    (hf : (mordukhovichSubdiffReal f xBar).Nonempty) {c : ℝ} (hc : 0 ≤ c) :
    mordukhovichSubdiffReal (c • f) xBar = c • mordukhovichSubdiffReal f xBar := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · rw [zero_smul, mordukhovichSubdiffReal_zero, zero_smul_set hf]; rfl
  · exact mordukhovichSubdiffReal_smul_of_pos hc_pos

/-- Strict-Fréchet remainder invariance: if `f - g` has strict Fréchet derivative `0` at `xBar`,
then `mordukhovichSubdiffReal f xBar = mordukhovichSubdiffReal g xBar`. -/
theorem mordukhovichSubdiffReal_eq_of_hasStrictFDerivAt_sub {f g : X → ℝ} {xBar : X}
    (hr : HasStrictFDerivAt (fun x ↦ f x - g x) (0 : StrongDual ℝ X) xBar) :
    mordukhovichSubdiffReal f xBar = mordukhovichSubdiffReal g xBar := by
  suffices hsub : ∀ {a b : X → ℝ},
      HasStrictFDerivAt (fun x ↦ a x - b x) (0 : StrongDual ℝ X) xBar →
      mordukhovichSubdiffReal a xBar ⊆ mordukhovichSubdiffReal b xBar by
    have hr_rev : HasStrictFDerivAt (fun x ↦ g x - f x) (0 : StrongDual ℝ X) xBar := by
      simpa using
        hr.neg.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ neg_sub (f x) (g x))
    exact Subset.antisymm (hsub hr) (hsub hr_rev)
  intro a b hab ξ hξ
  rcases mem_mordukhovichSubdiffReal_iff.1 hξ with ⟨u, ε, η, hε0, hε, hu, hau, hmem, hweak⟩
  let d : X → ℝ := fun x ↦ a x - b x
  have hd_lip : ∀ m : ℕ, ∃ U ∈ 𝓝 xBar, IsOpen U ∧
      ∀ y ∈ U, ∀ z ∈ U, |d y - d z| ≤ ((1 : ℝ) / ((m : ℝ) + 1)) * ‖y - z‖ := fun m ↦ by
    rw [HasStrictFDerivAt, hasFDerivAtFilter_iff_isLittleO, Asymptotics.isLittleO_iff] at hab
    have h1 := hab (inv_nat_pos m); rw [nhds_prod_eq, Filter.eventually_prod_iff] at h1
    rcases h1 with ⟨p, hp, q, hq, hpq⟩
    obtain ⟨U, hU_sub, hU_open, hxU⟩ := mem_nhds_iff.1 (Filter.inter_mem hp hq)
    refine ⟨U, hU_open.mem_nhds hxU, hU_open, fun y hy z hz ↦ ?_⟩
    simpa [d, Real.norm_eq_abs] using hpq (hU_sub hy).1 (hU_sub hz).2
  choose U hU_nhds hU_open hU_lip using hd_lip
  choose N hN using fun m : ℕ ↦ eventually_atTop.1 (hu.eventually (hU_nhds m))
  let M : ℕ → ℕ := Nat.rec (N 0) fun m prev ↦ max (prev + 1) (N (m + 1))
  have hM_strict : StrictMono M := strictMono_nat_of_lt_succ fun _ ↦
    lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hM_ge : ∀ m, N m ≤ M m := fun m ↦ by
    cases m with | zero => exact le_rfl | succ _ => exact le_max_right _ _
  let idx : ℕ → ℕ := fun n ↦ sSup {m : ℕ | M m ≤ n + M 0}
  have hidx_mem : ∀ n, idx n ∈ {m : ℕ | M m ≤ n + M 0} := fun n ↦
    Nat.sSup_mem ⟨0, Nat.le_add_left _ _⟩ ⟨n + M 0, fun m hm ↦ (hM_strict.id_le m).trans hm⟩
  have hidx_tendsto : Tendsto idx atTop atTop := tendsto_atTop_atTop.2 fun k ↦ ⟨M k, fun n hn ↦
    le_csSup ⟨n + M 0, fun m hm ↦ (hM_strict.id_le m).trans hm⟩ (hn.trans (Nat.le_add_right _ _))⟩
  let u' : ℕ → X := fun n ↦ u (n + M 0)
  have hu'_lim : Tendsto u' atTop (𝓝 xBar) := hu.comp (tendsto_add_atTop_nat (M 0))
  have hbu : Tendsto (fun n ↦ b (u' n)) atTop (𝓝 (b xBar)) := by
    have hsub := (hau.comp (tendsto_add_atTop_nat (M 0))).sub
      (Filter.Tendsto.comp
        (hab.hasFDerivAt.continuousAt : Tendsto d (𝓝 xBar) (𝓝 (d xBar))) hu'_lim)
    rw [show a xBar - d xBar = b xBar by dsimp [d]; ring] at hsub
    exact hsub.congr fun n ↦ by dsimp [d, u']; ring
  have hε'_lim : Tendsto (fun n ↦ ε (n + M 0) + (1 : ℝ) / ((idx n : ℝ) + 1)) atTop (𝓝 0) := by
    simpa using (hε.comp (tendsto_add_atTop_nat (M 0))).add (tendsto_inv_nat.comp hidx_tendsto)
  refine mem_mordukhovichSubdiffReal_iff.2 ⟨u',
    fun n ↦ ε (n + M 0) + (1 : ℝ) / ((idx n : ℝ) + 1), fun n ↦ η (n + M 0),
    fun n ↦ add_nonneg (hε0 _) (inv_nat_pos (idx n)).le, hε'_lim,
    hu'_lim, hbu, fun n ↦ ?_, hweak.comp (tendsto_add_atTop_nat (M 0))⟩
  rw [mem_analyticEpsSubdiff_coe_iff]
  refine ⟨add_nonneg (hε0 _) (inv_nat_pos (idx n)).le, fun α hα ↦ ?_⟩
  have hu'_in : u' n ∈ U (idx n) := hN (idx n) (n + M 0) ((hM_ge (idx n)).trans (hidx_mem n))
  filter_upwards [(mem_analyticEpsSubdiff_coe_iff.1 (hmem (n + M 0))).2 α hα,
    (hU_open (idx n)).mem_nhds hu'_in] with y hy hyU
  have hdy : d y - d (u' n) ≤ ((1 : ℝ) / ((idx n : ℝ) + 1)) * ‖y - u' n‖ :=
    (le_abs_self _).trans (hU_lip (idx n) y hyU (u' n) hu'_in)
  dsimp [d, u'] at hdy hy ⊢
  linarith [show (ε (n + M 0) + 1 / ((idx n : ℝ) + 1) + α) * ‖y - u (n + M 0)‖ =
    (ε (n + M 0) + α) * ‖y - u (n + M 0)‖ +
      (1 / ((idx n : ℝ) + 1)) * ‖y - u (n + M 0)‖ by ring]

end NormedBasicCalculus

/-! ### Part 2: Finite-Dimensional Coincidence, Nonemptiness, and Calculus Rules -/

section FiniteDimCalculus

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- In a finite-dimensional real inner-product space, `mordukhovichSubdiffReal f xBar` coincides
with `limitingSubdiff (fun x ↦ (f x : EReal)) xBar` at every point where `f` is locally
Lipschitz. -/
theorem mordukhovichSubdiffReal_eq_limitingSubdiff_of_isLocallyLipschitzAt
    {f : H → ℝ} {xBar : H} (hf : IsLocallyLipschitzAt f xBar) :
    mordukhovichSubdiffReal f xBar = limitingSubdiff (fun x ↦ (f x : EReal)) xBar := by
  refine Subset.antisymm ?_
    (limitingSubdiff_subset_mordukhovichSubdiff (fun x ↦ (f x : EReal)) xBar)
  have hfc : ContinuousAt f xBar := IsLocallyLipschitzAt.continuousAt hf
  rcases hf with ⟨K, hK, U, hU, hLip⟩; obtain ⟨R, hR, hR_ball⟩ := Metric.mem_nhds_iff.1 hU
  intro ξ hξ
  rcases mem_mordukhovichSubdiffReal_iff.1 hξ with ⟨u, ε, η, hε0, hε, hu, _, hmem, hweak⟩
  have hη_norm : Tendsto η atTop (𝓝 ξ) := tendsto_of_weakDual_tendsto_finiteDim hweak
  have hstep (n : ℕ) : ∃ (k : ℕ) (v : H) (ζ : StrongDual ℝ H),
      n ≤ k ∧ dist v xBar < (1 : ℝ) / ((n : ℝ) + 1) ∧
      ζ ∈ frechetSubdiff (fun z ↦ (f z : EReal)) v ∧ dist ζ (η k) < (1 : ℝ) / ((n : ℝ) + 1) := by
    let αn : ℝ := (1 : ℝ) / ((4 : ℝ) * ((n : ℝ) + 1)); have hαn : 0 < αn := by positivity
    obtain ⟨k, ⟨huk, hεk⟩, hnk⟩ :=
      (((hu.eventually (Metric.ball_mem_nhds xBar (lt_min (half_pos hR) hαn))).and
        (hε.eventually (Iio_mem_nhds hαn))).and (eventually_ge_atTop n)).exists
    let μk : ℝ := ε k + αn
    obtain ⟨r₁, hr₁, hball₁⟩ :=
      Metric.eventually_nhds_iff.1 ((mem_analyticEpsSubdiff_coe_iff.1 (hmem k)).2 αn hαn)
    let r₀ : ℝ := min (R / 4) (min (r₁ / 2) αn)
    have hr₀ : 0 < r₀ := lt_min (by positivity) (lt_min (half_pos hr₁) hαn)
    have hcb_U : Metric.closedBall (u k) r₀ ⊆ U := fun z hz ↦ hR_ball <| Metric.mem_ball.2 <| by
      linarith [(Metric.mem_closedBall.1 hz).trans (min_le_left _ _),
        (Metric.mem_ball.1 huk).trans_le (min_le_left _ _), dist_triangle z (u k) xBar]
    have hcont : ContinuousOn f (Metric.closedBall (u k) r₀) :=
      continuousOn_of_lipschitzBound hK fun x hx y hy ↦ hLip x (hcb_U hx) y (hcb_U hy)
    have hineq : ∀ z ∈ Metric.closedBall (u k) r₀,
        f (u k) + η k (z - u k) - μk * ‖z - u k‖ ≤ f z := fun z hz ↦ hball₁ <| by
      have hz_le : ‖z - u k‖ ≤ r₀ := by simpa [dist_eq_norm] using Metric.mem_closedBall.1 hz
      rw [dist_eq_norm]
      exact hz_le.trans_lt
        ((min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hr₁)))
    obtain ⟨v, ζ, hv_lt, hv_mem, hζ_bd⟩ :=
      frechetSubdiff_of_eps_frechet hr₀ (add_pos_of_nonneg_of_pos (hε0 k) hαn) hcont hineq
    refine ⟨k, v, ζ, hnk, ?_, hv_mem, ?_⟩
    · have hv_r₀ : dist v (u k) < r₀ := by rwa [dist_eq_norm]
      calc dist v xBar ≤ dist v (u k) + dist (u k) xBar := dist_triangle v (u k) xBar
        _ < αn + αn := add_lt_add (hv_r₀.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
            ((Metric.mem_ball.1 huk).trans_le (min_le_right _ _))
        _ ≤ (1 : ℝ) / ((n : ℝ) + 1) := by
            dsimp [αn]; have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
            field_simp; norm_num
    · rw [dist_eq_norm]
      calc ‖ζ - η k‖ ≤ 2 * μk := hζ_bd
        _ = 2 * ε k + 2 * αn := by dsimp [μk]; ring
        _ < 2 * αn + 2 * αn := by linarith
        _ = (1 : ℝ) / ((n : ℝ) + 1) := by dsimp [αn]; field_simp; ring
  choose k v ζ hnk hv_x hv_mem hζ_η using hstep
  have hk_tendsto : Tendsto k atTop atTop :=
    tendsto_atTop_atTop.2 fun m ↦ ⟨m, fun n hn ↦ hn.trans (hnk n)⟩
  have hv_lim : Tendsto v atTop (𝓝 xBar) := tendsto_of_dist_lt_one_div hv_x tendsto_const_nhds
  have hfv_lim : Tendsto (fun n ↦ ((f (v n) : EReal)).toReal) atTop
      (𝓝 ((f xBar : EReal).toReal)) := by
    simp only [EReal.toReal_coe]
    exact Filter.Tendsto.comp (hfc : Tendsto f (𝓝 xBar) (𝓝 (f xBar))) hv_lim
  exact ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, v, ζ, hv_mem, hv_lim, hfv_lim,
    tendsto_of_dist_lt_one_div hζ_η (hη_norm.comp hk_tendsto)⟩

/-- Hilbert-space Riesz equivalence between `mordukhovichSubdiffReal f xBar` and
`innerLimitingSubdiff (fun x ↦ (f x : EReal)) xBar` at any locally Lipschitz point. -/
theorem mem_mordukhovichSubdiffReal_iff_innerLimitingSubdiff
    {f : H → ℝ} {xBar : H} (hf : IsLocallyLipschitzAt f xBar) {ξ : StrongDual ℝ H} :
    ξ ∈ mordukhovichSubdiffReal f xBar ↔
      (InnerProductSpace.toDual ℝ H).symm ξ ∈
        innerLimitingSubdiff (fun x ↦ (f x : EReal)) xBar := by
  rw [mordukhovichSubdiffReal_eq_limitingSubdiff_of_isLocallyLipschitzAt hf,
    mem_innerLimitingSubdiff_iff]
  have hdual : innerSL ℝ ((InnerProductSpace.toDual ℝ H).symm ξ) = ξ :=
    LinearIsometryEquiv.apply_symm_apply (InnerProductSpace.toDual ℝ H) ξ
  rw [hdual]

/-- Nonemptiness of `mordukhovichSubdiffReal f xBar` at every point where `f` is locally
Lipschitz. -/
theorem nonempty_mordukhovichSubdiffReal_of_isLocallyLipschitzAt
    {f : H → ℝ} {xBar : H} (hf : IsLocallyLipschitzAt f xBar) :
    (mordukhovichSubdiffReal f xBar).Nonempty := by
  have hfc : ContinuousAt f xBar := IsLocallyLipschitzAt.continuousAt hf
  rcases hf with ⟨K, hK, U, hU, hLip⟩; obtain ⟨R, hR, hR_ball⟩ := Metric.mem_nhds_iff.1 hU
  let r : ℝ := R / 2; have hr : 0 < r := half_pos hR
  have hcb_sub : Metric.closedBall xBar r ⊆ U := fun z hz ↦ hR_ball <| Metric.mem_ball.2 <| by
    have hz_le : dist z xBar ≤ r := Metric.mem_closedBall.1 hz
    dsimp [r] at hz_le; linarith [half_lt_self hR]
  have hf_cont : ContinuousOn f (Metric.closedBall xBar r) :=
    continuousOn_of_lipschitzBound hK fun x hx y hy ↦ hLip x (hcb_sub hx) y (hcb_sub hy)
  let φ : ℕ → H → ℝ := fun n y ↦ f y + ((n : ℝ) + 1) * ‖y - xBar‖ ^ 2
  have hφ_cont (n : ℕ) : ContinuousOn (φ n) (Metric.closedBall xBar r) := hf_cont.add
    (continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2)).continuousOn
  choose v hv_cb hv_min using fun n : ℕ ↦ (isCompact_closedBall xBar r).exists_isMinOn
    ⟨xBar, Metric.mem_closedBall_self hr.le⟩ (hφ_cont n)
  have hv_bound (n : ℕ) : ((n : ℝ) + 1) * ‖v n - xBar‖ ≤ K := by
    have h0 := hv_min n (Metric.mem_closedBall_self hr.le)
    dsimp [φ] at h0; simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, add_zero] at h0
    have hlip := (le_abs_self (f xBar - f (v n))).trans
      (hLip xBar (mem_of_mem_nhds hU) (v n) (hcb_sub (hv_cb n)))
    rw [norm_sub_rev] at hlip
    rcases eq_or_ne (v n - xBar) 0 with hzero | hne
    · rw [hzero, norm_zero, mul_zero]; exact hK
    · exact (mul_le_mul_iff_left₀ (norm_pos_iff.2 hne)).1 (by nlinarith)
  let N : ℕ := Nat.floor (K / r) + 1
  have hN_lt : ∀ n ≥ N, ‖v n - xBar‖ < r := fun n hn ↦ by
    have h1 : K / r < (N : ℝ) := by dsimp [N]; push_cast; exact Nat.lt_floor_add_one (K / r)
    have h2 : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 hn
    rw [← mul_lt_mul_iff_right₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
    calc ((n : ℝ) + 1) * ‖v n - xBar‖ ≤ K := hv_bound n
      _ = (K / r) * r := (div_mul_cancel₀ K hr.ne').symm
      _ < ((n : ℝ) + 1) * r := mul_lt_mul_of_pos_right (by linarith) hr
  let g' : ℕ → StrongDual ℝ H := fun n ↦ (2 * ((n : ℝ) + 1)) • innerSL ℝ (v n - xBar)
  have hg'_mem : ∀ n ≥ N, -g' n ∈ frechetSubdiff (fun y ↦ (f y : EReal)) (v n) := fun n hn ↦ by
    have hv_ball : v n ∈ Metric.ball xBar r :=
      Metric.mem_ball.2 (by rw [dist_eq_norm]; exact hN_lt n hn)
    have hquad : HasFDerivAt (fun y : H ↦ ((n : ℝ) + 1) * ‖y - xBar‖ ^ 2) (g' n) (v n) :=
      (((hasStrictFDerivAt_norm_sq (v n - xBar)).hasFDerivAt.comp (v n)
        ((hasFDerivAt_id (v n)).sub_const xBar)).const_mul ((n : ℝ) + 1)).congr_fderiv
        (ContinuousLinearMap.ext fun _ ↦ by simp [g']; ring)
    have hzero_mem : (0 : StrongDual ℝ H) ∈ frechetSubdiff (fun y ↦ (φ n y : EReal)) (v n) := by
      rw [mem_frechetSubdiff_coe_iff]; intro ε hε
      filter_upwards [Metric.isOpen_ball.mem_nhds hv_ball] with y hy
      have hmin_y := hv_min n (Metric.ball_subset_closedBall hy)
      dsimp only [Set.mem_ofPred_eq] at hmin_y
      simp only [zero_apply, add_zero]; linarith [mul_nonneg hε.le (norm_nonneg (y - v n))]
    simpa [φ] using (mem_frechetSubdiff_add_coe_iff_of_hasFDerivAt hquad
      (f := fun y ↦ (f y : EReal)) (x := v n) (ξ := 0)).1 hzero_mem
  have hg'_norm : ∀ n, ‖-g' n‖ ≤ 2 * K := fun n ↦ by
    rw [norm_neg]; dsimp [g']
    rw [norm_smul, Real.norm_of_nonneg (by positivity), opNorm_innerSL_eq]; linarith [hv_bound n]
  obtain ⟨ξ, _, σ, hσ, hξ_lim⟩ :=
    (isCompact_closedBall (0 : StrongDual ℝ H) (2 * K)).tendsto_subseq (x := fun k ↦ -g' (k + N))
      fun k ↦ by simpa [dist_zero_right] using hg'_norm (k + N)
  have hv_lim : Tendsto (fun k ↦ v (k + N)) atTop (𝓝 xBar) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (by simpa using (tendsto_inv_nat.comp (tendsto_add_atTop_nat N)).const_mul K)
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + (N : ℝ) + 1)]
    have hcast : ((k + N : ℕ) : ℝ) + 1 = (k : ℝ) + (N : ℝ) + 1 := by push_cast; ring
    rw [mul_comm, ← hcast]; exact hv_bound (k + N)
  have hv_sub_lim : Tendsto (fun k ↦ v (σ k + N)) atTop (𝓝 xBar) := hv_lim.comp hσ.tendsto_atTop
  have hfv_lim : Tendsto (fun k ↦ ((f (v (σ k + N)) : EReal)).toReal) atTop
      (𝓝 ((f xBar : EReal).toReal)) := by
    simp only [EReal.toReal_coe]
    exact Filter.Tendsto.comp (hfc : Tendsto f (𝓝 xBar) (𝓝 (f xBar))) hv_sub_lim
  exact ⟨ξ, limitingSubdiff_subset_mordukhovichSubdiff (fun x ↦ (f x : EReal)) xBar
    ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun k ↦ v (σ k + N), fun k ↦ -g' (σ k + N),
      fun k ↦ hg'_mem (σ k + N) (Nat.le_add_left N (σ k)), hv_sub_lim, hfv_lim, hξ_lim⟩⟩

/-- Finite-dimensional sum rule for `mordukhovichSubdiffReal` of locally Lipschitz functions. -/
theorem mordukhovichSubdiffReal_add_subset_of_isLocallyLipschitzAt
    {f₁ f₂ : H → ℝ} {xBar : H} (hf₁ : IsLocallyLipschitzAt f₁ xBar)
    (hf₂ : IsLocallyLipschitzAt f₂ xBar) :
    mordukhovichSubdiffReal (f₁ + f₂) xBar ⊆
      mordukhovichSubdiffReal f₁ xBar + mordukhovichSubdiffReal f₂ xBar := by
  intro ξ hξ
  obtain ⟨g₁, hg₁, g₂, hg₂, hsum⟩ :=
    innerLimitingSubdiff_add_subset_of_isLocallyLipschitzAt hf₁ hf₂
      ((mem_mordukhovichSubdiffReal_iff_innerLimitingSubdiff (hf₁.add hf₂)).1 hξ)
  have hd₁ : (InnerProductSpace.toDual ℝ H).symm (innerSL ℝ g₁) = g₁ :=
    LinearIsometryEquiv.symm_apply_apply (InnerProductSpace.toDual ℝ H) g₁
  have hd₂ : (InnerProductSpace.toDual ℝ H).symm (innerSL ℝ g₂) = g₂ :=
    LinearIsometryEquiv.symm_apply_apply (InnerProductSpace.toDual ℝ H) g₂
  refine ⟨innerSL ℝ g₁,
    (mem_mordukhovichSubdiffReal_iff_innerLimitingSubdiff hf₁).2 (hd₁.symm ▸ hg₁),
    innerSL ℝ g₂,
    (mem_mordukhovichSubdiffReal_iff_innerLimitingSubdiff hf₂).2 (hd₂.symm ▸ hg₂), ?_⟩
  dsimp only at hsum ⊢; rw [← map_add (innerSL ℝ) g₁ g₂, hsum]
  exact LinearIsometryEquiv.apply_symm_apply (InnerProductSpace.toDual ℝ H) ξ

/-- Finite-dimensional finite-sum rule for `mordukhovichSubdiffReal` of locally Lipschitz
functions. -/
theorem mordukhovichSubdiffReal_sum_subset_of_isLocallyLipschitzAt
    {ι : Type*} (s : Finset ι) {φ : ι → H → ℝ} {xBar : H}
    (hφ : ∀ l ∈ s, IsLocallyLipschitzAt (φ l) xBar) :
    mordukhovichSubdiffReal (fun x ↦ ∑ l ∈ s, φ l x) xBar ⊆
      ∑ l ∈ s, mordukhovichSubdiffReal (φ l) xBar := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact (mordukhovichSubdiffReal_zero xBar).subset
  | insert a s ha ih =>
    have hfun : (fun x ↦ ∑ l ∈ insert a s, φ l x) = φ a + fun x ↦ ∑ l ∈ s, φ l x := by
      ext x; simp [Finset.sum_insert ha]
    rw [hfun, Finset.sum_insert ha]
    exact (mordukhovichSubdiffReal_add_subset_of_isLocallyLipschitzAt
      (hφ a (Finset.mem_insert_self a s))
      (isLocallyLipschitzAt_finset_sum s fun l hl ↦ hφ l (Finset.mem_insert_of_mem hl))).trans
      (Set.add_subset_add Subset.rfl (ih fun l hl ↦ hφ l (Finset.mem_insert_of_mem hl)))

/-- Finite-dimensional pointwise maximum rule for `mordukhovichSubdiffReal` of locally Lipschitz
functions. -/
theorem mordukhovichSubdiffReal_finsetSup'_subset_of_isLocallyLipschitzAt
    {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {φ : ι → H → ℝ} {xBar : H}
    (hφ : ∀ l ∈ s, IsLocallyLipschitzAt (φ l) xBar) :
    mordukhovichSubdiffReal (fun x ↦ s.sup' hs (fun l ↦ φ l x)) xBar ⊆
      {ξ | ∃ lam : ι → ℝ, (∀ l ∈ s, 0 ≤ lam l) ∧ (∑ l ∈ s, lam l) = 1 ∧
        (∀ l ∈ s, lam l * (φ l xBar - s.sup' hs (fun k ↦ φ k xBar)) = 0) ∧
        ξ ∈ mordukhovichSubdiffReal (fun x ↦ ∑ l ∈ s, lam l * φ l x) xBar} := by
  classical
  let Φ : H → ℝ := fun x ↦ s.sup' hs (fun l ↦ φ l x)
  have hΦ_lip : IsLocallyLipschitzAt Φ xBar := isLocallyLipschitzAt_finsetSup' hs hφ
  obtain ⟨K, R, hK, hR, hLip⟩ := exists_uniform_lipschitz_finset hs hφ
  intro ξ hξ; let g₀ : H := (InnerProductSpace.toDual ℝ H).symm ξ
  rcases mem_innerLimitingSubdiff_iff_exists_seq.1
    ((mem_mordukhovichSubdiffReal_iff_innerLimitingSubdiff hΦ_lip).1 hξ) with
    ⟨_, _, u, d, hmem, hu, _, hd⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hu.eventually (Metric.ball_mem_nhds xBar (half_pos hR)))
  choose an μn wn ha_u hμ_nonneg hμ_sum hμ_slack hwn_mem hwn_d using
    fun n : ℕ ↦ finsetSup'_approx_step hs hK hR (inv_nat_pos n) hLip
      (hN (n + N) (Nat.le_add_left N n)) (hmem (n + N))
  have ha_lim : Tendsto an atTop (𝓝 xBar) :=
    tendsto_of_dist_lt_one_div ha_u (hu.comp (tendsto_add_atTop_nat N))
  have hw_lim : Tendsto wn atTop (𝓝 g₀) :=
    tendsto_of_dist_lt_one_div hwn_d (hd.comp (tendsto_add_atTop_nat N))
  have hμ_cube : ∀ n, μn n ∈ Set.pi univ fun _ : s ↦ Set.Icc (0 : ℝ) 1 := fun n i _ ↦ by
    refine ⟨hμ_nonneg n i, ?_⟩
    rw [← hμ_sum n]
    exact Finset.single_le_sum (fun j _ ↦ hμ_nonneg n j) (Finset.mem_univ i)
  obtain ⟨μ, _, σ, hσ, hμ_lim⟩ := (isCompact_univ_pi fun _ ↦ isCompact_Icc).tendsto_subseq hμ_cube
  have hμ_coord : ∀ i : s, Tendsto (fun j ↦ μn (σ j) i) atTop (𝓝 (μ i)) := fun i ↦
    (tendsto_pi_nhds.1 hμ_lim) i
  have hμ_lim_nonneg : ∀ i : s, 0 ≤ μ i := fun i ↦
    ge_of_tendsto' (hμ_coord i) fun j ↦ hμ_nonneg (σ j) i
  have hμ_lim_sum : (∑ i : s, μ i) = 1 := by
    have h0 : Tendsto (fun j ↦ ∑ i : s, (μn (σ j) i - μ i)) atTop (𝓝 0) :=
      tendsto_finset_sum_zero Finset.univ fun i _ ↦ tendsto_sub_nhds_zero_iff.2 (hμ_coord i)
    have h1 : Tendsto (fun j ↦ (∑ i : s, μn (σ j) i) - ∑ i : s, μ i) atTop (𝓝 0) :=
      h0.congr fun j ↦ Finset.sum_sub_distrib (fun i : s ↦ μn (σ j) i) (fun i : s ↦ μ i)
    have h1' : Tendsto (fun j ↦ 1 - ∑ i : s, μ i) atTop (𝓝 0) :=
      h1.congr fun j ↦ by rw [hμ_sum (σ j)]
    exact tendsto_nhds_unique (tendsto_sub_nhds_zero_iff.1 h1') tendsto_const_nhds
  have hμ_lim_slack : ∀ i : s, μ i * (φ i.val xBar - Φ xBar) = 0 := fun i ↦ by
    have hΦ_tend := Filter.Tendsto.comp ((IsLocallyLipschitzAt.continuousAt hΦ_lip :
      ContinuousAt Φ xBar) : Tendsto Φ (𝓝 xBar) (𝓝 (Φ xBar))) (ha_lim.comp hσ.tendsto_atTop)
    have hφ_tend := Filter.Tendsto.comp ((IsLocallyLipschitzAt.continuousAt (hφ i.val i.property) :
      ContinuousAt (φ i.val) xBar) : Tendsto (φ i.val) (𝓝 xBar) (𝓝 (φ i.val xBar)))
      (ha_lim.comp hσ.tendsto_atTop)
    have hle0 : μ i * (Φ xBar - φ i.val xBar) ≤ 0 := le_of_tendsto_of_tendsto
      ((hμ_coord i).mul (hΦ_tend.sub hφ_tend)) (tendsto_inv_nat.comp hσ.tendsto_atTop)
      (Eventually.of_forall fun j ↦ hμ_slack (σ j) i)
    have hge0 : 0 ≤ μ i * (Φ xBar - φ i.val xBar) :=
      mul_nonneg (hμ_lim_nonneg i) (sub_nonneg.2 (Finset.le_sup' (fun k ↦ φ k xBar) i.property))
    linarith
  let lam : ι → ℝ := fun l ↦ if hl : l ∈ s then μ ⟨l, hl⟩ else 0
  have hlam_eq : ∀ (l : ι) (hl : l ∈ s), lam l = μ ⟨l, hl⟩ := fun l hl ↦ dite_eq_left hl
  have hlam_sum : (∑ l ∈ s, lam l) = 1 := by
    rw [← Finset.sum_attach s lam]
    exact (Finset.sum_congr rfl fun i _ ↦ hlam_eq i.val i.property).trans hμ_lim_sum
  refine ⟨lam, fun l hl ↦ by rw [hlam_eq l hl]; exact hμ_lim_nonneg ⟨l, hl⟩, hlam_sum,
    fun l hl ↦ by rw [hlam_eq l hl]; exact hμ_lim_slack ⟨l, hl⟩, ?_⟩
  let g_lam : H → ℝ := fun x ↦ ∑ l ∈ s, lam l * φ l x
  have hg_lam_eq : ∀ x : H, g_lam x = ∑ i : s, μ i * φ i.val x := fun x ↦ by
    dsimp [g_lam]; rw [← Finset.sum_attach s (fun l ↦ lam l * φ l x)]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hlam_eq i.val i.property]
  have hg_lam_lip : IsLocallyLipschitzAt g_lam xBar :=
    isLocallyLipschitzAt_finset_sum s fun l hl ↦ isLocallyLipschitzAt_smul (hφ l hl) (lam l)
  obtain ⟨Na, hNa⟩ := eventually_atTop.1
    ((ha_lim.comp hσ.tendsto_atTop).eventually (Metric.ball_mem_nhds xBar hR))
  let ε_seq : ℕ → ℝ := fun j ↦ (∑ i : s, |μ i - μn (σ (j + Na)) i|) * K
  have hε0 : ∀ j, 0 ≤ ε_seq j := fun j ↦ mul_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hK
  have hε_lim : Tendsto ε_seq atTop (𝓝 0) := by
    have hsum_lim : Tendsto (fun j ↦ ∑ i : s, |μ i - μn (σ (j + Na)) i|) atTop (𝓝 0) :=
      tendsto_finset_sum_zero Finset.univ fun i _ ↦ by
        simpa [abs_sub_comm, abs_zero] using
          (tendsto_sub_nhds_zero_iff.2 ((hμ_coord i).comp (tendsto_add_atTop_nat Na))).abs
    simpa [ε_seq] using hsum_lim.mul_const K
  have ha_sub_lim : Tendsto (fun j ↦ an (σ (j + Na))) atTop (𝓝 xBar) :=
    (ha_lim.comp hσ.tendsto_atTop).comp (tendsto_add_atTop_nat Na)
  have hξ_seq_lim : Tendsto (fun j ↦ innerSL ℝ (wn (σ (j + Na)))) atTop (𝓝 ξ) := by
    have h1 : Tendsto (fun j ↦ innerSL ℝ (wn (σ (j + Na)))) atTop (𝓝 (innerSL ℝ g₀)) :=
      ((InnerProductSpace.toDual ℝ H).continuous.tendsto g₀).comp
        ((hw_lim.comp hσ.tendsto_atTop).comp (tendsto_add_atTop_nat Na))
    rwa [show innerSL ℝ g₀ = ξ from
      LinearIsometryEquiv.apply_symm_apply (InnerProductSpace.toDual ℝ H) ξ] at h1
  refine mem_mordukhovichSubdiffReal_iff.2 ⟨fun j ↦ an (σ (j + Na)), ε_seq,
    fun j ↦ innerSL ℝ (wn (σ (j + Na))), hε0, hε_lim, ha_sub_lim,
    (IsLocallyLipschitzAt.continuousAt hg_lam_lip).tendsto.comp ha_sub_lim, fun j ↦ ?_,
    (NormedSpace.Dual.toWeakDual_continuous.tendsto ξ).comp hξ_seq_lim⟩
  rw [mem_analyticEpsSubdiff_coe_iff]; refine ⟨hε0 j, fun η hη ↦ ?_⟩
  let idx := σ (j + Na)
  filter_upwards [(mem_frechetSubdiff_coe_iff.1
    (mem_innerFrechetSubdiff_iff.1 (hwn_mem idx))) η hη,
    Metric.isOpen_ball.mem_nhds (hNa (j + Na) (Nat.le_add_left Na j))] with y hy hy_ball
  have hdiff_bd : (g_lam (an idx) - ∑ i : s, μn idx i * φ i.val (an idx)) -
      (g_lam y - ∑ i : s, μn idx i * φ i.val y) ≤ ε_seq j * ‖y - an idx‖ := by
    rw [hg_lam_eq (an idx), hg_lam_eq y]; dsimp [ε_seq, idx]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
      Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [show (μ i * φ i.val (an (σ (j + Na))) - μn (σ (j + Na)) i * φ i.val (an (σ (j + Na)))) -
        (μ i * φ i.val y - μn (σ (j + Na)) i * φ i.val y) =
        (μ i - μn (σ (j + Na)) i) * (φ i.val (an (σ (j + Na))) - φ i.val y) by ring]
    exact ((le_abs_self _).trans_eq (abs_mul _ _)).trans
      ((mul_le_mul_of_nonneg_left
        (hLip i.val i.property (an (σ (j + Na))) (hNa (j + Na) (Nat.le_add_left Na j)) y hy_ball)
        (abs_nonneg _)).trans_eq (by rw [norm_sub_rev]; ring))
  simp only [innerSL_apply_apply]; dsimp [g_lam, idx] at hdiff_bd hy
  linarith [show (ε_seq j + η) * ‖y - an (σ (j + Na))‖ =
    ε_seq j * ‖y - an (σ (j + Na))‖ + η * ‖y - an (σ (j + Na))‖ by ring]

/-- Finite-dimensional quotient rule for `mordukhovichSubdiffReal` of locally Lipschitz functions
when `φ₂ xBar ≠ 0`. -/
theorem mordukhovichSubdiffReal_div_subset_of_isLocallyLipschitzAt
    {φ₁ φ₂ : H → ℝ} {xBar : H} (hf₁ : IsLocallyLipschitzAt φ₁ xBar)
    (hf₂ : IsLocallyLipschitzAt φ₂ xBar) (hne : φ₂ xBar ≠ 0) :
    mordukhovichSubdiffReal (fun x ↦ φ₁ x / φ₂ x) xBar ⊆
      ((φ₂ xBar) ^ 2)⁻¹ •
        (mordukhovichSubdiffReal (fun x ↦ φ₂ xBar * φ₁ x) xBar +
          mordukhovichSubdiffReal (fun x ↦ -φ₁ xBar * φ₂ x) xBar) := by
  let f : H → ℝ := fun x ↦ φ₁ x / φ₂ x
  let g : H → ℝ := fun x ↦ ((φ₂ xBar) ^ 2)⁻¹ * (φ₂ xBar * φ₁ x + (-φ₁ xBar) * φ₂ x)
  have hfg : mordukhovichSubdiffReal f xBar = mordukhovichSubdiffReal g xBar := by
    refine mordukhovichSubdiffReal_eq_of_hasStrictFDerivAt_sub ?_
    have hf₂c : ContinuousAt φ₂ xBar := IsLocallyLipschitzAt.continuousAt hf₂
    rcases hf₁ with ⟨K₁, _, U₁, hU₁, hLip₁⟩; rcases hf₂ with ⟨K₂, hK₂, U₂, hU₂, hLip₂⟩
    have hne_ev : ∀ᶠ x in 𝓝 xBar, |φ₂ xBar| / 2 < |φ₂ x| := by
      simpa only [Real.norm_eq_abs] using
        hf₂c.norm.eventually (Ioi_mem_nhds (half_lt_self (norm_pos_iff.2 hne)))
    obtain ⟨R, hR, hR_ball⟩ :=
      Metric.mem_nhds_iff.1 (Filter.inter_mem (Filter.inter_mem hU₁ hU₂) hne_ev)
    let N : H → ℝ := fun x ↦ φ₂ xBar * φ₁ x - φ₁ xBar * φ₂ x
    let D : H → ℝ := fun x ↦ φ₂ xBar - φ₂ x; let M : H → ℝ := fun x ↦ φ₂ x * (φ₂ xBar) ^ 2
    let m₀ : ℝ := (|φ₂ xBar| / 2) * (φ₂ xBar) ^ 2; have hm₀ : 0 < m₀ := by positivity
    have hM_ge : ∀ x ∈ Metric.ball xBar R, m₀ ≤ |M x| := fun x hx ↦ by
      dsimp [M, m₀]; rw [abs_mul, abs_sq]
      exact mul_le_mul_of_nonneg_right (hR_ball hx).2.le (sq_nonneg _)
    have hr_eq : ∀ x ∈ Metric.ball xBar R,
        f x - g x = (N x * D x) / M x + φ₁ xBar / φ₂ xBar := fun x hx ↦ by
      have hφ2x : φ₂ x ≠ 0 := left_ne_zero_of_mul (abs_pos.1 (hm₀.trans_le (hM_ge x hx)))
      dsimp [f, g, N, D, M]; field_simp; ring
    let CN : ℝ := |φ₂ xBar| * K₁ + |φ₁ xBar| * K₂; have hCN : 0 ≤ CN := by positivity
    have hN_lip : ∀ x ∈ Metric.ball xBar R, ∀ z ∈ Metric.ball xBar R,
        |N x - N z| ≤ CN * ‖x - z‖ := fun x hx z hz ↦ by
      rw [show N x - N z = φ₂ xBar * (φ₁ x - φ₁ z) - φ₁ xBar * (φ₂ x - φ₂ z) by dsimp [N]; ring]
      have h1 : |φ₂ xBar * (φ₁ x - φ₁ z) - φ₁ xBar * (φ₂ x - φ₂ z)| ≤
          |φ₂ xBar| * (K₁ * ‖x - z‖) + |φ₁ xBar| * (K₂ * ‖x - z‖) := by
        calc |φ₂ xBar * (φ₁ x - φ₁ z) - φ₁ xBar * (φ₂ x - φ₂ z)|
            ≤ |φ₂ xBar * (φ₁ x - φ₁ z)| + |φ₁ xBar * (φ₂ x - φ₂ z)| := abs_sub _ _
          _ = |φ₂ xBar| * |φ₁ x - φ₁ z| + |φ₁ xBar| * |φ₂ x - φ₂ z| := by rw [abs_mul, abs_mul]
          _ ≤ |φ₂ xBar| * (K₁ * ‖x - z‖) + |φ₁ xBar| * (K₂ * ‖x - z‖) := add_le_add
              (mul_le_mul_of_nonneg_left
                (hLip₁ x (hR_ball hx).1.1 z (hR_ball hz).1.1) (abs_nonneg _))
              (mul_le_mul_of_nonneg_left
                (hLip₂ x (hR_ball hx).1.2 z (hR_ball hz).1.2) (abs_nonneg _))
      linarith [show |φ₂ xBar| * (K₁ * ‖x - z‖) + |φ₁ xBar| * (K₂ * ‖x - z‖) = CN * ‖x - z‖ by
        dsimp [CN]; ring]
    have hD_lip : ∀ x ∈ Metric.ball xBar R, ∀ z ∈ Metric.ball xBar R,
        |D x - D z| ≤ K₂ * ‖x - z‖ := fun x hx z hz ↦ by
      rw [show D x - D z = -(φ₂ x - φ₂ z) by dsimp [D]; ring, abs_neg]
      exact hLip₂ x (hR_ball hx).1.2 z (hR_ball hz).1.2
    have hM_lip : ∀ x ∈ Metric.ball xBar R, ∀ z ∈ Metric.ball xBar R,
        |M z - M x| ≤ K₂ * (φ₂ xBar) ^ 2 * ‖x - z‖ := fun x hx z hz ↦ by
      rw [show M z - M x = (φ₂ z - φ₂ x) * (φ₂ xBar) ^ 2 by dsimp [M]; ring,
        abs_mul, abs_sq, norm_sub_rev]
      exact (mul_le_mul_of_nonneg_right (hLip₂ z (hR_ball hz).1.2 x (hR_ball hx).1.2)
        (sq_nonneg _)).trans_eq (by ring)
    let C : ℝ := (2 * CN * K₂) / m₀ + (CN * R * K₂ * (K₂ * (φ₂ xBar) ^ 2)) / (m₀ * m₀)
    have hC : 0 ≤ C := by positivity
    rw [HasStrictFDerivAt, hasFDerivAtFilter_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro c hc; let δ : ℝ := min R (c / (2 * (C + 1)))
    have hδ : 0 < δ := lt_min hR (div_pos hc (by positivity))
    rw [nhds_prod_eq, Filter.eventually_prod_iff]
    refine ⟨fun x ↦ x ∈ Metric.ball xBar δ, Metric.ball_mem_nhds xBar hδ,
      fun z ↦ z ∈ Metric.ball xBar δ, Metric.ball_mem_nhds xBar hδ, fun {x} hx {z} hz ↦ ?_⟩
    have hxR := Metric.ball_subset_ball (min_le_left _ _) hx
    have hzR := Metric.ball_subset_ball (min_le_left _ _) hz
    have hxBarR : xBar ∈ Metric.ball xBar R := Metric.mem_ball_self hR
    have hMx : M x ≠ 0 := abs_pos.1 (hm₀.trans_le (hM_ge x hxR))
    have hMz : M z ≠ 0 := abs_pos.1 (hm₀.trans_le (hM_ge z hzR))
    have hNz_bd : |N z| ≤ CN * ‖z - xBar‖ := by
      simpa [show N xBar = 0 by dsimp [N]; ring] using hN_lip z hzR xBar hxBarR
    have hDx_bd : |D x| ≤ K₂ * ‖x - xBar‖ := by
      simpa [show D xBar = 0 by dsimp [D]; ring] using hD_lip x hxR xBar hxBarR
    have hDz_bd : |D z| ≤ K₂ * R :=
      (by simpa [show D xBar = 0 by dsimp [D]; ring] using hD_lip z hzR xBar hxBarR :
        |D z| ≤ K₂ * ‖z - xBar‖).trans (mul_le_mul_of_nonneg_left
          ((dist_eq_norm z xBar).symm.trans_lt (Metric.mem_ball.1 hzR)).le hK₂)
    have hterm1 : |((N x - N z) * D x + N z * (D x - D z)) / M x| ≤
        ((2 * CN * K₂) / m₀) * (‖x - xBar‖ + ‖z - xBar‖) * ‖x - z‖ := by
      rw [abs_div]
      have hnum : |(N x - N z) * D x + N z * (D x - D z)| ≤
          2 * CN * K₂ * (‖x - xBar‖ + ‖z - xBar‖) * ‖x - z‖ := by
        have h1 : |(N x - N z) * D x + N z * (D x - D z)| ≤
            (CN * ‖x - z‖) * (K₂ * ‖x - xBar‖) + (CN * ‖z - xBar‖) * (K₂ * ‖x - z‖) := by
          calc |(N x - N z) * D x + N z * (D x - D z)|
              ≤ |(N x - N z) * D x| + |N z * (D x - D z)| := abs_add_le _ _
            _ = |N x - N z| * |D x| + |N z| * |D x - D z| := by rw [abs_mul, abs_mul]
            _ ≤ (CN * ‖x - z‖) * (K₂ * ‖x - xBar‖) + (CN * ‖z - xBar‖) * (K₂ * ‖x - z‖) :=
              add_le_add
                (mul_le_mul (hN_lip x hxR z hzR) hDx_bd (abs_nonneg _) (by positivity))
                (mul_le_mul hNz_bd (hD_lip x hxR z hzR) (abs_nonneg _) (by positivity))
        have hnn : 0 ≤ CN * K₂ * (‖x - xBar‖ + ‖z - xBar‖) * ‖x - z‖ := by positivity
        linarith [show (CN * ‖x - z‖) * (K₂ * ‖x - xBar‖) +
          (CN * ‖z - xBar‖) * (K₂ * ‖x - z‖) =
          CN * K₂ * (‖x - xBar‖ + ‖z - xBar‖) * ‖x - z‖ by ring]
      exact (div_le_div₀ (by positivity) hnum hm₀ (hM_ge x hxR)).trans_eq (by ring)
    have hterm2 : |(N z * D z * (M z - M x)) / (M x * M z)| ≤
        ((CN * R * K₂ * (K₂ * (φ₂ xBar) ^ 2)) / (m₀ * m₀)) *
          (‖x - xBar‖ + ‖z - xBar‖) * ‖x - z‖ := by
      rw [abs_div, abs_mul (M x) (M z)]
      have hnum : |N z * D z * (M z - M x)| ≤
          (CN * R * K₂ * (K₂ * (φ₂ xBar) ^ 2)) * (‖x - xBar‖ + ‖z - xBar‖) * ‖x - z‖ := by
        rw [abs_mul, abs_mul]
        have h1 : |N z| * |D z| * |M z - M x| ≤
            (CN * ‖z - xBar‖) * (K₂ * R) * (K₂ * (φ₂ xBar) ^ 2 * ‖x - z‖) :=
          mul_le_mul (mul_le_mul hNz_bd hDz_bd (abs_nonneg _) (by positivity))
            (hM_lip x hxR z hzR) (abs_nonneg _) (by positivity)
        have hnn : 0 ≤ (CN * R * K₂ * (K₂ * (φ₂ xBar) ^ 2)) * ‖x - xBar‖ * ‖x - z‖ := by
          positivity
        linarith [show (CN * ‖z - xBar‖) * (K₂ * R) * (K₂ * (φ₂ xBar) ^ 2 * ‖x - z‖) =
          (CN * R * K₂ * (K₂ * (φ₂ xBar) ^ 2)) * ‖z - xBar‖ * ‖x - z‖ by ring]
      exact (div_le_div₀ (by positivity) hnum (mul_pos hm₀ hm₀)
        (mul_le_mul (hM_ge x hxR) (hM_ge z hzR) hm₀.le (abs_nonneg _))).trans_eq (by ring)
    have hsum_norms : C * (‖x - xBar‖ + ‖z - xBar‖) ≤ c := by
      have hsum_le : ‖x - xBar‖ + ‖z - xBar‖ ≤ c / (C + 1) := by
        have hx_lt : ‖x - xBar‖ < c / (2 * (C + 1)) :=
          ((dist_eq_norm x xBar).symm.trans_lt (Metric.mem_ball.1 hx)).trans_le (min_le_right _ _)
        have hz_lt : ‖z - xBar‖ < c / (2 * (C + 1)) :=
          ((dist_eq_norm z xBar).symm.trans_lt (Metric.mem_ball.1 hz)).trans_le (min_le_right _ _)
        linarith [show c / (2 * (C + 1)) + c / (2 * (C + 1)) = c / (C + 1) by
          field_simp [show C + 1 ≠ 0 by positivity]; ring]
      calc C * (‖x - xBar‖ + ‖z - xBar‖)
          ≤ C * (c / (C + 1)) := mul_le_mul_of_nonneg_left hsum_le hC
        _ ≤ (C + 1) * (c / (C + 1)) :=
            mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hc.le (by positivity))
        _ = c := mul_div_cancel₀ c (by positivity)
    simp only [zero_apply, sub_zero, Real.norm_eq_abs]
    rw [show (f x - g x) - (f z - g z) =
        ((N x - N z) * D x + N z * (D x - D z)) / M x + (N z * D z * (M z - M x)) / (M x * M z) by
      rw [hr_eq x hxR, hr_eq z hzR]; field_simp [hMx, hMz]; ring]
    have habs_sum := abs_add_le (((N x - N z) * D x + N z * (D x - D z)) / M x)
      ((N z * D z * (M z - M x)) / (M x * M z))
    calc |((N x - N z) * D x + N z * (D x - D z)) / M x +
            (N z * D z * (M z - M x)) / (M x * M z)| ≤
          C * (‖x - xBar‖ + ‖z - xBar‖) * ‖x - z‖ := by dsimp [C]; linarith
      _ ≤ c * ‖x - z‖ := mul_le_mul_of_nonneg_right hsum_norms (norm_nonneg _)
  change mordukhovichSubdiffReal f xBar ⊆ _
  rw [hfg, show g = (((φ₂ xBar) ^ 2)⁻¹ : ℝ) •
      ((fun x ↦ φ₂ xBar * φ₁ x) + (fun x ↦ -φ₁ xBar * φ₂ x)) by ext x; simp [g],
    mordukhovichSubdiffReal_smul_of_pos (inv_pos.2 (sq_pos_of_ne_zero hne))]
  exact Set.smul_set_mono (mordukhovichSubdiffReal_add_subset_of_isLocallyLipschitzAt
    (isLocallyLipschitzAt_smul hf₁ (φ₂ xBar)) (isLocallyLipschitzAt_smul hf₂ (-φ₁ xBar)))

end FiniteDimCalculus

/-! ### Part 3: `[Nontrivial]` Positive and Negative Separation Witnesses -/

section Witnesses

/-- In any nontrivial real inner-product space `H`, `x ↦ ‖x‖` is locally Lipschitz at `0` with
nontrivial Mordukhovich subdifferential containing `0`. -/
theorem exists_nontrivial_mordukhovichSubdiffReal_norm_zero
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Nontrivial H] :
    ∃ (f : H → ℝ), IsLocallyLipschitzAt f 0 ∧
      (0 : StrongDual ℝ H) ∈ mordukhovichSubdiffReal f 0 ∧
      (mordukhovichSubdiffReal f 0).Nontrivial := by
  let f : H → ℝ := fun x ↦ ‖x‖
  have h0 : (0 : StrongDual ℝ H) ∈ mordukhovichSubdiffReal f 0 :=
    zero_mem_mordukhovichSubdiffReal_of_isLocalMin
      (Filter.Eventually.of_forall fun x : H ↦ by dsimp [f]; rw [norm_zero]; exact norm_nonneg x)
  obtain ⟨v, hv⟩ := exists_ne (0 : H); let u : H := ‖v‖⁻¹ • v
  have hu_norm : ‖u‖ = 1 := norm_smul_inv_norm hv
  have hu_ne : innerSL ℝ u ≠ (0 : StrongDual ℝ H) := fun h0 ↦ by
    have h1 := DFunLike.congr_fun h0 u
    simp only [innerSL_apply_apply, real_inner_self_eq_norm_sq, hu_norm, one_pow, zero_apply,
      one_ne_zero] at h1
  let un : ℕ → H := fun n ↦ ((1 : ℝ) / ((n : ℝ) + 1)) • u
  have hun_norm : ∀ n, ‖un n‖ = (1 : ℝ) / ((n : ℝ) + 1) := fun n ↦ by
    dsimp [un]; rw [norm_smul, Real.norm_of_nonneg (inv_nat_pos n).le, hu_norm, mul_one]
  have hfd : ∀ n, HasFDerivAt f (innerSL ℝ u) (un n) := fun n ↦ by
    have hpos : 0 < ‖un n‖ ^ 2 := by rw [hun_norm n]; positivity
    refine (((Real.hasDerivAt_sqrt hpos.ne').comp_hasFDerivAt (un n)
      (hasStrictFDerivAt_norm_sq (un n)).hasFDerivAt).congr_fderiv
      (ContinuousLinearMap.ext fun w ↦ ?_)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x ↦ by simp [f, Real.sqrt_sq (norm_nonneg x)])
    have hsq : Real.sqrt (‖un n‖ ^ 2) = (1 : ℝ) / ((n : ℝ) + 1) := by
      rw [Real.sqrt_sq (norm_nonneg _), hun_norm n]
    simp only [smul_apply, innerSL_apply_apply, un, real_inner_smul_left, smul_eq_mul,
      nsmul_eq_mul, Nat.cast_ofNat, hsq]
    have hne0 : (1 : ℝ) / ((n : ℝ) + 1) ≠ 0 := (inv_nat_pos n).ne'; field_simp [hne0]
  have hu_mem : innerSL ℝ u ∈ mordukhovichSubdiffReal f 0 :=
    limitingSubdiff_subset_mordukhovichSubdiff (fun x ↦ (f x : EReal)) 0
      ⟨by simp [f], by simp [f], un, fun _ ↦ innerSL ℝ u, fun n ↦ (hfd n).mem_frechetSubdiff,
        by dsimp [un]; simpa using tendsto_inv_nat.smul_const u,
        by simp only [EReal.toReal_coe, f, hun_norm, norm_zero]; exact tendsto_inv_nat,
        tendsto_const_nhds⟩
  exact ⟨f, ⟨1, zero_le_one, univ, univ_mem, fun x _ y _ ↦ by
      simpa [f, Real.dist_eq, dist_eq_norm] using abs_norm_sub_norm_le x y⟩,
    h0, ⟨0, h0, innerSL ℝ u, hu_mem, hu_ne.symm⟩⟩

private lemma hasDerivAt_abs_pos {t : ℝ} (ht : 0 < t) : HasDerivAt (fun x : ℝ ↦ |x|) 1 t :=
  (hasDerivAt_id t).congr_of_eventuallyEq (Eventually.mono (Ioi_mem_nhds ht) fun _ ↦ abs_of_pos)

private lemma hasDerivAt_abs_neg {t : ℝ} (ht : t < 0) : HasDerivAt (fun x : ℝ ↦ |x|) (-1) t :=
  (hasDerivAt_id t).neg.congr_of_eventuallyEq
    (Eventually.mono (Iio_mem_nhds ht) fun _ ↦ abs_of_neg)

private lemma innerSL_real_ne {a b : ℝ} (hab : a ≠ b) : innerSL ℝ a ≠ innerSL ℝ b := fun h ↦
  hab (by simpa [RCLike.inner_apply, conj_trivial] using DFunLike.congr_fun h (1 : ℝ))

private lemma mem_mordukhovichSubdiffReal_of_hasDerivAt_seq {g : ℝ → ℝ} {x₀ L : ℝ}
    (hg : ContinuousAt g x₀) {un dn : ℕ → ℝ} (hu : Tendsto un atTop (𝓝 x₀))
    (hd : Tendsto dn atTop (𝓝 L)) (hder : ∀ n, HasDerivAt g (dn n) (un n)) :
    innerSL ℝ L ∈ mordukhovichSubdiffReal g x₀ :=
  limitingSubdiff_subset_mordukhovichSubdiff (fun t : ℝ ↦ (g t : EReal)) x₀
    ⟨by simp, by simp, un, fun n ↦ innerSL ℝ (dn n),
      fun n ↦ ((hder n).hasFDerivAt.congr_fderiv
        (ContinuousLinearMap.ext fun _ ↦ by simp)).mem_frechetSubdiff,
      hu, Filter.Tendsto.congr (fun n ↦ (EReal.toReal_coe (g (un n))).symm)
        (Filter.Tendsto.comp (hg : Tendsto g (𝓝 x₀) (𝓝 (g x₀))) hu),
      ((InnerProductSpace.toDual ℝ ℝ).continuous.tendsto L).comp hd⟩

/-- Positive and negative witnesses for the finite pointwise maximum rule on `ℝ`:
`max t (-t) = |t|` has nontrivial Mordukhovich subdifferential `{1, -1} ⊆ [-1, 1]` at `0`, while
`max (-|t|) 0 = 0` demonstrates that the pointwise-maximum inclusion `⊆` is strict. -/
theorem exists_nontrivial_mordukhovichSubdiffReal_finsetSup'_strict :
    ∃ (s : Finset (Fin 2)) (hs : s.Nonempty) (φ ψ : Fin 2 → ℝ → ℝ),
      (∀ l ∈ s, IsLocallyLipschitzAt (φ l) 0) ∧ (∀ l ∈ s, IsLocallyLipschitzAt (ψ l) 0) ∧
      (mordukhovichSubdiffReal (fun t : ℝ ↦ s.sup' hs (fun l ↦ φ l t)) 0).Nontrivial ∧
      mordukhovichSubdiffReal (fun t : ℝ ↦ s.sup' hs (fun l ↦ ψ l t)) 0 ⊂
        {ξ | ∃ lam : Fin 2 → ℝ, (∀ l ∈ s, 0 ≤ lam l) ∧ (∑ l ∈ s, lam l) = 1 ∧
          (∀ l ∈ s, lam l * (ψ l 0 - s.sup' hs (fun k ↦ ψ k 0)) = 0) ∧
          ξ ∈ mordukhovichSubdiffReal (fun t : ℝ ↦ ∑ l ∈ s, lam l * ψ l t) 0} := by
  let s : Finset (Fin 2) := Finset.univ; have hs : s.Nonempty := Finset.univ_nonempty
  let φ : Fin 2 → ℝ → ℝ := ![id, fun t ↦ -t]; let ψ : Fin 2 → ℝ → ℝ := ![fun t ↦ -|t|, 0]
  have hsup_φ : (fun t : ℝ ↦ s.sup' hs (fun l ↦ φ l t)) = fun t : ℝ ↦ |t| := by
    ext t; refine le_antisymm (Finset.sup'_le hs _ fun i _ ↦ ?_) ?_
    · fin_cases i
      · exact le_abs_self t
      · exact neg_le_abs t
    · rw [abs_eq_max_neg]
      exact max_le (Finset.le_sup' (fun i : Fin 2 ↦ φ i t) (Finset.mem_univ 0))
        (Finset.le_sup' (fun i : Fin 2 ↦ φ i t) (Finset.mem_univ 1))
  have hsup_ψ : (fun t : ℝ ↦ s.sup' hs (fun l ↦ ψ l t)) = 0 := by
    ext t; refine le_antisymm (Finset.sup'_le hs _ fun i _ ↦ by fin_cases i <;> simp [ψ]) ?_
    exact (Finset.le_sup' (fun i : Fin 2 ↦ ψ i t) (Finset.mem_univ 1)).trans_eq' rfl
  have hφ_lip : ∀ l ∈ s, IsLocallyLipschitzAt (φ l) 0 := fun l _ ↦ by
    fin_cases l
    · exact ⟨1, zero_le_one, univ, univ_mem, fun x _ y _ ↦ by simp [φ]⟩
    · exact ⟨1, zero_le_one, univ, univ_mem, fun x _ y _ ↦ by
        dsimp [φ]; rw [show -x - -y = -(x - y) by ring, abs_neg, one_mul]⟩
  have hψ_lip : ∀ l ∈ s, IsLocallyLipschitzAt (ψ l) 0 := fun l _ ↦ by
    fin_cases l
    · exact ⟨1, zero_le_one, univ, univ_mem, fun x _ y _ ↦ by
        dsimp [ψ]; rw [show -|x| - -|y| = -(|x| - |y|) by ring, abs_neg, one_mul]
        exact abs_abs_sub_abs_le_abs_sub x y⟩
    · exact isLocallyLipschitzAt_const 0 0
  refine ⟨s, hs, φ, ψ, hφ_lip, hψ_lip, ?_, ?_⟩
  · rw [hsup_φ]
    exact ⟨innerSL ℝ (1 : ℝ), mem_mordukhovichSubdiffReal_of_hasDerivAt_seq
        continuous_abs.continuousAt tendsto_inv_nat tendsto_const_nhds
        fun n ↦ hasDerivAt_abs_pos (inv_nat_pos n),
      innerSL ℝ (-1 : ℝ), mem_mordukhovichSubdiffReal_of_hasDerivAt_seq
        continuous_abs.continuousAt (by simpa only [neg_zero] using tendsto_inv_nat.neg)
        tendsto_const_nhds fun n ↦ hasDerivAt_abs_neg (neg_lt_zero.2 (inv_nat_pos n)),
      innerSL_real_ne (by norm_num)⟩
  · refine ⟨mordukhovichSubdiffReal_finsetSup'_subset_of_isLocallyLipschitzAt hs hψ_lip,
      fun hsub ↦ ?_⟩
    let lam : Fin 2 → ℝ := ![1, 0]
    have hsum_ψ : (fun t : ℝ ↦ ∑ l ∈ s, lam l * ψ l t) = fun t : ℝ ↦ -|t| := by
      ext t; simp [s, lam, ψ, Fin.sum_univ_two]
    have h1_neg_abs : innerSL ℝ (1 : ℝ) ∈ mordukhovichSubdiffReal (fun t : ℝ ↦ -|t|) 0 :=
      mem_mordukhovichSubdiffReal_of_hasDerivAt_seq continuous_abs.neg.continuousAt
        (by simpa only [neg_zero] using tendsto_inv_nat.neg) tendsto_const_nhds fun n ↦ by
          convert (hasDerivAt_abs_neg (neg_lt_zero.2 (inv_nat_pos n))).neg using 1; norm_num
    have hmem_lhs := hsub ⟨lam, fun l _ ↦ by fin_cases l <;> simp [lam],
      by simp [s, lam, Fin.sum_univ_two], fun l _ ↦ by
        rw [congr_fun hsup_ψ 0, Pi.zero_apply, sub_zero]; fin_cases l <;> simp [lam, ψ],
      by rwa [hsum_ψ]⟩
    rw [hsup_ψ, mordukhovichSubdiffReal_zero, mem_singleton_iff] at hmem_lhs
    exact innerSL_real_ne (by norm_num) (hmem_lhs.trans (map_zero (innerSL ℝ)).symm)

private lemma hasDerivAt_id_div_sq_add_one (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ x / (x ^ 2 + 1)) ((1 - t ^ 2) / (t ^ 2 + 1) ^ 2) t := by
  have hden : t ^ 2 + 1 ≠ 0 := by positivity
  have h2 : HasDerivAt (fun x : ℝ ↦ x ^ 2 + 1) (2 * t) t := by
    convert (hasDerivAt_pow 2 t).add_const (1 : ℝ) using 1; norm_num
  refine ((hasDerivAt_id t).div h2 hden).congr_deriv ?_
  field_simp [hden]; simp only [id_eq]; ring

/-- Positive and negative witnesses for the quotient rule on `ℝ`: `t ↦ |t| / (t ^ 2 + 1)` has
nontrivial Mordukhovich subdifferential containing `1` and `-1` at `0`, while
`t ↦ (1 + |t|) / (1 + |t|)` demonstrates that the quotient-rule inclusion `⊆` is strict. -/
theorem exists_nontrivial_mordukhovichSubdiffReal_div_strict :
    ∃ (φ₁ φ₂ ψ₁ ψ₂ : ℝ → ℝ),
      IsLocallyLipschitzAt φ₁ 0 ∧ IsLocallyLipschitzAt φ₂ 0 ∧ φ₂ 0 ≠ 0 ∧
      IsLocallyLipschitzAt ψ₁ 0 ∧ IsLocallyLipschitzAt ψ₂ 0 ∧ ψ₂ 0 ≠ 0 ∧
      (mordukhovichSubdiffReal (fun t : ℝ ↦ φ₁ t / φ₂ t) 0).Nontrivial ∧
      mordukhovichSubdiffReal (fun t : ℝ ↦ ψ₁ t / ψ₂ t) 0 ⊂
        ((ψ₂ 0) ^ 2)⁻¹ •
          (mordukhovichSubdiffReal (fun t : ℝ ↦ ψ₂ 0 * ψ₁ t) 0 +
            mordukhovichSubdiffReal (fun t : ℝ ↦ -ψ₁ 0 * ψ₂ t) 0) := by
  let φ₁ : ℝ → ℝ := fun t ↦ |t|; let φ₂ : ℝ → ℝ := fun t ↦ t ^ 2 + 1
  let ψ₁ : ℝ → ℝ := fun t ↦ 1 + |t|; let ψ₂ : ℝ → ℝ := fun t ↦ 1 + |t|
  have habs_lip : IsLocallyLipschitzAt (fun t : ℝ ↦ |t|) 0 :=
    ⟨1, zero_le_one, univ, univ_mem, fun x _ y _ ↦ by
      simpa [Real.dist_eq] using abs_abs_sub_abs_le_abs_sub x y⟩
  have hφ₂_lip : IsLocallyLipschitzAt φ₂ 0 :=
    ⟨2, zero_le_two, Metric.ball 0 1, Metric.ball_mem_nhds 0 zero_lt_one, fun x hx y hy ↦ by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hx hy
      rw [show φ₂ x - φ₂ y = (x + y) * (x - y) by dsimp [φ₂]; ring, abs_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right ((abs_add_le x y).trans (by linarith)) (abs_nonneg _)⟩
  have hψ_lip : IsLocallyLipschitzAt ψ₁ 0 := (isLocallyLipschitzAt_const 1 0).add habs_lip
  have hquot_cont : Continuous (fun t : ℝ ↦ φ₁ t / φ₂ t) :=
    continuous_abs.div ((continuous_pow 2).add continuous_const) fun _ ↦ by positivity
  refine ⟨φ₁, φ₂, ψ₁, ψ₂, habs_lip, hφ₂_lip, by simp [φ₂], hψ_lip, hψ_lip, by simp [ψ₂], ?_, ?_⟩
  · let u : ℕ → ℝ := fun n ↦ (1 : ℝ) / ((n : ℝ) + 1)
    let d : ℕ → ℝ := fun n ↦ (1 - (u n) ^ 2) / ((u n) ^ 2 + 1) ^ 2
    have hd_lim : Tendsto d atTop (𝓝 (1 : ℝ)) := by
      convert (tendsto_const_nhds.sub (tendsto_inv_nat.pow 2)).div
        (((tendsto_inv_nat.pow 2).add tendsto_const_nhds).pow 2)
        (by norm_num : ((0 : ℝ) ^ 2 + 1) ^ 2 ≠ 0) using 1; norm_num
    have h1_mem : innerSL ℝ (1 : ℝ) ∈ mordukhovichSubdiffReal (fun t : ℝ ↦ φ₁ t / φ₂ t) 0 :=
      mem_mordukhovichSubdiffReal_of_hasDerivAt_seq hquot_cont.continuousAt tendsto_inv_nat hd_lim
        fun n ↦ (hasDerivAt_id_div_sq_add_one (u n)).congr_of_eventuallyEq
          (Eventually.mono (Ioi_mem_nhds (inv_nat_pos n)) fun x hx ↦ by
            dsimp [φ₁, φ₂]; rw [abs_of_pos hx])
    have hneg1_mem : innerSL ℝ (-1 : ℝ) ∈ mordukhovichSubdiffReal (fun t : ℝ ↦ φ₁ t / φ₂ t) 0 :=
      mem_mordukhovichSubdiffReal_of_hasDerivAt_seq hquot_cont.continuousAt
        (by simpa only [neg_zero] using tendsto_inv_nat.neg) hd_lim.neg fun n ↦
          ((hasDerivAt_id_div_sq_add_one (-u n)).neg.congr_deriv
            (show -((1 - (-u n) ^ 2) / ((-u n) ^ 2 + 1) ^ 2) = -d n by
              dsimp [d, u]; ring)).congr_of_eventuallyEq
            (Eventually.mono (Iio_mem_nhds (neg_lt_zero.2 (inv_nat_pos n))) fun x hx ↦ by
              dsimp [φ₁, φ₂]; rw [abs_of_neg hx, neg_div])
    exact ⟨innerSL ℝ (1 : ℝ), h1_mem, innerSL ℝ (-1 : ℝ), hneg1_mem,
      innerSL_real_ne (by norm_num)⟩
  · refine ⟨mordukhovichSubdiffReal_div_subset_of_isLocallyLipschitzAt
      hψ_lip hψ_lip (by simp [ψ₂]), fun hsub ↦ ?_⟩
    have hquot_one : (fun t : ℝ ↦ ψ₁ t / ψ₂ t) = fun _ : ℝ ↦ 1 := by
      ext t; have hpos : 0 < 1 + |t| := by linarith [abs_nonneg t]
      simp [ψ₁, ψ₂, div_self hpos.ne']
    have h1_left : innerSL ℝ (1 : ℝ) ∈ mordukhovichSubdiffReal (fun t : ℝ ↦ ψ₂ 0 * ψ₁ t) 0 := by
      rw [show (fun t : ℝ ↦ ψ₂ 0 * ψ₁ t) = fun t : ℝ ↦ 1 + |t| by ext t; simp [ψ₁, ψ₂]]
      exact mem_mordukhovichSubdiffReal_of_hasDerivAt_seq
        (continuous_const.add continuous_abs).continuousAt tendsto_inv_nat tendsto_const_nhds
        fun n ↦ (hasDerivAt_abs_pos (inv_nat_pos n)).const_add 1
    have h1_right : innerSL ℝ (1 : ℝ) ∈ mordukhovichSubdiffReal (fun t : ℝ ↦ -ψ₁ 0 * ψ₂ t) 0 := by
      rw [show (fun t : ℝ ↦ -ψ₁ 0 * ψ₂ t) = fun t : ℝ ↦ -(1 + |t|) by ext t; simp [ψ₁, ψ₂]]
      exact mem_mordukhovichSubdiffReal_of_hasDerivAt_seq
        (continuous_const.add continuous_abs).neg.continuousAt
        (by simpa only [neg_zero] using tendsto_inv_nat.neg) tendsto_const_nhds fun n ↦ by
          convert ((hasDerivAt_abs_neg (neg_lt_zero.2 (inv_nat_pos n))).const_add 1).neg
            using 1; norm_num
    have h2_rhs : innerSL ℝ (2 : ℝ) ∈ ((ψ₂ 0) ^ 2)⁻¹ •
        (mordukhovichSubdiffReal (fun t : ℝ ↦ ψ₂ 0 * ψ₁ t) 0 +
          mordukhovichSubdiffReal (fun t : ℝ ↦ -ψ₁ 0 * ψ₂ t) 0) := by
      rw [show ((ψ₂ 0) ^ 2)⁻¹ = (1 : ℝ) by simp [ψ₂], one_smul]
      exact ⟨innerSL ℝ (1 : ℝ), h1_left, innerSL ℝ (1 : ℝ), h1_right,
        ContinuousLinearMap.ext fun _ ↦ by simp; ring⟩
    have hmem_lhs := hsub h2_rhs
    rw [hquot_one, mordukhovichSubdiffReal_const, mem_singleton_iff] at hmem_lhs
    exact innerSL_real_ne (by norm_num) (hmem_lhs.trans (map_zero (innerSL ℝ)).symm)

end Witnesses

end VariationalAnalysis
