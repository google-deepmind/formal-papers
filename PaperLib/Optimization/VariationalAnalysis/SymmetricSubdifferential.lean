/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Variational.ClarkeCalculus
public import PaperLib.Optimization.VariationalAnalysis.MordukhovichSubdiff
public import PaperLib.Optimization.VariationalAnalysis.NormalConeCalculus
public import PaperLib.Optimization.VariationalAnalysis.SecondOrderSubdifferential

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Primal $\varepsilon$-Normals, Hypographs, Upper and Symmetric Subdifferentials

This module establishes the first-order variational foundations for symmetric subdifferentiation:

1. **Primal $\varepsilon$-normals & finite-dimensional limiting normal cone equivalence**:
   `innerEpsNormalSet`, `innerEpsNormalSet_zero_eq`, `innerEpsNormalSet_mono`,
   `mem_innerLimitingNormalCone_iff_exists_epsNormalSet_seq`, and
   `mem_innerLimitingNormalCone_iff_exists_strictAnti_epsNormalSet_seq` for locally closed and
   closed sets in finite-dimensional real inner product spaces.
2. **Hypograph, upper subdifferential, and symmetric subdifferential**:
   `hypograph`, `hypographLinear`, `upperSubdiff`, `symmetricSubdiff`, `innerUpperSubdiff`,
   `innerSymmetricSubdiff`, epigraph/hypograph normal-cone identifications, sign reflection
   $\partial_S(-\varphi) = -\partial_S \varphi$, full scalar homogeneity, and Clarke convexification
   identities (`convexHull_innerSymmetricSubdiff_coe_eq_clarkeGradSubdiff`).
3. **Strict-inclusion witnesses**: concrete witnesses on `ℝ` (`t ↦ -|t|`) and
   `EuclideanSpace ℝ (Fin 2)` (`saddleCusp x = |x 0| - |x 1|`).

## Main declarations

- `VariationalAnalysis.innerEpsNormalSet`, `VariationalAnalysis.innerEpsNormalSet_zero_eq`,
  `VariationalAnalysis.mem_innerLimitingNormalCone_iff_exists_epsNormalSet_seq`,
  `VariationalAnalysis.mem_innerLimitingNormalCone_iff_exists_strictAnti_epsNormalSet_seq`.
- `VariationalAnalysis.hypograph`, `VariationalAnalysis.hypographLinear`,
  `VariationalAnalysis.upperSubdiff`, `VariationalAnalysis.symmetricSubdiff`,
  `VariationalAnalysis.innerUpperSubdiff`, `VariationalAnalysis.innerSymmetricSubdiff`,
  `VariationalAnalysis.mem_upperSubdiff_iff_hypographLinear_mem_limitingNormalCone`,
  `VariationalAnalysis.innerSymmetricSubdiff_neg`,
  `VariationalAnalysis.innerSymmetricSubdiff_coe_smul`,
  `VariationalAnalysis.convexHull_innerSymmetricSubdiff_coe_eq_clarkeGradSubdiff`.
- `VariationalAnalysis.innerFrechetSubdiff_neg_abs_zero`,
  `VariationalAnalysis.innerLimitingSubdiff_neg_abs_zero`,
  `VariationalAnalysis.innerUpperSubdiff_neg_abs_zero`,
  `VariationalAnalysis.innerSymmetricSubdiff_neg_abs_zero`,
  `VariationalAnalysis.saddleCusp`,
  `VariationalAnalysis.innerSymmetricSubdiff_saddleCusp_zero_strict_and_nonconvex`.

## References

* Nguyen Quang Huy, Do Sang Kim, Nguyen Van Tuyen, *Strong Second-Order Karush--Kuhn--Tucker
  Optimality Conditions for Vector Optimization*, arXiv:1612.00142 (2016) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped Topology NNReal Pointwise InnerProductSpace

namespace VariationalAnalysis

/-! ### Private Helpers -/

private lemma inv_nat_pos (k : ℕ) : (0 : ℝ) < (1 : ℝ) / ((k : ℝ) + 1) := by positivity

private lemma tendsto_inv_nat : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

private lemma hasFDerivAt_hyperboloid {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {x₀ z₀ : H} {β : ℝ} (hβ : 0 < β) :
    HasFDerivAt (fun z : H ↦ Real.sqrt (‖z - x₀‖ ^ 2 + β ^ 2))
      (innerSL ℝ ((Real.sqrt (‖z₀ - x₀‖ ^ 2 + β ^ 2))⁻¹ • (z₀ - x₀))) z₀ := by
  have hden : 0 < ‖z₀ - x₀‖ ^ 2 + β ^ 2 := by positivity
  refine ((Real.hasDerivAt_sqrt hden.ne').comp_hasFDerivAt z₀
    (((hasStrictFDerivAt_norm_sq (z₀ - x₀)).hasFDerivAt.comp z₀
      ((hasFDerivAt_id z₀).sub_const x₀)).add_const (β ^ 2))).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, smul_apply,
    innerSL_apply_apply, real_inner_smul_left, smul_eq_mul]; ring

private lemma norm_hyperboloid_grad_le_one {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {x₀ z₀ : H} {β : ℝ} (hβ : 0 < β) :
    ‖(Real.sqrt (‖z₀ - x₀‖ ^ 2 + β ^ 2))⁻¹ • (z₀ - x₀)‖ ≤ 1 := by
  have hθ : 0 < Real.sqrt (‖z₀ - x₀‖ ^ 2 + β ^ 2) := Real.sqrt_pos.2 (by positivity)
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hθ.le), inv_mul_le_iff₀ hθ, mul_one]
  exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le
    (Real.sqrt_le_sqrt (by linarith [sq_nonneg β]))

private lemma hasFDerivAt_mem_frechetSubdiff_coe {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℝ} {L : E →L[ℝ] ℝ} {x : E} (hf : HasFDerivAt f L x) :
    L ∈ frechetSubdiff (fun z ↦ (f z : EReal)) x := by
  rw [mem_frechetSubdiff_coe_iff]; intro ε hε
  filter_upwards [hf.isLittleO.bound hε] with y hy
  rw [Real.norm_eq_abs] at hy; linarith [(abs_le.1 hy).1]

private lemma frechetSubdiff_congr_of_eventuallyEq {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {f g : E → EReal} {x : E} (hfg : f =ᶠ[𝓝 x] g) :
    frechetSubdiff f x = frechetSubdiff g x := by
  ext ξ; simp only [mem_frechetSubdiff_iff, hfg.eq_of_nhds]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun _ _ ↦
    eventually_congr (hfg.mono fun _ hy ↦ by rw [hy])

private lemma limitingSubdiff_congr_of_eventuallyEq {E : Type*} [SeminormedAddCommGroup E]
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
  · exact frechetSubdiff_congr_of_eventuallyEq (eventually_nhds_iff.2
      ⟨s, hs_eq, hs_open, hN _ (Nat.le_add_left N n)⟩) ▸ hmem (n + N)
  · exact (hxab ▸ hval.comp (tendsto_add_atTop_nat N)).congr fun n ↦ by
      dsimp only [Function.comp_apply]; rw [hs_eq _ (hN _ (Nat.le_add_left N n))]

/-! ### Part 1: Primal $\varepsilon$-Normals and Finite-Dimensional Normal Cone Equivalence -/

section PrimalEpsNormal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The primal (Riesz-identified) $\varepsilon$-normal set to `S : Set H` at `x : H` in a real
inner product space. -/
noncomputable def innerEpsNormalSet (ε : ℝ) (S : Set H) (x : H) : Set H :=
  {z | innerSL ℝ z ∈ epsNormalSet ε S x}

/-- Definitional unfolding of `VariationalAnalysis.innerEpsNormalSet`. -/
theorem innerEpsNormalSet_def (ε : ℝ) (S : Set H) (x : H) :
    innerEpsNormalSet ε S x = {z | innerSL ℝ z ∈ epsNormalSet ε S x} := rfl

/-- Membership characterization for `VariationalAnalysis.innerEpsNormalSet`. -/
@[simp, grind =]
theorem mem_innerEpsNormalSet_iff {ε : ℝ} {S : Set H} {x z : H} :
    z ∈ innerEpsNormalSet ε S x ↔ innerSL ℝ z ∈ epsNormalSet ε S x := Iff.rfl

/-- Metric `ε`-`δ` characterization of `VariationalAnalysis.innerEpsNormalSet`. -/
theorem mem_innerEpsNormalSet_iff_exists_pos {ε : ℝ} {S : Set H} {x z : H} :
    z ∈ innerEpsNormalSet ε S x ↔
      0 ≤ ε ∧ x ∈ S ∧ ∀ η > (0 : ℝ), ∃ δ > (0 : ℝ),
        ∀ y ∈ S, ‖y - x‖ < δ → ⟪z, y - x⟫_ℝ ≤ (ε + η) * ‖y - x‖ := by
  rw [mem_innerEpsNormalSet_iff, mem_epsNormalSet_iff_exists_pos]; rfl

/-- At `ε = 0`, `innerEpsNormalSet 0 S x` equals `innerFrechetNormalCone S x`. -/
@[simp]
theorem innerEpsNormalSet_zero_eq (S : Set H) (x : H) :
    innerEpsNormalSet 0 S x = innerFrechetNormalCone S x := by
  ext z; simp [epsNormalSet_zero_eq_frechetNormalCone]

/-- Monotonicity of `innerEpsNormalSet` in the precision parameter `ε`. -/
theorem innerEpsNormalSet_mono {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) (S : Set H) (x : H) :
    innerEpsNormalSet ε₁ S x ⊆ innerEpsNormalSet ε₂ S x :=
  fun _ hz ↦ epsNormalSet_mono hε S x hz

/-- **Finite-dimensional $\varepsilon$-normal equivalence**: for a locally closed set `S` at `x`
(`∃ U ∈ 𝓝 x, IsClosed (S ∩ U)`), `z ∈ innerLimitingNormalCone S x` iff `z` is a limit of
`zSeq k ∈ innerEpsNormalSet (ε k) S (u k)` along `u k → x` in `S` and `0 < ε k → 0`. -/
theorem mem_innerLimitingNormalCone_iff_exists_epsNormalSet_seq [FiniteDimensional ℝ H]
    {S : Set H} {x z : H} (hS : ∃ U ∈ 𝓝 x, IsClosed (S ∩ U)) :
    z ∈ innerLimitingNormalCone S x ↔
      ∃ (u : ℕ → H) (ε : ℕ → ℝ) (zSeq : ℕ → H),
        (∀ k, u k ∈ S) ∧ Tendsto u atTop (𝓝 x) ∧ (∀ k, 0 < ε k) ∧ Tendsto ε atTop (𝓝 0) ∧
          (∀ k, zSeq k ∈ innerEpsNormalSet (ε k) S (u k)) ∧ Tendsto zSeq atTop (𝓝 z) := by
  constructor
  · intro hz
    rw [mem_innerLimitingNormalCone_iff_exists_seq] at hz
    rcases hz with ⟨u, w, huS, hu, hw, hwN⟩
    refine ⟨u, fun k ↦ (1 : ℝ) / ((k : ℝ) + 1), w, huS, hu, inv_nat_pos, tendsto_inv_nat,
      fun k ↦ innerEpsNormalSet_mono (inv_nat_pos k).le S (u k)
        (by simpa [innerEpsNormalSet_zero_eq] using hwN k), hw⟩
  · rintro ⟨u, ε, zSeq, huS, hu, hε_pos, hε0, hz_mem, hz_lim⟩
    obtain ⟨U, hU, hU_cl⟩ := hS
    obtain ⟨R, hR, hR_ball⟩ := Metric.mem_nhds_iff.1 hU
    have hcl_cb : IsClosed (S ∩ Metric.closedBall x (R / 2)) := by
      have heq : S ∩ Metric.closedBall x (R / 2) =
          (S ∩ U) ∩ Metric.closedBall x (R / 2) := by
        ext y; exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, hR_ball (Metric.closedBall_subset_ball
          (half_lt_self hR) h2)⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩⟩
      rw [heq]; exact hU_cl.inter Metric.isClosed_closedBall
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hu.eventually (Metric.ball_mem_nhds x (by positivity :
      0 < R / 4)))
    have hstep (n : ℕ) : ∃ y w : H, y ∈ S ∧ dist y (u (n + N)) < (1 : ℝ) / ((n : ℝ) + 1) ∧
        w ∈ innerFrechetNormalCone S y ∧ ‖w - zSeq (n + N)‖ ≤ 4 * ε (n + N) := by
      let x₀ := u (n + N); let z₀ := zSeq (n + N); let μ : ℝ := 2 * ε (n + N)
      have hμ : 0 < μ := mul_pos two_pos (hε_pos (n + N))
      obtain ⟨_, hx₀S, hδ_ex⟩ := mem_innerEpsNormalSet_iff_exists_pos.1 (hz_mem (n + N))
      obtain ⟨δ₁, hδ₁, hball⟩ := hδ_ex (ε (n + N)) (hε_pos (n + N))
      let r₀ : ℝ := min (min (R / 4) ((1 : ℝ) / ((n : ℝ) + 1))) (δ₁ / 2)
      have hr₀ : 0 < r₀ := lt_min (lt_min (by positivity) (inv_nat_pos n)) (half_pos hδ₁)
      have hcb_sub : Metric.closedBall x₀ r₀ ⊆ Metric.closedBall x (R / 2) := fun y hy ↦ by
        rw [Metric.mem_closedBall] at hy ⊢
        have hx₀B : dist x₀ x < R / 4 := hN (n + N) (Nat.le_add_left N n)
        linarith [dist_triangle y x₀ x, hy.trans ((min_le_left _ _).trans (min_le_left _ _))]
      let K : Set H := S ∩ Metric.closedBall x₀ r₀
      have hK_cpt : IsCompact K := by
        have heq : K = (S ∩ Metric.closedBall x (R / 2)) ∩ Metric.closedBall x₀ r₀ := by
          ext y; exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, hcb_sub h2⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩⟩
        rw [heq]
        exact (isCompact_closedBall x₀ r₀).of_isClosed_subset
          (hcl_cb.inter Metric.isClosed_closedBall) inter_subset_right
      let β : ℝ := min 1 ((μ * r₀) / (2 * (μ + 1)))
      have hβ : 0 < β := lt_min zero_lt_one (div_pos (mul_pos hμ hr₀) (by positivity))
      let θ : H → ℝ := fun y ↦ Real.sqrt (‖y - x₀‖ ^ 2 + β ^ 2)
      let ψ : H → ℝ := fun y ↦ -⟪z₀, y - x₀⟫_ℝ + 2 * μ * θ y
      have hψ_cont : Continuous ψ :=
        ((continuous_const.inner (continuous_id.sub continuous_const)).neg).add
          (continuous_const.mul ((((continuous_id.sub continuous_const).norm.pow 2).add
            continuous_const).sqrt))
      obtain ⟨y, hyK, hy_min⟩ := hK_cpt.exists_isMinOn
        ⟨x₀, hx₀S, Metric.mem_closedBall_self hr₀.le⟩ hψ_cont.continuousOn
      have hy_lt : ‖y - x₀‖ < r₀ := by
        have hmin0 := hy_min ⟨hx₀S, Metric.mem_closedBall_self hr₀.le⟩
        have hθ0 : θ x₀ = β := by simp [θ, Real.sqrt_sq hβ.le]
        have hθ_ge : ‖y - x₀‖ ≤ θ y := (Real.sqrt_sq (norm_nonneg _)).symm.trans_le
          (Real.sqrt_le_sqrt (by linarith [sq_nonneg β]))
        have hy_δ₁ : ‖y - x₀‖ < δ₁ := by
          have h1 : ‖y - x₀‖ ≤ r₀ := by simpa [dist_eq_norm] using Metric.mem_closedBall.1 hyK.2
          exact h1.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδ₁))
        have hε_bd := hball y hyK.1 hy_δ₁
        have hbd : μ * ‖y - x₀‖ ≤ 2 * μ * β := by
          dsimp [ψ] at hmin0; rw [sub_self, inner_zero_right, neg_zero, zero_add, hθ0] at hmin0
          nlinarith
        have hle : ‖y - x₀‖ ≤ 2 * β := (mul_le_mul_iff_right₀ hμ).1 (by linarith)
        refine hle.trans_lt (calc
          2 * β ≤ 2 * ((μ * r₀) / (2 * (μ + 1))) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) zero_le_two
          _ = r₀ * (μ / (μ + 1)) := by field_simp [show μ + 1 ≠ 0 by positivity]
          _ < r₀ := mul_lt_of_lt_one_right hr₀ ((div_lt_one (by positivity)).2 (by linarith)))
      let gθ : H := (θ y)⁻¹ • (y - x₀)
      let w : H := z₀ - (2 * μ) • gθ
      have hw_fderiv : HasFDerivAt ψ (innerSL ℝ (-w)) y := by
        have hlin : HasFDerivAt (fun q ↦ -⟪z₀, q - x₀⟫_ℝ) (-(innerSL ℝ z₀)) y :=
          (((innerSL ℝ z₀).hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const x₀)).neg).congr_fderiv
            (ContinuousLinearMap.ext fun v ↦ by simp)
        exact (hlin.add ((hasFDerivAt_hyperboloid hβ).const_mul (2 * μ))).congr_fderiv
          (ContinuousLinearMap.ext fun v ↦ by simp [w, gθ, θ]; ring)
      have hmin_on : IsLocalMinOn ψ S y := by
        rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff]
        filter_upwards [Metric.ball_mem_nhds y (sub_pos.2 hy_lt)] with p hpB hpS
        have hp_cb : p ∈ Metric.closedBall x₀ r₀ := Metric.mem_closedBall.2 <| by
          rw [dist_eq_norm]; rw [Metric.mem_ball, dist_eq_norm] at hpB
          linarith [norm_sub_le_norm_sub_add_norm_sub p y x₀]
        exact hy_min ⟨hpS, hp_cb⟩
      have hwN : w ∈ innerFrechetNormalCone S y := by
        have h1 := neg_mem_frechetNormalCone_of_isLocalMinOn_hasFDerivAt hyK.1 hmin_on hw_fderiv
        simpa using h1
      have hw_bd : ‖w - z₀‖ ≤ 4 * ε (n + N) := by
        rw [show w - z₀ = -((2 * μ) • gθ) by dsimp [w]; abel, norm_neg, norm_smul,
          Real.norm_of_nonneg (by positivity)]
        exact (mul_le_of_le_one_right (by positivity) (norm_hyperboloid_grad_le_one hβ)).trans_eq
          (by dsimp [μ]; ring)
      refine ⟨y, w, hyK.1, ?_, hwN, hw_bd⟩
      rw [dist_eq_norm]
      exact hy_lt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    choose y w hyS hyu hwN hw_bd using hstep
    have hy_lim : Tendsto y atTop (𝓝 x) := tendsto_iff_dist_tendsto_zero.2 <|
      squeeze_zero (fun _ ↦ dist_nonneg)
        (fun n ↦ (dist_triangle (y n) (u (n + N)) x).trans (add_le_add (hyu n).le le_rfl))
        (by simpa using tendsto_inv_nat.add (tendsto_iff_dist_tendsto_zero.1
          (hu.comp (tendsto_add_atTop_nat N))))
    have hw_lim : Tendsto w atTop (𝓝 z) := by
      have h1 : Tendsto (fun n ↦ 4 * ε (n + N)) atTop (𝓝 0) := by
        simpa using (hε0.comp (tendsto_add_atTop_nat N)).const_mul 4
      have h2 : Tendsto (fun n ↦ dist (zSeq (n + N)) z) atTop (𝓝 0) :=
        tendsto_iff_dist_tendsto_zero.1 (hz_lim.comp (tendsto_add_atTop_nat N))
      refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_)
        (by simpa using h1.add h2))
      have htri := dist_triangle (w n) (zSeq (n + N)) z
      have hw_d : dist (w n) (zSeq (n + N)) ≤ 4 * ε (n + N) := by
        rw [dist_eq_norm]; exact hw_bd n
      exact htri.trans (add_le_add hw_d le_rfl)
    exact mem_innerLimitingNormalCone_iff_exists_seq.2 ⟨y, w, hyS, hy_lim, hw_lim, hwN⟩

/-- Strict-decrease $\varepsilon_k \downarrow 0$ variant of
`VariationalAnalysis.mem_innerLimitingNormalCone_iff_exists_epsNormalSet_seq`. -/
theorem mem_innerLimitingNormalCone_iff_exists_strictAnti_epsNormalSet_seq [FiniteDimensional ℝ H]
    {S : Set H} {x z : H} (hS : ∃ U ∈ 𝓝 x, IsClosed (S ∩ U)) :
    z ∈ innerLimitingNormalCone S x ↔
      ∃ (u : ℕ → H) (ε : ℕ → ℝ) (zSeq : ℕ → H),
        (∀ k, u k ∈ S) ∧ Tendsto u atTop (𝓝 x) ∧ (∀ k, 0 < ε k) ∧ StrictAnti ε ∧
          Tendsto ε atTop (𝓝 0) ∧ (∀ k, zSeq k ∈ innerEpsNormalSet (ε k) S (u k)) ∧
          Tendsto zSeq atTop (𝓝 z) := by
  constructor
  · intro hz
    rw [mem_innerLimitingNormalCone_iff_exists_seq] at hz
    rcases hz with ⟨u, w, huS, hu, hw, hwN⟩
    have hanti : StrictAnti (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) :=
      strictAnti_nat_of_succ_lt fun k ↦
        one_div_lt_one_div_of_lt (by positivity) (by push_cast; linarith)
    refine ⟨u, fun k ↦ (1 : ℝ) / ((k : ℝ) + 1), w, huS, hu, inv_nat_pos, hanti, tendsto_inv_nat,
      fun k ↦ innerEpsNormalSet_mono (inv_nat_pos k).le S (u k)
        (by simpa [innerEpsNormalSet_zero_eq] using hwN k), hw⟩
  · rintro ⟨u, ε, zSeq, huS, hu, hε_pos, _, hε0, hz_mem, hz_lim⟩
    exact (mem_innerLimitingNormalCone_iff_exists_epsNormalSet_seq hS).2
      ⟨u, ε, zSeq, huS, hu, hε_pos, hε0, hz_mem, hz_lim⟩

/-- Closed-set specialization of
`VariationalAnalysis.mem_innerLimitingNormalCone_iff_exists_epsNormalSet_seq`. -/
theorem mem_innerLimitingNormalCone_iff_exists_epsNormalSet_seq_of_isClosed [FiniteDimensional ℝ H]
    {S : Set H} (hS : IsClosed S) {x z : H} :
    z ∈ innerLimitingNormalCone S x ↔
      ∃ (u : ℕ → H) (ε : ℕ → ℝ) (zSeq : ℕ → H),
        (∀ k, u k ∈ S) ∧ Tendsto u atTop (𝓝 x) ∧ (∀ k, 0 < ε k) ∧ Tendsto ε atTop (𝓝 0) ∧
          (∀ k, zSeq k ∈ innerEpsNormalSet (ε k) S (u k)) ∧ Tendsto zSeq atTop (𝓝 z) :=
  mem_innerLimitingNormalCone_iff_exists_epsNormalSet_seq ⟨Set.univ, univ_mem, by simpa⟩

end PrimalEpsNormal

/-! ### Part 2: Hypograph, Upper Subdifferential, and Symmetric Subdifferential -/

section HypographAndSubdiffs

/-- The hypograph `hypo φ = {(x, α) : E × ℝ | α ≤ φ x}` of `φ : E → EReal`. -/
def hypograph {E : Type*} (φ : E → EReal) : Set (E × ℝ) :=
  {p : E × ℝ | (p.2 : EReal) ≤ φ p.1}

/-- Definitional unfolding of `VariationalAnalysis.hypograph`. -/
theorem hypograph_def {E : Type*} (φ : E → EReal) :
    hypograph φ = {p : E × ℝ | (p.2 : EReal) ≤ φ p.1} := rfl

/-- Membership characterization for `VariationalAnalysis.hypograph`. -/
@[simp, grind =]
theorem mem_hypograph_iff {E : Type*} {φ : E → EReal} {p : E × ℝ} :
    p ∈ hypograph φ ↔ (p.2 : EReal) ≤ φ p.1 := Iff.rfl

/-- Epigraph–hypograph reflection equivalence: `(x, α) ∈ hypograph φ ↔ (x, -α) ∈ epigraph (-φ)`.
-/
theorem mem_hypograph_iff_neg_mem_epigraph {E : Type*} {φ : E → EReal} {x : E} {α : ℝ} :
    (x, α) ∈ hypograph φ ↔ (x, -α) ∈ epigraph (-φ) := by
  simp only [mem_hypograph_iff, mem_epigraph_iff, Pi.neg_apply, EReal.coe_neg]
  exact EReal.neg_le_neg_iff.symm

section Seminormed

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- The hypograph continuous linear functional `(u, t) ↦ -ξ u + t` on `E × ℝ`. -/
def hypographLinear (ξ : E →L[ℝ] ℝ) : (E × ℝ) →L[ℝ] ℝ :=
  -ξ.comp (.fst ℝ E ℝ) + .snd ℝ E ℝ

/-- Definitional unfolding of `VariationalAnalysis.hypographLinear`. -/
theorem hypographLinear_def (ξ : E →L[ℝ] ℝ) :
    hypographLinear ξ = -ξ.comp (.fst ℝ E ℝ) + .snd ℝ E ℝ := rfl

/-- Evaluating `VariationalAnalysis.hypographLinear` at `p : E × ℝ` yields `-ξ p.1 + p.2`. -/
@[simp, grind =]
theorem hypographLinear_apply (ξ : E →L[ℝ] ℝ) (p : E × ℝ) :
    hypographLinear ξ p = -ξ p.1 + p.2 := rfl

/-- The dual Mordukhovich upper subdifferential `∂⁺ φ(x) := {ξ | -ξ ∈ ∂(-φ)(x)}`. -/
def upperSubdiff (φ : E → EReal) (x : E) : Set (E →L[ℝ] ℝ) :=
  {ξ | -ξ ∈ limitingSubdiff (-φ) x}

/-- Definitional unfolding of `VariationalAnalysis.upperSubdiff`. -/
theorem upperSubdiff_def (φ : E → EReal) (x : E) :
    upperSubdiff φ x = {ξ | -ξ ∈ limitingSubdiff (-φ) x} := rfl

/-- Membership characterization for `VariationalAnalysis.upperSubdiff`. -/
@[simp, grind =]
theorem mem_upperSubdiff_iff {φ : E → EReal} {x : E} {ξ : E →L[ℝ] ℝ} :
    ξ ∈ upperSubdiff φ x ↔ -ξ ∈ limitingSubdiff (-φ) x := Iff.rfl

/-- The dual Mordukhovich symmetric subdifferential `∂_S φ(x) := ∂φ(x) ∪ ∂⁺φ(x)`. -/
def symmetricSubdiff (φ : E → EReal) (x : E) : Set (E →L[ℝ] ℝ) :=
  limitingSubdiff φ x ∪ upperSubdiff φ x

/-- Definitional unfolding of `VariationalAnalysis.symmetricSubdiff`. -/
theorem symmetricSubdiff_def (φ : E → EReal) (x : E) :
    symmetricSubdiff φ x = limitingSubdiff φ x ∪ upperSubdiff φ x := rfl

/-- Membership characterization for `VariationalAnalysis.symmetricSubdiff`. -/
@[simp, grind =]
theorem mem_symmetricSubdiff_iff {φ : E → EReal} {x : E} {ξ : E →L[ℝ] ℝ} :
    ξ ∈ symmetricSubdiff φ x ↔ ξ ∈ limitingSubdiff φ x ∨ ξ ∈ upperSubdiff φ x := Iff.rfl

/-- Where `φ x = ⊥`, `upperSubdiff φ x` is empty. -/
theorem upperSubdiff_eq_empty_of_eq_bot {φ : E → EReal} {x : E} (hx : φ x = ⊥) :
    upperSubdiff φ x = ∅ := by
  ext ξ; simp [mem_upperSubdiff_iff, limitingSubdiff_eq_empty_of_eq_top (by simp [hx] : (-φ) x = ⊤)]

/-- Where `φ x = ⊤`, `upperSubdiff φ x` is empty. -/
theorem upperSubdiff_eq_empty_of_eq_top {φ : E → EReal} {x : E} (hx : φ x = ⊤) :
    upperSubdiff φ x = ∅ := by
  ext ξ; simp [mem_upperSubdiff_iff, limitingSubdiff_eq_empty_of_eq_bot (by simp [hx] : (-φ) x = ⊥)]

/-- Where `φ x = ⊥`, `symmetricSubdiff φ x` is empty. -/
theorem symmetricSubdiff_eq_empty_of_eq_bot {φ : E → EReal} {x : E} (hx : φ x = ⊥) :
    symmetricSubdiff φ x = ∅ := by
  rw [symmetricSubdiff_def, limitingSubdiff_eq_empty_of_eq_bot hx,
    upperSubdiff_eq_empty_of_eq_bot hx, union_self]

/-- Where `φ x = ⊤`, `symmetricSubdiff φ x` is empty. -/
theorem symmetricSubdiff_eq_empty_of_eq_top {φ : E → EReal} {x : E} (hx : φ x = ⊤) :
    symmetricSubdiff φ x = ∅ := by
  rw [symmetricSubdiff_def, limitingSubdiff_eq_empty_of_eq_top hx,
    upperSubdiff_eq_empty_of_eq_top hx, union_self]

/-- At every point `x : E`, `upperSubdiff φ x` is norm-closed in `E →L[ℝ] ℝ`. -/
theorem isClosed_upperSubdiff (φ : E → EReal) (x : E) : IsClosed (upperSubdiff φ x) :=
  (isClosed_limitingSubdiff (-φ) x).preimage continuous_neg

/-- At every point `x : E`, `symmetricSubdiff φ x` is norm-closed in `E →L[ℝ] ℝ`. -/
theorem isClosed_symmetricSubdiff (φ : E → EReal) (x : E) : IsClosed (symmetricSubdiff φ x) :=
  (isClosed_limitingSubdiff φ x).union (isClosed_upperSubdiff φ x)

end Seminormed

section NormedHypo

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Hypograph limiting normal-cone characterization of `upperSubdiff`**: when `φ x = (r : EReal)`,
`ξ ∈ upperSubdiff φ x ↔ hypographLinear ξ ∈ limitingNormalCone (hypograph φ) (x, r)`. -/
theorem mem_upperSubdiff_iff_hypographLinear_mem_limitingNormalCone {φ : E → EReal} {x : E}
    {r : ℝ} {ξ : E →L[ℝ] ℝ} (hr : φ x = (r : EReal)) :
    ξ ∈ upperSubdiff φ x ↔ hypographLinear ξ ∈ limitingNormalCone (hypograph φ) (x, r) := by
  let J : (E × ℝ) ≃L[ℝ] (E × ℝ) :=
    { toFun := fun p ↦ (p.1, -p.2)
      invFun := fun p ↦ (p.1, -p.2)
      left_inv := fun ⟨_, _⟩ ↦ by simp
      right_inv := fun ⟨_, _⟩ ↦ by simp
      map_add' := fun ⟨_, _⟩ ⟨_, _⟩ ↦ Prod.ext rfl (neg_add _ _)
      map_smul' := fun _ ⟨_, _⟩ ↦ Prod.ext rfl (smul_neg _ _).symm
      continuous_toFun := continuous_fst.prodMk continuous_snd.neg
      continuous_invFun := continuous_fst.prodMk continuous_snd.neg }
  have hpre : hypograph φ = J ⁻¹' epigraph (-φ) := by
    ext ⟨u, α⟩; exact mem_hypograph_iff_neg_mem_epigraph
  have hcomp : (hypographLinear ξ).comp (J.symm : (E × ℝ) →L[ℝ] (E × ℝ)) =
      epigraphLinear (-ξ) := by
    refine ContinuousLinearMap.ext fun ⟨u, α⟩ ↦ ?_
    change hypographLinear ξ (u, -α) = epigraphLinear (-ξ) (u, α)
    simp [hypographLinear_apply, epigraphLinear_apply]; ring
  have hneg : (-φ) x = ((-r : ℝ) : EReal) := by simp [hr]
  rw [mem_upperSubdiff_iff, mem_limitingSubdiff_iff_epigraphLinear_mem_limitingNormalCone hneg,
    hpre, mem_limitingNormalCone_preimage_iff J, hcomp]
  rfl

end NormedHypo

section InnerSymmetric

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The primal (Riesz-identified) Mordukhovich upper subdifferential of `φ : H → EReal` at `x : H`.
-/
def innerUpperSubdiff (φ : H → EReal) (x : H) : Set H :=
  {g | innerSL ℝ g ∈ upperSubdiff φ x}

/-- Definitional unfolding of `VariationalAnalysis.innerUpperSubdiff`. -/
theorem innerUpperSubdiff_def (φ : H → EReal) (x : H) :
    innerUpperSubdiff φ x = {g | innerSL ℝ g ∈ upperSubdiff φ x} := rfl

/-- Membership characterization for `VariationalAnalysis.innerUpperSubdiff`. -/
@[simp, grind =]
theorem mem_innerUpperSubdiff_iff {φ : H → EReal} {x g : H} :
    g ∈ innerUpperSubdiff φ x ↔ innerSL ℝ g ∈ upperSubdiff φ x := Iff.rfl

/-- Primal reflection characterization of `innerUpperSubdiff`:
`g ∈ innerUpperSubdiff φ x ↔ -g ∈ innerLimitingSubdiff (-φ) x`. -/
theorem mem_innerUpperSubdiff_iff_neg_mem_innerLimitingSubdiff {φ : H → EReal} {x g : H} :
    g ∈ innerUpperSubdiff φ x ↔ -g ∈ innerLimitingSubdiff (-φ) x := by
  rw [mem_innerUpperSubdiff_iff, mem_upperSubdiff_iff, mem_innerLimitingSubdiff_iff, map_neg]

/-- The primal (Riesz-identified) Mordukhovich symmetric subdifferential
`∂_S φ(x) := ∂φ(x) ∪ ∂⁺φ(x)`. -/
def innerSymmetricSubdiff (φ : H → EReal) (x : H) : Set H :=
  innerLimitingSubdiff φ x ∪ innerUpperSubdiff φ x

/-- Definitional unfolding of `VariationalAnalysis.innerSymmetricSubdiff`. -/
theorem innerSymmetricSubdiff_def (φ : H → EReal) (x : H) :
    innerSymmetricSubdiff φ x = innerLimitingSubdiff φ x ∪ innerUpperSubdiff φ x := rfl

/-- Membership characterization for `VariationalAnalysis.innerSymmetricSubdiff`. -/
@[simp, grind =]
theorem mem_innerSymmetricSubdiff_iff {φ : H → EReal} {x g : H} :
    g ∈ innerSymmetricSubdiff φ x ↔
      g ∈ innerLimitingSubdiff φ x ∨ g ∈ innerUpperSubdiff φ x := Iff.rfl

/-- Inclusion of `innerLimitingSubdiff` into `innerSymmetricSubdiff`. -/
theorem innerLimitingSubdiff_subset_innerSymmetricSubdiff (φ : H → EReal) (x : H) :
    innerLimitingSubdiff φ x ⊆ innerSymmetricSubdiff φ x :=
  Set.subset_union_left

/-- Inclusion of `innerUpperSubdiff` into `innerSymmetricSubdiff`. -/
theorem innerUpperSubdiff_subset_innerSymmetricSubdiff (φ : H → EReal) (x : H) :
    innerUpperSubdiff φ x ⊆ innerSymmetricSubdiff φ x :=
  Set.subset_union_right

/-- Where `φ x = ⊥`, `innerUpperSubdiff φ x` is empty. -/
theorem innerUpperSubdiff_eq_empty_of_eq_bot {φ : H → EReal} {x : H} (hx : φ x = ⊥) :
    innerUpperSubdiff φ x = ∅ := by
  ext g; simp [mem_innerUpperSubdiff_iff, upperSubdiff_eq_empty_of_eq_bot hx]

/-- Where `φ x = ⊤`, `innerUpperSubdiff φ x` is empty. -/
theorem innerUpperSubdiff_eq_empty_of_eq_top {φ : H → EReal} {x : H} (hx : φ x = ⊤) :
    innerUpperSubdiff φ x = ∅ := by
  ext g; simp [mem_innerUpperSubdiff_iff, upperSubdiff_eq_empty_of_eq_top hx]

/-- Where `φ x = ⊥`, `innerSymmetricSubdiff φ x` is empty. -/
theorem innerSymmetricSubdiff_eq_empty_of_eq_bot {φ : H → EReal} {x : H} (hx : φ x = ⊥) :
    innerSymmetricSubdiff φ x = ∅ := by
  ext g; simp [mem_innerSymmetricSubdiff_iff, limitingSubdiff_eq_empty_of_eq_bot hx,
    upperSubdiff_eq_empty_of_eq_bot hx]

/-- Where `φ x = ⊤`, `innerSymmetricSubdiff φ x` is empty. -/
theorem innerSymmetricSubdiff_eq_empty_of_eq_top {φ : H → EReal} {x : H} (hx : φ x = ⊤) :
    innerSymmetricSubdiff φ x = ∅ := by
  ext g; simp [mem_innerSymmetricSubdiff_iff, limitingSubdiff_eq_empty_of_eq_top hx,
    upperSubdiff_eq_empty_of_eq_top hx]

/-- At every point `x : H`, `innerUpperSubdiff φ x` is norm-closed in `H`. -/
theorem isClosed_innerUpperSubdiff (φ : H → EReal) (x : H) :
    IsClosed (innerUpperSubdiff φ x) :=
  (isClosed_upperSubdiff φ x).preimage (innerSL ℝ).continuous

/-- At every point `x : H`, `innerSymmetricSubdiff φ x` is norm-closed in `H`. -/
theorem isClosed_innerSymmetricSubdiff (φ : H → EReal) (x : H) :
    IsClosed (innerSymmetricSubdiff φ x) :=
  (isClosed_innerLimitingSubdiff φ x).union (isClosed_innerUpperSubdiff φ x)

/-- Localization of `innerSymmetricSubdiff` under eventual equality near `x`. -/
theorem innerSymmetricSubdiff_congr_nhds {φ₁ φ₂ : H → EReal} {x : H} (hφ : φ₁ =ᶠ[𝓝 x] φ₂) :
    innerSymmetricSubdiff φ₁ x = innerSymmetricSubdiff φ₂ x := by
  have hneg : -φ₁ =ᶠ[𝓝 x] -φ₂ := hφ.mono fun y hy ↦ by simp [hy]
  ext g
  simp only [mem_innerSymmetricSubdiff_iff, mem_innerLimitingSubdiff_iff,
    mem_innerUpperSubdiff_iff_neg_mem_innerLimitingSubdiff,
    limitingSubdiff_congr_of_eventuallyEq hφ, limitingSubdiff_congr_of_eventuallyEq hneg]

/-- Sign reflection symmetry: `innerSymmetricSubdiff (-φ) x = -innerSymmetricSubdiff φ x`. -/
theorem innerSymmetricSubdiff_neg (φ : H → EReal) (x : H) :
    innerSymmetricSubdiff (-φ) x = -innerSymmetricSubdiff φ x := by
  ext g
  simp only [mem_innerSymmetricSubdiff_iff, Set.mem_neg,
    mem_innerUpperSubdiff_iff_neg_mem_innerLimitingSubdiff, neg_neg]
  exact or_comm

/-- Primal hypograph normal-cone characterization of `innerUpperSubdiff` when `φ x = r`. -/
theorem mem_innerUpperSubdiff_iff_hypographLinear_mem_limitingNormalCone {φ : H → EReal} {x g : H}
    {r : ℝ} (hr : φ x = (r : EReal)) :
    g ∈ innerUpperSubdiff φ x ↔
      hypographLinear (innerSL ℝ g) ∈ limitingNormalCone (hypograph φ) (x, r) :=
  mem_upperSubdiff_iff_hypographLinear_mem_limitingNormalCone hr

/-- Hilbert $L^2$-product normal-cone characterization of `innerLimitingSubdiff`:
`g ∈ innerLimitingSubdiff φ x` iff `(g, -1) ∈ innerLimitingNormalCone (WithLp.ofLp ⁻¹' epigraph φ)
(WithLp.toLp 2 (x, r))` when `φ x = (r : EReal)`. -/
theorem mem_innerLimitingSubdiff_iff_mem_innerLimitingNormalCone_epigraph {φ : H → EReal}
    {x g : H} {r : ℝ} (hr : φ x = (r : EReal)) :
    g ∈ innerLimitingSubdiff φ x ↔
      WithLp.toLp 2 (g, (-1 : ℝ)) ∈
        innerLimitingNormalCone (WithLp.ofLp ⁻¹' epigraph φ) (WithLp.toLp 2 (x, r)) := by
  let e : WithLp 2 (H × ℝ) ≃L[ℝ] (H × ℝ) := WithLp.prodContinuousLinearEquiv 2 ℝ H ℝ
  have hcomp : (innerSL ℝ (WithLp.toLp 2 (g, (-1 : ℝ)))).comp (e.symm : (H × ℝ) →L[ℝ] _) =
      epigraphLinear (innerSL ℝ g) := by
    refine ContinuousLinearMap.ext fun ⟨u, α⟩ ↦ ?_
    simp [e, WithLp.prod_inner_apply, epigraphLinear_apply]; ring
  rw [mem_innerLimitingNormalCone_iff]
  change g ∈ innerLimitingSubdiff φ x ↔
    _ ∈ limitingNormalCone (e ⁻¹' epigraph φ) (WithLp.toLp 2 (x, r))
  rw [mem_limitingNormalCone_preimage_iff e,
    show e (WithLp.toLp 2 (x, r)) = (x, r) from rfl, hcomp,
    ← mem_limitingSubdiff_iff_epigraphLinear_mem_limitingNormalCone hr]
  rfl

/-- Hilbert $L^2$-product normal-cone characterization of `innerUpperSubdiff`:
`g ∈ innerUpperSubdiff φ x` iff `(-g, 1) ∈ innerLimitingNormalCone (WithLp.ofLp ⁻¹' hypograph φ)
(WithLp.toLp 2 (x, r))` when `φ x = (r : EReal)`. -/
theorem mem_innerUpperSubdiff_iff_mem_innerLimitingNormalCone_hypograph {φ : H → EReal}
    {x g : H} {r : ℝ} (hr : φ x = (r : EReal)) :
    g ∈ innerUpperSubdiff φ x ↔
      WithLp.toLp 2 (-g, (1 : ℝ)) ∈
        innerLimitingNormalCone (WithLp.ofLp ⁻¹' hypograph φ) (WithLp.toLp 2 (x, r)) := by
  let e : WithLp 2 (H × ℝ) ≃L[ℝ] (H × ℝ) := WithLp.prodContinuousLinearEquiv 2 ℝ H ℝ
  have hcomp : (innerSL ℝ (WithLp.toLp 2 (-g, (1 : ℝ)))).comp (e.symm : (H × ℝ) →L[ℝ] _) =
      hypographLinear (innerSL ℝ g) := by
    refine ContinuousLinearMap.ext fun ⟨u, α⟩ ↦ ?_
    simp [e, WithLp.prod_inner_apply, hypographLinear_apply]
  rw [mem_innerLimitingNormalCone_iff]
  change g ∈ innerUpperSubdiff φ x ↔
    _ ∈ limitingNormalCone (e ⁻¹' hypograph φ) (WithLp.toLp 2 (x, r))
  rw [mem_limitingNormalCone_preimage_iff e,
    show e (WithLp.toLp 2 (x, r)) = (x, r) from rfl, hcomp,
    ← mem_upperSubdiff_iff_hypographLinear_mem_limitingNormalCone hr]
  rfl

end InnerSymmetric

/-! ### Scalar Homogeneity and Clarke Convexification Chain -/

section HomogeneityAndClarke

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma frechetSubdiff_coe_smul_pos {f : H → ℝ} {c : ℝ} (hc : 0 < c) (x : H) :
    frechetSubdiff (fun y ↦ ((c * f y : ℝ) : EReal)) x =
      c • frechetSubdiff (fun y ↦ (f y : EReal)) x := by
  ext ξ
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hc.ne', mem_frechetSubdiff_coe_iff,
    mem_frechetSubdiff_coe_iff]
  constructor <;> intro h ε hε
  · filter_upwards [h (c * ε) (mul_pos hc hε)] with y hy
    have hmul := mul_le_mul_of_nonneg_left hy (inv_pos.2 hc).le
    have heq1 : c⁻¹ * (c * f x + ξ (y - x) - c * ε * ‖y - x‖) =
        f x + (c⁻¹ • ξ) (y - x) - ε * ‖y - x‖ := by
      simp only [smul_apply, smul_eq_mul]; field_simp [hc.ne']
    linarith [show c⁻¹ * (c * f y) = f y by field_simp [hc.ne']]
  · filter_upwards [h (ε / c) (div_pos hε hc)] with y hy
    have hmul := mul_le_mul_of_nonneg_left hy hc.le
    have heq1 : c * (f x + (c⁻¹ • ξ) (y - x) - (ε / c) * ‖y - x‖) =
        c * f x + ξ (y - x) - ε * ‖y - x‖ := by
      simp only [smul_apply, smul_eq_mul]; field_simp [hc.ne']
    linarith

lemma innerLimitingSubdiff_coe_smul_pos {f : H → ℝ} {c : ℝ} (hc : 0 < c) (x : H) :
    innerLimitingSubdiff (fun y ↦ ((c * f y : ℝ) : EReal)) x =
      c • innerLimitingSubdiff (fun y ↦ (f y : EReal)) x := by
  ext g
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hc.ne', mem_innerLimitingSubdiff_iff,
    mem_innerLimitingSubdiff_iff, mem_limitingSubdiff_iff, mem_limitingSubdiff_iff]
  simp only [ne_eq, EReal.coe_ne_bot, not_false_eq_true, EReal.coe_ne_top, EReal.toReal_coe,
    true_and, map_smul]
  constructor
  · rintro ⟨u, η, hmem, hu, hval, hη⟩
    refine ⟨u, fun n ↦ c⁻¹ • η n, fun n ↦ ?_, hu, ?_, hη.const_smul c⁻¹⟩
    · have hmn := hmem n
      rw [frechetSubdiff_coe_smul_pos hc (u n)] at hmn
      obtain ⟨ζ, hζ, hζeq⟩ := hmn
      simpa [← hζeq, hc.ne'] using hζ
    · have h1 : Tendsto (fun n ↦ c⁻¹ * (c * f (u n))) atTop (𝓝 (c⁻¹ * (c * f x))) :=
        hval.const_mul c⁻¹
      simpa [hc.ne'] using h1
  · rintro ⟨u, η, hmem, hu, hval, hη⟩
    refine ⟨u, fun n ↦ c • η n, fun n ↦ by
      rw [frechetSubdiff_coe_smul_pos hc (u n)]; exact ⟨η n, hmem n, rfl⟩,
      hu, hval.const_mul c, ?_⟩
    simpa [smul_smul, hc.ne'] using hη.const_smul c

/-- Nonzero real scalar homogeneity of `innerSymmetricSubdiff` (without Lipschitz or
dimensionality assumptions). -/
theorem innerSymmetricSubdiff_coe_smul_of_ne_zero {f : H → ℝ} {c : ℝ} (hc : c ≠ 0) (x : H) :
    innerSymmetricSubdiff (fun y ↦ ((c * f y : ℝ) : EReal)) x =
      c • innerSymmetricSubdiff (fun y ↦ (f y : EReal)) x := by
  have hpos_rule : ∀ {a : ℝ}, 0 < a →
      innerSymmetricSubdiff (fun y ↦ ((a * f y : ℝ) : EReal)) x =
        a • innerSymmetricSubdiff (fun y ↦ (f y : EReal)) x := fun {a} ha ↦ by
    have h1 := innerLimitingSubdiff_coe_smul_pos (f := f) ha x
    have h2 := innerLimitingSubdiff_coe_smul_pos (f := fun y ↦ -f y) ha x
    have hneg_fun : (fun y ↦ ((-f y : ℝ) : EReal)) = -fun y ↦ (f y : EReal) := by
      ext y; simp [EReal.coe_neg]
    have hneg_fun_a : (fun y ↦ ((a * -f y : ℝ) : EReal)) =
        -fun y ↦ ((a * f y : ℝ) : EReal) := by
      ext y; simp [mul_neg, EReal.coe_neg]
    ext g
    simp only [mem_innerSymmetricSubdiff_iff, Set.mem_smul_set_iff_inv_smul_mem₀ ha.ne',
      mem_innerUpperSubdiff_iff_neg_mem_innerLimitingSubdiff]
    have hg1 : g ∈ innerLimitingSubdiff (fun y ↦ ((a * f y : ℝ) : EReal)) x ↔
        a⁻¹ • g ∈ innerLimitingSubdiff (fun y ↦ (f y : EReal)) x := by
      rw [h1, Set.mem_smul_set_iff_inv_smul_mem₀ ha.ne']
    have hg2 : -g ∈ innerLimitingSubdiff (-fun y ↦ ((a * f y : ℝ) : EReal)) x ↔
        -(a⁻¹ • g) ∈ innerLimitingSubdiff (-fun y ↦ (f y : EReal)) x := by
      rw [← hneg_fun_a, h2, ← hneg_fun, Set.mem_smul_set_iff_inv_smul_mem₀ ha.ne', smul_neg]
    rw [hg1, hg2]
  rcases lt_or_gt_of_ne hc with hc_neg | hc_pos
  · have hpos : 0 < -c := neg_pos.2 hc_neg
    have hfun : (fun y ↦ ((c * f y : ℝ) : EReal)) =
        -fun y ↦ (((-c) * f y : ℝ) : EReal) := by
      ext y; simp [neg_mul, EReal.coe_neg]
    rw [hfun, innerSymmetricSubdiff_neg, hpos_rule hpos]
    ext g
    simp only [Set.mem_neg, Set.mem_smul_set_iff_inv_smul_mem₀ hpos.ne',
      Set.mem_smul_set_iff_inv_smul_mem₀ hc]
    simp [inv_neg, smul_neg]
  · exact hpos_rule hc_pos

/-- Inclusion `innerSymmetricSubdiff (f · : EReal) x ⊆ clarkeGradSubdiff f x` for a locally
Lipschitz function `f : H → ℝ` on a real inner product space. -/
theorem innerSymmetricSubdiff_coe_subset_clarkeGradSubdiff {f : H → ℝ} {x : H}
    (hf : IsLocallyLipschitzAt f x) :
    innerSymmetricSubdiff (fun y ↦ (f y : EReal)) x ⊆ clarkeGradSubdiff f x := by
  have hlim_sub : ∀ {g₀ : H → ℝ}, IsLocallyLipschitzAt g₀ x →
      innerLimitingSubdiff (fun y ↦ (g₀ y : EReal)) x ⊆ clarkeGradSubdiff g₀ x := by
    intro g₀ hg₀ v ⟨_, _, u, η, hmem, hu, _, hη⟩
    have hsub : ∀ n, η n ∈ clarkeSubdiff g₀ (u n) := fun n ↦
      frechetSubdiff_coe_subset_clarkeSubdiff g₀ (u n) (hmem n)
    exact mem_clarkeSubdiff_of_tendsto hg₀ hu hsub hη
  rintro v (hv | hv)
  · exact hlim_sub hf hv
  · rw [mem_innerUpperSubdiff_iff_neg_mem_innerLimitingSubdiff] at hv
    have hv' : -v ∈ innerLimitingSubdiff (fun y ↦ ((-f y : ℝ) : EReal)) x := by
      simpa [EReal.coe_neg] using hv
    have hcl := hlim_sub hf.neg hv'
    change -v ∈ clarkeGradSubdiff (-f) x at hcl
    rwa [clarkeGradSubdiff_neg, Set.mem_neg, neg_neg] at hcl

/-- Finite-dimensional convex hull identity: for locally Lipschitz `f : H → ℝ`,
`convexHull ℝ (innerSymmetricSubdiff (f · : EReal) x) = clarkeGradSubdiff f x`. -/
theorem convexHull_innerSymmetricSubdiff_coe_eq_clarkeGradSubdiff [FiniteDimensional ℝ H]
    {f : H → ℝ} {x : H} (hf : IsLocallyLipschitzAt f x) :
    convexHull ℝ (innerSymmetricSubdiff (fun y ↦ (f y : EReal)) x) = clarkeGradSubdiff f x := by
  refine Subset.antisymm
    (convexHull_min (innerSymmetricSubdiff_coe_subset_clarkeGradSubdiff hf)
      (convex_clarkeGradSubdiff f x)) ?_
  rw [clarkeGradSubdiff_eq_convexHull_innerLimitingSubdiff hf]
  exact convexHull_mono (innerLimitingSubdiff_subset_innerSymmetricSubdiff _ x)

/-- Finite-dimensional closed convex hull identity: for locally Lipschitz `f : H → ℝ`,
`closure (convexHull ℝ (innerSymmetricSubdiff (f · : EReal) x)) = clarkeGradSubdiff f x`. -/
theorem closure_convexHull_innerSymmetricSubdiff_coe_eq_clarkeGradSubdiff [FiniteDimensional ℝ H]
    {f : H → ℝ} {x : H} (hf : IsLocallyLipschitzAt f x) :
    closure (convexHull ℝ (innerSymmetricSubdiff (fun y ↦ (f y : EReal)) x)) =
      clarkeGradSubdiff f x := by
  rw [convexHull_innerSymmetricSubdiff_coe_eq_clarkeGradSubdiff hf,
    (isClosed_clarkeGradSubdiff f x).closure_eq]

/-- Nonemptiness of `innerSymmetricSubdiff (f · : EReal) x` for locally Lipschitz `f : H → ℝ` on
finite-dimensional `H`. -/
theorem nonempty_innerSymmetricSubdiff_coe [FiniteDimensional ℝ H] {f : H → ℝ} {x : H}
    (hf : IsLocallyLipschitzAt f x) :
    (innerSymmetricSubdiff (fun y ↦ (f y : EReal)) x).Nonempty := by
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty] at hne
  have hcl : (clarkeGradSubdiff f x).Nonempty := hf.nonempty_clarkeGradSubdiff
  rw [← convexHull_innerSymmetricSubdiff_coe_eq_clarkeGradSubdiff hf, hne, convexHull_empty] at hcl
  exact Set.not_nonempty_empty hcl

/-- Full real scalar homogeneity of `innerSymmetricSubdiff (f · : EReal)` for ALL `c : ℝ` when `H`
is finite-dimensional and `f` is locally Lipschitz at `x`. -/
theorem innerSymmetricSubdiff_coe_smul [FiniteDimensional ℝ H] {f : H → ℝ} {x : H}
    (hf : IsLocallyLipschitzAt f x) (c : ℝ) :
    innerSymmetricSubdiff (fun y ↦ ((c * f y : ℝ) : EReal)) x =
      c • innerSymmetricSubdiff (fun y ↦ (f y : EReal)) x := by
  rcases eq_or_ne c 0 with rfl | hc
  · have hzero : innerSymmetricSubdiff (fun _ : H ↦ ((0 : ℝ) : EReal)) x = {(0 : H)} := by
      have hst : HasStrictFDerivAt (fun _ : H ↦ (0 : ℝ)) (innerSL ℝ (0 : H)) x := by
        rw [map_zero]; exact hasStrictFDerivAt_const (0 : ℝ) x
      have hst_neg : HasStrictFDerivAt (fun _ : H ↦ -(0 : ℝ)) (innerSL ℝ (0 : H)) x := by
        simpa using hst
      ext g
      simp only [mem_innerSymmetricSubdiff_iff,
        mem_innerUpperSubdiff_iff_neg_mem_innerLimitingSubdiff]
      rw [innerLimitingSubdiff_coe_eq_singleton_of_hasStrictFDerivAt hst,
        show -(fun _ : H ↦ ((0 : ℝ) : EReal)) = fun _ ↦ ((-(0 : ℝ) : ℝ) : EReal) by
          ext _; simp,
        innerLimitingSubdiff_coe_eq_singleton_of_hasStrictFDerivAt hst_neg]
      simp
    simp only [zero_mul, zero_smul_set (nonempty_innerSymmetricSubdiff_coe hf)]
    exact hzero
  · exact innerSymmetricSubdiff_coe_smul_of_ne_zero hc x

end HomogeneityAndClarke

/-! ### Part 3: Strict-Inclusion Witnesses on `ℝ` and `ℝ²` -/

section FirstOrderWitnesses

/-- Primal Fréchet subdifferential of `t ↦ -|t|` on `ℝ` at `0` is empty. -/
theorem innerFrechetSubdiff_neg_abs_zero :
    innerFrechetSubdiff (fun t : ℝ ↦ ((-|t| : ℝ) : EReal)) 0 = ∅ := by
  ext g
  refine ⟨fun hg ↦ ?_, False.elim⟩
  rw [mem_innerFrechetSubdiff_iff, mem_frechetSubdiff_coe_iff] at hg
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (hg (1 / 2) (by norm_num))
  let h : ℝ := δ / 2
  have hh_pos : 0 < h := half_pos hδ
  have h1 := hball (y := h) (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hh_pos]; exact half_lt_self hδ)
  have h2 := hball (y := -h) (by
    rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos hh_pos]; exact half_lt_self hδ)
  simp only [abs_zero, neg_zero, zero_add, sub_zero, Real.norm_eq_abs, abs_of_pos hh_pos,
    abs_neg, innerSL_apply_apply, RCLike.inner_apply, conj_trivial] at h1 h2
  have h1' : h * g - (1 / 2 : ℝ) * h ≤ -h := h1
  have h2' : -h * g - (1 / 2 : ℝ) * h ≤ -h := h2
  linarith

/-- Primal limiting subdifferential of `t ↦ -|t|` on `ℝ` at `0` equals `{-1, 1}`. -/
theorem innerLimitingSubdiff_neg_abs_zero :
    innerLimitingSubdiff (fun t : ℝ ↦ ((-|t| : ℝ) : EReal)) 0 = {(-1 : ℝ), 1} := by
  refine Set.Subset.antisymm ?_ ?_
  · intro g hg
    rw [mem_innerLimitingSubdiff_iff_exists_seq] at hg
    rcases hg with ⟨_, _, u, d, hmem, hu, _, hd⟩
    have h_ev : ∀ᶠ n in atTop, d n = -1 ∨ d n = 1 := by
      have h_ne0 : ∀ n, u n ≠ 0 := fun n hn0 ↦ by
        have h0 := hmem n; rw [hn0] at h0
        have heq := innerFrechetSubdiff_neg_abs_zero; rw [heq] at h0; exact h0
      refine Eventually.of_forall fun n ↦ ?_
      rcases lt_or_gt_of_ne (h_ne0 n) with hlt | hgt
      · right
        have hloc : (fun t : ℝ ↦ ((-|t| : ℝ) : EReal)) =ᶠ[𝓝 (u n)] fun t ↦ (t : EReal) :=
          Filter.eventually_of_mem (Iio_mem_nhds hlt) fun t ht ↦ by simp [abs_of_neg ht]
        have hf := hmem n
        rw [mem_innerFrechetSubdiff_iff, frechetSubdiff_congr_of_eventuallyEq hloc] at hf
        have hst : HasStrictFDerivAt (fun t : ℝ ↦ t) (ContinuousLinearMap.id ℝ ℝ) (u n) :=
          hasStrictFDerivAt_id (u n)
        have hl := frechetSubdiff_subset_limitingSubdiff _ (u n) hf
        rw [limitingSubdiff_coe_eq_singleton_of_hasStrictFDerivAt hst] at hl
        have h1 : innerSL ℝ (d n) (1 : ℝ) = ContinuousLinearMap.id ℝ ℝ (1 : ℝ) :=
          DFunLike.congr_fun (mem_singleton_iff.1 hl) 1
        simpa [innerSL_apply_apply] using h1
      · left
        have hloc : (fun t : ℝ ↦ ((-|t| : ℝ) : EReal)) =ᶠ[𝓝 (u n)] fun t ↦ ((-t : ℝ) : EReal) :=
          Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun t ht ↦ by simp [abs_of_pos ht]
        have hf := hmem n
        rw [mem_innerFrechetSubdiff_iff, frechetSubdiff_congr_of_eventuallyEq hloc] at hf
        have hst : HasStrictFDerivAt (fun t : ℝ ↦ -t) (-ContinuousLinearMap.id ℝ ℝ) (u n) :=
          (hasStrictFDerivAt_id (u n)).neg
        have hl := frechetSubdiff_subset_limitingSubdiff _ (u n) hf
        rw [limitingSubdiff_coe_eq_singleton_of_hasStrictFDerivAt hst] at hl
        have h1 : innerSL ℝ (d n) (1 : ℝ) = (-ContinuousLinearMap.id ℝ ℝ) (1 : ℝ) :=
          DFunLike.congr_fun (mem_singleton_iff.1 hl) 1
        simpa [innerSL_apply_apply] using h1
    have hcl : IsClosed ({(-1 : ℝ), 1} : Set ℝ) :=
      (isClosed_singleton (x := (-1 : ℝ))).union (isClosed_singleton (x := (1 : ℝ)))
    exact hcl.mem_of_tendsto hd (h_ev.mono fun _ h ↦ h)
  · intro g hg
    rcases hg with rfl | rfl
    · refine mem_innerLimitingSubdiff_iff_exists_seq.2 ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _,
        fun n ↦ (1 : ℝ) / ((n : ℝ) + 1), fun _ ↦ (-1 : ℝ), fun n ↦ ?_,
        tendsto_inv_nat, by simpa [EReal.toReal_coe] using tendsto_inv_nat.abs.neg,
        tendsto_const_nhds⟩
      have hloc : (fun t : ℝ ↦ ((-|t| : ℝ) : EReal)) =ᶠ[𝓝 ((1 : ℝ) / ((n : ℝ) + 1))]
          fun t ↦ ((-t : ℝ) : EReal) :=
        Filter.eventually_of_mem (Ioi_mem_nhds (inv_nat_pos n)) fun t ht ↦ by
          simp [abs_of_pos ht]
      rw [mem_innerFrechetSubdiff_iff, frechetSubdiff_congr_of_eventuallyEq hloc]
      have hderiv : HasFDerivAt (fun t : ℝ ↦ -t) (innerSL ℝ (-1 : ℝ))
          ((1 : ℝ) / ((n : ℝ) + 1)) := by
        refine (hasDerivAt_id ((1 : ℝ) / ((n : ℝ) + 1))).neg.hasFDerivAt.congr_fderiv ?_
        refine ContinuousLinearMap.ext fun v ↦ ?_; simp [innerSL_apply_apply]
      exact hasFDerivAt_mem_frechetSubdiff_coe hderiv
    · refine mem_innerLimitingSubdiff_iff_exists_seq.2 ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _,
        fun n ↦ -((1 : ℝ) / ((n : ℝ) + 1)), fun _ ↦ (1 : ℝ), fun n ↦ ?_,
        by simpa using tendsto_inv_nat.neg,
        by simpa [EReal.toReal_coe] using tendsto_inv_nat.neg.abs.neg, tendsto_const_nhds⟩
      have hloc : (fun t : ℝ ↦ ((-|t| : ℝ) : EReal)) =ᶠ[𝓝 (-((1 : ℝ) / ((n : ℝ) + 1)))]
          fun t ↦ (t : EReal) :=
        Filter.eventually_of_mem (Iio_mem_nhds (neg_lt_zero.2 (inv_nat_pos n))) fun t ht ↦ by
          simp [abs_of_neg ht]
      rw [mem_innerFrechetSubdiff_iff, frechetSubdiff_congr_of_eventuallyEq hloc]
      have hderiv : HasFDerivAt (fun t : ℝ ↦ t) (innerSL ℝ (1 : ℝ))
          (-((1 : ℝ) / ((n : ℝ) + 1))) := by
        refine (hasDerivAt_id (-((1 : ℝ) / ((n : ℝ) + 1)))).hasFDerivAt.congr_fderiv ?_
        refine ContinuousLinearMap.ext fun v ↦ ?_; simp [innerSL_apply_apply]
      exact hasFDerivAt_mem_frechetSubdiff_coe hderiv

/-- Primal Clarke generalized gradient of `t ↦ -|t|` on `ℝ` at `0` equals `Set.Icc (-1) 1`. -/
theorem clarkeGradSubdiff_neg_abs_zero :
    clarkeGradSubdiff (fun t : ℝ ↦ -|t|) 0 = Set.Icc (-1) 1 := by
  ext g
  rw [mem_clarkeGradSubdiff_iff, clarkeSubdiff_neg_abs_zero, Set.mem_ofPred_eq]
  simp [innerSL_apply_apply]

/-- Primal upper subdifferential of `t ↦ -|t|` on `ℝ` at `0` equals `Set.Icc (-1) 1`. -/
theorem innerUpperSubdiff_neg_abs_zero :
    innerUpperSubdiff (fun t : ℝ ↦ ((-|t| : ℝ) : EReal)) 0 = Set.Icc (-1) 1 := by
  have hconv : ConvexOn ℝ Set.univ (fun t : ℝ ↦ |t|) :=
    ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ by
      change |a * x + b * y| ≤ a * |x| + b * |y|
      exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])⟩
  have heq : -(fun t : ℝ ↦ ((-|t| : ℝ) : EReal)) = fun t : ℝ ↦ ((|t| : ℝ) : EReal) := by
    ext t; change -((-|t| : ℝ) : EReal) = ((|t| : ℝ) : EReal); simp [← EReal.coe_neg]
  have hsub : innerLimitingSubdiff (fun t : ℝ ↦ ((|t| : ℝ) : EReal)) (0 : ℝ) =
      clarkeGradSubdiff (fun t : ℝ ↦ |t|) 0 := by
    ext g
    constructor
    · intro hg
      have h1 := innerLimitingSubdiff_subset_innerSymmetricSubdiff _ (0 : ℝ) hg
      have hlip : IsLocallyLipschitzAt (fun t : ℝ ↦ |t|) 0 := by
        simpa [Real.norm_eq_abs] using (isLocallyLipschitzWithAt_norm (0 : ℝ)).isLocallyLipschitzAt
      exact innerSymmetricSubdiff_coe_subset_clarkeGradSubdiff hlip h1
    · intro hg
      rw [mem_clarkeGradSubdiff_iff,
        clarkeSubdiff_eq_subdifferential_of_convexOn hconv continuous_abs.continuousAt] at hg
      rw [mem_innerLimitingSubdiff_iff]
      exact frechetSubdiff_subset_limitingSubdiff _ 0 (subdifferential_subset_frechetSubdiff hg)
  ext g
  rw [mem_innerUpperSubdiff_iff_neg_mem_innerLimitingSubdiff, heq, hsub]
  have hneg : (fun t : ℝ ↦ |t|) = -(fun t : ℝ ↦ -|t|) := by ext t; simp
  rw [hneg, clarkeGradSubdiff_neg, Set.mem_neg, neg_neg, clarkeGradSubdiff_neg_abs_zero]

/-- Primal symmetric subdifferential of `t ↦ -|t|` on `ℝ` at `0` equals `Set.Icc (-1) 1`,
exhibiting strict inclusions `innerFrechetSubdiff = ∅ ⊂ innerLimitingSubdiff = {-1, 1} ⊂
innerSymmetricSubdiff = Set.Icc (-1) 1`. -/
theorem innerSymmetricSubdiff_neg_abs_zero :
    innerSymmetricSubdiff (fun t : ℝ ↦ ((-|t| : ℝ) : EReal)) 0 = Set.Icc (-1) 1 := by
  rw [innerSymmetricSubdiff_def, innerLimitingSubdiff_neg_abs_zero,
    innerUpperSubdiff_neg_abs_zero]
  exact Set.union_eq_right.2 (fun g hg ↦ by rcases hg with rfl | rfl <;> norm_num)

/-- Two-dimensional saddle-cusp test function `ψ(x) = |x 0| - |x 1|` on `EuclideanSpace ℝ (Fin 2)`
witnessing nonconvexity and simultaneous strict inclusions
`∂ψ(0) ⊂ ∂_S ψ(0) ⊂ ∂_C ψ(0)`. -/
noncomputable def saddleCusp (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  |x 0| - |x 1|

/-- Definitional unfolding of `VariationalAnalysis.saddleCusp`. -/
theorem saddleCusp_def (x : EuclideanSpace ℝ (Fin 2)) :
    saddleCusp x = |x 0| - |x 1| := rfl

/-- Evaluation of `VariationalAnalysis.saddleCusp`. -/
@[simp, grind =]
theorem saddleCusp_apply (x : EuclideanSpace ℝ (Fin 2)) :
    saddleCusp x = |x 0| - |x 1| := rfl

/-- Coordinate constructor `e2 a b` in `EuclideanSpace ℝ (Fin 2)`. -/
def e2 (a b : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![a, b]

/-- Definitional unfolding of `VariationalAnalysis.e2`. -/
theorem e2_def (a b : ℝ) : e2 a b = WithLp.toLp 2 ![a, b] := rfl

/-- First coordinate evaluation of `VariationalAnalysis.e2`. -/
@[simp, grind =]
theorem e2_apply_zero (a b : ℝ) : (e2 a b) 0 = a := rfl

/-- Second coordinate evaluation of `VariationalAnalysis.e2`. -/
@[simp, grind =]
theorem e2_apply_one (a b : ℝ) : (e2 a b) 1 = b := rfl

private lemma e2_norm (a b : ℝ) : ‖e2 a b‖ = Real.sqrt (a ^ 2 + b ^ 2) := by
  rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two, e2, Real.norm_eq_abs, sq_abs]

private lemma e2_norm_le (x : EuclideanSpace ℝ (Fin 2)) : |x 0| ≤ ‖x‖ ∧ |x 1| ≤ ‖x‖ :=
  ⟨by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x (0 : Fin 2),
   by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x (1 : Fin 2)⟩

private lemma inner_e2 (x : EuclideanSpace ℝ (Fin 2)) (a b : ℝ) :
    ⟪x, e2 a b⟫_ℝ = x 0 * a + x 1 * b := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp [e2, mul_comm]

private lemma inner_e2_left (a b : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪e2 a b, x⟫_ℝ = a * x 0 + b * x 1 := by
  rw [real_inner_comm, inner_e2]; ring

private lemma innerFrechet_saddleCusp_snd_abs_eq_one {u d : EuclideanSpace ℝ (Fin 2)}
    (hd : d ∈ innerFrechetSubdiff (fun x ↦ (saddleCusp x : EReal)) u) : |d 1| = 1 := by
  rw [mem_innerFrechetSubdiff_iff, mem_frechetSubdiff_coe_iff] at hd
  have hge : 1 ≤ |d 1| := le_of_forall_pos_le_add fun ε hε ↦ by
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (hd ε hε)
    let s : ℝ := if 0 ≤ u 1 then 1 else -1
    have hs1 : |s| = 1 := by dsimp [s]; split_ifs <;> norm_num
    let t : ℝ := δ / 2; have ht : 0 < t := half_pos hδ
    let y : EuclideanSpace ℝ (Fin 2) := u + (t * s) • e2 0 1
    have hnorm : ‖y - u‖ = t := by
      rw [show y - u = (t * s) • e2 0 1 by dsimp [y]; abel, norm_smul, Real.norm_eq_abs, e2_norm]
      simp [abs_mul, hs1, abs_of_pos ht]
    have hq := hball (by rw [dist_eq_norm, hnorm]; exact half_lt_self hδ)
    have h0eq : y 0 = u 0 := by simp [y]
    have h1eq : |y 1| = |u 1| + t := by
      change |u 1 + (t * s) * 1| = |u 1| + t; rw [mul_one]
      dsimp [s]; split_ifs with h
      · rw [mul_one, abs_of_nonneg (add_nonneg h ht.le), abs_of_nonneg h]
      · have hlt : u 1 < 0 := not_le.1 h
        rw [mul_neg, mul_one, abs_of_neg (by linarith), abs_of_neg hlt]; ring
    have hind : ((innerSL ℝ d) (y - u) : ℝ) = t * (s * d 1) := by
      rw [show y - u = (t * s) • e2 0 1 by dsimp [y]; abel, innerSL_apply_apply,
        real_inner_smul_right, inner_e2]; ring
    simp only [saddleCusp_apply, h0eq, h1eq] at hq
    rw [hnorm, hind] at hq
    have hs_le : s * d 1 ≤ ε - 1 := (mul_le_mul_iff_right₀ ht).1 (by linarith)
    have habs : -|d 1| ≤ s * d 1 := by
      rw [neg_le]
      exact (neg_le_abs (s * d 1)).trans_eq (by rw [abs_mul, hs1, one_mul])
    linarith
  have hle : |d 1| ≤ 1 := le_of_forall_pos_le_add fun ε hε ↦ by
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (hd ε hε)
    let s : ℝ := if 0 ≤ d 1 then 1 else -1
    have hs1 : |s| = 1 := by dsimp [s]; split_ifs <;> norm_num
    let t : ℝ := δ / 2; have ht : 0 < t := half_pos hδ
    let y : EuclideanSpace ℝ (Fin 2) := u + (t * s) • e2 0 1
    have hnorm : ‖y - u‖ = t := by
      rw [show y - u = (t * s) • e2 0 1 by dsimp [y]; abel, norm_smul, Real.norm_eq_abs, e2_norm]
      simp [abs_mul, hs1, abs_of_pos ht]
    have hq := hball (by rw [dist_eq_norm, hnorm]; exact half_lt_self hδ)
    have h0eq : y 0 = u 0 := by simp [y]
    have h1dif : |u 1| - |y 1| ≤ t := by
      change |u 1| - |u 1 + (t * s) * 1| ≤ t; rw [mul_one]
      have htri := abs_sub_abs_le_abs_sub (u 1) (u 1 + t * s)
      rw [show u 1 - (u 1 + t * s) = -(t * s) by ring, abs_neg, abs_mul, hs1, mul_one,
        abs_of_pos ht] at htri
      exact htri
    have hind : ((innerSL ℝ d) (y - u) : ℝ) = t * |d 1| := by
      rw [show y - u = (t * s) • e2 0 1 by dsimp [y]; abel, innerSL_apply_apply,
        real_inner_smul_right, inner_e2, mul_zero, zero_add]
      dsimp [s]; split_ifs with hd1
      · rw [abs_of_nonneg hd1]; ring
      · rw [abs_of_neg (not_le.1 hd1)]; ring
    simp only [saddleCusp_apply, h0eq] at hq
    rw [hnorm, hind] at hq
    exact (mul_le_mul_iff_right₀ ht).1 (by linarith)
  exact le_antisymm hle hge

private lemma innerLimiting_saddleCusp_snd_abs_eq_one {g : EuclideanSpace ℝ (Fin 2)}
    (hg : g ∈ innerLimitingSubdiff (fun x ↦ (saddleCusp x : EReal)) 0) : |g 1| = 1 := by
  rw [mem_innerLimitingSubdiff_iff_exists_seq] at hg
  rcases hg with ⟨_, _, u, d, hmem, _, _, hd⟩
  have h1 : ∀ n, |d n 1| = 1 := fun n ↦ innerFrechet_saddleCusp_snd_abs_eq_one (hmem n)
  have hlim : Tendsto (fun n ↦ |d n 1|) atTop (𝓝 |g 1|) :=
    ((EuclideanSpace.proj (1 : Fin 2)).continuous.tendsto g |>.comp hd).abs
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun n ↦ (h1 n).symm)

private lemma innerUpper_saddleCusp_fst_abs_eq_one {g : EuclideanSpace ℝ (Fin 2)}
    (hg : g ∈ innerUpperSubdiff (fun x ↦ (saddleCusp x : EReal)) 0) : |g 0| = 1 := by
  rw [mem_innerUpperSubdiff_iff_neg_mem_innerLimitingSubdiff] at hg
  let swap : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun x ↦ e2 (x 1) (x 0), invFun := fun x ↦ e2 (x 1) (x 0)
      left_inv := fun x ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun x ↦ by ext i; fin_cases i <;> rfl
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp
      norm_map' := fun x ↦ by
        rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
        simp [Fin.sum_univ_two, add_comm] }
  have hswap0 : ∀ z : EuclideanSpace ℝ (Fin 2), (swap z) 0 = z 1 := fun _ ↦ rfl
  have hswap1 : ∀ z : EuclideanSpace ℝ (Fin 2), (swap z) 1 = z 0 := fun _ ↦ rfl
  have hswap_zero : swap 0 = 0 := map_zero swap
  have hneg_eq : (-fun x : EuclideanSpace ℝ (Fin 2) ↦ (saddleCusp x : EReal)) =
      fun x ↦ ((-saddleCusp x : ℝ) : EReal) := by
    ext x; change -(saddleCusp x : EReal) = ((-saddleCusp x : ℝ) : EReal)
    exact (EReal.coe_neg _).symm
  rw [hneg_eq, mem_innerLimitingSubdiff_iff_exists_seq] at hg
  rcases hg with ⟨_, _, u, d, hmem, hu, _, hd⟩
  have hcont : Continuous (fun z : EuclideanSpace ℝ (Fin 2) ↦ saddleCusp z) :=
    (continuous_abs.comp (EuclideanSpace.proj 0).continuous).sub
      (continuous_abs.comp (EuclideanSpace.proj 1).continuous)
  have hu_swap : Tendsto (fun n ↦ swap (u n)) atTop (𝓝 0) := by
    have ht : Tendsto (fun n ↦ swap (u n)) atTop (𝓝 (swap 0)) :=
      (swap.continuous.tendsto 0).comp hu
    rwa [hswap_zero] at ht
  have hswap_lim : -swap g ∈ innerLimitingSubdiff (fun x ↦ (saddleCusp x : EReal)) 0 := by
    rw [mem_innerLimitingSubdiff_iff_exists_seq]
    refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun n ↦ swap (u n), fun n ↦ swap (d n),
      fun n ↦ ?_, hu_swap, ?_, ?_⟩
    · have hmn := hmem n
      rw [mem_innerFrechetSubdiff_iff, mem_frechetSubdiff_coe_iff] at hmn ⊢
      intro ε hε; obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (hmn ε hε)
      refine Metric.eventually_nhds_iff.2 ⟨δ, hδ, fun y hy ↦ ?_⟩
      have hswap_inv : ∀ z, swap (swap z) = z := fun z ↦ swap.left_inv z
      have hy' : dist (swap y) (u n) < δ := by
        rw [dist_eq_norm, show swap y - u n = swap (y - swap (u n)) by
          rw [map_sub, hswap_inv], swap.norm_map]
        simpa only [dist_eq_norm] using hy
      have hq := hball hy'
      have hval_z : ∀ z, saddleCusp (swap z) = -saddleCusp z := fun z ↦ by
        simp [saddleCusp_apply, hswap0, hswap1]
      have hind : ((innerSL ℝ (swap (d n))) (y - swap (u n)) : ℝ) =
          ((innerSL ℝ (d n)) (swap y - u n) : ℝ) := by
        simp only [innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
          Fin.sum_univ_two, star_trivial, PiLp.sub_apply, hswap0, hswap1]
        ring
      have hnorm : ‖y - swap (u n)‖ = ‖swap y - u n‖ := by
        rw [← swap.norm_map, map_sub, hswap_inv]
      change saddleCusp (swap (u n)) + ((innerSL ℝ (swap (d n))) (y - swap (u n)) : ℝ) -
          ε * ‖y - swap (u n)‖ ≤ saddleCusp y
      rw [hval_z (u n), hind, hnorm]; linarith [hval_z y]
    · have hc : Tendsto (fun n ↦ saddleCusp (swap (u n))) atTop (𝓝 (saddleCusp 0)) :=
        (hcont.tendsto 0).comp hu_swap
      simpa only [EReal.toReal_coe] using hc
    · have hc : Tendsto (fun n ↦ swap (d n)) atTop (𝓝 (swap (-g))) :=
        (swap.continuous.tendsto (-g)).comp hd
      simpa only [map_neg] using hc
  simpa [hswap1] using innerLimiting_saddleCusp_snd_abs_eq_one hswap_lim

private lemma saddleCusp_corner_mem_innerLimitingSubdiff (s₁ s₂ : ℝ) (hs₁ : |s₁| = 1)
    (hs₂ : |s₂| = 1) :
    e2 s₁ (-s₂) ∈ innerLimitingSubdiff (fun x ↦ (saddleCusp x : EReal)) 0 := by
  have hs1_sq : s₁ * s₁ = 1 := by rcases eq_or_eq_neg_of_abs_eq hs₁ with rfl | rfl <;> norm_num
  have hs2_sq : s₂ * s₂ = 1 := by rcases eq_or_eq_neg_of_abs_eq hs₂ with rfl | rfl <;> norm_num
  refine mem_innerLimitingSubdiff_iff_exists_seq.2 ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _,
    fun n ↦ e2 ((1 / ((n : ℝ) + 1)) * s₁) ((1 / ((n : ℝ) + 1)) * s₂), fun _ ↦ e2 s₁ (-s₂),
    fun n ↦ ?_, ?_, ?_, tendsto_const_nhds⟩
  · rw [mem_innerFrechetSubdiff_iff, mem_frechetSubdiff_coe_iff]
    intro ε hε; have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := inv_nat_pos n
    refine Metric.eventually_nhds_iff.2 ⟨(1 / ((n : ℝ) + 1)) / 2, half_pos hpos, fun y hy ↦ ?_⟩
    have hy' : ‖y - e2 ((1 / ((n : ℝ) + 1)) * s₁) ((1 / ((n : ℝ) + 1)) * s₂)‖ <
        (1 / ((n : ℝ) + 1)) / 2 := by simpa only [dist_eq_norm] using hy
    have hy0_dist : |y 0 - (1 / ((n : ℝ) + 1)) * s₁| < (1 / ((n : ℝ) + 1)) / 2 :=
      (e2_norm_le _).1.trans_lt (by simpa only [PiLp.sub_apply, e2_apply_zero] using hy')
    have hy1_dist : |y 1 - (1 / ((n : ℝ) + 1)) * s₂| < (1 / ((n : ℝ) + 1)) / 2 :=
      (e2_norm_le _).2.trans_lt (by simpa only [PiLp.sub_apply, e2_apply_one] using hy')
    have h0_eq : |y 0| = s₁ * y 0 := by
      rcases eq_or_eq_neg_of_abs_eq hs₁ with rfl | rfl
      · rw [one_mul, abs_of_pos]; linarith [(abs_lt.1 hy0_dist).1]
      · rw [neg_one_mul, abs_of_neg]; linarith [(abs_lt.1 hy0_dist).2]
    have h1_eq : |y 1| = s₂ * y 1 := by
      rcases eq_or_eq_neg_of_abs_eq hs₂ with rfl | rfl
      · rw [one_mul, abs_of_pos]; linarith [(abs_lt.1 hy1_dist).1]
      · rw [neg_one_mul, abs_of_neg]; linarith [(abs_lt.1 hy1_dist).2]
    have hu0_eq : |(1 / ((n : ℝ) + 1)) * s₁| = 1 / ((n : ℝ) + 1) := by
      rw [abs_mul, hs₁, mul_one, abs_of_pos hpos]
    have hu1_eq : |(1 / ((n : ℝ) + 1)) * s₂| = 1 / ((n : ℝ) + 1) := by
      rw [abs_mul, hs₂, mul_one, abs_of_pos hpos]
    have hind : ((innerSL ℝ (e2 s₁ (-s₂)))
        (y - e2 ((1 / ((n : ℝ) + 1)) * s₁) ((1 / ((n : ℝ) + 1)) * s₂)) : ℝ) =
        s₁ * y 0 - s₂ * y 1 := by
      rw [innerSL_apply_apply, inner_sub_right, inner_e2_left, inner_e2_left, e2_apply_zero,
        e2_apply_one]
      have hcancel : (s₁ * ((1 / ((n : ℝ) + 1)) * s₁) + -s₂ * ((1 / ((n : ℝ) + 1)) * s₂)) = 0 := by
        calc s₁ * ((1 / ((n : ℝ) + 1)) * s₁) + -s₂ * ((1 / ((n : ℝ) + 1)) * s₂)
            = (1 / ((n : ℝ) + 1)) * (s₁ * s₁ - s₂ * s₂) := by ring
          _ = 0 := by rw [hs1_sq, hs2_sq, sub_self, mul_zero]
      rw [hcancel, sub_zero]; ring
    simp only [saddleCusp_apply, e2_apply_zero, e2_apply_one, h0_eq, h1_eq, hu0_eq, hu1_eq]
    rw [hind, sub_self, zero_add]
    linarith [mul_nonneg hε.le (norm_nonneg
      (y - e2 ((1 / ((n : ℝ) + 1)) * s₁) ((1 / ((n : ℝ) + 1)) * s₂)))]
  · rw [tendsto_iff_dist_tendsto_zero]
    have hnorm : ∀ n : ℕ, dist (e2 ((1 / ((n : ℝ) + 1)) * s₁) ((1 / ((n : ℝ) + 1)) * s₂)) 0 =
        (1 / ((n : ℝ) + 1)) * Real.sqrt 2 := fun n ↦ by
      rw [dist_zero_right, e2_norm, show (1 / ((n : ℝ) + 1) * s₁) ^ 2 +
        (1 / ((n : ℝ) + 1) * s₂) ^ 2 = (1 / ((n : ℝ) + 1)) ^ 2 * (s₁ * s₁ + s₂ * s₂) by ring,
        hs1_sq, hs2_sq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nat_pos n).le]
      norm_num
    have hlim := tendsto_inv_nat.mul_const (Real.sqrt 2)
    rw [zero_mul] at hlim
    exact hlim.congr fun n ↦ (hnorm n).symm
  · have hzero : ∀ n : ℕ, (saddleCusp
        (e2 ((1 / ((n : ℝ) + 1)) * s₁) ((1 / ((n : ℝ) + 1)) * s₂)) : EReal).toReal = 0 :=
      fun n ↦ by simp [saddleCusp_apply, abs_mul, hs₁, hs₂]
    have h0 : (saddleCusp 0 : EReal).toReal = 0 := by simp [saddleCusp_apply]
    rw [h0]
    exact (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 0)).congr fun n ↦
      (hzero n).symm

private lemma saddleCusp_e10_mem_innerUpperSubdiff :
    e2 1 0 ∈ innerUpperSubdiff (fun x ↦ (saddleCusp x : EReal)) 0 := by
  rw [mem_innerUpperSubdiff_iff_neg_mem_innerLimitingSubdiff]
  have hneg_eq : (-fun x : EuclideanSpace ℝ (Fin 2) ↦ (saddleCusp x : EReal)) =
      fun x ↦ ((-saddleCusp x : ℝ) : EReal) := by
    ext x; change -(saddleCusp x : EReal) = _; exact (EReal.coe_neg _).symm
  rw [hneg_eq, mem_innerLimitingSubdiff_iff_exists_seq]
  refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _,
    fun n ↦ e2 (1 / ((n : ℝ) + 1)) 0, fun _ ↦ -(e2 1 0), fun n ↦ ?_, ?_, ?_,
    tendsto_const_nhds⟩
  · rw [mem_innerFrechetSubdiff_iff, mem_frechetSubdiff_coe_iff]
    intro ε hε; have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := inv_nat_pos n
    refine Metric.eventually_nhds_iff.2 ⟨(1 / ((n : ℝ) + 1)) / 2, half_pos hpos, fun y hy ↦ ?_⟩
    have hy' : ‖y - e2 (1 / ((n : ℝ) + 1)) 0‖ < (1 / ((n : ℝ) + 1)) / 2 := by
      simpa only [dist_eq_norm] using hy
    have hy0_dist : |y 0 - 1 / ((n : ℝ) + 1)| < (1 / ((n : ℝ) + 1)) / 2 :=
      (e2_norm_le _).1.trans_lt (by simpa only [PiLp.sub_apply, e2_apply_zero] using hy')
    have hy0_pos : 0 < y 0 := by linarith [(abs_lt.1 hy0_dist).1]
    have hind : ((innerSL ℝ (-(e2 1 0))) (y - e2 (1 / ((n : ℝ) + 1)) 0) : ℝ) =
        -(y 0 - 1 / ((n : ℝ) + 1)) := by
      rw [innerSL_apply_apply, inner_neg_left, inner_sub_right, inner_e2_left, inner_e2_left,
        e2_apply_zero, e2_apply_one]
      ring
    rw [hind]; simp only [saddleCusp_apply, e2_apply_zero, e2_apply_one, abs_of_pos hpos, abs_zero,
      sub_zero, abs_of_pos hy0_pos]
    linarith [abs_nonneg (y 1), mul_nonneg hε.le (norm_nonneg (y - e2 (1 / ((n : ℝ) + 1)) 0))]
  · rw [tendsto_iff_dist_tendsto_zero]
    have hnorm : ∀ n : ℕ, dist (e2 (1 / ((n : ℝ) + 1)) 0) 0 = 1 / ((n : ℝ) + 1) := fun n ↦ by
      rw [dist_zero_right, e2_norm, zero_pow two_ne_zero, add_zero,
        Real.sqrt_sq (inv_nat_pos n).le]
    exact tendsto_inv_nat.congr fun n ↦ (hnorm n).symm
  · have hval : ∀ n : ℕ, (((-saddleCusp (e2 (1 / ((n : ℝ) + 1)) 0) : ℝ) : EReal)).toReal =
        -(1 / ((n : ℝ) + 1)) := fun n ↦ by
      rw [EReal.toReal_coe, neg_inj, saddleCusp_apply, e2_apply_zero, e2_apply_one, abs_zero,
        sub_zero, abs_of_pos (inv_nat_pos n)]
    have h0 : ((-saddleCusp 0 : ℝ) : EReal).toReal = -0 := by simp [saddleCusp_apply]
    rw [h0]
    exact tendsto_inv_nat.neg.congr fun n ↦ (hval n).symm

/-- Nonconvexity and simultaneous strict inclusions `∂ψ(0) ⊂ ∂_S ψ(0) ⊂ ∂_C ψ(0)` for
`saddleCusp(x) = |x 0| - |x 1|` at `0`. -/
theorem innerSymmetricSubdiff_saddleCusp_zero_strict_and_nonconvex :
    e2 1 (-1) ∈ innerLimitingSubdiff (fun x ↦ (saddleCusp x : EReal)) 0 ∧
    e2 (-1) 1 ∈ innerLimitingSubdiff (fun x ↦ (saddleCusp x : EReal)) 0 ∧
    e2 1 0 ∈ innerSymmetricSubdiff (fun x ↦ (saddleCusp x : EReal)) 0 ∧
    e2 1 0 ∉ innerLimitingSubdiff (fun x ↦ (saddleCusp x : EReal)) 0 ∧
    (0 : EuclideanSpace ℝ (Fin 2)) ∉ innerSymmetricSubdiff (fun x ↦ (saddleCusp x : EReal)) 0 ∧
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ clarkeGradSubdiff saddleCusp 0 ∧
    ¬ Convex ℝ (innerSymmetricSubdiff (fun x ↦ (saddleCusp x : EReal)) 0) := by
  have h1m1 := saddleCusp_corner_mem_innerLimitingSubdiff 1 1 abs_one abs_one
  have hm11 : e2 (-1) 1 ∈ innerLimitingSubdiff (fun x ↦ (saddleCusp x : EReal)) 0 := by
    simpa using saddleCusp_corner_mem_innerLimitingSubdiff (-1) (-1) (by norm_num) (by norm_num)
  have h10_symm : e2 1 0 ∈ innerSymmetricSubdiff (fun x ↦ (saddleCusp x : EReal)) 0 :=
    innerUpperSubdiff_subset_innerSymmetricSubdiff _ 0 saddleCusp_e10_mem_innerUpperSubdiff
  have h10_not_lim : e2 1 0 ∉ innerLimitingSubdiff (fun x ↦ (saddleCusp x : EReal)) 0 := fun h ↦ by
    have h1 := innerLimiting_saddleCusp_snd_abs_eq_one h; simp at h1
  have h0_not_symm : (0 : EuclideanSpace ℝ (Fin 2)) ∉
      innerSymmetricSubdiff (fun x ↦ (saddleCusp x : EReal)) 0 := by
    rintro (h | h)
    · have h1 := innerLimiting_saddleCusp_snd_abs_eq_one h; simp at h1
    · have h1 := innerUpper_saddleCusp_fst_abs_eq_one h; simp at h1
  have hlip : IsLocallyLipschitzAt saddleCusp 0 := by
    refine ⟨2, by norm_num, Set.univ, univ_mem, fun a _ b _ ↦ ?_⟩
    simp only [saddleCusp_apply]
    have h0 : |a 0| - |b 0| ≤ ‖a - b‖ :=
      (abs_sub_abs_le_abs_sub (a 0) (b 0)).trans (e2_norm_le (a - b)).1
    have h0' : |b 0| - |a 0| ≤ ‖a - b‖ :=
      (abs_sub_abs_le_abs_sub (b 0) (a 0)).trans (by simpa [abs_sub_comm] using
        (e2_norm_le (a - b)).1)
    have h1 : |a 1| - |b 1| ≤ ‖a - b‖ :=
      (abs_sub_abs_le_abs_sub (a 1) (b 1)).trans (e2_norm_le (a - b)).2
    have h1' : |b 1| - |a 1| ≤ ‖a - b‖ :=
      (abs_sub_abs_le_abs_sub (b 1) (a 1)).trans (by simpa [abs_sub_comm] using
        (e2_norm_le (a - b)).2)
    rw [abs_le]; constructor <;> linarith
  have hmid : (1 / 2 : ℝ) • e2 1 (-1) + (1 / 2 : ℝ) • e2 (-1) 1 = 0 := by
    ext i; fin_cases i <;> simp
  have h0_clarke : (0 : EuclideanSpace ℝ (Fin 2)) ∈ clarkeGradSubdiff saddleCusp 0 := by
    rw [← convexHull_innerSymmetricSubdiff_coe_eq_clarkeGradSubdiff hlip]
    have hmem : (1 / 2 : ℝ) • e2 1 (-1) + (1 / 2 : ℝ) • e2 (-1) 1 ∈
        convexHull ℝ (innerSymmetricSubdiff (fun x ↦ (saddleCusp x : EReal)) 0) :=
      (convex_convexHull ℝ _).starConvex
        (subset_convexHull ℝ _ (innerLimitingSubdiff_subset_innerSymmetricSubdiff _ 0 h1m1))
        (subset_convexHull ℝ _ (innerLimitingSubdiff_subset_innerSymmetricSubdiff _ 0 hm11))
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    rwa [hmid] at hmem
  have hnonconv : ¬ Convex ℝ (innerSymmetricSubdiff (fun x ↦ (saddleCusp x : EReal)) 0) := by
    intro hconv
    exact h0_not_symm (hmid ▸ hconv.starConvex
      (innerLimitingSubdiff_subset_innerSymmetricSubdiff _ 0 h1m1)
      (innerLimitingSubdiff_subset_innerSymmetricSubdiff _ 0 hm11)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
  exact ⟨h1m1, hm11, h10_symm, h10_not_lim, h0_not_symm, h0_clarke, hnonconv⟩

end FirstOrderWitnesses

end HypographAndSubdiffs

end VariationalAnalysis
