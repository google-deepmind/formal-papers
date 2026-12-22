/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.MovingPlanes.Reflection
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

import PaperLib.Analysis.PDE.MovingPlanes.BoundaryMonotonicity
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Calculus.TangentCone.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.HopfLemma
import TauCeti.Analysis.InnerProductSpace.Laplacian.StrongMaximumPrinciple

/-!
# Gidas–Ni–Nirenberg Radial Symmetry and Strict Decrease on Balls

This module proves Theorem 1 of Gidas, Ni, and Nirenberg (*Comm. Math. Phys.* **68** (1979),
209–243) on balls `Metric.ball c R` (`0 < R`) in an arbitrary finite-dimensional nontrivial real
inner product space `E`: any solution `u ∈ C²(Metric.closedBall c R)` of `-Δ u = f₁(u) + f₂(u)`
in `Metric.ball c R` with `u > 0` in `Metric.ball c R`, `u = 0` on `Metric.sphere c R`, `f₁`
locally Lipschitz, and `f₂` monotone is radially symmetric around `c` on `Metric.closedBall c R`,
satisfies `fderiv ℝ u x (x - c) < 0` for all `x ∈ Metric.ball c R \ {c}` and `fderiv ℝ u c = 0`,
and attains its strict global maximum on `Metric.closedBall c R` at the center `c`.

We also deduce the one-dimensional interval specialization on `Set.Ioo a b` (`a < b`) and record
both an internal paraboloid non-vacuity check and the sign-changing Dirichlet eigenfunction
sharpness theorem `sin (π x / R)`.

## Main results

* `PaperLib.MovingPlanes.isRadialAround_and_fderiv_neg_of_laplacian_eq_add`: full Gidas–Ni–Nirenberg
  symmetry, radial decrease, center critical point, and strict center maximum on balls.
* `PaperLib.MovingPlanes.isRadialAround_closedBall_of_laplacian_eq_add`: radial symmetry around `c`
  on `Metric.closedBall c R`.
* `PaperLib.MovingPlanes.fderiv_apply_sub_neg_of_laplacian_eq_add`: strict outward radial decrease
  `fderiv ℝ u x (x - c) < 0` on `Metric.ball c R \ {c}`.
* `PaperLib.MovingPlanes.fderiv_center_eq_zero_of_laplacian_eq_add`: vanishing of `fderiv ℝ u c`.
* `PaperLib.MovingPlanes.eq_sub_symm_of_Ioo_laplacian_eq_add`,
  `PaperLib.MovingPlanes.deriv_center_eq_zero_of_Ioo_laplacian_eq_add`,
  `PaperLib.MovingPlanes.deriv_pos_of_Ioo_laplacian_eq_add`,
  `PaperLib.MovingPlanes.deriv_neg_of_Ioo_laplacian_eq_add`: one-dimensional midpoint symmetry and
  strict monotonicity on `Set.Ioo a b`.
* `PaperLib.MovingPlanes.sin_counterexample_not_isRadialAround`: sharpness of interior positivity
  under standard Lean axioms.

## References

* B. Gidas, W.-M. Ni, and L. Nirenberg, *Symmetry and related properties via the maximum
  principle*, Comm. Math. Phys. **68** (1979), no. 3, 209–243, `doi:10.1007/bf01221125`.
* J. Serrin, *A symmetry problem in potential theory*, Arch. Rational Mech. Anal. **43** (1971),
  no. 4, 304–318, `doi:10.1007/bf00250468`.
* H. Berestycki and L. Nirenberg, *On the method of moving planes and the sliding method*,
  Bol. Soc. Brasil. Mat. **22** (1991), no. 1, 1–37, `doi:10.1007/bf01244896`.
* L. E. Fraenkel, *An Introduction to Maximum Principles and Symmetry in Elliptic Problems*,
  Cambridge University Press, 2000, `doi:10.1017/cbo9780511569203`.
* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer, 2001, `doi:10.1007/978-3-642-61798-0`.
* Antonio Celentano, Alba Lia Masiello, Gloria Paoli, *A remark on solutions to semilinear
  equations with Robin boundary conditions*, arXiv:2304.00806 (2023) (source licensed under CC
  BY 4.0).
-/

public section

noncomputable section

namespace PaperLib.MovingPlanes

open Filter InnerProductSpace Laplacian Metric Set TauCeti Topology
open scoped ContDiff InnerProductSpace NNReal

section MovingPlaneCore

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]

omit [Nontrivial E] in
private lemma exists_lipschitz_bound_on_ball {c : E} {R : ℝ} (hR : 0 < R)
    {f₁ : ℝ → ℝ} (hf₁ : LocallyLipschitz f₁)
    {u : E → ℝ} (hu_c2 : ContDiffOn ℝ 2 u (Metric.closedBall c R))
    (hu_pos : ∀ x ∈ Metric.ball c R, 0 < u x) :
    ∃ M K : ℝ, 0 < M ∧ 0 ≤ K ∧
      (∀ x ∈ Metric.closedBall c R, u x ≤ M) ∧
      (∀ a ∈ Set.Icc (0 : ℝ) M, ∀ b ∈ Set.Icc (0 : ℝ) M, |f₁ a - f₁ b| ≤ K * |a - b|) := by
  obtain ⟨xmax, _, hxmax⟩ :=
    (isCompact_closedBall c R).exists_isMaxOn ⟨c, mem_closedBall_self hR.le⟩ hu_c2.continuousOn
  let M : ℝ := u xmax
  have hM : 0 < M := (hu_pos c (Metric.mem_ball_self hR)).trans_le
    (hxmax (ball_subset_closedBall (Metric.mem_ball_self hR)))
  obtain ⟨K, hK⟩ :=
    LocallyLipschitzOn.exists_lipschitzOnWith_of_compact isCompact_Icc hf₁.locallyLipschitzOn
  refine ⟨M, (K : ℝ), hM, NNReal.coe_nonneg K, fun x hx ↦ hxmax hx, fun a ha b hb ↦ ?_⟩
  simpa [Real.dist_eq] using hK.dist_le_mul a ha b hb

omit [FiniteDimensional ℝ E] [Nontrivial E] in
private lemma exists_fderiv_eq_slope_along_dir {z e : E} {s : ℝ} (hs : 0 < s) {u : E → ℝ}
    (hu_diff : ∀ t ∈ Set.Icc 0 s, DifferentiableAt ℝ u (z + t • e)) :
    ∃ t ∈ Set.Ioo 0 s, u (z + s • e) - u z = s * fderiv ℝ u (z + t • e) e := by
  let g : ℝ → ℝ := fun t ↦ u (z + t • e)
  have hg_diff : ∀ t ∈ Set.Icc 0 s, DifferentiableAt ℝ g t := fun t ht ↦
    (hu_diff t ht).comp t ((differentiableAt_id.smul_const e).const_add z)
  have hg_cont : ContinuousOn g (Set.Icc 0 s) := fun t ht ↦
    (hg_diff t ht).continuousAt.continuousWithinAt
  obtain ⟨t, ht, hslope⟩ := exists_deriv_eq_slope g hs hg_cont fun t ht ↦
    (hg_diff t (Ioo_subset_Icc_self ht)).differentiableWithinAt
  have hd_eq : deriv g t = fderiv ℝ u (z + t • e) e := by
    have hray : HasDerivAt (fun τ : ℝ ↦ z + τ • e) e t := by
      simpa using ((hasDerivAt_id t).smul_const e).const_add z
    exact ((hu_diff t (Ioo_subset_Icc_self ht)).hasFDerivAt.comp_hasDerivAt t hray).deriv
  rw [hd_eq, sub_zero, eq_div_iff hs.ne'] at hslope
  refine ⟨t, ht, ?_⟩
  dsimp only [g] at hslope
  rw [zero_smul, add_zero] at hslope
  linarith

omit [Nontrivial E] in
private lemma mp_cap_diff_super
    {c e : E} {R μ M K : ℝ} (he : ‖e‖ = 1) (hμ0 : 0 < μ)
    {f₁ f₂ : ℝ → ℝ} (hf₂ : Monotone f₂)
    (hf₁_lip : ∀ a ∈ Set.Icc (0 : ℝ) M, ∀ b ∈ Set.Icc (0 : ℝ) M, |f₁ a - f₁ b| ≤ K * |a - b|)
    {u : E → ℝ} (hu_c2 : ContDiffOn ℝ 2 u (Metric.closedBall c R))
    (hu_pos : ∀ x ∈ Metric.ball c R, 0 < u x)
    (hu_max : ∀ x ∈ Metric.closedBall c R, u x ≤ M)
    (hu_pde : ∀ x ∈ Metric.ball c R, -Δ u x = f₁ (u x) + f₂ (u x))
    (hw_nonneg : ∀ x ∈ movingPlaneCap c e R μ, 0 ≤ u (movingPlaneReflect c e μ he x) - u x) :
    let w : E → ℝ := fun x ↦ u (movingPlaneReflect c e μ he x) - u x
    (∀ x ∈ movingPlaneCap c e R μ, ContDiffAt ℝ 2 w x) ∧
      (∀ x ∈ movingPlaneCap c e R μ, Δ w x + fderiv ℝ w x 0 ≤ K * w x) := by
  let refl := movingPlaneReflect c e μ he
  let w : E → ℝ := fun x ↦ u (refl x) - u x
  have hcap_data : ∀ x ∈ movingPlaneCap c e R μ,
      ContDiffAt ℝ 2 (fun z ↦ u (refl z)) x ∧ ContDiffAt ℝ 2 u x ∧ refl x ∈ Metric.ball c R ∧
        x ∈ Metric.ball c R := by
    intro x hx
    obtain ⟨hx_ball, hx_in⟩ := mem_movingPlaneCap_iff.mp hx
    have hx_nhds : Metric.closedBall c R ∈ 𝓝 x :=
      Filter.mem_of_superset (isOpen_ball.mem_nhds hx_ball) ball_subset_closedBall
    have hrx_ball : refl x ∈ Metric.ball c R := movingPlaneReflect_mem_ball he hμ0.le hx_ball hx_in
    have hrx_nhds : Metric.closedBall c R ∈ 𝓝 (refl x) :=
      Filter.mem_of_superset (isOpen_ball.mem_nhds hrx_ball) ball_subset_closedBall
    exact ⟨(hu_c2.contDiffAt hrx_nhds).comp x (contDiff_movingPlaneReflect c e μ he).contDiffAt,
      hu_c2.contDiffAt hx_nhds, hrx_ball, hx_ball⟩
  refine ⟨fun x hx ↦ (hcap_data x hx).1.sub (hcap_data x hx).2.1, fun x hx ↦ ?_⟩
  obtain ⟨hu1, hu2, hrx_ball, hx_ball⟩ := hcap_data x hx
  have hlap : Δ w x = Δ u (refl x) - Δ u x := by
    have hsub := hu1.laplacian_sub hu2
    have hcomp := laplacian_comp_movingPlaneReflect c e μ he u x
    have hw_eq : (fun z ↦ u (refl z)) - u = w := rfl
    rw [hw_eq] at hsub
    rw [hsub]
    exact congrArg (· - Δ u x) hcomp
  have hux_Icc : u x ∈ Set.Icc 0 M :=
    ⟨(hu_pos x hx_ball).le, hu_max x (ball_subset_closedBall hx_ball)⟩
  have hurx_Icc : u (refl x) ∈ Set.Icc 0 M :=
    ⟨(hu_pos (refl x) hrx_ball).le, hu_max (refl x) (ball_subset_closedBall hrx_ball)⟩
  have hf₁_bound : f₁ (u x) - f₁ (u (refl x)) ≤ K * w x := by
    have h1 : f₁ (u x) - f₁ (u (refl x)) ≤ |f₁ (u x) - f₁ (u (refl x))| := le_abs_self _
    have h2 := hf₁_lip (u x) hux_Icc (u (refl x)) hurx_Icc
    have habs : |u x - u (refl x)| = w x := by
      rw [abs_sub_comm, abs_of_nonneg (hw_nonneg x hx)]
    rw [habs] at h2
    linarith
  have hf₂_bound : f₂ (u x) ≤ f₂ (u (refl x)) := hf₂ (sub_nonneg.mp (hw_nonneg x hx))
  have hpde1 := hu_pde (refl x) hrx_ball
  have hpde2 := hu_pde x hx_ball
  rw [map_zero, add_zero, hlap]
  linarith

omit [Nontrivial E] in
private lemma mp_cap_pos
    {c e : E} {R μ K : ℝ} (hR : 0 < R) (he : ‖e‖ = 1) (hμ0 : 0 < μ) (hμR : μ < R) (hK : 0 ≤ K)
    {u : E → ℝ} (hu_c2 : ContDiffOn ℝ 2 u (Metric.closedBall c R))
    (hu_pos : ∀ x ∈ Metric.ball c R, 0 < u x) (hu_bdry : ∀ x ∈ Metric.sphere c R, u x = 0)
    (hw_nonneg : ∀ x ∈ movingPlaneCap c e R μ, 0 ≤ u (movingPlaneReflect c e μ he x) - u x)
    (hw_cd : ∀ x ∈ movingPlaneCap c e R μ,
      ContDiffAt ℝ 2 (fun z ↦ u (movingPlaneReflect c e μ he z) - u z) x)
    (hw_super : ∀ x ∈ movingPlaneCap c e R μ,
      Δ (fun z ↦ u (movingPlaneReflect c e μ he z) - u z) x +
        fderiv ℝ (fun z ↦ u (movingPlaneReflect c e μ he z) - u z) x 0 ≤
      K * (u (movingPlaneReflect c e μ he x) - u x)) :
    ∀ x ∈ movingPlaneCap c e R μ, 0 < u (movingPlaneReflect c e μ he x) - u x := by
  let refl := movingPlaneReflect c e μ he
  let w : E → ℝ := fun x ↦ u (refl x) - u x
  have hee : ⟪e, e⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  have hw_pos_some : ∃ a ∈ movingPlaneCap c e R μ, 0 < w a := by
    let γ : ℝ → E := fun t ↦ c + t • e
    let xe : E := γ R
    have hxe_sph : xe ∈ Metric.sphere c R := by
      rw [mem_sphere_iff_norm]
      simp [xe, γ, norm_smul, he, abs_of_pos hR]
    have hxe_inner : μ < ⟪xe - c, e⟫_ℝ := by
      dsimp only [xe, γ]
      rw [add_sub_cancel_left, real_inner_smul_left, hee, mul_one]
      exact hμR
    have hrxe_ball : refl xe ∈ Metric.ball c R :=
      movingPlaneReflect_mem_ball_of_mem_closedBall he hμ0 (sphere_subset_closedBall hxe_sph)
        hxe_inner
    have hw_xe : 0 < w xe := by
      simp only [w, hu_bdry xe hxe_sph, sub_zero]
      exact hu_pos (refl xe) hrxe_ball
    have hγ_maps : MapsTo γ (Set.Icc μ R) (Metric.closedBall c R) := fun t ht ↦ by
      rw [mem_closedBall, dist_eq_norm]
      simpa [γ, norm_smul, he, abs_of_pos (hμ0.trans_le ht.1)] using ht.2
    have hrγ_maps : MapsTo (fun t ↦ refl (γ t)) (Set.Icc μ R) (Metric.closedBall c R) :=
      fun t ht ↦ movingPlaneReflect_mem_closedBall he hμ0.le (hγ_maps ht) (by
        dsimp only [γ]
        rw [add_sub_cancel_left, real_inner_smul_left, hee, mul_one]
        exact ht.1)
    have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
    have hφ_cont : ContinuousOn (fun t ↦ w (γ t)) (Set.Icc μ R) :=
      (hu_c2.continuousOn.comp
        ((movingPlaneReflect c e μ he).continuous.comp hγ_cont).continuousOn
        hrγ_maps).sub (hu_c2.continuousOn.comp hγ_cont.continuousOn hγ_maps)
    obtain ⟨δ', hδ', hball_pos⟩ := Metric.mem_nhdsWithin_iff.mp
      ((hφ_cont R ⟨hμR.le, le_rfl⟩).eventually (Ioi_mem_nhds hw_xe))
    let t₀ : ℝ := max ((μ + R) / 2) (R - δ' / 2)
    have ht₀_gt_μ : μ < t₀ := lt_max_of_lt_left (by linarith)
    have ht₀_lt_R : t₀ < R := max_lt (by linarith) (by linarith)
    refine ⟨γ t₀, ?_, ?_⟩
    · rw [mem_movingPlaneCap_iff, Metric.mem_ball, dist_eq_norm]
      simp only [γ, add_sub_cancel_left, norm_smul, he, mul_one, Real.norm_eq_abs,
        abs_of_pos (hμ0.trans ht₀_gt_μ), real_inner_smul_left, hee]
      exact ⟨ht₀_lt_R, ht₀_gt_μ⟩
    · refine hball_pos ⟨?_, ⟨ht₀_gt_μ.le, ht₀_lt_R.le⟩⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr ht₀_lt_R), neg_sub]
      linarith [le_max_right ((μ + R) / 2) (R - δ' / 2)]
  intro x₀ hx₀
  by_contra! hle0
  have hx₀_eq : w x₀ = 0 := le_antisymm hle0 (hw_nonneg x₀ hx₀)
  have hmin : IsMinOn w (movingPlaneCap c e R μ) x₀ := fun x hx ↦
    show w x₀ ≤ w x from hx₀_eq.symm ▸ hw_nonneg x hx
  have heq_const := TauCeti.eqOn_const_of_laplacian_add_fderiv_le_mul_of_isMinOn
    (c := fun _ ↦ K) (b := 0) (isOpen_movingPlaneCap c e R μ) hx₀
    (isPreconnected_movingPlaneCap c e R μ) hw_cd (fun _ _ ↦ hK)
    (fun _ _ ↦ Filter.isBoundedUnder_const)
    (fun x _ ↦ by simpa using Filter.isBoundedUnder_const (l := 𝓝 x) (a := (0 : ℝ)))
    hw_super (by linarith) hmin
  obtain ⟨a, ha_mem, ha_pos⟩ := hw_pos_some
  have hwa : w a = w x₀ := heq_const ha_mem
  rw [hx₀_eq] at hwa
  linarith

omit [FiniteDimensional ℝ E] [Nontrivial E] in
private lemma ge_of_ball_pos_on_sphere {y_star : E} {ρ : ℝ} (hρ : 0 < ρ) {w : E → ℝ}
    (hw_cont : ContinuousOn w (Metric.closedBall y_star ρ))
    (hw_pos : ∀ z ∈ Metric.ball y_star ρ, 0 < w z)
    {z : E} (hz : z ∈ Metric.sphere y_star ρ) :
    0 ≤ w z := by
  let p : ℕ → E := fun k ↦ y_star + (1 - ((k : ℝ) + 2)⁻¹) • (z - y_star)
  have hp_ball : ∀ k : ℕ, p k ∈ Metric.ball y_star ρ := by
    intro k
    have hinv_lt : ((k : ℝ) + 2)⁻¹ < 1 :=
      inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
    have hinv_pos : (0 : ℝ) < ((k : ℝ) + 2)⁻¹ := inv_pos.mpr (by positivity)
    rw [Metric.mem_ball, dist_eq_norm]
    simp only [p, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (sub_pos.mpr hinv_lt), mem_sphere_iff_norm.mp hz]
    nlinarith
  have hp_tendsto : Tendsto p atTop (𝓝 z) := by
    have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
    have hcoef : Tendsto (fun k : ℕ ↦ 1 - ((k : ℝ) + 2)⁻¹) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
    simpa [p] using (tendsto_const_nhds (x := y_star)).add (hcoef.smul_const (z - y_star))
  have hp_nhdsW : Tendsto p atTop (𝓝[Metric.closedBall y_star ρ] z) :=
    tendsto_nhdsWithin_iff.mpr ⟨hp_tendsto,
      Filter.Eventually.of_forall fun k ↦ ball_subset_closedBall (hp_ball k)⟩
  exact ge_of_tendsto ((hw_cont z (sphere_subset_closedBall hz)).tendsto.comp hp_nhdsW)
    (Filter.Eventually.of_forall fun k ↦ (hw_pos (p k) (hp_ball k)).le)

omit [Nontrivial E] in
private lemma mp_hyperplane_deriv_neg
    {c e : E} {R μ K : ℝ} (he : ‖e‖ = 1) (hμ0 : 0 < μ) (hK : 0 ≤ K)
    {u : E → ℝ} (hu_c2 : ContDiffOn ℝ 2 u (Metric.closedBall c R))
    (hw_cd : ∀ x ∈ movingPlaneCap c e R μ,
      ContDiffAt ℝ 2 (fun z ↦ u (movingPlaneReflect c e μ he z) - u z) x)
    (hw_super : ∀ x ∈ movingPlaneCap c e R μ,
      Δ (fun z ↦ u (movingPlaneReflect c e μ he z) - u z) x +
        fderiv ℝ (fun z ↦ u (movingPlaneReflect c e μ he z) - u z) x 0 ≤
      K * (u (movingPlaneReflect c e μ he x) - u x))
    (hw_pos : ∀ x ∈ movingPlaneCap c e R μ, 0 < u (movingPlaneReflect c e μ he x) - u x) :
    ∀ y ∈ Metric.ball c R, ⟪y - c, e⟫_ℝ = μ → fderiv ℝ u y e < 0 := by
  intro y hy hy_inner
  let refl := movingPlaneReflect c e μ he
  let w : E → ℝ := fun x ↦ u (refl x) - u x
  have hee : ⟪e, e⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  have hy_norm : ‖y - c‖ < R := mem_ball_iff_norm.mp hy
  let ρ : ℝ := (R - ‖y - c‖) / 3
  have hρ : 0 < ρ := by dsimp only [ρ]; linarith
  let y_star : E := y + ρ • e
  have he_neg : ‖-e‖ = 1 := by rw [norm_neg, he]
  have hy_star_eq : y_star + ρ • (-e) = y := by simp [y_star]
  have hy_star_y : ‖y_star - y‖ = ρ := by simp [y_star, norm_smul, he, abs_of_pos hρ]
  have hinner_ge : ∀ z : E, ‖z - y_star‖ ≤ ρ → μ + ρ - ‖z - y_star‖ ≤ ⟪z - c, e⟫_ℝ := by
    intro z _
    have habs : -‖z - y_star‖ ≤ ⟪z - y_star, e⟫_ℝ := by
      have h1 : |⟪z - y_star, e⟫_ℝ| ≤ ‖z - y_star‖ := by
        calc |⟪z - y_star, e⟫_ℝ| ≤ ‖z - y_star‖ * ‖e‖ := abs_real_inner_le_norm _ _
          _ = ‖z - y_star‖ := by rw [he, mul_one]
      exact (abs_le.mp h1).1
    have hdecomp : z - c = (z - y_star) + ρ • e + (y - c) := by simp [y_star]; abel
    rw [hdecomp, inner_add_left, inner_add_left, real_inner_smul_left, hee, mul_one, hy_inner]
    linarith
  have hball_sub_cap : Metric.ball y_star ρ ⊆ movingPlaneCap c e R μ := by
    intro z hz
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have htri : ‖z - c‖ ≤ ‖z - y_star‖ + ‖y_star - y‖ + ‖y - c‖ := by
      calc ‖z - c‖ = ‖(z - y_star) + (y_star - y) + (y - c)‖ := by congr 1; abel
        _ ≤ ‖(z - y_star) + (y_star - y)‖ + ‖y - c‖ := norm_add_le _ _
        _ ≤ ‖z - y_star‖ + ‖y_star - y‖ + ‖y - c‖ := add_le_add (norm_add_le _ _) le_rfl
    rw [mem_movingPlaneCap_iff, Metric.mem_ball, dist_eq_norm]
    refine ⟨?_, by linarith [hinner_ge z hz.le]⟩
    dsimp only [ρ] at hz hy_star_y
    linarith
  have hcball_sub_oball : Metric.closedBall y_star ρ ⊆ Metric.ball c R := by
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    rw [Metric.mem_ball, dist_eq_norm]
    have htri : ‖z - c‖ ≤ ‖z - y_star‖ + ‖y_star - y‖ + ‖y - c‖ := by
      calc ‖z - c‖ = ‖(z - y_star) + (y_star - y) + (y - c)‖ := by congr 1; abel
        _ ≤ ‖(z - y_star) + (y_star - y)‖ + ‖y - c‖ := norm_add_le _ _
        _ ≤ ‖z - y_star‖ + ‖y_star - y‖ + ‖y - c‖ := add_le_add (norm_add_le _ _) le_rfl
    dsimp only [ρ] at hz hy_star_y
    linarith
  have hw_cont_y : ContinuousOn w (Metric.closedBall y_star ρ) := by
    refine (hu_c2.continuousOn.comp (movingPlaneReflect c e μ he).continuous.continuousOn
      fun z hz ↦ ?_).sub (hu_c2.continuousOn.mono (hcball_sub_oball.trans ball_subset_closedBall))
    exact movingPlaneReflect_mem_closedBall he hμ0.le
      (ball_subset_closedBall (hcball_sub_oball hz))
      (by linarith [hinner_ge z (mem_closedBall_iff_norm.mp hz), mem_closedBall_iff_norm.mp hz])
  have hwy0 : w y = 0 := by simp [w, refl, movingPlaneReflect_eq_self_of_inner_eq he hy_inner]
  have hu_diff_y : DifferentiableAt ℝ u y :=
    (hu_c2.contDiffAt (Filter.mem_of_superset (isOpen_ball.mem_nhds hy)
      ball_subset_closedBall)).differentiableAt (by norm_num)
  have hw_diff_y : DifferentiableAt ℝ w y := by
    have hr_fix : refl y = y := movingPlaneReflect_eq_self_of_inner_eq he hy_inner
    exact ((hr_fix.symm ▸ hu_diff_y).comp y
      (hasFDerivAt_movingPlaneReflect c e μ he y).differentiableAt).sub hu_diff_y
  have hhopf := TauCeti.fderiv_neg_of_laplacian_add_fderiv_le_mul_of_gt_ball_of_ge_sphere
    (u := w) (c := fun _ ↦ K) (b := 0) (y := y_star) (e := -e) (R := ρ) (β := 0) (γ := K)
    hρ he_neg hw_cont_y (fun z hz ↦ hw_cd z (hball_sub_cap hz)) (hy_star_eq.symm ▸ hw_diff_y)
    (fun _ _ ↦ hK) (fun _ _ ↦ le_rfl) (fun _ _ ↦ by simp)
    (fun z hz ↦ hw_super z (hball_sub_cap hz))
    (by rw [hy_star_eq, hwy0])
    (fun z hz ↦ by rw [hy_star_eq, hwy0]; exact hw_pos z (hball_sub_cap hz))
    (fun z hz ↦ by
      rw [hy_star_eq, hwy0]
      exact ge_of_ball_pos_on_sphere hρ hw_cont_y
        (fun z' hz' ↦ hw_pos z' (hball_sub_cap hz')) hz)
  rw [hy_star_eq, map_neg] at hhopf
  have hdw_pos : 0 < fderiv ℝ w y e := by linarith
  have hdw_eq := fderiv_movingPlaneReflect_sub_apply_self_of_inner_eq he hy_inner hu_diff_y
  change fderiv ℝ w y e = -(2 : ℝ) • fderiv ℝ u y e at hdw_eq
  rw [hdw_eq, smul_eq_mul] at hdw_pos
  linarith

omit [Nontrivial E] in
private lemma mp_step1_cap_pos_and_hyperplane_deriv
    {c e : E} {R μ M K : ℝ} (hR : 0 < R) (he : ‖e‖ = 1) (hμ0 : 0 < μ) (hμR : μ < R)
    (hK : 0 ≤ K) {f₁ f₂ : ℝ → ℝ} (hf₂ : Monotone f₂)
    (hf₁_lip : ∀ a ∈ Set.Icc (0 : ℝ) M, ∀ b ∈ Set.Icc (0 : ℝ) M, |f₁ a - f₁ b| ≤ K * |a - b|)
    {u : E → ℝ} (hu_c2 : ContDiffOn ℝ 2 u (Metric.closedBall c R))
    (hu_pos : ∀ x ∈ Metric.ball c R, 0 < u x) (hu_bdry : ∀ x ∈ Metric.sphere c R, u x = 0)
    (hu_max : ∀ x ∈ Metric.closedBall c R, u x ≤ M)
    (hu_pde : ∀ x ∈ Metric.ball c R, -Δ u x = f₁ (u x) + f₂ (u x))
    (hw_nonneg : ∀ x ∈ movingPlaneCap c e R μ, 0 ≤ u (movingPlaneReflect c e μ he x) - u x) :
    (∀ x ∈ movingPlaneCap c e R μ, 0 < u (movingPlaneReflect c e μ he x) - u x) ∧
      (∀ y ∈ Metric.ball c R, ⟪y - c, e⟫_ℝ = μ → fderiv ℝ u y e < 0) := by
  obtain ⟨hw_cd, hw_super⟩ :=
    mp_cap_diff_super he hμ0 hf₂ hf₁_lip hu_c2 hu_pos hu_max hu_pde hw_nonneg
  have hw_pos := mp_cap_pos hR he hμ0 hμR hK hu_c2 hu_pos hu_bdry hw_nonneg hw_cd hw_super
  exact ⟨hw_pos, mp_hyperplane_deriv_neg he hμ0 hK hu_c2 hw_cd hw_super hw_pos⟩

omit [FiniteDimensional ℝ E] [Nontrivial E] in
private lemma mem_ball_segment_refl {c e : E} {R lam : ℝ} (he : ‖e‖ = 1)
    {x : E} (hx_ball : x ∈ Metric.ball c R)
    (hrx_ball : movingPlaneReflect c e lam he x ∈ Metric.ball c R)
    (hx_in : lam < ⟪x - c, e⟫_ℝ) :
    let rx := movingPlaneReflect c e lam he x
    let s := 2 * (⟪x - c, e⟫_ℝ - lam)
    0 < s ∧ rx + s • e = x ∧ ∀ t ∈ Set.Icc 0 s, rx + t • e ∈ Metric.ball c R := by
  let rx := movingPlaneReflect c e lam he x
  let s := 2 * (⟪x - c, e⟫_ℝ - lam)
  have hs : 0 < s := by dsimp only [s]; linarith
  have hx_eq : rx + s • e = x := by dsimp only [rx, s]; rw [movingPlaneReflect_apply]; abel
  refine ⟨hs, hx_eq, fun t ht ↦ ?_⟩
  let θ : ℝ := t / s
  have hθ0 : 0 ≤ θ := div_nonneg ht.1 hs.le
  have hθ1 : θ ≤ 1 := (div_le_one hs).mpr ht.2
  have hcomb : rx + t • e = (1 - θ) • rx + θ • x := by
    have ht_eq : t = θ * s := (div_mul_cancel₀ t hs.ne').symm
    calc rx + t • e = rx + (θ * s) • e := by rw [ht_eq]
      _ = rx + θ • (s • e) := by rw [mul_smul]
      _ = rx + θ • (x - rx) := by rw [← hx_eq, add_sub_cancel_left]
      _ = (1 - θ) • rx + θ • x := by rw [sub_smul, one_smul, smul_sub]; abel
  rw [hcomb]
  exact (convex_ball c R) hrx_ball hx_ball (sub_nonneg.mpr hθ1) hθ0 (sub_add_cancel 1 θ)

private lemma mp_init_near_bdry
    {c e : E} {R : ℝ} (hR : 0 < R) (he : ‖e‖ = 1)
    {f₁ f₂ : ℝ → ℝ} (hf₁ : LocallyLipschitz f₁) (hf₂ : Monotone f₂)
    {u : E → ℝ} (hu_c2 : ContDiffOn ℝ 2 u (Metric.closedBall c R))
    (hu_pos : ∀ x ∈ Metric.ball c R, 0 < u x) (hu_bdry : ∀ x ∈ Metric.sphere c R, u x = 0)
    (hu_pde : ∀ x ∈ Metric.ball c R, -Δ u x = f₁ (u x) + f₂ (u x))
    (hu_diff : ∀ z ∈ Metric.ball c R, DifferentiableAt ℝ u z) :
    ∃ μ₁ ∈ Set.Ico 0 R, ∀ lam ∈ Set.Ioo μ₁ R, ∀ x ∈ movingPlaneCap c e R lam,
      0 ≤ u (movingPlaneReflect c e lam he x) - u x := by
  have hee : ⟪e, e⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  let xe : E := c + R • e
  have hxe_sph : xe ∈ Metric.sphere c R := by
    rw [mem_sphere_iff_norm]; simp [xe, norm_smul, he, abs_of_pos hR]
  have hxe_inner : 0 < ⟪xe - c, e⟫_ℝ := by
    dsimp only [xe]
    rw [add_sub_cancel_left, real_inner_smul_left, hee, mul_one]
    exact hR
  obtain ⟨δ₀, hδ₀, hmono_xe⟩ := exists_ball_fderiv_neg_of_mem_sphere_inner_pos
    hR hf₁ hf₂ hu_c2 hu_pos hu_bdry hu_pde hxe_sph hxe_inner
  let μ₁ : ℝ := R - min (R / 2) (δ₀ ^ 2 / (4 * R))
  have hmin_pos : 0 < min (R / 2) (δ₀ ^ 2 / (4 * R)) := lt_min (by positivity) (by positivity)
  have hμ₁_nonneg : 0 ≤ μ₁ := by dsimp only [μ₁]; linarith [min_le_left (R / 2) (δ₀ ^ 2 / (4 * R))]
  have hμ₁_lt_R : μ₁ < R := by dsimp only [μ₁]; linarith
  refine ⟨μ₁, ⟨hμ₁_nonneg, hμ₁_lt_R⟩, fun lam hlam x hx ↦ ?_⟩
  obtain ⟨hx_ball, hx_in⟩ := mem_movingPlaneCap_iff.mp hx
  have hlam_pos : 0 < lam := hμ₁_nonneg.trans_lt hlam.1
  let rx : E := movingPlaneReflect c e lam he x
  have hrx_ball : rx ∈ Metric.ball c R := movingPlaneReflect_mem_ball he hlam_pos.le hx_ball hx_in
  obtain ⟨hs, hx_eq, hseg_ball⟩ := mem_ball_segment_refl he hx_ball hrx_ball hx_in
  have hseg_xe : ∀ t ∈ Set.Icc 0 (2 * (⟪x - c, e⟫_ℝ - lam)), rx + t • e ∈ Metric.ball xe δ₀ := by
    intro t ht
    rw [Metric.mem_ball, dist_eq_norm]
    let z := rx + t • e
    have hz_norm : ‖z - c‖ < R := mem_ball_iff_norm.mp (hseg_ball t ht)
    have hz_inner : 2 * lam - R < ⟪z - c, e⟫_ℝ := by
      have hx_inner_lt : ⟪x - c, e⟫_ℝ < R := by
        calc ⟪x - c, e⟫_ℝ ≤ ‖x - c‖ * ‖e‖ := real_inner_le_norm _ _
          _ = ‖x - c‖ := by rw [he, mul_one]
          _ < R := mem_ball_iff_norm.mp hx_ball
      have hzc : z - c = (rx - c) + t • e := by dsimp only [z]; abel
      rw [hzc, inner_add_left, inner_movingPlaneReflect_sub_center, real_inner_smul_left, hee,
        mul_one]
      linarith [ht.1]
    have hsq : ‖z - xe‖ ^ 2 < δ₀ ^ 2 := by
      have hrew : z - xe = (z - c) - R • e := by dsimp only [xe]; abel
      rw [hrew, norm_sub_sq_real, real_inner_smul_right, norm_smul, he, mul_one,
        Real.norm_eq_abs, abs_of_pos hR]
      have hRlam : 4 * R * (R - lam) ≤ δ₀ ^ 2 := by
        have h3 : R - lam ≤ δ₀ ^ 2 / (4 * R) :=
          (by linarith [hlam.1] : R - lam ≤ R - μ₁).trans
            (by dsimp only [μ₁]; linarith [min_le_right (R / 2) (δ₀ ^ 2 / (4 * R))])
        have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 4 * R)
        field_simp [hR.ne'] at h4
        linarith
      nlinarith [norm_nonneg (z - c)]
    nlinarith [norm_nonneg (z - xe)]
  obtain ⟨t, ht, hmvt⟩ := exists_fderiv_eq_slope_along_dir hs fun t ht ↦
    hu_diff (rx + t • e) (hseg_ball t ht)
  rw [hx_eq] at hmvt
  have hderiv_neg : fderiv ℝ u (rx + t • e) e < 0 :=
    hmono_xe (rx + t • e) (Set.mem_inter (hseg_xe t (Ioo_subset_Icc_self ht))
      (hseg_ball t (Ioo_subset_Icc_self ht)))
  have hux_lt : u x - u rx < 0 := by rw [hmvt]; exact mul_neg_of_pos_of_neg hs hderiv_neg
  linarith

omit [FiniteDimensional ℝ E] [Nontrivial E] in
private lemma mp_cap_nonneg_of_above
    {c e : E} {R μ₀ : ℝ} (he : ‖e‖ = 1) (hμ₀_nonneg : 0 ≤ μ₀) (hμ₀_lt_R : μ₀ < R)
    {u : E → ℝ} (hu_cont : ContinuousOn u (Metric.closedBall c R))
    (h_above : ∀ lam ∈ Set.Ioo μ₀ R, ∀ x ∈ movingPlaneCap c e R lam,
      0 ≤ u (movingPlaneReflect c e lam he x) - u x) :
    ∀ x ∈ movingPlaneCap c e R μ₀, 0 ≤ u (movingPlaneReflect c e μ₀ he x) - u x := by
  intro x hx
  obtain ⟨hx_ball, hx_in⟩ := mem_movingPlaneCap_iff.mp hx
  let d : ℝ := min (R - μ₀) (⟪x - c, e⟫_ℝ - μ₀)
  have hd : 0 < d := lt_min (by linarith) (by linarith)
  let lam_n : ℕ → ℝ := fun n ↦ μ₀ + d / ((n : ℝ) + 2)
  have hlam_gt : ∀ n : ℕ, μ₀ < lam_n n := fun n ↦ lt_add_of_pos_right μ₀ (by positivity)
  have hlam_lt_R : ∀ n : ℕ, lam_n n < R := fun n ↦ by
    have hdiv : d / ((n : ℝ) + 2) < d := div_lt_self hd (by linarith [Nat.cast_nonneg (α := ℝ) n])
    dsimp only [lam_n]; linarith [min_le_left (R - μ₀) (⟪x - c, e⟫_ℝ - μ₀)]
  have hlam_lt_in : ∀ n : ℕ, lam_n n < ⟪x - c, e⟫_ℝ := fun n ↦ by
    have hdiv : d / ((n : ℝ) + 2) < d := div_lt_self hd (by linarith [Nat.cast_nonneg (α := ℝ) n])
    dsimp only [lam_n]; linarith [min_le_right (R - μ₀) (⟪x - c, e⟫_ℝ - μ₀)]
  have hlam_tendsto : Tendsto lam_n atTop (𝓝 μ₀) := by
    have h1 : Tendsto (fun n : ℕ ↦ d / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
    simpa [lam_n] using tendsto_const_nhds.add h1
  have hrefl_tendsto : Tendsto (fun n ↦ movingPlaneReflect c e (lam_n n) he x) atTop
      (𝓝 (movingPlaneReflect c e μ₀ he x)) := by
    have hc : Continuous (fun μ : ℝ ↦ movingPlaneReflect c e μ he x) := by
      simp only [movingPlaneReflect_apply]; fun_prop
    exact hc.continuousAt.tendsto.comp hlam_tendsto
  have hrefl_mem : ∀ n : ℕ, movingPlaneReflect c e (lam_n n) he x ∈ Metric.closedBall c R :=
    fun n ↦ ball_subset_closedBall (movingPlaneReflect_mem_ball he
      (hμ₀_nonneg.trans (hlam_gt n).le) hx_ball (hlam_lt_in n))
  have hrefl0_mem : movingPlaneReflect c e μ₀ he x ∈ Metric.closedBall c R :=
    movingPlaneReflect_mem_closedBall he hμ₀_nonneg (ball_subset_closedBall hx_ball) hx_in.le
  have hval_tendsto : Tendsto (fun n ↦ u (movingPlaneReflect c e (lam_n n) he x) - u x)
      atTop (𝓝 (u (movingPlaneReflect c e μ₀ he x) - u x)) :=
    ((hu_cont _ hrefl0_mem).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hrefl_tendsto, Filter.Eventually.of_forall hrefl_mem⟩)).sub
      tendsto_const_nhds
  exact ge_of_tendsto hval_tendsto (Filter.Eventually.of_forall fun n ↦
    h_above (lam_n n) ⟨hlam_gt n, hlam_lt_R n⟩ x
      (mem_movingPlaneCap_iff.mpr ⟨hx_ball, hlam_lt_in n⟩))

omit [Nontrivial E] in
private lemma mp_limit_point_on_hyperplane
    {c e : E} {R μ₀ : ℝ} (he : ‖e‖ = 1) (hμ₀_pos : 0 < μ₀)
    {u : E → ℝ} (hu_cont : ContinuousOn u (Metric.closedBall c R))
    (hu_pos : ∀ x ∈ Metric.ball c R, 0 < u x) (hu_bdry : ∀ x ∈ Metric.sphere c R, u x = 0)
    (hw_μ₀_pos : ∀ x ∈ movingPlaneCap c e R μ₀, 0 < u (movingPlaneReflect c e μ₀ he x) - u x)
    (hex_seq : ∀ k : ℕ, ∃ lam ∈ Set.Ioo (max (μ₀ / 2) (μ₀ - ((k : ℝ) + 1)⁻¹)) μ₀,
      ∃ x ∈ movingPlaneCap c e R lam, u (movingPlaneReflect c e lam he x) - u x < 0) :
    ∃ (xbar : E) (lam_seq : ℕ → ℝ) (x_seq : ℕ → E),
      xbar ∈ Metric.closedBall c R ∧ ⟪xbar - c, e⟫_ℝ = μ₀ ∧
        Tendsto lam_seq atTop (𝓝 μ₀) ∧ Tendsto x_seq atTop (𝓝 xbar) ∧
        (∀ k, μ₀ / 2 < lam_seq k ∧ lam_seq k < μ₀) ∧
        (∀ k, x_seq k ∈ movingPlaneCap c e R (lam_seq k)) ∧
        (∀ k, u (movingPlaneReflect c e (lam_seq k) he (x_seq k)) - u (x_seq k) < 0) := by
  classical
  choose lam_k hlam_k x_k hx_k hw_k_neg using hex_seq
  have hlam_k_tendsto : Tendsto lam_k atTop (𝓝 μ₀) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (g := fun k : ℕ ↦ μ₀ - ((k : ℝ) + 1)⁻¹) (h := fun _ : ℕ ↦ μ₀) ?_ tendsto_const_nhds
      (fun k ↦ (le_max_right _ _).trans (hlam_k k).1.le) (fun k ↦ (hlam_k k).2.le)
    have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
    simpa using (tendsto_const_nhds (x := μ₀)).sub hinv
  obtain ⟨xbar, hxbar_cball, φ, hφ_mono, hxφ_tendsto⟩ :=
    (isCompact_closedBall c R).tendsto_subseq fun k ↦
      ball_subset_closedBall (mem_movingPlaneCap_iff.mp (hx_k k)).1
  have hlamφ_tendsto : Tendsto (lam_k ∘ φ) atTop (𝓝 μ₀) :=
    hlam_k_tendsto.comp hφ_mono.tendsto_atTop
  have hxbar_inner_ge : μ₀ ≤ ⟪xbar - c, e⟫_ℝ := by
    have hlim : Tendsto (fun k ↦ ⟪x_k (φ k) - c, e⟫_ℝ) atTop (𝓝 ⟪xbar - c, e⟫_ℝ) :=
      ((continuous_id.sub continuous_const).inner continuous_const).continuousAt.tendsto.comp
        hxφ_tendsto
    exact le_of_tendsto_of_tendsto hlamφ_tendsto hlim
      (Filter.Eventually.of_forall fun k ↦ (mem_movingPlaneCap_iff.mp (hx_k (φ k))).2.le)
  have hreflφ_tendsto : Tendsto (fun k ↦ movingPlaneReflect c e (lam_k (φ k)) he (x_k (φ k)))
      atTop (𝓝 (movingPlaneReflect c e μ₀ he xbar)) := by
    have hc : Continuous (fun p : ℝ × E ↦ movingPlaneReflect c e p.1 he p.2) := by
      simp only [movingPlaneReflect_apply]; fun_prop
    exact hc.continuousAt.tendsto.comp (hlamφ_tendsto.prodMk_nhds hxφ_tendsto)
  have hreflφ_mem : ∀ k,
      movingPlaneReflect c e (lam_k (φ k)) he (x_k (φ k)) ∈ Metric.closedBall c R := fun k ↦
    ball_subset_closedBall (movingPlaneReflect_mem_ball he
      (le_trans (by positivity) ((le_max_left (μ₀ / 2) _).trans (hlam_k (φ k)).1.le))
      (mem_movingPlaneCap_iff.mp (hx_k (φ k))).1 (mem_movingPlaneCap_iff.mp (hx_k (φ k))).2)
  have hrefl0_xbar : movingPlaneReflect c e μ₀ he xbar ∈ Metric.closedBall c R :=
    movingPlaneReflect_mem_closedBall he hμ₀_pos.le hxbar_cball hxbar_inner_ge
  have hw_xbar_le : u (movingPlaneReflect c e μ₀ he xbar) - u xbar ≤ 0 := by
    have h1 := (hu_cont _ hrefl0_xbar).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hreflφ_tendsto, Filter.Eventually.of_forall hreflφ_mem⟩)
    have h2 := (hu_cont _ hxbar_cball).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hxφ_tendsto,
        Filter.Eventually.of_forall fun k ↦
          ball_subset_closedBall (mem_movingPlaneCap_iff.mp (hx_k (φ k))).1⟩)
    exact le_of_tendsto (h1.sub h2) (Filter.Eventually.of_forall fun k ↦ (hw_k_neg (φ k)).le)
  have hxbar_inner : ⟪xbar - c, e⟫_ℝ = μ₀ := by
    by_contra! hne_in
    have hgt_in : μ₀ < ⟪xbar - c, e⟫_ℝ := lt_of_le_of_ne hxbar_inner_ge (Ne.symm hne_in)
    rcases (mem_closedBall.mp hxbar_cball).lt_or_eq with hlt | heq
    · exact not_lt_of_ge hw_xbar_le (hw_μ₀_pos xbar (mem_movingPlaneCap_iff.mpr ⟨hlt, hgt_in⟩))
    · have hrz : movingPlaneReflect c e μ₀ he xbar ∈ Metric.ball c R :=
        movingPlaneReflect_mem_ball_of_mem_closedBall he hμ₀_pos hxbar_cball hgt_in
      have hw_pos_bdry : 0 < u (movingPlaneReflect c e μ₀ he xbar) - u xbar := by
        simp only [hu_bdry xbar heq, sub_zero]; exact hu_pos _ hrz
      exact not_lt_of_ge hw_xbar_le hw_pos_bdry
  exact ⟨xbar, lam_k ∘ φ, x_k ∘ φ, hxbar_cball, hxbar_inner, hlamφ_tendsto, hxφ_tendsto,
    fun k ↦ ⟨(le_max_left _ _).trans_lt (hlam_k (φ k)).1, (hlam_k (φ k)).2⟩,
    fun k ↦ hx_k (φ k), fun k ↦ hw_k_neg (φ k)⟩

omit [FiniteDimensional ℝ E] [Nontrivial E] in
private lemma mp_exists_pos_deriv_seq_tendsto
    {c e xbar : E} {R μ₀ : ℝ} (he : ‖e‖ = 1) (hμ₀_pos : 0 < μ₀)
    {u : E → ℝ} (hu_diff : ∀ z ∈ Metric.ball c R, DifferentiableAt ℝ u z)
    {lam_seq : ℕ → ℝ} {x_seq : ℕ → E}
    (hxbar_inner : ⟪xbar - c, e⟫_ℝ = μ₀)
    (hlam_tendsto : Tendsto lam_seq atTop (𝓝 μ₀))
    (hx_tendsto : Tendsto x_seq atTop (𝓝 xbar))
    (hlam_mem : ∀ k, μ₀ / 2 < lam_seq k ∧ lam_seq k < μ₀)
    (hx_mem : ∀ k, x_seq k ∈ movingPlaneCap c e R (lam_seq k))
    (hw_neg : ∀ k, u (movingPlaneReflect c e (lam_seq k) he (x_seq k)) - u (x_seq k) < 0) :
    ∃ ξ : ℕ → E,
      (∀ k, ξ k ∈ Metric.ball c R) ∧ Tendsto ξ atTop (𝓝 xbar) ∧ ∀ k, 0 < fderiv ℝ u (ξ k) e := by
  classical
  have hex_ξ : ∀ k : ℕ, ∃ ξ ∈ Metric.ball c R,
      ‖ξ - x_seq k‖ ≤ 2 * (⟪x_seq k - c, e⟫_ℝ - lam_seq k) ∧ 0 < fderiv ℝ u ξ e := by
    intro k
    have hk_cap := mem_movingPlaneCap_iff.mp (hx_mem k)
    have hlam_pos : 0 < lam_seq k := lt_trans (half_pos hμ₀_pos) (hlam_mem k).1
    let rk := movingPlaneReflect c e (lam_seq k) he (x_seq k)
    have hrk_ball : rk ∈ Metric.ball c R :=
      movingPlaneReflect_mem_ball he hlam_pos.le hk_cap.1 hk_cap.2
    obtain ⟨hsk, hxk_eq, hseg_k⟩ := mem_ball_segment_refl he hk_cap.1 hrk_ball hk_cap.2
    obtain ⟨tk, htk, hmvt⟩ := exists_fderiv_eq_slope_along_dir hsk fun t ht ↦
      hu_diff (rk + t • e) (hseg_k t ht)
    rw [hxk_eq] at hmvt
    have hpos_diff : 0 < u (x_seq k) - u rk := by linarith [hw_neg k]
    have hd_pos : 0 < fderiv ℝ u (rk + tk • e) e := by
      by_contra! hd_le
      have hmul_le : 2 * (⟪x_seq k - c, e⟫_ℝ - lam_seq k) * fderiv ℝ u (rk + tk • e) e ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hsk.le hd_le
      linarith
    refine ⟨rk + tk • e, hseg_k tk (Ioo_subset_Icc_self htk), ?_, hd_pos⟩
    let sk : ℝ := 2 * (⟪x_seq k - c, e⟫_ℝ - lam_seq k)
    have hdiff_eq : (rk + tk • e) - x_seq k = -(sk - tk) • e := by
      rw [← hxk_eq, neg_smul, sub_smul]; abel
    rw [hdiff_eq, norm_smul, norm_neg, he, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (by linarith [htk.2])]
    dsimp only [sk]
    linarith [htk.1]
  choose ξ hξ_ball hξ_dist hξ_deriv using hex_ξ
  refine ⟨ξ, hξ_ball, ?_, hξ_deriv⟩
  have hsk_tendsto : Tendsto (fun k ↦ 2 * (⟪x_seq k - c, e⟫_ℝ - lam_seq k)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k ↦ ⟪x_seq k - c, e⟫_ℝ) atTop (𝓝 ⟪xbar - c, e⟫_ℝ) :=
      ((continuous_id.sub continuous_const).inner continuous_const).continuousAt.tendsto.comp
        hx_tendsto
    rw [hxbar_inner] at h1
    simpa using tendsto_const_nhds.mul (h1.sub hlam_tendsto)
  rw [Metric.tendsto_atTop] at hx_tendsto hsk_tendsto ⊢
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := hx_tendsto (ε / 2) (by positivity)
  obtain ⟨N₂, hN₂⟩ := hsk_tendsto (ε / 2) (by positivity)
  refine ⟨max N₁ N₂, fun k hk ↦ ?_⟩
  have h1 : dist (x_seq k) xbar < ε / 2 := hN₁ k (le_of_max_le_left hk)
  have h2 : dist (2 * (⟪x_seq k - c, e⟫_ℝ - lam_seq k)) 0 < ε / 2 := hN₂ k (le_of_max_le_right hk)
  rw [Real.dist_eq, sub_zero] at h2
  have h3 : dist (ξ k) (x_seq k) ≤ 2 * (⟪x_seq k - c, e⟫_ℝ - lam_seq k) := by
    rw [dist_eq_norm]; exact hξ_dist k
  have h4 : 2 * (⟪x_seq k - c, e⟫_ℝ - lam_seq k) < ε / 2 := (abs_lt.mp h2).2
  exact (dist_triangle (ξ k) (x_seq k) xbar).trans_lt (by linarith)

private lemma mp_sInf_eq_zero
    {c e : E} {R M K : ℝ} (hR : 0 < R) (he : ‖e‖ = 1) (hK : 0 ≤ K)
    {f₁ f₂ : ℝ → ℝ} (hf₁ : LocallyLipschitz f₁) (hf₂ : Monotone f₂)
    (hf₁_lip : ∀ a ∈ Set.Icc (0 : ℝ) M, ∀ b ∈ Set.Icc (0 : ℝ) M, |f₁ a - f₁ b| ≤ K * |a - b|)
    {u : E → ℝ} (hu_c2 : ContDiffOn ℝ 2 u (Metric.closedBall c R))
    (hu_pos : ∀ x ∈ Metric.ball c R, 0 < u x) (hu_bdry : ∀ x ∈ Metric.sphere c R, u x = 0)
    (hu_max : ∀ x ∈ Metric.closedBall c R, u x ≤ M)
    (hu_pde : ∀ x ∈ Metric.ball c R, -Δ u x = f₁ (u x) + f₂ (u x))
    (hu_diff : ∀ z ∈ Metric.ball c R, DifferentiableAt ℝ u z)
    {Λ : Set ℝ} (hΛ_def : Λ = {μ ∈ Set.Ico 0 R | ∀ lam ∈ Set.Ioo μ R,
      ∀ x ∈ movingPlaneCap c e R lam, 0 ≤ u (movingPlaneReflect c e lam he x) - u x})
    (hΛ_bdd : BddBelow Λ)
    (hμ₀_nonneg : 0 ≤ sInf Λ) (hμ₀_lt_R : sInf Λ < R) (hμ₀_mem : sInf Λ ∈ Λ)
    (hw_μ₀_nonneg : ∀ x ∈ movingPlaneCap c e R (sInf Λ),
      0 ≤ u (movingPlaneReflect c e (sInf Λ) he x) - u x) :
    sInf Λ = 0 := by
  let μ₀ := sInf Λ
  by_contra! hμ₀_ne
  have hμ₀_pos : 0 < μ₀ := lt_of_le_of_ne hμ₀_nonneg (Ne.symm hμ₀_ne)
  obtain ⟨hw_μ₀_pos, hderiv_μ₀_neg⟩ := mp_step1_cap_pos_and_hyperplane_deriv
    hR he hμ₀_pos hμ₀_lt_R hK hf₂ hf₁_lip hu_c2 hu_pos hu_bdry hu_max hu_pde hw_μ₀_nonneg
  have hex_seq : ∀ k : ℕ, ∃ lam ∈ Set.Ioo (max (μ₀ / 2) (μ₀ - ((k : ℝ) + 1)⁻¹)) μ₀,
      ∃ x ∈ movingPlaneCap c e R lam, u (movingPlaneReflect c e lam he x) - u x < 0 := by
    intro k
    let τ : ℝ := max (μ₀ / 2) (μ₀ - ((k : ℝ) + 1)⁻¹)
    have hτ_nonneg : 0 ≤ τ := le_max_of_le_left (by positivity)
    have hτ_lt_μ₀ : τ < μ₀ := max_lt (by linarith) (by
      have hinv : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
      linarith)
    have hτ_not_mem : τ ∉ Λ := fun hmem ↦ not_lt_of_ge (csInf_le hΛ_bdd hmem) hτ_lt_μ₀
    have hμ₀_mem' : μ₀ ∈ Λ := hμ₀_mem
    rw [hΛ_def] at hτ_not_mem hμ₀_mem'
    simp only [Set.mem_ofPred_eq, mem_Ico, hτ_nonneg, hτ_lt_μ₀.trans hμ₀_lt_R, and_self,
      true_and, not_forall, not_le] at hτ_not_mem
    obtain ⟨lam, hlam, x, hx, hw_neg⟩ := hτ_not_mem
    have hlam_lt_μ₀ : lam < μ₀ := by
      by_contra! hge
      rcases hge.eq_or_lt with rfl | hgt
      · exact not_lt_of_ge (hw_μ₀_nonneg x hx) hw_neg
      · exact not_lt_of_ge (hμ₀_mem'.2 lam ⟨hgt, hlam.2⟩ x hx) hw_neg
    exact ⟨lam, ⟨hlam.1, hlam_lt_μ₀⟩, x, hx, hw_neg⟩
  obtain ⟨xbar, lam_seq, x_seq, hxbar_cball, hxbar_inner, hlam_t, hx_t, hlam_m, hx_m, hw_neg⟩ :=
    mp_limit_point_on_hyperplane he hμ₀_pos hu_c2.continuousOn hu_pos hu_bdry hw_μ₀_pos hex_seq
  obtain ⟨ξ, hξ_ball, hξ_tendsto, hξ_deriv⟩ := mp_exists_pos_deriv_seq_tendsto he hμ₀_pos
    hu_diff hxbar_inner hlam_t hx_t hlam_m hx_m hw_neg
  rcases (mem_closedBall.mp hxbar_cball).lt_or_eq with hxbar_oball | hxbar_sph
  · have hd_neg : fderiv ℝ u xbar e < 0 := hderiv_μ₀_neg xbar hxbar_oball hxbar_inner
    have hD₁_cont : ContinuousOn (fun z ↦ fderivWithin ℝ u (Metric.closedBall c R) z e)
        (Metric.closedBall c R) :=
      (ContinuousLinearMap.apply ℝ ℝ e).continuous.comp_continuousOn
        (hu_c2.fderivWithin (TauCeti.uniqueDiffOn_closedBall c hR) (m := 1) le_rfl).continuousOn
    have hD₁_xbar : fderivWithin ℝ u (Metric.closedBall c R) xbar e = fderiv ℝ u xbar e := by
      rw [fderivWithin_of_mem_nhds (Filter.mem_of_superset (isOpen_ball.mem_nhds hxbar_oball)
        ball_subset_closedBall)]
    have hD₁_ξ : ∀ k, fderivWithin ℝ u (Metric.closedBall c R) (ξ k) e = fderiv ℝ u (ξ k) e :=
      fun k ↦ by rw [fderivWithin_of_mem_nhds (Filter.mem_of_superset
        (isOpen_ball.mem_nhds (hξ_ball k)) ball_subset_closedBall)]
    have htend_d := (hD₁_cont xbar hxbar_cball).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hξ_tendsto,
        Filter.Eventually.of_forall fun k ↦ ball_subset_closedBall (hξ_ball k)⟩)
    rw [hD₁_xbar] at htend_d
    have hge0 : 0 ≤ fderiv ℝ u xbar e := ge_of_tendsto htend_d
      (Filter.Eventually.of_forall fun k ↦ show 0 ≤ fderivWithin ℝ u (Metric.closedBall c R)
        (ξ k) e by rw [hD₁_ξ k]; exact (hξ_deriv k).le)
    linarith
  · obtain ⟨δ, hδ, hmono_xbar⟩ := exists_ball_fderiv_neg_of_mem_sphere_inner_pos
      hR hf₁ hf₂ hu_c2 hu_pos hu_bdry hu_pde hxbar_sph (by linarith)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hξ_tendsto δ hδ
    have hd_neg : fderiv ℝ u (ξ N) e < 0 :=
      hmono_xbar (ξ N) (Set.mem_inter (hN N le_rfl) (hξ_ball N))
    linarith [hξ_deriv N]

private lemma mp_forall_reflect_ge
    {c e : E} {R : ℝ} (hR : 0 < R) (he : ‖e‖ = 1)
    {f₁ f₂ : ℝ → ℝ} (hf₁ : LocallyLipschitz f₁) (hf₂ : Monotone f₂)
    {u : E → ℝ} (hu_c2 : ContDiffOn ℝ 2 u (Metric.closedBall c R))
    (hu_pos : ∀ x ∈ Metric.ball c R, 0 < u x) (hu_bdry : ∀ x ∈ Metric.sphere c R, u x = 0)
    (hu_pde : ∀ x ∈ Metric.ball c R, -Δ u x = f₁ (u x) + f₂ (u x)) :
    ∀ μ ∈ Set.Ico 0 R, ∀ x ∈ movingPlaneCap c e R μ,
      u x ≤ u (movingPlaneReflect c e μ he x) := by
  obtain ⟨M, K, _, hK, hu_max, hf₁_lip⟩ := exists_lipschitz_bound_on_ball hR hf₁ hu_c2 hu_pos
  have hu_diff : ∀ z ∈ Metric.ball c R, DifferentiableAt ℝ u z := fun z hz ↦
    (hu_c2.contDiffAt (Filter.mem_of_superset (isOpen_ball.mem_nhds hz)
      ball_subset_closedBall)).differentiableAt (by norm_num)
  let Λ : Set ℝ := {μ ∈ Set.Ico 0 R | ∀ lam ∈ Set.Ioo μ R,
    ∀ x ∈ movingPlaneCap c e R lam, 0 ≤ u (movingPlaneReflect c e lam he x) - u x}
  obtain ⟨μ₁, hμ₁_ico, hμ₁_above⟩ :=
    mp_init_near_bdry hR he hf₁ hf₂ hu_c2 hu_pos hu_bdry hu_pde hu_diff
  have hμ₁_mem : μ₁ ∈ Λ := ⟨hμ₁_ico, hμ₁_above⟩
  have hΛ_ne : Λ.Nonempty := ⟨μ₁, hμ₁_mem⟩
  have hΛ_bdd : BddBelow Λ := ⟨0, fun _ hμ ↦ hμ.1.1⟩
  let μ₀ : ℝ := sInf Λ
  have hμ₀_nonneg : 0 ≤ μ₀ := le_csInf hΛ_ne fun _ hμ ↦ hμ.1.1
  have hμ₀_lt_R : μ₀ < R := (csInf_le hΛ_bdd hμ₁_mem).trans_lt hμ₁_ico.2
  have hμ₀_mem : μ₀ ∈ Λ := ⟨⟨hμ₀_nonneg, hμ₀_lt_R⟩, fun lam hlam x hx ↦ by
    obtain ⟨μ, hμ, hμ_lt⟩ := (csInf_lt_iff hΛ_bdd hΛ_ne).mp hlam.1
    exact hμ.2 lam ⟨hμ_lt, hlam.2⟩ x hx⟩
  have hw_μ₀_nonneg := mp_cap_nonneg_of_above he hμ₀_nonneg hμ₀_lt_R hu_c2.continuousOn hμ₀_mem.2
  have hμ₀_eq := mp_sInf_eq_zero hR he hK hf₁ hf₂ hf₁_lip hu_c2 hu_pos hu_bdry hu_max hu_pde
    hu_diff rfl hΛ_bdd hμ₀_nonneg hμ₀_lt_R hμ₀_mem hw_μ₀_nonneg
  rw [show μ₀ = 0 from hμ₀_eq] at hμ₀_mem hw_μ₀_nonneg
  intro μ hμ x hx
  rcases hμ.1.eq_or_lt with rfl | hμ_pos
  · exact sub_nonneg.mp (hw_μ₀_nonneg x hx)
  · exact sub_nonneg.mp (hμ₀_mem.2 μ ⟨hμ_pos, hμ.2⟩ x hx)

end MovingPlaneCore

/-! ### Main Gidas–Ni–Nirenberg theorems on balls and intervals -/

section BallAndInterval

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]

omit [FiniteDimensional ℝ E] [Nontrivial E] in
private lemma mp_center_fderiv_eq_zero {c : E} {R : ℝ} (hR : 0 < R) {u : E → ℝ}
    (hu_c2 : ContDiffOn ℝ 2 u (Metric.closedBall c R))
    (hrefl_eq : ∀ (e : E) (he : ‖e‖ = 1), ∀ x ∈ Metric.closedBall c R,
      u (movingPlaneReflect c e 0 he x) = u x) :
    fderiv ℝ u c = 0 := by
  ext v
  rw [zero_apply]
  rcases eq_or_ne v 0 with rfl | hv
  · exact map_zero _
  · let e : E := ‖v‖⁻¹ • v
    have he : ‖e‖ = 1 := norm_smul_inv_norm hv
    have hv_eq : v = ‖v‖ • e := by
      dsimp only [e]; rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv), one_smul]
    have hcongr : (fun z ↦ u (movingPlaneReflect c e 0 he z)) =ᶠ[𝓝 c] u := by
      filter_upwards [isOpen_ball.mem_nhds (Metric.mem_ball_self hR)] with z hz
      exact hrefl_eq e he z (ball_subset_closedBall hz)
    have hc_nhds : Metric.closedBall c R ∈ 𝓝 c :=
      Filter.mem_of_superset (isOpen_ball.mem_nhds (Metric.mem_ball_self hR)) ball_subset_closedBall
    have hu_diff_c : DifferentiableAt ℝ u c :=
      (hu_c2.contDiffAt hc_nhds).differentiableAt (by norm_num)
    have hfix_c : movingPlaneReflect c e 0 he c = c := by simp [movingPlaneReflect_apply]
    have hfd_eq : fderiv ℝ (fun z ↦ u (movingPlaneReflect c e 0 he z)) c e = fderiv ℝ u c e := by
      rw [hcongr.fderiv_eq]
    rw [fderiv_comp_movingPlaneReflect_apply_self (hfix_c.symm ▸ hu_diff_c), hfix_c] at hfd_eq
    have hce0 : fderiv ℝ u c e = 0 := by linarith
    rw [hv_eq, map_smul, smul_eq_mul, hce0, mul_zero]

omit [FiniteDimensional ℝ E] [Nontrivial E] in
private lemma mp_strict_center_max {c : E} {R : ℝ} {u : E → ℝ}
    (hu_c2 : ContDiffOn ℝ 2 u (Metric.closedBall c R))
    (hdec : ∀ x ∈ Metric.ball c R, x ≠ c → fderiv ℝ u x (x - c) < 0) :
    ∀ x ∈ Metric.closedBall c R, x ≠ c → u x < u c := by
  intro x hx hxc
  let r : ℝ := ‖x - c‖
  have hr : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr hxc)
  have hrR : r ≤ R := mem_closedBall_iff_norm.mp hx
  let e : E := r⁻¹ • (x - c)
  have he : ‖e‖ = 1 := norm_smul_inv_norm (sub_ne_zero.mpr hxc)
  have hx_eq : c + r • e = x := by
    dsimp only [e]; rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel]
  let g : ℝ → ℝ := fun t ↦ u (c + t • e)
  have hg_maps : MapsTo (fun t : ℝ ↦ c + t • e) (Set.Icc 0 r) (Metric.closedBall c R) := by
    intro t ht
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, he, mul_one,
      Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact ht.2.trans hrR
  have hg_cont : ContinuousOn g (Set.Icc 0 r) :=
    hu_c2.continuousOn.comp (continuous_const.add
      (continuous_id.smul continuous_const)).continuousOn hg_maps
  have hg_deriv : ∀ t ∈ Set.Ioo 0 r, HasDerivAt g (fderiv ℝ u (c + t • e) e) t := by
    intro t ht
    have hz_ball : c + t • e ∈ Metric.ball c R := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, he, mul_one,
        Real.norm_eq_abs, abs_of_pos ht.1]
      exact ht.2.trans_le hrR
    have hz_nhds : Metric.closedBall c R ∈ 𝓝 (c + t • e) :=
      Filter.mem_of_superset (isOpen_ball.mem_nhds hz_ball) ball_subset_closedBall
    have hu_diff := (hu_c2.contDiffAt hz_nhds).differentiableAt (by norm_num)
    have hray : HasDerivAt (fun τ : ℝ ↦ c + τ • e) e t := by
      simpa using ((hasDerivAt_id t).smul_const e).const_add c
    exact hu_diff.hasFDerivAt.comp_hasDerivAt t hray
  obtain ⟨t, ht, hslope⟩ := exists_deriv_eq_slope g hr hg_cont fun t ht ↦
    (hg_deriv t ht).differentiableAt.differentiableWithinAt
  rw [(hg_deriv t ht).deriv, sub_zero, eq_div_iff hr.ne'] at hslope
  have hz_ball : c + t • e ∈ Metric.ball c R := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, he, mul_one,
      Real.norm_eq_abs, abs_of_pos ht.1]
    exact ht.2.trans_le hrR
  have hz_ne : c + t • e ≠ c := by
    rw [ne_eq, add_eq_left, smul_eq_zero]
    rintro (rfl | he0)
    · exact ht.1.ne' rfl
    · simp [he0] at he
  have hd_sub := hdec (c + t • e) hz_ball hz_ne
  rw [add_sub_cancel_left, map_smul, smul_eq_mul] at hd_sub
  have hd_neg : fderiv ℝ u (c + t • e) e < 0 := by
    by_contra! hd_ge
    have hmul := mul_nonneg ht.1.le hd_ge
    linarith
  have hg_diff_neg : g r - g 0 < 0 := by rw [← hslope]; exact mul_neg_of_neg_of_pos hd_neg hr
  dsimp only [g] at hg_diff_neg
  rw [hx_eq, zero_smul, add_zero] at hg_diff_neg
  linarith

/-- **Gidas–Ni–Nirenberg theorem on balls.** Let `E` be a finite-dimensional nontrivial real inner
product space, let `c : E` and `R > 0`, and let `u` be `C²` on `Metric.closedBall c R`, strictly
positive on `Metric.ball c R`, and zero on `Metric.sphere c R`, solving `-Δ u = f₁(u) + f₂(u)` on
`Metric.ball c R` with `f₁` locally Lipschitz and `f₂` monotone. Then:
1. `u` is radially symmetric around `c` on `Metric.closedBall c R`;
2. `fderiv ℝ u x (x - c) < 0` for every `x ∈ Metric.ball c R \ {c}`;
3. `fderiv ℝ u c = 0`;
4. `u x < u c` for every `x ∈ Metric.closedBall c R \ {c}`. -/
theorem isRadialAround_and_fderiv_neg_of_laplacian_eq_add
    {c : E} {R : ℝ} (hR : 0 < R)
    {f₁ f₂ : ℝ → ℝ} (hf₁ : LocallyLipschitz f₁) (hf₂ : Monotone f₂)
    {u : E → ℝ}
    (hu_c2 : ContDiffOn ℝ 2 u (Metric.closedBall c R))
    (hu_pos : ∀ x ∈ Metric.ball c R, 0 < u x)
    (hu_bdry : ∀ x ∈ Metric.sphere c R, u x = 0)
    (hu_pde : ∀ x ∈ Metric.ball c R, -Δ u x = f₁ (u x) + f₂ (u x)) :
    IsRadialAround c (Metric.closedBall c R) u ∧
      (∀ x ∈ Metric.ball c R, x ≠ c → fderiv ℝ u x (x - c) < 0) ∧
      (fderiv ℝ u c = 0) ∧
      (∀ x ∈ Metric.closedBall c R, x ≠ c → u x < u c) := by
  have hpos_dir : ∀ (e : E) (he : ‖e‖ = 1), ∀ x ∈ Metric.ball c R, 0 < ⟪x - c, e⟫_ℝ →
      u (movingPlaneReflect c e 0 he x) = u x := by
    intro e he x hx hgt
    have he_neg : ‖-e‖ = 1 := by rw [norm_neg, he]
    have h1 := mp_forall_reflect_ge hR he hf₁ hf₂ hu_c2 hu_pos hu_bdry hu_pde
      0 ⟨le_rfl, hR⟩ x (mem_movingPlaneCap_iff.mpr ⟨hx, hgt⟩)
    let y := movingPlaneReflect c e 0 he x
    have hy_ball : y ∈ Metric.ball c R := movingPlaneReflect_mem_ball he le_rfl hx hgt
    have hy_gt : 0 < ⟪y - c, -e⟫_ℝ := by
      dsimp only [y]; rw [inner_neg_right, inner_movingPlaneReflect_sub_center]; linarith
    have h2 := mp_forall_reflect_ge hR he_neg hf₁ hf₂ hu_c2 hu_pos hu_bdry hu_pde
      0 ⟨le_rfl, hR⟩ y (mem_movingPlaneCap_iff.mpr ⟨hy_ball, hy_gt⟩)
    have hy_refl : movingPlaneReflect c (-e) 0 he_neg y = x := by
      have hrew := movingPlaneReflect_neg_dir c e 0 he he_neg y
      rw [neg_zero] at hrew
      dsimp only [y] at hrew ⊢
      rw [hrew, movingPlaneReflect_involutive]
    rw [hy_refl] at h2
    exact le_antisymm h2 h1
  have hrefl_eq : ∀ (e : E) (he : ‖e‖ = 1), ∀ x ∈ Metric.closedBall c R,
      u (movingPlaneReflect c e 0 he x) = u x := by
    intro e he x hx
    have he_neg : ‖-e‖ = 1 := by rw [norm_neg, he]
    rcases (mem_closedBall.mp hx).lt_or_eq with hx_ball | hx_sph
    · rcases lt_trichotomy ⟪x - c, e⟫_ℝ 0 with hlt | heq | hgt
      · have hgt_neg : 0 < ⟪x - c, -e⟫_ℝ := by rw [inner_neg_right]; linarith
        have hrew := (movingPlaneReflect_neg_dir c e 0 he he_neg x).symm
        rw [neg_zero] at hrew
        rw [hrew]
        exact hpos_dir (-e) he_neg x hx_ball hgt_neg
      · rw [movingPlaneReflect_eq_self_of_inner_eq he heq]
      · exact hpos_dir e he x hx_ball hgt
    · have hnorm : ‖movingPlaneReflect c e 0 he x - c‖ = R := by
        have hsq := norm_movingPlaneReflect_sub_center_sq c e 0 he x
        rw [mem_sphere_iff_norm.mp hx_sph] at hsq
        nlinarith [norm_nonneg (movingPlaneReflect c e 0 he x - c)]
      rw [hu_bdry _ (mem_sphere_iff_norm.mpr hnorm), hu_bdry x hx_sph]
  have hradial : IsRadialAround c (Metric.closedBall c R) u :=
    isRadialAround_of_forall_movingPlaneReflect_zero_eq hrefl_eq
  obtain ⟨M, K, _, hK, hu_max, hf₁_lip⟩ := exists_lipschitz_bound_on_ball hR hf₁ hu_c2 hu_pos
  have hdec : ∀ x ∈ Metric.ball c R, x ≠ c → fderiv ℝ u x (x - c) < 0 := by
    intro x hx hxc
    let r : ℝ := ‖x - c‖
    have hr : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr hxc)
    have hrR : r < R := mem_ball_iff_norm.mp hx
    let e : E := r⁻¹ • (x - c)
    have he : ‖e‖ = 1 := norm_smul_inv_norm (sub_ne_zero.mpr hxc)
    have hxc_eq : x - c = r • e := by
      dsimp only [e]; rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
    have hx_inner : ⟪x - c, e⟫_ℝ = r := by
      rw [hxc_eq, real_inner_smul_left, real_inner_self_eq_norm_sq, he, one_pow, mul_one]
    have hstep1 := (mp_step1_cap_pos_and_hyperplane_deriv hR he hr hrR hK hf₂ hf₁_lip
      hu_c2 hu_pos hu_bdry hu_max hu_pde
      (fun z hz ↦ sub_nonneg.mpr (mp_forall_reflect_ge hR he hf₁ hf₂ hu_c2 hu_pos hu_bdry hu_pde
        r ⟨hr.le, hrR⟩ z hz))).2 x hx hx_inner
    rw [hxc_eq, map_smul, smul_eq_mul]
    exact mul_neg_of_pos_of_neg hr hstep1
  exact ⟨hradial, hdec, mp_center_fderiv_eq_zero hR hu_c2 hrefl_eq,
    mp_strict_center_max hu_c2 hdec⟩

/-- Radial symmetry around `c` on `Metric.closedBall c R` for positive solutions of
`-Δ u = f₁(u) + f₂(u)` on `Metric.ball c R` vanishing on `Metric.sphere c R`. -/
theorem isRadialAround_closedBall_of_laplacian_eq_add
    {c : E} {R : ℝ} (hR : 0 < R)
    {f₁ f₂ : ℝ → ℝ} (hf₁ : LocallyLipschitz f₁) (hf₂ : Monotone f₂)
    {u : E → ℝ}
    (hu_c2 : ContDiffOn ℝ 2 u (Metric.closedBall c R))
    (hu_pos : ∀ x ∈ Metric.ball c R, 0 < u x)
    (hu_bdry : ∀ x ∈ Metric.sphere c R, u x = 0)
    (hu_pde : ∀ x ∈ Metric.ball c R, -Δ u x = f₁ (u x) + f₂ (u x)) :
    IsRadialAround c (Metric.closedBall c R) u :=
  (isRadialAround_and_fderiv_neg_of_laplacian_eq_add hR hf₁ hf₂ hu_c2 hu_pos hu_bdry hu_pde).1

/-- Strict outward radial decrease `fderiv ℝ u x (x - c) < 0` on `Metric.ball c R \ {c}` for
positive solutions of `-Δ u = f₁(u) + f₂(u)` on `Metric.ball c R` vanishing on
`Metric.sphere c R`. -/
theorem fderiv_apply_sub_neg_of_laplacian_eq_add
    {c : E} {R : ℝ} (hR : 0 < R)
    {f₁ f₂ : ℝ → ℝ} (hf₁ : LocallyLipschitz f₁) (hf₂ : Monotone f₂)
    {u : E → ℝ}
    (hu_c2 : ContDiffOn ℝ 2 u (Metric.closedBall c R))
    (hu_pos : ∀ x ∈ Metric.ball c R, 0 < u x)
    (hu_bdry : ∀ x ∈ Metric.sphere c R, u x = 0)
    (hu_pde : ∀ x ∈ Metric.ball c R, -Δ u x = f₁ (u x) + f₂ (u x))
    {x : E} (hx : x ∈ Metric.ball c R) (hxc : x ≠ c) :
    fderiv ℝ u x (x - c) < 0 :=
  (isRadialAround_and_fderiv_neg_of_laplacian_eq_add hR hf₁ hf₂ hu_c2 hu_pos hu_bdry hu_pde).2.1
    x hx hxc

/-- Vanishing of the Fréchet derivative at the center `c` for positive solutions of
`-Δ u = f₁(u) + f₂(u)` on `Metric.ball c R` vanishing on `Metric.sphere c R`. -/
theorem fderiv_center_eq_zero_of_laplacian_eq_add
    {c : E} {R : ℝ} (hR : 0 < R)
    {f₁ f₂ : ℝ → ℝ} (hf₁ : LocallyLipschitz f₁) (hf₂ : Monotone f₂)
    {u : E → ℝ}
    (hu_c2 : ContDiffOn ℝ 2 u (Metric.closedBall c R))
    (hu_pos : ∀ x ∈ Metric.ball c R, 0 < u x)
    (hu_bdry : ∀ x ∈ Metric.sphere c R, u x = 0)
    (hu_pde : ∀ x ∈ Metric.ball c R, -Δ u x = f₁ (u x) + f₂ (u x)) :
    fderiv ℝ u c = 0 :=
  (isRadialAround_and_fderiv_neg_of_laplacian_eq_add hR hf₁ hf₂ hu_c2 hu_pos hu_bdry hu_pde).2.2.1

end BallAndInterval

/-! ### One-dimensional interval specialization -/

section IntervalSpecialization

private lemma laplacian_real_eq_deriv_deriv (u : ℝ → ℝ) (x : ℝ) :
    Δ u x = deriv (deriv u) x := by
  rw [InnerProductSpace.laplacian_eq_iteratedDeriv_real, iteratedDeriv_succ, iteratedDeriv_one]

private lemma interval_ball_bridge {a b : ℝ} (hab : a < b)
    {f₁ f₂ : ℝ → ℝ} (hf₁ : LocallyLipschitz f₁) (hf₂ : Monotone f₂)
    {u : ℝ → ℝ}
    (hu_c2 : ContDiffOn ℝ 2 u (Set.Icc a b))
    (hu_pos : ∀ x ∈ Set.Ioo a b, 0 < u x)
    (hua : u a = 0) (hub : u b = 0)
    (hu_ode : ∀ x ∈ Set.Ioo a b, -deriv (deriv u) x = f₁ (u x) + f₂ (u x)) :
    IsRadialAround ((a + b) / 2) (Metric.closedBall ((a + b) / 2) ((b - a) / 2)) u ∧
      (∀ x ∈ Metric.ball ((a + b) / 2) ((b - a) / 2), x ≠ (a + b) / 2 →
        fderiv ℝ u x (x - (a + b) / 2) < 0) ∧
      (fderiv ℝ u ((a + b) / 2) = 0) := by
  let c : ℝ := (a + b) / 2
  let R : ℝ := (b - a) / 2
  have hR : 0 < R := by dsimp only [R]; linarith
  have hball_eq : Metric.ball c R = Set.Ioo a b := by
    ext x
    rw [Metric.mem_ball, Real.dist_eq, abs_lt, Set.mem_Ioo]
    dsimp only [c, R]
    constructor <;> intro h <;> constructor <;> linarith
  have hcball_eq : Metric.closedBall c R = Set.Icc a b := by
    ext x
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le, Set.mem_Icc]
    dsimp only [c, R]
    constructor <;> intro h <;> constructor <;> linarith
  have hsph_eq : Metric.sphere c R = {a, b} := by
    ext x
    rw [mem_sphere_iff_norm, Real.norm_eq_abs, abs_eq hR.le, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    dsimp only [c, R]
    constructor
    · rintro (h1 | h2)
      · right; linarith
      · left; linarith
    · rintro (rfl | rfl)
      · right; linarith
      · left; linarith
  have hmain := isRadialAround_and_fderiv_neg_of_laplacian_eq_add (c := c) (R := R) hR hf₁ hf₂
    (hcball_eq.symm ▸ hu_c2)
    (fun x hx ↦ hu_pos x (hball_eq ▸ hx))
    (fun x hx ↦ by
      rw [hsph_eq] at hx
      rcases hx with rfl | rfl
      · exact hua
      · exact hub)
    (fun x hx ↦ by
      rw [laplacian_real_eq_deriv_deriv]
      exact hu_ode x (hball_eq ▸ hx))
  exact ⟨hmain.1, hmain.2.1, hmain.2.2.1⟩

/-- **Midpoint reflection symmetry on intervals.** Any `C²` positive solution `u` of
`-u'' = f₁(u) + f₂(u)` on `(a, b)` vanishing at `a` and `b` satisfies `u(a + b - x) = u(x)` for
all `x ∈ [a, b]`. -/
theorem eq_sub_symm_of_Ioo_laplacian_eq_add {a b : ℝ} (hab : a < b)
    {f₁ f₂ : ℝ → ℝ} (hf₁ : LocallyLipschitz f₁) (hf₂ : Monotone f₂)
    {u : ℝ → ℝ}
    (hu_c2 : ContDiffOn ℝ 2 u (Set.Icc a b))
    (hu_pos : ∀ x ∈ Set.Ioo a b, 0 < u x)
    (hua : u a = 0) (hub : u b = 0)
    (hu_ode : ∀ x ∈ Set.Ioo a b, -deriv (deriv u) x = f₁ (u x) + f₂ (u x))
    {x : ℝ} (hx : x ∈ Set.Icc a b) :
    u (a + b - x) = u x := by
  have hrad := (interval_ball_bridge hab hf₁ hf₂ hu_c2 hu_pos hua hub hu_ode).1
  rw [isRadialAround_iff] at hrad
  have hcball_eq : Metric.closedBall ((a + b) / 2) ((b - a) / 2) = Set.Icc a b := by
    ext z
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le, Set.mem_Icc]
    constructor <;> intro h <;> constructor <;> linarith
  have hx_refl : a + b - x ∈ Set.Icc a b := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hnorm : ‖(a + b - x) - (a + b) / 2‖ = ‖x - (a + b) / 2‖ := by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, ← abs_neg]
    congr 1
    ring
  exact hrad (hcball_eq.symm ▸ hx_refl) (hcball_eq.symm ▸ hx) hnorm

/-- **Midpoint critical point on intervals.** Any `C²` positive solution `u` of
`-u'' = f₁(u) + f₂(u)` on `(a, b)` vanishing at `a` and `b` has `deriv u ((a + b) / 2) = 0`. -/
theorem deriv_center_eq_zero_of_Ioo_laplacian_eq_add {a b : ℝ} (hab : a < b)
    {f₁ f₂ : ℝ → ℝ} (hf₁ : LocallyLipschitz f₁) (hf₂ : Monotone f₂)
    {u : ℝ → ℝ}
    (hu_c2 : ContDiffOn ℝ 2 u (Set.Icc a b))
    (hu_pos : ∀ x ∈ Set.Ioo a b, 0 < u x)
    (hua : u a = 0) (hub : u b = 0)
    (hu_ode : ∀ x ∈ Set.Ioo a b, -deriv (deriv u) x = f₁ (u x) + f₂ (u x)) :
    deriv u ((a + b) / 2) = 0 := by
  have h0 := (interval_ball_bridge hab hf₁ hf₂ hu_c2 hu_pos hua hub hu_ode).2.2
  have h1 := congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1) h0
  rwa [← toSpanSingleton_deriv, ContinuousLinearMap.toSpanSingleton_apply, one_smul,
    zero_apply] at h1

/-- **Strict increase on the left half-interval.** Any `C²` positive solution `u` of
`-u'' = f₁(u) + f₂(u)` on `(a, b)` vanishing at `a` and `b` satisfies `0 < deriv u x` for all
`x ∈ (a, (a + b) / 2)`. -/
theorem deriv_pos_of_Ioo_laplacian_eq_add {a b : ℝ} (hab : a < b)
    {f₁ f₂ : ℝ → ℝ} (hf₁ : LocallyLipschitz f₁) (hf₂ : Monotone f₂)
    {u : ℝ → ℝ}
    (hu_c2 : ContDiffOn ℝ 2 u (Set.Icc a b))
    (hu_pos : ∀ x ∈ Set.Ioo a b, 0 < u x)
    (hua : u a = 0) (hub : u b = 0)
    (hu_ode : ∀ x ∈ Set.Ioo a b, -deriv (deriv u) x = f₁ (u x) + f₂ (u x))
    {x : ℝ} (hx : x ∈ Set.Ioo a ((a + b) / 2)) :
    0 < deriv u x := by
  have hdec := (interval_ball_bridge hab hf₁ hf₂ hu_c2 hu_pos hua hub hu_ode).2.1
  have hball_eq : Metric.ball ((a + b) / 2) ((b - a) / 2) = Set.Ioo a b := by
    ext z
    rw [Metric.mem_ball, Real.dist_eq, abs_lt, Set.mem_Ioo]
    constructor <;> intro h <;> constructor <;> linarith
  have hx_mem : x ∈ Metric.ball ((a + b) / 2) ((b - a) / 2) := by
    rw [hball_eq]
    exact ⟨hx.1, by linarith [hx.2]⟩
  have h1 := hdec x hx_mem hx.2.ne
  rw [← toSpanSingleton_deriv, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] at h1
  nlinarith [hx.2]

/-- **Strict decrease on the right half-interval.** Any `C²` positive solution `u` of
`-u'' = f₁(u) + f₂(u)` on `(a, b)` vanishing at `a` and `b` satisfies `deriv u x < 0` for all
`x ∈ ((a + b) / 2, b)`. -/
theorem deriv_neg_of_Ioo_laplacian_eq_add {a b : ℝ} (hab : a < b)
    {f₁ f₂ : ℝ → ℝ} (hf₁ : LocallyLipschitz f₁) (hf₂ : Monotone f₂)
    {u : ℝ → ℝ}
    (hu_c2 : ContDiffOn ℝ 2 u (Set.Icc a b))
    (hu_pos : ∀ x ∈ Set.Ioo a b, 0 < u x)
    (hua : u a = 0) (hub : u b = 0)
    (hu_ode : ∀ x ∈ Set.Ioo a b, -deriv (deriv u) x = f₁ (u x) + f₂ (u x))
    {x : ℝ} (hx : x ∈ Set.Ioo ((a + b) / 2) b) :
    deriv u x < 0 := by
  have hdec := (interval_ball_bridge hab hf₁ hf₂ hu_c2 hu_pos hua hub hu_ode).2.1
  have hball_eq : Metric.ball ((a + b) / 2) ((b - a) / 2) = Set.Ioo a b := by
    ext z
    rw [Metric.mem_ball, Real.dist_eq, abs_lt, Set.mem_Ioo]
    constructor <;> intro h <;> constructor <;> linarith
  have hx_mem : x ∈ Metric.ball ((a + b) / 2) ((b - a) / 2) := by
    rw [hball_eq]
    exact ⟨by linarith [hx.1], hx.2⟩
  have h1 := hdec x hx_mem hx.1.ne'
  rw [← toSpanSingleton_deriv, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] at h1
  nlinarith [hx.1]

end IntervalSpecialization

/-! ### Joint non-vacuity witness and positivity-sharpness counterexample -/

section Witnesses

/-- **Positive paraboloid witness.** In every finite-dimensional real inner product space `E`, for
every center `c : E` and radius `R > 0`, the smooth function `u(x) := R ^ 2 - ‖x - c‖ ^ 2` is
positive on `Metric.ball c R`, vanishes on `Metric.sphere c R`, and solves
`-Δ u x = 2 * Module.finrank ℝ E` on `E`, witnessing joint satisfiability of the Gidas–Ni–Nirenberg
PDE hypotheses. -/
private theorem paraboloid_witness_ball
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (c : E) {R : ℝ} (hR : 0 < R) :
    let u : E → ℝ := fun x ↦ R ^ 2 - ‖x - c‖ ^ 2
    ContDiff ℝ ⊤ u ∧
      (∀ x ∈ Metric.ball c R, 0 < u x) ∧
      (∀ x ∈ Metric.sphere c R, u x = 0) ∧
      (∀ x : E, -Δ u x = 2 * (Module.finrank ℝ E : ℝ)) ∧
      IsRadialAround c (Metric.closedBall c R) u := by
  intro u
  let ρ : ℝ → ℝ := fun t ↦ R ^ 2 - t
  have hρ_cd : ContDiff ℝ 2 ρ := contDiff_const.sub contDiff_id
  have hu_cd : ContDiff ℝ ⊤ u :=
    contDiff_const.sub ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const))
  have hlap : ∀ x : E, -Δ u x = 2 * (Module.finrank ℝ E : ℝ) := by
    intro x
    have hu_eq : u = fun y : E ↦ (fun z : E ↦ ρ (‖z‖ ^ 2)) (y + (-c)) := by
      ext y
      simp only [u, ρ, ← sub_eq_add_neg]
    have htrans := congrFun (TauCeti.laplacian_comp_add_right (fun z : E ↦ ρ (‖z‖ ^ 2)) (-c)) x
    rw [← hu_eq] at htrans
    rw [htrans, ← sub_eq_add_neg,
      ContDiffAt.laplacian_comp_norm_sq (x := x - c) hρ_cd.contDiffAt]
    have hd1 : ∀ s : ℝ, deriv ρ s = -1 := fun s ↦ by
      have h : HasDerivAt (fun t : ℝ ↦ R ^ 2 - t) (-1) s := by
        simpa using (hasDerivAt_id s).const_sub (R ^ 2)
      exact h.deriv
    have hd2 : deriv (deriv ρ) (‖x - c‖ ^ 2) = 0 := by
      have h : deriv ρ = fun _ : ℝ ↦ (-1 : ℝ) := funext hd1
      rw [h, deriv_const]
    rw [hd1, hd2]
    ring
  refine ⟨hu_cd, fun x hx ↦ ?_, fun x hx ↦ ?_, hlap, ?_⟩
  · have hlt : ‖x - c‖ < R := mem_ball_iff_norm.mp hx
    dsimp only [u]
    nlinarith [norm_nonneg (x - c)]
  · dsimp only [u]
    rw [mem_sphere_iff_norm.mp hx, sub_self]
  · rw [isRadialAround_iff]
    intro x _ y _ hnorm
    dsimp only [u]
    rw [hnorm]

/-- **Sharpness of interior positivity.** For every `R > 0`, `u(x) := Real.sin (Real.pi * x / R)`
is smooth on `ℝ`, vanishes at `±R`, and solves `-u''(x) = (Real.pi / R) ^ 2 * u(x)` on
`Set.Ioo (-R) R` with globally Lipschitz right-hand side, yet changes sign and is not radially
symmetric around `0` on `Set.Icc (-R) R`. -/
theorem sin_counterexample_not_isRadialAround {R : ℝ} (hR : 0 < R) :
    ContDiff ℝ ⊤ (fun x : ℝ ↦ Real.sin (Real.pi * x / R)) ∧
      Real.sin (Real.pi * (-R) / R) = 0 ∧
      Real.sin (Real.pi * R / R) = 0 ∧
      (∀ x : ℝ, -deriv (deriv (fun t : ℝ ↦ Real.sin (Real.pi * t / R))) x =
        (Real.pi / R) ^ 2 * Real.sin (Real.pi * x / R)) ∧
      ¬ IsRadialAround (0 : ℝ) (Set.Icc (-R) R) (fun x : ℝ ↦ Real.sin (Real.pi * x / R)) := by
  let u : ℝ → ℝ := fun x ↦ Real.sin (Real.pi * x / R)
  change ContDiff ℝ ⊤ u ∧ u (-R) = 0 ∧ u R = 0 ∧
    (∀ x : ℝ, -deriv (deriv u) x = (Real.pi / R) ^ 2 * u x) ∧
    ¬ IsRadialAround (0 : ℝ) (Set.Icc (-R) R) u
  let freq : ℝ := Real.pi / R
  have hu_eq : u = fun x : ℝ ↦ Real.sin (freq * x) := by
    ext x
    dsimp only [u, freq]
    ring_nf
  have hu_cd : ContDiff ℝ ⊤ u := by
    rw [hu_eq]
    exact Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
  have hd1 : deriv u = fun x : ℝ ↦ freq * Real.cos (freq * x) := by
    ext x
    rw [hu_eq]
    have h1 : HasDerivAt (fun t : ℝ ↦ Real.sin (freq * t)) (Real.cos (freq * x) * (freq * 1)) x :=
      (Real.hasDerivAt_sin (freq * x)).comp x ((hasDerivAt_id x).const_mul freq)
    rw [h1.deriv]
    ring
  have hd2 : ∀ x : ℝ, -deriv (deriv u) x = freq ^ 2 * u x := by
    intro x
    rw [hd1, hu_eq]
    have h2 : HasDerivAt (fun t : ℝ ↦ freq * Real.cos (freq * t))
        (freq * (-Real.sin (freq * x) * (freq * 1))) x :=
      ((Real.hasDerivAt_cos (freq * x)).comp x ((hasDerivAt_id x).const_mul freq)).const_mul freq
    rw [h2.deriv]
    ring
  refine ⟨hu_cd, ?_, ?_, hd2, fun hrad ↦ ?_⟩
  · dsimp only [u]
    have harg : Real.pi * (-R) / R = -Real.pi := by field_simp [hR.ne']
    rw [harg, Real.sin_neg, Real.sin_pi, neg_zero]
  · dsimp only [u]
    have harg : Real.pi * R / R = Real.pi := by field_simp [hR.ne']
    rw [harg, Real.sin_pi]
  · rw [isRadialAround_iff] at hrad
    have hmem1 : R / 2 ∈ Set.Icc (-R) R := ⟨by linarith, by linarith⟩
    have hmem2 : -(R / 2) ∈ Set.Icc (-R) R := ⟨by linarith, by linarith⟩
    have hnorm : ‖-(R / 2) - (0 : ℝ)‖ = ‖R / 2 - (0 : ℝ)‖ := by simp
    have heq := hrad hmem2 hmem1 hnorm
    dsimp only [u] at heq
    have harg1 : Real.pi * (-(R / 2)) / R = -(Real.pi / 2) := by field_simp [hR.ne']
    have harg2 : Real.pi * (R / 2) / R = Real.pi / 2 := by field_simp [hR.ne']
    rw [harg1, harg2, Real.sin_neg, Real.sin_pi_div_two] at heq
    linarith

end Witnesses

end PaperLib.MovingPlanes

end

end
