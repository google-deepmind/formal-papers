/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.MeromorphicNormal.Marty

import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Zalcman's Rescaling Lemma and Royden's Normality Criterion

This module proves the general two-function identity theorem for holomorphic maps
`ℂ → OnePoint ℂ` on preconnected open planar sets, establishes Zalcman's rescaling lemma (in
strong normalized form, exact `↔` equivalence, sequential form, and domain-level form), and
derives Royden's differential-inequality normality criterion together with its sharpness on the
unit disc, all under standard Lean axioms.

## Main declarations

* `Complex.eqOn_of_mdifferentiableOn_of_eventuallyEq`,
  `Complex.eq_of_mdifferentiable_of_eventuallyEq`: identity theorem for two holomorphic maps
  `ℂ → OnePoint ℂ` agreeing on a neighborhood of a point.
* `Complex.exists_zalcman_rescaling_of_not_isNormalMeromorphicAt`,
  `Complex.not_isNormalMeromorphicAt_iff_zalcman`,
  `Complex.exists_zalcman_rescaling_of_not_isNormalMeromorphicSeqAt`,
  `Complex.not_isNormalMeromorphicSeqAt_iff_zalcman`,
  `Complex.exists_zalcman_rescaling_of_not_isNormalMeromorphicOn`,
  `Complex.not_isNormalMeromorphicOn_iff_zalcman`,
  `Complex.exists_zalcman_rescaling_of_not_isNormalMeromorphicSeqOn`,
  `Complex.not_isNormalMeromorphicSeqOn_iff_zalcman`: Zalcman's rescaling lemma at a point and on
  open planar domains, for families and sequences.
* `Complex.isNormalMeromorphicOn_of_royden`,
  `Complex.isNormalMeromorphicSeqOn_of_royden`,
  `Complex.not_exists_royden_bound_range_natCast_mul_unitDisc`,
  `Complex.not_exists_royden_bound_natCast_mul_unitDisc`: Royden's normality criterion and its
  sharpness on the unit disc.

## References

* H. L. Royden, *A criterion for the normality of a family of meromorphic functions*, Ann. Acad.
  Sci. Fenn. Ser. A I Math. **10** (1985), 499–500.
* J. L. Schiff, *Normal Families*, Universitext, Springer, 1993.
* L. Zalcman, *A heuristic principle in complex function theory*, Amer. Math. Monthly **82**
  (1975), 813–817.
* L. Zalcman, *Normal families: new perspectives*, Bull. Amer. Math. Soc. (N.S.) **35** (1998),
  215–230.
* Shahar Nevo, Xuecheng Pang, *A Non explicit counterexample to a problem of quasi-normality*,
  arXiv:1111.0841 (2011) (source licensed under CC BY 3.0).
-/

public section

open Filter Function Metric OnePoint Set Topology
open scoped Manifold

namespace Complex

/-! ### Section 1: Identity theorem for two holomorphic maps into `OnePoint ℂ` -/

section MeromorphicIdentity

private lemma coe_affineChart_of_ne_infty {x : OnePoint ℂ} (hx : x ≠ ∞) :
    ((OnePoint.affineChart x : ℂ) : OnePoint ℂ) = x := by
  induction x using OnePoint.rec with
  | infty => exact absurd rfl hx
  | coe _ => simp

private lemma mdifferentiableOn_recipSphere_comp_open {f : ℂ → OnePoint ℂ} {D : Set ℂ}
    (hD : IsOpen D) (hf : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f D) :
    MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (fun z ↦ recipSphere (f z)) D := fun z hz ↦
  ((mdifferentiable_recipSphere (f z)).comp z
    ((hf z hz).mdifferentiableAt (hD.mem_nhds hz))).mdifferentiableWithinAt

private lemma eventually_not_eventuallyEq_of_ne_infty {f g : ℂ → OnePoint ℂ} {D : Set ℂ}
    (hD : IsOpen D) (hf : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f D)
    (hg : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) g D) {w : ℂ} (hwD : w ∈ D)
    (hnw : ¬ (f =ᶠ[𝓝 w] g)) (hfw : f w ≠ ∞) (hgw : g w ≠ ∞) :
    ∀ᶠ y in 𝓝 w, y ∈ D ∧ ¬ (f =ᶠ[𝓝 y] g) := by
  have hf_cont := ((hf w hwD).mdifferentiableAt (hD.mem_nhds hwD)).continuousAt
  have hg_cont := ((hg w hwD).mdifferentiableAt (hD.mem_nhds hwD)).continuousAt
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (inter_mem (hD.mem_nhds hwD)
    (inter_mem (hf_cont.eventually (isOpen_ne.mem_nhds hfw))
      (hg_cont.eventually (isOpen_ne.mem_nhds hgw))))
  have hballD : ball w r ⊆ D := fun z hz ↦ (hball hz).1
  have hf_fin : ∀ z ∈ ball w r, f z ≠ ∞ := fun z hz ↦ (hball hz).2.1
  have hg_fin : ∀ z ∈ ball w r, g z ≠ ∞ := fun z hz ↦ (hball hz).2.2
  have hfA :=
    (differentiableOn_affineChart_comp isOpen_ball (hf.mono hballD) hf_fin).analyticOnNhd
      isOpen_ball
  have hgA :=
    (differentiableOn_affineChart_comp isOpen_ball (hg.mono hballD) hg_fin).analyticOnNhd
      isOpen_ball
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr)] with y hy
  refine ⟨hballD hy, fun hy_ev ↦ hnw ?_⟩
  have heq_ball := hfA.eqOn_of_preconnected_of_eventuallyEq hgA
    (convex_ball w r).isPreconnected hy
    (hy_ev.mono fun z hz ↦ congrArg OnePoint.affineChart hz)
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr)] with z hz
  have hz_eq : OnePoint.affineChart (f z) = OnePoint.affineChart (g z) := heq_ball hz
  rw [← coe_affineChart_of_ne_infty (hf_fin z hz), ← coe_affineChart_of_ne_infty (hg_fin z hz),
    hz_eq]

/-- **Identity theorem for two holomorphic maps into `OnePoint ℂ`**: if `f, g : ℂ → OnePoint ℂ`
are holomorphic on an open preconnected set `D` and agree on a neighborhood of some `z₀ ∈ D`,
then `EqOn f g D`. -/
theorem eqOn_of_mdifferentiableOn_of_eventuallyEq {f g : ℂ → OnePoint ℂ} {D : Set ℂ}
    (hD : IsOpen D) (hconn : IsPreconnected D)
    (hf : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f D) (hg : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) g D)
    {z₀ : ℂ} (hz₀ : z₀ ∈ D) (hev : f =ᶠ[𝓝 z₀] g) : EqOn f g D := by
  classical
  let A : Set ℂ := {w | w ∈ D ∧ f =ᶠ[𝓝 w] g}
  let B : Set ℂ := {w | w ∈ D ∧ ¬ (f =ᶠ[𝓝 w] g)}
  have hA_open : IsOpen A := isOpen_iff_mem_nhds.mpr fun w ⟨hwD, hw⟩ ↦ by
    filter_upwards [hD.mem_nhds hwD, hw.eventually_nhds] with y hyD hy using ⟨hyD, hy⟩
  have hB_open : IsOpen B := isOpen_iff_mem_nhds.mpr fun w ⟨hwD, hnw⟩ ↦ by
    by_cases hfg : f w = g w
    · by_cases hfw : f w = ∞
      · have hgw : g w = ∞ := hfg ▸ hfw
        have hnw' : ¬ ((fun z ↦ recipSphere (f z)) =ᶠ[𝓝 w] fun z ↦ recipSphere (g z)) :=
          fun hev' ↦ hnw (hev'.mono fun _ hz ↦ recipSphere_bijective.injective hz)
        exact (eventually_not_eventuallyEq_of_ne_infty hD
          (mdifferentiableOn_recipSphere_comp_open hD hf)
          (mdifferentiableOn_recipSphere_comp_open hD hg) hwD hnw'
          (by simp [hfw]) (by simp [hgw])).mono fun y ⟨hyD, hny⟩ ↦
            ⟨hyD, fun hy_ev ↦ hny (hy_ev.mono fun _ hz ↦ congrArg recipSphere hz)⟩
      · exact eventually_not_eventuallyEq_of_ne_infty hD hf hg hwD hnw hfw (hfg ▸ hfw)
    · have hcont_sph : Continuous
          (fun x : OnePoint ℂ ↦ (OnePoint.homeomorphSphere x : EuclideanSpace ℝ (Fin 3))) :=
        continuous_subtypeVal.comp OnePoint.homeomorphSphere.continuous
      have hinj_sph : Injective
          (fun x : OnePoint ℂ ↦ (OnePoint.homeomorphSphere x : EuclideanSpace ℝ (Fin 3))) :=
        Subtype.val_injective.comp OnePoint.homeomorphSphere.injective
      have hd_cont : ContinuousAt (fun z ↦
          (OnePoint.homeomorphSphere (f z) : EuclideanSpace ℝ (Fin 3)) -
            (OnePoint.homeomorphSphere (g z) : EuclideanSpace ℝ (Fin 3))) w :=
        (hcont_sph.continuousAt.comp
          ((hf w hwD).mdifferentiableAt (hD.mem_nhds hwD)).continuousAt).sub
          (hcont_sph.continuousAt.comp
            ((hg w hwD).mdifferentiableAt (hD.mem_nhds hwD)).continuousAt)
      filter_upwards [hD.mem_nhds hwD, hd_cont.eventually
        (isOpen_ne.mem_nhds (sub_ne_zero.mpr (hinj_sph.ne hfg)))] with y hyD hne_y
      exact ⟨hyD, fun hy_ev ↦ hne_y (sub_eq_zero.mpr
        (congrArg (fun x : OnePoint ℂ ↦ (OnePoint.homeomorphSphere x : EuclideanSpace ℝ (Fin 3)))
          hy_ev.self_of_nhds))⟩
  have hsub : D ⊆ A ∪ B := fun z hz ↦
    if h : f =ᶠ[𝓝 z] g then Or.inl ⟨hz, h⟩ else Or.inr ⟨hz, h⟩
  have hB_empty : ¬ (D ∩ B).Nonempty := fun hB_ne ↦ by
    obtain ⟨_, -, hwA, hwB⟩ := hconn A B hA_open hB_open hsub ⟨z₀, hz₀, hz₀, hev⟩ hB_ne
    exact hwB.2 hwA.2
  intro z hz
  by_contra hne
  have hzA : z ∈ A := by_contra fun hzA ↦ hB_empty ⟨z, hz, hz, fun h ↦ hzA ⟨hz, h⟩⟩
  exact hne hzA.2.self_of_nhds

/-- Global specialization of `Complex.eqOn_of_mdifferentiableOn_of_eventuallyEq`: two globally
holomorphic maps `f, g : ℂ → OnePoint ℂ` agreeing near one point are equal everywhere. -/
theorem eq_of_mdifferentiable_of_eventuallyEq {f g : ℂ → OnePoint ℂ}
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (hg : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g)
    {z₀ : ℂ} (hev : f =ᶠ[𝓝 z₀] g) : f = g :=
  funext fun z ↦ eqOn_of_mdifferentiableOn_of_eventuallyEq isOpen_univ isPreconnected_univ
    (fun w _ ↦ (hf w).mdifferentiableWithinAt) (fun w _ ↦ (hg w).mdifferentiableWithinAt)
    (mem_univ z₀) hev (mem_univ z)

end MeromorphicIdentity

/-! ### Section 2: Zalcman's rescaling lemma -/

section ZalcmanLemma

private lemma mdifferentiableOn_comp_affine {f : ℂ → OnePoint ℂ} {D U : Set ℂ} (hD : IsOpen D)
    (hf : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f D) (c a : ℂ) (hmaps : ∀ ζ ∈ U, c + a * ζ ∈ D) :
    MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (fun ζ ↦ f (c + a * ζ)) U := fun ζ hζ ↦
  (((hf _ (hmaps ζ hζ)).mdifferentiableAt (hD.mem_nhds (hmaps ζ hζ))).comp ζ
    (mdifferentiableAt_iff_differentiableAt.mpr
      ((differentiableAt_id.const_mul a).const_add c))).mdifferentiableWithinAt

private lemma eventually_affine_mem_closedBall {z : ℕ → ℂ} {ρ : ℕ → ℝ} {z₀ : ℂ} (ζ₀ : ℂ) (δ : ℝ)
    {r : ℝ} (hz : Tendsto z atTop (𝓝 z₀)) (hρ_pos : ∀ n, 0 < ρ n) (hρ : Tendsto ρ atTop (𝓝 0))
    (hr : 0 < r) :
    ∀ᶠ n in atTop, ∀ ζ ∈ ball ζ₀ δ, z n + (ρ n : ℂ) * ζ ∈ closedBall z₀ r := by
  have hrad : Tendsto (fun n ↦ dist (z n) z₀ + ρ n * (‖ζ₀‖ + δ)) atTop (𝓝 0) := by
    simpa using (tendsto_iff_dist_tendsto_zero.mp hz).add (hρ.mul_const (‖ζ₀‖ + δ))
  filter_upwards [hrad.eventually (gt_mem_nhds hr)] with n hn ζ hζ
  have h1 : ‖ζ - ζ₀‖ < δ := by simpa [dist_eq_norm] using mem_ball.mp hζ
  have hζ_norm : ‖ζ‖ ≤ ‖ζ₀‖ + δ := by linarith [norm_le_norm_sub_add ζ ζ₀]
  have hd : dist (z n + (ρ n : ℂ) * ζ) (z n) = ρ n * ‖ζ‖ := by
    simp [dist_eq_norm, Complex.norm_real, Real.norm_of_nonneg (hρ_pos n).le]
  refine mem_closedBall.mpr ((dist_triangle _ (z n) z₀).trans ?_)
  rw [hd]
  linarith [mul_le_mul_of_nonneg_left hζ_norm (hρ_pos n).le]

private lemma tendsto_sqrt_atTop_of_tendsto_atTop {α : Type*} {l : Filter α} {u : α → ℝ}
    (hu : Tendsto u l atTop) : Tendsto (fun k ↦ Real.sqrt (u k)) l atTop :=
  tendsto_atTop.mpr fun B ↦ by
    filter_upwards [hu.eventually (eventually_ge_atTop (max B 0 ^ 2))] with k hk
    exact (le_max_left B 0).trans
      ((Real.sqrt_sq (le_max_right B 0)).symm.trans_le (Real.sqrt_le_sqrt hk))

/-- **Zalcman's Rescaling Lemma (strong normalized family form)**: if a family `ℱ` of maps
holomorphic into `OnePoint ℂ` on an open set `D ⊆ ℂ` fails to be normal at `z₀ ∈ D`, then there
exist `f n ∈ ℱ`, `z n ∈ D` converging to `z₀`, `ρ n > 0` converging to `0`, and a globally
holomorphic map `g : ℂ → OnePoint ℂ` with `g^♯(0) = 1`, `g^♯(ζ) ≤ 1` for all `ζ : ℂ` (hence `g`
is nonconstant), and `f n (z n + ρ n * ζ) → g ζ` chordally locally uniformly on `ℂ`. -/
theorem exists_zalcman_rescaling_of_not_isNormalMeromorphicAt
    {ℱ : Set (ℂ → OnePoint ℂ)} {D : Set ℂ} {z₀ : ℂ}
    (hD : IsOpen D) (hz₀ : z₀ ∈ D) (hℱ : ∀ f ∈ ℱ, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f D)
    (hnot : ¬ IsNormalMeromorphicAt ℱ D z₀) :
    ∃ (f : ℕ → ℂ → OnePoint ℂ) (z : ℕ → ℂ) (ρ : ℕ → ℝ) (g : ℂ → OnePoint ℂ),
      (∀ n, f n ∈ ℱ) ∧ (∀ n, z n ∈ D) ∧ Tendsto z atTop (𝓝 z₀) ∧
      (∀ n, 0 < ρ n) ∧ Tendsto ρ atTop (𝓝 0) ∧
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g ∧
      meromorphicSphericalDeriv g 0 = 1 ∧
      (∀ ζ : ℂ, meromorphicSphericalDeriv g ζ ≤ 1) ∧
      (∃ ζ₁ ζ₂ : ℂ, g ζ₁ ≠ g ζ₂) ∧
      TendstoChordallyOn (fun n ζ ↦ f n (z n + (ρ n : ℂ) * ζ)) g atTop univ := by
  classical
  obtain ⟨r_D, hr_D, hball_D⟩ := Metric.isOpen_iff.mp hD z₀ hz₀
  let r₀ : ℝ := r_D / 2
  have hcb₀ : closedBall z₀ r₀ ⊆ D :=
    (closedBall_subset_ball (half_lt_self hr_D)).trans hball_D
  obtain ⟨f₀, w₀, hf₀, -, hw₀_lim, hM₀_top⟩ :=
    exists_tendsto_meromorphicSphericalDeriv_atTop_of_not_isNormalMeromorphicAt hD hz₀ hℱ hnot
  let M₀ : ℕ → ℝ := fun k ↦ meromorphicSphericalDeriv (f₀ k) (w₀ k)
  have hsqrt₀_top := tendsto_sqrt_atTop_of_tendsto_atTop hM₀_top
  have hrad₀_lim : Tendsto (fun k ↦ dist (w₀ k) z₀ + (Real.sqrt (M₀ k))⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_iff_dist_tendsto_zero.mp hw₀_lim).add
      (tendsto_inv_atTop_zero.comp hsqrt₀_top)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    ((hM₀_top.eventually (eventually_ge_atTop 1)).and
      (hrad₀_lim.eventually (gt_mem_nhds (half_pos hr_D))))
  let f₁ : ℕ → ℂ → OnePoint ℂ := fun k ↦ f₀ (k + N₀)
  let w₁ : ℕ → ℂ := fun k ↦ w₀ (k + N₀)
  let M : ℕ → ℝ := fun k ↦ M₀ (k + N₀)
  let r : ℕ → ℝ := fun k ↦ dist (w₁ k) z₀ + (Real.sqrt (M k))⁻¹
  have hf₁ : ∀ k, f₁ k ∈ ℱ := fun k ↦ hf₀ (k + N₀)
  have hM_ge : ∀ k, 1 ≤ M k := fun k ↦ (hN₀ (k + N₀) (Nat.le_add_left N₀ k)).1
  have hr_lt : ∀ k, r k < r₀ := fun k ↦ (hN₀ (k + N₀) (Nat.le_add_left N₀ k)).2
  have hr_lim : Tendsto r atTop (𝓝 0) := hrad₀_lim.comp (tendsto_add_atTop_nat N₀)
  have hsqrt_top := hsqrt₀_top.comp (tendsto_add_atTop_nat N₀)
  have hM_pos : ∀ k, 0 < M k := fun k ↦ lt_of_lt_of_le zero_lt_one (hM_ge k)
  have hsqrt_pos : ∀ k, 0 < Real.sqrt (M k) := fun k ↦ Real.sqrt_pos.mpr (hM_pos k)
  have hr_pos : ∀ k, 0 < r k := fun k ↦
    add_pos_of_nonneg_of_pos dist_nonneg (inv_pos.mpr (hsqrt_pos k))
  have hcb_D : ∀ k, closedBall z₀ (r k) ⊆ D := fun k ↦
    (closedBall_subset_closedBall (hr_lt k).le).trans hcb₀
  let Φ : ℕ → ℂ → ℝ := fun k z ↦ (r k - dist z z₀) * meromorphicSphericalDeriv (f₁ k) z
  have hex_max : ∀ k, ∃ z ∈ closedBall z₀ (r k), IsMaxOn (Φ k) (closedBall z₀ (r k)) z := fun k ↦
    (isCompact_closedBall z₀ (r k)).exists_isMaxOn ⟨z₀, mem_closedBall_self (hr_pos k).le⟩
      (((continuous_const.sub (continuous_id.dist continuous_const)).continuousOn).mul
        ((continuousOn_meromorphicSphericalDeriv hD (hℱ _ (hf₁ k))).mono (hcb_D k)))
  choose z₁ hz₁_cb hz₁_max using hex_max
  let R : ℕ → ℝ := fun k ↦ Φ k (z₁ k)
  have hR_ge_sqrt : ∀ k, Real.sqrt (M k) ≤ R k := fun k ↦ by
    have hw_cb : w₁ k ∈ closedBall z₀ (r k) := mem_closedBall.mpr
      (le_add_of_nonneg_right (inv_nonneg.mpr (Real.sqrt_nonneg _)))
    have hΦw : Φ k (w₁ k) = Real.sqrt (M k) := calc
      Φ k (w₁ k) = (Real.sqrt (M k))⁻¹ * M k := by
        change (dist (w₁ k) z₀ + (Real.sqrt (M k))⁻¹ - dist (w₁ k) z₀) * M k = _
        rw [add_sub_cancel_left]
      _ = (Real.sqrt (M k))⁻¹ * (Real.sqrt (M k) * Real.sqrt (M k)) :=
        congrArg ((Real.sqrt (M k))⁻¹ * ·) (Real.mul_self_sqrt (hM_pos k).le).symm
      _ = Real.sqrt (M k) := inv_mul_cancel_left₀ (hsqrt_pos k).ne' _
    exact hΦw ▸ hz₁_max k hw_cb
  have hR_ge_one : ∀ k, 1 ≤ R k := fun k ↦ (Real.one_le_sqrt.mpr (hM_ge k)).trans (hR_ge_sqrt k)
  have hR_pos : ∀ k, 0 < R k := fun k ↦ lt_of_lt_of_le zero_lt_one (hR_ge_one k)
  have hR_top : Tendsto R atTop atTop := tendsto_atTop_mono hR_ge_sqrt hsqrt_top
  have hsph_pos : ∀ k, 0 < meromorphicSphericalDeriv (f₁ k) (z₁ k) := fun k ↦ by
    by_contra hle
    have h0 := le_antisymm (not_lt.mp hle) (meromorphicSphericalDeriv_nonneg _ _)
    have hR0 : R k = 0 := by simp [R, Φ, h0]
    linarith [hR_pos k]
  have hz₁_D : ∀ k, z₁ k ∈ D := fun k ↦ hcb_D k (hz₁_cb k)
  have hz₁_lim : Tendsto z₁ atTop (𝓝 z₀) :=
    tendsto_iff_dist_tendsto_zero.mpr <| tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds hr_lim (fun _ ↦ dist_nonneg) fun k ↦ mem_closedBall.mp (hz₁_cb k)
  let ρ₁ : ℕ → ℝ := fun k ↦ (meromorphicSphericalDeriv (f₁ k) (z₁ k))⁻¹
  have hρ₁_pos : ∀ k, 0 < ρ₁ k := fun k ↦ inv_pos.mpr (hsph_pos k)
  have hρR_eq : ∀ k, ρ₁ k * R k = r k - dist (z₁ k) z₀ := fun k ↦ by
    dsimp [ρ₁, R, Φ]
    rw [mul_comm (r k - dist (z₁ k) z₀), ← mul_assoc, inv_mul_cancel₀ (hsph_pos k).ne', one_mul]
  have hρ₁_lim : Tendsto ρ₁ atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hr_lim (fun k ↦ (hρ₁_pos k).le)
      fun k ↦ by
        nlinarith [hR_ge_one k, hρ₁_pos k, hρR_eq k, dist_nonneg (x := z₁ k) (y := z₀)]
  let G : ℕ → ℂ → OnePoint ℂ := fun k ζ ↦ f₁ k (z₁ k + (ρ₁ k : ℂ) * ζ)
  have hG_est : ∀ k (ζ : ℂ), ‖ζ‖ < R k →
      z₁ k + (ρ₁ k : ℂ) * ζ ∈ D ∧
        meromorphicSphericalDeriv (G k) ζ ≤ R k / (R k - ‖ζ‖) := fun k ζ hζ ↦ by
    let u : ℂ := z₁ k + (ρ₁ k : ℂ) * ζ
    have hdu : dist u (z₁ k) = ρ₁ k * ‖ζ‖ := by
      simp [u, dist_eq_norm, Complex.norm_real, Real.norm_of_nonneg (hρ₁_pos k).le]
    have htri : dist u z₀ ≤ ρ₁ k * ‖ζ‖ + dist (z₁ k) z₀ := hdu ▸ dist_triangle u (z₁ k) z₀
    have hu_lt : dist u z₀ < r k := by
      linarith [htri, mul_lt_mul_of_pos_left hζ (hρ₁_pos k), hρR_eq k]
    have hu_cb : u ∈ closedBall z₀ (r k) := mem_closedBall.mpr hu_lt.le
    have hgap : ρ₁ k * (R k - ‖ζ‖) ≤ r k - dist u z₀ := by linarith [hρR_eq k, htri]
    have hG_sph :
        meromorphicSphericalDeriv (G k) ζ = ρ₁ k * meromorphicSphericalDeriv (f₁ k) u := by
      simpa [G, u, Complex.norm_real, Real.norm_of_nonneg (hρ₁_pos k).le] using
        meromorphicSphericalDeriv_comp_affine (f₁ k) (z₁ k) (ρ₁ k : ℂ) ζ
    have hmul_le : (R k - ‖ζ‖) * meromorphicSphericalDeriv (G k) ζ ≤ R k := calc
      (R k - ‖ζ‖) * meromorphicSphericalDeriv (G k) ζ
        = (ρ₁ k * (R k - ‖ζ‖)) * meromorphicSphericalDeriv (f₁ k) u := by rw [hG_sph]; ring
      _ ≤ (r k - dist u z₀) * meromorphicSphericalDeriv (f₁ k) u :=
        mul_le_mul_of_nonneg_right hgap (meromorphicSphericalDeriv_nonneg _ _)
      _ ≤ R k := hz₁_max k hu_cb
    exact ⟨hcb_D k hu_cb, (le_div_iff₀ (sub_pos.mpr hζ)).mpr (by rwa [mul_comm] at hmul_le)⟩
  have hG_ball : ∀ B > 0, ∀ᶠ k in atTop, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (G k) (ball 0 B) ∧
      ∀ ζ ∈ ball 0 B, meromorphicSphericalDeriv (G k) ζ ≤ 2 := fun B _ ↦ by
    filter_upwards [hR_top.eventually (eventually_ge_atTop (2 * B))] with k hk
    have hlt_R : ∀ ζ ∈ ball (0 : ℂ) B, ‖ζ‖ < R k := fun ζ hζ ↦
      (mem_ball_zero_iff.mp hζ).trans (by linarith)
    refine ⟨mdifferentiableOn_comp_affine hD (hℱ _ (hf₁ k)) (z₁ k) (ρ₁ k : ℂ)
      (fun ζ hζ ↦ (hG_est k ζ (hlt_R ζ hζ)).1), fun ζ hζ ↦ ?_⟩
    have hζB : ‖ζ‖ < B := mem_ball_zero_iff.mp hζ
    exact (hG_est k ζ (hlt_R ζ hζ)).2.trans ((div_le_iff₀ (by linarith)).mpr (by linarith))
  obtain ⟨τ, g, hτ, hg, hconv⟩ :=
    exists_subseq_tendstoChordallyOn_univ_of_eventually_bounded_sphericalDeriv
      fun B hB ↦ ⟨2, hG_ball B hB⟩
  have hG0 : ∀ k, meromorphicSphericalDeriv (G k) 0 = 1 := fun k ↦ by
    have h := meromorphicSphericalDeriv_comp_affine (f₁ k) (z₁ k) (ρ₁ k : ℂ) 0
    simp only [mul_zero, add_zero, Complex.norm_real, Real.norm_of_nonneg (hρ₁_pos k).le] at h
    exact h.trans (inv_mul_cancel₀ (hsph_pos k).ne')
  have hg0 : meromorphicSphericalDeriv g 0 = 1 := by
    have hev_md := (hτ.tendsto_atTop.eventually (hG_ball 1 one_pos)).mono fun _ h ↦ h.1
    have hlim := (hconv.mono (subset_univ (ball 0 1))).tendsto_meromorphicSphericalDeriv
      isOpen_ball hev_md (mem_ball_self one_pos)
    exact tendsto_nhds_unique hlim (by simp [hG0])
  have hg_le : ∀ ζ : ℂ, meromorphicSphericalDeriv g ζ ≤ 1 := fun ζ ↦ by
    let B : ℝ := ‖ζ‖ + 1
    have hev_md := (hτ.tendsto_atTop.eventually (hG_ball B (by positivity))).mono fun _ h ↦ h.1
    have hlim_lhs := (hconv.mono (subset_univ (ball 0 B))).tendsto_meromorphicSphericalDeriv
      isOpen_ball hev_md (mem_ball_zero_iff.mpr (lt_add_one ‖ζ‖))
    have hRτ_top : Tendsto (fun n ↦ R (τ n)) atTop atTop := hR_top.comp hτ.tendsto_atTop
    have hlim_rhs : Tendsto (fun n ↦ (1 - ‖ζ‖ * (R (τ n))⁻¹)⁻¹) atTop (𝓝 1) := by
      have h1 : Tendsto (fun n ↦ 1 - ‖ζ‖ * (R (τ n))⁻¹) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.sub
          ((tendsto_inv_atTop_zero.comp hRτ_top).const_mul ‖ζ‖)
      simpa using h1.inv₀ one_ne_zero
    refine le_of_tendsto_of_tendsto hlim_lhs hlim_rhs ?_
    filter_upwards [hRτ_top.eventually (eventually_gt_atTop ‖ζ‖)] with n hn
    have hRn_ne : R (τ n) ≠ 0 := (hR_pos (τ n)).ne'
    have hsub_ne : R (τ n) - ‖ζ‖ ≠ 0 := (sub_pos.mpr hn).ne'
    have hsub2_ne : 1 - ‖ζ‖ * (R (τ n))⁻¹ ≠ 0 := fun h0 ↦ hsub_ne <| by
      have : R (τ n) * (1 - ‖ζ‖ * (R (τ n))⁻¹) = R (τ n) - ‖ζ‖ := by field_simp [hRn_ne]
      rw [h0, mul_zero] at this; exact this.symm
    have hquot : R (τ n) / (R (τ n) - ‖ζ‖) = (1 - ‖ζ‖ * (R (τ n))⁻¹)⁻¹ := by
      field_simp [hRn_ne, hsub_ne, hsub2_ne]
    exact hquot ▸ (hG_est (τ n) ζ hn).2
  have hnc : ∃ ζ₁ ζ₂ : ℂ, g ζ₁ ≠ g ζ₂ := by
    by_contra hconst
    push Not at hconst
    have h0 : meromorphicSphericalDeriv g 0 = 0 := by
      rw [show g = fun _ ↦ g 0 from funext fun ζ ↦ hconst ζ 0, meromorphicSphericalDeriv_const]
    linarith [hg0]
  exact ⟨fun n ↦ f₁ (τ n), fun n ↦ z₁ (τ n), fun n ↦ ρ₁ (τ n), g,
    fun n ↦ hf₁ (τ n), fun n ↦ hz₁_D (τ n), hz₁_lim.comp hτ.tendsto_atTop,
    fun n ↦ hρ₁_pos (τ n), hρ₁_lim.comp hτ.tendsto_atTop, hg, hg0, hg_le, hnc, hconv⟩

/-- **Zalcman's Rescaling Lemma (`↔` characterization at a point, family form)**: on an open set
`D ⊆ ℂ`, a family `ℱ` of maps holomorphic into `OnePoint ℂ` on `D` fails to be normal at `z₀ ∈ D`
if and only if there exist `f n ∈ ℱ`, `z n ∈ D` converging to `z₀`, `ρ n > 0` converging to `0`,
and a nonconstant globally holomorphic map `g : ℂ → OnePoint ℂ` such that
`f n (z n + ρ n * ζ) → g ζ` chordally locally uniformly on `ℂ`. -/
theorem not_isNormalMeromorphicAt_iff_zalcman
    {ℱ : Set (ℂ → OnePoint ℂ)} {D : Set ℂ} {z₀ : ℂ}
    (hD : IsOpen D) (hz₀ : z₀ ∈ D) (hℱ : ∀ f ∈ ℱ, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f D) :
    ¬ IsNormalMeromorphicAt ℱ D z₀ ↔
      ∃ (f : ℕ → ℂ → OnePoint ℂ) (z : ℕ → ℂ) (ρ : ℕ → ℝ) (g : ℂ → OnePoint ℂ),
        (∀ n, f n ∈ ℱ) ∧ (∀ n, z n ∈ D) ∧ Tendsto z atTop (𝓝 z₀) ∧
        (∀ n, 0 < ρ n) ∧ Tendsto ρ atTop (𝓝 0) ∧
        MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g ∧ (∃ ζ₁ ζ₂ : ℂ, g ζ₁ ≠ g ζ₂) ∧
        TendstoChordallyOn (fun n ζ ↦ f n (z n + (ρ n : ℂ) * ζ)) g atTop univ := by
  refine ⟨fun hnot ↦ ?_, ?_⟩
  · obtain ⟨f, z, ρ, g, hf, hzD, hz_lim, hρ_pos, hρ_lim, hg, -, -, hnc, hconv⟩ :=
      exists_zalcman_rescaling_of_not_isNormalMeromorphicAt hD hz₀ hℱ hnot
    exact ⟨f, z, ρ, g, hf, hzD, hz_lim, hρ_pos, hρ_lim, hg, hnc, hconv⟩
  · rintro ⟨f, z, ρ, g, hf, -, hz_lim, hρ_pos, hρ_lim, hg, ⟨ζ₁, ζ₂, hne⟩, hconv⟩ hnorm
    obtain ⟨r, hr, hball_D, hnorm_ball⟩ := isNormalMeromorphicAt_iff.mp hnorm
    have hK_sub : closedBall z₀ (r / 2) ⊆ ball z₀ r := closedBall_subset_ball (half_lt_self hr)
    obtain ⟨M, hM⟩ := (isNormalMeromorphicOn_iff_locallyBounded_sphericalDeriv isOpen_ball
      (fun fn hfn ↦ (hℱ fn hfn).mono hball_D)).mp hnorm_ball (closedBall z₀ (r / 2)) hK_sub
      (isCompact_closedBall z₀ (r / 2))
    have hnz : ∃ ζ₀ : ℂ, meromorphicSphericalDeriv g ζ₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hne (eqOn_const_of_meromorphicSphericalDeriv_eq_zero isOpen_univ isPreconnected_univ
        (fun w _ ↦ (hg w).mdifferentiableWithinAt) (fun w _ ↦ hall w) ζ₁ (mem_univ _)
        ζ₂ (mem_univ _))
    obtain ⟨ζ₀, hζ₀_ne⟩ := hnz
    have hζ₀_pos : 0 < meromorphicSphericalDeriv g ζ₀ :=
      lt_of_le_of_ne (meromorphicSphericalDeriv_nonneg g ζ₀) hζ₀_ne.symm
    have hev_in_K := eventually_affine_mem_closedBall ζ₀ 1 hz_lim hρ_pos hρ_lim (half_pos hr)
    have hev_md : ∀ᶠ n in atTop,
        MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (fun ζ ↦ f n (z n + (ρ n : ℂ) * ζ)) (ball ζ₀ 1) :=
      hev_in_K.mono fun n hn ↦ mdifferentiableOn_comp_affine hD (hℱ _ (hf n)) (z n) (ρ n : ℂ)
        fun ζ hζ ↦ hball_D (hK_sub (hn ζ hζ))
    have hlim_G := (hconv.mono (subset_univ (ball ζ₀ 1))).tendsto_meromorphicSphericalDeriv
      isOpen_ball hev_md (mem_ball_self one_pos)
    have hlim_rhs : Tendsto (fun n ↦ ρ n * max M 0) atTop (𝓝 0) := by
      simpa using hρ_lim.mul_const (max M 0)
    have hle_zero : meromorphicSphericalDeriv g ζ₀ ≤ 0 :=
      le_of_tendsto_of_tendsto hlim_G hlim_rhs <| hev_in_K.mono fun n hn ↦ by
        have h := meromorphicSphericalDeriv_comp_affine (f n) (z n) (ρ n : ℂ) ζ₀
        rw [Complex.norm_real, Real.norm_of_nonneg (hρ_pos n).le] at h
        exact h.trans_le (mul_le_mul_of_nonneg_left
          ((hM _ (hf n) _ (hn ζ₀ (mem_ball_self one_pos))).trans (le_max_left M 0)) (hρ_pos n).le)
    linarith

/-- **Zalcman's Rescaling Lemma (strong normalized sequence form)**: if a sequence `F` of maps
holomorphic into `OnePoint ℂ` on an open set `D ⊆ ℂ` fails to be sequentially normal at `z₀ ∈ D`,
then there exist a strictly monotone subsequence `φ`, points `z n ∈ D` converging to `z₀`,
`ρ n > 0` converging to `0`, and a globally holomorphic map `g : ℂ → OnePoint ℂ` with
`g^♯(0) = 1`, `g^♯(ζ) ≤ 1` for all `ζ : ℂ`, `g` nonconstant, and
`F (φ n) (z n + ρ n * ζ) → g ζ` chordally locally uniformly on `ℂ`. -/
theorem exists_zalcman_rescaling_of_not_isNormalMeromorphicSeqAt
    {F : ℕ → ℂ → OnePoint ℂ} {D : Set ℂ} {z₀ : ℂ}
    (hD : IsOpen D) (hz₀ : z₀ ∈ D) (hF : ∀ n, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (F n) D)
    (hnot : ¬ IsNormalMeromorphicSeqAt F D z₀) :
    ∃ (φ : ℕ → ℕ) (z : ℕ → ℂ) (ρ : ℕ → ℝ) (g : ℂ → OnePoint ℂ),
      StrictMono φ ∧ (∀ n, z n ∈ D) ∧ Tendsto z atTop (𝓝 z₀) ∧
      (∀ n, 0 < ρ n) ∧ Tendsto ρ atTop (𝓝 0) ∧
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g ∧
      meromorphicSphericalDeriv g 0 = 1 ∧
      (∀ ζ : ℂ, meromorphicSphericalDeriv g ζ ≤ 1) ∧
      (∃ ζ₁ ζ₂ : ℂ, g ζ₁ ≠ g ζ₂) ∧
      TendstoChordallyOn (fun n ζ ↦ F (φ n) (z n + (ρ n : ℂ) * ζ)) g atTop univ := by
  classical
  obtain ⟨f, z, ρ, g, hf, hzD, hz_lim, hρ_pos, hρ_lim, hg, hg0, hg_le, hnc, hconv⟩ :=
    exists_zalcman_rescaling_of_not_isNormalMeromorphicAt hD hz₀
      (by rintro _ ⟨n, rfl⟩; exact hF n)
      (fun h ↦ hnot ((isNormalMeromorphicSeqAt_iff_setAt hF).mpr h))
  choose idx hidx using hf
  obtain ⟨r_D, hr_D, hball_D⟩ := Metric.isOpen_iff.mp hD z₀ hz₀
  let G : ℕ → ℂ → OnePoint ℂ := fun k ζ ↦ f k (z k + (ρ k : ℂ) * ζ)
  have hcb_D : closedBall z₀ (r_D / 2) ⊆ D :=
    (closedBall_subset_ball (half_lt_self hr_D)).trans hball_D
  have hev_md : ∀ᶠ k in atTop, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (G k) (ball 0 1) :=
    (eventually_affine_mem_closedBall 0 1 hz_lim hρ_pos hρ_lim (half_pos hr_D)).mono fun k hk ↦
      mdifferentiableOn_comp_affine hD (hidx k ▸ hF (idx k)) (z k) (ρ k : ℂ)
        fun ζ hζ ↦ hcb_D (hk ζ hζ)
  have hG0_lim : Tendsto (fun k ↦ meromorphicSphericalDeriv (G k) 0) atTop (𝓝 1) := by
    simpa only [hg0] using (hconv.mono (subset_univ (ball 0 1))).tendsto_meromorphicSphericalDeriv
      isOpen_ball hev_md (mem_ball_self one_pos)
  have hne : ∀ m : ℕ, ∃ N : ℕ, ∀ k ≥ N, idx k ≠ m := fun m ↦ eventually_atTop.mp <| by
    have hm_lim : Tendsto (fun k ↦ ρ k * meromorphicSphericalDeriv (F m) (z k)) atTop (𝓝 0) := by
      simpa using hρ_lim.mul
        ((continuousAt_meromorphicSphericalDeriv hD (hF m) hz₀).tendsto.comp hz_lim)
    filter_upwards [hm_lim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      hG0_lim.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with k hlt hgt hm
    have hGk :
        meromorphicSphericalDeriv (G k) 0 = ρ k * meromorphicSphericalDeriv (f k) (z k) := by
      simpa [G, Complex.norm_real, Real.norm_of_nonneg (hρ_pos k).le] using
        meromorphicSphericalDeriv_comp_affine (f k) (z k) (ρ k : ℂ) 0
    rw [hGk, ← hidx k, hm] at hgt
    linarith
  have hgt : ∀ M : ℕ, ∃ N : ℕ, ∀ k ≥ N, M < idx k := fun M ↦ by
    induction M with
    | zero => exact ⟨(hne 0).choose, fun k hk ↦ Nat.pos_of_ne_zero ((hne 0).choose_spec k hk)⟩
    | succ M ih =>
      obtain ⟨N₁, hN₁⟩ := ih; obtain ⟨N₂, hN₂⟩ := hne (M + 1)
      exact ⟨max N₁ N₂, fun k hk ↦ Nat.lt_of_le_of_ne
        (Nat.succ_le_of_lt (hN₁ k ((le_max_left _ _).trans hk)))
        (Ne.symm (hN₂ k ((le_max_right _ _).trans hk)))⟩
  let α : ℕ → ℕ := Nat.rec 0 fun _ prev ↦ max (prev + 1) (hgt (idx prev)).choose
  have hα : StrictMono α := strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_self (α k)) (le_max_left _ _)
  have hφ : StrictMono (idx ∘ α) := strictMono_nat_of_lt_succ fun k ↦
    (hgt (idx (α k))).choose_spec (α (k + 1)) (le_max_right _ _)
  refine ⟨idx ∘ α, z ∘ α, ρ ∘ α, g, hφ, fun n ↦ hzD (α n), hz_lim.comp hα.tendsto_atTop,
    fun n ↦ hρ_pos (α n), hρ_lim.comp hα.tendsto_atTop, hg, hg0, hg_le, hnc, ?_⟩
  exact (hconv.comp_tendsto_index hα.tendsto_atTop).congr
    (Eventually.of_forall fun n ζ _ ↦ by simp [hidx (α n)])

/-- **Zalcman's Rescaling Lemma (`↔` characterization at a point, sequence form)**: a sequence `F`
of maps holomorphic into `OnePoint ℂ` on an open set `D ⊆ ℂ` fails to be normal at `z₀ ∈ D` if
and only if some strictly monotone subsequence `F ∘ φ` admits `z n ∈ D` converging to `z₀`,
`ρ n > 0` converging to `0`, and a nonconstant globally holomorphic map `g : ℂ → OnePoint ℂ` with
`F (φ n) (z n + ρ n * ζ) → g ζ` chordally locally uniformly on `ℂ`. -/
theorem not_isNormalMeromorphicSeqAt_iff_zalcman
    {F : ℕ → ℂ → OnePoint ℂ} {D : Set ℂ} {z₀ : ℂ}
    (hD : IsOpen D) (hz₀ : z₀ ∈ D) (hF : ∀ n, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (F n) D) :
    ¬ IsNormalMeromorphicSeqAt F D z₀ ↔
      ∃ (φ : ℕ → ℕ) (z : ℕ → ℂ) (ρ : ℕ → ℝ) (g : ℂ → OnePoint ℂ),
        StrictMono φ ∧ (∀ n, z n ∈ D) ∧ Tendsto z atTop (𝓝 z₀) ∧
        (∀ n, 0 < ρ n) ∧ Tendsto ρ atTop (𝓝 0) ∧
        MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g ∧ (∃ ζ₁ ζ₂ : ℂ, g ζ₁ ≠ g ζ₂) ∧
        TendstoChordallyOn (fun n ζ ↦ F (φ n) (z n + (ρ n : ℂ) * ζ)) g atTop univ := by
  refine ⟨fun hnot ↦ ?_, ?_⟩
  · obtain ⟨φ, z, ρ, g, hφ, hzD, hz_lim, hρ_pos, hρ_lim, hg, -, -, hnc, hconv⟩ :=
      exists_zalcman_rescaling_of_not_isNormalMeromorphicSeqAt hD hz₀ hF hnot
    exact ⟨φ, z, ρ, g, hφ, hzD, hz_lim, hρ_pos, hρ_lim, hg, hnc, hconv⟩
  · rintro ⟨φ, z, ρ, g, -, hzD, hz_lim, hρ_pos, hρ_lim, hg, hnc, hconv⟩ hnorm
    exact (not_isNormalMeromorphicAt_iff_zalcman (ℱ := Set.range F) hD hz₀
      (by rintro _ ⟨n, rfl⟩; exact hF n)).mpr
      ⟨fun n ↦ F (φ n), z, ρ, g, fun n ↦ ⟨φ n, rfl⟩, hzD, hz_lim, hρ_pos, hρ_lim, hg, hnc, hconv⟩
      ((isNormalMeromorphicSeqAt_iff_setAt hF).mp hnorm)

/-- **Domain-level Zalcman rescaling (normalized family form)**: if a holomorphic family `ℱ` on an
open set `D ⊆ ℂ` is not normal on `D`, then there exist `z₀ ∈ D`, `f n ∈ ℱ`, `z n → z₀` in `D`,
`ρ n → 0⁺`, and a nonconstant globally holomorphic `g` with `g^♯(0) = 1`, `g^♯ ≤ 1`, and
`f n (z n + ρ n * ζ) → g ζ` chordally locally uniformly on `ℂ`. -/
theorem exists_zalcman_rescaling_of_not_isNormalMeromorphicOn
    {ℱ : Set (ℂ → OnePoint ℂ)} {D : Set ℂ}
    (hD : IsOpen D) (hℱ : ∀ f ∈ ℱ, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f D)
    (hnot : ¬ IsNormalMeromorphicOn ℱ D) :
    ∃ z₀ ∈ D, ∃ (f : ℕ → ℂ → OnePoint ℂ) (z : ℕ → ℂ) (ρ : ℕ → ℝ) (g : ℂ → OnePoint ℂ),
      (∀ n, f n ∈ ℱ) ∧ (∀ n, z n ∈ D) ∧ Tendsto z atTop (𝓝 z₀) ∧
      (∀ n, 0 < ρ n) ∧ Tendsto ρ atTop (𝓝 0) ∧
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g ∧ meromorphicSphericalDeriv g 0 = 1 ∧
      (∀ ζ : ℂ, meromorphicSphericalDeriv g ζ ≤ 1) ∧ (∃ ζ₁ ζ₂ : ℂ, g ζ₁ ≠ g ζ₂) ∧
      TendstoChordallyOn (fun n ζ ↦ f n (z n + (ρ n : ℂ) * ζ)) g atTop univ := by
  rw [isNormalMeromorphicOn_iff_forall_isNormalMeromorphicAt hD] at hnot
  push Not at hnot
  obtain ⟨z₀, hz₀, hnot_at⟩ := hnot
  exact ⟨z₀, hz₀, exists_zalcman_rescaling_of_not_isNormalMeromorphicAt hD hz₀ hℱ hnot_at⟩

/-- **Domain-level Zalcman rescaling (`↔` family form)**: on an open set `D ⊆ ℂ`, a holomorphic
family `ℱ` fails to be normal on `D` if and only if some point `z₀ ∈ D` admits a Zalcman rescaling
converging chordally locally uniformly on `ℂ` to a nonconstant globally holomorphic map. -/
theorem not_isNormalMeromorphicOn_iff_zalcman
    {ℱ : Set (ℂ → OnePoint ℂ)} {D : Set ℂ}
    (hD : IsOpen D) (hℱ : ∀ f ∈ ℱ, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f D) :
    ¬ IsNormalMeromorphicOn ℱ D ↔
      ∃ z₀ ∈ D, ∃ (f : ℕ → ℂ → OnePoint ℂ) (z : ℕ → ℂ) (ρ : ℕ → ℝ) (g : ℂ → OnePoint ℂ),
        (∀ n, f n ∈ ℱ) ∧ (∀ n, z n ∈ D) ∧ Tendsto z atTop (𝓝 z₀) ∧
        (∀ n, 0 < ρ n) ∧ Tendsto ρ atTop (𝓝 0) ∧
        MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g ∧ (∃ ζ₁ ζ₂ : ℂ, g ζ₁ ≠ g ζ₂) ∧
        TendstoChordallyOn (fun n ζ ↦ f n (z n + (ρ n : ℂ) * ζ)) g atTop univ := by
  rw [isNormalMeromorphicOn_iff_forall_isNormalMeromorphicAt hD]
  refine ⟨fun hnot ↦ ?_, fun ⟨z₀, hz₀, hzalc⟩ hfor ↦
    (not_isNormalMeromorphicAt_iff_zalcman hD hz₀ hℱ).mpr hzalc (hfor z₀ hz₀)⟩
  push Not at hnot
  obtain ⟨z₀, hz₀, hnot_at⟩ := hnot
  exact ⟨z₀, hz₀, (not_isNormalMeromorphicAt_iff_zalcman hD hz₀ hℱ).mp hnot_at⟩

/-- **Domain-level Zalcman rescaling (normalized sequence form)** on an open set `D ⊆ ℂ`. -/
theorem exists_zalcman_rescaling_of_not_isNormalMeromorphicSeqOn
    {F : ℕ → ℂ → OnePoint ℂ} {D : Set ℂ}
    (hD : IsOpen D) (hF : ∀ n, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (F n) D)
    (hnot : ¬ IsNormalMeromorphicSeqOn F D) :
    ∃ z₀ ∈ D, ∃ (φ : ℕ → ℕ) (z : ℕ → ℂ) (ρ : ℕ → ℝ) (g : ℂ → OnePoint ℂ),
      StrictMono φ ∧ (∀ n, z n ∈ D) ∧ Tendsto z atTop (𝓝 z₀) ∧
      (∀ n, 0 < ρ n) ∧ Tendsto ρ atTop (𝓝 0) ∧
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g ∧ meromorphicSphericalDeriv g 0 = 1 ∧
      (∀ ζ : ℂ, meromorphicSphericalDeriv g ζ ≤ 1) ∧ (∃ ζ₁ ζ₂ : ℂ, g ζ₁ ≠ g ζ₂) ∧
      TendstoChordallyOn (fun n ζ ↦ F (φ n) (z n + (ρ n : ℂ) * ζ)) g atTop univ := by
  rw [isNormalMeromorphicSeqOn_iff_forall_isNormalMeromorphicSeqAt hD hF] at hnot
  push Not at hnot
  obtain ⟨z₀, hz₀, hnot_at⟩ := hnot
  exact ⟨z₀, hz₀, exists_zalcman_rescaling_of_not_isNormalMeromorphicSeqAt hD hz₀ hF hnot_at⟩

/-- **Domain-level Zalcman rescaling (`↔` sequence form)** on an open set `D ⊆ ℂ`. -/
theorem not_isNormalMeromorphicSeqOn_iff_zalcman
    {F : ℕ → ℂ → OnePoint ℂ} {D : Set ℂ}
    (hD : IsOpen D) (hF : ∀ n, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (F n) D) :
    ¬ IsNormalMeromorphicSeqOn F D ↔
      ∃ z₀ ∈ D, ∃ (φ : ℕ → ℕ) (z : ℕ → ℂ) (ρ : ℕ → ℝ) (g : ℂ → OnePoint ℂ),
        StrictMono φ ∧ (∀ n, z n ∈ D) ∧ Tendsto z atTop (𝓝 z₀) ∧
        (∀ n, 0 < ρ n) ∧ Tendsto ρ atTop (𝓝 0) ∧
        MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g ∧ (∃ ζ₁ ζ₂ : ℂ, g ζ₁ ≠ g ζ₂) ∧
        TendstoChordallyOn (fun n ζ ↦ F (φ n) (z n + (ρ n : ℂ) * ζ)) g atTop univ := by
  rw [isNormalMeromorphicSeqOn_iff_forall_isNormalMeromorphicSeqAt hD hF]
  refine ⟨fun hnot ↦ ?_, fun ⟨z₀, hz₀, hzalc⟩ hfor ↦
    (not_isNormalMeromorphicSeqAt_iff_zalcman hD hz₀ hF).mpr hzalc (hfor z₀ hz₀)⟩
  push Not at hnot
  obtain ⟨z₀, hz₀, hnot_at⟩ := hnot
  exact ⟨z₀, hz₀, (not_isNormalMeromorphicSeqAt_iff_zalcman hD hz₀ hF).mp hnot_at⟩

end ZalcmanLemma

/-! ### Section 3: Royden's normality criterion and sharpness -/

section RoydenCriterion

private lemma deriv_comp_const_add_const_mul (g : ℂ → ℂ) (z₀ ρ ζ : ℂ) :
    deriv (fun w ↦ g (z₀ + ρ * w)) ζ = ρ * deriv g (z₀ + ρ * ζ) := by
  rcases eq_or_ne ρ 0 with rfl | hρ
  · simp
  · have haff : HasDerivAt (fun w : ℂ ↦ z₀ + ρ * w) ρ ζ := by
      simpa using ((hasDerivAt_id ζ).const_mul ρ).const_add z₀
    by_cases hg : DifferentiableAt ℂ g (z₀ + ρ * ζ)
    · simpa only [Function.comp_def, mul_comm] using (hg.hasDerivAt.comp ζ haff).deriv
    · have hng : ¬ DifferentiableAt ℂ (fun w ↦ g (z₀ + ρ * w)) ζ := fun hcomp ↦ hg <| by
        have hinv : DifferentiableAt ℂ (fun y : ℂ ↦ ρ⁻¹ * (y - z₀)) (z₀ + ρ * ζ) :=
          (differentiableAt_id.sub_const z₀).const_mul ρ⁻¹
        have hpt : ρ⁻¹ * (z₀ + ρ * ζ - z₀) = ζ := by
          rw [add_sub_cancel_left, ← mul_assoc, inv_mul_cancel₀ hρ, one_mul]
        have hsub : ((fun w ↦ g (z₀ + ρ * w)) ∘ fun y ↦ ρ⁻¹ * (y - z₀)) = g := by
          ext y; dsimp; rw [← mul_assoc, mul_inv_cancel₀ hρ, one_mul, add_sub_cancel]
        exact hsub ▸ (hpt ▸ hcomp).comp (z₀ + ρ * ζ) hinv
      rw [deriv_zero_of_not_differentiableAt hg, deriv_zero_of_not_differentiableAt hng, mul_zero]

/-- **Royden's Normality Criterion (family form)**: let `ℱ` be a family of maps holomorphic into
`OnePoint ℂ` on an open set `D ⊆ ℂ`. If for every compact subset `K ⊆ D` there exists a function
`h : ℝ → ℝ` monotone on `[0, ∞)` such that
`‖deriv (OnePoint.affineChart ∘ f) z‖ ≤ h ‖OnePoint.affineChart (f z)‖` whenever `f ∈ ℱ`, `z ∈ K`,
and `f z ≠ ∞`, then `ℱ` is normal on `D`. -/
theorem isNormalMeromorphicOn_of_royden {ℱ : Set (ℂ → OnePoint ℂ)} {D : Set ℂ}
    (hD : IsOpen D) (hℱ : ∀ f ∈ ℱ, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f D)
    (hbound : ∀ K ⊆ D, IsCompact K → ∃ h : ℝ → ℝ, MonotoneOn h (Ici 0) ∧
      ∀ f ∈ ℱ, ∀ z ∈ K, f z ≠ ∞ →
        ‖deriv (fun w ↦ OnePoint.affineChart (f w)) z‖ ≤
          h ‖OnePoint.affineChart (f z)‖) :
    IsNormalMeromorphicOn ℱ D := by
  by_contra hnot_on
  obtain ⟨z₀, hz₀, f, z, ρ, g, hf, -, hz_lim, hρ_pos, hρ_lim, hg, hg0, -, -, hconv⟩ :=
    exists_zalcman_rescaling_of_not_isNormalMeromorphicOn hD hℱ hnot_on
  obtain ⟨r₀, hr₀, hball₀⟩ := Metric.isOpen_iff.mp hD z₀ hz₀
  let K : Set ℂ := closedBall z₀ (r₀ / 2)
  have hKD : K ⊆ D := (closedBall_subset_ball (half_lt_self hr₀)).trans hball₀
  obtain ⟨h, hmono, hK⟩ := hbound K hKD (isCompact_closedBall z₀ (r₀ / 2))
  have hex_fin : ∃ ζ₀ : ℂ, g ζ₀ ≠ ∞ := by
    by_contra hall
    push Not at hall
    have h0 : meromorphicSphericalDeriv g 0 = 0 := by
      rw [show g = fun _ ↦ (∞ : OnePoint ℂ) from funext hall, meromorphicSphericalDeriv_const]
    linarith [hg0]
  obtain ⟨ζ₀, hgζ₀⟩ := hex_fin
  obtain ⟨δ, hδ, hcb_fin⟩ := nhds_basis_closedBall.eventually_iff.mp
    ((hg ζ₀).continuousAt.eventually (isOpen_ne.mem_nhds hgζ₀))
  let δ' : ℝ := δ / 2
  have hδ' : 0 < δ' := half_pos hδ
  have hcb_sub : closedBall ζ₀ δ' ⊆ ball ζ₀ δ := closedBall_subset_ball (half_lt_self hδ)
  have hball_sub : ball ζ₀ δ' ⊆ ball ζ₀ δ := ball_subset_closedBall.trans hcb_sub
  let g_aff : ℂ → ℂ := fun ζ ↦ OnePoint.affineChart (g ζ)
  let G : ℕ → ℂ → OnePoint ℂ := fun n ζ ↦ f n (z n + (ρ n : ℂ) * ζ)
  let G_aff : ℕ → ℂ → ℂ := fun n ζ ↦ OnePoint.affineChart (G n ζ)
  have hg_diff : DifferentiableOn ℂ g_aff (ball ζ₀ δ) :=
    differentiableOn_affineChart_comp isOpen_ball (fun w _ ↦ (hg w).mdifferentiableWithinAt)
      fun w hw ↦ hcb_fin (ball_subset_closedBall hw)
  obtain ⟨B, hB⟩ := (isCompact_closedBall ζ₀ δ').exists_bound_of_continuousOn
    (hg_diff.continuousOn.mono hcb_sub)
  let B' : ℝ := max B 0
  have hev_K : ∀ᶠ n in atTop, ∀ ζ ∈ ball ζ₀ δ, z n + (ρ n : ℂ) * ζ ∈ K :=
    eventually_affine_mem_closedBall ζ₀ δ hz_lim hρ_pos hρ_lim (half_pos hr₀)
  have hev_fin : ∀ᶠ n in atTop, ∀ ζ ∈ closedBall ζ₀ δ, G n ζ ≠ ∞ :=
    (hconv.mono (subset_univ (closedBall ζ₀ δ))).eventually_ne_infty_of_isCompact
      (hg.continuous.continuousOn.mono (subset_univ _)) (fun _ hw ↦ hcb_fin hw)
      Subset.rfl (isCompact_closedBall ζ₀ δ)
  have hev_diff : ∀ᶠ n in atTop, DifferentiableOn ℂ (G_aff n) (ball ζ₀ δ) :=
    (hev_K.and hev_fin).mono fun n ⟨hnK, hn_fin⟩ ↦
      differentiableOn_affineChart_comp isOpen_ball
        (mdifferentiableOn_comp_affine hD (hℱ _ (hf n)) (z n) (ρ n : ℂ)
          fun ζ hζ ↦ hKD (hnK ζ hζ))
        fun ζ hζ ↦ hn_fin ζ (ball_subset_closedBall hζ)
  have hconv_aff : TendstoLocallyUniformlyOn G_aff g_aff atTop (ball ζ₀ δ) :=
    (hconv.mono (subset_univ (ball ζ₀ δ))).tendstoLocallyUniformlyOn_affineChart
      (hg.continuous.continuousOn.mono (subset_univ _))
      fun _ hw ↦ hcb_fin (ball_subset_closedBall hw)
  have hconv_der : TendstoLocallyUniformlyOn (deriv ∘ G_aff) (deriv g_aff) atTop (ball ζ₀ δ) :=
    hconv_aff.deriv hev_diff isOpen_ball
  have hconv_unif : TendstoUniformlyOn G_aff g_aff atTop (closedBall ζ₀ δ') :=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
      (isCompact_closedBall ζ₀ δ')).mp (hconv_aff.mono hcb_sub)
  have hev_bd : ∀ᶠ n in atTop, ∀ ζ ∈ closedBall ζ₀ δ', ‖G_aff n ζ‖ ≤ B' + 1 := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hconv_unif 1 one_pos] with n hn ζ hζ
    have hd : ‖G_aff n ζ - g_aff ζ‖ < 1 := by simpa [dist_eq_norm, norm_sub_rev] using hn ζ hζ
    linarith [norm_le_norm_sub_add (G_aff n ζ) (g_aff ζ), (hB ζ hζ).trans (le_max_left B 0)]
  have hderiv_zero : ∀ ζ ∈ ball ζ₀ δ', deriv g_aff ζ = 0 := fun ζ hζ ↦ by
    have hlim_lhs : Tendsto (fun n ↦ ‖deriv (G_aff n) ζ‖) atTop (𝓝 ‖deriv g_aff ζ‖) :=
      (hconv_der.tendsto_at (hball_sub hζ)).norm
    have hlim_rhs : Tendsto (fun n ↦ ρ n * h (B' + 1)) atTop (𝓝 0) := by
      simpa using hρ_lim.mul_const (h (B' + 1))
    refine norm_le_zero_iff.mp (le_of_tendsto_of_tendsto hlim_lhs hlim_rhs ?_)
    filter_upwards [hev_K, hev_fin, hev_bd] with n hnK hn_fin hn_bd
    have hchain := deriv_comp_const_add_const_mul
      (fun w ↦ OnePoint.affineChart (f n w)) (z n) (ρ n : ℂ) ζ
    rw [show deriv (G_aff n) ζ = _ from hchain, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (hρ_pos n).le]
    have hroyden := hK (f n) (hf n) (z n + (ρ n : ℂ) * ζ) (hnK ζ (hball_sub hζ))
      (hn_fin ζ (ball_subset_closedBall (hball_sub hζ)))
    have hmon := hmono (mem_Ici.mpr (norm_nonneg (G_aff n ζ)))
      (mem_Ici.mpr (by positivity : (0 : ℝ) ≤ B' + 1)) (hn_bd ζ (ball_subset_closedBall hζ))
    exact mul_le_mul_of_nonneg_left (hroyden.trans hmon) (hρ_pos n).le
  have hconst_ball : ∀ ζ ∈ ball ζ₀ δ', g ζ = g ζ₀ := fun ζ hζ ↦ by
    have hgc : OnePoint.affineChart (g ζ) = OnePoint.affineChart (g ζ₀) :=
      isOpen_ball.is_const_of_deriv_eq_zero (convex_ball ζ₀ δ').isPreconnected
        (hg_diff.mono hball_sub) hderiv_zero hζ (mem_ball_self hδ')
    rw [← coe_affineChart_of_ne_infty (hcb_fin (ball_subset_closedBall (hball_sub hζ))),
      ← coe_affineChart_of_ne_infty hgζ₀, hgc]
  have hg_const : g = fun _ ↦ g ζ₀ :=
    eq_of_mdifferentiable_of_eventuallyEq hg mdifferentiable_const
      (Eventually.mono (isOpen_ball.mem_nhds (mem_ball_self hδ')) hconst_ball)
  have h0 : meromorphicSphericalDeriv g 0 = 0 := by rw [hg_const, meromorphicSphericalDeriv_const]
  linarith [hg0]

/-- **Royden's Normality Criterion (sequence form)**: a sequence `F` of maps holomorphic into
`OnePoint ℂ` on an open set `D ⊆ ℂ` is sequentially normal on `D` whenever on each compact subset
`K ⊆ D` there is a function `h : ℝ → ℝ` monotone on `[0, ∞)` bounding
`‖deriv (OnePoint.affineChart ∘ F n) z‖ ≤ h ‖OnePoint.affineChart (F n z)‖` at finite points. -/
theorem isNormalMeromorphicSeqOn_of_royden {F : ℕ → ℂ → OnePoint ℂ} {D : Set ℂ}
    (hD : IsOpen D) (hF : ∀ n, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (F n) D)
    (hbound : ∀ K ⊆ D, IsCompact K → ∃ h : ℝ → ℝ, MonotoneOn h (Ici 0) ∧
      ∀ n, ∀ z ∈ K, F n z ≠ ∞ →
        ‖deriv (fun w ↦ OnePoint.affineChart (F n w)) z‖ ≤
          h ‖OnePoint.affineChart (F n z)‖) :
    IsNormalMeromorphicSeqOn F D := by
  rw [isNormalMeromorphicSeqOn_iff_setOn hF]
  refine isNormalMeromorphicOn_of_royden hD (by rintro _ ⟨n, rfl⟩; exact hF n) fun K hKD hK ↦ ?_
  obtain ⟨h, hmono, hbd⟩ := hbound K hKD hK
  exact ⟨h, hmono, by rintro _ ⟨n, rfl⟩ z hz hfin; exact hbd n z hz hfin⟩

/-- **Sharpness of Royden's Criterion (family form)**: on the compact subdisc
`closedBall (0 : ℂ) (1 / 2)` of the unit disc `ball (0 : ℂ) 1`, the non-normal holomorphic family
`{z ↦ n * z : n ∈ ℕ}` admits no monotone function `h` on `[0, ∞)` bounding
`‖f'(z)‖ ≤ h ‖f(z)‖`. -/
theorem not_exists_royden_bound_range_natCast_mul_unitDisc :
    ¬ ∃ h : ℝ → ℝ, MonotoneOn h (Ici 0) ∧
      ∀ f ∈ Set.range (fun (n : ℕ) (z : ℂ) ↦ (((n : ℂ) * z : ℂ) : OnePoint ℂ)),
        ∀ z ∈ closedBall (0 : ℂ) (1 / 2), f z ≠ ∞ →
          ‖deriv (fun w ↦ OnePoint.affineChart (f w)) z‖ ≤
            h ‖OnePoint.affineChart (f z)‖ := by
  rintro ⟨h, -, hbd⟩
  let n : ℕ := Nat.ceil (h 0) + 1
  have hle := hbd (fun z : ℂ ↦ (((n : ℂ) * z : ℂ) : OnePoint ℂ)) ⟨n, rfl⟩ 0
    (mem_closedBall_self (by norm_num)) (by simp)
  have hd : deriv (fun w : ℂ ↦ (n : ℂ) * w) 0 = (n : ℂ) := by simp
  simp only [OnePoint.affineChart_coe, hd, Complex.norm_natCast, mul_zero, norm_zero] at hle
  have hn_gt : h 0 < (n : ℝ) := by dsimp [n]; push_cast; linarith [Nat.le_ceil (h 0)]
  linarith

/-- **Sharpness of Royden's Criterion (sequence form)** on `closedBall (0 : ℂ) (1 / 2)`. -/
theorem not_exists_royden_bound_natCast_mul_unitDisc :
    ¬ ∃ h : ℝ → ℝ, MonotoneOn h (Ici 0) ∧
      ∀ (n : ℕ), ∀ z ∈ closedBall (0 : ℂ) (1 / 2),
        (((n : ℂ) * z : ℂ) : OnePoint ℂ) ≠ ∞ →
          ‖deriv (fun w ↦ OnePoint.affineChart ((((n : ℂ) * w : ℂ) : OnePoint ℂ))) z‖ ≤
            h ‖OnePoint.affineChart ((((n : ℂ) * z : ℂ) : OnePoint ℂ))‖ := by
  rintro ⟨h, hmono, hbd⟩
  exact not_exists_royden_bound_range_natCast_mul_unitDisc
    ⟨h, hmono, by rintro _ ⟨n, rfl⟩ z hz hfin; exact hbd n z hz hfin⟩

end RoydenCriterion

end Complex
