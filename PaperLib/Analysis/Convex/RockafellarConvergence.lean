/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Analysis.Convex.LocallyUniformCompactness
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Normed.Affine.Convex
import TauCeti.Analysis.Convex.Function.Topology

/-!
# Rockafellar Convergence for Convex Functions in Finite Dimensions

Multidimensional Rockafellar convergence theorem (Theorem 10.8): on any finite-dimensional real
normed space `E`, pointwise convergence along an arbitrary filter `l : Filter ι` of eventually
convex functions `u k : E → ℝ` on an open set `Ω ⊆ E` automatically implies:

1. **Local uniform convergence on `Ω`** (`Convex.tendstoLocallyUniformlyOn_of_tendsto`), proved by
   trapping a neighborhood of each `x₀ ∈ Ω` inside a full-dimensional simplex whose vertices bound
   `u k` uniformly from above, recovering a local lower bound by midpoint symmetry, applying
   `ConvexOn.lipschitzOnWith_ball_of_abs_le` for a uniform local Lipschitz bound, and covering a
   compact ball with a finite net.
2. **Uniform convergence on compact subsets** (`Convex.tendstoUniformlyOn_of_tendsto`).
3. **Combined limit convexity, continuity, and compact uniform convergence**
   (`Convex.convexOn_and_tendstoUniformlyOn_of_tendsto`, using `TauCeti.convexOn_of_tendsto` and
   `ConvexOn.continuousOn` for proper filters `[l.NeBot]`).
4. **Global specialization on `Set.univ`** (`Convex.tendstoLocallyUniformly_of_tendsto_univ`).
5. **Non-vacuity and hypothesis-sharpness witnesses on `EuclideanSpace ℝ (Fin 2)`**:
   the scaled quadratic family `u n x = (1 + (n + 1 : ℝ)⁻¹) * ‖x‖ ^ 2` converges locally
   uniformly to `‖·‖ ^ 2` without converging globally uniformly
   (`Convex.rockafellarConvergence_euclidean_witness`), while `u n x = ‖x‖ ^ n` on the closed unit
   ball `closedBall 0 1` shows that openness of `Ω` cannot be dropped
   (`Convex.not_tendstoUniformlyOn_closedBall_norm_pow_witness`).

## Main declarations

* `Convex.tendstoLocallyUniformlyOn_of_tendsto`
* `Convex.tendstoUniformlyOn_of_tendsto`
* `Convex.convexOn_and_tendstoUniformlyOn_of_tendsto`
* `Convex.tendstoLocallyUniformly_of_tendsto_univ`
* `Convex.rockafellarConvergence_euclidean_witness`
* `Convex.not_tendstoUniformlyOn_closedBall_norm_pow_witness`

## References

* Xin Nie, *(In)finiteness of slopes for Monge-Ampère equations at flat boundary pieces*,
  arXiv:2610.12165 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Metric Set
open scoped NNReal Topology

namespace Convex

section RockafellarConvergence

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Around every point `x₀` of an open set `Ω`, pointwise convergence of eventually convex functions
yields a ball `ball x₀ (2 * δ) ⊆ Ω` on which `u k` is eventually uniformly bounded in absolute
value. -/
private lemma eventually_abs_le_ball_of_tendsto {l : Filter ι} {Ω : Set E}
    {u : ι → E → ℝ} {uInf : E → ℝ} (hΩ : IsOpen Ω)
    (hu : ∀ᶠ k in l, ConvexOn ℝ Ω (u k))
    (hpt : ∀ x ∈ Ω, Tendsto (fun k ↦ u k x) l (𝓝 (uInf x)))
    {x₀ : E} (hx₀ : x₀ ∈ Ω) :
    ∃ δ > 0, ∃ C ≥ 0, ball x₀ (2 * δ) ⊆ Ω ∧ ∀ᶠ k in l, ∀ y ∈ ball x₀ (2 * δ), |u k y| ≤ C := by
  obtain ⟨R, hR, hballR⟩ := Metric.isOpen_iff.mp hΩ x₀ hx₀
  obtain ⟨b, hx₀_int, hb_sub⟩ :=
    exists_mem_interior_convexHull_affineBasis (Metric.ball_mem_nhds x₀ hR)
  obtain ⟨r₀, hr₀, hr₀_ball⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀_int
  set δ : ℝ := r₀ / 2
  have hδ : 0 < δ := half_pos hr₀
  have hball_int : ball x₀ (2 * δ) ⊆ interior (convexHull ℝ (Set.range b)) := by
    have hr_eq : 2 * δ = r₀ := by simp only [δ]; ring
    rwa [hr_eq]
  have hball_hull : ball x₀ (2 * δ) ⊆ convexHull ℝ (Set.range b) :=
    hball_int.trans interior_subset
  have hball_Ω : ball x₀ (2 * δ) ⊆ Ω := hball_hull.trans (hb_sub.trans hballR)
  have hrange_Ω : Set.range b ⊆ Ω :=
    (subset_convexHull ℝ (Set.range b)).trans (hb_sub.trans hballR)
  set M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ uInf (b i)) + 1
  have hM_vert : ∀ᶠ k in l, ∀ i : Fin (Module.finrank ℝ E + 1), u k (b i) < M := by
    rw [eventually_all]
    intro i
    have hlt : uInf (b i) < M := by
      have hle := Finset.le_sup' (fun j ↦ uInf (b j)) (Finset.mem_univ i)
      linarith
    exact (hpt (b i) (hrange_Ω ⟨i, rfl⟩)).eventually (gt_mem_nhds hlt)
  have hup : ∀ᶠ k in l, ∀ y ∈ ball x₀ (2 * δ), u k y ≤ M := by
    filter_upwards [hu, hM_vert] with k hk hvert y hy
    obtain ⟨z, ⟨i, rfl⟩, hyz⟩ := hk.exists_ge_of_mem_convexHull hrange_Ω (hball_hull hy)
    exact hyz.trans (hvert i).le
  have hlow₀ : ∀ᶠ k in l, uInf x₀ - 1 < u k x₀ :=
    (hpt x₀ hx₀).eventually (lt_mem_nhds (by linarith))
  set L₀ : ℝ := 2 * (uInf x₀ - 1) - M
  set C : ℝ := max |M| |L₀|
  have hC : 0 ≤ C := (abs_nonneg M).trans (le_max_left _ _)
  refine ⟨δ, hδ, C, hC, hball_Ω, ?_⟩
  filter_upwards [hu, hup, hlow₀] with k hk hk_up hk_low y hy
  have hy' : (2 : ℝ) • x₀ - y ∈ ball x₀ (2 * δ) := by
    rw [Metric.mem_ball, dist_eq_norm] at hy ⊢
    have heq : (2 : ℝ) • x₀ - y - x₀ = -(y - x₀) := by module
    rwa [heq, norm_neg]
  have hconv := hk.2 (hball_Ω hy) (hball_Ω hy')
    (by positivity : (0 : ℝ) ≤ 1 / 2) (by positivity : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hmid : (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • ((2 : ℝ) • x₀ - y) = x₀ := by module
  rw [hmid] at hconv
  simp only [smul_eq_mul] at hconv
  have hlow_y : L₀ ≤ u k y := by linarith [hk_up ((2 : ℝ) • x₀ - y) hy']
  refine abs_le.2 ⟨?_, ?_⟩
  · exact (neg_le_neg (le_max_right _ _)).trans ((neg_abs_le L₀).trans hlow_y)
  · exact (hk_up y hy).trans ((le_abs_self M).trans (le_max_left _ _))

/-- Uniform convergence on `closedBall x₀ (δ / 2)` from eventual convexity and a uniform eventual
absolute bound on `ball x₀ (2 * δ)`. -/
private lemma tendstoUniformlyOn_closedBall_of_abs_le {l : Filter ι} [l.NeBot] {Ω : Set E}
    {u : ι → E → ℝ} {uInf : E → ℝ} {x₀ : E} {δ C : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C)
    (hball_Ω : ball x₀ (2 * δ) ⊆ Ω)
    (hu : ∀ᶠ k in l, ConvexOn ℝ Ω (u k))
    (hpt : ∀ x ∈ Ω, Tendsto (fun k ↦ u k x) l (𝓝 (uInf x)))
    (hab : ∀ᶠ k in l, ∀ y ∈ ball x₀ (2 * δ), |u k y| ≤ C) :
    TendstoUniformlyOn u uInf l (closedBall x₀ (δ / 2)) := by
  set L : ℝ := 2 * C / δ + 1
  have hL_pos : 0 < L := by positivity
  have hK_le : ((Real.toNNReal (2 * C / δ) : ℝ≥0) : ℝ) ≤ L := by
    rw [Real.coe_toNNReal _ (by positivity)]
    linarith
  have hk_lip : ∀ᶠ k in l, ∀ x ∈ closedBall x₀ (δ / 2), ∀ y ∈ closedBall x₀ (δ / 2),
      dist (u k x) (u k y) ≤ L * dist x y := by
    filter_upwards [hu, hab] with k hk hC_k x hx y hy
    let v : E → ℝ := fun z ↦ u k (x₀ + z)
    have hv_conv : ConvexOn ℝ (ball (0 : E) (2 * δ)) v := by
      refine ⟨convex_ball 0 (2 * δ), fun z₁ hz₁ z₂ hz₂ a b ha hb hab_sum ↦ ?_⟩
      have hx₁ : x₀ + z₁ ∈ ball x₀ (2 * δ) := by
        simpa [Metric.mem_ball, dist_eq_norm] using hz₁
      have hx₂ : x₀ + z₂ ∈ ball x₀ (2 * δ) := by
        simpa [Metric.mem_ball, dist_eq_norm] using hz₂
      have hcomb : x₀ + (a • z₁ + b • z₂) = a • (x₀ + z₁) + b • (x₀ + z₂) := by
        calc x₀ + (a • z₁ + b • z₂)
            = (a + b) • x₀ + (a • z₁ + b • z₂) := by rw [hab_sum, one_smul]
          _ = a • (x₀ + z₁) + b • (x₀ + z₂) := by
              rw [add_smul, smul_add, smul_add]; abel
      simp only [v, hcomb, smul_eq_mul]
      exact hk.2 (hball_Ω hx₁) (hball_Ω hx₂) ha hb hab_sum
    have hv_abs : ∀ z ∈ ball (0 : E) (2 * δ), |v z| ≤ C := fun z hz ↦
      hC_k (x₀ + z) (by simpa [Metric.mem_ball, dist_eq_norm] using hz)
    have hvlip := hv_conv.lipschitzOnWith_ball_of_abs_le hδ hv_abs
    have hx_sub : x - x₀ ∈ ball (0 : E) δ := by
      have hx_ball : x ∈ ball x₀ δ := closedBall_subset_ball (half_lt_self hδ) hx
      simpa [Metric.mem_ball, dist_eq_norm] using hx_ball
    have hy_sub : y - x₀ ∈ ball (0 : E) δ := by
      have hy_ball : y ∈ ball x₀ δ := closedBall_subset_ball (half_lt_self hδ) hy
      simpa [Metric.mem_ball, dist_eq_norm] using hy_ball
    have hdist := hvlip.dist_le_mul (x - x₀) hx_sub (y - x₀) hy_sub
    simp only [v, add_sub_cancel, dist_sub_right] at hdist
    exact hdist.trans (mul_le_mul_of_nonneg_right hK_le dist_nonneg)
  have hsub_Ω : closedBall x₀ (δ / 2) ⊆ Ω :=
    (closedBall_subset_ball (by linarith : δ / 2 < 2 * δ)).trans hball_Ω
  have huInf_lip : ∀ x ∈ closedBall x₀ (δ / 2), ∀ y ∈ closedBall x₀ (δ / 2),
      dist (uInf x) (uInf y) ≤ L * dist x y := fun x hx y hy ↦ by
    have htend : Tendsto (fun k ↦ dist (u k x) (u k y)) l (𝓝 (dist (uInf x) (uInf y))) :=
      (hpt x (hsub_Ω hx)).dist (hpt y (hsub_Ω hy))
    exact le_of_tendsto htend (hk_lip.mono fun k h ↦ h x hx y hy)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  set η : ℝ := ε / (3 * L)
  have hη : 0 < η := by positivity
  obtain ⟨t, ht_sub, ht_fin, ht_cov⟩ :=
    (isCompact_closedBall x₀ (δ / 2)).elim_finite_subcover_image
      (fun c (_ : c ∈ closedBall x₀ (δ / 2)) ↦ Metric.isOpen_ball (x := c) (ε := η))
      (fun x hx ↦ mem_biUnion hx (Metric.mem_ball_self hη))
  have hpts : ∀ᶠ k in l, ∀ c ∈ t, dist (uInf c) (u k c) < ε / 3 := by
    have hfin : ∀ᶠ k in l, ∀ c ∈ ht_fin.toFinset, dist (uInf c) (u k c) < ε / 3 := by
      rw [Finset.eventually_all]
      intro c hc
      have hc_Ω : c ∈ Ω := hsub_Ω (ht_sub (ht_fin.mem_toFinset.mp hc))
      filter_upwards [Metric.tendsto_nhds.mp (hpt c hc_Ω) (ε / 3) (by positivity)] with k hk
      rwa [dist_comm]
    filter_upwards [hfin] with k hk c hc
    exact hk c (ht_fin.mem_toFinset.mpr hc)
  filter_upwards [hk_lip, hpts] with k hlip hpt_k x hx
  obtain ⟨c, hct, hxc⟩ := mem_iUnion₂.mp (ht_cov hx)
  have hc_ball : c ∈ closedBall x₀ (δ / 2) := ht_sub hct
  have hdist_xc : dist x c < η := by simpa only [Metric.mem_ball] using hxc
  have hLη : L * dist x c < ε / 3 := by
    have hmul : L * dist x c < L * η := mul_lt_mul_of_pos_left hdist_xc hL_pos
    have hcalc : L * η = ε / 3 := by
      simp only [η]
      field_simp [hL_pos.ne']
    linarith
  have h1 : dist (uInf x) (uInf c) ≤ L * dist x c := huInf_lip x hx c hc_ball
  have h2 : dist (u k c) (u k x) ≤ L * dist x c := by
    simpa only [dist_comm x c] using hlip c hc_ball x hx
  have htri1 := dist_triangle (uInf x) (uInf c) (u k c)
  have htri2 := dist_triangle (uInf x) (u k c) (u k x)
  linarith [hpt_k c hct]

/-- **Rockafellar convergence theorem (locally uniform form).** On a finite-dimensional real normed
space `E`, if a filter family `u k : E → ℝ` is eventually convex on an open set `Ω ⊆ E` and
converges pointwise on `Ω` to `uInf`, then `u` converges locally uniformly to `uInf` on `Ω`. -/
theorem tendstoLocallyUniformlyOn_of_tendsto {l : Filter ι} {Ω : Set E} {u : ι → E → ℝ}
    {uInf : E → ℝ} (hΩ : IsOpen Ω) (hu : ∀ᶠ k in l, ConvexOn ℝ Ω (u k))
    (hpt : ∀ x ∈ Ω, Tendsto (fun k ↦ u k x) l (𝓝 (uInf x))) :
    TendstoLocallyUniformlyOn u uInf l Ω := by
  rcases l.eq_or_neBot with rfl | _
  · exact fun _ _ _ _ ↦ ⟨Ω, self_mem_nhdsWithin, by simp⟩
  refine tendstoLocallyUniformlyOn_of_forall_exists_nhds fun x₀ hx₀ ↦ ?_
  obtain ⟨δ, hδ, C, hC, hball_Ω, hab⟩ := eventually_abs_le_ball_of_tendsto hΩ hu hpt hx₀
  refine ⟨closedBall x₀ (δ / 2),
    nhdsWithin_le_nhds (Metric.closedBall_mem_nhds x₀ (half_pos hδ)), ?_⟩
  exact tendstoUniformlyOn_closedBall_of_abs_le hδ hC hball_Ω hu hpt hab

/-- **Rockafellar convergence theorem (compact-subset form).** Under pointwise convergence of
eventually convex functions on an open set `Ω` in a finite-dimensional real normed space,
convergence is uniform on every compact subset `K ⊆ Ω`. -/
theorem tendstoUniformlyOn_of_tendsto {l : Filter ι} {Ω K : Set E} {u : ι → E → ℝ} {uInf : E → ℝ}
    (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (hu : ∀ᶠ k in l, ConvexOn ℝ Ω (u k))
    (hpt : ∀ x ∈ Ω, Tendsto (fun k ↦ u k x) l (𝓝 (uInf x))) :
    TendstoUniformlyOn u uInf l K :=
  (tendstoLocallyUniformlyOn_iff_forall_isCompact hΩ).mp
    (tendstoLocallyUniformlyOn_of_tendsto hΩ hu hpt) K hKΩ hK

/-- **Rockafellar convergence theorem (bundled convexity, continuity, and compact uniform
convergence).** For a proper filter `l : Filter ι`, pointwise convergence on an open set `Ω` of
eventually convex functions on a finite-dimensional real normed space yields convexity and
continuity of `uInf` on `Ω` together with uniform convergence on every compact `K ⊆ Ω`. -/
theorem convexOn_and_tendstoUniformlyOn_of_tendsto {l : Filter ι} [l.NeBot] {Ω K : Set E}
    {u : ι → E → ℝ} {uInf : E → ℝ} (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (hu : ∀ᶠ k in l, ConvexOn ℝ Ω (u k))
    (hpt : ∀ x ∈ Ω, Tendsto (fun k ↦ u k x) l (𝓝 (uInf x))) :
    ConvexOn ℝ Ω uInf ∧ ContinuousOn uInf Ω ∧ TendstoUniformlyOn u uInf l K :=
  let huInf : ConvexOn ℝ Ω uInf := TauCeti.convexOn_of_tendsto hu hpt
  ⟨huInf, huInf.continuousOn hΩ, tendstoUniformlyOn_of_tendsto hΩ hK hKΩ hu hpt⟩

/-- **Rockafellar convergence theorem (global form).** Pointwise convergence on a finite-dimensional
real normed space `E` of eventually globally convex functions is locally uniform on `E`. -/
theorem tendstoLocallyUniformly_of_tendsto_univ {l : Filter ι} {u : ι → E → ℝ} {uInf : E → ℝ}
    (hu : ∀ᶠ k in l, ConvexOn ℝ Set.univ (u k))
    (hpt : ∀ x : E, Tendsto (fun k ↦ u k x) l (𝓝 (uInf x))) :
    TendstoLocallyUniformly u uInf l :=
  tendstoLocallyUniformlyOn_univ.mp
    (tendstoLocallyUniformlyOn_of_tendsto isOpen_univ hu fun x _ ↦ hpt x)

end RockafellarConvergence

/-! ### Non-vacuity witness and sharpness counterexample -/

section Witnesses

/-- Active `[Nontrivial]` non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`: the globally convex
sequence `u n x = (1 + (n + 1 : ℝ)⁻¹) * ‖x‖ ^ 2` converges locally uniformly to `uInf x = ‖x‖ ^ 2`
and uniformly on `closedBall 0 1`, with convex continuous limit on `ball 0 2`, while failing to
converge globally uniformly on `EuclideanSpace ℝ (Fin 2)`. -/
theorem rockafellarConvergence_euclidean_witness :
    let u : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun n x ↦ (1 + ((n : ℝ) + 1)⁻¹) * ‖x‖ ^ 2
    let uInf : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x‖ ^ 2
    Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧
      (∀ n : ℕ, ConvexOn ℝ Set.univ (u n)) ∧
      (∀ x, Tendsto (fun n ↦ u n x) atTop (𝓝 (uInf x))) ∧
      ConvexOn ℝ (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2) uInf ∧
      ContinuousOn uInf (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2) ∧
      TendstoUniformlyOn u uInf atTop (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
      TendstoLocallyUniformly u uInf atTop ∧
      ¬ TendstoUniformly u uInf atTop := by
  let u : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun n x ↦ (1 + ((n : ℝ) + 1)⁻¹) * ‖x‖ ^ 2
  let uInf : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x‖ ^ 2
  have hu_conv : ∀ n : ℕ, ConvexOn ℝ Set.univ (u n) := fun n ↦ by
    have hnorm_sq : ConvexOn ℝ Set.univ uInf :=
      convexOn_univ_norm.pow (fun _ _ ↦ norm_nonneg _) 2
    simpa only [u, uInf, Pi.smul_apply, smul_eq_mul] using
      hnorm_sq.smul (by positivity : (0 : ℝ) ≤ 1 + ((n : ℝ) + 1)⁻¹)
  have hpt : ∀ x, Tendsto (fun n ↦ u n x) atTop (𝓝 (uInf x)) := fun x ↦ by
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hcoeff : Tendsto (fun n : ℕ ↦ 1 + ((n : ℝ) + 1)⁻¹) atTop (𝓝 1) := by
      simpa only [add_zero] using tendsto_const_nhds.add hinv
    simpa only [u, uInf, one_mul] using hcoeff.mul_const (‖x‖ ^ 2)
  have hbundle := convexOn_and_tendstoUniformlyOn_of_tendsto isOpen_ball
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (closedBall_subset_ball (by norm_num : (1 : ℝ) < 2))
    (Eventually.of_forall fun n ↦ (hu_conv n).subset (subset_univ _) (convex_ball 0 2))
    fun x _ ↦ hpt x
  have hnot_unif : ¬ TendstoUniformly u uInf atTop := by
    intro hunif
    rw [Metric.tendstoUniformly_iff] at hunif
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hunif 1 zero_lt_one)
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
    have he₀ : ‖e₀‖ = 1 := by simp [e₀]
    let x : EuclideanSpace ℝ (Fin 2) := ((N : ℝ) + 1) • e₀
    have hx_norm : ‖x‖ = (N : ℝ) + 1 := by
      simp [x, norm_smul, he₀, Real.norm_of_nonneg (by positivity : 0 ≤ (N : ℝ) + 1)]
    have hdist := hN N le_rfl x
    have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hdiff : dist (uInf x) (u N x) = (N : ℝ) + 1 := by
      rw [Real.dist_eq, abs_sub_comm]
      have hval : u N x - uInf x = (N : ℝ) + 1 := by
        simp only [u, uInf, hx_norm]
        field_simp [hpos.ne']
        ring
      rw [hval, abs_of_pos hpos]
    linarith [Nat.cast_nonneg (α := ℝ) N]
  exact ⟨inferInstance, hu_conv, hpt, hbundle.1, hbundle.2.1, hbundle.2.2,
    tendstoLocallyUniformly_of_tendsto_univ (Eventually.of_forall hu_conv) hpt, hnot_unif⟩

/-- Sharpness counterexample on `closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1`: the continuous convex
functions `u n x = ‖x‖ ^ n` converge pointwise on the closed unit ball `K` to the convex function
`uInf x = if ‖x‖ = 1 then 1 else 0`, yet `K` is not open, `uInf` is discontinuous on `K`, and `u`
fails to converge uniformly (or locally uniformly) on `K` to any function. -/
theorem not_tendstoUniformlyOn_closedBall_norm_pow_witness :
    let K : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    let u : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ := fun n x ↦ ‖x‖ ^ n
    let uInf : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ if ‖x‖ = 1 then 1 else 0
    ¬ IsOpen K ∧ IsCompact K ∧ Convex ℝ K ∧
      (∀ n : ℕ, ConvexOn ℝ K (u n)) ∧
      (∀ x ∈ K, Tendsto (fun n ↦ u n x) atTop (𝓝 (uInf x))) ∧
      ConvexOn ℝ K uInf ∧
      ¬ ContinuousOn uInf K ∧
      (¬ ∃ g : EuclideanSpace ℝ (Fin 2) → ℝ, TendstoUniformlyOn u g atTop K) ∧
      (¬ ∃ g : EuclideanSpace ℝ (Fin 2) → ℝ, TendstoLocallyUniformlyOn u g atTop K) := by
  let K : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
  let u : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ := fun n x ↦ ‖x‖ ^ n
  let uInf : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ if ‖x‖ = 1 then 1 else 0
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₀_mem : e₀ ∈ K := by simp [K, he₀_norm]
  have hnot_open : ¬ IsOpen K := by
    intro hK_open
    obtain ⟨r, hr, hr_ball⟩ := Metric.isOpen_iff.mp hK_open e₀ he₀_mem
    let z : EuclideanSpace ℝ (Fin 2) := (1 + r / 2) • e₀
    have hz_ball : z ∈ Metric.ball e₀ r := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hz_sub : z - e₀ = (r / 2) • e₀ := by
        simp only [z]
        module
      rw [hz_sub, norm_smul, he₀_norm, mul_one, Real.norm_of_nonneg (half_pos hr).le]
      exact half_lt_self hr
    have hz_mem : z ∈ K := hr_ball hz_ball
    rw [Metric.mem_closedBall, dist_zero_right] at hz_mem
    have hz_norm : ‖z‖ = 1 + r / 2 := by
      simp [z, norm_smul, he₀_norm, Real.norm_of_nonneg (by positivity : 0 ≤ 1 + r / 2)]
    linarith
  have hu_conv : ∀ n : ℕ, ConvexOn ℝ K (u n) := fun n ↦
    (convexOn_univ_norm.pow (fun _ _ ↦ norm_nonneg _) n).subset (subset_univ _)
      (convex_closedBall 0 1)
  have hpt : ∀ x ∈ K, Tendsto (fun n ↦ u n x) atTop (𝓝 (uInf x)) := fun x hx ↦ by
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    rcases hx.eq_or_lt with h1 | hlt
    · simp [u, uInf, h1]
    · simp only [u, uInf, hlt.ne, ↓reduceIte]
      exact tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg x) hlt
  have huInf_conv : ConvexOn ℝ K uInf :=
    TauCeti.convexOn_of_tendsto (Eventually.of_forall hu_conv) hpt
  have hnot_cont : ¬ ContinuousOn uInf K := by
    intro hcont
    let t : ℕ → EuclideanSpace ℝ (Fin 2) := fun n ↦ (1 - ((n : ℝ) + 2)⁻¹) • e₀
    have ht_coeff : ∀ n : ℕ, 0 < 1 - ((n : ℝ) + 2)⁻¹ ∧ 1 - ((n : ℝ) + 2)⁻¹ < 1 := fun n ↦ by
      have h2 : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hinv_pos : 0 < ((n : ℝ) + 2)⁻¹ := by positivity
      have hinv_lt : ((n : ℝ) + 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h2
      exact ⟨by linarith, by linarith⟩
    have ht_norm : ∀ n : ℕ, ‖t n‖ = 1 - ((n : ℝ) + 2)⁻¹ := fun n ↦ by
      simp [t, norm_smul, he₀_norm, Real.norm_of_nonneg (ht_coeff n).1.le]
    have ht_mem : ∀ n : ℕ, t n ∈ K := fun n ↦ by
      rw [Metric.mem_closedBall, dist_zero_right, ht_norm n]
      exact (ht_coeff n).2.le
    have ht_lim : Tendsto t atTop (𝓝 e₀) := by
      have hinv0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hc1 : Tendsto (fun n : ℕ ↦ 1 - ((n : ℝ) + 2)⁻¹) atTop (𝓝 1) := by
        simpa only [sub_zero] using tendsto_const_nhds.sub hinv0
      simpa only [one_smul] using hc1.smul_const e₀
    have ht_within : Tendsto t atTop (𝓝[K] e₀) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within t ht_lim (Eventually.of_forall ht_mem)
    have hval_lim : Tendsto (fun n ↦ uInf (t n)) atTop (𝓝 (uInf e₀)) :=
      (hcont.continuousWithinAt he₀_mem).tendsto.comp ht_within
    have hzero : (fun n ↦ uInf (t n)) = fun _ ↦ (0 : ℝ) := by
      ext n
      simp [uInf, ht_norm n, (ht_coeff n).2.ne]
    have he₀_val : uInf e₀ = 1 := by simp [uInf, he₀_norm]
    rw [hzero, he₀_val] at hval_lim
    have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique tendsto_const_nhds hval_lim
    norm_num at h01
  have hnot_loc : ¬ ∃ g : EuclideanSpace ℝ (Fin 2) → ℝ, TendstoLocallyUniformlyOn u g atTop K := by
    rintro ⟨g, hg⟩
    have hg_cont : ContinuousOn g K := hg.continuousOn
      (Eventually.of_forall fun n ↦ (continuous_norm.pow n).continuousOn).frequently
    have hg_eq : EqOn g uInf K := fun x hx ↦ tendsto_nhds_unique (hg.tendsto_at hx) (hpt x hx)
    exact hnot_cont (hg_cont.congr fun x hx ↦ (hg_eq hx).symm)
  refine ⟨hnot_open, isCompact_closedBall 0 1, convex_closedBall 0 1, hu_conv, hpt, huInf_conv,
    hnot_cont, ?_, hnot_loc⟩
  rintro ⟨g, hg⟩
  exact hnot_loc ⟨g, hg.tendstoLocallyUniformlyOn⟩

end Witnesses

end Convex
