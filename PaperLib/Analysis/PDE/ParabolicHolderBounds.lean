module

public import PaperLib.Analysis.PDE.ParabolicHolder

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import Mathlib.Analysis.Normed.Module.Multilinear.Curry
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Holder

/-!
# Continuity, Smooth Inclusions, and Difference Bounds for Parabolic Hölder Spaces

This module establishes joint space-time continuity, smooth (`C^∞`) function inclusions, uniform
backward-cylinder temporal and second-order spatial difference bounds, and exponent-sharpness
witnesses for Krylov's parabolic Hölder predicates `ParabolicHolder.IsParabolicHolderOn` and
`ParabolicHolder.IsLocalParabolicHolder` between universe-polymorphic normed real vector spaces
`E` and `F` under standard Lean axioms.

## Main declarations

* `ParabolicHolder.IsParabolicHolderOn.continuousOn_ball_Icc` and
  `ParabolicHolder.IsLocalParabolicHolder.continuousOn`: joint space-time continuity on parabolic
  cylinders and arbitrary subsets `U ⊆ E × ℝ`.
* `ParabolicHolder.IsParabolicHolderOn.of_contDiff_of_norm_iteratedFDeriv_le`,
  `ParabolicHolder.IsParabolicHolderOn.of_contDiff_ball_Icc`,
  `ParabolicHolder.IsParabolicHolderOn.of_contDiff_ball_Icc_of_finiteDimensional`,
  `ParabolicHolder.IsLocalParabolicHolder.of_contDiff_isOpen`,
  `ParabolicHolder.IsLocalParabolicHolder.of_contDiff`, and
  `ParabolicHolder.IsLocalParabolicHolder.of_contDiff_cylinder_Ioc`: smooth function inclusions
  with and without finite-dimensionality assumptions.
* `ParabolicHolder.IsLocalParabolicHolder.exists_backward_cylinder_bounds`: uniform supremum,
  backward temporal difference, and symmetric spatial second-difference bounds of order
  `min α 1` on backward cylinders `Metric.ball p.1 r ×ˢ Set.Icc (p.2 - r ^ 2) p.2`.
* `ParabolicHolder.isParabolicHolderOn_half_abs_rpow_half` and
  `ParabolicHolder.not_isParabolicHolderOn_one_abs_rpow_half`: sharpness witnesses for
  `p ↦ |p.2| ^ (1 / 2 : ℝ)`.

## References

* Wenxiong Chen, Lingwei Ma, *Gibbons' conjecture for entire solutions of master equations*,
  arXiv:2304.07888 (2023) (source licensed under CC BY 4.0).
-/

public section

open Set

namespace ParabolicHolder

/-! ### Joint Space-Time Continuity -/

section Continuity

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma continuousOn_ball_Icc_of_le_half {α : ℝ} {x₀ : E} {r a b : ℝ} {u : E × ℝ → F}
    (hα0 : 0 < α) (hhalf : α ≤ 1 / 2)
    (hu : IsParabolicHolderOn α (Metric.ball x₀ r) (Icc a b) u) :
    ContinuousOn u (Metric.ball x₀ r ×ˢ Icc a b) := by
  obtain ⟨C, _, hC⟩ := (isParabolicHolderOn_iff_of_le_half hα0 hhalf).mp hu
  intro p hp
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  let g : E × ℝ → ℝ := fun q ↦
    C * (‖q.1 - p.1‖ + |q.2 - p.2| ^ (1 / 2 : ℝ)) ^ (2 * α)
  have hg_cont : Continuous g := by
    have h1 : Continuous fun q : E × ℝ ↦ ‖q.1 - p.1‖ :=
      (continuous_fst.sub continuous_const).norm
    have h2 : Continuous fun q : E × ℝ ↦ |q.2 - p.2| ^ (1 / 2 : ℝ) :=
      ((continuous_snd.sub continuous_const).abs).rpow_const fun _ ↦ Or.inr (by norm_num)
    exact continuous_const.mul ((h1.add h2).rpow_const fun _ ↦ Or.inr (by positivity))
  have hgp : g p = 0 := by
    have h2α : (2 * α : ℝ) ≠ 0 := by linarith
    simp [g, Real.zero_rpow h2α]
  have hg_lim : Filter.Tendsto g (nhdsWithin p (Metric.ball x₀ r ×ˢ Icc a b)) (nhds 0) := by
    rw [← hgp]
    exact hg_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hg_lim
  filter_upwards [eventually_mem_nhdsWithin] with q hq
  exact hC q.1 hq.1 p.1 hp.1 q.2 hq.2 p.2 hp.2

private lemma continuousOn_ball_Icc_of_gt_half_le_one {α : ℝ} {x₀ : E} {r a b : ℝ}
    {u : E × ℝ → F} (hhalf : 1 / 2 < α) (hα1 : α ≤ 1)
    (hu : IsParabolicHolderOn α (Metric.ball x₀ r) (Icc a b) u) :
    ContinuousOn u (Metric.ball x₀ r ×ˢ Icc a b) := by
  have hα0 : 0 < α := by linarith
  obtain ⟨hd, ⟨Ct, _, hCt⟩, -, -⟩ := (isParabolicHolderOn_iff_of_gt_half_le_one hhalf hα1).mp hu
  intro p hp
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  let g : E × ℝ → ℝ := fun q ↦ Ct * |q.2 - p.2| ^ α + ‖u (q.1, p.2) - u (p.1, p.2)‖
  have hg1 : ContinuousAt (fun q : E × ℝ ↦ Ct * |q.2 - p.2| ^ α) p :=
    (continuous_const.mul (((continuous_snd.sub continuous_const).abs).rpow_const
      fun _ ↦ Or.inr hα0.le)).continuousAt
  have hg2 : ContinuousAt (fun q : E × ℝ ↦ ‖u (q.1, p.2) - u (p.1, p.2)‖) p := by
    have hx : ContinuousAt (fun y : E ↦ u (y, p.2)) p.1 := (hd p.1 hp.1 p.2 hp.2).continuousAt
    exact ((hx.comp continuous_fst.continuousAt).sub continuousAt_const).norm
  have hgp : g p = 0 := by
    simp [g, Real.zero_rpow hα0.ne']
  have hg_lim : Filter.Tendsto g (nhdsWithin p (Metric.ball x₀ r ×ˢ Icc a b)) (nhds 0) := by
    rw [← hgp]
    exact (hg1.add hg2).tendsto.mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hg_lim
  filter_upwards [eventually_mem_nhdsWithin] with q hq
  calc
    ‖u q - u p‖ = ‖(u (q.1, q.2) - u (q.1, p.2)) + (u (q.1, p.2) - u (p.1, p.2))‖ := by
      rcases q with ⟨qx, qt⟩; rcases p with ⟨px, pt⟩; abel_nf
    _ ≤ ‖u (q.1, q.2) - u (q.1, p.2)‖ + ‖u (q.1, p.2) - u (p.1, p.2)‖ := norm_add_le _ _
    _ ≤ Ct * |q.2 - p.2| ^ α + ‖u (q.1, p.2) - u (p.1, p.2)‖ :=
      add_le_add_left (hCt q.1 hq.1 q.2 hq.2 p.2 hp.2) _

private lemma continuousOn_ball_Icc_aux {x₀ : E} {r a b : ℝ} :
    ∀ (k : ℕ) {α : ℝ} {u : E × ℝ → F},
      α ≤ k + 1 →
      IsParabolicHolderOn α (Metric.ball x₀ r) (Icc a b) u →
      ContinuousOn u (Metric.ball x₀ r ×ˢ Icc a b)
  | 0, α, u, hα, hu => by
    have hα0 : 0 < α := hu.pos
    have hα1 : α ≤ 1 := by simpa using hα
    by_cases hhalf : α ≤ 1 / 2
    · exact continuousOn_ball_Icc_of_le_half hα0 hhalf hu
    · push Not at hhalf
      exact continuousOn_ball_Icc_of_gt_half_le_one hhalf hα1 hu
  | k + 1, α, u, hα, hu => by
    by_cases hα1 : α ≤ 1
    · exact continuousOn_ball_Icc_aux 0 (by simpa using hα1) hu
    · push Not at hα1
      obtain ⟨ut, hut, hcd, -, hut_hol, -⟩ := (isParabolicHolderOn_iff_of_gt_one hα1).mp hu
      have hut_cont : ContinuousOn ut (Metric.ball x₀ r ×ˢ Icc a b) :=
        continuousOn_ball_Icc_aux k (by push_cast at hα ⊢; linarith) hut_hol
      intro p hp
      have hnhds : ut ⁻¹' Metric.ball (ut p) 1 ∈
          nhdsWithin p (Metric.ball x₀ r ×ˢ Icc a b) :=
        hut_cont p hp (Metric.ball_mem_nhds (ut p) zero_lt_one)
      obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhdsWithin_iff.mp hnhds
      have hx_open : dist p.1 x₀ < r := Metric.mem_ball.mp hp.1
      let δx := min (δ / 2) (r - dist p.1 x₀)
      have hδx : 0 < δx := lt_min (by linarith) (sub_pos.mpr hx_open)
      have hball_sub : Metric.ball p.1 δx ⊆ Metric.ball x₀ r := by
        intro y hy
        rw [Metric.mem_ball] at hy ⊢
        linarith [dist_triangle y p.1 x₀, min_le_right (δ / 2) (r - dist p.1 x₀)]
      let J := Icc (max a (p.2 - δ / 2)) (min b (p.2 + δ / 2))
      have hJ_sub : J ⊆ Icc a b :=
        Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
      have hpJ : p.2 ∈ J :=
        ⟨max_le hp.2.1 (by linarith), le_min hp.2.2 (by linarith)⟩
      let M := ‖ut p‖ + 1
      have hM_bound : ∀ y ∈ Metric.ball p.1 δx, ∀ τ ∈ J, ‖ut (y, τ)‖ ≤ M := by
        intro y hy τ hτ
        have hdist : (y, τ) ∈ Metric.ball p δ := by
          rw [Metric.mem_ball, Prod.dist_eq]
          refine max_lt ?_ ?_
          · exact (Metric.mem_ball.mp hy).trans_le ((min_le_left _ _).trans (by linarith))
          · rw [Real.dist_eq]
            have h1 : p.2 - δ / 2 ≤ τ := (le_max_right _ _).trans hτ.1
            have h2 : τ ≤ p.2 + δ / 2 := hτ.2.trans (min_le_right _ _)
            cases abs_cases (τ - p.2) <;> linarith
        have hmem : ut (y, τ) ∈ Metric.ball (ut p) 1 :=
          hδ_sub ⟨hdist, hball_sub hy, hJ_sub hτ⟩
        rw [Metric.mem_ball, dist_eq_norm] at hmem
        calc
          ‖ut (y, τ)‖ = ‖(ut (y, τ) - ut p) + ut p‖ := by abel_nf
          _ ≤ ‖ut (y, τ) - ut p‖ + ‖ut p‖ := norm_add_le _ _
          _ ≤ 1 + ‖ut p‖ := add_le_add_left hmem.le _
          _ = M := add_comm _ _
      have ht_mvt : ∀ y ∈ Metric.ball p.1 δx, ∀ t ∈ J,
          ‖u (y, t) - u (y, p.2)‖ ≤ M * |t - p.2| := by
        intro y hy t ht
        have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := fun τ ↦ u (y, τ)) (f' := fun τ ↦ ut (y, τ)) (s := J) (C := M)
          (fun τ hτ ↦ (hut y (hball_sub hy) τ (hJ_sub hτ)).mono hJ_sub)
          (fun τ hτ ↦ hM_bound y hy τ hτ)
          (convex_Icc _ _) hpJ ht
        simpa [Real.norm_eq_abs] using hmvt
      have hQJ : Metric.ball p.1 δx ×ˢ J ∈ nhdsWithin p (Metric.ball x₀ r ×ˢ Icc a b) := by
        have hO : Metric.ball p.1 δx ×ˢ Ioo (p.2 - δ / 2) (p.2 + δ / 2) ∈
            nhdsWithin p (Metric.ball x₀ r ×ˢ Icc a b) := by
          refine nhdsWithin_le_nhds ?_
          rw [nhds_prod_eq]
          exact Filter.prod_mem_prod (Metric.ball_mem_nhds p.1 hδx)
            (Ioo_mem_nhds (by linarith) (by linarith))
        refine Filter.mem_of_superset (Filter.inter_mem eventually_mem_nhdsWithin hO) ?_
        rintro ⟨y, t⟩ ⟨⟨_, ht1⟩, ⟨hy, ht2⟩⟩
        exact ⟨hy, max_le ht1.1 ht2.1.le, le_min ht1.2 ht2.2.le⟩
      rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
      let g : E × ℝ → ℝ := fun q ↦ M * |q.2 - p.2| + ‖u (q.1, p.2) - u (p.1, p.2)‖
      have hg1 : ContinuousAt (fun q : E × ℝ ↦ M * |q.2 - p.2|) p :=
        (continuous_const.mul (continuous_snd.sub continuous_const).abs).continuousAt
      have hg2 : ContinuousAt (fun q : E × ℝ ↦ ‖u (q.1, p.2) - u (p.1, p.2)‖) p := by
        have hx : ContinuousAt (fun y : E ↦ u (y, p.2)) p.1 :=
          (hcd p.2 hp.2).continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds hp.1)
        exact ((hx.comp continuous_fst.continuousAt).sub continuousAt_const).norm
      have hgp : g p = 0 := by simp [g]
      have hg_lim : Filter.Tendsto g (nhdsWithin p (Metric.ball x₀ r ×ˢ Icc a b)) (nhds 0) := by
        rw [← hgp]
        exact (hg1.add hg2).tendsto.mono_left nhdsWithin_le_nhds
      refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hg_lim
      filter_upwards [hQJ] with q hq
      calc
        ‖u q - u p‖ = ‖(u (q.1, q.2) - u (q.1, p.2)) + (u (q.1, p.2) - u (p.1, p.2))‖ := by
          rcases q with ⟨qx, qt⟩; rcases p with ⟨px, pt⟩; abel_nf
        _ ≤ ‖u (q.1, q.2) - u (q.1, p.2)‖ + ‖u (q.1, p.2) - u (p.1, p.2)‖ := norm_add_le _ _
        _ ≤ M * |q.2 - p.2| + ‖u (q.1, p.2) - u (p.1, p.2)‖ :=
          add_le_add_left (ht_mvt q.1 hq.1 q.2 hq.2) _

/-- Any function satisfying `IsParabolicHolderOn` on a cylinder `Metric.ball x₀ r ×ˢ Set.Icc a b`
is jointly continuous on `Metric.ball x₀ r ×ˢ Set.Icc a b`. -/
theorem IsParabolicHolderOn.continuousOn_ball_Icc {α : ℝ} {x₀ : E} {r a b : ℝ}
    {u : E × ℝ → F} (hu : IsParabolicHolderOn α (Metric.ball x₀ r) (Icc a b) u) :
    ContinuousOn u (Metric.ball x₀ r ×ˢ Icc a b) := by
  have hle : α ≤ (⌈α⌉₊ : ℝ) + 1 := by linarith [Nat.le_ceil α]
  exact continuousOn_ball_Icc_aux ⌈α⌉₊ hle hu

/-- Any function satisfying `IsLocalParabolicHolder` on `U ⊆ E × ℝ` is jointly continuous on
`U`. -/
theorem IsLocalParabolicHolder.continuousOn {α : ℝ} {U : Set (E × ℝ)} {u : E × ℝ → F}
    (hu : IsLocalParabolicHolder α U u) :
    ContinuousOn u U := by
  intro p hp
  obtain ⟨r, hr, a, ha, b, hb, -, hnhds, hQ⟩ := (isLocalParabolicHolder_iff.mp hu).2 p hp
  have hpQ : p ∈ Metric.ball p.1 r ×ˢ Icc a b :=
    ⟨Metric.mem_ball_self hr, ha.le, hb⟩
  exact (hQ.continuousOn_ball_Icc p hpQ).mono_of_mem_nhdsWithin hnhds

end Continuity

/-! ### Smooth Function (`ContDiff`) Inclusions -/

section SmoothInclusions

universe u v

private lemma self_le_rpow_of_le {d A γ : ℝ} (hd0 : 0 ≤ d) (hdA : d ≤ A) (hA1 : 1 ≤ A)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    d ≤ A ^ (1 - γ) * d ^ γ := by
  rcases eq_or_lt_of_le hd0 with rfl | hd_pos
  · simp [Real.zero_rpow hγ0.ne']
  · have hA_pos : 0 < A := by linarith
    calc
      d = d ^ (1 - γ) * d ^ γ := by
        rw [← Real.rpow_add hd_pos, sub_add_cancel, Real.rpow_one]
      _ ≤ A ^ (1 - γ) * d ^ γ := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hd0 γ)
        exact Real.rpow_le_rpow hd0 hdA (by linarith)

private lemma norm_fderiv_eq_iteratedFDeriv_one {X G : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (f : X → G) (p : X) :
    ‖fderiv ℝ f p‖ = ‖iteratedFDeriv ℝ 1 f p‖ := by
  have h : continuousMultilinearCurryFin1 ℝ X G (iteratedFDeriv ℝ 1 f p) = fderiv ℝ f p := by
    ext v
    simp
  rw [← h, LinearIsometryEquiv.norm_map]

private lemma norm_fderiv_fderiv_eq_iteratedFDeriv_two {X G : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (f : X → G) (p : X) :
    ‖fderiv ℝ (fderiv ℝ f) p‖ = ‖iteratedFDeriv ℝ 2 f p‖ := by
  rw [← TauCeti.continuousMultilinearCurryFin2_iteratedFDeriv_two,
    LinearIsometryEquiv.norm_map]

private lemma fderiv_slice_fst_eq {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {u : E × ℝ → G} {x : E} {t : ℝ} (hu : DifferentiableAt ℝ u (x, t)) :
    fderiv ℝ (fun y ↦ u (y, t)) x =
      (fderiv ℝ u (x, t)).comp (ContinuousLinearMap.inl ℝ E ℝ) := by
  have hinl : HasFDerivAt (fun y : E ↦ (y, t)) (ContinuousLinearMap.inl ℝ E ℝ) x :=
    ((hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)).congr_fderiv (by ext v <;> simp)
  exact (hu.hasFDerivAt.comp x hinl).fderiv

private lemma norm_inl_le_one (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ‖ContinuousLinearMap.inl ℝ E ℝ‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  simp [Prod.norm_def]

private lemma iteratedFDeriv_slice_fst_eq_of_isOpen {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {W : Set (E × ℝ)} {u : E × ℝ → G} (hW : IsOpen W) (hu : ContDiffOn ℝ (⊤ : ℕ∞) u W)
    {p : E × ℝ} (hp : p ∈ W) (i : ℕ) :
    iteratedFDeriv ℝ i (fun y ↦ u (y, p.2)) p.1 =
      (ContinuousMultilinearMap.compContinuousLinearMapL (F := G)
        (fun _ : Fin i ↦ ContinuousLinearMap.inl ℝ E ℝ)) (iteratedFDeriv ℝ i u p) := by
  let inl := ContinuousLinearMap.inl ℝ E ℝ
  let s : Set (E × ℝ) := (· + ((0 : E), p.2)) ⁻¹' W
  have hs : IsOpen s := hW.preimage (continuous_id.add continuous_const)
  have hs₀ : IsOpen (inl ⁻¹' s) := hs.preimage inl.continuous
  have hp_eq : inl p.1 + ((0 : E), p.2) = p := by ext <;> simp [inl]
  have hx_s₀ : p.1 ∈ inl ⁻¹' s := by simp [s, hp_eq, hp]
  have hinl_s : inl p.1 ∈ s := hx_s₀
  let f : E × ℝ → G := fun q ↦ u (q + ((0 : E), p.2))
  have hf : ContDiffOn ℝ (⊤ : ℕ∞) f s :=
    hu.comp (contDiff_id.add contDiff_const).contDiffOn (fun _ hq ↦ hq)
  have hcomp := inl.iteratedFDerivWithin_comp_right hf hs.uniqueDiffOn hs₀.uniqueDiffOn
    hx_s₀ (i := i) (by simp)
  rw [iteratedFDerivWithin_of_isOpen i hs₀ hx_s₀,
    iteratedFDerivWithin_of_isOpen i hs hinl_s] at hcomp
  have hfun : f ∘ inl = fun y : E ↦ u (y, p.2) := by
    funext y; simp [f, inl]
  have hshift := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := u) i ((0 : E), p.2) (inl p.1)
  rw [hfun] at hcomp
  rw [hcomp, show iteratedFDeriv ℝ i f (inl p.1) = iteratedFDeriv ℝ i u p by
    simpa [f, hp_eq] using hshift]
  rfl

private lemma of_contDiffOn_zero {E : Type u} {G : Type (max u v)}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {α : ℝ} {S : Set E} {T : Set ℝ} {W : Set (E × ℝ)} {u : E × ℝ → G} {D Dt M : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hS_conv : Convex ℝ S) (hT_conv : Convex ℝ T)
    (hW_open : IsOpen W) (hSTW : S ×ˢ T ⊆ W) (hu : ContDiffOn ℝ (⊤ : ℕ∞) u W)
    (hD : ∀ x₁ ∈ S, ∀ x₂ ∈ S, ‖x₁ - x₂‖ ≤ D)
    (hDt : ∀ t₁ ∈ T, ∀ t₂ ∈ T, |t₁ - t₂| ≤ Dt)
    (hM : ∀ m ≤ 2, ∀ p ∈ S ×ˢ T, ‖iteratedFDeriv ℝ m u p‖ ≤ M) :
    IsParabolicHolderOn α S T u := by
  let D₁ := max 1 D
  let Dt₁ := max 1 Dt
  let M₁ := max 0 M
  have hD₁ : 1 ≤ D₁ := le_max_left 1 D
  have hDt₁ : 1 ≤ Dt₁ := le_max_left 1 Dt
  have hM₁0 : 0 ≤ M₁ := le_max_left 0 M
  have hST_conv : Convex ℝ (S ×ˢ T) := hS_conv.prod hT_conv
  have hdiff1 : ∀ p ∈ S ×ˢ T, DifferentiableAt ℝ u p := fun p hp ↦
    (hu.contDiffAt (hW_open.mem_nhds (hSTW hp))).differentiableAt (by simp)
  have hbound1 : ∀ p ∈ S ×ˢ T, ‖fderiv ℝ u p‖ ≤ M₁ := fun p hp ↦ by
    rw [norm_fderiv_eq_iteratedFDeriv_one]
    exact (hM 1 (by omega) p hp).trans (le_max_right 0 M)
  have hmvt1 : ∀ p₁ ∈ S ×ˢ T, ∀ p₂ ∈ S ×ˢ T, ‖u p₁ - u p₂‖ ≤ M₁ * ‖p₁ - p₂‖ :=
    fun p₁ hp₁ p₂ hp₂ ↦
      Convex.norm_image_sub_le_of_norm_fderiv_le hdiff1 hbound1 hST_conv hp₂ hp₁
  by_cases hhalf : α ≤ 1 / 2
  · rw [isParabolicHolderOn_iff_of_le_half hα0 hhalf]
    let A := max 1 (D₁ + Dt₁ ^ (1 / 2 : ℝ))
    have hA1 : 1 ≤ A := le_max_left _ _
    let K := M₁ * Dt₁ ^ (1 / 2 : ℝ) * A ^ (1 - 2 * α)
    refine ⟨K, by positivity, fun x₁ hx₁ x₂ hx₂ t₁ ht₁ t₂ ht₂ ↦ ?_⟩
    let d := ‖x₁ - x₂‖ + |t₁ - t₂| ^ (1 / 2 : ℝ)
    have hd0 : 0 ≤ d := by positivity
    have hx_le : ‖x₁ - x₂‖ ≤ D₁ := (hD x₁ hx₁ x₂ hx₂).trans (le_max_right 1 D)
    have ht_le : |t₁ - t₂| ≤ Dt₁ := (hDt t₁ ht₁ t₂ ht₂).trans (le_max_right 1 Dt)
    have hdA : d ≤ A := by
      refine (add_le_add hx_le ?_).trans (le_max_right _ _)
      exact Real.rpow_le_rpow (abs_nonneg _) ht_le (by norm_num)
    have ht_split : |t₁ - t₂| ≤ Dt₁ ^ (1 / 2 : ℝ) * |t₁ - t₂| ^ (1 / 2 : ℝ) := by
      calc
        |t₁ - t₂| = |t₁ - t₂| ^ (1 / 2 : ℝ) * |t₁ - t₂| ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_add' (abs_nonneg _) (by norm_num)]; norm_num
        _ ≤ Dt₁ ^ (1 / 2 : ℝ) * |t₁ - t₂| ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow (abs_nonneg _) ht_le (by norm_num))
            (Real.rpow_nonneg (abs_nonneg _) _)
    have hDt_ge1 : 1 ≤ Dt₁ ^ (1 / 2 : ℝ) := by
      calc
        (1 : ℝ) = (1 : ℝ) ^ (1 / 2 : ℝ) := by norm_num
        _ ≤ Dt₁ ^ (1 / 2 : ℝ) := Real.rpow_le_rpow zero_le_one hDt₁ (by norm_num)
    have hp_norm : ‖(x₁, t₁) - (x₂, t₂)‖ ≤ Dt₁ ^ (1 / 2 : ℝ) * d := by
      calc
        ‖(x₁, t₁) - (x₂, t₂)‖ = max ‖x₁ - x₂‖ |t₁ - t₂| := rfl
        _ ≤ ‖x₁ - x₂‖ + |t₁ - t₂| :=
          max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
        _ ≤ Dt₁ ^ (1 / 2 : ℝ) * ‖x₁ - x₂‖ + Dt₁ ^ (1 / 2 : ℝ) * |t₁ - t₂| ^ (1 / 2 : ℝ) :=
          add_le_add (le_mul_of_one_le_left (norm_nonneg _) hDt_ge1) ht_split
        _ = Dt₁ ^ (1 / 2 : ℝ) * d := (mul_add _ _ _).symm
    have hd_rpow := self_le_rpow_of_le (γ := 2 * α) hd0 hdA hA1 (by linarith) (by linarith)
    calc
      ‖u (x₁, t₁) - u (x₂, t₂)‖ ≤ M₁ * ‖(x₁, t₁) - (x₂, t₂)‖ :=
        hmvt1 (x₁, t₁) ⟨hx₁, ht₁⟩ (x₂, t₂) ⟨hx₂, ht₂⟩
      _ ≤ M₁ * (Dt₁ ^ (1 / 2 : ℝ) * d) := mul_le_mul_of_nonneg_left hp_norm hM₁0
      _ ≤ M₁ * (Dt₁ ^ (1 / 2 : ℝ) * (A ^ (1 - 2 * α) * d ^ (2 * α))) := by
        refine mul_le_mul_of_nonneg_left ?_ hM₁0
        exact mul_le_mul_of_nonneg_left hd_rpow (by positivity)
      _ = K * d ^ (2 * α) := by ring
  · push Not at hhalf
    rw [isParabolicHolderOn_iff_of_gt_half_le_one hhalf hα1]
    have hdiff2 : ∀ p ∈ S ×ˢ T, DifferentiableAt ℝ (fderiv ℝ u) p := fun p hp ↦ by
      have hc : ContDiffAt ℝ 1 (fderiv ℝ u) p :=
        (hu.contDiffAt (hW_open.mem_nhds (hSTW hp))).fderiv_right (m := (1 : ℕ)) (by simp)
      exact hc.differentiableAt one_ne_zero
    have hbound2 : ∀ p ∈ S ×ˢ T, ‖fderiv ℝ (fderiv ℝ u) p‖ ≤ M₁ := fun p hp ↦ by
      rw [norm_fderiv_fderiv_eq_iteratedFDeriv_two]
      exact (hM 2 le_rfl p hp).trans (le_max_right 0 M)
    have hmvt2 : ∀ p₁ ∈ S ×ˢ T, ∀ p₂ ∈ S ×ˢ T,
        ‖fderiv ℝ u p₁ - fderiv ℝ u p₂‖ ≤ M₁ * ‖p₁ - p₂‖ :=
      fun p₁ hp₁ p₂ hp₂ ↦
        Convex.norm_image_sub_le_of_norm_fderiv_le hdiff2 hbound2 hST_conv hp₂ hp₁
    have hfdx_sub : ∀ p₁ ∈ S ×ˢ T, ∀ p₂ ∈ S ×ˢ T,
        ‖fderiv ℝ (fun y ↦ u (y, p₁.2)) p₁.1 - fderiv ℝ (fun y ↦ u (y, p₂.2)) p₂.1‖ ≤
          M₁ * ‖p₁ - p₂‖ := by
      intro p₁ hp₁ p₂ hp₂
      rw [fderiv_slice_fst_eq (hdiff1 p₁ hp₁), fderiv_slice_fst_eq (hdiff1 p₂ hp₂),
        ← ContinuousLinearMap.sub_comp]
      calc
        ‖(fderiv ℝ u p₁ - fderiv ℝ u p₂).comp (ContinuousLinearMap.inl ℝ E ℝ)‖
            ≤ ‖fderiv ℝ u p₁ - fderiv ℝ u p₂‖ * ‖ContinuousLinearMap.inl ℝ E ℝ‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖fderiv ℝ u p₁ - fderiv ℝ u p₂‖ * 1 :=
          mul_le_mul_of_nonneg_left (norm_inl_le_one E) (norm_nonneg _)
        _ ≤ M₁ * ‖p₁ - p₂‖ := by simpa using hmvt2 p₁ hp₁ p₂ hp₂
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x hx t ht
      exact (hdiff1 (x, t) ⟨hx, ht⟩).comp x
        (differentiableAt_fun_id.prodMk (differentiableAt_const t))
    · refine ⟨M₁ * Dt₁ ^ (1 - α), by positivity, fun x hx t₁ ht₁ t₂ ht₂ ↦ ?_⟩
      have ht_le : |t₁ - t₂| ≤ Dt₁ := (hDt t₁ ht₁ t₂ ht₂).trans (le_max_right 1 Dt)
      have hrp := self_le_rpow_of_le (abs_nonneg _) ht_le hDt₁ hα0 hα1
      calc
        ‖u (x, t₁) - u (x, t₂)‖ ≤ M₁ * ‖(x, t₁) - (x, t₂)‖ :=
          hmvt1 (x, t₁) ⟨hx, ht₁⟩ (x, t₂) ⟨hx, ht₂⟩
        _ = M₁ * |t₁ - t₂| := by simp [Prod.norm_def]
        _ ≤ M₁ * (Dt₁ ^ (1 - α) * |t₁ - t₂| ^ α) := mul_le_mul_of_nonneg_left hrp hM₁0
        _ = M₁ * Dt₁ ^ (1 - α) * |t₁ - t₂| ^ α := by ring
    · refine ⟨M₁ * D₁ ^ (1 - (2 * α - 1)), by positivity, fun t ht x₁ hx₁ x₂ hx₂ ↦ ?_⟩
      have hx_le : ‖x₁ - x₂‖ ≤ D₁ := (hD x₁ hx₁ x₂ hx₂).trans (le_max_right 1 D)
      have hrp := self_le_rpow_of_le (γ := 2 * α - 1) (norm_nonneg _) hx_le hD₁
        (by linarith) (by linarith)
      calc
        ‖fderiv ℝ (fun y ↦ u (y, t)) x₁ - fderiv ℝ (fun y ↦ u (y, t)) x₂‖
            ≤ M₁ * ‖(x₁, t) - (x₂, t)‖ := hfdx_sub (x₁, t) ⟨hx₁, ht⟩ (x₂, t) ⟨hx₂, ht⟩
        _ = M₁ * ‖x₁ - x₂‖ := by simp [Prod.norm_def]
        _ ≤ M₁ * (D₁ ^ (1 - (2 * α - 1)) * ‖x₁ - x₂‖ ^ (2 * α - 1)) :=
          mul_le_mul_of_nonneg_left hrp hM₁0
        _ = M₁ * D₁ ^ (1 - (2 * α - 1)) * ‖x₁ - x₂‖ ^ (2 * α - 1) := by ring
    · refine ⟨M₁ * Dt₁ ^ (1 - (α - 1 / 2)), by positivity, fun x hx t₁ ht₁ t₂ ht₂ ↦ ?_⟩
      have ht_le : |t₁ - t₂| ≤ Dt₁ := (hDt t₁ ht₁ t₂ ht₂).trans (le_max_right 1 Dt)
      have hrp := self_le_rpow_of_le (γ := α - 1 / 2) (abs_nonneg _) ht_le hDt₁
        (by linarith) (by linarith)
      calc
        ‖fderiv ℝ (fun y ↦ u (y, t₁)) x - fderiv ℝ (fun y ↦ u (y, t₂)) x‖
            ≤ M₁ * ‖(x, t₁) - (x, t₂)‖ := hfdx_sub (x, t₁) ⟨hx, ht₁⟩ (x, t₂) ⟨hx, ht₂⟩
        _ = M₁ * |t₁ - t₂| := by simp [Prod.norm_def]
        _ ≤ M₁ * (Dt₁ ^ (1 - (α - 1 / 2)) * |t₁ - t₂| ^ (α - 1 / 2)) :=
          mul_le_mul_of_nonneg_left hrp hM₁0
        _ = M₁ * Dt₁ ^ (1 - (α - 1 / 2)) * |t₁ - t₂| ^ (α - 1 / 2) := by ring

private lemma of_contDiffOn_aux {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {T : Set ℝ} {W : Set (E × ℝ)} {D Dt : ℝ}
    (hS_open : IsOpen S) (hS_conv : Convex ℝ S) (hT_conv : Convex ℝ T)
    (hW_open : IsOpen W) (hSTW : S ×ˢ T ⊆ W)
    (hD : ∀ x₁ ∈ S, ∀ x₂ ∈ S, ‖x₁ - x₂‖ ≤ D)
    (hDt : ∀ t₁ ∈ T, ∀ t₂ ∈ T, |t₁ - t₂| ≤ Dt) :
    ∀ (k : ℕ) {G : Type (max u v)} [NormedAddCommGroup G] [NormedSpace ℝ G]
      {α M : ℝ} {u : E × ℝ → G},
      0 < α → α ≤ k + 1 →
      ContDiffOn ℝ (⊤ : ℕ∞) u W →
      (∀ m ≤ 2 * (k + 1), ∀ p ∈ S ×ˢ T, ‖iteratedFDeriv ℝ m u p‖ ≤ M) →
      IsParabolicHolderOn α S T u
  | 0, G, _, _, α, M, u, hα0, hα1, hu, hM =>
    of_contDiffOn_zero hα0 (by simpa using hα1) hS_conv hT_conv hW_open hSTW hu hD hDt
      (fun m hm p hp ↦ hM m (by simpa using hm) p hp)
  | k + 1, G, _, _, α, M, u, hα0, hα, hu, hM => by
    by_cases hα1 : α ≤ 1
    · exact of_contDiffOn_aux hS_open hS_conv hT_conv hW_open hSTW hD hDt 0
        hα0 (by simpa using hα1) hu (fun m hm p hp ↦ hM m (by omega) p hp)
    · push Not at hα1
      rw [isParabolicHolderOn_iff_of_gt_one hα1]
      let evalDt : ((E × ℝ) [×1]→L[ℝ] G) →L[ℝ] G :=
        ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 ↦ E × ℝ) G (fun _ ↦ ((0 : E), (1 : ℝ)))
      have hevalDt_norm : ‖evalDt‖ ≤ 1 := by
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun Φ ↦ ?_
        have hle := Φ.le_opNorm (fun _ : Fin 1 ↦ ((0 : E), (1 : ℝ)))
        simpa [evalDt, Prod.norm_def] using hle
      let compInl2 : ((E × ℝ) [×2]→L[ℝ] G) →L[ℝ] (E [×2]→L[ℝ] G) :=
        ContinuousMultilinearMap.compContinuousLinearMapL (F := G)
          (fun _ : Fin 2 ↦ ContinuousLinearMap.inl ℝ E ℝ)
      have hcompInl2_norm : ‖compInl2‖ ≤ 1 := by
        have h1 := ContinuousMultilinearMap.norm_compContinuousLinearMapL_le (G := G)
          (fun _ : Fin 2 ↦ ContinuousLinearMap.inl ℝ E ℝ)
        calc
          ‖compInl2‖ ≤ ∏ _ : Fin 2, ‖ContinuousLinearMap.inl ℝ E ℝ‖ := h1
          _ = ‖ContinuousLinearMap.inl ℝ E ℝ‖ * ‖ContinuousLinearMap.inl ℝ E ℝ‖ :=
            Fin.prod_univ_two _
          _ ≤ 1 * 1 := mul_le_mul (norm_inl_le_one E) (norm_inl_le_one E) (norm_nonneg _)
            zero_le_one
          _ = 1 := mul_one 1
      let ut : E × ℝ → G := evalDt ∘ iteratedFDeriv ℝ 1 u
      let uxx : E × ℝ → E [×2]→L[ℝ] G := compInl2 ∘ iteratedFDeriv ℝ 2 u
      have hiter_cd : ∀ i : ℕ, ContDiffOn ℝ (⊤ : ℕ∞) (iteratedFDeriv ℝ i u) W := fun i p hp ↦
        ((hu.contDiffAt (hW_open.mem_nhds hp)).iteratedFDeriv_right
          (m := (⊤ : ℕ∞)) (i := i) (by simp)).contDiffWithinAt
      have hut_cd : ContDiffOn ℝ (⊤ : ℕ∞) ut W := evalDt.contDiff.comp_contDiffOn (hiter_cd 1)
      have huxx_cd : ContDiffOn ℝ (⊤ : ℕ∞) uxx W :=
        compInl2.contDiff.comp_contDiffOn (hiter_cd 2)
      refine ⟨ut, ?_, ?_, ?_, ?_, ?_⟩
      · intro x hx t ht
        have hpW : (x, t) ∈ W := hSTW ⟨hx, ht⟩
        have hdu : HasFDerivAt u (fderiv ℝ u (x, t)) (x, t) :=
          ((hu.contDiffAt (hW_open.mem_nhds hpW)).differentiableAt (by simp)).hasFDerivAt
        have hdt : HasDerivAt (fun τ : ℝ ↦ ((x : E), τ)) ((0 : E), (1 : ℝ)) t :=
          (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
        have hcomp : HasDerivAt (fun τ : ℝ ↦ u (x, τ)) (fderiv ℝ u (x, t) (0, 1)) t :=
          hdu.comp_hasDerivAt t hdt
        have hut_val : ut (x, t) = fderiv ℝ u (x, t) (0, 1) := by
          simp [ut, evalDt, ContinuousMultilinearMap.apply_apply, iteratedFDeriv_one_apply]
        rw [hut_val]
        exact hcomp.hasDerivWithinAt
      · intro t ht x hx
        have hpW : (x, t) ∈ W := hSTW ⟨hx, ht⟩
        have hcu : ContDiffAt ℝ 2 u (x, t) :=
          (hu.contDiffAt (hW_open.mem_nhds hpW)).of_le (by simp)
        have hinl : ContDiffAt ℝ 2 (fun y : E ↦ (y, t)) x :=
          contDiffAt_id.prodMk contDiffAt_const
        exact (hcu.comp x hinl).contDiffWithinAt
      · intro x hx t ht
        have hpW : (x, t) ∈ W := hSTW ⟨hx, ht⟩
        have hcu : ContDiffAt ℝ 2 u (x, t) :=
          (hu.contDiffAt (hW_open.mem_nhds hpW)).of_le (by simp)
        have hslice : ContDiffAt ℝ 2 (fun y : E ↦ u (y, t)) x :=
          hcu.comp x (contDiffAt_id.prodMk contDiffAt_const)
        refine ⟨hslice.differentiableAt (by norm_num), ?_⟩
        exact (hslice.fderiv_right (m := (1 : ℕ)) le_rfl).differentiableAt one_ne_zero
      · refine of_contDiffOn_aux hS_open hS_conv hT_conv hW_open hSTW hD hDt k (M := M)
          (sub_pos.mpr hα1) (by push_cast at hα ⊢; linarith) hut_cd ?_
        intro m hm p hp
        have hpW : p ∈ W := hSTW hp
        have hc1 : ContDiffAt ℝ (⊤ : ℕ∞) (iteratedFDeriv ℝ 1 u) p :=
          (hu.contDiffAt (hW_open.mem_nhds hpW)).iteratedFDeriv_right
            (m := (⊤ : ℕ∞)) (i := 1) (by simp)
        have hcomp := evalDt.iteratedFDeriv_comp_left hc1 (i := m) (by simp)
        calc
          ‖iteratedFDeriv ℝ m ut p‖
              = ‖evalDt.compContinuousMultilinearMap
                  (iteratedFDeriv ℝ m (iteratedFDeriv ℝ 1 u) p)‖ := by rw [← hcomp]
          _ ≤ ‖evalDt‖ * ‖iteratedFDeriv ℝ m (iteratedFDeriv ℝ 1 u) p‖ :=
            evalDt.norm_compContinuousMultilinearMap_le _
          _ ≤ 1 * ‖iteratedFDeriv ℝ m (iteratedFDeriv ℝ 1 u) p‖ :=
            mul_le_mul_of_nonneg_right hevalDt_norm (norm_nonneg _)
          _ = ‖iteratedFDeriv ℝ (m + 1) u p‖ := by
            rw [one_mul, TauCeti.norm_iteratedFDeriv_iteratedFDeriv]
          _ ≤ M := hM (m + 1) (by omega) p hp
      · have huxx_hol : IsParabolicHolderOn (α - 1) S T uxx := by
          refine of_contDiffOn_aux hS_open hS_conv hT_conv hW_open hSTW hD hDt k (M := M)
            (sub_pos.mpr hα1) (by push_cast at hα ⊢; linarith) huxx_cd ?_
          intro m hm p hp
          have hpW : p ∈ W := hSTW hp
          have hc2 : ContDiffAt ℝ (⊤ : ℕ∞) (iteratedFDeriv ℝ 2 u) p :=
            (hu.contDiffAt (hW_open.mem_nhds hpW)).iteratedFDeriv_right
              (m := (⊤ : ℕ∞)) (i := 2) (by simp)
          have hcomp := compInl2.iteratedFDeriv_comp_left hc2 (i := m) (by simp)
          calc
            ‖iteratedFDeriv ℝ m uxx p‖
                = ‖compInl2.compContinuousMultilinearMap
                    (iteratedFDeriv ℝ m (iteratedFDeriv ℝ 2 u) p)‖ := by rw [← hcomp]
            _ ≤ ‖compInl2‖ * ‖iteratedFDeriv ℝ m (iteratedFDeriv ℝ 2 u) p‖ :=
              compInl2.norm_compContinuousMultilinearMap_le _
            _ ≤ 1 * ‖iteratedFDeriv ℝ m (iteratedFDeriv ℝ 2 u) p‖ :=
              mul_le_mul_of_nonneg_right hcompInl2_norm (norm_nonneg _)
            _ = ‖iteratedFDeriv ℝ (m + 2) u p‖ := by
              rw [one_mul, TauCeti.norm_iteratedFDeriv_iteratedFDeriv]
            _ ≤ M := hM (m + 2) (by omega) p hp
        refine huxx_hol.congr hS_open fun p hp ↦ ?_
        exact (iteratedFDeriv_slice_fst_eq_of_isOpen hW_open hu (hSTW hp) 2).symm

/-- A function that is `C^∞` on an open neighborhood `W` of a bounded product `S ×ˢ T` (with `S`
open and convex and `T` convex) and has bounded iterated Fréchet derivatives up to order
`2 * (⌈α⌉₊ + 1)` on `S ×ˢ T` satisfies `IsParabolicHolderOn α S T`. -/
theorem IsParabolicHolderOn.of_contDiff_of_norm_iteratedFDeriv_le
    {E : Type u} {F : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α : ℝ} {S : Set E} {T : Set ℝ} {W : Set (E × ℝ)} {u : E × ℝ → F} {D Dt M : ℝ}
    (hα : 0 < α) (hS_open : IsOpen S) (hS_conv : Convex ℝ S) (hT_conv : Convex ℝ T)
    (hW_open : IsOpen W) (hSTW : S ×ˢ T ⊆ W) (hu : ContDiffOn ℝ (⊤ : ℕ∞) u W)
    (hD : ∀ x₁ ∈ S, ∀ x₂ ∈ S, ‖x₁ - x₂‖ ≤ D)
    (hDt : ∀ t₁ ∈ T, ∀ t₂ ∈ T, |t₁ - t₂| ≤ Dt)
    (hM : ∀ m ≤ 2 * (⌈α⌉₊ + 1), ∀ p ∈ S ×ˢ T, ‖iteratedFDeriv ℝ m u p‖ ≤ M) :
    IsParabolicHolderOn α S T u := by
  let L := (LinearIsometryEquiv.ulift.{0, v, u} ℝ F).symm
  rw [← isParabolicHolderOn_comp_linearIsometryEquiv_iff L]
  refine of_contDiffOn_aux hS_open hS_conv hT_conv hW_open hSTW hD hDt ⌈α⌉₊ (M := M) hα
    (by linarith [Nat.le_ceil α]) (L.contDiff.comp_contDiffOn hu) ?_
  intro m hm p hp
  change ‖iteratedFDeriv ℝ m (L ∘ u) p‖ ≤ M
  rw [L.norm_iteratedFDeriv_comp_left u p m]
  exact hM m hm p hp

section SmoothPublic

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Any globally `C^∞` function whose iterated Fréchet derivatives up to order `2 * (⌈α⌉₊ + 2)`
are bounded on `Metric.ball x₀ r ×ˢ Set.Icc a b` belongs to `IsParabolicHolderOn` of order
`α > 0` on that cylinder. -/
theorem IsParabolicHolderOn.of_contDiff_ball_Icc {α : ℝ} {x₀ : E} {r a b : ℝ}
    {u : E × ℝ → F} (hα : 0 < α) (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hM : ∃ M ≥ 0, ∀ m ≤ 2 * (⌈α⌉₊ + 2), ∀ p ∈ Metric.ball x₀ r ×ˢ Icc a b,
      ‖iteratedFDeriv ℝ m u p‖ ≤ M) :
    IsParabolicHolderOn α (Metric.ball x₀ r) (Icc a b) u := by
  obtain ⟨M, _, hMb⟩ := hM
  refine IsParabolicHolderOn.of_contDiff_of_norm_iteratedFDeriv_le hα Metric.isOpen_ball
    (convex_ball x₀ r) (convex_Icc a b) isOpen_univ (subset_univ _) hu.contDiffOn
    (D := 2 * max 0 r) (Dt := max 0 (b - a)) (M := M) ?_ ?_
    (fun m hm p hp ↦ hMb m (by omega) p hp)
  · intro x₁ hx₁ x₂ hx₂
    rw [Metric.mem_ball, dist_eq_norm] at hx₁ hx₂
    have hr0 : 0 ≤ r := le_of_lt ((norm_nonneg _).trans_lt hx₁)
    calc
      ‖x₁ - x₂‖ = ‖(x₁ - x₀) - (x₂ - x₀)‖ := by abel_nf
      _ ≤ ‖x₁ - x₀‖ + ‖x₂ - x₀‖ := norm_sub_le _ _
      _ ≤ r + r := add_le_add hx₁.le hx₂.le
      _ = 2 * max 0 r := by rw [max_eq_right hr0]; ring
  · intro t₁ ht₁ t₂ ht₂
    have hab : 0 ≤ b - a := by linarith [ht₁.1, ht₁.2]
    rw [max_eq_right hab]
    cases abs_cases (t₁ - t₂) <;> linarith [ht₁.1, ht₁.2, ht₂.1, ht₂.2]

private lemma continuous_finset_range_sum {X : Type*} [TopologicalSpace X] (f : ℕ → X → ℝ) :
    ∀ n : ℕ, (∀ m < n, Continuous (f m)) →
      Continuous (fun x ↦ ∑ m ∈ Finset.range n, f m x)
  | 0, _ => by simpa using continuous_const
  | n + 1, hf => by
    simp only [Finset.sum_range_succ]
    exact (continuous_finset_range_sum f n fun m hm ↦ hf m (Nat.lt_succ_of_lt hm)).add
      (hf n (Nat.lt_succ_self n))

private lemma continuousAt_finset_range_sum {X : Type*} [TopologicalSpace X] (f : ℕ → X → ℝ)
    (x₀ : X) :
    ∀ n : ℕ, (∀ m < n, ContinuousAt (f m) x₀) →
      ContinuousAt (fun x ↦ ∑ m ∈ Finset.range n, f m x) x₀
  | 0, _ => by simpa using continuousAt_const
  | n + 1, hf => by
    have heq : (fun x ↦ ∑ m ∈ Finset.range (n + 1), f m x) =
        fun x ↦ (∑ m ∈ Finset.range n, f m x) + f n x := by
      funext x; exact Finset.sum_range_succ (fun m ↦ f m x) n
    rw [heq]
    exact (continuousAt_finset_range_sum f x₀ n fun m hm ↦ hf m (Nat.lt_succ_of_lt hm)).add
      (hf n (Nat.lt_succ_self n))

/-- Over a finite-dimensional normed space `E`, every globally `C^∞` function belongs to
`IsParabolicHolderOn` of every positive order `α > 0` on any bounded parabolic cylinder
`Metric.ball x₀ r ×ˢ Set.Icc a b`. -/
theorem IsParabolicHolderOn.of_contDiff_ball_Icc_of_finiteDimensional [FiniteDimensional ℝ E]
    {α : ℝ} {x₀ : E} {r a b : ℝ} {u : E × ℝ → F}
    (hα : 0 < α) (hu : ContDiff ℝ (⊤ : ℕ∞) u) :
    IsParabolicHolderOn α (Metric.ball x₀ r) (Icc a b) u := by
  let N := 2 * (⌈α⌉₊ + 2)
  let K : Set (E × ℝ) := Metric.closedBall x₀ r ×ˢ Icc a b
  let Φ : E × ℝ → ℝ := fun p ↦ ∑ m ∈ Finset.range (N + 1), ‖iteratedFDeriv ℝ m u p‖
  have hΦ_nonneg : ∀ p, 0 ≤ Φ p := fun p ↦
    Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hΦ_cont : Continuous Φ :=
    continuous_finset_range_sum (fun m p ↦ ‖iteratedFDeriv ℝ m u p‖) (N + 1) fun m _ ↦
      (hu.iteratedFDeriv_right (m := (0 : ℕ∞)) (i := m) (by simp)).continuous.norm
  have hsub : Metric.ball x₀ r ×ˢ Icc a b ⊆ K :=
    prod_mono Metric.ball_subset_closedBall Subset.rfl
  refine IsParabolicHolderOn.of_contDiff_ball_Icc hα hu ?_
  rcases K.eq_empty_or_nonempty with hK_empty | hK_ne
  · refine ⟨0, le_rfl, fun m _ p hp ↦ ?_⟩
    exfalso
    exact absurd (hsub hp) (by simp [hK_empty])
  · have hK_comp : IsCompact K := (isCompact_closedBall x₀ r).prod isCompact_Icc
    obtain ⟨p₀, _, hp₀⟩ := hK_comp.exists_isMaxOn hK_ne hΦ_cont.continuousOn
    refine ⟨Φ p₀, hΦ_nonneg p₀, fun m hm p hp ↦ ?_⟩
    have hm_mem : m ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hm)
    calc
      ‖iteratedFDeriv ℝ m u p‖ ≤ Φ p :=
        Finset.single_le_sum (f := fun k ↦ ‖iteratedFDeriv ℝ k u p‖)
          (fun _ _ ↦ norm_nonneg _) hm_mem
      _ ≤ Φ p₀ := hp₀ (hsub hp)

/-- Any function that is `C^∞` on an open set `U ⊆ E × ℝ` belongs to `IsLocalParabolicHolder α U`
for every `α > 0`, without requiring finite-dimensionality of `E`. -/
theorem IsLocalParabolicHolder.of_contDiff_isOpen {α : ℝ} {U : Set (E × ℝ)} {u : E × ℝ → F}
    (hα : 0 < α) (hU : IsOpen U) (hu : ContDiffOn ℝ (⊤ : ℕ∞) u U) :
    IsLocalParabolicHolder α U u := by
  rw [isLocalParabolicHolder_iff]
  refine ⟨hα, fun p hp ↦ ?_⟩
  let N := 2 * (⌈α⌉₊ + 1)
  let Φ : E × ℝ → ℝ := fun q ↦ ∑ m ∈ Finset.range (N + 1), ‖iteratedFDeriv ℝ m u q‖
  have hΦ_at : ContinuousAt Φ p :=
    continuousAt_finset_range_sum (fun m q ↦ ‖iteratedFDeriv ℝ m u q‖) p (N + 1) fun m _ ↦
      ((hu.contDiffAt (hU.mem_nhds hp)).continuousAt_iteratedFDeriv (by simp)).norm
  have hmem : U ∩ {q | Φ q < Φ p + 1} ∈ nhds p :=
    Filter.inter_mem (hU.mem_nhds hp) (hΦ_at.eventually (gt_mem_nhds (by linarith)))
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hmem
  obtain ⟨s₁, hs₁, s₂, hs₂, hprod⟩ := hmem
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hs₁
  obtain ⟨δ, hδ, htball⟩ := Metric.mem_nhds_iff.mp hs₂
  let W := Metric.ball p.1 r ×ˢ Ioo (p.2 - δ) (p.2 + δ)
  have hW_sub : W ⊆ U ∩ {q | Φ q < Φ p + 1} := by
    refine (prod_mono hball ?_).trans hprod
    intro t ht
    apply htball
    rw [Metric.mem_ball, Real.dist_eq]
    cases abs_cases (t - p.2) <;> linarith [ht.1, ht.2]
  have hQW : Metric.ball p.1 r ×ˢ Icc (p.2 - δ / 2) (p.2 + δ / 2) ⊆ W :=
    prod_mono Subset.rfl (fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  refine ⟨r, hr, p.2 - δ / 2, by linarith, p.2 + δ / 2, by linarith,
    hQW.trans (hW_sub.trans inter_subset_left), ?_, ?_⟩
  · refine nhdsWithin_le_nhds ?_
    rw [nhds_prod_eq]
    exact Filter.prod_mem_prod (Metric.ball_mem_nhds p.1 hr)
      (Icc_mem_nhds (by linarith) (by linarith))
  · refine IsParabolicHolderOn.of_contDiff_of_norm_iteratedFDeriv_le hα Metric.isOpen_ball
      (convex_ball p.1 r) (convex_Icc _ _) (Metric.isOpen_ball.prod isOpen_Ioo) hQW
      (hu.mono (hW_sub.trans inter_subset_left)) (D := 2 * r) (Dt := δ) (M := Φ p + 1)
      ?_ ?_ ?_
    · intro x₁ hx₁ x₂ hx₂
      rw [Metric.mem_ball, dist_eq_norm] at hx₁ hx₂
      calc
        ‖x₁ - x₂‖ = ‖(x₁ - p.1) - (x₂ - p.1)‖ := by abel_nf
        _ ≤ ‖x₁ - p.1‖ + ‖x₂ - p.1‖ := norm_sub_le _ _
        _ ≤ r + r := add_le_add hx₁.le hx₂.le
        _ = 2 * r := by ring
    · intro t₁ ht₁ t₂ ht₂
      cases abs_cases (t₁ - t₂) <;> linarith [ht₁.1, ht₁.2, ht₂.1, ht₂.2]
    · intro m hm q hq
      have hqΦ : Φ q < Φ p + 1 := (hW_sub (hQW hq)).2
      have hm_mem : m ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hm)
      exact (Finset.single_le_sum (f := fun k ↦ ‖iteratedFDeriv ℝ k u q‖)
        (fun _ _ ↦ norm_nonneg _) hm_mem).trans hqΦ.le

/-- Every globally `C^∞` function belongs to `IsLocalParabolicHolder α Set.univ` for every
`α > 0`. -/
theorem IsLocalParabolicHolder.of_contDiff {α : ℝ} {u : E × ℝ → F}
    (hα : 0 < α) (hu : ContDiff ℝ (⊤ : ℕ∞) u) :
    IsLocalParabolicHolder α univ u :=
  IsLocalParabolicHolder.of_contDiff_isOpen hα isOpen_univ hu.contDiffOn

/-- Every globally `C^∞` function belongs to `IsLocalParabolicHolder α (Ω ×ˢ Set.Ioc t₁ t₂)` on
any half-open space-time cylinder with `Ω ⊆ E` open (including at the terminal time slice
`t = t₂`). -/
theorem IsLocalParabolicHolder.of_contDiff_cylinder_Ioc {α : ℝ} {Ω : Set E} {t₁ t₂ : ℝ}
    {u : E × ℝ → F} (hα : 0 < α) (hΩ : IsOpen Ω) (hu : ContDiff ℝ (⊤ : ℕ∞) u) :
    IsLocalParabolicHolder α (Ω ×ˢ Ioc t₁ t₂) u := by
  have huniv := IsLocalParabolicHolder.of_contDiff hα hu
  rw [isLocalParabolicHolder_iff] at huniv ⊢
  refine ⟨hα, fun p ⟨hxΩ, ht_gt, ht_le⟩ ↦ ?_⟩
  obtain ⟨r₁, hr₁, a₀, ha₀, b₀, hb₀, -, hnhds₀, hQ₀⟩ := huniv.2 p (mem_univ p)
  obtain ⟨r₂, hr₂, hballΩ⟩ := Metric.isOpen_iff.mp hΩ p.1 hxΩ
  have hIcc_nhds : Icc a₀ b₀ ∈ nhds p.2 := by
    have hprod_nhds : Metric.ball p.1 r₁ ×ˢ Icc a₀ b₀ ∈ nhds p := by
      simpa [nhdsWithin_univ] using hnhds₀
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hprod_nhds
    obtain ⟨s₁, hs₁, s₂, hs₂, hsub⟩ := hprod_nhds
    refine Filter.mem_of_superset hs₂ fun t ht ↦ ?_
    exact (@hsub (p.1, t) ⟨mem_of_mem_nhds hs₁, ht⟩).2
  let r := min r₁ r₂
  have hr : 0 < r := lt_min hr₁ hr₂
  let a := max a₀ ((t₁ + p.2) / 2)
  have ha_lt : a < p.2 := max_lt ha₀ (by linarith)
  have ht₁_lt_a : t₁ < a := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  rcases eq_or_lt_of_le ht_le with rfl | ht_lt
  · refine ⟨r, hr, a, ha_lt, p.2, le_rfl, ?_, ?_, ?_⟩
    · refine prod_mono ((Metric.ball_subset_ball (min_le_right _ _)).trans hballΩ) ?_
      intro τ hτ
      exact ⟨ht₁_lt_a.trans_le hτ.1, hτ.2⟩
    · have hO : Metric.ball p.1 r ×ˢ Ioi a ∈ nhds p := by
        rw [nhds_prod_eq]
        exact Filter.prod_mem_prod (Metric.ball_mem_nhds p.1 hr) (Ioi_mem_nhds ha_lt)
      refine Filter.mem_of_superset
        (Filter.inter_mem eventually_mem_nhdsWithin (nhdsWithin_le_nhds hO)) ?_
      rintro ⟨y, τ⟩ ⟨⟨_, _, hτ_le⟩, ⟨hyr, hτ_gt⟩⟩
      exact ⟨hyr, hτ_gt.le, hτ_le⟩
    · exact hQ₀.mono (Metric.ball_subset_ball (min_le_left _ _))
        (Icc_subset_Icc (le_max_left _ _) hb₀)
  · obtain ⟨ε, hε, hε_sub⟩ := Metric.mem_nhds_iff.mp hIcc_nhds
    have hp_lt_b₀ : p.2 < b₀ := by
      have hmid : p.2 + ε / 2 ∈ Metric.ball p.2 ε := by
        rw [Metric.mem_ball, Real.dist_eq]
        have : |(p.2 + ε / 2) - p.2| = ε / 2 := by
          rw [add_sub_cancel_left, abs_of_pos (by positivity)]
        linarith
      exact (by linarith : p.2 < p.2 + ε / 2).trans_le (hε_sub hmid).2
    let b := min b₀ t₂
    have hp_lt_b : p.2 < b := lt_min hp_lt_b₀ ht_lt
    refine ⟨r, hr, a, ha_lt, b, hp_lt_b.le, ?_, ?_, ?_⟩
    · refine prod_mono ((Metric.ball_subset_ball (min_le_right _ _)).trans hballΩ) ?_
      intro τ hτ
      exact ⟨ht₁_lt_a.trans_le hτ.1, hτ.2.trans (min_le_right _ _)⟩
    · refine nhdsWithin_le_nhds ?_
      rw [nhds_prod_eq]
      exact Filter.prod_mem_prod (Metric.ball_mem_nhds p.1 hr) (Icc_mem_nhds ha_lt hp_lt_b)
    · exact hQ₀.mono (Metric.ball_subset_ball (min_le_left _ _))
        (Icc_subset_Icc (le_max_left _ _) (min_le_left _ _))

end SmoothPublic

end SmoothInclusions

/-! ### Uniform Backward-Cylinder Difference Bounds -/

section BackwardCylinderBounds

private lemma exists_norm_le_of_continuousOn_ball_Icc {E G : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup G] {x₀ : E} {R a b t₀ : ℝ} {v : E × ℝ → G}
    (hR : 0 < R) (ha : a < t₀) (hb : t₀ ≤ b)
    (hv : ContinuousOn v (Metric.ball x₀ R ×ˢ Icc a b)) :
    ∃ r₀ > 0, ∃ M ≥ 0,
      r₀ ≤ R ∧ a ≤ t₀ - r₀ ^ 2 ∧
      ∀ y ∈ Metric.ball x₀ r₀, ∀ τ ∈ Icc (t₀ - r₀ ^ 2) t₀, ‖v (y, τ)‖ ≤ M := by
  have hp : (x₀, t₀) ∈ Metric.ball x₀ R ×ˢ Icc a b := ⟨Metric.mem_ball_self hR, ha.le, hb⟩
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhdsWithin_iff.mp
    (hv (x₀, t₀) hp (Metric.ball_mem_nhds (v (x₀, t₀)) zero_lt_one))
  let η := min (t₀ - a) (δ / 2)
  have hη : 0 < η := lt_min (sub_pos.mpr ha) (by linarith)
  let r₀ := min (min R (δ / 2)) (Real.sqrt η)
  have hr₀ : 0 < r₀ := lt_min (lt_min hR (by linarith)) (Real.sqrt_pos.mpr hη)
  have hr₀_R : r₀ ≤ R := (min_le_left _ _).trans (min_le_left _ _)
  have hr₀_δ : r₀ < δ := ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (by linarith)
  have hr₀_sq : r₀ ^ 2 ≤ η := by
    calc
      r₀ ^ 2 ≤ (Real.sqrt η) ^ 2 :=
        pow_le_pow_left₀ hr₀.le (min_le_right _ _) 2
      _ = η := Real.sq_sqrt hη.le
  refine ⟨r₀, hr₀, ‖v (x₀, t₀)‖ + 1, by positivity, hr₀_R,
    by linarith [hr₀_sq.trans (min_le_left _ _)], fun y hy τ hτ ↦ ?_⟩
  have hyR : y ∈ Metric.ball x₀ R := Metric.ball_subset_ball hr₀_R hy
  have hτ_ab : τ ∈ Icc a b :=
    ⟨by linarith [hr₀_sq.trans (min_le_left _ _), hτ.1], hτ.2.trans hb⟩
  have hdist : (y, τ) ∈ Metric.ball (x₀, t₀) δ := by
    rw [Metric.mem_ball, Prod.dist_eq]
    refine max_lt ((Metric.mem_ball.mp hy).trans hr₀_δ) ?_
    rw [Real.dist_eq, abs_of_nonpos (by linarith [hτ.2])]
    linarith [hτ.1, hr₀_sq.trans (min_le_right _ _)]
  have hmem : v (y, τ) ∈ Metric.ball (v (x₀, t₀)) 1 := hδ_sub ⟨hdist, hyR, hτ_ab⟩
  rw [Metric.mem_ball, dist_eq_norm] at hmem
  calc
    ‖v (y, τ)‖ = ‖(v (y, τ) - v (x₀, t₀)) + v (x₀, t₀)‖ := by abel_nf
    _ ≤ ‖v (y, τ) - v (x₀, t₀)‖ + ‖v (x₀, t₀)‖ := norm_add_le _ _
    _ ≤ 1 + ‖v (x₀, t₀)‖ := add_le_add_left hmem.le _
    _ = ‖v (x₀, t₀)‖ + 1 := add_comm _ _

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma norm_second_diff_le_of_fderiv_holder {x₀ : E} {r β K : ℝ} {φ : E → F}
    (hβ : 0 < β) (hK : 0 ≤ K)
    (hd : ∀ y ∈ Metric.ball x₀ r, DifferentiableAt ℝ φ y)
    (hholder : ∀ y₁ ∈ Metric.ball x₀ r, ∀ y₂ ∈ Metric.ball x₀ r,
      ‖fderiv ℝ φ y₁ - fderiv ℝ φ y₂‖ ≤ K * ‖y₁ - y₂‖ ^ β)
    {z : E} (hz : ‖z‖ < r) :
    ‖φ (x₀ + z) + φ (x₀ - z) - (2 : ℝ) • φ x₀‖ ≤ (2 ^ β * K) * ‖z‖ ^ (β + 1) := by
  let g : ℝ → F := fun θ ↦ φ (x₀ + θ • z) + φ (x₀ - θ • z) - (2 : ℝ) • φ x₀
  let g' : ℝ → F := fun θ ↦ (fderiv ℝ φ (x₀ + θ • z) - fderiv ℝ φ (x₀ - θ • z)) z
  have hg0 : g 0 = 0 := by
    simp [g, two_smul]
  have hg1 : g 1 = φ (x₀ + z) + φ (x₀ - z) - (2 : ℝ) • φ x₀ := by
    simp [g]
  have hmem_pos : ∀ θ ∈ Icc (0 : ℝ) 1, x₀ + θ • z ∈ Metric.ball x₀ r := by
    intro θ hθ
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hθ.1]
    calc
      θ * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hθ.2 (norm_nonneg z)
      _ < r := by simpa using hz
  have hmem_neg : ∀ θ ∈ Icc (0 : ℝ) 1, x₀ - θ • z ∈ Metric.ball x₀ r := by
    intro θ hθ
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg hθ.1]
    calc
      θ * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hθ.2 (norm_nonneg z)
      _ < r := by simpa using hz
  have hg_deriv : ∀ θ ∈ Icc (0 : ℝ) 1, HasDerivWithinAt g (g' θ) (Icc 0 1) θ := by
    intro θ hθ
    have hd1 : HasDerivAt (fun s : ℝ ↦ x₀ + s • z) z θ := by
      simpa using ((hasDerivAt_id θ).smul_const z).const_add x₀
    have hd2 : HasDerivAt (fun s : ℝ ↦ x₀ - s • z) (-z) θ := by
      simpa [sub_eq_add_neg] using ((hasDerivAt_id θ).smul_const z).neg.const_add x₀
    have hφ1 : HasDerivAt (fun s : ℝ ↦ φ (x₀ + s • z)) (fderiv ℝ φ (x₀ + θ • z) z) θ := by
      have h := (hd _ (hmem_pos θ hθ)).hasFDerivAt.comp_hasDerivAt θ hd1
      simpa [Function.comp_def] using h
    have hφ2 : HasDerivAt (fun s : ℝ ↦ φ (x₀ - s • z)) (-(fderiv ℝ φ (x₀ - θ • z) z)) θ := by
      have h := (hd _ (hmem_neg θ hθ)).hasFDerivAt.comp_hasDerivAt θ hd2
      simpa [Function.comp_def, map_neg] using h
    have hsum : HasDerivAt g (g' θ) θ := by
      simpa [g, g', sub_apply, sub_eq_add_neg] using
        (hφ1.add hφ2).sub_const ((2 : ℝ) • φ x₀)
    exact hsum.hasDerivWithinAt
  have hg_bound : ∀ θ ∈ Icc (0 : ℝ) 1, ‖g' θ‖ ≤ (2 ^ β * K) * ‖z‖ ^ (β + 1) := by
    intro θ hθ
    have hdiff_vec : (x₀ + θ • z) - (x₀ - θ • z) = (2 * θ) • z := by
      rw [add_sub_sub_cancel, ← add_smul]
      ring_nf
    have hnorm_vec : ‖(x₀ + θ • z) - (x₀ - θ • z)‖ ≤ 2 * ‖z‖ := by
      rw [hdiff_vec, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [hθ.1])]
      exact mul_le_mul_of_nonneg_right (by linarith [hθ.2]) (norm_nonneg z)
    have hz_pow : ‖z‖ ^ β * ‖z‖ = ‖z‖ ^ (β + 1) := by
      rcases eq_or_lt_of_le (norm_nonneg z) with h0 | hz_pos
      · rw [← h0, mul_zero, Real.zero_rpow (by linarith)]
      · rw [← Real.rpow_add_one hz_pos.ne']
    calc
      ‖g' θ‖ ≤ ‖fderiv ℝ φ (x₀ + θ • z) - fderiv ℝ φ (x₀ - θ • z)‖ * ‖z‖ :=
        ContinuousLinearMap.le_opNorm _ z
      _ ≤ (K * ‖(x₀ + θ • z) - (x₀ - θ • z)‖ ^ β) * ‖z‖ :=
        mul_le_mul_of_nonneg_right (hholder _ (hmem_pos θ hθ) _ (hmem_neg θ hθ)) (norm_nonneg z)
      _ ≤ (K * (2 * ‖z‖) ^ β) * ‖z‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg z)
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hnorm_vec hβ.le) hK
      _ = (2 ^ β * K) * (‖z‖ ^ β * ‖z‖) := by
        rw [Real.mul_rpow zero_le_two (norm_nonneg z)]; ring
      _ = (2 ^ β * K) * ‖z‖ ^ (β + 1) := by rw [hz_pow]
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hg_deriv hg_bound
    (convex_Icc 0 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  simpa [hg0, hg1] using hmvt

/-- Around any point `p ∈ U` of a locally parabolically Hölder function `u` of order `α > 0`,
there exists a backward parabolic cylinder `Metric.ball p.1 r ×ˢ Set.Icc (p.2 - r ^ 2) p.2` on
which `u` is bounded, satisfies a backward temporal difference bound of order `min α 1`, and
satisfies a symmetric second-order spatial difference bound of order `2 * min α 1`. -/
theorem IsLocalParabolicHolder.exists_backward_cylinder_bounds
    {α : ℝ} {U : Set (E × ℝ)} {u : E × ℝ → F}
    (hu : IsLocalParabolicHolder α U u) {p : E × ℝ} (hp : p ∈ U) :
    ∃ r > 0, ∃ C ≥ 0,
      (∀ y ∈ Metric.ball p.1 r, ∀ τ ∈ Icc (p.2 - r ^ 2) p.2, ‖u (y, τ)‖ ≤ C) ∧
      (∀ y ∈ Metric.ball p.1 r, ∀ τ ∈ Icc (p.2 - r ^ 2) p.2,
        ‖u (y, p.2) - u (y, τ)‖ ≤ C * (p.2 - τ) ^ min α 1) ∧
      (∀ z : E, ‖z‖ < r → ∀ τ ∈ Icc (p.2 - r ^ 2) p.2,
        ‖u (p.1 + z, τ) + u (p.1 - z, τ) - (2 : ℝ) • u (p.1, τ)‖ ≤
          C * ‖z‖ ^ (2 * min α 1)) := by
  obtain ⟨hα0, hloc⟩ := isLocalParabolicHolder_iff.mp hu
  obtain ⟨R, hR, a, ha, b, hb, -, -, hQ⟩ := hloc p hp
  obtain ⟨ru, hru, Mu, hMu0, hru_R, hru_a, hMu⟩ :=
    exists_norm_le_of_continuousOn_ball_Icc hR ha hb hQ.continuousOn_ball_Icc
  by_cases hhalf : α ≤ 1 / 2
  · have hmin : min α 1 = α := min_eq_left (by linarith)
    rw [hmin]
    obtain ⟨C₀, hC₀0, hC₀⟩ := (isParabolicHolderOn_iff_of_le_half hα0 hhalf).mp hQ
    let C := max Mu (2 * C₀)
    refine ⟨ru, hru, C, le_max_of_le_left hMu0,
      fun y hy τ hτ ↦ (hMu y hy τ hτ).trans (le_max_left _ _), ?_, ?_⟩
    · intro y hy τ hτ
      have hyR : y ∈ Metric.ball p.1 R := Metric.ball_subset_ball hru_R hy
      have hτ_ab : τ ∈ Icc a b := ⟨hru_a.trans hτ.1, hτ.2.trans hb⟩
      have hp_ab : p.2 ∈ Icc a b := ⟨ha.le, hb⟩
      have hnonneg : 0 ≤ p.2 - τ := sub_nonneg.mpr hτ.2
      calc
        ‖u (y, p.2) - u (y, τ)‖
            ≤ C₀ * (‖y - y‖ + |p.2 - τ| ^ (1 / 2 : ℝ)) ^ (2 * α) :=
          hC₀ y hyR y hyR p.2 hp_ab τ hτ_ab
        _ = C₀ * (p.2 - τ) ^ α := by
          rw [sub_self, norm_zero, zero_add, abs_of_nonneg hnonneg,
            ← Real.rpow_mul hnonneg]
          ring_nf
        _ ≤ C * (p.2 - τ) ^ α := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hnonneg _)
          exact (by linarith : C₀ ≤ 2 * C₀).trans (le_max_right _ _)
    · intro z hz τ hτ
      have hτ_ab : τ ∈ Icc a b := ⟨hru_a.trans hτ.1, hτ.2.trans hb⟩
      have hp_R : p.1 ∈ Metric.ball p.1 R := Metric.mem_ball_self hR
      have hz_pos_R : p.1 + z ∈ Metric.ball p.1 R := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
        exact hz.trans_le hru_R
      have hz_neg_R : p.1 - z ∈ Metric.ball p.1 R := by
        rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]
        exact hz.trans_le hru_R
      have h1 := hC₀ (p.1 + z) hz_pos_R p.1 hp_R τ hτ_ab τ hτ_ab
      have h2 := hC₀ (p.1 - z) hz_neg_R p.1 hp_R τ hτ_ab τ hτ_ab
      have hrhs1 : (‖(p.1 + z) - p.1‖ + |τ - τ| ^ (1 / 2 : ℝ)) ^ (2 * α) = ‖z‖ ^ (2 * α) := by
        rw [add_sub_cancel_left, sub_self, abs_zero, Real.zero_rpow (by norm_num), add_zero]
      have hrhs2 : (‖(p.1 - z) - p.1‖ + |τ - τ| ^ (1 / 2 : ℝ)) ^ (2 * α) = ‖z‖ ^ (2 * α) := by
        rw [sub_sub_cancel_left, norm_neg, sub_self, abs_zero,
          Real.zero_rpow (by norm_num), add_zero]
      rw [hrhs1] at h1
      rw [hrhs2] at h2
      calc
        ‖u (p.1 + z, τ) + u (p.1 - z, τ) - (2 : ℝ) • u (p.1, τ)‖
            = ‖(u (p.1 + z, τ) - u (p.1, τ)) + (u (p.1 - z, τ) - u (p.1, τ))‖ := by
          rw [two_smul]; abel_nf
        _ ≤ ‖u (p.1 + z, τ) - u (p.1, τ)‖ + ‖u (p.1 - z, τ) - u (p.1, τ)‖ := norm_add_le _ _
        _ ≤ (2 * C₀) * ‖z‖ ^ (2 * α) := by linarith
        _ ≤ C * ‖z‖ ^ (2 * α) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (norm_nonneg z) _)
  · push Not at hhalf
    by_cases hα1 : α ≤ 1
    · have hmin : min α 1 = α := min_eq_left hα1
      rw [hmin]
      obtain ⟨hd, ⟨Ct, hCt0, hCt⟩, ⟨Cxx, hCxx0, hCxx⟩, -⟩ :=
        (isParabolicHolderOn_iff_of_gt_half_le_one hhalf hα1).mp hQ
      let C := max Mu (max Ct (2 ^ (2 * α - 1) * Cxx))
      refine ⟨ru, hru, C, le_max_of_le_left hMu0,
        fun y hy τ hτ ↦ (hMu y hy τ hτ).trans (le_max_left _ _), ?_, ?_⟩
      · intro y hy τ hτ
        have hyR : y ∈ Metric.ball p.1 R := Metric.ball_subset_ball hru_R hy
        have hτ_ab : τ ∈ Icc a b := ⟨hru_a.trans hτ.1, hτ.2.trans hb⟩
        have hp_ab : p.2 ∈ Icc a b := ⟨ha.le, hb⟩
        have hnonneg : 0 ≤ p.2 - τ := sub_nonneg.mpr hτ.2
        calc
          ‖u (y, p.2) - u (y, τ)‖ ≤ Ct * |p.2 - τ| ^ α := hCt y hyR p.2 hp_ab τ hτ_ab
          _ = Ct * (p.2 - τ) ^ α := by rw [abs_of_nonneg hnonneg]
          _ ≤ C * (p.2 - τ) ^ α := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hnonneg _)
            exact (le_max_left _ _).trans (le_max_right _ _)
      · intro z hz τ hτ
        have hτ_ab : τ ∈ Icc a b := ⟨hru_a.trans hτ.1, hτ.2.trans hb⟩
        have hsd := norm_second_diff_le_of_fderiv_holder (φ := fun y ↦ u (y, τ))
          (x₀ := p.1) (r := R) (β := 2 * α - 1) (K := Cxx)
          (by linarith) hCxx0 (fun y hy ↦ hd y hy τ hτ_ab)
          (fun y₁ hy₁ y₂ hy₂ ↦ hCxx τ hτ_ab y₁ hy₁ y₂ hy₂) (hz.trans_le hru_R)
        have hexp : 2 * α - 1 + 1 = 2 * α := by ring
        rw [hexp] at hsd
        exact hsd.trans (mul_le_mul_of_nonneg_right
          ((le_max_right _ _).trans (le_max_right _ _))
          (Real.rpow_nonneg (norm_nonneg z) _))
    · push Not at hα1
      have hmin : min α 1 = 1 := min_eq_right hα1.le
      rw [hmin]
      obtain ⟨ut, hut, -, hd, hut_hol, huxx_hol⟩ :=
        (isParabolicHolderOn_iff_of_gt_one hα1).mp hQ
      obtain ⟨rt, hrt, Mt, hMt0, hrt_R, hrt_a, hMt⟩ :=
        exists_norm_le_of_continuousOn_ball_Icc hR ha hb hut_hol.continuousOn_ball_Icc
      obtain ⟨rx, hrx, Mxx, hMxx0, hrx_R, hrx_a, hMxx⟩ :=
        exists_norm_le_of_continuousOn_ball_Icc hR ha hb huxx_hol.continuousOn_ball_Icc
      let r := min ru (min rt rx)
      have hr : 0 < r := lt_min hru (lt_min hrt hrx)
      have hr_ru : r ≤ ru := min_le_left _ _
      have hr_rt : r ≤ rt := (min_le_right _ _).trans (min_le_left _ _)
      have hr_rx : r ≤ rx := (min_le_right _ _).trans (min_le_right _ _)
      have hr_R : r ≤ R := hr_ru.trans hru_R
      have hr_a : a ≤ p.2 - r ^ 2 := by
        have hsq : r ^ 2 ≤ ru ^ 2 := pow_le_pow_left₀ hr.le hr_ru 2
        linarith
      let C := max Mu (max Mt (2 * Mxx))
      refine ⟨r, hr, C, le_max_of_le_left hMu0, ?_, ?_, ?_⟩
      · intro y hy τ hτ
        have hy_ru : y ∈ Metric.ball p.1 ru := Metric.ball_subset_ball hr_ru hy
        have hτ_ru : τ ∈ Icc (p.2 - ru ^ 2) p.2 := by
          have hsq : r ^ 2 ≤ ru ^ 2 := pow_le_pow_left₀ hr.le hr_ru 2
          exact ⟨by linarith [hτ.1], hτ.2⟩
        exact (hMu y hy_ru τ hτ_ru).trans (le_max_left _ _)
      · intro y hy τ hτ
        let J := Icc (p.2 - r ^ 2) p.2
        have hJ_ab : J ⊆ Icc a b := fun s hs ↦ ⟨hr_a.trans hs.1, hs.2.trans hb⟩
        have hyR : y ∈ Metric.ball p.1 R := Metric.ball_subset_ball hr_R hy
        have hy_rt : y ∈ Metric.ball p.1 rt := Metric.ball_subset_ball hr_rt hy
        have hJ_rt : J ⊆ Icc (p.2 - rt ^ 2) p.2 := by
          have hsq : r ^ 2 ≤ rt ^ 2 := pow_le_pow_left₀ hr.le hr_rt 2
          exact fun s hs ↦ ⟨by linarith [hs.1], hs.2⟩
        have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := fun s ↦ u (y, s)) (f' := fun s ↦ ut (y, s)) (s := J) (C := Mt)
          (fun s hs ↦ (hut y hyR s (hJ_ab hs)).mono hJ_ab)
          (fun s hs ↦ hMt y hy_rt s (hJ_rt hs))
          (convex_Icc _ _) hτ ⟨by linarith [sq_nonneg r], le_rfl⟩
        have hnonneg : 0 ≤ p.2 - τ := sub_nonneg.mpr hτ.2
        calc
          ‖u (y, p.2) - u (y, τ)‖ ≤ Mt * ‖p.2 - τ‖ := hmvt
          _ = Mt * (p.2 - τ) ^ (1 : ℝ) := by
            rw [Real.norm_eq_abs, abs_of_nonneg hnonneg, Real.rpow_one]
          _ ≤ C * (p.2 - τ) ^ (1 : ℝ) :=
            mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _))
              (Real.rpow_nonneg hnonneg _)
      · intro z hz τ hτ
        have hτ_ab : τ ∈ Icc a b := ⟨hr_a.trans hτ.1, hτ.2.trans hb⟩
        have hτ_rx : τ ∈ Icc (p.2 - rx ^ 2) p.2 := by
          have hsq : r ^ 2 ≤ rx ^ 2 := pow_le_pow_left₀ hr.le hr_rx 2
          exact ⟨by linarith [hτ.1], hτ.2⟩
        have hfd_lip : ∀ y₁ ∈ Metric.ball p.1 r, ∀ y₂ ∈ Metric.ball p.1 r,
            ‖fderiv ℝ (fun y ↦ u (y, τ)) y₁ - fderiv ℝ (fun y ↦ u (y, τ)) y₂‖ ≤
              Mxx * ‖y₁ - y₂‖ ^ (1 : ℝ) := by
          intro y₁ hy₁ y₂ hy₂
          rw [Real.rpow_one]
          refine Convex.norm_image_sub_le_of_norm_fderiv_le
            (fun y hy ↦ (hd y (Metric.ball_subset_ball hr_R hy) τ hτ_ab).2)
            (fun y hy ↦ ?_) (convex_ball p.1 r) hy₂ hy₁
          rw [norm_fderiv_fderiv_eq_iteratedFDeriv_two]
          exact hMxx y (Metric.ball_subset_ball hr_rx hy) τ hτ_rx
        have hsd := norm_second_diff_le_of_fderiv_holder (φ := fun y ↦ u (y, τ))
          (x₀ := p.1) (r := r) (β := 1) (K := Mxx)
          zero_lt_one hMxx0
          (fun y hy ↦ (hd y (Metric.ball_subset_ball hr_R hy) τ hτ_ab).1)
          hfd_lip hz
        norm_num at hsd ⊢
        exact hsd.trans (mul_le_mul_of_nonneg_right
          ((le_max_right _ _).trans (le_max_right _ _)) (sq_nonneg ‖z‖))

end BackwardCylinderBounds

/-! ### Exponent-Sharpness Witnesses -/

section Sharpness

/-- The function `p ↦ |p.2| ^ (1 / 2 : ℝ)` belongs to `IsParabolicHolderOn (1 / 2)` on the unit
parabolic cylinder `Metric.ball 0 1 ×ˢ Set.Icc (-1) 1`. -/
theorem isParabolicHolderOn_half_abs_rpow_half :
    IsParabolicHolderOn (1 / 2) (Metric.ball (0 : ℝ) 1) (Icc (-1) 1)
      (fun p : ℝ × ℝ ↦ |p.2| ^ (1 / 2 : ℝ)) := by
  rw [isParabolicHolderOn_iff_of_le_half (by norm_num) le_rfl]
  refine ⟨1, zero_le_one, fun x₁ _ x₂ _ t₁ _ t₂ _ ↦ ?_⟩
  have hexp : (2 : ℝ) * (1 / 2) = 1 := by norm_num
  rw [hexp, Real.rpow_one, one_mul, Real.norm_eq_abs]
  calc
    |(|t₁| ^ (1 / 2 : ℝ) - |t₂| ^ (1 / 2 : ℝ))|
        ≤ |(|t₁| - |t₂|)| ^ (1 / 2 : ℝ) :=
      Real.abs_rpow_sub_rpow_le (abs_nonneg t₁) (abs_nonneg t₂) (by norm_num) (by norm_num)
    _ ≤ |t₁ - t₂| ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (abs_nonneg _) (abs_abs_sub_abs_le_abs_sub t₁ t₂) (by norm_num)
    _ ≤ ‖x₁ - x₂‖ + |t₁ - t₂| ^ (1 / 2 : ℝ) :=
      le_add_of_nonneg_left (norm_nonneg _)

/-- The function `p ↦ |p.2| ^ (1 / 2 : ℝ)` does not belong to `IsParabolicHolderOn 1` on the
unit parabolic cylinder `Metric.ball 0 1 ×ˢ Set.Icc (-1) 1`. -/
theorem not_isParabolicHolderOn_one_abs_rpow_half :
    ¬ IsParabolicHolderOn 1 (Metric.ball (0 : ℝ) 1) (Icc (-1) 1)
      (fun p : ℝ × ℝ ↦ |p.2| ^ (1 / 2 : ℝ)) := by
  intro h
  obtain ⟨-, ⟨Ct, hCt0, hCt⟩, -, -⟩ :=
    (isParabolicHolderOn_iff_of_gt_half_le_one (by norm_num) le_rfl).mp h
  let A := Ct + 2
  have hA_pos : 0 < A := by linarith
  have hA_ge : 2 ≤ A := by linarith
  let t := 1 / A ^ 2
  have ht_pos : 0 < t := by positivity
  have ht_le1 : t ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith
  have ht_mem : t ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, ht_le1⟩
  have h0_ball : (0 : ℝ) ∈ Metric.ball (0 : ℝ) 1 := by simp
  have h0_Icc : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hbound := hCt 0 h0_ball t ht_mem 0 h0_Icc
  have hlhs : ‖|t| ^ (1 / 2 : ℝ) - |(0 : ℝ)| ^ (1 / 2 : ℝ)‖ = 1 / A := by
    have ht_rpow : t ^ (1 / 2 : ℝ) = 1 / A := by
      have ht_sq : t = (1 / A) ^ (2 : ℕ) := by dsimp only [t]; ring_nf
      rw [ht_sq, ← Real.rpow_natCast (1 / A) 2, ← Real.rpow_mul (by positivity)]
      norm_num
    rw [abs_of_pos ht_pos, abs_zero, Real.zero_rpow (by norm_num), sub_zero, ht_rpow,
      Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hrhs : Ct * |t - 0| ^ (1 : ℝ) = Ct / A ^ 2 := by
    rw [sub_zero, abs_of_pos ht_pos, Real.rpow_one]
    dsimp only [t]
    ring
  rw [hlhs, hrhs] at hbound
  have hmul := mul_le_mul_of_nonneg_right hbound (sq_nonneg A)
  have hl : (1 / A) * A ^ 2 = A := by field_simp
  have hr : (Ct / A ^ 2) * A ^ 2 = Ct := by field_simp
  linarith

end Sharpness

end ParabolicHolder
