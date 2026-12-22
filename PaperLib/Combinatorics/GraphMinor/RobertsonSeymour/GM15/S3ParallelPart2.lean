/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM15.S3ParallelPart1
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM15.S3Crosscap
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM14.S9a
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.Surface.Collar
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM12.S6
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM12.S77

/-!
Part 2 of the 3 files that make up the module
`PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM15.S3Parallel`,
which is split to keep each file short. It continues
`PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM15.S3ParallelPart1`.
-/

@[expose] public section
namespace PaperLib.GraphMinor.GM15
open Set Function Topology Metric
open Graph SimpleGraph Hypergraph Surface GM06 GM09 GM10 GM11 GM12 GM14
open scoped unitInterval
universe u v w
section PlaneChordsAndCaps

/-- Vertical pinching homeomorphism `Ψ : ℂ ≃ₜ ℂ` fixing `vertChord (parallelX k j)` for every
`j : Fin (k - 1)` and mapping `closedBall 0 1 \ ⋃ j, {top j, bot j}` into `ball 0 1`. -/
noncomputable def pinchVertHomeo (k : ℕ) (hk : 3 ≤ k) : ℂ ≃ₜ ℂ := by
  let a : ℝ := min 0 (parallelX k ⟨k - 2, by omega⟩)
  let b : ℝ := max 0 (parallelX k ⟨0, by omega⟩)
  have hab : a ≤ b := (min_le_left _ _).trans (le_max_left _ _)
  exact
    { toFun := fun z => ⟨pinchRe a b z.re, vertPinchScale k z.re * z.im⟩
      invFun := fun w =>
        ⟨pinchReInv a b w.re, (vertPinchScale k (pinchReInv a b w.re))⁻¹ * w.im⟩
      left_inv := fun z => by
        apply Complex.ext
        · exact pinchReInv_pinchRe hab z.re
        · dsimp
          rw [pinchReInv_pinchRe hab z.re,
            inv_mul_cancel_left₀ (ne_of_gt (vertPinchScale_pos k z.re))]
      right_inv := fun w => by
        apply Complex.ext
        · exact pinchRe_pinchReInv hab w.re
        · dsimp
          rw [mul_inv_cancel_left₀ (ne_of_gt (vertPinchScale_pos k (pinchReInv a b w.re)))]
      continuous_toFun := by
        have h_eq : (fun z : ℂ => (⟨pinchRe a b z.re, vertPinchScale k z.re * z.im⟩ : ℂ)) =
            fun z : ℂ => (pinchRe a b z.re : ℂ) +
              ((vertPinchScale k z.re * z.im : ℝ) : ℂ) * Complex.I := by
          ext z; apply Complex.ext <;> simp
        rw [h_eq]
        have := continuous_pinchRe a b
        have := continuous_vertPinchScale k
        fun_prop
      continuous_invFun := by
        have h_eq : (fun w : ℂ => (⟨pinchReInv a b w.re,
            (vertPinchScale k (pinchReInv a b w.re))⁻¹ * w.im⟩ : ℂ)) =
            fun w : ℂ => (pinchReInv a b w.re : ℂ) +
              (((vertPinchScale k (pinchReInv a b w.re))⁻¹ * w.im : ℝ) : ℂ) * Complex.I := by
          ext w; apply Complex.ext <;> simp
        rw [h_eq]
        have := continuous_pinchReInv a b
        have := continuous_vertPinchScale k
        have h_ne : ∀ w : ℂ, vertPinchScale k (pinchReInv a b w.re) ≠ 0 :=
          fun w => ne_of_gt (vertPinchScale_pos k _)
        fun_prop (disch := assumption) }

theorem pinchVertHomeo_apply (k : ℕ) (hk : 3 ≤ k) (z : ℂ) :
    pinchVertHomeo k hk z =
      ⟨pinchRe (min 0 (parallelX k ⟨k - 2, by omega⟩))
        (max 0 (parallelX k ⟨0, by omega⟩)) z.re,
        vertPinchScale k z.re * z.im⟩ := rfl

theorem pinchVertHomeo_apply_of_re_eq {k : ℕ} (hk : 3 ≤ k) {z : ℂ} (j : Fin (k - 1))
    (hz : z.re = parallelX k j) :
    pinchVertHomeo k hk z = z := by
  rw [pinchVertHomeo_apply]
  have hanti := (strictAnti_parallelX (by omega : 1 ≤ k)).antitone
  have hj_le : j ≤ (⟨k - 2, by omega⟩ : Fin (k - 1)) := by
    rw [Fin.le_def]
    dsimp
    have := j.isLt
    omega
  have hj_lo : parallelX k ⟨k - 2, by omega⟩ ≤ parallelX k j := hanti hj_le
  have hj_hi : parallelX k j ≤ parallelX k ⟨0, by omega⟩ :=
    hanti (show (⟨0, by omega⟩ : Fin (k - 1)) ≤ j from Fin.le_def.mpr (Nat.zero_le _))
  have hmem : z.re ∈ Icc (min 0 (parallelX k ⟨k - 2, by omega⟩))
      (max 0 (parallelX k ⟨0, by omega⟩)) := by
    rw [hz]
    exact ⟨(min_le_right _ _).trans hj_lo, hj_hi.trans (le_max_right _ _)⟩
  have hscale : vertPinchScale k z.re = 1 :=
    (vertPinchScale_eq_one_iff k z.re).mpr ⟨j, hz⟩
  apply Complex.ext
  · exact pinchRe_of_mem_Icc hmem
  · dsimp; rw [hscale, one_mul]

theorem pinchVertHomeo_norm_sq_le (k : ℕ) (hk : 3 ≤ k) (z : ℂ) :
    (pinchVertHomeo k hk z).re ^ 2 + (pinchVertHomeo k hk z).im ^ 2 ≤
      z.re ^ 2 + z.im ^ 2 := by
  rw [pinchVertHomeo_apply]
  dsimp
  have hre : (pinchRe (min 0 (parallelX k ⟨k - 2, by omega⟩))
      (max 0 (parallelX k ⟨0, by omega⟩)) z.re) ^ 2 ≤ z.re ^ 2 :=
    pinchRe_sq_le (min_le_left _ _) (le_max_left _ _) z.re
  have hs := vertPinchScale_bounds k z.re
  have him : (vertPinchScale k z.re * z.im) ^ 2 ≤ z.im ^ 2 := by
    have : (vertPinchScale k z.re) ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg z.im]
  linarith

theorem image_closedBall_pinchVertHomeo_subset (k : ℕ) (hk : 3 ≤ k) :
    (pinchVertHomeo k hk) '' closedBall (0 : ℂ) 1 ⊆ closedBall (0 : ℂ) 1 := by
  rintro _ ⟨z, hz, rfl⟩
  rw [mem_closedBall_unit_iff] at hz ⊢
  exact (pinchVertHomeo_norm_sq_le k hk z).trans hz

theorem image_ball_pinchVertHomeo_subset (k : ℕ) (hk : 3 ≤ k) :
    (pinchVertHomeo k hk) '' ball (0 : ℂ) 1 ⊆ ball (0 : ℂ) 1 := by
  rintro _ ⟨z, hz, rfl⟩
  rw [mem_ball_unit_iff] at hz ⊢
  exact (pinchVertHomeo_norm_sq_le k hk z).trans_lt hz

theorem image_closedBall_pinchVertHomeo_inter_sphere (k : ℕ) (hk : 3 ≤ k) :
    ((pinchVertHomeo k hk) '' closedBall (0 : ℂ) 1) ∩ sphere (0 : ℂ) 1 =
      ⋃ j : Fin (k - 1), {⟨parallelX k j, parallelY k j⟩, ⟨parallelX k j, -parallelY k j⟩} := by
  ext w
  simp only [mem_inter_iff, mem_image, mem_iUnion, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨⟨z, hz_cb, rfl⟩, hz_sph⟩
    rw [mem_closedBall_unit_iff] at hz_cb
    rw [mem_sphere_unit_iff] at hz_sph
    let a : ℝ := min 0 (parallelX k ⟨k - 2, by omega⟩)
    let b : ℝ := max 0 (parallelX k ⟨0, by omega⟩)
    have ha_gt : -1 < a := lt_min (by norm_num) (parallelX_mem_Ioo _).1
    have hb_lt : b < 1 := max_lt (by norm_num) (parallelX_mem_Ioo _).2
    have hab : a ≤ b := (min_le_left _ _).trans (le_max_left _ _)
    have hz_re_Icc : z.re ∈ Icc (-1 : ℝ) 1 := ⟨by nlinarith, by nlinarith⟩
    have hre_Ioo : (pinchVertHomeo k hk z).re ∈ Ioo (-1 : ℝ) 1 :=
      pinchRe_mem_Ioo_of_mem_Icc ha_gt hab hb_lt hz_re_Icc
    have hre_sq_lt : (pinchVertHomeo k hk z).re ^ 2 < 1 := by
      nlinarith [hre_Ioo.1, hre_Ioo.2]
    have hre_sq_le : (pinchVertHomeo k hk z).re ^ 2 ≤ z.re ^ 2 :=
      pinchRe_sq_le (min_le_left _ _) (le_max_left _ _) z.re
    have hs := vertPinchScale_bounds k z.re
    have him_sq_le : (pinchVertHomeo k hk z).im ^ 2 ≤ z.im ^ 2 := by
      change (vertPinchScale k z.re * z.im) ^ 2 ≤ z.im ^ 2
      have : (vertPinchScale k z.re) ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg z.im]
    have him_sq_pos : 0 < (pinchVertHomeo k hk z).im ^ 2 := by linarith
    have hzim_sq_pos : 0 < z.im ^ 2 := lt_of_lt_of_le him_sq_pos him_sq_le
    have him_sq_eq : (vertPinchScale k z.re * z.im) ^ 2 = z.im ^ 2 := by
      change (pinchVertHomeo k hk z).im ^ 2 = z.im ^ 2
      linarith
    have hscale_sq : (vertPinchScale k z.re) ^ 2 = 1 := by nlinarith
    have hscale_eq : vertPinchScale k z.re = 1 := by nlinarith [hs.1]
    obtain ⟨j, hj⟩ := (vertPinchScale_eq_one_iff k z.re).mp hscale_eq
    refine ⟨j, ?_⟩
    rw [pinchVertHomeo_apply_of_re_eq hk j hj] at hz_sph ⊢
    have hz_im_sq : z.im ^ 2 = parallelY k j ^ 2 := by
      have := parallelX_sq_add_parallelY_sq j
      rw [← hj] at this
      linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hz_im_sq with him | him
    · left; exact Complex.ext hj him
    · right; exact Complex.ext hj him
  · rintro ⟨j, rfl | rfl⟩
    · have h1 : (⟨parallelX k j, parallelY k j⟩ : ℂ) ∈ sphere (0 : ℂ) 1 := by
        rw [mem_sphere_unit_iff]; exact parallelX_sq_add_parallelY_sq j
      exact ⟨⟨⟨parallelX k j, parallelY k j⟩, sphere_subset_closedBall h1,
        pinchVertHomeo_apply_of_re_eq hk j rfl⟩, h1⟩
    · have h1 : (⟨parallelX k j, -parallelY k j⟩ : ℂ) ∈ sphere (0 : ℂ) 1 := by
        rw [mem_sphere_unit_iff]; dsimp; rw [neg_sq]; exact parallelX_sq_add_parallelY_sq j
      exact ⟨⟨⟨parallelX k j, -parallelY k j⟩, sphere_subset_closedBall h1,
        pinchVertHomeo_apply_of_re_eq hk j rfl⟩, h1⟩

/-! ## 6. Chart Image Properties, Single-Region `IsCappedSplit`, and Pinched Subdisc `Δ` -/

theorem isChart_g_ball_eq_region {S : Type w} [TopologicalSpace S]
    {Λ : Set S} {h : S → ℂ} {g : ℂ → S}
    (c : IsChart (closure Λ) h g) (hΛ_open : IsOpen Λ)
    (hdiscBd : discBd (closure Λ) = subBd Λ) :
    g '' ball (0 : ℂ) 1 = Λ := by
  rw [IsChart.g_ball c, hdiscBd, subBd_eq_frontier, hΛ_open.frontier_eq]
  ext x
  simp only [mem_sdiff]
  exact ⟨fun ⟨hx_cl, hx_not⟩ => by_contra fun hx => hx_not ⟨hx_cl, hx⟩,
    fun hx => ⟨subset_closure hx, fun ⟨_, hx_not⟩ => hx_not hx⟩⟩

theorem isChart_isOpen_image_of_subset_ball {S : Type w} [TopologicalSpace S]
    {Λ : Set S} {h : S → ℂ} {g : ℂ → S}
    (c : IsChart (closure Λ) h g) (hΛ_open : IsOpen Λ)
    (hdiscBd : discBd (closure Λ) = subBd Λ)
    {U : Set ℂ} (hU_open : IsOpen U) (hU_sub : U ⊆ ball (0 : ℂ) 1) :
    IsOpen (g '' U) := by
  have hg_ball : g '' ball (0 : ℂ) 1 = Λ := isChart_g_ball_eq_region c hΛ_open hdiscBd
  have h_eq : g '' U = Λ ∩ h ⁻¹' U := by
    ext x
    simp only [mem_image, mem_inter_iff, mem_preimage]
    constructor
    · rintro ⟨z, hzU, rfl⟩
      refine ⟨hg_ball ▸ ⟨z, hU_sub hzU, rfl⟩, ?_⟩
      rw [c.hg (ball_subset_closedBall (hU_sub hzU))]
      exact hzU
    · rintro ⟨hxΛ, hxhU⟩
      exact ⟨h x, hxhU, c.gh (subset_closure hxΛ)⟩
  rw [h_eq]
  exact (c.hc.mono subset_closure).isOpen_inter_preimage hΛ_open hU_open

theorem isChart_closure_image_of_subset_closedBall {S : Type w} [TopologicalSpace S] [T2Space S]
    {Δ : Set S} {h : S → ℂ} {g : ℂ → S}
    (c : IsChart Δ h g) {U : Set ℂ} (hU_sub : U ⊆ closedBall (0 : ℂ) 1) :
    closure (g '' U) = g '' closure U := by
  have hcl_sub : closure U ⊆ closedBall (0 : ℂ) 1 :=
    closure_minimal hU_sub isClosed_closedBall
  have hcomp : IsCompact (g '' closure U) :=
    ((isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset isClosed_closure
        hcl_sub).image_of_continuousOn
      (c.gc.mono hcl_sub)
  refine Subset.antisymm (closure_minimal (image_mono subset_closure) hcomp.isClosed) ?_
  rintro _ ⟨z, hz_cl, rfl⟩
  rw [_root_.mem_closure_iff]
  intro V hV hgzV
  have hcont_at : ContinuousWithinAt g (closedBall (0 : ℂ) 1) z := c.gc z (hcl_sub hz_cl)
  obtain ⟨W, hW_open, hzW, hW_sub⟩ :=
    mem_nhdsWithin.mp (hcont_at.preimage_mem_nhdsWithin (hV.mem_nhds hgzV))
  obtain ⟨w, hwW, hwU⟩ := _root_.mem_closure_iff.mp hz_cl W hW_open hzW
  exact ⟨g w, hW_sub ⟨hwW, hU_sub hwU⟩, w, hwU, rfl⟩

theorem isChart_subBd_image_of_isOpen_subset_ball {S : Type w} [TopologicalSpace S] [T2Space S]
    {Λ : Set S} {h : S → ℂ} {g : ℂ → S}
    (c : IsChart (closure Λ) h g) (hΛ_open : IsOpen Λ)
    (hdiscBd : discBd (closure Λ) = subBd Λ)
    {U : Set ℂ} (hU_open : IsOpen U) (hU_sub : U ⊆ ball (0 : ℂ) 1) :
    subBd (g '' U) = g '' (closure U \ U) := by
  have hU_cb : U ⊆ closedBall (0 : ℂ) 1 := hU_sub.trans ball_subset_closedBall
  have hcl_cb : closure U ⊆ closedBall (0 : ℂ) 1 := closure_minimal hU_cb isClosed_closedBall
  rw [subBd_eq_frontier, (isChart_isOpen_image_of_subset_ball c hΛ_open hdiscBd hU_open
      hU_sub).frontier_eq,
    isChart_closure_image_of_subset_closedBall c hU_cb, ← c.g_sdiff hcl_cb hU_cb]

/-- Any nonempty open preconnected set `U ⊆ S` disjoint from `H'.U` with `subBd U ⊆ H'.U` is a
region `U ∈ H'.R`. -/
@[nolint unusedArguments] theorem mem_R_of_isOpen_isPreconnected {S : Type w} [TopologicalSpace S]
    [T2Space S]
    (hS : IsClosedSurface S) {H' : Drawing S} {U : Set S}
    (hU_open : IsOpen U) (hU_ne : U.Nonempty) (hU_conn : IsPreconnected U)
    (hDisj : Disjoint U H'.U) (hBdU : subBd U ⊆ H'.U) :
    U ∈ H'.R := by
  have : LocallyConnectedSpace S := IsClosedSurface.locallyConnectedSpace hS
  obtain ⟨x₀, hx₀⟩ := hU_ne
  obtain ⟨r, hr, hx₀r⟩ := GM11.exists_region_of_notMem (Γ := H') (disjoint_left.mp hDisj hx₀)
  have hUr : U ⊆ r := GM11.subset_region hr hU_conn hDisj hx₀ hx₀r
  obtain ⟨_, hclU⟩ := isOpen_disjoint_subBd_and_closure_eq hU_open
  have hrU : r ⊆ U := by
    have hdis_fr : Disjoint r (frontier (closure U)) := by
      refine disjoint_left.mpr fun y hyr hyfr => ?_
      exact GM11.region_subset hr hyr (hBdU (subBd_eq_frontier U ▸ frontier_closure_subset hyfr))
    have hr_cl : r ⊆ closure U :=
      GM14.subset_of_disjoint_frontier (GM11.region_isPreconnected hr) isClosed_closure
        hdis_fr hx₀r (subset_closure hx₀)
    intro y hyr
    rcases hclU ▸ hr_cl hyr with hyU | hyBd
    · exact hyU
    · exact (GM11.region_subset hr hyr (hBdU hyBd)).elim
  exact Subset.antisymm hUr hrU ▸ hr

/-- Decomposition of a closed surface `S` into `P₁ = univ \ Λ` and `P₂ = closure Λ` along a single
2-cell region `Λ ∈ H.R` bounded by an `O`-arc `subBd Λ`. -/
@[nolint unusedArguments] theorem isCappedSplit_single_region {S : Type w} [TopologicalSpace S]
    [T2Space S] [ConnectedSpace S]
    (hS : IsClosedSurface S) {H : Drawing S} {Λ : Set S}
    (hΛ : Λ ∈ H.R) (hOpenDisc : IsOpenDisc Λ) (hOArc : IsOArc (subBd Λ))
    (hCD : IsClosedDisc (closure Λ)) (hdiscBd : discBd (closure Λ) = subBd Λ)
    (hout : ∀ x ∈ closure Λ \ Λ, x ∈ closure (closure Λ)ᶜ) :
    GM12.IsCappedSplit (fun _ : Fin 1 => subBd Λ) (univ \ Λ) (closure Λ)
      (Subtype.val : ↥(univ \ Λ) → S) (fun _ : Fin 1 => Λ) := by
  have : LocallyConnectedSpace S := IsClosedSurface.locallyConnectedSpace hS
  have hΛ_open : IsOpen Λ := GM11.region_isOpen hΛ
  have hsubBd_eq : subBd Λ = closure Λ \ Λ := by
    rw [subBd_eq_frontier, hΛ_open.frontier_eq]
  obtain ⟨hSurf₁, _, hbd₁, _⟩ := compl_open_isSurface hS hΛ_open hOArc hout
  obtain ⟨φD⟩ := id hCD
  obtain ⟨eD₀⟩ := nonempty_disc_homeo
  have hSurf₂ : IsSurface ↥(closure Λ) :=
    isSurface_of_homeo (eD₀.trans φD) (isSurface_model 0 0 1).1
  refine
    { surface := ⟨hS, inferInstance⟩
      isOArc := fun _ => hOArc
      disjoint := fun i j hij => (hij (Subsingleton.elim i j)).elim
      manifold₁ := hSurf₁
      manifold₂ := hSurf₂
      union := by
        ext x
        simp only [mem_union, mem_sdiff, mem_univ, true_and, iff_true]
        exact (em (x ∈ Λ)).symm.imp_right fun hx => subset_closure hx
      inter := by
        rw [iUnion_const, hsubBd_eq]
        ext x
        simp only [mem_inter_iff, mem_sdiff, mem_univ, true_and]
        exact and_comm
      bd₁ := by
        rw [iUnion_const, hbd₁, Subtype.image_preimage_coe]
        refine inter_eq_right.mpr ?_
        rw [hsubBd_eq]
        exact fun x hx => ⟨mem_univ x, hx.2⟩
      bd₂ := by rw [iUnion_const, ← hdiscBd]; rfl
      surface_hat := hS
      isEmbedding := IsEmbedding.subtypeVal
      isOpenDisc := fun _ => hOpenDisc
      bounds := fun _ => by
        rw [Subtype.image_preimage_coe]
        refine (inter_eq_right.mpr ?_).symm
        rw [hsubBd_eq]
        exact fun x hx => ⟨mem_univ x, hx.2⟩
      disjoint_D := fun i j hij => (hij (Subsingleton.elim i j)).elim
      compl := by
        rw [Subtype.range_coe, iUnion_const]
        ext x
        simp only [mem_compl_iff, mem_sdiff, mem_univ, true_and, not_not] }

/-- Image of `pinchVertHomeo k hk '' closedBall 0 1` under `c : IsChart (closure Λ) h g` is a
closed disc `Δ ⊆ closure Λ` containing all vertical chords `g '' vertChord (parallelX k j)` and
meeting `subBd Λ` only at the chord endpoints. -/
@[nolint unusedArguments] theorem exists_pinched_vert_disc {S : Type w} [TopologicalSpace S]
    [T2Space S] [ConnectedSpace S]
    (hS : IsClosedSurface S) {Λ : Set S} {h : S → ℂ} {g : ℂ → S}
    (c : IsChart (closure Λ) h g) (hCD : IsClosedDisc (closure Λ))
    (hOArc : IsOArc (subBd Λ)) (hΛ_open : IsOpen Λ)
    (hdiscBd : discBd (closure Λ) = subBd Λ)
    (hout : ∀ x ∈ closure Λ \ Λ, x ∈ closure (closure Λ)ᶜ)
    {k : ℕ} (hk : 3 ≤ k) :
    let Ψ := pinchVertHomeo k hk
    let Δ := g '' (Ψ '' closedBall (0 : ℂ) 1)
    IsClosedDisc Δ ∧
      Δ ⊆ closure Λ ∧
      subBd Δ = g '' (Ψ '' sphere (0 : ℂ) 1) ∧
      IsOArc (subBd Δ) ∧
      (∀ j : Fin (k - 1), g '' vertChord (parallelX k j) ⊆ Δ) ∧
      Δ ∩ subBd Λ =
        ⋃ j : Fin (k - 1), {g ⟨parallelX k j, parallelY k j⟩, g ⟨parallelX k j, -parallelY k j⟩} ∧
      Δ ∩ (univ \ Λ) =
        ⋃ j : Fin (k - 1), {g ⟨parallelX k j, parallelY k j⟩, g ⟨parallelX k j, -parallelY k j⟩} ∧
      univ \ Λ ⊆ closure (univ \ Δ) ∧
      (∀ j : Fin (k - 1),
        (g '' vertChord (parallelX k j)) ∩ closure (univ \ Δ) =
          {g ⟨parallelX k j, parallelY k j⟩, g ⟨parallelX k j, -parallelY k j⟩}) := by
  intro Ψ Δ
  have hΨ_cb : MapsTo Ψ (closedBall (0 : ℂ) 1) (closedBall (0 : ℂ) 1) :=
    fun z hz => image_closedBall_pinchVertHomeo_subset k hk ⟨z, hz, rfl⟩
  have hΔ_sub_cl : Δ ⊆ closure Λ :=
    c.g_subset (image_closedBall_pinchVertHomeo_subset k hk)
  let f : S → S := fun x => g (Ψ (h x))
  let f' : S → S := fun y => g (Ψ.symm (h y))
  have hf_cont : ContinuousOn f (closure Λ) :=
    c.gc.comp (Ψ.continuous.continuousOn.comp c.hc c.hm) (hΨ_cb.comp c.hm)
  have hf_image_cl : f '' closure Λ = Δ := by
    rw [← c.g_closedBall]
    ext y
    simp only [f, Δ, mem_image]
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨Ψ (h (g z)), ⟨h (g z), by rwa [c.hg hz], rfl⟩, rfl⟩
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨g z, ⟨z, hz, rfl⟩, by rw [c.hg hz]⟩
  have hf_image_bd : f '' discBd (closure Λ) = g '' (Ψ '' sphere (0 : ℂ) 1) := by
    have : f '' discBd (closure Λ) = g '' (Ψ '' (h '' discBd (closure Λ))) := by
      ext y; simp [f, mem_image]
    rw [this, c.bd]
  have hΨsymm_maps : MapsTo (fun y => Ψ.symm (h y)) Δ (closedBall (0 : ℂ) 1) := by
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    change Ψ.symm (h (g (Ψ z))) ∈ closedBall (0 : ℂ) 1
    rw [c.hg (hΨ_cb hz), Ψ.symm_apply_apply]
    exact hz
  have hf'_cont : ContinuousOn f' (f '' closure Λ) := by
    rw [hf_image_cl]
    exact c.gc.comp (Ψ.symm.continuous.continuousOn.comp (c.hc.mono hΔ_sub_cl) (mapsTo_univ _ _))
      hΨsymm_maps
  have h_left : LeftInvOn f' f (closure Λ) := fun x hx => by
    change g (Ψ.symm (h (g (Ψ (h x))))) = x
    rw [c.hg (hΨ_cb (c.hm hx)), Ψ.symm_apply_apply, c.gh hx]
  obtain ⟨hΔ_disc, hΔ_discBd⟩ := hCD.image hf_cont hf'_cont h_left
  rw [hf_image_cl] at hΔ_disc
  rw [hf_image_cl, hf_image_bd] at hΔ_discBd
  have hΔ_subBd : subBd Δ = g '' (Ψ '' sphere (0 : ℂ) 1) :=
    (IsClosedDisc.subBd_eq_discBd hS hΔ_disc).trans hΔ_discBd
  have hbd_sub_cl : subBd Λ ⊆ closure Λ := hdiscBd ▸ Surface.discBd_subset (closure Λ)
  have hf_image_subBd : f '' subBd Λ = subBd Δ := by
    rw [← hdiscBd, hf_image_bd, hΔ_subBd]
  have hΔ_oArc : IsOArc (subBd Δ) := by
    rw [← hf_image_subBd]
    exact hOArc.image (hf_cont.mono hbd_sub_cl)
      (hf'_cont.mono (image_mono hbd_sub_cl)) (h_left.mono hbd_sub_cl)
  have hchord_sub_Ψ : ∀ j : Fin (k - 1), vertChord (parallelX k j) ⊆ Ψ '' closedBall (0 : ℂ) 1 := by
    intro j z hz
    exact ⟨z, hz.1, pinchVertHomeo_apply_of_re_eq hk j hz.2⟩
  have hchord_sub_Δ : ∀ j : Fin (k - 1), g '' vertChord (parallelX k j) ⊆ Δ :=
    fun j => image_mono (hchord_sub_Ψ j)
  have hΔ_inter_subBd : Δ ∩ subBd Λ =
      ⋃ j : Fin (k - 1), {g ⟨parallelX k j, parallelY k j⟩, g ⟨parallelX k j, -parallelY k j⟩} := by
    rw [← hdiscBd, ← c.g_sphere,
      ← c.g_inter (image_closedBall_pinchVertHomeo_subset k hk) sphere_subset_closedBall,
      image_closedBall_pinchVertHomeo_inter_sphere k hk, image_iUnion]
    simp only [image_pair]
  have hsubBd_eq_sdiff : subBd Λ = closure Λ \ Λ := by
    rw [subBd_eq_frontier, hΛ_open.frontier_eq]
  have hΔ_inter_compl : Δ ∩ (univ \ Λ) = Δ ∩ subBd Λ := by
    rw [hsubBd_eq_sdiff]
    ext x
    simp only [mem_inter_iff, mem_sdiff, mem_univ, true_and]
    exact ⟨fun ⟨hxΔ, hx_not_Λ⟩ => ⟨hxΔ, hΔ_sub_cl hxΔ, hx_not_Λ⟩,
      fun ⟨hxΔ, _, hx_not_Λ⟩ => ⟨hxΔ, hx_not_Λ⟩⟩
  have hcompl_sub_cl_compl : univ \ Λ ⊆ closure (univ \ Δ) := by
    intro x hx
    by_cases hx_cl : x ∈ closure Λ
    · have hx_out : x ∈ closure (closure Λ)ᶜ := hout x ⟨hx_cl, hx.2⟩
      have hsub_compl : (closure Λ)ᶜ ⊆ univ \ Δ :=
        fun y hy => ⟨mem_univ y, fun hyΔ => hy (hΔ_sub_cl hyΔ)⟩
      exact closure_mono hsub_compl hx_out
    · exact subset_closure ⟨mem_univ x, fun hxΔ => hx_cl (hΔ_sub_cl hxΔ)⟩
  have hchord_inter_compl : ∀ j : Fin (k - 1),
      (g '' vertChord (parallelX k j)) ∩ closure (univ \ Δ) =
        {g ⟨parallelX k j, parallelY k j⟩, g ⟨parallelX k j, -parallelY k j⟩} := by
    intro j
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨z, hz, rfl⟩, hgz_cl⟩
      have hz_Ψ : Ψ z = z := pinchVertHomeo_apply_of_re_eq hk j hz.2
      have hgz_Δ : g z ∈ Δ := hchord_sub_Δ j ⟨z, hz, rfl⟩
      have hgz_bdΔ : g z ∈ subBd Δ := ⟨subset_closure hgz_Δ, hgz_cl⟩
      rw [hΔ_subBd] at hgz_bdΔ
      obtain ⟨w, ⟨u, hu_sph, rfl⟩, hgw_eq⟩ := hgz_bdΔ
      have hwu : Ψ u = z := c.injOn (hΨ_cb (sphere_subset_closedBall hu_sph)) hz.1 hgw_eq
      have hzu : z = u := Ψ.injective (hz_Ψ.trans hwu.symm)
      have hz_inter : z ∈ vertChord (parallelX k j) ∩ sphere (0 : ℂ) 1 :=
        ⟨hz, hzu ▸ hu_sph⟩
      rw [vertChord_inter_sphere (parallelX_sq_add_parallelY_sq j)] at hz_inter
      rcases hz_inter with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro x (rfl | rfl)
      · have htop_sph : (⟨parallelX k j, parallelY k j⟩ : ℂ) ∈ sphere (0 : ℂ) 1 :=
          (mem_sphere_unit_iff _).mpr (parallelX_sq_add_parallelY_sq j)
        have htop_bd : g ⟨parallelX k j, parallelY k j⟩ ∈ subBd Λ := by
          rw [← hdiscBd, ← c.g_sphere]
          exact ⟨_, htop_sph, rfl⟩
        exact ⟨⟨_, ⟨sphere_subset_closedBall htop_sph, rfl⟩, rfl⟩,
          hcompl_sub_cl_compl ⟨mem_univ _, (hsubBd_eq_sdiff ▸ htop_bd).2⟩⟩
      · have hbot_sph : (⟨parallelX k j, -parallelY k j⟩ : ℂ) ∈ sphere (0 : ℂ) 1 := by
          rw [mem_sphere_unit_iff]; dsimp; rw [neg_sq]; exact parallelX_sq_add_parallelY_sq j
        have hbot_bd : g ⟨parallelX k j, -parallelY k j⟩ ∈ subBd Λ := by
          rw [← hdiscBd, ← c.g_sphere]
          exact ⟨_, hbot_sph, rfl⟩
        exact ⟨⟨_, ⟨sphere_subset_closedBall hbot_sph, rfl⟩, rfl⟩,
          hcompl_sub_cl_compl ⟨mem_univ _, (hsubBd_eq_sdiff ▸ hbot_bd).2⟩⟩
  exact ⟨hΔ_disc, hΔ_sub_cl, hΔ_subBd, hΔ_oArc, hchord_sub_Δ,
    hΔ_inter_subBd, hΔ_inter_compl.trans hΔ_inter_subBd,
    hcompl_sub_cl_compl, hchord_inter_compl⟩

/-- A path `P_bd` in `H'.interSet (subBd Λ)` with `(P_bd.V ∩ range v).ncard ≤ 2` cannot contain
both endpoints `a j = g ⟨parallelX k j, parallelY k j⟩` and
`b j = g ⟨parallelX k j, -parallelY k j⟩` of a vertical chord, because any preconnected subset of
`subBd Λ` containing both `a j` (positive imaginary part) and `b j` (negative imaginary part) must
contain `g ⟨-1, 0⟩ = v i_k` or `g ⟨1, 0⟩ = v i_last` (zero imaginary part), giving 3 distinct
vertices in `P_bd.V ∩ range v`. -/
theorem no_both_ends_in_bd_path {S : Type w} [TopologicalSpace S] [T2Space S]
    {H' : Drawing S} {Λ : Set S} {h : S → ℂ} {g : ℂ → S}
    (c : IsChart (closure Λ) h g)
    {k : ℕ} (hk : 3 ≤ k) {v : Fin (2 * k) → S}
    (hv_H'V : ∀ i : Fin (2 * k), v i ∈ H'.V)
    {i_k i_last : Fin (2 * k)}
    (hg_ik : g ⟨-1, 0⟩ = v i_k) (hg_ilast : g ⟨1, 0⟩ = v i_last)
    (hg_a : ∀ j : Fin (k - 1), g ⟨parallelX k j, parallelY k j⟩ = v ⟨j.val, by omega⟩)
    (hg_b : ∀ j : Fin (k - 1), g ⟨parallelX k j, -parallelY k j⟩ = v ⟨2 * k - 2 - j.val, by omega⟩)
    {u₀ v₀ : S} {P_bd : Drawing S}
    (hP_sub : P_bd.IsSubdrawing H')
    (hPU_bd : P_bd.U ⊆ discBd (closure Λ))
    (hP_path : P_bd.IsPathBetween u₀ v₀)
    (huv₀ : u₀ ≠ v₀)
    (hPV_X : (P_bd.V ∩ range v).ncard ≤ 2) :
    ∀ j : Fin (k - 1),
      ¬ (g ⟨parallelX k j, parallelY k j⟩ ∈ P_bd.V ∧
         g ⟨parallelX k j, -parallelY k j⟩ ∈ P_bd.V) := by
  intro j ⟨ha_PV, hb_PV⟩
  set a_j := g ⟨parallelX k j, parallelY k j⟩
  set b_j := g ⟨parallelX k j, -parallelY k j⟩
  have hPU_D : P_bd.U ⊆ closure Λ := hPU_bd.trans (Surface.discBd_subset (closure Λ))
  have hP_line : IsLineWithEnds P_bd.U u₀ v₀ := GM14.isLine_of_isPathBetween hP_path huv₀
  have hPU_conn : IsPreconnected P_bd.U := by
    obtain ⟨γ, hγ_arc, hγ_range, _, _⟩ := hP_line.exists_arc
    exact hγ_range ▸ isPreconnected_range hγ_arc.1
  let im_h : S → ℝ := fun x => (h x).im
  have him_cont : ContinuousOn im_h P_bd.U :=
    (Complex.continuous_im.comp_continuousOn c.hc).mono hPU_D
  have him_conn : IsPreconnected (im_h '' P_bd.U) := hPU_conn.image im_h him_cont
  have htop_cb : (⟨parallelX k j, parallelY k j⟩ : ℂ) ∈ closedBall (0 : ℂ) 1 :=
    sphere_subset_closedBall ((mem_sphere_unit_iff _).mpr (parallelX_sq_add_parallelY_sq j))
  have hbot_cb : (⟨parallelX k j, -parallelY k j⟩ : ℂ) ∈ closedBall (0 : ℂ) 1 := by
    refine sphere_subset_closedBall ((mem_sphere_unit_iff _).mpr ?_)
    dsimp; rw [neg_sq]; exact parallelX_sq_add_parallelY_sq j
  have him_a : im_h a_j = parallelY k j := by
    change (h (g ⟨parallelX k j, parallelY k j⟩)).im = parallelY k j
    rw [c.hg htop_cb]
  have him_b : im_h b_j = -parallelY k j := by
    change (h (g ⟨parallelX k j, -parallelY k j⟩)).im = -parallelY k j
    rw [c.hg hbot_cb]
  have hy_pos : 0 < parallelY k j := parallelY_pos j
  have h0_mem : (0 : ℝ) ∈ im_h '' P_bd.U :=
    him_conn.ordConnected.out ⟨b_j, P_bd.V_subset_U hb_PV, him_b⟩
      ⟨a_j, P_bd.V_subset_U ha_PV, him_a⟩ ⟨by linarith, by linarith⟩
  obtain ⟨z, hz_PU, hz_im⟩ := h0_mem
  have hhz_sph : h z ∈ sphere (0 : ℂ) 1 := c.bd ▸ ⟨z, hPU_bd hz_PU, rfl⟩
  have hhz_re_sq : (h z).re ^ 2 = 1 := by
    have h1 := (mem_sphere_unit_iff (h z)).mp hhz_sph
    change (h z).im = 0 at hz_im
    nlinarith
  have hhz_eq : h z = ⟨-1, 0⟩ ∨ h z = ⟨1, 0⟩ := by
    have hre : (h z).re = -1 ∨ (h z).re = 1 := by
      have : ((h z).re + 1) * ((h z).re - 1) = 0 := by nlinarith
      rcases mul_eq_zero.mp this with h1 | h2
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    rcases hre with h1 | h2
    · exact Or.inl (Complex.ext h1 hz_im)
    · exact Or.inr (Complex.ext h2 hz_im)
  have hz_eq : z = v i_k ∨ z = v i_last := by
    have hgh : g (h z) = z := c.gh (hPU_D hz_PU)
    rcases hhz_eq with h1 | h2
    · exact Or.inl (by rw [← hgh, h1, hg_ik])
    · exact Or.inr (by rw [← hgh, h2, hg_ilast])
  have hz_X_H'V : z ∈ range v ∧ z ∈ H'.V := by
    rcases hz_eq with rfl | rfl
    · exact ⟨⟨i_k, rfl⟩, hv_H'V i_k⟩
    · exact ⟨⟨i_last, rfl⟩, hv_H'V i_last⟩
  have hz_PV : z ∈ P_bd.V :=
    (isSubdrawing_U_inter_V hP_sub) ▸ ⟨hz_PU, hz_X_H'V.2⟩
  have ha_mem : a_j ∈ P_bd.V ∩ range v :=
    ⟨ha_PV, ⟨⟨j.val, by omega⟩, (hg_a j).symm⟩⟩
  have hb_mem : b_j ∈ P_bd.V ∩ range v :=
    ⟨hb_PV, ⟨⟨2 * k - 2 - j.val, by omega⟩, (hg_b j).symm⟩⟩
  have hz_mem : z ∈ P_bd.V ∩ range v := ⟨hz_PV, hz_X_H'V.1⟩
  have hab_ne : a_j ≠ b_j := fun heq => by
    have := congrArg im_h heq
    linarith [him_a, him_b, hy_pos]
  have haz_ne : a_j ≠ z := fun heq => by
    have := congrArg im_h heq
    linarith [him_a, hz_im, hy_pos]
  have hbz_ne : b_j ≠ z := fun heq => by
    have := congrArg im_h heq
    linarith [him_b, hz_im, hy_pos]
  have hsub3 : ({a_j, b_j, z} : Set S) ⊆ P_bd.V ∩ range v := by
    rintro w (rfl | rfl | rfl)
    · exact ha_mem
    · exact hb_mem
    · exact hz_mem
  have hfin : (P_bd.V ∩ range v).Finite := P_bd.finite_V.subset inter_subset_left
  have hcard3 : ({a_j, b_j, z} : Set S).ncard = 3 := by
    rw [ncard_insert_of_notMem (by simp [hab_ne, haz_ne]),
      ncard_pair hbz_ne]
  have hle := ncard_le_ncard hsub3 hfin
  omega

/-- On the pinched closed disc boundary `subBd Δ = g '' (pinchVertHomeo k hk '' sphere 0 1)`,
the chord endpoints `List.ofFn a ++ (List.ofFn b).reverse` are listed in circular order. -/
theorem isListedInOrderOn_pinched_bd {S : Type w} [TopologicalSpace S] [T2Space S]
    {Λ : Set S} {h : S → ℂ} {g : ℂ → S}
    (c : IsChart (closure Λ) h g)
    {k : ℕ} (hk : 3 ≤ k) {v : Fin (2 * k) → S}
    (p_circ : Circle ≃ₜ ↥(subBd Λ))
    (hp_circ_v : ∀ i : Fin (2 * k), (p_circ (Circle.exp (parallelModelAngle k i.val))).val = v i)
    (hg_circ : ∀ w : Circle, g w = (p_circ w).val)
    {Δ : Set S} (hΔ_subBd : subBd Δ = g '' (pinchVertHomeo k hk '' sphere (0 : ℂ) 1)) :
    let a : Fin (k - 1) → S := fun j => v ⟨j.val, by omega⟩
    let b : Fin (k - 1) → S := fun j => v ⟨2 * k - 2 - j.val, by omega⟩
    (List.ofFn a ++ (List.ofFn b).reverse).Nodup ∧
      GM12.IsListedInOrderOn (subBd Δ) (List.ofFn a ++ (List.ofFn b).reverse) := by
  intro a b
  let Ψ := pinchVertHomeo k hk
  let idx : ℕ → Fin (2 * k) := fun m =>
    if hm : m < k - 1 then ⟨m, by omega⟩
    else if hm2 : m < 2 * (k - 1) then ⟨m + 1, by omega⟩
    else ⟨0, by omega⟩
  have hlist_get : ∀ (m : ℕ) (hm : m < (List.ofFn a ++ (List.ofFn b).reverse).length),
      (List.ofFn a ++ (List.ofFn b).reverse)[m]'hm = v (idx m) := by
    intro m hm
    have hlen : (List.ofFn a ++ (List.ofFn b).reverse).length = 2 * (k - 1) := by
      simp [two_mul]
    have hm_lt : m < 2 * (k - 1) := hlen ▸ hm
    by_cases hm1 : m < k - 1
    · rw [List.getElem_append_left (by simp [hm1])]
      simp [a, idx, hm1]
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_ofFn, List.getElem_reverse, List.getElem_ofFn, b, idx, hm1, hm_lt,
        ↓reduceDIte]
      congr 1
      ext
      dsimp
      omega
  -- Construct `Circle ≃ₜ ↥(subBd Δ)` via `w ↦ g (Ψ w)`.
  have hΨ_cb : MapsTo Ψ (closedBall (0 : ℂ) 1) (closedBall (0 : ℂ) 1) :=
    fun z hz => image_closedBall_pinchVertHomeo_subset k hk ⟨z, hz, rfl⟩
  let φ_map : Circle → ↥(subBd Δ) := fun w =>
    ⟨g (Ψ w), by
      rw [hΔ_subBd]
      exact ⟨Ψ w, ⟨w, mem_sphere_zero_iff_norm.mpr (Circle.norm_coe w), rfl⟩, rfl⟩⟩
  have hφ_cont : Continuous φ_map := by
    refine Continuous.subtype_mk ?_ _
    have h1 : Continuous (fun w : Circle => Ψ w) := Ψ.continuous.comp continuous_subtypeVal
    have h2 : ∀ w : Circle, Ψ w ∈ closedBall (0 : ℂ) 1 :=
      fun w => hΨ_cb (sphere_subset_closedBall (mem_sphere_zero_iff_norm.mpr (Circle.norm_coe w)))
    exact c.gc.comp_continuous h1 h2
  have hφ_bij : Function.Bijective φ_map := by
    refine ⟨fun w₁ w₂ heq => ?_, fun ⟨y, hy⟩ => ?_⟩
    · have h1 := congrArg Subtype.val heq
      have hw₁_cb : Ψ w₁ ∈ closedBall (0 : ℂ) 1 :=
        hΨ_cb (sphere_subset_closedBall (mem_sphere_zero_iff_norm.mpr (Circle.norm_coe w₁)))
      have hw₂_cb : Ψ w₂ ∈ closedBall (0 : ℂ) 1 :=
        hΨ_cb (sphere_subset_closedBall (mem_sphere_zero_iff_norm.mpr (Circle.norm_coe w₂)))
      exact Subtype.ext (Ψ.injective (c.injOn hw₁_cb hw₂_cb h1))
    · rw [hΔ_subBd] at hy
      obtain ⟨_, ⟨z, hz_sph, rfl⟩, rfl⟩ := hy
      exact ⟨⟨z, hz_sph⟩, Subtype.ext rfl⟩
  let f_Δ : Circle ≃ₜ ↥(subBd Δ) :=
    hφ_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective φ_map hφ_bij)
  have hf_Δ_val : ∀ w : Circle, (f_Δ w).val = g (Ψ w) := fun _ => rfl
  have hk1 : 1 ≤ k := by omega
  let t_ab : ℕ → ℝ := fun m =>
    if m < k - 1 then parallelModelAngle k m
    else if m < 2 * (k - 1) then parallelModelAngle k (m + 1)
    else parallelModelAngle k 0 + 2 * Real.pi + (m : ℝ)
  have ht_mono : StrictMono t_ab := by
    have hmono₀ := strictMono_parallelModelAngle hk1
    have hbd₀ := parallelModelAngle_lt_add_two_pi hk1
    intro m₁ m₂ hm
    dsimp [t_ab]
    split_ifs with h1 h2 h3 h4 h5 <;> try omega
    · exact hmono₀ hm
    · exact hmono₀ (by omega)
    · have := hbd₀ m₁ (by omega)
      linarith
    · exact hmono₀ (by omega)
    · have := hbd₀ (m₁ + 1) (by omega)
      linarith
    · have : (m₁ : ℝ) < (m₂ : ℝ) := Nat.cast_lt.mpr hm
      linarith
  have ht_bd : ∀ m < (List.ofFn a ++ (List.ofFn b).reverse).length,
      t_ab m < t_ab 0 + 2 * Real.pi := by
    intro m hm
    have hlen : (List.ofFn a ++ (List.ofFn b).reverse).length = 2 * (k - 1) := by
      simp [two_mul]
    have hm_lt : m < 2 * (k - 1) := hlen ▸ hm
    have ht0 : t_ab 0 = parallelModelAngle k 0 := by
      dsimp [t_ab]; rw [ite_eq_left (by omega)]
    rw [ht0]
    dsimp [t_ab]
    split_ifs with h1
    · exact parallelModelAngle_lt_add_two_pi hk1 m (by omega)
    · exact parallelModelAngle_lt_add_two_pi hk1 (m + 1) (by omega)
  have ht_val : ∀ (m : ℕ) (hm : m < (List.ofFn a ++ (List.ofFn b).reverse).length),
      (f_Δ (Circle.exp (t_ab m))).val = (List.ofFn a ++ (List.ofFn b).reverse)[m]'hm := by
    intro m hm
    rw [hlist_get m hm, hf_Δ_val]
    have hlen : (List.ofFn a ++ (List.ofFn b).reverse).length = 2 * (k - 1) := by
      simp [two_mul]
    have hm_lt : m < 2 * (k - 1) := hlen ▸ hm
    by_cases hm1 : m < k - 1
    · have ht_m : t_ab m = parallelModelAngle k m := by
        dsimp [t_ab]; rw [ite_eq_left hm1]
      have hidx_m : idx m = ⟨m, by omega⟩ := by
        dsimp [idx]; rw [dite_eq_left hm1]
      rw [ht_m, hidx_m]
      let j : Fin (k - 1) := ⟨m, hm1⟩
      have hexp : (Circle.exp (parallelModelAngle k j.val) : ℂ) = ⟨parallelX k j, parallelY k j⟩ :=
        circle_exp_parallelModelAngle_top j
      have hΨ_fix : Ψ (Circle.exp (parallelModelAngle k j.val)) =
          Circle.exp (parallelModelAngle k j.val) := by
        rw [hexp]
        exact pinchVertHomeo_apply_of_re_eq hk j rfl
      change g (Ψ (Circle.exp (parallelModelAngle k j.val))) = v ⟨j.val, by omega⟩
      rw [hΨ_fix, hg_circ]
      exact hp_circ_v ⟨j.val, by omega⟩
    · have ht_m : t_ab m = parallelModelAngle k (m + 1) := by
        dsimp [t_ab]; rw [ite_eq_right hm1, ite_eq_left hm_lt]
      have hidx_m : idx m = ⟨m + 1, by omega⟩ := by
        dsimp [idx]; rw [dite_eq_right hm1, dite_eq_left hm_lt]
      rw [ht_m, hidx_m]
      let j : Fin (k - 1) := ⟨2 * k - 3 - m, by omega⟩
      have hj_sub : 2 * k - 2 - j.val = m + 1 := by dsimp [j]; omega
      have hexp : (Circle.exp (parallelModelAngle k (m + 1)) : ℂ) =
          ⟨parallelX k j, -parallelY k j⟩ := by
        rw [← hj_sub]
        exact circle_exp_parallelModelAngle_bot j
      have hΨ_fix : Ψ (Circle.exp (parallelModelAngle k (m + 1))) =
          Circle.exp (parallelModelAngle k (m + 1)) := by
        rw [hexp]
        exact pinchVertHomeo_apply_of_re_eq hk j rfl
      change g (Ψ (Circle.exp (parallelModelAngle k (m + 1)))) = v ⟨m + 1, by omega⟩
      rw [hΨ_fix, hg_circ]
      exact hp_circ_v ⟨m + 1, by omega⟩
  have hOrd : GM12.IsListedInOrderOn (subBd Δ) (List.ofFn a ++ (List.ofFn b).reverse) :=
    ⟨f_Δ, t_ab, ht_mono, ht_bd, ht_val⟩
  -- Deduce `Nodup` from `ht_val` and injectivity on `[t_ab 0, t_ab 0 + 2π)`.
  have hNodup : (List.ofFn a ++ (List.ofFn b).reverse).Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro ⟨m₁, hm₁⟩ ⟨m₂, hm₂⟩ heq
    apply Fin.ext
    dsimp at heq
    rw [← ht_val m₁ hm₁, ← ht_val m₂ hm₂] at heq
    have h_exp : Circle.exp (t_ab m₁) = Circle.exp (t_ab m₂) :=
      f_Δ.injective (Subtype.ext heq)
    have h_t_eq : t_ab m₁ = t_ab m₂ :=
      eq_of_circle_exp_eq_of_mem_Ico
        ⟨ht_mono.monotone (Nat.zero_le m₁), ht_bd m₁ hm₁⟩
        ⟨ht_mono.monotone (Nat.zero_le m₂), ht_bd m₂ hm₂⟩ h_exp
    exact ht_mono.injective h_t_eq
  exact ⟨hNodup, hOrd⟩

theorem leftSphereArc_subset_sphere (r : ℝ) : leftSphereArc r ⊆ sphere (0 : ℂ) 1 :=
  fun _ hz => hz.1

theorem rightSphereArc_subset_sphere (r : ℝ) : rightSphereArc r ⊆ sphere (0 : ℂ) 1 :=
  fun _ hz => hz.1

theorem vertChord_subset_closedBall (r : ℝ) : vertChord r ⊆ closedBall (0 : ℂ) 1 :=
  fun _ hz => hz.1

theorem leftSphereArc_inter_vertChord {r y : ℝ} (hry : r ^ 2 + y ^ 2 = 1) :
    leftSphereArc r ∩ vertChord r = {⟨r, y⟩, ⟨r, -y⟩} := by
  ext z
  simp only [mem_inter_iff, leftSphereArc, vertChord, mem_ofPred_eq,
    mem_sphere_unit_iff, mem_closedBall_unit_iff, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨⟨hsph, _⟩, ⟨_, rfl⟩⟩
    have him : z.im ^ 2 = y ^ 2 := by linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp him with h | h
    · left; exact Complex.ext rfl h
    · right; exact Complex.ext rfl h
  · rintro (rfl | rfl)
    · exact ⟨⟨by linarith, le_rfl⟩, ⟨by linarith, rfl⟩⟩
    · exact ⟨⟨by dsimp; linarith, le_rfl⟩, ⟨by dsimp; linarith, rfl⟩⟩

theorem rightSphereArc_inter_vertChord {r y : ℝ} (hry : r ^ 2 + y ^ 2 = 1) :
    rightSphereArc r ∩ vertChord r = {⟨r, y⟩, ⟨r, -y⟩} := by
  ext z
  simp only [mem_inter_iff, rightSphereArc, vertChord, mem_ofPred_eq,
    mem_sphere_unit_iff, mem_closedBall_unit_iff, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨⟨hsph, _⟩, ⟨_, rfl⟩⟩
    have him : z.im ^ 2 = y ^ 2 := by linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp him with h | h
    · left; exact Complex.ext rfl h
    · right; exact Complex.ext rfl h
  · rintro (rfl | rfl)
    · exact ⟨⟨by linarith, le_rfl⟩, ⟨by linarith, rfl⟩⟩
    · exact ⟨⟨by dsimp; linarith, le_rfl⟩, ⟨by dsimp; linarith, rfl⟩⟩

theorem leftSphereArcMap_zero (θ₀ : ℝ) :
    leftSphereArcMap θ₀ 0 = (Circle.exp θ₀ : ℂ) := by
  unfold leftSphereArcMap
  simp

theorem leftSphereArcMap_one (θ₀ : ℝ) :
    leftSphereArcMap θ₀ 1 = (Circle.exp (2 * Real.pi - θ₀) : ℂ) := by
  unfold leftSphereArcMap
  congr 2
  push_cast
  ring

theorem rightSphereArcMap_zero (θ₀ : ℝ) :
    rightSphereArcMap θ₀ 0 = (Circle.exp (2 * Real.pi - θ₀) : ℂ) := by
  unfold rightSphereArcMap
  simp

theorem rightSphereArcMap_one (θ₀ : ℝ) :
    rightSphereArcMap θ₀ 1 = (Circle.exp θ₀ : ℂ) := by
  unfold rightSphereArcMap
  have h : (2 * Real.pi - θ₀) + 2 * θ₀ * ((1 : unitInterval) : ℝ) = θ₀ + 2 * Real.pi := by
    push_cast; ring
  rw [h, Circle.exp_add, Circle.exp_two_pi, mul_one]

/-- `subBd r₁ = g '' leftSphereArc x_last ∪ L j_last` is an `O`-arc, and any four vertices
`w₁, w₂, w₃, w₄ ∈ H.V ∩ subBd Λ` appearing in circular order between `v ⟨k - 2, _⟩` and
`v ⟨k, _⟩` on `subBd Λ` occur in circuit order on `H'.interSet (subBd r₁)`. -/
theorem occurInCircuitOrder_leftCap {S : Type w} [TopologicalSpace S] [T2Space S]
    {H H' : Drawing S} {Λ r₁ : Set S} {h : S → ℂ} {g : ℂ → S}
    (c : IsChart (closure Λ) h g)
    {k : ℕ} (hk : 3 ≤ k) {v : Fin (2 * k) → S}
    (p_circ : Circle ≃ₜ ↥(subBd Λ))
    (hp_circ_v : ∀ i : Fin (2 * k), (p_circ (Circle.exp (parallelModelAngle k i.val))).val = v i)
    (hg_circ : ∀ w : Circle, g w = (p_circ w).val)
    (hSub_H : H.IsSubdrawing H')
    (hr₁_bd : subBd r₁ =
      g '' leftSphereArc (parallelX k ⟨k - 2, by omega⟩) ∪
        g '' vertChord (parallelX k ⟨k - 2, by omega⟩)) :
    IsOArc (subBd r₁) ∧
      ((H'.interSet (subBd r₁)).U = subBd r₁ →
       ∀ w₁ w₂ w₃ w₄ : S,
        w₁ ∈ H.V ∩ subBd Λ → w₂ ∈ H.V ∩ subBd Λ →
        w₃ ∈ H.V ∩ subBd Λ → w₄ ∈ H.V ∩ subBd Λ →
        GM12.IsListedInOrderOn (subBd Λ)
          (List.ofFn (fun j : Fin (k - 1) => v ⟨j.val, by omega⟩) ++ [w₁, w₂, w₃, w₄] ++
            List.ofFn (fun j : Fin k => v ⟨k + j.val, by omega⟩)) →
        w₁ ∈ (H'.interSet (subBd r₁)).V ∧ w₂ ∈ (H'.interSet (subBd r₁)).V ∧
        w₃ ∈ (H'.interSet (subBd r₁)).V ∧ w₄ ∈ (H'.interSet (subBd r₁)).V ∧
        OccurInCircuitOrder (H'.interSet (subBd r₁)) w₁ w₂ w₃ w₄) := by
  have hk1 : 1 ≤ k := by omega
  let j_last : Fin (k - 1) := ⟨k - 2, by omega⟩
  let θ_last : ℝ := parallelModelAngle k j_last.val
  obtain ⟨hθ_last_pos, hθ_last_pi⟩ := parallelModelAngle_mem_Ioo_pi j_last.isLt
  let x_last : ℝ := parallelX k j_last
  let y_last : ℝ := parallelY k j_last
  let a_last : S := g ⟨x_last, y_last⟩
  let b_last : S := g ⟨x_last, -y_last⟩
  let a₁ : unitInterval → S := g ∘ leftSphereArcMap θ_last
  have hArc_left : IsArcMap (leftSphereArcMap θ_last) :=
    isArcMap_leftSphereArcMap hθ_last_pos hθ_last_pi
  have hRange_left : range (leftSphereArcMap θ_last) = leftSphereArc x_last :=
    range_leftSphereArcMap hθ_last_pos hθ_last_pi
  have hLeft_cb : leftSphereArc x_last ⊆ closedBall (0 : ℂ) 1 :=
    (leftSphereArc_subset_sphere x_last).trans sphere_subset_closedBall
  have hmaps_left : ∀ t : unitInterval,
      leftSphereArcMap θ_last t ∈ closedBall (0 : ℂ) 1 :=
    fun t => hLeft_cb (hRange_left ▸ ⟨t, rfl⟩)
  have ha₁_arc : IsArcMap a₁ := by
    refine ⟨c.gc.comp_continuous hArc_left.1 hmaps_left, fun t₁ t₂ heq => ?_⟩
    exact hArc_left.2 (c.injOn (hmaps_left t₁) (hmaps_left t₂) heq)
  have ha₁_range : range a₁ = g '' leftSphereArc x_last := by
    rw [range_comp, hRange_left]
  have ha₁_0 : a₁ 0 = a_last := by
    change g (leftSphereArcMap θ_last 0) = a_last
    rw [leftSphereArcMap_zero]
    exact congrArg g (circle_exp_parallelModelAngle_top j_last)
  have ha₁_1 : a₁ 1 = b_last := by
    change g (leftSphereArcMap θ_last 1) = b_last
    rw [leftSphereArcMap_one, ← parallelModelAngle_partner j_last.isLt]
    exact congrArg g (circle_exp_parallelModelAngle_bot j_last)
  have hL_line : IsLineWithEnds (g '' vertChord x_last) a_last b_last :=
    (isLineWithEnds_image_vertChord c (parallelX_sq_add_parallelY_sq j_last)
        (parallelY_pos j_last)).1
  obtain ⟨a₂, ha₂_arc, ha₂_range, ha₂_0, ha₂_1⟩ := hL_line.exists_arc
  have hinter_arcs : range a₁ ∩ range a₂ = {a_last, b_last} := by
    rw [ha₁_range, ha₂_range, ← c.g_inter hLeft_cb (vertChord_subset_closedBall x_last),
      leftSphereArc_inter_vertChord (parallelX_sq_add_parallelY_sq j_last), image_pair]
  have h01 : ∀ s t, a₁ s = a₂ t → (s = 0 ∧ t = 0) ∨ (s = 1 ∧ t = 1) := by
    intro s t hst
    have hmem : a₁ s ∈ range a₁ ∩ range a₂ := ⟨⟨s, rfl⟩, ⟨t, hst.symm⟩⟩
    rw [hinter_arcs] at hmem
    rcases hmem with h_eq | h_eq
    · left
      have hs : s = 0 := ha₁_arc.2 (h_eq.trans ha₁_0.symm)
      have ht : t = 0 := ha₂_arc.2 (hst.symm.trans (h_eq.trans ha₂_0.symm))
      exact ⟨hs, ht⟩
    · right
      have hs : s = 1 := ha₁_arc.2 (h_eq.trans ha₁_1.symm)
      have ht : t = 1 := ha₂_arc.2 (hst.symm.trans (h_eq.trans ha₂_1.symm))
      exact ⟨hs, ht⟩
  have hsubBd_union : subBd r₁ = range a₁ ∪ range a₂ := by
    rw [hr₁_bd, ha₁_range, ha₂_range]
  have htwo := oArc_and_occurInCircuitOrder_of_two_arcs ha₁_arc ha₂_arc
    (ha₁_0.trans ha₂_0.symm) (ha₁_1.trans ha₂_1.symm) h01
  refine ⟨hsubBd_union ▸ htwo.1, fun hU_r₁ w₁ w₂ w₃ w₄ hw₁ hw₂ hw₃ hw₄ hl₁_ord => ?_⟩
  let A_list := List.ofFn (fun j : Fin (k - 1) => v ⟨j.val, by omega⟩)
  let B_list := List.ofFn (fun j : Fin k => v ⟨k + j.val, by omega⟩)
  set l₁ := A_list ++ [w₁, w₂, w₃, w₄] ++ B_list
  have hlen_A : A_list.length = k - 1 := List.length_ofFn
  have hlen_B : B_list.length = k := List.length_ofFn
  have hlen_l₁ : l₁.length = 2 * k + 3 := by
    simp [l₁, A_list, B_list]; omega
  have hl₁_0 : (p_circ (Circle.exp (parallelModelAngle k 0))).val = l₁[0]'(by omega) := by
    have hget0 : l₁[0]'(by omega) = v ⟨0, by omega⟩ := by
      dsimp [l₁]
      rw [List.getElem_append_left (by simp [A_list]),
        List.getElem_append_left (by simp [A_list]; omega)]
      simp [A_list]
    rw [hget0]
    exact hp_circ_v ⟨0, by omega⟩
  have hl₁_1 : (p_circ (Circle.exp (parallelModelAngle k 1))).val = l₁[1]'(by omega) := by
    have hget1 : l₁[1]'(by omega) = v ⟨1, by omega⟩ := by
      dsimp [l₁]
      rw [List.getElem_append_left (by simp [A_list]),
        List.getElem_append_left (by simp [A_list]; omega)]
      simp [A_list]
    rw [hget1]
    exact hp_circ_v ⟨1, by omega⟩
  have hl₁_kp3 : (p_circ (Circle.exp (parallelModelAngle k k))).val = l₁[k + 3]'(by omega) := by
    have hget : l₁[k + 3]'(by omega) = v ⟨k, by omega⟩ := by
      dsimp [l₁]
      rw [List.getElem_append_right (by simp [A_list]; omega)]
      have hlen_AW : (A_list ++ [w₁, w₂, w₃, w₄]).length = k + 3 := by simp [A_list]; omega
      simp only [hlen_AW, Nat.sub_self, B_list, List.getElem_ofFn, add_zero]
    rw [hget]
    exact hp_circ_v ⟨k, by omega⟩
  obtain ⟨θ, hθ_mono, hθ_0, hθ_bd, hθ_val, hθ_uniq⟩ :=
    exists_increasing_angles_of_isListedInOrderOn p_circ (l := l₁) hl₁_ord
      (idx₂ := k + 3) (by omega) (by omega)
      (strictMono_parallelModelAngle hk1 Nat.zero_lt_one)
      (strictMono_parallelModelAngle hk1 (by omega : 1 < k))
      (parallelModelAngle_lt_add_two_pi hk1 k (by omega))
      hl₁_0 hl₁_1 hl₁_kp3
  have hmodel_Ico : ∀ m < 2 * k,
      parallelModelAngle k m ∈ Ico (parallelModelAngle k 0)
          (parallelModelAngle k 0 + 2 * Real.pi) :=
    fun m hm => ⟨(strictMono_parallelModelAngle hk1).monotone (Nat.zero_le m),
      parallelModelAngle_lt_add_two_pi hk1 m hm⟩
  have hθ_km2 : θ (k - 2) = parallelModelAngle k (k - 2) := by
    have hget : l₁[k - 2]'(by omega) = v ⟨k - 2, by omega⟩ := by
      dsimp [l₁]
      rw [List.getElem_append_left (by simp [A_list]; omega),
        List.getElem_append_left (by simp [A_list]; omega)]
      simp [A_list]
    exact hθ_uniq (k - 2) (by omega) (parallelModelAngle k (k - 2)) (hmodel_Ico (k - 2) (by omega))
      ((hp_circ_v ⟨k - 2, by omega⟩).trans hget.symm)
  have hθ_kp3 : θ (k + 3) = parallelModelAngle k k :=
    hθ_uniq (k + 3) (by omega) (parallelModelAngle k k) (hmodel_Ico k (by omega)) hl₁_kp3
  have hget_w : l₁[k - 1]'(by omega) = w₁ ∧ l₁[k]'(by omega) = w₂ ∧
      l₁[k + 1]'(by omega) = w₃ ∧ l₁[k + 2]'(by omega) = w₄ := by
    have h_elem : ∀ (i m : ℕ) (hi : i < l₁.length) (hm : m < 4),
        i = k - 1 + m → l₁[i]'hi = [w₁, w₂, w₃, w₄][m]'hm := by
      rintro _ m hi hm rfl
      dsimp [l₁]
      rw [List.getElem_append_left (by simp [A_list]; omega),
        List.getElem_append_right (by simp [A_list])]
      simp only [hlen_A, Nat.add_sub_cancel_left]
    exact ⟨h_elem (k - 1) 0 (by omega) (by omega) (by omega),
      h_elem k 1 (by omega) (by omega) (by omega),
      h_elem (k + 1) 2 (by omega) (by omega) (by omega),
      h_elem (k + 2) 3 (by omega) (by omega) (by omega)⟩
  have hlt1 : parallelModelAngle k (k - 2) < θ (k - 1) :=
    hθ_km2 ▸ hθ_mono (by omega : k - 2 < k - 1)
  have hlt2 : θ (k - 1) < θ k := hθ_mono (by omega)
  have hlt3 : θ k < θ (k + 1) := hθ_mono (by omega)
  have hlt4 : θ (k + 1) < θ (k + 2) := hθ_mono (by omega)
  have hlt5 : θ (k + 2) < parallelModelAngle k k :=
    hθ_kp3 ▸ hθ_mono (by omega : k + 2 < k + 3)
  have h_partner_k : parallelModelAngle k k = 2 * Real.pi - θ_last := by
    have h := parallelModelAngle_partner j_last.isLt
    have hsub : 2 * k - 2 - j_last.val = k := by dsimp [j_last]; omega
    rwa [hsub] at h
  let Δθ : ℝ := 2 * Real.pi - 2 * θ_last
  have hΔθ_eq : Δθ = parallelModelAngle k k - parallelModelAngle k (k - 2) := by
    dsimp [Δθ, θ_last, j_last]
    linarith [h_partner_k]
  have hΔθ_pos : 0 < Δθ := by
    rw [hΔθ_eq]; linarith
  let s₁_r : ℝ := (θ (k - 1) - θ_last) / Δθ
  let s₂_r : ℝ := (θ k - θ_last) / Δθ
  let s₃_r : ℝ := (θ (k + 1) - θ_last) / Δθ
  let s₄_r : ℝ := (θ (k + 2) - θ_last) / Δθ
  have hs_ord : 0 < s₁_r ∧ s₁_r < s₂_r ∧ s₂_r < s₃_r ∧ s₃_r < s₄_r ∧ s₄_r < 1 :=
    ⟨div_pos (by dsimp [θ_last, j_last]; linarith) hΔθ_pos,
     div_lt_div_of_pos_right (by linarith) hΔθ_pos,
     div_lt_div_of_pos_right (by linarith) hΔθ_pos,
     div_lt_div_of_pos_right (by linarith) hΔθ_pos,
     (div_lt_one hΔθ_pos).mpr (by rw [hΔθ_eq]; dsimp [θ_last, j_last]; linarith)⟩
  let s₁ : unitInterval := ⟨s₁_r, ⟨hs_ord.1.le, by linarith [hs_ord.2.1, hs_ord.2.2.1,
      hs_ord.2.2.2.1, hs_ord.2.2.2.2]⟩⟩
  let s₂ : unitInterval := ⟨s₂_r, ⟨by linarith [hs_ord.1, hs_ord.2.1],
      by linarith [hs_ord.2.2.1, hs_ord.2.2.2.1, hs_ord.2.2.2.2]⟩⟩
  let s₃ : unitInterval := ⟨s₃_r, ⟨by linarith [hs_ord.1, hs_ord.2.1, hs_ord.2.2.1],
      by linarith [hs_ord.2.2.2.1, hs_ord.2.2.2.2]⟩⟩
  let s₄ : unitInterval := ⟨s₄_r, ⟨by linarith [hs_ord.1, hs_ord.2.1, hs_ord.2.2.1, hs_ord.2.2.2.1],
      hs_ord.2.2.2.2.le⟩⟩
  have ha₁_apply : ∀ (m : ℕ) (hm : m < l₁.length) (s : unitInterval),
      (s : ℝ) = (θ m - θ_last) / Δθ → a₁ s = l₁[m]'hm := by
    intro m hm s hs
    change g (Circle.exp (θ_last + Δθ * (s : ℝ))) = l₁[m]'hm
    rw [hs]
    have h_angle : θ_last + Δθ * ((θ m - θ_last) / Δθ) = θ m := by
      rw [mul_div_cancel₀ _ (ne_of_gt hΔθ_pos)]
      ring
    rw [h_angle, hg_circ, hθ_val m hm]
  have hs₁_val : a₁ s₁ = w₁ := (ha₁_apply (k - 1) (by omega) s₁ rfl).trans hget_w.1
  have hs₂_val : a₁ s₂ = w₂ := (ha₁_apply k (by omega) s₂ rfl).trans hget_w.2.1
  have hs₃_val : a₁ s₃ = w₃ := (ha₁_apply (k + 1) (by omega) s₃ rfl).trans hget_w.2.2.1
  have hs₄_val : a₁ s₄ = w₄ := (ha₁_apply (k + 2) (by omega) s₄ rfl).trans hget_w.2.2.2
  have hcl_r₁ : IsClosed (subBd r₁) := isClosed_closure.inter isClosed_closure
  have hw_V : ∀ {w : S} {s : unitInterval}, w ∈ H.V ∩ subBd Λ → a₁ s = w →
      w ∈ (H'.interSet (subBd r₁)).V := by
    intro w s hw has
    rw [interSet_V_of_isClosed H' hcl_r₁]
    refine ⟨hSub_H.1 hw.1, ?_⟩
    rw [hsubBd_union]
    exact Or.inl ⟨s, has⟩
  refine ⟨hw_V hw₁ hs₁_val, hw_V hw₂ hs₂_val, hw_V hw₃ hs₃_val, hw_V hw₄ hs₄_val, ?_⟩
  rw [← hs₁_val, ← hs₂_val, ← hs₃_val, ← hs₄_val]
  exact htwo.2 (hU_r₁.trans hsubBd_union)
    (show s₁ < s₂ from hs_ord.2.1)
    (show s₂ < s₃ from hs_ord.2.2.1)
    (show s₃ < s₄ from hs_ord.2.2.2.1)

/-- `subBd r₂ = g '' rightSphereArc x_first ∪ L 0` is an `O`-arc, and any four vertices
`u₁, u₂, u₃, u₄ ∈ H.V ∩ subBd Λ` appearing in circular order after `v ⟨2 * k - 2, _⟩` on `subBd Λ`
occur in circuit order on `H'.interSet (subBd r₂)`. -/
theorem occurInCircuitOrder_rightCap {S : Type w} [TopologicalSpace S] [T2Space S]
    {H H' : Drawing S} {Λ r₂ : Set S} {h : S → ℂ} {g : ℂ → S}
    (c : IsChart (closure Λ) h g)
    {k : ℕ} (hk : 3 ≤ k) {v : Fin (2 * k) → S}
    (p_circ : Circle ≃ₜ ↥(subBd Λ))
    (hp_circ_v : ∀ i : Fin (2 * k), (p_circ (Circle.exp (parallelModelAngle k i.val))).val = v i)
    (hg_circ : ∀ w : Circle, g w = (p_circ w).val)
    (hSub_H : H.IsSubdrawing H')
    (hr₂_bd : subBd r₂ =
      g '' rightSphereArc (parallelX k ⟨0, by omega⟩) ∪
        g '' vertChord (parallelX k ⟨0, by omega⟩)) :
    IsOArc (subBd r₂) ∧
      ((H'.interSet (subBd r₂)).U = subBd r₂ →
       ∀ u₁ u₂ u₃ u₄ : S,
        u₁ ∈ H.V ∩ subBd Λ → u₂ ∈ H.V ∩ subBd Λ →
        u₃ ∈ H.V ∩ subBd Λ → u₄ ∈ H.V ∩ subBd Λ →
        GM12.IsListedInOrderOn (subBd Λ)
          (List.ofFn (fun j : Fin (2 * k - 1) => v ⟨j.val, by omega⟩) ++ [u₁, u₂, u₃, u₄]) →
        u₁ ∈ (H'.interSet (subBd r₂)).V ∧ u₂ ∈ (H'.interSet (subBd r₂)).V ∧
        u₃ ∈ (H'.interSet (subBd r₂)).V ∧ u₄ ∈ (H'.interSet (subBd r₂)).V ∧
        OccurInCircuitOrder (H'.interSet (subBd r₂)) u₁ u₂ u₃ u₄) := by
  have hk1 : 1 ≤ k := by omega
  let j_first : Fin (k - 1) := ⟨0, by omega⟩
  let θ_first : ℝ := parallelModelAngle k j_first.val
  obtain ⟨hθ_first_pos, hθ_first_pi⟩ := parallelModelAngle_mem_Ioo_pi j_first.isLt
  let x_first : ℝ := parallelX k j_first
  let y_first : ℝ := parallelY k j_first
  let a_first : S := g ⟨x_first, y_first⟩
  let b_first : S := g ⟨x_first, -y_first⟩
  let a₁ : unitInterval → S := g ∘ rightSphereArcMap θ_first
  have hArc_right : IsArcMap (rightSphereArcMap θ_first) :=
    isArcMap_rightSphereArcMap hθ_first_pos hθ_first_pi
  have hRange_right : range (rightSphereArcMap θ_first) = rightSphereArc x_first :=
    range_rightSphereArcMap hθ_first_pos hθ_first_pi
  have hRight_cb : rightSphereArc x_first ⊆ closedBall (0 : ℂ) 1 :=
    (rightSphereArc_subset_sphere x_first).trans sphere_subset_closedBall
  have hmaps_right : ∀ t : unitInterval,
      rightSphereArcMap θ_first t ∈ closedBall (0 : ℂ) 1 :=
    fun t => hRight_cb (hRange_right ▸ ⟨t, rfl⟩)
  have ha₁_arc : IsArcMap a₁ := by
    refine ⟨c.gc.comp_continuous hArc_right.1 hmaps_right, fun t₁ t₂ heq => ?_⟩
    exact hArc_right.2 (c.injOn (hmaps_right t₁) (hmaps_right t₂) heq)
  have ha₁_range : range a₁ = g '' rightSphereArc x_first := by
    rw [range_comp, hRange_right]
  have ha₁_0 : a₁ 0 = b_first := by
    change g (rightSphereArcMap θ_first 0) = b_first
    rw [rightSphereArcMap_zero, ← parallelModelAngle_partner j_first.isLt]
    exact congrArg g (circle_exp_parallelModelAngle_bot j_first)
  have ha₁_1 : a₁ 1 = a_first := by
    change g (rightSphereArcMap θ_first 1) = a_first
    rw [rightSphereArcMap_one]
    exact congrArg g (circle_exp_parallelModelAngle_top j_first)
  have hL_line : IsLineWithEnds (g '' vertChord x_first) b_first a_first :=
    ((isLineWithEnds_image_vertChord c (parallelX_sq_add_parallelY_sq j_first)
        (parallelY_pos j_first)).1).symm
  obtain ⟨a₂, ha₂_arc, ha₂_range, ha₂_0, ha₂_1⟩ := hL_line.exists_arc
  have hinter_arcs : range a₁ ∩ range a₂ = {b_first, a_first} := by
    rw [ha₁_range, ha₂_range, ← c.g_inter hRight_cb (vertChord_subset_closedBall x_first),
      rightSphereArc_inter_vertChord (parallelX_sq_add_parallelY_sq j_first), image_pair,
      pair_comm]
  have h01 : ∀ s t, a₁ s = a₂ t → (s = 0 ∧ t = 0) ∨ (s = 1 ∧ t = 1) := by
    intro s t hst
    have hmem : a₁ s ∈ range a₁ ∩ range a₂ := ⟨⟨s, rfl⟩, ⟨t, hst.symm⟩⟩
    rw [hinter_arcs] at hmem
    rcases hmem with h_eq | h_eq
    · left
      have hs : s = 0 := ha₁_arc.2 (h_eq.trans ha₁_0.symm)
      have ht : t = 0 := ha₂_arc.2 (hst.symm.trans (h_eq.trans ha₂_0.symm))
      exact ⟨hs, ht⟩
    · right
      have hs : s = 1 := ha₁_arc.2 (h_eq.trans ha₁_1.symm)
      have ht : t = 1 := ha₂_arc.2 (hst.symm.trans (h_eq.trans ha₂_1.symm))
      exact ⟨hs, ht⟩
  have hsubBd_union : subBd r₂ = range a₁ ∪ range a₂ := by
    rw [hr₂_bd, ha₁_range, ha₂_range]
  have htwo := oArc_and_occurInCircuitOrder_of_two_arcs ha₁_arc ha₂_arc
    (ha₁_0.trans ha₂_0.symm) (ha₁_1.trans ha₂_1.symm) h01
  refine ⟨hsubBd_union ▸ htwo.1, fun hU_r₂ u₁ u₂ u₃ u₄ hu₁ hu₂ hu₃ hu₄ hl₂_ord => ?_⟩
  let A_list := List.ofFn (fun j : Fin (2 * k - 1) => v ⟨j.val, by omega⟩)
  set l₂ := A_list ++ [u₁, u₂, u₃, u₄]
  have hlen_A : A_list.length = 2 * k - 1 := List.length_ofFn
  have hlen_l₂ : l₂.length = 2 * k + 3 := by
    simp [l₂, A_list]; omega
  have hl₂_0 : (p_circ (Circle.exp (parallelModelAngle k 0))).val = l₂[0]'(by omega) := by
    have hget0 : l₂[0]'(by omega) = v ⟨0, by omega⟩ := by
      dsimp [l₂]
      rw [List.getElem_append_left (by simp [A_list]; omega)]
      simp [A_list]
    rw [hget0]
    exact hp_circ_v ⟨0, by omega⟩
  have hl₂_1 : (p_circ (Circle.exp (parallelModelAngle k 1))).val = l₂[1]'(by omega) := by
    have hget1 : l₂[1]'(by omega) = v ⟨1, by omega⟩ := by
      dsimp [l₂]
      rw [List.getElem_append_left (by simp [A_list]; omega)]
      simp [A_list]
    rw [hget1]
    exact hp_circ_v ⟨1, by omega⟩
  have hl₂_2 : (p_circ (Circle.exp (parallelModelAngle k 2))).val = l₂[2]'(by omega) := by
    have hget2 : l₂[2]'(by omega) = v ⟨2, by omega⟩ := by
      dsimp [l₂]
      rw [List.getElem_append_left (by simp [A_list]; omega)]
      simp [A_list]
    rw [hget2]
    exact hp_circ_v ⟨2, by omega⟩
  obtain ⟨θ, hθ_mono, hθ_0, hθ_bd, hθ_val, hθ_uniq⟩ :=
    exists_increasing_angles_of_isListedInOrderOn p_circ (l := l₂) hl₂_ord
      (idx₂ := 2) (by omega) (by omega)
      (strictMono_parallelModelAngle hk1 Nat.zero_lt_one)
      (strictMono_parallelModelAngle hk1 (by omega : 1 < 2))
      (parallelModelAngle_lt_add_two_pi hk1 2 (by omega))
      hl₂_0 hl₂_1 hl₂_2
  have hmodel_Ico : ∀ m < 2 * k,
      parallelModelAngle k m ∈ Ico (parallelModelAngle k 0)
          (parallelModelAngle k 0 + 2 * Real.pi) :=
    fun m hm => ⟨(strictMono_parallelModelAngle hk1).monotone (Nat.zero_le m),
      parallelModelAngle_lt_add_two_pi hk1 m hm⟩
  have hθ_2km2 : θ (2 * k - 2) = parallelModelAngle k (2 * k - 2) := by
    have hget : l₂[2 * k - 2]'(by omega) = v ⟨2 * k - 2, by omega⟩ := by
      dsimp [l₂]
      rw [List.getElem_append_left (by simp [A_list]; omega)]
      simp [A_list]
    exact hθ_uniq (2 * k - 2) (by omega) (parallelModelAngle k (2 * k - 2))
      (hmodel_Ico (2 * k - 2) (by omega)) ((hp_circ_v ⟨2 * k - 2, by omega⟩).trans hget.symm)
  have hget_u : l₂[2 * k - 1]'(by omega) = u₁ ∧ l₂[2 * k]'(by omega) = u₂ ∧
      l₂[2 * k + 1]'(by omega) = u₃ ∧ l₂[2 * k + 2]'(by omega) = u₄ := by
    have h_elem : ∀ (i m : ℕ) (hi : i < l₂.length) (hm : m < 4),
        i = 2 * k - 1 + m → l₂[i]'hi = [u₁, u₂, u₃, u₄][m]'hm := by
      rintro _ m hi hm rfl
      dsimp [l₂]
      rw [List.getElem_append_right (by simp [A_list])]
      simp only [hlen_A, Nat.add_sub_cancel_left]
    exact ⟨h_elem (2 * k - 1) 0 (by omega) (by omega) (by omega),
      h_elem (2 * k) 1 (by omega) (by omega) (by omega),
      h_elem (2 * k + 1) 2 (by omega) (by omega) (by omega),
      h_elem (2 * k + 2) 3 (by omega) (by omega) (by omega)⟩
  have hlt1 : parallelModelAngle k (2 * k - 2) < θ (2 * k - 1) :=
    hθ_2km2 ▸ hθ_mono (by omega : 2 * k - 2 < 2 * k - 1)
  have hlt2 : θ (2 * k - 1) < θ (2 * k) := hθ_mono (by omega)
  have hlt3 : θ (2 * k) < θ (2 * k + 1) := hθ_mono (by omega)
  have hlt4 : θ (2 * k + 1) < θ (2 * k + 2) := hθ_mono (by omega)
  have hlt5 : θ (2 * k + 2) < parallelModelAngle k 0 + 2 * Real.pi :=
    hθ_bd (2 * k + 2) (by omega)
  have h_partner_0 : parallelModelAngle k (2 * k - 2) = 2 * Real.pi - θ_first := by
    have h := parallelModelAngle_partner j_first.isLt
    have hsub : 2 * k - 2 - j_first.val = 2 * k - 2 := rfl
    rwa [hsub] at h
  let Δθ : ℝ := 2 * θ_first
  have hΔθ_eq : Δθ = parallelModelAngle k 0 + 2 * Real.pi - parallelModelAngle k (2 * k - 2) := by
    dsimp [Δθ, θ_first, j_first]
    linarith [h_partner_0]
  have hΔθ_pos : 0 < Δθ := by
    rw [hΔθ_eq]; linarith
  let s₁_r : ℝ := (θ (2 * k - 1) - (2 * Real.pi - θ_first)) / Δθ
  let s₂_r : ℝ := (θ (2 * k) - (2 * Real.pi - θ_first)) / Δθ
  let s₃_r : ℝ := (θ (2 * k + 1) - (2 * Real.pi - θ_first)) / Δθ
  let s₄_r : ℝ := (θ (2 * k + 2) - (2 * Real.pi - θ_first)) / Δθ
  have hs_ord : 0 < s₁_r ∧ s₁_r < s₂_r ∧ s₂_r < s₃_r ∧ s₃_r < s₄_r ∧ s₄_r < 1 :=
    ⟨div_pos (by linarith [h_partner_0]) hΔθ_pos,
     div_lt_div_of_pos_right (by linarith) hΔθ_pos,
     div_lt_div_of_pos_right (by linarith) hΔθ_pos,
     div_lt_div_of_pos_right (by linarith) hΔθ_pos,
     (div_lt_one hΔθ_pos).mpr (by rw [hΔθ_eq]; linarith [h_partner_0])⟩
  let s₁ : unitInterval := ⟨s₁_r, ⟨hs_ord.1.le, by linarith [hs_ord.2.1, hs_ord.2.2.1,
      hs_ord.2.2.2.1, hs_ord.2.2.2.2]⟩⟩
  let s₂ : unitInterval := ⟨s₂_r, ⟨by linarith [hs_ord.1, hs_ord.2.1],
      by linarith [hs_ord.2.2.1, hs_ord.2.2.2.1, hs_ord.2.2.2.2]⟩⟩
  let s₃ : unitInterval := ⟨s₃_r, ⟨by linarith [hs_ord.1, hs_ord.2.1, hs_ord.2.2.1],
      by linarith [hs_ord.2.2.2.1, hs_ord.2.2.2.2]⟩⟩
  let s₄ : unitInterval := ⟨s₄_r, ⟨by linarith [hs_ord.1, hs_ord.2.1, hs_ord.2.2.1, hs_ord.2.2.2.1],
      hs_ord.2.2.2.2.le⟩⟩
  have ha₁_apply : ∀ (m : ℕ) (hm : m < l₂.length) (s : unitInterval),
      (s : ℝ) = (θ m - (2 * Real.pi - θ_first)) / Δθ → a₁ s = l₂[m]'hm := by
    intro m hm s hs
    change g (Circle.exp ((2 * Real.pi - θ_first) + Δθ * (s : ℝ))) = l₂[m]'hm
    rw [hs]
    have h_angle : (2 * Real.pi - θ_first) + Δθ * ((θ m - (2 * Real.pi - θ_first)) / Δθ) = θ m := by
      rw [mul_div_cancel₀ _ (ne_of_gt hΔθ_pos)]
      ring
    rw [h_angle, hg_circ, hθ_val m hm]
  have hs₁_val : a₁ s₁ = u₁ := (ha₁_apply (2 * k - 1) (by omega) s₁ rfl).trans hget_u.1
  have hs₂_val : a₁ s₂ = u₂ := (ha₁_apply (2 * k) (by omega) s₂ rfl).trans hget_u.2.1
  have hs₃_val : a₁ s₃ = u₃ := (ha₁_apply (2 * k + 1) (by omega) s₃ rfl).trans hget_u.2.2.1
  have hs₄_val : a₁ s₄ = u₄ := (ha₁_apply (2 * k + 2) (by omega) s₄ rfl).trans hget_u.2.2.2
  have hcl_r₂ : IsClosed (subBd r₂) := isClosed_closure.inter isClosed_closure
  have hu_V : ∀ {u : S} {s : unitInterval}, u ∈ H.V ∩ subBd Λ → a₁ s = u →
      u ∈ (H'.interSet (subBd r₂)).V := by
    intro u s hu has
    rw [interSet_V_of_isClosed H' hcl_r₂]
    refine ⟨hSub_H.1 hu.1, ?_⟩
    rw [hsubBd_union]
    exact Or.inl ⟨s, has⟩
  refine ⟨hu_V hu₁ hs₁_val, hu_V hu₂ hs₂_val, hu_V hu₃ hs₃_val, hu_V hu₄ hs₄_val, ?_⟩
  rw [← hs₁_val, ← hs₂_val, ← hs₃_val, ← hs₄_val]
  exact htwo.2 (hU_r₂.trans hsubBd_union)
    (show s₁ < s₂ from hs_ord.2.1)
    (show s₂ < s₃ from hs_ord.2.2.1)
    (show s₃ < s₄ from hs_ord.2.2.2.1)

end PlaneChordsAndCaps

/-! ## 8. Proof of Graph Minors XV, (3.4) -/

section Theorem34

private theorem drawing_inter_le' {S : Type w} [TopologicalSpace S]
    (H' : Drawing S) {D : Set S} (hD : IsClosed D) :
    (PaintingOrDrawing.drawing H').inter D ≤ H'.toHypergraph := by
  refine ⟨inter_subset_left, fun _ h => h.1, fun e he => ?_⟩
  ext v
  change (e ∈ H'.E ∧ v ∈ H'.V ∧ v ∈ closure e) ↔
    (e ∈ H'.E ∧ v ∈ H'.V ∧ v ∈ closure e) ∧ e ⊆ D ∧ v ∈ D
  exact ⟨fun h => ⟨h, he.2, hD.closure_subset_iff.mpr he.2 h.2.2⟩, fun h => h.1⟩

theorem isRespectful_inducedBySubgraph' {S : Type w} [TopologicalSpace S] [T2Space S]
    {H₀ H' : Drawing S} {θ' : ℕ}
    {T₀ : Set (Hypergraph S (Set S) × Hypergraph S (Set S))}
    (hSub : H₀.IsSubdrawing H')
    (hResp₀ : (PaintingOrDrawing.drawing H₀).IsRespectful θ' T₀) :
    (PaintingOrDrawing.drawing H').IsRespectful θ'
      (GM12.inducedBySubgraph H'.toHypergraph H₀.toHypergraph θ' T₀) := by
  refine ⟨hResp₀.1, fun F hF hNorm' hcard' => ?_⟩
  have hNorm₀ : (PaintingOrDrawing.drawing H₀).IsNormal F :=
    fun x ⟨hxF, hxU⟩ => by
      have hxU' : x ∈ H₀.U := hxU
      rcases H₀.U_eq ▸ hxU' with hxV | hxE
      · exact hxV
      · obtain ⟨e, he₀, hxe⟩ := mem_iUnion₂.mp hxE
        by_cases hxV₀ : x ∈ H₀.V
        · exact hxV₀
        · have hxe_in : x ∈ e := by rw [← H₀.closure_diff_V he₀]; exact ⟨hxe, hxV₀⟩
          have he' : e ∈ H'.E := hSub.2 he₀
          have hxV' : x ∈ H'.V := hNorm' ⟨hxF, (he'.2.1 hxe_in).1⟩
          exact False.elim ((he'.2.1 hxe_in).2 hxV')
  have hcard₀ : (F ∩ H₀.V).ncard < θ' :=
    lt_of_le_of_lt
      (Set.ncard_le_ncard (inter_subset_inter_right F hSub.1)
          (H'.finite_V.subset inter_subset_right))
      hcard'
  obtain ⟨Δ, hΔ, hbd, hmem₀⟩ := hResp₀.2 F hF hNorm₀ hcard₀
  refine ⟨Δ, hΔ, hbd, ?_, ?_, ?_⟩
  · have hAl : (PaintingOrDrawing.drawing H').inter Δ ≤ H'.toHypergraph :=
      drawing_inter_le' H' hΔ.isClosed
    have hBl : (PaintingOrDrawing.drawing H').interOutside Δ ≤ H'.toHypergraph :=
      drawing_inter_le' H' isClosed_closure
    refine (isSeparation_iff_of_le hAl hBl).mpr ⟨?_, ?_, ?_⟩
    · ext x
      change (x ∈ H'.V ∩ Δ ∨ x ∈ H'.V ∩ closure (univ \ Δ)) ↔ x ∈ H'.V
      constructor
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      · intro hx
        by_cases hxΔ : x ∈ Δ
        · exact Or.inl ⟨hx, hxΔ⟩
        · exact Or.inr ⟨hx, subset_closure ⟨mem_univ x, hxΔ⟩⟩
    · ext e
      change (e ∈ {e ∈ H'.E | e ⊆ Δ} ∨ e ∈ {e ∈ H'.E | e ⊆ closure (univ \ Δ)}) ↔ e ∈ H'.E
      constructor
      · rintro (⟨he, _⟩ | ⟨he, _⟩) <;> exact he
      · intro he
        obtain ⟨x, hxe⟩ := he.1
        have he_pre : IsPreconnected e :=
          (GM14.PaintingOrDrawing.edge_props (Γ := PaintingOrDrawing.drawing H') he).1
        have hdisF : Disjoint e (frontier Δ) := by
          rw [GM11.subBd_eq_frontier' Δ, hbd]
          exact disjoint_left.mpr fun y hye hyF =>
            (he.2.1 hye).2 (hNorm' ⟨hyF, (he.2.1 hye).1⟩)
        by_cases hxΔ : x ∈ Δ
        · exact Or.inl ⟨he, GM14.subset_of_disjoint_frontier
            he_pre hΔ.isClosed hdisF hxe hxΔ⟩
        · have hdisF' : Disjoint e (frontier (closure (univ \ Δ))) := by
            refine Disjoint.mono_right ?_ hdisF
            intro y hy
            have hy1 : y ∈ frontier (univ \ Δ) := frontier_closure_subset hy
            rwa [← compl_eq_univ_sdiff, frontier_compl] at hy1
          exact Or.inr ⟨he, GM14.subset_of_disjoint_frontier
            he_pre isClosed_closure hdisF' hxe (subset_closure ⟨mem_univ x, hxΔ⟩)⟩
    · ext e
      change (e ∈ {e ∈ H'.E | e ⊆ Δ} ∧ e ∈ {e ∈ H'.E | e ⊆ closure (univ \ Δ)}) ↔ e ∈
          (∅ : Set (Set S))
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rintro ⟨⟨he, heΔ⟩, ⟨_, heOut⟩⟩
      obtain ⟨x, hxe⟩ := he.1
      have hxF : x ∈ F := by
        rw [← hbd, GM11.subBd_eq_frontier, frontier_eq_closure_inter_closure, compl_eq_univ_sdiff]
        exact ⟨subset_closure (heΔ hxe), heOut hxe⟩
      exact (he.2.1 hxe).2 (hNorm' ⟨hxF, (he.2.1 hxe).1⟩)
  · have hsub : (((PaintingOrDrawing.drawing H').inter Δ) ∩
        ((PaintingOrDrawing.drawing H').interOutside Δ)).vertexSet ⊆ F ∩ H'.V := by
      rintro x ⟨⟨hxV, hxΔ⟩, ⟨_, hxOut⟩⟩
      refine ⟨?_, hxV⟩
      rw [← hbd, GM11.subBd_eq_frontier, frontier_eq_closure_inter_closure, compl_eq_univ_sdiff]
      exact ⟨subset_closure hxΔ, hxOut⟩
    exact lt_of_le_of_lt (Set.ncard_le_ncard hsub (H'.finite_V.subset inter_subset_right)) hcard'
  · have hSubHyp : H₀.toHypergraph ≤ H'.toHypergraph := toHypergraph_le_of_isSubdrawing hSub
    have h1 : (PaintingOrDrawing.drawing H').inter Δ ∩ H₀.toHypergraph =
        (PaintingOrDrawing.drawing H₀).inter Δ := by
      refine GM10.eq_of_le_of_vertexSet_eq_of_edgeSet_eq
        (inter_le_right (drawing_inter_le' H' hΔ.isClosed) hSubHyp)
        (drawing_inter_le' H₀ hΔ.isClosed) ?_ ?_
      · change (H'.V ∩ Δ) ∩ H₀.V = H₀.V ∩ Δ
        ext x
        exact ⟨fun ⟨⟨_, hxΔ⟩, hx₀⟩ => ⟨hx₀, hxΔ⟩, fun ⟨hx₀, hxΔ⟩ => ⟨⟨hSub.1 hx₀, hxΔ⟩, hx₀⟩⟩
      · change {e ∈ H'.E | e ⊆ Δ} ∩ H₀.E = {e ∈ H₀.E | e ⊆ Δ}
        ext e
        exact ⟨fun ⟨⟨_, heΔ⟩, he₀⟩ => ⟨he₀, heΔ⟩, fun ⟨he₀, heΔ⟩ => ⟨⟨hSub.2 he₀, heΔ⟩, he₀⟩⟩
    have h2 : (PaintingOrDrawing.drawing H').interOutside Δ ∩ H₀.toHypergraph =
        (PaintingOrDrawing.drawing H₀).interOutside Δ := by
      refine GM10.eq_of_le_of_vertexSet_eq_of_edgeSet_eq
        (inter_le_right (drawing_inter_le' H' isClosed_closure) hSubHyp)
        (drawing_inter_le' H₀ isClosed_closure) ?_ ?_
      · change (H'.V ∩ closure (univ \ Δ)) ∩ H₀.V = H₀.V ∩ closure (univ \ Δ)
        ext x
        exact ⟨fun ⟨⟨_, hxΔ⟩, hx₀⟩ => ⟨hx₀, hxΔ⟩, fun ⟨hx₀, hxΔ⟩ => ⟨⟨hSub.1 hx₀, hxΔ⟩, hx₀⟩⟩
      · change {e ∈ H'.E | e ⊆ closure (univ \ Δ)} ∩ H₀.E = {e ∈ H₀.E | e ⊆ closure (univ \ Δ)}
        ext e
        exact ⟨fun ⟨⟨_, heΔ⟩, he₀⟩ => ⟨he₀, heΔ⟩, fun ⟨he₀, heΔ⟩ => ⟨⟨hSub.2 he₀, heΔ⟩, he₀⟩⟩
    rwa [h1, h2]

end Theorem34
end PaperLib.GraphMinor.GM15
end
