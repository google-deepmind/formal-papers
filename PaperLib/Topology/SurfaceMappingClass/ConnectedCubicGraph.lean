module

public import PaperLib.Topology.SurfaceMappingClass.EdgeTwoSides

/-!
# Connected Simple Cubic Embedded Surface Graphs

This module upgrades the cubic embedded surface graph from `exists_cubic_surfaceGraph`
(`CubicSurfaceGraph.lean`) to a **connected**, **simple** (no loops, no parallel edges),
**bipartite** embedded surface graph with `2 ≤ deg(v) ≤ 3` at every vertex, while preserving
`CycleCover`, `FaceInDisks φ`, and `ChartEscape φ`.

## Main Results

1. `exists_connected_cubic_surfaceGraph`: connects all components via parallel two-bridge
   surgery while preserving `CycleCover`, `FaceInDisks φ`, `ChartEscape φ`, and `2 ≤ deg ≤ 3`.
2. `EmbeddedSurfaceGraph.subdivideMidpoints`: subdivides every edge at `1 / 2`, preserving
   the carrier and `2 ≤ deg ≤ 3` while making the graph simple and bipartite.
3. `exists_simple_connected_cubic_surfaceGraph`: produces a connected, simple, bipartite
   embedded surface graph `G` with `2 ≤ (G.incEdges v).card ≤ 3`, `CycleCover`,
   `FaceInDisks φ`, and `ChartEscape φ`.
-/

@[expose] public section

noncomputable section

open Set Topology Metric Real TauCeti unitInterval

namespace TopologicalSpace

/-! ### 2. Parallel Two-Bridge Surgery Between Disconnected Components -/

section TwoBridgeSurgery

private lemma exists_two_disjoint_bridges_in_face
    {S : Type*} [TopologicalSpace S] [T2Space S]
    {φ : ℂ → S} (hφ : IsOpenEmbedding φ) (G : EmbeddedSurfaceGraph S)
    {x₀ : S} (hx₀ : x₀ ∈ G.carrierᶜ)
    (hU_sub : closure (connectedComponentIn G.carrierᶜ x₀) ⊆ φ '' ball (0 : ℂ) 3)
    {e₁ e₂ : Fin G.numEdges} (he12 : e₁ ≠ e₂)
    {t₁ t₂ : I} (ht₁ : t₁ ∈ Ioo (0 : I) 1) (ht₂ : t₂ ∈ Ioo (0 : I) 1)
    (h1_cl : G.edge e₁ t₁ ∈ closure (connectedComponentIn G.carrierᶜ x₀))
    (h2_cl : G.edge e₂ t₂ ∈ closure (connectedComponentIn G.carrierᶜ x₀)) :
    ∃ (s₁ s₂ s₁' s₂' : I) (β₁ β₂ : C(I, S)),
      s₁ ∈ Ioo (0 : I) 1 ∧ s₂ ∈ Ioo (0 : I) 1 ∧ s₁ ≠ s₂ ∧
      s₁' ∈ Ioo (0 : I) 1 ∧ s₂' ∈ Ioo (0 : I) 1 ∧ s₁' ≠ s₂' ∧
      Function.Injective β₁ ∧ Function.Injective β₂ ∧
      Disjoint (range β₁) (range β₂) ∧
      β₁ 0 = G.edge e₁ s₁ ∧ β₂ 0 = G.edge e₁ s₂ ∧
      β₁ 1 = G.edge e₂ s₁' ∧ β₂ 1 = G.edge e₂ s₂' ∧
      β₁ '' Ioo (0 : I) 1 ⊆ connectedComponentIn G.carrierᶜ x₀ ∧
      β₂ '' Ioo (0 : I) 1 ⊆ connectedComponentIn G.carrierᶜ x₀ := by
  let U := connectedComponentIn G.carrierᶜ x₀
  obtain ⟨h₁, w₁₀, r₁, hw₁₀_S, hr₁, hw₁₀_eq, h₁_U, -, h₁_arc⟩ :=
    exists_face_side_disk hφ G hU_sub ht₁ h1_cl
  obtain ⟨h₂, w₂₀, r₂, hw₂₀_S, hr₂, hw₂₀_eq, h₂_U, -, h₂_arc⟩ :=
    exists_face_side_disk hφ G hU_sub ht₂ h2_cl
  have hne12 : h₁ w₁₀ ≠ h₂ w₂₀ := fun heq ↦
    G.edge_open_disjoint_edge e₁ e₂ he12 t₁ ht₁ t₂
      (hw₁₀_eq.symm.trans ((congrArg φ heq).trans hw₂₀_eq))
  let ρ : ℝ := dist (h₁ w₁₀) (h₂ w₂₀) / 3
  have hρ_pos : 0 < ρ := div_pos (dist_pos.mpr hne12) (by norm_num)
  obtain ⟨δ₁', hδ₁', hδ₁_sub⟩ := Metric.isOpen_iff.mp
    (isOpen_ball.preimage h₁.continuous) w₁₀ (mem_ball_self hρ_pos)
  obtain ⟨δ₂', hδ₂', hδ₂_sub⟩ := Metric.isOpen_iff.mp
    (isOpen_ball.preimage h₂.continuous) w₂₀ (mem_ball_self hρ_pos)
  let δ₁ : ℝ := min (min (r₁ / 2) (δ₁' / 2)) (1 / 2)
  let δ₂ : ℝ := min (min (r₂ / 2) (δ₂' / 2)) (1 / 2)
  have hδ₁ : 0 < δ₁ := lt_min (lt_min (half_pos hr₁) (half_pos hδ₁')) (by norm_num)
  have hδ₂ : 0 < δ₂ := lt_min (lt_min (half_pos hr₂) (half_pos hδ₂')) (by norm_num)
  have hδ₁_r : δ₁ < r₁ :=
    lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (half_lt_self hr₁)
  have hδ₂_r : δ₂ < r₂ :=
    lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (half_lt_self hr₂)
  have hδ₁_d : δ₁ < δ₁' :=
    lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _)) (half_lt_self hδ₁')
  have hδ₂_d : δ₂ < δ₂' :=
    lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _)) (half_lt_self hδ₂')
  have hδ₁_le1 : δ₁ ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have hδ₂_le1 : δ₂ ≤ 1 := (min_le_right _ _).trans (by norm_num)
  let C₁ : Set ℂ := h₁ '' (closedBall (0 : ℂ) 1 ∩ closedBall w₁₀ δ₁)
  let C₂ : Set ℂ := h₂ '' (closedBall (0 : ℂ) 1 ∩ closedBall w₂₀ δ₂)
  let O₁ : Set ℂ := h₁ '' (ball (0 : ℂ) 1 ∩ ball w₁₀ δ₁)
  let O₂ : Set ℂ := h₂ '' (ball (0 : ℂ) 1 ∩ ball w₂₀ δ₂)
  have hC₁_cl : IsClosed C₁ :=
    (((isCompact_closedBall 0 1).inter_right isClosed_closedBall).image h₁.continuous).isClosed
  have hC₂_cl : IsClosed C₂ :=
    (((isCompact_closedBall 0 1).inter_right isClosed_closedBall).image h₂.continuous).isClosed
  have hO₁_open : IsOpen O₁ := h₁.isOpenMap _ (isOpen_ball.inter isOpen_ball)
  have hO₂_open : IsOpen O₂ := h₂.isOpenMap _ (isOpen_ball.inter isOpen_ball)
  have hO₁_sub : O₁ ⊆ C₁ :=
    image_mono (inter_subset_inter ball_subset_closedBall ball_subset_closedBall)
  have hO₂_sub : O₂ ⊆ C₂ :=
    image_mono (inter_subset_inter ball_subset_closedBall ball_subset_closedBall)
  have hC_disj : Disjoint C₁ C₂ := by
    rw [Set.disjoint_left]; rintro _ ⟨w₁, ⟨-, hw₁⟩, rfl⟩ ⟨w₂, ⟨-, hw₂⟩, heq⟩
    have h1 : dist (h₁ w₁) (h₁ w₁₀) < ρ :=
      hδ₁_sub (mem_ball.mpr (lt_of_le_of_lt (mem_closedBall.mp hw₁) hδ₁_d))
    have h2 : dist (h₂ w₂) (h₂ w₂₀) < ρ :=
      hδ₂_sub (mem_ball.mpr (lt_of_le_of_lt (mem_closedBall.mp hw₂) hδ₂_d))
    have hρ_eq : ρ = dist (h₁ w₁₀) (h₂ w₂₀) / 3 := rfl
    linarith [dist_triangle_left (h₁ w₁₀) (h₂ w₂₀) (h₁ w₁), heq ▸ h2]
  let u₁ : ℂ := h₁ ((1 - δ₁ / 2) • w₁₀)
  let u₂ : ℂ := h₂ ((1 - δ₂ / 2) • w₂₀)
  have hu₁_O : u₁ ∈ O₁ := by
    refine ⟨(1 - δ₁ / 2) • w₁₀, ⟨?_, ?_⟩, rfl⟩
    · rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by linarith),
        mem_sphere_zero_iff_norm.mp hw₁₀_S, mul_one]; linarith
    · rw [mem_ball, dist_eq_norm, show (1 - δ₁ / 2) • w₁₀ - w₁₀ = (-(δ₁ / 2)) • w₁₀ by
        rw [sub_smul, one_smul, neg_smul]; abel, norm_smul, Real.norm_eq_abs, abs_neg,
        abs_of_pos (half_pos hδ₁), mem_sphere_zero_iff_norm.mp hw₁₀_S, mul_one]; linarith
  have hu₂_O : u₂ ∈ O₂ := by
    refine ⟨(1 - δ₂ / 2) • w₂₀, ⟨?_, ?_⟩, rfl⟩
    · rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by linarith),
        mem_sphere_zero_iff_norm.mp hw₂₀_S, mul_one]; linarith
    · rw [mem_ball, dist_eq_norm, show (1 - δ₂ / 2) • w₂₀ - w₂₀ = (-(δ₂ / 2)) • w₂₀ by
        rw [sub_smul, one_smul, neg_smul]; abel, norm_smul, Real.norm_eq_abs, abs_neg,
        abs_of_pos (half_pos hδ₂), mem_sphere_zero_iff_norm.mp hw₂₀_S, mul_one]; linarith
  let V : Set ℂ := φ ⁻¹' U
  have hU_open : IsOpen U := isOpen_connectedComponentIn_of_atlas G fun u hu ↦ by
    obtain ⟨zu, -, rfl⟩ := hU_sub (subset_closure hu); exact ⟨φ, hφ, zu, rfl⟩
  have hV_open : IsOpen V := hU_open.preimage hφ.continuous
  have hV_conn : IsConnected V := by
    let φH : ℂ ≃ₜ range φ := hφ.isEmbedding.toHomeomorph
    have hU_rng : U ⊆ range φ := fun u hu ↦ by
      obtain ⟨z, -, hz⟩ := hU_sub (subset_closure hu); exact ⟨z, hz⟩
    let Usub : Set (range φ) := (Subtype.val) ⁻¹' U
    have hV_eq : V = φH.symm '' Usub := by
      ext z; simp only [V, Usub, mem_preimage, mem_image]; constructor
      · intro hz; exact ⟨⟨φ z, mem_range_self z⟩, hz, φH.symm_apply_apply z⟩
      · rintro ⟨⟨_, w, rfl⟩, hw, rfl⟩
        have : φH.symm ⟨φ w, mem_range_self w⟩ = w := φH.symm_apply_apply w
        simpa [this] using hw
    have hU_conn : IsConnected U := ⟨⟨x₀, mem_connectedComponentIn hx₀⟩,
      isPreconnected_connectedComponentIn⟩
    have hUsub_conn : IsConnected Usub := by
      refine ⟨⟨⟨x₀, hU_rng (mem_connectedComponentIn hx₀)⟩, mem_connectedComponentIn hx₀⟩, ?_⟩
      intro A B hA hB hcov ⟨a, haU, haA⟩ ⟨b, hbU, hbB⟩
      obtain ⟨A', hA', rfl⟩ := isOpen_induced_iff.mp hA
      obtain ⟨B', hB', rfl⟩ := isOpen_induced_iff.mp hB
      obtain ⟨y, hyU, hyA', hyB'⟩ := hU_conn.isPreconnected A' B' hA' hB'
        (fun y hy ↦ hcov (show (⟨y, hU_rng hy⟩ : range φ) ∈ Usub from hy))
        ⟨a.val, haU, haA⟩ ⟨b.val, hbU, hbB⟩
      exact ⟨⟨y, hU_rng hyU⟩, hyU, hyA', hyB'⟩
    rw [hV_eq]; exact hUsub_conn.image _ φH.symm.continuous.continuousOn
  have hO₁_V : O₁ ⊆ V := (image_mono inter_subset_left).trans h₁_U
  have hO₂_V : O₂ ⊆ V := (image_mono inter_subset_left).trans h₂_U
  obtain ⟨ε₁, hε₁, hB₁⟩ := Metric.isOpen_iff.mp hO₁_open u₁ hu₁_O
  obtain ⟨ε₂, hε₂, hB₂⟩ := Metric.isOpen_iff.mp hO₂_open u₂ hu₂_O
  let ε : ℝ := min ε₁ ε₂
  have hε : 0 < ε := lt_min hε₁ hε₂
  have hu12 : u₁ ≠ u₂ := fun heq ↦
    Set.disjoint_left.mp hC_disj (hO₁_sub hu₁_O) (heq ▸ hO₂_sub hu₂_O)
  obtain ⟨R₁, R₂, hR₁_inj, hR₂_inj, hR₁_V, hR₂_V, hR_disj, hR₁0, hR₂0, hR₁1, hR₂1⟩ :=
    exists_two_disjoint_rails_in_open hV_open hV_conn (hO₁_V hu₁_O) (hO₂_V hu₂_O) hu12 hε
  obtain ⟨a₁, b₁, γ₁, hab₁, hγ₁_inj, hγ₁_rng, ha₁C, hb₁C, -, hmid₁, ha₁Not, hb₁Not⟩ :=
    exists_trimmed_subpath_between_disjoint hR₁_inj hC₁_cl hC₂_cl hC_disj
      (hO₁_sub (hB₁ (ball_subset_ball (min_le_left _ _) hR₁0)))
      (hO₂_sub (hB₂ (ball_subset_ball (min_le_right _ _) hR₁1)))
  obtain ⟨a₂, b₂, γ₂, hab₂, hγ₂_inj, hγ₂_rng, ha₂C, hb₂C, -, hmid₂, ha₂Not, hb₂Not⟩ :=
    exists_trimmed_subpath_between_disjoint hR₂_inj hC₁_cl hC₂_cl hC_disj
      (hO₁_sub (hB₁ (ball_subset_ball (min_le_left _ _) hR₂0)))
      (hO₂_sub (hB₂ (ball_subset_ball (min_le_right _ _) hR₂1)))
  have hγ_disj : Disjoint (range γ₁) (range γ₂) := by
    rw [hγ₁_rng, hγ₂_rng]
    exact hR_disj.mono (image_subset_range _ _) (image_subset_range _ _)
  let p₁ : ℂ := h₁.symm (R₁ a₁); let p₂ : ℂ := h₁.symm (R₂ a₂)
  let q₁ : ℂ := h₂.symm (R₁ b₁); let q₂ : ℂ := h₂.symm (R₂ b₂)
  have hpre_ball : ∀ {h : ℂ ≃ₜ ℂ} {w₀ : ℂ} {r δ : ℝ} {e : Fin G.numEdges} {z : ℂ},
      δ < r → z ∈ V → z ∈ h '' (closedBall (0 : ℂ) 1 ∩ closedBall w₀ δ) →
      (∀ w ∈ ball w₀ r ∩ sphere (0 : ℂ) 1, φ (h w) ∈ G.edge e '' Ioo (0 : I) 1) →
      h.symm z ∈ ball (0 : ℂ) 1 ∧ h.symm z ∈ closedBall w₀ δ := by
    intro h w₀ r δ e z hδr hzV ⟨w, ⟨hw1, hwd⟩, hzeq⟩ harc
    have hw_eq : h.symm z = w := hzeq ▸ h.symm_apply_apply w
    rw [hw_eq]; refine ⟨?_, hwd⟩
    rw [mem_ball_zero_iff]; refine lt_of_le_of_ne (mem_closedBall_zero_iff.mp hw1) fun hnorm ↦ ?_
    have hw_arc : φ (h w) ∈ G.edge e '' Ioo (0 : I) 1 :=
      harc w ⟨mem_ball.mpr (lt_of_le_of_lt (mem_closedBall.mp hwd) hδr),
        mem_sphere_zero_iff_norm.mpr hnorm⟩
    obtain ⟨s, -, hseq⟩ := hw_arc
    exact connectedComponentIn_subset G.carrierᶜ x₀ (hzeq ▸ hzV)
      (hseq ▸ (G.mem_carrier_iff _).mpr (Or.inr ⟨e, s, rfl⟩))
  have hp₁ := hpre_ball hδ₁_r (hR₁_V (mem_range_self _)) ha₁C h₁_arc
  have hp₂ := hpre_ball hδ₁_r (hR₂_V (mem_range_self _)) ha₂C h₁_arc
  have hq₁ := hpre_ball hδ₂_r (hR₁_V (mem_range_self _)) hb₁C h₂_arc
  have hq₂ := hpre_ball hδ₂_r (hR₂_V (mem_range_self _)) hb₂C h₂_arc
  have hp12 : p₁ ≠ p₂ := fun heq ↦
    Set.disjoint_left.mp hR_disj (mem_range_self a₁)
      ((h₁.symm.injective heq) ▸ mem_range_self a₂)
  have hq12 : q₁ ≠ q₂ := fun heq ↦
    Set.disjoint_left.mp hR_disj (mem_range_self b₁)
      ((h₂.symm.injective heq) ▸ mem_range_self b₂)
  obtain ⟨w₁, w₂, hw₁, hw₂, hw12, hseg_p_disj⟩ :=
    exists_disjoint_segments_to_arc hp₁.1 hp₂.1 hp12 hw₁₀_S hδ₁
  obtain ⟨w₁', w₂', hw₁', hw₂', hw12', hseg_q_disj⟩ :=
    exists_disjoint_segments_to_arc hq₁.1 hq₂.1 hq12 hw₂₀_S hδ₂
  -- Helper to turn a segment from `w ∈ ball w₀ δ ∩ sphere 0 1` to `p ∈ ball 0 1 ∩ closedBall w₀ δ`
  -- into an injective path in `ℂ` whose interior `(0, 1)` lies in `O`.
  have hseg_path : ∀ (h : ℂ ≃ₜ ℂ) (w₀ w p : ℂ) (δ : ℝ),
      w ∈ ball w₀ δ ∩ sphere (0 : ℂ) 1 → p ∈ ball (0 : ℂ) 1 → p ∈ closedBall w₀ δ →
      ∃ pSeg : Path (h w) (h p),
        Function.Injective pSeg ∧ range pSeg = h '' segment ℝ w p ∧
        ∀ t : I, (0 : I) < t → t < 1 → pSeg t ∈ h '' (ball (0 : ℂ) 1 ∩ ball w₀ δ) := by
    intro h w₀ w p δ ⟨hw_b, hw_S⟩ hp_b hp_cb
    have hwp : w ≠ p := fun heq ↦
      (mem_ball_zero_iff.mp hp_b).ne (heq ▸ mem_sphere_zero_iff_norm.mp hw_S)
    let pSeg : Path (h w) (h p) :=
      { toFun := fun t ↦ h ((1 - (t : ℝ)) • w + (t : ℝ) • p)
        continuous_toFun := h.continuous.comp (by fun_prop)
        source' := by simp
        target' := by simp }
    refine ⟨pSeg, ?_, ?_, ?_⟩
    · intro t₁ t₂ heq; have heq' := h.injective heq
      have hsub : ((t₁ : ℝ) - (t₂ : ℝ)) • (p - w) = 0 := by
        have h0 := sub_eq_zero.mpr heq'
        calc ((t₁ : ℝ) - (t₂ : ℝ)) • (p - w)
            = ((1 - (t₁ : ℝ)) • w + (t₁ : ℝ) • p) - ((1 - (t₂ : ℝ)) • w + (t₂ : ℝ) • p) := by
                simp [sub_smul, smul_sub]; ring
          _ = 0 := h0
      rcases smul_eq_zero.mp hsub with h0 | hpw
      · exact Subtype.ext (by linarith)
      · exact (hwp (sub_eq_zero.mp hpw).symm).elim
    · ext z; simp only [mem_range, mem_image, segment_eq_image]; constructor
      · rintro ⟨t, rfl⟩; exact ⟨_, ⟨t.val, t.property, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩; exact ⟨⟨t, ht⟩, rfl⟩
    · intro t ht0 ht1
      have ht0' : (0 : ℝ) < (t : ℝ) := ht0; have ht1' : (t : ℝ) < 1 := ht1
      refine ⟨(1 - (t : ℝ)) • w + (t : ℝ) • p, ⟨?_, ?_⟩, rfl⟩
      · rw [mem_ball_zero_iff]
        calc ‖(1 - (t : ℝ)) • w + (t : ℝ) • p‖
            ≤ ‖(1 - (t : ℝ)) • w‖ + ‖(t : ℝ) • p‖ := norm_add_le _ _
          _ = (1 - (t : ℝ)) * ‖w‖ + (t : ℝ) * ‖p‖ := by
                rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
                  Real.norm_of_nonneg t.property.1]
          _ < (1 - (t : ℝ)) * 1 + (t : ℝ) * 1 := by
                rw [mem_sphere_zero_iff_norm.mp hw_S]
                have := mem_ball_zero_iff.mp hp_b; nlinarith
          _ = 1 := by ring
      · rw [mem_ball, dist_eq_norm,
          show (1 - (t : ℝ)) • w + (t : ℝ) • p - w₀ =
            (1 - (t : ℝ)) • (w - w₀) + (t : ℝ) • (p - w₀) by
              simp [sub_smul, smul_sub]; ring]
        calc ‖(1 - (t : ℝ)) • (w - w₀) + (t : ℝ) • (p - w₀)‖
            ≤ ‖(1 - (t : ℝ)) • (w - w₀)‖ + ‖(t : ℝ) • (p - w₀)‖ := norm_add_le _ _
          _ = (1 - (t : ℝ)) * dist w w₀ + (t : ℝ) * dist p w₀ := by
                rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
                  Real.norm_of_nonneg t.property.1, dist_eq_norm, dist_eq_norm]
          _ < (1 - (t : ℝ)) * δ + (t : ℝ) * δ := by
                have h1 := mem_ball.mp hw_b; have h2 := mem_closedBall.mp hp_cb; nlinarith
          _ = δ := by ring
  obtain ⟨σ₁, hσ₁_inj, hσ₁_rng, hσ₁_O⟩ := hseg_path h₁ w₁₀ w₁ p₁ δ₁ hw₁ hp₁.1 hp₁.2
  obtain ⟨σ₂, hσ₂_inj, hσ₂_rng, hσ₂_O⟩ := hseg_path h₁ w₁₀ w₂ p₂ δ₁ hw₂ hp₂.1 hp₂.2
  obtain ⟨τ₁', hτ₁'_inj, hτ₁'_rng, hτ₁'_O⟩ := hseg_path h₂ w₂₀ w₁' q₁ δ₂ hw₁' hq₁.1 hq₁.2
  obtain ⟨τ₂', hτ₂'_inj, hτ₂'_rng, hτ₂'_O⟩ := hseg_path h₂ w₂₀ w₂' q₂ δ₂ hw₂' hq₂.1 hq₂.2
  -- Reverse `τ₁', τ₂'` so they run from `h₂ q_j = R_j b_j` to `h₂ w_j'`.
  let τ₁ : Path (R₁ b₁) (h₂ w₁') := τ₁'.symm.cast (h₂.apply_symm_apply _).symm rfl
  let τ₂ : Path (R₂ b₂) (h₂ w₂') := τ₂'.symm.cast (h₂.apply_symm_apply _).symm rfl
  let σ₁' : Path (h₁ w₁) (R₁ a₁) := σ₁.cast rfl (h₁.apply_symm_apply _).symm
  let σ₂' : Path (h₁ w₂) (R₂ a₂) := σ₂.cast rfl (h₁.apply_symm_apply _).symm
  have hbuild : ∀ (a b : I) (R : C(I, ℂ)) (γ : Path (R a) (R b))
      (w w' : ℂ) (sP : Path (h₁ w) (R a)) (tP : Path (R b) (h₂ w')),
      a < b → Function.Injective γ → range γ = R '' Icc a b →
      range R ⊆ V → R a ∈ C₁ → R b ∈ C₂ →
      (∀ t ∈ Ioo a b, R t ∉ C₁ ∧ R t ∉ C₂) → R a ∉ O₁ → R b ∉ O₂ →
      Function.Injective sP → Function.Injective tP →
      range sP ⊆ C₁ → range tP ⊆ C₂ →
      (∀ t : I, (0 : I) < t → t < 1 → sP t ∈ O₁) →
      (∀ t : I, (0 : I) < t → t < 1 → tP t ∈ O₂) →
      w ∈ ball w₁₀ δ₁ ∩ sphere (0 : ℂ) 1 → w' ∈ ball w₂₀ δ₂ ∩ sphere (0 : ℂ) 1 →
      ∃ (β : C(I, S)),
        Function.Injective β ∧ range β = φ '' (range sP ∪ range γ ∪ range tP) ∧
        β 0 = φ (h₁ w) ∧ β 1 = φ (h₂ w') ∧ β '' Ioo (0 : I) 1 ⊆ U := by
    intro a b R γ w w' sP tP hab hγi hγr hRV haC hbC hmid haN hbN hσi hτi hσC hτC hσO hτO hw hw'
    have hγ_notO₁ : ∀ z ∈ range γ, z ∉ O₁ := fun z hz hO ↦ by
      obtain ⟨t, ht, rfl⟩ := hγr ▸ hz
      rcases eq_or_lt_of_le ht.1 with rfl | hlt
      · exact haN hO
      · rcases eq_or_lt_of_le ht.2 with rfl | hgt
        · exact Set.disjoint_left.mp hC_disj (hO₁_sub hO) hbC
        · exact (hmid t ⟨hlt, hgt⟩).1 (hO₁_sub hO)
    have hγ_notO₂ : ∀ z ∈ range γ, z ∉ O₂ := fun z hz hO ↦ by
      obtain ⟨t, ht, rfl⟩ := hγr ▸ hz
      rcases eq_or_lt_of_le ht.1 with rfl | hlt
      · exact Set.disjoint_left.mp hC_disj haC (hO₂_sub hO)
      · rcases eq_or_lt_of_le ht.2 with rfl | hgt
        · exact hbN hO
        · exact (hmid t ⟨hlt, hgt⟩).2 (hO₂_sub hO)
    have hw_notV : h₁ w ∉ V := fun hwV ↦ by
      obtain ⟨s, -, hs⟩ := h₁_arc w ⟨ball_subset_ball hδ₁_r.le hw.1, hw.2⟩
      exact connectedComponentIn_subset G.carrierᶜ x₀ hwV
        (hs ▸ (G.mem_carrier_iff _).mpr (Or.inr ⟨e₁, s, rfl⟩))
    have hw'_notV : h₂ w' ∉ V := fun hwV ↦ by
      obtain ⟨s, -, hs⟩ := h₂_arc w' ⟨ball_subset_ball hδ₂_r.le hw'.1, hw'.2⟩
      exact connectedComponentIn_subset G.carrierᶜ x₀ hwV
        (hs ▸ (G.mem_carrier_iff _).mpr (Or.inr ⟨e₂, s, rfl⟩))
    have hσγ_inter : range sP ∩ range γ ⊆ {R a} := by
      rintro z ⟨⟨t, rfl⟩, hzγ⟩
      by_cases ht0 : t = 0
      · obtain ⟨s, -, hs⟩ := hγr ▸ hzγ
        exact (hw_notV ((ht0 ▸ sP.source) ▸ hs ▸ hRV (mem_range_self s))).elim
      · by_cases ht1 : t = 1
        · exact ht1 ▸ sP.target
        · exact (hγ_notO₁ _ hzγ (hσO t (lt_of_le_of_ne t.property.1 (Ne.symm ht0))
            (lt_of_le_of_ne t.property.2 ht1))).elim
    have h12_inj : Function.Injective (sP.trans γ) := injective_path_trans hσi hγi hσγ_inter
    have h12τ_inter : range (sP.trans γ) ∩ range tP ⊆ {R b} := by
      rintro z ⟨hz12, ⟨t, rfl⟩⟩
      rw [Path.trans_range] at hz12
      rcases hz12 with hzσ | hzγ
      · exact (Set.disjoint_left.mp hC_disj (hσC hzσ) (hτC (mem_range_self t))).elim
      · by_cases ht0 : t = 0
        · exact ht0 ▸ tP.source
        · by_cases ht1 : t = 1
          · obtain ⟨s, -, hs⟩ := hγr ▸ hzγ
            exact (hw'_notV ((ht1 ▸ tP.target) ▸ hs ▸ hRV (mem_range_self s))).elim
          · exact (hγ_notO₂ _ hzγ (hτO t (lt_of_le_of_ne t.property.1 (Ne.symm ht0))
              (lt_of_le_of_ne t.property.2 ht1))).elim
    let P : Path (h₁ w) (h₂ w') := (sP.trans γ).trans tP
    have hP_inj : Function.Injective P := injective_path_trans h12_inj hτi h12τ_inter
    refine ⟨⟨fun t ↦ φ (P t), hφ.continuous.comp P.continuous⟩, hφ.injective.comp hP_inj,
      by change range (φ ∘ P) = _; rw [range_comp, Path.trans_range, Path.trans_range],
      by change φ (P 0) = _; rw [P.source], by change φ (P 1) = _; rw [P.target], ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    change P t ∈ V
    have ht_not0 : P t ≠ h₁ w := fun h ↦ ht.1.ne' (hP_inj (h.trans P.source.symm))
    have ht_not1 : P t ≠ h₂ w' := fun h ↦ ht.2.ne (hP_inj (h.trans P.target.symm))
    have hmem : P t ∈ (range sP ∪ range γ) ∪ range tP := by
      rw [← Path.trans_range, ← Path.trans_range]; exact mem_range_self t
    rcases hmem with (⟨s, hs⟩ | hzγ) | ⟨s, hs⟩
    · by_cases hs0 : s = 0
      · exact (ht_not0 (hs.symm.trans (hs0 ▸ sP.source))).elim
      · by_cases hs1 : s = 1
        · exact hs.symm ▸ hs1 ▸ sP.target.symm ▸ hRV (mem_range_self a)
        · exact hO₁_V (hs ▸ hσO s (lt_of_le_of_ne s.property.1 (Ne.symm hs0))
            (lt_of_le_of_ne s.property.2 hs1))
    · obtain ⟨s, -, hs⟩ := hγr ▸ hzγ; exact hs ▸ hRV (mem_range_self s)
    · by_cases hs0 : s = 0
      · exact hs.symm ▸ hs0 ▸ tP.source.symm ▸ hRV (mem_range_self b)
      · by_cases hs1 : s = 1
        · exact (ht_not1 (hs.symm.trans (hs1 ▸ tP.target))).elim
        · exact hO₂_V (hs ▸ hτO s (lt_of_le_of_ne s.property.1 (Ne.symm hs0))
            (lt_of_le_of_ne s.property.2 hs1))
  have hseg_C : ∀ (h : ℂ ≃ₜ ℂ) (w₀ w p : ℂ) (δ : ℝ),
      w ∈ ball w₀ δ ∩ sphere (0 : ℂ) 1 → p ∈ ball (0 : ℂ) 1 → p ∈ closedBall w₀ δ →
      h '' segment ℝ w p ⊆ h '' (closedBall (0 : ℂ) 1 ∩ closedBall w₀ δ) := by
    intro h w₀ w p δ ⟨hw_b, hw_S⟩ hp_b hp_cb
    refine image_mono fun z hz ↦ ⟨?_, ?_⟩
    · exact (convex_iff_segment_subset.mp (convex_closedBall (0 : ℂ) 1)
        (sphere_subset_closedBall hw_S) (ball_subset_closedBall hp_b)) hz
    · exact (convex_iff_segment_subset.mp (convex_closedBall w₀ δ)
        (ball_subset_closedBall hw_b) hp_cb) hz
  have hσ₁'_rng : range σ₁' = range σ₁ := rfl
  have hσ₂'_rng : range σ₂' = range σ₂ := rfl
  have hτ₁_rng : range τ₁ = range τ₁'.symm := rfl
  have hτ₂_rng : range τ₂ = range τ₂'.symm := rfl
  obtain ⟨β₁, hβ₁_inj, hβ₁_rng, hβ₁0, hβ₁1, hβ₁_U⟩ := hbuild a₁ b₁ R₁ γ₁ w₁ w₁' σ₁' τ₁
    hab₁ hγ₁_inj hγ₁_rng hR₁_V ha₁C hb₁C hmid₁
    (ha₁Not O₁ hO₁_open hO₁_sub) (hb₁Not O₂ hO₂_open hO₂_sub)
    hσ₁_inj (fun _ _ h ↦ unitInterval.symm_inj.mp (hτ₁'_inj h))
    (by rw [hσ₁'_rng, hσ₁_rng]; exact hseg_C h₁ w₁₀ w₁ p₁ δ₁ hw₁ hp₁.1 hp₁.2)
    (by rw [hτ₁_rng, Path.symm_range, hτ₁'_rng]
        exact hseg_C h₂ w₂₀ w₁' q₁ δ₂ hw₁' hq₁.1 hq₁.2)
    (fun t h0 h1 ↦ hσ₁_O t h0 h1)
    (fun t h0 h1 ↦ hτ₁'_O (unitInterval.symm t)
      (show (0 : ℝ) < 1 - (t : ℝ) by have : (t : ℝ) < 1 := h1; linarith)
      (show 1 - (t : ℝ) < 1 by have : (0 : ℝ) < (t : ℝ) := h0; linarith))
    hw₁ hw₁'
  obtain ⟨β₂, hβ₂_inj, hβ₂_rng, hβ₂0, hβ₂1, hβ₂_U⟩ := hbuild a₂ b₂ R₂ γ₂ w₂ w₂' σ₂' τ₂
    hab₂ hγ₂_inj hγ₂_rng hR₂_V ha₂C hb₂C hmid₂
    (ha₂Not O₁ hO₁_open hO₁_sub) (hb₂Not O₂ hO₂_open hO₂_sub)
    hσ₂_inj (fun _ _ h ↦ unitInterval.symm_inj.mp (hτ₂'_inj h))
    (by rw [hσ₂'_rng, hσ₂_rng]; exact hseg_C h₁ w₁₀ w₂ p₂ δ₁ hw₂ hp₂.1 hp₂.2)
    (by rw [hτ₂_rng, Path.symm_range, hτ₂'_rng]
        exact hseg_C h₂ w₂₀ w₂' q₂ δ₂ hw₂' hq₂.1 hq₂.2)
    (fun t h0 h1 ↦ hσ₂_O t h0 h1)
    (fun t h0 h1 ↦ hτ₂'_O (unitInterval.symm t)
      (show (0 : ℝ) < 1 - (t : ℝ) by have : (t : ℝ) < 1 := h1; linarith)
      (show 1 - (t : ℝ) < 1 by have : (0 : ℝ) < (t : ℝ) := h0; linarith))
    hw₂ hw₂'
  have hβ_disj : Disjoint (range β₁) (range β₂) := by
    rw [hβ₁_rng, hβ₂_rng]
    refine disjoint_image_of_injective hφ.injective ?_
    have hσ_disj : Disjoint (range σ₁') (range σ₂') := by
      rw [hσ₁'_rng, hσ₂'_rng, hσ₁_rng, hσ₂_rng, segment_symm (𝕜 := ℝ),
        segment_symm (𝕜 := ℝ) (x := w₂)]
      exact disjoint_image_of_injective h₁.injective hseg_p_disj
    have hτ_disj : Disjoint (range τ₁) (range τ₂) := by
      rw [hτ₁_rng, hτ₂_rng, Path.symm_range, Path.symm_range, hτ₁'_rng, hτ₂'_rng,
        segment_symm (𝕜 := ℝ), segment_symm (𝕜 := ℝ) (x := w₂')]
      exact disjoint_image_of_injective h₂.injective hseg_q_disj
    have hseg_disj_γ : ∀ (C O : Set ℂ) (a' b' : I) (R R' : C(I, ℂ))
        (γ' : Path (R' a') (R' b')) (η : C(I, ℂ)),
        range γ' = R' '' Icc a' b' → range R' ⊆ V → Disjoint (range R) (range R') →
        O ⊆ C → (∀ z ∈ range γ', z ∉ O) →
        (φ (η 0) ∈ G.carrier ∨ η 0 ∈ range R) → (φ (η 1) ∈ G.carrier ∨ η 1 ∈ range R) →
        (∀ t : I, (0 : I) < t → t < 1 → η t ∈ O) →
        Disjoint (range η) (range γ') := by
      intro C O a' b' R R' γ' η hγr' hR'V hRR' _ hγnotO h0 h1 hmidO
      rw [Set.disjoint_left]; rintro z ⟨t, rfl⟩ hzγ
      by_cases ht0 : t = 0
      · rcases h0 with hG | hR
        · obtain ⟨s, -, hs⟩ := hγr' ▸ hzγ
          exact connectedComponentIn_subset G.carrierᶜ x₀ (hs ▸ hR'V (mem_range_self s)) (ht0 ▸ hG)
        · obtain ⟨s, -, hs⟩ := hγr' ▸ hzγ
          exact Set.disjoint_left.mp hRR' (ht0 ▸ hR) ⟨s, hs⟩
      · by_cases ht1 : t = 1
        · rcases h1 with hG | hR
          · obtain ⟨s, -, hs⟩ := hγr' ▸ hzγ
            exact connectedComponentIn_subset G.carrierᶜ x₀
              (hs ▸ hR'V (mem_range_self s)) (ht1 ▸ hG)
          · obtain ⟨s, -, hs⟩ := hγr' ▸ hzγ
            exact Set.disjoint_left.mp hRR' (ht1 ▸ hR) ⟨s, hs⟩
        · exact hγnotO _ hzγ (hmidO t (lt_of_le_of_ne t.property.1 (Ne.symm ht0))
            (lt_of_le_of_ne t.property.2 ht1))
    have hγ₁_noO₁ : ∀ z ∈ range γ₁, z ∉ O₁ := fun z hz hO ↦ by
      obtain ⟨s, hs, hRs⟩ := hγ₁_rng ▸ hz
      rcases eq_or_lt_of_le hs.1 with rfl | hlt
      · exact ha₁Not O₁ hO₁_open hO₁_sub (hRs ▸ hO)
      · rcases eq_or_lt_of_le hs.2 with rfl | hgt
        · exact Set.disjoint_left.mp hC_disj (hO₁_sub (hRs ▸ hO)) hb₁C
        · exact (hmid₁ s ⟨hlt, hgt⟩).1 (hO₁_sub (hRs ▸ hO))
    have hγ₂_noO₁ : ∀ z ∈ range γ₂, z ∉ O₁ := fun z hz hO ↦ by
      obtain ⟨s, hs, hRs⟩ := hγ₂_rng ▸ hz
      rcases eq_or_lt_of_le hs.1 with rfl | hlt
      · exact ha₂Not O₁ hO₁_open hO₁_sub (hRs ▸ hO)
      · rcases eq_or_lt_of_le hs.2 with rfl | hgt
        · exact Set.disjoint_left.mp hC_disj (hO₁_sub (hRs ▸ hO)) hb₂C
        · exact (hmid₂ s ⟨hlt, hgt⟩).1 (hO₁_sub (hRs ▸ hO))
    have hγ₁_noO₂ : ∀ z ∈ range γ₁, z ∉ O₂ := fun z hz hO ↦ by
      obtain ⟨s, hs, hRs⟩ := hγ₁_rng ▸ hz
      rcases eq_or_lt_of_le hs.1 with rfl | hlt
      · exact Set.disjoint_left.mp hC_disj ha₁C (hO₂_sub (hRs ▸ hO))
      · rcases eq_or_lt_of_le hs.2 with rfl | hgt
        · exact hb₁Not O₂ hO₂_open hO₂_sub (hRs ▸ hO)
        · exact (hmid₁ s ⟨hlt, hgt⟩).2 (hO₂_sub (hRs ▸ hO))
    have hγ₂_noO₂ : ∀ z ∈ range γ₂, z ∉ O₂ := fun z hz hO ↦ by
      obtain ⟨s, hs, hRs⟩ := hγ₂_rng ▸ hz
      rcases eq_or_lt_of_le hs.1 with rfl | hlt
      · exact Set.disjoint_left.mp hC_disj ha₂C (hO₂_sub (hRs ▸ hO))
      · rcases eq_or_lt_of_le hs.2 with rfl | hgt
        · exact hb₂Not O₂ hO₂_open hO₂_sub (hRs ▸ hO)
        · exact (hmid₂ s ⟨hlt, hgt⟩).2 (hO₂_sub (hRs ▸ hO))
    have hσ₁γ₂ : Disjoint (range σ₁') (range γ₂) :=
      hseg_disj_γ C₁ O₁ a₂ b₂ R₁ R₂ γ₂ σ₁'.toContinuousMap hγ₂_rng hR₂_V hR_disj hO₁_sub hγ₂_noO₁
        (Or.inl (by obtain ⟨s, -, hs⟩ := h₁_arc w₁ ⟨ball_subset_ball hδ₁_r.le hw₁.1, hw₁.2⟩
                    rw [show σ₁'.toContinuousMap 0 = h₁ w₁ from σ₁'.source, ← hs]
                    exact (G.mem_carrier_iff _).mpr (Or.inr ⟨e₁, s, rfl⟩)))
        (Or.inr ⟨a₁, (show σ₁'.toContinuousMap 1 = R₁ a₁ from σ₁'.target).symm⟩)
        (fun t h0 h1 ↦ hσ₁_O t h0 h1)
    have hσ₂γ₁ : Disjoint (range σ₂') (range γ₁) :=
      hseg_disj_γ C₁ O₁ a₁ b₁ R₂ R₁ γ₁ σ₂'.toContinuousMap hγ₁_rng hR₁_V hR_disj.symm hO₁_sub
        hγ₁_noO₁
        (Or.inl (by obtain ⟨s, -, hs⟩ := h₁_arc w₂ ⟨ball_subset_ball hδ₁_r.le hw₂.1, hw₂.2⟩
                    rw [show σ₂'.toContinuousMap 0 = h₁ w₂ from σ₂'.source, ← hs]
                    exact (G.mem_carrier_iff _).mpr (Or.inr ⟨e₁, s, rfl⟩)))
        (Or.inr ⟨a₂, (show σ₂'.toContinuousMap 1 = R₂ a₂ from σ₂'.target).symm⟩)
        (fun t h0 h1 ↦ hσ₂_O t h0 h1)
    have hτ₁γ₂ : Disjoint (range τ₁) (range γ₂) :=
      hseg_disj_γ C₂ O₂ a₂ b₂ R₁ R₂ γ₂ τ₁.toContinuousMap hγ₂_rng hR₂_V hR_disj hO₂_sub hγ₂_noO₂
        (Or.inr (by rw [show τ₁.toContinuousMap 0 = R₁ b₁ from τ₁.source]; exact mem_range_self _))
        (Or.inl (by obtain ⟨s, -, hs⟩ := h₂_arc w₁' ⟨ball_subset_ball hδ₂_r.le hw₁'.1, hw₁'.2⟩
                    rw [show τ₁.toContinuousMap 1 = h₂ w₁' from τ₁.target, ← hs]
                    exact (G.mem_carrier_iff _).mpr (Or.inr ⟨e₂, s, rfl⟩)))
        (fun t h0 h1 ↦ hτ₁'_O (unitInterval.symm t)
          (show (0 : ℝ) < 1 - (t : ℝ) by have : (t : ℝ) < 1 := h1; linarith)
          (show 1 - (t : ℝ) < 1 by have : (0 : ℝ) < (t : ℝ) := h0; linarith))
    have hτ₂γ₁ : Disjoint (range τ₂) (range γ₁) :=
      hseg_disj_γ C₂ O₂ a₁ b₁ R₂ R₁ γ₁ τ₂.toContinuousMap hγ₁_rng hR₁_V hR_disj.symm hO₂_sub
        hγ₁_noO₂
        (Or.inr (by rw [show τ₂.toContinuousMap 0 = R₂ b₂ from τ₂.source]; exact mem_range_self _))
        (Or.inl (by obtain ⟨s, -, hs⟩ := h₂_arc w₂' ⟨ball_subset_ball hδ₂_r.le hw₂'.1, hw₂'.2⟩
                    rw [show τ₂.toContinuousMap 1 = h₂ w₂' from τ₂.target, ← hs]
                    exact (G.mem_carrier_iff _).mpr (Or.inr ⟨e₂, s, rfl⟩)))
        (fun t h0 h1 ↦ hτ₂'_O (unitInterval.symm t)
          (show (0 : ℝ) < 1 - (t : ℝ) by have : (t : ℝ) < 1 := h1; linarith)
          (show 1 - (t : ℝ) < 1 by have : (0 : ℝ) < (t : ℝ) := h0; linarith))
    have hσ₁τ₂ : Disjoint (range σ₁') (range τ₂) :=
      hC_disj.mono (by rw [hσ₁'_rng, hσ₁_rng]; exact hseg_C h₁ w₁₀ w₁ p₁ δ₁ hw₁ hp₁.1 hp₁.2)
        (by rw [hτ₂_rng, Path.symm_range, hτ₂'_rng]
            exact hseg_C h₂ w₂₀ w₂' q₂ δ₂ hw₂' hq₂.1 hq₂.2)
    have hτ₁σ₂ : Disjoint (range τ₁) (range σ₂') :=
      hC_disj.symm.mono
        (by rw [hτ₁_rng, Path.symm_range, hτ₁'_rng]
            exact hseg_C h₂ w₂₀ w₁' q₁ δ₂ hw₁' hq₁.1 hq₁.2)
        (by rw [hσ₂'_rng, hσ₂_rng]; exact hseg_C h₁ w₁₀ w₂ p₂ δ₁ hw₂ hp₂.1 hp₂.2)
    exact ((hσ_disj.union_left hσ₂γ₁.symm).union_left hτ₁σ₂).union_right
      ((hσ₁γ₂.union_left hγ_disj).union_left hτ₁γ₂) |>.union_right
      ((hσ₁τ₂.union_left hτ₂γ₁.symm).union_left hτ_disj)
  obtain ⟨s₁, hs₁, hs₁_eq⟩ := h₁_arc w₁ ⟨ball_subset_ball hδ₁_r.le hw₁.1, hw₁.2⟩
  obtain ⟨s₂, hs₂, hs₂_eq⟩ := h₁_arc w₂ ⟨ball_subset_ball hδ₁_r.le hw₂.1, hw₂.2⟩
  obtain ⟨s₁', hs₁', hs₁'_eq⟩ := h₂_arc w₁' ⟨ball_subset_ball hδ₂_r.le hw₁'.1, hw₁'.2⟩
  obtain ⟨s₂', hs₂', hs₂'_eq⟩ := h₂_arc w₂' ⟨ball_subset_ball hδ₂_r.le hw₂'.1, hw₂'.2⟩
  refine ⟨s₁, s₂, s₁', s₂', β₁, β₂, hs₁, hs₂,
    fun h ↦ hw12 (h₁.injective (hφ.injective
      (hs₁_eq.symm.trans ((congrArg (G.edge e₁) h).trans hs₂_eq)))),
    hs₁', hs₂',
    fun h ↦ hw12' (h₂.injective (hφ.injective
      (hs₁'_eq.symm.trans ((congrArg (G.edge e₂) h).trans hs₂'_eq)))),
    hβ₁_inj, hβ₂_inj, hβ_disj,
    hβ₁0.trans hs₁_eq.symm, hβ₂0.trans hs₂_eq.symm,
    hβ₁1.trans hs₁'_eq.symm, hβ₂1.trans hs₂'_eq.symm, hβ₁_U, hβ₂_U⟩

private def addTwoEdges {S : Type*} [TopologicalSpace S]
    (G : EmbeddedSurfaceGraph S) (β₁ β₂ : C(I, S))
    (hβ₁_inj : Function.Injective β₁) (hβ₂_inj : Function.Injective β₂)
    (hdisj : Disjoint (range β₁) (range β₂))
    (h10 : β₁ 0 ∈ G.verts) (h11 : β₁ 1 ∈ G.verts)
    (h20 : β₂ 0 ∈ G.verts) (h21 : β₂ 1 ∈ G.verts)
    (h1_mid : β₁ '' Ioo (0 : I) 1 ⊆ G.carrierᶜ)
    (h2_mid : β₂ '' Ioo (0 : I) 1 ⊆ G.carrierᶜ) : EmbeddedSurfaceGraph S where
  verts := G.verts
  numEdges := G.numEdges + 2
  edge i := Sum.elim G.edge (fun j : Fin 2 ↦ if j = 0 then β₁ else β₂) (finSumFinEquiv.symm i)
  edge_injective i := by
    cases finSumFinEquiv.symm i with
    | inl e => exact G.edge_injective e
    | inr j => dsimp only [Sum.elim]; split_ifs <;> assumption
  edge_endpoints i := by
    cases finSumFinEquiv.symm i with
    | inl e => exact G.edge_endpoints e
    | inr j => dsimp only [Sum.elim]; split_ifs <;> exact ⟨‹_›, ‹_›⟩
  edge_open_disjoint_verts i t ht := by
    cases finSumFinEquiv.symm i with
    | inl e => exact G.edge_open_disjoint_verts e t ht
    | inr j =>
      dsimp only [Sum.elim]; split_ifs <;> intro hv
      · exact h1_mid ⟨t, ht, rfl⟩ ((G.mem_carrier_iff _).mpr (Or.inl hv))
      · exact h2_mid ⟨t, ht, rfl⟩ ((G.mem_carrier_iff _).mpr (Or.inl hv))
  edge_open_disjoint_edge i₁ i₂ hne t₁ ht₁ t₂ heq := by
    have hsym : finSumFinEquiv.symm i₁ ≠ finSumFinEquiv.symm i₂ :=
      fun h ↦ hne (finSumFinEquiv.symm.injective h)
    cases h₁ : finSumFinEquiv.symm i₁ with
    | inl e₁ =>
      cases h₂ : finSumFinEquiv.symm i₂ with
      | inl e₂ =>
        rw [h₁, h₂] at heq hsym
        exact G.edge_open_disjoint_edge e₁ e₂ (fun h ↦ hsym (congrArg Sum.inl h)) t₁ ht₁ t₂ heq
      | inr j₂ =>
        rw [h₁, h₂] at heq; dsimp only [Sum.elim] at heq
        have hcar : G.edge e₁ t₁ ∈ G.carrier := (G.mem_carrier_iff _).mpr (Or.inr ⟨e₁, t₁, rfl⟩)
        have hnotV : G.edge e₁ t₁ ∉ G.verts := G.edge_open_disjoint_verts e₁ t₁ ht₁
        split_ifs at heq
        · by_cases ht20 : t₂ = 0
          · exact hnotV (heq ▸ ht20 ▸ h10)
          · by_cases ht21 : t₂ = 1
            · exact hnotV (heq ▸ ht21 ▸ h11)
            · exact h1_mid ⟨t₂, ⟨lt_of_le_of_ne t₂.property.1 (Ne.symm ht20),
                lt_of_le_of_ne t₂.property.2 ht21⟩, rfl⟩ (heq ▸ hcar)
        · by_cases ht20 : t₂ = 0
          · exact hnotV (heq ▸ ht20 ▸ h20)
          · by_cases ht21 : t₂ = 1
            · exact hnotV (heq ▸ ht21 ▸ h21)
            · exact h2_mid ⟨t₂, ⟨lt_of_le_of_ne t₂.property.1 (Ne.symm ht20),
                lt_of_le_of_ne t₂.property.2 ht21⟩, rfl⟩ (heq ▸ hcar)
    | inr j₁ =>
      cases h₂ : finSumFinEquiv.symm i₂ with
      | inl e₂ =>
        rw [h₁, h₂] at heq; dsimp only [Sum.elim] at heq
        have hcar : G.edge e₂ t₂ ∈ G.carrier := (G.mem_carrier_iff _).mpr (Or.inr ⟨e₂, t₂, rfl⟩)
        split_ifs at heq
        · exact h1_mid ⟨t₁, ht₁, rfl⟩ (heq.symm ▸ hcar)
        · exact h2_mid ⟨t₁, ht₁, rfl⟩ (heq.symm ▸ hcar)
      | inr j₂ =>
        rw [h₁, h₂] at heq hsym; dsimp only [Sum.elim] at heq
        have hj : j₁ ≠ j₂ := fun h ↦ hsym (congrArg Sum.inr h)
        fin_cases j₁ <;> fin_cases j₂
        · exact (hj rfl).elim
        · change β₁ t₁ = β₂ t₂ at heq
          exact Set.disjoint_left.mp hdisj ⟨t₁, rfl⟩ ⟨t₂, heq.symm⟩
        · change β₂ t₁ = β₁ t₂ at heq
          exact Set.disjoint_left.mp hdisj ⟨t₂, heq.symm⟩ ⟨t₁, rfl⟩
        · exact (hj rfl).elim

private lemma addTwoEdges_carrier {S : Type*} [TopologicalSpace S]
    (G : EmbeddedSurfaceGraph S) (β₁ β₂ : C(I, S))
    (hβ₁_inj : Function.Injective β₁) (hβ₂_inj : Function.Injective β₂)
    (hdisj : Disjoint (range β₁) (range β₂))
    (h10 : β₁ 0 ∈ G.verts) (h11 : β₁ 1 ∈ G.verts)
    (h20 : β₂ 0 ∈ G.verts) (h21 : β₂ 1 ∈ G.verts)
    (h1_mid : β₁ '' Ioo (0 : I) 1 ⊆ G.carrierᶜ) (h2_mid : β₂ '' Ioo (0 : I) 1 ⊆ G.carrierᶜ) :
    (addTwoEdges G β₁ β₂ hβ₁_inj hβ₂_inj hdisj h10 h11 h20 h21 h1_mid h2_mid).carrier =
      G.carrier ∪ range β₁ ∪ range β₂ := by
  ext x; rw [EmbeddedSurfaceGraph.mem_carrier_iff, mem_union, mem_union, G.mem_carrier_iff]
  constructor
  · rintro (hv | ⟨i, t, ht⟩)
    · exact Or.inl (Or.inl (Or.inl hv))
    · dsimp only [addTwoEdges] at ht
      cases h : finSumFinEquiv.symm i with
      | inl e => rw [h] at ht; exact Or.inl (Or.inl (Or.inr ⟨e, t, ht⟩))
      | inr j =>
        rw [h] at ht; dsimp only [Sum.elim] at ht; split_ifs at ht
        · exact Or.inl (Or.inr ⟨t, ht⟩)
        · exact Or.inr ⟨t, ht⟩
  · rintro (((hv | ⟨e, t, ht⟩) | ⟨t, ht⟩) | ⟨t, ht⟩)
    · exact Or.inl hv
    · refine Or.inr ⟨finSumFinEquiv (Sum.inl e), t, ?_⟩
      dsimp only [addTwoEdges]; simp [ht]
    · refine Or.inr ⟨finSumFinEquiv (Sum.inr 0), t, ?_⟩
      dsimp only [addTwoEdges]; simp [ht]
    · refine Or.inr ⟨finSumFinEquiv (Sum.inr 1), t, ?_⟩
      dsimp only [addTwoEdges]; simp [ht]

private lemma addTwoEdges_card_incEdges {S : Type*} [TopologicalSpace S] [DecidableEq S]
    (G : EmbeddedSurfaceGraph S) (β₁ β₂ : C(I, S))
    (hβ₁_inj : Function.Injective β₁) (hβ₂_inj : Function.Injective β₂)
    (hdisj : Disjoint (range β₁) (range β₂))
    (h10 : β₁ 0 ∈ G.verts) (h11 : β₁ 1 ∈ G.verts)
    (h20 : β₂ 0 ∈ G.verts) (h21 : β₂ 1 ∈ G.verts)
    (h1_mid : β₁ '' Ioo (0 : I) 1 ⊆ G.carrierᶜ) (h2_mid : β₂ '' Ioo (0 : I) 1 ⊆ G.carrierᶜ)
    (v : S) :
    ((addTwoEdges G β₁ β₂ hβ₁_inj hβ₂_inj hdisj h10 h11 h20 h21 h1_mid h2_mid).incEdges v).card =
      (G.incEdges v).card + if v = β₁ 0 ∨ v = β₁ 1 ∨ v = β₂ 0 ∨ v = β₂ 1 then 1 else 0 := by
  let G' := addTwoEdges G β₁ β₂ hβ₁_inj hβ₂_inj hdisj h10 h11 h20 h21 h1_mid h2_mid
  let sOld : Finset (Fin G'.numEdges) :=
    (G.incEdges v).image (fun e ↦ (finSumFinEquiv (Sum.inl e) : Fin G'.numEdges))
  have hsOld_card : sOld.card = (G.incEdges v).card :=
    Finset.card_image_of_injective _ (fun _ _ h ↦ Sum.inl.inj (finSumFinEquiv.injective h))
  let i1 : Fin G'.numEdges := finSumFinEquiv (Sum.inr 0)
  let i2 : Fin G'.numEdges := finSumFinEquiv (Sum.inr 1)
  have hi1_not : i1 ∉ sOld := by
    rintro h; obtain ⟨e, -, he⟩ := Finset.mem_image.mp h
    exact Sum.inl_ne_inr (finSumFinEquiv.injective he)
  have hi2_not : i2 ∉ sOld := by
    rintro h; obtain ⟨e, -, he⟩ := Finset.mem_image.mp h
    exact Sum.inl_ne_inr (finSumFinEquiv.injective he)
  have h12_excl : ¬ ((v = β₁ 0 ∨ v = β₁ 1) ∧ (v = β₂ 0 ∨ v = β₂ 1)) := by
    rintro ⟨h1, h2⟩
    have hv1 : v ∈ range β₁ := h1.elim (fun h ↦ ⟨0, h.symm⟩) (fun h ↦ ⟨1, h.symm⟩)
    have hv2 : v ∈ range β₂ := h2.elim (fun h ↦ ⟨0, h.symm⟩) (fun h ↦ ⟨1, h.symm⟩)
    exact Set.disjoint_left.mp hdisj hv1 hv2
  have hmem_iff : ∀ i : Fin G'.numEdges, i ∈ G'.incEdges v ↔
      i ∈ sOld ∨ (i = i1 ∧ (v = β₁ 0 ∨ v = β₁ 1)) ∨ (i = i2 ∧ (v = β₂ 0 ∨ v = β₂ 1)) := by
    intro i; rw [EmbeddedSurfaceGraph.mem_incEdges_iff]; dsimp only [G', addTwoEdges]
    cases h : finSumFinEquiv.symm i with
    | inl e =>
      have hi_eq : i = finSumFinEquiv (Sum.inl e) := (Equiv.symm_apply_eq _).mp h
      dsimp only [Sum.elim]
      constructor
      · intro hv; left; exact Finset.mem_image.mpr ⟨e, (G.mem_incEdges_iff v e).mpr hv, hi_eq.symm⟩
      · rintro (hm | ⟨hi, -⟩ | ⟨hi, -⟩)
        · obtain ⟨e', he', heq⟩ := Finset.mem_image.mp hm
          have : e' = e := Sum.inl.inj (finSumFinEquiv.injective (heq.trans hi_eq))
          exact (G.mem_incEdges_iff v e).mp (this ▸ he')
        · exact (Sum.inl_ne_inr (finSumFinEquiv.injective (hi_eq.symm.trans hi))).elim
        · exact (Sum.inl_ne_inr (finSumFinEquiv.injective (hi_eq.symm.trans hi))).elim
    | inr j =>
      have hi_eq : i = finSumFinEquiv (Sum.inr j) := (Equiv.symm_apply_eq _).mp h
      dsimp only [Sum.elim]; fin_cases j
      · have hi1 : i = i1 := hi_eq
        change β₁ 0 = v ∨ β₁ 1 = v ↔ _
        constructor
        · intro hv; right; left; exact ⟨hi1, hv.imp Eq.symm Eq.symm⟩
        · rintro (hm | ⟨-, hv⟩ | ⟨hi, -⟩)
          · exact (hi1_not (hi1 ▸ hm)).elim
          · exact hv.imp Eq.symm Eq.symm
          · have : (0 : Fin 2) = 1 := Sum.inr.inj (finSumFinEquiv.injective (hi1.symm.trans hi))
            omega
      · have hi2 : i = i2 := hi_eq
        change β₂ 0 = v ∨ β₂ 1 = v ↔ _
        constructor
        · intro hv; right; right; exact ⟨hi2, hv.imp Eq.symm Eq.symm⟩
        · rintro (hm | ⟨hi, -⟩ | ⟨-, hv⟩)
          · exact (hi2_not (hi2 ▸ hm)).elim
          · have : (1 : Fin 2) = 0 := Sum.inr.inj (finSumFinEquiv.injective (hi2.symm.trans hi))
            omega
          · exact hv.imp Eq.symm Eq.symm
  by_cases h1 : v = β₁ 0 ∨ v = β₁ 1
  · have h2 : ¬ (v = β₂ 0 ∨ v = β₂ 1) := fun h2 ↦ h12_excl ⟨h1, h2⟩
    have hset : G'.incEdges v = insert i1 sOld := by
      refine Finset.ext fun i ↦ ?_; rw [hmem_iff, Finset.mem_insert]; tauto
    have hcond : v = β₁ 0 ∨ v = β₁ 1 ∨ v = β₂ 0 ∨ v = β₂ 1 := by tauto
    rw [ite_eq_left_iff.mpr fun h ↦ (h hcond).elim]
    change (G'.incEdges v).card = _; rw [hset, Finset.card_insert_of_notMem hi1_not, hsOld_card]
  · by_cases h2 : v = β₂ 0 ∨ v = β₂ 1
    · have hset : G'.incEdges v = insert i2 sOld := by
        refine Finset.ext fun i ↦ ?_; rw [hmem_iff, Finset.mem_insert]; tauto
      have hcond : v = β₁ 0 ∨ v = β₁ 1 ∨ v = β₂ 0 ∨ v = β₂ 1 := by tauto
      rw [ite_eq_left_iff.mpr fun h ↦ (h hcond).elim]
      change (G'.incEdges v).card = _; rw [hset, Finset.card_insert_of_notMem hi2_not, hsOld_card]
    · have hset : G'.incEdges v = sOld := by
        refine Finset.ext fun i ↦ ?_; rw [hmem_iff]; tauto
      have hcond : ¬ (v = β₁ 0 ∨ v = β₁ 1 ∨ v = β₂ 0 ∨ v = β₂ 1) := by tauto
      rw [ite_eq_right_iff.mpr fun h ↦ (hcond h).elim]
      change (G'.incEdges v).card = _; rw [hset, hsOld_card, add_zero]

private lemma exists_merge_components_step
    {S : Type*} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [DecidableEq S]
    {N : ℕ} {φ : Fin N → ℂ → S}
    (hφ_open : ∀ i, IsOpenEmbedding (φ i)) (hφ_cov : ⋃ i, φ i '' ball (0 : ℂ) 1 = univ)
    (G : EmbeddedSurfaceGraph S) (hcc : G.CycleCover) (hfid : G.FaceInDisks φ)
    (hesc : G.ChartEscape φ)
    (hdeg : ∀ v ∈ G.verts, 2 ≤ (G.incEdges v).card ∧ (G.incEdges v).card ≤ 3)
    (hnc : ¬ IsConnected G.carrier) :
    ∃ G' : EmbeddedSurfaceGraph S,
      G'.CycleCover ∧ G'.FaceInDisks φ ∧ G'.ChartEscape φ ∧
      (∀ v ∈ G'.verts, 2 ≤ (G'.incEdges v).card ∧ (G'.incEdges v).card ≤ 3) ∧
      (G'.verts.image (connectedComponentIn G'.carrier)).card <
        (G.verts.image (connectedComponentIn G.carrier)).card := by
  classical
  obtain ⟨v₀, hv₀, x₀, hx₀, i₀, hU_sub, hmeet₁, hmeet₂⟩ :=
    exists_face_connecting_components hφ_open hφ_cov G hfid hesc hnc
  let K₁ : Set S := connectedComponentIn G.carrier v₀
  let K₂ : Set S := G.carrier \ K₁
  have hedge_comp : ∀ e : Fin G.numEdges, ∀ x y : S, x ∈ range (G.edge e) → y ∈ range (G.edge e) →
      connectedComponentIn G.carrier x = connectedComponentIn G.carrier y := by
    intro e x y hx hy
    have hsub : range (G.edge e) ⊆ G.carrier := fun _ ⟨s, hs⟩ ↦
      hs ▸ (G.mem_carrier_iff _).mpr (Or.inr ⟨e, s, rfl⟩)
    exact connectedComponentIn_eq
      ((isConnected_range (G.edge e).continuous).isPreconnected.subset_connectedComponentIn
        hx hsub hy)
  have hK₁_edge : ∀ e : Fin G.numEdges,
      (range (G.edge e) ∩ K₁).Nonempty → range (G.edge e) ⊆ K₁ := by
    rintro e ⟨p, hpE, hp1⟩ q hqE
    have hq_car : q ∈ G.carrier :=
      let ⟨t, ht⟩ := hqE; ht ▸ (G.mem_carrier_iff _).mpr (Or.inr ⟨e, t, rfl⟩)
    have hp_eq : K₁ = connectedComponentIn G.carrier p := connectedComponentIn_eq hp1
    rw [hp_eq, hedge_comp e p q hpE hqE]
    exact mem_connectedComponentIn hq_car
  have hK₂_edge : ∀ e : Fin G.numEdges,
      (range (G.edge e) ∩ K₂).Nonempty → range (G.edge e) ⊆ K₂ := by
    rintro e ⟨p, hpE, -, hp_not1⟩ q hqE
    refine ⟨let ⟨t, ht⟩ := hqE; ht ▸ (G.mem_carrier_iff _).mpr (Or.inr ⟨e, t, rfl⟩),
      fun hq1 ↦ hp_not1 (hK₁_edge e ⟨q, hqE, hq1⟩ hpE)⟩
  obtain ⟨e₁, t₁, ht₁, h1_cl, he₁_K₁⟩ := exists_edge_interior_on_face_boundary (hφ_open i₀)
    G hcc hU_sub (connectedComponentIn_subset G.carrier v₀) hK₁_edge hmeet₁
  obtain ⟨e₂, t₂, ht₂, h2_cl, he₂_K₂⟩ := exists_edge_interior_on_face_boundary (hφ_open i₀)
    G hcc hU_sub sdiff_subset hK₂_edge hmeet₂
  have he12 : e₁ ≠ e₂ := fun heq ↦
    (he₂_K₂ (mem_range_self 0)).2 (heq ▸ he₁_K₁ (mem_range_self 0))
  obtain ⟨s₁, s₂, s₁', s₂', β₁, β₂, hs₁, hs₂, hs12, hs₁', hs₂', hs12',
    hβ₁_inj, hβ₂_inj, hβ_disj, hβ₁0, hβ₂0, hβ₁1, hβ₂1, hβ₁_U, hβ₂_U⟩ :=
    exists_two_disjoint_bridges_in_face (hφ_open i₀) G hx₀ hU_sub he12 ht₁ ht₂ h1_cl h2_cl
  obtain ⟨G₁, hG₁_v, hG₁_c, hG₁_d1, hG₁_d2, hG₁_old, hG₁_keep⟩ :=
    exists_subdivide_at_two G e₁ hs₁ hs₂ hs12
  obtain ⟨i₂, hi₂⟩ := hG₁_keep e₂ he12.symm
  obtain ⟨G₂, hG₂_v, hG₂_c, hG₂_d1', hG₂_d2', hG₂_old, -⟩ :=
    exists_subdivide_at_two G₁ i₂ hs₁' hs₂' hs12'
  rw [hi₂] at hG₂_v hG₂_d1' hG₂_d2'
  have hG₂_car : G₂.carrier = G.carrier := hG₂_c.trans hG₁_c
  have ha1_v : β₁ 0 ∈ G₂.verts := by
    rw [hG₂_v, hG₁_v, hβ₁0]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have ha2_v : β₂ 0 ∈ G₂.verts := by
    rw [hG₂_v, hG₁_v, hβ₂0]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
  have hb1_v : β₁ 1 ∈ G₂.verts := by rw [hG₂_v, hβ₁1]; exact Finset.mem_insert_self _ _
  have hb2_v : β₂ 1 ∈ G₂.verts := by
    rw [hG₂_v, hβ₂1]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hβ₁_mid : β₁ '' Ioo (0 : I) 1 ⊆ G₂.carrierᶜ :=
    hG₂_car.symm ▸ hβ₁_U.trans (connectedComponentIn_subset G.carrierᶜ x₀)
  have hβ₂_mid : β₂ '' Ioo (0 : I) 1 ⊆ G₂.carrierᶜ :=
    hG₂_car.symm ▸ hβ₂_U.trans (connectedComponentIn_subset G.carrierᶜ x₀)
  let G' := addTwoEdges G₂ β₁ β₂ hβ₁_inj hβ₂_inj hβ_disj ha1_v hb1_v ha2_v hb2_v hβ₁_mid hβ₂_mid
  have hG'_car : G'.carrier = G.carrier ∪ range β₁ ∪ range β₂ := by
    dsimp only [G']; rw [addTwoEdges_carrier, hG₂_car]
  have hG_sub_G' : G.carrier ⊆ G'.carrier := by
    rw [hG'_car]; exact subset_union_left.trans subset_union_left
  refine ⟨G', ?_, ?_, ?_, ?_, ?_⟩
  · have hJ_bridges : ∃ C : Set S, C ⊆ G'.carrier ∧ IsJordanCurve C ∧
        range β₁ ⊆ C ∧ range β₂ ⊆ C := by
      have hseg_Ioo : ∀ {a b : I} (t : I), a ∈ Ioo (0 : I) 1 → b ∈ Ioo (0 : I) 1 →
          segParam a b t ∈ Ioo (0 : I) 1 := by
        intro a b t ha hb
        have ha0 : (0 : ℝ) < a := ha.1; have ha1 : (a : ℝ) < 1 := ha.2
        have hb0 : (0 : ℝ) < b := hb.1; have hb1 : (b : ℝ) < 1 := hb.2
        have ht0 : (0 : ℝ) ≤ t := t.property.1; have ht1 : (t : ℝ) ≤ 1 := t.property.2
        constructor
        · change (0 : ℝ) < (1 - (t : ℝ)) * a + t * b
          by_cases h : (t : ℝ) = 0
          · rw [h]; linarith
          · nlinarith [mul_pos (lt_of_le_of_ne ht0 (Ne.symm h)) hb0,
              mul_nonneg (sub_nonneg.mpr ht1) ha0.le]
        · change (1 - (t : ℝ)) * a + t * b < 1
          by_cases h : (t : ℝ) = 0
          · rw [h]; linarith
          · nlinarith [mul_pos (lt_of_le_of_ne ht0 (Ne.symm h)) (sub_pos.mpr hb1),
              mul_nonneg (sub_nonneg.mpr ht1) (sub_pos.mpr ha1).le]
      let β₁P : Path (β₁ 0) (β₁ 1) := ⟨β₁, rfl, rfl⟩
      let β₂P : Path (β₂ 0) (β₂ 1) := ⟨β₂, rfl, rfl⟩
      let α₁ : Path (β₁ 0) (β₂ 0) :=
        ⟨(G.edge e₁).comp (segParam s₁ s₂),
          by change G.edge e₁ (segParam s₁ s₂ 0) = β₁ 0; rw [segParam_zero, hβ₁0],
          by change G.edge e₁ (segParam s₁ s₂ 1) = β₂ 0; rw [segParam_one, hβ₂0]⟩
      let α₂ : Path (β₁ 1) (β₂ 1) :=
        ⟨(G.edge e₂).comp (segParam s₁' s₂'),
          by change G.edge e₂ (segParam s₁' s₂' 0) = β₁ 1; rw [segParam_zero, hβ₁1],
          by change G.edge e₂ (segParam s₁' s₂' 1) = β₂ 1; rw [segParam_one, hβ₂1]⟩
      have hα₁_sub : range α₁ ⊆ G.edge e₁ '' Ioo (0 : I) 1 := fun _ ⟨t, ht⟩ ↦
        ⟨segParam s₁ s₂ t, hseg_Ioo t hs₁ hs₂, ht⟩
      have hα₂_sub : range α₂ ⊆ G.edge e₂ '' Ioo (0 : I) 1 := fun _ ⟨t, ht⟩ ↦
        ⟨segParam s₁' s₂' t, hseg_Ioo t hs₁' hs₂', ht⟩
      have hα_disj : Disjoint (range α₁) (range α₂) := by
        rw [Set.disjoint_left]; rintro _ h1 h2
        obtain ⟨u₁, hu₁, rfl⟩ := hα₁_sub h1; obtain ⟨u₂, -, heq⟩ := hα₂_sub h2
        exact G.edge_open_disjoint_edge e₁ e₂ he12 u₁ hu₁ u₂ heq.symm
      have hP12_inj : Function.Injective (β₁P.symm.trans α₁) :=
        injective_path_trans (fun _ _ h ↦ unitInterval.symm_inj.mp (hβ₁_inj h))
          ((G.edge_injective e₁).comp (segParam_injective hs12)) (by
            rintro y ⟨hy1, hyα⟩; rw [Path.symm_range] at hy1; obtain ⟨t, rfl⟩ := hy1
            by_cases ht0 : t = 0
            · exact congrArg β₁ ht0
            · by_cases ht1 : t = 1
              · obtain ⟨u, hu, heq⟩ := hα₁_sub hyα
                exact (G.edge_open_disjoint_edge e₁ e₂ he12 u hu s₁'
                  (heq.trans ((congrArg β₁ ht1).trans hβ₁1))).elim
              · obtain ⟨u, -, heq⟩ := hα₁_sub hyα
                exact (connectedComponentIn_subset G.carrierᶜ x₀
                  (hβ₁_U ⟨t, ⟨lt_of_le_of_ne t.property.1 (Ne.symm ht0),
                    lt_of_le_of_ne t.property.2 ht1⟩, rfl⟩)
                  (heq ▸ (G.mem_carrier_iff _).mpr (Or.inr ⟨e₁, u, rfl⟩))).elim)
      let P₁ : Path (β₁ 1) (β₂ 1) := (β₁P.symm.trans α₁).trans β₂P
      have hP₁_inj : Function.Injective P₁ := injective_path_trans hP12_inj hβ₂_inj (by
        rintro y ⟨hy12, ⟨t, rfl⟩⟩; rw [Path.trans_range, Path.symm_range] at hy12
        rcases hy12 with hy1 | hyα
        · exact (Set.disjoint_left.mp hβ_disj hy1 (mem_range_self t)).elim
        · by_cases ht0 : t = 0
          · exact congrArg β₂ ht0
          · by_cases ht1 : t = 1
            · obtain ⟨u, hu, heq⟩ := hα₁_sub hyα
              exact (G.edge_open_disjoint_edge e₁ e₂ he12 u hu s₂'
                (heq.trans ((congrArg β₂ ht1).trans hβ₂1))).elim
            · obtain ⟨u, -, heq⟩ := hα₁_sub hyα
              exact (connectedComponentIn_subset G.carrierᶜ x₀
                (hβ₂_U ⟨t, ⟨lt_of_le_of_ne t.property.1 (Ne.symm ht0),
                  lt_of_le_of_ne t.property.2 ht1⟩, rfl⟩)
                (heq ▸ (G.mem_carrier_iff _).mpr (Or.inr ⟨e₁, u, rfl⟩))).elim)
      have hP_inter : range P₁ ∩ range α₂ = {β₁ 1, β₂ 1} := by
        ext y; simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff]
        constructor
        · rintro ⟨hy1, hy2⟩; dsimp only [P₁] at hy1
          rw [Path.trans_range, Path.trans_range, Path.symm_range] at hy1
          rcases hy1 with (⟨t, rfl⟩ | hyα₁) | ⟨t, rfl⟩
          · by_cases ht1 : t = 1
            · exact Or.inl (congrArg β₁ ht1)
            · by_cases ht0 : t = 0
              · obtain ⟨u, hu, heq⟩ := hα₂_sub hy2
                exact (G.edge_open_disjoint_edge e₂ e₁ he12.symm u hu s₁
                  (heq.trans ((congrArg β₁ ht0).trans hβ₁0))).elim
              · obtain ⟨u, -, heq⟩ := hα₂_sub hy2
                exact (connectedComponentIn_subset G.carrierᶜ x₀
                  (hβ₁_U ⟨t, ⟨lt_of_le_of_ne t.property.1 (Ne.symm ht0),
                    lt_of_le_of_ne t.property.2 ht1⟩, rfl⟩)
                  (heq ▸ (G.mem_carrier_iff _).mpr (Or.inr ⟨e₂, u, rfl⟩))).elim
          · exact (Set.disjoint_left.mp hα_disj hyα₁ hy2).elim
          · by_cases ht1 : t = 1
            · exact Or.inr (congrArg β₂ ht1)
            · by_cases ht0 : t = 0
              · obtain ⟨u, hu, heq⟩ := hα₂_sub hy2
                exact (G.edge_open_disjoint_edge e₂ e₁ he12.symm u hu s₂
                  (heq.trans ((congrArg β₂ ht0).trans hβ₂0))).elim
              · obtain ⟨u, -, heq⟩ := hα₂_sub hy2
                exact (connectedComponentIn_subset G.carrierᶜ x₀
                  (hβ₂_U ⟨t, ⟨lt_of_le_of_ne t.property.1 (Ne.symm ht0),
                    lt_of_le_of_ne t.property.2 ht1⟩, rfl⟩)
                  (heq ▸ (G.mem_carrier_iff _).mpr (Or.inr ⟨e₂, u, rfl⟩))).elim
        · rintro (rfl | rfl)
          · exact ⟨⟨0, P₁.source⟩, ⟨0, α₂.source⟩⟩
          · exact ⟨⟨1, P₁.target⟩, ⟨1, α₂.target⟩⟩
      refine ⟨range P₁ ∪ range α₂, ?_,
        isJordanCurve_range_union_range_of_inter_eq_pair hP₁_inj
          ((G.edge_injective e₂).comp (segParam_injective hs12')) hP_inter,
        fun y hy ↦ Or.inl (by
          dsimp only [P₁]; rw [Path.trans_range, Path.trans_range, Path.symm_range]
          exact Or.inl (Or.inl hy)),
        fun y hy ↦ Or.inl (by
          dsimp only [P₁]; rw [Path.trans_range, Path.trans_range, Path.symm_range]
          exact Or.inr hy)⟩
      rw [hG'_car]; dsimp only [P₁]
      rw [Path.trans_range, Path.trans_range, Path.symm_range]
      rintro y (((hy | hy) | hy) | hy)
      · exact Or.inl (Or.inr hy)
      · obtain ⟨u, -, rfl⟩ := hα₁_sub hy
        exact Or.inl (Or.inl ((G.mem_carrier_iff _).mpr (Or.inr ⟨e₁, u, rfl⟩)))
      · exact Or.inr hy
      · obtain ⟨u, -, rfl⟩ := hα₂_sub hy
        exact Or.inl (Or.inl ((G.mem_carrier_iff _).mpr (Or.inr ⟨e₂, u, rfl⟩)))
    intro x hx; rw [hG'_car] at hx
    rcases hx with (hxG | hx1) | hx2
    · obtain ⟨C, hCG, hCJ, hxC⟩ := hcc x hxG
      exact ⟨C, hCG.trans hG_sub_G', hCJ, hxC⟩
    · obtain ⟨C, hC_sub, hCJ, hC1, -⟩ := hJ_bridges; exact ⟨C, hC_sub, hCJ, hC1 hx1⟩
    · obtain ⟨C, hC_sub, hCJ, -, hC2⟩ := hJ_bridges; exact ⟨C, hC_sub, hCJ, hC2 hx2⟩
  · -- `G'.FaceInDisks φ`
    intro x hx
    have hxG : x ∈ G.carrierᶜ := fun h ↦ hx (hG_sub_G' h)
    obtain ⟨i, hi⟩ := hfid x hxG
    refine ⟨i, (closure_mono ?_).trans hi⟩
    exact connectedComponentIn_mono x (compl_subset_compl.mpr hG_sub_G')
  · -- `G'.ChartEscape φ`
    intro i; obtain ⟨C, hCG, hCJ, hC_esc⟩ := hesc i
    exact ⟨C, hCG.trans hG_sub_G', hCJ, hC_esc⟩
  · -- `2 ≤ deg ≤ 3`
    intro v hv
    have hv' : v ∈ G₂.verts := hv
    have hcard := addTwoEdges_card_incEdges G₂ β₁ β₂ hβ₁_inj hβ₂_inj hβ_disj
      ha1_v hb1_v ha2_v hb2_v hβ₁_mid hβ₂_mid v
    change (G'.incEdges v).card = _ at hcard
    rw [hG₂_v, hG₁_v] at hv'
    rcases Finset.mem_insert.mp hv' with rfl | hv'
    · rw [hcard, hG₂_d1', ite_eq_left_iff.mpr fun h ↦ (h (Or.inr (Or.inl hβ₁1.symm))).elim]; omega
    · rcases Finset.mem_insert.mp hv' with rfl | hv'
      · rw [hcard, hG₂_d2',
          ite_eq_left_iff.mpr fun h ↦ (h (Or.inr (Or.inr (Or.inr hβ₂1.symm)))).elim]; omega
      · rcases Finset.mem_insert.mp hv' with rfl | hv'
        · rw [hcard, hG₂_old _ (hG₁_v ▸ Finset.mem_insert_self _ _), hG₁_d1,
            ite_eq_left_iff.mpr fun h ↦ (h (Or.inl hβ₁0.symm)).elim]; omega
        · rcases Finset.mem_insert.mp hv' with rfl | hv'
          · rw [hcard, hG₂_old _ (hG₁_v ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)),
              hG₁_d2, ite_eq_left_iff.mpr fun h ↦ (h (Or.inr (Or.inr (Or.inl hβ₂0.symm)))).elim]
            omega
          · have hnot4 : ¬ (v = β₁ 0 ∨ v = β₁ 1 ∨ v = β₂ 0 ∨ v = β₂ 1) := by
              rintro (rfl | rfl | rfl | rfl)
              · exact G.edge_open_disjoint_verts e₁ s₁ hs₁ (hβ₁0 ▸ hv')
              · exact G.edge_open_disjoint_verts e₂ s₁' hs₁' (hβ₁1 ▸ hv')
              · exact G.edge_open_disjoint_verts e₁ s₂ hs₂ (hβ₂0 ▸ hv')
              · exact G.edge_open_disjoint_verts e₂ s₂' hs₂' (hβ₂1 ▸ hv')
            rw [hcard, ite_eq_right_iff.mpr fun h ↦ (hnot4 h).elim, add_zero,
              hG₂_old _ (hG₁_v ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hv')),
              hG₁_old _ hv']
            exact hdeg v hv'
  · -- Component count strictly decreases!
    let w₁ : S := G.edge e₁ 0; let w₂ : S := G.edge e₂ 0
    have hw₁ : w₁ ∈ G.verts := (G.edge_endpoints e₁).1
    have hw₂ : w₂ ∈ G.verts := (G.edge_endpoints e₂).1
    have hw12_ne : connectedComponentIn G.carrier w₁ ≠ connectedComponentIn G.carrier w₂ := by
      intro heq
      have h1 : w₁ ∈ K₁ := he₁_K₁ (mem_range_self 0)
      have h2 : w₂ ∈ K₁ := by
        have hw1_eq : K₁ = connectedComponentIn G.carrier w₁ := connectedComponentIn_eq h1
        rw [hw1_eq, heq]
        exact mem_connectedComponentIn ((G.mem_carrier_iff _).mpr (Or.inl hw₂))
      exact (he₂_K₂ (mem_range_self 0)).2 h2
    have hG_to_G' : ∀ u v : S,
        connectedComponentIn G.carrier u = connectedComponentIn G.carrier v →
        u ∈ G.carrier → connectedComponentIn G'.carrier u = connectedComponentIn G'.carrier v := by
      intro u v heq hu
      have hv_in : v ∈ connectedComponentIn G.carrier u := by
        have hvG : v ∈ G.carrier := by
          by_contra hnv
          have := connectedComponentIn_eq_empty hnv
          rw [← heq] at this
          exact (this.subset (mem_connectedComponentIn hu)).elim
        rw [heq]; exact mem_connectedComponentIn hvG
      exact connectedComponentIn_eq (connectedComponentIn_mono u hG_sub_G' hv_in)
    have hw12_eq' : connectedComponentIn G'.carrier w₁ = connectedComponentIn G'.carrier w₂ := by
      have h1_a : connectedComponentIn G'.carrier w₁ = connectedComponentIn G'.carrier (β₁ 0) :=
        hG_to_G' w₁ (β₁ 0) (hedge_comp e₁ w₁ (β₁ 0) ⟨0, rfl⟩ ⟨s₁, hβ₁0.symm⟩)
          ((G.mem_carrier_iff _).mpr (Or.inl hw₁))
      have hβ₁_sub : range β₁ ⊆ G'.carrier := by
        rw [hG'_car]; exact subset_union_right.trans subset_union_left
      have h_ab : connectedComponentIn G'.carrier (β₁ 0) = connectedComponentIn G'.carrier (β₁ 1) :=
        connectedComponentIn_eq
          ((isConnected_range β₁.continuous).isPreconnected.subset_connectedComponentIn
            ⟨0, rfl⟩ hβ₁_sub ⟨1, rfl⟩)
      have hb_2 : connectedComponentIn G'.carrier (β₁ 1) = connectedComponentIn G'.carrier w₂ :=
        hG_to_G' (β₁ 1) w₂ (hedge_comp e₂ (β₁ 1) w₂ ⟨s₁', hβ₁1.symm⟩ ⟨0, rfl⟩)
          (hβ₁1 ▸ (G.mem_carrier_iff _).mpr (Or.inr ⟨e₂, s₁', rfl⟩))
      exact h1_a.trans (h_ab.trans hb_2)
    have hverts_eq : G'.verts.image (connectedComponentIn G'.carrier) =
        G.verts.image (connectedComponentIn G'.carrier) := by
      refine Finset.ext fun C ↦ ⟨fun hC ↦ ?_, fun hC ↦ ?_⟩
      · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hC
        have hv' : v ∈ G₂.verts := hv; rw [hG₂_v, hG₁_v] at hv'
        rcases Finset.mem_insert.mp hv' with rfl | hv'
        · exact Finset.mem_image.mpr ⟨w₂, hw₂,
            (hG_to_G' _ _ (hedge_comp e₂ _ w₂ ⟨s₁', rfl⟩ ⟨0, rfl⟩)
              ((G.mem_carrier_iff _).mpr (Or.inr ⟨e₂, s₁', rfl⟩))).symm⟩
        · rcases Finset.mem_insert.mp hv' with rfl | hv'
          · exact Finset.mem_image.mpr ⟨w₂, hw₂,
              (hG_to_G' _ _ (hedge_comp e₂ _ w₂ ⟨s₂', rfl⟩ ⟨0, rfl⟩)
                ((G.mem_carrier_iff _).mpr (Or.inr ⟨e₂, s₂', rfl⟩))).symm⟩
          · rcases Finset.mem_insert.mp hv' with rfl | hv'
            · exact Finset.mem_image.mpr ⟨w₁, hw₁,
                (hG_to_G' _ _ (hedge_comp e₁ _ w₁ ⟨s₁, rfl⟩ ⟨0, rfl⟩)
                  ((G.mem_carrier_iff _).mpr (Or.inr ⟨e₁, s₁, rfl⟩))).symm⟩
            · rcases Finset.mem_insert.mp hv' with rfl | hv'
              · exact Finset.mem_image.mpr ⟨w₁, hw₁,
                  (hG_to_G' _ _ (hedge_comp e₁ _ w₁ ⟨s₂, rfl⟩ ⟨0, rfl⟩)
                    ((G.mem_carrier_iff _).mpr (Or.inr ⟨e₁, s₂, rfl⟩))).symm⟩
              · exact Finset.mem_image.mpr ⟨v, hv', rfl⟩
      · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hC
        refine Finset.mem_image.mpr ⟨v, ?_, rfl⟩
        change v ∈ G₂.verts; rw [hG₂_v, hG₁_v]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hv)))
    rw [hverts_eq]
    let S₁ := (G.verts.image (connectedComponentIn G.carrier)).erase
      (connectedComponentIn G.carrier w₂)
    let f : Set S → Set S := fun K ↦
      if h : ∃ v ∈ G.verts, connectedComponentIn G.carrier v = K then
        connectedComponentIn G'.carrier h.choose
      else ∅
    have hsub_img : G.verts.image (connectedComponentIn G'.carrier) ⊆ S₁.image f := by
      intro C hC; obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hC
      by_cases hvw2 : connectedComponentIn G.carrier v = connectedComponentIn G.carrier w₂
      · refine Finset.mem_image.mpr ⟨connectedComponentIn G.carrier w₁,
          Finset.mem_erase.mpr ⟨hw12_ne, Finset.mem_image.mpr ⟨w₁, hw₁, rfl⟩⟩, ?_⟩
        dsimp only [f]; split_ifs with hex
        · exact (hG_to_G' _ w₁ hex.choose_spec.2
            ((G.mem_carrier_iff _).mpr (Or.inl hex.choose_spec.1))).trans
            (hw12_eq'.trans (hG_to_G' v w₂ hvw2 ((G.mem_carrier_iff _).mpr (Or.inl hv))).symm)
        · exact (hex ⟨w₁, hw₁, rfl⟩).elim
      · refine Finset.mem_image.mpr ⟨connectedComponentIn G.carrier v,
          Finset.mem_erase.mpr ⟨hvw2, Finset.mem_image.mpr ⟨v, hv, rfl⟩⟩, ?_⟩
        dsimp only [f]; split_ifs with hex
        · exact hG_to_G' _ v hex.choose_spec.2
            ((G.mem_carrier_iff _).mpr (Or.inl hex.choose_spec.1))
        · exact (hex ⟨v, hv, rfl⟩).elim
    calc (G.verts.image (connectedComponentIn G'.carrier)).card
        ≤ (S₁.image f).card := Finset.card_le_card hsub_img
      _ ≤ S₁.card := Finset.card_image_le
      _ < (G.verts.image (connectedComponentIn G.carrier)).card :=
          Finset.card_erase_lt_of_mem (Finset.mem_image.mpr ⟨w₂, hw₂, rfl⟩)

end TwoBridgeSurgery

/-! ### 3. Connected Cubic and Simple Bipartite Connected Cubic Surface Graphs -/

section ConnectedSimpleCubic

/-- **Connected cubic surface graph theorem**: every compact connected Hausdorff 2-manifold `S`
admits a finite atlas `φ : Fin N → ℂ → S` and a connected embedded surface graph `G` satisfying
`CycleCover`, `FaceInDisks φ`, `ChartEscape φ`, and `2 ≤ (G.incEdges v).card ≤ 3` at every
vertex `v ∈ G.verts`. -/
theorem exists_connected_cubic_surfaceGraph
    {S E : Type*} [TopologicalSpace S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
    [DecidableEq S] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E S] (hE : Module.finrank ℝ E = 2) :
    ∃ (N : ℕ) (φ : Fin N → ℂ → S) (G : EmbeddedSurfaceGraph S),
      (∀ i, IsOpenEmbedding (φ i)) ∧
      (⋃ i, φ i '' ball (0 : ℂ) 1 = univ) ∧
      IsConnected G.carrier ∧
      G.CycleCover ∧ G.FaceInDisks φ ∧ G.ChartEscape φ ∧
      ∀ v ∈ G.verts, 2 ≤ (G.incEdges v).card ∧ (G.incEdges v).card ≤ 3 := by
  classical
  obtain ⟨N, φ, G₀, hφ_open, hφ_cov, hcc₀, hfid₀, hesc₀, hdeg₀⟩ :=
    exists_cubic_surfaceGraph (S := S) hE
  have hind : ∀ k : ℕ, ∀ G : EmbeddedSurfaceGraph S,
      G.CycleCover → G.FaceInDisks φ → G.ChartEscape φ →
      (∀ v ∈ G.verts, 2 ≤ (G.incEdges v).card ∧ (G.incEdges v).card ≤ 3) →
      (G.verts.image (connectedComponentIn G.carrier)).card = k →
      ∃ G' : EmbeddedSurfaceGraph S,
        IsConnected G'.carrier ∧ G'.CycleCover ∧ G'.FaceInDisks φ ∧ G'.ChartEscape φ ∧
        ∀ v ∈ G'.verts, 2 ≤ (G'.incEdges v).card ∧ (G'.incEdges v).card ≤ 3 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro G hcc hfid hesc hdeg hk
      by_cases hconn : IsConnected G.carrier
      · exact ⟨G, hconn, hcc, hfid, hesc, hdeg⟩
      · obtain ⟨G', hcc', hfid', hesc', hdeg', hlt⟩ :=
          exists_merge_components_step hφ_open hφ_cov G hcc hfid hesc hdeg hconn
        exact ih _ (hk ▸ hlt) G' hcc' hfid' hesc' hdeg' rfl
  obtain ⟨G, hconn, hcc, hfid, hesc, hdeg⟩ := hind _ G₀ hcc₀ hfid₀ hesc₀ hdeg₀ rfl
  exact ⟨N, φ, G, hφ_open, hφ_cov, hconn, hcc, hfid, hesc, hdeg⟩

/-- The midpoint `1 / 2` of the unit interval `I`. -/
def unitMidpoint : I := ⟨(1 : ℝ) / 2, by norm_num, by norm_num⟩

private lemma unitMidpoint_mem_Ioo : unitMidpoint ∈ Ioo (0 : I) 1 :=
  ⟨show (0 : ℝ) < 1 / 2 by norm_num, show (1 / 2 : ℝ) < 1 by norm_num⟩

/-- Subdivide every edge of an embedded surface graph at its midpoint `1 / 2`.
The resulting graph has the exact same carrier, is bipartite (original vertices vs. midpoints),
has no parallel edges, and preserves `2 ≤ deg ≤ 3` (new midpoints have degree `2`). -/
def EmbeddedSurfaceGraph.subdivideMidpoints {S : Type*} [TopologicalSpace S] [DecidableEq S]
    (G : EmbeddedSurfaceGraph S) : EmbeddedSurfaceGraph S where
  verts := G.verts ∪ Finset.univ.image fun e : Fin G.numEdges ↦ G.edge e unitMidpoint
  numEdges := G.numEdges + G.numEdges
  edge i := Sum.elim
    (fun e ↦ (G.edge e).comp (segParam 0 unitMidpoint))
    (fun e ↦ (G.edge e).comp (segParam unitMidpoint 1))
    (finSumFinEquiv.symm i)
  edge_injective i := by
    cases finSumFinEquiv.symm i with
    | inl e => exact (G.edge_injective e).comp (segParam_injective unitMidpoint_mem_Ioo.1.ne)
    | inr e => exact (G.edge_injective e).comp (segParam_injective unitMidpoint_mem_Ioo.2.ne)
  edge_endpoints i := by
    cases finSumFinEquiv.symm i with
    | inl e =>
      simp only [Sum.elim_inl, ContinuousMap.comp_apply, segParam_zero, segParam_one]
      exact ⟨Finset.mem_union_left _ (G.edge_endpoints e).1,
        Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e, Finset.mem_univ _, rfl⟩)⟩
    | inr e =>
      simp only [Sum.elim_inr, ContinuousMap.comp_apply, segParam_zero, segParam_one]
      exact ⟨Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e, Finset.mem_univ _, rfl⟩),
        Finset.mem_union_left _ (G.edge_endpoints e).2⟩
  edge_open_disjoint_verts i t ht := by
    cases finSumFinEquiv.symm i with
    | inl e =>
      simp only [Sum.elim_inl, ContinuousMap.comp_apply, Finset.mem_union, Finset.mem_image,
        Finset.mem_univ, true_and]
      have hst : segParam 0 unitMidpoint t ∈ Ioo (0 : I) unitMidpoint :=
        segParam_mem_Ioo unitMidpoint_mem_Ioo.1 ht
      rintro (hv | ⟨e', heq⟩)
      · exact G.edge_open_disjoint_verts e _ ⟨hst.1, hst.2.trans unitMidpoint_mem_Ioo.2⟩ hv
      · by_cases he : e = e'
        · subst he; exact hst.2.ne (G.edge_injective e heq.symm)
        · exact G.edge_open_disjoint_edge e e' he _ ⟨hst.1, hst.2.trans unitMidpoint_mem_Ioo.2⟩
            unitMidpoint heq.symm
    | inr e =>
      simp only [Sum.elim_inr, ContinuousMap.comp_apply, Finset.mem_union, Finset.mem_image,
        Finset.mem_univ, true_and]
      have hst : segParam unitMidpoint 1 t ∈ Ioo unitMidpoint 1 :=
        segParam_mem_Ioo unitMidpoint_mem_Ioo.2 ht
      rintro (hv | ⟨e', heq⟩)
      · exact G.edge_open_disjoint_verts e _ ⟨unitMidpoint_mem_Ioo.1.trans hst.1, hst.2⟩ hv
      · by_cases he : e = e'
        · subst he; exact hst.1.ne' (G.edge_injective e heq.symm)
        · exact G.edge_open_disjoint_edge e e' he _ ⟨unitMidpoint_mem_Ioo.1.trans hst.1, hst.2⟩
            unitMidpoint heq.symm
  edge_open_disjoint_edge i₁ i₂ hne t₁ ht₁ t₂ heq := by
    have hsym : finSumFinEquiv.symm i₁ ≠ finSumFinEquiv.symm i₂ :=
      fun h ↦ hne (finSumFinEquiv.symm.injective h)
    cases h₁ : finSumFinEquiv.symm i₁ with
    | inl e₁ =>
      have hu₁ : segParam 0 unitMidpoint t₁ ∈ Ioo (0 : I) unitMidpoint :=
        segParam_mem_Ioo unitMidpoint_mem_Ioo.1 ht₁
      cases h₂ : finSumFinEquiv.symm i₂ with
      | inl e₂ =>
        rw [h₁, h₂] at heq hsym; simp only [Sum.elim_inl, ContinuousMap.comp_apply] at heq
        exact G.edge_open_disjoint_edge e₁ e₂ (fun h ↦ hsym (congrArg Sum.inl h)) _
          ⟨hu₁.1, hu₁.2.trans unitMidpoint_mem_Ioo.2⟩ _ heq
      | inr e₂ =>
        rw [h₁, h₂] at heq; simp only [Sum.elim_inl, Sum.elim_inr, ContinuousMap.comp_apply] at heq
        by_cases he : e₁ = e₂
        · subst he
          have hu₂ : unitMidpoint ≤ segParam unitMidpoint 1 t₂ :=
            (segParam_range unitMidpoint_mem_Ioo.2 ▸ mem_range_self t₂).1
          exact (lt_of_lt_of_le hu₁.2 hu₂).ne (G.edge_injective e₁ heq)
        · exact G.edge_open_disjoint_edge e₁ e₂ he _
            ⟨hu₁.1, hu₁.2.trans unitMidpoint_mem_Ioo.2⟩ _ heq
    | inr e₁ =>
      have hu₁ : segParam unitMidpoint 1 t₁ ∈ Ioo unitMidpoint 1 :=
        segParam_mem_Ioo unitMidpoint_mem_Ioo.2 ht₁
      cases h₂ : finSumFinEquiv.symm i₂ with
      | inl e₂ =>
        rw [h₁, h₂] at heq; simp only [Sum.elim_inl, Sum.elim_inr, ContinuousMap.comp_apply] at heq
        by_cases he : e₁ = e₂
        · subst he
          have hu₂ : segParam 0 unitMidpoint t₂ ≤ unitMidpoint :=
            (segParam_range unitMidpoint_mem_Ioo.1 ▸ mem_range_self t₂).2
          exact (lt_of_le_of_lt hu₂ hu₁.1).ne' (G.edge_injective e₁ heq)
        · exact G.edge_open_disjoint_edge e₁ e₂ he _
            ⟨unitMidpoint_mem_Ioo.1.trans hu₁.1, hu₁.2⟩ _ heq
      | inr e₂ =>
        rw [h₁, h₂] at heq hsym; simp only [Sum.elim_inr, ContinuousMap.comp_apply] at heq
        exact G.edge_open_disjoint_edge e₁ e₂ (fun h ↦ hsym (congrArg Sum.inr h)) _
          ⟨unitMidpoint_mem_Ioo.1.trans hu₁.1, hu₁.2⟩ _ heq

@[simp]
theorem EmbeddedSurfaceGraph.subdivideMidpoints_carrier
    {S : Type*} [TopologicalSpace S] [DecidableEq S] (G : EmbeddedSurfaceGraph S) :
    G.subdivideMidpoints.carrier = G.carrier := by
  ext x; rw [EmbeddedSurfaceGraph.mem_carrier_iff, G.mem_carrier_iff]
  constructor
  · rintro (hv | ⟨i, t, ht⟩)
    · rcases Finset.mem_union.mp hv with hv | hm
      · exact Or.inl hv
      · obtain ⟨e, -, rfl⟩ := Finset.mem_image.mp hm; exact Or.inr ⟨e, unitMidpoint, rfl⟩
    · dsimp only [EmbeddedSurfaceGraph.subdivideMidpoints] at ht
      cases h : finSumFinEquiv.symm i with
      | inl e => rw [h] at ht; exact Or.inr ⟨e, segParam 0 unitMidpoint t, ht⟩
      | inr e => rw [h] at ht; exact Or.inr ⟨e, segParam unitMidpoint 1 t, ht⟩
  · rintro (hv | ⟨e, t, rfl⟩)
    · exact Or.inl (Finset.mem_union_left _ hv)
    · by_cases hle : t ≤ unitMidpoint
      · have ht_in : t ∈ range (segParam 0 unitMidpoint) :=
          (segParam_range unitMidpoint_mem_Ioo.1).symm ▸ ⟨t.property.1, hle⟩
        obtain ⟨s, hs⟩ := ht_in
        refine Or.inr ⟨finSumFinEquiv (Sum.inl e), s, ?_⟩
        dsimp only [EmbeddedSurfaceGraph.subdivideMidpoints]
        simp only [Equiv.symm_apply_apply, Sum.elim_inl, ContinuousMap.comp_apply, hs]
      · have ht_in : t ∈ range (segParam unitMidpoint 1) :=
          (segParam_range unitMidpoint_mem_Ioo.2).symm ▸ ⟨(not_le.mp hle).le, t.property.2⟩
        obtain ⟨s, hs⟩ := ht_in
        refine Or.inr ⟨finSumFinEquiv (Sum.inr e), s, ?_⟩
        dsimp only [EmbeddedSurfaceGraph.subdivideMidpoints]
        simp only [Equiv.symm_apply_apply, Sum.elim_inr, ContinuousMap.comp_apply, hs]

/-- **Simple connected cubic bipartite surface graph theorem**: every compact connected Hausdorff
2-manifold `S` admits a finite atlas `φ : Fin N → ℂ → S` and a connected, simple (no loops, no
parallel edges), bipartite embedded surface graph `G` satisfying `CycleCover`, `FaceInDisks φ`,
`ChartEscape φ`, and `2 ≤ (G.incEdges v).card ≤ 3` at every vertex `v ∈ G.verts`. -/
theorem exists_simple_connected_cubic_surfaceGraph
    {S E : Type*} [TopologicalSpace S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
    [DecidableEq S] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E S] (hE : Module.finrank ℝ E = 2) :
    ∃ (N : ℕ) (φ : Fin N → ℂ → S) (G : EmbeddedSurfaceGraph S),
      (∀ i, IsOpenEmbedding (φ i)) ∧
      (⋃ i, φ i '' ball (0 : ℂ) 1 = univ) ∧
      IsConnected G.carrier ∧
      G.CycleCover ∧ G.FaceInDisks φ ∧ G.ChartEscape φ ∧
      (∀ v ∈ G.verts, 2 ≤ (G.incEdges v).card ∧ (G.incEdges v).card ≤ 3) ∧
      (∀ i j : Fin G.numEdges, i ≠ j →
        ({G.edge i 0, G.edge i 1} : Set S) ≠ {G.edge j 0, G.edge j 1}) ∧
      (∃ col : S → Bool, ∀ i : Fin G.numEdges, col (G.edge i 0) ≠ col (G.edge i 1)) := by
  classical
  obtain ⟨N, φ, G, hφ_open, hφ_cov, hconn, hcc, hfid, hesc, hdeg⟩ :=
    exists_connected_cubic_surfaceGraph (S := S) hE
  let G' := G.subdivideMidpoints
  have hcar : G'.carrier = G.carrier := G.subdivideMidpoints_carrier
  have hmid_notV : ∀ e : Fin G.numEdges, G.edge e unitMidpoint ∉ G.verts :=
    fun e ↦ G.edge_open_disjoint_verts e unitMidpoint unitMidpoint_mem_Ioo
  refine ⟨N, φ, G', hφ_open, hφ_cov, hcar ▸ hconn,
    fun x hx ↦ hcar ▸ hcc x (hcar ▸ hx), fun x hx ↦ hcar ▸ hfid x (hcar ▸ hx),
    fun i ↦ hcar ▸ hesc i, ?_, ?_, ?_⟩
  · intro v hv
    rcases Finset.mem_union.mp hv with hv_old | hv_mid
    · let f : Fin G.numEdges → Fin G'.numEdges := fun e ↦
        if G.edge e 0 = v then finSumFinEquiv (Sum.inl e) else finSumFinEquiv (Sum.inr e)
      have hcard : (G'.incEdges v).card = (G.incEdges v).card := by
        refine (Finset.card_bij (fun e _ ↦ f e) ?_ ?_ ?_).symm
        · intro e he; rw [EmbeddedSurfaceGraph.mem_incEdges_iff] at he ⊢
          dsimp only [G', EmbeddedSurfaceGraph.subdivideMidpoints, f]; split_ifs with h0
          · left; simp only [Equiv.symm_apply_apply, Sum.elim_inl, ContinuousMap.comp_apply,
              segParam_zero, h0]
          · right; simp only [Equiv.symm_apply_apply, Sum.elim_inr, ContinuousMap.comp_apply,
              segParam_one, he.resolve_left h0]
        · intro e₁ _ e₂ _ hfeq
          dsimp only [f, G', EmbeddedSurfaceGraph.subdivideMidpoints] at hfeq
          split_ifs at hfeq with h1 h2 h2
          · exact Sum.inl.inj (finSumFinEquiv.injective hfeq)
          · exact (Sum.inl_ne_inr (finSumFinEquiv.injective hfeq)).elim
          · exact (Sum.inr_ne_inl (finSumFinEquiv.injective hfeq)).elim
          · exact Sum.inr.inj (finSumFinEquiv.injective hfeq)
        · intro i hi; rw [EmbeddedSurfaceGraph.mem_incEdges_iff] at hi
          dsimp only [G', EmbeddedSurfaceGraph.subdivideMidpoints] at hi
          cases h : finSumFinEquiv.symm i with
          | inl e =>
            rw [h] at hi; simp only [Sum.elim_inl, ContinuousMap.comp_apply, segParam_zero,
              segParam_one] at hi
            have h0 : G.edge e 0 = v := hi.resolve_right (fun hm ↦ hmid_notV e (hm ▸ hv_old))
            refine ⟨e, (G.mem_incEdges_iff v e).mpr (Or.inl h0), ?_⟩
            dsimp only [f, G', EmbeddedSurfaceGraph.subdivideMidpoints]
            rw [ite_eq_left_iff.mpr fun h' ↦ (h' h0).elim, ← h]
            exact finSumFinEquiv.apply_symm_apply i
          | inr e =>
            rw [h] at hi; simp only [Sum.elim_inr, ContinuousMap.comp_apply, segParam_zero,
              segParam_one] at hi
            have h1 : G.edge e 1 = v := hi.resolve_left (fun hm ↦ hmid_notV e (hm ▸ hv_old))
            have h0 : G.edge e 0 ≠ v := fun h0 ↦ G.edge_zero_ne_one e (h0.trans h1.symm)
            refine ⟨e, (G.mem_incEdges_iff v e).mpr (Or.inr h1), ?_⟩
            dsimp only [f, G', EmbeddedSurfaceGraph.subdivideMidpoints]
            rw [ite_eq_right_iff.mpr fun h' ↦ (h0 h').elim, ← h]
            exact finSumFinEquiv.apply_symm_apply i
      rw [hcard]; exact hdeg v hv_old
    · obtain ⟨e, -, rfl⟩ := Finset.mem_image.mp hv_mid
      have hset : G'.incEdges (G.edge e unitMidpoint) =
          ({finSumFinEquiv (Sum.inl e), finSumFinEquiv (Sum.inr e)} :
            Finset (Fin G'.numEdges)) := by
        refine Finset.ext fun i ↦ ⟨fun hi ↦ ?_, fun hi ↦ ?_⟩
        · rw [EmbeddedSurfaceGraph.mem_incEdges_iff] at hi
          dsimp only [G', EmbeddedSurfaceGraph.subdivideMidpoints] at hi
          cases h : finSumFinEquiv.symm i with
          | inl e' =>
            rw [h] at hi
            simp only [Sum.elim_inl, ContinuousMap.comp_apply, segParam_zero, segParam_one] at hi
            have hm : G.edge e' unitMidpoint = G.edge e unitMidpoint :=
              hi.resolve_left (fun h0 ↦ hmid_notV e (h0 ▸ (G.edge_endpoints e').1))
            have he' : e' = e := by_contra fun hne ↦
              G.edge_open_disjoint_edge e' e hne unitMidpoint unitMidpoint_mem_Ioo unitMidpoint hm
            subst he'; exact ((Equiv.symm_apply_eq _).mp h) ▸ Finset.mem_insert_self _ _
          | inr e' =>
            rw [h] at hi
            simp only [Sum.elim_inr, ContinuousMap.comp_apply, segParam_zero, segParam_one] at hi
            have hm : G.edge e' unitMidpoint = G.edge e unitMidpoint :=
              hi.resolve_right (fun h1 ↦ hmid_notV e (h1 ▸ (G.edge_endpoints e').2))
            have he' : e' = e := by_contra fun hne ↦
              G.edge_open_disjoint_edge e' e hne unitMidpoint unitMidpoint_mem_Ioo unitMidpoint hm
            subst he'
            exact ((Equiv.symm_apply_eq _).mp h) ▸
              Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        · rw [EmbeddedSurfaceGraph.mem_incEdges_iff]
          rcases Finset.mem_insert.mp hi with rfl | hi
          · right; dsimp only [G', EmbeddedSurfaceGraph.subdivideMidpoints]
            simp only [Equiv.symm_apply_apply, Sum.elim_inl, ContinuousMap.comp_apply, segParam_one]
          · rcases Finset.mem_singleton.mp hi with rfl
            left; dsimp only [G', EmbeddedSurfaceGraph.subdivideMidpoints]
            simp only [Equiv.symm_apply_apply, Sum.elim_inr, ContinuousMap.comp_apply,
              segParam_zero]
      have hcard : (G'.incEdges (G.edge e unitMidpoint)).card = 2 := by
        rw [hset]; exact Finset.card_pair (fun h ↦ Sum.inl_ne_inr (finSumFinEquiv.injective h))
      omega
  · intro i j hne heq
    have hsym : finSumFinEquiv.symm i ≠ finSumFinEquiv.symm j :=
      fun h ↦ hne (finSumFinEquiv.symm.injective h)
    have hmid_inj : ∀ e₁ e₂ : Fin G.numEdges,
        G.edge e₁ unitMidpoint = G.edge e₂ unitMidpoint → e₁ = e₂ := by
      intro e₁ e₂ h; by_contra hne'
      exact G.edge_open_disjoint_edge e₁ e₂ hne' unitMidpoint unitMidpoint_mem_Ioo unitMidpoint h
    dsimp only [G', EmbeddedSurfaceGraph.subdivideMidpoints] at heq
    cases hi : finSumFinEquiv.symm i with
    | inl e₁ =>
      cases hj : finSumFinEquiv.symm j with
      | inl e₂ =>
        rw [hi, hj] at heq hsym
        simp only [Sum.elim_inl, ContinuousMap.comp_apply, segParam_zero, segParam_one] at heq
        have hm : G.edge e₁ unitMidpoint ∈ ({G.edge e₂ 0, G.edge e₂ unitMidpoint} : Set S) :=
          heq ▸ Or.inr rfl
        rcases hm with h0 | hm'
        · exact hmid_notV e₁ (h0.symm ▸ (G.edge_endpoints e₂).1)
        · exact hsym (congrArg Sum.inl (hmid_inj e₁ e₂ hm'))
      | inr e₂ =>
        rw [hi, hj] at heq
        simp only [Sum.elim_inl, Sum.elim_inr, ContinuousMap.comp_apply, segParam_zero,
          segParam_one] at heq
        have hm : G.edge e₁ unitMidpoint ∈ ({G.edge e₂ unitMidpoint, G.edge e₂ 1} : Set S) :=
          heq ▸ Or.inr rfl
        have he12 : e₁ = e₂ := by
          rcases hm with hm' | h1
          · exact hmid_inj e₁ e₂ hm'
          · exact (hmid_notV e₁ (h1.symm ▸ (G.edge_endpoints e₂).2)).elim
        subst he12
        have h0 : G.edge e₁ 0 ∈ ({G.edge e₁ unitMidpoint, G.edge e₁ 1} : Set S) := heq ▸ Or.inl rfl
        rcases h0 with h0m | h01
        · exact hmid_notV e₁ (h0m.symm ▸ (G.edge_endpoints e₁).1)
        · exact G.edge_zero_ne_one e₁ h01
    | inr e₁ =>
      cases hj : finSumFinEquiv.symm j with
      | inl e₂ =>
        rw [hi, hj] at heq
        simp only [Sum.elim_inl, Sum.elim_inr, ContinuousMap.comp_apply, segParam_zero,
          segParam_one] at heq
        have hm : G.edge e₁ unitMidpoint ∈ ({G.edge e₂ 0, G.edge e₂ unitMidpoint} : Set S) :=
          heq ▸ Or.inl rfl
        have he12 : e₁ = e₂ := by
          rcases hm with h0 | hm'
          · exact (hmid_notV e₁ (h0.symm ▸ (G.edge_endpoints e₂).1)).elim
          · exact hmid_inj e₁ e₂ hm'
        subst he12
        have h1 : G.edge e₁ 1 ∈ ({G.edge e₁ 0, G.edge e₁ unitMidpoint} : Set S) := heq ▸ Or.inr rfl
        rcases h1 with h10 | h1m
        · exact G.edge_zero_ne_one e₁ h10.symm
        · exact hmid_notV e₁ (h1m.symm ▸ (G.edge_endpoints e₁).2)
      | inr e₂ =>
        rw [hi, hj] at heq hsym
        simp only [Sum.elim_inr, ContinuousMap.comp_apply, segParam_zero, segParam_one] at heq
        have hm : G.edge e₁ unitMidpoint ∈ ({G.edge e₂ unitMidpoint, G.edge e₂ 1} : Set S) :=
          heq ▸ Or.inl rfl
        rcases hm with hm' | h1
        · exact hsym (congrArg Sum.inr (hmid_inj e₁ e₂ hm'))
        · exact hmid_notV e₁ (h1.symm ▸ (G.edge_endpoints e₂).2)
  · refine ⟨fun v ↦ decide (v ∈ G.verts), fun i ↦ ?_⟩
    dsimp only [G', EmbeddedSurfaceGraph.subdivideMidpoints]
    cases finSumFinEquiv.symm i with
    | inl e =>
      simp only [Sum.elim_inl, ContinuousMap.comp_apply, segParam_zero, segParam_one,
        decide_eq_true (G.edge_endpoints e).1, decide_eq_false (hmid_notV e)]
      decide
    | inr e =>
      simp only [Sum.elim_inr, ContinuousMap.comp_apply, segParam_zero, segParam_one,
        decide_eq_false (hmid_notV e), decide_eq_true (G.edge_endpoints e).2]
      decide

end ConnectedSimpleCubic

end TopologicalSpace
