module

public import PaperLib.Combinatorics.StructuralDecomposition.MobiusLensConnector

import PaperLib.Topology.Path.Arc

/-!
# Möbius Lens Gluing Along a Two-Separator

Given a finite graph `M` split by a two-separator `{x, y}` with edge `M.Adj x y` into disjoint
nonempty sides `A` and `B` with straight-line planar drawings of `M.induce (A ∪ {x, y})` and
`M.induce (B ∪ {x, y})`, constructs a topological planar drawing of `M ⊔ fromEdgeSet {s(a, b)}`
for some `a ∈ A` and `b ∈ B`.
-/

@[expose] public section

namespace SimpleGraph

open Complex Function Set Topology

section PlanarLensGluing

variable {V : Type*}

private lemma sym2_subtype_ne {S : Set V} {u v u' v' : S} {a b a' b' : V}
    (hu : u.val = a) (hv : v.val = b) (hu' : u'.val = a') (hv' : v'.val = b')
    (hne : s(a, b) ≠ s(a', b')) : s(u, v) ≠ s(u', v') := fun heq ↦ hne (by
  rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · rw [← hu, ← hv, ← hu', ← hv', congrArg Subtype.val ha, congrArg Subtype.val hb]
  · rw [← hu, ← hv, ← hu', ← hv', congrArg Subtype.val ha, congrArg Subtype.val hb, Sym2.eq_swap])

private lemma vertex_notMem_segment_of_planar {W : Type*} {G : SimpleGraph W}
    {ν : W → ℂ} (hD : G.IsPlanarDrawing ν (fun u v _ ↦ _root_.Path.segment (ν u) (ν v)))
    {x y w : W} (hxy : G.Adj x y) (hx : ν x = -1) (hy : ν y = 1)
    (hwx : w ≠ x) (hwy : w ≠ y) : ν w ∉ segment ℝ (-1 : ℂ) 1 := by
  intro hmem
  rw [← path_segment_range, ← hx, ← hy] at hmem
  rcases hmem with ⟨t, ht⟩
  by_cases ht0 : t = 0
  · subst ht0
    simp only [_root_.Path.source] at ht
    exact hwx (hD.injective_vertex ht.symm)
  · by_cases ht1 : t = 1
    · subst ht1
      simp only [_root_.Path.target] at ht
      exact hwy (hD.injective_vertex ht.symm)
    · exact hD.vertex_notMem_image_Ioo hxy w
        ⟨t, ⟨lt_of_le_of_ne t.property.1 (Ne.symm ht0), lt_of_le_of_ne t.property.2 ht1⟩, ht⟩

private lemma edge_openSegment_notMem_segment_of_planar {W : Type*} {G : SimpleGraph W}
    {ν : W → ℂ} (hD : G.IsPlanarDrawing ν (fun u v _ ↦ _root_.Path.segment (ν u) (ν v)))
    {x y u v : W} (hxy : G.Adj x y) (huv : G.Adj u v) (hne : s(u, v) ≠ s(x, y))
    (hx : ν x = -1) (hy : ν y = 1) {z : ℂ} (hz : z ∈ openSegment ℝ (ν u) (ν v)) :
    z ∉ segment ℝ (-1 : ℂ) 1 := by
  intro hmem
  rw [← path_segment_range, ← hx, ← hy] at hmem
  rcases hmem with ⟨t, ht⟩
  have hioo : z ∈ _root_.Path.segment (ν u) (ν v) '' Set.Ioo (0 : unitInterval) 1 := by
    rw [path_segment_image_Ioo]; exact hz
  by_cases ht0 : t = 0
  · subst ht0
    exact hD.vertex_notMem_image_Ioo huv x (by simpa [← ht] using hioo)
  · by_cases ht1 : t = 1
    · subst ht1
      exact hD.vertex_notMem_image_Ioo huv y (by simpa [← ht] using hioo)
    · exact Set.disjoint_left.mp (hD.disjoint_image_Ioo huv hxy hne) hioo
        ⟨t, ⟨lt_of_le_of_ne t.property.1 (Ne.symm ht0), lt_of_le_of_ne t.property.2 ht1⟩, ht⟩

private lemma exists_conjugated_lens_connector {W : Type*} [Finite W] {G : SimpleGraph W}
    {x y b₀ : W} (hxy : G.Adj x y) (hb₀x : b₀ ≠ x) (hb₀y : b₀ ≠ y)
    {ν_raw : W → ℂ} (hD_raw : G.IsPlanarDrawing ν_raw
      (fun u v _ ↦ _root_.Path.segment (ν_raw u) (ν_raw v))) :
    ∃ (ν₂ : W → ℂ) (β₂ : ℝ) (b : W) (p₂ : ℂ) (σ₂ : _root_.Path p₂ (ν₂ b)),
      G.IsPlanarDrawing ν₂ (fun u v _ ↦ _root_.Path.segment (ν₂ u) (ν₂ v)) ∧
      ν₂ x = -1 ∧ ν₂ y = 1 ∧ 0 < β₂ ∧ β₂ < Real.pi / 4 ∧ b ≠ x ∧ b ≠ y ∧
      p₂ ∉ segment ℝ (-1 : ℂ) 1 ∧ (mobius p₂).arg = Real.pi - β₂ ∧ Injective σ₂ ∧
      (∀ w : W, w ≠ x → w ≠ y →
        ν₂ w ∉ segment ℝ (-1 : ℂ) 1 ∧ (mobius (ν₂ w)).arg < Real.pi - β₂) ∧
      (∀ u v : W, G.Adj u v → s(u, v) ≠ s(x, y) →
        ∀ z ∈ openSegment ℝ (ν₂ u) (ν₂ v),
          z ∉ segment ℝ (-1 : ℂ) 1 ∧ (mobius z).arg < Real.pi - β₂) ∧
      (∀ z ∈ σ₂ '' Set.Ioo (0 : unitInterval) 1,
        z ∉ segment ℝ (-1 : ℂ) 1 ∧ (mobius z).arg < Real.pi - β₂ ∧
        (∀ w : W, z ≠ ν₂ w) ∧
        (∀ u v : W, G.Adj u v → z ∉ openSegment ℝ (ν₂ u) (ν₂ v))) := by
  obtain ⟨ν₂_ref, hD₂_ref, hx₂_ref, hy₂_ref, hb₀_im⟩ :=
    exists_normalized_straightLine hD_raw (a₀ := b₀) hxy.ne
  obtain ⟨β₂, b, p₂_ref, σ₂_ref, hβ₂0, hβ₂lt, hbx, hby, hp₂_ref_notseg, hp₂_ref_arg,
      hσ₂_ref_inj, hσ₂_ref_ioo, hB_ref_verts_gt, hB_ref_edges_gt⟩ :=
    exists_lens_connector (a₀ := b₀) hD₂_ref hxy hx₂_ref hy₂_ref hb₀x hb₀y hb₀_im
  let ν₂ : W → ℂ := fun u ↦ starRingEnd ℂ (ν₂_ref u)
  have hD₂ : G.IsPlanarDrawing ν₂ (fun u v _ ↦ _root_.Path.segment (ν₂ u) (ν₂ v)) := by
    have hraw := hD₂_ref.map_homeomorph Complex.conjCLE.toHomeomorph
    have heq :
        (fun ⦃u v : W⦄ (_ : G.Adj u v) ↦ _root_.Path.segment (ν₂ u) (ν₂ v)) =
        (fun ⦃u v : W⦄ (_ : G.Adj u v) ↦
          (_root_.Path.segment (ν₂_ref u) (ν₂_ref v)).map
            Complex.conjCLE.toHomeomorph.continuous) := by
      funext u v _; exact (path_segment_map_conj (ν₂_ref u) (ν₂_ref v)).symm
    exact heq ▸ hraw
  have hx₂ : ν₂ x = -1 := by simp [ν₂, hx₂_ref]
  have hy₂ : ν₂ y = 1 := by simp [ν₂, hy₂_ref]
  let p₂ : ℂ := starRingEnd ℂ p₂_ref
  let σ₂ : _root_.Path p₂ (ν₂ b) := σ₂_ref.map Complex.conjCLE.continuous
  have hconj_notseg : ∀ z : ℂ, z ∉ segment ℝ (-1 : ℂ) 1 →
      starRingEnd ℂ z ∉ segment ℝ (-1 : ℂ) 1 := by
    intro z hz hmem
    rw [mem_segment_neg_one_one_iff] at hmem
    exact hz (mem_segment_neg_one_one_iff.mpr (by simpa using hmem))
  have hp₂_notseg : p₂ ∉ segment ℝ (-1 : ℂ) 1 := hconj_notseg p₂_ref hp₂_ref_notseg
  have hp₂_arg : (mobius p₂).arg = Real.pi - β₂ := by
    dsimp only [p₂]; rw [arg_mobius_conj hp₂_ref_notseg, hp₂_ref_arg]; ring
  have hσ₂_inj : Injective σ₂ :=
    σ₂_ref.injective_map_of_injective hσ₂_ref_inj
      Complex.conjCLE.continuous Complex.conjCLE.injective
  refine ⟨ν₂, β₂, b, p₂, σ₂, hD₂, hx₂, hy₂, hβ₂0, hβ₂lt, hbx, hby,
      hp₂_notseg, hp₂_arg, hσ₂_inj, ?_, ?_, ?_⟩
  · intro w hwx hwy
    have hnot_ref : ν₂_ref w ∉ segment ℝ (-1 : ℂ) 1 :=
      vertex_notMem_segment_of_planar hD₂_ref hxy hx₂_ref hy₂_ref hwx hwy
    refine ⟨hconj_notseg _ hnot_ref, ?_⟩
    dsimp only [ν₂]; rw [arg_mobius_conj hnot_ref]
    linarith [hB_ref_verts_gt w hwx hwy]
  · intro u v huv hne z hz
    have hzr : starRingEnd ℂ z ∈ openSegment ℝ (ν₂_ref u) (ν₂_ref v) := by
      rcases hz with ⟨s, t, hs, ht, hst, rfl⟩
      exact ⟨s, t, hs, ht, hst, by
        simp [ν₂, Complex.real_smul, map_add, map_mul, Complex.conj_ofReal]⟩
    have hnot_ref : starRingEnd ℂ z ∉ segment ℝ (-1 : ℂ) 1 :=
      edge_openSegment_notMem_segment_of_planar hD₂_ref hxy huv hne hx₂_ref hy₂_ref hzr
    refine ⟨by simpa using hconj_notseg _ hnot_ref, ?_⟩
    have harg : (mobius z).arg = -(mobius (starRingEnd ℂ z)).arg := by
      simpa using (arg_mobius_conj hnot_ref)
    rw [harg]
    linarith [hB_ref_edges_gt u v huv hne (starRingEnd ℂ z) hzr]
  · rintro z ⟨t, ht, rfl⟩
    have hspec := hσ₂_ref_ioo (σ₂_ref t) ⟨t, ht, rfl⟩
    have hval : σ₂ t = starRingEnd ℂ (σ₂_ref t) := rfl
    rw [hval]
    refine ⟨hconj_notseg _ hspec.1, ?_, fun w hw ↦ ?_, fun u v huv hp ↦ ?_⟩
    · rw [arg_mobius_conj hspec.1]; linarith [hspec.2.1]
    · exact hspec.2.2.1 w (Complex.conjCLE.injective hw)
    · refine hspec.2.2.2 u v huv ?_
      rcases hp with ⟨s, r, hs, hr, hsr, hreq⟩
      refine ⟨s, r, hs, hr, hsr, ?_⟩
      have hconj := congrArg (starRingEnd ℂ) hreq
      simpa [ν₂, Complex.real_smul, map_add, map_mul, Complex.conj_ofReal] using hconj

private lemma exists_polar_bridge_path {β₁ β₂ : ℝ} (hβ₁0 : 0 < β₁) (hβ₁lt : β₁ < Real.pi / 4)
    (hβ₂0 : 0 < β₂) (hβ₂lt : β₂ < Real.pi / 4) {p₁ a_pt p₂ b_pt : ℂ}
    {σ₁ : _root_.Path p₁ a_pt} {σ₂ : _root_.Path p₂ b_pt}
    (hp₁_notseg : p₁ ∉ segment ℝ (-1 : ℂ) 1) (hp₁_arg : (mobius p₁).arg = -Real.pi + β₁)
    (ha_notseg : a_pt ∉ segment ℝ (-1 : ℂ) 1) (ha_arg : -Real.pi + β₁ < (mobius a_pt).arg)
    (hσ₁_inj : Injective σ₁)
    (hσ₁_ioo : ∀ z ∈ σ₁ '' Set.Ioo (0 : unitInterval) 1,
      z ∉ segment ℝ (-1 : ℂ) 1 ∧ -Real.pi + β₁ < (mobius z).arg)
    (hp₂_notseg : p₂ ∉ segment ℝ (-1 : ℂ) 1) (hp₂_arg : (mobius p₂).arg = Real.pi - β₂)
    (hb_notseg : b_pt ∉ segment ℝ (-1 : ℂ) 1) (hb_arg : (mobius b_pt).arg < Real.pi - β₂)
    (hσ₂_inj : Injective σ₂)
    (hσ₂_ioo : ∀ z ∈ σ₂ '' Set.Ioo (0 : unitInterval) 1,
      z ∉ segment ℝ (-1 : ℂ) 1 ∧ (mobius z).arg < Real.pi - β₂) :
    ∃ γ_ab : _root_.Path a_pt (lensSqueeze β₁ b_pt),
      Injective γ_ab ∧
      ∀ z ∈ γ_ab '' Set.Ioo (0 : unitInterval) 1,
        z ∉ segment ℝ (-1 : ℂ) 1 ∧
        (z ∈ σ₁ '' Set.Ioo (0 : unitInterval) 1 ∨
         (squeezeAngle β₁ (Real.pi - β₂) ≤ (mobius z).arg ∧
          (mobius z).arg ≤ -Real.pi + β₁) ∨
         z ∈ lensSqueeze β₁ '' (σ₂ '' Set.Ioo (0 : unitInterval) 1)) := by
  let Φ : ℂ → ℂ := lensSqueeze β₁
  let dom : Set ℂ := {-1, 1} ∪ (segment ℝ (-1 : ℂ) 1)ᶜ
  obtain ⟨_, _, hΦ_off, hΦ_inj, hΦ_cont⟩ := lensSqueeze_props hβ₁0 hβ₁lt
  let θ₁ : ℝ := -Real.pi + β₁
  let θ₂ : ℝ := squeezeAngle β₁ (Real.pi - β₂)
  have hθ₂_lt_θ₁ : θ₂ < θ₁ := by
    dsimp only [θ₁, θ₂]; rw [squeezeAngle_def]
    have hpi : 0 < Real.pi := Real.pi_pos
    have hlt : Real.pi - β₂ + Real.pi < 2 * Real.pi := by linarith
    have h1 : (β₁ / (4 * Real.pi)) * (Real.pi - β₂ + Real.pi) < β₁ / 2 := by
      calc (β₁ / (4 * Real.pi)) * (Real.pi - β₂ + Real.pi)
          < (β₁ / (4 * Real.pi)) * (2 * Real.pi) :=
            mul_lt_mul_of_pos_left hlt (div_pos hβ₁0 (by positivity))
        _ = β₁ / 2 := by field_simp [hpi.ne']; ring
    linarith
  have hθ₂_gt_npi : -Real.pi < θ₂ := by
    obtain ⟨hlo, _⟩ := squeezeAngle_mem_Ioo hβ₁0 hβ₁lt (θ := Real.pi - β₂)
      (by linarith [Real.pi_pos]) (by linarith)
    dsimp only [θ₂]; linarith
  have hθ₁_neg : θ₁ < 0 := by dsimp only [θ₁]; linarith [Real.pi_pos]
  let r₁ : ℝ := ‖mobius p₁‖
  let r₂ : ℝ := ‖mobius (Φ p₂)‖
  have hr₁_pos : 0 < r₁ := norm_pos_iff.mpr
    (Complex.slitPlane_ne_zero (mobius_mem_slitPlane_iff.mp hp₁_notseg).2)
  have hr₂_pos : 0 < r₂ := norm_pos_iff.mpr
    (Complex.slitPlane_ne_zero (mobius_mem_slitPlane_iff.mp (hΦ_off p₂ hp₂_notseg).1).2)
  let polarW : unitInterval → ℂ := fun t ↦
    (((1 - (t : ℝ)) * r₁ + (t : ℝ) * r₂ : ℝ) : ℂ) *
      Complex.exp ((((1 - (t : ℝ)) * θ₁ + (t : ℝ) * θ₂ : ℝ) : ℂ) * I)
  have hpolarW_props : ∀ t : unitInterval,
      0 < (1 - (t : ℝ)) * r₁ + (t : ℝ) * r₂ ∧
      (polarW t).arg = (1 - (t : ℝ)) * θ₁ + (t : ℝ) * θ₂ ∧
      polarW t ∈ Complex.slitPlane ∧ polarW t ≠ 1 := by
    intro t
    have hr_pos : 0 < (1 - (t : ℝ)) * r₁ + (t : ℝ) * r₂ := by
      rcases eq_or_lt_of_le t.property.1 with h0 | htpos
      · rw [← h0]; linarith
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr t.property.2) hr₁_pos.le)
          (mul_pos htpos hr₂_pos)
    have hθ_lo : -Real.pi < (1 - (t : ℝ)) * θ₁ + (t : ℝ) * θ₂ := by
      have : θ₂ ≤ (1 - (t : ℝ)) * θ₁ + (t : ℝ) * θ₂ := by nlinarith [t.property.1, t.property.2]
      linarith
    have hθ_hi : (1 - (t : ℝ)) * θ₁ + (t : ℝ) * θ₂ < 0 := by
      have : (1 - (t : ℝ)) * θ₁ + (t : ℝ) * θ₂ ≤ θ₁ := by nlinarith [t.property.1, t.property.2]
      linarith
    have harg : (polarW t).arg = (1 - (t : ℝ)) * θ₁ + (t : ℝ) * θ₂ := by
      dsimp only [polarW]; rw [Complex.exp_mul_I]
      exact Complex.arg_mul_cos_add_sin_mul_I hr_pos ⟨hθ_lo, by linarith [Real.pi_pos]⟩
    have hne0 : polarW t ≠ 0 := by
      dsimp only [polarW]
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hr_pos.ne') (Complex.exp_ne_zero _)
    refine ⟨hr_pos, harg, Complex.mem_slitPlane_iff_arg.mpr ⟨by linarith [Real.pi_pos], hne0⟩, ?_⟩
    intro h1eq; rw [h1eq, Complex.arg_one] at harg; linarith
  let ρ : _root_.Path p₁ (Φ p₂) :=
    { toFun := fun t ↦ mobius (polarW t)
      continuous_toFun := by
        have h_eq : (fun t ↦ mobius (polarW t)) =
            fun t ↦ (polarW t + 1) / (polarW t - 1) := funext fun t ↦ mobius_def _
        rw [h_eq]
        have hcontW : Continuous polarW := by dsimp only [polarW]; fun_prop
        exact (hcontW.add continuous_const).div (hcontW.sub continuous_const) fun t ↦
          sub_ne_zero.mpr (hpolarW_props t).2.2.2
      source' := by
        have h0 : polarW 0 = mobius p₁ := by
          dsimp only [polarW, r₁, θ₁]
          simp only [Set.Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero, ← hp₁_arg]
          exact Complex.norm_mul_exp_arg_mul_I (mobius p₁)
        rw [h0, mobius_invol (mobius_mem_slitPlane_iff.mp hp₁_notseg).1]
      target' := by
        have h1eq : polarW 1 = mobius (Φ p₂) := by
          dsimp only [polarW, r₂, θ₂]
          simp only [Set.Icc.coe_one, sub_self, zero_mul, one_mul, zero_add]
          rw [← hp₂_arg, ← (hΦ_off p₂ hp₂_notseg).2]
          exact Complex.norm_mul_exp_arg_mul_I (mobius (Φ p₂))
        rw [h1eq, mobius_invol (mobius_mem_slitPlane_iff.mp (hΦ_off p₂ hp₂_notseg).1).1] }
  have hρ_props : ∀ t : unitInterval,
      ρ t ∉ segment ℝ (-1 : ℂ) 1 ∧ (mobius (ρ t)).arg = (1 - (t : ℝ)) * θ₁ + (t : ℝ) * θ₂ := by
    intro t
    obtain ⟨_, harg, hslit, hne1⟩ := hpolarW_props t
    have hnot : mobius (polarW t) ∉ segment ℝ (-1 : ℂ) 1 := by
      rw [mobius_mem_slitPlane_iff]
      exact ⟨mobius_ne_one hne1, by rwa [mobius_invol hne1]⟩
    exact ⟨hnot, by change (mobius (mobius (polarW t))).arg = _; rw [mobius_invol hne1, harg]⟩
  have hρ_inj : Injective ρ := by
    intro s t hst
    have harg := congrArg (fun z ↦ (mobius z).arg) hst
    rw [(hρ_props s).2, (hρ_props t).2] at harg
    have hdiff : ((s : ℝ) - (t : ℝ)) * (θ₂ - θ₁) = 0 := by linarith
    exact Subtype.ext (sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right (by linarith)))
  have hσ₂_sub_dom : Set.range σ₂ ⊆ dom := by
    rintro z ⟨t, rfl⟩
    by_cases ht0 : t = 0
    · subst ht0; rw [σ₂.source]; exact Or.inr hp₂_notseg
    · by_cases ht1 : t = 1
      · subst ht1; rw [σ₂.target]; exact Or.inr hb_notseg
      · exact Or.inr (hσ₂_ioo (σ₂ t) ⟨t,
          ⟨lt_of_le_of_ne t.property.1 (Ne.symm ht0), lt_of_le_of_ne t.property.2 ht1⟩, rfl⟩).1
  let σ₂Φ : _root_.Path (Φ p₂) (Φ b_pt) := σ₂.map' (hΦ_cont.mono hσ₂_sub_dom)
  have hσ₂Φ_inj : Injective σ₂Φ :=
    _root_.Path.injective_map'_of_injOn hσ₂_inj _ (hΦ_inj.mono hσ₂_sub_dom)
  have hσ₁_range_ge : ∀ z ∈ Set.range σ₁.symm,
      z ∉ segment ℝ (-1 : ℂ) 1 ∧ (z = p₁ ∨ θ₁ < (mobius z).arg) := by
    intro z hz
    by_cases hzp₁ : z = p₁
    · exact ⟨hzp₁ ▸ hp₁_notseg, Or.inl hzp₁⟩
    · by_cases hza : z = a_pt
      · exact ⟨hza ▸ ha_notseg, Or.inr (hza ▸ ha_arg)⟩
      · rw [_root_.Path.symm_range] at hz
        have hioo : z ∈ σ₁ '' Set.Ioo (0 : unitInterval) 1 := by
          rw [← _root_.Path.range_sdiff_endpoints_eq_image_Ioo hσ₁_inj]
          exact ⟨hz, by rintro (rfl | rfl) <;> contradiction⟩
        have hsp := hσ₁_ioo z hioo
        exact ⟨hsp.1, Or.inr hsp.2⟩
  have hσ₂Φ_range_le : ∀ z ∈ Set.range σ₂Φ,
      z ∉ segment ℝ (-1 : ℂ) 1 ∧ (z = Φ p₂ ∨ (mobius z).arg < θ₂) := by
    rintro z ⟨t, rfl⟩
    change Φ (σ₂ t) ∉ _ ∧ (Φ (σ₂ t) = Φ p₂ ∨ (mobius (Φ (σ₂ t))).arg < θ₂)
    by_cases ht0 : t = 0
    · subst ht0; rw [σ₂.source]; exact ⟨(hΦ_off p₂ hp₂_notseg).1, Or.inl rfl⟩
    · by_cases ht1 : t = 1
      · subst ht1; rw [σ₂.target]
        refine ⟨(hΦ_off _ hb_notseg).1, Or.inr ?_⟩
        dsimp only [Φ, θ₂]; rw [(hΦ_off _ hb_notseg).2]
        exact squeezeAngle_strictMono hβ₁0 hb_arg
      · have hioo := hσ₂_ioo (σ₂ t) ⟨t,
          ⟨lt_of_le_of_ne t.property.1 (Ne.symm ht0), lt_of_le_of_ne t.property.2 ht1⟩, rfl⟩
        refine ⟨(hΦ_off _ hioo.1).1, Or.inr ?_⟩
        dsimp only [Φ, θ₂]; rw [(hΦ_off _ hioo.1).2]
        exact squeezeAngle_strictMono hβ₁0 hioo.2
  have hinter12 : Set.range σ₁.symm ∩ Set.range ρ = {p₁} := by
    apply Set.Subset.antisymm
    · rintro z ⟨hz1, ⟨t, rfl⟩⟩
      rcases (hσ₁_range_ge (ρ t) hz1).2 with heq | hgt
      · exact heq
      · exfalso
        have harg := (hρ_props t).2
        have hle : (1 - (t : ℝ)) * θ₁ + (t : ℝ) * θ₂ ≤ θ₁ := by
            nlinarith [t.property.1, t.property.2]
        linarith
    · rintro _ rfl; exact ⟨σ₁.symm.target_mem_range, ρ.source_mem_range⟩
  have h12_inj : Injective (σ₁.symm.trans ρ) :=
    path_trans_injective_of_inter_eq_singleton (_root_.Path.injective_symm_iff.mpr hσ₁_inj)
      hρ_inj hinter12
  have hinter123 : Set.range (σ₁.symm.trans ρ) ∩ Set.range σ₂Φ = {Φ p₂} := by
    apply Set.Subset.antisymm
    · rintro z ⟨hz12, hz3⟩
      rcases (hσ₂Φ_range_le z hz3).2 with heq | hlt
      · exact heq
      · exfalso
        rw [_root_.Path.trans_range] at hz12
        rcases hz12 with hz1 | ⟨t, rfl⟩
        · rcases (hσ₁_range_ge z hz1).2 with rfl | hgt
          · linarith [hp₁_arg]
          · linarith
        · have harg := (hρ_props t).2
          have hge : θ₂ ≤ (1 - (t : ℝ)) * θ₁ + (t : ℝ) * θ₂ := by
              nlinarith [t.property.1, t.property.2]
          linarith
    · rintro _ rfl; exact ⟨(σ₁.symm.trans ρ).target_mem_range, σ₂Φ.source_mem_range⟩
  let γ_ab : _root_.Path a_pt (Φ b_pt) := (σ₁.symm.trans ρ).trans σ₂Φ
  have hγ_ab_inj : Injective γ_ab :=
    path_trans_injective_of_inter_eq_singleton h12_inj hσ₂Φ_inj hinter123
  refine ⟨γ_ab, hγ_ab_inj, ?_⟩
  intro z hz
  rw [← _root_.Path.range_sdiff_endpoints_eq_image_Ioo hγ_ab_inj] at hz
  rcases hz with ⟨hz_ran, hz_not_end⟩
  have hza : z ≠ a_pt := fun h ↦ hz_not_end (Or.inl h)
  have hzb : z ≠ Φ b_pt := fun h ↦ hz_not_end (Or.inr h)
  dsimp only [γ_ab] at hz_ran
  rw [_root_.Path.trans_range, _root_.Path.trans_range] at hz_ran
  rcases hz_ran with (hz1 | ⟨t, rfl⟩) | ⟨t, rfl⟩
  · by_cases hzp₁ : z = p₁
    · subst hzp₁
      exact ⟨hp₁_notseg, Or.inr (Or.inl ⟨by rw [hp₁_arg]; exact hθ₂_lt_θ₁.le, hp₁_arg.le⟩)⟩
    · rw [_root_.Path.symm_range] at hz1
      have hioo : z ∈ σ₁ '' Set.Ioo (0 : unitInterval) 1 := by
        rw [← _root_.Path.range_sdiff_endpoints_eq_image_Ioo hσ₁_inj]
        exact ⟨hz1, by rintro (rfl | rfl) <;> contradiction⟩
      exact ⟨(hσ₁_ioo z hioo).1, Or.inl hioo⟩
  · exact ⟨(hρ_props t).1, Or.inr (Or.inl
      ⟨by rw [(hρ_props t).2]; nlinarith [t.property.1, t.property.2],
       by rw [(hρ_props t).2]; nlinarith [t.property.1, t.property.2]⟩)⟩
  · by_cases ht0 : t = 0
    · subst ht0; rw [σ₂Φ.source]
      exact ⟨(hΦ_off p₂ hp₂_notseg).1, Or.inr (Or.inl
        ⟨by dsimp only [Φ]; rw [(hΦ_off p₂ hp₂_notseg).2, hp₂_arg],
         by dsimp only [Φ]; rw [(hΦ_off p₂ hp₂_notseg).2, hp₂_arg]; exact hθ₂_lt_θ₁.le⟩)⟩
    · by_cases ht1 : t = 1
      · subst ht1; exact (hzb σ₂Φ.target).elim
      · change Φ (σ₂ t) ∉ _ ∧ _
        have hioo : σ₂ t ∈ σ₂ '' Set.Ioo (0 : unitInterval) 1 :=
          ⟨t, ⟨lt_of_le_of_ne t.property.1 (Ne.symm ht0), lt_of_le_of_ne t.property.2 ht1⟩, rfl⟩
        exact ⟨(hΦ_off _ (hσ₂_ioo _ hioo).1).1, Or.inr (Or.inr ⟨σ₂ t, hioo, rfl⟩)⟩

/-- **Stage 1 Gluing Theorem**: If a finite graph `M` is separated by `{x, y}` with `M.Adj x y`
into disjoint nonempty sides `A` and `B`, and both induced pieces `M.induce (A ∪ {x, y})` and
`M.induce (B ∪ {x, y})` have straight-line planar drawings, then there exist `a ∈ A` and `b ∈ B`
such that `M ⊔ fromEdgeSet {s(a, b)}` is topologically planar. -/
theorem exists_isTopologicallyPlanar_sup_edge_of_two_separator [Finite V]
    {M : SimpleGraph V} {x y : V} (hxy : M.Adj x y)
    {A B : Set V} (hAne : A.Nonempty) (hBne : B.Nonempty)
    (hdisj : Disjoint A B) (hxA : x ∉ A) (hyA : y ∉ A) (hxB : x ∉ B) (hyB : y ∉ B)
    (hcover : A ∪ B ∪ ({x, y} : Set V) = Set.univ)
    (hnoedge : ∀ a ∈ A, ∀ b ∈ B, ¬ M.Adj a b)
    (h1 : ∃ ν₁ : ↥(A ∪ ({x, y} : Set V)) → ℂ,
      (M.induce (A ∪ {x, y})).IsPlanarDrawing ν₁
        (fun u v _ ↦ _root_.Path.segment (ν₁ u) (ν₁ v)))
    (h2 : ∃ ν₂ : ↥(B ∪ ({x, y} : Set V)) → ℂ,
      (M.induce (B ∪ {x, y})).IsPlanarDrawing ν₂
        (fun u v _ ↦ _root_.Path.segment (ν₂ u) (ν₂ v))) :
    ∃ a ∈ A, ∃ b ∈ B, (M ⊔ SimpleGraph.fromEdgeSet {s(a, b)}).IsTopologicallyPlanar := by
  classical
  let SA : Set V := A ∪ {x, y}
  let SB : Set V := B ∪ {x, y}
  let xA : SA := ⟨x, Or.inr (Or.inl rfl)⟩
  let yA : SA := ⟨y, Or.inr (Or.inr rfl)⟩
  let xB : SB := ⟨x, Or.inr (Or.inl rfl)⟩
  let yB : SB := ⟨y, Or.inr (Or.inr rfl)⟩
  obtain ⟨a₀, ha₀A⟩ := hAne
  obtain ⟨b₀, hb₀B⟩ := hBne
  let a₀A : SA := ⟨a₀, Or.inl ha₀A⟩
  let b₀B : SB := ⟨b₀, Or.inl hb₀B⟩
  rcases h1 with ⟨ν₁_raw, hD₁_raw⟩
  rcases h2 with ⟨ν₂_raw, hD₂_raw⟩
  have hxyA : (M.induce SA).Adj xA yA := hxy
  have hxyB : (M.induce SB).Adj xB yB := hxy
  -- Normalize side A and extract its connector
  obtain ⟨ν₁, hD₁, hx₁, hy₁, ha₀_im⟩ :=
    exists_normalized_straightLine hD₁_raw (a₀ := a₀A) hxyA.ne
  obtain ⟨β₁, aA, p₁, σ₁, hβ₁0, hβ₁lt, haAx, haAy, hp₁_notseg, hp₁_arg, hσ₁_inj,
      hσ₁_ioo, hA_verts_gt, hA_edges_gt⟩ :=
    exists_lens_connector (a₀ := a₀A) hD₁ hxyA hx₁ hy₁
      (fun h ↦ hxA ((show a₀ = x from congrArg Subtype.val h) ▸ ha₀A))
      (fun h ↦ hyA ((show a₀ = y from congrArg Subtype.val h) ▸ ha₀A)) ha₀_im
  -- Normalize & conjugate side B and extract its connector
  obtain ⟨ν₂, β₂, bB, p₂, σ₂, hD₂, hx₂, hy₂, hβ₂0, hβ₂lt, hbBx, hbBy,
      hp₂_notseg, hp₂_arg, hσ₂_inj, hB_verts_lt, hB_edges_lt, hσ₂_ioo⟩ :=
    exists_conjugated_lens_connector (b₀ := b₀B) hxyB
      (fun h ↦ hxB ((show b₀ = x from congrArg Subtype.val h) ▸ hb₀B))
      (fun h ↦ hyB ((show b₀ = y from congrArg Subtype.val h) ▸ hb₀B)) hD₂_raw
  let Φ : ℂ → ℂ := lensSqueeze β₁
  let dom : Set ℂ := {-1, 1} ∪ (segment ℝ (-1 : ℂ) 1)ᶜ
  obtain ⟨hΦ_neg1, hΦ_1, hΦ_off, hΦ_inj, hΦ_cont⟩ := lensSqueeze_props hβ₁0 hβ₁lt
  let θ₁ : ℝ := -Real.pi + β₁
  let θ₂ : ℝ := squeezeAngle β₁ (Real.pi - β₂)
  have hθ₂_lt_θ₁ : θ₂ < θ₁ := by
    dsimp only [θ₁, θ₂]; rw [squeezeAngle_def]
    have hpi : 0 < Real.pi := Real.pi_pos
    have hlt : Real.pi - β₂ + Real.pi < 2 * Real.pi := by linarith
    have h1 : (β₁ / (4 * Real.pi)) * (Real.pi - β₂ + Real.pi) < β₁ / 2 := by
      calc (β₁ / (4 * Real.pi)) * (Real.pi - β₂ + Real.pi)
          < (β₁ / (4 * Real.pi)) * (2 * Real.pi) :=
            mul_lt_mul_of_pos_left hlt (div_pos hβ₁0 (by positivity))
        _ = β₁ / 2 := by field_simp [hpi.ne']; ring
    linarith
  have haA_in : aA.val ∈ A := by
    rcases aA.property with h | (h | h)
    · exact h
    · exact (haAx (Subtype.ext h)).elim
    · exact (haAy (Subtype.ext h)).elim
  have hbB_in : bB.val ∈ B := by
    rcases bB.property with h | (h | h)
    · exact h
    · exact (hbBx (Subtype.ext h)).elim
    · exact (hbBy (Subtype.ext h)).elim
  have haA_notseg : ν₁ aA ∉ segment ℝ (-1 : ℂ) 1 :=
    vertex_notMem_segment_of_planar hD₁ hxyA hx₁ hy₁ haAx haAy
  obtain ⟨γ_ab, hγ_ab_inj, hγ_ab_ioo⟩ := exists_polar_bridge_path hβ₁0 hβ₁lt hβ₂0 hβ₂lt
    hp₁_notseg hp₁_arg haA_notseg (hA_verts_gt aA haAx haAy) hσ₁_inj
    (fun z hz ↦ ⟨(hσ₁_ioo z hz).1, (hσ₁_ioo z hz).2.1⟩)
    hp₂_notseg hp₂_arg (hB_verts_lt bB hbBx hbBy).1 (hB_verts_lt bB hbBx hbBy).2 hσ₂_inj
    (fun z hz ↦ ⟨(hσ₂_ioo z hz).1, (hσ₂_ioo z hz).2.1⟩)
  -- Define global vertex map ν : V → ℂ and edge paths for M' := M ⊔ fromEdgeSet {s(aA.1, bB.1)}
  let M' : SimpleGraph V := M ⊔ SimpleGraph.fromEdgeSet {s(aA.val, bB.val)}
  have hmem_case : ∀ v : V, v = x ∨ v = y ∨ v ∈ A ∨ v ∈ B := fun v ↦ by
    have : v ∈ A ∪ B ∪ ({x, y} : Set V) := by rw [hcover]; trivial
    rcases this with (hA | hB) | (rfl | rfl)
    · exact Or.inr (Or.inr (Or.inl hA))
    · exact Or.inr (Or.inr (Or.inr hB))
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  let ν : V → ℂ := fun v ↦
    if hv : v ∈ SA then ν₁ ⟨v, hv⟩ else Φ (ν₂ ⟨v, by
      rcases hmem_case v with rfl | rfl | hA | hB
      · exact (hv (Or.inr (Or.inl rfl))).elim
      · exact (hv (Or.inr (Or.inr rfl))).elim
      · exact (hv (Or.inl hA)).elim
      · exact Or.inl hB⟩)
  have hν_A : ∀ (u : SA), ν u.val = ν₁ u := fun u ↦ by simp [ν, u.property]
  have hν_x : ν x = -1 := (hν_A xA).trans hx₁
  have hν_y : ν y = 1 := (hν_A yA).trans hy₁
  have hν_B : ∀ (u : SB), ν u.val = Φ (ν₂ u) := by
    rintro ⟨u, huB | (hux | huy)⟩
    · have hnotSA : u ∉ SA := by
        rintro (huA | (rfl | rfl))
        · exact Set.disjoint_left.mp hdisj huA huB
        · exact hxB huB
        · exact hyB huB
      simp [ν, hnotSA]
    · have hsub : (⟨u, Or.inr (Or.inl hux)⟩ : SB) = xB := Subtype.ext hux
      rw [hsub]; change ν x = Φ (ν₂ xB); dsimp only [Φ]; rw [hν_x, hx₂, hΦ_neg1]
    · have hsub : (⟨u, Or.inr (Or.inr huy)⟩ : SB) = yB := Subtype.ext huy
      rw [hsub]; change ν y = Φ (ν₂ yB); dsimp only [Φ]; rw [hν_y, hy₂, hΦ_1]
  have hν_A_prop : ∀ w ∈ A, ν w ∉ segment ℝ (-1 : ℂ) 1 ∧ θ₁ < (mobius (ν w)).arg := by
    intro w hwA
    have hwx : (⟨w, Or.inl hwA⟩ : SA) ≠ xA :=
      fun h ↦ hxA ((show w = x from congrArg Subtype.val h) ▸ hwA)
    have hwy : (⟨w, Or.inl hwA⟩ : SA) ≠ yA :=
      fun h ↦ hyA ((show w = y from congrArg Subtype.val h) ▸ hwA)
    rw [hν_A ⟨w, Or.inl hwA⟩]
    exact ⟨vertex_notMem_segment_of_planar hD₁ hxyA hx₁ hy₁ hwx hwy,
      hA_verts_gt ⟨w, Or.inl hwA⟩ hwx hwy⟩
  have hν_B_prop : ∀ w ∈ B, ν w ∉ segment ℝ (-1 : ℂ) 1 ∧ (mobius (ν w)).arg < θ₂ := by
    intro w hwB
    have hwx : (⟨w, Or.inl hwB⟩ : SB) ≠ xB :=
      fun h ↦ hxB ((show w = x from congrArg Subtype.val h) ▸ hwB)
    have hwy : (⟨w, Or.inl hwB⟩ : SB) ≠ yB :=
      fun h ↦ hyB ((show w = y from congrArg Subtype.val h) ▸ hwB)
    rw [hν_B ⟨w, Or.inl hwB⟩]
    have hvb := hB_verts_lt ⟨w, Or.inl hwB⟩ hwx hwy
    exact ⟨(hΦ_off _ hvb.1).1, by rw [(hΦ_off _ hvb.1).2]; exact squeezeAngle_strictMono hβ₁0 hvb.2⟩
  have hν_inj : Injective ν := by
    intro u v huv
    rcases hmem_case u with rfl | rfl | huA | huB <;>
    rcases hmem_case v with rfl | rfl | hvA | hvB
    · rfl
    · rw [hν_x, hν_y] at huv; norm_num at huv
    · exfalso; exact (hν_A_prop v hvA).1 (huv ▸ hν_x ▸ left_mem_segment ℝ _ _)
    · exfalso; exact (hν_B_prop v hvB).1 (huv ▸ hν_x ▸ left_mem_segment ℝ _ _)
    · rw [hν_y, hν_x] at huv; norm_num at huv
    · rfl
    · exfalso; exact (hν_A_prop v hvA).1 (huv ▸ hν_y ▸ right_mem_segment ℝ _ _)
    · exfalso; exact (hν_B_prop v hvB).1 (huv ▸ hν_y ▸ right_mem_segment ℝ _ _)
    · exfalso; exact (hν_A_prop u huA).1 (huv.symm ▸ hν_x ▸ left_mem_segment ℝ _ _)
    · exfalso; exact (hν_A_prop u huA).1 (huv.symm ▸ hν_y ▸ right_mem_segment ℝ _ _)
    · rw [hν_A ⟨u, Or.inl huA⟩, hν_A ⟨v, Or.inl hvA⟩] at huv
      exact congrArg Subtype.val (hD₁.injective_vertex huv)
    · exfalso
      have harg := congrArg (fun z ↦ (mobius z).arg) huv
      linarith [(hν_A_prop u huA).2, (hν_B_prop v hvB).2]
    · exfalso; exact (hν_B_prop u huB).1 (huv.symm ▸ hν_x ▸ left_mem_segment ℝ _ _)
    · exfalso; exact (hν_B_prop u huB).1 (huv.symm ▸ hν_y ▸ right_mem_segment ℝ _ _)
    · exfalso
      have harg := congrArg (fun z ↦ (mobius z).arg) huv
      linarith [(hν_A_prop v hvA).2, (hν_B_prop u huB).2]
    · rw [hν_B ⟨u, Or.inl huB⟩, hν_B ⟨v, Or.inl hvB⟩] at huv
      have hu_dom : ν₂ ⟨u, Or.inl huB⟩ ∈ dom :=
        Or.inr (hB_verts_lt ⟨u, Or.inl huB⟩
          (fun h ↦ hxB ((show u = x from congrArg Subtype.val h) ▸ huB))
          (fun h ↦ hyB ((show u = y from congrArg Subtype.val h) ▸ huB))).1
      have hv_dom : ν₂ ⟨v, Or.inl hvB⟩ ∈ dom :=
        Or.inr (hB_verts_lt ⟨v, Or.inl hvB⟩
          (fun h ↦ hxB ((show v = x from congrArg Subtype.val h) ▸ hvB))
          (fun h ↦ hyB ((show v = y from congrArg Subtype.val h) ▸ hvB))).1
      exact congrArg Subtype.val (hD₂.injective_vertex (hΦ_inj hu_dom hv_dom huv))
  have hM'_edge_class : ∀ u v : V, M'.Adj u v →
      s(u, v) = s(x, y) ∨
      (u ∈ SA ∧ v ∈ SA ∧ M.Adj u v ∧ s(u, v) ≠ s(x, y)) ∨
      (u ∈ SB ∧ v ∈ SB ∧ M.Adj u v ∧ s(u, v) ≠ s(x, y)) ∨
      s(u, v) = s(aA.val, bB.val) := by
    intro u v huv
    rcases huv with hM | hnew
    · by_cases hsame : s(u, v) = s(x, y)
      · exact Or.inl hsame
      · rcases hmem_case u with rfl | rfl | huA | huB <;>
        rcases hmem_case v with rfl | rfl | hvA | hvB
        · exact (hM.ne rfl).elim
        · exact (hsame rfl).elim
        · exact Or.inr (Or.inl ⟨Or.inr (Or.inl rfl), Or.inl hvA, hM, hsame⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨Or.inr (Or.inl rfl), Or.inl hvB, hM, hsame⟩))
        · exact (hsame Sym2.eq_swap).elim
        · exact (hM.ne rfl).elim
        · exact Or.inr (Or.inl ⟨Or.inr (Or.inr rfl), Or.inl hvA, hM, hsame⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨Or.inr (Or.inr rfl), Or.inl hvB, hM, hsame⟩))
        · exact Or.inr (Or.inl ⟨Or.inl huA, Or.inr (Or.inl rfl), hM, hsame⟩)
        · exact Or.inr (Or.inl ⟨Or.inl huA, Or.inr (Or.inr rfl), hM, hsame⟩)
        · exact Or.inr (Or.inl ⟨Or.inl huA, Or.inl hvA, hM, hsame⟩)
        · exact (hnoedge u huA v hvB hM).elim
        · exact Or.inr (Or.inr (Or.inl ⟨Or.inl huB, Or.inr (Or.inl rfl), hM, hsame⟩))
        · exact Or.inr (Or.inr (Or.inl ⟨Or.inl huB, Or.inr (Or.inr rfl), hM, hsame⟩))
        · exact (hnoedge v hvA u huB hM.symm).elim
        · exact Or.inr (Or.inr (Or.inl ⟨Or.inl huB, Or.inl hvB, hM, hsame⟩))
    · simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff] at hnew
      exact Or.inr (Or.inr (Or.inr hnew.1))
  have hB_seg_sub_dom : ∀ (u v : SB), (M.induce SB).Adj u v → s(u, v) ≠ s(xB, yB) →
      Set.range (_root_.Path.segment (ν₂ u) (ν₂ v)) ⊆ dom := by
    rintro u v huv hne z ⟨t, rfl⟩
    by_cases ht0 : t = 0
    · subst ht0; simp only [_root_.Path.source]
      by_cases hux : u = xB
      · subst hux; rw [hx₂]; exact Or.inl (Or.inl rfl)
      · by_cases huy : u = yB
        · subst huy; rw [hy₂]; exact Or.inl (Or.inr rfl)
        · exact Or.inr (hB_verts_lt u hux huy).1
    · by_cases ht1 : t = 1
      · subst ht1; simp only [_root_.Path.target]
        by_cases hvx : v = xB
        · subst hvx; rw [hx₂]; exact Or.inl (Or.inl rfl)
        · by_cases hvy : v = yB
          · subst hvy; rw [hy₂]; exact Or.inl (Or.inr rfl)
          · exact Or.inr (hB_verts_lt v hvx hvy).1
      · exact Or.inr (hB_edges_lt u v huv hne _ (by
          rw [← path_segment_image_Ioo]
          exact ⟨t, ⟨lt_of_le_of_ne t.property.1
              (Ne.symm ht0), lt_of_le_of_ne t.property.2 ht1⟩, rfl⟩)).1
  -- Build edge paths together with their exact bucket classification (avoiding nested split_ifs!)
  have hγ_exists : ∀ ⦃u v : V⦄ (h : M'.Adj u v), ∃ p : _root_.Path (ν u) (ν v),
      Injective p ∧
      ((s(u, v) = s(x, y) ∧ p '' Set.Ioo (0 : unitInterval) 1 = openSegment ℝ (-1 : ℂ) 1) ∨
       (∃ (uA vA : SA) (hA : (M.induce SA).Adj uA vA), uA.val = u ∧ vA.val = v ∧ s(u, v) ≠ s(x, y) ∧
         p '' Set.Ioo (0 : unitInterval) 1 = openSegment ℝ (ν₁ uA) (ν₁ vA) ∧
         ∀ z ∈ p '' Set.Ioo (0 : unitInterval) 1,
           z ∉ segment ℝ (-1 : ℂ) 1 ∧ θ₁ < (mobius z).arg) ∨
       (∃ (uB vB : SB) (hB : (M.induce SB).Adj uB vB), uB.val = u ∧ vB.val = v ∧ s(u, v) ≠ s(x, y) ∧
         p '' Set.Ioo (0 : unitInterval) 1 = Φ '' openSegment ℝ (ν₂ uB) (ν₂ vB) ∧
         ∀ z ∈ p '' Set.Ioo (0 : unitInterval) 1,
           z ∉ segment ℝ (-1 : ℂ) 1 ∧ (mobius z).arg < θ₂) ∨
       (s(u, v) = s(aA.val, bB.val) ∧
         p '' Set.Ioo (0 : unitInterval) 1 = γ_ab '' Set.Ioo (0 : unitInterval) 1)) := by
    intro u v h
    rcases hM'_edge_class u v h with h1 | ⟨huA, hvA, hM, hne1⟩ | ⟨huB, hvB, hM, hne1⟩ | hnew
    · refine ⟨_root_.Path.segment (ν u) (ν v),
        _root_.Path.segment_injective_of_ne (hν_inj.ne h.ne), Or.inl ⟨h1, ?_⟩⟩
      rw [path_segment_image_Ioo]
      rcases Sym2.eq_iff.mp h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hν_x, hν_y]
      · rw [hν_x, hν_y, openSegment_symm]
    · let uA : SA := ⟨u, huA⟩
      let vA : SA := ⟨v, hvA⟩
      have hneA : s(uA, vA) ≠ s(xA, yA) := sym2_subtype_ne rfl rfl rfl rfl hne1
      refine ⟨_root_.Path.segment (ν u) (ν v),
        _root_.Path.segment_injective_of_ne (hν_inj.ne h.ne),
        Or.inr (Or.inl ⟨uA, vA, hM, rfl, rfl, hne1, ?_, ?_⟩)⟩
      · rw [path_segment_image_Ioo, hν_A uA, hν_A vA]
      · intro z hz
        rw [path_segment_image_Ioo, hν_A uA, hν_A vA] at hz
        exact ⟨edge_openSegment_notMem_segment_of_planar hD₁ hxyA
            (show (M.induce SA).Adj uA vA from hM) hneA hx₁ hy₁ hz,
          hA_edges_gt uA vA hM hneA z hz⟩
    · let uB : SB := ⟨u, huB⟩
      let vB : SB := ⟨v, hvB⟩
      have hneB : s(uB, vB) ≠ s(xB, yB) := sym2_subtype_ne rfl rfl rfl rfl hne1
      have hinj_seg := _root_.Path.segment_injective_of_ne (hD₂.injective_vertex.ne
        (show uB ≠ vB from fun heq ↦ h.ne (congrArg Subtype.val heq)))
      let pB : _root_.Path (ν u) (ν v) :=
        ((_root_.Path.segment (ν₂ uB) (ν₂ vB)).map'
          (hΦ_cont.mono (hB_seg_sub_dom uB vB hM hneB))).cast (hν_B uB) (hν_B vB)
      have hinj_pB : Injective pB := (_root_.Path.injective_cast_iff _ _ _).mpr
        (_root_.Path.injective_map'_of_injOn hinj_seg _
          (hΦ_inj.mono (hB_seg_sub_dom uB vB hM hneB)))
      refine ⟨pB, hinj_pB, Or.inr (Or.inr (Or.inl ⟨uB, vB, hM, rfl, rfl, hne1, ?_, ?_⟩))⟩
      · change (Φ ∘ _root_.Path.segment (ν₂ uB) (ν₂ vB)) '' Set.Ioo (0 : unitInterval) 1 = _
        rw [Set.image_comp, path_segment_image_Ioo]
      · rintro z ⟨t, ht, rfl⟩
        change Φ (_root_.Path.segment (ν₂ uB) (ν₂ vB) t) ∉ _ ∧
          (mobius (Φ (_root_.Path.segment (ν₂ uB) (ν₂ vB) t))).arg < θ₂
        have hopen : _root_.Path.segment (ν₂ uB) (ν₂ vB) t ∈ openSegment ℝ (ν₂ uB) (ν₂ vB) := by
          rw [← path_segment_image_Ioo]; exact ⟨t, ht, rfl⟩
        have heb := hB_edges_lt uB vB hM hneB _ hopen
        exact ⟨(hΦ_off _ heb.1).1, by
          rw [(hΦ_off _ heb.1).2]; exact squeezeAngle_strictMono hβ₁0 heb.2⟩
    · rcases Sym2.eq_iff.mp hnew with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine ⟨γ_ab.cast (hν_A aA) (hν_B bB),
          (_root_.Path.injective_cast_iff _ _ _).mpr hγ_ab_inj,
          Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩
      · refine ⟨γ_ab.symm.cast (hν_B bB) (hν_A aA),
          (_root_.Path.injective_cast_iff _ _ _).mpr
            (_root_.Path.injective_symm_iff.mpr hγ_ab_inj),
          Or.inr (Or.inr (Or.inr ⟨Sym2.eq_swap, ?_⟩))⟩
        change γ_ab.symm '' Set.Ioo (0 : unitInterval) 1 = _
        rw [← _root_.Path.range_sdiff_endpoints_eq_image_Ioo
            (_root_.Path.injective_symm_iff.mpr hγ_ab_inj),
          ← _root_.Path.range_sdiff_endpoints_eq_image_Ioo hγ_ab_inj,
          _root_.Path.symm_range, Set.pair_comm]
  choose γ hγ_cases using hγ_exists
  -- Assemble the planar drawing via IsPlanarDrawing.of_unsymmetrized!
  refine ⟨aA.val, haA_in, bB.val, hbB_in,
    IsPlanarDrawing.of_unsymmetrized hν_inj γ (fun _ _ h ↦ (hγ_cases h).1) ?_ ?_⟩
  · -- Vertex avoidance: ν w ∉ γ h '' Ioo 0 1
    intro u v h w hw
    rcases (hγ_cases h).2 with ⟨_, hseg⟩ | ⟨uA, vA, hA, _, _, _, hseg, harg⟩ |
        ⟨uB, vB, hB, huB, hvB, hne_uv, hseg, harg⟩ | ⟨_, hseg⟩
    · rw [hseg] at hw
      rcases hmem_case w with rfl | rfl | hwA | hwB
      · rw [hν_x] at hw
        rcases hw with ⟨s, t, hs, ht, hst, heq⟩
        have hre := congrArg Complex.re heq; simp at hre; linarith
      · rw [hν_y] at hw
        rcases hw with ⟨s, t, hs, ht, hst, heq⟩
        have hre := congrArg Complex.re heq; simp at hre; linarith
      · exact (hν_A_prop w hwA).1 (openSegment_subset_segment ℝ _ _ hw)
      · exact (hν_B_prop w hwB).1 (openSegment_subset_segment ℝ _ _ hw)
    · have hwp := harg (ν w) hw
      rcases hmem_case w with rfl | rfl | hwA | hwB
      · exact hwp.1 (hν_x ▸ left_mem_segment ℝ _ _)
      · exact hwp.1 (hν_y ▸ right_mem_segment ℝ _ _)
      · rw [hseg, hν_A ⟨w, Or.inl hwA⟩] at hw
        exact hD₁.vertex_notMem_image_Ioo hA ⟨w, Or.inl hwA⟩
          (by rw [path_segment_image_Ioo]; exact hw)
      · linarith [(hν_B_prop w hwB).2, hwp.2]
    · have hwp := harg (ν w) hw
      rcases hmem_case w with rfl | rfl | hwA | hwB
      · exact hwp.1 (hν_x ▸ left_mem_segment ℝ _ _)
      · exact hwp.1 (hν_y ▸ right_mem_segment ℝ _ _)
      · linarith [(hν_A_prop w hwA).2, hwp.2]
      · rw [hseg, hν_B ⟨w, Or.inl hwB⟩] at hw
        rcases hw with ⟨z, hz_open, hzeq⟩
        have hneB : s(uB, vB) ≠ s(xB, yB) := sym2_subtype_ne huB hvB rfl rfl hne_uv
        have hz_dom : z ∈ dom := Or.inr (hB_edges_lt uB vB hB hneB z hz_open).1
        have hw_dom : ν₂ ⟨w, Or.inl hwB⟩ ∈ dom := Or.inr (hB_verts_lt ⟨w, Or.inl hwB⟩
          (fun h0 ↦ hxB ((show w = x from congrArg Subtype.val h0) ▸ hwB))
          (fun h0 ↦ hyB ((show w = y from congrArg Subtype.val h0) ▸ hwB))).1
        exact hD₂.vertex_notMem_image_Ioo hB ⟨w, Or.inl hwB⟩
          (by rw [path_segment_image_Ioo, ← hΦ_inj hz_dom hw_dom hzeq]; exact hz_open)
    · rw [hseg] at hw
      obtain ⟨hnotseg, h3cases⟩ := hγ_ab_ioo (ν w) hw
      rcases hmem_case w with rfl | rfl | hwA | hwB
      · exact hnotseg (hν_x ▸ left_mem_segment ℝ _ _)
      · exact hnotseg (hν_y ▸ right_mem_segment ℝ _ _)
      · rcases h3cases with h1 | h2 | h3
        · exact (hσ₁_ioo (ν w) h1).2.2.1 ⟨w, Or.inl hwA⟩ (hν_A ⟨w, Or.inl hwA⟩)
        · linarith [(hν_A_prop w hwA).2, h2.2]
        · rcases h3 with ⟨z, hz, hzeq⟩
          have harg := (hΦ_off z (hσ₂_ioo z hz).1).2
          have hlt : (mobius (ν w)).arg < θ₂ := by
            rw [← hzeq, harg]; exact squeezeAngle_strictMono hβ₁0 (hσ₂_ioo z hz).2.1
          linarith [(hν_A_prop w hwA).2]
      · rcases h3cases with h1 | h2 | h3
        · linarith [(hν_B_prop w hwB).2, (hσ₁_ioo (ν w) h1).2.1]
        · linarith [(hν_B_prop w hwB).2, h2.1]
        · rcases h3 with ⟨z, hz, hzeq⟩
          have hz_dom : z ∈ dom := Or.inr (hσ₂_ioo z hz).1
          have hw_dom : ν₂ ⟨w, Or.inl hwB⟩ ∈ dom := Or.inr (hB_verts_lt ⟨w, Or.inl hwB⟩
            (fun h0 ↦ hxB ((show w = x from congrArg Subtype.val h0) ▸ hwB))
            (fun h0 ↦ hyB ((show w = y from congrArg Subtype.val h0) ▸ hwB))).1
          rw [hν_B ⟨w, Or.inl hwB⟩] at hzeq
          exact (hσ₂_ioo z hz).2.2.1 ⟨w, Or.inl hwB⟩ (hΦ_inj hz_dom hw_dom hzeq)
  · -- Edge-edge interior disjointness
    intro u v u' v' h h' hne_e
    rw [Set.disjoint_left]
    intro z hz hz'
    rcases (hγ_cases h).2 with ⟨h1, hseg1⟩ | ⟨uA, vA, hA, huA, hvA, hne1, hseg1, harg1⟩ |
        ⟨uB, vB, hB, huB, hvB, hne1, hseg1, harg1⟩ | ⟨h1, hseg1⟩ <;>
    rcases (hγ_cases h').2 with ⟨h2, hseg2⟩ | ⟨uA', vA', hA', huA', hvA', hne2, hseg2, harg2⟩ |
        ⟨uB', vB', hB', huB', hvB', hne2, hseg2, harg2⟩ | ⟨h2, hseg2⟩
    · exact hne_e (h1.trans h2.symm)
    · exact (harg2 z hz').1 (openSegment_subset_segment ℝ _ _ (hseg1 ▸ hz))
    · exact (harg2 z hz').1 (openSegment_subset_segment ℝ _ _ (hseg1 ▸ hz))
    · exact (hγ_ab_ioo z (hseg2 ▸ hz')).1 (openSegment_subset_segment ℝ _ _ (hseg1 ▸ hz))
    · exact (harg1 z hz).1 (openSegment_subset_segment ℝ _ _ (hseg2 ▸ hz'))
    · rw [hseg1] at hz; rw [hseg2] at hz'
      have hneA : s(uA, vA) ≠ s(uA', vA') := sym2_subtype_ne huA hvA huA' hvA' hne_e
      exact Set.disjoint_left.mp (hD₁.disjoint_image_Ioo hA hA' hneA)
        (by rw [path_segment_image_Ioo]; exact hz) (by rw [path_segment_image_Ioo]; exact hz')
    · linarith [(harg1 z hz).2, (harg2 z hz').2]
    · obtain ⟨_, h3cases⟩ := hγ_ab_ioo z (hseg2 ▸ hz')
      rcases h3cases with c1 | c2 | c3
      · exact (hσ₁_ioo z c1).2.2.2 uA vA hA (hseg1 ▸ hz)
      · linarith [(harg1 z hz).2, c2.2]
      · rcases c3 with ⟨w, hw, rfl⟩
        have hlt : (mobius (Φ w)).arg < θ₂ := by
          rw [(hΦ_off w (hσ₂_ioo w hw).1).2]; exact squeezeAngle_strictMono hβ₁0 (hσ₂_ioo w hw).2.1
        linarith [(harg1 (Φ w) hz).2]
    · exact (harg1 z hz).1 (openSegment_subset_segment ℝ _ _ (hseg2 ▸ hz'))
    · linarith [(harg1 z hz).2, (harg2 z hz').2]
    · rw [hseg1] at hz; rw [hseg2] at hz'
      rcases hz with ⟨w1, hw1, rfl⟩
      rcases hz' with ⟨w2, hw2, hweq⟩
      have hneB1 : s(uB, vB) ≠ s(xB, yB) := sym2_subtype_ne huB hvB rfl rfl hne1
      have hneB2 : s(uB', vB') ≠ s(xB, yB) := sym2_subtype_ne huB' hvB' rfl rfl hne2
      have hw12 : w1 = w2 := hΦ_inj
        (Or.inr (hB_edges_lt uB vB hB hneB1 w1 hw1).1)
        (Or.inr (hB_edges_lt uB' vB' hB' hneB2 w2 hw2).1) hweq.symm
      subst hw12
      have hneB : s(uB, vB) ≠ s(uB', vB') := sym2_subtype_ne huB hvB huB' hvB' hne_e
      exact Set.disjoint_left.mp (hD₂.disjoint_image_Ioo hB hB' hneB)
        (by rw [path_segment_image_Ioo]; exact hw1) (by rw [path_segment_image_Ioo]; exact hw2)
    · obtain ⟨_, h3cases⟩ := hγ_ab_ioo z (hseg2 ▸ hz')
      rcases h3cases with c1 | c2 | c3
      · linarith [(harg1 z hz).2, (hσ₁_ioo z c1).2.1]
      · linarith [(harg1 z hz).2, c2.1]
      · rw [hseg1] at hz
        rcases hz with ⟨w1, hw1, rfl⟩
        rcases c3 with ⟨w2, hw2, hweq⟩
        have hneB1 : s(uB, vB) ≠ s(xB, yB) := sym2_subtype_ne huB hvB rfl rfl hne1
        have hw12 : w1 = w2 := hΦ_inj
          (Or.inr (hB_edges_lt uB vB hB hneB1 w1 hw1).1)
          (Or.inr (hσ₂_ioo w2 hw2).1) hweq.symm
        subst hw12
        exact (hσ₂_ioo w1 hw2).2.2.2 uB vB hB hw1
    · exact (hγ_ab_ioo z (hseg1 ▸ hz)).1 (openSegment_subset_segment ℝ _ _ (hseg2 ▸ hz'))
    · obtain ⟨_, h3cases⟩ := hγ_ab_ioo z (hseg1 ▸ hz)
      rcases h3cases with c1 | c2 | c3
      · exact (hσ₁_ioo z c1).2.2.2 uA' vA' hA' (hseg2 ▸ hz')
      · linarith [(harg2 z hz').2, c2.2]
      · rcases c3 with ⟨w, hw, rfl⟩
        have hlt : (mobius (Φ w)).arg < θ₂ := by
          rw [(hΦ_off w (hσ₂_ioo w hw).1).2]; exact squeezeAngle_strictMono hβ₁0 (hσ₂_ioo w hw).2.1
        linarith [(harg2 (Φ w) hz').2]
    · obtain ⟨_, h3cases⟩ := hγ_ab_ioo z (hseg1 ▸ hz)
      rcases h3cases with c1 | c2 | c3
      · linarith [(harg2 z hz').2, (hσ₁_ioo z c1).2.1]
      · linarith [(harg2 z hz').2, c2.1]
      · rw [hseg2] at hz'
        rcases hz' with ⟨w1, hw1, rfl⟩
        rcases c3 with ⟨w2, hw2, hweq⟩
        have hneB2 : s(uB', vB') ≠ s(xB, yB) := sym2_subtype_ne huB' hvB' rfl rfl hne2
        have hw12 : w1 = w2 := hΦ_inj
          (Or.inr (hB_edges_lt uB' vB' hB' hneB2 w1 hw1).1)
          (Or.inr (hσ₂_ioo w2 hw2).1) hweq.symm
        subst hw12
        exact (hσ₂_ioo w1 hw2).2.2.2 uB' vB' hB' hw1
    · exact hne_e (h1.trans h2.symm)

end PlanarLensGluing

end SimpleGraph
