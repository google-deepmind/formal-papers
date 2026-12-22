module

public import PaperLib.Topology.SurfaceMappingClass.BlockSpanInjective
public import PaperLib.Topology.SurfaceMappingClass.BoundaryOrientation
public import PaperLib.Topology.SurfaceMappingClass.HyperbolicCollar

import TauCeti.Analysis.Normed.Module.FilledHull

/-!
# Opposite Half-Plane Separation for Standard Block-Span Curves

This module proves the opposite half-plane separation theorems used to establish uniform handedness
across the dual tree of the standard pants decomposition on `HyperbolicSurface hg` (`g ≥ 2`):

1. `curveSeparates_of_crossing_witness`: if three pairwise disjoint equivariant curves with
   pairwise disjoint fixed-point sets and `c₀` injective admit both disjoint crossing-path pairs
   `(α₁₁, α₂₂)` and `(α₁₂, α₂₁)`, then `CurveSeparates (sphere 0 1) r₀ a₀ a₁ a₂`.
2. `mem_boundaryLeftHalfPlane_iff_not_of_curveSeparates`: four-point `CurveSeparates` on the unit
   circle implies opposite boundary half-planes of the separating geodesic.
3. `blockSpan_separates_block_and_outside`: curves whose disk footprints lie on opposite sides of
   the long chord `[4a + ε, 4b - ε]` have attracting fixed points strictly separated by
   `hyperbolicAxis (blockNeck a b)`.
-/

public section

noncomputable section

open Filter Metric MulAction Set Topology UpperHalfPlane
open scoped MatrixGroups OnePoint Pointwise Real

namespace TauCeti.UpperHalfPlane

open Homeomorph.MappingClassGroup (polygonArc)

private def forwardRayPath {g : PSL(2, ℝ)} (hg : IsHyperbolic g) {c : ℝ → ℍ}
    (hc_cont : Continuous c) (hc_eq : ∀ t : ℝ, c (t + 1) = g • c t) (t₀ : ℝ) :
    Path (discCoordinate UpperHalfPlane.I (c t₀))
      (cayleyBoundary (attractingFixedPoint hg) : ℂ) where
  toFun u :=
    if u = 1 then (cayleyBoundary (attractingFixedPoint hg) : ℂ)
    else discCoordinate UpperHalfPlane.I (c (t₀ + (u : ℝ) / (1 - (u : ℝ))))
  source' := by simp
  target' := by simp
  continuous_toFun := by
    rw [continuous_iff_continuousAt]
    intro u
    by_cases hu1 : u = 1
    · subst hu1
      have htop : Tendsto (fun v : unitInterval ↦ t₀ + (v : ℝ) / (1 - (v : ℝ)))
          (𝓝[≠] (1 : unitInterval)) atTop := by
        have hnum : Tendsto (fun v : unitInterval ↦ (v : ℝ))
            (𝓝[≠] (1 : unitInterval)) (𝓝 (1 : ℝ)) :=
          (continuous_subtypeVal.tendsto 1).mono_left nhdsWithin_le_nhds
        have hden : Tendsto (fun v : unitInterval ↦ 1 - (v : ℝ))
            (𝓝[≠] (1 : unitInterval)) (𝓝[>] (0 : ℝ)) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨?_, ?_⟩
          · have h1 : Tendsto (fun v : unitInterval ↦ 1 - (v : ℝ))
                (𝓝 (1 : unitInterval)) (𝓝 (1 - 1)) :=
              tendsto_const_nhds.sub (continuous_subtypeVal.tendsto 1)
            rw [sub_self] at h1; exact h1.mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with v hv1
            exact sub_pos.2 (lt_of_le_of_ne (unitInterval.le_one v) fun h ↦ hv1 (Subtype.ext h))
        exact tendsto_const_nhds.add_atTop
          ((hnum.pos_mul_atTop zero_lt_one (tendsto_inv_nhdsGT_zero.comp hden)).congr
            fun _ ↦ (div_eq_mul_inv _ _).symm)
      have hlim := (tendsto_discCoordinate_I_equivariant_atTop hg hc_cont hc_eq).comp htop
      rw [continuousAt_iff_punctured_nhds, ite_eq_left rfl]
      refine hlim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with v hv1
      simp [mem_compl_singleton_iff.1 hv1]
    · have hsub_ne : (1 : ℝ) - (u : ℝ) ≠ 0 := sub_ne_zero.2 fun h ↦ hu1 (Subtype.ext h.symm)
      have hcont_at : ContinuousAt
          (fun v : unitInterval ↦
            discCoordinate UpperHalfPlane.I (c (t₀ + (v : ℝ) / (1 - (v : ℝ))))) u :=
        (continuous_discCoordinate UpperHalfPlane.I).continuousAt.comp
          (hc_cont.continuousAt.comp (continuousAt_const.add
            (continuous_subtypeVal.continuousAt.div
              (continuousAt_const.sub continuous_subtypeVal.continuousAt) hsub_ne)))
      refine hcont_at.congr ?_
      filter_upwards [isOpen_ne.mem_nhds hu1] with v hv1
      simp [hv1]

private theorem forwardRayPath_mem_of_lt_one {g : PSL(2, ℝ)} (hg : IsHyperbolic g) {c : ℝ → ℍ}
    (hc_cont : Continuous c) (hc_eq : ∀ t : ℝ, c (t + 1) = g • c t) (t₀ : ℝ)
    {u : unitInterval} (hu : u ≠ 1) :
    forwardRayPath hg hc_cont hc_eq t₀ u ∈ discCoordinate UpperHalfPlane.I '' (c '' Ici t₀) := by
  simp only [forwardRayPath, Path.coe_mk_mk, hu, ↓reduceIte]
  refine ⟨c (t₀ + (u : ℝ) / (1 - (u : ℝ))), ⟨_, ?_, rfl⟩, rfl⟩
  have h1 : 0 < 1 - (u : ℝ) := sub_pos.2 (lt_of_le_of_ne u.property.2 fun h ↦ hu (Subtype.ext h))
  have hdiv : 0 ≤ (u : ℝ) / (1 - (u : ℝ)) := div_nonneg u.property.1 h1.le
  change t₀ ≤ t₀ + (u : ℝ) / (1 - (u : ℝ)); linarith

private def backwardRayPath {g : PSL(2, ℝ)} (hg : IsHyperbolic g) {c : ℝ → ℍ}
    (hc_cont : Continuous c) (hc_eq : ∀ t : ℝ, c (t + 1) = g • c t) (t₀ : ℝ) :
    Path (cayleyBoundary (repellingFixedPoint hg) : ℂ)
      (discCoordinate UpperHalfPlane.I (c t₀)) :=
  (forwardRayPath (isHyperbolic_inv_iff.2 hg) (c := fun t ↦ c (-t)) (hc_cont.comp continuous_neg)
    (fun t ↦ by
      have h := hc_eq (-t - 1)
      rw [show -t - 1 + 1 = -t by ring] at h
      rw [show -(t + 1) = -t - 1 by ring, h, inv_smul_smul]) (-t₀)).symm.cast
    (by
      have hr : attractingFixedPoint (isHyperbolic_inv_iff.2 hg) = repellingFixedPoint hg := by
        apply cayleyBoundary.injective
        have h1 := tendsto_discCoordinate_I_equivariant_atTop (isHyperbolic_inv_iff.2 hg)
          (c := fun t ↦ c (-t)) (hc_cont.comp continuous_neg) (fun t ↦ by
            have h := hc_eq (-t - 1); rw [show -t - 1 + 1 = -t by ring] at h
            rw [show -(t + 1) = -t - 1 by ring, h, inv_smul_smul])
        have h2 := (tendsto_discCoordinate_I_equivariant_atBot hg hc_cont hc_eq).comp
          tendsto_neg_atTop_atBot
        exact Subtype.ext (tendsto_nhds_unique h1 h2)
      rw [hr])
    (by rw [neg_neg])

private theorem backwardRayPath_mem_of_ne_zero {g : PSL(2, ℝ)} (hg : IsHyperbolic g) {c : ℝ → ℍ}
    (hc_cont : Continuous c) (hc_eq : ∀ t : ℝ, c (t + 1) = g • c t) (t₀ : ℝ)
    {u : unitInterval} (hu : u ≠ 0) :
    backwardRayPath hg hc_cont hc_eq t₀ u ∈ discCoordinate UpperHalfPlane.I '' (c '' Iic t₀) := by
  dsimp only [backwardRayPath]
  rw [Path.cast_coe, Path.symm_apply]
  have hne1 : unitInterval.symm u ≠ 1 := fun h ↦ hu (by
    have := congrArg unitInterval.symm h; simpa using this)
  obtain ⟨z, ⟨s, hs, rfl⟩, hzeq⟩ := forwardRayPath_mem_of_lt_one (isHyperbolic_inv_iff.2 hg)
    (c := fun t ↦ c (-t)) (hc_cont.comp continuous_neg) _ (-t₀) hne1
  exact ⟨c (-s), ⟨-s, by dsimp [Ici] at hs; exact neg_le.1 hs, rfl⟩, hzeq⟩

private theorem circle_coe_mem_sphere (z : Circle) : (z : ℂ) ∈ sphere (0 : ℂ) 1 :=
  mem_sphere_zero_iff_norm.2 (Circle.norm_coe z)

/-- **Opposite half-plane criterion via `CurveSeparates`**: if `c₀, c₁, c₂` are pairwise disjoint
continuous equivariant curves with `c₀` injective and pairwise disjoint fixed-point sets, and
`s₁ < s₂` on `c₀` admit both pairs of disjoint crossing paths `(α₁₁, α₂₂)` and `(α₁₂, α₂₁)` into
`c₁` and `c₂`, then `CurveSeparates (sphere 0 1) r₀ a₀ a₁ a₂`. -/
theorem curveSeparates_of_crossing_witness {g₀ g₁ g₂ : PSL(2, ℝ)}
    (hg₀ : IsHyperbolic g₀) (hg₁ : IsHyperbolic g₁) (hg₂ : IsHyperbolic g₂)
    (hfp01 : Disjoint ({repellingFixedPoint hg₀, attractingFixedPoint hg₀} : Set (OnePoint ℝ))
      {repellingFixedPoint hg₁, attractingFixedPoint hg₁})
    (hfp02 : Disjoint ({repellingFixedPoint hg₀, attractingFixedPoint hg₀} : Set (OnePoint ℝ))
      {repellingFixedPoint hg₂, attractingFixedPoint hg₂})
    (hfp12 : Disjoint ({repellingFixedPoint hg₁, attractingFixedPoint hg₁} : Set (OnePoint ℝ))
      {repellingFixedPoint hg₂, attractingFixedPoint hg₂})
    {c₀ c₁ c₂ : ℝ → ℍ}
    (hc₀_cont : Continuous c₀) (hc₀_eq : ∀ t : ℝ, c₀ (t + 1) = g₀ • c₀ t)
    (hc₀_inj : Function.Injective c₀)
    (hc₁_cont : Continuous c₁) (hc₁_eq : ∀ t : ℝ, c₁ (t + 1) = g₁ • c₁ t)
    (hc₂_cont : Continuous c₂) (hc₂_eq : ∀ t : ℝ, c₂ (t + 1) = g₂ • c₂ t)
    (hdisj01 : Disjoint (Set.range c₀) (Set.range c₁))
    (hdisj02 : Disjoint (Set.range c₀) (Set.range c₂))
    (hdisj12 : Disjoint (Set.range c₁) (Set.range c₂))
    {s₁ s₂ t₁ t₂ : ℝ} (hs : s₁ < s₂)
    (α₁₁ : Path (c₀ s₁) (c₁ t₁)) (α₂₂ : Path (c₀ s₂) (c₂ t₂))
    (h11_0 : Disjoint (Set.range α₁₁) (c₀ '' Ici s₂))
    (h11_2 : Disjoint (Set.range α₁₁) (Set.range c₂))
    (h22_0 : Disjoint (Set.range α₂₂) (c₀ '' Iic s₁))
    (h22_1 : Disjoint (Set.range α₂₂) (Set.range c₁))
    (h11_22 : Disjoint (Set.range α₁₁) (Set.range α₂₂))
    (α₁₂ : Path (c₀ s₁) (c₂ t₂)) (α₂₁ : Path (c₀ s₂) (c₁ t₁))
    (h12_0 : Disjoint (Set.range α₁₂) (c₀ '' Ici s₂))
    (h12_1 : Disjoint (Set.range α₁₂) (Set.range c₁))
    (h21_0 : Disjoint (Set.range α₂₁) (c₀ '' Iic s₁))
    (h21_2 : Disjoint (Set.range α₂₁) (Set.range c₂))
    (h12_21 : Disjoint (Set.range α₁₂) (Set.range α₂₁)) :
    TauCeti.CurveSeparates (sphere (0 : ℂ) 1)
      (cayleyBoundary (repellingFixedPoint hg₀) : ℂ)
      (cayleyBoundary (attractingFixedPoint hg₀) : ℂ)
      (cayleyBoundary (attractingFixedPoint hg₁) : ℂ)
      (cayleyBoundary (attractingFixedPoint hg₂) : ℂ) := by
  let r₀ : ℂ := (cayleyBoundary (repellingFixedPoint hg₀) : ℂ)
  let a₀ : ℂ := (cayleyBoundary (attractingFixedPoint hg₀) : ℂ)
  let a₁ : ℂ := (cayleyBoundary (attractingFixedPoint hg₁) : ℂ)
  let a₂ : ℂ := (cayleyBoundary (attractingFixedPoint hg₂) : ℂ)
  have hJC : TauCeti.IsJordanCurve (sphere (0 : ℂ) 1) := TauCeti.isJordanCurve_sphere 0 one_pos
  have hmem : r₀ ∈ sphere (0 : ℂ) 1 ∧ a₀ ∈ sphere (0 : ℂ) 1 ∧
      a₁ ∈ sphere (0 : ℂ) 1 ∧ a₂ ∈ sphere (0 : ℂ) 1 :=
    ⟨circle_coe_mem_sphere _, circle_coe_mem_sphere _,
      circle_coe_mem_sphere _, circle_coe_mem_sphere _⟩
  have hne_coe : ∀ {ξ₁ ξ₂ : OnePoint ℝ}, ξ₁ ≠ ξ₂ →
      (cayleyBoundary ξ₁ : ℂ) ≠ (cayleyBoundary ξ₂ : ℂ) :=
    fun h heq ↦ h (cayleyBoundary.injective (Subtype.ext heq))
  have hr₀a₀ : r₀ ≠ a₀ := hne_coe <| by
    rw [← hyperbolicAxis_smul_zero hg₀, ← hyperbolicAxis_smul_infty hg₀]
    intro h; exact OnePoint.coe_ne_infty 0 ((smul_left_cancel_iff (g := hyperbolicAxis hg₀)).1 h)
  have hr₀a₁ : r₀ ≠ a₁ := hne_coe fun h ↦
    Set.disjoint_left.1 hfp01 (mem_insert _ _) (h ▸ mem_insert_of_mem _ (mem_singleton _))
  have hr₀a₂ : r₀ ≠ a₂ := hne_coe fun h ↦
    Set.disjoint_left.1 hfp02 (mem_insert _ _) (h ▸ mem_insert_of_mem _ (mem_singleton _))
  have ha₀a₁ : a₀ ≠ a₁ := hne_coe fun h ↦
    Set.disjoint_left.1 hfp01 (mem_insert_of_mem _ (mem_singleton _))
      (h ▸ mem_insert_of_mem _ (mem_singleton _))
  have ha₀a₂ : a₀ ≠ a₂ := hne_coe fun h ↦
    Set.disjoint_left.1 hfp02 (mem_insert_of_mem _ (mem_singleton _))
      (h ▸ mem_insert_of_mem _ (mem_singleton _))
  have ha₁a₂ : a₁ ≠ a₂ := hne_coe fun h ↦
    Set.disjoint_left.1 hfp12 (mem_insert_of_mem _ (mem_singleton _))
      (h ▸ mem_insert_of_mem _ (mem_singleton _))
  have hc₀_split : Disjoint (c₀ '' Iic s₁) (c₀ '' Ici s₂) := by
    rw [Set.disjoint_left]
    rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, hvu⟩
    have := hc₀_inj hvu; dsimp [Iic, Ici] at hu hv; linarith
  have kill_sep : ∀ {gA gB : PSL(2, ℝ)} (hgA : IsHyperbolic gA) (hgB : IsHyperbolic gB)
      {cA cB : ℝ → ℍ} (hcA : Continuous cA) (hcA_eq : ∀ t, cA (t + 1) = gA • cA t)
      (hcB : Continuous cB) (hcB_eq : ∀ t, cB (t + 1) = gB • cB t)
      {tA tB : ℝ} (αA : Path (c₀ s₁) (cA tA)) (αB : Path (c₀ s₂) (cB tB)),
      Disjoint (Set.range c₀) (Set.range cA) →
      Disjoint (Set.range c₀) (Set.range cB) →
      Disjoint (Set.range cA) (Set.range cB) →
      Disjoint (Set.range αA) (c₀ '' Ici s₂) →
      Disjoint (Set.range αA) (Set.range cB) →
      Disjoint (Set.range αB) (c₀ '' Iic s₁) →
      Disjoint (Set.range αB) (Set.range cA) →
      Disjoint (Set.range αA) (Set.range αB) →
      (cayleyBoundary (repellingFixedPoint hg₀) : ℂ) ≠
        (cayleyBoundary (attractingFixedPoint hgB) : ℂ) →
      (cayleyBoundary (attractingFixedPoint hgA) : ℂ) ≠
        (cayleyBoundary (attractingFixedPoint hg₀) : ℂ) →
      (cayleyBoundary (attractingFixedPoint hgA) : ℂ) ≠
        (cayleyBoundary (attractingFixedPoint hgB) : ℂ) →
      ¬ TauCeti.CurveSeparates (sphere (0 : ℂ) 1)
          (cayleyBoundary (repellingFixedPoint hg₀) : ℂ)
          (cayleyBoundary (attractingFixedPoint hgA) : ℂ)
          (cayleyBoundary (attractingFixedPoint hg₀) : ℂ)
          (cayleyBoundary (attractingFixedPoint hgB) : ℂ) := by
    intro gA gB hgA hgB cA cB hcA hcA_eq hcB hcB_eq tA tB αA αB
      hd0A hd0B hdAB hA0 hAB hB0 hBA hαAB hne_rB hne_Aa0 hne_AB hsep
    let γ : Path r₀ (cayleyBoundary (attractingFixedPoint hgA) : ℂ) :=
      (backwardRayPath hg₀ hc₀_cont hc₀_eq s₁).trans
        ((αA.map (continuous_discCoordinate UpperHalfPlane.I)).trans
          (forwardRayPath hgA hcA hcA_eq tA))
    let δ : Path a₀ (cayleyBoundary (attractingFixedPoint hgB) : ℂ) :=
      (forwardRayPath hg₀ hc₀_cont hc₀_eq s₂).symm.trans
        ((αB.map (continuous_discCoordinate UpperHalfPlane.I)).trans
          (forwardRayPath hgB hcB hcB_eq tB))
    have hfill : TauCeti.filledHull (sphere (0 : ℂ) 1) = closedBall (0 : ℂ) 1 :=
      TauCeti.filledHull_sphere 0 zero_le_one
    have hmem_ball : ∀ z : ℍ, discCoordinate UpperHalfPlane.I z ∈ closedBall (0 : ℂ) 1 := fun z ↦
      mem_closedBall_zero_iff.2 (norm_discCoordinate_lt_one UpperHalfPlane.I z).le
    have hγ_mem : ∀ z ∈ Set.range γ, z = r₀ ∨ z = (cayleyBoundary (attractingFixedPoint hgA) : ℂ) ∨
        z ∈ discCoordinate UpperHalfPlane.I '' (c₀ '' Iic s₁ ∪ Set.range αA ∪ Set.range cA) := by
      rintro z ⟨u, rfl⟩
      rcases Path.trans_range (backwardRayPath hg₀ hc₀_cont hc₀_eq s₁) _ ▸ mem_range_self u with
        ⟨v, hv⟩ | h23
      · by_cases hv0 : v = 0
        · left; rw [← hv, hv0]; exact (backwardRayPath hg₀ hc₀_cont hc₀_eq s₁).source
        · right; right
          obtain ⟨w, hw, heq⟩ := backwardRayPath_mem_of_ne_zero hg₀ hc₀_cont hc₀_eq s₁ hv0
          exact ⟨w, Or.inl (Or.inl hw), heq.trans hv⟩
      · rcases Path.trans_range (αA.map (continuous_discCoordinate UpperHalfPlane.I)) _ ▸ h23 with
          ⟨v, hv⟩ | ⟨v, hv⟩
        · right; right; exact ⟨αA v, Or.inl (Or.inr (mem_range_self v)), hv⟩
        · by_cases hv1 : v = 1
          · right; left; rw [← hv, hv1]; exact (forwardRayPath hgA hcA hcA_eq tA).target
          · right; right
            obtain ⟨_, ⟨t, -, rfl⟩, heq⟩ := forwardRayPath_mem_of_lt_one hgA hcA hcA_eq tA hv1
            exact ⟨cA t, Or.inr (mem_range_self t), heq.trans hv⟩
    have hδ_mem : ∀ z ∈ Set.range δ, z = a₀ ∨ z = (cayleyBoundary (attractingFixedPoint hgB) : ℂ) ∨
        z ∈ discCoordinate UpperHalfPlane.I '' (c₀ '' Ici s₂ ∪ Set.range αB ∪ Set.range cB) := by
      rintro z ⟨u, rfl⟩
      rcases Path.trans_range (forwardRayPath hg₀ hc₀_cont hc₀_eq s₂).symm _ ▸ mem_range_self u with
        ⟨v, hv⟩ | h23
      · by_cases hv0 : v = 0
        · left; rw [← hv, hv0]; exact (forwardRayPath hg₀ hc₀_cont hc₀_eq s₂).symm.source
        · right; right
          have hne1 : unitInterval.symm v ≠ 1 := fun h ↦ hv0 (by
            have := congrArg unitInterval.symm h; simpa using this)
          obtain ⟨w, hw, heq⟩ := forwardRayPath_mem_of_lt_one hg₀ hc₀_cont hc₀_eq s₂ hne1
          exact ⟨w, Or.inl (Or.inl hw), heq.trans hv⟩
      · rcases Path.trans_range (αB.map (continuous_discCoordinate UpperHalfPlane.I)) _ ▸ h23 with
          ⟨v, hv⟩ | ⟨v, hv⟩
        · right; right; exact ⟨αB v, Or.inl (Or.inr (mem_range_self v)), hv⟩
        · by_cases hv1 : v = 1
          · right; left; rw [← hv, hv1]; exact (forwardRayPath hgB hcB hcB_eq tB).target
          · right; right
            obtain ⟨_, ⟨t, -, rfl⟩, heq⟩ := forwardRayPath_mem_of_lt_one hgB hcB hcB_eq tB hv1
            exact ⟨cB t, Or.inr (mem_range_self t), heq.trans hv⟩
    have hγ_sub : Set.range γ ⊆ TauCeti.filledHull (sphere (0 : ℂ) 1) := by
      rw [hfill]; intro z hz
      rcases hγ_mem z hz with rfl | rfl | ⟨w, -, rfl⟩
      · exact sphere_subset_closedBall hmem.1
      · exact sphere_subset_closedBall (circle_coe_mem_sphere _)
      · exact hmem_ball w
    have hδ_sub : Set.range δ ⊆ TauCeti.filledHull (sphere (0 : ℂ) 1) := by
      rw [hfill]; intro z hz
      rcases hδ_mem z hz with rfl | rfl | ⟨w, -, rfl⟩
      · exact sphere_subset_closedBall hmem.2.1
      · exact sphere_subset_closedBall (circle_coe_mem_sphere _)
      · exact hmem_ball w
    obtain ⟨z, hzγ, hzδ⟩ := hJC.range_inter_nonempty_of_curveSeparates_filledHull hsep hγ_sub hδ_sub
    have hnorm_lt : ∀ w : ℍ, ‖discCoordinate UpperHalfPlane.I w‖ ≠ 1 := fun w ↦
      (norm_discCoordinate_lt_one UpperHalfPlane.I w).ne
    rcases hγ_mem z hzγ with h1 | h1 | ⟨w₁, hw₁, h1⟩ <;>
      rcases hδ_mem z hzδ with h2 | h2 | ⟨w₂, hw₂, h2⟩
    · exact hr₀a₀ (h1.symm.trans h2)
    · exact hne_rB (h1.symm.trans h2)
    · exact hnorm_lt w₂ (by rw [h2, h1]; exact mem_sphere_zero_iff_norm.1 hmem.1)
    · exact hne_Aa0 (h1.symm.trans h2)
    · exact hne_AB (h1.symm.trans h2)
    · exact hnorm_lt w₂ (by rw [h2, h1]; exact mem_sphere_zero_iff_norm.1 (circle_coe_mem_sphere _))
    · exact hnorm_lt w₁ (by rw [h1, h2]; exact mem_sphere_zero_iff_norm.1 hmem.2.1)
    · exact hnorm_lt w₁ (by rw [h1, h2]; exact mem_sphere_zero_iff_norm.1 (circle_coe_mem_sphere _))
    · have hw : w₁ = w₂ := discCoordinate_injective UpperHalfPlane.I (h1.trans h2.symm)
      subst hw
      rcases hw₁ with (hA | hA) | hA <;> rcases hw₂ with (hB | hB) | hB
      · exact Set.disjoint_left.1 hc₀_split hA hB
      · exact Set.disjoint_left.1 hB0 hB hA
      · obtain ⟨t, -, rfl⟩ := hA; exact Set.disjoint_left.1 hd0B (mem_range_self t) hB
      · exact Set.disjoint_left.1 hA0 hA hB
      · exact Set.disjoint_left.1 hαAB hA hB
      · exact Set.disjoint_left.1 hAB hA hB
      · obtain ⟨t, -, rfl⟩ := hB; exact Set.disjoint_left.1 hd0A (mem_range_self t) hA
      · exact Set.disjoint_left.1 hBA hB hA
      · exact Set.disjoint_left.1 hdAB hA hB
  have htri := hJC.curveSeparates_trichotomy hmem.1 hmem.2.1 hmem.2.2.1 hmem.2.2.2
    hr₀a₀ hr₀a₁ hr₀a₂ ha₀a₁ ha₀a₂ ha₁a₂
  rcases htri with h | h | h
  · exact h
  · exact absurd h (kill_sep hg₁ hg₂ hc₁_cont hc₁_eq hc₂_cont hc₂_eq α₁₁ α₂₂
      hdisj01 hdisj02 hdisj12 h11_0 h11_2 h22_0 h22_1 h11_22 hr₀a₂ ha₀a₁.symm ha₁a₂)
  · exact absurd h (kill_sep hg₂ hg₁ hc₂_cont hc₂_eq hc₁_cont hc₁_eq α₁₂ α₂₁
      hdisj02 hdisj01 hdisj12.symm h12_0 h12_1 h21_0 h21_2 h12_21 hr₀a₁ ha₀a₂.symm ha₁a₂.symm)

/-- Four-point `CurveSeparates` on `sphere 0 1` by the ideal endpoints of `g₀` implies that the
other two ideal points lie on strictly opposite sides of `g₀`. -/
theorem mem_boundaryLeftHalfPlane_iff_not_of_curveSeparates {g₀ : PSL(2, ℝ)}
    {ξ₁ ξ₂ : OnePoint ℝ}
    (hsep : TauCeti.CurveSeparates (sphere (0 : ℂ) 1)
      (cayleyBoundary (g₀ • ((0 : ℝ) : OnePoint ℝ)) : ℂ)
      (cayleyBoundary (g₀ • (∞ : OnePoint ℝ)) : ℂ)
      (cayleyBoundary ξ₁ : ℂ) (cayleyBoundary ξ₂ : ℂ)) :
    ξ₁ ∈ boundaryLeftHalfPlane g₀ ↔ ξ₂ ∉ boundaryLeftHalfPlane g₀ := by
  let e : Circle ≃ₜ Circle := boundaryToCircle (pslOnePointHomeomorph g₀⁻¹)
  let η₁ := g₀⁻¹ • ξ₁
  let η₂ := g₀⁻¹ • ξ₂
  have hη₁_mem : ξ₁ ∈ boundaryLeftHalfPlane g₀ ↔ η₁ ∈ boundaryLeftHalfPlane 1 := by
    rw [← inv_mul_cancel g₀, ← smul_boundaryLeftHalfPlane g₀⁻¹ g₀,
      mem_smul_set_iff_inv_smul_mem, inv_inv, smul_inv_smul]
  have hη₂_mem : ξ₂ ∈ boundaryLeftHalfPlane g₀ ↔ η₂ ∈ boundaryLeftHalfPlane 1 := by
    rw [← inv_mul_cancel g₀, ← smul_boundaryLeftHalfPlane g₀⁻¹ g₀,
      mem_smul_set_iff_inv_smul_mem, inv_inv, smul_inv_smul]
  rw [hη₁_mem, hη₂_mem]
  have hhs : ∀ c : Circle,
      Circle.homeomorphSphere.symm ⟨(c : ℂ), circle_coe_mem_sphere c⟩ = c := fun c ↦ by
    apply Circle.homeomorphSphere.injective
    apply Subtype.ext
    simp [Circle.coe_homeomorphSphere_apply]
  have hsep1 : TauCeti.CurveSeparates (sphere (0 : ℂ) 1)
      (cayleyBoundary ((0 : ℝ) : OnePoint ℝ) : ℂ) (cayleyBoundary (∞ : OnePoint ℝ) : ℂ)
      (cayleyBoundary η₁ : ℂ) (cayleyBoundary η₂ : ℂ) := by
    let φ : (sphere (0 : ℂ) 1 : Set ℂ) ≃ₜ Circle := Circle.homeomorphSphere.symm.trans e
    have hcs1 := (TauCeti.curveSeparates_iff_circleSeparates φ
      (circle_coe_mem_sphere _) (circle_coe_mem_sphere _)
      (circle_coe_mem_sphere _) (circle_coe_mem_sphere _)).1 hsep
    have hev : ∀ ξ : OnePoint ℝ,
        φ ⟨(cayleyBoundary ξ : ℂ), circle_coe_mem_sphere _⟩ = cayleyBoundary (g₀⁻¹ • ξ) :=
      fun ξ ↦ by
        change e (Circle.homeomorphSphere.symm ⟨(cayleyBoundary ξ : ℂ), _⟩) = _
        rw [hhs]
        simp [e, boundaryToCircle_def]
    have hcs2 : Circle.Separates
        (cayleyBoundary ((0 : ℝ) : OnePoint ℝ)) (cayleyBoundary (∞ : OnePoint ℝ))
        (cayleyBoundary η₁) (cayleyBoundary η₂) := by
      simpa only [hev, inv_smul_smul] using hcs1
    exact (TauCeti.curveSeparates_iff_circleSeparates Circle.homeomorphSphere.symm
      (circle_coe_mem_sphere _) (circle_coe_mem_sphere _)
      (circle_coe_mem_sphere _) (circle_coe_mem_sphere _)).2 (by simpa only [hhs] using hcs2)
  have hη₁_ne0 : η₁ ≠ ((0 : ℝ) : OnePoint ℝ) := fun h ↦
    hsep1.notMem_pair_left (by rw [h]; exact mem_insert _ _)
  have hη₁_neinf : η₁ ≠ ∞ := fun h ↦
    hsep1.notMem_pair_left (by rw [h]; exact mem_insert_of_mem _ (mem_singleton _))
  have hη₂_ne0 : η₂ ≠ ((0 : ℝ) : OnePoint ℝ) := fun h ↦
    hsep1.notMem_pair_right (by rw [h]; exact mem_insert _ _)
  have hη₂_neinf : η₂ ≠ ∞ := fun h ↦
    hsep1.notMem_pair_right (by rw [h]; exact mem_insert_of_mem _ (mem_singleton _))
  obtain ⟨x₁, hx₁⟩ : ∃ x : ℝ, η₁ = (x : OnePoint ℝ) := by
    rcases h1 : η₁ with _ | x
    · exact absurd h1 hη₁_neinf
    · exact ⟨x, rfl⟩
  obtain ⟨x₂, hx₂⟩ : ∃ x : ℝ, η₂ = (x : OnePoint ℝ) := by
    rcases h2 : η₂ with _ | x
    · exact absurd h2 hη₂_neinf
    · exact ⟨x, rfl⟩
  rw [hx₁] at hsep1 hη₁_ne0 ⊢
  rw [hx₂] at hsep1 hη₂_ne0 ⊢
  have hx₁0 : x₁ ≠ 0 := fun h ↦ hη₁_ne0 (by rw [h])
  have hx₂0 : x₂ ≠ 0 := fun h ↦ hη₂_ne0 (by rw [h])
  have hblp : ∀ x : ℝ, ((x : OnePoint ℝ) ∈ boundaryLeftHalfPlane 1) ↔ x < 0 := fun x ↦ by
    rw [coe_mem_boundaryLeftHalfPlane_iff]; simp
  rw [hblp, hblp, not_lt]
  have him_cay : ∀ x : ℝ, (cayleyBoundary (x : OnePoint ℝ) : ℂ).im = -2 * x / (x ^ 2 + 1) := by
    intro x
    rw [cayleyBoundary_coe, TauCeti.coe_boundaryCayley, Complex.div_im]
    simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.normSq_apply, sub_zero, zero_sub, add_zero, zero_add]
    ring
  have h0_eq : (cayleyBoundary ((0 : ℝ) : OnePoint ℝ) : ℂ) = -1 := by
    rw [cayleyBoundary_coe, TauCeti.coe_boundaryCayley]; simp
  have hinf_eq : (cayleyBoundary (∞ : OnePoint ℝ) : ℂ) = 1 := by
    rw [cayleyBoundary_infty, Circle.coe_one]
  rw [h0_eq, hinf_eq] at hsep1
  have hno_same : ∀ {u v : ℂ}, u ∈ sphere (0 : ℂ) 1 → v ∈ sphere (0 : ℂ) 1 →
      ((0 < u.im ∧ 0 < v.im) ∨ (u.im < 0 ∧ v.im < 0)) →
      ¬ TauCeti.CurveSeparates (sphere (0 : ℂ) 1) (-1) 1 u v := by
    intro u v hu hv hsign hs
    have hJC : TauCeti.IsJordanCurve (sphere (0 : ℂ) 1) := TauCeti.isJordanCurve_sphere 0 one_pos
    have him_ne : ∀ z : ℂ, z.im ≠ 0 → z ∉ ({-1, 1} : Set ℂ) := by
      intro z hz hmem; rcases hmem with rfl | rfl <;> simp at hz
    have hjoined : JoinedIn (sphere (0 : ℂ) 1 \ {-1, 1}) u v := by
      refine ⟨{ toFun := fun t ↦ Complex.exp
                  ((((1 - (t : ℝ)) * Complex.arg u + (t : ℝ) * Complex.arg v : ℝ) : ℂ) * Complex.I)
                source' := by
                  have h1 := Complex.norm_mul_exp_arg_mul_I u
                  rw [mem_sphere_zero_iff_norm.1 hu, Complex.ofReal_one, one_mul] at h1
                  simpa using h1
                target' := by
                  have h1 := Complex.norm_mul_exp_arg_mul_I v
                  rw [mem_sphere_zero_iff_norm.1 hv, Complex.ofReal_one, one_mul] at h1
                  simpa using h1
                continuous_toFun := by fun_prop }, fun t ↦ ?_⟩
      refine ⟨mem_sphere_zero_iff_norm.2 (Complex.norm_exp_ofReal_mul_I _), him_ne _ ?_⟩
      dsimp only [Path.coe_mk_mk]
      rw [Complex.exp_ofReal_mul_I_im]
      rcases hsign with ⟨hu', hv'⟩ | ⟨hu', hv'⟩
      · have harg_u : 0 < Complex.arg u ∧ Complex.arg u < π :=
          ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.2 hu'.le) fun h ↦ by
              linarith [(Complex.arg_eq_zero_iff.1 h.symm).2],
            lt_of_le_of_ne (Complex.arg_le_pi u) fun h ↦ by
              linarith [(Complex.arg_eq_pi_iff.1 h).2]⟩
        have harg_v : 0 < Complex.arg v ∧ Complex.arg v < π :=
          ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.2 hv'.le) fun h ↦ by
              linarith [(Complex.arg_eq_zero_iff.1 h.symm).2],
            lt_of_le_of_ne (Complex.arg_le_pi v) fun h ↦ by
              linarith [(Complex.arg_eq_pi_iff.1 h).2]⟩
        have hlo : 0 < (1 - (t : ℝ)) * Complex.arg u + (t : ℝ) * Complex.arg v := by
          nlinarith [t.property.1, t.property.2, min_le_left u.arg v.arg, min_le_right u.arg v.arg,
            lt_min harg_u.1 harg_v.1]
        have hhi : (1 - (t : ℝ)) * Complex.arg u + (t : ℝ) * Complex.arg v < π := by
          nlinarith [t.property.1, t.property.2, le_max_left u.arg v.arg, le_max_right u.arg v.arg,
            max_lt harg_u.2 harg_v.2]
        exact (Real.sin_pos_of_pos_of_lt_pi hlo hhi).ne'
      · have harg_u : -π < Complex.arg u ∧ Complex.arg u < 0 :=
          ⟨Complex.neg_pi_lt_arg u, Complex.arg_neg_iff.2 hu'⟩
        have harg_v : -π < Complex.arg v ∧ Complex.arg v < 0 :=
          ⟨Complex.neg_pi_lt_arg v, Complex.arg_neg_iff.2 hv'⟩
        have hlo : 0 < -((1 - (t : ℝ)) * Complex.arg u + (t : ℝ) * Complex.arg v) := by
          nlinarith [t.property.1, t.property.2, le_max_left u.arg v.arg, le_max_right u.arg v.arg,
            max_lt harg_u.2 harg_v.2]
        have hhi : -((1 - (t : ℝ)) * Complex.arg u + (t : ℝ) * Complex.arg v) < π := by
          nlinarith [t.property.1, t.property.2, min_le_left u.arg v.arg, min_le_right u.arg v.arg,
            lt_min harg_u.1 harg_v.1]
        have hsin := Real.sin_pos_of_pos_of_lt_pi hlo hhi
        rw [Real.sin_neg] at hsin; linarith
    have hsep_iff := (hJC.curveSeparates_iff_not_joinedIn (by simp) (by simp) hu hv).1 hs
    exact hsep_iff.2.2.2 hjoined
  constructor
  · intro hx1; by_contra hx2; push Not at hx2
    exact hno_same (circle_coe_mem_sphere _) (circle_coe_mem_sphere _)
      (Or.inl ⟨by rw [him_cay]; exact div_pos (by linarith) (by positivity),
               by rw [him_cay]; exact div_pos (by linarith) (by positivity)⟩) hsep1
  · intro hx2; have hx2' : 0 < x₂ := lt_of_le_of_ne hx2 hx₂0.symm
    by_contra hx1; push Not at hx1
    have hx1' : 0 < x₁ := lt_of_le_of_ne hx1 hx₁0.symm
    exact hno_same (circle_coe_mem_sphere _) (circle_coe_mem_sphere _)
      (Or.inr ⟨by rw [him_cay]; exact div_neg_of_neg_of_pos (by linarith) (by positivity),
               by rw [him_cay]; exact div_neg_of_neg_of_pos (by linarith) (by positivity)⟩) hsep1

private theorem disjoint_range_of_orbit_footprints {g : ℕ} (hg : 2 ≤ g)
    {A B : Set (closedBall (0 : ℂ) 1)} (hAB : Disjoint A B)
    (hnonv : ∀ x ∈ A, ∀ k : Fin (4 * g), x ≠ polygonArc (4 * g) k 0)
    (hpair : ∀ x ∈ A, diskBoundaryPair g x ∈ A)
    {α β : Type*} {f : α → ℍ} {h : β → ℍ}
    (hf : ∀ w ∈ Set.range f, ∃ (γ : hyperbolicSurfaceGroup hg) (x : closedBall (0 : ℂ) 1),
      x ∈ A ∧ w = (γ : PSL(2, ℝ)) • diskToH hg x)
    (hh : ∀ w ∈ Set.range h, ∃ (γ : hyperbolicSurfaceGroup hg) (y : closedBall (0 : ℂ) 1),
      y ∈ B ∧ w = (γ : PSL(2, ℝ)) • diskToH hg y) :
    Disjoint (Set.range f) (Set.range h) := by
  rw [Set.disjoint_left]
  intro w hw₁ hw₂
  obtain ⟨γ₁, x, hx, h1⟩ := hf w hw₁
  obtain ⟨γ₂, y, hy, h2⟩ := hh w hw₂
  exact disjoint_orbit_of_disjoint_paired_subsets hg hAB hnonv hpair hx hy (h1.symm.trans h2)

/-- **Unified opposite-side theorem for `blockNeck`**: if two continuous equivariant curves
`c₁, c₂` have footprints `F₁` strictly in `{affineChordSep L > 0}` (with boundary point
`q₁ = diskBoundaryPt (4g) u₁ ∈ F₁` outside all corner triangles) and `F₂` strictly in
`{affineChordSep L < 0}` (with boundary point `q₂ = diskBoundaryPt (4g) u₂ ∈ F₂`), then
`hyperbolicAxis (blockNeck a b)` separates the attracting fixed points of `γ₁` and `γ₂`. -/
theorem blockSpan_separates_block_and_outside {g : ℕ} (hg : 2 ≤ g)
    {a b : ℕ} (hab : a < b) (hb : b ≤ g) (hneck_ne : blockNeck hg a b hb ≠ 1)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    {γ₁ γ₂ : hyperbolicSurfaceGroup hg} (hγ₁ : γ₁ ≠ 1) (hγ₂ : γ₂ ≠ 1)
    (hnc01 : ¬ Commute (blockNeck hg a b hb) γ₁)
    (hnc02 : ¬ Commute (blockNeck hg a b hb) γ₂)
    (hnc12 : ¬ Commute γ₁ γ₂)
    {c₁ c₂ : ℝ → ℍ} (hc₁_cont : Continuous c₁)
    (hc₁_eq : ∀ t : ℝ, c₁ (t + 1) = (γ₁ : PSL(2, ℝ)) • c₁ t)
    (hc₂_cont : Continuous c₂)
    (hc₂_eq : ∀ t : ℝ, c₂ (t + 1) = (γ₂ : PSL(2, ℝ)) • c₂ t)
    {F₁ F₂ : Set (closedBall (0 : ℂ) 1)}
    (hF₁_nv : ∀ p ∈ F₁, ∀ k : Fin (4 * g), p ≠ polygonArc (4 * g) k 0)
    (hF₁_pair : ∀ p ∈ F₁, diskBoundaryPair g p ∈ F₁)
    (hF₂_nv : ∀ p ∈ F₂, ∀ k : Fin (4 * g), p ≠ polygonArc (4 * g) k 0)
    (hF₂_pair : ∀ p ∈ F₂, diskBoundaryPair g p ∈ F₂)
    (hc₁_orb : ∀ w ∈ Set.range c₁, ∃ (δ : hyperbolicSurfaceGroup hg) (x : closedBall (0 : ℂ) 1),
      x ∈ F₁ ∧ w = (δ : PSL(2, ℝ)) • diskToH hg x)
    (hc₂_orb : ∀ w ∈ Set.range c₂, ∃ (δ : hyperbolicSurfaceGroup hg) (x : closedBall (0 : ℂ) 1),
      x ∈ F₂ ∧ w = (δ : PSL(2, ℝ)) • diskToH hg x)
    (hF₁_pos : ∀ p ∈ F₁,
      0 < affineChordSep (2 * π * (4 * (a : ℝ) + ε) / (4 * g : ℕ))
        (2 * π * (4 * (b : ℝ) - ε) / (4 * g : ℕ)) (p : ℂ))
    (hF₂_neg : ∀ p ∈ F₂,
      affineChordSep (2 * π * (4 * (a : ℝ) + ε) / (4 * g : ℕ))
        (2 * π * (4 * (b : ℝ) - ε) / (4 * g : ℕ)) (p : ℂ) < 0)
    (hF₁_disj : Disjoint (blockFootprint g a b ε) F₁)
    (hF₂_disj : Disjoint (blockFootprint g a b ε) F₂)
    {t₁ t₂ u₁ u₂ : ℝ} (hu₁_pos : 4 * (a : ℝ) + ε < u₁) (hu₁_lt : u₁ < 4 * (b : ℝ) - ε)
    (hu₁_corn : ∀ v : ℕ, 4 * a < v → v < 4 * b → u₁ < (v : ℝ) - ε ∨ (v : ℝ) + ε < u₁)
    (hq₁_mem : diskBoundaryPt (4 * g) u₁ ∈ F₁)
    (hc₁_t₁ : c₁ t₁ = diskToH hg (diskBoundaryPt (4 * g) u₁))
    (hu₂0 : 0 ≤ u₂) (hu₂N : u₂ < (4 * g : ℕ))
    (hu₂_out : u₂ < 4 * (a : ℝ) + ε ∨ 4 * (b : ℝ) - ε < u₂)
    (hq₂_mem : diskBoundaryPt (4 * g) u₂ ∈ F₂)
    (hc₂_t₂ : c₂ t₂ = diskToH hg (diskBoundaryPt (4 * g) u₂)) :
    attractingFixedPoint (isHyperbolic_of_ne_one_hyperbolicSurfaceGroup hg hγ₁) ∈
      boundaryLeftHalfPlane
        (hyperbolicAxis (isHyperbolic_of_ne_one_hyperbolicSurfaceGroup hg hneck_ne)) ↔
    attractingFixedPoint (isHyperbolic_of_ne_one_hyperbolicSurfaceGroup hg hγ₂) ∉
      boundaryLeftHalfPlane
        (hyperbolicAxis (isHyperbolic_of_ne_one_hyperbolicSurfaceGroup hg hneck_ne)) := by
  let hg₀ := isHyperbolic_of_ne_one_hyperbolicSurfaceGroup hg hneck_ne
  let hg₁ := isHyperbolic_of_ne_one_hyperbolicSurfaceGroup hg hγ₁
  let hg₂ := isHyperbolic_of_ne_one_hyperbolicSurfaceGroup hg hγ₂
  let c₀ := sepSpanCurve hg a b hab hb ε hε0 hε1
  have hc₀_cont := continuous_sepSpanCurve hg a b hab hb hε0 hε1
  have hc₀_eq := sepSpanCurve_add_one hg a b hab hb hε0 hε1
  have hc₀_orb := sepSpanCurve_orb hg a b hab hb hε0 hε1
  have hF0_nv := blockFootprint_nonVertex hg hab hb hε0 hε1
  have hF0_pair := blockFootprint_pair_mem hg hab hb hε0 hε1
  have hF12 : Disjoint F₁ F₂ := Set.disjoint_left.2 fun p h1 h2 ↦
    not_lt.2 (hF₂_neg p h2).le (hF₁_pos p h1)
  have hdisj01 := disjoint_range_of_orbit_footprints hg hF₁_disj hF0_nv hF0_pair hc₀_orb hc₁_orb
  have hdisj02 := disjoint_range_of_orbit_footprints hg hF₂_disj hF0_nv hF0_pair hc₀_orb hc₂_orb
  have hdisj12 := disjoint_range_of_orbit_footprints hg hF12 hF₁_nv hF₁_pair hc₁_orb hc₂_orb
  let p₁ : closedBall (0 : ℂ) 1 :=
    diskChord (4 * g) (4 * (a : ℝ) + ε) (4 * (b : ℝ) - ε) ⟨1 / 3, by norm_num, by norm_num⟩
  let p₂ : closedBall (0 : ℂ) 1 :=
    diskChord (4 * g) (4 * (a : ℝ) + ε) (4 * (b : ℝ) - ε) ⟨2 / 3, by norm_num, by norm_num⟩
  let q₁ : closedBall (0 : ℂ) 1 := diskBoundaryPt (4 * g) u₁
  let q₂ : closedBall (0 : ℂ) 1 := diskBoundaryPt (4 * g) u₂
  have hc₀_16 : c₀ (1 / 6) = diskToH hg p₁ := sepSpanCurve_sixth hg a b hab hb hε0 hε1
  have hc₀_13 : c₀ (1 / 3) = diskToH hg p₂ := sepSpanCurve_third hg a b hab hb hε0 hε1
  let α₁₁ : Path (c₀ (1 / 6)) (c₁ t₁) := (diskSegmentPath hg p₁ q₁).cast hc₀_16 hc₁_t₁
  let α₂₂ : Path (c₀ (1 / 3)) (c₂ t₂) := (diskSegmentPath hg p₂ q₂).cast hc₀_13 hc₂_t₂
  let α₁₂ : Path (c₀ (1 / 6)) (c₂ t₂) := (diskSegmentPath hg p₁ q₂).cast hc₀_16 hc₂_t₂
  let α₂₁ : Path (c₀ (1 / 3)) (c₁ t₁) := (diskSegmentPath hg p₂ q₁).cast hc₀_13 hc₁_t₁
  let θa : ℝ := 2 * π * (4 * (a : ℝ) + ε) / (4 * g : ℕ)
  let θb : ℝ := 2 * π * (4 * (b : ℝ) - ε) / (4 * g : ℕ)
  have hp₁L : affineChordSep θa θb (p₁ : ℂ) = 0 := affineChordSep_diskChord_eq_zero _ _ _ _
  have hp₂L : affineChordSep θa θb (p₂ : ℂ) = 0 := affineChordSep_diskChord_eq_zero _ _ _ _
  have hq₁L : 0 < affineChordSep θa θb (q₁ : ℂ) := hF₁_pos q₁ hq₁_mem
  have hq₂L : affineChordSep θa θb (q₂ : ℂ) < 0 := hF₂_neg q₂ hq₂_mem
  have h4a_b : 4 * (a : ℝ) + 4 ≤ 4 * (b : ℝ) := by exact_mod_cast (show 4 * a + 4 ≤ 4 * b by omega)
  have h4bN : 4 * (b : ℝ) ≤ (4 * g : ℕ) := by exact_mod_cast (show 4 * b ≤ 4 * g by omega)
  have hcorn_p : ∀ (p : closedBall (0 : ℂ) 1),
      p ∈ Set.range (diskChord (4 * g) (4 * (a : ℝ) + ε) (4 * (b : ℝ) - ε)) →
      ∀ v : ℕ, 4 * a < v → v < 4 * b →
        affineChordSep (2 * π * ((v : ℝ) - ε) / (4 * g : ℕ))
          (2 * π * ((v : ℝ) + ε) / (4 * g : ℕ)) (p : ℂ) < 0 := by
    rintro _ ⟨w, rfl⟩ v hv1 hv2
    rw [diskChord_val, affineChordSep_convex]
    have hv_l : 4 * (a : ℝ) + 1 ≤ (v : ℝ) := by exact_mod_cast hv1
    have hv_r : (v : ℝ) + 1 ≤ 4 * (b : ℝ) := by exact_mod_cast hv2
    have h4a0 : (0 : ℝ) ≤ 4 * (a : ℝ) := by positivity
    have hneg1 := affineChordSep_diskBoundaryPt_neg (N := 4 * g)
      (x₁ := (v : ℝ) - ε) (y₁ := (v : ℝ) + ε) (x := 4 * (a : ℝ) + ε)
      (by omega) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (Or.inr (by linarith))
    have hneg2 := affineChordSep_diskBoundaryPt_neg (N := 4 * g)
      (x₁ := (v : ℝ) - ε) (y₁ := (v : ℝ) + ε) (x := 4 * (b : ℝ) - ε)
      (by omega) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (Or.inl (by linarith))
    by_cases hw0 : (w : ℝ) = 0
    · rw [hw0]; linarith
    · nlinarith [sub_nonneg.2 w.property.2, lt_of_le_of_ne w.property.1 (Ne.symm hw0)]
  have hcorn_q₁ : ∀ v : ℕ, 4 * a < v → v < 4 * b →
      affineChordSep (2 * π * ((v : ℝ) - ε) / (4 * g : ℕ))
        (2 * π * ((v : ℝ) + ε) / (4 * g : ℕ)) (q₁ : ℂ) < 0 := fun v hv1 hv2 ↦ by
    have hv_l : 4 * (a : ℝ) + 1 ≤ (v : ℝ) := by exact_mod_cast hv1
    have hv_r : (v : ℝ) + 1 ≤ 4 * (b : ℝ) := by exact_mod_cast hv2
    have h4a0 : (0 : ℝ) ≤ 4 * (a : ℝ) := by positivity
    exact affineChordSep_diskBoundaryPt_neg (N := 4 * g) (by omega)
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      ((hu₁_corn v hv1 hv2).elim Or.inr Or.inl)
  have hcorn_q₂ : ∀ v : ℕ, 4 * a < v → v < 4 * b →
      affineChordSep (2 * π * ((v : ℝ) - ε) / (4 * g : ℕ))
        (2 * π * ((v : ℝ) + ε) / (4 * g : ℕ)) (q₂ : ℂ) < 0 := fun v hv1 hv2 ↦ by
    have hv_l : 4 * (a : ℝ) + 1 ≤ (v : ℝ) := by exact_mod_cast hv1
    have hv_r : (v : ℝ) + 1 ≤ 4 * (b : ℝ) := by exact_mod_cast hv2
    have h4a0 : (0 : ℝ) ≤ 4 * (a : ℝ) := by positivity
    exact affineChordSep_diskBoundaryPt_neg (N := 4 * g) (by omega)
      (by linarith) (by linarith) (by linarith) hu₂0 hu₂N
      (hu₂_out.elim (fun h ↦ Or.inr (by linarith)) (fun h ↦ Or.inl (by linarith)))
  have hseg_not_F0 : ∀ (p q : closedBall (0 : ℂ) 1),
      p ∈ Set.range (diskChord (4 * g) (4 * (a : ℝ) + ε) (4 * (b : ℝ) - ε)) →
      affineChordSep θa θb (q : ℂ) ≠ 0 →
      (∀ v : ℕ, 4 * a < v → v < 4 * b →
        affineChordSep (2 * π * ((v : ℝ) - ε) / (4 * g : ℕ))
          (2 * π * ((v : ℝ) + ε) / (4 * g : ℕ)) (q : ℂ) < 0) →
      ∀ u : unitInterval, 0 < (u : ℝ) → diskSegment p q u ∉ blockFootprint g a b ε := by
    intro p q hp hqL hqC u hu hmem
    rw [mem_blockFootprint_iff_chord] at hmem
    rcases hmem with ⟨w, hw⟩ | ⟨v, hv1, hv2, ⟨w, hw⟩⟩
    · have h0 := affineChordSep_diskChord_eq_zero (4 * g) (4 * (a : ℝ) + ε) (4 * (b : ℝ) - ε) w
      rw [hw, diskSegment_val, affineChordSep_convex] at h0
      obtain ⟨wp, rfl⟩ := hp
      rw [affineChordSep_diskChord_eq_zero, mul_zero, zero_add] at h0
      exact hqL ((mul_eq_zero.1 h0).resolve_left hu.ne')
    · have h0 := affineChordSep_diskChord_eq_zero (4 * g) ((v : ℝ) - ε) ((v : ℝ) + ε) w
      rw [hw, diskSegment_val, affineChordSep_convex] at h0
      have hp_neg := hcorn_p p hp v hv1 hv2
      have hq_neg := hqC v hv1 hv2
      nlinarith [u.property.1, u.property.2]
  have hseg_disj_c₀ : ∀ (p q : closedBall (0 : ℂ) 1) {s_bad : ℝ} {S : Set ℝ}
      (hp : p ∈ Set.range (diskChord (4 * g) (4 * (a : ℝ) + ε) (4 * (b : ℝ) - ε)))
      (hqL : affineChordSep θa θb (q : ℂ) ≠ 0)
      (hqC : ∀ v : ℕ, 4 * a < v → v < 4 * b →
        affineChordSep (2 * π * ((v : ℝ) - ε) / (4 * g : ℕ))
          (2 * π * ((v : ℝ) + ε) / (4 * g : ℕ)) (q : ℂ) < 0)
      (hs_eq : c₀ s_bad = diskToH hg p) (hs_not : s_bad ∉ S)
      {x y : ℍ} (hx : x = diskToH hg p) (hy : y = diskToH hg q),
      Disjoint (Set.range ((diskSegmentPath hg p q).cast hx hy)) (c₀ '' S) := by
    intro p q s_bad S hp hqL hqC hs_eq hs_not x y hx hy
    rw [Set.disjoint_left]
    rintro w ⟨u, rfl⟩ ⟨t, htS, ht_eq⟩
    rw [Path.cast_coe, diskSegmentPath_apply] at ht_eq
    by_cases hu0 : (u : ℝ) = 0
    · have h0 : diskSegment p q u = p := by
        rw [show u = ⟨0, le_rfl, zero_le_one⟩ from Subtype.ext hu0, diskSegment_zero]
      rw [h0, ← hs_eq] at ht_eq
      exact hs_not (sepSpanCurve_injective hg a b hab hb hneck_ne hε0 hε1 ht_eq ▸ htS)
    · have hu_pos : 0 < (u : ℝ) := lt_of_le_of_ne u.property.1 (Ne.symm hu0)
      obtain ⟨δ, z, hzF, hzw⟩ := hc₀_orb (c₀ t) (mem_range_self t)
      have hsub : Disjoint (blockFootprint g a b ε) {diskSegment p q u} :=
        Set.disjoint_singleton_right.2 (hseg_not_F0 p q hp hqL hqC u hu_pos)
      exact disjoint_orbit_of_disjoint_paired_subsets hg hsub hF0_nv hF0_pair
        (γ₁ := δ) (γ₂ := 1) hzF (mem_singleton _)
        (by rw [OneMemClass.coe_one, one_smul, ← ht_eq, ← hzw])
  have hseg_disj_other : ∀ (p q : closedBall (0 : ℂ) 1) {F : Set (closedBall (0 : ℂ) 1)}
      {c : ℝ → ℍ}
      (hF_nv : ∀ z ∈ F, ∀ k : Fin (4 * g), z ≠ polygonArc (4 * g) k 0)
      (hF_pair : ∀ z ∈ F, diskBoundaryPair g z ∈ F)
      (hc_orb : ∀ w ∈ Set.range c, ∃ (δ : hyperbolicSurfaceGroup hg) (z : closedBall (0 : ℂ) 1),
        z ∈ F ∧ w = (δ : PSL(2, ℝ)) • diskToH hg z)
      (hdisj_seg : Disjoint F (Set.range (diskSegment p q)))
      {x y : ℍ} (hx : x = diskToH hg p) (hy : y = diskToH hg q),
      Disjoint (Set.range ((diskSegmentPath hg p q).cast hx hy)) (Set.range c) := by
    intro p q F c hF_nv hF_pair hc_orb hdisj_seg x y hx hy
    refine (disjoint_range_of_orbit_footprints hg hdisj_seg hF_nv hF_pair hc_orb ?_).symm
    rintro _ ⟨u, rfl⟩
    refine ⟨1, diskSegment p q u, mem_range_self u, ?_⟩
    rw [OneMemClass.coe_one, one_smul, Path.cast_coe, diskSegmentPath_apply]
  have hp₁_ne_p₂ : p₁ ≠ p₂ := fun h ↦ by
    have := diskChord_injective (fun heq ↦ by
      have := diskBoundaryPt_injective_on (by omega) (by positivity) (by linarith)
        (by linarith) (by linarith) heq
      linarith) h
    have hv := congrArg Subtype.val this; norm_num at hv
  have hseg_pair_disj : ∀ (pA pB : closedBall (0 : ℂ) 1) (hpA : affineChordSep θa θb (pA : ℂ) = 0)
      (hpB : affineChordSep θa θb (pB : ℂ) = 0) (hpAB : pA ≠ pB)
      {xA xB y₁ y₂ : ℍ} (hxA : xA = diskToH hg pA) (hy₁ : y₁ = diskToH hg q₁)
      (hxB : xB = diskToH hg pB) (hy₂ : y₂ = diskToH hg q₂),
      Disjoint (Set.range ((diskSegmentPath hg pA q₁).cast hxA hy₁))
        (Set.range ((diskSegmentPath hg pB q₂).cast hxB hy₂)) := by
    intro pA pB hpA hpB hpAB xA xB y₁ y₂ hxA hy₁ hxB hy₂
    rw [Set.disjoint_left]
    rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
    rw [Path.cast_coe, diskSegmentPath_apply, Path.cast_coe, diskSegmentPath_apply] at hv
    have heq := diskToH_injective hg hv.symm
    have hs := congrArg (fun z : closedBall (0 : ℂ) 1 ↦ affineChordSep θa θb (z : ℂ)) heq
    rw [diskSegment_val, diskSegment_val, affineChordSep_convex, affineChordSep_convex,
      hpA, hpB, mul_zero, mul_zero, zero_add, zero_add] at hs
    have hu0 : (u : ℝ) = 0 := by nlinarith [u.property.1, v.property.1, hq₁L, hq₂L]
    have hv0 : (v : ℝ) = 0 := by nlinarith [u.property.1, v.property.1, hq₁L, hq₂L]
    rw [show u = ⟨0, le_rfl, zero_le_one⟩ from Subtype.ext hu0,
      show v = ⟨0, le_rfl, zero_le_one⟩ from Subtype.ext hv0,
      diskSegment_zero, diskSegment_zero] at heq
    exact hpAB heq
  have hdisj_F2_seg : ∀ (p : closedBall (0 : ℂ) 1), affineChordSep θa θb (p : ℂ) = 0 →
      Disjoint F₂ (Set.range (diskSegment p q₁)) := fun p hp ↦ Set.disjoint_left.2 <| by
    rintro _ hF ⟨u, rfl⟩
    have hneg := hF₂_neg _ hF
    rw [diskSegment_val, affineChordSep_convex, hp, mul_zero, zero_add] at hneg
    nlinarith [u.property.1, hq₁L]
  have hdisj_F1_seg : ∀ (p : closedBall (0 : ℂ) 1), affineChordSep θa θb (p : ℂ) = 0 →
      Disjoint F₁ (Set.range (diskSegment p q₂)) := fun p hp ↦ Set.disjoint_left.2 <| by
    rintro _ hF ⟨u, rfl⟩
    have hpos := hF₁_pos _ hF
    rw [diskSegment_val, affineChordSep_convex, hp, mul_zero, zero_add] at hpos
    nlinarith [u.property.1, hq₂L]
  have hsep := curveSeparates_of_crossing_witness hg₀ hg₁ hg₂
    (disjoint_fixedPoints_of_not_commute_surfaceGroup hg hneck_ne hγ₁ hnc01)
    (disjoint_fixedPoints_of_not_commute_surfaceGroup hg hneck_ne hγ₂ hnc02)
    (disjoint_fixedPoints_of_not_commute_surfaceGroup hg hγ₁ hγ₂ hnc12)
    hc₀_cont hc₀_eq (sepSpanCurve_injective hg a b hab hb hneck_ne hε0 hε1)
    hc₁_cont hc₁_eq hc₂_cont hc₂_eq hdisj01 hdisj02 hdisj12
    (show (1 / 6 : ℝ) < 1 / 3 by norm_num) α₁₁ α₂₂
    (hseg_disj_c₀ p₁ q₁ (mem_range_self _) hq₁L.ne' hcorn_q₁ hc₀_16 (by dsimp [Ici]; norm_num)
      hc₀_16 hc₁_t₁)
    (hseg_disj_other p₁ q₁ hF₂_nv hF₂_pair hc₂_orb (hdisj_F2_seg p₁ hp₁L) hc₀_16 hc₁_t₁)
    (hseg_disj_c₀ p₂ q₂ (mem_range_self _) hq₂L.ne hcorn_q₂ hc₀_13 (by dsimp [Iic]; norm_num)
      hc₀_13 hc₂_t₂)
    (hseg_disj_other p₂ q₂ hF₁_nv hF₁_pair hc₁_orb (hdisj_F1_seg p₂ hp₂L) hc₀_13 hc₂_t₂)
    (hseg_pair_disj p₁ p₂ hp₁L hp₂L hp₁_ne_p₂ hc₀_16 hc₁_t₁ hc₀_13 hc₂_t₂)
    α₁₂ α₂₁
    (hseg_disj_c₀ p₁ q₂ (mem_range_self _) hq₂L.ne hcorn_q₂ hc₀_16 (by dsimp [Ici]; norm_num)
      hc₀_16 hc₂_t₂)
    (hseg_disj_other p₁ q₂ hF₁_nv hF₁_pair hc₁_orb (hdisj_F1_seg p₁ hp₁L) hc₀_16 hc₂_t₂)
    (hseg_disj_c₀ p₂ q₁ (mem_range_self _) hq₁L.ne' hcorn_q₁ hc₀_13 (by dsimp [Iic]; norm_num)
      hc₀_13 hc₁_t₁)
    (hseg_disj_other p₂ q₁ hF₂_nv hF₂_pair hc₂_orb (hdisj_F2_seg p₂ hp₂L) hc₀_13 hc₁_t₁)
    (hseg_pair_disj p₂ p₁ hp₂L hp₁L hp₁_ne_p₂.symm hc₀_13 hc₁_t₁ hc₀_16 hc₂_t₂).symm
  rw [← hyperbolicAxis_smul_zero hg₀, ← hyperbolicAxis_smul_infty hg₀] at hsep
  exact mem_boundaryLeftHalfPlane_iff_not_of_curveSeparates hsep

end TauCeti.UpperHalfPlane
