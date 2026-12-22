module

public import PaperLib.Geometry.Hyperbolic.FermiShearLipschitz
public import PaperLib.LowDimTopology.MappingClassGroup.EarthquakeCocycle
import PaperLib.Topology.SurfaceMappingClass.HyperbolicAxis
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Complex.Fuchsian.ProperAction
import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.Between

/-!
# Collar-Smoothed Earthquake Homeomorphism and Twisted Fuchsian Representations

This module constructs the collar-smoothed earthquake map on `ℍ` associated with a simple closed
geodesic on a closed hyperbolic surface of genus `g ≥ 2`, proves that it is a bi-Lipschitz
equivariant global homeomorphism and quasi-isometry, and deduces that the twisted surface-group
representation `earthquakeRep` is injective, discrete, and cocompact, using only standard Lean
axioms.

## Main definitions and results

* `PaperLib.Fuchsian.TeichmullerSpace.earthquakeMap`: collar-smoothed earthquake map interpolating
  across each Buser collar via `PaperLib.UpperHalfPlane.fermiCollarShear` and agreeing with
  `earthquakeCocycle` outside all half-collars.
* `PaperLib.Fuchsian.TeichmullerSpace.earthquakeMap_smul`: `(r, earthquakeRep)`-equivariance of
  `earthquakeMap`.
* `PaperLib.Fuchsian.TeichmullerSpace.isLocalHomeomorph_earthquakeMap` and
  `PaperLib.Fuchsian.TeichmullerSpace.dist_earthquakeMap_le`: local homeomorphism and global
  Lipschitz bound for `earthquakeMap`.
* `PaperLib.Fuchsian.TeichmullerSpace.earthquakeMap_mem_rightHalfPlane_of_mem_separating`,
  `PaperLib.Fuchsian.TeichmullerSpace.dist_le_coercive_earthquakeMap`, and
  `PaperLib.Fuchsian.TeichmullerSpace.isProperMap_earthquakeMap`: nested half-plane separation,
  linear coercivity, and properness.
* `PaperLib.Fuchsian.TeichmullerSpace.earthquakeHomeomorph`,
  `PaperLib.Fuchsian.TeichmullerSpace.dist_earthquakeHomeomorph_symm_le`, and
  `PaperLib.Fuchsian.TeichmullerSpace.isQuasiIsometry_earthquakeMap`: global homeomorphism, inverse
  Lipschitz bound, and quasi-isometry.
* `PaperLib.Fuchsian.TeichmullerSpace.injective_earthquakeRep`,
  `PaperLib.Fuchsian.TeichmullerSpace.discreteTopology_earthquakeRep_range`, and
  `PaperLib.Fuchsian.TeichmullerSpace.compactSpace_quotient_earthquakeRep`: injectivity,
  discreteness, and cocompactness of `earthquakeRep`.

## References

* Greg McShane, *Geodesic intersections and isoxial Fuchsian groups*, arXiv:1709.08958 (2017)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped MatrixGroups Pointwise UpperHalfPlane
open Fuchsian Fuchsian.TeichmullerSpace PaperLib TauCeti.SurfaceGroup TauCeti.UpperHalfPlane
  Matrix.SpecialLinearGroup

namespace PaperLib.Fuchsian.TeichmullerSpace

variable {g : ℕ} {hg : 2 ≤ g}

/-! ### Private geometric helpers -/

private lemma fermiCoord_mul_left_aux (k h : PSL(2, ℝ)) (u s : ℝ) :
    fermiCoord (k * h) (u, s) = k • fermiCoord h (u, s) := by
  rw [fermiCoord_apply, fermiCoord_apply, mul_smul]

private lemma fermiCoord_mul_dilation_aux (h : PSL(2, ℝ)) (τ u s : ℝ) :
    fermiCoord (h * ((dilation τ : SL(2, ℝ)) : PSL(2, ℝ))) (u, s) = fermiCoord h (u + τ, s) := by
  rw [fermiCoord_add_fst, fermiCoord_apply, fermiCoord_apply, mul_assoc, mul_smul, mul_smul,
    mul_smul, inv_smul_smul]

private lemma halfPlane_partition (h : PSL(2, ℝ)) (z : ℍ) :
    z ∈ rightHalfPlane h ∨ z ∈ Set.range (geodesicLine h) ∨ z ∈ leftHalfPlane h := by
  have hu : z ∈ rightHalfPlane h ∪ Set.range (geodesicLine h) ∪ leftHalfPlane h := by
    rw [rightHalfPlane_union_range_geodesicLine_union_leftHalfPlane]; trivial
  rcases hu with (hR | hG) | hL
  · exact Or.inl hR
  · exact Or.inr (Or.inl hG)
  · exact Or.inr (Or.inr hL)

private lemma fermiCoord_mem_range_iff (h : PSL(2, ℝ)) (u s : ℝ) :
    fermiCoord h (u, s) ∈ Set.range (geodesicLine h) ↔ s = 0 := by
  refine ⟨?_, by rintro rfl; exact ⟨u, (fermiCoord_zero_snd h u).symm⟩⟩
  rintro ⟨τ, hτ⟩
  rw [← fermiCoord_zero_snd h τ] at hτ
  exact (Prod.mk.inj ((fermiCoord h).injective hτ.symm)).2

private lemma fermiCoord_mem_rightHalfPlane_iff (h : PSL(2, ℝ)) (u s : ℝ) :
    fermiCoord h (u, s) ∈ rightHalfPlane h ↔ s < 0 := by
  constructor
  · intro hR; by_contra hge; push Not at hge
    rcases lt_or_eq_of_le hge with hpos | rfl
    · exact Set.disjoint_left.mp (disjoint_rightHalfPlane_leftHalfPlane h) hR
        ((fermiCoord_mem_leftHalfPlane_iff h u s).mpr hpos)
    · exact Set.disjoint_left.mp (disjoint_rightHalfPlane_range_geodesicLine h) hR
        ((fermiCoord_mem_range_iff h u 0).mpr rfl)
  · intro hs
    rcases halfPlane_partition h (fermiCoord h (u, s)) with hR | hG | hL
    · exact hR
    · linarith [(fermiCoord_mem_range_iff h u s).mp hG]
    · linarith [(fermiCoord_mem_leftHalfPlane_iff h u s).mp hL]

private lemma mem_leftHalfPlane_iff_of_isPreconnected {S : Set ℍ} (hS : IsPreconnected S)
    {h : PSL(2, ℝ)} (hdisj : Disjoint S (Set.range (geodesicLine h)))
    {p q : ℍ} (hp : p ∈ S) (hq : q ∈ S) :
    p ∈ leftHalfPlane h ↔ q ∈ leftHalfPlane h := by
  have hsub : S ⊆ leftHalfPlane h ∪ rightHalfPlane h := fun z hz ↦ by
    rcases halfPlane_partition h z with hR | hG | hL
    · exact Or.inr hR
    · exact absurd hG (Set.disjoint_left.mp hdisj hz)
    · exact Or.inl hL
  have hfwd : ∀ {u v : ℍ}, u ∈ S → v ∈ S → u ∈ leftHalfPlane h → v ∈ leftHalfPlane h := by
    intro u v hu hv huL
    rcases hsub hv with hvL | hvR
    · exact hvL
    · obtain ⟨w, _, hwL, hwR⟩ := hS (leftHalfPlane h) (rightHalfPlane h)
        (isOpen_leftHalfPlane h) (isOpen_rightHalfPlane h) hsub ⟨u, hu, huL⟩ ⟨v, hv, hvR⟩
      exact absurd hwL (Set.disjoint_left.mp (disjoint_rightHalfPlane_leftHalfPlane h) hwR)
  exact ⟨hfwd hp hq, hfwd hq hp⟩

private lemma mem_rightHalfPlane_iff_of_isPreconnected {S : Set ℍ} (hS : IsPreconnected S)
    {h : PSL(2, ℝ)} (hdisj : Disjoint S (Set.range (geodesicLine h)))
    {p q : ℍ} (hp : p ∈ S) (hq : q ∈ S) :
    p ∈ rightHalfPlane h ↔ q ∈ rightHalfPlane h := by
  rw [← leftHalfPlane_mul_pslS]
  exact mem_leftHalfPlane_iff_of_isPreconnected hS (by rwa [range_geodesicLine_mul_pslS]) hp hq

private lemma exists_inter_path_of_opposite_sides {h : PSL(2, ℝ)} {γ : ℝ → ℍ} {a b : ℝ}
    (hab : a ≤ b) (hγ : ContinuousOn γ (Set.Icc a b))
    (ha : γ a ∈ leftHalfPlane h) (hb : γ b ∈ rightHalfPlane h) :
    ∃ s ∈ Set.Icc a b, γ s ∈ Set.range (geodesicLine h) := by
  let f : ℝ → ℝ := fun s ↦ ((fermiCoord h).symm (γ s)).2
  have hf : ContinuousOn f (Set.Icc a b) :=
    continuous_snd.comp_continuousOn ((fermiCoord h).symm.continuous.comp_continuousOn hγ)
  have hfa : 0 < f a := (fermiCoord_mem_leftHalfPlane_iff h ((fermiCoord h).symm (γ a)).1
    (f a)).mp (by rwa [Prod.mk.eta, Homeomorph.apply_symm_apply])
  have hfb : f b < 0 := (fermiCoord_mem_rightHalfPlane_iff h ((fermiCoord h).symm (γ b)).1
    (f b)).mp (by rwa [Prod.mk.eta, Homeomorph.apply_symm_apply])
  obtain ⟨s, hs, hfs⟩ := intermediate_value_Icc' hab hf ⟨hfb.le, hfa.le⟩
  refine ⟨s, hs, ?_⟩
  have hEq : fermiCoord h (((fermiCoord h).symm (γ s)).1, 0) = γ s := by
    rw [← hfs]; exact (fermiCoord h).apply_symm_apply (γ s)
  rw [← hEq]; exact (fermiCoord_mem_range_iff h _ 0).mpr rfl

private lemma exists_mul_dilation_of_range_eq_and_mem {h₁ h₂ : PSL(2, ℝ)} {x : ℍ}
    (hrange : Set.range (geodesicLine h₁) = Set.range (geodesicLine h₂))
    (hx₁ : x ∈ leftHalfPlane h₁) (hx₂ : x ∈ leftHalfPlane h₂) :
    ∃ d : ℝ, h₂ = h₁ * ((dilation d : SL(2, ℝ)) : PSL(2, ℝ)) := by
  rcases TopologicalSpace.eq_mul_dilation_or_pslS_of_range_geodesicLine_eq hrange with
    ⟨d, rfl⟩ | ⟨d, rfl⟩
  · exact ⟨d, rfl⟩
  · rw [leftHalfPlane_mul_dilation, leftHalfPlane_mul_pslS] at hx₂
    exact absurd hx₁ (Set.disjoint_left.mp (disjoint_rightHalfPlane_leftHalfPlane h₁) hx₂)

private lemma leftHalfPlane_eq_of_range_eq_and_mem {h₁ h₂ : PSL(2, ℝ)} {x : ℍ}
    (hrange : Set.range (geodesicLine h₁) = Set.range (geodesicLine h₂))
    (hx₁ : x ∈ leftHalfPlane h₁) (hx₂ : x ∈ leftHalfPlane h₂) :
    leftHalfPlane h₁ = leftHalfPlane h₂ ∧ rightHalfPlane h₁ = rightHalfPlane h₂ := by
  obtain ⟨d, rfl⟩ := exists_mul_dilation_of_range_eq_and_mem hrange hx₁ hx₂
  exact ⟨(leftHalfPlane_mul_dilation h₁ d).symm, (rightHalfPlane_mul_dilation h₁ d).symm⟩

private lemma twistShear_mul_self (h : PSL(2, ℝ)) (t : ℝ) :
    twistShear h t * h = h * ((dilation t : SL(2, ℝ)) : PSL(2, ℝ)) := by
  rw [twistShear_def]; group

private lemma twistShear_smul_leftHalfPlane (h : PSL(2, ℝ)) (t : ℝ) :
    twistShear h t • leftHalfPlane h = leftHalfPlane h := by
  rw [smul_leftHalfPlane, twistShear_mul_self, leftHalfPlane_mul_dilation]

private lemma twistShear_smul_rightHalfPlane (h : PSL(2, ℝ)) (t : ℝ) :
    twistShear h t • rightHalfPlane h = rightHalfPlane h := by
  rw [smul_rightHalfPlane, twistShear_mul_self, rightHalfPlane_mul_dilation]

private lemma twistShear_smul_range_geodesicLine (h : PSL(2, ℝ)) (t : ℝ) :
    twistShear h t • Set.range (geodesicLine h) = Set.range (geodesicLine h) := by
  rw [smul_range_geodesicLine, twistShear_mul_self, range_geodesicLine_mul_dilation]

private lemma twistShear_smul_geodesicLine (h : PSL(2, ℝ)) (t u : ℝ) :
    twistShear h t • geodesicLine h u = geodesicLine h (t + u) := by
  rw [smul_geodesicLine, twistShear_mul_self, geodesicLine_mul_dilation]

private lemma rightHalfPlane_subset_of_leftHalfPlane_subset {h₁ h₂ : PSL(2, ℝ)}
    (hsub : leftHalfPlane h₁ ⊆ leftHalfPlane h₂) :
    rightHalfPlane h₂ ⊆ rightHalfPlane h₁ := fun z hz ↦ by
  have hnotcl₁ : z ∉ closure (leftHalfPlane h₁) := fun h ↦
    Set.disjoint_left.mp (disjoint_rightHalfPlane_closure_leftHalfPlane h₂) hz (closure_mono hsub h)
  rw [closure_leftHalfPlane] at hnotcl₁
  rcases halfPlane_partition h₁ z with hR | hG | hL
  · exact hR
  · exact absurd (Or.inr hG) hnotcl₁
  · exact absurd (Or.inl hL) hnotcl₁

private lemma range_geodesicLine_subset_rightHalfPlane_of_subset {h₁ h₂ : PSL(2, ℝ)}
    (hdisj : Disjoint (Set.range (geodesicLine h₁)) (Set.range (geodesicLine h₂)))
    (hsub : leftHalfPlane h₁ ⊆ leftHalfPlane h₂) :
    Set.range (geodesicLine h₂) ⊆ rightHalfPlane h₁ := fun p hp ↦ by
  have hcl : p ∈ closure (rightHalfPlane h₁) :=
    closure_mono (rightHalfPlane_subset_of_leftHalfPlane_subset hsub)
      (by rw [closure_rightHalfPlane]; exact Or.inr hp)
  rw [closure_rightHalfPlane] at hcl
  exact hcl.resolve_right (Set.disjoint_right.mp hdisj hp)

private lemma infDist_smul_set (k : PSL(2, ℝ)) (z : ℍ) (L : Set ℍ) :
    Metric.infDist (k • z) (k • L) = Metric.infDist z L := by
  by_cases hL : L.Nonempty
  · refine le_antisymm ?_ ?_
    · refine (Metric.le_infDist hL).mpr fun p hp ↦ ?_
      have h1 := Metric.infDist_le_dist_of_mem (x := k • z) (Set.smul_mem_smul_set (a := k) hp)
      rwa [(isometry_smul ℍ k).dist_eq] at h1
    · refine (Metric.le_infDist (hL.smul_set (a := k))).mpr fun q hq ↦ ?_
      obtain ⟨p, hp, rfl⟩ := hq
      rw [(isometry_smul ℍ k).dist_eq]
      exact Metric.infDist_le_dist_of_mem hp
  · rw [Set.not_nonempty_iff_eq_empty] at hL
    simp [hL]

private lemma isPreconnected_ball_uhp (z : ℍ) (ρ : ℝ) :
    IsPreconnected (Metric.ball z ρ) := by
  by_cases hρ : ρ ≤ 0
  · rw [Metric.ball_eq_empty.mpr hρ]; exact isPreconnected_empty
  push Not at hρ
  refine (IsPathConnected.isConnected ⟨z, Metric.mem_ball_self hρ, ?_⟩).isPreconnected
  intro y hy
  refine ⟨{
    toFun := fun τ ↦ geodesicLine (geodesicBetween z y) ((τ : ℝ) * dist z y)
    continuous_toFun := (isometry_geodesicLine _).continuous.comp
      (continuous_subtypeVal.mul continuous_const)
    source' := by simp [geodesicLine_geodesicBetween_zero]
    target' := by simp [geodesicLine_geodesicBetween_dist]
  }, fun τ ↦ ?_⟩
  change dist (geodesicLine (geodesicBetween z y) ((τ : ℝ) * dist z y)) z < ρ
  calc dist (geodesicLine (geodesicBetween z y) ((τ : ℝ) * dist z y)) z
      = dist (geodesicLine (geodesicBetween z y) ((τ : ℝ) * dist z y))
          (geodesicLine (geodesicBetween z y) 0) := by rw [geodesicLine_geodesicBetween_zero]
    _ = (τ : ℝ) * dist z y := by
        rw [dist_geodesicLine, sub_zero, abs_of_nonneg (mul_nonneg τ.property.1 dist_nonneg)]
    _ ≤ 1 * dist z y := mul_le_mul_of_nonneg_right τ.property.2 dist_nonneg
    _ = dist y z := by rw [one_mul, dist_comm]
    _ < ρ := Metric.mem_ball.mp hy

private lemma isLocalHomeomorph_of_agree_open {f : ℍ → ℍ}
    (h : ∀ z : ℍ, ∃ (U : Set ℍ) (e : ℍ ≃ₜ ℍ), IsOpen U ∧ z ∈ U ∧ ∀ y ∈ U, f y = e y) :
    IsLocalHomeomorph f := by
  rw [isLocalHomeomorph_iff_isOpenEmbedding_restrict]
  intro z
  obtain ⟨U, e, hU, hzU, hfe⟩ := h z
  refine ⟨U, hU.mem_nhds hzU, ?_⟩
  have heq : U.domRestrict f = e ∘ ((↑) : U → ℍ) := funext fun y ↦ hfe y.val y.property
  rw [heq]
  exact e.isOpenEmbedding.comp hU.isOpenEmbedding_subtypeVal

section CollarAndMap

variable (r : { ρ : Orientable g 0 →* PSL(2, ℝ) // IsFuchsianSurfaceRep hg ρ })
variable {a : Orientable g 0}

private lemma isLiftAxis_nonempty {L : Set ℍ} (hL : IsLiftAxis r a L) : L.Nonempty := by
  obtain ⟨h, rfl⟩ := hL.exists_geodesicLine; exact ⟨geodesicLine h 0, 0, rfl⟩

private lemma exists_oriented_of_isLiftAxis {x₀ : ℍ} (hx₀ : x₀ ∉ liftAxesSet r a)
    {L : Set ℍ} (hL : IsLiftAxis r a L) :
    ∃ h : PSL(2, ℝ), Set.range (geodesicLine h) = L ∧ x₀ ∈ leftHalfPlane h :=
  exists_oriented_geodesicLine_of_notMem hL.exists_geodesicLine.choose_spec fun hmem ↦
    hx₀ (mem_liftAxesSet_iff_exists_isLiftAxis.mpr ⟨L, hL, hmem⟩)

private lemma infDist_lt_collarRadius_unique (ha : IsSimpleElt hg a) {L₁ L₂ : Set ℍ} {z : ℍ}
    (hL₁ : IsLiftAxis r a L₁) (hL₂ : IsLiftAxis r a L₂)
    (h₁ : Metric.infDist z L₁ < collarRadius r a) (h₂ : Metric.infDist z L₂ < collarRadius r a) :
    L₁ = L₂ := by
  by_contra hne
  rw [Metric.infDist_lt_iff (isLiftAxis_nonempty r hL₁)] at h₁
  rw [Metric.infDist_lt_iff (isLiftAxis_nonempty r hL₂)] at h₂
  exact Set.disjoint_left.mp (disjoint_openCollar_of_ne_lift r ha hL₁ hL₂ hne) h₁ h₂

private lemma notMem_liftAxesSet_of_fermiCoord (ha : IsSimpleElt hg a) {h : PSL(2, ℝ)}
    (hL : IsLiftAxis r a (Set.range (geodesicLine h))) {u s : ℝ}
    (hs0 : 0 < |s|) (hsw : |s| < collarRadius r a) :
    fermiCoord h (u, s) ∉ liftAxesSet r a := by
  intro hmem
  obtain ⟨L', hL', hzL'⟩ := mem_liftAxesSet_iff_exists_isLiftAxis.mp hmem
  have hinf' : Metric.infDist (fermiCoord h (u, s)) L' = 0 := Metric.infDist_zero_of_mem hzL'
  have hinf : Metric.infDist (fermiCoord h (u, s)) (Set.range (geodesicLine h)) = |s| :=
    infDist_fermiCoord_range_geodesicLine h u s
  have heq := infDist_lt_collarRadius_unique r ha hL' hL
    (by rw [hinf']; exact collarRadius_pos r ha.ne_one) (by rw [hinf]; exact hsw)
  rw [heq] at hinf'; linarith

private lemma fermiCoord_halfCollar_notMem (ha : IsSimpleElt hg a) {h : PSL(2, ℝ)}
    (hL : IsLiftAxis r a (Set.range (geodesicLine h))) :
    fermiCoord h (0, collarRadius r a / 2) ∉ liftAxesSet r a ∧
      fermiCoord h (0, -(collarRadius r a / 2)) ∉ liftAxesSet r a := by
  have hw := collarRadius_pos r ha.ne_one
  have hε : 0 < collarRadius r a / 2 := half_pos hw
  have hεw : collarRadius r a / 2 < collarRadius r a := half_lt_self hw
  exact ⟨notMem_liftAxesSet_of_fermiCoord r ha hL (by rwa [abs_of_pos hε])
      (by rwa [abs_of_pos hε]),
    notMem_liftAxesSet_of_fermiCoord r ha hL (by rwa [abs_neg, abs_of_pos hε])
      (by rwa [abs_neg, abs_of_pos hε])⟩

private lemma fermiCoord_mem_complementaryRegion_pos (ha : IsSimpleElt hg a) {h : PSL(2, ℝ)}
    (hL : IsLiftAxis r a (Set.range (geodesicLine h))) {u₁ s₁ u₂ s₂ : ℝ}
    (hs₁0 : 0 < s₁) (hs₁w : s₁ < collarRadius r a)
    (hs₂0 : 0 < s₂) (hs₂w : s₂ < collarRadius r a) :
    fermiCoord h (u₂, s₂) ∈ complementaryRegion r a (fermiCoord h (u₁, s₁)) := by
  rw [complementaryRegion_def]
  let S : Set ℍ := fermiCoord h '' (Set.univ ×ˢ Set.Ioo 0 (collarRadius r a))
  have hS_pre : IsPreconnected S :=
    (isPreconnected_univ.prod (convex_Ioo 0 (collarRadius r a)).isPreconnected).image _
      (fermiCoord h).continuous.continuousOn
  have hS_sub : S ⊆ (liftAxesSet r a)ᶜ := by
    rintro _ ⟨⟨u, s⟩, ⟨_, hs0, hsw⟩, rfl⟩
    exact notMem_liftAxesSet_of_fermiCoord r ha hL (by rwa [abs_of_pos hs0])
      (by rwa [abs_of_pos hs0])
  exact hS_pre.subset_connectedComponentIn ⟨(u₁, s₁), ⟨trivial, hs₁0, hs₁w⟩, rfl⟩ hS_sub
    ⟨(u₂, s₂), ⟨trivial, hs₂0, hs₂w⟩, rfl⟩

private lemma fermiCoord_mem_complementaryRegion_neg (ha : IsSimpleElt hg a) {h : PSL(2, ℝ)}
    (hL : IsLiftAxis r a (Set.range (geodesicLine h))) {u₁ s₁ u₂ s₂ : ℝ}
    (hs₁w : -collarRadius r a < s₁) (hs₁0 : s₁ < 0)
    (hs₂w : -collarRadius r a < s₂) (hs₂0 : s₂ < 0) :
    fermiCoord h (u₂, s₂) ∈ complementaryRegion r a (fermiCoord h (u₁, s₁)) := by
  have hL' : IsLiftAxis r a (Set.range (geodesicLine (h * TauCeti.pslS))) := by
    rwa [range_geodesicLine_mul_pslS]
  have hmem := fermiCoord_mem_complementaryRegion_pos r ha hL'
    (u₁ := -u₁) (s₁ := -s₁) (u₂ := -u₂) (s₂ := -s₂)
    (by linarith) (by linarith) (by linarith) (by linarith)
  simpa only [UpperHalfPlane.fermiCoord_mul_pslS, neg_neg] using hmem

private lemma mem_complementaryRegion_of_collar_left (ha : IsSimpleElt hg a) {h : PSL(2, ℝ)}
    (hL : IsLiftAxis r a (Set.range (geodesicLine h))) {z : ℍ}
    (hinf : Metric.infDist z (Set.range (geodesicLine h)) < collarRadius r a)
    (hzL : z ∈ leftHalfPlane h) :
    z ∈ complementaryRegion r a (fermiCoord h (0, collarRadius r a / 2)) := by
  have hw := collarRadius_pos r ha.ne_one
  set u := ((fermiCoord h).symm z).1
  set s := ((fermiCoord h).symm z).2
  have hz_eq : fermiCoord h (u, s) = z := (fermiCoord h).apply_symm_apply z
  have hs_pos : 0 < s := (fermiCoord_mem_leftHalfPlane_iff h u s).mp (hz_eq.symm ▸ hzL)
  have hs_lt : s < collarRadius r a := by
    have habs : |s| < collarRadius r a := by
      rwa [← infDist_fermiCoord_range_geodesicLine h u s, hz_eq]
    rwa [abs_of_pos hs_pos] at habs
  rw [← hz_eq]
  exact fermiCoord_mem_complementaryRegion_pos r ha hL (half_pos hw) (half_lt_self hw) hs_pos hs_lt

private lemma mem_complementaryRegion_of_collar_right (ha : IsSimpleElt hg a) {h : PSL(2, ℝ)}
    (hL : IsLiftAxis r a (Set.range (geodesicLine h))) {z : ℍ}
    (hinf : Metric.infDist z (Set.range (geodesicLine h)) < collarRadius r a)
    (hzR : z ∈ rightHalfPlane h) :
    z ∈ complementaryRegion r a (fermiCoord h (0, -(collarRadius r a / 2))) := by
  have hw := collarRadius_pos r ha.ne_one
  set u := ((fermiCoord h).symm z).1
  set s := ((fermiCoord h).symm z).2
  have hz_eq : fermiCoord h (u, s) = z := (fermiCoord h).apply_symm_apply z
  have hs_neg : s < 0 := (fermiCoord_mem_rightHalfPlane_iff h u s).mp (hz_eq.symm ▸ hzR)
  have hs_gt : -collarRadius r a < s := by
    have habs : |s| < collarRadius r a := by
      rwa [← infDist_fermiCoord_range_geodesicLine h u s, hz_eq]
    rw [abs_of_neg hs_neg] at habs; linarith
  rw [← hz_eq]
  exact fermiCoord_mem_complementaryRegion_neg r ha hL (by linarith) (by linarith) hs_gt hs_neg

private lemma notMem_liftAxesSet_of_ge_infDist (ha : IsSimpleElt hg a) {z : ℍ}
    (hz : ∀ L : Set ℍ, IsLiftAxis r a L → collarRadius r a / 2 ≤ Metric.infDist z L) :
    z ∉ liftAxesSet r a := by
  intro hmem
  obtain ⟨L, hL, hzL⟩ := mem_liftAxesSet_iff_exists_isLiftAxis.mp hmem
  have h1 := hz L hL
  rw [Metric.infDist_zero_of_mem hzL] at h1
  linarith [collarRadius_pos r ha.ne_one]

private lemma smul_notMem_liftAxesSet (b : Orientable g 0) {x : ℍ} (hx : x ∉ liftAxesSet r a) :
    r.val b • x ∉ liftAxesSet r a := by
  intro hmem
  obtain ⟨L, hL, hbx⟩ := mem_liftAxesSet_iff_exists_isLiftAxis.mp hmem
  refine hx (mem_liftAxesSet_iff_exists_isLiftAxis.mpr ⟨r.val b⁻¹ • L, hL.smul b⁻¹, ?_⟩)
  rw [map_inv]; exact ⟨r.val b • x, hbx, inv_smul_smul (r.val b) x⟩

/-! ### 1. Collar-smoothed earthquake map `earthquakeMap` -/

/-- The collar-smoothed earthquake map on `ℍ` along the simple closed geodesic `a` with twist
parameter `t : ℝ`. On each open Buser `collarRadius`-collar of a lift axis `L`, it interpolates
smoothly using `UpperHalfPlane.fermiCollarShear`; outside all half-collars it agrees with the
raw earthquake cocycle action `z ↦ earthquakeCocycle r ha t x₀ z • z`. -/
def earthquakeMap (ha : IsSimpleElt hg a) {x₀ : ℍ} (hx₀ : x₀ ∉ liftAxesSet r a)
    (t : ℝ) (z : ℍ) : ℍ := by
  classical
  exact if hL : ∃ L : Set ℍ, IsLiftAxis r a L ∧ Metric.infDist z L < collarRadius r a then
    let L := hL.choose
    let h := (exists_oriented_of_isLiftAxis r hx₀ hL.choose_spec.1).choose
    earthquakeCocycle r ha t x₀ (fermiCoord h (0, collarRadius r a / 2)) •
      UpperHalfPlane.fermiCollarShear h (collarRadius r a / 2) t z
  else
    earthquakeCocycle r ha t x₀ z • z

private lemma earthquakeMap_eq_of_not_mem_collar (ha : IsSimpleElt hg a) {x₀ : ℍ}
    (hx₀ : x₀ ∉ liftAxesSet r a) (t : ℝ) {z : ℍ}
    (hz : ∀ L : Set ℍ, IsLiftAxis r a L → collarRadius r a ≤ Metric.infDist z L) :
    earthquakeMap r ha hx₀ t z = earthquakeCocycle r ha t x₀ z • z := by
  classical
  have hnot : ¬ ∃ L : Set ℍ, IsLiftAxis r a L ∧ Metric.infDist z L < collarRadius r a := by
    rintro ⟨L, hL, hlt⟩; exact not_lt_of_ge (hz L hL) hlt
  unfold earthquakeMap
  exact dite_eq_right_iff.mpr fun h ↦ absurd h hnot

/-- Inside the open `collarRadius`-collar of any lift axis `L = range (geodesicLine h)` oriented
with `x₀ ∈ leftHalfPlane h`, `earthquakeMap` agrees with the collar shear shifted by the
cocycle evaluated at `fermiCoord h (0, collarRadius r a / 2)`. -/
theorem earthquakeMap_eq_of_mem_collar (ha : IsSimpleElt hg a) {x₀ : ℍ}
    (hx₀ : x₀ ∉ liftAxesSet r a) (t : ℝ) {L : Set ℍ} (hL : IsLiftAxis r a L) {h : PSL(2, ℝ)}
    (hLg : Set.range (geodesicLine h) = L) (hx₀L : x₀ ∈ leftHalfPlane h)
    {z : ℍ} (hz : Metric.infDist z L < collarRadius r a) :
    earthquakeMap r ha hx₀ t z =
      earthquakeCocycle r ha t x₀ (fermiCoord h (0, collarRadius r a / 2)) •
        UpperHalfPlane.fermiCollarShear h (collarRadius r a / 2) t z := by
  classical
  have hex : ∃ L' : Set ℍ, IsLiftAxis r a L' ∧ Metric.infDist z L' < collarRadius r a :=
    ⟨L, hL, hz⟩
  unfold earthquakeMap
  split_ifs
  set h' := (exists_oriented_of_isLiftAxis r hx₀ hex.choose_spec.1).choose
  have hh'_spec : Set.range (geodesicLine h') = hex.choose ∧ x₀ ∈ leftHalfPlane h' :=
    (exists_oriented_of_isLiftAxis r hx₀ hex.choose_spec.1).choose_spec
  have hL'_eq := infDist_lt_collarRadius_unique r ha hex.choose_spec.1 hL hex.choose_spec.2 hz
  obtain ⟨d, hd⟩ := exists_mul_dilation_of_range_eq_and_mem
    (hLg.trans (hL'_eq.symm.trans hh'_spec.1.symm)) hx₀L hh'_spec.2
  have hw := collarRadius_pos r ha.ne_one
  have hmem_reg : fermiCoord h' (0, collarRadius r a / 2) ∈
      complementaryRegion r a (fermiCoord h (0, collarRadius r a / 2)) := by
    rw [hd, fermiCoord_mul_dilation_aux, zero_add]
    exact fermiCoord_mem_complementaryRegion_pos r ha (hLg ▸ hL) (half_pos hw) (half_lt_self hw)
      (half_pos hw) (half_lt_self hw)
  dsimp only
  rw [earthquakeCocycle_eq_of_mem_complementaryRegion r ha t
    (mem_complementaryRegion_self hx₀) hmem_reg, hd, UpperHalfPlane.fermiCollarShear_mul_dilation]

private lemma earthquakeCocycle_halfCollar_cross (ha : IsSimpleElt hg a) {x₀ : ℍ}
    (hx₀ : x₀ ∉ liftAxesSet r a) (t : ℝ) {h : PSL(2, ℝ)}
    (hL : IsLiftAxis r a (Set.range (geodesicLine h))) :
    earthquakeCocycle r ha t x₀ (fermiCoord h (0, -(collarRadius r a / 2))) =
      earthquakeCocycle r ha t x₀ (fermiCoord h (0, collarRadius r a / 2)) * twistShear h t := by
  have hw := collarRadius_pos r ha.ne_one
  obtain ⟨hzp, hzm⟩ := fermiCoord_halfCollar_notMem r ha hL
  rw [← earthquakeCocycle_collar_cross r ha t hL (half_pos hw) (half_lt_self hw) 0,
    earthquakeCocycle_mul r ha t hx₀ hzp hzm]

/-- Outside every open half-collar (`collarRadius r a / 2 ≤ infDist z L` for all lifts `L`),
`earthquakeMap` equals the raw earthquake cocycle action `z ↦ earthquakeCocycle r ha t x₀ z • z`.
-/
theorem earthquakeMap_eq_cocycle_smul_of_ge_half_collar (ha : IsSimpleElt hg a) {x₀ : ℍ}
    (hx₀ : x₀ ∉ liftAxesSet r a) (t : ℝ) {z : ℍ}
    (hz : ∀ L : Set ℍ, IsLiftAxis r a L → collarRadius r a / 2 ≤ Metric.infDist z L) :
    earthquakeMap r ha hx₀ t z = earthquakeCocycle r ha t x₀ z • z := by
  by_cases hex : ∃ L : Set ℍ, IsLiftAxis r a L ∧ Metric.infDist z L < collarRadius r a
  · obtain ⟨L, hL, hzL⟩ := hex
    obtain ⟨h, hLg, hx₀L⟩ := exists_oriented_of_isLiftAxis r hx₀ hL
    rw [earthquakeMap_eq_of_mem_collar r ha hx₀ t hL hLg hx₀L hzL]
    have hε : 0 < collarRadius r a / 2 := half_pos (collarRadius_pos r ha.ne_one)
    have hL_h : IsLiftAxis r a (Set.range (geodesicLine h)) := hLg ▸ hL
    set u := ((fermiCoord h).symm z).1
    set s := ((fermiCoord h).symm z).2
    have hz_eq : fermiCoord h (u, s) = z := (fermiCoord h).apply_symm_apply z
    have habs : |s| = Metric.infDist z L := by
      rw [← hz_eq, ← hLg, infDist_fermiCoord_range_geodesicLine]
    have hge : collarRadius r a / 2 ≤ |s| := habs ▸ hz L hL
    rcases le_or_gt 0 s with hs0 | hs0
    · have hs_ge : collarRadius r a / 2 ≤ s := by rwa [abs_of_nonneg hs0] at hge
      rw [← hz_eq, UpperHalfPlane.fermiCollarShear_of_ge h hε t u hs_ge, hz_eq]
      have hreg := mem_complementaryRegion_of_collar_left r ha hL_h (hLg.symm ▸ hzL)
        (hz_eq ▸ (fermiCoord_mem_leftHalfPlane_iff h u s).mpr (lt_of_lt_of_le hε hs_ge))
      rw [← earthquakeCocycle_eq_of_mem_complementaryRegion r ha t
        (mem_complementaryRegion_self hx₀) hreg]
    · have hs_le : s ≤ -(collarRadius r a / 2) := by rw [abs_of_neg hs0] at hge; linarith
      rw [← hz_eq, UpperHalfPlane.fermiCollarShear_of_le_neg h hε t u hs_le, hz_eq, ← mul_smul]
      have hreg := mem_complementaryRegion_of_collar_right r ha hL_h (hLg.symm ▸ hzL)
        (hz_eq ▸ (fermiCoord_mem_rightHalfPlane_iff h u s).mpr hs0)
      rw [← earthquakeCocycle_halfCollar_cross r ha hx₀ t hL_h,
        ← earthquakeCocycle_eq_of_mem_complementaryRegion r ha t
          (mem_complementaryRegion_self hx₀) hreg]
  · push Not at hex
    exact earthquakeMap_eq_of_not_mem_collar r ha hx₀ t hex

/-- At twist parameter `t = 0`, `earthquakeMap` is the identity map. -/
@[simp]
theorem earthquakeMap_zero (ha : IsSimpleElt hg a) {x₀ : ℍ} (hx₀ : x₀ ∉ liftAxesSet r a)
    (z : ℍ) : earthquakeMap r ha hx₀ 0 z = z := by
  by_cases hex : ∃ L : Set ℍ, IsLiftAxis r a L ∧ Metric.infDist z L < collarRadius r a
  · obtain ⟨L, hL, hzL⟩ := hex
    obtain ⟨h, hLg, hx₀L⟩ := exists_oriented_of_isLiftAxis r hx₀ hL
    rw [earthquakeMap_eq_of_mem_collar r ha hx₀ 0 hL hLg hx₀L hzL,
      earthquakeCocycle_zero, UpperHalfPlane.fermiCollarShear_zero, Homeomorph.refl_apply,
      one_smul]; rfl
  · push Not at hex
    rw [earthquakeMap_eq_of_not_mem_collar r ha hx₀ 0 hex, earthquakeCocycle_zero, one_smul]

/-- For every `z ∉ liftAxesSet r a`, the collar-smoothed image `earthquakeMap r ha hx₀ t z`
lies within distance `|t| * Real.cosh (collarRadius r a / 2)` of the raw earthquake image
`earthquakeCocycle r ha t x₀ z • z`. -/
theorem dist_earthquakeMap_raw_le (ha : IsSimpleElt hg a) {x₀ : ℍ} (hx₀ : x₀ ∉ liftAxesSet r a)
    (t : ℝ) {z : ℍ} (hz : z ∉ liftAxesSet r a) :
    dist (earthquakeMap r ha hx₀ t z) (earthquakeCocycle r ha t x₀ z • z) ≤
      |t| * Real.cosh (collarRadius r a / 2) := by
  have hε : 0 < collarRadius r a / 2 := half_pos (collarRadius_pos r ha.ne_one)
  by_cases hex : ∃ L : Set ℍ, IsLiftAxis r a L ∧ Metric.infDist z L < collarRadius r a
  · obtain ⟨L, hL, hzL⟩ := hex
    obtain ⟨h, hLg, hx₀L⟩ := exists_oriented_of_isLiftAxis r hx₀ hL
    have hL_h : IsLiftAxis r a (Set.range (geodesicLine h)) := hLg ▸ hL
    rw [earthquakeMap_eq_of_mem_collar r ha hx₀ t hL hLg hx₀L hzL]
    rcases halfPlane_partition h z with hzR | hzG | hzL'
    · have hreg := mem_complementaryRegion_of_collar_right r ha hL_h (hLg.symm ▸ hzL) hzR
      rw [earthquakeCocycle_eq_of_mem_complementaryRegion r ha t
        (mem_complementaryRegion_self hx₀) hreg,
        earthquakeCocycle_halfCollar_cross r ha hx₀ t hL_h, mul_smul, (isometry_smul ℍ _).dist_eq]
      exact UpperHalfPlane.dist_fermiCollarShear_twistShear_le_of_mem_rightHalfPlane h hε t hzR
    · exact absurd (mem_liftAxesSet_iff_exists_isLiftAxis.mpr ⟨L, hL, hLg ▸ hzG⟩) hz
    · have hreg := mem_complementaryRegion_of_collar_left r ha hL_h (hLg.symm ▸ hzL) hzL'
      rw [earthquakeCocycle_eq_of_mem_complementaryRegion r ha t
        (mem_complementaryRegion_self hx₀) hreg, (isometry_smul ℍ _).dist_eq]
      exact UpperHalfPlane.dist_fermiCollarShear_self_le_of_mem_leftHalfPlane h hε t hzL'
  · push Not at hex
    rw [earthquakeMap_eq_of_not_mem_collar r ha hx₀ t hex, dist_self]
    exact mul_nonneg (abs_nonneg t) (Real.cosh_pos _).le

/-! ### 2. `(r, earthquakeRep)`-equivariance -/

private lemma earthquakeCocycle_smul_mul (ha : IsSimpleElt hg a) {x₀ : ℍ}
    (hx₀ : x₀ ∉ liftAxesSet r a) (t : ℝ) (b : Orientable g 0) {y : ℍ}
    (hy : y ∉ liftAxesSet r a) :
    earthquakeCocycle r ha t x₀ (r.val b • y) * r.val b =
      earthquakeRep r ha hx₀ t b * earthquakeCocycle r ha t x₀ y := by
  rw [earthquakeRep_apply,
    ← earthquakeCocycle_mul r ha t hx₀ (smul_notMem_liftAxesSet r b hx₀)
      (smul_notMem_liftAxesSet r b hy),
    ← earthquakeCocycle_smul r ha t b x₀ y]
  group

/-- The collar-smoothed earthquake map is `(r, earthquakeRep)`-equivariant. -/
theorem earthquakeMap_smul (ha : IsSimpleElt hg a) {x₀ : ℍ} (hx₀ : x₀ ∉ liftAxesSet r a) (t : ℝ)
    (b : Orientable g 0) (z : ℍ) :
    earthquakeMap r ha hx₀ t (r.val b • z) =
      earthquakeRep r ha hx₀ t b • earthquakeMap r ha hx₀ t z := by
  have hw : 0 < collarRadius r a := collarRadius_pos r ha.ne_one
  have hε : 0 < collarRadius r a / 2 := half_pos hw
  by_cases hex : ∃ L : Set ℍ, IsLiftAxis r a L ∧ Metric.infDist z L < collarRadius r a
  · obtain ⟨L, hL, hzL⟩ := hex
    obtain ⟨h, hLg, hx₀L⟩ := exists_oriented_of_isLiftAxis r hx₀ hL
    have hL_h : IsLiftAxis r a (Set.range (geodesicLine h)) := hLg ▸ hL
    have hLb : IsLiftAxis r a (r.val b • L) := hL.smul b
    have hLb_g : Set.range (geodesicLine (r.val b * h)) = r.val b • L := by
      rw [← smul_range_geodesicLine, hLg]
    have hzbL : Metric.infDist (r.val b • z) (r.val b • L) < collarRadius r a := by
      rwa [infDist_smul_set]
    obtain ⟨hzp, hzm⟩ := fermiCoord_halfCollar_notMem r ha hL_h
    rw [earthquakeMap_eq_of_mem_collar r ha hx₀ t hL hLg hx₀L hzL]
    rcases halfPlane_partition (r.val b * h) x₀ with hx₀R | hx₀G | hx₀L'
    · set h' := r.val b * h * TauCeti.pslS
      rw [earthquakeMap_eq_of_mem_collar r ha hx₀ t hLb
        (by rw [range_geodesicLine_mul_pslS, hLb_g]) (by rw [leftHalfPlane_mul_pslS]; exact hx₀R)
        hzbL]
      have hcoord : fermiCoord h' (0, collarRadius r a / 2) =
          r.val b • fermiCoord h (0, -(collarRadius r a / 2)) := by
        rw [UpperHalfPlane.fermiCoord_mul_pslS, neg_zero, fermiCoord_mul_left_aux]
      have hshear : UpperHalfPlane.fermiCollarShear h' (collarRadius r a / 2) t (r.val b • z) =
          (r.val b * twistShear h (-t)) •
            UpperHalfPlane.fermiCollarShear h (collarRadius r a / 2) t z := by
        rw [UpperHalfPlane.fermiCollarShear_mul_pslS _ hε,
          ← UpperHalfPlane.fermiCollarShear_mul_left, ← twistShear_mul_left, ← mul_smul]
        congr 1; group
      rw [hcoord, hshear, ← mul_smul, ← mul_smul, ← mul_assoc,
        earthquakeCocycle_smul_mul r ha hx₀ t b hzm,
        earthquakeCocycle_halfCollar_cross r ha hx₀ t hL_h]
      congr 1
      rw [mul_assoc, mul_assoc, ← twistShear_add, add_neg_cancel, twistShear_zero, mul_one]
    · exact absurd (mem_liftAxesSet_iff_exists_isLiftAxis.mpr ⟨r.val b • L, hLb, hLb_g ▸ hx₀G⟩) hx₀
    · rw [earthquakeMap_eq_of_mem_collar r ha hx₀ t hLb hLb_g hx₀L' hzbL,
        fermiCoord_mul_left_aux, ← UpperHalfPlane.fermiCollarShear_mul_left, ← mul_smul, ← mul_smul,
        earthquakeCocycle_smul_mul r ha hx₀ t b hzp]
  · push Not at hex
    have hex' : ∀ L' : Set ℍ, IsLiftAxis r a L' →
      collarRadius r a ≤ Metric.infDist (r.val b • z) L' := by
      intro L' hL'
      have hEq : Metric.infDist (r.val b • z) L' = Metric.infDist z (r.val b⁻¹ • L') := by
        rw [← infDist_smul_set (r.val b⁻¹), map_inv, inv_smul_smul]
      rw [hEq]; exact hex _ (hL'.smul b⁻¹)
    have hz_notMem : z ∉ liftAxesSet r a :=
      notMem_liftAxesSet_of_ge_infDist r ha fun L hL ↦ by linarith [hex L hL]
    rw [earthquakeMap_eq_of_not_mem_collar r ha hx₀ t hex,
      earthquakeMap_eq_of_not_mem_collar r ha hx₀ t hex', ← mul_smul, ← mul_smul,
      earthquakeCocycle_smul_mul r ha hx₀ t b hz_notMem]

/-! ### 3. Local homeomorphism and global `K`-Lipschitz bound -/

private lemma earthquakeMap_eq_const_smul_on_ball (ha : IsSimpleElt hg a) {x₀ : ℍ}
    (hx₀ : x₀ ∉ liftAxesSet r a) (t : ℝ) {z : ℍ}
    (hz : ∀ L : Set ℍ, IsLiftAxis r a L → collarRadius r a ≤ Metric.infDist z L)
    {y : ℍ} (hy : y ∈ Metric.ball z (collarRadius r a / 4)) :
    earthquakeMap r ha hx₀ t y = earthquakeCocycle r ha t x₀ z • y := by
  have hw := collarRadius_pos r ha.ne_one
  have hge_ball : ∀ q ∈ Metric.ball z (collarRadius r a / 4),
      ∀ L : Set ℍ, IsLiftAxis r a L → collarRadius r a / 2 ≤ Metric.infDist q L := by
    intro q hq L hL
    have htri := Metric.infDist_le_infDist_add_dist (x := z) (y := q) (s := L)
    have hdist : dist z q < collarRadius r a / 4 := by rw [dist_comm]; exact Metric.mem_ball.mp hq
    linarith [hz L hL]
  rw [earthquakeMap_eq_cocycle_smul_of_ge_half_collar r ha hx₀ t (hge_ball y hy)]
  have hy_reg : y ∈ complementaryRegion r a z := by
    rw [complementaryRegion_def]
    exact (isPreconnected_ball_uhp z (collarRadius r a / 4)).subset_connectedComponentIn
      (Metric.mem_ball_self (by linarith))
      (fun q hq ↦ notMem_liftAxesSet_of_ge_infDist r ha (hge_ball q hq)) hy
  rw [earthquakeCocycle_eq_of_mem_complementaryRegion r ha t
    (mem_complementaryRegion_self hx₀) hy_reg]

/-- The collar-smoothed earthquake map is a local homeomorphism on `ℍ`. -/
theorem isLocalHomeomorph_earthquakeMap (ha : IsSimpleElt hg a) {x₀ : ℍ}
    (hx₀ : x₀ ∉ liftAxesSet r a) (t : ℝ) :
    IsLocalHomeomorph (earthquakeMap r ha hx₀ t) := by
  refine isLocalHomeomorph_of_agree_open fun z ↦ ?_
  set w := collarRadius r a
  have hw : 0 < w := collarRadius_pos r ha.ne_one
  by_cases hex : ∃ L : Set ℍ, IsLiftAxis r a L ∧ Metric.infDist z L < w
  · obtain ⟨L, hL, hzL⟩ := hex
    obtain ⟨h, hLg, hx₀L⟩ := exists_oriented_of_isLiftAxis r hx₀ hL
    refine ⟨{y : ℍ | Metric.infDist y L < w},
      (UpperHalfPlane.fermiCollarShear h (w / 2) t).trans
        (Homeomorph.smul (earthquakeCocycle r ha t x₀ (fermiCoord h (0, w / 2)))),
      isOpen_lt (Metric.continuous_infDist_pt L) continuous_const, hzL, fun y hy ↦ ?_⟩
    exact earthquakeMap_eq_of_mem_collar r ha hx₀ t hL hLg hx₀L hy
  · push Not at hex
    exact ⟨Metric.ball z (w / 4), Homeomorph.smul (earthquakeCocycle r ha t x₀ z),
      Metric.isOpen_ball, Metric.mem_ball_self (by linarith), fun y hy ↦
        earthquakeMap_eq_const_smul_on_ball r ha hx₀ t hex hy⟩

/-- Global Lipschitz bound for `earthquakeMap` with constant
`1 + |t| * Real.cosh (collarRadius r a / 2) / collarRadius r a`. -/
theorem dist_earthquakeMap_le (ha : IsSimpleElt hg a) {x₀ : ℍ} (hx₀ : x₀ ∉ liftAxesSet r a)
    (t : ℝ) (z₁ z₂ : ℍ) :
    dist (earthquakeMap r ha hx₀ t z₁) (earthquakeMap r ha hx₀ t z₂) ≤
      (1 + |t| * Real.cosh (collarRadius r a / 2) / collarRadius r a) * dist z₁ z₂ := by
  set w := collarRadius r a
  set ε := w / 2
  set K := 1 + |t| * Real.cosh ε / w
  have hw : 0 < w := collarRadius_pos r ha.ne_one
  have hε : 0 < ε := half_pos hw
  have hK1 : 1 ≤ K := by
    have hnn : 0 ≤ |t| * Real.cosh ε / w :=
      div_nonneg (mul_nonneg (abs_nonneg t) (Real.cosh_pos _).le) hw.le
    linarith
  refine UpperHalfPlane.dist_le_of_local_lipschitz (by linarith) (fun z ↦ ?_) z₁ z₂
  by_cases hex : ∃ L : Set ℍ, IsLiftAxis r a L ∧ Metric.infDist z L < w
  · obtain ⟨L, hL, hzL⟩ := hex
    obtain ⟨h, hLg, hx₀L⟩ := exists_oriented_of_isLiftAxis r hx₀ hL
    refine ⟨min (w - Metric.infDist z L) (ε / 2), lt_min (by linarith) (by linarith),
      fun x hx y hy ↦ ?_⟩
    have hxz := Metric.mem_ball.mp hx
    have hyz := Metric.mem_ball.mp hy
    have hxL : Metric.infDist x L < w := by
      have htri := Metric.infDist_le_infDist_add_dist (x := x) (y := z) (s := L)
      linarith [min_le_left (w - Metric.infDist z L) (ε / 2)]
    have hyL : Metric.infDist y L < w := by
      have htri := Metric.infDist_le_infDist_add_dist (x := y) (y := z) (s := L)
      linarith [min_le_left (w - Metric.infDist z L) (ε / 2)]
    have hxy : dist x y < ε := by
      have htri := dist_triangle x z y; rw [dist_comm z y] at htri
      linarith [min_le_right (w - Metric.infDist z L) (ε / 2)]
    rw [earthquakeMap_eq_of_mem_collar r ha hx₀ t hL hLg hx₀L hxL,
      earthquakeMap_eq_of_mem_collar r ha hx₀ t hL hLg hx₀L hyL, (isometry_smul ℍ _).dist_eq]
    have h2ε : 2 * ε = w := mul_div_cancel₀ w two_ne_zero
    simpa only [h2ε] using UpperHalfPlane.dist_fermiCollarShear_le h hε t hxy
  · push Not at hex
    refine ⟨w / 4, by linarith, fun x hx y hy ↦ ?_⟩
    rw [earthquakeMap_eq_const_smul_on_ball r ha hx₀ t hex hx,
      earthquakeMap_eq_const_smul_on_ball r ha hx₀ t hex hy, (isometry_smul ℍ _).dist_eq]
    exact le_mul_of_one_le_left dist_nonneg hK1

/-! ### 4. Nested half-plane separation, coercivity, global homeomorphism & quasi-isometry -/

private lemma liftBefore_iff_leftHalfPlane_ssubset {x : ℍ} {L₁ L₂ : Set ℍ} {h₁ h₂ : PSL(2, ℝ)}
    (hL₁ : Set.range (geodesicLine h₁) = L₁) (hL₂ : Set.range (geodesicLine h₂) = L₂)
    (hx₁ : x ∈ leftHalfPlane h₁) (hx₂ : x ∈ leftHalfPlane h₂) :
    liftBefore x L₁ L₂ ↔ leftHalfPlane h₁ ⊂ leftHalfPlane h₂ := by
  rw [liftBefore_def]
  refine ⟨?_, fun hss ↦ ⟨h₁, h₂, hL₁, hL₂, hx₁, hx₂, hss⟩⟩
  rintro ⟨h₁', h₂', hL₁', hL₂', hx₁', hx₂', hss⟩
  rw [(leftHalfPlane_eq_of_range_eq_and_mem (hL₁.trans hL₁'.symm) hx₁ hx₁').1,
    (leftHalfPlane_eq_of_range_eq_and_mem (hL₂.trans hL₂'.symm) hx₂ hx₂').1]
  exact hss

private lemma prodShear_left_mem {x₀ : ℍ} (t : ℝ) (ls : List (Set ℍ))
    (hax : ∀ L ∈ ls, IsLiftAxis r a L) (hpw : ls.Pairwise (liftBefore x₀))
    {L : Set ℍ} {h : PSL(2, ℝ)} (hLg : Set.range (geodesicLine h) = L)
    (hx₀L : x₀ ∈ leftHalfPlane h) (hbef : ∀ L' ∈ ls, liftBefore x₀ L' L)
    {p : ℍ} (hpL : p ∈ leftHalfPlane h)
    (hpls : ∀ L' ∈ ls, ∀ h' : PSL(2, ℝ),
      Set.range (geodesicLine h') = L' → x₀ ∈ leftHalfPlane h' → p ∈ leftHalfPlane h') :
    p ∈ leftHalfPlane ((ls.map (fun L' ↦ liftShear r a L' x₀ t)).prod * h) := by
  induction ls generalizing p with
  | nil => simpa using hpL
  | cons L₁ tail ih =>
    rw [List.pairwise_cons] at hpw
    have hL₁_bef := hbef L₁ (by simp)
    obtain ⟨h₁, _, hL₁g, _, hx₀₁, _, _⟩ := (liftBefore_def x₀ L₁ L).mp hL₁_bef
    have hL₁_sub_L : leftHalfPlane h₁ ⊆ leftHalfPlane h :=
      ((liftBefore_iff_leftHalfPlane_ssubset hL₁g hLg hx₀₁ hx₀L).mp hL₁_bef).1
    have hp₁ : p ∈ leftHalfPlane h₁ := hpls L₁ (by simp) h₁ hL₁g hx₀₁
    set p' := (twistShear h₁ t)⁻¹ • p
    have hp'₁ : p' ∈ leftHalfPlane h₁ := by
      have hmem : p ∈ twistShear h₁ t • leftHalfPlane h₁ := by
        rwa [twistShear_smul_leftHalfPlane]
      obtain ⟨q, hq, hqp⟩ := hmem
      have : q = p' := by dsimp only [p']; rw [← hqp, inv_smul_smul]
      exact this ▸ hq
    have hih := ih (fun L' hL' ↦ hax L' (by simp [hL'])) hpw.2
      (fun L' hL' ↦ hbef L' (by simp [hL'])) (hL₁_sub_L hp'₁) fun L' hL' h' hL'g hx₀' ↦
        ((liftBefore_iff_leftHalfPlane_ssubset hL₁g hL'g hx₀₁ hx₀').mp (hpw.1 L' hL')).1 hp'₁
    simp only [List.map_cons, List.prod_cons,
      liftShear_eq_twistShear r (hax L₁ (by simp)) hL₁g hx₀₁ t, mul_assoc]
    rw [← smul_leftHalfPlane]
    exact ⟨p', hih, smul_inv_smul _ p⟩

private lemma prodShear_right_mem {x₀ : ℍ} (t : ℝ) (ls : List (Set ℍ))
    (hax : ∀ L ∈ ls, IsLiftAxis r a L) (hpw : ls.Pairwise (liftBefore x₀))
    {L : Set ℍ} {h : PSL(2, ℝ)} (hLg : Set.range (geodesicLine h) = L)
    (hx₀L : x₀ ∈ leftHalfPlane h) (hbef : ∀ L' ∈ ls, liftBefore x₀ L L')
    {q : ℍ} (hqL : q ∈ rightHalfPlane h)
    (hqls : ∀ L' ∈ ls, ∀ h' : PSL(2, ℝ),
      Set.range (geodesicLine h') = L' → x₀ ∈ leftHalfPlane h' → q ∈ rightHalfPlane h') :
    (ls.map (fun L' ↦ liftShear r a L' x₀ t)).prod • q ∈ rightHalfPlane h := by
  induction ls generalizing L h with
  | nil => simpa using hqL
  | cons L₁ tail ih =>
    rw [List.pairwise_cons] at hpw
    have hL_bef := hbef L₁ (by simp)
    obtain ⟨_, h₁, _, hL₁g, _, hx₀₁, _⟩ := (liftBefore_def x₀ L L₁).mp hL_bef
    have hRsub : rightHalfPlane h₁ ⊆ rightHalfPlane h :=
      rightHalfPlane_subset_of_leftHalfPlane_subset
        ((liftBefore_iff_leftHalfPlane_ssubset hLg hL₁g hx₀L hx₀₁).mp hL_bef).1
    have hih := ih (fun L' hL' ↦ hax L' (by simp [hL'])) hpw.2 hL₁g hx₀₁ hpw.1
      (hqls L₁ (by simp) h₁ hL₁g hx₀₁) (fun L' hL' ↦ hqls L' (by simp [hL']))
    simp only [List.map_cons, List.prod_cons,
      liftShear_eq_twistShear r (hax L₁ (by simp)) hL₁g hx₀₁ t, mul_smul]
    exact hRsub (by rw [← twistShear_smul_rightHalfPlane h₁ t]; exact Set.smul_mem_smul_set hih)

private lemma fermiCoord_collar_side_of_ne_lift (ha : IsSimpleElt hg a) {h h' : PSL(2, ℝ)}
    (hL : IsLiftAxis r a (Set.range (geodesicLine h)))
    (hL' : IsLiftAxis r a (Set.range (geodesicLine h')))
    (hne : Set.range (geodesicLine h) ≠ Set.range (geodesicLine h'))
    {u s : ℝ} (hsw : |s| < collarRadius r a) :
    fermiCoord h (u, s) ∈ rightHalfPlane h' ↔ geodesicLine h u ∈ rightHalfPlane h' := by
  let S : Set ℍ := (fun τ ↦ fermiCoord h (u, τ)) '' Set.Icc (min 0 s) (max 0 s)
  have hS_pre : IsPreconnected S :=
    (convex_Icc (min 0 s) (max 0 s)).isPreconnected.image _
      ((fermiCoord h).continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
  have hS_disj : Disjoint S (Set.range (geodesicLine h')) := by
    rw [Set.disjoint_left]
    rintro _ ⟨τ, ⟨hmin, hmax⟩, rfl⟩ hmem
    have hτ_abs : |τ| ≤ |s| := abs_le.mpr
      ⟨le_trans (le_min (by linarith [abs_nonneg s]) (neg_abs_le s)) hmin,
       le_trans hmax (max_le (abs_nonneg s) (le_abs_self s))⟩
    have hdist_le : dist (fermiCoord h (u, τ)) (geodesicLine h u) = |τ| :=
      dist_fermiCoord_geodesicLine_self h u τ
    have hdist_ge := dist_ge_two_mul_collarRadius_of_ne_lift r ha hL' hL hne.symm hmem ⟨u, rfl⟩
    dsimp only at hdist_ge
    linarith [collarRadius_pos r ha.ne_one]
  exact mem_rightHalfPlane_iff_of_isPreconnected hS_pre hS_disj
    ⟨s, ⟨min_le_right 0 s, le_max_right 0 s⟩, rfl⟩
    ⟨0, ⟨min_le_left 0 s, le_max_left 0 s⟩, fermiCoord_zero_snd h u⟩

private lemma separatingLiftsList_prefix_eq (ha : IsSimpleElt hg a) {x₀ z : ℍ}
    {L : Set ℍ} {h : PSL(2, ℝ)} {pref suff : List (Set ℍ)}
    (hsplit : separatingLiftsList r ha x₀ z = pref ++ L :: suff)
    (hLg : Set.range (geodesicLine h) = L)
    (hx₀L : x₀ ∈ leftHalfPlane h) (hzL : z ∈ rightHalfPlane h) :
    separatingLiftsList r ha x₀ (fermiCoord h (0, collarRadius r a / 2)) = pref := by
  have hw := collarRadius_pos r ha.ne_one
  have hε : 0 < collarRadius r a / 2 := half_pos hw
  have hεw : collarRadius r a / 2 < collarRadius r a := half_lt_self hw
  have hpw := pairwise_liftBefore_separatingLiftsList r ha x₀ z
  rw [hsplit, List.pairwise_append, List.pairwise_cons] at hpw
  have hL_sep : L ∈ separatingLifts r a x₀ z :=
    (mem_separatingLiftsList_iff r ha x₀ z L).mp (by rw [hsplit]; simp)
  have hL_ax : IsLiftAxis r a L := by rw [separatingLifts_def] at hL_sep; exact hL_sep.1
  have hL_h : IsLiftAxis r a (Set.range (geodesicLine h)) := hLg ▸ hL_ax
  set z_plus := fermiCoord h (0, collarRadius r a / 2)
  symm
  refine separatingLiftsList_unique r ha hpw.1 fun L' ↦ ?_
  rw [separatingLifts_def]
  constructor
  · intro hL'_pref
    have hL'_sep : L' ∈ separatingLifts r a x₀ z :=
      (mem_separatingLiftsList_iff r ha x₀ z L').mp (by rw [hsplit]; simp [hL'_pref])
    rw [separatingLifts_def] at hL'_sep
    obtain ⟨hL'_ax, h', hL'g, hx₀', _⟩ := hL'_sep
    have hbef : liftBefore x₀ L' L := hpw.2.2 L' hL'_pref L (by simp)
    have hne : L ≠ L' := fun heq ↦ liftBefore_irrefl x₀ L (heq ▸ hbef)
    have hdisj : Disjoint (Set.range (geodesicLine h')) (Set.range (geodesicLine h)) := by
      rw [hL'g, hLg]; exact hL'_ax.disjoint_of_ne ha hL_ax hne.symm
    have hsub := ((liftBefore_iff_leftHalfPlane_ssubset hL'g hLg hx₀' hx₀L).mp hbef).1
    have hzpR : z_plus ∈ rightHalfPlane h' :=
      (fermiCoord_collar_side_of_ne_lift r ha hL_h (hL'g ▸ hL'_ax)
        (by rw [hLg, hL'g]; exact hne) (by rwa [abs_of_pos hε])).mpr
        (range_geodesicLine_subset_rightHalfPlane_of_subset hdisj hsub ⟨0, rfl⟩)
    exact ⟨hL'_ax, h', hL'g, hx₀', hzpR⟩
  · rintro ⟨hL'_ax, h', hL'g, hx₀', hzpR⟩
    have hne : L ≠ L' := by
      rintro rfl
      have hEq := (leftHalfPlane_eq_of_range_eq_and_mem (hLg.trans hL'g.symm) hx₀L hx₀').2
      exact Set.disjoint_left.mp (disjoint_rightHalfPlane_leftHalfPlane h)
        (hEq ▸ hzpR) ((fermiCoord_mem_leftHalfPlane_iff h 0 _).mpr hε)
    have hgeoR : geodesicLine h 0 ∈ rightHalfPlane h' :=
      (fermiCoord_collar_side_of_ne_lift r ha hL_h (hL'g ▸ hL'_ax)
        (by rw [hLg, hL'g]; exact hne) (by rwa [abs_of_pos hε])).mp hzpR
    have hdisj : Disjoint (Set.range (geodesicLine h')) (Set.range (geodesicLine h)) := by
      rw [hL'g, hLg]; exact hL'_ax.disjoint_of_ne ha hL_ax hne.symm
    have hconn : IsPreconnected (Set.range (geodesicLine h)) := by
      simpa only [Set.image_univ] using
        isPreconnected_univ.image _ (isometry_geodesicLine h).continuous.continuousOn
    have hL_sub_R' : Set.range (geodesicLine h) ⊆ rightHalfPlane h' := fun p hp ↦
      (mem_rightHalfPlane_iff_of_isPreconnected hconn hdisj.symm ⟨0, rfl⟩ hp).mp hgeoR
    have hL'subL : leftHalfPlane h' ⊆ leftHalfPlane h := fun p hp ↦
      (mem_leftHalfPlane_iff_of_isPreconnected (isPreconnected_leftHalfPlane h')
        ((disjoint_rightHalfPlane_leftHalfPlane h').symm.mono_right hL_sub_R') hx₀' hp).mp hx₀L
    have hL'_sep : L' ∈ separatingLifts r a x₀ z := by
      rw [separatingLifts_def]
      exact ⟨hL'_ax, h', hL'g, hx₀', rightHalfPlane_subset_of_leftHalfPlane_subset hL'subL hzL⟩
    have hL'_in : L' ∈ pref ++ L :: suff := by
      rw [← hsplit, mem_separatingLiftsList_iff]; exact hL'_sep
    have hbef : liftBefore x₀ L' L := by
      refine (liftBefore_iff_leftHalfPlane_ssubset hL'g hLg hx₀' hx₀L).mpr ⟨hL'subL, fun hle ↦ ?_⟩
      have hclL : geodesicLine h' 0 ∈ closure (leftHalfPlane h) :=
        closure_mono hL'subL (by rw [closure_leftHalfPlane]; exact Or.inr ⟨0, rfl⟩)
      rw [closure_leftHalfPlane] at hclL
      exact Set.disjoint_left.mp (disjoint_leftHalfPlane_range_geodesicLine h')
        (hle (hclL.resolve_right (Set.disjoint_left.mp hdisj ⟨0, rfl⟩))) ⟨0, rfl⟩
    rcases List.mem_append.mp hL'_in with h1 | h2
    · exact h1
    · rcases List.mem_cons.mp h2 with rfl | h3
      · exact absurd hbef (liftBefore_irrefl x₀ L')
      · exact absurd (liftBefore_trans hbef (hpw.2.1.1 L' h3)) (liftBefore_irrefl x₀ L')

/-- **Nested half-plane separation**: for `z ∉ liftAxesSet r a` and any lift
`L ∈ separatingLifts r a x₀ z` oriented by `h` with `x₀ ∈ leftHalfPlane h` and
`z ∈ rightHalfPlane h`, the shifted lift `g_L • L` (where
`g_L = earthquakeCocycle r ha t x₀ (fermiCoord h (0, collarRadius r a / 2))`) separates `x₀`
(on its left half-plane) from both the raw image `earthquakeCocycle r ha t x₀ z • z` and the
collar-smoothed image `earthquakeMap r ha hx₀ t z` (on its right half-plane). -/
theorem earthquakeMap_mem_rightHalfPlane_of_mem_separating (ha : IsSimpleElt hg a) {x₀ : ℍ}
    (hx₀ : x₀ ∉ liftAxesSet r a) (t : ℝ) {z : ℍ} (hz : z ∉ liftAxesSet r a) {L : Set ℍ}
    (hL_sep : L ∈ separatingLifts r a x₀ z) {h : PSL(2, ℝ)}
    (hLg : Set.range (geodesicLine h) = L)
    (hx₀L : x₀ ∈ leftHalfPlane h) (hzL : z ∈ rightHalfPlane h) :
    x₀ ∈ leftHalfPlane (earthquakeCocycle r ha t x₀ (fermiCoord h (0, collarRadius r a / 2)) * h) ∧
      earthquakeCocycle r ha t x₀ z • z ∈
        rightHalfPlane
          (earthquakeCocycle r ha t x₀ (fermiCoord h (0, collarRadius r a / 2)) * h) ∧
      earthquakeMap r ha hx₀ t z ∈
        rightHalfPlane
          (earthquakeCocycle r ha t x₀ (fermiCoord h (0, collarRadius r a / 2)) * h) := by
  obtain ⟨pref, suff, hsplit⟩ := List.append_of_mem
    ((mem_separatingLiftsList_iff r ha x₀ z L).mpr hL_sep)
  have hpw := pairwise_liftBefore_separatingLiftsList r ha x₀ z
  rw [hsplit, List.pairwise_append, List.pairwise_cons] at hpw
  have hpref_eq := separatingLiftsList_prefix_eq r ha hsplit hLg hx₀L hzL
  set gL := earthquakeCocycle r ha t x₀ (fermiCoord h (0, collarRadius r a / 2))
  have hgL_eq : gL = (pref.map (fun L' ↦ liftShear r a L' x₀ t)).prod := by
    dsimp only [gL]; rw [earthquakeCocycle_def, hpref_eq]
  have hL_ax : IsLiftAxis r a L := by rw [separatingLifts_def] at hL_sep; exact hL_sep.1
  have hcoc_eq : earthquakeCocycle r ha t x₀ z =
      gL * (twistShear h t * (suff.map (fun L' ↦ liftShear r a L' x₀ t)).prod) := by
    rw [earthquakeCocycle_def, hsplit, List.map_append, List.prod_append, List.map_cons,
      List.prod_cons, ← hgL_eq, liftShear_eq_twistShear r hL_ax hLg hx₀L t]
  have hax_mem : ∀ L' ∈ separatingLiftsList r ha x₀ z, IsLiftAxis r a L' := fun L' hL' ↦ by
    have hsep := (mem_separatingLiftsList_iff r ha x₀ z L').mp hL'
    rw [separatingLifts_def] at hsep; exact hsep.1
  have hax_pref : ∀ L' ∈ pref, IsLiftAxis r a L' := fun L' hL' ↦
    hax_mem L' (by rw [hsplit]; simp [hL'])
  have hax_suff : ∀ L' ∈ suff, IsLiftAxis r a L' := fun L' hL' ↦
    hax_mem L' (by rw [hsplit]; simp [hL'])
  have hx₀_left : x₀ ∈ leftHalfPlane (gL * h) := by
    rw [hgL_eq]
    exact prodShear_left_mem r t pref hax_pref hpw.1 hLg hx₀L
      (fun L' hL' ↦ hpw.2.2 L' hL' L (by simp)) hx₀L (fun _ _ _ _ hx₀' ↦ hx₀')
  have hright_of_same_region : ∀ q ∈ complementaryRegion r a z,
      earthquakeCocycle r ha t x₀ z • q ∈ rightHalfPlane (gL * h) := by
    intro q hq
    have hq_same : ∀ {L' : Set ℍ} {h' : PSL(2, ℝ)},
        IsLiftAxis r a L' → Set.range (geodesicLine h') = L' →
        z ∈ rightHalfPlane h' → q ∈ rightHalfPlane h' := fun {L' h'} hL'ax hL'g hzR' ↦ by
      have hdisj : Disjoint (complementaryRegion r a z) (Set.range (geodesicLine h')) :=
        Set.disjoint_left.mpr fun p hp hpg ↦ complementaryRegion_subset_compl r a z hp
          (mem_liftAxesSet_iff_exists_isLiftAxis.mpr ⟨_, hL'ax, hL'g ▸ hpg⟩)
      exact (mem_rightHalfPlane_iff_of_isPreconnected
        (isConnected_complementaryRegion r a hz).isPreconnected hdisj
        (mem_complementaryRegion_self hz) hq).mp hzR'
    have hq_suff : ∀ L' ∈ suff, ∀ h' : PSL(2, ℝ),
        Set.range (geodesicLine h') = L' → x₀ ∈ leftHalfPlane h' → q ∈ rightHalfPlane h' := by
      intro L' hL' h' hL'g hx₀'
      have hsep := (mem_separatingLiftsList_iff r ha x₀ z L').mp (by rw [hsplit]; simp [hL'])
      rw [separatingLifts_def] at hsep
      obtain ⟨hL'ax, h'', hL''g, hx₀'', hzR''⟩ := hsep
      exact hq_same hL'ax hL'g
        ((leftHalfPlane_eq_of_range_eq_and_mem (hL'g.trans hL''g.symm) hx₀' hx₀'').2 ▸ hzR'')
    have hqsuff_mem := prodShear_right_mem r t suff hax_suff hpw.2.1.2 hLg hx₀L hpw.2.1.1
      (hq_same hL_ax hLg hzL) hq_suff
    rw [hcoc_eq, mul_smul, mul_smul, ← smul_rightHalfPlane]
    refine Set.smul_mem_smul_set ?_
    rw [← twistShear_smul_rightHalfPlane h t]; exact Set.smul_mem_smul_set hqsuff_mem
  refine ⟨hx₀_left, hright_of_same_region z (mem_complementaryRegion_self hz), ?_⟩
  by_cases hex : ∃ Lz : Set ℍ, IsLiftAxis r a Lz ∧ Metric.infDist z Lz < collarRadius r a
  · obtain ⟨Lz, hLz, hzLz⟩ := hex
    obtain ⟨hz_g, hLzg, hx₀Lz⟩ := exists_oriented_of_isLiftAxis r hx₀ hLz
    have hLz_h : IsLiftAxis r a (Set.range (geodesicLine hz_g)) := hLzg ▸ hLz
    rw [earthquakeMap_eq_of_mem_collar r ha hx₀ t hLz hLzg hx₀Lz hzLz]
    set wz := UpperHalfPlane.fermiCollarShear hz_g (collarRadius r a / 2) t z
    have hwz_inf : Metric.infDist wz (Set.range (geodesicLine hz_g)) < collarRadius r a := by
      rw [UpperHalfPlane.infDist_fermiCollarShear, hLzg]; exact hzLz
    rcases halfPlane_partition hz_g z with hzR | hzG | hzL'
    · set wz' := (twistShear hz_g t)⁻¹ • wz
      have hwz'_R : wz' ∈ rightHalfPlane hz_g := by
        have hwzR : wz ∈ rightHalfPlane hz_g :=
          (UpperHalfPlane.fermiCollarShear_mem_rightHalfPlane_iff hz_g
            (collarRadius r a / 2) t z).mpr hzR
        dsimp only [wz']; rw [twistShear_inv, ← twistShear_smul_rightHalfPlane hz_g (-t)]
        exact Set.smul_mem_smul_set hwzR
      have hwz'_inf : Metric.infDist wz' (Set.range (geodesicLine hz_g)) < collarRadius r a := by
        dsimp only [wz']
        have hEq : (twistShear hz_g t)⁻¹ • Set.range (geodesicLine hz_g) =
            Set.range (geodesicLine hz_g) := by
          rw [twistShear_inv, twistShear_smul_range_geodesicLine]
        rw [← hEq, infDist_smul_set]; exact hwz_inf
      have hz_reg := mem_complementaryRegion_of_collar_right r ha hLz_h (hLzg.symm ▸ hzLz) hzR
      have hwz'_reg : wz' ∈ complementaryRegion r a z := by
        rw [complementaryRegion_eq_of_mem hz_reg]
        exact mem_complementaryRegion_of_collar_right r ha hLz_h hwz'_inf hwz'_R
      have hcoc_z : earthquakeCocycle r ha t x₀ (fermiCoord hz_g (0, collarRadius r a / 2)) =
          earthquakeCocycle r ha t x₀ z * (twistShear hz_g t)⁻¹ := by
        rw [earthquakeCocycle_eq_of_mem_complementaryRegion r ha t
          (mem_complementaryRegion_self hx₀) hz_reg,
          earthquakeCocycle_halfCollar_cross r ha hx₀ t hLz_h, mul_inv_cancel_right]
      rw [hcoc_z, mul_smul]
      exact hright_of_same_region wz' hwz'_reg
    · exact absurd (mem_liftAxesSet_iff_exists_isLiftAxis.mpr ⟨Lz, hLz, hLzg ▸ hzG⟩) hz
    · have hz_reg := mem_complementaryRegion_of_collar_left r ha hLz_h (hLzg.symm ▸ hzLz) hzL'
      have hwz_reg : wz ∈ complementaryRegion r a z := by
        rw [complementaryRegion_eq_of_mem hz_reg]
        exact mem_complementaryRegion_of_collar_left r ha hLz_h hwz_inf
          ((UpperHalfPlane.fermiCollarShear_mem_leftHalfPlane_iff hz_g
            (collarRadius r a / 2) t z).mpr hzL')
      rw [← earthquakeCocycle_eq_of_mem_complementaryRegion r ha t
        (mem_complementaryRegion_self hx₀) hz_reg]
      exact hright_of_same_region wz hwz_reg
  · push Not at hex
    rw [earthquakeMap_eq_of_not_mem_collar r ha hx₀ t hex]
    exact hright_of_same_region z (mem_complementaryRegion_self hz)

private lemma geodesicLine_cross_lt_of_mem_right {γ_g h₁ h₂ : PSL(2, ℝ)} {s₁ s₂ : ℝ}
    (h0L₁ : geodesicLine γ_g 0 ∈ leftHalfPlane h₁) (hs₁_nn : 0 ≤ s₁)
    (hs₁ : geodesicLine γ_g s₁ ∈ Set.range (geodesicLine h₁))
    (hs₂ : geodesicLine γ_g s₂ ∈ Set.range (geodesicLine h₂))
    (hsub : Set.range (geodesicLine h₂) ⊆ rightHalfPlane h₁) :
    s₁ < s₂ := by
  have huniq : ∀ s : ℝ, geodesicLine γ_g s ∈ Set.range (geodesicLine h₁) → s = s₁ := by
    intro s hs; by_contra hne
    have hrange := range_geodesicLine_eq_of_mem
      (fun heq ↦ hne (geodesicLine_injective γ_g heq)) ⟨s, rfl⟩ ⟨s₁, rfl⟩ hs hs₁
    exact Set.disjoint_left.mp (disjoint_leftHalfPlane_range_geodesicLine h₁) h0L₁
      (hrange ▸ ⟨0, rfl⟩)
  have hs₁_pos : 0 < s₁ := lt_of_le_of_ne hs₁_nn fun h0 ↦
    Set.disjoint_left.mp (disjoint_leftHalfPlane_range_geodesicLine h₁) h0L₁ (h0 ▸ hs₁)
  by_contra hle; push Not at hle
  rcases lt_or_eq_of_le hle with hlt | rfl
  · have hdisj : Disjoint (geodesicLine γ_g '' Set.Iio s₁) (Set.range (geodesicLine h₁)) := by
      rw [Set.disjoint_left]; rintro _ ⟨s, hs, rfl⟩ hmem; exact ne_of_lt hs (huniq s hmem)
    have hpre : IsPreconnected (geodesicLine γ_g '' Set.Iio s₁) :=
      (convex_Iio s₁).isPreconnected.image _ (isometry_geodesicLine γ_g).continuous.continuousOn
    have hs₂L := (mem_leftHalfPlane_iff_of_isPreconnected hpre hdisj
      ⟨0, hs₁_pos, rfl⟩ ⟨s₂, hlt, rfl⟩).mp h0L₁
    exact Set.disjoint_left.mp (disjoint_rightHalfPlane_leftHalfPlane h₁) (hsub hs₂) hs₂L
  · exact Set.disjoint_left.mp (disjoint_rightHalfPlane_range_geodesicLine h₁) (hsub hs₂) hs₁

private lemma dist_le_coercive_of_notMem (ha : IsSimpleElt hg a) {x₀ : ℍ}
    (hx₀ : x₀ ∉ liftAxesSet r a) (t : ℝ) {z : ℍ} (hz : z ∉ liftAxesSet r a) :
    dist x₀ z ≤ (1 + |t| / (2 * collarRadius r a)) * dist x₀ (earthquakeMap r ha hx₀ t z) +
      |t| * (1 + Real.cosh (collarRadius r a / 2)) := by
  set w := collarRadius r a
  have hw : 0 < w := collarRadius_pos r ha.ne_one
  set y_sm := earthquakeMap r ha hx₀ t z
  set y_raw := earthquakeCocycle r ha t x₀ z • z
  set D := dist x₀ y_sm
  have hraw : dist y_sm y_raw ≤ |t| * Real.cosh (w / 2) :=
    dist_earthquakeMap_raw_le r ha hx₀ t hz
  set ls := separatingLiftsList r ha x₀ z
  set k := ls.length
  by_cases hk : k = 0
  · have hnil : ls = [] := List.eq_nil_of_length_eq_zero hk
    have hcoc1 : earthquakeCocycle r ha t x₀ z = 1 := by
      rw [earthquakeCocycle_def]; change (ls.map _).prod = 1; rw [hnil]; simp
    have hyz : y_raw = z := by simp [y_raw, hcoc1]
    have htri : dist x₀ z ≤ D + dist y_sm y_raw := by rw [← hyz]; exact dist_triangle x₀ y_sm y_raw
    have hnn1 : 0 ≤ |t| / (2 * w) * D :=
      mul_nonneg (div_nonneg (abs_nonneg t) (by linarith)) dist_nonneg
    linarith [abs_nonneg t]
  · have hk_pos : 0 < k := Nat.pos_of_ne_zero hk
    have hsep_i : ∀ i : Fin k, ls[i.val] ∈ separatingLifts r a x₀ z := fun i ↦
      (mem_separatingLiftsList_iff r ha x₀ z _).mp (List.getElem_mem i.isLt)
    have hsep_i' : ∀ i : Fin k, IsLiftAxis r a ls[i.val] ∧
        ∃ h : PSL(2, ℝ), Set.range (geodesicLine h) = ls[i.val] ∧
          x₀ ∈ leftHalfPlane h ∧ z ∈ rightHalfPlane h := fun i ↦ by
      have h := hsep_i i; rw [separatingLifts_def] at h; exact h
    have hpw : ls.Pairwise (liftBefore x₀) := pairwise_liftBefore_separatingLiftsList r ha x₀ z
    let hi : Fin k → PSL(2, ℝ) := fun i ↦ (hsep_i' i).2.choose
    have hi_spec : ∀ i : Fin k, Set.range (geodesicLine (hi i)) = ls[i.val] ∧
        x₀ ∈ leftHalfPlane (hi i) ∧ z ∈ rightHalfPlane (hi i) :=
      fun i ↦ (hsep_i' i).2.choose_spec
    let gi : Fin (k + 1) → PSL(2, ℝ) := fun i ↦
      ((ls.take i.val).map (fun L ↦ liftShear r a L x₀ t)).prod
    have hgi_zero : gi ⟨0, by omega⟩ = 1 := by simp [gi]
    have hgi_last : gi ⟨k, by omega⟩ = earthquakeCocycle r ha t x₀ z := by
      rw [earthquakeCocycle_def]; dsimp only [gi]; rw [List.take_length]
    have hgi_succ : ∀ i : Fin k,
        gi ⟨i.val + 1, by omega⟩ = gi ⟨i.val, by omega⟩ * twistShear (hi i) t := fun i ↦ by
      simp only [gi, List.take_succ_eq_append_getElem i.isLt, List.map_append, List.prod_append,
        List.map_singleton, List.prod_singleton]
      rw [liftShear_eq_twistShear r (hsep_i' i).1 (hi_spec i).1 (hi_spec i).2.1 t]
    have hgi_eq_cocycle : ∀ i : Fin k,
        gi ⟨i.val, by omega⟩ = earthquakeCocycle r ha t x₀ (fermiCoord (hi i) (0, w / 2)) :=
          fun i ↦ by
      have hsplit : separatingLiftsList r ha x₀ z =
        ls.take i.val ++ ls[i.val] :: ls.drop (i.val + 1) := by
        change ls = _
        have hdrop : ls[i.val] :: ls.drop (i.val + 1) = ls.drop i.val := by
          refine List.ext_getElem (by simp) fun j hj₁ hj₂ ↦ ?_
          cases j with
          | zero => simp
          | succ j => simp only [List.getElem_cons_succ, List.getElem_drop]; congr 1; omega
        rw [hdrop, List.take_append_drop]
      rw [earthquakeCocycle_def,
        separatingLiftsList_prefix_eq r ha hsplit (hi_spec i).1 (hi_spec i).2.1 (hi_spec i).2.2]
    have hsep_map : ∀ i : Fin k,
        x₀ ∈ leftHalfPlane (gi ⟨i.val, by omega⟩ * hi i) ∧
        y_sm ∈ rightHalfPlane (gi ⟨i.val, by omega⟩ * hi i) := fun i ↦ by
      have h3 := earthquakeMap_mem_rightHalfPlane_of_mem_separating r ha hx₀ t hz
        (hsep_i i) (hi_spec i).1 (hi_spec i).2.1 (hi_spec i).2.2
      rw [← hgi_eq_cocycle i] at h3; exact ⟨h3.1, h3.2.2⟩
    set γ_g := geodesicBetween x₀ y_sm
    have hcross_ex : ∀ i : Fin k, ∃ s ∈ Set.Icc 0 D,
        geodesicLine γ_g s ∈ Set.range (geodesicLine (gi ⟨i.val, by omega⟩ * hi i)) := fun i ↦
      exists_inter_path_of_opposite_sides dist_nonneg
        (isometry_geodesicLine γ_g).continuous.continuousOn
        (by rw [geodesicLine_geodesicBetween_zero]; exact (hsep_map i).1)
        (by rw [geodesicLine_geodesicBetween_dist]; exact (hsep_map i).2)
    let si : Fin k → ℝ := fun i ↦ (hcross_ex i).choose
    have hsi_Icc : ∀ i : Fin k, si i ∈ Set.Icc 0 D := fun i ↦ (hcross_ex i).choose_spec.1
    have hsi_mem : ∀ i : Fin k,
        geodesicLine γ_g (si i) ∈ Set.range (geodesicLine (gi ⟨i.val, by omega⟩ * hi i)) :=
      fun i ↦ (hcross_ex i).choose_spec.2
    have hstep_ge : ∀ i : ℕ, (hi_lt : i + 1 < k) →
        2 * w ≤ si ⟨i + 1, hi_lt⟩ - si ⟨i, by omega⟩ := by
      intro i hi_lt
      let i0 : Fin k := ⟨i, by omega⟩
      let i1 : Fin k := ⟨i + 1, hi_lt⟩
      have hbef : liftBefore x₀ ls[i] ls[i + 1] :=
        List.pairwise_iff_getElem.mp hpw i (i + 1) (by omega) hi_lt (by omega)
      have hne : ls[i] ≠ ls[i + 1] := fun heq ↦
        liftBefore_irrefl x₀ ls[i + 1] (heq ▸ hbef)
      have hdisj : Disjoint (Set.range (geodesicLine (hi i0)))
          (Set.range (geodesicLine (hi i1))) := by
        rw [(hi_spec i0).1, (hi_spec i1).1]
        exact (hsep_i' i0).1.disjoint_of_ne ha (hsep_i' i1).1 hne
      have hRsub := range_geodesicLine_subset_rightHalfPlane_of_subset hdisj
        ((liftBefore_iff_leftHalfPlane_ssubset (hi_spec i0).1 (hi_spec i1).1
          (hi_spec i0).2.1 (hi_spec i1).2.1).mp hbef).1
      have hM_sub : Set.range (geodesicLine (gi ⟨i + 1, by omega⟩ * hi i1)) ⊆
          rightHalfPlane (gi ⟨i, by omega⟩ * hi i0) := by
        rw [hgi_succ i0, ← smul_range_geodesicLine, ← smul_rightHalfPlane]
        rintro _ ⟨q, hq, rfl⟩; dsimp only; rw [mul_smul]
        refine Set.smul_mem_smul_set ?_
        rw [← twistShear_smul_rightHalfPlane (hi i0) t]
        exact Set.smul_mem_smul_set (hRsub hq)
      have hlt : si i0 < si i1 := geodesicLine_cross_lt_of_mem_right
        (by rw [geodesicLine_geodesicBetween_zero]; exact (hsep_map i0).1)
        (hsi_Icc i0).1 (hsi_mem i0) (hsi_mem i1) hM_sub
      have hp0_in : (gi ⟨i + 1, by omega⟩)⁻¹ • geodesicLine γ_g (si i0) ∈ ls[i] := by
        rw [hgi_succ i0, mul_inv_rev, mul_smul, ← (hi_spec i0).1,
          twistShear_inv, ← twistShear_smul_range_geodesicLine (hi i0) (-t)]
        refine Set.smul_mem_smul_set ?_
        have hmem := hsi_mem i0; rw [← smul_range_geodesicLine] at hmem
        obtain ⟨q, hq, hqeq⟩ := hmem; rw [← hqeq, inv_smul_smul]; exact hq
      have hp1_in : (gi ⟨i + 1, by omega⟩)⁻¹ • geodesicLine γ_g (si i1) ∈ ls[i + 1] := by
        have hmem := hsi_mem i1; rw [← smul_range_geodesicLine] at hmem
        obtain ⟨q, hq, hqeq⟩ := hmem
        rw [← (hi_spec i1).1, ← hqeq, inv_smul_smul]; exact hq
      have hdist_ge := dist_ge_two_mul_collarRadius_of_ne_lift r ha (hsep_i' i0).1 (hsep_i' i1).1
        hne hp0_in hp1_in
      rwa [(isometry_smul ℍ _).dist_eq, dist_geodesicLine, abs_sub_comm,
        abs_of_pos (sub_pos.mpr hlt)] at hdist_ge
    have hk_bound : ((k : ℝ) - 1) * (2 * w) ≤ si ⟨k - 1, by omega⟩ - si ⟨0, hk_pos⟩ := by
      suffices h : ∀ m : ℕ, (hm : m < k) → (m : ℝ) * (2 * w) ≤ si ⟨m, hm⟩ - si ⟨0, hk_pos⟩ by
        have h1 := h (k - 1) (by omega); rwa [Nat.cast_sub hk_pos, Nat.cast_one] at h1
      intro m hm
      induction m with
      | zero => simp
      | succ m ih => have h1 := ih (by omega); have h2 := hstep_ge m hm; push_cast; linarith
    have hk_le : (k : ℝ) ≤ 1 + D / (2 * w) := by
      have h1 : ((k : ℝ) - 1) * (2 * w) ≤ D :=
        le_trans hk_bound (by linarith [(hsi_Icc ⟨k - 1, by omega⟩).2, (hsi_Icc ⟨0, hk_pos⟩).1])
      linarith [(le_div_iff₀ (by linarith)).mpr h1]
    have htele : ∀ m : ℕ, (hm : m < k) →
        dist x₀ ((gi ⟨m + 1, by omega⟩)⁻¹ • geodesicLine γ_g (si ⟨m, hm⟩)) ≤
          si ⟨m, hm⟩ + ((m : ℝ) + 1) * |t| := by
      intro m hm
      induction m with
      | zero =>
        let i0 : Fin k := ⟨0, hk_pos⟩
        set p0 := geodesicLine γ_g (si i0)
        have hp0_mem : p0 ∈ Set.range (geodesicLine (hi i0)) := by
          have hmem := hsi_mem i0; rwa [hgi_zero, one_mul] at hmem
        obtain ⟨u, hu⟩ := hp0_mem
        have hjump : dist p0 ((gi ⟨1, by omega⟩)⁻¹ • p0) = |t| := by
          rw [hgi_succ i0, hgi_zero, one_mul, twistShear_inv, ← hu,
            twistShear_smul_geodesicLine, dist_geodesicLine, show u - (-t + u) = t by ring]
        have hx0p0 : dist x₀ p0 = si i0 := by
          rw [show x₀ = geodesicLine γ_g 0 from (geodesicLine_geodesicBetween_zero x₀ y_sm).symm,
            dist_geodesicLine, zero_sub, abs_neg, abs_of_nonneg (hsi_Icc i0).1]
        have htri := dist_triangle x₀ p0 ((gi ⟨1, by omega⟩)⁻¹ • p0)
        simp only [Nat.cast_zero, zero_add, one_mul]; linarith
      | succ m ih =>
        have hm' : m < k := by omega
        let im : Fin k := ⟨m, hm'⟩
        let im1 : Fin k := ⟨m + 1, hm⟩
        set pm := geodesicLine γ_g (si im)
        set pm1 := geodesicLine γ_g (si im1)
        have hstep1 : dist ((gi ⟨m + 1, by omega⟩)⁻¹ • pm) ((gi ⟨m + 1, by omega⟩)⁻¹ • pm1) =
            si im1 - si im := by
          rw [(isometry_smul ℍ _).dist_eq, dist_geodesicLine, abs_sub_comm,
            abs_of_nonneg (sub_nonneg.mpr (by linarith [hstep_ge m hm]))]
        have hpm1_in : (gi ⟨m + 1, by omega⟩)⁻¹ • pm1 ∈ Set.range (geodesicLine (hi im1)) := by
          have hmem := hsi_mem im1; rw [← smul_range_geodesicLine] at hmem
          obtain ⟨q, hq, hqeq⟩ := hmem
          dsimp only [pm1]; rw [← hqeq, inv_smul_smul]; exact hq
        obtain ⟨u, hu⟩ := hpm1_in
        have hjump : dist ((gi ⟨m + 1, by omega⟩)⁻¹ • pm1) ((gi ⟨m + 2, by omega⟩)⁻¹ • pm1) =
            |t| := by
          rw [hgi_succ im1, mul_inv_rev, mul_smul, twistShear_inv, ← hu,
            twistShear_smul_geodesicLine, dist_geodesicLine, show u - (-t + u) = t by ring]
        have htri1 := dist_triangle x₀ ((gi ⟨m + 1, by omega⟩)⁻¹ • pm)
          ((gi ⟨m + 1, by omega⟩)⁻¹ • pm1)
        have htri2 := dist_triangle x₀ ((gi ⟨m + 1, by omega⟩)⁻¹ • pm1)
          ((gi ⟨m + 2, by omega⟩)⁻¹ • pm1)
        have hih := ih hm'; push_cast; linarith
    have htele_last := htele (k - 1) (by omega)
    have hcast_k : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
      rw [Nat.cast_sub hk_pos, Nat.cast_one]; ring
    rw [hcast_k] at htele_last
    let ilast : Fin k := ⟨k - 1, by omega⟩
    set plast := geodesicLine γ_g (si ilast)
    have hgi_fin : gi ⟨k - 1 + 1, by omega⟩ = earthquakeCocycle r ha t x₀ z := by
      convert hgi_last using 2; exact Fin.ext (Nat.sub_add_cancel hk_pos)
    rw [hgi_fin] at htele_last
    have htail : dist ((earthquakeCocycle r ha t x₀ z)⁻¹ • plast) z ≤
        (D - si ilast) + |t| * Real.cosh (w / 2) := by
      have h1 : dist ((earthquakeCocycle r ha t x₀ z)⁻¹ • plast) z = dist plast y_raw := by
        rw [← (isometry_smul ℍ (earthquakeCocycle r ha t x₀ z)).dist_eq, smul_inv_smul]
      have h2 : dist plast y_sm = D - si ilast := by
        rw [show y_sm = geodesicLine γ_g D from (geodesicLine_geodesicBetween_dist x₀ y_sm).symm,
          dist_geodesicLine, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hsi_Icc ilast).2)]
      linarith [dist_triangle plast y_sm y_raw]
    have htri_all := dist_triangle x₀ ((earthquakeCocycle r ha t x₀ z)⁻¹ • plast) z
    have hkt : (k : ℝ) * |t| ≤ (1 + D / (2 * w)) * |t| :=
      mul_le_mul_of_nonneg_right hk_le (abs_nonneg t)
    have hring : D + (1 + D / (2 * w)) * |t| + |t| * Real.cosh (w / 2) =
        (1 + |t| / (2 * w)) * D + |t| * (1 + Real.cosh (w / 2)) := by ring
    linarith

/-- **Linear coercivity**: for every `z : ℍ`,
`dist x₀ z ≤ (1 + |t| / (2 * collarRadius r a)) * dist x₀ (earthquakeMap r ha hx₀ t z) + |t| * (1 +
  Real.cosh (collarRadius r a / 2))`. -/
theorem dist_le_coercive_earthquakeMap (ha : IsSimpleElt hg a) {x₀ : ℍ}
    (hx₀ : x₀ ∉ liftAxesSet r a) (t : ℝ) (z : ℍ) :
    dist x₀ z ≤ (1 + |t| / (2 * collarRadius r a)) * dist x₀ (earthquakeMap r ha hx₀ t z) +
      |t| * (1 + Real.cosh (collarRadius r a / 2)) := by
  by_cases hz : z ∉ liftAxesSet r a
  · exact dist_le_coercive_of_notMem r ha hx₀ t hz
  · push Not at hz
    obtain ⟨L, hL, hzL⟩ := mem_liftAxesSet_iff_exists_isLiftAxis.mp hz
    obtain ⟨h, hLg⟩ := hL.exists_geodesicLine
    obtain ⟨u, hu⟩ := hLg.symm ▸ hzL
    set w := collarRadius r a
    have hw : 0 < w := collarRadius_pos r ha.ne_one
    let zn : ℕ → ℍ := fun n ↦ fermiCoord h (u, w / ((n : ℝ) + 2))
    have hzn_notMem : ∀ n : ℕ, zn n ∉ liftAxesSet r a := fun n ↦ by
      have hn_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hs_pos : 0 < w / ((n : ℝ) + 2) := div_pos hw hn_pos
      have hs_lt : w / ((n : ℝ) + 2) < w := by rw [div_lt_iff₀ hn_pos]; nlinarith
      exact notMem_liftAxesSet_of_fermiCoord r ha (hLg ▸ hL) (by rwa [abs_of_pos hs_pos])
        (by rwa [abs_of_pos hs_pos])
    have hzn_tendsto : Filter.Tendsto zn Filter.atTop (nhds z) := by
      have hseq : Filter.Tendsto (fun n : ℕ ↦ w / ((n : ℝ) + 2)) Filter.atTop (nhds (0 : ℝ)) :=
        tendsto_const_nhds.div_atTop
          (Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
      have hcont := (fermiCoord h).continuous.tendsto (u, 0)
      rw [fermiCoord_zero_snd, hu] at hcont
      exact hcont.comp (tendsto_const_nhds.prodMk_nhds hseq)
    have hcont_f : Continuous (earthquakeMap r ha hx₀ t) :=
      (isLocalHomeomorph_earthquakeMap r ha hx₀ t).continuous
    have hlhs : Filter.Tendsto (fun n ↦ dist x₀ (zn n)) Filter.atTop (nhds (dist x₀ z)) :=
      (continuous_const.dist continuous_id).continuousAt.tendsto.comp hzn_tendsto
    have hrhs : Filter.Tendsto
        (fun n ↦ (1 + |t| / (2 * w)) * dist x₀ (earthquakeMap r ha hx₀ t (zn n)) +
          |t| * (1 + Real.cosh (w / 2)))
        Filter.atTop
        (nhds ((1 + |t| / (2 * w)) * dist x₀ (earthquakeMap r ha hx₀ t z) +
          |t| * (1 + Real.cosh (w / 2)))) :=
      ((continuous_const.mul (continuous_const.dist hcont_f)).add
        continuous_const).continuousAt.tendsto.comp hzn_tendsto
    exact le_of_tendsto_of_tendsto hlhs hrhs
      (Filter.Eventually.of_forall fun n ↦ dist_le_coercive_of_notMem r ha hx₀ t (hzn_notMem n))

/-- The collar-smoothed earthquake map is a proper map `ℍ → ℍ`. -/
theorem isProperMap_earthquakeMap (ha : IsSimpleElt hg a) {x₀ : ℍ} (hx₀ : x₀ ∉ liftAxesSet r a)
    (t : ℝ) : IsProperMap (earthquakeMap r ha hx₀ t) := by
  have hcont : Continuous (earthquakeMap r ha hx₀ t) :=
    (isLocalHomeomorph_earthquakeMap r ha hx₀ t).continuous
  rw [isProperMap_iff_isCompact_preimage]
  refine ⟨hcont, fun K hK ↦ ?_⟩
  obtain ⟨R, hKR⟩ := hK.isBounded.subset_closedBall x₀
  set w := collarRadius r a
  have hw : 0 < w := collarRadius_pos r ha.ne_one
  set R' := (1 + |t| / (2 * w)) * max R 0 + |t| * (1 + Real.cosh (w / 2))
  have hsub : earthquakeMap r ha hx₀ t ⁻¹' K ⊆ Metric.closedBall x₀ R' := fun z hz ↦ by
    have hdistK : dist x₀ (earthquakeMap r ha hx₀ t z) ≤ max R 0 := by
      rw [dist_comm]; exact le_trans (Metric.mem_closedBall.mp (hKR hz)) (le_max_left R 0)
    have hcoef : 0 ≤ 1 + |t| / (2 * w) := by
      have : 0 ≤ |t| / (2 * w) := div_nonneg (abs_nonneg t) (by linarith)
      linarith
    have hle := dist_le_coercive_earthquakeMap r ha hx₀ t z
    rw [Metric.mem_closedBall, dist_comm]; nlinarith
  exact (isCompact_closedBall x₀ R').of_isClosed_subset (hK.isClosed.preimage hcont) hsub

/-- The global homeomorphism `ℍ ≃ₜ ℍ` induced by the collar-smoothed earthquake map. -/
def earthquakeHomeomorph (ha : IsSimpleElt hg a) {x₀ : ℍ} (hx₀ : x₀ ∉ liftAxesSet r a)
    (t : ℝ) : ℍ ≃ₜ ℍ :=
  TauCeti.UpperHalfPlane.homeomorphOfIsLocalHomeomorphOfIsProperMap
    (isLocalHomeomorph_earthquakeMap r ha hx₀ t)
    (isProperMap_earthquakeMap r ha hx₀ t)

/-- Evaluation of `earthquakeHomeomorph` agrees with `earthquakeMap`. -/
@[simp]
theorem earthquakeHomeomorph_apply (ha : IsSimpleElt hg a) {x₀ : ℍ} (hx₀ : x₀ ∉ liftAxesSet r a)
    (t : ℝ) (z : ℍ) : earthquakeHomeomorph r ha hx₀ t z = earthquakeMap r ha hx₀ t z :=
  TauCeti.UpperHalfPlane.homeomorphOfIsLocalHomeomorphOfIsProperMap_apply _ _ z

/-- `(r, earthquakeRep)`-equivariance of `earthquakeHomeomorph`. -/
theorem earthquakeHomeomorph_smul (ha : IsSimpleElt hg a) {x₀ : ℍ} (hx₀ : x₀ ∉ liftAxesSet r a)
    (t : ℝ) (b : Orientable g 0) (z : ℍ) :
    earthquakeHomeomorph r ha hx₀ t (r.val b • z) =
      earthquakeRep r ha hx₀ t b • earthquakeHomeomorph r ha hx₀ t z := by
  simp only [earthquakeHomeomorph_apply]; exact earthquakeMap_smul r ha hx₀ t b z

/-- Global Lipschitz bound for `(earthquakeHomeomorph r ha hx₀ t).symm` with the same constant
`1 + |t| * Real.cosh (collarRadius r a / 2) / collarRadius r a`. -/
theorem dist_earthquakeHomeomorph_symm_le (ha : IsSimpleElt hg a) {x₀ : ℍ}
    (hx₀ : x₀ ∉ liftAxesSet r a) (t : ℝ) (p q : ℍ) :
    dist ((earthquakeHomeomorph r ha hx₀ t).symm p)
        ((earthquakeHomeomorph r ha hx₀ t).symm q) ≤
      (1 + |t| * Real.cosh (collarRadius r a / 2) / collarRadius r a) * dist p q := by
  set w := collarRadius r a
  set ε := w / 2
  set K := 1 + |t| * Real.cosh ε / w
  set F := earthquakeHomeomorph r ha hx₀ t
  have hw : 0 < w := collarRadius_pos r ha.ne_one
  have hε : 0 < ε := half_pos hw
  have hK1 : 1 ≤ K := by
    have hnn : 0 ≤ |t| * Real.cosh ε / w :=
      div_nonneg (mul_nonneg (abs_nonneg t) (Real.cosh_pos _).le) hw.le
    linarith
  refine UpperHalfPlane.dist_le_of_local_lipschitz (by linarith) (fun y ↦ ?_) p q
  set z := F.symm y
  have hFz : F z = y := F.apply_symm_apply y
  by_cases hex : ∃ L : Set ℍ, IsLiftAxis r a L ∧ Metric.infDist z L < w
  · obtain ⟨L, hL, hzL⟩ := hex
    obtain ⟨h, hLg, hx₀L⟩ := exists_oriented_of_isLiftAxis r hx₀ hL
    set gL := earthquakeCocycle r ha t x₀ (fermiCoord h (0, ε))
    set U : Set ℍ := {u : ℍ | Metric.infDist u L < w}
    have hV : IsOpen (F '' U) :=
      F.isOpenMap U (isOpen_lt (Metric.continuous_infDist_pt L) continuous_const)
    obtain ⟨ρ₀, hρ₀_pos, hρ₀_sub⟩ := Metric.isOpen_iff.mp hV y ⟨z, hzL, hFz⟩
    refine ⟨min ρ₀ (ε / 2), lt_min hρ₀_pos (by linarith), fun u₁ hu₁ u₂ hu₂ ↦ ?_⟩
    have hsymm_eq : ∀ u ∈ Metric.ball y (min ρ₀ (ε / 2)),
        F.symm u = UpperHalfPlane.fermiCollarShear h ε (-t) (gL⁻¹ • u) := fun u hu ↦ by
      obtain ⟨v, hvU, rfl⟩ := hρ₀_sub (Metric.ball_subset_ball (min_le_left _ _) hu)
      have hFv : F v = gL • UpperHalfPlane.fermiCollarShear h ε t v := by
        rw [earthquakeHomeomorph_apply]
        exact earthquakeMap_eq_of_mem_collar r ha hx₀ t hL hLg hx₀L hvU
      rw [F.symm_apply_apply, hFv, inv_smul_smul,
        ← UpperHalfPlane.fermiCollarShear_symm h ε t, Homeomorph.symm_apply_apply]
    rw [hsymm_eq u₁ hu₁, hsymm_eq u₂ hu₂]
    have hdist_lt : dist (gL⁻¹ • u₁) (gL⁻¹ • u₂) < ε := by
      rw [(isometry_smul ℍ gL⁻¹).dist_eq]
      have h1 := lt_of_lt_of_le (Metric.mem_ball.mp hu₁) (min_le_right _ _)
      have h2 := lt_of_lt_of_le (Metric.mem_ball.mp hu₂) (min_le_right _ _)
      have htri := dist_triangle u₁ y u₂; rw [dist_comm y u₂] at htri; linarith
    have hlip := UpperHalfPlane.dist_fermiCollarShear_le h hε (-t) hdist_lt
    have h2ε : 2 * ε = w := mul_div_cancel₀ w two_ne_zero
    rwa [abs_neg, h2ε, (isometry_smul ℍ gL⁻¹).dist_eq] at hlip
  · push Not at hex
    set g0 := earthquakeCocycle r ha t x₀ z
    have hV : IsOpen (F '' Metric.ball z (w / 4)) := F.isOpenMap _ Metric.isOpen_ball
    obtain ⟨ρ₀, hρ₀_pos, hρ₀_sub⟩ := Metric.isOpen_iff.mp hV y
      ⟨z, Metric.mem_ball_self (by linarith), hFz⟩
    refine ⟨ρ₀, hρ₀_pos, fun u₁ hu₁ u₂ hu₂ ↦ ?_⟩
    have hsymm_eq : ∀ u ∈ Metric.ball y ρ₀, F.symm u = g0⁻¹ • u := fun u hu ↦ by
      obtain ⟨v, hvU, rfl⟩ := hρ₀_sub hu
      have hFv : F v = g0 • v := by
        rw [earthquakeHomeomorph_apply]
        exact earthquakeMap_eq_const_smul_on_ball r ha hx₀ t hex hvU
      rw [F.symm_apply_apply, hFv, inv_smul_smul]
    rw [hsymm_eq u₁ hu₁, hsymm_eq u₂ hu₂, (isometry_smul ℍ g0⁻¹).dist_eq]
    exact le_mul_of_one_le_left dist_nonneg hK1

/-- The collar-smoothed earthquake map is a `(K, 0)`-quasi-isometry of `ℍ`, with
`K = 1 + |t| * Real.cosh (collarRadius r a / 2) / collarRadius r a`. -/
theorem isQuasiIsometry_earthquakeMap (ha : IsSimpleElt hg a) {x₀ : ℍ}
    (hx₀ : x₀ ∉ liftAxesSet r a) (t : ℝ) :
    Metric.IsQuasiIsometry (1 + |t| * Real.cosh (collarRadius r a / 2) / collarRadius r a) 0
      (earthquakeMap r ha hx₀ t) := by
  set w := collarRadius r a
  set K := 1 + |t| * Real.cosh (w / 2) / w
  have hw : 0 < w := collarRadius_pos r ha.ne_one
  have hK1 : 1 ≤ K := by
    have hnn : 0 ≤ |t| * Real.cosh (w / 2) / w :=
      div_nonneg (mul_nonneg (abs_nonneg t) (Real.cosh_pos _).le) hw.le
    linarith
  have hKpos : 0 < K := by linarith
  rw [Metric.isQuasiIsometry_iff, Metric.isQuasiIsometricEmbedding_iff]
  refine ⟨⟨hK1, le_rfl, fun z₁ z₂ ↦ ⟨?_, ?_⟩⟩, fun y ↦ ?_⟩
  · rw [sub_zero]
    have hsymm : dist z₁ z₂ ≤
        K * dist (earthquakeMap r ha hx₀ t z₁) (earthquakeMap r ha hx₀ t z₂) := by
      have h1 := dist_earthquakeHomeomorph_symm_le r ha hx₀ t
        (earthquakeMap r ha hx₀ t z₁) (earthquakeMap r ha hx₀ t z₂)
      have hl1 : (earthquakeHomeomorph r ha hx₀ t).symm (earthquakeMap r ha hx₀ t z₁) = z₁ := by
        rw [← earthquakeHomeomorph_apply]; exact Homeomorph.symm_apply_apply _ _
      have hl2 : (earthquakeHomeomorph r ha hx₀ t).symm (earthquakeMap r ha hx₀ t z₂) = z₂ := by
        rw [← earthquakeHomeomorph_apply]; exact Homeomorph.symm_apply_apply _ _
      rwa [hl1, hl2] at h1
    calc K⁻¹ * dist z₁ z₂
        ≤ K⁻¹ * (K * dist (earthquakeMap r ha hx₀ t z₁) (earthquakeMap r ha hx₀ t z₂)) :=
          mul_le_mul_of_nonneg_left hsymm (inv_nonneg.mpr hKpos.le)
      _ = dist (earthquakeMap r ha hx₀ t z₁) (earthquakeMap r ha hx₀ t z₂) :=
          inv_mul_cancel_left₀ hKpos.ne' _
  · rw [add_zero]; exact dist_earthquakeMap_le r ha hx₀ t z₁ z₂
  · refine ⟨(earthquakeHomeomorph r ha hx₀ t).symm y, ?_⟩
    rw [← earthquakeHomeomorph_apply, Homeomorph.apply_symm_apply, dist_self]

/-! ### 5. Group-theoretic properties of `earthquakeRep` -/

/-- The twisted representation `earthquakeRep r ha hx₀ t` is injective. -/
theorem injective_earthquakeRep (ha : IsSimpleElt hg a) {x₀ : ℍ} (hx₀ : x₀ ∉ liftAxesSet r a)
    (t : ℝ) : Function.Injective (earthquakeRep r ha hx₀ t) := by
  intro b₁ b₂ heq
  set F := earthquakeHomeomorph r ha hx₀ t
  have hF : F (r.val b₁ • x₀) = F (r.val b₂ • x₀) := by
    rw [earthquakeHomeomorph_smul, earthquakeHomeomorph_smul, heq]
  have hsmul : (⟨r.val b₁, ⟨b₁, rfl⟩⟩ : r.val.range) • x₀ =
      (⟨r.val b₂, ⟨b₂, rfl⟩⟩ : r.val.range) • x₀ :=
    F.injective hF
  have : IsCancelSMul r.val.range ℍ := r.property.isCancelSMul
  exact ((isFuchsianSurfaceRep_def hg r.val).mp r.property).2.1
    (congrArg Subtype.val (IsCancelSMul.right_cancel _ _ x₀ hsmul))

/-- The image `(earthquakeRep r ha hx₀ t).range` is a discrete subgroup of `PSL(2, ℝ)`. -/
theorem discreteTopology_earthquakeRep_range (ha : IsSimpleElt hg a) {x₀ : ℍ}
    (hx₀ : x₀ ∉ liftAxesSet r a) (t : ℝ) :
    DiscreteTopology (earthquakeRep r ha hx₀ t).range := by
  have : DiscreteTopology r.val.range := ((isFuchsianSurfaceRep_def hg r.val).mp r.property).1
  have : IsCancelSMul r.val.range ℍ := r.property.isCancelSMul
  have hfin_pd : {γ : r.val.range |
      ((γ • ·) '' Metric.closedBall x₀ 1 ∩ Metric.closedBall x₀ 1).Nonempty}.Finite :=
    ProperlyDiscontinuousSMul.finite_disjoint_inter_image
      (isCompact_closedBall x₀ 1) (isCompact_closedBall x₀ 1)
  let T : Set r.val.range := {γ : r.val.range | γ ≠ 1 ∧ dist (γ • x₀) x₀ ≤ 1}
  have hT_fin : T.Finite := hfin_pd.subset fun γ ⟨_, hle⟩ ↦
    ⟨γ • x₀, ⟨x₀, Metric.mem_closedBall_self zero_le_one, rfl⟩, Metric.mem_closedBall.mpr hle⟩
  have hδ_ex : ∃ δ : ℝ, 0 < δ ∧ ∀ γ : r.val.range, γ ≠ 1 → δ ≤ dist (γ • x₀) x₀ := by
    by_cases hT : T.Nonempty
    · have hT' : hT_fin.toFinset.Nonempty := by
        obtain ⟨γ, hγ⟩ := hT; exact ⟨γ, (Set.Finite.mem_toFinset _).mpr hγ⟩
      obtain ⟨γ₀, hγ₀, hmin⟩ :=
        Finset.exists_min_image hT_fin.toFinset (fun γ ↦ dist (γ • x₀) x₀) hT'
      refine ⟨min 1 (dist (γ₀ • x₀) x₀),
        lt_min zero_lt_one (dist_pos.mpr fun hfix ↦
          ((Set.Finite.mem_toFinset _).mp hγ₀).1
            (IsCancelSMul.right_cancel γ₀ 1 x₀ (by simpa using hfix))), fun γ hγ ↦ ?_⟩
      by_cases hle : dist (γ • x₀) x₀ ≤ 1
      · exact le_trans (min_le_right _ _)
          (hmin γ ((Set.Finite.mem_toFinset _).mpr
            (show γ ≠ 1 ∧ dist (γ • x₀) x₀ ≤ 1 from ⟨hγ, hle⟩)))
      · push Not at hle; exact le_trans (min_le_left _ _) hle.le
    · rw [Set.not_nonempty_iff_eq_empty] at hT
      refine ⟨1, zero_lt_one, fun γ hγ ↦ ?_⟩
      by_contra hlt; push Not at hlt
      have hmem : γ ∈ T := show γ ≠ 1 ∧ dist (γ • x₀) x₀ ≤ 1 from ⟨hγ, hlt.le⟩
      rw [hT] at hmem; exact hmem
  obtain ⟨δ, hδ_pos, hδ⟩ := hδ_ex
  set w := collarRadius r a
  have hw : 0 < w := collarRadius_pos r ha.ne_one
  set K := 1 + |t| * Real.cosh (w / 2) / w
  have hK_pos : 0 < K := by
    have : 0 ≤ |t| * Real.cosh (w / 2) / w :=
      div_nonneg (mul_nonneg (abs_nonneg t) (Real.cosh_pos _).le) hw.le
    linarith
  set y₀ := earthquakeHomeomorph r ha hx₀ t x₀
  set η := δ / K
  have hη_pos : 0 < η := div_pos hδ_pos hK_pos
  have hopen : IsOpen {u : (earthquakeRep r ha hx₀ t).range |
      dist ((u : PSL(2, ℝ)) • y₀) y₀ < η} :=
    isOpen_lt
      ((continuous_subtypeVal.smul continuous_const).dist continuous_const) continuous_const
  have hsing : {u : (earthquakeRep r ha hx₀ t).range |
      dist ((u : PSL(2, ℝ)) • y₀) y₀ < η} = {1} := by
    ext u; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · intro hlt
      obtain ⟨b, hb⟩ := u.property
      by_contra hne
      have hb_ne : b ≠ 1 := fun h1 ↦ hne (Subtype.ext (by rw [← hb, h1, map_one]; rfl))
      have hγ_ne : (⟨r.val b, ⟨b, rfl⟩⟩ : r.val.range) ≠ 1 := fun h1 ↦
        hb_ne (((isFuchsianSurfaceRep_def hg r.val).mp r.property).2.1
          (by simpa using congrArg Subtype.val h1))
      have hdist_x₀ : δ ≤ dist (r.val b • x₀) x₀ := hδ ⟨r.val b, ⟨b, rfl⟩⟩ hγ_ne
      have hlip := dist_earthquakeHomeomorph_symm_le r ha hx₀ t ((u : PSL(2, ℝ)) • y₀) y₀
      have hsymm_u : (earthquakeHomeomorph r ha hx₀ t).symm ((u : PSL(2, ℝ)) • y₀) =
        r.val b • x₀ := by
        rw [← hb, ← earthquakeHomeomorph_smul, Homeomorph.symm_apply_apply]
      rw [hsymm_u, Homeomorph.symm_apply_apply] at hlip
      have hlt' := mul_lt_mul_of_pos_left hlt hK_pos
      rw [mul_div_cancel₀ δ hK_pos.ne'] at hlt'
      linarith
    · rintro rfl; simpa using hη_pos
  rw [hsing] at hopen
  exact discreteTopology_of_isOpen_singleton_one hopen

/-- The quotient of `ℍ` by `(earthquakeRep r ha hx₀ t).range` is compact. -/
theorem compactSpace_quotient_earthquakeRep (ha : IsSimpleElt hg a) {x₀ : ℍ}
    (hx₀ : x₀ ∉ liftAxesSet r a) (t : ℝ) :
    CompactSpace (MulAction.orbitRel.Quotient (earthquakeRep r ha hx₀ t).range ℍ) := by
  have : CompactSpace (MulAction.orbitRel.Quotient r.val.range ℍ) :=
    ((isFuchsianSurfaceRep_def hg r.val).mp r.property).2.2.1
  set F := earthquakeHomeomorph r ha hx₀ t
  let q : MulAction.orbitRel.Quotient r.val.range ℍ →
      MulAction.orbitRel.Quotient (earthquakeRep r ha hx₀ t).range ℍ :=
    Quotient.lift
      (fun z ↦ Quotient.mk (MulAction.orbitRel (earthquakeRep r ha hx₀ t).range ℍ) (F z))
      fun z₁ z₂ hz ↦ Quotient.sound (by
        change (MulAction.orbitRel r.val.range ℍ) z₁ z₂ at hz
        change (MulAction.orbitRel (earthquakeRep r ha hx₀ t).range ℍ) (F z₁) (F z₂)
        rw [MulAction.orbitRel_apply] at hz ⊢
        obtain ⟨⟨_, b, rfl⟩, hb⟩ := hz
        change r.val b • z₂ = z₁ at hb
        refine ⟨⟨earthquakeRep r ha hx₀ t b, ⟨b, rfl⟩⟩, ?_⟩
        change earthquakeRep r ha hx₀ t b • F z₂ = F z₁
        rw [← earthquakeHomeomorph_smul, hb])
  have hq_cont : Continuous q :=
    continuous_quot_lift _ (continuous_quotient_mk'.comp F.continuous)
  have hq_surj : Function.Surjective q := fun y ↦ by
    obtain ⟨w, rfl⟩ := Quotient.exists_rep y
    exact ⟨Quotient.mk _ (F.symm w), by
      change Quotient.mk _ (F (F.symm w)) = Quotient.mk _ w
      rw [F.apply_symm_apply]⟩
  exact ⟨by simpa only [Set.image_univ, hq_surj.range_eq] using isCompact_univ.image hq_cont⟩

end CollarAndMap

end PaperLib.Fuchsian.TeichmullerSpace
