module

public import PaperLib.Topology.Connected.TopologicalArc
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Topology.Connected.PathConnected

import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Decomposable Continua, Colocal Connectedness, and Arc-Like Continua

This module develops foundational continuum-theory predicates and structural lemmas on top of
`PaperLib.Topology.Connected.Continuum` and `PaperLib.Topology.Connected.TopologicalArc`:

1. **Decomposable and indecomposable spaces**: `TopologicalSpace.IsDecomposable` and
   `TopologicalSpace.IsIndecomposable`, homeomorphism invariance, decomposability of every
   topological arc (`TopologicalSpace.IsTopologicalArc.isDecomposable`), failure of
   `IsTopologicalArc` for indecomposable continua, and the interior-emptiness criterion
   (`TopologicalSpace.isIndecomposable_of_forall_interior_eq_empty`).
2. **Continuumwise connectedness and colocal connectedness**:
   `TopologicalSpace.IsContinuumwiseConnected` and `TopologicalSpace.IsColocallyConnectedIn`,
   preconnectedness of continuumwise connected sets, inheritance from continua and path-connected
   sets, homeomorphism invariance, continuumwise connectedness of the complement of a colocally
   connected continuum in a compact Hausdorff space
   (`TopologicalSpace.IsColocallyConnectedIn.isContinuumwiseConnected_compl`), and the diagonal
   lemmas (`TopologicalSpace.isContinuum_diagonal`, `TopologicalSpace.interior_diagonal_eq_empty`).
3. **$\varepsilon$-maps and arc-like continua**: `Metric.IsEpsilonMap` and `Metric.IsArcLike`,
   homeomorphism invariance (`Metric.isArcLike_of_homeomorph`, `Homeomorph.isArcLike_iff`), and
   arc-likeness of every metric topological arc (`Metric.isArcLike_of_isTopologicalArc`).
4. **Concrete separation witnesses**: decomposability, continuumwise connectedness, colocal
   connectedness at endpoints versus non-colocal connectedness at cut-points, arc-likeness of
   `unitInterval` contrasted with `PUnit`, `Bool`, and `Circle`, and unbounded-fiber failures of
   `Metric.IsEpsilonMap` on `ℝ`.

## Main declarations

- `TopologicalSpace.IsDecomposable`, `TopologicalSpace.isDecomposable_def`,
  `TopologicalSpace.isDecomposable_iff`, `TopologicalSpace.IsDecomposable.compactSpace`,
  `TopologicalSpace.IsDecomposable.connectedSpace`, `TopologicalSpace.IsDecomposable.nontrivial`,
  `Homeomorph.isDecomposable_iff`, `TopologicalSpace.IsTopologicalArc.isDecomposable`.
- `TopologicalSpace.IsIndecomposable`, `TopologicalSpace.isIndecomposable_def`,
  `TopologicalSpace.isIndecomposable_iff`, `TopologicalSpace.IsIndecomposable.compactSpace`,
  `TopologicalSpace.IsIndecomposable.connectedSpace`,
  `TopologicalSpace.IsIndecomposable.nontrivial`,
  `TopologicalSpace.IsIndecomposable.not_isDecomposable`, `Homeomorph.isIndecomposable_iff`,
  `TopologicalSpace.IsIndecomposable.not_isTopologicalArc`,
  `TopologicalSpace.isIndecomposable_of_forall_interior_eq_empty`.
- `TopologicalSpace.IsContinuumwiseConnected`, `TopologicalSpace.isContinuumwiseConnected_def`,
  `TopologicalSpace.isContinuumwiseConnected_iff`,
  `TopologicalSpace.IsContinuumwiseConnected.isPreconnected`,
  `TopologicalSpace.IsContinuum.isContinuumwiseConnected`,
  `IsPathConnected.isContinuumwiseConnected`, `Homeomorph.isContinuumwiseConnected_image_iff`,
  `Homeomorph.isContinuumwiseConnected_preimage_iff`.
- `TopologicalSpace.IsColocallyConnectedIn`, `TopologicalSpace.isColocallyConnectedIn_def`,
  `TopologicalSpace.isColocallyConnectedIn_iff`, `Homeomorph.isColocallyConnectedIn_image_iff`,
  `TopologicalSpace.IsColocallyConnectedIn.isContinuumwiseConnected_compl`,
  `TopologicalSpace.isContinuum_diagonal`, `TopologicalSpace.interior_diagonal_eq_empty`.
- `Metric.IsEpsilonMap`, `Metric.isEpsilonMap_def`, `Metric.isEpsilonMap_iff`,
  `Metric.IsEpsilonMap.pos`, `Metric.isEpsilonMap_id`, `Metric.IsArcLike`,
  `Metric.isArcLike_def`, `Metric.isArcLike_iff`, `Metric.IsArcLike.compactSpace`,
  `Metric.IsArcLike.connectedSpace`, `Metric.IsArcLike.nontrivial`,
  `Metric.isArcLike_of_homeomorph`, `Homeomorph.isArcLike_iff`,
  `Metric.isArcLike_of_isTopologicalArc`.
- `TopologicalSpace.isDecomposable_unitInterval`, `TopologicalSpace.not_isDecomposable_punit`,
  `TopologicalSpace.not_isDecomposable_bool`, `TopologicalSpace.not_isIndecomposable_unitInterval`,
  `TopologicalSpace.isContinuumwiseConnected_unitInterval`,
  `TopologicalSpace.not_isContinuumwiseConnected_sdiff_midpoint_unitInterval`,
  `TopologicalSpace.isColocallyConnectedIn_zero_unitInterval`,
  `TopologicalSpace.not_isColocallyConnectedIn_midpoint_unitInterval`,
  `Metric.isArcLike_unitInterval`, `Metric.not_isArcLike_circle`,
  `Metric.not_isEpsilonMap_const_real`, `Metric.not_isEpsilonMap_clamp_real`.

## References

* Alejandro Illanes, Verónica Martínez-de-la-Vega, Jorge M. Martínez-Montejano, Daria Michalik,
  *Diagonals separating the square of a continuum*, arXiv:2212.09893 (2022) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

namespace TopologicalSpace

section Decomposability

open Set

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

variable (X) in
/-- A topological space `X` is *decomposable* if it is compact and connected and can be expressed
as the union of two proper continua `A, B ⊂ X`. -/
def IsDecomposable : Prop :=
  CompactSpace X ∧ ConnectedSpace X ∧
    ∃ A B : Set X, IsContinuum A ∧ IsContinuum B ∧ A ≠ Set.univ ∧ B ≠ Set.univ ∧ A ∪ B = Set.univ

variable (X) in
/-- Definitional unfolding of `TopologicalSpace.IsDecomposable`. -/
lemma isDecomposable_def :
    IsDecomposable X =
      (CompactSpace X ∧ ConnectedSpace X ∧
        ∃ A B : Set X,
          IsContinuum A ∧ IsContinuum B ∧ A ≠ Set.univ ∧ B ≠ Set.univ ∧ A ∪ B = Set.univ) :=
  rfl

@[simp, grind =]
lemma isDecomposable_iff :
    IsDecomposable X ↔
      CompactSpace X ∧ ConnectedSpace X ∧
        ∃ A B : Set X,
          IsContinuum A ∧ IsContinuum B ∧ A ≠ Set.univ ∧ B ≠ Set.univ ∧ A ∪ B = Set.univ :=
  Iff.rfl

/-- Every decomposable space is compact. -/
lemma IsDecomposable.compactSpace (hX : IsDecomposable X) : CompactSpace X := hX.1

/-- Every decomposable space is connected. -/
lemma IsDecomposable.connectedSpace (hX : IsDecomposable X) : ConnectedSpace X := hX.2.1

/-- Every decomposable space has at least two distinct points. -/
theorem IsDecomposable.nontrivial (hX : IsDecomposable X) : Nontrivial X := by
  obtain ⟨_, _, A, _, hA, _, hA_ne, _, _⟩ := hX
  obtain ⟨a, ha⟩ := hA.nonempty
  have hnot : ∃ x : X, x ∉ A := by
    by_contra hall
    push Not at hall
    exact hA_ne (eq_univ_iff_forall.mpr hall)
  obtain ⟨x, hx⟩ := hnot
  exact ⟨⟨a, x, fun h ↦ hx (h ▸ ha)⟩⟩

private lemma isDecomposable_of_homeomorph (hX : IsDecomposable X) (e : X ≃ₜ Y) :
    IsDecomposable Y := by
  obtain ⟨hcomp, hconn, A, B, hA, hB, hA_ne, hB_ne, hcov⟩ := hX
  refine ⟨e.compactSpace, e.surjective.connectedSpace e.continuous, e '' A, e '' B,
    hA.image e.continuous.continuousOn, hB.image e.continuous.continuousOn, ?_, ?_, ?_⟩
  · intro himg
    apply hA_ne
    ext x
    simp only [mem_univ, iff_true]
    have hx : e x ∈ e '' A := himg.symm ▸ mem_univ (e x)
    obtain ⟨a, ha, hae⟩ := hx
    exact e.injective hae ▸ ha
  · intro himg
    apply hB_ne
    ext x
    simp only [mem_univ, iff_true]
    have hx : e x ∈ e '' B := himg.symm ▸ mem_univ (e x)
    obtain ⟨b, hb, hbe⟩ := hx
    exact e.injective hbe ▸ hb
  · rw [← image_union, hcov, image_univ, e.surjective.range_eq]

/-- Homeomorphisms preserve and reflect `TopologicalSpace.IsDecomposable`. -/
theorem _root_.Homeomorph.isDecomposable_iff (e : X ≃ₜ Y) :
    IsDecomposable X ↔ IsDecomposable Y :=
  ⟨fun hX ↦ isDecomposable_of_homeomorph hX e, fun hY ↦ isDecomposable_of_homeomorph hY e.symm⟩

/-- The unit interval `unitInterval` is decomposable, witnessed by `[0, 1 / 2]` and `[1 / 2, 1]`. -/
theorem isDecomposable_unitInterval : IsDecomposable unitInterval := by
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let A : Set unitInterval := Icc 0 half
  let B : Set unitInterval := Icc half 1
  have hA : IsContinuum A :=
    ⟨⟨0, le_rfl, unitInterval.nonneg'⟩, isClosed_Icc.isCompact,
      isConnected_Icc unitInterval.nonneg'⟩
  have hB : IsContinuum B :=
    ⟨⟨1, unitInterval.le_one', le_rfl⟩, isClosed_Icc.isCompact,
      isConnected_Icc unitInterval.le_one'⟩
  refine ⟨inferInstance, inferInstance, A, B, hA, hB, ?_, ?_, ?_⟩
  · intro hA_univ
    have h1 : (1 : unitInterval) ∈ A := hA_univ.symm ▸ mem_univ 1
    have hle : (1 : ℝ) ≤ 1 / 2 := Subtype.coe_le_coe.mp h1.2
    norm_num at hle
  · intro hB_univ
    have h0 : (0 : unitInterval) ∈ B := hB_univ.symm ▸ mem_univ 0
    have hle : (1 / 2 : ℝ) ≤ 0 := Subtype.coe_le_coe.mp h0.1
    norm_num at hle
  · ext t
    simp only [A, B, mem_union, mem_Icc, unitInterval.nonneg', unitInterval.le_one', true_and,
      and_true, mem_univ, iff_true]
    exact le_total t half

/-- Every topological arc is decomposable. -/
theorem IsTopologicalArc.isDecomposable (hX : IsTopologicalArc X) : IsDecomposable X := by
  obtain ⟨e⟩ := isTopologicalArc_iff.mp hX
  exact e.isDecomposable_iff.mpr isDecomposable_unitInterval

variable (X) in
/-- A topological space `X` is *indecomposable* if it is a nontrivial compact connected space that
is not decomposable. -/
def IsIndecomposable : Prop :=
  CompactSpace X ∧ ConnectedSpace X ∧ Nontrivial X ∧ ¬ IsDecomposable X

variable (X) in
/-- Definitional unfolding of `TopologicalSpace.IsIndecomposable`. -/
lemma isIndecomposable_def :
    IsIndecomposable X =
      (CompactSpace X ∧ ConnectedSpace X ∧ Nontrivial X ∧ ¬ IsDecomposable X) := rfl

@[simp, grind =]
lemma isIndecomposable_iff :
    IsIndecomposable X ↔
      CompactSpace X ∧ ConnectedSpace X ∧ Nontrivial X ∧ ¬ IsDecomposable X := Iff.rfl

/-- Every indecomposable space is compact. -/
lemma IsIndecomposable.compactSpace (hX : IsIndecomposable X) : CompactSpace X := hX.1

/-- Every indecomposable space is connected. -/
lemma IsIndecomposable.connectedSpace (hX : IsIndecomposable X) : ConnectedSpace X := hX.2.1

/-- Every indecomposable space is nontrivial. -/
lemma IsIndecomposable.nontrivial (hX : IsIndecomposable X) : Nontrivial X := hX.2.2.1

/-- An indecomposable space is not decomposable. -/
lemma IsIndecomposable.not_isDecomposable (hX : IsIndecomposable X) : ¬ IsDecomposable X := hX.2.2.2

/-- Homeomorphisms preserve and reflect `TopologicalSpace.IsIndecomposable`. -/
theorem _root_.Homeomorph.isIndecomposable_iff (e : X ≃ₜ Y) :
    IsIndecomposable X ↔ IsIndecomposable Y := by
  refine ⟨fun hX ↦ ?_, fun hY ↦ ?_⟩
  · have : CompactSpace X := hX.compactSpace
    have : ConnectedSpace X := hX.connectedSpace
    have : Nontrivial X := hX.nontrivial
    exact ⟨e.compactSpace, e.surjective.connectedSpace e.continuous, e.injective.nontrivial,
      fun hY ↦ hX.not_isDecomposable (e.isDecomposable_iff.mpr hY)⟩
  · have : CompactSpace Y := hY.compactSpace
    have : ConnectedSpace Y := hY.connectedSpace
    have : Nontrivial Y := hY.nontrivial
    exact ⟨e.symm.compactSpace, e.symm.surjective.connectedSpace e.symm.continuous,
      e.symm.injective.nontrivial, fun hX ↦ hY.not_isDecomposable (e.isDecomposable_iff.mp hX)⟩

/-- No indecomposable space is a topological arc. -/
theorem IsIndecomposable.not_isTopologicalArc (hX : IsIndecomposable X) :
    ¬ IsTopologicalArc X :=
  fun h ↦ hX.not_isDecomposable h.isDecomposable

/-- A nontrivial compact connected Hausdorff space in which every proper continuum has empty
interior is indecomposable. -/
theorem isIndecomposable_of_forall_interior_eq_empty [CompactSpace X] [ConnectedSpace X]
    [T2Space X] [Nontrivial X] (h : ∀ K : Set X, IsContinuum K → K ≠ Set.univ → interior K = ∅) :
    IsIndecomposable X := by
  refine ⟨inferInstance, inferInstance, inferInstance, fun hdec ↦ ?_⟩
  obtain ⟨_, _, A, B, hA, hB, hA_ne, hB_ne, hcov⟩ := isDecomposable_iff.mp hdec
  have hBc_sub : Bᶜ ⊆ A := fun x hxB ↦
    ((mem_union x A B).mp (hcov.symm ▸ mem_univ x)).resolve_right hxB
  have hBc_open : IsOpen Bᶜ := hB.isClosed.isOpen_compl
  have hBc_ne : Bᶜ.Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty, compl_empty_iff] at hemp
    exact hB_ne hemp
  have h_sub_int : Bᶜ ⊆ interior A := interior_maximal hBc_sub hBc_open
  rw [h A hA hA_ne] at h_sub_int
  obtain ⟨x, hx⟩ := hBc_ne
  exact (h_sub_int hx).elim

end Decomposability

section ContinuumwiseAndColocalConnectedness

open Set

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A subset `R ⊆ X` is *continuumwise connected* if every pair of points `p, q ∈ R` is contained
in some continuum `M ⊆ R`. -/
def IsContinuumwiseConnected (R : Set X) : Prop :=
  ∀ p ∈ R, ∀ q ∈ R, ∃ M : Set X, IsContinuum M ∧ p ∈ M ∧ q ∈ M ∧ M ⊆ R

/-- Definitional unfolding of `TopologicalSpace.IsContinuumwiseConnected`. -/
lemma isContinuumwiseConnected_def (R : Set X) :
    IsContinuumwiseConnected R =
      (∀ p ∈ R, ∀ q ∈ R, ∃ M : Set X, IsContinuum M ∧ p ∈ M ∧ q ∈ M ∧ M ⊆ R) := rfl

@[simp, grind =]
lemma isContinuumwiseConnected_iff {R : Set X} :
    IsContinuumwiseConnected R ↔
      ∀ p ∈ R, ∀ q ∈ R, ∃ M : Set X, IsContinuum M ∧ p ∈ M ∧ q ∈ M ∧ M ⊆ R := Iff.rfl

/-- Every continuumwise connected subset of `X` is preconnected. -/
theorem IsContinuumwiseConnected.isPreconnected {R : Set X}
    (hR : IsContinuumwiseConnected R) : IsPreconnected R := by
  intro U V hU hV hcov ⟨p, hpR, hpU⟩ ⟨q, hqR, hqV⟩
  obtain ⟨M, hM, hpM, hqM, hMR⟩ := hR p hpR q hqR
  obtain ⟨z, hzM, hzU, hzV⟩ :=
    hM.isPreconnected U V hU hV (hMR.trans hcov) ⟨p, hpM, hpU⟩ ⟨q, hqM, hqV⟩
  exact ⟨z, hMR hzM, hzU, hzV⟩

/-- Every continuum is continuumwise connected. -/
theorem IsContinuum.isContinuumwiseConnected {K : Set X} (hK : IsContinuum K) :
    IsContinuumwiseConnected K :=
  fun _ _ _ _ ↦ ⟨K, hK, ‹_›, ‹_›, Subset.rfl⟩

/-- Every path-connected subset of `X` is continuumwise connected. -/
theorem _root_.IsPathConnected.isContinuumwiseConnected {R : Set X} (hR : IsPathConnected R) :
    IsContinuumwiseConnected R := by
  intro p hpR q hqR
  have hjoin : JoinedIn R p q := hR.joinedIn p hpR q hqR
  let γ : Path p q := hjoin.somePath
  refine ⟨range γ, ⟨⟨p, 0, γ.source⟩, isCompact_range γ.continuous,
    isConnected_range γ.continuous⟩, ⟨0, γ.source⟩, ⟨1, γ.target⟩, ?_⟩
  rintro _ ⟨t, rfl⟩
  exact hjoin.somePath_mem t

/-- Continuous images preserve continuumwise connectedness. -/
theorem IsContinuumwiseConnected.image {R : Set X} (hR : IsContinuumwiseConnected R)
    {f : X → Y} (hf : ContinuousOn f R) : IsContinuumwiseConnected (f '' R) := by
  rintro _ ⟨p, hpR, rfl⟩ _ ⟨q, hqR, rfl⟩
  obtain ⟨M, hM, hpM, hqM, hMR⟩ := hR p hpR q hqR
  exact ⟨f '' M, hM.image (hf.mono hMR), mem_image_of_mem f hpM, mem_image_of_mem f hqM,
    image_mono hMR⟩

/-- Homeomorphisms preserve and reflect continuumwise connectedness under direct image. -/
theorem _root_.Homeomorph.isContinuumwiseConnected_image_iff (e : X ≃ₜ Y) {R : Set X} :
    IsContinuumwiseConnected (e '' R) ↔ IsContinuumwiseConnected R := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.image e.continuous.continuousOn⟩
  rw [← e.symm_image_image R]
  exact h.image e.symm.continuous.continuousOn

/-- Homeomorphisms preserve and reflect continuumwise connectedness under preimage. -/
theorem _root_.Homeomorph.isContinuumwiseConnected_preimage_iff (e : X ≃ₜ Y) {S : Set Y} :
    IsContinuumwiseConnected (e ⁻¹' S) ↔ IsContinuumwiseConnected S := by
  conv_rhs => rw [← e.surjective.image_preimage S]
  exact (e.isContinuumwiseConnected_image_iff (R := e ⁻¹' S)).symm

/-- A subset `A ⊆ X` is *colocally connected* in `X` if `A` is a nowhere-dense continuum
(`IsContinuum A` and `interior A = ∅`) such that every open neighborhood `U ⊇ A` contains an open
neighborhood `V ⊇ A` whose complement `Vᶜ` is connected. -/
def IsColocallyConnectedIn (A : Set X) : Prop :=
  IsContinuum A ∧ interior A = ∅ ∧
    ∀ U : Set X, IsOpen U → A ⊆ U → ∃ V : Set X, IsOpen V ∧ A ⊆ V ∧ V ⊆ U ∧ IsConnected Vᶜ

/-- Definitional unfolding of `TopologicalSpace.IsColocallyConnectedIn`. -/
lemma isColocallyConnectedIn_def (A : Set X) :
    IsColocallyConnectedIn A =
      (IsContinuum A ∧ interior A = ∅ ∧
        ∀ U : Set X, IsOpen U → A ⊆ U →
          ∃ V : Set X, IsOpen V ∧ A ⊆ V ∧ V ⊆ U ∧ IsConnected Vᶜ) := rfl

@[simp, grind =]
lemma isColocallyConnectedIn_iff {A : Set X} :
    IsColocallyConnectedIn A ↔
      IsContinuum A ∧ interior A = ∅ ∧
        ∀ U : Set X, IsOpen U → A ⊆ U →
          ∃ V : Set X, IsOpen V ∧ A ⊆ V ∧ V ⊆ U ∧ IsConnected Vᶜ := Iff.rfl

private lemma isColocallyConnectedIn_image_of_homeomorph (e : X ≃ₜ Y) {A : Set X}
    (hA : IsColocallyConnectedIn A) : IsColocallyConnectedIn (e '' A) := by
  obtain ⟨hcont, hint, hneigh⟩ := hA
  refine ⟨hcont.image e.continuous.continuousOn, ?_, fun U hUo hAU ↦ ?_⟩
  · rw [← e.image_interior A, hint, image_empty]
  · obtain ⟨V, hVo, hAV, hVpre, hVc⟩ :=
      hneigh (e ⁻¹' U) (hUo.preimage e.continuous) (image_subset_iff.mp hAU)
    refine ⟨e '' V, e.isOpenMap V hVo, image_mono hAV, image_subset_iff.mpr hVpre, ?_⟩
    rw [← image_compl_eq e.bijective]
    exact hVc.image e e.continuous.continuousOn

/-- Homeomorphisms preserve and reflect `TopologicalSpace.IsColocallyConnectedIn`. -/
theorem _root_.Homeomorph.isColocallyConnectedIn_image_iff (e : X ≃ₜ Y) {A : Set X} :
    IsColocallyConnectedIn (e '' A) ↔ IsColocallyConnectedIn A := by
  refine ⟨fun h ↦ ?_, fun h ↦ isColocallyConnectedIn_image_of_homeomorph e h⟩
  rw [← e.symm_image_image A]
  exact isColocallyConnectedIn_image_of_homeomorph e.symm h

/-- In a compact Hausdorff space `X`, the complement `Aᶜ` of any colocally connected continuum `A`
is continuumwise connected. -/
theorem IsColocallyConnectedIn.isContinuumwiseConnected_compl [CompactSpace X] [T2Space X]
    {A : Set X} (hA : IsColocallyConnectedIn A) : IsContinuumwiseConnected Aᶜ := by
  intro p hp q hq
  let U : Set X := ({p, q} : Set X)ᶜ
  have hUo : IsOpen U := (isClosed_singleton.union isClosed_singleton).isOpen_compl
  have hAU : A ⊆ U := by
    intro x hxA hx_mem
    rcases hx_mem with rfl | rfl
    · exact hp hxA
    · exact hq hxA
  obtain ⟨V, hVo, hAV, hVU, hVc⟩ := hA.2.2 U hUo hAU
  refine ⟨Vᶜ, ⟨hVc.nonempty, hVo.isClosed_compl.isCompact, hVc⟩, ?_, ?_, compl_subset_compl.mpr hAV⟩
  · exact fun hpV ↦ hVU hpV (Or.inl rfl)
  · exact fun hqV ↦ hVU hqV (Or.inr rfl)

/-- In a compact connected space `X`, the diagonal `Set.diagonal X ⊆ X × X` is a continuum. -/
theorem isContinuum_diagonal [CompactSpace X] [ConnectedSpace X] :
    IsContinuum (Set.diagonal X) := by
  let d : X → X × X := fun x ↦ (x, x)
  have hd_cont : Continuous d := continuous_id.prodMk continuous_id
  have hrng : d '' univ = Set.diagonal X := by
    ext ⟨x, y⟩
    simp only [d, image_univ, mem_range, mem_diagonal_iff]
    exact ⟨fun ⟨z, hz⟩ ↦ by cases hz; rfl, fun h ↦ ⟨x, by cases h; rfl⟩⟩
  rw [← hrng]
  exact (isContinuum_univ (X := X)).image hd_cont.continuousOn

/-- In a connected `T₁` nontrivial space `X`, the diagonal `Set.diagonal X ⊆ X × X` has empty
interior. -/
theorem interior_diagonal_eq_empty [ConnectedSpace X] [T1Space X] [Nontrivial X] :
    interior (Set.diagonal X) = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  rintro ⟨x, y⟩ hxy
  have hdiag : (x, y) ∈ Set.diagonal X := interior_subset hxy
  rw [mem_diagonal_iff] at hdiag
  dsimp at hdiag
  subst hdiag
  obtain ⟨U₁, U₂, hU₁, hU₂, hx₁, hx₂, hprod⟩ :=
    isOpen_prod_iff.mp isOpen_interior x x hxy
  have hinter : U₁ ∩ U₂ = {x} := by
    ext z
    simp only [mem_inter_iff, mem_singleton_iff]
    refine ⟨fun ⟨hz₁, hz₂⟩ ↦ ?_, ?_⟩
    · have hzx : (z, x) ∈ Set.diagonal X := interior_subset (hprod (mk_mem_prod hz₁ hx₂))
      exact mem_diagonal_iff.mp hzx
    · rintro rfl
      exact ⟨hx₁, hx₂⟩
  have hopen_sing : IsOpen ({x} : Set X) := hinter ▸ hU₁.inter hU₂
  have hclopen : IsClopen ({x} : Set X) := ⟨isClosed_singleton, hopen_sing⟩
  have huniv : ({x} : Set X) = univ := hclopen.eq_univ (singleton_nonempty x)
  obtain ⟨z, hzx⟩ := exists_ne x
  have hz_mem : z ∈ ({x} : Set X) := huniv.symm ▸ mem_univ z
  exact hzx (mem_singleton_iff.mp hz_mem)

end ContinuumwiseAndColocalConnectedness

end TopologicalSpace

namespace Metric

section EpsilonMapsAndArcLike

open Set TopologicalSpace

/-- A map `f : X → Y` from a pseudo-metric space to a topological space is an *`ε`-map* if
`0 < ε`, `f` is continuous and surjective, and every point fiber `f ⁻¹' {y}` is bounded with
diameter strictly less than `ε`. -/
def IsEpsilonMap {X Y : Type*} [PseudoMetricSpace X] [TopologicalSpace Y]
    (f : X → Y) (ε : ℝ) : Prop :=
  0 < ε ∧ Continuous f ∧ Function.Surjective f ∧
    ∀ y : Y, Bornology.IsBounded (f ⁻¹' {y}) ∧ diam (f ⁻¹' {y}) < ε

/-- Definitional unfolding of `Metric.IsEpsilonMap`. -/
lemma isEpsilonMap_def {X Y : Type*} [PseudoMetricSpace X] [TopologicalSpace Y]
    (f : X → Y) (ε : ℝ) :
    IsEpsilonMap f ε =
      (0 < ε ∧ Continuous f ∧ Function.Surjective f ∧
        ∀ y : Y, Bornology.IsBounded (f ⁻¹' {y}) ∧ diam (f ⁻¹' {y}) < ε) :=
  rfl

@[simp, grind =]
lemma isEpsilonMap_iff {X Y : Type*} [PseudoMetricSpace X] [TopologicalSpace Y]
    {f : X → Y} {ε : ℝ} :
    IsEpsilonMap f ε ↔
      0 < ε ∧ Continuous f ∧ Function.Surjective f ∧
        ∀ y : Y, Bornology.IsBounded (f ⁻¹' {y}) ∧ diam (f ⁻¹' {y}) < ε :=
  Iff.rfl

/-- Every `ε`-map satisfies `0 < ε`. -/
lemma IsEpsilonMap.pos {X Y : Type*} [PseudoMetricSpace X] [TopologicalSpace Y]
    {f : X → Y} {ε : ℝ} (hf : IsEpsilonMap f ε) : 0 < ε :=
  hf.1

/-- The identity map on any pseudo-metric space is an `ε`-map for every `ε > 0`. -/
theorem isEpsilonMap_id {X : Type*} [PseudoMetricSpace X] {ε : ℝ} (hε : 0 < ε) :
    IsEpsilonMap (id : X → X) ε :=
  ⟨hε, continuous_id, Function.surjective_id, fun x ↦ by
    rw [preimage_id]
    exact ⟨Bornology.isBounded_singleton, by rw [diam_singleton]; exact hε⟩⟩

variable (X : Type*) [MetricSpace X] in
/-- A metric space `X` is *arc-like* (chainable) if it is a nontrivial compact connected space
admitting an `ε`-map onto `unitInterval` for every `ε > 0`. -/
def IsArcLike : Prop :=
  CompactSpace X ∧ ConnectedSpace X ∧ Nontrivial X ∧
    ∀ ε : ℝ, 0 < ε → ∃ f : X → unitInterval, IsEpsilonMap f ε

variable (X : Type*) [MetricSpace X] in
/-- Definitional unfolding of `Metric.IsArcLike`. -/
lemma isArcLike_def :
    IsArcLike X =
      (CompactSpace X ∧ ConnectedSpace X ∧ Nontrivial X ∧
        ∀ ε : ℝ, 0 < ε → ∃ f : X → unitInterval, IsEpsilonMap f ε) := rfl

@[simp, grind =]
lemma isArcLike_iff {X : Type*} [MetricSpace X] :
    IsArcLike X ↔
      CompactSpace X ∧ ConnectedSpace X ∧ Nontrivial X ∧
        ∀ ε : ℝ, 0 < ε → ∃ f : X → unitInterval, IsEpsilonMap f ε := Iff.rfl

/-- Every arc-like metric space is compact. -/
lemma IsArcLike.compactSpace {X : Type*} [MetricSpace X] (hX : IsArcLike X) : CompactSpace X :=
  hX.1

/-- Every arc-like metric space is connected. -/
lemma IsArcLike.connectedSpace {X : Type*} [MetricSpace X] (hX : IsArcLike X) :
    ConnectedSpace X :=
  hX.2.1

/-- Every arc-like metric space is nontrivial. -/
lemma IsArcLike.nontrivial {X : Type*} [MetricSpace X] (hX : IsArcLike X) : Nontrivial X :=
  hX.2.2.1

/-- Transport of `Metric.IsArcLike` along a homeomorphism between metric spaces via uniform
continuity on compact spaces. -/
theorem isArcLike_of_homeomorph {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (hX : IsArcLike X) (e : X ≃ₜ Y) : IsArcLike Y := by
  have hXc : CompactSpace X := hX.compactSpace
  have hXconn : ConnectedSpace X := hX.connectedSpace
  have hXnt : Nontrivial X := hX.nontrivial
  have hYc : CompactSpace Y := e.compactSpace
  refine ⟨hYc, e.surjective.connectedSpace e.continuous, e.injective.nontrivial, fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous e.continuous) (ε / 2) (half_pos hε)
  obtain ⟨f, _, hf_cont, hf_surj, hf_diam⟩ := hX.2.2.2 δ hδ
  refine ⟨f ∘ e.symm, hε, hf_cont.comp e.symm.continuous, hf_surj.comp e.symm.surjective,
    fun t ↦ ⟨isCompact_univ.isBounded.subset (subset_univ _), ?_⟩⟩
  refine lt_of_le_of_lt (diam_le_of_forall_dist_le (half_pos hε).le fun y₁ hy₁ y₂ hy₂ ↦ ?_)
    (half_lt_self hε)
  have hdist_x : dist (e.symm y₁) (e.symm y₂) < δ :=
    (dist_le_diam_of_mem (hf_diam t).1 hy₁ hy₂).trans_lt (hf_diam t).2
  have hdist_y : dist (e (e.symm y₁)) (e (e.symm y₂)) < ε / 2 := huc hdist_x
  rw [e.apply_symm_apply, e.apply_symm_apply] at hdist_y
  exact hdist_y.le

/-- Homeomorphisms between metric spaces preserve and reflect `Metric.IsArcLike`. -/
theorem _root_.Homeomorph.isArcLike_iff {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (e : X ≃ₜ Y) : IsArcLike X ↔ IsArcLike Y :=
  ⟨fun hX ↦ isArcLike_of_homeomorph hX e, fun hY ↦ isArcLike_of_homeomorph hY e.symm⟩

/-- The closed unit interval `unitInterval` is arc-like. -/
theorem isArcLike_unitInterval : IsArcLike unitInterval :=
  ⟨inferInstance, inferInstance, inferInstance, fun _ hε ↦ ⟨id, isEpsilonMap_id hε⟩⟩

/-- Every metric topological arc is arc-like. -/
theorem isArcLike_of_isTopologicalArc {X : Type*} [MetricSpace X]
    (hX : TopologicalSpace.IsTopologicalArc X) : IsArcLike X := by
  obtain ⟨e⟩ := isTopologicalArc_iff.mp hX
  exact e.isArcLike_iff.mpr isArcLike_unitInterval

end EpsilonMapsAndArcLike

end Metric

namespace TopologicalSpace

section Witnesses

open Set

/-- The one-point space `PUnit` is not decomposable. -/
theorem not_isDecomposable_punit : ¬ IsDecomposable PUnit := by
  intro h
  obtain ⟨a, b, hab⟩ := h.nontrivial
  exact hab (Subsingleton.elim a b)

/-- The discrete two-point space `Bool` is not decomposable (being disconnected). -/
theorem not_isDecomposable_bool : ¬ IsDecomposable Bool := by
  intro h
  have : ConnectedSpace Bool := h.connectedSpace
  have hcl : IsClopen ({true} : Set Bool) := isClopen_discrete {true}
  have huniv : ({true} : Set Bool) = univ := hcl.eq_univ (singleton_nonempty true)
  have hmem : false ∈ ({true} : Set Bool) := huniv.symm ▸ mem_univ false
  exact Bool.noConfusion (mem_singleton_iff.mp hmem)

/-- The closed unit interval `unitInterval` is not indecomposable. -/
theorem not_isIndecomposable_unitInterval : ¬ IsIndecomposable unitInterval :=
  fun h ↦ h.not_isDecomposable isDecomposable_unitInterval

/-- The closed unit interval `unitInterval` is continuumwise connected. -/
theorem isContinuumwiseConnected_unitInterval :
    IsContinuumwiseConnected (univ : Set unitInterval) :=
  isContinuum_univ.isContinuumwiseConnected

/-- Puncturing `unitInterval` at the midpoint `1 / 2` destroys continuumwise connectedness. -/
theorem not_isContinuumwiseConnected_sdiff_midpoint_unitInterval :
    ¬ IsContinuumwiseConnected
      ((univ : Set unitInterval) \ {⟨1 / 2, by norm_num, by norm_num⟩}) := by
  intro h
  have hpre :
      IsPreconnected ((univ : Set unitInterval) \ {⟨1 / 2, by norm_num, by norm_num⟩}) :=
    h.isPreconnected
  let m : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hm_Ioo : m ∈ Ioo (0 : unitInterval) 1 := by
    refine ⟨Subtype.coe_lt_coe.mp ?_, Subtype.coe_lt_coe.mp ?_⟩ <;> norm_num [m]
  have hcut := (Set.isCutPoint_univ_unitInterval_iff m).mpr hm_Ioo
  exact (Set.isCutPoint_iff.mp hcut).2.2 hpre

private lemma interior_singleton_eq_empty {X : Type*} [TopologicalSpace X]
    [ConnectedSpace X] [T1Space X] [Nontrivial X] (x : X) :
    interior ({x} : Set X) = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro y hy
  have hyx : y = x := mem_singleton_iff.mp (interior_subset hy)
  subst hyx
  have hinter : interior ({y} : Set X) = {y} :=
    Subset.antisymm interior_subset (singleton_subset_iff.mpr hy)
  have hopen : IsOpen ({y} : Set X) := hinter ▸ isOpen_interior
  have hclopen : IsClopen ({y} : Set X) := ⟨isClosed_singleton, hopen⟩
  have huniv : ({y} : Set X) = univ := hclopen.eq_univ (singleton_nonempty y)
  obtain ⟨z, hzy⟩ := exists_ne y
  exact hzy (mem_singleton_iff.mp (huniv.symm ▸ mem_univ z))

/-- The left endpoint singleton `{0} ⊆ unitInterval` is colocally connected in `unitInterval`. -/
theorem isColocallyConnectedIn_zero_unitInterval :
    IsColocallyConnectedIn ({0} : Set unitInterval) := by
  refine ⟨⟨singleton_nonempty 0, isCompact_singleton, isConnected_singleton⟩,
    interior_singleton_eq_empty 0, fun U hUo hsub ↦ ?_⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hUo.mem_nhds (hsub rfl))
  let r : unitInterval :=
    ⟨min (ε / 2) (1 / 2), le_min (by positivity) (by norm_num),
      (min_le_right _ _).trans (by norm_num)⟩
  have hr0 : (0 : unitInterval) < r := lt_min (half_pos hε) (by norm_num)
  refine ⟨Iio r, isOpen_Iio, fun _ hx ↦ mem_singleton_iff.mp hx ▸ hr0, fun z hz ↦ hball ?_, ?_⟩
  · rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, Set.Icc.coe_zero, sub_zero,
      abs_of_nonneg (unitInterval.nonneg z)]
    have hzr : (z : ℝ) < min (ε / 2) (1 / 2) := Subtype.coe_lt_coe.mpr hz
    linarith [min_le_left (ε / 2) (1 / 2)]
  · have hcompl : (Iio r)ᶜ = Icc r 1 := by
      ext z
      simp only [mem_compl_iff, mem_Iio, not_lt, mem_Icc, unitInterval.le_one', and_true]
    rw [hcompl]
    exact isConnected_Icc unitInterval.le_one'

/-- The midpoint singleton `{1 / 2} ⊆ unitInterval` is not colocally connected in
`unitInterval`. -/
theorem not_isColocallyConnectedIn_midpoint_unitInterval :
    ¬ IsColocallyConnectedIn ({⟨1 / 2, by norm_num, by norm_num⟩} : Set unitInterval) := by
  intro h
  have hcw := h.isContinuumwiseConnected_compl
  have heq : ({⟨1 / 2, by norm_num, by norm_num⟩}ᶜ : Set unitInterval) =
      (univ : Set unitInterval) \ {⟨1 / 2, by norm_num, by norm_num⟩} := by
    ext x
    simp
  exact not_isContinuumwiseConnected_sdiff_midpoint_unitInterval (heq ▸ hcw)

end Witnesses

end TopologicalSpace

namespace Metric

section Witnesses

open Set

/-- The unit circle `Circle` is not arc-like. -/
theorem not_isArcLike_circle : ¬ IsArcLike Circle := by
  intro h
  obtain ⟨f, _, hf_cont, _, hf_diam⟩ := h.2.2.2 1 zero_lt_one
  let g : Circle → ℝ := fun z ↦ (f z : ℝ) - (f (-z) : ℝ)
  have hg_cont : Continuous g :=
    (continuous_subtypeVal.comp hf_cont).sub
      ((continuous_subtypeVal.comp hf_cont).comp continuous_neg)
  have hrng_ord : OrdConnected (range g) := by
    have hord : OrdConnected (g '' univ) :=
      ((isPreconnected_univ (α := Circle)).image g hg_cont.continuousOn).ordConnected
    simpa only [image_univ] using hord
  have hg_neg : g (-1 : Circle) = -g (1 : Circle) := by
    simp only [g, neg_neg]
    ring
  have hex : ∃ z : Circle, g z = 0 := by
    rcases le_total (0 : ℝ) (g 1) with hpos | hneg
    · have hmem : (0 : ℝ) ∈ Icc (g (-1)) (g 1) := ⟨by linarith [hg_neg], hpos⟩
      exact hrng_ord.out (mem_range_self (-1)) (mem_range_self 1) hmem
    · have hmem : (0 : ℝ) ∈ Icc (g 1) (g (-1)) := ⟨hneg, by linarith [hg_neg]⟩
      exact hrng_ord.out (mem_range_self 1) (mem_range_self (-1)) hmem
  obtain ⟨z, hz⟩ := hex
  have hfz : f z = f (-z) := Subtype.ext (sub_eq_zero.mp hz)
  have hfib_bdd : Bornology.IsBounded (f ⁻¹' {f z}) := (hf_diam (f z)).1
  have hmem₁ : z ∈ f ⁻¹' {f z} := rfl
  have hmem₂ : -z ∈ f ⁻¹' {f z} := mem_preimage.mpr (mem_singleton_iff.mpr hfz.symm)
  have hdist : dist z (-z) = 2 := by
    have hcoe : dist z (-z) = dist (z : ℂ) ((-z : Circle) : ℂ) := Subtype.dist_eq z (-z)
    rw [hcoe, Complex.dist_eq, Circle.coe_neg, sub_neg_eq_add, ← two_mul,
      norm_mul, Complex.norm_ofNat, Circle.norm_coe, mul_one]
  have hle : (2 : ℝ) ≤ diam (f ⁻¹' {f z}) := hdist ▸ dist_le_diam_of_mem hfib_bdd hmem₁ hmem₂
  linarith [(hf_diam (f z)).2]

/-- The constant map `ℝ → PUnit` fails `Metric.IsEpsilonMap` at `ε = 1` because its unique point
fiber `Set.univ : Set ℝ` is unbounded (even though `Metric.diam Set.univ = 0 < 1`). -/
theorem not_isEpsilonMap_const_real :
    ¬ IsEpsilonMap (Function.const ℝ PUnit.unit) 1 := by
  intro h
  obtain ⟨C, hC⟩ := isBounded_iff.mp (h.2.2.2 PUnit.unit).1
  have hle := hC (show (0 : ℝ) ∈ Function.const ℝ PUnit.unit ⁻¹' {PUnit.unit} from rfl)
    (show max C 0 + 1 ∈ Function.const ℝ PUnit.unit ⁻¹' {PUnit.unit} from rfl)
  rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (by positivity)] at hle
  linarith [le_max_left C 0]

/-- The continuous clamping surjection `ℝ → unitInterval` (`x ↦ max 0 (min 1 x)`) fails
`Metric.IsEpsilonMap` at `ε = 1` because its fiber over `0` is unbounded. -/
theorem not_isEpsilonMap_clamp_real :
    ¬ IsEpsilonMap
      (fun x : ℝ ↦ (⟨max 0 (min 1 x), le_max_left _ _,
        max_le zero_le_one (min_le_left _ _)⟩ : unitInterval)) 1 := by
  intro h
  let f : ℝ → unitInterval := fun x ↦
    ⟨max 0 (min 1 x), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hbdd : Bornology.IsBounded (f ⁻¹' {0}) := (h.2.2.2 0).1
  obtain ⟨C, hC⟩ := isBounded_iff.mp hbdd
  have hx₀ : (0 : ℝ) ∈ f ⁻¹' {0} := by
    ext
    exact max_eq_left (min_le_right _ _)
  have hx₁ : -(max C 0 + 1) ∈ f ⁻¹' {0} := by
    have hneg : -(max C 0 + 1) ≤ 0 := by linarith [le_max_right C 0]
    ext
    exact max_eq_left ((min_le_right _ _).trans hneg)
  have hle := hC hx₀ hx₁
  rw [Real.dist_eq, zero_sub, neg_neg, abs_of_nonneg (by positivity)] at hle
  linarith [le_max_left C 0]

end Witnesses

end Metric
