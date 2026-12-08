module

public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.SurfaceTopology.Defs
public import PaperLib.AlgebraicTopology.ConfigurationSpace.Unordered
public import PaperLib.Topology.Surface.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Topology.Homotopy.Contractible

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Geometry.Manifold.Instances.ClosedBall.Basic

/-!
# Configuration Connectedness on Surfaces with Boundary and Essential Subsurfaces

This module establishes, under standard Lean axioms, path-connectedness of ordered and unordered
configuration spaces on connected topological surfaces and $2$-manifolds with boundary, together
with canonical compact surface models and essential subsurface embeddings:

1. **Surfaces without boundary as $2$-manifolds with boundary**:
   `IsTopologicalSurface.isSurfaceWithBoundary` and
   `IsTopologicalSurface.manifoldBoundary2_eq_empty`.
2. **Punctured connectedness and configuration path-connectedness on surfaces without boundary**:
   `IsTopologicalSurface.isConnected_compl_finite`,
   `IsTopologicalSurface.isPathConnected_compl_finite`, and
   `IsTopologicalSurface.pathConnectedSpace_orderedConfigurationSpace`.
3. **Manifold interior and configuration path-connectedness on $2$-manifolds with boundary**:
   `TopologicalSpace.IsSurfaceWithBoundary.infinite`,
   `TopologicalSpace.IsSurfaceWithBoundary.nonempty_orderedConfigurationSpace`,
   `TopologicalSpace.IsSurfaceWithBoundary.isOpen_compl_manifoldBoundary2`,
   `TopologicalSpace.IsSurfaceWithBoundary.isTopologicalSurface_compl_manifoldBoundary2`,
   `TopologicalSpace.IsSurfaceWithBoundary.locallyPathConnectedSpace`,
   `TopologicalSpace.IsSurfaceWithBoundary.pathConnectedSpace_compl_manifoldBoundary2`,
   `TopologicalSpace.IsSurfaceWithBoundary.pathConnectedSpace_orderedConfigurationSpace`, and
   `TopologicalSpace.IsSurfaceWithBoundary.pathConnectedSpace_unorderedConfigurationSpace`.
4. **Standard compact surface models and essential subsurfaces**:
   `Topology.CompactClosedDisk2`, `Topology.CompactTwoSphere`,
   `Topology.CompactRealProjectivePlane`, `Topology.isSurfaceWithBoundary_compactClosedDisk2`,
   `Topology.isSurfaceWithBoundary_compactTwoSphere`,
   `Topology.isSurfaceWithBoundary_compactRealProjectivePlane`,
   `Topology.HasNoDiskComplementComponent`, `Homeomorph.hasNoDiskComplementComponent_range`,
   `Homeomorph.hasNoDiskComplementComponent_image_iff`, and `Topology.IsEssentialSubsurface`.

## Main declarations

- `IsTopologicalSurface.isSurfaceWithBoundary`,
  `IsTopologicalSurface.manifoldBoundary2_eq_empty`,
  `IsTopologicalSurface.isConnected_compl_finite`,
  `IsTopologicalSurface.pathConnectedSpace_orderedConfigurationSpace`
- `TopologicalSpace.IsSurfaceWithBoundary.infinite`,
  `TopologicalSpace.IsSurfaceWithBoundary.isTopologicalSurface_compl_manifoldBoundary2`,
  `TopologicalSpace.IsSurfaceWithBoundary.pathConnectedSpace_orderedConfigurationSpace`,
  `TopologicalSpace.IsSurfaceWithBoundary.pathConnectedSpace_unorderedConfigurationSpace`
- `Topology.CompactClosedDisk2`, `Topology.CompactTwoSphere`,
  `Topology.CompactRealProjectivePlane`, `Topology.HasNoDiskComplementComponent`,
  `Homeomorph.hasNoDiskComplementComponent_range`,
  `Homeomorph.hasNoDiskComplementComponent_image_iff`, `Topology.IsEssentialSubsurface`
-/

@[expose] public section

noncomputable section

open Function Metric Set TopologicalSpace PaperLib.Topology
open scoped RealInnerProductSpace

/-! ### 1. Surfaces without Boundary as Surfaces with Boundary -/

/-- Every topological surface without boundary (`IsTopologicalSurface X`) is a topological
$2$-manifold with boundary (`TopologicalSpace.IsSurfaceWithBoundary X`) whose manifold boundary
is empty. -/
theorem IsTopologicalSurface.isSurfaceWithBoundary (X : Type*) [TopologicalSpace X]
    [hX : IsTopologicalSurface X] : TopologicalSpace.IsSurfaceWithBoundary X := by
  refine ⟨hX.toT2Space, hX.toSecondCountableTopology, fun x ↦ ?_⟩
  obtain ⟨φ, hx⟩ := hX.exists_openPartialHomeomorph x
  let ψ : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × Set.Ici (0 : ℝ)) :=
    { toFun := fun p ↦ (p.1, ⟨Real.exp p.2, (Real.exp_pos p.2).le⟩)
      invFun := fun q ↦ (q.1, Real.log q.2.1)
      source := Set.univ
      target := {q | 0 < q.2.1}
      map_source' := fun p _ ↦ Real.exp_pos p.2
      map_target' := fun _ _ ↦ Set.mem_univ _
      left_inv' := fun p _ ↦ Prod.ext rfl (Real.log_exp p.2)
      right_inv' := fun q hq ↦ Prod.ext rfl (Subtype.ext (Real.exp_log hq))
      open_source := isOpen_univ
      open_target := isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd)
      continuousOn_toFun :=
        (continuous_fst.prodMk
          (Continuous.subtype_mk (Real.continuous_exp.comp continuous_snd) _)).continuousOn
      continuousOn_invFun := by
        refine ContinuousOn.prodMk continuous_fst.continuousOn ?_
        have hsnd : Continuous (fun q : ℝ × Set.Ici (0 : ℝ) ↦ q.2.1) :=
          continuous_subtype_val.comp continuous_snd
        exact Real.continuousOn_log.comp hsnd.continuousOn fun q hq ↦ ne_of_gt hq }
  exact ⟨φ.trans ψ, hx, Set.mem_univ _⟩

/-- Every topological surface without boundary has empty `manifoldBoundary2`. -/
@[simp]
theorem IsTopologicalSurface.manifoldBoundary2_eq_empty (X : Type*) [TopologicalSpace X]
    [hX : IsTopologicalSurface X] : TopologicalSpace.manifoldBoundary2 X = ∅ := by
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  obtain ⟨φ, hx⟩ := hX.exists_openPartialHomeomorph x
  exact TopologicalSpace.notMem_manifoldBoundary2_of_exists_planeChart φ hx

/-! ### 2. Punctured Connectedness and Configuration Connectedness on Surfaces -/

namespace IsTopologicalSurface

private lemma mem_ball_linfty_iff (a b x y ε : ℝ) :
    ((x, y) : ℝ × ℝ) ∈ Metric.ball (a, b) ε ↔ |x - a| < ε ∧ |y - b| < ε := by
  rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff]

private lemma isConnected_compl_singleton {X : Type*} [TopologicalSpace X]
    [IsTopologicalSurface X] [ConnectedSpace X] (x₀ : X) :
    IsConnected ({x₀}ᶜ : Set X) := by
  obtain ⟨φ, hx₀⟩ := IsTopologicalSurface.exists_openPartialHomeomorph x₀
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp φ.open_target (φ x₀) (φ.map_source hx₀)
  let B : Set (ℝ × ℝ) := Metric.ball (φ x₀) ε
  let W : Set X := φ.symm '' B
  have hW_open : IsOpen W := φ.symm.isOpen_image_of_subset_source isOpen_ball hball
  have hx₀W : x₀ ∈ W := ⟨φ x₀, Metric.mem_ball_self hε, φ.left_inv hx₀⟩
  let Bpunct : Set (ℝ × ℝ) := B \ {φ x₀}
  have hBpunct_pc : IsPathConnected Bpunct := by
    set a := (φ x₀).1
    set b := (φ x₀).2
    have hmid_ball : (a + ε / 2, b) ∈ B := by
      change (a + ε / 2, b) ∈ Metric.ball (a, b) ε
      rw [mem_ball_linfty_iff, add_sub_cancel_left, sub_self, abs_zero,
        abs_of_pos (half_pos hε)]
      exact ⟨half_lt_self hε, hε⟩
    have hmid_ne : (a + ε / 2, b) ≠ (a, b) := fun h ↦ by
      have : a + ε / 2 = a := congrArg Prod.fst h
      linarith
    refine ⟨(a + ε / 2, b), ⟨hmid_ball, hmid_ne⟩, fun z ⟨hzB, hz_ne⟩ ↦ ?_⟩
    have hz_lt : |z.1 - a| < ε ∧ |z.2 - b| < ε :=
      (mem_ball_linfty_iff a b z.1 z.2 ε).mp hzB
    have hseg : ∀ p q : ℝ × ℝ, p ∈ B → q ∈ B →
        (∀ t ∈ unitInterval, ((1 - (t : ℝ)) • p + (t : ℝ) • q) ∈ Bpunct) →
        JoinedIn Bpunct p q := fun p q _ _ hmem ↦
      ⟨⟨⟨fun t ↦ (1 - (t : ℝ)) • p + (t : ℝ) • q,
        ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
          (continuous_subtype_val.smul continuous_const)⟩,
        by simp, by simp⟩, fun t ↦ hmem t t.2⟩
    have hpt_ball : ∀ x₁ y₁ x₂ y₂ : ℝ, |x₁ - a| < ε → |y₁ - b| < ε →
        |x₂ - a| < ε → |y₂ - b| < ε → ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
        (1 - t) • (x₁, y₁) + t • (x₂, y₂) ∈ B := by
      intro x₁ y₁ x₂ y₂ hx₁ hy₁ hx₂ hy₂ t ht0 ht1
      change ((1 - t) * x₁ + t * x₂, (1 - t) * y₁ + t * y₂) ∈ Metric.ball (a, b) ε
      rw [mem_ball_linfty_iff]
      have hmt : 0 ≤ 1 - t := by linarith
      have hcomb : ∀ u₁ u₂ c : ℝ, |u₁ - c| < ε → |u₂ - c| < ε →
          |(1 - t) * u₁ + t * u₂ - c| < ε := fun u₁ u₂ c h1 h2 ↦ by
        have heq : (1 - t) * u₁ + t * u₂ - c = (1 - t) * (u₁ - c) + t * (u₂ - c) := by ring
        rw [heq]
        have hle := abs_add_le ((1 - t) * (u₁ - c)) (t * (u₂ - c))
        rw [abs_mul, abs_mul, abs_of_nonneg hmt, abs_of_nonneg ht0] at hle
        rcases eq_or_lt_of_le ht0 with rfl | ht_pos
        · simpa using h1
        · rcases eq_or_lt_of_le ht1 with rfl | ht_lt
          · simpa using h2
          · have h1' : (1 - t) * |u₁ - c| < (1 - t) * ε :=
              mul_lt_mul_of_pos_left h1 (sub_pos.mpr ht_lt)
            have h2' : t * |u₂ - c| < t * ε := mul_lt_mul_of_pos_left h2 ht_pos
            linarith
      exact ⟨hcomb x₁ x₂ a hx₁ hx₂, hcomb y₁ y₂ b hy₁ hy₂⟩
    have ha_half : |a + ε / 2 - a| < ε := by
      rw [add_sub_cancel_left, abs_of_pos (half_pos hε)]; exact half_lt_self hε
    have hb_half : |b + ε / 2 - b| < ε := by
      rw [add_sub_cancel_left, abs_of_pos (half_pos hε)]; exact half_lt_self hε
    have hb_zero : |b - b| < ε := by simpa
    by_cases hz2_eq : z.2 = b
    · have hz1_ne : z.1 ≠ a := fun h1 ↦ hz_ne (Prod.ext h1 hz2_eq)
      have h_top : (a + ε / 2, b + ε / 2) ∈ B := by
        change (a + ε / 2, b + ε / 2) ∈ Metric.ball (a, b) ε
        exact (mem_ball_linfty_iff _ _ _ _ _).mpr ⟨ha_half, hb_half⟩
      have h_ztop : (z.1, b + ε / 2) ∈ B := by
        change (z.1, b + ε / 2) ∈ Metric.ball (a, b) ε
        exact (mem_ball_linfty_iff _ _ _ _ _).mpr ⟨hz_lt.1, hb_half⟩
      refine ((hseg _ _ hmid_ball h_top fun t ht ↦ ⟨hpt_ball _ _ _ _ ha_half hb_zero ha_half
          hb_half t ht.1 ht.2, fun h ↦ ?_⟩).trans
        (hseg _ _ h_top h_ztop fun t ht ↦ ⟨hpt_ball _ _ _ _ ha_half hb_half hz_lt.1
          hb_half t ht.1 ht.2, fun h ↦ ?_⟩)).trans
        (hseg _ _ h_ztop hzB fun t ht ↦ ⟨hpt_ball _ _ _ _ hz_lt.1 hb_half hz_lt.1 hz_lt.2
          t ht.1 ht.2, fun h ↦ ?_⟩)
      · have : (1 - (t : ℝ)) * (a + ε / 2) + (t : ℝ) * (a + ε / 2) = a :=
          congrArg Prod.fst h
        linarith
      · have : (1 - (t : ℝ)) * (b + ε / 2) + (t : ℝ) * (b + ε / 2) = b :=
          congrArg Prod.snd h
        linarith
      · have : (1 - (t : ℝ)) * z.1 + (t : ℝ) * z.1 = a := congrArg Prod.fst h
        exact hz1_ne (by linarith)
    · have h_midz : (a + ε / 2, z.2) ∈ B := by
        change (a + ε / 2, z.2) ∈ Metric.ball (a, b) ε
        exact (mem_ball_linfty_iff _ _ _ _ _).mpr ⟨ha_half, hz_lt.2⟩
      refine (hseg _ _ hmid_ball h_midz fun t ht ↦ ⟨hpt_ball _ _ _ _ ha_half hb_zero ha_half
          hz_lt.2 t ht.1 ht.2, fun h ↦ ?_⟩).trans
        (hseg _ _ h_midz hzB fun t ht ↦ ⟨hpt_ball _ _ _ _ ha_half hz_lt.2 hz_lt.1 hz_lt.2
          t ht.1 ht.2, fun h ↦ ?_⟩)
      · have : (1 - (t : ℝ)) * (a + ε / 2) + (t : ℝ) * (a + ε / 2) = a :=
          congrArg Prod.fst h
        linarith
      · have : (1 - (t : ℝ)) * z.2 + (t : ℝ) * z.2 = b := congrArg Prod.snd h
        exact hz2_eq (by linarith)
  have hWpunct_eq : φ.symm '' Bpunct = W \ {x₀} := by
    ext y
    constructor
    · rintro ⟨q, ⟨hqB, hq_ne⟩, rfl⟩
      refine ⟨⟨q, hqB, rfl⟩, ?_⟩
      intro hy
      apply hq_ne
      rw [Set.mem_singleton_iff, ← hy, φ.right_inv (hball hqB)]
    · rintro ⟨⟨q, hqB, rfl⟩, hy_ne⟩
      refine ⟨q, ⟨hqB, ?_⟩, rfl⟩
      intro hq
      apply hy_ne
      rw [Set.mem_singleton_iff] at hq
      rw [Set.mem_singleton_iff, hq, φ.left_inv hx₀]
  have hWpunct_conn : IsConnected (W \ {x₀}) := by
    rw [← hWpunct_eq]
    exact hBpunct_pc.isConnected.image φ.symm
      (φ.continuousOn_invFun.mono (fun q hq ↦ hball hq.1))
  obtain ⟨y₀, hy₀⟩ := hWpunct_conn.nonempty
  refine ⟨⟨y₀, hy₀.2⟩, ?_⟩
  rw [isPreconnected_iff_subset_of_disjoint]
  intro U V hU hV hcov hdisj
  have hW_sub_cov : W \ {x₀} ⊆ U ∪ V := fun y hy ↦ hcov hy.2
  have hW_disj : (W \ {x₀}) ∩ (U ∩ V) = ∅ := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨⟨_, hzx⟩, hzU, hzV⟩
    exact Set.eq_empty_iff_forall_notMem.mp hdisj z ⟨hzx, hzU, hzV⟩
  rcases isPreconnected_iff_subset_of_disjoint.mp hWpunct_conn.isPreconnected U V hU hV
      hW_sub_cov hW_disj with hWU | hWV
  · left
    let U' : Set X := insert x₀ ({x₀}ᶜ ∩ U)
    let V' : Set X := {x₀}ᶜ ∩ V
    have hV'_open : IsOpen V' := isClosed_singleton.isOpen_compl.inter hV
    have hU'_open : IsOpen U' := by
      have hU'_eq : U' = U ∪ W := by
        ext z
        by_cases hzx : z = x₀
        · subst hzx; simp [U', hx₀W]
        · constructor
          · rintro (rfl | ⟨-, hzU⟩)
            · exact False.elim (hzx rfl)
            · exact Or.inl hzU
          · rintro (hzU | hzW)
            · exact Or.inr ⟨hzx, hzU⟩
            · exact Or.inr ⟨hzx, hWU ⟨hzW, hzx⟩⟩
      rw [hU'_eq]
      exact hU.union hW_open
    have hUV'_univ : U' ∪ V' = Set.univ := by
      ext z
      simp only [Set.mem_univ, iff_true]
      by_cases hzx : z = x₀
      · subst hzx; exact Or.inl (Set.mem_insert _ _)
      · rcases hcov hzx with hzU | hzV
        · exact Or.inl (Set.mem_insert_of_mem _ ⟨hzx, hzU⟩)
        · exact Or.inr ⟨hzx, hzV⟩
    have hUV'_disj : Disjoint U' V' := by
      rw [Set.disjoint_left]
      rintro z (rfl | ⟨hzx, hzU⟩) ⟨hzx', hzV⟩
      · exact hzx' rfl
      · exact Set.eq_empty_iff_forall_notMem.mp hdisj z ⟨hzx, hzU, hzV⟩
    have hV'_empty : V' = ∅ := by
      by_contra hne
      obtain ⟨z, hz1, hz2⟩ := nonempty_inter hU'_open hV'_open hUV'_univ
        ⟨x₀, Set.mem_insert _ _⟩ (Set.nonempty_iff_ne_empty.mpr hne)
      exact Set.disjoint_left.mp hUV'_disj hz1 hz2
    intro z hz
    rcases hcov hz with hzU | hzV
    · exact hzU
    · exact False.elim (Set.eq_empty_iff_forall_notMem.mp hV'_empty z ⟨hz, hzV⟩)
  · right
    let U' : Set X := {x₀}ᶜ ∩ U
    let V' : Set X := insert x₀ ({x₀}ᶜ ∩ V)
    have hU'_open : IsOpen U' := isClosed_singleton.isOpen_compl.inter hU
    have hV'_open : IsOpen V' := by
      have hV'_eq : V' = V ∪ W := by
        ext z
        by_cases hzx : z = x₀
        · subst hzx; simp [V', hx₀W]
        · constructor
          · rintro (rfl | ⟨-, hzV⟩)
            · exact False.elim (hzx rfl)
            · exact Or.inl hzV
          · rintro (hzV | hzW)
            · exact Or.inr ⟨hzx, hzV⟩
            · exact Or.inr ⟨hzx, hWV ⟨hzW, hzx⟩⟩
      rw [hV'_eq]
      exact hV.union hW_open
    have hUV'_univ : U' ∪ V' = Set.univ := by
      ext z
      simp only [Set.mem_univ, iff_true]
      by_cases hzx : z = x₀
      · subst hzx; exact Or.inr (Set.mem_insert _ _)
      · rcases hcov hzx with hzU | hzV
        · exact Or.inl ⟨hzx, hzU⟩
        · exact Or.inr (Set.mem_insert_of_mem _ ⟨hzx, hzV⟩)
    have hUV'_disj : Disjoint U' V' := by
      rw [Set.disjoint_left]
      rintro z ⟨hzx, hzU⟩ (rfl | ⟨_, hzV⟩)
      · exact hzx rfl
      · exact Set.eq_empty_iff_forall_notMem.mp hdisj z ⟨hzx, hzU, hzV⟩
    have hU'_empty : U' = ∅ := by
      by_contra hne
      obtain ⟨z, hz1, hz2⟩ := nonempty_inter hU'_open hV'_open hUV'_univ
        (Set.nonempty_iff_ne_empty.mpr hne) ⟨x₀, Set.mem_insert _ _⟩
      exact Set.disjoint_left.mp hUV'_disj hz1 hz2
    intro z hz
    rcases hcov hz with hzU | hzV
    · exact False.elim (Set.eq_empty_iff_forall_notMem.mp hU'_empty z ⟨hz, hzU⟩)
    · exact hzV

/-- Removing any finite subset `F` from a connected topological surface `X` leaves a connected
subset `Fᶜ`. -/
theorem isConnected_compl_finite {X : Type*} [TopologicalSpace X]
    [IsTopologicalSurface X] [ConnectedSpace X] {F : Set X} (hF : F.Finite) :
    IsConnected (Fᶜ : Set X) := by
  induction F, hF using Set.Finite.induction_on with
  | empty =>
    rw [Set.compl_empty]
    exact isConnected_univ
  | @insert a s ha hs ih =>
    have _ : IsTopologicalSurface ↥(sᶜ) := hs.isTopologicalSurface_compl
    have _ : ConnectedSpace ↥(sᶜ) := isConnected_iff_connectedSpace.mp ih
    have hsub : IsConnected (({(⟨a, ha⟩ : ↥(sᶜ))} : Set ↥(sᶜ))ᶜ) :=
      isConnected_compl_singleton (X := ↥(sᶜ)) ⟨a, ha⟩
    have himg : (Subtype.val '' (({(⟨a, ha⟩ : ↥(sᶜ))} : Set ↥(sᶜ))ᶜ)) = (insert a s)ᶜ := by
      ext x
      simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_singleton_iff, Subtype.exists,
        Subtype.mk.injEq, Set.mem_insert_iff]
      constructor
      · rintro ⟨y, hy, hne, rfl⟩ (rfl | hys)
        · exact hne rfl
        · exact hy hys
      · intro hx; exact ⟨x, fun h ↦ hx (Or.inr h), fun h ↦ hx (Or.inl h), rfl⟩
    rw [← himg]
    exact hsub.image Subtype.val continuous_subtype_val.continuousOn

/-- Removing any finite subset `F` from a connected topological surface `X` leaves a
path-connected subset `Fᶜ`. -/
theorem isPathConnected_compl_finite {X : Type*} [TopologicalSpace X]
    [IsTopologicalSurface X] [ConnectedSpace X] {F : Set X} (hF : F.Finite) :
    IsPathConnected (Fᶜ : Set X) := by
  have _ : IsTopologicalSurface ↥(Fᶜ) := hF.isTopologicalSurface_compl
  have hc : ConnectedSpace ↥(Fᶜ) :=
    isConnected_iff_connectedSpace.mp (isConnected_compl_finite hF)
  exact isPathConnected_iff_pathConnectedSpace.mpr
    ((IsTopologicalSurface.connectedSpace_iff_pathConnectedSpace ↥(Fᶜ)).mp hc)

private lemma exists_disjoint_fin_config_surface {X : Type*} [TopologicalSpace X]
    [IsTopologicalSurface X] [ConnectedSpace X] {S : Set X} (hS : S.Finite) :
    ∀ n : ℕ, ∃ r : OrderedConfigurationSpace X (Fin n), ∀ i, r i ∉ S
  | 0 => ⟨default, fun i ↦ i.elim0⟩
  | n + 1 => by
    obtain ⟨r, hr⟩ := exists_disjoint_fin_config_surface hS n
    have hfin : (S ∪ Set.range r).Finite := hS.union (Set.finite_range r)
    have _ : Infinite X := IsTopologicalSurface.infinite X
    obtain ⟨x, hx⟩ := hfin.infinite_compl.nonempty
    have hsnoc : Function.Injective (Fin.snoc (⇑r) x) :=
      Fin.lastCases
        (Fin.lastCases (fun _ ↦ rfl) fun j' hij ↦ by
          rw [Fin.snoc_last, Fin.snoc_castSucc] at hij
          exact False.elim (hx (Or.inr ⟨j', hij.symm⟩)))
        fun i' ↦ Fin.lastCases
          (fun hij ↦ by
            rw [Fin.snoc_castSucc, Fin.snoc_last] at hij
            exact False.elim (hx (Or.inr ⟨i', hij⟩)))
          fun j' hij ↦ by
            rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at hij
            exact congrArg Fin.castSucc (r.injective hij)
    refine ⟨⟨Fin.snoc (⇑r) x, hsnoc⟩, Fin.lastCases ?_ fun i' ↦ ?_⟩
    · simpa [Fin.snoc_last] using fun h ↦ hx (Or.inl h)
    · simpa [Fin.snoc_castSucc] using hr i'

private lemma update_injective_of_forall_ne_surface {X : Type*} {n : ℕ}
    (p : OrderedConfigurationSpace X (Fin n)) (k : Fin n) {x : X}
    (hx : ∀ i ≠ k, p i ≠ x) :
    Function.Injective (Function.update (⇑p) k x) := fun i j hij ↦ by
  classical
  by_cases hik : i = k <;> by_cases hjk : j = k
  · rw [hik, hjk]
  · subst hik; rw [Function.update_self, Function.update_of_ne hjk] at hij
    exact False.elim (hx j hjk hij.symm)
  · subst hjk; rw [Function.update_self, Function.update_of_ne hik] at hij
    exact False.elim (hx i hik hij)
  · rw [Function.update_of_ne hik, Function.update_of_ne hjk] at hij
    exact p.injective hij

private lemma joined_update_surface {X : Type*} [TopologicalSpace X]
    [IsTopologicalSurface X] [ConnectedSpace X] {n : ℕ}
    (p : OrderedConfigurationSpace X (Fin n)) (k : Fin n) {x : X}
    (hx : ∀ i ≠ k, p i ≠ x) :
    Joined p ⟨Function.update (⇑p) k x, update_injective_of_forall_ne_surface p k hx⟩ := by
  classical
  have hF : ((⇑p) '' {i : Fin n | i ≠ k}).Finite := Set.toFinite _
  obtain ⟨γ, hγ⟩ := (isPathConnected_compl_finite hF).joinedIn
    (p k) (fun ⟨i, hi, hik⟩ ↦ hi (p.injective hik)) x (fun ⟨i, hi, hix⟩ ↦ hx i hi hix)
  refine ⟨⟨⟨fun t ↦ ⟨Function.update (⇑p) k (γ t),
      update_injective_of_forall_ne_surface p k fun i hi hix ↦ hγ t ⟨i, hi, hix⟩⟩,
    OrderedConfigurationSpace.continuous_iff.mpr fun i ↦ ?_⟩,
    by ext i; simp, by ext i; simp⟩⟩
  by_cases hik : i = k
  · subst hik
    simpa only [OrderedConfigurationSpace.mk_apply, Function.update_self] using
      γ.continuous
  · simpa only [OrderedConfigurationSpace.mk_apply, Function.update_of_ne hik] using
      continuous_const

private lemma joined_of_disjoint_ranges_surface {X : Type*} [TopologicalSpace X]
    [IsTopologicalSurface X] [ConnectedSpace X] {n : ℕ} :
    ∀ (m : ℕ), m ≤ n → ∀ (p q : OrderedConfigurationSpace X (Fin n)),
      (∀ (i j : Fin n), (j : ℕ) < m → p i ≠ q j) →
      (∀ k : Fin n, m ≤ (k : ℕ) → p k = q k) → Joined p q
  | 0, _, p, q, _, heq =>
    (OrderedConfigurationSpace.ext fun k ↦ heq k (Nat.zero_le _)) ▸ Joined.refl p
  | m + 1, hm, p, q, hdisj, heq => by
    classical
    let km : Fin n := ⟨m, hm⟩
    refine (joined_update_surface p km fun i _ ↦ hdisj i km (Nat.lt_succ_self m)).trans
      (joined_of_disjoint_ranges_surface m (Nat.le_of_succ_le hm) _ q
        (fun i j hj ↦ ?_) fun k hk ↦ ?_)
    · by_cases hik : i = km
      · subst hik; rw [OrderedConfigurationSpace.mk_apply, Function.update_self]
        exact q.apply_ne (Fin.ne_of_gt hj)
      · rw [OrderedConfigurationSpace.mk_apply, Function.update_of_ne hik]
        exact hdisj i j (Nat.lt_succ_of_lt hj)
    · rcases eq_or_lt_of_le hk with hkm | hgt
      · have hk' : k = km := Fin.ext hkm.symm
        subst hk'; rw [OrderedConfigurationSpace.mk_apply, Function.update_self]
      · rw [OrderedConfigurationSpace.mk_apply, Function.update_of_ne (Fin.ne_of_gt hgt)]
        exact heq k hgt

/-- On any connected topological surface `X` (without boundary) and any finite index type `I`,
`OrderedConfigurationSpace X I` is nonempty and path-connected. -/
theorem pathConnectedSpace_orderedConfigurationSpace (X : Type*) [TopologicalSpace X]
    [IsTopologicalSurface X] [ConnectedSpace X] (I : Type*) [Finite I] :
    PathConnectedSpace (OrderedConfigurationSpace X I) := by
  suffices PathConnectedSpace (OrderedConfigurationSpace X (Fin (Nat.card I))) from
    (OrderedConfigurationSpace.reindexHomeomorph (Finite.equivFin I)).pathConnectedSpace
  obtain ⟨p₀, _⟩ := exists_disjoint_fin_config_surface (X := X) Set.finite_empty (Nat.card I)
  refine ⟨⟨p₀⟩, fun p q ↦ ?_⟩
  obtain ⟨r, hr⟩ := exists_disjoint_fin_config_surface
    ((Set.finite_range p).union (Set.finite_range q)) (Nat.card I)
  exact (joined_of_disjoint_ranges_surface (Nat.card I) le_rfl p r
    (fun i j _ h ↦ hr j (Or.inl ⟨i, h⟩)) fun k hk ↦ absurd hk (not_le_of_gt k.isLt)).trans
    (joined_of_disjoint_ranges_surface (Nat.card I) le_rfl q r
      (fun i j _ h ↦ hr j (Or.inr ⟨i, h⟩)) fun k hk ↦ absurd hk (not_le_of_gt k.isLt)).symm

end IsTopologicalSurface

/-! ### 3. Path-Connectedness of Configuration Spaces on Connected Surfaces with Boundary -/

namespace TopologicalSpace.IsSurfaceWithBoundary

/-- Every nonempty topological $2$-manifold with boundary is infinite. -/
theorem infinite {X : Type*} [TopologicalSpace X] [Nonempty X] (hX : IsSurfaceWithBoundary X) :
    Infinite X := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨φ, hx⟩ := hX.exists_chart x
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp φ.open_target (φ x) (φ.map_source hx)
  let seqPt : ℕ → ℝ × Set.Ici (0 : ℝ) := fun n ↦ ((φ x).1 + ε / ((n : ℝ) + 2), (φ x).2)
  have hmem_tgt : ∀ n : ℕ, seqPt n ∈ φ.target := fun n ↦ by
    apply hball
    have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hn2 : (1 : ℝ) < (n : ℝ) + 2 := by linarith
    have hpos : 0 < ε / ((n : ℝ) + 2) := div_pos hε (by linarith)
    rw [Metric.mem_ball, Prod.dist_eq, dist_self, Real.dist_eq, add_sub_cancel_left,
      abs_of_pos hpos, max_eq_left hpos.le]
    exact div_lt_self hε hn2
  refine Infinite.of_injective (fun n : ℕ ↦ φ.symm (seqPt n)) fun m n hmn ↦ ?_
  have hseq : seqPt m = seqPt n :=
    (φ.right_inv (hmem_tgt m)).symm.trans ((congrArg φ hmn).trans (φ.right_inv (hmem_tgt n)))
  have hdiv : ε / ((m : ℝ) + 2) = ε / ((n : ℝ) + 2) := add_left_cancel (congrArg Prod.fst hseq)
  have hm0 : (m : ℝ) + 2 ≠ 0 := by positivity
  have hn0 : (n : ℝ) + 2 ≠ 0 := by positivity
  have hdenom : (m : ℝ) + 2 = (n : ℝ) + 2 :=
    mul_left_cancel₀ hε.ne' ((div_eq_div_iff hm0 hn0).mp hdiv).symm
  exact Nat.cast_injective (add_right_cancel hdenom)

/-- Over any nonempty topological $2$-manifold with boundary `X` and finite index set `I`,
`OrderedConfigurationSpace X I` is nonempty. -/
theorem nonempty_orderedConfigurationSpace {X : Type*} [TopologicalSpace X] [Nonempty X]
    (hX : IsSurfaceWithBoundary X) (I : Type*) [Finite I] :
    Nonempty (OrderedConfigurationSpace X I) := by
  have _ : Infinite X := hX.infinite
  let e := Finite.equivFin I
  exact ⟨⟨(Infinite.natEmbedding X) ∘ Fin.val ∘ e,
    (Infinite.natEmbedding X).injective.comp (Fin.val_injective.comp e.injective)⟩⟩

private def openUpperHalfPlaneChart :
    OpenPartialHomeomorph (ℝ × Set.Ici (0 : ℝ)) (ℝ × ℝ) where
  toFun q := (q.1, q.2.1)
  invFun r := (r.1, ⟨max 0 r.2, le_max_left 0 r.2⟩)
  source := {q | 0 < q.2.1}
  target := {r | 0 < r.2}
  map_source' _ hq := hq
  map_target' _ hr := lt_max_of_lt_right (b := (0 : ℝ)) hr
  left_inv' _ hq := Prod.ext rfl (Subtype.ext (max_eq_right (le_of_lt hq)))
  right_inv' _ hr := Prod.ext rfl (max_eq_right (le_of_lt hr))
  open_source := isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd)
  open_target := isOpen_lt continuous_const continuous_snd
  continuousOn_toFun :=
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).continuousOn
  continuousOn_invFun :=
    (continuous_fst.prodMk
      (Continuous.subtype_mk (continuous_const.max continuous_snd) _)).continuousOn

/-- The manifold interior `(manifoldBoundary2 X)ᶜ` of a topological $2$-manifold with boundary `X`
is an open subset of `X`. -/
theorem isOpen_compl_manifoldBoundary2 {X : Type*} [TopologicalSpace X]
    (hX : IsSurfaceWithBoundary X) : IsOpen ((manifoldBoundary2 X)ᶜ : Set X) := by
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  obtain ⟨φ, hxφ⟩ := hX.exists_chart x
  have hpos : 0 < (φ x).2.1 :=
    lt_of_le_of_ne (φ x).2.2 fun h0 ↦ hx ⟨φ, hxφ, h0.symm⟩
  let ψ := φ.trans openUpperHalfPlaneChart
  refine ⟨ψ.source, fun y hy ↦ notMem_manifoldBoundary2_of_exists_planeChart ψ hy,
    ψ.open_source, ?_⟩
  exact ⟨hxφ, hpos⟩

/-- The manifold interior `↥((manifoldBoundary2 X)ᶜ)` of a topological $2$-manifold with boundary
`X` is a topological surface without boundary (`IsTopologicalSurface`). -/
theorem isTopologicalSurface_compl_manifoldBoundary2 {X : Type*} [TopologicalSpace X]
    (hX : IsSurfaceWithBoundary X) :
    IsTopologicalSurface ↥((manifoldBoundary2 X)ᶜ : Set X) := by
  let _ : T2Space X := hX.t2Space
  let _ : SecondCountableTopology X := hX.secondCountableTopology
  refine
    { exists_openPartialHomeomorph := fun ⟨x, hx⟩ ↦ ?_ }
  obtain ⟨φ, hxφ⟩ := hX.exists_chart x
  have hpos : 0 < (φ x).2.1 :=
    lt_of_le_of_ne (φ x).2.2 fun h0 ↦ hx ⟨φ, hxφ, h0.symm⟩
  let ψ := φ.trans openUpperHalfPlaneChart
  let _ : Nonempty ↥((manifoldBoundary2 X)ᶜ : Set X) := ⟨⟨x, hx⟩⟩
  let emb := hX.isOpen_compl_manifoldBoundary2.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph
  refine ⟨emb.trans ψ, ?_⟩
  refine ⟨trivial, hxφ, ?_⟩
  exact hpos

/-- Every topological $2$-manifold with boundary is locally path-connected. -/
theorem locallyPathConnectedSpace {X : Type*} [TopologicalSpace X]
    (hX : IsSurfaceWithBoundary X) : LocallyPathConnectedSpace X := by
  have hconv : Convex ℝ (Set.univ ×ˢ Set.Ici (0 : ℝ)) :=
    (convex_univ (𝕜 := ℝ) (E := ℝ)).prod (convex_Ici (0 : ℝ))
  have eHP : (ℝ × Set.Ici (0 : ℝ)) ≃ₜ ↥(Set.univ ×ˢ Set.Ici (0 : ℝ)) :=
    { toFun := fun q ↦ ⟨(q.1, q.2.1), trivial, q.2.2⟩
      invFun := fun p ↦ (p.1.1, ⟨p.1.2, p.2.2⟩)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun :=
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).subtype_mk _
      continuous_invFun :=
        (continuous_fst.comp continuous_subtype_val).prodMk
          (Continuous.subtype_mk (continuous_snd.comp continuous_subtype_val) _) }
  have _ : LocallyPathConnectedSpace ↥(Set.univ ×ˢ Set.Ici (0 : ℝ)) :=
    hconv.locallyPathConnectedSpace
  have _ : LocallyPathConnectedSpace (ℝ × Set.Ici (0 : ℝ)) :=
    eHP.symm.locallyPathConnectedSpace
  have hbasis : ∀ x : X, (nhds x).HasBasis
      (fun s : Set (ℝ × Set.Ici (0 : ℝ)) ↦
        let φ := (hX.exists_chart x).choose
        s ∈ nhds (φ x) ∧ IsPathConnected s ∧ s ⊆ φ.target)
      (fun s ↦ (hX.exists_chart x).choose.symm '' s) := fun x ↦ by
    set φ := (hX.exists_chart x).choose
    have hx : x ∈ φ.source := (hX.exists_chart x).choose_spec
    rw [← φ.symm_map_nhds_eq hx]
    exact (pathConnected_subset_basis φ.open_target (φ.map_source hx)).map φ.symm
  refine .of_bases hbasis ?_
  rintro x s ⟨-, hspc, hst⟩
  exact hspc.image' ((hX.exists_chart x).choose.continuousOn_symm.mono hst)

/-- On any connected topological $2$-manifold with boundary `X`, the manifold interior
`↥((manifoldBoundary2 X)ᶜ)` is path-connected (and nonempty). -/
theorem pathConnectedSpace_compl_manifoldBoundary2 {X : Type*} [TopologicalSpace X]
    [ConnectedSpace X] (hX : IsSurfaceWithBoundary X) :
    PathConnectedSpace ↥((manifoldBoundary2 X)ᶜ : Set X) := by
  have _ : IsTopologicalSurface ↥((manifoldBoundary2 X)ᶜ : Set X) :=
    hX.isTopologicalSurface_compl_manifoldBoundary2
  rw [← isPathConnected_iff_pathConnectedSpace]
  set intX : Set X := (manifoldBoundary2 X)ᶜ
  have hlocal : ∀ x : X, ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ IsPathConnected (W ∩ intX) := fun x ↦ by
    obtain ⟨φ, hxφ⟩ := hX.exists_chart x
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp φ.open_target (φ x) (φ.map_source hxφ)
    let B : Set (ℝ × Set.Ici (0 : ℝ)) := Metric.ball (φ x) ε
    let W : Set X := φ.symm '' B
    have hW_open : IsOpen W := φ.symm.isOpen_image_of_subset_source isOpen_ball hball
    have hxW : x ∈ W := ⟨φ x, Metric.mem_ball_self hε, φ.left_inv hxφ⟩
    let Bint : Set (ℝ × Set.Ici (0 : ℝ)) := {q ∈ B | 0 < q.2.1}
    have hBint_eq : φ.symm '' Bint = W ∩ intX := by
      ext z
      constructor
      · rintro ⟨q, ⟨hqB, hqpos⟩, rfl⟩
        refine ⟨⟨q, hqB, rfl⟩, ?_⟩
        let ψ := φ.trans openUpperHalfPlaneChart
        refine notMem_manifoldBoundary2_of_exists_planeChart ψ ⟨φ.map_target (hball hqB), ?_⟩
        change φ (φ.symm q) ∈ openUpperHalfPlaneChart.source
        rw [φ.right_inv (hball hqB)]
        exact hqpos
      · rintro ⟨⟨q, hqB, rfl⟩, hz_int⟩
        refine ⟨q, ⟨hqB, ?_⟩, rfl⟩
        refine lt_of_le_of_ne q.2.2 fun h0 ↦ hz_int ⟨φ, φ.map_target (hball hqB), ?_⟩
        rw [φ.right_inv (hball hqB)]
        exact h0.symm
    have hBint_pc : IsPathConnected Bint := by
      have hφx_nonneg : (0 : ℝ) ≤ (φ x).2.1 := (φ x).2.2
      let q₀ : ℝ × Set.Ici (0 : ℝ) := ((φ x).1, ⟨(φ x).2.1 + ε / 2, add_nonneg hφx_nonneg
        (half_pos hε).le⟩)
      have hq₀_pos : 0 < q₀.2.1 := add_pos_of_nonneg_of_pos hφx_nonneg (half_pos hε)
      have hq₀ : q₀ ∈ Bint := by
        refine ⟨?_, hq₀_pos⟩
        rw [Metric.mem_ball, Prod.dist_eq, dist_self, Subtype.dist_eq, Real.dist_eq,
          add_sub_cancel_left, abs_of_pos (half_pos hε), max_eq_right (half_pos hε).le]
        exact half_lt_self hε
      refine ⟨q₀, hq₀, fun q ⟨hqB, hqpos⟩ ↦ ?_⟩
      have hq1 : |q.1 - (φ x).1| < ε :=
        lt_of_le_of_lt (le_max_left _ _)
          (by simpa [B, Metric.mem_ball, Prod.dist_eq, Subtype.dist_eq, Real.dist_eq] using hqB)
      have hq2 : |q.2.1 - (φ x).2.1| < ε :=
        lt_of_le_of_lt (le_max_right _ _)
          (by simpa [B, Metric.mem_ball, Prod.dist_eq, Subtype.dist_eq, Real.dist_eq] using hqB)
      let seg : unitInterval → ℝ × Set.Ici (0 : ℝ) := fun t ↦
        ((1 - (t : ℝ)) * q₀.1 + (t : ℝ) * q.1,
         ⟨max 0 ((1 - (t : ℝ)) * q₀.2.1 + (t : ℝ) * q.2.1), le_max_left _ _⟩)
      have hseg_cont : Continuous seg :=
        (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
          (continuous_subtype_val.mul continuous_const)).prodMk
          (Continuous.subtype_mk
            (continuous_const.max
              (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
                (continuous_subtype_val.mul continuous_const))) _)
      refine ⟨⟨⟨seg, hseg_cont⟩,
        Prod.ext (by dsimp [seg]; simp)
          (Subtype.ext (by dsimp [seg]; simp [max_eq_right hq₀_pos.le])),
        Prod.ext (by dsimp [seg]; simp)
          (Subtype.ext (by dsimp [seg]; simp [max_eq_right hqpos.le]))⟩, fun t ↦ ?_⟩
      have ht0 : 0 ≤ (t : ℝ) := t.2.1
      have ht1 : (t : ℝ) ≤ 1 := t.2.2
      have hpos_t : 0 < (1 - (t : ℝ)) * q₀.2.1 + (t : ℝ) * q.2.1 := by
        by_cases ht : (t : ℝ) = 1
        · rw [ht]; simpa using hqpos
        · have h1mt : 0 < 1 - (t : ℝ) := sub_pos.mpr (lt_of_le_of_ne ht1 ht)
          have h1 : 0 < (1 - (t : ℝ)) * q₀.2.1 := mul_pos h1mt hq₀_pos
          have h2 : 0 ≤ (t : ℝ) * q.2.1 := mul_nonneg ht0 q.2.2
          linarith
      refine ⟨?_, by dsimp [seg]; rwa [max_eq_right hpos_t.le]⟩
      rw [Metric.mem_ball, Prod.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq]
      dsimp [seg]
      rw [max_eq_right hpos_t.le]
      have hd1 : |(1 - (t : ℝ)) * q₀.1 + (t : ℝ) * q.1 - (φ x).1| < ε := by
        have heq : (1 - (t : ℝ)) * q₀.1 + (t : ℝ) * q.1 - (φ x).1 =
            (t : ℝ) * (q.1 - (φ x).1) := by dsimp [q₀]; ring
        rw [heq, abs_mul, abs_of_nonneg ht0]
        nlinarith [abs_nonneg (q.1 - (φ x).1)]
      have hd2 : |(1 - (t : ℝ)) * q₀.2.1 + (t : ℝ) * q.2.1 - (φ x).2.1| < ε := by
        have heq : (1 - (t : ℝ)) * q₀.2.1 + (t : ℝ) * q.2.1 - (φ x).2.1 =
            (1 - (t : ℝ)) * (ε / 2) + (t : ℝ) * (q.2.1 - (φ x).2.1) := by dsimp [q₀]; ring
        rw [heq]
        have htri := abs_add_le ((1 - (t : ℝ)) * (ε / 2)) ((t : ℝ) * (q.2.1 - (φ x).2.1))
        have hmt : 0 ≤ 1 - (t : ℝ) := by linarith
        rw [abs_mul, abs_mul, abs_of_nonneg hmt, abs_of_nonneg ht0,
          abs_of_pos (half_pos hε)] at htri
        rcases eq_or_lt_of_le ht0 with ht_z | ht_pos
        · have : (t : ℝ) = 0 := ht_z.symm; rw [this] at htri ⊢; linarith
        · rcases eq_or_lt_of_le ht1 with ht_o | ht_lt1
          · rw [ht_o]; simpa using hq2
          · have hmul : (t : ℝ) * |q.2.1 - (φ x).2.1| < (t : ℝ) * ε :=
              mul_lt_mul_of_pos_left hq2 ht_pos
            have hhalf : (1 - (t : ℝ)) * (ε / 2) ≤ (1 - (t : ℝ)) * ε :=
              mul_le_mul_of_nonneg_left (by linarith) hmt
            linarith
      exact max_lt hd1 hd2
    refine ⟨W, hW_open, hxW, ?_⟩
    rw [← hBint_eq]
    exact hBint_pc.image' (φ.continuousOn_symm.mono fun q hq ↦ hball hq.1)
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  choose W hWo hxW hWpc using hlocal
  choose z hz using fun x ↦ (hWpc x).nonempty
  have hrel : ∀ x : X, JoinedIn intX (z x₀) (z x) := by
    let P : X → X → Prop := fun a b ↦ JoinedIn intX (z a) (z b)
    have hsymm : Std.Symm P := ⟨fun _ _ h ↦ h.symm⟩
    have htrans : IsTrans X P := ⟨fun _ _ _ h1 h2 ↦ h1.trans h2⟩
    refine PreconnectedSpace.induction₂ P (fun a ↦ ?_) htrans x₀
    refine Filter.mem_of_superset ((hWo a).mem_nhds (hxW a)) fun b hb ↦ ?_
    obtain ⟨φ, hbφ⟩ := hX.exists_chart b
    have hOpen_ab : IsOpen (φ '' ((W a ∩ W b) ∩ φ.source)) :=
      φ.isOpen_image_of_subset_source ((hWo a).inter (hWo b) |>.inter φ.open_source)
        Set.inter_subset_right
    obtain ⟨δ, hδ, hball_ab⟩ := Metric.isOpen_iff.mp hOpen_ab (φ b)
      ⟨b, ⟨⟨hb, hxW b⟩, hbφ⟩, rfl⟩
    have hφb_nonneg : (0 : ℝ) ≤ (φ b).2.1 := (φ b).2.2
    let q_in : ℝ × Set.Ici (0 : ℝ) := ((φ b).1, ⟨(φ b).2.1 + δ / 2, add_nonneg hφb_nonneg
      (half_pos hδ).le⟩)
    have hq_in_pos : 0 < q_in.2.1 := add_pos_of_nonneg_of_pos hφb_nonneg (half_pos hδ)
    have hq_mem : q_in ∈ φ '' ((W a ∩ W b) ∩ φ.source) := by
      apply hball_ab
      rw [Metric.mem_ball, Prod.dist_eq, dist_self, Subtype.dist_eq, Real.dist_eq,
        add_sub_cancel_left, abs_of_pos (half_pos hδ), max_eq_right (half_pos hδ).le]
      exact half_lt_self hδ
    obtain ⟨w, ⟨⟨hwWa, hwWb⟩, hwφ⟩, hw_eq⟩ := hq_mem
    have hw_int : w ∈ intX := by
      let ψ := φ.trans openUpperHalfPlaneChart
      refine notMem_manifoldBoundary2_of_exists_planeChart ψ ⟨hwφ, ?_⟩
      change φ w ∈ openUpperHalfPlaneChart.source
      rw [hw_eq]
      exact hq_in_pos
    have hj1 : JoinedIn intX (z a) w :=
      ((hWpc a).joinedIn (z a) (hz a) w ⟨hwWa, hw_int⟩).mono Set.inter_subset_right
    have hj2 : JoinedIn intX w (z b) :=
      ((hWpc b).joinedIn w ⟨hwWb, hw_int⟩ (z b) (hz b)).mono Set.inter_subset_right
    exact hj1.trans hj2
  refine ⟨z x₀, (hz x₀).2, fun y₁ hy₁ ↦ ?_⟩
  have hj1 : JoinedIn intX (z y₁) y₁ :=
    ((hWpc y₁).joinedIn (z y₁) (hz y₁) y₁ ⟨hxW y₁, hy₁⟩).mono Set.inter_subset_right
  exact (hrel y₁).trans hj1

private lemma exists_joined_interior_step {X : Type*} [TopologicalSpace X]
    (hX : IsSurfaceWithBoundary X) {n : ℕ}
    (p : OrderedConfigurationSpace X (Fin n)) (k : Fin n) :
    ∃ p' : OrderedConfigurationSpace X (Fin n),
      Joined p p' ∧ p' k ∉ manifoldBoundary2 X ∧ ∀ i ≠ k, p' i = p i := by
  classical
  by_cases hpk : p k ∉ manifoldBoundary2 X
  · exact ⟨p, Joined.refl p, hpk, fun _ _ ↦ rfl⟩
  push Not at hpk
  have _ : T2Space X := hX.t2Space
  obtain ⟨φ, hpkφ⟩ := hX.exists_chart (p k)
  let others : Set X := (⇑p) '' {i : Fin n | i ≠ k}
  have hothers_closed : IsClosed others := (Set.toFinite others).isClosed
  have hpk_notMem : p k ∉ others := fun ⟨i, hik, hip⟩ ↦ hik (p.injective hip)
  have hOpen : IsOpen (φ '' ((othersᶜ) ∩ φ.source)) :=
    φ.isOpen_image_of_subset_source (hothers_closed.isOpen_compl.inter φ.open_source)
      Set.inter_subset_right
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hOpen (φ (p k))
    ⟨p k, ⟨hpk_notMem, hpkφ⟩, rfl⟩
  have hφpk_nonneg : (0 : ℝ) ≤ (φ (p k)).2.1 := (φ (p k)).2.2
  let q_t : unitInterval → ℝ × Set.Ici (0 : ℝ) := fun t ↦
    ((φ (p k)).1, ⟨(φ (p k)).2.1 + (t : ℝ) * (ε / 2),
      add_nonneg hφpk_nonneg (mul_nonneg t.2.1 (half_pos hε).le)⟩)
  have hqt_cont : Continuous q_t :=
    continuous_const.prodMk
      (Continuous.subtype_mk
        (continuous_const.add (continuous_subtype_val.mul continuous_const)) _)
  have hqt_ball : ∀ t : unitInterval, q_t t ∈ Metric.ball (φ (p k)) ε := fun t ↦ by
    rw [Metric.mem_ball, Prod.dist_eq, dist_self, Subtype.dist_eq, Real.dist_eq]
    dsimp [q_t]
    have hnonneg : 0 ≤ (t : ℝ) * (ε / 2) := mul_nonneg t.2.1 (half_pos hε).le
    rw [add_sub_cancel_left, abs_of_nonneg hnonneg, max_eq_right hnonneg]
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    nlinarith
  have hqt_tgt : ∀ t : unitInterval, q_t t ∈ φ.target := fun t ↦ by
    obtain ⟨y, hy, hy_eq⟩ := hball (hqt_ball t)
    rw [← hy_eq]
    exact φ.map_source hy.2
  have hqt_not_others : ∀ t : unitInterval, φ.symm (q_t t) ∉ others := fun t ↦ by
    obtain ⟨y, hy, hy_eq⟩ := hball (hqt_ball t)
    rw [← hy_eq, φ.left_inv hy.2]
    exact hy.1
  let γk : C(unitInterval, X) :=
    ⟨fun t ↦ φ.symm (q_t t),
     φ.continuousOn_invFun.comp_continuous hqt_cont hqt_tgt⟩
  have hγk0 : γk 0 = p k := by
    change φ.symm (q_t 0) = p k
    have hq0 : q_t 0 = φ (p k) := Prod.ext rfl (Subtype.ext (by simp [q_t]))
    rw [hq0, φ.left_inv hpkφ]
  have hγk1_pos : 0 < (q_t 1).2.1 := by dsimp [q_t]; linarith
  have hγk1_int : γk 1 ∉ manifoldBoundary2 X := by
    let ψ := φ.trans openUpperHalfPlaneChart
    refine notMem_manifoldBoundary2_of_exists_planeChart ψ ⟨φ.map_target (hqt_tgt 1), ?_⟩
    change φ (φ.symm (q_t 1)) ∈ openUpperHalfPlaneChart.source
    rw [φ.right_inv (hqt_tgt 1)]
    exact hγk1_pos
  let Γ : Path p ⟨Function.update (⇑p) k (γk 1),
      IsTopologicalSurface.update_injective_of_forall_ne_surface p k fun i hi hix ↦
        hqt_not_others 1 ⟨i, hi, hix⟩⟩ :=
    { toFun := fun t ↦ ⟨Function.update (⇑p) k (γk t),
        IsTopologicalSurface.update_injective_of_forall_ne_surface p k fun i hi hix ↦
          hqt_not_others t ⟨i, hi, hix⟩⟩
      continuous_toFun := OrderedConfigurationSpace.continuous_iff.mpr fun i ↦ by
        by_cases hik : i = k
        · subst hik
          simpa only [OrderedConfigurationSpace.mk_apply, Function.update_self] using
            γk.continuous
        · simpa only [OrderedConfigurationSpace.mk_apply, Function.update_of_ne hik]
            using continuous_const
      source' := by ext i; by_cases hik : i = k <;> simp [hik, hγk0]
      target' := by ext i; rfl }
  refine ⟨_, ⟨Γ⟩, ?_, fun i hik ↦ by simp [hik]⟩
  simpa using hγk1_int

private lemma exists_joined_interior_all {X : Type*} [TopologicalSpace X]
    (hX : IsSurfaceWithBoundary X) {n : ℕ} :
    ∀ (m : ℕ), m ≤ n → ∀ p : OrderedConfigurationSpace X (Fin n),
      ∃ q : OrderedConfigurationSpace X (Fin n),
        Joined p q ∧ ∀ i : Fin n, (i : ℕ) < m → q i ∉ manifoldBoundary2 X
  | 0, _, p => ⟨p, Joined.refl p, fun _ hi ↦ absurd hi (Nat.not_lt_zero _)⟩
  | m + 1, hm, p => by
    obtain ⟨p₁, hp₁, hmem₁⟩ := exists_joined_interior_all hX m (Nat.le_of_succ_le hm) p
    obtain ⟨q, hq, hqm, heq⟩ := exists_joined_interior_step hX p₁ ⟨m, hm⟩
    refine ⟨q, hp₁.trans hq, fun i hi ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heqi
    · rw [heq i (Fin.ne_of_lt hlt)]
      exact hmem₁ i hlt
    · have him : i = ⟨m, hm⟩ := Fin.ext heqi
      rwa [him]

/-- **Path-connectedness of ordered configuration spaces on connected $2$-manifolds with
boundary**: for any connected topological $2$-manifold with boundary `X` and any finite index set
`I`, `OrderedConfigurationSpace X I` is nonempty and path-connected. -/
theorem pathConnectedSpace_orderedConfigurationSpace {X : Type*} [TopologicalSpace X]
    [ConnectedSpace X] (hX : IsSurfaceWithBoundary X) (I : Type*) [Finite I] :
    PathConnectedSpace (OrderedConfigurationSpace X I) := by
  suffices PathConnectedSpace (OrderedConfigurationSpace X (Fin (Nat.card I))) from
    (OrderedConfigurationSpace.reindexHomeomorph (Finite.equivFin I)).pathConnectedSpace
  set n := Nat.card I
  have _ : IsTopologicalSurface ↥((manifoldBoundary2 X)ᶜ : Set X) :=
    hX.isTopologicalSurface_compl_manifoldBoundary2
  have _ : PathConnectedSpace ↥((manifoldBoundary2 X)ᶜ : Set X) :=
    hX.pathConnectedSpace_compl_manifoldBoundary2
  have _ : PathConnectedSpace
      (OrderedConfigurationSpace ↥((manifoldBoundary2 X)ᶜ : Set X) (Fin n)) :=
    IsTopologicalSurface.pathConnectedSpace_orderedConfigurationSpace _ (Fin n)
  let emb := OrderedConfigurationSpace.mapOfEmbedding (I := Fin n)
    (Topology.IsEmbedding.subtypeVal :
      Topology.IsEmbedding (Subtype.val : ↥((manifoldBoundary2 X)ᶜ : Set X) → X))
  obtain ⟨p₀⟩ := hX.nonempty_orderedConfigurationSpace (Fin n)
  refine ⟨⟨p₀⟩, fun p₁ p₂ ↦ ?_⟩
  obtain ⟨q₁, hq₁, hq₁_int⟩ := exists_joined_interior_all hX n le_rfl p₁
  obtain ⟨q₂, hq₂, hq₂_int⟩ := exists_joined_interior_all hX n le_rfl p₂
  let r₁ : OrderedConfigurationSpace ↥((manifoldBoundary2 X)ᶜ : Set X) (Fin n) :=
    ⟨fun i ↦ ⟨q₁ i, hq₁_int i i.isLt⟩,
     fun i j hij ↦ q₁.injective (congrArg Subtype.val hij)⟩
  let r₂ : OrderedConfigurationSpace ↥((manifoldBoundary2 X)ᶜ : Set X) (Fin n) :=
    ⟨fun i ↦ ⟨q₂ i, hq₂_int i i.isLt⟩,
     fun i j hij ↦ q₂.injective (congrArg Subtype.val hij)⟩
  have hr₁ : emb r₁ = q₁ := OrderedConfigurationSpace.ext fun i ↦
    OrderedConfigurationSpace.mapOfEmbedding_apply _ r₁ i
  have hr₂ : emb r₂ = q₂ := OrderedConfigurationSpace.ext fun i ↦
    OrderedConfigurationSpace.mapOfEmbedding_apply _ r₂ i
  have hj12 : Joined q₁ q₂ := by
    rw [← hr₁, ← hr₂]
    exact (PathConnectedSpace.joined r₁ r₂).map emb.continuous
  exact (hq₁.trans hj12).trans hq₂.symm

/-- For any connected topological $2$-manifold with boundary `X` and any finite index set `I`,
`UnorderedConfigurationSpace X I` is nonempty and path-connected. -/
theorem pathConnectedSpace_unorderedConfigurationSpace {X : Type*} [TopologicalSpace X]
    [ConnectedSpace X] (hX : IsSurfaceWithBoundary X) (I : Type*) [Finite I] :
    PathConnectedSpace (PaperLib.Topology.UnorderedConfigurationSpace X I) := by
  have _ := hX.pathConnectedSpace_orderedConfigurationSpace I
  exact PaperLib.Topology.UnorderedConfigurationSpace.mk_surjective.pathConnectedSpace
    PaperLib.Topology.UnorderedConfigurationSpace.continuous_mk

end TopologicalSpace.IsSurfaceWithBoundary

namespace Topology

/-! ### 4. Standard Compact Surface Models and Essential Subsurfaces -/

/-- Canonical compact closed $2$-disk $D^2 = \{x \in \mathbb{R}^2 : \|x\|_2 \le 1\}$. -/
abbrev CompactClosedDisk2 : Type :=
  Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1

/-- Canonical compact $2$-sphere $S^2 = \{x \in \mathbb{R}^3 : \|x\|_2 = 1\}$. -/
abbrev CompactTwoSphere : Type :=
  Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- Canonical compact real projective plane $\mathbb{R}\mathrm{P}^2 = S^2 / \{\pm 1\}$. -/
abbrev CompactRealProjectivePlane : Type :=
  TauCeti.RealProjectiveSpace 2

/-- `CompactClosedDisk2` is path-connected (by convexity of closed Euclidean balls). -/
scoped instance instPathConnectedSpaceCompactClosedDisk2 :
    PathConnectedSpace CompactClosedDisk2 :=
  isPathConnected_iff_pathConnectedSpace.mp
    ((convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).isPathConnected
      (Metric.nonempty_closedBall.mpr zero_le_one))

/-- `CompactClosedDisk2` is connected. -/
theorem connectedSpace_compactClosedDisk2 : ConnectedSpace CompactClosedDisk2 :=
  inferInstance

/-- `CompactClosedDisk2` is contractible. -/
scoped instance instContractibleSpaceCompactClosedDisk2 :
    ContractibleSpace CompactClosedDisk2 :=
  (convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).contractibleSpace
    (Metric.nonempty_closedBall.mpr zero_le_one)

/-- `CompactTwoSphere` is path-connected. -/
scoped instance instPathConnectedSpaceCompactTwoSphere : PathConnectedSpace CompactTwoSphere :=
  isPathConnected_iff_pathConnectedSpace.mp
    (isPathConnected_sphere
      (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 zero_le_one)

/-- `CompactTwoSphere` is connected. -/
theorem connectedSpace_compactTwoSphere : ConnectedSpace CompactTwoSphere :=
  inferInstance

private def euclideanHalfSpaceTwoHomeomorph :
    EuclideanHalfSpace 2 ≃ₜ ℝ × Set.Ici (0 : ℝ) where
  toFun y := (y.1 1, ⟨y.1 0, y.2⟩)
  invFun q := ⟨WithLp.toLp 2 ![q.2.1, q.1], by
    simpa [WithLp.toLp] using Set.mem_Ici.mp q.2.2⟩
  left_inv y := by ext i; fin_cases i <;> simp
  right_inv q := by ext <;> simp
  continuous_toFun :=
    ((PiLp.continuous_apply 2 _ 1).comp continuous_subtype_val).prodMk
      (Continuous.subtype_mk ((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val) _)
  continuous_invFun := by
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)) _
    fin_cases i
    · exact continuous_subtype_val.comp continuous_snd
    · exact continuous_fst

/-- `CompactClosedDisk2` is a topological $2$-manifold with boundary. -/
theorem isSurfaceWithBoundary_compactClosedDisk2 :
    TopologicalSpace.IsSurfaceWithBoundary CompactClosedDisk2 :=
  ⟨inferInstance, inferInstance, fun x ↦
    ⟨(chartAt (EuclideanHalfSpace 2) x).transHomeomorph euclideanHalfSpaceTwoHomeomorph,
     mem_chart_source (EuclideanHalfSpace 2) x⟩⟩

/-- `CompactTwoSphere` is a topological $2$-manifold with boundary (with empty boundary). -/
theorem isSurfaceWithBoundary_compactTwoSphere :
    TopologicalSpace.IsSurfaceWithBoundary CompactTwoSphere :=
  IsTopologicalSurface.isSurfaceWithBoundary CompactTwoSphere

/-- `CompactRealProjectivePlane` is a topological $2$-manifold with boundary (with empty
boundary). -/
theorem isSurfaceWithBoundary_compactRealProjectivePlane :
    TopologicalSpace.IsSurfaceWithBoundary CompactRealProjectivePlane :=
  IsTopologicalSurface.isSurfaceWithBoundary CompactRealProjectivePlane

/-- A subset `N ⊆ M` of a topological space `M` has *no closed-disk complementary components* if
no connected component of `closure (Nᶜ)` (equipped with the subspace topology) is homeomorphic to
`CompactClosedDisk2`. -/
def HasNoDiskComplementComponent (M : Type*) [TopologicalSpace M] (N : Set M) : Prop :=
  ∀ x : ↥(closure (Nᶜ : Set M)),
    IsEmpty (↥(connectedComponent x) ≃ₜ CompactClosedDisk2)

/-- Definitional unfolding of `Topology.HasNoDiskComplementComponent`. -/
theorem hasNoDiskComplementComponent_def (M : Type*) [TopologicalSpace M] (N : Set M) :
    HasNoDiskComplementComponent M N =
      ∀ x : ↥(closure (Nᶜ : Set M)),
        IsEmpty (↥(connectedComponent x) ≃ₜ CompactClosedDisk2) := rfl

/-- Characterization of `Topology.HasNoDiskComplementComponent`. -/
@[simp, grind =]
theorem hasNoDiskComplementComponent_iff {M : Type*} [TopologicalSpace M] {N : Set M} :
    HasNoDiskComplementComponent M N ↔
      ∀ x : ↥(closure (Nᶜ : Set M)),
        IsEmpty (↥(connectedComponent x) ≃ₜ CompactClosedDisk2) := Iff.rfl

/-- The full ambient space `Set.univ ⊆ M` has empty complementary closure, hence vacuously has no
closed-disk complementary components. -/
theorem hasNoDiskComplementComponent_univ (M : Type*) [TopologicalSpace M] :
    HasNoDiskComplementComponent M Set.univ := fun ⟨_, hx⟩ ↦ by simp at hx

end Topology

namespace Homeomorph

/-- The range of any homeomorphism `h : N ≃ₜ M` has no closed-disk complementary components in
`M`. -/
theorem hasNoDiskComplementComponent_range {N M : Type*}
    [TopologicalSpace N] [TopologicalSpace M] (h : N ≃ₜ M) :
    Topology.HasNoDiskComplementComponent M (Set.range h) := by
  rw [h.surjective.range_eq]
  exact Topology.hasNoDiskComplementComponent_univ M

private lemma image_connectedComponent {A B : Type*} [TopologicalSpace A]
    [TopologicalSpace B] (e : A ≃ₜ B) (a : A) :
    e '' connectedComponent a = connectedComponent (e a) := by
  refine Subset.antisymm ?_ ?_
  · exact (isPreconnected_connectedComponent.image e
      e.continuous.continuousOn).subset_connectedComponent ⟨a, mem_connectedComponent, rfl⟩
  · have h2 : e.symm '' connectedComponent (e a) ⊆ connectedComponent a := by
      have := (isPreconnected_connectedComponent.image e.symm
        e.symm.continuous.continuousOn).subset_connectedComponent
        ⟨e a, mem_connectedComponent, rfl⟩
      simpa using this
    intro b hb
    exact ⟨e.symm b, h2 ⟨b, hb, rfl⟩, e.apply_symm_apply b⟩

/-- Transport of `Topology.HasNoDiskComplementComponent` along a homeomorphism `h : M₁ ≃ₜ M₂`. -/
theorem hasNoDiskComplementComponent_image_iff {M₁ M₂ : Type*}
    [TopologicalSpace M₁] [TopologicalSpace M₂] (h : M₁ ≃ₜ M₂) (N : Set M₁) :
    Topology.HasNoDiskComplementComponent M₂ (h '' N) ↔
      Topology.HasNoDiskComplementComponent M₁ N := by
  have hcl : closure ((h '' N)ᶜ : Set M₂) = h '' closure (Nᶜ : Set M₁) := by
    rw [← h.image_compl, h.image_closure]
  let eCl : ↥(closure (Nᶜ : Set M₁)) ≃ₜ ↥(closure ((h '' N)ᶜ : Set M₂)) :=
    (h.image (closure (Nᶜ : Set M₁))).trans (Homeomorph.setCongr hcl.symm)
  refine ⟨fun h₂ x ↦ ⟨fun φ ↦ ?_⟩, fun h₁ y ↦ ⟨fun ψ ↦ ?_⟩⟩
  · have hcomp := (image_connectedComponent eCl x).symm
    exact (h₂ (eCl x)).false
      (((Homeomorph.setCongr hcomp).trans (eCl.image _).symm).trans φ)
  · have hcomp := (image_connectedComponent eCl.symm y).symm
    exact (h₁ (eCl.symm y)).false
      (((Homeomorph.setCongr hcomp).trans (eCl.symm.image _).symm).trans ψ)

end Homeomorph

namespace Topology

/-- A map `e : N → M` between topological spaces is an *essential subsurface embedding* if `N` is
connected, both `N` and `M` are topological $2$-manifolds with boundary, `e` is a topological
embedding, and `Set.range e` has no closed-disk complementary components in `M`. -/
def IsEssentialSubsurface {N M : Type*} [TopologicalSpace N] [TopologicalSpace M]
    (e : N → M) : Prop :=
  TopologicalSpace.IsSurfaceWithBoundary N ∧ ConnectedSpace N ∧
    TopologicalSpace.IsSurfaceWithBoundary M ∧ IsEmbedding e ∧
    HasNoDiskComplementComponent M (Set.range e)

/-- Definitional unfolding of `Topology.IsEssentialSubsurface`. -/
theorem isEssentialSubsurface_def {N M : Type*} [TopologicalSpace N] [TopologicalSpace M]
    (e : N → M) :
    IsEssentialSubsurface e =
      (TopologicalSpace.IsSurfaceWithBoundary N ∧ ConnectedSpace N ∧
        TopologicalSpace.IsSurfaceWithBoundary M ∧ IsEmbedding e ∧
        HasNoDiskComplementComponent M (Set.range e)) := rfl

/-- Characterization of `Topology.IsEssentialSubsurface`. -/
@[simp, grind =]
theorem isEssentialSubsurface_iff {N M : Type*} [TopologicalSpace N] [TopologicalSpace M]
    {e : N → M} :
    IsEssentialSubsurface e ↔
      TopologicalSpace.IsSurfaceWithBoundary N ∧ ConnectedSpace N ∧
        TopologicalSpace.IsSurfaceWithBoundary M ∧ IsEmbedding e ∧
        HasNoDiskComplementComponent M (Set.range e) := Iff.rfl

end Topology

end
