module

public import PaperLib.Topology.Connected.Decomposability
public import PaperLib.Topology.Connected.Suslinian
public import Mathlib.Topology.Baire.Lemmas

import Mathlib.Topology.Baire.LocallyCompactRegular
import TauCeti.Topology.ConnectedComponents

/-!
# Composants, Indecomposable Interior Obstruction, and Baire Meagerness

This module develops the theory of *composants* in continuum theory (`TopologicalSpace.composant`),
characterizes indecomposable continua via empty interiors of proper subcontinua, establishes
density and the equivalence-class partition of composants in indecomposable continua, and proves
meagerness, pairwise-avoiding Baire density, and distinctness of composants in second-countable
Hausdorff indecomposable continua.

## Main declarations

- `TopologicalSpace.composant`, `TopologicalSpace.composant_def`,
  `TopologicalSpace.mem_composant_iff`, `TopologicalSpace.mem_composant_self`,
  `TopologicalSpace.composant_empty_of_subsingleton`, `TopologicalSpace.composant_symm`,
  `TopologicalSpace.mem_composant_of_isContinuum`, `Homeomorph.image_composant`,
  `Homeomorph.mem_composant_iff`.
- `TopologicalSpace.IsIndecomposable.interior_eq_empty`,
  `TopologicalSpace.isIndecomposable_iff_forall_interior_eq_empty`.
- `TopologicalSpace.dense_composant`, `TopologicalSpace.IsIndecomposable.composant_trans`,
  `TopologicalSpace.IsIndecomposable.composant_eq_iff`,
  `TopologicalSpace.IsIndecomposable.disjoint_composant_iff`,
  `TopologicalSpace.IsIndecomposable.composantSetoid`,
  `TopologicalSpace.IsIndecomposable.composantSetoid_iff`.
- `TopologicalSpace.composant_eq_biUnion_countableBasis`,
  `TopologicalSpace.IsIndecomposable.isNowhereDense_connectedComponentIn_compl`,
  `TopologicalSpace.IsIndecomposable.isMeagre_composant`,
  `TopologicalSpace.IsIndecomposable.interior_composant_union_eq_empty`,
  `TopologicalSpace.IsIndecomposable.dense_compl_composant_union`,
  `TopologicalSpace.IsIndecomposable.exists_notMem_composant`,
  `TopologicalSpace.IsIndecomposable.exists_composant_ne`,
  `TopologicalSpace.IsIndecomposable.exists_notMem_composant_pair`.
- `TopologicalSpace.composant_unitInterval_eq_univ`,
  `TopologicalSpace.composant_half_unitInterval`,
  `TopologicalSpace.one_notMem_composant_zero_unitInterval`,
  `TopologicalSpace.composant_punit_eq_empty`.

## References

* Alejandro Illanes, Benjamin Vejnar, *The hyperspace of non-blockers of singletons, all the
  possible examples*, arXiv:2212.07077 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace TopologicalSpace

open Set

section ComposantBasic

/-- The *composant* of a point `x` in a topological space `X` is the union of all proper
continua of `X` containing `x`. -/
def composant {X : Type*} [TopologicalSpace X] (x : X) : Set X :=
  {y : X | ∃ K : Set X, IsContinuum K ∧ K ≠ Set.univ ∧ x ∈ K ∧ y ∈ K}

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Definitional unfolding of `TopologicalSpace.composant`. -/
lemma composant_def (x : X) :
    composant x = {y : X | ∃ K : Set X, IsContinuum K ∧ K ≠ Set.univ ∧ x ∈ K ∧ y ∈ K} :=
  rfl

/-- Membership characterization for `TopologicalSpace.composant`: `y ∈ composant x` if and only if
some proper continuum `K ⊂ X` contains both `x` and `y`. -/
@[simp, grind =]
theorem mem_composant_iff {x y : X} :
    y ∈ composant x ↔ ∃ K : Set X, IsContinuum K ∧ K ≠ Set.univ ∧ x ∈ K ∧ y ∈ K :=
  Iff.rfl

/-- In a nontrivial topological space `X`, every point `x` lies in its own composant (witnessed by
the singleton continuum `{x}`). -/
theorem mem_composant_self [Nontrivial X] (x : X) : x ∈ composant x := by
  refine mem_composant_iff.mpr ⟨{x}, isContinuum_iff.mpr ⟨singleton_nonempty x,
    isCompact_singleton, isConnected_singleton⟩, fun h ↦ ?_, mem_singleton x, mem_singleton x⟩
  obtain ⟨y, hy⟩ := exists_ne x
  exact hy (mem_singleton_iff.mp (h.symm ▸ mem_univ y))

/-- In a subsingleton topological space `X`, every composant is empty since no nonempty subset is
proper. -/
theorem composant_empty_of_subsingleton [Subsingleton X] (x : X) : composant x = ∅ := by
  ext y
  simp only [mem_composant_iff, mem_empty_iff_false, iff_false, not_exists, not_and]
  intro K hK hKne _ _
  apply hKne
  ext z
  simp only [mem_univ, iff_true]
  obtain ⟨w, hw⟩ := hK.nonempty
  exact (Subsingleton.elim z w).symm ▸ hw

/-- Membership in composants is symmetric: if `y ∈ composant x`, then `x ∈ composant y`. -/
theorem composant_symm {x y : X} (h : y ∈ composant x) : x ∈ composant y := by
  obtain ⟨K, hK, hKne, hxK, hyK⟩ := mem_composant_iff.mp h
  exact mem_composant_iff.mpr ⟨K, hK, hKne, hyK, hxK⟩

/-- Points lying together in a proper continuum belong to each other's composants. -/
theorem mem_composant_of_isContinuum {K : Set X} (hK : IsContinuum K) (hKne : K ≠ Set.univ)
    {x y : X} (hx : x ∈ K) (hy : y ∈ K) : y ∈ composant x :=
  mem_composant_iff.mpr ⟨K, hK, hKne, hx, hy⟩

private lemma mem_composant_image_of_homeomorph (e : X ≃ₜ Y) {x y : X}
    (h : y ∈ composant x) : e y ∈ composant (e x) := by
  obtain ⟨K, hK, hKne, hxK, hyK⟩ := mem_composant_iff.mp h
  refine mem_composant_iff.mpr ⟨e '' K, hK.image e.continuous.continuousOn, fun himg ↦ ?_,
    mem_image_of_mem e hxK, mem_image_of_mem e hyK⟩
  apply hKne
  ext z
  simp only [mem_univ, iff_true]
  have hz : e z ∈ e '' K := himg.symm ▸ mem_univ (e z)
  obtain ⟨w, hw, hwe⟩ := hz
  exact e.injective hwe ▸ hw

/-- Homeomorphisms preserve and reflect membership in composants. -/
theorem _root_.Homeomorph.mem_composant_iff (e : X ≃ₜ Y) {x y : X} :
    e y ∈ composant (e x) ↔ y ∈ composant x := by
  refine ⟨fun h ↦ ?_, mem_composant_image_of_homeomorph e⟩
  simpa using mem_composant_image_of_homeomorph e.symm h

/-- Homeomorphisms map the composant of `x` onto the composant of `e x`. -/
@[simp]
theorem _root_.Homeomorph.image_composant (e : X ≃ₜ Y) (x : X) :
    e '' composant x = composant (e x) := by
  ext y
  refine ⟨?_, fun hy ↦ ⟨e.symm y, (e.mem_composant_iff).mp (by simpa using hy), by simp⟩⟩
  rintro ⟨z, hz, rfl⟩
  exact (e.mem_composant_iff).mpr hz

end ComposantBasic

section IndecomposableInterior

variable {X : Type*} [TopologicalSpace X]

private lemma isContinuum_compl_inter_of_split [CompactSpace X] [ConnectedSpace X]
    {K W₁ W₂ : Set X} (hK : IsContinuum K) (hK_cl : IsClosed K)
    (hW₁ : IsOpen W₁) (hW₂ : IsOpen W₂) (hcov : Kᶜ ⊆ W₁ ∪ W₂)
    (hW₂_ne : (Kᶜ ∩ W₂).Nonempty) (hdisj : Kᶜ ∩ (W₁ ∩ W₂) = ∅) :
    IsContinuum (W₂ ∩ Kᶜ)ᶜ ∧ (W₂ ∩ Kᶜ)ᶜ ≠ Set.univ := by
  let A : Set X := (W₂ ∩ Kᶜ)ᶜ
  let B : Set X := (W₁ ∩ Kᶜ)ᶜ
  have hA_cl : IsClosed A := (hW₂.inter hK_cl.isOpen_compl).isClosed_compl
  have hB_cl : IsClosed B := (hW₁.inter hK_cl.isOpen_compl).isClosed_compl
  have hKA : K ⊆ A := fun x hxK hxA ↦ hxA.2 hxK
  have hKB : K ⊆ B := fun x hxK hxB ↦ hxB.2 hxK
  have hAB_univ : A ∪ B = Set.univ := by
    refine eq_univ_iff_forall.mpr fun x ↦ or_iff_not_imp_left.mpr fun hxA hxB ↦ ?_
    have hxA' : x ∈ W₂ ∩ Kᶜ := not_not.mp hxA
    have hmem : x ∈ Kᶜ ∩ (W₁ ∩ W₂) := ⟨hxA'.2, hxB.1, hxA'.1⟩
    rw [hdisj] at hmem
    exact hmem
  have hA_ne_univ : A ≠ Set.univ := by
    obtain ⟨w, hwKc, hwW₂⟩ := hW₂_ne
    intro h
    have hwA : w ∈ A := h.symm ▸ mem_univ w
    exact hwA ⟨hwW₂, hwKc⟩
  have h_elim : ∀ {s₁ s₂ : Set X}, IsClosed s₁ → IsClosed s₂ → A ⊆ s₁ ∪ s₂ →
      A ∩ (s₁ ∩ s₂) = ∅ → (A ∩ s₂).Nonempty → K ∩ s₂ = ∅ → False := by
    intro s₁ s₂ hs₁ hs₂ hAs hdisj_s hAs₂ hKs₂
    have hcl₁ : IsClosed ((A ∩ s₁) ∪ B) := (hA_cl.inter hs₁).union hB_cl
    have hcl₂ : IsClosed (A ∩ s₂) := hA_cl.inter hs₂
    have hcov_univ : (Set.univ : Set X) ⊆ ((A ∩ s₁) ∪ B) ∪ (A ∩ s₂) := by
      intro x _
      rcases (hAB_univ.symm ▸ mem_univ x : x ∈ A ∪ B) with hxA | hxB
      · rcases hAs hxA with hx₁ | hx₂
        · exact Or.inl (Or.inl ⟨hxA, hx₁⟩)
        · exact Or.inr ⟨hxA, hx₂⟩
      · exact Or.inl (Or.inr hxB)
    have h_univ_inter₁ : ((Set.univ : Set X) ∩ ((A ∩ s₁) ∪ B)).Nonempty := by
      obtain ⟨k, hk⟩ := hK.nonempty
      exact ⟨k, mem_univ k, Or.inr (hKB hk)⟩
    have h_univ_inter₂ : ((Set.univ : Set X) ∩ (A ∩ s₂)).Nonempty := by
      obtain ⟨y, hyA, hy₂⟩ := hAs₂
      exact ⟨y, mem_univ y, hyA, hy₂⟩
    obtain ⟨z, -, hz_left, hz_right⟩ := isPreconnected_closed_iff.mp
      isPreconnected_univ ((A ∩ s₁) ∪ B) (A ∩ s₂) hcl₁ hcl₂ hcov_univ h_univ_inter₁ h_univ_inter₂
    rcases hz_left with hzAs₁ | hzB
    · have hzm : z ∈ A ∩ (s₁ ∩ s₂) := ⟨hzAs₁.1, hzAs₁.2, hz_right.2⟩
      rw [hdisj_s] at hzm
      exact hzm
    · have hz_not_K : z ∉ K := fun hzK ↦ by
        have hmem : z ∈ K ∩ s₂ := ⟨hzK, hz_right.2⟩
        rw [hKs₂] at hmem
        exact hmem
      have hzW₂ : z ∉ W₂ := fun hzW₂ ↦ hz_right.1 ⟨hzW₂, hz_not_K⟩
      have hzW₁ : z ∉ W₁ := fun hzW₁ ↦ hzB ⟨hzW₁, hz_not_K⟩
      rcases hcov hz_not_K with h | h
      · exact hzW₁ h
      · exact hzW₂ h
  have hA_pre : IsPreconnected A := by
    refine isPreconnected_closed_iff.mpr fun t₁ t₂ ht₁ ht₂ hAt hAt₁ hAt₂ ↦ ?_
    by_contra h_empty
    have hdisj_t : A ∩ (t₁ ∩ t₂) = ∅ := not_nonempty_iff_eq_empty.mp h_empty
    have hK_not_both : ¬ ((K ∩ t₁).Nonempty ∧ (K ∩ t₂).Nonempty) := by
      rintro ⟨hKt₁, hKt₂⟩
      obtain ⟨k, hkK, hkt₁, hkt₂⟩ := isPreconnected_closed_iff.mp hK.isPreconnected
        t₁ t₂ ht₁ ht₂ (hKA.trans hAt) hKt₁ hKt₂
      have hmem : k ∈ A ∩ (t₁ ∩ t₂) := ⟨hKA hkK, hkt₁, hkt₂⟩
      rw [hdisj_t] at hmem
      exact hmem
    rcases not_and_or.mp hK_not_both with hKt₁ | hKt₂
    · exact h_elim ht₂ ht₁ (by simpa only [union_comm] using hAt)
        (by simpa only [inter_comm t₂ t₁] using hdisj_t) hAt₁ (not_nonempty_iff_eq_empty.mp hKt₁)
    · exact h_elim ht₁ ht₂ hAt hdisj_t hAt₂ (not_nonempty_iff_eq_empty.mp hKt₂)
  exact ⟨isContinuum_iff.mpr
      ⟨hK.nonempty.mono hKA, hA_cl.isCompact, ⟨hK.nonempty.mono hKA, hA_pre⟩⟩,
    hA_ne_univ⟩

/-- In a Hausdorff indecomposable continuum `X`, every proper continuum `K ⊂ X` has empty
interior. -/
theorem IsIndecomposable.interior_eq_empty [T2Space X] (hX : IsIndecomposable X)
    {K : Set X} (hK : IsContinuum K) (hK_ne : K ≠ Set.univ) : interior K = ∅ := by
  by_contra hint_ne
  obtain ⟨p, hp_int⟩ := ne_empty_iff_nonempty.mp hint_ne
  have : CompactSpace X := hX.compactSpace
  have : ConnectedSpace X := hX.connectedSpace
  have hK_cl : IsClosed K := hK.isClosed
  have hKc_ne : Kᶜ.Nonempty := ne_empty_iff_nonempty.mp fun h ↦ hK_ne (compl_empty_iff.mp h)
  by_cases hpre : IsPreconnected Kᶜ
  · let L : Set X := closure Kᶜ
    have hL : IsContinuum L := IsContinuum.of_closure ⟨hKc_ne, hpre⟩
    have hp_not_L : p ∉ L := fun hpL ↦ by
      obtain ⟨y, hy_int, hy_Kc⟩ := mem_closure_iff.mp hpL (interior K) isOpen_interior hp_int
      exact hy_Kc (interior_subset hy_int)
    have hL_ne : L ≠ Set.univ := fun h ↦ hp_not_L (h.symm ▸ mem_univ p)
    have hcov : K ∪ L = Set.univ := eq_univ_iff_forall.mpr fun x ↦
      or_iff_not_imp_left.mpr fun hxK ↦ subset_closure hxK
    exact hX.not_isDecomposable (isDecomposable_iff.mpr
      ⟨‹CompactSpace X›, ‹ConnectedSpace X›, K, L, hK, hL, hK_ne, hL_ne, hcov⟩)
  · simp only [IsPreconnected, not_forall, not_nonempty_iff_eq_empty] at hpre
    obtain ⟨U, V, hU, hV, hcov, hU_ne, hV_ne, hdisj⟩ := hpre
    obtain ⟨hA, hA_ne⟩ := isContinuum_compl_inter_of_split hK hK_cl hU hV hcov hV_ne hdisj
    have hcov' : Kᶜ ⊆ V ∪ U := by simpa only [union_comm] using hcov
    have hdisj' : Kᶜ ∩ (V ∩ U) = ∅ := by simpa only [inter_comm V U] using hdisj
    obtain ⟨hB, hB_ne⟩ := isContinuum_compl_inter_of_split hK hK_cl hV hU hcov' hU_ne hdisj'
    have hAB_cov : (V ∩ Kᶜ)ᶜ ∪ (U ∩ Kᶜ)ᶜ = Set.univ := by
      refine eq_univ_iff_forall.mpr fun x ↦ or_iff_not_imp_left.mpr fun hxA hxB ↦ ?_
      have hxA' : x ∈ V ∩ Kᶜ := not_not.mp hxA
      have hmem : x ∈ Kᶜ ∩ (U ∩ V) := ⟨hxA'.2, hxB.1, hxA'.1⟩
      rw [hdisj] at hmem
      exact hmem
    exact hX.not_isDecomposable (isDecomposable_iff.mpr
      ⟨‹CompactSpace X›, ‹ConnectedSpace X›, (V ∩ Kᶜ)ᶜ, (U ∩ Kᶜ)ᶜ, hA, hB, hA_ne, hB_ne, hAB_cov⟩)

/-- A nontrivial compact connected Hausdorff space is indecomposable if and only if every proper
continuum has empty interior. -/
theorem isIndecomposable_iff_forall_interior_eq_empty [CompactSpace X] [ConnectedSpace X]
    [T2Space X] [Nontrivial X] :
    IsIndecomposable X ↔ ∀ K : Set X, IsContinuum K → K ≠ Set.univ → interior K = ∅ :=
  ⟨fun hX _ hK hKne ↦ hX.interior_eq_empty hK hKne,
    isIndecomposable_of_forall_interior_eq_empty⟩

end IndecomposableInterior

section ComposantDensityAndPartition

variable {X : Type*} [TopologicalSpace X]

/-- In any nontrivial compact connected Hausdorff space `X`, the composant of every point `x` is
dense in `X`. -/
theorem dense_composant [CompactSpace X] [ConnectedSpace X] [T2Space X] [Nontrivial X]
    (x : X) : Dense (composant x) := by
  refine dense_iff_inter_open.mpr fun U hUo hUne ↦ ?_
  by_cases hxU : x ∈ U
  · exact ⟨x, hxU, mem_composant_self x⟩
  · obtain ⟨u, huU⟩ := hUne
    obtain ⟨G, ⟨huG, hGo⟩, hG_cl⟩ := (hasBasis_opens_closure u).mem_iff.mp (hUo.mem_nhds huU)
    let O : Set X := (closure G)ᶜ
    have hOo : IsOpen O := isClosed_closure.isOpen_compl
    have hu_not_O : u ∉ O := fun huO ↦ huO (subset_closure huG)
    have hO_ne : O ≠ Set.univ := fun h ↦ hu_not_O (h.symm ▸ mem_univ u)
    have hxO : x ∈ O := fun hxG ↦ hxU (hG_cl hxG)
    have hx_clO : x ∈ closure O := subset_closure hxO
    let C : Set X := connectedComponentIn (closure O) x
    obtain ⟨z, hzC, hz_fr⟩ :=
      exists_mem_frontier_connectedComponentIn_closure hOo hO_ne hx_clO
    have hxC : x ∈ C := mem_connectedComponentIn hx_clO
    have hC_cont : IsContinuum C :=
      isContinuum_iff.mpr ⟨⟨x, hxC⟩, isClosed_closure.connectedComponentIn.isCompact,
        isConnected_connectedComponentIn_iff.mpr hx_clO⟩
    have hu_not_clO : u ∉ closure O := fun hu_clO ↦ by
      obtain ⟨w, hwG, hwO⟩ := mem_closure_iff.mp hu_clO G hGo huG
      exact hwO (subset_closure hwG)
    have hC_ne : C ≠ Set.univ := fun h ↦ by
      have huC : u ∈ C := h.symm ▸ mem_univ u
      exact hu_not_clO (connectedComponentIn_subset (closure O) x huC)
    have hz_not_O : z ∉ O := by
      rw [frontier, hOo.interior_eq] at hz_fr
      exact hz_fr.2
    have hzU : z ∈ U := hG_cl (not_not.mp hz_not_O)
    exact ⟨z, hzU, mem_composant_of_isContinuum hC_cont hC_ne hxC hzC⟩

/-- In an indecomposable space `X`, membership in composants is transitive. -/
theorem IsIndecomposable.composant_trans (hX : IsIndecomposable X) {x y z : X}
    (hxy : y ∈ composant x) (hyz : z ∈ composant y) : z ∈ composant x := by
  obtain ⟨K₁, hK₁, hK₁_ne, hxK₁, hyK₁⟩ := mem_composant_iff.mp hxy
  obtain ⟨K₂, hK₂, hK₂_ne, hyK₂, hzK₂⟩ := mem_composant_iff.mp hyz
  have hK_cont : IsContinuum (K₁ ∪ K₂) :=
    isContinuum_iff.mpr ⟨⟨y, Or.inl hyK₁⟩, hK₁.isCompact.union hK₂.isCompact,
      hK₁.isConnected.union ⟨y, hyK₁, hyK₂⟩ hK₂.isConnected⟩
  have hK_ne : K₁ ∪ K₂ ≠ Set.univ := fun hcov ↦
    hX.not_isDecomposable (isDecomposable_iff.mpr
      ⟨hX.compactSpace, hX.connectedSpace, K₁, K₂, hK₁, hK₂, hK₁_ne, hK₂_ne, hcov⟩)
  exact mem_composant_of_isContinuum hK_cont hK_ne (Or.inl hxK₁) (Or.inr hzK₂)

/-- In an indecomposable space `X`, two points have the same composant if and only if one lies in
the composant of the other. -/
theorem IsIndecomposable.composant_eq_iff (hX : IsIndecomposable X) {x y : X} :
    composant x = composant y ↔ y ∈ composant x := by
  have : Nontrivial X := hX.nontrivial
  refine ⟨fun h ↦ h ▸ mem_composant_self y, fun hxy ↦ ?_⟩
  ext z
  exact ⟨fun hxz ↦ hX.composant_trans (composant_symm hxy) hxz,
    fun hyz ↦ hX.composant_trans hxy hyz⟩

/-- In an indecomposable space `X`, the composants of `x` and `y` are disjoint if and only if
`x ∉ composant y`. -/
theorem IsIndecomposable.disjoint_composant_iff (hX : IsIndecomposable X) {x y : X} :
    Disjoint (composant x) (composant y) ↔ x ∉ composant y := by
  have : Nontrivial X := hX.nontrivial
  refine ⟨fun hdisj hxy ↦ Set.disjoint_left.mp hdisj (mem_composant_self x) hxy, fun hnot ↦ ?_⟩
  refine Set.disjoint_left.mpr fun z hzx hzy ↦ hnot ?_
  exact hX.composant_trans hzy (composant_symm hzx)

/-- The equivalence relation on an indecomposable space `X` whose equivalence classes are the
composants of `X`. -/
def IsIndecomposable.composantSetoid (hX : IsIndecomposable X) : Setoid X where
  r x y := y ∈ composant x
  iseqv :=
    { refl := fun x ↦ @mem_composant_self X _ hX.nontrivial x
      symm := composant_symm
      trans := hX.composant_trans }

/-- Characterization of the relation in `IsIndecomposable.composantSetoid`. -/
@[simp]
lemma IsIndecomposable.composantSetoid_iff (hX : IsIndecomposable X) {x y : X} :
    hX.composantSetoid.r x y ↔ y ∈ composant x :=
  Iff.rfl

end ComposantDensityAndPartition

section ComposantMeagreAndDistinct

variable {X : Type*} [TopologicalSpace X]

/-- In a compact Hausdorff second-countable space `X`, the composant of `x` equals the union of
the connected components of `x` in `Uᶜ` over all nonempty basic open sets `U ∈ countableBasis X`
not containing `x`. -/
theorem composant_eq_biUnion_countableBasis [CompactSpace X] [T2Space X]
    [SecondCountableTopology X] (x : X) :
    composant x =
      ⋃ U ∈ {U ∈ countableBasis X | U.Nonempty ∧ x ∉ U}, connectedComponentIn Uᶜ x := by
  ext y
  simp only [mem_composant_iff, mem_iUnion, mem_ofPred_eq, exists_prop]
  refine ⟨?_, ?_⟩
  · rintro ⟨K, hK, hKne, hxK, hyK⟩
    obtain ⟨z, hzK⟩ := ne_empty_iff_nonempty.mp fun h ↦ hKne (compl_empty_iff.mp h)
    obtain ⟨U, hUB, hzU, hUKc⟩ := (isBasis_countableBasis X).exists_subset_of_mem_open hzK
      hK.isClosed.isOpen_compl
    have hxU : x ∉ U := fun hxU ↦ hUKc hxU hxK
    have hK_sub : K ⊆ Uᶜ := subset_compl_comm.mp hUKc
    exact ⟨U, ⟨hUB, ⟨z, hzU⟩, hxU⟩, hK.isPreconnected.subset_connectedComponentIn hxK hK_sub hyK⟩
  · rintro ⟨U, ⟨hUB, ⟨u, huU⟩, hxU⟩, hyC⟩
    have hUo : IsOpen U := (isBasis_countableBasis X).isOpen hUB
    have hC_cl : IsClosed (connectedComponentIn Uᶜ x) := hUo.isClosed_compl.connectedComponentIn
    have hC_cont : IsContinuum (connectedComponentIn Uᶜ x) :=
      isContinuum_iff.mpr ⟨⟨x, mem_connectedComponentIn hxU⟩, hC_cl.isCompact,
        isConnected_connectedComponentIn_iff.mpr hxU⟩
    have hC_ne : connectedComponentIn Uᶜ x ≠ Set.univ := fun h ↦
      (connectedComponentIn_subset Uᶜ x (h.symm ▸ mem_univ u)) huU
    exact ⟨connectedComponentIn Uᶜ x, hC_cont, hC_ne, mem_connectedComponentIn hxU, hyC⟩

/-- In a Hausdorff indecomposable continuum `X`, for every nonempty open set `U` missing `x`,
`connectedComponentIn Uᶜ x` is a closed proper continuum and is therefore nowhere dense. -/
theorem IsIndecomposable.isNowhereDense_connectedComponentIn_compl [T2Space X]
    (hX : IsIndecomposable X) {U : Set X} (hUo : IsOpen U) (hUne : U.Nonempty)
    {x : X} (hxU : x ∉ U) :
    IsNowhereDense (connectedComponentIn Uᶜ x) := by
  have : CompactSpace X := hX.compactSpace
  let C : Set X := connectedComponentIn Uᶜ x
  have hC_cl : IsClosed C := hUo.isClosed_compl.connectedComponentIn
  have hC_cont : IsContinuum C :=
    isContinuum_iff.mpr ⟨⟨x, mem_connectedComponentIn hxU⟩, hC_cl.isCompact,
      isConnected_connectedComponentIn_iff.mpr hxU⟩
  obtain ⟨u, huU⟩ := hUne
  have hC_ne : C ≠ Set.univ := fun h ↦ by
    have huC : u ∈ C := h.symm ▸ mem_univ u
    exact (connectedComponentIn_subset Uᶜ x huC) huU
  exact hC_cl.isNowhereDense_iff.mpr (hX.interior_eq_empty hC_cont hC_ne)

/-- In a second-countable Hausdorff indecomposable continuum `X`, every composant is meagre. -/
theorem IsIndecomposable.isMeagre_composant [T2Space X] [SecondCountableTopology X]
    (hX : IsIndecomposable X) (x : X) : IsMeagre (composant x) := by
  have : CompactSpace X := hX.compactSpace
  rw [composant_eq_biUnion_countableBasis x]
  have hB_count : ({U ∈ countableBasis X | U.Nonempty ∧ x ∉ U}).Countable :=
    (countable_countableBasis X).mono fun _ hU ↦ hU.1
  refine isMeagre_biUnion hB_count fun U hU ↦ ?_
  exact (hX.isNowhereDense_connectedComponentIn_compl
    ((isBasis_countableBasis X).isOpen hU.1) hU.2.1 hU.2.2).isMeagre

/-- In a second-countable Hausdorff indecomposable continuum `X`, the union of any two composants
has empty interior. -/
theorem IsIndecomposable.interior_composant_union_eq_empty [T2Space X] [SecondCountableTopology X]
    (hX : IsIndecomposable X) (p q : X) :
    interior (composant p ∪ composant q) = ∅ := by
  have : CompactSpace X := hX.compactSpace
  have : BaireSpace X := BaireSpace.of_t2Space_locallyCompactSpace
  let Bp : Set (Set X) := {U ∈ countableBasis X | U.Nonempty ∧ p ∉ U}
  let Bq : Set (Set X) := {U ∈ countableBasis X | U.Nonempty ∧ q ∉ U}
  have hBp_count : Bp.Countable := (countable_countableBasis X).mono fun _ hU ↦ hU.1
  have hBq_count : Bq.Countable := (countable_countableBasis X).mono fun _ hU ↦ hU.1
  let S : Set (X × Set X) := ({p} ×ˢ Bp) ∪ ({q} ×ˢ Bq)
  have hS_count : S.Countable :=
    ((countable_singleton p).prod hBp_count).union ((countable_singleton q).prod hBq_count)
  let f : X × Set X → Set X := fun a ↦ connectedComponentIn a.2ᶜ a.1
  have h_eq : composant p ∪ composant q = ⋃ a ∈ S, f a := by
    rw [composant_eq_biUnion_countableBasis p, composant_eq_biUnion_countableBasis q]
    ext z
    simp only [mem_union, mem_iUnion, mem_ofPred_eq, mem_prod, mem_singleton_iff,
      exists_prop, S, f, Bp, Bq]
    refine ⟨?_, ?_⟩
    · rintro (⟨U, hU, hz⟩ | ⟨U, hU, hz⟩)
      · exact ⟨(p, U), Or.inl ⟨rfl, hU⟩, hz⟩
      · exact ⟨(q, U), Or.inr ⟨rfl, hU⟩, hz⟩
    · rintro ⟨⟨x, U⟩, ⟨rfl, hU⟩ | ⟨rfl, hU⟩, hz⟩
      · exact Or.inl ⟨U, hU, hz⟩
      · exact Or.inr ⟨U, hU, hz⟩
  rw [h_eq]
  refine interior_biUnion_of_isClosed (fun a ha ↦ ?_) hS_count (fun a ha ↦ ?_)
  · rcases ha with ⟨rfl, hU⟩ | ⟨rfl, hU⟩ <;>
      exact ((isBasis_countableBasis X).isOpen hU.1).isClosed_compl.connectedComponentIn
  · rcases ha with ⟨rfl, hU⟩ | ⟨rfl, hU⟩
    · exact hX.isNowhereDense_connectedComponentIn_compl
        ((isBasis_countableBasis X).isOpen hU.1) hU.2.1 hU.2.2
    · exact hX.isNowhereDense_connectedComponentIn_compl
        ((isBasis_countableBasis X).isOpen hU.1) hU.2.1 hU.2.2

/-- In a second-countable Hausdorff indecomposable continuum `X`, the complement of the union of
any two composants is dense. -/
theorem IsIndecomposable.dense_compl_composant_union [T2Space X] [SecondCountableTopology X]
    (hX : IsIndecomposable X) (p q : X) :
    Dense (composant p ∪ composant q)ᶜ :=
  interior_eq_empty_iff_dense_compl.mp (hX.interior_composant_union_eq_empty p q)

/-- In a second-countable Hausdorff indecomposable continuum `X`, no composant is the whole
space: every `p : X` has some `q ∉ composant p`. -/
theorem IsIndecomposable.exists_notMem_composant [T2Space X] [SecondCountableTopology X]
    (hX : IsIndecomposable X) (p : X) :
    ∃ q : X, q ∉ composant p := by
  have : Nontrivial X := hX.nontrivial
  obtain ⟨q, hq⟩ := (hX.dense_compl_composant_union p p).nonempty
  exact ⟨q, fun hqp ↦ hq (Or.inl hqp)⟩

/-- Every second-countable Hausdorff indecomposable continuum `X` has at least two distinct
composants. -/
theorem IsIndecomposable.exists_composant_ne [T2Space X] [SecondCountableTopology X]
    (hX : IsIndecomposable X) :
    ∃ p q : X, composant p ≠ composant q := by
  have : Nontrivial X := hX.nontrivial
  obtain ⟨p⟩ := ‹Nontrivial X›.to_nonempty
  obtain ⟨q, hq⟩ := hX.exists_notMem_composant p
  exact ⟨p, q, fun h ↦ hq (h ▸ mem_composant_self q)⟩

/-- In a second-countable Hausdorff indecomposable continuum `X`, every nonempty open set `U`
contains a point outside both `composant p` and `composant q`. -/
theorem IsIndecomposable.exists_notMem_composant_pair [T2Space X] [SecondCountableTopology X]
    (hX : IsIndecomposable X) (p q : X) {U : Set X} (hUne : U.Nonempty) (hUo : IsOpen U) :
    ∃ t ∈ U, t ∉ composant p ∧ t ∉ composant q := by
  obtain ⟨t, htU, htc⟩ := (hX.dense_compl_composant_union p q).inter_open_nonempty U hUo hUne
  exact ⟨t, htU, fun hp ↦ htc (Or.inl hp), fun hq ↦ htc (Or.inr hq)⟩

end ComposantMeagreAndDistinct

section Witnesses

/-- In `unitInterval`, the composant of every interior point `t ∈ (0, 1)` is `Set.univ`. -/
theorem composant_unitInterval_eq_univ {t : unitInterval} (ht : t ∈ Ioo (0 : unitInterval) 1) :
    composant t = Set.univ := by
  refine eq_univ_iff_forall.mpr fun y ↦ ?_
  rcases le_total y t with hyt | hty
  · have hK : IsContinuum (Icc (0 : unitInterval) t) := isContinuum_iff.mpr
      ⟨nonempty_Icc.mpr unitInterval.nonneg', isClosed_Icc.isCompact,
        isConnected_Icc unitInterval.nonneg'⟩
    have hK_ne : Icc (0 : unitInterval) t ≠ Set.univ := fun h ↦
      not_lt.mpr (h.symm ▸ mem_univ (1 : unitInterval)).2 ht.2
    exact mem_composant_of_isContinuum hK hK_ne ⟨unitInterval.nonneg', le_rfl⟩
      ⟨unitInterval.nonneg', hyt⟩
  · have hK : IsContinuum (Icc t (1 : unitInterval)) := isContinuum_iff.mpr
      ⟨nonempty_Icc.mpr unitInterval.le_one', isClosed_Icc.isCompact,
        isConnected_Icc unitInterval.le_one'⟩
    have hK_ne : Icc t (1 : unitInterval) ≠ Set.univ := fun h ↦
      not_lt.mpr (h.symm ▸ mem_univ (0 : unitInterval)).1 ht.1
    exact mem_composant_of_isContinuum hK hK_ne ⟨le_rfl, unitInterval.le_one'⟩
      ⟨hty, unitInterval.le_one'⟩

/-- In `unitInterval`, the composant of `1 / 2` is `Set.univ`. -/
theorem composant_half_unitInterval :
    composant (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval) = Set.univ := by
  have hm : (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval) ∈ Ioo (0 : unitInterval) 1 := by
    refine ⟨Subtype.coe_lt_coe.mp ?_, Subtype.coe_lt_coe.mp ?_⟩ <;> norm_num
  exact composant_unitInterval_eq_univ hm

/-- In `unitInterval`, `1 ∉ composant 0`, showing that composants in a decomposable continuum
need not coincide or satisfy transitivity. -/
theorem one_notMem_composant_zero_unitInterval :
    (1 : unitInterval) ∉ composant (0 : unitInterval) := by
  rintro ⟨K, hK, hKne, h0K, h1K⟩
  apply hKne
  refine eq_univ_iff_forall.mpr fun t ↦ ?_
  exact hK.isPreconnected.ordConnected.out h0K h1K ⟨unitInterval.nonneg', unitInterval.le_one'⟩

/-- In the one-point space `PUnit`, the composant of `PUnit.unit` is empty. -/
theorem composant_punit_eq_empty : composant PUnit.unit = ∅ :=
  composant_empty_of_subsingleton PUnit.unit

end Witnesses

end TopologicalSpace
