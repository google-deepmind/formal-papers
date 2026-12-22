module

public import PaperLib.Topology.TopologicalSpace.SimpleExtension.Basic

/-!
# Maximal Connected Topological Spaces and Simple Extensions

This module develops the general theory of maximal connected topological spaces
(`PaperLib.TopologicalSpace.IsMaximalConnected`) using simple extensions
(`PaperLib.TopologicalSpace.simpleExtension`) and submaximality
(`PaperLib.TopologicalSpace.IsSubmaximalSpace`).

A simple extension of a connected space by a dense subset remains connected
(`PaperLib.TopologicalSpace.simpleExtension_connectedSpace_of_dense`), which implies that every
maximal connected space is submaximal
(`PaperLib.TopologicalSpace.IsMaximalConnected.isSubmaximalSpace`) and Kolmogorov `T₀`
(`PaperLib.TopologicalSpace.IsMaximalConnected.t0Space`). Moreover, if a maximal connected space
is partitioned into two connected subsets `Y` and `Yᶜ`, then at least one of them is open
(`PaperLib.TopologicalSpace.IsMaximalConnected.isOpen_or_isOpen_compl_of_isConnected`), and every
connected subset of a maximal connected space is itself maximal connected in the subspace topology
(`PaperLib.TopologicalSpace.IsMaximalConnected.subtype`), proved via the open and closed subspace
cases (`PaperLib.TopologicalSpace.IsMaximalConnected.subtype_of_isOpen`,
`PaperLib.TopologicalSpace.IsMaximalConnected.subtype_of_isClosed`).

The theory is illustrated on arbitrary nonempty carrier types by the particular point topology
(`PaperLib.TopologicalSpace.particularPoint`,
`PaperLib.TopologicalSpace.isMaximalConnected_particularPoint`) and the excluded point topology
(`PaperLib.TopologicalSpace.excludedPoint`,
`PaperLib.TopologicalSpace.isMaximalConnected_excludedPoint`), together with a three-point chain
counterexample on `Fin 3` (`PaperLib.TopologicalSpace.not_isMaximalConnected_fin3_chain`) showing
that the converse of
`PaperLib.TopologicalSpace.IsMaximalConnected.isOpen_or_isOpen_compl_of_isConnected` fails.

## Main declarations

- `PaperLib.TopologicalSpace.simpleExtension_connectedSpace_of_dense`: extending a connected
  topology by a dense subset preserves connectedness.
- `PaperLib.TopologicalSpace.IsMaximalConnected.isSubmaximalSpace`: every maximal connected space
  is submaximal.
- `PaperLib.TopologicalSpace.IsMaximalConnected.t0Space`: every maximal connected space is a
  `T0Space`.
- `PaperLib.TopologicalSpace.IsMaximalConnected.isOpen_or_isOpen_compl_of_isConnected`: if `Y`
  and `Yᶜ` are both connected in a maximal connected space, then either `Y` or `Yᶜ` is open.
- `PaperLib.TopologicalSpace.IsMaximalConnected.subtype_of_isOpen`: open connected subspaces of a
  maximal connected space are maximal connected.
- `PaperLib.TopologicalSpace.IsMaximalConnected.subtype_of_isClosed`: closed connected subspaces of
  a maximal connected space are maximal connected.
- `PaperLib.TopologicalSpace.IsMaximalConnected.subtype`: every connected subspace of a maximal
  connected space is maximal connected.
- `PaperLib.TopologicalSpace.particularPoint`, `PaperLib.TopologicalSpace.particularPoint_def`,
  `PaperLib.TopologicalSpace.isOpen_particularPoint_iff`,
  `PaperLib.TopologicalSpace.isClosed_particularPoint_iff`,
  `PaperLib.TopologicalSpace.isMaximalConnected_particularPoint`: particular point topology on any
  nonempty type and proof that it is maximal connected.
- `PaperLib.TopologicalSpace.excludedPoint`, `PaperLib.TopologicalSpace.excludedPoint_def`,
  `PaperLib.TopologicalSpace.isOpen_excludedPoint_iff`,
  `PaperLib.TopologicalSpace.isClosed_excludedPoint_iff`,
  `PaperLib.TopologicalSpace.isMaximalConnected_excludedPoint`: excluded point topology on any
  nonempty type and proof that it is maximal connected.
- `PaperLib.TopologicalSpace.not_isMaximalConnected_fin3_chain`: sharpness counterexample on
  `Fin 3` showing that `IsOpen Y`, `IsConnected Y`, and `IsConnected Yᶜ` do not suffice for
  maximal connectedness.

## References

* Samer Al Ghour, Zanyar A. Ameen, *Soft Maximal Topologies*, arXiv:2208.07691 (2022) (source
  licensed under CC BY 4.0).
-/

public section

open Set TopologicalSpace
open scoped Topology

namespace PaperLib.TopologicalSpace

/-! ### Private helpers -/

private lemma false_of_disjoint_open_cover {X : Type*} {t : TopologicalSpace X}
    (hc : @ConnectedSpace X t) {G H : Set X} (hG : IsOpen[t] G) (hH : IsOpen[t] H)
    (hGH : Set.univ ⊆ G ∪ H) (hGne : G.Nonempty) (hHne : H.Nonempty) (hdisj : G ∩ H = ∅) :
    False := by
  obtain ⟨x, -, hxG, hxH⟩ :=
    @isPreconnected_univ X t hc.toPreconnectedSpace G H hG hH hGH
      ((Set.univ_inter G).symm ▸ hGne) ((Set.univ_inter H).symm ▸ hHne)
  exact Set.eq_empty_iff_forall_notMem.mp hdisj x ⟨hxG, hxH⟩

private lemma exists_disjoint_open_cover_of_not_connectedSpace {X : Type*}
    {s : TopologicalSpace X} [Nonempty X] (hnot : ¬ @ConnectedSpace X s) :
    ∃ G H : Set X,
      IsOpen[s] G ∧ IsOpen[s] H ∧ Set.univ ⊆ G ∪ H ∧ G.Nonempty ∧ H.Nonempty ∧ G ∩ H = ∅ := by
  have hnotpre : ¬ @IsPreconnected X s Set.univ := fun hp ↦
    hnot (@ConnectedSpace.mk X s ⟨hp⟩ inferInstance)
  rw [IsPreconnected] at hnotpre
  push Not at hnotpre
  rcases hnotpre with ⟨G, H, hG, hH, hGH, hGne, hHne, hdisj⟩
  refine ⟨G, H, hG, hH, hGH, ?_, ?_, ?_⟩
  · simpa only [Set.univ_inter] using hGne
  · simpa only [Set.univ_inter] using hHne
  · simpa only [Set.univ_inter] using hdisj

private lemma connectedSpace_mono_le {X : Type*} {t₁ t₂ : TopologicalSpace X}
    (hle : t₁ ≤ t₂) (hc : @ConnectedSpace X t₁) : @ConnectedSpace X t₂ := by
  refine @ConnectedSpace.mk X t₂ (@PreconnectedSpace.mk X t₂ ?_) hc.toNonempty
  intro u v hu hv huv hune hvne
  exact @isPreconnected_univ X t₁ hc.toPreconnectedSpace u v (hle u hu) (hle v hv) huv hune hvne

private lemma isPreconnected_of_induced_subtype_eq {X : Type*} {s : TopologicalSpace X}
    {Y : Set X} {sY : TopologicalSpace Y} (hsY : induced (Subtype.val : Y → X) s = sY)
    (hc : @ConnectedSpace Y sY) : @IsPreconnected X s Y := by
  have hpre : @PreconnectedSpace Y (@instTopologicalSpaceSubtype X (· ∈ Y) s) := by
    change @PreconnectedSpace Y (induced (Subtype.val : Y → X) s)
    rw [hsY]
    exact hc.toPreconnectedSpace
  exact (@isPreconnected_iff_preconnectedSpace X s Y).mpr hpre

private lemma subset_of_isPreconnected_disjoint_cover {X : Type*} {t : TopologicalSpace X}
    {Y G H : Set X} (hY : @IsPreconnected X t Y) (hG : IsOpen[t] G) (hH : IsOpen[t] H)
    (hGH : Set.univ ⊆ G ∪ H) (hdisj : G ∩ H = ∅) : Y ⊆ G ∨ Y ⊆ H := by
  by_cases hYG : (Y ∩ G).Nonempty
  · by_cases hYH : (Y ∩ H).Nonempty
    · obtain ⟨x, -, hxG, hxH⟩ :=
        hY G H hG hH (fun x _ ↦ hGH (Set.mem_univ x)) hYG hYH
      exact False.elim (Set.eq_empty_iff_forall_notMem.mp hdisj x ⟨hxG, hxH⟩)
    · left
      intro x hxY
      rcases hGH (Set.mem_univ x) with hxG | hxH
      · exact hxG
      · exact False.elim (hYH ⟨x, hxY, hxH⟩)
  · right
    intro x hxY
    rcases hGH (Set.mem_univ x) with hxG | hxH
    · exact False.elim (hYG ⟨x, hxY, hxG⟩)
    · exact hxH

private lemma exists_isOpen_not_isOpen_of_lt {α : Type*} {t' t : TopologicalSpace α}
    (hlt : t' < t) : ∃ W : Set α, IsOpen[t'] W ∧ ¬ IsOpen[t] W := by
  have hnotle : ¬ t ≤ t' := hlt.not_ge
  by_contra! h
  exact hnotle h

private lemma exists_connectedSpace_simpleExtension_of_lt {α : Type*}
    {s₀ t' : TopologicalSpace α} (hlt : t' < s₀) (hc : @ConnectedSpace α t') :
    ∃ B : Set α, ¬ IsOpen[s₀] B ∧ @ConnectedSpace α (simpleExtension s₀ B) := by
  obtain ⟨B, hBt', hBnot⟩ := exists_isOpen_not_isOpen_of_lt hlt
  exact ⟨B, hBnot, connectedSpace_mono_le (simpleExtension_le_iff.mpr ⟨hlt.le, hBt'⟩) hc⟩

/-! ### General theory of maximal connected spaces -/

section MaximalConnectedTheory

/-- Extending a connected topology by a dense subset preserves connectedness. -/
theorem simpleExtension_connectedSpace_of_dense {X : Type*} [t : TopologicalSpace X]
    [ConnectedSpace X] {D : Set X} (hD : Dense D) :
    @ConnectedSpace X (simpleExtension t D) := by
  refine @ConnectedSpace.mk X (simpleExtension t D)
    (@PreconnectedSpace.mk X (simpleExtension t D) ?_) inferInstance
  intro G H hG hH hGH hGne hHne
  by_contra hnot
  rcases isOpen_simpleExtension_iff.mp hG with ⟨U₁, V₁, hU₁, hV₁, rfl⟩
  rcases isOpen_simpleExtension_iff.mp hH with ⟨U₂, V₂, hU₂, hV₂, rfl⟩
  have hdisj' : (U₁ ∪ V₁) ∩ (U₂ ∪ V₂) = ∅ := by
    by_contra hne
    obtain ⟨x, ⟨hx1, hx2⟩, hxD⟩ := hD.inter_open_nonempty _
      ((hU₁.union hV₁).inter (hU₂.union hV₂)) (Set.ne_empty_iff_nonempty.mp hne)
    exact hnot ⟨x, Set.mem_univ x,
      Or.elim hx1 Or.inl (fun hv1 ↦ Or.inr ⟨hv1, hxD⟩),
      Or.elim hx2 Or.inl (fun hv2 ↦ Or.inr ⟨hv2, hxD⟩)⟩
  have hcover : Set.univ ⊆ (U₁ ∪ V₁) ∪ (U₂ ∪ V₂) := fun x hx ↦ by
    rcases hGH hx with (hxU | ⟨hxV, -⟩) | (hxU | ⟨hxV, -⟩)
    · exact Or.inl (Or.inl hxU)
    · exact Or.inl (Or.inr hxV)
    · exact Or.inr (Or.inl hxU)
    · exact Or.inr (Or.inr hxV)
  have h1ne : (Set.univ ∩ (U₁ ∪ V₁)).Nonempty := by
    rcases hGne with ⟨x, hx, hxU | ⟨hxV, -⟩⟩
    · exact ⟨x, hx, Or.inl hxU⟩
    · exact ⟨x, hx, Or.inr hxV⟩
  have h2ne : (Set.univ ∩ (U₂ ∪ V₂)).Nonempty := by
    rcases hHne with ⟨x, hx, hxU | ⟨hxV, -⟩⟩
    · exact ⟨x, hx, Or.inl hxU⟩
    · exact ⟨x, hx, Or.inr hxV⟩
  obtain ⟨x, -, hx1, hx2⟩ := @isPreconnected_univ X t inferInstance
    (U₁ ∪ V₁) (U₂ ∪ V₂) (hU₁.union hV₁) (hU₂.union hV₂) hcover h1ne h2ne
  exact Set.eq_empty_iff_forall_notMem.mp hdisj' x ⟨hx1, hx2⟩

/-- Every maximal connected topological space is submaximal (every dense subset is open). -/
theorem IsMaximalConnected.isSubmaximalSpace {X : Type*} [t : TopologicalSpace X]
    (h : IsMaximalConnected X) : IsSubmaximalSpace X := by
  rw [isSubmaximalSpace_iff]
  intro D hD
  have hc : ConnectedSpace X := h.connectedSpace
  have heq : simpleExtension t D = t :=
    h.eq_of_le simpleExtension_le (simpleExtension_connectedSpace_of_dense hD)
  exact simpleExtension_eq_self_iff.mp heq

private lemma isOpen_of_isOpen_simpleExtension_singleton_notMem {X : Type*}
    {t : TopologicalSpace X} {z : X} {W : Set X}
    (hW : IsOpen[simpleExtension t {z}] W) (hz : z ∉ W) : IsOpen[t] W := by
  rcases isOpen_simpleExtension_iff.mp hW with ⟨U, V, hU, -, rfl⟩
  have hempty : V ∩ ({z} : Set X) = ∅ := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hxV, rfl⟩
    exact hz (Or.inr ⟨hxV, rfl⟩)
  rw [hempty, Set.union_empty]
  exact hU

private lemma isOpen_of_isOpen_simpleExtension_singleton_inseparable {X : Type*}
    {t : TopologicalSpace X} {y z : X} (hyz : y ≠ z) (hinsep : @Inseparable X t y z)
    {W : Set X} (hW : IsOpen[simpleExtension t {z}] W) (hyW : y ∈ W) : IsOpen[t] W := by
  rcases isOpen_simpleExtension_iff.mp hW with ⟨U, V, hU, -, rfl⟩
  have hyU : y ∈ U := by
    rcases hyW with hyU | ⟨_, hyz'⟩
    · exact hyU
    · exact False.elim (hyz hyz')
  have hzU : z ∈ U := (@inseparable_iff_forall_isOpen X t y z).mp hinsep U hU |>.mp hyU
  have hsub : V ∩ ({z} : Set X) ⊆ U := by
    rintro x ⟨_, hx⟩
    rw [Set.mem_singleton_iff.mp hx]
    exact hzU
  rw [Set.union_eq_left.mpr hsub]
  exact hU

/-- Every maximal connected topological space is a `T0Space`. -/
theorem IsMaximalConnected.t0Space {X : Type*} [t : TopologicalSpace X]
    (h : IsMaximalConnected X) : T0Space X := by
  have hc : ConnectedSpace X := h.connectedSpace
  have hnonempty : Nonempty X := hc.toNonempty
  rw [t0Space_iff_exists_isOpen_xor_mem]
  intro y z hyz
  by_contra hnotsep
  have hinsep : @Inseparable X t y z := by
    rw [inseparable_iff_forall_isOpen]
    intro U hU
    by_contra hiff
    by_cases hyU : y ∈ U <;> by_cases hzU : z ∈ U
    · exact hiff ⟨fun _ ↦ hzU, fun _ ↦ hyU⟩
    · exact hnotsep ⟨U, hU, Or.inl ⟨hyU, hzU⟩⟩
    · exact hnotsep ⟨U, hU, Or.inr ⟨hzU, hyU⟩⟩
    · exact hiff ⟨fun h ↦ False.elim (hyU h), fun h ↦ False.elim (hzU h)⟩
  have hnotopen : ¬ IsOpen[t] ({z} : Set X) := by
    intro hopen
    have hy : y ∈ ({z} : Set X) :=
      (inseparable_iff_forall_isOpen.mp hinsep {z} hopen).mpr (Set.mem_singleton z)
    exact hyz (Set.mem_singleton_iff.mp hy)
  have hlt : simpleExtension t {z} < t := simpleExtension_lt_of_not_isOpen hnotopen
  obtain ⟨G, H, hG, hH, hGH, hGne, hHne, hdisj⟩ :=
    exists_disjoint_open_cover_of_not_connectedSpace (h.not_connectedSpace_of_lt hlt)
  have hzGH : z ∈ G ∨ z ∈ H := hGH (Set.mem_univ z)
  wlog hzG : z ∈ G generalizing G H
  · exact this H G hH hG (by rw [Set.union_comm]; exact hGH) hHne hGne
      (by rw [Set.inter_comm]; exact hdisj) hzGH.symm (hzGH.resolve_left hzG)
  have hzH : z ∉ H := fun hzH' ↦
    Set.eq_empty_iff_forall_notMem.mp hdisj z ⟨hzG, hzH'⟩
  have hHt : IsOpen[t] H := isOpen_of_isOpen_simpleExtension_singleton_notMem hH hzH
  have hyG : y ∈ G := by
    rcases hGH (Set.mem_univ y) with hyG | hyH
    · exact hyG
    · have hzH' : z ∈ H := (inseparable_iff_forall_isOpen.mp hinsep H hHt).mp hyH
      exact False.elim (hzH hzH')
  have hGt : IsOpen[t] G :=
    isOpen_of_isOpen_simpleExtension_singleton_inseparable hyz hinsep hG hyG
  exact false_of_disjoint_open_cover hc hGt hHt hGH hGne hHne hdisj

/-- In a maximal connected space, if `Y` and `Yᶜ` are both connected, then either `Y` or `Yᶜ` is
open. -/
theorem IsMaximalConnected.isOpen_or_isOpen_compl_of_isConnected {X : Type*}
    [t : TopologicalSpace X] (h : IsMaximalConnected X) {Y : Set X} (hY : IsConnected Y)
    (hYc : IsConnected Yᶜ) : IsOpen Y ∨ IsOpen Yᶜ := by
  have hc : ConnectedSpace X := h.connectedSpace
  have hnonempty : Nonempty X := hc.toNonempty
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨hnotY, hnotYc⟩
  have hlt : simpleExtension t Y < t := simpleExtension_lt_of_not_isOpen hnotY
  obtain ⟨G, H, hG, hH, hGH, hGne, hHne, hdisj⟩ :=
    exists_disjoint_open_cover_of_not_connectedSpace (h.not_connectedSpace_of_lt hlt)
  have hYc_pre : @IsPreconnected X (simpleExtension t Y) Yᶜ := by
    have hcYc : @ConnectedSpace (Yᶜ : Set X) (@instTopologicalSpaceSubtype X (· ∈ Yᶜ) t) :=
      (@isConnected_iff_connectedSpace X t Yᶜ).mp hYc
    exact isPreconnected_of_induced_subtype_eq (simpleExtension_subtype_compl_of_subset Subset.rfl)
      hcYc
  have hY_pre : @IsPreconnected X (simpleExtension t Y) Y := by
    have hcY : @ConnectedSpace Y (@instTopologicalSpaceSubtype X (· ∈ Y) t) :=
      (@isConnected_iff_connectedSpace X t Y).mp hY
    exact isPreconnected_of_induced_subtype_eq (simpleExtension_subtype_of_subset Subset.rfl) hcY
  have hsub_compl : Yᶜ ⊆ G ∨ Yᶜ ⊆ H :=
    subset_of_isPreconnected_disjoint_cover hYc_pre hG hH hGH hdisj
  wlog hYcG : Yᶜ ⊆ G generalizing G H
  · exact this H G hH hG (by rw [Set.union_comm]; exact hGH) hHne hGne
      (by rw [Set.inter_comm]; exact hdisj) hsub_compl.symm (hsub_compl.resolve_left hYcG)
  have hHY : H ⊆ Y := fun x hxH ↦ by
    by_contra hxYc
    exact Set.eq_empty_iff_forall_notMem.mp hdisj x ⟨hYcG hxYc, hxH⟩
  have hsub_Y : Y ⊆ G ∨ Y ⊆ H :=
    subset_of_isPreconnected_disjoint_cover hY_pre hG hH hGH hdisj
  rcases hsub_Y with hYG | hYH
  · rcases hHne with ⟨x, hxH⟩
    exact Set.eq_empty_iff_forall_notMem.mp hdisj x ⟨hYG (hHY hxH), hxH⟩
  · have hY_ext : IsOpen[simpleExtension t Y] Yᶜ := by
      have hG_eq : G = Yᶜ := by
        ext x
        constructor
        · intro hxG hxY
          exact Set.eq_empty_iff_forall_notMem.mp hdisj x ⟨hxG, hYH hxY⟩
        · exact fun hxYc ↦ hYcG hxYc
      exact hG_eq ▸ hG
    rcases isOpen_simpleExtension_iff.mp hY_ext with ⟨U, V, hU, -, heq⟩
    have hV_empty : V ∩ Y = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hxV, hxY⟩
      have hxYc : x ∈ Yᶜ := heq.symm ▸ Or.inr ⟨hxV, hxY⟩
      exact hxYc hxY
    have hYc_eq : Yᶜ = U := by
      rw [heq, hV_empty, Set.union_empty]
    exact hnotYc (hYc_eq ▸ hU)

/-- Every open connected subset of a maximal connected space is maximal connected in the subspace
topology. -/
theorem IsMaximalConnected.subtype_of_isOpen {X : Type*} [t : TopologicalSpace X]
    (h : IsMaximalConnected X) {Y : Set X} (hYo : IsOpen Y) (hYc : IsConnected Y) :
    IsMaximalConnected Y := by
  have hc : ConnectedSpace X := h.connectedSpace
  have hnonempty : Nonempty X := hc.toNonempty
  rw [isMaximalConnected_iff]
  refine ⟨Subtype.connectedSpace hYc, fun tY' hlt hcY' ↦ ?_⟩
  obtain ⟨B, hBnot, hc_sY⟩ := exists_connectedSpace_simpleExtension_of_lt hlt hcY'
  have hnotA : ¬ IsOpen[t] ((Subtype.val : Y → X) '' B) := by
    intro hA
    have hB : IsOpen[@instTopologicalSpaceSubtype X (· ∈ Y) t] B := by
      have hpre : (Subtype.val : Y → X) ⁻¹' ((Subtype.val : Y → X) '' B) = B :=
        Subtype.coe_injective.preimage_image B
      exact hpre ▸ isOpen_induced hA
    exact hBnot hB
  have hlt_s : simpleExtension t ((Subtype.val : Y → X) '' B) < t :=
    simpleExtension_lt_of_not_isOpen hnotA
  obtain ⟨G, H, hG, hH, hGH, hGne, hHne, hdisj⟩ :=
    exists_disjoint_open_cover_of_not_connectedSpace (h.not_connectedSpace_of_lt hlt_s)
  have hY_pre : @IsPreconnected X (simpleExtension t ((Subtype.val : Y → X) '' B)) Y :=
    isPreconnected_of_induced_subtype_eq (simpleExtension_subtype_image Y B) hc_sY
  have hsub : Y ⊆ G ∨ Y ⊆ H := subset_of_isPreconnected_disjoint_cover hY_pre hG hH hGH hdisj
  wlog hYG : Y ⊆ G generalizing G H
  · exact this H G hH hG (by rw [Set.union_comm]; exact hGH) hHne hGne
      (by rw [Set.inter_comm]; exact hdisj) hsub.symm (hsub.resolve_left hYG)
  have hAY : (Subtype.val : Y → X) '' B ⊆ Y := Subtype.coe_image_subset Y B
  have hGt : IsOpen[t] G := by
    rcases isOpen_simpleExtension_iff.mp hG with ⟨U, V, hU, -, rfl⟩
    have hGeq : U ∪ (V ∩ (Subtype.val : Y → X) '' B) = U ∪ Y := by
      ext x
      constructor
      · rintro (hxU | ⟨-, hxA⟩)
        · exact Or.inl hxU
        · exact Or.inr (hAY hxA)
      · rintro (hxU | hxY)
        · exact Or.inl hxU
        · exact hYG hxY
    rw [hGeq]
    exact hU.union hYo
  have hHt : IsOpen[t] H := by
    rcases isOpen_simpleExtension_iff.mp hH with ⟨U, V, hU, -, rfl⟩
    have hV_empty : V ∩ (Subtype.val : Y → X) '' B = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hxV, hxA⟩
      have hxG : x ∈ G := hYG (hAY hxA)
      exact Set.eq_empty_iff_forall_notMem.mp hdisj x ⟨hxG, Or.inr ⟨hxV, hxA⟩⟩
    rw [hV_empty, Set.union_empty]
    exact hU
  exact false_of_disjoint_open_cover hc hGt hHt hGH hGne hHne hdisj

/-- Every closed connected subset of a maximal connected space is maximal connected in the
subspace topology. -/
theorem IsMaximalConnected.subtype_of_isClosed {X : Type*} [t : TopologicalSpace X]
    (h : IsMaximalConnected X) {Y : Set X} (hYcl : IsClosed Y) (hYc : IsConnected Y) :
    IsMaximalConnected Y := by
  have hc : ConnectedSpace X := h.connectedSpace
  have hnonempty : Nonempty X := hc.toNonempty
  rw [isMaximalConnected_iff]
  refine ⟨Subtype.connectedSpace hYc, fun tY' hlt hcY' ↦ ?_⟩
  obtain ⟨B, hBnot, hc_sY⟩ := exists_connectedSpace_simpleExtension_of_lt hlt hcY'
  let W : Set X := Yᶜ ∪ (Subtype.val : Y → X) '' B
  have hpreW : (Subtype.val : Y → X) ⁻¹' W = B := by
    ext y
    simp only [Set.mem_preimage, Set.mem_union, Set.mem_compl_iff, W]
    constructor
    · rintro (hy | ⟨z, hzB, hzy⟩)
      · exact False.elim (hy y.property)
      · exact (Subtype.ext hzy) ▸ hzB
    · exact fun hyB ↦ Or.inr ⟨y, hyB, rfl⟩
  have hnotW : ¬ IsOpen[t] W := by
    intro hW
    have hB : IsOpen[@instTopologicalSpaceSubtype X (· ∈ Y) t] B :=
      hpreW ▸ isOpen_induced hW
    exact hBnot hB
  have hlt_s : simpleExtension t W < t := simpleExtension_lt_of_not_isOpen hnotW
  obtain ⟨G, H, hG, hH, hGH, hGne, hHne, hdisj⟩ :=
    exists_disjoint_open_cover_of_not_connectedSpace (h.not_connectedSpace_of_lt hlt_s)
  have hs_sub : induced (Subtype.val : Y → X) (simpleExtension t W) =
      simpleExtension (@instTopologicalSpaceSubtype X (· ∈ Y) t) B := by
    rw [simpleExtension_subtype Y W, hpreW]
  have hY_pre : @IsPreconnected X (simpleExtension t W) Y :=
    isPreconnected_of_induced_subtype_eq hs_sub hc_sY
  have hsub : Y ⊆ G ∨ Y ⊆ H := subset_of_isPreconnected_disjoint_cover hY_pre hG hH hGH hdisj
  wlog hYG : Y ⊆ G generalizing G H
  · exact this H G hH hG (by rw [Set.union_comm]; exact hGH) hHne hGne
      (by rw [Set.inter_comm]; exact hdisj) hsub.symm (hsub.resolve_left hYG)
  have hGt : IsOpen[t] G := by
    rcases isOpen_simpleExtension_iff.mp hG with ⟨U, V, hU, hV, rfl⟩
    have hGeq : U ∪ (V ∩ W) = U ∪ V := by
      ext x
      constructor
      · rintro (hxU | ⟨hxV, -⟩)
        · exact Or.inl hxU
        · exact Or.inr hxV
      · rintro (hxU | hxV)
        · exact Or.inl hxU
        · by_cases hxW : x ∈ W
          · exact Or.inr ⟨hxV, hxW⟩
          · have hxY : x ∈ Y := by
              by_contra hxYc
              exact hxW (Or.inl hxYc)
            exact hYG hxY
    rw [hGeq]
    exact hU.union hV
  have hHt : IsOpen[t] H := by
    rcases isOpen_simpleExtension_iff.mp hH with ⟨U, V, hU, hV, rfl⟩
    have hHeq : U ∪ (V ∩ W) = U ∪ (V ∩ Yᶜ) := by
      ext x
      constructor
      · rintro (hxU | ⟨hxV, hxW⟩)
        · exact Or.inl hxU
        · refine Or.inr ⟨hxV, fun hxY ↦ ?_⟩
          exact Set.eq_empty_iff_forall_notMem.mp hdisj x ⟨hYG hxY, Or.inr ⟨hxV, hxW⟩⟩
      · rintro (hxU | ⟨hxV, hxYc⟩)
        · exact Or.inl hxU
        · exact Or.inr ⟨hxV, Or.inl hxYc⟩
    rw [hHeq]
    exact hU.union (hV.inter hYcl.isOpen_compl)
  exact false_of_disjoint_open_cover hc hGt hHt hGH hGne hHne hdisj

/-- Every connected subset of a maximal connected space is maximal connected in the subspace
topology. -/
theorem IsMaximalConnected.subtype {X : Type*} [TopologicalSpace X]
    (h : IsMaximalConnected X) {Y : Set X} (hYc : IsConnected Y) :
    IsMaximalConnected Y := by
  have hmc_cl : IsMaximalConnected (closure Y) := h.subtype_of_isClosed isClosed_closure hYc.closure
  have hsub_cl : IsSubmaximalSpace (closure Y) := hmc_cl.isSubmaximalSpace
  let Y' : Set (closure Y) := (Subtype.val : closure Y → X) ⁻¹' Y
  have himg : (Subtype.val : closure Y → X) '' Y' = Y :=
    Set.image_preimage_eq_iff.mpr (by rw [Subtype.range_coe]; exact subset_closure)
  have hY'_dense : Dense Y' := by
    rw [Subtype.dense_iff, himg]
  have hY'_open : IsOpen Y' := hsub_cl.isOpen_of_dense hY'_dense
  have hY'_conn : IsConnected Y' := by
    refine ⟨?_, ?_⟩
    · rcases hYc.nonempty with ⟨y, hy⟩
      exact ⟨⟨y, subset_closure hy⟩, hy⟩
    · rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, himg]
      exact hYc.isPreconnected
  have hmc_Y' : IsMaximalConnected Y' := hmc_cl.subtype_of_isOpen hY'_open hY'_conn
  let e : Y' ≃ₜ Y :=
    { toFun := fun y ↦ ⟨y.val.val, y.property⟩
      invFun := fun y ↦ ⟨⟨y.val, subset_closure y.property⟩, y.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _
      continuous_invFun := (continuous_subtypeVal.subtype_mk _).subtype_mk _ }
  exact (Homeomorph.isMaximalConnected_iff e).mp hmc_Y'

end MaximalConnectedTheory

/-! ### Concrete witnesses and sharpness counterexample -/

section ConcreteWitnesses

/-- The particular point topology on `X` at `x₀`: a subset is open if and only if it is empty or
contains `x₀`. -/
@[instance_reducible]
def particularPoint (X : Type*) (x₀ : X) : TopologicalSpace X where
  IsOpen U := U = ∅ ∨ x₀ ∈ U
  isOpen_univ := Or.inr (Set.mem_univ x₀)
  isOpen_inter U V hU hV := by
    rcases hU with rfl | hU
    · exact Or.inl (Set.empty_inter V)
    · rcases hV with rfl | hV
      · exact Or.inl (Set.inter_empty U)
      · exact Or.inr ⟨hU, hV⟩
  isOpen_sUnion S hS := by
    by_cases hne : ∃ U ∈ S, U ≠ ∅
    · rcases hne with ⟨U, hUS, hUne⟩
      exact Or.inr (Set.mem_sUnion.mpr ⟨U, hUS, (hS U hUS).resolve_left hUne⟩)
    · push Not at hne
      left
      ext x
      simp only [Set.mem_sUnion, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro U hUS hx
      rw [hne U hUS] at hx
      exact hx

/-- Definitional equality for the open-set predicate of
`PaperLib.TopologicalSpace.particularPoint`. -/
theorem particularPoint_def (X : Type*) (x₀ : X) :
    (particularPoint X x₀).IsOpen = fun U ↦ U = ∅ ∨ x₀ ∈ U := by
  rfl

/-- Characterization of open sets in the particular point topology. -/
@[simp]
theorem isOpen_particularPoint_iff {X : Type*} {x₀ : X} {U : Set X} :
    IsOpen[particularPoint X x₀] U ↔ U = ∅ ∨ x₀ ∈ U :=
  Iff.rfl

/-- Characterization of closed sets in the particular point topology. -/
theorem isClosed_particularPoint_iff {X : Type*} {x₀ : X} {F : Set X} :
    IsClosed[particularPoint X x₀] F ↔ F = Set.univ ∨ x₀ ∉ F := by
  rw [← @isOpen_compl_iff X F (particularPoint X x₀), isOpen_particularPoint_iff,
    Set.compl_empty_iff, Set.mem_compl_iff]

/-- On any nonempty type `X`, the particular point topology
`PaperLib.TopologicalSpace.particularPoint X x₀` is maximal connected. -/
theorem isMaximalConnected_particularPoint {X : Type*} [Nonempty X] (x₀ : X) :
    @IsMaximalConnected X (particularPoint X x₀) := by
  rw [@isMaximalConnected_iff X (particularPoint X x₀)]
  have hc : @ConnectedSpace X (particularPoint X x₀) := by
    refine @ConnectedSpace.mk X (particularPoint X x₀)
      (@PreconnectedSpace.mk X (particularPoint X x₀) ?_) inferInstance
    rintro U V hU hV - ⟨u, -, huU⟩ ⟨v, -, hvV⟩
    have hxU : x₀ ∈ U := (isOpen_particularPoint_iff.mp hU).resolve_left
      (Set.ne_empty_iff_nonempty.mpr ⟨u, huU⟩)
    have hxV : x₀ ∈ V := (isOpen_particularPoint_iff.mp hV).resolve_left
      (Set.ne_empty_iff_nonempty.mpr ⟨v, hvV⟩)
    exact ⟨x₀, Set.mem_univ x₀, hxU, hxV⟩
  refine ⟨hc, fun t' hlt hc' ↦ ?_⟩
  obtain ⟨W, hWt', hWnot⟩ := exists_isOpen_not_isOpen_of_lt hlt
  rw [isOpen_particularPoint_iff, not_or] at hWnot
  rcases hWnot with ⟨hWne, hx₀W⟩
  have hWc_open : IsOpen[t'] Wᶜ :=
    hlt.le Wᶜ (isOpen_particularPoint_iff.mpr (Or.inr hx₀W))
  exact false_of_disjoint_open_cover hc' hWt' hWc_open
    (fun x _ ↦ em (x ∈ W)) (Set.ne_empty_iff_nonempty.mp hWne) ⟨x₀, hx₀W⟩
    (Set.inter_compl_self W)

/-- The excluded point topology on `X` at `x₀`: a subset is open if and only if it does not
contain `x₀` or equals `Set.univ`. -/
@[instance_reducible]
def excludedPoint (X : Type*) (x₀ : X) : TopologicalSpace X where
  IsOpen U := x₀ ∉ U ∨ U = Set.univ
  isOpen_univ := Or.inr rfl
  isOpen_inter U V hU hV := by
    rcases hU with hU | rfl
    · exact Or.inl fun h ↦ hU h.1
    · rcases hV with hV | rfl
      · exact Or.inl fun h ↦ hV h.2
      · exact Or.inr (Set.univ_inter Set.univ)
  isOpen_sUnion S hS := by
    by_cases huniv : Set.univ ∈ S
    · exact Or.inr (Set.eq_univ_of_univ_subset (Set.subset_sUnion_of_mem huniv))
    · left
      rintro ⟨U, hUS, hxU⟩
      rcases hS U hUS with hnot | rfl
      · exact hnot hxU
      · exact huniv hUS

/-- Definitional equality for the open-set predicate of
`PaperLib.TopologicalSpace.excludedPoint`. -/
theorem excludedPoint_def (X : Type*) (x₀ : X) :
    (excludedPoint X x₀).IsOpen = fun U ↦ x₀ ∉ U ∨ U = Set.univ := by
  rfl

/-- Characterization of open sets in the excluded point topology. -/
@[simp]
theorem isOpen_excludedPoint_iff {X : Type*} {x₀ : X} {U : Set X} :
    IsOpen[excludedPoint X x₀] U ↔ x₀ ∉ U ∨ U = Set.univ :=
  Iff.rfl

/-- Characterization of closed sets in the excluded point topology. -/
theorem isClosed_excludedPoint_iff {X : Type*} {x₀ : X} {F : Set X} :
    IsClosed[excludedPoint X x₀] F ↔ x₀ ∈ F ∨ F = ∅ := by
  rw [← @isOpen_compl_iff X F (excludedPoint X x₀), isOpen_excludedPoint_iff,
    Set.mem_compl_iff, not_not, Set.compl_univ_iff]

/-- On any nonempty type `X`, the excluded point topology
`PaperLib.TopologicalSpace.excludedPoint X x₀` is maximal connected. -/
theorem isMaximalConnected_excludedPoint {X : Type*} [Nonempty X] (x₀ : X) :
    @IsMaximalConnected X (excludedPoint X x₀) := by
  rw [@isMaximalConnected_iff X (excludedPoint X x₀)]
  have hc : @ConnectedSpace X (excludedPoint X x₀) := by
    refine @ConnectedSpace.mk X (excludedPoint X x₀)
      (@PreconnectedSpace.mk X (excludedPoint X x₀) ?_) inferInstance
    rintro U V hU hV huniv ⟨u, -, huU⟩ ⟨v, -, hvV⟩
    rcases huniv (Set.mem_univ x₀) with hxU | hxV
    · have hU_eq : U = Set.univ :=
        (isOpen_excludedPoint_iff.mp hU).resolve_left (not_not.mpr hxU)
      exact ⟨v, Set.mem_univ v, hU_eq.symm ▸ Set.mem_univ v, hvV⟩
    · have hV_eq : V = Set.univ :=
        (isOpen_excludedPoint_iff.mp hV).resolve_left (not_not.mpr hxV)
      exact ⟨u, Set.mem_univ u, huU, hV_eq.symm ▸ Set.mem_univ u⟩
  refine ⟨hc, fun t' hlt hc' ↦ ?_⟩
  obtain ⟨W, hWt', hWnot⟩ := exists_isOpen_not_isOpen_of_lt hlt
  rw [isOpen_excludedPoint_iff, not_or, not_not] at hWnot
  rcases hWnot with ⟨hx₀W, hWne_univ⟩
  have hWc_open : IsOpen[t'] Wᶜ :=
    hlt.le Wᶜ (isOpen_excludedPoint_iff.mpr (Or.inl (Set.notMem_compl_iff.mpr hx₀W)))
  exact false_of_disjoint_open_cover hc' hWt' hWc_open
    (fun x _ ↦ em (x ∈ W)) ⟨x₀, hx₀W⟩ (Set.nonempty_compl.mpr hWne_univ)
    (Set.inter_compl_self W)

/-- On `Fin 3`, the chain topology `{∅, {0, 1}, Set.univ}`
(`PaperLib.TopologicalSpace.simpleExtension ⊤ {0, 1}`) has `{0, 1}` open and connected and `{2}`
connected, yet is not maximal connected since its simple extension by `{0}`
(`{∅, {0}, {0, 1}, Set.univ}`) is strictly finer and still connected. -/
theorem not_isMaximalConnected_fin3_chain :
    IsOpen[simpleExtension (⊤ : TopologicalSpace (Fin 3)) {0, 1}] ({0, 1} : Set (Fin 3)) ∧
      @IsConnected (Fin 3) (simpleExtension ⊤ {0, 1}) {0, 1} ∧
      @IsConnected (Fin 3) (simpleExtension ⊤ {0, 1}) {2} ∧
      ¬ @IsMaximalConnected (Fin 3) (simpleExtension ⊤ {0, 1}) := by
  have mem_zero_of_open_t :
      ∀ {W : Set (Fin 3)},
        IsOpen[simpleExtension (⊤ : TopologicalSpace (Fin 3)) {0, 1}] W →
          W.Nonempty → (0 : Fin 3) ∈ W := by
    intro W hW ⟨w, hwW⟩
    rcases isOpen_simpleExtension_iff.mp hW with ⟨U, V, hU, hV, rfl⟩
    rcases hwW with hwU | ⟨hwV, -⟩
    · have hU_eq : U = Set.univ :=
        ((isOpen_top_iff U).mp hU).resolve_left
          (fun h ↦ Set.eq_empty_iff_forall_notMem.mp h w hwU)
      exact Or.inl (hU_eq.symm ▸ Set.mem_univ 0)
    · have hV_eq : V = Set.univ :=
        ((isOpen_top_iff V).mp hV).resolve_left
          (fun h ↦ Set.eq_empty_iff_forall_notMem.mp h w hwV)
      exact Or.inr ⟨hV_eq.symm ▸ Set.mem_univ 0, Or.inl rfl⟩
  have h_open : IsOpen[simpleExtension (⊤ : TopologicalSpace (Fin 3)) {0, 1}]
      ({0, 1} : Set (Fin 3)) :=
    isOpen_simpleExtension_self
  have h_conn_01 : @IsConnected (Fin 3) (simpleExtension ⊤ {0, 1}) {0, 1} := by
    refine ⟨⟨0, Or.inl rfl⟩, fun U V hU hV _ ⟨u, _, huU⟩ ⟨v, _, hvV⟩ ↦ ?_⟩
    exact ⟨0, Or.inl rfl, mem_zero_of_open_t hU ⟨u, huU⟩, mem_zero_of_open_t hV ⟨v, hvV⟩⟩
  have h_conn_2 : @IsConnected (Fin 3) (simpleExtension ⊤ {0, 1}) {2} :=
    @isConnected_singleton (Fin 3) (simpleExtension ⊤ {0, 1}) 2
  refine ⟨h_open, h_conn_01, h_conn_2, fun hmax ↦ ?_⟩
  have hnot_open0 : ¬ IsOpen[simpleExtension (⊤ : TopologicalSpace (Fin 3)) {0, 1}]
      ({0} : Set (Fin 3)) := by
    intro h0
    rcases isOpen_simpleExtension_iff.mp h0 with ⟨U, V, hU, hV, hEq⟩
    have h1_not : (1 : Fin 3) ∉ ({0} : Set (Fin 3)) := by decide
    have h1U : (1 : Fin 3) ∉ U := fun h ↦ h1_not (hEq.symm ▸ Or.inl h)
    have h1V : (1 : Fin 3) ∉ V := fun h ↦ h1_not (hEq.symm ▸ Or.inr ⟨h, Or.inr rfl⟩)
    have hUe : U = ∅ :=
      ((isOpen_top_iff U).mp hU).resolve_right (fun h ↦ h1U (h ▸ Set.mem_univ 1))
    have hVe : V = ∅ :=
      ((isOpen_top_iff V).mp hV).resolve_right (fun h ↦ h1V (h ▸ Set.mem_univ 1))
    have h0_mem : (0 : Fin 3) ∈ ({0} : Set (Fin 3)) := rfl
    rw [hEq, hUe, hVe] at h0_mem
    simp only [Set.empty_union, Set.empty_inter, Set.mem_empty_iff_false] at h0_mem
  have hlt : simpleExtension (simpleExtension (⊤ : TopologicalSpace (Fin 3)) {0, 1}) {0} <
      simpleExtension ⊤ {0, 1} :=
    simpleExtension_lt_of_not_isOpen hnot_open0
  have hc' : @ConnectedSpace (Fin 3)
      (simpleExtension (simpleExtension (⊤ : TopologicalSpace (Fin 3)) {0, 1}) {0}) := by
    refine @ConnectedSpace.mk (Fin 3)
      (simpleExtension (simpleExtension (⊤ : TopologicalSpace (Fin 3)) {0, 1}) {0})
      (@PreconnectedSpace.mk (Fin 3)
        (simpleExtension (simpleExtension (⊤ : TopologicalSpace (Fin 3)) {0, 1}) {0}) ?_)
      inferInstance
    have mem_zero_of_open' :
        ∀ {W : Set (Fin 3)},
          IsOpen[simpleExtension (simpleExtension (⊤ : TopologicalSpace (Fin 3)) {0, 1}) {0}] W →
            W.Nonempty → (0 : Fin 3) ∈ W := by
      intro W hW ⟨w, hwW⟩
      rcases isOpen_simpleExtension_iff.mp hW with ⟨U, V, hU, -, rfl⟩
      rcases hwW with hwU | ⟨hwV, hw0⟩
      · exact Or.inl (mem_zero_of_open_t hU ⟨w, hwU⟩)
      · have h0_eq : w = 0 := Set.mem_singleton_iff.mp hw0
        subst h0_eq
        exact Or.inr ⟨hwV, hw0⟩
    rintro U V hU hV - ⟨u, -, huU⟩ ⟨v, -, hvV⟩
    exact ⟨0, Set.mem_univ 0, mem_zero_of_open' hU ⟨u, huU⟩, mem_zero_of_open' hV ⟨v, hvV⟩⟩
  exact @IsMaximalConnected.not_connectedSpace_of_lt (Fin 3) (simpleExtension ⊤ {0, 1})
    hmax _ hlt hc'

end ConcreteWitnesses

end PaperLib.TopologicalSpace
