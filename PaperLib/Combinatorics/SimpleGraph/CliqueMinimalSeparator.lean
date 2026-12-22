module

public import PaperLib.Combinatorics.SimpleGraph.MinimalSeparator

import TauCeti.Combinatorics.SimpleGraph.Connectivity.ArrowWalk

/-!
# Induced Connected Components, Clique Minimal Separators, and Atoms

This module develops induced connected components, clique minimal separators, clique minimal
separator decompositions `(A, B, S)_G`, prime induced subgraphs, and atoms in simple graphs on
canonical `SimpleGraph` carriers (`SimpleGraph.externalNeighborSet`, `SimpleGraph.IsVertexSep`,
`SimpleGraph.IsMinVertexSep`, `SimpleGraph.IsMinimalSeparator`, and
`SimpleGraph.IsFullComponentOf`).

## Main declarations

- `SimpleGraph.IsConnectedComponentOf`, `SimpleGraph.isConnectedComponentOf_iff_maximal_connected`,
  `SimpleGraph.connectedComponentOf`, `SimpleGraph.isConnectedComponentOf_connectedComponentOf`
- `SimpleGraph.isFullComponentOf_iff_isConnectedComponentOf_and_externalNeighborSet_eq`,
  `SimpleGraph.isMinVertexSep_iff_exists_isConnectedComponentOf_externalNeighborSet_eq`,
  `SimpleGraph.isMinimalSeparator_iff_exists_isConnectedComponentOf_externalNeighborSet_eq`
- `SimpleGraph.IsCliqueMinimalSeparator`, `SimpleGraph.Iso.isCliqueMinimalSeparator_iff`
- `SimpleGraph.IsCliqueSepDecomp`, `SimpleGraph.IsCliqueMinimalSeparator.exists_isCliqueSepDecomp`
- `SimpleGraph.HasCliqueMinimalSeparatorIn`, `SimpleGraph.IsPrimeSubgraph`,
  `SimpleGraph.isPrimeSubgraph_of_isClique`
- `SimpleGraph.IsAtom`, `SimpleGraph.IsPrimeSubgraph.exists_subset_isAtom`,
  `SimpleGraph.hasCliqueMinimalSeparatorIn_induce_preimage_iff`,
  `SimpleGraph.isPrimeSubgraph_induce_preimage_iff`, `SimpleGraph.IsAtom.induce_preimage`,
  `SimpleGraph.isAtom_induce_preimage_iff`

## References

* Pei Heng, Yi Sun, Jianhua Guo, *An efficient recursive decomposition algorithm for undirected
  graphs*, arXiv:2602.19189 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Induced Connected Components -/

section InducedComponents

variable {V : Type*} {G : SimpleGraph V}

/-- A subset `C ⊆ V` is a connected component of the induced subgraph `G_U` (`G.induce U`) if
`C ⊆ U`, `G.induce C` is connected, and `C` is anti-complete to `U \ C`. -/
def IsConnectedComponentOf (G : SimpleGraph V) (U C : Set V) : Prop :=
  C ⊆ U ∧ (G.induce C).Connected ∧ G.IsAntiCompleteBetween C (U \ C)

lemma isConnectedComponentOf_def (G : SimpleGraph V) (U C : Set V) :
    IsConnectedComponentOf G U C =
      (C ⊆ U ∧ (G.induce C).Connected ∧ G.IsAntiCompleteBetween C (U \ C)) := by rfl

@[simp, grind =]
theorem isConnectedComponentOf_iff {U C : Set V} :
    IsConnectedComponentOf G U C ↔
      C ⊆ U ∧ (G.induce C).Connected ∧ G.IsAntiCompleteBetween C (U \ C) := Iff.rfl

theorem IsConnectedComponentOf.subset {U C : Set V} (h : IsConnectedComponentOf G U C) :
    C ⊆ U := h.1

theorem IsConnectedComponentOf.connected {U C : Set V} (h : IsConnectedComponentOf G U C) :
    (G.induce C).Connected := h.2.1

theorem IsConnectedComponentOf.isAntiCompleteBetween {U C : Set V}
    (h : IsConnectedComponentOf G U C) : G.IsAntiCompleteBetween C (U \ C) := h.2.2

theorem IsConnectedComponentOf.nonempty {U C : Set V} (h : IsConnectedComponentOf G U C) :
    C.Nonempty := by obtain ⟨⟨v, hv⟩⟩ := h.2.1.nonempty; exact ⟨v, hv⟩

/-- Any walk inside `U` starting in a subset `C` anti-complete to `U \ C` stays in `C`. -/
theorem walk_mem_of_isAntiCompleteBetween {U C : Set V}
    (hanti : G.IsAntiCompleteBetween C (U \ C)) {x y : V} (p : G.Walk x y)
    (hx : x ∈ C) (hp : ∀ w ∈ p.support, w ∈ U) : y ∈ C := by
  induction p with
  | nil => exact hx
  | @cons a b c hab q ih =>
    have hbC : b ∈ C := by
      by_contra hbnotC; exact hanti hx ⟨hp b (by simp), hbnotC⟩ hab
    exact ih hbC fun w hw ↦ hp w (by simp [hw])

/-- Every support vertex of a walk inside `U` starting in `C` stays in `C` when `C` is
anti-complete to `U \ C`. -/
theorem walk_support_mem_of_isAntiCompleteBetween {U C : Set V}
    (hanti : G.IsAntiCompleteBetween C (U \ C)) {x y : V} (p : G.Walk x y)
    (hx : x ∈ C) (hp : ∀ w ∈ p.support, w ∈ U) : ∀ z ∈ p.support, z ∈ C := by
  induction p with
  | nil => intro z hz; rw [Walk.support_nil, List.mem_singleton] at hz; exact hz ▸ hx
  | @cons a b c hab q ih =>
    have hbC : b ∈ C := by
      by_contra hbnotC; exact hanti hx ⟨hp b (by simp), hbnotC⟩ hab
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hzq
    · exact hx
    · exact ih hbC (fun w hw ↦ hp w (by simp [hw])) z hzq

/-- Any connected subset `D ⊆ U` meeting a connected component `C` of `U` is contained in `C`. -/
theorem IsConnectedComponentOf.subset_of_connected {U C D : Set V}
    (hC : IsConnectedComponentOf G U C) (hD : (G.induce D).Connected)
    (hDU : D ⊆ U) (hinter : (C ∩ D).Nonempty) : D ⊆ C := by
  obtain ⟨x, hxC, hxD⟩ := hinter
  intro y hyD
  obtain ⟨p, hp⟩ := reachable_induce_iff.mp (hD.preconnected ⟨x, hxD⟩ ⟨y, hyD⟩)
  exact walk_mem_of_isAntiCompleteBetween hC.2.2 p hxC fun w hw ↦ hDU (hp w hw)

/-- Any two connected components of `G_U` are either equal or disjoint. -/
theorem IsConnectedComponentOf.eq_or_disjoint {U C₁ C₂ : Set V}
    (h₁ : IsConnectedComponentOf G U C₁) (h₂ : IsConnectedComponentOf G U C₂) :
    C₁ = C₂ ∨ Disjoint C₁ C₂ := by
  classical
  by_cases h : (C₁ ∩ C₂).Nonempty
  · exact Or.inl (Set.Subset.antisymm
      (h₂.subset_of_connected h₁.2.1 h₁.1 (Set.inter_comm C₁ C₂ ▸ h))
      (h₁.subset_of_connected h₂.2.1 h₂.1 h))
  · exact Or.inr (Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp h))

theorem IsConnectedComponentOf.eq_of_mem {U C₁ C₂ : Set V} {x : V}
    (h₁ : IsConnectedComponentOf G U C₁) (h₂ : IsConnectedComponentOf G U C₂)
    (hx₁ : x ∈ C₁) (hx₂ : x ∈ C₂) : C₁ = C₂ :=
  (h₁.eq_or_disjoint h₂).resolve_right fun hdisj ↦ Set.disjoint_left.mp hdisj hx₁ hx₂

/-- Maximal-connected characterization of induced connected components: `C` is a connected component
of `G_U` if and only if `C ⊆ U`, `G_C` is connected, and no strictly larger subset `H ⊆ U` induces a
connected subgraph. -/
theorem isConnectedComponentOf_iff_maximal_connected {U C : Set V} :
    IsConnectedComponentOf G U C ↔
      C ⊆ U ∧ (G.induce C).Connected ∧
        ∀ H : Set V, C ⊆ H → H ⊆ U → (G.induce H).Connected → H = C := by
  refine ⟨fun hC ↦ ⟨hC.1, hC.2.1, fun H hCH hHU hHconn ↦ ?_⟩, fun ⟨hCU, hCconn, hmax⟩ ↦
    ⟨hCU, hCconn, fun x hx y hy hadj ↦ ?_⟩⟩
  · obtain ⟨v, hv⟩ := hC.nonempty
    exact Set.Subset.antisymm (hC.subset_of_connected hHconn hHU ⟨v, hv, hCH hv⟩) hCH
  · have hconn_ins : (G.induce (insert y C)).Connected := by
      rw [connected_iff]
      refine ⟨fun a b ↦ ?_, ⟨⟨x, Or.inr hx⟩⟩⟩
      have hreach (z : (insert y C : Set V)) :
          (G.induce (insert y C)).Reachable ⟨x, Or.inr hx⟩ z := by
        rcases z.property with hzy | hzC
        · exact (Subtype.ext hzy : z = ⟨y, Or.inl rfl⟩) ▸ Adj.reachable hadj
        · obtain ⟨p, hp⟩ := reachable_induce_iff.mp (hCconn.preconnected ⟨x, hx⟩ ⟨z.val, hzC⟩)
          exact reachable_induce_iff.mpr ⟨p, fun w hw ↦ Or.inr (hp w hw)⟩
      exact (hreach a).symm.trans (hreach b)
    have hEq : insert y C = C := hmax (insert y C) (Set.subset_insert y C)
      (Set.insert_subset hy.1 hCU) hconn_ins
    exact hy.2 (hEq ▸ Set.mem_insert y C)

/-- Every external neighbor of a connected component `C` of `G_U` lies in `Uᶜ`. -/
theorem IsConnectedComponentOf.externalNeighborSet_subset_compl {U C : Set V}
    (hC : IsConnectedComponentOf G U C) : G.externalNeighborSet C ⊆ Uᶜ :=
  fun _ ⟨hvC, _, huC, hadj⟩ hvU ↦ hC.2.2 huC ⟨hvU, hvC⟩ hadj

/-- Every external neighbor of a connected component `M` of `G_{Aᶜ}` lies in `A`. -/
theorem IsConnectedComponentOf.externalNeighborSet_subset {A M : Set V}
    (hM : IsConnectedComponentOf G Aᶜ M) : G.externalNeighborSet M ⊆ A := by
  intro v hv; simpa using hM.externalNeighborSet_subset_compl hv

/-- The connected component of `G_U` containing `x ∈ U`. -/
def connectedComponentOf (G : SimpleGraph V) (U : Set V) (x : V) (hx : x ∈ U) : Set V :=
  {y : V | ∃ hy : y ∈ U, (G.induce U).Reachable ⟨x, hx⟩ ⟨y, hy⟩}

lemma connectedComponentOf_def (G : SimpleGraph V) (U : Set V) (x : V) (hx : x ∈ U) :
    connectedComponentOf G U x hx =
      {y : V | ∃ hy : y ∈ U, (G.induce U).Reachable ⟨x, hx⟩ ⟨y, hy⟩} := by rfl

@[simp, grind =]
theorem mem_connectedComponentOf_iff {U : Set V} {x y : V} (hx : x ∈ U) :
    y ∈ connectedComponentOf G U x hx ↔
      ∃ hy : y ∈ U, (G.induce U).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := Iff.rfl

theorem self_mem_connectedComponentOf (G : SimpleGraph V) (U : Set V) {x : V} (hx : x ∈ U) :
    x ∈ connectedComponentOf G U x hx := ⟨hx, .refl _⟩

theorem connectedComponentOf_subset (G : SimpleGraph V) (U : Set V) {x : V} (hx : x ∈ U) :
    connectedComponentOf G U x hx ⊆ U := fun _ hy ↦ hy.1

/-- Lifting a support vertex of a walk `p` into the induced subgraph `G.induce X`. -/
theorem mem_support_induce_of_mem_support {X : Set V} {u v : X} {p : G.Walk u.val v.val}
    (hp : ∀ w ∈ p.support, w ∈ X) {w : V} (hw : w ∈ p.support) :
    (⟨w, hp w hw⟩ : X) ∈ (p.induce X hp).support := by
  have h1 : w ∈ ((p.induce X hp).map (Embedding.induce X).toHom).support := by
    rwa [Walk.map_induce p hp]
  rw [Walk.support_map, List.mem_map] at h1
  obtain ⟨z, hz, hzw⟩ := h1
  exact (Subtype.ext hzw : z = ⟨w, hp w hw⟩) ▸ hz

/-- Projecting a support vertex of an induced walk `p.induce X hp` back to `p.support`. -/
theorem Walk.mem_support_of_mem_support_induce {X : Set V} {u v : X} {p : G.Walk u.val v.val}
    (hp : ∀ w ∈ p.support, w ∈ X) {z : X} (hz : z ∈ (p.induce X hp).support) :
    z.val ∈ p.support := by
  have h1 : z.val ∈ ((p.induce X hp).map (Embedding.induce X).toHom).support := by
    rw [Walk.support_map]; exact List.mem_map_of_mem hz
  rwa [Walk.map_induce p hp] at h1

/-- For any `x ∈ U`, `connectedComponentOf G U x hx` is a connected component of `G_U`. -/
theorem isConnectedComponentOf_connectedComponentOf (G : SimpleGraph V) (U : Set V) {x : V}
    (hx : x ∈ U) : IsConnectedComponentOf G U (connectedComponentOf G U x hx) := by
  refine ⟨connectedComponentOf_subset G U hx, ?_, fun a ha b hb hadj ↦ ?_⟩
  · rw [connected_iff]
    refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ?_, ⟨⟨x, self_mem_connectedComponentOf G U hx⟩⟩⟩
    obtain ⟨p, hp⟩ := reachable_induce_iff.mp (ha.2.symm.trans hb.2)
    refine reachable_induce_iff.mpr ⟨p, fun w hw ↦ ⟨hp w hw, ?_⟩⟩
    have hmem := mem_support_induce_of_mem_support (u := ⟨a, ha.1⟩) (v := ⟨b, hb.1⟩) hp hw
    exact ha.2.trans (Walk.reachable_of_mem_support (p.induce U hp).start_mem_support hmem)
  · exact hb.2 ⟨hb.1, ha.2.trans (Adj.reachable (G := G.induce U) hadj)⟩

theorem exists_isConnectedComponentOf_mem (G : SimpleGraph V) {U : Set V} {x : V} (hx : x ∈ U) :
    ∃ C : Set V, IsConnectedComponentOf G U C ∧ x ∈ C :=
  ⟨connectedComponentOf G U x hx, isConnectedComponentOf_connectedComponentOf G U hx,
    self_mem_connectedComponentOf G U hx⟩

theorem IsConnectedComponentOf.eq_connectedComponentOf {U C : Set V}
    (hC : IsConnectedComponentOf G U C) {x : V} (hx : x ∈ C) :
    C = connectedComponentOf G U x (hC.subset hx) :=
  hC.eq_of_mem (isConnectedComponentOf_connectedComponentOf G U (hC.subset hx)) hx
    (self_mem_connectedComponentOf G U (hC.subset hx))

/-- If `G.induce U` is connected, then `U` is the unique connected component of `G_U`. -/
theorem isConnectedComponentOf_iff_eq_self_of_connected {U M : Set V}
    (hU : (G.induce U).Connected) :
    IsConnectedComponentOf G U M ↔ M = U := by
  have hself : IsConnectedComponentOf G U U :=
    ⟨Set.Subset.rfl, hU, fun _ _ _ hy _ ↦ hy.2 hy.1⟩
  refine ⟨fun hM ↦ ?_, fun hEq ↦ hEq ▸ hself⟩
  obtain ⟨x, hxM⟩ := hM.nonempty
  exact hM.eq_of_mem hself hxM (hM.1 hxM)

/-- A vertex `x ∈ U` isolated in `G.induce U` forms a singleton connected component of `G_U`. -/
theorem isConnectedComponentOf_singleton {U : Set V} {x : V} (hx : x ∈ U)
    (hanti : ∀ y ∈ U, y ≠ x → ¬ G.Adj x y) :
    IsConnectedComponentOf G U ({x} : Set V) := by
  refine ⟨Set.singleton_subset_iff.mpr hx, ?_, fun _ hu v hv hadj ↦ hanti v hv.1 hv.2 (hu ▸ hadj)⟩
  rw [connected_iff]
  refine ⟨fun a b ↦ ?_, ⟨⟨x, rfl⟩⟩⟩
  have ha : a = ⟨x, rfl⟩ := Subtype.ext a.property
  have hb : b = ⟨x, rfl⟩ := Subtype.ext b.property
  exact ha ▸ hb ▸ .refl _

end InducedComponents

/-! ### 2. Clique Minimal Separators, Decompositions, Prime Subgraphs, and Atoms -/

section CliqueSeparatorsAndAtoms

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A subset `X ⊆ V` is an `S`-full component of `G` if and only if `X` is a connected component of
`G_{Sᶜ}` whose external neighborhood in `G` equals `S`. -/
theorem isFullComponentOf_iff_isConnectedComponentOf_and_externalNeighborSet_eq {S X : Set V} :
    G.IsFullComponentOf S X ↔ IsConnectedComponentOf G Sᶜ X ∧ G.externalNeighborSet X = S := by
  rw [SimpleGraph.isFullComponentOf_iff, isConnectedComponentOf_iff, SimpleGraph.isFullTo_iff]
  refine ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨⟨h1, h2, h3⟩, ?_⟩,
    fun ⟨⟨h1, h2, h3⟩, h4⟩ ↦ ⟨h1, h2, h3, h4.symm.subset⟩⟩
  have hC : IsConnectedComponentOf G Sᶜ X := ⟨h1, h2, h3⟩
  exact Set.Subset.antisymm hC.externalNeighborSet_subset h4

theorem isFullComponentOf_isConnectedComponentOf {S X : Set V} (h : G.IsFullComponentOf S X) :
    IsConnectedComponentOf G Sᶜ X :=
  (isFullComponentOf_iff_isConnectedComponentOf_and_externalNeighborSet_eq.mp h).1

theorem isFullComponentOf_externalNeighborSet_eq {S X : Set V} (h : G.IsFullComponentOf S X) :
    G.externalNeighborSet X = S :=
  (isFullComponentOf_iff_isConnectedComponentOf_and_externalNeighborSet_eq.mp h).2

/-- Leimer's characterization of minimal `u`–`v` separators: `S` is a minimal `u`–`v` separator in
`G` if and only if there exist two disjoint connected components `X, Y` of `G_{Sᶜ}` containing `u`
and `v` respectively with `N_G(X) = S = N_G(Y)`. -/
theorem isMinVertexSep_iff_exists_isConnectedComponentOf_externalNeighborSet_eq
    {u v : V} {S : Set V} :
    G.IsMinVertexSep u v S ↔
      ∃ X Y : Set V,
        IsConnectedComponentOf G Sᶜ X ∧ IsConnectedComponentOf G Sᶜ Y ∧
          G.externalNeighborSet X = S ∧ G.externalNeighborSet Y = S ∧
          Disjoint X Y ∧ u ∈ X ∧ v ∈ Y := by
  rw [SimpleGraph.isMinVertexSep_iff_exists_isFullComponentOf]
  simp only [isFullComponentOf_iff_isConnectedComponentOf_and_externalNeighborSet_eq]
  exact ⟨fun ⟨X, Y, ⟨hX1, hX2⟩, ⟨hY1, hY2⟩, hd, hu, hv⟩ ↦
      ⟨X, Y, hX1, hY1, hX2, hY2, hd, hu, hv⟩,
    fun ⟨X, Y, hX1, hY1, hX2, hY2, hd, hu, hv⟩ ↦
      ⟨X, Y, ⟨hX1, hX2⟩, ⟨hY1, hY2⟩, hd, hu, hv⟩⟩

/-- A subset `S ⊆ V` is a minimal separator of `G` if and only if there exist two disjoint connected
components `X, Y` of `G_{Sᶜ}` with `N_G(X) = S = N_G(Y)`. -/
theorem isMinimalSeparator_iff_exists_isConnectedComponentOf_externalNeighborSet_eq {S : Set V} :
    G.IsMinimalSeparator S ↔
      ∃ X Y : Set V,
        IsConnectedComponentOf G Sᶜ X ∧ IsConnectedComponentOf G Sᶜ Y ∧
          G.externalNeighborSet X = S ∧ G.externalNeighborSet Y = S ∧ Disjoint X Y := by
  rw [SimpleGraph.isMinimalSeparator_iff_exists_two_isFullComponentOf]
  simp only [isFullComponentOf_iff_isConnectedComponentOf_and_externalNeighborSet_eq]
  exact ⟨fun ⟨X, Y, ⟨hX1, hX2⟩, ⟨hY1, hY2⟩, hd⟩ ↦ ⟨X, Y, hX1, hY1, hX2, hY2, hd⟩,
    fun ⟨X, Y, hX1, hY1, hX2, hY2, hd⟩ ↦ ⟨X, Y, ⟨hX1, hX2⟩, ⟨hY1, hY2⟩, hd⟩⟩

/-- A subset `S ⊆ V` is a **clique minimal separator** of `G` if `S` is a minimal separator of `G`
and `S` is a clique in `G`. -/
def IsCliqueMinimalSeparator (G : SimpleGraph V) (S : Set V) : Prop :=
  G.IsMinimalSeparator S ∧ G.IsClique S

lemma isCliqueMinimalSeparator_def (G : SimpleGraph V) (S : Set V) :
    IsCliqueMinimalSeparator G S = (G.IsMinimalSeparator S ∧ G.IsClique S) := by rfl

@[simp, grind =]
theorem isCliqueMinimalSeparator_iff {S : Set V} :
    IsCliqueMinimalSeparator G S ↔ G.IsMinimalSeparator S ∧ G.IsClique S := Iff.rfl

theorem IsCliqueMinimalSeparator.isMinimalSeparator {S : Set V}
    (h : IsCliqueMinimalSeparator G S) : G.IsMinimalSeparator S := h.1

theorem IsCliqueMinimalSeparator.isClique {S : Set V}
    (h : IsCliqueMinimalSeparator G S) : G.IsClique S := h.2

/-- Clique minimal separators are preserved and reflected under graph isomorphism. -/
theorem Iso.isCliqueMinimalSeparator_iff (e : G ≃g H) {S : Set V} :
    IsCliqueMinimalSeparator H (e '' S) ↔ IsCliqueMinimalSeparator G S := by
  rw [SimpleGraph.isCliqueMinimalSeparator_iff, SimpleGraph.isCliqueMinimalSeparator_iff,
    e.isMinimalSeparator_iff]
  refine and_congr_right fun _ ↦ ⟨fun h x hx y hy hne ↦ ?_, fun h x hx y hy hne ↦ ?_⟩
  · exact e.map_adj_iff.mp (h (Set.mem_image_of_mem e hx) (Set.mem_image_of_mem e hy)
      (e.injective.ne hne))
  · rcases hx with ⟨x', hx', rfl⟩; rcases hy with ⟨y', hy', rfl⟩
    exact e.map_adj_iff.mpr (h hx' hy' fun hxy ↦ hne (congrArg e hxy))

/-- A triple `(A, B, S)` is a **clique minimal separator decomposition** `(A, B, S)_G` of `G` if
`S` is a clique minimal separator of `G`, `A` is an `S`-full component of `G`, and
`B = V \ (A ∪ S)`. -/
def IsCliqueSepDecomp (G : SimpleGraph V) (A B S : Set V) : Prop :=
  IsCliqueMinimalSeparator G S ∧ G.IsFullComponentOf S A ∧ B = (A ∪ S)ᶜ

lemma isCliqueSepDecomp_def (G : SimpleGraph V) (A B S : Set V) :
    IsCliqueSepDecomp G A B S =
      (IsCliqueMinimalSeparator G S ∧ G.IsFullComponentOf S A ∧ B = (A ∪ S)ᶜ) := by rfl

@[simp, grind =]
theorem isCliqueSepDecomp_iff {A B S : Set V} :
    IsCliqueSepDecomp G A B S ↔
      IsCliqueMinimalSeparator G S ∧ G.IsFullComponentOf S A ∧ B = (A ∪ S)ᶜ := Iff.rfl

theorem IsCliqueSepDecomp.isCliqueMinimalSeparator {A B S : Set V}
    (h : IsCliqueSepDecomp G A B S) : IsCliqueMinimalSeparator G S := h.1

theorem IsCliqueSepDecomp.isMinimalSeparator {A B S : Set V}
    (h : IsCliqueSepDecomp G A B S) : G.IsMinimalSeparator S := h.1.1

theorem IsCliqueSepDecomp.isClique {A B S : Set V}
    (h : IsCliqueSepDecomp G A B S) : G.IsClique S := h.1.2

theorem IsCliqueSepDecomp.isFullComponentOf {A B S : Set V}
    (h : IsCliqueSepDecomp G A B S) : G.IsFullComponentOf S A := h.2.1

theorem IsCliqueSepDecomp.eq_compl_union {A B S : Set V}
    (h : IsCliqueSepDecomp G A B S) : B = (A ∪ S)ᶜ := h.2.2

theorem IsCliqueSepDecomp.eq_compl_sdiff {A B S : Set V}
    (h : IsCliqueSepDecomp G A B S) : B = Sᶜ \ A := by rw [h.2.2]; ext x; simp [and_comm]

theorem IsCliqueSepDecomp.disjoint_left_sep {A B S : Set V}
    (h : IsCliqueSepDecomp G A B S) : Disjoint A S := h.2.1.disjoint_sep

theorem IsCliqueSepDecomp.disjoint_right_sep {A B S : Set V}
    (h : IsCliqueSepDecomp G A B S) : Disjoint B S := by
  rw [h.2.2]; exact Set.disjoint_left.mpr fun _ hxB hxS ↦ hxB (Or.inr hxS)

theorem IsCliqueSepDecomp.disjoint_left_right {A B S : Set V}
    (h : IsCliqueSepDecomp G A B S) : Disjoint A B := by
  rw [h.2.2]; exact Set.disjoint_right.mpr fun _ hxB hxA ↦ hxB (Or.inl hxA)

theorem IsCliqueSepDecomp.union_eq_univ {A B S : Set V}
    (h : IsCliqueSepDecomp G A B S) : A ∪ B ∪ S = Set.univ := by
  rw [h.2.2]; ext x; by_cases hxA : x ∈ A <;> by_cases hxS : x ∈ S <;> simp [hxA, hxS]

theorem IsCliqueSepDecomp.union_sep_union_sep_eq_univ {A B S : Set V}
    (h : IsCliqueSepDecomp G A B S) : (A ∪ S) ∪ (B ∪ S) = Set.univ := by
  rw [h.2.2]; ext x; by_cases hxA : x ∈ A <;> by_cases hxS : x ∈ S <;> simp [hxA, hxS]

theorem IsCliqueSepDecomp.inter_sep_eq {A B S : Set V}
    (h : IsCliqueSepDecomp G A B S) : (A ∪ S) ∩ (B ∪ S) = S := by
  rw [h.2.2]; ext x; by_cases hxS : x ∈ S <;> by_cases hxA : x ∈ A <;> simp [hxS, hxA]

theorem IsCliqueSepDecomp.nonempty_left {A B S : Set V}
    (h : IsCliqueSepDecomp G A B S) : A.Nonempty := h.2.1.nonempty

/-- In a clique separator decomposition `(A, B, S)_G`, `B` contains an `S`-full component `A'`. -/
theorem IsCliqueSepDecomp.exists_fullComponent_subset_right {A B S : Set V}
    (h : IsCliqueSepDecomp G A B S) :
    ∃ A' : Set V, G.IsFullComponentOf S A' ∧ A' ⊆ B := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hdisj⟩ :=
    SimpleGraph.isMinimalSeparator_iff_exists_two_isFullComponentOf.mp h.1.1
  rcases h.2.1.eq_or_disjoint hC₁ with rfl | hdisj₁
  · refine ⟨C₂, hC₂, ?_⟩
    rw [h.eq_compl_sdiff]; exact fun x hx ↦ ⟨hC₂.1 hx, Set.disjoint_right.mp hdisj hx⟩
  · refine ⟨C₁, hC₁, ?_⟩
    rw [h.eq_compl_sdiff]; exact fun x hx ↦ ⟨hC₁.1 hx, Set.disjoint_right.mp hdisj₁ hx⟩

theorem IsCliqueSepDecomp.nonempty_right {A B S : Set V}
    (h : IsCliqueSepDecomp G A B S) : B.Nonempty := by
  obtain ⟨A', hA', hsub⟩ := h.exists_fullComponent_subset_right
  exact hA'.nonempty.mono hsub

theorem IsCliqueSepDecomp.isAntiCompleteBetween {A B S : Set V}
    (h : IsCliqueSepDecomp G A B S) : G.IsAntiCompleteBetween A B := by
  rw [h.eq_compl_sdiff]; exact h.2.1.2.2.1

theorem IsCliqueSepDecomp.externalNeighborSet_left {A B S : Set V}
    (h : IsCliqueSepDecomp G A B S) : G.externalNeighborSet A = S :=
  isFullComponentOf_externalNeighborSet_eq h.2.1

theorem IsCliqueSepDecomp.externalNeighborSet_right {A B S : Set V}
    (h : IsCliqueSepDecomp G A B S) : G.externalNeighborSet B = S := by
  obtain ⟨A', hA', hA'B⟩ := h.exists_fullComponent_subset_right
  refine Set.Subset.antisymm ?_ ?_
  · rintro v ⟨hvB, u, huB, hadj⟩
    by_contra hvS
    have hvA : v ∈ A := by by_contra hvA; exact hvB (h.2.2 ▸ fun h ↦ h.elim hvA hvS)
    exact h.isAntiCompleteBetween hvA huB hadj.symm
  · intro s hs
    obtain ⟨_, a', ha'A', hadj⟩ := hA'.2.2.2 hs
    exact ⟨fun hsB ↦ Set.disjoint_left.mp h.disjoint_right_sep hsB hs, a', hA'B ha'A', hadj⟩

/-- Every vertex `a ∈ A` and `b ∈ B` in a clique separator decomposition `(A, B, S)_G` are
separated by `S` in `G`. -/
theorem IsCliqueSepDecomp.isVertexSep {A B S : Set V}
    (h : IsCliqueSepDecomp G A B S) {a b : V} (ha : a ∈ A) (hb : b ∈ B) :
    G.IsVertexSep a b S := by
  refine SimpleGraph.isVertexSep_iff.mpr ⟨h.2.1.1 ha,
    Set.disjoint_left.mp h.disjoint_right_sep hb, fun p ↦ ?_⟩
  by_contra! hp
  exact Set.disjoint_left.mp h.disjoint_left_right
    (walk_mem_of_isAntiCompleteBetween h.2.1.2.2.1 p ha hp) hb

/-- Every clique minimal separator `S` of `G` induces a clique minimal separator decomposition
`(A, B, S)_G`. -/
theorem IsCliqueMinimalSeparator.exists_isCliqueSepDecomp {S : Set V}
    (hS : IsCliqueMinimalSeparator G S) :
    ∃ A B : Set V, IsCliqueSepDecomp G A B S := by
  obtain ⟨A, _, hA, -, -⟩ :=
    SimpleGraph.isMinimalSeparator_iff_exists_two_isFullComponentOf.mp hS.1
  exact ⟨A, (A ∪ S)ᶜ, hS, hA, rfl⟩

/-- The induced subgraph `G_H` (`G.induce H`) contains a clique minimal separator. -/
def HasCliqueMinimalSeparatorIn (G : SimpleGraph V) (H : Set V) : Prop :=
  ∃ S : Set H, IsCliqueMinimalSeparator (G.induce H) S

lemma hasCliqueMinimalSeparatorIn_def (G : SimpleGraph V) (H : Set V) :
    HasCliqueMinimalSeparatorIn G H =
      ∃ S : Set H, IsCliqueMinimalSeparator (G.induce H) S := by rfl

@[simp, grind =]
theorem hasCliqueMinimalSeparatorIn_iff {H : Set V} :
    HasCliqueMinimalSeparatorIn G H ↔
      ∃ S : Set H, IsCliqueMinimalSeparator (G.induce H) S := Iff.rfl

/-- An induced subgraph `G_H` is **prime** (a connected subgraph containing no clique minimal
separator) if `G.induce H` is connected and contains no clique minimal separator. -/
def IsPrimeSubgraph (G : SimpleGraph V) (H : Set V) : Prop :=
  (G.induce H).Connected ∧ ¬ HasCliqueMinimalSeparatorIn G H

lemma isPrimeSubgraph_def (G : SimpleGraph V) (H : Set V) :
    IsPrimeSubgraph G H =
      ((G.induce H).Connected ∧ ¬ HasCliqueMinimalSeparatorIn G H) := by rfl

@[simp, grind =]
theorem isPrimeSubgraph_iff {H : Set V} :
    IsPrimeSubgraph G H ↔
      (G.induce H).Connected ∧ ¬ HasCliqueMinimalSeparatorIn G H := Iff.rfl

theorem IsPrimeSubgraph.connected {H : Set V} (h : IsPrimeSubgraph G H) :
    (G.induce H).Connected := h.1

theorem IsPrimeSubgraph.not_hasCliqueMinimalSeparatorIn {H : Set V}
    (h : IsPrimeSubgraph G H) : ¬ HasCliqueMinimalSeparatorIn G H := h.2

theorem IsPrimeSubgraph.nonempty {H : Set V} (h : IsPrimeSubgraph G H) :
    H.Nonempty := by obtain ⟨⟨v, hv⟩⟩ := h.1.nonempty; exact ⟨v, hv⟩

/-- Every nonempty clique `H` of `G` induces a prime subgraph of `G`. -/
theorem isPrimeSubgraph_of_isClique {H : Set V} (hH : G.IsClique H) (hne : H.Nonempty) :
    IsPrimeSubgraph G H := by
  obtain ⟨v₀, hv₀⟩ := hne
  refine ⟨?_, ?_⟩
  · rw [connected_iff]
    refine ⟨fun x y ↦ ?_, ⟨⟨v₀, hv₀⟩⟩⟩
    by_cases hxy : x = y
    · exact hxy ▸ Reachable.refl x
    · exact Adj.reachable (hH x.property y.property (Subtype.coe_ne_coe.mpr hxy))
  · rintro ⟨S, hS, _⟩
    obtain ⟨x, y, hmin⟩ := SimpleGraph.isMinimalSeparator_iff.mp hS
    exact hmin.1.not_adj (hH x.property y.property (Subtype.coe_ne_coe.mpr hmin.1.ne))

/-- A subset `H ⊆ V` is an **atom** of `G` if `G_H` is an inclusion-maximal connected induced
subgraph of `G` containing no clique minimal separator. -/
def IsAtom (G : SimpleGraph V) (H : Set V) : Prop :=
  IsPrimeSubgraph G H ∧ ∀ H' : Set V, IsPrimeSubgraph G H' → H ⊆ H' → H' = H

lemma isAtom_def (G : SimpleGraph V) (H : Set V) :
    IsAtom G H =
      (IsPrimeSubgraph G H ∧ ∀ H' : Set V, IsPrimeSubgraph G H' → H ⊆ H' → H' = H) := by rfl

@[grind =]
theorem isAtom_iff {H : Set V} :
    IsAtom G H ↔
      IsPrimeSubgraph G H ∧ ∀ H' : Set V, IsPrimeSubgraph G H' → H ⊆ H' → H' = H := Iff.rfl

theorem IsAtom.isPrimeSubgraph {H : Set V} (h : IsAtom G H) : IsPrimeSubgraph G H := h.1

theorem IsAtom.connected {H : Set V} (h : IsAtom G H) : (G.induce H).Connected := h.1.1

theorem IsAtom.not_hasCliqueMinimalSeparatorIn {H : Set V} (h : IsAtom G H) :
    ¬ HasCliqueMinimalSeparatorIn G H := h.1.2

theorem IsAtom.nonempty {H : Set V} (h : IsAtom G H) : H.Nonempty := h.1.nonempty

theorem IsAtom.eq_of_isPrimeSubgraph_of_subset {H H' : Set V}
    (h : IsAtom G H) (hH' : IsPrimeSubgraph G H') (hsub : H ⊆ H') : H' = H :=
  h.2 H' hH' hsub

/-- On a finite graph, every prime induced subgraph `H` is contained in an atom `M ⊇ H` of `G`. -/
theorem IsPrimeSubgraph.exists_subset_isAtom [Finite V] {H : Set V}
    (hH : IsPrimeSubgraph G H) :
    ∃ M : Set V, H ⊆ M ∧ IsAtom G M := by
  have aux : ∀ (k : ℕ) {X : Set V}, Xᶜ.ncard ≤ k → IsPrimeSubgraph G X →
      ∃ M : Set V, X ⊆ M ∧ IsAtom G M := by
    intro k
    induction k with
    | zero =>
      intro X hk hX
      refine ⟨X, Set.Subset.rfl, hX, fun H' _ hXH' ↦ ?_⟩
      have hcompl : Xᶜ = ∅ := (Set.ncard_eq_zero (Set.toFinite Xᶜ)).mp (Nat.le_zero.mp hk)
      have hXuniv : X = Set.univ := by rw [← compl_compl X, hcompl, Set.compl_empty]
      exact Set.Subset.antisymm (hXuniv ▸ Set.subset_univ H') hXH'
    | succ k ih =>
      intro X hk hX
      by_cases hatom : IsAtom G X
      · exact ⟨X, Set.Subset.rfl, hatom⟩
      · simp only [isAtom_iff, hX, true_and, not_forall] at hatom
        obtain ⟨X', hX', hXX', hne⟩ := hatom
        obtain ⟨x, hxX', hxX⟩ := Set.exists_of_ssubset
          (Set.ssubset_iff_subset_ne.mpr ⟨hXX', Ne.symm hne⟩)
        have hssub : X'ᶜ ⊂ Xᶜ :=
          ⟨Set.compl_subset_compl.mpr hXX', fun hsub ↦ hsub hxX hxX'⟩
        have hlt : X'ᶜ.ncard < Xᶜ.ncard := Set.ncard_lt_ncard hssub (Set.toFinite _)
        obtain ⟨M, hX'M, hM⟩ := ih (by omega) hX'
        exact ⟨M, hXX'.trans hX'M, hM⟩
  exact aux Hᶜ.ncard le_rfl hH

private def inducePreimageIso (G : SimpleGraph V) {U X : Set V} (hXU : X ⊆ U) :
    (G.induce U).induce (Subtype.val ⁻¹' X) ≃g G.induce X where
  toEquiv :=
    { toFun := fun z ↦ ⟨z.val.val, z.property⟩
      invFun := fun z ↦ ⟨⟨z.val, hXU z.property⟩, z.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  map_rel_iff' := Iff.rfl

/-- Intrinsicness of `HasCliqueMinimalSeparatorIn`: for `X ⊆ U`, `Subtype.val ⁻¹' X` has a clique
minimal separator in `G.induce U` if and only if `X` has a clique minimal separator in `G`. -/
theorem hasCliqueMinimalSeparatorIn_induce_preimage_iff {U X : Set V} (hXU : X ⊆ U) :
    HasCliqueMinimalSeparatorIn (G.induce U) (Subtype.val ⁻¹' X) ↔
      HasCliqueMinimalSeparatorIn G X := by
  let e := inducePreimageIso G hXU
  simp only [hasCliqueMinimalSeparatorIn_iff]
  refine ⟨fun ⟨S, hS⟩ ↦ ⟨e '' S, (e.isCliqueMinimalSeparator_iff).mpr hS⟩,
    fun ⟨S, hS⟩ ↦ ⟨e.symm '' S, (e.symm.isCliqueMinimalSeparator_iff).mpr hS⟩⟩

/-- Intrinsicness of prime subgraphs: for `X ⊆ U`, `Subtype.val ⁻¹' X` is a prime induced subgraph
of `G.induce U` if and only if `X` is a prime induced subgraph of `G`. -/
theorem isPrimeSubgraph_induce_preimage_iff {U X : Set V} (hXU : X ⊆ U) :
    IsPrimeSubgraph (G.induce U) (Subtype.val ⁻¹' X) ↔ IsPrimeSubgraph G X := by
  let e := inducePreimageIso G hXU
  rw [isPrimeSubgraph_iff, isPrimeSubgraph_iff, e.connected_iff,
    hasCliqueMinimalSeparatorIn_induce_preimage_iff hXU]

/-- Hereditary persistence of atoms: if `H ⊆ U` and `H` is an atom of `G`, then `Subtype.val ⁻¹' H`
is an atom of `G.induce U`. -/
theorem IsAtom.induce_preimage {U H : Set V} (hH : IsAtom G H) (hHU : H ⊆ U) :
    IsAtom (G.induce U) (Subtype.val ⁻¹' H) := by
  refine ⟨(isPrimeSubgraph_induce_preimage_iff hHU).mpr hH.1, fun H' hH' hsub ↦ ?_⟩
  have himg_sub : Subtype.val '' H' ⊆ U := by rintro _ ⟨z, _, rfl⟩; exact z.property
  have hpre : Subtype.val ⁻¹' (Subtype.val '' H') = H' :=
    Set.preimage_image_eq H' Subtype.val_injective
  have hPrimeImg : IsPrimeSubgraph G (Subtype.val '' H') :=
    (isPrimeSubgraph_induce_preimage_iff himg_sub).mp (hpre.symm ▸ hH')
  have hH_sub_img : H ⊆ Subtype.val '' H' := fun x hx ↦ ⟨⟨x, hHU hx⟩, hsub hx, rfl⟩
  have hEq : Subtype.val '' H' = H := hH.2 (Subtype.val '' H') hPrimeImg hH_sub_img
  rw [← hpre, hEq]

/-- Characterization of atoms in an induced subgraph `G.induce U`. -/
theorem isAtom_induce_preimage_iff {U B : Set V} (hBU : B ⊆ U) :
    IsAtom (G.induce U) (Subtype.val ⁻¹' B) ↔
      IsPrimeSubgraph G B ∧ ∀ B' ⊆ U, IsPrimeSubgraph G B' → B ⊆ B' → B' = B := by
  refine ⟨fun ⟨h1, h2⟩ ↦
      ⟨(isPrimeSubgraph_induce_preimage_iff hBU).mp h1, fun B' hB'U hB' hBB' ↦ ?_⟩,
    fun ⟨h1, h2⟩ ↦ ⟨(isPrimeSubgraph_induce_preimage_iff hBU).mpr h1, fun C hC hBC ↦ ?_⟩⟩
  · have hEq := h2 (Subtype.val ⁻¹' B') ((isPrimeSubgraph_induce_preimage_iff hB'U).mpr hB')
      (fun x hx ↦ hBB' hx)
    have h1' : Subtype.val '' (Subtype.val ⁻¹' B' : Set U) = B' :=
      Set.image_preimage_eq_iff.mpr (hB'U.trans (by simp))
    have h2' : Subtype.val '' (Subtype.val ⁻¹' B : Set U) = B :=
      Set.image_preimage_eq_iff.mpr (hBU.trans (by simp))
    rw [← h1', hEq, h2']
  · have hCU : Subtype.val '' C ⊆ U := by rintro _ ⟨z, -, rfl⟩; exact z.property
    have hpre : Subtype.val ⁻¹' (Subtype.val '' C) = C :=
      Set.preimage_image_eq C Subtype.val_injective
    have hEq := h2 (Subtype.val '' C) hCU
      ((isPrimeSubgraph_induce_preimage_iff hCU).mp (hpre.symm ▸ hC))
      (fun x hx ↦ ⟨⟨x, hBU hx⟩, hBC hx, rfl⟩)
    rw [← hpre, hEq]

end CliqueSeparatorsAndAtoms

end SimpleGraph
