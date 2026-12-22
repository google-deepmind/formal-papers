/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SimpleGraph.CoTreeBridge
public import PaperLib.Combinatorics.SimpleGraph.CyclicConnectivity
public import PaperLib.Combinatorics.SimpleGraph.GraphTransport
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

/-!
# Vertex Cutsets, Dominating-Set Reductions, and Twin-Clique Saturation

Reusable graph-theory infrastructure for vertex cutsets (`¬ (G.induce Sᶜ).Preconnected`),
inclusion-minimal and cardinality-minimum vertex cutsets, dominating-set reductions for vertex and
cyclic cutsets, and true-twin clique saturation on canonical `SimpleGraph` carriers, building
directly on `PaperLib.Combinatorics.SimpleGraph.CyclicConnectivity`,
`PaperLib.Combinatorics.SimpleGraph.Fragment`,
`PaperLib.Combinatorics.SimpleGraph.GraphTransport`,
and `TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity`.

## Main declarations

- **Vertex cutsets, minimal cutsets, and minimum cutsets**:
  `SimpleGraph.IsVertexCutset`, `SimpleGraph.isVertexCutset_def`,
  `SimpleGraph.isVertexCutset_iff`, `SimpleGraph.IsVertexCutset.isVertexCut`,
  `SimpleGraph.isVertexCutset_iff_exists_not_reachable`, `SimpleGraph.not_isVertexCutset_top`,
  `SimpleGraph.exists_isVertexCutset_iff_ne_top`, `SimpleGraph.Iso.isVertexCutset_iff`,
  `SimpleGraph.mem_of_isVertexCutset_of_forall_adj`,
  `SimpleGraph.vertexConnectivity_le_encard_of_isVertexCutset`,
  `SimpleGraph.vertexConnectivity_eq_iInf_isVertexCutset`,
  `SimpleGraph.exists_isVertexCutset_encard_eq_vertexConnectivity`,
  `SimpleGraph.IsMinimalVertexCutset`, `SimpleGraph.isMinimalVertexCutset_def`,
  `SimpleGraph.isMinimalVertexCutset_iff`, `SimpleGraph.IsMinimalVertexCutset.isVertexCutset`,
  `SimpleGraph.Iso.isMinimalVertexCutset_iff`,
  `SimpleGraph.IsMinimumVertexCutset`, `SimpleGraph.isMinimumVertexCutset_def`,
  `SimpleGraph.isMinimumVertexCutset_iff`, `SimpleGraph.IsMinimumVertexCutset.isVertexCutset`,
  `SimpleGraph.IsMinimumVertexCutset.isMinimalVertexCutset`,
  `SimpleGraph.IsMinimumVertexCutset.encard_eq_vertexConnectivity`,
  `SimpleGraph.isMinimumVertexCutset_iff_encard_eq_vertexConnectivity`,
  `SimpleGraph.exists_isMinimumVertexCutset`, `SimpleGraph.Iso.isMinimumVertexCutset_iff`.
- **Cyclic cutset bridges and comparison criteria**:
  `SimpleGraph.IsCyclicVertexCutset.isVertexCutset`, `SimpleGraph.not_isCyclicVertexCutset_top`,
  `SimpleGraph.mem_of_isCyclicVertexCutset_of_forall_adj`,
  `SimpleGraph.vertexConnectivity_ne_cyclicVertexConnectivity_of_not_isCyclicallySeparable`,
  `SimpleGraph.vertexConnectivity_eq_cyclicVertexConnectivity_iff`.
- **Cycles in cliques, small acyclic components, and structural criteria**:
  `SimpleGraph.exists_isCycle_of_isClique_three_le`,
  `SimpleGraph.exists_isCycle_induce_of_isClique_three_le`,
  `SimpleGraph.not_exists_isCycle_of_encard_le_two`,
  `SimpleGraph.isCyclicVertexCutset_of_two_cliques`,
  `SimpleGraph.isCyclicVertexCutset_compl_union_of_isClique`,
  `SimpleGraph.not_isCyclicVertexCutset_of_at_most_one_cyclic_set`.
- **Dominating-set deletion reduction**:
  `SimpleGraph.isVertexCutset_iff_subset_and_induce_compl`,
  `SimpleGraph.isCyclicVertexCutset_iff_subset_and_induce_compl`,
  `SimpleGraph.cyclicVertexConnectivity_eq_encard_add_induce_compl_dominating`.
- **Twin-clique saturation**:
  `SimpleGraph.neighborSet_eq_externalNeighborSet_union_sdiff_of_twin_clique`,
  `SimpleGraph.disjoint_externalNeighborSet_sdiff_singleton`,
  `SimpleGraph.subset_or_disjoint_of_isMinimalVertexCutset_of_twin_clique`,
  `SimpleGraph.subset_or_disjoint_of_isMinimumCyclicVertexCutset_of_twin_clique`.
- **Concrete non-vacuity and sharpness witnesses**:
  `SimpleGraph.doubleK4Graph`, `SimpleGraph.doubleK4Graph_def`, `SimpleGraph.doubleK4Graph_adj`,
  `SimpleGraph.instDecidableRelDoubleK4GraphAdj`,
  `SimpleGraph.isCyclicVertexCutset_doubleK4Graph_zero`,
  `SimpleGraph.isCyclicallySeparable_doubleK4Graph`,
  `SimpleGraph.vertexConnectivity_doubleK4Graph`,
  `SimpleGraph.cyclicVertexConnectivity_doubleK4Graph`,
  `SimpleGraph.vertexConnectivity_eq_cyclicVertexConnectivity_doubleK4Graph`,
  `SimpleGraph.vertexConnectivity_pawGraph`,
  `SimpleGraph.not_isCyclicallySeparable_pawGraph`,
  `SimpleGraph.vertexConnectivity_ne_cyclicVertexConnectivity_pawGraph`.

## References

* Ramesh Prasad Panda, *On finite groups whose power graphs satisfy certain connectivity
  conditions*, arXiv:2504.00571 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### Private Transport Helpers -/

section Helpers

variable {V W : Type*}

private def vcIsoInduceCompl {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (S : Set V) :
    G.induce Sᶜ ≃g H.induce (e '' S)ᶜ where
  toFun x := ⟨e x.val, fun ⟨_, hzS, hze⟩ ↦ x.property (e.injective hze ▸ hzS)⟩
  invFun y := ⟨e.symm y.val, fun h ↦ y.property ⟨e.symm y.val, h, e.apply_symm_apply y.val⟩⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv y := Subtype.ext (e.apply_symm_apply y.val)
  map_rel_iff' := fun {_ _} ↦ e.map_rel_iff'

private lemma iso_preconnected_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.Preconnected ↔ H.Preconnected := by
  refine ⟨fun h u v ↦ ?_, fun h u v ↦ ?_⟩
  · obtain ⟨p⟩ := h (e.symm u) (e.symm v)
    exact ⟨(p.map e.toHom).copy (e.apply_symm_apply u) (e.apply_symm_apply v)⟩
  · obtain ⟨p⟩ := h (e u) (e v)
    exact ⟨(p.map e.symm.toHom).copy (e.symm_apply_apply u) (e.symm_apply_apply v)⟩

private lemma iso_reachable_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {u v : V} :
    H.Reachable (e u) (e v) ↔ G.Reachable u v := by
  refine ⟨fun ⟨p⟩ ↦ ⟨(p.map e.symm.toHom).copy (e.symm_apply_apply u) (e.symm_apply_apply v)⟩,
    fun ⟨p⟩ ↦ ⟨p.map e.toHom⟩⟩

private lemma iso_exists_isCycle_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (u : V) :
    (∃ c : H.Walk (e u) (e u), c.IsCycle) ↔ ∃ c : G.Walk u u, c.IsCycle := by
  refine ⟨fun ⟨c, hc⟩ ↦ ?_, fun ⟨c, hc⟩ ↦ ⟨c.map e.toHom, hc.map e.injective⟩⟩
  refine ⟨(c.map e.symm.toHom).copy (e.symm_apply_apply u) (e.symm_apply_apply u), ?_⟩
  exact (Walk.isCycle_copy _ _).mpr (hc.map e.symm.injective)

private lemma iso_exists_two_cyclic_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    (∃ (u v : W) (c₁ : H.Walk u u) (c₂ : H.Walk v v),
      c₁.IsCycle ∧ c₂.IsCycle ∧ ¬ H.Reachable u v) ↔
    (∃ (u v : V) (c₁ : G.Walk u u) (c₂ : G.Walk v v),
      c₁.IsCycle ∧ c₂.IsCycle ∧ ¬ G.Reachable u v) := by
  constructor
  · rintro ⟨u, v, c₁, c₂, hc₁, hc₂, hnr⟩
    have hu : e (e.symm u) = u := e.apply_symm_apply u
    have hv : e (e.symm v) = v := e.apply_symm_apply v
    obtain ⟨c₁', hc₁'⟩ := (iso_exists_isCycle_iff e (e.symm u)).mp (hu.symm ▸ ⟨c₁, hc₁⟩)
    obtain ⟨c₂', hc₂'⟩ := (iso_exists_isCycle_iff e (e.symm v)).mp (hv.symm ▸ ⟨c₂, hc₂⟩)
    exact ⟨e.symm u, e.symm v, c₁', c₂', hc₁', hc₂',
      fun h ↦ hnr (hu ▸ hv ▸ (iso_reachable_iff e).mpr h)⟩
  · rintro ⟨u, v, c₁, c₂, hc₁, hc₂, hnr⟩
    obtain ⟨c₁', hc₁'⟩ := (iso_exists_isCycle_iff e u).mpr ⟨c₁, hc₁⟩
    obtain ⟨c₂', hc₂'⟩ := (iso_exists_isCycle_iff e v).mpr ⟨c₂, hc₂⟩
    exact ⟨e u, e v, c₁', c₂', hc₁', hc₂', fun h ↦ hnr ((iso_reachable_iff e).mp h)⟩

private lemma exists_mem_eq_iInf_encard {α : Type*} {P : Set α → Prop} (h : ∃ S : Set α, P S) :
    ∃ S : Set α, P S ∧ S.encard = ⨅ (T : Set α) (_ : P T), T.encard := by
  let A : Set ℕ∞ := {c | ∃ S : Set α, P S ∧ S.encard = c}
  obtain ⟨S₀, hS₀⟩ := h
  have hA : A.Nonempty := ⟨S₀.encard, S₀, hS₀, rfl⟩
  obtain ⟨S, hPS, hSc⟩ : sInf A ∈ A := csInf_mem hA
  refine ⟨S, hPS, le_antisymm (le_iInf₂ fun T hPT ↦ ?_) (iInf₂_le S hPS)⟩
  rw [hSc]
  exact sInf_le ⟨T, hPT, rfl⟩

private lemma isVertexCutset_compl_pair {G : SimpleGraph V} {u v : V} (huv : u ≠ v)
    (hnotadj : ¬ G.Adj u v) : ¬ (G.induce ({u, v}ᶜ : Set V)ᶜ).Preconnected := by
  intro hpre
  obtain ⟨p⟩ := hpre ⟨u, by simp⟩ ⟨v, by simp⟩
  cases p with
  | nil => exact huv rfl
  | @cons _ w _ hstep _ =>
    have hadj : G.Adj u w.val := hstep
    have hw : w.val = u ∨ w.val = v := by simpa using w.property
    rcases hw with hwu | hwv
    · rw [hwu] at hadj; exact G.loopless.irrefl u hadj
    · rw [hwv] at hadj; exact hnotadj hadj

end Helpers

/-! ### 1. Vertex Cutsets, Minimal Cutsets, and Minimum Cutsets -/

section VertexCutsets

variable {V W : Type*}

/-- A vertex subset `S ⊆ V` is a **vertex cutset** (or separating set) of `G` if deleting `S`
leaves a graph `G.induce Sᶜ` that is not preconnected. Unlike `SimpleGraph.IsVertexCut`, this
predicate excludes sets whose complement has at most one vertex, so complete graphs have no
vertex cutsets. -/
@[expose] def IsVertexCutset (G : SimpleGraph V) (S : Set V) : Prop :=
  ¬ (G.induce Sᶜ).Preconnected

/-- Definitional expansion of `SimpleGraph.IsVertexCutset`. -/
lemma isVertexCutset_def (G : SimpleGraph V) (S : Set V) :
    G.IsVertexCutset S = ¬ (G.induce Sᶜ).Preconnected := rfl

-- `@[simp]` omitted so `not_isVertexCutset_top` remains in `simpNF`.
/-- Logical characterization of `SimpleGraph.IsVertexCutset`. -/
@[grind =]
theorem isVertexCutset_iff (G : SimpleGraph V) (S : Set V) :
    G.IsVertexCutset S ↔ ¬ (G.induce Sᶜ).Preconnected := Iff.rfl

/-- Every vertex cutset is a vertex cut in the sense of `SimpleGraph.IsVertexCut`. -/
theorem IsVertexCutset.isVertexCut {G : SimpleGraph V} {S : Set V}
    (hS : G.IsVertexCutset S) : G.IsVertexCut S :=
  (G.isVertexCut_iff_not_preconnected_or_subsingleton S).2 (Or.inl hS)

/-- A set `S` is a vertex cutset of `G` if and only if some two vertices of `Sᶜ` are not mutually
reachable in `G.induce Sᶜ`. -/
theorem isVertexCutset_iff_exists_not_reachable (G : SimpleGraph V) (S : Set V) :
    G.IsVertexCutset S ↔ ∃ u v : (Sᶜ : Set V), ¬ (G.induce Sᶜ).Reachable u v := by
  simp only [isVertexCutset_iff, Preconnected, not_forall]

/-- The complete graph has no vertex cutset. -/
@[simp]
theorem not_isVertexCutset_top (S : Set V) : ¬ (⊤ : SimpleGraph V).IsVertexCutset S := by
  rw [isVertexCutset_iff, not_not]
  intro u v
  rcases eq_or_ne u v with rfl | hne
  · exact .rfl
  · exact Adj.reachable (G := (⊤ : SimpleGraph V).induce Sᶜ) (Subtype.coe_ne_coe.mpr hne)

/-- A simple graph admits a vertex cutset if and only if it is not complete. -/
theorem exists_isVertexCutset_iff_ne_top (G : SimpleGraph V) :
    (∃ S : Set V, G.IsVertexCutset S) ↔ G ≠ ⊤ := by
  constructor
  · rintro ⟨S, hS⟩ rfl
    exact not_isVertexCutset_top S hS
  · intro hG
    have hne : ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v := by
      by_contra! hall
      apply hG
      ext u v
      simp only [top_adj]
      exact ⟨G.ne_of_adj, hall u v⟩
    obtain ⟨u, v, huv, hnotadj⟩ := hne
    exact ⟨({u, v} : Set V)ᶜ, isVertexCutset_compl_pair huv hnotadj⟩

/-- Vertex cutsets are preserved and reflected under graph isomorphism. -/
theorem Iso.isVertexCutset_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (S : Set V) :
    H.IsVertexCutset (e '' S) ↔ G.IsVertexCutset S := by
  simp only [SimpleGraph.isVertexCutset_iff, not_iff_not]
  exact (iso_preconnected_iff (vcIsoInduceCompl e S)).symm

/-- Every universal (dominating) vertex of `G` belongs to every vertex cutset of `G`. -/
theorem mem_of_isVertexCutset_of_forall_adj {G : SimpleGraph V} {S : Set V} {u : V}
    (hadj : ∀ v, v ≠ u → G.Adj u v) (hS : G.IsVertexCutset S) : u ∈ S := by
  by_contra huS
  apply hS
  intro x y
  have hx : (G.induce Sᶜ).Reachable x ⟨u, huS⟩ := by
    rcases eq_or_ne x.val u with hxu | hxu
    · exact (Subtype.ext hxu : x = ⟨u, huS⟩) ▸ .rfl
    · exact (Adj.reachable (G := G.induce Sᶜ) (u := ⟨u, huS⟩) (v := x) (hadj x.val hxu)).symm
  have hy : (G.induce Sᶜ).Reachable ⟨u, huS⟩ y := by
    rcases eq_or_ne y.val u with hyu | hyu
    · exact (Subtype.ext hyu : y = ⟨u, huS⟩) ▸ .rfl
    · exact Adj.reachable (G := G.induce Sᶜ) (u := ⟨u, huS⟩) (v := y) (hadj y.val hyu)
  exact hx.trans hy

/-- The vertex connectivity of `G` is at most the cardinality of every vertex cutset of `G`. -/
theorem vertexConnectivity_le_encard_of_isVertexCutset {G : SimpleGraph V} {S : Set V}
    (hS : G.IsVertexCutset S) : G.vertexConnectivity ≤ S.encard :=
  hS.isVertexCut.vertexConnectivity_le

/-- For any non-complete graph `G`, vertex connectivity equals the infimum of cardinalities of
vertex cutsets of `G`. -/
theorem vertexConnectivity_eq_iInf_isVertexCutset {G : SimpleGraph V} (hG : G ≠ ⊤) :
    G.vertexConnectivity = ⨅ (S : Set V) (_ : G.IsVertexCutset S), S.encard := by
  refine le_antisymm (le_iInf₂ fun _ hS ↦ vertexConnectivity_le_encard_of_isVertexCutset hS) ?_
  have hne : ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v := by
    by_contra! hall
    apply hG
    ext u v
    simp only [top_adj]
    exact ⟨G.ne_of_adj, hall u v⟩
  obtain ⟨u, v, huv, hnotadj⟩ := hne
  have : Nonempty V := ⟨u⟩
  have hS₀ : G.IsVertexCutset ({u, v}ᶜ : Set V) := isVertexCutset_compl_pair huv hnotadj
  set m : ℕ∞ := ⨅ (S : Set V) (_ : G.IsVertexCutset S), S.encard
  have hcardS₀ : ({u, v}ᶜ : Set V).encard + 1 ≤ ENat.card V := by
    have hunion : ({u, v}ᶜ : Set V).encard + ({u, v} : Set V).encard = ENat.card V := by
      rw [← Set.encard_union_eq disjoint_compl_left, Set.compl_union_self, Set.encard_univ]
    have hpair : (1 : ℕ∞) ≤ ({u, v} : Set V).encard := by
      rw [Set.encard_pair huv]; norm_num
    exact (add_le_add le_rfl hpair).trans_eq hunion
  have hnat : ∀ k : ℕ, (k : ℕ∞) ≤ m → (k : ℕ∞) ≤ G.vertexConnectivity := by
    intro k hk
    rw [← isVertexConnected_iff_le_vertexConnectivity, isVertexConnected_iff]
    refine ⟨?_, fun s hs ↦ ?_⟩
    · exact (add_le_add (hk.trans (iInf₂_le ({u, v}ᶜ : Set V) hS₀)) le_rfl).trans hcardS₀
    · by_contra hcut
      exact (hs.trans_le hk).not_ge (iInf₂_le s hcut)
  rcases eq_or_ne m ⊤ with hm | hm
  · rw [hm]
    refine le_of_eq (Eq.symm ?_)
    by_contra htop
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp htop
    have hle : ((n + 1 : ℕ) : ℕ∞) ≤ G.vertexConnectivity := hnat (n + 1) (hm ▸ le_top)
    rw [← hn] at hle
    exact (ENat.natCast_lt_natCast.mpr n.lt_succ_self).not_ge hle
  · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hm
    rw [← hn]
    exact hnat n hn.le

/-- Every non-complete simple graph admits a vertex cutset whose cardinality equals its vertex
connectivity. -/
theorem exists_isVertexCutset_encard_eq_vertexConnectivity {G : SimpleGraph V} (hG : G ≠ ⊤) :
    ∃ S : Set V, G.IsVertexCutset S ∧ S.encard = G.vertexConnectivity := by
  rw [vertexConnectivity_eq_iInf_isVertexCutset hG]
  exact exists_mem_eq_iInf_encard ((exists_isVertexCutset_iff_ne_top G).mpr hG)

/-- A vertex subset `S ⊆ V` is an **inclusion-minimal vertex cutset** of `G` if `S` is a minimal
element (under set inclusion) among vertex cutsets of `G`. -/
@[expose] def IsMinimalVertexCutset (G : SimpleGraph V) (S : Set V) : Prop :=
  Minimal G.IsVertexCutset S

/-- Definitional expansion of `SimpleGraph.IsMinimalVertexCutset`. -/
lemma isMinimalVertexCutset_def (G : SimpleGraph V) (S : Set V) :
    G.IsMinimalVertexCutset S = Minimal G.IsVertexCutset S := rfl

/-- Logical characterization of `SimpleGraph.IsMinimalVertexCutset`. -/
@[simp, grind =]
theorem isMinimalVertexCutset_iff (G : SimpleGraph V) (S : Set V) :
    G.IsMinimalVertexCutset S ↔
      G.IsVertexCutset S ∧ ∀ T : Set V, T ⊆ S → G.IsVertexCutset T → T = S := by
  simp only [isMinimalVertexCutset_def, Minimal]
  exact and_congr_right fun _ ↦
    ⟨fun h T hTS hT ↦ Set.Subset.antisymm hTS (h hT hTS), fun h T hT hTS ↦ (h T hTS hT).symm.subset⟩

/-- Every inclusion-minimal vertex cutset is a vertex cutset. -/
theorem IsMinimalVertexCutset.isVertexCutset {G : SimpleGraph V} {S : Set V}
    (hS : G.IsMinimalVertexCutset S) : G.IsVertexCutset S := hS.1

/-- Inclusion-minimal vertex cutsets are preserved and reflected under graph isomorphism. -/
theorem Iso.isMinimalVertexCutset_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (S : Set V) : H.IsMinimalVertexCutset (e '' S) ↔ G.IsMinimalVertexCutset S := by
  simp only [SimpleGraph.isMinimalVertexCutset_iff, e.isVertexCutset_iff]
  refine and_congr_right fun _ ↦ ⟨fun h T hTS hT ↦ ?_, fun h T hTS hT ↦ ?_⟩
  · exact Set.image_injective.mpr e.injective <|
      h (e '' T) (Set.image_mono hTS) ((e.isVertexCutset_iff T).mpr hT)
  · have hpre : e ⁻¹' T ⊆ S := fun x hx ↦ by
      obtain ⟨y, hyS, hyx⟩ := hTS hx
      exact e.injective hyx ▸ hyS
    have himg : e '' (e ⁻¹' T) = T := Set.image_preimage_eq T e.surjective
    have heq : e ⁻¹' T = S := h (e ⁻¹' T) hpre ((e.isVertexCutset_iff _).mp (himg.symm ▸ hT))
    rw [← himg, heq]

/-- A vertex subset `S ⊆ V` is a **minimum vertex cutset** of `G` if `S` is a vertex cutset of `G`
of minimum cardinality among all vertex cutsets of `G`. -/
@[expose] def IsMinimumVertexCutset (G : SimpleGraph V) (S : Set V) : Prop :=
  G.IsVertexCutset S ∧ ∀ T : Set V, G.IsVertexCutset T → S.encard ≤ T.encard

/-- Definitional expansion of `SimpleGraph.IsMinimumVertexCutset`. -/
lemma isMinimumVertexCutset_def (G : SimpleGraph V) (S : Set V) :
    G.IsMinimumVertexCutset S =
      (G.IsVertexCutset S ∧ ∀ T : Set V, G.IsVertexCutset T → S.encard ≤ T.encard) := rfl

/-- Logical characterization of `SimpleGraph.IsMinimumVertexCutset`. -/
@[simp, grind =]
theorem isMinimumVertexCutset_iff (G : SimpleGraph V) (S : Set V) :
    G.IsMinimumVertexCutset S ↔
      G.IsVertexCutset S ∧ ∀ T : Set V, G.IsVertexCutset T → S.encard ≤ T.encard := Iff.rfl

/-- Every minimum vertex cutset is a vertex cutset. -/
theorem IsMinimumVertexCutset.isVertexCutset {G : SimpleGraph V} {S : Set V}
    (hS : G.IsMinimumVertexCutset S) : G.IsVertexCutset S := hS.1

/-- In a finite graph, every minimum vertex cutset is inclusion-minimal. -/
theorem IsMinimumVertexCutset.isMinimalVertexCutset [Finite V] {G : SimpleGraph V} {S : Set V}
    (hS : G.IsMinimumVertexCutset S) : G.IsMinimalVertexCutset S := by
  refine (isMinimalVertexCutset_iff G S).mpr ⟨hS.1, fun T hTS hT ↦ ?_⟩
  by_contra hne
  have hlt : T.encard < S.encard :=
    (Set.toFinite T).encard_lt_encard (hTS.ssubset_of_ne hne)
  exact hlt.not_ge (hS.2 T hT)

/-- Every minimum vertex cutset has cardinality equal to the vertex connectivity of `G`. -/
theorem IsMinimumVertexCutset.encard_eq_vertexConnectivity {G : SimpleGraph V} {S : Set V}
    (hS : G.IsMinimumVertexCutset S) : S.encard = G.vertexConnectivity := by
  have hG : G ≠ ⊤ := (exists_isVertexCutset_iff_ne_top G).mp ⟨S, hS.1⟩
  rw [vertexConnectivity_eq_iInf_isVertexCutset hG]
  exact le_antisymm (le_iInf₂ hS.2) (iInf₂_le S hS.1)

/-- A vertex subset `S` is a minimum vertex cutset of `G` if and only if `S` is a vertex cutset of
cardinality equal to `G.vertexConnectivity`. -/
theorem isMinimumVertexCutset_iff_encard_eq_vertexConnectivity (G : SimpleGraph V) (S : Set V) :
    G.IsMinimumVertexCutset S ↔ G.IsVertexCutset S ∧ S.encard = G.vertexConnectivity := by
  refine ⟨fun hS ↦ ⟨hS.1, hS.encard_eq_vertexConnectivity⟩, fun ⟨hS, hcard⟩ ↦ ⟨hS, fun T hT ↦ ?_⟩⟩
  exact hcard.symm ▸ vertexConnectivity_le_encard_of_isVertexCutset hT

/-- Every non-complete simple graph admits a minimum vertex cutset. -/
theorem exists_isMinimumVertexCutset {G : SimpleGraph V} (hG : G ≠ ⊤) :
    ∃ S : Set V, G.IsMinimumVertexCutset S := by
  obtain ⟨S, hS, hcard⟩ := exists_isVertexCutset_encard_eq_vertexConnectivity hG
  exact ⟨S, (isMinimumVertexCutset_iff_encard_eq_vertexConnectivity G S).mpr ⟨hS, hcard⟩⟩

/-- Minimum vertex cutsets are preserved and reflected under graph isomorphism. -/
theorem Iso.isMinimumVertexCutset_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (S : Set V) : H.IsMinimumVertexCutset (e '' S) ↔ G.IsMinimumVertexCutset S := by
  rw [isMinimumVertexCutset_iff_encard_eq_vertexConnectivity,
    isMinimumVertexCutset_iff_encard_eq_vertexConnectivity,
    e.isVertexCutset_iff, e.injective.encard_image S, e.vertexConnectivity_eq]

end VertexCutsets

/-! ### 2. Cyclic Cutset Bridges and Comparison Criteria -/

section CyclicBridge

variable {V : Type*}

/-- Every cyclic vertex cutset is a vertex cutset. -/
theorem IsCyclicVertexCutset.isVertexCutset {G : SimpleGraph V} {S : Set V}
    (hS : G.IsCyclicVertexCutset S) : G.IsVertexCutset S :=
  hS.not_preconnected_induce_compl

-- `@[simp]` omitted: `isCyclicVertexCutset_iff`, `induce_top`, and `preconnected_top` simplify LHS.
/-- The complete graph has no cyclic vertex cutset. -/
theorem not_isCyclicVertexCutset_top (S : Set V) :
    ¬ (⊤ : SimpleGraph V).IsCyclicVertexCutset S :=
  fun h ↦ not_isVertexCutset_top S h.isVertexCutset

/-- Every universal (dominating) vertex of `G` belongs to every cyclic vertex cutset of `G`. -/
theorem mem_of_isCyclicVertexCutset_of_forall_adj {G : SimpleGraph V} {S : Set V} {u : V}
    (hadj : ∀ v, v ≠ u → G.Adj u v) (hS : G.IsCyclicVertexCutset S) : u ∈ S :=
  mem_of_isVertexCutset_of_forall_adj hadj hS.isVertexCutset

/-- For a finite graph that is not cyclically separable, vertex connectivity and cyclic vertex
connectivity are unequal (since `G.vertexConnectivity < ⊤ = G.cyclicVertexConnectivity`). -/
theorem vertexConnectivity_ne_cyclicVertexConnectivity_of_not_isCyclicallySeparable [Finite V]
    {G : SimpleGraph V} (h : ¬ G.IsCyclicallySeparable) :
    G.vertexConnectivity ≠ G.cyclicVertexConnectivity := by
  rw [cyclicVertexConnectivity_eq_top_of_not_isCyclicallySeparable h]
  exact G.vertexConnectivity_ne_top

/-- For a finite graph `G`, vertex connectivity equals cyclic vertex connectivity if and only if
some minimum vertex cutset of `G` is also a cyclic vertex cutset. -/
theorem vertexConnectivity_eq_cyclicVertexConnectivity_iff [Finite V] (G : SimpleGraph V) :
    G.vertexConnectivity = G.cyclicVertexConnectivity ↔
      ∃ S : Set V, G.IsMinimumVertexCutset S ∧ G.IsCyclicVertexCutset S := by
  constructor
  · intro heq
    have hsep : G.IsCyclicallySeparable := by
      by_contra hnot
      exact vertexConnectivity_ne_cyclicVertexConnectivity_of_not_isCyclicallySeparable hnot heq
    obtain ⟨S, hS, hcard⟩ := exists_isCyclicVertexCutset_encard_eq hsep
    refine ⟨S, (isMinimumVertexCutset_iff_encard_eq_vertexConnectivity G S).mpr
      ⟨hS.isVertexCutset, hcard.trans heq.symm⟩, hS⟩
  · rintro ⟨S, hmin, hcyc⟩
    refine le_antisymm G.vertexConnectivity_le_cyclicVertexConnectivity ?_
    exact hcyc.cyclicVertexConnectivity_le.trans_eq hmin.encard_eq_vertexConnectivity

end CyclicBridge

/-! ### 3. Cycles in Cliques, Small Acyclic Components, and Structural Criteria -/

section StructuralCriteria

variable {V W : Type*}

private lemma triangle_isCycle {G : SimpleGraph V} {u v w : V}
    (huv : G.Adj u v) (hvw : G.Adj v w) (hwu : G.Adj w u) :
    (Walk.cons huv (Walk.cons hvw (Walk.cons hwu .nil))).IsCycle := by
  rw [Walk.cons_isCycle_iff]
  refine ⟨?_, ?_⟩
  · simp [Walk.cons_isPath_iff, hvw.ne, hwu.ne, huv.ne.symm]
  · simp [hvw.ne, hwu.ne.symm, huv.ne]

/-- Every vertex of a clique `A` of cardinality at least `3` lies on a $3$-cycle whose vertices
all belong to `A`. -/
theorem exists_isCycle_of_isClique_three_le {G : SimpleGraph V} {A : Set V}
    (hA : G.IsClique A) (hcard : 3 ≤ A.encard) {u : V} (hu : u ∈ A) :
    ∃ c : G.Walk u u, c.IsCycle ∧ c.length = 3 ∧ ∀ w ∈ c.support, w ∈ A := by
  have hdiff : (2 : ℕ∞) ≤ (A \ {u}).encard := by
    have hAeq : A = insert u (A \ {u}) := by
      rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem hu]
    have h3 : (2 : ℕ∞) + 1 ≤ (A \ {u}).encard + 1 := by
      rw [← Set.encard_insert_of_notMem (by simp : u ∉ A \ {u}), ← hAeq]
      exact (show (2 : ℕ∞) + 1 = 3 by norm_num).trans_le hcard
    exact (ENat.add_le_add_iff_right ENat.one_ne_top).mp h3
  have hlt : (1 : ℕ∞) < (A \ {u}).encard := lt_of_lt_of_le (by norm_num) hdiff
  obtain ⟨v, w, hv, hw, hvw_ne⟩ := Set.one_lt_encard_iff.mp hlt
  have huv : G.Adj u v := hA hu hv.1 (Ne.symm hv.2)
  have hvw : G.Adj v w := hA hv.1 hw.1 hvw_ne
  have hwu : G.Adj w u := hA hw.1 hu hw.2
  refine ⟨Walk.cons huv (Walk.cons hvw (Walk.cons hwu .nil)),
    triangle_isCycle huv hvw hwu, rfl, ?_⟩
  rintro x hx
  simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact hu
  · exact hv.1
  · exact hw.1
  · exact hu

/-- Every vertex of a clique `A ⊆ B` of cardinality at least `3` supports a cycle inside the
induced subgraph `G.induce B`. -/
theorem exists_isCycle_induce_of_isClique_three_le {G : SimpleGraph V} {A B : Set V}
    (hA : G.IsClique A) (hcard : 3 ≤ A.encard) (hAB : A ⊆ B) {u : B} (hu : u.val ∈ A) :
    ∃ c : (G.induce B).Walk u u, c.IsCycle := by
  let A' : Set B := Subtype.val ⁻¹' A
  have hA' : (G.induce B).IsClique A' := fun x hx y hy hne ↦ hA hx hy (Subtype.coe_ne_coe.mpr hne)
  have hcard' : 3 ≤ A'.encard := by
    have himg : Subtype.val '' A' = A := by
      ext x
      simp only [A', Set.mem_image, Set.mem_preimage, Subtype.exists, exists_and_right,
        exists_eq_right]
      exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨hAB hx, hx⟩⟩
    rwa [← Subtype.val_injective.encard_image A', himg]
  obtain ⟨c, hc, -, -⟩ := exists_isCycle_of_isClique_three_le hA' hcard' hu
  exact ⟨c, hc⟩

/-- A vertex whose connected component has at most `2` vertices cannot lie on any cycle. -/
theorem not_exists_isCycle_of_encard_le_two {H : SimpleGraph W} {v : W}
    (hcard : {w : W | H.Reachable v w}.encard ≤ 2) :
    ¬ ∃ c : H.Walk v v, c.IsCycle := by
  rintro ⟨c, hc⟩
  have hlen := hc.three_le_length
  cases c with
  | nil => simp at hlen
  | @cons _ y _ hvy rest =>
    cases rest with
    | nil => simp at hlen
    | @cons _ z _ hyz rest' =>
      have hvz : v ≠ z := by
        rintro rfl
        exact ((Walk.cons_isCycle_iff _ hvy).mp hc).2 (by simp [Sym2.eq_swap])
      have hsub : ({v, y, z} : Set W) ⊆ {w : W | H.Reachable v w} := by
        rintro x (rfl | rfl | rfl)
        · exact .rfl
        · exact hvy.reachable
        · exact hvy.reachable.trans hyz.reachable
      have h3 : (3 : ℕ∞) ≤ ({v, y, z} : Set W).encard := by
        have hv_notMem : v ∉ ({y, z} : Set W) := by simp [hvy.ne, hvz]
        rw [Set.encard_insert_of_notMem hv_notMem, Set.encard_pair hyz.ne]
        norm_num
      have hle : (3 : ℕ∞) ≤ 2 := h3.trans ((Set.encard_le_encard hsub).trans hcard)
      norm_num at hle

/-- If two cliques `A` and `B` of cardinality at least `3` are disjoint from `S` and contain
vertices unreachable from each other in `G.induce Sᶜ`, then `S` is a cyclic vertex cutset. -/
theorem isCyclicVertexCutset_of_two_cliques {G : SimpleGraph V} {S A B : Set V}
    (hA : G.IsClique A) (hB : G.IsClique B) (hAc : 3 ≤ A.encard) (hBc : 3 ≤ B.encard)
    (hAS : Disjoint A S) (hBS : Disjoint B S)
    {a b : (Sᶜ : Set V)} (ha : a.val ∈ A) (hb : b.val ∈ B)
    (hnr : ¬ (G.induce Sᶜ).Reachable a b) : G.IsCyclicVertexCutset S := by
  obtain ⟨c₁, hc₁⟩ := exists_isCycle_induce_of_isClique_three_le hA hAc hAS.subset_compl_right ha
  obtain ⟨c₂, hc₂⟩ := exists_isCycle_induce_of_isClique_three_le hB hBc hBS.subset_compl_right hb
  exact isCyclicVertexCutset_iff_exists_cycles.mpr ⟨a, b, c₁, c₂, hc₁, hc₂, hnr⟩

/-- If `A` and `B` are cliques of cardinality at least `3` with no edges between them, then
`(A ∪ B)ᶜ` is a cyclic vertex cutset of `G`. -/
theorem isCyclicVertexCutset_compl_union_of_isClique {G : SimpleGraph V} {A B : Set V}
    (hA : G.IsClique A) (hB : G.IsClique B) (hAc : 3 ≤ A.encard) (hBc : 3 ≤ B.encard)
    (hnoedge : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) : G.IsCyclicVertexCutset (A ∪ B)ᶜ := by
  have hdisj : Disjoint A B := by
    rw [Set.disjoint_left]
    intro x hxA hxB
    have hlt : (1 : ℕ∞) < A.encard := lt_of_lt_of_le (by norm_num) hAc
    obtain ⟨y, z, hyA, hzA, hyz⟩ := Set.one_lt_encard_iff.mp hlt
    rcases eq_or_ne y x with rfl | hyx
    · exact hnoedge z hzA y hxB (hA hzA hyA hyz.symm)
    · exact hnoedge y hyA x hxB (hA hyA hxA hyx)
  exact isCyclicVertexCutset_compl_union_of_cliques hA hB hAc hBc hdisj hnoedge

/-- If all vertices of `G.induce Sᶜ` supporting a cycle belong to a single pairwise-reachable set
`U`, then `S` is not a cyclic vertex cutset of `G`. -/
theorem not_isCyclicVertexCutset_of_at_most_one_cyclic_set {G : SimpleGraph V} {S : Set V}
    {U : Set (Sᶜ : Set V)}
    (hreach : ∀ x ∈ U, ∀ y ∈ U, (G.induce Sᶜ).Reachable x y)
    (hacyc : ∀ x ∉ U, ¬ ∃ c : (G.induce Sᶜ).Walk x x, c.IsCycle) :
    ¬ G.IsCyclicVertexCutset S := by
  intro hS
  obtain ⟨u, v, c₁, c₂, hc₁, hc₂, hnr⟩ := isCyclicVertexCutset_iff_exists_cycles.mp hS
  have huU : u ∈ U := by by_contra hu; exact hacyc u hu ⟨c₁, hc₁⟩
  have hvU : v ∈ U := by by_contra hv; exact hacyc v hv ⟨c₂, hc₂⟩
  exact hnr (hreach u huU v hvU)

end StructuralCriteria

/-! ### 4. Dominating-Set Deletion Reduction -/

section DominatingDeletion

variable {V : Type*}

private def induceComplIsoInduceComplPreimage {G : SimpleGraph V} {D S : Set V} (hDS : D ⊆ S) :
    G.induce Sᶜ ≃g (G.induce Dᶜ).induce ((Subtype.val : (Dᶜ : Set V) → V) ⁻¹' S)ᶜ where
  toFun x := ⟨⟨x.val, fun hD' ↦ x.property (hDS hD')⟩, x.property⟩
  invFun y := ⟨y.val.val, y.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := fun {_ _} ↦ Iff.rfl

/-- If every vertex in `D` is universal in `G`, then `S` is a vertex cutset of `G` if and only if
`D ⊆ S` and `S ∩ Dᶜ` (pulled back to `Dᶜ`) is a vertex cutset of `G.induce Dᶜ`. -/
theorem isVertexCutset_iff_subset_and_induce_compl {G : SimpleGraph V} {D S : Set V}
    (hD : ∀ d ∈ D, ∀ v, v ≠ d → G.Adj d v) :
    G.IsVertexCutset S ↔
      D ⊆ S ∧ (G.induce Dᶜ).IsVertexCutset ((Subtype.val : (Dᶜ : Set V) → V) ⁻¹' S) := by
  constructor
  · intro hS
    have hDS : D ⊆ S := fun d hd ↦ mem_of_isVertexCutset_of_forall_adj (hD d hd) hS
    refine ⟨hDS, ?_⟩
    rw [isVertexCutset_iff] at hS ⊢
    exact fun hpre ↦ hS ((iso_preconnected_iff (induceComplIsoInduceComplPreimage hDS)).mpr hpre)
  · rintro ⟨hDS, hS'⟩
    rw [isVertexCutset_iff] at hS' ⊢
    exact fun hpre ↦ hS' ((iso_preconnected_iff (induceComplIsoInduceComplPreimage hDS)).mp hpre)

/-- If every vertex in `D` is universal in `G`, then `S` is a cyclic vertex cutset of `G` if and
only if `D ⊆ S` and the pullback of `S` to `Dᶜ` is a cyclic vertex cutset of `G.induce Dᶜ`. -/
theorem isCyclicVertexCutset_iff_subset_and_induce_compl {G : SimpleGraph V} {D S : Set V}
    (hD : ∀ d ∈ D, ∀ v, v ≠ d → G.Adj d v) :
    G.IsCyclicVertexCutset S ↔
      D ⊆ S ∧ (G.induce Dᶜ).IsCyclicVertexCutset ((Subtype.val : (Dᶜ : Set V) → V) ⁻¹' S) := by
  constructor
  · intro hS
    have hDS : D ⊆ S := fun d hd ↦ mem_of_isCyclicVertexCutset_of_forall_adj (hD d hd) hS
    refine ⟨hDS, ?_⟩
    rw [isCyclicVertexCutset_iff_exists_cycles]
    exact (iso_exists_two_cyclic_iff (induceComplIsoInduceComplPreimage hDS)).mpr
      (isCyclicVertexCutset_iff_exists_cycles.mp hS)
  · rintro ⟨hDS, hS'⟩
    rw [isCyclicVertexCutset_iff_exists_cycles] at hS' ⊢
    exact (iso_exists_two_cyclic_iff (induceComplIsoInduceComplPreimage hDS)).mp hS'

/-- Deleting a set `D` of universal vertices reduces cyclic vertex connectivity by `D.encard`:
`G.cyclicVertexConnectivity = D.encard + (G.induce Dᶜ).cyclicVertexConnectivity`. -/
theorem cyclicVertexConnectivity_eq_encard_add_induce_compl_dominating {G : SimpleGraph V}
    {D : Set V} (hD : ∀ d ∈ D, ∀ v, v ≠ d → G.Adj d v) :
    G.cyclicVertexConnectivity = D.encard + (G.induce Dᶜ).cyclicVertexConnectivity := by
  refine le_antisymm ?_ (le_iInf₂ fun S hS ↦ ?_)
  · by_cases hsep : (G.induce Dᶜ).IsCyclicallySeparable
    · obtain ⟨T, hT, hTcard⟩ := exists_mem_eq_iInf_encard hsep
      have hTcard' : T.encard = (G.induce Dᶜ).cyclicVertexConnectivity :=
        hTcard.trans (cyclicVertexConnectivity_def _).symm
      let S : Set V := D ∪ Subtype.val '' T
      have hpre : (Subtype.val : (Dᶜ : Set V) → V) ⁻¹' S = T := by
        ext x
        simp only [S, Set.mem_preimage, Set.mem_union, Set.mem_image,
          Subtype.val_injective.eq_iff, exists_eq_right]
        exact ⟨fun h ↦ h.resolve_left x.property, Or.inr⟩
      have hS : G.IsCyclicVertexCutset S :=
        (isCyclicVertexCutset_iff_subset_and_induce_compl hD).mpr
          ⟨Set.subset_union_left, hpre.symm ▸ hT⟩
      have hdisj : Disjoint D (Subtype.val '' T) :=
        Set.disjoint_left.mpr fun _ hd ⟨x, _, hxd⟩ ↦ x.property (hxd ▸ hd)
      have hScard : S.encard = D.encard + T.encard := by
        rw [Set.encard_union_eq hdisj, Subtype.val_injective.encard_image T]
      rw [← hTcard', ← hScard]
      exact hS.cyclicVertexConnectivity_le
    · rw [cyclicVertexConnectivity_eq_top_of_not_isCyclicallySeparable hsep, add_top]
      exact le_top
  · obtain ⟨hDS, hT⟩ := (isCyclicVertexCutset_iff_subset_and_induce_compl hD).mp hS
    let T : Set (Dᶜ : Set V) := Subtype.val ⁻¹' S
    have hSeq : S = D ∪ Subtype.val '' T := by
      ext x
      simp only [T, Set.mem_union, Set.mem_image, Set.mem_preimage, Subtype.exists,
        exists_and_right, exists_eq_right]
      by_cases hxD : x ∈ D
      · exact ⟨fun _ ↦ Or.inl hxD, fun _ ↦ hDS hxD⟩
      · exact ⟨fun hxS ↦ Or.inr ⟨hxD, hxS⟩,
          fun h ↦ h.elim (fun hD' ↦ (hxD hD').elim) fun ⟨_, hxS⟩ ↦ hxS⟩
    have hdisj : Disjoint D (Subtype.val '' T) :=
      Set.disjoint_left.mpr fun _ hd ⟨x, _, hxd⟩ ↦ x.property (hxd ▸ hd)
    have hScard : S.encard = D.encard + T.encard := by
      conv_lhs => rw [hSeq]
      rw [Set.encard_union_eq hdisj, Subtype.val_injective.encard_image T]
    rw [hScard]
    exact add_le_add le_rfl hT.cyclicVertexConnectivity_le

end DominatingDeletion

/-! ### 5. Twin-Clique Saturation -/

section TwinCliqueSaturation

variable {V : Type*}

/-- For a vertex `x` in a true-twin clique `C`, the open neighborhood `G.neighborSet x` splits as
the union of the external neighborhood `G.externalNeighborSet C` and `C \ {x}`. -/
theorem neighborSet_eq_externalNeighborSet_union_sdiff_of_twin_clique {G : SimpleGraph V}
    {C : Set V} (hC : G.IsClique C)
    (htwin : ∀ x ∈ C, ∀ y ∈ C, ∀ z ∉ C, G.Adj x z ↔ G.Adj y z)
    {x : V} (hx : x ∈ C) :
    G.neighborSet x = G.externalNeighborSet C ∪ (C \ {x}) := by
  ext z
  simp only [mem_neighborSet, Set.mem_union, mem_externalNeighborSet_iff, Set.mem_sdiff,
    Set.mem_singleton_iff]
  by_cases hzC : z ∈ C
  · refine ⟨fun hxz ↦ Or.inr ⟨hzC, (G.ne_of_adj hxz).symm⟩, ?_⟩
    rintro (⟨hznotC, -⟩ | ⟨-, hzx⟩)
    · exact (hznotC hzC).elim
    · exact hC hx hzC (Ne.symm hzx)
  · refine ⟨fun hxz ↦ Or.inl ⟨hzC, x, hx, hxz⟩, ?_⟩
    rintro (⟨-, y, hy, hyz⟩ | ⟨hzC', -⟩)
    · exact (htwin x hx y hy z hzC).mpr hyz
    · exact (hzC hzC').elim

/-- The external neighborhood of a vertex set `C` is disjoint from `C \ {x}`. -/
theorem disjoint_externalNeighborSet_sdiff_singleton (G : SimpleGraph V) (C : Set V) (x : V) :
    Disjoint (G.externalNeighborSet C) (C \ {x}) :=
  (G.disjoint_externalNeighborSet C).symm.mono_right Set.sdiff_subset

/-- Retraction lemma for a true-twin clique: if `x₀ ∈ C \ S` and `y₀ ∈ C ∩ S`, then restoring `y₀`
cannot connect any two vertices of `Sᶜ` that were unreachable in `G.induce Sᶜ`. -/
private lemma not_reachable_sdiff_singleton_of_twin_clique {G : SimpleGraph V} {C S : Set V}
    (hC : G.IsClique C) (htwin : ∀ x ∈ C, ∀ y ∈ C, ∀ z ∉ C, G.Adj x z ↔ G.Adj y z)
    {x₀ y₀ : V} (hx₀C : x₀ ∈ C) (hx₀S : x₀ ∉ S) (hy₀C : y₀ ∈ C) (hy₀S : y₀ ∈ S)
    {u v : (Sᶜ : Set V)} (hnr : ¬ (G.induce Sᶜ).Reachable u v) :
    ¬ (G.induce (S \ {y₀})ᶜ).Reachable ⟨u.val, fun h ↦ u.property h.1⟩ ⟨v.val, fun h ↦ v.property
        h.1⟩ := by
  classical
  let f : ((S \ {y₀})ᶜ : Set V) → (Sᶜ : Set V) := fun z ↦
    if hz : z.val = y₀ then ⟨x₀, hx₀S⟩ else ⟨z.val, fun hzS ↦ z.property ⟨hzS, hz⟩⟩
  have hf_adj : ∀ {a b : ((S \ {y₀})ᶜ : Set V)},
      (G.induce (S \ {y₀})ᶜ).Adj a b → (G.induce Sᶜ).Reachable (f a) (f b) := by
    intro a b hab
    have habG : G.Adj a.val b.val := hab
    have hstep : ∀ {c : ((S \ {y₀})ᶜ : Set V)},
        c.val ≠ y₀ → G.Adj y₀ c.val → (G.induce Sᶜ).Reachable ⟨x₀, hx₀S⟩ (f c) := by
      intro c hc hadj
      have hfc : f c = ⟨c.val, fun hcS ↦ c.property ⟨hcS, hc⟩⟩ := by simp [f, hc]
      rw [hfc]
      by_cases hcx : c.val = x₀
      · exact (Subtype.ext hcx.symm : (⟨x₀, hx₀S⟩ : (Sᶜ : Set V)) =
          ⟨c.val, fun hcS ↦ c.property ⟨hcS, hc⟩⟩) ▸ .rfl
      · by_cases hcC : c.val ∈ C
        · exact Adj.reachable (G := G.induce Sᶜ) (hC hx₀C hcC (Ne.symm hcx))
        · exact Adj.reachable (G := G.induce Sᶜ) ((htwin x₀ hx₀C y₀ hy₀C c.val hcC).mpr hadj)
    by_cases ha : a.val = y₀
    · have hb : b.val ≠ y₀ := fun hb ↦ G.ne_of_adj habG (ha.trans hb.symm)
      have hfa : f a = ⟨x₀, hx₀S⟩ := by simp [f, ha]
      rw [hfa]
      exact hstep hb (by rw [ha] at habG; exact habG)
    · by_cases hb : b.val = y₀
      · have hfb : f b = ⟨x₀, hx₀S⟩ := by simp [f, hb]
        rw [hfb]
        exact (hstep ha (by rw [hb] at habG; exact habG.symm)).symm
      · have hfa : f a = ⟨a.val, fun haS ↦ a.property ⟨haS, ha⟩⟩ := by simp [f, ha]
        have hfb : f b = ⟨b.val, fun hbS ↦ b.property ⟨hbS, hb⟩⟩ := by simp [f, hb]
        rw [hfa, hfb]
        exact Adj.reachable (G := G.induce Sᶜ) habG
  rintro ⟨p⟩
  have hreach : ∀ {a b : ((S \ {y₀})ᶜ : Set V)},
      (G.induce (S \ {y₀})ᶜ).Walk a b → (G.induce Sᶜ).Reachable (f a) (f b) := by
    intro a b q
    induction q with
    | nil => exact .rfl
    | cons hstep _ ih => exact (hf_adj hstep).trans ih
  have hu_ne : u.val ≠ y₀ := fun h ↦ u.property (h ▸ hy₀S)
  have hv_ne : v.val ≠ y₀ := fun h ↦ v.property (h ▸ hy₀S)
  have hfu : f ⟨u.val, fun h ↦ u.property h.1⟩ = u := Subtype.ext (by simp [f, hu_ne])
  have hfv : f ⟨v.val, fun h ↦ v.property h.1⟩ = v := Subtype.ext (by simp [f, hv_ne])
  exact hnr (hfu ▸ hfv ▸ hreach p)

/-- **Twin-clique saturation for minimal vertex cutsets**: any inclusion-minimal vertex cutset `S`
either contains a true-twin clique `C` completely or is disjoint from `C`. -/
theorem subset_or_disjoint_of_isMinimalVertexCutset_of_twin_clique {G : SimpleGraph V}
    {C S : Set V} (hC : G.IsClique C)
    (htwin : ∀ x ∈ C, ∀ y ∈ C, ∀ z ∉ C, G.Adj x z ↔ G.Adj y z)
    (hS : G.IsMinimalVertexCutset S) : C ⊆ S ∨ Disjoint C S := by
  by_contra h
  rw [not_or, Set.not_subset, Set.not_disjoint_iff] at h
  obtain ⟨⟨x₀, hx₀C, hx₀S⟩, ⟨y₀, hy₀C, hy₀S⟩⟩ := h
  obtain ⟨u, v, hnr⟩ := (isVertexCutset_iff_exists_not_reachable G S).mp hS.isVertexCutset
  have hcut' : G.IsVertexCutset (S \ {y₀}) :=
    (isVertexCutset_iff_exists_not_reachable G (S \ {y₀})).mpr
      ⟨⟨u.val, fun h ↦ u.property h.1⟩, ⟨v.val, fun h ↦ v.property h.1⟩,
        not_reachable_sdiff_singleton_of_twin_clique hC htwin hx₀C hx₀S hy₀C hy₀S hnr⟩
  have heq : S \ {y₀} = S :=
    ((isMinimalVertexCutset_iff G S).mp hS).2 (S \ {y₀}) Set.sdiff_subset hcut'
  have hy' : y₀ ∈ S \ {y₀} := by rwa [heq]
  exact hy'.2 rfl

/-- **Twin-clique saturation for minimum cyclic vertex cutsets**: in a finite graph, any cyclic
vertex cutset `S` achieving `G.cyclicVertexConnectivity` either contains a true-twin clique `C`
completely or is disjoint from `C`. -/
theorem subset_or_disjoint_of_isMinimumCyclicVertexCutset_of_twin_clique [Finite V]
    {G : SimpleGraph V} {C S : Set V} (hC : G.IsClique C)
    (htwin : ∀ x ∈ C, ∀ y ∈ C, ∀ z ∉ C, G.Adj x z ↔ G.Adj y z)
    (hS : G.IsCyclicVertexCutset S) (hcard : S.encard = G.cyclicVertexConnectivity) :
    C ⊆ S ∨ Disjoint C S := by
  by_contra h
  rw [not_or, Set.not_subset, Set.not_disjoint_iff] at h
  obtain ⟨⟨x₀, hx₀C, hx₀S⟩, ⟨y₀, hy₀C, hy₀S⟩⟩ := h
  obtain ⟨u, v, c₁, c₂, hc₁, hc₂, hnr⟩ := isCyclicVertexCutset_iff_exists_cycles.mp hS
  let ι : G.induce Sᶜ →g G.induce (S \ {y₀})ᶜ :=
    { toFun := fun z ↦ ⟨z.val, fun h ↦ z.property h.1⟩
      map_rel' := fun hadj ↦ hadj }
  have hι_inj : Function.Injective ι := fun _ _ heq ↦
    Subtype.ext (congrArg (fun z : ((S \ {y₀})ᶜ : Set V) ↦ z.val) heq)
  have hcyc' : G.IsCyclicVertexCutset (S \ {y₀}) :=
    isCyclicVertexCutset_iff_exists_cycles.mpr ⟨ι u, ι v, c₁.map ι, c₂.map ι,
      hc₁.map hι_inj, hc₂.map hι_inj,
      not_reachable_sdiff_singleton_of_twin_clique hC htwin hx₀C hx₀S hy₀C hy₀S hnr⟩
  have hssub : S \ {y₀} ⊂ S := Set.sdiff_subset.ssubset_of_ne fun heq ↦ by
    have hy' : y₀ ∈ S \ {y₀} := by rwa [heq]
    exact hy'.2 rfl
  have hlt : (S \ {y₀}).encard < S.encard := (Set.toFinite (S \ {y₀})).encard_lt_encard hssub
  have hle : S.encard ≤ (S \ {y₀}).encard := hcard.symm ▸ hcyc'.cyclicVertexConnectivity_le
  exact hlt.not_ge hle

end TwinCliqueSaturation

/-! ### 6. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Two copies of $K_4$ on `{0, 1, 2, 3}` and `{0, 4, 5, 6}` glued at vertex `0`, a connected
cyclically separable simple graph on `7` vertices witnessing `κ = cκ = 1`. -/
@[expose] def doubleK4Graph : SimpleGraph (Fin 7) where
  Adj u v := u ≠ v ∧ ((u.val ≤ 3 ∧ v.val ≤ 3) ∨ ((u = 0 ∨ 4 ≤ u.val) ∧ (v = 0 ∨ 4 ≤ v.val)))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.imp And.symm And.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional expansion of `SimpleGraph.doubleK4Graph`. -/
lemma doubleK4Graph_def :
    doubleK4Graph =
      { Adj := fun u v ↦ u ≠ v ∧
          ((u.val ≤ 3 ∧ v.val ≤ 3) ∨ ((u = 0 ∨ 4 ≤ u.val) ∧ (v = 0 ∨ 4 ≤ v.val)))
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.imp And.symm And.symm⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := rfl

/-- Adjacency characterization for `SimpleGraph.doubleK4Graph`. -/
@[simp, grind =]
theorem doubleK4Graph_adj (u v : Fin 7) :
    doubleK4Graph.Adj u v ↔
      u ≠ v ∧ ((u.val ≤ 3 ∧ v.val ≤ 3) ∨ ((u = 0 ∨ 4 ≤ u.val) ∧ (v = 0 ∨ 4 ≤ v.val))) := Iff.rfl

/-- Decidable adjacency instance for `SimpleGraph.doubleK4Graph`. -/
instance instDecidableRelDoubleK4GraphAdj : DecidableRel doubleK4Graph.Adj :=
  fun u v ↦ inferInstanceAs
    (Decidable (u ≠ v ∧ ((u.val ≤ 3 ∧ v.val ≤ 3) ∨ ((u = 0 ∨ 4 ≤ u.val) ∧ (v = 0 ∨ 4 ≤ v.val)))))

/-- Deleting vertex `0` from `SimpleGraph.doubleK4Graph` leaves two disjoint triangles, so `{0}`
is a cyclic vertex cutset. -/
theorem isCyclicVertexCutset_doubleK4Graph_zero :
    doubleK4Graph.IsCyclicVertexCutset ({0} : Set (Fin 7)) := by
  have hcompl : (({1, 2, 3} : Set (Fin 7)) ∪ {4, 5, 6})ᶜ = {0} := by
    ext x; fin_cases x <;> simp
  rw [← hcompl]
  refine isCyclicVertexCutset_compl_union_of_isClique ?_ ?_ ?_ ?_ ?_
  · intro x hx y hy hne
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first | exact (hne rfl).elim | decide
  · intro x hx y hy hne
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first | exact (hne rfl).elim | decide
  · rw [Set.encard_insert_of_notMem (by simp), Set.encard_pair (by decide)]
    norm_num
  · rw [Set.encard_insert_of_notMem (by simp), Set.encard_pair (by decide)]
    norm_num
  · intro a ha b hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> decide

/-- `SimpleGraph.doubleK4Graph` is cyclically separable. -/
theorem isCyclicallySeparable_doubleK4Graph : doubleK4Graph.IsCyclicallySeparable :=
  ⟨{0}, isCyclicVertexCutset_doubleK4Graph_zero⟩

/-- `SimpleGraph.doubleK4Graph` has vertex connectivity `1`. -/
theorem vertexConnectivity_doubleK4Graph : doubleK4Graph.vertexConnectivity = 1 := by
  refine le_antisymm ?_ ?_
  · simpa using vertexConnectivity_le_encard_of_isVertexCutset
      isCyclicVertexCutset_doubleK4Graph_zero.isVertexCutset
  · have h1 : doubleK4Graph.IsVertexConnected 1 := by
      rw [isVertexConnected_one]
      refine ⟨(connected_iff_exists_forall_reachable doubleK4Graph).mpr ⟨0, fun v ↦ ?_⟩,
        inferInstance⟩
      fin_cases v
      · exact .rfl
      all_goals exact Adj.reachable (by decide)
    exact_mod_cast (isVertexConnected_iff_le_vertexConnectivity 1).mp h1

/-- `SimpleGraph.doubleK4Graph` has cyclic vertex connectivity `1`. -/
theorem cyclicVertexConnectivity_doubleK4Graph : doubleK4Graph.cyclicVertexConnectivity = 1 := by
  refine le_antisymm ?_ ?_
  · simpa using isCyclicVertexCutset_doubleK4Graph_zero.cyclicVertexConnectivity_le
  · exact vertexConnectivity_doubleK4Graph ▸
      doubleK4Graph.vertexConnectivity_le_cyclicVertexConnectivity

/-- `SimpleGraph.doubleK4Graph` witnesses equality `κ = cκ` (`1 = 1`). -/
theorem vertexConnectivity_eq_cyclicVertexConnectivity_doubleK4Graph :
    doubleK4Graph.vertexConnectivity = doubleK4Graph.cyclicVertexConnectivity := by
  rw [vertexConnectivity_doubleK4Graph, cyclicVertexConnectivity_doubleK4Graph]

/-- The paw graph on `Fin 4` has vertex connectivity `1`. -/
theorem vertexConnectivity_pawGraph : pawGraph.vertexConnectivity = 1 := by
  refine le_antisymm ?_ ?_
  · have hcut : pawGraph.IsVertexCutset ({2} : Set (Fin 4)) := by
      refine (isVertexCutset_iff_exists_not_reachable pawGraph {2}).mpr
        ⟨⟨3, by decide⟩, ⟨0, by decide⟩, ?_⟩
      rintro ⟨p⟩
      cases p with
      | @cons _ w _ hstep _ =>
        have hw : w.val ≠ 2 := w.property
        have hadj : pawGraph.Adj 3 w.val := hstep
        fin_cases w
        all_goals simp_all [pawGraph_adj]
    simpa using vertexConnectivity_le_encard_of_isVertexCutset hcut
  · have h1 : pawGraph.IsVertexConnected 1 := by
      rw [isVertexConnected_one]
      refine ⟨(connected_iff_exists_forall_reachable pawGraph).mpr ⟨2, fun v ↦ ?_⟩, inferInstance⟩
      fin_cases v
      · exact Adj.reachable (by decide)
      · exact Adj.reachable (by decide)
      · exact .rfl
      · exact Adj.reachable (by decide)
    exact_mod_cast (isVertexConnected_iff_le_vertexConnectivity 1).mp h1

/-- The paw graph on `Fin 4` is not cyclically separable. -/
theorem not_isCyclicallySeparable_pawGraph : ¬ pawGraph.IsCyclicallySeparable := by
  intro hsep
  have h6 : (6 : ℕ∞) ≤ ENat.card (Fin 4) := hsep.six_le_encard
  simp only [ENat.card_eq_coe_fintype_card, Fintype.card_fin] at h6
  norm_num at h6

/-- The paw graph witnesses strict separation `κ ≠ cκ` (`1 ≠ ⊤`). -/
theorem vertexConnectivity_ne_cyclicVertexConnectivity_pawGraph :
    pawGraph.vertexConnectivity ≠ pawGraph.cyclicVertexConnectivity :=
  vertexConnectivity_ne_cyclicVertexConnectivity_of_not_isCyclicallySeparable
    not_isCyclicallySeparable_pawGraph

end Witnesses

end SimpleGraph
