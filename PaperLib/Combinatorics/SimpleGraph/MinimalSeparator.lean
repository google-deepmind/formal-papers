module

public import PaperLib.Combinatorics.Domination.Basic
public import PaperLib.Combinatorics.GraphMinor.Contraction
public import PaperLib.Combinatorics.SimpleGraph.GraphTransport
public import PaperLib.Combinatorics.SimpleGraph.VertexCritical

import TauCeti.Combinatorics.SimpleGraph.Connectivity.ArrowWalk

/-!
# Minimal Separators, Full Components, Induced Minors, and $K_{2,3}$-Induced-Minor-Free Graphs

This module develops set non-neighborhoods, minimal vertex separators, full components, induced
minors, and the Dallard–Milanič–Štorgel characterization of $K_{2,3}$-induced-minor-free graphs on
canonical `SimpleGraph` carriers (reusing `SimpleGraph.externalNeighborSet` and
`SimpleGraph.setClosedNeighborSet`).

## Main declarations

- `SimpleGraph.setClosedNeighborSet_eq_union_externalNeighborSet`, `SimpleGraph.nonNeighborhood`,
  `SimpleGraph.IsFullTo`, `SimpleGraph.IsMinimalSeparator`, `SimpleGraph.IsFullComponentOf`,
  `SimpleGraph.Iso.isMinimalSeparator_iff`
- `SimpleGraph.isMinVertexSep_iff_exists_isFullComponentOf`,
  `SimpleGraph.isMinimalSeparator_iff_exists_two_isFullComponentOf`,
  `SimpleGraph.isMinimalSeparator_of_two_connected_antiComplete`,
  `SimpleGraph.IsMinVertexSep.exists_superset_of_induce`,
  `SimpleGraph.IsMinimalSeparator.exists_superset_of_induce`
- `SimpleGraph.IsInducedMinorModel`, `SimpleGraph.IsInducedMinor`, `SimpleGraph.IsInducedMinorFree`,
  `SimpleGraph.IsInducedMinorModel.isMinorModel`, `SimpleGraph.IsInducedMinor.isMinor`,
  `SimpleGraph.IsInducedMinorModel.comp`, `SimpleGraph.IsInducedMinor.refl`,
  `SimpleGraph.IsInducedMinor.trans`, `SimpleGraph.Embedding.isInducedMinor`,
  `SimpleGraph.isInducedMinor_induce`, `SimpleGraph.Iso.isInducedMinor_congr_left`,
  `SimpleGraph.Iso.isInducedMinor_congr_right`,
  `SimpleGraph.isInducedMinor_iff_exists_induce_quotientGraph`
- `SimpleGraph.forall_isMinimalSeparator_not_exists_triad_iff_isInducedMinorFree_k23`,
  `SimpleGraph.forall_isMinimalSeparator_indepNum_le_two_iff_isInducedMinorFree_k23`
- `SimpleGraph.isMinimalSeparator_pathGraph_three`, `SimpleGraph.not_isMinimalSeparator_top_fin3`,
  `SimpleGraph.isInducedMinor_completeGraph_fin3_cycleGraph_four`,
  `SimpleGraph.not_isInducedMinor_completeGraph_fin3_pathGraph_three`,
  `SimpleGraph.isInducedMinorFree_k23_cycleGraph_four`,
  `SimpleGraph.not_isInducedMinorFree_k23_k23`

## References

* Maria Chudnovsky, Ilya Maier, *Finding non-bisimplicial and triad-free minimal separators*,
  arXiv:2610.19093 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Set Neighborhoods, Fullness, Minimal Separators, and Full Components -/

section NeighborhoodsAndSeparators

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- The closed neighborhood `N_G[X]` of `X` equals `X ∪ N_G(X)` where `N_G(X)` is the external
neighborhood `G.externalNeighborSet X`. -/
theorem setClosedNeighborSet_eq_union_externalNeighborSet (G : SimpleGraph V) (X : Set V) :
    G.setClosedNeighborSet X = X ∪ G.externalNeighborSet X := by
  ext v
  by_cases hv : v ∈ X <;> simp [hv]

/-- The non-neighborhood `M_G(X) := (N_G[X])ᶜ` of a vertex subset `X ⊆ V` in `G`, consisting of all
vertices outside `X` with no neighbor in `X`. -/
def nonNeighborhood (G : SimpleGraph V) (X : Set V) : Set V :=
  (G.setClosedNeighborSet X)ᶜ

lemma nonNeighborhood_def (G : SimpleGraph V) (X : Set V) :
    G.nonNeighborhood X = (G.setClosedNeighborSet X)ᶜ := rfl

@[simp, grind =]
theorem mem_nonNeighborhood_iff {X : Set V} {v : V} :
    v ∈ G.nonNeighborhood X ↔ v ∉ X ∧ ∀ x ∈ X, ¬ G.Adj x v := by
  simp [nonNeighborhood]

@[simp] theorem nonNeighborhood_empty (G : SimpleGraph V) : G.nonNeighborhood ∅ = Set.univ := by
  ext v; simp

/-- A vertex subset `X` is **full to** `S` in `G` if every vertex of `S` lies outside `X` and has a
neighbor in `X` (`S ⊆ G.externalNeighborSet X`). -/
def IsFullTo (G : SimpleGraph V) (X S : Set V) : Prop :=
  S ⊆ G.externalNeighborSet X

lemma isFullTo_def (G : SimpleGraph V) (X S : Set V) :
    G.IsFullTo X S = (S ⊆ G.externalNeighborSet X) := rfl

@[simp, grind =]
theorem isFullTo_iff {X S : Set V} : G.IsFullTo X S ↔ S ⊆ G.externalNeighborSet X := Iff.rfl

/-- Left monotonicity of `SimpleGraph.IsFullTo`: enlarging `X` to a superset `Y` still disjoint
from `S` preserves fullness to `S`. -/
theorem isFullTo_mono_left {X Y S : Set V} (h : G.IsFullTo X S) (hXY : X ⊆ Y)
    (hdisj : Disjoint Y S) : G.IsFullTo Y S := fun _ hv ↦
  let ⟨_, x, hx, hxv⟩ := h hv
  ⟨fun hvY ↦ Set.disjoint_left.mp hdisj hvY hv, x, hXY hx, hxv⟩

/-- Right antitonicity of `SimpleGraph.IsFullTo`: if `X` is full to `S` and `T ⊆ S`, then `X` is
full to `T`. -/
theorem isFullTo_mono_right {X S T : Set V} (h : G.IsFullTo X S) (hTS : T ⊆ S) :
    G.IsFullTo X T := hTS.trans h

/-- A subset `S ⊆ V` is a **minimal separator** of `G` if there exist vertices `u, v : V` such that
`S` is an inclusion-minimal `u`–`v` vertex separator in `G`. -/
def IsMinimalSeparator (G : SimpleGraph V) (S : Set V) : Prop :=
  ∃ u v : V, G.IsMinVertexSep u v S

lemma isMinimalSeparator_def (G : SimpleGraph V) (S : Set V) :
    G.IsMinimalSeparator S = ∃ u v : V, G.IsMinVertexSep u v S := rfl

@[simp, grind =]
theorem isMinimalSeparator_iff {S : Set V} :
    G.IsMinimalSeparator S ↔ ∃ u v : V, G.IsMinVertexSep u v S := Iff.rfl

private lemma iso_isVertexSep_iff (e : G ≃g H) {u v : V} {S : Set V} :
    H.IsVertexSep (e u) (e v) (e '' S) ↔ G.IsVertexSep u v S := by
  simp only [SimpleGraph.isVertexSep_iff, Set.mem_image, e.injective.eq_iff, exists_eq_right]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h p ↦ ?_, fun h p ↦ ?_⟩
  · obtain ⟨w, hw, x', hx'S, hwx⟩ := h (p.map e.toHom)
    rw [Walk.support_map, List.mem_map] at hw
    obtain ⟨x, hx, rfl⟩ := hw
    exact ⟨x, hx, e.injective hwx ▸ hx'S⟩
  · obtain ⟨w, hw, hwS⟩ := h ((p.map e.symm.toHom).copy (e.symm_apply_apply u)
      (e.symm_apply_apply v))
    rw [Walk.support_copy, Walk.support_map, List.mem_map] at hw
    obtain ⟨y, hy, rfl⟩ := hw
    exact ⟨y, hy, e.symm y, hwS, e.apply_symm_apply y⟩

private lemma iso_isMinVertexSep_iff (e : G ≃g H) {u v : V} {S : Set V} :
    H.IsMinVertexSep (e u) (e v) (e '' S) ↔ G.IsMinVertexSep u v S := by
  simp only [SimpleGraph.isMinVertexSep_iff, iso_isVertexSep_iff]
  refine and_congr_right fun _ ↦ ⟨fun h T hTS hT ↦ ?_, fun h T hTS hT ↦ ?_⟩
  · exact Set.image_injective.mpr e.injective <|
      h (Set.image_mono hTS) ((iso_isVertexSep_iff e).mpr hT)
  · have hpre : e ⁻¹' T ⊆ S := fun x hx ↦ by
      obtain ⟨y, hyS, hyx⟩ := hTS hx
      exact e.injective hyx ▸ hyS
    have himg : e '' (e ⁻¹' T) = T := Set.image_preimage_eq T e.surjective
    have hEq : e ⁻¹' T = S := h hpre ((iso_isVertexSep_iff e).mp (himg.symm ▸ hT))
    rw [← himg, hEq]

/-- Minimal separators are preserved and reflected under graph isomorphism. -/
theorem Iso.isMinimalSeparator_iff (e : G ≃g H) {S : Set V} :
    H.IsMinimalSeparator (e '' S) ↔ G.IsMinimalSeparator S := by
  simp only [SimpleGraph.isMinimalSeparator_iff]
  refine ⟨fun ⟨u, v, h⟩ ↦ ⟨e.symm u, e.symm v, ?_⟩, fun ⟨u, v, h⟩ ↦ ⟨e u, e v, ?_⟩⟩
  · exact (iso_isMinVertexSep_iff e).mp (by simpa [e.apply_symm_apply] using h)
  · exact (iso_isMinVertexSep_iff e).mpr h

/-- A vertex subset `C ⊆ V` is an **`S`-full component** of `G \ S` if `C ⊆ Sᶜ`, `G.induce C` is
connected, `C` is anti-complete to `Sᶜ \ C` (so `C` is a connected component of `G - S`), and `C`
is full to `S` (`S ⊆ G.externalNeighborSet C`). -/
def IsFullComponentOf (G : SimpleGraph V) (S C : Set V) : Prop :=
  C ⊆ Sᶜ ∧ (G.induce C).Connected ∧ G.IsAntiCompleteBetween C (Sᶜ \ C) ∧ G.IsFullTo C S

lemma isFullComponentOf_def (G : SimpleGraph V) (S C : Set V) :
    G.IsFullComponentOf S C =
      (C ⊆ Sᶜ ∧ (G.induce C).Connected ∧ G.IsAntiCompleteBetween C (Sᶜ \ C) ∧ G.IsFullTo C S) :=
  rfl

@[simp, grind =]
theorem isFullComponentOf_iff {S C : Set V} :
    G.IsFullComponentOf S C ↔
      C ⊆ Sᶜ ∧ (G.induce C).Connected ∧ G.IsAntiCompleteBetween C (Sᶜ \ C) ∧ G.IsFullTo C S :=
  Iff.rfl

/-- Every `S`-full component is nonempty. -/
theorem IsFullComponentOf.nonempty {S C : Set V} (h : G.IsFullComponentOf S C) : C.Nonempty := by
  obtain ⟨⟨v, hv⟩⟩ := h.2.1.nonempty
  exact ⟨v, hv⟩

/-- Every `S`-full component is disjoint from `S`. -/
theorem IsFullComponentOf.disjoint_sep {S C : Set V} (h : G.IsFullComponentOf S C) : Disjoint C S :=
  Set.disjoint_left.mpr fun _ hxC hxS ↦ h.1 hxC hxS

private lemma walk_mem_of_antiComplete_compl {S C : Set V}
    (hanti : G.IsAntiCompleteBetween C (Sᶜ \ C)) {x y : V} (p : G.Walk x y)
    (hx : x ∈ C) (hp : ∀ w ∈ p.support, w ∉ S) : y ∈ C := by
  induction p with
  | nil => exact hx
  | @cons a b c hab q ih =>
    have hbC : b ∈ C := by
      by_contra hbnotC
      exact hanti hx ⟨hp b (by simp), hbnotC⟩ hab
    exact ih hbC fun w hw ↦ hp w (by simp [hw])

/-- Any connected subset `D ⊆ Sᶜ` meeting an `S`-full component `C` is contained in `C`. -/
theorem IsFullComponentOf.subset_of_connected_disjoint {S C D : Set V}
    (hC : G.IsFullComponentOf S C) (hD : (G.induce D).Connected)
    (hDsub : D ⊆ Sᶜ) (hinter : (C ∩ D).Nonempty) : D ⊆ C := by
  obtain ⟨x, hxC, hxD⟩ := hinter
  intro y hyD
  obtain ⟨p, hp⟩ := reachable_induce_iff.mp (hD.preconnected ⟨x, hxD⟩ ⟨y, hyD⟩)
  exact walk_mem_of_antiComplete_compl hC.2.2.1 p hxC fun w hw ↦ hDsub (hp w hw)

/-- Any two `S`-full components of `G` are either equal or disjoint. -/
theorem IsFullComponentOf.eq_or_disjoint {S C₁ C₂ : Set V}
    (h₁ : G.IsFullComponentOf S C₁) (h₂ : G.IsFullComponentOf S C₂) :
    C₁ = C₂ ∨ Disjoint C₁ C₂ := by
  classical
  by_cases h : (C₁ ∩ C₂).Nonempty
  · left
    exact Set.Subset.antisymm
      (h₂.subset_of_connected_disjoint h₁.2.1 h₁.1 (Set.inter_comm C₁ C₂ ▸ h))
      (h₁.subset_of_connected_disjoint h₂.2.1 h₂.1 h)
  · right
    rwa [Set.not_nonempty_iff_eq_empty, ← Set.disjoint_iff_inter_eq_empty] at h

end NeighborhoodsAndSeparators

/-! ### 2. Full-Component Characterizations and Induced-Subgraph Lifting -/

section FullComponentsAndLifting

variable {V : Type*} {G : SimpleGraph V}

private lemma mem_support_of_mem_support_induce {X : Set V} {u v : X} {p : G.Walk u.val v.val}
    (hp : ∀ w ∈ p.support, w ∈ X) {z : X} (hz : z ∈ (p.induce X hp).support) :
    z.val ∈ p.support := by
  have h1 : z.val ∈ ((p.induce X hp).map (Embedding.induce X).toHom).support := by
    rw [Walk.support_map]
    exact List.mem_map_of_mem hz
  rwa [Walk.map_induce p hp] at h1

private lemma mem_support_induce_of_mem_support {X : Set V} {u v : X} {p : G.Walk u.val v.val}
    (hp : ∀ w ∈ p.support, w ∈ X) {w : V} (hw : w ∈ p.support) :
    (⟨w, hp w hw⟩ : X) ∈ (p.induce X hp).support := by
  have h1 : w ∈ ((p.induce X hp).map (Embedding.induce X).toHom).support := by
    rwa [Walk.map_induce p hp]
  rw [Walk.support_map, List.mem_map] at h1
  obtain ⟨z, hz, hzw⟩ := h1
  exact (Subtype.ext hzw : z = ⟨w, hp w hw⟩) ▸ hz

private def compOf (G : SimpleGraph V) (S : Set V) (u : V) (hu : u ∉ S) : Set V :=
  {x | ∃ hx : x ∉ S, (G.induce Sᶜ).Reachable ⟨u, hu⟩ ⟨x, hx⟩}

private lemma mem_compOf_self {S : Set V} {u : V} (hu : u ∉ S) :
    u ∈ compOf G S u hu := ⟨hu, .refl _⟩

private lemma compOf_subset_compl {S : Set V} {u : V} (hu : u ∉ S) :
    compOf G S u hu ⊆ Sᶜ := fun _ hx ↦ hx.1

private lemma connected_induce_compOf {S : Set V} {u : V} (hu : u ∉ S) :
    (G.induce (compOf G S u hu)).Connected := by
  rw [connected_iff]
  refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_, ⟨⟨u, mem_compOf_self hu⟩⟩⟩
  obtain ⟨p, hp⟩ := reachable_induce_iff.mp (hx.2.symm.trans hy.2)
  refine reachable_induce_iff.mpr ⟨p, fun w hw ↦ ⟨hp w hw, ?_⟩⟩
  have hmem := mem_support_induce_of_mem_support (u := ⟨x, hx.1⟩) (v := ⟨y, hy.1⟩) hp hw
  exact hx.2.trans (Walk.reachable_of_mem_support (p.induce Sᶜ hp).start_mem_support hmem)

private lemma isAntiCompleteBetween_compOf {S : Set V} {u : V} (hu : u ∉ S) :
    G.IsAntiCompleteBetween (compOf G S u hu) (Sᶜ \ compOf G S u hu) := fun _ hx _ hy hadj ↦
  hy.2 ⟨hy.1, hx.2.trans (Adj.reachable (G := G.induce Sᶜ) hadj)⟩

private lemma exists_adj_of_walk_exit {S C : Set V}
    (hanti : G.IsAntiCompleteBetween C (Sᶜ \ C)) {w x y : V} (p : G.Walk x y)
    (hx : x ∈ C) (hy : y ∉ C) (hp : ∀ z ∈ p.support, z ∈ S → z = w) :
    ∃ c ∈ C, G.Adj c w := by
  induction p with
  | nil => exact (hy hx).elim
  | @cons a b c hab q ih =>
    classical
    by_cases hbC : b ∈ C
    · exact ih hbC hy fun z hz hzS ↦ hp z (by simp [hz]) hzS
    · by_cases hbS : b ∈ S
      · exact ⟨a, hx, (hp b (by simp) hbS) ▸ hab⟩
      · exact (hanti hx ⟨hbS, hbC⟩ hab).elim

/-- Characterization of inclusion-minimal `u`–`v` vertex separators via full components:
`S` is an inclusion-minimal `u`–`v` separator if and only if there exist disjoint `S`-full
components `Cu` and `Cv` containing `u` and `v` respectively. -/
theorem isMinVertexSep_iff_exists_isFullComponentOf {u v : V} {S : Set V} :
    G.IsMinVertexSep u v S ↔
      ∃ Cu Cv : Set V, G.IsFullComponentOf S Cu ∧ G.IsFullComponentOf S Cv ∧
        Disjoint Cu Cv ∧ u ∈ Cu ∧ v ∈ Cv := by
  constructor
  · intro hmin
    obtain ⟨⟨hu, hv, _⟩, _⟩ := isMinVertexSep_iff.mp hmin
    obtain ⟨_, _, hnotReach⟩ := isVertexSep_iff_not_reachable_induce_compl.mp hmin.1
    let Cu : Set V := compOf G S u hu
    let Cv : Set V := compOf G S v hv
    have hdisj : Disjoint Cu Cv :=
      Set.disjoint_left.mpr fun _ hxu hxv ↦ hnotReach (hxu.2.trans hxv.2.symm)
    have hfull : ∀ (a b : V) (ha : a ∉ S) (hb : b ∉ S),
        G.IsMinVertexSep a b S → Disjoint (compOf G S a ha) (compOf G S b hb) →
        G.IsFullTo (compOf G S a ha) S := by
      intro a b ha hb hminab hdisjab w hwS
      refine ⟨fun hwC ↦ compOf_subset_compl ha hwC hwS, ?_⟩
      have hnotSep : ¬ G.IsVertexSep a b (S \ {w}) := fun hsep' ↦ by
        have hEq : S \ {w} = S := hminab.2 Set.sdiff_subset hsep'
        have hw' : w ∈ S \ {w} := by rwa [hEq]
        exact hw'.2 rfl
      rw [isVertexSep_iff] at hnotSep
      push Not at hnotSep
      obtain ⟨p, hp⟩ := hnotSep (fun h ↦ ha h.1) (fun h ↦ hb h.1)
      have hp' : ∀ z ∈ p.support, z ∈ S → z = w := fun z hz hzS ↦ by
        by_contra hzw; exact hp z hz ⟨hzS, hzw⟩
      exact exists_adj_of_walk_exit (isAntiCompleteBetween_compOf ha) p
        (mem_compOf_self ha) (Set.disjoint_right.mp hdisjab (mem_compOf_self hb)) hp'
    exact ⟨Cu, Cv,
      ⟨compOf_subset_compl hu, connected_induce_compOf hu,
        isAntiCompleteBetween_compOf hu, hfull u v hu hv hmin hdisj⟩,
      ⟨compOf_subset_compl hv, connected_induce_compOf hv,
        isAntiCompleteBetween_compOf hv, hfull v u hv hu hmin.symm hdisj.symm⟩,
      hdisj, mem_compOf_self hu, mem_compOf_self hv⟩
  · rintro ⟨Cu, Cv, hCu, hCv, hdisj, hu, hv⟩
    have hsep : G.IsVertexSep u v S := by
      refine isVertexSep_iff.mpr ⟨hCu.1 hu, hCv.1 hv, fun p ↦ ?_⟩
      by_contra! hp
      exact Set.disjoint_left.mp hdisj (walk_mem_of_antiComplete_compl hCu.2.2.1 p hu hp) hv
    refine isMinVertexSep_iff.mpr ⟨hsep, fun T hTS hTsep ↦ Set.Subset.antisymm hTS fun w hwS ↦ ?_⟩
    by_contra hwT
    obtain ⟨_, x, hxCu, hxw⟩ := hCu.2.2.2 hwS
    obtain ⟨_, y, hyCv, hyw⟩ := hCv.2.2.2 hwS
    obtain ⟨p₁, hp₁⟩ := reachable_induce_iff.mp (hCu.2.1.preconnected ⟨u, hu⟩ ⟨x, hxCu⟩)
    obtain ⟨p₂, hp₂⟩ := reachable_induce_iff.mp (hCv.2.1.preconnected ⟨y, hyCv⟩ ⟨v, hv⟩)
    obtain ⟨z, hz, hzT⟩ := hTsep.2.2 (p₁.append (.cons hxw (.cons hyw.symm p₂)))
    have hzS : z ∈ S := hTS hzT
    rcases (Walk.mem_support_append_iff p₁ _).mp hz with h1 | h2
    · exact hCu.1 (hp₁ z h1) hzS
    · simp only [Walk.support_cons, List.mem_cons] at h2
      rcases h2 with rfl | rfl | h3
      · exact hCu.1 hxCu hzS
      · exact hwT hzT
      · exact hCv.1 (hp₂ z h3) hzS

/-- A subset `S ⊆ V` is a minimal separator of `G` if and only if `G - S` has at least two
distinct (equivalently, disjoint) `S`-full components. -/
theorem isMinimalSeparator_iff_exists_two_isFullComponentOf {S : Set V} :
    G.IsMinimalSeparator S ↔
      ∃ C₁ C₂ : Set V, G.IsFullComponentOf S C₁ ∧ G.IsFullComponentOf S C₂ ∧ Disjoint C₁ C₂ := by
  constructor
  · rintro ⟨u, v, hmin⟩
    obtain ⟨Cu, Cv, hCu, hCv, hdisj, -, -⟩ := isMinVertexSep_iff_exists_isFullComponentOf.mp hmin
    exact ⟨Cu, Cv, hCu, hCv, hdisj⟩
  · rintro ⟨C₁, C₂, hC₁, hC₂, hdisj⟩
    obtain ⟨u, hu⟩ := hC₁.nonempty
    obtain ⟨v, hv⟩ := hC₂.nonempty
    exact ⟨u, v, isMinVertexSep_iff_exists_isFullComponentOf.mpr ⟨C₁, C₂, hC₁, hC₂, hdisj, hu, hv⟩⟩

private lemma connected_induce_preimage_of_subset {X C : Set V} (hCX : C ⊆ X)
    (hC : (G.induce C).Connected) : ((G.induce X).induce (Subtype.val ⁻¹' C)).Connected := by
  let e : ((G.induce X).induce (Subtype.val ⁻¹' C)) ≃g G.induce C :=
    { toEquiv :=
        { toFun := fun z ↦ ⟨z.val.val, z.property⟩
          invFun := fun z ↦ ⟨⟨z.val, hCX z.property⟩, z.property⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      map_rel_iff' := Iff.rfl }
  exact e.symm.connected_iff.mp hC

/-- If `C₁` and `C₂` are disjoint anti-complete subsets of `G` inducing connected subgraphs, then
their common external neighborhood `S' := G.externalNeighborSet C₁ ∩ G.externalNeighborSet C₂` is a
minimal separator in the induced subgraph `G.induce (C₁ ∪ C₂ ∪ S')`. -/
theorem isMinimalSeparator_of_two_connected_antiComplete {C₁ C₂ : Set V}
    (hC₁ : (G.induce C₁).Connected) (hC₂ : (G.induce C₂).Connected)
    (hdisj : Disjoint C₁ C₂) (hanti : G.IsAntiCompleteBetween C₁ C₂) :
    let S' := G.externalNeighborSet C₁ ∩ G.externalNeighborSet C₂
    (G.induce (C₁ ∪ C₂ ∪ S')).IsMinimalSeparator (Subtype.val ⁻¹' S') := by
  intro S'
  let X : Set V := C₁ ∪ C₂ ∪ S'
  have hC₁S' : Disjoint C₁ S' :=
    (G.disjoint_externalNeighborSet C₁).mono_right Set.inter_subset_left
  have hC₂S' : Disjoint C₂ S' :=
    (G.disjoint_externalNeighborSet C₂).mono_right Set.inter_subset_right
  refine isMinimalSeparator_iff_exists_two_isFullComponentOf.mpr
    ⟨Subtype.val ⁻¹' C₁, Subtype.val ⁻¹' C₂, ?_, ?_,
      Set.disjoint_left.mpr fun _ hz₁ hz₂ ↦ Set.disjoint_left.mp hdisj hz₁ hz₂⟩
  · refine ⟨fun _ hz hT ↦ Set.disjoint_left.mp hC₁S' hz hT,
      connected_induce_preimage_of_subset (fun _ h ↦ Or.inl (Or.inl h)) hC₁, ?_, ?_⟩
    · intro _ ha b hb hadj
      rcases b.property with (hb1 | hb2) | hbS'
      · exact hb.2 hb1
      · exact hanti ha hb2 hadj
      · exact hb.1 hbS'
    · intro z hz
      obtain ⟨_, x, hxC₁, hxz⟩ := hz.1
      exact ⟨fun hzD₁ ↦ Set.disjoint_left.mp hC₁S' hzD₁ hz,
        ⟨x, Or.inl (Or.inl hxC₁)⟩, hxC₁, hxz⟩
  · refine ⟨fun _ hz hT ↦ Set.disjoint_left.mp hC₂S' hz hT,
      connected_induce_preimage_of_subset (fun _ h ↦ Or.inl (Or.inr h)) hC₂, ?_, ?_⟩
    · intro _ ha b hb hadj
      rcases b.property with (hb1 | hb2) | hbS'
      · exact hanti hb1 ha hadj.symm
      · exact hb.2 hb2
      · exact hb.1 hbS'
    · intro z hz
      obtain ⟨_, x, hxC₂, hxz⟩ := hz.2
      exact ⟨fun hzD₂ ↦ Set.disjoint_left.mp hC₂S' hzD₂ hz,
        ⟨x, Or.inl (Or.inr hxC₂)⟩, hxC₂, hxz⟩

/-- Lifting a minimal `u`–`v` vertex separator from an induced subgraph `G.induce X` to `G`
(Dallard–Milanič–Štorgel): if `S'` is a minimal `u`–`v` separator in `G.induce X`, then there
exists a minimal `u.1`–`v.1` separator `S` in `G` with
`Subtype.val '' S' ⊆ S ⊆ Subtype.val '' S' ∪ Xᶜ`. -/
theorem IsMinVertexSep.exists_superset_of_induce [Finite V] {X : Set V} {u v : X} {S' : Set X}
    (hmin : (G.induce X).IsMinVertexSep u v S') :
    ∃ S : Set V, Subtype.val '' S' ⊆ S ∧ S ⊆ Subtype.val '' S' ∪ Xᶜ ∧
      G.IsMinVertexSep u.val v.val S := by
  let S₀ : Set V := Subtype.val '' S' ∪ Xᶜ
  have huS₀ : u.val ∉ S₀ := by
    rintro (⟨w, hwS', hwu⟩ | huX)
    · exact hmin.1.1 (Subtype.ext hwu ▸ hwS')
    · exact huX u.property
  have hvS₀ : v.val ∉ S₀ := by
    rintro (⟨w, hwS', hwv⟩ | hvX)
    · exact hmin.1.2.1 (Subtype.ext hwv ▸ hwS')
    · exact hvX v.property
  have hsep₀ : G.IsVertexSep u.val v.val S₀ := by
    refine isVertexSep_iff.mpr ⟨huS₀, hvS₀, fun p ↦ ?_⟩
    classical
    by_cases hX : ∀ w ∈ p.support, w ∈ X
    · obtain ⟨w, hw, hwS'⟩ := hmin.1.2.2 (p.induce X hX)
      exact ⟨w.val, mem_support_of_mem_support_induce hX hw, Or.inl ⟨w, hwS', rfl⟩⟩
    · push Not at hX
      obtain ⟨w, hw, hwX⟩ := hX
      exact ⟨w, hw, Or.inr hwX⟩
  obtain ⟨S, hSS₀, hSmin⟩ := exists_subset_isMinVertexSep (Set.toFinite S₀) hsep₀
  refine ⟨S, ?_, hSS₀, hSmin⟩
  have hTsep : (G.induce X).IsVertexSep u v (Subtype.val ⁻¹' S) := by
    refine isVertexSep_iff.mpr ⟨hSmin.1.1, hSmin.1.2.1, fun p ↦ ?_⟩
    obtain ⟨w, hw, hwS⟩ := hSmin.1.2.2 (p.map (Embedding.induce X).toHom)
    have hw' : w ∈ List.map (Embedding.induce X).toHom p.support :=
      Walk.support_map (Embedding.induce X).toHom p ▸ hw
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hw'
    exact ⟨z, hz, hwS⟩
  have hTsub : Subtype.val ⁻¹' S ⊆ S' := fun z hzS ↦ by
    rcases hSS₀ hzS with ⟨w, hwS', hzw⟩ | hzX
    · exact Subtype.ext hzw ▸ hwS'
    · exact (hzX z.property).elim
  have hTeq : Subtype.val ⁻¹' S = S' := hmin.2 hTsub hTsep
  rintro _ ⟨w, hwS', rfl⟩
  rw [← hTeq] at hwS'
  exact hwS'

/-- Lifting a minimal separator from an induced subgraph `G.induce X` to `G`
(Dallard–Milanič–Štorgel): every minimal separator `S'` of `G.induce X` is contained in some
minimal separator `S` of `G`. -/
theorem IsMinimalSeparator.exists_superset_of_induce [Finite V] {X : Set V} {S' : Set X}
    (hmin : (G.induce X).IsMinimalSeparator S') :
    ∃ S : Set V, Subtype.val '' S' ⊆ S ∧ G.IsMinimalSeparator S := by
  obtain ⟨u, v, huv⟩ := hmin
  obtain ⟨S, hsub, -, hSmin⟩ := huv.exists_superset_of_induce
  exact ⟨S, hsub, u.val, v.val, hSmin⟩

end FullComponentsAndLifting

/-! ### 3. Induced Minors -/

section InducedMinors

variable {U W V : Type*}

/-- A family of vertex subsets `B : W → Set V` is an **induced minor model** of `H` in `G` if
every branch set `B u` is nonempty and induces a connected subgraph of `G`, the branch sets are
pairwise disjoint, and for all distinct `u ≠ v`, `H.Adj u v` holds if and only if some edge of `G`
connects `B u` to `B v`. -/
def IsInducedMinorModel (H : SimpleGraph W) (G : SimpleGraph V) (B : W → Set V) : Prop :=
  (∀ u, (B u).Nonempty) ∧ (∀ u, (G.induce (B u)).Connected) ∧
    Pairwise (fun u v ↦ Disjoint (B u) (B v)) ∧
    ∀ ⦃u v : W⦄, u ≠ v → (H.Adj u v ↔ ∃ x ∈ B u, ∃ y ∈ B v, G.Adj x y)

lemma isInducedMinorModel_def (H : SimpleGraph W) (G : SimpleGraph V) (B : W → Set V) :
    IsInducedMinorModel H G B =
      ((∀ u, (B u).Nonempty) ∧ (∀ u, (G.induce (B u)).Connected) ∧
        Pairwise (fun u v ↦ Disjoint (B u) (B v)) ∧
        ∀ ⦃u v : W⦄, u ≠ v → (H.Adj u v ↔ ∃ x ∈ B u, ∃ y ∈ B v, G.Adj x y)) := rfl

@[grind =]
theorem isInducedMinorModel_iff (H : SimpleGraph W) (G : SimpleGraph V) (B : W → Set V) :
    IsInducedMinorModel H G B ↔
      (∀ u, (B u).Nonempty) ∧ (∀ u, (G.induce (B u)).Connected) ∧
        Pairwise (fun u v ↦ Disjoint (B u) (B v)) ∧
        ∀ ⦃u v : W⦄, u ≠ v → (H.Adj u v ↔ ∃ x ∈ B u, ∃ y ∈ B v, G.Adj x y) := Iff.rfl

/-- Every branch set in an induced minor model is nonempty. -/
theorem IsInducedMinorModel.nonempty {H : SimpleGraph W} {G : SimpleGraph V} {B : W → Set V}
    (h : IsInducedMinorModel H G B) (u : W) : (B u).Nonempty := h.1 u

/-- Every branch set in an induced minor model induces a connected subgraph of `G`. -/
theorem IsInducedMinorModel.connected {H : SimpleGraph W} {G : SimpleGraph V} {B : W → Set V}
    (h : IsInducedMinorModel H G B) (u : W) : (G.induce (B u)).Connected := h.2.1 u

/-- Distinct vertices have disjoint branch sets in an induced minor model. -/
theorem IsInducedMinorModel.disjoint {H : SimpleGraph W} {G : SimpleGraph V} {B : W → Set V}
    (h : IsInducedMinorModel H G B) {u v : W} (hne : u ≠ v) : Disjoint (B u) (B v) :=
  h.2.2.1 hne

/-- Adjacency between distinct vertices in `H` is equivalent to the existence of a crossing edge
between their branch sets in `G`. -/
theorem IsInducedMinorModel.adj_iff {H : SimpleGraph W} {G : SimpleGraph V} {B : W → Set V}
    (h : IsInducedMinorModel H G B) {u v : W} (hne : u ≠ v) :
    H.Adj u v ↔ ∃ x ∈ B u, ∃ y ∈ B v, G.Adj x y :=
  h.2.2.2 hne

/-- Every induced minor model is a graph minor model. -/
theorem IsInducedMinorModel.isMinorModel {H : SimpleGraph W} {G : SimpleGraph V} {B : W → Set V}
    (h : IsInducedMinorModel H G B) : IsMinorModel H G B :=
  (isMinorModel_iff H G B).mpr
    ⟨h.nonempty, h.connected, h.2.2.1, fun _ _ hadj ↦ (h.adj_iff hadj.ne).mp hadj⟩

/-- A simple graph `H` is an **induced minor** of `G` if there exists an induced minor model of
`H` in `G`. -/
def IsInducedMinor (H : SimpleGraph W) (G : SimpleGraph V) : Prop :=
  ∃ B : W → Set V, IsInducedMinorModel H G B

lemma isInducedMinor_def (H : SimpleGraph W) (G : SimpleGraph V) :
    IsInducedMinor H G = ∃ B : W → Set V, IsInducedMinorModel H G B := rfl

@[simp, grind =]
theorem isInducedMinor_iff (H : SimpleGraph W) (G : SimpleGraph V) :
    IsInducedMinor H G ↔ ∃ B : W → Set V, IsInducedMinorModel H G B := Iff.rfl

/-- A simple graph `G` is **`H`-induced-minor-free** if `H` is not an induced minor of `G`. -/
def IsInducedMinorFree (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  ¬ IsInducedMinor H G

lemma isInducedMinorFree_def (G : SimpleGraph V) (H : SimpleGraph W) :
    G.IsInducedMinorFree H = ¬ IsInducedMinor H G := rfl

@[simp, grind =]
theorem isInducedMinorFree_iff (G : SimpleGraph V) (H : SimpleGraph W) :
    G.IsInducedMinorFree H ↔ ¬ IsInducedMinor H G := Iff.rfl

/-- Every induced minor is a graph minor. -/
theorem IsInducedMinor.isMinor {H : SimpleGraph W} {G : SimpleGraph V}
    (h : IsInducedMinor H G) : IsMinor H G :=
  let ⟨B, hB⟩ := h
  (isMinor_iff H G).mpr ⟨B, hB.isMinorModel⟩

/-- Composition of induced minor models: if `A` models `F` as an induced minor of `H` and `B`
models `H` as an induced minor of `G`, then `u ↦ ⋃ w ∈ A u, B w` models `F` as an induced minor of
`G`. -/
theorem IsInducedMinorModel.comp {F : SimpleGraph U} {H : SimpleGraph W} {G : SimpleGraph V}
    {A : U → Set W} {B : W → Set V} (hA : IsInducedMinorModel F H A)
    (hB : IsInducedMinorModel H G B) :
    IsInducedMinorModel F G (fun u ↦ ⋃ w ∈ A u, B w) := by
  have hminor := hA.isMinorModel.comp hB.isMinorModel
  refine ⟨hminor.nonempty, hminor.connected, hminor.2.2.1, fun u v hne ↦ ⟨hminor.exists_adj, ?_⟩⟩
  rintro ⟨x, hx, y, hy, hxy⟩
  rcases Set.mem_iUnion₂.mp hx with ⟨w₁, hw₁, hxw₁⟩
  rcases Set.mem_iUnion₂.mp hy with ⟨w₂, hw₂, hyw₂⟩
  have hw_ne : w₁ ≠ w₂ := fun h ↦ Set.disjoint_left.mp (hA.disjoint hne) hw₁ (h ▸ hw₂)
  exact (hA.adj_iff hne).mpr ⟨w₁, hw₁, w₂, hw₂, (hB.adj_iff hw_ne).mpr ⟨x, hxw₁, y, hyw₂, hxy⟩⟩

/-- Every induced subgraph embedding `f : H ↪g G` exhibits `H` as an induced minor of `G` via
singleton branch sets. -/
theorem Embedding.isInducedMinor {H : SimpleGraph W} {G : SimpleGraph V} (f : H ↪g G) :
    IsInducedMinor H G := by
  refine ⟨fun u ↦ {f u}, fun u ↦ Set.singleton_nonempty (f u), fun u ↦ ?_, ?_, ?_⟩
  · rw [connected_iff]
    exact ⟨Preconnected.of_subsingleton, ⟨⟨f u, Set.mem_singleton (f u)⟩⟩⟩
  · exact fun _ _ hne ↦ Set.disjoint_singleton.mpr (f.injective.ne hne)
  · intro _ _ _; simp [f.map_adj_iff]

/-- Every induced subgraph `G.induce S` is an induced minor of `G`. -/
theorem isInducedMinor_induce (G : SimpleGraph V) (S : Set V) :
    IsInducedMinor (G.induce S) G :=
  (Embedding.induce S).isInducedMinor

/-- Reflexivity of the induced minor relation. -/
@[refl]
theorem IsInducedMinor.refl (G : SimpleGraph V) : IsInducedMinor G G :=
  (Embedding.refl : G ↪g G).isInducedMinor

/-- Transitivity of the induced minor relation. -/
@[trans]
theorem IsInducedMinor.trans {F : SimpleGraph U} {H : SimpleGraph W} {G : SimpleGraph V}
    (hFH : IsInducedMinor F H) (hHG : IsInducedMinor H G) : IsInducedMinor F G :=
  let ⟨_, hA⟩ := hFH; let ⟨_, hB⟩ := hHG; ⟨_, hA.comp hB⟩

/-- Graph isomorphism invariance of `SimpleGraph.IsInducedMinor` in the left argument. -/
theorem Iso.isInducedMinor_congr_left {H₁ : SimpleGraph U} {H₂ : SimpleGraph W} {G : SimpleGraph V}
    (e : H₁ ≃g H₂) : IsInducedMinor H₁ G ↔ IsInducedMinor H₂ G :=
  ⟨e.symm.toEmbedding.isInducedMinor.trans, e.toEmbedding.isInducedMinor.trans⟩

/-- Graph isomorphism invariance of `SimpleGraph.IsInducedMinor` in the right argument. -/
theorem Iso.isInducedMinor_congr_right {H : SimpleGraph U} {G₁ : SimpleGraph W}
    {G₂ : SimpleGraph V} (e : G₁ ≃g G₂) : IsInducedMinor H G₁ ↔ IsInducedMinor H G₂ :=
  ⟨fun h ↦ h.trans e.toEmbedding.isInducedMinor, fun h ↦ h.trans e.symm.toEmbedding.isInducedMinor⟩

/-- Quotient characterization of induced minors: `IsInducedMinor H G` holds if and only if there
exist a vertex subset `S : Set V` and a `(G.induce S)`-connected equivalence relation `s` on `S`
such that `H` is isomorphic to `(G.induce S).quotientGraph s`. -/
theorem isInducedMinor_iff_exists_induce_quotientGraph {H : SimpleGraph W} {G : SimpleGraph V} :
    IsInducedMinor H G ↔
      ∃ (S : Set V) (s : Setoid S),
        (G.induce S).IsConnectedSetoid s ∧ Nonempty (H ≃g (G.induce S).quotientGraph s) := by
  constructor
  · rintro ⟨B, hB⟩
    let S : Set V := minorModelSupp B
    have huniq : ∀ {u₁ u₂ : W} {x : V}, x ∈ B u₁ → x ∈ B u₂ → u₁ = u₂ := fun hx₁ hx₂ ↦ by
      by_contra hne; exact Set.disjoint_left.mp (hB.disjoint hne) hx₁ hx₂
    let ρ : S → W := fun x ↦ (mem_minorModelSupp_iff.mp x.property).choose
    have hρ_mem : ∀ x : S, x.val ∈ B (ρ x) :=
        fun x ↦ (mem_minorModelSupp_iff.mp x.property).choose_spec
    have hρ_eq : ∀ {x : S} {u : W}, x.val ∈ B u → ρ x = u := fun hx ↦ huniq (hρ_mem _) hx
    let s : Setoid S := Setoid.ker ρ
    refine ⟨S, s, (isConnectedSetoid_iff _ _).mpr fun v ↦ ?_, ?_⟩
    · let u := ρ v
      let e : {x : S | s.r x v} ≃ B u :=
        { toFun := fun z ↦ ⟨z.val.val, (show ρ z.val = u from z.property) ▸ hρ_mem z.val⟩
          invFun := fun y ↦ ⟨⟨y.val, mem_minorModelSupp_iff.mpr ⟨u, y.property⟩⟩,
            hρ_eq (x := ⟨y.val, mem_minorModelSupp_iff.mpr ⟨u, y.property⟩⟩) y.property⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      let φ : ((G.induce S).induce {x : S | s.r x v}) ≃g G.induce (B u) :=
        { toEquiv := e, map_rel_iff' := Iff.rfl }
      exact φ.symm.connected_iff.mp (hB.connected u)
    · let rep : W → S := fun u ↦
        ⟨(hB.nonempty u).some, mem_minorModelSupp_iff.mpr ⟨u, (hB.nonempty u).some_mem⟩⟩
      have hρ_rep : ∀ u : W, ρ (rep u) = u := fun u ↦ hρ_eq (hB.nonempty u).some_mem
      let β : W ≃ Quotient s :=
        { toFun := fun u ↦ Quotient.mk s (rep u)
          invFun := Quotient.lift ρ fun _ _ h ↦ h
          left_inv := hρ_rep
          right_inv := fun c ↦ by
            obtain ⟨x, rfl⟩ := Quotient.exists_rep c
            exact Quotient.sound (hρ_rep (ρ x)) }
      refine ⟨{ toEquiv := β, map_rel_iff' := fun {u₁ u₂} ↦ ?_ }⟩
      rw [quotientGraph_adj_iff]
      constructor
      · rintro ⟨hne, x, y, hxy, hx, hy⟩
        have hu_ne : u₁ ≠ u₂ := fun h ↦ hne (congrArg β h)
        have hxu₁ : x.val ∈ B u₁ := ((Quotient.exact hx).trans (hρ_rep u₁)) ▸ hρ_mem x
        have hyu₂ : y.val ∈ B u₂ := ((Quotient.exact hy).trans (hρ_rep u₂)) ▸ hρ_mem y
        exact (hB.adj_iff hu_ne).mpr ⟨x.val, hxu₁, y.val, hyu₂, hxy⟩
      · intro huv
        obtain ⟨x, hx, y, hy, hxy⟩ := (hB.adj_iff huv.ne).mp huv
        refine ⟨β.injective.ne huv.ne,
          ⟨x, mem_minorModelSupp_iff.mpr ⟨u₁, hx⟩⟩,
          ⟨y, mem_minorModelSupp_iff.mpr ⟨u₂, hy⟩⟩, hxy,
          Quotient.sound ((hρ_eq hx).trans (hρ_rep u₁).symm),
          Quotient.sound ((hρ_eq hy).trans (hρ_rep u₂).symm)⟩
  · rintro ⟨S, s, hs, ⟨iso⟩⟩
    have hquot : IsInducedMinor ((G.induce S).quotientGraph s) (G.induce S) := by
      have hm := hs.isMinorModel_preimage
      refine ⟨fun c ↦ Quotient.mk s ⁻¹' {c}, hm.nonempty, hm.connected, hm.2.2.1,
        fun _ _ hne ↦ ⟨fun hadj ↦ hm.exists_adj hadj, ?_⟩⟩
      rintro ⟨x, hx, y, hy, hxy⟩
      exact quotientGraph_adj_iff.mpr ⟨hne, x, y, hxy, hx, hy⟩
    exact (iso.isInducedMinor_congr_left.mpr hquot).trans (isInducedMinor_induce G S)

end InducedMinors

/-! ### 4. Dallard–Milanič–Štorgel Characterization of $K_{2,3}$-Induced-Minor-Free Graphs -/

section K23Characterization

variable {V : Type*} {G : SimpleGraph V}

private lemma exists_triad_in_minSep_of_k23_model [Finite V] {B : (Fin 2 ⊕ Fin 3) → Set V}
    (hB : IsInducedMinorModel (completeBipartiteGraph (Fin 2) (Fin 3)) G B) :
    ∃ (S : Set V) (t : Finset V), G.IsMinimalSeparator S ∧ G.IsNIndepSet 3 t ∧ (t : Set V) ⊆ S := by
  classical
  let X : Set V := minorModelSupp B
  obtain ⟨u₀, hu₀⟩ := hB.nonempty (.inl 0)
  obtain ⟨v₀, hv₀⟩ := hB.nonempty (.inl 1)
  let uX : X := ⟨u₀, mem_minorModelSupp_iff.mpr ⟨.inl 0, hu₀⟩⟩
  let vX : X := ⟨v₀, mem_minorModelSupp_iff.mpr ⟨.inl 1, hv₀⟩⟩
  let S₀ : Set X := {z : X | ∃ j : Fin 3, z.val ∈ B (.inr j)}
  have hsep₀ : (G.induce X).IsVertexSep uX vX S₀ := by
    refine isVertexSep_iff.mpr ⟨fun ⟨j, hj⟩ ↦ Set.disjoint_left.mp
        (hB.disjoint (Sum.inl_ne_inr)) hu₀ hj,
      fun ⟨j, hj⟩ ↦ Set.disjoint_left.mp (hB.disjoint Sum.inl_ne_inr) hv₀ hj, fun p ↦ ?_⟩
    by_contra! hp
    have hstay : ∀ {a b : X} (q : (G.induce X).Walk a b),
        a.val ∈ B (.inl 0) → (∀ z ∈ q.support, z ∉ S₀) → b.val ∈ B (.inl 0) := by
      intro a b q
      induction q with
      | nil => intro ha _; exact ha
      | @cons x y z hxy q' ih =>
        intro hx hq
        obtain ⟨w, hyw⟩ := mem_minorModelSupp_iff.mp y.property
        have hy0 : y.val ∈ B (.inl 0) := by
          rcases w with i | j
          · fin_cases i
            · exact hyw
            · exfalso
              have hK : (completeBipartiteGraph (Fin 2) (Fin 3)).Adj (.inl 0) (.inl 1) :=
                (hB.adj_iff (by decide)).mpr ⟨x.val, hx, y.val, hyw, hxy⟩
              simp at hK
          · exact (hq y (by simp) ⟨j, hyw⟩).elim
        exact ih hy0 fun w hw ↦ hq w (by simp [hw])
    exact Set.disjoint_left.mp (hB.disjoint (by decide : (Sum.inl 0 : Fin 2 ⊕ Fin 3) ≠ .inl 1))
      (hstay p hu₀ hp) hv₀
  obtain ⟨S', hS'S₀, hS'min⟩ := exists_subset_isMinVertexSep (Set.toFinite S₀) hsep₀
  obtain ⟨S, hS'S, -, hSmin⟩ := hS'min.exists_superset_of_induce
  have hmeet : ∀ j : Fin 3, ∃ w : V, w ∈ B (.inr j) ∧ w ∈ S := by
    intro j
    obtain ⟨x₁, hx₁, y₁, hy₁, hxy₁⟩ := (hB.adj_iff (Sum.inl_ne_inr (a := 0) (b := j))).mp (by simp)
    obtain ⟨x₂, hx₂, y₂, hy₂, hxy₂⟩ := (hB.adj_iff (Sum.inl_ne_inr (a := 1) (b := j))).mp (by simp)
    obtain ⟨p₀, hp₀⟩ :=
      reachable_induce_iff.mp ((hB.connected (.inl 0)).preconnected ⟨u₀, hu₀⟩ ⟨x₁, hx₁⟩)
    obtain ⟨pⱼ, hpⱼ⟩ :=
      reachable_induce_iff.mp ((hB.connected (.inr j)).preconnected ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩)
    obtain ⟨p₁, hp₁⟩ :=
      reachable_induce_iff.mp ((hB.connected (.inl 1)).preconnected ⟨x₂, hx₂⟩ ⟨v₀, hv₀⟩)
    let p : G.Walk u₀ v₀ := p₀.append (.cons hxy₁ (pⱼ.append (.cons hxy₂.symm p₁)))
    have hp_mem : ∀ w ∈ p.support, w ∈ B (.inl 0) ∨ w ∈ B (.inr j) ∨ w ∈ B (.inl 1) := by
      intro w hw
      rcases (Walk.mem_support_append_iff p₀ _).mp hw with hw₀ | h1
      · exact Or.inl (hp₀ w hw₀)
      · simp only [Walk.support_cons, List.mem_cons] at h1
        rcases h1 with rfl | h2
        · exact Or.inl hx₁
        · rcases (Walk.mem_support_append_iff pⱼ _).mp h2 with hwj | h3
          · exact Or.inr (Or.inl (hpⱼ w hwj))
          · simp only [Walk.support_cons, List.mem_cons] at h3
            rcases h3 with rfl | hw₁
            · exact Or.inr (Or.inl hy₂)
            · exact Or.inr (Or.inr (hp₁ w hw₁))
    have hpX : ∀ w ∈ p.support, w ∈ X := fun w hw ↦ by
      rcases hp_mem w hw with h0 | hj | h1
      · exact mem_minorModelSupp_iff.mpr ⟨.inl 0, h0⟩
      · exact mem_minorModelSupp_iff.mpr ⟨.inr j, hj⟩
      · exact mem_minorModelSupp_iff.mpr ⟨.inl 1, h1⟩
    obtain ⟨z, hz_sup, hzS'⟩ := hS'min.1.2.2 (p.induce X hpX)
    have hz_p : z.val ∈ p.support :=
      mem_support_of_mem_support_induce (u := uX) (v := vX) hpX hz_sup
    obtain ⟨k, hzk⟩ := hS'S₀ hzS'
    have hkj : k = j := by
      rcases hp_mem z.val hz_p with hz0 | hzj | hz1
      · exact (Set.disjoint_left.mp (hB.disjoint Sum.inl_ne_inr) hz0 hzk).elim
      · by_contra hne
        exact Set.disjoint_left.mp (hB.disjoint fun h ↦ hne (Sum.inr.inj h)) hzk hzj
      · exact (Set.disjoint_left.mp (hB.disjoint Sum.inl_ne_inr) hz1 hzk).elim
    exact ⟨z.val, hkj ▸ hzk, hS'S ⟨z, hzS', rfl⟩⟩
  let f : Fin 3 → V := fun j ↦ (hmeet j).choose
  have hfB : ∀ j : Fin 3, f j ∈ B (.inr j) := fun j ↦ (hmeet j).choose_spec.1
  have hfinj : Function.Injective f := fun j₁ j₂ heq ↦ by
    by_contra hne
    exact Set.disjoint_left.mp (hB.disjoint fun h ↦ hne (Sum.inr.inj h)) (hfB j₁) (heq ▸ hfB j₂)
  let t : Finset V := Finset.univ.image f
  refine ⟨S, t, ⟨u₀, v₀, hSmin⟩, ⟨?_, ?_⟩, ?_⟩
  · intro x hx y hy hxy hadj
    simp only [t, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hx hy
    obtain ⟨j₁, rfl⟩ := hx; obtain ⟨j₂, rfl⟩ := hy
    have hK : (completeBipartiteGraph (Fin 2) (Fin 3)).Adj (.inr j₁) (.inr j₂) :=
      (hB.adj_iff fun h ↦ hxy (congrArg f (Sum.inr.inj h))).mpr ⟨f j₁, hfB j₁, f j₂, hfB j₂, hadj⟩
    simp at hK
  · rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]
  · intro x hx
    simp only [t, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hx
    obtain ⟨j, rfl⟩ := hx
    exact (hmeet j).choose_spec.2

private lemma isInducedMinor_k23_of_triad_in_minSep {S : Set V} (hS : G.IsMinimalSeparator S)
    {t : Finset V} (ht : G.IsNIndepSet 3 t) (htS : (t : Set V) ⊆ S) :
    IsInducedMinor (completeBipartiteGraph (Fin 2) (Fin 3)) G := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hdisj⟩ := isMinimalSeparator_iff_exists_two_isFullComponentOf.mp hS
  have hequiv : Fin 3 ≃ t := (Fintype.equivFinOfCardEq (by simp [ht.card_eq])).symm
  let B : (Fin 2 ⊕ Fin 3) → Set V
    | .inl 0 => C₁
    | .inl 1 => C₂
    | .inr j => {(hequiv j).val}
  refine ⟨B, ?_, ?_, ?_, ?_⟩
  · rintro (i | j)
    · fin_cases i <;> [exact hC₁.nonempty; exact hC₂.nonempty]
    · exact Set.singleton_nonempty _
  · rintro (i | j)
    · fin_cases i <;> [exact hC₁.2.1; exact hC₂.2.1]
    · rw [connected_iff]
      exact ⟨Preconnected.of_subsingleton, ⟨⟨(hequiv j).val, Set.mem_singleton _⟩⟩⟩
  · rintro (i | j) (k | l) hne
    · fin_cases i <;> fin_cases k
      · exact (hne rfl).elim
      · exact hdisj
      · exact hdisj.symm
      · exact (hne rfl).elim
    · fin_cases i
      · exact Set.disjoint_singleton_right.mpr fun hm ↦ hC₁.1 hm (htS (hequiv l).property)
      · exact Set.disjoint_singleton_right.mpr fun hm ↦ hC₂.1 hm (htS (hequiv l).property)
    · fin_cases k
      · exact Set.disjoint_singleton_left.mpr fun hm ↦ hC₁.1 hm (htS (hequiv j).property)
      · exact Set.disjoint_singleton_left.mpr fun hm ↦ hC₂.1 hm (htS (hequiv j).property)
    · exact Set.disjoint_singleton.mpr fun heq ↦
        hne (congrArg Sum.inr (hequiv.injective (Subtype.ext heq)))
  · rintro (i | j) (k | l) hne
    · fin_cases i <;> fin_cases k
      · exact (hne rfl).elim
      · exact ⟨fun h ↦ by simp at h, fun ⟨_, hx, _, hy, hxy⟩ ↦
          (hC₁.2.2.1 hx ⟨hC₂.1 hy, fun h ↦ Set.disjoint_left.mp hdisj h hy⟩ hxy).elim⟩
      · exact ⟨fun h ↦ by simp at h, fun ⟨_, hx, _, hy, hxy⟩ ↦
          (hC₂.2.2.1 hx ⟨hC₁.1 hy, fun h ↦ Set.disjoint_right.mp hdisj h hy⟩ hxy).elim⟩
      · exact (hne rfl).elim
    · fin_cases i
      · obtain ⟨_, x, hx, hxz⟩ := hC₁.2.2.2 (htS (hequiv l).property)
        exact ⟨fun _ ↦ ⟨x, hx, (hequiv l).val, Set.mem_singleton _, hxz⟩, fun _ ↦ by simp⟩
      · obtain ⟨_, x, hx, hxz⟩ := hC₂.2.2.2 (htS (hequiv l).property)
        exact ⟨fun _ ↦ ⟨x, hx, (hequiv l).val, Set.mem_singleton _, hxz⟩, fun _ ↦ by simp⟩
    · fin_cases k
      · obtain ⟨_, x, hx, hxz⟩ := hC₁.2.2.2 (htS (hequiv j).property)
        exact ⟨fun _ ↦ ⟨(hequiv j).val, Set.mem_singleton _, x, hx, hxz.symm⟩, fun _ ↦ by simp⟩
      · obtain ⟨_, x, hx, hxz⟩ := hC₂.2.2.2 (htS (hequiv j).property)
        exact ⟨fun _ ↦ ⟨(hequiv j).val, Set.mem_singleton _, x, hx, hxz.symm⟩, fun _ ↦ by simp⟩
    · refine ⟨fun h ↦ by simp at h, fun ⟨x, hx, y, hy, hxy⟩ ↦ ?_⟩
      rw [Set.mem_singleton_iff] at hx hy; subst hx; subst hy
      have hne' : (hequiv j).val ≠ (hequiv l).val := fun h ↦
        hne (congrArg Sum.inr (hequiv.injective (Subtype.ext h)))
      exact (ht.isIndepSet (hequiv j).property (hequiv l).property hne' hxy).elim

/-- Every minimal separator of a finite simple graph `G` is triad-free (contains no independent set
of size `3`) if and only if `G` is $K_{2,3}$-induced-minor-free (Dallard–Milanič–Štorgel). -/
theorem forall_isMinimalSeparator_not_exists_triad_iff_isInducedMinorFree_k23 [Finite V] :
    (∀ S : Set V, G.IsMinimalSeparator S → ∀ t : Finset V, G.IsNIndepSet 3 t → ¬ (t : Set V) ⊆ S) ↔
      G.IsInducedMinorFree (completeBipartiteGraph (Fin 2) (Fin 3)) := by
  rw [isInducedMinorFree_iff]
  refine ⟨fun hnotriad ⟨_, hB⟩ ↦ ?_, fun hfree _ hS _ ht htS ↦
    hfree (isInducedMinor_k23_of_triad_in_minSep hS ht htS)⟩
  obtain ⟨S, t, hS, ht, htS⟩ := exists_triad_in_minSep_of_k23_model hB
  exact hnotriad S hS t ht htS

/-- Independence-number form of the Dallard–Milanič–Štorgel theorem: on a finite vertex type,
every minimal separator `S` of `G` satisfies `(G.induce S).indepNum ≤ 2` if and only if `G` is
$K_{2,3}$-induced-minor-free. -/
theorem forall_isMinimalSeparator_indepNum_le_two_iff_isInducedMinorFree_k23 [Finite V] :
    (∀ S : Set V, G.IsMinimalSeparator S → (G.induce S).indepNum ≤ 2) ↔
      G.IsInducedMinorFree (completeBipartiteGraph (Fin 2) (Fin 3)) := by
  classical
  rw [← forall_isMinimalSeparator_not_exists_triad_iff_isInducedMinorFree_k23]
  refine forall_congr' fun S ↦ imp_congr_right fun _ ↦ ⟨fun hle t ht htS ↦ ?_, fun hnotriad ↦ ?_⟩
  · let emb : {x // x ∈ t} ↪ S :=
      ⟨fun x ↦ ⟨x.val, htS x.property⟩, fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : S → V) h)⟩
    let tS : Finset S := t.attach.map emb
    have htS_indep : (G.induce S).IsIndepSet (tS : Set S) := by
      intro x hx y hy hxy hadj
      simp only [tS, emb, Finset.coe_map, Set.mem_image, Finset.mem_coe, Finset.mem_attach,
        true_and, Subtype.exists] at hx hy
      obtain ⟨a, ha, rfl⟩ := hx; obtain ⟨b, hb, rfl⟩ := hy
      exact ht.isIndepSet ha hb (fun h ↦ hxy (Subtype.ext h)) hadj
    have hcard : tS.card = 3 := by simpa [tS] using ht.card_eq
    have hle' := htS_indep.card_le_indepNum
    omega
  · by_contra hgt
    obtain ⟨s, hs⟩ := (G.induce S).exists_isNIndepSet_indepNum
    have h3le : 3 ≤ s.card := by have := hs.card_eq; omega
    obtain ⟨s₃, hs₃_sub, hs₃_card⟩ := Finset.exists_subset_card_eq h3le
    let t : Finset V := s₃.map ⟨Subtype.val, Subtype.val_injective⟩
    have ht_indep : G.IsIndepSet (t : Set V) := by
      intro x hx y hy hxy hadj
      simp only [t, Finset.coe_map, Set.mem_image, Finset.mem_coe] at hx hy
      obtain ⟨a, ha, rfl⟩ := hx; obtain ⟨b, hb, rfl⟩ := hy
      exact hs.isIndepSet (hs₃_sub ha) (hs₃_sub hb) (fun h ↦ hxy (congrArg Subtype.val h)) hadj
    have ht_sub : (t : Set V) ⊆ S := by
      rintro x hx; simp only [t, Finset.coe_map, Set.mem_image, Finset.mem_coe] at hx
      obtain ⟨a, -, rfl⟩ := hx; exact a.property
    exact hnotriad t ⟨ht_indep, by simpa [t] using hs₃_card⟩ ht_sub

end K23Characterization

/-! ### 5. Nontrivial Separation Witnesses -/

section Witnesses

/-- Positive witness on `Fin 3`: `{1}` is a minimal separator of the `3`-vertex path `P₃`. -/
theorem isMinimalSeparator_pathGraph_three :
    (pathGraph 3).IsMinimalSeparator ({(1 : Fin 3)} : Set (Fin 3)) := by
  refine isMinimalSeparator_iff_exists_two_isFullComponentOf.mpr ⟨{0}, {2}, ?_, ?_, by simp⟩
  · refine ⟨by simp,
      @Connected.mk _ _ Preconnected.of_subsingleton ⟨⟨0, Set.mem_singleton 0⟩⟩, ?_, ?_⟩
    · intro x hx y ⟨hy1, hy0⟩
      rw [Set.mem_singleton_iff] at hx; subst hx
      fin_cases y <;> [exact (hy0 rfl).elim; exact (hy1 rfl).elim; decide]
    · intro z hz
      rw [Set.mem_singleton_iff] at hz; subst hz
      exact ⟨by decide, 0, Set.mem_singleton 0, by decide⟩
  · refine ⟨by simp,
      @Connected.mk _ _ Preconnected.of_subsingleton ⟨⟨2, Set.mem_singleton 2⟩⟩, ?_, ?_⟩
    · intro x hx y ⟨hy1, hy2⟩
      rw [Set.mem_singleton_iff] at hx; subst hx
      fin_cases y <;> [decide; exact (hy1 rfl).elim; exact (hy2 rfl).elim]
    · intro z hz
      rw [Set.mem_singleton_iff] at hz; subst hz
      exact ⟨by decide, 2, Set.mem_singleton 2, by decide⟩

/-- Negative witness on `Fin 3`: the complete graph `K₃` has no minimal separator. -/
theorem not_isMinimalSeparator_top_fin3 (S : Set (Fin 3)) :
    ¬ (⊤ : SimpleGraph (Fin 3)).IsMinimalSeparator S :=
  fun ⟨u, v, hmin⟩ ↦ hmin.1.not_adj ((top_adj u v).mpr hmin.1.ne)

/-- Positive witness: `K₃` is an induced minor of the `4`-cycle `C₄` (contracting one edge). -/
theorem isInducedMinor_completeGraph_fin3_cycleGraph_four :
    IsInducedMinor (completeGraph (Fin 3)) (cycleGraph 4) := by
  let B : Fin 3 → Set (Fin 4)
    | 0 => {0} | 1 => {1} | 2 => {2, 3}
  refine ⟨B, fun u ↦ by fin_cases u <;> simp [B], fun u ↦ ?_,
    fun u v hne ↦ by fin_cases u <;> fin_cases v <;> simp_all [B, Set.disjoint_left],
    fun u v hne ↦ ?_⟩
  · fin_cases u
    · exact @Connected.mk _ _ Preconnected.of_subsingleton ⟨⟨0, by simp [B]⟩⟩
    · exact @Connected.mk _ _ Preconnected.of_subsingleton ⟨⟨1, by simp [B]⟩⟩
    · rw [connected_iff]
      refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_, ⟨⟨2, by simp [B]⟩⟩⟩
      have hadj : ((cycleGraph 4).induce (B 2)).Adj ⟨2, by simp [B]⟩ ⟨3, by simp [B]⟩ := by decide
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
        first | exact .refl _ | exact hadj.reachable | exact hadj.symm.reachable
  · fin_cases u <;> fin_cases v
    · exact (hne rfl).elim
    · exact ⟨fun _ ↦ ⟨0, by simp [B], 1, by simp [B], by decide⟩, fun _ ↦ by decide⟩
    · exact ⟨fun _ ↦ ⟨0, by simp [B], 3, by simp [B], by decide⟩, fun _ ↦ by decide⟩
    · exact ⟨fun _ ↦ ⟨1, by simp [B], 0, by simp [B], by decide⟩, fun _ ↦ by decide⟩
    · exact (hne rfl).elim
    · exact ⟨fun _ ↦ ⟨1, by simp [B], 2, by simp [B], by decide⟩, fun _ ↦ by decide⟩
    · exact ⟨fun _ ↦ ⟨3, by simp [B], 0, by simp [B], by decide⟩, fun _ ↦ by decide⟩
    · exact ⟨fun _ ↦ ⟨2, by simp [B], 1, by simp [B], by decide⟩, fun _ ↦ by decide⟩
    · exact (hne rfl).elim

/-- Negative witness: `K₃` is not an induced minor of the `3`-vertex path `P₃`. -/
theorem not_isInducedMinor_completeGraph_fin3_pathGraph_three :
    ¬ IsInducedMinor (completeGraph (Fin 3)) (pathGraph 3) := fun h ↦
  not_isStepMinor_completeGraph_fin3_pathGraph_three (isMinor_iff_isStepMinor.mp h.isMinor)

/-- Positive witness: the `4`-cycle `C₄` is $K_{2,3}$-induced-minor-free (indeed has only `4 < 5`
vertices). -/
theorem isInducedMinorFree_k23_cycleGraph_four :
    (cycleGraph 4).IsInducedMinorFree (completeBipartiteGraph (Fin 2) (Fin 3)) := by
  intro h; have hle := h.isMinor.card_le; simp only [Fintype.card_sum, Fintype.card_fin] at hle
  omega

/-- Negative witness: `K_{2,3}` itself is not $K_{2,3}$-induced-minor-free. -/
theorem not_isInducedMinorFree_k23_k23 :
    ¬ (completeBipartiteGraph (Fin 2) (Fin 3)).IsInducedMinorFree
        (completeBipartiteGraph (Fin 2) (Fin 3)) :=
  fun h ↦ h (IsInducedMinor.refl _)

end Witnesses

end SimpleGraph
