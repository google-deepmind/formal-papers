module

public import PaperLib.Combinatorics.GraphFactor.Multigraph
public import TauCeti.Combinatorics.Graph.Connectivity.Component

import PaperLib.Combinatorics.GraphFactor.LovaszBarrier
import Mathlib.Data.Int.Order.Basic
import Mathlib.Tactic.Linarith

/-!
# Lovász's Parity $(g, f)$-Factor Theorem and Tutte's Multigraph $f$-Factor Theorem

This module develops parity-constrained $(g, f)$-factors (`Graph.IsGFParityFactor`,
`Graph.HasGFParityFactor`) on Mathlib's multigraph carrier `Graph α β` (allowing loops and
parallel edges), defines Lovász's deleted-vertex component capacity sum (`Graph.compCapSum`),
odd-component set and count (`Graph.lovaszOddCompSet`, `Graph.lovaszOddCompCount`), integer
margin (`Graph.lovaszMargin`), and global barrier condition (`Graph.SatisfiesLovaszGFCondition`),
and proves necessity (`Graph.HasGFParityFactor.satisfiesLovaszGFCondition`), sufficiency
(`Graph.hasGFParityFactor_of_lovasz`), Lovász's (1972) parity $(g, f)$-factor theorem
(`Graph.hasGFParityFactor_iff_lovasz`), Tutte's (1952) multigraph $f$-factor theorem
(`Graph.hasFFactor_iff_tutte`), even-capacity relaxation bounds, base cases, and
hypothesis-sharpness counterexamples via Tutte's $1$-factor theorem on Lovász's gadget graph
(`PaperLib.Combinatorics.GraphFactor.LovaszBarrier`).

## Main declarations

* `Graph.IsGFParityFactor`, `Graph.HasGFParityFactor`: parity-constrained $(g, f)$-factor
  predicates on `Graph α β`, finite-edge `Graph.degree` characterization, isomorphism invariance
  (`Graph.Iso.isGFParityFactor_restrict_image_iff`, `Graph.Iso.hasGFParityFactor_iff`), exact
  collapse at $g = f$ (`Graph.isGFParityFactor_self_iff`, `Graph.hasGFParityFactor_self_iff`), and
  bridges to `SimpleGraph.IsGFParityFactor` / `SimpleGraph.HasGFParityFactor`
  (`Graph.isGFParityFactor_ofSimpleGraph_iff`, `Graph.hasGFParityFactor_ofSimpleGraph_iff`).
* `Graph.compCapSum`, `Graph.lovaszOddCompSet`, `Graph.lovaszOddCompCount`, `Graph.lovaszMargin`,
  `Graph.SatisfiesLovaszGFCondition`: Lovász's odd-component count $q(S, T)$ and integer margin
  $\gamma(S, T)$ for disjoint vertex subsets $S, T \subseteq V(G)$, together with component-count
  and cross-edge bounds when $f$ is even outside $S \cup T$
  (`Graph.lovaszOddCompCount_le_componentCount`,
  `Graph.lovaszOddCompCount_empty_right_of_even`,
  `Graph.lovaszOddCompCount_le_betweenEdgeCount_of_even`,
  `Graph.lovaszOddCompCount_le_sum_betweenEdgeCount_of_even`,
  `Graph.lovaszOddCompCount_le_sum_degree_of_even`,
  `Graph.betweenEdgeCount_add_lovaszOddCompCount_le_sum_degree_of_even`).
* `Graph.HasGFParityFactor.satisfiesLovaszGFCondition`: necessity of Lovász's barrier inequality
  for any finite multigraph admitting a $(g, f)$-parity factor.
* `Graph.hasGFParityFactor_of_lovasz`, `Graph.hasGFParityFactor_iff_lovasz`: Lovász's (1972)
  parity $(g, f)$-factor characterization on finite multigraphs under $g \le f$ and
  $g \equiv f \pmod{2}$.
* `Graph.hasFFactor_iff_tutte`, `Graph.hasFFactor_of_tutte`: Tutte's (1952) multigraph
  $f$-factor characterization.
* `Graph.hasGFParityFactor_zero_of_even`, `Graph.hasFFactor_self`,
  `Graph.sharpness_lovasz_parity_complete_fin3`, `Graph.sharpness_lovasz_bounds_bouquet`,
  `Graph.not_hasFFactor_one_complete_fin3`: base cases and sharpness witnesses showing that
  neither $g \equiv f \pmod{2}$ nor $g \le f$ can be omitted.

## References

* Mateja Šajna, Andrew Wagner, *$\ell$-covering $k$-hypergraphs are quasi-eulerian*,
  arXiv:2101.11165 (2021) (source licensed under CC BY 4.0).
-/

public section

open Set Function
open scoped Graph Sym2

universe u v u' v'

namespace Graph

/-! ### Private Combinatorial and Subgraph Helpers -/

section Helpers

variable {α : Type u} {β : Type v} {α' : Type u'} {β' : Type v'}

private theorem ncard_biUnion_finset {ι γ : Type*} (s : Finset ι) (f : ι → Set γ)
    (hdisj : (s : Set ι).PairwiseDisjoint f) (hfin : ∀ i ∈ s, (f i).Finite) :
    (⋃ i ∈ s, f i).ncard = ∑ i ∈ s, (f i).ncard := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have hfa : (f a).Finite := hfin a (Finset.mem_insert_self a s)
    have hfs : (⋃ i ∈ s, f i).Finite :=
      s.finite_toSet.biUnion fun i hi ↦ hfin i (Finset.mem_insert_of_mem hi)
    have hd : Disjoint (f a) (⋃ i ∈ s, f i) := by
      rw [Set.disjoint_iUnion₂_right]
      intro i hi
      exact hdisj (Finset.mem_coe.mpr (Finset.mem_insert_self a s))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hi)) (fun h ↦ ha (h ▸ hi))
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha, Set.ncard_union_eq hd hfa hfs,
      ih (hdisj.subset (by simp)) (fun i hi ↦ hfin i (Finset.mem_insert_of_mem hi))]

private theorem eq_restrict_edgeSet_of_isSpanningSubgraph {G F : Graph α β} (h : F ≤s G) :
    G.restrict E(F) = F :=
  (Compatible.of_le_le restrict_le h.le).ext h.vertexSet_eq.symm
    (by rw [edgeSet_restrict, inter_eq_right.mpr h.le.edgeSet_mono])

private theorem finite_incidenceSet_of_isGFFactor {G F : Graph α β} {g f : V(G) → ℕ}
    (h : G.IsGFFactor g f F) (v : V(G)) : (F.incidenceSet v.val).Finite :=
  (F.finite_incidenceSet_iff_eDegree_lt_top v.val).mpr
    (((isGFFactor_iff.mp h).2 v).2.trans_lt (ENat.natCast_lt_top (f v)))

private theorem cast_degree_eq_of_isGFFactor {G F : Graph α β} {g f : V(G) → ℕ}
    (h : G.IsGFFactor g f F) (v : V(G)) : (F.degree v.val : ℕ∞) = F.eDegree v.val :=
  F.cast_degree_eq (finite_incidenceSet_of_isGFFactor h v)

private def Iso.restrictIso {G : Graph α β} {H : Graph α' β'} (Φ : G.Iso H) (E₀ : Set β) :
    (G.restrict E₀).Iso (H.restrict (Φ.mapEdgeSet E₀)) where
  vertexEquiv := Φ.vertexEquiv
  edgeEquiv :=
    { toFun e :=
        ⟨Φ.edgeEquiv ⟨e.val, e.property.1⟩, (Φ.edgeEquiv ⟨e.val, e.property.1⟩).property, by
          rw [Φ.mem_mapEdgeSet_iff]
          simpa only [Equiv.symm_apply_apply] using e.property.2⟩
      invFun e' :=
        ⟨Φ.edgeEquiv.symm ⟨e'.val, e'.property.1⟩,
            (Φ.edgeEquiv.symm ⟨e'.val, e'.property.1⟩).property,
          (Φ.mem_mapEdgeSet_iff E₀ ⟨e'.val, e'.property.1⟩).mp e'.property.2⟩
      left_inv e := by ext; simp
      right_inv e' := by ext; simp }
  map_isLink_iff e x y := by
    simp only [restrict_isLink]
    refine ⟨fun hl ↦ ⟨e.property.2, (Φ.map_isLink_iff ⟨e.val, e.property.1⟩ x y).mp hl.2⟩,
      fun hl ↦ ⟨(Φ.mem_mapEdgeSet_iff E₀ (Φ.edgeEquiv ⟨e.val, e.property.1⟩)).mpr
        (by simpa only [Equiv.symm_apply_apply] using hl.1),
        (Φ.map_isLink_iff ⟨e.val, e.property.1⟩ x y).mpr hl.2⟩⟩

private theorem sum_modEq_two {ι : Type*} (s : Finset ι) {a b : ι → ℕ}
    (h : ∀ i ∈ s, a i ≡ b i [MOD 2]) : (∑ i ∈ s, a i) ≡ (∑ i ∈ s, b i) [MOD 2] := by
  classical
  induction s using Finset.induction with
  | empty => rfl
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    exact (h x (Finset.mem_insert_self x s)).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private theorem incidenceSet_inter_edgeSet_of_le {G F : Graph α β} (hFG : F ≤ G) (x : α) :
    G.incidenceSet x ∩ E(F) = F.incidenceSet x := by
  ext e
  simp only [mem_inter_iff, mem_incidenceSet]
  refine ⟨fun ⟨⟨y, hG⟩, heF⟩ ↦ ?_, fun hF ↦ ⟨hF.mono hFG, hF.edge_mem⟩⟩
  obtain ⟨u, w, hF⟩ := (F.edge_mem_iff_exists_isLink e).mp heF
  rcases G.eq_or_eq_of_isLink_of_isLink hG (hF.mono hFG) with rfl | rfl
  · exact ⟨w, hF⟩
  · exact ⟨u, hF.symm⟩

private theorem loopSet_inter_edgeSet_of_le {G F : Graph α β} (hFG : F ≤ G) (x : α) :
    G.loopSet x ∩ E(F) = F.loopSet x := by
  ext e
  simp only [mem_inter_iff, mem_loopSet, IsLoopAt]
  refine ⟨fun ⟨hG, heF⟩ ↦ ?_, fun hF ↦ ⟨hF.mono hFG, hF.edge_mem⟩⟩
  obtain ⟨u, w, hF⟩ := (F.edge_mem_iff_exists_isLink e).mp heF
  have hu : u = x := by
    rcases G.eq_or_eq_of_isLink_of_isLink (hF.mono hFG) hG with h | h <;> exact h
  have hw : w = x := by
    rcases G.eq_or_eq_of_isLink_of_isLink (hF.symm.mono hFG) hG with h | h <;> exact h
  subst hu; subst hw; exact hF

private theorem degree_deleteEdges_add_degree_of_le {G F : Graph α β} [Finite E(G)]
    (hFG : F ≤ G) (x : α) : (G.deleteEdges E(F)).degree x + F.degree x = G.degree x := by
  have hfinG : (G.incidenceSet x).Finite := G.finite_incidenceSet x
  have hfinF : (F.incidenceSet x).Finite :=
    hfinG.subset fun _ he ↦ he.mono hFG
  have h := G.degree_deleteEdges_add_ncard_inter E(F) hfinG
  rw [incidenceSet_inter_edgeSet_of_le hFG x, loopSet_inter_edgeSet_of_le hFG x] at h
  rw [F.degree_eq_ncard_add_ncard hfinF]
  omega

private theorem betweenEdgeCount_add_deleteEdges_of_le {G F : Graph α β} [Finite E(G)]
    (hFG : F ≤ G) (A B : Set α) :
    F.betweenEdgeCount A B + (G.deleteEdges E(F)).betweenEdgeCount A B =
      G.betweenEdgeCount A B := by
  have hdisj : Disjoint (F.betweenEdgeSet A B) ((G.deleteEdges E(F)).betweenEdgeSet A B) :=
    Set.disjoint_left.mpr fun e heF heK ↦ by
      have hmemF : e ∈ E(F) := F.betweenEdgeSet_subset_edgeSet A B heF
      obtain ⟨_, _, _, _, hK⟩ := ((G.deleteEdges E(F)).mem_betweenEdgeSet_iff A B e).mp heK
      rw [deleteEdges_isLink] at hK
      exact hK.2 hmemF
  have hunion :
      F.betweenEdgeSet A B ∪ (G.deleteEdges E(F)).betweenEdgeSet A B = G.betweenEdgeSet A B := by
    ext e
    refine ⟨fun h ↦ h.elim (fun he ↦ betweenEdgeSet_mono hFG Subset.rfl Subset.rfl he)
        (fun he ↦ betweenEdgeSet_mono deleteEdges_le Subset.rfl Subset.rfl he), fun heG ↦ ?_⟩
    obtain ⟨a, ha, b, hb, hG⟩ := (G.mem_betweenEdgeSet_iff A B e).mp heG
    by_cases heF : e ∈ E(F)
    · refine .inl ((F.mem_betweenEdgeSet_iff A B e).mpr ⟨a, ha, b, hb, ?_⟩)
      obtain ⟨u, w, hF⟩ := (F.edge_mem_iff_exists_isLink e).mp heF
      have hFG_uw := hF.mono hFG
      rcases G.eq_or_eq_of_isLink_of_isLink hG hFG_uw with h1 | h1
      · subst h1
        rcases G.eq_or_eq_of_isLink_of_isLink hG.symm hFG_uw.symm with h2 | h2
        · subst h2; exact hF
        · subst h2
          rcases G.eq_or_eq_of_isLink_of_isLink hFG_uw.symm hG with h3 | h3 <;>
            (subst h3; exact hF)
      · subst h1
        rcases G.eq_or_eq_of_isLink_of_isLink hG.symm hFG_uw with h2 | h2
        · subst h2; exact hF.symm
        · subst h2
          rcases G.eq_or_eq_of_isLink_of_isLink hFG_uw hG with h3 | h3 <;>
            (subst h3; exact hF)
    · refine .inr (((G.deleteEdges E(F)).mem_betweenEdgeSet_iff A B e).mpr ⟨a, ha, b, hb, ?_⟩)
      rw [deleteEdges_isLink]
      exact ⟨hG, heF⟩
  have hfinF : (F.betweenEdgeSet A B).Finite :=
    (G.finite_betweenEdgeSet A B).subset (betweenEdgeSet_mono hFG Subset.rfl Subset.rfl)
  have hfinK : ((G.deleteEdges E(F)).betweenEdgeSet A B).Finite :=
    (G.finite_betweenEdgeSet A B).subset (betweenEdgeSet_mono deleteEdges_le Subset.rfl Subset.rfl)
  rw [betweenEdgeCount_def, betweenEdgeCount_def, betweenEdgeCount_def, ← hunion,
    Set.ncard_union_eq hdisj hfinF hfinK]

private theorem disjoint_betweenEdgeSet_left (H : Graph α β) {A₁ A₂ B : Set α}
    (hA : Disjoint A₁ A₂) (h₁ : Disjoint A₁ B) :
    Disjoint (H.betweenEdgeSet A₁ B) (H.betweenEdgeSet A₂ B) :=
  Set.disjoint_left.mpr fun e he₁ he₂ ↦ by
    obtain ⟨a₁, ha₁, _, _, hl₁⟩ := (H.mem_betweenEdgeSet_iff A₁ B e).mp he₁
    obtain ⟨a₂, ha₂, b₂, hb₂, hl₂⟩ := (H.mem_betweenEdgeSet_iff A₂ B e).mp he₂
    rcases H.eq_or_eq_of_isLink_of_isLink hl₁ hl₂ with rfl | rfl
    · exact Set.disjoint_left.mp hA ha₁ ha₂
    · exact Set.disjoint_left.mp h₁ ha₁ hb₂

private theorem disjoint_betweenEdgeSet_right (H : Graph α β) {A B₁ B₂ : Set α}
    (hB : Disjoint B₁ B₂) (h₁ : Disjoint B₁ A) :
    Disjoint (H.betweenEdgeSet A B₁) (H.betweenEdgeSet A B₂) := by
  rw [betweenEdgeSet_symm H A B₁, betweenEdgeSet_symm H A B₂]
  exact disjoint_betweenEdgeSet_left H hB h₁

private theorem betweenEdgeCount_singleton_add_le_degree {H : Graph α β} [Finite E(H)]
    (x : α) {A B : Set α} (hAB : Disjoint A B) (hxA : x ∉ A) :
    H.betweenEdgeCount {x} A + H.betweenEdgeCount {x} B ≤ H.degree x := by
  have hdisj : Disjoint (H.betweenEdgeSet {x} A) (H.betweenEdgeSet {x} B) :=
    disjoint_betweenEdgeSet_right H hAB (Set.disjoint_singleton_right.mpr hxA)
  have hsub : H.betweenEdgeSet {x} A ∪ H.betweenEdgeSet {x} B ⊆ H.incidenceSet x := by
    rintro e (heA | heB)
    · obtain ⟨y, rfl, z, -, hl⟩ := (H.mem_betweenEdgeSet_iff {x} A e).mp heA
      exact ⟨z, hl⟩
    · obtain ⟨y, rfl, z, -, hl⟩ := (H.mem_betweenEdgeSet_iff {x} B e).mp heB
      exact ⟨z, hl⟩
  have hle : (H.betweenEdgeSet {x} A ∪ H.betweenEdgeSet {x} B).ncard ≤
      (H.incidenceSet x).ncard :=
    Set.ncard_le_ncard hsub (H.finite_incidenceSet x)
  rw [betweenEdgeCount_def, betweenEdgeCount_def,
    ← Set.ncard_union_eq hdisj (H.finite_betweenEdgeSet _ _) (H.finite_betweenEdgeSet _ _),
    H.degree_eq_ncard_add_ncard_of_finite x]
  omega

private theorem betweenEdgeCount_image_eq_sum {G H : Graph α β} [Finite E(H)]
    (S : Finset V(G)) {B : Set α} (hSB : Disjoint (Subtype.val '' (S : Set V(G))) B) :
    H.betweenEdgeCount (Subtype.val '' (S : Set V(G))) B =
      ∑ x ∈ S, H.betweenEdgeCount {x.val} B := by
  have hunion : H.betweenEdgeSet (Subtype.val '' (S : Set V(G))) B =
      ⋃ x ∈ S, H.betweenEdgeSet {x.val} B := by
    ext e
    simp only [mem_betweenEdgeSet_iff, mem_image, Finset.mem_coe, exists_exists_and_eq_and,
      mem_iUnion, mem_singleton_iff, exists_eq_left]
    exact ⟨fun ⟨x, hx, y, hy, hl⟩ ↦ ⟨x, hx, y, hy, hl⟩,
      fun ⟨x, hx, y, hy, hl⟩ ↦ ⟨x, hx, y, hy, hl⟩⟩
  have hdisj : (S : Set V(G)).PairwiseDisjoint fun x ↦ H.betweenEdgeSet {x.val} B :=
    fun x hx y _ hxy ↦ disjoint_betweenEdgeSet_left H
      (Set.disjoint_singleton.mpr fun h ↦ hxy (Subtype.ext h))
      (Set.disjoint_singleton_left.mpr fun hB ↦
        Set.disjoint_left.mp hSB ⟨x, hx, rfl⟩ hB)
  rw [betweenEdgeCount_def, hunion,
    ncard_biUnion_finset S _ hdisj (fun x _ ↦ H.finite_betweenEdgeSet _ _)]
  exact Finset.sum_congr rfl fun x _ ↦ (H.betweenEdgeCount_def _ _).symm

private theorem betweenEdgeCount_add_le_sum_degree {G H : Graph α β} [Finite E(H)]
    (S : Finset V(G)) {A B : Set α} (hAB : Disjoint A B)
    (hSA : Disjoint (Subtype.val '' (S : Set V(G))) A)
    (hSB : Disjoint (Subtype.val '' (S : Set V(G))) B) :
    H.betweenEdgeCount (Subtype.val '' (S : Set V(G))) A +
      H.betweenEdgeCount (Subtype.val '' (S : Set V(G))) B ≤ ∑ x ∈ S, H.degree x.val := by
  rw [betweenEdgeCount_image_eq_sum S hSA, betweenEdgeCount_image_eq_sum S hSB,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x hx ↦ betweenEdgeCount_singleton_add_le_degree x.val hAB ?_
  exact fun hxA ↦ Set.disjoint_left.mp hSA ⟨x, Finset.mem_coe.mpr hx, rfl⟩ hxA

private theorem sum_comp_betweenEdgeCount_le {G H : Graph α β} [Finite E(H)]
    {U B : Set α} (hWB : Disjoint (V(G) \ U) B)
    (𝒞 : Finset (G.deleteVerts U).ConnectedComponent) :
    ∑ C ∈ 𝒞, H.betweenEdgeCount V(C.val) B ≤ H.betweenEdgeCount (V(G) \ U) B := by
  have hsubC (C : (G.deleteVerts U).ConnectedComponent) : V(C.val) ⊆ V(G) \ U := by
    have hle := C.property.le.vertexSet_mono
    rwa [vertexSet_deleteVerts] at hle
  have hdisj : (𝒞 : Set (G.deleteVerts U).ConnectedComponent).PairwiseDisjoint
      fun C ↦ H.betweenEdgeSet V(C.val) B :=
    fun C₁ _ C₂ _ hne ↦ disjoint_betweenEdgeSet_left H
      (Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ hne (ConnectedComponent.eq_of_mem_of_mem hx₁ hx₂))
      (hWB.mono_left (hsubC C₁))
  have hsub : (⋃ C ∈ 𝒞, H.betweenEdgeSet V(C.val) B) ⊆ H.betweenEdgeSet (V(G) \ U) B := by
    rintro e he
    obtain ⟨C, -, heC⟩ := mem_iUnion₂.mp he
    exact betweenEdgeSet_mono le_rfl (hsubC C) Subset.rfl heC
  have hle := Set.ncard_le_ncard hsub (H.finite_betweenEdgeSet _ _)
  rw [ncard_biUnion_finset 𝒞 _ hdisj (fun _ _ ↦ H.finite_betweenEdgeSet _ _),
    ← betweenEdgeCount_def] at hle
  rwa [Finset.sum_congr rfl fun C _ ↦ (H.betweenEdgeCount_def _ _).symm] at hle

end Helpers

/-! ### Parity `(g, f)`-Factor Predicates on Multigraphs -/

section ParityFactors

variable {α : Type u} {β : Type v} {α' : Type u'} {β' : Type v'}

/-- A spanning subgraph `F ≤s G` is a **`(g, f)`-parity factor** of a multigraph `G` if `F` is a
`(g, f)`-factor of `G` and every actual vertex `v : V(G)` satisfies `F.degree v.1 ≡ f v [MOD 2]`
and `g v ≡ f v [MOD 2]`. Because `G.IsGFFactor g f F` bounds `F.eDegree v.1 ≤ (f v : ℕ∞) < ⊤`,
`(F.incidenceSet v.1).Finite` holds automatically even when `E(G)` is infinite, so `F.degree v.1`
is always the exact valency of `v.1` in `F`. -/
def IsGFParityFactor (G : Graph α β) (g f : V(G) → ℕ) (F : Graph α β) : Prop :=
  G.IsGFFactor g f F ∧ ∀ v : V(G), F.degree v.val ≡ f v [MOD 2] ∧ g v ≡ f v [MOD 2]

/-- Unfolding characterization of `Graph.IsGFParityFactor`. -/
theorem isGFParityFactor_def (G : Graph α β) (g f : V(G) → ℕ) (F : Graph α β) :
    G.IsGFParityFactor g f F =
      (G.IsGFFactor g f F ∧ ∀ v : V(G), F.degree v.val ≡ f v [MOD 2] ∧ g v ≡ f v [MOD 2]) := (rfl)

/-- Logical characterization of `Graph.IsGFParityFactor`. -/
theorem isGFParityFactor_iff {G : Graph α β} {g f : V(G) → ℕ} {F : Graph α β} :
    G.IsGFParityFactor g f F ↔
      G.IsGFFactor g f F ∧ ∀ v : V(G), F.degree v.val ≡ f v [MOD 2] ∧ g v ≡ f v [MOD 2] := Iff.rfl

/-- Every `(g, f)`-parity factor of `G` is a `(g, f)`-factor of `G`. -/
theorem IsGFParityFactor.isGFFactor {G : Graph α β} {g f : V(G) → ℕ} {F : Graph α β}
    (h : G.IsGFParityFactor g f F) : G.IsGFFactor g f F := h.1

/-- Every `(g, f)`-parity factor of `G` is a spanning subgraph of `G`. -/
theorem IsGFParityFactor.isSpanningSubgraph {G : Graph α β} {g f : V(G) → ℕ} {F : Graph α β}
    (h : G.IsGFParityFactor g f F) : F ≤s G := h.1.isSpanningSubgraph

/-- Every `(g, f)`-parity factor of `G` is a subgraph of `G`. -/
theorem IsGFParityFactor.le {G : Graph α β} {g f : V(G) → ℕ} {F : Graph α β}
    (h : G.IsGFParityFactor g f F) : F ≤ G := h.1.le

/-- Every actual vertex `v : V(G)` has finite `F`-incidence set in any `(g, f)`-parity factor `F`,
without assuming `[Finite E(G)]`. -/
theorem IsGFParityFactor.finite_incidenceSet {G : Graph α β} {g f : V(G) → ℕ} {F : Graph α β}
    (h : G.IsGFParityFactor g f F) (v : V(G)) : (F.incidenceSet v.val).Finite :=
  finite_incidenceSet_of_isGFFactor h.1 v

/-- In any `(g, f)`-parity factor `F`, `(F.degree v.1 : ℕ∞) = F.eDegree v.1` at every `v : V(G)`. -/
theorem IsGFParityFactor.cast_degree_eq {G : Graph α β} {g f : V(G) → ℕ} {F : Graph α β}
    (h : G.IsGFParityFactor g f F) (v : V(G)) : (F.degree v.val : ℕ∞) = F.eDegree v.val :=
  cast_degree_eq_of_isGFFactor h.1 v

/-- Lower `Graph.degree` bound for a `(g, f)`-parity factor (valid without `[Finite E(G)]`). -/
theorem IsGFParityFactor.degree_ge {G : Graph α β} {g f : V(G) → ℕ} {F : Graph α β}
    (h : G.IsGFParityFactor g f F) (v : V(G)) : g v ≤ F.degree v.val :=
  Nat.cast_le.mp (((isGFFactor_iff.mp h.1).2 v).1.trans_eq (h.cast_degree_eq v).symm)

/-- Upper `Graph.degree` bound for a `(g, f)`-parity factor (valid without `[Finite E(G)]`). -/
theorem IsGFParityFactor.degree_le {G : Graph α β} {g f : V(G) → ℕ} {F : Graph α β}
    (h : G.IsGFParityFactor g f F) (v : V(G)) : F.degree v.val ≤ f v :=
  Nat.cast_le.mp ((h.cast_degree_eq v).trans_le ((isGFFactor_iff.mp h.1).2 v).2)

/-- Existence of a `(g, f)`-parity factor forces `g v ≤ f v` at every `v : V(G)`. -/
theorem IsGFParityFactor.le_bounds {G : Graph α β} {g f : V(G) → ℕ} {F : Graph α β}
    (h : G.IsGFParityFactor g f F) (v : V(G)) : g v ≤ f v :=
  h.1.le_bounds v

/-- Upper-bound parity congruence `F.degree v.1 ≡ f v [MOD 2]` for a `(g, f)`-parity factor. -/
theorem IsGFParityFactor.degree_modEq_right {G : Graph α β} {g f : V(G) → ℕ} {F : Graph α β}
    (h : G.IsGFParityFactor g f F) (v : V(G)) : F.degree v.val ≡ f v [MOD 2] :=
  (h.2 v).1

/-- Capacity parity congruence `g v ≡ f v [MOD 2]` for a `(g, f)`-parity factor. -/
theorem IsGFParityFactor.bounds_modEq {G : Graph α β} {g f : V(G) → ℕ} {F : Graph α β}
    (h : G.IsGFParityFactor g f F) (v : V(G)) : g v ≡ f v [MOD 2] :=
  (h.2 v).2

/-- Lower-bound parity congruence `F.degree v.1 ≡ g v [MOD 2]` for a `(g, f)`-parity factor. -/
theorem IsGFParityFactor.degree_modEq_left {G : Graph α β} {g f : V(G) → ℕ} {F : Graph α β}
    (h : G.IsGFParityFactor g f F) (v : V(G)) : F.degree v.val ≡ g v [MOD 2] :=
  (h.degree_modEq_right v).trans (h.bounds_modEq v).symm

/-- Natural-number `Graph.degree` characterization of `Graph.IsGFParityFactor` when `E(G)` is
finite. -/
theorem isGFParityFactor_iff_degree {G : Graph α β} [Finite E(G)] {g f : V(G) → ℕ}
    {F : Graph α β} :
    G.IsGFParityFactor g f F ↔
      F ≤s G ∧ ∀ v : V(G), g v ≤ F.degree v.val ∧ F.degree v.val ≤ f v ∧
        F.degree v.val ≡ f v [MOD 2] ∧ g v ≡ f v [MOD 2] := by
  rw [isGFParityFactor_iff, isGFFactor_iff_degree]
  exact ⟨fun ⟨⟨hFG, hb⟩, hp⟩ ↦ ⟨hFG, fun v ↦ ⟨(hb v).1, (hb v).2, (hp v).1, (hp v).2⟩⟩,
    fun ⟨hFG, h⟩ ↦ ⟨⟨hFG, fun v ↦ ⟨(h v).1, (h v).2.1⟩⟩, fun v ↦ ⟨(h v).2.2.1, (h v).2.2.2⟩⟩⟩

/-- Widening `[g, f]` to `[g', f']` with matching parities preserves `Graph.IsGFParityFactor`. -/
theorem IsGFParityFactor.mono_bounds {G : Graph α β} {g f g' f' : V(G) → ℕ} {F : Graph α β}
    (h : G.IsGFParityFactor g f F) (hg : ∀ v, g' v ≤ g v) (hf : ∀ v, f v ≤ f' v)
    (hpf : ∀ v, f v ≡ f' v [MOD 2]) (hpg' : ∀ v, g' v ≡ f' v [MOD 2]) :
    G.IsGFParityFactor g' f' F :=
  ⟨h.1.mono_bounds hg hf, fun v ↦ ⟨(h.degree_modEq_right v).trans (hpf v), hpg' v⟩⟩

/-- Every `(g, f)`-parity factor of a spanning subgraph `G ≤s G'` is also a `(g', f')`-parity
factor of the spanning supergraph `G'` for the same vertex capacities. -/
theorem IsGFParityFactor.of_isSpanningSubgraph {G G' F : Graph α β} {g' f' : V(G') → ℕ}
    (hGG' : G ≤s G')
    (hF : G.IsGFParityFactor (fun v ↦ g' ⟨v.val, hGG'.vertexSet_eq ▸ v.property⟩)
      (fun v ↦ f' ⟨v.val, hGG'.vertexSet_eq ▸ v.property⟩) F) :
    G'.IsGFParityFactor g' f' F :=
  ⟨hF.1.of_isSpanningSubgraph hGG', fun w ↦ by
    simpa only [Subtype.coe_eta] using hF.2 ⟨w.val, hGG'.vertexSet_eq.symm ▸ w.property⟩⟩

/-- A multigraph `G` **has a `(g, f)`-parity factor** if there exists a spanning subgraph `F`
satisfying `G.IsGFParityFactor g f F`. -/
def HasGFParityFactor (G : Graph α β) (g f : V(G) → ℕ) : Prop :=
  ∃ F : Graph α β, G.IsGFParityFactor g f F

/-- Unfolding characterization of `Graph.HasGFParityFactor`. -/
theorem hasGFParityFactor_def (G : Graph α β) (g f : V(G) → ℕ) :
    G.HasGFParityFactor g f = ∃ F : Graph α β, G.IsGFParityFactor g f F := (rfl)

/-- Logical characterization of `Graph.HasGFParityFactor`. -/
theorem hasGFParityFactor_iff {G : Graph α β} {g f : V(G) → ℕ} :
    G.HasGFParityFactor g f ↔ ∃ F : Graph α β, G.IsGFParityFactor g f F := Iff.rfl

/-- `G.HasGFParityFactor g f` is equivalent to the existence of an edge subset `E₀ ⊆ E(G)` whose
edge restriction `G.restrict E₀` is a `(g, f)`-parity factor of `G`. -/
theorem hasGFParityFactor_iff_exists_restrict {G : Graph α β} {g f : V(G) → ℕ} :
    G.HasGFParityFactor g f ↔ ∃ E₀ ⊆ E(G), G.IsGFParityFactor g f (G.restrict E₀) := by
  constructor
  · rintro ⟨F, hF⟩
    refine ⟨E(F), hF.le.edgeSet_mono, ?_⟩
    rwa [eq_restrict_edgeSet_of_isSpanningSubgraph hF.isSpanningSubgraph]
  · rintro ⟨E₀, -, hE₀⟩
    exact ⟨G.restrict E₀, hE₀⟩

/-- Every multigraph admitting a `(g, f)`-parity factor admits a `(g, f)`-factor. -/
theorem HasGFParityFactor.hasGFFactor {G : Graph α β} {g f : V(G) → ℕ}
    (h : G.HasGFParityFactor g f) : G.HasGFFactor g f :=
  let ⟨F, hF⟩ := h; hasGFFactor_iff.mpr ⟨F, hF.isGFFactor⟩

/-- Existence of a `(g, f)`-parity factor forces `g v ≤ f v` at every `v : V(G)`. -/
theorem HasGFParityFactor.le_bounds {G : Graph α β} {g f : V(G) → ℕ}
    (h : G.HasGFParityFactor g f) (v : V(G)) : g v ≤ f v :=
  let ⟨_, hF⟩ := h; hF.le_bounds v

/-- Existence of a `(g, f)`-parity factor forces `g v ≡ f v [MOD 2]` at every `v : V(G)`. -/
theorem HasGFParityFactor.bounds_modEq {G : Graph α β} {g f : V(G) → ℕ}
    (h : G.HasGFParityFactor g f) (v : V(G)) : g v ≡ f v [MOD 2] :=
  let ⟨_, hF⟩ := h; hF.bounds_modEq v

/-- Widening `[g, f]` to `[g', f']` with matching parities preserves `Graph.HasGFParityFactor`. -/
theorem HasGFParityFactor.mono_bounds {G : Graph α β} {g f g' f' : V(G) → ℕ}
    (h : G.HasGFParityFactor g f) (hg : ∀ v, g' v ≤ g v) (hf : ∀ v, f v ≤ f' v)
    (hpf : ∀ v, f v ≡ f' v [MOD 2]) (hpg' : ∀ v, g' v ≡ f' v [MOD 2]) :
    G.HasGFParityFactor g' f' :=
  let ⟨F, hF⟩ := h; ⟨F, hF.mono_bounds hg hf hpf hpg'⟩

/-- Existence of a `(g, f)`-parity factor is monotone along a spanning-subgraph inclusion
`G ≤s G'`. -/
theorem HasGFParityFactor.of_isSpanningSubgraph {G G' : Graph α β} {g' f' : V(G') → ℕ}
    (hGG' : G ≤s G')
    (hG : G.HasGFParityFactor (fun v ↦ g' ⟨v.val, hGG'.vertexSet_eq ▸ v.property⟩)
      (fun v ↦ f' ⟨v.val, hGG'.vertexSet_eq ▸ v.property⟩)) :
    G'.HasGFParityFactor g' f' :=
  let ⟨F, hF⟩ := hG; ⟨F, hF.of_isSpanningSubgraph hGG'⟩

private theorem Iso.isGFParityFactor_restrict_mapEdgeSet_imp {G : Graph α β} {H : Graph α' β'}
    (Φ : G.Iso H) {g f : V(G) → ℕ} {E₀ : Set β}
    (hF : G.IsGFParityFactor g f (G.restrict E₀)) :
    H.IsGFParityFactor (g ∘ Φ.symm.vertexEquiv) (f ∘ Φ.symm.vertexEquiv)
      (H.restrict (Φ.mapEdgeSet E₀)) := by
  have hGF : H.IsGFFactor (g ∘ Φ.symm.vertexEquiv) (f ∘ Φ.symm.vertexEquiv)
      (H.restrict (Φ.mapEdgeSet E₀)) := by
    rw [Φ.mapEdgeSet_eq_image]
    exact Φ.isGFFactor_restrict_image_iff.mp hF.1
  refine ⟨hGF, fun w ↦ ?_⟩
  let Φ₀ := Φ.restrictIso E₀
  have hw : (w : α') = (Φ₀.vertexEquiv (Φ.symm.vertexEquiv w) : α') :=
    congrArg Subtype.val (Φ.vertexEquiv_apply_symm_vertexEquiv w).symm
  rw [hw, Φ₀.degree_eq (Φ.symm.vertexEquiv w)]
  exact hF.2 (Φ.symm.vertexEquiv w)

/-- Multigraph isomorphisms preserve and reflect `(g, f)`-parity factors on edge restrictions via
the edge-set image `Subtype.val '' (Φ.edgeEquiv '' {e : E(G) | e.1 ∈ E₀})`. -/
theorem Iso.isGFParityFactor_restrict_image_iff {G : Graph α β} {H : Graph α' β'} (Φ : G.Iso H)
    {g f : V(G) → ℕ} {E₀ : Set β} :
    G.IsGFParityFactor g f (G.restrict E₀) ↔
      H.IsGFParityFactor (g ∘ Φ.symm.vertexEquiv) (f ∘ Φ.symm.vertexEquiv)
        (H.restrict (Subtype.val '' (Φ.edgeEquiv '' {e : E(G) | e.val ∈ E₀}))) := by
  rw [← Φ.mapEdgeSet_eq_image]
  refine ⟨Φ.isGFParityFactor_restrict_mapEdgeSet_imp, fun h ↦ ?_⟩
  have h' := Φ.symm.isGFParityFactor_restrict_mapEdgeSet_imp h
  rw [Iso.symm_symm, ← Iso.mapEdgeSet_trans, Iso.self_trans_symm, Iso.mapEdgeSet_refl] at h'
  have hrest : G.restrict (E₀ ∩ E(G)) = G.restrict E₀ :=
    (Compatible.of_le_le restrict_le restrict_le).ext rfl
      (by rw [edgeSet_restrict, edgeSet_restrict, inter_comm E₀ E(G), ← inter_assoc, inter_self])
  have hg : (g ∘ Φ.symm.vertexEquiv) ∘ Φ.vertexEquiv = g :=
    funext fun v ↦ congrArg g (Φ.symm_vertexEquiv_apply_vertexEquiv v)
  have hf : (f ∘ Φ.symm.vertexEquiv) ∘ Φ.vertexEquiv = f :=
    funext fun v ↦ congrArg f (Φ.symm_vertexEquiv_apply_vertexEquiv v)
  rwa [hrest, hg, hf] at h'

private theorem Iso.hasGFParityFactor_imp {G : Graph α β} {H : Graph α' β'} (Φ : G.Iso H)
    {g f : V(G) → ℕ} (h : G.HasGFParityFactor g f) :
    H.HasGFParityFactor (g ∘ Φ.symm.vertexEquiv) (f ∘ Φ.symm.vertexEquiv) := by
  obtain ⟨E₀, -, hF⟩ := hasGFParityFactor_iff_exists_restrict.mp h
  exact hasGFParityFactor_iff_exists_restrict.mpr
    ⟨Φ.mapEdgeSet E₀, Φ.mapEdgeSet_subset_edgeSet E₀,
      Φ.isGFParityFactor_restrict_mapEdgeSet_imp hF⟩

/-- Multigraph isomorphisms preserve and reflect `Graph.HasGFParityFactor`. -/
theorem Iso.hasGFParityFactor_iff {G : Graph α β} {H : Graph α' β'} (Φ : G.Iso H)
    {g f : V(G) → ℕ} :
    G.HasGFParityFactor g f ↔
      H.HasGFParityFactor (g ∘ Φ.symm.vertexEquiv) (f ∘ Φ.symm.vertexEquiv) := by
  refine ⟨Φ.hasGFParityFactor_imp, fun h ↦ ?_⟩
  have h' := Φ.symm.hasGFParityFactor_imp h
  rw [Iso.symm_symm] at h'
  have hg : (g ∘ Φ.symm.vertexEquiv) ∘ Φ.vertexEquiv = g :=
    funext fun v ↦ congrArg g (Φ.symm_vertexEquiv_apply_vertexEquiv v)
  have hf : (f ∘ Φ.symm.vertexEquiv) ∘ Φ.vertexEquiv = f :=
    funext fun v ↦ congrArg f (Φ.symm_vertexEquiv_apply_vertexEquiv v)
  rwa [hg, hf] at h'

/-- Every `f`-factor of `G` is an `(f, f)`-parity factor of `G`. -/
theorem IsFFactor.isGFParityFactor {G : Graph α β} {f : V(G) → ℕ} {F : Graph α β}
    (h : G.IsFFactor f F) : G.IsGFParityFactor f f F := by
  have hGF : G.IsGFFactor f f F := isFFactor_def G f F ▸ h
  refine ⟨hGF, fun v ↦ ⟨?_, Nat.ModEq.refl (f v)⟩⟩
  have hdeg : F.degree v.val = f v :=
    Nat.cast_injective (R := ℕ∞)
      ((cast_degree_eq_of_isGFFactor hGF v).trans ((isFFactor_iff.mp h).2 v))
  rw [hdeg]

/-- For equal lower and upper capacities `g = f`, `(f, f)`-parity factors coincide with
`f`-factors (even when `E(G)` is infinite). -/
theorem isGFParityFactor_self_iff {G : Graph α β} {f : V(G) → ℕ} {F : Graph α β} :
    G.IsGFParityFactor f f F ↔ G.IsFFactor f F :=
  ⟨fun h ↦ (isFFactor_def G f F).symm ▸ h.1, IsFFactor.isGFParityFactor⟩

/-- Existence of an `(f, f)`-parity factor is equivalent to existence of an `f`-factor. -/
theorem hasGFParityFactor_self_iff {G : Graph α β} {f : V(G) → ℕ} :
    G.HasGFParityFactor f f ↔ G.HasFFactor f := by
  simp only [hasGFParityFactor_iff, isGFParityFactor_self_iff, hasFFactor_iff]

/-- On a locally finite simple graph `H`, `Graph.ofSimpleGraph F` is a multigraph `(g, f)`-parity
factor of `Graph.ofSimpleGraph H` if and only if `F` is a simple-graph `(g, f)`-parity factor of
`H`. -/
theorem isGFParityFactor_ofSimpleGraph_iff {V : Type u} (H : SimpleGraph V) [H.LocallyFinite]
    (g f : V → ℕ) (F : SimpleGraph V) :
    (Graph.ofSimpleGraph H).IsGFParityFactor (fun v ↦ g v.val) (fun v ↦ f v.val)
        (Graph.ofSimpleGraph F) ↔
      F.IsGFParityFactor g f H := by
  classical
  rw [isGFParityFactor_iff, ← H.isGFFactor_iff_ofSimpleGraph_of_locallyFinite g f F,
    SimpleGraph.isGFParityFactor_iff, SimpleGraph.isGFFactor_iff]
  refine ⟨fun ⟨⟨hFH, hb⟩, hp⟩ ↦ ⟨hFH, fun v ↦ ?_⟩, fun ⟨hFH, h⟩ ↦ ⟨⟨hFH, fun v ↦ ?_⟩, fun v ↦ ?_⟩⟩
  · have hv := hp ⟨v, Set.mem_univ v⟩
    have hdeg : (Graph.ofSimpleGraph F).degree v = (F.neighborSet v).ncard := by
      rw [degree_eq_incidenceCount, incidenceCount_def, incidenceSet_ofSimpleGraph,
        ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
      exact Nat.card_congr (F.incidenceSetEquivNeighborSet v)
    rw [hdeg] at hv
    exact ⟨(hb v).1, (hb v).2, hv.1.trans hv.2.symm, hv.2⟩
  · exact ⟨(h v).1, (h v).2.1⟩
  · have hv := h v.val
    have hdeg : (Graph.ofSimpleGraph F).degree v.val = (F.neighborSet v.val).ncard := by
      rw [degree_eq_incidenceCount, incidenceCount_def, incidenceSet_ofSimpleGraph,
        ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
      exact Nat.card_congr (F.incidenceSetEquivNeighborSet v.val)
    rw [hdeg]
    exact ⟨hv.2.2.1.trans hv.2.2.2, hv.2.2.2⟩

/-- For a locally finite simple graph `H`, `Graph.ofSimpleGraph H` has a multigraph
`(g, f)`-parity factor if and only if `H` has a simple-graph `(g, f)`-parity factor. -/
theorem hasGFParityFactor_ofSimpleGraph_iff {V : Type u} (H : SimpleGraph V) [H.LocallyFinite]
    (g f : V → ℕ) :
    (Graph.ofSimpleGraph H).HasGFParityFactor (fun v ↦ g v.val) (fun v ↦ f v.val) ↔
      H.HasGFParityFactor g f := by
  rw [hasGFParityFactor_iff, SimpleGraph.hasGFParityFactor_iff]
  constructor
  · rintro ⟨F', hF'⟩
    let D : Set (Sym2 V) := E(Graph.ofSimpleGraph H) \ E(F')
    have hF'_eq : F' = Graph.ofSimpleGraph (H.deleteEdges D) := by
      rw [← eq_restrict_edgeSet_of_isSpanningSubgraph hF'.isSpanningSubgraph,
        restrict_eq_deleteEdges, ofSimpleGraph_deleteEdges]
    rw [hF'_eq] at hF'
    exact ⟨H.deleteEdges D, (isGFParityFactor_ofSimpleGraph_iff H g f (H.deleteEdges D)).mp hF'⟩
  · rintro ⟨F, hF⟩
    exact ⟨Graph.ofSimpleGraph F, (isGFParityFactor_ofSimpleGraph_iff H g f F).mpr hF⟩

end ParityFactors

/-! ### Lovász Odd-Component Count and Margin on Multigraphs -/

section LovaszMargin

variable {α : Type u} {β : Type v}

/-- Sum of upper vertex capacities `f v` over the vertices `v : V(G)` lying in a connected
component `C` of `G.deleteVerts U` (returning `0` if that component vertex set is infinite). -/
noncomputable def compCapSum (G : Graph α β) (f : V(G) → ℕ) (U : Set α)
    (C : (G.deleteVerts U).ConnectedComponent) : ℕ := by
  classical
  exact if h : {v : V(G) | v.val ∈ V(C.val)}.Finite then ∑ v ∈ h.toFinset, f v else 0

/-- Unfolding characterization of `Graph.compCapSum`. -/
theorem compCapSum_def (G : Graph α β) (f : V(G) → ℕ) (U : Set α)
    (C : (G.deleteVerts U).ConnectedComponent) :
    G.compCapSum f U C = by
      classical
      exact if h : {v : V(G) | v.val ∈ V(C.val)}.Finite then ∑ v ∈ h.toFinset, f v else 0 := (rfl)

/-- When `{v : V(G) | v.1 ∈ V(C.1)}` is finite, `G.compCapSum f U C` equals the `Finset` sum of
`f` over `h.toFinset`. -/
theorem compCapSum_eq_sum_toFinset {G : Graph α β} (f : V(G) → ℕ) (U : Set α)
    (C : (G.deleteVerts U).ConnectedComponent)
    (h : {v : V(G) | v.val ∈ V(C.val)}.Finite) :
    G.compCapSum f U C = ∑ v ∈ h.toFinset, f v := by
  classical
  simp only [compCapSum_def, h, ↓reduceDIte]

/-- Under `[Fintype V(G)]`, `G.compCapSum f U C` equals the sum of `f v` over the filtered
`Finset` `{v ∈ Finset.univ | v.1 ∈ V(C.1)}`. -/
theorem compCapSum_eq_sum_filter (G : Graph α β) [Fintype V(G)] (f : V(G) → ℕ) (U : Set α)
    (C : (G.deleteVerts U).ConnectedComponent) [DecidablePred (· ∈ V(C.val))] :
    G.compCapSum f U C = ∑ v ∈ Finset.univ.filter (fun v : V(G) ↦ v.val ∈ V(C.val)), f v := by
  have h : {v : V(G) | v.val ∈ V(C.val)}.Finite := Set.toFinite _
  rw [compCapSum_eq_sum_toFinset f U C h]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext v
  simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_filter, Finset.mem_univ,
    true_and]

/-- If `f v` is even for every vertex `v : V(G)` in `C`, then `G.compCapSum f U C` is even. -/
theorem even_compCapSum_of_forall_even {G : Graph α β} (f : V(G) → ℕ) (U : Set α)
    (C : (G.deleteVerts U).ConnectedComponent)
    (hf : ∀ v : V(G), v.val ∈ V(C.val) → Even (f v)) :
    Even (G.compCapSum f U C) := by
  classical
  rw [compCapSum_def]
  split_ifs with h
  · have hmem : ∀ v ∈ h.toFinset, Even (f v) := fun v hv ↦ hf v (h.mem_toFinset.mp hv)
    revert hmem
    induction h.toFinset using Finset.induction with
    | empty => intro _; exact Even.zero
    | insert a s ha ih =>
      intro hmem
      rw [Finset.sum_insert ha]
      exact (hmem a (Finset.mem_insert_self a s)).add
        (ih fun v hv ↦ hmem v (Finset.mem_insert_of_mem hv))
  · exact Even.zero

/-- The set of **Lovász odd components** of `G - (S ∪ T)` with respect to `(f, T)`: connected
components `C` of `G.deleteVerts (Subtype.val '' S ∪ Subtype.val '' T)` for which
`(∑_{x ∈ V(C)} f(x)) + e_G(V(C), T)` is odd. -/
def lovaszOddCompSet (G : Graph α β) (f : V(G) → ℕ) (S T : Finset V(G)) :
    Set (G.deleteVerts
      (Subtype.val '' (S : Set V(G)) ∪ Subtype.val '' (T : Set V(G)))).ConnectedComponent :=
  {C | Odd (G.compCapSum f
      (Subtype.val '' (S : Set V(G)) ∪ Subtype.val '' (T : Set V(G))) C +
    G.betweenEdgeCount V(C.val) (Subtype.val '' (T : Set V(G))))}

/-- Unfolding characterization of `Graph.lovaszOddCompSet`. -/
theorem lovaszOddCompSet_def (G : Graph α β) (f : V(G) → ℕ) (S T : Finset V(G)) :
    G.lovaszOddCompSet f S T =
      {C | Odd (G.compCapSum f
          (Subtype.val '' (S : Set V(G)) ∪ Subtype.val '' (T : Set V(G))) C +
        G.betweenEdgeCount V(C.val) (Subtype.val '' (T : Set V(G))))} := (rfl)

/-- Membership characterization for `Graph.lovaszOddCompSet`. -/
@[simp, grind =]
theorem mem_lovaszOddCompSet_iff {G : Graph α β} {f : V(G) → ℕ} {S T : Finset V(G)}
    {C : (G.deleteVerts
      (Subtype.val '' (S : Set V(G)) ∪ Subtype.val '' (T : Set V(G)))).ConnectedComponent} :
    C ∈ G.lovaszOddCompSet f S T ↔
      Odd (G.compCapSum f
          (Subtype.val '' (S : Set V(G)) ∪ Subtype.val '' (T : Set V(G))) C +
        G.betweenEdgeCount V(C.val) (Subtype.val '' (T : Set V(G)))) := Iff.rfl

/-- **Lovász's odd-component count** `q(S, T)`: the cardinality (`Set.ncard`) of
`G.lovaszOddCompSet f S T`. -/
noncomputable def lovaszOddCompCount (G : Graph α β) (f : V(G) → ℕ) (S T : Finset V(G)) : ℕ :=
  (G.lovaszOddCompSet f S T).ncard

/-- Unfolding characterization of `Graph.lovaszOddCompCount`. -/
theorem lovaszOddCompCount_def (G : Graph α β) (f : V(G) → ℕ) (S T : Finset V(G)) :
    G.lovaszOddCompCount f S T = (G.lovaszOddCompSet f S T).ncard := (rfl)

/-- On any finite-vertex multigraph, `G.lovaszOddCompCount f S T` is at most the total number of
connected components of `G - (S ∪ T)`. -/
theorem lovaszOddCompCount_le_componentCount {G : Graph α β} [Finite V(G)]
    (f : V(G) → ℕ) (S T : Finset V(G)) :
    G.lovaszOddCompCount f S T ≤
      (G.deleteVerts
        (Subtype.val '' (S : Set V(G)) ∪ Subtype.val '' (T : Set V(G)))).componentCount := by
  let H := G.deleteVerts (Subtype.val '' (S : Set V(G)) ∪ Subtype.val '' (T : Set V(G)))
  have hfinV : Finite V(H) :=
    (Set.toFinite V(G)).subset (deleteVerts_le.vertexSet_mono) |>.to_subtype
  rw [lovaszOddCompCount_def, componentCount_def, ← Set.ncard_univ]
  exact Set.ncard_le_ncard (subset_univ _) Set.finite_univ

/-- When `f v` is even for every vertex `v ∉ S ∪ T`, a component `C` of `G - (S ∪ T)` belongs to
`G.lovaszOddCompSet f S T` if and only if `G.betweenEdgeCount V(C.1) (Subtype.val '' T)` is odd. -/
theorem mem_lovaszOddCompSet_iff_of_even {G : Graph α β} {f : V(G) → ℕ} {S T : Finset V(G)}
    (hf : ∀ v : V(G), v ∉ S → v ∉ T → Even (f v))
    (C : (G.deleteVerts
      (Subtype.val '' (S : Set V(G)) ∪ Subtype.val '' (T : Set V(G)))).ConnectedComponent) :
    C ∈ G.lovaszOddCompSet f S T ↔
      Odd (G.betweenEdgeCount V(C.val) (Subtype.val '' (T : Set V(G)))) := by
  rw [mem_lovaszOddCompSet_iff]
  have heven : Even (G.compCapSum f
      (Subtype.val '' (S : Set V(G)) ∪ Subtype.val '' (T : Set V(G))) C) := by
    refine even_compCapSum_of_forall_even f _ C fun v hv ↦ ?_
    have hvdel : v.val ∈ V(G.deleteVerts
        (Subtype.val '' (S : Set V(G)) ∪ Subtype.val '' (T : Set V(G)))) :=
      C.property.le.vertexSet_mono hv
    rw [vertexSet_deleteVerts] at hvdel
    exact hf v (fun hvS ↦ hvdel.2 (.inl ⟨v, Finset.mem_coe.mpr hvS, rfl⟩))
      (fun hvT ↦ hvdel.2 (.inr ⟨v, Finset.mem_coe.mpr hvT, rfl⟩))
  obtain ⟨k, hk⟩ := heven
  constructor
  · rintro ⟨m, hm⟩; exact ⟨m - k, by omega⟩
  · rintro ⟨m, hm⟩; exact ⟨k + m, by omega⟩

/-- When `T = ∅` and `f v` is even for every `v ∉ S`, there are zero Lovász odd components:
`G.lovaszOddCompCount f S ∅ = 0`. -/
theorem lovaszOddCompCount_empty_right_of_even {G : Graph α β} {f : V(G) → ℕ}
    {S : Finset V(G)} (hf : ∀ v : V(G), v ∉ S → Even (f v)) :
    G.lovaszOddCompCount f S ∅ = 0 := by
  have hempty : G.lovaszOddCompSet f S ∅ = ∅ := by
    ext C
    rw [mem_lovaszOddCompSet_iff_of_even (fun v hvS _ ↦ hf v hvS) C]
    simp
  rw [lovaszOddCompCount_def, hempty, Set.ncard_empty]

/-- When `f v` is even outside `S ∪ T` on a finite multigraph, each Lovász odd component sends at
least one edge to `T`, so `G.lovaszOddCompCount f S T` is bounded above by the cross-edge count
between `V(G) \ (S ∪ T)` and `T`. -/
theorem lovaszOddCompCount_le_betweenEdgeCount_of_even {G : Graph α β} [Finite V(G)] [Finite E(G)]
    {f : V(G) → ℕ} {S T : Finset V(G)} (hf : ∀ v : V(G), v ∉ S → v ∉ T → Even (f v)) :
    G.lovaszOddCompCount f S T ≤
      G.betweenEdgeCount
        (V(G) \ (Subtype.val '' (S : Set V(G)) ∪ Subtype.val '' (T : Set V(G))))
        (Subtype.val '' (T : Set V(G))) := by
  let U := Subtype.val '' (S : Set V(G)) ∪ Subtype.val '' (T : Set V(G))
  have hfinV : Finite V(G.deleteVerts U) :=
    (Set.toFinite V(G)).subset deleteVerts_le.vertexSet_mono |>.to_subtype
  have hfinOdd : (G.lovaszOddCompSet f S T).Finite := Set.toFinite _
  have hpos : ∀ C ∈ hfinOdd.toFinset,
      1 ≤ G.betweenEdgeCount V(C.val) (Subtype.val '' (T : Set V(G))) := by
    intro C hC
    obtain ⟨k, hk⟩ := (mem_lovaszOddCompSet_iff_of_even hf C).mp (hfinOdd.mem_toFinset.mp hC)
    omega
  have hdisjWT : Disjoint (V(G) \ U) (Subtype.val '' (T : Set V(G))) :=
    Set.disjoint_left.mpr fun _ hx hxT ↦ hx.2 (.inr hxT)
  calc G.lovaszOddCompCount f S T
      = hfinOdd.toFinset.card := by
          rw [lovaszOddCompCount_def, Set.ncard_eq_toFinset_card _ hfinOdd]
    _ = ∑ _ ∈ hfinOdd.toFinset, 1 := by simp
    _ ≤ ∑ C ∈ hfinOdd.toFinset, G.betweenEdgeCount V(C.val) (Subtype.val '' (T : Set V(G))) :=
          Finset.sum_le_sum hpos
    _ ≤ G.betweenEdgeCount (V(G) \ U) (Subtype.val '' (T : Set V(G))) :=
          sum_comp_betweenEdgeCount_le hdisjWT hfinOdd.toFinset

/-- When `f v` is even outside `S ∪ T` on a finite multigraph, `G.lovaszOddCompCount f S T` is at
most `∑ t ∈ T, G.betweenEdgeCount (V(G) \ (S ∪ T)) {t.1}`. -/
theorem lovaszOddCompCount_le_sum_betweenEdgeCount_of_even {G : Graph α β} [Finite V(G)]
    [Finite E(G)] {f : V(G) → ℕ} {S T : Finset V(G)}
    (hf : ∀ v : V(G), v ∉ S → v ∉ T → Even (f v)) :
    G.lovaszOddCompCount f S T ≤
      ∑ t ∈ T, G.betweenEdgeCount
        (V(G) \ (Subtype.val '' (S : Set V(G)) ∪ Subtype.val '' (T : Set V(G)))) {t.val} := by
  let U := Subtype.val '' (S : Set V(G)) ∪ Subtype.val '' (T : Set V(G))
  have hdisj : Disjoint (Subtype.val '' (T : Set V(G))) (V(G) \ U) :=
    Set.disjoint_left.mpr fun _ hxT hxW ↦ hxW.2 (.inr hxT)
  calc G.lovaszOddCompCount f S T
      ≤ G.betweenEdgeCount (V(G) \ U) (Subtype.val '' (T : Set V(G))) :=
          lovaszOddCompCount_le_betweenEdgeCount_of_even hf
    _ = G.betweenEdgeCount (Subtype.val '' (T : Set V(G))) (V(G) \ U) :=
          G.betweenEdgeCount_symm _ _
    _ = ∑ t ∈ T, G.betweenEdgeCount {t.val} (V(G) \ U) :=
          betweenEdgeCount_image_eq_sum T hdisj
    _ = ∑ t ∈ T, G.betweenEdgeCount (V(G) \ U) {t.val} :=
          Finset.sum_congr rfl fun t _ ↦ G.betweenEdgeCount_symm _ _

/-- For disjoint `S, T : Finset V(G)` with `f` even outside `S ∪ T`, the sum of cross-edges
`e_G(S, T)` and `G.lovaszOddCompCount f S T` is at most `∑ t ∈ T, G.degree t.1`. -/
theorem betweenEdgeCount_add_lovaszOddCompCount_le_sum_degree_of_even {G : Graph α β}
    [Finite V(G)] [Finite E(G)] {f : V(G) → ℕ} {S T : Finset V(G)} (hST : Disjoint S T)
    (hf : ∀ v : V(G), v ∉ S → v ∉ T → Even (f v)) :
    G.betweenEdgeCount (Subtype.val '' (S : Set V(G))) (Subtype.val '' (T : Set V(G))) +
      G.lovaszOddCompCount f S T ≤ ∑ t ∈ T, G.degree t.val := by
  let S' := Subtype.val '' (S : Set V(G))
  let T' := Subtype.val '' (T : Set V(G))
  let W := V(G) \ (S' ∪ T')
  have hSW : Disjoint S' W := Set.disjoint_left.mpr fun _ hxS hxW ↦ hxW.2 (.inl hxS)
  have hTS : Disjoint T' S' :=
    (Set.disjoint_image_iff Subtype.val_injective).mpr (Finset.disjoint_coe.mpr hST.symm)
  have hTW : Disjoint T' W := Set.disjoint_left.mpr fun _ hxT hxW ↦ hxW.2 (.inr hxT)
  have h1 := lovaszOddCompCount_le_betweenEdgeCount_of_even hf
  have h2 := betweenEdgeCount_add_le_sum_degree (G := G) (H := G) T hSW hTS hTW
  rw [G.betweenEdgeCount_symm T' S', G.betweenEdgeCount_symm T' W] at h2
  exact (Nat.add_le_add_left h1 _).trans h2

/-- When `f v` is even outside `S ∪ T` on a finite multigraph, `G.lovaszOddCompCount f S T` is at
most `∑ t ∈ T, G.degree t.1`. -/
theorem lovaszOddCompCount_le_sum_degree_of_even {G : Graph α β} [Finite V(G)] [Finite E(G)]
    {f : V(G) → ℕ} {S T : Finset V(G)} (hf : ∀ v : V(G), v ∉ S → v ∉ T → Even (f v)) :
    G.lovaszOddCompCount f S T ≤ ∑ t ∈ T, G.degree t.val := by
  let U := Subtype.val '' (S : Set V(G)) ∪ Subtype.val '' (T : Set V(G))
  calc G.lovaszOddCompCount f S T
      ≤ ∑ t ∈ T, G.betweenEdgeCount (V(G) \ U) {t.val} :=
          lovaszOddCompCount_le_sum_betweenEdgeCount_of_even hf
    _ ≤ ∑ t ∈ T, G.degree t.val := by
          refine Finset.sum_le_sum fun t ht ↦ ?_
          rw [G.betweenEdgeCount_symm]
          have h := betweenEdgeCount_singleton_add_le_degree (H := G) t.val
            (disjoint_empty (V(G) \ U)) (fun htW ↦ htW.2 (.inr ⟨t, Finset.mem_coe.mpr ht, rfl⟩))
          rwa [betweenEdgeCount_empty_right, add_zero] at h

/-- **Lovász's integer margin** `γ(S, T)` for `(g, f)`-parity factors at `(S, T)`:
`(∑_{x ∈ S} f(x)) + (∑_{x ∈ T} (d_G(x) - g(x))) - e_G(S, T) - q(S, T)`. -/
noncomputable def lovaszMargin (G : Graph α β) (g f : V(G) → ℕ) (S T : Finset V(G)) : ℤ :=
  (∑ x ∈ S, (f x : ℤ)) + (∑ x ∈ T, ((G.degree x.val : ℤ) - (g x : ℤ))) -
    (G.betweenEdgeCount (Subtype.val '' (S : Set V(G))) (Subtype.val '' (T : Set V(G))) : ℤ) -
    (G.lovaszOddCompCount f S T : ℤ)

/-- Unfolding characterization of `Graph.lovaszMargin`. -/
theorem lovaszMargin_def (G : Graph α β) (g f : V(G) → ℕ) (S T : Finset V(G)) :
    G.lovaszMargin g f S T =
      (∑ x ∈ S, (f x : ℤ)) + (∑ x ∈ T, ((G.degree x.val : ℤ) - (g x : ℤ))) -
        (G.betweenEdgeCount (Subtype.val '' (S : Set V(G))) (Subtype.val '' (T : Set V(G))) : ℤ) -
        (G.lovaszOddCompCount f S T : ℤ) := (rfl)

/-- At `S = ∅` and `T = ∅`, `G.lovaszMargin g f ∅ ∅ = -(G.lovaszOddCompCount f ∅ ∅ : ℤ)`. -/
@[simp]
theorem lovaszMargin_empty_empty (G : Graph α β) (g f : V(G) → ℕ) :
    G.lovaszMargin g f ∅ ∅ = -(G.lovaszOddCompCount f ∅ ∅ : ℤ) := by
  simp [lovaszMargin_def]

/-- `Graph.lovaszMargin` is antitone in the lower capacity `g` on `T`. -/
theorem lovaszMargin_anti_left {G : Graph α β} {g g' : V(G) → ℕ} (f : V(G) → ℕ)
    {S T : Finset V(G)} (hg : ∀ x ∈ T, g' x ≤ g x) :
    G.lovaszMargin g f S T ≤ G.lovaszMargin g' f S T := by
  rw [lovaszMargin_def, lovaszMargin_def]
  have hsum : ∑ x ∈ T, ((G.degree x.val : ℤ) - (g x : ℤ)) ≤
      ∑ x ∈ T, ((G.degree x.val : ℤ) - (g' x : ℤ)) :=
    Finset.sum_le_sum fun x hx ↦ sub_le_sub_left (Int.ofNat_le.mpr (hg x hx)) _
  linarith

/-- **Lovász's `(g, f)`-parity factor condition**: every pair of disjoint vertex subsets
`S, T : Finset V(G)` satisfies `0 ≤ G.lovaszMargin g f S T`. -/
def SatisfiesLovaszGFCondition (G : Graph α β) (g f : V(G) → ℕ) : Prop :=
  ∀ S T : Finset V(G), Disjoint S T → 0 ≤ G.lovaszMargin g f S T

/-- Unfolding characterization of `Graph.SatisfiesLovaszGFCondition`. -/
theorem satisfiesLovaszGFCondition_def (G : Graph α β) (g f : V(G) → ℕ) :
    G.SatisfiesLovaszGFCondition g f =
      (∀ S T : Finset V(G), Disjoint S T → 0 ≤ G.lovaszMargin g f S T) := (rfl)

/-- Logical characterization of `Graph.SatisfiesLovaszGFCondition`. -/
theorem satisfiesLovaszGFCondition_iff {G : Graph α β} {g f : V(G) → ℕ} :
    G.SatisfiesLovaszGFCondition g f ↔
      ∀ S T : Finset V(G), Disjoint S T → 0 ≤ G.lovaszMargin g f S T := Iff.rfl

/-- Decreasing the lower capacity `g` pointwise preserves `Graph.SatisfiesLovaszGFCondition`. -/
theorem SatisfiesLovaszGFCondition.anti_left {G : Graph α β} {g g' f : V(G) → ℕ}
    (h : G.SatisfiesLovaszGFCondition g f) (hg : ∀ v, g' v ≤ g v) :
    G.SatisfiesLovaszGFCondition g' f :=
  fun S T hST ↦ (h S T hST).trans (lovaszMargin_anti_left f fun x _ ↦ hg x)

end LovaszMargin

/-! ### Necessity of Lovász's Condition -/

section Necessity

variable {α : Type u} {β : Type v}

private theorem edgeCut_comp_eq_union_betweenEdgeSet {G F : Graph α β} (hFG : F ≤ G)
    {S T : Finset V(G)}
    (C : (G.deleteVerts
      (Subtype.val '' (S : Set V(G)) ∪ Subtype.val '' (T : Set V(G)))).ConnectedComponent) :
    F.edgeCut V(C.val) =
      F.betweenEdgeSet V(C.val) (Subtype.val '' (S : Set V(G))) ∪
        F.betweenEdgeSet V(C.val) (Subtype.val '' (T : Set V(G))) := by
  let S' := Subtype.val '' (S : Set V(G))
  let T' := Subtype.val '' (T : Set V(G))
  let U := S' ∪ T'
  have hVC : V(C.val) ⊆ V(G) \ U := by
    have hle := C.property.le.vertexSet_mono
    rwa [vertexSet_deleteVerts] at hle
  ext e
  constructor
  · intro he
    obtain ⟨u, w, hlF, huC, hwC⟩ := mem_edgeCut_iff.mp he
    have hlG : G.IsLink e u w := hlF.mono hFG
    have hwU : w ∈ U := by
      by_contra hwNotU
      have hdel : (G.deleteVerts U).IsLink e u w :=
        (deleteVerts_isLink G U).mpr ⟨hlG, (hVC huC).2, hwNotU⟩
      exact hwC ((C.property.isClosedSubgraph.mem_iff_of_isLink hdel).mp huC)
    exact hwU.elim
      (fun hwS ↦ .inl ((F.mem_betweenEdgeSet_iff _ _ e).mpr ⟨u, huC, w, hwS, hlF⟩))
      (fun hwT ↦ .inr ((F.mem_betweenEdgeSet_iff _ _ e).mpr ⟨u, huC, w, hwT, hlF⟩))
  · rintro (heS | heT)
    · obtain ⟨u, huC, w, hwS, hlF⟩ := (F.mem_betweenEdgeSet_iff _ _ e).mp heS
      exact mem_edgeCut_iff.mpr ⟨u, w, hlF, huC, fun hwC ↦ (hVC hwC).2 (.inl hwS)⟩
    · obtain ⟨u, huC, w, hwT, hlF⟩ := (F.mem_betweenEdgeSet_iff _ _ e).mp heT
      exact mem_edgeCut_iff.mpr ⟨u, w, hlF, huC, fun hwC ↦ (hVC hwC).2 (.inr hwT)⟩

private theorem one_le_betweenEdgeCount_of_mem_lovaszOddCompSet {G F : Graph α β}
    [Finite V(G)] [Finite E(G)] {g f : V(G) → ℕ} (hF : G.IsGFParityFactor g f F)
    {S T : Finset V(G)} (hST : Disjoint S T)
    {C : (G.deleteVerts
      (Subtype.val '' (S : Set V(G)) ∪ Subtype.val '' (T : Set V(G)))).ConnectedComponent}
    (hC : C ∈ G.lovaszOddCompSet f S T) :
    1 ≤ F.betweenEdgeCount V(C.val) (Subtype.val '' (S : Set V(G))) +
      (G.deleteEdges E(F)).betweenEdgeCount V(C.val) (Subtype.val '' (T : Set V(G))) := by
  let S' := Subtype.val '' (S : Set V(G))
  let T' := Subtype.val '' (T : Set V(G))
  let U := S' ∪ T'
  let K := G.deleteEdges E(F)
  have hfinF : Finite E(F) :=
    (Set.toFinite E(G)).subset hF.le.edgeSet_mono |>.to_subtype
  have hVC_del : V(C.val) ⊆ V(G) \ U := by
    have hle := C.property.le.vertexSet_mono
    rwa [vertexSet_deleteVerts] at hle
  have hVC_G : V(C.val) ⊆ V(G) := fun x hx ↦ (hVC_del hx).1
  have hVC_F : V(C.val) ⊆ V(F) := hF.isSpanningSubgraph.vertexSet_eq.symm ▸ hVC_G
  have hfinVC : V(C.val).Finite := (Set.toFinite V(G)).subset hVC_G
  have hfinSub : {v : V(G) | v.val ∈ V(C.val)}.Finite := Set.toFinite _
  have hsum_deg : ∑ v ∈ hfinSub.toFinset, F.degree v.val = ∑ x ∈ hfinVC.toFinset, F.degree x :=
    Finset.sum_bij (fun v _ ↦ v.val)
      (fun v hv ↦ hfinVC.mem_toFinset.mpr (hfinSub.mem_toFinset.mp hv))
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun x hx ↦ ⟨⟨x, hVC_G (hfinVC.mem_toFinset.mp hx)⟩,
        hfinSub.mem_toFinset.mpr (hfinVC.mem_toFinset.mp hx), rfl⟩)
      (fun _ _ ↦ rfl)
  have hmod_cap : G.compCapSum f U C ≡ ∑ x ∈ hfinVC.toFinset, F.degree x [MOD 2] := by
    rw [compCapSum_eq_sum_toFinset f U C hfinSub, ← hsum_deg]
    exact (sum_modEq_two hfinSub.toFinset fun v _ ↦ hF.degree_modEq_right v).symm
  have hshake := F.sum_degree_toFinset_eq_two_mul_ncard_induce_add_ncard_edgeCut hVC_F hfinVC
  have hST' : Disjoint S' T' :=
    (Set.disjoint_image_iff Subtype.val_injective).mpr (Finset.disjoint_coe.mpr hST)
  have hCS' : Disjoint S' V(C.val) :=
      Set.disjoint_left.mpr fun _ hxS hxC ↦ (hVC_del hxC).2 (.inl hxS)
  have hdisj_cut : Disjoint (F.betweenEdgeSet V(C.val) S') (F.betweenEdgeSet V(C.val) T') :=
    disjoint_betweenEdgeSet_right F hST' hCS'
  have hcut_card : (F.edgeCut V(C.val)).ncard =
      F.betweenEdgeCount V(C.val) S' + F.betweenEdgeCount V(C.val) T' := by
    rw [edgeCut_comp_eq_union_betweenEdgeSet hF.le C,
      Set.ncard_union_eq hdisj_cut (F.finite_betweenEdgeSet _ _) (F.finite_betweenEdgeSet _ _),
      ← betweenEdgeCount_def, ← betweenEdgeCount_def]
  have hsplitT : F.betweenEdgeCount V(C.val) T' + K.betweenEdgeCount V(C.val) T' =
      G.betweenEdgeCount V(C.val) T' :=
    betweenEdgeCount_add_deleteEdges_of_le hF.le V(C.val) T'
  obtain ⟨m, hm⟩ := mem_lovaszOddCompSet_iff.mp hC
  have hmod2 : (G.compCapSum f U C) % 2 = (∑ x ∈ hfinVC.toFinset, F.degree x) % 2 := hmod_cap
  rw [hcut_card] at hshake
  change G.compCapSum f U C + G.betweenEdgeCount V(C.val) T' = 2 * m + 1 at hm
  change 1 ≤ F.betweenEdgeCount V(C.val) S' + K.betweenEdgeCount V(C.val) T'
  omega

/-- **Necessity of Lovász's `(g, f)`-parity factor condition**: if a finite multigraph `G` admits
a `(g, f)`-parity factor, then `0 ≤ G.lovaszMargin g f S T` for every pair of disjoint vertex
subsets `S, T : Finset V(G)`. -/
theorem HasGFParityFactor.satisfiesLovaszGFCondition {G : Graph α β} [Finite V(G)] [Finite E(G)]
    {g f : V(G) → ℕ} (h : G.HasGFParityFactor g f) :
    G.SatisfiesLovaszGFCondition g f := by
  obtain ⟨F, hF⟩ := h
  intro S T hST
  let S' := Subtype.val '' (S : Set V(G))
  let T' := Subtype.val '' (T : Set V(G))
  let U := S' ∪ T'
  let W := V(G) \ U
  let K := G.deleteEdges E(F)
  have hfinF : Finite E(F) :=
    (Set.toFinite E(G)).subset hF.le.edgeSet_mono |>.to_subtype
  have hfinK : Finite E(K) :=
    (Set.toFinite E(G)).subset deleteEdges_le.edgeSet_mono |>.to_subtype
  have hfinDel : Finite V(G.deleteVerts U) :=
    (Set.toFinite V(G)).subset deleteVerts_le.vertexSet_mono |>.to_subtype
  have hST' : Disjoint S' T' :=
    (Set.disjoint_image_iff Subtype.val_injective).mpr (Finset.disjoint_coe.mpr hST)
  have hSW : Disjoint S' W := Set.disjoint_left.mpr fun _ hxS hxW ↦ hxW.2 (.inl hxS)
  have hTW : Disjoint T' W := Set.disjoint_left.mpr fun _ hxT hxW ↦ hxW.2 (.inr hxT)
  have hS_bound : F.betweenEdgeCount S' W + F.betweenEdgeCount S' T' ≤ ∑ x ∈ S, f x :=
    (betweenEdgeCount_add_le_sum_degree (G := G) (H := F) S hTW.symm hSW hST').trans
      (Finset.sum_le_sum fun x _ ↦ hF.degree_le x)
  have hT_deg : K.betweenEdgeCount T' W + K.betweenEdgeCount T' S' ≤ ∑ y ∈ T, K.degree y.val :=
    betweenEdgeCount_add_le_sum_degree (G := G) (H := K) T hSW.symm hTW hST'.symm
  have hT_int : ((K.betweenEdgeCount T' W + K.betweenEdgeCount T' S' : ℕ) : ℤ) ≤
      ∑ y ∈ T, ((G.degree y.val : ℤ) - (g y : ℤ)) := by
    refine (Int.ofNat_le.mpr hT_deg).trans ?_
    push_cast
    refine Finset.sum_le_sum fun y _ ↦ ?_
    have hdeg_y : K.degree y.val + F.degree y.val = G.degree y.val :=
      degree_deleteEdges_add_degree_of_le hF.le y.val
    have hg_y := hF.degree_ge y
    omega
  have hfinOdd : (G.lovaszOddCompSet f S T).Finite := Set.toFinite _
  have hodd_bound : G.lovaszOddCompCount f S T ≤
      F.betweenEdgeCount S' W + K.betweenEdgeCount T' W := by
    calc G.lovaszOddCompCount f S T
        = hfinOdd.toFinset.card := by
            rw [lovaszOddCompCount_def, Set.ncard_eq_toFinset_card _ hfinOdd]
      _ = ∑ _ ∈ hfinOdd.toFinset, 1 := by simp
      _ ≤ ∑ C ∈ hfinOdd.toFinset,
            (F.betweenEdgeCount V(C.val) S' + K.betweenEdgeCount V(C.val) T') :=
            Finset.sum_le_sum fun C hC ↦
              one_le_betweenEdgeCount_of_mem_lovaszOddCompSet hF hST (hfinOdd.mem_toFinset.mp hC)
      _ = (∑ C ∈ hfinOdd.toFinset, F.betweenEdgeCount V(C.val) S') +
            (∑ C ∈ hfinOdd.toFinset, K.betweenEdgeCount V(C.val) T') := Finset.sum_add_distrib
      _ ≤ F.betweenEdgeCount W S' + K.betweenEdgeCount W T' :=
            Nat.add_le_add (sum_comp_betweenEdgeCount_le hSW.symm hfinOdd.toFinset)
              (sum_comp_betweenEdgeCount_le hTW.symm hfinOdd.toFinset)
      _ = F.betweenEdgeCount S' W + K.betweenEdgeCount T' W := by
            rw [F.betweenEdgeCount_symm W S', K.betweenEdgeCount_symm W T']
  have hsplitST : F.betweenEdgeCount S' T' + K.betweenEdgeCount T' S' =
      G.betweenEdgeCount S' T' := by
    rw [K.betweenEdgeCount_symm T' S']
    exact betweenEdgeCount_add_deleteEdges_of_le hF.le S' T'
  rw [lovaszMargin_def]
  have hS_int : ((F.betweenEdgeCount S' W + F.betweenEdgeCount S' T' : ℕ) : ℤ) ≤
      ∑ x ∈ S, (f x : ℤ) := by
    exact_mod_cast hS_bound
  have hodd_int : (G.lovaszOddCompCount f S T : ℤ) ≤
      ((F.betweenEdgeCount S' W + K.betweenEdgeCount T' W : ℕ) : ℤ) := by
    exact_mod_cast hodd_bound
  have hST_int : (G.betweenEdgeCount S' T' : ℤ) =
      ((F.betweenEdgeCount S' T' + K.betweenEdgeCount T' S' : ℕ) : ℤ) := by
    exact_mod_cast hsplitST.symm
  push_cast at hS_int hT_int hodd_int hST_int
  linarith

end Necessity

/-! ### Lovász's Parity `(g, f)`-Factor Theorem and Tutte's `f`-Factor Theorem -/

section LovaszTheorem

variable {α : Type u} {β : Type v}

/-- Sufficiency direction of Lovász's parity `(g, f)`-factor theorem (proved under standard Lean
axioms via Tutte's `1`-factor theorem on `lovaszGadgetGraph`): on any finite multigraph with
`g ≤ f` and `g ≡ f [MOD 2]`, `G.SatisfiesLovaszGFCondition g f` implies
`G.HasGFParityFactor g f`. -/
theorem hasGFParityFactor_of_lovasz
    {G : Graph α β} [Finite V(G)] [Finite E(G)] {g f : V(G) → ℕ}
    (hgf : ∀ v : V(G), g v ≤ f v) (hpar : ∀ v : V(G), g v ≡ f v [MOD 2])
    (hcond : G.SatisfiesLovaszGFCondition g f) :
    G.HasGFParityFactor g f := by
  have hcond' : ∀ S T : Finset V(G), Disjoint S T →
      0 ≤ (∑ x ∈ S, (f x : ℤ)) + (∑ x ∈ T, ((G.degree x.val : ℤ) - (g x : ℤ))) -
        (G.betweenEdgeCount
          (Subtype.val '' (S : Set V(G))) (Subtype.val '' (T : Set V(G))) : ℤ) -
        (({C : (G.deleteVerts
            (Subtype.val '' (S : Set V(G)) ∪ Subtype.val '' (T : Set V(G)))).ConnectedComponent |
          Odd ((∑ v ∈ (Set.toFinite {v : V(G) | v.val ∈ V(C.val)}).toFinset, f v) +
            G.betweenEdgeCount V(C.val) (Subtype.val '' (T : Set V(G))))}).ncard : ℤ) := by
    intro S T hST
    have hm := hcond S T hST
    rw [lovaszMargin_def, lovaszOddCompCount_def, lovaszOddCompSet_def] at hm
    have hset :
        {C : (G.deleteVerts
            (Subtype.val '' (S : Set V(G)) ∪ Subtype.val '' (T : Set V(G)))).ConnectedComponent |
          Odd (G.compCapSum f
              (Subtype.val '' (S : Set V(G)) ∪ Subtype.val '' (T : Set V(G))) C +
            G.betweenEdgeCount V(C.val) (Subtype.val '' (T : Set V(G))))} =
        {C : (G.deleteVerts
            (Subtype.val '' (S : Set V(G)) ∪ Subtype.val '' (T : Set V(G)))).ConnectedComponent |
          Odd ((∑ v ∈ (Set.toFinite {v : V(G) | v.val ∈ V(C.val)}).toFinset, f v) +
            G.betweenEdgeCount V(C.val) (Subtype.val '' (T : Set V(G))))} := by
      ext C
      simp only [Set.mem_ofPred_eq]
      rw [compCapSum_eq_sum_toFinset f _ C (Set.toFinite _)]
    rwa [hset] at hm
  obtain ⟨F, hFG, hdeg⟩ := exists_isSpanningSubgraph_degree_bounds_of_lovasz hgf hpar hcond'
  exact ⟨F, isGFParityFactor_iff_degree.mpr ⟨hFG, fun v ↦
    ⟨(hdeg v).1, (hdeg v).2.1, (hdeg v).2.2, hpar v⟩⟩⟩

/-- **Lovász's Parity `(g, f)`-Factor Theorem** (L. Lovász, *The factorization of graphs II*,
Acta Math. Acad. Sci. Hungar. **23** (1972), 223–246, proved unconditionally under standard Lean
axioms): let `G` be a finite multigraph (allowing loops and parallel edges) and let
`g, f : V(G) → ℕ` satisfy `g v ≤ f v` and `g v ≡ f v [MOD 2]` at every vertex `v : V(G)`. Then `G`
admits a `(g, f)`-parity factor if and only if `0 ≤ G.lovaszMargin g f S T` holds for all disjoint
vertex subsets `S, T : Finset V(G)`. -/
theorem hasGFParityFactor_iff_lovasz
    {G : Graph α β} [Finite V(G)] [Finite E(G)] {g f : V(G) → ℕ}
    (hgf : ∀ v : V(G), g v ≤ f v) (hpar : ∀ v : V(G), g v ≡ f v [MOD 2]) :
    G.HasGFParityFactor g f ↔ G.SatisfiesLovaszGFCondition g f :=
  ⟨HasGFParityFactor.satisfiesLovaszGFCondition, hasGFParityFactor_of_lovasz hgf hpar⟩

/-- **Tutte's Multigraph `f`-Factor Theorem** (W. T. Tutte, *The factors of graphs*, Canad. J.
Math. **4** (1952), 314–328, proved unconditionally under standard Lean axioms): a finite multigraph
`G` (allowing loops and parallel edges) admits an `f`-factor if and only if
`G.SatisfiesLovaszGFCondition f f` holds. -/
theorem hasFFactor_iff_tutte {G : Graph α β} [Finite V(G)] [Finite E(G)] (f : V(G) → ℕ) :
    G.HasFFactor f ↔ G.SatisfiesLovaszGFCondition f f := by
  rw [← hasGFParityFactor_self_iff]
  exact G.hasGFParityFactor_iff_lovasz (fun _ ↦ le_rfl) (fun _ ↦ Nat.ModEq.refl _)

/-- Sufficiency direction of Tutte's multigraph `f`-factor theorem (standard Lean axioms). -/
theorem hasFFactor_of_tutte {G : Graph α β} [Finite V(G)] [Finite E(G)] {f : V(G) → ℕ}
    (hcond : G.SatisfiesLovaszGFCondition f f) :
    G.HasFFactor f :=
  (G.hasFFactor_iff_tutte f).mpr hcond

end LovaszTheorem

/-! ### Unconditional Base Cases and Hypothesis-Sharpness Witnesses (Standard Lean Axioms) -/

section BaseCasesAndSharpness

variable {α : Type u} {β : Type v}

/-- When `f v` is even at every vertex `v : V(G)`, the edgeless spanning subgraph
`Graph.noEdge V(G) β` is a `(0, f)`-parity factor of `G`. -/
theorem isGFParityFactor_noEdge_zero_of_even {G : Graph α β} {f : V(G) → ℕ}
    (hf : ∀ v : V(G), Even (f v)) :
    G.IsGFParityFactor (fun _ ↦ 0) f (Graph.noEdge V(G) β) := by
  refine ⟨G.isGFFactor_noEdge_zero.mono_bounds (fun _ ↦ le_rfl) (fun _ ↦ Nat.zero_le _),
    fun v ↦ ?_⟩
  rw [degree_noEdge]
  obtain ⟨k, hk⟩ := hf v
  have hmod : 0 ≡ f v [MOD 2] := by
    change 0 % 2 = f v % 2
    omega
  exact ⟨hmod, hmod⟩

/-- **Unconditional `(0, f)`-parity base case**: every multigraph admits a `(0, f)`-parity factor
whenever `f v` is even for all `v : V(G)`. -/
theorem hasGFParityFactor_zero_of_even {G : Graph α β} {f : V(G) → ℕ}
    (hf : ∀ v : V(G), Even (f v)) :
    G.HasGFParityFactor (fun _ ↦ 0) f :=
  ⟨Graph.noEdge V(G) β, isGFParityFactor_noEdge_zero_of_even hf⟩

/-- Every finite multigraph unconditionally satisfies `G.SatisfiesLovaszGFCondition (fun _ ↦ 0) f`
whenever `f v` is even for all `v : V(G)`. -/
theorem satisfiesLovaszGFCondition_zero_of_even {G : Graph α β} [Finite V(G)] [Finite E(G)]
    {f : V(G) → ℕ} (hf : ∀ v : V(G), Even (f v)) :
    G.SatisfiesLovaszGFCondition (fun _ ↦ 0) f :=
  (hasGFParityFactor_zero_of_even hf).satisfiesLovaszGFCondition

/-- Every finite-edge multigraph `G` is an `f`-factor of itself for `f v = G.degree v.1`. -/
theorem isFFactor_self (G : Graph α β) [Finite E(G)] :
    G.IsFFactor (fun v ↦ G.degree v.val) G :=
  isFFactor_iff_degree.mpr ⟨⟨⟨Subset.rfl, fun _ _ _ h ↦ h⟩, rfl⟩, fun _ ↦ rfl⟩

/-- **Unconditional self-degree base case**: every finite-edge multigraph `G` has an `f`-factor
for `f v = G.degree v.1`. -/
theorem hasFFactor_self (G : Graph α β) [Finite E(G)] :
    G.HasFFactor (fun v ↦ G.degree v.val) :=
  hasFFactor_iff.mpr ⟨G, G.isFFactor_self⟩

/-- Every finite multigraph unconditionally satisfies Tutte's barrier condition at its own degree
function `f v = G.degree v.1`. -/
theorem satisfiesLovaszGFCondition_degree_self (G : Graph α β) [Finite V(G)] [Finite E(G)] :
    G.SatisfiesLovaszGFCondition (fun v ↦ G.degree v.val) (fun v ↦ G.degree v.val) :=
  (hasGFParityFactor_self_iff.mpr G.hasFFactor_self).satisfiesLovaszGFCondition

private theorem degree_complete_fin3 (x : Fin 3) :
    (Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 3))).degree x = 2 := by
  rw [Graph.degree_ofSimpleGraph]
  fin_cases x <;> decide

/-- **Hypothesis sharpness for `hpar : ∀ v, g v ≡ f v [MOD 2]`**: on the triangle
`K₃ = Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 3))` with `g ≡ 1` and `f ≡ 2`, the inequality
`g ≤ f` and Lovász's barrier condition `K₃.SatisfiesLovaszGFCondition g f` both hold, yet `K₃`
admits neither a `(1, 2)`-parity factor nor any spanning subgraph in which every vertex has odd
degree (`≡ 1 [MOD 2]`). -/
theorem sharpness_lovasz_parity_complete_fin3 :
    let K3 : Graph (Fin 3) (Sym2 (Fin 3)) := Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 3))
    (∀ _ : V(K3), (1 : ℕ) ≤ 2) ∧
      K3.SatisfiesLovaszGFCondition (fun _ ↦ 1) (fun _ ↦ 2) ∧
      ¬ K3.HasGFParityFactor (fun _ ↦ 1) (fun _ ↦ 2) ∧
      ¬ ∃ F : Graph (Fin 3) (Sym2 (Fin 3)),
          F ≤s K3 ∧ ∀ v : V(K3), F.degree v.val ≡ 1 [MOD 2] := by
  dsimp only
  let K3 : Graph (Fin 3) (Sym2 (Fin 3)) := Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 3))
  have hdeg2 : (fun v : V(K3) ↦ K3.degree v.val) = fun _ ↦ 2 :=
    funext fun v ↦ degree_complete_fin3 v.val
  have hsat22 : K3.SatisfiesLovaszGFCondition (fun _ ↦ 2) (fun _ ↦ 2) := by
    simpa only [hdeg2] using K3.satisfiesLovaszGFCondition_degree_self
  refine ⟨fun _ ↦ by omega, hsat22.anti_left (fun _ ↦ by omega), ?_, ?_⟩
  · intro hfac
    have hpar := hfac.bounds_modEq ⟨0, Set.mem_univ (0 : Fin 3)⟩
    change 1 % 2 = 2 % 2 at hpar
    omega
  · rintro ⟨F, hFK, hodd⟩
    have hfinE : Finite E(F) :=
      (Set.toFinite E(K3)).subset hFK.le.edgeSet_mono |>.to_subtype
    have hVF : V(F) = Set.univ := hFK.vertexSet_eq
    have : Fintype V(F) := Fintype.ofFinite V(F)
    have hshake := F.sum_degree_eq_two_mul_ncard_edgeSet
    have h0 : F.degree 0 % 2 = 1 := hodd ⟨0, Set.mem_univ 0⟩
    have h1 : F.degree 1 % 2 = 1 := hodd ⟨1, Set.mem_univ 1⟩
    have h2 : F.degree 2 % 2 = 1 := hodd ⟨2, Set.mem_univ 2⟩
    have hsum_univ : ∑ x : V(F), F.degree x.val = F.degree 0 + F.degree 1 + F.degree 2 := by
      let e : Fin 3 ≃ V(F) :=
        { toFun i := ⟨i, hVF ▸ Set.mem_univ i⟩
          invFun x := x.val
          left_inv _ := rfl
          right_inv _ := rfl }
      rw [← Equiv.sum_comp e (fun x : V(F) ↦ F.degree x.val)]
      simp only [e, Equiv.coe_fn_mk, Fin.sum_univ_three]
    omega

/-- **Hypothesis sharpness for `hgf : ∀ v, g v ≤ f v`**: on the single-loop multigraph
`G = Graph.bouquet (0 : Fin 2) ({0} : Set (Fin 2))` with `g ≡ 2` and `f ≡ 0`, the parity
congruence `g v ≡ f v [MOD 2]` and Lovász's barrier condition
`G.SatisfiesLovaszGFCondition g f` both hold, yet `G` has no `(2, 0)`-factor (and hence no
`(2, 0)`-parity factor). -/
theorem sharpness_lovasz_bounds_bouquet :
    let G : Graph (Fin 2) (Fin 2) := Graph.bouquet 0 ({0} : Set (Fin 2))
    (∀ _ : V(G), (2 : ℕ) ≡ 0 [MOD 2]) ∧
      G.SatisfiesLovaszGFCondition (fun _ ↦ 2) (fun _ ↦ 0) ∧
      ¬ G.HasGFParityFactor (fun _ ↦ 2) (fun _ ↦ 0) ∧
      ¬ G.HasGFFactor (fun _ ↦ 2) (fun _ ↦ 0) := by
  dsimp only
  let G : Graph (Fin 2) (Fin 2) := Graph.bouquet 0 ({0} : Set (Fin 2))
  have hpar : ∀ _ : V(G), (2 : ℕ) ≡ 0 [MOD 2] := fun _ ↦ by decide
  have hdeg0 : G.degree 0 = 2 := by
    rw [degree_bouquet 0 (Set.finite_singleton 0), Set.ncard_singleton, mul_one]
  have hsat : G.SatisfiesLovaszGFCondition (fun _ ↦ 2) (fun _ ↦ 0) := by
    intro S T hST
    have hST_zero : G.betweenEdgeCount
        (Subtype.val '' (S : Set V(G))) (Subtype.val '' (T : Set V(G))) = 0 := by
      have hempty : G.betweenEdgeSet
          (Subtype.val '' (S : Set V(G))) (Subtype.val '' (T : Set V(G))) = ∅ := by
        ext e
        simp only [mem_betweenEdgeSet_iff, mem_empty_iff_false, iff_false]
        rintro ⟨_, ⟨s, hs, rfl⟩, _, ⟨t, ht, rfl⟩, hl⟩
        rw [bouquet_isLink] at hl
        have hst : s = t := Subtype.ext (hl.2.1.trans hl.2.2.symm)
        exact Finset.disjoint_left.mp hST hs (hst ▸ ht)
      rw [betweenEdgeCount_def, hempty, Set.ncard_empty]
    have hq_zero : G.lovaszOddCompCount (fun _ ↦ 0) S T = 0 := by
      have hempty : G.lovaszOddCompSet (fun _ ↦ 0) S T = ∅ := by
        ext C
        rw [mem_lovaszOddCompSet_iff_of_even (fun _ _ _ ↦ Even.zero) C]
        have hCT : G.betweenEdgeCount V(C.val) (Subtype.val '' (T : Set V(G))) = 0 := by
          have he : G.betweenEdgeSet V(C.val) (Subtype.val '' (T : Set V(G))) = ∅ := by
            ext e
            simp only [mem_betweenEdgeSet_iff, mem_empty_iff_false, iff_false]
            rintro ⟨u, huC, _, ⟨t, ht, rfl⟩, hl⟩
            rw [bouquet_isLink] at hl
            have hu_del : u ∈ V(G) \
                (Subtype.val '' (S : Set V(G)) ∪ Subtype.val '' (T : Set V(G))) := by
              have hle := C.property.le.vertexSet_mono huC
              rwa [vertexSet_deleteVerts] at hle
            have hut : u = t.val := hl.2.1.trans hl.2.2.symm
            exact hu_del.2 (.inr ⟨t, Finset.mem_coe.mpr ht, hut.symm⟩)
          rw [betweenEdgeCount_def, he, Set.ncard_empty]
        simp [hCT]
      rw [lovaszOddCompCount_def, hempty, Set.ncard_empty]
    have hT_zero : ∑ x ∈ T, ((G.degree x.val : ℤ) - ((2 : ℕ) : ℤ)) = 0 := by
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      have hx : x.val = 0 := by simpa [G] using x.property
      rw [hx, hdeg0, sub_self]
    rw [lovaszMargin_def, hT_zero, hST_zero, hq_zero]
    simp
  have hnoGF : ¬ G.HasGFFactor (fun _ ↦ 2) (fun _ ↦ 0) := by
    intro hGF
    obtain ⟨F, hF⟩ := hasGFFactor_iff.mp hGF
    have hv : (0 : Fin 2) ∈ V(G) := by simp [G]
    have hle := hF.le_bounds ⟨0, hv⟩
    omega
  exact ⟨hpar, hsat, fun h ↦ hnoGF h.hasGFFactor, hnoGF⟩

/-- **Negative `1`-factor witness on `K₃`** (proved under standard Lean axioms): at `S = ∅` and
`T = ∅`, the triangle `K₃ = Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 3))` has
`K₃.lovaszMargin 1 1 ∅ ∅ = -1`, refuting both `K₃.SatisfiesLovaszGFCondition 1 1` and
`K₃.HasFFactor 1`. -/
theorem not_hasFFactor_one_complete_fin3 :
    let K3 : Graph (Fin 3) (Sym2 (Fin 3)) := Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 3))
    K3.lovaszMargin (fun _ ↦ 1) (fun _ ↦ 1) ∅ ∅ = -1 ∧
      ¬ K3.SatisfiesLovaszGFCondition (fun _ ↦ 1) (fun _ ↦ 1) ∧
      ¬ K3.HasFFactor (fun _ ↦ 1) := by
  dsimp only
  let K3 : Graph (Fin 3) (Sym2 (Fin 3)) := Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 3))
  have hconn : K3.Connected := by
    rw [connected_iff_forall_reachable]
    refine ⟨⟨0, Set.mem_univ 0⟩, fun x y _ _ ↦ ?_⟩
    by_cases hxy : x = y
    · subst hxy; exact Reachable.refl (Set.mem_univ x)
    · obtain ⟨e, he⟩ := (Graph.ofSimpleGraph_adj_iff (G := (⊤ : SimpleGraph (Fin 3))) x y).mpr hxy
      exact he.reachable
  let U0 : Set (Fin 3) :=
    Subtype.val '' ((∅ : Finset V(K3)) : Set V(K3)) ∪
      Subtype.val '' ((∅ : Finset V(K3)) : Set V(K3))
  have hU0 : U0 = ∅ := by simp [U0]
  have hdel_conn : (K3.deleteVerts U0).Connected := by
    rwa [hU0, deleteVerts_empty]
  let C0 : (K3.deleteVerts U0).ConnectedComponent :=
    ⟨K3.deleteVerts U0, connected_iff_isConnectedComponentOf_self.mp hdel_conn⟩
  have huniq : ∀ C : (K3.deleteVerts U0).ConnectedComponent, C = C0 := by
    intro C
    obtain ⟨x, hx⟩ := C.property.nonempty
    exact ConnectedComponent.eq_of_mem_of_mem hx (C.property.le.vertexSet_mono hx)
  have hVC0 : V(C0.val) = Set.univ := by
    change V(K3.deleteVerts U0) = Set.univ
    rw [hU0, deleteVerts_empty]
    rfl
  have hcap : K3.compCapSum (fun _ ↦ 1) U0 C0 = 3 := by
    have hfinSub : {v : V(K3) | v.val ∈ V(C0.val)}.Finite := Set.toFinite _
    rw [compCapSum_eq_sum_toFinset _ U0 C0 hfinSub]
    have hcard : hfinSub.toFinset.card = 3 := by
      let e : Fin 3 ≃ hfinSub.toFinset :=
        { toFun i := ⟨⟨i, Set.mem_univ i⟩, hfinSub.mem_toFinset.mpr (by simp [hVC0])⟩
          invFun v := v.val.val
          left_inv _ := rfl
          right_inv _ := rfl }
      simpa only [Fintype.card_coe, Fintype.card_fin] using Fintype.card_congr e.symm
    simp [hcard]
  have hoddSet : K3.lovaszOddCompSet (fun _ ↦ 1) ∅ ∅ = {C0} := by
    ext C
    rw [mem_singleton_iff, huniq C]
    simp only [iff_true, mem_lovaszOddCompSet_iff]
    change Odd (K3.compCapSum (fun _ ↦ 1) U0 C0 +
      K3.betweenEdgeCount V(C0.val) (Subtype.val '' ((∅ : Finset V(K3)) : Set V(K3))))
    rw [hcap, Finset.coe_empty, image_empty, betweenEdgeCount_empty_right, add_zero]
    exact ⟨1, rfl⟩
  have hq : K3.lovaszOddCompCount (fun _ ↦ 1) ∅ ∅ = 1 := by
    rw [lovaszOddCompCount_def, hoddSet, Set.ncard_singleton]
  have hmargin : K3.lovaszMargin (fun _ ↦ 1) (fun _ ↦ 1) ∅ ∅ = -1 := by
    rw [lovaszMargin_empty_empty, hq]
    rfl
  have hnotSat : ¬ K3.SatisfiesLovaszGFCondition (fun _ ↦ 1) (fun _ ↦ 1) := by
    intro hsat
    have h0 := hsat ∅ ∅ (Finset.disjoint_empty_left ∅)
    omega
  exact ⟨hmargin, hnotSat,
    fun hfac ↦ hnotSat (hasGFParityFactor_self_iff.mpr hfac).satisfiesLovaszGFCondition⟩

end BaseCasesAndSharpness

end Graph
