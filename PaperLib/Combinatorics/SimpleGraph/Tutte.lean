/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.GallaiEdmonds
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Combinatorics.SimpleGraph.Tutte

import Mathlib.Combinatorics.SimpleGraph.Bipartite

/-!
# Tutte Barrier Bridges and Odd-Component Barrier Decomposition

This module bridges Mathlib's `SimpleGraph.tutte` / `IsTutteViolator` / `oddComponents`
(`Mathlib.Combinatorics.SimpleGraph.Tutte`) and the Gallai–Edmonds maximum-matching library
(`PaperLib.Combinatorics.SimpleGraph.GallaiEdmonds`), proving:

1. **Component-set API and Mathlib bridges**: `SimpleGraph.reachComp`, `SimpleGraph.vertexCompsOn`,
   and `SimpleGraph.oddComponentCount`, together with canonical equivalences and equalities
   identifying them with Mathlib's `((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe.oddComponents`
   (`SimpleGraph.oddComponentCount_eq_ncard_oddComponents`,
   `SimpleGraph.isTutteViolator_finset_iff`,
   `SimpleGraph.oddComponentCount_le_iff_not_isTutteViolator`).
2. **Matching-size and isomorphism API**:
   `SimpleGraph.exists_isPerfectMatching_iff_maxMatchedOn_eq_card` and
   `SimpleGraph.Iso.exists_isPerfectMatching_iff`.
3. **Tutte barrier corollaries from `Mathlib.Combinatorics.SimpleGraph.Tutte`**:
   `SimpleGraph.oddComponentCount_le_of_isPerfectMatching` and
   `SimpleGraph.exists_isPerfectMatching_iff_forall` deduced directly from `SimpleGraph.tutte`
   and `SimpleGraph.not_isTutteViolator_of_isPerfectMatching`.
4. **Strengthened all-odd barrier decomposition**:
   `SimpleGraph.exists_all_oddComponents_of_not_exists_isPerfectMatching` — if `G` has no perfect
   matching, there exists `S : Finset V` such that every connected component of `G - S` has odd
   cardinality and `S.card < G.oddComponentCount S` (with `S.card + 2 ≤ G.oddComponentCount S` when
   `Even (Fintype.card V)` and `1 ≤ S.card` when `G` is also connected).
5. **Examples**: `SimpleGraph.exists_isPerfectMatching_top_fin_two` and
   `SimpleGraph.not_exists_isPerfectMatching_completeBipartiteGraph_fin_one_three`.

## Main declarations

- `SimpleGraph.reachComp`, `SimpleGraph.vertexCompsOn`, `SimpleGraph.vertexCompsOn_def`,
  `SimpleGraph.vertexCompsOn_props`, `SimpleGraph.mem_vertexCompsOn_of_subset`.
- `SimpleGraph.oddComponentCount`, `SimpleGraph.oddComponentCount_def`,
  `SimpleGraph.vertexCompsOnComplEquivDeleteVerts`,
  `SimpleGraph.oddComponentCount_eq_ncard_oddComponents`,
  `SimpleGraph.isTutteViolator_finset_iff`,
  `SimpleGraph.oddComponentCount_le_iff_not_isTutteViolator`.
- `SimpleGraph.exists_isPerfectMatching_iff_maxMatchedOn_eq_card`,
  `SimpleGraph.Iso.exists_isPerfectMatching_iff`.
- `SimpleGraph.oddComponentCount_le_of_isPerfectMatching`,
  `SimpleGraph.exists_isPerfectMatching_iff_forall`,
  `SimpleGraph.exists_all_oddComponents_of_not_exists_isPerfectMatching`.
- `SimpleGraph.exists_isPerfectMatching_top_fin_two`,
  `SimpleGraph.not_exists_isPerfectMatching_completeBipartiteGraph_fin_one_three`.

## References

* Yuke Zhang, Huiqiu Lin, *Perfect matching and distance spectral radius in graphs and bipartite
  graphs*, arXiv:2101.04324 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

open Finset

/-! ### 1. Connected Component Vertex Sets and Odd Component Count -/

section OddComponents

variable {V : Type*}

/-- The connected-component vertex finset of `u` inside `G` induced on `U : Finset V`. -/
noncomputable def reachComp (G : SimpleGraph V) (U : Finset V) (u : V) : Finset V := by
  classical
  exact U.filter fun v ↦
    ∃ (hu : u ∈ U) (hv : v ∈ U), (G.induce (U : Set V)).Reachable ⟨u, hu⟩ ⟨v, hv⟩

/-- The finset of vertex sets of the connected components of `G` induced on `U : Finset V`. -/
noncomputable def vertexCompsOn (G : SimpleGraph V) (U : Finset V) : Finset (Finset V) := by
  classical
  exact U.image (G.reachComp U)

/-- Definitional expansion of `SimpleGraph.vertexCompsOn`. -/
theorem vertexCompsOn_def [DecidableEq V] (G : SimpleGraph V) (U : Finset V) :
    G.vertexCompsOn U = U.image (G.reachComp U) := by
  ext K
  simp [vertexCompsOn]

theorem mem_reachComp_iff {G : SimpleGraph V} {U : Finset V} {u v : V} :
    v ∈ G.reachComp U u ↔
      ∃ (hu : u ∈ U) (hv : v ∈ U), (G.induce (U : Set V)).Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
  classical
  simp only [reachComp, Finset.mem_filter]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun ⟨hu, hv, hr⟩ ↦ ⟨hv, hu, hv, hr⟩⟩

theorem mem_vertexCompsOn_iff {G : SimpleGraph V} {U : Finset V} {K : Finset V} :
    K ∈ G.vertexCompsOn U ↔ ∃ u ∈ U, G.reachComp U u = K := by
  classical
  simp [vertexCompsOn]

private lemma reachComp_eq_of_mem {G : SimpleGraph V} {U : Finset V} {u v : V}
    (hv : v ∈ G.reachComp U u) : G.reachComp U v = G.reachComp U u := by
  obtain ⟨huU, hvU, huv⟩ := mem_reachComp_iff.mp hv
  ext w
  simp only [mem_reachComp_iff]
  exact ⟨fun ⟨_, hwU, hvw⟩ ↦ ⟨huU, hwU, huv.trans hvw⟩,
    fun ⟨_, hwU, huw⟩ ↦ ⟨hvU, hwU, huv.symm.trans huw⟩⟩

private lemma reachable_lift_reachComp {G : SimpleGraph V} {U : Finset V} {u : V} (huU : u ∈ U)
    {x y : (U : Set V)}
    (hux : (G.induce (U : Set V)).Reachable ⟨u, huU⟩ x)
    (p : (G.induce (U : Set V)).Walk x y)
    (hxK : x.val ∈ G.reachComp U u) (hyK : y.val ∈ G.reachComp U u) :
    (G.induce (G.reachComp U u : Set V)).Reachable ⟨x.val, hxK⟩ ⟨y.val, hyK⟩ := by
  induction p with
  | nil => exact Reachable.refl _
  | @cons a b c hab _ ih =>
    have hbK : b.val ∈ G.reachComp U u :=
      mem_reachComp_iff.mpr ⟨huU, b.property, hux.trans (Adj.reachable (by simpa using hab))⟩
    have hub : (G.induce (U : Set V)).Reachable ⟨u, huU⟩ b :=
      hux.trans (Adj.reachable (by simpa using hab))
    exact (Adj.reachable (by simpa using hab)).trans (ih hub hbK hyK)

/-- Basic partition, connectedness, and adjacency-closure properties of `G.vertexCompsOn U`. -/
theorem vertexCompsOn_props [DecidableEq V] (G : SimpleGraph V) (U : Finset V) :
    (∀ K ∈ G.vertexCompsOn U, K.Nonempty ∧ K ⊆ U ∧ (G.induce (K : Set V)).Connected) ∧
    (∀ K ∈ G.vertexCompsOn U, ∀ u ∈ K, ∀ v ∈ U, G.Adj u v → v ∈ K) ∧
    (G.vertexCompsOn U : Set (Finset V)).PairwiseDisjoint id ∧
    (G.vertexCompsOn U).biUnion id = U := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K hK
    obtain ⟨u, huU, rfl⟩ := mem_vertexCompsOn_iff.mp hK
    have huK : u ∈ G.reachComp U u := mem_reachComp_iff.mpr ⟨huU, huU, Reachable.refl _⟩
    refine ⟨⟨u, huK⟩, fun v hv ↦ (mem_reachComp_iff.mp hv).2.1,
      Connected.mk (nonempty := ⟨⟨u, huK⟩⟩) fun a b ↦ ?_⟩
    obtain ⟨_, haU, hua⟩ := mem_reachComp_iff.mp a.property
    obtain ⟨_, hbU, hub⟩ := mem_reachComp_iff.mp b.property
    obtain ⟨p⟩ := hua.symm.trans hub
    exact reachable_lift_reachComp huU hua p a.property b.property
  · intro K hK u huK v hvU huv
    obtain ⟨w, hwU, rfl⟩ := mem_vertexCompsOn_iff.mp hK
    obtain ⟨_, _, hwu⟩ := mem_reachComp_iff.mp huK
    exact mem_reachComp_iff.mpr ⟨hwU, hvU, hwu.trans (Adj.reachable (by simpa using huv))⟩
  · intro K₁ hK₁ K₂ hK₂ hne
    change Disjoint K₁ K₂
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    obtain ⟨u₁, _, rfl⟩ := mem_vertexCompsOn_iff.mp hK₁
    obtain ⟨u₂, _, rfl⟩ := mem_vertexCompsOn_iff.mp hK₂
    exact hne ((reachComp_eq_of_mem hx₁).symm.trans (reachComp_eq_of_mem hx₂))
  · ext x
    simp only [Finset.mem_biUnion, id_eq]
    refine ⟨fun ⟨K, hK, hxK⟩ ↦ (mem_vertexCompsOn_iff.mp hK).elim fun u ⟨_, heq⟩ ↦
      (mem_reachComp_iff.mp (heq ▸ hxK)).2.1, fun hxU ↦ ?_⟩
    exact ⟨G.reachComp U x, mem_vertexCompsOn_iff.mpr ⟨x, hxU, rfl⟩,
      mem_reachComp_iff.mpr ⟨hxU, hxU, Reachable.refl _⟩⟩

private lemma walk_mem_reachComp_of_closed {G : SimpleGraph V} {U W : Finset V} {u : V}
    (huU : u ∈ U) (hclosed : ∀ x ∈ G.reachComp U u, ∀ v ∈ W, G.Adj x v → v ∈ U)
    {a b : (W : Set V)} (q : (G.induce (W : Set V)).Walk a b)
    (ha : a.val ∈ G.reachComp U u) : b.val ∈ G.reachComp U u := by
  induction q with
  | nil => exact ha
  | @cons x y z hxy _ ih =>
    have hyU : y.val ∈ U := hclosed x.val ha y.val y.property hxy
    obtain ⟨_, _, hux⟩ := mem_reachComp_iff.mp ha
    have hyK : y.val ∈ G.reachComp U u :=
      mem_reachComp_iff.mpr ⟨huU, hyU, hux.trans (Adj.reachable (by simpa using hxy))⟩
    exact ih hyK

private lemma reachable_lift_subset {G : SimpleGraph V} {U W : Finset V} (hUW : U ⊆ W)
    {a b : (U : Set V)} (q : (G.induce (U : Set V)).Walk a b) :
    (G.induce (W : Set V)).Reachable ⟨a.val, hUW a.property⟩ ⟨b.val, hUW b.property⟩ := by
  induction q with
  | nil => exact Reachable.refl _
  | @cons x y z hxy _ ih => exact (Adj.reachable (by simpa using hxy)).trans ih

private lemma walk_mem_reachComp {G : SimpleGraph V} {U : Finset V} {u : V} (huU : u ∈ U)
    {a b : (U : Set V)} (q : (G.induce (U : Set V)).Walk a b)
    (ha : a.val ∈ G.reachComp U u) : b.val ∈ G.reachComp U u := by
  induction q with
  | nil => exact ha
  | @cons x y z hxy _ ih =>
    obtain ⟨_, _, hux⟩ := mem_reachComp_iff.mp ha
    exact ih (mem_reachComp_iff.mpr ⟨huU, y.property, hux.trans (Adj.reachable
        (by simpa using hxy))⟩)

private lemma reachable_restrict_subset {G : SimpleGraph V} {U W : Finset V} {u : V}
    (huU : u ∈ U) (hKW : G.reachComp U u ⊆ W)
    {a b : (U : Set V)} (q : (G.induce (U : Set V)).Walk a b)
    (ha : a.val ∈ G.reachComp U u) :
    (G.induce (W : Set V)).Reachable ⟨a.val, hKW ha⟩
      ⟨b.val, hKW (walk_mem_reachComp huU q ha)⟩ := by
  induction q with
  | nil => exact Reachable.refl _
  | @cons x y z hxy rest ih =>
    obtain ⟨_, _, hux⟩ := mem_reachComp_iff.mp ha
    have hyK : y.val ∈ G.reachComp U u :=
      mem_reachComp_iff.mpr ⟨huU, y.property, hux.trans (Adj.reachable (by simpa using hxy))⟩
    exact (Adj.reachable (by simpa using hxy)).trans (ih hyK)

/-- Every connected component `K ∈ G.vertexCompsOn U` is an element of `G.vertexCompsOn W`
whenever `U ⊆ W` and no edge joins `K` to `W \ U`. -/
theorem mem_vertexCompsOn_of_subset {G : SimpleGraph V} {U W K : Finset V}
    (hUW : U ⊆ W) (hK : K ∈ G.vertexCompsOn U)
    (hclosed : ∀ u ∈ K, ∀ v ∈ W, G.Adj u v → v ∈ U) :
    K ∈ G.vertexCompsOn W := by
  obtain ⟨u, huU, rfl⟩ := mem_vertexCompsOn_iff.mp hK
  have huW : u ∈ W := hUW huU
  have heq : G.reachComp W u = G.reachComp U u := by
    ext v
    simp only [mem_reachComp_iff]
    refine ⟨fun ⟨_, _, hreach⟩ ↦ ?_, fun ⟨_, hvU, hreach⟩ ↦ ?_⟩
    · obtain ⟨p⟩ := hreach
      have huK : u ∈ G.reachComp U u := mem_reachComp_iff.mpr ⟨huU, huU, Reachable.refl _⟩
      exact mem_reachComp_iff.mp (walk_mem_reachComp_of_closed huU hclosed p huK)
    · obtain ⟨p⟩ := hreach
      exact ⟨huW, hUW hvU, reachable_lift_subset hUW p⟩
  exact mem_vertexCompsOn_iff.mpr ⟨u, huW, heq⟩

private lemma mem_vertexCompsOn_of_le_of_subset {G : SimpleGraph V} {U W K : Finset V}
    (hWU : W ⊆ U) (hK : K ∈ G.vertexCompsOn U) (hKW : K ⊆ W) :
    K ∈ G.vertexCompsOn W := by
  obtain ⟨u, huU, rfl⟩ := mem_vertexCompsOn_iff.mp hK
  have huK : u ∈ G.reachComp U u := mem_reachComp_iff.mpr ⟨huU, huU, Reachable.refl _⟩
  have huW : u ∈ W := hKW huK
  have heq : G.reachComp W u = G.reachComp U u := by
    ext v
    simp only [mem_reachComp_iff]
    refine ⟨fun ⟨_, hvW, hreach⟩ ↦ ?_, fun ⟨_, _, hreach⟩ ↦ ?_⟩
    · obtain ⟨p⟩ := hreach
      exact ⟨huU, hWU hvW, reachable_lift_subset hWU p⟩
    · obtain ⟨p⟩ := hreach
      have hvK : v ∈ G.reachComp U u := walk_mem_reachComp huU p huK
      exact ⟨huW, hKW hvK, reachable_restrict_subset huU hKW p huK⟩
  exact mem_vertexCompsOn_iff.mpr ⟨u, huW, heq⟩

/-- The number `o(G - S)` of connected components of `G - S` having odd cardinality. -/
noncomputable def oddComponentCount (G : SimpleGraph V) [Fintype V] (S : Finset V) : ℕ := by
  classical
  exact ((G.vertexCompsOn (Finset.univ \ S)).filter fun K ↦ Odd K.card).card

/-- Definitional expansion of `SimpleGraph.oddComponentCount`. -/
theorem oddComponentCount_def [DecidableEq V] (G : SimpleGraph V) [Fintype V] (S : Finset V) :
    G.oddComponentCount S =
      ((G.vertexCompsOn (Finset.univ \ S)).filter fun K ↦ Odd K.card).card := by
  simp only [oddComponentCount]
  congr 1
  ext K
  simp only [Finset.mem_filter]
  have h : ∀ {U₁ U₂ : Finset V}, U₁ = U₂ →
      (K ∈ G.vertexCompsOn U₁ ∧ Odd K.card ↔ K ∈ G.vertexCompsOn U₂ ∧ Odd K.card) := by
    rintro _ _ rfl
    rfl
  exact h (by ext x; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and])

private def induceComplIsoDeleteVertsTop [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) (S : Finset V) :
    G.induce (((Finset.univ : Finset V) \ S : Finset V) : Set V) ≃g
      ((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe where
  toFun := fun ⟨v, hv⟩ ↦ ⟨v, ⟨Set.mem_univ v, (Finset.mem_sdiff.mp (Finset.mem_coe.mp hv)).2⟩⟩
  invFun := fun ⟨v, hv⟩ ↦ ⟨v, Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv.2⟩)⟩
  left_inv := fun _ ↦ rfl
  right_inv := fun _ ↦ rfl
  map_rel_iff' := by
    intro u v
    change ((⊤ : G.Subgraph).deleteVerts (S : Set V)).Adj u.val v.val ↔ G.Adj u.val v.val
    rw [Subgraph.deleteVerts_adj]
    exact ⟨fun ⟨_, _, _, _, h⟩ ↦ h, fun h ↦
      ⟨Set.mem_univ _, (Finset.mem_sdiff.mp (Finset.mem_coe.mp u.property)).2,
       Set.mem_univ _, (Finset.mem_sdiff.mp (Finset.mem_coe.mp v.property)).2, h⟩⟩

/-- Canonical cardinality-preserving equivalence between `G.vertexCompsOn (Finset.univ \ S)` and
Mathlib's `((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe.ConnectedComponent`. -/
noncomputable def vertexCompsOnComplEquivDeleteVerts [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) (S : Finset V) :
    (G.vertexCompsOn (Finset.univ \ S) : Set (Finset V)) ≃
      ((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe.ConnectedComponent :=
  let iso := induceComplIsoDeleteVertsTop G S
  { toFun := fun ⟨K, hK⟩ ↦
      let u := Classical.choose (mem_vertexCompsOn_iff.mp hK)
      let hu := (Classical.choose_spec (mem_vertexCompsOn_iff.mp hK)).1
      iso.connectedComponentEquiv ((G.induce _).connectedComponentMk ⟨u, hu⟩)
    invFun := fun C ↦
      let c₀ := iso.connectedComponentEquiv.symm C
      let w := c₀.exists_rep.choose
      ⟨G.reachComp (Finset.univ \ S) w.val,
        mem_vertexCompsOn_iff.mpr ⟨w.val, w.property, rfl⟩⟩
    left_inv := fun ⟨K, hK⟩ ↦ by
      classical
      let spec := Classical.choose_spec (mem_vertexCompsOn_iff.mp hK)
      let u := Classical.choose (mem_vertexCompsOn_iff.mp hK)
      let hu := spec.1
      have hKu : G.reachComp (Finset.univ \ S) u = K := spec.2
      let c₀ := (G.induce _).connectedComponentMk ⟨u, hu⟩
      have hsymm : iso.connectedComponentEquiv.symm (iso.connectedComponentEquiv c₀) = c₀ :=
        iso.connectedComponentEquiv.symm_apply_apply c₀
      let w := (iso.connectedComponentEquiv.symm (iso.connectedComponentEquiv c₀)).exists_rep.choose
      have hw : (G.induce _).connectedComponentMk w = c₀ :=
        (iso.connectedComponentEquiv.symm
          (iso.connectedComponentEquiv c₀)).exists_rep.choose_spec.trans hsymm
      have hreach : (G.induce _).Reachable w ⟨u, hu⟩ :=
        ConnectedComponent.exact hw
      have hreq : G.reachComp (Finset.univ \ S) w.val = G.reachComp (Finset.univ \ S) u := by
        apply reachComp_eq_of_mem
        exact mem_reachComp_iff.mpr ⟨hu, w.property, hreach.symm⟩
      exact Subtype.ext (hreq.trans hKu)
    right_inv := fun C ↦ by
      classical
      let c₀ := iso.connectedComponentEquiv.symm C
      let w := c₀.exists_rep.choose
      have hw_mk : (G.induce _).connectedComponentMk w = c₀ := c₀.exists_rep.choose_spec
      have hK : G.reachComp (Finset.univ \ S) w.val ∈ G.vertexCompsOn (Finset.univ \ S) :=
        mem_vertexCompsOn_iff.mpr ⟨w.val, w.property, rfl⟩
      let u := Classical.choose (mem_vertexCompsOn_iff.mp hK)
      let hu := (Classical.choose_spec (mem_vertexCompsOn_iff.mp hK)).1
      have hKu : G.reachComp (Finset.univ \ S) u = G.reachComp (Finset.univ \ S) w.val :=
        (Classical.choose_spec (mem_vertexCompsOn_iff.mp hK)).2
      have hw_mem : w.val ∈ G.reachComp (Finset.univ \ S) u := by
        rw [hKu]
        exact mem_reachComp_iff.mpr ⟨w.property, w.property, Reachable.refl _⟩
      obtain ⟨_, _, huw⟩ := mem_reachComp_iff.mp hw_mem
      have hc_eq : (G.induce _).connectedComponentMk ⟨u, hu⟩ = c₀ :=
        (ConnectedComponent.eq.mpr huw).trans hw_mk
      change iso.connectedComponentEquiv ((G.induce _).connectedComponentMk ⟨u, hu⟩) = C
      rw [hc_eq]
      exact iso.connectedComponentEquiv.apply_symm_apply C }

private lemma card_eq_supp_ncard_vertexCompsOn_compl_equiv [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) (S : Finset V) (K : G.vertexCompsOn (Finset.univ \ S)) :
    K.val.card = (vertexCompsOnComplEquivDeleteVerts G S K).supp.ncard := by
  classical
  let iso := induceComplIsoDeleteVertsTop G S
  let u := Classical.choose (mem_vertexCompsOn_iff.mp K.property)
  have spec := Classical.choose_spec (mem_vertexCompsOn_iff.mp K.property)
  let hu := spec.1
  have hKu : G.reachComp (Finset.univ \ S) u = K.val := spec.2
  change K.val.card =
    (iso.connectedComponentEquiv ((G.induce _).connectedComponentMk ⟨u, hu⟩)).supp.ncard
  have heq_supp :
      ((G.induce _).connectedComponentMk ⟨u, hu⟩).supp =
        iso.symm '' (iso.connectedComponentEquiv
          ((G.induce _).connectedComponentMk ⟨u, hu⟩)).supp := by
    ext x
    simp only [Set.mem_image, ConnectedComponent.mem_supp_iff,
      Iso.connectedComponentEquiv_apply, ConnectedComponent.map_mk, ConnectedComponent.eq]
    constructor
    · intro hx
      refine ⟨iso x, ?_, iso.symm_apply_apply x⟩
      exact hx.map iso.toHom
    · rintro ⟨y, hy, rfl⟩
      simpa using hy.map iso.symm.toHom
  have hncard_iso :
      (iso.connectedComponentEquiv ((G.induce _).connectedComponentMk ⟨u, hu⟩)).supp.ncard =
        ((G.induce _).connectedComponentMk ⟨u, hu⟩).supp.ncard := by
    rw [heq_supp, Set.ncard_image_of_injective _ iso.symm.injective]
  rw [hncard_iso]
  let f : K.val → ((G.induce _).connectedComponentMk ⟨u, hu⟩).supp := fun ⟨v, hv⟩ ↦
    let h := mem_reachComp_iff.mp (hKu.symm ▸ hv)
    ⟨⟨v, h.2.1⟩, (ConnectedComponent.mem_supp_iff _ _).mpr (ConnectedComponent.eq.mpr h.2.2.symm)⟩
  have hf_bij : Function.Bijective f := by
    refine ⟨fun ⟨v₁, _⟩ ⟨v₂, _⟩ h ↦ Subtype.ext (congrArg (fun x ↦ x.val.val) h),
      fun ⟨⟨v, hvU⟩, hvsupp⟩ ↦ ?_⟩
    have hreach : (G.induce _).Reachable ⟨v, hvU⟩ ⟨u, hu⟩ :=
      ConnectedComponent.exact ((ConnectedComponent.mem_supp_iff _ _).mp hvsupp)
    have hvK : v ∈ K.val := hKu ▸ mem_reachComp_iff.mpr ⟨hu, hvU, hreach.symm⟩
    exact ⟨⟨v, hvK⟩, rfl⟩
  rw [← Fintype.card_coe K.val, ← Nat.card_eq_fintype_card, ← Nat.card_coe_set_eq]
  exact Nat.card_congr (Equiv.ofBijective f hf_bij)

/-- Canonical bridge equating `G.oddComponentCount S` with the cardinality of Mathlib's
`((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe.oddComponents`. -/
theorem oddComponentCount_eq_ncard_oddComponents [Fintype V] (G : SimpleGraph V) (S : Finset V) :
    G.oddComponentCount S =
      ((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe.oddComponents.ncard := by
  classical
  rw [oddComponentCount_def]
  let e := vertexCompsOnComplEquivDeleteVerts G S
  let odds : Set (G.vertexCompsOn (Finset.univ \ S)) := {K | Odd K.val.card}
  have himg : e '' odds =
      ((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe.oddComponents := by
    ext C
    simp only [Set.mem_image, Set.mem_ofPred_eq, odds, oddComponents]
    constructor
    · rintro ⟨K, hK, rfl⟩
      simpa [card_eq_supp_ncard_vertexCompsOn_compl_equiv] using hK
    · intro hC
      refine ⟨e.symm C, ?_, e.apply_symm_apply C⟩
      have hcard := card_eq_supp_ncard_vertexCompsOn_compl_equiv G S (e.symm C)
      rw [e.apply_symm_apply C] at hcard
      simpa [hcard] using hC
  have hncard_odds :
      ((G.vertexCompsOn (Finset.univ \ S)).filter fun K ↦ Odd K.card).card = odds.ncard := by
    rw [← Set.ncard_coe_finset]
    let g : ↥((G.vertexCompsOn (Finset.univ \ S)).filter fun K ↦ Odd K.card) → odds :=
      fun ⟨K, hK⟩ ↦ ⟨⟨K, (Finset.mem_filter.mp hK).1⟩, (Finset.mem_filter.mp hK).2⟩
    have hg_bij : Function.Bijective g :=
      ⟨fun ⟨K₁, _⟩ ⟨K₂, _⟩ hab ↦ Subtype.ext (congrArg (fun x ↦ x.val.val) hab),
       fun ⟨⟨K, hK₁⟩, hK₂⟩ ↦ ⟨⟨K, Finset.mem_filter.mpr ⟨hK₁, hK₂⟩⟩, rfl⟩⟩
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact Nat.card_congr (Equiv.ofBijective g hg_bij)
  rw [hncard_odds, ← himg, Set.ncard_image_of_injective _ e.injective]

/-- Equivalence between Mathlib's `G.IsTutteViolator (S : Set V)` and
`S.card < G.oddComponentCount S`. -/
theorem isTutteViolator_finset_iff [Fintype V] (G : SimpleGraph V) (S : Finset V) :
    G.IsTutteViolator (S : Set V) ↔ S.card < G.oddComponentCount S := by
  rw [IsTutteViolator, Set.ncard_coe_finset, G.oddComponentCount_eq_ncard_oddComponents S]

/-- Equivalence between `G.oddComponentCount S ≤ S.card` and `¬ G.IsTutteViolator (S : Set V)`. -/
theorem oddComponentCount_le_iff_not_isTutteViolator [Fintype V] (G : SimpleGraph V)
    (S : Finset V) :
    G.oddComponentCount S ≤ S.card ↔ ¬ G.IsTutteViolator (S : Set V) := by
  rw [G.isTutteViolator_finset_iff S, not_lt]

end OddComponents

/-! ### 2. Bridge Between `Subgraph.IsPerfectMatching` and `IsMatchOn` -/

section PerfectMatchingBridge

variable {V W : Type*}

private lemma exists_isPerfectMatching_of_iso {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) :
    (∃ M : G.Subgraph, M.IsPerfectMatching) → ∃ M : H.Subgraph, M.IsPerfectMatching := by
  rintro ⟨M, hM⟩
  refine ⟨{
    verts := Set.univ
    Adj := fun x y ↦ M.Adj (φ.symm x) (φ.symm y)
    adj_sub := fun hxy ↦ by
      have hadj := M.adj_sub hxy
      rwa [φ.symm.map_adj_iff] at hadj
    edge_vert := fun _ ↦ Set.mem_univ _
    symm := ⟨fun _ _ hxy ↦ M.adj_symm hxy⟩
  }, ?_⟩
  rw [Subgraph.isPerfectMatching_iff] at hM ⊢
  intro w
  obtain ⟨u, hu, hu_uniq⟩ := hM (φ.symm w)
  refine ⟨φ u, by simpa using hu, fun y hy ↦ ?_⟩
  have hy' : φ.symm y = u := hu_uniq (φ.symm y) hy
  exact φ.symm.injective (hy'.trans (φ.symm_apply_apply u).symm)

/-- A graph isomorphism transports perfect matchings between simple graphs. -/
theorem Iso.exists_isPerfectMatching_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    (∃ M : G.Subgraph, M.IsPerfectMatching) ↔ ∃ M : H.Subgraph, M.IsPerfectMatching :=
  ⟨exists_isPerfectMatching_of_iso e, exists_isPerfectMatching_of_iso e.symm⟩

/-- A finite simple graph `G` has a spanning matching subgraph (`M.IsPerfectMatching`) if and
only if its maximum matching size on `Finset.univ` equals `Fintype.card V`. -/
theorem exists_isPerfectMatching_iff_maxMatchedOn_eq_card [Fintype V] (G : SimpleGraph V) :
    (∃ M : G.Subgraph, M.IsPerfectMatching) ↔ G.maxMatchedOn Finset.univ = Fintype.card V := by
  classical
  refine ⟨?_, ?_⟩
  · rintro ⟨M, hM_match, hM_span⟩
    let m : V → Option V := fun v ↦ some (hM_match (hM_span v)).choose
    have hm_spec : ∀ v : V, M.Adj v (hM_match (hM_span v)).choose := fun v ↦
      (hM_match (hM_span v)).choose_spec.1
    have hm_uniq : ∀ v w : V, M.Adj v w → w = (hM_match (hM_span v)).choose := fun v w hvw ↦
      (hM_match (hM_span v)).choose_spec.2 w hvw
    have hm : G.IsMatchOn Finset.univ m := by
      refine ⟨fun u v huv ↦ ?_, fun u v huv ↦ ?_⟩
      · simp only [m, Option.some.injEq] at huv
        subst huv
        exact ⟨Finset.mem_univ u, Finset.mem_univ _, M.adj_sub (hm_spec u)⟩
      · simp only [m, Option.some.injEq] at huv
        subst huv
        simp only [m, Option.some.injEq]
        exact (hm_uniq _ u (hm_spec u).symm).symm
    have hmatched : matchedOn Finset.univ m = Fintype.card V := by
      rw [matchedOn_def]
      have hfilt : Finset.univ.filter (fun v : V ↦ (m v).isSome) = Finset.univ := by
        ext v; simp [m]
      rw [hfilt, Finset.card_univ]
    exact le_antisymm (G.maxMatchedOn_le_card Finset.univ)
      (hmatched ▸ matchedOn_le_maxMatchedOn hm)
  · intro hmax
    obtain ⟨m, hm, hm_card⟩ := G.exists_isMatchOn_maxMatchedOn Finset.univ
    rw [hmax, matchedOn_def] at hm_card
    have hall_some : ∀ v : V, (m v).isSome := fun v ↦ by
      have hfilt : Finset.univ.filter (fun u : V ↦ (m u).isSome) = Finset.univ :=
        Finset.eq_univ_of_card _ hm_card
      have hv : v ∈ Finset.univ.filter (fun u : V ↦ (m u).isSome) := by
        rw [hfilt]; exact Finset.mem_univ v
      exact (Finset.mem_filter.mp hv).2
    refine ⟨{
      verts := Set.univ
      Adj := fun u v ↦ m u = some v
      adj_sub := fun huv ↦ (hm.1 _ _ huv).2.2
      edge_vert := fun _ ↦ Set.mem_univ _
      symm := ⟨fun u v huv ↦ hm.2 u v huv⟩
    }, fun v _ ↦ ?_, fun v ↦ Set.mem_univ v⟩
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hall_some v)
    exact ⟨w, hw, fun y hy ↦ (Option.some.inj (hw.symm.trans hy)).symm⟩

end PerfectMatchingBridge

/-! ### 3. Tutte's 1-Factor Theorem and Odd-Component Barrier Decomposition -/

section TutteTheorem

variable {V : Type*} [Fintype V]

private lemma even_sum_of_forall_even {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (h : ∀ x ∈ s, Even (f x)) : Even (∑ x ∈ s, f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Even.zero
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a t)).add
      (ih fun x hx ↦ h x (Finset.mem_insert_of_mem hx))

/-- Necessity direction of Tutte's theorem deduced from `Mathlib.Combinatorics.SimpleGraph.Tutte`:
if `G` has a perfect matching, then `G.oddComponentCount S ≤ S.card` for every `S : Finset V`. -/
theorem oddComponentCount_le_of_isPerfectMatching {G : SimpleGraph V} {M : G.Subgraph}
    (hM : M.IsPerfectMatching) (S : Finset V) :
    G.oddComponentCount S ≤ S.card :=
  (G.oddComponentCount_le_iff_not_isTutteViolator S).mpr
    (not_isTutteViolator_of_isPerfectMatching hM (S : Set V))

/-- **Tutte's 1-Factor Theorem** deduced from `SimpleGraph.tutte`
(`Mathlib.Combinatorics.SimpleGraph.Tutte`): a finite simple graph `G` admits a perfect matching
if and only if `G.oddComponentCount S ≤ S.card` for every vertex subset `S : Finset V`. -/
theorem exists_isPerfectMatching_iff_forall (G : SimpleGraph V) :
    (∃ M : G.Subgraph, M.IsPerfectMatching) ↔ ∀ S : Finset V, G.oddComponentCount S ≤ S.card := by
  classical
  rw [SimpleGraph.tutte]
  constructor
  · intro h S
    exact (G.oddComponentCount_le_iff_not_isTutteViolator S).mpr (h (S : Set V))
  · intro h U
    have hU : (U.toFinset : Set V) = U := Set.coe_toFinset U
    rw [← hU]
    exact (G.oddComponentCount_le_iff_not_isTutteViolator U.toFinset).mp (h U.toFinset)

private lemma oddComponentCount_parity [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
    (hall_odd : ∀ K ∈ G.vertexCompsOn (Finset.univ \ S), Odd K.card)
    (heven : Even (Fintype.card V)) (hgt : S.card < G.oddComponentCount S) :
    S.card + 2 ≤ G.oddComponentCount S := by
  obtain ⟨_, _, hdisj, hbiU⟩ := G.vertexCompsOn_props (Finset.univ \ S)
  have hfilt_eq : (G.vertexCompsOn (Finset.univ \ S)).filter (fun K ↦ Odd K.card) =
      G.vertexCompsOn (Finset.univ \ S) :=
    Finset.filter_true_of_mem hall_odd
  have hcard_sum : (Finset.univ \ S).card =
      ∑ K ∈ G.vertexCompsOn (Finset.univ \ S), K.card := by
    conv_lhs => rw [← hbiU]
    exact Finset.card_biUnion (fun K₁ hK₁ K₂ hK₂ hne ↦ hdisj hK₁ hK₂ hne)
  have hpar : Even ((Finset.univ \ S).card + G.oddComponentCount S) := by
    rw [hcard_sum, oddComponentCount_def, hfilt_eq, Finset.card_eq_sum_ones,
      ← Finset.sum_add_distrib]
    refine even_sum_of_forall_even _ _ fun K hK ↦ ?_
    obtain ⟨r, hr⟩ := hall_odd K hK
    exact ⟨r + 1, by omega⟩
  have hS_add : (Finset.univ \ S).card + S.card = Fintype.card V := by
    simpa using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
  obtain ⟨a, ha⟩ := heven
  obtain ⟨b, hb⟩ := hpar
  omega

/-- **Odd-component barrier decomposition**: if a finite simple graph `G` has no perfect
matching, there exists a vertex subset `S : Finset V` such that every connected component of
`G - S` has odd cardinality and `S.card < G.oddComponentCount S`. Moreover, if `Fintype.card V`
is even then `S.card + 2 ≤ G.oddComponentCount S`, and if `G` is also connected then
`1 ≤ S.card`. -/
theorem exists_all_oddComponents_of_not_exists_isPerfectMatching [DecidableEq V]
    {G : SimpleGraph V} (hno : ¬ ∃ M : G.Subgraph, M.IsPerfectMatching) :
    ∃ S : Finset V,
      (∀ K ∈ G.vertexCompsOn (Finset.univ \ S), Odd K.card) ∧
      S.card < G.oddComponentCount S ∧
      (Even (Fintype.card V) → S.card + 2 ≤ G.oddComponentCount S) ∧
      (Even (Fintype.card V) → G.Connected → 1 ≤ S.card) := by
  have hex0 : ∃ S : Finset V, S.card < G.oddComponentCount S := by
    by_contra hall
    push Not at hall
    exact hno ((exists_isPerfectMatching_iff_forall G).mpr hall)
  have hind : ∀ m : ℕ, ∀ S : Finset V, (Finset.univ \ S).card = m →
      S.card < G.oddComponentCount S →
      ∃ S' : Finset V, (∀ K ∈ G.vertexCompsOn (Finset.univ \ S'), Odd K.card) ∧
        S'.card < G.oddComponentCount S' := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro S hm hgt
      by_cases hall_odd : ∀ K ∈ G.vertexCompsOn (Finset.univ \ S), Odd K.card
      · exact ⟨S, hall_odd, hgt⟩
      · push Not at hall_odd
        obtain ⟨C, hC_comp, hC_even⟩ := hall_odd
        obtain ⟨hbasic, hclosed, hdisj, _⟩ := G.vertexCompsOn_props (Finset.univ \ S)
        obtain ⟨⟨v₀, hv₀C⟩, hC_sub, _⟩ := hbasic C hC_comp
        have hv₀_nS : v₀ ∈ Finset.univ \ S := hC_sub hv₀C
        let S₁ := insert v₀ S
        have hv₀_not_S : v₀ ∉ S := (Finset.mem_sdiff.mp hv₀_nS).2
        have hS₁_card : S₁.card = S.card + 1 := Finset.card_insert_of_notMem hv₀_not_S
        have hdiff_eq : Finset.univ \ S₁ = (Finset.univ \ S).erase v₀ := by
          ext x; simp [S₁]
        have hm₁ : (Finset.univ \ S₁).card < m := by
          rw [← hm, hdiff_eq]
          exact Finset.card_erase_lt_of_mem hv₀_nS
        have hkeep : (G.vertexCompsOn (Finset.univ \ S)).filter (fun K ↦ Odd K.card) ⊆
            (G.vertexCompsOn (Finset.univ \ S₁)).filter (fun K ↦ Odd K.card) := by
          intro K hK
          obtain ⟨hK_comp, hK_odd⟩ := Finset.mem_filter.mp hK
          have hKC_ne : K ≠ C := fun h ↦ (Nat.not_odd_iff_even.mpr hC_even) (h ▸ hK_odd)
          have hKC_disj : Disjoint K C := hdisj hK_comp hC_comp hKC_ne
          have hK_sub₁ : K ⊆ Finset.univ \ S₁ := by
            rw [hdiff_eq]
            intro x hxK
            exact Finset.mem_erase.mpr
              ⟨fun hxv ↦ Finset.disjoint_left.mp hKC_disj hxK (hxv ▸ hv₀C),
                (hbasic K hK_comp).2.1 hxK⟩
          have hsub_diff : Finset.univ \ S₁ ⊆ Finset.univ \ S := by
            rw [hdiff_eq]; exact Finset.erase_subset v₀ (Finset.univ \ S)
          exact Finset.mem_filter.mpr
            ⟨mem_vertexCompsOn_of_le_of_subset hsub_diff hK_comp hK_sub₁, hK_odd⟩
        have hCer_odd : Odd (C.erase v₀).card := by
          rw [Finset.card_erase_of_mem hv₀C]
          obtain ⟨r, hr⟩ := hC_even
          have hpos : 1 ≤ C.card := Finset.card_pos.mpr ⟨v₀, hv₀C⟩
          exact ⟨r - 1, by omega⟩
        obtain ⟨hbasicC, _, hdisjC, hbiUC⟩ := G.vertexCompsOn_props (C.erase v₀)
        have hex_K₀ : ∃ K₀ ∈ G.vertexCompsOn (C.erase v₀), Odd K₀.card := by
          by_contra hno_odd
          push Not at hno_odd
          have hsum_even : Even (∑ K ∈ G.vertexCompsOn (C.erase v₀), K.card) :=
            even_sum_of_forall_even _ _ hno_odd
          have hsum_eq : ∑ K ∈ G.vertexCompsOn (C.erase v₀), K.card = (C.erase v₀).card := by
            conv_rhs => rw [← hbiUC]
            exact (Finset.card_biUnion (fun K₁ hK₁ K₂ hK₂ hne ↦ hdisjC hK₁ hK₂ hne)).symm
          rw [hsum_eq] at hsum_even
          exact (Nat.not_odd_iff_even.mpr hsum_even) hCer_odd
        obtain ⟨K₀, hK₀_C, hK₀_odd⟩ := hex_K₀
        have hK₀_comp₁ : K₀ ∈ G.vertexCompsOn (Finset.univ \ S₁) := by
          have hCer_sub₁ : C.erase v₀ ⊆ Finset.univ \ S₁ := by
            rw [hdiff_eq]
            exact Finset.erase_subset_erase v₀ hC_sub
          refine mem_vertexCompsOn_of_subset hCer_sub₁ hK₀_C fun u huK₀ v hv_nS₁ huv ↦ ?_
          rw [hdiff_eq] at hv_nS₁
          obtain ⟨hv_ne, hv_nS⟩ := Finset.mem_erase.mp hv_nS₁
          have hvC : v ∈ C := hclosed C hC_comp u
            (Finset.mem_of_mem_erase ((hbasicC K₀ hK₀_C).2.1 huK₀)) v hv_nS huv
          exact Finset.mem_erase.mpr ⟨hv_ne, hvC⟩
        have hK₀_not_old :
            K₀ ∉ (G.vertexCompsOn (Finset.univ \ S)).filter (fun K ↦ Odd K.card) := by
          intro hmem
          have hK₀_old := (Finset.mem_filter.mp hmem).1
          have hneC : K₀ ≠ C := fun h ↦ (Nat.not_odd_iff_even.mpr hC_even) (h ▸ hK₀_odd)
          obtain ⟨w, hwK₀⟩ := (hbasicC K₀ hK₀_C).1
          have hwC : w ∈ C := Finset.mem_of_mem_erase ((hbasicC K₀ hK₀_C).2.1 hwK₀)
          exact Finset.disjoint_left.mp (hdisj hK₀_old hC_comp hneC) hwK₀ hwC
        have hcount_inc : G.oddComponentCount S + 1 ≤ G.oddComponentCount S₁ := by
          let oldF := (G.vertexCompsOn (Finset.univ \ S)).filter fun K ↦ Odd K.card
          let newF := (G.vertexCompsOn (Finset.univ \ S₁)).filter fun K ↦ Odd K.card
          have hK₀_new : K₀ ∈ newF := Finset.mem_filter.mpr ⟨hK₀_comp₁, hK₀_odd⟩
          have hsub_ins : insert K₀ oldF ⊆ newF := Finset.insert_subset hK₀_new hkeep
          calc
            G.oddComponentCount S + 1 = oldF.card + 1 := by rw [oddComponentCount_def]
            _ = (insert K₀ oldF).card := (Finset.card_insert_of_notMem hK₀_not_old).symm
            _ ≤ newF.card := Finset.card_le_card hsub_ins
            _ = G.oddComponentCount S₁ := by rw [oddComponentCount_def]
        exact ih (Finset.univ \ S₁).card hm₁ S₁ rfl (by omega)
  obtain ⟨S₀, hgt₀⟩ := hex0
  obtain ⟨S, hall_odd, hgt⟩ := hind (Finset.univ \ S₀).card S₀ rfl hgt₀
  refine ⟨S, hall_odd, hgt, fun heven ↦ oddComponentCount_parity hall_odd heven hgt, ?_⟩
  intro heven hconn
  by_contra h0
  push Not at h0
  have hS_emp : S = ∅ := Finset.card_eq_zero.mp (Nat.lt_one_iff.mp h0)
  have hdiff_univ : Finset.univ \ S = Finset.univ := by simp [hS_emp]
  have hind_walk : ∀ {a b : V} (p : G.Walk a b) (ha : a ∈ Finset.univ \ S)
      (hb : b ∈ Finset.univ \ S),
      (G.induce ((Finset.univ \ S : Finset V) : Set V)).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
    intro a b p
    induction p with
    | nil => intro _ _; exact Reachable.refl _
    | @cons x y z hxy _ ih =>
      intro hx hz
      have hy : y ∈ Finset.univ \ S := by simp [hdiff_univ]
      exact (Adj.reachable (show (G.induce _).Adj ⟨x, hx⟩ ⟨y, hy⟩ from hxy)).trans (ih hy hz)
  have hcomp_univ : ∀ K ∈ G.vertexCompsOn (Finset.univ \ S), K = Finset.univ := by
    intro K hK
    obtain ⟨w, _, rfl⟩ := mem_vertexCompsOn_iff.mp hK
    ext x
    simp only [Finset.mem_univ, iff_true, mem_reachComp_iff]
    have hw_mem : w ∈ Finset.univ \ S := by simp [hdiff_univ]
    have hx_mem : x ∈ Finset.univ \ S := by simp [hdiff_univ]
    obtain ⟨p⟩ := hconn w x
    exact ⟨hw_mem, hx_mem, hind_walk p hw_mem hx_mem⟩
  have hcard_le1 : (G.vertexCompsOn (Finset.univ \ S)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro K₁ hK₁ K₂ hK₂
    rw [hcomp_univ K₁ hK₁, hcomp_univ K₂ hK₂]
  have hodd_le1 : G.oddComponentCount S ≤ 1 := by
    rw [oddComponentCount_def]
    exact (Finset.card_filter_le _ _).trans hcard_le1
  have hge2 : 2 ≤ G.oddComponentCount S := by
    have h := oddComponentCount_parity hall_odd heven hgt
    have hc0 : S.card = 0 := Finset.card_eq_zero.mpr hS_emp
    omega
  omega

end TutteTheorem

/-! ### 4. Examples -/

section Examples

/-- The complete graph `K₂` (`⊤ : SimpleGraph (Fin 2)`) admits a perfect matching. -/
theorem exists_isPerfectMatching_top_fin_two :
    ∃ M : (⊤ : SimpleGraph (Fin 2)).Subgraph, M.IsPerfectMatching := by
  rw [exists_isPerfectMatching_iff_forall]
  intro S
  have hS : S.card ≤ 2 := by simpa using S.card_le_univ
  by_cases h0 : S.card = 0
  · have hSe : S = ∅ := Finset.card_eq_zero.mp h0
    subst hSe
    have hcomp : ((⊤ : SimpleGraph (Fin 2)).vertexCompsOn (Finset.univ \ ∅)).filter
        (fun K ↦ Odd K.card) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro K hK
      obtain ⟨⟨x, hxK⟩, _, _⟩ := ((⊤ : SimpleGraph (Fin 2)).vertexCompsOn_props
        (Finset.univ \ ∅)).1 K hK
      have hcl := ((⊤ : SimpleGraph (Fin 2)).vertexCompsOn_props (Finset.univ \ ∅)).2.1 K hK
      have hK_univ : K = Finset.univ := by
        ext y
        simp only [Finset.mem_univ, iff_true]
        fin_cases x <;> fin_cases y
        · exact hxK
        · exact hcl 0 hxK 1 (by simp) (by decide)
        · exact hcl 1 hxK 0 (by simp) (by decide)
        · exact hxK
      rw [hK_univ, Finset.card_univ, Fintype.card_fin]
      decide
    rw [oddComponentCount_def, hcomp, Finset.card_empty]
    exact Nat.zero_le _
  · rw [oddComponentCount_def]
    calc
      (((⊤ : SimpleGraph (Fin 2)).vertexCompsOn (Finset.univ \ S)).filter
          fun K ↦ Odd K.card).card
          ≤ ((⊤ : SimpleGraph (Fin 2)).vertexCompsOn (Finset.univ \ S)).card :=
            Finset.card_filter_le _ _
      _ ≤ (Finset.univ \ S).card := by
            rw [vertexCompsOn_def]
            exact Finset.card_image_le
      _ ≤ 1 := by
            have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
            simp at this; omega
      _ ≤ S.card := by omega

private lemma reachComp_completeBipartiteGraph_fin_one_three (i : Fin 3) :
    (completeBipartiteGraph (Fin 1) (Fin 3)).reachComp
      (Finset.univ \ ({Sum.inl 0} : Finset (Fin 1 ⊕ Fin 3))) (Sum.inr i) = {Sum.inr i} := by
  ext x
  simp only [mem_reachComp_iff, Finset.mem_singleton]
  refine ⟨fun ⟨_, _, hr⟩ ↦ ?_, fun hx ↦ ?_⟩
  · obtain ⟨p⟩ := hr
    cases p with
    | nil => rfl
    | @cons a b c hab _ =>
      exfalso
      have hb_ne : b.val ≠ Sum.inl 0 := by
        have hb2 := Finset.mem_sdiff.mp b.property
        simpa using hb2.2
      have hadj : (completeBipartiteGraph (Fin 1) (Fin 3)).Adj (Sum.inr i) b.val := hab
      rcases b with ⟨j | k, hb2⟩
      · fin_cases j; exact hb_ne rfl
      · simp at hadj
  · subst hx
    exact ⟨by simp, by simp, Reachable.refl _⟩

/-- The star graph `K_{1,3}` (`completeBipartiteGraph (Fin 1) (Fin 3)`) has no perfect matching,
witnessed by removing its center vertex `Sum.inl 0`. -/
theorem not_exists_isPerfectMatching_completeBipartiteGraph_fin_one_three :
    ¬ ∃ M : (completeBipartiteGraph (Fin 1) (Fin 3)).Subgraph, M.IsPerfectMatching := by
  intro ⟨M, hM⟩
  have hle := oddComponentCount_le_of_isPerfectMatching hM {Sum.inl 0}
  have hcardS : ({Sum.inl 0} : Finset (Fin 1 ⊕ Fin 3)).card = 1 := Finset.card_singleton _
  have hsub : ∀ i : Fin 3, ({Sum.inr i} : Finset (Fin 1 ⊕ Fin 3)) ∈
      ((completeBipartiteGraph (Fin 1) (Fin 3)).vertexCompsOn
        (Finset.univ \ {Sum.inl 0})).filter (fun K ↦ Odd K.card) := fun i ↦ by
    refine Finset.mem_filter.mpr ⟨?_, by simp⟩
    rw [← reachComp_completeBipartiteGraph_fin_one_three i]
    exact mem_vertexCompsOn_iff.mpr ⟨Sum.inr i, by simp, rfl⟩
  have h3_le : 3 ≤ (completeBipartiteGraph (Fin 1) (Fin 3)).oddComponentCount {Sum.inl 0} := by
    rw [oddComponentCount_def]
    have himg : (Finset.univ.image fun i : Fin 3 ↦ ({Sum.inr i} : Finset (Fin 1 ⊕ Fin 3))) ⊆
        ((completeBipartiteGraph (Fin 1) (Fin 3)).vertexCompsOn
          (Finset.univ \ {Sum.inl 0})).filter (fun K ↦ Odd K.card) := by
      intro K hK
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hK
      exact hsub i
    calc
      3 = (Finset.univ : Finset (Fin 3)).card := by simp
      _ = (Finset.univ.image fun i : Fin 3 ↦ ({Sum.inr i} : Finset (Fin 1 ⊕ Fin 3))).card :=
            (Finset.card_image_of_injective _ fun i j h ↦ by
              simpa using Finset.singleton_inj.mp h).symm
      _ ≤ (((completeBipartiteGraph (Fin 1) (Fin 3)).vertexCompsOn
            (Finset.univ \ {Sum.inl 0})).filter fun K ↦ Odd K.card).card :=
            Finset.card_le_card himg
  omega

end Examples

end SimpleGraph
