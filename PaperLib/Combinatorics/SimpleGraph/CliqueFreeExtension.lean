module

public import Mathlib.Algebra.Group.Defs
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import TauCeti.Combinatorics.SimpleGraph.ExtensionProperty
public import TauCeti.ModelTheory.Scott.RandomGraph

import Mathlib.Combinatorics.Colex
import Mathlib.Data.Nat.Pairing

/-!
# Clique-Free Extension Properties, Countable Universality, and Henson Graphs

This module develops the Fraïssé-theoretic and structural theory of the clique-free extension
property for simple graphs, unifying the Rado random graph and Henson's homogeneous `K_s`-free
graphs:

1. **Clique-free extension property** (`SimpleGraph.HasCliqueFreeExtensionProperty`): for every
   pair of disjoint finite vertex sets `A` and `B` such that `G[A]` is `(s - 1)`-clique-free,
   some vertex outside `B` is adjacent to every vertex of `A` and to no vertex of `B`.
2. **Countable universality** (`SimpleGraph.IsCountablyUniversal`,
   `SimpleGraph.IsCountablyUniversalCliqueFree`): embedding every finite graph (respectively every
   finite `K_s`-free graph) and extending every finite partial isomorphism to a graph
   automorphism.
3. **Back-and-forth characterization and uniqueness**: any two countable graphs with the
   extension property are isomorphic preserving any finite partial isomorphism
   (`SimpleGraph.HasExtensionProperty.exists_iso_extends`), and similarly for countable `K_s`-free
   graphs with the `K_s`-free extension property when `3 ≤ s`
   (`SimpleGraph.HasCliqueFreeExtensionProperty.exists_iso_extends`,
   `SimpleGraph.HasCliqueFreeExtensionProperty.nonempty_iso`). Consequently, countable
   universality is equivalent to the extension property.
4. **Henson's existence and non-Cayley theorems**: for every `s ≥ 3`, an explicit `K_s`-free
   countably universal graph on `ℕ` exists (`SimpleGraph.exists_isCountablyUniversalCliqueFree`),
   whereas for `s ≥ 4` no translation-invariant `K_s`-free graph on an abelian group can enjoy
   the `K_s`-free extension property
   (`SimpleGraph.not_hasCliqueFreeExtensionProperty_of_vaddInvariant`).

## Main declarations

* `SimpleGraph.HasCliqueFreeExtensionProperty`,
  `SimpleGraph.hasCliqueFreeExtensionProperty_def`,
  `SimpleGraph.hasCliqueFreeExtensionProperty_zero`,
  `SimpleGraph.hasCliqueFreeExtensionProperty_one`,
  `SimpleGraph.hasCliqueFreeExtensionProperty_iff_not_mem_union`,
  `SimpleGraph.hasCliqueFreeExtensionProperty_iff_unrestricted`,
  `SimpleGraph.hasCliqueFreeExtensionProperty_three_iff`,
  `SimpleGraph.Iso.hasCliqueFreeExtensionProperty_iff`.
* `SimpleGraph.IsCountablyUniversal`, `SimpleGraph.isCountablyUniversal_def`,
  `SimpleGraph.isCountablyUniversal_iff`, `SimpleGraph.Iso.isCountablyUniversal_iff`.
* `SimpleGraph.IsCountablyUniversalCliqueFree`, `SimpleGraph.isCountablyUniversalCliqueFree_def`,
  `SimpleGraph.isCountablyUniversalCliqueFree_iff`,
  `SimpleGraph.Iso.isCountablyUniversalCliqueFree_iff`.
* `SimpleGraph.HasCliqueFreeExtensionProperty.exists_adj_iff`,
  `SimpleGraph.HasCliqueFreeExtensionProperty.nonempty_embedding`.
* `SimpleGraph.HasExtensionProperty.exists_iso_extends`,
  `SimpleGraph.isCountablyUniversal_iff_hasExtensionProperty`.
* `SimpleGraph.HasCliqueFreeExtensionProperty.exists_iso_extends`,
  `SimpleGraph.HasCliqueFreeExtensionProperty.nonempty_iso`,
  `SimpleGraph.isCountablyUniversalCliqueFree_iff_hasCliqueFreeExtensionProperty`.
* `SimpleGraph.exists_isCountablyUniversalCliqueFree`.
* `SimpleGraph.not_hasCliqueFreeExtensionProperty_of_vaddInvariant`.

## References

* F. V. Petrov, A. M. Vershik, *Uncountable Graphs and Invariant Measures on the Set of
  Universal Countable Graphs*, arXiv:0804.3386 (2008) (source licensed under CC BY 3.0).
-/

public section

universe u v

namespace SimpleGraph

open FirstOrder FirstOrder.Language TauCeti

section Definitions

variable {V : Type u} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W}

private lemma not_cliqueFree_induce_of_subset {G : SimpleGraph V} {S A : Finset V} {k : ℕ}
    (hSA : ∀ v ∈ S, v ∈ A) (hS : G.IsNClique k S) : ¬ (G.induce A).CliqueFree k := by
  classical
  intro hA
  let T : Finset (A : Set V) := S.attach.map
    ⟨fun v ↦ ⟨v.val, hSA v.val v.property⟩, fun ⟨u, hu⟩ ⟨v,
      hv⟩ huv ↦ Subtype.ext (by simpa using huv)⟩
  have hT : (G.induce A).IsNClique k T := by
    rw [isNClique_induce_iff]
    convert hS using 2
    ext v
    constructor
    · intro hv
      obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hv
      obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hw
      exact u.property
    · intro hv
      exact Finset.mem_map.mpr ⟨⟨v, hSA v hv⟩,
        Finset.mem_map.mpr ⟨⟨v, hv⟩, Finset.mem_attach _ _, rfl⟩, rfl⟩
  exact hA T hT

/-! ### Clique-Free Extension Property -/

/-- A simple graph `G` has the **`s`-clique-free extension property** if for any disjoint finite
vertex sets `A` and `B` such that `G[A]` is `(s - 1)`-clique-free, there is a vertex outside `B`
adjacent to every vertex of `A` and to no vertex of `B`. -/
def HasCliqueFreeExtensionProperty (G : SimpleGraph V) (s : ℕ) : Prop :=
  ∀ A B : Finset V, Disjoint A B → (G.induce A).CliqueFree (s - 1) →
    ∃ z, z ∉ B ∧ (∀ u ∈ A, G.Adj z u) ∧ ∀ w ∈ B, ¬ G.Adj z w

/-- Definitional characterization of `SimpleGraph.HasCliqueFreeExtensionProperty`. -/
theorem hasCliqueFreeExtensionProperty_def {s : ℕ} :
    G.HasCliqueFreeExtensionProperty s ↔
      ∀ A B : Finset V, Disjoint A B → (G.induce A).CliqueFree (s - 1) →
        ∃ z, z ∉ B ∧ (∀ u ∈ A, G.Adj z u) ∧ ∀ w ∈ B, ¬ G.Adj z w :=
  Iff.rfl

/-- Every simple graph trivially has the `0`-clique-free extension property. -/
@[simp]
theorem hasCliqueFreeExtensionProperty_zero (G : SimpleGraph V) :
    G.HasCliqueFreeExtensionProperty 0 :=
  fun _ _ _ hA ↦ (not_cliqueFree_zero hA).elim

/-- Every simple graph trivially has the `1`-clique-free extension property. -/
@[simp]
theorem hasCliqueFreeExtensionProperty_one (G : SimpleGraph V) :
    G.HasCliqueFreeExtensionProperty 1 :=
  fun _ _ _ hA ↦ (not_cliqueFree_zero hA).elim

/-- Any witness for `HasCliqueFreeExtensionProperty` automatically lies outside `A ∪ B`. -/
theorem hasCliqueFreeExtensionProperty_iff_not_mem_union {s : ℕ} :
    G.HasCliqueFreeExtensionProperty s ↔
      ∀ A B : Finset V, Disjoint A B → (G.induce A).CliqueFree (s - 1) →
        ∃ z, z ∉ A ∧ z ∉ B ∧ (∀ u ∈ A, G.Adj z u) ∧ ∀ w ∈ B, ¬ G.Adj z w := by
  refine ⟨fun h A B hAB hA ↦ ?_, fun h A B hAB hA ↦ ?_⟩
  · obtain ⟨z, hzB, hza, hzb⟩ := hasCliqueFreeExtensionProperty_def.mp h A B hAB hA
    exact ⟨z, fun hzA ↦ G.loopless.irrefl z (hza z hzA), hzB, hza, hzb⟩
  · obtain ⟨z, _, hzB, hza, hzb⟩ := h A B hAB hA
    exact ⟨z, hzB, hza, hzb⟩

private lemma cliqueFree_induce_insert_isolated [DecidableEq V] {s : ℕ} (hs : 3 ≤ s)
    {A : Finset V} (hA : (G.induce A).CliqueFree (s - 1)) {y : V}
    (hyA : ∀ u ∈ A, ¬ G.Adj y u) :
    (G.induce (insert y A : Finset V)).CliqueFree (s - 1) := by
  intro T hT
  let S : Finset V := T.map (.subtype _)
  have hS : G.IsNClique (s - 1) S := (isNClique_induce_iff _ T (s - 1)).mp hT
  have hSsub : ∀ v ∈ S, v ∈ insert y A := fun v hv ↦
    let ⟨w, _, hw⟩ := Finset.mem_map.mp hv; hw ▸ w.property
  have hy_not_mem : y ∉ S := by
    intro hyS
    have hcard : 1 < S.card := by have := hS.card_eq; omega
    obtain ⟨w, hwS, hwy⟩ := Finset.exists_mem_ne hcard y
    have hwA : w ∈ A := by
      rcases Finset.mem_insert.mp (hSsub w hwS) with rfl | hw
      · exact (hwy rfl).elim
      · exact hw
    exact hyA w hwA (hS.isClique hyS hwS hwy.symm)
  have hSA : ∀ v ∈ S, v ∈ A := fun v hv ↦
    (Finset.mem_insert.mp (hSsub v hv)).elim (fun h ↦ (hy_not_mem (h ▸ hv)).elim) id
  exact not_cliqueFree_induce_of_subset hSA hS hA

/-- For `s ≥ 3`, omitting the non-membership condition `z ∉ B` gives an equivalent property. -/
theorem hasCliqueFreeExtensionProperty_iff_unrestricted {s : ℕ} (hs : 3 ≤ s) :
    G.HasCliqueFreeExtensionProperty s ↔
      ∀ A B : Finset V, Disjoint A B → (G.induce A).CliqueFree (s - 1) →
        ∃ z, (∀ u ∈ A, G.Adj z u) ∧ ∀ w ∈ B, ¬ G.Adj z w := by
  classical
  refine ⟨fun h A B hAB hA ↦ ?_, fun h A B hAB hA ↦ ?_⟩
  · obtain ⟨z, _, hza, hzb⟩ := hasCliqueFreeExtensionProperty_def.mp h A B hAB hA
    exact ⟨z, hza, hzb⟩
  · let S : Finset V := A ∪ B
    let I₀ : Finset V := S.filter fun u ↦ ∀ v ∈ S, ¬ G.Adj u v
    have h_empty_cf : (G.induce (∅ : Finset V)).CliqueFree (s - 1) := by
      simpa using (cliqueFree_of_card_lt (G := G.induce (∅ : Finset V))
        (by simp; omega : Fintype.card (∅ : Finset V) < s - 1))
    have hy_exists : ∃ y : V, y ∉ S ∧ ∀ v ∈ S, ¬ G.Adj y v := by
      by_cases hI : I₀ = ∅
      · obtain ⟨y, _, hyS⟩ := h ∅ S (Finset.disjoint_empty_left S) h_empty_cf
        refine ⟨y, fun hy_mem ↦ ?_, hyS⟩
        have hyI : y ∈ I₀ := Finset.mem_filter.mpr ⟨hy_mem, hyS⟩
        rw [hI] at hyI
        simp at hyI
      · have hI_ne : I₀.Nonempty := Finset.ne_empty_iff_nonempty.mp hI
        have hI_cf : (G.induce I₀).CliqueFree (s - 1) := by
          have hbot : G.induce I₀ = ⊥ := by
            ext ⟨u, hu⟩ ⟨v, hv⟩
            simp only [induce_adj, bot_adj, iff_false]
            have huI := (Finset.mem_filter.mp hu).2
            exact huI v (Finset.mem_filter.mp hv).1
          rw [hbot]
          exact cliqueFree_bot (by omega)
        have hdisjI : Disjoint I₀ (S \ I₀) :=
          Finset.disjoint_left.mpr fun _ hx hy ↦ (Finset.mem_sdiff.mp hy).2 hx
        obtain ⟨z₁, hz₁I, _⟩ := h I₀ (S \ I₀) hdisjI hI_cf
        have hz₁_not_S : z₁ ∉ S := by
          intro hz₁_mem
          obtain ⟨u₀, hu₀⟩ := hI_ne
          exact (Finset.mem_filter.mp hu₀).2 z₁ hz₁_mem (hz₁I u₀ hu₀).symm
        let S' : Finset V := insert z₁ S
        obtain ⟨y, _, hyS'⟩ := h ∅ S' (Finset.disjoint_empty_left S') h_empty_cf
        have hy_not_S' : y ∉ S' := by
          intro hy_mem
          rcases Finset.mem_insert.mp hy_mem with rfl | hyS
          · obtain ⟨u₀, hu₀⟩ := hI_ne
            exact hyS' u₀ (Finset.mem_insert_of_mem (Finset.mem_filter.mp hu₀).1) (hz₁I u₀ hu₀)
          · by_cases hyI : y ∈ I₀
            · exact hyS' z₁ (Finset.mem_insert_self z₁ S) (hz₁I y hyI).symm
            · have hy_not_all : ¬ ∀ v ∈ S, ¬ G.Adj y v := fun hall ↦
                hyI (Finset.mem_filter.mpr ⟨hyS, hall⟩)
              push Not at hy_not_all
              obtain ⟨v, hvS, hyv⟩ := hy_not_all
              exact hyS' v (Finset.mem_insert_of_mem hvS) hyv
        exact ⟨y, fun hyS ↦ hy_not_S' (Finset.mem_insert_of_mem hyS),
          fun v hvS ↦ hyS' v (Finset.mem_insert_of_mem hvS)⟩
    obtain ⟨y, hyS, hy_noadj⟩ := hy_exists
    have hyB_not : y ∉ B := fun hyB ↦ hyS (Finset.mem_union_right A hyB)
    have hdisj' : Disjoint (insert y A) B := Finset.disjoint_insert_left.mpr ⟨hyB_not, hAB⟩
    have hcf' : (G.induce (insert y A : Finset V)).CliqueFree (s - 1) :=
      cliqueFree_induce_insert_isolated hs hA fun u huA ↦ hy_noadj u (Finset.mem_union_left B huA)
    obtain ⟨z, hzA', hzB⟩ := h (insert y A) B hdisj' hcf'
    refine ⟨z, fun hzB_mem ↦ ?_, fun u huA ↦ hzA' u (Finset.mem_insert_of_mem huA), hzB⟩
    have hzy : G.Adj z y := hzA' y (Finset.mem_insert_self y A)
    exact hy_noadj z (Finset.mem_union_right A hzB_mem) hzy.symm

/-- For `s = 3`, the clique-free extension property reduces to demanding an independent set
`A`. -/
theorem hasCliqueFreeExtensionProperty_three_iff :
    G.HasCliqueFreeExtensionProperty 3 ↔
      ∀ A B : Finset V, Disjoint A B → (∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v) →
        ∃ z, z ∉ B ∧ (∀ u ∈ A, G.Adj z u) ∧ ∀ w ∈ B, ¬ G.Adj z w := by
  refine forall₂_congr fun A B ↦ forall_congr' fun _ ↦ ?_
  have hcf_iff : (G.induce A).CliqueFree 2 ↔ ∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v := by
    rw [cliqueFree_two]
    constructor
    · intro h u hu v hv huv
      have : (G.induce A).Adj ⟨u, hu⟩ ⟨v, hv⟩ := huv
      rw [h] at this
      exact this
    · intro h
      ext ⟨u, hu⟩ ⟨v, hv⟩
      simp [h u hu v hv]
  simpa using imp_congr_left hcf_iff

private lemma iso_induce_finset_cliqueFree {e : G ≃g H} {A : Finset V} {k : ℕ} :
    (G.induce A).CliqueFree k ↔
      (H.induce (A.map e.toEquiv.toEmbedding)).CliqueFree k := by
  have hbij : Set.BijOn e (A : Set V) ((A.map e.toEquiv.toEmbedding : Finset W) : Set W) := by
    rw [Finset.coe_map]
    exact e.injective.injOn.bijOn_image
  let eA : G.induce A ≃g H.induce (A.map e.toEquiv.toEmbedding) := e.induce hbij
  exact ⟨fun h ↦ h.comap eA.symm.toEmbedding.isContained,
    fun h ↦ h.comap eA.toEmbedding.isContained⟩

private lemma hasCliqueFreeExtensionProperty_of_iso (e : G ≃g H) {s : ℕ}
    (hG : G.HasCliqueFreeExtensionProperty s) : H.HasCliqueFreeExtensionProperty s := by
  intro A B hAB hA
  let A₀ : Finset V := A.map e.symm.toEquiv.toEmbedding
  let B₀ : Finset V := B.map e.symm.toEquiv.toEmbedding
  have hdisj : Disjoint A₀ B₀ := by
    rw [Finset.disjoint_left]
    intro v hvA hvB
    obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_map.mp hvA
    obtain ⟨u₂, hu₂, h12⟩ := Finset.mem_map.mp hvB
    have hu : u₁ = u₂ := e.symm.injective h12.symm
    exact Finset.disjoint_left.mp hAB hu₁ (hu ▸ hu₂)
  have hA₀ : (G.induce A₀).CliqueFree (s - 1) := by
    have hmap : A₀.map e.toEquiv.toEmbedding = A := by
      ext w
      constructor
      · intro hw
        obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hw
        obtain ⟨w', hw', rfl⟩ := Finset.mem_map.mp hv
        simpa using hw'
      · intro hw
        exact Finset.mem_map.mpr
          ⟨e.symm w, Finset.mem_map.mpr ⟨w, hw, rfl⟩, e.apply_symm_apply w⟩
    rwa [iso_induce_finset_cliqueFree (e := e), hmap]
  obtain ⟨z, hzB₀, hzA₀, hznB₀⟩ := hasCliqueFreeExtensionProperty_def.mp hG A₀ B₀ hdisj hA₀
  refine ⟨e z, fun hzB ↦ hzB₀ ?_, fun u huA ↦ ?_, fun w hwB ↦ ?_⟩
  · exact Finset.mem_map.mpr ⟨e z, hzB, e.symm_apply_apply z⟩
  · rw [← e.apply_symm_apply u, e.map_rel_iff]
    exact hzA₀ (e.symm u) (Finset.mem_map.mpr ⟨u, huA, rfl⟩)
  · rw [← e.apply_symm_apply w, e.map_rel_iff]
    exact hznB₀ (e.symm w) (Finset.mem_map.mpr ⟨w, hwB, rfl⟩)

/-- Graph isomorphisms preserve the clique-free extension property. -/
theorem Iso.hasCliqueFreeExtensionProperty_iff (e : G ≃g H) {s : ℕ} :
    G.HasCliqueFreeExtensionProperty s ↔ H.HasCliqueFreeExtensionProperty s :=
  ⟨hasCliqueFreeExtensionProperty_of_iso e, hasCliqueFreeExtensionProperty_of_iso e.symm⟩

/-! ### Countable Universality -/

/-- A simple graph `G` is **countably universal** (homogeneous-universal for finite graphs) if
every finite simple graph embeds into `G` and every isomorphism between finite induced subgraphs
of `G` extends to an automorphism of `G`. -/
def IsCountablyUniversal (G : SimpleGraph V) : Prop :=
  (∀ (n : ℕ) (H : SimpleGraph (Fin n)), Nonempty (H ↪g G)) ∧
    ∀ (A B : Finset V) (φ : G.induce A ≃g G.induce B),
      ∃ Φ : G ≃g G, ∀ x : A, Φ x.val = (φ x).val

/-- Logical characterization of `SimpleGraph.IsCountablyUniversal`. -/
@[simp, grind =]
theorem isCountablyUniversal_iff :
    G.IsCountablyUniversal ↔
      (∀ (n : ℕ) (H : SimpleGraph (Fin n)), Nonempty (H ↪g G)) ∧
        ∀ (A B : Finset V) (φ : G.induce A ≃g G.induce B),
          ∃ Φ : G ≃g G, ∀ x : A, Φ x.val = (φ x).val :=
  Iff.rfl

/-- Definitional equality for `SimpleGraph.IsCountablyUniversal`. -/
theorem isCountablyUniversal_def (G : SimpleGraph V) :
    G.IsCountablyUniversal =
      ((∀ (n : ℕ) (H : SimpleGraph (Fin n)), Nonempty (H ↪g G)) ∧
        ∀ (A B : Finset V) (φ : G.induce A ≃g G.induce B),
          ∃ Φ : G ≃g G, ∀ x : A, Φ x.val = (φ x).val) :=
  propext isCountablyUniversal_iff

/-- A simple graph `G` is **countably `s`-clique-free universal** if `G` is `s`-clique-free,
every finite `s`-clique-free graph embeds into `G`, and every isomorphism between finite induced
subgraphs of `G` extends to an automorphism of `G`. -/
def IsCountablyUniversalCliqueFree (G : SimpleGraph V) (s : ℕ) : Prop :=
  G.CliqueFree s ∧
    (∀ (n : ℕ) (H : SimpleGraph (Fin n)), H.CliqueFree s → Nonempty (H ↪g G)) ∧
    ∀ (A B : Finset V) (φ : G.induce A ≃g G.induce B),
      ∃ Φ : G ≃g G, ∀ x : A, Φ x.val = (φ x).val

/-- Logical characterization of `SimpleGraph.IsCountablyUniversalCliqueFree`. -/
@[simp, grind =]
theorem isCountablyUniversalCliqueFree_iff {s : ℕ} :
    G.IsCountablyUniversalCliqueFree s ↔
      G.CliqueFree s ∧
        (∀ (n : ℕ) (H : SimpleGraph (Fin n)), H.CliqueFree s → Nonempty (H ↪g G)) ∧
        ∀ (A B : Finset V) (φ : G.induce A ≃g G.induce B),
          ∃ Φ : G ≃g G, ∀ x : A, Φ x.val = (φ x).val :=
  Iff.rfl

/-- Definitional equality for `SimpleGraph.IsCountablyUniversalCliqueFree`. -/
theorem isCountablyUniversalCliqueFree_def (G : SimpleGraph V) (s : ℕ) :
    G.IsCountablyUniversalCliqueFree s =
      (G.CliqueFree s ∧
        (∀ (n : ℕ) (H : SimpleGraph (Fin n)), H.CliqueFree s → Nonempty (H ↪g G)) ∧
        ∀ (A B : Finset V) (φ : G.induce A ≃g G.induce B),
          ∃ Φ : G ≃g G, ∀ x : A, Φ x.val = (φ x).val) :=
  propext isCountablyUniversalCliqueFree_iff

private lemma iso_extend_aut_transfer (e : G ≃g H)
    (hext : ∀ (A B : Finset V) (φ : G.induce A ≃g G.induce B),
      ∃ Φ : G ≃g G, ∀ x : A, Φ x.val = (φ x).val)
    (A' B' : Finset W) (φ' : H.induce A' ≃g H.induce B') :
    ∃ Φ' : H ≃g H, ∀ x : A', Φ' x.val = (φ' x).val := by
  let A : Finset V := A'.map e.symm.toEquiv.toEmbedding
  let B : Finset V := B'.map e.symm.toEquiv.toEmbedding
  have hbijA : Set.BijOn e.symm (A' : Set W) (A : Set V) := by
    rw [Finset.coe_map]
    exact e.symm.injective.injOn.bijOn_image
  have hbijB : Set.BijOn e.symm (B' : Set W) (B : Set V) := by
    rw [Finset.coe_map]
    exact e.symm.injective.injOn.bijOn_image
  let eA : H.induce A' ≃g G.induce A := e.symm.induce hbijA
  let eB : H.induce B' ≃g G.induce B := e.symm.induce hbijB
  let φ : G.induce A ≃g G.induce B := (eA.symm.trans φ').trans eB
  obtain ⟨Φ, hΦ⟩ := hext A B φ
  refine ⟨(e.symm.trans Φ).trans e, fun x ↦ ?_⟩
  have hx := hΦ (eA x)
  have hφx : (φ (eA x)).val = e.symm (φ' x).val := by
    dsimp [φ]
    rw [eA.symm_apply_apply]
    rfl
  change e (Φ (eA x).val) = (φ' x).val
  rw [hx, hφx, e.apply_symm_apply]

/-- Graph isomorphisms preserve countable universality. -/
theorem Iso.isCountablyUniversal_iff (e : G ≃g H) :
    G.IsCountablyUniversal ↔ H.IsCountablyUniversal := by
  constructor
  · intro hG
    rw [SimpleGraph.isCountablyUniversal_iff (G := G)] at hG
    rw [SimpleGraph.isCountablyUniversal_iff (G := H)]
    refine ⟨fun n K ↦ ?_, iso_extend_aut_transfer e hG.2⟩
    obtain ⟨f⟩ := hG.1 n K
    exact ⟨e.toEmbedding.comp f⟩
  · intro hH
    rw [SimpleGraph.isCountablyUniversal_iff (G := H)] at hH
    rw [SimpleGraph.isCountablyUniversal_iff (G := G)]
    refine ⟨fun n K ↦ ?_, iso_extend_aut_transfer e.symm hH.2⟩
    obtain ⟨f⟩ := hH.1 n K
    exact ⟨e.symm.toEmbedding.comp f⟩

/-- Graph isomorphisms preserve countable `s`-clique-free universality. -/
theorem Iso.isCountablyUniversalCliqueFree_iff (e : G ≃g H) {s : ℕ} :
    G.IsCountablyUniversalCliqueFree s ↔ H.IsCountablyUniversalCliqueFree s := by
  constructor
  · intro hG
    rw [SimpleGraph.isCountablyUniversalCliqueFree_iff (G := G)] at hG
    rw [SimpleGraph.isCountablyUniversalCliqueFree_iff (G := H)]
    refine ⟨hG.1.comap e.symm.toEmbedding.isContained, fun n K hK ↦ ?_,
      iso_extend_aut_transfer e hG.2.2⟩
    obtain ⟨f⟩ := hG.2.1 n K hK
    exact ⟨e.toEmbedding.comp f⟩
  · intro hH
    rw [SimpleGraph.isCountablyUniversalCliqueFree_iff (G := H)] at hH
    rw [SimpleGraph.isCountablyUniversalCliqueFree_iff (G := G)]
    refine ⟨hH.1.comap e.toEmbedding.isContained, fun n K hK ↦ ?_,
      iso_extend_aut_transfer e.symm hH.2.2⟩
    obtain ⟨f⟩ := hH.2.1 n K hK
    exact ⟨e.symm.toEmbedding.comp f⟩

/-! ### Finite Pattern Realization and Embeddings -/

namespace HasCliqueFreeExtensionProperty

/-- Over any tuple of vertices, a graph with the `s`-clique-free extension property realizes every
compatible adjacency pattern whose active target set is `(s - 1)`-clique-free. -/
theorem exists_adj_iff [DecidableEq V] {s : ℕ} (hG : G.HasCliqueFreeExtensionProperty s)
    {n : ℕ} (a : Fin n → V) (p : Fin n → Prop) [DecidablePred p]
    (hp : ∀ i j, a i = a j → (p i ↔ p j))
    (hcf : (G.induce ((Finset.univ.filter p).image a)).CliqueFree (s - 1)) :
    ∃ x, (∀ i, x ≠ a i) ∧ ∀ i, G.Adj x (a i) ↔ p i := by
  obtain ⟨x, hxt, hs, ht⟩ := hasCliqueFreeExtensionProperty_def.mp hG
    ((Finset.univ.filter p).image a) ((Finset.univ.filter fun i ↦ ¬ p i).image a) (by
      simp only [Finset.disjoint_left, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and]
      rintro _ ⟨i, hi, rfl⟩ ⟨j, hj, hji⟩
      exact hj ((hp j i hji).mpr hi)) hcf
  have hadj (i : Fin n) : G.Adj x (a i) ↔ p i := by
    by_cases hi : p i
    · exact iff_of_true (hs _ (Finset.mem_image_of_mem _ (by simpa using hi))) hi
    · exact iff_of_false (ht _ (Finset.mem_image_of_mem _ (by simpa using hi))) hi
  refine ⟨x, fun i ↦ ?_, hadj⟩
  by_cases hi : p i
  · exact ((hadj i).mpr hi).ne
  · rintro rfl
    exact hxt (Finset.mem_image_of_mem _ (by simpa using hi))

/-- Any graph with the `s`-clique-free extension property embeds every finite `s`-clique-free
graph. -/
theorem nonempty_embedding {s : ℕ} (hG : G.HasCliqueFreeExtensionProperty s) :
    ∀ (n : ℕ) (H : SimpleGraph (Fin n)), H.CliqueFree s → Nonempty (H ↪g G)
  | 0, _, _ => ⟨⟨⟨Fin.elim0, fun {a} ↦ a.elim0⟩, fun {a} ↦ a.elim0⟩⟩
  | n + 1, H, hH => by
    classical
    rcases Nat.eq_zero_or_pos s with rfl | hs_pos
    · exact (not_cliqueFree_zero hH).elim
    let H' : SimpleGraph (Fin n) := H.comap Fin.castSucc
    let castEmb : Fin n ↪ Fin (n + 1) := ⟨Fin.castSucc, Fin.castSucc_injective n⟩
    have hH' : H'.CliqueFree s :=
      hH.comap (Embedding.comap castEmb H).isContained
    obtain ⟨f⟩ := nonempty_embedding hG n H' hH'
    let p : Fin n → Prop := fun i ↦ H.Adj (Fin.last n) i.castSucc
    have hp : ∀ i j, f i = f j → (p i ↔ p j) := by
      intro i j hij
      obtain rfl := f.injective hij
      rfl
    have hcf : (G.induce ((Finset.univ.filter p).image f)).CliqueFree (s - 1) := by
      intro T hT
      let S : Finset V := T.map (.subtype _)
      have hS : G.IsNClique (s - 1) S := (isNClique_induce_iff _ T (s - 1)).mp hT
      have hSsub : S ⊆ (Finset.univ.filter p).image f := fun v hv ↦
        let ⟨w, _, hw⟩ := Finset.mem_map.mp hv; hw ▸ w.property
      let I : Finset (Fin n) := Finset.univ.filter fun i ↦ f i ∈ S
      have hIf_eq : I.image f = S := by
        ext v
        simp only [I, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨i, hi, h⟩ ↦ h ▸ hi, fun hv ↦
          let ⟨i, _, hi⟩ := Finset.mem_image.mp (hSsub hv)
          ⟨i, by simpa [hi] using hv, hi⟩⟩
      have hIcard : I.card = s - 1 := by
        rw [← Finset.card_image_of_injective I f.injective, hIf_eq, hS.card_eq]
      have hIcl : H'.IsClique (I : Set (Fin n)) := fun i hi j hj hij ↦
        f.map_adj_iff.mp (hS.isClique (Finset.mem_filter.mp hi).2
          (Finset.mem_filter.mp hj).2 (f.injective.ne hij))
      let K₀ : Finset (Fin (n + 1)) := I.map castEmb
      have hK₀ : H.IsNClique (s - 1) K₀ := by
        refine ⟨fun u hu v hv huv ↦ ?_, by simp [K₀, hIcard]⟩
        obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hu
        obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hv
        exact hIcl hi hj (fun h ↦ huv (congrArg Fin.castSucc h))
      have hlast_adj : ∀ u ∈ K₀, H.Adj (Fin.last n) u := by
        intro u hu
        obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hu
        have hfi : f i ∈ (Finset.univ.filter p).image f := hSsub (Finset.mem_filter.mp hi).2
        obtain ⟨j, hj, hji⟩ := Finset.mem_image.mp hfi
        obtain rfl := f.injective hji
        exact (Finset.mem_filter.mp hj).2
      have hKs : H.IsNClique s (insert (Fin.last n) K₀) := by
        rw [show s = (s - 1) + 1 by omega]
        exact hK₀.insert hlast_adj
      exact hH _ hKs
    obtain ⟨x, hxne, hxadj⟩ := hG.exists_adj_iff f p hp hcf
    let emb : Fin (n + 1) ↪ V := ⟨Fin.snoc f x, fun i j hij ↦ by
      induction i using Fin.lastCases <;> induction j using Fin.lastCases
      · rfl
      · exact (hxne _ (by simpa using hij)).elim
      · exact (hxne _ (by simpa using hij.symm)).elim
      · exact congrArg Fin.castSucc (f.injective (by simpa using hij))⟩
    refine ⟨⟨emb, fun {i j} ↦ ?_⟩⟩
    change G.Adj (Fin.snoc (α := fun _ ↦ V) f x i) (Fin.snoc (α := fun _ ↦ V) f x j) ↔
      H.Adj i j
    induction i using Fin.lastCases <;> induction j using Fin.lastCases
    · simp
    · simp [hxadj, p]
    · simp [hxadj, p, G.adj_comm, H.adj_comm]
    · simp [H']

end HasCliqueFreeExtensionProperty

/-! ### Back-and-Forth Isomorphism Extension -/

private theorem exists_iso_extends_of_isExtensionPair [Countable V] [Countable W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (hGH : let := G.structure; let := H.structure; Language.graph.IsExtensionPair V W)
    (hHG : let := G.structure; let := H.structure; Language.graph.IsExtensionPair W V)
    {A : Finset V} {B : Finset W} (φ : G.induce A ≃g H.induce B) :
    ∃ Φ : G ≃g H, ∀ x : A, Φ x.val = (φ x).val := by
  classical
  let := G.structure
  let := H.structure
  let n : ℕ := A.card
  let eA : A ≃ Fin n := A.equivFin
  let a : Fin n → V := fun i ↦ (eA.symm i).val
  let b : Fin n → W := fun i ↦ (φ (eA.symm i)).val
  have hab : SameAtomicType (L := Language.graph) a b := by
    rw [sameAtomicType_iff]
    refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
    · constructor
      · intro hij
        have hij' : eA.symm i = eA.symm j := Subtype.ext hij
        dsimp only [b]
        rw [hij']
      · intro hij
        have hij' : φ (eA.symm i) = φ (eA.symm j) := Subtype.ext hij
        dsimp only [a]
        rw [φ.injective hij']
    · exact (φ.map_rel_iff (a := eA.symm i) (b := eA.symm j)).symm
  obtain ⟨g, a', ha', hb', _⟩ := hab.exists_fgEquiv
  obtain ⟨e, hge⟩ := exists_le_equiv_of_cg (S := Set.univ)
    (fun f _ m ↦ let ⟨k, hm, hfk⟩ := hGH f m; ⟨k, Set.mem_univ k, hm, hfk⟩)
    (fun f _ y ↦ let ⟨k, hy, hfk⟩ := hHG.cod f y; ⟨k, Set.mem_univ k, hy, hfk⟩)
    (Set.mem_univ g) Structure.cg_of_countable Structure.cg_of_countable
  let Φ : G ≃g H := ⟨e.toEquiv, fun {u v} ↦ e.map_rel Language.adj ![u, v]⟩
  refine ⟨Φ, fun x ↦ ?_⟩
  let i : Fin n := eA x
  have hax : a i = x.val := congrArg Subtype.val (eA.symm_apply_apply x)
  have hbx : b i = (φ x).val := congrArg (fun u ↦ (φ u).val) (eA.symm_apply_apply x)
  have hxdom : x.val ∈ g.val.dom := (hax ▸ ha' i) ▸ (a' i).property
  have he_eq := PartialEquiv.toEquiv_apply_of_le hge hxdom
  have ha'_eq : a' i = ⟨x.val, hxdom⟩ := Subtype.ext ((ha' i).trans hax)
  have hΦx : Φ x.val = (e.toEmbedding.toPartialEquiv.toEquiv
      ⟨x.val, PartialEquiv.dom_le_dom hge hxdom⟩ : W) := rfl
  rw [hΦx, he_eq, ← ha'_eq]
  exact (hb' i).trans hbx

/-- Any finite partial isomorphism between two countable graphs with the extension property
extends to a full graph isomorphism. -/
theorem HasExtensionProperty.exists_iso_extends [Countable V] [Countable W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.HasExtensionProperty) (hH : H.HasExtensionProperty)
    {A : Finset V} {B : Finset W} (φ : G.induce A ≃g H.induce B) :
    ∃ Φ : G ≃g H, ∀ x : A, Φ x.val = (φ x).val :=
  exists_iso_extends_of_isExtensionPair (hH.isExtensionPair G) (hG.isExtensionPair H) φ

private theorem isExtensionPair_of_cliqueFree {G : SimpleGraph V} {H : SimpleGraph W} {s : ℕ}
    (hs : 1 ≤ s) (hG : G.CliqueFree s) (hH : H.HasCliqueFreeExtensionProperty s) :
    let := G.structure; let := H.structure; Language.graph.IsExtensionPair V W := by
  classical
  let := G.structure
  let := H.structure
  rw [isExtensionPair_iff_forall_exists_snoc]
  intro n a b hab x
  by_cases hx : ∃ i, a i = x
  · obtain ⟨i, rfl⟩ := hx
    refine ⟨b i, ?_⟩
    simpa only [Fin.comp_snoc, Function.comp_id] using hab.comp (Fin.snoc id i)
  push Not at hx
  obtain ⟨heq, hadj⟩ := (sameAtomicType_iff G H a b).mp hab
  let p : Fin n → Prop := fun i ↦ G.Adj x (a i)
  have hp : ∀ i j, b i = b j → (p i ↔ p j) := fun i j hij ↦ by
    dsimp only [p]
    rw [(heq i j).mpr hij]
  have hcf : (H.induce ((Finset.univ.filter p).image b)).CliqueFree (s - 1) := by
    intro T hT
    let S : Finset W := T.map (.subtype _)
    have hS : H.IsNClique (s - 1) S := (isNClique_induce_iff _ T (s - 1)).mp hT
    have hSsub : S ⊆ (Finset.univ.filter p).image b := fun w hw ↦
      let ⟨u, _, hu⟩ := Finset.mem_map.mp hw; hu ▸ u.property
    have hex : ∀ w : S, ∃ i : Fin n, b i = w.val ∧ p i := fun w ↦ by
      obtain ⟨i, hi, hiw⟩ := Finset.mem_image.mp (hSsub w.property)
      exact ⟨i, hiw, (Finset.mem_filter.mp hi).2⟩
    let ι : S → Fin n := fun w ↦ (hex w).choose
    have hιb (w : S) : b (ι w) = w.val := (hex w).choose_spec.1
    have hιp (w : S) : p (ι w) := (hex w).choose_spec.2
    have ha_inj : Function.Injective (fun w : S ↦ a (ι w)) := by
      intro w₁ w₂ hw
      have hb_eq : b (ι w₁) = b (ι w₂) := (heq (ι w₁) (ι w₂)).mp hw
      exact Subtype.ext ((hιb w₁).symm.trans (hb_eq.trans (hιb w₂)))
    let K₀ : Finset V := S.attach.image fun w ↦ a (ι w)
    have hK₀card : K₀.card = s - 1 := by
      rw [Finset.card_image_of_injective _ ha_inj, Finset.card_attach, hS.card_eq]
    have hK₀cl : G.IsClique (K₀ : Set V) := by
      intro u hu v hv huv
      obtain ⟨w₁, _, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨w₂, _, rfl⟩ := Finset.mem_image.mp hv
      have hne : w₁ ≠ w₂ := fun h ↦ huv (congrArg (fun w ↦ a (ι w)) h)
      have hadjW : H.Adj (b (ι w₁)) (b (ι w₂)) := by
        rw [hιb w₁, hιb w₂]
        exact hS.isClique w₁.property w₂.property (fun h ↦ hne (Subtype.ext h))
      exact (hadj (ι w₁) (ι w₂)).mpr hadjW
    have hK₀ : G.IsNClique (s - 1) K₀ := ⟨hK₀cl, hK₀card⟩
    have hxK₀ : ∀ u ∈ K₀, G.Adj x u := fun u hu ↦
      let ⟨w, _, hw⟩ := Finset.mem_image.mp hu; hw ▸ hιp w
    have hKs : G.IsNClique s (insert x K₀) := by
      rw [show s = (s - 1) + 1 by omega]
      exact hK₀.insert hxK₀
    exact hG _ hKs
  obtain ⟨y, hyne, hyadj⟩ := hH.exists_adj_iff b p hp hcf
  refine ⟨y, (sameAtomicType_iff G H _ _).mpr ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩⟩
  · induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
      simp [heq, hx, (hx _).symm, hyne, (hyne _).symm]
  · induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
      simp [p, hadj, hyadj, G.adj_comm _ x, H.adj_comm _ y]

/-- Any finite partial isomorphism between two countable `s`-clique-free graphs with the
`s`-clique-free extension property (`s ≥ 3`) extends to a full graph isomorphism. -/
theorem HasCliqueFreeExtensionProperty.exists_iso_extends [Countable V] [Countable W]
    {G : SimpleGraph V} {H : SimpleGraph W} {s : ℕ} (hs : 3 ≤ s)
    (hGcf : G.CliqueFree s) (hHcf : H.CliqueFree s)
    (hG : G.HasCliqueFreeExtensionProperty s) (hH : H.HasCliqueFreeExtensionProperty s)
    {A : Finset V} {B : Finset W} (φ : G.induce A ≃g H.induce B) :
    ∃ Φ : G ≃g H, ∀ x : A, Φ x.val = (φ x).val :=
  exists_iso_extends_of_isExtensionPair
    (isExtensionPair_of_cliqueFree (by omega) hGcf hH)
    (isExtensionPair_of_cliqueFree (by omega) hHcf hG) φ

/-- Any two countable `s`-clique-free graphs with the `s`-clique-free extension property (`s ≥ 3`)
are isomorphic. -/
theorem HasCliqueFreeExtensionProperty.nonempty_iso [Countable V] [Countable W]
    {G : SimpleGraph V} {H : SimpleGraph W} {s : ℕ} (hs : 3 ≤ s)
    (hGcf : G.CliqueFree s) (hHcf : H.CliqueFree s)
    (hG : G.HasCliqueFreeExtensionProperty s) (hH : H.HasCliqueFreeExtensionProperty s) :
    Nonempty (G ≃g H) := by
  let φ : G.induce (∅ : Finset V) ≃g H.induce (∅ : Finset W) :=
    { toFun := fun x ↦ (Finset.notMem_empty x.val x.property).elim
      invFun := fun y ↦ (Finset.notMem_empty y.val y.property).elim
      left_inv := fun x ↦ (Finset.notMem_empty x.val x.property).elim
      right_inv := fun y ↦ (Finset.notMem_empty y.val y.property).elim
      map_rel_iff' := fun {x} ↦ (Finset.notMem_empty x.val x.property).elim }
  obtain ⟨Φ, _⟩ := hG.exists_iso_extends hs hGcf hHcf hH φ
  exact ⟨Φ⟩

/-! ### Equivalence of Countable Universality and Extension Properties -/

private lemma hasExtensionProperty_nonempty_embedding {G : SimpleGraph V}
    (hG : G.HasExtensionProperty) :
    ∀ (n : ℕ) (H : SimpleGraph (Fin n)), Nonempty (H ↪g G)
  | 0, _ => ⟨⟨⟨Fin.elim0, fun {a} ↦ a.elim0⟩, fun {a} ↦ a.elim0⟩⟩
  | n + 1, H => by
    obtain ⟨f⟩ := hasExtensionProperty_nonempty_embedding hG n (H.comap Fin.castSucc)
    let p : Fin n → Prop := fun i ↦ H.Adj (Fin.last n) i.castSucc
    have hp : ∀ i j, f i = f j → (p i ↔ p j) := fun i j hij ↦ by rw [f.injective hij]
    obtain ⟨x, hxne, hxadj⟩ := hG.exists_adj_iff f p hp
    let emb : Fin (n + 1) ↪ V := ⟨Fin.snoc f x, fun i j hij ↦ by
      induction i using Fin.lastCases <;> induction j using Fin.lastCases
      · rfl
      · exact (hxne _ (by simpa using hij)).elim
      · exact (hxne _ (by simpa using hij.symm)).elim
      · exact congrArg Fin.castSucc (f.injective (by simpa using hij))⟩
    refine ⟨⟨emb, fun {i j} ↦ ?_⟩⟩
    change G.Adj (Fin.snoc (α := fun _ ↦ V) f x i) (Fin.snoc (α := fun _ ↦ V) f x j) ↔
      H.Adj i j
    induction i using Fin.lastCases <;> induction j using Fin.lastCases
    · simp
    · simp [hxadj, p]
    · simp [hxadj, p, G.adj_comm, H.adj_comm]
    · simp

private noncomputable def onePointExtGraph [DecidableEq V] (G : SimpleGraph V) (A B : Finset V) :
    SimpleGraph (Fin ((A ∪ B).card + 1)) := by
  classical
  let S : Finset V := A ∪ B
  let e : S ≃ Fin S.card := S.equivFin
  exact
    { Adj := fun i j ↦
        if hi : i = Fin.last S.card then
          if hj : j = Fin.last S.card then False else (e.symm (Fin.castPred j hj)).val ∈ A
        else if hj : j = Fin.last S.card then
          (e.symm (Fin.castPred i hi)).val ∈ A
        else G.Adj (e.symm (Fin.castPred i hi)).val (e.symm (Fin.castPred j hj)).val
      symm := ⟨by
        intro i j
        split_ifs with hi hj hj <;> simp_all [G.adj_comm]⟩
      loopless := ⟨by
        intro i
        split_ifs with hi <;> simp⟩ }

private lemma onePointExtGraph_castSucc_adj [DecidableEq V] (G : SimpleGraph V) (A B : Finset V)
    (i j : Fin (A ∪ B).card) :
    (onePointExtGraph G A B).Adj i.castSucc j.castSucc ↔
      G.Adj ((A ∪ B).equivFin.symm i).val ((A ∪ B).equivFin.symm j).val := by
  have hi : i.castSucc ≠ Fin.last (A ∪ B).card := (Fin.castSucc_lt_last i).ne
  have hj : j.castSucc ≠ Fin.last (A ∪ B).card := (Fin.castSucc_lt_last j).ne
  simp [onePointExtGraph, hi, hj]

private lemma onePointExtGraph_last_castSucc_adj [DecidableEq V] (G : SimpleGraph V)
    (A B : Finset V) (j : Fin (A ∪ B).card) :
    (onePointExtGraph G A B).Adj (Fin.last (A ∪ B).card) j.castSucc ↔
      ((A ∪ B).equivFin.symm j).val ∈ A := by
  have hj : j.castSucc ≠ Fin.last (A ∪ B).card := (Fin.castSucc_lt_last j).ne
  simp [onePointExtGraph, hj]

private theorem onePointExtGraph_witness [DecidableEq V] {G : SimpleGraph V}
    (hext : ∀ (A B : Finset V) (φ : G.induce A ≃g G.induce B),
      ∃ Φ : G ≃g G, ∀ x : A, Φ x.val = (φ x).val)
    {A B : Finset V} (hAB : Disjoint A B)
    (himg : Nonempty (onePointExtGraph G A B ↪g G)) :
    ∃ z, z ∉ B ∧ (∀ u ∈ A, G.Adj z u) ∧ ∀ w ∈ B, ¬ G.Adj z w := by
  let S : Finset V := A ∪ B
  let e : S ≃ Fin S.card := S.equivFin
  let H := onePointExtGraph G A B
  obtain ⟨f⟩ := himg
  let B' : Finset V := Finset.univ.image fun i : Fin S.card ↦ f i.castSucc
  have hB' : ∀ x : S, f (e x).castSucc ∈ B' := fun x ↦
    Finset.mem_image.mpr ⟨e x, Finset.mem_univ _, rfl⟩
  let g : S → B' := fun x ↦ ⟨f (e x).castSucc, hB' x⟩
  have hg_bij : Function.Bijective g := by
    refine ⟨fun x y hxy ↦ e.injective ?_, fun ⟨v, hv⟩ ↦ ?_⟩
    · have := f.injective (congrArg Subtype.val hxy)
      exact Fin.castSucc_injective S.card this
    · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hv
      exact ⟨e.symm i, Subtype.ext (by simpa [g] using hi)⟩
  let gEquiv : S ≃ B' := Equiv.ofBijective g hg_bij
  let φ : G.induce S ≃g G.induce B' :=
    { toEquiv := gEquiv
      map_rel_iff' := by
        intro x y
        change G.Adj (f (e x).castSucc) (f (e y).castSucc) ↔ G.Adj x.val y.val
        rw [f.map_adj_iff]
        change H.Adj (e x).castSucc (e y).castSucc ↔ G.Adj x.val y.val
        rw [onePointExtGraph_castSucc_adj]
        simp [S, e] }
  obtain ⟨Φ, hΦ⟩ := hext B' S φ.symm
  let z : V := Φ (f (Fin.last S.card))
  have hΦ_apply : ∀ x : S, Φ (f (e x).castSucc) = x.val := fun x ↦ by
    have h1 := hΦ (g x)
    have h2 : φ.symm (g x) = x := φ.symm_apply_apply x
    simpa [φ, gEquiv, g] using h1.trans (congrArg Subtype.val h2)
  refine ⟨z, fun hzB ↦ ?_, fun u huA ↦ ?_, fun w hwB ↦ ?_⟩
  · have hzS : z ∈ S := Finset.mem_union_right A hzB
    have h_eq : Φ (f (Fin.last S.card)) = Φ (f (e ⟨z, hzS⟩).castSucc) :=
      (hΦ_apply ⟨z, hzS⟩).symm
    have := f.injective (Φ.injective h_eq)
    exact (Fin.castSucc_lt_last (e ⟨z, hzS⟩)).ne this.symm
  · have huS : u ∈ S := Finset.mem_union_left B huA
    have hadjH : H.Adj (Fin.last S.card) (e ⟨u, huS⟩).castSucc := by
      rw [onePointExtGraph_last_castSucc_adj]
      simpa [S, e] using huA
    have hadjG := f.map_adj_iff.mpr hadjH
    simpa [z, hΦ_apply ⟨u, huS⟩] using Φ.map_adj_iff.mpr hadjG
  · have hwS : w ∈ S := Finset.mem_union_right A hwB
    have hwA : w ∉ A := Finset.disjoint_right.mp hAB hwB
    have hnadjH : ¬ H.Adj (Fin.last S.card) (e ⟨w, hwS⟩).castSucc := by
      rw [onePointExtGraph_last_castSucc_adj]
      simpa [S, e] using hwA
    have hnadjG : ¬ G.Adj (f (Fin.last S.card)) (f (e ⟨w, hwS⟩).castSucc) :=
      mt f.map_adj_iff.mp hnadjH
    simpa [z, hΦ_apply ⟨w, hwS⟩] using mt Φ.map_adj_iff.mp hnadjG

/-- A countable graph is countably universal if and only if it has the extension property. -/
theorem isCountablyUniversal_iff_hasExtensionProperty [Countable V] {G : SimpleGraph V} :
    G.IsCountablyUniversal ↔ G.HasExtensionProperty := by
  classical
  refine ⟨fun hU ↦ hasExtensionProperty_def.mpr fun A B hAB ↦ ?_, fun hG ↦ ?_⟩
  · exact onePointExtGraph_witness hU.2 hAB (hU.1 _ (onePointExtGraph G A B))
  · exact ⟨hasExtensionProperty_nonempty_embedding hG,
      fun A B φ ↦ hG.exists_iso_extends hG φ⟩

/-- A countable `s`-clique-free graph (`s ≥ 3`) is countably `s`-clique-free universal if and only
if it has the `s`-clique-free extension property. -/
theorem isCountablyUniversalCliqueFree_iff_hasCliqueFreeExtensionProperty [Countable V]
    {G : SimpleGraph V} {s : ℕ} (hs : 3 ≤ s) (hcf : G.CliqueFree s) :
    G.IsCountablyUniversalCliqueFree s ↔ G.HasCliqueFreeExtensionProperty s := by
  classical
  refine ⟨fun hU ↦ hasCliqueFreeExtensionProperty_def.mpr fun A B hAB hA ↦ ?_, fun hG ↦ ?_⟩
  · let H := onePointExtGraph G A B
    let S : Finset V := A ∪ B
    let e : S ≃ Fin S.card := S.equivFin
    have hHcf : H.CliqueFree s := by
      intro K hK
      by_cases hlast : Fin.last S.card ∈ K
      · let K' := K.erase (Fin.last S.card)
        have hK' : H.IsNClique (s - 1) K' := hK.erase_of_mem hlast
        have hK'_not_last : ∀ i ∈ K', i ≠ Fin.last S.card := fun i hi ↦
          (Finset.mem_erase.mp hi).1
        let A_verts : Finset (A : Set V) := K'.attach.map
          ⟨fun i ↦
            let j : Fin S.card := Fin.castPred i.val (hK'_not_last i.val i.property)
            ⟨(e.symm j).val, by
              have hadj : H.Adj (Fin.last S.card) i.val :=
                hK.isClique hlast (Finset.mem_erase.mp i.property).2
                  (hK'_not_last i.val i.property).symm
              have hi_eq : j.castSucc = i.val := Fin.castSucc_castPred _ _
              rw [← hi_eq] at hadj
              exact (onePointExtGraph_last_castSucc_adj G A B j).mp hadj⟩,
          fun i₁ i₂ h ↦ Subtype.ext (by
            have h' : e.symm (Fin.castPred i₁.val (hK'_not_last i₁.val i₁.property)) =
                e.symm (Fin.castPred i₂.val (hK'_not_last i₂.val i₂.property)) :=
              Subtype.ext (congrArg (fun x : (A : Set V) ↦ x.val) h)
            have h'' := congrArg Fin.castSucc (e.symm.injective h')
            rwa [Fin.castSucc_castPred, Fin.castSucc_castPred] at h'')⟩
        have hAcl : (G.induce A).IsNClique (s - 1) A_verts := by
          refine ⟨fun u hu v hv huv ↦ ?_, by simpa [A_verts] using hK'.card_eq⟩
          obtain ⟨i₁, _, rfl⟩ := Finset.mem_map.mp hu
          obtain ⟨i₂, _, rfl⟩ := Finset.mem_map.mp hv
          have hne : i₁ ≠ i₂ := fun h ↦ huv (congrArg _ h)
          have hadjH := hK'.isClique i₁.property i₂.property (fun h ↦ hne (Subtype.ext h))
          have h1 := Fin.castSucc_castPred i₁.val (hK'_not_last i₁.val i₁.property)
          have h2 := Fin.castSucc_castPred i₂.val (hK'_not_last i₂.val i₂.property)
          rw [← h1, ← h2] at hadjH
          exact (onePointExtGraph_castSucc_adj G A B _ _).mp hadjH
        exact hA A_verts hAcl
      · let V_verts : Finset V := K.attach.map
          ⟨fun i ↦ (e.symm (Fin.castPred i.val (fun h ↦ hlast (h ▸ i.property)))).val,
          fun i₁ i₂ h ↦ Subtype.ext (by
            have h'' := e.symm.injective (Subtype.ext h)
            have h1 := Fin.castSucc_castPred i₁.val (fun h' ↦ hlast (h' ▸ i₁.property))
            have h2 := Fin.castSucc_castPred i₂.val (fun h' ↦ hlast (h' ▸ i₂.property))
            rw [← h1, ← h2, h''])⟩
        have hGcl : G.IsNClique s V_verts := by
          refine ⟨fun u hu v hv huv ↦ ?_, by simpa [V_verts] using hK.card_eq⟩
          obtain ⟨i₁, _, rfl⟩ := Finset.mem_map.mp hu
          obtain ⟨i₂, _, rfl⟩ := Finset.mem_map.mp hv
          have hne : i₁ ≠ i₂ := fun h ↦ huv (congrArg _ h)
          have hadjH := hK.isClique i₁.property i₂.property (fun h ↦ hne (Subtype.ext h))
          have h1 := Fin.castSucc_castPred i₁.val (fun h' ↦ hlast (h' ▸ i₁.property))
          have h2 := Fin.castSucc_castPred i₂.val (fun h' ↦ hlast (h' ▸ i₂.property))
          rw [← h1, ← h2] at hadjH
          exact (onePointExtGraph_castSucc_adj G A B _ _).mp hadjH
        exact hcf V_verts hGcl
    exact onePointExtGraph_witness hU.2.2 hAB (hU.2.1 _ H hHcf)
  · exact ⟨hcf, hG.nonempty_embedding, fun A B φ ↦ hG.exists_iso_extends hs hcf hcf hG φ⟩

end Definitions

/-! ### Constructive Henson Graph on `ℕ` -/

private def hensonAdjLt (n : ℕ) (prev : ∀ m < n, Finset ℕ) (i j : ℕ) : Prop :=
  ∃ hj : j < n, i < j ∧ i ∈ prev j hj

private def hensonCand (n : ℕ) : Finset ℕ :=
  (Finset.range n.unpair.1).filter fun i ↦ n.unpair.1.testBit i

private noncomputable def hensonStep (s n : ℕ) (prev : ∀ m < n, Finset ℕ) : Finset ℕ := by
  classical
  exact if ((SimpleGraph.fromRel (hensonAdjLt n prev)).induce
      (hensonCand n : Set ℕ)).CliqueFree (s - 1) then
    hensonCand n
  else ∅

private noncomputable def hensonNbrs (s : ℕ) : ℕ → Finset ℕ :=
  Nat.lt_wfRel.wf.fix (hensonStep s)

private lemma hensonNbrs_eq (s n : ℕ) :
    hensonNbrs s n = hensonStep s n fun m _ ↦ hensonNbrs s m :=
  WellFounded.fix_eq Nat.lt_wfRel.wf (hensonStep s) n

private lemma hensonNbrs_subset (s n : ℕ) : hensonNbrs s n ⊆ Finset.range n := by
  classical
  rw [hensonNbrs_eq]
  unfold hensonStep
  by_cases hcf : ((SimpleGraph.fromRel (hensonAdjLt n fun m _ ↦ hensonNbrs s m)).induce
      (hensonCand n : Set ℕ)).CliqueFree (s - 1)
  · simp only [hcf, ↓reduceIte]
    intro i hi
    have hi' := (Finset.mem_filter.mp hi).1
    exact Finset.mem_range.mpr ((Finset.mem_range.mp hi').trans_le (Nat.unpair_left_le n))
  · simp only [hcf, ↓reduceIte, Finset.empty_subset]

private noncomputable def hensonGraph (s : ℕ) : SimpleGraph ℕ :=
  SimpleGraph.fromRel fun i j ↦ i < j ∧ i ∈ hensonNbrs s j

private lemma hensonGraph_adj_lt {s i j : ℕ} (hij : i < j) :
    (hensonGraph s).Adj i j ↔ i ∈ hensonNbrs s j := by
  simp only [hensonGraph, fromRel_adj, hij.ne, ne_eq, not_false_eq_true, true_and]
  constructor
  · rintro (⟨_, h⟩ | ⟨hji, _⟩)
    · exact h
    · exact (hij.asymm hji).elim
  · exact fun h ↦ Or.inl ⟨hij, h⟩

private lemma hensonGraph_induce_eq (s n : ℕ) {S : Finset ℕ} (hS : ∀ u ∈ S, u < n) :
    (hensonGraph s).induce (S : Set ℕ) =
      (SimpleGraph.fromRel (hensonAdjLt n fun m _ ↦ hensonNbrs s m)).induce (S : Set ℕ) := by
  ext ⟨u, hu⟩ ⟨v, hv⟩
  have hun : u < n := hS u hu
  have hvn : v < n := hS v hv
  simp only [induce_adj, hensonGraph, fromRel_adj, hensonAdjLt]
  refine and_congr_right fun _ ↦ or_congr ?_ ?_ <;>
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨‹_›, h1, h2⟩, fun ⟨_, h1, h2⟩ ↦ ⟨h1, h2⟩⟩

private lemma hensonGraph_cliqueFree {s : ℕ} (hs : 3 ≤ s) : (hensonGraph s).CliqueFree s := by
  classical
  have hnbr_cf : ∀ n, ((hensonGraph s).induce (hensonNbrs s n : Set ℕ)).CliqueFree (s - 1) := by
    intro n
    rw [hensonNbrs_eq]
    by_cases hcf : ((SimpleGraph.fromRel (hensonAdjLt n fun m _ ↦ hensonNbrs s m)).induce
        (hensonCand n : Set ℕ)).CliqueFree (s - 1)
    · have hstep : hensonCand n = hensonStep s n fun m _ ↦ hensonNbrs s m := by
        unfold hensonStep
        exact (ite_eq_left_iff.mpr fun h ↦ (h hcf).elim).symm
      rw [← hstep]
      rwa [hensonGraph_induce_eq s n (fun u hu ↦
        (Finset.mem_range.mp (Finset.mem_filter.mp
          (by unfold hensonCand at hu; exact hu)).1).trans_le (Nat.unpair_left_le n))]
    · have hstep : (∅ : Finset ℕ) = hensonStep s n fun m _ ↦ hensonNbrs s m := by
        unfold hensonStep
        exact (ite_eq_right_iff.mpr fun h ↦ (hcf h).elim).symm
      rw [← hstep]
      simpa using (cliqueFree_of_card_lt (G := (hensonGraph s).induce ((∅ : Finset ℕ) : Set ℕ))
        (by simp; omega : Fintype.card ((∅ : Finset ℕ) : Set ℕ) < s - 1))
  intro K hK
  have hKne : K.Nonempty := Finset.card_pos.mp (by rw [hK.card_eq]; omega)
  let n : ℕ := K.max' hKne
  have hnK : n ∈ K := Finset.max'_mem K hKne
  let K' : Finset ℕ := K.erase n
  have hK' : (hensonGraph s).IsNClique (s - 1) K' := hK.erase_of_mem hnK
  have hK'sub : ∀ u ∈ K', u ∈ hensonNbrs s n := by
    intro u hu
    obtain ⟨hune, huK⟩ := Finset.mem_erase.mp hu
    have hlt : u < n := lt_of_le_of_ne (Finset.le_max' K u huK) hune
    exact (hensonGraph_adj_lt hlt).mp (hK.isClique huK hnK hune)
  exact not_cliqueFree_induce_of_subset hK'sub hK' (hnbr_cf n)

private lemma hensonGraph_hasCliqueFreeExtensionProperty (s : ℕ) :
    (hensonGraph s).HasCliqueFreeExtensionProperty s := by
  classical
  rw [hasCliqueFreeExtensionProperty_def]
  intro A B hAB hA
  let a : ℕ := ∑ i ∈ A, 2 ^ i
  let N : ℕ := (A ∪ B).sup id + 1
  let z : ℕ := Nat.pair a N
  have hbit (j : ℕ) : a.testBit j ↔ j ∈ A := by
    rw [← Nat.mem_bitIndices, ← List.mem_toFinset, Finset.toFinset_bitIndices_sum_two_pow]
  have hpair : z.unpair.1 = a := by simp [z, Nat.unpair_pair]
  have hcand : hensonCand z = A := by
    ext i
    simp only [hensonCand, hpair, Finset.mem_filter, Finset.mem_range, hbit]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun hiA ↦ ⟨i.lt_two_pow_self.trans_le
      (Finset.single_le_sum (f := fun j ↦ 2 ^ j) (fun _ _ ↦ Nat.zero_le _) hiA), hiA⟩⟩
  have hz_gt : ∀ v ∈ A ∪ B, v < z := fun v hv ↦
    (Nat.lt_succ_of_le (Finset.le_sup (f := id) hv)).trans_le (Nat.right_le_pair a N)
  have hFz : hensonNbrs s z = A := by
    rw [hensonNbrs_eq]
    unfold hensonStep
    rw [hcand, ← hensonGraph_induce_eq s z (fun u hu ↦ hz_gt u (Finset.mem_union_left B hu))]
    exact ite_eq_left_iff.mpr fun h ↦ (h hA).elim
  refine ⟨z, fun hzB ↦ (hz_gt z (Finset.mem_union_right A hzB)).false, fun u huA ↦ ?_,
    fun w hwB hadj ↦ ?_⟩
  · have huz : u < z := hz_gt u (Finset.mem_union_left B huA)
    exact ((hensonGraph_adj_lt huz).mpr (hFz ▸ huA)).symm
  · have hwz : w < z := hz_gt w (Finset.mem_union_right A hwB)
    have hwA : w ∈ A := hFz ▸ (hensonGraph_adj_lt hwz).mp hadj.symm
    exact Finset.disjoint_right.mp hAB hwB hwA

/-- For every `s ≥ 3`, there exists a countably `s`-clique-free universal simple graph on `ℕ`
(Henson's homogeneous `K_s`-free graph). -/
theorem exists_isCountablyUniversalCliqueFree (s : ℕ) (hs : 3 ≤ s) :
    ∃ G : SimpleGraph ℕ, G.IsCountablyUniversalCliqueFree s := by
  refine ⟨hensonGraph s, ?_⟩
  rw [isCountablyUniversalCliqueFree_iff_hasCliqueFreeExtensionProperty hs
    (hensonGraph_cliqueFree hs)]
  exact hensonGraph_hasCliqueFreeExtensionProperty s

/-! ### Henson's Non-Existence Theorem for Translation-Invariant Graphs -/

section VAddInvariant

/-- For `s ≥ 4`, no translation-invariant `s`-clique-free graph on an abelian group can enjoy the
`s`-clique-free extension property (Henson 1971). -/
theorem not_hasCliqueFreeExtensionProperty_of_vaddInvariant
    {A : Type u} [AddCommGroup A] {s : ℕ} (hs : 4 ≤ s) (G : SimpleGraph A)
    (hinv : ∀ a x y : A, G.Adj (x + a) (y + a) ↔ G.Adj x y) (hcf : G.CliqueFree s) :
    ¬ G.HasCliqueFreeExtensionProperty s := by
  classical
  intro hExt
  have hKcf : (completeGraph (Fin (s - 2))).CliqueFree s :=
    cliqueFree_of_card_lt (by simp; omega : Fintype.card (Fin (s - 2)) < s)
  obtain ⟨f⟩ := hExt.nonempty_embedding (s - 2) (completeGraph (Fin (s - 2))) hKcf
  let i₀ : Fin (s - 2) := ⟨0, by omega⟩
  let C : Finset A := Finset.univ.image fun i ↦ f i - f i₀
  have h0C : (0 : A) ∈ C := Finset.mem_image.mpr ⟨i₀, Finset.mem_univ i₀, sub_self (f i₀)⟩
  have hCcard : C.card = s - 2 := by
    have hinj : Function.Injective fun i : Fin (s - 2) ↦ f i - f i₀ := fun i j hij ↦
      f.injective (sub_left_injective hij)
    rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
  have hCcl : G.IsClique (C : Set A) := by
    intro u hu v hv huv
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
    have hij : i ≠ j := fun h ↦ huv (congrArg (fun k ↦ f k - f i₀) h)
    have hadj : G.Adj (f i) (f j) := f.map_adj_iff.mpr hij
    simpa only [sub_eq_add_neg] using (hinv (-f i₀) (f i) (f j)).mpr hadj
  let B₀ : Finset A := ((C ×ˢ C).image fun p ↦ p.1 - p.2).erase 0
  have h0_cf : (G.induce ({0} : Finset A)).CliqueFree (s - 1) :=
    cliqueFree_of_card_lt (by simp; omega : Fintype.card ({0} : Finset A) < s - 1)
  obtain ⟨b, hbB₀, hb0, hbnB₀⟩ := hasCliqueFreeExtensionProperty_def.mp hExt {0} B₀
    (Finset.disjoint_singleton_left.mpr (Finset.notMem_erase 0 _)) h0_cf
  have h0b : G.Adj 0 b := (hb0 0 (Finset.mem_singleton_self 0)).symm
  have hC_noadj : ∀ c₁ ∈ C, ∀ c₂ ∈ C, c₁ ≠ c₂ → ¬ G.Adj c₁ (c₂ + b) := by
    intro c₁ hc₁ c₂ hc₂ hne hadj
    have hdiff : c₁ - c₂ ∈ B₀ := Finset.mem_erase.mpr
      ⟨sub_ne_zero.mpr hne, Finset.mem_image.mpr
        ⟨(c₁, c₂), Finset.mem_product.mpr ⟨hc₁, hc₂⟩, rfl⟩⟩
    have hadj' : G.Adj b (c₁ - c₂) := by
      have h1 : G.Adj ((c₁ - c₂) + c₂) (b + c₂) := by
        simpa [sub_add_cancel, add_comm b c₂] using hadj
      exact ((hinv c₂ (c₁ - c₂) b).mp h1).symm
    exact hbnB₀ (c₁ - c₂) hdiff hadj'
  have hC_adj_self : ∀ c ∈ C, G.Adj c (c + b) := fun c _ ↦ by
    have := (hinv c 0 b).mpr h0b
    simpa [zero_add, add_comm c b] using this
  have hCb_disj : Disjoint C (C.image (· + b)) := by
    rw [Finset.disjoint_left]
    intro x hxC hxCb
    obtain ⟨c₂, hc₂, hc₂eq⟩ := Finset.mem_image.mp hxCb
    by_cases hcc : x = c₂
    · exact (hC_adj_self c₂ hc₂).ne (hcc ▸ hc₂eq).symm
    · have : x - c₂ ∈ B₀ := Finset.mem_erase.mpr ⟨sub_ne_zero.mpr hcc,
        Finset.mem_image.mpr ⟨(x, c₂), Finset.mem_product.mpr ⟨hxC, hc₂⟩, rfl⟩⟩
      have hb_eq : b = x - c₂ := eq_sub_of_add_eq' hc₂eq
      exact hbB₀ (hb_eq ▸ this)
  let S : Finset A := C ∪ C.image (· + b)
  have hS_cf : (G.induce (S : Set A)).CliqueFree (s - 1) := by
    intro T hT
    let K : Finset A := T.map (.subtype _)
    have hK : G.IsNClique (s - 1) K := (isNClique_induce_iff _ T (s - 1)).mp hT
    have hKcard := hK.card_eq
    have hKsub : ∀ u ∈ K, u ∈ S := fun u hu ↦
      let ⟨w, _, hw⟩ := Finset.mem_map.mp hu
      hw ▸ w.property
    have hK_lt : K.card < s - 1 := by
      by_cases hKC : ∃ c₁ ∈ K, c₁ ∈ C
      · by_cases hKCb : ∃ y ∈ K, y ∈ C.image (· + b)
        · obtain ⟨c₁, hc₁K, hc₁C⟩ := hKC
          obtain ⟨y, hyK, hyCb⟩ := hKCb
          obtain ⟨c₂, hc₂C, rfl⟩ := Finset.mem_image.mp hyCb
          have hc_eq : c₁ = c₂ := by
            by_contra hne
            have hne' : c₁ ≠ c₂ + b := fun h ↦
              Finset.disjoint_left.mp hCb_disj hc₁C (h ▸ Finset.mem_image_of_mem _ hc₂C)
            exact hC_noadj c₁ hc₁C c₂ hc₂C hne (hK.isClique hc₁K hyK hne')
          subst hc_eq
          have hK_sub_pair : K ⊆ ({c₁, c₁ + b} : Finset A) := by
            intro u huK
            rcases Finset.mem_union.mp (hKsub u huK) with huC | huCb
            · by_cases huc : u = c₁
              · simp [huc]
              · have hne : u ≠ c₁ + b := fun h ↦
                  Finset.disjoint_left.mp hCb_disj huC (h ▸ Finset.mem_image_of_mem _ hc₁C)
                exact (hC_noadj u huC c₁ hc₁C huc (hK.isClique huK hyK hne)).elim
            · obtain ⟨c', hc'C, rfl⟩ := Finset.mem_image.mp huCb
              by_cases hcc : c₁ = c'
              · simp [hcc]
              · have hne : c₁ ≠ c' + b := fun h ↦
                  Finset.disjoint_left.mp hCb_disj hc₁C (h ▸ Finset.mem_image_of_mem _ hc'C)
                exact (hC_noadj c₁ hc₁C c' hc'C hcc (hK.isClique hc₁K huK hne)).elim
          have hcard_le : K.card ≤ 2 :=
            (Finset.card_le_card hK_sub_pair).trans (Finset.card_le_two)
          omega
        · have hKsubC : K ⊆ C := fun u huK ↦ by
            rcases Finset.mem_union.mp (hKsub u huK) with huC | huCb
            · exact huC
            · exact (hKCb ⟨u, huK, huCb⟩).elim
          calc K.card ≤ C.card := Finset.card_le_card hKsubC
            _ = s - 2 := hCcard
            _ < s - 1 := by omega
      · have hKsubCb : K ⊆ C.image (· + b) := fun u huK ↦ by
          rcases Finset.mem_union.mp (hKsub u huK) with huC | huCb
          · exact (hKC ⟨u, huK, huC⟩).elim
          · exact huCb
        calc K.card ≤ (C.image (· + b)).card := Finset.card_le_card hKsubCb
          _ = C.card := Finset.card_image_of_injective C (add_left_injective b)
          _ = s - 2 := hCcard
          _ < s - 1 := by omega
    omega
  obtain ⟨x, _, hxS, _⟩ := hasCliqueFreeExtensionProperty_def.mp hExt S ∅
    (Finset.disjoint_empty_right S) hS_cf
  have hxC : ∀ c ∈ C, G.Adj x c := fun c hc ↦ hxS c (Finset.mem_union_left _ hc)
  have hxbC : ∀ c ∈ C, G.Adj (x - b) c := fun c hc ↦ by
    have hx_cb : G.Adj x (c + b) :=
      hxS (c + b) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hc))
    have hx_sub : G.Adj ((x - b) + b) (c + b) := by simpa [sub_add_cancel] using hx_cb
    exact (hinv b (x - b) c).mp hx_sub
  have hxxb : G.Adj x (x - b) := by
    have hshift : G.Adj (0 + (x - b)) (b + (x - b)) := (hinv (x - b) 0 b).mpr h0b
    have hshift' : G.Adj (x - b) x := by simpa [zero_add, add_sub_cancel] using hshift
    exact hshift'.symm
  have hK_xbC : G.IsNClique (s - 1) (insert (x - b) C) := by
    rw [show s - 1 = (s - 2) + 1 by omega]
    exact (⟨hCcl, hCcard⟩ : G.IsNClique (s - 2) C).insert hxbC
  have hx_adj_all : ∀ u ∈ insert (x - b) C, G.Adj x u := fun u hu ↦ by
    rcases Finset.mem_insert.mp hu with rfl | huC
    · exact hxxb
    · exact hxC u huC
  have hKs : G.IsNClique s (insert x (insert (x - b) C)) := by
    rw [show s = (s - 1) + 1 by omega]
    exact hK_xbC.insert hx_adj_all
  exact hcf _ hKs

end VAddInvariant

end SimpleGraph
