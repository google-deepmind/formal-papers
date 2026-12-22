module

public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Lattice.Nat

import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Interval.Set.Nat

/-!
# Edge-Magic and Super Edge-Magic Labelings of Simple Graphs

Foundational theory of edge-magic and super edge-magic total labelings of finite simple graphs
(Kotzig and Rosa 1970; Ringel and Lladó 1996; Enomoto, Lladó, Nakamigawa, and Ringel 1998; Wallis
2001), complementary labelings, induced edge sums, low and high characteristics, and the
Figueroa-Centeno--Ichishima--Muntaner-Batle (2001) consecutive edge-sum characterization, proved
under standard Lean axioms.

All definitions and theorems are formulated universe-polymorphically on canonical Mathlib
`SimpleGraph V` carriers without extra decidability typeclasses on public signatures.

## Main declarations

- **Endpoint sums & bijective total labelings**: `SimpleGraph.edgeVertexSum`,
  `SimpleGraph.IsBijectiveTotalLabeling`, `SimpleGraph.Iso.isBijectiveTotalLabeling_pullback_iff`.
- **Edge-magic and super edge-magic labelings**: `SimpleGraph.IsEdgeMagicLabeling`,
  `SimpleGraph.IsEdgeMagic`, `SimpleGraph.IsSuperEdgeMagicLabeling`,
  `SimpleGraph.IsSuperEdgeMagic`, together with isomorphism invariance (`Iso.isEdgeMagic_iff`,
  `Iso.isSuperEdgeMagic_iff`) and vertex/edge bijection projections
  (`IsSuperEdgeMagicLabeling.bijOn_vertex`, `IsSuperEdgeMagicLabeling.bijOn_edge`,
  `isSuperEdgeMagicLabeling_iff_bijOn_vertex`).
- **Complementary labelings**: `SimpleGraph.complEdgeMagicLabeling`,
  `SimpleGraph.complSuperEdgeMagicLabeling`, `IsEdgeMagicLabeling.compl`,
  `IsEdgeMagicLabeling.compl_compl`, `IsSuperEdgeMagicLabeling.compl`,
  `IsSuperEdgeMagicLabeling.compl_compl`, `IsSuperEdgeMagicLabeling.compl_valence_consecutive`.
- **Induced edge sums, characteristics & consecutive-sum characterization**:
  `SimpleGraph.inducedEdgeSums`, `SimpleGraph.lowCharacteristic`, `SimpleGraph.highCharacteristic`,
  `SimpleGraph.superEdgeMagicExtend`,
  `IsSuperEdgeMagicLabeling.inducedEdgeSums_eq_Icc`,
  `IsSuperEdgeMagicLabeling.valence_eq_add_lowCharacteristic`,
  `SimpleGraph.exists_isSuperEdgeMagicLabeling_of_inducedEdgeSums_eq_Icc`,
  `SimpleGraph.isSuperEdgeMagicLabeling_superEdgeMagicExtend`,
  `SimpleGraph.IsSuperEdgeMagicLabeling.exists_bijOn_consecutive`,
  `SimpleGraph.isSuperEdgeMagic_iff_exists_consecutive`,
  `SimpleGraph.isSuperEdgeMagic_iff_exists_consecutive_Ico`.

## References

* Yukio Takahashi, Francesc A. Muntaner-Batle, Rikio Ichishima, *Some results concerning the
  valences of (super) edge-magic graphs*, arXiv:2306.15986 (2023) (source licensed under CC BY
  4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Endpoint Vertex Sums, Bijective Total Labelings, and Edge-Magic Labelings -/

section EdgeVertexSum

/-- Sum `fV u + fV v` of vertex labels across the two endpoints of `e = s(u, v) : Sym2 V`. -/
@[expose]
def edgeVertexSum {V M : Type*} [AddCommMonoid M] (fV : V → M) (e : Sym2 V) : M :=
  Sym2.lift ⟨fun u v ↦ fV u + fV v, fun _ _ ↦ add_comm _ _⟩ e

lemma edgeVertexSum_def {V M : Type*} [AddCommMonoid M] (fV : V → M) (e : Sym2 V) :
    edgeVertexSum fV e = Sym2.lift ⟨fun u v ↦ fV u + fV v, fun _ _ ↦ add_comm _ _⟩ e := rfl

@[simp]
lemma edgeVertexSum_mk {V M : Type*} [AddCommMonoid M] (fV : V → M) (u v : V) :
    edgeVertexSum fV s(u, v) = fV u + fV v := rfl

@[simp]
lemma edgeVertexSum_map {V W M : Type*} [AddCommMonoid M] (fV : W → M) (φ : V → W)
    (e : Sym2 V) : edgeVertexSum fV (e.map φ) = edgeVertexSum (fV ∘ φ) e := by
  induction e using Sym2.ind with | _ u v => rfl

end EdgeVertexSum

section Labelings

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A total labeling `f : V ⊕ G.edgeSet → ℕ` is **bijective** if it bijects
`V ⊕ G.edgeSet` onto `{1, 2, ..., |V| + |E(G)|}`. -/
@[nolint unusedArguments, expose]
def IsBijectiveTotalLabeling (G : SimpleGraph V) [Finite V] [Finite G.edgeSet]
    (f : V ⊕ G.edgeSet → ℕ) : Prop :=
  Set.BijOn f Set.univ (Set.Icc 1 (Nat.card V + G.edgeSet.ncard))

lemma isBijectiveTotalLabeling_def (G : SimpleGraph V) [Finite V] [Finite G.edgeSet]
    (f : V ⊕ G.edgeSet → ℕ) :
    G.IsBijectiveTotalLabeling f =
      Set.BijOn f Set.univ (Set.Icc 1 (Nat.card V + G.edgeSet.ncard)) := rfl

@[simp, grind =]
lemma isBijectiveTotalLabeling_iff [Finite V] [Finite G.edgeSet] {f : V ⊕ G.edgeSet → ℕ} :
    G.IsBijectiveTotalLabeling f ↔
      Set.BijOn f Set.univ (Set.Icc 1 (Nat.card V + G.edgeSet.ncard)) := Iff.rfl

section TotalLabelingAPI

variable [Finite V] [Finite G.edgeSet] {f : V ⊕ G.edgeSet → ℕ}

lemma IsBijectiveTotalLabeling.one_le (hf : G.IsBijectiveTotalLabeling f) (x : V ⊕ G.edgeSet) :
    1 ≤ f x :=
  (hf.mapsTo (Set.mem_univ x)).1

lemma IsBijectiveTotalLabeling.pos (hf : G.IsBijectiveTotalLabeling f) (x : V ⊕ G.edgeSet) :
    0 < f x :=
  Nat.lt_of_lt_of_le Nat.zero_lt_one (hf.one_le x)

lemma IsBijectiveTotalLabeling.le_card (hf : G.IsBijectiveTotalLabeling f) (x : V ⊕ G.edgeSet) :
    f x ≤ Nat.card V + G.edgeSet.ncard :=
  (hf.mapsTo (Set.mem_univ x)).2

lemma IsBijectiveTotalLabeling.injective (hf : G.IsBijectiveTotalLabeling f) :
    Function.Injective f :=
  Set.injOn_univ.mp hf.injOn

lemma IsBijectiveTotalLabeling.surjOn (hf : G.IsBijectiveTotalLabeling f) :
    Set.SurjOn f Set.univ (Set.Icc 1 (Nat.card V + G.edgeSet.ncard)) :=
  hf.2.2

lemma IsBijectiveTotalLabeling.exists_eq (hf : G.IsBijectiveTotalLabeling f) {k : ℕ}
    (h1 : 1 ≤ k) (hk : k ≤ Nat.card V + G.edgeSet.ncard) : ∃ x : V ⊕ G.edgeSet, f x = k :=
  let ⟨x, _, hx⟩ := hf.surjOn ⟨h1, hk⟩; ⟨x, hx⟩

end TotalLabelingAPI

private lemma Iso.ncard_edgeSet_eq (φ : G ≃g H) : G.edgeSet.ncard = H.edgeSet.ncard := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]; exact Nat.card_congr φ.mapEdgeSet

private lemma Iso.natCard_eq (φ : G ≃g H) : Nat.card V = Nat.card W :=
  Nat.card_congr φ.toEquiv

/-- Graph isomorphisms preserve bijective total labelings under pullback. -/
theorem Iso.isBijectiveTotalLabeling_pullback_iff [Finite V] [Finite G.edgeSet]
    [Finite W] [Finite H.edgeSet] (φ : G ≃g H) (f : W ⊕ H.edgeSet → ℕ) :
    G.IsBijectiveTotalLabeling (f ∘ Sum.map φ φ.mapEdgeSet) ↔ H.IsBijectiveTotalLabeling f := by
  rw [isBijectiveTotalLabeling_iff, isBijectiveTotalLabeling_iff, φ.natCard_eq,
    φ.ncard_edgeSet_eq]
  let e : V ⊕ G.edgeSet ≃ W ⊕ H.edgeSet := Equiv.sumCongr φ.toEquiv φ.mapEdgeSet
  have he : (Sum.map φ φ.mapEdgeSet : V ⊕ G.edgeSet → W ⊕ H.edgeSet) = e := rfl
  have he' : (Sum.map φ.symm φ.mapEdgeSet.symm : W ⊕ H.edgeSet → V ⊕ G.edgeSet) = e.symm := rfl
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp (he ▸ e.bijective.bijOn_univ)⟩
  have h' := h.comp (he' ▸ e.symm.bijective.bijOn_univ)
  rwa [show (f ∘ Sum.map φ φ.mapEdgeSet) ∘ Sum.map φ.symm φ.mapEdgeSet.symm = f from
    funext fun x ↦ congrArg f (by rw [he, he']; exact e.apply_symm_apply x)] at h'

/-- A total labeling `f : V ⊕ G.edgeSet → ℕ` of a finite simple graph `G` is an
**edge-magic labeling** with valence (magic sum) `k : ℕ` if `f` bijects `V ⊕ G.edgeSet` onto
`{1, ..., |V| + |E|}` and satisfies `f (.inl u) + f (.inl v) + f (.inr ⟨s(u, v), h⟩) = k` for every
edge `u ~ v`. -/
@[expose]
def IsEdgeMagicLabeling (G : SimpleGraph V) [Fintype V] (f : V ⊕ G.edgeSet → ℕ) (k : ℕ) : Prop :=
  Set.BijOn f Set.univ (Set.Icc 1 (Fintype.card V + G.edgeSet.ncard)) ∧
    ∀ u v (h : G.Adj u v), f (.inl u) + f (.inl v) + f (.inr ⟨s(u, v), h⟩) = k

lemma isEdgeMagicLabeling_def (G : SimpleGraph V) [Fintype V] (f : V ⊕ G.edgeSet → ℕ) (k : ℕ) :
    G.IsEdgeMagicLabeling f k =
      (Set.BijOn f Set.univ (Set.Icc 1 (Fintype.card V + G.edgeSet.ncard)) ∧
        ∀ u v (h : G.Adj u v), f (.inl u) + f (.inl v) + f (.inr ⟨s(u, v), h⟩) = k) := by
  rfl

@[simp, grind =]
lemma isEdgeMagicLabeling_iff [Fintype V] {f : V ⊕ G.edgeSet → ℕ} {k : ℕ} :
    G.IsEdgeMagicLabeling f k ↔
      Set.BijOn f Set.univ (Set.Icc 1 (Fintype.card V + G.edgeSet.ncard)) ∧
        ∀ u v (h : G.Adj u v), f (.inl u) + f (.inl v) + f (.inr ⟨s(u, v), h⟩) = k := by
  rfl

section EdgeMagicAPI

variable [Fintype V] {f : V ⊕ G.edgeSet → ℕ} {k k₁ k₂ : ℕ}

lemma IsEdgeMagicLabeling.bijOn (hf : G.IsEdgeMagicLabeling f k) :
    Set.BijOn f Set.univ (Set.Icc 1 (Fintype.card V + G.edgeSet.ncard)) := hf.1

lemma IsEdgeMagicLabeling.isBijectiveTotalLabeling (hf : G.IsEdgeMagicLabeling f k) :
    G.IsBijectiveTotalLabeling f := by
  rw [isBijectiveTotalLabeling_iff, Nat.card_eq_fintype_card]; exact hf.1

lemma IsEdgeMagicLabeling.one_le (hf : G.IsEdgeMagicLabeling f k) (x : V ⊕ G.edgeSet) :
    1 ≤ f x := hf.isBijectiveTotalLabeling.one_le x

lemma IsEdgeMagicLabeling.pos (hf : G.IsEdgeMagicLabeling f k) (x : V ⊕ G.edgeSet) :
    0 < f x := hf.isBijectiveTotalLabeling.pos x

lemma IsEdgeMagicLabeling.le_card_add_ncard (hf : G.IsEdgeMagicLabeling f k) (x : V ⊕ G.edgeSet) :
    f x ≤ Fintype.card V + G.edgeSet.ncard := by
  rw [← Nat.card_eq_fintype_card]; exact hf.isBijectiveTotalLabeling.le_card x

lemma IsEdgeMagicLabeling.injective (hf : G.IsEdgeMagicLabeling f k) : Function.Injective f :=
  hf.isBijectiveTotalLabeling.injective

lemma IsEdgeMagicLabeling.surjOn (hf : G.IsEdgeMagicLabeling f k) :
    Set.SurjOn f Set.univ (Set.Icc 1 (Fintype.card V + G.edgeSet.ncard)) := hf.1.2.2

lemma IsEdgeMagicLabeling.edge_sum (hf : G.IsEdgeMagicLabeling f k) {u v : V} (h : G.Adj u v) :
    f (.inl u) + f (.inl v) + f (.inr ⟨s(u, v), h⟩) = k := hf.2 u v h

lemma IsEdgeMagicLabeling.valence_eq_of_adj (hf : G.IsEdgeMagicLabeling f k) {u v : V}
    (h : G.Adj u v) : k = f (.inl u) + f (.inl v) + f (.inr ⟨s(u, v), h⟩) := (hf.edge_sum h).symm

/-- When `G` has at least one edge, the valence of an edge-magic labeling `f` is unique. -/
lemma IsEdgeMagicLabeling.valence_unique (hne : G.edgeSet.Nonempty)
    (h₁ : G.IsEdgeMagicLabeling f k₁) (h₂ : G.IsEdgeMagicLabeling f k₂) : k₁ = k₂ := by
  obtain ⟨e, he⟩ := hne
  induction e using Sym2.ind with | _ u v => exact (h₁.edge_sum he).symm.trans (h₂.edge_sum he)

end EdgeMagicAPI

private lemma Iso.card_add_ncard_eq [Fintype V] [Fintype W] (φ : G ≃g H) :
    Fintype.card V + G.edgeSet.ncard = Fintype.card W + H.edgeSet.ncard := by
  rw [Fintype.card_congr φ.toEquiv, φ.ncard_edgeSet_eq]

/-- Pulling back an edge-magic labeling along a graph isomorphism preserves the edge-magic
property and valence. -/
theorem Iso.isEdgeMagicLabeling_iff [Fintype V] [Fintype W] (φ : G ≃g H)
    (f : W ⊕ H.edgeSet → ℕ) (k : ℕ) :
    G.IsEdgeMagicLabeling (f ∘ Sum.map φ φ.mapEdgeSet) k ↔ H.IsEdgeMagicLabeling f k := by
  rw [SimpleGraph.isEdgeMagicLabeling_iff, SimpleGraph.isEdgeMagicLabeling_iff, φ.card_add_ncard_eq]
  let e : V ⊕ G.edgeSet ≃ W ⊕ H.edgeSet := φ.toEquiv.sumCongr φ.mapEdgeSet
  have he : (Sum.map φ φ.mapEdgeSet : V ⊕ G.edgeSet → W ⊕ H.edgeSet) = e :=
    funext fun x ↦ by cases x <;> rfl
  refine ⟨fun ⟨hbij, hsum⟩ ↦ ⟨?_, fun u v huv ↦ ?_⟩, fun ⟨hbij, hsum⟩ ↦ ⟨he ▸ hbij.comp
      e.bijective.bijOn_univ, fun u v huv ↦ ?_⟩⟩
  · have h' := hbij.comp e.symm.bijective.bijOn_univ
    rwa [show (f ∘ Sum.map φ φ.mapEdgeSet) ∘ e.symm = f from
      funext fun x ↦ by rw [Function.comp_apply, Function.comp_apply, he, e.apply_symm_apply]] at h'
  · have huv' : G.Adj (φ.symm u) (φ.symm v) := φ.symm.map_rel_iff.mpr huv
    have heq : φ.mapEdgeSet ⟨s(φ.symm u, φ.symm v), huv'⟩ = ⟨s(u, v), huv⟩ := by
      ext; simp [Iso.mapEdgeSet]
    simpa [heq] using hsum (φ.symm u) (φ.symm v) huv'
  · have huv' : H.Adj (φ u) (φ v) := φ.map_rel_iff.mpr huv
    have heq : φ.mapEdgeSet ⟨s(u, v), huv⟩ = ⟨s(φ u, φ v), huv'⟩ := by
      ext; simp [Iso.mapEdgeSet]
    simpa [heq] using hsum (φ u) (φ v) huv'

/-- Pulling back an edge-magic labeling along a graph isomorphism yields an edge-magic labeling. -/
theorem Iso.isEdgeMagicLabeling_comp [Fintype V] [Fintype W] (φ : G ≃g H)
    {f : W ⊕ H.edgeSet → ℕ} {k : ℕ} (hf : H.IsEdgeMagicLabeling f k) :
    G.IsEdgeMagicLabeling (f ∘ Sum.map φ φ.mapEdgeSet) k :=
  (φ.isEdgeMagicLabeling_iff f k).mpr hf

/-- A finite simple graph `G` is **edge-magic** if it admits an edge-magic labeling for some
valence `k : ℕ`. -/
@[expose]
def IsEdgeMagic (G : SimpleGraph V) [Fintype V] : Prop := ∃ f k, G.IsEdgeMagicLabeling f k

lemma isEdgeMagic_def (G : SimpleGraph V) [Fintype V] :
    G.IsEdgeMagic = ∃ f k, G.IsEdgeMagicLabeling f k := by
  rfl

@[simp, grind =]
lemma isEdgeMagic_iff [Fintype V] : G.IsEdgeMagic ↔ ∃ f k, G.IsEdgeMagicLabeling f k := by
  rfl

/-- Being edge-magic is invariant under graph isomorphism. -/
theorem Iso.isEdgeMagic_iff [Fintype V] [Fintype W] (φ : G ≃g H) :
    G.IsEdgeMagic ↔ H.IsEdgeMagic :=
  ⟨fun ⟨f, k, hf⟩ ↦ ⟨f ∘ Sum.map φ.symm φ.symm.mapEdgeSet, k, φ.symm.isEdgeMagicLabeling_comp hf⟩,
    fun ⟨f, k, hf⟩ ↦ ⟨f ∘ Sum.map φ φ.mapEdgeSet, k, φ.isEdgeMagicLabeling_comp hf⟩⟩

/-- An edge-magic labeling `f : V ⊕ G.edgeSet → ℕ` of a finite simple graph `G` with valence `k`
is **super edge-magic** if every vertex receives a label in `{1, ..., |V|}`. -/
@[expose]
def IsSuperEdgeMagicLabeling (G : SimpleGraph V) [Fintype V] (f : V ⊕ G.edgeSet → ℕ) (k : ℕ) :
    Prop := G.IsEdgeMagicLabeling f k ∧ ∀ v, f (.inl v) ≤ Fintype.card V

lemma isSuperEdgeMagicLabeling_def (G : SimpleGraph V) [Fintype V]
    (f : V ⊕ G.edgeSet → ℕ) (k : ℕ) :
    G.IsSuperEdgeMagicLabeling f k =
      (G.IsEdgeMagicLabeling f k ∧ ∀ v, f (.inl v) ≤ Fintype.card V) := by
  rfl

@[simp, grind =]
lemma isSuperEdgeMagicLabeling_iff [Fintype V] {f : V ⊕ G.edgeSet → ℕ} {k : ℕ} :
    G.IsSuperEdgeMagicLabeling f k ↔
      G.IsEdgeMagicLabeling f k ∧ ∀ v, f (.inl v) ≤ Fintype.card V := by
  rfl

section SuperEdgeMagicAPI

variable [Fintype V] {f : V ⊕ G.edgeSet → ℕ} {k : ℕ}

lemma IsSuperEdgeMagicLabeling.toIsEdgeMagicLabeling (hf : G.IsSuperEdgeMagicLabeling f k) :
    G.IsEdgeMagicLabeling f k := hf.1

lemma IsSuperEdgeMagicLabeling.vertex_le_card (hf : G.IsSuperEdgeMagicLabeling f k) (v : V) :
    f (.inl v) ≤ Fintype.card V := hf.2 v

lemma IsSuperEdgeMagicLabeling.one_le_vertex (hf : G.IsSuperEdgeMagicLabeling f k) (v : V) :
    1 ≤ f (.inl v) := hf.1.one_le (.inl v)

/-- The vertex restriction of a super edge-magic labeling bijects `V` onto `{1, ..., |V|}`. -/
lemma IsSuperEdgeMagicLabeling.bijOn_vertex (hf : G.IsSuperEdgeMagicLabeling f k) :
    Set.BijOn (f ∘ .inl) Set.univ (Set.Icc 1 (Fintype.card V)) := by
  have hmaps : Set.MapsTo (f ∘ .inl) Set.univ (Set.Icc 1 (Fintype.card V)) :=
    fun v _ ↦ ⟨hf.one_le_vertex v, hf.vertex_le_card v⟩
  have hinj : Set.InjOn (f ∘ .inl) Set.univ :=
    Set.injOn_univ.mpr (hf.1.injective.comp Sum.inl_injective)
  have hcard : (Set.Icc 1 (Fintype.card V)).ncard ≤ ((f ∘ .inl) '' Set.univ).ncard := by
    rw [hinj.ncard_image, Set.ncard_univ, Nat.card_eq_fintype_card, Set.ncard_Icc_nat]; omega
  exact ⟨hmaps, hinj,
    (Set.eq_of_subset_of_ncard_le hmaps.image_subset hcard (Set.finite_Icc _ _)).symm.subset⟩

/-- Every edge label of a super edge-magic labeling is strictly greater than `|V|`. -/
lemma IsSuperEdgeMagicLabeling.card_lt_edge (hf : G.IsSuperEdgeMagicLabeling f k) (e : G.edgeSet) :
    Fintype.card V < f (.inr e) := by
  by_contra hle; push Not at hle
  obtain ⟨v, _, hv⟩ := hf.bijOn_vertex.2.2 ⟨hf.1.one_le (.inr e), hle⟩
  exact Sum.inl_ne_inr (hf.1.injective hv)

/-- The edge restriction of a super edge-magic labeling bijects `G.edgeSet` onto
`{|V| + 1, ..., |V| + |E|}`. -/
lemma IsSuperEdgeMagicLabeling.bijOn_edge (hf : G.IsSuperEdgeMagicLabeling f k) :
    Set.BijOn (f ∘ .inr) Set.univ (Set.Icc (Fintype.card V + 1)
      (Fintype.card V + G.edgeSet.ncard)) := by
  refine ⟨fun e _ ↦ ⟨hf.card_lt_edge e, hf.1.le_card_add_ncard (.inr e)⟩,
    Set.injOn_univ.mpr (hf.1.injective.comp Sum.inr_injective), fun y ⟨hy1, hy2⟩ ↦ ?_⟩
  obtain ⟨x, _, hx⟩ := hf.1.surjOn ⟨by omega, hy2⟩
  cases x with
  | inl v => have := hf.vertex_le_card v; omega
  | inr e => exact ⟨e, trivial, hx⟩

/-- A labeling is super edge-magic if and only if it is edge-magic and its vertex restriction
bijects `V` onto `{1, ..., |V|}`. -/
theorem isSuperEdgeMagicLabeling_iff_bijOn_vertex :
    G.IsSuperEdgeMagicLabeling f k ↔
      G.IsEdgeMagicLabeling f k ∧ Set.BijOn (f ∘ .inl) Set.univ (Set.Icc 1 (Fintype.card V)) :=
  ⟨fun hf ↦ ⟨hf.1, hf.bijOn_vertex⟩,
    fun ⟨hf, hbij⟩ ↦ ⟨hf, fun v ↦ (hbij.mapsTo (Set.mem_univ v)).2⟩⟩

end SuperEdgeMagicAPI

/-- Pulling back a super edge-magic labeling along a graph isomorphism preserves the super
edge-magic property and valence. -/
theorem Iso.isSuperEdgeMagicLabeling_iff [Fintype V] [Fintype W] (φ : G ≃g H)
    (f : W ⊕ H.edgeSet → ℕ) (k : ℕ) :
    G.IsSuperEdgeMagicLabeling (f ∘ Sum.map φ φ.mapEdgeSet) k ↔
      H.IsSuperEdgeMagicLabeling f k := by
  rw [SimpleGraph.isSuperEdgeMagicLabeling_iff, SimpleGraph.isSuperEdgeMagicLabeling_iff,
    φ.isEdgeMagicLabeling_iff, Fintype.card_congr φ.toEquiv]
  exact and_congr_right fun _ ↦ ⟨fun h w ↦ by simpa using h (φ.symm w), fun h v ↦ h (φ v)⟩

/-- Pulling back a super edge-magic labeling along a graph isomorphism yields a super edge-magic
labeling. -/
theorem Iso.isSuperEdgeMagicLabeling_comp [Fintype V] [Fintype W] (φ : G ≃g H)
    {f : W ⊕ H.edgeSet → ℕ} {k : ℕ} (hf : H.IsSuperEdgeMagicLabeling f k) :
    G.IsSuperEdgeMagicLabeling (f ∘ Sum.map φ φ.mapEdgeSet) k :=
  (φ.isSuperEdgeMagicLabeling_iff f k).mpr hf

/-- A finite simple graph `G` is **super edge-magic** if it admits a super edge-magic labeling for
some valence `k : ℕ`. -/
@[expose]
def IsSuperEdgeMagic (G : SimpleGraph V) [Fintype V] : Prop :=
  ∃ f k, G.IsSuperEdgeMagicLabeling f k

lemma isSuperEdgeMagic_def (G : SimpleGraph V) [Fintype V] :
    G.IsSuperEdgeMagic = ∃ f k, G.IsSuperEdgeMagicLabeling f k := by
  rfl

@[simp, grind =]
lemma isSuperEdgeMagic_iff [Fintype V] :
    G.IsSuperEdgeMagic ↔ ∃ f k, G.IsSuperEdgeMagicLabeling f k := by
  rfl

/-- Every super edge-magic graph is edge-magic. -/
lemma IsSuperEdgeMagic.isEdgeMagic [Fintype V] (hG : G.IsSuperEdgeMagic) : G.IsEdgeMagic :=
  let ⟨f, k, hf⟩ := hG; ⟨f, k, hf.1⟩

/-- Being super edge-magic is invariant under graph isomorphism. -/
theorem Iso.isSuperEdgeMagic_iff [Fintype V] [Fintype W] (φ : G ≃g H) :
    G.IsSuperEdgeMagic ↔ H.IsSuperEdgeMagic :=
  ⟨fun ⟨f, k, hf⟩ ↦
      ⟨f ∘ Sum.map φ.symm φ.symm.mapEdgeSet, k, φ.symm.isSuperEdgeMagicLabeling_comp hf⟩,
    fun ⟨f, k, hf⟩ ↦
      ⟨f ∘ Sum.map φ φ.mapEdgeSet, k, φ.isSuperEdgeMagicLabeling_comp hf⟩⟩

end Labelings

/-! ### 2. Complementary Labelings -/

section Complementary

variable {V : Type*} {G : SimpleGraph V}

/-- The **complementary edge-magic labeling** of `f : V ⊕ G.edgeSet → ℕ`, reversing the interval
`{1, ..., |V| + |E|}` via `x ↦ |V| + |E| + 1 - f x`. -/
noncomputable def complEdgeMagicLabeling (G : SimpleGraph V) [Fintype V]
    (f : V ⊕ G.edgeSet → ℕ) : V ⊕ G.edgeSet → ℕ :=
  fun x ↦ Fintype.card V + G.edgeSet.ncard + 1 - f x

lemma complEdgeMagicLabeling_def (G : SimpleGraph V) [Fintype V] (f : V ⊕ G.edgeSet → ℕ) :
    G.complEdgeMagicLabeling f = fun x ↦ Fintype.card V + G.edgeSet.ncard + 1 - f x := by
  rfl

@[simp, grind =]
lemma complEdgeMagicLabeling_apply [Fintype V] (f : V ⊕ G.edgeSet → ℕ) (x : V ⊕ G.edgeSet) :
    G.complEdgeMagicLabeling f x = Fintype.card V + G.edgeSet.ncard + 1 - f x := by
  rfl

/-- When `G` has an edge, the valence of any edge-magic labeling is at most `3 * (|V| + |E|)`. -/
lemma IsEdgeMagicLabeling.valence_le_three_mul [Fintype V] {f : V ⊕ G.edgeSet → ℕ} {k : ℕ}
    (hne : G.edgeSet.Nonempty) (hf : G.IsEdgeMagicLabeling f k) :
    k ≤ 3 * (Fintype.card V + G.edgeSet.ncard) := by
  obtain ⟨e, he⟩ := hne
  induction e using Sym2.ind with | _ u v =>
    have := hf.le_card_add_ncard (.inl u); have := hf.le_card_add_ncard (.inl v)
    have := hf.le_card_add_ncard (.inr ⟨s(u, v), he⟩); have := hf.edge_sum (u := u) (v := v) he
    omega

private lemma bijOn_Icc_sub {α : Type*} {f : α → ℕ} {a b : ℕ}
    (hf : Set.BijOn f Set.univ (Set.Icc a b)) :
    Set.BijOn (fun x ↦ a + b - f x) Set.univ (Set.Icc a b) := by
  refine ⟨fun x _ ↦ ?_, fun x _ y _ hxy ↦ ?_, fun y hy ↦ ?_⟩
  · have h1 : a ≤ f x := (hf.mapsTo trivial).1; have h2 : f x ≤ b := (hf.mapsTo trivial).2
    dsimp only; exact ⟨by omega, by omega⟩
  · have hx1 : a ≤ f x := (hf.mapsTo trivial).1; have hx2 : f x ≤ b := (hf.mapsTo trivial).2
    have hy1 : a ≤ f y := (hf.mapsTo trivial).1; have hy2 : f y ≤ b := (hf.mapsTo trivial).2
    dsimp only at hxy; exact hf.injOn trivial trivial (by omega)
  · have hy1 : a ≤ y := hy.1; have hy2 : y ≤ b := hy.2
    obtain ⟨x, _, hx⟩ := hf.2.2 (show a + b - y ∈ Set.Icc a b from ⟨by omega, by omega⟩)
    exact ⟨x, trivial, by dsimp only; omega⟩

private lemma bijOn_sum_Icc {α β : Type*} {f : α → ℕ} {g : β → ℕ} {p m : ℕ}
    (hf : Set.BijOn f Set.univ (Set.Icc 1 p))
    (hg : Set.BijOn g Set.univ (Set.Icc (p + 1) (p + m))) :
    Set.BijOn (Sum.elim f g) Set.univ (Set.Icc 1 (p + m)) := by
  refine ⟨?_, ?_, fun y ⟨hy1, hy2⟩ ↦ ?_⟩
  · rintro (a | b) _
    · have ha1 : 1 ≤ f a := (hf.mapsTo trivial).1; have ha2 : f a ≤ p := (hf.mapsTo trivial).2
      dsimp only [Sum.elim_inl]; exact ⟨ha1, by omega⟩
    · have hb1 : p + 1 ≤ g b := (hg.mapsTo trivial).1
      have hb2 : g b ≤ p + m := (hg.mapsTo trivial).2
      dsimp only [Sum.elim_inr]; exact ⟨by omega, hb2⟩
  · rintro (a₁ | b₁) _ (a₂ | b₂) _ hxy
    · exact congrArg Sum.inl (hf.injOn trivial trivial hxy)
    · have ha2 : f a₁ ≤ p := (hf.mapsTo trivial).2
      have hb1 : p + 1 ≤ g b₂ := (hg.mapsTo trivial).1
      change f a₁ = g b₂ at hxy; omega
    · have hb1 : p + 1 ≤ g b₁ := (hg.mapsTo trivial).1
      have ha2 : f a₂ ≤ p := (hf.mapsTo trivial).2
      change g b₁ = f a₂ at hxy; omega
    · exact congrArg Sum.inr (hg.injOn trivial trivial hxy)
  · by_cases hle : y ≤ p
    · obtain ⟨a, _, ha⟩ := hf.2.2 ⟨hy1, hle⟩; exact ⟨.inl a, trivial, ha⟩
    · obtain ⟨b, _, hb⟩ := hg.2.2 ⟨by omega, hy2⟩; exact ⟨.inr b, trivial, hb⟩

/-- The complementary labeling of an edge-magic labeling on a graph with at least one edge is
edge-magic with valence `3 * (|V| + |E| + 1) - k`. -/
theorem IsEdgeMagicLabeling.compl [Fintype V] {f : V ⊕ G.edgeSet → ℕ} {k : ℕ}
    (hne : G.edgeSet.Nonempty) (hf : G.IsEdgeMagicLabeling f k) :
    G.IsEdgeMagicLabeling (G.complEdgeMagicLabeling f)
      (3 * (Fintype.card V + G.edgeSet.ncard + 1) - k) := by
  refine ⟨?_, fun u v h ↦ ?_⟩
  · simpa [complEdgeMagicLabeling_def, Nat.add_comm 1] using bijOn_Icc_sub hf.1
  · have := hf.le_card_add_ncard (.inl u); have := hf.le_card_add_ncard (.inl v)
    have := hf.le_card_add_ncard (.inr ⟨s(u, v), h⟩); have := hf.edge_sum h
    have := hf.valence_le_three_mul hne
    simp only [complEdgeMagicLabeling_apply]; omega

/-- Taking the complementary edge-magic labeling twice recovers `f`. -/
lemma IsEdgeMagicLabeling.compl_compl [Fintype V] {f : V ⊕ G.edgeSet → ℕ} {k : ℕ}
    (hf : G.IsEdgeMagicLabeling f k) :
    G.complEdgeMagicLabeling (G.complEdgeMagicLabeling f) = f := by
  funext x
  have := hf.one_le x; have := hf.le_card_add_ncard x
  simp only [complEdgeMagicLabeling_apply]; omega

/-- The **complementary super edge-magic labeling** of `f : V ⊕ G.edgeSet → ℕ`, reversing the
vertex labels inside `{1, ..., |V|}` and the edge labels inside `{|V| + 1, ..., |V| + |E|}`. -/
noncomputable def complSuperEdgeMagicLabeling (G : SimpleGraph V) [Fintype V]
    (f : V ⊕ G.edgeSet → ℕ) : V ⊕ G.edgeSet → ℕ :=
  Sum.elim (fun v ↦ Fintype.card V + 1 - f (.inl v))
    (fun e ↦ 2 * Fintype.card V + G.edgeSet.ncard + 1 - f (.inr e))

lemma complSuperEdgeMagicLabeling_def (G : SimpleGraph V) [Fintype V] (f : V ⊕ G.edgeSet → ℕ) :
    G.complSuperEdgeMagicLabeling f =
      Sum.elim (fun v ↦ Fintype.card V + 1 - f (.inl v))
        (fun e ↦ 2 * Fintype.card V + G.edgeSet.ncard + 1 - f (.inr e)) := by
  rfl

@[simp, grind =]
lemma complSuperEdgeMagicLabeling_inl [Fintype V] (f : V ⊕ G.edgeSet → ℕ) (v : V) :
    G.complSuperEdgeMagicLabeling f (.inl v) = Fintype.card V + 1 - f (.inl v) := by
  rfl

@[simp, grind =]
lemma complSuperEdgeMagicLabeling_inr [Fintype V] (f : V ⊕ G.edgeSet → ℕ) (e : G.edgeSet) :
    G.complSuperEdgeMagicLabeling f (.inr e) =
      2 * Fintype.card V + G.edgeSet.ncard + 1 - f (.inr e) := by
  rfl

/-- When `G` has an edge, the valence of any super edge-magic labeling is at most
`3 * |V| + |E|`. -/
lemma IsSuperEdgeMagicLabeling.valence_le_four_mul [Fintype V] {f : V ⊕ G.edgeSet → ℕ} {k : ℕ}
    (hne : G.edgeSet.Nonempty) (hf : G.IsSuperEdgeMagicLabeling f k) :
    k ≤ 3 * Fintype.card V + G.edgeSet.ncard := by
  obtain ⟨e, he⟩ := hne
  induction e using Sym2.ind with | _ u v =>
    have := hf.vertex_le_card u; have := hf.vertex_le_card v
    have := hf.1.le_card_add_ncard (.inr ⟨s(u, v), he⟩)
    have := hf.1.edge_sum (u := u) (v := v) he; omega

/-- The complementary super edge-magic labeling on a graph with at least one edge is super
edge-magic with valence `4 * |V| + |E| + 3 - k`. -/
theorem IsSuperEdgeMagicLabeling.compl [Fintype V] {f : V ⊕ G.edgeSet → ℕ} {k : ℕ}
    (hne : G.edgeSet.Nonempty) (hf : G.IsSuperEdgeMagicLabeling f k) :
    G.IsSuperEdgeMagicLabeling (G.complSuperEdgeMagicLabeling f)
      (4 * Fintype.card V + G.edgeSet.ncard + 3 - k) := by
  have hv := bijOn_Icc_sub hf.bijOn_vertex
  have he := bijOn_Icc_sub hf.bijOn_edge
  have hbij : Set.BijOn (G.complSuperEdgeMagicLabeling f) Set.univ
      (Set.Icc 1 (Fintype.card V + G.edgeSet.ncard)) := by
    refine bijOn_sum_Icc (by simpa [Nat.add_comm 1] using hv) ?_
    convert he using 1; funext e; simp only [Function.comp_apply]; omega
  refine ⟨⟨hbij, fun u v h ↦ ?_⟩, fun v ↦ ?_⟩
  · have := hf.vertex_le_card u; have := hf.vertex_le_card v
    have := hf.1.le_card_add_ncard (.inr ⟨s(u, v), h⟩); have := hf.1.edge_sum h
    have := hf.valence_le_four_mul hne
    simp only [complSuperEdgeMagicLabeling_inl, complSuperEdgeMagicLabeling_inr]; omega
  · have := hf.one_le_vertex v; simp only [complSuperEdgeMagicLabeling_inl]; omega

/-- Taking the complementary super edge-magic labeling twice recovers `f`. -/
lemma IsSuperEdgeMagicLabeling.compl_compl [Fintype V] {f : V ⊕ G.edgeSet → ℕ} {k : ℕ}
    (hf : G.IsSuperEdgeMagicLabeling f k) :
    G.complSuperEdgeMagicLabeling (G.complSuperEdgeMagicLabeling f) = f := by
  funext x
  cases x with
  | inl v =>
    have := hf.one_le_vertex v; have := hf.vertex_le_card v
    simp only [complSuperEdgeMagicLabeling_inl]; omega
  | inr e =>
    have := hf.card_lt_edge e; have := hf.1.le_card_add_ncard (.inr e)
    simp only [complSuperEdgeMagicLabeling_inr]; omega

/-- Complementary super edge-magic labelings map consecutive valences `k₁, k₁ + 1` to consecutive
valences in reverse order. -/
lemma IsSuperEdgeMagicLabeling.compl_valence_consecutive [Fintype V]
    {f₁ f₂ : V ⊕ G.edgeSet → ℕ} {k₁ k₂ : ℕ}
    (hne : G.edgeSet.Nonempty) (h₁ : G.IsSuperEdgeMagicLabeling f₁ k₁)
    (h₂ : G.IsSuperEdgeMagicLabeling f₂ k₂) (hk : k₁ + 1 = k₂) :
    (4 * Fintype.card V + G.edgeSet.ncard + 3 - k₂) + 1 =
      4 * Fintype.card V + G.edgeSet.ncard + 3 - k₁ := by
  have := h₁.valence_le_four_mul hne; have := h₂.valence_le_four_mul hne; omega

end Complementary

/-! ### 3. Induced Edge Sums, Characteristics, and Consecutive-Sum Characterization -/

section ConsecutiveSums

variable {V : Type*} {G : SimpleGraph V}

/-- The set of **induced edge sums** `{f u + f v | u ~ v}` of a vertex labeling `f : V → ℕ`. -/
def inducedEdgeSums (G : SimpleGraph V) (f : V → ℕ) : Set ℕ :=
  {s | ∃ u v, G.Adj u v ∧ f u + f v = s}

lemma inducedEdgeSums_def (G : SimpleGraph V) (f : V → ℕ) :
    G.inducedEdgeSums f = {s | ∃ u v, G.Adj u v ∧ f u + f v = s} := by
  rfl

@[simp, grind =]
lemma mem_inducedEdgeSums_iff (f : V → ℕ) (s : ℕ) :
    s ∈ G.inducedEdgeSums f ↔ ∃ u v, G.Adj u v ∧ f u + f v = s := by
  rfl

lemma inducedEdgeSums_nonempty (hne : G.edgeSet.Nonempty) (f : V → ℕ) :
    (G.inducedEdgeSums f).Nonempty := by
  obtain ⟨e, he⟩ := hne
  induction e using Sym2.ind with | _ u v => exact ⟨f u + f v, u, v, he, rfl⟩

lemma inducedEdgeSums_finite [Finite V] (f : V → ℕ) : (G.inducedEdgeSums f).Finite :=
  (Set.finite_range fun p : V × V ↦ f p.1 + f p.2).subset fun _ ⟨u, v, _, h⟩ ↦ ⟨(u, v), h⟩

/-- For any bijective `[1, |V|]` vertex labeling `f`, every induced edge sum lies in
`{3, ..., 2|V| - 1}`. -/
lemma inducedEdgeSums_subset_Icc [Fintype V] {f : V → ℕ}
    (hf : Set.BijOn f Set.univ (Set.Icc 1 (Fintype.card V))) :
    G.inducedEdgeSums f ⊆ Set.Icc 3 (2 * Fintype.card V - 1) := by
  rintro s ⟨u, v, huv, rfl⟩
  obtain ⟨hu1, hu2⟩ := hf.mapsTo (x := u) trivial
  obtain ⟨hv1, hv2⟩ := hf.mapsTo (x := v) trivial
  have hne : f u ≠ f v := fun h ↦ huv.ne (Set.injOn_univ.mp hf.injOn h)
  exact ⟨by omega, by omega⟩

private lemma range_edgeVertexSum (G : SimpleGraph V) (f : V → ℕ) :
    Set.range (fun e : G.edgeSet ↦ edgeVertexSum f e.val) = G.inducedEdgeSums f :=
  Set.ext fun _ ↦ ⟨fun ⟨⟨e, he⟩, hs⟩ ↦ by
      subst hs; induction e using Sym2.ind with | _ u v => exact ⟨u, v, he, rfl⟩,
    fun ⟨u, v, huv, hs⟩ ↦ ⟨⟨s(u, v), huv⟩, hs⟩⟩

/-- The number of distinct induced edge sums is at most `|E(G)|`. -/
lemma inducedEdgeSums_ncard_le_edgeSet_ncard [Finite V] (f : V → ℕ) :
    (G.inducedEdgeSums f).ncard ≤ G.edgeSet.ncard := by
  rw [← range_edgeVertexSum, ← Set.image_univ]
  exact (Set.ncard_image_le (Set.toFinite _)).trans_eq (by rw [Set.ncard_univ, Nat.card_coe_set_eq])

/-- The **low characteristic** of a vertex labeling `f : V → ℕ` is the minimum induced edge sum
`sInf (G.inducedEdgeSums f)` (and `0` when `G` is edgeless). -/
noncomputable def lowCharacteristic (G : SimpleGraph V) (f : V → ℕ) : ℕ :=
  sInf (G.inducedEdgeSums f)

/-- The **high characteristic** of a vertex labeling `f : V → ℕ` is the maximum induced edge sum
`sSup (G.inducedEdgeSums f)` (and `0` when `G` is edgeless). -/
noncomputable def highCharacteristic (G : SimpleGraph V) (f : V → ℕ) : ℕ :=
  sSup (G.inducedEdgeSums f)

lemma lowCharacteristic_def (G : SimpleGraph V) (f : V → ℕ) :
    G.lowCharacteristic f = sInf (G.inducedEdgeSums f) := by
  rfl

lemma highCharacteristic_def (G : SimpleGraph V) (f : V → ℕ) :
    G.highCharacteristic f = sSup (G.inducedEdgeSums f) := by
  rfl

lemma lowCharacteristic_mem (hne : G.edgeSet.Nonempty) (f : V → ℕ) :
    G.lowCharacteristic f ∈ G.inducedEdgeSums f := Nat.sInf_mem (G.inducedEdgeSums_nonempty hne f)

lemma lowCharacteristic_le {f : V → ℕ} {s : ℕ} (hs : s ∈ G.inducedEdgeSums f) :
    G.lowCharacteristic f ≤ s := Nat.sInf_le hs

lemma highCharacteristic_mem [Finite V] (hne : G.edgeSet.Nonempty) (f : V → ℕ) :
    G.highCharacteristic f ∈ G.inducedEdgeSums f :=
  Nat.sSup_mem (G.inducedEdgeSums_nonempty hne f) (G.inducedEdgeSums_finite f).bddAbove

lemma le_highCharacteristic [Finite V] {f : V → ℕ} {s : ℕ} (hs : s ∈ G.inducedEdgeSums f) :
    s ≤ G.highCharacteristic f := le_csSup (G.inducedEdgeSums_finite f).bddAbove hs

lemma lowCharacteristic_le_highCharacteristic [Finite V] (hne : G.edgeSet.Nonempty) (f : V → ℕ) :
    G.lowCharacteristic f ≤ G.highCharacteristic f :=
  G.lowCharacteristic_le (G.highCharacteristic_mem hne f)

lemma three_le_lowCharacteristic [Fintype V] (hne : G.edgeSet.Nonempty) {f : V → ℕ}
    (hf : Set.BijOn f Set.univ (Set.Icc 1 (Fintype.card V))) : 3 ≤ G.lowCharacteristic f :=
  (G.inducedEdgeSums_subset_Icc hf (G.lowCharacteristic_mem hne f)).1

lemma highCharacteristic_le_two_mul_sub_one [Fintype V] (hne : G.edgeSet.Nonempty) {f : V → ℕ}
    (hf : Set.BijOn f Set.univ (Set.Icc 1 (Fintype.card V))) :
    G.highCharacteristic f ≤ 2 * Fintype.card V - 1 :=
  (G.inducedEdgeSums_subset_Icc hf (G.highCharacteristic_mem hne f)).2

/-- For a super edge-magic labeling on a graph with at least one edge, the valence satisfies
`k ≥ |V| + |E| + 3`. -/
lemma IsSuperEdgeMagicLabeling.valence_ge_card_add_ncard_add_three [Fintype V]
    {f : V ⊕ G.edgeSet → ℕ} {k : ℕ} (hne : G.edgeSet.Nonempty)
    (hf : G.IsSuperEdgeMagicLabeling f k) :
    Fintype.card V + G.edgeSet.ncard + 3 ≤ k := by
  have hpos : 0 < G.edgeSet.ncard := hne.ncard_pos (Set.toFinite _)
  obtain ⟨⟨e, heG⟩, _, he⟩ := hf.bijOn_edge.2.2 ⟨by omega, le_rfl⟩
  induction e using Sym2.ind with | _ u v =>
    have h3 : 3 ≤ f (.inl u) + f (.inl v) :=
      (G.inducedEdgeSums_subset_Icc hf.bijOn_vertex ⟨u, v, heG, rfl⟩).1
    have := hf.1.edge_sum (u := u) (v := v) heG
    change f (.inr ⟨s(u, v), heG⟩) = Fintype.card V + G.edgeSet.ncard at he; omega

/-- For a super edge-magic labeling on a graph with at least one edge, the valence satisfies
`k ≤ 3 * |V|`. -/
lemma IsSuperEdgeMagicLabeling.valence_le_three_mul_card [Fintype V]
    {f : V ⊕ G.edgeSet → ℕ} {k : ℕ} (hne : G.edgeSet.Nonempty)
    (hf : G.IsSuperEdgeMagicLabeling f k) : k ≤ 3 * Fintype.card V := by
  have hpos : 0 < G.edgeSet.ncard := hne.ncard_pos (Set.toFinite _)
  obtain ⟨⟨e, heG⟩, _, he⟩ := hf.bijOn_edge.2.2 ⟨le_rfl, by omega⟩
  induction e using Sym2.ind with | _ u v =>
    have hu : f (.inl u) ≤ Fintype.card V := hf.vertex_le_card u
    have hv : f (.inl v) ≤ Fintype.card V := hf.vertex_le_card v
    have hneq : f (.inl u) ≠ f (.inl v) :=
      fun h ↦ G.ne_of_adj heG (Sum.inl.inj (hf.1.injective h))
    have := hf.1.edge_sum (u := u) (v := v) heG
    change f (.inr ⟨s(u, v), heG⟩) = Fintype.card V + 1 at he; omega

/-- The induced edge sums of a super edge-magic labeling form the exact consecutive interval
`[k - (|V| + |E|), k - (|V| + 1)]`. -/
theorem IsSuperEdgeMagicLabeling.inducedEdgeSums_eq_Icc [Fintype V]
    {f : V ⊕ G.edgeSet → ℕ} {k : ℕ} (hne : G.edgeSet.Nonempty)
    (hf : G.IsSuperEdgeMagicLabeling f k) :
    G.inducedEdgeSums (f ∘ .inl) =
      Set.Icc (k - (Fintype.card V + G.edgeSet.ncard)) (k - (Fintype.card V + 1)) := by
  have hk := hf.valence_ge_card_add_ncard_add_three hne
  ext s
  refine ⟨fun ⟨u, v, huv, hs⟩ ↦ ?_, fun ⟨hs1, hs2⟩ ↦ ?_⟩
  · subst hs; have := hf.1.edge_sum huv; have := hf.card_lt_edge ⟨s(u, v), huv⟩
    have := hf.1.le_card_add_ncard (.inr ⟨s(u, v), huv⟩)
    change k - (Fintype.card V + G.edgeSet.ncard) ≤ f (.inl u) + f (.inl v) ∧
      f (.inl u) + f (.inl v) ≤ k - (Fintype.card V + 1)
    exact ⟨by omega, by omega⟩
  · obtain ⟨⟨e, heG⟩, _, he⟩ := hf.bijOn_edge.2.2 (show k - s ∈ _ from ⟨by omega, by omega⟩)
    induction e using Sym2.ind with | _ u v =>
      have := hf.1.edge_sum (u := u) (v := v) heG
      change f (.inr ⟨s(u, v), heG⟩) = k - s at he
      exact ⟨u, v, heG, by change f (.inl u) + f (.inl v) = s; omega⟩

/-- The low characteristic of a super edge-magic labeling equals `k - (|V| + |E|)`. -/
lemma IsSuperEdgeMagicLabeling.lowCharacteristic_eq [Fintype V]
    {f : V ⊕ G.edgeSet → ℕ} {k : ℕ} (hne : G.edgeSet.Nonempty)
    (hf : G.IsSuperEdgeMagicLabeling f k) :
    G.lowCharacteristic (f ∘ .inl) = k - (Fintype.card V + G.edgeSet.ncard) := by
  have hk := hf.valence_ge_card_add_ncard_add_three hne
  have hpos : 0 < G.edgeSet.ncard := hne.ncard_pos (Set.toFinite _)
  rw [lowCharacteristic_def, hf.inducedEdgeSums_eq_Icc hne]
  exact le_antisymm (Nat.sInf_le ⟨le_rfl, by omega⟩)
    (le_csInf ⟨_, ⟨le_rfl, by omega⟩⟩ fun _ hx ↦ hx.1)

/-- The valence `k` of a super edge-magic labeling equals `|V| + |E| + γ(f)`. -/
lemma IsSuperEdgeMagicLabeling.valence_eq_add_lowCharacteristic [Fintype V]
    {f : V ⊕ G.edgeSet → ℕ} {k : ℕ} (hne : G.edgeSet.Nonempty)
    (hf : G.IsSuperEdgeMagicLabeling f k) :
    k = Fintype.card V + G.edgeSet.ncard + G.lowCharacteristic (f ∘ .inl) := by
  have := hf.valence_ge_card_add_ncard_add_three hne; rw [hf.lowCharacteristic_eq hne]; omega

/-- The high characteristic of a super edge-magic labeling equals `k - (|V| + 1)`. -/
lemma IsSuperEdgeMagicLabeling.highCharacteristic_eq [Fintype V]
    {f : V ⊕ G.edgeSet → ℕ} {k : ℕ} (hne : G.edgeSet.Nonempty)
    (hf : G.IsSuperEdgeMagicLabeling f k) :
    G.highCharacteristic (f ∘ .inl) = k - (Fintype.card V + 1) := by
  have hk := hf.valence_ge_card_add_ncard_add_three hne
  have hpos : 0 < G.edgeSet.ncard := hne.ncard_pos (Set.toFinite _)
  rw [highCharacteristic_def, hf.inducedEdgeSums_eq_Icc hne]
  exact le_antisymm (csSup_le ⟨_, ⟨by omega, le_rfl⟩⟩ fun _ hx ↦ hx.2)
    (le_csSup (Set.finite_Icc _ _).bddAbove ⟨by omega, le_rfl⟩)

/-- For a super edge-magic labeling, all `|E(G)|` edges have distinct induced edge sums. -/
lemma IsSuperEdgeMagicLabeling.ncard_inducedEdgeSums [Fintype V]
    {f : V ⊕ G.edgeSet → ℕ} {k : ℕ} (hne : G.edgeSet.Nonempty)
    (hf : G.IsSuperEdgeMagicLabeling f k) :
    (G.inducedEdgeSums (f ∘ .inl)).ncard = G.edgeSet.ncard := by
  have := hf.valence_ge_card_add_ncard_add_three hne; have := hne.ncard_pos (Set.toFinite _)
  rw [hf.inducedEdgeSums_eq_Icc hne, Set.ncard_Icc_nat]; omega

/-- Canonical extension of a vertex labeling `fV : V → ℕ` to a total labeling of `G` with magic
constant `Nat.card V + G.edgeSet.ncard + s`. -/
@[expose]
noncomputable def superEdgeMagicExtend (G : SimpleGraph V) (fV : V → ℕ) (s : ℕ) :
    V ⊕ G.edgeSet → ℕ :=
  Sum.elim fV (fun e ↦ Nat.card V + G.edgeSet.ncard + s - edgeVertexSum fV e.val)

lemma superEdgeMagicExtend_def (G : SimpleGraph V) (fV : V → ℕ) (s : ℕ) :
    G.superEdgeMagicExtend fV s =
      Sum.elim fV (fun e ↦ Nat.card V + G.edgeSet.ncard + s - edgeVertexSum fV e.val) := rfl

@[simp]
lemma superEdgeMagicExtend_inl (G : SimpleGraph V) (fV : V → ℕ) (s : ℕ) (v : V) :
    G.superEdgeMagicExtend fV s (Sum.inl v) = fV v := rfl

@[simp]
lemma superEdgeMagicExtend_inr (G : SimpleGraph V) (fV : V → ℕ) (s : ℕ) (e : G.edgeSet) :
    G.superEdgeMagicExtend fV s (Sum.inr e) =
      Nat.card V + G.edgeSet.ncard + s - edgeVertexSum fV e.val := rfl

/-- **Figueroa-Centeno--Ichishima--Muntaner-Batle extension**: if `fV` bijects `V` onto
`{1, ..., Fintype.card V}` and `e ↦ edgeVertexSum fV e.1` bijects `G.edgeSet` onto
`Set.Ico s (s + G.edgeSet.ncard)`, then `G.superEdgeMagicExtend fV s` is a super edge-magic
labeling with valence `Fintype.card V + G.edgeSet.ncard + s`. -/
theorem isSuperEdgeMagicLabeling_superEdgeMagicExtend [Fintype V]
    {fV : V → ℕ} {s : ℕ} (hfV : Set.BijOn fV Set.univ (Set.Icc 1 (Fintype.card V)))
    (hs : Set.BijOn (fun e : G.edgeSet ↦ edgeVertexSum fV e.val) Set.univ
      (Set.Ico s (s + G.edgeSet.ncard))) :
    G.IsSuperEdgeMagicLabeling (G.superEdgeMagicExtend fV s)
      (Fintype.card V + G.edgeSet.ncard + s) := by
  let p := Fintype.card V
  let q := G.edgeSet.ncard
  let c := p + q + s
  have hp : p = Nat.card V := Nat.card_eq_fintype_card.symm
  have hbij_e : Set.BijOn (fun e : G.edgeSet ↦ G.superEdgeMagicExtend fV s (.inr e)) Set.univ
      (Set.Icc (p + 1) (p + q)) := by
    refine ⟨fun e _ ↦ ?_, fun e₁ _ e₂ _ h ↦ ?_, fun k ⟨hk1, hk2⟩ ↦ ?_⟩
    · have he := hs.mapsTo (Set.mem_univ e); rw [Set.mem_Ico] at he
      dsimp only; rw [superEdgeMagicExtend_inr, ← hp]; exact ⟨by omega, by omega⟩
    · have he₁ := (hs.mapsTo (Set.mem_univ e₁)).2
      have he₂ := (hs.mapsTo (Set.mem_univ e₂)).2
      simp only [superEdgeMagicExtend_inr, ← hp] at h
      exact hs.injOn (Set.mem_univ e₁) (Set.mem_univ e₂) (by omega)
    · obtain ⟨e, _, he⟩ := hs.surjOn (show c - k ∈ Set.Ico s (s + q) by
        rw [Set.mem_Ico]; exact ⟨by omega, by omega⟩)
      refine ⟨e, Set.mem_univ _, ?_⟩
      dsimp only; rw [superEdgeMagicExtend_inr, ← hp]; dsimp only at he; omega
  have hF_eq : G.superEdgeMagicExtend fV s =
      Sum.elim fV (fun e ↦ G.superEdgeMagicExtend fV s (.inr e)) := by
    funext x; cases x <;> rfl
  refine ⟨⟨hF_eq ▸ bijOn_sum_Icc hfV hbij_e, fun u v huv ↦ ?_⟩,
    fun v ↦ (hfV.mapsTo (Set.mem_univ v)).2⟩
  have he := (hs.mapsTo (Set.mem_univ ⟨s(u, v), G.mem_edgeSet.mpr huv⟩)).2
  simp only [edgeVertexSum_mk] at he
  simp only [superEdgeMagicExtend_inl, superEdgeMagicExtend_inr, edgeVertexSum_mk, ← hp]; omega

/-- **Figueroa-Centeno--Ichishima--Muntaner-Batle (2001) extension**: if `G` has at least one edge,
`f : V → ℕ` bijects `V` onto `{1, ..., |V|}`, and `G.inducedEdgeSums f = {s, ..., s + |E| - 1}`,
then `f` extends uniquely to a super edge-magic labeling `F` of `G` with valence
`|V| + |E| + s`. -/
theorem exists_isSuperEdgeMagicLabeling_of_inducedEdgeSums_eq_Icc [Fintype V]
    (hne : G.edgeSet.Nonempty) {f : V → ℕ} {s : ℕ}
    (hf : Set.BijOn f Set.univ (Set.Icc 1 (Fintype.card V)))
    (hsums : G.inducedEdgeSums f = Set.Icc s (s + G.edgeSet.ncard - 1)) :
    ∃! F : V ⊕ G.edgeSet → ℕ,
      F ∘ .inl = f ∧ G.IsSuperEdgeMagicLabeling F (Fintype.card V + G.edgeSet.ncard + s) := by
  have hpos : 0 < G.edgeSet.ncard := hne.ncard_pos (Set.toFinite _)
  have hIco : G.inducedEdgeSums f = Set.Ico s (s + G.edgeSet.ncard) := by
    rw [hsums]; ext x; simp only [Set.mem_Icc, Set.mem_Ico]; omega
  have hs : Set.BijOn (fun e : G.edgeSet ↦ edgeVertexSum f e.val) Set.univ
      (Set.Ico s (s + G.edgeSet.ncard)) := by
    have hinj : Function.Injective (fun e : G.edgeSet ↦ edgeVertexSum f e.val) := by
      have hcard : ((fun e : G.edgeSet ↦ edgeVertexSum f e.val) '' Set.univ).ncard =
          (Set.univ : Set G.edgeSet).ncard := by
        rw [Set.image_univ, range_edgeVertexSum, hsums, Set.ncard_Icc_nat, Set.ncard_univ,
          Nat.card_coe_set_eq]; omega
      exact Set.injOn_univ.mp (Set.injOn_of_ncard_image_eq hcard (Set.toFinite _))
    refine ⟨fun e _ ↦ hIco ▸ range_edgeVertexSum G f ▸ ⟨e, rfl⟩, Set.injOn_univ.mpr hinj,
      fun y hy ↦ ?_⟩
    rw [← hIco, ← range_edgeVertexSum] at hy; obtain ⟨e, rfl⟩ := hy; exact ⟨e, trivial, rfl⟩
  have hF : G.IsSuperEdgeMagicLabeling (G.superEdgeMagicExtend f s)
      (Fintype.card V + G.edgeSet.ncard + s) :=
    G.isSuperEdgeMagicLabeling_superEdgeMagicExtend hf hs
  refine ⟨G.superEdgeMagicExtend f s, ⟨rfl, hF⟩, fun F' ⟨hF'v, hF'm⟩ ↦ funext fun x ↦ ?_⟩
  cases x with
  | inl v => exact congrFun hF'v v
  | inr e =>
    rcases e with ⟨e, heG⟩
    induction e using Sym2.ind with | _ u v =>
      have := hF'm.1.edge_sum (u := u) (v := v) heG; have := hF.1.edge_sum (u := u) (v := v) heG
      have : F' (.inl u) = G.superEdgeMagicExtend f s (.inl u) := congrFun hF'v u
      have : F' (.inl v) = G.superEdgeMagicExtend f s (.inl v) := congrFun hF'v v
      omega

/-- Every super edge-magic labeling `f` with valence `k` on a non-edgeless graph arises via
`superEdgeMagicExtend` with consecutive edge vertex sums starting at `s = k - (|V| + |E|)`. -/
theorem IsSuperEdgeMagicLabeling.exists_bijOn_consecutive [Fintype V]
    {f : V ⊕ G.edgeSet → ℕ} {k : ℕ} (hne : G.edgeSet.Nonempty)
    (hf : G.IsSuperEdgeMagicLabeling f k) :
    ∃ s : ℕ, k = Fintype.card V + G.edgeSet.ncard + s ∧
      Set.BijOn (f ∘ .inl) Set.univ (Set.Icc 1 (Fintype.card V)) ∧
      Set.BijOn (fun e : G.edgeSet ↦ edgeVertexSum (f ∘ .inl) e.val) Set.univ
        (Set.Ico s (s + G.edgeSet.ncard)) := by
  have hpos : 0 < G.edgeSet.ncard := hne.ncard_pos (Set.toFinite _)
  have hk := hf.valence_ge_card_add_ncard_add_three hne
  let s := k - (Fintype.card V + G.edgeSet.ncard)
  refine ⟨s, by omega, hf.bijOn_vertex, ?_⟩
  refine ⟨fun e _ ↦ ?_, fun e₁ _ e₂ _ hsum ↦ ?_, fun m hm ↦ ?_⟩
  · have he := hf.bijOn_edge.mapsTo (Set.mem_univ e)
    rcases e with ⟨e, heG⟩
    induction e using Sym2.ind with | _ u v =>
      have hsum := hf.1.edge_sum (u := u) (v := v) heG
      simp only [Set.mem_Ico, Function.comp_apply, edgeVertexSum_mk] at he ⊢
      rw [Set.mem_Icc] at he; exact ⟨by omega, by omega⟩
  · rcases e₁ with ⟨e₁, he₁⟩; rcases e₂ with ⟨e₂, he₂⟩
    induction e₁ using Sym2.ind with | _ u₁ v₁ =>
    induction e₂ using Sym2.ind with | _ u₂ v₂ =>
      have hs1 := hf.1.edge_sum (u := u₁) (v := v₁) he₁
      have hs2 := hf.1.edge_sum (u := u₂) (v := v₂) he₂
      simp only [Function.comp_apply, edgeVertexSum_mk] at hsum
      exact hf.bijOn_edge.injOn (Set.mem_univ _) (Set.mem_univ _) (by
        change f (.inr ⟨s(u₁, v₁), he₁⟩) = f (.inr ⟨s(u₂, v₂), he₂⟩); omega)
  · rw [Set.mem_Ico] at hm
    obtain ⟨⟨e, heG⟩, _, he⟩ := hf.bijOn_edge.surjOn
      (show k - m ∈ Set.Icc (Fintype.card V + 1) (Fintype.card V + G.edgeSet.ncard) from
        ⟨by omega, by omega⟩)
    induction e using Sym2.ind with | _ u v =>
      have hsum := hf.1.edge_sum (u := u) (v := v) heG
      change f (.inr ⟨s(u, v), heG⟩) = k - m at he
      exact ⟨⟨s(u, v), heG⟩, Set.mem_univ _, by
        simp only [Function.comp_apply, edgeVertexSum_mk]; omega⟩

/-- **Figueroa-Centeno--Ichishima--Muntaner-Batle (2001) consecutive-sum characterization**: a
finite simple graph with at least one edge is super edge-magic if and only if some bijective
`[1, |V|]` vertex labeling induces `|E(G)|` consecutive edge sums. -/
theorem isSuperEdgeMagic_iff_exists_consecutive [Fintype V] (hne : G.edgeSet.Nonempty) :
    G.IsSuperEdgeMagic ↔
      ∃ (f : V → ℕ) (s : ℕ),
        Set.BijOn f Set.univ (Set.Icc 1 (Fintype.card V)) ∧
          G.inducedEdgeSums f = Set.Icc s (s + G.edgeSet.ncard - 1) := by
  have hpos : 0 < G.edgeSet.ncard := hne.ncard_pos (Set.toFinite _)
  constructor
  · rintro ⟨F, k, hF⟩
    refine ⟨F ∘ .inl, k - (Fintype.card V + G.edgeSet.ncard), hF.bijOn_vertex, ?_⟩
    have := hF.valence_ge_card_add_ncard_add_three hne
    rw [hF.inducedEdgeSums_eq_Icc hne]; congr 1; omega
  · rintro ⟨f, s, hf, hsums⟩
    obtain ⟨F, ⟨-, hF⟩, -⟩ :=
      G.exists_isSuperEdgeMagicLabeling_of_inducedEdgeSums_eq_Icc hne hf hsums
    exact ⟨F, _, hF⟩

/-- Unconditional half-open interval form of the consecutive induced edge-sum characterization
(valid even when `G.edgeSet = ∅`): `G` is super edge-magic if and only if some bijection
`f : V → [1, |V|]` satisfies `G.inducedEdgeSums f = Set.Ico s (s + |E(G)|)`. -/
theorem isSuperEdgeMagic_iff_exists_consecutive_Ico [Fintype V] :
    G.IsSuperEdgeMagic ↔
      ∃ (f : V → ℕ) (s : ℕ),
        Set.BijOn f Set.univ (Set.Icc 1 (Fintype.card V)) ∧
          G.inducedEdgeSums f = Set.Ico s (s + G.edgeSet.ncard) := by
  by_cases hne : G.edgeSet.Nonempty
  · have hpos : 0 < G.edgeSet.ncard := hne.ncard_pos (Set.toFinite _)
    rw [G.isSuperEdgeMagic_iff_exists_consecutive hne]
    refine exists_congr fun f ↦ exists_congr fun s ↦ and_congr_right fun _ ↦ ?_
    have hI : Set.Icc s (s + G.edgeSet.ncard - 1) = Set.Ico s (s + G.edgeSet.ncard) := by
      ext x; simp only [Set.mem_Icc, Set.mem_Ico]; omega
    rw [hI]
  · have hemp : G.edgeSet = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    have hq : G.edgeSet.ncard = 0 := by rw [hemp, Set.ncard_empty]
    have hsums_emp : ∀ f : V → ℕ, G.inducedEdgeSums f = ∅ := fun f ↦ by
      ext x; simp only [mem_inducedEdgeSums_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨u, v, huv, -⟩
      exact Set.notMem_empty (s(u, v)) (hemp ▸ huv)
    constructor
    · rintro ⟨F, _, hF⟩
      exact ⟨F ∘ .inl, 0, hF.bijOn_vertex, by rw [hsums_emp, hq, add_zero, Set.Ico_self]⟩
    · rintro ⟨f, _, hf, -⟩
      let F : V ⊕ G.edgeSet → ℕ :=
        Sum.elim f (fun e ↦ (Set.notMem_empty e.val (hemp ▸ e.property)).elim)
      refine ⟨F, 0, ⟨⟨?_, fun u v huv ↦ (Set.notMem_empty s(u, v) (hemp ▸ huv)).elim⟩,
        fun v ↦ (hf.mapsTo trivial).2⟩⟩
      rw [hq, add_zero]
      refine ⟨?_, ?_, fun y hy ↦ ?_⟩
      · rintro (v | e) _
        · exact hf.mapsTo trivial
        · exact (Set.notMem_empty e.val (hemp ▸ e.property)).elim
      · rintro (v₁ | e₁) _ (v₂ | e₂) _ hxy
        · exact congrArg Sum.inl (hf.injOn trivial trivial hxy)
        · exact (Set.notMem_empty e₂.val (hemp ▸ e₂.property)).elim
        · exact (Set.notMem_empty e₁.val (hemp ▸ e₁.property)).elim
        · exact (Set.notMem_empty e₁.val (hemp ▸ e₁.property)).elim
      · obtain ⟨v, _, hv⟩ := hf.2.2 hy
        exact ⟨.inl v, trivial, hv⟩

end ConsecutiveSums

end SimpleGraph
