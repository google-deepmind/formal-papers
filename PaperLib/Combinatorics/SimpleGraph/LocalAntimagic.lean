module

public import PaperLib.Combinatorics.Caterpillar.Basic
public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling

/-!
# Antimagic and Local Antimagic Edge Labelings of Simple Graphs

Reusable Layer-3 theory of bijective `[1, m]` edge labelings, induced vertex weights, antimagic
and local antimagic labelings, the local antimagic chromatic number $\chi_{\mathrm{la}}(G)$,
degree-dependent weight bounds $L_m(d)$ and $U_m(d)$, the Arumugam--Premalatha--Bača--Semaničová-
Feňovčíková (2017) leaf lower bound and leaf conjecture, and the Bensmail--Senhaji--Lyngsie (2017)
existence theorem for local antimagic labelings of trees on at least $3$ vertices, built directly
on canonical Mathlib `SimpleGraph` and `SimpleGraph.EdgeLabeling` carriers.

## Main declarations

- **Bijective edge labelings & induced weights**: `SimpleGraph.IsBijectiveEdgeLabeling`,
  `SimpleGraph.inducedWeight`, `SimpleGraph.inducedWeight_eq_sum_incidenceFinset`,
  `SimpleGraph.inducedWeight_eq_sum_neighborFinset`, `SimpleGraph.inducedWeight_of_isLeaf`,
  `SimpleGraph.Iso.inducedWeight_pullback`, `SimpleGraph.sum_inducedWeight_nsmul`,
  `SimpleGraph.sum_inducedWeight`, `SimpleGraph.weightSet`,
  `SimpleGraph.weightSet_ncard_le_natCard`, `SimpleGraph.Iso.weightSet_pullback`.
- **Antimagic & local antimagic labelings**: `SimpleGraph.IsAntimagicLabeling`,
  `SimpleGraph.IsLocalAntimagicLabeling`, `SimpleGraph.IsLocalAntimagicLabeling.toColoring`,
  `SimpleGraph.IsAntimagic`, `SimpleGraph.IsLocalAntimagic`,
  `SimpleGraph.localAntimagicChromaticNumber`,
  `SimpleGraph.localAntimagicChromaticNumber_eq_top_iff`,
  `SimpleGraph.localAntimagicChromaticNumber_lt_top_iff`,
  `SimpleGraph.IsLocalAntimagic.exists_isLocalAntimagicLabeling_ncard_eq`,
  `SimpleGraph.IsLocalAntimagic.localAntimagicChromaticNumber_le_natCard`,
  `SimpleGraph.chromaticNumber_le_localAntimagicChromaticNumber`,
  `SimpleGraph.Iso.localAntimagicChromaticNumber_eq`,
  `SimpleGraph.localAntimagicChromaticNumber_pathGraph_two`.
- **Degree weight bounds**: `SimpleGraph.weightLowerBound`, `SimpleGraph.weightUpperBound`,
  `SimpleGraph.weightInterval`, `SimpleGraph.weightLowerBound_strictMono`,
  `SimpleGraph.weightLowerBound_le_weightUpperBound`,
  `SimpleGraph.weightLowerBound_le_inducedWeight`,
  `SimpleGraph.inducedWeight_le_weightUpperBound`,
  `SimpleGraph.inducedWeight_mem_weightInterval`.
- **Leaf lower bound & conjecture**: `SimpleGraph.IsTree.leafSet_ncard_add_one_le_weightSet_ncard`,
  `SimpleGraph.IsTree.leafSet_ncard_add_one_le_localAntimagicChromaticNumber`,
  `SimpleGraph.LocalAntimagicLeafConjecture`,
  `SimpleGraph.localAntimagicLeafConjecture_iff_finite`.
- **Bensmail--Senhaji--Lyngsie tree theorem**:
  `SimpleGraph.IsTree.exists_localAntimagic_on_finset`,
  `SimpleGraph.IsTree.isLocalAntimagic`,
  `SimpleGraph.IsTree.localAntimagicChromaticNumber_lt_top`,
  `SimpleGraph.IsTree.localAntimagicChromaticNumber_le_natCard`.
- **Concrete `[Nontrivial]` witnesses**: positive, negative, separation, and exact-value witnesses
  on `pathGraph 2`, `pathGraph 3`, `pathGraph 4`, and `starGraph`.

## References

* Ralph Keusch, *A solution to the 1-2-3 conjecture*, arXiv:2303.02611 (2023) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Bijective `[1, m]` Edge Labelings and Induced Vertex Weights -/

section BijectiveAndWeight

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- An edge labeling `f : G.EdgeLabeling ℕ` of a finite-edge graph `G` is **bijective** if it
bijects `G.edgeSet` onto `{1, 2, ..., |E(G)|}`. -/
@[nolint unusedArguments]
def IsBijectiveEdgeLabeling (G : SimpleGraph V) [Finite G.edgeSet] (f : G.EdgeLabeling ℕ) : Prop :=
  Set.BijOn f Set.univ (Set.Icc 1 G.edgeSet.ncard)

lemma isBijectiveEdgeLabeling_def (G : SimpleGraph V) [Finite G.edgeSet] (f : G.EdgeLabeling ℕ) :
    G.IsBijectiveEdgeLabeling f = Set.BijOn f Set.univ (Set.Icc 1 G.edgeSet.ncard) := rfl

@[simp, grind =]
lemma isBijectiveEdgeLabeling_iff [Finite G.edgeSet] {f : G.EdgeLabeling ℕ} :
    G.IsBijectiveEdgeLabeling f ↔ Set.BijOn f Set.univ (Set.Icc 1 G.edgeSet.ncard) := Iff.rfl

/-- Every edge label of a bijective edge labeling is at least `1`. -/
lemma IsBijectiveEdgeLabeling.one_le [Finite G.edgeSet] {f : G.EdgeLabeling ℕ}
    (hf : G.IsBijectiveEdgeLabeling f) (e : G.edgeSet) : 1 ≤ f e :=
  (hf.mapsTo (Set.mem_univ e)).1

/-- Every edge label of a bijective edge labeling is positive. -/
lemma IsBijectiveEdgeLabeling.pos [Finite G.edgeSet] {f : G.EdgeLabeling ℕ}
    (hf : G.IsBijectiveEdgeLabeling f) (e : G.edgeSet) : 0 < f e :=
  Nat.pos_of_ne_zero (by have := hf.one_le e; omega)

/-- Every edge label of a bijective edge labeling is at most `G.edgeSet.ncard`. -/
lemma IsBijectiveEdgeLabeling.le_ncard_edgeSet [Finite G.edgeSet] {f : G.EdgeLabeling ℕ}
    (hf : G.IsBijectiveEdgeLabeling f) (e : G.edgeSet) : f e ≤ G.edgeSet.ncard :=
  (hf.mapsTo (Set.mem_univ e)).2

/-- A bijective edge labeling is injective on `G.edgeSet`. -/
lemma IsBijectiveEdgeLabeling.injective [Finite G.edgeSet] {f : G.EdgeLabeling ℕ}
    (hf : G.IsBijectiveEdgeLabeling f) : Function.Injective f :=
  Set.injOn_univ.mp hf.injOn

/-- A bijective edge labeling maps `Set.univ` surjectively onto `Set.Icc 1 G.edgeSet.ncard`. -/
lemma IsBijectiveEdgeLabeling.surjOn [Finite G.edgeSet] {f : G.EdgeLabeling ℕ}
    (hf : G.IsBijectiveEdgeLabeling f) : Set.SurjOn f Set.univ (Set.Icc 1 G.edgeSet.ncard) :=
  hf.2.2

/-- Every integer `k` with `1 ≤ k ≤ G.edgeSet.ncard` occurs as the label of some edge. -/
lemma IsBijectiveEdgeLabeling.exists_edge_eq [Finite G.edgeSet] {f : G.EdgeLabeling ℕ}
    (hf : G.IsBijectiveEdgeLabeling f) {k : ℕ} (h1 : 1 ≤ k) (hm : k ≤ G.edgeSet.ncard) :
    ∃ e : G.edgeSet, f e = k := by
  obtain ⟨e, _, he⟩ := hf.surjOn ⟨h1, hm⟩
  exact ⟨e, he⟩

private lemma Iso.ncard_edgeSet_eq (φ : G ≃g H) : G.edgeSet.ncard = H.edgeSet.ncard := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_congr φ.mapEdgeSet

/-- Pulling back a `ℕ`-edge labeling along a graph isomorphism preserves bijectivity. -/
theorem Iso.isBijectiveEdgeLabeling_pullback_iff [Finite G.edgeSet] [Finite H.edgeSet]
    (φ : G ≃g H) (f : H.EdgeLabeling ℕ) :
    G.IsBijectiveEdgeLabeling (f.pullback φ.toHom) ↔ H.IsBijectiveEdgeLabeling f := by
  rw [isBijectiveEdgeLabeling_iff, isBijectiveEdgeLabeling_iff, φ.ncard_edgeSet_eq]
  have hbij : Set.BijOn φ.mapEdgeSet Set.univ Set.univ := φ.mapEdgeSet.bijective.bijOn_univ
  have hcomp : (f.pullback φ.toHom : G.edgeSet → ℕ) = f ∘ φ.mapEdgeSet := rfl
  rw [hcomp]
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp hbij⟩
  have h' := h.comp φ.mapEdgeSet.symm.bijective.bijOn_univ
  rwa [show (f ∘ φ.mapEdgeSet) ∘ φ.mapEdgeSet.symm = f from
    funext fun e ↦ congrArg f (φ.mapEdgeSet.apply_symm_apply e)] at h'

/-- Pullback of a bijective edge labeling along a graph isomorphism is bijective. -/
theorem Iso.isBijectiveEdgeLabeling_pullback [Finite G.edgeSet] [Finite H.edgeSet]
    (φ : G ≃g H) {f : H.EdgeLabeling ℕ} (hf : H.IsBijectiveEdgeLabeling f) :
    G.IsBijectiveEdgeLabeling (f.pullback φ.toHom) :=
  (φ.isBijectiveEdgeLabeling_pullback_iff f).mpr hf

/-- The **induced vertex weight** of a vertex `v` under an edge labeling `f : G.EdgeLabeling M`
into an additive commutative monoid `M`: the sum of `f e` over all edges `e` incident to `v`. -/
noncomputable def inducedWeight {M : Type*} [AddCommMonoid M] (G : SimpleGraph V)
    [Finite G.edgeSet] (f : G.EdgeLabeling M) (v : V) : M :=
  ∑ e ∈ (Set.toFinite {e : G.edgeSet | e.val ∈ G.incidenceSet v}).toFinset, f e

lemma inducedWeight_def {M : Type*} [AddCommMonoid M] (G : SimpleGraph V) [Finite G.edgeSet]
    (f : G.EdgeLabeling M) (v : V) :
    G.inducedWeight f v =
      ∑ e ∈ (Set.toFinite {e : G.edgeSet | e.val ∈ G.incidenceSet v}).toFinset, f e := rfl

@[simp]
lemma inducedWeight_zero {M : Type*} [AddCommMonoid M] (G : SimpleGraph V) [Finite G.edgeSet]
    (v : V) : G.inducedWeight (fun _ ↦ (0 : M)) v = 0 := by
  simp [inducedWeight]

lemma inducedWeight_add {M : Type*} [AddCommMonoid M] (G : SimpleGraph V) [Finite G.edgeSet]
    (f g : G.EdgeLabeling M) (v : V) :
    G.inducedWeight (fun e ↦ f e + g e) v = G.inducedWeight f v + G.inducedWeight g v :=
  Finset.sum_add_distrib

/-- An isolated vertex has induced weight `0`. -/
lemma inducedWeight_eq_zero_of_forall_not_adj {M : Type*} [AddCommMonoid M] [Finite G.edgeSet]
    (f : G.EdgeLabeling M) {v : V} (hv : ∀ w, ¬ G.Adj v w) : G.inducedWeight f v = 0 := by
  rw [inducedWeight_def]
  apply Finset.sum_eq_zero
  intro e he
  rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at he
  obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.mp he.2
  exact absurd (G.mem_edgeSet.mp (hw ▸ e.property)) (hv w)

/-- On a vertex with `[Fintype (G.incidenceSet v)]`, `G.inducedWeight f v` equals the sum over
`G.incidenceFinset v`. -/
theorem inducedWeight_eq_sum_incidenceFinset {M : Type*} [AddCommMonoid M] [Finite G.edgeSet]
    (f : G.EdgeLabeling M) (v : V) [Fintype (G.incidenceSet v)] :
    G.inducedWeight f v = ∑ e ∈ (G.incidenceFinset v).attach,
      f ⟨e.val, G.incidenceSet_subset v (G.mem_incidenceFinset.mp e.property)⟩ := by
  rw [inducedWeight_def]
  refine Finset.sum_bij (fun e he ↦ ⟨e.val, G.mem_incidenceFinset.mpr (by simpa using he)⟩)
    (fun _ _ ↦ Finset.mem_attach _ _)
    (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
    (fun e _ ↦ ⟨⟨e.val, G.incidenceSet_subset v (G.mem_incidenceFinset.mp e.property)⟩,
      by simp [G.mem_incidenceFinset.mp e.property], Subtype.ext rfl⟩)
    (fun _ _ ↦ rfl)

/-- On a vertex with `[Fintype (G.neighborSet v)]`, `G.inducedWeight f v` equals the sum of
`f ⟨s(v, w), _⟩` over `w ∈ G.neighborFinset v`. -/
theorem inducedWeight_eq_sum_neighborFinset {M : Type*} [AddCommMonoid M] [Finite G.edgeSet]
    (f : G.EdgeLabeling M) (v : V) [Fintype (G.neighborSet v)] :
    G.inducedWeight f v = ∑ w ∈ (G.neighborFinset v).attach,
      f ⟨s(v, w.val), G.mem_edgeSet.mpr ((mem_neighborFinset G v w.val).mp w.property)⟩ := by
  rw [inducedWeight_def]
  refine (Finset.sum_bij
    (fun w _ ↦ (⟨s(v, w.val), G.mem_edgeSet.mpr
        ((mem_neighborFinset G v w.val).mp w.property)⟩ : G.edgeSet))
    (fun w _ ↦ by
      simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, G.mem_incidenceSet]
      exact (mem_neighborFinset G v w.val).mp w.property)
    (fun w₁ _ w₂ _ h ↦ by
      have hs : s(v, w₁.val) = s(v, w₂.val) := congrArg Subtype.val h
      have hne : v ≠ w₂.val := G.ne_of_adj ((mem_neighborFinset G v w₂.val).mp w₂.property)
      rw [Sym2.eq_iff] at hs
      exact Subtype.ext (hs.resolve_right fun h' ↦ hne h'.1).2)
    (fun e he ↦ by
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at he
      obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.mp he.2
      have hvw : G.Adj v w := G.mem_edgeSet.mp (hw ▸ e.property)
      exact ⟨⟨w, (mem_neighborFinset G v w).mpr hvw⟩, Finset.mem_attach _ _, Subtype.ext hw.symm⟩)
    (fun _ _ ↦ rfl)).symm

/-- For a leaf `v` with unique neighbor `w`, the induced weight of `v` is the label of `s(v, w)`. -/
theorem inducedWeight_of_isLeaf {M : Type*} [AddCommMonoid M] [Finite G.edgeSet]
    (f : G.EdgeLabeling M) {v w : V} (hv : G.IsLeaf v) (hvw : G.Adj v w) :
    G.inducedWeight f v = f ⟨s(v, w), G.mem_edgeSet.mpr hvw⟩ := by
  rw [inducedWeight_def]
  have hsing : (Set.toFinite {e : G.edgeSet | e.val ∈ G.incidenceSet v}).toFinset =
      {(⟨s(v, w), G.mem_edgeSet.mpr hvw⟩ : G.edgeSet)} := by
    ext e
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_singleton]
    refine ⟨fun he ↦ ?_, fun h ↦ by rw [h]; exact ⟨G.mem_edgeSet.mpr hvw, Sym2.mem_mk_left v w⟩⟩
    obtain ⟨u, hu⟩ := Sym2.mem_iff_exists.mp he.2
    have huw : u = w := hv.eq_of_adj (G.mem_edgeSet.mp (hu ▸ e.property)) hvw
    exact Subtype.ext (hu.trans (by rw [huw]))
  rw [hsing, Finset.sum_singleton (f := (f : G.edgeSet → M))]

/-- Graph isomorphisms preserve induced vertex weights under edge-labeling pullback. -/
theorem Iso.inducedWeight_pullback {M : Type*} [AddCommMonoid M] [Finite G.edgeSet]
    [Finite H.edgeSet] (φ : G ≃g H) (f : H.EdgeLabeling M) (v : V) :
    G.inducedWeight (f.pullback φ.toHom) v = H.inducedWeight f (φ v) := by
  rw [inducedWeight_def, inducedWeight_def]
  refine Finset.sum_bij (fun e _ ↦ φ.mapEdgeSet e)
    (fun e he ↦ by
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at he ⊢
      exact ⟨(φ.mapEdgeSet e).property, Sym2.mem_map.mpr ⟨v, he.2, rfl⟩⟩)
    (fun _ _ _ _ h ↦ φ.mapEdgeSet.injective h)
    (fun e he ↦ by
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at he
      refine ⟨φ.mapEdgeSet.symm e, ?_, φ.mapEdgeSet.apply_symm_apply e⟩
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      exact ⟨(φ.mapEdgeSet.symm e).property, Sym2.mem_map.mpr ⟨φ v, he.2, φ.symm_apply_apply v⟩⟩)
    (fun _ _ ↦ rfl)

/-- Weighted handshaking lemma (general `AddCommMonoid`): the sum of induced vertex weights
equals `2 • ∑ e, f e`. -/
theorem sum_inducedWeight_nsmul {M : Type*} [AddCommMonoid M] [Fintype V] [Fintype G.edgeSet]
    (f : G.EdgeLabeling M) :
    ∑ v : V, G.inducedWeight f v = 2 • ∑ e : G.edgeSet, f e := by
  classical
  let f₀ : G.edgeSet → M := f
  change ∑ v : V, G.inducedWeight f v = 2 • ∑ e : G.edgeSet, f₀ e
  have hrew : ∀ v : V, G.inducedWeight f v =
      ∑ e : G.edgeSet, if v ∈ e.val then f₀ e else 0 := fun v ↦ by
    rw [inducedWeight_def]
    change ∑ e ∈ _, f₀ e = _
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    congr 1; ext e
    simp [G.edge_mem_incidenceSet_iff]
  simp_rw [hrew]
  rw [Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ a b =>
    have hab : a ≠ b := G.ne_of_adj (G.mem_edgeSet.mp he)
    have hfilt : (Finset.univ.filter fun v : V ↦ v ∈ s(a, b)) = {a, b} := by
      ext v; simp [Sym2.mem_iff]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, hfilt,
      Finset.sum_pair hab, two_nsmul]

/-- Weighted handshaking lemma (`ℕ`): the sum of induced vertex weights equals twice the sum of
all edge labels. -/
theorem sum_inducedWeight [Fintype V] [Fintype G.edgeSet] (f : G.EdgeLabeling ℕ) :
    ∑ v : V, G.inducedWeight f v = 2 * ∑ e : G.edgeSet, f e := by
  simpa [two_nsmul, two_mul] using sum_inducedWeight_nsmul (G := G) f

/-- The **weight set** (set of realized induced vertex weights / colors) of an edge labeling `f`. -/
noncomputable def weightSet {M : Type*} [AddCommMonoid M] (G : SimpleGraph V) [Finite G.edgeSet]
    (f : G.EdgeLabeling M) : Set M :=
  Set.range (G.inducedWeight f)

lemma weightSet_def {M : Type*} [AddCommMonoid M] (G : SimpleGraph V) [Finite G.edgeSet]
    (f : G.EdgeLabeling M) : G.weightSet f = Set.range (G.inducedWeight f) := rfl

@[simp, grind =]
lemma mem_weightSet_iff {M : Type*} [AddCommMonoid M] [Finite G.edgeSet]
    {f : G.EdgeLabeling M} {c : M} : c ∈ G.weightSet f ↔ ∃ v : V, G.inducedWeight f v = c := Iff.rfl

/-- On a finite vertex set, the number of distinct induced weights is at most `Nat.card V`. -/
theorem weightSet_ncard_le_natCard {M : Type*} [AddCommMonoid M] [Finite V] [Finite G.edgeSet]
    (f : G.EdgeLabeling M) : (G.weightSet f).ncard ≤ Nat.card V := by
  rw [weightSet_def, ← Set.image_univ]
  exact (Set.ncard_image_le (Set.toFinite _)).trans (by rw [Set.ncard_univ])

/-- Graph isomorphisms preserve the realized weight set under edge-labeling pullback. -/
theorem Iso.weightSet_pullback {M : Type*} [AddCommMonoid M] [Finite G.edgeSet] [Finite H.edgeSet]
    (φ : G ≃g H) (f : H.EdgeLabeling M) :
    G.weightSet (f.pullback φ.toHom) = H.weightSet f := by
  ext c
  simp only [mem_weightSet_iff]
  refine ⟨fun ⟨v, hv⟩ ↦ ⟨φ v, (φ.inducedWeight_pullback f v).symm.trans hv⟩,
    fun ⟨w, hw⟩ ↦ ⟨φ.symm w, by rw [φ.inducedWeight_pullback, φ.apply_symm_apply, hw]⟩⟩

end BijectiveAndWeight

/-! ### 2. Antimagic, Local Antimagic Labelings, and Local Antimagic Chromatic Number -/

section AntimagicAndLocalAntimagic

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- An edge labeling `f : G.EdgeLabeling ℕ` is **antimagic** if it is bijective onto
`{1, ..., |E(G)|}` and induces pairwise distinct vertex weights across all vertices of `G`. -/
def IsAntimagicLabeling (G : SimpleGraph V) [Finite G.edgeSet] (f : G.EdgeLabeling ℕ) : Prop :=
  G.IsBijectiveEdgeLabeling f ∧ Function.Injective (G.inducedWeight f)

lemma isAntimagicLabeling_def (G : SimpleGraph V) [Finite G.edgeSet] (f : G.EdgeLabeling ℕ) :
    G.IsAntimagicLabeling f =
      (G.IsBijectiveEdgeLabeling f ∧ Function.Injective (G.inducedWeight f)) := rfl

@[simp, grind =] lemma isAntimagicLabeling_iff [Finite G.edgeSet] {f : G.EdgeLabeling ℕ} :
    G.IsAntimagicLabeling f ↔
      G.IsBijectiveEdgeLabeling f ∧ Function.Injective (G.inducedWeight f) := Iff.rfl

/-- An edge labeling `f : G.EdgeLabeling ℕ` is **local antimagic** if it is bijective onto
`{1, ..., |E(G)|}` and induces distinct vertex weights on every pair of adjacent vertices. -/
def IsLocalAntimagicLabeling (G : SimpleGraph V) [Finite G.edgeSet] (f : G.EdgeLabeling ℕ) :
    Prop :=
  G.IsBijectiveEdgeLabeling f ∧ ∀ ⦃u v : V⦄, G.Adj u v → G.inducedWeight f u ≠ G.inducedWeight f v

lemma isLocalAntimagicLabeling_def (G : SimpleGraph V) [Finite G.edgeSet] (f : G.EdgeLabeling ℕ) :
    G.IsLocalAntimagicLabeling f = (G.IsBijectiveEdgeLabeling f ∧
      ∀ ⦃u v : V⦄, G.Adj u v → G.inducedWeight f u ≠ G.inducedWeight f v) := rfl

@[simp, grind =] lemma isLocalAntimagicLabeling_iff [Finite G.edgeSet] {f : G.EdgeLabeling ℕ} :
    G.IsLocalAntimagicLabeling f ↔ G.IsBijectiveEdgeLabeling f ∧
      ∀ ⦃u v : V⦄, G.Adj u v → G.inducedWeight f u ≠ G.inducedWeight f v := Iff.rfl

lemma IsAntimagicLabeling.isBijectiveEdgeLabeling [Finite G.edgeSet] {f : G.EdgeLabeling ℕ}
    (hf : G.IsAntimagicLabeling f) : G.IsBijectiveEdgeLabeling f := hf.1

lemma IsAntimagicLabeling.injective_inducedWeight [Finite G.edgeSet] {f : G.EdgeLabeling ℕ}
    (hf : G.IsAntimagicLabeling f) : Function.Injective (G.inducedWeight f) := hf.2

lemma IsLocalAntimagicLabeling.isBijectiveEdgeLabeling [Finite G.edgeSet] {f : G.EdgeLabeling ℕ}
    (hf : G.IsLocalAntimagicLabeling f) : G.IsBijectiveEdgeLabeling f := hf.1

lemma IsLocalAntimagicLabeling.inducedWeight_ne [Finite G.edgeSet] {f : G.EdgeLabeling ℕ}
    (hf : G.IsLocalAntimagicLabeling f) {u v : V} (h : G.Adj u v) :
    G.inducedWeight f u ≠ G.inducedWeight f v := hf.2 h

/-- Every antimagic labeling is a local antimagic labeling. -/
theorem IsAntimagicLabeling.isLocalAntimagicLabeling [Finite G.edgeSet] {f : G.EdgeLabeling ℕ}
    (hf : G.IsAntimagicLabeling f) : G.IsLocalAntimagicLabeling f :=
  ⟨hf.1, fun _ _ huv ↦ hf.2.ne (G.ne_of_adj huv)⟩

/-- The proper vertex `ℕ`-coloring induced by a local antimagic edge labeling. -/
noncomputable def IsLocalAntimagicLabeling.toColoring [Finite G.edgeSet] {f : G.EdgeLabeling ℕ}
    (hf : G.IsLocalAntimagicLabeling f) : G.Coloring ℕ :=
  Coloring.mk (G.inducedWeight f) fun h ↦ hf.2 h

@[simp] lemma IsLocalAntimagicLabeling.toColoring_apply [Finite G.edgeSet] {f : G.EdgeLabeling ℕ}
    (hf : G.IsLocalAntimagicLabeling f) (v : V) : hf.toColoring v = G.inducedWeight f v := rfl

/-- Graph isomorphisms preserve antimagic labelings under pullback. -/
theorem Iso.isAntimagicLabeling_pullback_iff [Finite G.edgeSet] [Finite H.edgeSet]
    (φ : G ≃g H) (f : H.EdgeLabeling ℕ) :
    G.IsAntimagicLabeling (f.pullback φ.toHom) ↔ H.IsAntimagicLabeling f := by
  refine and_congr (φ.isBijectiveEdgeLabeling_pullback_iff f)
    ⟨fun h x y hxy ↦ ?_, fun h _ _ hxy ↦ ?_⟩
  · refine φ.symm.injective (h ?_)
    rw [φ.inducedWeight_pullback, φ.inducedWeight_pullback, φ.apply_symm_apply,
      φ.apply_symm_apply, hxy]
  · rw [φ.inducedWeight_pullback, φ.inducedWeight_pullback] at hxy; exact φ.injective (h hxy)

/-- Graph isomorphisms preserve local antimagic labelings under pullback. -/
theorem Iso.isLocalAntimagicLabeling_pullback_iff [Finite G.edgeSet] [Finite H.edgeSet]
    (φ : G ≃g H) (f : H.EdgeLabeling ℕ) :
    G.IsLocalAntimagicLabeling (f.pullback φ.toHom) ↔ H.IsLocalAntimagicLabeling f := by
  refine and_congr (φ.isBijectiveEdgeLabeling_pullback_iff f)
    ⟨fun h u v huv ↦ ?_, fun h _ _ huv ↦ ?_⟩
  · have := h (φ.symm.map_adj_iff.mpr huv)
    rwa [φ.inducedWeight_pullback, φ.inducedWeight_pullback, φ.apply_symm_apply,
      φ.apply_symm_apply] at this
  · rw [φ.inducedWeight_pullback, φ.inducedWeight_pullback]; exact h (φ.map_adj_iff.mpr huv)

/-- A finite-edge graph `G` is **antimagic** if it admits an antimagic labeling. -/
def IsAntimagic (G : SimpleGraph V) [Finite G.edgeSet] : Prop :=
  ∃ f : G.EdgeLabeling ℕ, G.IsAntimagicLabeling f

lemma isAntimagic_def (G : SimpleGraph V) [Finite G.edgeSet] :
    G.IsAntimagic = ∃ f : G.EdgeLabeling ℕ, G.IsAntimagicLabeling f := rfl

@[simp, grind =] lemma isAntimagic_iff [Finite G.edgeSet] :
    G.IsAntimagic ↔ ∃ f : G.EdgeLabeling ℕ, G.IsAntimagicLabeling f := Iff.rfl

/-- A finite-edge graph `G` is **local antimagic** if it admits a local antimagic labeling. -/
def IsLocalAntimagic (G : SimpleGraph V) [Finite G.edgeSet] : Prop :=
  ∃ f : G.EdgeLabeling ℕ, G.IsLocalAntimagicLabeling f

lemma isLocalAntimagic_def (G : SimpleGraph V) [Finite G.edgeSet] :
    G.IsLocalAntimagic = ∃ f : G.EdgeLabeling ℕ, G.IsLocalAntimagicLabeling f := rfl

@[simp, grind =] lemma isLocalAntimagic_iff [Finite G.edgeSet] :
    G.IsLocalAntimagic ↔ ∃ f : G.EdgeLabeling ℕ, G.IsLocalAntimagicLabeling f := Iff.rfl

/-- Every antimagic graph is local antimagic. -/
theorem IsAntimagic.isLocalAntimagic [Finite G.edgeSet] (h : G.IsAntimagic) : G.IsLocalAntimagic :=
  let ⟨f, hf⟩ := h; ⟨f, hf.isLocalAntimagicLabeling⟩

/-- Graph isomorphisms preserve `IsAntimagic`. -/
theorem Iso.isAntimagic_iff [Finite G.edgeSet] [Finite H.edgeSet] (φ : G ≃g H) :
    G.IsAntimagic ↔ H.IsAntimagic :=
  ⟨fun ⟨f, hf⟩ ↦ ⟨f.pullback φ.symm.toHom, (φ.symm.isAntimagicLabeling_pullback_iff f).mpr hf⟩,
    fun ⟨f, hf⟩ ↦ ⟨f.pullback φ.toHom, (φ.isAntimagicLabeling_pullback_iff f).mpr hf⟩⟩

/-- Graph isomorphisms preserve `IsLocalAntimagic`. -/
theorem Iso.isLocalAntimagic_iff [Finite G.edgeSet] [Finite H.edgeSet] (φ : G ≃g H) :
    G.IsLocalAntimagic ↔ H.IsLocalAntimagic :=
  ⟨fun ⟨f, hf⟩ ↦
      ⟨f.pullback φ.symm.toHom, (φ.symm.isLocalAntimagicLabeling_pullback_iff f).mpr hf⟩,
    fun ⟨f, hf⟩ ↦ ⟨f.pullback φ.toHom, (φ.isLocalAntimagicLabeling_pullback_iff f).mpr hf⟩⟩

/-- The **local antimagic chromatic number** $\chi_{\mathrm{la}}(G) \in \mathbb{N} \cup \{\infty\}$
is the infimum of `(G.weightSet f).ncard` over all local antimagic labelings `f` of `G`
(equal to `⊤` iff `G` admits no local antimagic labeling). -/
noncomputable def localAntimagicChromaticNumber (G : SimpleGraph V) [Finite G.edgeSet] : ℕ∞ :=
  ⨅ f : {f : G.EdgeLabeling ℕ // G.IsLocalAntimagicLabeling f}, ((G.weightSet f.val).ncard : ℕ∞)

lemma localAntimagicChromaticNumber_def (G : SimpleGraph V) [Finite G.edgeSet] :
    G.localAntimagicChromaticNumber =
      ⨅ f : {f : G.EdgeLabeling ℕ // G.IsLocalAntimagicLabeling f},
        ((G.weightSet f.val).ncard : ℕ∞) := rfl

/-- Any local antimagic labeling `f` gives an upper bound on `G.localAntimagicChromaticNumber`. -/
theorem localAntimagicChromaticNumber_le_of_isLocalAntimagicLabeling [Finite G.edgeSet]
    {f : G.EdgeLabeling ℕ} (hf : G.IsLocalAntimagicLabeling f) :
    G.localAntimagicChromaticNumber ≤ ((G.weightSet f).ncard : ℕ∞) :=
  iInf_le (fun g : {g : G.EdgeLabeling ℕ // G.IsLocalAntimagicLabeling g} ↦
    ((G.weightSet g.val).ncard : ℕ∞)) ⟨f, hf⟩

/-- Lower-bound characterization of `G.localAntimagicChromaticNumber`. -/
theorem le_localAntimagicChromaticNumber_iff [Finite G.edgeSet] {k : ℕ∞} :
    k ≤ G.localAntimagicChromaticNumber ↔
      ∀ f : G.EdgeLabeling ℕ, G.IsLocalAntimagicLabeling f → k ≤ ((G.weightSet f).ncard : ℕ∞) := by
  rw [localAntimagicChromaticNumber_def, le_iInf_iff]
  exact ⟨fun h f hf ↦ h ⟨f, hf⟩, fun h ⟨f, hf⟩ ↦ h f hf⟩

/-- `G.localAntimagicChromaticNumber = ⊤` iff `G` admits no local antimagic labeling. -/
theorem localAntimagicChromaticNumber_eq_top_iff [Finite G.edgeSet] :
    G.localAntimagicChromaticNumber = ⊤ ↔ ¬ G.IsLocalAntimagic := by
  refine ⟨fun h ⟨f, hf⟩ ↦ ?_, fun h ↦ ?_⟩
  · have hle := localAntimagicChromaticNumber_le_of_isLocalAntimagicLabeling hf
    rw [h] at hle
    exact not_lt.mpr hle (ENat.natCast_lt_top _)
  · rw [eq_top_iff, le_localAntimagicChromaticNumber_iff]
    exact fun f hf ↦ absurd ⟨f, hf⟩ h

/-- `G.localAntimagicChromaticNumber < ⊤` iff `G` admits a local antimagic labeling. -/
theorem localAntimagicChromaticNumber_lt_top_iff [Finite G.edgeSet] :
    G.localAntimagicChromaticNumber < ⊤ ↔ G.IsLocalAntimagic := by
  rw [lt_top_iff_ne_top, ne_eq, localAntimagicChromaticNumber_eq_top_iff, not_not]

/-- Every local antimagic graph admits an optimal local antimagic labeling attaining
`G.localAntimagicChromaticNumber`. -/
theorem IsLocalAntimagic.exists_isLocalAntimagicLabeling_ncard_eq [Finite G.edgeSet]
    (h : G.IsLocalAntimagic) :
    ∃ f : G.EdgeLabeling ℕ, G.IsLocalAntimagicLabeling f ∧
      ((G.weightSet f).ncard : ℕ∞) = G.localAntimagicChromaticNumber := by
  let S : Set ℕ := {n | ∃ f : G.EdgeLabeling ℕ,
    G.IsLocalAntimagicLabeling f ∧ (G.weightSet f).ncard = n}
  have hne : S.Nonempty := let ⟨f, hf⟩ := h; ⟨(G.weightSet f).ncard, f, hf, rfl⟩
  obtain ⟨f, hf, hcard⟩ := Nat.sInf_mem hne
  refine ⟨f, hf, le_antisymm ?_ (localAntimagicChromaticNumber_le_of_isLocalAntimagicLabeling hf)⟩
  rw [hcard, le_localAntimagicChromaticNumber_iff]
  exact fun g hg ↦ Nat.cast_le.mpr (Nat.sInf_le ⟨g, hg, rfl⟩)

/-- For a finite local antimagic graph `G`, `G.localAntimagicChromaticNumber ≤ Nat.card V`. -/
theorem IsLocalAntimagic.localAntimagicChromaticNumber_le_natCard [Finite V] [Finite G.edgeSet]
    (h : G.IsLocalAntimagic) : G.localAntimagicChromaticNumber ≤ (Nat.card V : ℕ∞) := by
  obtain ⟨f, hf⟩ := h
  exact (localAntimagicChromaticNumber_le_of_isLocalAntimagicLabeling hf).trans
    (Nat.cast_le.mpr (weightSet_ncard_le_natCard f))

/-- On a finite graph, the ordinary chromatic number never exceeds the local antimagic chromatic
number: `χ(G) ≤ χ_{la}(G)`. -/
theorem chromaticNumber_le_localAntimagicChromaticNumber [Finite V] [Finite G.edgeSet] :
    G.chromaticNumber ≤ G.localAntimagicChromaticNumber := by
  rw [le_localAntimagicChromaticNumber_iff]
  intro f hf
  have : Finite (G.weightSet f : Set ℕ) := (Set.finite_range _).to_subtype
  let e : (G.weightSet f : Set ℕ) ≃ Fin (G.weightSet f).ncard :=
    Finite.equivFinOfCardEq (Nat.card_coe_set_eq _)
  have hcol : G.Colorable (G.weightSet f).ncard :=
    ⟨Coloring.mk (fun v ↦ e ⟨G.inducedWeight f v, ⟨v, rfl⟩⟩) fun huv ↦
      e.injective.ne (fun h ↦ hf.2 huv (congrArg Subtype.val h))⟩
  exact hcol.chromaticNumber_le

/-- Graph isomorphisms preserve `localAntimagicChromaticNumber`. -/
theorem Iso.localAntimagicChromaticNumber_eq [Finite G.edgeSet] [Finite H.edgeSet] (φ : G ≃g H) :
    G.localAntimagicChromaticNumber = H.localAntimagicChromaticNumber := by
  refine le_antisymm ?_ ?_
  · rw [le_localAntimagicChromaticNumber_iff]
    intro f hf
    rw [← φ.weightSet_pullback f]
    exact localAntimagicChromaticNumber_le_of_isLocalAntimagicLabeling
      ((φ.isLocalAntimagicLabeling_pullback_iff f).mpr hf)
  · rw [le_localAntimagicChromaticNumber_iff]
    intro f hf
    rw [← φ.symm.weightSet_pullback f]
    exact localAntimagicChromaticNumber_le_of_isLocalAntimagicLabeling
      ((φ.symm.isLocalAntimagicLabeling_pullback_iff f).mpr hf)

/-- The single-edge path `P_2` (`K_2`) admits no local antimagic labeling. -/
theorem not_isLocalAntimagic_pathGraph_two : ¬ (pathGraph 2).IsLocalAntimagic := by
  rintro ⟨f, _, hadj⟩
  have h01 : (pathGraph 2).Adj 0 1 := by decide
  have hl0 : (pathGraph 2).IsLeaf 0 :=
    ⟨1, h01, fun w hw ↦ Fin.ext (by have := pathGraph_adj.mp hw; have := w.isLt; omega)⟩
  have hl1 : (pathGraph 2).IsLeaf 1 :=
    ⟨0, h01.symm, fun w hw ↦ Fin.ext (by have := pathGraph_adj.mp hw; have := w.isLt; omega)⟩
  exact hadj h01 ((inducedWeight_of_isLeaf f hl0 h01).trans
    ((congrArg f (Subtype.ext Sym2.eq_swap)).trans (inducedWeight_of_isLeaf f hl1 h01.symm).symm))

/-- The local antimagic chromatic number of `P_2` is `⊤`. -/
theorem localAntimagicChromaticNumber_pathGraph_two :
    (pathGraph 2).localAntimagicChromaticNumber = ⊤ :=
  localAntimagicChromaticNumber_eq_top_iff.mpr not_isLocalAntimagic_pathGraph_two

end AntimagicAndLocalAntimagic

/-! ### 3. Degree Weight Bounds (`L_m(d)` and `U_m(d)`) -/

section DegreeWeightBounds

variable {V : Type*} {G : SimpleGraph V}

/-- The minimum possible sum of `d` distinct positive integers: `L(d) = d(d + 1)/2`. -/
def weightLowerBound (d : ℕ) : ℕ := d * (d + 1) / 2

lemma weightLowerBound_def (d : ℕ) : weightLowerBound d = d * (d + 1) / 2 := rfl

@[simp]
lemma weightLowerBound_zero : weightLowerBound 0 = 0 := rfl

lemma weightLowerBound_succ (d : ℕ) :
    weightLowerBound (d + 1) = weightLowerBound d + (d + 1) := by
  obtain ⟨k, hk⟩ := (Nat.even_mul_succ_self d).two_dvd
  have h1 : (d + 1) * (d + 2) = 2 * (k + (d + 1)) := by nlinarith
  rw [weightLowerBound_def, weightLowerBound_def, hk, h1]
  omega

/-- `weightLowerBound` is strictly increasing on `ℕ`. -/
theorem weightLowerBound_strictMono : StrictMono weightLowerBound :=
  strictMono_nat_of_lt_succ fun d ↦ by rw [weightLowerBound_succ]; omega

/-- `weightLowerBound` is monotone on `ℕ`. -/
theorem weightLowerBound_mono : Monotone weightLowerBound :=
  weightLowerBound_strictMono.monotone

/-- The maximum possible sum of `d` distinct integers in `{1, ..., m}` (for `d ≤ m`):
`U_m(d) = d(2m - d + 1)/2`. -/
def weightUpperBound (m d : ℕ) : ℕ := d * (2 * m - d + 1) / 2

lemma weightUpperBound_def (m d : ℕ) : weightUpperBound m d = d * (2 * m - d + 1) / 2 := rfl

@[simp]
lemma weightUpperBound_zero (m : ℕ) : weightUpperBound m 0 = 0 := by simp [weightUpperBound]

/-- For `d ≤ m`, `weightLowerBound d ≤ weightUpperBound m d`. -/
theorem weightLowerBound_le_weightUpperBound {m d : ℕ} (h : d ≤ m) :
    weightLowerBound d ≤ weightUpperBound m d :=
  Nat.div_le_div_right (Nat.mul_le_mul_left d (by omega))

/-- The closed interval `[L(d), U_m(d)]` of achievable vertex weights at degree `d` in an
`m`-edge graph. -/
def weightInterval (m d : ℕ) : Set ℕ := Set.Icc (weightLowerBound d) (weightUpperBound m d)

lemma weightInterval_def (m d : ℕ) :
    weightInterval m d = Set.Icc (weightLowerBound d) (weightUpperBound m d) := rfl

@[simp, grind =]
lemma mem_weightInterval_iff {m d x : ℕ} :
    x ∈ weightInterval m d ↔ weightLowerBound d ≤ x ∧ x ≤ weightUpperBound m d := Iff.rfl

private lemma sum_fin_val_add_one (d : ℕ) :
    ∑ i : Fin d, (i.val + 1) = weightLowerBound d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ih, weightLowerBound_succ]

private lemma sum_fin_add_const (d c : ℕ) :
    ∑ i : Fin d, (c + i.val) = d * c + d * (d - 1) / 2 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.add_sub_cancel, ih]
    obtain ⟨q, hq⟩ : 2 ∣ d * (d - 1) := by
      cases d with
      | zero => simp
      | succ k => simpa [Nat.mul_comm] using (Nat.even_mul_succ_self k).two_dvd
    have hnext : (d + 1) * d = 2 * (q + d) := by
      cases d with
      | zero => simp at hq; omega
      | succ k => have : (k + 1) * k = 2 * q := by simpa using hq
                  nlinarith
    rw [hq, hnext]
    nlinarith [Nat.mul_div_cancel_left q (by decide : 0 < 2),
      Nat.mul_div_cancel_left (q + d) (by decide : 0 < 2)]

private lemma orderEmb_add_le {n : ℕ} (e : Fin n ↪o ℕ) :
    ∀ {i j : Fin n}, i.val ≤ j.val → e i + (j.val - i.val) ≤ e j := by
  intro i j hij
  obtain ⟨k, hk⟩ : ∃ k, j.val = i.val + k := ⟨j.val - i.val, by omega⟩
  rw [show j.val - i.val = k by omega]
  induction k generalizing j with
  | zero =>
    have : i = j := Fin.ext (by omega)
    subst this; omega
  | succ k ih =>
    let j' : Fin n := ⟨i.val + k, by omega⟩
    have hstep : e j' < e j := e.strictMono (Fin.lt_def.mpr (by simp [j']; omega))
    have hprev : e i + k ≤ e j' := ih (by simp [j']) (by simp [j'])
    omega

private lemma sum_finset_eq_sum_orderEmbOfFin (s : Finset ℕ) :
    ∑ x ∈ s, x = ∑ i : Fin s.card, s.orderEmbOfFin rfl i := by
  refine (Finset.sum_bij (fun i _ ↦ s.orderEmbOfFin rfl i)
    (fun i _ ↦ Finset.orderEmbOfFin_mem s rfl i)
    (fun _ _ _ _ h ↦ (s.orderEmbOfFin rfl).injective h)
    (fun x hx ↦ ?_) (fun _ _ ↦ rfl)).symm
  have hx' : x ∈ Set.range (s.orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]; exact hx
  obtain ⟨i, rfl⟩ := hx'
  exact ⟨i, Finset.mem_univ i, rfl⟩

private lemma weightLowerBound_le_sum_finset {s : Finset ℕ} (hpos : ∀ x ∈ s, 1 ≤ x) :
    weightLowerBound s.card ≤ ∑ x ∈ s, x := by
  rcases Nat.eq_zero_or_pos s.card with h0 | hcard_pos
  · simp [Finset.card_eq_zero.mp h0]
  · rw [sum_finset_eq_sum_orderEmbOfFin s, ← sum_fin_val_add_one s.card]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    let z : Fin s.card := ⟨0, hcard_pos⟩
    have hz : 1 ≤ s.orderEmbOfFin rfl z := hpos _ (Finset.orderEmbOfFin_mem s rfl z)
    have hstep := orderEmb_add_le (s.orderEmbOfFin rfl) (i := z) (j := i) (by simp [z])
    have h1 : s.orderEmbOfFin rfl z + i.val ≤ s.orderEmbOfFin rfl i :=
      (show i.val - z.val = i.val from Nat.sub_zero _) ▸ hstep
    omega

private lemma sum_finset_le_weightUpperBound {s : Finset ℕ} {m : ℕ}
    (hle : ∀ x ∈ s, x ≤ m) (hcard : s.card ≤ m) :
    ∑ x ∈ s, x ≤ weightUpperBound m s.card := by
  rcases Nat.eq_zero_or_pos s.card with h0 | hpos
  · simp [Finset.card_eq_zero.mp h0]
  · let e : Fin s.card ↪o ℕ := s.orderEmbOfFin rfl
    let last : Fin s.card := ⟨s.card - 1, by omega⟩
    have hlast : e last ≤ m := hle (e last) (Finset.orderEmbOfFin_mem s rfl last)
    have hpt : ∀ i : Fin s.card, e i ≤ (m - s.card + 1) + i.val := fun i ↦ by
      have hstep := orderEmb_add_le e (i := i) (j := last) (by simp [last]; omega)
      have h1 : e i + (s.card - 1 - i.val) ≤ e last :=
        (show last.val = s.card - 1 from rfl) ▸ hstep
      have := i.isLt
      omega
    calc ∑ x ∈ s, x = ∑ i : Fin s.card, e i := sum_finset_eq_sum_orderEmbOfFin s
      _ ≤ ∑ i : Fin s.card, ((m - s.card + 1) + i.val) := Finset.sum_le_sum fun i _ ↦ hpt i
      _ = s.card * (m - s.card + 1) + s.card * (s.card - 1) / 2 := sum_fin_add_const _ _
      _ = weightUpperBound m s.card := by
        rw [weightUpperBound_def]
        obtain ⟨q, hq⟩ : 2 ∣ s.card * (s.card - 1) := by
          cases s.card with
          | zero => simp
          | succ k => simpa [Nat.mul_comm] using (Nat.even_mul_succ_self k).two_dvd
        have heq : s.card * (2 * m - s.card + 1) = 2 * (s.card * (m - s.card + 1) + q) := by
          have h1 : 2 * m - s.card + 1 = 2 * (m - s.card + 1) + (s.card - 1) := by omega
          rw [h1, Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm s.card 2, Nat.mul_assoc, hq]; ring
        rw [hq, heq]; omega

private lemma incidenceLabelFinset_spec [Finite G.edgeSet] {f : G.EdgeLabeling ℕ}
    (hf : G.IsBijectiveEdgeLabeling f) (v : V) [Fintype (G.neighborSet v)] :
    ∃ s : Finset ℕ, s.card = G.degree v ∧ ∑ x ∈ s, x = G.inducedWeight f v ∧
      (∀ x ∈ s, 1 ≤ x ∧ x ≤ G.edgeSet.ncard) := by
  classical
  let I : Finset G.edgeSet := (Set.toFinite {e : G.edgeSet | e.val ∈ G.incidenceSet v}).toFinset
  refine ⟨I.image f, ?_, ?_, fun x hx ↦ ?_⟩
  · rw [Finset.card_image_of_injective I hf.injective, ← card_incidenceFinset_eq_degree]
    refine Finset.card_bij (fun e _ ↦ e.val)
      (fun e he ↦ G.mem_incidenceFinset.mpr (by simpa [I] using he))
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun e he ↦ ⟨⟨e, G.incidenceSet_subset v (G.mem_incidenceFinset.mp he)⟩,
        by simp [I, G.mem_incidenceFinset.mp he], rfl⟩)
  · rw [Finset.sum_image (fun _ _ _ _ h ↦ hf.injective h), inducedWeight_def]
  · obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨hf.one_le e, hf.le_ncard_edgeSet e⟩

/-- Lower degree weight bound: under any bijective edge labeling `f` of `G`, every vertex `v`
satisfies `L(deg_G(v)) ≤ w_f(v)`. -/
theorem weightLowerBound_le_inducedWeight [Finite G.edgeSet] {f : G.EdgeLabeling ℕ}
    (hf : G.IsBijectiveEdgeLabeling f) (v : V) [Fintype (G.neighborSet v)] :
    weightLowerBound (G.degree v) ≤ G.inducedWeight f v := by
  obtain ⟨s, hcard, hsum, hbds⟩ := incidenceLabelFinset_spec hf v
  rw [← hcard, ← hsum]
  exact weightLowerBound_le_sum_finset fun x hx ↦ (hbds x hx).1

/-- Upper degree weight bound: under any bijective edge labeling `f` of `G`, every vertex `v`
satisfies `w_f(v) ≤ U_{|E(G)|}(deg_G(v))`. -/
theorem inducedWeight_le_weightUpperBound [Finite G.edgeSet] {f : G.EdgeLabeling ℕ}
    (hf : G.IsBijectiveEdgeLabeling f) (v : V) [Fintype (G.neighborSet v)] :
    G.inducedWeight f v ≤ weightUpperBound G.edgeSet.ncard (G.degree v) := by
  obtain ⟨s, hcard, hsum, hbds⟩ := incidenceLabelFinset_spec hf v
  have hdeg_le : s.card ≤ G.edgeSet.ncard := by
    rw [hcard, ← card_incidenceFinset_eq_degree, ← Set.ncard_coe_finset, coe_incidenceFinset]
    exact Set.ncard_le_ncard (G.incidenceSet_subset v) (Set.toFinite _)
  rw [← hcard, ← hsum]
  exact sum_finset_le_weightUpperBound (fun x hx ↦ (hbds x hx).2) hdeg_le

/-- Under any bijective edge labeling `f`, every vertex `v` has induced weight in
`weightInterval G.edgeSet.ncard (G.degree v)`. -/
theorem inducedWeight_mem_weightInterval [Finite G.edgeSet] {f : G.EdgeLabeling ℕ}
    (hf : G.IsBijectiveEdgeLabeling f) (v : V) [Fintype (G.neighborSet v)] :
    G.inducedWeight f v ∈ weightInterval G.edgeSet.ncard (G.degree v) :=
  ⟨weightLowerBound_le_inducedWeight hf v, inducedWeight_le_weightUpperBound hf v⟩

end DegreeWeightBounds

/-! ### 4. Arumugam et al. (2017) Leaf Lower Bound and Leaf Conjecture -/

section LeafLowerBound

variable {V : Type*} {T : SimpleGraph V}

/-- **Arumugam--Premalatha--Bača--Semaničová-Feňovčíková (2017) leaf lower bound (per labeling)**:
for any finite tree `T` on at least `3` vertices and any bijective edge labeling `f`, the number
of distinct induced vertex weights is at least `T.leafSet.ncard + 1`. -/
theorem IsTree.leafSet_ncard_add_one_le_weightSet_ncard [Finite V] (hT : T.IsTree)
    (hcard : 3 ≤ Nat.card V) {f : T.EdgeLabeling ℕ} (hf : T.IsBijectiveEdgeLabeling f) :
    T.leafSet.ncard + 1 ≤ (T.weightSet f).ncard := by
  classical
  have hm_eq : T.edgeSet.ncard + 1 = Nat.card V := hT.ncard_edgeSet_add_one
  obtain ⟨e_max, he_max⟩ := hf.exists_edge_eq (by omega) le_rfl
  have hinj_leaf : Set.InjOn (T.inducedWeight f) T.leafSet := by
    intro u hu v hv heq
    have hu' : T.IsLeaf u := hu
    have hv' : T.IsLeaf v := hv
    obtain ⟨wu, hwu, _⟩ := hu
    obtain ⟨wv, hwv, _⟩ := hv
    rw [inducedWeight_of_isLeaf f hu' hwu, inducedWeight_of_isLeaf f hv' hwv] at heq
    have hsym : s(u, wu) = s(v, wv) := congrArg Subtype.val (hf.injective heq)
    rcases Sym2.eq_iff.mp hsym with ⟨rfl, _⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact absurd hwu (hT.connected.not_adj_of_isLeaf_of_isLeaf hcard hu' hv')
  obtain ⟨a, b, hab, hmax_ab⟩ :
      ∃ (a b : V) (hab : T.Adj a b), f ⟨s(a, b), T.mem_edgeSet.mpr hab⟩ = T.edgeSet.ncard := by
    rcases e_max with ⟨e, he⟩
    induction e using Sym2.ind with | _ x y => exact ⟨x, y, T.mem_edgeSet.mp he, he_max⟩
  have hnt : Nontrivial V := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨x, y, hxy, hx_nl, hmax_xy⟩ : ∃ (x y : V) (hxy : T.Adj x y), T.IsNonLeaf x ∧
      f ⟨s(x, y), T.mem_edgeSet.mpr hxy⟩ = T.edgeSet.ncard := by
    by_cases ha : T.IsLeaf a
    · exact ⟨b, a, hab.symm, hT.connected.isNonLeaf_of_adj_isLeaf hcard hab.symm ha, by
        simpa [Sym2.eq_swap] using hmax_ab⟩
    · exact ⟨a, b, hab, (isNonLeaf_iff_not_isLeaf hT.connected).mpr ha, hmax_ab⟩
  obtain ⟨u₁, hu₁, u₂, hu₂, h12⟩ := hx_nl
  obtain ⟨z, hxz, hzy⟩ : ∃ z : V, T.Adj x z ∧ z ≠ y :=
    if h1 : u₁ = y then ⟨u₂, hu₂, h1 ▸ h12.symm⟩ else ⟨u₁, hu₁, h1⟩
  let e1 : T.edgeSet := ⟨s(x, y), T.mem_edgeSet.mpr hxy⟩
  let e2 : T.edgeSet := ⟨s(x, z), T.mem_edgeSet.mpr hxz⟩
  have he12 : e1 ≠ e2 := fun h ↦ by
    have hs : s(x, y) = s(x, z) := congrArg Subtype.val h
    exact hzy (Sym2.eq_iff.mp hs |>.resolve_right fun h' ↦ T.ne_of_adj hxz h'.1).2.symm
  have hpair_sub : ({e1, e2} : Finset T.edgeSet) ⊆
      (Set.toFinite {e : T.edgeSet | e.val ∈ T.incidenceSet x}).toFinset := by
    intro e he
    rcases Finset.mem_insert.mp he with rfl | h2
    · simp [e1, T.mem_incidenceSet, hxy]
    · rw [Finset.mem_singleton.mp h2]; simp [e2, T.mem_incidenceSet, hxz]
  have hwx_gt : T.edgeSet.ncard < T.inducedWeight f x := by
    have hsum_le : f e1 + f e2 ≤ T.inducedWeight f x := by
      rw [inducedWeight_def, ← Finset.sum_pair (f := (f : T.edgeSet → ℕ)) he12]
      exact Finset.sum_le_sum_of_subset hpair_sub
    have hpos2 : 1 ≤ f e2 := hf.one_le e2
    have hf1 : f e1 = T.edgeSet.ncard := hmax_xy
    omega
  have hnot_mem : T.inducedWeight f x ∉ T.inducedWeight f '' T.leafSet := by
    rintro ⟨ℓ, hℓ, hℓeq⟩
    have hℓ' : T.IsLeaf ℓ := hℓ
    obtain ⟨w, hℓw, _⟩ := hℓ
    have hle : T.inducedWeight f ℓ ≤ T.edgeSet.ncard := by
      rw [inducedWeight_of_isLeaf f hℓ' hℓw]
      exact hf.le_ncard_edgeSet ⟨s(ℓ, w), T.mem_edgeSet.mpr hℓw⟩
    omega
  have hsub : insert (T.inducedWeight f x) (T.inducedWeight f '' T.leafSet) ⊆ T.weightSet f := by
    rintro c (rfl | ⟨ℓ, _, rfl⟩)
    · exact ⟨x, rfl⟩
    · exact ⟨ℓ, rfl⟩
  have hfin_w : (T.weightSet f).Finite := Set.finite_range _
  calc T.leafSet.ncard + 1
      = (T.inducedWeight f '' T.leafSet).ncard + 1 := by rw [hinj_leaf.ncard_image]
    _ = (insert (T.inducedWeight f x) (T.inducedWeight f '' T.leafSet)).ncard := by
        rw [Set.ncard_insert_of_notMem hnot_mem (Set.toFinite _)]
    _ ≤ (T.weightSet f).ncard := Set.ncard_le_ncard hsub hfin_w

/-- **Arumugam et al. (2017) tree leaf lower bound**: for every finite tree `T` on at least `3`
vertices, `ℓ(T) + 1 ≤ χ_{la}(T)`. -/
theorem IsTree.leafSet_ncard_add_one_le_localAntimagicChromaticNumber [Finite V] (hT : T.IsTree)
    (hcard : 3 ≤ Nat.card V) :
    ((T.leafSet.ncard + 1 : ℕ) : ℕ∞) ≤ T.localAntimagicChromaticNumber := by
  rw [le_localAntimagicChromaticNumber_iff]
  exact fun _ hf ↦ Nat.cast_le.mpr (hT.leafSet_ncard_add_one_le_weightSet_ncard hcard hf.1)

/-- The **Arumugam--Premalatha--Bača--Semaničová-Feňovčíková (2017) local antimagic leaf
conjecture**: every finite tree `T` on at least `3` vertices satisfies `χ_{la}(T) ≤ ℓ(T) + 2`. -/
def LocalAntimagicLeafConjecture : Prop :=
  ∀ ⦃V : Type⦄ [Fintype V] (T : SimpleGraph V),
    T.IsTree → 3 ≤ Fintype.card V →
      T.localAntimagicChromaticNumber ≤ ((T.leafSet.ncard + 2 : ℕ) : ℕ∞)

lemma localAntimagicLeafConjecture_def :
    LocalAntimagicLeafConjecture =
      (∀ ⦃V : Type⦄ [Fintype V] (T : SimpleGraph V),
        T.IsTree → 3 ≤ Fintype.card V →
          T.localAntimagicChromaticNumber ≤ ((T.leafSet.ncard + 2 : ℕ) : ℕ∞)) := rfl

/-- Universe-polymorphic characterization of `LocalAntimagicLeafConjecture` over arbitrary
`[Finite V]` vertex types in any universe `u`. -/
theorem localAntimagicLeafConjecture_iff_finite.{u} :
    LocalAntimagicLeafConjecture ↔
      ∀ ⦃V : Type u⦄ [Finite V] (T : SimpleGraph V),
        T.IsTree → 3 ≤ Nat.card V →
          T.localAntimagicChromaticNumber ≤ ((T.leafSet.ncard + 2 : ℕ) : ℕ∞) := by
  refine ⟨fun h V _ T hT hcard ↦ ?_, fun h V _ T hT hcard ↦ ?_⟩
  · let e : V ≃ Fin (Nat.card V) := Finite.equivFin V
    let φ : T ≃g T.comap e.symm := { toEquiv := e, map_rel_iff' := by simp }
    have hT' : (T.comap e.symm).IsTree :=
      ⟨φ.connected_iff.mp hT.connected, φ.isAcyclic_iff.mp hT.isAcyclic⟩
    have hleaf : T.leafSet.ncard = (T.comap e.symm).leafSet.ncard := by
      rw [← φ.image_leafSet, Set.ncard_image_of_injective _ φ.injective]
    rw [φ.localAntimagicChromaticNumber_eq, hleaf]; exact h _ hT' (by simpa using hcard)
  · let e : V ≃ ULift.{u} V := Equiv.ulift.symm
    let φ : T ≃g T.comap e.symm := { toEquiv := e, map_rel_iff' := by simp }
    have hT' : (T.comap e.symm).IsTree :=
      ⟨φ.connected_iff.mp hT.connected, φ.isAcyclic_iff.mp hT.isAcyclic⟩
    have hleaf : T.leafSet.ncard = (T.comap e.symm).leafSet.ncard := by
      rw [← φ.image_leafSet, Set.ncard_image_of_injective _ φ.injective]
    rw [φ.localAntimagicChromaticNumber_eq, hleaf]
    exact h _ hT' (by rw [Nat.card_congr e.symm, Nat.card_eq_fintype_card]; exact hcard)

end LeafLowerBound

/-! ### 5. Bensmail--Senhaji--Lyngsie (2017) Tree Theorem (under standard Lean axioms) -/

section BensmailSenhajiLyngsie

private lemma exists_subset_smallest_or_largest (S : Finset ℕ) {k d' : ℕ} (hk : k ≤ S.card) :
    ∃ A : Finset ℕ, A ⊆ S ∧ A.card = k ∧
      ((k ≤ d' ∧ ∀ a ∈ A, ∀ b ∈ S \ A, a < b) ∨ (d' < k ∧ ∀ b ∈ S \ A, ∀ a ∈ A, b < a)) := by
  classical
  let e : Fin S.card ↪o ℕ := S.orderEmbOfFin rfl
  have hmem_e : ∀ x ∈ S, ∃ i : Fin S.card, e i = x := fun x hx ↦ by
    have : x ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hx
    exact this
  by_cases hkd : k ≤ d'
  · let I : Finset (Fin S.card) := Finset.univ.filter fun i : Fin S.card ↦ i.val < k
    refine ⟨I.image e, fun x hx ↦ ?_, ?_, Or.inl ⟨hkd, fun a ha b hb ↦ ?_⟩⟩
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact Finset.orderEmbOfFin_mem S rfl i
    · rw [Finset.card_image_of_injective _ e.injective, ← Fintype.card_fin k]
      exact Finset.card_bij (fun i hi ↦ (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin k))
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun j _ ↦ ⟨⟨j.val, by omega⟩, by simp [I], Fin.ext rfl⟩)
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨hbS, hbA⟩ := Finset.mem_sdiff.mp hb; obtain ⟨j, rfl⟩ := hmem_e b hbS
      have hi' : i.val < k := (Finset.mem_filter.mp hi).2
      have hj' : ¬ j.val < k := fun hj ↦ hbA (Finset.mem_image.mpr ⟨j, by simp [I, hj], rfl⟩)
      exact e.strictMono (Fin.lt_def.mpr (by omega))
  · let I : Finset (Fin S.card) := Finset.univ.filter fun i : Fin S.card ↦ S.card - k ≤ i.val
    refine ⟨I.image e, fun x hx ↦ ?_, ?_, Or.inr ⟨by omega, fun b hb a ha ↦ ?_⟩⟩
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact Finset.orderEmbOfFin_mem S rfl i
    · rw [Finset.card_image_of_injective _ e.injective, ← Fintype.card_fin k]
      exact Finset.card_bij
        (fun i hi ↦ (⟨i.val - (S.card - k), by
          have := (Finset.mem_filter.mp hi).2; have := i.isLt; omega⟩ : Fin k))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun i₁ hi₁ i₂ hi₂ h ↦ Fin.ext (by
          have := (Finset.mem_filter.mp hi₁).2; have := (Finset.mem_filter.mp hi₂).2
          have := Fin.mk.inj h; omega))
        (fun j _ ↦ ⟨⟨S.card - k + j.val, by have := j.isLt; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, Fin.ext (by dsimp; omega)⟩)
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨hbS, hbA⟩ := Finset.mem_sdiff.mp hb; obtain ⟨j, rfl⟩ := hmem_e b hbS
      have hi' : S.card - k ≤ i.val := (Finset.mem_filter.mp hi).2
      have hj' : ¬ S.card - k ≤ j.val := fun hj ↦
        hbA (Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, rfl⟩)
      exact e.strictMono (Fin.lt_def.mpr (by omega))

private lemma sum_lt_sum_of_forall_lt_card_le {A B : Finset ℕ} (hAne : A.Nonempty)
    (hcard : A.card ≤ B.card) (hlt : ∀ a ∈ A, ∀ b ∈ B, a < b) :
    ∑ a ∈ A, a < ∑ b ∈ B, b := by
  let m₀ : ℕ := A.max' hAne
  have hA_le : ∑ a ∈ A, a ≤ A.card * m₀ :=
    (Finset.sum_le_sum (f := id) (g := fun _ ↦ m₀) fun a ha ↦ Finset.le_max' A a ha).trans_eq
      (by simp)
  have hB_ge : B.card * (m₀ + 1) ≤ ∑ b ∈ B, b :=
    (show B.card * (m₀ + 1) = ∑ _b ∈ B, (m₀ + 1) by simp).trans_le
      (Finset.sum_le_sum (f := fun _ ↦ m₀ + 1) (g := id) fun b hb ↦
        Nat.succ_le_of_lt (hlt m₀ (Finset.max'_mem A hAne) b hb))
  have hpos : 0 < A.card := Finset.card_pos.mpr hAne
  have hmul : A.card * (m₀ + 1) ≤ B.card * (m₀ + 1) := Nat.mul_le_mul_right (m₀ + 1) hcard
  have hstrict : A.card * m₀ < A.card * (m₀ + 1) := by nlinarith
  omega

/-- **Bensmail--Senhaji--Lyngsie (2017) inductive tree theorem**: for every finite tree `T` on at
least `3` vertices and every finite set `S` of positive integers with `S.card = T.edgeSet.ncard`,
there exists an edge labeling `f : T.EdgeLabeling ℕ` bijecting `T.edgeSet` onto `S` such that
adjacent vertices have distinct induced weights. -/
theorem IsTree.exists_localAntimagic_on_finset {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) (hcard : 3 ≤ Nat.card V) (S : Finset ℕ) (hpos : ∀ x ∈ S, 1 ≤ x)
    (hS : S.card = T.edgeSet.ncard) :
    ∃ f : T.EdgeLabeling ℕ, Set.BijOn f Set.univ (S : Set ℕ) ∧
      ∀ ⦃x y : V⦄, T.Adj x y → T.inducedWeight f x ≠ T.inducedWeight f y := by
  classical
  suffices hmain : ∀ n : ℕ, ∀ {W : Type _} [Finite W] {G : SimpleGraph W},
      G.IsTree → 3 ≤ Nat.card W → {w : W | G.IsNonLeaf w}.ncard = n →
      ∀ (S : Finset ℕ), (∀ x ∈ S, 1 ≤ x) → S.card = G.edgeSet.ncard →
      ∃ f : G.EdgeLabeling ℕ, Set.BijOn f Set.univ (S : Set ℕ) ∧
        ∀ ⦃x y : W⦄, G.Adj x y → G.inducedWeight f x ≠ G.inducedWeight f y from
    hmain {w : V | T.IsNonLeaf w}.ncard hT hcard rfl S hpos hS
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro W _ G hG hcardW hnl_eq S hposS hSG
    have hntW : Nontrivial W := Finite.one_lt_card_iff_nontrivial.mp (by omega)
    rcases (by omega : n = 0 ∨ n = 1 ∨ 2 ≤ n) with rfl | rfl | hn2
    · obtain ⟨v, hv⟩ := hG.connected.exists_isNonLeaf hcardW
      exact absurd hnl_eq ((Set.ncard_pos (Set.toFinite _)).mpr ⟨v, hv⟩).ne'
    · obtain ⟨c, hc_nl, hstar, _, _⟩ := hG.eq_starGraph_of_ncard_isNonLeaf_eq_one hnl_eq
      have : Fintype G.edgeSet := Fintype.ofFinite _
      have hcard_eq : Fintype.card G.edgeSet = Fintype.card (S : Set ℕ) := by
        rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
          Nat.card_coe_set_eq, Nat.card_coe_set_eq, Set.ncard_coe_finset, hSG]
      let e_bij : G.edgeSet ≃ (S : Set ℕ) := Fintype.equivOfCardEq hcard_eq
      let f : G.EdgeLabeling ℕ := fun e ↦ (e_bij e).val
      have hbij : Set.BijOn f Set.univ (S : Set ℕ) :=
        ⟨fun e _ ↦ (e_bij e).property, fun _ _ _ _ h ↦ e_bij.injective (Subtype.ext h),
          fun x hx ↦ ⟨e_bij.symm ⟨x, hx⟩, Set.mem_univ _,
            congrArg Subtype.val (e_bij.apply_symm_apply ⟨x, hx⟩)⟩⟩
      refine ⟨f, hbij, fun x y hxy ↦ ?_⟩
      have hc_gt : ∀ w : W, G.Adj c w → G.inducedWeight f w < G.inducedWeight f c := fun w hcw ↦ by
        have hwc : w ≠ c := (G.ne_of_adj hcw).symm
        have hwl : G.IsLeaf w := hstar ▸ ⟨c, starGraph_center_adj' hwc.symm,
          fun u hu ↦ (starGraph_adj.mp hu).2.resolve_left hwc⟩
        obtain ⟨a, ha, b, hb, hab⟩ := hc_nl
        obtain ⟨z, hcz, hzw⟩ : ∃ z : W, G.Adj c z ∧ z ≠ w :=
          if haw : a = w then ⟨b, hb, haw ▸ hab.symm⟩ else ⟨a, ha, haw⟩
        let e1 : G.edgeSet := ⟨s(c, w), G.mem_edgeSet.mpr hcw⟩
        let e2 : G.edgeSet := ⟨s(c, z), G.mem_edgeSet.mpr hcz⟩
        have he12 : e1 ≠ e2 := fun h ↦
          hzw (Sym2.eq_iff.mp (congrArg Subtype.val h : s(c, w) = s(c, z)) |>.resolve_right
            fun h' ↦ G.ne_of_adj hcz h'.1).2.symm
        have hsum_le : f e1 + f e2 ≤ G.inducedWeight f c := by
          rw [inducedWeight_def, ← Finset.sum_pair (f := (f : G.edgeSet → ℕ)) he12]
          refine Finset.sum_le_sum_of_subset fun e he ↦ ?_
          rcases Finset.mem_insert.mp he with rfl | h2
          · simp [e1, G.mem_incidenceSet, hcw]
          · rw [Finset.mem_singleton.mp h2]; simp [e2, G.mem_incidenceSet, hcz]
        have hpos2 : 1 ≤ f e2 := hposS (f e2) (e_bij e2).property
        have hww : G.inducedWeight f w = f e1 :=
          (inducedWeight_of_isLeaf f hwl hcw.symm).trans (congrArg f (Subtype.ext Sym2.eq_swap))
        omega
      rcases (starGraph_adj.mp (hstar ▸ hxy)).2 with rfl | rfl
      · exact (hc_gt y hxy).ne'
      · exact (hc_gt x hxy.symm).ne
    · obtain ⟨u, v, huv, hu_nl, hv_nl, huniq_nl⟩ := hG.exists_isEndStemPair (by omega)
      have huv_ne : u ≠ v := G.ne_of_adj huv
      let L : Set W := G.leafNeighbors u
      let R : Set W := Lᶜ
      let G' : SimpleGraph R := G.induce R
      have huR : u ∈ R := fun h ↦ hu_nl.not_isLeaf h.2
      have hvR : v ∈ R := fun h ↦ hv_nl.not_isLeaf h.2
      have hnbr_R : ∀ {x y : W}, x ∈ R → x ≠ u → G.Adj x y → y ∈ R := fun _ hxu hxy hyL ↦
        hxu (hyL.2.eq_of_adj hxy.symm hyL.1.symm)
      have hG'_tree : G'.IsTree := by
        have : Nonempty R := ⟨⟨u, huR⟩⟩
        exact ⟨⟨hG.connected.preconnected.induce_of_degree_eq_one fun _ hw ↦
          (Set.notMem_compl_iff.mp hw).2.subsingleton_neighborSet⟩, hG.isAcyclic.induce R⟩
      obtain ⟨w₀, hvw₀, hw₀u⟩ : ∃ w₀ : W, G.Adj v w₀ ∧ w₀ ≠ u := by
        obtain ⟨a, ha, b, hb, hab⟩ := hv_nl
        exact if hau : a = u then ⟨b, hb, hau ▸ hab.symm⟩ else ⟨a, ha, hau⟩
      have hw₀R : w₀ ∈ R := hnbr_R hvR huv_ne.symm hvw₀
      have hcardR : 3 ≤ Nat.card R := by
        have hsub : ({⟨u, huR⟩, ⟨v, hvR⟩, ⟨w₀, hw₀R⟩} : Set R).ncard ≤ (Set.univ : Set R).ncard :=
          Set.ncard_le_ncard (Set.subset_univ _)
        have hne1 : (⟨u, huR⟩ : R) ≠ ⟨v, hvR⟩ := fun h ↦ huv_ne (congrArg Subtype.val h)
        have hne2 : (⟨u, huR⟩ : R) ≠ ⟨w₀, hw₀R⟩ := fun h ↦ hw₀u.symm (congrArg Subtype.val h)
        have hne3 : (⟨v, hvR⟩ : R) ≠ ⟨w₀, hw₀R⟩ :=
          fun h ↦ G.ne_of_adj hvw₀ (congrArg Subtype.val h)
        rwa [Set.ncard_univ, Set.ncard_insert_of_notMem (by simp [hne1, hne2]),
          Set.ncard_pair hne3] at hsub
      have hu_leaf' : G'.IsLeaf ⟨u, huR⟩ := ⟨⟨v, hvR⟩, huv, fun w hw ↦ Subtype.ext <| by
        by_contra hne
        have hw_not_nl : ¬ G.IsNonLeaf w.val := fun hwn ↦ hne (huniq_nl w.val hw hwn)
        exact w.property ⟨hw, (isNonLeaf_iff_not_isLeaf hG.connected).not_left.mp hw_not_nl⟩⟩
      have hnl'_lt : {x : R | G'.IsNonLeaf x}.ncard < n := by
        have hsub : Subtype.val '' {x : R | G'.IsNonLeaf x} ⊆ {w : W | G.IsNonLeaf w} \ {u} := by
          rintro _ ⟨x, ⟨a, ha, b, hb, hab⟩, rfl⟩
          refine ⟨⟨a.val, ha, b.val, hb, fun h ↦ hab (Subtype.ext h)⟩, fun hxu ↦ ?_⟩
          have hx_eq : x = ⟨u, huR⟩ := Subtype.ext (Set.mem_singleton_iff.mp hxu)
          exact IsNonLeaf.not_isLeaf (hx_eq ▸ ⟨a, ha, b, hb, hab⟩) hu_leaf'
        have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
        rw [Set.ncard_image_of_injective _ Subtype.val_injective] at hle
        have hdiff : ({w : W | G.IsNonLeaf w} \ {u}).ncard + 1 = n :=
          hnl_eq ▸ Set.ncard_sdiff_singleton_add_one hu_nl (Set.toFinite _)
        omega
      let k : ℕ := L.ncard
      have hk_pos : 1 ≤ k := by
        obtain ⟨a, ha, b, hb, hab⟩ := hu_nl
        obtain ⟨ℓ, huℓ, hℓv⟩ : ∃ ℓ : W, G.Adj u ℓ ∧ ℓ ≠ v :=
          if hav : a = v then ⟨b, hb, hav ▸ hab.symm⟩ else ⟨a, ha, hav⟩
        have hℓ_leaf : G.IsLeaf ℓ := by
          by_contra hnl
          exact hℓv (huniq_nl ℓ huℓ ((isNonLeaf_iff_not_isLeaf hG.connected).mpr hnl))
        exact (Set.ncard_pos (Set.toFinite L)).mpr ⟨ℓ, huℓ, hℓ_leaf⟩
      let emb : G'.edgeSet → G.edgeSet := fun e ↦
        ⟨Sym2.map Subtype.val e.val, by
          rcases e with ⟨e, he⟩; induction e using Sym2.ind with | _ a b => exact he⟩
      have hemb_inj : Function.Injective emb := fun _ _ h ↦
        Subtype.ext (Sym2.map.injective Subtype.val_injective (congrArg Subtype.val h))
      let leafEdge : L → G.edgeSet := fun ℓ ↦ ⟨s(u, ℓ.val), G.mem_edgeSet.mpr ℓ.property.1⟩
      have hleafEdge_inj : Function.Injective leafEdge := fun ℓ₁ ℓ₂ h ↦
        Subtype.ext (Sym2.eq_iff.mp (congrArg Subtype.val h : s(u, ℓ₁.val) = s(u, ℓ₂.val))
          |>.resolve_right fun h' ↦ G.ne_of_adj ℓ₂.property.1 h'.1).2
      have hdisj_edge : Disjoint (Set.range emb) (Set.range leafEdge) := by
        rw [Set.disjoint_left]; rintro _ ⟨⟨e, _⟩, rfl⟩ ⟨ℓ, hℓ⟩
        induction e using Sym2.ind with
        | _ a b =>
          rcases Sym2.eq_iff.mp (congrArg Subtype.val hℓ.symm : s(a.val, b.val) = s(u, ℓ.val)) with
            ⟨_, h2⟩ | ⟨h1, _⟩
          · exact b.property (h2 ▸ ℓ.property)
          · exact a.property (h1 ▸ ℓ.property)
      have hunion_edge : Set.range emb ∪ Set.range leafEdge = Set.univ := by
        ext ⟨e, he⟩; simp only [Set.mem_union, Set.mem_range, Set.mem_univ, iff_true]
        induction e using Sym2.ind with
        | _ a b =>
          have hab : G.Adj a b := G.mem_edgeSet.mp he
          by_cases ha : a ∈ R
          · by_cases hb : b ∈ R
            · exact Or.inl ⟨⟨s(⟨a, ha⟩, ⟨b, hb⟩), G'.mem_edgeSet.mpr hab⟩, Subtype.ext rfl⟩
            · have hbL : b ∈ L := Set.notMem_compl_iff.mp hb
              have hau : a = u := hbL.2.eq_of_adj hab.symm hbL.1.symm
              subst hau; exact Or.inr ⟨⟨b, hbL⟩, Subtype.ext rfl⟩
          · have haL : a ∈ L := Set.notMem_compl_iff.mp ha
            have hbu : b = u := haL.2.eq_of_adj hab haL.1.symm
            subst hbu; exact Or.inr ⟨⟨a, haL⟩, Subtype.ext Sym2.eq_swap⟩
      have hedge_card : G'.edgeSet.ncard + k = G.edgeSet.ncard := by
        have h1 : (Set.range emb).ncard = G'.edgeSet.ncard := by
          rw [← Set.image_univ, Set.ncard_image_of_injective _ hemb_inj, Set.ncard_univ,
            Nat.card_coe_set_eq]
        have h2 : (Set.range leafEdge).ncard = k := by
          rw [← Set.image_univ, Set.ncard_image_of_injective _ hleafEdge_inj, Set.ncard_univ,
            Nat.card_coe_set_eq]
        rw [← h1, ← h2, ← Set.ncard_union_eq hdisj_edge (Set.toFinite _) (Set.toFinite _),
          hunion_edge, Set.ncard_univ, Nat.card_coe_set_eq]
      let Nv' : Set W := G.neighborSet v \ {u}
      let d' : ℕ := Nv'.ncard
      have hd'_pos : 1 ≤ d' := (Set.ncard_pos (Set.toFinite Nv')).mpr ⟨w₀, hvw₀, hw₀u⟩
      obtain ⟨A, hAS, hAcard, hAord⟩ :=
        exists_subset_smallest_or_largest S (k := k) (d' := d') (by omega)
      have hS'_card : (S \ A).card = G'.edgeSet.ncard := by
        rw [Finset.card_sdiff_of_subset hAS]; omega
      obtain ⟨g, hg_bij, hg_adj⟩ := ih {x : R | G'.IsNonLeaf x}.ncard hnl'_lt hG'_tree hcardR rfl
        (S \ A) (fun x hx ↦ hposS x (Finset.mem_sdiff.mp hx).1) hS'_card
      have : Fintype L := Set.Finite.fintype (Set.toFinite L)
      have hLA_card : Fintype.card L = Fintype.card (A : Set ℕ) := by
        rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
          Nat.card_coe_set_eq, Nat.card_coe_set_eq, Set.ncard_coe_finset, hAcard]
      let φL : L ≃ (A : Set ℕ) := Fintype.equivOfCardEq hLA_card
      let f : G.EdgeLabeling ℕ := fun e ↦
        if h : e ∈ Set.range emb then g h.choose
        else (φL ((hunion_edge ▸ Set.mem_univ e).resolve_left h).choose).val
      have hf_emb : ∀ e' : G'.edgeSet, f (emb e') = g e' := fun e' ↦ by
        have hmem : emb e' ∈ Set.range emb := ⟨e', rfl⟩
        change (if h : emb e' ∈ Set.range emb then g h.choose
          else (φL ((hunion_edge ▸ Set.mem_univ (emb e')).resolve_left h).choose).val) = g e'
        rw [dite_eq_left hmem]; exact congrArg g (hemb_inj hmem.choose_spec)
      have hf_leaf : ∀ ℓ : L, f (leafEdge ℓ) = (φL ℓ).val := fun ℓ ↦ by
        have hnot : leafEdge ℓ ∉ Set.range emb := Set.disjoint_right.mp hdisj_edge ⟨ℓ, rfl⟩
        change (if h : leafEdge ℓ ∈ Set.range emb then g h.choose
          else (φL ((hunion_edge ▸ Set.mem_univ (leafEdge ℓ)).resolve_left h).choose).val) =
              (φL ℓ).val
        rw [dite_eq_right hnot]
        exact congrArg (fun z : L ↦ (φL z).val)
          (hleafEdge_inj ((hunion_edge ▸ Set.mem_univ (leafEdge ℓ)).resolve_left hnot).choose_spec)
      have hf_bij : Set.BijOn f Set.univ (S : Set ℕ) := by
        refine ⟨fun e _ ↦ ?_, fun e₁ _ e₂ _ heq ↦ ?_, fun x hx ↦ ?_⟩
        · rcases (hunion_edge ▸ Set.mem_univ e) with ⟨e', rfl⟩ | ⟨ℓ, rfl⟩
          · rw [hf_emb]; exact (Finset.mem_sdiff.mp (hg_bij.mapsTo (Set.mem_univ e'))).1
          · rw [hf_leaf]; exact hAS (φL ℓ).property
        · rcases (hunion_edge ▸ Set.mem_univ e₁) with ⟨e₁', rfl⟩ | ⟨ℓ₁, rfl⟩ <;>
            rcases (hunion_edge ▸ Set.mem_univ e₂) with ⟨e₂', rfl⟩ | ⟨ℓ₂, rfl⟩
          · rw [hf_emb, hf_emb] at heq
            exact congrArg emb (hg_bij.injOn (Set.mem_univ _) (Set.mem_univ _) heq)
          · rw [hf_emb, hf_leaf] at heq
            exact absurd (heq ▸ (φL ℓ₂).property)
              (Finset.mem_sdiff.mp (hg_bij.mapsTo (Set.mem_univ e₁'))).2
          · rw [hf_leaf, hf_emb] at heq
            exact absurd (heq.symm ▸ (φL ℓ₁).property)
              (Finset.mem_sdiff.mp (hg_bij.mapsTo (Set.mem_univ e₂'))).2
          · rw [hf_leaf, hf_leaf] at heq
            exact congrArg leafEdge (φL.injective (Subtype.ext heq))
        · by_cases hxA : x ∈ A
          · exact ⟨leafEdge (φL.symm ⟨x, hxA⟩), Set.mem_univ _,
              (hf_leaf _).trans (congrArg Subtype.val (φL.apply_symm_apply ⟨x, hxA⟩))⟩
          · obtain ⟨e', _, he'⟩ := hg_bij.surjOn (Finset.mem_sdiff.mpr ⟨hx, hxA⟩)
            exact ⟨emb e', Set.mem_univ _, (hf_emb e').trans he'⟩
      have hw_other : ∀ (x : R), x.val ≠ u → G.inducedWeight f x.val = G'.inducedWeight g x := by
        intro x hxu; rw [inducedWeight_def, inducedWeight_def]
        refine (Finset.sum_bij (fun e' _ ↦ emb e')
          (fun e' he' ↦ by
            rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at he' ⊢
            exact ⟨(emb e').property, Sym2.mem_map.mpr ⟨x, he'.2, rfl⟩⟩)
          (fun _ _ _ _ h ↦ hemb_inj h)
          (fun e he ↦ by
            rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at he
            rcases e with ⟨e, heG⟩; induction e using Sym2.ind with
            | _ a b =>
              have hab : G.Adj a b := G.mem_edgeSet.mp heG
              have hmem : x.val = a ∨ x.val = b := Sym2.mem_iff.mp he.2
              have haR : a ∈ R := hmem.elim (fun h ↦ h ▸ x.property) fun h ↦
                hnbr_R x.property hxu (h ▸ hab.symm)
              have hbR : b ∈ R :=
                  hmem.elim (fun h ↦ hnbr_R x.property hxu (h ▸ hab)) fun h ↦ h ▸ x.property
              refine ⟨⟨s(⟨a, haR⟩, ⟨b, hbR⟩), G'.mem_edgeSet.mpr hab⟩, ?_, Subtype.ext rfl⟩
              rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
              exact ⟨G'.mem_edgeSet.mpr hab,
                hmem.elim (fun h ↦ Sym2.mem_iff.mpr (Or.inl (Subtype.ext h)))
                  (fun h ↦ Sym2.mem_iff.mpr (Or.inr (Subtype.ext h)))⟩)
          (fun e' _ ↦ (hf_emb e').symm)).symm
      let euv' : G'.edgeSet := ⟨s(⟨u, huR⟩, ⟨v, hvR⟩), G'.mem_edgeSet.mpr huv⟩
      have hw_u : G.inducedWeight f u = g euv' + ∑ a ∈ A, a := by
        rw [inducedWeight_def]
        let Iu : Finset G.edgeSet :=
          (Set.toFinite {e : G.edgeSet | e.val ∈ G.incidenceSet u}).toFinset
        have hmem_euv : emb euv' ∈ Iu := by
          rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
          exact G.mk'_mem_incidenceSet_left_iff.mpr huv
        rw [← Finset.add_sum_erase Iu f hmem_euv, hf_emb]; congr 1
        refine Finset.sum_bij (fun e _ ↦ f e)
          (fun e he ↦ by
            have heI := Finset.mem_of_mem_erase he
            have hne := Finset.ne_of_mem_erase he
            rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at heI
            obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.mp heI.2
            have huw : G.Adj u w := G.mem_edgeSet.mp (hw ▸ e.property)
            have hwv : w ≠ v := fun h ↦ hne (Subtype.ext (hw.trans (by simp [emb, euv', h])))
            have hwl : G.IsLeaf w := by
              by_contra hnl
              exact hwv (huniq_nl w huw ((isNonLeaf_iff_not_isLeaf hG.connected).mpr hnl))
            rw [show e = leafEdge ⟨w, huw, hwl⟩ from Subtype.ext hw, hf_leaf]
            exact (φL ⟨w, huw, hwl⟩).property)
          (fun _ _ _ _ h ↦ hf_bij.injOn (Set.mem_univ _) (Set.mem_univ _) h)
          (fun a ha ↦ by
            let ℓ : L := φL.symm ⟨a, ha⟩
            refine ⟨leafEdge ℓ, Finset.mem_erase.mpr ⟨?_, ?_⟩, ?_⟩
            · exact fun h ↦ Set.disjoint_right.mp hdisj_edge ⟨ℓ, rfl⟩ ⟨euv', h.symm⟩
            · rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
              exact G.mk'_mem_incidenceSet_left_iff.mpr ℓ.property.1
            · exact (hf_leaf ℓ).trans (congrArg Subtype.val (φL.apply_symm_apply ⟨a, ha⟩)))
          (fun _ _ ↦ rfl)
      have hw_v_decomp : ∃ B : Finset ℕ, B ⊆ S \ A ∧ B.card = d' ∧
          G.inducedWeight f v = g euv' + ∑ b ∈ B, b := by
        let Iv : Finset G.edgeSet :=
          (Set.toFinite {e : G.edgeSet | e.val ∈ G.incidenceSet v}).toFinset
        have hmem_euv : emb euv' ∈ Iv := by
          rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
          exact G.mk'_mem_incidenceSet_right_iff.mpr huv
        refine ⟨(Iv.erase (emb euv')).image f, ?_, ?_, ?_⟩
        · intro b hb
          obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hb
          have heI := Finset.mem_of_mem_erase he
          rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at heI
          rcases (hunion_edge ▸ Set.mem_univ e) with ⟨e', rfl⟩ | ⟨ℓ, rfl⟩
          · rw [hf_emb]; exact hg_bij.mapsTo (Set.mem_univ e')
          · rcases Sym2.mem_iff.mp heI.2 with hvu | hvℓ
            · exact absurd hvu.symm huv_ne
            · exact absurd (hvℓ ▸ ℓ.property.2) hv_nl.not_isLeaf
        · rw [Finset.card_image_of_injective _ (Set.injOn_univ.mp hf_bij.injOn)]
          have hfinN : Nv'.Finite := Set.toFinite Nv'
          have hcard_eq : (Iv.erase (emb euv')).card = hfinN.toFinset.card :=
            (Finset.card_bij
              (fun w hw ↦ (⟨s(v, w), G.mem_edgeSet.mpr ((hfinN.mem_toFinset.mp hw).1)⟩ : G.edgeSet))
              (fun w hw ↦ by
                have hw' : G.Adj v w ∧ w ≠ u := hfinN.mem_toFinset.mp hw
                refine Finset.mem_erase.mpr ⟨fun heq ↦ ?_, ?_⟩
                · rcases Sym2.eq_iff.mp (congrArg Subtype.val heq : s(v, w) = s(u, v)) with
                    ⟨hvu, _⟩ | ⟨_, hwu⟩
                  · exact huv_ne hvu.symm
                  · exact hw'.2 hwu
                · rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
                  exact G.mk'_mem_incidenceSet_left_iff.mpr hw'.1)
              (fun w₁ _ w₂ hw₂ h ↦ by
                have hw₂' : G.Adj v w₂ ∧ w₂ ≠ u := hfinN.mem_toFinset.mp hw₂
                exact (Sym2.eq_iff.mp (congrArg Subtype.val h : s(v, w₁) = s(v, w₂))
                  |>.resolve_right fun h' ↦ G.ne_of_adj hw₂'.1 h'.1).2)
              (fun e he ↦ by
                have heI := Finset.mem_of_mem_erase he
                have hne := Finset.ne_of_mem_erase he
                rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at heI
                obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.mp heI.2
                have hvw : G.Adj v w := G.mem_edgeSet.mp (hw ▸ e.property)
                have hwu : w ≠ u := fun h ↦
                  hne (Subtype.ext (hw.trans (by rw [h, Sym2.eq_swap]; rfl)))
                exact ⟨w, hfinN.mem_toFinset.mpr ⟨hvw, hwu⟩, Subtype.ext hw.symm⟩)).symm
          change (Iv.erase (emb euv')).card = Nv'.ncard
          rw [hcard_eq, ← Set.ncard_coe_finset, hfinN.coe_toFinset]
        · rw [inducedWeight_def, ← Finset.add_sum_erase Iv f hmem_euv, hf_emb,
            Finset.sum_image (fun _ _ _ _ h ↦ hf_bij.injOn (Set.mem_univ _) (Set.mem_univ _) h)]
      have hne_uv : G.inducedWeight f u ≠ G.inducedWeight f v := by
        obtain ⟨B, hBS', hBcard, hw_v⟩ := hw_v_decomp
        rw [hw_u, hw_v]; intro heq
        have hsum_eq : ∑ a ∈ A, a = ∑ b ∈ B, b := Nat.add_left_cancel heq
        have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
        have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
        rcases hAord with ⟨_, hlt⟩ | ⟨_, hgt⟩
        · exact absurd hsum_eq (sum_lt_sum_of_forall_lt_card_le hAne (by omega)
            fun a ha b hb ↦ hlt a ha b (hBS' hb)).ne
        · exact absurd hsum_eq.symm (sum_lt_sum_of_forall_lt_card_le hBne (by omega)
            fun b hb a ha ↦ hgt b (hBS' hb) a ha).ne
      have hne_leaf : ∀ z : W, z ∈ L → G.Adj u z →
          G.inducedWeight f u ≠ G.inducedWeight f z := fun z hzL huz ↦ by
        have hwz : G.inducedWeight f z = (φL ⟨z, hzL⟩).val := by
          rw [inducedWeight_of_isLeaf f hzL.2 huz.symm,
            show (⟨s(z, u), G.mem_edgeSet.mpr huz.symm⟩ : G.edgeSet) = leafEdge ⟨z, hzL⟩ from
              Subtype.ext Sym2.eq_swap, hf_leaf]
        have hg_pos : 1 ≤ g euv' :=
          hposS (g euv') (Finset.mem_sdiff.mp (hg_bij.mapsTo (Set.mem_univ euv'))).1
        have hleA : (φL ⟨z, hzL⟩).val ≤ ∑ a ∈ A, a :=
          Finset.single_le_sum (f := id) (fun _ _ ↦ Nat.zero_le _) (φL ⟨z, hzL⟩).property
        rw [hw_u, hwz]; omega
      refine ⟨f, hf_bij, fun x y hxy ↦ ?_⟩
      by_cases hxR : x ∈ R
      · by_cases hyR : y ∈ R
        · by_cases hxu : x = u
          · subst hxu
            have hyv : y = v := by
              by_contra hne
              have hnl : ¬ G.IsNonLeaf y := fun h ↦ hne (huniq_nl y hxy h)
              exact hyR ⟨hxy, (isNonLeaf_iff_not_isLeaf hG.connected).not_left.mp hnl⟩
            exact hyv ▸ hne_uv
          · by_cases hyu : y = u
            · subst hyu
              have hxv : x = v := by
                by_contra hne
                have hnl : ¬ G.IsNonLeaf x := fun h ↦ hne (huniq_nl x hxy.symm h)
                exact hxR ⟨hxy.symm, (isNonLeaf_iff_not_isLeaf hG.connected).not_left.mp hnl⟩
              exact hxv ▸ hne_uv.symm
            · rw [hw_other ⟨x, hxR⟩ hxu, hw_other ⟨y, hyR⟩ hyu]; exact hg_adj hxy
        · have hyL : y ∈ L := Set.notMem_compl_iff.mp hyR
          have hxu : x = u := hyL.2.eq_of_adj hxy.symm hyL.1.symm
          exact hxu ▸ hne_leaf y hyL (hxu ▸ hxy)
      · have hxL : x ∈ L := Set.notMem_compl_iff.mp hxR
        have hyu : y = u := hxL.2.eq_of_adj hxy hxL.1.symm
        exact (hyu ▸ hne_leaf x hxL (hyu ▸ hxy.symm)).symm

/-- **Bensmail--Senhaji--Lyngsie (2017) theorem**: every finite tree on at least `3` vertices
admits a local antimagic labeling. -/
theorem IsTree.isLocalAntimagic {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) (hcard : 3 ≤ Nat.card V) : T.IsLocalAntimagic := by
  let S : Finset ℕ := Finset.Icc 1 T.edgeSet.ncard
  obtain ⟨f, hbij, hadj⟩ := hT.exists_localAntimagic_on_finset hcard S
    (fun x hx ↦ (Finset.mem_Icc.mp hx).1) (by simp [S])
  exact ⟨f, by simpa [isBijectiveEdgeLabeling_iff, S] using hbij, hadj⟩

/-- Every finite tree on at least `3` vertices has finite local antimagic chromatic number. -/
theorem IsTree.localAntimagicChromaticNumber_lt_top {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) (hcard : 3 ≤ Nat.card V) : T.localAntimagicChromaticNumber < ⊤ :=
  localAntimagicChromaticNumber_lt_top_iff.mpr (hT.isLocalAntimagic hcard)

/-- Every finite tree `T` on at least `3` vertices satisfies `χ_{la}(T) ≤ Nat.card V`. -/
theorem IsTree.localAntimagicChromaticNumber_le_natCard {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) (hcard : 3 ≤ Nat.card V) :
    T.localAntimagicChromaticNumber ≤ (Nat.card V : ℕ∞) :=
  (hT.isLocalAntimagic hcard).localAntimagicChromaticNumber_le_natCard

end BensmailSenhajiLyngsie

/-! ### 6. Concrete `[Nontrivial]` Witnesses -/

section Witnesses

private noncomputable def consecutivePathLabeling (n : ℕ) : (pathGraph (n + 1)).EdgeLabeling ℕ :=
  EdgeLabeling.mk (fun x y _ ↦ min x.val y.val + 1) (fun _ _ _ ↦ by simp [min_comm])

private lemma consecutivePathLabeling_apply {n : ℕ} {a b : Fin (n + 1)}
    (hab : (pathGraph (n + 1)).Adj a b) :
    consecutivePathLabeling n ⟨s(a, b), (pathGraph (n + 1)).mem_edgeSet.mpr hab⟩ =
      min a.val b.val + 1 := rfl

private lemma pathGraph_succ_edgeSet_ncard (n : ℕ) :
    (pathGraph (n + 1)).edgeSet.ncard = n := by
  have h : (pathGraph (n + 1)).edgeSet.ncard + 1 = Nat.card (Fin (n + 1)) :=
    (isTree_pathGraph.mpr (Nat.succ_ne_zero n)).ncard_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, Fintype.card_fin] at h; omega

private lemma isBijective_consecutivePathLabeling (n : ℕ) :
    (pathGraph (n + 1)).IsBijectiveEdgeLabeling (consecutivePathLabeling n) := by
  rw [isBijectiveEdgeLabeling_iff, pathGraph_succ_edgeSet_ncard]
  have hval : ∀ {a b : Fin (n + 1)}, (pathGraph (n + 1)).Adj a b →
      min a.val b.val + 1 ≤ n ∧ (a.val + 1 = b.val ∨ b.val + 1 = a.val) := fun {a b} hab ↦ by
    have := pathGraph_adj.mp hab; have := a.isLt; have := b.isLt; omega
  refine ⟨fun ⟨e, he⟩ _ ↦ ?_, fun ⟨e₁, he₁⟩ _ ⟨e₂, he₂⟩ _ heq ↦ ?_, fun k hk ↦ ?_⟩
  · induction e using Sym2.ind with
    | _ a b =>
      have hab : (pathGraph (n + 1)).Adj a b := (pathGraph (n + 1)).mem_edgeSet.mp he
      rw [consecutivePathLabeling_apply hab]; exact ⟨by omega, (hval hab).1⟩
  · induction e₁ using Sym2.ind with
    | _ a₁ b₁ =>
      induction e₂ using Sym2.ind with
      | _ a₂ b₂ =>
        have hab₁ : (pathGraph (n + 1)).Adj a₁ b₁ := (pathGraph (n + 1)).mem_edgeSet.mp he₁
        have hab₂ : (pathGraph (n + 1)).Adj a₂ b₂ := (pathGraph (n + 1)).mem_edgeSet.mp he₂
        rw [consecutivePathLabeling_apply hab₁, consecutivePathLabeling_apply hab₂] at heq
        apply Subtype.ext; rw [Sym2.eq_iff]
        rcases (hval hab₁).2 with h1 | h1 <;> rcases (hval hab₂).2 with h2 | h2
        · exact Or.inl ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
        · exact Or.inr ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
        · exact Or.inr ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
        · exact Or.inl ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
  · obtain ⟨hk1, hkn⟩ := hk
    let a : Fin (n + 1) := ⟨k - 1, by omega⟩
    let b : Fin (n + 1) := ⟨k, by omega⟩
    have hab : (pathGraph (n + 1)).Adj a b := pathGraph_adj.mpr (Or.inl (by simp [a, b]; omega))
    exact ⟨⟨s(a, b), (pathGraph (n + 1)).mem_edgeSet.mpr hab⟩, Set.mem_univ _, by
      rw [consecutivePathLabeling_apply hab]; simp [a, b]; omega⟩

private lemma inducedWeight_consecutivePathLabeling {n : ℕ} (hn : 1 ≤ n) (v : Fin (n + 1)) :
    (pathGraph (n + 1)).inducedWeight (consecutivePathLabeling n) v =
      if v.val = 0 then 1 else if v.val = n then n else 2 * v.val + 1 := by
  split_ifs with hv0 hvn
  · let w : Fin (n + 1) := ⟨1, by omega⟩
    have hvw : (pathGraph (n + 1)).Adj v w := pathGraph_adj.mpr (Or.inl (by simp [w, hv0]))
    have hl : (pathGraph (n + 1)).IsLeaf v := ⟨w, hvw, fun u hu ↦ Fin.ext (by
      have := pathGraph_adj.mp hu; simp [w]; omega)⟩
    rw [inducedWeight_of_isLeaf _ hl hvw, consecutivePathLabeling_apply hvw]; simp [w, hv0]
  · let w : Fin (n + 1) := ⟨n - 1, by omega⟩
    have hvw : (pathGraph (n + 1)).Adj v w :=
      pathGraph_adj.mpr (Or.inr (by simp [w, hvn]; omega))
    have hl : (pathGraph (n + 1)).IsLeaf v := ⟨w, hvw, fun u hu ↦ Fin.ext (by
      have := pathGraph_adj.mp hu; have := u.isLt; simp [w]; omega)⟩
    rw [inducedWeight_of_isLeaf _ hl hvw, consecutivePathLabeling_apply hvw]
    simp [w, hvn]; omega
  · rw [inducedWeight_def]
    have hv_lt : v.val < n := by have := v.isLt; omega
    let u₁ : Fin (n + 1) := ⟨v.val - 1, by omega⟩
    let u₂ : Fin (n + 1) := ⟨v.val + 1, by omega⟩
    have h1 : (pathGraph (n + 1)).Adj v u₁ := pathGraph_adj.mpr (Or.inr (by simp [u₁]; omega))
    have h2 : (pathGraph (n + 1)).Adj v u₂ := pathGraph_adj.mpr (Or.inl (by simp [u₂]))
    let e1 : (pathGraph (n + 1)).edgeSet := ⟨s(v, u₁), (pathGraph (n + 1)).mem_edgeSet.mpr h1⟩
    let e2 : (pathGraph (n + 1)).edgeSet := ⟨s(v, u₂), (pathGraph (n + 1)).mem_edgeSet.mpr h2⟩
    have he12 : e1 ≠ e2 := fun h ↦ by
      rcases Sym2.eq_iff.mp (congrArg Subtype.val h : s(v, u₁) = s(v, u₂)) with ⟨_, h'⟩ | ⟨h', _⟩
      · have := congrArg Fin.val h'; simp only [u₁, u₂] at this; omega
      · have := congrArg Fin.val h'; simp only [u₂] at this; omega
    have hset : (Set.toFinite {e : (pathGraph (n + 1)).edgeSet |
        e.val ∈ (pathGraph (n + 1)).incidenceSet v}).toFinset = {e1, e2} := by
      ext e
      simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_insert,
        Finset.mem_singleton]
      refine ⟨fun he ↦ ?_, fun he ↦ ?_⟩
      · obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.mp he.2
        have hvw : (pathGraph (n + 1)).Adj v w :=
            (pathGraph (n + 1)).mem_edgeSet.mp (hw ▸ e.property)
        rcases pathGraph_adj.mp hvw with hvw' | hvw'
        · exact Or.inr (Subtype.ext (hw.trans (by congr 1; exact Fin.ext (by simp [u₂]; omega))))
        · exact Or.inl (Subtype.ext (hw.trans (by congr 1; exact Fin.ext (by simp [u₁]; omega))))
      · rcases he with rfl | rfl
        · exact (pathGraph (n + 1)).mk'_mem_incidenceSet_left_iff.mpr h1
        · exact (pathGraph (n + 1)).mk'_mem_incidenceSet_left_iff.mpr h2
    rw [hset, Finset.sum_pair
      (f := (consecutivePathLabeling n : (pathGraph (n + 1)).edgeSet → ℕ)) he12]
    change consecutivePathLabeling n e1 + consecutivePathLabeling n e2 = 2 * v.val + 1
    rw [consecutivePathLabeling_apply h1, consecutivePathLabeling_apply h2]
    simp [u₁, u₂]; omega

/-- Positive `[Nontrivial]` witness for `IsBijectiveEdgeLabeling` on `pathGraph 3`. -/
theorem exists_isBijectiveEdgeLabeling_nontrivial :
    ∃ f : (pathGraph 3).EdgeLabeling ℕ, (pathGraph 3).IsBijectiveEdgeLabeling f :=
  ⟨consecutivePathLabeling 2, isBijective_consecutivePathLabeling 2⟩

/-- Negative `[Nontrivial]` witness for `IsBijectiveEdgeLabeling` on `pathGraph 3`. -/
theorem exists_not_isBijectiveEdgeLabeling_nontrivial :
    ∃ f : (pathGraph 3).EdgeLabeling ℕ, ¬ (pathGraph 3).IsBijectiveEdgeLabeling f :=
  ⟨fun _ ↦ 0, fun hf ↦ by
    have h01 : (pathGraph 3).Adj 0 1 := by decide
    have := hf.one_le ⟨s(0, 1), (pathGraph 3).mem_edgeSet.mpr h01⟩; omega⟩

/-- The path graph `P_3` is antimagic. -/
theorem isAntimagic_pathGraph_three : (pathGraph 3).IsAntimagic := by
  refine ⟨consecutivePathLabeling 2, isBijective_consecutivePathLabeling 2, fun u v h ↦ ?_⟩
  rw [inducedWeight_consecutivePathLabeling (by decide) u,
    inducedWeight_consecutivePathLabeling (by decide) v] at h
  fin_cases u <;> fin_cases v <;> first | rfl | (exfalso; revert h; decide)

/-- The path graph `P_2` is not antimagic. -/
theorem not_isAntimagic_pathGraph_two : ¬ (pathGraph 2).IsAntimagic :=
  fun h ↦ not_isLocalAntimagic_pathGraph_two h.isLocalAntimagic

/-- The path graph `P_3` is local antimagic. -/
theorem isLocalAntimagic_pathGraph_three : (pathGraph 3).IsLocalAntimagic :=
  isAntimagic_pathGraph_three.isLocalAntimagic

/-- The local antimagic chromatic number of `P_3` equals `3`. -/
theorem localAntimagicChromaticNumber_pathGraph_three :
    (pathGraph 3).localAntimagicChromaticNumber = 3 := by
  have hT : (pathGraph 3).IsTree := isTree_pathGraph.mpr (by decide)
  have hcard : 3 ≤ Nat.card (Fin 3) := by simp
  have hleaves : (pathGraph 3).leafSet = ({0, 2} : Set (Fin 3)) := by
    ext v; fin_cases v
    · exact iff_of_true ⟨1, by decide, fun w hw ↦ Fin.ext (by
        have h' := pathGraph_adj.mp hw; dsimp at h'; omega)⟩ (by simp)
    · exact iff_of_false
        (fun h ↦ absurd (h.eq_of_adj (by decide : (pathGraph 3).Adj 1 0)
          (by decide : (pathGraph 3).Adj 1 2)) (by decide)) (by simp)
    · exact iff_of_true ⟨1, by decide, fun w hw ↦ Fin.ext (by
        have h' := pathGraph_adj.mp hw; have := w.isLt; dsimp at h'; omega)⟩ (by simp)
  have hnc : (pathGraph 3).leafSet.ncard = 2 := by
    rw [hleaves, Set.ncard_pair (by decide : (0 : Fin 3) ≠ 2)]
  apply le_antisymm
  · simpa using hT.localAntimagicChromaticNumber_le_natCard hcard
  · simpa [hnc] using hT.leafSet_ncard_add_one_le_localAntimagicChromaticNumber hcard

/-- Separation witness on `P_4`: the consecutive edge labeling `0-1 ↦ 1, 1-2 ↦ 2, 2-3 ↦ 3` is
local antimagic (vertex weights `1, 3, 5, 3`) but not antimagic (`w(1) = w(3) = 3`). -/
theorem exists_isLocalAntimagicLabeling_not_isAntimagicLabeling :
    ∃ f : (pathGraph 4).EdgeLabeling ℕ,
      (pathGraph 4).IsLocalAntimagicLabeling f ∧ ¬ (pathGraph 4).IsAntimagicLabeling f := by
  refine ⟨consecutivePathLabeling 3, ⟨isBijective_consecutivePathLabeling 3, fun u v huv ↦ ?_⟩,
    fun ⟨_, hinj⟩ ↦ ?_⟩
  · rw [inducedWeight_consecutivePathLabeling (by decide) u,
      inducedWeight_consecutivePathLabeling (by decide) v]
    fin_cases u <;> fin_cases v <;> first | exact absurd huv (by decide) | decide
  · have h13 : (pathGraph 4).inducedWeight (consecutivePathLabeling 3) 1 =
        (pathGraph 4).inducedWeight (consecutivePathLabeling 3) 3 := by
      rw [inducedWeight_consecutivePathLabeling (by decide) 1,
        inducedWeight_consecutivePathLabeling (by decide) 3]; decide
    exact absurd (hinj h13) (by decide)

/-- Every star `K_{1, n}` with `2 ≤ n` is local antimagic. -/
theorem isLocalAntimagic_starGraph {n : ℕ} (hn : 2 ≤ n) :
    (starGraph (none : Option (Fin n))).IsLocalAntimagic :=
  (isCaterpillar_starGraph (none : Option (Fin n))).isTree.isLocalAntimagic (by
    rw [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_fin]; omega)

/-- Every star `K_{1, n}` with `2 ≤ n` has local antimagic chromatic number `n + 1`. -/
theorem localAntimagicChromaticNumber_starGraph {n : ℕ} (hn : 2 ≤ n) :
    (starGraph (none : Option (Fin n))).localAntimagicChromaticNumber = (n + 1 : ℕ) := by
  have hT : (starGraph (none : Option (Fin n))).IsTree :=
    (isCaterpillar_starGraph (none : Option (Fin n))).isTree
  have hcard_eq : Nat.card (Option (Fin n)) = n + 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_fin]
  have hcard : 3 ≤ Nat.card (Option (Fin n)) := by omega
  have hleaves : (starGraph (none : Option (Fin n))).leafSet = Set.range Option.some := by
    ext x; rcases x with _ | i
    · refine iff_of_false ?_ (by simp)
      have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
      exact IsNonLeaf.not_isLeaf
        ⟨some ⟨0, by omega⟩, by simp, some ⟨1, by omega⟩, by simp, by simp [h01]⟩
    · exact iff_of_true ⟨none, starGraph_center_adj' (Option.some_ne_none i).symm,
        fun w hw ↦ (starGraph_adj.mp hw).2.resolve_left (Option.some_ne_none i)⟩ ⟨i, rfl⟩
  have hnc : (starGraph (none : Option (Fin n))).leafSet.ncard = n := by
    rw [hleaves, ← Set.image_univ,
      Set.ncard_image_of_injective (Set.univ : Set (Fin n)) (Option.some_injective (Fin n)),
      Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  apply le_antisymm
  · simpa [hcard_eq] using hT.localAntimagicChromaticNumber_le_natCard hcard
  · simpa [hnc] using hT.leafSet_ncard_add_one_le_localAntimagicChromaticNumber hcard

end Witnesses

end SimpleGraph
