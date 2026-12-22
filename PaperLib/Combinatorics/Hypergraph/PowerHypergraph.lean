module

public import PaperLib.Combinatorics.Hypergraph.ComplexSpectrum

/-!
# Power Hypergraphs of Simple Graphs and Their Eigenpair Equations

This module develops the `k`-power hypergraph `SimpleGraph.powerHypergraph G k` of a simple graph
`G` (obtained by adjoining `k - 2` distinct auxiliary vertices to each edge of `G`), its size,
`k`-uniformity, graph-isomorphism invariance, and the two-block complex adjacency contraction and
eigenpair equations over original graph vertices and auxiliary edge vertices.

## Main declarations

- **Power hypergraphs of simple graphs**: `SimpleGraph.powerHypergraphEdge`,
  `SimpleGraph.powerHypergraphEdge_def`, `SimpleGraph.mem_powerHypergraphEdge_inl_iff`,
  `SimpleGraph.mem_powerHypergraphEdge_inr_iff`, `SimpleGraph.powerHypergraphEdge_injective`,
  `SimpleGraph.powerHypergraphEdge_finite`, `SimpleGraph.ncard_powerHypergraphEdge`,
  `SimpleGraph.powerHypergraph`, `SimpleGraph.powerHypergraph_def`,
  `SimpleGraph.vertexSet_powerHypergraph`, `SimpleGraph.edgeSet_powerHypergraph`,
  `SimpleGraph.mem_edgeSet_powerHypergraph_iff`, `SimpleGraph.powerHypergraphEdge_mem_edgeSet`,
  `SimpleGraph.size_powerHypergraph`, `SimpleGraph.isUniform_powerHypergraph`,
  `SimpleGraph.Iso.powerHypergraphIso`, `SimpleGraph.Iso.powerHypergraphIso_toEquiv_inl`,
  `SimpleGraph.Iso.powerHypergraphIso_toEquiv_inr`,
  `SimpleGraph.Iso.isEigenvalue_powerHypergraph_iff`.
- **Power hypergraph contractions and eigenpair equations**:
  `SimpleGraph.contract_toComplex_adjTensor_powerHypergraph_inl`,
  `SimpleGraph.contract_toComplex_adjTensor_powerHypergraph_inr_of_eq`,
  `SimpleGraph.powerHypergraph_isEigenvector_iff`.
- **Concrete finite witnesses on `K₂`**:
  `SimpleGraph.isUniform_powerHypergraph_top_fin_two`,
  `SimpleGraph.size_powerHypergraph_top_fin_two`,
  `SimpleGraph.zero_isEigenvalue_powerHypergraph_top_fin_two`,
  `SimpleGraph.one_isEigenvalue_powerHypergraph_top_fin_two`,
  `SimpleGraph.not_two_isEigenvalue_powerHypergraph_top_fin_two`.

## References

* Lixiang Chen, Edwin R. van Dam, Changjiang Bu, *All eigenvalues of the power hypergraph and
  signed subgraphs of a graph*, arXiv:2209.03709 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Finset

namespace SimpleGraph

/-! ### Section 1: Power hypergraphs `SimpleGraph.powerHypergraph G k` -/

section PowerHypergraphDef

variable {V : Type*}

/-- The hyperedge of the `k`-power hypergraph of `G` corresponding to a graph edge `e : G.edgeSet`,
formed by adjoining `k - 2` private auxiliary vertices `(e, i)` to the two endpoints of `e`. -/
def powerHypergraphEdge (G : SimpleGraph V) (k : ℕ) (e : G.edgeSet) :
    Set (V ⊕ (G.edgeSet × Fin (k - 2))) :=
  (Sum.inl '' {v : V | v ∈ e.val}) ∪ Set.range (fun i : Fin (k - 2) ↦ Sum.inr (e, i))

/-- Definitional expansion of `SimpleGraph.powerHypergraphEdge`. -/
theorem powerHypergraphEdge_def (G : SimpleGraph V) (k : ℕ) (e : G.edgeSet) :
    G.powerHypergraphEdge k e =
      (Sum.inl '' {v : V | v ∈ e.val}) ∪ Set.range (fun i : Fin (k - 2) ↦ Sum.inr (e, i)) := rfl

@[simp, grind =] theorem mem_powerHypergraphEdge_inl_iff {G : SimpleGraph V} {k : ℕ}
    {e : G.edgeSet} {v : V} :
    Sum.inl v ∈ G.powerHypergraphEdge k e ↔ v ∈ e.val := by
  simp [powerHypergraphEdge_def]

@[simp, grind =] theorem mem_powerHypergraphEdge_inr_iff {G : SimpleGraph V} {k : ℕ}
    {e : G.edgeSet} {p : G.edgeSet × Fin (k - 2)} :
    Sum.inr p ∈ G.powerHypergraphEdge k e ↔ p.1 = e := by
  rw [powerHypergraphEdge_def, Set.mem_union]
  simp only [Set.mem_image, Set.mem_ofPred_eq, reduceCtorEq, and_false, exists_false,
    Set.mem_range, Sum.inr.injEq, false_or]
  exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ rfl, fun h ↦ ⟨p.2, Prod.ext h.symm rfl⟩⟩

/-- Distinct graph edges produce distinct hyperedges in `G.powerHypergraph k`. -/
theorem powerHypergraphEdge_injective (G : SimpleGraph V) (k : ℕ) :
    Function.Injective (G.powerHypergraphEdge k) := by
  intro e₁ e₂ heq
  refine Subtype.ext (Sym2.ext fun v ↦ ?_)
  have hv := Set.ext_iff.mp heq (Sum.inl v)
  simpa using hv

/-- Every hyperedge `G.powerHypergraphEdge k e` is finite. -/
theorem powerHypergraphEdge_finite (G : SimpleGraph V) (k : ℕ) (e : G.edgeSet) :
    (G.powerHypergraphEdge k e).Finite := by
  rw [powerHypergraphEdge_def]
  refine Set.Finite.union (Set.Finite.image Sum.inl ?_) (Set.finite_range _)
  rcases e with ⟨e₀, _⟩
  induction e₀ using Sym2.ind with
  | _ u v =>
    have hset : {w : V | w ∈ s(u, v)} = {u, v} := by
      ext w
      simp [Sym2.mem_iff]
    rw [hset]
    exact Set.toFinite _

/-- For `2 ≤ k`, every hyperedge `G.powerHypergraphEdge k e` has cardinality `k`. -/
theorem ncard_powerHypergraphEdge (G : SimpleGraph V) {k : ℕ} (hk : 2 ≤ k) (e : G.edgeSet) :
    (G.powerHypergraphEdge k e).ncard = k := by
  rcases e with ⟨e₀, he₀⟩
  induction e₀ using Sym2.ind with
  | _ u v =>
    have huv : u ≠ v := G.ne_of_adj he₀
    have hleft : (Sum.inl '' {w : V | w ∈ s(u, v)} : Set (V ⊕ (G.edgeSet × Fin (k - 2)))) =
        {Sum.inl u, Sum.inl v} := by
      ext x
      rcases x with w | p <;> simp [Sym2.mem_iff, eq_comm]
    have hfin_left :
        (Sum.inl '' {w : V | w ∈ s(u, v)} : Set (V ⊕ (G.edgeSet × Fin (k - 2)))).Finite := by
      rw [hleft]
      exact Set.toFinite _
    have hcard_left :
        (Sum.inl '' {w : V | w ∈ s(u, v)} : Set (V ⊕ (G.edgeSet × Fin (k - 2)))).ncard = 2 := by
      rw [hleft, Set.ncard_pair (fun h ↦ huv (Sum.inl.inj h))]
    have hinj : Function.Injective (fun i : Fin (k - 2) ↦
        (Sum.inr (⟨s(u, v), he₀⟩, i) : V ⊕ (G.edgeSet × Fin (k - 2)))) :=
      fun _ _ h ↦ (Prod.ext_iff.mp (Sum.inr.inj h)).2
    have hcard_right :
        (Set.range (fun i : Fin (k - 2) ↦
          (Sum.inr (⟨s(u, v), he₀⟩, i) : V ⊕ (G.edgeSet × Fin (k - 2))))).ncard = k - 2 := by
      rw [Set.ncard_range_of_injective hinj, Nat.card_fin]
    have hdisj : Disjoint
        (Sum.inl '' {w : V | w ∈ s(u, v)} : Set (V ⊕ (G.edgeSet × Fin (k - 2))))
        (Set.range (fun i : Fin (k - 2) ↦
          (Sum.inr (⟨s(u, v), he₀⟩, i) : V ⊕ (G.edgeSet × Fin (k - 2))))) :=
      Set.disjoint_left.mpr fun _ ⟨_, _, h₁⟩ ⟨_, h₂⟩ ↦ by simp [← h₁] at h₂
    rw [powerHypergraphEdge_def, Set.ncard_union_eq hdisj hfin_left (Set.finite_range _),
      hcard_left, hcard_right]
    omega

/-- The **`k`-power hypergraph** `G^{(k)}` of a simple graph `G`: obtained from `G` by adjoining
`k - 2` distinct auxiliary vertices to each edge `e ∈ G.edgeSet`. -/
def powerHypergraph (G : SimpleGraph V) (k : ℕ) :
    Hypergraph (V ⊕ (G.edgeSet × Fin (k - 2))) where
  vertexSet := Set.univ
  edgeSet := Set.range (G.powerHypergraphEdge k)
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

/-- Definitional expansion of `SimpleGraph.powerHypergraph`. -/
theorem powerHypergraph_def (G : SimpleGraph V) (k : ℕ) :
    G.powerHypergraph k =
      { vertexSet := Set.univ
        edgeSet := Set.range (G.powerHypergraphEdge k)
        subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ } := rfl

@[simp, grind =] theorem vertexSet_powerHypergraph (G : SimpleGraph V) (k : ℕ) :
    (G.powerHypergraph k).vertexSet = Set.univ := rfl

/-- The hyperedge set of `G.powerHypergraph k` is the range of `G.powerHypergraphEdge k`. -/
theorem edgeSet_powerHypergraph (G : SimpleGraph V) (k : ℕ) :
    (G.powerHypergraph k).edgeSet = Set.range (G.powerHypergraphEdge k) := rfl

@[simp, grind =] theorem mem_edgeSet_powerHypergraph_iff {G : SimpleGraph V} {k : ℕ}
    {s : Set (V ⊕ (G.edgeSet × Fin (k - 2)))} :
    s ∈ (G.powerHypergraph k).edgeSet ↔ ∃ e : G.edgeSet, G.powerHypergraphEdge k e = s := Iff.rfl

/-- Every edge `e : G.edgeSet` maps to a hyperedge `G.powerHypergraphEdge k e` of
`G.powerHypergraph k`. -/
theorem powerHypergraphEdge_mem_edgeSet (G : SimpleGraph V) (k : ℕ) (e : G.edgeSet) :
    G.powerHypergraphEdge k e ∈ (G.powerHypergraph k).edgeSet := ⟨e, rfl⟩

/-- The `k`-power hypergraph `G.powerHypergraph k` has the same number of hyperedges as `G` has
edges. -/
theorem size_powerHypergraph (G : SimpleGraph V) (k : ℕ) :
    (G.powerHypergraph k).size = G.edgeSet.ncard := by
  rw [Hypergraph.size_def, edgeSet_powerHypergraph,
    Set.ncard_range_of_injective (G.powerHypergraphEdge_injective k), Nat.card_coe_set_eq]

/-- For `2 ≤ k`, `G.powerHypergraph k` is `k`-uniform. -/
theorem isUniform_powerHypergraph (G : SimpleGraph V) {k : ℕ} (hk : 2 ≤ k) :
    (G.powerHypergraph k).IsUniform k := by
  rintro _ ⟨e, rfl⟩
  exact ⟨G.powerHypergraphEdge_finite k e, G.ncard_powerHypergraphEdge hk e⟩

end PowerHypergraphDef

/-! ### Section 2: Graph isomorphism invariance -/

section PowerHypergraphIso

variable {V₁ V₂ : Type*}

/-- Any graph isomorphism `e : G₁ ≃g G₂` induces a hypergraph isomorphism between their `k`-power
hypergraphs `(G₁.powerHypergraph k).Iso (G₂.powerHypergraph k)`. -/
def Iso.powerHypergraphIso {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) (k : ℕ) :
    (G₁.powerHypergraph k).Iso (G₂.powerHypergraph k) :=
  let eqv : (V₁ ⊕ (G₁.edgeSet × Fin (k - 2))) ≃ (V₂ ⊕ (G₂.edgeSet × Fin (k - 2))) :=
    Equiv.sumCongr e.toEquiv (Equiv.prodCongr e.mapEdgeSet (Equiv.refl (Fin (k - 2))))
  let toEq : (G₁.powerHypergraph k).vertexSet ≃ (G₂.powerHypergraph k).vertexSet :=
    { toFun := fun ⟨x, _⟩ ↦ ⟨eqv x, Set.mem_univ _⟩
      invFun := fun ⟨y, _⟩ ↦ ⟨eqv.symm y, Set.mem_univ _⟩
      left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (eqv.symm_apply_apply x)
      right_inv := fun ⟨y, _⟩ ↦ Subtype.ext (eqv.apply_symm_apply y) }
  have htoEq : ∀ x : (G₁.powerHypergraph k).vertexSet,
      (toEq x : V₂ ⊕ (G₂.edgeSet × Fin (k - 2))) = eqv x.val := fun _ ↦ rfl
  have hmap : ∀ f : G₁.edgeSet,
      Hypergraph.mapSet toEq (G₁.powerHypergraphEdge k f) =
        G₂.powerHypergraphEdge k (e.mapEdgeSet f) := fun f ↦ by
    ext y
    rw [Hypergraph.mem_mapSet_iff]
    rcases y with v₂ | ⟨f₂, t⟩
    · simp only [mem_powerHypergraphEdge_inl_iff]
      constructor
      · rintro ⟨x, hx, hxy⟩
        rw [htoEq] at hxy
        rcases x with ⟨v₁ | p₁, _⟩
        · have hv₁ : v₁ ∈ f.val := mem_powerHypergraphEdge_inl_iff.mp hx
          have hev : e v₁ = v₂ := Sum.inl.inj hxy
          rw [← hev]
          exact Sym2.mem_map.mpr ⟨v₁, hv₁, rfl⟩
        · cases hxy
      · intro hv₂
        obtain ⟨v₁, hv₁, rfl⟩ := Sym2.mem_map.mp hv₂
        exact ⟨⟨Sum.inl v₁, Set.mem_univ _⟩, mem_powerHypergraphEdge_inl_iff.mpr hv₁, rfl⟩
    · simp only [mem_powerHypergraphEdge_inr_iff]
      constructor
      · rintro ⟨x, hx, hxy⟩
        rw [htoEq] at hxy
        rcases x with ⟨v₁ | ⟨f₁, t₁⟩, _⟩
        · cases hxy
        · have hf₁ : f₁ = f := mem_powerHypergraphEdge_inr_iff.mp hx
          have hp : (e.mapEdgeSet f₁, t₁) = (f₂, t) := Sum.inr.inj hxy
          exact (congrArg Prod.fst hp).symm.trans (congrArg e.mapEdgeSet hf₁)
      · intro hf₂
        rw [hf₂]
        exact ⟨⟨Sum.inr (f, t), Set.mem_univ _⟩, by simp, rfl⟩
  { toEquiv := toEq
    map_edgeSet' := by
      ext s
      simp only [Set.mem_image, mem_edgeSet_powerHypergraph_iff]
      constructor
      · rintro ⟨_, ⟨f, rfl⟩, rfl⟩
        exact ⟨e.mapEdgeSet f, (hmap f).symm⟩
      · rintro ⟨f₂, rfl⟩
        refine ⟨G₁.powerHypergraphEdge k (e.mapEdgeSet.symm f₂), ⟨_, rfl⟩, ?_⟩
        rw [hmap, Equiv.apply_symm_apply] }

/-- Image of an original vertex `Sum.inl v` under `(e.powerHypergraphIso k).toEquiv`. -/
theorem Iso.powerHypergraphIso_toEquiv_inl {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ≃g G₂) (k : ℕ) (v : V₁) :
    ((e.powerHypergraphIso k).toEquiv ⟨Sum.inl v, Set.mem_univ _⟩).val = Sum.inl (e v) := rfl

/-- Image of an auxiliary edge vertex `Sum.inr (f, i)` under `(e.powerHypergraphIso k).toEquiv`. -/
theorem Iso.powerHypergraphIso_toEquiv_inr {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ≃g G₂) (k : ℕ) (f : G₁.edgeSet) (i : Fin (k - 2)) :
    ((e.powerHypergraphIso k).toEquiv ⟨Sum.inr (f, i), Set.mem_univ _⟩).val =
      Sum.inr (e.mapEdgeSet f, i) := rfl

/-- Graph isomorphism invariance of complex adjacency eigenvalues of `G.powerHypergraph k`. -/
theorem Iso.isEigenvalue_powerHypergraph_iff [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (e : G₁ ≃g G₂) {k r : ℕ} (μ : ℂ) :
    Hypermatrix.IsEigenvalue (R := ℂ) ((G₁.powerHypergraph k).adjTensor r).toComplex μ ↔
      Hypermatrix.IsEigenvalue (R := ℂ) ((G₂.powerHypergraph k).adjTensor r).toComplex μ := by
  classical
  exact (e.powerHypergraphIso k).isEigenvalue_toComplex_adjTensor_iff rfl rfl μ

end PowerHypergraphIso

/-! ### Section 3: Contraction and eigenpair equations on `G.powerHypergraph k` -/

section PowerHypergraphEigenpairs

private noncomputable def powerEdgeFinset {V : Type*} (G : SimpleGraph V) (k : ℕ) (e : G.edgeSet) :
    Finset (V ⊕ (G.edgeSet × Fin (k - 2))) :=
  (G.powerHypergraphEdge_finite k e).toFinset

private lemma coe_powerEdgeFinset {V : Type*} (G : SimpleGraph V) (k : ℕ) (e : G.edgeSet) :
    (powerEdgeFinset G k e : Set (V ⊕ (G.edgeSet × Fin (k - 2)))) =
      G.powerHypergraphEdge k e :=
  Set.Finite.coe_toFinset _

private lemma mem_powerEdgeFinset_iff {V : Type*} (G : SimpleGraph V) (k : ℕ) (e : G.edgeSet)
    (v : V ⊕ (G.edgeSet × Fin (k - 2))) :
    v ∈ powerEdgeFinset G k e ↔ v ∈ G.powerHypergraphEdge k e :=
  Set.Finite.mem_toFinset _

private lemma powerEdgeFinset_mem_incEdgeFinset_inl {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} {e : G.edgeSet} {i : V} (hi : i ∈ e.val) :
    powerEdgeFinset G k e ∈ (G.powerHypergraph k).incEdgeFinset (Sum.inl i) := by
  classical
  rw [Hypergraph.mem_incEdgeFinset, coe_powerEdgeFinset]
  exact ⟨G.powerHypergraphEdge_mem_edgeSet k e,
    (mem_powerEdgeFinset_iff G k e (Sum.inl i)).mpr (mem_powerHypergraphEdge_inl_iff.mpr hi)⟩

private lemma erase_powerEdgeFinset_inl {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {k : ℕ} {i j : V} (hij : G.Adj i j) :
    (powerEdgeFinset G k ⟨s(i, j), hij⟩).erase (Sum.inl i) =
      insert (Sum.inl j)
        (Finset.univ.image (fun t : Fin (k - 2) ↦ Sum.inr (⟨s(i, j), hij⟩, t))) := by
  have hne : i ≠ j := G.ne_of_adj hij
  ext v
  simp only [Finset.mem_erase, mem_powerEdgeFinset_iff, Finset.mem_insert, Finset.mem_image,
    Finset.mem_univ, true_and]
  rcases v with w | ⟨e', t⟩
  · simp only [mem_powerHypergraphEdge_inl_iff, Sym2.mem_iff, ne_eq, Sum.inl.injEq,
      reduceCtorEq, exists_false, or_false]
    exact ⟨fun ⟨hwi, hw⟩ ↦ hw.resolve_left hwi, fun hwj ↦ ⟨hwj ▸ hne.symm, Or.inr hwj⟩⟩
  · simp only [mem_powerHypergraphEdge_inr_iff, Sum.inr.injEq, Prod.mk.injEq,
      reduceCtorEq, false_or, ne_eq, not_false_eq_true, true_and]
    exact ⟨fun he' ↦ ⟨t, he'.symm, rfl⟩, fun ⟨_, he', _⟩ ↦ he'.symm⟩

private lemma erase_powerEdgeFinset_inr {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {k : ℕ} {e : G.edgeSet} {i j : V} (he : e.val = s(i, j)) (t : Fin (k - 2)) :
    (powerEdgeFinset G k e).erase (Sum.inr (e, t)) =
      insert (Sum.inl i) (insert (Sum.inl j)
        ((Finset.univ.erase t).image (fun s : Fin (k - 2) ↦ Sum.inr (e, s)))) := by
  ext v
  simp only [Finset.mem_erase, mem_powerEdgeFinset_iff, Finset.mem_insert, Finset.mem_image,
    Finset.mem_univ, and_true]
  rcases v with w | ⟨e', s⟩
  · simp [he, Sym2.mem_iff]
  · simp only [ne_eq, Sum.inr.injEq, Prod.mk.injEq, mem_powerHypergraphEdge_inr_iff,
      reduceCtorEq, false_or]
    constructor
    · rintro ⟨hne, rfl⟩
      exact ⟨s, fun hst ↦ hne ⟨rfl, hst⟩, rfl, rfl⟩
    · rintro ⟨s', hs', he', hs_eq⟩
      subst he' hs_eq
      exact ⟨fun h ↦ hs' h.2, rfl⟩

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Contraction of the complex adjacency tensor of `G.powerHypergraph k` (`2 ≤ k`) at an original
graph vertex `Sum.inl i`:
`(𝒜(G^{(k)}) x)_{inl i} = ∑_{j ∼ i} x_{inl j} ∏_t x_{inr ({i,j}, t)}`. -/
theorem contract_toComplex_adjTensor_powerHypergraph_inl {k : ℕ} (hk : 2 ≤ k)
    (x : (V ⊕ (G.edgeSet × Fin (k - 2))) → ℂ) (i : V) :
    Hypermatrix.contract (R := ℂ) ((G.powerHypergraph k).adjTensor k).toComplex x (Sum.inl i) =
      ∑ j : V, if h : G.Adj i j then
        x (Sum.inl j) * ∏ t : Fin (k - 2), x (Sum.inr (⟨s(i, j), h⟩, t)) else 0 := by
  classical
  rw [Hypergraph.contract_toComplex_adjTensor_apply (by omega) (G.isUniform_powerHypergraph hk)]
  have hrhs : (∑ j : V, if h : G.Adj i j then
      x (Sum.inl j) * ∏ t : Fin (k - 2), x (Sum.inr (⟨s(i, j), h⟩, t)) else 0) =
      ∑ j ∈ Finset.univ.filter (G.Adj i),
        if h : G.Adj i j then
          x (Sum.inl j) * ∏ t : Fin (k - 2), x (Sum.inr (⟨s(i, j), h⟩, t)) else 0 := by
    rw [Finset.sum_subset (Finset.filter_subset _ _)]
    intro j _ hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact dite_eq_right hj
  rw [hrhs]
  symm
  refine Finset.sum_bij (fun j hj ↦ powerEdgeFinset G k
      ⟨s(i, j), (Finset.mem_filter.mp hj).2⟩)
    (fun j hj ↦ powerEdgeFinset_mem_incEdgeFinset_inl (Sym2.mem_mk_left i j))
    (fun j₁ hj₁ j₂ hj₂ heq ↦ ?_)
    (fun s hs ↦ ?_)
    (fun j hj ↦ ?_)
  · have hcoe : (powerEdgeFinset G k ⟨s(i, j₁), (Finset.mem_filter.mp hj₁).2⟩ :
          Set (V ⊕ (G.edgeSet × Fin (k - 2)))) =
        (powerEdgeFinset G k ⟨s(i, j₂), (Finset.mem_filter.mp hj₂).2⟩ :
          Set (V ⊕ (G.edgeSet × Fin (k - 2)))) :=
      Finset.coe_inj.mpr heq
    rw [coe_powerEdgeFinset, coe_powerEdgeFinset] at hcoe
    have he := G.powerHypergraphEdge_injective k hcoe
    have hs12 : s(i, j₁) = s(i, j₂) := congrArg Subtype.val he
    rw [Sym2.eq_iff] at hs12
    rcases hs12 with ⟨_, h⟩ | ⟨_, h⟩
    · exact h
    · exact absurd h.symm (G.ne_of_adj (Finset.mem_filter.mp hj₁).2)
  · rw [Hypergraph.mem_incEdgeFinset, mem_edgeSet_powerHypergraph_iff] at hs
    rcases hs with ⟨⟨e, he⟩, his⟩
    have his' : Sum.inl i ∈ (s : Set (V ⊕ (G.edgeSet × Fin (k - 2)))) := Finset.mem_coe.mpr his
    rw [← he] at his'
    have hie : i ∈ e.val := mem_powerHypergraphEdge_inl_iff.mp his'
    let j : V := Sym2.Mem.other hie
    have hs_eq : s(i, j) = e.val := Sym2.other_spec hie
    have hadj : G.Adj i j := by
      change s(i, j) ∈ G.edgeSet
      rw [hs_eq]
      exact e.property
    refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hadj⟩, ?_⟩
    apply Finset.coe_injective
    rw [coe_powerEdgeFinset, show (⟨s(i, j), hadj⟩ : G.edgeSet) = e from Subtype.ext hs_eq, he]
  · have hadj : G.Adj i j := (Finset.mem_filter.mp hj).2
    rw [dite_eq_left hadj]
    have herase := erase_powerEdgeFinset_inl (G := G) (k := k) hadj
    have hnotmem : Sum.inl j ∉
        Finset.univ.image (fun t : Fin (k - 2) ↦
          (Sum.inr (⟨s(i, j), hadj⟩, t) : V ⊕ (G.edgeSet × Fin (k - 2)))) := by
      simp
    have hinj : ∀ a ∈ (Finset.univ : Finset (Fin (k - 2))),
        ∀ b ∈ (Finset.univ : Finset (Fin (k - 2))),
          (Sum.inr (⟨s(i, j), hadj⟩, a) : V ⊕ (G.edgeSet × Fin (k - 2))) =
            Sum.inr (⟨s(i, j), hadj⟩, b) → a = b := fun _ _ _ _ h ↦
      (Prod.ext_iff.mp (Sum.inr.inj h)).2
    have hprod : ∏ v ∈ (powerEdgeFinset G k ⟨s(i, j), hadj⟩).erase (Sum.inl i), x v =
        x (Sum.inl j) * ∏ t : Fin (k - 2), x (Sum.inr (⟨s(i, j), hadj⟩, t)) := by
      rw [herase, Finset.prod_insert hnotmem, Finset.prod_image hinj]
    exact hprod.symm

/-- Contraction of the complex adjacency tensor of `G.powerHypergraph k` (`2 ≤ k`) at an auxiliary
edge vertex `Sum.inr (e, t)` when `e.1 = s(i, j)`:
`(𝒜(G^{(k)}) x)_{inr (e, t)} = x_{inl i} x_{inl j} ∏_{s ≠ t} x_{inr (e, s)}`. -/
theorem contract_toComplex_adjTensor_powerHypergraph_inr_of_eq {k : ℕ} (hk : 2 ≤ k)
    (x : (V ⊕ (G.edgeSet × Fin (k - 2))) → ℂ) {e : G.edgeSet} {i j : V}
    (he : e.val = s(i, j)) (t : Fin (k - 2)) :
    Hypermatrix.contract (R := ℂ) ((G.powerHypergraph k).adjTensor k).toComplex x
        (Sum.inr (e, t)) =
      x (Sum.inl i) * x (Sum.inl j) * ∏ s ∈ Finset.univ.erase t, x (Sum.inr (e, s)) := by
  classical
  rw [Hypergraph.contract_toComplex_adjTensor_apply (by omega) (G.isUniform_powerHypergraph hk)]
  have hmem : powerEdgeFinset G k e ∈ (G.powerHypergraph k).incEdgeFinset (Sum.inr (e, t)) := by
    rw [Hypergraph.mem_incEdgeFinset, coe_powerEdgeFinset]
    exact ⟨G.powerHypergraphEdge_mem_edgeSet k e,
      (mem_powerEdgeFinset_iff G k e (Sum.inr (e, t))).mpr (by simp)⟩
  rw [Finset.sum_eq_single (powerEdgeFinset G k e)]
  · have hadj : G.Adj i j := by
      change s(i, j) ∈ G.edgeSet
      rw [← he]
      exact e.property
    have hne_ij : Sum.inl i ≠ (Sum.inl j : V ⊕ (G.edgeSet × Fin (k - 2))) :=
      fun h ↦ G.ne_of_adj hadj (Sum.inl.inj h)
    have hnot_i : Sum.inl i ∉
        insert (Sum.inl j) ((Finset.univ.erase t).image
          (fun s : Fin (k - 2) ↦ (Sum.inr (e, s) : V ⊕ (G.edgeSet × Fin (k - 2))))) := by
      simp [hne_ij]
    have hnot_j : Sum.inl j ∉ (Finset.univ.erase t).image
        (fun s : Fin (k - 2) ↦ (Sum.inr (e, s) : V ⊕ (G.edgeSet × Fin (k - 2)))) := by
      simp
    have hinj : ∀ a ∈ Finset.univ.erase t, ∀ b ∈ Finset.univ.erase t,
        (Sum.inr (e, a) : V ⊕ (G.edgeSet × Fin (k - 2))) = Sum.inr (e, b) → a = b :=
      fun _ _ _ _ h ↦ (Prod.ext_iff.mp (Sum.inr.inj h)).2
    rw [erase_powerEdgeFinset_inr he t, Finset.prod_insert hnot_i, Finset.prod_insert hnot_j,
      Finset.prod_image hinj, mul_assoc]
  · intro f hf hne
    exfalso
    rw [Hypergraph.mem_incEdgeFinset, mem_edgeSet_powerHypergraph_iff] at hf
    rcases hf with ⟨⟨e', he'⟩, hmem_f⟩
    have hmem_f' : Sum.inr (e, t) ∈ (f : Set (V ⊕ (G.edgeSet × Fin (k - 2)))) :=
      Finset.mem_coe.mpr hmem_f
    rw [← he'] at hmem_f'
    have he_eq : e = e' := mem_powerHypergraphEdge_inr_iff.mp hmem_f'
    apply hne
    apply Finset.coe_injective
    rw [coe_powerEdgeFinset, ← he', he_eq]
  · exact fun hnot ↦ (hnot hmem).elim

/-- **Eigenpair equation characterization for `G.powerHypergraph k` (`2 ≤ k`)**: `(lam, x)` is a
complex adjacency eigenpair of `G.powerHypergraph k` if and only if `x ≠ 0` and `(lam, x)` solves
the vertex equations and the edge-auxiliary equations. -/
theorem powerHypergraph_isEigenvector_iff {k : ℕ} (hk : 2 ≤ k) (lam : ℂ)
    (x : (V ⊕ (G.edgeSet × Fin (k - 2))) → ℂ) :
    Hypermatrix.IsEigenvector (R := ℂ) ((G.powerHypergraph k).adjTensor k).toComplex lam x ↔
      x ≠ 0 ∧
      (∀ i : V, lam * x (Sum.inl i) ^ (k - 1) =
        ∑ j : V, if h : G.Adj i j then
          x (Sum.inl j) * ∏ t : Fin (k - 2), x (Sum.inr (⟨s(i, j), h⟩, t)) else 0) ∧
      (∀ (e : G.edgeSet) (i j : V), e.val = s(i, j) → ∀ t : Fin (k - 2),
        lam * x (Sum.inr (e, t)) ^ (k - 1) =
          x (Sum.inl i) * x (Sum.inl j) * ∏ s ∈ Finset.univ.erase t, x (Sum.inr (e, s))) := by
  classical
  rw [Hypermatrix.isEigenvector_iff, funext_iff, Sum.forall]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨hinl, hinr⟩
    refine ⟨fun i ↦ ?_, fun e i j he t ↦ ?_⟩
    · have hi := (hinl i).symm
      rw [contract_toComplex_adjTensor_powerHypergraph_inl hk x i] at hi
      simpa [Hypermatrix.powVec_apply] using hi
    · have ht := (hinr (e, t)).symm
      rw [contract_toComplex_adjTensor_powerHypergraph_inr_of_eq hk x he t] at ht
      simpa [Hypermatrix.powVec_apply] using ht
  · rintro ⟨hinl, hinr⟩
    refine ⟨fun i ↦ ?_, fun ⟨e, t⟩ ↦ ?_⟩
    · rw [contract_toComplex_adjTensor_powerHypergraph_inl hk x i]
      simpa [Hypermatrix.powVec_apply] using (hinl i).symm
    · rcases e with ⟨e₀, he₀⟩
      induction e₀ using Sym2.ind with
      | _ i j =>
        rw [contract_toComplex_adjTensor_powerHypergraph_inr_of_eq hk x rfl t]
        simpa [Hypermatrix.powVec_apply] using (hinr ⟨s(i, j), he₀⟩ i j rfl t).symm

end PowerHypergraphEigenpairs

/-! ### Section 4: Concrete finite witnesses on `K₂` -/

section PowerHypergraphWitnesses

/-- The `3`-power hypergraph of `K₂ := (⊤ : SimpleGraph (Fin 2))` is `3`-uniform. -/
theorem isUniform_powerHypergraph_top_fin_two :
    ((⊤ : SimpleGraph (Fin 2)).powerHypergraph 3).IsUniform 3 :=
  (⊤ : SimpleGraph (Fin 2)).isUniform_powerHypergraph (by decide)

/-- The `3`-power hypergraph of `K₂` has size `1`. -/
theorem size_powerHypergraph_top_fin_two :
    ((⊤ : SimpleGraph (Fin 2)).powerHypergraph 3).size = 1 := by
  rw [size_powerHypergraph]
  have hedge : (⊤ : SimpleGraph (Fin 2)).edgeSet = {s((0 : Fin 2), 1)} := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      fin_cases a <;> fin_cases b <;> simp [Sym2.eq_swap]
  rw [hedge, Set.ncard_singleton]

/-- The `3`-power hypergraph of `K₂` admits `0` as a complex adjacency eigenvalue. -/
theorem zero_isEigenvalue_powerHypergraph_top_fin_two :
    Hypermatrix.IsEigenvalue (R := ℂ)
      (((⊤ : SimpleGraph (Fin 2)).powerHypergraph 3).adjTensor 3).toComplex 0 :=
  Hypergraph.zero_isEigenvalue_toComplex_adjTensor (by decide)
    isUniform_powerHypergraph_top_fin_two

/-- The `3`-power hypergraph of `K₂` admits `1` as a complex adjacency eigenvalue (witnessed by the
all-ones vector). -/
theorem one_isEigenvalue_powerHypergraph_top_fin_two :
    Hypermatrix.IsEigenvalue (R := ℂ)
      (((⊤ : SimpleGraph (Fin 2)).powerHypergraph 3).adjTensor 3).toComplex 1 := by
  refine ⟨fun _ ↦ 1, (powerHypergraph_isEigenvector_iff (by decide) 1 _).mpr ?_⟩
  refine ⟨fun h0 ↦ one_ne_zero (congrFun h0 (Sum.inl 0)), fun i ↦ ?_, fun e i j he t ↦ ?_⟩
  · fin_cases i <;> simp [Fin.sum_univ_two]
  · simp

/-- The `3`-power hypergraph of `K₂` does not admit `2` as a complex adjacency eigenvalue. -/
theorem not_two_isEigenvalue_powerHypergraph_top_fin_two :
    ¬ Hypermatrix.IsEigenvalue (R := ℂ)
      (((⊤ : SimpleGraph (Fin 2)).powerHypergraph 3).adjTensor 3).toComplex 2 := by
  rintro ⟨x, hx⟩
  rw [powerHypergraph_isEigenvector_iff (by decide)] at hx
  rcases hx with ⟨hx_ne, hinl, hinr⟩
  let e₀ : (⊤ : SimpleGraph (Fin 2)).edgeSet := ⟨s(0, 1), by decide⟩
  let a : ℂ := x (Sum.inl 0)
  let b : ℂ := x (Sum.inl 1)
  let c : ℂ := x (Sum.inr (e₀, 0))
  have h0 : 2 * a ^ 2 = b * c := by
    have h := hinl 0
    simp only [Fin.sum_univ_two, top_adj, ne_eq, not_true_eq_false, ↓reduceDIte,
      Fin.isValue, Fin.reduceEq, not_false_eq_true, zero_add] at h
    simpa [a, b, c, e₀] using h
  have h1 : 2 * b ^ 2 = a * c := by
    have h := hinl 1
    simp only [Fin.sum_univ_two, top_adj, ne_eq, Fin.isValue, Fin.reduceEq,
      not_false_eq_true, ↓reduceDIte, not_true_eq_false, add_zero] at h
    have he_eq : (⟨s((1 : Fin 2), 0), by decide⟩ : (⊤ : SimpleGraph (Fin 2)).edgeSet) = e₀ :=
      Subtype.ext Sym2.eq_swap
    simpa [a, b, c, he_eq] using h
  have h2 : 2 * c ^ 2 = a * b := by
    have h := hinr e₀ 0 1 rfl 0
    have herase : (Finset.univ.erase (0 : Fin 1) : Finset (Fin 1)) = ∅ := by decide
    simpa [a, b, c, herase] using h
  have h8 : 8 * (a * b * c) ^ 2 = (a * b * c) ^ 2 := by
    calc 8 * (a * b * c) ^ 2
        = (2 * a ^ 2) * (2 * b ^ 2) * (2 * c ^ 2) := by ring
      _ = (b * c) * (a * c) * (a * b) := by rw [h0, h1, h2]
      _ = (a * b * c) ^ 2 := by ring
  have h7 : 7 * (a * b * c) ^ 2 = 0 := by linear_combination h8
  have habc : a * b * c = 0 :=
    eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h7).resolve_left (by norm_num))
  have ha : a = 0 := by
    have hcube : 2 * a ^ 3 = 0 := by linear_combination a * h0 + habc
    exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hcube).resolve_left (by norm_num))
  have hb : b = 0 := by
    have hcube : 2 * b ^ 3 = 0 := by linear_combination b * h1 + habc
    exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hcube).resolve_left (by norm_num))
  have hc : c = 0 := by
    have hcube : 2 * c ^ 3 = 0 := by linear_combination c * h2 + habc
    exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hcube).resolve_left (by norm_num))
  apply hx_ne
  funext v
  rcases v with i | ⟨e, t⟩
  · fin_cases i <;> [exact ha; exact hb]
  · have he_eq : e = e₀ := by
      rcases e with ⟨e₁, he₁⟩
      induction e₁ using Sym2.ind with
      | _ u w =>
        fin_cases u <;> fin_cases w
        · simp at he₁
        · exact rfl
        · exact Subtype.ext Sym2.eq_swap
        · simp at he₁
    fin_cases t
    simpa [he_eq] using hc

end PowerHypergraphWitnesses

end SimpleGraph
