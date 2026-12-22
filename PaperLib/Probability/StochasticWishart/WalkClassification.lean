module

public import PaperLib.Probability.StochasticWishart.BipartiteWalk

/-!
# Walk Families, Edge-Sharing Components, Euler Bounds, and Tree–Unicyclic Classification

Finite families of bipartite closed walks, edge-sharing connectivity and components,
Euler-characteristic vertex bounds for edge-connected walk clusters, excess multiplicity control
above `4`, and the mutually exclusive tree--unicyclic classification for critical pairs.

## Main declarations

- `ProbabilityTheory.unionVertexFinset`, `ProbabilityTheory.unionEdgeFinset`,
  `ProbabilityTheory.totalEdgeMult`: vertex support, edge support, and total multiplicity across
  a finite walk family `S`.
- `ProbabilityTheory.edgeSharingRel`, `ProbabilityTheory.IsEdgeConnectedFamily`,
  `ProbabilityTheory.IsEdgeSharingComponent`, `ProbabilityTheory.edgeSharingComponent`:
  edge-sharing relation and maximal edge-sharing components.
- `ProbabilityTheory.IsTreePair`, `ProbabilityTheory.IsUnicyclicPairAt`,
  `ProbabilityTheory.IsUnicyclicPair`: mutually exclusive pair classes at `|V_S| = p₁ + p₂`.
- `ProbabilityTheory.IsEdgeConnectedFamily.card_unionVertexFinset_le_add_one`,
  `card_unionVertexFinset_le`, `card_unionVertexFinset_lt`: Euler-characteristic vertex bounds
  for `|S| ≥ 1`, `|S| ≥ 2`, and `|S| ≥ 3`.
- `ProbabilityTheory.IsEdgeConnectedFamily.sum_totalEdgeMult_sub_four_le`: excess multiplicity
  bound above `4` in terms of `∑ p_i - |V_S|`.
- `ProbabilityTheory.tree_or_unicyclic_of_pair`,
  `ProbabilityTheory.IsEdgeConnectedFamily.tree_or_unicyclic_of_card_pair`: tree--unicyclic
  pair classification for critical two-walk components.

## References

* Jeffrey Kuan, Zhengye Zhou, *Three-dimensional Gaussian fluctuations of spectra of overlapping
  stochastic Wishart matrices*, arXiv:2112.13728 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace ProbabilityTheory

open SimpleGraph

section WalkFamilies

variable {R C ι : Type*}

/-- Union of vertex supports of a family of bipartite closed walks indexed by `S : Finset ι`. -/
def unionVertexFinset [DecidableEq R] [DecidableEq C] {p : ι → ℕ}
    (w : ∀ i, BipartiteClosedWalk R C (p i)) (S : Finset ι) : Finset (R ⊕ C) :=
  S.biUnion fun i ↦ (w i).vertexFinset

lemma unionVertexFinset_def [DecidableEq R] [DecidableEq C] {p : ι → ℕ}
    (w : ∀ i, BipartiteClosedWalk R C (p i)) (S : Finset ι) :
    unionVertexFinset w S = S.biUnion fun i ↦ (w i).vertexFinset := rfl

@[simp, grind =]
lemma mem_unionVertexFinset [DecidableEq R] [DecidableEq C] {p : ι → ℕ}
    (w : ∀ i, BipartiteClosedWalk R C (p i)) (S : Finset ι) (v : R ⊕ C) :
    v ∈ unionVertexFinset w S ↔ ∃ i ∈ S, v ∈ (w i).vertexFinset := by simp [unionVertexFinset]

lemma vertexFinset_subset_unionVertexFinset [DecidableEq R] [DecidableEq C] {p : ι → ℕ}
    (w : ∀ i, BipartiteClosedWalk R C (p i)) {S : Finset ι} {i : ι} (hi : i ∈ S) :
    (w i).vertexFinset ⊆ unionVertexFinset w S :=
  Finset.subset_biUnion_of_mem (u := fun i ↦ (w i).vertexFinset) hi

/-- Union of bipartite edge supports of a family of closed walks indexed by `S : Finset ι`. -/
def unionEdgeFinset [DecidableEq R] [DecidableEq C] {p : ι → ℕ}
    (w : ∀ i, BipartiteClosedWalk R C (p i)) (S : Finset ι) : Finset (R × C) :=
  S.biUnion fun i ↦ (w i).edgeFinset

lemma unionEdgeFinset_def [DecidableEq R] [DecidableEq C] {p : ι → ℕ}
    (w : ∀ i, BipartiteClosedWalk R C (p i)) (S : Finset ι) :
    unionEdgeFinset w S = S.biUnion fun i ↦ (w i).edgeFinset := rfl

@[simp, grind =]
lemma mem_unionEdgeFinset [DecidableEq R] [DecidableEq C] {p : ι → ℕ}
    (w : ∀ i, BipartiteClosedWalk R C (p i)) (S : Finset ι) (e : R × C) :
    e ∈ unionEdgeFinset w S ↔ ∃ i ∈ S, e ∈ (w i).edgeFinset := by simp [unionEdgeFinset]

lemma edgeFinset_subset_unionEdgeFinset [DecidableEq R] [DecidableEq C] {p : ι → ℕ}
    (w : ∀ i, BipartiteClosedWalk R C (p i)) {S : Finset ι} {i : ι} (hi : i ∈ S) :
    (w i).edgeFinset ⊆ unionEdgeFinset w S :=
  Finset.subset_biUnion_of_mem (u := fun i ↦ (w i).edgeFinset) hi

/-- Endpoints of `unionEdgeFinset w S` coincide with `unionVertexFinset w S`. -/
lemma edgeEndpoints_unionEdgeFinset [DecidableEq R] [DecidableEq C] {p : ι → ℕ}
    (w : ∀ i, BipartiteClosedWalk R C (p i)) (S : Finset ι) :
    edgeEndpoints (unionEdgeFinset w S) = unionVertexFinset w S := by
  rw [unionEdgeFinset_def, edgeEndpoints_biUnion]
  exact Finset.biUnion_congr rfl fun i _ ↦ edgeEndpoints_edgeFinset (w i)

/-- Total multiplicity of bipartite edge `e : R × C` across the walk family indexed by `S`. -/
def totalEdgeMult [DecidableEq R] [DecidableEq C] {p : ι → ℕ}
    (w : ∀ i, BipartiteClosedWalk R C (p i)) (S : Finset ι) (e : R × C) : ℕ :=
  ∑ i ∈ S, (w i).edgeMult e

lemma totalEdgeMult_def [DecidableEq R] [DecidableEq C] {p : ι → ℕ}
    (w : ∀ i, BipartiteClosedWalk R C (p i)) (S : Finset ι) (e : R × C) :
    totalEdgeMult w S e = ∑ i ∈ S, (w i).edgeMult e := rfl

@[simp, grind =]
lemma totalEdgeMult_apply [DecidableEq R] [DecidableEq C] {p : ι → ℕ}
    (w : ∀ i, BipartiteClosedWalk R C (p i)) (S : Finset ι) (e : R × C) :
    totalEdgeMult w S e = ∑ i ∈ S, (w i).edgeMult e := rfl

lemma mem_unionEdgeFinset_iff_pos [DecidableEq R] [DecidableEq C] {p : ι → ℕ}
    (w : ∀ i, BipartiteClosedWalk R C (p i)) (S : Finset ι) (e : R × C) :
    e ∈ unionEdgeFinset w S ↔ 0 < totalEdgeMult w S e := by
  simp only [mem_unionEdgeFinset, BipartiteClosedWalk.mem_edgeFinset, totalEdgeMult_def]
  exact Finset.sum_pos_iff.symm

/-- Total edge multiplicity summed over `unionEdgeFinset w S` equals `2 * ∑ i ∈ S, p i`. -/
lemma sum_totalEdgeMult_eq [DecidableEq R] [DecidableEq C] {p : ι → ℕ}
    (w : ∀ i, BipartiteClosedWalk R C (p i)) (S : Finset ι) :
    ∑ e ∈ unionEdgeFinset w S, totalEdgeMult w S e = 2 * ∑ i ∈ S, p i := by
  simp_rw [totalEdgeMult_def]; rw [Finset.sum_comm]
  have hpart : ∀ i ∈ S, ∑ e ∈ unionEdgeFinset w S, (w i).edgeMult e = 2 * p i := fun i hi ↦ by
    rw [← Finset.sum_subset (edgeFinset_subset_unionEdgeFinset w hi)]
    · exact (w i).sum_edgeMult_eq
    · intro e _ he; exact ((w i).edgeMult_eq_zero_iff_notMem e).mpr he
  rw [Finset.sum_congr rfl hpart, Finset.mul_sum]

/-- Edge-sharing relation on walk indices: `w i` and `w j` share at least one bipartite edge. -/
def edgeSharingRel [DecidableEq R] [DecidableEq C] {p : ι → ℕ}
    (w : ∀ i, BipartiteClosedWalk R C (p i)) (i j : ι) : Prop :=
  ¬ Disjoint (w i).edgeFinset (w j).edgeFinset

lemma edgeSharingRel_def [DecidableEq R] [DecidableEq C] {p : ι → ℕ}
    (w : ∀ i, BipartiteClosedWalk R C (p i)) (i j : ι) :
    edgeSharingRel w i j ↔ ¬ Disjoint (w i).edgeFinset (w j).edgeFinset := Iff.rfl

lemma edgeSharingRel_iff [DecidableEq R] [DecidableEq C] {p : ι → ℕ}
    (w : ∀ i, BipartiteClosedWalk R C (p i)) (i j : ι) :
    edgeSharingRel w i j ↔ ∃ e, e ∈ (w i).edgeFinset ∧ e ∈ (w j).edgeFinset := by
  rw [edgeSharingRel_def, Finset.not_disjoint_iff]

lemma edgeSharingRel_symm [DecidableEq R] [DecidableEq C] {p : ι → ℕ}
    (w : ∀ i, BipartiteClosedWalk R C (p i)) {i j : ι} :
    edgeSharingRel w i j → edgeSharingRel w j i := by
  simp only [edgeSharingRel_def, disjoint_comm, imp_self]

/-- `S : Finset ι` is an **edge-connected walk family** if no nontrivial bipartition of `S`
separates edge-disjoint subfamilies. -/
def IsEdgeConnectedFamily [DecidableEq ι] [DecidableEq R] [DecidableEq C] {p : ι → ℕ}
    (w : ∀ i, BipartiteClosedWalk R C (p i)) (S : Finset ι) : Prop :=
  ∀ T ⊆ S, T.Nonempty → (S \ T).Nonempty → ∃ i ∈ T, ∃ j ∈ S \ T, edgeSharingRel w i j

lemma isEdgeConnectedFamily_def [DecidableEq ι] [DecidableEq R] [DecidableEq C] {p : ι → ℕ}
    (w : ∀ i, BipartiteClosedWalk R C (p i)) (S : Finset ι) :
    IsEdgeConnectedFamily w S ↔
      ∀ T ⊆ S, T.Nonempty → (S \ T).Nonempty → ∃ i ∈ T, ∃ j ∈ S \ T, edgeSharingRel w i j :=
  Iff.rfl

lemma isEdgeConnectedFamily_pair_iff [DecidableEq ι] [DecidableEq R] [DecidableEq C]
    {p : ι → ℕ} (w : ∀ i, BipartiteClosedWalk R C (p i)) {i j : ι} (hij : i ≠ j) :
    IsEdgeConnectedFamily w {i, j} ↔ edgeSharingRel w i j := by
  constructor
  · intro h
    rcases h {i} (by simp) ⟨i, Finset.mem_singleton_self i⟩
      ⟨j, Finset.mem_sdiff.mpr ⟨by simp, by simp [hij.symm]⟩⟩ with ⟨a, ha, b, hb, hrel⟩
    have hai : a = i := Finset.mem_singleton.mp ha
    have hbj : b = j := by
      rcases Finset.mem_sdiff.mp hb with ⟨hb1, hb2⟩
      rcases Finset.mem_insert.mp hb1 with hbi | hbj
      · exact absurd hbi (by simpa using hb2)
      · exact Finset.mem_singleton.mp hbj
    simpa [hai, hbj] using hrel
  · intro hrel T hTS hT hST
    rcases hT with ⟨a, ha⟩; rcases hST with ⟨b, hb⟩
    rcases Finset.mem_sdiff.mp hb with ⟨hb1, hb2⟩
    rcases Finset.mem_insert.mp (hTS ha) with hai | haj <;>
      rcases Finset.mem_insert.mp hb1 with hbi | hbj
    · exact absurd ((hbi.trans hai.symm) ▸ ha) hb2
    · exact ⟨a, ha, b, hb, by simpa [hai, Finset.mem_singleton.mp hbj] using hrel⟩
    · exact ⟨a, ha, b, hb,
        by simpa [Finset.mem_singleton.mp haj, hbi] using edgeSharingRel_symm w hrel⟩
    · have haj' := Finset.mem_singleton.mp haj
      have hbj' := Finset.mem_singleton.mp hbj
      exact absurd ((hbj'.trans haj'.symm) ▸ ha) hb2

/-- Connectedness of the induced bipartite edge graph on `unionVertexFinset w S` for a nonempty
edge-connected family of positive-length walks. -/
lemma IsEdgeConnectedFamily.connected_induce_bipartiteEdgeGraph
    [DecidableEq ι] [DecidableEq R] [DecidableEq C]
    {p : ι → ℕ} {w : ∀ i, BipartiteClosedWalk R C (p i)} {S : Finset ι}
    (hS : S.Nonempty) (hp : ∀ i ∈ S, 0 < p i) (hconn : IsEdgeConnectedFamily w S) :
    ((bipartiteEdgeGraph (unionEdgeFinset w S)).induce
      (unionVertexFinset w S : Set (R ⊕ C))).Connected := by
  rcases hS with ⟨i₀, hi₀⟩
  let v₀ : R ⊕ C := Sum.inr ((w i₀).col ⟨0, hp i₀ hi₀⟩)
  have hv₀ : v₀ ∈ unionVertexFinset w S :=
    (mem_unionVertexFinset w S v₀).mpr ⟨i₀, hi₀, (w i₀).inr_mem_vertexFinset ⟨0, hp i₀ hi₀⟩⟩
  let T : Finset ι := by
    classical
    exact S.filter fun i ↦
      ∃ v ∈ (w i).vertexFinset, (bipartiteEdgeGraph (unionEdgeFinset w S)).Reachable v₀ v
  have hi₀T : i₀ ∈ T := by
    classical
    exact Finset.mem_filter.mpr
      ⟨hi₀, v₀, (w i₀).inr_mem_vertexFinset ⟨0, hp i₀ hi₀⟩, Reachable.rfl⟩
  have hTS : T ⊆ S := by classical exact Finset.filter_subset _ S
  have hTeq : T = S := by
    classical
    by_contra hne
    have hdiff : (S \ T).Nonempty := Finset.ne_empty_iff_nonempty.mp fun h ↦
      hne (Finset.Subset.antisymm hTS (Finset.sdiff_eq_empty_iff_subset.mp h))
    rcases hconn T hTS ⟨i₀, hi₀T⟩ hdiff with ⟨i, hiT, j, hjST, hshare⟩
    rcases (edgeSharingRel_iff w i j).mp hshare with ⟨e, hei, hej⟩
    rcases Finset.mem_filter.mp hiT with ⟨hiS, u, hu, hru⟩
    have hu_e := (w i).reachable_of_mem_vertexFinset (hp i hiS)
      (edgeFinset_subset_unionEdgeFinset w hiS) hu
      (BipartiteClosedWalk.inl_mem_vertexFinset_of_mem_edgeFinset hei)
    exact (Finset.mem_sdiff.mp hjST).2 (Finset.mem_filter.mpr
      ⟨(Finset.mem_sdiff.mp hjST).1, Sum.inl e.1,
        BipartiteClosedWalk.inl_mem_vertexFinset_of_mem_edgeFinset hej, hru.trans hu_e⟩)
  have hreach_all : ∀ v ∈ unionVertexFinset w S,
      (bipartiteEdgeGraph (unionEdgeFinset w S)).Reachable v₀ v := by
    classical
    intro v hv
    rcases (mem_unionVertexFinset w S v).mp hv with ⟨i, hiS, hvi⟩
    rcases Finset.mem_filter.mp (hTeq ▸ hiS : i ∈ T) with ⟨_, u, hu, hru⟩
    exact hru.trans ((w i).reachable_of_mem_vertexFinset (hp i hiS)
      (edgeFinset_subset_unionEdgeFinset w hiS) hu hvi)
  exact { preconnected := fun u v ↦ by
            rw [reachable_induce_bipartiteEdgeGraph_iff (by rw [edgeEndpoints_unionEdgeFinset])]
            exact (hreach_all u.val u.property).symm.trans (hreach_all v.val v.property)
          nonempty := ⟨⟨v₀, hv₀⟩⟩ }

/-- `S ⊆ U` is an **edge-sharing component** of `U` if `S` is nonempty, edge-connected, and
edge-disjoint from `U \ S`. -/
def IsEdgeSharingComponent [DecidableEq ι] [DecidableEq R] [DecidableEq C] {p : ι → ℕ}
    (w : ∀ i, BipartiteClosedWalk R C (p i)) (U S : Finset ι) : Prop :=
  S ⊆ U ∧ S.Nonempty ∧ IsEdgeConnectedFamily w S ∧
    ∀ i ∈ S, ∀ j ∈ U \ S, ¬ edgeSharingRel w i j

lemma isEdgeSharingComponent_def [DecidableEq ι] [DecidableEq R] [DecidableEq C] {p : ι → ℕ}
    (w : ∀ i, BipartiteClosedWalk R C (p i)) (U S : Finset ι) :
    IsEdgeSharingComponent w U S ↔
      S ⊆ U ∧ S.Nonempty ∧ IsEdgeConnectedFamily w S ∧
        ∀ i ∈ S, ∀ j ∈ U \ S, ¬ edgeSharingRel w i j := Iff.rfl

lemma IsEdgeSharingComponent.isEdgeConnectedFamily [DecidableEq ι] [DecidableEq R] [DecidableEq C]
    {p : ι → ℕ} {w : ∀ i, BipartiteClosedWalk R C (p i)} {U S : Finset ι}
    (h : IsEdgeSharingComponent w U S) : IsEdgeConnectedFamily w S := h.2.2.1

/-- The maximal edge-sharing component of `i` in `U`, defined by reflexive-transitive closure
of `edgeSharingRel` restricted to `U`. -/
noncomputable def edgeSharingComponent [DecidableEq R] [DecidableEq C] {p : ι → ℕ}
    (w : ∀ i, BipartiteClosedWalk R C (p i)) (U : Finset ι) (i : ι) : Finset ι := by
  classical
  exact U.filter fun j ↦
    Relation.ReflTransGen (fun a b ↦ a ∈ U ∧ b ∈ U ∧ edgeSharingRel w a b) i j

lemma mem_edgeSharingComponent [DecidableEq R] [DecidableEq C] {p : ι → ℕ}
    (w : ∀ i, BipartiteClosedWalk R C (p i)) {U : Finset ι} {i j : ι} :
    j ∈ edgeSharingComponent w U i ↔
      j ∈ U ∧ Relation.ReflTransGen (fun a b ↦ a ∈ U ∧ b ∈ U ∧ edgeSharingRel w a b) i j := by
  classical
  simp [edgeSharingComponent]

/-- For `i ∈ U`, `edgeSharingComponent w U i` is an edge-sharing component of `U`. -/
lemma isEdgeSharingComponent_edgeSharingComponent [DecidableEq ι] [DecidableEq R] [DecidableEq C]
    {p : ι → ℕ} (w : ∀ i, BipartiteClosedWalk R C (p i)) {U : Finset ι} {i : ι} (hi : i ∈ U) :
    IsEdgeSharingComponent w U (edgeSharingComponent w U i) := by
  let Rrel : ι → ι → Prop := fun a b ↦ a ∈ U ∧ b ∈ U ∧ edgeSharingRel w a b
  have hRsymm : ∀ {a b}, Rrel a b → Rrel b a :=
    fun ⟨ha, hb, h⟩ ↦ ⟨hb, ha, edgeSharingRel_symm w h⟩
  have hsub : edgeSharingComponent w U i ⊆ U := fun j hj ↦ ((mem_edgeSharingComponent w).mp hj).1
  have hne : (edgeSharingComponent w U i).Nonempty :=
    ⟨i, (mem_edgeSharingComponent w).mpr ⟨hi, Relation.ReflTransGen.refl⟩⟩
  have hdisj : ∀ a ∈ edgeSharingComponent w U i, ∀ b ∈ U \ edgeSharingComponent w U i,
      ¬ edgeSharingRel w a b := by
    intro a ha b hb hab
    rcases (mem_edgeSharingComponent w).mp ha with ⟨haU, hra⟩
    have hb' := Finset.mem_sdiff.mp hb
    exact hb'.2 ((mem_edgeSharingComponent w).mpr ⟨hb'.1, hra.tail ⟨haU, hb'.1, hab⟩⟩)
  refine ⟨hsub, hne, ?_, hdisj⟩
  intro T hT hTne hST
  by_contra hno
  push Not at hno
  have havoid : ∀ {a b}, a ∈ T → Rrel a b → b ∈ T := by
    intro a b haT ⟨_, hbU, hab⟩
    have haC := hT haT
    have hbC : b ∈ edgeSharingComponent w U i := (mem_edgeSharingComponent w).mpr
      ⟨hbU, ((mem_edgeSharingComponent w).mp haC).2.tail ⟨hsub haC, hbU, hab⟩⟩
    by_contra hbT
    exact hno a haT b (Finset.mem_sdiff.mpr ⟨hbC, hbT⟩) hab
  have hclosed : ∀ {a b}, a ∈ T → Relation.ReflTransGen Rrel a b → b ∈ T := by
    intro a b haT hr
    induction hr with | refl => exact haT | tail _ hstep ih => exact havoid ih hstep
  have hai : ∀ {a b}, Relation.ReflTransGen Rrel a b → Relation.ReflTransGen Rrel b a := by
    intro a b hr
    induction hr with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih => exact (Relation.ReflTransGen.single (hRsymm hstep)).trans ih
  rcases hTne with ⟨a, haT⟩
  have hiT : i ∈ T := hclosed haT (hai ((mem_edgeSharingComponent w).mp (hT haT)).2)
  rcases hST with ⟨b, hb⟩
  exact (Finset.mem_sdiff.mp hb).2
    (hclosed hiT ((mem_edgeSharingComponent w).mp (Finset.mem_sdiff.mp hb).1).2)

end WalkFamilies

section EulerClassification

variable {R C ι : Type*}

/-- Two bipartite closed walks `w₁, w₂` form a **tree pair** if their union graph is a tree on
`p₁ + p₂` vertices and `p₁ + p₂ - 1` edges, and they share a unique edge `e₀` (with multiplicity
`2` in each walk and `(2, 0)` or `(0, 2)` on all remaining edges). -/
def IsTreePair [DecidableEq R] [DecidableEq C] {p₁ p₂ : ℕ}
    (w₁ : BipartiteClosedWalk R C p₁) (w₂ : BipartiteClosedWalk R C p₂) : Prop :=
  ((bipartiteEdgeGraph (w₁.edgeFinset ∪ w₂.edgeFinset)).induce
    ((w₁.vertexFinset ∪ w₂.vertexFinset : Finset (R ⊕ C)) : Set (R ⊕ C))).IsTree ∧
  (w₁.vertexFinset ∪ w₂.vertexFinset).card = p₁ + p₂ ∧
  (w₁.edgeFinset ∪ w₂.edgeFinset).card + 1 = p₁ + p₂ ∧
  w₁.vertexFinset.card = p₁ + 1 ∧ w₂.vertexFinset.card = p₂ + 1 ∧
  ∃ e₀ ∈ w₁.edgeFinset ∪ w₂.edgeFinset,
    w₁.edgeMult e₀ = 2 ∧ w₂.edgeMult e₀ = 2 ∧
    w₁.vertexFinset ∩ w₂.vertexFinset = {Sum.inl e₀.1, Sum.inr e₀.2} ∧
    ∀ e ∈ w₁.edgeFinset ∪ w₂.edgeFinset, e ≠ e₀ →
      (w₁.edgeMult e = 2 ∧ w₂.edgeMult e = 0) ∨ (w₁.edgeMult e = 0 ∧ w₂.edgeMult e = 2)

/-- Two bipartite closed walks `w₁, w₂` form a **unicyclic pair** with shared simple cycle `K` of
length `2r` (`2 ≤ r ≤ min p₁ p₂`), where each edge of `K` has multiplicity `1` in both walks,
all other edges have `(2, 0)` or `(0, 2)`, deleting any `e ∈ K` yields a tree, and `K` is the
unique cycle of the union graph. -/
def IsUnicyclicPairAt [DecidableEq R] [DecidableEq C] {p₁ p₂ : ℕ}
    (w₁ : BipartiteClosedWalk R C p₁) (w₂ : BipartiteClosedWalk R C p₂) (r : ℕ) : Prop :=
  2 ≤ r ∧ r ≤ p₁ ∧ r ≤ p₂ ∧
  (w₁.vertexFinset ∪ w₂.vertexFinset).card = p₁ + p₂ ∧
  (w₁.edgeFinset ∪ w₂.edgeFinset).card = p₁ + p₂ ∧
  w₁.vertexFinset.card = p₁ + r ∧ w₂.vertexFinset.card = p₂ + r ∧
  ∃ (K : Finset (R × C)) (c : BipartiteClosedWalk R C r),
    Function.Injective c.row ∧ Function.Injective c.col ∧
    c.edgeFinset = K ∧ K ⊆ w₁.edgeFinset ∪ w₂.edgeFinset ∧ K.card = 2 * r ∧
    w₁.vertexFinset ∩ w₂.vertexFinset = c.vertexFinset ∧
    (∀ e ∈ K, w₁.edgeMult e = 1 ∧ w₂.edgeMult e = 1) ∧
    (∀ e ∈ w₁.edgeFinset ∪ w₂.edgeFinset, e ∉ K →
      (w₁.edgeMult e = 2 ∧ w₂.edgeMult e = 0) ∨ (w₁.edgeMult e = 0 ∧ w₂.edgeMult e = 2)) ∧
    (∀ e ∈ K, ((bipartiteEdgeGraph ((w₁.edgeFinset ∪ w₂.edgeFinset).erase e)).induce
      ((w₁.vertexFinset ∪ w₂.vertexFinset : Finset (R ⊕ C)) : Set (R ⊕ C))).IsTree) ∧
    (∀ e ∈ w₁.edgeFinset ∪ w₂.edgeFinset, e ∉ K →
      ¬ (bipartiteEdgeGraph ((w₁.edgeFinset ∪ w₂.edgeFinset).erase e)).Reachable
        (Sum.inl e.1) (Sum.inr e.2)) ∧
    (∀ (v : R ⊕ C) (cyc : (bipartiteEdgeGraph (w₁.edgeFinset ∪ w₂.edgeFinset)).Walk v v),
      cyc.IsCycle →
      cyc.edgeSet = (fun e : R × C ↦ s(Sum.inl e.1, Sum.inr e.2)) '' (K : Set (R × C)))

/-- Existential form of `IsUnicyclicPairAt` over `r ≥ 2`. -/
def IsUnicyclicPair [DecidableEq R] [DecidableEq C] {p₁ p₂ : ℕ}
    (w₁ : BipartiteClosedWalk R C p₁) (w₂ : BipartiteClosedWalk R C p₂) : Prop :=
  ∃ r : ℕ, IsUnicyclicPairAt w₁ w₂ r

lemma isUnicyclicPair_def [DecidableEq R] [DecidableEq C] {p₁ p₂ : ℕ}
    (w₁ : BipartiteClosedWalk R C p₁) (w₂ : BipartiteClosedWalk R C p₂) :
    IsUnicyclicPair w₁ w₂ ↔ ∃ r : ℕ, IsUnicyclicPairAt w₁ w₂ r := Iff.rfl

/-- `IsTreePair` and `IsUnicyclicPair` are mutually exclusive. -/
lemma IsTreePair.not_isUnicyclicPair [DecidableEq R] [DecidableEq C] {p₁ p₂ : ℕ}
    {w₁ : BipartiteClosedWalk R C p₁} {w₂ : BipartiteClosedWalk R C p₂}
    (ht : IsTreePair w₁ w₂) : ¬ IsUnicyclicPair w₁ w₂ := by
  rintro ⟨r, hu⟩
  rcases ht with ⟨_, _, h1, _⟩; rcases hu with ⟨_, _, _, _, h2, _⟩; omega

/-- `IsUnicyclicPair` and `IsTreePair` are mutually exclusive. -/
lemma IsUnicyclicPair.not_isTreePair [DecidableEq R] [DecidableEq C] {p₁ p₂ : ℕ}
    {w₁ : BipartiteClosedWalk R C p₁} {w₂ : BipartiteClosedWalk R C p₂}
    (hu : IsUnicyclicPair w₁ w₂) : ¬ IsTreePair w₁ w₂ :=
  fun ht ↦ ht.not_isUnicyclicPair hu

private def induceMonoHom {E₁ E₂ : Finset (R × C)} {V₁ V₂ : Finset (R ⊕ C)}
    (hE : E₁ ⊆ E₂) (hV : V₁ ⊆ V₂) :
    (bipartiteEdgeGraph E₁).induce (V₁ : Set (R ⊕ C)) →g
      (bipartiteEdgeGraph E₂).induce (V₂ : Set (R ⊕ C)) where
  toFun x := ⟨x.val, hV x.property⟩
  map_rel' h := bipartiteEdgeGraph_mono hE h

private lemma induceMonoHom_injective {E₁ E₂ : Finset (R × C)} {V₁ V₂ : Finset (R ⊕ C)}
    (hE : E₁ ⊆ E₂) (hV : V₁ ⊆ V₂) : Function.Injective (induceMonoHom hE hV) :=
  fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : ↥(V₂ : Set (R ⊕ C)) → R ⊕ C) h)

private lemma sum_sub_two_eq {α : Type*} (E : Finset α) (f : α → ℕ) (hf : ∀ e ∈ E, 2 ≤ f e) :
    ∑ e ∈ E, (f e - 2) + 2 * E.card = ∑ e ∈ E, f e := by
  have h1 : ∑ e ∈ E, (f e - 2 + 2) = ∑ e ∈ E, f e :=
    Finset.sum_congr rfl fun e he ↦ Nat.sub_add_cancel (hf e he)
  rwa [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm] at h1

private lemma card_unionEdgeFinset_le_sum [DecidableEq R] [DecidableEq C] {p : ι → ℕ}
    {w : ∀ i, BipartiteClosedWalk R C (p i)} {S : Finset ι}
    (hmult : ∀ e ∈ unionEdgeFinset w S, 2 ≤ totalEdgeMult w S e) :
    (unionEdgeFinset w S).card ≤ ∑ i ∈ S, p i := by
  have h := sum_sub_two_eq (unionEdgeFinset w S) (totalEdgeMult w S) hmult
  rw [sum_totalEdgeMult_eq] at h; omega

private lemma totalEdgeMult_eq_two_of_card_eq [DecidableEq R] [DecidableEq C] {p : ι → ℕ}
    {w : ∀ i, BipartiteClosedWalk R C (p i)} {S : Finset ι}
    (hmult : ∀ e ∈ unionEdgeFinset w S, 2 ≤ totalEdgeMult w S e)
    (hcard : (unionEdgeFinset w S).card = ∑ i ∈ S, p i)
    {e : R × C} (he : e ∈ unionEdgeFinset w S) : totalEdgeMult w S e = 2 := by
  have h := sum_sub_two_eq (unionEdgeFinset w S) (totalEdgeMult w S) hmult
  rw [sum_totalEdgeMult_eq, hcard] at h
  have hz : ∑ e' ∈ unionEdgeFinset w S, (totalEdgeMult w S e' - 2) = 0 := by omega
  have h0 := (Finset.sum_eq_zero_iff.mp hz) e he
  have h2 := hmult e he; omega

private lemma add_edgeMult_le_totalEdgeMult [DecidableEq R] [DecidableEq C]
    {p : ι → ℕ} {w : ∀ i, BipartiteClosedWalk R C (p i)} {S : Finset ι}
    {i j : ι} (hi : i ∈ S) (hj : j ∈ S) (hij : i ≠ j) (e : R × C) :
    (w i).edgeMult e + (w j).edgeMult e ≤ totalEdgeMult w S e := by
  classical
  rw [totalEdgeMult_def, ← Finset.add_sum_erase S _ hi,
    ← Finset.add_sum_erase (S.erase i) _ (Finset.mem_erase.mpr ⟨hij.symm, hj⟩)]
  omega

private lemma false_of_isEdgeConnected_even [DecidableEq ι] [DecidableEq R] [DecidableEq C]
    {p : ι → ℕ} {w : ∀ i, BipartiteClosedWalk R C (p i)} {S : Finset ι}
    (hS2 : 2 ≤ S.card) (hconn : IsEdgeConnectedFamily w S)
    (hM2 : ∀ e ∈ unionEdgeFinset w S, totalEdgeMult w S e = 2)
    (heven : ∀ i ∈ S, ∀ e ∈ unionEdgeFinset w S, 2 ∣ (w i).edgeMult e) : False := by
  rcases Finset.card_pos.mp (by omega : 0 < S.card) with ⟨i₀, hi₀⟩
  have hdiff : (S \ {i₀}).Nonempty := Finset.ne_empty_iff_nonempty.mp fun hemp ↦ by
    have hc := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
    simp only [Finset.card_singleton] at hc; omega
  rcases hconn {i₀} (Finset.singleton_subset_iff.mpr hi₀) ⟨i₀, Finset.mem_singleton_self i₀⟩
    hdiff with ⟨a, ha, j, hj, hshare⟩
  rcases Finset.mem_singleton.mp ha with rfl
  rcases (edgeSharingRel_iff w a j).mp hshare with ⟨e, hei, hej⟩
  have hjS := (Finset.mem_sdiff.mp hj).1
  have hne : a ≠ j := fun h ↦ (Finset.mem_sdiff.mp hj).2 (by simp [h])
  have heS := edgeFinset_subset_unionEdgeFinset w hi₀ hei
  have h2 := hM2 e heS
  rcases heven a hi₀ e heS with ⟨k₁, hk₁⟩; rcases heven j hjS e heS with ⟨k₂, hk₂⟩
  have hpos1 := (BipartiteClosedWalk.mem_edgeFinset _ _).mp hei
  have hpos2 := (BipartiteClosedWalk.mem_edgeFinset _ _).mp hej
  have hsum := add_edgeMult_le_totalEdgeMult hi₀ hjS hne e (w := w)
  omega

private lemma even_edgeMult_or_forall_pos_on_cycle [DecidableEq R] [DecidableEq C]
    {p : ℕ} (w : BipartiteClosedWalk R C p) {E K : Finset (R × C)} {V : Finset (R ⊕ C)}
    (hEV : edgeEndpoints E ⊆ V) (hwE : w.edgeFinset ⊆ E)
    (htree : ∀ e ∈ K, ((bipartiteEdgeGraph (E.erase e)).induce (V : Set (R ⊕ C))).IsTree) :
    (∀ e ∈ E, 2 ∣ w.edgeMult e) ∨ (∀ e ∈ K, 1 ≤ w.edgeMult e) := by
  by_cases hzero : ∃ e₁ ∈ K, w.edgeMult e₁ = 0
  · left
    rcases hzero with ⟨e₁, he₁, hz⟩
    have hsub : w.edgeFinset ⊆ E.erase e₁ := fun e he ↦ Finset.mem_erase.mpr
      ⟨fun heq ↦ by
        have := (BipartiteClosedWalk.mem_edgeFinset _ _).mp he
        subst heq; omega, hwE he⟩
    intro e he
    by_cases hee₁ : e = e₁
    · subst hee₁; rw [hz]; exact dvd_zero 2
    · exact w.even_edgeMult_of_bridge hsub (not_reachable_erase_of_isTree
        ((edgeEndpoints_mono (Finset.erase_subset e₁ E)).trans hEV)
        (htree e₁ he₁) (Finset.mem_erase.mpr ⟨hee₁, he⟩))
  · right; push Not at hzero; intro e he; have := hzero e he; omega

/-- Euler-characteristic bound for any nonempty edge-connected family: `|V_S| ≤ ∑ p_i + 1`. -/
theorem IsEdgeConnectedFamily.card_unionVertexFinset_le_add_one
    [DecidableEq ι] [DecidableEq R] [DecidableEq C]
    {p : ι → ℕ} {w : ∀ i, BipartiteClosedWalk R C (p i)} {S : Finset ι}
    (hS : S.Nonempty) (hp : ∀ i ∈ S, 0 < p i) (hconn : IsEdgeConnectedFamily w S)
    (hmult : ∀ e ∈ unionEdgeFinset w S, 2 ≤ totalEdgeMult w S e) :
    (unionVertexFinset w S).card ≤ (∑ i ∈ S, p i) + 1 := by
  have hv := card_le_card_edgeFinset_add_one_of_connected
    (by rw [edgeEndpoints_unionEdgeFinset]) (hconn.connected_induce_bipartiteEdgeGraph hS hp)
  have he := card_unionEdgeFinset_le_sum hmult; omega

/-- **Theorem (`thm:sw-walk-euler-classification`, part 1a)**: for any edge-connected family `S`
with `|S| ≥ 2` and `M_S(e) ≥ 2` on `E_S`, `|V_S| ≤ ∑_{i ∈ S} p_i`. -/
theorem IsEdgeConnectedFamily.card_unionVertexFinset_le
    [DecidableEq ι] [DecidableEq R] [DecidableEq C]
    {p : ι → ℕ} {w : ∀ i, BipartiteClosedWalk R C (p i)} {S : Finset ι}
    (hS2 : 2 ≤ S.card) (hp : ∀ i ∈ S, 0 < p i) (hconn : IsEdgeConnectedFamily w S)
    (hmult : ∀ e ∈ unionEdgeFinset w S, 2 ≤ totalEdgeMult w S e) :
    (unionVertexFinset w S).card ≤ ∑ i ∈ S, p i := by
  have hS : S.Nonempty := Finset.card_pos.mp (by omega)
  have hle := hconn.card_unionVertexFinset_le_add_one hS hp hmult
  by_contra hgt
  have hV : (unionVertexFinset w S).card = (∑ i ∈ S, p i) + 1 := by omega
  have hG := hconn.connected_induce_bipartiteEdgeGraph hS hp
  have hVE := card_le_card_edgeFinset_add_one_of_connected
    (by rw [edgeEndpoints_unionEdgeFinset]) hG
  have hEP := card_unionEdgeFinset_le_sum hmult
  have hE : (unionEdgeFinset w S).card = ∑ i ∈ S, p i := by omega
  have hT := isTree_induce_bipartiteEdgeGraph_of_card_eq
    (by rw [edgeEndpoints_unionEdgeFinset]) hG (by omega)
  exact false_of_isEdgeConnected_even hS2 hconn
    (fun e he ↦ totalEdgeMult_eq_two_of_card_eq hmult hE he)
    fun i hi e he ↦ (w i).even_edgeMult_of_bridge (edgeFinset_subset_unionEdgeFinset w hi)
      (not_reachable_erase_of_isTree (by rw [edgeEndpoints_unionEdgeFinset]) hT he)

/-- **Theorem (`thm:sw-walk-euler-classification`, part 1b)**: for any edge-connected family `S`
with `|S| ≥ 3` and `M_S(e) ≥ 2` on `E_S`, `|V_S| < ∑_{i ∈ S} p_i`. -/
theorem IsEdgeConnectedFamily.card_unionVertexFinset_lt
    [DecidableEq ι] [DecidableEq R] [DecidableEq C]
    {p : ι → ℕ} {w : ∀ i, BipartiteClosedWalk R C (p i)} {S : Finset ι}
    (hS3 : 3 ≤ S.card) (hp : ∀ i ∈ S, 0 < p i) (hconn : IsEdgeConnectedFamily w S)
    (hmult : ∀ e ∈ unionEdgeFinset w S, 2 ≤ totalEdgeMult w S e) :
    (unionVertexFinset w S).card < ∑ i ∈ S, p i := by
  have hS : S.Nonempty := Finset.card_pos.mp (by omega)
  have hle := hconn.card_unionVertexFinset_le (by omega) hp hmult
  by_contra hnot
  have hV : (unionVertexFinset w S).card = ∑ i ∈ S, p i := by omega
  have hG := hconn.connected_induce_bipartiteEdgeGraph hS hp
  have hVE := card_le_card_edgeFinset_add_one_of_connected
    (by rw [edgeEndpoints_unionEdgeFinset]) hG
  have hEP := card_unionEdgeFinset_le_sum hmult
  rcases Nat.lt_or_eq_of_le hEP with hlt | hE
  · have hE1 : (unionEdgeFinset w S).card + 1 = ∑ i ∈ S, p i := by omega
    have hT := isTree_induce_bipartiteEdgeGraph_of_card_eq
      (by rw [edgeEndpoints_unionEdgeFinset]) hG (by omega)
    have heven : ∀ i ∈ S, ∀ e ∈ unionEdgeFinset w S, 2 ∣ (w i).edgeMult e := fun i hi e he ↦
      (w i).even_edgeMult_of_bridge (edgeFinset_subset_unionEdgeFinset w hi)
        (not_reachable_erase_of_isTree (by rw [edgeEndpoints_unionEdgeFinset]) hT he)
    have hevenM : ∀ e ∈ unionEdgeFinset w S, 2 ∣ totalEdgeMult w S e := fun e he ↦
      Finset.dvd_sum fun i hi ↦ heven i hi e he
    have hexcess : ∑ e ∈ unionEdgeFinset w S, (totalEdgeMult w S e - 2) = 2 := by
      have h1 := sum_sub_two_eq (unionEdgeFinset w S) (totalEdgeMult w S) hmult
      rw [sum_totalEdgeMult_eq] at h1; omega
    have hex : ∃ e₀ ∈ unionEdgeFinset w S, 0 < totalEdgeMult w S e₀ - 2 := by
      by_contra hnone; push Not at hnone
      have hz := Finset.sum_eq_zero fun e he ↦ Nat.eq_zero_of_le_zero (hnone e he); omega
    rcases hex with ⟨e₀, he₀, hpos⟩
    have hge4 : 4 ≤ totalEdgeMult w S e₀ := by rcases hevenM e₀ he₀ with ⟨k, hk⟩; omega
    have hle4 : totalEdgeMult w S e₀ - 2 ≤ 2 :=
      (Finset.single_le_sum (f := fun e ↦ totalEdgeMult w S e - 2) (fun _ _ ↦ Nat.zero_le _)
        he₀).trans hexcess.le
    have hM4 : totalEdgeMult w S e₀ = 4 := by omega
    have hother : ∀ e ∈ unionEdgeFinset w S, e ≠ e₀ → totalEdgeMult w S e = 2 := by
      intro e he hne
      have hsum_er : (totalEdgeMult w S e₀ - 2) +
          ∑ e' ∈ (unionEdgeFinset w S).erase e₀, (totalEdgeMult w S e' - 2) = 2 := by
        rwa [Finset.add_sum_erase _ (fun e ↦ totalEdgeMult w S e - 2) he₀]
      have hz : ∑ e' ∈ (unionEdgeFinset w S).erase e₀, (totalEdgeMult w S e' - 2) = 0 := by omega
      have h0 := (Finset.sum_eq_zero_iff.mp hz) e (Finset.mem_erase.mpr ⟨hne, he⟩)
      have h2 := hmult e he; omega
    let T : Finset ι := S.filter fun i ↦ 0 < (w i).edgeMult e₀
    have hTne : T.Nonempty := by
      rcases (mem_unionEdgeFinset w S e₀).mp he₀ with ⟨i, hi, hei⟩
      exact ⟨i, Finset.mem_filter.mpr ⟨hi, (BipartiteClosedWalk.mem_edgeFinset _ _).mp hei⟩⟩
    have hTcard : T.card ≤ 2 := by
      have h2 : 2 * T.card ≤ totalEdgeMult w S e₀ := by
        calc 2 * T.card = ∑ _i ∈ T, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ i ∈ T, (w i).edgeMult e₀ := Finset.sum_le_sum fun i hi ↦ by
              rcases Finset.mem_filter.mp hi with ⟨hiS, _⟩
              rcases heven i hiS e₀ he₀ with ⟨k, hk⟩; omega
          _ ≤ totalEdgeMult w S e₀ := Finset.sum_le_sum_of_subset (Finset.filter_subset _ S)
      omega
    have hST : (S \ T).Nonempty := Finset.ne_empty_iff_nonempty.mp fun hemp ↦ by
      have hc := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp); omega
    rcases hconn T (Finset.filter_subset _ S) hTne hST with ⟨i, hiT, j, hjST, hshare⟩
    rcases (edgeSharingRel_iff w i j).mp hshare with ⟨e, hei, hej⟩
    have hiS := (Finset.mem_filter.mp hiT).1; have hjS := (Finset.mem_sdiff.mp hjST).1
    have hij : i ≠ j := fun h ↦ (Finset.mem_sdiff.mp hjST).2 (h ▸ hiT)
    by_cases hee₀ : e = e₀
    · subst hee₀
      exact (Finset.mem_sdiff.mp hjST).2 (Finset.mem_filter.mpr
        ⟨hjS, (BipartiteClosedWalk.mem_edgeFinset _ _).mp hej⟩)
    · have heS := edgeFinset_subset_unionEdgeFinset w hiS hei
      have h2 := hother e heS hee₀
      rcases heven i hiS e heS with ⟨k₁, hk₁⟩; rcases heven j hjS e heS with ⟨k₂, hk₂⟩
      have := (BipartiteClosedWalk.mem_edgeFinset _ _).mp hei
      have := (BipartiteClosedWalk.mem_edgeFinset _ _).mp hej
      have := add_edgeMult_le_totalEdgeMult hiS hjS hij e (w := w); omega
  · obtain ⟨r, K, c, hr2, _, _, rfl, hcE, _, _, htree, hbridge, _⟩ :=
      exists_unique_cycle_of_connected_card_eq (by rw [edgeEndpoints_unionEdgeFinset]) hG
        (by rw [hE, hV])
    have hM2 : ∀ e ∈ unionEdgeFinset w S, totalEdgeMult w S e = 2 :=
      fun e he ↦ totalEdgeMult_eq_two_of_card_eq hmult hE he
    have hdich : ∀ i ∈ S, (∀ e ∈ unionEdgeFinset w S, 2 ∣ (w i).edgeMult e) ∨
        (∀ e ∈ c.edgeFinset, 1 ≤ (w i).edgeMult e) := fun i hiS ↦
      even_edgeMult_or_forall_pos_on_cycle (w i) (by rw [edgeEndpoints_unionEdgeFinset])
        (edgeFinset_subset_unionEdgeFinset w hiS) htree
    let T : Finset ι := S.filter fun i ↦ ∃ e ∈ c.edgeFinset, Odd ((w i).edgeMult e)
    have hTall : ∀ i ∈ T, ∀ e ∈ c.edgeFinset, 1 ≤ (w i).edgeMult e := by
      intro i hiT
      rcases Finset.mem_filter.mp hiT with ⟨hiS, e', he', hodd⟩
      rcases hdich i hiS with hev | hall
      · exact absurd (even_iff_two_dvd.mpr (hev e' (hcE he'))) (Nat.not_even_iff_odd.mpr hodd)
      · exact hall
    have hTeven_out : ∀ i ∈ S \ T, ∀ e ∈ unionEdgeFinset w S, 2 ∣ (w i).edgeMult e := by
      intro i hiST e he
      rcases Finset.mem_sdiff.mp hiST with ⟨hiS, hiT⟩
      by_cases heK : e ∈ c.edgeFinset
      · exact even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp
          fun hodd ↦ hiT (Finset.mem_filter.mpr ⟨hiS, e, heK, hodd⟩))
      · exact (w i).even_edgeMult_of_bridge (edgeFinset_subset_unionEdgeFinset w hiS)
          (hbridge e he heK)
    have he₁K : c.evenEdge ⟨0, by omega⟩ ∈ c.edgeFinset := c.evenEdge_mem_edgeFinset ⟨0, by omega⟩
    have hTne : T.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      exact false_of_isEdgeConnected_even (by omega) hconn hM2 fun i hiS e he ↦
        hTeven_out i (Finset.mem_sdiff.mpr ⟨hiS, by simp [hemp]⟩) e he
    have hTcard : T.card ≤ 2 := by
      calc T.card = ∑ _i ∈ T, 1 := by simp
        _ ≤ ∑ i ∈ T, (w i).edgeMult (c.evenEdge ⟨0, by omega⟩) :=
            Finset.sum_le_sum fun i hiT ↦ hTall i hiT _ he₁K
        _ ≤ totalEdgeMult w S (c.evenEdge ⟨0, by omega⟩) :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset _ S)
        _ = 2 := hM2 _ (hcE he₁K)
    have hST : (S \ T).Nonempty := Finset.ne_empty_iff_nonempty.mp fun hemp ↦ by
      have hc := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp); omega
    rcases hconn T (Finset.filter_subset _ S) hTne hST with ⟨i, hiT, j, hjST, hshare⟩
    rcases (edgeSharingRel_iff w i j).mp hshare with ⟨e, hei, hej⟩
    have hiS := (Finset.mem_filter.mp hiT).1; have hjS := (Finset.mem_sdiff.mp hjST).1
    have heS := edgeFinset_subset_unionEdgeFinset w hiS hei
    have h2 := hM2 e heS
    rcases hTeven_out j hjST e heS with ⟨k, hk⟩
    have := (BipartiteClosedWalk.mem_edgeFinset _ _).mp hei
    have := (BipartiteClosedWalk.mem_edgeFinset _ _).mp hej
    have := add_edgeMult_le_totalEdgeMult hiS hjS (fun h ↦ (Finset.mem_sdiff.mp hjST).2 (h ▸ hiT))
      e (w := w)
    omega

/-- **Theorem (`thm:sw-walk-euler-classification`, part 2)**: excess multiplicity bound above `4`:
`∑_{e ∈ E_S} (M_S(e) - 4)_+ ≤ 2 * (∑_{i ∈ S} p_i - |V_S|)`. -/
theorem IsEdgeConnectedFamily.sum_totalEdgeMult_sub_four_le
    [DecidableEq ι] [DecidableEq R] [DecidableEq C]
    {p : ι → ℕ} {w : ∀ i, BipartiteClosedWalk R C (p i)} {S : Finset ι}
    (hS : S.Nonempty) (hp : ∀ i ∈ S, 0 < p i) (hconn : IsEdgeConnectedFamily w S)
    (hmult : ∀ e ∈ unionEdgeFinset w S, 2 ≤ totalEdgeMult w S e) :
    ∑ e ∈ unionEdgeFinset w S, (totalEdgeMult w S e - 4) ≤
      2 * (∑ i ∈ S, p i - (unionVertexFinset w S).card) := by
  by_cases hex : ∃ e₀ ∈ unionEdgeFinset w S, 4 ≤ totalEdgeMult w S e₀
  · rcases hex with ⟨e₀, he₀, h4⟩
    have hVE := card_le_card_edgeFinset_add_one_of_connected
      (by rw [edgeEndpoints_unionEdgeFinset]) (hconn.connected_induce_bipartiteEdgeGraph hS hp)
    have hpt : ∀ e ∈ unionEdgeFinset w S,
        (totalEdgeMult w S e - 4) + (if e = e₀ then 4 else 2) ≤ totalEdgeMult w S e := by
      intro e he; have h2 := hmult e he
      split_ifs with hee₀
      · subst hee₀; omega
      · omega
    have hsum := Finset.sum_le_sum hpt
    rw [Finset.sum_add_distrib, sum_totalEdgeMult_eq] at hsum
    have hif : ∑ e ∈ unionEdgeFinset w S, (if e = e₀ then (4 : ℕ) else 2) =
        2 * (unionEdgeFinset w S).card + 2 := by
      rw [← Finset.add_sum_erase _ (fun e ↦ if e = e₀ then (4 : ℕ) else 2) he₀]
      have h1 : (if e₀ = e₀ then (4 : ℕ) else 2) = 4 := by simp
      have h2 : ∑ e ∈ (unionEdgeFinset w S).erase e₀, (if e = e₀ then (4 : ℕ) else 2) =
          ∑ _e ∈ (unionEdgeFinset w S).erase e₀, 2 :=
        Finset.sum_congr rfl fun e he ↦ by simp [(Finset.mem_erase.mp he).1]
      have hpos : 1 ≤ (unionEdgeFinset w S).card := Finset.card_pos.mpr ⟨e₀, he₀⟩
      rw [h1, h2, Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem he₀, mul_comm]; omega
    rw [hif] at hsum; omega
  · push Not at hex
    have hz : ∑ e ∈ unionEdgeFinset w S, (totalEdgeMult w S e - 4) = 0 :=
      Finset.sum_eq_zero fun e he ↦ by have := hex e he; omega
    omega

private lemma unicyclic_walk_card_aux [DecidableEq R] [DecidableEq C]
    {p r : ℕ} (hp : 0 < p) (hr2 : 2 ≤ r) {w : BipartiteClosedWalk R C p}
    {c : BipartiteClosedWalk R C r} (hrow : Function.Injective c.row)
    (hcol : Function.Injective c.col) {E : Finset (R × C)} {V : Finset (R ⊕ C)}
    (hwE : w.edgeFinset ⊆ E) (hwV : w.vertexFinset ⊆ V) (hK_sub : c.edgeFinset ⊆ w.edgeFinset)
    (hKcard : c.edgeFinset.card = 2 * r)
    (hK_mult : ∀ e ∈ c.edgeFinset, w.edgeMult e = 1)
    (hnotK_mult : ∀ e ∈ w.edgeFinset, e ∉ c.edgeFinset → w.edgeMult e = 2)
    (htree : ((bipartiteEdgeGraph (E.erase (c.evenEdge ⟨0, by omega⟩))).induce
      (V : Set (R ⊕ C))).IsTree) :
    r ≤ p ∧ w.vertexFinset.card = p + r := by
  have hcardE : w.edgeFinset.card = p + r := by
    have hsum : 2 * p = (∑ e ∈ c.edgeFinset, 1) + ∑ e ∈ w.edgeFinset \ c.edgeFinset, 2 := by
      rw [← w.sum_edgeMult_eq, ← Finset.sum_sdiff hK_sub, add_comm]
      congr 1
      · exact Finset.sum_congr rfl fun e he ↦ hK_mult e he
      · exact Finset.sum_congr rfl fun e he ↦
          hnotK_mult e (Finset.mem_sdiff.mp he).1 (Finset.mem_sdiff.mp he).2
    rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.sum_const, smul_eq_mul, mul_comm,
      Finset.card_sdiff_of_subset hK_sub, hKcard] at hsum
    have hleK := Finset.card_le_card hK_sub; omega
  have hr_le : r ≤ p := by have := Finset.card_le_card hK_sub; omega
  let e₁ := c.evenEdge ⟨0, by omega⟩
  have he₁K : e₁ ∈ c.edgeFinset := c.evenEdge_mem_edgeFinset ⟨0, by omega⟩
  have hreach_c := BipartiteClosedWalk.reachable_erase_evenEdge_zero_of_injective hr2 hrow hcol
  have hg := w.connected_induce_vertexFinset hp
  have hEVw : edgeEndpoints w.edgeFinset ⊆ w.vertexFinset := by rw [edgeEndpoints_edgeFinset]
  have hnotb : ¬ ((bipartiteEdgeGraph w.edgeFinset).induce
      (w.vertexFinset : Set (R ⊕ C))).IsBridge
      s(⟨Sum.inl e₁.1, hEVw (inl_mem_edgeEndpoints (hK_sub he₁K))⟩,
        ⟨Sum.inr e₁.2, hEVw (inr_mem_edgeEndpoints (hK_sub he₁K))⟩) := by
    rw [isBridge_induce_bipartiteEdgeGraph_iff hEVw (hK_sub he₁K), not_not]
    exact hreach_c.mono (bipartiteEdgeGraph_mono (Finset.erase_subset_erase e₁ hK_sub))
  have hne : Nonempty ↥(w.vertexFinset : Set (R ⊕ C)) := hg.nonempty
  have hconn' := hg.preconnected.connected_deleteEdges_of_not_isBridge hnotb
  rw [induce_deleteEdges_bipartiteEdgeGraph hEVw (hK_sub he₁K)] at hconn'
  have hacyc' : ((bipartiteEdgeGraph (w.edgeFinset.erase e₁)).induce
      (w.vertexFinset : Set (R ⊕ C))).IsAcyclic :=
    htree.isAcyclic.comap (induceMonoHom (Finset.erase_subset_erase e₁ hwE) hwV)
      (induceMonoHom_injective _ _)
  have hT' : ((bipartiteEdgeGraph (w.edgeFinset.erase e₁)).induce
      (w.vertexFinset : Set (R ⊕ C))).IsTree := ⟨hconn', hacyc'⟩
  have hc := (isTree_iff_connected_and_card.mp hT').2
  rw [natCard_edgeSet_induce_bipartiteEdgeGraph
      ((edgeEndpoints_mono (Finset.erase_subset e₁ _)).trans hEVw),
    Nat.card_coe_set_eq, Set.ncard_coe_finset, Finset.card_erase_of_mem (hK_sub he₁K),
    hcardE] at hc
  exact ⟨hr_le, by omega⟩

private lemma isTreePair_or_isUnicyclicPair_aux [DecidableEq R] [DecidableEq C]
    {p₁ p₂ : ℕ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    {w₁ : BipartiteClosedWalk R C p₁} {w₂ : BipartiteClosedWalk R C p₂}
    (hshare : ¬ Disjoint w₁.edgeFinset w₂.edgeFinset)
    (hmult : ∀ e ∈ w₁.edgeFinset ∪ w₂.edgeFinset, 2 ≤ w₁.edgeMult e + w₂.edgeMult e)
    (hcard : (w₁.vertexFinset ∪ w₂.vertexFinset).card = p₁ + p₂) :
    IsTreePair w₁ w₂ ∨ IsUnicyclicPair w₁ w₂ := by
  let E₁₂ := w₁.edgeFinset ∪ w₂.edgeFinset
  let V₁₂ := w₁.vertexFinset ∪ w₂.vertexFinset
  have hcard' : V₁₂.card = p₁ + p₂ := hcard
  have hEV : edgeEndpoints E₁₂ ⊆ V₁₂ := by
    intro v hv; rcases (mem_edgeEndpoints E₁₂ v).mp hv with ⟨r, c, hrc, hlr⟩
    rcases Finset.mem_union.mp hrc with h | h
    · exact Finset.mem_union_left _ (by rcases hlr with rfl | rfl <;>
        [exact w₁.inl_mem_vertexFinset_of_mem_edgeFinset h;
         exact w₁.inr_mem_vertexFinset_of_mem_edgeFinset h])
    · exact Finset.mem_union_right _ (by rcases hlr with rfl | rfl <;>
        [exact w₂.inl_mem_vertexFinset_of_mem_edgeFinset h;
         exact w₂.inr_mem_vertexFinset_of_mem_edgeFinset h])
  have hconnG : ((bipartiteEdgeGraph E₁₂).induce (V₁₂ : Set (R ⊕ C))).Connected := by
    let idx : Bool → ℕ := Bool.rec p₂ p₁
    let wf : ∀ b : Bool, BipartiteClosedWalk R C (idx b) := Bool.rec w₂ w₁
    have hfc : IsEdgeConnectedFamily wf Finset.univ := by
      rw [show (Finset.univ : Finset Bool) = {true, false} by decide,
        isEdgeConnectedFamily_pair_iff wf (by decide)]
      exact hshare
    have hG := hfc.connected_induce_bipartiteEdgeGraph ⟨true, Finset.mem_univ true⟩
      (fun b _ ↦ by cases b <;> assumption)
    have hEeq : unionEdgeFinset wf Finset.univ = E₁₂ := by ext e; simp [wf, E₁₂]; tauto
    have hVeq : unionVertexFinset wf Finset.univ = V₁₂ := by ext v; simp [wf, V₁₂]; tauto
    rw [hEeq, hVeq] at hG; exact hG
  have hsum_mult : ∑ e ∈ E₁₂, (w₁.edgeMult e + w₂.edgeMult e) = 2 * (p₁ + p₂) := by
    rw [Finset.sum_add_distrib]
    have h1 : ∑ e ∈ E₁₂, w₁.edgeMult e = 2 * p₁ := by
      rw [← Finset.sum_subset Finset.subset_union_left]
      · exact w₁.sum_edgeMult_eq
      · intro e _ he; exact (w₁.edgeMult_eq_zero_iff_notMem e).mpr he
    have h2 : ∑ e ∈ E₁₂, w₂.edgeMult e = 2 * p₂ := by
      rw [← Finset.sum_subset Finset.subset_union_right]
      · exact w₂.sum_edgeMult_eq
      · intro e _ he; exact (w₂.edgeMult_eq_zero_iff_notMem e).mpr he
    rw [h1, h2, mul_add]
  have hEP : E₁₂.card ≤ p₁ + p₂ := by
    have h := sum_sub_two_eq E₁₂ (fun e ↦ w₁.edgeMult e + w₂.edgeMult e) hmult
    rw [hsum_mult] at h; omega
  have hVE := card_le_card_edgeFinset_add_one_of_connected hEV hconnG
  rcases Nat.lt_or_eq_of_le hEP with hlt | hE
  · left
    have hE1 : E₁₂.card + 1 = p₁ + p₂ := by omega
    have hT := isTree_induce_bipartiteEdgeGraph_of_card_eq hEV hconnG (by omega)
    have heven₁ : ∀ e ∈ E₁₂, 2 ∣ w₁.edgeMult e := fun e he ↦
      w₁.even_edgeMult_of_bridge Finset.subset_union_left (not_reachable_erase_of_isTree hEV hT he)
    have heven₂ : ∀ e ∈ E₁₂, 2 ∣ w₂.edgeMult e := fun e he ↦
      w₂.even_edgeMult_of_bridge Finset.subset_union_right (not_reachable_erase_of_isTree hEV hT he)
    have hexcess : ∑ e ∈ E₁₂, (w₁.edgeMult e + w₂.edgeMult e - 2) = 2 := by
      have h1 := sum_sub_two_eq E₁₂ (fun e ↦ w₁.edgeMult e + w₂.edgeMult e) hmult
      rw [hsum_mult] at h1; omega
    rcases Finset.not_disjoint_iff.mp hshare with ⟨e₀, he₀1, he₀2⟩
    have he₀ : e₀ ∈ E₁₂ := Finset.mem_union_left _ he₀1
    have hm1_pos := (BipartiteClosedWalk.mem_edgeFinset _ _).mp he₀1
    have hm2_pos := (BipartiteClosedWalk.mem_edgeFinset _ _).mp he₀2
    have hm1_ge : 2 ≤ w₁.edgeMult e₀ := by rcases heven₁ e₀ he₀ with ⟨k, hk⟩; omega
    have hm2_ge : 2 ≤ w₂.edgeMult e₀ := by rcases heven₂ e₀ he₀ with ⟨k, hk⟩; omega
    have hsum_er : (w₁.edgeMult e₀ + w₂.edgeMult e₀ - 2) +
        ∑ e ∈ E₁₂.erase e₀, (w₁.edgeMult e + w₂.edgeMult e - 2) = 2 := by
      rwa [Finset.add_sum_erase _ (fun e ↦ w₁.edgeMult e + w₂.edgeMult e - 2) he₀]
    have hm1_eq : w₁.edgeMult e₀ = 2 := by omega
    have hm2_eq : w₂.edgeMult e₀ = 2 := by omega
    have hother_sum : ∑ e ∈ E₁₂.erase e₀, (w₁.edgeMult e + w₂.edgeMult e - 2) = 0 := by omega
    have hother : ∀ e ∈ E₁₂, e ≠ e₀ →
        (w₁.edgeMult e = 2 ∧ w₂.edgeMult e = 0) ∨ (w₁.edgeMult e = 0 ∧ w₂.edgeMult e = 2) := by
      intro e he hne
      have h0 := (Finset.sum_eq_zero_iff.mp hother_sum) e (Finset.mem_erase.mpr ⟨hne, he⟩)
      have h2 := hmult e he
      rcases heven₁ e he with ⟨k₁, hk₁⟩; rcases heven₂ e he with ⟨k₂, hk₂⟩; omega
    have hcardE1 : w₁.edgeFinset.card = p₁ := by
      have hsum1 : 2 * p₁ = ∑ _e ∈ w₁.edgeFinset, 2 := by
        rw [← w₁.sum_edgeMult_eq]; refine Finset.sum_congr rfl fun e he ↦ ?_
        by_cases hee₀ : e = e₀
        · subst hee₀; exact hm1_eq
        · rcases hother e (Finset.mem_union_left _ he) hee₀ with ⟨h, _⟩ | ⟨h, _⟩
          · exact h
          · exact absurd h (Nat.ne_of_gt ((BipartiteClosedWalk.mem_edgeFinset _ _).mp he))
      rw [Finset.sum_const, smul_eq_mul, mul_comm] at hsum1; omega
    have hcardE2 : w₂.edgeFinset.card = p₂ := by
      have hsum2 : 2 * p₂ = ∑ _e ∈ w₂.edgeFinset, 2 := by
        rw [← w₂.sum_edgeMult_eq]; refine Finset.sum_congr rfl fun e he ↦ ?_
        by_cases hee₀ : e = e₀
        · subst hee₀; exact hm2_eq
        · rcases hother e (Finset.mem_union_right _ he) hee₀ with ⟨_, h⟩ | ⟨_, h⟩
          · exact absurd h (Nat.ne_of_gt ((BipartiteClosedWalk.mem_edgeFinset _ _).mp he))
          · exact h
      rw [Finset.sum_const, smul_eq_mul, mul_comm] at hsum2; omega
    have hT1 : ((bipartiteEdgeGraph w₁.edgeFinset).induce
        (w₁.vertexFinset : Set (R ⊕ C))).IsTree :=
      ⟨w₁.connected_induce_vertexFinset hp₁, hT.isAcyclic.comap
        (induceMonoHom Finset.subset_union_left Finset.subset_union_left)
        (induceMonoHom_injective _ _)⟩
    have hT2 : ((bipartiteEdgeGraph w₂.edgeFinset).induce
        (w₂.vertexFinset : Set (R ⊕ C))).IsTree :=
      ⟨w₂.connected_induce_vertexFinset hp₂, hT.isAcyclic.comap
        (induceMonoHom Finset.subset_union_right Finset.subset_union_right)
        (induceMonoHom_injective _ _)⟩
    have hV1 : w₁.vertexFinset.card = p₁ + 1 := by
      have hc := (isTree_iff_connected_and_card.mp hT1).2
      rw [natCard_edgeSet_induce_bipartiteEdgeGraph (by rw [edgeEndpoints_edgeFinset]),
        Nat.card_coe_set_eq, Set.ncard_coe_finset, hcardE1] at hc; exact hc.symm
    have hV2 : w₂.vertexFinset.card = p₂ + 1 := by
      have hc := (isTree_iff_connected_and_card.mp hT2).2
      rw [natCard_edgeSet_induce_bipartiteEdgeGraph (by rw [edgeEndpoints_edgeFinset]),
        Nat.card_coe_set_eq, Set.ncard_coe_finset, hcardE2] at hc; exact hc.symm
    have hinter_sub : ({Sum.inl e₀.1, Sum.inr e₀.2} : Finset (R ⊕ C)) ⊆
        w₁.vertexFinset ∩ w₂.vertexFinset := by
      intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨w₁.inl_mem_vertexFinset_of_mem_edgeFinset he₀1,
          w₂.inl_mem_vertexFinset_of_mem_edgeFinset he₀2⟩
      · exact Finset.mem_inter.mpr ⟨w₁.inr_mem_vertexFinset_of_mem_edgeFinset he₀1,
          w₂.inr_mem_vertexFinset_of_mem_edgeFinset he₀2⟩
    have hinter_card : (w₁.vertexFinset ∩ w₂.vertexFinset).card =
        ({Sum.inl e₀.1, Sum.inr e₀.2} : Finset (R ⊕ C)).card := by
      have hcu := Finset.card_union_add_card_inter w₁.vertexFinset w₂.vertexFinset
      rw [Finset.card_pair (by simp)]; change V₁₂.card + _ = _ at hcu; omega
    exact ⟨hT, hcard, hE1, hV1, hV2, e₀, he₀, hm1_eq, hm2_eq,
      (Finset.eq_of_subset_of_card_le hinter_sub hinter_card.le).symm, hother⟩
  · right
    obtain ⟨r, K, c, hr2, hrow, hcol, rfl, hcE, hKcard, hKV, htree, hbridge, huniq⟩ :=
      exists_unique_cycle_of_connected_card_eq hEV hconnG (by rw [hE, hcard'])
    have hM2 : ∀ e ∈ E₁₂, w₁.edgeMult e + w₂.edgeMult e = 2 := by
      intro e he
      have h := sum_sub_two_eq E₁₂ (fun e' ↦ w₁.edgeMult e' + w₂.edgeMult e') hmult
      rw [hsum_mult, hE] at h
      have hz : ∑ e' ∈ E₁₂, (w₁.edgeMult e' + w₂.edgeMult e' - 2) = 0 := by omega
      have h0 := (Finset.sum_eq_zero_iff.mp hz) e he; have h2 := hmult e he; omega
    have hdich1 := even_edgeMult_or_forall_pos_on_cycle w₁ hEV Finset.subset_union_left htree
    have hdich2 := even_edgeMult_or_forall_pos_on_cycle w₂ hEV Finset.subset_union_right htree
    rcases Finset.not_disjoint_iff.mp hshare with ⟨e₀, he₀1, he₀2⟩
    have he₀E : e₀ ∈ E₁₂ := Finset.mem_union_left _ he₀1
    have := hM2 e₀ he₀E
    have := (BipartiteClosedWalk.mem_edgeFinset _ _).mp he₀1
    have := (BipartiteClosedWalk.mem_edgeFinset _ _).mp he₀2
    have hall1 : ∀ e ∈ c.edgeFinset, 1 ≤ w₁.edgeMult e := by
      rcases hdich1 with hev | hall
      · rcases hev e₀ he₀E with ⟨k, hk⟩; omega
      · exact hall
    have hall2 : ∀ e ∈ c.edgeFinset, 1 ≤ w₂.edgeMult e := by
      rcases hdich2 with hev | hall
      · rcases hev e₀ he₀E with ⟨k, hk⟩; omega
      · exact hall
    have hK_mult : ∀ e ∈ c.edgeFinset, w₁.edgeMult e = 1 ∧ w₂.edgeMult e = 1 := fun e he ↦ by
      have := hall1 e he; have := hall2 e he; have := hM2 e (hcE he); omega
    have hnotK_mult : ∀ e ∈ E₁₂, e ∉ c.edgeFinset →
        (w₁.edgeMult e = 2 ∧ w₂.edgeMult e = 0) ∨ (w₁.edgeMult e = 0 ∧ w₂.edgeMult e = 2) := by
      intro e he heK
      have hb := hbridge e he heK
      rcases w₁.even_edgeMult_of_bridge Finset.subset_union_left hb with ⟨k₁, hk₁⟩
      rcases w₂.even_edgeMult_of_bridge Finset.subset_union_right hb with ⟨k₂, hk₂⟩
      have := hM2 e he; omega
    have hK_sub1 : c.edgeFinset ⊆ w₁.edgeFinset := fun e he ↦
      (BipartiteClosedWalk.mem_edgeFinset _ _).mpr (by have := (hK_mult e he).1; omega)
    have hK_sub2 : c.edgeFinset ⊆ w₂.edgeFinset := fun e he ↦
      (BipartiteClosedWalk.mem_edgeFinset _ _).mpr (by have := (hK_mult e he).2; omega)
    have htree0 := htree (c.evenEdge ⟨0, by omega⟩) (c.evenEdge_mem_edgeFinset ⟨0, by omega⟩)
    obtain ⟨hr_le1, hV1⟩ := unicyclic_walk_card_aux hp₁ hr2 hrow hcol
      Finset.subset_union_left Finset.subset_union_left hK_sub1 hKcard
      (fun e he ↦ (hK_mult e he).1)
      (fun e he heK ↦ by
        rcases hnotK_mult e (Finset.mem_union_left _ he) heK with ⟨h, _⟩ | ⟨h, _⟩
        · exact h
        · exact absurd h (Nat.ne_of_gt ((BipartiteClosedWalk.mem_edgeFinset _ _).mp he)))
      htree0
    obtain ⟨hr_le2, hV2⟩ := unicyclic_walk_card_aux hp₂ hr2 hrow hcol
      Finset.subset_union_right Finset.subset_union_right hK_sub2 hKcard
      (fun e he ↦ (hK_mult e he).2)
      (fun e he heK ↦ by
        rcases hnotK_mult e (Finset.mem_union_right _ he) heK with ⟨_, h⟩ | ⟨_, h⟩
        · exact absurd h (Nat.ne_of_gt ((BipartiteClosedWalk.mem_edgeFinset _ _).mp he))
        · exact h)
      htree0
    have hcV_sub : c.vertexFinset ⊆ w₁.vertexFinset ∩ w₂.vertexFinset := by
      rw [← edgeEndpoints_edgeFinset c, ← edgeEndpoints_edgeFinset w₁,
        ← edgeEndpoints_edgeFinset w₂]
      exact Finset.subset_inter (edgeEndpoints_mono hK_sub1) (edgeEndpoints_mono hK_sub2)
    have hinter_card : (w₁.vertexFinset ∩ w₂.vertexFinset).card = c.vertexFinset.card := by
      have hcu := Finset.card_union_add_card_inter w₁.vertexFinset w₂.vertexFinset
      rw [c.card_vertexFinset_of_injective hrow hcol]; change V₁₂.card + _ = _ at hcu; omega
    exact ⟨r, hr2, hr_le1, hr_le2, hcard, hE, hV1, hV2, c.edgeFinset, c, hrow, hcol, rfl,
      hcE, hKcard, (Finset.eq_of_subset_of_card_le hcV_sub hinter_card.le).symm,
      hK_mult, hnotK_mult, htree, hbridge, huniq⟩

/-- **Theorem (`thm:sw-walk-euler-classification`, part 3, pair form)**: if two positive-length
closed walks share an edge, satisfy `w₁.edgeMult e + w₂.edgeMult e ≥ 2` on their edge union, and
attain `|V₁ ∪ V₂| = p₁ + p₂`, then they form either a tree pair or a unicyclic pair. -/
theorem tree_or_unicyclic_of_pair [DecidableEq R] [DecidableEq C]
    {p₁ p₂ : ℕ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    {w₁ : BipartiteClosedWalk R C p₁} {w₂ : BipartiteClosedWalk R C p₂}
    (hshare : ¬ Disjoint w₁.edgeFinset w₂.edgeFinset)
    (hmult : ∀ e ∈ w₁.edgeFinset ∪ w₂.edgeFinset, 2 ≤ w₁.edgeMult e + w₂.edgeMult e)
    (hcard : (w₁.vertexFinset ∪ w₂.vertexFinset).card = p₁ + p₂) :
    IsTreePair w₁ w₂ ∨ IsUnicyclicPair w₁ w₂ :=
  isTreePair_or_isUnicyclicPair_aux hp₁ hp₂ hshare hmult hcard

/-- **Theorem (`thm:sw-walk-euler-classification`, part 3, component form)**: an edge-connected
pair `S = {i, j}` (`i ≠ j`) attaining `|V_S| = p_i + p_j` is either a tree pair or a unicyclic
pair. -/
theorem IsEdgeConnectedFamily.tree_or_unicyclic_of_card_pair
    [DecidableEq ι] [DecidableEq R] [DecidableEq C]
    {p : ι → ℕ} {w : ∀ i, BipartiteClosedWalk R C (p i)} {i j : ι} (hij : i ≠ j)
    (hp_i : 0 < p i) (hp_j : 0 < p j)
    (hconn : IsEdgeConnectedFamily w {i, j})
    (hmult : ∀ e ∈ unionEdgeFinset w {i, j}, 2 ≤ totalEdgeMult w {i, j} e)
    (hcard : (unionVertexFinset w {i, j}).card = p i + p j) :
    IsTreePair (w i) (w j) ∨ IsUnicyclicPair (w i) (w j) := by
  have hshare : ¬ Disjoint (w i).edgeFinset (w j).edgeFinset :=
    (isEdgeConnectedFamily_pair_iff w hij).mp hconn
  have hunionE : unionEdgeFinset w {i, j} = (w i).edgeFinset ∪ (w j).edgeFinset := by
    ext e; simp [unionEdgeFinset]
  have hunionV : unionVertexFinset w {i, j} = (w i).vertexFinset ∪ (w j).vertexFinset := by
    ext v; simp [unionVertexFinset]
  have hmult' : ∀ e ∈ (w i).edgeFinset ∪ (w j).edgeFinset,
      2 ≤ (w i).edgeMult e + (w j).edgeMult e := fun e he ↦ by
    simpa [totalEdgeMult, hij] using hmult e (hunionE ▸ he)
  exact tree_or_unicyclic_of_pair hp_i hp_j hshare hmult' (hunionV ▸ hcard)

end EulerClassification

end ProbabilityTheory
