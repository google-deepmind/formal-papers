/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.SimplicialComplex.Contiguity
public import PaperLib.AlgebraicTopology.SimplicialComplex.ContiguityRealization
public import TauCeti.AlgebraicTopology.SimplicialComplex.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.LinkStar

/-!
# Maximal Simplices, Vertex-Support Strictness, and Simplicial Connectedness

Maximal simplices (facets), vertex-support strictness under deletion and link, and combinatorial
and topological connectedness on weak geometric realizations for `PreAbstractSimplicialComplex` and
`AbstractSimplicialComplex`, formalized under standard Lean axioms.

## Main definitions

- `PreAbstractSimplicialComplex.IsMaximalSimplex`,
  `AbstractSimplicialComplex.IsMaximalSimplex`: maximal simplices (facets) of simplicial
  precomplexes and abstract simplicial complexes.
- `AbstractSimplicialComplex.IsConnected`: combinatorial edge-connectedness of an abstract
  simplicial complex.

## Main results

- `PreAbstractSimplicialComplex.exists_maximalSimplex_supset`,
  `PreAbstractSimplicialComplex.isMaximalSimplex_map_iff`,
  `PreAbstractSimplicialComplex.isMaximalSimplex_link_singleton_iff`: existence and permanence of
  maximal simplices under finite complexes, injective relabeling, vertex links, and deletions.
- `PreAbstractSimplicialComplex.vertices_simplex`,
  `PreAbstractSimplicialComplex.vertices_deletion_singleton_ssubset`,
  `PreAbstractSimplicialComplex.vertices_link_singleton_ssubset`,
  `PreAbstractSimplicialComplex.isConnected_closedStar_singleton`,
  `PreAbstractSimplicialComplex.isConnected_sup_of_not_disjoint`,
  `PreAbstractSimplicialComplex.isConnected_sup_iff_inter_nonempty`,
  `PreAbstractSimplicialComplex.not_isConnected_sup_of_disjoint`: active vertex-support formulas
  and connectedness criteria for closed stars and unions.
- `PreAbstractSimplicialComplex.IsConnected.connectedSpace_realization`,
  `PreAbstractSimplicialComplex.connectedSpace_realization_iff_isConnected`,
  `AbstractSimplicialComplex.IsConnected.connectedSpace_realization`,
  `AbstractSimplicialComplex.connectedSpace_realization_iff_isConnected`: equivalence between
  combinatorial connectedness and connectedness (and path-connectedness) of weak geometric
  realizations.

## References

- James R. Munkres, *Elements of Algebraic Topology*, CRC Press, 2018 (doi:10.1201/9780429493911).
- Edwin H. Spanier, *Algebraic Topology*, Springer, 1981 (doi:10.1007/978-1-4684-9322-1).
- Dmitry N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2007
  (doi:10.1007/978-3-540-71962-5).
* Kengo Okura, *On the Homotopy Type of the Polyhedral Join over the Independence Complex of a
  Forest*, arXiv:2303.11984 (2023) (source licensed under CC BY 4.0).
-/

public section

/-! ### 1. Maximal simplices of simplicial complexes -/

namespace PreAbstractSimplicialComplex
section MaximalSimplex

variable {ι : Type*}

/-- A face `σ` of `K` is **maximal** (a facet) when `σ ∈ K` and no face strictly contains `σ`.
-/
def IsMaximalSimplex (K : PreAbstractSimplicialComplex ι) (σ : Finset ι) : Prop :=
  σ ∈ K ∧ ∀ τ ∈ K, σ ⊆ τ → τ = σ

/-- Definitional characterization of `PreAbstractSimplicialComplex.IsMaximalSimplex`. -/
theorem isMaximalSimplex_def (K : PreAbstractSimplicialComplex ι) (σ : Finset ι) :
    K.IsMaximalSimplex σ ↔ σ ∈ K ∧ ∀ τ ∈ K, σ ⊆ τ → τ = σ := Iff.rfl

/-- Unfolding equivalence for `PreAbstractSimplicialComplex.IsMaximalSimplex`. -/
theorem isMaximalSimplex_iff {K : PreAbstractSimplicialComplex ι} {σ : Finset ι} :
    K.IsMaximalSimplex σ ↔ σ ∈ K ∧ ∀ τ ∈ K, σ ⊆ τ → τ = σ := Iff.rfl

/-- A maximal simplex of `K` is a face of `K`. -/
theorem IsMaximalSimplex.mem {K : PreAbstractSimplicialComplex ι} {σ : Finset ι}
    (h : K.IsMaximalSimplex σ) : σ ∈ K := h.1

/-- Any face containing a maximal simplex equals it. -/
theorem IsMaximalSimplex.eq_of_subset {K : PreAbstractSimplicialComplex ι} {σ τ : Finset ι}
    (h : K.IsMaximalSimplex σ) (hτ : τ ∈ K) (hστ : σ ⊆ τ) : τ = σ := h.2 τ hτ hστ

/-- Every maximal simplex of a simplicial precomplex is nonempty. -/
theorem IsMaximalSimplex.nonempty {K : PreAbstractSimplicialComplex ι} {σ : Finset ι}
    (h : K.IsMaximalSimplex σ) : σ.Nonempty := (K.isRelLowerSet_faces h.1).1

/-- Identification of `IsMaximalSimplex` with `Maximal (· ∈ K)`. -/
theorem isMaximalSimplex_iff_maximal {K : PreAbstractSimplicialComplex ι} {σ : Finset ι} :
    K.IsMaximalSimplex σ ↔ Maximal (· ∈ K) σ :=
  ⟨fun ⟨hσ, hmax⟩ ↦ ⟨hσ, fun _ hτ hsub ↦ (hmax _ hτ hsub).subset⟩,
   fun ⟨hσ, hmax⟩ ↦ ⟨hσ, fun _ hτ hsub ↦ Finset.Subset.antisymm (hmax hτ hsub) hsub⟩⟩

/-- The void precomplex `⊥` has no maximal simplices. -/
@[simp] theorem not_isMaximalSimplex_bot (σ : Finset ι) :
    ¬ (⊥ : PreAbstractSimplicialComplex ι).IsMaximalSimplex σ := fun h ↦ h.1

/-- A simplex `simplex V` has a unique maximal simplex `V` whenever `V` is nonempty. -/
@[simp] theorem isMaximalSimplex_simplex_iff {V σ : Finset ι} :
    (simplex V).IsMaximalSimplex σ ↔ V.Nonempty ∧ σ = V := by
  refine ⟨fun ⟨hmem, hmax⟩ ↦ ?_, ?_⟩
  · obtain ⟨hσne, hσV⟩ := mem_simplex.mp hmem
    exact ⟨hσne.mono hσV, (hmax V (self_mem_simplex.mpr (hσne.mono hσV)) hσV).symm⟩
  · rintro ⟨hV, rfl⟩
    exact ⟨self_mem_simplex.mpr hV,
      fun _ hτ hsub ↦ Finset.Subset.antisymm (mem_simplex.mp hτ).2 hsub⟩

/-- Every face of a complex with finitely many faces is contained in a maximal simplex. -/
theorem exists_maximalSimplex_supset_of_finite {K : PreAbstractSimplicialComplex ι}
    (hK : K.faces.Finite) {σ : Finset ι} (hσ : σ ∈ K) :
    ∃ τ, K.IsMaximalSimplex τ ∧ σ ⊆ τ :=
  let ⟨τ, hστ, hmax⟩ := hK.exists_le_maximal hσ
  ⟨τ, isMaximalSimplex_iff_maximal.mpr hmax, hστ⟩

/-- Every face of a finite complex is contained in a maximal simplex. -/
theorem exists_maximalSimplex_supset {K : PreAbstractSimplicialComplex ι} (hK : K.IsFinite)
    {σ : Finset ι} (hσ : σ ∈ K) : ∃ τ, K.IsMaximalSimplex τ ∧ σ ⊆ τ :=
  exists_maximalSimplex_supset_of_finite (isFinite_iff_faces_finite.mp hK) hσ

/-- Injective relabeling preserves and reflects maximal simplices. -/
@[simp] theorem isMaximalSimplex_map_iff {κ : Type*} [DecidableEq κ]
    {K : PreAbstractSimplicialComplex ι} {f : ι → κ} (hf : Function.Injective f) {σ : Finset ι} :
    (K.map f).IsMaximalSimplex (σ.image f) ↔ K.IsMaximalSimplex σ := by
  refine ⟨fun ⟨hmem, hmax⟩ ↦ ⟨?_, fun τ hτ hστ ↦ ?_⟩, fun ⟨hσ, hmax⟩ ↦ ⟨?_, fun ω hω hsub ↦ ?_⟩⟩
  · obtain ⟨σ', hσ', hEq⟩ := mem_map_iff.mp hmem; rwa [(Finset.image_inj hf).mp hEq] at hσ'
  · exact (Finset.image_inj hf).mp (hmax (τ.image f)
      (mem_map_iff.mpr ⟨τ, hτ, rfl⟩) (Finset.image_subset_image hστ))
  · exact mem_map_iff.mpr ⟨σ, hσ, rfl⟩
  · obtain ⟨τ, hτ, rfl⟩ := mem_map_iff.mp hω
    rw [hmax τ hτ ((Finset.image_subset_image_iff hf).mp hsub)]

/-- Every maximal simplex of an injective image `K.map f` is the image of a maximal simplex of
`K`. -/
theorem exists_of_isMaximalSimplex_map {κ : Type*} [DecidableEq κ]
    {K : PreAbstractSimplicialComplex ι} {f : ι → κ} (hf : Function.Injective f)
    {τ : Finset κ} (hτ : (K.map f).IsMaximalSimplex τ) :
    ∃ σ, K.IsMaximalSimplex σ ∧ σ.image f = τ := by
  obtain ⟨σ, _, rfl⟩ := mem_map_iff.mp hτ.1; exact ⟨σ, (isMaximalSimplex_map_iff hf).mp hτ, rfl⟩

/-- `σ` is a maximal simplex of `K.link {v}` iff `σ.Nonempty`, `v ∉ σ`, and `insert v σ` is a
maximal simplex of `K`. -/
theorem isMaximalSimplex_link_singleton_iff [DecidableEq ι] {K : PreAbstractSimplicialComplex ι}
    {v : ι} {σ : Finset ι} :
    (K.link {v}).IsMaximalSimplex σ ↔ σ.Nonempty ∧ v ∉ σ ∧ K.IsMaximalSimplex (insert v σ) := by
  constructor
  · intro ⟨hmem, hmax⟩
    have hσne : σ.Nonempty := ((K.link {v}).isRelLowerSet_faces hmem).1
    obtain ⟨_, hdis, hσv⟩ := mem_link.mp hmem
    have hvσ : v ∉ σ := Finset.disjoint_singleton_right.mp hdis
    refine ⟨hσne, hvσ, by rwa [Finset.insert_eq, Finset.union_comm], fun τ hτ hsub ↦ ?_⟩
    have hvτ : v ∈ τ := hsub (Finset.mem_insert_self v σ)
    have hσε : σ ⊆ τ.erase v :=
      Finset.subset_erase.mpr ⟨(Finset.insert_subset_iff.mp hsub).2, hvσ⟩
    have hlk_er : τ.erase v ∈ K.link {v} := mem_link.mpr
      ⟨(K.isRelLowerSet_faces hτ).2 (Finset.erase_subset v τ) (hσne.mono hσε),
       Finset.disjoint_singleton_right.mpr (Finset.notMem_erase v τ),
       by rwa [Finset.union_comm, ← Finset.insert_eq, Finset.insert_erase hvτ]⟩
    rw [← Finset.insert_erase hvτ, hmax (τ.erase v) hlk_er hσε]
  · rintro ⟨hσne, hvσ, hins, hmax⟩
    refine ⟨mem_link_nonempty.mpr ⟨hσne, Finset.disjoint_singleton_right.mpr hvσ, by
        rwa [Finset.union_comm, ← Finset.insert_eq]⟩, fun τ hτ hστ ↦ ?_⟩
    have hvτ : v ∉ τ := Finset.disjoint_singleton_right.mp (mem_link.mp hτ).2.1
    have hτv : insert v τ ∈ K := by
      rw [Finset.insert_eq, Finset.union_comm]; exact (mem_link.mp hτ).2.2
    have heq := hmax (insert v τ) hτv (Finset.insert_subset_insert v hστ)
    simpa only [Finset.erase_insert hvτ, Finset.erase_insert hvσ] using
      congrArg (fun s : Finset ι ↦ s.erase v) heq

/-- A maximal simplex of `K` not containing `τ` remains maximal in `K.deletion τ`. -/
theorem isMaximalSimplex_deletion_of_isMaximalSimplex
    {K : PreAbstractSimplicialComplex ι} {τ σ : Finset ι} (hσ : K.IsMaximalSimplex σ)
    (hsub : ¬ τ ⊆ σ) : (K.deletion τ).IsMaximalSimplex σ :=
  ⟨mem_deletion.mpr ⟨hσ.1, hsub⟩, fun ω hω hσω ↦ hσ.2 ω (mem_deletion.mp hω).1 hσω⟩

end MaximalSimplex
end PreAbstractSimplicialComplex

namespace AbstractSimplicialComplex
section MaximalSimplex

variable {ι : Type*}

/-- A face `σ` of `K` is **maximal** when no face of `K` strictly contains `σ`. -/
def IsMaximalSimplex (K : AbstractSimplicialComplex ι) (σ : Finset ι) : Prop :=
  K.toPreAbstractSimplicialComplex.IsMaximalSimplex σ

/-- Definitional bridge to `PreAbstractSimplicialComplex.IsMaximalSimplex`. -/
theorem isMaximalSimplex_def (K : AbstractSimplicialComplex ι) (σ : Finset ι) :
    K.IsMaximalSimplex σ ↔ K.toPreAbstractSimplicialComplex.IsMaximalSimplex σ := Iff.rfl

/-- Unfolding characterization of `AbstractSimplicialComplex.IsMaximalSimplex`. -/
theorem isMaximalSimplex_iff {K : AbstractSimplicialComplex ι} {σ : Finset ι} :
    K.IsMaximalSimplex σ ↔ σ ∈ K ∧ ∀ τ ∈ K, σ ⊆ τ → τ = σ := Iff.rfl

/-- The underlying precomplex has `σ` as a maximal simplex iff `K` does. -/
@[simp, grind =] theorem toPreAbstractSimplicialComplex_isMaximalSimplex
    (K : AbstractSimplicialComplex ι) (σ : Finset ι) :
    K.toPreAbstractSimplicialComplex.IsMaximalSimplex σ ↔ K.IsMaximalSimplex σ := Iff.rfl

/-- Every face of an abstract simplicial complex with finitely many faces lies in a maximal
simplex. -/
theorem exists_maximalSimplex_supset {K : AbstractSimplicialComplex ι} (hK : K.faces.Finite)
    {σ : Finset ι} (hσ : σ ∈ K) : ∃ τ, K.IsMaximalSimplex τ ∧ σ ⊆ τ :=
  PreAbstractSimplicialComplex.exists_maximalSimplex_supset_of_finite hK hσ

end MaximalSimplex
end AbstractSimplicialComplex

/-! ### 2. Vertex supports, deletion/link strictness, and connectedness -/

namespace PreAbstractSimplicialComplex
section SupportAndConnected

variable {ι : Type*}

/-- The active vertex set of `simplex V` is `V`. -/
@[simp] theorem vertices_simplex (V : Finset ι) : (simplex V).vertices = (V : Set ι) := by
  ext v; simp [mem_vertices]

/-- The active vertex set of a union `K ⊔ L` is the union of active vertex sets. -/
@[simp] theorem vertices_sup (K L : PreAbstractSimplicialComplex ι) :
    (K ⊔ L).vertices = K.vertices ∪ L.vertices := by
  ext v; simp only [mem_vertices, Set.mem_union]; rfl

/-- The active vertex set of an intersection `K ⊓ L` is the intersection of active vertex sets. -/
@[simp] theorem vertices_inf (K L : PreAbstractSimplicialComplex ι) :
    (K ⊓ L).vertices = K.vertices ∩ L.vertices := by ext v; simp [mem_vertices]

/-- Mapping vertices pushes forward active vertex sets. -/
@[simp] theorem vertices_map {κ : Type*} [DecidableEq κ] (K : PreAbstractSimplicialComplex ι)
    (f : ι → κ) : (K.map f).vertices = f '' K.vertices := by
  ext w
  refine ⟨fun hw ↦ ?_, by
    rintro ⟨v, hv, rfl⟩
    exact mem_vertices.mpr
      (mem_map_iff.mpr ⟨{v}, mem_vertices.mp hv, Finset.image_singleton f v⟩)⟩
  obtain ⟨σ, hσ, hσw⟩ := mem_map_iff.mp (mem_vertices.mp hw)
  obtain ⟨v, hv⟩ := (K.isRelLowerSet_faces hσ).1
  exact ⟨v, mem_vertices_of_mem hσ hv, by simpa [hσw] using Finset.mem_image_of_mem f hv⟩

/-- Any deletion of a finite precomplex is finite. -/
theorem IsFinite.deletion {K : PreAbstractSimplicialComplex ι} (hK : K.IsFinite)
    (σ : Finset ι) : (K.deletion σ).IsFinite := hK.mono deletion_le

/-- Any link in a finite precomplex is finite. -/
theorem IsFinite.link [DecidableEq ι] {K : PreAbstractSimplicialComplex ι} (hK : K.IsFinite)
    (σ : Finset ι) : (K.link σ).IsFinite := hK.mono link_le

/-- Deleting `{v}` removes `v` from the active vertex set. -/
@[simp] theorem vertices_deletion_singleton (K : PreAbstractSimplicialComplex ι)
    (v : ι) : (K.deletion {v}).vertices = K.vertices \ {v} := by
  ext w; simp only [mem_vertices, mem_deletion, Finset.singleton_subset_iff, Finset.mem_singleton,
    Set.mem_sdiff, Set.mem_singleton_iff]
  exact and_congr_right fun _ ↦ eq_comm.not

/-- Deleting an active vertex `v ∈ K.vertices` strictly shrinks the active vertex set. -/
theorem vertices_deletion_singleton_ssubset {K : PreAbstractSimplicialComplex ι}
    {v : ι} (hv : v ∈ K.vertices) : (K.deletion {v}).vertices ⊂ K.vertices := by
  rw [vertices_deletion_singleton]; exact ⟨Set.sdiff_subset, fun hsub ↦ (hsub hv).2 rfl⟩

/-- Deleting an active vertex from a finite precomplex strictly shrinks vertex cardinality. -/
theorem ncard_vertices_deletion_singleton_lt
    {K : PreAbstractSimplicialComplex ι} (hK : K.IsFinite) {v : ι} (hv : v ∈ K.vertices) :
    (K.deletion {v}).vertices.ncard < K.vertices.ncard :=
  Set.ncard_lt_ncard (vertices_deletion_singleton_ssubset hv) hK

/-- The active vertex set of `K.link {v}` is contained in `K.vertices \ {v}`. -/
theorem vertices_link_singleton_subset_sdiff [DecidableEq ι]
    (K : PreAbstractSimplicialComplex ι) (v : ι) : (K.link {v}).vertices ⊆ K.vertices \ {v} := by
  rw [← vertices_deletion_singleton]
  exact vertices_mono (link_le_deletion_of_nonempty (Finset.singleton_nonempty v))

/-- Taking the link of an active vertex `v ∈ K.vertices` strictly shrinks the active vertex set. -/
theorem vertices_link_singleton_ssubset [DecidableEq ι] {K : PreAbstractSimplicialComplex ι}
    {v : ι} (hv : v ∈ K.vertices) : (K.link {v}).vertices ⊂ K.vertices := by
  have hdel := vertices_deletion_singleton_ssubset hv
  rw [vertices_deletion_singleton] at hdel
  exact (vertices_link_singleton_subset_sdiff K v).trans_ssubset hdel

/-- Taking the link of an active vertex in a finite precomplex strictly shrinks vertex cardinality.
-/
theorem ncard_vertices_link_singleton_lt [DecidableEq ι] {K : PreAbstractSimplicialComplex ι}
    (hK : K.IsFinite) {v : ι} (hv : v ∈ K.vertices) :
    (K.link {v}).vertices.ncard < K.vertices.ncard :=
  Set.ncard_lt_ncard (vertices_link_singleton_ssubset hv) hK

/-- The closed star of an active vertex `v ∈ K.vertices` is connected. -/
theorem isConnected_closedStar_singleton [DecidableEq ι] {K : PreAbstractSimplicialComplex ι}
    {v : ι} (hv : v ∈ K.vertices) : (K.closedStar {v}).IsConnected :=
  (isCone_closedStar (mem_vertices.mp hv) (Finset.mem_singleton_self v)).isConnected

/-- Edge adjacency is monotone under subcomplex inclusion. -/
theorem Adj.mono [DecidableEq ι] {K L : PreAbstractSimplicialComplex ι} (hKL : K ≤ L)
    {u v : ι} (h : K.Adj u v) : L.Adj u v := hKL h

/-- Finite edge paths lift along subcomplex inclusions. -/
theorem reflTransGen_adj_mono [DecidableEq ι] {K L : PreAbstractSimplicialComplex ι}
    (hKL : K ≤ L) {u v : ι} (h : Relation.ReflTransGen K.Adj u v) :
    Relation.ReflTransGen L.Adj u v :=
  Relation.ReflTransGen.lift _ (fun _ _ hab ↦ hab.mono hKL) _ _ h

private theorem reflTransGen_adj_symm [DecidableEq ι] {K : PreAbstractSimplicialComplex ι}
    {u v : ι} (h : Relation.ReflTransGen K.Adj u v) : Relation.ReflTransGen K.Adj v u := by
  induction h with
  | refl => exact .refl
  | tail _ hbc ih => exact ih.head hbc.symm

/-- The union of two connected complexes sharing at least one active vertex is connected. -/
theorem isConnected_sup_of_not_disjoint [DecidableEq ι]
    {K₁ K₂ : PreAbstractSimplicialComplex ι} (hK₁ : K₁.IsConnected) (hK₂ : K₂.IsConnected)
    (hne : (K₁.vertices ∩ K₂.vertices).Nonempty) : (K₁ ⊔ K₂).IsConnected := by
  obtain ⟨w, hw₁, hw₂⟩ := hne
  refine ⟨⟨w, Or.inl hw₁⟩, fun u hu v hv ↦ ?_⟩
  rw [vertices_sup] at hu hv
  have hpath : ∀ x ∈ K₁.vertices ∪ K₂.vertices, Relation.ReflTransGen (K₁ ⊔ K₂).Adj x w := by
    rintro x (hx₁ | hx₂)
    · exact reflTransGen_adj_mono le_sup_left (hK₁.2 x hx₁ w hw₁)
    · exact reflTransGen_adj_mono le_sup_right (hK₂.2 x hx₂ w hw₂)
  exact (hpath u hu).trans (reflTransGen_adj_symm (hpath v hv))

/-- Two precomplexes have void intersection iff their active vertex sets are disjoint. -/
theorem inf_eq_bot_iff_disjoint_vertices {K₁ K₂ : PreAbstractSimplicialComplex ι} :
    K₁ ⊓ K₂ = ⊥ ↔ Disjoint K₁.vertices K₂.vertices := by
  rw [← vertices_eq_empty_iff, vertices_inf, Set.disjoint_iff_inter_eq_empty]

/-- The union of two nonvoid complexes with disjoint active vertex sets is disconnected. -/
theorem not_isConnected_sup_of_disjoint [DecidableEq ι]
    {K₁ K₂ : PreAbstractSimplicialComplex ι} (hK₁ : K₁ ≠ ⊥) (hK₂ : K₂ ≠ ⊥)
    (hdis : Disjoint K₁.vertices K₂.vertices) : ¬ (K₁ ⊔ K₂).IsConnected := by
  intro hconn
  obtain ⟨u, hu⟩ := vertices_nonempty_iff.mpr hK₁
  obtain ⟨v, hv⟩ := vertices_nonempty_iff.mpr hK₂
  have hpath := hconn.2 u (by rw [vertices_sup]; exact Or.inl hu)
    v (by rw [vertices_sup]; exact Or.inr hv)
  have hstay : ∀ w, Relation.ReflTransGen (K₁ ⊔ K₂).Adj u w → w ∈ K₁.vertices := by
    intro w hw
    induction hw with
    | refl => exact hu
    | @tail b c _ hbc ih =>
      rcases hbc with h₁ | h₂
      · exact mem_vertices_of_mem h₁ (Finset.mem_insert_of_mem (Finset.mem_singleton_self c))
      · exact False.elim (Set.disjoint_left.mp hdis ih
          (mem_vertices_of_mem h₂ (Finset.mem_insert_self b {c})))
  exact Set.disjoint_left.mp hdis (hstay v hpath) hv

/-- The union of two nonvoid complexes with void intersection `K₁ ⊓ K₂ = ⊥` is disconnected. -/
theorem not_isConnected_sup_of_inf_eq_bot [DecidableEq ι]
    {K₁ K₂ : PreAbstractSimplicialComplex ι} (hK₁ : K₁ ≠ ⊥) (hK₂ : K₂ ≠ ⊥)
    (hinf : K₁ ⊓ K₂ = ⊥) : ¬ (K₁ ⊔ K₂).IsConnected :=
  not_isConnected_sup_of_disjoint hK₁ hK₂ (inf_eq_bot_iff_disjoint_vertices.mp hinf)

/-- The union of two connected complexes is connected iff their active vertex sets meet. -/
theorem isConnected_sup_iff_inter_nonempty [DecidableEq ι]
    {K₁ K₂ : PreAbstractSimplicialComplex ι} (hK₁ : K₁.IsConnected) (hK₂ : K₂.IsConnected) :
    (K₁ ⊔ K₂).IsConnected ↔ (K₁.vertices ∩ K₂.vertices).Nonempty :=
  ⟨fun hconn ↦ Set.ne_empty_iff_nonempty.mp fun hemp ↦
    not_isConnected_sup_of_disjoint hK₁.ne_bot hK₂.ne_bot
      (Set.disjoint_iff_inter_eq_empty.mpr hemp) hconn,
   isConnected_sup_of_not_disjoint hK₁ hK₂⟩

/-- The union of two connected complexes is connected iff their intersection is nonvoid. -/
theorem isConnected_sup_iff_inf_ne_bot [DecidableEq ι]
    {K₁ K₂ : PreAbstractSimplicialComplex ι} (hK₁ : K₁.IsConnected) (hK₂ : K₂.IsConnected) :
    (K₁ ⊔ K₂).IsConnected ↔ K₁ ⊓ K₂ ≠ ⊥ := by
  rw [isConnected_sup_iff_inter_nonempty hK₁ hK₂, ← Set.ne_empty_iff_nonempty, ne_eq,
    ← Set.disjoint_iff_inter_eq_empty, ← inf_eq_bot_iff_disjoint_vertices]

/-- A precomplex `K` is connected iff its active-vertex complex `K.vertexComplex` is. -/
theorem isConnected_vertexComplex_iff [DecidableEq ι] (K : PreAbstractSimplicialComplex ι) :
    K.vertexComplex.toPreAbstractSimplicialComplex.IsConnected ↔ K.IsConnected := by
  refine ⟨fun ⟨⟨u, _⟩, hpath⟩ ↦ ⟨⟨u.val, u.property⟩, fun a ha b hb ↦ ?_⟩,
    fun ⟨⟨u, hu⟩, hpath⟩ ↦ ⟨⟨⟨u, hu⟩, K.vertexComplex.singleton_mem ⟨u, hu⟩⟩, fun a _ b _ ↦ ?_⟩⟩
  · exact Relation.ReflTransGen.lift Subtype.val (fun _ _ hab ↦ by
      simpa [adj_iff, Finset.image_insert, Finset.image_singleton] using hab) _ _
      (hpath ⟨a, ha⟩ (K.vertexComplex.singleton_mem ⟨a, ha⟩)
        ⟨b, hb⟩ (K.vertexComplex.singleton_mem ⟨b, hb⟩))
  · have hl : ∀ {x y : ι} (hx : x ∈ K.vertices), Relation.ReflTransGen K.Adj x y →
        ∀ (hy : y ∈ K.vertices), Relation.ReflTransGen
          K.vertexComplex.toPreAbstractSimplicialComplex.Adj ⟨x, hx⟩ ⟨y, hy⟩ := by
      intro x y hx hxy
      induction hxy with
      | refl => intro _; exact .refl
      | @tail _ _ _ hbc ih => exact fun _ ↦ (ih hbc.left_mem_vertices).tail (by
          simpa [adj_iff, Finset.image_insert, Finset.image_singleton] using hbc)
    exact hl a.property (hpath a.val a.property b.val b.property) b.property

end SupportAndConnected
end PreAbstractSimplicialComplex

/-! ### 3. Topological connectedness on weak realizations -/

namespace AbstractSimplicialComplex
section Connected

variable {ι : Type*} [DecidableEq ι]

/-- An abstract simplicial complex is **connected** when its underlying precomplex is connected. -/
def IsConnected (K : AbstractSimplicialComplex ι) : Prop :=
  K.toPreAbstractSimplicialComplex.IsConnected

/-- Definitional bridge to `PreAbstractSimplicialComplex.IsConnected`. -/
theorem isConnected_def (K : AbstractSimplicialComplex ι) :
    K.IsConnected ↔ K.toPreAbstractSimplicialComplex.IsConnected := Iff.rfl

/-- Explicit vertex-path characterization of `AbstractSimplicialComplex.IsConnected`. -/
theorem isConnected_iff {K : AbstractSimplicialComplex ι} :
    K.IsConnected ↔ Nonempty ι ∧
      ∀ u v : ι, Relation.ReflTransGen K.toPreAbstractSimplicialComplex.Adj u v := by
  have huniv : K.toPreAbstractSimplicialComplex.vertices = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun v ↦ K.singleton_mem v
  rw [isConnected_def, PreAbstractSimplicialComplex.isConnected_iff, huniv]
  simp [Set.nonempty_iff_univ_nonempty]

/-- The underlying precomplex of `K` is connected iff `K` is. -/
@[simp, grind =] theorem toPreAbstractSimplicialComplex_isConnected
    (K : AbstractSimplicialComplex ι) :
    K.toPreAbstractSimplicialComplex.IsConnected ↔ K.IsConnected := Iff.rfl

end Connected
end AbstractSimplicialComplex

namespace PreAbstractSimplicialComplex
section RealizationConnected

open AbstractSimplicialComplex

variable {ι : Type*}

private theorem joined_faceInclusion (K : AbstractSimplicialComplex ι)
    (σ : TauCeti.SetLike.Face K) (a b : StandardSimplex σ.val) :
    Joined (faceInclusion K σ a) (faceInclusion K σ b) :=
  ⟨{ toFun := fun t ↦ faceInclusion K σ (StandardSimplex.lineMap a b t)
     continuous_toFun := (continuous_faceInclusion K σ).comp <| continuous_induced_rng.mpr <|
       continuous_pi fun w ↦
         (by fun_prop : Continuous fun t : unitInterval ↦
           (1 - (t : ℝ)) * a.val w + (t : ℝ) * b.val w).congr fun t ↦ by
             simp [StandardSimplex.coe_lineMap, AffineMap.lineMap_apply_module,
               add_apply, smul_apply, smul_eq_mul]
     source' := by simp
     target' := by simp }⟩

private noncomputable def vertexStandardSimplex (σ : Finset ι) {v : ι} (hv : v ∈ σ) :
    StandardSimplex σ :=
  ⟨Finsupp.single v 1, by
    classical
    exact subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨v, hv, rfl⟩))⟩

private theorem faceInclusion_vertexStandardSimplex (K : AbstractSimplicialComplex ι)
    (σ : TauCeti.SetLike.Face K) {v : ι} (hv : v ∈ σ.val) :
    faceInclusion K σ (vertexStandardSimplex σ.val hv) = vertex K v :=
  Subtype.ext (by simp [vertexStandardSimplex])

private theorem joined_vertex_of_mem_support (K : AbstractSimplicialComplex ι)
    (x : Realization K) {v : ι} (hv : v ∈ x.val.support) : Joined x (vertex K v) := by
  let x₀ : StandardSimplex (carrier K x).val := ⟨x.val, mem_convexHull_carrier K x⟩
  have hv' : v ∈ (carrier K x).val := by rwa [carrier_val]
  rw [← (Subtype.ext (faceInclusion_val K (carrier K x) x₀) :
    faceInclusion K (carrier K x) x₀ = x),
    ← faceInclusion_vertexStandardSimplex K (carrier K x) hv']
  exact joined_faceInclusion K (carrier K x) x₀ (vertexStandardSimplex _ hv')

variable [DecidableEq ι]

private theorem joined_vertex_of_reflTransGen {K : AbstractSimplicialComplex ι} {u v : ι}
    (h : Relation.ReflTransGen K.toPreAbstractSimplicialComplex.Adj u v) :
    Joined (vertex K u) (vertex K v) := by
  induction h with
  | refl => exact Joined.refl _
  | @tail b c _ hbc ih =>
    refine ih.trans ?_
    let σ : TauCeti.SetLike.Face K := ⟨{b, c}, hbc⟩
    rw [← faceInclusion_vertexStandardSimplex K σ (Finset.mem_insert_self b {c}),
      ← faceInclusion_vertexStandardSimplex K σ
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self c))]
    exact joined_faceInclusion K σ _ _

/-- Combinatorial connectedness of `K` implies path-connectedness of `Realization K`. -/
theorem IsConnected.pathConnectedSpace_realization {K : AbstractSimplicialComplex ι}
    (hK : K.toPreAbstractSimplicialComplex.IsConnected) : PathConnectedSpace (Realization K) := by
  obtain ⟨v₀, _⟩ := hK.1
  refine ⟨⟨vertex K v₀⟩, fun x y ↦ ?_⟩
  obtain ⟨u, hu⟩ := (K.isRelLowerSet_faces (support_mem K x)).1
  obtain ⟨v, hv⟩ := (K.isRelLowerSet_faces (support_mem K y)).1
  exact ((joined_vertex_of_mem_support K x hu).trans
    (joined_vertex_of_reflTransGen (hK.2 u (K.singleton_mem u) v (K.singleton_mem v)))).trans
    (joined_vertex_of_mem_support K y hv).symm

/-- Combinatorial connectedness of `K` implies topological connectedness of `Realization K`. -/
theorem IsConnected.connectedSpace_realization {K : AbstractSimplicialComplex ι}
    (hK : K.toPreAbstractSimplicialComplex.IsConnected) : ConnectedSpace (Realization K) :=
  @PathConnectedSpace.connectedSpace _ _ hK.pathConnectedSpace_realization

/-- `Realization K` is topologically connected iff `K` is combinatorially connected. -/
theorem connectedSpace_realization_iff_isConnected {K : AbstractSimplicialComplex ι} :
    ConnectedSpace (Realization K) ↔ K.toPreAbstractSimplicialComplex.IsConnected := by
  refine ⟨fun hconn ↦ ?_, IsConnected.connectedSpace_realization⟩
  have : ConnectedSpace (Realization K) := hconn
  obtain ⟨x⟩ := (inferInstance : Nonempty (Realization K))
  obtain ⟨u₀, _⟩ := (K.isRelLowerSet_faces (support_mem K x)).1
  refine ⟨⟨u₀, K.singleton_mem u₀⟩, fun u _ v _ ↦ ?_⟩
  let C : Set ι := {w | Relation.ReflTransGen K.toPreAbstractSimplicialComplex.Adj u w}
  let U : Set (Realization K) := {z | ∀ w ∈ z.val.support, w ∈ C}
  have hpre : ∀ σ : TauCeti.SetLike.Face K,
      faceInclusion K σ ⁻¹' U = Set.univ ∨ faceInclusion K σ ⁻¹' U = ∅ := by
    intro σ
    obtain ⟨w₀, hw₀⟩ := (K.isRelLowerSet_faces σ.property).1
    by_cases hwC : w₀ ∈ C
    · refine Or.inl (Set.eq_univ_of_forall fun y w hw ↦ ?_)
      change w ∈ (faceInclusion K σ y).val.support at hw
      rw [faceInclusion_val] at hw
      exact Relation.ReflTransGen.tail hwC
        ((K.isRelLowerSet_faces σ.property).2 (Finset.insert_subset hw₀
          (Finset.singleton_subset_iff.mpr (StandardSimplex.support_subset y hw)))
          (Finset.insert_nonempty w₀ {w}))
    · refine Or.inr (Set.eq_empty_of_forall_notMem fun y hy ↦ ?_)
      obtain ⟨w, hw⟩ := (K.isRelLowerSet_faces (support_mem K (faceInclusion K σ y))).1
      have hw' : w ∈ y.val.support := by rwa [← faceInclusion_val K σ y]
      exact hwC (Relation.ReflTransGen.tail (hy w hw) ((K.isRelLowerSet_faces σ.property).2
        (Finset.insert_subset (StandardSimplex.support_subset y hw')
          (Finset.singleton_subset_iff.mpr hw₀)) (Finset.insert_nonempty w {w₀})))
  have hclosed : IsClosed U := isClosed_iff_faceInclusion.mpr fun σ ↦ by
    rcases hpre σ with h | h <;> simp [h]
  have hopen : IsOpen U := by
    rw [isOpen_iSup_iff]; intro σ; rw [isOpen_coinduced]; rcases hpre σ with h | h <;> simp [h]
  have huU : vertex K u ∈ U := fun w hw ↦ by
    rw [support_vertex, Finset.mem_singleton] at hw; subst hw; exact .refl
  have hUniv : U = Set.univ := (isClopen_iff.mp ⟨hclosed, hopen⟩).resolve_left
    (Set.Nonempty.ne_empty ⟨vertex K u, huU⟩)
  exact (hUniv ▸ Set.mem_univ (vertex K v)) v (by rw [support_vertex]; simp)

/-- Combinatorial connectedness of `K` implies path-connectedness of `Realization K.vertexComplex`.
-/
theorem IsConnected.pathConnectedSpace_realization_vertexComplex
    {K : PreAbstractSimplicialComplex ι} (hK : K.IsConnected) :
    PathConnectedSpace (Realization K.vertexComplex) :=
  IsConnected.pathConnectedSpace_realization ((isConnected_vertexComplex_iff K).mpr hK)

/-- Combinatorial connectedness of `K` implies topological connectedness of
`Realization K.vertexComplex`. -/
theorem IsConnected.connectedSpace_realization_vertexComplex
    {K : PreAbstractSimplicialComplex ι} (hK : K.IsConnected) :
    ConnectedSpace (Realization K.vertexComplex) :=
  @PathConnectedSpace.connectedSpace _ _ hK.pathConnectedSpace_realization_vertexComplex

/-- `Realization K.vertexComplex` is topologically connected iff `K` is combinatorially connected.
-/
theorem connectedSpace_realization_vertexComplex_iff {K : PreAbstractSimplicialComplex ι} :
    ConnectedSpace (Realization K.vertexComplex) ↔ K.IsConnected :=
  connectedSpace_realization_iff_isConnected.trans (isConnected_vertexComplex_iff K)

end RealizationConnected
end PreAbstractSimplicialComplex

namespace AbstractSimplicialComplex
section RealizationConnected

variable {ι : Type*} [DecidableEq ι]

/-- Combinatorial connectedness of `K` implies path-connectedness of `Realization K`. -/
theorem IsConnected.pathConnectedSpace_realization {K : AbstractSimplicialComplex ι}
    (hK : K.IsConnected) : PathConnectedSpace (Realization K) :=
  PreAbstractSimplicialComplex.IsConnected.pathConnectedSpace_realization hK

/-- Combinatorial connectedness of `K` implies topological connectedness of `Realization K`. -/
theorem IsConnected.connectedSpace_realization {K : AbstractSimplicialComplex ι}
    (hK : K.IsConnected) : ConnectedSpace (Realization K) :=
  PreAbstractSimplicialComplex.IsConnected.connectedSpace_realization hK

/-- `Realization K` is topologically connected iff `K` is combinatorially connected. -/
theorem connectedSpace_realization_iff_isConnected {K : AbstractSimplicialComplex ι} :
    ConnectedSpace (Realization K) ↔ K.IsConnected :=
  PreAbstractSimplicialComplex.connectedSpace_realization_iff_isConnected

end RealizationConnected
end AbstractSimplicialComplex
