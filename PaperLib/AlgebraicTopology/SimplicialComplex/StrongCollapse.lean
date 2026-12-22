module

public import PaperLib.AlgebraicTopology.SimplicialComplex.CliqueComplex
public import PaperLib.AlgebraicTopology.SimplicialComplex.Contiguity
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Collapse.DominatedVertex

/-!
# Strong Collapses and One-Dimensional Trees

Vertex domination, elementary strong collapses, strong collapsibility via strong collapses to a
point, one-dimensional graph complexes `PaperLib.SimpleGraph.graphComplex`, and the equivalence
between strong collapsibility and trees for finite one-dimensional simplicial complexes.

## Main declarations

- `PaperLib.PreAbstractSimplicialComplex.IsDominatedBy`,
  `PaperLib.PreAbstractSimplicialComplex.isDominatedBy_def`,
  `PaperLib.PreAbstractSimplicialComplex.isDominatedBy_iff`,
  `PaperLib.PreAbstractSimplicialComplex.IsFinite.isDominatedBy_iff_maximal`,
  `PaperLib.PreAbstractSimplicialComplex.isDominatedBy_iff_isCone_link`,
  `PaperLib.PreAbstractSimplicialComplex.isDominatedBy_of_areContiguous_id`.
- `PaperLib.PreAbstractSimplicialComplex.ElementaryStrongCollapsesTo`,
  `PaperLib.PreAbstractSimplicialComplex.StrongCollapsesTo`,
  `PaperLib.PreAbstractSimplicialComplex.ElementaryStrongCollapsesTo.sameStrongHomotopyType`,
  `PaperLib.PreAbstractSimplicialComplex.ElementaryStrongCollapsesTo.collapsesTo`,
  `PaperLib.PreAbstractSimplicialComplex.StrongCollapsesTo.sameStrongHomotopyType`,
  `PaperLib.PreAbstractSimplicialComplex.StrongCollapsesTo.collapsesTo`.
- `PaperLib.PreAbstractSimplicialComplex.IsFinite.strongCollapsesTo_point_iff_isStronglyCollapsible`
- `PaperLib.SimpleGraph.graphComplex`, `PaperLib.SimpleGraph.mem_graphComplex_iff`,
  `PaperLib.SimpleGraph.oneSkeleton_graphComplex`,
  `PaperLib.SimpleGraph.isConnected_graphComplex_iff`.
- `PaperLib.PreAbstractSimplicialComplex.isStronglyCollapsible_iff_isTree_of_card_le_two`,
  `isAcyclic_oneSkeleton_of_isStronglyCollapsible_of_card_le_two` (in
  `PaperLib.PreAbstractSimplicialComplex`), and
  `PaperLib.SimpleGraph.isStronglyCollapsible_graphComplex_iff_isTree`.
- Concrete `Fin 2` and `Fin 3` witnesses:
  `PaperLib.SimpleGraph.isStronglyCollapsible_graphComplex_pathGraph_three`,
  `PaperLib.SimpleGraph.not_isStronglyCollapsible_graphComplex_cycleGraph_three`,
  `PaperLib.SimpleGraph.not_isStronglyCollapsible_graphComplex_bot_fin_two`,
  `PaperLib.PreAbstractSimplicialComplex.isStronglyCollapsible_top_fin_three`,
  `PaperLib.PreAbstractSimplicialComplex.isDominatedBy_top_fin_three_zero_one`.

## References

- J. A. Barmak and E. G. Minian, *Strong homotopy types, nerves and collapses*,
  Discrete Comput. Geom. **47** (2012), 301–328, doi:10.1007/s00454-011-9357-5.
- J. A. Barmak, *Algebraic Topology of Finite Topological Spaces and Applications*,
  Lecture Notes in Math., vol. 2032, Springer, 2011, doi:10.1007/978-3-642-22003-6.
- D. Fernández-Ternero, E. Macías-Virgós, E. Minuz, and J. A. Vilches,
  *Simplicial Lusternik--Schnirelmann category*, Publ. Mat. **63** (2019), 265–293,
  doi:10.5565/publmat6311909.
* Nursultan Kuanyshov, Islam Yeginbay, *Arboricity and Simplicial Geometric Category of Wedges
  and Joins of Graphs*, arXiv:2609.20606 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.PreAbstractSimplicialComplex

open _root_.PreAbstractSimplicialComplex

/-! ### Vertex domination and elementary strong collapse -/

section Domination

variable {α : Type*}

/-- A vertex `v` is **dominated by** `u` in `K` when `v ∈ K.vertices`, `u ≠ v`, and adjoining `u`
to every face containing `v` yields a face of `K`. -/
@[expose] def IsDominatedBy [DecidableEq α] (K : PreAbstractSimplicialComplex α) (v u : α) :
    Prop :=
  v ∈ K.vertices ∧ u ≠ v ∧ ∀ ⦃σ : Finset α⦄, σ ∈ K → v ∈ σ → insert u σ ∈ K

/-- Definitional equation for `PaperLib.PreAbstractSimplicialComplex.IsDominatedBy`. -/
theorem isDominatedBy_def [DecidableEq α] (K : PreAbstractSimplicialComplex α) (v u : α) :
    IsDominatedBy K v u =
      (v ∈ K.vertices ∧ u ≠ v ∧ ∀ ⦃σ : Finset α⦄, σ ∈ K → v ∈ σ → insert u σ ∈ K) := rfl

/-- Characterization of `PaperLib.PreAbstractSimplicialComplex.IsDominatedBy`. -/
@[grind =] theorem isDominatedBy_iff [DecidableEq α]
    {K : PreAbstractSimplicialComplex α} {v u : α} :
    IsDominatedBy K v u ↔
      v ∈ K.vertices ∧ u ≠ v ∧ ∀ ⦃σ : Finset α⦄, σ ∈ K → v ∈ σ → insert u σ ∈ K := Iff.rfl

section DominationAPI

variable [DecidableEq α] {K : PreAbstractSimplicialComplex α} {v u : α}

/-- A dominated vertex belongs to `K.vertices`. -/
theorem IsDominatedBy.left_mem_vertices (h : IsDominatedBy K v u) : v ∈ K.vertices :=
  (isDominatedBy_iff.mp h).1

/-- A dominating vertex is distinct from the dominated vertex. -/
theorem IsDominatedBy.ne (h : IsDominatedBy K v u) : u ≠ v :=
  (isDominatedBy_iff.mp h).2.1

/-- Adjoining the dominating vertex to any face containing `v` produces a face of `K`. -/
theorem IsDominatedBy.insert_mem (h : IsDominatedBy K v u) {σ : Finset α}
    (hσ : σ ∈ K) (hv : v ∈ σ) : insert u σ ∈ K :=
  (isDominatedBy_iff.mp h).2.2 hσ hv

/-- A dominated vertex and its dominating vertex are edge-adjacent in `K`. -/
theorem IsDominatedBy.adj (h : IsDominatedBy K v u) : K.Adj v u := by
  have hv : ({v} : Finset α) ∈ K := mem_vertices.mp h.left_mem_vertices
  have huv : insert u ({v} : Finset α) ∈ K := h.insert_mem hv (Finset.mem_singleton_self v)
  rw [adj_iff, Finset.pair_comm]
  exact huv

/-- A dominating vertex belongs to `K.vertices`. -/
theorem IsDominatedBy.right_mem_vertices (h : IsDominatedBy K v u) : u ∈ K.vertices :=
  h.adj.right_mem_vertices

/-- In a finite complex, `v` is dominated by `u` if and only if `u, v ∈ K.vertices`, `u ≠ v`, and
every maximal face containing `v` also contains `u`. -/
theorem IsFinite.isDominatedBy_iff_maximal (hK : K.IsFinite) :
    IsDominatedBy K v u ↔
      v ∈ K.vertices ∧ u ∈ K.vertices ∧ u ≠ v ∧
        ∀ σ : Finset α, Maximal (· ∈ K.faces) σ → v ∈ σ → u ∈ σ := by
  refine ⟨fun h ↦ ⟨h.left_mem_vertices, h.right_mem_vertices, h.ne, fun σ hmax hvσ ↦ ?_⟩,
    fun ⟨hv, _, hne, hmax_all⟩ ↦ isDominatedBy_iff.mpr ⟨hv, hne, fun σ hσ hvσ ↦ ?_⟩⟩
  · have hins : insert u σ ∈ K.faces := h.insert_mem hmax.prop hvσ
    exact (hmax.le_of_ge hins (Finset.subset_insert u σ)) (Finset.mem_insert_self u σ)
  · obtain ⟨τ, hστ, hmax⟩ := (isFinite_iff_faces_finite.mp hK).exists_le_maximal hσ
    have huτ : u ∈ τ := hmax_all τ hmax (hστ hvσ)
    exact (K.isRelLowerSet_faces hmax.prop).2
      (Finset.insert_subset_iff.mpr ⟨huτ, hστ⟩) (Finset.insert_nonempty u σ)

/-- For an active vertex `v` and `u ≠ v`, `v` is dominated by `u` in `K` if and only if `K.link {v}`
is a cone with apex `u`. -/
theorem isDominatedBy_iff_isCone_link (hv : v ∈ K.vertices) (huv : u ≠ v) :
    IsDominatedBy K v u ↔ (K.link {v}).IsCone u := by
  refine ⟨fun h ↦ ⟨?_, fun σ hσ ↦ ?_⟩, fun hc ↦ isDominatedBy_iff.mpr ⟨hv, huv, fun σ hσ hvσ ↦ ?_⟩⟩
  · refine mem_link.mpr ⟨mem_vertices.mp h.right_mem_vertices,
      Finset.disjoint_singleton.mpr huv, ?_⟩
    rw [Finset.union_singleton, Finset.pair_comm]
    exact h.insert_mem (mem_vertices.mp hv) (Finset.mem_singleton_self v)
  · obtain ⟨_, hdis, hσv⟩ := mem_link.mp hσ
    have hdis' : Disjoint (insert u σ) {v} :=
      Finset.disjoint_singleton_right.mpr fun hmem ↦
        (Finset.mem_insert.mp hmem).elim huv.symm (Finset.disjoint_singleton_right.mp hdis)
    have hface : insert u (σ ∪ {v}) ∈ K :=
      h.insert_mem hσv (Finset.mem_union_right σ (Finset.mem_singleton_self v))
    have hsub : insert u σ ⊆ insert u (σ ∪ {v}) :=
      Finset.insert_subset_insert u Finset.subset_union_left
    refine mem_link.mpr ⟨(K.isRelLowerSet_faces hface).2 hsub (Finset.insert_nonempty u σ),
      hdis', ?_⟩
    simpa [Finset.insert_union] using hface
  · by_cases her : (σ.erase v).Nonempty
    · have hτK : σ.erase v ∈ K :=
        (K.isRelLowerSet_faces hσ).2 (Finset.erase_subset v σ) her
      have hτv : (σ.erase v) ∪ {v} ∈ K := by
        simpa [Finset.union_singleton, Finset.insert_erase hvσ] using hσ
      have hτlink : σ.erase v ∈ K.link {v} :=
        mem_link.mpr ⟨hτK, Finset.disjoint_singleton_right.mpr (Finset.notMem_erase v σ), hτv⟩
      have hins := (mem_link.mp (hc.insert_mem hτlink)).2.2
      rwa [Finset.insert_union, Finset.union_singleton, Finset.insert_erase hvσ] at hins
    · rw [Finset.not_nonempty_iff_eq_empty] at her
      have hsub : σ ⊆ {v} := fun x hx ↦ by
        by_contra hxv
        have hx' : x ∈ σ.erase v := Finset.mem_erase.mpr ⟨Finset.notMem_singleton.mp hxv, hx⟩
        rw [her] at hx'
        exact Finset.notMem_empty x hx'
      have hσeq : σ = {v} := (K.isRelLowerSet_faces hσ).1.subset_singleton_iff.mp hsub
      subst hσeq
      have hmem := (mem_link.mp hc.apex_mem).2.2
      rwa [Finset.union_singleton, Finset.pair_comm] at hmem

/-- If a self-map `g : SimplicialMap K K` is contiguous to the identity and moves `v ∈ K.vertices`,
then `v` is dominated by `g v`. -/
theorem isDominatedBy_of_areContiguous_id {g : SimplicialMap K K}
    (hg : AreContiguous (SimplicialMap.id K) g) (hv : v ∈ K.vertices) (hgv : g v ≠ v) :
    IsDominatedBy K v (g v) := by
  refine isDominatedBy_iff.mpr ⟨hv, hgv, fun σ hσ hvσ ↦ ?_⟩
  have hunion : σ.image (SimplicialMap.id K) ∪ σ.image g ∈ K := hg hσ
  rw [show σ.image (SimplicialMap.id K) = σ by simp] at hunion
  have hsub : insert (g v) σ ⊆ σ ∪ σ.image g := Finset.insert_subset_iff.mpr
    ⟨Finset.mem_union_right σ (Finset.mem_image_of_mem g hvσ), Finset.subset_union_left⟩
  exact (K.isRelLowerSet_faces hunion).2 hsub (Finset.insert_nonempty (g v) σ)

end DominationAPI

section ElementaryStrongCollapse

variable [DecidableEq α] {K L : PreAbstractSimplicialComplex α}

/-- `K` **elementarily strong-collapses** to `L` when `L` is obtained from `K` by deleting a
dominated vertex `v`. -/
@[expose] def ElementaryStrongCollapsesTo (K L : PreAbstractSimplicialComplex α) : Prop :=
  ∃ v u : α, IsDominatedBy K v u ∧ L = K.deletion {v}

/-- Definitional equation for
`PaperLib.PreAbstractSimplicialComplex.ElementaryStrongCollapsesTo`. -/
theorem elementaryStrongCollapsesTo_def (K L : PreAbstractSimplicialComplex α) :
    ElementaryStrongCollapsesTo K L =
      (∃ v u : α, IsDominatedBy K v u ∧ L = K.deletion {v}) := rfl

/-- Characterization of `PaperLib.PreAbstractSimplicialComplex.ElementaryStrongCollapsesTo`. -/
theorem elementaryStrongCollapsesTo_iff :
    ElementaryStrongCollapsesTo K L ↔ ∃ v u : α, IsDominatedBy K v u ∧ L = K.deletion {v} :=
  Iff.rfl

/-- An elementary strong collapse produces a subcomplex. -/
theorem ElementaryStrongCollapsesTo.le (h : ElementaryStrongCollapsesTo K L) : L ≤ K := by
  obtain ⟨v, _, _, rfl⟩ := elementaryStrongCollapsesTo_iff.mp h
  exact deletion_le

/-- An elementary strong collapse strictly decreases the complex. -/
theorem ElementaryStrongCollapsesTo.lt (h : ElementaryStrongCollapsesTo K L) : L < K := by
  refine lt_of_le_of_ne h.le ?_
  obtain ⟨v, _, hdom, rfl⟩ := elementaryStrongCollapsesTo_iff.mp h
  intro heq
  have hv : ({v} : Finset α) ∈ K.deletion {v} := heq.symm ▸ (mem_vertices.mp hdom.left_mem_vertices)
  exact (mem_deletion.mp hv).2 Finset.Subset.rfl

/-- An elementary strong collapse of a finite complex yields a finite complex. -/
theorem ElementaryStrongCollapsesTo.isFinite (h : ElementaryStrongCollapsesTo K L)
    (hK : K.IsFinite) : L.IsFinite :=
  hK.mono h.le

/-- An elementary strong collapse preserves strong homotopy type. -/
theorem ElementaryStrongCollapsesTo.sameStrongHomotopyType
    (h : ElementaryStrongCollapsesTo K L) : SameStrongHomotopyType K L := by
  obtain ⟨v, u, hdom, rfl⟩ := elementaryStrongCollapsesTo_iff.mp h
  let rFun : α → α := fun x ↦ if x = v then u else x
  have hr_notMem : ∀ ⦃σ : Finset α⦄, v ∉ σ.image rFun := by
    intro σ hmem
    obtain ⟨x, _, hrx⟩ := Finset.mem_image.mp hmem
    by_cases hxv : x = v
    · simp only [rFun, hxv, ↓reduceIte] at hrx
      exact hdom.ne hrx
    · simp [rFun, hxv] at hrx
  have hr_eq : ∀ ⦃σ : Finset α⦄, v ∉ σ → σ.image rFun = σ := fun σ hvσ ↦ by
    calc σ.image rFun = σ.image _root_.id :=
          Finset.image_congr fun x hx ↦ by
            have hxv : x ≠ v := fun heq ↦ hvσ (heq ▸ hx)
            simp [rFun, hxv]
      _ = σ := Finset.image_id
  have hr_mem : ∀ ⦃σ : Finset α⦄, σ ∈ K → σ.image rFun ∈ K := by
    intro σ hσ
    by_cases hvσ : v ∈ σ
    · have hsub : σ.image rFun ⊆ insert u σ := by
        intro y hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
        by_cases hxv : x = v
        · simp [rFun, hxv]
        · simp [rFun, hxv, hx]
      exact (K.isRelLowerSet_faces (hdom.insert_mem hσ hvσ)).2 hsub
        ((K.isRelLowerSet_faces hσ).1.image rFun)
    · rw [hr_eq hvσ]
      exact hσ
  let r : SimplicialMap K (K.deletion {v}) :=
    ⟨rFun, fun _ hσ ↦ mem_deletion.mpr
      ⟨hr_mem hσ, fun hsub ↦ hr_notMem (hsub (Finset.mem_singleton_self v))⟩⟩
  let i : SimplicialMap (K.deletion {v}) K := SimplicialMap.inclusion deletion_le
  refine ⟨r, i, SameContiguityClass.of_areContiguous fun σ hσ ↦ ?_,
    SameContiguityClass.of_eqOn fun x hx ↦ ?_⟩
  · have himg_i : σ.image (i.comp r) = σ.image rFun := by
      simp [r, i, SimplicialMap.coe_comp]
    have himg_id : σ.image (SimplicialMap.id K) = σ := by simp
    rw [himg_i, himg_id]
    by_cases hvσ : v ∈ σ
    · have hsub : σ.image rFun ∪ σ ⊆ insert u σ := by
        refine Finset.union_subset ?_ (Finset.subset_insert u σ)
        intro y hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
        by_cases hxv : x = v
        · simp [rFun, hxv]
        · simp [rFun, hxv, hx]
      exact (K.isRelLowerSet_faces (hdom.insert_mem hσ hvσ)).2 hsub
        (Finset.Nonempty.mono Finset.subset_union_right (K.isRelLowerSet_faces hσ).1)
    · rw [hr_eq hvσ, Finset.union_self]
      exact hσ
  · have hx' : ({x} : Finset α) ∈ K.deletion {v} := mem_vertices.mp hx
    have hxv : x ≠ v := fun heq ↦ (mem_deletion.mp hx').2 (by simp [heq])
    simp [r, i, rFun, hxv]

/-- Every elementary strong collapse of a finite complex can be realized as a finite sequence of
elementary simplicial collapses. -/
theorem ElementaryStrongCollapsesTo.collapsesTo (h : ElementaryStrongCollapsesTo K L)
    (hK : K.IsFinite) : CollapsesTo K L := by
  obtain ⟨v, u, hdom, rfl⟩ := elementaryStrongCollapsesTo_iff.mp h
  have hfin : {σ : Finset α | σ ∈ K ∧ v ∈ σ}.Finite :=
    (isFinite_iff_faces_finite.mp hK).subset fun _ hs ↦ hs.1
  exact collapsesTo_deletion_vertex_of_dominated hdom.ne hfin fun _ hσ hv ↦ hdom.insert_mem hσ hv

end ElementaryStrongCollapse

section StrongCollapse

variable [DecidableEq α] {K L P : PreAbstractSimplicialComplex α}

/-- `K` **strong-collapses** to `L` when there is a finite, possibly empty, sequence of elementary
strong collapses from `K` to `L`. -/
@[expose] def StrongCollapsesTo (K L : PreAbstractSimplicialComplex α) : Prop :=
  Relation.ReflTransGen ElementaryStrongCollapsesTo K L

/-- Definitional equation for `PaperLib.PreAbstractSimplicialComplex.StrongCollapsesTo`. -/
theorem strongCollapsesTo_def (K L : PreAbstractSimplicialComplex α) :
    StrongCollapsesTo K L = Relation.ReflTransGen ElementaryStrongCollapsesTo K L := rfl

/-- Characterization of `PaperLib.PreAbstractSimplicialComplex.StrongCollapsesTo`. -/
theorem strongCollapsesTo_iff :
    StrongCollapsesTo K L ↔ Relation.ReflTransGen ElementaryStrongCollapsesTo K L := Iff.rfl

/-- Every complex strong-collapses to itself. -/
@[refl] theorem StrongCollapsesTo.refl (K : PreAbstractSimplicialComplex α) :
    StrongCollapsesTo K K :=
  Relation.ReflTransGen.refl

/-- An elementary strong collapse is a strong collapse of length one. -/
theorem StrongCollapsesTo.single (h : ElementaryStrongCollapsesTo K L) : StrongCollapsesTo K L :=
  Relation.ReflTransGen.single h

/-- Strong collapse is transitive. -/
@[trans] theorem StrongCollapsesTo.trans (hKL : StrongCollapsesTo K L)
    (hLP : StrongCollapsesTo L P) : StrongCollapsesTo K P :=
  Relation.ReflTransGen.trans hKL hLP

/-- Prepending an elementary strong collapse to a strong collapse yields a strong collapse. -/
theorem StrongCollapsesTo.head (hKL : ElementaryStrongCollapsesTo K L)
    (hLP : StrongCollapsesTo L P) : StrongCollapsesTo K P :=
  Relation.ReflTransGen.head hKL hLP

/-- Appending an elementary strong collapse to a strong collapse yields a strong collapse. -/
theorem StrongCollapsesTo.tail (hKL : StrongCollapsesTo K L)
    (hLP : ElementaryStrongCollapsesTo L P) : StrongCollapsesTo K P :=
  Relation.ReflTransGen.tail hKL hLP

/-- The target of a strong collapse is a subcomplex of the source. -/
theorem StrongCollapsesTo.le (h : StrongCollapsesTo K L) : L ≤ K := by
  rw [strongCollapsesTo_iff] at h
  induction h with
  | refl => exact le_rfl
  | tail _ hbc ih => exact hbc.le.trans ih

/-- A strong collapse of a finite complex yields a finite complex. -/
theorem StrongCollapsesTo.isFinite (h : StrongCollapsesTo K L) (hK : K.IsFinite) : L.IsFinite :=
  hK.mono h.le

/-- Strong collapse preserves strong homotopy type. -/
theorem StrongCollapsesTo.sameStrongHomotopyType (h : StrongCollapsesTo K L) :
    SameStrongHomotopyType K L := by
  rw [strongCollapsesTo_iff] at h
  induction h with
  | refl => exact sameStrongHomotopyType_refl K
  | tail _ hbc ih => exact ih.trans hbc.sameStrongHomotopyType

/-- Every strong collapse of a finite complex induces a simplicial collapse. -/
theorem StrongCollapsesTo.collapsesTo (h : StrongCollapsesTo K L) (hK : K.IsFinite) :
    CollapsesTo K L := by
  rw [strongCollapsesTo_iff] at h
  induction h with
  | refl => exact CollapsesTo.refl K
  | tail hKA hAB ih => exact ih.trans (hAB.collapsesTo (hK.mono (StrongCollapsesTo.le hKA)))

end StrongCollapse

end Domination

/-! ### Characterization of finite strong collapsibility -/

section BarmakMinian

variable {α : Type*}

private theorem isCone_point [DecidableEq α] (v : α) : (point v).IsCone v where
  apex_mem := mem_point.mpr rfl
  insert_mem _ hσ := by
    rw [mem_point.mp hσ, Finset.insert_eq_self.mpr (Finset.mem_singleton_self v)]
    exact mem_point.mpr rfl

private theorem isStronglyCollapsible_point [DecidableEq α] (v : α) :
    (point v).IsStronglyCollapsible :=
  (isCone_point v).isStronglyCollapsible

private theorem eq_point_of_mem_vertices_of_subsingleton
    {K : PreAbstractSimplicialComplex α} {v : α}
    (hv : v ∈ K.vertices) (hss : K.vertices.Subsingleton) : K = point v := by
  classical
  refine SetLike.ext fun σ ↦ ?_
  rw [mem_point]
  refine ⟨fun hσ ↦ ?_, fun hσ ↦ hσ ▸ mem_vertices.mp hv⟩
  have hne : σ.Nonempty := (K.isRelLowerSet_faces hσ).1
  exact hne.subset_singleton_iff.mp fun x hx ↦
    Finset.mem_singleton.mpr (hss (mem_vertices_of_mem hσ hx) hv)

private theorem exists_isDominatedBy_of_isStronglyCollapsible [DecidableEq α]
    {K : PreAbstractSimplicialComplex α} (hsc : K.IsStronglyCollapsible)
    (hcard : 2 ≤ K.vertices.ncard) : ∃ v u : α, IsDominatedBy K v u := by
  obtain ⟨w, hw, hchain⟩ := isStronglyCollapsible_iff.mp hsc
  rw [sameContiguityClass_def] at hchain
  have hsub : ¬ K.vertices.Subsingleton := fun hss ↦ by
    have hle : K.vertices.ncard ≤ 1 := (Set.ncard_le_one hss.finite).mpr hss
    omega
  have hwalk : ∀ {f : SimplicialMap K K},
      Relation.ReflTransGen AreContiguous f (SimplicialMap.const K K w (mem_vertices.mp hw)) →
      Set.EqOn f (SimplicialMap.id K) K.vertices →
      ∃ v u : α, IsDominatedBy K v u := by
    intro f hf
    induction hf using Relation.ReflTransGen.head_induction_on with
    | refl =>
      intro hfeq
      exfalso
      apply hsub
      intro x hx y hy
      have hx' := hfeq hx
      have hy' := hfeq hy
      simp only [SimplicialMap.const_apply, SimplicialMap.id_apply] at hx' hy'
      exact hx'.symm.trans hy'
    | @head a b hab _ ih =>
      intro haeq
      by_cases hbeq : Set.EqOn b (SimplicialMap.id K) K.vertices
      · exact ih hbeq
      · have hnot : ¬ ∀ x ∈ K.vertices, b x = x := fun h ↦ hbeq fun x hx ↦ by
          simpa [SimplicialMap.id_apply] using h x hx
        push Not at hnot
        obtain ⟨v, hv, hne⟩ := hnot
        have hcon : AreContiguous (SimplicialMap.id K) b :=
          hab.congr_eqOn haeq fun _ _ ↦ rfl
        exact ⟨v, b v, isDominatedBy_of_areContiguous_id hcon hv hne⟩
  exact hwalk hchain fun _ _ ↦ rfl

private theorem strongCollapsesTo_point_aux [DecidableEq α] :
    ∀ (n : ℕ) (K : PreAbstractSimplicialComplex α),
      K.IsFinite → K.vertices.ncard ≤ n → K.IsStronglyCollapsible →
      ∃ v : α, StrongCollapsesTo K (point v) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro K hK hle hsc
    by_cases h1 : K.vertices.ncard ≤ 1
    · obtain ⟨v, hv⟩ := hsc.isConnected.vertices_nonempty
      have hss : K.vertices.Subsingleton := (Set.ncard_le_one (isFinite_def K |>.mp hK)).mp h1
      rw [eq_point_of_mem_vertices_of_subsingleton hv hss]
      exact ⟨v, StrongCollapsesTo.refl (point v)⟩
    · have h2 : 2 ≤ K.vertices.ncard := by omega
      obtain ⟨v, u, hdom⟩ := exists_isDominatedBy_of_isStronglyCollapsible hsc h2
      let L := K.deletion {v}
      have hKL : ElementaryStrongCollapsesTo K L := ⟨v, u, hdom, rfl⟩
      have hL_fin : L.IsFinite := hKL.isFinite hK
      have hL_sc : L.IsStronglyCollapsible :=
        hsc.of_sameStrongHomotopyType hKL.sameStrongHomotopyType
      have hL_sub : L.vertices ⊂ K.vertices := by
        refine Set.ssubset_iff_subset_ne.mpr ⟨vertices_mono deletion_le, fun heq ↦ ?_⟩
        have hvL : v ∈ L.vertices := heq ▸ hdom.left_mem_vertices
        exact (mem_deletion.mp (mem_vertices.mp hvL)).2 Finset.Subset.rfl
      have hL_lt : L.vertices.ncard < K.vertices.ncard :=
        Set.ncard_lt_ncard hL_sub (isFinite_def K |>.mp hK)
      obtain ⟨w, hw⟩ := ih L.vertices.ncard (hL_lt.trans_le hle) L hL_fin le_rfl hL_sc
      exact ⟨w, StrongCollapsesTo.head hKL hw⟩

/-- A finite complex is strongly collapsible if and only if it strong-collapses to a one-vertex
complex. -/
theorem IsFinite.strongCollapsesTo_point_iff_isStronglyCollapsible [DecidableEq α]
    {K : PreAbstractSimplicialComplex α} (hK : K.IsFinite) :
    (∃ v : α, StrongCollapsesTo K (point v)) ↔ K.IsStronglyCollapsible := by
  refine ⟨fun ⟨v, hv⟩ ↦ ?_, fun hsc ↦ ?_⟩
  · exact (isStronglyCollapsible_point v).of_sameStrongHomotopyType hv.sameStrongHomotopyType.symm
  · exact strongCollapsesTo_point_aux K.vertices.ncard K hK le_rfl hsc

end BarmakMinian

end PaperLib.PreAbstractSimplicialComplex

/-! ### One-dimensional graph complexes -/

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

section GraphComplex

variable {V : Type*}

/-- The one-dimensional simplicial complex associated with a simple graph `G`, defined as the
`1`-skeleton of its Whitney clique complex. -/
@[expose] def graphComplex (G : SimpleGraph V) : AbstractSimplicialComplex V :=
  G.cliqueComplex.skeleton 1

/-- Definitional equation for `PaperLib.SimpleGraph.graphComplex`. -/
theorem graphComplex_def (G : SimpleGraph V) :
    graphComplex G = G.cliqueComplex.skeleton 1 := rfl

/-- Membership characterization for `PaperLib.SimpleGraph.graphComplex`: a finite set `σ` is a face
iff it is a nonempty clique of `G` with cardinality at most `2`. -/
@[grind =] theorem mem_graphComplex_iff {G : SimpleGraph V} {σ : Finset V} :
    σ ∈ graphComplex G ↔ σ.Nonempty ∧ G.IsClique (σ : Set V) ∧ σ.card ≤ 2 := by
  rw [graphComplex_def, AbstractSimplicialComplex.mem_skeleton, mem_cliqueComplex_iff, and_assoc]

/-- The `1`-skeleton of `PaperLib.SimpleGraph.graphComplex G` recovers `G`. -/
@[simp] theorem oneSkeleton_graphComplex (G : SimpleGraph V) :
    (graphComplex G).oneSkeleton = G := by
  rw [graphComplex_def, AbstractSimplicialComplex.oneSkeleton_skeleton _ le_rfl,
    oneSkeleton_cliqueComplex]

/-- `PaperLib.SimpleGraph.graphComplex` is monotone in the simple graph `G`. -/
theorem graphComplex_mono {G₁ G₂ : SimpleGraph V} (h : G₁ ≤ G₂) :
    graphComplex G₁ ≤ graphComplex G₂ :=
  AbstractSimplicialComplex.skeleton_mono (cliqueComplex_mono h) le_rfl

/-- The graph complex of the edgeless graph `⊥` is the discrete complex `⊥`. -/
@[simp] theorem graphComplex_bot : graphComplex (⊥ : SimpleGraph V) = ⊥ := by
  rw [graphComplex_def, cliqueComplex_bot]
  exact le_antisymm (AbstractSimplicialComplex.skeleton_le _ 1) bot_le

/-- The graph complex of a graph on a finite vertex type is finite. -/
theorem graphComplex_isFinite [Finite V] (G : SimpleGraph V) :
    (graphComplex G).toPreAbstractSimplicialComplex.IsFinite :=
  _root_.PreAbstractSimplicialComplex.isFinite_of_finite _

/-- Every vertex of `V` is an active vertex of `PaperLib.SimpleGraph.graphComplex G`. -/
@[simp] theorem vertices_graphComplex_toPre (G : SimpleGraph V) :
    (graphComplex G).toPreAbstractSimplicialComplex.vertices = Set.univ :=
  Set.eq_univ_iff_forall.mpr fun v ↦
    _root_.PreAbstractSimplicialComplex.mem_vertices.mpr ((graphComplex G).singleton_mem v)

/-- On a nonempty vertex type, `PaperLib.SimpleGraph.graphComplex G` is a nonempty pre-abstract
complex. -/
theorem graphComplex_toPre_ne_bot [Nonempty V] (G : SimpleGraph V) :
    (graphComplex G).toPreAbstractSimplicialComplex ≠ ⊥ :=
  _root_.PreAbstractSimplicialComplex.vertices_nonempty_iff.mp
    (by rw [vertices_graphComplex_toPre]; exact Set.univ_nonempty)

end GraphComplex

end PaperLib.SimpleGraph

/-! ### One-dimensional strong collapsibility and trees -/

namespace PaperLib.PreAbstractSimplicialComplex

open _root_.PreAbstractSimplicialComplex

section OneDimTrees

private theorem oneSkeleton_point {α : Type*} (v : α) : (point v).oneSkeleton = ⊥ := by
  classical
  ext x y
  simp only [oneSkeleton_adj, mem_point, _root_.SimpleGraph.bot_adj, iff_false, not_and]
  intro hne heq
  have hcard := congrArg Finset.card heq
  rw [Finset.card_pair hne, Finset.card_singleton] at hcard
  omega

private theorem reflTransGen_adj_iff_reachable_induce {α : Type*} [DecidableEq α]
    {K : PreAbstractSimplicialComplex α} {u v : α}
    (hu : u ∈ K.vertices) (hv : v ∈ K.vertices) :
    Relation.ReflTransGen K.Adj u v ↔
      (K.oneSkeleton.induce K.vertices).Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · induction h with
    | refl => exact _root_.SimpleGraph.Reachable.refl _
    | @tail b c _ hbc ih =>
      have hb : b ∈ K.vertices := hbc.left_mem_vertices
      have hc : c ∈ K.vertices := hbc.right_mem_vertices
      by_cases heq : b = c
      · subst heq; exact ih hb
      · have hadj : (K.oneSkeleton.induce K.vertices).Adj ⟨b, hb⟩ ⟨c, hc⟩ :=
          oneSkeleton_adj.mpr ⟨heq, hbc⟩
        exact (ih hb).trans hadj.reachable
  · obtain ⟨w⟩ := h
    have hwalk : ∀ {a b : K.vertices}, (K.oneSkeleton.induce K.vertices).Walk a b →
        Relation.ReflTransGen K.Adj a.val b.val := by
      intro a b p
      induction p with
      | nil => exact Relation.ReflTransGen.refl
      | @cons x y z hadj _ ih =>
        exact Relation.ReflTransGen.head (oneSkeleton_adj.mp hadj).2 ih
    exact hwalk w

/-- A pre-abstract simplicial complex is connected if and only if the induced graph of its
`1`-skeleton on `K.vertices` is connected. -/
theorem isConnected_iff_connected_oneSkeleton_induce {α : Type*} [DecidableEq α]
    {K : PreAbstractSimplicialComplex α} :
    K.IsConnected ↔ (K.oneSkeleton.induce K.vertices).Connected := by
  rw [isConnected_iff, _root_.SimpleGraph.connected_iff]
  refine ⟨fun ⟨hne, hreach⟩ ↦ ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ ?_, ?_⟩,
    fun ⟨hpre, hne⟩ ↦ ⟨?_, fun u hu v hv ↦ ?_⟩⟩
  · exact (reflTransGen_adj_iff_reachable_induce hu hv).mp (hreach u hu v hv)
  · obtain ⟨v, hv⟩ := hne
    exact ⟨⟨v, hv⟩⟩
  · obtain ⟨⟨v, hv⟩⟩ := hne
    exact ⟨v, hv⟩
  · exact (reflTransGen_adj_iff_reachable_induce hu hv).mpr (hpre ⟨u, hu⟩ ⟨v, hv⟩)

private theorem isAcyclic_oneSkeleton_of_elementaryStrongCollapsesTo {α : Type*} [DecidableEq α]
    {A B : PreAbstractSimplicialComplex α} (hAB : ElementaryStrongCollapsesTo A B)
    (hdimA : ∀ σ ∈ A, σ.card ≤ 2) (hB : B.oneSkeleton.IsAcyclic) :
    A.oneSkeleton.IsAcyclic := by
  obtain ⟨v, u, hdom, rfl⟩ := elementaryStrongCollapsesTo_iff.mp hAB
  have huniq : ∀ ⦃w : α⦄, A.oneSkeleton.Adj v w → w = u := by
    intro w hvw
    obtain ⟨hne, hpair⟩ := oneSkeleton_adj.mp hvw
    have hins : insert u ({v, w} : Finset α) ∈ A :=
      hdom.insert_mem hpair (Finset.mem_insert_self v {w})
    have hcard : (insert u ({v, w} : Finset α)).card ≤ 2 := hdimA _ hins
    by_contra hwu
    have hu_not : u ∉ ({v, w} : Finset α) := by simp [hdom.ne, Ne.symm hwu]
    rw [Finset.card_insert_of_notMem hu_not, Finset.card_pair hne] at hcard
    omega
  intro z c hc
  by_cases hv : v ∈ c.support
  · let c' := c.rotate v hv
    have hc' : c'.IsCycle := hc.rotate hv
    have hsnd : c'.snd = u := huniq (c'.adj_snd hc'.not_nil)
    have hpen : c'.penultimate = u := huniq (c'.adj_penultimate hc'.not_nil).symm
    exact hc'.snd_ne_penultimate (hsnd.trans hpen.symm)
  · have hedges : ∀ e ∈ c.edges, e ∈ (A.deletion {v}).oneSkeleton.edgeSet := by
      intro e he
      rcases e with ⟨x, y⟩
      have hx : x ≠ v := fun h ↦ hv (h ▸ c.fst_mem_support_of_mem_edges he)
      have hy : y ≠ v := fun h ↦ hv (h ▸ c.snd_mem_support_of_mem_edges he)
      have hxy : A.oneSkeleton.Adj x y := c.edges_subset_edgeSet he
      obtain ⟨hne, hpair⟩ := oneSkeleton_adj.mp hxy
      exact oneSkeleton_adj.mpr ⟨hne, mem_deletion.mpr ⟨hpair, by simp [hx.symm, hy.symm]⟩⟩
    exact hB (c.transfer _ hedges) (hc.transfer hedges)

private theorem isAcyclic_oneSkeleton_of_strongCollapsesTo {α : Type*} [DecidableEq α]
    {K L : PreAbstractSimplicialComplex α} (hKL : StrongCollapsesTo K L)
    (hdim : ∀ σ ∈ K, σ.card ≤ 2) (hL : L.oneSkeleton.IsAcyclic) :
    K.oneSkeleton.IsAcyclic := by
  rw [strongCollapsesTo_iff] at hKL
  induction hKL using Relation.ReflTransGen.head_induction_on with
  | refl => exact hL
  | @head A B hAB _ ih =>
    exact isAcyclic_oneSkeleton_of_elementaryStrongCollapsesTo hAB hdim
      (ih fun _ hσ ↦ hdim _ (hAB.le hσ))

/-- The `1`-skeleton of a finite strongly collapsible one-dimensional complex is acyclic. -/
theorem isAcyclic_oneSkeleton_of_isStronglyCollapsible_of_card_le_two {α : Type*} [DecidableEq α]
    {K : PreAbstractSimplicialComplex α} (hK : K.IsFinite) (hdim : ∀ σ ∈ K, σ.card ≤ 2)
    (h : K.IsStronglyCollapsible) : K.oneSkeleton.IsAcyclic := by
  obtain ⟨v, hv⟩ := (IsFinite.strongCollapsesTo_point_iff_isStronglyCollapsible hK).mpr h
  exact isAcyclic_oneSkeleton_of_strongCollapsesTo hv hdim
    (by rw [oneSkeleton_point]; exact _root_.SimpleGraph.isAcyclic_bot)

private theorem exists_leaf_of_isTree_finite {W : Type*} [Finite W] [Nontrivial W]
    {G : _root_.SimpleGraph W} (htree : G.IsTree) :
    ∃ v : W, (∃! u : W, G.Adj v u) ∧ (G.induce {v}ᶜ).IsTree := by
  classical
  have hft : Fintype W := Fintype.ofFinite W
  obtain ⟨v, _, _, hdeg, _⟩ := htree.exists_ne_and_degree_eq_one
  exact ⟨v, _root_.SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hdeg,
    htree.connected.induce_compl_singleton_of_degree_eq_one hdeg,
    htree.isAcyclic.induce _⟩

private theorem isDominatedBy_of_unique_neighbor_of_card_le_two {α : Type*} [DecidableEq α]
    {K : PreAbstractSimplicialComplex α} (hdim : ∀ σ ∈ K, σ.card ≤ 2)
    {v₀ u₀ : K.vertices} (hadj : (K.oneSkeleton.induce K.vertices).Adj v₀ u₀)
    (huniq : ∀ w : K.vertices, (K.oneSkeleton.induce K.vertices).Adj v₀ w → w = u₀) :
    IsDominatedBy K v₀.val u₀.val := by
  refine isDominatedBy_iff.mpr ⟨v₀.property, fun h ↦ hadj.ne
      (Subtype.ext h.symm), fun σ hσ hvσ ↦ ?_⟩
  have hle : σ.card ≤ 2 := hdim σ hσ
  have hpos : 0 < σ.card := Finset.card_pos.mpr ⟨v₀.val, hvσ⟩
  rcases (by omega : σ.card = 1 ∨ σ.card = 2) with h1 | h2
  · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h1
    have hx : v₀.val = x := Finset.mem_singleton.mp hvσ
    subst hx
    have hpair : ({v₀.val, u₀.val} : Finset α) ∈ K := (oneSkeleton_adj.mp hadj).2
    simpa [Finset.pair_comm] using hpair
  · obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp h2
    have hu_mem : u₀.val ∈ ({x, y} : Finset α) := by
      rcases Finset.mem_insert.mp hvσ with rfl | hvy
      · have hy : y ∈ K.vertices := mem_vertices_of_mem hσ (by simp)
        have hvw : (K.oneSkeleton.induce K.vertices).Adj v₀ ⟨y, hy⟩ :=
          oneSkeleton_adj.mpr ⟨hxy, hσ⟩
        have heq : y = u₀.val := congrArg Subtype.val (huniq ⟨y, hy⟩ hvw)
        rw [← heq]
        simp
      · have hv_eq : v₀.val = y := Finset.mem_singleton.mp hvy
        subst hv_eq
        have hx : x ∈ K.vertices := mem_vertices_of_mem hσ (by simp)
        have hvw : (K.oneSkeleton.induce K.vertices).Adj v₀ ⟨x, hx⟩ :=
          oneSkeleton_adj.mpr ⟨hxy.symm, by simpa [Finset.pair_comm] using hσ⟩
        have heq : x = u₀.val := congrArg Subtype.val (huniq ⟨x, hx⟩ hvw)
        rw [← heq]
        simp
    rwa [Finset.insert_eq_self.mpr hu_mem]

private theorem mem_vertices_deletion_singleton {α : Type*}
    {K : PreAbstractSimplicialComplex α} {v x : α} :
    x ∈ (K.deletion {v}).vertices ↔ x ∈ K.vertices ∧ x ≠ v := by
  simp only [mem_vertices, mem_deletion, Finset.singleton_subset_iff, Finset.mem_singleton]
  exact and_congr_right fun _ ↦ ne_comm

private def induceDeletionIso {α : Type*} [DecidableEq α]
    (K : PreAbstractSimplicialComplex α) (v₀ : K.vertices) :
    (K.deletion {v₀.val}).oneSkeleton.induce (K.deletion {v₀.val}).vertices ≃g
      (K.oneSkeleton.induce K.vertices).induce {v₀}ᶜ where
  toFun x := ⟨⟨x.val, (mem_vertices_deletion_singleton.mp x.property).1⟩,
    fun h ↦ (mem_vertices_deletion_singleton.mp x.property).2 (congrArg Subtype.val h)⟩
  invFun y := ⟨y.val.val, mem_vertices_deletion_singleton.mpr
    ⟨y.val.property, fun h ↦ y.property (Subtype.ext h)⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' {x y} := by
    have hxne : x.val ≠ v₀.val := (mem_vertices_deletion_singleton.mp x.property).2
    have hyne : y.val ≠ v₀.val := (mem_vertices_deletion_singleton.mp y.property).2
    simp only [_root_.SimpleGraph.induce_adj, oneSkeleton_adj, mem_deletion,
      Finset.singleton_subset_iff, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact and_congr_right fun _ ↦ ⟨fun h ↦ ⟨h, hxne.symm, hyne.symm⟩, And.left⟩

private theorem isStronglyCollapsible_of_isTree_aux {α : Type*} [DecidableEq α] :
    ∀ (n : ℕ) (K : PreAbstractSimplicialComplex α),
      K.IsFinite → (∀ σ ∈ K, σ.card ≤ 2) → K.vertices.Nonempty →
      (K.oneSkeleton.induce K.vertices).IsTree → K.vertices.ncard ≤ n →
      K.IsStronglyCollapsible := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro K hK hdim hne htree hle
    by_cases h1 : K.vertices.ncard ≤ 1
    · obtain ⟨v, hv⟩ := hne
      have hss : K.vertices.Subsingleton := (Set.ncard_le_one (isFinite_def K |>.mp hK)).mp h1
      rw [eq_point_of_mem_vertices_of_subsingleton hv hss]
      exact isStronglyCollapsible_point v
    · have hnon_ss : ¬ K.vertices.Subsingleton := fun hss ↦ by
        have hle1 : K.vertices.ncard ≤ 1 := (Set.ncard_le_one hss.finite).mpr hss
        omega
      have hnt : Nontrivial K.vertices :=
        not_subsingleton_iff_nontrivial.mp fun ⟨h⟩ ↦
          hnon_ss fun a ha b hb ↦ congrArg Subtype.val (h ⟨a, ha⟩ ⟨b, hb⟩)
      have hfin_v : Finite K.vertices := (isFinite_def K |>.mp hK).to_subtype
      obtain ⟨v₀, ⟨u₀, hadj₀, hu₀⟩, htree_del⟩ := exists_leaf_of_isTree_finite htree
      have hdom : IsDominatedBy K v₀.val u₀.val :=
        isDominatedBy_of_unique_neighbor_of_card_le_two hdim hadj₀ hu₀
      let L := K.deletion {v₀.val}
      have hKL : ElementaryStrongCollapsesTo K L := ⟨v₀.val, u₀.val, hdom, rfl⟩
      have hL_fin : L.IsFinite := hKL.isFinite hK
      have hL_dim : ∀ σ ∈ L, σ.card ≤ 2 := fun _ hσ ↦ hdim _ (hKL.le hσ)
      have hL_tree : (L.oneSkeleton.induce L.vertices).IsTree :=
        (induceDeletionIso K v₀).isTree_iff.mpr htree_del
      have hL_ne : L.vertices.Nonempty := by
        obtain ⟨⟨z, hz⟩⟩ := hL_tree.connected.nonempty
        exact ⟨z, hz⟩
      have hL_sub : L.vertices ⊂ K.vertices := by
        refine Set.ssubset_iff_subset_ne.mpr ⟨vertices_mono deletion_le, fun heq ↦ ?_⟩
        have hvL : v₀.val ∈ L.vertices := by rw [heq]; exact v₀.property
        exact (mem_deletion.mp (mem_vertices.mp hvL)).2 Finset.Subset.rfl
      have hL_lt : L.vertices.ncard < K.vertices.ncard :=
        Set.ncard_lt_ncard hL_sub (isFinite_def K |>.mp hK)
      have hL_sc : L.IsStronglyCollapsible :=
        ih L.vertices.ncard (hL_lt.trans_le hle) L hL_fin hL_dim hL_ne hL_tree le_rfl
      exact hL_sc.of_sameStrongHomotopyType hKL.sameStrongHomotopyType.symm

/-- A finite one-dimensional pre-abstract simplicial complex is strongly collapsible if and only if
its active vertex set is nonempty and its `1`-skeleton induces a tree on its active vertices. -/
theorem isStronglyCollapsible_iff_isTree_of_card_le_two {α : Type*} [DecidableEq α]
    {K : PreAbstractSimplicialComplex α} (hK : K.IsFinite) (hdim : ∀ σ ∈ K, σ.card ≤ 2) :
    K.IsStronglyCollapsible ↔ K.vertices.Nonempty ∧ (K.oneSkeleton.induce K.vertices).IsTree := by
  refine ⟨fun hsc ↦ ?_, fun ⟨hne, htree⟩ ↦ ?_⟩
  · have hconn := isConnected_iff_connected_oneSkeleton_induce.mp hsc.isConnected
    have hacyc :=
      (isAcyclic_oneSkeleton_of_isStronglyCollapsible_of_card_le_two hK hdim hsc).induce K.vertices
    exact ⟨hsc.isConnected.vertices_nonempty, ⟨hconn, hacyc⟩⟩
  · exact isStronglyCollapsible_of_isTree_aux K.vertices.ncard K hK hdim hne htree le_rfl

end OneDimTrees

end PaperLib.PreAbstractSimplicialComplex

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

section GraphComplexTrees

variable {V : Type*}

/-- A simple graph is connected if and only if its one-dimensional graph complex is connected. -/
theorem isConnected_graphComplex_iff [DecidableEq V] (G : SimpleGraph V) :
    G.Connected ↔ (graphComplex G).toPreAbstractSimplicialComplex.IsConnected := by
  rw [PaperLib.PreAbstractSimplicialComplex.isConnected_iff_connected_oneSkeleton_induce,
    AbstractSimplicialComplex.toPreAbstractSimplicialComplex_oneSkeleton,
    oneSkeleton_graphComplex, vertices_graphComplex_toPre]
  exact (induceUnivIso (G := G)).connected_iff.symm

/-- On a finite vertex type, the one-dimensional graph complex of `G` is strongly collapsible if and
only if `G` is a tree. -/
theorem isStronglyCollapsible_graphComplex_iff_isTree [DecidableEq V] [Finite V]
    (G : SimpleGraph V) :
    (graphComplex G).toPreAbstractSimplicialComplex.IsStronglyCollapsible ↔ G.IsTree := by
  have hK : (graphComplex G).toPreAbstractSimplicialComplex.IsFinite := graphComplex_isFinite G
  have hdim : ∀ σ ∈ (graphComplex G).toPreAbstractSimplicialComplex, σ.card ≤ 2 := fun _ hσ ↦
    (mem_graphComplex_iff.mp hσ).2.2
  rw [PaperLib.PreAbstractSimplicialComplex.isStronglyCollapsible_iff_isTree_of_card_le_two hK hdim,
    vertices_graphComplex_toPre,
    AbstractSimplicialComplex.toPreAbstractSimplicialComplex_oneSkeleton,
    oneSkeleton_graphComplex, (induceUnivIso (G := G)).isTree_iff]
  refine ⟨fun ⟨_, htree⟩ ↦ htree, fun htree ↦ ?_⟩
  obtain ⟨v⟩ := htree.connected.nonempty
  exact ⟨⟨v, Set.mem_univ v⟩, htree⟩

end GraphComplexTrees

/-! ### Concrete `[Nontrivial]` witnesses -/

section Witnesses

/-- The graph complex of the three-vertex path graph `pathGraph 3` is strongly collapsible. -/
theorem isStronglyCollapsible_graphComplex_pathGraph_three :
    (graphComplex (pathGraph 3)).toPreAbstractSimplicialComplex.IsStronglyCollapsible :=
  (isStronglyCollapsible_graphComplex_iff_isTree _).mpr (isTree_pathGraph.mpr (by decide))

/-- The graph complex of the three-vertex cycle graph `cycleGraph 3` is not strongly
collapsible. -/
theorem not_isStronglyCollapsible_graphComplex_cycleGraph_three :
    ¬ (graphComplex (cycleGraph 3)).toPreAbstractSimplicialComplex.IsStronglyCollapsible := by
  rw [isStronglyCollapsible_graphComplex_iff_isTree]
  intro htree
  exact htree.isAcyclic (cycleGraph.cycle 0) cycleGraph.isCycle_cycle

/-- The graph complex of the edgeless graph on `Fin 2` is not strongly collapsible. -/
theorem not_isStronglyCollapsible_graphComplex_bot_fin_two :
    ¬ _root_.PreAbstractSimplicialComplex.IsStronglyCollapsible
      (graphComplex (⊥ : SimpleGraph (Fin 2))).toPreAbstractSimplicialComplex := by
  rw [isStronglyCollapsible_graphComplex_iff_isTree]
  intro htree
  obtain ⟨p⟩ := htree.connected 0 1
  cases p with
  | cons hadj _ => exact hadj

end Witnesses

end PaperLib.SimpleGraph

namespace PaperLib.PreAbstractSimplicialComplex

open _root_.PreAbstractSimplicialComplex

section Witnesses

/-- The full pre-abstract simplicial complex on `Fin 3` is strongly collapsible. -/
theorem isStronglyCollapsible_top_fin_three :
    (⊤ : PreAbstractSimplicialComplex (Fin 3)).IsStronglyCollapsible :=
  IsCone.isStronglyCollapsible
    { apex_mem := Finset.singleton_nonempty (0 : Fin 3)
      insert_mem := fun _ _ ↦ Finset.insert_nonempty _ _ }

/-- In the full pre-abstract simplicial complex on `Fin 3`, vertex `0` is dominated by `1`. -/
theorem isDominatedBy_top_fin_three_zero_one :
    IsDominatedBy (⊤ : PreAbstractSimplicialComplex (Fin 3)) 0 1 :=
  ⟨Finset.singleton_nonempty 0, by decide, fun _ _ _ ↦ Finset.insert_nonempty _ _⟩

end Witnesses

end PaperLib.PreAbstractSimplicialComplex
