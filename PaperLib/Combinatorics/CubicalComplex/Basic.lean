module

public import PaperLib.Combinatorics.CubicalComplex.Subcube.Basic
public import PaperLib.Combinatorics.CubicalComplex.Subcube.Dimension
public import PaperLib.Combinatorics.CubicalComplex.Subcube.Flag
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.OrderComplex

/-!
# Combinatorial Cubical Complexes, Vertex-Induced Adjunction, Products, and Barycentric Subdivision

This module develops the combinatorial, order-theoretic, graph-theoretic, and enumerative
foundations of combinatorial cubical complexes in the Boolean hypercube $\{0, 1\}^\iota$ over an
arbitrary coordinate index type `ι` without finiteness or decidability assumptions on `ι`. A
cubical complex `CubicalComplex ι` is modeled canonically as a downward-closed set of
finite-dimensional subcubes of `{false, true} ^ ι`.

## Main declarations

- `CubicalComplex`: downward-closed collection of finite-dimensional subcubes on `ι`, equipped with
  `SetLike` and `CompleteDistribLattice`.
- `CubicalComplex.vertexSet`, `CubicalComplex.ofVerts`, `CubicalComplex.gcVertexSetOfVerts`,
  `CubicalComplex.giVertexSetOfVerts`: vertex sets, vertex-induced subcomplexes, and their Galois
  insertion into `Set (ι → Bool)`.
- `CubicalComplex.cube`, `CubicalComplex.point`, `CubicalComplex.cubeBoundary`,
  `CubicalComplex.skeleton`, `CubicalComplex.IsPure`: principal cubes, point complexes, cube
  boundaries, skeleta, and purity.
- `CubicalComplex.prod`, `CubicalComplex.cellsProdEquiv`, `CubicalComplex.oneSkeleton`: Cartesian
  products on `ι ⊕ κ`, cell product equivalence, and `1`-skeleton simple graphs.
- `CubicalComplex.Cell`, `CubicalComplex.barycentricSubdivision`,
  `CubicalComplex.inclusionOrderHom`, `CubicalComplex.barycentricSubdivisionMap`: face poset cells,
  first barycentric subdivision via `orderComplex`, and functorial simplicial maps.
- `CubicalComplex.faceCount`, `CubicalComplex.eulerChar`: face counts and combinatorial Euler
  characteristic, together with formulas on cubes and boundaries and `Fin 2` separating witnesses.

## References

* R. H. Hammack, P. C. Kainen, *Factorization of Platonic Polytopes into canonical spheres*,
  arXiv:2108.07867 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

/-- A combinatorial cubical complex on coordinate index type `ι`: a set of finite-dimensional
subcubes of `{false, true} ^ ι` that is downward closed in `Subcube ι`. -/
structure CubicalComplex (ι : Type*) where
  /-- Underlying set of finite-dimensional subcube cells belonging to the complex. -/
  cells : Set (Subcube ι)
  /-- Every cell of the complex is finite-dimensional. -/
  isFiniteDim_mem' : ∀ ⦃c : Subcube ι⦄, c ∈ cells → c.IsFiniteDim
  /-- Downward closure under the subcube face partial order. -/
  down_closed' : ∀ ⦃c d : Subcube ι⦄, c ∈ cells → d ≤ c → d ∈ cells

namespace CubicalComplex

section CarrierAndLattice
variable {ι : Type*}

/-- Coercion of a cubical complex to its underlying set of subcube cells. -/
instance instSetLike : SetLike (CubicalComplex ι) (Subcube ι) where
  coe := CubicalComplex.cells
  coe_injective | ⟨_, _, _⟩, ⟨_, _, _⟩, rfl => rfl

/-- Membership in `K.cells` is equivalent to membership in `K`. -/
@[simp, grind =] lemma mem_cells_iff {K : CubicalComplex ι} {c : Subcube ι} :
    c ∈ K.cells ↔ c ∈ K := Iff.rfl

/-- Coercing `K` to `Set (Subcube ι)` returns `K.cells`. -/
lemma coe_def (K : CubicalComplex ι) : (K : Set (Subcube ι)) = K.cells := rfl

/-- Membership in a constructed cubical complex `⟨s, hfin, hdown⟩` reduces to membership in `s`. -/
@[simp] lemma mem_mk (s : Set (Subcube ι)) (hfin) (hdown) (c : Subcube ι) :
    c ∈ (⟨s, hfin, hdown⟩ : CubicalComplex ι) ↔ c ∈ s := Iff.rfl

/-- Two cubical complexes are equal if they contain the same subcube cells. -/
@[ext (iff := false)]
theorem ext {K L : CubicalComplex ι} (h : ∀ c, c ∈ K ↔ c ∈ L) : K = L :=
  SetLike.ext h

/-- Two cubical complexes are equal if and only if they contain the same subcube cells. -/
theorem ext_iff {K L : CubicalComplex ι} : K = L ↔ ∀ c, c ∈ K ↔ c ∈ L :=
  ⟨fun h _ ↦ h ▸ Iff.rfl, ext⟩

/-- Two cubical complexes are equal if and only if their underlying cell sets coincide. -/
theorem cells_inj {K L : CubicalComplex ι} : K.cells = L.cells ↔ K = L :=
  ⟨fun h ↦ ext fun c ↦ by rw [← mem_cells_iff, h, mem_cells_iff], congrArg cells⟩

/-- Every cell belonging to a cubical complex `K` is finite-dimensional. -/
theorem isFiniteDim_of_mem {K : CubicalComplex ι} {c : Subcube ι} (hc : c ∈ K) :
    c.IsFiniteDim := K.isFiniteDim_mem' hc

/-- Downward closure of a cubical complex under subcube face inclusion `d ≤ c`. -/
theorem mem_of_le {K : CubicalComplex ι} {c d : Subcube ι} (hc : c ∈ K) (hdc : d ≤ c) :
    d ∈ K := K.down_closed' hc hdc

/-- Every vertex of a cell `c ∈ K` spans a `0`-dimensional vertex cell `Subcube.vertex x ∈ K`. -/
theorem vertex_mem_of_mem_verts {K : CubicalComplex ι} {c : Subcube ι} {x : ι → Bool}
    (hc : c ∈ K) (hx : x ∈ c.verts) : Subcube.vertex x ∈ K :=
  mem_of_le hc (Subcube.vertex_le_iff.mpr hx)

/-- Inclusion partial order on cubical complexes. -/
instance instPartialOrder : PartialOrder (CubicalComplex ι) := .ofSetLike (CubicalComplex ι)

/-- Definitional expansion of subcomplex inclusion `K ≤ L`. -/
lemma le_def {K L : CubicalComplex ι} : (K ≤ L) = (∀ ⦃c⦄, c ∈ K → c ∈ L) := rfl

/-- Characterization of subcomplex inclusion `K ≤ L` by cell membership. -/
lemma le_iff {K L : CubicalComplex ι} : K ≤ L ↔ ∀ ⦃c⦄, c ∈ K → c ∈ L := Iff.rfl

/-- The empty cubical complex `⊥` with no cells. -/
instance instBot : Bot (CubicalComplex ι) where
  bot := ⟨∅, fun _ h ↦ h.elim, fun _ _ h _ ↦ h.elim⟩

/-- Definitional expansion of the empty cubical complex `⊥`. -/
lemma bot_def : (⊥ : CubicalComplex ι) = ⟨∅, fun _ h ↦ h.elim, fun _ _ h _ ↦ h.elim⟩ := rfl

/-- No subcube is a member of `⊥ : CubicalComplex ι`. -/
@[simp, grind =] lemma mem_bot_iff {c : Subcube ι} : c ∈ (⊥ : CubicalComplex ι) ↔ False := Iff.rfl

/-- No subcube belongs to the empty cubical complex `⊥`. -/
theorem notMem_bot {c : Subcube ι} : c ∉ (⊥ : CubicalComplex ι) := id

/-- The cell set of `⊥ : CubicalComplex ι` is empty. -/
@[simp] theorem cells_bot : (⊥ : CubicalComplex ι).cells = ∅ := rfl

/-- The top cubical complex `⊤` consisting of all finite-dimensional subcubes of
`{false, true} ^ ι`. -/
instance instTop : Top (CubicalComplex ι) where
  top := ⟨{c | c.IsFiniteDim}, fun _ h ↦ h, fun _ _ hc hdc ↦ hc.mono hdc⟩

/-- Definitional expansion of the top cubical complex `⊤`. -/
lemma top_def :
    (⊤ : CubicalComplex ι) = ⟨{c | c.IsFiniteDim}, fun _ h ↦ h, fun _ _ hc hdc ↦ hc.mono hdc⟩ := rfl

/-- A subcube belongs to `⊤ : CubicalComplex ι` if and only if it is finite-dimensional. -/
@[simp, grind =] theorem mem_top_iff {c : Subcube ι} :
    c ∈ (⊤ : CubicalComplex ι) ↔ c.IsFiniteDim := Iff.rfl

/-- Over a finite index type `ι`, every subcube belongs to `⊤ : CubicalComplex ι`. -/
theorem mem_top_of_finite [Finite ι] (c : Subcube ι) : c ∈ (⊤ : CubicalComplex ι) :=
  Subcube.isFiniteDim_of_finite c

/-- Binary join `K ⊔ L` of cubical complexes, given by union of cell sets. -/
instance instMax : Max (CubicalComplex ι) where
  max K L :=
    ⟨K.cells ∪ L.cells,
      fun _ h ↦ h.elim K.isFiniteDim_of_mem L.isFiniteDim_of_mem,
      fun _ _ h hdc ↦ h.elim (fun hc ↦ Or.inl (K.mem_of_le hc hdc))
        (fun hc ↦ Or.inr (L.mem_of_le hc hdc))⟩

/-- Binary meet `K ⊓ L` of cubical complexes, given by intersection of cell sets. -/
instance instMin : Min (CubicalComplex ι) where
  min K L :=
    ⟨K.cells ∩ L.cells,
      fun _ h ↦ K.isFiniteDim_of_mem h.1,
      fun _ _ h hdc ↦ ⟨K.mem_of_le h.1 hdc, L.mem_of_le h.2 hdc⟩⟩

/-- Arbitrary supremum `sSup S` of cubical complexes, given by set-theoretic union of cells. -/
instance instSupSet : SupSet (CubicalComplex ι) where
  sSup S :=
    ⟨⋃ K ∈ S, K.cells,
      fun _ hc ↦ by
        obtain ⟨K, _, hcK⟩ := Set.mem_iUnion₂.mp hc
        exact K.isFiniteDim_of_mem hcK,
      fun _ _ hc hdc ↦ by
        obtain ⟨K, hKS, hcK⟩ := Set.mem_iUnion₂.mp hc
        exact Set.mem_iUnion₂.mpr ⟨K, hKS, K.mem_of_le hcK hdc⟩⟩

/-- Arbitrary infimum `sInf S` of cubical complexes, given by finite-dimensional subcubes belonging
to every member of `S` (so `sInf ∅ = ⊤`). -/
instance instInfSet : InfSet (CubicalComplex ι) where
  sInf S :=
    ⟨{c | c.IsFiniteDim ∧ ∀ K ∈ S, c ∈ K},
      fun _ h ↦ h.1,
      fun _ _ h hdc ↦ ⟨h.1.mono hdc, fun K hKS ↦ K.mem_of_le (h.2 K hKS) hdc⟩⟩

/-- Complete join-semilattice structure on `CubicalComplex ι`. -/
instance instCompleteSemilatticeSup : CompleteSemilatticeSup (CubicalComplex ι) where
  isLUB_sSup _ :=
    ⟨fun _ hKS _ hcK ↦ Set.mem_iUnion₂.mpr ⟨_, hKS, hcK⟩,
      fun _ hL _ hc ↦ by
        obtain ⟨K, hKS, hcK⟩ := Set.mem_iUnion₂.mp hc
        exact hL hKS hcK⟩

/-- Complete meet-semilattice structure on `CubicalComplex ι`. -/
instance instCompleteSemilatticeInf : CompleteSemilatticeInf (CubicalComplex ι) where
  isGLB_sInf _ :=
    ⟨fun _ hKS _ hc ↦ hc.2 _ hKS,
      fun L hL _ hcL ↦ ⟨L.isFiniteDim_of_mem hcL, fun _ hKS ↦ hL hKS hcL⟩⟩

/-- Complete lattice structure on `CubicalComplex ι`. -/
instance instCompleteLattice : CompleteLattice (CubicalComplex ι) where
  sup := max
  le_sup_left _ _ := Set.subset_union_left
  le_sup_right _ _ := Set.subset_union_right
  sup_le _ _ _ := Set.union_subset
  inf := min
  inf_le_left _ _ := Set.inter_subset_left
  inf_le_right _ _ := Set.inter_subset_right
  le_inf _ _ _ := Set.subset_inter
  le_top K _ hc := K.isFiniteDim_of_mem hc
  bot_le _ _ hc := hc.elim

/-- A subcube belongs to `K ⊔ L` if and only if it belongs to `K` or `L`. -/
@[simp, grind =] theorem mem_sup_iff {K L : CubicalComplex ι} {c : Subcube ι} :
    c ∈ K ⊔ L ↔ c ∈ K ∨ c ∈ L := Iff.rfl

/-- The cell set of `K ⊔ L` is `K.cells ∪ L.cells`. -/
@[simp] theorem cells_sup (K L : CubicalComplex ι) : (K ⊔ L).cells = K.cells ∪ L.cells := rfl

/-- A subcube belongs to `K ⊓ L` if and only if it belongs to both `K` and `L`. -/
@[simp, grind =] theorem mem_inf_iff {K L : CubicalComplex ι} {c : Subcube ι} :
    c ∈ K ⊓ L ↔ c ∈ K ∧ c ∈ L := Iff.rfl

/-- The cell set of `K ⊓ L` is `K.cells ∩ L.cells`. -/
@[simp] theorem cells_inf (K L : CubicalComplex ι) : (K ⊓ L).cells = K.cells ∩ L.cells := rfl

/-- Membership characterization for an arbitrary supremum `sSup S` of cubical complexes. -/
@[simp] theorem mem_sSup_iff {S : Set (CubicalComplex ι)} {c : Subcube ι} :
    c ∈ sSup S ↔ ∃ K ∈ S, c ∈ K := by change c ∈ ⋃ K ∈ S, K.cells ↔ ∃ K ∈ S, c ∈ K; simp

/-- Membership characterization for an indexed supremum `⨆ a, f a` of cubical complexes. -/
@[simp] theorem mem_iSup_iff {α : Sort*} {f : α → CubicalComplex ι} {c : Subcube ι} :
    c ∈ ⨆ a, f a ↔ ∃ a, c ∈ f a := by rw [iSup, mem_sSup_iff]; simp

/-- Membership characterization for an arbitrary infimum `sInf S` of cubical complexes. -/
@[simp] theorem mem_sInf_iff {S : Set (CubicalComplex ι)} {c : Subcube ι} :
    c ∈ sInf S ↔ c.IsFiniteDim ∧ ∀ K ∈ S, c ∈ K := Iff.rfl

/-- Membership characterization for an indexed infimum `⨅ a, f a` of cubical complexes. -/
@[simp] theorem mem_iInf_iff {α : Sort*} {f : α → CubicalComplex ι} {c : Subcube ι} :
    c ∈ ⨅ a, f a ↔ c.IsFiniteDim ∧ ∀ a, c ∈ f a := by rw [iInf, mem_sInf_iff]; simp

/-- Complete distributive lattice structure on `CubicalComplex ι` under cell inclusion. -/
instance instCompleteDistribLattice : CompleteDistribLattice (CubicalComplex ι) :=
  CompleteDistribLattice.ofMinimalAxioms
    { inf_sSup_le_iSup_inf := fun K S c hc ↦ by
        rw [mem_inf_iff, mem_sSup_iff] at hc
        obtain ⟨hcK, L, hLS, hcL⟩ := hc
        rw [mem_iSup_iff]
        exact ⟨L, mem_iSup_iff.mpr ⟨hLS, hcK, hcL⟩⟩
      iInf_sup_le_sup_sInf := fun K S c hc ↦ by
        rw [mem_iInf_iff] at hc
        obtain ⟨hfin, hmem⟩ := hc
        rw [mem_sup_iff, mem_sInf_iff]
        by_cases hcK : c ∈ K
        · exact Or.inl hcK
        · refine Or.inr ⟨hfin, fun L hLS ↦ ?_⟩
          have hKL : c ∈ K ⊔ L := (mem_iInf_iff.mp (hmem L)).2 hLS
          exact (mem_sup_iff.mp hKL).resolve_left hcK }

/-- Default cubical complex on `ι`, given by the empty complex `⊥`. -/
instance instInhabited : Inhabited (CubicalComplex ι) := ⟨⊥⟩

/-- Over any coordinate index type `ι` (including empty `ι`), `⊥` and `⊤` are distinct because `⊤`
contains `Subcube.vertex (fun _ ↦ false)`. -/
theorem bot_ne_top : (⊥ : CubicalComplex ι) ≠ ⊤ := by
  intro h
  have hv : Subcube.vertex (fun _ ↦ false) ∈ (⊤ : CubicalComplex ι) :=
    mem_top_iff.mpr (Subcube.isFiniteDim_vertex _)
  rw [← h] at hv
  exact notMem_bot hv

/-- Unconditional nontriviality of `CubicalComplex ι` over any index type `ι`. -/
instance instNontrivial : Nontrivial (CubicalComplex ι) := ⟨⟨⊥, ⊤, bot_ne_top⟩⟩

end CarrierAndLattice

section VertexGaloisInsertion
variable {ι : Type*}

/-- Set of hypercube vertices `x : ι → Bool` whose `0`-cube `Subcube.vertex x` belongs to `K`. -/
def vertexSet (K : CubicalComplex ι) : Set (ι → Bool) := {x | Subcube.vertex x ∈ K}

/-- Definitional expansion of `CubicalComplex.vertexSet`. -/
lemma vertexSet_def (K : CubicalComplex ι) : K.vertexSet = {x | Subcube.vertex x ∈ K} := rfl

/-- Membership characterization for `CubicalComplex.vertexSet`. -/
@[simp, grind =] theorem mem_vertexSet_iff {K : CubicalComplex ι} {x : ι → Bool} :
    x ∈ K.vertexSet ↔ Subcube.vertex x ∈ K := Iff.rfl

/-- The vertex set of `⊥ : CubicalComplex ι` is empty. -/
@[simp] theorem vertexSet_bot : (⊥ : CubicalComplex ι).vertexSet = ∅ := by ext x; simp

/-- The vertex set of `⊤ : CubicalComplex ι` is `Set.univ`. -/
@[simp] theorem vertexSet_top : (⊤ : CubicalComplex ι).vertexSet = Set.univ := by
  ext x
  simp only [mem_vertexSet_iff, mem_top_iff, Set.mem_univ, iff_true]
  exact Subcube.isFiniteDim_vertex x

/-- The vertex set of `K ⊔ L` is the union of the vertex sets of `K` and `L`. -/
@[simp] theorem vertexSet_sup (K L : CubicalComplex ι) :
    (K ⊔ L).vertexSet = K.vertexSet ∪ L.vertexSet := by ext x; simp

/-- The vertex set of `K ⊓ L` is the intersection of the vertex sets of `K` and `L`. -/
@[simp] theorem vertexSet_inf (K L : CubicalComplex ι) :
    (K ⊓ L).vertexSet = K.vertexSet ∩ L.vertexSet := by ext x; simp

/-- `vertexSet` is monotone with respect to subcomplex inclusion. -/
theorem vertexSet_mono {K L : CubicalComplex ι} (hKL : K ≤ L) :
    K.vertexSet ⊆ L.vertexSet := fun _ hx ↦ hKL hx

/-- Every vertex of a cell `c ∈ K` belongs to `K.vertexSet`. -/
theorem verts_subset_vertexSet {K : CubicalComplex ι} {c : Subcube ι} (hc : c ∈ K) :
    c.verts ⊆ K.vertexSet := fun _ hx ↦ vertex_mem_of_mem_verts hc hx

/-- The vertex-induced cubical complex `ofVerts M` spanned by a vertex set `M : Set (ι → Bool)`,
consisting of all finite-dimensional subcubes whose vertices all lie in `M`. -/
def ofVerts (M : Set (ι → Bool)) : CubicalComplex ι where
  cells := {c | c.IsFiniteDim ∧ c.verts ⊆ M}
  isFiniteDim_mem' _ h := h.1
  down_closed' _ _ hc hdc := ⟨hc.1.mono hdc, (Subcube.le_iff_verts_subset.mp hdc).trans hc.2⟩

/-- Definitional expansion of `CubicalComplex.ofVerts`. -/
lemma ofVerts_def (M : Set (ι → Bool)) :
    ofVerts M =
      ⟨{c | c.IsFiniteDim ∧ c.verts ⊆ M},
        fun _ h ↦ h.1,
        fun _ _ hc hdc ↦ ⟨hc.1.mono hdc, (Subcube.le_iff_verts_subset.mp hdc).trans hc.2⟩⟩ := rfl

/-- Membership characterization for `CubicalComplex.ofVerts`. -/
@[simp, grind =] theorem mem_ofVerts_iff {M : Set (ι → Bool)} {c : Subcube ι} :
    c ∈ ofVerts M ↔ c.IsFiniteDim ∧ c.verts ⊆ M := Iff.rfl

/-- The vertex-induced complex of the empty vertex set is `⊥`. -/
@[simp] theorem ofVerts_empty : ofVerts (∅ : Set (ι → Bool)) = ⊥ := by
  ext c
  simp only [mem_ofVerts_iff, Set.subset_empty_iff, mem_bot_iff, iff_false, not_and]
  exact fun _ ↦ c.verts_nonempty.ne_empty

/-- The vertex-induced complex of `Set.univ` is `⊤`. -/
@[simp] theorem ofVerts_univ : ofVerts (Set.univ : Set (ι → Bool)) = ⊤ := by ext c; simp

/-- `ofVerts` preserves binary intersections of vertex sets. -/
@[simp] theorem ofVerts_inter (M₁ M₂ : Set (ι → Bool)) :
    ofVerts (M₁ ∩ M₂) = ofVerts M₁ ⊓ ofVerts M₂ := by
  ext c
  simp only [mem_ofVerts_iff, Set.subset_inter_iff, mem_inf_iff]
  tauto

/-- `ofVerts` is monotone with respect to vertex set inclusion. -/
theorem ofVerts_mono {M₁ M₂ : Set (ι → Bool)} (h : M₁ ⊆ M₂) : ofVerts M₁ ≤ ofVerts M₂ :=
  fun _ hc ↦ ⟨hc.1, hc.2.trans h⟩

/-- The vertex set of `ofVerts M` recovers `M`. -/
@[simp] theorem vertexSet_ofVerts (M : Set (ι → Bool)) : (ofVerts M).vertexSet = M := by
  ext x
  simp only [mem_vertexSet_iff, mem_ofVerts_iff, Subcube.verts_vertex, Set.singleton_subset_iff,
    and_iff_right_iff_imp]
  exact fun _ ↦ Subcube.isFiniteDim_vertex x

/-- Adjunction equivalence between `vertexSet` and `ofVerts`: `K.vertexSet ⊆ M ↔ K ≤ ofVerts M`. -/
theorem vertexSet_subset_iff_le_ofVerts {K : CubicalComplex ι} {M : Set (ι → Bool)} :
    K.vertexSet ⊆ M ↔ K ≤ ofVerts M := by
  constructor
  · intro h c hc
    exact ⟨K.isFiniteDim_of_mem hc, (verts_subset_vertexSet hc).trans h⟩
  · intro h x hx
    have hv := (mem_ofVerts_iff.mp (h hx)).2
    rwa [Subcube.verts_vertex, Set.singleton_subset_iff] at hv

/-- Every cubical complex is a subcomplex of the complex induced by its vertex set. -/
theorem le_ofVerts_vertexSet (K : CubicalComplex ι) : K ≤ ofVerts K.vertexSet :=
  vertexSet_subset_iff_le_ofVerts.mp Set.Subset.rfl

/-- Galois connection between `CubicalComplex.vertexSet` and `CubicalComplex.ofVerts`. -/
theorem gcVertexSetOfVerts : GaloisConnection (@vertexSet ι) (@ofVerts ι) :=
  fun _ _ ↦ vertexSet_subset_iff_le_ofVerts

/-- Galois insertion from `CubicalComplex ι` to `Set (ι → Bool)` via `(vertexSet, ofVerts)`. -/
def giVertexSetOfVerts : GaloisInsertion (@vertexSet ι) (@ofVerts ι) :=
  gcVertexSetOfVerts.toGaloisInsertion fun M ↦ (vertexSet_ofVerts M).ge

end VertexGaloisInsertion

section CubesBoundariesSkeletaPurity
variable {ι : Type*}

/-- The principal closed cube complex `cube c hc` generated by a finite-dimensional subcube `c`,
consisting of all subfaces `d ≤ c`. -/
def cube (c : Subcube ι) (hc : c.IsFiniteDim) : CubicalComplex ι where
  cells := {d | d ≤ c}
  isFiniteDim_mem' _ hd := hc.mono hd
  down_closed' _ _ hd₁ hd₂ := hd₂.trans hd₁

/-- Definitional expansion of `CubicalComplex.cube`. -/
lemma cube_def (c : Subcube ι) (hc : c.IsFiniteDim) :
    cube c hc = ⟨{d | d ≤ c}, fun _ hd ↦ hc.mono hd, fun _ _ hd₁ hd₂ ↦ hd₂.trans hd₁⟩ := rfl

/-- Membership characterization for `CubicalComplex.cube`. -/
@[simp, grind =] theorem mem_cube_iff {c d : Subcube ι} {hc : c.IsFiniteDim} :
    d ∈ cube c hc ↔ d ≤ c := Iff.rfl

/-- A finite-dimensional subcube `c` belongs to its own principal closed cube `cube c hc`. -/
theorem self_mem_cube (c : Subcube ι) (hc : c.IsFiniteDim) : c ∈ cube c hc :=
  mem_cube_iff.mpr le_rfl

/-- `cube c hc` is a subcomplex of `K` if and only if `c ∈ K`. -/
@[simp] theorem cube_le_iff {c : Subcube ι} {hc : c.IsFiniteDim} {K : CubicalComplex ι} :
    cube c hc ≤ K ↔ c ∈ K :=
  ⟨fun h ↦ h (self_mem_cube c hc), fun hcK _ hd ↦ K.mem_of_le hcK hd⟩

/-- The vertex set of `cube c hc` is `c.verts`. -/
@[simp] theorem vertexSet_cube (c : Subcube ι) (hc : c.IsFiniteDim) :
    (cube c hc).vertexSet = c.verts := by ext x; simp

/-- The principal closed cube `cube c hc` coincides with the vertex-induced complex
`ofVerts c.verts`. -/
theorem cube_eq_ofVerts_verts (c : Subcube ι) (hc : c.IsFiniteDim) :
    cube c hc = ofVerts c.verts := by
  ext d
  simp only [mem_cube_iff, mem_ofVerts_iff, ← Subcube.le_iff_verts_subset]
  exact ⟨fun h ↦ ⟨hc.mono h, h⟩, fun h ↦ h.2⟩

/-- Every principal closed cube `cube c hc` has finitely many cells. -/
theorem finite_cells_cube (c : Subcube ι) (hc : c.IsFiniteDim) : (cube c hc).cells.Finite :=
  hc.finite_Iic

/-- The `0`-dimensional cubical complex consisting solely of a single vertex cell
`Subcube.vertex x`. -/
def point (x : ι → Bool) : CubicalComplex ι :=
  cube (Subcube.vertex x) (Subcube.isFiniteDim_vertex x)

/-- Definitional expansion of `CubicalComplex.point`. -/
lemma point_def (x : ι → Bool) :
    point x = cube (Subcube.vertex x) (Subcube.isFiniteDim_vertex x) := rfl

/-- The only cell belonging to `point x` is `Subcube.vertex x`. -/
@[simp, grind =] theorem mem_point_iff {x : ι → Bool} {c : Subcube ι} :
    c ∈ point x ↔ c = Subcube.vertex x := by
  rw [point_def, mem_cube_iff, Subcube.le_vertex_iff]

/-- The boundary complex `cubeBoundary c hc` of a finite-dimensional subcube `c`, consisting of all
proper subfaces `d < c`. -/
def cubeBoundary (c : Subcube ι) (hc : c.IsFiniteDim) : CubicalComplex ι where
  cells := {d | d < c}
  isFiniteDim_mem' _ hd := hc.mono hd.le
  down_closed' _ _ hd₁ hd₂ := lt_of_le_of_lt hd₂ hd₁

/-- Definitional expansion of `CubicalComplex.cubeBoundary`. -/
lemma cubeBoundary_def (c : Subcube ι) (hc : c.IsFiniteDim) :
    cubeBoundary c hc =
      ⟨{d | d < c}, fun _ hd ↦ hc.mono hd.le, fun _ _ hd₁ hd₂ ↦ lt_of_le_of_lt hd₂ hd₁⟩ := rfl

/-- Membership characterization for `CubicalComplex.cubeBoundary`. -/
@[simp, grind =] theorem mem_cubeBoundary_iff {c d : Subcube ι} {hc : c.IsFiniteDim} :
    d ∈ cubeBoundary c hc ↔ d < c := Iff.rfl

/-- `cubeBoundary c hc` is a subcomplex of `cube c hc`. -/
theorem cubeBoundary_le_cube (c : Subcube ι) (hc : c.IsFiniteDim) :
    cubeBoundary c hc ≤ cube c hc := fun _ hd ↦ mem_cube_iff.mpr (mem_cubeBoundary_iff.mp hd).le

/-- A subcube `c` never belongs to its own proper boundary `cubeBoundary c hc`. -/
theorem notMem_cubeBoundary_self (c : Subcube ι) (hc : c.IsFiniteDim) :
    c ∉ cubeBoundary c hc := lt_irrefl c

/-- `cubeBoundary c hc` is a strict subcomplex of `cube c hc`. -/
theorem cubeBoundary_lt_cube (c : Subcube ι) (hc : c.IsFiniteDim) :
    cubeBoundary c hc < cube c hc :=
  lt_of_le_of_ne (cubeBoundary_le_cube c hc) fun h ↦
    notMem_cubeBoundary_self c hc (h ▸ self_mem_cube c hc)

/-- Every cube boundary `cubeBoundary c hc` has finitely many cells. -/
theorem finite_cells_cubeBoundary (c : Subcube ι) (hc : c.IsFiniteDim) :
    (cubeBoundary c hc).cells.Finite :=
  (finite_cells_cube c hc).subset (cubeBoundary_le_cube c hc)

/-- When `1 ≤ c.dim`, removing the top cell `c` preserves all vertices of `c`. -/
theorem vertexSet_cubeBoundary_of_pos {c : Subcube ι} (hc : c.IsFiniteDim) (hd : 1 ≤ c.dim) :
    (cubeBoundary c hc).vertexSet = c.verts := by
  ext x
  simp only [mem_vertexSet_iff, mem_cubeBoundary_iff]
  refine ⟨fun h ↦ Subcube.vertex_le_iff.mp h.le, fun hx ↦ ?_⟩
  refine lt_of_le_of_ne (Subcube.vertex_le_iff.mpr hx) fun heq ↦ ?_
  have hdim : c.dim = 0 := heq ▸ Subcube.dim_vertex x
  omega

/-- The `n`-skeleton `K.skeleton n` of a cubical complex `K`, consisting of all cells of `K` of
combinatorial dimension at most `n`. -/
noncomputable def skeleton (K : CubicalComplex ι) (n : ℕ) : CubicalComplex ι where
  cells := {c ∈ K.cells | c.dim ≤ n}
  isFiniteDim_mem' _ h := K.isFiniteDim_of_mem h.1
  down_closed' _ _ hc hdc :=
    ⟨K.mem_of_le hc.1 hdc, ((K.isFiniteDim_of_mem hc.1).dim_mono hdc).trans hc.2⟩

/-- Definitional expansion of `CubicalComplex.skeleton`. -/
lemma skeleton_def (K : CubicalComplex ι) (n : ℕ) :
    K.skeleton n =
      ⟨{c ∈ K.cells | c.dim ≤ n},
        fun _ h ↦ K.isFiniteDim_of_mem h.1,
        fun _ _ hc hdc ↦
          ⟨K.mem_of_le hc.1 hdc, ((K.isFiniteDim_of_mem hc.1).dim_mono hdc).trans hc.2⟩⟩ := rfl

/-- Membership characterization for `CubicalComplex.skeleton`. -/
@[simp, grind =] theorem mem_skeleton_iff {K : CubicalComplex ι} {n : ℕ} {c : Subcube ι} :
    c ∈ K.skeleton n ↔ c ∈ K ∧ c.dim ≤ n := Iff.rfl

/-- Every skeleton `K.skeleton n` is a subcomplex of `K`. -/
theorem skeleton_le (K : CubicalComplex ι) (n : ℕ) : K.skeleton n ≤ K := fun _ h ↦ h.1

/-- `skeleton` is monotone in both the cubical complex and the dimension bound. -/
theorem skeleton_mono {K L : CubicalComplex ι} {m n : ℕ} (hKL : K ≤ L) (hmn : m ≤ n) :
    K.skeleton m ≤ L.skeleton n := fun _ hc ↦ ⟨hKL hc.1, hc.2.trans hmn⟩

/-- Every `n`-skeleton of `⊥` is `⊥`. -/
@[simp] theorem skeleton_bot (n : ℕ) : (⊥ : CubicalComplex ι).skeleton n = ⊥ := by ext c; simp

/-- Taking the `n`-skeleton is idempotent. -/
@[simp] theorem skeleton_idem (K : CubicalComplex ι) (n : ℕ) :
    (K.skeleton n).skeleton n = K.skeleton n := by ext c; simp

/-- Taking any `n`-skeleton preserves the vertex set of `K`. -/
@[simp] theorem vertexSet_skeleton (K : CubicalComplex ι) (n : ℕ) :
    (K.skeleton n).vertexSet = K.vertexSet := by ext x; simp

/-- For a finite-dimensional `(d + 1)`-cube `c`, `cubeBoundary c hc` equals the `d`-skeleton of
`cube c hc`. -/
theorem cubeBoundary_eq_skeleton_cube {c : Subcube ι} (hc : c.IsFiniteDim) {d : ℕ}
    (hd : c.dim = d + 1) : cubeBoundary c hc = (cube c hc).skeleton d := by
  ext e
  simp only [mem_cubeBoundary_iff, mem_skeleton_iff, mem_cube_iff]
  constructor
  · intro hlt
    have hdim := hc.dim_lt_of_lt hlt
    exact ⟨hlt.le, by omega⟩
  · rintro ⟨hle, hdim⟩
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    subst heq
    omega

/-- A cubical complex `K` is pure of dimension `d` if every cell of `K` is a face of some
`d`-dimensional cell in `K`. -/
def IsPure (K : CubicalComplex ι) (d : ℕ) : Prop :=
  ∀ ⦃c : Subcube ι⦄, c ∈ K → ∃ e ∈ K, c ≤ e ∧ e.dim = d

/-- Definitional expansion of `CubicalComplex.IsPure`. -/
lemma isPure_def (K : CubicalComplex ι) (d : ℕ) :
    K.IsPure d = (∀ ⦃c : Subcube ι⦄, c ∈ K → ∃ e ∈ K, c ≤ e ∧ e.dim = d) := rfl

/-- Characterization of `CubicalComplex.IsPure` by maximal-dimension containment. -/
theorem isPure_iff {K : CubicalComplex ι} {d : ℕ} :
    K.IsPure d ↔ ∀ ⦃c : Subcube ι⦄, c ∈ K → ∃ e ∈ K, c ≤ e ∧ e.dim = d := Iff.rfl

/-- Every cell of a cubical complex pure of dimension `d` has dimension at most `d`. -/
theorem IsPure.dim_le {K : CubicalComplex ι} {d : ℕ} (hK : K.IsPure d) {c : Subcube ι}
    (hc : c ∈ K) : c.dim ≤ d := by
  obtain ⟨e, heK, hce, hdim⟩ := hK hc
  exact hdim ▸ (K.isFiniteDim_of_mem heK).dim_mono hce

/-- The empty cubical complex `⊥` is vacuously pure of every dimension `d`. -/
@[simp] theorem isPure_bot (d : ℕ) : (⊥ : CubicalComplex ι).IsPure d := fun _ hc ↦ hc.elim

/-- Every principal closed cube `cube c hc` is pure of dimension `c.dim`. -/
theorem isPure_cube (c : Subcube ι) (hc : c.IsFiniteDim) : (cube c hc).IsPure c.dim :=
  fun _ hd ↦ ⟨c, self_mem_cube c hc, hd, rfl⟩

/-- The boundary `cubeBoundary c hc` of a `(d + 1)`-dimensional subcube `c` is pure of dimension
`d`. -/
theorem isPure_cubeBoundary {c : Subcube ι} (hc : c.IsFiniteDim) {d : ℕ} (hd : c.dim = d + 1) :
    (cubeBoundary c hc).IsPure d := by
  intro e he
  rw [mem_cubeBoundary_iff] at he
  have hsub : ¬ c.freeSet ⊆ e.freeSet := fun h ↦
    he.ne (Subcube.eq_of_le_of_freeSet_eq he.le
      (Set.Subset.antisymm (Subcube.freeSet_mono he.le) h))
  obtain ⟨i, hic, hie⟩ := Set.not_subset.mp hsub
  rw [Subcube.mem_freeSet_iff] at hie
  cases hei : e i with
  | none => exact (hie hei).elim
  | some b =>
    refine ⟨c.facet i b, ?_, ?_, ?_⟩
    · exact mem_cubeBoundary_iff.mpr (Subcube.facet_lt_of_mem_freeSet hic b)
    · intro j b' hfj
      by_cases hji : j = i
      · subst hji
        rw [Subcube.facet_apply_self] at hfj
        exact hei.trans hfj
      · rw [Subcube.facet_apply_of_ne hji] at hfj
        exact he.le j b' hfj
    · have hfacet := hc.dim_facet_of_mem_freeSet hic b
      omega

end CubesBoundariesSkeletaPurity

section Products
variable {ι κ : Type*}

/-- Cartesian product `K.prod L` of cubical complexes on `ι` and `κ`, realized as a cubical complex
on `ι ⊕ κ` via `Subcube.sumEquivProd`. -/
def prod (K : CubicalComplex ι) (L : CubicalComplex κ) : CubicalComplex (ι ⊕ κ) where
  cells := {c | (Subcube.sumEquivProd c).1 ∈ K ∧ (Subcube.sumEquivProd c).2 ∈ L}
  isFiniteDim_mem' _ hc := Subcube.isFiniteDim_sumEquivProd_iff.mpr
    ⟨K.isFiniteDim_of_mem hc.1, L.isFiniteDim_of_mem hc.2⟩
  down_closed' c d hc hdc := by
    have hle : Subcube.sumEquivProd d ≤ Subcube.sumEquivProd c :=
      Subcube.sumEquivProd.monotone hdc
    exact ⟨K.mem_of_le hc.1 hle.1, L.mem_of_le hc.2 hle.2⟩

/-- Definitional expansion of `CubicalComplex.prod`. -/
lemma prod_def (K : CubicalComplex ι) (L : CubicalComplex κ) :
    K.prod L =
      ⟨{c | (Subcube.sumEquivProd c).1 ∈ K ∧ (Subcube.sumEquivProd c).2 ∈ L},
        fun _ hc ↦ Subcube.isFiniteDim_sumEquivProd_iff.mpr
          ⟨K.isFiniteDim_of_mem hc.1, L.isFiniteDim_of_mem hc.2⟩,
        fun _ _ hc hdc ↦
          let hle := Subcube.sumEquivProd.monotone hdc
          ⟨K.mem_of_le hc.1 hle.1, L.mem_of_le hc.2 hle.2⟩⟩ := rfl

/-- Membership characterization for `CubicalComplex.prod`. -/
@[simp, grind =] theorem mem_prod_iff {K : CubicalComplex ι} {L : CubicalComplex κ}
    {c : Subcube (ι ⊕ κ)} :
    c ∈ K.prod L ↔ (Subcube.sumEquivProd c).1 ∈ K ∧ (Subcube.sumEquivProd c).2 ∈ L := Iff.rfl

/-- Membership of a product subcube `Subcube.sumEquivProd.symm (c₁, c₂)` in `K.prod L` holds iff
`c₁ ∈ K` and `c₂ ∈ L`. -/
theorem sumEquivProd_symm_mem_prod_iff {K : CubicalComplex ι} {L : CubicalComplex κ}
    {c₁ : Subcube ι} {c₂ : Subcube κ} :
    Subcube.sumEquivProd.symm (c₁, c₂) ∈ K.prod L ↔ c₁ ∈ K ∧ c₂ ∈ L := by
  rw [mem_prod_iff, OrderIso.apply_symm_apply]

/-- Cartesian product of cubical complexes is monotone in both factors. -/
theorem prod_mono {K₁ K₂ : CubicalComplex ι} {L₁ L₂ : CubicalComplex κ}
    (hK : K₁ ≤ K₂) (hL : L₁ ≤ L₂) : K₁.prod L₁ ≤ K₂.prod L₂ :=
  fun _ hc ↦ ⟨hK hc.1, hL hc.2⟩

/-- Product with `⊥` on the left is `⊥`. -/
@[simp] theorem bot_prod (L : CubicalComplex κ) : (⊥ : CubicalComplex ι).prod L = ⊥ := by
  ext c; simp

/-- Product with `⊥` on the right is `⊥`. -/
@[simp] theorem prod_bot (K : CubicalComplex ι) : K.prod (⊥ : CubicalComplex κ) = ⊥ := by
  ext c; simp

/-- Product of `⊤` with `⊤` is `⊤`. -/
@[simp] theorem top_prod_top :
    (⊤ : CubicalComplex ι).prod (⊤ : CubicalComplex κ) = ⊤ := by
  ext c
  rw [mem_prod_iff, mem_top_iff, mem_top_iff, mem_top_iff, Subcube.isFiniteDim_sumEquivProd_iff]

/-- Cartesian products commute with binary intersections of cubical complexes. -/
theorem prod_inf_prod (K₁ K₂ : CubicalComplex ι) (L₁ L₂ : CubicalComplex κ) :
    (K₁.prod L₁) ⊓ (K₂.prod L₂) = (K₁ ⊓ K₂).prod (L₁ ⊓ L₂) := by
  ext c
  simp only [mem_inf_iff, mem_prod_iff]
  tauto

/-- Product of two principal closed cubes equals the principal closed cube of their product. -/
theorem cube_prod_cube {c₁ : Subcube ι} {c₂ : Subcube κ}
    (hc₁ : c₁.IsFiniteDim) (hc₂ : c₂.IsFiniteDim) :
    (cube c₁ hc₁).prod (cube c₂ hc₂) =
      cube (Subcube.sumEquivProd.symm (c₁, c₂))
        (Subcube.isFiniteDim_sumEquivProd_iff.mpr
          (by rw [OrderIso.apply_symm_apply]; exact ⟨hc₁, hc₂⟩)) := by
  ext d
  rw [mem_prod_iff, mem_cube_iff, mem_cube_iff, mem_cube_iff,
    ← Subcube.sumEquivProd.map_rel_iff, OrderIso.apply_symm_apply, Prod.mk_le_mk]

/-- Purity is additive across Cartesian products of cubical complexes. -/
theorem IsPure.prod {K : CubicalComplex ι} {L : CubicalComplex κ} {d₁ d₂ : ℕ}
    (hK : K.IsPure d₁) (hL : L.IsPure d₂) : (K.prod L).IsPure (d₁ + d₂) := by
  intro c hc
  obtain ⟨hc₁, hc₂⟩ := mem_prod_iff.mp hc
  obtain ⟨e₁, he₁K, hle₁, hdim₁⟩ := hK hc₁
  obtain ⟨e₂, he₂L, hle₂, hdim₂⟩ := hL hc₂
  refine ⟨Subcube.sumEquivProd.symm (e₁, e₂),
    sumEquivProd_symm_mem_prod_iff.mpr ⟨he₁K, he₂L⟩, ?_, ?_⟩
  · rw [← Subcube.sumEquivProd.map_rel_iff, OrderIso.apply_symm_apply]
    exact ⟨hle₁, hle₂⟩
  · rw [(K.isFiniteDim_of_mem he₁K).dim_sumEquivProd_symm (L.isFiniteDim_of_mem he₂L),
      hdim₁, hdim₂]

/-- Canonical equivalence between the cells of `K.prod L` and pairs of cells of `K` and `L`. -/
def cellsProdEquiv (K : CubicalComplex ι) (L : CubicalComplex κ) :
    {c // c ∈ K.prod L} ≃ {c₁ // c₁ ∈ K} × {c₂ // c₂ ∈ L} where
  toFun c := (⟨(Subcube.sumEquivProd c.val).1, c.property.1⟩, ⟨(Subcube.sumEquivProd c.val).2,
      c.property.2⟩)
  invFun p := ⟨Subcube.sumEquivProd.symm (p.1.val, p.2.val),
    sumEquivProd_symm_mem_prod_iff.mpr ⟨p.1.property, p.2.property⟩⟩
  left_inv c := Subtype.ext (Subcube.sumEquivProd.symm_apply_apply c.val)
  right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ by ext <;> (dsimp only; rw [OrderIso.apply_symm_apply])

/-- First-factor underlying subcube of `cellsProdEquiv K L c`. -/
@[simp] theorem coe_cellsProdEquiv_fst (K : CubicalComplex ι) (L : CubicalComplex κ)
    (c : {c // c ∈ K.prod L}) :
    ((cellsProdEquiv K L c).1 : Subcube ι) = (Subcube.sumEquivProd c.val).1 := rfl

/-- Second-factor underlying subcube of `cellsProdEquiv K L c`. -/
@[simp] theorem coe_cellsProdEquiv_snd (K : CubicalComplex ι) (L : CubicalComplex κ)
    (c : {c // c ∈ K.prod L}) :
    ((cellsProdEquiv K L c).2 : Subcube κ) = (Subcube.sumEquivProd c.val).2 := rfl

/-- Underlying subcube of `(cellsProdEquiv K L).symm p`. -/
@[simp] theorem coe_cellsProdEquiv_symm (K : CubicalComplex ι) (L : CubicalComplex κ)
    (p : {c₁ // c₁ ∈ K} × {c₂ // c₂ ∈ L}) :
    ((cellsProdEquiv K L).symm p : Subcube (ι ⊕ κ)) =
      Subcube.sumEquivProd.symm (p.1.val, p.2.val) := rfl

/-- The Cartesian product of two finite cubical complexes has finitely many cells. -/
theorem Finite.cells_prod {K : CubicalComplex ι} {L : CubicalComplex κ}
    (hK : K.cells.Finite) (hL : L.cells.Finite) : (K.prod L).cells.Finite := by
  have : Finite {c₁ // c₁ ∈ K} := hK.to_subtype
  have : Finite {c₂ // c₂ ∈ L} := hL.to_subtype
  have : Finite {c // c ∈ K.prod L} := Finite.of_equiv _ (cellsProdEquiv K L).symm
  exact Set.toFinite (K.prod L).cells

end Products

section GraphSubdivisionCounts
variable {ι : Type*}

/-- The `1`-skeleton simple graph `K.oneSkeleton` on `{false, true} ^ ι`: two distinct vertices
`x, y` are adjacent iff `Subcube.vertex x ⊔ Subcube.vertex y` is a `1`-dimensional cell of `K`. -/
noncomputable def oneSkeleton (K : CubicalComplex ι) : SimpleGraph (ι → Bool) where
  Adj x y :=
    x ≠ y ∧ Subcube.vertex x ⊔ Subcube.vertex y ∈ K ∧ (Subcube.vertex x ⊔ Subcube.vertex y).dim = 1
  symm :=
    ⟨fun x y ⟨hne, hmem, hdim⟩ ↦
      ⟨hne.symm, sup_comm (Subcube.vertex x) (Subcube.vertex y) ▸ hmem,
        sup_comm (Subcube.vertex x) (Subcube.vertex y) ▸ hdim⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional expansion of `CubicalComplex.oneSkeleton`. -/
lemma oneSkeleton_def (K : CubicalComplex ι) :
    K.oneSkeleton =
      { Adj := fun x y ↦ x ≠ y ∧ Subcube.vertex x ⊔ Subcube.vertex y ∈ K ∧
          (Subcube.vertex x ⊔ Subcube.vertex y).dim = 1
        symm := ⟨fun x y ⟨hne, hmem, hdim⟩ ↦
          ⟨hne.symm, sup_comm (Subcube.vertex x) (Subcube.vertex y) ▸ hmem,
            sup_comm (Subcube.vertex x) (Subcube.vertex y) ▸ hdim⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := rfl

/-- Adjacency characterization in the `1`-skeleton graph `K.oneSkeleton`. -/
@[simp, grind =] theorem oneSkeleton_adj {K : CubicalComplex ι} {x y : ι → Bool} :
    K.oneSkeleton.Adj x y ↔
      x ≠ y ∧ Subcube.vertex x ⊔ Subcube.vertex y ∈ K ∧
        (Subcube.vertex x ⊔ Subcube.vertex y).dim = 1 := Iff.rfl

/-- `oneSkeleton` is monotone with respect to subcomplex inclusion. -/
theorem oneSkeleton_mono {K L : CubicalComplex ι} (hKL : K ≤ L) :
    K.oneSkeleton ≤ L.oneSkeleton :=
  fun _ _ ⟨hne, hmem, hdim⟩ ↦ ⟨hne, hKL hmem, hdim⟩

/-- The `1`-skeleton graph of `⊥` is the empty graph `⊥`. -/
@[simp] theorem oneSkeleton_bot : (⊥ : CubicalComplex ι).oneSkeleton = ⊥ := by
  ext x y; simp

/-- Passing to the `n`-skeleton for any `1 ≤ n` preserves the `1`-skeleton graph. -/
theorem oneSkeleton_skeleton (K : CubicalComplex ι) {n : ℕ} (hn : 1 ≤ n) :
    (K.skeleton n).oneSkeleton = K.oneSkeleton := by
  ext x y
  simp only [oneSkeleton_adj, mem_skeleton_iff]
  refine ⟨fun ⟨hne, ⟨hmem, _⟩, hdim⟩ ↦ ⟨hne, hmem, hdim⟩,
    fun ⟨hne, hmem, hdim⟩ ↦ ⟨hne, ⟨hmem, hdim ▸ hn⟩, hdim⟩⟩

/-- Adjacency in `K.oneSkeleton` holds iff `Subcube.vertex x ⊔ Subcube.vertex y ∈ K` and `x, y`
differ at a unique coordinate `i : ι`. -/
theorem oneSkeleton_adj_iff_existsUnique_coord {K : CubicalComplex ι} {x y : ι → Bool} :
    K.oneSkeleton.Adj x y ↔
      Subcube.vertex x ⊔ Subcube.vertex y ∈ K ∧ ∃! i, x i ≠ y i := by
  rw [oneSkeleton_adj]
  constructor
  · rintro ⟨_, hmem, hdim⟩
    exact ⟨hmem, Subcube.dim_vertex_sup_vertex_eq_one_iff.mp ⟨K.isFiniteDim_of_mem hmem, hdim⟩⟩
  · rintro ⟨hmem, huniq⟩
    have h1 := Subcube.dim_vertex_sup_vertex_eq_one_iff.mpr huniq
    obtain ⟨i, hi, _⟩ := huniq
    exact ⟨fun heq ↦ hi (congrArg (fun f ↦ f i) heq), hmem, h1.2⟩

/-- Bundled cell subtype `{c : Subcube ι // c ∈ K}`, forming the face poset of `K` under subcube
inclusion. -/
abbrev Cell (K : CubicalComplex ι) := {c : Subcube ι // c ∈ K}

/-- Face partial order on `K.Cell` agrees with subcube inclusion. -/
theorem Cell.le_iff {K : CubicalComplex ι} {a b : K.Cell} : a ≤ b ↔ (a : Subcube ι) ≤ b := Iff.rfl

/-- Strict face order on `K.Cell` agrees with strict subcube inclusion. -/
theorem Cell.lt_iff {K : CubicalComplex ι} {a b : K.Cell} : a < b ↔ (a : Subcube ι) < b := Iff.rfl

/-- Low-priority classical decidable equality fallback on `K.Cell`, enabling simplicial maps on
barycentric subdivisions over arbitrary index types without overriding computable `DecidableEq`
when `[Fintype ι]` is available. -/
noncomputable instance (priority := low) instDecidableEqCell (K : CubicalComplex ι) :
    DecidableEq K.Cell :=
  Classical.typeDecidableEq K.Cell

/-- The first barycentric subdivision of a cubical complex `K`, defined as the order complex
`TauCeti.AbstractSimplicialComplex.orderComplex K.Cell` of its face poset. -/
noncomputable def barycentricSubdivision (K : CubicalComplex ι) :
    AbstractSimplicialComplex K.Cell :=
  TauCeti.AbstractSimplicialComplex.orderComplex K.Cell

/-- Definitional expansion of `CubicalComplex.barycentricSubdivision`. -/
lemma barycentricSubdivision_def (K : CubicalComplex ι) :
    K.barycentricSubdivision = TauCeti.AbstractSimplicialComplex.orderComplex K.Cell := rfl

/-- Membership characterization for simplices of `K.barycentricSubdivision` as nonempty chains in
`K.Cell`. -/
@[simp] theorem mem_barycentricSubdivision_iff {K : CubicalComplex ι} {σ : Finset K.Cell} :
    σ ∈ K.barycentricSubdivision ↔ σ.Nonempty ∧ IsChain (· ≤ ·) (↑σ : Set K.Cell) := by
  rw [barycentricSubdivision_def, TauCeti.AbstractSimplicialComplex.mem_orderComplex_iff]

/-- Order homomorphism `K.Cell →o L.Cell` induced by a cubical subcomplex inclusion `K ≤ L`. -/
def inclusionOrderHom {K L : CubicalComplex ι} (hKL : K ≤ L) : K.Cell →o L.Cell :=
  ⟨fun c ↦ ⟨c.val, hKL c.property⟩, fun _ _ h ↦ h⟩

/-- Evaluation of `inclusionOrderHom hKL` on a cell `c : K.Cell`. -/
@[simp] theorem inclusionOrderHom_apply {K L : CubicalComplex ι} (hKL : K ≤ L) (c : K.Cell) :
    inclusionOrderHom hKL c = ⟨c.val, hKL c.property⟩ := rfl

/-- Simplicial map on first barycentric subdivisions induced by an inclusion `K ≤ L`. -/
noncomputable def barycentricSubdivisionMap {K L : CubicalComplex ι} (hKL : K ≤ L) :
    PreAbstractSimplicialComplex.SimplicialMap
      K.barycentricSubdivision.toPreAbstractSimplicialComplex
      L.barycentricSubdivision.toPreAbstractSimplicialComplex :=
  TauCeti.AbstractSimplicialComplex.orderComplexMap (inclusionOrderHom hKL)

/-- Definitional expansion of `CubicalComplex.barycentricSubdivisionMap`. -/
lemma barycentricSubdivisionMap_def {K L : CubicalComplex ι} (hKL : K ≤ L) :
    barycentricSubdivisionMap hKL =
      TauCeti.AbstractSimplicialComplex.orderComplexMap (inclusionOrderHom hKL) := rfl

/-- Evaluation of `barycentricSubdivisionMap hKL` on a cell `c : K.Cell`. -/
@[simp] theorem barycentricSubdivisionMap_apply {K L : CubicalComplex ι}
    (hKL : K ≤ L) (c : K.Cell) :
    barycentricSubdivisionMap hKL c = ⟨c.val, hKL c.property⟩ :=
  TauCeti.AbstractSimplicialComplex.orderComplexMap_apply (inclusionOrderHom hKL) c

/-- The barycentric subdivision map induced by `K ≤ K` is the identity simplicial map. -/
@[simp] theorem barycentricSubdivisionMap_refl (K : CubicalComplex ι) (h : K ≤ K) :
    barycentricSubdivisionMap h =
      PreAbstractSimplicialComplex.SimplicialMap.id
        K.barycentricSubdivision.toPreAbstractSimplicialComplex :=
  TauCeti.AbstractSimplicialComplex.orderComplexMap_id

/-- Composition of barycentric subdivision maps equals the map of the composite inclusion. -/
@[simp] theorem barycentricSubdivisionMap_comp {K L N : CubicalComplex ι}
    (hLN : L ≤ N) (hKL : K ≤ L) :
    (barycentricSubdivisionMap hLN).comp (barycentricSubdivisionMap hKL) =
      barycentricSubdivisionMap (hKL.trans hLN) :=
  (TauCeti.AbstractSimplicialComplex.orderComplexMap_comp
    (inclusionOrderHom hLN) (inclusionOrderHom hKL)).symm

/-- Functoriality of `barycentricSubdivisionMap` along composite inclusions `K ≤ L ≤ N`. -/
theorem barycentricSubdivisionMap_trans {K L N : CubicalComplex ι}
    (hKL : K ≤ L) (hLN : L ≤ N) :
    barycentricSubdivisionMap (hKL.trans hLN) =
      (barycentricSubdivisionMap hLN).comp (barycentricSubdivisionMap hKL) :=
  TauCeti.AbstractSimplicialComplex.orderComplexMap_comp
    (inclusionOrderHom hLN) (inclusionOrderHom hKL)

/-- The `k`-dimensional face count `f_k(K)`, defined via `Set.ncard` on `{c ∈ K | c.dim = k}`. -/
noncomputable def faceCount (K : CubicalComplex ι) (k : ℕ) : ℕ :=
  {c : Subcube ι | c ∈ K ∧ c.dim = k}.ncard

/-- Definitional expansion of `CubicalComplex.faceCount`. -/
lemma faceCount_def (K : CubicalComplex ι) (k : ℕ) :
    K.faceCount k = {c : Subcube ι | c ∈ K ∧ c.dim = k}.ncard := rfl

/-- Every face count of the empty complex `⊥` is `0`. -/
@[simp] theorem faceCount_bot (k : ℕ) : (⊥ : CubicalComplex ι).faceCount k = 0 := by
  simp [faceCount_def]

/-- For a finite cubical complex `K`, `K.faceCount k` equals the cardinality of the `k`-dimensional
filter of `hK.toFinset`. -/
theorem faceCount_eq_card_filter {K : CubicalComplex ι} (hK : K.cells.Finite) (k : ℕ) :
    K.faceCount k = (hK.toFinset.filter (fun c ↦ c.dim = k)).card := by
  classical
  have hset : {c : Subcube ι | c ∈ K ∧ c.dim = k} = ↑(hK.toFinset.filter (fun c ↦ c.dim = k)) := by
    ext c
    simp
  rw [faceCount_def, hset, Set.ncard_coe_finset]

/-- If every cell of `K` has dimension at most `d`, then `K.faceCount k = 0` for all `d < k`. -/
theorem faceCount_eq_zero_of_bound {K : CubicalComplex ι} {d k : ℕ}
    (hd : ∀ c ∈ K, c.dim ≤ d) (hk : d < k) : K.faceCount k = 0 := by
  have hempty : {c : Subcube ι | c ∈ K ∧ c.dim = k} = ∅ := by
    ext c
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hcK hdim
    have hle := hd c hcK
    omega
  rw [faceCount_def, hempty, Set.ncard_empty]

/-- An `m`-dimensional closed cube `cube c hc` has `c.dim.choose k * 2 ^ (c.dim - k)` faces of
dimension `k`. -/
theorem faceCount_cube (c : Subcube ι) (hc : c.IsFiniteDim) (k : ℕ) :
    (cube c hc).faceCount k = c.dim.choose k * 2 ^ (c.dim - k) := by
  simpa only [faceCount_def, mem_cube_iff] using hc.ncard_Iic_dim_eq k

/-- Below dimension `c.dim`, `cubeBoundary c hc` has the same `k`-face count as `cube c hc`. -/
theorem faceCount_cubeBoundary_lt {c : Subcube ι} (hc : c.IsFiniteDim) {k : ℕ} (hk : k < c.dim) :
    (cubeBoundary c hc).faceCount k = c.dim.choose k * 2 ^ (c.dim - k) := by
  have hset : {e : Subcube ι | e ∈ cubeBoundary c hc ∧ e.dim = k} =
      {e : Subcube ι | e ≤ c ∧ e.dim = k} := by
    ext e
    simp only [Set.mem_ofPred_eq, mem_cubeBoundary_iff]
    refine ⟨fun ⟨hlt, hdim⟩ ↦ ⟨hlt.le, hdim⟩, fun ⟨hle, hdim⟩ ↦ ⟨?_, hdim⟩⟩
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    subst heq
    omega
  rw [faceCount_def, hset, hc.ncard_Iic_dim_eq]

/-- `cubeBoundary c hc` has zero faces in top dimension `c.dim`. -/
theorem faceCount_cubeBoundary_self {c : Subcube ι} (hc : c.IsFiniteDim) :
    (cubeBoundary c hc).faceCount c.dim = 0 := by
  have hempty : {e : Subcube ι | e ∈ cubeBoundary c hc ∧ e.dim = c.dim} = ∅ := by
    ext e
    simp only [Set.mem_ofPred_eq, mem_cubeBoundary_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hlt
    exact (hc.dim_lt_of_lt hlt).ne
  rw [faceCount_def, hempty, Set.ncard_empty]

/-- Combinatorial Euler characteristic `χ(K) = ∑ᶠ c : K.Cell, (-1) ^ c.1.dim` of `K`. -/
noncomputable def eulerChar (K : CubicalComplex ι) : ℤ :=
  ∑ᶠ c : K.Cell, (-1 : ℤ) ^ c.val.dim

/-- Definitional expansion of `CubicalComplex.eulerChar`. -/
lemma eulerChar_def (K : CubicalComplex ι) :
    K.eulerChar = ∑ᶠ c : K.Cell, (-1 : ℤ) ^ c.val.dim := rfl

/-- The Euler characteristic of the empty complex `⊥` is `0`. -/
@[simp] theorem eulerChar_bot : (⊥ : CubicalComplex ι).eulerChar = 0 := by
  have : IsEmpty (⊥ : CubicalComplex ι).Cell := ⟨fun c ↦ c.property⟩
  exact finsum_of_isEmpty _

/-- For a finite cubical complex `K`, `K.eulerChar` equals the finite sum of `(-1) ^ c.dim` over
`hK.toFinset`. -/
theorem eulerChar_eq_sum_toFinset {K : CubicalComplex ι} (hK : K.cells.Finite) :
    K.eulerChar = ∑ c ∈ hK.toFinset, (-1 : ℤ) ^ c.dim := by
  classical
  let _ : Fintype K.Cell := hK.fintype
  rw [eulerChar_def, finsum_eq_sum_of_fintype]
  refine Finset.sum_bij (fun (c : K.Cell) _ ↦ c.val)
    (fun c _ ↦ hK.mem_toFinset.mpr c.property)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun c hc ↦ ⟨⟨c, hK.mem_toFinset.mp hc⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

/-- For a finite cubical complex `K` of dimension bounded by `d`, `K.eulerChar` equals the
alternating sum of `K.faceCount k` over `0 ≤ k ≤ d`. -/
theorem eulerChar_eq_sum_faceCount {K : CubicalComplex ι} (hK : K.cells.Finite) {d : ℕ}
    (hd : ∀ c ∈ K, c.dim ≤ d) :
    K.eulerChar = ∑ k ∈ Finset.range (d + 1), (-1 : ℤ) ^ k * (K.faceCount k : ℤ) := by
  classical
  rw [eulerChar_eq_sum_toFinset hK]
  have hmaps : ∀ c ∈ hK.toFinset, c.dim ∈ Finset.range (d + 1) := fun c hc ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (hd c (hK.mem_toFinset.mp hc)))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [faceCount_eq_card_filter hK k, Finset.sum_congr rfl (fun c hc ↦ by
    rw [(Finset.mem_filter.mp hc).2]), Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Every closed cube `cube c hc` has combinatorial Euler characteristic `1`. -/
theorem eulerChar_cube (c : Subcube ι) (hc : c.IsFiniteDim) :
    (cube c hc).eulerChar = 1 := by
  rw [eulerChar_eq_sum_faceCount (finite_cells_cube c hc)
    (fun e he ↦ hc.dim_mono (mem_cube_iff.mp he))]
  simp_rw [faceCount_cube]
  exact Subcube.sum_alternating_cube_face_count c.dim

/-- The boundary `cubeBoundary c hc` of a finite-dimensional subcube `c` has combinatorial Euler
characteristic `1 - (-1) ^ c.dim`. -/
theorem eulerChar_cubeBoundary (c : Subcube ι) (hc : c.IsFiniteDim) :
    (cubeBoundary c hc).eulerChar = 1 - (-1 : ℤ) ^ c.dim := by
  rw [eulerChar_eq_sum_faceCount (finite_cells_cubeBoundary c hc)
    (fun e he ↦ hc.dim_mono (mem_cubeBoundary_iff.mp he).le), Finset.sum_range_succ,
    faceCount_cubeBoundary_self hc, Nat.cast_zero, mul_zero, add_zero]
  have hcube := Subcube.sum_alternating_cube_face_count c.dim
  rw [Finset.sum_range_succ, Nat.choose_self, Nat.sub_self, pow_zero, mul_one, Nat.cast_one,
    mul_one] at hcube
  have hsum : ∑ x ∈ Finset.range c.dim, (-1 : ℤ) ^ x * ↑((cubeBoundary c hc).faceCount x) =
      ∑ x ∈ Finset.range c.dim, (-1 : ℤ) ^ x * ↑(c.dim.choose x * 2 ^ (c.dim - x)) :=
    Finset.sum_congr rfl fun k hk ↦ by
      rw [faceCount_cubeBoundary_lt hc (Finset.mem_range.mp hk)]
  omega

end GraphSubdivisionCounts

section Witnesses

/-- On `Fin 2`, the hollow square `cubeBoundary ⊤ _` has the full vertex set `Set.univ`. -/
theorem vertexSet_cubeBoundary_top_fin_two :
    (cubeBoundary (⊤ : Subcube (Fin 2)) (Subcube.isFiniteDim_of_finite ⊤)).vertexSet =
      Set.univ := by
  rw [vertexSet_cubeBoundary_of_pos _ (by simp [Subcube.dim_top]), Subcube.verts_top]

/-- On `Fin 2`, the hollow square `cubeBoundary ⊤ _` and the solid square `cube ⊤ _` share the exact
same `1`-skeleton graph. -/
theorem oneSkeleton_cubeBoundary_top_fin_two :
    (cubeBoundary (⊤ : Subcube (Fin 2)) (Subcube.isFiniteDim_of_finite ⊤)).oneSkeleton =
      (cube (⊤ : Subcube (Fin 2)) (Subcube.isFiniteDim_of_finite ⊤)).oneSkeleton := by
  have hdim : (⊤ : Subcube (Fin 2)).dim = 1 + 1 := by simp [Subcube.dim_top]
  rw [cubeBoundary_eq_skeleton_cube _ hdim, oneSkeleton_skeleton _ le_rfl]

/-- On `Fin 2`, the vertexSet of the solid square `cube ⊤ _` is `Set.univ`. -/
theorem vertexSet_cube_top_fin_two :
    (cube (⊤ : Subcube (Fin 2)) (Subcube.isFiniteDim_of_finite ⊤)).vertexSet = Set.univ := by
  rw [vertexSet_cube, Subcube.verts_top]

/-- On `Fin 2`, the solid square `cube ⊤ _` has Euler characteristic `1`. -/
theorem eulerChar_cube_top_fin_two :
    (cube (⊤ : Subcube (Fin 2)) (Subcube.isFiniteDim_of_finite ⊤)).eulerChar = 1 :=
  eulerChar_cube ⊤ (Subcube.isFiniteDim_of_finite ⊤)

/-- On `Fin 2`, the hollow square `cubeBoundary ⊤ _` has Euler characteristic `0`. -/
theorem eulerChar_cubeBoundary_top_fin_two :
    (cubeBoundary (⊤ : Subcube (Fin 2)) (Subcube.isFiniteDim_of_finite ⊤)).eulerChar = 0 := by
  rw [eulerChar_cubeBoundary, Subcube.dim_top, Fintype.card_fin]
  decide

/-- On `Fin 2`, the hollow square is strictly smaller than the cubical complex induced by its vertex
set. -/
theorem cubeBoundary_top_lt_ofVerts_vertexSet_fin_two :
    cubeBoundary (⊤ : Subcube (Fin 2)) (Subcube.isFiniteDim_of_finite ⊤) <
      ofVerts (cubeBoundary (⊤ : Subcube (Fin 2)) (Subcube.isFiniteDim_of_finite ⊤)).vertexSet := by
  rw [vertexSet_cubeBoundary_top_fin_two, ← Subcube.verts_top,
    ← cube_eq_ofVerts_verts ⊤ (Subcube.isFiniteDim_of_finite ⊤)]
  exact cubeBoundary_lt_cube ⊤ (Subcube.isFiniteDim_of_finite ⊤)

/-- On `Fin 2`, there exists a cubical complex that is not vertex-induced
(`K < ofVerts K.vertexSet`). -/
theorem exists_lt_ofVerts_vertexSet_fin_two :
    ∃ K : CubicalComplex (Fin 2), K < ofVerts K.vertexSet :=
  ⟨cubeBoundary ⊤ (Subcube.isFiniteDim_of_finite ⊤), cubeBoundary_top_lt_ofVerts_vertexSet_fin_two⟩

/-- On `Fin 2`, there exist two distinct cubical complexes having the same `1`-skeleton graph. -/
theorem exists_ne_same_oneSkeleton_fin_two :
    ∃ K L : CubicalComplex (Fin 2), K ≠ L ∧ K.oneSkeleton = L.oneSkeleton :=
  ⟨cubeBoundary ⊤ (Subcube.isFiniteDim_of_finite ⊤),
    cube ⊤ (Subcube.isFiniteDim_of_finite ⊤),
    (cubeBoundary_lt_cube ⊤ (Subcube.isFiniteDim_of_finite ⊤)).ne,
    oneSkeleton_cubeBoundary_top_fin_two⟩

/-- On `Fin 2`, there exists a nonempty cubical complex that is pure of dimension `2` (namely the
solid square `cube ⊤ _`). -/
theorem exists_isPure_fin_two :
    ∃ K : CubicalComplex (Fin 2), K ≠ ⊥ ∧ K.IsPure 2 := by
  refine ⟨cube (⊤ : Subcube (Fin 2)) (Subcube.isFiniteDim_of_finite ⊤), ?_, ?_⟩
  · intro hbot
    have hm := self_mem_cube (⊤ : Subcube (Fin 2)) (Subcube.isFiniteDim_of_finite ⊤)
    rw [hbot] at hm
    exact notMem_bot hm
  · simpa [Subcube.dim_top] using
      isPure_cube (⊤ : Subcube (Fin 2)) (Subcube.isFiniteDim_of_finite ⊤)

/-- On `Fin 2`, there exists a nonempty cubical complex that is not pure of any dimension `d`
(namely the disjoint union of a `1`-dimensional edge and an isolated opposite corner). -/
theorem exists_not_isPure_fin_two :
    ∃ K : CubicalComplex (Fin 2), K ≠ ⊥ ∧ ∀ d, ¬ K.IsPure d := by
  let v₁ : Fin 2 → Bool := fun _ ↦ true
  let e : Subcube (Fin 2) := Subcube.facet ⊤ 1 false
  refine ⟨cube e (Subcube.isFiniteDim_of_finite e) ⊔ point v₁, ?_, fun d hK ↦ ?_⟩
  · intro hbot
    have hm : Subcube.vertex v₁ ∈ cube e (Subcube.isFiniteDim_of_finite e) ⊔ point v₁ :=
      mem_sup_iff.mpr (Or.inr (mem_point_iff.mpr rfl))
    rw [hbot] at hm
    exact notMem_bot hm
  · have he_dim : e.dim = 1 := by
      have hf : e.dim + 1 = (⊤ : Subcube (Fin 2)).dim :=
        (Subcube.isFiniteDim_of_finite (⊤ : Subcube (Fin 2))).dim_facet_of_mem_freeSet
          (i := (1 : Fin 2)) (by simp) false
      rw [Subcube.dim_top, Fintype.card_fin] at hf
      omega
    have hv_mem : Subcube.vertex v₁ ∈ cube e (Subcube.isFiniteDim_of_finite e) ⊔ point v₁ :=
      mem_sup_iff.mpr (Or.inr (mem_point_iff.mpr rfl))
    have he_mem : e ∈ cube e (Subcube.isFiniteDim_of_finite e) ⊔ point v₁ :=
      mem_sup_iff.mpr (Or.inl (self_mem_cube e _))
    obtain ⟨f, hf_mem, hvf, hf_dim⟩ := hK hv_mem
    rcases mem_sup_iff.mp hf_mem with hfe | hfp
    · have hvle : Subcube.vertex v₁ ≤ e := hvf.trans (mem_cube_iff.mp hfe)
      have hv1 := hvle 1 false (Subcube.facet_apply_self ⊤ 1 false)
      simp [v₁] at hv1
    · rw [mem_point_iff.mp hfp, Subcube.dim_vertex] at hf_dim
      have hed := hK.dim_le he_mem
      omega

end Witnesses

end CubicalComplex
