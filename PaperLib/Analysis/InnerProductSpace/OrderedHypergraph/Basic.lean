/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.NonnegativeTensor.WeakPerron

/-!
# Ordered Hypergraphs, Adjacency Tensors, Strong Connectivity, and H-Eigenvector Centrality

Foundational theory of ordered hypergraphs, `m`-uniformity, real `0`-`1` adjacency hypermatrices,
strong connectivity via the Benson digraph and projected matrix, and H-eigenvector centrality (HEC)
with respect to arbitrary mode-permutation transpositions, built on
`PaperLib.LinearAlgebra.NonnegativeTensor.WeakPerron`.

## Main declarations

- `OrderedHypergraph`, `OrderedHypergraph.IsUniform`, `OrderedHypergraph.isUniform_def`,
  `OrderedHypergraph.isUniform_iff`:
  ordered hypergraphs on an arbitrary vertex type `V` and `m`-uniformity.
- `OrderedUniformHypergraph`, `OrderedUniformHypergraph.toOrderedHypergraph`,
  `OrderedUniformHypergraph.toOrderedHypergraph_isUniform`,
  `OrderedUniformHypergraph.equivUniform`:
  ordered `m`-uniform hypergraphs and the canonical equivalence with `m`-uniform ordered
  hypergraphs.
- `OrderedUniformHypergraph.adjTensor`, `OrderedUniformHypergraph.adjTensor_isNonneg`,
  `OrderedUniformHypergraph.adjTensor_pos_iff`, `OrderedUniformHypergraph.adjTensor_eq_one_iff`,
  `OrderedUniformHypergraph.adjTensor_eq_zero_iff`, `OrderedUniformHypergraph.adjTensor_injective`:
  the `0`-`1` adjacency hypermatrix of an ordered `m`-uniform hypergraph and its entrywise API.
- `OrderedUniformHypergraph.IsStronglyConnected`,
  `OrderedUniformHypergraph.isStronglyConnected_iff_bensonMatrix`,
  `OrderedUniformHypergraph.IsStronglyConnected.isWeaklyIrreducible`:
  strong connectivity via the Benson digraph / projected matrix and its implication for weak
  irreducibility.
- `Hypermatrix.IsHEigenvectorCentrality`,
  `OrderedUniformHypergraph.IsHEigenvectorCentrality`,
  `Hypermatrix.isHEigenvectorCentrality_smul`,
  `Hypermatrix.existsUnique_isHEigenvectorCentrality_unitSphereNonneg`,
  `Hypermatrix.exists_pos_smul_eq_of_isHEigenvectorCentrality`,
  `Hypermatrix.spectralRadius_transposeTensor_pos_of_isStronglyConnected`,
  `OrderedUniformHypergraph.existsUnique_isHEigenvectorCentrality`,
  `Hypermatrix.unitHec`, `Hypermatrix.unitHec_mem_unitSphereNonneg`,
  `Hypermatrix.unitHec_isHEigenvectorCentrality`, `Hypermatrix.eq_unitHec`:
  H-eigenvector centrality with respect to an arbitrary mode transposition `σ`, positive
  rescalability, weak Perron–Frobenius existence and uniqueness, positive spectral radius, and the
  canonical unit-sphere HEC vector `Hypermatrix.unitHec`.
- `OrderedUniformHypergraph.finThreeCycle`,
  `OrderedUniformHypergraph.finThreeCycle_isStronglyConnected`,
  `OrderedUniformHypergraph.finThreeCycle_spectralRadius_revPerm`,
  `OrderedUniformHypergraph.finThreeCycle_unitHec_revPerm`,
  `OrderedUniformHypergraph.finThreeCycle_properties`:
  the directed 3-uniform cycle on `Fin 3`, illustrating strong connectivity, transpose strong
  connectivity, H-eigenvector centrality, spectral radius `1`, and its unique unit-sphere HEC
  vector.

## References

* Gonzalo Contreras-Aso, Regino Criado, Miguel Romance, *Beyond directed hypergraphs:
  heterogeneous hypergraphs and spectral centralities*, arXiv:2403.11825 (2024) (source licensed
  under CC BY 4.0).
-/

public section

/-! ### Section 1: Ordered hypergraphs and `m`-uniformity -/

section OrderedHypergraphs

/-- An ordered hypergraph on vertex set `V`, specified by a set of ordered hyperedges represented
as lists of vertices. -/
@[ext]
structure OrderedHypergraph (V : Type*) where
  /-- The set of ordered hyperedges of the hypergraph. -/
  edges : Set (List V)

namespace OrderedHypergraph

variable {V : Type*}

/-- An ordered hypergraph `H` is `m`-uniform if every hyperedge of `H` has length `m`. -/
def IsUniform (H : OrderedHypergraph V) (m : ℕ) : Prop :=
  ∀ e ∈ H.edges, e.length = m

theorem isUniform_def (H : OrderedHypergraph V) (m : ℕ) :
    H.IsUniform m = ∀ e ∈ H.edges, e.length = m := by rfl

theorem isUniform_iff (H : OrderedHypergraph V) (m : ℕ) :
    H.IsUniform m ↔ ∀ e ∈ H.edges, e.length = m := by rfl

end OrderedHypergraph

/-- An ordered `m`-uniform hypergraph on vertex set `V`, specified by a set of ordered `m`-tuples
`Fin m → V`. -/
@[ext]
structure OrderedUniformHypergraph (m : ℕ) (V : Type*) where
  /-- The set of ordered `m`-tuple hyperedges of the hypergraph. -/
  edges : Set (Fin m → V)

namespace OrderedUniformHypergraph

variable {m : ℕ} {V : Type*}

/-- View an ordered `m`-uniform hypergraph as an `OrderedHypergraph` by converting each `m`-tuple
`t : Fin m → V` to its length-`m` list `List.ofFn t`. -/
def toOrderedHypergraph (H : OrderedUniformHypergraph m V) : OrderedHypergraph V where
  edges := List.ofFn '' H.edges

theorem toOrderedHypergraph_def (H : OrderedUniformHypergraph m V) :
    H.toOrderedHypergraph = ⟨List.ofFn '' H.edges⟩ := by rfl

@[simp, grind =] theorem toOrderedHypergraph_edges (H : OrderedUniformHypergraph m V) :
    H.toOrderedHypergraph.edges = List.ofFn '' H.edges := by rfl

theorem mem_toOrderedHypergraph_edges (H : OrderedUniformHypergraph m V)
    (e : List V) : e ∈ H.toOrderedHypergraph.edges ↔ ∃ t ∈ H.edges, List.ofFn t = e := by rfl

/-- Every ordered `m`-uniform hypergraph embeds as an `m`-uniform ordered hypergraph. -/
theorem toOrderedHypergraph_isUniform (H : OrderedUniformHypergraph m V) :
    H.toOrderedHypergraph.IsUniform m := by
  rintro e ⟨t, -, rfl⟩
  exact List.length_ofFn

/-- Canonical equivalence identifying ordered `m`-uniform hypergraphs on `V` with `m`-uniform
ordered hypergraphs on `V`. -/
def equivUniform : OrderedUniformHypergraph m V ≃ { H : OrderedHypergraph V // H.IsUniform m } where
  toFun H := ⟨H.toOrderedHypergraph, H.toOrderedHypergraph_isUniform⟩
  invFun H := ⟨{ t : Fin m → V | List.ofFn t ∈ H.val.edges }⟩
  left_inv H := by
    ext t
    simp [List.ofFn_inj]
  right_inv H := by
    apply Subtype.ext
    ext e
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ht
    · intro he
      have hlen : e.length = m := H.property e he
      have hof : List.ofFn (fun i : Fin m ↦ e[i.val]'(by omega)) = e :=
        List.ext_getElem (by simp [hlen]) fun i hi _ ↦ by simp
      refine ⟨fun i ↦ e[i.val]'(by omega), ?_, hof⟩
      change List.ofFn (fun i : Fin m ↦ e[i.val]'(by omega)) ∈ H.val.edges
      rwa [hof]

theorem equivUniform_def :
    (equivUniform (m := m) (V := V) :
        OrderedUniformHypergraph m V → { H : OrderedHypergraph V // H.IsUniform m }) =
      fun H ↦ ⟨H.toOrderedHypergraph, H.toOrderedHypergraph_isUniform⟩ := by rfl

@[simp, grind =] theorem equivUniform_apply (H : OrderedUniformHypergraph m V) :
    (equivUniform H).val = H.toOrderedHypergraph := by rfl

@[simp, grind =] theorem equivUniform_symm_apply
    (H : { H : OrderedHypergraph V // H.IsUniform m }) :
    (equivUniform.symm H).edges = { t : Fin m → V | List.ofFn t ∈ H.val.edges } := by rfl

end OrderedUniformHypergraph

end OrderedHypergraphs

/-! ### Section 2: Adjacency tensor of an ordered uniform hypergraph -/

section AdjacencyTensor

namespace OrderedUniformHypergraph

variable {m : ℕ} {V : Type*}

/-- The real adjacency hypermatrix (tensor) of an ordered `m`-uniform hypergraph `H`, taking value
`1` on hyperedges `t ∈ H.edges` and `0` otherwise. -/
noncomputable def adjTensor (H : OrderedUniformHypergraph m V) : Hypermatrix m V ℝ :=
  fun t ↦ by classical exact if t ∈ H.edges then (1 : ℝ) else 0

theorem adjTensor_def (H : OrderedUniformHypergraph m V) :
    H.adjTensor = fun t ↦ by classical exact if t ∈ H.edges then (1 : ℝ) else 0 := by rfl

@[simp, grind =] theorem adjTensor_apply_of_mem {H : OrderedUniformHypergraph m V} {t : Fin m → V}
    (ht : t ∈ H.edges) : H.adjTensor t = 1 := by
  classical simp [adjTensor_def, ht]

@[simp, grind =] theorem adjTensor_apply_of_notMem {H : OrderedUniformHypergraph m V}
    {t : Fin m → V} (ht : t ∉ H.edges) : H.adjTensor t = 0 := by
  classical simp [adjTensor_def, ht]

/-- The adjacency tensor of any ordered `m`-uniform hypergraph is entrywise nonnegative. -/
theorem adjTensor_isNonneg (H : OrderedUniformHypergraph m V) : H.adjTensor.IsNonneg := by
  intro t
  by_cases ht : t ∈ H.edges
  · simp [ht]
  · simp [ht]

@[simp, grind =] theorem adjTensor_pos_iff (H : OrderedUniformHypergraph m V) (t : Fin m → V) :
    0 < H.adjTensor t ↔ t ∈ H.edges := by
  by_cases ht : t ∈ H.edges
  · simp [ht]
  · simp [ht]

@[simp, grind =] theorem adjTensor_eq_one_iff (H : OrderedUniformHypergraph m V) (t : Fin m → V) :
    H.adjTensor t = 1 ↔ t ∈ H.edges := by
  by_cases ht : t ∈ H.edges
  · simp [ht]
  · simp [ht]

@[simp, grind =] theorem adjTensor_eq_zero_iff (H : OrderedUniformHypergraph m V) (t : Fin m → V) :
    H.adjTensor t = 0 ↔ t ∉ H.edges := by
  by_cases ht : t ∈ H.edges
  · simp [ht]
  · simp [ht]

/-- An ordered `m`-uniform hypergraph is uniquely determined by its adjacency tensor. -/
theorem adjTensor_injective {H₁ H₂ : OrderedUniformHypergraph m V} :
    H₁.adjTensor = H₂.adjTensor ↔ H₁ = H₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  ext t
  rw [← adjTensor_eq_one_iff H₁ t, ← adjTensor_eq_one_iff H₂ t, h]

end OrderedUniformHypergraph

end AdjacencyTensor

/-! ### Section 3: Strong connectivity -/

section StrongConnectivity

namespace OrderedUniformHypergraph

variable {m : ℕ} {V : Type*}

/-- An ordered `m`-uniform hypergraph `H` is strongly connected if the Benson digraph of its
adjacency tensor is strongly connected. -/
def IsStronglyConnected (H : OrderedUniformHypergraph m V) : Prop :=
  H.adjTensor.bensonDigraph.IsStronglyConnected

theorem isStronglyConnected_def (H : OrderedUniformHypergraph m V) :
    H.IsStronglyConnected = H.adjTensor.bensonDigraph.IsStronglyConnected := by rfl

theorem isStronglyConnected_iff (H : OrderedUniformHypergraph m V) :
    H.IsStronglyConnected ↔ H.adjTensor.bensonDigraph.IsStronglyConnected := by rfl

/-- For a finite vertex set and uniformity `2 ≤ m`, strong connectivity of `H` coincides with
strong connectivity of the digraph induced by the positive entries of Benson's projected matrix
`M_{ij} = ∑_{j_3, …, j_m} T_{i, j, j_3, …, j_m}`. -/
theorem isStronglyConnected_iff_bensonMatrix [Fintype V] (hm : 2 ≤ m)
    (H : OrderedUniformHypergraph m V) :
    H.IsStronglyConnected ↔
      (Digraph.ofArcSet
        { p : V × V | 0 < H.adjTensor.bensonMatrix p.1 p.2 }).IsStronglyConnected := by
  have hEq : H.adjTensor.bensonDigraph =
      Digraph.ofArcSet { p : V × V | 0 < H.adjTensor.bensonMatrix p.1 p.2 } := by
    ext u v
    exact Hypermatrix.bensonDigraph_adj_iff_bensonMatrix_pos hm H.adjTensor_isNonneg u v
  rw [isStronglyConnected_iff, hEq]

/-- Strong connectivity of an ordered `m`-uniform hypergraph (`2 ≤ m`) implies weak irreducibility
of its adjacency tensor. -/
theorem IsStronglyConnected.isWeaklyIrreducible {H : OrderedUniformHypergraph m V} (hm : 2 ≤ m)
    (hConn : H.IsStronglyConnected) : H.adjTensor.IsWeaklyIrreducible := by
  exact Hypermatrix.isWeaklyIrreducible_of_isStronglyConnected_bensonDigraph hm hConn

end OrderedUniformHypergraph

end StrongConnectivity

/-! ### Section 4: H-eigenvector centrality (HEC) -/

section HEigenvectorCentrality

namespace Hypermatrix

/-- A vector `c : V → ℝ` is an H-eigenvector centrality (HEC) vector of a hypermatrix `T` with
respect to mode-permutation transposition `σ` if `c` is entrywise strictly positive and is an
H-eigenvector of `T.transposeTensor σ` for eigenvalue `(T.transposeTensor σ).spectralRadius`. -/
def IsHEigenvectorCentrality {m : ℕ} {V : Type*} [Fintype V] (T : Hypermatrix m V ℝ)
    (σ : Equiv.Perm (Fin m)) (c : V → ℝ) : Prop :=
  c ∈ Hypermatrix.posOrthant V ∧
    (T.transposeTensor σ).IsEigenvector (T.transposeTensor σ).spectralRadius c

theorem isHEigenvectorCentrality_def {m : ℕ} {V : Type*} [Fintype V] (T : Hypermatrix m V ℝ)
    (σ : Equiv.Perm (Fin m)) (c : V → ℝ) :
    IsHEigenvectorCentrality T σ c =
      (c ∈ Hypermatrix.posOrthant V ∧
        (T.transposeTensor σ).IsEigenvector (T.transposeTensor σ).spectralRadius c) := by rfl

theorem isHEigenvectorCentrality_iff {m : ℕ} {V : Type*} [Fintype V]
    (T : Hypermatrix m V ℝ) (σ : Equiv.Perm (Fin m)) (c : V → ℝ) :
    IsHEigenvectorCentrality T σ c ↔
      c ∈ Hypermatrix.posOrthant V ∧
        (T.transposeTensor σ).IsEigenvector (T.transposeTensor σ).spectralRadius c := by rfl

/-- Positive rescalability of H-eigenvector centrality: for `1 ≤ m` and `0 < α`, `α • c` is an HEC
vector of `(T, σ)` if and only if `c` is. -/
theorem isHEigenvectorCentrality_smul {m : ℕ} {V : Type*} [Fintype V] (hm : 1 ≤ m)
    {T : Hypermatrix m V ℝ} {σ : Equiv.Perm (Fin m)} {α : ℝ} (hα : 0 < α) {c : V → ℝ} :
    IsHEigenvectorCentrality T σ (α • c) ↔ IsHEigenvectorCentrality T σ c := by
  constructor
  · rintro ⟨hpos, heig⟩
    refine ⟨fun i ↦ pos_of_mul_pos_right (hpos i) hα.le, ?_⟩
    have hinv : α⁻¹ • (α • c) = c := inv_smul_smul₀ hα.ne' c
    exact hinv ▸ heig.smul hm (inv_ne_zero hα.ne')
  · rintro ⟨hpos, heig⟩
    exact ⟨fun i ↦ mul_pos hα (hpos i), heig.smul hm hα.ne'⟩

/-- **Existence and uniqueness of unit-sphere HEC**: for any nonnegative order-`m` (`2 ≤ m`)
hypermatrix `T` on a nonempty finite vertex set `V` whose transposition `T.transposeTensor σ` has
strongly connected Benson digraph, there exists a unique HEC vector lying on the nonnegative `ℓ_m`
unit sphere `Hypermatrix.unitSphereNonneg m V`. -/
theorem existsUnique_isHEigenvectorCentrality_unitSphereNonneg {m : ℕ} {V : Type*} [Fintype V]
    [Nonempty V] (hm : 2 ≤ m) {T : Hypermatrix m V ℝ} (hNonneg : T.IsNonneg)
    {σ : Equiv.Perm (Fin m)} (hConn : (T.transposeTensor σ).bensonDigraph.IsStronglyConnected) :
    ∃! c : V → ℝ, c ∈ Hypermatrix.unitSphereNonneg m V ∧ IsHEigenvectorCentrality T σ c := by
  have hNonneg' : (T.transposeTensor σ).IsNonneg := hNonneg.transposeTensor σ
  have hIrr : (T.transposeTensor σ).IsWeaklyIrreducible :=
    Hypermatrix.isWeaklyIrreducible_of_isStronglyConnected_bensonDigraph hm hConn
  obtain ⟨c, hc_sph, hc_pos, hc_eig⟩ :=
    Hypermatrix.exists_isEigenvector_spectralRadius_posOrthant_of_isWeaklyIrreducible hm hNonneg'
      hIrr
  refine ⟨c, ⟨hc_sph, hc_pos, hc_eig⟩, ?_⟩
  rintro d ⟨hd_sph, hd_pos, hd_eig⟩
  exact Hypermatrix.eq_of_isEigenvector_of_mem_unitSphereNonneg_of_mem_posOrthant hm hNonneg' hIrr
    hd_sph hc_sph hd_pos hc_pos hd_eig hc_eig

/-- **Projective uniqueness of HEC**: any two HEC vectors of a nonnegative order-`m` (`2 ≤ m`)
hypermatrix `T` whose transposition `T.transposeTensor σ` has strongly connected Benson digraph are
positive scalar multiples of one another. -/
theorem exists_pos_smul_eq_of_isHEigenvectorCentrality {m : ℕ} {V : Type*} [Fintype V] (hm : 2 ≤ m)
    {T : Hypermatrix m V ℝ} (hNonneg : T.IsNonneg) {σ : Equiv.Perm (Fin m)}
    (hConn : (T.transposeTensor σ).bensonDigraph.IsStronglyConnected) {c₁ c₂ : V → ℝ}
    (hc₁ : IsHEigenvectorCentrality T σ c₁) (hc₂ : IsHEigenvectorCentrality T σ c₂) :
    ∃ α : ℝ, 0 < α ∧ c₂ = α • c₁ := by
  exact Hypermatrix.exists_pos_smul_eq_of_isEigenvector_of_mem_posOrthant hm
    (hNonneg.transposeTensor σ)
    (Hypermatrix.isWeaklyIrreducible_of_isStronglyConnected_bensonDigraph hm hConn) hc₂.1 hc₁.1
    hc₂.2 hc₁.2

/-- On a nontrivial finite vertex set, if `T` is nonnegative (`2 ≤ m`) and `T.transposeTensor σ`
has strongly connected Benson digraph, then `(T.transposeTensor σ).spectralRadius > 0`. -/
theorem spectralRadius_transposeTensor_pos_of_isStronglyConnected {m : ℕ} {V : Type*} [Fintype V]
    [Nontrivial V] (hm : 2 ≤ m) {T : Hypermatrix m V ℝ} (hNonneg : T.IsNonneg)
    {σ : Equiv.Perm (Fin m)} (hConn : (T.transposeTensor σ).bensonDigraph.IsStronglyConnected) :
    0 < (T.transposeTensor σ).spectralRadius := by
  exact Hypermatrix.spectralRadius_pos_of_isWeaklyIrreducible_of_isNonneg hm
    (hNonneg.transposeTensor σ)
    (Hypermatrix.isWeaklyIrreducible_of_isStronglyConnected_bensonDigraph hm hConn)

/-- The unique unit-sphere H-eigenvector centrality vector of a nonnegative order-`m` (`2 ≤ m`)
hypermatrix `T` on a nonempty finite vertex set `V` whose transposition `T.transposeTensor σ` has
strongly connected Benson digraph. -/
noncomputable def unitHec {m : ℕ} {V : Type*} [Fintype V] [Nonempty V] (hm : 2 ≤ m)
    {T : Hypermatrix m V ℝ} (hNonneg : T.IsNonneg) {σ : Equiv.Perm (Fin m)}
    (hConn : (T.transposeTensor σ).bensonDigraph.IsStronglyConnected) : V → ℝ :=
  (existsUnique_isHEigenvectorCentrality_unitSphereNonneg hm hNonneg hConn).choose

theorem unitHec_mem_unitSphereNonneg {m : ℕ} {V : Type*} [Fintype V] [Nonempty V] (hm : 2 ≤ m)
    {T : Hypermatrix m V ℝ} (hNonneg : T.IsNonneg) {σ : Equiv.Perm (Fin m)}
    (hConn : (T.transposeTensor σ).bensonDigraph.IsStronglyConnected) :
    unitHec hm hNonneg hConn ∈ Hypermatrix.unitSphereNonneg m V := by
  exact (existsUnique_isHEigenvectorCentrality_unitSphereNonneg hm hNonneg hConn).choose_spec.1.1

theorem unitHec_isHEigenvectorCentrality {m : ℕ} {V : Type*} [Fintype V] [Nonempty V] (hm : 2 ≤ m)
    {T : Hypermatrix m V ℝ} (hNonneg : T.IsNonneg) {σ : Equiv.Perm (Fin m)}
    (hConn : (T.transposeTensor σ).bensonDigraph.IsStronglyConnected) :
    IsHEigenvectorCentrality T σ (unitHec hm hNonneg hConn) := by
  exact (existsUnique_isHEigenvectorCentrality_unitSphereNonneg hm hNonneg hConn).choose_spec.1.2

theorem eq_unitHec {m : ℕ} {V : Type*} [Fintype V] [Nonempty V] (hm : 2 ≤ m)
    {T : Hypermatrix m V ℝ} (hNonneg : T.IsNonneg) {σ : Equiv.Perm (Fin m)}
    (hConn : (T.transposeTensor σ).bensonDigraph.IsStronglyConnected) {c : V → ℝ}
    (hc_sph : c ∈ Hypermatrix.unitSphereNonneg m V) (hc_hec : IsHEigenvectorCentrality T σ c) :
    c = unitHec hm hNonneg hConn := by
  exact (existsUnique_isHEigenvectorCentrality_unitSphereNonneg hm hNonneg hConn).choose_spec.2 c
    ⟨hc_sph, hc_hec⟩

end Hypermatrix

namespace OrderedUniformHypergraph

/-- An H-eigenvector centrality (HEC) vector of an ordered `m`-uniform hypergraph `H` with respect
to transposition permutation `σ` is an HEC vector of its adjacency tensor `H.adjTensor`. -/
def IsHEigenvectorCentrality {m : ℕ} {V : Type*} [Fintype V]
    (H : OrderedUniformHypergraph m V) (σ : Equiv.Perm (Fin m)) (c : V → ℝ) : Prop :=
  Hypermatrix.IsHEigenvectorCentrality H.adjTensor σ c

theorem isHEigenvectorCentrality_def {m : ℕ} {V : Type*} [Fintype V]
    (H : OrderedUniformHypergraph m V) (σ : Equiv.Perm (Fin m)) (c : V → ℝ) :
    H.IsHEigenvectorCentrality σ c =
      Hypermatrix.IsHEigenvectorCentrality H.adjTensor σ c := by rfl

theorem isHEigenvectorCentrality_iff {m : ℕ} {V : Type*} [Fintype V]
    (H : OrderedUniformHypergraph m V) (σ : Equiv.Perm (Fin m)) (c : V → ℝ) :
    H.IsHEigenvectorCentrality σ c ↔
      Hypermatrix.IsHEigenvectorCentrality H.adjTensor σ c := by rfl

/-- Specialization of unit-sphere HEC existence and uniqueness to ordered `m`-uniform hypergraphs.
-/
theorem existsUnique_isHEigenvectorCentrality {m : ℕ} {V : Type*}
    [Fintype V] [Nonempty V] (hm : 2 ≤ m) (H : OrderedUniformHypergraph m V)
    {σ : Equiv.Perm (Fin m)}
    (hConn : (H.adjTensor.transposeTensor σ).bensonDigraph.IsStronglyConnected) :
    ∃! c : V → ℝ, c ∈ Hypermatrix.unitSphereNonneg m V ∧ H.IsHEigenvectorCentrality σ c := by
  exact Hypermatrix.existsUnique_isHEigenvectorCentrality_unitSphereNonneg hm H.adjTensor_isNonneg
    hConn

end OrderedUniformHypergraph

end HEigenvectorCentrality

/-! ### Section 5: Example — the directed 3-uniform cycle on `Fin 3` -/

section Examples

namespace OrderedUniformHypergraph

/-- The directed 3-uniform cyclic hypergraph on `Fin 3` with hyperedges
`![0, 1, 2]`, `![1, 2, 0]`, and `![2, 0, 1]`. -/
def finThreeCycle : OrderedUniformHypergraph 3 (Fin 3) where
  edges := { ![0, 1, 2], ![1, 2, 0], ![2, 0, 1] }

theorem finThreeCycle_def :
    finThreeCycle = ⟨{ ![0, 1, 2], ![1, 2, 0], ![2, 0, 1] }⟩ := by rfl

@[simp, grind =] theorem mem_finThreeCycle_edges (t : Fin 3 → Fin 3) :
    t ∈ finThreeCycle.edges ↔ t = ![0, 1, 2] ∨ t = ![1, 2, 0] ∨ t = ![2, 0, 1] := by rfl

private lemma finThreeCycle_contract_revPerm_ones (i : Fin 3) :
    Hypermatrix.contract (finThreeCycle.adjTensor.transposeTensor Fin.revPerm)
      (![1, 1, 1] : Fin 3 → ℝ) i = 1 := by
  let e : (Fin 2 → Fin 3) ≃ (Fin 3 × Fin 3) :=
    { toFun := fun t ↦ (t 0, t 1)
      invFun := fun p ↦ ![p.1, p.2]
      left_inv := fun t ↦ funext fun k ↦ by fin_cases k <;> rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [Hypermatrix.contract_apply_succ, ← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  have h1 : ∀ a b : Fin 3,
      (∏ j : Fin 2, (![1, 1, 1] : Fin 3 → ℝ) (e.symm (a, b) j)) = 1 := fun a b ↦ by
    rw [Fin.prod_univ_two]
    fin_cases a <;> fin_cases b <;> norm_num [e]
  simp_rw [h1, mul_one, Hypermatrix.transposeTensor_apply]
  have hterm : ∀ u v w : Fin 3,
      finThreeCycle.adjTensor (Fin.cons u (e.symm (v, w)) ∘ Fin.revPerm) =
        if (w = 0 ∧ v = 1 ∧ u = 2) ∨ (w = 1 ∧ v = 2 ∧ u = 0) ∨ (w = 2 ∧ v = 0 ∧ u = 1)
        then 1 else 0 := fun u v w ↦ by
    have hcomp : Fin.cons u (e.symm (v, w)) ∘ Fin.revPerm = ![w, v, u] := by
      funext k; fin_cases k <;> rfl
    rw [hcomp]
    split_ifs with h
    · rw [adjTensor_apply_of_mem]
      rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp
    · rw [adjTensor_apply_of_notMem]
      intro hm
      apply h
      rcases hm with hm | hm | hm
      · left
        exact ⟨congrFun hm 0, congrFun hm 1, congrFun hm 2⟩
      · right; left
        exact ⟨congrFun hm 0, congrFun hm 1, congrFun hm 2⟩
      · right; right
        exact ⟨congrFun hm 0, congrFun hm 1, congrFun hm 2⟩
  simp_rw [hterm]
  simp only [Fin.sum_univ_three]
  fin_cases i <;> norm_num

private lemma finThreeCycle_isEigenvector_revPerm_ones :
    (finThreeCycle.adjTensor.transposeTensor Fin.revPerm).IsEigenvector 1
      (![1, 1, 1] : Fin 3 → ℝ) := by
  refine ⟨fun h0 ↦ by simpa using congrFun h0 0, funext fun i ↦ ?_⟩
  rw [finThreeCycle_contract_revPerm_ones i]
  fin_cases i <;> simp [Hypermatrix.powVec_apply]

/-- `finThreeCycle` is strongly connected. -/
theorem finThreeCycle_isStronglyConnected : finThreeCycle.IsStronglyConnected := by
  have h01 : finThreeCycle.adjTensor.bensonDigraph.Adj 0 1 :=
    ⟨![0, 1, 2], (adjTensor_pos_iff _ _).mpr (by simp), by omega, rfl, rfl⟩
  have h12 : finThreeCycle.adjTensor.bensonDigraph.Adj 1 2 :=
    ⟨![1, 2, 0], (adjTensor_pos_iff _ _).mpr (by simp), by omega, rfl, rfl⟩
  have h20 : finThreeCycle.adjTensor.bensonDigraph.Adj 2 0 :=
    ⟨![2, 0, 1], (adjTensor_pos_iff _ _).mpr (by simp), by omega, rfl, rfl⟩
  intro u v
  fin_cases u <;> fin_cases v
  · exact .refl
  · exact .single h01
  · exact .tail (.single h01) h12
  · exact .tail (.single h12) h20
  · exact .refl
  · exact .single h12
  · exact .single h20
  · exact .tail (.single h20) h01
  · exact .refl

/-- The mode-reversed adjacency tensor of `finThreeCycle` has a strongly connected Benson
digraph. -/
theorem finThreeCycle_transposeTensor_revPerm_isStronglyConnected :
    Digraph.IsStronglyConnected
      (finThreeCycle.adjTensor.transposeTensor Fin.revPerm).bensonDigraph := by
  have h21 :
      (finThreeCycle.adjTensor.transposeTensor Fin.revPerm).bensonDigraph.Adj 2 1 := by
    refine ⟨![2, 1, 0], ?_, by omega, rfl, rfl⟩
    rw [Hypermatrix.transposeTensor_apply]
    have hcomp : (![2, 1, 0] : Fin 3 → Fin 3) ∘ Fin.revPerm = ![0, 1, 2] := by
      funext k; fin_cases k <;> rfl
    rw [hcomp, adjTensor_pos_iff]
    simp
  have h10 :
      (finThreeCycle.adjTensor.transposeTensor Fin.revPerm).bensonDigraph.Adj 1 0 := by
    refine ⟨![1, 0, 2], ?_, by omega, rfl, rfl⟩
    rw [Hypermatrix.transposeTensor_apply]
    have hcomp : (![1, 0, 2] : Fin 3 → Fin 3) ∘ Fin.revPerm = ![2, 0, 1] := by
      funext k; fin_cases k <;> rfl
    rw [hcomp, adjTensor_pos_iff]
    simp
  have h02 :
      (finThreeCycle.adjTensor.transposeTensor Fin.revPerm).bensonDigraph.Adj 0 2 := by
    refine ⟨![0, 2, 1], ?_, by omega, rfl, rfl⟩
    rw [Hypermatrix.transposeTensor_apply]
    have hcomp : (![0, 2, 1] : Fin 3 → Fin 3) ∘ Fin.revPerm = ![1, 2, 0] := by
      funext k; fin_cases k <;> rfl
    rw [hcomp, adjTensor_pos_iff]
    simp
  intro u v
  fin_cases u <;> fin_cases v
  · exact .refl
  · exact .tail (.single h02) h21
  · exact .single h02
  · exact .single h10
  · exact .refl
  · exact .tail (.single h10) h02
  · exact .tail (.single h21) h10
  · exact .single h21
  · exact .refl

/-- The mode-reversed adjacency tensor of `finThreeCycle` has spectral radius `1`. -/
theorem finThreeCycle_spectralRadius_revPerm :
    (finThreeCycle.adjTensor.transposeTensor Fin.revPerm).spectralRadius = 1 := by
  have hpos1 : (![1, 1, 1] : Fin 3 → ℝ) ∈ Hypermatrix.posOrthant (Fin 3) := fun i ↦ by
    fin_cases i <;> norm_num
  exact (Hypermatrix.eq_spectralRadius_of_isEigenvector_of_mem_posOrthant_of_isNonneg (by omega)
    (finThreeCycle.adjTensor_isNonneg.transposeTensor Fin.revPerm) hpos1
    finThreeCycle_isEigenvector_revPerm_ones).symm

/-- The all-ones vector is an HEC vector of `finThreeCycle` with respect to `Fin.revPerm`. -/
theorem finThreeCycle_isHEigenvectorCentrality_revPerm_ones :
    finThreeCycle.IsHEigenvectorCentrality Fin.revPerm ![1, 1, 1] := by
  have hpos1 : (![1, 1, 1] : Fin 3 → ℝ) ∈ Hypermatrix.posOrthant (Fin 3) := fun i ↦ by
    fin_cases i <;> norm_num
  refine ⟨hpos1, ?_⟩
  rw [finThreeCycle_spectralRadius_revPerm]
  exact finThreeCycle_isEigenvector_revPerm_ones

/-- The unique unit-sphere HEC vector of `finThreeCycle` with respect to `Fin.revPerm` is the
constant vector `fun _ ↦ (3 : ℝ) ^ (-(1 : ℝ) / 3)`. -/
theorem finThreeCycle_unitHec_revPerm
    (hConn :
      Digraph.IsStronglyConnected
        (finThreeCycle.adjTensor.transposeTensor Fin.revPerm).bensonDigraph) :
    Hypermatrix.unitHec (by omega) finThreeCycle.adjTensor_isNonneg hConn =
      fun _ ↦ (3 : ℝ) ^ (-(1 : ℝ) / 3) := by
  let u : Fin 3 → ℝ := fun _ ↦ (3 : ℝ) ^ (-(1 : ℝ) / 3)
  have hu_eq : u = ((3 : ℝ) ^ (-(1 : ℝ) / 3)) • (![1, 1, 1] : Fin 3 → ℝ) := by
    funext i; fin_cases i <;> simp [u]
  have hu_hec : Hypermatrix.IsHEigenvectorCentrality finThreeCycle.adjTensor Fin.revPerm u := by
    rw [hu_eq]
    exact (Hypermatrix.isHEigenvectorCentrality_smul (by omega)
      (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) _)).mpr
      finThreeCycle_isHEigenvectorCentrality_revPerm_ones
  have hu_sph : u ∈ Hypermatrix.unitSphereNonneg 3 (Fin 3) := by
    simpa [u, Hypermatrix.uniformVec_def] using
      (Hypermatrix.uniformVec_mem_unitSphereNonneg (r := 3) (V := Fin 3) (by omega))
  exact (Hypermatrix.eq_unitHec (by omega) finThreeCycle.adjTensor_isNonneg hConn hu_sph
    hu_hec).symm

/-- Summary of connectivity, spectral radius, and H-eigenvector centrality properties of
`finThreeCycle`. -/
theorem finThreeCycle_properties :
    finThreeCycle.IsStronglyConnected ∧
      Digraph.IsStronglyConnected
        (finThreeCycle.adjTensor.transposeTensor Fin.revPerm).bensonDigraph ∧
      (finThreeCycle.adjTensor.transposeTensor Fin.revPerm).spectralRadius = 1 ∧
      finThreeCycle.IsHEigenvectorCentrality Fin.revPerm ![1, 1, 1] ∧
      ∀ hConn :
          Digraph.IsStronglyConnected
            (finThreeCycle.adjTensor.transposeTensor Fin.revPerm).bensonDigraph,
        Hypermatrix.unitHec (by omega) finThreeCycle.adjTensor_isNonneg hConn =
          fun _ ↦ (3 : ℝ) ^ (-(1 : ℝ) / 3) :=
  ⟨finThreeCycle_isStronglyConnected,
    finThreeCycle_transposeTensor_revPerm_isStronglyConnected,
    finThreeCycle_spectralRadius_revPerm,
    finThreeCycle_isHEigenvectorCentrality_revPerm_ones,
    finThreeCycle_unitHec_revPerm⟩

end OrderedUniformHypergraph

end Examples
