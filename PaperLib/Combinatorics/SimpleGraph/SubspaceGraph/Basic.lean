module

public import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomial
public import PaperLib.LinearAlgebra.Projectivization.Spread
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount

/-!
# Basic Theory of Subspace Graphs and Closed Neighborhoods

This module establishes the foundational theory of subspace graphs ($q$-ary graphs) on a vector
space $W$ over a division ring $K$:

1. **Vertices, subspace graphs, adjacency, underlying simple graph, and neighborhoods**:
   - Vertices are $1$-dimensional $K$-subspaces (`PaperLib.SubspaceGraph.Vertex`), and a subspace
     graph is a set $\mathcal{E}$ of $2$-dimensional subspaces
     (`PaperLib.SubspaceGraph.IsSubspaceGraph`).
   - Adjacency $X \sim Y \iff X \ne Y \wedge X \sqcup Y \in \mathcal{E}$
     (`PaperLib.SubspaceGraph.Adj`) defines the underlying simple graph $\Gamma(\mathcal{E})$
     (`PaperLib.SubspaceGraph.simpleGraph`) and connectivity (`PaperLib.SubspaceGraph.IsConnected`).
   - Closed neighborhoods $N_{\mathcal{E}}(X)$ (`PaperLib.SubspaceGraph.closedNhd`) and neighborhood
     carriers $\widehat{N}_{\mathcal{E}}(X)$ (`PaperLib.SubspaceGraph.nhdCarrier`) relate open
     common neighbors in $\Gamma(\mathcal{E})$ to intersections of closed neighborhoods.
2. **$k$-regularity and closed neighborhood subspaces**:
   - A subspace graph $\mathcal{E}$ is $k$-regular (`PaperLib.SubspaceGraph.IsRegular`) if each
     closed neighborhood $N_{\mathcal{E}}(X)$ is the set of $1$-dimensional subspaces of a
     $(k + 1)$-dimensional subspace $\Pi_X$ (`PaperLib.SubspaceGraph.IsRegular.nhdSubspace`).
   - Complete API for $\Pi_X$: dimension, uniqueness, self-containment, symmetry
     $Y \le \Pi_X \iff X \le \Pi_Y$, adjacency characterization, edge membership characterization
     $e \in \mathcal{E} \iff e \le \Pi_X$ for $2$-subspaces $e \ge X$, and carrier equality
     $\widehat{N}_{\mathcal{E}}(X) = \Pi_X$.
3. **Finite-field counting and regularity arithmetic**:
   - Helper identities on `qBinom` (`PaperLib.SubspaceGraph.qBinom_two_one_nat`,
     `PaperLib.SubspaceGraph.qBinom_succ_one_sub_one`,
     `PaperLib.SubspaceGraph.qBinom_one_strictMono`,
     `PaperLib.SubspaceGraph.qBinom_one_injective`,
     `PaperLib.SubspaceGraph.qBinom_one_ge_three`).
   - Vertex counts (`PaperLib.SubspaceGraph.natCard_vertex`,
     `PaperLib.SubspaceGraph.card_vertex`, `PaperLib.SubspaceGraph.ncard_vertex_le`),
     common-neighbor intersection-dimension formulas
     (`PaperLib.SubspaceGraph.IsRegular.ncard_commonNeighbors_of_adj`,
     `PaperLib.SubspaceGraph.IsRegular.ncard_commonNeighbors_of_not_adj`), degree regularity
     (`PaperLib.SubspaceGraph.IsRegular.ncard_neighborSet_eq`,
     `PaperLib.SubspaceGraph.IsRegular.isRegularOfDegree`), edge double counting
     $[2]_q |\mathcal{E}| = [v]_q [k]_q$
     (`PaperLib.SubspaceGraph.IsRegular.mul_ncard_edges_eq`,
     `PaperLib.SubspaceGraph.IsRegular.ncard_edges_eq_div`,
     `PaperLib.SubspaceGraph.IsRegular.q_add_one_dvd`), and the binary parity condition
     `PaperLib.SubspaceGraph.IsRegular.even_finrank_mul_of_card_two`.
4. **Canonical constructions and projective equivalence**:
   - Empty subspace graph (`PaperLib.SubspaceGraph.emptyGraph`), complete subspace graph
     (`PaperLib.SubspaceGraph.completeGraph`), and spread-union subspace graphs
     (`PaperLib.SubspaceGraph.spreadUnion`), including regularity, closed neighborhood subspace
     formula, and disconnectedness for proper spreads $n < \dim_K W$.
   - Projective equivalence (`PaperLib.SubspaceGraph.ProjEquiv`), vertex bijection
     (`PaperLib.SubspaceGraph.mapVertex`), underlying graph isomorphism
     (`PaperLib.SubspaceGraph.simpleGraphIsoOfLinearEquiv`), and invariance of regularity and
     neighborhood subspaces.
5. **Concrete nontrivial witnesses**:
   - Positive and negative witnesses on $\mathbb{F}_2^3$ for regularity, edge counts,
     connectivity, projective equivalence, and non-regularity of a single-edge subspace graph.

## Main definitions

- `PaperLib.SubspaceGraph.Vertex`, `PaperLib.SubspaceGraph.lineVertex`,
  `PaperLib.SubspaceGraph.IsSubspaceGraph`, `PaperLib.SubspaceGraph.Adj`,
  `PaperLib.SubspaceGraph.simpleGraph`, `PaperLib.SubspaceGraph.IsConnected`,
  `PaperLib.SubspaceGraph.closedNhd`, `PaperLib.SubspaceGraph.nhdCarrier`: core definitions.
- `PaperLib.SubspaceGraph.IsRegular`, `PaperLib.SubspaceGraph.IsRegular.nhdSubspace`:
  $k$-regularity and closed neighborhood subspace.
- `PaperLib.SubspaceGraph.emptyGraph`, `PaperLib.SubspaceGraph.completeGraph`,
  `PaperLib.SubspaceGraph.spreadUnion`, `PaperLib.SubspaceGraph.mapVertex`,
  `PaperLib.SubspaceGraph.ProjEquiv`, `PaperLib.SubspaceGraph.simpleGraphIsoOfLinearEquiv`:
  canonical constructions and projective equivalence.

## Main results

- `PaperLib.SubspaceGraph.IsRegular.finrank_nhdSubspace`,
  `PaperLib.SubspaceGraph.IsRegular.mem_closedNhd_iff_le_nhdSubspace`,
  `PaperLib.SubspaceGraph.IsRegular.nhdSubspace_unique`,
  `PaperLib.SubspaceGraph.IsRegular.le_nhdSubspace_self`,
  `PaperLib.SubspaceGraph.IsRegular.le_nhdSubspace_comm`,
  `PaperLib.SubspaceGraph.IsRegular.adj_iff_ne_and_le_nhdSubspace`,
  `PaperLib.SubspaceGraph.IsRegular.mem_iff_le_nhdSubspace`,
  `PaperLib.SubspaceGraph.IsRegular.nhdCarrier_eq`,
  `PaperLib.SubspaceGraph.IsRegular.two_le_finrank_nhdSubspace_inf_of_adj`,
  `PaperLib.SubspaceGraph.IsRegular.le_finrank`: $k$-regularity API.
- `PaperLib.SubspaceGraph.natCard_vertex`, `PaperLib.SubspaceGraph.card_vertex`,
  `PaperLib.SubspaceGraph.ncard_vertex_le`,
  `PaperLib.SubspaceGraph.IsRegular.ncard_commonNeighbors_add_two_of_adj`,
  `PaperLib.SubspaceGraph.IsRegular.ncard_commonNeighbors_of_adj`,
  `PaperLib.SubspaceGraph.IsRegular.ncard_commonNeighbors_of_not_adj`,
  `PaperLib.SubspaceGraph.IsRegular.ncard_neighborSet_eq`,
  `PaperLib.SubspaceGraph.IsRegular.isRegularOfDegree`,
  `PaperLib.SubspaceGraph.IsRegular.mul_ncard_edges_eq`,
  `PaperLib.SubspaceGraph.IsRegular.ncard_edges_eq_div`,
  `PaperLib.SubspaceGraph.IsRegular.pow_sub_one_mul_ncard_edges_eq`,
  `PaperLib.SubspaceGraph.IsRegular.q_add_one_dvd`,
  `PaperLib.SubspaceGraph.IsRegular.even_finrank_mul_of_card_two`: finite counting and arithmetic
  laws.
- `PaperLib.SubspaceGraph.isRegular_emptyGraph`, `PaperLib.SubspaceGraph.isRegular_completeGraph`,
  `PaperLib.SubspaceGraph.isRegular_spreadUnion`, `PaperLib.SubspaceGraph.nhdSubspace_spreadUnion`,
  `PaperLib.SubspaceGraph.not_connected_spreadUnion`,
  `PaperLib.SubspaceGraph.ProjEquiv.isSubspaceGraph_iff`,
  `PaperLib.SubspaceGraph.ProjEquiv.isRegular_iff`,
  `PaperLib.SubspaceGraph.IsRegular.nhdSubspace_map`: constructions and projective invariance.

## References

- A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer, 2012.
  DOI: `10.1007/978-1-4614-1939-6`.
- A. E. Brouwer and H. Van Maldeghem, *Strongly Regular Graphs*, Cambridge University Press, 2022.
  DOI: `10.1017/9781009057226`.
- Z. Tang and Z.-X. Wan, *Symplectic graphs and their automorphisms*, European J. Combin. 27 (2006),
  no. 1, 38–50. DOI: `10.1016/j.ejc.2004.08.002`.
* Dean Crnković, Maarten De Boeck, Francesco Pavese, Andrea Švob, *q-Analogs of divisible design
  graphs and Deza graphs*, arXiv:2405.13230 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.SubspaceGraph

section VertexDefs

/-- The vertices of a subspace graph on a vector space $W$ over a division ring $K$: the
$1$-dimensional $K$-subspaces (vector lines) of $W$. -/
abbrev Vertex (K W : Type*) [DivisionRing K] [AddCommGroup W] [Module K W] : Type _ :=
  {X : Submodule K W // Module.finrank K X = 1}

/-- The vertex (vector line) $K \cdot w$ spanned by a nonzero vector $w \in W$. -/
def lineVertex (K : Type*) [DivisionRing K] {W : Type*} [AddCommGroup W] [Module K W]
    {w : W} (hw : w ≠ 0) : Vertex K W :=
  ⟨K ∙ w, finrank_span_singleton hw⟩

end VertexDefs

section Basic

variable {K W : Type*} [DivisionRing K] [AddCommGroup W] [Module K W]

theorem lineVertex_def {w : W} (hw : w ≠ 0) :
    lineVertex K hw = ⟨K ∙ w, finrank_span_singleton hw⟩ := by rfl

@[simp, grind =]
theorem coe_lineVertex {w : W} (hw : w ≠ 0) :
    (lineVertex K hw : Submodule K W) = K ∙ w := by rfl

/-- Every vertex has nonzero underlying subspace. -/
theorem vertex_ne_bot (X : Vertex K W) : X.val ≠ ⊥ := fun hbot ↦ by
  have h1 : Module.finrank K X.val = 1 := X.property
  rw [hbot, finrank_bot] at h1
  exact Nat.zero_ne_one h1

/-- Any nonzero vector contained in a vertex $X$ spans $X$. -/
theorem span_singleton_eq_of_mem {X : Vertex K W} {w : W} (hw : w ≠ 0) (hwX : w ∈ X.val) :
    K ∙ w = X.val := by
  have : FiniteDimensional K X.val :=
    Module.finite_of_finrank_pos (by rw [X.property]; exact Nat.zero_lt_one)
  exact Submodule.eq_of_le_of_finrank_eq
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hwX))
    ((finrank_span_singleton hw).trans X.property.symm)

/-- Every vertex is spanned by some nonzero vector. -/
theorem exists_span_singleton_eq (X : Vertex K W) : ∃ w : W, w ≠ 0 ∧ K ∙ w = X.val := by
  obtain ⟨w, hwX, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (vertex_ne_bot X)
  exact ⟨w, hw0, span_singleton_eq_of_mem hw0 hwX⟩

/-- Containment between two vertices is equivalent to equality. -/
theorem vertex_le_iff_eq {X Y : Vertex K W} : X.val ≤ Y.val ↔ X = Y := by
  refine ⟨fun hle ↦ ?_, fun h ↦ h ▸ le_rfl⟩
  have : FiniteDimensional K Y.val :=
    Module.finite_of_finrank_pos (by rw [Y.property]; exact Nat.zero_lt_one)
  exact Subtype.ext (Submodule.eq_of_le_of_finrank_eq hle (X.property.trans Y.property.symm))

/-- Distinct vertices meet trivially. -/
theorem vertex_inf_eq_bot {X Y : Vertex K W} (hne : X ≠ Y) : X.val ⊓ Y.val = ⊥ := by
  by_contra hne_bot
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  exact hne (Subtype.ext ((span_singleton_eq_of_mem hw0 hw.1).symm.trans
    (span_singleton_eq_of_mem hw0 hw.2)))

/-- The span of two distinct vertices is a $2$-dimensional subspace. -/
theorem finrank_sup_vertex {X Y : Vertex K W} (hne : X ≠ Y) :
    Module.finrank K ↥(X.val ⊔ Y.val) = 2 := by
  have : FiniteDimensional K X.val :=
    Module.finite_of_finrank_pos (by rw [X.property]; exact Nat.zero_lt_one)
  have : FiniteDimensional K Y.val :=
    Module.finite_of_finrank_pos (by rw [Y.property]; exact Nat.zero_lt_one)
  have h := Submodule.finrank_sup_add_finrank_inf_eq X.val Y.val
  rw [vertex_inf_eq_bot hne, finrank_bot, X.property, Y.property] at h
  omega

/-- A *subspace graph* on a vector space $W$ over a division ring $K$ is a set $\mathcal{E}$ of
$2$-dimensional $K$-subspaces of $W$. -/
def IsSubspaceGraph (E : Set (Submodule K W)) : Prop :=
  ∀ e ∈ E, Module.finrank K e = 2

@[grind =]
theorem isSubspaceGraph_iff {E : Set (Submodule K W)} :
    IsSubspaceGraph E ↔ ∀ e ∈ E, Module.finrank K e = 2 := Iff.rfl

/-- Every edge of a subspace graph has dimension $2$. -/
theorem IsSubspaceGraph.finrank_eq {E : Set (Submodule K W)} (hE : IsSubspaceGraph E)
    {e : Submodule K W} (he : e ∈ E) : Module.finrank K e = 2 := hE e he

/-- Any subset of a subspace graph is a subspace graph. -/
theorem IsSubspaceGraph.mono {E₁ E₂ : Set (Submodule K W)} (hE₂ : IsSubspaceGraph E₂)
    (hsub : E₁ ⊆ E₂) : IsSubspaceGraph E₁ := fun e he ↦ hE₂ e (hsub he)

/-- Two vertices $X, Y$ are *adjacent* in a family $\mathcal{E}$ of subspaces if $X \ne Y$ and
$X \sqcup Y \in \mathcal{E}$. -/
def Adj (E : Set (Submodule K W)) (X Y : Vertex K W) : Prop :=
  X ≠ Y ∧ X.val ⊔ Y.val ∈ E

theorem adj_iff {E : Set (Submodule K W)} {X Y : Vertex K W} :
    Adj E X Y ↔ X ≠ Y ∧ X.val ⊔ Y.val ∈ E := Iff.rfl

theorem Adj.ne {E : Set (Submodule K W)} {X Y : Vertex K W} (h : Adj E X Y) : X ≠ Y := h.1

theorem Adj.sup_mem {E : Set (Submodule K W)} {X Y : Vertex K W} (h : Adj E X Y) :
    X.val ⊔ Y.val ∈ E := h.2

theorem Adj.symm {E : Set (Submodule K W)} {X Y : Vertex K W} (h : Adj E X Y) : Adj E Y X :=
  ⟨h.1.symm, sup_comm (a := X.val) (b := Y.val) ▸ h.2⟩

theorem adj_comm {E : Set (Submodule K W)} {X Y : Vertex K W} : Adj E X Y ↔ Adj E Y X :=
  ⟨Adj.symm, Adj.symm⟩

theorem Adj.irrefl {E : Set (Submodule K W)} {X : Vertex K W} (h : Adj E X X) : False := h.1 rfl

/-- The underlying collinearity simple graph $\Gamma(\mathcal{E})$ on `Vertex K W`, in which two
vertices $X$ and $Y$ are adjacent iff `PaperLib.SubspaceGraph.Adj E X Y`. -/
def simpleGraph (E : Set (Submodule K W)) : SimpleGraph (Vertex K W) where
  Adj := PaperLib.SubspaceGraph.Adj E
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ h.irrefl⟩

@[simp, grind =]
theorem simpleGraph_adj {E : Set (Submodule K W)} {X Y : Vertex K W} :
    (simpleGraph E).Adj X Y ↔ Adj E X Y := Iff.rfl

/-- A subspace graph $\mathcal{E}$ is *connected* if its underlying simple graph
$\Gamma(\mathcal{E})$ is connected. -/
def IsConnected (E : Set (Submodule K W)) : Prop := (simpleGraph E).Connected

@[simp, grind =]
theorem isConnected_iff {E : Set (Submodule K W)} :
    IsConnected E ↔ (simpleGraph E).Connected := Iff.rfl

/-- The closed neighborhood $N_{\mathcal{E}}(X)$ of a vertex $X$ in $\mathcal{E}$, consisting of
$X$ together with all vertices adjacent to $X$. -/
def closedNhd (E : Set (Submodule K W)) (X : Vertex K W) : Set (Vertex K W) :=
  {Y | Y = X ∨ Adj E X Y}

theorem closedNhd_def (E : Set (Submodule K W)) (X : Vertex K W) :
    closedNhd E X = {Y | Y = X ∨ Adj E X Y} := by rfl

@[simp, grind =]
theorem mem_closedNhd_iff {E : Set (Submodule K W)} {X Y : Vertex K W} :
    Y ∈ closedNhd E X ↔ Y = X ∨ Adj E X Y := Iff.rfl

theorem self_mem_closedNhd (E : Set (Submodule K W)) (X : Vertex K W) : X ∈ closedNhd E X :=
  Or.inl rfl

theorem mem_closedNhd_comm {E : Set (Submodule K W)} {X Y : Vertex K W} :
    Y ∈ closedNhd E X ↔ X ∈ closedNhd E Y := by
  simp only [mem_closedNhd_iff, eq_comm, adj_comm]

/-- The open neighborhood of $X$ in $\Gamma(\mathcal{E})$ is $N_{\mathcal{E}}(X) \setminus \{X\}$.
-/
theorem neighborSet_simpleGraph_eq (E : Set (Submodule K W)) (X : Vertex K W) :
    (simpleGraph E).neighborSet X = closedNhd E X \ {X} := by
  ext Y
  simp only [SimpleGraph.mem_neighborSet, simpleGraph_adj, Set.mem_sdiff, mem_closedNhd_iff,
    Set.mem_singleton_iff]
  refine ⟨fun h ↦ ⟨Or.inr h, h.ne.symm⟩, ?_⟩
  rintro ⟨rfl | h, hne⟩
  · exact (hne rfl).elim
  · exact h

/-- For distinct vertices $X \ne Y$, the open common-neighbor set of $X$ and $Y$ in
$\Gamma(\mathcal{E})$ equals $(N_{\mathcal{E}}(X) \cap N_{\mathcal{E}}(Y)) \setminus \{X, Y\}$. -/
theorem commonNeighbors_simpleGraph_eq (E : Set (Submodule K W)) {X Y : Vertex K W}
    (hne : X ≠ Y) :
    (simpleGraph E).commonNeighbors X Y = (closedNhd E X ∩ closedNhd E Y) \ {X, Y} := by
  ext Z
  simp only [SimpleGraph.mem_commonNeighbors, simpleGraph_adj, Set.mem_sdiff, Set.mem_inter_iff,
    mem_closedNhd_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  push Not
  refine ⟨fun ⟨hXZ, hYZ⟩ ↦ ⟨⟨Or.inr hXZ, Or.inr hYZ⟩, hXZ.ne.symm, hYZ.ne.symm⟩, ?_⟩
  rintro ⟨⟨rfl | hXZ, rfl | hYZ⟩, hZX, hZY⟩
  · exact (hZX rfl).elim
  · exact (hZX rfl).elim
  · exact (hZY rfl).elim
  · exact ⟨hXZ, hYZ⟩

/-- The neighborhood carrier $\widehat{N}_{\mathcal{E}}(X) \subseteq W$ of a vertex $X$: zero
together with all vectors lying in some vertex of $N_{\mathcal{E}}(X)$. -/
def nhdCarrier (E : Set (Submodule K W)) (X : Vertex K W) : Set W :=
  {w | w = 0 ∨ ∃ Y ∈ closedNhd E X, w ∈ Y.val}

theorem nhdCarrier_def (E : Set (Submodule K W)) (X : Vertex K W) :
    nhdCarrier E X = {w | w = 0 ∨ ∃ Y ∈ closedNhd E X, w ∈ Y.val} := by rfl

theorem mem_nhdCarrier_iff {E : Set (Submodule K W)} {X : Vertex K W} {w : W} :
    w ∈ nhdCarrier E X ↔ w = 0 ∨ ∃ Y ∈ closedNhd E X, w ∈ Y.val := Iff.rfl

theorem zero_mem_nhdCarrier (E : Set (Submodule K W)) (X : Vertex K W) :
    (0 : W) ∈ nhdCarrier E X := Or.inl rfl

/-- Membership in $\widehat{N}_{\mathcal{E}}(X)$ is equivalent to $w = 0$ or
$K \cdot w \in N_{\mathcal{E}}(X)$. -/
theorem mem_nhdCarrier_iff_span_singleton {E : Set (Submodule K W)} {X : Vertex K W} {w : W} :
    w ∈ nhdCarrier E X ↔ w = 0 ∨ Submodule.span K {w} ∈ Subtype.val '' closedNhd E X := by
  rw [mem_nhdCarrier_iff]
  constructor
  · rintro (rfl | ⟨Y, hY, hwY⟩)
    · exact Or.inl rfl
    · by_cases hw : w = 0
      · exact Or.inl hw
      · exact Or.inr ⟨Y, hY, (span_singleton_eq_of_mem hw hwY).symm⟩
  · rintro (rfl | ⟨Y, hY, hspan⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨Y, hY, hspan ▸ Submodule.mem_span_singleton_self w⟩

end Basic

section Regularity

variable {K W : Type*} [DivisionRing K] [AddCommGroup W] [Module K W]

/-- A subspace graph $\mathcal{E}$ on $W$ is *$k$-regular* if it is a subspace graph and for every
vertex $X$ there exists a $(k + 1)$-dimensional $K$-subspace $P \le W$ whose $1$-dimensional
subspaces are precisely the closed neighborhood $N_{\mathcal{E}}(X)$. -/
def IsRegular (E : Set (Submodule K W)) (k : ℕ) : Prop :=
  IsSubspaceGraph E ∧
    ∀ X : Vertex K W, ∃ P : Submodule K W,
      Module.finrank K P = k + 1 ∧ ∀ Y : Vertex K W, Y ∈ closedNhd E X ↔ Y.val ≤ P

theorem isRegular_iff {E : Set (Submodule K W)} {k : ℕ} :
    IsRegular E k ↔
      IsSubspaceGraph E ∧
        ∀ X : Vertex K W, ∃ P : Submodule K W,
          Module.finrank K P = k + 1 ∧ ∀ Y : Vertex K W, Y ∈ closedNhd E X ↔ Y.val ≤ P :=
  Iff.rfl

/-- Every $k$-regular subspace graph is a subspace graph. -/
theorem IsRegular.isSubspaceGraph {E : Set (Submodule K W)} {k : ℕ} (hreg : IsRegular E k) :
    IsSubspaceGraph E := hreg.1

/-- The unique $(k + 1)$-dimensional closed neighborhood subspace $\Pi_X \le W$ associated to a
vertex $X$ in a $k$-regular subspace graph. -/
noncomputable def IsRegular.nhdSubspace {E : Set (Submodule K W)} {k : ℕ}
    (hreg : IsRegular E k) (X : Vertex K W) : Submodule K W := (hreg.2 X).choose

/-- For a $k$-regular subspace graph, the closed neighborhood subspace $\Pi_X$ has dimension
$k + 1$. -/
theorem IsRegular.finrank_nhdSubspace {E : Set (Submodule K W)} {k : ℕ}
    (hreg : IsRegular E k) (X : Vertex K W) :
    Module.finrank K (hreg.nhdSubspace X) = k + 1 := (hreg.2 X).choose_spec.1

/-- In a $k$-regular subspace graph, a vertex $Y$ lies in $N_{\mathcal{E}}(X)$ iff
$Y \le \Pi_X$. -/
theorem IsRegular.mem_closedNhd_iff_le_nhdSubspace {E : Set (Submodule K W)} {k : ℕ}
    (hreg : IsRegular E k) {X Y : Vertex K W} :
    Y ∈ closedNhd E X ↔ Y.val ≤ hreg.nhdSubspace X := (hreg.2 X).choose_spec.2 Y

/-- In a $k$-regular subspace graph, $N_{\mathcal{E}}(X) = \{Y \in \mathrm{Vertex}(K, W) :
Y \le \Pi_X\}$. -/
theorem IsRegular.closedNhd_eq {E : Set (Submodule K W)} {k : ℕ}
    (hreg : IsRegular E k) (X : Vertex K W) :
    closedNhd E X = {Y : Vertex K W | Y.val ≤ hreg.nhdSubspace X} :=
  Set.ext fun _ ↦ hreg.mem_closedNhd_iff_le_nhdSubspace

/-- Uniqueness of the closed neighborhood subspace: any subspace $P \le W$ whose $1$-dimensional
subspaces coincide with $N_{\mathcal{E}}(X)$ equals $\Pi_X$. -/
theorem IsRegular.nhdSubspace_unique {E : Set (Submodule K W)} {k : ℕ}
    (hreg : IsRegular E k) {X : Vertex K W} {P : Submodule K W}
    (hP : ∀ Y : Vertex K W, Y ∈ closedNhd E X ↔ Y.val ≤ P) :
    P = hreg.nhdSubspace X := by
  ext w
  by_cases hw : w = 0
  · subst hw; simp only [Submodule.zero_mem]
  · have h1 : w ∈ P ↔ (lineVertex K hw).val ≤ P := by
      rw [coe_lineVertex, Submodule.span_le, Set.singleton_subset_iff]; rfl
    have h2 : w ∈ hreg.nhdSubspace X ↔ (lineVertex K hw).val ≤ hreg.nhdSubspace X := by
      rw [coe_lineVertex, Submodule.span_le, Set.singleton_subset_iff]; rfl
    rw [h1, h2, ← hP, hreg.mem_closedNhd_iff_le_nhdSubspace]

/-- Every vertex $X$ is contained in its closed neighborhood subspace $\Pi_X$. -/
theorem IsRegular.le_nhdSubspace_self {E : Set (Submodule K W)} {k : ℕ}
    (hreg : IsRegular E k) (X : Vertex K W) : X.val ≤ hreg.nhdSubspace X :=
  hreg.mem_closedNhd_iff_le_nhdSubspace.mp (self_mem_closedNhd E X)

/-- Symmetry of closed neighborhood containment: $Y \le \Pi_X \iff X \le \Pi_Y$. -/
theorem IsRegular.le_nhdSubspace_comm {E : Set (Submodule K W)} {k : ℕ}
    (hreg : IsRegular E k) {X Y : Vertex K W} :
    Y.val ≤ hreg.nhdSubspace X ↔ X.val ≤ hreg.nhdSubspace Y := by
  rw [← hreg.mem_closedNhd_iff_le_nhdSubspace, ← hreg.mem_closedNhd_iff_le_nhdSubspace,
    mem_closedNhd_comm]

/-- In a $k$-regular subspace graph, $X$ and $Y$ are adjacent iff $X \ne Y$ and $Y \le \Pi_X$. -/
theorem IsRegular.adj_iff_ne_and_le_nhdSubspace {E : Set (Submodule K W)} {k : ℕ}
    (hreg : IsRegular E k) {X Y : Vertex K W} :
    Adj E X Y ↔ X ≠ Y ∧ Y.val ≤ hreg.nhdSubspace X := by
  rw [← hreg.mem_closedNhd_iff_le_nhdSubspace, mem_closedNhd_iff]
  refine ⟨fun h ↦ ⟨h.ne, Or.inr h⟩, ?_⟩
  rintro ⟨hne, rfl | h⟩
  · exact (hne rfl).elim
  · exact h

/-- In a $k$-regular subspace graph, a $2$-dimensional subspace $e$ containing a vertex $X$ is an
edge of $\mathcal{E}$ if and only if $e \le \Pi_X$. -/
theorem IsRegular.mem_iff_le_nhdSubspace {E : Set (Submodule K W)} {k : ℕ}
    (hreg : IsRegular E k) {X : Vertex K W} {e : Submodule K W}
    (he : Module.finrank K e = 2) (hXe : X.val ≤ e) :
    e ∈ E ↔ e ≤ hreg.nhdSubspace X := by
  have : FiniteDimensional K e :=
    Module.finite_of_finrank_pos (by rw [he]; exact Nat.zero_lt_two)
  constructor
  · intro heE w hwe
    by_cases hw : w = 0
    · exact hw ▸ Submodule.zero_mem _
    · let Y : Vertex K W := lineVertex K hw
      have hYe : Y.val ≤ e := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hwe)
      have hYle : Y.val ≤ hreg.nhdSubspace X := by
        by_cases hXY : X = Y
        · exact hXY ▸ hreg.le_nhdSubspace_self X
        · have hsup : X.val ⊔ Y.val = e := Submodule.eq_of_le_of_finrank_eq (sup_le hXe hYe)
            ((finrank_sup_vertex hXY).trans he.symm)
          exact (hreg.adj_iff_ne_and_le_nhdSubspace.mp ⟨hXY, hsup ▸ heE⟩).2
      exact hYle (Submodule.mem_span_singleton_self w)
  · intro hle
    have : FiniteDimensional K X.val :=
      Module.finite_of_finrank_pos (by rw [X.property]; exact Nat.zero_lt_one)
    have hnotle : ¬ e ≤ X.val := fun heX ↦ by
      have hdim := Submodule.finrank_mono heX
      rw [he, X.property] at hdim; omega
    obtain ⟨w, hwe, hwX⟩ := not_le_iff_exists_mem_notMem.mp hnotle
    have hw0 : w ≠ 0 := fun h ↦ hwX (h ▸ Submodule.zero_mem X.val)
    let Y : Vertex K W := lineVertex K hw0
    have hXY : X ≠ Y := fun h ↦ hwX (h ▸ Submodule.mem_span_singleton_self w)
    have hYe : Y.val ≤ e := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hwe)
    have hadj : Adj E X Y := hreg.adj_iff_ne_and_le_nhdSubspace.mpr ⟨hXY, hYe.trans hle⟩
    have hsup : X.val ⊔ Y.val = e := Submodule.eq_of_le_of_finrank_eq (sup_le hXe hYe)
      ((finrank_sup_vertex hXY).trans he.symm)
    exact hsup ▸ hadj.sup_mem

/-- In a $k$-regular subspace graph, the neighborhood carrier $\widehat{N}_{\mathcal{E}}(X)$ equals
the underlying set of $\Pi_X$. -/
theorem IsRegular.nhdCarrier_eq {E : Set (Submodule K W)} {k : ℕ}
    (hreg : IsRegular E k) (X : Vertex K W) :
    nhdCarrier E X = (hreg.nhdSubspace X : Set W) := by
  ext w
  rw [mem_nhdCarrier_iff]
  constructor
  · rintro (rfl | ⟨Y, hY, hwY⟩)
    · exact Submodule.zero_mem _
    · exact hreg.mem_closedNhd_iff_le_nhdSubspace.mp hY hwY
  · intro hw
    by_cases hw0 : w = 0
    · exact Or.inl hw0
    · refine Or.inr ⟨lineVertex K hw0, ?_, Submodule.mem_span_singleton_self w⟩
      rw [hreg.mem_closedNhd_iff_le_nhdSubspace, coe_lineVertex, Submodule.span_le,
        Set.singleton_subset_iff]
      exact hw

/-- Equivalent carrier characterization of $k$-regularity: $\mathcal{E}$ is $k$-regular iff it is
a subspace graph and every neighborhood carrier $\widehat{N}_{\mathcal{E}}(X)$ is the underlying
set of a $(k + 1)$-dimensional subspace of $W$. -/
theorem isRegular_iff_exists_nhdCarrier_eq {E : Set (Submodule K W)} {k : ℕ} :
    IsRegular E k ↔
      IsSubspaceGraph E ∧
        ∀ X : Vertex K W, ∃ P : Submodule K W,
          Module.finrank K P = k + 1 ∧ nhdCarrier E X = (P : Set W) := by
  constructor
  · intro hreg
    exact ⟨hreg.1, fun X ↦ ⟨hreg.nhdSubspace X, hreg.finrank_nhdSubspace X, hreg.nhdCarrier_eq X⟩⟩
  · rintro ⟨hE, h⟩
    refine ⟨hE, fun X ↦ ?_⟩
    obtain ⟨P, hdim, hcar⟩ := h X
    refine ⟨P, hdim, fun Y ↦ ⟨fun hY w hwY ↦ ?_, fun hYP ↦ ?_⟩⟩
    · have hw : w ∈ nhdCarrier E X := Or.inr ⟨Y, hY, hwY⟩
      rwa [hcar] at hw
    obtain ⟨w, hw0, hspan⟩ := exists_span_singleton_eq Y
    have hwP : w ∈ (P : Set W) := hYP (hspan ▸ Submodule.mem_span_singleton_self w)
    rw [← hcar, mem_nhdCarrier_iff] at hwP
    rcases hwP with rfl | ⟨Z, hZ, hwZ⟩
    · exact (hw0 rfl).elim
    · exact (Subtype.ext (hspan.symm.trans (span_singleton_eq_of_mem hw0 hwZ))) ▸ hZ

/-- For adjacent vertices $X$ and $Y$ in a $k$-regular subspace graph, the intersection
$\Pi_X \sqcap \Pi_Y$ contains the plane $X \sqcup Y$ and hence has dimension at least $2$. -/
theorem IsRegular.two_le_finrank_nhdSubspace_inf_of_adj {E : Set (Submodule K W)} {k : ℕ}
    (hreg : IsRegular E k) {X Y : Vertex K W} (hadj : Adj E X Y) :
    2 ≤ Module.finrank K ↥(hreg.nhdSubspace X ⊓ hreg.nhdSubspace Y) := by
  have : FiniteDimensional K (hreg.nhdSubspace X) :=
    Module.finite_of_finrank_pos (by rw [hreg.finrank_nhdSubspace X]; exact Nat.succ_pos k)
  have : FiniteDimensional K ↥(hreg.nhdSubspace X ⊓ hreg.nhdSubspace Y) :=
    Submodule.finiteDimensional_inf_left (hreg.nhdSubspace X) (hreg.nhdSubspace Y)
  have hle : X.val ⊔ Y.val ≤ hreg.nhdSubspace X ⊓ hreg.nhdSubspace Y :=
    sup_le (le_inf (hreg.le_nhdSubspace_self X) (hreg.adj_iff_ne_and_le_nhdSubspace.mp hadj.symm).2)
      (le_inf (hreg.adj_iff_ne_and_le_nhdSubspace.mp hadj).2 (hreg.le_nhdSubspace_self Y))
  calc
    2 = Module.finrank K ↥(X.val ⊔ Y.val) := (finrank_sup_vertex hadj.ne).symm
    _ ≤ Module.finrank K ↥(hreg.nhdSubspace X ⊓ hreg.nhdSubspace Y) := Submodule.finrank_mono hle

/-- If $W$ has at least one vertex, the regularity parameter $k$ is uniquely determined. -/
theorem IsRegular.param_eq {E : Set (Submodule K W)} {k₁ k₂ : ℕ}
    (h₁ : IsRegular E k₁) (h₂ : IsRegular E k₂) (hX : Nonempty (Vertex K W)) : k₁ = k₂ := by
  obtain ⟨X⟩ := hX
  have heq : h₁.nhdSubspace X = h₂.nhdSubspace X :=
    h₂.nhdSubspace_unique fun _ ↦ h₁.mem_closedNhd_iff_le_nhdSubspace
  have hdim : k₁ + 1 = k₂ + 1 := by
    rw [← h₁.finrank_nhdSubspace X, ← h₂.finrank_nhdSubspace X, heq]
  omega

/-- If $W$ is finite-dimensional of dimension $v \ge 1$ and $\mathcal{E}$ is $k$-regular, then
$k + 1 \le v$. -/
theorem IsRegular.le_finrank [FiniteDimensional K W] {E : Set (Submodule K W)} {k : ℕ}
    (hreg : IsRegular E k) (hv : 1 ≤ Module.finrank K W) : k + 1 ≤ Module.finrank K W := by
  have : Nontrivial W := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    have h0 : Module.finrank K W = 0 := Module.finrank_zero_of_subsingleton
    omega
  obtain ⟨w, hw⟩ := exists_ne (0 : W)
  have hdim := Submodule.finrank_le (hreg.nhdSubspace (lineVertex K hw))
  rwa [hreg.finrank_nhdSubspace] at hdim

end Regularity

section QBinomHelpers

/-- Evaluation of the Gaussian $q$-binomial coefficient $[2]_q = q + 1$ over $\mathbb{N}$. -/
theorem qBinom_two_one_nat (q : ℕ) : qBinom q 2 1 = q + 1 := by
  rw [qBinom_succ_succ, pow_one, qBinom_self, mul_one, qBinom_zero_right]

/-- Step subtraction identity over $\mathbb{N}$: $[k + 1]_q - 1 = q [k]_q$. -/
theorem qBinom_succ_one_sub_one (q k : ℕ) : qBinom q (k + 1) 1 - 1 = q * qBinom q k 1 := by
  rw [qBinom_succ_succ, pow_one, qBinom_zero_right, Nat.add_sub_cancel]

/-- For $q \ge 1$, the map $m \mapsto [m]_q = \binom{m}{1}_q$ is strictly increasing on
$\mathbb{N}$. -/
theorem qBinom_one_strictMono {q : ℕ} (hq : 1 ≤ q) : StrictMono (fun m ↦ qBinom q m 1) := by
  refine strictMono_nat_of_lt_succ fun m ↦ ?_
  rw [qBinom_succ_succ, pow_one, qBinom_zero_right]
  exact Nat.lt_succ_of_le (Nat.le_mul_of_pos_left _ hq)

/-- For $q \ge 1$, the map $m \mapsto [m]_q = \binom{m}{1}_q$ is injective on $\mathbb{N}$. -/
theorem qBinom_one_injective {q : ℕ} (hq : 1 ≤ q) : Function.Injective (fun m ↦ qBinom q m 1) :=
  (qBinom_one_strictMono hq).injective

/-- For $q \ge 2$ and $m \ge 2$, $[m]_q \ge 3$. -/
theorem qBinom_one_ge_three {q m : ℕ} (hq : 2 ≤ q) (hm : 2 ≤ m) : 3 ≤ qBinom q m 1 := by
  have hmono : qBinom q 2 1 ≤ qBinom q m 1 := (qBinom_one_strictMono (by omega)).monotone hm
  rw [qBinom_two_one_nat] at hmono
  omega

end QBinomHelpers

section FiniteCounting

variable {K W : Type*} [DivisionRing K] [Fintype K] [AddCommGroup W] [Module K W]
  [FiniteDimensional K W]

/-- The number of vertices (vector lines) in a finite-dimensional space $W$ over a finite division
ring $K$ of cardinality $q$ is $[v]_q = \binom{\dim_K W}{1}_q$. -/
theorem natCard_vertex :
    Nat.card (Vertex K W) = qBinom (Fintype.card K) (Module.finrank K W) 1 := by
  rw [Submodule.natCard_finrank_eq (F := K) (V := W) 1, Nat.card_eq_fintype_card]

/-- `Fintype.card` version of `PaperLib.SubspaceGraph.natCard_vertex`. -/
theorem card_vertex [Fintype (Vertex K W)] :
    Fintype.card (Vertex K W) = qBinom (Fintype.card K) (Module.finrank K W) 1 := by
  rw [← Nat.card_eq_fintype_card, natCard_vertex]

/-- The number of vertices contained in a subspace $U \le W$ is $\binom{\dim_K U}{1}_q$. -/
theorem ncard_vertex_le (U : Submodule K W) :
    ({Y : Vertex K W | Y.val ≤ U}).ncard = qBinom (Fintype.card K) (Module.finrank K U) 1 := by
  rw [Set.ncard_ofPred]
  let e : {Y : Vertex K W // Y.val ≤ U} ≃ {w : Submodule K W // w ≤ U ∧ Module.finrank K w = 1} :=
    { toFun := fun Y ↦ ⟨Y.val.val, Y.property, Y.val.property⟩
      invFun := fun w ↦ ⟨⟨w.val, w.property.2⟩, w.property.1⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e, Submodule.natCard_le_and_finrank_eq U 1, Nat.card_eq_fintype_card]

/-- Subtraction-free common-neighbor count for adjacent vertices $X \sim Y$ in a $k$-regular
subspace graph: $|N_{\Gamma}(X) \cap N_{\Gamma}(Y)| + 2 = [\dim_K(\Pi_X \sqcap \Pi_Y)]_q$. -/
theorem IsRegular.ncard_commonNeighbors_add_two_of_adj {E : Set (Submodule K W)} {k : ℕ}
    (hreg : IsRegular E k) {X Y : Vertex K W} (hadj : Adj E X Y) :
    ((simpleGraph E).commonNeighbors X Y).ncard + 2 =
      qBinom (Fintype.card K)
        (Module.finrank K ↥(hreg.nhdSubspace X ⊓ hreg.nhdSubspace Y)) 1 := by
  have : Finite W := Module.finite_of_finite K
  have hpair : ({X, Y} : Set (Vertex K W)) ⊆ closedNhd E X ∩ closedNhd E Y := by
    intro Z hZ
    rcases hZ with rfl | rfl
    · exact ⟨self_mem_closedNhd E Z, Or.inr hadj.symm⟩
    · exact ⟨Or.inr hadj, self_mem_closedNhd E Z⟩
  have hinter : closedNhd E X ∩ closedNhd E Y =
      {Z : Vertex K W | Z.val ≤ hreg.nhdSubspace X ⊓ hreg.nhdSubspace Y} := by
    ext Z
    simp only [Set.mem_inter_iff, hreg.mem_closedNhd_iff_le_nhdSubspace, Set.mem_ofPred_eq,
      le_inf_iff]
  rw [commonNeighbors_simpleGraph_eq E hadj.ne, ← Set.ncard_pair hadj.ne,
    Set.ncard_sdiff_add_ncard_of_subset hpair (Set.toFinite _), hinter, ncard_vertex_le]

/-- Common-neighbor count for adjacent vertices $X \sim Y$ in a $k$-regular subspace graph:
$|N_{\Gamma}(X) \cap N_{\Gamma}(Y)| = [\dim_K(\Pi_X \sqcap \Pi_Y)]_q - 2$. -/
theorem IsRegular.ncard_commonNeighbors_of_adj {E : Set (Submodule K W)} {k : ℕ}
    (hreg : IsRegular E k) {X Y : Vertex K W} (hadj : Adj E X Y) :
    ((simpleGraph E).commonNeighbors X Y).ncard =
      qBinom (Fintype.card K)
        (Module.finrank K ↥(hreg.nhdSubspace X ⊓ hreg.nhdSubspace Y)) 1 - 2 := by
  have h := hreg.ncard_commonNeighbors_add_two_of_adj hadj
  omega

/-- Common-neighbor count for distinct non-adjacent vertices $X \ne Y$ in a $k$-regular subspace
graph: $|N_{\Gamma}(X) \cap N_{\Gamma}(Y)| = [\dim_K(\Pi_X \sqcap \Pi_Y)]_q$. -/
theorem IsRegular.ncard_commonNeighbors_of_not_adj {E : Set (Submodule K W)} {k : ℕ}
    (hreg : IsRegular E k) {X Y : Vertex K W} (hne : X ≠ Y) (hnadj : ¬ Adj E X Y) :
    ((simpleGraph E).commonNeighbors X Y).ncard =
      qBinom (Fintype.card K)
        (Module.finrank K ↥(hreg.nhdSubspace X ⊓ hreg.nhdSubspace Y)) 1 := by
  have hXnot : X ∉ closedNhd E Y := by
    rw [mem_closedNhd_iff]; rintro (h | h); exacts [hne h, hnadj h.symm]
  have hYnot : Y ∉ closedNhd E X := by
    rw [mem_closedNhd_iff]; rintro (h | h); exacts [hne h.symm, hnadj h]
  have hset : (simpleGraph E).commonNeighbors X Y =
      {Z : Vertex K W | Z.val ≤ hreg.nhdSubspace X ⊓ hreg.nhdSubspace Y} := by
    rw [commonNeighbors_simpleGraph_eq E hne]
    ext Z
    simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
      Set.mem_ofPred_eq, le_inf_iff]
    constructor
    · rintro ⟨⟨hZX, hZY⟩, -⟩
      exact ⟨hreg.mem_closedNhd_iff_le_nhdSubspace.mp hZX,
        hreg.mem_closedNhd_iff_le_nhdSubspace.mp hZY⟩
    · rintro ⟨hZX, hZY⟩
      have hZX' : Z ∈ closedNhd E X := hreg.mem_closedNhd_iff_le_nhdSubspace.mpr hZX
      have hZY' : Z ∈ closedNhd E Y := hreg.mem_closedNhd_iff_le_nhdSubspace.mpr hZY
      refine ⟨⟨hZX', hZY'⟩, ?_⟩
      rintro (rfl | rfl)
      · exact hXnot hZY'
      · exact hYnot hZX'
  rw [hset, ncard_vertex_le]

/-- Every vertex in a $k$-regular subspace graph has $[k + 1]_q - 1$ neighbors in
$\Gamma(\mathcal{E})$. -/
theorem IsRegular.ncard_neighborSet_eq {E : Set (Submodule K W)} {k : ℕ}
    (hreg : IsRegular E k) (X : Vertex K W) :
    ((simpleGraph E).neighborSet X).ncard = qBinom (Fintype.card K) (k + 1) 1 - 1 := by
  have : Finite W := Module.finite_of_finite K
  have hsub : ({X} : Set (Vertex K W)) ⊆ closedNhd E X :=
    Set.singleton_subset_iff.mpr (self_mem_closedNhd E X)
  have hsum := Set.ncard_sdiff_add_ncard_of_subset hsub (Set.toFinite (closedNhd E X))
  rw [← neighborSet_simpleGraph_eq, Set.ncard_singleton, hreg.closedNhd_eq, ncard_vertex_le,
    hreg.finrank_nhdSubspace X] at hsum
  omega

/-- Multiplicative form of the vertex degree in a $k$-regular subspace graph:
$|N_{\Gamma}(X)| = q [k]_q$. -/
theorem IsRegular.ncard_neighborSet_eq_mul {E : Set (Submodule K W)} {k : ℕ}
    (hreg : IsRegular E k) (X : Vertex K W) :
    ((simpleGraph E).neighborSet X).ncard = Fintype.card K * qBinom (Fintype.card K) k 1 := by
  rw [hreg.ncard_neighborSet_eq X, qBinom_succ_one_sub_one]

/-- The underlying simple graph $\Gamma(\mathcal{E})$ of a $k$-regular subspace graph is regular
of degree $[k + 1]_q - 1$. -/
theorem IsRegular.isRegularOfDegree {E : Set (Submodule K W)} {k : ℕ}
    (hreg : IsRegular E k) [(simpleGraph E).LocallyFinite] :
    (simpleGraph E).IsRegularOfDegree (qBinom (Fintype.card K) (k + 1) 1 - 1) :=
  fun X ↦ by rw [← SimpleGraph.ncard_neighborSet, hreg.ncard_neighborSet_eq X]

/-- Multiplicative form of degree regularity: $\Gamma(\mathcal{E})$ is regular of degree
$q [k]_q$. -/
theorem IsRegular.isRegularOfDegree_mul {E : Set (Submodule K W)} {k : ℕ}
    (hreg : IsRegular E k) [(simpleGraph E).LocallyFinite] :
    (simpleGraph E).IsRegularOfDegree (Fintype.card K * qBinom (Fintype.card K) k 1) :=
  fun X ↦ by rw [← SimpleGraph.ncard_neighborSet, hreg.ncard_neighborSet_eq_mul X]

/-- Double counting incident vertex-edge pairs in a $k$-regular subspace graph yields
$[2]_q \cdot |\mathcal{E}| = [\dim_K W]_q \cdot [k]_q$. -/
theorem IsRegular.mul_ncard_edges_eq {E : Set (Submodule K W)} {k : ℕ}
    (hreg : IsRegular E k) :
    qBinom (Fintype.card K) 2 1 * E.ncard =
      qBinom (Fintype.card K) (Module.finrank K W) 1 * qBinom (Fintype.card K) k 1 := by
  classical
  have : Finite W := Module.finite_of_finite K
  cases nonempty_fintype W
  have hEfin : E.Finite := Set.toFinite E
  let Ef : Finset (Submodule K W) := hEfin.toFinset
  have hEcard : E.ncard = Ef.card := Set.ncard_eq_toFinset_card E hEfin
  have hlhs : ∑ e ∈ Ef, ∑ X : Vertex K W, (if X.val ≤ e then (1 : ℕ) else 0) =
      qBinom (Fintype.card K) 2 1 * E.ncard := by
    have hinner : ∀ e ∈ Ef,
        ∑ X : Vertex K W, (if X.val ≤ e then (1 : ℕ) else 0) = qBinom (Fintype.card K) 2 1 := by
      intro e he
      have heE : e ∈ E := hEfin.mem_toFinset.mp he
      rw [Finset.sum_boole, Nat.cast_id]
      have hset : (↑(Finset.univ.filter (fun X : Vertex K W ↦ X.val ≤ e)) : Set (Vertex K W)) =
          {X : Vertex K W | X.val ≤ e} := by ext X; simp
      rw [← Set.ncard_coe_finset, hset, ncard_vertex_le, hreg.1 e heE]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, hEcard, mul_comm]
  have hrhs : ∑ X : Vertex K W, ∑ e ∈ Ef, (if X.val ≤ e then (1 : ℕ) else 0) =
      qBinom (Fintype.card K) (Module.finrank K W) 1 * qBinom (Fintype.card K) k 1 := by
    have hinner : ∀ X : Vertex K W,
        ∑ e ∈ Ef, (if X.val ≤ e then (1 : ℕ) else 0) = qBinom (Fintype.card K) k 1 := by
      intro X
      rw [Finset.sum_boole, Nat.cast_id]
      have hfilt : Ef.filter (fun e ↦ X.val ≤ e) =
          Finset.univ.filter (fun e : Submodule K W ↦
            X.val ≤ e ∧ e ≤ hreg.nhdSubspace X ∧
                Module.finrank K e = Module.finrank K X.val + 1) := by
        ext e
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, X.property]
        constructor
        · rintro ⟨heEf, hXe⟩
          have heE : e ∈ E := hEfin.mem_toFinset.mp heEf
          have hdim : Module.finrank K e = 2 := hreg.1 e heE
          exact ⟨hXe, (hreg.mem_iff_le_nhdSubspace hdim hXe).mp heE, hdim⟩
        · rintro ⟨hXe, heP, hdim⟩
          exact ⟨hEfin.mem_toFinset.mpr ((hreg.mem_iff_le_nhdSubspace hdim hXe).mpr heP), hXe⟩
      rw [hfilt, Submodule.card_le_and_le_and_finrank_eq (hreg.le_nhdSubspace_self X) 1,
        hreg.finrank_nhdSubspace X, X.property, Nat.add_sub_cancel]
    rw [Finset.sum_congr rfl fun X _ ↦ hinner X, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      card_vertex]
  rw [← hlhs, ← hrhs, Finset.sum_comm]

/-- Edge count formula for a $k$-regular subspace graph:
$|\mathcal{E}| = \frac{[\dim_K W]_q [k]_q}{[2]_q}$. -/
theorem IsRegular.ncard_edges_eq_div {E : Set (Submodule K W)} {k : ℕ}
    (hreg : IsRegular E k) :
    E.ncard =
      (qBinom (Fintype.card K) (Module.finrank K W) 1 * qBinom (Fintype.card K) k 1) /
        qBinom (Fintype.card K) 2 1 := by
  have hpos : 0 < qBinom (Fintype.card K) 2 1 := by rw [qBinom_two_one_nat]; exact Nat.succ_pos _
  rw [← hreg.mul_ncard_edges_eq, Nat.mul_div_cancel_left _ hpos]

/-- Power-form edge count identity for a $k$-regular subspace graph:
$(q^2 - 1)(q - 1)|\mathcal{E}| = (q^{\dim_K W} - 1)(q^k - 1)$. -/
theorem IsRegular.pow_sub_one_mul_ncard_edges_eq {E : Set (Submodule K W)} {k : ℕ}
    (hreg : IsRegular E k) :
    (Fintype.card K ^ 2 - 1) * (Fintype.card K - 1) * E.ncard =
      (Fintype.card K ^ Module.finrank K W - 1) * (Fintype.card K ^ k - 1) := by
  set q := Fintype.card K
  have h : qBinom q 2 1 * E.ncard * (q - 1) * (q - 1) =
      qBinom q (Module.finrank K W) 1 * qBinom q k 1 * (q - 1) * (q - 1) :=
    congrArg (fun n ↦ n * (q - 1) * (q - 1)) hreg.mul_ncard_edges_eq
  calc
    (q ^ 2 - 1) * (q - 1) * E.ncard
      = qBinom q 2 1 * (q - 1) * (q - 1) * E.ncard := by rw [qBinom_one_right_mul_sub_one q 2]
    _ = qBinom q 2 1 * E.ncard * (q - 1) * (q - 1) := by ac_rfl
    _ = qBinom q (Module.finrank K W) 1 * qBinom q k 1 * (q - 1) * (q - 1) := h
    _ = (qBinom q (Module.finrank K W) 1 * (q - 1)) * (qBinom q k 1 * (q - 1)) := by ac_rfl
    _ = (q ^ Module.finrank K W - 1) * (q ^ k - 1) := by
          rw [qBinom_one_right_mul_sub_one, qBinom_one_right_mul_sub_one]

/-- Divisibility condition for $k$-regular subspace graphs over $\mathbb{F}_q$:
$(q + 1) \mid [\dim_K W]_q [k]_q$. -/
theorem IsRegular.q_add_one_dvd {E : Set (Submodule K W)} {k : ℕ} (hreg : IsRegular E k) :
    Fintype.card K + 1 ∣
      qBinom (Fintype.card K) (Module.finrank K W) 1 * qBinom (Fintype.card K) k 1 :=
  ⟨E.ncard, by rw [← qBinom_two_one_nat, hreg.mul_ncard_edges_eq]⟩

private lemma two_pow_odd_mod_three (m : ℕ) : 2 ^ (2 * m + 1) % 3 = 2 := by
  induction m with
  | zero => decide
  | succ m ih =>
    have hmul : 2 ^ (2 * (m + 1) + 1) = 4 * 2 ^ (2 * m + 1) := by
      rw [show 2 * (m + 1) + 1 = 2 + (2 * m + 1) by omega, pow_add]; rfl
    rw [hmul]; omega

private lemma even_of_three_dvd_two_pow_sub_one {r : ℕ} (h : 3 ∣ 2 ^ r - 1) : Even r := by
  by_contra hnot
  obtain ⟨m, rfl⟩ := Nat.not_even_iff_odd.mp hnot
  set n := 2 ^ (2 * m + 1)
  have hmod : n % 3 = 2 := two_pow_odd_mod_three m
  have hge : 2 ≤ n := (pow_one 2).symm.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have : (n - 1) % 3 = 0 := Nat.mod_eq_zero_of_dvd h
  omega

/-- Binary parity condition: if $\mathcal{E}$ is a $k$-regular subspace graph over a field (or
division ring) of cardinality $2$, then $\dim_K W \cdot k$ is even. -/
theorem IsRegular.even_finrank_mul_of_card_two {E : Set (Submodule K W)} {k : ℕ}
    (hreg : IsRegular E k) (hq : Fintype.card K = 2) :
    Even (Module.finrank K W * k) := by
  have hdvd := hreg.q_add_one_dvd
  rw [hq] at hdvd
  have hq2 : ∀ r : ℕ, qBinom 2 r 1 = 2 ^ r - 1 := fun r ↦ by
    simpa using qBinom_one_right_mul_sub_one 2 r
  rw [hq2, hq2] at hdvd
  rcases Nat.prime_three.dvd_mul.mp hdvd with hv | hk
  · exact (even_of_three_dvd_two_pow_sub_one hv).mul_right k
  · exact (even_of_three_dvd_two_pow_sub_one hk).mul_left (Module.finrank K W)

end FiniteCounting

section ConstructionDefs

/-- The empty subspace graph $\emptyset$ on $W$. -/
def emptyGraph (K W : Type*) [DivisionRing K] [AddCommGroup W] [Module K W] :
    Set (Submodule K W) := ∅

/-- The complete subspace graph $\binom{W}{2}$ on $W$, consisting of all $2$-dimensional
$K$-subspaces of $W$. -/
def completeGraph (K W : Type*) [DivisionRing K] [AddCommGroup W] [Module K W] :
    Set (Submodule K W) := {e : Submodule K W | Module.finrank K e = 2}

end ConstructionDefs

section Constructions

variable {K W : Type*} [DivisionRing K] [AddCommGroup W] [Module K W]

theorem emptyGraph_def : emptyGraph K W = ∅ := by rfl

@[simp, grind =]
theorem mem_emptyGraph_iff (e : Submodule K W) : e ∈ emptyGraph K W ↔ False := Iff.rfl

theorem isSubspaceGraph_emptyGraph : IsSubspaceGraph (emptyGraph K W) := fun _ he ↦ he.elim

theorem adj_emptyGraph_iff {X Y : Vertex K W} : Adj (emptyGraph K W) X Y ↔ False :=
  ⟨fun h ↦ h.2, False.elim⟩

theorem simpleGraph_emptyGraph : simpleGraph (emptyGraph K W) = ⊥ := by
  ext X Y; simp [adj_emptyGraph_iff]

theorem closedNhd_emptyGraph (X : Vertex K W) : closedNhd (emptyGraph K W) X = {X} := by
  ext Y; simp [adj_emptyGraph_iff]

/-- The empty subspace graph on $W$ is $0$-regular. -/
theorem isRegular_emptyGraph : IsRegular (emptyGraph K W) 0 := by
  refine ⟨isSubspaceGraph_emptyGraph, fun X ↦ ⟨X.val, X.property, fun Y ↦ ?_⟩⟩
  rw [closedNhd_emptyGraph, Set.mem_singleton_iff, vertex_le_iff_eq]

/-- The empty set $\emptyset$ of subspaces of $W$ is a $0$-regular subspace graph. -/
theorem isRegular_empty : IsRegular (∅ : Set (Submodule K W)) 0 := isRegular_emptyGraph

theorem nhdSubspace_emptyGraph (X : Vertex K W) :
    (isRegular_emptyGraph (K := K) (W := W)).nhdSubspace X = X.val := by
  refine ((isRegular_emptyGraph (K := K) (W := W)).nhdSubspace_unique ?_).symm
  intro Y; rw [closedNhd_emptyGraph, Set.mem_singleton_iff, vertex_le_iff_eq]

theorem ncard_emptyGraph : (emptyGraph K W).ncard = 0 := Set.ncard_empty _

theorem completeGraph_def :
    completeGraph K W = {e : Submodule K W | Module.finrank K e = 2} := by rfl

@[simp, grind =]
theorem mem_completeGraph_iff (e : Submodule K W) :
    e ∈ completeGraph K W ↔ Module.finrank K e = 2 := Iff.rfl

theorem isSubspaceGraph_completeGraph : IsSubspaceGraph (completeGraph K W) := fun _ he ↦ he

theorem adj_completeGraph_iff {X Y : Vertex K W} : Adj (completeGraph K W) X Y ↔ X ≠ Y :=
  ⟨Adj.ne, fun hne ↦ ⟨hne, finrank_sup_vertex hne⟩⟩

theorem simpleGraph_completeGraph : simpleGraph (completeGraph K W) = ⊤ := by
  ext X Y; simp [adj_completeGraph_iff]

theorem closedNhd_completeGraph (X : Vertex K W) : closedNhd (completeGraph K W) X = Set.univ := by
  ext Y
  simp only [mem_closedNhd_iff, adj_completeGraph_iff, Set.mem_univ, iff_true]
  exact eq_or_ne Y X |>.imp_right Ne.symm

/-- When $W$ has positive `finrank` $v \ge 1$, the complete subspace graph on $W$ is
$(v - 1)$-regular. -/
theorem isRegular_completeGraph (hv : 1 ≤ Module.finrank K W) :
    IsRegular (completeGraph K W) (Module.finrank K W - 1) := by
  refine ⟨isSubspaceGraph_completeGraph, fun X ↦ ⟨⊤, ?_, fun Y ↦ ?_⟩⟩
  · rw [finrank_top]; omega
  · rw [closedNhd_completeGraph]; simp

theorem nhdSubspace_completeGraph (hv : 1 ≤ Module.finrank K W) (X : Vertex K W) :
    (isRegular_completeGraph (K := K) (W := W) hv).nhdSubspace X = ⊤ := by
  refine ((isRegular_completeGraph (K := K) (W := W) hv).nhdSubspace_unique ?_).symm
  intro Y; rw [closedNhd_completeGraph]; simp

/-- Over a finite division ring $K$ of cardinality $q$, the complete subspace graph on a
finite-dimensional space $W$ has $\binom{\dim_K W}{2}_q$ edges. -/
theorem ncard_completeGraph [Fintype K] [FiniteDimensional K W] :
    (completeGraph K W).ncard = qBinom (Fintype.card K) (Module.finrank K W) 2 := by
  rw [completeGraph_def, Set.ncard_ofPred, Submodule.natCard_finrank_eq (F := K) (V := W) 2,
    Nat.card_eq_fintype_card]

/-- Given a family $S$ of subspaces of $W$ and a subspace graph $F(U)$ on each $U \in S$, the
*spread union* $\bigcup_{U \in S} \iota_U(F(U))$ embeds every $F(U)$ into $W$ via `U.subtype`. -/
def spreadUnion (S : Set (Submodule K W))
    (F : ∀ U : Submodule K W, Set (Submodule K U)) : Set (Submodule K W) :=
  ⋃ U ∈ S, (Submodule.map U.subtype) '' F U

theorem spreadUnion_def (S : Set (Submodule K W))
    (F : ∀ U : Submodule K W, Set (Submodule K U)) :
    spreadUnion S F = ⋃ U ∈ S, (Submodule.map U.subtype) '' F U := by rfl

@[grind =]
theorem mem_spreadUnion_iff {S : Set (Submodule K W)}
    {F : ∀ U : Submodule K W, Set (Submodule K U)} {e : Submodule K W} :
    e ∈ spreadUnion S F ↔ ∃ U ∈ S, ∃ e' ∈ F U, e'.map U.subtype = e := by
  simp [spreadUnion]

/-- Every vertex $X$ lies in a unique member of a spread $S$. -/
theorem exists_unique_mem_spread_of_vertex {n : ℕ} {S : Set (Submodule K W)}
    (hS : Projectivization.IsSpread n S) (X : Vertex K W) :
    ∃! U : Submodule K W, U ∈ S ∧ X.val ≤ U := by
  obtain ⟨w, hw0, hspan⟩ := exists_span_singleton_eq X
  obtain ⟨U, hUS, hwU⟩ := hS.2 w hw0
  refine ⟨U, ⟨hUS, hspan ▸ Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hwU)⟩, ?_⟩
  rintro U' ⟨hU'S, hXU'⟩
  by_contra hne
  have hwU' : w ∈ U' := hXU' (hspan ▸ Submodule.mem_span_singleton_self w)
  exact hw0 (Submodule.disjoint_def.mp (hS.1.2 hU'S hUS hne) w hwU' hwU)

/-- A spread union of subspace graphs is a subspace graph. -/
theorem isSubspaceGraph_spreadUnion {S : Set (Submodule K W)}
    {F : ∀ U : Submodule K W, Set (Submodule K U)}
    (hF : ∀ U ∈ S, IsSubspaceGraph (F U)) : IsSubspaceGraph (spreadUnion S F) := by
  intro e he
  obtain ⟨U, hUS, e', he'F, rfl⟩ := mem_spreadUnion_iff.mp he
  rw [(Submodule.equivMapOfInjective U.subtype U.injective_subtype e').symm.finrank_eq]
  exact hF U hUS e' he'F

private lemma closedNhd_spreadUnion_iff_of_mem_spread {n k : ℕ} {S : Set (Submodule K W)}
    {F : ∀ U : Submodule K W, Set (Submodule K U)}
    (hS : Projectivization.IsSpread n S) (hF : ∀ U ∈ S, IsRegular (F U) k)
    {U : Submodule K W} (hUS : U ∈ S) {X : Vertex K W} (hXU : X.val ≤ U) (Y : Vertex K W) :
    Y ∈ closedNhd (spreadUnion S F) X ↔
      Y.val ≤ ((hF U hUS).nhdSubspace
        ⟨X.val.comap U.subtype,
            (Submodule.comapSubtypeEquivOfLe hXU).finrank_eq.trans X.property⟩).map
          U.subtype := by
  let X_U : Vertex K U :=
    ⟨X.val.comap U.subtype, (Submodule.comapSubtypeEquivOfLe hXU).finrank_eq.trans X.property⟩
  let P_U : Submodule K U := (hF U hUS).nhdSubspace X_U
  have hXmap : X_U.val.map U.subtype = X.val := by
    rw [Submodule.map_comap_subtype, inf_eq_right.mpr hXU]
  have huniqU : ∀ U' ∈ S, X.val ≤ U' → U' = U := fun U' hU'S hXU' ↦
    (exists_unique_mem_spread_of_vertex hS X).unique ⟨hU'S, hXU'⟩ ⟨hUS, hXU⟩
  change Y ∈ closedNhd (spreadUnion S F) X ↔ Y.val ≤ P_U.map U.subtype
  constructor
  · intro hY
    rw [mem_closedNhd_iff] at hY
    rcases hY with hYX | hadj
    · rw [hYX, ← hXmap]
      exact Submodule.map_mono ((hF U hUS).le_nhdSubspace_self X_U)
    · obtain ⟨U', hU'S, e', he'F, hmap⟩ := mem_spreadUnion_iff.mp hadj.sup_mem
      have hXU' : X.val ≤ U' := le_sup_left.trans (hmap.symm ▸ Submodule.map_subtype_le U' e')
      have hU'eq : U' = U := huniqU U' hU'S hXU'
      subst U'
      have hYU : Y.val ≤ U := le_sup_right.trans (hmap.symm ▸ Submodule.map_subtype_le U e')
      let Y_U : Vertex K U :=
        ⟨Y.val.comap U.subtype, (Submodule.comapSubtypeEquivOfLe hYU).finrank_eq.trans Y.property⟩
      have hYmap : Y_U.val.map U.subtype = Y.val := by
        rw [Submodule.map_comap_subtype, inf_eq_right.mpr hYU]
      have hneU : X_U ≠ Y_U := fun h ↦ hadj.ne (Subtype.ext (by rw [← hXmap, ← hYmap, h]))
      have hsupU : X_U.val ⊔ Y_U.val = e' := by
        have hmap_eq : (X_U.val ⊔ Y_U.val).map U.subtype = e'.map U.subtype := by
          rw [Submodule.map_sup, hXmap, hYmap, hmap]
        have hcom := congrArg (Submodule.comap U.subtype) hmap_eq
        rwa [Submodule.comap_map_eq_of_injective U.injective_subtype,
          Submodule.comap_map_eq_of_injective U.injective_subtype] at hcom
      have hYle : Y_U.val ≤ P_U :=
        ((hF U hUS).adj_iff_ne_and_le_nhdSubspace.mp ⟨hneU, hsupU ▸ he'F⟩).2
      rw [← hYmap]
      exact Submodule.map_mono hYle
  · intro hYle
    have hYU : Y.val ≤ U := hYle.trans (Submodule.map_subtype_le U P_U)
    let Y_U : Vertex K U :=
      ⟨Y.val.comap U.subtype, (Submodule.comapSubtypeEquivOfLe hYU).finrank_eq.trans Y.property⟩
    have hYmap : Y_U.val.map U.subtype = Y.val := by
      rw [Submodule.map_comap_subtype, inf_eq_right.mpr hYU]
    have hYUle : Y_U.val ≤ P_U := by
      have h := Submodule.comap_mono (f := U.subtype) hYle
      rwa [Submodule.comap_map_eq_of_injective U.injective_subtype] at h
    have hYcl : Y_U ∈ closedNhd (F U) X_U :=
      (hF U hUS).mem_closedNhd_iff_le_nhdSubspace.mpr hYUle
    rw [mem_closedNhd_iff] at hYcl ⊢
    rcases hYcl with hEq | hadjU
    · exact Or.inl (Subtype.ext (by rw [← hYmap, ← hXmap, hEq]))
    · refine Or.inr ⟨fun h ↦ hadjU.ne (Subtype.ext (congrArg (fun Z : Vertex K W ↦
        Z.val.comap U.subtype) h)), ?_⟩
      refine mem_spreadUnion_iff.mpr ⟨U, hUS, X_U.val ⊔ Y_U.val, hadjU.sup_mem, ?_⟩
      rw [Submodule.map_sup, hXmap, hYmap]

/-- If $S$ is an $n$-spread of $W$ and $F(U)$ is a $k$-regular subspace graph on each $U \in S$,
then the spread union $\bigcup_{U \in S} \iota_U(F(U))$ is a $k$-regular subspace graph on $W$. -/
theorem isRegular_spreadUnion {n k : ℕ} {S : Set (Submodule K W)}
    {F : ∀ U : Submodule K W, Set (Submodule K U)}
    (hS : Projectivization.IsSpread n S) (hF : ∀ U ∈ S, IsRegular (F U) k) :
    IsRegular (spreadUnion S F) k := by
  refine ⟨isSubspaceGraph_spreadUnion fun U hU ↦ (hF U hU).1, fun X ↦ ?_⟩
  obtain ⟨U, ⟨hUS, hXU⟩, -⟩ := exists_unique_mem_spread_of_vertex hS X
  let X_U : Vertex K U :=
    ⟨X.val.comap U.subtype, (Submodule.comapSubtypeEquivOfLe hXU).finrank_eq.trans X.property⟩
  refine ⟨((hF U hUS).nhdSubspace X_U).map U.subtype, ?_,
    closedNhd_spreadUnion_iff_of_mem_spread hS hF hUS hXU⟩
  rw [(Submodule.equivMapOfInjective U.subtype U.injective_subtype _).symm.finrank_eq]
  exact (hF U hUS).finrank_nhdSubspace X_U

/-- In a spread union of $k$-regular subspace graphs, the closed neighborhood subspace at a vertex
$X \le U \in S$ is the image under `U.subtype` of the closed neighborhood subspace of $X$ in
$F(U)$. -/
theorem nhdSubspace_spreadUnion {n k : ℕ} {S : Set (Submodule K W)}
    {F : ∀ U : Submodule K W, Set (Submodule K U)}
    (hS : Projectivization.IsSpread n S) (hF : ∀ U ∈ S, IsRegular (F U) k)
    {U : Submodule K W} (hUS : U ∈ S) {X : Vertex K W} (hXU : X.val ≤ U) :
    (isRegular_spreadUnion hS hF).nhdSubspace X =
      ((hF U hUS).nhdSubspace
        ⟨X.val.comap U.subtype,
            (Submodule.comapSubtypeEquivOfLe hXU).finrank_eq.trans X.property⟩).map
          U.subtype :=
  ((isRegular_spreadUnion hS hF).nhdSubspace_unique
    (closedNhd_spreadUnion_iff_of_mem_spread hS hF hUS hXU)).symm

/-- For any proper spread $S$ ($n < \dim_K W$) of a finite-dimensional space $W$, the underlying
simple graph of any spread union `spreadUnion S F` is disconnected. -/
theorem not_connected_spreadUnion [FiniteDimensional K W] {n : ℕ} {S : Set (Submodule K W)}
    (F : ∀ U : Submodule K W, Set (Submodule K U))
    (hS : Projectivization.IsSpread n S) (hlt : n < Module.finrank K W) :
    ¬ (simpleGraph (spreadUnion S F)).Connected := by
  intro hconn
  have : Nontrivial W := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    have h0 : Module.finrank K W = 0 := Module.finrank_zero_of_subsingleton
    omega
  obtain ⟨w₁, hw₁⟩ := exists_ne (0 : W)
  obtain ⟨U₁, hU₁S, hw₁U₁⟩ := hS.2 w₁ hw₁
  have hnot_top : ¬ (⊤ : Submodule K W) ≤ U₁ := fun htop ↦ by
    have hle := Submodule.finrank_mono htop
    rw [finrank_top, hS.1.1 U₁ hU₁S] at hle; omega
  obtain ⟨w₂, -, hw₂U₁⟩ := not_le_iff_exists_mem_notMem.mp hnot_top
  have hw₂ : w₂ ≠ 0 := fun h ↦ hw₂U₁ (h ▸ Submodule.zero_mem U₁)
  let X₁ : Vertex K W := lineVertex K hw₁
  let X₂ : Vertex K W := lineVertex K hw₂
  have hX₁U₁ : X₁.val ≤ U₁ := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hw₁U₁)
  have hstep : ∀ {X Y : Vertex K W},
      (simpleGraph (spreadUnion S F)).Adj X Y → X.val ≤ U₁ → Y.val ≤ U₁ := by
    intro X Y hadj hXU₁
    obtain ⟨U, hUS, e', -, hmap⟩ := mem_spreadUnion_iff.mp hadj.sup_mem
    have hXU : X.val ≤ U := le_sup_left.trans (hmap.symm ▸ Submodule.map_subtype_le U e')
    have hUeq : U = U₁ :=
      (exists_unique_mem_spread_of_vertex hS X).unique ⟨hUS, hXU⟩ ⟨hU₁S, hXU₁⟩
    subst hUeq
    exact le_sup_right.trans (hmap.symm ▸ Submodule.map_subtype_le U e')
  have hwalk : ∀ {X Y : Vertex K W},
      (simpleGraph (spreadUnion S F)).Walk X Y → X.val ≤ U₁ → Y.val ≤ U₁ := by
    intro X Y p
    induction p with
    | nil => exact id
    | cons hadj _ ih => exact fun hX ↦ ih (hstep hadj hX)
  obtain ⟨p⟩ := hconn X₁ X₂
  exact hw₂U₁ ((hwalk p hX₁U₁) (Submodule.mem_span_singleton_self w₂))

/-- Disconnectedness of `spreadUnion S F` in terms of `PaperLib.SubspaceGraph.IsConnected`. -/
theorem not_isConnected_spreadUnion [FiniteDimensional K W] {n : ℕ} {S : Set (Submodule K W)}
    (F : ∀ U : Submodule K W, Set (Submodule K U))
    (hS : Projectivization.IsSpread n S) (hlt : n < Module.finrank K W) :
    ¬ IsConnected (spreadUnion S F) :=
  not_connected_spreadUnion F hS hlt

end Constructions

section ProjEquiv

variable {K W₁ W₂ W₃ : Type*} [DivisionRing K]
  [AddCommGroup W₁] [Module K W₁]
  [AddCommGroup W₂] [Module K W₂]
  [AddCommGroup W₃] [Module K W₃]

private lemma map_linearEquiv_symm_map (e : W₁ ≃ₗ[K] W₂) (U : Submodule K W₁) :
    (U.map e.toLinearMap).map e.symm.toLinearMap = U := by ext x; simp

private lemma map_linearEquiv_injective (e : W₁ ≃ₗ[K] W₂) :
    Function.Injective (Submodule.map e.toLinearMap) := fun U V h ↦ by
  have h' := congrArg (Submodule.map e.symm.toLinearMap) h
  simpa [map_linearEquiv_symm_map] using h'

/-- The bijection on vertices induced by a linear equivalence $e : W_1 \simeq_K W_2$. -/
def mapVertex (e : W₁ ≃ₗ[K] W₂) : Vertex K W₁ ≃ Vertex K W₂ where
  toFun X := ⟨X.val.map e.toLinearMap, by rw [LinearEquiv.finrank_map_eq, X.property]⟩
  invFun Y := ⟨Y.val.map e.symm.toLinearMap, by rw [LinearEquiv.finrank_map_eq, Y.property]⟩
  left_inv X := Subtype.ext (by ext x; simp)
  right_inv Y := Subtype.ext (by ext y; simp)

theorem mapVertex_def (e : W₁ ≃ₗ[K] W₂) (X : Vertex K W₁) :
    mapVertex e X = ⟨X.val.map e.toLinearMap, by rw [LinearEquiv.finrank_map_eq, X.property]⟩ :=
        by rfl

@[simp, grind =]
theorem coe_mapVertex (e : W₁ ≃ₗ[K] W₂) (X : Vertex K W₁) :
    (mapVertex e X : Submodule K W₂) = X.val.map e.toLinearMap := by rfl

@[simp, grind =]
theorem coe_mapVertex_symm (e : W₁ ≃ₗ[K] W₂) (Y : Vertex K W₂) :
    ((mapVertex e).symm Y : Submodule K W₁) = Y.val.map e.symm.toLinearMap := by rfl

theorem mapVertex_refl : mapVertex (LinearEquiv.refl K W₁) = Equiv.refl (Vertex K W₁) := by
  ext X x; simp

theorem mapVertex_trans (e₁ : W₁ ≃ₗ[K] W₂) (e₂ : W₂ ≃ₗ[K] W₃) :
    mapVertex (e₁.trans e₂) = (mapVertex e₁).trans (mapVertex e₂) := by
  ext X z; simp

/-- Two subspace graphs $\mathcal{E}_1$ on $W_1$ and $\mathcal{E}_2$ on $W_2$ are *projectively
equivalent* if there exists a $K$-linear isomorphism $e : W_1 \simeq_K W_2$ carrying
$\mathcal{E}_1$ onto $\mathcal{E}_2$. -/
def ProjEquiv (E₁ : Set (Submodule K W₁)) (E₂ : Set (Submodule K W₂)) : Prop :=
  ∃ e : W₁ ≃ₗ[K] W₂, (Submodule.map e.toLinearMap) '' E₁ = E₂

@[grind =]
theorem projEquiv_iff {E₁ : Set (Submodule K W₁)} {E₂ : Set (Submodule K W₂)} :
    ProjEquiv E₁ E₂ ↔ ∃ e : W₁ ≃ₗ[K] W₂, (Submodule.map e.toLinearMap) '' E₁ = E₂ := Iff.rfl

theorem ProjEquiv.refl (E : Set (Submodule K W₁)) : ProjEquiv E E :=
  ⟨LinearEquiv.refl K W₁, by ext U; simp⟩

theorem ProjEquiv.symm {E₁ : Set (Submodule K W₁)} {E₂ : Set (Submodule K W₂)}
    (h : ProjEquiv E₁ E₂) : ProjEquiv E₂ E₁ := by
  obtain ⟨e, rfl⟩ := h
  refine ⟨e.symm, Set.ext fun U ↦ ⟨?_, fun hU ↦
    ⟨U.map e.toLinearMap, ⟨U, hU, rfl⟩, map_linearEquiv_symm_map e U⟩⟩⟩
  rintro ⟨_, ⟨V, hV, rfl⟩, rfl⟩
  simpa [map_linearEquiv_symm_map] using hV

theorem ProjEquiv.trans {E₁ : Set (Submodule K W₁)} {E₂ : Set (Submodule K W₂)}
    {E₃ : Set (Submodule K W₃)} (h₁₂ : ProjEquiv E₁ E₂) (h₂₃ : ProjEquiv E₂ E₃) :
    ProjEquiv E₁ E₃ := by
  obtain ⟨e₁, rfl⟩ := h₁₂
  obtain ⟨e₂, rfl⟩ := h₂₃
  refine ⟨e₁.trans e₂, ?_⟩
  ext U
  have hcomp : ∀ a : Submodule K W₁,
      a.map (e₁.trans e₂).toLinearMap = (a.map e₁.toLinearMap).map e₂.toLinearMap := fun a ↦ by
    ext z; simp
  simp [Set.mem_image, hcomp]

/-- A $K$-linear equivalence carrying $\mathcal{E}_1$ onto $\mathcal{E}_2$ induces an explicit
graph isomorphism $\Gamma(\mathcal{E}_1) \simeq_g \Gamma(\mathcal{E}_2)$. -/
def simpleGraphIsoOfLinearEquiv {E₁ : Set (Submodule K W₁)} {E₂ : Set (Submodule K W₂)}
    (e : W₁ ≃ₗ[K] W₂) (he : (Submodule.map e.toLinearMap) '' E₁ = E₂) :
    simpleGraph E₁ ≃g simpleGraph E₂ where
  toEquiv := mapVertex e
  map_rel_iff' := by
    intro X Y
    simp only [simpleGraph_adj, adj_iff, ne_eq, EmbeddingLike.apply_eq_iff_eq, coe_mapVertex,
      ← Submodule.map_sup, ← he, (map_linearEquiv_injective e).mem_set_image]

@[simp, grind =]
theorem simpleGraphIsoOfLinearEquiv_apply {E₁ : Set (Submodule K W₁)} {E₂ : Set (Submodule K W₂)}
    (e : W₁ ≃ₗ[K] W₂) (he : (Submodule.map e.toLinearMap) '' E₁ = E₂) (X : Vertex K W₁) :
    simpleGraphIsoOfLinearEquiv e he X = mapVertex e X := by rfl

@[simp, grind =]
theorem simpleGraphIsoOfLinearEquiv_symm_apply {E₁ : Set (Submodule K W₁)}
    {E₂ : Set (Submodule K W₂)} (e : W₁ ≃ₗ[K] W₂)
    (he : (Submodule.map e.toLinearMap) '' E₁ = E₂) (Y : Vertex K W₂) :
    (simpleGraphIsoOfLinearEquiv e he).symm Y = (mapVertex e).symm Y := by rfl

/-- Projectively equivalent subspace graphs have isomorphic underlying simple graphs. -/
theorem ProjEquiv.nonempty_simpleGraphIso {E₁ : Set (Submodule K W₁)} {E₂ : Set (Submodule K W₂)}
    (h : ProjEquiv E₁ E₂) : Nonempty (simpleGraph E₁ ≃g simpleGraph E₂) := by
  obtain ⟨e, he⟩ := h; exact ⟨simpleGraphIsoOfLinearEquiv e he⟩

/-- Projective equivalence preserves connectivity. -/
theorem ProjEquiv.isConnected_iff {E₁ : Set (Submodule K W₁)} {E₂ : Set (Submodule K W₂)}
    (h : ProjEquiv E₁ E₂) : IsConnected E₁ ↔ IsConnected E₂ := by
  obtain ⟨e, he⟩ := h; exact (simpleGraphIsoOfLinearEquiv e he).connected_iff

/-- Projective equivalence preserves edge cardinality. -/
theorem ProjEquiv.ncard_eq {E₁ : Set (Submodule K W₁)} {E₂ : Set (Submodule K W₂)}
    (h : ProjEquiv E₁ E₂) : E₁.ncard = E₂.ncard := by
  obtain ⟨e, rfl⟩ := h
  exact (Set.ncard_image_of_injective E₁ (map_linearEquiv_injective e)).symm

/-- Projective equivalence preserves the `IsSubspaceGraph` predicate. -/
theorem ProjEquiv.isSubspaceGraph_iff {E₁ : Set (Submodule K W₁)} {E₂ : Set (Submodule K W₂)}
    (h : ProjEquiv E₁ E₂) : IsSubspaceGraph E₁ ↔ IsSubspaceGraph E₂ := by
  obtain ⟨e, rfl⟩ := h
  refine ⟨?_, fun hE U hU ↦ ?_⟩
  · rintro hE _ ⟨U, hU, rfl⟩
    rw [LinearEquiv.finrank_map_eq]; exact hE U hU
  · have hdim := hE (U.map e.toLinearMap) ⟨U, hU, rfl⟩
    rwa [LinearEquiv.finrank_map_eq] at hdim

private lemma mem_closedNhd_map_iff {E₁ : Set (Submodule K W₁)} {E₂ : Set (Submodule K W₂)}
    (e : W₁ ≃ₗ[K] W₂) (he : (Submodule.map e.toLinearMap) '' E₁ = E₂)
    (X Y : Vertex K W₁) :
    mapVertex e Y ∈ closedNhd E₂ (mapVertex e X) ↔ Y ∈ closedNhd E₁ X := by
  have hadj : (simpleGraph E₂).Adj (mapVertex e X) (mapVertex e Y) ↔ (simpleGraph E₁).Adj X Y :=
    (simpleGraphIsoOfLinearEquiv e he).map_rel_iff (a := X) (b := Y)
  simp only [mem_closedNhd_iff, ← simpleGraph_adj, EmbeddingLike.apply_eq_iff_eq, hadj]

private lemma map_le_map_iff (e : W₁ ≃ₗ[K] W₂) (U V : Submodule K W₁) :
    U.map e.toLinearMap ≤ V.map e.toLinearMap ↔ U ≤ V :=
  ⟨fun h ↦ by simpa [map_linearEquiv_symm_map] using Submodule.map_mono (f := e.symm.toLinearMap) h,
    Submodule.map_mono⟩

/-- Transport of $k$-regularity along a $K$-linear equivalence carrying $\mathcal{E}_1$ onto
$\mathcal{E}_2$. -/
theorem IsRegular.map {E₁ : Set (Submodule K W₁)} {E₂ : Set (Submodule K W₂)} {k : ℕ}
    (hreg : IsRegular E₁ k) (e : W₁ ≃ₗ[K] W₂)
    (he : (Submodule.map e.toLinearMap) '' E₁ = E₂) : IsRegular E₂ k := by
  refine ⟨(ProjEquiv.isSubspaceGraph_iff ⟨e, he⟩).mp hreg.1, fun Y ↦ ?_⟩
  let X : Vertex K W₁ := (mapVertex e).symm Y
  refine ⟨(hreg.nhdSubspace X).map e.toLinearMap, ?_, fun Z ↦ ?_⟩
  · rw [LinearEquiv.finrank_map_eq, hreg.finrank_nhdSubspace X]
  · let Z₁ : Vertex K W₁ := (mapVertex e).symm Z
    have hZ : mapVertex e Z₁ = Z := (mapVertex e).apply_symm_apply Z
    have hY : mapVertex e X = Y := (mapVertex e).apply_symm_apply Y
    rw [← hZ, ← hY, mem_closedNhd_map_iff e he X Z₁, hreg.mem_closedNhd_iff_le_nhdSubspace,
      coe_mapVertex, map_le_map_iff]

/-- Transport of the closed neighborhood subspace along a $K$-linear equivalence carrying
$\mathcal{E}_1$ onto $\mathcal{E}_2$: $\Pi_{e(X)} = e(\Pi_X)$. -/
theorem IsRegular.nhdSubspace_map {E₁ : Set (Submodule K W₁)} {E₂ : Set (Submodule K W₂)} {k : ℕ}
    (hreg₁ : IsRegular E₁ k) (hreg₂ : IsRegular E₂ k) (e : W₁ ≃ₗ[K] W₂)
    (he : (Submodule.map e.toLinearMap) '' E₁ = E₂) (X : Vertex K W₁) :
    hreg₂.nhdSubspace (mapVertex e X) = (hreg₁.nhdSubspace X).map e.toLinearMap := by
  refine (hreg₂.nhdSubspace_unique ?_).symm
  intro Z
  let Z₁ : Vertex K W₁ := (mapVertex e).symm Z
  have hZ : mapVertex e Z₁ = Z := (mapVertex e).apply_symm_apply Z
  rw [← hZ, mem_closedNhd_map_iff e he X Z₁, hreg₁.mem_closedNhd_iff_le_nhdSubspace,
    coe_mapVertex, map_le_map_iff]

/-- Projective equivalence preserves $k$-regularity. -/
theorem ProjEquiv.isRegular_iff {E₁ : Set (Submodule K W₁)} {E₂ : Set (Submodule K W₂)} {k : ℕ}
    (h : ProjEquiv E₁ E₂) : IsRegular E₁ k ↔ IsRegular E₂ k :=
  ⟨fun hreg ↦ by obtain ⟨e, he⟩ := h; exact hreg.map e he,
    fun hreg ↦ by obtain ⟨e, he⟩ := h.symm; exact hreg.map e he⟩

end ProjEquiv

section Witnesses

/-- Positive regularity witness on $\mathbb{F}_2^3$: the empty subspace graph is $0$-regular. -/
theorem isRegular_emptyGraph_zmod_two_fin_three :
    IsRegular (emptyGraph (ZMod 2) (Fin 3 → ZMod 2)) 0 := isRegular_emptyGraph

/-- Positive regularity witness on $\mathbb{F}_2^3$: the complete subspace graph is $2$-regular. -/
theorem isRegular_completeGraph_zmod_two_fin_three :
    IsRegular (completeGraph (ZMod 2) (Fin 3 → ZMod 2)) 2 := by
  have hv : 1 ≤ Module.finrank (ZMod 2) (Fin 3 → ZMod 2) := by
    rw [Module.finrank_fin_fun]; decide
  simpa [Module.finrank_fin_fun] using
    isRegular_completeGraph (K := ZMod 2) (W := Fin 3 → ZMod 2) hv

/-- Concrete edge count witness on $\mathbb{F}_2^3$: the complete subspace graph has $7$ edges. -/
theorem ncard_completeGraph_zmod_two_fin_three :
    (completeGraph (ZMod 2) (Fin 3 → ZMod 2)).ncard = 7 := by
  rw [ncard_completeGraph, ZMod.card, Module.finrank_fin_fun]
  exact (qBinom_symm (2 : ℕ) (by decide : 1 ≤ 3)).trans qBinom_two_three_one

/-- Positive connectivity witness on $\mathbb{F}_2^3$: the complete subspace graph is connected. -/
theorem isConnected_completeGraph_zmod_two_fin_three :
    IsConnected (completeGraph (ZMod 2) (Fin 3 → ZMod 2)) := by
  rw [isConnected_iff, simpleGraph_completeGraph]
  have hw : (fun _ : Fin 3 ↦ (1 : ZMod 2)) ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
  exact SimpleGraph.Connected.mk SimpleGraph.preconnected_top (nonempty := ⟨lineVertex (ZMod 2) hw⟩)

/-- Negative connectivity witness on $\mathbb{F}_2^3$: the empty subspace graph is disconnected. -/
theorem not_isConnected_emptyGraph_zmod_two_fin_three :
    ¬ IsConnected (emptyGraph (ZMod 2) (Fin 3 → ZMod 2)) := by
  rw [isConnected_iff, simpleGraph_emptyGraph]
  intro hconn
  have h1 : (![(1 : ZMod 2), 0, 0] : Fin 3 → ZMod 2) ≠ 0 := by decide
  have h2 : (![(0 : ZMod 2), 1, 0] : Fin 3 → ZMod 2) ≠ 0 := by decide
  let X₁ : Vertex (ZMod 2) (Fin 3 → ZMod 2) := lineVertex (ZMod 2) h1
  let X₂ : Vertex (ZMod 2) (Fin 3 → ZMod 2) := lineVertex (ZMod 2) h2
  have hne : X₁ ≠ X₂ := fun heq ↦ by
    have hmem : (![(1 : ZMod 2), 0, 0] : Fin 3 → ZMod 2) ∈ X₂.val :=
      heq ▸ Submodule.mem_span_singleton_self _
    rw [coe_lineVertex, Submodule.mem_span_singleton] at hmem
    obtain ⟨c, hc⟩ := hmem
    have hc0 := congrFun hc 0
    simp at hc0
  have hreach := hconn X₁ X₂
  rw [SimpleGraph.reachable_bot] at hreach
  exact hne hreach

/-- Negative witness for `IsSubspaceGraph` on $\mathbb{F}_2^3$: the singleton $\{\bot\}$ is not a
subspace graph. -/
theorem not_isSubspaceGraph_singleton_bot_zmod_two_fin_three :
    ¬ IsSubspaceGraph ({(⊥ : Submodule (ZMod 2) (Fin 3 → ZMod 2))} :
      Set (Submodule (ZMod 2) (Fin 3 → ZMod 2))) := fun hE ↦ by
  have h0 : Module.finrank (ZMod 2) (⊥ : Submodule (ZMod 2) (Fin 3 → ZMod 2)) = 2 :=
    hE ⊥ (Set.mem_singleton ⊥)
  rw [finrank_bot] at h0; omega

/-- Negative witness for `ProjEquiv` on $\mathbb{F}_2^3$: the empty and complete subspace graphs
are not projectively equivalent. -/
theorem not_projEquiv_emptyGraph_completeGraph_zmod_two_fin_three :
    ¬ ProjEquiv (emptyGraph (ZMod 2) (Fin 3 → ZMod 2))
      (completeGraph (ZMod 2) (Fin 3 → ZMod 2)) := fun h ↦ by
  have hcard := h.ncard_eq
  rw [ncard_emptyGraph, ncard_completeGraph_zmod_two_fin_three] at hcard; omega

/-- Negative regularity witness on $\mathbb{F}_2^3$: there exists a $2$-dimensional subspace $e_0$
such that the single-edge subspace graph $\{e_0\}$ is not $k$-regular for any $k \in \mathbb{N}$. -/
theorem exists_isSubspaceGraph_not_isRegular_zmod_two_fin_three :
    ∃ e₀ : Submodule (ZMod 2) (Fin 3 → ZMod 2),
      IsSubspaceGraph ({e₀} : Set (Submodule (ZMod 2) (Fin 3 → ZMod 2))) ∧
        ∀ k : ℕ, ¬ IsRegular ({e₀} : Set (Submodule (ZMod 2) (Fin 3 → ZMod 2))) k := by
  let f : (Fin 3 → ZMod 2) →ₗ[ZMod 2] ZMod 2 := LinearMap.proj (2 : Fin 3)
  let e₀ : Submodule (ZMod 2) (Fin 3 → ZMod 2) := LinearMap.ker f
  have hrange : LinearMap.range f = ⊤ := LinearMap.range_eq_top.mpr fun c ↦ ⟨fun _ ↦ c, rfl⟩
  have hdim : Module.finrank (ZMod 2) e₀ = 2 := by
    have h := LinearMap.finrank_range_add_finrank_ker f
    rw [hrange, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at h
    exact Nat.add_left_cancel (n := 1) h
  refine ⟨e₀, fun e he ↦ by rw [Set.mem_singleton_iff.mp he, hdim], fun k hreg ↦ ?_⟩
  have hmul := hreg.mul_ncard_edges_eq
  rw [Set.ncard_singleton, ZMod.card, Module.finrank_fin_fun, qBinom_two_one_nat,
    qBinom_two_three_one, mul_one] at hmul
  omega

end Witnesses

end PaperLib.SubspaceGraph
