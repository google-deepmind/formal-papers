module

public import PaperLib.Algebra.Polynomial.SelfReciprocal
public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import PaperLib.Order.Monotone.UnimodalSequence
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Partition.Finpartition
public import Mathlib.Topology.MetricSpace.Bounded

import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact

/-!
# Arbors, Indexed Rooted Block Trees, Polytopes, and Chapoton's Generating Polynomial

This module develops the foundational theory of Frédéric Chapoton's arbors, indexed rooted block
trees, arbor polytopes $\mathcal{Q}_\tau \subseteq \mathbb{R}^\iota$, integer lattice points
$\mathcal{Q}_\tau \cap \mathbb{Z}^\iota$, and nonzero-coordinate generating polynomials
$h_R(\tau, X)$ on a finite ground type $\iota$ under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Nonzero-coordinate weight (`PaperLib.Combinatorics.nonzeroCount`)**: Hamming support size
   $|\{i \in \iota : x_i \neq 0\}|$ for integer tuples $x : \iota \to \mathbb{Z}$, with zero
   characterization, constant-tuple evaluation, cardinality bound, and bijection invariance.
2. **Indexed rooted block trees (`PaperLib.Combinatorics.BlockTree`,
   `PaperLib.Combinatorics.BlockTree.descendantUnion`, `PaperLib.Combinatorics.BlockTree.polytope`,
   `PaperLib.Combinatorics.BlockTree.intPoints`, `PaperLib.Combinatorics.BlockTree.latticeFinset`,
   `PaperLib.Combinatorics.BlockTree.hPoly`)**: finite vertex type `Vert` carrying a
   possibly-empty block assignment `block : Vert → Finset ι` partitioning `ι` by unique
   membership and a rooted tree `(tree, isTree, root)`, together with descendant unions,
   convexity, closedness, coordinate upper bound $x_i \le |\iota|$, compactness, boundedness,
   finiteness of integer lattice points, semiring functoriality of $h_R(B, X)$, evaluations at
   $0$ and $1$, and exact degree $|\iota|$ over characteristic-zero semirings.
3. **Star block trees (`PaperLib.Combinatorics.BlockTree.starOfBlocks`)**: star block-tree
   constructor on `Vert := Option L` centered at `none` for any finite leaf type `L` (including
   empty `L`), with explicit leaf descendant unions and reduced polytope and integer-lattice
   inequality characterizations.
4. **Strict arbors and bidirectional bridge (`PaperLib.Combinatorics.Arbor`,
   `PaperLib.Combinatorics.Arbor.toBlockTree`, `PaperLib.Combinatorics.BlockTree.toArbor`)**:
   rooted trees on the nonempty blocks of a `Finpartition` of `ι`, canonical embedding
   `Arbor.toBlockTree` and inverse `BlockTree.toArbor` (for nonempty-block trees) preserving
   `polytope`, `intPoints`, `latticeFinset`, and `hPoly`, and delegation of arbor polytope and
   generating-polynomial properties through `toBlockTree`.
5. **Chapoton's Conjecture 0.1 and `Fin 2` witnesses
   (`PaperLib.Combinatorics.Arbor.ChapotonConjecture`, `PaperLib.Combinatorics.Arbor.indiscrete`,
   `PaperLib.Combinatorics.Arbor.chainFinTwo`)**: canonical `Prop` formulation of palindromicity
   and unimodality, plus explicit `Fin 2` evaluations $1 + 4 X + X^2$ and $1 + 3 X + X^2$,
   polytope and polynomial separation, `Polynomial.IsSelfReciprocal`, and `IsUnimodalFin`.

## Main definitions

- `PaperLib.Combinatorics.nonzeroCount`: Hamming support size of an integer tuple `ι → ℤ`.
- `PaperLib.Combinatorics.BlockTree`, `PaperLib.Combinatorics.instFintypeVert`: indexed rooted
  block tree with possibly empty blocks and its `Fintype` instance on `Vert`.
- `PaperLib.Combinatorics.BlockTree.descendantUnion`, `PaperLib.Combinatorics.BlockTree.polytope`,
  `PaperLib.Combinatorics.BlockTree.intPoints`, `PaperLib.Combinatorics.BlockTree.latticeFinset`,
  `PaperLib.Combinatorics.BlockTree.hPoly`: block-tree subtree unions, real polytope, integer
  lattice points, lattice finset, and nonzero-coordinate generating polynomial.
- `PaperLib.Combinatorics.BlockTree.starOfBlocks`: star block tree on `Option L`.
- `PaperLib.Combinatorics.Arbor`, `PaperLib.Combinatorics.Arbor.descendantUnion`,
  `PaperLib.Combinatorics.Arbor.toBlockTree`, `PaperLib.Combinatorics.BlockTree.toArbor`: strict
  arbors and bidirectional bridge with `BlockTree`.
- `PaperLib.Combinatorics.Arbor.polytope`, `PaperLib.Combinatorics.Arbor.intPoints`,
  `PaperLib.Combinatorics.Arbor.latticeFinset`, `PaperLib.Combinatorics.Arbor.hPoly`: strict arbor
  polytope, integer lattice points, lattice finset, and generating polynomial.
- `PaperLib.Combinatorics.Arbor.ChapotonConjecture`: Chapoton's palindromicity and unimodality
  conjecture for `Arbor (Fin n)`.
- `PaperLib.Combinatorics.Arbor.indiscrete`, `PaperLib.Combinatorics.Arbor.chainFinTwo`: indiscrete
  and two-vertex chain separation witnesses.

## Main results

- `PaperLib.Combinatorics.BlockTree.disjoint_block`,
  `PaperLib.Combinatorics.BlockTree.biUnion_block`,
  `PaperLib.Combinatorics.BlockTree.block_injective_of_nonempty`: block-partition properties.
- `PaperLib.Combinatorics.BlockTree.convex_polytope`,
  `PaperLib.Combinatorics.BlockTree.isClosed_polytope`,
  `PaperLib.Combinatorics.BlockTree.isCompact_polytope`,
  `PaperLib.Combinatorics.BlockTree.isBounded_polytope`,
  `PaperLib.Combinatorics.BlockTree.finite_intPoints`: convexity, compactness, and lattice
  finiteness of block-tree polytopes.
- `PaperLib.Combinatorics.BlockTree.hPoly_map`, `PaperLib.Combinatorics.BlockTree.eval_zero_hPoly`,
  `PaperLib.Combinatorics.BlockTree.eval_one_hPoly`,
  `PaperLib.Combinatorics.BlockTree.natDegree_hPoly`: functoriality, evaluations, and exact degree
  `Fintype.card ι`.
- `PaperLib.Combinatorics.Arbor.toBlockTree_polytope`,
  `PaperLib.Combinatorics.Arbor.toBlockTree_intPoints`,
  `PaperLib.Combinatorics.Arbor.toBlockTree_latticeFinset`,
  `PaperLib.Combinatorics.Arbor.toBlockTree_hPoly` and
  `PaperLib.Combinatorics.BlockTree.toArbor_polytope`,
  `PaperLib.Combinatorics.BlockTree.toArbor_intPoints`,
  `PaperLib.Combinatorics.BlockTree.toArbor_latticeFinset`,
  `PaperLib.Combinatorics.BlockTree.toArbor_hPoly`: polytope and polynomial equivalence.
- `PaperLib.Combinatorics.BlockTree.mem_polytope_starOfBlocks`,
  `PaperLib.Combinatorics.BlockTree.mem_latticeFinset_starOfBlocks`: star block-tree inequality
  characterizations.
- `PaperLib.Combinatorics.Arbor.polytope_indiscrete_fin_two_ne_chainFinTwo`,
  `PaperLib.Combinatorics.Arbor.hPoly_indiscrete_fin_two_ne_chainFinTwo_nat`,
  `PaperLib.Combinatorics.Arbor.isSelfReciprocal_hPoly_indiscrete_fin_two`,
  `PaperLib.Combinatorics.Arbor.isUnimodalFin_hPoly_indiscrete_fin_two`,
  `PaperLib.Combinatorics.Arbor.isSelfReciprocal_hPoly_chainFinTwo`,
  `PaperLib.Combinatorics.Arbor.isUnimodalFin_hPoly_chainFinTwo`: `Fin 2` separation and
  Chapoton-conjecture witnesses.

## References

- F. Chapoton, "On posets and polytopes attached to arbors", *Math. Scand.* 131 (2025), no. 3,
  401–449.
- R. P. Stanley, "Two poset polytopes", *Discrete Comput. Geom.* 1 (1986), no. 1, 9–23.
- A. Postnikov, "Permutohedra, associahedra, and beyond", *Int. Math. Res. Not. IMRN* (2009),
  no. 6, 1026–1106.
- R. Müller, "On the partial order polytope of a digraph", *Math. Program.* 73 (1996), 31–49.
- R. P. Stanley, *Enumerative Combinatorics*, Vol. 1, Cambridge Stud. Adv. Math. 49, Cambridge
  Univ. Press, 1997.
- W. Bruns and J. Gubeladze, *Polytopes, Rings, and K-Theory*, Springer Monogr. Math., Springer,
  2009.
- B. Grünbaum, *Convex Polytopes*, 2nd ed., Grad. Texts in Math. 221, Springer, 2003.
* Krishna Menon, *Gamma-positivity for octopuses: a bijective proof*, arXiv:2608.13247 (2026)
  (source licensed under CC BY 4.0).

## Tags

arbor, block tree, arbor polytope, lattice polytope, Chapoton conjecture, generating polynomial
-/

public section

open Polynomial

namespace PaperLib.Combinatorics

universe u

/-! ### Nonzero-coordinate weight on integer tuples -/

section NonzeroCount

variable {ι : Type*} [Fintype ι]

/-- The number of nonzero coordinates $|\{i \in \iota : x_i \neq 0\}|$ of an integer tuple
$x : \iota \to \mathbb{Z}$ on a finite index type $\iota$. -/
@[expose] def nonzeroCount (x : ι → ℤ) : ℕ :=
  (Finset.univ.filter fun i ↦ x i ≠ 0).card

/-- Definitional expansion of `PaperLib.Combinatorics.nonzeroCount`. -/
theorem nonzeroCount_def (x : ι → ℤ) :
    nonzeroCount x = (Finset.univ.filter fun i ↦ x i ≠ 0).card := rfl

/-- The zero tuple has zero nonzero coordinates. -/
@[simp]
theorem nonzeroCount_zero : nonzeroCount (0 : ι → ℤ) = 0 := by simp [nonzeroCount]

/-- An integer tuple has zero nonzero coordinates if and only if it is the zero tuple. -/
@[simp]
theorem nonzeroCount_eq_zero_iff {x : ι → ℤ} : nonzeroCount x = 0 ↔ x = 0 := by
  simp [nonzeroCount, Finset.filter_eq_empty_iff, funext_iff]

/-- Every nonzero constant integer tuple on $\iota$ has `nonzeroCount` equal to
`Fintype.card ι`. -/
theorem nonzeroCount_const_of_ne_zero {c : ℤ} (hc : c ≠ 0) :
    nonzeroCount (fun _ : ι ↦ c) = Fintype.card ι := by simp [nonzeroCount, hc]

/-- The number of nonzero coordinates of $x : \iota \to \mathbb{Z}$ is at most
`Fintype.card ι`. -/
theorem nonzeroCount_le_card (x : ι → ℤ) : nonzeroCount x ≤ Fintype.card ι := by
  simpa [nonzeroCount] using Finset.card_filter_le (Finset.univ : Finset ι) (fun i ↦ x i ≠ 0)

/-- Reindexing an integer tuple along an equivalence preserves
`PaperLib.Combinatorics.nonzeroCount`. -/
theorem nonzeroCount_comp_equiv {κ : Type*} [Fintype κ] (e : κ ≃ ι) (x : ι → ℤ) :
    nonzeroCount (x ∘ e) = nonzeroCount x := by
  rw [nonzeroCount_def, nonzeroCount_def]
  refine Finset.card_bij (fun k _ ↦ e k) ?_ (fun _ _ _ _ h ↦ e.injective h) ?_
  · intro k hk
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] using hk
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact ⟨e.symm i, by simp [hi], e.apply_symm_apply i⟩

end NonzeroCount

/-! ### Indexed rooted block trees -/

/-- An indexed rooted block tree on a finite ground type `ι`: a finite vertex type `Vert`, a
family of (possibly empty) blocks `block : Vert → Finset ι` partitioning `ι` via unique
membership, and a rooted tree `(tree, isTree, root)` on `Vert`. -/
structure BlockTree (ι : Type u) [Fintype ι] where
  /-- The finite vertex type indexing the blocks of the tree. -/
  Vert : Type u
  /-- Finiteness instance on `Vert`. -/
  fintypeVert : Fintype Vert
  /-- The block of elements of `ι` attached to each vertex. -/
  block : Vert → Finset ι
  /-- Every ground element belongs to the block of a unique vertex. -/
  existsUnique_mem_block : ∀ i : ι, ∃! v : Vert, i ∈ block v
  /-- The underlying simple graph on `Vert`. -/
  tree : SimpleGraph Vert
  /-- Proof that `tree` is connected and acyclic. -/
  isTree : tree.IsTree
  /-- The distinguished root vertex of the block tree. -/
  root : Vert

/-- `BlockTree.Vert` inherits a `Fintype` instance from the `fintypeVert` field. -/
instance instFintypeVert {ι : Type u} [Fintype ι] (B : BlockTree ι) : Fintype B.Vert :=
  B.fintypeVert

namespace BlockTree

/-! #### Block partition properties and descendant unions -/

section Blocks

variable {ι : Type u} [Fintype ι]

/-- Distinct vertices of an indexed rooted block tree carry disjoint blocks. -/
theorem disjoint_block (B : BlockTree ι) {u v : B.Vert} (huv : u ≠ v) :
    Disjoint (B.block u) (B.block v) :=
  Finset.disjoint_left.mpr fun i hiu hiv ↦ huv ((B.existsUnique_mem_block i).unique hiu hiv)

/-- The union of `B.block v` over all vertices `v : B.Vert` covers `Finset.univ`. -/
theorem biUnion_block [DecidableEq ι] (B : BlockTree ι) :
    Finset.univ.biUnion B.block = Finset.univ := by
  ext i
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
  exact (B.existsUnique_mem_block i).exists

/-- Whenever every block of `B` is nonempty, the assignment `B.block` is injective. -/
theorem block_injective_of_nonempty (B : BlockTree ι)
    (hne : ∀ v : B.Vert, (B.block v).Nonempty) : Function.Injective B.block := by
  intro u v huv
  by_contra hne_uv
  obtain ⟨i, hi⟩ := hne u
  exact Finset.disjoint_left.mp (B.disjoint_block hne_uv) hi (huv ▸ hi)

/-- The descendant union $\mathcal{D}_B(v) \subseteq \iota$ of a vertex `v : B.Vert`: the union of
`B.block w` over all vertices `w` in the rooted sector `B.isTree.sector B.root v`. -/
noncomputable def descendantUnion (B : BlockTree ι) (v : B.Vert) : Finset ι := by
  classical
  exact (Finset.univ.filter fun w : B.Vert ↦ w ∈ B.isTree.sector B.root v).biUnion B.block

/-- Definitional characterization of `BlockTree.descendantUnion` under decidability instances. -/
theorem descendantUnion_def [DecidableEq ι] (B : BlockTree ι) (v : B.Vert)
    [DecidablePred (· ∈ B.isTree.sector B.root v)] :
    B.descendantUnion v =
      (Finset.univ.filter fun w : B.Vert ↦ w ∈ B.isTree.sector B.root v).biUnion B.block := by
  ext i
  simp only [descendantUnion, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Membership characterization for `BlockTree.descendantUnion`. -/
@[grind =]
theorem mem_descendantUnion {B : BlockTree ι} {v : B.Vert} {i : ι} :
    i ∈ B.descendantUnion v ↔ ∃ w ∈ B.isTree.sector B.root v, i ∈ B.block w := by
  classical
  simp [descendantUnion]

/-- At the root of an indexed block tree, the descendant union equals `Finset.univ`. -/
@[simp]
theorem descendantUnion_root (B : BlockTree ι) : B.descendantUnion B.root = Finset.univ := by
  ext i
  simp only [mem_descendantUnion, B.isTree.sector_root, Set.mem_univ, true_and, Finset.mem_univ,
    iff_true]
  exact (B.existsUnique_mem_block i).exists

/-- Every vertex's block is contained in its descendant union. -/
theorem subset_descendantUnion_self (B : BlockTree ι) (v : B.Vert) :
    B.block v ⊆ B.descendantUnion v := fun _ hi ↦
  mem_descendantUnion.mpr ⟨v, B.isTree.self_mem_sector B.root v, hi⟩

/-- When the sector below `v` is the singleton `{v}`, `B.descendantUnion v` equals `B.block v`. -/
theorem descendantUnion_eq_block_of_sector_eq_singleton (B : BlockTree ι) {v : B.Vert}
    (hv : B.isTree.sector B.root v = {v}) : B.descendantUnion v = B.block v := by
  ext i; simp [mem_descendantUnion, hv]

end Blocks

/-! #### Block-tree polytopes, integer lattice points, and generating polynomials -/

section PolytopeAndHPoly

variable {ι : Type u} [Fintype ι]

/-- The block-tree polytope $\mathcal{Q}_B \subseteq \mathbb{R}^\iota$ cut out by $x_i \ge 0$ and
$\sum_{i \in \mathcal{D}_B(v)} x_i \le |\mathcal{D}_B(v)|$ for all `v : B.Vert`. -/
@[expose] def polytope (B : BlockTree ι) : Set (ι → ℝ) :=
  {x : ι → ℝ | (∀ i, 0 ≤ x i) ∧
    ∀ v : B.Vert, ∑ i ∈ B.descendantUnion v, x i ≤ (B.descendantUnion v).card}

/-- Definitional expansion of `BlockTree.polytope`. -/
theorem polytope_def (B : BlockTree ι) :
    B.polytope = {x : ι → ℝ | (∀ i, 0 ≤ x i) ∧
      ∀ v : B.Vert, ∑ i ∈ B.descendantUnion v, x i ≤ (B.descendantUnion v).card} := rfl

/-- Membership characterization for `BlockTree.polytope` via coordinate nonnegativity and subtree
sum bounds. -/
@[grind =]
theorem mem_polytope {B : BlockTree ι} {x : ι → ℝ} :
    x ∈ B.polytope ↔ (∀ i, 0 ≤ x i) ∧
      ∀ v : B.Vert, ∑ i ∈ B.descendantUnion v, x i ≤ (B.descendantUnion v).card := Iff.rfl

/-- The zero vector belongs to `B.polytope`. -/
theorem zero_mem_polytope (B : BlockTree ι) : (0 : ι → ℝ) ∈ B.polytope :=
  ⟨fun _ ↦ le_rfl, fun _ ↦ by simp⟩

/-- The all-ones vector belongs to `B.polytope`. -/
theorem one_mem_polytope (B : BlockTree ι) : (fun _ : ι ↦ (1 : ℝ)) ∈ B.polytope :=
  ⟨fun _ ↦ zero_le_one, fun _ ↦ by simp⟩

/-- Every block-tree polytope is nonempty. -/
theorem polytope_nonempty (B : BlockTree ι) : B.polytope.Nonempty := ⟨0, B.zero_mem_polytope⟩

/-- Every block-tree polytope is convex in $\mathbb{R}^\iota$. -/
theorem convex_polytope (B : BlockTree ι) : Convex ℝ B.polytope := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)), fun v ↦ ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  calc a * ∑ i ∈ B.descendantUnion v, x i + b * ∑ i ∈ B.descendantUnion v, y i
      ≤ a * (B.descendantUnion v).card + b * (B.descendantUnion v).card :=
        add_le_add (mul_le_mul_of_nonneg_left (hx.2 v) ha)
          (mul_le_mul_of_nonneg_left (hy.2 v) hb)
    _ = (a + b) * (B.descendantUnion v).card := (add_mul a b _).symm
    _ = (B.descendantUnion v).card := by rw [hab, one_mul]

/-- Every block-tree polytope is closed in $\mathbb{R}^\iota$. -/
theorem isClosed_polytope (B : BlockTree ι) : IsClosed B.polytope := by
  have hsum : ∀ s : Finset ι, Continuous (fun x : ι → ℝ ↦ ∑ i ∈ s, x i) := fun s ↦ by
    classical
    induction s using Finset.induction with
    | empty => simpa using continuous_const
    | insert a t hat ih =>
      simp only [Finset.sum_insert hat]
      exact (continuous_apply a).add ih
  have heq : B.polytope =
      (⋂ i : ι, {x : ι → ℝ | 0 ≤ x i}) ∩
        ⋂ v : B.Vert,
          {x : ι → ℝ | ∑ i ∈ B.descendantUnion v, x i ≤ (B.descendantUnion v).card} := by
    ext x; simp [polytope]
  rw [heq]
  exact (isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)).inter
    (isClosed_iInter fun v ↦ isClosed_le (hsum (B.descendantUnion v)) continuous_const)

/-- Every point in `B.polytope` has all coordinates bounded above by `Fintype.card ι`. -/
theorem coord_le_card_of_mem_polytope {B : BlockTree ι} {x : ι → ℝ} (hx : x ∈ B.polytope)
    (i : ι) : x i ≤ Fintype.card ι := by
  have hroot := hx.2 B.root
  rw [descendantUnion_root, Finset.card_univ] at hroot
  exact (Finset.single_le_sum (fun j _ ↦ hx.1 j) (Finset.mem_univ i)).trans hroot

/-- Every block-tree polytope is compact in $\mathbb{R}^\iota$. -/
theorem isCompact_polytope (B : BlockTree ι) : IsCompact B.polytope := by
  have hbox : IsCompact (Set.pi Set.univ fun _ : ι ↦ Set.Icc (0 : ℝ) (Fintype.card ι)) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  exact hbox.of_isClosed_subset B.isClosed_polytope fun x hx i _ ↦
    ⟨hx.1 i, B.coord_le_card_of_mem_polytope hx i⟩

/-- Every block-tree polytope is bounded in $\mathbb{R}^\iota$. -/
theorem isBounded_polytope (B : BlockTree ι) : Bornology.IsBounded B.polytope :=
  B.isCompact_polytope.isBounded

/-- The set $\mathcal{Q}_B \cap \mathbb{Z}^\iota$ of integer lattice points in `B.polytope`. -/
@[expose] def intPoints (B : BlockTree ι) : Set (ι → ℤ) :=
  {x : ι → ℤ | (fun i ↦ (x i : ℝ)) ∈ B.polytope}

/-- Definitional expansion of `BlockTree.intPoints`. -/
theorem intPoints_def (B : BlockTree ι) :
    B.intPoints = {x : ι → ℤ | (fun i ↦ (x i : ℝ)) ∈ B.polytope} := rfl

/-- Integer inequality characterization of membership in `BlockTree.intPoints`. -/
@[grind =]
theorem mem_intPoints_iff {B : BlockTree ι} {x : ι → ℤ} :
    x ∈ B.intPoints ↔ (∀ i, 0 ≤ x i) ∧
      ∀ v : B.Vert, ∑ i ∈ B.descendantUnion v, x i ≤ (B.descendantUnion v).card := by
  simp only [intPoints, mem_polytope]
  refine and_congr (forall_congr' fun _ ↦ ?_) (forall_congr' fun _ ↦ ?_)
  · exact_mod_cast Iff.rfl
  · rw [← Int.cast_sum]; exact_mod_cast Iff.rfl

/-- Every block-tree polytope contains finitely many integer lattice points. -/
theorem finite_intPoints (B : BlockTree ι) : B.intPoints.Finite := by
  refine (Set.Finite.pi fun _ : ι ↦ Set.finite_Icc (0 : ℤ) (Fintype.card ι)).subset ?_
  intro x hx i _
  have hle : (x i : ℝ) ≤ (Fintype.card ι : ℝ) := B.coord_le_card_of_mem_polytope hx i
  exact ⟨(mem_intPoints_iff.mp hx).1 i, by exact_mod_cast hle⟩

/-- The `Finset` of integer lattice points $\mathcal{Q}_B \cap \mathbb{Z}^\iota$ of `B`. -/
noncomputable def latticeFinset (B : BlockTree ι) : Finset (ι → ℤ) :=
  B.finite_intPoints.toFinset

/-- Definitional expansion of `BlockTree.latticeFinset`. -/
theorem latticeFinset_def (B : BlockTree ι) : B.latticeFinset = B.finite_intPoints.toFinset := by
  simp only [latticeFinset]

/-- Membership characterization for `BlockTree.latticeFinset` in terms of integer subtree
inequalities. -/
@[grind =]
theorem mem_latticeFinset {B : BlockTree ι} {x : ι → ℤ} :
    x ∈ B.latticeFinset ↔ (∀ i, 0 ≤ x i) ∧
      ∀ v : B.Vert, ∑ i ∈ B.descendantUnion v, x i ≤ (B.descendantUnion v).card := by
  rw [latticeFinset, Set.Finite.mem_toFinset, mem_intPoints_iff]

/-- Coercing `B.latticeFinset` to `Set (ι → ℤ)` recovers `B.intPoints`. -/
theorem coe_latticeFinset (B : BlockTree ι) : (B.latticeFinset : Set (ι → ℤ)) = B.intPoints :=
  Set.Finite.coe_toFinset _

/-- Equivalence between `Finset` membership in `B.latticeFinset` and `Set` membership in
`B.intPoints`. -/
theorem mem_latticeFinset_iff_mem_intPoints {B : BlockTree ι} {x : ι → ℤ} :
    x ∈ B.latticeFinset ↔ x ∈ B.intPoints := Set.Finite.mem_toFinset _

/-- The zero integer tuple belongs to `B.latticeFinset`. -/
theorem zero_mem_latticeFinset (B : BlockTree ι) : (0 : ι → ℤ) ∈ B.latticeFinset :=
  mem_latticeFinset_iff_mem_intPoints.mpr <| by simp [intPoints, mem_polytope]

/-- The all-ones integer tuple belongs to `B.latticeFinset`. -/
theorem one_mem_latticeFinset (B : BlockTree ι) : (fun _ : ι ↦ (1 : ℤ)) ∈ B.latticeFinset :=
  mem_latticeFinset_iff_mem_intPoints.mpr <| by simp [intPoints, mem_polytope]

/-- The nonzero-coordinate generating polynomial
$h_R(B, X) = \sum_{x \in \mathcal{Q}_B \cap \mathbb{Z}^\iota} X^{\mathrm{nz}(x)} \in R[X]$
of an indexed rooted block tree `B` over a semiring `R`. -/
noncomputable def hPoly (R : Type*) [Semiring R] (B : BlockTree ι) : R[X] :=
  ∑ x ∈ B.latticeFinset, (X : R[X]) ^ nonzeroCount x

/-- Definitional expansion of `BlockTree.hPoly`. -/
theorem hPoly_def (R : Type*) [Semiring R] (B : BlockTree ι) :
    B.hPoly R = ∑ x ∈ B.latticeFinset, (X : R[X]) ^ nonzeroCount x := by
  simp only [hPoly]

/-- Coefficientwise mapping of `B.hPoly R` along a semiring homomorphism `f : R →+* S` gives
`B.hPoly S`. -/
theorem hPoly_map {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (B : BlockTree ι) :
    (B.hPoly R).map f = B.hPoly S := by simp [hPoly, Polynomial.map_sum]

/-- Over any semiring `R`, `B.hPoly R` is the canonical cast of `B.hPoly ℕ`. -/
theorem hPoly_eq_map_nat (R : Type*) [Semiring R] (B : BlockTree ι) :
    B.hPoly R = (B.hPoly ℕ).map (Nat.castRingHom R) := (B.hPoly_map (Nat.castRingHom R)).symm

/-- The degree-`m` coefficient of `B.hPoly R` counts lattice points in `B.latticeFinset` with
exactly `m` nonzero coordinates. -/
theorem coeff_hPoly (R : Type*) [Semiring R] (B : BlockTree ι) (m : ℕ) :
    (B.hPoly R).coeff m =
      ((B.latticeFinset.filter fun x ↦ nonzeroCount x = m).card : R) := by
  rw [hPoly_def, ← lcoeff_apply, map_sum]
  simp [coeff_X_pow, Finset.sum_boole, eq_comm]

/-- The constant coefficient of `B.hPoly R` is `1`. -/
@[simp]
theorem coeff_zero_hPoly (R : Type*) [Semiring R] (B : BlockTree ι) :
    (B.hPoly R).coeff 0 = 1 := by
  have hfilter :
      (B.latticeFinset.filter fun x ↦ nonzeroCount x = 0) = {0} := by
    ext x
    simp only [Finset.mem_filter, nonzeroCount_eq_zero_iff, Finset.mem_singleton]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ B.zero_mem_latticeFinset, h⟩⟩
  rw [B.coeff_hPoly R 0, hfilter, Finset.card_singleton, Nat.cast_one]

/-- Evaluating `B.hPoly R` at `0` yields `1`. -/
@[simp]
theorem eval_zero_hPoly (R : Type*) [Semiring R] (B : BlockTree ι) :
    (B.hPoly R).eval 0 = 1 := by
  rw [← coeff_zero_eq_eval_zero, B.coeff_zero_hPoly R]

/-- Evaluating `B.hPoly R` at `1` counts the integer lattice points of `B.polytope` in `R`. -/
@[simp]
theorem eval_one_hPoly (R : Type*) [Semiring R] (B : BlockTree ι) :
    (B.hPoly R).eval 1 = (B.latticeFinset.card : R) := by
  let ev1 : R[X] →+ R :=
    { toFun := eval (1 : R)
      map_zero' := eval_zero
      map_add' := fun _ _ ↦ eval_add }
  change ev1 (B.hPoly R) = (B.latticeFinset.card : R)
  rw [hPoly_def, map_sum]
  simp [ev1, eval_X_pow]

/-- Every coefficient of `B.hPoly R` strictly above `Fintype.card ι` vanishes. -/
theorem coeff_gt_card_hPoly (R : Type*) [Semiring R] (B : BlockTree ι) {m : ℕ}
    (hm : Fintype.card ι < m) : (B.hPoly R).coeff m = 0 := by
  rw [B.coeff_hPoly R m]
  have hempty : (B.latticeFinset.filter fun x ↦ nonzeroCount x = m) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro x _ hnz
    exact absurd (hnz ▸ nonzeroCount_le_card x) (not_le_of_gt hm)
  simp [hempty]

/-- The degree of `B.hPoly R` is at most `Fintype.card ι`. -/
theorem natDegree_hPoly_le (R : Type*) [Semiring R] (B : BlockTree ι) :
    (B.hPoly R).natDegree ≤ Fintype.card ι :=
  natDegree_le_iff_coeff_eq_zero.mpr fun _ hm ↦ B.coeff_gt_card_hPoly R hm

/-- Over `ℕ`, the degree-`Fintype.card ι` coefficient of `B.hPoly ℕ` is at least `1`. -/
theorem one_le_coeff_card_hPoly_nat (B : BlockTree ι) :
    1 ≤ (B.hPoly ℕ).coeff (Fintype.card ι) := by
  rw [B.coeff_hPoly ℕ (Fintype.card ι), Nat.cast_id]
  exact Finset.card_pos.mpr ⟨fun _ : ι ↦ 1, Finset.mem_filter.mpr
    ⟨B.one_mem_latticeFinset, nonzeroCount_const_of_ne_zero one_ne_zero⟩⟩

/-- Over any characteristic-zero semiring `R`, the degree-`Fintype.card ι` coefficient of
`B.hPoly R` is nonzero. -/
theorem coeff_card_hPoly_ne_zero (R : Type*) [Semiring R] [CharZero R] (B : BlockTree ι) :
    (B.hPoly R).coeff (Fintype.card ι) ≠ 0 := by
  rw [B.hPoly_eq_map_nat R, coeff_map, Nat.coe_castRingHom]
  exact Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp B.one_le_coeff_card_hPoly_nat)

/-- Over any characteristic-zero semiring `R`, `B.hPoly R` has exact degree `Fintype.card ι`. -/
theorem natDegree_hPoly (R : Type*) [Semiring R] [CharZero R] (B : BlockTree ι) :
    (B.hPoly R).natDegree = Fintype.card ι :=
  le_antisymm (B.natDegree_hPoly_le R)
    (Polynomial.le_natDegree_of_ne_zero (B.coeff_card_hPoly_ne_zero R))

end PolytopeAndHPoly

/-! #### Star block trees -/

section StarOfBlocks

/-- Star `BlockTree` constructor on `Vert := Option L` with root `none` carrying `rootBlock` and
leaves `some l` (`l : L`) carrying `leafBlock l`, valid for any finite leaf type `L` (including
empty `L`) and possibly empty blocks. -/
@[expose] def starOfBlocks {ι L : Type u} [Fintype ι] [Fintype L] (rootBlock : Finset ι)
    (leafBlock : L → Finset ι)
    (hpart : ∀ i : ι, ∃! v : Option L, i ∈ Option.elim v rootBlock leafBlock) :
    BlockTree ι :=
  let G : SimpleGraph (Option L) :=
    { Adj := fun a b ↦ (a = none ∧ b ≠ none) ∨ (b = none ∧ a ≠ none)
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun _ h ↦ h.elim (fun h1 ↦ h1.2 h1.1) (fun h2 ↦ h2.2 h2.1)⟩ }
  { Vert := Option L
    fintypeVert := inferInstance
    block := fun v ↦ Option.elim v rootBlock leafBlock
    existsUnique_mem_block := hpart
    tree := G
    isTree := by
      have heq : G = SimpleGraph.starGraph (none : Option L) := by
        ext a b
        simp only [G, SimpleGraph.starGraph_adj]
        constructor
        · rintro (⟨rfl, hb⟩ | ⟨rfl, ha⟩)
          · exact ⟨hb.symm, Or.inl rfl⟩
          · exact ⟨ha, Or.inr rfl⟩
        · rintro ⟨hne, rfl | rfl⟩
          · exact Or.inl ⟨rfl, hne.symm⟩
          · exact Or.inr ⟨rfl, hne⟩
      rw [heq]
      exact SimpleGraph.isTree_starGraph none
    root := none }

/-- At the root `none`, the descendant union of `starOfBlocks` covers `Finset.univ`. -/
@[simp]
theorem descendantUnion_starOfBlocks_none {ι L : Type u} [Fintype ι] [Fintype L]
    (rootBlock : Finset ι) (leafBlock : L → Finset ι)
    (hpart : ∀ i : ι, ∃! v : Option L, i ∈ Option.elim v rootBlock leafBlock) :
    (starOfBlocks rootBlock leafBlock hpart).descendantUnion (none : Option L) = Finset.univ :=
  (starOfBlocks rootBlock leafBlock hpart).descendantUnion_root

private lemma sector_starOption_some {L : Type u}
    {G : SimpleGraph (Option L)} (hT : G.IsTree)
    (hadj_none : ∀ m : L, G.Adj none (some m)) (l : L) :
    hT.sector none (some l) = {some l} := by
  ext w
  rw [SimpleGraph.IsTree.mem_sector_iff, SimpleGraph.IsTree.isAncestor_def, Set.mem_singleton_iff]
  cases w with
  | none =>
    rw [hT.uniquePath_self]
    simp
  | some m =>
    have hp : (SimpleGraph.Walk.cons (hadj_none m) .nil).IsPath :=
      SimpleGraph.Walk.IsPath.cons .nil (by simp)
    rw [← hT.uniquePath_eq_of_isPath hp]
    simp [eq_comm]

/-- At every leaf `some l`, the descendant union of `starOfBlocks` equals `leafBlock l`. -/
@[simp]
theorem descendantUnion_starOfBlocks_some {ι L : Type u} [Fintype ι] [Fintype L]
    (rootBlock : Finset ι) (leafBlock : L → Finset ι)
    (hpart : ∀ i : ι, ∃! v : Option L, i ∈ Option.elim v rootBlock leafBlock) (l : L) :
    (starOfBlocks rootBlock leafBlock hpart).descendantUnion (some l : Option L) = leafBlock l :=
  (starOfBlocks rootBlock leafBlock hpart).descendantUnion_eq_block_of_sector_eq_singleton <|
    sector_starOption_some _ (fun m ↦ Or.inl ⟨rfl, Option.some_ne_none m⟩) l

/-- Membership in `(starOfBlocks rootBlock leafBlock hpart).polytope` reduces to coordinate
nonnegativity, the global sum bound $\sum_i x_i \le |\iota|$, and the leaf sum bounds
$\sum_{i \in \mathrm{leafBlock } l} x_i \le |\text{leafBlock } l|$ for each `l : L`. -/
theorem mem_polytope_starOfBlocks {ι L : Type u} [Fintype ι] [Fintype L]
    (rootBlock : Finset ι) (leafBlock : L → Finset ι)
    (hpart : ∀ i : ι, ∃! v : Option L, i ∈ Option.elim v rootBlock leafBlock) {x : ι → ℝ} :
    x ∈ (starOfBlocks rootBlock leafBlock hpart).polytope ↔
      (∀ i, 0 ≤ x i) ∧ (∑ i, x i ≤ Fintype.card ι) ∧
        ∀ l : L, ∑ i ∈ leafBlock l, x i ≤ (leafBlock l).card := by
  rw [mem_polytope]
  refine and_congr_right' ?_
  change (∀ v : Option L,
      ∑ i ∈ (starOfBlocks rootBlock leafBlock hpart).descendantUnion v, x i ≤
        ((starOfBlocks rootBlock leafBlock hpart).descendantUnion v).card) ↔ _
  rw [Option.forall, descendantUnion_starOfBlocks_none, Finset.card_univ]
  exact and_congr_right' <| forall_congr' fun l ↦ by rw [descendantUnion_starOfBlocks_some]

/-- Membership in `(starOfBlocks rootBlock leafBlock hpart).latticeFinset` reduces to integer
nonnegativity, the global sum bound $\sum_i x_i \le |\iota|$, and the leaf sum bounds
$\sum_{i \in \mathrm{leafBlock } l} x_i \le |\text{leafBlock } l|$ in $\mathbb{Z}$ for each
`l : L`. -/
theorem mem_latticeFinset_starOfBlocks {ι L : Type u} [Fintype ι] [Fintype L]
    (rootBlock : Finset ι) (leafBlock : L → Finset ι)
    (hpart : ∀ i : ι, ∃! v : Option L, i ∈ Option.elim v rootBlock leafBlock) {x : ι → ℤ} :
    x ∈ (starOfBlocks rootBlock leafBlock hpart).latticeFinset ↔
      (∀ i, 0 ≤ x i) ∧ (∑ i, x i ≤ Fintype.card ι) ∧
        ∀ l : L, ∑ i ∈ leafBlock l, x i ≤ (leafBlock l).card := by
  rw [mem_latticeFinset]
  refine and_congr_right' ?_
  change (∀ v : Option L,
      ∑ i ∈ (starOfBlocks rootBlock leafBlock hpart).descendantUnion v, x i ≤
        ((starOfBlocks rootBlock leafBlock hpart).descendantUnion v).card) ↔ _
  rw [Option.forall, descendantUnion_starOfBlocks_none, Finset.card_univ]
  exact and_congr_right' <| forall_congr' fun l ↦ by rw [descendantUnion_starOfBlocks_some]

end StarOfBlocks

end BlockTree

/-! ### Strict arbors, block-tree delegation, and Chapoton's conjecture -/

/-- An *arbor* on a finite ground type `ι` (Chapoton, *Math. Scand.* 131 (2025), 401--449): a
finite set partition `partition` of `Finset.univ : Finset ι` into nonempty blocks, equipped with a
simple graph `tree` on `partition.parts`, a proof `isTree` that `tree` is a tree, and a chosen
root block `root : partition.parts`. -/
structure Arbor (ι : Type u) [Fintype ι] [DecidableEq ι] where
  /-- The underlying set partition of `ι` into nonempty blocks. -/
  partition : Finpartition (Finset.univ : Finset ι)
  /-- The underlying simple graph on the blocks of `partition`. -/
  tree : SimpleGraph partition.parts
  /-- Proof that `tree` is connected and acyclic. -/
  isTree : tree.IsTree
  /-- The distinguished root block of the arbor. -/
  root : partition.parts

namespace Arbor

section DescendantUnion

variable {ι : Type u} [Fintype ι] [DecidableEq ι]

/-- Any ground type carrying an arbor is nonempty because the root block is nonempty. -/
theorem nonempty_index (τ : Arbor ι) : Nonempty ι :=
  ⟨(τ.partition.nonempty_of_mem_parts τ.root.property).choose⟩

/-- The ground type of any arbor has positive cardinality. -/
theorem card_pos (τ : Arbor ι) : 0 < Fintype.card ι := @Fintype.card_pos ι _ τ.nonempty_index

/-- The descendant union $\mathcal{D}_\tau(v) \subseteq \iota$ of a vertex `v` in an arbor `τ`:
the union of all blocks `w.1` over vertices `w` in the rooted sector
`τ.isTree.sector τ.root v`. -/
noncomputable def descendantUnion (τ : Arbor ι) (v : τ.partition.parts) : Finset ι := by
  classical
  exact (Finset.univ.filter fun w : τ.partition.parts ↦ w ∈ τ.isTree.sector τ.root v).biUnion
    Subtype.val

/-- Definitional characterization of `Arbor.descendantUnion` under a decidability predicate on
sector membership. -/
theorem descendantUnion_def (τ : Arbor ι) (v : τ.partition.parts)
    [DecidablePred (· ∈ τ.isTree.sector τ.root v)] :
    τ.descendantUnion v =
      (Finset.univ.filter fun w : τ.partition.parts ↦ w ∈ τ.isTree.sector τ.root v).biUnion
        Subtype.val := by
  ext i
  simp only [descendantUnion, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Membership characterization for `Arbor.descendantUnion`: an element `i : ι` lies in
`τ.descendantUnion v` if and only if it belongs to some block `w` in the sector below `v`. -/
@[grind =]
theorem mem_descendantUnion {τ : Arbor ι} {v : τ.partition.parts} {i : ι} :
    i ∈ τ.descendantUnion v ↔ ∃ w ∈ τ.isTree.sector τ.root v, i ∈ w.val := by
  classical
  simp [descendantUnion]

/-- At the root of an arbor, the descendant union covers the entire ground set `Finset.univ`. -/
@[simp]
theorem descendantUnion_root (τ : Arbor ι) : τ.descendantUnion τ.root = Finset.univ := by
  ext i
  simp only [mem_descendantUnion, τ.isTree.sector_root, Set.mem_univ, true_and, Finset.mem_univ,
    iff_true]
  obtain ⟨t, ht, hit⟩ := τ.partition.exists_mem (Finset.mem_univ i)
  exact ⟨⟨t, ht⟩, hit⟩

/-- Every block `v.1` is contained in its own descendant union `τ.descendantUnion v`. -/
theorem subset_descendantUnion_self (τ : Arbor ι) (v : τ.partition.parts) :
    v.val ⊆ τ.descendantUnion v := fun _ hi ↦
  mem_descendantUnion.mpr ⟨v, τ.isTree.self_mem_sector τ.root v, hi⟩

/-- Every descendant union in a strict arbor is nonempty. -/
theorem nonempty_descendantUnion (τ : Arbor ι) (v : τ.partition.parts) :
    (τ.descendantUnion v).Nonempty :=
  (τ.partition.nonempty_of_mem_parts v.property).mono (τ.subset_descendantUnion_self v)

/-- When the sector below `v` consists solely of `v` (for instance at a non-root leaf), the
descendant union equals the block `v.1`. -/
theorem descendantUnion_eq_val_of_sector_eq_singleton (τ : Arbor ι) {v : τ.partition.parts}
    (hv : τ.isTree.sector τ.root v = {v}) : τ.descendantUnion v = v.val := by
  ext i; simp [mem_descendantUnion, hv]

end DescendantUnion

section ToBlockTree

variable {ι : Type u} [Fintype ι] [DecidableEq ι]

/-- Canonical embedding of a strict arbor `τ : Arbor ι` as an indexed rooted block tree on
`Vert := τ.partition.parts`. -/
@[expose] def toBlockTree (τ : Arbor ι) : BlockTree ι where
  Vert := τ.partition.parts
  fintypeVert := inferInstance
  block v := v.val
  existsUnique_mem_block i := by
    obtain ⟨t, ⟨ht, hit⟩, huniq⟩ := τ.partition.existsUnique_mem (Finset.mem_univ i)
    exact ⟨⟨t, ht⟩, hit, fun v hv ↦ Subtype.ext (huniq v.val ⟨v.property, hv⟩)⟩
  tree := τ.tree
  isTree := τ.isTree
  root := τ.root

/-- `Arbor.toBlockTree` preserves descendant unions at every vertex `v : τ.partition.parts`. -/
@[simp]
theorem toBlockTree_descendantUnion (τ : Arbor ι) (v : τ.partition.parts) :
    τ.toBlockTree.descendantUnion v = τ.descendantUnion v := by
  ext i
  simp [toBlockTree, BlockTree.mem_descendantUnion, Arbor.mem_descendantUnion]

end ToBlockTree

section PolytopeAndHPoly

variable {ι : Type u} [Fintype ι] [DecidableEq ι]

/-- The arbor polytope $\mathcal{Q}_\tau \subseteq \mathbb{R}^\iota$ attached to `τ : Arbor ι`,
cut out by $x_i \ge 0$ for all $i \in \iota$ and
$\sum_{i \in \mathcal{D}_\tau(v)} x_i \le |\mathcal{D}_\tau(v)|$ for all vertices $v$ of `τ`. -/
@[expose] def polytope (τ : Arbor ι) : Set (ι → ℝ) :=
  {x : ι → ℝ | (∀ i, 0 ≤ x i) ∧
    ∀ v : τ.partition.parts, ∑ i ∈ τ.descendantUnion v, x i ≤ (τ.descendantUnion v).card}

/-- Definitional expansion of `Arbor.polytope`. -/
theorem polytope_def (τ : Arbor ι) :
    τ.polytope = {x : ι → ℝ | (∀ i, 0 ≤ x i) ∧
      ∀ v : τ.partition.parts, ∑ i ∈ τ.descendantUnion v, x i ≤ (τ.descendantUnion v).card} := rfl

/-- Membership characterization for `Arbor.polytope` via coordinate nonnegativity and subtree sum
bounds. -/
@[grind =]
theorem mem_polytope {τ : Arbor ι} {x : ι → ℝ} :
    x ∈ τ.polytope ↔ (∀ i, 0 ≤ x i) ∧
      ∀ v : τ.partition.parts, ∑ i ∈ τ.descendantUnion v, x i ≤ (τ.descendantUnion v).card :=
  Iff.rfl

/-- `Arbor.toBlockTree` preserves the real polytope $\mathcal{Q}_\tau$. -/
@[simp]
theorem toBlockTree_polytope (τ : Arbor ι) : τ.toBlockTree.polytope = τ.polytope := by
  ext x
  rw [BlockTree.mem_polytope, Arbor.mem_polytope]
  refine and_congr_right' ?_
  change (∀ v : τ.partition.parts,
      ∑ i ∈ τ.toBlockTree.descendantUnion v, x i ≤ (τ.toBlockTree.descendantUnion v).card) ↔ _
  simp [toBlockTree_descendantUnion]

/-- The zero vector belongs to every arbor polytope. -/
theorem zero_mem_polytope (τ : Arbor ι) : (0 : ι → ℝ) ∈ τ.polytope := by
  rw [← toBlockTree_polytope]
  exact τ.toBlockTree.zero_mem_polytope

/-- The all-ones vector belongs to every arbor polytope. -/
theorem one_mem_polytope (τ : Arbor ι) : (fun _ : ι ↦ (1 : ℝ)) ∈ τ.polytope := by
  rw [← toBlockTree_polytope]
  exact τ.toBlockTree.one_mem_polytope

/-- Every arbor polytope is nonempty. -/
theorem polytope_nonempty (τ : Arbor ι) : τ.polytope.Nonempty :=
  ⟨0, τ.zero_mem_polytope⟩

/-- Every arbor polytope is a convex subset of $\mathbb{R}^\iota$. -/
theorem convex_polytope (τ : Arbor ι) : Convex ℝ τ.polytope := by
  rw [← toBlockTree_polytope]
  exact τ.toBlockTree.convex_polytope

/-- Every arbor polytope is closed in $\mathbb{R}^\iota$. -/
theorem isClosed_polytope (τ : Arbor ι) : IsClosed τ.polytope := by
  rw [← toBlockTree_polytope]
  exact τ.toBlockTree.isClosed_polytope

/-- Every point in `τ.polytope` has all coordinates bounded above by `Fintype.card ι`. -/
theorem coord_le_card_of_mem_polytope {τ : Arbor ι} {x : ι → ℝ} (hx : x ∈ τ.polytope) (i : ι) :
    x i ≤ Fintype.card ι := by
  rw [← toBlockTree_polytope] at hx
  exact τ.toBlockTree.coord_le_card_of_mem_polytope hx i

/-- Every arbor polytope is compact in $\mathbb{R}^\iota$. -/
theorem isCompact_polytope (τ : Arbor ι) : IsCompact τ.polytope := by
  rw [← toBlockTree_polytope]
  exact τ.toBlockTree.isCompact_polytope

/-- Every arbor polytope is bounded in $\mathbb{R}^\iota$. -/
theorem isBounded_polytope (τ : Arbor ι) : Bornology.IsBounded τ.polytope := by
  rw [← toBlockTree_polytope]
  exact τ.toBlockTree.isBounded_polytope

/-- The set $\mathcal{Q}_\tau \cap \mathbb{Z}^\iota$ of integer lattice points in `τ.polytope`. -/
@[expose] def intPoints (τ : Arbor ι) : Set (ι → ℤ) :=
  {x : ι → ℤ | (fun i ↦ (x i : ℝ)) ∈ τ.polytope}

/-- Definitional expansion of `Arbor.intPoints`. -/
theorem intPoints_def (τ : Arbor ι) :
    τ.intPoints = {x : ι → ℤ | (fun i ↦ (x i : ℝ)) ∈ τ.polytope} := rfl

/-- `Arbor.toBlockTree` preserves the set of integer lattice points. -/
@[simp]
theorem toBlockTree_intPoints (τ : Arbor ι) : τ.toBlockTree.intPoints = τ.intPoints := by
  rw [BlockTree.intPoints_def, Arbor.intPoints_def, toBlockTree_polytope]

/-- Integer inequality characterization of membership in `Arbor.intPoints`. -/
@[grind =]
theorem mem_intPoints_iff {τ : Arbor ι} {x : ι → ℤ} :
    x ∈ τ.intPoints ↔ (∀ i, 0 ≤ x i) ∧
      ∀ v : τ.partition.parts, ∑ i ∈ τ.descendantUnion v, x i ≤ (τ.descendantUnion v).card := by
  rw [← toBlockTree_intPoints, BlockTree.mem_intPoints_iff]
  change (∀ i, 0 ≤ x i) ∧
      (∀ v : τ.partition.parts,
        ∑ i ∈ τ.toBlockTree.descendantUnion v, x i ≤ (τ.toBlockTree.descendantUnion v).card) ↔ _
  simp only [toBlockTree_descendantUnion]

/-- Every arbor polytope contains finitely many integer lattice points. -/
theorem finite_intPoints (τ : Arbor ι) : τ.intPoints.Finite := by
  rw [← toBlockTree_intPoints]
  exact τ.toBlockTree.finite_intPoints

/-- The `Finset` of integer lattice points $\mathcal{Q}_\tau \cap \mathbb{Z}^\iota$ of `τ`. -/
noncomputable def latticeFinset (τ : Arbor ι) : Finset (ι → ℤ) :=
  τ.finite_intPoints.toFinset

/-- Definitional expansion of `Arbor.latticeFinset`. -/
theorem latticeFinset_def (τ : Arbor ι) : τ.latticeFinset = τ.finite_intPoints.toFinset := by
  simp only [latticeFinset]

/-- `Arbor.toBlockTree` preserves the `Finset` of integer lattice points. -/
@[simp]
theorem toBlockTree_latticeFinset (τ : Arbor ι) :
    τ.toBlockTree.latticeFinset = τ.latticeFinset := by
  ext x
  rw [BlockTree.mem_latticeFinset, latticeFinset, Set.Finite.mem_toFinset]
  change (∀ i, 0 ≤ x i) ∧
      (∀ v : τ.partition.parts,
        ∑ i ∈ τ.toBlockTree.descendantUnion v, x i ≤ (τ.toBlockTree.descendantUnion v).card) ↔
      x ∈ τ.intPoints
  simp only [toBlockTree_descendantUnion]
  exact mem_intPoints_iff.symm

/-- Membership characterization for `Arbor.latticeFinset` directly in terms of integer subtree
inequalities. -/
@[grind =]
theorem mem_latticeFinset {τ : Arbor ι} {x : ι → ℤ} :
    x ∈ τ.latticeFinset ↔ (∀ i, 0 ≤ x i) ∧
      ∀ v : τ.partition.parts, ∑ i ∈ τ.descendantUnion v, x i ≤ (τ.descendantUnion v).card := by
  rw [latticeFinset, Set.Finite.mem_toFinset, mem_intPoints_iff]

/-- Coercing `τ.latticeFinset` to `Set (ι → ℤ)` recovers `τ.intPoints`. -/
theorem coe_latticeFinset (τ : Arbor ι) : (τ.latticeFinset : Set (ι → ℤ)) = τ.intPoints :=
  Set.Finite.coe_toFinset _

/-- Equivalence between `Finset` membership in `τ.latticeFinset` and `Set` membership in
`τ.intPoints`. -/
theorem mem_latticeFinset_iff_mem_intPoints {τ : Arbor ι} {x : ι → ℤ} :
    x ∈ τ.latticeFinset ↔ x ∈ τ.intPoints := Set.Finite.mem_toFinset _

/-- The zero integer tuple belongs to `τ.latticeFinset`. -/
theorem zero_mem_latticeFinset (τ : Arbor ι) : (0 : ι → ℤ) ∈ τ.latticeFinset := by
  rw [← toBlockTree_latticeFinset]
  exact τ.toBlockTree.zero_mem_latticeFinset

/-- The all-ones integer tuple belongs to `τ.latticeFinset`. -/
theorem one_mem_latticeFinset (τ : Arbor ι) : (fun _ : ι ↦ (1 : ℤ)) ∈ τ.latticeFinset := by
  rw [← toBlockTree_latticeFinset]
  exact τ.toBlockTree.one_mem_latticeFinset

/-- Chapoton's nonzero-coordinate generating polynomial
$h_R(\tau, X) = \sum_{x \in \mathcal{Q}_\tau \cap \mathbb{Z}^\iota} X^{\mathrm{nz}(x)} \in R[X]$
of an arbor `τ` over a semiring `R`. -/
noncomputable def hPoly (R : Type*) [Semiring R] (τ : Arbor ι) : R[X] :=
  ∑ x ∈ τ.latticeFinset, (X : R[X]) ^ nonzeroCount x

/-- Definitional expansion of `Arbor.hPoly`. -/
theorem hPoly_def (R : Type*) [Semiring R] (τ : Arbor ι) :
    τ.hPoly R = ∑ x ∈ τ.latticeFinset, (X : R[X]) ^ nonzeroCount x := by
  simp only [hPoly]

/-- `Arbor.toBlockTree` preserves Chapoton's generating polynomial `hPoly`. -/
@[simp]
theorem toBlockTree_hPoly (R : Type*) [Semiring R] (τ : Arbor ι) :
    τ.toBlockTree.hPoly R = τ.hPoly R := by
  rw [BlockTree.hPoly_def, Arbor.hPoly_def, toBlockTree_latticeFinset]

/-- Coefficientwise mapping of `τ.hPoly R` along any semiring homomorphism `f : R →+* S` gives
`τ.hPoly S`. -/
theorem hPoly_map {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (τ : Arbor ι) :
    (τ.hPoly R).map f = τ.hPoly S := by
  rw [← toBlockTree_hPoly R τ, ← toBlockTree_hPoly S τ]
  exact τ.toBlockTree.hPoly_map f

/-- Over any semiring `R`, `τ.hPoly R` is the canonical cast of `τ.hPoly ℕ`. -/
theorem hPoly_eq_map_nat (R : Type*) [Semiring R] (τ : Arbor ι) :
    τ.hPoly R = (τ.hPoly ℕ).map (Nat.castRingHom R) := by
  rw [← toBlockTree_hPoly R τ, ← toBlockTree_hPoly ℕ τ]
  exact τ.toBlockTree.hPoly_eq_map_nat R

/-- The degree-`m` coefficient of `τ.hPoly R` counts lattice points in `τ.latticeFinset` with
exactly `m` nonzero coordinates. -/
theorem coeff_hPoly (R : Type*) [Semiring R] (τ : Arbor ι) (m : ℕ) :
    (τ.hPoly R).coeff m = ((τ.latticeFinset.filter fun x ↦ nonzeroCount x = m).card : R) := by
  rw [← toBlockTree_hPoly R τ, ← toBlockTree_latticeFinset τ]
  exact τ.toBlockTree.coeff_hPoly R m

/-- The constant coefficient of `τ.hPoly R` is `1`, contributed uniquely by the zero vector. -/
@[simp]
theorem coeff_zero_hPoly (R : Type*) [Semiring R] (τ : Arbor ι) : (τ.hPoly R).coeff 0 = 1 := by
  rw [← toBlockTree_hPoly R τ]
  exact τ.toBlockTree.coeff_zero_hPoly R

/-- Evaluating `τ.hPoly R` at `0` yields `1`. -/
@[simp]
theorem eval_zero_hPoly (R : Type*) [Semiring R] (τ : Arbor ι) :
    (τ.hPoly R).eval 0 = 1 := by
  rw [← toBlockTree_hPoly R τ]
  exact τ.toBlockTree.eval_zero_hPoly R

/-- Evaluating `τ.hPoly R` at `1` counts the integer lattice points of `τ.polytope` in `R`. -/
@[simp]
theorem eval_one_hPoly (R : Type*) [Semiring R] (τ : Arbor ι) :
    (τ.hPoly R).eval 1 = (τ.latticeFinset.card : R) := by
  rw [← toBlockTree_hPoly R τ, ← toBlockTree_latticeFinset τ]
  exact τ.toBlockTree.eval_one_hPoly R

/-- Every coefficient of `τ.hPoly R` strictly above `Fintype.card ι` vanishes. -/
theorem coeff_gt_card_hPoly (R : Type*) [Semiring R] (τ : Arbor ι) {m : ℕ}
    (hm : Fintype.card ι < m) : (τ.hPoly R).coeff m = 0 := by
  rw [← toBlockTree_hPoly R τ]
  exact τ.toBlockTree.coeff_gt_card_hPoly R hm

/-- The degree of `τ.hPoly R` is at most `Fintype.card ι`. -/
theorem natDegree_hPoly_le (R : Type*) [Semiring R] (τ : Arbor ι) :
    (τ.hPoly R).natDegree ≤ Fintype.card ι := by
  rw [← toBlockTree_hPoly R τ]
  exact τ.toBlockTree.natDegree_hPoly_le R

/-- Over `ℕ`, the top coefficient `[X ^ Fintype.card ι] (τ.hPoly ℕ)` is at least `1`, witnessed by
the all-ones lattice point. -/
theorem one_le_coeff_card_hPoly_nat (τ : Arbor ι) :
    1 ≤ (τ.hPoly ℕ).coeff (Fintype.card ι) := by
  rw [← toBlockTree_hPoly ℕ τ]
  exact τ.toBlockTree.one_le_coeff_card_hPoly_nat

/-- Over any characteristic-zero semiring `R`, the degree-`Fintype.card ι` coefficient of
`τ.hPoly R` is nonzero. -/
theorem coeff_card_hPoly_ne_zero (R : Type*) [Semiring R] [CharZero R] (τ : Arbor ι) :
    (τ.hPoly R).coeff (Fintype.card ι) ≠ 0 := by
  rw [← toBlockTree_hPoly R τ]
  exact τ.toBlockTree.coeff_card_hPoly_ne_zero R

/-- Over any characteristic-zero semiring `R`, `τ.hPoly R` has exact degree `Fintype.card ι`. -/
theorem natDegree_hPoly (R : Type*) [Semiring R] [CharZero R] (τ : Arbor ι) :
    (τ.hPoly R).natDegree = Fintype.card ι := by
  rw [← toBlockTree_hPoly R τ]
  exact τ.toBlockTree.natDegree_hPoly R

/-- **Chapoton's Conjecture 0.1** (F. Chapoton, "On posets and polytopes attached to arbors",
*Math. Scand.* 131 (2025), no. 3, 401--449, Conjecture 0.1): for every positive integer $n \ge 1$
and every arbor $\tau$ on `Fin n`, the integer polynomial `τ.hPoly ℤ` is self-reciprocal
(palindromic) and its coefficient sequence on `Fin (n + 1)` is unimodal. -/
@[expose] def ChapotonConjecture : Prop :=
  ∀ (n : ℕ) [NeZero n] (τ : Arbor (Fin n)),
    (τ.hPoly ℤ).IsSelfReciprocal ∧ IsUnimodalFin (fun i : Fin (n + 1) ↦ (τ.hPoly ℤ).coeff i.val)

/-- Definitional expansion of `Arbor.ChapotonConjecture`. -/
theorem chapotonConjecture_def :
    ChapotonConjecture = ∀ (n : ℕ) [NeZero n] (τ : Arbor (Fin n)),
      (τ.hPoly ℤ).IsSelfReciprocal ∧
        IsUnimodalFin (fun i : Fin (n + 1) ↦ (τ.hPoly ℤ).coeff i.val) := rfl

/-- Unfolding equivalence for `Arbor.ChapotonConjecture`. -/
@[grind =]
theorem chapotonConjecture_iff :
    ChapotonConjecture ↔ ∀ (n : ℕ) [NeZero n] (τ : Arbor (Fin n)),
      (τ.hPoly ℤ).IsSelfReciprocal ∧
        IsUnimodalFin (fun i : Fin (n + 1) ↦ (τ.hPoly ℤ).coeff i.val) := Iff.rfl

end PolytopeAndHPoly

end Arbor

/-! ### Converting nonempty-block trees back to strict arbors -/

namespace BlockTree

section ToArbor

variable {ι : Type u} [Fintype ι] [DecidableEq ι]

private lemma iso_uniquePath_map {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    (e : G ≃g G') (hG : G.IsTree) (hG' : G'.IsTree) (u v : V) :
    (hG.uniquePath u v).map e.toHom = hG'.uniquePath (e u) (e v) := by
  refine hG'.uniquePath_eq_of_isPath ?_
  rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_map]
  exact (hG.uniquePath_isPath u v).support_nodup.map e.injective

private lemma iso_mem_sector_iff {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    (e : G ≃g G') (hG : G.IsTree) (hG' : G'.IsTree) {o u v : V} :
    e v ∈ hG'.sector (e o) (e u) ↔ v ∈ hG.sector o u := by
  rw [SimpleGraph.IsTree.mem_sector_iff, SimpleGraph.IsTree.mem_sector_iff,
    SimpleGraph.IsTree.isAncestor_def, SimpleGraph.IsTree.isAncestor_def,
    ← iso_uniquePath_map e hG hG' o v, SimpleGraph.Walk.support_map,
    show (e.toHom : V → W) = e from rfl, List.mem_map_of_injective e.injective]

/-- Canonical conversion of an indexed rooted block tree `B : BlockTree ι` with nonempty blocks
`hne : ∀ v : B.Vert, (B.block v).Nonempty` into a strict `Arbor ι`. -/
@[expose] def toArbor (B : BlockTree ι) (hne : ∀ v : B.Vert, (B.block v).Nonempty) : Arbor ι :=
  let hinj := B.block_injective_of_nonempty hne
  let P := Finpartition.ofExistsUnique
    (Finset.univ.map ⟨B.block, hinj⟩)
    (fun _ _ ↦ Finset.subset_univ _)
    (fun i _ ↦ by
      obtain ⟨v, hv, huniq⟩ := B.existsUnique_mem_block i
      refine ⟨B.block v, ⟨Finset.mem_map.mpr ⟨v, Finset.mem_univ v, rfl⟩, hv⟩, ?_⟩
      rintro t ⟨ht, hit⟩
      obtain ⟨w, -, rfl⟩ := Finset.mem_map.mp ht
      exact congrArg B.block (huniq w hit))
    (fun hempty ↦ by
      obtain ⟨v, -, hv⟩ := Finset.mem_map.mp hempty
      exact (hne v).ne_empty hv)
  let G : SimpleGraph P.parts :=
    { Adj := fun p q : P.parts ↦
        ∃ u v : B.Vert, B.block u = p.val ∧ B.block v = q.val ∧ B.tree.Adj u v
      symm := ⟨fun _ _ ⟨u, v, hu, hv, hadj⟩ ↦ ⟨v, u, hv, hu, hadj.symm⟩⟩
      loopless := ⟨fun _ ⟨u, v, hu, hv, hadj⟩ ↦ hadj.ne (hinj (hu.trans hv.symm))⟩ }
  { partition := P
    tree := G
    isTree := by
      let e : B.Vert ≃ P.parts :=
        { toFun := fun v ↦ ⟨B.block v, Finset.mem_map.mpr ⟨v, Finset.mem_univ v, rfl⟩⟩
          invFun := fun p ↦ Classical.choose (Finset.mem_map.mp p.property)
          left_inv := fun v ↦ by
            have hmem : B.block v ∈ P.parts := Finset.mem_map.mpr ⟨v, Finset.mem_univ v, rfl⟩
            exact hinj (Classical.choose_spec (Finset.mem_map.mp hmem)).2
          right_inv := fun p ↦ Subtype.ext (Classical.choose_spec
              (Finset.mem_map.mp p.property)).2 }
      let iso : B.tree ≃g G :=
        { toEquiv := e
          map_rel_iff' := by
            intro u v
            refine ⟨fun ⟨u', v', hu', hv', hadj⟩ ↦ ?_, fun hadj ↦ ⟨u, v, rfl, rfl, hadj⟩⟩
            obtain rfl : u' = u := hinj hu'
            obtain rfl : v' = v := hinj hv'
            exact hadj }
      exact iso.isTree_iff.mp B.isTree
    root := ⟨B.block B.root, Finset.mem_map.mpr ⟨B.root, Finset.mem_univ B.root, rfl⟩⟩ }

private noncomputable def treeIsoToArbor (B : BlockTree ι)
    (hne : ∀ v : B.Vert, (B.block v).Nonempty) :
    B.tree ≃g (B.toArbor hne).tree where
  toFun v := ⟨B.block v, Finset.mem_map.mpr ⟨v, Finset.mem_univ v, rfl⟩⟩
  invFun p := Classical.choose (Finset.mem_map.mp p.property)
  left_inv v := by
    have hmem : B.block v ∈ (B.toArbor hne).partition.parts :=
      Finset.mem_map.mpr ⟨v, Finset.mem_univ v, rfl⟩
    exact B.block_injective_of_nonempty hne (Classical.choose_spec (Finset.mem_map.mp hmem)).2
  right_inv p := Subtype.ext (Classical.choose_spec (Finset.mem_map.mp p.property)).2
  map_rel_iff' := by
    intro u v
    refine ⟨fun ⟨u', v', hu', hv', hadj⟩ ↦ ?_, fun hadj ↦ ⟨u, v, rfl, rfl, hadj⟩⟩
    obtain rfl := B.block_injective_of_nonempty hne hu'
    obtain rfl := B.block_injective_of_nonempty hne hv'
    exact hadj

private lemma toArbor_descendantUnion_iso (B : BlockTree ι)
    (hne : ∀ v : B.Vert, (B.block v).Nonempty) (v : B.Vert) :
    (B.toArbor hne).descendantUnion (B.treeIsoToArbor hne v) = B.descendantUnion v := by
  let e := B.treeIsoToArbor hne
  ext i
  rw [Arbor.mem_descendantUnion, BlockTree.mem_descendantUnion]
  constructor
  · rintro ⟨p, hp, hip⟩
    have hpe : e (e.symm p) = p := e.apply_symm_apply p
    rw [← hpe] at hp hip
    have hsec : e.symm p ∈ B.isTree.sector B.root v :=
      (iso_mem_sector_iff e B.isTree (B.toArbor hne).isTree).mp hp
    exact ⟨e.symm p, hsec, hip⟩
  · rintro ⟨w, hw, hiw⟩
    have hsec : e w ∈ (B.toArbor hne).isTree.sector (B.toArbor hne).root (e v) :=
      (iso_mem_sector_iff e B.isTree (B.toArbor hne).isTree).mpr hw
    exact ⟨e w, hsec, hiw⟩

/-- Converting a nonempty-block `BlockTree` to a strict `Arbor` preserves the polytope
$\mathcal{Q}_B$. -/
@[simp]
theorem toArbor_polytope (B : BlockTree ι) (hne : ∀ v : B.Vert, (B.block v).Nonempty) :
    (B.toArbor hne).polytope = B.polytope := by
  let e := B.treeIsoToArbor hne
  ext x
  rw [Arbor.mem_polytope, BlockTree.mem_polytope]
  refine and_congr_right' ⟨fun h v ↦ ?_, fun h p ↦ ?_⟩
  · rw [← toArbor_descendantUnion_iso B hne v]
    exact h (e v)
  · have hpe : B.treeIsoToArbor hne (e.symm p) = p := e.apply_symm_apply p
    rw [← hpe, toArbor_descendantUnion_iso]
    exact h (e.symm p)

/-- Converting a nonempty-block `BlockTree` to a strict `Arbor` preserves `intPoints`. -/
@[simp]
theorem toArbor_intPoints (B : BlockTree ι) (hne : ∀ v : B.Vert, (B.block v).Nonempty) :
    (B.toArbor hne).intPoints = B.intPoints := by
  rw [Arbor.intPoints_def, BlockTree.intPoints_def, toArbor_polytope]

/-- Converting a nonempty-block `BlockTree` to a strict `Arbor` preserves `latticeFinset`. -/
@[simp]
theorem toArbor_latticeFinset (B : BlockTree ι) (hne : ∀ v : B.Vert, (B.block v).Nonempty) :
    (B.toArbor hne).latticeFinset = B.latticeFinset := by
  ext x; rw [Arbor.mem_latticeFinset_iff_mem_intPoints,
    BlockTree.mem_latticeFinset_iff_mem_intPoints, toArbor_intPoints]

/-- Converting a nonempty-block `BlockTree` to a strict `Arbor` preserves `hPoly`. -/
@[simp]
theorem toArbor_hPoly (R : Type*) [Semiring R] (B : BlockTree ι)
    (hne : ∀ v : B.Vert, (B.block v).Nonempty) : (B.toArbor hne).hPoly R = B.hPoly R := by
  rw [Arbor.hPoly_def, BlockTree.hPoly_def, toArbor_latticeFinset]

end ToArbor

end BlockTree

/-! ### Indiscrete arbors and separation witnesses on `Fin 2` -/

namespace Arbor

section Witnesses

/-- The indiscrete arbor on a nonempty finite type `ι`, consisting of the single block
`Finset.univ` as its sole vertex and root. -/
@[expose] def indiscrete (ι : Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι] : Arbor ι :=
  let huniv : (Finset.univ : Finset ι) ≠ ⊥ := Finset.univ_nonempty.ne_empty
  have : Subsingleton (Finpartition.indiscrete huniv).parts :=
    ⟨fun a b ↦ Subtype.ext <|
      (Finset.mem_singleton.mp a.property).trans (Finset.mem_singleton.mp b.property).symm⟩
  have : Nonempty (Finpartition.indiscrete huniv).parts :=
    ⟨⟨Finset.univ, Finset.mem_singleton_self _⟩⟩
  { partition := Finpartition.indiscrete huniv
    tree := ⊥
    isTree := SimpleGraph.IsTree.of_subsingleton
    root := ⟨Finset.univ, Finset.mem_singleton_self _⟩ }

/-- Membership in `(Arbor.indiscrete ι).polytope` reduces to coordinate nonnegativity and the
global sum bound $\sum_i x_i \le |\iota|$. -/
theorem mem_polytope_indiscrete {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {x : ι → ℝ} :
    x ∈ (indiscrete ι).polytope ↔ (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ Fintype.card ι := by
  rw [mem_polytope]
  refine and_congr_right' ⟨fun h ↦ by simpa using h (indiscrete ι).root, fun h v ↦ ?_⟩
  obtain rfl : v = (indiscrete ι).root :=
    Subtype.ext <| (Finset.mem_singleton.mp v.property).trans
      (Finset.mem_singleton.mp (indiscrete ι).root.property).symm
  simpa using h

/-- Membership in `(Arbor.indiscrete ι).latticeFinset` reduces to $0 \le x_i$ and
$\sum_i x_i \le |\iota|$ in $\mathbb{Z}$. -/
theorem mem_latticeFinset_indiscrete {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {x : ι → ℤ} :
    x ∈ (indiscrete ι).latticeFinset ↔ (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ Fintype.card ι := by
  rw [mem_latticeFinset]
  refine and_congr_right' ⟨fun h ↦ by simpa using h (indiscrete ι).root, fun h v ↦ ?_⟩
  obtain rfl : v = (indiscrete ι).root :=
    Subtype.ext <| (Finset.mem_singleton.mp v.property).trans
      (Finset.mem_singleton.mp (indiscrete ι).root.property).symm
  simpa using h

private lemma fin_two_vec_eq_iff {x : Fin 2 → ℤ} {a b : ℤ} :
    x = ![a, b] ↔ x 0 = a ∧ x 1 = b := by
  rw [funext_iff, Fin.forall_fin_two]; simp

private lemma nonzeroCount_pair (a b : ℤ) :
    nonzeroCount (![a, b] : Fin 2 → ℤ) =
      (if a ≠ 0 then 1 else 0) + (if b ≠ 0 then 1 else 0) := by
  rw [nonzeroCount_def, Finset.card_filter, Fin.sum_univ_two]
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [ha, hb]

/-- Explicit enumeration of the six integer lattice points of `Arbor.indiscrete (Fin 2)`. -/
theorem latticeFinset_indiscrete_fin_two :
    (indiscrete (Fin 2)).latticeFinset =
      {![0, 0], ![1, 0], ![2, 0], ![0, 1], ![0, 2], ![1, 1]} := by
  ext x
  rw [mem_latticeFinset_indiscrete, Fin.forall_fin_two, Fin.sum_univ_two, Fintype.card_fin]
  simp only [Finset.mem_insert, Finset.mem_singleton, fin_two_vec_eq_iff]
  omega

/-- On `Fin 2`, the indiscrete arbor has nonzero-coordinate generating polynomial
$1 + 4 X + X^2 \in \mathbb{N}[X]$. -/
theorem hPoly_indiscrete_fin_two_nat :
    (indiscrete (Fin 2)).hPoly ℕ = 1 + 4 * X + X ^ 2 := by
  rw [hPoly_def, latticeFinset_indiscrete_fin_two]
  repeat rw [Finset.sum_insert (by simp)]
  rw [Finset.sum_singleton]
  simp only [nonzeroCount_pair, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, ↓reduceIte,
    not_true_eq_false, one_ne_zero]
  ring

/-- On `Fin 2`, the indiscrete arbor has integer generating polynomial
$1 + 4 X + X^2 \in \mathbb{Z}[X]$. -/
theorem hPoly_indiscrete_fin_two_int :
    (indiscrete (Fin 2)).hPoly ℤ = 1 + 4 * X + X ^ 2 := by
  rw [hPoly_eq_map_nat, hPoly_indiscrete_fin_two_nat]; simp

/-- The two-vertex chain arbor on `Fin 2` with discrete singleton partition `{{0}, {1}}`, single
edge between `{0}` and `{1}`, root `{1}`, and leaf `{0}`. -/
def chainFinTwo : Arbor (Fin 2) :=
  let r : (⊥ : Finpartition (Finset.univ : Finset (Fin 2))).parts :=
    ⟨{1}, Finpartition.mem_bot_iff.mpr ⟨1, Finset.mem_univ 1, rfl⟩⟩
  { partition := ⊥
    tree := SimpleGraph.starGraph r
    isTree := SimpleGraph.isTree_starGraph r
    root := r }

private def chainFinTwoLeaf : chainFinTwo.partition.parts :=
  ⟨{0}, show {0} ∈ (⊥ : Finpartition (Finset.univ : Finset (Fin 2))).parts from
    Finpartition.mem_bot_iff.mpr ⟨0, Finset.mem_univ 0, rfl⟩⟩

private lemma chainFinTwo_parts_dichotomy (v : chainFinTwo.partition.parts) :
    v = chainFinTwo.root ∨ v = chainFinTwoLeaf := by
  have hv : v.val ∈ (⊥ : Finpartition (Finset.univ : Finset (Fin 2))).parts := v.property
  obtain ⟨a, -, ha⟩ := Finpartition.mem_bot_iff.mp hv
  fin_cases a
  · exact Or.inr (Subtype.ext ha.symm)
  · exact Or.inl (Subtype.ext ha.symm)

private lemma chainFinTwo_descendantUnion_leaf :
    chainFinTwo.descendantUnion chainFinTwoLeaf = {0} := by
  exact chainFinTwo.descendantUnion_eq_val_of_sector_eq_singleton <| by
    ext w
    simp only [SimpleGraph.IsTree.mem_sector_iff, Set.mem_singleton_iff]
    rcases chainFinTwo_parts_dichotomy w with rfl | rfl
    · simp only [SimpleGraph.IsTree.isAncestor_root_iff]
      have hne : chainFinTwoLeaf ≠ chainFinTwo.root := by
        intro h
        have hval : ({0} : Finset (Fin 2)) = {1} := congrArg Subtype.val h
        have h0 : (0 : Fin 2) ∈ ({1} : Finset (Fin 2)) := hval ▸ Finset.mem_singleton_self 0
        simp at h0
      exact ⟨fun h ↦ (hne h).elim, fun h ↦ (hne h.symm).elim⟩
    · exact ⟨fun _ ↦ rfl, fun _ ↦ chainFinTwo.isTree.isAncestor_refl _ _⟩

/-- Explicit inequality characterization of `Arbor.chainFinTwo.polytope` on `Fin 2`. -/
theorem mem_polytope_chainFinTwo {x : Fin 2 → ℝ} :
    x ∈ chainFinTwo.polytope ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 ≤ 1 ∧ x 0 + x 1 ≤ 2 := by
  rw [mem_polytope, Fin.forall_fin_two]
  constructor
  · rintro ⟨⟨hx0, hx1⟩, hv⟩
    have hleaf := hv chainFinTwoLeaf
    rw [chainFinTwo_descendantUnion_leaf] at hleaf
    have hroot := hv chainFinTwo.root
    rw [descendantUnion_root, Fin.sum_univ_two] at hroot
    exact ⟨hx0, hx1, by simpa using hleaf, by simpa using hroot⟩
  · rintro ⟨hx0, hx1, hleaf, hroot⟩
    refine ⟨⟨hx0, hx1⟩, fun v ↦ ?_⟩
    rcases chainFinTwo_parts_dichotomy v with rfl | rfl
    · rw [descendantUnion_root, Fin.sum_univ_two]; simpa using hroot
    · rw [chainFinTwo_descendantUnion_leaf]; simpa using hleaf

/-- Explicit inequality characterization of `Arbor.chainFinTwo.latticeFinset` on `Fin 2`. -/
theorem mem_latticeFinset_chainFinTwo {x : Fin 2 → ℤ} :
    x ∈ chainFinTwo.latticeFinset ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 ≤ 1 ∧ x 0 + x 1 ≤ 2 := by
  rw [mem_latticeFinset_iff_mem_intPoints, intPoints_def, Set.mem_ofPred_eq,
    mem_polytope_chainFinTwo]
  refine and_congr (by exact_mod_cast Iff.rfl) <| and_congr (by exact_mod_cast Iff.rfl) <|
    and_congr (by exact_mod_cast Iff.rfl) ?_
  rw [← Int.cast_add]; exact_mod_cast Iff.rfl

/-- Explicit enumeration of the five integer lattice points of `Arbor.chainFinTwo`. -/
theorem latticeFinset_chainFinTwo :
    chainFinTwo.latticeFinset = {![0, 0], ![1, 0], ![0, 1], ![0, 2], ![1, 1]} := by
  ext x
  rw [mem_latticeFinset_chainFinTwo]
  simp only [Finset.mem_insert, Finset.mem_singleton, fin_two_vec_eq_iff]
  omega

/-- The two-vertex chain arbor on `Fin 2` has nonzero-coordinate generating polynomial
$1 + 3 X + X^2 \in \mathbb{N}[X]$. -/
theorem hPoly_chainFinTwo_nat :
    chainFinTwo.hPoly ℕ = 1 + 3 * X + X ^ 2 := by
  rw [hPoly_def, latticeFinset_chainFinTwo]
  repeat rw [Finset.sum_insert (by simp)]
  rw [Finset.sum_singleton]
  simp only [nonzeroCount_pair, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, ↓reduceIte,
    not_true_eq_false, one_ne_zero]
  ring

/-- The two-vertex chain arbor on `Fin 2` has integer generating polynomial
$1 + 3 X + X^2 \in \mathbb{Z}[X]$. -/
theorem hPoly_chainFinTwo_int :
    chainFinTwo.hPoly ℤ = 1 + 3 * X + X ^ 2 := by
  rw [hPoly_eq_map_nat, hPoly_chainFinTwo_nat]; simp

/-- Polytope separation on `Fin 2`: the indiscrete and chain arbors define distinct polytopes in
$\mathbb{R}^2$ (separated by $(2, 0)$). -/
theorem polytope_indiscrete_fin_two_ne_chainFinTwo :
    (indiscrete (Fin 2)).polytope ≠ chainFinTwo.polytope := by
  intro heq
  have hmem : (![2, 0] : Fin 2 → ℝ) ∈ (indiscrete (Fin 2)).polytope := by
    rw [mem_polytope_indiscrete, Fin.forall_fin_two, Fin.sum_univ_two, Fintype.card_fin]
    norm_num
  rw [heq, mem_polytope_chainFinTwo] at hmem
  norm_num at hmem

/-- Polynomial separation on `Fin 2` over `ℕ`: the indiscrete and chain arbors have distinct
generating polynomials ($1 + 4 X + X^2 \neq 1 + 3 X + X^2$). -/
theorem hPoly_indiscrete_fin_two_ne_chainFinTwo_nat :
    (indiscrete (Fin 2)).hPoly ℕ ≠ chainFinTwo.hPoly ℕ := by
  intro heq
  have hc := congrArg (fun p : ℕ[X] ↦ p.coeff 1) heq
  rw [hPoly_indiscrete_fin_two_nat, hPoly_chainFinTwo_nat] at hc
  simp at hc

/-- Polynomial separation on `Fin 2` over `ℤ`: the indiscrete and chain arbors have distinct
integer generating polynomials. -/
theorem hPoly_indiscrete_fin_two_ne_chainFinTwo_int :
    (indiscrete (Fin 2)).hPoly ℤ ≠ chainFinTwo.hPoly ℤ := by
  intro heq
  have hc := congrArg (fun p : ℤ[X] ↦ p.coeff 1) heq
  rw [hPoly_indiscrete_fin_two_int, hPoly_chainFinTwo_int] at hc
  simp at hc

private lemma isSelfReciprocal_one_add_C_mul_X_add_X_sq (c : ℤ) :
    (1 + C c * X + X ^ 2 : ℤ[X]).IsSelfReciprocal := by
  have hdeg : (X + C c : ℤ[X]).natDegree = 1 := natDegree_X_add_C c
  have hlift : reciprocalLift 1 (X + C c : ℤ[X]) = 1 + C c * X + X ^ 2 := by
    rw [reciprocalLift_one]
    have hc1 : (X + C c : ℤ[X]).coeff 1 = 1 := by
      rw [coeff_add, coeff_X_one, coeff_C_of_ne_zero one_ne_zero, add_zero]
    have hc0 : (X + C c : ℤ[X]).coeff 0 = c := by
      rw [coeff_add, coeff_X_zero, coeff_C_zero, zero_add]
    rw [hc1, hc0, map_one]; ring
  exact hlift ▸ isSelfReciprocal_reciprocalLift hdeg

private lemma isUnimodalFin_one_add_c_mul_X_add_X_sq {c : ℤ} (hc : 1 ≤ c) :
    IsUnimodalFin (fun i : Fin 3 ↦ (1 + C c * X + X ^ 2 : ℤ[X]).coeff i.val) := by
  have hc0 : (1 + C c * X + X ^ 2 : ℤ[X]).coeff 0 = 1 := by
    rw [coeff_add, coeff_add, AddMonoidAlgebra.coeff_one_zero, coeff_C_mul, coeff_X_zero,
      mul_zero, add_zero, coeff_X_pow, ite_eq_right (by decide), add_zero]
  have hc1 : (1 + C c * X + X ^ 2 : ℤ[X]).coeff 1 = c := by
    rw [coeff_add, coeff_add, coeff_one, ite_eq_right one_ne_zero, zero_add, coeff_C_mul,
      coeff_X_one, mul_one, coeff_X_pow, ite_eq_right (by decide), add_zero]
  have hc2 : (1 + C c * X + X ^ 2 : ℤ[X]).coeff 2 = 1 := by
    rw [coeff_add, coeff_add, coeff_one, ite_eq_right (by decide), zero_add, coeff_C_mul,
      coeff_X, ite_eq_right (by decide), mul_zero, zero_add, coeff_X_pow_self]
  refine ⟨1, IsModeOfFin.of_adjacent (fun i hi hik ↦ ?_) (fun j hj hkj ↦ ?_)⟩
  · obtain rfl : i = 0 := by omega
    change (1 + C c * X + X ^ 2 : ℤ[X]).coeff 0 ≤ (1 + C c * X + X ^ 2 : ℤ[X]).coeff 1
    rwa [hc0, hc1]
  · obtain rfl : j = 1 := by omega
    change (1 + C c * X + X ^ 2 : ℤ[X]).coeff 2 ≤ (1 + C c * X + X ^ 2 : ℤ[X]).coeff 1
    rwa [hc2, hc1]

/-- Chapoton's conjecture witness: `(Arbor.indiscrete (Fin 2)).hPoly ℤ` is self-reciprocal. -/
theorem isSelfReciprocal_hPoly_indiscrete_fin_two :
    ((indiscrete (Fin 2)).hPoly ℤ).IsSelfReciprocal := by
  rw [hPoly_indiscrete_fin_two_int]; simpa using isSelfReciprocal_one_add_C_mul_X_add_X_sq 4

/-- Chapoton's conjecture witness: the coefficients of `(Arbor.indiscrete (Fin 2)).hPoly ℤ` on
`Fin 3` form a unimodal sequence. -/
theorem isUnimodalFin_hPoly_indiscrete_fin_two :
    IsUnimodalFin (fun i : Fin 3 ↦ ((indiscrete (Fin 2)).hPoly ℤ).coeff i.val) := by
  rw [hPoly_indiscrete_fin_two_int]
  simpa using isUnimodalFin_one_add_c_mul_X_add_X_sq (c := 4) (by decide)

/-- Chapoton's conjecture witness: `Arbor.chainFinTwo.hPoly ℤ` is self-reciprocal. -/
theorem isSelfReciprocal_hPoly_chainFinTwo :
    (chainFinTwo.hPoly ℤ).IsSelfReciprocal := by
  rw [hPoly_chainFinTwo_int]; simpa using isSelfReciprocal_one_add_C_mul_X_add_X_sq 3

/-- Chapoton's conjecture witness: the coefficients of `Arbor.chainFinTwo.hPoly ℤ` on `Fin 3` form
a unimodal sequence. -/
theorem isUnimodalFin_hPoly_chainFinTwo :
    IsUnimodalFin (fun i : Fin 3 ↦ (chainFinTwo.hPoly ℤ).coeff i.val) := by
  rw [hPoly_chainFinTwo_int]
  simpa using isUnimodalFin_one_add_c_mul_X_add_X_sq (c := 3) (by decide)

end Witnesses

end Arbor

end PaperLib.Combinatorics
