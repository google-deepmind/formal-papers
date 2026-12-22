module

public import PaperLib.Combinatorics.Analytic.LagrangeInversion
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Data.Tree.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Ordered $t$-Ary Trees, Edge-Type Generating Series, and Lagrange–Bürmann Enumeration

This module defines the canonical type `Combinatorics.TAryTree t` of ordered $t$-ary trees for an
arbitrary branching arity $t \in \mathbb{N}$ (`nil` for an empty external leaf, `node` for an
internal vertex with a `Fin t`-indexed ordered tuple of subtrees), establishes its structural,
edge-count, finiteness, binary-tree equivalence, and slot-permutation symmetry API, and derives
the exact multivariate generating-series and binomial-product enumeration formulas via formal
Lagrange–Bürmann inversion.

## Main declarations

- `Combinatorics.TAryTree`, `Combinatorics.TAryTree.ind`, `Combinatorics.TAryTree.numNodes`,
  `Combinatorics.TAryTree.numLeaves`, `Combinatorics.TAryTree.edgeCount`,
  `Combinatorics.TAryTree.edgeCounts`: ordered $t$-ary trees, custom structural induction principle,
  internal-node and external-leaf counts, and edge counts by child slot `i : Fin t`.
- `Combinatorics.TAryTree.mul_numNodes_add_one`,
  `Combinatorics.TAryTree.sum_edgeCount_add_one_eq_numNodes`,
  `Combinatorics.TAryTree.sum_edgeCount_eq_numNodes_sub_one`: leaf–node and edge-count balance
  identities.
- `Combinatorics.TAryTree.equivBinaryTree`: canonical equivalence `TAryTree 2 ≃ BinaryTree Unit`
  preserving node and leaf counts.
- `Combinatorics.TAryTree.permuteChildren`, `Combinatorics.TAryTree.nodePermuteChildren`,
  `Combinatorics.TAryTree.nodePermuteChildrenEquiv`: global and node-dependent local
  slot-permutation actions and edge-profile bijections on $t$-ary trees.
- `PowerSeries.tAryTreeStepPoly`, `PowerSeries.tAryTreeEdgeSeries`,
  `PowerSeries.tAryTreeEdgeSeries_eq_X_mul_subst`,
  `PowerSeries.tAryTreeEdgeSeries_eq_lagrangeSeries`: multivariate step polynomial
  $\prod_{i=0}^{t-1} (1 + y_i X)$, edge-type generating series of nonempty $t$-ary trees in
  $(\mathrm{MvPolynomial}\,(\mathrm{Fin}\,t)\,R)\llbracket X \rrbracket$, functional equation
  $G = X \prod_{i=0}^{t-1} (1 + y_i G)$, and identification with `PowerSeries.lagrangeSeries`.
- `PowerSeries.nsmul_coeff_tAryTreeEdgeSeries_pow`,
  `Combinatorics.TAryTree.mul_fintypeCard_edgeCounts_eq_prod_choose`,
  `Combinatorics.TAryTree.fintypeCard_edgeCounts_eq_div`,
  `Combinatorics.TAryTree.mul_fintypeCard_tuple_edgeCounts_eq`,
  `Combinatorics.TAryTree.fintypeCard_numNodes_eq_raneyCatalan`: exact Lagrange–Bürmann power and
  binomial-product enumeration formulas for single $t$-ary trees and ordered $m$-tuples of
  nonempty $t$-ary trees, plus the Fuss–Catalan specialization.

## References

* Helmut Prodinger, *Counting edges according to edge-type in $t$-ary trees*, arXiv:2205.13374
  (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset
open scoped PowerSeries

namespace Combinatorics

/-! ### Ordered $t$-ary trees, node/leaf/edge counts, and finiteness -/

/-- An ordered $t$-ary tree (`TAryTree t`): either the empty external tree `nil` or an internal
root `node` carrying an ordered `Fin t`-indexed family of child subtrees. -/
inductive TAryTree (t : ℕ) : Type
  /-- The empty external tree (no internal nodes). -/
  | nil : TAryTree t
  /-- An internal node with `t` ordered child subtrees `children : Fin t → TAryTree t`. -/
  | node (children : Fin t → TAryTree t) : TAryTree t

namespace TAryTree

variable {t : ℕ}

/-- Structural induction principle for `TAryTree t`. -/
@[elab_as_elim, induction_eliminator]
theorem ind {P : TAryTree t → Prop} (nil : P .nil)
    (node : ∀ cs : Fin t → TAryTree t, (∀ i : Fin t, P (cs i)) → P (.node cs)) :
    ∀ tr : TAryTree t, P tr
  | .nil => nil
  | .node cs => node cs fun i ↦ ind nil node (cs i)

private def decEq : ∀ a b : TAryTree t, Decidable (a = b)
  | .nil, .nil => isTrue rfl
  | .nil, .node _ => isFalse (by rintro ⟨⟩)
  | .node _, .nil => isFalse (by rintro ⟨⟩)
  | .node cs₁, .node cs₂ =>
    let inst : ∀ i : Fin t, Decidable (cs₁ i = cs₂ i) := fun i ↦ decEq (cs₁ i) (cs₂ i)
    match @Fintype.decidableForallFintype (Fin t) (fun i ↦ cs₁ i = cs₂ i) inst _ with
    | isTrue h => isTrue (congrArg TAryTree.node (funext h))
    | isFalse h => isFalse fun hne ↦ h fun i ↦ congrFun (TAryTree.node.inj hne) i

@[no_expose]
instance instDecidableEq (t : ℕ) : DecidableEq (TAryTree t) := decEq

instance instInhabited (t : ℕ) : Inhabited (TAryTree t) := ⟨.nil⟩

instance instNontrivial (t : ℕ) : Nontrivial (TAryTree t) :=
  ⟨⟨.nil, .node (fun _ ↦ .nil), fun h ↦ by cases h⟩⟩

/-- The single internal node whose `t` child subtrees are all empty. -/
def corolla (t : ℕ) : TAryTree t := .node (fun _ ↦ .nil)

/-- Unfolding formula for `TAryTree.corolla`. -/
theorem corolla_def (t : ℕ) : corolla t = .node (fun _ ↦ .nil) := rfl

@[simp]
theorem corolla_ne_nil (t : ℕ) : corolla t ≠ .nil := by simp [corolla]

/-- The number of internal nodes of an ordered $t$-ary tree (`0` for `nil`). -/
def numNodes : TAryTree t → ℕ
  | .nil => 0
  | .node cs => 1 + ∑ i : Fin t, (cs i).numNodes

/-- Unfolding formula for `TAryTree.numNodes`. -/
theorem numNodes_def (tr : TAryTree t) :
    tr.numNodes = match tr with | .nil => 0 | .node cs => 1 + ∑ i : Fin t, (cs i).numNodes := by
  cases tr <;> rfl

@[simp, grind =]
theorem numNodes_nil : (.nil : TAryTree t).numNodes = 0 := rfl

@[simp, grind =]
theorem numNodes_node (cs : Fin t → TAryTree t) :
    (TAryTree.node cs).numNodes = 1 + ∑ i : Fin t, (cs i).numNodes := rfl

@[simp]
theorem numNodes_corolla (t : ℕ) : (corolla t).numNodes = 1 := by simp [corolla]

@[simp, grind =]
theorem numNodes_eq_zero_iff (tr : TAryTree t) : tr.numNodes = 0 ↔ tr = .nil := by
  cases tr <;> simp

@[simp, grind =]
theorem numNodes_pos_iff_ne_nil (tr : TAryTree t) : 0 < tr.numNodes ↔ tr ≠ .nil := by
  rw [Nat.pos_iff_ne_zero, ne_eq, numNodes_eq_zero_iff]

@[simp]
theorem one_le_numNodes_iff_ne_nil (tr : TAryTree t) : 1 ≤ tr.numNodes ↔ tr ≠ .nil :=
  numNodes_pos_iff_ne_nil tr

/-- The number of external leaves (`nil` endpoints) of an ordered $t$-ary tree. -/
def numLeaves : TAryTree t → ℕ
  | .nil => 1
  | .node cs => ∑ i : Fin t, (cs i).numLeaves

/-- Unfolding formula for `TAryTree.numLeaves`. -/
theorem numLeaves_def (tr : TAryTree t) :
    tr.numLeaves = match tr with | .nil => 1 | .node cs => ∑ i : Fin t, (cs i).numLeaves := by
  cases tr <;> rfl

@[simp, grind =]
theorem numLeaves_nil : (.nil : TAryTree t).numLeaves = 1 := rfl

@[simp, grind =]
theorem numLeaves_node (cs : Fin t → TAryTree t) :
    (TAryTree.node cs).numLeaves = ∑ i : Fin t, (cs i).numLeaves := rfl

@[simp]
theorem numLeaves_corolla (t : ℕ) : (corolla t).numLeaves = t := by simp [corolla]

/-- Fundamental node–leaf relation: for every $t$-ary tree $T$,
$t \cdot |V_{\mathrm{int}}(T)| + 1 = |V_{\mathrm{int}}(T)| + |L(T)|$. -/
theorem mul_numNodes_add_one (tr : TAryTree t) :
    t * tr.numNodes + 1 = tr.numNodes + tr.numLeaves := by
  induction tr with
  | nil => simp
  | node cs ih =>
    simp only [numNodes_node, numLeaves_node, mul_add, mul_one]
    have hsum : t * ∑ i : Fin t, (cs i).numNodes + t =
        (∑ i : Fin t, (cs i).numNodes) + ∑ i : Fin t, (cs i).numLeaves := by
      have h := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin t)) = Finset.univ)
        fun i _ ↦ ih i
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, mul_one, ← Finset.mul_sum] at h
      exact h
    omega

/-- When $t \ge 1$, the number of external leaves equals
$(t - 1) \cdot |V_{\mathrm{int}}(T)| + 1$. -/
theorem numLeaves_eq_pred_mul_numNodes_add_one (ht : 1 ≤ t) (tr : TAryTree t) :
    tr.numLeaves = (t - 1) * tr.numNodes + 1 := by
  have h := mul_numNodes_add_one tr
  rw [Nat.sub_mul, one_mul]
  have hle : tr.numNodes ≤ t * tr.numNodes := Nat.le_mul_of_pos_left tr.numNodes ht
  omega

/-- The number of internal edges of type `i : Fin t` (connecting an internal node to a nonempty
`i`-th child) in a $t$-ary tree `tr`. -/
def edgeCount (tr : TAryTree t) (i : Fin t) : ℕ :=
  match tr with
  | .nil => 0
  | .node cs => (if cs i = .nil then 0 else 1) + ∑ j : Fin t, (cs j).edgeCount i

/-- Unfolding formula for `TAryTree.edgeCount`. -/
theorem edgeCount_def (tr : TAryTree t) (i : Fin t) :
    tr.edgeCount i = match tr with
      | .nil => 0
      | .node cs => (if cs i = .nil then 0 else 1) + ∑ j : Fin t, (cs j).edgeCount i := by
  cases tr <;> rfl

@[simp, grind =]
theorem edgeCount_nil (i : Fin t) : (.nil : TAryTree t).edgeCount i = 0 := rfl

@[simp, grind =]
theorem edgeCount_node (cs : Fin t → TAryTree t) (i : Fin t) :
    (TAryTree.node cs).edgeCount i =
      (if cs i = .nil then 0 else 1) + ∑ j : Fin t, (cs j).edgeCount i := rfl

@[simp]
theorem edgeCount_corolla (i : Fin t) : (corolla t).edgeCount i = 0 := by simp [corolla]

/-- The edge-type multiplicity vector `i ↦ tr.edgeCount i` of a $t$-ary tree `tr`. -/
def edgeCounts (tr : TAryTree t) : Fin t → ℕ := fun i ↦ tr.edgeCount i

/-- Unfolding formula for `TAryTree.edgeCounts`. -/
theorem edgeCounts_def (tr : TAryTree t) : tr.edgeCounts = fun i ↦ tr.edgeCount i := rfl

@[simp, grind =]
theorem edgeCounts_apply (tr : TAryTree t) (i : Fin t) : tr.edgeCounts i = tr.edgeCount i := rfl

@[simp]
theorem edgeCounts_nil : (.nil : TAryTree t).edgeCounts = 0 := rfl

/-- Total edge balance for nonempty $t$-ary trees: if `tr ≠ .nil`, then
$\sum_{i} a_i(T) + 1 = |V_{\mathrm{int}}(T)|$. -/
theorem sum_edgeCount_add_one_eq_numNodes {tr : TAryTree t} (htr : tr ≠ .nil) :
    (∑ i : Fin t, tr.edgeCount i) + 1 = tr.numNodes := by
  induction tr with
  | nil => exact absurd rfl htr
  | node cs ih =>
    simp only [edgeCount_node, numNodes_node, Finset.sum_add_distrib]
    rw [Finset.sum_comm]
    have hpt : ∀ i : Fin t,
        (if cs i = .nil then 0 else 1) + ∑ j : Fin t, (cs i).edgeCount j = (cs i).numNodes := by
      intro i
      rcases eq_or_ne (cs i) .nil with hnil | hne
      · simp [hnil]
      · rw [ite_eq_right hne, add_comm]
        exact ih i hne
    have hsum : (∑ x : Fin t, if cs x = .nil then 0 else 1) +
        ∑ y : Fin t, ∑ x : Fin t, (cs y).edgeCount x = ∑ i : Fin t, (cs i).numNodes := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ hpt i
    omega

/-- Total number of internal edges equals `tr.numNodes - 1` for every $t$-ary tree. -/
theorem sum_edgeCount_eq_numNodes_sub_one (tr : TAryTree t) :
    ∑ i : Fin t, tr.edgeCount i = tr.numNodes - 1 := by
  rcases eq_or_ne tr .nil with rfl | hne
  · simp
  · have h := sum_edgeCount_add_one_eq_numNodes hne
    omega

theorem sum_edgeCounts_add_one_eq_numNodes {tr : TAryTree t} (htr : tr ≠ .nil) :
    (∑ i : Fin t, tr.edgeCounts i) + 1 = tr.numNodes :=
  sum_edgeCount_add_one_eq_numNodes htr

theorem sum_edgeCounts_eq_numNodes_sub_one (tr : TAryTree t) :
    ∑ i : Fin t, tr.edgeCounts i = tr.numNodes - 1 :=
  sum_edgeCount_eq_numNodes_sub_one tr

/-! ### Finiteness of fixed-size $t$-ary trees -/

private def rootCode (n : ℕ) :
    { tr : TAryTree t // tr.numNodes ≤ n + 1 } →
      Unit ⊕ (Fin t → { tr : TAryTree t // tr.numNodes ≤ n })
  | ⟨.nil, _⟩ => Sum.inl ()
  | ⟨.node cs, h⟩ => Sum.inr fun i ↦ ⟨cs i, by
      have hi : (cs i).numNodes ≤ ∑ j : Fin t, (cs j).numNodes :=
        Finset.single_le_sum (f := fun j ↦ (cs j).numNodes) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ i)
      simp only [numNodes_node] at h
      omega⟩

private theorem rootCode_injective (n : ℕ) : Function.Injective (rootCode (t := t) n) := by
  let decode : Unit ⊕ (Fin t → { tr : TAryTree t // tr.numNodes ≤ n }) → TAryTree t :=
    Sum.elim (fun _ ↦ .nil) (fun f ↦ .node fun i ↦ (f i).val)
  have hdec : ∀ x : { tr : TAryTree t // tr.numNodes ≤ n + 1 }, decode (rootCode n x) = x.val := by
    rintro ⟨tr, htr⟩
    cases tr <;> rfl
  intro x y hxy
  exact Subtype.ext ((hdec x).symm.trans ((congrArg decode hxy).trans (hdec y)))

/-- There are finitely many ordered $t$-ary trees with at most `n` internal nodes. -/
instance instFiniteNumNodesLe (t n : ℕ) : Finite { tr : TAryTree t // tr.numNodes ≤ n } := by
  induction n with
  | zero =>
    have hsub : Subsingleton { tr : TAryTree t // tr.numNodes ≤ 0 } :=
      ⟨fun a b ↦ Subtype.ext (by
        have ha : a.val = .nil := (numNodes_eq_zero_iff a.val).mp (Nat.le_zero.mp a.property)
        have hb : b.val = .nil := (numNodes_eq_zero_iff b.val).mp (Nat.le_zero.mp b.property)
        exact ha.trans hb.symm)⟩
    infer_instance
  | succ n ih =>
    have := ih
    exact Finite.of_injective (rootCode n) (rootCode_injective n)

/-- There are finitely many ordered $t$-ary trees with exactly `n` internal nodes. -/
instance instFiniteNumNodesEq (t n : ℕ) : Finite { tr : TAryTree t // tr.numNodes = n } :=
  Finite.of_injective
    (fun x : { tr : TAryTree t // tr.numNodes = n } ↦
      (⟨x.val, x.property.le⟩ : { tr : TAryTree t // tr.numNodes ≤ n }))
    (fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h))

/-- `Fintype` instance for ordered $t$-ary trees with `n` internal nodes. -/
noncomputable instance instFintypeNumNodesEq (t n : ℕ) :
    Fintype { tr : TAryTree t // tr.numNodes = n } :=
  Fintype.ofFinite _

/-- There are finitely many ordered $t$-ary trees with `n` internal nodes satisfying `P`. -/
instance instFiniteNumNodesPred (t n : ℕ) (P : TAryTree t → Prop) :
    Finite { tr : TAryTree t // tr.numNodes = n ∧ P tr } :=
  Finite.of_injective
    (fun x : { tr : TAryTree t // tr.numNodes = n ∧ P tr } ↦
      (⟨x.val, x.property.1⟩ : { tr : TAryTree t // tr.numNodes = n }))
    (fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h))

/-- `Fintype` instance for subsets of `n`-node $t$-ary trees cut out by a predicate `P`. -/
noncomputable instance instFintypeNumNodesPred (t n : ℕ) (P : TAryTree t → Prop) :
    Fintype { tr : TAryTree t // tr.numNodes = n ∧ P tr } :=
  Fintype.ofFinite _

instance instUniqueNumNodesZero (t : ℕ) : Unique { tr : TAryTree t // tr.numNodes = 0 } where
  default := ⟨.nil, rfl⟩
  uniq x := Subtype.ext ((numNodes_eq_zero_iff x.val).mp x.property)

/-- For `t = 0`, the unique tree with `1` internal node is `corolla 0`. -/
theorem eq_corolla_zero_of_numNodes_eq {tr : TAryTree 0} (hn : tr.numNodes = 1) :
    tr = corolla 0 := by
  cases tr with
  | nil => simp at hn
  | node cs => exact congrArg TAryTree.node (Subsingleton.elim cs _)

/-! ### Equivalence with `BinaryTree Unit` when `t = 2` -/

/-- Convert a `TAryTree 2` to `BinaryTree Unit`. -/
def toBinaryTree : TAryTree 2 → BinaryTree Unit
  | .nil => .nil
  | .node cs => .node () (toBinaryTree (cs 0)) (toBinaryTree (cs 1))

/-- Convert a `BinaryTree Unit` to `TAryTree 2`. -/
def ofBinaryTree : BinaryTree Unit → TAryTree 2
  | .nil => .nil
  | .node _ l r => .node ![ofBinaryTree l, ofBinaryTree r]

@[simp]
theorem toBinaryTree_nil : toBinaryTree .nil = .nil := rfl

@[simp]
theorem toBinaryTree_node (cs : Fin 2 → TAryTree 2) :
    toBinaryTree (.node cs) = .node () (toBinaryTree (cs 0)) (toBinaryTree (cs 1)) := rfl

@[simp]
theorem ofBinaryTree_nil : ofBinaryTree .nil = .nil := rfl

@[simp]
theorem ofBinaryTree_node (u : Unit) (l r : BinaryTree Unit) :
    ofBinaryTree (.node u l r) = .node ![ofBinaryTree l, ofBinaryTree r] := rfl

@[simp]
theorem ofBinaryTree_toBinaryTree (tr : TAryTree 2) : ofBinaryTree (toBinaryTree tr) = tr := by
  induction tr with
  | nil => rfl
  | node cs ih =>
    simp only [toBinaryTree_node, ofBinaryTree_node]
    congr 1
    ext i
    fin_cases i <;> simp [ih]

@[simp]
theorem toBinaryTree_ofBinaryTree (b : BinaryTree Unit) : toBinaryTree (ofBinaryTree b) = b := by
  induction b with
  | nil => rfl
  | node u l r ihl ihr =>
    obtain rfl : u = () := rfl
    simp [ihl, ihr]

/-- Canonical equivalence `TAryTree 2 ≃ BinaryTree Unit` between binary $t$-ary trees and
Mathlib's `BinaryTree Unit`. -/
def equivBinaryTree : TAryTree 2 ≃ BinaryTree Unit where
  toFun := toBinaryTree
  invFun := ofBinaryTree
  left_inv := ofBinaryTree_toBinaryTree
  right_inv := toBinaryTree_ofBinaryTree

@[simp]
theorem equivBinaryTree_apply (tr : TAryTree 2) : equivBinaryTree tr = tr.toBinaryTree := rfl

@[simp]
theorem equivBinaryTree_symm_apply (b : BinaryTree Unit) :
    equivBinaryTree.symm b = ofBinaryTree b := rfl

@[simp]
theorem numNodes_toBinaryTree (tr : TAryTree 2) : tr.toBinaryTree.numNodes = tr.numNodes := by
  induction tr with
  | nil => rfl
  | node cs ih =>
    simp only [toBinaryTree_node, BinaryTree.numNodes, numNodes_node, Fin.sum_univ_two]
    rw [ih 0, ih 1]
    omega

@[simp]
theorem numLeaves_toBinaryTree (tr : TAryTree 2) : tr.toBinaryTree.numLeaves = tr.numLeaves := by
  induction tr with
  | nil => rfl
  | node cs ih =>
    simp only [toBinaryTree_node, BinaryTree.numLeaves, numLeaves_node, Fin.sum_univ_two]
    rw [ih 0, ih 1]

/-! ### Global and node-dependent slot-permutation symmetries -/

/-- Global child-slot permutation: apply `π : Equiv.Perm (Fin t)` at every internal node of a
$t$-ary tree, sending child slot `i` to `π i` (so slot `j` becomes `cs (π⁻¹ j)`). -/
def permuteChildren (π : Equiv.Perm (Fin t)) : TAryTree t → TAryTree t
  | .nil => .nil
  | .node cs => .node fun j ↦ permuteChildren π (cs (π.symm j))

@[simp]
theorem permuteChildren_nil (π : Equiv.Perm (Fin t)) : permuteChildren π .nil = .nil := rfl

@[simp]
theorem permuteChildren_node (π : Equiv.Perm (Fin t)) (cs : Fin t → TAryTree t) :
    permuteChildren π (.node cs) = .node fun j ↦ permuteChildren π (cs (π.symm j)) := rfl

@[simp]
theorem permuteChildren_one (tr : TAryTree t) : permuteChildren 1 tr = tr := by
  induction tr with
  | nil => rfl
  | node cs ih =>
    simp only [permuteChildren_node]
    refine congrArg TAryTree.node (funext fun j ↦ ?_)
    have h1 : (Equiv.refl (Fin t)) = (1 : Equiv.Perm (Fin t)) := rfl
    rw [Equiv.Perm.one_def, Equiv.refl_symm, Equiv.refl_apply, h1]
    exact ih j

@[simp]
theorem permuteChildren_mul (π₁ π₂ : Equiv.Perm (Fin t)) (tr : TAryTree t) :
    permuteChildren (π₁ * π₂) tr = permuteChildren π₁ (permuteChildren π₂ tr) := by
  induction tr with
  | nil => rfl
  | node cs ih =>
    simp only [permuteChildren_node]
    congr 1
    ext j
    rw [ih, Equiv.Perm.mul_def, Equiv.symm_trans_apply]

@[simp]
theorem permuteChildren_eq_nil_iff (π : Equiv.Perm (Fin t)) (tr : TAryTree t) :
    tr.permuteChildren π = .nil ↔ tr = .nil := by
  cases tr <;> simp

@[simp]
theorem numNodes_permuteChildren (π : Equiv.Perm (Fin t)) (tr : TAryTree t) :
    (tr.permuteChildren π).numNodes = tr.numNodes := by
  induction tr with
  | nil => rfl
  | node cs ih =>
    simp only [permuteChildren_node, numNodes_node]
    congr 1
    simp_rw [ih]
    exact π.symm.sum_comp (fun i ↦ (cs i).numNodes)

@[simp]
theorem edgeCount_permuteChildren (π : Equiv.Perm (Fin t)) (tr : TAryTree t) (i : Fin t) :
    (tr.permuteChildren π).edgeCount (π i) = tr.edgeCount i := by
  induction tr with
  | nil => rfl
  | node cs ih =>
    simp only [permuteChildren_node, edgeCount_node, Equiv.symm_apply_apply,
      permuteChildren_eq_nil_iff]
    congr 1
    simp_rw [ih]
    exact π.symm.sum_comp (fun j ↦ (cs j).edgeCount i)

@[simp]
theorem edgeCounts_permuteChildren (π : Equiv.Perm (Fin t)) (tr : TAryTree t) :
    (tr.permuteChildren π).edgeCounts = tr.edgeCounts ∘ π.symm := by
  ext j
  simpa [edgeCounts_apply, Function.comp_apply] using edgeCount_permuteChildren π tr (π.symm j)

/-- Global slot permutation `π` induces a bijection between $t$-ary trees of size `n` with edge
profile `a` and those with permuted profile `a ∘ π⁻¹`. -/
def permuteChildrenEquiv (π : Equiv.Perm (Fin t)) (n : ℕ) (a : Fin t → ℕ) :
    { tr : TAryTree t // tr.numNodes = n ∧ tr.edgeCounts = a } ≃
      { tr : TAryTree t // tr.numNodes = n ∧ tr.edgeCounts = a ∘ π.symm } where
  toFun x := ⟨x.val.permuteChildren π, by
    refine ⟨by simp [x.property.1], ?_⟩
    rw [edgeCounts_permuteChildren, x.property.2]⟩
  invFun y := ⟨y.val.permuteChildren π⁻¹, by
    refine ⟨by simp [y.property.1], ?_⟩
    rw [edgeCounts_permuteChildren, y.property.2]
    ext i
    simp [Equiv.Perm.inv_def]⟩
  left_inv x := Subtype.ext (by
    change (x.val.permuteChildren π).permuteChildren π⁻¹ = x.val
    rw [← permuteChildren_mul, inv_mul_cancel, permuteChildren_one])
  right_inv y := Subtype.ext (by
    change (y.val.permuteChildren π⁻¹).permuteChildren π = y.val
    rw [← permuteChildren_mul, mul_inv_cancel, permuteChildren_one])

/-- Helper for node-dependent slot permutations along output-tree paths `p : List (Fin t)`. -/
def nodePermuteChildrenAux (σ : List (Fin t) → Equiv.Perm (Fin t)) (p : List (Fin t)) :
    TAryTree t → TAryTree t
  | .nil => .nil
  | .node cs => .node fun j ↦ nodePermuteChildrenAux σ (p ++ [j]) (cs ((σ p).symm j))

/-- Node-dependent slot permutation on a $t$-ary tree, applying `σ p` at each node path `p`. -/
def nodePermuteChildren (σ : List (Fin t) → Equiv.Perm (Fin t)) (tr : TAryTree t) : TAryTree t :=
  nodePermuteChildrenAux σ [] tr

/-- Unfolding formula for `TAryTree.nodePermuteChildren`. -/
theorem nodePermuteChildren_def (σ : List (Fin t) → Equiv.Perm (Fin t)) (tr : TAryTree t) :
    nodePermuteChildren σ tr = nodePermuteChildrenAux σ [] tr := rfl

@[simp]
theorem nodePermuteChildrenAux_nil (σ : List (Fin t) → Equiv.Perm (Fin t)) (p : List (Fin t)) :
    nodePermuteChildrenAux σ p .nil = .nil := rfl

@[simp]
theorem nodePermuteChildrenAux_eq_nil_iff (σ : List (Fin t) → Equiv.Perm (Fin t))
    (p : List (Fin t)) (tr : TAryTree t) :
    nodePermuteChildrenAux σ p tr = .nil ↔ tr = .nil := by
  cases tr <;> simp [nodePermuteChildrenAux]

@[simp]
theorem numNodes_nodePermuteChildrenAux (σ : List (Fin t) → Equiv.Perm (Fin t))
    (p : List (Fin t)) (tr : TAryTree t) :
    (nodePermuteChildrenAux σ p tr).numNodes = tr.numNodes := by
  induction tr generalizing p with
  | nil => rfl
  | node cs ih =>
    simp only [nodePermuteChildrenAux, numNodes_node]
    congr 1
    simp_rw [ih]
    exact (σ p).symm.sum_comp (fun i ↦ (cs i).numNodes)

@[simp]
theorem numNodes_nodePermuteChildren (σ : List (Fin t) → Equiv.Perm (Fin t)) (tr : TAryTree t) :
    (nodePermuteChildren σ tr).numNodes = tr.numNodes :=
  numNodes_nodePermuteChildrenAux σ [] tr

/-- Helper for the inverse of `nodePermuteChildrenAux` at output-tree path `p`. -/
def nodePermuteInvAux (σ : List (Fin t) → Equiv.Perm (Fin t)) (p : List (Fin t)) :
    TAryTree t → TAryTree t
  | .nil => .nil
  | .node cs => .node fun i ↦ nodePermuteInvAux σ (p ++ [σ p i]) (cs (σ p i))

theorem nodePermuteInvAux_nodePermuteChildrenAux (σ : List (Fin t) → Equiv.Perm (Fin t))
    (p : List (Fin t)) (tr : TAryTree t) :
    nodePermuteInvAux σ p (nodePermuteChildrenAux σ p tr) = tr := by
  induction tr generalizing p with
  | nil => rfl
  | node cs ih =>
    simp only [nodePermuteChildrenAux, nodePermuteInvAux, Equiv.symm_apply_apply]
    exact congrArg TAryTree.node (funext fun i ↦ ih i (p ++ [σ p i]))

theorem nodePermuteChildrenAux_nodePermuteInvAux (σ : List (Fin t) → Equiv.Perm (Fin t))
    (p : List (Fin t)) (tr : TAryTree t) :
    nodePermuteChildrenAux σ p (nodePermuteInvAux σ p tr) = tr := by
  induction tr generalizing p with
  | nil => rfl
  | node cs ih =>
    simp only [nodePermuteInvAux, nodePermuteChildrenAux, Equiv.apply_symm_apply]
    exact congrArg TAryTree.node (funext fun j ↦ ih j (p ++ [j]))

/-- Node-dependent edge-type multiplicity: at path `p`, edge type `i` sits at child slot
`(σ p) i`. -/
def permEdgeCountAux (σ : List (Fin t) → Equiv.Perm (Fin t)) (p : List (Fin t))
    (tr : TAryTree t) (i : Fin t) : ℕ :=
  match tr with
  | .nil => 0
  | .node cs =>
    (if cs (σ p i) = .nil then 0 else 1) +
      ∑ j : Fin t, permEdgeCountAux σ (p ++ [j]) (cs j) i

@[simp]
theorem permEdgeCountAux_nil (σ : List (Fin t) → Equiv.Perm (Fin t)) (p : List (Fin t))
    (i : Fin t) : permEdgeCountAux σ p .nil i = 0 := rfl

@[simp]
theorem permEdgeCountAux_node (σ : List (Fin t) → Equiv.Perm (Fin t)) (p : List (Fin t))
    (cs : Fin t → TAryTree t) (i : Fin t) :
    permEdgeCountAux σ p (.node cs) i =
      (if cs (σ p i) = .nil then 0 else 1) +
        ∑ j : Fin t, permEdgeCountAux σ (p ++ [j]) (cs j) i := rfl

/-- Node-dependent edge-type multiplicity profile of a $t$-ary tree under local slot
permutations `σ`. -/
def permEdgeCounts (σ : List (Fin t) → Equiv.Perm (Fin t)) (tr : TAryTree t) : Fin t → ℕ :=
  fun i ↦ permEdgeCountAux σ [] tr i

@[simp]
theorem permEdgeCounts_apply (σ : List (Fin t) → Equiv.Perm (Fin t)) (tr : TAryTree t) (i : Fin t) :
    permEdgeCounts σ tr i = permEdgeCountAux σ [] tr i := rfl

theorem permEdgeCountAux_nodePermuteChildrenAux (σ : List (Fin t) → Equiv.Perm (Fin t))
    (p : List (Fin t)) (tr : TAryTree t) (i : Fin t) :
    permEdgeCountAux σ p (nodePermuteChildrenAux σ p tr) i = tr.edgeCount i := by
  induction tr generalizing p with
  | nil => rfl
  | node cs ih =>
    simp only [nodePermuteChildrenAux, permEdgeCountAux, Equiv.symm_apply_apply,
      nodePermuteChildrenAux_eq_nil_iff, edgeCount_node]
    congr 1
    calc
      (∑ j : Fin t,
          permEdgeCountAux σ (p ++ [j])
            (nodePermuteChildrenAux σ (p ++ [j]) (cs ((σ p).symm j))) i)
        = ∑ j : Fin t, (cs ((σ p).symm j)).edgeCount i :=
          Finset.sum_congr rfl fun j _ ↦ ih ((σ p).symm j) (p ++ [j])
      _ = ∑ k : Fin t, (cs k).edgeCount i :=
          (Equiv.sum_comp (σ p).symm (fun k ↦ (cs k).edgeCount i))

/-- **Node-dependent permutation invariance:** even when different permutations `σ p ∈ S_t` are
applied at different internal nodes `p`, the bijection `nodePermuteChildren σ` identifies the set
of $t$-ary trees with `numNodes = n` and standard edge-type profile `a` with the set of trees having
`numNodes = n` and permuted edge-type profile `permEdgeCounts σ tr = a`. -/
def nodePermuteChildrenEquiv (σ : List (Fin t) → Equiv.Perm (Fin t)) (n : ℕ) (a : Fin t → ℕ) :
    { tr : TAryTree t // tr.numNodes = n ∧ tr.edgeCounts = a } ≃
      { tr : TAryTree t // tr.numNodes = n ∧ permEdgeCounts σ tr = a } where
  toFun x := ⟨nodePermuteChildren σ x.val, by
    refine ⟨by simp [x.property.1], ?_⟩
    ext i
    rw [permEdgeCounts, nodePermuteChildren, permEdgeCountAux_nodePermuteChildrenAux]
    exact congrFun x.property.2 i⟩
  invFun y := ⟨nodePermuteInvAux σ [] y.val, by
    have hinv : nodePermuteChildren σ (nodePermuteInvAux σ [] y.val) = y.val :=
      nodePermuteChildrenAux_nodePermuteInvAux σ [] y.val
    refine ⟨?_, ?_⟩
    · rw [← numNodes_nodePermuteChildren σ (nodePermuteInvAux σ [] y.val), hinv, y.property.1]
    · ext i
      have he := permEdgeCountAux_nodePermuteChildrenAux σ [] (nodePermuteInvAux σ [] y.val) i
      rw [← nodePermuteChildren_def, hinv] at he
      rw [edgeCounts_apply, ← he]
      exact congrFun y.property.2 i⟩
  left_inv x := Subtype.ext (nodePermuteInvAux_nodePermuteChildrenAux σ [] x.val)
  right_inv y := Subtype.ext (nodePermuteChildrenAux_nodePermuteInvAux σ [] y.val)

/-- In particular, node-dependent slot permutations preserve the exact count of $t$-ary trees by
internal-node count and edge-type multiplicities. -/
theorem fintypeCard_permEdgeCounts_eq (σ : List (Fin t) → Equiv.Perm (Fin t))
    (n : ℕ) (a : Fin t → ℕ) :
    Fintype.card { tr : TAryTree t // tr.numNodes = n ∧ permEdgeCounts σ tr = a } =
      Fintype.card { tr : TAryTree t // tr.numNodes = n ∧ tr.edgeCounts = a } :=
  (Fintype.card_congr (nodePermuteChildrenEquiv σ n a)).symm

end TAryTree

end Combinatorics

/-! ### Multivariate generating series and Lagrange–Bürmann enumeration -/

namespace PowerSeries

open Combinatorics Combinatorics.TAryTree

section StepPolyAndEdgeSeries

variable (t : ℕ) (R : Type*) [CommRing R]

/-- The edge-type weight monomial $\prod_{i=0}^{t-1} y_i^{a_i(T)} \in
\mathrm{MvPolynomial}\,(\mathrm{Fin}\,t)\,R$ associated to a $t$-ary tree `tr`. -/
noncomputable def tAryTreeWeight {t : ℕ} (tr : TAryTree t) :
    MvPolynomial (Fin t) R :=
  ∏ i : Fin t, (MvPolynomial.X i : MvPolynomial (Fin t) R) ^ (tr.edgeCount i)

/-- Unfolding formula for `PowerSeries.tAryTreeWeight`. -/
theorem tAryTreeWeight_def {t : ℕ} (tr : TAryTree t) :
    tAryTreeWeight R tr =
      ∏ i : Fin t, (MvPolynomial.X i : MvPolynomial (Fin t) R) ^ (tr.edgeCount i) := rfl

@[simp]
theorem tAryTreeWeight_nil {t : ℕ} :
    tAryTreeWeight R (.nil : TAryTree t) = 1 := by
  simp [tAryTreeWeight]

theorem tAryTreeWeight_node {t : ℕ} (cs : Fin t → TAryTree t) :
    tAryTreeWeight R (.node cs) =
      ∏ j : Fin t, (if cs j = .nil then 1
        else MvPolynomial.X j * tAryTreeWeight R (cs j)) := by
  unfold tAryTreeWeight
  simp_rw [edgeCount_node, pow_add]
  rw [Finset.prod_mul_distrib]
  have hswap :
      (∏ x : Fin t,
          (MvPolynomial.X x : MvPolynomial (Fin t) R) ^ ∑ j : Fin t, (cs j).edgeCount x) =
        ∏ j : Fin t, ∏ x : Fin t,
          (MvPolynomial.X x : MvPolynomial (Fin t) R) ^ (cs j).edgeCount x := by
    have h1 : ∀ x : Fin t,
        (MvPolynomial.X x : MvPolynomial (Fin t) R) ^ ∑ j : Fin t, (cs j).edgeCount x =
          ∏ j : Fin t, (MvPolynomial.X x : MvPolynomial (Fin t) R) ^ (cs j).edgeCount x :=
      fun x ↦ Finset.prod_pow_eq_pow_sum (s := Finset.univ)
        (f := fun j ↦ (cs j).edgeCount x) (MvPolynomial.X x) |>.symm
    simp_rw [h1]
    exact Finset.prod_comm
  rw [hswap, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  by_cases hj : cs j = .nil
  · simp [hj]
  · simp [hj]

/-- The multivariate generating series
$G(X; y_0, \dots, y_{t-1}) := \sum_{n \ge 1} X^n \sum_{|T| = n} \prod_{i=0}^{t-1} y_i^{a_i(T)}
\in (\mathrm{MvPolynomial}\,(\mathrm{Fin}\,t)\,R)\llbracket X \rrbracket$
counting nonempty ordered $t$-ary trees by internal nodes and edge types. -/
noncomputable def tAryTreeEdgeSeries : (MvPolynomial (Fin t) R)⟦X⟧ :=
  PowerSeries.mk fun n ↦
    if n = 0 then 0 else ∑ tr : { tr : TAryTree t // tr.numNodes = n }, tAryTreeWeight R tr.val

/-- Unfolding formula for `PowerSeries.tAryTreeEdgeSeries`. -/
theorem tAryTreeEdgeSeries_def :
    tAryTreeEdgeSeries t R =
      PowerSeries.mk fun n ↦
        if n = 0 then 0
        else ∑ tr : { tr : TAryTree t // tr.numNodes = n }, tAryTreeWeight R tr.val := rfl

@[simp, grind =]
theorem coeff_tAryTreeEdgeSeries_zero :
    coeff 0 (tAryTreeEdgeSeries t R) = 0 := by
  simp [tAryTreeEdgeSeries]

@[simp, grind =]
theorem coeff_tAryTreeEdgeSeries_succ (n : ℕ) :
    coeff (n + 1) (tAryTreeEdgeSeries t R) =
      ∑ tr : { tr : TAryTree t // tr.numNodes = n + 1 }, tAryTreeWeight R tr.val := by
  simp [tAryTreeEdgeSeries]

theorem coeff_tAryTreeEdgeSeries_of_pos {n : ℕ} (hn : 0 < n) :
    coeff n (tAryTreeEdgeSeries t R) =
      ∑ tr : { tr : TAryTree t // tr.numNodes = n }, tAryTreeWeight R tr.val := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact coeff_tAryTreeEdgeSeries_succ t R m

@[simp, grind =]
theorem constantCoeff_tAryTreeEdgeSeries :
    constantCoeff (tAryTreeEdgeSeries t R) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_tAryTreeEdgeSeries_zero]

/-- The Lagrange step series $\phi(X) := \prod_{i=0}^{t-1} (1 + y_i X) \in
(\mathrm{MvPolynomial}\,(\mathrm{Fin}\,t)\,R)\llbracket X \rrbracket$. -/
noncomputable def tAryTreeStepPoly : (MvPolynomial (Fin t) R)⟦X⟧ :=
  ∏ i : Fin t, (1 + C (MvPolynomial.X i : MvPolynomial (Fin t) R) * X)

/-- Unfolding formula for `PowerSeries.tAryTreeStepPoly`. -/
theorem tAryTreeStepPoly_def :
    tAryTreeStepPoly t R =
      ∏ i : Fin t, (1 + C (MvPolynomial.X i : MvPolynomial (Fin t) R) * X) := rfl

@[simp, grind =]
theorem constantCoeff_tAryTreeStepPoly :
    constantCoeff (tAryTreeStepPoly t R) = 1 := by
  simp [tAryTreeStepPoly]

theorem isUnit_constantCoeff_tAryTreeStepPoly :
    IsUnit (constantCoeff (tAryTreeStepPoly t R)) := by
  rw [constantCoeff_tAryTreeStepPoly]
  exact isUnit_one

theorem hasSubst_tAryTreeEdgeSeries : HasSubst (tAryTreeEdgeSeries t R) :=
  .of_constantCoeff_zero' (constantCoeff_tAryTreeEdgeSeries t R)

theorem subst_tAryTreeStepPoly :
    (tAryTreeStepPoly t R).subst (tAryTreeEdgeSeries t R) =
      ∏ i : Fin t,
        (1 + C (MvPolynomial.X i : MvPolynomial (Fin t) R) * tAryTreeEdgeSeries t R) := by
  have hT := hasSubst_tAryTreeEdgeSeries t R
  rw [tAryTreeStepPoly_def, ← coe_substAlgHom hT, map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [map_add, map_one, map_mul, coe_substAlgHom, subst_C, subst_X hT]
  rfl

private noncomputable def nodeSumChildrenEquiv (n : ℕ) :
    { tr : TAryTree t // tr.numNodes = n + 1 } ≃
      Σ k : { k : Fin t → ℕ // ∑ i : Fin t, k i = n },
        ∀ i : Fin t, { tr : TAryTree t // tr.numNodes = k.val i } where
  toFun tr :=
    match tr with
    | ⟨.nil, h⟩ => absurd h (by simp)
    | ⟨.node cs, h⟩ =>
      ⟨⟨fun i ↦ (cs i).numNodes, by
          simp only [numNodes_node] at h
          have h' : 1 + ∑ i : Fin t, (cs i).numNodes = 1 + n := h.trans (Nat.add_comm n 1)
          exact Nat.add_left_cancel h'⟩,
        fun i ↦ ⟨cs i, rfl⟩⟩
  invFun s :=
    ⟨.node fun i ↦ (s.2 i).val, by
      simp only [numNodes_node]
      have hsum : ∑ i : Fin t, (s.2 i).val.numNodes = ∑ i : Fin t, s.1.val i :=
        Finset.sum_congr rfl fun i _ ↦ (s.2 i).property
      rw [hsum, s.1.property, add_comm]⟩
  left_inv tr := by
    rcases tr with ⟨tr, h⟩
    cases tr with
    | nil => simp at h
    | node cs => rfl
  right_inv s := by
    rcases s with ⟨⟨k, hk⟩, f⟩
    have hfst : (⟨fun i ↦ (f i).val.numNodes, by
        have hsum : ∑ i : Fin t, (f i).val.numNodes = n := by
          simp_rw [fun i ↦ (f i).property]
          exact hk
        exact hsum⟩ : { k : Fin t → ℕ // ∑ i : Fin t, k i = n }) = ⟨k, hk⟩ := by
      ext i
      exact (f i).property
    refine Sigma.ext hfst (Function.hfunext rfl fun i j hij ↦ ?_)
    subst hij
    exact Subtype.heq_iff_coe_eq (fun _ ↦ by
      rw [show (⟨fun m ↦ (f m).val.numNodes, _⟩ : { k : Fin t → ℕ // ∑ m : Fin t, k m = n }).val i =
        k i from (f i).property]) |>.mpr rfl

private theorem coeff_one_add_X_mul_tAryTreeEdgeSeries (i : Fin t) (m : ℕ) :
    coeff m (1 + C (MvPolynomial.X i : MvPolynomial (Fin t) R) * tAryTreeEdgeSeries t R) =
      ∑ tr : { tr : TAryTree t // tr.numNodes = m },
        (if tr.val = .nil then 1 else MvPolynomial.X i * tAryTreeWeight R tr.val) := by
  cases m with
  | zero =>
    rw [map_add, coeff_one, ite_eq_left rfl, coeff_C_mul, coeff_tAryTreeEdgeSeries_zero,
      mul_zero, add_zero, Fintype.sum_unique]
    have hnil : (default : { tr : TAryTree t // tr.numNodes = 0 }).val = .nil := rfl
    rw [ite_eq_left hnil]
  | succ k =>
    rw [map_add, coeff_one, ite_eq_right (Nat.succ_ne_zero k), zero_add, coeff_C_mul,
      coeff_tAryTreeEdgeSeries_succ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun tr _ ↦ ?_
    have hne : tr.val ≠ .nil := (numNodes_pos_iff_ne_nil tr.val).mp (by omega)
    rw [ite_eq_right hne]

/-- **Functional equation for the $t$-ary tree edge-type series:**
$G(X; y_0, \dots, y_{t-1}) = X \prod_{i=0}^{t-1} (1 + y_i G(X; y_0, \dots, y_{t-1}))$. -/
theorem tAryTreeEdgeSeries_eq_X_mul_prod :
    tAryTreeEdgeSeries t R =
      X * ∏ i : Fin t,
        (1 + C (MvPolynomial.X i : MvPolynomial (Fin t) R) * tAryTreeEdgeSeries t R) := by
  ext m
  cases m with
  | zero => simp
  | succ n =>
    rw [coeff_tAryTreeEdgeSeries_succ, coeff_succ_X_mul, coeff_prod]
    let S := (Fintype.piFinset fun _ : Fin t ↦ Finset.range (n + 1)).filter
      (fun k : Fin t → ℕ ↦ ∑ i : Fin t, k i = n)
    have hS : ∀ k : Fin t → ℕ, k ∈ S ↔ ∑ i : Fin t, k i = n := by
      intro k
      simp only [S, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
        and_iff_right_iff_imp]
      intro hk i
      have hle : k i ≤ ∑ j : Fin t, k j :=
        Finset.single_le_sum (f := k) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      omega
    let eAnt : ↥((Finset.univ : Finset (Fin t)).finsuppAntidiag n) ≃ ↥S :=
      { toFun d := ⟨fun i ↦ d.val i, by
          have hd := Finset.mem_finsuppAntidiag.mp d.property
          rw [hS]
          simpa [Finsupp.sum_fintype] using hd.1⟩
        invFun k := ⟨Finsupp.equivFunOnFinite.symm k.val, by
          rw [Finset.mem_finsuppAntidiag]
          exact ⟨by simpa [Finsupp.sum_fintype] using
              (hS k.val).mp k.property, fun i _ ↦ Finset.mem_univ i⟩⟩
        left_inv d := by ext i; simp
        right_inv k := by ext i; rfl }
    have hprod_eq :
        (∑ d ∈ (Finset.univ : Finset (Fin t)).finsuppAntidiag n,
          ∏ i ∈ (Finset.univ : Finset (Fin t)),
            coeff (d i)
              (1 + C (MvPolynomial.X i : MvPolynomial (Fin t) R) * tAryTreeEdgeSeries t R)) =
        ∑ k : ↥S,
          ∏ i : Fin t,
            ∑ tr : { tr : TAryTree t // tr.numNodes = k.val i },
              (if tr.val = .nil then 1 else MvPolynomial.X i * tAryTreeWeight R tr.val) := by
      rw [← Finset.sum_coe_sort ((Finset.univ : Finset (Fin t)).finsuppAntidiag n)]
      refine Fintype.sum_equiv eAnt _ _ fun d ↦ Finset.prod_congr rfl fun i _ ↦ ?_
      exact coeff_one_add_X_mul_tAryTreeEdgeSeries t R i (d.val i)
    rw [hprod_eq]
    let eK : { k : Fin t → ℕ // ∑ i : Fin t, k i = n } ≃ ↥S :=
      { toFun k := ⟨k.val, (hS k.val).mpr k.property⟩
        invFun k := ⟨k.val, (hS k.val).mp k.property⟩
        left_inv _ := rfl
        right_inv _ := rfl }
    let equivAll : { tr : TAryTree t // tr.numNodes = n + 1 } ≃
        Σ k : ↥S, ∀ i : Fin t, { tr : TAryTree t // tr.numNodes = k.val i } :=
      (nodeSumChildrenEquiv (t := t) n).trans
        (Equiv.sigmaCongrLeft' eK)
    have hnode :
        (∑ tr : { tr : TAryTree t // tr.numNodes = n + 1 }, tAryTreeWeight R tr.val) =
          ∑ k : ↥S,
            ∑ f : (∀ i : Fin t, { tr : TAryTree t // tr.numNodes = k.val i }),
              ∏ i : Fin t,
                (if (f i).val =
                    .nil then 1 else MvPolynomial.X i * tAryTreeWeight R (f i).val) := by
      rw [← equivAll.symm.sum_comp,
        Fintype.sum_sigma (ι := ↥S)
          (α := fun k : ↥S ↦ ∀ i : Fin t, { tr : TAryTree t // tr.numNodes = k.val i })]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun f _ ↦ ?_
      have heqv : (equivAll.symm ⟨k, f⟩).val = TAryTree.node fun i ↦ (f i).val := rfl
      rw [heqv]
      exact tAryTreeWeight_node R (fun i ↦ (f i).val)
    rw [hnode]
    have hsum_eq :
        (∑ k : ↥S,
          ∑ f : (∀ i : Fin t, { tr : TAryTree t // tr.numNodes = k.val i }),
            ∏ i : Fin t,
              (if (f i).val = .nil then 1 else MvPolynomial.X i * tAryTreeWeight R (f i).val)) =
        ∑ k : ↥S,
          ∏ i : Fin t,
            ∑ tr : { tr : TAryTree t // tr.numNodes = k.val i },
              (if tr.val = .nil then 1 else MvPolynomial.X i * tAryTreeWeight R tr.val) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      exact (Fintype.prod_sum (fun i (tr : { tr : TAryTree t // tr.numNodes = k.val i }) ↦
        if tr.val = .nil then (1 : MvPolynomial (Fin t) R)
        else MvPolynomial.X i * tAryTreeWeight R tr.val)).symm
    rw [hsum_eq]

/-- Functional equation in Lagrange substitution form:
$G = X \cdot \phi(G)$ where $\phi(X) = \prod_{i=0}^{t-1} (1 + y_i X)$. -/
theorem tAryTreeEdgeSeries_eq_X_mul_subst :
    tAryTreeEdgeSeries t R = X * (tAryTreeStepPoly t R).subst (tAryTreeEdgeSeries t R) := by
  rw [subst_tAryTreeStepPoly]
  exact tAryTreeEdgeSeries_eq_X_mul_prod t R

/-- Identification of `tAryTreeEdgeSeries t R` with `PowerSeries.lagrangeSeries`. -/
theorem tAryTreeEdgeSeries_eq_lagrangeSeries :
    tAryTreeEdgeSeries t R =
      lagrangeSeries (tAryTreeStepPoly t R) (isUnit_constantCoeff_tAryTreeStepPoly t R) :=
  (eq_lagrangeSeries_iff (tAryTreeStepPoly t R)
    (isUnit_constantCoeff_tAryTreeStepPoly t R)).mpr
    ⟨constantCoeff_tAryTreeEdgeSeries t R, tAryTreeEdgeSeries_eq_X_mul_subst t R⟩

/-- Coefficient expansion of powers of `tAryTreeStepPoly`:
for every `N` and `k`, `[X^k] φ(X)^N = ∑_{a : Fin t → ℕ, ∑ a = k} ∏ i, C(N, a i) y_i^{a i}`. -/
theorem coeff_tAryTreeStepPoly_pow (N k : ℕ) :
    coeff k (tAryTreeStepPoly t R ^ N) =
      ∑ a ∈ (Fintype.piFinset fun _ : Fin t ↦ Finset.range (k + 1)).filter
          (fun f : Fin t → ℕ ↦ ∑ i : Fin t, f i = k),
        ∏ i : Fin t, (N.choose (a i) : MvPolynomial (Fin t) R) * (MvPolynomial.X i) ^ (a i) := by
  have hpow : tAryTreeStepPoly t R ^ N =
      ∏ i : Fin t, (1 + C (MvPolynomial.X i : MvPolynomial (Fin t) R) * X) ^ N := by
    rw [tAryTreeStepPoly_def, Finset.prod_pow]
  have hsingle : ∀ (i : Fin t) (d : ℕ),
      coeff d ((1 + C (MvPolynomial.X i : MvPolynomial (Fin t) R) * X) ^ N) =
        (N.choose d : MvPolynomial (Fin t) R) * (MvPolynomial.X i) ^ d := by
    intro i d
    have hbin : (1 + C (MvPolynomial.X i : MvPolynomial (Fin t) R) * X) ^ N =
        ∑ r ∈ Finset.range (N + 1),
          (C (N.choose r : MvPolynomial (Fin t) R) *
            (C (MvPolynomial.X i : MvPolynomial (Fin t) R) * X) ^ r) := by
      rw [add_comm, add_pow]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [one_pow, mul_one, mul_comm, map_natCast]
    rw [hbin, map_sum]
    have hterm : ∀ r ∈ Finset.range (N + 1),
        coeff d (C (N.choose r : MvPolynomial (Fin t) R) *
          (C (MvPolynomial.X i : MvPolynomial (Fin t) R) * X) ^ r) =
          if r = d then (N.choose d : MvPolynomial (Fin t) R) * (MvPolynomial.X i) ^ d else 0 := by
      intro r _
      rw [mul_pow, ← map_pow, ← mul_assoc, ← map_mul, coeff_C_mul_X_pow]
      by_cases hrd : r = d
      · subst hrd; simp [mul_comm]
      · simp [hrd, Ne.symm hrd]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    by_cases hd : d ∈ Finset.range (N + 1)
    · rw [ite_eq_left hd]
    · rw [ite_eq_right hd]
      have hlt : N < d := by simpa [Finset.mem_range] using hd
      simp [Nat.choose_eq_zero_of_lt hlt]
  rw [hpow, coeff_prod]
  simp_rw [hsingle]
  let S := (Fintype.piFinset fun _ : Fin t ↦ Finset.range (k + 1)).filter
    (fun f : Fin t → ℕ ↦ ∑ i : Fin t, f i = k)
  let e : ↥((Finset.univ : Finset (Fin t)).finsuppAntidiag k) ≃ ↥S :=
    { toFun d := ⟨fun i ↦ d.val i, by
        have hd := Finset.mem_finsuppAntidiag.mp d.property
        have hsum : ∑ i : Fin t, d.val i = k := by simpa [Finsupp.sum_fintype] using hd.1
        refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_range.mpr ?_,
          hsum⟩
        have hle : d.val i ≤ ∑ j : Fin t, d.val j :=
          Finset.single_le_sum (f := fun j ↦ d.val j) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
        omega⟩
      invFun f := ⟨Finsupp.equivFunOnFinite.symm f.val, by
        have hf := Finset.mem_filter.mp f.property
        rw [Finset.mem_finsuppAntidiag]
        exact ⟨by simpa [Finsupp.sum_fintype] using hf.2, fun i _ ↦ Finset.mem_univ i⟩⟩
      left_inv d := by ext i; simp
      right_inv f := by ext i; rfl }
  rw [← Finset.sum_coe_sort ((Finset.univ : Finset (Fin t)).finsuppAntidiag k),
    ← Finset.sum_coe_sort S]
  exact Fintype.sum_equiv e _ _ fun _ ↦ rfl

/-- Multivariate coefficient of `tAryTreeEdgeSeries t R` at monomial `a : Fin t → ℕ` and
`X`-degree `n`: equals the cardinality of trees with `numNodes = n` and `edgeCounts = a` (for
`0 < n`). -/
theorem mvCoeff_coeff_tAryTreeEdgeSeries {n : ℕ} (hn : 0 < n) (a : Fin t → ℕ) :
    (coeff n (tAryTreeEdgeSeries t R)).coeff (Finsupp.equivFunOnFinite.symm a) =
      (Fintype.card { tr : TAryTree t // tr.numNodes = n ∧ tr.edgeCounts = a } : R) := by
  rw [coeff_tAryTreeEdgeSeries_of_pos t R hn, MvPolynomial.coeff_sum]
  have hterm : ∀ tr : { tr : TAryTree t // tr.numNodes = n },
      (tAryTreeWeight R tr.val).coeff (Finsupp.equivFunOnFinite.symm a) =
        if tr.val.edgeCounts = a then (1 : R) else 0 := by
    intro tr
    have hmon : tAryTreeWeight R tr.val =
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm tr.val.edgeCounts) (1 : R) := by
      rw [tAryTreeWeight_def, MvPolynomial.monomial_eq, map_one, one_mul]
      simp [Finsupp.prod_fintype, edgeCounts_apply]
    rw [hmon, MvPolynomial.coeff_monomial]
    by_cases ha : tr.val.edgeCounts = a
    · have heq : Finsupp.equivFunOnFinite.symm a =
          Finsupp.equivFunOnFinite.symm tr.val.edgeCounts := by rw [ha]
      rw [ite_eq_left heq, ite_eq_left ha]
    · have heq : Finsupp.equivFunOnFinite.symm a ≠
          Finsupp.equivFunOnFinite.symm tr.val.edgeCounts :=
        fun h ↦ ha (Finsupp.equivFunOnFinite.symm.injective h.symm)
      rw [ite_eq_right heq, ite_eq_right ha]
  simp_rw [hterm]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 1
  let e : { x : { tr : TAryTree t // tr.numNodes = n } // x.val.edgeCounts = a } ≃
      { tr : TAryTree t // tr.numNodes = n ∧ tr.edgeCounts = a } :=
    { toFun x := ⟨x.val.val, x.val.property, x.property⟩
      invFun y := ⟨⟨y.val, y.property.1⟩, y.property.2⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  rw [← Fintype.card_subtype]
  exact Fintype.card_congr e

/-- Multivariate coefficient of `tAryTreeStepPoly t R ^ N` at `X`-degree `k` and monomial `a`:
equals `∏ i, N.choose (a i)` when `∑ i, a i = k`, and `0` otherwise. -/
theorem mvCoeff_coeff_tAryTreeStepPoly_pow (N k : ℕ) (a : Fin t → ℕ) :
    (coeff k (tAryTreeStepPoly t R ^ N)).coeff (Finsupp.equivFunOnFinite.symm a) =
      if ∑ i : Fin t, a i = k then
        ((∏ i : Fin t, N.choose (a i) : ℕ) : R)
      else 0 := by
  rw [coeff_tAryTreeStepPoly_pow, MvPolynomial.coeff_sum]
  let S := (Fintype.piFinset fun _ : Fin t ↦ Finset.range (k + 1)).filter
    (fun f : Fin t → ℕ ↦ ∑ i : Fin t, f i = k)
  have hterm : ∀ g ∈ S,
      (∏ i : Fin t, (N.choose (g i) : MvPolynomial (Fin t) R) *
          (MvPolynomial.X i) ^ (g i)).coeff (Finsupp.equivFunOnFinite.symm a) =
        if g = a then ((∏ i : Fin t, N.choose (a i) : ℕ) : R) else 0 := by
    intro g _
    have hprod :
        (∏ i : Fin t, (N.choose (g i) : MvPolynomial (Fin t) R) *
            (MvPolynomial.X i) ^ (g i)) =
          MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm g)
            ((∏ i : Fin t, N.choose (g i) : ℕ) : R) := by
      rw [Finset.prod_mul_distrib, MvPolynomial.monomial_eq, map_natCast, Nat.cast_prod]
      simp [Finsupp.prod_fintype]
    rw [hprod, MvPolynomial.coeff_monomial]
    by_cases hga : g = a
    · subst hga
      rw [ite_eq_left rfl, ite_eq_left rfl]
    · have heq : Finsupp.equivFunOnFinite.symm a ≠ Finsupp.equivFunOnFinite.symm g :=
        fun h ↦ hga (Finsupp.equivFunOnFinite.symm.injective h.symm)
      rw [ite_eq_right heq, ite_eq_right hga]
  rw [Finset.sum_congr rfl hterm]
  split_ifs with ha
  · have haMem : a ∈ S := by
      refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_range.mpr ?_, ha⟩
      have hle : a i ≤ ∑ j : Fin t, a j :=
        Finset.single_le_sum (f := a) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      omega
    rw [Finset.sum_eq_single a]
    · simp
    · intro g _ hne
      exact ite_eq_right hne
    · intro hnot
      exact absurd haMem hnot
  · apply Finset.sum_eq_zero
    intro g hg
    exact ite_eq_right (fun heq ↦ ha (by rw [← heq]; exact (Finset.mem_filter.mp hg).2))

/-- **Lagrange–Bürmann power formula for `tAryTreeEdgeSeries`:**
for $1 \le m \le n$, $n \cdot [X^n] G(X; y)^m = m \cdot [X^{n - m}] \phi(X)^n$. -/
theorem nsmul_coeff_tAryTreeEdgeSeries_pow {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    n • coeff n (tAryTreeEdgeSeries t R ^ m) =
      m • coeff (n - m) (tAryTreeStepPoly t R ^ n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [tAryTreeEdgeSeries_eq_lagrangeSeries t R]
  exact nsmul_coeff_succ_lagrangeSeries_pow (tAryTreeStepPoly t R)
    (isUnit_constantCoeff_tAryTreeStepPoly t R) hm hmn

/-- Coefficient of `tAryTreeEdgeSeries t R ^ m` at `X^n`: sums the edge-type monomials of all
`m`-tuples of nonempty $t$-ary trees with total internal nodes `n`. -/
theorem coeff_tAryTreeEdgeSeries_pow (m n : ℕ) :
    coeff n (tAryTreeEdgeSeries t R ^ m) =
      ∑ fs ∈ (Fintype.piFinset fun _ : Fin m ↦ Finset.Icc 1 n).filter
          (fun d : Fin m → ℕ ↦ ∑ r : Fin m, d r = n),
        ∏ r : Fin m, coeff (fs r) (tAryTreeEdgeSeries t R) := by
  have hprod : tAryTreeEdgeSeries t R ^ m = ∏ _ : Fin m, tAryTreeEdgeSeries t R := by
    simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hprod, coeff_prod]
  let S := (Fintype.piFinset fun _ : Fin m ↦ Finset.Icc 1 n).filter
    (fun d : Fin m → ℕ ↦ ∑ r : Fin m, d r = n)
  let A := (Finset.univ : Finset (Fin m)).finsuppAntidiag n
  have hzero : ∀ d ∈ A, (fun r : Fin m ↦ d r) ∉ S →
      ∏ r : Fin m, coeff (d r) (tAryTreeEdgeSeries t R) = 0 := by
    intro d hd hnot
    have hsum : ∑ r : Fin m, d r = n := by
      simpa [Finsupp.sum_fintype] using (Finset.mem_finsuppAntidiag.mp hd).1
    have hmem_Icc : ∃ r : Fin m, d r ∉ Finset.Icc 1 n := by
      by_contra hall
      push Not at hall
      exact hnot (Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr hall, hsum⟩)
    obtain ⟨r₀, hr₀⟩ := hmem_Icc
    have hle : d r₀ ≤ n := by
      have h1 : d r₀ ≤ ∑ r : Fin m, d r :=
        Finset.single_le_sum (f := fun r ↦ d r) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r₀)
      omega
    have hz : d r₀ = 0 := by
      simp only [Finset.mem_Icc, not_and_or, not_le] at hr₀
      rcases hr₀ with hlt | hgt <;> omega
    refine Finset.prod_eq_zero (Finset.mem_univ r₀) ?_
    rw [hz, coeff_tAryTreeEdgeSeries_zero]
  rw [← Finset.sum_filter_of_ne (p := fun d : Fin m →₀ ℕ ↦ (fun r : Fin m ↦ d r) ∈ S)
    (fun d hd hne ↦ by by_contra hnot; exact hne (hzero d hd hnot))]
  let e : ↥(A.filter fun d ↦ (fun r : Fin m ↦ d r) ∈ S) ≃ ↥S :=
    { toFun d := ⟨fun r ↦ d.val r, (Finset.mem_filter.mp d.property).2⟩
      invFun d := ⟨Finsupp.equivFunOnFinite.symm d.val, by
        have hd := Finset.mem_filter.mp d.property
        rw [Finset.mem_filter, Finset.mem_finsuppAntidiag]
        exact ⟨⟨by simpa [Finsupp.sum_fintype] using hd.2, fun r _ ↦ Finset.mem_univ r⟩,
            d.property⟩⟩
      left_inv d := by ext r; simp
      right_inv d := by ext r; rfl }
  rw [← Finset.sum_coe_sort (A.filter fun d ↦ (fun r : Fin m ↦ d r) ∈ S),
    ← Finset.sum_coe_sort S]
  exact Fintype.sum_equiv e _ _ fun _ ↦ rfl

end StepPolyAndEdgeSeries

end PowerSeries

namespace Combinatorics

namespace TAryTree

open PowerSeries

/-- Finiteness for `m`-tuples of nonempty $t$-ary trees with total internal nodes `n`. -/
instance instFiniteTupleNonemptyNumNodesEq (t m n : ℕ) :
    Finite { fs : Fin m → TAryTree t //
      (∀ r : Fin m, fs r ≠ .nil) ∧ (∑ r : Fin m, (fs r).numNodes) = n } := by
  let f : { fs : Fin m → TAryTree t //
        (∀ r : Fin m, fs r ≠ .nil) ∧ (∑ r : Fin m, (fs r).numNodes) = n } →
      (Fin m → { tr : TAryTree t // tr.numNodes ≤ n }) :=
    fun fs r ↦ ⟨fs.val r, by
      have hle : (fs.val r).numNodes ≤ ∑ s : Fin m, (fs.val s).numNodes :=
        Finset.single_le_sum (f := fun s ↦ (fs.val s).numNodes) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ r)
      omega⟩
  refine Finite.of_injective f ?_
  intro x y hxy
  ext r
  exact congrArg Subtype.val (congrFun hxy r)

noncomputable instance instFintypeTupleNonemptyNumNodesEq (t m n : ℕ) :
    Fintype { fs : Fin m → TAryTree t //
      (∀ r : Fin m, fs r ≠ .nil) ∧ (∑ r : Fin m, (fs r).numNodes) = n } :=
  Fintype.ofFinite _

/-- Finiteness for `m`-tuples of nonempty $t$-ary trees with fixed total internal nodes `n` and
edge-count vector `b`. -/
instance instFiniteTupleNonemptyEdgeCountsEq (t m n : ℕ) (b : Fin t → ℕ) :
    Finite { fs : Fin m → TAryTree t //
      (∀ r : Fin m, fs r ≠ .nil) ∧
      (∑ r : Fin m, (fs r).numNodes) = n ∧
      (fun i ↦ ∑ r : Fin m, (fs r).edgeCount i) = b } :=
  Finite.of_injective
    (fun x : { fs : Fin m → TAryTree t //
      (∀ r : Fin m, fs r ≠ .nil) ∧
      (∑ r : Fin m, (fs r).numNodes) = n ∧
      (fun i ↦ ∑ r : Fin m, (fs r).edgeCount i) = b } ↦
      (⟨x.val, x.property.1, x.property.2.1⟩ : { fs : Fin m → TAryTree t //
        (∀ r : Fin m, fs r ≠ .nil) ∧ (∑ r : Fin m, (fs r).numNodes) = n }))
    (fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h))

noncomputable instance instFintypeTupleNonemptyEdgeCountsEq (t m n : ℕ) (b : Fin t → ℕ) :
    Fintype { fs : Fin m → TAryTree t //
      (∀ r : Fin m, fs r ≠ .nil) ∧
      (∑ r : Fin m, (fs r).numNodes) = n ∧
      (fun i ↦ ∑ r : Fin m, (fs r).edgeCount i) = b } :=
  Fintype.ofFinite _

private noncomputable def tupleDecompEquiv (t m n : ℕ) :
    { fs : Fin m → TAryTree t //
        (∀ r : Fin m, fs r ≠ .nil) ∧ (∑ r : Fin m, (fs r).numNodes) = n } ≃
      Σ d : ↥((Fintype.piFinset fun _ : Fin m ↦ Finset.Icc 1 n).filter
          (fun d : Fin m → ℕ ↦ ∑ r : Fin m, d r = n)),
        ∀ r : Fin m, { tr : TAryTree t // tr.numNodes = d.val r } where
  toFun fs :=
    ⟨⟨fun r ↦ (fs.val r).numNodes, by
        refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun r ↦ Finset.mem_Icc.mpr ?_,
          fs.property.2⟩
        have hpos : 0 < (fs.val r).numNodes := (numNodes_pos_iff_ne_nil _).mpr (fs.property.1 r)
        have hle : (fs.val r).numNodes ≤ ∑ s : Fin m, (fs.val s).numNodes :=
          Finset.single_le_sum (f := fun s ↦ (fs.val s).numNodes) (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_univ r)
        omega⟩,
      fun r ↦ ⟨fs.val r, rfl⟩⟩
  invFun s :=
    ⟨fun r ↦ (s.2 r).val, by
      have hd := Finset.mem_filter.mp s.1.property
      have hIcc := Fintype.mem_piFinset.mp hd.1
      refine ⟨fun r ↦ ?_, ?_⟩
      · rw [← numNodes_pos_iff_ne_nil, (s.2 r).property]
        exact (Finset.mem_Icc.mp (hIcc r)).1
      · simp_rw [fun r ↦ (s.2 r).property]
        exact hd.2⟩
  left_inv _ := rfl
  right_inv s := by
    rcases s with ⟨⟨d, hd⟩, f⟩
    have hfst : (⟨fun r ↦ (f r).val.numNodes, by
        refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun r ↦ Finset.mem_Icc.mpr ?_,
          by simp_rw [fun r ↦ (f r).property]; exact (Finset.mem_filter.mp hd).2⟩
        have hpos : 0 < (f r).val.numNodes := by
          rw [(f r).property]
          exact (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hd).1 r)).1
        have hle : (f r).val.numNodes ≤ ∑ s : Fin m, (f s).val.numNodes :=
          Finset.single_le_sum (f := fun s ↦ (f s).val.numNodes) (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_univ r)
        have hsum : ∑ s : Fin m, (f s).val.numNodes = n := by
          simp_rw [fun s ↦ (f s).property]
          exact (Finset.mem_filter.mp hd).2
        omega⟩ : ↥((Fintype.piFinset fun _ : Fin m ↦ Finset.Icc 1 n).filter
          (fun d : Fin m → ℕ ↦ ∑ r : Fin m, d r = n))) = ⟨d, hd⟩ := by
      ext r
      exact (f r).property
    refine Sigma.ext hfst (Function.hfunext rfl fun r r' hr ↦ ?_)
    subst hr
    exact Subtype.heq_iff_coe_eq (fun _ ↦ by
      rw [show (⟨fun s ↦ (f s).val.numNodes, _⟩ : ↥((Fintype.piFinset _).filter _)).val r = d r from
        (f r).property]) |>.mpr rfl

private theorem mvCoeff_coeff_tAryTreeEdgeSeries_pow {t : ℕ} (R : Type*) [CommRing R]
    (m n : ℕ) (b : Fin t → ℕ) :
    (coeff n (tAryTreeEdgeSeries t R ^ m)).coeff (Finsupp.equivFunOnFinite.symm b) =
      (Fintype.card { fs : Fin m → TAryTree t //
        (∀ r : Fin m, fs r ≠ .nil) ∧
        (∑ r : Fin m, (fs r).numNodes) = n ∧
        (fun i ↦ ∑ r : Fin m, (fs r).edgeCount i) = b } : R) := by
  let S := (Fintype.piFinset fun _ : Fin m ↦ Finset.Icc 1 n).filter
    (fun d : Fin m → ℕ ↦ ∑ r : Fin m, d r = n)
  have hcoeff : coeff n (tAryTreeEdgeSeries t R ^ m) =
      ∑ fs : { fs : Fin m → TAryTree t //
          (∀ r : Fin m, fs r ≠ .nil) ∧ (∑ r : Fin m, (fs r).numNodes) = n },
        ∏ i : Fin t, (MvPolynomial.X i : MvPolynomial (Fin t) R) ^
          (∑ r : Fin m, (fs.val r).edgeCount i) := by
    rw [coeff_tAryTreeEdgeSeries_pow]
    have hsum_eq :
        (∑ d ∈ S, ∏ r : Fin m, coeff (d r) (tAryTreeEdgeSeries t R)) =
          ∑ d : ↥S, ∑ f : (∀ r : Fin m, { tr : TAryTree t // tr.numNodes = d.val r }),
            ∏ r : Fin m, tAryTreeWeight R (f r).val := by
      rw [← Finset.sum_coe_sort S]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      have hpos : ∀ r : Fin m, 0 < d.val r := fun r ↦
        (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp d.property).1 r)).1
      simp_rw [fun r ↦ coeff_tAryTreeEdgeSeries_of_pos t R (hpos r)]
      exact Fintype.prod_sum (fun r (tr : { tr : TAryTree t // tr.numNodes = d.val r }) ↦
        tAryTreeWeight R tr.val)
    have hsigma :
        (∑ d : ↥S, ∑ f : (∀ r : Fin m, { tr : TAryTree t // tr.numNodes = d.val r }),
            ∏ r : Fin m, tAryTreeWeight R (f r).val) =
          ∑ x : (Σ d : ↥S, ∀ r : Fin m, { tr : TAryTree t // tr.numNodes = d.val r }),
            ∏ r : Fin m, tAryTreeWeight R (x.2 r).val :=
      (Fintype.sum_sigma (f := fun x : (Σ d : ↥S,
          ∀ r : Fin m, { tr : TAryTree t // tr.numNodes = d.val r }) ↦
        ∏ r : Fin m, tAryTreeWeight R (x.2 r).val)).symm
    rw [hsum_eq, hsigma, ← (tupleDecompEquiv t m n).sum_comp]
    refine Finset.sum_congr rfl fun fs _ ↦ ?_
    simp only [tupleDecompEquiv, Equiv.coe_fn_mk, tAryTreeWeight_def]
    rw [Finset.prod_comm (f := fun (r : Fin m) (i : Fin t) ↦
      (MvPolynomial.X i : MvPolynomial (Fin t) R) ^ (fs.val r).edgeCount i)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    exact Finset.prod_pow_eq_pow_sum (s := Finset.univ)
      (f := fun r ↦ (fs.val r).edgeCount i) (MvPolynomial.X i : MvPolynomial (Fin t) R)
  rw [hcoeff, MvPolynomial.coeff_sum]
  have hterm : ∀ fs : { fs : Fin m → TAryTree t //
        (∀ r : Fin m, fs r ≠ .nil) ∧ (∑ r : Fin m, (fs r).numNodes) = n },
      (∏ i : Fin t, (MvPolynomial.X i : MvPolynomial (Fin t) R) ^
          (∑ r : Fin m, (fs.val r).edgeCount i)).coeff (Finsupp.equivFunOnFinite.symm b) =
        if (fun i ↦ ∑ r : Fin m, (fs.val r).edgeCount i) = b then (1 : R) else 0 := by
    intro fs
    let c : Fin t → ℕ := fun i ↦ ∑ r : Fin m, (fs.val r).edgeCount i
    have hmon :
        (∏ i : Fin t, (MvPolynomial.X i : MvPolynomial (Fin t) R) ^ c i) =
          MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm c) (1 : R) := by
      rw [MvPolynomial.monomial_eq, map_one, one_mul]
      simp [Finsupp.prod_fintype, c]
    rw [hmon, MvPolynomial.coeff_monomial]
    by_cases hc : c = b
    · have heq : Finsupp.equivFunOnFinite.symm b = Finsupp.equivFunOnFinite.symm c := by rw [hc]
      rw [ite_eq_left heq, ite_eq_left hc]
    · have heq : Finsupp.equivFunOnFinite.symm b ≠ Finsupp.equivFunOnFinite.symm c :=
        fun h ↦ hc (Finsupp.equivFunOnFinite.symm.injective h.symm)
      rw [ite_eq_right heq, ite_eq_right hc]
  simp_rw [hterm]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 1
  let e : { fs : { fs : Fin m → TAryTree t //
        (∀ r : Fin m, fs r ≠ .nil) ∧ (∑ r : Fin m, (fs r).numNodes) = n } //
        (fun i ↦ ∑ r : Fin m, (fs.val r).edgeCount i) = b } ≃
      { fs : Fin m → TAryTree t //
        (∀ r : Fin m, fs r ≠ .nil) ∧
        (∑ r : Fin m, (fs r).numNodes) = n ∧
        (fun i ↦ ∑ r : Fin m, (fs r).edgeCount i) = b } :=
    { toFun x := ⟨x.val.val, x.val.property.1, x.val.property.2, x.property⟩
      invFun y := ⟨⟨y.val, y.property.1, y.property.2.1⟩, y.property.2.2⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  rw [← Fintype.card_subtype]
  exact Fintype.card_congr e

/-- **Exact $m$-tuple Lagrange–Bürmann edge-type enumeration formula:**
for $1 \le m \le n$ and any edge-count vector $b : \mathrm{Fin}\,t \to \mathbb{N}$ with
$\sum_i b_i = n - m$, the number of $m$-tuples $(T_1, \dots, T_m)$ of nonempty $t$-ary trees with
$\sum_{r=1}^m |V_{\mathrm{int}}(T_r)| = n$ and total edge-type vector $b$ satisfies
$n \cdot \#\{\dots\} = m \cdot \prod_{i=0}^{t-1} \binom{n}{b_i}$. -/
theorem mul_fintypeCard_tuple_edgeCounts_eq {t m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (b : Fin t → ℕ) (hb : ∑ i : Fin t, b i = n - m) :
    n * Fintype.card { fs : Fin m → TAryTree t //
        (∀ r : Fin m, fs r ≠ .nil) ∧
        (∑ r : Fin m, (fs r).numNodes) = n ∧
        (fun i ↦ ∑ r : Fin m, (fs r).edgeCount i) = b } =
      m * ∏ i : Fin t, n.choose (b i) := by
  have hlag := congrArg
    (fun p : MvPolynomial (Fin t) ℤ ↦ p.coeff (Finsupp.equivFunOnFinite.symm b))
    (nsmul_coeff_tAryTreeEdgeSeries_pow t ℤ hm hmn)
  change (n • coeff n (tAryTreeEdgeSeries t ℤ ^ m)).coeff (Finsupp.equivFunOnFinite.symm b) =
    (m • coeff (n - m) (tAryTreeStepPoly t ℤ ^ n)).coeff (Finsupp.equivFunOnFinite.symm b) at hlag
  rw [AddMonoidAlgebra.coeff_smul, AddMonoidAlgebra.coeff_smul,
    smul_apply, smul_apply,
    mvCoeff_coeff_tAryTreeEdgeSeries_pow ℤ m n b,
    mvCoeff_coeff_tAryTreeStepPoly_pow, ite_eq_left hb,
    nsmul_eq_mul, nsmul_eq_mul] at hlag
  exact_mod_cast hlag

/-- **Exact divisibility for $m$-tuple binomial products:** when $1 \le m \le n$ and
$\sum_i b_i = n - m$, $n$ divides $m \prod_{i=0}^{t-1} \binom{n}{b_i}$. -/
theorem dvd_mul_prod_choose {t m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (b : Fin t → ℕ) (hb : ∑ i : Fin t, b i = n - m) :
    n ∣ m * ∏ i : Fin t, n.choose (b i) :=
  ⟨_, (mul_fintypeCard_tuple_edgeCounts_eq hm hmn b hb).symm⟩

/-- Quotient form for $m$-tuples of nonempty $t$-ary trees with $1 \le m \le n$ and
$\sum_i b_i = n - m$:
$\#\{\dots\} = \bigl(m \prod_{i=0}^{t-1} \binom{n}{b_i}\bigr) / n$. -/
theorem fintypeCard_tuple_edgeCounts_eq_div {t m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (b : Fin t → ℕ) (hb : ∑ i : Fin t, b i = n - m) :
    Fintype.card { fs : Fin m → TAryTree t //
        (∀ r : Fin m, fs r ≠ .nil) ∧
        (∑ r : Fin m, (fs r).numNodes) = n ∧
        (fun i ↦ ∑ r : Fin m, (fs r).edgeCount i) = b } =
      (m * ∏ i : Fin t, n.choose (b i)) / n := by
  have h := mul_fintypeCard_tuple_edgeCounts_eq hm hmn b hb
  rw [← h, Nat.mul_div_cancel_left _ (by omega)]

/-- **Exact single-tree Lagrange–Bürmann edge-type enumeration formula:**
for $n \ge 1$ and any edge-count vector $a : \mathrm{Fin}\,t \to \mathbb{N}$ with
$\sum_{i=0}^{t-1} a_i = n - 1$, the number of ordered $t$-ary trees with $n$ internal nodes and
edge-type profile $a$ satisfies $n \cdot \#\{\dots\} = \prod_{i=0}^{t-1} \binom{n}{a_i}$. -/
theorem mul_fintypeCard_edgeCounts_eq_prod_choose {t n : ℕ} (hn : 1 ≤ n)
    (a : Fin t → ℕ) (ha : ∑ i : Fin t, a i = n - 1) :
    n * Fintype.card { tr : TAryTree t // tr.numNodes = n ∧ tr.edgeCounts = a } =
      ∏ i : Fin t, n.choose (a i) := by
  have hlag := congrArg
    (fun p : MvPolynomial (Fin t) ℤ ↦ p.coeff (Finsupp.equivFunOnFinite.symm a))
    (nsmul_coeff_tAryTreeEdgeSeries_pow t ℤ (le_refl 1) hn)
  rw [pow_one, one_smul] at hlag
  change (n • coeff n (tAryTreeEdgeSeries t ℤ)).coeff (Finsupp.equivFunOnFinite.symm a) =
    (coeff (n - 1) (tAryTreeStepPoly t ℤ ^ n)).coeff (Finsupp.equivFunOnFinite.symm a) at hlag
  rw [AddMonoidAlgebra.coeff_smul, smul_apply,
    mvCoeff_coeff_tAryTreeEdgeSeries t ℤ hn a,
    mvCoeff_coeff_tAryTreeStepPoly_pow, ite_eq_left ha,
    nsmul_eq_mul] at hlag
  exact_mod_cast hlag

/-- Exact divisibility $n \mid \prod_{i=0}^{t-1} \binom{n}{a_i}$ whenever $n \ge 1$ and
$\sum_i a_i = n - 1$. -/
theorem dvd_prod_choose_of_sum_eq {t n : ℕ} (hn : 1 ≤ n)
    (a : Fin t → ℕ) (ha : ∑ i : Fin t, a i = n - 1) :
    n ∣ ∏ i : Fin t, n.choose (a i) :=
  ⟨_, (mul_fintypeCard_edgeCounts_eq_prod_choose hn a ha).symm⟩

/-- Quotient form for single $t$-ary trees: for $n \ge 1$ and $\sum_i a_i = n - 1$,
$\#\{T : \mathrm{TAryTree}\,t \mid |V_{\mathrm{int}}(T)| = n \wedge \mathrm{edgeCounts}(T) = a\}
= \bigl(\prod_{i=0}^{t-1} \binom{n}{a_i}\bigr) / n$. -/
theorem fintypeCard_edgeCounts_eq_div {t n : ℕ} (hn : 1 ≤ n)
    (a : Fin t → ℕ) (ha : ∑ i : Fin t, a i = n - 1) :
    Fintype.card { tr : TAryTree t // tr.numNodes = n ∧ tr.edgeCounts = a } =
      (∏ i : Fin t, n.choose (a i)) / n := by
  have h := mul_fintypeCard_edgeCounts_eq_prod_choose hn a ha
  rw [← h, Nat.mul_div_cancel_left _ (by omega)]

/-- Specialization to rational/field division form in any commutative $\mathbb{Q}$-algebra `R`. -/
theorem cast_fintypeCard_edgeCounts_eq {t : ℕ} {R : Type*} [CommRing R] [Algebra ℚ R]
    {n : ℕ} (hn : 1 ≤ n) (a : Fin t → ℕ) (ha : ∑ i : Fin t, a i = n - 1) :
    (Fintype.card { tr : TAryTree t // tr.numNodes = n ∧ tr.edgeCounts = a } : R) =
      algebraMap ℚ R (1 / (n : ℚ)) * ((∏ i : Fin t, n.choose (a i) : ℕ) : R) := by
  have hnR : ((n : ℕ) : R) = algebraMap ℚ R (n : ℚ) := by simp
  have hmul : ((n : ℕ) : R) *
      (Fintype.card { tr : TAryTree t // tr.numNodes = n ∧ tr.edgeCounts = a } : R) =
      ((∏ i : Fin t, n.choose (a i) : ℕ) : R) := by
    have hnat := mul_fintypeCard_edgeCounts_eq_prod_choose hn a ha
    have hZ := congrArg (Nat.cast (R := R)) hnat
    simpa only [Nat.cast_mul] using hZ
  have hne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  calc
    (Fintype.card { tr : TAryTree t // tr.numNodes = n ∧ tr.edgeCounts = a } : R)
      = algebraMap ℚ R (1 / (n : ℚ)) * (((n : ℕ) : R) *
          (Fintype.card { tr : TAryTree t // tr.numNodes = n ∧ tr.edgeCounts = a } : R)) := by
        rw [← mul_assoc, hnR, ← map_mul, one_div_mul_cancel hne, map_one, one_mul]
    _ = algebraMap ℚ R (1 / (n : ℚ)) * ((∏ i : Fin t, n.choose (a i) : ℕ) : R) := by
        rw [hmul]

/-- **Total enumeration of $t$-ary trees by Raney Fuss–Catalan numbers:**
for all $t, n \in \mathbb{N}$, the number of ordered $t$-ary trees with $n$ internal nodes equals
`Nat.raneyCatalan t n = (t * n + 1).choose n / (t * n + 1)`. -/
theorem fintypeCard_numNodes_eq_raneyCatalan (t n : ℕ) :
    Fintype.card { tr : TAryTree t // tr.numNodes = n } = Nat.raneyCatalan t n := by
  let evalOne : MvPolynomial (Fin t) ℤ →+* ℤ := MvPolynomial.eval (fun _ ↦ (1 : ℤ))
  have hG : (tAryTreeEdgeSeries t ℤ).map evalOne =
      X * ∏ _ : Fin t, (1 + (tAryTreeEdgeSeries t ℤ).map evalOne) := by
    have h := congrArg (PowerSeries.map evalOne) (tAryTreeEdgeSeries_eq_X_mul_prod t ℤ)
    rw [map_mul, map_X, map_prod] at h
    refine h.trans (congrArg (X * ·) (Finset.prod_congr rfl fun i _ ↦ ?_))
    rw [map_add, map_one, map_mul, map_C]
    simp [evalOne]
  let H : ℤ⟦X⟧ := 1 + (tAryTreeEdgeSeries t ℤ).map evalOne
  have hHeq : H = 1 + X * H ^ t := by
    dsimp [H]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hG
    calc
      1 + (tAryTreeEdgeSeries t ℤ).map evalOne
        = 1 + X * (1 + (tAryTreeEdgeSeries t ℤ).map evalOne) ^ t := by nth_rw 1 [hG]
      _ = 1 + X * H ^ t := rfl
  have hRaney := (eq_map_raneyCatalanSeries_iff (R := ℤ) t).mpr hHeq
  cases n with
  | zero => simp
  | succ k =>
    have hcoeff := congrArg (coeff (k + 1)) hRaney
    have heval_coeff : coeff (k + 1) H =
        (Fintype.card { tr : TAryTree t // tr.numNodes = k + 1 } : ℤ) := by
      simp only [H, map_add, coeff_one, ite_eq_right (Nat.succ_ne_zero k), zero_add,
        coeff_map, coeff_tAryTreeEdgeSeries_succ, map_sum]
      have hw : ∀ tr : { tr : TAryTree t // tr.numNodes = k + 1 },
          evalOne (tAryTreeWeight ℤ tr.val) = 1 := fun tr ↦ by
        simp [evalOne, tAryTreeWeight_def]
      simp_rw [hw, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    rw [heval_coeff, coeff_map, coeff_raneyCatalanSeries, Nat.coe_castRingHom] at hcoeff
    exact_mod_cast hcoeff

/-! ### Non-vacuity and sharpness witnesses -/

/-- Concrete enumeration check: there are `Nat.raneyCatalan 3 2 = 3` ternary trees with `2`
internal nodes, and `1` ternary tree with `2` internal nodes and edge profile `![1, 0, 0]`. -/
theorem fintypeCard_ternary_two_witness :
    Fintype.card { tr : TAryTree 3 // tr.numNodes = 2 } = 3 ∧
      Fintype.card { tr : TAryTree 3 // tr.numNodes = 2 ∧ tr.edgeCounts = ![1, 0, 0] } = 1 := by
  constructor
  · rw [fintypeCard_numNodes_eq_raneyCatalan, Nat.raneyCatalan_def]
    decide
  · rw [fintypeCard_edgeCounts_eq_div (t := 3) (by omega) (![1, 0, 0] : Fin 3 → ℕ)
      (by simp [Fin.sum_univ_three])]
    norm_num [Fin.prod_univ_three]

/-- Sharpness witness: if the edge sum condition $\sum_i a_i = n - 1$ fails, no tree exists
(`Fintype.card = 0`), whereas the binomial formula does not vanish. -/
theorem isEmpty_edgeCounts_of_sum_ne {t : ℕ}
    (a : Fin t → ℕ) (n : ℕ) (ha : ∑ i : Fin t, a i ≠ n - 1) :
    IsEmpty { tr : TAryTree t // tr.numNodes = n ∧ tr.edgeCounts = a } :=
  ⟨fun tr ↦ ha (by
    have hsum := tr.val.sum_edgeCounts_eq_numNodes_sub_one
    rw [tr.property.1, tr.property.2] at hsum
    exact hsum)⟩

end TAryTree

end Combinatorics
