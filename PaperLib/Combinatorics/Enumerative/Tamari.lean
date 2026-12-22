/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Enumerative.Pallo

/-!
# The Tamari Rotation Lattice, Pallo's Representation Theorem, and Pentagon Separation

This module formalizes associative subtree rotations (`PaperLib.BinaryTree.RotationStep`,
`PaperLib.BinaryTree.TamariLE`), proves Pallo's characterization identifying the Tamari rotation
order on $n$-node rooted binary trees with componentwise inequality on `PaperLib.PalloVec n`,
transports the bounded Tamari lattice across binary trees and Dyck words, establishes strict
order-preserving extension to preorder Dyck area vectors, Kupisch sequences, and Nakayama interval
Cartan matrices, and proves non-modularity and non-distributivity of $\mathrm{Tam}_3$ via its
pentagon lattice $N_5$. All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.BinaryTree.RotationStep`, `PaperLib.BinaryTree.TamariLE`,
  `PaperLib.BinaryTree.instLatticeTreesOfNumNodesEq`,
  `PaperLib.BinaryTree.instBoundedOrderTreesOfNumNodesEq`,
  `PaperLib.BinaryTree.treesOrderIsoPalloVec`: subtree rotation order, bounded Tamari lattice on
  $n$-node binary trees, and order isomorphism with `PaperLib.PalloVec n`.
* `PaperLib.DyckWord.TamariDyckWord`, `PaperLib.DyckWord.tamariDyckWordEquivPalloVec`,
  `PaperLib.DyckWord.instFintypeTamariDyckWord`, `PaperLib.DyckWord.instLatticeTamariDyckWord`,
  `PaperLib.DyckWord.instBoundedOrderTamariDyckWord`,
  `PaperLib.DyckWord.tamariDyckWordOrderIsoPalloVec`: bounded Tamari lattice on semilength-$n$
  Dyck words and its order isomorphism with `PaperLib.PalloVec n`.
* `PaperLib.PalloVec.toDyckAreaVecEquiv`, `PaperLib.PalloVec.toKupischSeqEquiv`,
  `PaperLib.PalloVec.toDyckAreaVecOrderIsoOfLeTwo`,
  `PaperLib.PalloVec.pentagonP1`--`PaperLib.PalloVec.pentagonP5`: tree-mediated bijections to
  Dyck area vectors and Kupisch sequences, low-rank order isomorphism ($n \le 2$), and explicit
  pentagon $N_5$ elements in `PaperLib.PalloVec 3`.

## Main results

* `PaperLib.BinaryTree.RotationStep.toPalloVec_lt`,
  `PaperLib.BinaryTree.tamariLE_iff_toPalloVec_le`,
  `PaperLib.BinaryTree.tamariLE_iff_treesEquivPalloVec_le`,
  `PaperLib.BinaryTree.TamariLE.antisymm`: Pallo's Tamari representation theorem and antisymmetry.
* `PaperLib.BinaryTree.RotationStep.toDyckAreaVec_lt`,
  `PaperLib.PalloVec.strictMono_toDyckAreaVecEquiv`,
  `PaperLib.PalloVec.strictMono_toKupischSeqEquiv`,
  `PaperLib.PalloVec.cartanMatrix_nat_le_of_le`,
  `PaperLib.PalloVec.cartanMatrix_int_le_of_le`: strict dominance extension to Dyck area vectors,
  Kupisch sequences, and Nakayama Cartan matrices.
* `PaperLib.PalloVec.pentagon_modular_violation`, `PaperLib.PalloVec.not_isModularLattice_three`,
  `PaperLib.PalloVec.not_distrib_three`, `PaperLib.PalloVec.not_pentagonP3_le_pentagonP4`,
  `PaperLib.PalloVec.toDyckAreaVecEquiv_pentagonP3_lt_pentagonP4`: pentagon $N_5$ separation at
  $n = 3$.

## References

* J. M. Pallo, *Enumerating, ranking and unranking binary trees*, The Computer Journal **29**
  (1986), no. 2, 171–175, `doi:10.1093/comjnl/29.2.171`.
* E. Mäkinen, *On the rotation distance of binary trees*, Information Processing Letters **26**
  (1988), no. 5, 271–272, `doi:10.1016/0020-0190(88)90153-6`.
* W. Geyer, *On Tamari lattices*, Discrete Mathematics **133** (1994), no. 1–3, 99–122,
  `doi:10.1016/0012-365x(94)90019-1`.
* M. Aigner, *Combinatorial Theory*, Springer, 1997, `doi:10.1007/978-3-642-59101-3`.
* R. P. Stanley (with S. Fomin), *Enumerative Combinatorics*, Vol. 2, Cambridge University Press,
  1999, `doi:10.1017/cbo9780511609589`.
* I. Assem, D. Simson, and A. Skowroński, *Elements of the Representation Theory of Associative
  Algebras*, Cambridge University Press, 2006, `doi:10.1017/cbo9780511614309`.
-/

public section

open Finset
open scoped BinaryTree

namespace PaperLib

/-! ### Tree rotations, Pallo's Tamari representation theorem, and dominance comparison -/

namespace BinaryTree

/-- One-step right-to-left associative rotation relation $t \prec_1 t'$ on rooted binary trees. -/
inductive RotationStep : BinaryTree Unit → BinaryTree Unit → Prop
  | root (A B C : BinaryTree Unit) : RotationStep (A △ (B △ C)) ((A △ B) △ C)
  | left {L L' : BinaryTree Unit} (R : BinaryTree Unit) :
      RotationStep L L' → RotationStep (L △ R) (L' △ R)
  | right (L : BinaryTree Unit) {R R' : BinaryTree Unit} :
      RotationStep R R' → RotationStep (L △ R) (L △ R')

/-- The Tamari rotation relation $t \le_{\mathrm{Tam}} t'$ as the reflexive-transitive closure of
`BinaryTree.RotationStep`. -/
@[expose] def TamariLE : BinaryTree Unit → BinaryTree Unit → Prop :=
  Relation.ReflTransGen RotationStep

/-- Definitional expansion of `BinaryTree.TamariLE`. -/
theorem tamariLE_def (t t' : BinaryTree Unit) :
    TamariLE t t' = Relation.ReflTransGen RotationStep t t' := rfl

/-- One-step tree rotations preserve the number of internal nodes. -/
theorem RotationStep.numNodes_eq {t t' : BinaryTree Unit} (h : RotationStep t t') :
    t.numNodes = t'.numNodes := by
  induction h with
  | root A B C => simp [BinaryTree.numNodes, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  | left R _ ih => simp [BinaryTree.numNodes, ih]
  | right L _ ih => simp [BinaryTree.numNodes, ih]

/-- The Tamari rotation relation preserves the number of internal nodes. -/
theorem TamariLE.numNodes_eq {t t' : BinaryTree Unit} (h : TamariLE t t') :
    t.numNodes = t'.numNodes := by
  induction h with
  | refl => rfl
  | tail _ hstep ih => exact ih.trans hstep.numNodes_eq

/-- Congruence of `BinaryTree.TamariLE` in the left subtree. -/
theorem TamariLE.left {L L' : BinaryTree Unit} (R : BinaryTree Unit) (h : TamariLE L L') :
    TamariLE (L △ R) (L' △ R) := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail (.left R hstep)

/-- Congruence of `BinaryTree.TamariLE` in the right subtree. -/
theorem TamariLE.right (L : BinaryTree Unit) {R R' : BinaryTree Unit} (h : TamariLE R R') :
    TamariLE (L △ R) (L △ R') := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail (.right L hstep)

/-- Simultaneous left- and right-subtree congruence of `BinaryTree.TamariLE`. -/
theorem TamariLE.node {L L' R R' : BinaryTree Unit} (hL : TamariLE L L') (hR : TamariLE R R') :
    TamariLE (L △ R) (L' △ R') :=
  (hL.left R).trans (hR.right L')

/-- Evaluation of `toPalloVec (l △ r)` on left-subtree indices `idx < l.numNodes`. -/
theorem toPalloVec_node_apply_lt (l r : BinaryTree Unit) {idx : Fin (l △ r).numNodes}
    (hlt : idx.val < l.numNodes) :
    (toPalloVec (l △ r)).val idx = (toPalloVec l).val ⟨idx.val, hlt⟩ := by
  rw [toPalloVec_node, PalloVec.val_cast_apply]
  exact PalloVec.val_igraft_of_lt (toPalloVec l) (toPalloVec r) hlt

/-- Evaluation of `toPalloVec (l △ r)` at the root inorder index `idx = l.numNodes`. -/
theorem toPalloVec_node_apply_eq (l r : BinaryTree Unit) {idx : Fin (l △ r).numNodes}
    (heq : idx.val = l.numNodes) :
    (toPalloVec (l △ r)).val idx = l.numNodes := by
  have hh : l.numNodes + 1 + r.numNodes = (l △ r).numNodes := by
    simp [BinaryTree.numNodes, Nat.add_right_comm]
  rw [toPalloVec_node, PalloVec.val_cast_apply]
  have hidx : idx.cast hh.symm = ⟨l.numNodes, by omega⟩ := Fin.ext heq
  rw [hidx, PalloVec.val_igraft_root]

/-- Evaluation of `toPalloVec (l △ r)` on right-subtree indices `l.numNodes + 1 ≤ idx`. -/
theorem toPalloVec_node_apply_gt (l r : BinaryTree Unit) {idx : Fin (l △ r).numNodes}
    (hgt : l.numNodes + 1 ≤ idx.val) :
    (toPalloVec (l △ r)).val idx = (toPalloVec r).val ⟨idx.val - (l.numNodes + 1), by
      have := idx.isLt; simp [BinaryTree.numNodes] at this; omega⟩ := by
  rw [toPalloVec_node, PalloVec.val_cast_apply]
  exact PalloVec.val_igraft_of_gt (toPalloVec l) (toPalloVec r) hgt

private lemma toPalloVec_root_rotation_agree (A B C : BinaryTree Unit)
    {idx : Fin ((A △ B) △ C).numNodes} (hne : idx.val ≠ A.numNodes + 1 + B.numNodes) :
    (PalloVec.cast (RotationStep.root A B C).numNodes_eq (toPalloVec (A △ (B △ C)))).val idx =
      (toPalloVec ((A △ B) △ C)).val idx := by
  rw [PalloVec.val_cast_apply]
  let idx₀ := idx.cast (RotationStep.root A B C).numNodes_eq.symm
  change (toPalloVec (A △ (B △ C))).val idx₀ = (toPalloVec ((A △ B) △ C)).val idx
  have h0 : idx₀.val = idx.val := rfl
  by_cases h1 : idx.val < A.numNodes
  · rw [toPalloVec_node_apply_lt A (B △ C) (h0 ▸ h1),
      toPalloVec_node_apply_lt (A △ B) C (by simp [BinaryTree.numNodes]; omega),
      toPalloVec_node_apply_lt A B h1]; rfl
  by_cases h2 : idx.val = A.numNodes
  · rw [toPalloVec_node_apply_eq A (B △ C) (h0 ▸ h2),
      toPalloVec_node_apply_lt (A △ B) C (by simp [BinaryTree.numNodes]; omega),
      toPalloVec_node_apply_eq A B h2]
  by_cases h3 : idx.val < A.numNodes + 1 + B.numNodes
  · rw [toPalloVec_node_apply_gt A (B △ C) (by rw [h0]; omega),
      toPalloVec_node_apply_lt B C (by dsimp only; rw [h0]; omega),
      toPalloVec_node_apply_lt (A △ B) C (by simp [BinaryTree.numNodes]; omega),
      toPalloVec_node_apply_gt A B (by dsimp only; omega)]; rfl
  rw [toPalloVec_node_apply_gt A (B △ C) (by rw [h0]; omega),
    toPalloVec_node_apply_gt B C (by dsimp only; rw [h0]; omega),
    toPalloVec_node_apply_gt (A △ B) C (by simp [BinaryTree.numNodes]; omega)]
  exact congrArg (toPalloVec C).val (Fin.ext (by
    change idx.val - (A.numNodes + 1) - (B.numNodes + 1) =
      idx.val - ((A.numNodes + B.numNodes + 1) + 1); omega))

/-- Every one-step rotation strictly increases the tree bracket vector `toPalloVec`. -/
theorem RotationStep.toPalloVec_lt {t t' : BinaryTree Unit} (h : RotationStep t t') :
    PalloVec.cast h.numNodes_eq (toPalloVec t) < toPalloVec t' := by
  induction h with
  | root A B C =>
    have hn := (RotationStep.root A B C).numNodes_eq
    rw [PalloVec.lt_iff]
    let piv : Fin ((A △ B) △ C).numNodes :=
      ⟨A.numNodes + 1 + B.numNodes, by simp [BinaryTree.numNodes]; omega⟩
    have hpiv1 : (PalloVec.cast hn (toPalloVec (A △ (B △ C)))).val piv = B.numNodes := by
      rw [PalloVec.val_cast_apply,
        toPalloVec_node_apply_gt A (B △ C)
          (by change A.numNodes + 1 ≤ A.numNodes + 1 + B.numNodes; omega),
        toPalloVec_node_apply_eq B C
          (by change A.numNodes + 1 + B.numNodes - (A.numNodes + 1) = B.numNodes; omega)]
    have hpiv2 : (toPalloVec ((A △ B) △ C)).val piv = A.numNodes + B.numNodes + 1 := by
      rw [toPalloVec_node_apply_eq (A △ B) C (by simp [BinaryTree.numNodes, piv]; omega)]
      simp [BinaryTree.numNodes]
    refine ⟨fun idx ↦ ?_, piv, by rw [hpiv1, hpiv2]; omega⟩
    by_cases h : idx.val = A.numNodes + 1 + B.numNodes
    · rw [show idx = piv from Fin.ext h, hpiv1, hpiv2]; omega
    · rw [toPalloVec_root_rotation_agree A B C h]
  | left R hstep ih =>
    have h1 : PalloVec.cast (RotationStep.left R hstep).numNodes_eq (toPalloVec (_ △ R)) =
        PalloVec.cast (by simp [BinaryTree.numNodes, Nat.add_right_comm])
          (PalloVec.igraft (PalloVec.cast hstep.numNodes_eq (toPalloVec _)) (toPalloVec R)) := by
      rw [toPalloVec_node, PalloVec.cast_trans]
      conv_rhs => rw [← PalloVec.cast_refl _ (toPalloVec R)]
      exact PalloVec.cast_igraft_congr hstep.numNodes_eq rfl _ _ _ _
    rw [h1, toPalloVec_node]
    exact (PalloVec.cast _).lt_iff_lt.mpr (PalloVec.igraft_lt_igraft_left ih (toPalloVec R))
  | right L hstep ih =>
    have h1 : PalloVec.cast (RotationStep.right L hstep).numNodes_eq (toPalloVec (L △ _)) =
        PalloVec.cast (by simp [BinaryTree.numNodes, Nat.add_right_comm])
          (PalloVec.igraft (toPalloVec L) (PalloVec.cast hstep.numNodes_eq (toPalloVec _))) := by
      rw [toPalloVec_node, PalloVec.cast_trans]
      conv_rhs => rw [← PalloVec.cast_refl _ (toPalloVec L)]
      exact PalloVec.cast_igraft_congr rfl hstep.numNodes_eq _ _ _ _
    rw [h1, toPalloVec_node]
    exact (PalloVec.cast _).lt_iff_lt.mpr (PalloVec.igraft_lt_igraft_right (toPalloVec L) ih)

/-- Every Tamari relation $t \le_{\mathrm{Tam}} t'$ preserves componentwise bracket inequality. -/
theorem TamariLE.toPalloVec_le {t t' : BinaryTree Unit} (h : TamariLE t t') :
    PalloVec.cast h.numNodes_eq (toPalloVec t) ≤ toPalloVec t' := by
  induction h with
  | refl => simp
  | tail _ hstep ih =>
    have hcast := (PalloVec.cast hstep.numNodes_eq).monotone ih
    rw [PalloVec.cast_trans] at hcast
    exact hcast.trans hstep.toPalloVec_lt.le

private lemma exists_rotationStep_of_target :
    ∀ (R A : BinaryTree Unit) (f : Fin (A △ R).numNodes → ℕ) (k' : ℕ)
      (hk' : k' < (A △ R).numNodes),
      A.numNodes < k' →
      (∀ i : Fin (A △ R).numNodes, (toPalloVec (A △ R)).val i ≤ f i) →
      k' ≤ f ⟨k', hk'⟩ →
      (∀ i : Fin (A △ R).numNodes, k' < i.val → f i + (k' + 1) ≤ i.val) →
      ∃ (t₁ : BinaryTree Unit) (hstep : RotationStep (A △ R) t₁),
        ∀ i : Fin t₁.numNodes, (toPalloVec t₁).val i ≤ f (i.cast hstep.numNodes_eq.symm)
  | .nil, A, _, k', hk', hAk, _, _, _ => by
    simp [BinaryTree.numNodes] at hk'; omega
  | .node () B C, A, f, k', hk', hAk, hle, hfk', hgt => by
    have hpiv_lt : A.numNodes + 1 + B.numNodes < (A △ (B △ C)).numNodes := by
      simp [BinaryTree.numNodes]; omega
    have hbpiv : (toPalloVec (A △ (B △ C))).val ⟨A.numNodes + 1 + B.numNodes, hpiv_lt⟩ =
        B.numNodes := by
      rw [toPalloVec_node_apply_gt A (B △ C)
          (by change A.numNodes + 1 ≤ A.numNodes + 1 + B.numNodes; omega),
        toPalloVec_node_apply_eq B C
          (by change A.numNodes + 1 + B.numNodes - (A.numNodes + 1) = B.numNodes; omega)]
    have hab_le_k' : A.numNodes + 1 + B.numNodes ≤ k' := by
      by_contra hlt
      have h1 := hgt ⟨A.numNodes + 1 + B.numNodes, hpiv_lt⟩ (by dsimp only; omega)
      have h2 := hle ⟨A.numNodes + 1 + B.numNodes, hpiv_lt⟩
      rw [hbpiv] at h2; dsimp only at h1; omega
    by_cases hab_eq : A.numNodes + 1 + B.numNodes = k'
    · refine ⟨(A △ B) △ C, .root A B C, fun idx ↦ ?_⟩
      by_cases hidx : idx.val = A.numNodes + 1 + B.numNodes
      · have heq_k : idx.cast (RotationStep.root A B C).numNodes_eq.symm = ⟨k', hk'⟩ :=
          Fin.ext (by change idx.val = k'; omega)
        have hval : (toPalloVec ((A △ B) △ C)).val idx = k' := by
          rw [toPalloVec_node_apply_eq (A △ B) C (by simp [BinaryTree.numNodes]; omega)]
          simp [BinaryTree.numNodes]; omega
        rw [hval, heq_k]; exact hfk'
      · have hag := toPalloVec_root_rotation_agree A B C (idx := idx) hidx
        rw [← hag, PalloVec.val_cast_apply]; exact hle _
    · have hab_lt : A.numNodes + 1 + B.numNodes < k' := by omega
      let r' := k' - (A.numNodes + 1)
      have hr'_lt : r' < (B △ C).numNodes := by
        have hk'_n : k' < A.numNodes + (B.numNodes + C.numNodes + 1) + 1 := hk'
        change k' - (A.numNodes + 1) < B.numNodes + C.numNodes + 1; omega
      have hsub_lt : ∀ s : Fin (B △ C).numNodes,
          A.numNodes + 1 + s.val < (A △ (B △ C)).numNodes := by
        intro s; have hs : s.val < B.numNodes + C.numNodes + 1 := s.isLt
        change A.numNodes + 1 + s.val < A.numNodes + (B.numNodes + C.numNodes + 1) + 1; omega
      let fR : Fin (B △ C).numNodes → ℕ := fun s ↦ f ⟨A.numNodes + 1 + s.val, hsub_lt s⟩
      obtain ⟨R₁, hRstep, hRle⟩ := exists_rotationStep_of_target C B fR r' hr'_lt
        (by dsimp only [r']; omega)
        (fun s ↦ by
          have hs := hle ⟨A.numNodes + 1 + s.val, hsub_lt s⟩
          rw [toPalloVec_node_apply_gt A (B △ C) (by dsimp only; omega)] at hs
          refine le_trans (le_of_eq (congrArg (toPalloVec (B △ C)).val (Fin.ext ?_))) hs
          change s.val = A.numNodes + 1 + s.val - (A.numNodes + 1); omega)
        (by
          have heq : (⟨A.numNodes + 1 + (⟨r', hr'_lt⟩ : Fin (B △ C).numNodes).val,
              hsub_lt ⟨r', hr'_lt⟩⟩ : Fin (A △ (B △ C)).numNodes) = ⟨k', hk'⟩ :=
            Fin.ext (by dsimp only [r']; omega)
          dsimp only [fR]; rw [heq]; omega)
        (fun s hs ↦ by
          have hs_gt := hgt ⟨A.numNodes + 1 + s.val, hsub_lt s⟩
            (by dsimp only [r'] at hs ⊢; omega)
          dsimp only [fR, r'] at hs_gt ⊢; omega)
      refine ⟨A △ R₁, .right A hRstep, fun idx ↦ ?_⟩
      let idx₀ := idx.cast (RotationStep.right A hRstep).numNodes_eq.symm
      have h0 : idx₀.val = idx.val := rfl
      by_cases hlt_a : idx.val < A.numNodes
      · have h1 := toPalloVec_node_apply_lt A R₁ (idx := idx) hlt_a
        have h2 := toPalloVec_node_apply_lt A (B △ C) (idx := idx₀) (h0 ▸ hlt_a)
        have h12 : (toPalloVec (A △ R₁)).val idx = (toPalloVec (A △ (B △ C))).val idx₀ := by
          rw [h1, h2]; rfl
        rw [h12]; exact hle idx₀
      · by_cases heq_a : idx.val = A.numNodes
        · have h1 := toPalloVec_node_apply_eq A R₁ (idx := idx) heq_a
          have h2 := toPalloVec_node_apply_eq A (B △ C) (idx := idx₀) (h0 ▸ heq_a)
          rw [h1, ← h2]; exact hle idx₀
        · rw [toPalloVec_node_apply_gt A R₁ (by omega)]
          have hs := hRle ⟨idx.val - (A.numNodes + 1), by
            have := idx.isLt; simp [BinaryTree.numNodes] at this; omega⟩
          dsimp only [fR] at hs
          refine hs.trans (le_of_eq (congrArg f (Fin.ext ?_)))
          change A.numNodes + 1 + (idx.val - (A.numNodes + 1)) = idx.val; omega

private lemma splitRoot_toPalloVec_node (A R : BinaryTree Unit) :
    PalloVec.splitRoot (PalloVec.cast (rfl : (A △ R).numNodes = (A.numNodes + R.numNodes) + 1)
      (toPalloVec (A △ R))) = ⟨A.numNodes, by omega⟩ := by
  let n := A.numNodes + R.numNodes
  let k : Fin (n + 1) := ⟨A.numNodes, by omega⟩
  have hr : R.numNodes = n - k.val := by dsimp [n, k]; omega
  have heq : PalloVec.cast (rfl : (A △ R).numNodes = n + 1) (toPalloVec (A △ R)) =
      PalloVec.cast (DyckAreaVec.graft_length_eq n k)
        (PalloVec.igraft (toPalloVec A) (PalloVec.cast hr (toPalloVec R))) := by
    rw [toPalloVec_node, PalloVec.cast_trans]
    conv_rhs => rw [← PalloVec.cast_refl _ (toPalloVec A)]
    exact PalloVec.cast_igraft_congr rfl hr _ _ _ _
  rw [heq, PalloVec.splitRoot_cast_igraft]

private lemma tamariLE_of_toPalloVec_le_aux :
    ∀ (n d : ℕ) (t t' : BinaryTree Unit), t'.numNodes = n → ∀ (hn : t.numNodes = t'.numNodes),
      PalloVec.cast hn (toPalloVec t) ≤ toPalloVec t' →
      ∑ i : Fin t'.numNodes,
        ((toPalloVec t').val i - (PalloVec.cast hn (toPalloVec t)).val i) = d →
      TamariLE t t' := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ihn =>
    intro d; induction d using Nat.strongRecOn with
    | ind d ihd =>
      intro t t' ht' hn hle hd
      rcases t' with _ | ⟨⟨⟩, A', R'⟩
      · rcases t with _ | ⟨_, _, _⟩; · exact .refl
        simp at hn
      · rcases t with _ | ⟨⟨⟩, A, R⟩; · simp at hn
        have hn_num : A.numNodes + R.numNodes + 1 = A'.numNodes + R'.numNodes + 1 := hn
        have hfix_A : (toPalloVec (A' △ R')).val ⟨A.numNodes, by
            have := A.numNodes.zero_le; simp [BinaryTree.numNodes]; omega⟩ = A.numNodes := by
          refine le_antisymm ((toPalloVec (A' △ R')).le_index _) ?_
          have h := hle ⟨A.numNodes, by simp [BinaryTree.numNodes]; omega⟩
          rwa [PalloVec.val_cast_apply, toPalloVec_node_apply_eq A R rfl] at h
        have hw'_gt : ∀ i : Fin (A' △ R').numNodes, A'.numNodes < i.val →
            (toPalloVec (A' △ R')).val i + (A'.numNodes + 1) ≤ i.val := fun i hi ↦ by
          let w' := PalloVec.cast (rfl : (A' △ R').numNodes = (A'.numNodes + R'.numNodes) + 1)
            (toPalloVec (A' △ R'))
          have hg := PalloVec.val_add_splitRoot_succ_le_of_gt w'
            (i := i.cast rfl)
            (by rw [splitRoot_toPalloVec_node]; exact hi)
          rw [splitRoot_toPalloVec_node] at hg
          dsimp only [w'] at hg; rw [PalloVec.cast_refl] at hg; exact hg
        have hk_le_k' : A.numNodes ≤ A'.numNodes := by
          by_contra hgt
          have hg := hw'_gt ⟨A.numNodes, by simp [BinaryTree.numNodes]; omega⟩
            (by dsimp only; omega)
          rw [hfix_A] at hg; dsimp only at hg; omega
        by_cases hkk' : A.numNodes = A'.numNodes
        · have hA_le : PalloVec.cast hkk' (toPalloVec A) ≤ toPalloVec A' := fun i ↦ by
            have hi := hle ⟨i.val, by have := i.isLt; simp [BinaryTree.numNodes]; omega⟩
            rw [PalloVec.val_cast_apply]
            rwa [PalloVec.val_cast_apply,
              toPalloVec_node_apply_lt A R (by change i.val < A.numNodes; have := i.isLt; omega),
              toPalloVec_node_apply_lt A' R' i.isLt] at hi
          have hR_eq : R.numNodes = R'.numNodes := by omega
          have hR_le : PalloVec.cast hR_eq (toPalloVec R) ≤ toPalloVec R' := fun j ↦ by
            have hj := hle ⟨A'.numNodes + 1 + j.val,
              by have := j.isLt; simp [BinaryTree.numNodes]; omega⟩
            rw [PalloVec.val_cast_apply,
              toPalloVec_node_apply_gt A R
                (by change A.numNodes + 1 ≤ A'.numNodes + 1 + j.val; omega),
              toPalloVec_node_apply_gt A' R' (by dsimp only; omega)] at hj
            rw [PalloVec.val_cast_apply]
            refine le_trans (le_of_eq (congrArg (toPalloVec R).val (Fin.ext ?_)))
              (hj.trans (le_of_eq (congrArg (toPalloVec R').val (Fin.ext ?_))))
            · change j.val = A'.numNodes + 1 + j.val - (A.numNodes + 1); omega
            · change A'.numNodes + 1 + j.val - (A'.numNodes + 1) = j.val; omega
          exact TamariLE.node
            (ihn A'.numNodes (by subst ht'; simp [BinaryTree.numNodes]) _ A A' rfl hkk' hA_le rfl)
            (ihn R'.numNodes (by subst ht'; simp [BinaryTree.numNodes]) _ R R' rfl hR_eq hR_le rfl)
        · have hk'_lt_t : A'.numNodes < (A △ R).numNodes := by
            simp [BinaryTree.numNodes]; omega
          let f : Fin (A △ R).numNodes → ℕ := fun i ↦ (toPalloVec (A' △ R')).val (i.cast hn)
          obtain ⟨t₁, hstep, ht₁_le⟩ := exists_rotationStep_of_target R A f A'.numNodes hk'_lt_t
            (by omega)
            (fun i ↦ by
              have hi := hle (i.cast hn); rw [PalloVec.val_cast_apply] at hi
              exact (le_of_eq (congrArg (toPalloVec (A △ R)).val (Fin.ext rfl))).trans hi)
            (by
              dsimp only [f]
              rw [toPalloVec_node_apply_eq A' R' rfl])
            (fun i hi ↦ hw'_gt (i.cast hn) hi)
          have hn₁ : t₁.numNodes = (A' △ R').numNodes := hstep.numNodes_eq.symm.trans hn
          have ht₁_le' : PalloVec.cast hn₁ (toPalloVec t₁) ≤ toPalloVec (A' △ R') := fun idx ↦ by
            have hi := ht₁_le (idx.cast hn₁.symm)
            rw [PalloVec.val_cast_apply]
            exact hi.trans (le_of_eq (congrArg (toPalloVec (A' △ R')).val (Fin.ext rfl)))
          have hlt_t₁ : PalloVec.cast hn (toPalloVec (A △ R)) <
              PalloVec.cast hn₁ (toPalloVec t₁) := by
            have hcast := (PalloVec.cast hn₁).lt_iff_lt.mpr hstep.toPalloVec_lt
            rwa [PalloVec.cast_trans] at hcast
          obtain ⟨hle_tt₁, idx₀, hlt_idx₀⟩ := PalloVec.lt_iff.mp hlt_t₁
          refine Relation.ReflTransGen.head hstep (ihd _ ?_ t₁ (A' △ R') ht' hn₁ ht₁_le' rfl)
          rw [← hd]
          refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨idx₀, Finset.mem_univ idx₀, ?_⟩
          · have h1 : (PalloVec.cast hn (toPalloVec (A △ R))).val i ≤
                (PalloVec.cast hn₁ (toPalloVec t₁)).val i := hle_tt₁ i
            exact Nat.sub_le_sub_left h1 _
          · have : (PalloVec.cast hn (toPalloVec (A △ R))).val idx₀ <
                (PalloVec.cast hn₁ (toPalloVec t₁)).val idx₀ := hlt_idx₀
            have : (PalloVec.cast hn₁ (toPalloVec t₁)).val idx₀ ≤
                (toPalloVec (A' △ R')).val idx₀ := ht₁_le' idx₀
            change _ < (toPalloVec (A' △ R')).val idx₀ -
              (PalloVec.cast hn (toPalloVec (A △ R))).val idx₀
            omega

/-- **Pallo's Tamari Representation Theorem**: on rooted binary trees of the same size, the
Tamari rotation order $t \le_{\mathrm{Tam}} t'$ holds if and only if $\omega(t) \le \omega(t')$. -/
theorem tamariLE_iff_toPalloVec_le {t t' : BinaryTree Unit} (hn : t.numNodes = t'.numNodes) :
    TamariLE t t' ↔ PalloVec.cast hn (toPalloVec t) ≤ toPalloVec t' :=
  ⟨fun h ↦ by cases Subsingleton.elim hn h.numNodes_eq; exact h.toPalloVec_le,
    fun h ↦ tamariLE_of_toPalloVec_le_aux t'.numNodes _ t t' rfl hn h rfl⟩

/-- Pallo's theorem on `BinaryTree.treesOfNumNodesEq n`: $t \le_{\mathrm{Tam}} t'$ if and only if
their Pallo bracket vectors satisfy `treesEquivPalloVec n t ≤ treesEquivPalloVec n t'`. -/
theorem tamariLE_iff_treesEquivPalloVec_le {n : ℕ} (t t' : BinaryTree.treesOfNumNodesEq n) :
    TamariLE t.val t'.val ↔ treesEquivPalloVec n t ≤ treesEquivPalloVec n t' := by
  have hn : t.val.numNodes = t'.val.numNodes :=
    (BinaryTree.mem_treesOfNumNodesEq.mp t.property).trans
      (BinaryTree.mem_treesOfNumNodesEq.mp t'.property).symm
  rw [tamariLE_iff_toPalloVec_le hn, treesEquivPalloVec_apply, treesEquivPalloVec_apply,
    ← (PalloVec.cast (BinaryTree.mem_treesOfNumNodesEq.mp t'.property)).le_iff_le,
    PalloVec.cast_trans]

/-- Antisymmetry of the Tamari rotation relation on rooted binary trees. -/
theorem TamariLE.antisymm {t t' : BinaryTree Unit} (h₁ : TamariLE t t') (h₂ : TamariLE t' t) :
    t = t' := by
  have hn := h₁.numNodes_eq
  have hp₁ := h₁.toPalloVec_le
  have hp₂ := (PalloVec.cast hn).monotone h₂.toPalloVec_le
  rw [PalloVec.cast_trans, PalloVec.cast_refl] at hp₂
  exact toPalloVec_injective_of_numNodes_eq hn (le_antisymm hp₁ hp₂)

/-- Bounded Tamari lattice structure on `BinaryTree.treesOfNumNodesEq n` transported from
`PalloVec n`, whose order relation is definitionally `BinaryTree.TamariLE`. -/
scoped instance instLatticeTreesOfNumNodesEq (n : ℕ) :
    Lattice (BinaryTree.treesOfNumNodesEq n) where
  le t t' := TamariLE t.val t'.val
  le_refl _ := .refl
  le_trans _ _ _ := Relation.ReflTransGen.trans
  le_antisymm _ _ h₁ h₂ := Subtype.ext (TamariLE.antisymm h₁ h₂)
  sup t t' := (treesEquivPalloVec n).symm (treesEquivPalloVec n t ⊔ treesEquivPalloVec n t')
  le_sup_left _ _ := (tamariLE_iff_treesEquivPalloVec_le _ _).mpr (by simp)
  le_sup_right _ _ := (tamariLE_iff_treesEquivPalloVec_le _ _).mpr (by simp)
  sup_le _ _ _ ht ht' := (tamariLE_iff_treesEquivPalloVec_le _ _).mpr <| by
    simpa using sup_le ((tamariLE_iff_treesEquivPalloVec_le _ _).mp ht)
      ((tamariLE_iff_treesEquivPalloVec_le _ _).mp ht')
  inf t t' := (treesEquivPalloVec n).symm (treesEquivPalloVec n t ⊓ treesEquivPalloVec n t')
  inf_le_left _ _ := (tamariLE_iff_treesEquivPalloVec_le _ _).mpr (by simp)
  inf_le_right _ _ := (tamariLE_iff_treesEquivPalloVec_le _ _).mpr (by simp)
  le_inf _ _ _ ht ht' := (tamariLE_iff_treesEquivPalloVec_le _ _).mpr <| by
    simpa using le_inf ((tamariLE_iff_treesEquivPalloVec_le _ _).mp ht)
      ((tamariLE_iff_treesEquivPalloVec_le _ _).mp ht')

/-- Bounded Tamari order on `BinaryTree.treesOfNumNodesEq n`. -/
scoped instance instBoundedOrderTreesOfNumNodesEq (n : ℕ) :
    BoundedOrder (BinaryTree.treesOfNumNodesEq n) where
  bot := (treesEquivPalloVec n).symm ⊥
  bot_le _ := (tamariLE_iff_treesEquivPalloVec_le _ _).mpr (by simp)
  top := (treesEquivPalloVec n).symm ⊤
  le_top _ := (tamariLE_iff_treesEquivPalloVec_le _ _).mpr (by simp)

/-- Order isomorphism between the Tamari lattice on `n`-node binary trees and `PalloVec n`. -/
def treesOrderIsoPalloVec (n : ℕ) : BinaryTree.treesOfNumNodesEq n ≃o PalloVec n where
  toEquiv := treesEquivPalloVec n
  map_rel_iff' {t t'} := (tamariLE_iff_treesEquivPalloVec_le t t').symm

/-- Underlying map of `BinaryTree.treesOrderIsoPalloVec`. -/
@[simp] theorem treesOrderIsoPalloVec_apply {n : ℕ} (t : BinaryTree.treesOfNumNodesEq n) :
    treesOrderIsoPalloVec n t = treesEquivPalloVec n t := by rfl

/-! ### Strict rotation monotonicity of preorder area vectors and dominance comparison -/

/-- At index `0`, `toDyckAreaVec (l △ r)` evaluates to `0`. -/
theorem toDyckAreaVec_node_zero (l r : BinaryTree Unit)
    {idx : Fin (l △ r).numNodes} (h0 : idx.val = 0) :
    (toDyckAreaVec (l △ r)).val idx = 0 := by
  have hh : l.numNodes + 1 + r.numNodes = (l △ r).numNodes := by
    simp [BinaryTree.numNodes, Nat.add_right_comm]
  rw [toDyckAreaVec_node, DyckAreaVec.val_cast_apply]
  have hidx : idx.cast hh.symm = ⟨0, by omega⟩ := Fin.ext h0
  rw [hidx, DyckAreaVec.val_graft_zero_fin]

/-- Evaluation of `toDyckAreaVec (l △ r)` on left-subtree indices `1 ≤ idx ≤ l.numNodes`. -/
theorem toDyckAreaVec_node_of_le (l r : BinaryTree Unit) {idx : Fin (l △ r).numNodes}
    (h1 : 1 ≤ idx.val) (hle : idx.val ≤ l.numNodes) :
    (toDyckAreaVec (l △ r)).val idx = (toDyckAreaVec l).val ⟨idx.val - 1, by omega⟩ + 1 := by
  rw [toDyckAreaVec_node, DyckAreaVec.val_cast_apply]
  exact DyckAreaVec.val_graft_of_le (toDyckAreaVec l) (toDyckAreaVec r) h1 hle

/-- Evaluation of `toDyckAreaVec (l △ r)` on right-subtree indices `l.numNodes + 1 ≤ idx`. -/
theorem toDyckAreaVec_node_of_gt (l r : BinaryTree Unit) {idx : Fin (l △ r).numNodes}
    (hgt : l.numNodes + 1 ≤ idx.val) :
    (toDyckAreaVec (l △ r)).val idx = (toDyckAreaVec r).val ⟨idx.val - (l.numNodes + 1), by
      have := idx.isLt; simp [BinaryTree.numNodes] at this; omega⟩ := by
  rw [toDyckAreaVec_node, DyckAreaVec.val_cast_apply]
  exact DyckAreaVec.val_graft_of_gt (toDyckAreaVec l) (toDyckAreaVec r) hgt

/-- Every one-step tree rotation $t \prec_1 t'$ strictly increases the preorder area vector
`BinaryTree.toDyckAreaVec`. -/
theorem RotationStep.toDyckAreaVec_lt {t t' : BinaryTree Unit} (h : RotationStep t t') :
    DyckAreaVec.cast h.numNodes_eq (toDyckAreaVec t) < toDyckAreaVec t' := by
  induction h with
  | root A B C =>
    have hn := (RotationStep.root A B C).numNodes_eq
    rw [DyckAreaVec.lt_iff]
    let piv : Fin ((A △ B) △ C).numNodes :=
      ⟨A.numNodes + 1, by simp [BinaryTree.numNodes]; omega⟩
    have hpiv_lhs : (DyckAreaVec.cast hn (toDyckAreaVec (A △ (B △ C)))).val piv = 0 := by
      rw [DyckAreaVec.val_cast_apply,
        toDyckAreaVec_node_of_gt A (B △ C) (by change A.numNodes + 1 ≤ A.numNodes + 1; omega),
        toDyckAreaVec_node_zero B C (by change A.numNodes + 1 - (A.numNodes + 1) = 0; omega)]
    have hpiv_rhs : 1 ≤ (toDyckAreaVec ((A △ B) △ C)).val piv := by
      rw [toDyckAreaVec_node_of_le (A △ B) C (by dsimp [piv]; omega)
        (by simp [BinaryTree.numNodes, piv])]
      exact Nat.le_add_left 1 _
    refine ⟨fun idx ↦ ?_, piv, by omega⟩
    rw [DyckAreaVec.val_cast_apply]
    let idx₀ := idx.cast hn.symm
    change (toDyckAreaVec (A △ (B △ C))).val idx₀ ≤ (toDyckAreaVec ((A △ B) △ C)).val idx
    have h0val : idx₀.val = idx.val := rfl
    by_cases h0 : idx.val = 0
    · rw [toDyckAreaVec_node_zero A (B △ C) (h0val ▸ h0), toDyckAreaVec_node_zero (A △ B) C h0]
    by_cases heq_a1 : idx.val = A.numNodes + 1
    · have hl := hpiv_lhs
      rw [← show idx = piv from Fin.ext heq_a1, DyckAreaVec.val_cast_apply] at hl
      change (toDyckAreaVec (A △ (B △ C))).val idx₀ = 0 at hl; omega
    by_cases h1 : idx.val = 1
    · have ha_pos : 1 ≤ A.numNodes := by dsimp [piv] at *; omega
      rw [toDyckAreaVec_node_of_le A (B △ C) (by rw [h0val]; omega) (by rw [h0val]; omega),
        toDyckAreaVec_node_of_le (A △ B) C (by omega) (by simp [BinaryTree.numNodes]; omega),
        toDyckAreaVec_node_zero A B (by dsimp only; omega)]
      have hu0 := (toDyckAreaVec A).le_index ⟨idx₀.val - 1, by rw [h0val]; omega⟩
      change (toDyckAreaVec A).val _ ≤ idx.val - 1 at hu0; omega
    by_cases hle_a : idx.val ≤ A.numNodes
    · rw [toDyckAreaVec_node_of_le A (B △ C) (by rw [h0val]; omega) (h0val ▸ hle_a),
        toDyckAreaVec_node_of_le (A △ B) C (by omega) (by simp [BinaryTree.numNodes]; omega),
        toDyckAreaVec_node_of_le A B (by dsimp only; omega) (by dsimp only; omega)]
      let r : Fin A.numNodes := ⟨idx.val - 2, by omega⟩
      have hr : r.val + 1 < A.numNodes := by dsimp only [r]; omega
      have hstep := (toDyckAreaVec A).step_le r hr
      rw [show (⟨idx₀.val - 1, by rw [h0val]; omega⟩ : Fin A.numNodes) = ⟨r.val + 1, hr⟩ from
          Fin.ext (by change idx.val - 1 = idx.val - 2 + 1; omega),
        show (⟨idx.val - 1 - 1, by omega⟩ : Fin A.numNodes) = r from
          Fin.ext (by change idx.val - 1 - 1 = idx.val - 2; omega)]; omega
    by_cases hle_ab : idx.val ≤ A.numNodes + 1 + B.numNodes
    · rw [toDyckAreaVec_node_of_gt A (B △ C) (by rw [h0val]; omega),
        toDyckAreaVec_node_of_le B C (by dsimp only; rw [h0val]; omega)
          (by dsimp only; rw [h0val]; omega),
        toDyckAreaVec_node_of_le (A △ B) C (by omega) (by simp [BinaryTree.numNodes]; omega),
        toDyckAreaVec_node_of_gt A B (by dsimp only; omega),
        show (⟨idx₀.val - (A.numNodes + 1) - 1, by rw [h0val]; omega⟩ : Fin B.numNodes) =
          ⟨idx.val - 1 - (A.numNodes + 1), by omega⟩ from
          Fin.ext (by
            change idx.val - (A.numNodes + 1) - 1 = idx.val - 1 - (A.numNodes + 1); omega)]
    rw [toDyckAreaVec_node_of_gt A (B △ C) (by rw [h0val]; omega),
      toDyckAreaVec_node_of_gt B C (by dsimp only; rw [h0val]; omega),
      toDyckAreaVec_node_of_gt (A △ B) C (by simp [BinaryTree.numNodes]; omega)]
    exact le_of_eq (congrArg (toDyckAreaVec C).val (Fin.ext (by
      change idx.val - (A.numNodes + 1) - (B.numNodes + 1) =
        idx.val - ((A.numNodes + B.numNodes + 1) + 1); omega)))
  | left R hstep ih =>
    have h1 : DyckAreaVec.cast (RotationStep.left R hstep).numNodes_eq (toDyckAreaVec (_ △ R)) =
        DyckAreaVec.cast (by simp [BinaryTree.numNodes, Nat.add_right_comm])
          (DyckAreaVec.graft (DyckAreaVec.cast hstep.numNodes_eq (toDyckAreaVec _))
            (toDyckAreaVec R)) := by
      rw [toDyckAreaVec_node, DyckAreaVec.cast_trans]
      conv_rhs => rw [← DyckAreaVec.cast_refl _ (toDyckAreaVec R)]
      exact DyckAreaVec.cast_graft_congr hstep.numNodes_eq rfl _ _ _ _
    rw [h1, toDyckAreaVec_node]
    exact (DyckAreaVec.cast _).lt_iff_lt.mpr (DyckAreaVec.graft_lt_graft_left ih (toDyckAreaVec R))
  | right L hstep ih =>
    have h1 : DyckAreaVec.cast (RotationStep.right L hstep).numNodes_eq (toDyckAreaVec (L △ _)) =
        DyckAreaVec.cast (by simp [BinaryTree.numNodes, Nat.add_right_comm])
          (DyckAreaVec.graft (toDyckAreaVec L)
            (DyckAreaVec.cast hstep.numNodes_eq (toDyckAreaVec _))) := by
      rw [toDyckAreaVec_node, DyckAreaVec.cast_trans]
      conv_rhs => rw [← DyckAreaVec.cast_refl _ (toDyckAreaVec L)]
      exact DyckAreaVec.cast_graft_congr rfl hstep.numNodes_eq _ _ _ _
    rw [h1, toDyckAreaVec_node]
    exact (DyckAreaVec.cast _).lt_iff_lt.mpr
      (DyckAreaVec.graft_lt_graft_right (toDyckAreaVec L) ih)

/-- Every Tamari relation $t \le_{\mathrm{Tam}} t'$ preserves componentwise inequality of preorder
area vectors `BinaryTree.toDyckAreaVec`. -/
theorem TamariLE.toDyckAreaVec_le {t t' : BinaryTree Unit} (h : TamariLE t t') :
    DyckAreaVec.cast h.numNodes_eq (toDyckAreaVec t) ≤ toDyckAreaVec t' := by
  induction h with
  | refl => simp
  | tail _ hstep ih =>
    have hcast := (DyckAreaVec.cast hstep.numNodes_eq).monotone ih
    rw [DyckAreaVec.cast_trans] at hcast
    exact hcast.trans hstep.toDyckAreaVec_lt.le

/-- Every strict Tamari relation ($t \le_{\mathrm{Tam}} t'$ with $t \ne t'$) strictly increases
the preorder area vector `BinaryTree.toDyckAreaVec`. -/
theorem TamariLE.toDyckAreaVec_lt_of_ne {t t' : BinaryTree Unit} (h : TamariLE t t')
    (hne : t ≠ t') : DyckAreaVec.cast h.numNodes_eq (toDyckAreaVec t) < toDyckAreaVec t' := by
  induction h with
  | refl => exact (hne rfl).elim
  | tail hprev hstep _ =>
    have hprev' : TamariLE t _ := hprev
    have hcast := (DyckAreaVec.cast hstep.numNodes_eq).monotone hprev'.toDyckAreaVec_le
    rw [DyckAreaVec.cast_trans] at hcast
    exact lt_of_le_of_lt hcast hstep.toDyckAreaVec_lt

end BinaryTree

namespace DyckWord

/-- Type wrapper equipping Dyck words of semilength `n` with the Tamari lattice structure
(avoiding instance collision with Mathlib's subword `PartialOrder DyckWord`). -/
@[ext]
structure TamariDyckWord (n : ℕ) where
  /-- Underlying semilength-`n` Dyck word. -/
  val : {p : DyckWord // p.semilength = n}
  deriving DecidableEq

/-- Canonical equivalence `TamariDyckWord n ≃ PalloVec n`. -/
def tamariDyckWordEquivPalloVec (n : ℕ) : TamariDyckWord n ≃ PalloVec n where
  toFun d := equivPalloVec n d.val
  invFun w := ⟨(equivPalloVec n).symm w⟩
  left_inv d := by cases d; exact congrArg TamariDyckWord.mk ((equivPalloVec n).symm_apply_apply _)
  right_inv w := (equivPalloVec n).apply_symm_apply w

/-- Finite `Fintype` instance on `TamariDyckWord n`. -/
instance instFintypeTamariDyckWord (n : ℕ) : Fintype (TamariDyckWord n) :=
  Fintype.ofEquiv (PalloVec n) (tamariDyckWordEquivPalloVec n).symm

/-- Tamari lattice structure on `TamariDyckWord n`. -/
instance instLatticeTamariDyckWord (n : ℕ) : Lattice (TamariDyckWord n) where
  le x y := tamariDyckWordEquivPalloVec n x ≤ tamariDyckWordEquivPalloVec n y
  le_refl _ := le_rfl
  le_trans _ _ _ := le_trans
  le_antisymm _ _ h₁ h₂ := (tamariDyckWordEquivPalloVec n).injective (le_antisymm h₁ h₂)
  sup x y := (tamariDyckWordEquivPalloVec n).symm
    (tamariDyckWordEquivPalloVec n x ⊔ tamariDyckWordEquivPalloVec n y)
  le_sup_left _ _ := by rw [Equiv.apply_symm_apply]; exact le_sup_left
  le_sup_right _ _ := by rw [Equiv.apply_symm_apply]; exact le_sup_right
  sup_le _ _ _ hx hy := by rw [Equiv.apply_symm_apply]; exact sup_le hx hy
  inf x y := (tamariDyckWordEquivPalloVec n).symm
    (tamariDyckWordEquivPalloVec n x ⊓ tamariDyckWordEquivPalloVec n y)
  inf_le_left _ _ := by rw [Equiv.apply_symm_apply]; exact inf_le_left
  inf_le_right _ _ := by rw [Equiv.apply_symm_apply]; exact inf_le_right
  le_inf _ _ _ hx hy := by rw [Equiv.apply_symm_apply]; exact le_inf hx hy

/-- Bounded Tamari order on `TamariDyckWord n`. -/
instance instBoundedOrderTamariDyckWord (n : ℕ) : BoundedOrder (TamariDyckWord n) where
  bot := (tamariDyckWordEquivPalloVec n).symm ⊥
  bot_le x := by
    change tamariDyckWordEquivPalloVec n ((tamariDyckWordEquivPalloVec n).symm ⊥) ≤ _
    rw [Equiv.apply_symm_apply]; exact bot_le
  top := (tamariDyckWordEquivPalloVec n).symm ⊤
  le_top x := by
    change _ ≤ tamariDyckWordEquivPalloVec n ((tamariDyckWordEquivPalloVec n).symm ⊤)
    rw [Equiv.apply_symm_apply]; exact le_top

/-- Order isomorphism between `TamariDyckWord n` and `PalloVec n`. -/
def tamariDyckWordOrderIsoPalloVec (n : ℕ) : TamariDyckWord n ≃o PalloVec n where
  toEquiv := tamariDyckWordEquivPalloVec n
  map_rel_iff' := Iff.rfl

/-- Underlying map of `DyckWord.tamariDyckWordOrderIsoPalloVec`. -/
@[simp, grind =] theorem tamariDyckWordOrderIsoPalloVec_apply {n : ℕ} (x : TamariDyckWord n) :
    tamariDyckWordOrderIsoPalloVec n x = equivPalloVec n x.val := by rfl

end DyckWord

namespace PalloVec

/-- Canonical tree-mediated bijection $\Theta_n := \alpha \circ \omega^{-1} :
\mathrm{Pallo}_n \xrightarrow{\sim} \mathrm{Area}_n$. -/
def toDyckAreaVecEquiv (n : ℕ) : PalloVec n ≃ DyckAreaVec n :=
  (BinaryTree.treesEquivPalloVec n).symm.trans (BinaryTree.treesEquivDyckAreaVec n)

/-- `toDyckAreaVecEquiv n` intertwines `treesEquivPalloVec n` with `treesEquivDyckAreaVec n`. -/
theorem toDyckAreaVecEquiv_treesEquivPalloVec {n : ℕ}
    (t : BinaryTree.treesOfNumNodesEq n) :
    toDyckAreaVecEquiv n (BinaryTree.treesEquivPalloVec n t) =
      BinaryTree.treesEquivDyckAreaVec n t := by
  change BinaryTree.treesEquivDyckAreaVec n
    ((BinaryTree.treesEquivPalloVec n).symm (BinaryTree.treesEquivPalloVec n t)) = _
  rw [Equiv.symm_apply_apply]

/-- Canonical bijection $\Phi_n \circ \Theta_n : \mathrm{Pallo}_n \xrightarrow{\sim}
\mathrm{Kup}_n$ from Pallo bracket vectors to Kupisch sequences. -/
def toKupischSeqEquiv (n : ℕ) : PalloVec n ≃ KupischSeq n :=
  (toDyckAreaVecEquiv n).trans (DyckAreaVec.orderIsoKupischSeq n).toEquiv

/-- Evaluation of `PalloVec.toKupischSeqEquiv` via `DyckAreaVec.orderIsoKupischSeq`. -/
@[simp, grind =] theorem toKupischSeqEquiv_apply {n : ℕ} (w : PalloVec n) :
    toKupischSeqEquiv n w = DyckAreaVec.orderIsoKupischSeq n (toDyckAreaVecEquiv n w) := by rfl

/-- $\Theta_n : \mathrm{Pallo}_n \to \mathrm{Area}_n$ is strictly order-preserving. -/
theorem strictMono_toDyckAreaVecEquiv (n : ℕ) : StrictMono (toDyckAreaVecEquiv n) := by
  intro u v huv
  let t := (BinaryTree.treesEquivPalloVec n).symm u
  let t' := (BinaryTree.treesEquivPalloVec n).symm v
  have htam : BinaryTree.TamariLE t.val t'.val :=
    (BinaryTree.tamariLE_iff_treesEquivPalloVec_le t t').mpr
      (by simpa [t, t'] using huv.le)
  have hne : t.val ≠ t'.val := fun h ↦ huv.ne <| by
    have hsub : t = t' := Subtype.ext h
    simpa [t, t'] using congrArg (BinaryTree.treesEquivPalloVec n) hsub
  have hlt := htam.toDyckAreaVec_lt_of_ne hne
  have hcast :=
    (DyckAreaVec.cast (BinaryTree.mem_treesOfNumNodesEq.mp t'.property)).lt_iff_lt.mpr hlt
  rw [DyckAreaVec.cast_trans] at hcast
  simpa [toDyckAreaVecEquiv, t, t'] using hcast

/-- $\Theta_n : \mathrm{Pallo}_n \to \mathrm{Area}_n$ is order-preserving. -/
theorem monotone_toDyckAreaVecEquiv (n : ℕ) : Monotone (toDyckAreaVecEquiv n) :=
  (strictMono_toDyckAreaVecEquiv n).monotone

/-- $\Phi_n \circ \Theta_n : \mathrm{Pallo}_n \to \mathrm{Kup}_n$ is strictly order-preserving. -/
theorem strictMono_toKupischSeqEquiv (n : ℕ) : StrictMono (toKupischSeqEquiv n) :=
  (DyckAreaVec.orderIsoKupischSeq n).strictMono.comp (strictMono_toDyckAreaVecEquiv n)

/-- $\Phi_n \circ \Theta_n : \mathrm{Pallo}_n \to \mathrm{Kup}_n$ is order-preserving. -/
theorem monotone_toKupischSeqEquiv (n : ℕ) : Monotone (toKupischSeqEquiv n) :=
  (strictMono_toKupischSeqEquiv n).monotone

/-- Componentwise dominance $u \le v$ in `PalloVec n` implies entrywise dominance of the
associated Nakayama Cartan matrices over `ℕ`. -/
theorem cartanMatrix_nat_le_of_le {n : ℕ} {u v : PalloVec n} (huv : u ≤ v) (i j : Fin n) :
    (toKupischSeqEquiv n u).cartanMatrix ℕ i j ≤ (toKupischSeqEquiv n v).cartanMatrix ℕ i j :=
  (KupischSeq.le_iff_cartanMatrix_nat_le.mp (monotone_toKupischSeqEquiv n huv)) i j

/-- Componentwise dominance $u \le v$ in `PalloVec n` implies entrywise dominance of the
associated Nakayama Cartan matrices over `ℤ`. -/
theorem cartanMatrix_int_le_of_le {n : ℕ} {u v : PalloVec n} (huv : u ≤ v) (i j : Fin n) :
    (toKupischSeqEquiv n u).cartanMatrix ℤ i j ≤ (toKupischSeqEquiv n v).cartanMatrix ℤ i j :=
  (KupischSeq.le_iff_cartanMatrix_int_le.mp (monotone_toKupischSeqEquiv n huv)) i j

/-! ### Low-rank coincidence ($n \le 2$) and pentagon $N_5$ separation ($n = 3$) -/

private lemma bot_or_top_of_card_two {α : Type*} [PartialOrder α] [BoundedOrder α] [Fintype α]
    (hcard : Fintype.card α = 2) (hbt : (⊥ : α) ≠ ⊤) (x : α) : x = ⊥ ∨ x = ⊤ := by
  classical
  have huniv : (Finset.univ : Finset α) = {⊥, ⊤} := by
    symm
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_univ, hcard, Finset.card_pair hbt]
  have hx : x ∈ ({⊥, ⊤} : Finset α) := huniv ▸ Finset.mem_univ x
  simpa using hx

/-- For $n \le 2$, $\Theta_n : \mathrm{Pallo}_n \xrightarrow{\sim} \mathrm{Area}_n$ is an order
isomorphism. -/
def toDyckAreaVecOrderIsoOfLeTwo {n : ℕ} (hn : n ≤ 2) : PalloVec n ≃o DyckAreaVec n where
  toEquiv := toDyckAreaVecEquiv n
  map_rel_iff' {u v} := by
    refine ⟨fun h ↦ ?_, fun h ↦ monotone_toDyckAreaVecEquiv n h⟩
    match n with
    | 0 => exact le_of_eq (Subsingleton.elim u v)
    | 1 => exact le_of_eq (Subsingleton.elim u v)
    | 2 =>
      have hcP : Fintype.card (PalloVec 2) = 2 := by rw [card_eq_catalan, catalan_two]
      rcases bot_or_top_of_card_two hcP bot_ne_top u with rfl | rfl
      · exact bot_le
      · rcases bot_or_top_of_card_two hcP bot_ne_top v with rfl | rfl
        · exfalso
          exact not_le_of_gt (strictMono_toDyckAreaVecEquiv 2 (bot_lt_top : (⊥ : PalloVec 2) < ⊤)) h
        · exact le_rfl
    | _ + 3 => omega

/-- Underlying map of `PalloVec.toDyckAreaVecOrderIsoOfLeTwo`. -/
@[simp, grind =] theorem toDyckAreaVecOrderIsoOfLeTwo_apply {n : ℕ} (hn : n ≤ 2) (w : PalloVec n) :
    toDyckAreaVecOrderIsoOfLeTwo hn w = toDyckAreaVecEquiv n w := by rfl

/-- Pentagon element $p_1 = (0, 0, 0) \in \mathrm{Pallo}_3$. -/
@[expose] def pentagonP1 : PalloVec 3 := mk ![0, 0, 0] (by decide)

/-- Pentagon element $p_2 = (0, 0, 1) \in \mathrm{Pallo}_3$. -/
@[expose] def pentagonP2 : PalloVec 3 := mk ![0, 0, 1] (by decide)

/-- Pentagon element $p_3 = (0, 1, 0) \in \mathrm{Pallo}_3$. -/
@[expose] def pentagonP3 : PalloVec 3 := mk ![0, 1, 0] (by decide)

/-- Pentagon element $p_4 = (0, 0, 2) \in \mathrm{Pallo}_3$. -/
@[expose] def pentagonP4 : PalloVec 3 := mk ![0, 0, 2] (by decide)

/-- Pentagon element $p_5 = (0, 1, 2) \in \mathrm{Pallo}_3$. -/
@[expose] def pentagonP5 : PalloVec 3 := mk ![0, 1, 2] (by decide)

/-- Strict chain comparison $p_2 < p_4$ in the pentagon lattice `PalloVec 3`. -/
theorem pentagonP2_lt_pentagonP4 : pentagonP2 < pentagonP4 := by
  rw [lt_iff]; exact ⟨by decide, ⟨2, by decide⟩, by decide⟩

/-- Meet identity $p_2 \wedge p_3 = p_1$ in `PalloVec 3`. -/
theorem pentagonP2_inf_pentagonP3 : pentagonP2 ⊓ pentagonP3 = pentagonP1 := by decide

/-- Meet identity $p_4 \wedge p_3 = p_1$ in `PalloVec 3`. -/
theorem pentagonP4_inf_pentagonP3 : pentagonP4 ⊓ pentagonP3 = pentagonP1 := by decide

private lemma pentagon_eq_p5_of_ge {z : PalloVec 3} (h2 : pentagonP2 ≤ z) (h3 : pentagonP3 ≤ z) :
    z = pentagonP5 := by
  have hz0 : z.val 0 = 0 := val_zero z
  have hz1 : z.val 1 = 1 := le_antisymm (z.le_index 1) (h3 1)
  have hz2_ge : 1 ≤ z.val 2 := h2 2
  have hz2_le : z.val 2 ≤ 2 := z.le_index 2
  have hz2_ne1 : z.val 2 ≠ 1 := fun h1 ↦ by
    have hbr := z.bracket_le (i := 2) (j := 1) (by decide) (by change 2 - z.val 2 ≤ 1; omega)
    change 2 - z.val 2 ≤ 1 - z.val 1 at hbr; omega
  have hz2 : z.val 2 = 2 := by omega
  ext i; fin_cases i
  · exact hz0
  · exact hz1
  · exact hz2

/-- Join identity $p_2 \vee p_3 = p_5$ in `PalloVec 3`. -/
theorem pentagonP2_sup_pentagonP3 : pentagonP2 ⊔ pentagonP3 = pentagonP5 :=
  le_antisymm (sup_le (by decide) (by decide))
    (pentagon_eq_p5_of_ge le_sup_left le_sup_right).symm.le

/-- Join identity $p_4 \vee p_3 = p_5$ in `PalloVec 3`. -/
theorem pentagonP4_sup_pentagonP3 : pentagonP4 ⊔ pentagonP3 = pentagonP5 :=
  le_antisymm (sup_le (by decide) (by decide))
    (pentagon_eq_p5_of_ge (pentagonP2_lt_pentagonP4.le.trans le_sup_left) le_sup_right).symm.le

/-- Explicit modular-law violation in `PalloVec 3`: $p_2 \le p_4$ yet
$p_2 \vee (p_3 \wedge p_4) \ne (p_2 \vee p_3) \wedge p_4$. -/
theorem pentagon_modular_violation :
    pentagonP2 ⊔ (pentagonP3 ⊓ pentagonP4) ≠ (pentagonP2 ⊔ pentagonP3) ⊓ pentagonP4 := by
  have h1 : pentagonP3 ⊓ pentagonP4 = pentagonP1 := by rw [inf_comm, pentagonP4_inf_pentagonP3]
  have h2 : pentagonP2 ⊔ pentagonP1 = pentagonP2 := sup_eq_left.mpr (by decide)
  have h3 : pentagonP5 ⊓ pentagonP4 = pentagonP4 := inf_eq_right.mpr (by decide)
  rw [h1, h2, pentagonP2_sup_pentagonP3, h3]
  exact pentagonP2_lt_pentagonP4.ne

/-- `PalloVec 3` (and hence the Tamari lattice $\mathrm{Tam}_3$) is not modular. -/
theorem not_isModularLattice_three : ¬ IsModularLattice (PalloVec 3) := fun hmod ↦ by
  have hassoc := @sup_inf_assoc_of_le (PalloVec 3) _ hmod pentagonP2 pentagonP3 pentagonP4
    pentagonP2_lt_pentagonP4.le
  exact pentagon_modular_violation hassoc.symm

/-- `PalloVec 3` violates the distributive law, separating it from the distributive lattice
`DyckAreaVec 3`. -/
theorem not_distrib_three :
    ¬ ∀ x y z : PalloVec 3, (x ⊔ y) ⊓ (x ⊔ z) ≤ x ⊔ (y ⊓ z) := by
  intro hdist
  have hle := hdist pentagonP2 pentagonP3 pentagonP4
  have h24 : pentagonP2 ⊔ pentagonP4 = pentagonP4 := sup_eq_right.mpr pentagonP2_lt_pentagonP4.le
  have h34 : pentagonP3 ⊓ pentagonP4 = pentagonP1 := by rw [inf_comm, pentagonP4_inf_pentagonP3]
  have h21 : pentagonP2 ⊔ pentagonP1 = pentagonP2 := sup_eq_left.mpr (by decide)
  have h54 : pentagonP5 ⊓ pentagonP4 = pentagonP4 := inf_eq_right.mpr (by decide)
  rw [pentagonP2_sup_pentagonP3, h24, h54, h34, h21] at hle
  exact not_le_of_gt pentagonP2_lt_pentagonP4 hle

/-- Incomparability $p_3 \not\le p_4$ in `PalloVec 3`. -/
theorem not_pentagonP3_le_pentagonP4 : ¬ pentagonP3 ≤ pentagonP4 := by decide

/-- Strict Stanley--Dyck dominance $\Theta_3(p_3) = (0, 1, 0) < (0, 1, 1) = \Theta_3(p_4)$ despite
$p_3 \not\le p_4$ in `PalloVec 3`, proving $\Theta_3$ is not an order isomorphism. -/
theorem toDyckAreaVecEquiv_pentagonP3_lt_pentagonP4 :
    toDyckAreaVecEquiv 3 pentagonP3 < toDyckAreaVecEquiv 3 pentagonP4 := by
  let t₁ : BinaryTree Unit := .nil △ .nil
  let t₃ : BinaryTree.treesOfNumNodesEq 3 := ⟨t₁ △ t₁, by simp [t₁]⟩
  let t₄ : BinaryTree.treesOfNumNodesEq 3 := ⟨(.nil △ t₁) △ .nil, by simp [t₁]⟩
  have ht1_p : (BinaryTree.toPalloVec t₁).val ⟨0, by simp [t₁]⟩ = 0 := by simp [t₁]
  have hp3 : BinaryTree.treesEquivPalloVec 3 t₃ = pentagonP3 := ext fun i ↦ by
    simp only [BinaryTree.treesEquivPalloVec_apply, val_cast_apply]; fin_cases i
    · exact val_zero _
    · exact BinaryTree.toPalloVec_node_apply_eq t₁ t₁ rfl
    · rw [BinaryTree.toPalloVec_node_apply_gt t₁ t₁ (by decide)]; exact ht1_p
  have hp4 : BinaryTree.treesEquivPalloVec 3 t₄ = pentagonP4 := ext fun i ↦ by
    simp only [BinaryTree.treesEquivPalloVec_apply, val_cast_apply]; fin_cases i
    · exact val_zero _
    · rw [BinaryTree.toPalloVec_node_apply_lt (.nil △ t₁) .nil (by decide),
        BinaryTree.toPalloVec_node_apply_gt .nil t₁ (by decide)]; exact ht1_p
    · exact BinaryTree.toPalloVec_node_apply_eq (.nil △ t₁) .nil rfl
  have ha3 : BinaryTree.treesEquivDyckAreaVec 3 t₃ = DyckAreaVec.mk ![0, 1, 0] (by decide) :=
    DyckAreaVec.ext fun i ↦ by
      simp only [BinaryTree.treesEquivDyckAreaVec_apply, DyckAreaVec.val_cast_apply]; fin_cases i
      · exact DyckAreaVec.val_zero _
      · rw [BinaryTree.toDyckAreaVec_node_of_le t₁ t₁ (by decide) (by decide)]
        exact congrArg (· + 1) (DyckAreaVec.val_zero _)
      · rw [BinaryTree.toDyckAreaVec_node_of_gt t₁ t₁ (by decide)]; exact DyckAreaVec.val_zero _
  have ha4 : BinaryTree.treesEquivDyckAreaVec 3 t₄ = DyckAreaVec.mk ![0, 1, 1] (by decide) :=
    DyckAreaVec.ext fun i ↦ by
      simp only [BinaryTree.treesEquivDyckAreaVec_apply, DyckAreaVec.val_cast_apply]; fin_cases i
      · exact DyckAreaVec.val_zero _
      · rw [BinaryTree.toDyckAreaVec_node_of_le (.nil △ t₁) .nil (by decide) (by decide)]
        exact congrArg (· + 1) (DyckAreaVec.val_zero _)
      · rw [BinaryTree.toDyckAreaVec_node_of_le (.nil △ t₁) .nil (by decide) (by decide),
          BinaryTree.toDyckAreaVec_node_of_gt .nil t₁ (by decide)]
        exact congrArg (· + 1) (DyckAreaVec.val_zero _)
  rw [← hp3, ← hp4, toDyckAreaVecEquiv_treesEquivPalloVec, toDyckAreaVecEquiv_treesEquivPalloVec,
    ha3, ha4, DyckAreaVec.lt_iff]
  exact ⟨by decide, ⟨2, by decide⟩, by decide⟩

end PalloVec

end PaperLib
