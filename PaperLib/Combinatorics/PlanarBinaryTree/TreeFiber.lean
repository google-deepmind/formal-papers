module

public import PaperLib.Combinatorics.PlanarBinaryTree.OverUnder
public import PaperLib.Combinatorics.PlanarBinaryTree.ShuffleDecomposition
public import Mathlib.Combinatorics.Enumerative.Catalan.Tree

import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Option

/-!
# Maximum-Splitting of Permutations, the Loday--Ronco Surjection, and Tree Fibers

This module develops maximum-splitting of permutations (`Equiv.Perm.insertMaxAt`,
`Equiv.Perm.removeMaxAt`, `Equiv.Perm.maxSplitEquiv`), the Loday--Ronco surjection
`Equiv.Perm.permToTree` from permutations `Equiv.Perm (Fin n)` onto planar binary trees
`BinaryTree Unit`, small-degree evaluations, and the permutation fibers `BinaryTree.treeFiber`
with their shuffle-factorization bijections `BinaryTree.treeFiberNodeEquiv`, binomial
cardinality recursion, and fiber partition of `Equiv.Perm (Fin n)` over
`BinaryTree.treesOfNumNodesEq n`.

## Main declarations

- `Equiv.Perm.insertMaxAt`, `Equiv.Perm.removeMaxAt`, `Equiv.Perm.maxSplitEquiv`: insertion and
  removal of the maximum element `Fin.last m` and unique decomposition into position, left/right
  block permutations, and a `(p, m - p)`-shuffle.
- `Equiv.Perm.permToTree`, `Equiv.Perm.numNodes_permToTree`, `Equiv.Perm.permToTree_surjective`:
  the recursive Loday--Ronco surjection from `Equiv.Perm (Fin n)` to planar binary trees.
- `BinaryTree.treeFiber`, `BinaryTree.treeFiberNodeEquiv`, `BinaryTree.card_treeFiber_node`,
  `BinaryTree.sum_treeFiber_node`, `BinaryTree.treesOfNumNodesEq_biUnion_treeFiber`,
  `BinaryTree.sum_treesOfNumNodesEq_treeFiber`: permutation fibers of trees, canonical
  product-with-shuffle equivalences, disjointness, binomial fiber counts, and degree-`n` fiber
  partitions.

## References

* João N. Esteves, *A Quantization of the Loday-Ronco Hopf Algebra*, arXiv:2109.09680 (2021)
  (source licensed under CC BY 4.0).
-/

public section

open scoped BinaryTree

/-! ### Maximum-splitting of permutations and the surjection onto planar binary trees -/

namespace Equiv.Perm

/-- Inserts the maximum `Fin.last m` at position `p : Fin (m + 1)` and shifts `π : Perm (Fin m)`
onto the remaining indices via `p.succAbove` and `Fin.castSucc`. -/
def insertMaxAt {m : ℕ} (p : Fin (m + 1)) (π : Equiv.Perm (Fin m)) :
    Equiv.Perm (Fin (m + 1)) :=
  (finSuccEquiv' p).trans ((Equiv.optionCongr π).trans finSuccEquivLast.symm)

/-- Definitional expansion of `Equiv.Perm.insertMaxAt`. -/
theorem insertMaxAt_def {m : ℕ} (p : Fin (m + 1)) (π : Equiv.Perm (Fin m)) :
    insertMaxAt p π =
      (finSuccEquiv' p).trans ((Equiv.optionCongr π).trans finSuccEquivLast.symm) := by
  rfl

/-- `insertMaxAt p π` sends position `p` to the maximum value `Fin.last m`. -/
@[simp, grind =]
theorem insertMaxAt_apply_self {m : ℕ} (p : Fin (m + 1)) (π : Equiv.Perm (Fin m)) :
    insertMaxAt p π p = Fin.last m := by
  simp [insertMaxAt]

/-- `insertMaxAt p π` maps `p.succAbove i` to `(π i).castSucc`. -/
@[simp, grind =]
theorem insertMaxAt_apply_succAbove {m : ℕ} (p : Fin (m + 1)) (π : Equiv.Perm (Fin m))
    (i : Fin m) : insertMaxAt p π (p.succAbove i) = (π i).castSucc := by
  simp [insertMaxAt]

/-- Explicit value of `insertMaxAt p π` on indices strictly below `p`. -/
theorem insertMaxAt_apply_of_lt {m : ℕ} (p : Fin (m + 1)) (π : Equiv.Perm (Fin m))
    {x : Fin (m + 1)} (hx : x < p) :
    insertMaxAt p π x = (π ⟨x.val, by omega⟩).castSucc := by
  have hlt : Fin.castSucc ⟨x.val, by omega⟩ < p := Fin.lt_def.mpr hx
  have hsub : p.succAbove ⟨x.val, by omega⟩ = x := by
    rw [Fin.succAbove_of_castSucc_lt _ _ hlt]; ext; rfl
  conv_lhs => rw [← hsub, insertMaxAt_apply_succAbove]

/-- Explicit value of `insertMaxAt p π` on indices strictly above `p`. -/
theorem insertMaxAt_apply_of_gt {m : ℕ} (p : Fin (m + 1)) (π : Equiv.Perm (Fin m))
    {x : Fin (m + 1)} (hx : p < x) :
    insertMaxAt p π x = (π ⟨x.val - 1, by omega⟩).castSucc := by
  have hle : p ≤ Fin.castSucc ⟨x.val - 1, by omega⟩ :=
    Fin.le_def.mpr (by rw [Fin.lt_def] at hx; simp; omega)
  have hsub : p.succAbove ⟨x.val - 1, by omega⟩ = x := by
    rw [Fin.succAbove_of_le_castSucc _ _ hle]; ext; simp; omega
  conv_lhs => rw [← hsub, insertMaxAt_apply_succAbove]

/-- The inverse of `insertMaxAt p π` sends `Fin.last m` back to `p`. -/
@[simp, grind =]
theorem insertMaxAt_symm_last {m : ℕ} (p : Fin (m + 1)) (π : Equiv.Perm (Fin m)) :
    (insertMaxAt p π)⁻¹ (Fin.last m) = p :=
  (insertMaxAt p π).symm_apply_eq.mpr (insertMaxAt_apply_self p π).symm

private def permOptionOfMax {m : ℕ} (σ : Equiv.Perm (Fin (m + 1))) :
    Equiv.Perm (Option (Fin m)) :=
  (finSuccEquiv' (σ⁻¹ (Fin.last m))).symm.trans (σ.trans finSuccEquivLast)

private lemma permOptionOfMax_none {m : ℕ} (σ : Equiv.Perm (Fin (m + 1))) :
    permOptionOfMax σ none = none := by
  simp [permOptionOfMax]

/-- Removes the maximum `Fin.last m` from `σ : Perm (Fin (m + 1))`, returning the induced
permutation of `Fin m`. -/
def removeMaxAt {m : ℕ} (σ : Equiv.Perm (Fin (m + 1))) : Equiv.Perm (Fin m) :=
  Equiv.removeNone (permOptionOfMax σ)

private lemma optionCongr_removeMaxAt {m : ℕ} (σ : Equiv.Perm (Fin (m + 1))) :
    Equiv.optionCongr (removeMaxAt σ) = permOptionOfMax σ := by
  rw [removeMaxAt, map_equiv_removeNone, permOptionOfMax_none, Equiv.swap_self]
  ext x; rfl

/-- Reinserting `Fin.last m` at `σ⁻¹ (Fin.last m)` into `removeMaxAt σ` recovers `σ`. -/
@[grind =]
theorem insertMaxAt_removeMaxAt {m : ℕ} (σ : Equiv.Perm (Fin (m + 1))) :
    insertMaxAt (σ⁻¹ (Fin.last m)) (removeMaxAt σ) = σ := by
  rw [insertMaxAt, optionCongr_removeMaxAt, permOptionOfMax]
  ext x; simp

/-- Removing the maximum after `insertMaxAt p π` recovers `π`. -/
@[simp, grind =]
theorem removeMaxAt_insertMaxAt {m : ℕ} (p : Fin (m + 1)) (π : Equiv.Perm (Fin m)) :
    removeMaxAt (insertMaxAt p π) = π := by
  apply Equiv.optionCongr_injective
  rw [optionCongr_removeMaxAt]
  ext x
  cases x with
  | none => simp [permOptionOfMax_none]
  | some i => simp [permOptionOfMax]

/-- `insertMaxAt p` is injective in the reduced permutation `π`. -/
@[simp, grind =]
theorem insertMaxAt_inj_right {m : ℕ} {p : Fin (m + 1)} {π₁ π₂ : Equiv.Perm (Fin m)} :
    insertMaxAt p π₁ = insertMaxAt p π₂ ↔ π₁ = π₂ :=
  ⟨fun h ↦ by
    have hrem := congrArg removeMaxAt h
    rwa [removeMaxAt_insertMaxAt, removeMaxAt_insertMaxAt] at hrem,
  fun h ↦ h ▸ rfl⟩

/-- Relation between `removeMaxAt σ` and `σ` via `Fin.castSucc` and `Fin.succAbove`. -/
theorem castSucc_removeMaxAt {m : ℕ} (σ : Equiv.Perm (Fin (m + 1))) (i : Fin m) :
    (removeMaxAt σ i).castSucc = σ ((σ⁻¹ (Fin.last m)).succAbove i) := by
  conv_rhs => lhs; rw [← insertMaxAt_removeMaxAt σ]
  rw [insertMaxAt_apply_succAbove]

/-- Variant of `castSucc_removeMaxAt` given an explicit preimage `hp : σ p = Fin.last m`. -/
theorem castSucc_removeMaxAt_eq {m : ℕ} (σ : Equiv.Perm (Fin (m + 1))) {p : Fin (m + 1)}
    (hp : σ p = Fin.last m) (i : Fin m) :
    (removeMaxAt σ i).castSucc = σ (p.succAbove i) := by
  have hpinv : σ⁻¹ (Fin.last m) = p := σ.symm_apply_eq.mpr hp.symm
  rw [← hpinv, castSucc_removeMaxAt]

private noncomputable def maxSplitAt {m : ℕ} (σ : Equiv.Perm (Fin (m + 1)))
    (p : Fin (m + 1)) :
    Equiv.Perm (Fin p.val) × Equiv.Perm (Fin (m - p.val)) ×
      ↥(shufflesFinset p.val (m - p.val)) :=
  let π₀ := (finCongr (Nat.add_sub_of_le (Fin.is_le p)).symm).permCongr (removeMaxAt σ)
  ((shuffleSplitLeft p.val (m - p.val) π₀⁻¹)⁻¹,
   (shuffleSplitRight p.val (m - p.val) π₀⁻¹)⁻¹,
   ⟨shuffleSplitShuffle p.val (m - p.val) π₀⁻¹, shuffleSplitShuffle_mem _ _ _⟩)

private lemma maxSplitAt_heq {m : ℕ} (σ : Equiv.Perm (Fin (m + 1)))
    {p q : Fin (m + 1)} (hqp : q = p)
    {ρ : Equiv.Perm (Fin p.val)} {τ : Equiv.Perm (Fin (m - p.val))}
    {w : Equiv.Perm (Fin (p.val + (m - p.val)))} (hw : w ∈ shufflesFinset p.val (m - p.val))
    (hrem : removeMaxAt σ =
      (finCongr (Nat.add_sub_of_le (Fin.is_le p))).permCongr (w * concatPerm ρ τ)) :
    HEq (maxSplitAt σ q) (ρ, τ, (⟨w, hw⟩ : ↥(shufflesFinset p.val (m - p.val)))) := by
  subst hqp
  refine heq_of_eq ?_
  dsimp only [maxSplitAt]
  have hπ : (finCongr (Nat.add_sub_of_le (Fin.is_le q)).symm).permCongr (removeMaxAt σ) =
      w * concatPerm ρ τ := by
    rw [hrem]; ext x; simp
  have hinv : (w * concatPerm ρ τ)⁻¹ = concatPerm ρ⁻¹ τ⁻¹ * w⁻¹ := by
    rw [mul_inv_rev, concatPerm_inv]
  have hw' : IsShufflePerm q.val (m - q.val) w := mem_shufflesFinset.mp hw
  refine Prod.ext ?_ (Prod.ext ?_ (Subtype.ext ?_))
  · simp [hπ, hinv, shuffleSplitLeft_mul_inv _ _ hw']
  · simp [hπ, hinv, shuffleSplitRight_mul_inv _ _ hw']
  · simp [hπ, hinv, shuffleSplitShuffle_mul_inv _ _ hw']

/-- Unique decomposition of `Equiv.Perm (Fin (m + 1))` into the position `p` of `Fin.last m`,
left/right block permutations `ρ, τ`, and a `(p, m - p)`-shuffle `w` with
`σ = insertMaxAt p (w * concatPerm ρ τ)`. -/
noncomputable def maxSplitEquiv (m : ℕ) :
    Equiv.Perm (Fin (m + 1)) ≃
      Σ p : Fin (m + 1),
        Equiv.Perm (Fin p.val) × Equiv.Perm (Fin (m - p.val)) ×
          ↥(shufflesFinset p.val (m - p.val)) where
  toFun σ := ⟨σ⁻¹ (Fin.last m), maxSplitAt σ (σ⁻¹ (Fin.last m))⟩
  invFun s :=
    insertMaxAt s.1
      ((finCongr (Nat.add_sub_of_le (Fin.is_le s.1))).permCongr
        (s.2.2.2.val * concatPerm s.2.1 s.2.2.1))
  left_inv σ := by
    dsimp only [maxSplitAt]
    set p := σ⁻¹ (Fin.last m)
    set h := Nat.add_sub_of_le (Fin.is_le p)
    set π₀ := (finCongr h.symm).permCongr (removeMaxAt σ)
    have hinv : shuffleSplitShuffle p.val (m - p.val) π₀⁻¹ *
        concatPerm (shuffleSplitLeft p.val (m - p.val) π₀⁻¹)⁻¹
          (shuffleSplitRight p.val (m - p.val) π₀⁻¹)⁻¹ = π₀ := by
      have h1 := congrArg Inv.inv (concatPerm_shuffleSplit_mul_inv p.val (m - p.val) π₀⁻¹)
      simp only [mul_inv_rev, concatPerm_inv, inv_inv] at h1
      exact h1
    rw [hinv]
    have hperm : (finCongr h).permCongr π₀ = removeMaxAt σ := by ext x; simp [π₀]
    rw [hperm, insertMaxAt_removeMaxAt]
  right_inv s := by
    rcases s with ⟨p, ρ, τ, ⟨w, hw⟩⟩
    dsimp only
    set σ := insertMaxAt p
      ((finCongr (Nat.add_sub_of_le (Fin.is_le p))).permCongr (w * concatPerm ρ τ))
    exact Sigma.ext (insertMaxAt_symm_last p _)
      (maxSplitAt_heq σ (insertMaxAt_symm_last p _) hw (removeMaxAt_insertMaxAt p _))

/-- The first component of `maxSplitEquiv m σ` is the preimage `σ⁻¹ (Fin.last m)`. -/
@[simp]
theorem maxSplitEquiv_fst {m : ℕ} (σ : Equiv.Perm (Fin (m + 1))) :
    (maxSplitEquiv m σ).1 = σ⁻¹ (Fin.last m) := by rfl

/-- Explicit inverse formula for `maxSplitEquiv`. -/
@[simp]
theorem maxSplitEquiv_symm_apply {m : ℕ}
    (s : Σ p : Fin (m + 1),
      Equiv.Perm (Fin p.val) × Equiv.Perm (Fin (m - p.val)) ×
        ↥(shufflesFinset p.val (m - p.val))) :
    (maxSplitEquiv m).symm s =
      insertMaxAt s.1
        ((finCongr (Nat.add_sub_of_le (Fin.is_le s.1))).permCongr
          (s.2.2.2.val * concatPerm s.2.1 s.2.2.1)) := by rfl

/-- The Loday--Ronco surjection from `Equiv.Perm (Fin n)` to planar binary trees
`BinaryTree Unit`, defined recursively by splitting at the maximum value `Fin.last m`. -/
noncomputable def permToTree : ∀ {n : ℕ}, Equiv.Perm (Fin n) → BinaryTree Unit
  | 0, _ => .nil
  | m + 1, σ =>
    let s := maxSplitEquiv m σ
    permToTree s.2.1 △ permToTree s.2.2.1
termination_by n _ => n
decreasing_by
  · exact Nat.lt_succ_of_le (Fin.is_le _)
  · have := Fin.is_le (maxSplitEquiv m σ).1; omega

/-- Every permutation on `Fin 0` maps to `.nil`. -/
@[simp, grind =]
theorem permToTree_zero (σ : Equiv.Perm (Fin 0)) : permToTree σ = .nil := by
  rw [permToTree]

/-- Recursive expansion of `permToTree` at positive degree `m + 1`. -/
theorem permToTree_succ {m : ℕ} (σ : Equiv.Perm (Fin (m + 1))) :
    permToTree σ =
      permToTree (maxSplitEquiv m σ).2.1 △ permToTree (maxSplitEquiv m σ).2.2.1 := by
  rw [permToTree]

/-- Transport along `finCongr` does not change `permToTree`. -/
@[simp]
theorem permToTree_permCongr_finCongr {m n : ℕ} (h : m = n) (σ : Equiv.Perm (Fin m)) :
    permToTree ((finCongr h).permCongr σ) = permToTree σ := by
  subst h; exact congrArg permToTree (by ext x; rfl)

/-- `permToTree` converts a maximum-split product into root grafting of subtrees. -/
@[grind =]
theorem permToTree_insertMaxAt {m : ℕ} (p : Fin (m + 1)) (ρ : Equiv.Perm (Fin p.val))
    (τ : Equiv.Perm (Fin (m - p.val))) {w : Equiv.Perm (Fin (p.val + (m - p.val)))}
    (hw : IsShufflePerm p.val (m - p.val) w) :
    permToTree (insertMaxAt p
      ((finCongr (Nat.add_sub_of_le (Fin.is_le p))).permCongr (w * concatPerm ρ τ))) =
      permToTree ρ △ permToTree τ := by
  rw [permToTree_succ]
  exact congrArg (fun s : Σ q : Fin (m + 1),
      Equiv.Perm (Fin q.val) × Equiv.Perm (Fin (m - q.val)) ×
        ↥(shufflesFinset q.val (m - q.val)) ↦
      permToTree s.2.1 △ permToTree s.2.2.1)
    ((maxSplitEquiv m).right_inv ⟨p, ρ, τ, ⟨w, mem_shufflesFinset.mpr hw⟩⟩)

private lemma permToTree_insertMaxAt_aux {m p q : ℕ} (p₀ : Fin (m + 1)) (hp : p = p₀.val)
    (hq : q = m - p₀.val) (hm : p + q = m) (ρ : Equiv.Perm (Fin p)) (τ : Equiv.Perm (Fin q))
    {w : Equiv.Perm (Fin (p + q))} (hw : IsShufflePerm p q w) :
    permToTree (insertMaxAt p₀ ((finCongr hm).permCongr (w * concatPerm ρ τ))) =
      permToTree ρ △ permToTree τ := by
  subst hp; subst hq
  exact permToTree_insertMaxAt p₀ ρ τ hw

/-- Additive-index form of `permToTree_insertMaxAt` on `Equiv.Perm (Fin (p + q + 1))`. -/
@[grind =]
theorem permToTree_insertMaxAt_add {p q : ℕ} (ρ : Equiv.Perm (Fin p))
    (τ : Equiv.Perm (Fin q)) {w : Equiv.Perm (Fin (p + q))} (hw : IsShufflePerm p q w) :
    permToTree (insertMaxAt ⟨p, Nat.lt_succ_of_le (Nat.le_add_right p q)⟩
      (w * concatPerm ρ τ)) = permToTree ρ △ permToTree τ := by
  let p₀ : Fin (p + q + 1) := ⟨p, Nat.lt_succ_of_le (Nat.le_add_right p q)⟩
  have h : insertMaxAt p₀ (w * concatPerm ρ τ) =
      insertMaxAt p₀ ((finCongr rfl).permCongr (w * concatPerm ρ τ)) := by congr 1
  rw [h]
  exact permToTree_insertMaxAt_aux p₀ rfl (Nat.add_sub_cancel_left p q).symm rfl ρ τ hw

/-- `permToTree σ` has exactly `n` internal vertices for `σ : Equiv.Perm (Fin n)`. -/
@[simp, grind =]
theorem numNodes_permToTree : ∀ {n : ℕ} (σ : Equiv.Perm (Fin n)), σ.permToTree.numNodes = n
  | 0, σ => by rw [permToTree_zero]; rfl
  | m + 1, σ => by
    rw [permToTree_succ, BinaryTree.numNodes,
      numNodes_permToTree (maxSplitEquiv m σ).2.1,
      numNodes_permToTree (maxSplitEquiv m σ).2.2.1]
    have := Fin.is_le (maxSplitEquiv m σ).1
    omega
termination_by n _ => n
decreasing_by
  · exact Nat.lt_succ_of_le (Fin.is_le _)
  · have := Fin.is_le (maxSplitEquiv m σ).1; omega

/-- Surjectivity of `Equiv.Perm.permToTree`: every planar binary tree `t` is the image of at
least one permutation on `Fin t.numNodes`. -/
theorem permToTree_surjective (t : BinaryTree Unit) :
    ∃ σ : Equiv.Perm (Fin t.numNodes), σ.permToTree = t := by
  induction t using BinaryTree.unitRecOn with
  | base => exact ⟨1, permToTree_zero 1⟩
  | ind l r ihl ihr =>
    obtain ⟨ρ, hρ⟩ := ihl
    obtain ⟨τ, hτ⟩ := ihr
    let p : Fin ((l.numNodes + r.numNodes) + 1) :=
      ⟨l.numNodes, Nat.lt_succ_of_le (Nat.le_add_right _ _)⟩
    have hsub : l.numNodes + r.numNodes - p.val = r.numNodes := Nat.add_sub_cancel_left _ _
    let τ' : Equiv.Perm (Fin (l.numNodes + r.numNodes - p.val)) :=
      (finCongr hsub.symm).permCongr τ
    let σ : Equiv.Perm (Fin (l △ r).numNodes) :=
      insertMaxAt p ((finCongr (Nat.add_sub_of_le (Fin.is_le p))).permCongr
        ((1 : Equiv.Perm (Fin (p.val + (l.numNodes + r.numNodes - p.val)))) * concatPerm ρ τ'))
    refine ⟨σ, ?_⟩
    rw [show σ.permToTree = ρ.permToTree △ τ'.permToTree from
      permToTree_insertMaxAt p ρ τ' (isShufflePerm_one _ _)]
    rw [hρ, show τ'.permToTree = τ.permToTree from permToTree_permCongr_finCongr hsub.symm τ, hτ]

/-! ### Explicit small-degree values of `permToTree` -/

/-- The unique permutation on `Fin 1` maps to `BinaryTree.corolla`. -/
@[simp, grind =]
theorem permToTree_one_fin1 : permToTree (1 : Equiv.Perm (Fin 1)) = BinaryTree.corolla := by
  have h : (1 : Equiv.Perm (Fin 1)) =
      insertMaxAt ⟨0, by decide⟩ ((1 : Equiv.Perm (Fin (0 + 0))) *
        concatPerm (1 : Equiv.Perm (Fin 0)) (1 : Equiv.Perm (Fin 0))) := by
    ext x; fin_cases x; simp
  rw [h, permToTree_insertMaxAt_add _ _ (isShufflePerm_one 0 0)]
  simp only [permToTree_zero, BinaryTree.corolla_def]

/-- The identity permutation on `Fin 2` maps to `BinaryTree.corolla △ .nil`. -/
@[simp]
theorem permToTree_one_fin2 :
    permToTree (1 : Equiv.Perm (Fin 2)) = BinaryTree.corolla △ .nil := by
  have h : (1 : Equiv.Perm (Fin 2)) =
      insertMaxAt ⟨1, by decide⟩ ((1 : Equiv.Perm (Fin (1 + 0))) *
        concatPerm (1 : Equiv.Perm (Fin 1)) (1 : Equiv.Perm (Fin 0))) := by
    ext x; fin_cases x
    · rw [insertMaxAt_apply_of_lt (hx := by decide)]; simp
    · rw [insertMaxAt_apply_self]; rfl
  rw [h, permToTree_insertMaxAt_add _ _ (isShufflePerm_one 1 0)]; simp

/-- The transposition on `Fin 2` maps to `.nil △ BinaryTree.corolla`. -/
@[simp]
theorem permToTree_swap_fin2 :
    permToTree (Equiv.swap (0 : Fin 2) 1) = .nil △ BinaryTree.corolla := by
  have h : Equiv.swap (0 : Fin 2) 1 =
      insertMaxAt ⟨0, by decide⟩ ((1 : Equiv.Perm (Fin (0 + 1))) *
        concatPerm (1 : Equiv.Perm (Fin 0)) (1 : Equiv.Perm (Fin 1))) := by
    ext x; fin_cases x
    · rw [insertMaxAt_apply_self]; rfl
    · rw [insertMaxAt_apply_of_gt (hx := by decide)]; simp
  rw [h, permToTree_insertMaxAt_add _ _ (isShufflePerm_one 0 1)]; simp

/-- The transposition with one-line notation `132` maps to `corolla △ corolla`. -/
theorem permToTree_swap_one_two :
    permToTree (Equiv.swap (1 : Fin 3) 2) = BinaryTree.corolla △ BinaryTree.corolla := by
  have h : Equiv.swap (1 : Fin 3) 2 =
      insertMaxAt ⟨1, by decide⟩ ((1 : Equiv.Perm (Fin (1 + 1))) *
        concatPerm (1 : Equiv.Perm (Fin 1)) (1 : Equiv.Perm (Fin 1))) := by
    ext x; fin_cases x
    · rw [insertMaxAt_apply_of_lt (hx := by decide)]; simp [Equiv.swap_apply_def]
    · rw [insertMaxAt_apply_self]; decide
    · rw [insertMaxAt_apply_of_gt (hx := by decide)]; simp
  rw [h, permToTree_insertMaxAt_add _ _ (isShufflePerm_one 1 1)]; simp

/-- The 3-cycle with one-line notation `231` also maps to `corolla △ corolla`, collapsing
`132` and `231`. -/
theorem permToTree_cycle231 :
    permToTree (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) =
      BinaryTree.corolla △ BinaryTree.corolla := by
  have hw : IsShufflePerm 1 1 (Equiv.swap (0 : Fin 2) 1) := by
    rw [isShufflePerm_iff]
    exact ⟨fun i j hij ↦ absurd hij (by omega), fun i j hij ↦ absurd hij (by omega)⟩
  have h : Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 =
      insertMaxAt ⟨1, by decide⟩ (Equiv.swap (0 : Fin 2) 1 *
        concatPerm (1 : Equiv.Perm (Fin 1)) (1 : Equiv.Perm (Fin 1))) := by
    ext x; fin_cases x
    · rw [insertMaxAt_apply_of_lt (hx := by decide)]; simp [Equiv.swap_apply_def]
    · rw [insertMaxAt_apply_self]; decide
    · rw [insertMaxAt_apply_of_gt (hx := by decide)]; simp
  rw [h, permToTree_insertMaxAt_add _ _ hw]; simp

/-- The identity permutation (one-line notation `123`) maps to `leftComb 3`. -/
theorem permToTree_one_fin3 :
    permToTree (1 : Equiv.Perm (Fin 3)) = BinaryTree.leftComb 3 := by
  have h : (1 : Equiv.Perm (Fin 3)) =
      insertMaxAt ⟨2, by decide⟩ ((1 : Equiv.Perm (Fin (2 + 0))) *
        concatPerm (1 : Equiv.Perm (Fin 2)) (1 : Equiv.Perm (Fin 0))) := by
    ext x; fin_cases x
    · rw [insertMaxAt_apply_of_lt (hx := by decide)]; simp
    · rw [insertMaxAt_apply_of_lt (hx := by decide)]; simp
    · rw [insertMaxAt_apply_self]; rfl
  rw [h, permToTree_insertMaxAt_add _ _ (isShufflePerm_one 2 0)]
  rw [permToTree_one_fin2, permToTree_zero, BinaryTree.leftComb_succ,
    BinaryTree.leftComb_succ, BinaryTree.leftComb_one]

/-- The order-reversing involution (one-line notation `321`) maps to `rightComb 3`. -/
theorem permToTree_swap_zero_two :
    permToTree (Equiv.swap (0 : Fin 3) 2) = BinaryTree.rightComb 3 := by
  have h : Equiv.swap (0 : Fin 3) 2 =
      insertMaxAt ⟨0, by decide⟩ ((1 : Equiv.Perm (Fin (0 + 2))) *
        concatPerm (1 : Equiv.Perm (Fin 0)) (Equiv.swap (0 : Fin 2) 1)) := by
    ext x; fin_cases x
    · rw [insertMaxAt_apply_self]; decide
    · rw [insertMaxAt_apply_of_gt (hx := by decide)]
      change (Equiv.swap (0 : Fin 3) 2 1).val =
        ((1 * concatPerm (1 : Equiv.Perm (Fin 0)) (Equiv.swap (0 : Fin 2) 1))
          (Fin.natAdd 0 0)).castSucc.val
      rw [one_mul, concatPerm_natAdd]; decide
    · rw [insertMaxAt_apply_of_gt (hx := by decide)]
      change (Equiv.swap (0 : Fin 3) 2 2).val =
        ((1 * concatPerm (1 : Equiv.Perm (Fin 0)) (Equiv.swap (0 : Fin 2) 1))
          (Fin.natAdd 0 1)).castSucc.val
      rw [one_mul, concatPerm_natAdd]; decide
  rw [h, permToTree_insertMaxAt_add _ _ (isShufflePerm_one 0 2)]
  rw [permToTree_zero, permToTree_swap_fin2, BinaryTree.rightComb_succ,
    BinaryTree.rightComb_succ, BinaryTree.rightComb_one]

/-- The 3-cycle with one-line notation `312` maps to `.nil △ (corolla △ .nil)`. -/
theorem permToTree_cycle312 :
    permToTree (Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1) =
      .nil △ (BinaryTree.corolla △ .nil) := by
  have h : Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1 =
      insertMaxAt ⟨0, by decide⟩ ((1 : Equiv.Perm (Fin (0 + 2))) *
        concatPerm (1 : Equiv.Perm (Fin 0)) (1 : Equiv.Perm (Fin 2))) := by
    ext x; fin_cases x
    · rw [insertMaxAt_apply_self]; decide
    · rw [insertMaxAt_apply_of_gt (hx := by decide)]; simp [Equiv.swap_apply_def]
    · rw [insertMaxAt_apply_of_gt (hx := by decide)]; simp [Equiv.swap_apply_def]
  rw [h, permToTree_insertMaxAt_add _ _ (isShufflePerm_one 0 2)]; simp

/-- The transposition with one-line notation `213` maps to `(.nil △ corolla) △ .nil`. -/
theorem permToTree_swap_zero_one :
    permToTree (Equiv.swap (0 : Fin 3) 1) = (.nil △ BinaryTree.corolla) △ .nil := by
  have h : Equiv.swap (0 : Fin 3) 1 =
      insertMaxAt ⟨2, by decide⟩ ((1 : Equiv.Perm (Fin (2 + 0))) *
        concatPerm (Equiv.swap (0 : Fin 2) 1) (1 : Equiv.Perm (Fin 0))) := by
    ext x; fin_cases x
    · rw [insertMaxAt_apply_of_lt (hx := by decide)]
      change (Equiv.swap (0 : Fin 3) 1 0).val =
        ((1 * concatPerm (Equiv.swap (0 : Fin 2) 1) (1 : Equiv.Perm (Fin 0)))
          (Fin.castAdd 0 0)).castSucc.val
      rw [one_mul, concatPerm_castAdd]; decide
    · rw [insertMaxAt_apply_of_lt (hx := by decide)]
      change (Equiv.swap (0 : Fin 3) 1 1).val =
        ((1 * concatPerm (Equiv.swap (0 : Fin 2) 1) (1 : Equiv.Perm (Fin 0)))
          (Fin.castAdd 0 1)).castSucc.val
      rw [one_mul, concatPerm_castAdd]; decide
    · rw [insertMaxAt_apply_self]; decide
  rw [h, permToTree_insertMaxAt_add _ _ (isShufflePerm_one 2 0)]; simp

end Equiv.Perm

/-! ### Permutation fibers of planar binary trees -/

namespace BinaryTree

open Equiv.Perm

/-- The finite fiber of all permutations on `Fin t.numNodes` mapping to `t` under
`Equiv.Perm.permToTree`. -/
noncomputable def treeFiber (t : BinaryTree Unit) : Finset (Equiv.Perm (Fin t.numNodes)) :=
  Finset.univ.filter fun σ ↦ σ.permToTree = t

/-- Definitional expansion of `BinaryTree.treeFiber`. -/
theorem treeFiber_def (t : BinaryTree Unit) :
    treeFiber t = Finset.univ.filter fun σ ↦ σ.permToTree = t := by rfl

/-- Characterization of membership in `BinaryTree.treeFiber t`. -/
@[simp, grind =]
theorem mem_treeFiber {t : BinaryTree Unit} {σ : Equiv.Perm (Fin t.numNodes)} :
    σ ∈ treeFiber t ↔ σ.permToTree = t := by
  rw [treeFiber_def, Finset.mem_filter, and_iff_right (Finset.mem_univ σ)]

/-- Every planar binary tree has a nonempty permutation fiber. -/
theorem treeFiber_nonempty (t : BinaryTree Unit) : (treeFiber t).Nonempty := by
  obtain ⟨σ, hσ⟩ := Equiv.Perm.permToTree_surjective t
  exact ⟨σ, mem_treeFiber.mpr hσ⟩

/-- The permutation fiber of the empty tree `.nil` is the singleton `{1}`. -/
@[simp, grind =]
theorem treeFiber_nil : treeFiber .nil = {1} := by
  ext σ; simp only [mem_treeFiber, Finset.mem_singleton]
  exact ⟨fun _ ↦ by ext i; exact Fin.elim0 i, fun h ↦ by subst h; exact permToTree_zero 1⟩

/-- The permutation fiber of the single-vertex corolla is the singleton `{1}`. -/
@[simp, grind =]
theorem treeFiber_corolla : treeFiber corolla = {1} := by
  ext σ; simp only [mem_treeFiber, Finset.mem_singleton]
  refine ⟨fun _ ↦ by change Equiv.Perm (Fin 1) at σ; exact Subsingleton.elim σ 1,
    fun h ↦ by subst h; exact permToTree_one_fin1⟩

/-- Fibers of distinct trees with the same number of internal vertices are disjoint after
transporting along `finCongr`. -/
theorem treeFiber_disjoint {t₁ t₂ : BinaryTree Unit} (h : t₁.numNodes = t₂.numNodes)
    (hne : t₁ ≠ t₂) :
    Disjoint (treeFiber t₁)
      ((treeFiber t₂).map (finCongr h.symm).permCongr.toEmbedding) := by
  refine Finset.disjoint_left.mpr fun σ h₁ h₂ ↦ ?_
  obtain ⟨σ₂, hσ₂, rfl⟩ := Finset.mem_map.mp h₂
  exact hne ((mem_treeFiber.mp h₁).symm.trans
    ((permToTree_permCongr_finCongr h.symm σ₂).trans (mem_treeFiber.mp hσ₂)))

private lemma isShufflePerm_permCongr {p₁ p₂ q₁ q₂ : ℕ} (hp : p₁ = p₂) (hq : q₁ = q₂)
    (hpq : p₁ + q₁ = p₂ + q₂) {w : Equiv.Perm (Fin (p₁ + q₁))}
    (hw : IsShufflePerm p₁ q₁ w) :
    IsShufflePerm p₂ q₂ ((finCongr hpq).permCongr w) := by
  subst hp; subst hq; simpa using hw

private lemma permCongr_concatPerm {p₁ p₂ q₁ q₂ : ℕ} (hp : p₁ = p₂) (hq : q₁ = q₂)
    (hpq : p₁ + q₁ = p₂ + q₂) (ρ : Equiv.Perm (Fin p₁)) (τ : Equiv.Perm (Fin q₁)) :
    (finCongr hpq).permCongr (concatPerm ρ τ) =
      concatPerm ((finCongr hp).permCongr ρ) ((finCongr hq).permCongr τ) := by
  subst hp; subst hq
  have h : ∀ {k : ℕ} (hk : k = k) (π : Equiv.Perm (Fin k)), (finCongr hk).permCongr π = π :=
    fun _ _ ↦ by ext x; rfl
  rw [h hpq, h rfl, h rfl]

private noncomputable def treeFiberJoinMap (l r : BinaryTree Unit)
    (ρ : Equiv.Perm (Fin l.numNodes)) (τ : Equiv.Perm (Fin r.numNodes))
    (w : Equiv.Perm (Fin (l.numNodes + r.numNodes))) : Equiv.Perm (Fin (l △ r).numNodes) :=
  insertMaxAt ⟨l.numNodes, Nat.lt_succ_of_le (Nat.le_add_right _ _)⟩ (w * concatPerm ρ τ)

private lemma permToTree_treeFiberJoinMap {l r : BinaryTree Unit}
    {ρ : Equiv.Perm (Fin l.numNodes)} {τ : Equiv.Perm (Fin r.numNodes)}
    {w : Equiv.Perm (Fin (l.numNodes + r.numNodes))}
    (hw : IsShufflePerm l.numNodes r.numNodes w) :
    (treeFiberJoinMap l r ρ τ w).permToTree = ρ.permToTree △ τ.permToTree :=
  permToTree_insertMaxAt_add ρ τ hw

private lemma treeFiberJoinMap_inj {l r : BinaryTree Unit}
    {ρ₁ ρ₂ : Equiv.Perm (Fin l.numNodes)} {τ₁ τ₂ : Equiv.Perm (Fin r.numNodes)}
    {w₁ w₂ : Equiv.Perm (Fin (l.numNodes + r.numNodes))}
    (hw₁ : w₁ ∈ shufflesFinset l.numNodes r.numNodes)
    (hw₂ : w₂ ∈ shufflesFinset l.numNodes r.numNodes)
    (h : treeFiberJoinMap l r ρ₁ τ₁ w₁ = treeFiberJoinMap l r ρ₂ τ₂ w₂) :
    ρ₁ = ρ₂ ∧ τ₁ = τ₂ ∧ w₁ = w₂ := by
  have hrem := congrArg removeMaxAt h
  dsimp only [treeFiberJoinMap] at hrem
  rw [removeMaxAt_insertMaxAt, removeMaxAt_insertMaxAt] at hrem
  have hinv := congrArg Inv.inv hrem
  simp only [mul_inv_rev, concatPerm_inv] at hinv
  have h1 := eq_shuffleSplit_of_mul_inv hw₁ (rfl : concatPerm ρ₁⁻¹ τ₁⁻¹ * w₁⁻¹ = _)
  have h2 := eq_shuffleSplit_of_mul_inv hw₂ hinv.symm
  exact ⟨inv_injective (h1.1.trans h2.1.symm), inv_injective (h1.2.1.trans h2.2.1.symm),
    h1.2.2.trans h2.2.2.symm⟩

private noncomputable def treeFiberNodeToFun (l r : BinaryTree Unit)
    (σ : ↥(treeFiber (l △ r))) :
    ↥(treeFiber l) × ↥(treeFiber r) × ↥(shufflesFinset l.numNodes r.numNodes) :=
  let m := l.numNodes + r.numNodes
  let s := maxSplitEquiv m σ.val
  have ht : s.2.1.permToTree △ s.2.2.1.permToTree = l △ r :=
    (permToTree_succ (m := m) σ.val).symm.trans (mem_treeFiber.mp σ.property)
  have hl : s.2.1.permToTree = l := (BinaryTree.node.injEq _ _ _ _ _ _).mp ht |>.2.1
  have hr : s.2.2.1.permToTree = r := (BinaryTree.node.injEq _ _ _ _ _ _).mp ht |>.2.2
  have hp : s.1.val = l.numNodes := (numNodes_permToTree s.2.1).symm.trans (congrArg numNodes hl)
  have hq : m - s.1.val = r.numNodes := by omega
  (⟨(finCongr hp).permCongr s.2.1, mem_treeFiber.mpr (by simpa using hl)⟩,
   ⟨(finCongr hq).permCongr s.2.2.1, mem_treeFiber.mpr (by simpa using hr)⟩,
   ⟨(finCongr (by omega : s.1.val + (m - s.1.val) = m)).permCongr s.2.2.2.val,
    mem_shufflesFinset.mpr
      (isShufflePerm_permCongr hp hq _ (mem_shufflesFinset.mp s.2.2.2.property))⟩)

private lemma treeFiberJoinMap_of_maxSplit {l r : BinaryTree Unit}
    (σ : Equiv.Perm (Fin (l.numNodes + r.numNodes + 1))) (hσ : σ.permToTree = l △ r) :
    let m := l.numNodes + r.numNodes
    let s := maxSplitEquiv m σ
    have ht : s.2.1.permToTree △ s.2.2.1.permToTree = l △ r := by
      rw [← permToTree_succ]; exact hσ
    have hl : s.2.1.permToTree = l := (BinaryTree.node.injEq _ _ _ _ _ _).mp ht |>.2.1
    have hp : s.1.val = l.numNodes :=
      (numNodes_permToTree s.2.1).symm.trans (congrArg numNodes hl)
    have hq : m - s.1.val = r.numNodes := by omega
    treeFiberJoinMap l r ((finCongr hp).permCongr s.2.1) ((finCongr hq).permCongr s.2.2.1)
      ((finCongr (by omega : s.1.val + (m - s.1.val) = m)).permCongr s.2.2.2.val) = σ := by
  intro m s ht hl hp hq
  have hp0 : s.1 = ⟨l.numNodes, Nat.lt_succ_of_le (Nat.le_add_right _ _)⟩ := Fin.ext hp
  have hs_eq : insertMaxAt s.1
      ((finCongr (Nat.add_sub_of_le (Fin.is_le s.1))).permCongr
        (s.2.2.2.val * concatPerm s.2.1 s.2.2.1)) = σ := (maxSplitEquiv m).left_inv σ
  have haux : ∀ (q : Fin (m + 1))
      (hq0 : q = ⟨l.numNodes, Nat.lt_succ_of_le (Nat.le_add_right _ _)⟩)
      (a : Equiv.Perm (Fin q.val)) (b : Equiv.Perm (Fin (m - q.val)))
      (c : Equiv.Perm (Fin (q.val + (m - q.val))))
      (ha : q.val = l.numNodes) (hb : m - q.val = r.numNodes)
      (hc : q.val + (m - q.val) = m),
      treeFiberJoinMap l r ((finCongr ha).permCongr a) ((finCongr hb).permCongr b)
        ((finCongr hc).permCongr c) =
        insertMaxAt q ((finCongr (Nat.add_sub_of_le (Fin.is_le q))).permCongr
          (c * concatPerm a b)) := by
    rintro q rfl a b c ha hb hc
    dsimp only [treeFiberJoinMap]; congr 1
    rw [← permCongr_concatPerm ha hb hc, ← Equiv.permCongr_mul]
  exact (haux s.1 hp0 s.2.1 s.2.2.1 s.2.2.2.val hp hq _).trans hs_eq

/-- Canonical bijection between `treeFiber (l △ r)` and
`treeFiber l × treeFiber r × shufflesFinset l.numNodes r.numNodes`. -/
noncomputable def treeFiberNodeEquiv (l r : BinaryTree Unit) :
    ↥(treeFiber (l △ r)) ≃
      ↥(treeFiber l) × ↥(treeFiber r) × ↥(shufflesFinset l.numNodes r.numNodes) where
  toFun := treeFiberNodeToFun l r
  invFun z :=
    ⟨treeFiberJoinMap l r z.1.val z.2.1.val z.2.2.val, mem_treeFiber.mpr <| by
      rw [permToTree_treeFiberJoinMap (mem_shufflesFinset.mp z.2.2.property),
        mem_treeFiber.mp z.1.property, mem_treeFiber.mp z.2.1.property]⟩
  left_inv σ := Subtype.ext <| by
    dsimp only [treeFiberNodeToFun]
    exact treeFiberJoinMap_of_maxSplit σ.val (mem_treeFiber.mp σ.property)
  right_inv z := by
    rcases z with ⟨⟨ρ, hρ⟩, ⟨τ, hτ⟩, ⟨w, hw⟩⟩
    let σ' : ↥(treeFiber (l △ r)) :=
      ⟨treeFiberJoinMap l r ρ τ w, mem_treeFiber.mpr <| by
        rw [permToTree_treeFiberJoinMap (mem_shufflesFinset.mp hw),
          mem_treeFiber.mp hρ, mem_treeFiber.mp hτ]⟩
    have hleft : treeFiberJoinMap l r (treeFiberNodeToFun l r σ').1.val
        (treeFiberNodeToFun l r σ').2.1.val (treeFiberNodeToFun l r σ').2.2.val =
        treeFiberJoinMap l r ρ τ w := by
      dsimp only [treeFiberNodeToFun]
      exact treeFiberJoinMap_of_maxSplit σ'.val (mem_treeFiber.mp σ'.property)
    obtain ⟨h1, h2, h3⟩ := treeFiberJoinMap_inj (treeFiberNodeToFun l r σ').2.2.property hw hleft
    exact Prod.ext (Subtype.ext h1) (Prod.ext (Subtype.ext h2) (Subtype.ext h3))

/-- Explicit inverse formula for `BinaryTree.treeFiberNodeEquiv`. -/
theorem treeFiberNodeEquiv_symm_apply (l r : BinaryTree Unit)
    (z : ↥(treeFiber l) × ↥(treeFiber r) × ↥(shufflesFinset l.numNodes r.numNodes)) :
    ((treeFiberNodeEquiv l r).symm z : Equiv.Perm (Fin (l △ r).numNodes)) =
      insertMaxAt ⟨l.numNodes, Nat.lt_succ_of_le (Nat.le_add_right _ _)⟩
        (z.2.2.val * concatPerm z.1.val z.2.1.val) := by rfl

/-- Characterization of membership in `treeFiber (l △ r)` via `treeFiber l`, `treeFiber r`, and
`(l.numNodes, r.numNodes)`-shuffles. -/
theorem mem_treeFiber_node_iff {l r : BinaryTree Unit}
    {σ : Equiv.Perm (Fin (l △ r).numNodes)} :
    σ ∈ treeFiber (l △ r) ↔
      ∃ ρ ∈ treeFiber l, ∃ τ ∈ treeFiber r, ∃ w ∈ shufflesFinset l.numNodes r.numNodes,
        σ = insertMaxAt ⟨l.numNodes, Nat.lt_succ_of_le (Nat.le_add_right _ _)⟩
          (w * concatPerm ρ τ) := by
  constructor
  · intro hσ
    let z := treeFiberNodeEquiv l r ⟨σ, hσ⟩
    refine ⟨z.1.val, z.1.property, z.2.1.val, z.2.1.property, z.2.2.val, z.2.2.property, ?_⟩
    have hinv := congrArg Subtype.val ((treeFiberNodeEquiv l r).symm_apply_apply ⟨σ, hσ⟩)
    rw [treeFiberNodeEquiv_symm_apply] at hinv
    exact hinv.symm
  · rintro ⟨ρ, hρ, τ, hτ, w, hw, rfl⟩
    exact mem_treeFiber.mpr <|
      (permToTree_insertMaxAt_add ρ τ (mem_shufflesFinset.mp hw)).trans
        (by rw [mem_treeFiber.mp hρ, mem_treeFiber.mp hτ])

/-- Binomial recursion for the cardinality of permutation fibers:
`#(treeFiber (l △ r)) =
  (l.numNodes + r.numNodes).choose l.numNodes * #(treeFiber l) * #(treeFiber r)`. -/
theorem card_treeFiber_node (l r : BinaryTree Unit) :
    (treeFiber (l △ r)).card =
      (l.numNodes + r.numNodes).choose l.numNodes * (treeFiber l).card * (treeFiber r).card := by
  have h := Fintype.card_congr (treeFiberNodeEquiv l r)
  simp only [Fintype.card_coe, Fintype.card_prod, card_shufflesFinset] at h
  rw [h]; ac_rfl

/-- Reindexing a sum over `treeFiber (l △ r)` to a triple sum over `treeFiber l`, `treeFiber r`,
and `shufflesFinset l.numNodes r.numNodes`. -/
theorem sum_treeFiber_node {M : Type*} [AddCommMonoid M] (l r : BinaryTree Unit)
    (f : Equiv.Perm (Fin (l △ r).numNodes) → M) :
    ∑ σ ∈ treeFiber (l △ r), f σ =
      ∑ ρ ∈ treeFiber l, ∑ τ ∈ treeFiber r, ∑ w ∈ shufflesFinset l.numNodes r.numNodes,
        f (insertMaxAt ⟨l.numNodes, Nat.lt_succ_of_le (Nat.le_add_right _ _)⟩
          (w * concatPerm ρ τ)) := by
  change ∑ σ ∈ treeFiber (l △ r), f σ =
    ∑ ρ ∈ treeFiber l, ∑ τ ∈ treeFiber r, ∑ w ∈ shufflesFinset l.numNodes r.numNodes,
      f (treeFiberJoinMap l r ρ τ w)
  rw [← (treeFiber (l △ r)).sum_attach f, ← Finset.univ_eq_attach]
  rw [Fintype.sum_equiv (treeFiberNodeEquiv l r) _
    (fun z ↦ f (treeFiberJoinMap l r z.1.val z.2.1.val z.2.2.val)) (fun σ ↦ by
      have h := (treeFiberNodeEquiv l r).left_inv σ
      exact congrArg (fun x : ↥(treeFiber (l △ r)) ↦ f x.val) h.symm)]
  simp only [Fintype.sum_prod_type, Finset.univ_eq_attach]
  rw [Finset.sum_attach (treeFiber l) fun ρ ↦
    ∑ τ ∈ (treeFiber r).attach, ∑ w ∈ (shufflesFinset l.numNodes r.numNodes).attach,
      f (treeFiberJoinMap l r ρ τ.val w.val)]
  refine Finset.sum_congr rfl fun ρ _ ↦ ?_
  rw [Finset.sum_attach (treeFiber r) fun τ ↦
    ∑ w ∈ (shufflesFinset l.numNodes r.numNodes).attach,
      f (treeFiberJoinMap l r ρ τ w.val)]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  exact Finset.sum_attach (shufflesFinset l.numNodes r.numNodes) fun w ↦
    f (treeFiberJoinMap l r ρ τ w)

/-- The permutation fibers of trees of size `n` partition `Equiv.Perm (Fin n)`. -/
theorem treesOfNumNodesEq_biUnion_treeFiber (n : ℕ) :
    (Finset.univ : Finset (Equiv.Perm (Fin n))) =
      (treesOfNumNodesEq n).attach.biUnion fun t ↦
        (treeFiber t.val).map (finCongr
          (mem_treesOfNumNodesEq.mp t.property)).permCongr.toEmbedding := by
  ext σ
  simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_attach, true_and, Finset.mem_map,
    mem_treeFiber, true_iff]
  have hn : σ.permToTree ∈ treesOfNumNodesEq n :=
    mem_treesOfNumNodesEq.mpr (numNodes_permToTree σ)
  refine ⟨⟨σ.permToTree, hn⟩, (finCongr (numNodes_permToTree σ).symm).permCongr σ, ?_, ?_⟩
  · rw [permToTree_permCongr_finCongr]
  · ext x; simp

/-- Summing over all `σ : Equiv.Perm (Fin n)` splits by tree fibers over `treesOfNumNodesEq n`. -/
theorem sum_treesOfNumNodesEq_treeFiber {M : Type*} [AddCommMonoid M] (n : ℕ)
    (f : Equiv.Perm (Fin n) → M) :
    ∑ σ : Equiv.Perm (Fin n), f σ =
      ∑ t ∈ (treesOfNumNodesEq n).attach, ∑ σ ∈ treeFiber t.val,
        f ((finCongr (mem_treesOfNumNodesEq.mp t.property)).permCongr σ) := by
  conv_lhs => rw [treesOfNumNodesEq_biUnion_treeFiber n]
  rw [Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_map _ _ _
  · intro t₁ _ t₂ _ hne
    refine Finset.disjoint_left.mpr fun σ h₁ h₂ ↦ ?_
    obtain ⟨σ₁, hσ₁, rfl⟩ := Finset.mem_map.mp h₁
    obtain ⟨σ₂, hσ₂, heq⟩ := Finset.mem_map.mp h₂
    have ht1 : σ₁.permToTree = t₁.val := mem_treeFiber.mp hσ₁
    have ht2 : σ₂.permToTree = t₂.val := mem_treeFiber.mp hσ₂
    have heq' := congrArg permToTree heq
    simp only [Equiv.coe_toEmbedding] at heq'
    rw [permToTree_permCongr_finCongr, permToTree_permCongr_finCongr, ht1, ht2] at heq'
    exact hne (Subtype.ext heq'.symm)

end BinaryTree
