module

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Data.Fintype.Fin

import Mathlib.GroupTheory.Perm.Fin

/-!
# Cyclic Index Shifts, Maximal Consecutive Blocks, and Type-`C` Signed Permutations

Cyclic shift permutations on `Fin (n + 1)`, maximal consecutive and wrap-around index-block
decompositions on `Fin (n + 1)`, adjacent-transposition induction on `Equiv.Perm (Fin (m + 1))`,
and generation of the centrosymmetric signed permutation subgroup
`AffineWeyl.signedPermC l ≤ Equiv.Perm (Fin (2 * l + 2))` by `AffineWeyl.simpleSignedPermC l`.

## Main declarations

- `AffineWeyl.cyclicShiftPerm`: cyclic shift `i ↦ (i + r) mod (n + 1)` on `Fin (n + 1)`.
- `AffineWeyl.consecutiveFinset`, `AffineWeyl.IsConsecutiveBlock`, `AffineWeyl.IsWrapAroundBlock`,
  `AffineWeyl.AreSeparatedBlocks`, `AffineWeyl.AreLinearlySeparatedBlocks`: consecutive and
  wrap-around index blocks and their linear and cyclic separation relations.
- `AffineWeyl.exists_linear_block_decomp`, `AffineWeyl.exists_cyclic_block_decomp`,
  `AffineWeyl.exists_ct_block_decomp`: maximal block decomposition theorems.
- `AffineWeyl.adjSwap`, `AffineWeyl.perm_induction_adjSwap`: adjacent transpositions and induction
  on `Equiv.Perm (Fin (m + 1))`.
- `AffineWeyl.signedPermC`, `AffineWeyl.simpleSignedPermC`,
  `AffineWeyl.signedPermC_eq_closure_simple`, `AffineWeyl.signedPermC_induction`: the type-`C`
  signed permutation subgroup of `Equiv.Perm (Fin (2 * l + 2))` and its simple generation.

## References

* Leilei Cui, Zhaohu Nie, Wen Yang, *Affine Toda system of $\mathbf{A}$ and $\mathbf{C}^t$ type:
  compactness and affine Weyl group*, arXiv:2305.01221 (2023) (source licensed under CC0 1.0).
-/

@[expose] public section

namespace AffineWeyl

/-! ### Section 1: Cyclic Shift Permutations -/

/-- Cyclic shift permutation `i ↦ (i + r) mod (n + 1)` on `Fin (n + 1)`. -/
def cyclicShiftPerm (n : ℕ) (r : Fin (n + 1)) : Equiv.Perm (Fin (n + 1)) where
  toFun i := ⟨(i.val + r.val) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩
  invFun i := ⟨(i.val + (n + 1 - r.val)) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩
  left_inv i := by
    ext; simp only [Nat.mod_add_mod]
    rw [show i.val + r.val + (n + 1 - r.val) = i.val + (n + 1) by have := r.isLt; omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  right_inv i := by
    ext; simp only [Nat.mod_add_mod]
    rw [show i.val + (n + 1 - r.val) + r.val = i.val + (n + 1) by have := r.isLt; omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]

/-- Unfolding identity for `cyclicShiftPerm`. -/
theorem cyclicShiftPerm_def (n : ℕ) (r : Fin (n + 1)) : cyclicShiftPerm n r =
    { toFun := fun i ↦ ⟨(i.val + r.val) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩
      invFun := fun i ↦ ⟨(i.val + (n + 1 - r.val)) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩
      left_inv := (cyclicShiftPerm n r).left_inv
      right_inv := (cyclicShiftPerm n r).right_inv } := rfl

@[simp, grind =] theorem cyclicShiftPerm_apply (n : ℕ) (r i : Fin (n + 1)) :
    cyclicShiftPerm n r i = ⟨(i.val + r.val) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ := rfl

@[simp, grind =] theorem val_cyclicShiftPerm_apply (n : ℕ) (r i : Fin (n + 1)) :
    (cyclicShiftPerm n r i).val = (i.val + r.val) % (n + 1) := rfl

@[simp, grind =] theorem cyclicShiftPerm_symm_apply (n : ℕ) (r i : Fin (n + 1)) :
    (cyclicShiftPerm n r).symm i =
      ⟨(i.val + (n + 1 - r.val)) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ := rfl

@[simp, grind =] theorem val_cyclicShiftPerm_symm_apply (n : ℕ) (r i : Fin (n + 1)) :
    ((cyclicShiftPerm n r).symm i).val = (i.val + (n + 1 - r.val)) % (n + 1) := rfl

@[simp, grind =] theorem cyclicShiftPerm_zero (n : ℕ) : cyclicShiftPerm n 0 = 1 := by
  ext i; simp [Nat.mod_eq_of_lt i.isLt]

@[simp, grind =] theorem cyclicShiftPerm_symm (n : ℕ) (r : Fin (n + 1)) :
    (cyclicShiftPerm n r).symm =
      cyclicShiftPerm n ⟨(n + 1 - r.val) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ := by
  ext i; simp [Nat.add_mod]

@[simp, grind =] theorem cyclicShiftPerm_trans (n : ℕ) (r s : Fin (n + 1)) :
    (cyclicShiftPerm n r).trans (cyclicShiftPerm n s) =
      cyclicShiftPerm n ⟨(r.val + s.val) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ := by
  ext i; simp [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]

@[simp, grind =] theorem cyclicShiftPerm_mul (n : ℕ) (r s : Fin (n + 1)) :
    cyclicShiftPerm n r * cyclicShiftPerm n s =
      cyclicShiftPerm n ⟨(r.val + s.val) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ := by
  rw [Equiv.Perm.mul_def, cyclicShiftPerm_trans]; congr 1; ext; simp [Nat.add_comm]

/-- Cyclic shift permutations commute with the cyclic successor `i ↦ (i + 1) mod (n + 1)`. -/
theorem cyclicShiftPerm_next (n : ℕ) (r i : Fin (n + 1)) :
    cyclicShiftPerm n r ⟨(i.val + 1) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ =
      ⟨((cyclicShiftPerm n r i).val + 1) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ := by
  ext; simp only [val_cyclicShiftPerm_apply, Nat.mod_add_mod]; congr 1; omega

/-! ### Section 2: Consecutive Index Blocks and Maximal Block Decompositions -/

/-- The finite set of indices `{j, j + 1, …, j + l} ∩ {0, …, n}` in `Fin (n + 1)`. -/
def consecutiveFinset (n j l : ℕ) : Finset (Fin (n + 1)) :=
  Finset.univ.filter fun i ↦ j ≤ i.val ∧ i.val ≤ j + l

/-- Unfolding identity for `consecutiveFinset`. -/
theorem consecutiveFinset_def (n j l : ℕ) :
    consecutiveFinset n j l = Finset.univ.filter fun i ↦ j ≤ i.val ∧ i.val ≤ j + l := rfl

@[simp, grind =] theorem mem_consecutiveFinset {n j l : ℕ} {i : Fin (n + 1)} :
    i ∈ consecutiveFinset n j l ↔ j ≤ i.val ∧ i.val ≤ j + l := by simp [consecutiveFinset]

/-- A consecutive index set `consecutiveFinset n j l` is nonempty whenever `j + l < n + 1`. -/
theorem consecutiveFinset_nonempty {n j l : ℕ} (h : j + l < n + 1) :
    (consecutiveFinset n j l).Nonempty :=
  ⟨⟨j, by omega⟩, mem_consecutiveFinset.mpr ⟨le_rfl, Nat.le_add_right j l⟩⟩

/-- A consecutive index set of length parameter `0` at `j < n + 1` is the singleton `{j}`. -/
@[simp, grind =] theorem consecutiveFinset_zero (n j : ℕ) (hj : j < n + 1) :
    consecutiveFinset n j 0 = {⟨j, hj⟩} := by
  ext i; simp only [mem_consecutiveFinset, add_zero, Finset.mem_singleton, Fin.ext_iff]; omega

/-- A subset `J ⊆ Fin (n + 1)` is a consecutive index block if `J = {j, j + 1, …, j + l}` with
`j + l < n + 1`. -/
def IsConsecutiveBlock {n : ℕ} (J : Finset (Fin (n + 1))) : Prop :=
  ∃ j l : ℕ, j + l < n + 1 ∧ J = consecutiveFinset n j l

/-- Unfolding identity for `IsConsecutiveBlock`. -/
theorem isConsecutiveBlock_def {n : ℕ} (J : Finset (Fin (n + 1))) :
    IsConsecutiveBlock J = (∃ j l : ℕ, j + l < n + 1 ∧ J = consecutiveFinset n j l) := rfl

@[simp, grind =] theorem isConsecutiveBlock_iff {n : ℕ} {J : Finset (Fin (n + 1))} :
    IsConsecutiveBlock J ↔ ∃ j l : ℕ, j + l < n + 1 ∧ J = consecutiveFinset n j l := Iff.rfl

/-- Every consecutive index block is nonempty. -/
theorem IsConsecutiveBlock.nonempty {n : ℕ} {J : Finset (Fin (n + 1))}
    (hJ : IsConsecutiveBlock J) : J.Nonempty := by
  rcases hJ with ⟨j, l, hlt, rfl⟩; exact consecutiveFinset_nonempty hlt

/-- Every singleton `{i}` in `Fin (n + 1)` is a consecutive index block. -/
theorem isConsecutiveBlock_singleton {n : ℕ} (i : Fin (n + 1)) :
    IsConsecutiveBlock ({i} : Finset (Fin (n + 1))) :=
  ⟨i.val, 0, by simpa using i.isLt, (consecutiveFinset_zero n i.val i.isLt).symm⟩

/-- A subset `J₀ ⊆ Fin (n + 1)` is a wrap-around index block if
`J₀ = {0, …, r₁} ∪ {r₂, …, n}` with `r₁ + 1 < r₂ ≤ n`. -/
def IsWrapAroundBlock {n : ℕ} (J₀ : Finset (Fin (n + 1))) : Prop :=
  ∃ r₁ r₂ : ℕ, r₁ + 1 < r₂ ∧ r₂ ≤ n ∧
    J₀ = Finset.univ.filter (fun i : Fin (n + 1) ↦ i.val ≤ r₁ ∨ r₂ ≤ i.val)

/-- Unfolding identity for `IsWrapAroundBlock`. -/
theorem isWrapAroundBlock_def {n : ℕ} (J₀ : Finset (Fin (n + 1))) :
    IsWrapAroundBlock J₀ = (∃ r₁ r₂ : ℕ, r₁ + 1 < r₂ ∧ r₂ ≤ n ∧
      J₀ = Finset.univ.filter (fun i : Fin (n + 1) ↦ i.val ≤ r₁ ∨ r₂ ≤ i.val)) := rfl

@[simp, grind =] theorem isWrapAroundBlock_iff {n : ℕ} {J₀ : Finset (Fin (n + 1))} :
    IsWrapAroundBlock J₀ ↔ ∃ r₁ r₂ : ℕ, r₁ + 1 < r₂ ∧ r₂ ≤ n ∧
      J₀ = Finset.univ.filter (fun i : Fin (n + 1) ↦ i.val ≤ r₁ ∨ r₂ ≤ i.val) := Iff.rfl

/-- Every wrap-around block contains the lower boundary index `0`. -/
theorem IsWrapAroundBlock.zero_mem {n : ℕ} {J₀ : Finset (Fin (n + 1))}
    (hJ : IsWrapAroundBlock J₀) : ⟨0, Nat.succ_pos n⟩ ∈ J₀ := by
  rcases hJ with ⟨_, _, _, _, rfl⟩; simp

/-- Every wrap-around block contains the upper boundary index `Fin.last n`. -/
theorem IsWrapAroundBlock.last_mem {n : ℕ} {J₀ : Finset (Fin (n + 1))}
    (hJ : IsWrapAroundBlock J₀) : Fin.last n ∈ J₀ := by
  rcases hJ with ⟨_, _, _, hr₂, rfl⟩; simp [hr₂]

/-- Every wrap-around block is nonempty. -/
theorem IsWrapAroundBlock.nonempty {n : ℕ} {J₀ : Finset (Fin (n + 1))}
    (hJ : IsWrapAroundBlock J₀) : J₀.Nonempty := ⟨⟨0, Nat.succ_pos n⟩, hJ.zero_mem⟩

/-- Two subsets `A, B ⊆ Fin (n + 1)` are cyclically separated if they are disjoint and share no
cyclically adjacent pair modulo `n + 1`. -/
def AreSeparatedBlocks {n : ℕ} (A B : Finset (Fin (n + 1))) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, a ≠ b ∧ (a.val + 1) % (n + 1) ≠ b.val ∧ (b.val + 1) % (n + 1) ≠ a.val

/-- Unfolding identity for `AreSeparatedBlocks`. -/
theorem areSeparatedBlocks_def {n : ℕ} (A B : Finset (Fin (n + 1))) :
    AreSeparatedBlocks A B = (∀ a ∈ A, ∀ b ∈ B,
      a ≠ b ∧ (a.val + 1) % (n + 1) ≠ b.val ∧ (b.val + 1) % (n + 1) ≠ a.val) := rfl

@[simp, grind =] theorem areSeparatedBlocks_iff {n : ℕ} {A B : Finset (Fin (n + 1))} :
    AreSeparatedBlocks A B ↔ ∀ a ∈ A, ∀ b ∈ B,
      a ≠ b ∧ (a.val + 1) % (n + 1) ≠ b.val ∧ (b.val + 1) % (n + 1) ≠ a.val := Iff.rfl

/-- Cyclic separation of index blocks is symmetric. -/
theorem AreSeparatedBlocks.symm {n : ℕ} {A B : Finset (Fin (n + 1))}
    (h : AreSeparatedBlocks A B) : AreSeparatedBlocks B A :=
  fun b hb a ha ↦ ⟨(h a ha b hb).1.symm, (h a ha b hb).2.2, (h a ha b hb).2.1⟩

/-- Cyclically separated index blocks are disjoint. -/
theorem AreSeparatedBlocks.disjoint {n : ℕ} {A B : Finset (Fin (n + 1))}
    (h : AreSeparatedBlocks A B) : Disjoint A B :=
  Finset.disjoint_left.mpr fun a ha hb ↦ (h a ha a hb).1 rfl

/-- Two subsets `A, B ⊆ Fin (n + 1)` are linearly separated if they are disjoint and share no
linearly adjacent pair `a.val + 1 = b.val` or `b.val + 1 = a.val`. -/
def AreLinearlySeparatedBlocks {n : ℕ} (A B : Finset (Fin (n + 1))) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, a ≠ b ∧ a.val + 1 ≠ b.val ∧ b.val + 1 ≠ a.val

/-- Unfolding identity for `AreLinearlySeparatedBlocks`. -/
theorem areLinearlySeparatedBlocks_def {n : ℕ} (A B : Finset (Fin (n + 1))) :
    AreLinearlySeparatedBlocks A B =
      (∀ a ∈ A, ∀ b ∈ B, a ≠ b ∧ a.val + 1 ≠ b.val ∧ b.val + 1 ≠ a.val) := rfl

@[simp, grind =] theorem areLinearlySeparatedBlocks_iff {n : ℕ} {A B : Finset (Fin (n + 1))} :
    AreLinearlySeparatedBlocks A B ↔
      ∀ a ∈ A, ∀ b ∈ B, a ≠ b ∧ a.val + 1 ≠ b.val ∧ b.val + 1 ≠ a.val := Iff.rfl

/-- Linear separation of index blocks is symmetric. -/
theorem AreLinearlySeparatedBlocks.symm {n : ℕ} {A B : Finset (Fin (n + 1))}
    (h : AreLinearlySeparatedBlocks A B) : AreLinearlySeparatedBlocks B A :=
  fun b hb a ha ↦ ⟨(h a ha b hb).1.symm, (h a ha b hb).2.2, (h a ha b hb).2.1⟩

/-- Linearly separated index blocks are disjoint. -/
theorem AreLinearlySeparatedBlocks.disjoint {n : ℕ} {A B : Finset (Fin (n + 1))}
    (h : AreLinearlySeparatedBlocks A B) : Disjoint A B :=
  Finset.disjoint_left.mpr fun a ha hb ↦ (h a ha a hb).1 rfl

/-- Cyclically separated index blocks are linearly separated. -/
theorem AreSeparatedBlocks.areLinearlySeparatedBlocks {n : ℕ} {A B : Finset (Fin (n + 1))}
    (h : AreSeparatedBlocks A B) : AreLinearlySeparatedBlocks A B := fun a ha b hb ↦
  ⟨(h a ha b hb).1, fun hab ↦ (h a ha b hb).2.1 (by rw [hab, Nat.mod_eq_of_lt b.isLt]),
    fun hba ↦ (h a ha b hb).2.2 (by rw [hba, Nat.mod_eq_of_lt a.isLt])⟩

/-- Linearly separated blocks with no wrap-around boundary pair `(0, n)` or `(n, 0)` are
cyclically separated. -/
theorem areSeparatedBlocks_of_areLinearlySeparatedBlocks {n : ℕ} {A B : Finset (Fin (n + 1))}
    (h : AreLinearlySeparatedBlocks A B)
    (h0last : ¬ (⟨0, Nat.succ_pos n⟩ ∈ A ∧ Fin.last n ∈ B))
    (hlast0 : ¬ (Fin.last n ∈ A ∧ ⟨0, Nat.succ_pos n⟩ ∈ B)) :
    AreSeparatedBlocks A B := fun a ha b hb ↦ by
  obtain ⟨hne, h1, h2⟩ := h a ha b hb
  refine ⟨hne, fun hab ↦ ?_, fun hba ↦ ?_⟩
  · rcases lt_or_eq_of_le (Nat.le_of_lt_succ a.isLt) with ha_lt | ha_eq
    · rw [Nat.mod_eq_of_lt (by omega)] at hab; exact h1 hab
    · rw [ha_eq, Nat.mod_self] at hab
      exact hlast0 ⟨(Fin.ext ha_eq : a = Fin.last n) ▸ ha,
        (Fin.ext hab.symm : b = ⟨0, Nat.succ_pos n⟩) ▸ hb⟩
  · rcases lt_or_eq_of_le (Nat.le_of_lt_succ b.isLt) with hb_lt | hb_eq
    · rw [Nat.mod_eq_of_lt (by omega)] at hba; exact h2 hba
    · rw [hb_eq, Nat.mod_self] at hba
      exact h0last ⟨(Fin.ext hba.symm : a = ⟨0, Nat.succ_pos n⟩) ▸ ha,
        (Fin.ext hb_eq : b = Fin.last n) ▸ hb⟩

/-! #### Block Decomposition Proofs -/

private theorem mem_foldr_union {α : Type*} [DecidableEq α] {x : α} {L : List (Finset α)} :
    x ∈ L.foldr (· ∪ ·) ∅ ↔ ∃ B ∈ L, x ∈ B := by
  induction L with
  | nil => simp
  | cons B L ih =>
    simp only [List.foldr_cons, Finset.mem_union, List.mem_cons, exists_eq_or_imp, ih]

private theorem extract_block_of_mem {n : ℕ} {x : Fin (n + 1)} {J : Finset (Fin (n + 1))}
    {blocks : List (Finset (Fin (n + 1)))} (hxJ : x ∈ J) (hJeq : J = blocks.foldr (· ∪ ·) ∅)
    (hpw : blocks.Pairwise AreLinearlySeparatedBlocks) (hcon : ∀ B ∈ blocks, IsConsecutiveBlock B) :
    ∃ B₀ : Finset (Fin (n + 1)), ∃ rest : List (Finset (Fin (n + 1))),
      x ∈ B₀ ∧ IsConsecutiveBlock B₀ ∧ J = B₀ ∪ rest.foldr (· ∪ ·) ∅ ∧
      rest.Pairwise AreLinearlySeparatedBlocks ∧ (∀ B ∈ rest, IsConsecutiveBlock B) ∧
      (∀ B ∈ rest, AreLinearlySeparatedBlocks B₀ B) := by
  obtain ⟨B₀, hB₀_mem, hxB₀⟩ := mem_foldr_union.mp (hJeq ▸ hxJ)
  obtain ⟨L₁, L₂, rfl⟩ := List.append_of_mem hB₀_mem
  obtain ⟨hpw1, hpw2, hcross⟩ := List.pairwise_append.mp hpw
  obtain ⟨hB₀_L₂, hpwL2⟩ := List.pairwise_cons.mp hpw2
  refine ⟨B₀, L₁ ++ L₂, hxB₀, hcon B₀ (by simp), ?_,
    List.pairwise_append.mpr ⟨hpw1, hpwL2, fun C₁ hC₁ C₂ hC₂ ↦
      hcross C₁ hC₁ C₂ (List.mem_cons_of_mem _ hC₂)⟩, ?_, ?_⟩
  · ext y; rw [Finset.mem_union, mem_foldr_union, hJeq, mem_foldr_union]
    simp only [List.mem_append, List.mem_cons]; aesop
  · intro B hB; rcases List.mem_append.mp hB with h1 | h2
    · exact hcon B (List.mem_append_left _ h1)
    · exact hcon B (List.mem_append_right _ (List.mem_cons_of_mem _ h2))
  · intro B hB; rcases List.mem_append.mp hB with h1 | h2
    · exact (hcross B h1 B₀ (List.mem_cons_self ..)).symm
    · exact hB₀_L₂ B h2

private theorem exists_linear_block_decomp_bounded (n k : ℕ) (hk : k ≤ n + 1) :
    ∀ J : Finset (Fin (n + 1)), (∀ x ∈ J, x.val < k) →
      ∃ blocks : List (Finset (Fin (n + 1))),
        J = blocks.foldr (· ∪ ·) ∅ ∧ blocks.Pairwise AreLinearlySeparatedBlocks ∧
        ∀ B ∈ blocks, IsConsecutiveBlock B := by
  induction k with
  | zero =>
    intro J hJ
    refine ⟨[], Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_, .nil, fun _ h ↦ nomatch h⟩
    exact absurd (hJ x hx) (Nat.not_lt_zero _)
  | succ k ih =>
    intro J hJ; let xm : Fin (n + 1) := ⟨k, hk⟩
    by_cases hxm : xm ∈ J
    · rcases k with _ | k'
      · have hJeq : J = consecutiveFinset n 0 0 := by
          ext y; simp only [mem_consecutiveFinset, add_zero]
          exact ⟨fun hy ↦ by have := hJ y hy; omega,
            fun hy ↦ (Fin.ext (Nat.eq_zero_of_le_zero hy.2) : y = xm) ▸ hxm⟩
        exact ⟨[consecutiveFinset n 0 0], by simp [hJeq], List.pairwise_singleton _ _,
          fun B hB ↦ by simp only [List.mem_singleton] at hB; exact hB ▸ ⟨0, 0, hk, rfl⟩⟩
      · let xpred : Fin (n + 1) := ⟨k', by omega⟩
        let J' := J.erase xm
        have hJ' : ∀ x ∈ J', x.val < k' + 1 := fun x hx ↦ by
          rcases Finset.mem_erase.mp hx with ⟨hne, hxJ⟩
          have := hJ x hxJ; have : x.val ≠ k' + 1 := fun hv ↦ hne (Fin.ext hv); omega
        obtain ⟨blocks', hJ'eq, hpw', hcon'⟩ := ih (by omega) J' hJ'
        by_cases hxpred : xpred ∈ J
        · have hxpred' : xpred ∈ J' :=
            Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by simp [xpred, xm]), hxpred⟩
          obtain ⟨B₀, rst, hxB₀, ⟨j, l, hjl, rfl⟩, hJ'u, hpwr, hconr, hsepr⟩ :=
            extract_block_of_mem hxpred' hJ'eq hpw' hcon'
          have hjl_eq : j + l = k' := by
            have hle : k' ≤ j + l := (mem_consecutiveFinset.mp hxB₀).2
            have htop_lt : j + l < k' + 1 := hJ' ⟨j + l, hjl⟩
              (hJ'u ▸ Finset.mem_union_left _
                (mem_consecutiveFinset.mpr ⟨Nat.le_add_right j l, le_rfl⟩))
            omega
          let B₁ := consecutiveFinset n j (l + 1)
          have hB₁_eq : B₁ = insert xm (consecutiveFinset n j l) := by
            ext y; simp only [B₁, mem_consecutiveFinset, Finset.mem_insert, Fin.ext_iff, xm]; omega
          refine ⟨B₁ :: rst, ?_, List.pairwise_cons.mpr ⟨fun C hC b hb c hc ↦ ?_, hpwr⟩, ?_⟩
          · rw [List.foldr_cons, hB₁_eq, Finset.insert_union, ← hJ'u]
            exact (Finset.insert_erase hxm).symm
          · have hc_lt : c.val < k' + 1 := hJ' c
              (hJ'u ▸ Finset.mem_union_right _ (mem_foldr_union.mpr ⟨C, hC, hc⟩))
            rcases Finset.mem_insert.mp (hB₁_eq ▸ hb) with rfl | hb0
            · refine ⟨Fin.ne_of_val_ne (by simp [xm]; omega), by simp [xm]; omega, fun hck ↦ ?_⟩
              have hcx : c = xpred := Fin.ext (by simp [xm] at hck; simp [xpred]; omega)
              exact (hsepr C hC xpred hxB₀ c hc).1 hcx.symm
            · exact hsepr C hC b hb0 c hc
          · intro C hC; rcases List.mem_cons.mp hC with rfl | hC'
            · exact ⟨j, l + 1, by omega, rfl⟩
            · exact hconr C hC'
        · let B_new := consecutiveFinset n (k' + 1) 0
          have hB_new_eq : B_new = {xm} := consecutiveFinset_zero n (k' + 1) hk
          refine ⟨B_new :: blocks', ?_, List.pairwise_cons.mpr ⟨fun C hC a ha c hc ↦ ?_, hpw'⟩, ?_⟩
          · rw [List.foldr_cons, ← hJ'eq, hB_new_eq]
            ext y; by_cases hy : y = xm <;> simp [hy, hxm, J']
          · obtain rfl : a = xm := Finset.mem_singleton.mp (hB_new_eq ▸ ha)
            have hc_J' : c ∈ J' := hJ'eq ▸ mem_foldr_union.mpr ⟨C, hC, hc⟩
            have hc_lt : c.val < k' + 1 := hJ' c hc_J'
            have hc_val_ne : c.val ≠ k' := fun hv ↦
              hxpred ((Fin.ext hv : c = xpred) ▸ Finset.mem_of_mem_erase hc_J')
            exact ⟨Fin.ne_of_val_ne (by simp [xm]; omega), by simp [xm]; omega, by simp [xm]; omega⟩
          · intro C hC; rcases List.mem_cons.mp hC with rfl | hC'
            · exact ⟨k' + 1, 0, by omega, rfl⟩
            · exact hcon' C hC'
    · refine ih (by omega) J fun x hx ↦ ?_
      have := hJ x hx; have : x.val ≠ k := fun hv ↦ hxm ((Fin.ext hv : x = xm) ▸ hx); omega

/-- Every subset `J ⊆ Fin (n + 1)` decomposes as a union of pairwise linearly separated consecutive
index blocks. -/
theorem exists_linear_block_decomp (n : ℕ) (J : Finset (Fin (n + 1))) :
    ∃ blocks : List (Finset (Fin (n + 1))),
      J = blocks.foldr (· ∪ ·) ∅ ∧ blocks.Pairwise AreLinearlySeparatedBlocks ∧
      ∀ B ∈ blocks, IsConsecutiveBlock B :=
  exists_linear_block_decomp_bounded n (n + 1) le_rfl J fun x _ ↦ x.isLt

/-- Boundary-classified consecutive-block decomposition for proper nonempty subsets
`J ⊂ Fin (n + 1)` when `2 ≤ n`: classifies `J` into the four cases according to membership of `0`
and `Fin.last n` (left-boundary + interior, right-boundary + interior,
left-boundary + right-boundary + interior, or purely interior), with all blocks pairwise linearly
separated. -/
theorem exists_ct_block_decomp {n : ℕ} (hn : 2 ≤ n) {J : Finset (Fin (n + 1))}
    (hJne : J.Nonempty) (hJlt : J ≠ Finset.univ) :
    ((⟨0, Nat.succ_pos n⟩ ∈ J ∧ Fin.last n ∉ J) ∧
      ∃ l₀ : ℕ, ∃ blocks : List (Finset (Fin (n + 1))),
        l₀ < n ∧ J = consecutiveFinset n 0 l₀ ∪ blocks.foldr (· ∪ ·) ∅ ∧
        blocks.Pairwise AreLinearlySeparatedBlocks ∧
        (∀ B ∈ blocks, IsConsecutiveBlock B ∧ ⟨0, Nat.succ_pos n⟩ ∉ B ∧ Fin.last n ∉ B ∧
          AreLinearlySeparatedBlocks (consecutiveFinset n 0 l₀) B)) ∨
    ((⟨0, Nat.succ_pos n⟩ ∉ J ∧ Fin.last n ∈ J) ∧
      ∃ j₀ l₀ : ℕ, ∃ blocks : List (Finset (Fin (n + 1))),
        0 < j₀ ∧ j₀ + l₀ = n ∧ J = consecutiveFinset n j₀ l₀ ∪ blocks.foldr (· ∪ ·) ∅ ∧
        blocks.Pairwise AreLinearlySeparatedBlocks ∧
        (∀ B ∈ blocks, IsConsecutiveBlock B ∧ ⟨0, Nat.succ_pos n⟩ ∉ B ∧ Fin.last n ∉ B ∧
          AreLinearlySeparatedBlocks (consecutiveFinset n j₀ l₀) B)) ∨
    ((⟨0, Nat.succ_pos n⟩ ∈ J ∧ Fin.last n ∈ J) ∧
      ∃ l₀ j₁ l₁ : ℕ, ∃ blocks : List (Finset (Fin (n + 1))),
        l₀ + 1 < j₁ ∧ j₁ + l₁ = n ∧
        AreLinearlySeparatedBlocks (consecutiveFinset n 0 l₀) (consecutiveFinset n j₁ l₁) ∧
        J = consecutiveFinset n 0 l₀ ∪ consecutiveFinset n j₁ l₁ ∪ blocks.foldr (· ∪ ·) ∅ ∧
        blocks.Pairwise AreLinearlySeparatedBlocks ∧
        (∀ B ∈ blocks, IsConsecutiveBlock B ∧ ⟨0, Nat.succ_pos n⟩ ∉ B ∧ Fin.last n ∉ B ∧
          AreLinearlySeparatedBlocks (consecutiveFinset n 0 l₀) B ∧
          AreLinearlySeparatedBlocks (consecutiveFinset n j₁ l₁) B)) ∨
    ((⟨0, Nat.succ_pos n⟩ ∉ J ∧ Fin.last n ∉ J) ∧
      ∃ blocks : List (Finset (Fin (n + 1))),
        blocks ≠ [] ∧ J = blocks.foldr (· ∪ ·) ∅ ∧ blocks.Pairwise AreLinearlySeparatedBlocks ∧
        (∀ B ∈ blocks, IsConsecutiveBlock B ∧ ⟨0, Nat.succ_pos n⟩ ∉ B ∧ Fin.last n ∉ B)) := by
  obtain ⟨blocks₀, hJeq₀, hpw₀, hcon₀⟩ := exists_linear_block_decomp n J
  let z0 : Fin (n + 1) := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two (Nat.le_succ_of_le hn)⟩
  by_cases hz0 : z0 ∈ J
  · obtain ⟨B₀, rest₁, hzB₀, ⟨j₀, l₀, hjl₀, rfl⟩, hJeq₁, hpw₁, hcon₁, hsep₀⟩ :=
      extract_block_of_mem hz0 hJeq₀ hpw₀ hcon₀
    obtain rfl : j₀ = 0 := by have := (mem_consecutiveFinset.mp hzB₀).1; simp [z0] at this; omega
    by_cases hlast : Fin.last n ∈ J
    · right; right; left
      have hl₀_lt : l₀ < n := by
        by_contra hge; obtain rfl : l₀ = n := by omega
        exact hJlt <| Finset.eq_univ_iff_forall.mpr fun x ↦ hJeq₁ ▸
          Finset.mem_union_left _ (mem_consecutiveFinset.mpr ⟨Nat.zero_le _, by omega⟩)
      have hlast_rest₁ : Fin.last n ∈ rest₁.foldr (· ∪ ·) ∅ :=
        (Finset.mem_union.mp (hJeq₁ ▸ hlast)).resolve_left
          (by simp only [mem_consecutiveFinset, Fin.val_last, zero_add]; omega)
      obtain ⟨B₁, rest₂, hlastB₁, ⟨j₁, l₁, hjl₁, rfl⟩, hrest₁_eq, hpw₂, hcon₂, hsep₁⟩ :=
        extract_block_of_mem hlast_rest₁ rfl hpw₁ hcon₁
      have hj₁l₁ : j₁ + l₁ = n := by
        have := (mem_consecutiveFinset.mp hlastB₁).2; simp only [Fin.val_last] at this; omega
      have hsep01 : AreLinearlySeparatedBlocks (consecutiveFinset n 0 l₀)
          (consecutiveFinset n j₁ l₁) := fun a ha b hb ↦ by
        obtain ⟨C, hC, hbC⟩ := mem_foldr_union.mp (hrest₁_eq ▸ Finset.mem_union_left _ hb)
        exact hsep₀ C hC a ha b hbC
      have hl₀_j₁ : l₀ + 1 < j₁ := by
        let a₀ : Fin (n + 1) := ⟨l₀, by omega⟩
        let b₁ : Fin (n + 1) := ⟨j₁, by omega⟩
        obtain ⟨_, h1, _⟩ := hsep01 a₀ (mem_consecutiveFinset.mpr ⟨Nat.zero_le _, by simp [a₀]⟩)
          b₁ (mem_consecutiveFinset.mpr ⟨by simp [b₁], by simp [b₁]⟩)
        have hni : b₁ ∉ consecutiveFinset n 0 l₀ := fun hm ↦
          (hsep01 b₁ hm b₁ (mem_consecutiveFinset.mpr ⟨by simp [b₁], by simp [b₁]⟩)).1 rfl
        simp only [a₀, b₁, mem_consecutiveFinset, zero_add, Nat.zero_le, true_and, not_le]
          at h1 hni; omega
      refine ⟨⟨hz0, hlast⟩, l₀, j₁, l₁, rest₂, hl₀_j₁, hj₁l₁, hsep01,
        by rw [hJeq₁, hrest₁_eq, Finset.union_assoc], hpw₂, fun B hB ↦ ?_⟩
      have hB_sep0 : AreLinearlySeparatedBlocks (consecutiveFinset n 0 l₀) B := fun a ha b hb ↦ by
        obtain ⟨C, hC, hbC⟩ := mem_foldr_union.mp
          (hrest₁_eq ▸ Finset.mem_union_right _ (mem_foldr_union.mpr ⟨B, hB, hb⟩))
        exact hsep₀ C hC a ha b hbC
      exact ⟨hcon₂ B hB, fun hz ↦ (hB_sep0 z0 hzB₀ z0 hz).1 rfl,
        fun hl ↦ (hsep₁ B hB _ hlastB₁ _ hl).1 rfl, hB_sep0, hsep₁ B hB⟩
    · left
      have hl₀_lt : l₀ < n := Nat.lt_of_le_of_ne (by omega) fun hl₀n ↦
        hlast (hJeq₁ ▸ Finset.mem_union_left _
          (mem_consecutiveFinset.mpr ⟨Nat.zero_le _, by simp [hl₀n]⟩))
      refine ⟨⟨hz0, hlast⟩, l₀, rest₁, hl₀_lt, hJeq₁, hpw₁, fun B hB ↦
        ⟨hcon₁ B hB, fun hz ↦ (hsep₀ B hB z0 hzB₀ z0 hz).1 rfl,
          fun hl ↦ hlast (hJeq₁ ▸ Finset.mem_union_right _ (mem_foldr_union.mpr ⟨B, hB, hl⟩)),
          hsep₀ B hB⟩⟩
  · by_cases hlast : Fin.last n ∈ J
    · right; left
      obtain ⟨B₀, rest₁, hlastB₀, ⟨j₀, l₀, hjl₀, rfl⟩, hJeq₁, hpw₁, hcon₁, hsep₀⟩ :=
        extract_block_of_mem hlast hJeq₀ hpw₀ hcon₀
      have hj₀l₀ : j₀ + l₀ = n := by
        have := (mem_consecutiveFinset.mp hlastB₀).2; simp only [Fin.val_last] at this; omega
      have hj₀_pos : 0 < j₀ := Nat.pos_of_ne_zero fun hj0 ↦
        hz0 (hJeq₁ ▸ Finset.mem_union_left _
          (mem_consecutiveFinset.mpr ⟨by simp [z0, hj0], by simp [z0, hj0]⟩))
      refine ⟨⟨hz0, hlast⟩, j₀, l₀, rest₁, hj₀_pos, hj₀l₀, hJeq₁, hpw₁, fun B hB ↦
        ⟨hcon₁ B hB,
          fun hz ↦ hz0 (hJeq₁ ▸ Finset.mem_union_right _ (mem_foldr_union.mpr ⟨B, hB, hz⟩)),
          fun hl ↦ (hsep₀ B hB _ hlastB₀ _ hl).1 rfl, hsep₀ B hB⟩⟩
    · right; right; right
      exact ⟨⟨hz0, hlast⟩, blocks₀, by rintro rfl; exact hJne.ne_empty hJeq₀, hJeq₀, hpw₀,
        fun B hB ↦ ⟨hcon₀ B hB, fun hz ↦ hz0 (hJeq₀ ▸ mem_foldr_union.mpr ⟨B, hB, hz⟩),
          fun hl ↦ hlast (hJeq₀ ▸ mem_foldr_union.mpr ⟨B, hB, hl⟩)⟩⟩

/-- Cyclic consecutive-block decomposition for proper nonempty subsets `J ⊂ Fin (n + 1)` when
`2 ≤ n`: either `J` misses at least one boundary endpoint `{0, n}` and decomposes into a nonempty
list of pairwise cyclically separated consecutive blocks, or `J` contains both `0` and `Fin.last n`
and decomposes into a wrap-around block `J₀` together with interior consecutive blocks `blocks`
(all pairwise cyclically separated) alongside a cyclic shift `r` moving `Fin.last n` outside `J`. -/
theorem exists_cyclic_block_decomp {n : ℕ} (hn : 2 ≤ n) {J : Finset (Fin (n + 1))}
    (hJne : J.Nonempty) (hJlt : J ≠ Finset.univ) :
    ((⟨0, Nat.succ_pos n⟩ ∉ J ∨ Fin.last n ∉ J) ∧
      ∃ blocks : List (Finset (Fin (n + 1))),
        blocks ≠ [] ∧ J = blocks.foldr (· ∪ ·) ∅ ∧
        blocks.Pairwise AreSeparatedBlocks ∧ (∀ B ∈ blocks, IsConsecutiveBlock B)) ∨
    ((⟨0, Nat.succ_pos n⟩ ∈ J ∧ Fin.last n ∈ J) ∧
      (∃ J₀ : Finset (Fin (n + 1)), ∃ blocks : List (Finset (Fin (n + 1))),
        IsWrapAroundBlock J₀ ∧ J = J₀ ∪ blocks.foldr (· ∪ ·) ∅ ∧
        blocks.Pairwise AreSeparatedBlocks ∧
        (∀ B ∈ blocks, IsConsecutiveBlock B ∧ AreSeparatedBlocks J₀ B)) ∧
      (∃ r : Fin (n + 1), Fin.last n ∉ J.map (cyclicShiftPerm n r).symm.toEmbedding)) := by
  have hpws : ∀ {bs : List (Finset (Fin (n + 1)))},
      bs.Pairwise AreLinearlySeparatedBlocks →
      (∀ B ∈ bs, ⟨0, Nat.succ_pos n⟩ ∉ B ∧ Fin.last n ∉ B) → bs.Pairwise AreSeparatedBlocks :=
    fun hpw hno ↦ hpw.imp_of_mem fun {A B} hA hB hlin ↦
      areSeparatedBlocks_of_areLinearlySeparatedBlocks hlin
        (fun ⟨h1, _⟩ ↦ (hno A hA).1 h1) (fun ⟨_, h2⟩ ↦ (hno B hB).1 h2)
  rcases exists_ct_block_decomp hn hJne hJlt with hI | hII | hIII | hIV
  · rcases hI with ⟨⟨_, hlast⟩, l₀, blocks, hl₀, hJeq, hpw, hB⟩
    refine .inl ⟨.inr hlast, consecutiveFinset n 0 l₀ :: blocks, List.cons_ne_nil _ _,
      by simpa using hJeq, List.pairwise_cons.mpr ⟨fun B hm ↦ ?_,
        hpws hpw fun B hm ↦ ⟨(hB B hm).2.1, (hB B hm).2.2.1⟩⟩, ?_⟩
    · exact areSeparatedBlocks_of_areLinearlySeparatedBlocks (hB B hm).2.2.2
        (fun ⟨_, h2⟩ ↦ (hB B hm).2.2.1 h2)
        (fun ⟨h1, _⟩ ↦ hlast (hJeq ▸ Finset.mem_union_left _ h1))
    · intro B hm; rcases List.mem_cons.mp hm with rfl | hm'
      · exact ⟨0, l₀, by omega, rfl⟩
      · exact (hB B hm').1
  · rcases hII with ⟨⟨hz0, _⟩, j₀, l₀, blocks, hj₀_pos, hj₀l₀, hJeq, hpw, hB⟩
    refine .inl ⟨.inl hz0, consecutiveFinset n j₀ l₀ :: blocks, List.cons_ne_nil _ _,
      by simpa using hJeq, List.pairwise_cons.mpr ⟨fun B hm ↦ ?_,
        hpws hpw fun B hm ↦ ⟨(hB B hm).2.1, (hB B hm).2.2.1⟩⟩, ?_⟩
    · exact areSeparatedBlocks_of_areLinearlySeparatedBlocks (hB B hm).2.2.2
        (fun ⟨h1, _⟩ ↦ hz0 (hJeq ▸ Finset.mem_union_left _ h1))
        (fun ⟨_, h2⟩ ↦ (hB B hm).2.1 h2)
    · intro B hm; rcases List.mem_cons.mp hm with rfl | hm'
      · exact ⟨j₀, l₀, by omega, rfl⟩
      · exact (hB B hm').1
  · rcases hIII with ⟨⟨hz0, hlast⟩, l₀, j₁, l₁, blocks, hl₀_j₁, hj₁l₁, _, hJeq, hpw, hB⟩
    let J₀ : Finset (Fin (n + 1)) :=
      Finset.univ.filter (fun i : Fin (n + 1) ↦ i.val ≤ l₀ ∨ j₁ ≤ i.val)
    have hJ₀_eq : J₀ = consecutiveFinset n 0 l₀ ∪ consecutiveFinset n j₁ l₁ := by
      ext i; simp only [J₀, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        mem_consecutiveFinset, zero_add, hj₁l₁]; have := i.isLt; omega
    refine .inr ⟨⟨hz0, hlast⟩, ⟨J₀, blocks, ⟨l₀, j₁, hl₀_j₁, by omega, rfl⟩,
      by rw [hJ₀_eq, ← hJeq], hpws hpw fun B hm ↦ ⟨(hB B hm).2.1, (hB B hm).2.2.1⟩, ?_⟩, ?_⟩
    · intro B hm; obtain ⟨hconB, hzB, hlB, hsep0, hsep1⟩ := hB B hm
      refine ⟨hconB, areSeparatedBlocks_of_areLinearlySeparatedBlocks (fun a ha b hb ↦ ?_)
        (fun ⟨_, h2⟩ ↦ hlB h2) (fun ⟨_, h2⟩ ↦ hzB h2)⟩
      rcases Finset.mem_union.mp (hJ₀_eq ▸ ha) with ha0 | ha1
      · exact hsep0 a ha0 b hb
      · exact hsep1 a ha1 b hb
    · obtain ⟨x, hx⟩ := Finset.sdiff_nonempty.mpr fun huniv ↦
        hJlt (Finset.eq_univ_iff_forall.mpr fun x ↦ huniv (Finset.mem_univ x))
      let r : Fin (n + 1) := ⟨(x.val + 1) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩
      refine ⟨r, ?_⟩; rw [Finset.mem_map_equiv]; simp only [Equiv.symm_symm]
      have hshift_last : cyclicShiftPerm n r (Fin.last n) = x := by
        ext; simp only [val_cyclicShiftPerm_apply, Fin.val_last, r, Nat.add_mod_mod]
        rw [show n + (x.val + 1) = x.val + (n + 1) by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt x.isLt]
      rw [hshift_last]; exact (Finset.mem_sdiff.mp hx).2
  · rcases hIV with ⟨⟨hz0, _⟩, blocks, hne, hJeq, hpw, hB⟩
    exact .inl ⟨.inl hz0, blocks, hne, hJeq,
      hpws hpw fun B hm ↦ ⟨(hB B hm).2.1, (hB B hm).2.2⟩, fun B hm ↦ (hB B hm).1⟩

/-! ### Section 3: Adjacent Transpositions and Type-`C` Signed Permutations -/

/-- The `i`-th adjacent transposition `Equiv.swap i.castSucc i.succ` on `Fin (m + 1)`. -/
def adjSwap (m : ℕ) (i : Fin m) : Equiv.Perm (Fin (m + 1)) := Equiv.swap i.castSucc i.succ

/-- Unfolding identity for `adjSwap`. -/
theorem adjSwap_def (m : ℕ) (i : Fin m) : adjSwap m i = Equiv.swap i.castSucc i.succ := rfl

@[simp, grind =] theorem adjSwap_apply_castSucc (m : ℕ) (i : Fin m) :
    adjSwap m i i.castSucc = i.succ := Equiv.swap_apply_left _ _

@[simp, grind =] theorem adjSwap_apply_succ (m : ℕ) (i : Fin m) :
    adjSwap m i i.succ = i.castSucc := Equiv.swap_apply_right _ _

@[simp, grind =] theorem adjSwap_symm (m : ℕ) (i : Fin m) :
    (adjSwap m i).symm = adjSwap m i := Equiv.swap_inv _ _

@[simp, grind =] theorem adjSwap_inv (m : ℕ) (i : Fin m) :
    (adjSwap m i)⁻¹ = adjSwap m i := Equiv.swap_inv _ _

@[simp, grind =] theorem adjSwap_mul_self (m : ℕ) (i : Fin m) :
    adjSwap m i * adjSwap m i = 1 := Equiv.swap_mul_self _ _

@[simp, grind =] theorem adjSwap_sq (m : ℕ) (i : Fin m) : adjSwap m i ^ 2 = 1 := by
  rw [sq, adjSwap_mul_self]

/-- Right-multiplication induction principle for `Equiv.Perm (Fin (m + 1))` along adjacent
transpositions `adjSwap m i`. -/
@[elab_as_elim]
theorem perm_induction_adjSwap {m : ℕ} {P : Equiv.Perm (Fin (m + 1)) → Prop}
    (h1 : P 1) (hmul : ∀ f : Equiv.Perm (Fin (m + 1)), ∀ i : Fin m, P f → P (f * adjSwap m i))
    (f : Equiv.Perm (Fin (m + 1))) : P f := by
  have hmem : f ∈ Submonoid.closure (Set.range (adjSwap m)) := by
    rw [show Set.range (adjSwap m) = Set.range (fun i : Fin m ↦ Equiv.swap i.castSucc i.succ)
      from rfl, Equiv.Perm.mclosure_swap_castSucc_succ]; trivial
  have hstep : ∀ g ∈ Submonoid.closure (Set.range (adjSwap m)), ∀ x, P x → P (x * g) := by
    intro g hg; induction hg using Submonoid.closure_induction with
    | mem z hz => rcases hz with ⟨i, rfl⟩; exact fun x hx ↦ hmul x i hx
    | one => exact fun x hx ↦ by simpa using hx
    | mul z₁ z₂ _ _ ih₁ ih₂ => exact fun x hx ↦ mul_assoc x z₁ z₂ ▸ ih₂ (x * z₁) (ih₁ x hx)
  simpa using hstep f hmem 1 h1

/-- The centrosymmetric (type-`C_{l+1}`) signed permutation subgroup of
`Equiv.Perm (Fin (2 * l + 2))`, consisting of permutations commuting with `Fin.rev`. -/
def signedPermC (l : ℕ) : Subgroup (Equiv.Perm (Fin (2 * l + 2))) where
  carrier := {f | ∀ j : Fin (2 * l + 2), f (Fin.rev j) = Fin.rev (f j)}
  mul_mem' {f g} hf hg j := by simp only [Equiv.Perm.coe_mul, Function.comp_apply, hg j, hf (g j)]
  one_mem' j := by simp
  inv_mem' {f} hf j := f.injective <| by
    change f (f.symm (Fin.rev j)) = f (Fin.rev (f.symm j))
    rw [Equiv.apply_symm_apply, hf (f.symm j), Equiv.apply_symm_apply]

/-- Unfolding identity for the carrier of `signedPermC`. -/
theorem signedPermC_def (l : ℕ) : (signedPermC l : Set (Equiv.Perm (Fin (2 * l + 2)))) =
    {f | ∀ j : Fin (2 * l + 2), f (Fin.rev j) = Fin.rev (f j)} := rfl

@[simp, grind =] theorem mem_signedPermC_iff {l : ℕ} {f : Equiv.Perm (Fin (2 * l + 2))} :
    f ∈ signedPermC l ↔ ∀ j : Fin (2 * l + 2), f (Fin.rev j) = Fin.rev (f j) := Iff.rfl

/-- Arithmetic characterization of membership in `signedPermC l`:
`f(j) + f(2l + 1 - j) = 2l + 1` for every `0 ≤ j ≤ 2l + 1`. -/
theorem mem_signedPermC_iff_val {l : ℕ} {f : Equiv.Perm (Fin (2 * l + 2))} :
    f ∈ signedPermC l ↔ ∀ j : Fin (2 * l + 2),
      (f j).val + (f ⟨2 * l + 1 - j.val, by omega⟩).val = 2 * l + 1 := by
  rw [mem_signedPermC_iff]
  have hrev_mk : ∀ j : Fin (2 * l + 2), Fin.rev j = ⟨2 * l + 1 - j.val, by omega⟩ := fun j ↦ by
    apply Fin.ext; rw [Fin.val_rev]; dsimp only; omega
  refine ⟨fun hf j ↦ ?_, fun hf j ↦ ?_⟩
  · rw [← hrev_mk j, hf j, Fin.val_rev]; have := (f j).isLt; omega
  · apply Fin.ext; rw [hrev_mk j, Fin.val_rev]; have := hf j; have := (f j).isLt; omega

/-- The `i`-th simple generator of `signedPermC l` for `i : Fin (l + 1)`:
for `i < l`, the product of the mirror pair of adjacent swaps `(i, i + 1)(2l - i, 2l + 1 - i)`;
for `i = l`, the central swap `(l, l + 1)`. -/
def simpleSignedPermC (l : ℕ) (i : Fin (l + 1)) : Equiv.Perm (Fin (2 * l + 2)) :=
  if h : i.val < l then
    Equiv.swap ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩ *
      Equiv.swap ⟨2 * l - i.val, by omega⟩ ⟨2 * l + 1 - i.val, by omega⟩
  else Equiv.swap ⟨l, by omega⟩ ⟨l + 1, by omega⟩

/-- Unfolding identity for `simpleSignedPermC`. -/
theorem simpleSignedPermC_def (l : ℕ) (i : Fin (l + 1)) :
    simpleSignedPermC l i = if h : i.val < l then
      Equiv.swap ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩ *
        Equiv.swap ⟨2 * l - i.val, by omega⟩ ⟨2 * l + 1 - i.val, by omega⟩
    else Equiv.swap ⟨l, by omega⟩ ⟨l + 1, by omega⟩ := rfl

/-- Pointwise evaluation of `simpleSignedPermC l i` on `j : Fin (2 * l + 2)`:
sends `i` and `2l - i` to `j + 1`, sends `i + 1` and `2l + 1 - i` to `j - 1`, and fixes all other
indices. -/
@[simp, grind =] theorem val_simpleSignedPermC_apply (l : ℕ) (i : Fin (l + 1))
    (j : Fin (2 * l + 2)) : (simpleSignedPermC l i j).val =
      if j.val = i.val ∨ j.val = 2 * l - i.val then j.val + 1
      else if j.val = i.val + 1 ∨ j.val = 2 * l + 1 - i.val then j.val - 1
      else j.val := by
  have hi := i.isLt; have hj := j.isLt; rw [simpleSignedPermC_def]
  by_cases hlt : i.val < l
  · rw [dite_eq_left_of_eq_true (eq_true hlt), Equiv.Perm.mul_apply, Equiv.swap_apply_def,
      Equiv.swap_apply_def]; split_ifs <;> simp_all [Fin.ext_iff] <;> omega
  · rw [dite_eq_right_of_eq_false (eq_false hlt), Equiv.swap_apply_def]
    split_ifs <;> simp_all [Fin.ext_iff] <;> omega

/-- Exact `Fin`-valued pointwise evaluation of `simpleSignedPermC l i`. -/
theorem simpleSignedPermC_apply (l : ℕ) (i : Fin (l + 1)) (j : Fin (2 * l + 2)) :
    simpleSignedPermC l i j =
      if h1 : j.val = i.val ∨ j.val = 2 * l - i.val then ⟨j.val + 1, by have := i.isLt; omega⟩
      else if j.val = i.val + 1 ∨ j.val = 2 * l + 1 - i.val then
        ⟨j.val - 1, by have := j.isLt; omega⟩
      else j := by ext; rw [val_simpleSignedPermC_apply]; split_ifs <;> rfl

/-- Every simple generator `simpleSignedPermC l i` belongs to `signedPermC l`. -/
@[grind =] theorem simpleSignedPermC_mem (l : ℕ) (i : Fin (l + 1)) :
    simpleSignedPermC l i ∈ signedPermC l := by
  rw [mem_signedPermC_iff_val]; intro j; have := i.isLt; have := j.isLt
  rw [val_simpleSignedPermC_apply, val_simpleSignedPermC_apply]; dsimp only; split_ifs <;> omega

/-- Every simple generator `simpleSignedPermC l i` is an involution. -/
@[simp, grind =] theorem simpleSignedPermC_mul_self (l : ℕ) (i : Fin (l + 1)) :
    simpleSignedPermC l i * simpleSignedPermC l i = 1 := by
  ext j; have := i.isLt; have := j.isLt
  simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.Perm.coe_one, id_eq,
    val_simpleSignedPermC_apply]; split_ifs <;> omega

@[simp, grind =] theorem simpleSignedPermC_sq (l : ℕ) (i : Fin (l + 1)) :
    simpleSignedPermC l i ^ 2 = 1 := by rw [sq, simpleSignedPermC_mul_self]

@[simp, grind =] theorem simpleSignedPermC_inv (l : ℕ) (i : Fin (l + 1)) :
    (simpleSignedPermC l i)⁻¹ = simpleSignedPermC l i :=
  inv_eq_of_mul_eq_one_right (simpleSignedPermC_mul_self l i)

/-! #### Generation of `signedPermC` by `simpleSignedPermC` -/

private def lowEmb (l : ℕ) (x : Fin (l + 1)) : Fin (2 * l + 2) := Fin.castLE (by omega) x

private def liftSignedFun (l : ℕ) (τ : Fin (l + 1) → Fin (l + 1)) (j : Fin (2 * l + 2)) :
    Fin (2 * l + 2) :=
  if hj : j.val ≤ l then lowEmb l (τ ⟨j.val, Nat.lt_succ_of_le hj⟩)
  else Fin.rev (lowEmb l (τ ⟨(Fin.rev j).val, by rw [Fin.val_rev]; omega⟩))

private theorem liftSignedFun_low (l : ℕ) (τ : Fin (l + 1) → Fin (l + 1)) (x : Fin (l + 1)) :
    liftSignedFun l τ (lowEmb l x) = lowEmb l (τ x) := by
  unfold liftSignedFun
  rw [dite_eq_left_of_eq_true (eq_true (Nat.le_of_lt_succ x.isLt : (lowEmb l x).val ≤ l))]; rfl

private theorem liftSignedFun_rev_low (l : ℕ) (τ : Fin (l + 1) → Fin (l + 1)) (x : Fin (l + 1)) :
    liftSignedFun l τ (Fin.rev (lowEmb l x)) = Fin.rev (lowEmb l (τ x)) := by
  have hx : ¬ (Fin.rev (lowEmb l x)).val ≤ l := by have := x.isLt; simp [lowEmb, Fin.val_rev]; omega
  unfold liftSignedFun; rw [dite_eq_right_of_eq_false (eq_false hx)]; simp [Fin.rev_rev, lowEmb]

private theorem eq_lowEmb_or_rev_lowEmb (l : ℕ) (j : Fin (2 * l + 2)) :
    (∃ x : Fin (l + 1), j = lowEmb l x) ∨ (∃ x : Fin (l + 1), j = Fin.rev (lowEmb l x)) := by
  by_cases hj : j.val ≤ l
  · exact .inl ⟨⟨j.val, Nat.lt_succ_of_le hj⟩, rfl⟩
  · exact .inr ⟨⟨(Fin.rev j).val, by rw [Fin.val_rev]; omega⟩, (Fin.rev_rev j).symm⟩

private def liftSignedPerm (l : ℕ) (τ : Equiv.Perm (Fin (l + 1))) :
    Equiv.Perm (Fin (2 * l + 2)) where
  toFun := liftSignedFun l τ
  invFun := liftSignedFun l τ.symm
  left_inv j := by
    rcases eq_lowEmb_or_rev_lowEmb l j with ⟨x, rfl⟩ | ⟨x, rfl⟩ <;>
      simp [liftSignedFun_low, liftSignedFun_rev_low]
  right_inv j := by
    rcases eq_lowEmb_or_rev_lowEmb l j with ⟨x, rfl⟩ | ⟨x, rfl⟩ <;>
      simp [liftSignedFun_low, liftSignedFun_rev_low]

private theorem liftSignedPerm_low (l : ℕ) (τ : Equiv.Perm (Fin (l + 1))) (x : Fin (l + 1)) :
    liftSignedPerm l τ (lowEmb l x) = lowEmb l (τ x) := liftSignedFun_low l τ x

private theorem liftSignedPerm_rev_low (l : ℕ) (τ : Equiv.Perm (Fin (l + 1))) (x : Fin (l + 1)) :
    liftSignedPerm l τ (Fin.rev (lowEmb l x)) = Fin.rev (lowEmb l (τ x)) :=
  liftSignedFun_rev_low l τ x

private theorem liftSignedPerm_adjSwap (l : ℕ) (i : Fin l) :
    liftSignedPerm l (adjSwap l i) = simpleSignedPermC l i.castSucc := by
  ext j; have hi := i.isLt
  rcases eq_lowEmb_or_rev_lowEmb l j with ⟨x, rfl⟩ | ⟨x, rfl⟩ <;> have hx := x.isLt
  · rw [liftSignedPerm_low, val_simpleSignedPermC_apply, adjSwap_def, Equiv.swap_apply_def]
    simp only [lowEmb, Fin.val_castLE, Fin.val_castSucc]; split_ifs <;> simp_all [Fin.ext_iff] <;>
      omega
  · rw [liftSignedPerm_rev_low, val_simpleSignedPermC_apply, adjSwap_def, Equiv.swap_apply_def]
    simp only [lowEmb, Fin.val_rev, Fin.val_castLE, Fin.val_castSucc]
    split_ifs <;> simp_all [Fin.ext_iff] <;> omega

private theorem liftSignedPerm_mem_closure (l : ℕ) (τ : Equiv.Perm (Fin (l + 1))) :
    liftSignedPerm l τ ∈ Subgroup.closure (Set.range (simpleSignedPermC l)) := by
  refine perm_induction_adjSwap (m := l)
    (P := fun π ↦ liftSignedPerm l π ∈ Subgroup.closure (Set.range (simpleSignedPermC l))) ?_ ?_ τ
  · convert Subgroup.one_mem _; ext j
    rcases eq_lowEmb_or_rev_lowEmb l j with ⟨x, rfl⟩ | ⟨x, rfl⟩ <;>
      simp [liftSignedPerm_low, liftSignedPerm_rev_low]
  · intro π i hπ
    have hmul : liftSignedPerm l (π * adjSwap l i) =
        liftSignedPerm l π * liftSignedPerm l (adjSwap l i) := by
      ext j; rcases eq_lowEmb_or_rev_lowEmb l j with ⟨x, rfl⟩ | ⟨x, rfl⟩ <;>
        simp [Equiv.Perm.coe_mul, liftSignedPerm_low, liftSignedPerm_rev_low]
    rw [hmul, liftSignedPerm_adjSwap]
    exact Subgroup.mul_mem _ hπ (Subgroup.subset_closure ⟨i.castSucc, rfl⟩)

private theorem mem_closure_simpleSignedPermC_of_lt {l : ℕ} {f : Equiv.Perm (Fin (2 * l + 2))}
    (hf : f ∈ signedPermC l) (hf_low : ∀ x : Fin (l + 1), (f (lowEmb l x)).val ≤ l) :
    f ∈ Subgroup.closure (Set.range (simpleSignedPermC l)) := by
  have hf_high : ∀ j : Fin (2 * l + 2), l + 1 ≤ j.val → l + 1 ≤ (f j).val := fun j hj ↦ by
    have := j.isLt; have hlow := hf_low ⟨(Fin.rev j).val, by rw [Fin.val_rev]; omega⟩
    have heq : f j = Fin.rev (f (Fin.rev j)) := by
      simpa [Fin.rev_rev] using mem_signedPermC_iff.mp hf (Fin.rev j)
    rw [heq, Fin.val_rev]; change (f (Fin.rev j)).val ≤ l at hlow; omega
  let σ : Equiv.Perm (Fin (l + 1)) :=
    { toFun := fun x ↦ ⟨(f (lowEmb l x)).val, Nat.lt_succ_of_le (hf_low x)⟩
      invFun := fun x ↦ ⟨(f.symm (lowEmb l x)).val, by
        by_contra hgt; have hfh := hf_high _ (show l + 1 ≤ (f.symm (lowEmb l x)).val by omega)
        rw [Equiv.apply_symm_apply] at hfh; have := x.isLt; simp [lowEmb] at hfh; omega⟩
      left_inv := fun x ↦ by apply Fin.ext; simp [lowEmb]
      right_inv := fun x ↦ by apply Fin.ext; simp [lowEmb] }
  have h_eq : liftSignedPerm l σ = f := by
    ext j; rcases eq_lowEmb_or_rev_lowEmb l j with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · rw [liftSignedPerm_low]; simp [σ, lowEmb]
    · rw [liftSignedPerm_rev_low, mem_signedPermC_iff.mp hf (lowEmb l x)]; simp [σ, lowEmb]
  exact h_eq ▸ liftSignedPerm_mem_closure l σ

private def highCount (l : ℕ) (f : Equiv.Perm (Fin (2 * l + 2))) : ℕ :=
  (Finset.univ.filter fun x : Fin (l + 1) ↦ l + 1 ≤ (f (lowEmb l x)).val).card

private theorem mem_closure_simpleSignedPermC_aux (l : ℕ) :
    ∀ k : ℕ, ∀ f : Equiv.Perm (Fin (2 * l + 2)), f ∈ signedPermC l → highCount l f = k →
      f ∈ Subgroup.closure (Set.range (simpleSignedPermC l)) := by
  intro k; induction k with
  | zero =>
    intro f hf hk; have h_empty := Finset.card_eq_zero.mp hk
    refine mem_closure_simpleSignedPermC_of_lt hf fun x ↦ ?_
    have hnot : x ∉ Finset.univ.filter (fun y : Fin (l + 1) ↦ l + 1 ≤ (f (lowEmb l y)).val) := by
      rw [h_empty]; simp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot; omega
  | succ k ih =>
    intro f hf hk; obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp (by rw [← highCount, hk]; omega)
    let τ : Equiv.Perm (Fin (l + 1)) := Equiv.swap j₀ (Fin.last l)
    let w := liftSignedPerm l τ
    have hw_cl : w ∈ Subgroup.closure (Set.range (simpleSignedPermC l)) :=
      liftSignedPerm_mem_closure l τ
    have hcl_sub : Subgroup.closure (Set.range (simpleSignedPermC l)) ≤ signedPermC l := by
      rw [Subgroup.closure_le]; rintro _ ⟨i, rfl⟩; exact simpleSignedPermC_mem l i
    let g := f * w
    have hg_mem : g ∈ signedPermC l := (signedPermC l).mul_mem hf (hcl_sub hw_cl)
    have hg_cnt : highCount l g = k + 1 := by
      rw [← hk]; unfold highCount; rw [← Finset.card_map τ.toEmbedding]; congr 1; ext y
      rw [Finset.mem_filter, Finset.mem_map_equiv, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and]; rw [show τ.symm y = τ y by simp [τ]]
      change l + 1 ≤ (f (liftSignedPerm l τ (lowEmb l (τ y)))).val ↔ l + 1 ≤ (f (lowEmb l y)).val
      rw [liftSignedPerm_low, Equiv.swap_apply_self]
    have hg_top : l + 1 ≤ (g (lowEmb l (Fin.last l))).val := by
      change l + 1 ≤ (f (liftSignedPerm l τ (lowEmb l (Fin.last l)))).val
      rw [liftSignedPerm_low, Equiv.swap_apply_right]; exact (Finset.mem_filter.mp hj₀).2
    let sl := simpleSignedPermC l (Fin.last l)
    have hsl_cl : sl ∈ Subgroup.closure (Set.range (simpleSignedPermC l)) :=
      Subgroup.subset_closure ⟨Fin.last l, rfl⟩
    have hgsl_mem : g * sl ∈ signedPermC l :=
      (signedPermC l).mul_mem hg_mem (simpleSignedPermC_mem l (Fin.last l))
    have hg_l1_lt : (g ⟨l + 1, by omega⟩).val < l + 1 := by
      have hsum := mem_signedPermC_iff_val.mp hg_mem (lowEmb l (Fin.last l))
      rw [show (⟨2 * l + 1 - (lowEmb l (Fin.last l)).val, by omega⟩ : Fin (2 * l + 2)) =
        ⟨l + 1, by omega⟩ by apply Fin.ext; simp [lowEmb]; omega] at hsum; omega
    have hcnt_drop : highCount l (g * sl) = k := by
      have hfilter_eq :
          (Finset.univ.filter fun j : Fin (l + 1) ↦ l + 1 ≤ ((g * sl) (lowEmb l j)).val) =
          (Finset.univ.filter fun j : Fin (l + 1) ↦ l + 1 ≤ (g (lowEmb l j)).val).erase
            (Fin.last l) := by
        ext j; rw [Finset.mem_filter, Finset.mem_erase, Finset.mem_filter]
        simp only [Finset.mem_univ, true_and]
        change l + 1 ≤ (g (sl (lowEmb l j))).val ↔ j ≠ Fin.last l ∧ l + 1 ≤ (g (lowEmb l j)).val
        by_cases hjl : j = Fin.last l
        · subst hjl
          rw [show sl (lowEmb l (Fin.last l)) = ⟨l + 1, by omega⟩ by
            apply Fin.ext; rw [val_simpleSignedPermC_apply]; simp [lowEmb]]
          simp [not_le.mpr hg_l1_lt]
        · have hsl_j : sl (lowEmb l j) = lowEmb l j := by
            have := j.isLt; have : j.val ≠ l := fun hv ↦ hjl (Fin.ext hv)
            apply Fin.ext; rw [val_simpleSignedPermC_apply]
            change (if j.val = l ∨ j.val = 2 * l - l then j.val + 1
              else if j.val = l + 1 ∨ j.val = 2 * l + 1 - l then j.val - 1 else j.val) = j.val
            split_ifs <;> omega
          rw [hsl_j]; simp [hjl]
      unfold highCount at hg_cnt ⊢
      have hlast_mem : Fin.last l ∈
          Finset.univ.filter (fun j : Fin (l + 1) ↦ l + 1 ≤ (g (lowEmb l j)).val) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg_top⟩
      rw [hfilter_eq, Finset.card_erase_of_mem hlast_mem]; omega
    rw [show f = (g * sl) * sl⁻¹ * w⁻¹ by simp [g, mul_assoc]]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (ih (g * sl) hgsl_mem hcnt_drop)
      (Subgroup.inv_mem _ hsl_cl)) (Subgroup.inv_mem _ hw_cl)

/-- **Generation of `signedPermC`**: `signedPermC l` equals the subgroup generated by
`simpleSignedPermC l i` (`0 ≤ i ≤ l`). -/
theorem signedPermC_eq_closure_simple (l : ℕ) :
    signedPermC l = Subgroup.closure (Set.range (simpleSignedPermC l)) := by
  refine le_antisymm (fun f hf ↦ mem_closure_simpleSignedPermC_aux l (highCount l f) f hf rfl) ?_
  rw [Subgroup.closure_le]; rintro _ ⟨i, rfl⟩; exact simpleSignedPermC_mem l i

/-- Right-multiplication induction principle for `signedPermC l` along `simpleSignedPermC l i`. -/
@[elab_as_elim] theorem signedPermC_induction {l : ℕ} {P : Equiv.Perm (Fin (2 * l + 2)) → Prop}
    (h1 : P 1)
    (hmul : ∀ f ∈ signedPermC l, ∀ i : Fin (l + 1), P f → P (f * simpleSignedPermC l i))
    {f : Equiv.Perm (Fin (2 * l + 2))} (hf : f ∈ signedPermC l) : P f := by
  have hmcl : f ∈ Submonoid.closure (Set.range (simpleSignedPermC l)) := by
    let M : Subgroup (Equiv.Perm (Fin (2 * l + 2))) :=
      { carrier := Submonoid.closure (Set.range (simpleSignedPermC l))
        mul_mem' := Submonoid.mul_mem _, one_mem' := Submonoid.one_mem _
        inv_mem' := fun {g} hg ↦ by
          change g⁻¹ ∈ Submonoid.closure (Set.range (simpleSignedPermC l))
          induction hg using Submonoid.closure_induction with
          | mem x hx =>
            rcases hx with ⟨i, rfl⟩; rw [simpleSignedPermC_inv]
            exact Submonoid.subset_closure ⟨i, rfl⟩
          | one => simp
          | mul x y _ _ ihx ihy => rw [mul_inv_rev]; exact Submonoid.mul_mem _ ihy ihx }
    exact (show signedPermC l ≤ M by
      rw [signedPermC_eq_closure_simple, Subgroup.closure_le]
      rintro _ ⟨i, rfl⟩; exact Submonoid.subset_closure ⟨i, rfl⟩) hf
  have hstep : ∀ g ∈ Submonoid.closure (Set.range (simpleSignedPermC l)),
      g ∈ signedPermC l ∧ ∀ x ∈ signedPermC l, P x → P (x * g) := fun g hg ↦ by
    induction hg using Submonoid.closure_induction with
    | mem z hz =>
      rcases hz with ⟨i, rfl⟩; exact ⟨simpleSignedPermC_mem l i, fun x hx hPx ↦ hmul x hx i hPx⟩
    | one => exact ⟨one_mem _, fun x _ hPx ↦ by simpa using hPx⟩
    | mul z₁ z₂ _ _ ih₁ ih₂ =>
      exact ⟨mul_mem ih₁.1 ih₂.1, fun x hx hPx ↦
        mul_assoc x z₁ z₂ ▸ ih₂.2 (x * z₁) (mul_mem hx ih₁.1) (ih₁.2 x hx hPx)⟩
  simpa using (hstep f hmcl).2 1 (one_mem _) h1

/-! ### Section 4: Non-Vacuity Witnesses -/

/-- Explicit nontrivial element of `signedPermC 1` on `Fin 4`. -/
theorem exists_mem_signedPermC_ne_one : ∃ f : Equiv.Perm (Fin 4), f ∈ signedPermC 1 ∧ f ≠ 1 := by
  refine ⟨simpleSignedPermC 1 0, simpleSignedPermC_mem 1 0, fun h ↦ ?_⟩
  have h0 := congrArg (fun g : Equiv.Perm (Fin 4) ↦ (g 0).val) h
  simp [val_simpleSignedPermC_apply] at h0

/-- Explicit permutation on `Fin 4` outside `signedPermC 1`. -/
theorem exists_notMem_signedPermC : ∃ g : Equiv.Perm (Fin 4), g ∉ signedPermC 1 := by
  refine ⟨Equiv.swap 0 1, fun h ↦ ?_⟩
  have h0 := mem_signedPermC_iff_val.mp h 0
  have hv0 : ((Equiv.swap (0 : Fin 4) 1) 0).val = 1 := by decide
  have hv3 : ((Equiv.swap (0 : Fin 4) 1) 3).val = 3 := by decide
  change ((Equiv.swap (0 : Fin 4) 1) 0).val + ((Equiv.swap (0 : Fin 4) 1) 3).val = 3 at h0; omega

/-- Explicit nontrivial witnesses for `IsConsecutiveBlock` and `¬ IsConsecutiveBlock` on `Fin 4`. -/
theorem exists_isConsecutiveBlock_and_not :
    (∃ J : Finset (Fin 4), IsConsecutiveBlock J) ∧
    (∃ J : Finset (Fin 4), J.Nonempty ∧ ¬ IsConsecutiveBlock J) := by
  refine ⟨⟨consecutiveFinset 3 1 1, 1, 1, by omega, rfl⟩, ⟨{0, 2}, by simp, ?_⟩⟩
  rintro ⟨j, l, _, hJ⟩
  have h0 : (0 : Fin 4) ∈ consecutiveFinset 3 j l := hJ ▸ by simp
  have h2 : (2 : Fin 4) ∈ consecutiveFinset 3 j l := hJ ▸ by simp
  have h1_not : (1 : Fin 4) ∉ ({0, 2} : Finset (Fin 4)) := by decide
  rw [hJ] at h1_not
  simp only [mem_consecutiveFinset, Fin.val_zero, Fin.val_two, Fin.val_one] at h0 h2 h1_not; omega

/-- Explicit nontrivial witnesses for `IsWrapAroundBlock` and `¬ IsWrapAroundBlock` on `Fin 4`. -/
theorem exists_isWrapAroundBlock_and_not :
    (∃ J₀ : Finset (Fin 4), IsWrapAroundBlock J₀) ∧
    (∃ J₀ : Finset (Fin 4), J₀.Nonempty ∧ ¬ IsWrapAroundBlock J₀) := by
  refine ⟨⟨Finset.univ.filter (fun i : Fin 4 ↦ i.val ≤ 0 ∨ 3 ≤ i.val), 0, 3, by omega, by omega,
    rfl⟩, ⟨{1}, by simp, fun hwrap ↦ ?_⟩⟩
  have h0 := hwrap.zero_mem; simp at h0

end AffineWeyl
