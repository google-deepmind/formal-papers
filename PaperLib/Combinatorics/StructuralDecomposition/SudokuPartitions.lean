module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Canonical 3-Partitions and the $9 \times 9$ Sudoku Tensor Decomposition

This module constructs the structural bijection between valid $9 \times 9$ Sudoku block-partition
pairs $(R, C)$ and the canonical $280$-element space of unordered 3-partitions of `Fin 9`,
establishes the exact tensor contraction identity for the number of valid block-pairs, and proves
$S_9$-invariance and $S_3$-symmetry of the orthogonality matrix, stack multiplicity tensor, and
band weight tensor.

## Main declarations

* `Matrix.checkPow2`, `Matrix.forall_of_checkPow2`, `Matrix.sumPow2`, `Matrix.sum_fin_eq_sumPow2`
* `Matrix.IsBalanced3`, `Matrix.IsCanonPart3`, `Matrix.canonize3`, `Matrix.balanced3Equiv`
* `Matrix.partOfIdx`, `Matrix.idxOfPart`, `Matrix.canonPart3Equiv`, `Matrix.balanced3FinEquiv`
* `Matrix.IsSudokuBlockPair`, `Matrix.partOrtho`, `Matrix.orthoNat`, `Matrix.IsDisjointTriple`,
  `Matrix.stackMult`, `Matrix.bandWeight`, `Matrix.sudokuTensorSum`
* `Matrix.card_validBlockPair_eq_sudokuTensorSum`
* `Matrix.actPart`, `Matrix.actPartEquiv`, `Matrix.partOrtho_actPart`, `Matrix.stackMult_actPart`,
  `Matrix.bandWeight_actPart`
-/

@[expose] public section

namespace Matrix

section BalancedRangeCheck

/-- Balanced binary tree check of a boolean predicate `P` on `[lo, lo + 2 ^ d)`. Keeps kernel
recursion depth logarithmic (`d`) so finite verifications stay well within default limits. -/
def checkPow2 (P : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, lo => P lo
  | d + 1, lo => checkPow2 P d lo && checkPow2 P d (Nat.add lo (Nat.shiftLeft 1 d))

/-- Soundness of `Matrix.checkPow2`: if `checkPow2 P d lo = true`, then `P n = true` for every
`n` with `lo ≤ n < lo + 2 ^ d`. -/
lemma forall_of_checkPow2 {P : ℕ → Bool} {d lo : ℕ} (h : checkPow2 P d lo = true) :
    ∀ n, lo ≤ n → n < lo + 2 ^ d → P n = true := by
  induction d generalizing lo with
  | zero =>
    intro n hlo hhi
    have hEq : n = lo := by omega
    subst hEq
    exact h
  | succ d ih =>
    intro n hlo hhi
    simp only [checkPow2, Bool.and_eq_true, Nat.add_eq] at h
    have hsh : Nat.shiftLeft 1 d = 2 ^ d := by simp [Nat.shiftLeft_eq]
    rw [hsh] at h
    by_cases hlt : n < lo + 2 ^ d
    · exact ih h.1 n hlo hlt
    · have h2 : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
      exact ih h.2 n (by omega) (by omega)

/-- Soundness of `Matrix.checkPow2` on `Fin N` when `N ≤ 2 ^ d`. -/
lemma forall_fin_of_checkPow2 {N d : ℕ} {P : ℕ → Bool} (hNd : N ≤ 2 ^ d)
    (h : checkPow2 (fun n ↦ if n < N then P n else true) d 0 = true) (i : Fin N) :
    P i.val = true := by
  have hi := forall_of_checkPow2 h i.val (Nat.zero_le _) (Nat.lt_of_lt_of_le i.isLt (by omega))
  simpa [i.isLt] using hi

/-- Balanced binary tree sum of `f` on `[lo, lo + 2 ^ d)`. -/
def sumPow2 (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, lo => f lo
  | d + 1, lo => Nat.add (sumPow2 f d lo) (sumPow2 f d (Nat.add lo (Nat.shiftLeft 1 d)))

/-- `Matrix.sumPow2 f d lo` equals `∑ i ∈ Finset.Ico lo (lo + 2 ^ d), f i`. -/
lemma sumPow2_eq_sum_Ico (f : ℕ → ℕ) (d lo : ℕ) :
    sumPow2 f d lo = ∑ i ∈ Finset.Ico lo (lo + 2 ^ d), f i := by
  induction d generalizing lo with
  | zero =>
    simp [sumPow2]
  | succ d ih =>
    have hsh : Nat.shiftLeft 1 d = 2 ^ d := by simp [Nat.shiftLeft_eq]
    have h2 : lo + 2 ^ (d + 1) = lo + 2 ^ d + 2 ^ d := by ring
    simp only [sumPow2, Nat.add_eq, hsh, ih]
    rw [h2, ← Finset.Ico_union_Ico_eq_Ico (Nat.le_add_right lo (2 ^ d))
      (Nat.le_add_right (lo + 2 ^ d) (2 ^ d)),
      Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive _ _ _)]

/-- `Matrix.sumPow2` computes a `Fin N` sum whenever `N ≤ 2 ^ d`. -/
lemma sum_fin_eq_sumPow2 {N d : ℕ} (f : Fin N → ℕ) (hNd : N ≤ 2 ^ d) :
    (∑ i : Fin N, f i) =
      sumPow2 (fun n ↦ if h : n < N then f ⟨n, h⟩ else 0) d 0 := by
  rw [sumPow2_eq_sum_Ico, zero_add]
  have hsplit : Finset.Ico 0 (2 ^ d) = Finset.Ico 0 N ∪ Finset.Ico N (2 ^ d) :=
    (Finset.Ico_union_Ico_eq_Ico (Nat.zero_le N) hNd).symm
  rw [hsplit, Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive 0 N (2 ^ d))]
  have hzero : (∑ i ∈ Finset.Ico N (2 ^ d), if h : i < N then f ⟨i, h⟩ else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have hge : ¬ i < N := Nat.not_lt.mpr (Finset.mem_Ico.mp hi).1
    simp [hge]
  rw [hzero, add_zero, Nat.Ico_zero_eq_range,
    ← Fin.sum_univ_eq_sum_range (fun i ↦ if h : i < N then f ⟨i, h⟩ else 0) N]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [i.isLt]

end BalancedRangeCheck

section BalancedPartitions

/-- A coloring `f : Fin 9 → Fin 3` is balanced if every color appears on exactly $3$ elements. -/
def IsBalanced3 (f : Fin 9 → Fin 3) : Prop :=
  ∀ i : Fin 3, (Finset.univ.filter fun x : Fin 9 ↦ f x = i).card = 3

/-- `Matrix.IsBalanced3` is decidable. -/
instance decidableIsBalanced3 (f : Fin 9 → Fin 3) : Decidable (IsBalanced3 f) :=
  Fintype.decidableForallFintype

/-- A balanced 3-coloring `f : Fin 9 → Fin 3` is canonical if `f 0 = 0` and the smallest index
with nonzero color has color `1`. -/
def IsCanonPart3 (f : Fin 9 → Fin 3) : Prop :=
  IsBalanced3 f ∧ f 0 = 0 ∧ ∃ m : Fin 9, f m = 1 ∧ ∀ y : Fin 9, y < m → f y = 0

/-- `Matrix.IsCanonPart3` is decidable. -/
instance decidableIsCanonPart3 (f : Fin 9 → Fin 3) : Decidable (IsCanonPart3 f) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- Post-composing a balanced 3-coloring by a color permutation preserves `Matrix.IsBalanced3`. -/
lemma isBalanced3_comp_left {f : Fin 9 → Fin 3} (hf : IsBalanced3 f) (σ : Equiv.Perm (Fin 3)) :
    IsBalanced3 (σ ∘ f) := by
  intro i
  have heq : (Finset.univ.filter fun x : Fin 9 ↦ (σ ∘ f) x = i) =
      (Finset.univ.filter fun x : Fin 9 ↦ f x = σ.symm i) := by
    ext x
    simp [Equiv.eq_symm_apply]
  rw [heq]
  exact hf (σ.symm i)

/-- Pre-composing a balanced 3-coloring by a domain permutation preserves `Matrix.IsBalanced3`. -/
lemma isBalanced3_comp_right {f : Fin 9 → Fin 3} (hf : IsBalanced3 f) (g : Equiv.Perm (Fin 9)) :
    IsBalanced3 (f ∘ g) := by
  intro i
  have hcard : Fintype.card {x : Fin 9 // (f ∘ g) x = i} =
      Fintype.card {x : Fin 9 // f x = i} :=
    Fintype.card_congr (Equiv.subtypeEquiv g fun _ ↦ Iff.rfl)
  rw [← Fintype.card_subtype, hcard, Fintype.card_subtype]
  exact hf i

/-- If `(r, c) : Fin 9 → Fin 3 × Fin 3` is injective, then both `r` and `c` are balanced. -/
lemma isBalanced3_of_injective_prod {r c : Fin 9 → Fin 3}
    (h : Function.Injective fun x : Fin 9 ↦ (r x, c x)) :
    IsBalanced3 r ∧ IsBalanced3 c := by
  have hbij : Function.Bijective fun x : Fin 9 ↦ (r x, c x) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨h, by decide⟩
  let e : Fin 9 ≃ Fin 3 × Fin 3 := Equiv.ofBijective _ hbij
  constructor
  · intro i
    have hcard : Fintype.card {x : Fin 9 // r x = i} =
        Fintype.card {p : Fin 3 × Fin 3 // p.1 = i} :=
      Fintype.card_congr (Equiv.subtypeEquiv e fun _ ↦ Iff.rfl)
    have hr : Fintype.card {p : Fin 3 × Fin 3 // p.1 = i} = 3 := by
      let e' : Fin 3 ≃ {p : Fin 3 × Fin 3 // p.1 = i} :=
        { toFun := fun j ↦ ⟨(i, j), rfl⟩
          invFun := fun p ↦ p.val.2
          left_inv := fun _ ↦ rfl
          right_inv := fun ⟨⟨a, b⟩, hab⟩ ↦ Subtype.ext (Prod.ext hab.symm rfl) }
      simpa using (Fintype.card_congr e').symm
    rw [← Fintype.card_subtype, hcard, hr]
  · intro j
    have hcard : Fintype.card {x : Fin 9 // c x = j} =
        Fintype.card {p : Fin 3 × Fin 3 // p.2 = j} :=
      Fintype.card_congr (Equiv.subtypeEquiv e fun _ ↦ Iff.rfl)
    have hc : Fintype.card {p : Fin 3 × Fin 3 // p.2 = j} = 3 := by
      let e' : Fin 3 ≃ {p : Fin 3 × Fin 3 // p.2 = j} :=
        { toFun := fun i ↦ ⟨(i, j), rfl⟩
          invFun := fun p ↦ p.val.1
          left_inv := fun _ ↦ rfl
          right_inv := fun ⟨⟨a, b⟩, hab⟩ ↦ Subtype.ext (Prod.ext rfl hab.symm) }
      simpa using (Fintype.card_congr e').symm
    rw [← Fintype.card_subtype, hcard, hc]

/-- Smallest index `x : Fin 9` where `f x ≠ f 0`, or `0` if `f` is constant. -/
def firstDiffFromZero (f : Fin 9 → Fin 3) : Fin 9 :=
  if f 1 ≠ f 0 then 1
  else if f 2 ≠ f 0 then 2
  else if f 3 ≠ f 0 then 3
  else if f 4 ≠ f 0 then 4
  else if f 5 ≠ f 0 then 5
  else if f 6 ≠ f 0 then 6
  else if f 7 ≠ f 0 then 7
  else if f 8 ≠ f 0 then 8
  else 0

lemma firstDiffFromZero_spec {f : Fin 9 → Fin 3} (hf : IsBalanced3 f) :
    f (firstDiffFromZero f) ≠ f 0 ∧ ∀ y : Fin 9, y < firstDiffFromZero f → f y = f 0 := by
  have hex : ∃ x : Fin 9, f x ≠ f 0 := by
    by_contra hall
    push Not at hall
    have h9 : (Finset.univ.filter fun x : Fin 9 ↦ f x = f 0).card = 9 := by
      have : (Finset.univ.filter fun x : Fin 9 ↦ f x = f 0) = Finset.univ := by
        ext x; simp [hall x]
      rw [this]; decide
    have h3 := hf (f 0)
    omega
  unfold firstDiffFromZero
  split_ifs with h1 h2 h3 h4 h5 h6 h7 h8
  · exact ⟨h1, fun y hy ↦ by fin_cases y <;> simp_all⟩
  · exact ⟨h2, fun y hy ↦ by fin_cases y <;> simp_all⟩
  · exact ⟨h3, fun y hy ↦ by fin_cases y <;> simp_all⟩
  · exact ⟨h4, fun y hy ↦ by fin_cases y <;> simp_all⟩
  · exact ⟨h5, fun y hy ↦ by fin_cases y <;> simp_all⟩
  · exact ⟨h6, fun y hy ↦ by fin_cases y <;> simp_all⟩
  · exact ⟨h7, fun y hy ↦ by fin_cases y <;> simp_all⟩
  · exact ⟨h8, fun y hy ↦ by fin_cases y <;> simp_all⟩
  · exfalso
    obtain ⟨x, hx⟩ := hex
    fin_cases x <;> simp_all

/-- Unique third color in `Fin 3` distinct from `c₀` and `c₁`. -/
def thirdColor (c₀ c₁ : Fin 3) : Fin 3 :=
  if c₀ ≠ 0 ∧ c₁ ≠ 0 then 0 else if c₀ ≠ 1 ∧ c₁ ≠ 1 then 1 else 2

/-- Computable permutation of `Fin 3` determined by two distinct colors `c₀ ≠ c₁`, sending
`0 ↦ c₀`, `1 ↦ c₁`, and `2 ↦ thirdColor c₀ c₁`. -/
def permOfTwoColors (c₀ c₁ : Fin 3) (h : c₁ ≠ c₀) : Equiv.Perm (Fin 3) where
  toFun := fun i ↦ match i with | 0 => c₀ | 1 => c₁ | 2 => thirdColor c₀ c₁
  invFun := fun c ↦ if c = c₀ then 0 else if c = c₁ then 1 else 2
  left_inv := fun i ↦ by
    fin_cases c₀ <;> fin_cases c₁ <;> fin_cases i <;> simp_all [thirdColor]
  right_inv := fun c ↦ by
    fin_cases c₀ <;> fin_cases c₁ <;> fin_cases c <;> simp_all [thirdColor]

@[simp]
lemma permOfTwoColors_zero (c₀ c₁ : Fin 3) (h : c₁ ≠ c₀) :
    permOfTwoColors c₀ c₁ h 0 = c₀ :=
  rfl

@[simp]
lemma permOfTwoColors_one (c₀ c₁ : Fin 3) (h : c₁ ≠ c₀) :
    permOfTwoColors c₀ c₁ h 1 = c₁ :=
  rfl

@[simp]
lemma permOfTwoColors_two (c₀ c₁ : Fin 3) (h : c₁ ≠ c₀) :
    permOfTwoColors c₀ c₁ h 2 = thirdColor c₀ c₁ :=
  rfl

/-- Canonical color permutation associated to a balanced 3-coloring `f : Fin 9 → Fin 3`. -/
def canonColorPerm {f : Fin 9 → Fin 3} (hf : IsBalanced3 f) : Equiv.Perm (Fin 3) :=
  permOfTwoColors (f 0) (f (firstDiffFromZero f)) (firstDiffFromZero_spec hf).1

/-- Computable canonicalization of a 3-coloring `f : Fin 9 → Fin 3`. On balanced colorings, it
composes `f` with `(canonColorPerm hf).symm`. -/
def canonize3 (f : Fin 9 → Fin 3) : Fin 9 → Fin 3 :=
  let c₀ := f 0
  let c₁ := f (firstDiffFromZero f)
  if h : c₁ ≠ c₀ then
    (permOfTwoColors c₀ c₁ h).symm ∘ f
  else
    f

/-- On any balanced coloring `f`, `Matrix.canonize3 f` equals `(canonColorPerm hf).symm ∘ f`. -/
lemma canonize3_eq_symm_comp {f : Fin 9 → Fin 3} (hf : IsBalanced3 f) :
    canonize3 f = (canonColorPerm hf).symm ∘ f := by
  have hne := (firstDiffFromZero_spec hf).1
  simp [canonize3, canonColorPerm, hne]

/-- On any balanced coloring `f`, `Matrix.canonize3 f` is canonical. -/
lemma isCanonPart3_canonize3 {f : Fin 9 → Fin 3} (hf : IsBalanced3 f) :
    IsCanonPart3 (canonize3 f) := by
  rw [canonize3_eq_symm_comp hf]
  refine ⟨isBalanced3_comp_left hf _, ?_, firstDiffFromZero f, ?_, ?_⟩
  · change (canonColorPerm hf).symm (canonColorPerm hf 0) = 0
    exact (canonColorPerm hf).symm_apply_apply 0
  · change (canonColorPerm hf).symm (canonColorPerm hf 1) = 1
    exact (canonColorPerm hf).symm_apply_apply 1
  · intro y hy
    have hy0 := (firstDiffFromZero_spec hf).2 y hy
    change (canonColorPerm hf).symm (f y) = 0
    rw [hy0]
    exact (canonColorPerm hf).symm_apply_apply 0

/-- If `f` is already canonical, its canonical color permutation is `1`. -/
lemma canonColorPerm_eq_one_of_isCanonPart3 {f : Fin 9 → Fin 3} (hf : IsCanonPart3 f) :
    canonColorPerm hf.1 = 1 := by
  obtain ⟨hbal, h0, m, hm1, hlt⟩ := hf
  have hspec := firstDiffFromZero_spec hbal
  have hm_eq : firstDiffFromZero f = m := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h1 | h2
    · exact hspec.1 ((hlt _ h1).trans h0.symm)
    · have := hspec.2 m h2
      rw [hm1, h0] at this
      exact absurd this (by decide)
  ext x
  fin_cases x
  · simp [canonColorPerm, h0]
  · simp [canonColorPerm, hm_eq, hm1]
  · simp [canonColorPerm, h0, hm_eq, hm1, thirdColor]

/-- For any color permutation `σ` and canonical `f`, `canonColorPerm (σ ∘ f) = σ`. -/
lemma canonColorPerm_comp_isCanonPart3 (σ : Equiv.Perm (Fin 3)) {f : Fin 9 → Fin 3}
    (hf : IsCanonPart3 f) :
    canonColorPerm (isBalanced3_comp_left hf.1 σ) = σ := by
  obtain ⟨hbal, h0, m, hm1, hlt⟩ := hf
  have hspec := firstDiffFromZero_spec (isBalanced3_comp_left hbal σ)
  have hm_eq : firstDiffFromZero (σ ∘ f) = m := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h1 | h2
    · exact hspec.1 (congrArg σ ((hlt _ h1).trans h0.symm))
    · have := σ.injective (hspec.2 m h2)
      rw [hm1, h0] at this
      exact absurd this (by decide)
  have h01 : σ 0 ≠ σ 1 := fun h ↦ absurd (σ.injective h) (by decide)
  have h02 : σ 0 ≠ σ 2 := fun h ↦ absurd (σ.injective h) (by decide)
  have h12 : σ 1 ≠ σ 2 := fun h ↦ absurd (σ.injective h) (by decide)
  ext x
  fin_cases x
  · simp [canonColorPerm, h0]
  · simp [canonColorPerm, hm_eq, hm1]
  · simp only [canonColorPerm, Function.comp_apply, h0, hm_eq, hm1]
    change (thirdColor (σ 0) (σ 1)).val = (σ 2).val
    generalize hσ0 : σ 0 = a at h01 h02
    generalize hσ1 : σ 1 = b at h01 h12
    generalize hσ2 : σ 2 = c at h02 h12
    fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all [thirdColor]

/-- Explicit computable bijection between `Equiv.Perm (Fin 3) × {f // IsCanonPart3 f}` and
`{f // IsBalanced3 f}`. -/
def balanced3Equiv :
    Equiv.Perm (Fin 3) × {f : Fin 9 → Fin 3 // IsCanonPart3 f} ≃
      {f : Fin 9 → Fin 3 // IsBalanced3 f} where
  toFun p := ⟨p.1 ∘ p.2.val, isBalanced3_comp_left p.2.property.1 p.1⟩
  invFun f := (canonColorPerm f.property, ⟨canonize3 f.val, isCanonPart3_canonize3 f.property⟩)
  left_inv p := by
    rcases p with ⟨σ, ⟨f, hf⟩⟩
    have hperm := canonColorPerm_comp_isCanonPart3 σ hf
    refine Prod.ext hperm (Subtype.ext ?_)
    dsimp only
    rw [canonize3_eq_symm_comp (isBalanced3_comp_left hf.1 σ), hperm]
    ext x
    simp
  right_inv f := by
    refine Subtype.ext ?_
    dsimp only
    rw [canonize3_eq_symm_comp f.property]
    ext x
    simp

/-- The number of balanced 3-colorings of `Fin 9` is $1680 = \binom{9}{3}\binom{6}{3}$. -/
theorem card_balanced3 : Fintype.card {f : Fin 9 → Fin 3 // IsBalanced3 f} = 1680 := by
  classical
  let P3 : Finset (Fin 9) × Finset (Fin 9) → Prop :=
    fun p ↦ p.1.card = 3 ∧ p.2 ⊆ p.1ᶜ ∧ p.2.card = 3
  let e : {f : Fin 9 → Fin 3 // IsBalanced3 f} ≃
      {p : Finset (Fin 9) × Finset (Fin 9) // P3 p} :=
    { toFun := fun f ↦
        ⟨(Finset.univ.filter fun x ↦ f.val x = 0, Finset.univ.filter fun x ↦ f.val x = 1),
          ⟨f.property 0, Finset.subset_compl_iff_disjoint_left.mpr
            (Finset.disjoint_left.mpr fun x h0 h1 ↦ by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h0 h1
              rw [h0] at h1
              exact absurd h1 (by decide)),
            f.property 1⟩⟩
      invFun := fun p ↦
        ⟨fun x ↦ if x ∈ p.val.1 then 0 else if x ∈ p.val.2 then 1 else 2, by
          obtain ⟨h0, hsub, h1⟩ := p.property
          have hdisj : Disjoint p.val.1 p.val.2 :=
            Finset.subset_compl_iff_disjoint_left.mp hsub
          intro i
          fin_cases i
          · convert h0 using 2
            ext x
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            by_cases hx0 : x ∈ p.val.1 <;> by_cases hx1 : x ∈ p.val.2 <;> simp [hx0, hx1]
          · convert h1 using 2
            ext x
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            by_cases hx0 : x ∈ p.val.1
            · have hx1 : x ∉ p.val.2 := Finset.disjoint_left.mp hdisj hx0
              simp [hx0, hx1]
            · by_cases hx1 : x ∈ p.val.2 <;> simp [hx0, hx1]
          · have h2 : (Finset.univ.filter fun x : Fin 9 ↦
                (if x ∈ p.val.1 then (0 : Fin 3) else if x ∈ p.val.2 then 1 else 2) = 2) =
                (p.val.1 ∪ p.val.2)ᶜ := by
              ext x
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl,
                Finset.mem_union, not_or]
              by_cases hx0 : x ∈ p.val.1 <;> by_cases hx1 : x ∈ p.val.2 <;> simp [hx0, hx1]
            change (Finset.univ.filter fun x : Fin 9 ↦
              (if x ∈ p.val.1 then (0 : Fin 3) else if x ∈ p.val.2 then 1 else 2) = 2).card = 3
            rw [h2, Finset.card_compl, Finset.card_union_of_disjoint hdisj, h0, h1,
              Fintype.card_fin]⟩
      left_inv := fun ⟨f, _⟩ ↦ by
        refine Subtype.ext (funext fun x ↦ ?_)
        dsimp only
        generalize hfx : f x = c
        fin_cases c <;> simp [hfx]
      right_inv := fun ⟨⟨A, B⟩, ⟨_, hsub, _⟩⟩ ↦ by
        have hdisj : Disjoint A B := Finset.subset_compl_iff_disjoint_left.mp hsub
        refine Subtype.ext (Prod.ext ?_ ?_)
        · ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B <;> simp [hxA, hxB]
        · ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hxA : x ∈ A
          · have hxB : x ∉ B := Finset.disjoint_left.mp hdisj hxA
            simp [hxA, hxB]
          · by_cases hxB : x ∈ B <;> simp [hxA, hxB] }
  rw [Fintype.card_congr e, Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type]
  have hinner : ∀ A : Finset (Fin 9),
      (∑ B : Finset (Fin 9), if P3 (A, B) then 1 else 0) =
        if A.card = 3 then 20 else 0 := by
    intro A
    by_cases hA : A.card = 3
    · have hfilt : (Finset.univ.filter fun B : Finset (Fin 9) ↦ P3 (A, B)) =
          Aᶜ.powersetCard 3 := by
        ext B
        simp [P3, hA, Finset.mem_powersetCard]
      rw [← Finset.card_filter, hfilt, Finset.card_powersetCard, Finset.card_compl,
        Fintype.card_fin, hA]
      decide
    · simp [P3, hA]
  simp_rw [hinner]
  have hfiltA : (Finset.univ.filter fun A : Finset (Fin 9) ↦ A.card = 3) =
      (Finset.univ : Finset (Fin 9)).powersetCard 3 := by
    ext A
    simp [Finset.mem_powersetCard]
  have hsum : (∑ A : Finset (Fin 9), if A.card = 3 then 20 else 0) =
      (Finset.univ.filter fun A : Finset (Fin 9) ↦ A.card = 3).card * 20 := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
  rw [hsum, hfiltA, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  decide

/-- There are exactly $280$ canonical 3-partitions of `Fin 9`. -/
theorem card_canonPart3 : Fintype.card {f : Fin 9 → Fin 3 // IsCanonPart3 f} = 280 := by
  have h := Fintype.card_congr balanced3Equiv
  rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_fin, card_balanced3] at h
  have h3 : Nat.factorial 3 = 6 := by decide
  rw [h3] at h
  omega

end BalancedPartitions

section ExplicitEnumeration

/-- The 28 ordered pairs `(i, j)` with `0 ≤ i < j < 8`. -/
def pair28 : Fin 28 → Fin 8 × Fin 8 := fun idx ↦
  match idx.val with
  | 0 => (0, 1) | 1 => (0, 2) | 2 => (0, 3) | 3 => (0, 4)
  | 4 => (0, 5) | 5 => (0, 6) | 6 => (0, 7) | 7 => (1, 2)
  | 8 => (1, 3) | 9 => (1, 4) | 10 => (1, 5) | 11 => (1, 6)
  | 12 => (1, 7) | 13 => (2, 3) | 14 => (2, 4) | 15 => (2, 5)
  | 16 => (2, 6) | 17 => (2, 7) | 18 => (3, 4) | 19 => (3, 5)
  | 20 => (3, 6) | 21 => (3, 7) | 22 => (4, 5) | 23 => (4, 6)
  | 24 => (4, 7) | 25 => (5, 6) | 26 => (5, 7) | _ => (6, 7)

/-- The 10 ordered pairs `(i, j)` with `0 ≤ i < j < 5`. -/
def pair10 : Fin 10 → Fin 5 × Fin 5 := fun idx ↦
  match idx.val with
  | 0 => (0, 1) | 1 => (0, 2) | 2 => (0, 3) | 3 => (0, 4) | 4 => (1, 2)
  | 5 => (1, 3) | 6 => (1, 4) | 7 => (2, 3) | 8 => (2, 4) | _ => (3, 4)

/-- Lexicographic index of a pair `0 ≤ a < b < n`. -/
def pairIdx (n a b : ℕ) : ℕ :=
  a * (2 * n - 1 - a) / 2 + (b - a - 1)

/-- Canonical 3-partition `Fin 9 → Fin 3` indexed by `Fin 280` via `Fin 28 × Fin 10`. -/
def partOfIdx (idx : Fin 280) : Fin 9 → Fin 3 :=
  let p : Fin 28 := ⟨idx.val / 10, Nat.div_lt_of_lt_mul idx.isLt⟩
  let q : Fin 10 := ⟨idx.val % 10, Nat.mod_lt _ (by decide)⟩
  let ab := pair28 p
  let a1 : ℕ := ab.1.val + 1
  let b1 : ℕ := ab.2.val + 1
  let cd := pair10 q
  let c1 : ℕ := cd.1.val + 1
  let d1 : ℕ := cd.2.val + 1
  fun x ↦
    if x.val = 0 ∨ x.val = a1 ∨ x.val = b1 then 0
    else
      let r := x.val - 1 - (if a1 < x.val then 1 else 0) - (if b1 < x.val then 1 else 0)
      if r = 0 ∨ r = c1 ∨ r = d1 then 1 else 2

/-- Computable inverse mapping a canonical 3-coloring `f : Fin 9 → Fin 3` to its `Fin 280` index. -/
def idxOfPart (f : Fin 9 → Fin 3) : Fin 280 :=
  let s0 := (List.finRange 8).filter fun i ↦ f ⟨i.val + 1, by omega⟩ == 0
  let a := (s0.getD 0 0).val
  let b := (s0.getD 1 1).val
  let p := pairIdx 8 a b
  let rem := (List.finRange 8).filter fun i ↦ f ⟨i.val + 1, by omega⟩ != 0
  let s1 := (List.finRange 5).filter fun j ↦
    let v := (rem.getD (j.val + 1) 0).val
    if h : v + 1 < 9 then f ⟨v + 1, h⟩ == 1 else false
  let c := (s1.getD 0 0).val
  let d := (s1.getD 1 1).val
  let q := pairIdx 5 c d
  let n := p * 10 + q
  if h : n < 280 then ⟨n, h⟩ else 0

private def countColor (f : Fin 9 → Fin 3) (c : Fin 3) : ℕ :=
  (if f 0 == c then 1 else 0) + (if f 1 == c then 1 else 0) + (if f 2 == c then 1 else 0) +
  (if f 3 == c then 1 else 0) + (if f 4 == c then 1 else 0) + (if f 5 == c then 1 else 0) +
  (if f 6 == c then 1 else 0) + (if f 7 == c then 1 else 0) + (if f 8 == c then 1 else 0)

private lemma countColor_eq_card (f : Fin 9 → Fin 3) (c : Fin 3) :
    countColor f c = (Finset.univ.filter fun x : Fin 9 ↦ f x = c).card := by
  rw [Finset.card_filter]
  have h9 : (Finset.univ : Finset (Fin 9)) = {0, 1, 2, 3, 4, 5, 6, 7, 8} := by decide
  rw [h9]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Fin.reduceEq, or_self, not_false_eq_true, countColor, beq_iff_eq]
  omega

private def isCanonPart3Bool (f : Fin 9 → Fin 3) : Bool :=
  (countColor f 0 == 3) && (countColor f 1 == 3) && (countColor f 2 == 3) &&
  (f 0 == 0) && (f (firstDiffFromZero f) == 1)

private lemma isCanonPart3_of_bool {f : Fin 9 → Fin 3} (h : isCanonPart3Bool f = true) :
    IsCanonPart3 f := by
  simp only [isCanonPart3Bool, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hc0, hc1⟩, hc2⟩, h0⟩, hm1⟩ := h
  have hbal : IsBalanced3 f := fun i ↦ by
    rw [← countColor_eq_card]
    fin_cases i
    · exact hc0
    · exact hc1
    · exact hc2
  refine ⟨hbal, h0, firstDiffFromZero f, hm1, fun y hy ↦ ?_⟩
  exact ((firstDiffFromZero_spec hbal).2 y hy).trans h0

/-- Every `Matrix.partOfIdx i` is a canonical 3-partition of `Fin 9`. -/
theorem isCanonPart3_partOfIdx (i : Fin 280) : IsCanonPart3 (partOfIdx i) := by
  have hcheck : checkPow2
      (fun n ↦ if h : n < 280 then isCanonPart3Bool (partOfIdx ⟨n, h⟩) else true) 9 0 =
      true := by
    decide
  have hi := forall_of_checkPow2 hcheck i.val (Nat.zero_le _)
    (Nat.lt_of_lt_of_le i.isLt (by decide))
  exact isCanonPart3_of_bool (by simpa [i.isLt] using hi)

/-- `Matrix.idxOfPart` is a left inverse to `Matrix.partOfIdx` on `Fin 280`. -/
@[simp]
theorem idxOfPart_partOfIdx (i : Fin 280) : idxOfPart (partOfIdx i) = i := by
  have hcheck : checkPow2
      (fun n ↦ if h : n < 280 then (idxOfPart (partOfIdx ⟨n, h⟩)).val == n else true) 9 0 =
      true := by
    decide
  have hi := forall_of_checkPow2 hcheck i.val (Nat.zero_le _)
    (Nat.lt_of_lt_of_le i.isLt (by decide))
  have hval : (idxOfPart (partOfIdx i)).val = i.val := by
    simpa [i.isLt, beq_iff_eq] using hi
  exact Fin.ext hval

/-- `Matrix.partOfIdx` is injective. -/
lemma injective_partOfIdx : Function.Injective partOfIdx := fun i j h ↦ by
  have := congrArg idxOfPart h
  rwa [idxOfPart_partOfIdx, idxOfPart_partOfIdx] at this

private lemma bijective_partOfIdx_subtype :
    Function.Bijective (fun i : Fin 280 ↦ (⟨partOfIdx i, isCanonPart3_partOfIdx i⟩ :
      {f : Fin 9 → Fin 3 // IsCanonPart3 f})) :=
  (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨fun _ _ h ↦ injective_partOfIdx (congrArg Subtype.val h), by
      rw [Fintype.card_fin, card_canonPart3]⟩

/-- `Matrix.partOfIdx` is also a right inverse to `Matrix.idxOfPart` on canonical 3-partitions. -/
@[simp]
theorem partOfIdx_idxOfPart {f : Fin 9 → Fin 3} (hf : IsCanonPart3 f) :
    partOfIdx (idxOfPart f) = f := by
  obtain ⟨i, hi⟩ := bijective_partOfIdx_subtype.2 ⟨f, hf⟩
  have hfi : partOfIdx i = f := congrArg Subtype.val hi
  rw [← hfi, idxOfPart_partOfIdx]

/-- Computable bijection `Fin 280 ≃ {f // IsCanonPart3 f}`. -/
def canonPart3Equiv : Fin 280 ≃ {f : Fin 9 → Fin 3 // IsCanonPart3 f} where
  toFun i := ⟨partOfIdx i, isCanonPart3_partOfIdx i⟩
  invFun f := idxOfPart f.val
  left_inv i := idxOfPart_partOfIdx i
  right_inv f := Subtype.ext (partOfIdx_idxOfPart f.property)

@[simp]
lemma canonPart3Equiv_apply_val (i : Fin 280) :
    (canonPart3Equiv i).val = partOfIdx i :=
  rfl

/-- Explicit computable bijection `Equiv.Perm (Fin 3) × Fin 280 ≃ {f // IsBalanced3 f}`. -/
def balanced3FinEquiv :
    Equiv.Perm (Fin 3) × Fin 280 ≃ {f : Fin 9 → Fin 3 // IsBalanced3 f} :=
  (Equiv.prodCongr (Equiv.refl _) canonPart3Equiv).trans balanced3Equiv

@[simp]
lemma balanced3FinEquiv_apply_val (p : Equiv.Perm (Fin 3) × Fin 280) :
    (balanced3FinEquiv p).val = p.1 ∘ partOfIdx p.2 :=
  rfl

end ExplicitEnumeration

section TensorContraction

/-- A pair `(R, C)` of $3 \times 3$ arrays of 3-colorings of `Fin 9` is a valid Sudoku block-pair
if every block `(k, l)` has injective `(R k l, C k l)`, every band `k` assigns distinct row colors
per symbol across blocks, and every stack `l` assigns distinct column colors per symbol across
bands. -/
def IsSudokuBlockPair (R C : Fin 3 → Fin 3 → Fin 9 → Fin 3) : Prop :=
  (∀ k l, Function.Injective fun x : Fin 9 ↦ (R k l x, C k l x)) ∧
    (∀ k x, Function.Injective fun l : Fin 3 ↦ R k l x) ∧
    (∀ l x, Function.Injective fun k : Fin 3 ↦ C k l x)

/-- `Matrix.IsSudokuBlockPair` is decidable. -/
instance decidableIsSudokuBlockPair (R C : Fin 3 → Fin 3 → Fin 9 → Fin 3) :
    Decidable (IsSudokuBlockPair R C) :=
  decidable_of_iff
    ((∀ k l x y, (R k l x, C k l x) = (R k l y, C k l y) → x = y) ∧
      (∀ k x l₁ l₂, R k l₁ x = R k l₂ x → l₁ = l₂) ∧
      (∀ l x k₁ k₂, C k₁ l x = C k₂ l x → k₁ = k₂))
    Iff.rfl

/-- Boolean orthogonality predicate on canonical 3-partitions `p, q : Fin 280`. -/
def partOrtho (p q : Fin 280) : Bool :=
  decide (Function.Injective fun x : Fin 9 ↦ (partOfIdx p x, partOfIdx q x))

/-- Indicator `0/1` value of orthogonality between canonical 3-partitions `p` and `q`. -/
def orthoNat (p q : Fin 280) : ℕ :=
  if partOrtho p q then 1 else 0

lemma partOrtho_eq_true_iff (p q : Fin 280) :
    partOrtho p q = true ↔ Function.Injective fun x : Fin 9 ↦ (partOfIdx p x, partOfIdx q x) := by
  simp [partOrtho]

lemma partOrtho_symm (p q : Fin 280) : partOrtho p q = partOrtho q p := by
  rw [Bool.eq_iff_iff, partOrtho_eq_true_iff, partOrtho_eq_true_iff]
  constructor <;> intro h x y hxy <;> exact h (Prod.ext (Prod.mk.inj hxy).2 (Prod.mk.inj hxy).1)

lemma orthoNat_symm (p q : Fin 280) : orthoNat p q = orthoNat q p := by
  simp [orthoNat, partOrtho_symm]

lemma injective_prod_comp_perm_iff (σ τ : Equiv.Perm (Fin 3)) (p q : Fin 280) :
    (Function.Injective fun x : Fin 9 ↦ ((σ ∘ partOfIdx p) x, (τ ∘ partOfIdx q) x)) ↔
      partOrtho p q = true := by
  rw [partOrtho_eq_true_iff]
  constructor
  · intro h x y hxy
    exact h (Prod.ext (congrArg σ (Prod.mk.inj hxy).1) (congrArg τ (Prod.mk.inj hxy).2))
  · intro h x y hxy
    exact h (Prod.ext (σ.injective (Prod.mk.inj hxy).1) (τ.injective (Prod.mk.inj hxy).2))

/-- Three colorings `f₀, f₁, f₂ : Fin 9 → Fin 3` form a disjoint triple if their values at every
`x : Fin 9` are pairwise distinct. -/
def IsDisjointTriple (f₀ f₁ f₂ : Fin 9 → Fin 3) : Prop :=
  ∀ x : Fin 9, f₀ x ≠ f₁ x ∧ f₀ x ≠ f₂ x ∧ f₁ x ≠ f₂ x

/-- `Matrix.IsDisjointTriple` is decidable. -/
instance decidableIsDisjointTriple (f₀ f₁ f₂ : Fin 9 → Fin 3) :
    Decidable (IsDisjointTriple f₀ f₁ f₂) :=
  Fintype.decidableForallFintype

lemma isDisjointTriple_iff_injective (f : Fin 3 → Fin 9 → Fin 3) :
    (∀ x : Fin 9, Function.Injective fun i : Fin 3 ↦ f i x) ↔
      IsDisjointTriple (f 0) (f 1) (f 2) := by
  constructor
  · intro h x
    exact ⟨fun h01 ↦ absurd (h x h01) (by decide),
      fun h02 ↦ absurd (h x h02) (by decide),
      fun h12 ↦ absurd (h x h12) (by decide)⟩
  · intro h x i j hij
    obtain ⟨h01, h02, h12⟩ := h x
    fin_cases i <;> fin_cases j <;> simp_all [Ne.symm]

/-- Stack/band multiplicity `stackMult p₀ p₁ p₂`: number of triples of `Fin 3` color permutations
making `(σ₀ ∘ p₀, σ₁ ∘ p₁, σ₂ ∘ p₂)` pairwise distinct at every `x : Fin 9`. -/
def stackMult (p₀ p₁ p₂ : Fin 280) : ℕ :=
  (Finset.univ.filter fun σ : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3) ↦
    IsDisjointTriple (σ.1 ∘ partOfIdx p₀) (σ.2.1 ∘ partOfIdx p₁) (σ.2.2 ∘ partOfIdx p₂)).card

/-- Number of valid bands whose three blocks have canonical column-partitions `(p₀, p₁, p₂)`. -/
def bandWeight (p₀ p₁ p₂ : Fin 280) : ℕ :=
  ∑ q₀ : Fin 280, ∑ q₁ : Fin 280, ∑ q₂ : Fin 280,
    stackMult q₀ q₁ q₂ * orthoNat q₀ p₀ * orthoNat q₁ p₁ * orthoNat q₂ p₂

/-- Total Sudoku tensor contraction over three stacks of canonical 3-partitions. -/
def sudokuTensorSum : ℕ :=
  ∑ a₀ : Fin 280, ∑ x₀ : Fin 280, ∑ y₀ : Fin 280,
    ∑ a₁ : Fin 280, ∑ x₁ : Fin 280, ∑ y₁ : Fin 280,
      ∑ a₂ : Fin 280, ∑ x₂ : Fin 280, ∑ y₂ : Fin 280,
        stackMult a₀ x₀ y₀ * stackMult a₁ x₁ y₁ * stackMult a₂ x₂ y₂ *
          bandWeight a₀ a₁ a₂ * bandWeight x₀ x₁ x₂ * bandWeight y₀ y₁ y₂

private lemma card_permTriple_disjoint (p : Fin 3 → Fin 280) :
    Fintype.card {σ : Fin 3 → Equiv.Perm (Fin 3) //
      ∀ x : Fin 9, Function.Injective fun i : Fin 3 ↦ (σ i ∘ partOfIdx (p i)) x} =
      stackMult (p 0) (p 1) (p 2) := by
  let e : (Fin 3 → Equiv.Perm (Fin 3)) ≃
      Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3) :=
    { toFun := fun σ ↦ (σ 0, σ 1, σ 2)
      invFun := fun t i ↦ match i with | 0 => t.1 | 1 => t.2.1 | 2 => t.2.2
      left_inv := fun σ ↦ funext fun i ↦ by fin_cases i <;> rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  have hcongr := Fintype.card_congr
    (Equiv.subtypeEquiv e
      (p := fun σ : Fin 3 → Equiv.Perm (Fin 3) ↦
        ∀ x : Fin 9, Function.Injective fun i : Fin 3 ↦ (σ i ∘ partOfIdx (p i)) x)
      (q := fun t : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3) ↦
        IsDisjointTriple (t.1 ∘ partOfIdx (p 0)) (t.2.1 ∘ partOfIdx (p 1))
          (t.2.2 ∘ partOfIdx (p 2)))
      fun σ ↦ isDisjointTriple_iff_injective (fun i ↦ σ i ∘ partOfIdx (p i)))
  rw [hcongr, Fintype.card_subtype]
  rfl

private def ValidBlockCarrier
    (qp : (Fin 3 → Fin 3 → Fin 280) × (Fin 3 → Fin 3 → Fin 280))
    (st : (Fin 3 → Fin 3 → Equiv.Perm (Fin 3)) × (Fin 3 → Fin 3 → Equiv.Perm (Fin 3))) : Prop :=
  (∀ k l, partOrtho (qp.1 k l) (qp.2 k l) = true) ∧
    (∀ k x, Function.Injective fun l : Fin 3 ↦ (st.1 k l ∘ partOfIdx (qp.1 k l)) x) ∧
    (∀ l x, Function.Injective fun k : Fin 3 ↦ (st.2 k l ∘ partOfIdx (qp.2 k l)) x)

private lemma card_validBlockCarrier_fiber
    (qp : (Fin 3 → Fin 3 → Fin 280) × (Fin 3 → Fin 3 → Fin 280))
    [Fintype
      {st : (Fin 3 → Fin 3 → Equiv.Perm (Fin 3)) × (Fin 3 → Fin 3 → Equiv.Perm (Fin 3)) //
        ValidBlockCarrier qp st}] :
    Fintype.card
      {st : (Fin 3 → Fin 3 → Equiv.Perm (Fin 3)) × (Fin 3 → Fin 3 → Equiv.Perm (Fin 3)) //
        ValidBlockCarrier qp st} =
    (∏ k : Fin 3, stackMult (qp.1 k 0) (qp.1 k 1) (qp.1 k 2)) *
      (∏ l : Fin 3, stackMult (qp.2 0 l) (qp.2 1 l) (qp.2 2 l)) *
      (∏ k : Fin 3, ∏ l : Fin 3, orthoNat (qp.1 k l) (qp.2 k l)) := by
  classical
  rcases qp with ⟨Q, P⟩
  by_cases hortho : ∀ k l, partOrtho (Q k l) (P k l) = true
  · have hprod1 : (∏ k : Fin 3, ∏ l : Fin 3, orthoNat (Q k l) (P k l)) = 1 := by
      apply Finset.prod_eq_one
      intro k _
      apply Finset.prod_eq_one
      intro l _
      simp [orthoNat, hortho k l]
    rw [hprod1, mul_one]
    let eST : {st : (Fin 3 → Fin 3 → Equiv.Perm (Fin 3)) ×
          (Fin 3 → Fin 3 → Equiv.Perm (Fin 3)) // ValidBlockCarrier (Q, P) st} ≃
        ((k : Fin 3) → {σ : Fin 3 → Equiv.Perm (Fin 3) //
          ∀ x : Fin 9, Function.Injective fun l : Fin 3 ↦ (σ l ∘ partOfIdx (Q k l)) x}) ×
        ((l : Fin 3) → {τ : Fin 3 → Equiv.Perm (Fin 3) //
          ∀ x : Fin 9, Function.Injective fun k : Fin 3 ↦ (τ k ∘ partOfIdx (P k l)) x}) :=
      { toFun := fun ⟨⟨σ, τ⟩, h⟩ ↦
          (fun k ↦ ⟨fun l ↦ σ k l, h.2.1 k⟩, fun l ↦ ⟨fun k ↦ τ k l, h.2.2 l⟩)
        invFun := fun p ↦
          ⟨(fun k l ↦ (p.1 k).val l, fun k l ↦ (p.2 l).val k),
            ⟨hortho, fun k ↦ (p.1 k).property, fun l ↦ (p.2 l).property⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Fintype.card_congr eST, Fintype.card_prod, Fintype.card_pi, Fintype.card_pi]
    refine congrArg₂ (· * ·) ?_ ?_
    · exact Finset.prod_congr rfl fun k _ ↦ card_permTriple_disjoint (fun l ↦ Q k l)
    · exact Finset.prod_congr rfl fun l _ ↦ card_permTriple_disjoint (fun k ↦ P k l)
  · push Not at hortho
    obtain ⟨k₀, l₀, hkl⟩ := hortho
    have hzero : ∏ k : Fin 3, ∏ l : Fin 3, orthoNat (Q k l) (P k l) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ k₀) ?_
      refine Finset.prod_eq_zero (Finset.mem_univ l₀) ?_
      simp [orthoNat, hkl]
    rw [hzero, mul_zero]
    have hempty : IsEmpty {st : (Fin 3 → Fin 3 → Equiv.Perm (Fin 3)) ×
        (Fin 3 → Fin 3 → Equiv.Perm (Fin 3)) // ValidBlockCarrier (Q, P) st} :=
      ⟨fun ⟨_, h⟩ ↦ hkl (h.1 k₀ l₀)⟩
    exact Fintype.card_eq_zero

private lemma sum_validBlockCarrier_Q (P : Fin 3 → Fin 3 → Fin 280) :
    (∑ Q : Fin 3 → Fin 3 → Fin 280,
      (∏ k : Fin 3, stackMult (Q k 0) (Q k 1) (Q k 2)) *
        (∏ l : Fin 3, stackMult (P 0 l) (P 1 l) (P 2 l)) *
        (∏ k : Fin 3, ∏ l : Fin 3, orthoNat (Q k l) (P k l))) =
    (∏ l : Fin 3, stackMult (P 0 l) (P 1 l) (P 2 l)) *
      (∏ k : Fin 3, bandWeight (P k 0) (P k 1) (P k 2)) := by
  have hrearr : ∀ Q : Fin 3 → Fin 3 → Fin 280,
      (∏ k : Fin 3, stackMult (Q k 0) (Q k 1) (Q k 2)) *
        (∏ l : Fin 3, stackMult (P 0 l) (P 1 l) (P 2 l)) *
        (∏ k : Fin 3, ∏ l : Fin 3, orthoNat (Q k l) (P k l)) =
      (∏ l : Fin 3, stackMult (P 0 l) (P 1 l) (P 2 l)) *
        (∏ k : Fin 3, stackMult (Q k 0) (Q k 1) (Q k 2) *
          (∏ l : Fin 3, orthoNat (Q k l) (P k l))) := fun Q ↦ by
    rw [Finset.prod_mul_distrib]
    ring
  rw [Finset.sum_congr rfl fun Q _ ↦ hrearr Q, ← Finset.mul_sum]
  refine congrArg ((∏ l : Fin 3, stackMult (P 0 l) (P 1 l) (P 2 l)) * ·) ?_
  rw [← Fintype.prod_sum (fun k (q : Fin 3 → Fin 280) ↦
    stackMult (q 0) (q 1) (q 2) * ∏ l : Fin 3, orthoNat (q l) (P k l))]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  let e3 : (Fin 3 → Fin 280) ≃ Fin 280 × Fin 280 × Fin 280 :=
    { toFun := fun q ↦ (q 0, q 1, q 2)
      invFun := fun t l ↦ match l with | 0 => t.1 | 1 => t.2.1 | 2 => t.2.2
      left_inv := fun q ↦ funext fun l ↦ by fin_cases l <;> rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  rw [Fintype.sum_equiv e3 _ (fun t ↦
      stackMult t.1 t.2.1 t.2.2 * orthoNat t.1 (P k 0) * orthoNat t.2.1 (P k 1) *
        orthoNat t.2.2 (P k 2)) (fun q ↦ by
    simp only [e3, Equiv.coe_fn_mk, Fin.prod_univ_three]
    ring)]
  simp only [bandWeight, Fintype.sum_prod_type]

/-- Exact tensor contraction identity: the number of valid $9 \times 9$ Sudoku block-pairs equals
`Matrix.sudokuTensorSum`. -/
theorem card_validBlockPair_eq_sudokuTensorSum :
    Fintype.card
      {p : (Fin 3 → Fin 3 → Fin 9 → Fin 3) × (Fin 3 → Fin 3 → Fin 9 → Fin 3) //
        IsSudokuBlockPair p.1 p.2} = sudokuTensorSum := by
  classical
  let Carrier :=
    ((Fin 3 → Fin 3 → Fin 280) × (Fin 3 → Fin 3 → Fin 280)) ×
    ((Fin 3 → Fin 3 → Equiv.Perm (Fin 3)) × (Fin 3 → Fin 3 → Equiv.Perm (Fin 3)))
  let e : {p : (Fin 3 → Fin 3 → Fin 9 → Fin 3) × (Fin 3 → Fin 3 → Fin 9 → Fin 3) //
      IsSudokuBlockPair p.1 p.2} ≃ {c : Carrier // ValidBlockCarrier c.1 c.2} :=
    { toFun := fun ⟨⟨R, C⟩, hRC⟩ ↦
        let pairR := fun k l ↦ balanced3FinEquiv.symm
          ⟨R k l, (isBalanced3_of_injective_prod (hRC.1 k l)).1⟩
        let pairC := fun k l ↦ balanced3FinEquiv.symm
          ⟨C k l, (isBalanced3_of_injective_prod (hRC.1 k l)).2⟩
        let Q := fun k l ↦ (pairR k l).2
        let P := fun k l ↦ (pairC k l).2
        let σ := fun k l ↦ (pairR k l).1
        let τ := fun k l ↦ (pairC k l).1
        have hR : ∀ k l, σ k l ∘ partOfIdx (Q k l) = R k l := fun k l ↦ by
          have h := congrArg Subtype.val (balanced3FinEquiv.apply_symm_apply
            ⟨R k l, (isBalanced3_of_injective_prod (hRC.1 k l)).1⟩)
          rwa [balanced3FinEquiv_apply_val] at h
        have hC : ∀ k l, τ k l ∘ partOfIdx (P k l) = C k l := fun k l ↦ by
          have h := congrArg Subtype.val (balanced3FinEquiv.apply_symm_apply
            ⟨C k l, (isBalanced3_of_injective_prod (hRC.1 k l)).2⟩)
          rwa [balanced3FinEquiv_apply_val] at h
        ⟨((Q, P), (σ, τ)),
          ⟨fun k l ↦ (injective_prod_comp_perm_iff (σ k l) (τ k l) (Q k l) (P k l)).mp (by
              have h1 := hRC.1 k l
              simpa only [hR k l, hC k l] using h1),
            fun k x l₁ l₂ hl ↦ hRC.2.1 k x (by
              have h1 := congrFun (hR k l₁) x
              have h2 := congrFun (hR k l₂) x
              exact h1.symm.trans (hl.trans h2)),
            fun l x k₁ k₂ hk ↦ hRC.2.2 l x (by
              have h1 := congrFun (hC k₁ l) x
              have h2 := congrFun (hC k₂ l) x
              exact h1.symm.trans (hk.trans h2))⟩⟩
      invFun := fun ⟨⟨⟨Q, P⟩, ⟨σ, τ⟩⟩, hV⟩ ↦
        ⟨(fun k l ↦ σ k l ∘ partOfIdx (Q k l), fun k l ↦ τ k l ∘ partOfIdx (P k l)),
          ⟨fun k l ↦ (injective_prod_comp_perm_iff (σ k l) (τ k l) (Q k l) (P k l)).mpr (hV.1 k l),
            hV.2.1, hV.2.2⟩⟩
      left_inv := fun ⟨⟨R, C⟩, hRC⟩ ↦ by
        refine Subtype.ext (Prod.ext (funext fun k ↦ funext fun l ↦ ?_)
          (funext fun k ↦ funext fun l ↦ ?_))
        · have h := congrArg Subtype.val (balanced3FinEquiv.apply_symm_apply
            ⟨R k l, (isBalanced3_of_injective_prod (hRC.1 k l)).1⟩)
          rwa [balanced3FinEquiv_apply_val] at h
        · have h := congrArg Subtype.val (balanced3FinEquiv.apply_symm_apply
            ⟨C k l, (isBalanced3_of_injective_prod (hRC.1 k l)).2⟩)
          rwa [balanced3FinEquiv_apply_val] at h
      right_inv := fun ⟨⟨⟨Q, P⟩, ⟨σ, τ⟩⟩, _⟩ ↦ by
        have hQ : ∀ k l, balanced3FinEquiv.symm
            ⟨σ k l ∘ partOfIdx (Q k l), isBalanced3_comp_left (isCanonPart3_partOfIdx (Q k l)).1
              (σ k l)⟩ = (σ k l, Q k l) := fun k l ↦
          balanced3FinEquiv.symm_apply_apply (σ k l, Q k l)
        have hP : ∀ k l, balanced3FinEquiv.symm
            ⟨τ k l ∘ partOfIdx (P k l), isBalanced3_comp_left (isCanonPart3_partOfIdx (P k l)).1
              (τ k l)⟩ = (τ k l, P k l) := fun k l ↦
          balanced3FinEquiv.symm_apply_apply (τ k l, P k l)
        refine Subtype.ext (Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)) <;>
          (ext k l; simp [hQ, hP]) }
  rw [Fintype.card_congr e, Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type]
  have hstep1 : ∀ qp : (Fin 3 → Fin 3 → Fin 280) × (Fin 3 → Fin 3 → Fin 280),
      (∑ st : (Fin 3 → Fin 3 → Equiv.Perm (Fin 3)) × (Fin 3 → Fin 3 → Equiv.Perm (Fin 3)),
          if ValidBlockCarrier qp st then 1 else 0) =
      (∏ k : Fin 3, stackMult (qp.1 k 0) (qp.1 k 1) (qp.1 k 2)) *
        (∏ l : Fin 3, stackMult (qp.2 0 l) (qp.2 1 l) (qp.2 2 l)) *
        (∏ k : Fin 3, ∏ l : Fin 3, orthoNat (qp.1 k l) (qp.2 k l)) := fun qp ↦ by
    rw [← Finset.card_filter, ← Fintype.card_subtype]
    exact card_validBlockCarrier_fiber qp
  rw [Finset.sum_congr rfl fun qp _ ↦ hstep1 qp, Fintype.sum_prod_type_right]
  rw [Finset.sum_congr rfl fun P _ ↦ sum_validBlockCarrier_Q P]
  let e9 : (Fin 3 → Fin 3 → Fin 280) ≃
      (Fin 280 × Fin 280 × Fin 280) × (Fin 280 × Fin 280 × Fin 280) ×
      (Fin 280 × Fin 280 × Fin 280) :=
    { toFun := fun P ↦ ((P 0 0, P 1 0, P 2 0), (P 0 1, P 1 1, P 2 1), (P 0 2, P 1 2, P 2 2))
      invFun := fun t k l ↦ match k, l with
        | 0, 0 => t.1.1 | 1, 0 => t.1.2.1 | 2, 0 => t.1.2.2
        | 0, 1 => t.2.1.1 | 1, 1 => t.2.1.2.1 | 2, 1 => t.2.1.2.2
        | 0, 2 => t.2.2.1 | 1, 2 => t.2.2.2.1 | 2, 2 => t.2.2.2.2
      left_inv := fun P ↦ funext fun k ↦ funext fun l ↦ by fin_cases k <;> fin_cases l <;> rfl
      right_inv := fun ⟨⟨_, _, _⟩, ⟨_, _, _⟩, ⟨_, _, _⟩⟩ ↦ rfl }
  rw [Fintype.sum_equiv e9 _ (fun t ↦
      stackMult t.1.1 t.1.2.1 t.1.2.2 * stackMult t.2.1.1 t.2.1.2.1 t.2.1.2.2 *
        stackMult t.2.2.1 t.2.2.2.1 t.2.2.2.2 *
        bandWeight t.1.1 t.2.1.1 t.2.2.1 *
        bandWeight t.1.2.1 t.2.1.2.1 t.2.2.2.1 *
        bandWeight t.1.2.2 t.2.1.2.2 t.2.2.2.2) (fun P ↦ by
    simp only [e9, Equiv.coe_fn_mk, Fin.prod_univ_three]
    ring)]
  simp only [sudokuTensorSum, Fintype.sum_prod_type]

end TensorContraction

section Symmetries

/-- Left action of a symbol permutation `g : Equiv.Perm (Fin 9)` on canonical 3-partitions
`Fin 280`, sending `p` to the canonicalization of `partOfIdx p ∘ g.symm`. -/
def actPart (g : Equiv.Perm (Fin 9)) (p : Fin 280) : Fin 280 :=
  idxOfPart (canonize3 (partOfIdx p ∘ g.symm))

/-- `partOfIdx (actPart g p)` differs from `partOfIdx p ∘ g.symm` by a unique color permutation. -/
lemma partOfIdx_actPart_exists (g : Equiv.Perm (Fin 9)) (p : Fin 280) :
    ∃ σ : Equiv.Perm (Fin 3), partOfIdx (actPart g p) = σ ∘ partOfIdx p ∘ g.symm := by
  have hbal := isBalanced3_comp_right (isCanonPart3_partOfIdx p).1 g.symm
  refine ⟨(canonColorPerm hbal).symm, ?_⟩
  unfold actPart
  rw [partOfIdx_idxOfPart (isCanonPart3_canonize3 hbal), canonize3_eq_symm_comp hbal]

/-- `canonize3` is invariant under post-composition by any color permutation `σ : Perm (Fin 3)`. -/
lemma canonize3_comp_perm (σ : Equiv.Perm (Fin 3)) {f : Fin 9 → Fin 3} (hf : IsBalanced3 f) :
    canonize3 (σ ∘ f) = canonize3 f := by
  let g := canonize3 f
  have hg : IsCanonPart3 g := isCanonPart3_canonize3 hf
  have hfg : f = canonColorPerm hf ∘ g := by
    ext x
    simp [g, canonize3_eq_symm_comp hf]
  have hsf : σ ∘ f = (σ * canonColorPerm hf) ∘ g := by
    funext x
    simp only [Function.comp_apply, Equiv.Perm.mul_apply]
    exact congrArg σ (congrFun hfg x)
  have hbal' := isBalanced3_comp_left hf σ
  have hcp : canonColorPerm hbal' = σ * canonColorPerm hf := by
    have h1 := canonColorPerm_comp_isCanonPart3 (σ * canonColorPerm hf) hg
    have h2 : ∀ (f₁ f₂ : Fin 9 → Fin 3) (h₁ : IsBalanced3 f₁) (h₂ : IsBalanced3 f₂),
        f₁ = f₂ → canonColorPerm h₁ = canonColorPerm h₂ := by
      rintro _ _ _ _ rfl; rfl
    exact (h2 _ _ hbal' (isBalanced3_comp_left hg.1 (σ * canonColorPerm hf)) hsf).trans h1
  rw [canonize3_eq_symm_comp hbal', hcp, hsf]
  funext x
  change ((σ * canonColorPerm hf).symm ((σ * canonColorPerm hf) (g x))) = g x
  exact (σ * canonColorPerm hf).symm_apply_apply (g x)

@[simp]
lemma actPart_one (p : Fin 280) : actPart 1 p = p := by
  have hcanon := isCanonPart3_partOfIdx p
  have hbal := hcanon.1
  unfold actPart
  change idxOfPart (canonize3 (partOfIdx p)) = p
  rw [canonize3_eq_symm_comp hbal, canonColorPerm_eq_one_of_isCanonPart3 hcanon]
  change idxOfPart (partOfIdx p) = p
  exact idxOfPart_partOfIdx p

lemma actPart_mul (g₁ g₂ : Equiv.Perm (Fin 9)) (p : Fin 280) :
    actPart (g₁ * g₂) p = actPart g₁ (actPart g₂ p) := by
  obtain ⟨σ, hσ⟩ := partOfIdx_actPart_exists g₂ p
  have hbal := isBalanced3_comp_right (isCanonPart3_partOfIdx p).1 (g₁ * g₂).symm
  unfold actPart
  have hcomp : partOfIdx (idxOfPart (canonize3 (partOfIdx p ∘ g₂.symm))) ∘ g₁.symm =
      σ ∘ (partOfIdx p ∘ (g₁ * g₂).symm) := by
    change partOfIdx (actPart g₂ p) ∘ g₁.symm = _
    rw [hσ]
    ext x
    simp [Equiv.Perm.mul_def]
  rw [hcomp, canonize3_comp_perm σ hbal]

/-- Permutation of `Fin 280` induced by `g : Equiv.Perm (Fin 9)`. -/
def actPartEquiv (g : Equiv.Perm (Fin 9)) : Equiv.Perm (Fin 280) where
  toFun := actPart g
  invFun := actPart g⁻¹
  left_inv p := by rw [← actPart_mul, inv_mul_cancel, actPart_one]
  right_inv p := by rw [← actPart_mul, mul_inv_cancel, actPart_one]

/-- Evaluation of `Matrix.actPartEquiv g` at `p`. -/
@[simp]
lemma actPartEquiv_apply (g : Equiv.Perm (Fin 9)) (p : Fin 280) :
    actPartEquiv g p = actPart g p :=
  rfl

/-- Evaluation of `(Matrix.actPartEquiv g).symm` at `p`. -/
@[simp]
lemma actPartEquiv_symm_apply (g : Equiv.Perm (Fin 9)) (p : Fin 280) :
    (actPartEquiv g).symm p = actPart g⁻¹ p := by
  rw [Equiv.symm_apply_eq, actPartEquiv_apply, ← actPart_mul, mul_inv_cancel, actPart_one]

/-- Orthogonality of canonical 3-partitions is $S_9$-invariant. -/
lemma partOrtho_actPart (g : Equiv.Perm (Fin 9)) (p q : Fin 280) :
    partOrtho (actPart g p) (actPart g q) = partOrtho p q := by
  obtain ⟨σ, hσ⟩ := partOfIdx_actPart_exists g p
  obtain ⟨τ, hτ⟩ := partOfIdx_actPart_exists g q
  rw [Bool.eq_iff_iff, partOrtho_eq_true_iff, partOrtho_eq_true_iff, hσ, hτ]
  constructor
  · intro h x y hxy
    have h1 : (σ ∘ partOfIdx p ∘ g.symm) (g x) = (σ ∘ partOfIdx p ∘ g.symm) (g y) := by
      simp only [Function.comp_apply, Equiv.symm_apply_apply]
      exact congrArg σ (Prod.mk.inj hxy).1
    have h2 : (τ ∘ partOfIdx q ∘ g.symm) (g x) = (τ ∘ partOfIdx q ∘ g.symm) (g y) := by
      simp only [Function.comp_apply, Equiv.symm_apply_apply]
      exact congrArg τ (Prod.mk.inj hxy).2
    exact g.injective (h (Prod.ext h1 h2))
  · intro h x y hxy
    have hxy' : (partOfIdx p (g.symm x), partOfIdx q (g.symm x)) =
        (partOfIdx p (g.symm y), partOfIdx q (g.symm y)) :=
      Prod.ext (σ.injective (Prod.mk.inj hxy).1) (τ.injective (Prod.mk.inj hxy).2)
    exact g.symm.injective (h hxy')

lemma orthoNat_actPart (g : Equiv.Perm (Fin 9)) (p q : Fin 280) :
    orthoNat (actPart g p) (actPart g q) = orthoNat p q := by
  simp [orthoNat, partOrtho_actPart]

/-- `Matrix.stackMult` is $S_9$-invariant. -/
lemma stackMult_actPart (g : Equiv.Perm (Fin 9)) (p₀ p₁ p₂ : Fin 280) :
    stackMult (actPart g p₀) (actPart g p₁) (actPart g p₂) = stackMult p₀ p₁ p₂ := by
  obtain ⟨τ₀, hτ₀⟩ := partOfIdx_actPart_exists g p₀
  obtain ⟨τ₁, hτ₁⟩ := partOfIdx_actPart_exists g p₁
  obtain ⟨τ₂, hτ₂⟩ := partOfIdx_actPart_exists g p₂
  unfold stackMult
  let e : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3) ≃
      Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3) :=
    { toFun := fun t ↦ (t.1 * τ₀, t.2.1 * τ₁, t.2.2 * τ₂)
      invFun := fun t ↦ (t.1 * τ₀⁻¹, t.2.1 * τ₁⁻¹, t.2.2 * τ₂⁻¹)
      left_inv := fun ⟨a, b, c⟩ ↦ by simp
      right_inv := fun ⟨a, b, c⟩ ↦ by simp }
  rw [← Fintype.card_subtype, ← Fintype.card_subtype]
  refine Fintype.card_congr (Equiv.subtypeEquiv e fun ⟨σ₀, σ₁, σ₂⟩ ↦ ?_)
  simp only [e, Equiv.coe_fn_mk, hτ₀, hτ₁, hτ₂, IsDisjointTriple, Function.comp_apply,
    Equiv.Perm.mul_apply]
  constructor
  · intro h x
    simpa only [Equiv.symm_apply_apply] using h (g x)
  · intro h x
    exact h (g.symm x)

/-- `Matrix.stackMult` is invariant under swapping the first two arguments. -/
lemma stackMult_swap01 (p₀ p₁ p₂ : Fin 280) :
    stackMult p₁ p₀ p₂ = stackMult p₀ p₁ p₂ := by
  unfold stackMult
  let e : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3) ≃
      Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3) :=
    { toFun := fun t ↦ (t.2.1, t.1, t.2.2)
      invFun := fun t ↦ (t.2.1, t.1, t.2.2)
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  rw [← Fintype.card_subtype, ← Fintype.card_subtype]
  refine Fintype.card_congr (Equiv.subtypeEquiv e fun ⟨σ₀, σ₁, σ₂⟩ ↦ ?_)
  simp only [e, Equiv.coe_fn_mk, IsDisjointTriple]
  constructor <;> intro h x <;> obtain ⟨h1, h2, h3⟩ := h x <;>
    exact ⟨h1.symm, h3, h2⟩

/-- `Matrix.stackMult` is invariant under swapping the last two arguments. -/
lemma stackMult_swap12 (p₀ p₁ p₂ : Fin 280) :
    stackMult p₀ p₂ p₁ = stackMult p₀ p₁ p₂ := by
  unfold stackMult
  let e : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3) ≃
      Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3) :=
    { toFun := fun t ↦ (t.1, t.2.2, t.2.1)
      invFun := fun t ↦ (t.1, t.2.2, t.2.1)
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  rw [← Fintype.card_subtype, ← Fintype.card_subtype]
  refine Fintype.card_congr (Equiv.subtypeEquiv e fun ⟨σ₀, σ₁, σ₂⟩ ↦ ?_)
  simp only [e, Equiv.coe_fn_mk, IsDisjointTriple]
  constructor <;> intro h x <;> obtain ⟨h1, h2, h3⟩ := h x <;>
    exact ⟨h2, h1, h3.symm⟩

/-- `Matrix.bandWeight` is $S_9$-invariant. -/
lemma bandWeight_actPart (g : Equiv.Perm (Fin 9)) (p₀ p₁ p₂ : Fin 280) :
    bandWeight (actPart g p₀) (actPart g p₁) (actPart g p₂) = bandWeight p₀ p₁ p₂ := by
  unfold bandWeight
  refine Fintype.sum_equiv (actPartEquiv g).symm _ _ fun q₀ ↦ ?_
  refine Fintype.sum_equiv (actPartEquiv g).symm _ _ fun q₁ ↦ ?_
  refine Fintype.sum_equiv (actPartEquiv g).symm _ _ fun q₂ ↦ ?_
  simp only [actPartEquiv_symm_apply]
  have hs := stackMult_actPart g⁻¹ q₀ q₁ q₂
  have ho0 := orthoNat_actPart g⁻¹ q₀ (actPart g p₀)
  have ho1 := orthoNat_actPart g⁻¹ q₁ (actPart g p₁)
  have ho2 := orthoNat_actPart g⁻¹ q₂ (actPart g p₂)
  rw [← actPart_mul, inv_mul_cancel, actPart_one] at ho0 ho1 ho2
  rw [hs, ho0, ho1, ho2]

/-- `Matrix.bandWeight` is invariant under swapping the first two arguments. -/
lemma bandWeight_swap01 (p₀ p₁ p₂ : Fin 280) :
    bandWeight p₁ p₀ p₂ = bandWeight p₀ p₁ p₂ := by
  unfold bandWeight
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q₀ _ ↦ Finset.sum_congr rfl fun q₁ _ ↦
    Finset.sum_congr rfl fun q₂ _ ↦ ?_
  rw [stackMult_swap01]
  ring

/-- `Matrix.bandWeight` is invariant under swapping the last two arguments. -/
lemma bandWeight_swap12 (p₀ p₁ p₂ : Fin 280) :
    bandWeight p₀ p₂ p₁ = bandWeight p₀ p₁ p₂ := by
  unfold bandWeight
  refine Finset.sum_congr rfl fun q₀ _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q₁ _ ↦ Finset.sum_congr rfl fun q₂ _ ↦ ?_
  rw [stackMult_swap12]
  ring

/-- Unfolding lemma for `Matrix.orthoNat`. -/
lemma orthoNat_def (p q : Fin 280) :
    orthoNat p q = if partOrtho p q then 1 else 0 :=
  rfl

/-- Unfolding lemma for `Matrix.IsSudokuBlockPair`. -/
lemma isSudokuBlockPair_iff (R C : Fin 3 → Fin 3 → Fin 9 → Fin 3) :
    IsSudokuBlockPair R C ↔
      (∀ k l, Function.Injective fun x : Fin 9 ↦ (R k l x, C k l x)) ∧
        (∀ k x, Function.Injective fun l : Fin 3 ↦ R k l x) ∧
        (∀ l x, Function.Injective fun k : Fin 3 ↦ C k l x) :=
  Iff.rfl

/-- Unfolding lemma for `Matrix.IsDisjointTriple`. -/
lemma isDisjointTriple_iff (f₀ f₁ f₂ : Fin 9 → Fin 3) :
    IsDisjointTriple f₀ f₁ f₂ ↔ ∀ x : Fin 9, f₀ x ≠ f₁ x ∧ f₀ x ≠ f₂ x ∧ f₁ x ≠ f₂ x :=
  Iff.rfl

/-- Unfolding lemma for `Matrix.stackMult`. -/
lemma stackMult_def (p₀ p₁ p₂ : Fin 280) :
    stackMult p₀ p₁ p₂ =
      (Finset.univ.filter fun t : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3) ↦
        IsDisjointTriple (t.1 ∘ partOfIdx p₀) (t.2.1 ∘ partOfIdx p₁)
          (t.2.2 ∘ partOfIdx p₂)).card :=
  rfl

/-- Unfolding lemma for `Matrix.bandWeight`. -/
lemma bandWeight_def (p₀ p₁ p₂ : Fin 280) :
    bandWeight p₀ p₁ p₂ =
      ∑ q₀ : Fin 280, ∑ q₁ : Fin 280, ∑ q₂ : Fin 280,
        stackMult q₀ q₁ q₂ * orthoNat q₀ p₀ * orthoNat q₁ p₁ * orthoNat q₂ p₂ :=
  rfl

/-- Unfolding lemma for `Matrix.sudokuTensorSum`. -/
lemma sudokuTensorSum_def :
    sudokuTensorSum =
      ∑ p00 : Fin 280, ∑ p10 : Fin 280, ∑ p20 : Fin 280,
      ∑ p01 : Fin 280, ∑ p11 : Fin 280, ∑ p21 : Fin 280,
      ∑ p02 : Fin 280, ∑ p12 : Fin 280, ∑ p22 : Fin 280,
        stackMult p00 p10 p20 * stackMult p01 p11 p21 * stackMult p02 p12 p22 *
          bandWeight p00 p01 p02 * bandWeight p10 p11 p12 * bandWeight p20 p21 p22 :=
  rfl

/-- Unfolding lemma for `Matrix.actPart`. -/
lemma actPart_def (g : Equiv.Perm (Fin 9)) (p : Fin 280) :
    actPart g p = idxOfPart (canonize3 (partOfIdx p ∘ g.symm)) :=
  rfl

/-- `Matrix.partOrtho` is symmetric. -/
lemma partOrtho_comm (p q : Fin 280) : partOrtho p q = partOrtho q p := by
  rw [Bool.eq_iff_iff, partOrtho_eq_true_iff, partOrtho_eq_true_iff]
  constructor <;> intro h x y hxy <;> exact h (Prod.ext (Prod.mk.inj hxy).2 (Prod.mk.inj hxy).1)

end Symmetries

end Matrix
