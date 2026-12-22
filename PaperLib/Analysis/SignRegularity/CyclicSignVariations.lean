module

public import PaperLib.Analysis.SignRegularity.SignVariations
public import Mathlib.LinearAlgebra.Matrix.Circulant
public import Mathlib.Logic.Equiv.Fin.Rotate

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.Data.Fin.Basic
import TauCeti.Data.List.Rotate

/-!
# Cyclic Sign Variations and Cyclic Forward Differences

Cyclic weak and strong sign variations `S_c⁻(v)` (`Matrix.cyclicWeakSignChanges`) and `S_c⁺(v)`
(`Matrix.cyclicStrongSignChanges`), the cyclic back-shift matrix `Q_n`
(`Matrix.cyclicBackShiftMatrix`), the cyclic forward difference operator `Δ_c`
(`Matrix.cyclicForwardDiff`), symmetry invariances, zero-count bounds, and alternating index-tuple
characterizations `two_le_cyclicWeakSignChanges_iff` and `four_le_cyclicWeakSignChanges_iff`.

## Main declarations

* Cyclic shift and difference operators: `Matrix.cyclicBackShiftMatrix`,
  `Matrix.cyclicBackShiftMatrix_apply`, `Matrix.cyclicBackShiftMatrix_eq_circulant`,
  `Matrix.cyclicBackShiftMatrix_mulVec`, `Matrix.cyclicBackShiftMatrix_pow_mulVec`,
  `Matrix.cyclicBackShiftMatrix_pow_eq_one`, `Matrix.mulVec_cyclicBackShiftMatrix_comm_circulant`,
  `Matrix.cyclicForwardDiff`, `Matrix.cyclicForwardDiff_apply`, `Matrix.sum_cyclicForwardDiff`,
  `Matrix.cyclicForwardDiff_comp_finRotate_pow`, `Matrix.cyclicForwardDiff_circulant_mulVec`.
* Cyclic weak sign variations: `Matrix.cyclicWeakSignChanges`,
  `Matrix.cyclicWeakSignChanges_zero`, `Matrix.cyclicWeakSignChanges_eq_of_ne_zero`,
  `Matrix.even_cyclicWeakSignChanges`, `Matrix.cyclicWeakSignChanges_comp_finRotate_pow`,
  `Matrix.cyclicWeakSignChanges_le_two_of_le_three`,
  `Matrix.cyclicWeakSignChanges_cyclicBackShiftMatrix`,
  `Matrix.cyclicWeakSignChanges_smul_of_ne_zero`, `Matrix.cyclicWeakSignChanges_neg`.
* Cyclic strong sign variations and alternating criteria: `Matrix.cyclicStrongSignChanges`,
  `Matrix.exists_isSignCompletion_cyclicStrongSignChanges`,
  `Matrix.cyclicWeakSignChanges_le_cyclicStrongSignChanges`,
  `Matrix.even_cyclicStrongSignChanges`, `Matrix.cyclicStrongSignChanges_le_two_mul_div_two`,
  `Matrix.cyclicStrongSignChanges_zero`, `Matrix.ne_zero_of_cyclicStrongSignChanges_le_two`,
  `Matrix.cyclicStrongSignChanges_le_two_of_le_three`,
  `Matrix.cyclicStrongSignChanges_comp_finRotate_pow`,
  `Matrix.cyclicStrongSignChanges_eq_weakSignChanges_of_forall_ne_zero`,
  `Matrix.cyclicStrongSignChanges_eq_strongSignChanges_snoc_of_ne_zero`,
  `Matrix.cyclicStrongSignChanges_eq_sup_filter_ne_zero`,
  `Matrix.card_zero_le_cyclicStrongSignChanges`,
  `Matrix.cyclicStrongSignChanges_cyclicBackShiftMatrix`,
  `Matrix.cyclicStrongSignChanges_smul_of_ne_zero`, `Matrix.cyclicStrongSignChanges_neg`,
  `Matrix.two_le_cyclicWeakSignChanges_iff`, `Matrix.cyclicWeakSignChanges_eq_zero_iff`,
  `Matrix.four_le_cyclicWeakSignChanges_iff`.

## References

* Kang Tong, Christian Grussler, Michelle S. Chong, *Self-sustained oscillations in
  discrete-time relay feedback systems*, arXiv:2504.05941 (2025) (source licensed under CC0
  1.0).
-/

public section

open scoped Matrix BigOperators

namespace Matrix

/-! ### 1. Cyclic Back-Shift Matrix and Cyclic Forward Difference -/

section ShiftAndDiff

/-- The `n × n` cyclic back-shift matrix `Q_n` with `(i, j)`-th entry `1` if `finRotate n j = i`
and `0` otherwise. For `n ≥ 2`, `Q_n` has `[0, 1]` on row `0` and `[I_{n-1}, 0]` below. -/
@[expose] def cyclicBackShiftMatrix (n : ℕ) (R : Type*) [Zero R] [One R] :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ if finRotate n j = i then 1 else 0

theorem cyclicBackShiftMatrix_def (n : ℕ) (R : Type*) [Zero R] [One R] :
    cyclicBackShiftMatrix n R = Matrix.of fun i j ↦ if finRotate n j = i then 1 else 0 := rfl

@[simp]
theorem cyclicBackShiftMatrix_apply (n : ℕ) (R : Type*) [Zero R] [One R] (i j : Fin n) :
    cyclicBackShiftMatrix n R i j = if finRotate n j = i then 1 else 0 := rfl

/-- Over `[NeZero n]`, `cyclicBackShiftMatrix n R` is the circulant matrix of `Pi.single 1 1`. -/
theorem cyclicBackShiftMatrix_eq_circulant (n : ℕ) [NeZero n] (R : Type*) [Zero R] [One R] :
    cyclicBackShiftMatrix n R = Matrix.circulant (Pi.single (1 : Fin n) 1) := by
  ext i j
  rw [cyclicBackShiftMatrix_apply, circulant_apply, finRotate_apply]
  by_cases h : j + 1 = i
  · have hij : i - j = 1 := by rw [← h, add_sub_cancel_left]
    simp [h, hij]
  · have hij : i - j ≠ 1 := fun h1 ↦ h (by rw [← h1, add_sub_cancel])
    simp [h, hij]

/-- Multiplying `v` by `cyclicBackShiftMatrix n R` shifts indices backwards by one cyclic step. -/
@[simp]
theorem cyclicBackShiftMatrix_mulVec {n : ℕ} {R : Type*} [NonAssocSemiring R] (v : Fin n → R)
    (i : Fin n) :
    (cyclicBackShiftMatrix n R *ᵥ v) i = v ((finRotate n).symm i) := by
  rw [mulVec, dotProduct, Finset.sum_eq_single ((finRotate n).symm i)]
  · rw [cyclicBackShiftMatrix_apply, Equiv.apply_symm_apply]
    split_ifs <;> simp_all
  · intro j _ hj
    have hne : finRotate n j ≠ i := fun h ↦ hj ((finRotate n).eq_symm_apply.mpr h)
    rw [cyclicBackShiftMatrix_apply]
    split_ifs with h
    · exact absurd h hne
    · rw [zero_mul]
  · intro hi
    exact absurd (Finset.mem_univ _) hi

/-- Iterating `cyclicBackShiftMatrix n R` shifts indices backwards by `k` cyclic steps. -/
theorem cyclicBackShiftMatrix_pow_mulVec {n : ℕ} {R : Type*} [Semiring R] (k : ℕ) (v : Fin n → R)
    (i : Fin n) :
    ((cyclicBackShiftMatrix n R ^ k) *ᵥ v) i = v (((finRotate n ^ k).symm) i) := by
  induction k generalizing v i with
  | zero => simp [Equiv.Perm.one_def]
  | succ k ih =>
    rw [pow_succ, ← Matrix.mulVec_mulVec, ih, cyclicBackShiftMatrix_mulVec]
    have hpow : (finRotate n ^ (k + 1)).symm i = (finRotate n).symm ((finRotate n ^ k).symm i) := by
      simp [pow_succ, Equiv.Perm.mul_def]
    rw [hpow]

/-- The `n`-th power of `cyclicBackShiftMatrix n R` is the identity matrix. -/
theorem cyclicBackShiftMatrix_pow_eq_one (n : ℕ) (R : Type*) [Semiring R] :
    cyclicBackShiftMatrix n R ^ n = 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · ext i; exact i.elim0
  · ext i j
    have hbasis : ((cyclicBackShiftMatrix n R ^ n) *ᵥ (Pi.single j (1 : R) : Fin n → R)) i =
        (Pi.single j (1 : R) : Fin n → R) i := by
      rw [cyclicBackShiftMatrix_pow_mulVec]
      have hpow : finRotate n ^ n = 1 := by
        ext x
        simp [Fin.coe_finRotate_pow, Nat.mod_eq_of_lt x.isLt]
      rw [hpow, Equiv.Perm.one_def, Equiv.refl_symm, Equiv.refl_apply]
    rw [Matrix.mulVec_single] at hbasis
    simp only [Pi.smul_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, mul_one,
      Matrix.col_apply, Pi.single_apply] at hbasis
    simpa only [Matrix.one_apply] using hbasis

/-- `cyclicBackShiftMatrix n R` commutes with multiplication by any circulant matrix over a
commutative semiring. -/
theorem mulVec_cyclicBackShiftMatrix_comm_circulant {n : ℕ} {R : Type*} [CommSemiring R]
    (a v : Fin n → R) :
    cyclicBackShiftMatrix n R *ᵥ (Matrix.circulant a *ᵥ v) =
      Matrix.circulant a *ᵥ (cyclicBackShiftMatrix n R *ᵥ v) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · ext i; exact i.elim0
  · have : NeZero n := ⟨Nat.ne_of_gt hn⟩
    rw [cyclicBackShiftMatrix_eq_circulant, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.Fin.circulant_mul_comm]

/-- The cyclic forward difference operator `(Δ_c v)_i = v (finRotate n i) - v i`. -/
@[expose] def cyclicForwardDiff {n : ℕ} {R : Type*} [Sub R] (v : Fin n → R) : Fin n → R :=
  fun i ↦ v (finRotate n i) - v i

theorem cyclicForwardDiff_def {n : ℕ} {R : Type*} [Sub R] (v : Fin n → R) :
    cyclicForwardDiff v = fun i ↦ v (finRotate n i) - v i := rfl

@[simp]
theorem cyclicForwardDiff_apply {n : ℕ} {R : Type*} [Sub R] (v : Fin n → R) (i : Fin n) :
    cyclicForwardDiff v i = v (finRotate n i) - v i := rfl

section CyclicForwardDiffAlgebra
variable {n : ℕ} {R : Type*}

@[simp]
theorem cyclicForwardDiff_zero [AddGroup R] :
    cyclicForwardDiff (0 : Fin n → R) = 0 := by
  ext i; simp

theorem cyclicForwardDiff_neg [AddCommGroup R] (v : Fin n → R) :
    cyclicForwardDiff (-v) = -cyclicForwardDiff v := by
  ext i; simp [sub_eq_add_neg]; abel

theorem cyclicForwardDiff_add [AddCommGroup R] (v w : Fin n → R) :
    cyclicForwardDiff (v + w) = cyclicForwardDiff v + cyclicForwardDiff w := by
  ext i; simp; abel

theorem cyclicForwardDiff_sub [AddCommGroup R] (v w : Fin n → R) :
    cyclicForwardDiff (v - w) = cyclicForwardDiff v - cyclicForwardDiff w := by
  ext i; simp; abel

theorem cyclicForwardDiff_smul [Ring R] (c : R) (v : Fin n → R) :
    cyclicForwardDiff (c • v) = c • cyclicForwardDiff v := by
  ext i; simp [mul_sub]

/-- The cyclic forward differences of any vector sum to zero. -/
theorem sum_cyclicForwardDiff [AddCommGroup R] (v : Fin n → R) :
    ∑ i : Fin n, cyclicForwardDiff v i = 0 := by
  simp only [cyclicForwardDiff_apply, Finset.sum_sub_distrib]
  rw [Fintype.sum_equiv (finRotate n) (fun i ↦ v (finRotate n i)) (fun i ↦ v i) (fun _ ↦ rfl),
    sub_self]

/-- Cyclic forward difference commutes with cyclic rotation. -/
theorem cyclicForwardDiff_comp_finRotate_pow [Sub R] (v : Fin n → R) (k : ℕ) :
    cyclicForwardDiff (v ∘ ⇑(finRotate n ^ k)) = cyclicForwardDiff v ∘ ⇑(finRotate n ^ k) := by
  ext i
  simp only [cyclicForwardDiff_apply, Function.comp_apply]
  have hcomm : (finRotate n ^ k) (finRotate n i) = finRotate n ((finRotate n ^ k) i) := by
    have : (finRotate n ^ k) * finRotate n = finRotate n * (finRotate n ^ k) :=
      Commute.pow_self (finRotate n) k
    exact DFunLike.congr_fun this i
  rw [hcomm]

/-- Cyclic forward difference commutes with multiplication by a circulant matrix. -/
theorem cyclicForwardDiff_circulant_mulVec [CommRing R] (a w : Fin n → R) :
    cyclicForwardDiff (Matrix.circulant a *ᵥ w) = Matrix.circulant a *ᵥ cyclicForwardDiff w ∧
      cyclicForwardDiff (Matrix.circulant a *ᵥ w) =
        Matrix.circulant (cyclicForwardDiff a) *ᵥ w := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · constructor <;> (ext i; exact i.elim0)
  · have : NeZero n := ⟨Nat.ne_of_gt hn⟩
    have h1 : cyclicForwardDiff (Matrix.circulant a *ᵥ w) =
        Matrix.circulant a *ᵥ cyclicForwardDiff w := by
      ext i
      simp only [cyclicForwardDiff_apply, mulVec, dotProduct, circulant_apply, finRotate_apply]
      rw [← Finset.sum_sub_distrib]
      have hsplit : ∑ j : Fin n, (a (i + 1 - j) * w j - a (i - j) * w j) =
          (∑ j : Fin n, a (i + 1 - j) * w j) - ∑ j : Fin n, a (i - j) * w j :=
        Finset.sum_sub_distrib _ _
      rw [hsplit]
      have hreidx : ∑ j : Fin n, a (i + 1 - j) * w j = ∑ j : Fin n, a (i - j) * w (j + 1) := by
        refine (Fintype.sum_equiv (Equiv.addRight (1 : Fin n)) _ _ fun j ↦ ?_).symm
        simp only [Equiv.coe_addRight]
        have hij : i + 1 - (j + 1) = i - j := by abel
        rw [hij]
      rw [hreidx, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_sub]
    have h2 : Matrix.circulant a *ᵥ cyclicForwardDiff w =
        Matrix.circulant (cyclicForwardDiff a) *ᵥ w := by
      ext i
      simp only [mulVec, dotProduct, circulant_apply, cyclicForwardDiff_apply, finRotate_apply]
      simp_rw [mul_sub, sub_mul, Finset.sum_sub_distrib]
      have hreidx : ∑ j : Fin n, a (i - j) * w (j + 1) = ∑ j : Fin n, a (i - j + 1) * w j := by
        refine Fintype.sum_equiv (Equiv.addRight (1 : Fin n)) _ _ fun j ↦ ?_
        simp only [Equiv.coe_addRight]
        have hij : i - j + 1 = i + 1 - j := by abel
        have hij' : i - (j + 1) + 1 = i - j := by abel
        rw [hij']
      exact congrArg (· - ∑ j : Fin n, a (i - j) * w j) hreidx
    exact ⟨h1, h1.trans h2⟩

end CyclicForwardDiffAlgebra

end ShiftAndDiff

/-! ### 2. Cyclic Weak Sign Variations -/

section CyclicWeak

private def cyclicWrapList {n : ℕ} {R : Type*} (v : Fin n → R) (k : Fin n) : List R :=
  List.ofFn (v ∘ ⇑(finRotate n ^ k.val)) ++ [v k]

/-- The cyclic weak sign-variation count `S_c⁻(v)` of `v : Fin n → R`, defined as the supremum
of `List.signVariations [v_k, v_{k+1}, ..., v_{k-1}, v_k]` over all starting indices `k : Fin n`. -/
@[expose] def cyclicWeakSignChanges {n : ℕ} {R : Type*} [Zero R] [LinearOrder R] (v : Fin n → R) :
    ℕ :=
  Finset.univ.sup fun k : Fin n ↦
    List.signVariations (List.ofFn (v ∘ ⇑(finRotate n ^ k.val)) ++ [v k])

theorem cyclicWeakSignChanges_def {n : ℕ} {R : Type*} [Zero R] [LinearOrder R] (v : Fin n → R) :
    cyclicWeakSignChanges v =
      Finset.univ.sup fun k : Fin n ↦
        List.signVariations (List.ofFn (v ∘ ⇑(finRotate n ^ k.val)) ++ [v k]) := rfl

section CyclicWeakZeroLinearOrder
variable {R : Type*} [Zero R] [LinearOrder R]

@[simp, grind =]
theorem cyclicWeakSignChanges_zero {n : ℕ} :
    cyclicWeakSignChanges (0 : Fin n → R) = 0 := by
  rw [cyclicWeakSignChanges_def]
  apply Nat.eq_zero_of_le_zero
  refine Finset.sup_le fun k _ ↦ ?_
  have hz : ∀ x ∈ List.ofFn ((0 : Fin n → R) ∘ ⇑(finRotate n ^ k.val)) ++ [(0 : Fin n → R) k],
      x = 0 := by
    intro x hx
    simp only [List.mem_append, List.mem_ofFn, Function.comp_apply, Pi.zero_apply,
      List.mem_singleton] at hx
    rcases hx with ⟨_, rfl⟩ | rfl <;> rfl
  rw [List.signVariations_eq_zero_of_forall_eq_zero hz]

theorem cyclicWeakSignChanges_of_n_eq_zero (v : Fin 0 → R) : cyclicWeakSignChanges v = 0 := by
  rw [Subsingleton.elim v 0, cyclicWeakSignChanges_zero]

theorem cyclicWeakSignChanges_of_n_eq_one (v : Fin 1 → R) : cyclicWeakSignChanges v = 0 := by
  rw [cyclicWeakSignChanges_def]
  apply Nat.eq_zero_of_le_zero
  refine Finset.sup_le fun k _ ↦ ?_
  fin_cases k
  have hof : List.ofFn (v ∘ ⇑(finRotate 1 ^ (0 : Fin 1).val)) ++ [v 0] = [v 0, v 0] := by
    simp
  change List.signVariations (List.ofFn (v ∘ ⇑(finRotate 1 ^ (0 : Fin 1).val)) ++ [v 0]) ≤ 0
  rw [hof]
  by_cases h : v 0 = 0
  · rw [h, List.signVariations_zero_cons, List.signVariations_singleton]
  · have hself : SignType.sign (v 0) * SignType.sign (v 0) ≠ -1 := by
      cases SignType.sign (v 0) <;> decide
    simp [List.signVariations_cons, hself]

omit [Zero R] [LinearOrder R] in
private lemma list_ofFn_comp_finRotate_pow_eq_rotate {n : ℕ} (v : Fin n → R) (m : ℕ) :
    List.ofFn (v ∘ ⇑(finRotate n ^ m)) = (List.ofFn v).rotate m :=
  List.ofFn_comp_finRotate_pow v m

omit [Zero R] [LinearOrder R] in
private lemma finRotate_pow_zero_apply {n : ℕ} (k : Fin n) :
    (finRotate n ^ k.val) ⟨0, k.pos⟩ = k := by
  ext
  simp [Fin.coe_finRotate_pow, Nat.mod_eq_of_lt k.isLt]

omit [Zero R] [LinearOrder R] in
private lemma cyclicWrapList_head {n : ℕ} (v : Fin n → R) (k : Fin n) :
    List.ofFn (v ∘ ⇑(finRotate n ^ k.val)) =
      v k :: List.ofFn (fun j : Fin (n - 1) ↦
        (v ∘ ⇑(finRotate n ^ k.val)) ⟨j.val + 1, by omega⟩) := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt k.pos)
  subst hm
  rw [List.ofFn_succ]
  congr 1
  simp only [Function.comp_apply]
  congr 1
  exact finRotate_pow_zero_apply k

private lemma list_signVariations_wrap_even {l : List R} {a : R} (ha : a ≠ 0) :
    Even (List.signVariations (a :: l ++ [a])) := by
  have hlast : List.lastSign (a :: l ++ [a]) = SignType.sign a := by
    rw [List.lastSign_append, List.lastSign_singleton, ite_eq_right (sign_ne_zero.mpr ha)]
  have hfirst : List.firstSign (a :: l ++ [a]) = SignType.sign a := by
    rw [List.cons_append, List.firstSign_cons_of_ne_zero _ ha]
  have hpow : List.lastSign (a :: l ++ [a]) =
      (-1 : SignType) ^ List.signVariations (a :: l ++ [a]) * List.firstSign (a :: l ++ [a]) := by
    let xs := a :: l ++ [a]
    have hmat := Matrix.lastNonzeroSign_eq_pow_mul_firstNonzeroSign (R := R)
      (n := xs.length) (fun i ↦ xs[i.val])
    have hof : List.ofFn (fun i : Fin xs.length ↦ xs[i.val]) = xs := List.ofFn_getElem
    change List.lastSign xs = (-1 : SignType) ^ List.signVariations xs * List.firstSign xs
    simpa only [Matrix.lastNonzeroSign_def, Matrix.firstNonzeroSign_def,
      Matrix.weakSignChanges_def, hof] using hmat
  rw [hlast, hfirst] at hpow
  have hsg : SignType.sign a ≠ 0 := sign_ne_zero.mpr ha
  by_contra hodd
  rw [Nat.not_even_iff_odd] at hodd
  have hm1 : (-1 : SignType) ^ List.signVariations (a :: l ++ [a]) = -1 := by
    obtain ⟨m, hm⟩ := hodd
    rw [hm, pow_add, pow_mul, show (-1 : SignType) ^ 2 = 1 from by decide, one_pow, one_mul,
      pow_one]
  rw [hm1] at hpow
  revert hsg hpow
  cases SignType.sign a <;> decide

private lemma list_signVariations_filter_ne_zero' (l : List R) :
    List.signVariations (l.filter (fun x ↦ !decide (x = 0))) = List.signVariations l :=
  List.signVariations_filter_ne_zero l

private lemma list_signVariations_sublist_add {l₁ l₂ : List R} (h : List.Sublist l₁ l₂) :
    List.signVariations l₁ + (if List.firstSign l₁ * List.firstSign l₂ = -1 then 1 else 0) ≤
      List.signVariations l₂ := by
  have hne : ∀ {s t : List R}, List.Sublist s t → List.firstSign s ≠ 0 → List.firstSign t ≠ 0 :=
    fun hst hs ht ↦ hs <| List.firstSign_eq_zero_iff.mpr fun x hx ↦
      List.firstSign_eq_zero_iff.mp ht x (hst.subset hx)
  have htri : ∀ {a b c : SignType}, a ≠ 0 → b ≠ 0 → c ≠ 0 →
      (if a * c = -1 then (1 : ℕ) else 0) ≤
        (if a * b = -1 then 1 else 0) + (if b * c = -1 then 1 else 0) :=
    fun {a b c} _ _ _ ↦ by cases a <;> cases b <;> cases c <;> simp_all
  induction h with
  | slnil => simp
  | @cons l₁ l₂ a h ih =>
    rw [List.signVariations_cons]; by_cases ha : a = 0
    · subst a; simpa using ih
    · rw [List.firstSign_cons_of_ne_zero l₂ ha]; by_cases hf1 : List.firstSign l₁ = 0
      · simp [hf1]; omega
      · have := htri hf1 (hne h hf1) (sign_ne_zero.mpr ha)
        rw [mul_comm (List.firstSign l₂)] at this; omega
  | @cons_cons l₁ l₂ a h ih =>
    by_cases ha : a = 0
    · subst a; simpa using ih
    · have hself : SignType.sign a * SignType.sign a ≠ -1 := by cases SignType.sign a <;> decide
      rw [List.firstSign_cons_of_ne_zero l₁ ha, List.firstSign_cons_of_ne_zero l₂ ha,
        List.signVariations_cons, List.signVariations_cons, ite_eq_right hself, add_zero]
      by_cases hf1 : List.firstSign l₁ = 0
      · simp [hf1]; omega
      · have := htri (sign_ne_zero.mpr ha) (hne h hf1) hf1
        rw [mul_comm (List.firstSign l₂)] at this; omega

omit [Zero R] [LinearOrder R] in
private lemma pairwise_lt_sublist_of_subset {α : Type*} [LinearOrder α]
    {l₁ l₂ : List α} (h₁ : l₁.Pairwise (· < ·)) (h₂ : l₂.Pairwise (· < ·))
    (hsub : ∀ a ∈ l₁, a ∈ l₂) : List.Sublist l₁ l₂ := by
  induction l₂ generalizing l₁ with
  | nil =>
    cases l₁ with
    | nil => exact List.Sublist.slnil
    | cons a _ => exact absurd (hsub a List.mem_cons_self) (by simp)
  | cons b t ih =>
    rw [List.pairwise_cons] at h₂
    cases l₁ with
    | nil => exact List.nil_sublist _
    | cons a s =>
      rw [List.pairwise_cons] at h₁
      rcases List.mem_cons.mp (hsub a List.mem_cons_self) with rfl | hamem
      · refine List.Sublist.cons_cons a (ih h₁.2 h₂.2 fun x hx ↦ ?_)
        exact (List.mem_cons.mp (hsub x (List.mem_cons_of_mem a hx))).resolve_left
          fun h ↦ lt_irrefl _ (h ▸ h₁.1 x hx)
      · refine List.Sublist.cons b (ih (List.pairwise_cons.mpr h₁) h₂.2 fun x hx ↦ ?_)
        refine (List.mem_cons.mp (hsub x hx)).resolve_left fun hxb ↦ ?_
        subst hxb
        rcases List.mem_cons.mp hx with rfl | hbs
        · exact lt_irrefl _ (h₂.1 x hamem)
        · exact lt_irrefl _ ((h₂.1 a hamem).trans (h₁.1 x hbs))

private lemma list_signVariations_eq_zero_of_forall_sign
    {l : List R} {u : SignType} (h : ∀ a ∈ l, a ≠ 0 → SignType.sign a = u) :
    List.signVariations l = 0 := by
  have hfirst : ∀ {t : List R}, List.firstSign t ≠ 0 →
      (∀ a ∈ t, a ≠ 0 → SignType.sign a = u) → List.firstSign t = u := fun {t} ↦ by
    induction t with
    | nil => intro hl; exact absurd List.firstSign_nil hl
    | cons a t ih =>
      intro hl ht; by_cases ha : a = 0
      · subst a; rw [List.firstSign_zero_cons] at hl ⊢
        exact ih hl fun b hb ↦ ht b (List.mem_cons_of_mem 0 hb)
      · rw [List.firstSign_cons_of_ne_zero t ha]; exact ht a List.mem_cons_self ha
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.signVariations_cons, ih fun b hb ↦ h b (List.mem_cons_of_mem a hb), add_zero]
    by_cases ha : a = 0
    · subst a; simp
    · by_cases hl : List.firstSign l = 0
      · simp [hl]
      · have hself : u * u ≠ -1 := by cases u <;> decide
        rw [h a List.mem_cons_self ha, hfirst hl fun b hb ↦ h b (List.mem_cons_of_mem a hb),
          ite_eq_right hself]

private lemma list_signVariations_wrap_step {a b : R} {u : List R} (ha : a ≠ 0) (hb : b ≠ 0) :
    List.signVariations ((b :: u ++ [a]) ++ [b]) =
      List.signVariations (a :: b :: u ++ [a]) := by
  have hL : List.signVariations ((b :: u ++ [a]) ++ [b]) =
      List.signVariations (b :: u ++ [a]) +
        (if List.lastSign (b :: u ++ [a]) * SignType.sign b = -1 then 1 else 0) := by
    rw [List.signVariations_append, List.firstSign_singleton, List.signVariations_singleton,
      add_zero]
  have hM : List.signVariations (b :: u ++ [a]) =
      List.signVariations (b :: u) +
        (if List.lastSign (b :: u) * SignType.sign a = -1 then 1 else 0) := by
    rw [List.signVariations_append, List.firstSign_singleton,
      List.signVariations_singleton, add_zero]
  have hlast1 : List.lastSign (b :: u ++ [a]) = SignType.sign a := by
    rw [List.lastSign_append, List.lastSign_singleton, ite_eq_right (sign_ne_zero.mpr ha)]
  have hR : List.signVariations (a :: b :: u ++ [a]) =
      (if SignType.sign a * SignType.sign b = -1 then 1 else 0) +
        (List.signVariations (b :: u) +
          (if List.lastSign (b :: u) * SignType.sign a = -1 then 1 else 0)) := by
    change List.signVariations (a :: ((b :: u) ++ [a])) = _
    have hf : List.firstSign ((b :: u) ++ [a]) = SignType.sign b := by
      rw [List.cons_append, List.firstSign_cons_of_ne_zero _ hb]
    rw [List.signVariations_cons, hf, List.signVariations_append, List.firstSign_singleton,
      List.signVariations_singleton, add_zero]
  rw [hL, hM, hlast1, hR]
  omega

private lemma list_signVariations_wrap_rotate (l : List R) (hl : ∀ x ∈ l, x ≠ 0) (m : ℕ) :
    List.signVariations (l.rotate m ++ (l.rotate m).take 1) =
      List.signVariations (l ++ l.take 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← List.rotate_rotate]
    have hm_nz : ∀ x ∈ l.rotate m, x ≠ 0 := fun x hx ↦
      hl x (List.mem_rotate.mp hx)
    rcases h : l.rotate m with _ | ⟨a, t⟩
    · simp [h, ← ih]
    · cases t with
      | nil =>
        have hrot1 : ([a] : List R).rotate 1 = [a] := by simp
        rw [hrot1, ← h, ih]
      | cons b u =>
        have ha : a ≠ 0 := hm_nz a (h ▸ List.mem_cons_self)
        have hb : b ≠ 0 := hm_nz b (h ▸ List.mem_cons_of_mem a List.mem_cons_self)
        have hrot1 : (a :: b :: u).rotate 1 = b :: u ++ [a] := by simp [List.rotate_cons_succ]
        rw [hrot1, show (b :: u ++ [a]).take 1 = [b] from rfl]
        rw [← ih, h, show (a :: b :: u).take 1 = [a] from rfl]
        exact list_signVariations_wrap_step ha hb

private lemma filter_ne_zero_cyclicWrapList_of_ne_zero {n : ℕ} (v : Fin n → R)
    {k : Fin n} (hk : v k ≠ 0) :
    (cyclicWrapList v k).filter (fun x ↦ !decide (x = 0)) =
      let fz := (List.ofFn (v ∘ ⇑(finRotate n ^ k.val))).filter (fun x ↦ !decide (x = 0))
      fz ++ fz.take 1 := by
  have hhd := cyclicWrapList_head v k
  rw [cyclicWrapList, List.filter_append]
  have hvk : ([v k]).filter (fun x ↦ !decide (x = 0)) = [v k] := by simp [hk]
  rw [hvk]
  congr 1
  conv_rhs => rw [hhd, List.filter_cons]
  simp [hk]

private lemma filter_ne_zero_cyclicWrapList_of_eq_zero {n : ℕ} (v : Fin n → R)
    {k : Fin n} (hk : v k = 0) :
    (cyclicWrapList v k).filter (fun x ↦ !decide (x = 0)) =
      (List.ofFn (v ∘ ⇑(finRotate n ^ k.val))).filter (fun x ↦ !decide (x = 0)) := by
  simp [cyclicWrapList, List.filter_append, hk]

private lemma signVariations_cyclicWrapList_eq_of_ne_zero {n : ℕ} (v : Fin n → R)
    {k₁ k₂ : Fin n} (h₁ : v k₁ ≠ 0) (h₂ : v k₂ ≠ 0) :
    List.signVariations (cyclicWrapList v k₁) = List.signVariations (cyclicWrapList v k₂) := by
  rw [← list_signVariations_filter_ne_zero' (cyclicWrapList v k₁),
    ← list_signVariations_filter_ne_zero' (cyclicWrapList v k₂),
    filter_ne_zero_cyclicWrapList_of_ne_zero v h₁,
    filter_ne_zero_cyclicWrapList_of_ne_zero v h₂]
  let f₁ := (List.ofFn (v ∘ ⇑(finRotate n ^ k₁.val))).filter (fun x ↦ !decide (x = 0))
  let f₂ := (List.ofFn (v ∘ ⇑(finRotate n ^ k₂.val))).filter (fun x ↦ !decide (x = 0))
  have hrot_raw : (List.ofFn (v ∘ ⇑(finRotate n ^ k₁.val))) ~r
      (List.ofFn (v ∘ ⇑(finRotate n ^ k₂.val))) := by
    rw [list_ofFn_comp_finRotate_pow_eq_rotate, list_ofFn_comp_finRotate_pow_eq_rotate]
    exact (List.IsRotated.forall (List.ofFn v) k₁.val).trans
      (List.IsRotated.forall (List.ofFn v) k₂.val).symm
  obtain ⟨m, _, hm⟩ := List.isRotated_iff_mod.mp (hrot_raw.filter (fun x ↦ !decide (x = 0)))
  change List.signVariations (f₁ ++ f₁.take 1) = List.signVariations (f₂ ++ f₂.take 1)
  have hfm : f₁.rotate m = f₂ := hm
  rw [← hfm]
  refine (list_signVariations_wrap_rotate f₁ (fun x hx ↦ ?_) m).symm
  simp only [f₁, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at hx
  exact hx.2

private lemma signVariations_cyclicWrapList_le_of_ne_zero {n : ℕ} (v : Fin n → R)
    (k : Fin n) {k₀ : Fin n} (hk₀ : v k₀ ≠ 0) :
    List.signVariations (cyclicWrapList v k) ≤ List.signVariations (cyclicWrapList v k₀) := by
  by_cases hk : v k = 0
  · rw [← list_signVariations_filter_ne_zero' (cyclicWrapList v k),
      filter_ne_zero_cyclicWrapList_of_eq_zero v hk,
      ← list_signVariations_filter_ne_zero' (cyclicWrapList v k₀),
      filter_ne_zero_cyclicWrapList_of_ne_zero v hk₀]
    let fk := (List.ofFn (v ∘ ⇑(finRotate n ^ k.val))).filter (fun x ↦ !decide (x = 0))
    let f₀ := (List.ofFn (v ∘ ⇑(finRotate n ^ k₀.val))).filter (fun x ↦ !decide (x = 0))
    have hrot_raw : (List.ofFn (v ∘ ⇑(finRotate n ^ k.val))) ~r
        (List.ofFn (v ∘ ⇑(finRotate n ^ k₀.val))) := by
      rw [list_ofFn_comp_finRotate_pow_eq_rotate, list_ofFn_comp_finRotate_pow_eq_rotate]
      exact (List.IsRotated.forall (List.ofFn v) k.val).trans
        (List.IsRotated.forall (List.ofFn v) k₀.val).symm
    obtain ⟨m, _, hm⟩ := List.isRotated_iff_mod.mp (hrot_raw.filter (fun x ↦ !decide (x = 0)))
    change List.signVariations fk ≤ List.signVariations (f₀ ++ f₀.take 1)
    have hle : List.signVariations fk ≤ List.signVariations (fk ++ fk.take 1) := by
      rw [List.signVariations_append]; omega
    refine hle.trans_eq ?_
    have hfm : fk.rotate m = f₀ := hm
    rw [← hfm]
    exact (list_signVariations_wrap_rotate fk (fun x hx ↦ by
      simp only [fk, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at hx
      exact hx.2) m).symm
  · exact (signVariations_cyclicWrapList_eq_of_ne_zero v hk hk₀).le

/-- When `v k ≠ 0`, `cyclicWeakSignChanges v` equals the sign variations of the wrapped rotation
starting and ending at `k`. -/
theorem cyclicWeakSignChanges_eq_of_ne_zero {n : ℕ} (v : Fin n → R) {k : Fin n} (hk : v k ≠ 0) :
    cyclicWeakSignChanges v =
      List.signVariations (List.ofFn (v ∘ ⇑(finRotate n ^ k.val)) ++ [v k]) := by
  rw [cyclicWeakSignChanges_def]
  exact le_antisymm
    (Finset.sup_le fun j _ ↦ signVariations_cyclicWrapList_le_of_ne_zero v j hk)
    (Finset.le_sup (f := fun j : Fin n ↦ List.signVariations (cyclicWrapList v j))
      (Finset.mem_univ k))

/-- `cyclicWeakSignChanges v` is always even. -/
theorem even_cyclicWeakSignChanges {n : ℕ} (v : Fin n → R) :
    Even (cyclicWeakSignChanges v) := by
  by_cases hv : v = 0
  · subst hv; simp
  · obtain ⟨k, hk⟩ : ∃ k : Fin n, v k ≠ 0 := by
      by_contra h; push Not at h; exact hv (funext h)
    rw [cyclicWeakSignChanges_eq_of_ne_zero v hk, cyclicWrapList_head]
    exact list_signVariations_wrap_even hk

/-- Cyclic weak sign variations are invariant under cyclic rotation of indices. -/
@[simp]
theorem cyclicWeakSignChanges_comp_finRotate_pow {n : ℕ} (v : Fin n → R) (m : ℕ) :
    cyclicWeakSignChanges (v ∘ ⇑(finRotate n ^ m)) = cyclicWeakSignChanges v := by
  by_cases hv : v = 0
  · subst hv; change cyclicWeakSignChanges (0 : Fin n → R) = _; simp
  · obtain ⟨k, hk⟩ : ∃ k : Fin n, v k ≠ 0 := by
      by_contra h; push Not at h; exact hv (funext h)
    let k' : Fin n := (finRotate n ^ m).symm k
    have hk' : (v ∘ ⇑(finRotate n ^ m)) k' ≠ 0 := by simpa [k'] using hk
    have hk'_val : (v ∘ ⇑(finRotate n ^ m)) k' = v k := by simp [k']
    rw [cyclicWeakSignChanges_eq_of_ne_zero _ hk', cyclicWeakSignChanges_eq_of_ne_zero v hk]
    have hpow_eq : (finRotate n ^ m) * (finRotate n ^ k'.val) = finRotate n ^ k.val := by
      ext i
      simp only [Equiv.Perm.mul_apply, Fin.coe_finRotate_pow]
      have hk0 : ((finRotate n ^ m) k').val = k.val := by simp [k']
      rw [Fin.coe_finRotate_pow] at hk0
      rw [Nat.mod_add_mod, Nat.add_assoc, ← Nat.add_mod_mod, hk0]
    have hfn : (v ∘ ⇑(finRotate n ^ m)) ∘ ⇑(finRotate n ^ k'.val) = v ∘ ⇑(finRotate n ^ k.val) := by
      ext i
      exact congrArg v (DFunLike.congr_fun hpow_eq i)
    rw [hfn, hk'_val]

/-- Vectors of length at most `3` always have at most `2` cyclic weak sign variations. -/
theorem cyclicWeakSignChanges_le_two_of_le_three {n : ℕ} (hn : n ≤ 3) (v : Fin n → R) :
    cyclicWeakSignChanges v ≤ 2 := by
  rw [cyclicWeakSignChanges_def]
  refine Finset.sup_le fun k _ ↦ ?_
  change List.signVariations (cyclicWrapList v k) ≤ 2
  by_cases hk : v k = 0
  · rw [← list_signVariations_filter_ne_zero' (cyclicWrapList v k),
      filter_ne_zero_cyclicWrapList_of_eq_zero v hk]
    have hlen : ((List.ofFn (v ∘ ⇑(finRotate n ^ k.val))).filter
        (fun x ↦ !decide (x = 0))).length ≤ 3 := by
      have hsub := List.filter_sublist (l := List.ofFn (v ∘ ⇑(finRotate n ^ k.val)))
        (p := fun x ↦ !decide (x = 0))
      exact hsub.length_le.trans (by simp [hn])
    have hle := Matrix.weakSignChanges_le_sub_one
      (R := R) (n := ((List.ofFn (v ∘ ⇑(finRotate n ^ k.val))).filter
        (fun x ↦ !decide (x = 0))).length)
      (fun i ↦ ((List.ofFn (v ∘ ⇑(finRotate n ^ k.val))).filter (fun x ↦ !decide (x = 0)))[i.val])
    have hof : List.ofFn (fun i : Fin ((List.ofFn (v ∘ ⇑(finRotate n ^ k.val))).filter
        (fun x ↦ !decide (x = 0))).length ↦
        ((List.ofFn (v ∘ ⇑(finRotate n ^ k.val))).filter (fun x ↦ !decide (x = 0)))[i.val]) =
        (List.ofFn (v ∘ ⇑(finRotate n ^ k.val))).filter (fun x ↦ !decide (x = 0)) :=
      List.ofFn_getElem
    rw [Matrix.weakSignChanges_def, hof] at hle
    omega
  · have hev : Even (List.signVariations (cyclicWrapList v k)) := by
      change Even (List.signVariations (List.ofFn (v ∘ ⇑(finRotate n ^ k.val)) ++ [v k]))
      rw [cyclicWrapList_head]
      exact list_signVariations_wrap_even hk
    have hle : List.signVariations (cyclicWrapList v k) ≤ n := by
      have hsub := Matrix.weakSignChanges_le_sub_one (R := R) (n := (cyclicWrapList v k).length)
        (fun i ↦ (cyclicWrapList v k)[i.val])
      have hlen : (cyclicWrapList v k).length = n + 1 := by simp [cyclicWrapList]
      rw [Matrix.weakSignChanges_def, List.ofFn_getElem, hlen] at hsub
      omega
    obtain ⟨m, hm⟩ := hev
    omega

end CyclicWeakZeroLinearOrder

section CyclicWeakOrderedSemiring
variable {R : Type*} [NonAssocSemiring R] [LinearOrder R]

/-- Cyclic back-shift preserves `cyclicWeakSignChanges`. -/
@[simp]
theorem cyclicWeakSignChanges_cyclicBackShiftMatrix {n : ℕ} (v : Fin n → R) :
    cyclicWeakSignChanges (cyclicBackShiftMatrix n R *ᵥ v) = cyclicWeakSignChanges v := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [cyclicWeakSignChanges_of_n_eq_zero]
  · have hfn : cyclicBackShiftMatrix n R *ᵥ v = v ∘ ⇑(finRotate n ^ (n - 1)) := by
      ext i
      rw [cyclicBackShiftMatrix_mulVec, Function.comp_apply]
      congr 1
      apply ((finRotate n).symm_apply_eq).mpr
      have hpow : finRotate n ^ n = 1 := by
        ext x
        simp [Fin.coe_finRotate_pow, Nat.mod_eq_of_lt x.isLt]
      change i = (finRotate n * finRotate n ^ (n - 1)) i
      rw [← pow_succ', Nat.sub_add_cancel hn, hpow, Equiv.Perm.one_def, Equiv.refl_apply]
    rw [hfn, cyclicWeakSignChanges_comp_finRotate_pow]

end CyclicWeakOrderedSemiring

section CyclicWeakOrderedRing
variable {R : Type*} [Ring R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Multiplying every coordinate by a nonzero scalar preserves `cyclicWeakSignChanges`. -/
theorem cyclicWeakSignChanges_smul_of_ne_zero {n : ℕ} {c : R} (hc : c ≠ 0) (v : Fin n → R) :
    cyclicWeakSignChanges (c • v) = cyclicWeakSignChanges v := by
  simp only [cyclicWeakSignChanges_def]
  congr 1; ext k
  have hmap : List.ofFn ((c • v) ∘ ⇑(finRotate n ^ k.val)) ++ [(c • v) k] =
      (List.ofFn (v ∘ ⇑(finRotate n ^ k.val)) ++ [v k]).map (c * ·) := by
    rw [List.map_append, List.map_singleton, List.map_ofFn]
    rfl
  rw [hmap, List.signVariations_map_mul_left _ hc]

@[simp]
theorem cyclicWeakSignChanges_neg {n : ℕ} (v : Fin n → R) :
    cyclicWeakSignChanges (-v) = cyclicWeakSignChanges v :=
  neg_one_smul R v ▸ cyclicWeakSignChanges_smul_of_ne_zero (by simp) v

end CyclicWeakOrderedRing

end CyclicWeak

/-! ### 3. Cyclic Strong Sign Variations and Alternating Criteria -/

section CyclicStrong

/-- The cyclic strong sign-variation count `S_c⁺(v)` of `v : Fin n → R`, defined as the
supremum of `cyclicWeakSignChanges s` over all sign completions `s : Fin n → ℤˣ` of `v`. At
`v = 0` this equals `2 * (n / 2)`, so `4 ≤ n` and `cyclicStrongSignChanges v ≤ 2` guarantees
`v ≠ 0`. -/
@[expose] def cyclicStrongSignChanges {n : ℕ} {R : Type*} [Zero R] [LinearOrder R]
    (v : Fin n → R) : ℕ :=
  Finset.sup (Finset.univ.filter (IsSignCompletion v))
    fun s ↦ cyclicWeakSignChanges (fun i ↦ (s i : ℤ))

theorem cyclicStrongSignChanges_def {n : ℕ} {R : Type*} [Zero R] [LinearOrder R] (v : Fin n → R) :
    cyclicStrongSignChanges v =
      Finset.sup (Finset.univ.filter (IsSignCompletion v))
        fun s ↦ cyclicWeakSignChanges (fun i ↦ (s i : ℤ)) := rfl

private lemma sign_unitsInt_ne_zero' (u : ℤˣ) : SignType.sign (u : ℤ) ≠ 0 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> decide

private lemma unitsInt_coe_ne_zero' (u : ℤˣ) : (u : ℤ) ≠ 0 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> decide

private lemma sign_unitsInt_eq_iff' (u v : ℤˣ) :
    SignType.sign (u : ℤ) = SignType.sign (v : ℤ) ↔ u = v := by
  rcases Int.units_eq_one_or u with rfl | rfl <;>
    rcases Int.units_eq_one_or v with rfl | rfl <;> decide

private def unitsIntOfSign' (s : SignType) : ℤˣ := if s = 1 then 1 else -1

private lemma sign_unitsIntOfSign' {s : SignType} (hs : s ≠ 0) :
    SignType.sign (unitsIntOfSign' s : ℤ) = s := by
  cases s <;> first | exact absurd rfl hs | decide

private lemma sign_unitsInt_mul_self' (u : ℤˣ) :
    SignType.sign (u : ℤ) * SignType.sign (u : ℤ) = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> decide

private lemma ofFn_snoc {n : ℕ} {α : Type*} (x : Fin n → α) (a : α) :
    List.ofFn (Fin.snoc x a) = List.ofFn x ++ [a] := by
  refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
  simp only [List.length_ofFn] at hi
  rw [List.getElem_ofFn]
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | heq
  · have hcast : (⟨i, hi⟩ : Fin (n + 1)) = (⟨i, hlt⟩ : Fin n).castSucc := Fin.ext rfl
    rw [hcast, Fin.snoc_castSucc, List.getElem_append_left (by simp [hlt]), List.getElem_ofFn]
  · have hlast : (⟨i, hi⟩ : Fin (n + 1)) = Fin.last n := Fin.ext heq
    rw [hlast, Fin.snoc_last, List.getElem_append_right (by simp [heq])]
    simp [heq]

section CyclicStrongZeroLinearOrder
variable {R : Type*} [Zero R] [LinearOrder R]

theorem cyclicStrongSignChanges_of_n_eq_zero (v : Fin 0 → R) :
    cyclicStrongSignChanges v = 0 := by
  rw [cyclicStrongSignChanges_def]
  apply Nat.eq_zero_of_le_zero
  refine Finset.sup_le fun s _ ↦ ?_
  rw [cyclicWeakSignChanges_of_n_eq_zero]

theorem cyclicStrongSignChanges_of_n_eq_one (v : Fin 1 → R) :
    cyclicStrongSignChanges v = 0 := by
  rw [cyclicStrongSignChanges_def]
  apply Nat.eq_zero_of_le_zero
  refine Finset.sup_le fun s _ ↦ ?_
  rw [cyclicWeakSignChanges_of_n_eq_one]

/-- Every vector `v : Fin n → R` admits a sign completion attaining `cyclicStrongSignChanges v`. -/
theorem exists_isSignCompletion_cyclicStrongSignChanges {n : ℕ} (v : Fin n → R) :
    ∃ s : Fin n → ℤˣ,
      IsSignCompletion v s ∧
        cyclicWeakSignChanges (fun i ↦ (s i : ℤ)) = cyclicStrongSignChanges v := by
  rw [cyclicStrongSignChanges_def]
  let S := Finset.univ.filter (IsSignCompletion v)
  have hS : S.Nonempty := let ⟨s, hs⟩ := exists_isSignCompletion v
    ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩⟩
  obtain ⟨s, hsS, hmax⟩ := Finset.exists_mem_eq_sup S hS
    (fun s ↦ cyclicWeakSignChanges (fun i ↦ (s i : ℤ)))
  exact ⟨s, (Finset.mem_filter.mp hsS).2, hmax.symm⟩

/-- Any sign completion of `v` has at most `cyclicStrongSignChanges v` cyclic weak sign
variations. -/
theorem cyclicWeakSignChanges_le_cyclicStrongSignChanges_of_isSignCompletion {n : ℕ}
    {v : Fin n → R} {s : Fin n → ℤˣ} (hs : IsSignCompletion v s) :
    cyclicWeakSignChanges (fun i ↦ (s i : ℤ)) ≤ cyclicStrongSignChanges v := by
  rw [cyclicStrongSignChanges_def]
  exact Finset.le_sup (f := fun t : Fin n → ℤˣ ↦ cyclicWeakSignChanges (fun i ↦ (t i : ℤ)))
    (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩)

/-- Every vector satisfies `cyclicWeakSignChanges v ≤ cyclicStrongSignChanges v`. -/
theorem cyclicWeakSignChanges_le_cyclicStrongSignChanges {n : ℕ} (v : Fin n → R) :
    cyclicWeakSignChanges v ≤ cyclicStrongSignChanges v := by
  obtain ⟨s, hs, hmax⟩ := exists_isSignCompletion_cyclicStrongSignChanges v
  rw [← hmax, cyclicWeakSignChanges_def, cyclicWeakSignChanges_def]
  refine Finset.sup_le fun k _ ↦ le_trans ?_
    (Finset.le_sup (f := fun j : Fin n ↦ List.signVariations (cyclicWrapList
      (fun i ↦ (s i : ℤ)) j)) (Finset.mem_univ k))
  let vk := cyclicWrapList v k
  let sk := cyclicWrapList (fun i ↦ (s i : ℤ)) k
  change List.signVariations vk ≤ List.signVariations sk
  rw [← list_signVariations_filter_ne_zero' vk]
  have hmap : vk = (List.ofFn (finRotate n ^ k.val) ++ [k]).map v := by
    simp [vk, cyclicWrapList, List.map_ofFn]
  have hsmap : sk = (List.ofFn (finRotate n ^ k.val) ++ [k]).map (fun i ↦ (s i : ℤ)) := by
    simp [sk, cyclicWrapList, List.map_ofFn]
  rw [hmap, hsmap, List.filter_map]
  have hcongr : List.signVariations
      (((List.ofFn (finRotate n ^ k.val) ++ [k]).filter ((fun x ↦ !decide (x = 0)) ∘ v)).map v) =
      List.signVariations
        (((List.ofFn (finRotate n ^ k.val) ++ [k]).filter ((fun x ↦ !decide (x = 0)) ∘ v)).map
          fun i ↦ (s i : ℤ)) := by
    refine List.signVariations_congr ?_
    rw [List.map_map, List.map_map]
    refine List.map_congr_left fun i hi ↦ ?_
    simp only [List.mem_filter, Function.comp_apply, Bool.not_eq_true',
      decide_eq_false_iff_not] at hi
    exact hs i hi.2
  rw [hcongr]
  have hsub := list_signVariations_sublist_add
    ((List.filter_sublist (l := List.ofFn (finRotate n ^ k.val) ++ [k])
      (p := (fun x ↦ !decide (x = 0)) ∘ v)).map fun i ↦ (s i : ℤ))
  omega

/-- `cyclicStrongSignChanges v` is always even. -/
theorem even_cyclicStrongSignChanges {n : ℕ} (v : Fin n → R) :
    Even (cyclicStrongSignChanges v) := by
  obtain ⟨s, _, hmax⟩ := exists_isSignCompletion_cyclicStrongSignChanges v
  rw [← hmax]
  exact even_cyclicWeakSignChanges _

/-- Every vector `v : Fin n → R` satisfies `cyclicStrongSignChanges v ≤ 2 * (n / 2)`. -/
theorem cyclicStrongSignChanges_le_two_mul_div_two {n : ℕ} (v : Fin n → R) :
    cyclicStrongSignChanges v ≤ 2 * (n / 2) := by
  obtain ⟨s, _, hmax⟩ := exists_isSignCompletion_cyclicStrongSignChanges v
  have hev : Even (cyclicStrongSignChanges v) := even_cyclicStrongSignChanges v
  have hle : cyclicStrongSignChanges v ≤ n := by
    rw [← hmax, cyclicWeakSignChanges_def]
    refine Finset.sup_le fun k _ ↦ ?_
    have hsub := Matrix.weakSignChanges_le_sub_one (R := ℤ)
      (n := (cyclicWrapList (fun i ↦ (s i : ℤ)) k).length)
      (fun i ↦ (cyclicWrapList (fun i ↦ (s i : ℤ)) k)[i.val])
    have hlen : (cyclicWrapList (fun i ↦ (s i : ℤ)) k).length = n + 1 := by
      simp [cyclicWrapList]
    rw [Matrix.weakSignChanges_def, List.ofFn_getElem, hlen] at hsub
    dsimp only [cyclicWrapList] at hsub
    omega
  obtain ⟨m, hm⟩ := hev
  omega

/-- The cyclic strong sign-variation count of the zero vector of length `n` is `2 * (n / 2)`. -/
@[simp, grind =]
theorem cyclicStrongSignChanges_zero {n : ℕ} :
    cyclicStrongSignChanges (0 : Fin n → R) = 2 * (n / 2) := by
  refine le_antisymm (cyclicStrongSignChanges_le_two_mul_div_two _) ?_
  rcases le_or_gt n 1 with hn | hn
  · have : n / 2 = 0 := by omega
    simp [this]
  · let s : Fin n → ℤˣ := fun i ↦ if Even i.val then 1 else -1
    have hs : IsSignCompletion (0 : Fin n → R) s := fun i hi ↦ absurd rfl hi
    refine le_trans ?_ (cyclicWeakSignChanges_le_cyclicStrongSignChanges_of_isSignCompletion hs)
    let w : Fin (n + 1) → ℤ := Fin.snoc (fun i : Fin n ↦ (s i : ℤ)) (s ⟨0, by omega⟩)
    have h0 : List.ofFn ((fun i : Fin n ↦ (s i : ℤ)) ∘
        ⇑(finRotate n ^ (⟨0, by omega⟩ : Fin n).val)) ++ [(s ⟨0, by omega⟩ : ℤ)] =
        List.ofFn w := by
      dsimp only [w]
      rw [ofFn_snoc]
      simp
    have hwk : weakSignChanges w ≤ cyclicWeakSignChanges (fun i ↦ (s i : ℤ)) := by
      rw [weakSignChanges_def, cyclicWeakSignChanges_def, ← h0]
      exact Finset.le_sup
        (f := fun k : Fin n ↦
          List.signVariations (List.ofFn ((fun i ↦ (s i : ℤ)) ∘ ⇑(finRotate n ^ k.val)) ++
            [(s k : ℤ)]))
        (Finset.mem_univ (⟨0, by omega⟩ : Fin n))
    refine le_trans ?_ hwk
    let idx : Fin (2 * (n / 2) + 1) → Fin (n + 1) := fun j ↦ ⟨j.val, by omega⟩
    have hidx : StrictMono idx := fun a b hab ↦ hab
    have hpos : ∀ j : Fin (2 * (n / 2) + 1),
        0 < ((1 : ℤˣ) : ℤ) * (-1 : ℤ) ^ j.val * w (idx j) := by
      intro j
      have hval : w (idx j) = (-1 : ℤ) ^ j.val := by
        rcases Nat.lt_or_ge j.val n with hlt | hge
        · have hcast : idx j = (⟨j.val, hlt⟩ : Fin n).castSucc := Fin.ext rfl
          dsimp only [w]
          rw [hcast, Fin.snoc_castSucc]
          simp only [s]
          rcases Nat.even_or_odd j.val with hev | hodd
          · simp [hev, hev.neg_one_pow]
          · simp [Nat.not_even_iff_odd.mpr hodd, hodd.neg_one_pow]
        · have hjlt : j.val < 2 * (n / 2) + 1 := j.isLt
          have heq : j.val = n := by omega
          have hlast : idx j = Fin.last n := Fin.ext heq
          dsimp only [w]
          rw [hlast, Fin.snoc_last]
          have hev_n : Even n := ⟨n / 2, by omega⟩
          simp [s, heq, hev_n.neg_one_pow]
      rw [hval, Units.val_one, one_mul, ← mul_pow, mul_neg, mul_one, neg_neg, one_pow]
      norm_num
    exact (Matrix.le_weakSignChanges_iff_exists_strictMono (x := w)
      (fun h0 ↦ by simpa [w] using congr_fun h0 (Fin.last n)) (2 * (n / 2))).mpr
      ⟨idx, 1, hidx, hpos⟩

/-- For `4 ≤ n`, having `cyclicStrongSignChanges v ≤ 2` implies `v ≠ 0`. -/
theorem ne_zero_of_cyclicStrongSignChanges_le_two {n : ℕ} (hn : 4 ≤ n) {v : Fin n → R}
    (hv : cyclicStrongSignChanges v ≤ 2) : v ≠ 0 := by
  rintro rfl
  rw [cyclicStrongSignChanges_zero] at hv
  omega

/-- Vectors of length at most `3` always have at most `2` cyclic strong sign variations. -/
theorem cyclicStrongSignChanges_le_two_of_le_three {n : ℕ} (hn : n ≤ 3) (v : Fin n → R) :
    cyclicStrongSignChanges v ≤ 2 := by
  obtain ⟨s, _, hmax⟩ := exists_isSignCompletion_cyclicStrongSignChanges v
  rw [← hmax]
  exact cyclicWeakSignChanges_le_two_of_le_three hn _

/-- Cyclic strong sign variations are invariant under cyclic rotation of indices. -/
@[simp]
theorem cyclicStrongSignChanges_comp_finRotate_pow {n : ℕ} (v : Fin n → R) (m : ℕ) :
    cyclicStrongSignChanges (v ∘ ⇑(finRotate n ^ m)) = cyclicStrongSignChanges v := by
  refine le_antisymm ?_ ?_
  · obtain ⟨t, ht, hmax⟩ :=
      exists_isSignCompletion_cyclicStrongSignChanges (v ∘ ⇑(finRotate n ^ m))
    let s : Fin n → ℤˣ := t ∘ ⇑((finRotate n ^ m).symm)
    have hs : IsSignCompletion v s := fun i hi ↦ by
      simpa [s, Function.comp_apply] using ht ((finRotate n ^ m).symm i) (by simpa using hi)
    have hcomp : s ∘ ⇑(finRotate n ^ m) = t := by
      ext i; simp [s, Function.comp_apply]
    rw [← hmax, show (fun i ↦ (t i : ℤ)) = (fun i ↦ (s i : ℤ)) ∘ ⇑(finRotate n ^ m) from
        congrArg (fun f i ↦ (f i : ℤ)) hcomp.symm,
      cyclicWeakSignChanges_comp_finRotate_pow]
    exact cyclicWeakSignChanges_le_cyclicStrongSignChanges_of_isSignCompletion hs
  · obtain ⟨s, hs, hmax⟩ := exists_isSignCompletion_cyclicStrongSignChanges v
    let t : Fin n → ℤˣ := s ∘ ⇑(finRotate n ^ m)
    have ht : IsSignCompletion (v ∘ ⇑(finRotate n ^ m)) t := fun i hi ↦ hs _ hi
    rw [← hmax, ← cyclicWeakSignChanges_comp_finRotate_pow (fun i ↦ (s i : ℤ)) m]
    exact cyclicWeakSignChanges_le_cyclicStrongSignChanges_of_isSignCompletion ht

/-- For a vector with no zero entries, `cyclicStrongSignChanges` and `cyclicWeakSignChanges`
coincide. -/
theorem cyclicStrongSignChanges_eq_weakSignChanges_of_forall_ne_zero {n : ℕ} {v : Fin n → R}
    (hv : ∀ i : Fin n, v i ≠ 0) : cyclicStrongSignChanges v = cyclicWeakSignChanges v := by
  obtain ⟨s, hs, hmax⟩ := exists_isSignCompletion_cyclicStrongSignChanges v
  rw [← hmax, cyclicWeakSignChanges_def, cyclicWeakSignChanges_def]
  congr 1; ext k
  refine List.signVariations_congr ?_
  simp only [List.map_append, List.map_singleton, List.map_ofFn]
  congr 1
  · congr 1; ext i; exact (hs _ (hv _)).symm
  · congr 1; exact (hs k (hv k)).symm

/-- When `v k ≠ 0`, `cyclicStrongSignChanges v` equals `strongSignChanges` of the wrapped
rotation of `v` starting and ending at `v k`. -/
theorem cyclicStrongSignChanges_eq_strongSignChanges_snoc_of_ne_zero {n : ℕ} (v : Fin n → R)
    {k : Fin n} (hk : v k ≠ 0) :
    cyclicStrongSignChanges v =
      strongSignChanges (Fin.snoc (v ∘ ⇑(finRotate n ^ k.val)) (v k)) := by
  let w : Fin n → R := v ∘ ⇑(finRotate n ^ k.val)
  have hn : 0 < n := k.pos
  have hw0 : w ⟨0, hn⟩ ≠ 0 := by
    simpa [w, finRotate_pow_zero_apply] using hk
  have hw0_val : w ⟨0, hn⟩ = v k := by
    simp [w, finRotate_pow_zero_apply]
  rw [← cyclicStrongSignChanges_comp_finRotate_pow v k.val]
  change cyclicStrongSignChanges w = strongSignChanges (Fin.snoc w (v k))
  let u : Fin (n + 1) → R := Fin.snoc w (v k)
  have hu : u ≠ 0 := fun h0 ↦ hk (by simpa [u] using congr_fun h0 (Fin.last n))
  refine le_antisymm ?_ ?_
  · obtain ⟨s, hs, hmax⟩ := exists_isSignCompletion_cyclicStrongSignChanges w
    let t : Fin (n + 1) → ℤˣ := Fin.snoc s (s ⟨0, hn⟩)
    have ht : IsSignCompletion u t := by
      intro i hi
      induction i using Fin.lastCases with
      | cast j => simpa [u, t] using hs j (by simpa [u] using hi)
      | last =>
        simp only [u, t, Fin.snoc_last]
        rw [← hw0_val]
        exact hs ⟨0, hn⟩ hw0
    have hweq : weakSignChanges (fun i ↦ (t i : ℤ)) =
        cyclicWeakSignChanges (fun i ↦ (s i : ℤ)) := by
      have ht_snoc : (fun i : Fin (n + 1) ↦ (t i : ℤ)) =
          Fin.snoc (fun j : Fin n ↦ (s j : ℤ)) (s ⟨0, hn⟩ : ℤ) := by
        ext i
        induction i using Fin.lastCases with
        | cast j => simp [t]
        | last => simp [t]
      have hs0 : (fun i : Fin n ↦ (s i : ℤ)) ∘ ⇑(finRotate n ^ (⟨0, hn⟩ : Fin n).val) =
          fun i ↦ (s i : ℤ) := by
        simp
      rw [cyclicWeakSignChanges_eq_of_ne_zero (fun i ↦ (s i : ℤ))
          (unitsInt_coe_ne_zero' (s ⟨0, hn⟩)),
        weakSignChanges_def, ht_snoc, ofFn_snoc, hs0]
    rw [← hmax, ← hweq]
    exact weakSignChanges_le_strongSignChanges_of_isSignCompletion hu ht
  · obtain ⟨t, ht, hmax⟩ := exists_isSignCompletion_strongSignChanges hu
    let s : Fin n → ℤˣ := Fin.init t
    have hs : IsSignCompletion w s := fun j hj ↦ by
      have htj := ht j.castSucc (by simpa [u] using hj)
      simpa [u, s, Fin.init_def] using htj
    have h0_eq_last : t (Fin.last n) = s ⟨0, hn⟩ := by
      apply (sign_unitsInt_eq_iff' _ _).mp
      have h1 := ht (Fin.last n) (by simpa [u] using hk)
      have h2 := hs ⟨0, hn⟩ hw0
      rw [← h1, ← h2, hw0_val]
      simp [u]
    have hweq : weakSignChanges (fun i ↦ (t i : ℤ)) =
        cyclicWeakSignChanges (fun i ↦ (s i : ℤ)) := by
      have ht_snoc : (fun i : Fin (n + 1) ↦ (t i : ℤ)) =
          Fin.snoc (fun j : Fin n ↦ (s j : ℤ)) (s ⟨0, hn⟩ : ℤ) := by
        ext i
        induction i using Fin.lastCases with
        | cast j => simp [s, Fin.init_def]
        | last => simp [h0_eq_last]
      have hs0 : (fun i : Fin n ↦ (s i : ℤ)) ∘ ⇑(finRotate n ^ (⟨0, hn⟩ : Fin n).val) =
          fun i ↦ (s i : ℤ) := by
        simp
      rw [weakSignChanges_def, ht_snoc, ofFn_snoc,
        cyclicWeakSignChanges_eq_of_ne_zero (fun i ↦ (s i : ℤ))
          (unitsInt_coe_ne_zero' (s ⟨0, hn⟩)),
        hs0]
    rw [← hmax, hweq]
    exact cyclicWeakSignChanges_le_cyclicStrongSignChanges_of_isSignCompletion hs

/-- For any nonzero `v : Fin n → R`, `cyclicStrongSignChanges v` equals the supremum over nonzero
indices `k` of `strongSignChanges` of the wrapped rotation starting and ending at `v k`. -/
theorem cyclicStrongSignChanges_eq_sup_filter_ne_zero {n : ℕ} {v : Fin n → R} (hv : v ≠ 0) :
    cyclicStrongSignChanges v =
      (Finset.univ.filter fun k : Fin n ↦ v k ≠ 0).sup
        fun k ↦ strongSignChanges (Fin.snoc (v ∘ ⇑(finRotate n ^ k.val)) (v k)) := by
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : Fin n, v k₀ ≠ 0 := by
    by_contra h; push Not at h; exact hv (funext h)
  refine le_antisymm ?_ ?_
  · rw [cyclicStrongSignChanges_eq_strongSignChanges_snoc_of_ne_zero v hk₀]
    exact Finset.le_sup
      (f := fun k ↦ strongSignChanges (Fin.snoc (v ∘ ⇑(finRotate n ^ k.val)) (v k)))
      (s := Finset.univ.filter fun k : Fin n ↦ v k ≠ 0)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ k₀, hk₀⟩)
  · refine Finset.sup_le fun k hk ↦ ?_
    rw [← cyclicStrongSignChanges_eq_strongSignChanges_snoc_of_ne_zero v
      (Finset.mem_filter.mp hk).2]

/-- For every nonzero vector `v : Fin n → R`, the number of zero entries of `v` is at most
`cyclicStrongSignChanges v`. -/
theorem card_zero_le_cyclicStrongSignChanges {n : ℕ} {v : Fin n → R} (hv : v ≠ 0) :
    (Finset.univ.filter fun i : Fin n ↦ v i = 0).card ≤ cyclicStrongSignChanges v := by
  obtain ⟨k, hk⟩ : ∃ k : Fin n, v k ≠ 0 := by
    by_contra h; push Not at h; exact hv (funext h)
  rw [cyclicStrongSignChanges_eq_strongSignChanges_snoc_of_ne_zero v hk]
  let u : Fin (n + 1) → R := Fin.snoc (v ∘ ⇑(finRotate n ^ k.val)) (v k)
  have hle := Matrix.card_zero_le_strongSignChanges u
  refine le_trans ?_ hle
  have hinj : Function.Injective (fun i : Fin n ↦ ((finRotate n ^ k.val).symm i).castSucc) :=
    fun a b hab ↦ (finRotate n ^ k.val).symm.injective (Fin.castSucc_injective n hab)
  rw [← Finset.card_map ⟨fun i : Fin n ↦ ((finRotate n ^ k.val).symm i).castSucc, hinj⟩]
  refine Finset.card_le_card fun j hj ↦ ?_
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Function.Embedding.coeFn_mk] at hj ⊢
  obtain ⟨i, hi, rfl⟩ := hj
  simpa [u, Function.comp_apply] using hi

end CyclicStrongZeroLinearOrder

section CyclicStrongOrderedSemiring
variable {R : Type*} [NonAssocSemiring R] [LinearOrder R]

/-- Cyclic back-shift preserves `cyclicStrongSignChanges`. -/
@[simp]
theorem cyclicStrongSignChanges_cyclicBackShiftMatrix {n : ℕ} (v : Fin n → R) :
    cyclicStrongSignChanges (cyclicBackShiftMatrix n R *ᵥ v) = cyclicStrongSignChanges v := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [cyclicStrongSignChanges_of_n_eq_zero]
  · have hfn : cyclicBackShiftMatrix n R *ᵥ v = v ∘ ⇑(finRotate n ^ (n - 1)) := by
      ext i
      rw [cyclicBackShiftMatrix_mulVec, Function.comp_apply]
      congr 1
      apply ((finRotate n).symm_apply_eq).mpr
      have hpow : finRotate n ^ n = 1 := by
        ext x
        simp [Fin.coe_finRotate_pow, Nat.mod_eq_of_lt x.isLt]
      change i = (finRotate n * finRotate n ^ (n - 1)) i
      rw [← pow_succ', Nat.sub_add_cancel hn, hpow, Equiv.Perm.one_def, Equiv.refl_apply]
    rw [hfn, cyclicStrongSignChanges_comp_finRotate_pow]

end CyclicStrongOrderedSemiring

section CyclicStrongOrderedRing
variable {R : Type*} [Ring R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Multiplying every coordinate by a nonzero scalar preserves `cyclicStrongSignChanges`. -/
theorem cyclicStrongSignChanges_smul_of_ne_zero {n : ℕ} {c : R} (hc : c ≠ 0) (v : Fin n → R) :
    cyclicStrongSignChanges (c • v) = cyclicStrongSignChanges v := by
  let u : ℤˣ := unitsIntOfSign' (SignType.sign c)
  have hu : SignType.sign (u : ℤ) = SignType.sign c := sign_unitsIntOfSign' (sign_ne_zero.mpr hc)
  have hcomp : ∀ s : Fin n → ℤˣ,
      IsSignCompletion (c • v) s ↔ IsSignCompletion v (fun i ↦ u * s i) := fun s ↦ by
    refine ⟨fun h i hi ↦ ?_, fun h i hi ↦ ?_⟩
    · have hs := h i (mul_ne_zero hc hi)
      simp only [Pi.smul_apply, smul_eq_mul, sign_mul, Units.val_mul, ← hu] at hs ⊢
      rw [← one_mul (SignType.sign (v i)), ← sign_unitsInt_mul_self' u, mul_assoc, hs]
    · have hs := h i (mul_ne_zero_iff.mp hi).2
      simp only [Pi.smul_apply, smul_eq_mul, sign_mul, Units.val_mul, ← hu] at hs ⊢
      rw [hs, ← mul_assoc, sign_unitsInt_mul_self', one_mul]
  have hinv : ∀ s : Fin n → ℤˣ,
      cyclicWeakSignChanges (fun i ↦ ((u * s i : ℤˣ) : ℤ)) =
        cyclicWeakSignChanges (fun i ↦ (s i : ℤ)) := fun s ↦ by
    simpa [Pi.smul_def, smul_eq_mul, Units.val_mul] using
      cyclicWeakSignChanges_smul_of_ne_zero (unitsInt_coe_ne_zero' u) (fun i ↦ (s i : ℤ))
  refine le_antisymm ?_ ?_
  · obtain ⟨s, hs, hmax⟩ := exists_isSignCompletion_cyclicStrongSignChanges (c • v)
    rw [← hmax, ← hinv s]
    exact cyclicWeakSignChanges_le_cyclicStrongSignChanges_of_isSignCompletion ((hcomp s).mp hs)
  · obtain ⟨s, hs, hmax⟩ := exists_isSignCompletion_cyclicStrongSignChanges v
    have hu_sq : ∀ i : ℤˣ, u * (u * i) = i := fun i ↦ by
      rcases Int.units_eq_one_or u with h1 | h1 <;> simp [h1]
    rw [← hmax, ← hinv s]
    exact cyclicWeakSignChanges_le_cyclicStrongSignChanges_of_isSignCompletion
      ((hcomp (fun i ↦ u * s i)).mpr (by simpa [hu_sq] using hs))

@[simp]
theorem cyclicStrongSignChanges_neg {n : ℕ} (v : Fin n → R) :
    cyclicStrongSignChanges (-v) = cyclicStrongSignChanges v :=
  neg_one_smul R v ▸ cyclicStrongSignChanges_smul_of_ne_zero (by simp) v

end CyclicStrongOrderedRing

section AlternatingCriteria
variable {R : Type*} [Zero R] [LinearOrder R]

private lemma exists_sublist_alternating_of_le_signVariations {α : Type*} (f : α → R) :
    ∀ {l : List α} {r : ℕ},
      r ≤ List.signVariations (l.map f) → List.firstSign (l.map f) ≠ 0 →
      ∃ t : List α, List.Sublist t l ∧ t.length = r + 1 ∧
        (∀ a ∈ t, f a ≠ 0) ∧
        (∀ ht : 0 < t.length, SignType.sign (f (t[0]'ht)) = List.firstSign (l.map f)) ∧
        ∀ i (hi : i + 1 < t.length),
          SignType.sign (f t[i]) * SignType.sign (f t[i + 1]) = -1
  | [], _, _, hl => absurd List.firstSign_nil hl
  | a :: l', 0, _, hl => by
    by_cases ha : f a = 0
    · rw [List.map_cons, ha, List.firstSign_zero_cons] at hl
      obtain ⟨t, hsub, hlen, hnz, hf, halt⟩ :=
        exists_sublist_alternating_of_le_signVariations f (r := 0) (Nat.zero_le _) hl
      exact ⟨t, hsub.trans (List.sublist_cons_self a l'), hlen, hnz, fun ht ↦ by
        simpa [ha] using hf ht, halt⟩
    · refine ⟨[a], List.Sublist.cons_cons a (List.nil_sublist l'), rfl, ?_, ?_, ?_⟩
      · simpa using ha
      · intro _; simp [List.firstSign_cons_of_ne_zero _ ha]
      · intro _ hi; simp at hi
  | a :: l', r + 1, hr, hl => by
    by_cases ha : f a = 0
    · rw [List.map_cons, ha, List.signVariations_zero_cons] at hr
      rw [List.map_cons, ha, List.firstSign_zero_cons] at hl
      obtain ⟨t, hsub, hlen, hnz, hf, halt⟩ :=
        exists_sublist_alternating_of_le_signVariations f hr hl
      exact ⟨t, hsub.trans (List.sublist_cons_self a l'), hlen, hnz, fun ht ↦ by
        simpa [ha] using hf ht, halt⟩
    · rw [List.map_cons, List.signVariations_cons] at hr
      have hl' : List.firstSign (l'.map f) ≠ 0 := fun h0 ↦ by
        rw [h0, mul_zero, ite_eq_right (by decide),
          List.signVariations_eq_zero_of_forall_eq_zero (List.firstSign_eq_zero_iff.mp h0)] at hr
        omega
      by_cases hstep : r ≤ List.signVariations (l'.map f) ∧
          SignType.sign (f a) * List.firstSign (l'.map f) = -1
      · obtain ⟨t, hsub, hlen, hnz, hf, halt⟩ :=
          exists_sublist_alternating_of_le_signVariations f hstep.1 hl'
        refine ⟨a :: t, List.Sublist.cons_cons a hsub, by simp [hlen], ?_, ?_, ?_⟩
        · intro x hx; rcases List.mem_cons.mp hx with rfl | hx'; exacts [ha, hnz x hx']
        · intro _; simp [List.firstSign_cons_of_ne_zero _ ha]
        · intro i hi; cases i with
          | zero =>
            simp only [List.getElem_cons_zero, List.getElem_cons_succ, hf (by omega)]
            exact hstep.2
          | succ i => exact halt i (by simpa using hi)
      · have hr' : r + 1 ≤ List.signVariations (l'.map f) := by
          split_ifs at hr with hc
          · have : ¬ (r ≤ List.signVariations (l'.map f)) := fun h ↦ hstep ⟨h, hc⟩; omega
          · omega
        obtain ⟨t, hsub, hlen, hnz, hf, halt⟩ :=
          exists_sublist_alternating_of_le_signVariations f hr' hl'
        by_cases hsame : List.firstSign (l'.map f) = SignType.sign (f a)
        · refine ⟨t, hsub.trans (List.sublist_cons_self a l'), hlen, hnz, fun ht ↦ ?_, halt⟩
          simpa [List.firstSign_cons_of_ne_zero _ ha, hsame] using hf ht
        · have hne : SignType.sign (f a) * List.firstSign (l'.map f) = -1 := by
            have h1 := sign_ne_zero.mpr ha
            revert h1 hl' hsame
            cases SignType.sign (f a) <;> cases List.firstSign (l'.map f) <;> decide
          refine ⟨(a :: t).dropLast,
            List.Sublist.trans (List.dropLast_sublist _) (List.Sublist.cons_cons a hsub),
            by simp [hlen], ?_, ?_, ?_⟩
          · intro x hx
            rcases List.mem_cons.mp (List.mem_of_mem_dropLast hx) with rfl | hx''
            exacts [ha, hnz x hx'']
          · intro _; rw [List.getElem_dropLast (by simp [hlen])]
            simp [List.firstSign_cons_of_ne_zero _ ha]
          · intro i hi
            have hi' : i + 1 < (a :: t).dropLast.length := hi
            rw [List.length_dropLast] at hi'
            rw [List.getElem_dropLast (by omega), List.getElem_dropLast (by omega)]
            cases i with
            | zero =>
              simp only [List.getElem_cons_zero, List.getElem_cons_succ, hf (by omega)]
              exact hne
            | succ i => exact halt i (by simp only [List.length_cons] at hi'; omega)

/-- A vector has at least `2` cyclic weak sign variations iff it contains entries of both strict
signs. -/
theorem two_le_cyclicWeakSignChanges_iff {n : ℕ} (v : Fin n → R) :
    2 ≤ cyclicWeakSignChanges v ↔
      ∃ (i₀ i₁ : Fin n) (θ : ℤˣ),
        SignType.sign (v i₀) = SignType.sign (θ : ℤ) ∧
          SignType.sign (v i₁) = -SignType.sign (θ : ℤ) := by
  constructor
  · intro hle
    have hv : v ≠ 0 := by rintro rfl; simp at hle
    obtain ⟨k, hk⟩ : ∃ k : Fin n, v k ≠ 0 := by
      by_contra h; push Not at h; exact hv (funext h)
    rw [cyclicWeakSignChanges_eq_of_ne_zero v hk] at hle
    let θ : ℤˣ := unitsIntOfSign' (SignType.sign (v k))
    have hθ : SignType.sign (θ : ℤ) = SignType.sign (v k) :=
      sign_unitsIntOfSign' (sign_ne_zero.mpr hk)
    by_contra hno
    push Not at hno
    have hconst : ∀ i : Fin n, v i ≠ 0 → SignType.sign (v i) = SignType.sign (v k) := by
      intro i hi
      have h1 : SignType.sign (v i) ≠ 0 := sign_ne_zero.mpr hi
      have h2 := hno k i θ hθ.symm
      rw [hθ] at h2
      revert h1 h2
      have hk_sgn : SignType.sign (v k) ≠ 0 := sign_ne_zero.mpr hk
      revert hk_sgn
      cases SignType.sign (v k) <;> cases SignType.sign (v i) <;> decide
    have hz : List.signVariations (cyclicWrapList v k) = 0 := by
      refine list_signVariations_eq_zero_of_forall_sign (u := SignType.sign (v k)) fun x hx hx0 ↦ ?_
      simp only [cyclicWrapList, List.mem_append, List.mem_ofFn, Function.comp_apply,
        List.mem_singleton] at hx
      rcases hx with ⟨j, rfl⟩ | rfl
      · exact hconst _ hx0
      · rfl
    change List.signVariations (cyclicWrapList v k) = 0 at hz
    change 2 ≤ List.signVariations (cyclicWrapList v k) at hle
    omega
  · rintro ⟨i₀, i₁, θ, h₀, h₁⟩
    have hne₀ : v i₀ ≠ 0 := fun h ↦
      sign_unitsInt_ne_zero' θ (by rw [h, sign_zero] at h₀; exact h₀.symm)
    have hne₁ : v i₁ ≠ 0 := fun h ↦
      sign_unitsInt_ne_zero' θ (by rw [h, sign_zero] at h₁; simpa using h₁.symm)
    have hne_idx : i₀ ≠ i₁ := by
      rintro rfl
      have hs := sign_unitsInt_ne_zero' θ
      rw [h₀] at h₁
      revert hs h₁
      cases SignType.sign (θ : ℤ) <;> decide
    rw [cyclicWeakSignChanges_eq_of_ne_zero v hne₀]
    let d : Fin n := ⟨(i₁.val + n - i₀.val) % n, Nat.mod_lt _ i₀.pos⟩
    have hd_pos : 0 < d.val := by
      by_contra h0
      have hd0 : (i₁.val + n - i₀.val) % n = 0 := by dsimp [d] at h0; omega
      have heq : i₀ = i₁ := by
        ext
        rcases le_or_gt i₀.val i₁.val with hle | hgt
        · rw [show i₁.val + n - i₀.val = (i₁.val - i₀.val) + n by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)] at hd0
          omega
        · rw [Nat.mod_eq_of_lt (by omega)] at hd0
          omega
      exact hne_idx heq
    have hrot_d : (finRotate n ^ i₀.val) d = i₁ := by
      ext
      rw [Fin.coe_finRotate_pow]
      dsimp only [d]
      rw [Nat.mod_add_mod, show i₁.val + n - i₀.val + i₀.val = i₁.val + n by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt i₁.isLt]
    have hsub : List.Sublist [v i₀, v i₁, v i₀]
        (List.ofFn (v ∘ ⇑(finRotate n ^ i₀.val)) ++ [v i₀]) := by
      have hmem : v i₁ ∈ List.ofFn (fun j : Fin (n - 1) ↦
          (v ∘ ⇑(finRotate n ^ i₀.val)) ⟨j.val + 1, by omega⟩) := by
        rw [List.mem_ofFn]
        refine ⟨⟨d.val - 1, by omega⟩, ?_⟩
        simp only [Function.comp_apply]
        have hd_eq :
            (⟨d.val - 1 + 1, by rw [Nat.sub_add_cancel hd_pos]; exact d.isLt⟩ : Fin n) = d :=
          Fin.ext (Nat.sub_add_cancel hd_pos)
        rw [hd_eq, hrot_d]
      rw [cyclicWrapList_head, List.cons_append]
      refine List.Sublist.cons_cons (v i₀) ?_
      exact (List.singleton_sublist.mpr hmem).append (List.Sublist.refl [v i₀])
    have hsv2 : List.signVariations [v i₀, v i₁, v i₀] = 2 := by
      rw [List.signVariations_cons, List.signVariations_cons, List.signVariations_singleton,
        List.firstSign_cons_of_ne_zero _ hne₁, List.firstSign_singleton, add_zero, h₀, h₁]
      have hs := sign_unitsInt_ne_zero' θ
      revert hs
      cases SignType.sign (θ : ℤ) <;> decide
    have hle := list_signVariations_sublist_add hsub
    omega

/-- A vector has zero cyclic weak sign variations iff all its nonzero entries share a sign. -/
theorem cyclicWeakSignChanges_eq_zero_iff {n : ℕ} (v : Fin n → R) :
    cyclicWeakSignChanges v = 0 ↔
      ∃ θ : ℤˣ, ∀ i : Fin n, v i ≠ 0 → SignType.sign (v i) = SignType.sign (θ : ℤ) := by
  have hev := even_cyclicWeakSignChanges v
  constructor
  · intro h0
    by_cases hv : v = 0
    · subst hv; exact ⟨1, fun i hi ↦ absurd rfl hi⟩
    · obtain ⟨k, hk⟩ : ∃ k : Fin n, v k ≠ 0 := by
        by_contra h; push Not at h; exact hv (funext h)
      let θ : ℤˣ := unitsIntOfSign' (SignType.sign (v k))
      have hθ : SignType.sign (θ : ℤ) = SignType.sign (v k) :=
        sign_unitsIntOfSign' (sign_ne_zero.mpr hk)
      refine ⟨θ, fun i hi ↦ ?_⟩
      by_contra hne
      have hopp : SignType.sign (v i) = -SignType.sign (θ : ℤ) := by
        have h1 : SignType.sign (v i) ≠ 0 := sign_ne_zero.mpr hi
        have h2 : SignType.sign (θ : ℤ) ≠ 0 := sign_unitsInt_ne_zero' θ
        revert h1 h2 hne
        cases SignType.sign (v i) <;> cases SignType.sign (θ : ℤ) <;> decide
      have h2 := (two_le_cyclicWeakSignChanges_iff v).mpr ⟨k, i, θ, hθ.symm, hopp⟩
      omega
  · rintro ⟨θ, hθ⟩
    by_contra hne
    have h2 : 2 ≤ cyclicWeakSignChanges v := by obtain ⟨m, hm⟩ := hev; omega
    obtain ⟨i₀, i₁, θ', h₀, h₁⟩ := (two_le_cyclicWeakSignChanges_iff v).mp h2
    have hne₀ : v i₀ ≠ 0 := fun h ↦
      sign_unitsInt_ne_zero' θ' (by rw [h, sign_zero] at h₀; exact h₀.symm)
    have hne₁ : v i₁ ≠ 0 := fun h ↦
      sign_unitsInt_ne_zero' θ' (by rw [h, sign_zero] at h₁; simpa using h₁.symm)
    have e0 := hθ i₀ hne₀
    have e1 := hθ i₁ hne₁
    rw [e0] at h₀
    rw [e1, ← h₀] at h₁
    have hs := sign_unitsInt_ne_zero' θ
    revert hs h₁
    cases SignType.sign (θ : ℤ) <;> decide

/-- A vector has at least `4` cyclic weak sign variations iff there exist four strictly increasing
indices `i₀ < i₁ < i₂ < i₃` in `Fin n` on which the signs alternate. -/
theorem four_le_cyclicWeakSignChanges_iff {n : ℕ} (v : Fin n → R) :
    4 ≤ cyclicWeakSignChanges v ↔
      ∃ (i₀ i₁ i₂ i₃ : Fin n) (θ : ℤˣ),
        i₀ < i₁ ∧ i₁ < i₂ ∧ i₂ < i₃ ∧
          SignType.sign (v i₀) = SignType.sign (θ : ℤ) ∧
          SignType.sign (v i₁) = -SignType.sign (θ : ℤ) ∧
          SignType.sign (v i₂) = SignType.sign (θ : ℤ) ∧
          SignType.sign (v i₃) = -SignType.sign (θ : ℤ) := by
  constructor
  · intro h4
    have hv : v ≠ 0 := by rintro rfl; simp at h4
    obtain ⟨k, hk⟩ : ∃ k : Fin n, v k ≠ 0 := by
      by_contra h; push Not at h; exact hv (funext h)
    rw [cyclicWeakSignChanges_eq_of_ne_zero v hk] at h4
    let w : Fin n → R := v ∘ ⇑(finRotate n ^ k.val)
    have hw0 : w ⟨0, k.pos⟩ ≠ 0 := by simpa [w, finRotate_pow_zero_apply] using hk
    let idxs : List (Fin n) := List.finRange n ++ [⟨0, k.pos⟩]
    have hmap : idxs.map w = List.ofFn w ++ [v k] := by
      simp [idxs, w, List.ofFn_eq_map, finRotate_pow_zero_apply]
    have hfirst : List.firstSign (idxs.map w) ≠ 0 := by
      rw [hmap, cyclicWrapList_head]
      exact (List.firstSign_cons_of_ne_zero _ hk).symm ▸ sign_ne_zero.mpr hk
    obtain ⟨t, hsub, hlen, hnz, _, halt⟩ :=
      exists_sublist_alternating_of_le_signVariations w (hmap.symm ▸ h4) hfirst
    have hle_take : (t.take 4).length = 4 := by simp [hlen]
    have hsub_t4 : List.Sublist (t.take 4) (List.finRange n) := by
      rcases List.sublist_append_iff.mp hsub with ⟨a₁, a₂, heq, ha₁, ha₂⟩
      have ha₂_len : a₂.length ≤ 1 := ha₂.length_le
      have ha₁_len : a₁.length + a₂.length = 5 := by
        simpa [heq, List.length_append] using hlen
      have h4_le : 4 ≤ a₁.length := by omega
      rw [heq, List.take_append_of_le_length h4_le]
      exact (List.take_sublist 4 a₁).trans ha₁
    have htake_eq : t.take 4 =
        [t[0]'(by omega), t[1]'(by omega), t[2]'(by omega), t[3]'(by omega)] := by
      refine List.ext_getElem (by simp [hle_take]) fun i hi _ ↦ ?_
      match i with
      | 0 => simp
      | 1 => simp
      | 2 => simp
      | 3 => simp
      | _ + 4 => simp at hi
    have hpw := List.pairwise_iff_getElem.mp
      ((List.pairwise_lt_finRange n).sublist (htake_eq ▸ hsub_t4))
    have hb01 : t[0]'(by omega) < t[1]'(by omega) := hpw 0 1 (by simp) (by simp) (by decide)
    have hb12 : t[1]'(by omega) < t[2]'(by omega) := hpw 1 2 (by simp) (by simp) (by decide)
    have hb23 : t[2]'(by omega) < t[3]'(by omega) := hpw 2 3 (by simp) (by simp) (by decide)
    let b₀ : Fin n := t[0]'(by omega)
    let b₁ : Fin n := t[1]'(by omega)
    let b₂ : Fin n := t[2]'(by omega)
    let b₃ : Fin n := t[3]'(by omega)
    let c₀ : Fin n := (finRotate n ^ k.val) b₀
    let c₁ : Fin n := (finRotate n ^ k.val) b₁
    let c₂ : Fin n := (finRotate n ^ k.val) b₂
    let c₃ : Fin n := (finRotate n ^ k.val) b₃
    have hmul_neg : ∀ {a b : SignType}, a * b = -1 → b = -a := fun {a b} hab ↦ by
      cases a <;> cases b <;> simp_all
    let θ₀ : ℤˣ := unitsIntOfSign' (SignType.sign (v c₀))
    have s0 : SignType.sign (v c₀) = SignType.sign (θ₀ : ℤ) :=
      (sign_unitsIntOfSign' (sign_ne_zero.mpr (hnz b₀ (List.getElem_mem _)))).symm
    have s1 : SignType.sign (v c₁) = -SignType.sign (θ₀ : ℤ) := s0 ▸ hmul_neg (halt 0 (by omega))
    have s2 : SignType.sign (v c₂) = SignType.sign (θ₀ : ℤ) := by
      have h := hmul_neg (halt 1 (by omega))
      change SignType.sign (v c₂) = -SignType.sign (v c₁) at h; rw [h, s1, neg_neg]
    have s3 : SignType.sign (v c₃) = -SignType.sign (θ₀ : ℤ) := by
      have h := hmul_neg (halt 2 (by omega))
      change SignType.sign (v c₃) = -SignType.sign (v c₂) at h; rw [h, s2]
    have hlt_mod : ∀ {a b : Fin n}, a < b → b.val + k.val < n →
        (finRotate n ^ k.val) a < (finRotate n ^ k.val) b := fun {a b} hab hbk ↦ by
      rw [Fin.lt_def, Fin.coe_finRotate_pow, Fin.coe_finRotate_pow,
        Nat.mod_eq_of_lt (by have : a.val < b.val := hab; omega), Nat.mod_eq_of_lt hbk]
      exact Nat.add_lt_add_right hab _
    have hge_mod : ∀ {a b : Fin n}, a < b → n ≤ a.val + k.val →
        (finRotate n ^ k.val) a < (finRotate n ^ k.val) b := fun {a b} hab hak ↦ by
      rw [Fin.lt_def, Fin.coe_finRotate_pow, Fin.coe_finRotate_pow,
        show a.val + k.val = (a.val + k.val - n) + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega), show b.val + k.val = (b.val + k.val - n) + n by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have : a.val < b.val := hab; omega
    have hwrap_mod : ∀ {a b : Fin n}, b.val + k.val < n → n ≤ a.val + k.val →
        (finRotate n ^ k.val) a < (finRotate n ^ k.val) b := fun {a b} hbk hak ↦ by
      rw [Fin.lt_def, Fin.coe_finRotate_pow, Fin.coe_finRotate_pow,
        show a.val + k.val = (a.val + k.val - n) + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hbk]
      have : a.val < n := a.isLt; omega
    have hns0 : ∀ x, SignType.sign ((-θ₀ : ℤˣ) : ℤ) = -SignType.sign (θ₀ : ℤ) →
        x = SignType.sign (θ₀ : ℤ) → x = -SignType.sign ((-θ₀ : ℤˣ) : ℤ) := fun _ h1 h2 ↦ by
      rw [h1, neg_neg, h2]
    have hns1 : SignType.sign ((-θ₀ : ℤˣ) : ℤ) = -SignType.sign (θ₀ : ℤ) := by
      rw [Units.val_neg, Left.sign_neg]
    rcases lt_or_ge (b₃.val + k.val) n with h3 | h3
    · exact ⟨c₀, c₁, c₂, c₃, θ₀, hlt_mod hb01 (by have : b₁.val < b₃.val := hb12.trans hb23; omega),
        hlt_mod hb12 (by have : b₂.val < b₃.val := hb23; omega), hlt_mod hb23 h3, s0, s1, s2, s3⟩
    · rcases lt_or_ge (b₂.val + k.val) n with h2 | h2
      · exact ⟨c₃, c₀, c₁, c₂, -θ₀,
          hwrap_mod (by have : b₀.val < b₂.val := hb01.trans hb12; omega) h3,
          hlt_mod hb01 (by have : b₁.val < b₂.val := hb12; omega), hlt_mod hb12 h2,
          s3.trans hns1.symm, hns0 _ hns1 s0, s1.trans hns1.symm, hns0 _ hns1 s2⟩
      · rcases lt_or_ge (b₁.val + k.val) n with h1 | h1
        · exact ⟨c₂, c₃, c₀, c₁, θ₀, hge_mod hb23 h2,
            hwrap_mod (by have : b₀.val < b₁.val := hb01; omega)
              (by have : b₂.val < b₃.val := hb23; omega),
            hlt_mod hb01 h1, s2, s3, s0, s1⟩
        · rcases lt_or_ge (b₀.val + k.val) n with h0 | h0
          · exact ⟨c₁, c₂, c₃, c₀, -θ₀, hge_mod hb12 h1,
              hge_mod hb23 (by have : b₁.val < b₂.val := hb12; omega),
              hwrap_mod h0 (by have : b₁.val < b₃.val := hb12.trans hb23; omega),
              s1.trans hns1.symm, hns0 _ hns1 s2, s3.trans hns1.symm, hns0 _ hns1 s0⟩
          · exact ⟨c₀, c₁, c₂, c₃, θ₀, hge_mod hb01 h0,
              hge_mod hb12 (by have : b₀.val < b₁.val := hb01; omega),
              hge_mod hb23 (by have : b₀.val < b₂.val := hb01.trans hb12; omega), s0, s1, s2, s3⟩
  · rintro ⟨i₀, i₁, i₂, i₃, θ, h01, h12, h23, s0, s1, s2, s3⟩
    have hne₀ : v i₀ ≠ 0 := fun h ↦
      sign_unitsInt_ne_zero' θ (by rw [h, sign_zero] at s0; exact s0.symm)
    have hne₁ : v i₁ ≠ 0 := fun h ↦
      sign_unitsInt_ne_zero' θ (by rw [h, sign_zero] at s1; simpa using s1.symm)
    have hne₂ : v i₂ ≠ 0 := fun h ↦
      sign_unitsInt_ne_zero' θ (by rw [h, sign_zero] at s2; exact s2.symm)
    have hne₃ : v i₃ ≠ 0 := fun h ↦
      sign_unitsInt_ne_zero' θ (by rw [h, sign_zero] at s3; simpa using s3.symm)
    rw [cyclicWeakSignChanges_eq_of_ne_zero v hne₀]
    let d₁ : Fin (n - 1) := ⟨i₁.val - i₀.val - 1, by omega⟩
    let d₂ : Fin (n - 1) := ⟨i₂.val - i₀.val - 1, by omega⟩
    let d₃ : Fin (n - 1) := ⟨i₃.val - i₀.val - 1, by omega⟩
    have hrot : ∀ m (hm2 : m + i₀.val < n),
        (v ∘ ⇑(finRotate n ^ i₀.val)) ⟨m, by omega⟩ = v ⟨i₀.val + m, by omega⟩ := by
      intro m hm2; simp only [Function.comp_apply]; congr 1; ext
      rw [Fin.coe_finRotate_pow]; dsimp; rw [Nat.mod_eq_of_lt (by omega), Nat.add_comm]
    have hsub : List.Sublist [v i₀, v i₁, v i₂, v i₃, v i₀]
        (List.ofFn (v ∘ ⇑(finRotate n ^ i₀.val)) ++ [v i₀]) := by
      rw [cyclicWrapList_head, List.cons_append]
      refine List.Sublist.cons_cons (v i₀) ?_
      have hidx_sub : List.Sublist [d₁, d₂, d₃] (List.finRange (n - 1)) := by
        have h12' : d₁ < d₂ := by simp [Fin.lt_def, d₁, d₂]; omega
        have h13' : d₁ < d₃ := by simp [Fin.lt_def, d₁, d₃]; omega
        have h23' : d₂ < d₃ := by simp [Fin.lt_def, d₂, d₃]; omega
        refine pairwise_lt_sublist_of_subset (by simp [h12', h13', h23'])
          (List.pairwise_lt_finRange _) fun _ _ ↦ List.mem_finRange _
      have hmap_sub := hidx_sub.map fun j : Fin (n - 1) ↦
        (v ∘ ⇑(finRotate n ^ i₀.val)) ⟨j.val + 1, by omega⟩
      rw [← List.ofFn_eq_map] at hmap_sub
      have hmap_eq : [d₁, d₂, d₃].map (fun j : Fin (n - 1) ↦
          (v ∘ ⇑(finRotate n ^ i₀.val)) ⟨j.val + 1, by omega⟩) = [v i₁, v i₂, v i₃] := by
        simp only [List.map_cons, List.map_nil]
        refine congrArg₂ List.cons
          (by rw [hrot (d₁.val + 1) (by dsimp [d₁]; omega)]; congr 1; ext; dsimp [d₁]; omega)
          (congrArg₂ List.cons
            (by rw [hrot (d₂.val + 1) (by dsimp [d₂]; omega)]; congr 1; ext; dsimp [d₂]; omega)
            (congrArg₂ List.cons
              (by rw [hrot (d₃.val + 1) (by dsimp [d₃]; omega)]; congr 1; ext; dsimp [d₃]; omega)
              rfl))
      rw [hmap_eq] at hmap_sub
      exact hmap_sub.append (List.Sublist.refl [v i₀])
    have hsv4 : List.signVariations [v i₀, v i₁, v i₂, v i₃, v i₀] = 4 := by
      simp only [List.signVariations_cons, List.firstSign_cons_of_ne_zero _ hne₁,
        List.firstSign_cons_of_ne_zero _ hne₂, List.firstSign_cons_of_ne_zero _ hne₃,
        List.firstSign_singleton, List.firstSign_nil, List.signVariations_nil, s0, s1, s2, s3]
      rcases Int.units_eq_one_or θ with rfl | rfl <;> decide
    have hle := list_signVariations_sublist_add hsub
    omega

end AlternatingCriteria

end CyclicStrong

end Matrix
