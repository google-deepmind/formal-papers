module

public import PaperLib.Combinatorics.Matroid.TuttePolynomial

import Mathlib.Algebra.BigOperators.Fin

/-!
# Tutte Polynomial Nonnegativity, Monotonicity, and Uniform Matroid Formula

Establishes coefficient nonnegativity and orthant monotonicity of `Matroid.tuttePoly` on arbitrary
finite matroids without any linear-order assumption on the ground type, characterizes looplessness
and colooplessness for uniform matroids `Matroid.unif`, and derives the closed-form bivariate Tutte
polynomial and specializations of `Matroid.unif r n`.

## Main declarations

- `Matroid.tuttePoly_coeff_nonneg`, `Matroid.aeval_tuttePoly_nonneg`,
  `Matroid.aeval_tuttePoly_mono`: coefficient nonnegativity and nonnegative-orthant monotonicity
  of `Matroid.tuttePoly` over any partially ordered commutative ring.
- `Matroid.unif_isLoop_iff`, `Matroid.unif_loopless_iff`, `Matroid.unif_dual_loopless_iff`:
  loop, looplessness, and dual-looplessness characterizations of `Matroid.unif`.
- `Matroid.unif_zero_tuttePoly`, `Matroid.unif_tuttePoly_of_le`, `Matroid.unif_self_tuttePoly`,
  `Matroid.unif_tuttePoly_eq`, `Matroid.unif_aeval_tuttePoly_eq`,
  `Matroid.unif_aeval_tuttePoly_zero_right`, `Matroid.unif_aeval_tuttePoly_zero_left`,
  `Matroid.unif_aeval_tuttePoly_split`, `Matroid.unif_eval_one_one_tuttePoly`,
  `Matroid.unif_aeval_one_one_tuttePoly`: closed-form Tutte polynomial of `Matroid.unif` and its
  evaluations.
- `Matroid.unif_two_four_aeval_tuttePoly`, `Matroid.unif_zero_one_isLoop`,
  `Matroid.unif_one_one_isColoop`: concrete evaluation and sharpness witnesses.

## References

* Joseph P. S. Kung, *Inconsequential results on the Merino-Welsh conjecture for Tutte
  polynomials*, arXiv:2105.01825 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set Function

namespace Matroid

/-! ### 1. Tutte Polynomial Nonnegativity and Monotonicity -/

section TutteNonnegMono

variable {α : Type*} {M : Matroid α}

/-- Every coefficient of the Tutte polynomial of a finite matroid `M` is nonnegative, proved
directly by deletion-contraction induction without requiring a linear order on `α`. -/
theorem tuttePoly_coeff_nonneg [M.Finite] (m : Fin 2 →₀ ℕ) :
    0 ≤ M.tuttePoly.coeff m := by
  suffices ∀ (n : ℕ) (M : Matroid α) [M.Finite], M.E.ncard ≤ n →
      ∀ m : Fin 2 →₀ ℕ, 0 ≤ M.tuttePoly.coeff m from
    this M.E.ncard M le_rfl m
  intro n
  induction n with
  | zero =>
    intro M _ h0 m
    have hE : M.E = ∅ := (ncard_eq_zero M.ground_finite).mp (by omega)
    rw [ground_eq_empty_iff.mp hE, emptyOn_tuttePoly, MvPolynomial.coeff_one]
    split_ifs <;> norm_num
  | succ n ih =>
    intro M _ hle m
    rcases eq_or_lt_of_le hle with hcard | hlt
    · obtain ⟨e, he⟩ := nonempty_of_ncard_ne_zero (s := M.E) (by omega)
      have hdel_lt : (M ＼ {e}).E.ncard < n + 1 := by
        have h := ncard_sdiff_singleton_add_one he M.ground_finite
        rw [delete_ground]; omega
      have hcon_lt : (M ／ {e}).E.ncard < n + 1 := by
        have h := ncard_sdiff_singleton_add_one he M.ground_finite
        rw [contract_ground]; omega
      by_cases hl : M.IsLoop e
      · rw [hl.tuttePoly_eq, MvPolynomial.coeff_X_mul']
        split_ifs
        · exact ih (M ＼ {e}) (Nat.lt_succ_iff.mp hdel_lt) _
        · exact le_rfl
      · by_cases hc : M.IsColoop e
        · rw [hc.tuttePoly_eq, MvPolynomial.coeff_X_mul']
          split_ifs
          · exact ih (M ／ {e}) (Nat.lt_succ_iff.mp hcon_lt) _
          · exact le_rfl
        · rw [tuttePoly_eq_add_of_not_isLoop_of_not_isColoop he hl hc,
            AddMonoidAlgebra.coeff_add, add_apply]
          exact add_nonneg (ih (M ＼ {e}) (Nat.lt_succ_iff.mp hdel_lt) m)
            (ih (M ／ {e}) (Nat.lt_succ_iff.mp hcon_lt) m)
    · exact ih M (Nat.lt_succ_iff.mp hlt) m

private lemma aeval_fin2_eq_sum {R : Type*} [CommRing R] (p : MvPolynomial (Fin 2) ℤ) (x y : R) :
    MvPolynomial.aeval ![x, y] p =
      ∑ m ∈ p.support, (p.coeff m : R) * (x ^ m 0 * y ^ m 1) := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_monomial, eq_intCast]
  congr 1
  rw [Finsupp.prod_of_support_subset m (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
    Fin.prod_univ_two]
  simp

/-- Evaluating `M.tuttePoly` at nonnegative elements `(x, y)` of any partially ordered commutative
ring yields a nonnegative value. -/
theorem aeval_tuttePoly_nonneg {R : Type*} [CommRing R] [PartialOrder R] [IsOrderedRing R]
    [M.Finite] {x y : R} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ MvPolynomial.aeval ![x, y] M.tuttePoly := by
  rw [aeval_fin2_eq_sum]
  refine Finset.sum_nonneg fun m _ ↦ mul_nonneg (Int.cast_nonneg (tuttePoly_coeff_nonneg m)) ?_
  exact mul_nonneg (pow_nonneg hx _) (pow_nonneg hy _)

/-- Evaluating `M.tuttePoly` is monotone on the nonnegative orthant of any partially ordered
commutative ring. -/
theorem aeval_tuttePoly_mono {R : Type*} [CommRing R] [PartialOrder R] [IsOrderedRing R]
    [M.Finite] {x₁ x₂ y₁ y₂ : R} (hx₁ : 0 ≤ x₁) (hy₁ : 0 ≤ y₁) (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) :
    MvPolynomial.aeval ![x₁, y₁] M.tuttePoly ≤ MvPolynomial.aeval ![x₂, y₂] M.tuttePoly := by
  rw [aeval_fin2_eq_sum, aeval_fin2_eq_sum]
  refine Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left ?_
    (Int.cast_nonneg (tuttePoly_coeff_nonneg m))
  exact mul_le_mul (pow_le_pow_left₀ hx₁ hx _) (pow_le_pow_left₀ hy₁ hy _)
    (pow_nonneg hy₁ _) (pow_nonneg (hx₁.trans hx) _)

end TutteNonnegMono

/-! ### 2. Looplessness and Colooplessness of Uniform Matroids -/

section UniformLoopless

/-- An element `e : Fin n` is a loop of `unif r n` if and only if `r = 0`. -/
theorem unif_isLoop_iff {r n : ℕ} {e : Fin n} : (unif r n).IsLoop e ↔ r = 0 := by
  rw [← singleton_dep, dep_iff, unif_indep_iff, unif_ground, and_iff_left (subset_univ _),
    encard_singleton, ← Nat.cast_one, Nat.cast_le]
  omega

/-- The uniform matroid `unif r n` is loopless if and only if `n = 0` or `0 < r`. -/
theorem unif_loopless_iff {r n : ℕ} : (unif r n).Loopless ↔ n = 0 ∨ 0 < r := by
  rw [loopless_iff_forall_not_isLoop]
  simp only [unif_ground, mem_univ, forall_true_left, unif_isLoop_iff]
  constructor
  · intro h
    by_cases hn : n = 0
    · exact Or.inl hn
    · exact Or.inr (Nat.pos_of_ne_zero (h ⟨0, Nat.pos_of_ne_zero hn⟩))
  · rintro (rfl | hr) e
    · exact Fin.elim0 e
    · omega

/-- For `r ≤ n`, the dual `(unif r n)✶` is loopless if and only if `n = 0` or `r < n`. -/
theorem unif_dual_loopless_iff {r n : ℕ} (hr : r ≤ n) :
    (unif r n)✶.Loopless ↔ n = 0 ∨ r < n := by
  rw [unif_dual_eq hr, unif_loopless_iff]
  omega

end UniformLoopless

/-! ### 3. Closed-Form Tutte Polynomial of Uniform Matroids -/

section UniformTutte

/-- The Tutte polynomial of the rank-`0` uniform matroid `unif 0 n` is `y ^ n`. -/
@[simp] theorem unif_zero_tuttePoly (n : ℕ) :
    (unif 0 n).tuttePoly = (MvPolynomial.X 1) ^ n := by
  induction n with
  | zero =>
    have hE : (unif 0 0).E = ∅ := by ext x; exact Fin.elim0 x
    rw [ground_eq_empty_iff.mp hE, emptyOn_tuttePoly, pow_zero]
  | succ n ih =>
    have hl : (unif 0 (n + 1)).IsLoop (0 : Fin (n + 1)) := unif_isLoop_iff.mpr rfl
    rw [hl.tuttePoly_eq, (unifDeleteElemIso 0 n 0).tuttePoly_eq, ih, pow_succ']

/-- For `n ≤ r`, the Tutte polynomial of `unif r n` is `x ^ n`. -/
theorem unif_tuttePoly_of_le {r n : ℕ} (hn : n ≤ r) :
    (unif r n).tuttePoly = (MvPolynomial.X 0) ^ n := by
  induction n with
  | zero =>
    have hE : (unif r 0).E = ∅ := by ext x; exact Fin.elim0 x
    rw [ground_eq_empty_iff.mp hE, emptyOn_tuttePoly, pow_zero]
  | succ n ih =>
    have hc : (unif r (n + 1)).IsColoop (0 : Fin (n + 1)) := by
      rw [← dual_isLoop_iff_isColoop, unif_def,
        unifOn_eq_freeOn (by simpa using Nat.cast_le.mpr hn),
        freeOn_dual_eq, loopyOn_isLoop_iff]
      exact mem_univ _
    rw [hc.tuttePoly_eq_deleteElem, (unifDeleteElemIso r n 0).tuttePoly_eq,
      ih (Nat.le_of_succ_le hn), pow_succ']

/-- The Tutte polynomial of the free uniform matroid `unif n n` is `x ^ n`. -/
@[simp] theorem unif_self_tuttePoly (n : ℕ) :
    (unif n n).tuttePoly = (MvPolynomial.X 0) ^ n :=
  unif_tuttePoly_of_le le_rfl

private lemma unif_tuttePoly_step {r m : ℕ} (hr : 0 < r) (hrm : r ≤ m) :
    (unif r (m + 1)).tuttePoly = (unif r m).tuttePoly + (unif (r - 1) m).tuttePoly := by
  let e0 : Fin (m + 1) := 0
  have hl : ¬ (unif r (m + 1)).IsLoop e0 := by rw [unif_isLoop_iff]; omega
  have hc : ¬ (unif r (m + 1)).IsColoop e0 := by
    rw [← dual_isLoop_iff_isColoop, unif_dual_eq (by omega), unif_isLoop_iff]; omega
  obtain ⟨r', hr'⟩ := Nat.exists_eq_add_of_le' hr
  have hcon : ((unif r (m + 1)) ／ {e0}).Iso (unif (r - 1) m) := by
    subst hr'
    simpa [Nat.add_sub_cancel] using unifContractElemIso r' m e0
  rw [tuttePoly_eq_add_of_not_isLoop_of_not_isColoop (mem_univ e0) hl hc,
    (unifDeleteElemIso r m e0).tuttePoly_eq, hcon.tuttePoly_eq]

private lemma sum_Icc_split_top {α : Type*} [AddCommMonoid α] (f : ℕ → α) {k : ℕ} (hk : 1 ≤ k) :
    ∑ i ∈ Finset.Icc 1 k, f i = (∑ i ∈ Finset.Icc 1 (k - 1), f i) + f k := by
  conv_lhs => rw [← Nat.sub_add_cancel hk]
  rw [Finset.sum_Icc_succ_top (by omega), Nat.sub_add_cancel hk]

private lemma sum_Icc_pascal_x0 (r m : ℕ) (hr : 1 < r) (hrm : r < m) :
    (∑ i ∈ Finset.Icc 1 r,
        (Nat.choose (m - i - 1) (m - r - 1) : MvPolynomial (Fin 2) ℤ) * MvPolynomial.X 0 ^ i) +
      ∑ i ∈ Finset.Icc 1 (r - 1),
        (Nat.choose (m - i - 1) (m - (r - 1) - 1) : MvPolynomial (Fin 2) ℤ) *
          MvPolynomial.X 0 ^ i =
      ∑ i ∈ Finset.Icc 1 r,
        (Nat.choose ((m + 1) - i - 1) ((m + 1) - r - 1) : MvPolynomial (Fin 2) ℤ) *
          MvPolynomial.X 0 ^ i := by
  rw [sum_Icc_split_top _ hr.le, sum_Icc_split_top _ hr.le, add_right_comm,
    ← Finset.sum_add_distrib]
  have htop :
      (Nat.choose (m - r - 1) (m - r - 1) : MvPolynomial (Fin 2) ℤ) * MvPolynomial.X 0 ^ r =
        (Nat.choose ((m + 1) - r - 1) ((m + 1) - r - 1) : MvPolynomial (Fin 2) ℤ) *
          MvPolynomial.X 0 ^ r := by
    rw [Nat.choose_self, Nat.choose_self]
  rw [htop]
  refine congr_arg₂ (· + ·) (Finset.sum_congr rfl fun i hi ↦ ?_) rfl
  obtain ⟨hi1, hir⟩ := Finset.mem_Icc.mp hi
  have h1 : m - i - 1 + 1 = (m + 1) - i - 1 := by omega
  have h2 : m - r - 1 + 1 = m - (r - 1) - 1 := by omega
  have h3 : (m + 1) - r - 1 = m - (r - 1) - 1 := by omega
  rw [← add_mul, ← Nat.cast_add, ← h2,
    (Nat.choose_succ_succ (m - i - 1) (m - r - 1)).symm, Nat.succ_eq_add_one,
    Nat.succ_eq_add_one, h1, h2, h3]

private lemma sum_Icc_pascal_x1 (r m : ℕ) (hr : 1 < r) (hrm : r < m) :
    (∑ j ∈ Finset.Icc 1 (m - r),
        (Nat.choose (m - j - 1) (r - 1) : MvPolynomial (Fin 2) ℤ) * MvPolynomial.X 1 ^ j) +
      ∑ j ∈ Finset.Icc 1 (m - (r - 1)),
        (Nat.choose (m - j - 1) ((r - 1) - 1) : MvPolynomial (Fin 2) ℤ) *
          MvPolynomial.X 1 ^ j =
      ∑ j ∈ Finset.Icc 1 ((m + 1) - r),
        (Nat.choose ((m + 1) - j - 1) (r - 1) : MvPolynomial (Fin 2) ℤ) *
          MvPolynomial.X 1 ^ j := by
  rw [sum_Icc_split_top _ (by omega : 1 ≤ m - (r - 1)),
    sum_Icc_split_top _ (by omega : 1 ≤ (m + 1) - r),
    show m - (r - 1) - 1 = m - r by omega, show (m + 1) - r - 1 = m - r by omega,
    ← add_assoc, ← Finset.sum_add_distrib]
  have htop :
      (Nat.choose (m - (m - (r - 1)) - 1) ((r - 1) - 1) : MvPolynomial (Fin 2) ℤ) *
          MvPolynomial.X 1 ^ (m - (r - 1)) =
        (Nat.choose ((m + 1) - ((m + 1) - r) - 1) (r - 1) : MvPolynomial (Fin 2) ℤ) *
          MvPolynomial.X 1 ^ ((m + 1) - r) := by
    rw [show m - (m - (r - 1)) - 1 = r - 2 by omega,
      show (r - 1) - 1 = r - 2 by omega, Nat.choose_self,
      show (m + 1) - ((m + 1) - r) - 1 = r - 1 by omega, Nat.choose_self,
      show m - (r - 1) = (m + 1) - r by omega]
  rw [htop]
  refine congr_arg₂ (· + ·) (Finset.sum_congr rfl fun j hj ↦ ?_) rfl
  obtain ⟨hj1, hjr⟩ := Finset.mem_Icc.mp hj
  have h1 : m - j - 1 + 1 = (m + 1) - j - 1 := by omega
  have h2 : (r - 1) - 1 + 1 = r - 1 := by omega
  have hchoose : Nat.choose (m - j - 1) (r - 1) + Nat.choose (m - j - 1) ((r - 1) - 1) =
      Nat.choose ((m + 1) - j - 1) (r - 1) := by
    rw [add_comm, ← h1, ← h2]
    exact (Nat.choose_succ_succ (m - j - 1) ((r - 1) - 1)).symm
  rw [← add_mul, ← Nat.cast_add, hchoose]

/-- Closed-form bivariate Tutte polynomial of a nondegenerate uniform matroid `unif r n` with
`0 < r < n`:
`T_{U_{r,n}}(x, y) = ∑_{i=1}^r C(n - i - 1, n - r - 1) x^i + ∑_{j=1}^{n-r} C(n - j - 1, r - 1) y^j`.
-/
theorem unif_tuttePoly_eq {r n : ℕ} (hr : 0 < r) (hrn : r < n) :
    (unif r n).tuttePoly =
      ∑ i ∈ Finset.Icc 1 r,
        (Nat.choose (n - i - 1) (n - r - 1) : MvPolynomial (Fin 2) ℤ) * MvPolynomial.X 0 ^ i +
      ∑ j ∈ Finset.Icc 1 (n - r),
        (Nat.choose (n - j - 1) (r - 1) : MvPolynomial (Fin 2) ℤ) * MvPolynomial.X 1 ^ j := by
  induction n generalizing r with
  | zero => omega
  | succ m ih =>
    rw [unif_tuttePoly_step hr (Nat.lt_succ_iff.mp hrn)]
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hr) with rfl | hr1
    · rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hrn) with rfl | hm1
      · simp
      · rw [ih (by omega) hm1, unif_zero_tuttePoly]
        simp only [Nat.sub_self, Finset.Icc_self, Finset.sum_singleton, Nat.choose_zero_right,
          Nat.cast_one, one_mul, pow_one, Nat.choose_self, Nat.add_sub_cancel]
        rw [add_assoc, sum_Icc_split_top (fun j ↦ MvPolynomial.X 1 ^ j) (by omega : 1 ≤ m),
          show m - Nat.succ 0 = m - 1 from rfl]
    · rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hrn) with rfl | hrm
      · rw [unif_self_tuttePoly, ih (by omega) (by omega)]
        simp only [Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, one_mul,
          show (r + 1) - r = 1 by omega, Finset.Icc_self, Finset.sum_singleton, pow_one,
          Nat.add_sub_cancel, Nat.choose_self, show r - (r - 1) = 1 by omega]
        rw [← add_assoc, add_comm (MvPolynomial.X 0 ^ r),
          ← sum_Icc_split_top (fun i ↦ MvPolynomial.X 0 ^ i) hr]
      · rw [ih hr hrm, ih (by omega) (by omega), add_add_add_comm,
          sum_Icc_pascal_x0 r m hr1 hrm, sum_Icc_pascal_x1 r m hr1 hrm]

/-- Evaluation of `(unif r n).tuttePoly` at `(x, y)` in any commutative ring `R` for `0 < r < n`. -/
theorem unif_aeval_tuttePoly_eq {R : Type*} [CommRing R] {r n : ℕ} (hr : 0 < r) (hrn : r < n)
    (x y : R) :
    MvPolynomial.aeval ![x, y] (unif r n).tuttePoly =
      ∑ i ∈ Finset.Icc 1 r, (Nat.choose (n - i - 1) (n - r - 1) : R) * x ^ i +
      ∑ j ∈ Finset.Icc 1 (n - r), (Nat.choose (n - j - 1) (r - 1) : R) * y ^ j := by
  rw [unif_tuttePoly_eq hr hrn]
  simp

/-- Specialization of `(unif r n).tuttePoly` along `y = 0` for `0 < r < n`. -/
theorem unif_aeval_tuttePoly_zero_right {R : Type*} [CommRing R] {r n : ℕ}
    (hr : 0 < r) (hrn : r < n) (x : R) :
    MvPolynomial.aeval ![x, 0] (unif r n).tuttePoly =
      ∑ i ∈ Finset.Icc 1 r, (Nat.choose (n - i - 1) (n - r - 1) : R) * x ^ i := by
  rw [unif_aeval_tuttePoly_eq hr hrn]
  have hzero : ∑ j ∈ Finset.Icc 1 (n - r), (Nat.choose (n - j - 1) (r - 1) : R) * (0 : R) ^ j = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      rw [zero_pow (by have := (Finset.mem_Icc.mp hj).1; omega), mul_zero]
  rw [hzero, add_zero]

/-- Specialization of `(unif r n).tuttePoly` along `x = 0` via Whitney duality for `0 < r < n`. -/
theorem unif_aeval_tuttePoly_zero_left {R : Type*} [CommRing R] {r n : ℕ}
    (hr : 0 < r) (hrn : r < n) (y : R) :
    MvPolynomial.aeval ![0, y] (unif r n).tuttePoly =
      MvPolynomial.aeval ![y, 0] (unif (n - r) n).tuttePoly := by
  rw [unif_aeval_tuttePoly_eq hr hrn, unif_aeval_tuttePoly_zero_right (by omega) (by omega)]
  have hzero : ∑ i ∈ Finset.Icc 1 r, (Nat.choose (n - i - 1) (n - r - 1) : R) * (0 : R) ^ i = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      rw [zero_pow (by have := (Finset.mem_Icc.mp hi).1; omega), mul_zero]
  rw [hzero, zero_add]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show n - (n - r) - 1 = r - 1 by omega]

/-- Additive splitting `T_{U_{r,n}}(x, y) = T_{U_{r,n}}(x, 0) + T_{U_{r,n}}(0, y)` for
`0 < r < n`. -/
theorem unif_aeval_tuttePoly_split {R : Type*} [CommRing R] {r n : ℕ}
    (hr : 0 < r) (hrn : r < n) (x y : R) :
    MvPolynomial.aeval ![x, y] (unif r n).tuttePoly =
      MvPolynomial.aeval ![x, 0] (unif r n).tuttePoly +
        MvPolynomial.aeval ![0, y] (unif r n).tuttePoly := by
  rw [unif_aeval_tuttePoly_eq hr hrn, unif_aeval_tuttePoly_zero_right hr hrn,
    unif_aeval_tuttePoly_zero_left hr hrn, unif_aeval_tuttePoly_zero_right (by omega) (by omega)]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show n - (n - r) - 1 = r - 1 by omega]

/-- Evaluating `(unif r n).tuttePoly` at `(1, 1)` counts the `r`-element bases `Nat.choose n r` for
`r ≤ n`. -/
theorem unif_eval_one_one_tuttePoly {r n : ℕ} (hr : r ≤ n) :
    MvPolynomial.eval ![1, 1] (unif r n).tuttePoly = Nat.choose n r := by
  rw [eval_one_one_tuttePoly]
  have hset : {B : Set (Fin n) | (unif r n).IsBase B} =
      (fun s : Finset (Fin n) ↦ (s : Set (Fin n))) ''
        ((Finset.powersetCard r Finset.univ : Finset (Finset (Fin n))) : Set (Finset (Fin n))) := by
    ext B
    simp only [Set.mem_ofPred_eq, unif_isBase_iff hr, mem_image, Finset.mem_coe,
      Finset.mem_powersetCard, Finset.subset_univ, true_and]
    constructor
    · intro hB
      refine ⟨B.toFinite.toFinset, ?_, by simp⟩
      rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, ncard_def, hB, ENat.toNat_natCast]
    · rintro ⟨s, hs, rfl⟩
      rw [← (Finset.finite_toSet s).cast_ncard_eq, Set.ncard_coe_finset, hs]
  rw [hset, ncard_image_of_injective _ Finset.coe_injective, ncard_coe_finset,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Ring-polymorphic evaluation of `(unif r n).tuttePoly` at `(1, 1)` equals `(Nat.choose n r : R)`
for `r ≤ n`. -/
theorem unif_aeval_one_one_tuttePoly {R : Type*} [CommRing R] {r n : ℕ} (hr : r ≤ n) :
    MvPolynomial.aeval ![1, 1] (unif r n).tuttePoly = (Nat.choose n r : R) := by
  have h1 : (fun i : Fin 2 ↦ (algebraMap ℤ R) ((![1, 1] : Fin 2 → ℤ) i)) = ![1, 1] := by
    ext i; fin_cases i <;> simp
  have hhom := MvPolynomial.hom_eval₂ (unif r n).tuttePoly (RingHom.id ℤ) (algebraMap ℤ R) ![1, 1]
  rw [RingHom.comp_id, h1] at hhom
  change algebraMap ℤ R (MvPolynomial.eval ![1, 1] (unif r n).tuttePoly) =
    MvPolynomial.aeval ![1, 1] (unif r n).tuttePoly at hhom
  rw [← hhom, unif_eval_one_one_tuttePoly hr, map_natCast]

/-! #### Positive and Sharpness Witnesses -/

/-- Explicit evaluation witness for `U_{2,4}`: `T_{U_{2,4}}(x, y) = x^2 + 2x + 2y + y^2`. -/
theorem unif_two_four_aeval_tuttePoly {R : Type*} [CommRing R] (x y : R) :
    MvPolynomial.aeval ![x, y] (unif 2 4).tuttePoly = x ^ 2 + 2 * x + 2 * y + y ^ 2 := by
  rw [unif_aeval_tuttePoly_eq (by omega) (by omega),
    show Finset.Icc 1 2 = {1, 2} by decide, show 4 - 2 = 2 by omega]
  simp only [Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), Nat.reduceSub]
  norm_num
  ring

/-- Sharpness witness for `0 < r`: `unif 0 1` has a loop and is not loopless. -/
theorem unif_zero_one_isLoop : (unif 0 1).IsLoop 0 ∧ ¬ (unif 0 1).Loopless := by
  refine ⟨unif_isLoop_iff.mpr rfl, ?_⟩
  rw [unif_loopless_iff]
  omega

/-- Sharpness witness for `r < n`: `unif 1 1` has a coloop and its dual is not loopless. -/
theorem unif_one_one_isColoop : (unif 1 1).IsColoop 0 ∧ ¬ (unif 1 1)✶.Loopless := by
  refine ⟨?_, ?_⟩
  · rw [← dual_isLoop_iff_isColoop, unif_dual_eq le_rfl, unif_isLoop_iff]
  · rw [unif_dual_loopless_iff le_rfl]
    omega

end UniformTutte

end Matroid
