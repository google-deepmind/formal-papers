module

public import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Powers of Triangular Matrices: Binomial Domination and Polynomial-Exponential Representation

This module develops two complementary structural theorems for powers `M ^ n` of finite square
triangular and DAG-supported matrices, placed in canonical Mathlib `namespace Matrix`:

1. **Truncated binomial-power majorants and DAG / upper-triangular row-sum domination**:
   Defines `Matrix.triangularBinomBound R h n ρ μ` as the truncated binomial sum
   `∑ m ∈ range (h + 1), (n.choose m : R) * μ ^ m * ρ ^ (n - m)` over an arbitrary semiring `R`,
   establishes its boundary values, height-step splitting, full binomial stabilization, Pascal
   recurrence, nonnegativity, and height monotonicity, and proves the general strict-descent
   row-sum bound over any ordered commutative ring
   (`Matrix.sum_pow_apply_le_triangularBinomBound`) together with its specializations to
   `Matrix.IsUpperTriangular` on finite linearly ordered types and `Fin m`.
2. **Exact polynomial-exponential representation of upper-triangular matrix powers**:
   Over any field `K` of characteristic zero and any upper-triangular matrix
   `M : Matrix (Fin m) (Fin m) K` (as well as on any finite linearly ordered index type `ι`),
   proves that for every `(i, j)` there exists a finite family of polynomials `p : K → K[X]` of
   degree `< m` supported on `M.diagSet \ {0}` and a finite initial correction `c : Fin m → K`
   such that
   `(M ^ n) i j = (∑ λ ∈ M.diagSet \ {0}, (p λ).eval (n : K) * λ ^ n) +`
   `if h : n < m then c ⟨n, h⟩ else 0`
   for **all** `n : ℕ`, yielding the pure polynomial-exponential formula
   `(M ^ n) i j = ∑ λ ∈ M.diagSet, (p λ).eval (n : K) * λ ^ n` for all `m ≤ n`, together with
   bounded integer-diagonal specializations over `ℚ` (`Finset.range (D + 1)`).
3. **Concrete `[Nontrivial]` witnesses**:
   Includes a `3 × 3` upper-triangular integer matrix with non-uniform diagonal entries witnessing
   binomial domination, and the explicit `3 × 3` Jordan-zero-tail matrix
   `[[0, 1, 0], [0, 0, 1], [0, 0, 2]]` over `ℚ` witnessing exact polynomial-exponential
   representation for `3 ≤ n` and sharpness of the threshold `m ≤ n` at `n = 1`.

## Main declarations

* `Matrix.triangularBinomBound`, `Matrix.triangularBinomBound_def`,
  `Matrix.triangularBinomBound_zero_left`, `Matrix.triangularBinomBound_zero_right`,
  `Matrix.triangularBinomBound_zero_mu`, `Matrix.triangularBinomBound_succ_height`,
  `Matrix.triangularBinomBound_eq_add_pow_of_le`, `Matrix.triangularBinomBound_pascal`,
  `Matrix.triangularBinomBound_nonneg`, `Matrix.triangularBinomBound_mono_height`
* `Matrix.pow_apply_eq_zero_of_not_mem`, `Matrix.sum_pow_apply_le_triangularBinomBound`,
  `Matrix.sum_pow_apply_le_triangularBinomBound_of_le`,
  `Matrix.sum_pow_apply_le_triangularBinomBound_of_isUpperTriangular`,
  `Matrix.univ_sum_pow_apply_le_triangularBinomBound_of_isUpperTriangular`,
  `Matrix.fin_sum_pow_apply_le_triangularBinomBound_of_isUpperTriangular`
* `Matrix.diagSet`, `Matrix.diagSet_def`, `Matrix.mem_diagSet`
* `Matrix.exists_poly_exp_pow_apply_all`, `Matrix.exists_poly_exp_pow_apply_of_le`,
  `Matrix.exists_poly_exp_pow_apply_of_linearOrder`,
  `Matrix.exists_poly_exp_int_pow_apply_range`
* `Matrix.triNonUnifInt3`, `Matrix.triNonUnifInt3_witness`,
  `Matrix.jordanZeroTailRat3`, `Matrix.jordanZeroTailRat3_witness`

## References

* Toufik Mansour, Reza Rastegar, *Pattern occurrences in $k$-ary words revisited: a few new and
  old observations*, arXiv:2102.00443 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset Polynomial

namespace Matrix

/-! ### 1. Truncated binomial-power majorant and algebraic properties -/

section BinomBound

/-- Truncated binomial-power majorant
`∑ m ∈ Finset.range (h + 1), (n.choose m : R) * μ ^ m * ρ ^ (n - m)` bounding the `n`-th power
row sums of nonnegative matrices admitting a strict off-diagonal height function of height `h`. -/
def triangularBinomBound (R : Type*) [Semiring R] (h n : ℕ) (ρ μ : R) : R :=
  ∑ m ∈ Finset.range (h + 1), (n.choose m : R) * μ ^ m * ρ ^ (n - m)

/-- Definitional unfolding of `Matrix.triangularBinomBound`. -/
theorem triangularBinomBound_def (R : Type*) [Semiring R] (h n : ℕ) (ρ μ : R) :
    triangularBinomBound R h n ρ μ =
      ∑ m ∈ Finset.range (h + 1), (n.choose m : R) * μ ^ m * ρ ^ (n - m) :=
  rfl

/-- At height `0`, `triangularBinomBound R 0 n ρ μ` reduces to `ρ ^ n`. -/
@[simp, grind =]
theorem triangularBinomBound_zero_left (R : Type*) [Semiring R] (n : ℕ) (ρ μ : R) :
    triangularBinomBound R 0 n ρ μ = ρ ^ n := by
  simp [triangularBinomBound]

/-- At exponent `0`, `triangularBinomBound R h 0 ρ μ` equals `1`. -/
@[simp, grind =]
theorem triangularBinomBound_zero_right (R : Type*) [Semiring R] (h : ℕ) (ρ μ : R) :
    triangularBinomBound R h 0 ρ μ = 1 := by
  rw [triangularBinomBound, Finset.sum_range_succ']
  simp

/-- At `μ = 0`, `triangularBinomBound R h n ρ 0` equals `ρ ^ n`. -/
@[simp, grind =]
theorem triangularBinomBound_zero_mu (R : Type*) [Semiring R] (h n : ℕ) (ρ : R) :
    triangularBinomBound R h n ρ 0 = ρ ^ n := by
  rw [triangularBinomBound, Finset.sum_range_succ']
  simp

/-- Incrementing the height parameter adds the `(h + 1)`-st binomial summand. -/
theorem triangularBinomBound_succ_height (R : Type*) [Semiring R] (h n : ℕ) (ρ μ : R) :
    triangularBinomBound R (h + 1) n ρ μ =
      triangularBinomBound R h n ρ μ +
        (n.choose (h + 1) : R) * μ ^ (h + 1) * ρ ^ (n - (h + 1)) := by
  rw [triangularBinomBound, triangularBinomBound, Finset.sum_range_succ]

/-- When `n ≤ h` and `ρ` commutes with `μ`, the truncated bound equals the full binomial power
`(μ + ρ) ^ n`. -/
theorem triangularBinomBound_eq_add_pow_of_le {R : Type*} [CommSemiring R] {h n : ℕ}
    (hn : n ≤ h) (ρ μ : R) :
    triangularBinomBound R h n ρ μ = (μ + ρ) ^ n := by
  rw [triangularBinomBound, add_pow]
  have hsub : Finset.range (n + 1) ⊆ Finset.range (h + 1) :=
    Finset.range_mono (Nat.add_le_add_right hn 1)
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun m _ ↦ ?_
    ring
  · intro m _ hm
    have hlt : n < m := by
      simp only [Finset.mem_range, not_lt] at hm
      omega
    simp [Nat.choose_eq_zero_of_lt hlt]

/-- Exact Pascal recurrence for `triangularBinomBound`: for `1 ≤ h` over a commutative semiring,
`ρ * B(h, n) + μ * B(h - 1, n) = B(h, n + 1)`. -/
theorem triangularBinomBound_pascal {R : Type*} [CommSemiring R] {h : ℕ} (hh : 1 ≤ h)
    (n : ℕ) (ρ μ : R) :
    ρ * triangularBinomBound R h n ρ μ + μ * triangularBinomBound R (h - 1) n ρ μ =
      triangularBinomBound R h (n + 1) ρ μ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hh
  simp only [Nat.add_sub_cancel]
  have h1 :
      ρ * triangularBinomBound R (d + 1) n ρ μ =
        ρ ^ (n + 1) +
          ∑ k ∈ Finset.range (d + 1),
            (n.choose (k + 1) : R) * μ ^ (k + 1) * ρ ^ (n - k) := by
    rw [triangularBinomBound, Finset.mul_sum, Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.sub_zero]
    rw [add_comm, ← pow_succ']
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hkn : k + 1 ≤ n
    · have hsub : n - (k + 1) + 1 = n - k := by omega
      calc
        ρ * ((n.choose (k + 1) : R) * μ ^ (k + 1) * ρ ^ (n - (k + 1))) =
            (n.choose (k + 1) : R) * μ ^ (k + 1) * (ρ ^ (n - (k + 1)) * ρ) := by ring
        _ = (n.choose (k + 1) : R) * μ ^ (k + 1) * ρ ^ (n - k) := by
            rw [← pow_succ, hsub]
    · have hlt : n < k + 1 := not_le.mp hkn
      simp [Nat.choose_eq_zero_of_lt hlt]
  have h2 :
      μ * triangularBinomBound R d n ρ μ =
        ∑ k ∈ Finset.range (d + 1), (n.choose k : R) * μ ^ (k + 1) * ρ ^ (n - k) := by
    rw [triangularBinomBound, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [pow_succ']
    ring
  rw [h1, h2, add_assoc, ← Finset.sum_add_distrib]
  have hrhs :
      triangularBinomBound R (d + 1) (n + 1) ρ μ =
        ρ ^ (n + 1) +
          ∑ k ∈ Finset.range (d + 1),
            ((n + 1).choose (k + 1) : R) * μ ^ (k + 1) * ρ ^ (n - k) := by
    rw [triangularBinomBound, Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.sub_zero,
      Nat.add_sub_add_right]
    rw [add_comm]
  rw [hrhs]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Nat.choose_succ_succ, Nat.cast_add]
  ring

/-- Nonnegativity of `triangularBinomBound` when `0 ≤ ρ` and `0 ≤ μ` in an ordered semiring. -/
theorem triangularBinomBound_nonneg {R : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R]
    {ρ μ : R} (hρ : 0 ≤ ρ) (hμ : 0 ≤ μ) (h n : ℕ) :
    0 ≤ triangularBinomBound R h n ρ μ := by
  refine Finset.sum_nonneg fun m _ ↦ ?_
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hμ m)) (pow_nonneg hρ _)

/-- Height monotonicity of `triangularBinomBound` when `0 ≤ ρ` and `0 ≤ μ` in an ordered
semiring. -/
theorem triangularBinomBound_mono_height {R : Type*} [Semiring R] [PartialOrder R]
    [IsOrderedRing R] {ρ μ : R} (hρ : 0 ≤ ρ) (hμ : 0 ≤ μ) {h₁ h₂ : ℕ} (hh : h₁ ≤ h₂)
    (n : ℕ) :
    triangularBinomBound R h₁ n ρ μ ≤ triangularBinomBound R h₂ n ρ μ := by
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun m _ _ ↦ ?_
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hμ m)) (pow_nonneg hρ _)

end BinomBound

/-! ### 2. Pure order-ring DAG and upper-triangular row-sum binomial domination -/

section RowSumDomination

/-- If no transitions from `Sᶜ` enter `S` (`∀ i ∉ S, ∀ j ∈ S, Q i j = 0`), then every matrix
power `Q ^ n` preserves vanishing from `Sᶜ` into `S`. -/
theorem pow_apply_eq_zero_of_not_mem {α R : Type*} [Fintype α] [DecidableEq α] [Semiring R]
    {Q : Matrix α α R} {S : Finset α} (habs : ∀ i ∉ S, ∀ j ∈ S, Q i j = 0)
    (n : ℕ) {i j : α} (hi : i ∉ S) (hj : j ∈ S) :
    (Q ^ n) i j = 0 := by
  induction n generalizing i with
  | zero =>
    rw [pow_zero, Matrix.one_apply_ne]
    rintro rfl
    exact hi hj
  | succ n ih =>
    rw [pow_succ', Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hk : k ∈ S
    · rw [habs i hi k hk, zero_mul]
    · rw [ih hk, mul_zero]

private lemma pow_apply_nonneg_of_nonneg {α R : Type*} [Fintype α] [DecidableEq α] [Semiring R]
    [PartialOrder R] [IsOrderedRing R] {Q : Matrix α α R} (hnonneg : ∀ i j, 0 ≤ Q i j)
    (n : ℕ) (i j : α) : 0 ≤ (Q ^ n) i j := by
  induction n generalizing i with
  | zero =>
    by_cases hij : i = j
    · subst hij; simp
    · simp [Matrix.one_apply_ne hij]
  | succ n ih =>
    rw [pow_succ', Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hnonneg i k) (ih k)

/-- **DAG / strict-descent row-sum binomial domination.**
Let `Q : Matrix α α R` over an ordered commutative ring `R`, and let `S : Finset α` be a subset
whose complement is non-re-entrant (`∀ i ∉ S, ∀ j ∈ S, Q i j = 0`). If `ht : α → ℕ` strictly
decreases along nonzero off-diagonal transitions inside `S`, `Q` is entrywise nonnegative,
`0 ≤ ρ ≤ τ`, `Q i i ≤ ρ` on `S`, and `∑ j ∈ S, Q i j ≤ τ` on `S`, then for all `n : ℕ` and
`i ∈ S`,
`∑ j ∈ S, (Q ^ n) i j ≤ triangularBinomBound R (ht i) n ρ (τ - ρ)`. -/
theorem sum_pow_apply_le_triangularBinomBound {α R : Type*} [Fintype α] [DecidableEq α]
    [CommRing R] [PartialOrder R] [IsOrderedRing R]
    {Q : Matrix α α R} {S : Finset α} {ht : α → ℕ} {ρ τ : R}
    (hρ : 0 ≤ ρ) (hρτ : ρ ≤ τ)
    (hnonneg : ∀ i j, 0 ≤ Q i j)
    (hdiag : ∀ i ∈ S, Q i i ≤ ρ)
    (hrow : ∀ i ∈ S, ∑ j ∈ S, Q i j ≤ τ)
    (habs : ∀ i ∉ S, ∀ j ∈ S, Q i j = 0)
    (hht : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Q i j ≠ 0 → ht j < ht i)
    (n : ℕ) {i : α} (hi : i ∈ S) :
    ∑ j ∈ S, (Q ^ n) i j ≤ triangularBinomBound R (ht i) n ρ (τ - ρ) := by
  have hμ : 0 ≤ τ - ρ := sub_nonneg.mpr hρτ
  induction n generalizing i with
  | zero =>
    rw [pow_zero, triangularBinomBound_zero_right]
    have hone : ∑ j ∈ S, (1 : Matrix α α R) i j = 1 := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        exact Matrix.one_apply_ne hji.symm
      · intro hni
        exact False.elim (hni hi)
    exact hone.le
  | succ n ih =>
    have hsplit_pow :
        ∑ k ∈ S, (Q ^ (n + 1)) i k = ∑ j ∈ S, Q i j * ∑ k ∈ S, (Q ^ n) j k := by
      simp_rw [pow_succ', Matrix.mul_apply]
      rw [Finset.sum_comm]
      have hdrop :
          ∑ j : α, ∑ k ∈ S, Q i j * (Q ^ n) j k =
            ∑ j ∈ S, ∑ k ∈ S, Q i j * (Q ^ n) j k := by
        symm
        refine Finset.sum_subset (Finset.subset_univ S) fun j _ hjS ↦ ?_
        refine Finset.sum_eq_zero fun k hkS ↦ ?_
        rw [pow_apply_eq_zero_of_not_mem habs n hjS hkS, mul_zero]
      rw [hdrop]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
    rw [hsplit_pow, ← Finset.add_sum_erase S (fun j ↦ Q i j * ∑ k ∈ S, (Q ^ n) j k) hi]
    cases hht_i : ht i with
    | zero =>
      have hzero_off : ∑ j ∈ S.erase i, Q i j * ∑ k ∈ S, (Q ^ n) j k = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hjS : j ∈ S := Finset.mem_of_mem_erase hj
        have hne : i ≠ j := (Finset.ne_of_mem_erase hj).symm
        have hQij : Q i j = 0 := by
          by_contra hne0
          have hlt := hht i hi j hjS hne hne0
          omega
        rw [hQij, zero_mul]
      rw [hzero_off, add_zero, triangularBinomBound_zero_left]
      have hih_i : ∑ k ∈ S, (Q ^ n) i k ≤ ρ ^ n := by
        simpa [hht_i] using ih hi
      have hnonneg_sum : 0 ≤ ∑ k ∈ S, (Q ^ n) i k :=
        Finset.sum_nonneg fun k _ ↦ pow_apply_nonneg_of_nonneg hnonneg n i k
      calc
        Q i i * ∑ k ∈ S, (Q ^ n) i k ≤ ρ * ρ ^ n :=
          mul_le_mul (hdiag i hi) hih_i hnonneg_sum hρ
        _ = ρ ^ (n + 1) := (pow_succ' ρ n).symm
    | succ d =>
      set b₁ := triangularBinomBound R (d + 1) n ρ (τ - ρ)
      set b₀ := triangularBinomBound R d n ρ (τ - ρ)
      have hb₀_nonneg : 0 ≤ b₀ := triangularBinomBound_nonneg hρ hμ d n
      have hb₀_le_b₁ : b₀ ≤ b₁ :=
        triangularBinomBound_mono_height hρ hμ (Nat.le_succ d) n
      have hdiff_nonneg : 0 ≤ b₁ - b₀ := sub_nonneg.mpr hb₀_le_b₁
      have hterm_i : Q i i * ∑ k ∈ S, (Q ^ n) i k ≤ Q i i * b₁ := by
        refine mul_le_mul_of_nonneg_left ?_ (hnonneg i i)
        simpa [hht_i] using ih hi
      have hterm_off :
          ∑ j ∈ S.erase i, Q i j * ∑ k ∈ S, (Q ^ n) j k ≤
            (∑ j ∈ S.erase i, Q i j) * b₀ := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hjS : j ∈ S := Finset.mem_of_mem_erase hj
        have hne : i ≠ j := (Finset.ne_of_mem_erase hj).symm
        by_cases hQij : Q i j = 0
        · simp [hQij]
        · have hlt : ht j < d + 1 := by
            have := hht i hi j hjS hne hQij
            omega
          have hle_b₀ : ∑ k ∈ S, (Q ^ n) j k ≤ b₀ :=
            (ih hjS).trans
              (triangularBinomBound_mono_height hρ hμ (Nat.le_of_lt_succ hlt) n)
          exact mul_le_mul_of_nonneg_left hle_b₀ (hnonneg i j)
      have hrow_split : Q i i + ∑ j ∈ S.erase i, Q i j = ∑ j ∈ S, Q i j :=
        Finset.add_sum_erase S (fun j ↦ Q i j) hi
      have hq_le : ∑ j ∈ S.erase i, Q i j ≤ τ - Q i i := by
        have hrow_i := hrow i hi
        rw [← hrow_split] at hrow_i
        exact le_sub_iff_add_le'.mpr hrow_i
      have hbound_mid :
          Q i i * b₁ + (∑ j ∈ S.erase i, Q i j) * b₀ ≤
            Q i i * b₁ + (τ - Q i i) * b₀ :=
        add_le_add_right (mul_le_mul_of_nonneg_right hq_le hb₀_nonneg) _
      have hrearr₁ :
          Q i i * b₁ + (τ - Q i i) * b₀ = τ * b₀ + Q i i * (b₁ - b₀) := by ring
      have hbound_top :
          τ * b₀ + Q i i * (b₁ - b₀) ≤ τ * b₀ + ρ * (b₁ - b₀) :=
        add_le_add_right (mul_le_mul_of_nonneg_right (hdiag i hi) hdiff_nonneg) _
      have hrearr₂ :
          τ * b₀ + ρ * (b₁ - b₀) = ρ * b₁ + (τ - ρ) * b₀ := by ring
      have hpascal :
          ρ * b₁ + (τ - ρ) * b₀ = triangularBinomBound R (d + 1) (n + 1) ρ (τ - ρ) := by
        simpa [b₁, b₀] using
          triangularBinomBound_pascal (R := R) (h := d + 1) (Nat.succ_pos d) n ρ (τ - ρ)
      calc
        Q i i * ∑ k ∈ S, (Q ^ n) i k +
            ∑ j ∈ S.erase i, Q i j * ∑ k ∈ S, (Q ^ n) j k
          ≤ Q i i * b₁ + (∑ j ∈ S.erase i, Q i j) * b₀ := add_le_add hterm_i hterm_off
        _ ≤ Q i i * b₁ + (τ - Q i i) * b₀ := hbound_mid
        _ = τ * b₀ + Q i i * (b₁ - b₀) := hrearr₁
        _ ≤ τ * b₀ + ρ * (b₁ - b₀) := hbound_top
        _ = ρ * b₁ + (τ - ρ) * b₀ := hrearr₂
        _ = triangularBinomBound R (d + 1) (n + 1) ρ (τ - ρ) := hpascal

/-- Uniform-height version of `sum_pow_apply_le_triangularBinomBound`: if `ht i ≤ h`, then
`∑ j ∈ S, (Q ^ n) i j ≤ triangularBinomBound R h n ρ (τ - ρ)`. -/
theorem sum_pow_apply_le_triangularBinomBound_of_le {α R : Type*} [Fintype α] [DecidableEq α]
    [CommRing R] [PartialOrder R] [IsOrderedRing R]
    {Q : Matrix α α R} {S : Finset α} {ht : α → ℕ} {ρ τ : R}
    (hρ : 0 ≤ ρ) (hρτ : ρ ≤ τ)
    (hnonneg : ∀ i j, 0 ≤ Q i j)
    (hdiag : ∀ i ∈ S, Q i i ≤ ρ)
    (hrow : ∀ i ∈ S, ∑ j ∈ S, Q i j ≤ τ)
    (habs : ∀ i ∉ S, ∀ j ∈ S, Q i j = 0)
    (hht : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Q i j ≠ 0 → ht j < ht i)
    (n : ℕ) {i : α} (hi : i ∈ S) {h : ℕ} (hhi : ht i ≤ h) :
    ∑ j ∈ S, (Q ^ n) i j ≤ triangularBinomBound R h n ρ (τ - ρ) :=
  (sum_pow_apply_le_triangularBinomBound hρ hρτ hnonneg hdiag hrow habs hht n hi).trans
    (triangularBinomBound_mono_height hρ (sub_nonneg.mpr hρτ) hhi n)

/-- **Active-subset row-sum bound for upper-triangular matrices.**
On a finite linearly ordered index type `ι`, if `Q : Matrix ι ι R` is upper-triangular and
entrywise nonnegative, and `S : Finset ι` has non-re-entrant complement with diagonal cap `ρ` and
`S`-row-sum cap `τ`, then for every `n : ℕ` and `i ∈ S` the `S`-row sum of `Q ^ n` is bounded by
`triangularBinomBound R #{k ∈ S | i < k} n ρ (τ - ρ)` and hence by
`triangularBinomBound R (S.card - 1) n ρ (τ - ρ)`. -/
theorem sum_pow_apply_le_triangularBinomBound_of_isUpperTriangular
    {ι R : Type*} [Fintype ι] [LinearOrder ι] [CommRing R] [PartialOrder R] [IsOrderedRing R]
    {Q : Matrix ι ι R} (htri : Q.IsUpperTriangular)
    {S : Finset ι} {ρ τ : R} (hρ : 0 ≤ ρ) (hρτ : ρ ≤ τ)
    (hnonneg : ∀ i j, 0 ≤ Q i j)
    (hdiag : ∀ i ∈ S, Q i i ≤ ρ)
    (hrow : ∀ i ∈ S, ∑ j ∈ S, Q i j ≤ τ)
    (habs : ∀ i ∉ S, ∀ j ∈ S, Q i j = 0)
    (n : ℕ) {i : ι} (hi : i ∈ S) :
    ∑ j ∈ S, (Q ^ n) i j ≤
        triangularBinomBound R (S.filter (i < ·)).card n ρ (τ - ρ) ∧
      ∑ j ∈ S, (Q ^ n) i j ≤
        triangularBinomBound R (S.card - 1) n ρ (τ - ρ) := by
  let ht : ι → ℕ := fun a ↦ (S.filter (a < ·)).card
  have hht : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Q a b ≠ 0 → ht b < ht a := by
    intro a _ b hb hab hQab
    have hab_lt : a < b := by
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · exact hlt
      · exact False.elim (hab rfl)
      · exact False.elim (hQab (htri hgt))
    refine Finset.card_lt_card ⟨fun k hk ↦ ?_, fun hsub ↦ ?_⟩
    · simp only [Finset.mem_filter] at hk ⊢
      exact ⟨hk.1, hab_lt.trans hk.2⟩
    · have hb_mem : b ∈ S.filter (a < ·) := Finset.mem_filter.mpr ⟨hb, hab_lt⟩
      have hb_lt := (Finset.mem_filter.mp (hsub hb_mem)).2
      exact lt_irrefl b hb_lt
  have htight :=
    sum_pow_apply_le_triangularBinomBound hρ hρτ hnonneg hdiag hrow habs hht n hi
  have hcard : (S.filter (i < ·)).card ≤ S.card - 1 := by
    have hsub : S.filter (i < ·) ⊆ S.erase i := by
      intro k hk
      simp only [Finset.mem_filter] at hk
      exact Finset.mem_erase.mpr ⟨ne_of_gt hk.2, hk.1⟩
    exact (Finset.card_le_card hsub).trans_eq (Finset.card_erase_of_mem hi)
  exact ⟨htight,
    htight.trans (triangularBinomBound_mono_height hρ (sub_nonneg.mpr hρτ) hcard n)⟩

/-- **Full-matrix row-sum bound for upper-triangular matrices.**
On any finite linearly ordered index type `ι`, if `Q : Matrix ι ι R` is upper-triangular and
entrywise nonnegative with `Q i i ≤ ρ` and `∑ j, Q i j ≤ τ` (`0 ≤ ρ ≤ τ`), then for every `n : ℕ`
and `i : ι` the `i`-th row sum of `Q ^ n` is bounded by both the row-specific height
`#{j : ι | i < j}` and the global height `Fintype.card ι - 1`. -/
theorem univ_sum_pow_apply_le_triangularBinomBound_of_isUpperTriangular
    {ι R : Type*} [Fintype ι] [LinearOrder ι] [CommRing R] [PartialOrder R] [IsOrderedRing R]
    {Q : Matrix ι ι R} (htri : Q.IsUpperTriangular)
    {ρ τ : R} (hρ : 0 ≤ ρ) (hρτ : ρ ≤ τ)
    (hnonneg : ∀ i j, 0 ≤ Q i j)
    (hdiag : ∀ i, Q i i ≤ ρ)
    (hrow : ∀ i, ∑ j, Q i j ≤ τ)
    (n : ℕ) (i : ι) :
    ∑ j, (Q ^ n) i j ≤
        triangularBinomBound R (Finset.univ.filter (i < ·)).card n ρ (τ - ρ) ∧
      ∑ j, (Q ^ n) i j ≤
        triangularBinomBound R (Fintype.card ι - 1) n ρ (τ - ρ) := by
  simpa only [Finset.card_univ] using
    sum_pow_apply_le_triangularBinomBound_of_isUpperTriangular htri hρ hρτ hnonneg
      (fun a _ ↦ hdiag a) (fun a _ ↦ hrow a)
      (fun a ha _ _ ↦ False.elim (ha (Finset.mem_univ a)))
      n (Finset.mem_univ i)

/-- **`Fin m` row-sum bound for upper-triangular matrices.**
For `Q : Matrix (Fin m) (Fin m) R` upper-triangular and entrywise nonnegative with `Q i i ≤ ρ` and
`∑ j, Q i j ≤ τ` (`0 ≤ ρ ≤ τ`), every row `i : Fin m` satisfies
`∑ j, (Q ^ n) i j ≤ triangularBinomBound R (m - 1 - i) n ρ (τ - ρ)` and
`∑ j, (Q ^ n) i j ≤ triangularBinomBound R (m - 1) n ρ (τ - ρ)`. -/
theorem fin_sum_pow_apply_le_triangularBinomBound_of_isUpperTriangular
    {m : ℕ} {R : Type*} [CommRing R] [PartialOrder R] [IsOrderedRing R]
    {Q : Matrix (Fin m) (Fin m) R} (htri : Q.IsUpperTriangular)
    {ρ τ : R} (hρ : 0 ≤ ρ) (hρτ : ρ ≤ τ)
    (hnonneg : ∀ i j, 0 ≤ Q i j)
    (hdiag : ∀ i, Q i i ≤ ρ)
    (hrow : ∀ i, ∑ j, Q i j ≤ τ)
    (n : ℕ) (i : Fin m) :
    ∑ j, (Q ^ n) i j ≤ triangularBinomBound R (m - 1 - i.val) n ρ (τ - ρ) ∧
      ∑ j, (Q ^ n) i j ≤ triangularBinomBound R (m - 1) n ρ (τ - ρ) := by
  have hgen :=
    univ_sum_pow_apply_le_triangularBinomBound_of_isUpperTriangular htri hρ hρτ hnonneg hdiag
      hrow n i
  have hfilter : (Finset.univ.filter (i < ·)).card = m - 1 - i.val := by
    have heq : Finset.univ.filter (i < ·) = Finset.Ioi i := by
      ext j
      simp
    rw [heq, Fin.card_Ioi]
  simpa only [hfilter, Fintype.card_fin] using hgen

end RowSumDomination

/-! ### 3. Polynomial-exponential representation of upper-triangular matrix powers -/

section PolyExpRepresentation

/-- The finite set `{M i i | i : ι}` of diagonal entries of a square matrix `M` on a finite index
type `ι` (its spectrum when `M` is upper-triangular). -/
def diagSet {ι R : Type*} [Fintype ι] [DecidableEq R] (M : Matrix ι ι R) : Finset R :=
  Finset.univ.image (fun i ↦ M i i)

/-- Definitional unfolding of `Matrix.diagSet`. -/
theorem diagSet_def {ι R : Type*} [Fintype ι] [DecidableEq R] (M : Matrix ι ι R) :
    M.diagSet = Finset.univ.image (fun i ↦ M i i) :=
  rfl

/-- Membership in `Matrix.diagSet M` holds iff the scalar appears on the diagonal of `M`. -/
@[simp, grind =]
theorem mem_diagSet {ι R : Type*} [Fintype ι] [DecidableEq R] {M : Matrix ι ι R} {μ : R} :
    μ ∈ M.diagSet ↔ ∃ i : ι, M i i = μ := by
  simp [diagSet]

/-- Upper-triangular recursive step identity: for `M : Matrix ι ι R` upper-triangular on a finite
linearly ordered index type `ι` and `i ≤ j`,
`(M ^ (n + 1)) i j = M i i * (M ^ n) i j + ∑ k ∈ Ioc i j, M i k * (M ^ n) k j`. -/
private lemma pow_succ_apply_of_isUpperTriangular {ι R : Type*} [Fintype ι] [LinearOrder ι]
    [LocallyFiniteOrder ι] [Semiring R] {M : Matrix ι ι R} (htri : M.IsUpperTriangular)
    (n : ℕ) {i j : ι} (hij : i ≤ j) :
    (M ^ (n + 1)) i j =
      M i i * (M ^ n) i j + ∑ k ∈ Finset.Ioc i j, M i k * (M ^ n) k j := by
  rw [pow_succ', Matrix.mul_apply]
  have hsub : Finset.Icc i j ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hsub]
  · have hins : insert i (Finset.Ioc i j) = Finset.Icc i j := by
      ext k
      simp only [Finset.mem_insert, Finset.mem_Ioc, Finset.mem_Icc]
      constructor
      · rintro (rfl | ⟨hik, hkj⟩)
        · exact ⟨le_rfl, hij⟩
        · exact ⟨hik.le, hkj⟩
      · rintro ⟨hik, hkj⟩
        rcases eq_or_lt_of_le hik with rfl | hlt
        · exact Or.inl rfl
        · exact Or.inr ⟨hlt, hkj⟩
    rw [← hins, Finset.sum_insert (by simp)]
  · intro k _ hk
    simp only [Finset.mem_Icc, not_and_or, not_le] at hk
    rcases hk with hki | hjk
    · rw [htri hki, zero_mul]
    · rw [(htri.pow n) hjk, mul_zero]

/-- In characteristic zero, for every `d : ℕ` there is a polynomial `B_d : K[X]` of degree at most
`d + 1` satisfying `B_d(0) = 0` and `B_d(n + 1) - B_d(n) = n ^ d` for all `n : ℕ`. -/
private lemma exists_discrete_monomial_sum_poly {K : Type*} [Field K] [CharZero K] (d : ℕ) :
    ∃ B : K[X], B.natDegree ≤ d + 1 ∧ B.eval 0 = 0 ∧
      ∀ n : ℕ, B.eval ((n : K) + 1) - B.eval (n : K) = (n : K) ^ d := by
  classical
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    let Q : K[X] := (X + 1) ^ (d + 1) - X ^ (d + 1) - C ((d + 1 : ℕ) : K) * X ^ d
    have hQ_eval : ∀ x : K,
        Q.eval x = (x + 1) ^ (d + 1) - x ^ (d + 1) - ((d + 1 : ℕ) : K) * x ^ d := by
      intro x
      simp [Q]
    have hQ_coeff : ∀ k ≥ d, Q.coeff k = 0 := by
      intro k hk
      simp only [Q, coeff_sub, coeff_X_pow, coeff_C_mul]
      have hbin : (X + 1 : K[X]) ^ (d + 1) =
          ∑ r ∈ Finset.range (d + 2), C (((d + 1).choose r : ℕ) : K) * X ^ r := by
        rw [add_pow]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        simp [mul_comm]
      rw [hbin, finsetSum_coeff]
      simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq]
      simp only [Finset.mem_range]
      by_cases hkd : k = d
      · subst hkd
        have hlt : k < k + 2 := by omega
        have hne : ¬ (k = k + 1) := by omega
        simp only [hlt, ↓reduceIte, hne, Nat.choose_succ_self_right, sub_zero, sub_self]
      · by_cases hk1 : k = d + 1
        · subst hk1
          have hlt : d + 1 < d + 2 := by omega
          simp only [hlt, ↓reduceIte, Nat.choose_self, Nat.cast_one, sub_self, hkd]
        · have hgt : ¬ (k < d + 2) := by omega
          simp only [hgt, ↓reduceIte, hk1, hkd, sub_self]
    have hsupp : ∀ r ∈ Q.support, r < d := by
      intro r hr
      by_contra hge
      exact (Polynomial.mem_support_iff.mp hr) (hQ_coeff r (not_lt.mp hge))
    choose F hF_deg hF_zero hF_step using fun r (hr : r < d) ↦ ih r hr
    let R_poly : K[X] :=
      ∑ r ∈ Q.support.attach, C (Q.coeff r.val) * F r.val (hsupp r.val r.property)
    have hR_deg : R_poly.natDegree ≤ d := by
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun r _ ↦ ?_
      refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      have hle := hF_deg r.val (hsupp r.val r.property)
      have hlt := hsupp r.val r.property
      omega
    have hR_zero : R_poly.eval 0 = 0 := by
      simp only [R_poly, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      rw [hF_zero r.val (hsupp r.val r.property), mul_zero]
    have hR_step : ∀ n : ℕ, R_poly.eval ((n : K) + 1) - R_poly.eval (n : K) = Q.eval (n : K) := by
      intro n
      simp only [R_poly, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        ← Finset.sum_sub_distrib, ← mul_sub]
      calc
        ∑ r ∈ Q.support.attach,
            Q.coeff r.val * ((F r.val (hsupp r.val r.property)).eval ((n : K) + 1) -
              (F r.val (hsupp r.val r.property)).eval (n : K))
          = ∑ r ∈ Q.support.attach, Q.coeff r.val * (n : K) ^ r.val := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [hF_step r.val (hsupp r.val r.property) n]
        _ = ∑ r ∈ Q.support, Q.coeff r * (n : K) ^ r :=
            Finset.sum_attach Q.support (fun r ↦ Q.coeff r * (n : K) ^ r)
        _ = Q.eval (n : K) := (Polynomial.eval_eq_sum (p := Q) (x := (n : K))).symm
    have hd1_ne : ((d + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)
    let B : K[X] := C (((d + 1 : ℕ) : K)⁻¹) * (X ^ (d + 1) - R_poly)
    refine ⟨B, ?_, ?_, ?_⟩
    · refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      refine (Polynomial.natDegree_sub_le _ _).trans ?_
      exact max_le (Polynomial.natDegree_X_pow_le (d + 1)) (hR_deg.trans (Nat.le_succ d))
    · simp [B, zero_pow (Nat.succ_ne_zero d), hR_zero]
    · intro n
      simp only [B, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
        Polynomial.eval_pow, Polynomial.eval_X]
      have hstep_n := hR_step n
      rw [hQ_eval (n : K)] at hstep_n
      have hdiff :
          (((n : K) + 1) ^ (d + 1) - R_poly.eval ((n : K) + 1)) -
            ((n : K) ^ (d + 1) - R_poly.eval (n : K)) =
            ((d + 1 : ℕ) : K) * (n : K) ^ d := by
        calc
          (((n : K) + 1) ^ (d + 1) - R_poly.eval ((n : K) + 1)) -
              ((n : K) ^ (d + 1) - R_poly.eval (n : K))
            = ((n : K) + 1) ^ (d + 1) - (n : K) ^ (d + 1) -
                (R_poly.eval ((n : K) + 1) - R_poly.eval (n : K)) := by ring
          _ = ((n : K) + 1) ^ (d + 1) - (n : K) ^ (d + 1) -
                (((n : K) + 1) ^ (d + 1) - (n : K) ^ (d + 1) -
                  ((d + 1 : ℕ) : K) * (n : K) ^ d) := by rw [hstep_n]
          _ = ((d + 1 : ℕ) : K) * (n : K) ^ d := by ring
      calc
        (((d + 1 : ℕ) : K)⁻¹ * (((n : K) + 1) ^ (d + 1) - R_poly.eval ((n : K) + 1)) -
            ((d + 1 : ℕ) : K)⁻¹ * ((n : K) ^ (d + 1) - R_poly.eval (n : K)))
          = ((d + 1 : ℕ) : K)⁻¹ *
              ((((n : K) + 1) ^ (d + 1) - R_poly.eval ((n : K) + 1)) -
                ((n : K) ^ (d + 1) - R_poly.eval (n : K))) := by ring
        _ = ((d + 1 : ℕ) : K)⁻¹ * (((d + 1 : ℕ) : K) * (n : K) ^ d) := by rw [hdiff]
        _ = (n : K) ^ d := inv_mul_cancel_left₀ hd1_ne _

/-- Discrete summation of arbitrary polynomials in characteristic zero: for any `q : K[X]`, there
exists `Q : K[X]` with `Q.eval 0 = 0`, `Q.eval (n + 1) - Q.eval n = q.eval n` for all `n : ℕ`, and
if `q ≠ 0` (or `1 ≤ k` with `q.natDegree < k`) then `Q.natDegree < k + 1`. -/
private lemma exists_discrete_sum_poly {K : Type*} [Field K] [CharZero K] (q : K[X]) {k : ℕ}
    (hq : q = 0 ∨ q.natDegree < k) :
    ∃ Q : K[X], (Q = 0 ∨ Q.natDegree < k + 1) ∧ Q.eval 0 = 0 ∧
      ∀ n : ℕ, Q.eval ((n : K) + 1) - Q.eval (n : K) = q.eval (n : K) := by
  rcases eq_or_ne q 0 with rfl | hq0
  · exact ⟨0, Or.inl rfl, by simp, fun _ ↦ by simp⟩
  · have hdeg_lt : q.natDegree < k := hq.resolve_left hq0
    choose B hB_deg hB_zero hB_step using exists_discrete_monomial_sum_poly (K := K)
    let Q : K[X] := ∑ d ∈ q.support, C (q.coeff d) * B d
    refine ⟨Q, ?_, ?_, ?_⟩
    · right
      refine lt_of_le_of_lt
        (Polynomial.natDegree_sum_le_of_forall_le (n := k) q.support
          (fun d ↦ C (q.coeff d) * B d) ?_) (Nat.lt_succ_self k)
      intro d hd
      have hdk : d + 1 ≤ k := by
        have := Polynomial.le_natDegree_of_mem_supp d hd
        omega
      exact (Polynomial.natDegree_C_mul_le _ _).trans ((hB_deg d).trans hdk)
    · simp only [Q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
      exact Finset.sum_eq_zero fun d _ ↦ by rw [hB_zero d, mul_zero]
    · intro n
      simp only [Q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        ← Finset.sum_sub_distrib, ← mul_sub, hB_step]
      exact (Polynomial.eval_eq_sum (p := q) (x := (n : K))).symm

/-- Non-resonant difference equation solver: for `a ≠ b` in a field `K` and any `q : K[X]`, there
exists `Q : K[X]` of degree `≤ q.natDegree` satisfying
`b * Q(x + 1) - a * Q(x) = q(x)` identically in `K[X]`. -/
private lemma exists_nonresonant_diff_poly {K : Type*} [Field K] {a b : K} (hab : a ≠ b)
    (q : K[X]) :
    ∃ Q : K[X], (q = 0 → Q = 0) ∧ Q.natDegree ≤ q.natDegree ∧
      C b * Q.comp (X + 1) - C a * Q = q := by
  suffices ∀ d : ℕ, ∀ q : K[X], q.natDegree ≤ d →
      ∃ Q : K[X], (q = 0 → Q = 0) ∧ Q.natDegree ≤ q.natDegree ∧
        C b * Q.comp (X + 1) - C a * Q = q by
    exact this q.natDegree q le_rfl
  intro d
  induction d with
  | zero =>
    intro q hq
    rcases eq_or_ne q 0 with rfl | hq0
    · exact ⟨0, fun _ ↦ rfl, le_rfl, by simp⟩
    · have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
      rw [Polynomial.eq_C_of_natDegree_le_zero hq]
      refine ⟨C ((b - a)⁻¹ * q.coeff 0), ?_, ?_, ?_⟩
      · intro h
        rw [← Polynomial.eq_C_of_natDegree_le_zero hq] at h
        exact absurd h hq0
      · rw [Polynomial.natDegree_C]
        exact Nat.zero_le _
      · ext r
        rcases r with _ | r
        · simp only [coeff_sub, coeff_C_mul, C_comp, coeff_C_zero]
          calc
            b * ((b - a)⁻¹ * q.coeff 0) - a * ((b - a)⁻¹ * q.coeff 0)
              = (b - a) * ((b - a)⁻¹ * q.coeff 0) := by ring
            _ = q.coeff 0 := mul_inv_cancel_left₀ hba _
        · simp
  | succ d ih =>
    intro q hq
    rcases eq_or_ne q 0 with rfl | hq0
    · exact ⟨0, fun _ ↦ rfl, le_rfl, by simp⟩
    · by_cases hle : q.natDegree ≤ d
      · exact ih q hle
      · have hdeg_eq : q.natDegree = d + 1 := by omega
        have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
        let c : K := (b - a)⁻¹ * q.leadingCoeff
        let P₀ : K[X] := C c * X ^ (d + 1)
        let rem : K[X] := q - (C b * P₀.comp (X + 1) - C a * P₀)
        have hrem_top : rem.coeff (d + 1) = 0 := by
          simp only [rem, P₀, mul_comp, C_comp, X_pow_comp, coeff_sub, coeff_C_mul, coeff_X_pow,
            ↓reduceIte, mul_one]
          have hbin : (X + 1 : K[X]) ^ (d + 1) =
              ∑ r ∈ Finset.range (d + 2), C (((d + 1).choose r : ℕ) : K) * X ^ r := by
            rw [add_pow]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            simp [mul_comm]
          rw [hbin, finsetSum_coeff]
          simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
          rw [Finset.sum_ite_eq]
          simp only [Finset.mem_range, show d + 1 < d + 2 by omega, ↓reduceIte, Nat.choose_self,
            Nat.cast_one, mul_one]
          have hlead : q.coeff (d + 1) = q.leadingCoeff := by
            rw [← hdeg_eq, Polynomial.leadingCoeff]
          rw [hlead]
          calc
            q.leadingCoeff - (b * c - a * c)
              = q.leadingCoeff - (b - a) * ((b - a)⁻¹ * q.leadingCoeff) := by ring
            _ = 0 := by rw [mul_inv_cancel_left₀ hba, sub_self]
        have hrem_deg_le_d1 : rem.natDegree ≤ d + 1 := by
          refine (Polynomial.natDegree_sub_le _ _).trans (max_le hq ?_)
          refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
          · refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
            simp only [P₀, mul_comp, C_comp, X_pow_comp]
            refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
            have hdegX1 : (X + 1 : K[X]).natDegree ≤ 1 :=
              (Polynomial.natDegree_add_le _ _).trans (by simp)
            exact (Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left (d + 1) hdegX1)).trans
              (by omega)
          · exact (Polynomial.natDegree_C_mul_le _ _).trans
              (Polynomial.natDegree_C_mul_X_pow_le c _)
        have hrem_le_d : rem.natDegree ≤ d := by
          by_contra hgt
          have heq : rem.natDegree = d + 1 := by omega
          have hne0 : rem ≠ 0 := by
            intro hr0
            rw [hr0] at heq
            simp at heq
          have hlead_ne : rem.coeff (d + 1) ≠ 0 := by
            rw [← heq]
            exact Polynomial.leadingCoeff_ne_zero.mpr hne0
          exact hlead_ne hrem_top
        obtain ⟨Q₁, _, hQ₁_deg, hQ₁_eq⟩ := ih rem hrem_le_d
        refine ⟨P₀ + Q₁, fun h ↦ absurd h hq0, ?_, ?_⟩
        · rw [hdeg_eq]
          refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
          · exact Polynomial.natDegree_C_mul_X_pow_le c (d + 1)
          · exact hQ₁_deg.trans (hrem_le_d.trans (Nat.le_succ d))
        · calc
            C b * (P₀ + Q₁).comp (X + 1) - C a * (P₀ + Q₁)
              = (C b * P₀.comp (X + 1) - C a * P₀) +
                  (C b * Q₁.comp (X + 1) - C a * Q₁) := by
                rw [Polynomial.add_comp]
                ring
            _ = (C b * P₀.comp (X + 1) - C a * P₀) + rem := by rw [hQ₁_eq]
            _ = q := add_sub_cancel _ _

/-- **One-step recurrence preservation of polynomial-exponential sequences with finite initial
transient.** Let `K` be a field of characteristic zero, `S : Finset K` a finite set of nonzero
rates (`0 ∉ S`), `x : ℕ → K` a sequence of the form
`x n = (∑ μ ∈ S, (p μ).eval (n : K) * μ ^ n) + (n < k ? c n : 0)` where every `p μ` is either `0`
or has degree `< d` (`k, d : ℕ`), and let `y : ℕ → K` satisfy `y (n + 1) = a * y n + b * x n`.
Then `y` has the same form over `(insert a S).erase 0` with degree bound `d + 1` and transient
cutoff `k + 1`. -/
private lemma poly_exp_recurrence_step {K : Type*} [Field K] [CharZero K]
    [DecidableEq K] {S : Finset K} (h0S : (0 : K) ∉ S) {k d : ℕ}
    {p : K → K[X]} (hp_deg : ∀ μ ∈ S, p μ = 0 ∨ (p μ).natDegree < d)
    {c : Fin k → K} {x y : ℕ → K} (a b : K)
    (hx : ∀ n : ℕ,
      x n = (∑ μ ∈ S, (p μ).eval (n : K) * μ ^ n) + if h : n < k then c ⟨n, h⟩ else 0)
    (hy : ∀ n : ℕ, y (n + 1) = a * y n + b * x n) :
    ∃ (q : K → K[X]) (c' : Fin (k + 1) → K),
      (∀ μ, μ ∉ (insert a S).erase 0 → q μ = 0) ∧
      (∀ μ ∈ (insert a S).erase 0, q μ = 0 ∨ (q μ).natDegree < d + 1) ∧
      ∀ n : ℕ,
        y n = (∑ μ ∈ (insert a S).erase 0, (q μ).eval (n : K) * μ ^ n) +
          if h : n < k + 1 then c' ⟨n, h⟩ else 0 := by
  by_cases ha0 : a = 0
  · subst ha0
    let q : K → K[X] := fun μ ↦
      if μ ∈ S then C (b * μ⁻¹) * (p μ).comp (X - 1) else 0
    have hS_eq : (insert (0 : K) S).erase 0 = S := Finset.erase_insert h0S
    have hq_supp : ∀ μ, μ ∉ (insert (0 : K) S).erase 0 → q μ = 0 := by
      intro μ hμ
      rw [hS_eq] at hμ
      simp [q, hμ]
    have hq_deg : ∀ μ ∈ (insert (0 : K) S).erase 0, q μ = 0 ∨ (q μ).natDegree < d + 1 := by
      intro μ hμ
      rw [hS_eq] at hμ
      simp only [q, hμ, ↓reduceIte]
      rcases hp_deg μ hμ with hp0 | hdeg
      · left; simp [hp0]
      · right
        refine lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _) ?_
        have hcomp : ((p μ).comp (X - 1)).natDegree ≤ (p μ).natDegree := by
          have hX1 : (X - 1 : K[X]).natDegree ≤ 1 := by
            rw [sub_eq_add_neg]
            exact (Polynomial.natDegree_add_le _ _).trans (by simp)
          simpa using Polynomial.natDegree_comp_le.trans
            (Nat.mul_le_mul_left (p μ).natDegree hX1)
        omega
    let resid : ℕ → K := fun n ↦ y n - ∑ μ ∈ S, (q μ).eval (n : K) * μ ^ n
    let c' : Fin (k + 1) → K := fun r ↦ resid r.val
    refine ⟨q, c', hq_supp, hq_deg, fun n ↦ ?_⟩
    rw [hS_eq]
    by_cases hnk : n < k + 1
    · simp only [hnk, ↓reduceDIte, c', resid]
      ring
    · simp only [hnk, ↓reduceDIte, add_zero]
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      have hmk : ¬ (m < k) := by omega
      rw [hy m, zero_mul, zero_add, hx m]
      simp only [hmk, ↓reduceDIte, add_zero, Finset.mul_sum]
      refine Finset.sum_congr rfl fun μ hμ ↦ ?_
      have hμ0 : μ ≠ 0 := fun h ↦ h0S (h ▸ hμ)
      have hcast_sub : ((m + 1 : ℕ) : K) - 1 = (m : K) := by
        rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
      simp only [q, hμ, ↓reduceIte, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one, hcast_sub, pow_succ]
      calc
        b * ((p μ).eval (m : K) * μ ^ m)
          = b * (μ⁻¹ * μ) * (p μ).eval (m : K) * μ ^ m := by
            rw [inv_mul_cancel₀ hμ0, mul_one, mul_assoc]
        _ = b * μ⁻¹ * (p μ).eval (m : K) * (μ ^ m * μ) := by ring
  · have hErase : (insert a S).erase 0 = insert a S :=
      Finset.erase_eq_of_notMem fun h0 ↦ by
        rcases Finset.mem_insert.mp h0 with rfl | h0'
        · exact ha0 rfl
        · exact h0S h0'
    have hnonres : ∀ μ ∈ S.erase a,
        ∃ Q : K[X], (Q = 0 ∨ Q.natDegree < d) ∧
          ∀ n : ℕ, Q.eval ((n : K) + 1) * μ ^ (n + 1) - a * (Q.eval (n : K) * μ ^ n) =
            b * ((p μ).eval (n : K) * μ ^ n) := by
      intro μ hμ
      have hμa : a ≠ μ := (Finset.ne_of_mem_erase hμ).symm
      have hμS : μ ∈ S := Finset.mem_of_mem_erase hμ
      obtain ⟨Q, hQ0, hQdeg, hQeq⟩ := exists_nonresonant_diff_poly hμa (C b * p μ)
      refine ⟨Q, ?_, fun n ↦ ?_⟩
      · rcases hp_deg μ hμS with hp0 | hlt
        · left; exact hQ0 (by simp [hp0])
        · right
          exact lt_of_le_of_lt hQdeg
            (lt_of_le_of_lt (Polynomial.natDegree_C_mul_le b (p μ)) hlt)
      · have heval := congrArg (Polynomial.eval (n : K)) hQeq
        simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
            at heval
        calc
          Q.eval ((n : K) + 1) * μ ^ (n + 1) - a * (Q.eval (n : K) * μ ^ n)
            = (μ * Q.eval ((n : K) + 1) - a * Q.eval (n : K)) * μ ^ n := by
              rw [pow_succ]; ring
          _ = b * (p μ).eval (n : K) * μ ^ n := by rw [heval]
          _ = b * ((p μ).eval (n : K) * μ ^ n) := by ring
    choose Q_nr hQ_nr_deg hQ_nr_step using hnonres
    have hres_exist :
        ∃ Q_res : K[X], (Q_res = 0 ∨ Q_res.natDegree < d + 1) ∧
          ∀ n : ℕ, Q_res.eval ((n : K) + 1) * a ^ (n + 1) - a * (Q_res.eval (n : K) * a ^ n) =
            if a ∈ S then b * ((p a).eval (n : K) * a ^ n) else 0 := by
      by_cases haS : a ∈ S
      · have hpa_deg : C (b * a⁻¹) * p a = 0 ∨ (C (b * a⁻¹) * p a).natDegree < d := by
          rcases hp_deg a haS with hp0 | hlt
          · left; simp [hp0]
          · right; exact lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _) hlt
        obtain ⟨Qr, hQr_deg, _, hQr_step⟩ := exists_discrete_sum_poly (C (b * a⁻¹) * p a) hpa_deg
        refine ⟨Qr, hQr_deg, fun n ↦ ?_⟩
        simp only [haS, ↓reduceIte]
        have hstep := hQr_step n
        simp only [Polynomial.eval_mul, Polynomial.eval_C] at hstep
        calc
          Qr.eval ((n : K) + 1) * a ^ (n + 1) - a * (Qr.eval (n : K) * a ^ n)
            = (Qr.eval ((n : K) + 1) - Qr.eval (n : K)) * (a * a ^ n) := by
              rw [pow_succ]; ring
          _ = (b * a⁻¹ * (p a).eval (n : K)) * (a * a ^ n) := by rw [hstep]
          _ = b * (a⁻¹ * a) * (p a).eval (n : K) * a ^ n := by ring
          _ = b * ((p a).eval (n : K) * a ^ n) := by
              rw [inv_mul_cancel₀ ha0, mul_one, mul_assoc]
      · refine ⟨0, Or.inl rfl, fun n ↦ by simp [haS]⟩
    obtain ⟨Q_res, hQ_res_deg, hQ_res_step⟩ := hres_exist
    let q₀ : K → K[X] := fun μ ↦
      if μ = a then Q_res
      else if hμ : μ ∈ S.erase a then Q_nr μ hμ
      else 0
    let y_part : ℕ → K := fun n ↦ ∑ μ ∈ insert a S, (q₀ μ).eval (n : K) * μ ^ n
    have hy_part_step : ∀ n ≥ k, y_part (n + 1) - a * y_part n = b * x n := by
      intro n hnk
      have hnk_lt : ¬ (n < k) := not_lt.mpr hnk
      have hsplit_S : insert a S = insert a (S.erase a) := by
        ext μ; simp [or_iff_not_imp_left]
      simp only [y_part, hsplit_S, Finset.sum_insert (Finset.notMem_erase a S),
        Nat.cast_add, Nat.cast_one, mul_add]
      have hterm_a :
          (q₀ a).eval ((n : K) + 1) * a ^ (n + 1) - a * ((q₀ a).eval (n : K) * a ^ n) =
            if a ∈ S then b * ((p a).eval (n : K) * a ^ n) else 0 := by
        simpa [q₀] using hQ_res_step n
      have hterm_rest :
          (∑ μ ∈ S.erase a, (q₀ μ).eval ((n : K) + 1) * μ ^ (n + 1)) -
              a * ∑ μ ∈ S.erase a, (q₀ μ).eval (n : K) * μ ^ n =
            ∑ μ ∈ S.erase a, b * ((p μ).eval (n : K) * μ ^ n) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun μ hμ ↦ ?_
        have hμ_ne : μ ≠ a := Finset.ne_of_mem_erase hμ
        have hq₀μ : q₀ μ = Q_nr μ hμ := by
          simp only [q₀, hμ_ne, ↓reduceIte, hμ, ↓reduceDIte]
        rw [hq₀μ]
        exact hQ_nr_step μ hμ n
      have hlhs :
          ((q₀ a).eval ((n : K) + 1) * a ^ (n + 1) +
              ∑ μ ∈ S.erase a, (q₀ μ).eval ((n : K) + 1) * μ ^ (n + 1)) -
            (a * ((q₀ a).eval (n : K) * a ^ n) +
              a * ∑ μ ∈ S.erase a, (q₀ μ).eval (n : K) * μ ^ n) =
          ((q₀ a).eval ((n : K) + 1) * a ^ (n + 1) - a * ((q₀ a).eval (n : K) * a ^ n)) +
            ((∑ μ ∈ S.erase a, (q₀ μ).eval ((n : K) + 1) * μ ^ (n + 1)) -
              a * ∑ μ ∈ S.erase a, (q₀ μ).eval (n : K) * μ ^ n) := by ring
      rw [hlhs, hterm_a, hterm_rest, hx n]
      simp only [hnk_lt, ↓reduceDIte, add_zero, Finset.mul_sum]
      by_cases haS : a ∈ S
      · simp only [haS, ↓reduceIte]
        rw [← Finset.add_sum_erase S (fun μ ↦ b * ((p μ).eval (n : K) * μ ^ n)) haS]
      · simp only [haS, ↓reduceIte, zero_add, Finset.erase_eq_of_notMem haS]
    let γ : K := (y k - y_part k) * (a ^ k)⁻¹
    let q : K → K[X] := fun μ ↦
      if μ = a then Q_res + C γ
      else if hμ : μ ∈ S.erase a then Q_nr μ hμ
      else 0
    have hq_supp : ∀ μ, μ ∉ (insert a S).erase 0 → q μ = 0 := by
      intro μ hμ
      rw [hErase] at hμ
      have hne_a : μ ≠ a := fun h ↦ hμ (h ▸ Finset.mem_insert_self a S)
      have hnot_er : μ ∉ S.erase a := fun h ↦
        hμ (Finset.mem_insert_of_mem (Finset.mem_of_mem_erase h))
      simp only [q, hne_a, ↓reduceIte, hnot_er, ↓reduceDIte]
    have hq_deg : ∀ μ ∈ (insert a S).erase 0, q μ = 0 ∨ (q μ).natDegree < d + 1 := by
      intro μ hμ
      rw [hErase] at hμ
      by_cases hμa : μ = a
      · subst hμa
        simp only [q, ↓reduceIte]
        rcases eq_or_ne (Q_res + C γ) 0 with h0 | hne0
        · exact Or.inl h0
        · right
          refine lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) ?_
          rcases hQ_res_deg with hQr0 | hQr_lt
          · simp [hQr0]
          · exact max_lt hQr_lt (by simp)
      · have hμ_er : μ ∈ S.erase a :=
          Finset.mem_erase.mpr ⟨hμa, (Finset.mem_insert.mp hμ).resolve_left hμa⟩
        simp only [q, hμa, ↓reduceIte, hμ_er]
        rcases hQ_nr_deg μ hμ_er with h0 | hlt
        · exact Or.inl h0
        · exact Or.inr (hlt.trans (Nat.lt_succ_self d))
    let y_full : ℕ → K := fun n ↦ ∑ μ ∈ insert a S, (q μ).eval (n : K) * μ ^ n
    have hy_full_eq : ∀ n : ℕ, y_full n = y_part n + γ * a ^ n := by
      intro n
      have hsplit_S : insert a S = insert a (S.erase a) := by
        ext μ; simp [or_iff_not_imp_left]
      simp only [y_full, y_part, hsplit_S, Finset.sum_insert (Finset.notMem_erase a S)]
      have hqa : (q a).eval (n : K) = Q_res.eval (n : K) + γ := by simp [q]
      have hq₀a : (q₀ a).eval (n : K) = Q_res.eval (n : K) := by simp [q₀]
      have hrest :
          ∑ μ ∈ S.erase a, (q μ).eval (n : K) * μ ^ n =
            ∑ μ ∈ S.erase a, (q₀ μ).eval (n : K) * μ ^ n := by
        refine Finset.sum_congr rfl fun μ hμ ↦ ?_
        have hμa : μ ≠ a := Finset.ne_of_mem_erase hμ
        simp [q, q₀, hμa]
      rw [hqa, hq₀a, hrest]
      ring
    have hy_agree : ∀ t : ℕ, y (k + t) = y_full (k + t) := by
      intro t
      induction t with
      | zero =>
        simp only [Nat.add_zero, hy_full_eq]
        dsimp [γ]
        rw [inv_mul_cancel_right₀ (pow_ne_zero k ha0)]
        ring
      | succ t iht =>
        rw [show k + (t + 1) = (k + t) + 1 by omega]
        rw [hy (k + t), iht, hy_full_eq (k + t + 1), hy_full_eq (k + t)]
        have hstep := hy_part_step (k + t) (Nat.le_add_right k t)
        have hbx : y_part (k + t + 1) = a * y_part (k + t) + b * x (k + t) := by
          calc
            y_part (k + t + 1)
              = (y_part (k + t + 1) - a * y_part (k + t)) + a * y_part (k + t) := by ring
            _ = b * x (k + t) + a * y_part (k + t) := by rw [hstep]
            _ = a * y_part (k + t) + b * x (k + t) := by ring
        rw [hbx, pow_succ']
        ring
    let c' : Fin (k + 1) → K := fun r ↦ y r.val - y_full r.val
    refine ⟨q, c', hq_supp, hq_deg, fun n ↦ ?_⟩
    rw [hErase]
    by_cases hnk : n < k + 1
    · simp only [hnk, ↓reduceDIte, c', y_full]
      ring
    · simp only [hnk, ↓reduceDIte, add_zero]
      obtain ⟨t, rfl⟩ : ∃ t, n = k + t := ⟨n - k, by omega⟩
      exact hy_agree t

/-- **Universal polynomial-exponential representation of upper-triangular matrix powers (all `n`).**
Let `K` be a field of characteristic zero and `M : Matrix (Fin m) (Fin m) K` be upper-triangular.
For every pair of indices `i, j : Fin m`, there exist a polynomial family `p : K → K[X]` supported
on `M.diagSet \ {0}` with `(p μ).natDegree < m` for all `μ` and a finite initial correction
`c : Fin m → K` such that for **every** `n : ℕ`,
`(M ^ n) i j = (∑ μ ∈ M.diagSet.erase 0, (p μ).eval (n : K) * μ ^ n) +`
`if h : n < m then c ⟨n, h⟩ else 0`. -/
theorem exists_poly_exp_pow_apply_all {m : ℕ} {K : Type*} [Field K] [CharZero K]
    [DecidableEq K] {M : Matrix (Fin m) (Fin m) K} (htri : M.IsUpperTriangular)
    (i j : Fin m) :
    ∃ (p : K → K[X]) (c : Fin m → K),
      (∀ μ ∉ M.diagSet.erase 0, p μ = 0) ∧
      (∀ μ, (p μ).natDegree < m ∨ p μ = 0) ∧
      ∀ n : ℕ,
        (M ^ n) i j =
          (∑ μ ∈ M.diagSet.erase 0, (p μ).eval (n : K) * μ ^ n) +
            if h : n < m then c ⟨n, h⟩ else 0 := by
  have hstrong :
      ∀ (d : ℕ) (i j : Fin m), j.val - i.val ≤ d → i ≤ j →
        ∃ (p : K → K[X]) (c : Fin (d + 1) → K),
          (∀ μ ∉ M.diagSet.erase 0, p μ = 0) ∧
          (∀ μ, p μ = 0 ∨ (p μ).natDegree < d + 1) ∧
          ∀ n : ℕ,
            (M ^ n) i j =
              (∑ μ ∈ M.diagSet.erase 0, (p μ).eval (n : K) * μ ^ n) +
                if h : n < d + 1 then c ⟨n, h⟩ else 0 := by
    intro d
    induction d with
    | zero =>
      intro i j hsub hij
      have hij_eq : i = j := Fin.ext (by omega)
      subst hij_eq
      by_cases hi0 : M i i = 0
      · refine ⟨fun _ ↦ 0, fun r ↦ if r.val = 0 then 1 else 0, fun _ _ ↦ rfl,
          fun _ ↦ Or.inl rfl, fun n ↦ ?_⟩
        simp only [Polynomial.eval_zero, zero_mul, Finset.sum_const_zero, zero_add]
        cases n with
        | zero => simp
        | succ n =>
          have h1 : ¬ (n + 1 < 1) := by omega
          simp only [h1, ↓reduceDIte]
          rw [pow_succ_apply_of_isUpperTriangular htri n le_rfl, hi0, zero_mul,
            Finset.Ioc_self, Finset.sum_empty, add_zero]
      · let p : K → K[X] := fun μ ↦ if μ = M i i then 1 else 0
        have hi_mem : M i i ∈ M.diagSet.erase 0 :=
          Finset.mem_erase.mpr ⟨hi0, mem_diagSet.mpr ⟨i, rfl⟩⟩
        refine ⟨p, fun _ ↦ 0, ?_, ?_, fun n ↦ ?_⟩
        · intro μ hμ
          have hne : μ ≠ M i i := fun h ↦ hμ (h ▸ hi_mem)
          simp [p, hne]
        · intro μ
          by_cases hμ : μ = M i i
          · subst hμ; right; simp [p]
          · left; simp [p, hμ]
        · have hdiag_pow : (M ^ n) i i = (M i i) ^ n := by
            induction n with
            | zero => simp
            | succ n ihn =>
              rw [pow_succ_apply_of_isUpperTriangular htri n le_rfl, Finset.Ioc_self,
                Finset.sum_empty, add_zero, ihn, pow_succ']
          rw [hdiag_pow]
          have hsum : ∑ μ ∈ M.diagSet.erase 0, (p μ).eval (n : K) * μ ^ n = (M i i) ^ n := by
            rw [Finset.sum_eq_single (M i i)]
            · simp [p]
            · intro μ _ hμ_ne
              simp [p, hμ_ne]
            · intro hni
              exact False.elim (hni hi_mem)
          rw [hsum]
          split_ifs <;> simp
    | succ d ih =>
      intro i j hsub hij
      by_cases hle : j.val - i.val ≤ d
      · obtain ⟨p, c, hsupp, hdeg, hval⟩ := ih i j hle hij
        let c' : Fin (d + 2) → K := fun r ↦
          if hr : r.val < d + 1 then c ⟨r.val, hr⟩ else 0
        refine ⟨p, c', hsupp, fun μ ↦ ?_, fun n ↦ ?_⟩
        · rcases hdeg μ with h0 | hlt
          · exact Or.inl h0
          · exact Or.inr (hlt.trans (Nat.lt_succ_self (d + 1)))
        · rw [hval n]
          by_cases hn1 : n < d + 1
          · have hn2 : n < d + 2 := by omega
            simp only [hn1, hn2, ↓reduceDIte, c']
          · by_cases hn2 : n < d + 2
            · simp only [hn1, hn2, ↓reduceDIte, c']
            · simp [hn1, hn2]
      · have hIoc : ∀ k ∈ Finset.Ioc i j,
            ∃ (pk : K → K[X]) (ck : Fin (d + 1) → K),
              (∀ μ ∉ M.diagSet.erase 0, pk μ = 0) ∧
              (∀ μ, pk μ = 0 ∨ (pk μ).natDegree < d + 1) ∧
              ∀ n : ℕ,
                (M ^ n) k j =
                  (∑ μ ∈ M.diagSet.erase 0, (pk μ).eval (n : K) * μ ^ n) +
                    if h : n < d + 1 then ck ⟨n, h⟩ else 0 := by
          intro k hk
          simp only [Finset.mem_Ioc] at hk
          have hkj : k ≤ j := hk.2
          have hik : i < k := hk.1
          have hsub_k : j.val - k.val ≤ d := by
            have : i.val < k.val := hik
            omega
          exact ih k j hsub_k hkj
        choose pk ck hpk_supp hpk_deg hpk_val using hIoc
        let x : ℕ → K := fun n ↦ ∑ k ∈ Finset.Ioc i j, M i k * (M ^ n) k j
        let px : K → K[X] := fun μ ↦
          ∑ k ∈ (Finset.Ioc i j).attach, C (M i k.val) * pk k.val k.property μ
        let cx : Fin (d + 1) → K := fun r ↦
          ∑ k ∈ (Finset.Ioc i j).attach, M i k.val * ck k.val k.property r
        have hx_eq : ∀ n : ℕ,
            x n = (∑ μ ∈ M.diagSet.erase 0, (px μ).eval (n : K) * μ ^ n) +
              if h : n < d + 1 then cx ⟨n, h⟩ else 0 := by
          intro n
          dsimp [x, px, cx]
          have hsub_sum :
              ∑ k ∈ Finset.Ioc i j, M i k * (M ^ n) k j =
                ∑ k ∈ (Finset.Ioc i j).attach, M i k.val * (M ^ n) k.val j :=
            (Finset.sum_attach (Finset.Ioc i j) (fun k ↦ M i k * (M ^ n) k j)).symm
          rw [hsub_sum]
          simp_rw [fun k : {k // k ∈ Finset.Ioc i j} ↦ hpk_val k.val k.property n, mul_add]
          rw [Finset.sum_add_distrib]
          congr 1
          · simp_rw [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
              Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun μ _ ↦ ?_
            ring
          · by_cases hn : n < d + 1
            · simp only [hn, ↓reduceDIte]
            · simp only [hn, ↓reduceDIte, mul_zero, Finset.sum_const_zero]
        have hpx_deg : ∀ μ ∈ M.diagSet.erase 0, px μ = 0 ∨ (px μ).natDegree < d + 1 := by
          intro μ _
          by_cases hpx0 : px μ = 0
          · exact Or.inl hpx0
          · right
            refine lt_of_le_of_lt
              (Polynomial.natDegree_sum_le_of_forall_le (n := d) (Finset.Ioc i j).attach
                (fun k ↦ C (M i k.val) * pk k.val k.property μ) fun k _ ↦ ?_) (Nat.lt_succ_self d)
            refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
            rcases hpk_deg k.val k.property μ with h0 | hlt
            · simp [h0]
            · omega
        have h0_not_mem : (0 : K) ∉ M.diagSet.erase 0 := Finset.notMem_erase 0 M.diagSet
        let y : ℕ → K := fun n ↦ (M ^ n) i j
        have hy_step : ∀ n : ℕ, y (n + 1) = M i i * y n + 1 * x n := by
          intro n
          rw [one_mul]
          exact pow_succ_apply_of_isUpperTriangular htri n hij
        obtain ⟨q, c', hq_supp, hq_deg, hq_eq⟩ :=
          poly_exp_recurrence_step (y := y) h0_not_mem hpx_deg (M i i) 1 hx_eq hy_step
        have hi_mem : M i i ∈ M.diagSet := mem_diagSet.mpr ⟨i, rfl⟩
        have hS_eq : (insert (M i i) (M.diagSet.erase 0)).erase 0 = M.diagSet.erase 0 := by
          ext μ
          simp only [Finset.mem_erase, Finset.mem_insert]
          constructor
          · rintro ⟨hμ0, rfl | ⟨_, hμ_mem⟩⟩
            · exact ⟨hμ0, hi_mem⟩
            · exact ⟨hμ0, hμ_mem⟩
          · rintro ⟨hμ0, hμ_mem⟩
            exact ⟨hμ0, Or.inr ⟨hμ0, hμ_mem⟩⟩
        rw [hS_eq] at hq_supp hq_deg hq_eq
        refine ⟨q, c', hq_supp, fun μ ↦ ?_, hq_eq⟩
        by_cases hμ : μ ∈ M.diagSet.erase 0
        · exact hq_deg μ hμ
        · exact Or.inl (hq_supp μ hμ)
  by_cases hij : i ≤ j
  · have hsub : j.val - i.val ≤ m - 1 := by omega
    obtain ⟨p, c, hsupp, hdeg, hval⟩ := hstrong (m - 1) i j hsub hij
    have hm_pos : 0 < m := Fin.pos i
    have hm_eq : m - 1 + 1 = m := Nat.sub_add_cancel hm_pos
    let c' : Fin m → K := fun r ↦ c ⟨r.val, by omega⟩
    refine ⟨p, c', hsupp, ?_, ?_⟩
    · intro μ
      rcases hdeg μ with h0 | hlt
      · exact Or.inr h0
      · exact Or.inl (by omega)
    · intro n
      rw [hval n]
      congr 1
      by_cases hn : n < m
      · have hn' : n < m - 1 + 1 := by omega
        simp [hn, hn', c']
      · have hn' : ¬ (n < m - 1 + 1) := by omega
        simp [hn, hn']
  · have hji : j < i := not_le.mp hij
    refine ⟨fun _ ↦ 0, fun _ ↦ 0, fun _ _ ↦ rfl, fun _ ↦ Or.inr rfl, fun n ↦ ?_⟩
    rw [(htri.pow n) hji]
    simp

/-- **Pure polynomial-exponential formula for upper-triangular matrix powers above `m ≤ n`.**
Over a field `K` of characteristic zero and an upper-triangular matrix
`M : Matrix (Fin m) (Fin m) K`, for every `i, j : Fin m` there exists `p : K → K[X]` supported on
`M.diagSet \ {0}` with degree `< m` such that for all `n ≥ m`,
`(M ^ n) i j = ∑ μ ∈ M.diagSet, (p μ).eval (n : K) * μ ^ n`. -/
theorem exists_poly_exp_pow_apply_of_le {m : ℕ} {K : Type*} [Field K] [CharZero K]
    [DecidableEq K] {M : Matrix (Fin m) (Fin m) K} (htri : M.IsUpperTriangular)
    (i j : Fin m) :
    ∃ p : K → K[X],
      (∀ μ ∉ M.diagSet.erase 0, p μ = 0) ∧
      (∀ μ, (p μ).natDegree < m ∨ p μ = 0) ∧
      ∀ n : ℕ, m ≤ n →
        (M ^ n) i j = ∑ μ ∈ M.diagSet, (p μ).eval (n : K) * μ ^ n := by
  obtain ⟨p, c, hsupp, hdeg, hval⟩ := exists_poly_exp_pow_apply_all htri i j
  refine ⟨p, hsupp, hdeg, fun n hn ↦ ?_⟩
  have hval_n := hval n
  have hn_not_lt : ¬ (n < m) := not_lt.mpr hn
  simp only [hn_not_lt, ↓reduceDIte, add_zero] at hval_n
  rw [hval_n]
  refine Finset.sum_subset (Finset.erase_subset 0 M.diagSet) fun μ hμ_mem hμ_not ↦ ?_
  have hμ_er : μ ∉ M.diagSet.erase 0 := hμ_not
  rw [hsupp μ hμ_er, Polynomial.eval_zero, zero_mul]

/-- **Polynomial-exponential representation on arbitrary finite linearly ordered index types.**
Over a field `K` of characteristic zero and a finite linearly ordered index type `ι`, if
`M : Matrix ι ι K` is upper-triangular, then for every `i, j : ι` there exist `p : K → K[X]`
supported on `M.diagSet \ {0}` with `(p μ).natDegree < Fintype.card ι ∨ p μ = 0` and
`c : Fin (Fintype.card ι) → K` satisfying the exact representation for all `n : ℕ`, and hence
`(M ^ n) i j = ∑ μ ∈ M.diagSet, (p μ).eval (n : K) * μ ^ n` for all `Fintype.card ι ≤ n`. -/
theorem exists_poly_exp_pow_apply_of_linearOrder {ι K : Type*} [Fintype ι] [LinearOrder ι]
    [Field K] [CharZero K] [DecidableEq K] {M : Matrix ι ι K} (htri : M.IsUpperTriangular)
    (i j : ι) :
    ∃ (p : K → K[X]) (c : Fin (Fintype.card ι) → K),
      (∀ μ ∉ M.diagSet.erase 0, p μ = 0) ∧
      (∀ μ, (p μ).natDegree < Fintype.card ι ∨ p μ = 0) ∧
      (∀ n : ℕ,
        (M ^ n) i j =
          (∑ μ ∈ M.diagSet.erase 0, (p μ).eval (n : K) * μ ^ n) +
            if h : n < Fintype.card ι then c ⟨n, h⟩ else 0) ∧
      (∀ n : ℕ, Fintype.card ι ≤ n →
        (M ^ n) i j = ∑ μ ∈ M.diagSet, (p μ).eval (n : K) * μ ^ n) := by
  let e_iso : Fin (Fintype.card ι) ≃o ι :=
    (Finset.univ.orderIsoOfFin Finset.card_univ).trans
      { toFun := fun s ↦ s.val
        invFun := fun x ↦ ⟨x, Finset.mem_univ x⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := Iff.rfl }
  let M' : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) K :=
    M.submatrix e_iso e_iso
  have htri' : M'.IsUpperTriangular := by
    intro a b hab
    exact htri (e_iso.lt_iff_lt.mpr hab)
  have hM'_pow : ∀ n : ℕ, M' ^ n = (M ^ n).submatrix e_iso e_iso := by
    intro n
    induction n with
    | zero =>
      ext a b
      simp [Matrix.submatrix_apply, Matrix.one_apply]
    | succ n ihn =>
      rw [pow_succ, pow_succ, ihn]
      exact Matrix.submatrix_mul_equiv (M ^ n) M e_iso.toEquiv e_iso.toEquiv e_iso.toEquiv
  have hdiag_eq : M'.diagSet = M.diagSet := by
    ext μ
    simp only [mem_diagSet, M', Matrix.submatrix_apply]
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨e_iso a, rfl⟩
    · rintro ⟨x, rfl⟩
      exact ⟨e_iso.symm x, by simp⟩
  obtain ⟨p, c, hsupp, hdeg, hval⟩ :=
    exists_poly_exp_pow_apply_all htri' (e_iso.symm i) (e_iso.symm j)
  rw [hdiag_eq] at hsupp hval
  refine ⟨p, c, hsupp, hdeg, fun n ↦ ?_, fun n hn ↦ ?_⟩
  · have h1 := hval n
    rw [hM'_pow n, Matrix.submatrix_apply] at h1
    simpa using h1
  · have h1 := hval n
    rw [hM'_pow n, Matrix.submatrix_apply] at h1
    have hn_not : ¬ (n < Fintype.card ι) := not_lt.mpr hn
    simp only [OrderIso.apply_symm_apply, hn_not, ↓reduceDIte, add_zero] at h1
    rw [h1]
    refine Finset.sum_subset (Finset.erase_subset 0 M.diagSet) fun μ _ hμ ↦ ?_
    rw [hsupp μ hμ, Polynomial.eval_zero, zero_mul]

/-- **Rational bounded-integer-diagonal specialization.**
Let `M : Matrix (Fin m) (Fin m) ℚ` be upper-triangular whose diagonal entries are natural numbers
`M k k = (d k : ℚ)` bounded by `D` (`d k ≤ D`). Then for every `i, j : Fin m` there exists a
family `P : ℕ → ℚ[X]` with `(P a).natDegree < m ∨ P a = 0` such that for all `n ≥ m`,
`(M ^ n) i j = ∑ a ∈ Finset.range (D + 1), (P a).eval (n : ℚ) * (a : ℚ) ^ n`. -/
theorem exists_poly_exp_int_pow_apply_range {m D : ℕ} {M : Matrix (Fin m) (Fin m) ℚ}
    (htri : M.IsUpperTriangular) (d : Fin m → ℕ) (hd : ∀ k, M k k = (d k : ℚ))
    (hd_le : ∀ k, d k ≤ D) (i j : Fin m) :
    ∃ P : ℕ → ℚ[X],
      (∀ a, (P a).natDegree < m ∨ P a = 0) ∧
      ∀ n : ℕ, m ≤ n →
        (M ^ n) i j = ∑ a ∈ Finset.range (D + 1), (P a).eval (n : ℚ) * (a : ℚ) ^ n := by
  obtain ⟨p, hsupp, hdeg, hval⟩ := exists_poly_exp_pow_apply_of_le htri i j
  let P : ℕ → ℚ[X] := fun a ↦ p (a : ℚ)
  refine ⟨P, fun a ↦ hdeg (a : ℚ), fun n hn ↦ ?_⟩
  rw [hval n hn]
  have hdiag_sub : M.diagSet ⊆ (Finset.range (D + 1)).image (fun a : ℕ ↦ (a : ℚ)) := by
    intro μ hμ
    obtain ⟨k, rfl⟩ := mem_diagSet.mp hμ
    rw [hd k]
    exact Finset.mem_image.mpr ⟨d k, Finset.mem_range.mpr (Nat.lt_succ_of_le (hd_le k)), rfl⟩
  have heq1 :
      ∑ μ ∈ M.diagSet, (p μ).eval (n : ℚ) * μ ^ n =
        ∑ μ ∈ (Finset.range (D + 1)).image (fun a : ℕ ↦ (a : ℚ)),
          (p μ).eval (n : ℚ) * μ ^ n := by
    refine Finset.sum_subset hdiag_sub fun μ _ hμ ↦ ?_
    have hμ_er : μ ∉ M.diagSet.erase 0 := fun h ↦ hμ (Finset.erase_subset 0 M.diagSet h)
    rw [hsupp μ hμ_er, Polynomial.eval_zero, zero_mul]
  rw [heq1, Finset.sum_image (fun a _ b _ hab ↦ Nat.cast_injective hab)]

end PolyExpRepresentation

/-! ### 4. Concrete `[Nontrivial]` witnesses and sharpness counterexamples -/

section Witnesses

/-- Concrete `3 × 3` upper-triangular integer matrix with non-uniform diagonal entries `(1, 2, 1)`
used to witness row-sum binomial domination with `ρ = 2` and `τ = 3`. -/
def triNonUnifInt3 : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun
    | 0, _ => 1
    | 1, 0 => 0
    | 1, 1 => 2
    | 1, 2 => 1
    | 2, 0 => 0
    | 2, 1 => 0
    | 2, 2 => 1

/-- Witness verification for `Matrix.triNonUnifInt3`: upper-triangularity, nonnegativity, exact
diagonal/row-sum caps `(ρ = 2, τ = 3)`, and the exact second-power row-`0` sum
`7 ≤ B_2(2; 2, 1) = 9` while `ρ ^ 2 = 4 < 7` shows that the off-diagonal binomial correction is
essential. -/
theorem triNonUnifInt3_witness :
    triNonUnifInt3.IsUpperTriangular ∧
      (∀ i j, 0 ≤ triNonUnifInt3 i j) ∧
      (∀ i, triNonUnifInt3 i i ≤ (2 : ℤ)) ∧
      (∀ i, ∑ j, triNonUnifInt3 i j ≤ (3 : ℤ)) ∧
      (∑ j, (triNonUnifInt3 ^ 2) 0 j = 7) ∧
      (triangularBinomBound ℤ 2 2 2 1 = 9) ∧
      (∀ n : ℕ, ∀ i : Fin 3,
        ∑ j, (triNonUnifInt3 ^ n) i j ≤ triangularBinomBound ℤ (2 - i.val) n 2 1) := by
  have htri : triNonUnifInt3.IsUpperTriangular := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [triNonUnifInt3] at hij ⊢
  have hnonneg : ∀ i j, 0 ≤ triNonUnifInt3 i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> decide
  have hdiag : ∀ i, triNonUnifInt3 i i ≤ (2 : ℤ) := by
    intro i
    fin_cases i <;> decide
  have hrow : ∀ i, ∑ j, triNonUnifInt3 i j ≤ (3 : ℤ) := by
    intro i
    fin_cases i <;> decide
  have hpow2 : ∑ j, (triNonUnifInt3 ^ 2) 0 j = 7 := by
    rw [sq, Fin.sum_univ_three]
    decide
  have hbound2 : triangularBinomBound ℤ 2 2 2 1 = 9 := by
    rw [triangularBinomBound_def, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    decide
  have hdom : ∀ n : ℕ, ∀ i : Fin 3,
      ∑ j, (triNonUnifInt3 ^ n) i j ≤ triangularBinomBound ℤ (2 - i.val) n 2 1 := by
    intro n i
    simpa using
      (fin_sum_pow_apply_le_triangularBinomBound_of_isUpperTriangular htri (ρ := (2 : ℤ))
        (τ := (3 : ℤ)) (by decide) (by decide) hnonneg hdiag hrow n i).1
  exact ⟨htri, hnonneg, hdiag, hrow, hpow2, hbound2, hdom⟩

/-- Concrete `3 × 3` upper-triangular rational matrix `[[0, 1, 0], [0, 0, 1], [0, 0, 2]]` having a
`2 × 2` nilpotent Jordan zero block coupled into eigenvalue `2`. -/
def jordanZeroTailRat3 : Matrix (Fin 3) (Fin 3) ℚ :=
  Matrix.of fun
    | 0, 0 => 0
    | 0, 1 => 1
    | 0, 2 => 0
    | 1, 0 => 0
    | 1, 1 => 0
    | 1, 2 => 1
    | 2, 0 => 0
    | 2, 1 => 0
    | 2, 2 => 2

/-- Witness verification for `Matrix.jordanZeroTailRat3`: upper-triangularity, diagonal spectrum
`{0, 2}`, exact formula `(M ^ n) 0 2 = (1 / 4 : ℚ) * 2 ^ n` for all `3 ≤ n`, and sharpness of the
threshold `3 ≤ n`: at `n = 1`, `(M ^ 1) 0 2 = 0 ≠ (1 / 4) * 2 ^ 1 = 1 / 2`. -/
theorem jordanZeroTailRat3_witness :
    jordanZeroTailRat3.IsUpperTriangular ∧
      jordanZeroTailRat3.diagSet = {0, 2} ∧
      (jordanZeroTailRat3 ^ 1) 0 2 = 0 ∧
      (jordanZeroTailRat3 ^ 1) 0 2 ≠ (1 / 4 : ℚ) * 2 ^ 1 ∧
      (jordanZeroTailRat3 ^ 2) 0 2 = 1 ∧
      ∀ n : ℕ, 3 ≤ n → (jordanZeroTailRat3 ^ n) 0 2 = (1 / 4 : ℚ) * 2 ^ n := by
  have htri : jordanZeroTailRat3.IsUpperTriangular := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [jordanZeroTailRat3] at hij ⊢
  have hdiag : jordanZeroTailRat3.diagSet = {0, 2} := by
    ext x
    simp only [mem_diagSet, Fin.exists_fin_succ, Fin.isValue, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two, IsEmpty.exists_iff, or_false, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl) <;> simp [jordanZeroTailRat3]
    · rintro (rfl | rfl)
      · left; simp [jordanZeroTailRat3]
      · right; right; simp [jordanZeroTailRat3]
  have hp1 : (jordanZeroTailRat3 ^ 1) 0 2 = 0 := by simp [jordanZeroTailRat3]
  have hp1_ne : (jordanZeroTailRat3 ^ 1) 0 2 ≠ (1 / 4 : ℚ) * 2 ^ 1 := by
    rw [hp1]
    norm_num
  have hp2 : (jordanZeroTailRat3 ^ 2) 0 2 = 1 := by
    rw [sq, Matrix.mul_apply, Fin.sum_univ_three]
    norm_num [jordanZeroTailRat3]
  have hp_ge3 : ∀ n : ℕ, 3 ≤ n → (jordanZeroTailRat3 ^ n) 0 2 = (1 / 4 : ℚ) * 2 ^ n := by
    have hpow_step : ∀ k : ℕ,
        (jordanZeroTailRat3 ^ (k + 2)) 1 2 = (2 : ℚ) ^ (k + 1) ∧
          (jordanZeroTailRat3 ^ (k + 3)) 0 2 = (2 : ℚ) ^ (k + 1) := by
      intro k
      have h22 : ∀ m : ℕ, (jordanZeroTailRat3 ^ m) 2 2 = (2 : ℚ) ^ m := by
        intro m
        induction m with
        | zero => simp
        | succ m ihm =>
          rw [pow_succ_apply_of_isUpperTriangular htri m le_rfl, Finset.Ioc_self,
            Finset.sum_empty, add_zero, ihm, pow_succ']
          simp [jordanZeroTailRat3]
      have h12 : ∀ m : ℕ, (jordanZeroTailRat3 ^ (m + 1)) 1 2 = (2 : ℚ) ^ m := by
        intro m
        induction m with
        | zero => simp [jordanZeroTailRat3]
        | succ m ihm =>
          rw [pow_succ_apply_of_isUpperTriangular htri (m + 1) (by decide)]
          have hIoc12 : Finset.Ioc (1 : Fin 3) 2 = {2} := by decide
          rw [hIoc12, Finset.sum_singleton]
          have hM11 : jordanZeroTailRat3 1 1 = 0 := by simp [jordanZeroTailRat3]
          have hM12 : jordanZeroTailRat3 1 2 = 1 := by simp [jordanZeroTailRat3]
          rw [hM11, zero_mul, zero_add, hM12, one_mul, h22 (m + 1)]
      refine ⟨h12 (k + 1), ?_⟩
      rw [pow_succ_apply_of_isUpperTriangular htri (k + 2) (by decide)]
      have hIoc02 : Finset.Ioc (0 : Fin 3) 2 = {1, 2} := by decide
      rw [hIoc02, Finset.sum_pair (by decide)]
      have hM00 : jordanZeroTailRat3 0 0 = 0 := by simp [jordanZeroTailRat3]
      have hM01 : jordanZeroTailRat3 0 1 = 1 := by simp [jordanZeroTailRat3]
      have hM02 : jordanZeroTailRat3 0 2 = 0 := by simp [jordanZeroTailRat3]
      rw [hM00, zero_mul, zero_add, hM01, one_mul, hM02, zero_mul, add_zero, h12 (k + 1)]
    intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [(hpow_step k).2]
    ring_nf
  exact ⟨htri, hdiag, hp1, hp1_ne, hp2, hp_ge3⟩

end Witnesses

end Matrix
