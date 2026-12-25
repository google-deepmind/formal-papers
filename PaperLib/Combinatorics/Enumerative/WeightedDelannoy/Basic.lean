module

public import PaperLib.Combinatorics.Enumerative.Delannoy
public import Mathlib.Basic.Real.Basic

import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Weighted Delannoy Numbers, Path Weights, and the Handa–Mohanty Recurrence

Algebraic, enumerative, order-theoretic, and recurrence theory of
`PaperLib.Combinatorics.weightedDelannoy`, `PaperLib.Nat.centralDelannoyNumber`, and
`PaperLib.Combinatorics.centralWeightedDelannoy`, building on
`PaperLib.Combinatorics.Enumerative.Delannoy`.

## Main definitions

- `PaperLib.Nat.centralDelannoyNumber`: central Delannoy numbers `D(n, n)`.
- `PaperLib.Combinatorics.weightedDelannoyRow`, `PaperLib.Combinatorics.weightedDelannoy`,
  `PaperLib.Combinatorics.centralWeightedDelannoy`: weighted Delannoy arrays and diagonals over a
  semiring.
- `PaperLib.Combinatorics.DelannoyStep.weight`, `PaperLib.Combinatorics.delannoyPathWeight`,
  `PaperLib.Combinatorics.delannoyStepOfColor`, `PaperLib.Combinatorics.coloredDelannoyWords`:
  multiplicative lattice-path weights and colored Delannoy words.

## Main results

- `PaperLib.Nat.delannoyNumber_eq_sum_range_choose_mul_choose`,
  `PaperLib.Nat.delannoyNumber_eq_ite`, `PaperLib.Nat.centralDelannoyNumber_comtet_recurrence`
- `PaperLib.Combinatorics.weightedDelannoy_eq_sum_range`,
  `PaperLib.Combinatorics.weightedDelannoy_eq_sum_choose_mul_choose`,
  `PaperLib.Combinatorics.weightedDelannoy_eq_pow_mul_sum_binom`,
  `PaperLib.Combinatorics.centralWeightedDelannoy_eq_sum_range`
- `PaperLib.Combinatorics.sum_delannoyPathWeight_eq_weightedDelannoy`,
  `PaperLib.Combinatorics.card_coloredDelannoyWords_eq_weightedDelannoy`
- `PaperLib.Combinatorics.weightedDelannoy_nonneg`, `PaperLib.Combinatorics.weightedDelannoy_pos`,
  `PaperLib.Combinatorics.weightedDelannoy_mono`,
  `PaperLib.Combinatorics.weightedDelannoy_le_one_of_sum_le_one`,
  `PaperLib.Combinatorics.weightedDelannoy_mem_Icc_of_sum_eq_one`,
  `PaperLib.Combinatorics.centralWeightedDelannoy_recurrence`

## References

- R. Fray and D. Roselle, *Weighted lattice paths*, Pacific Journal of Mathematics (1971),
  DOI `10.2140/pjm.1971.37.85`.
- E. Goodman and T. V. Narayana, *Lattice Paths with Diagonal Steps*, Canadian Mathematical
  Bulletin (1969), DOI `10.4153/cmb-1969-110-x`.
- S. G. Mohanty, *Lattice Path Counting and Applications*, Academic Press (1979),
  DOI `10.1016/c2013-0-07442-7`.
- R. P. Stanley, *Enumerative Combinatorics*, Cambridge University Press (2011),
  DOI `10.1017/cbo9781139058520`.
- Z.-W. Sun, *On Delannoy numbers and Schröder numbers*, Journal of Number Theory (2011),
  DOI `10.1016/j.jnt.2011.06.005`.
- Y. Wang, S.-N. Zheng, and X. Chen, *Analytic aspects of Delannoy numbers*, Discrete Mathematics
  (2019), DOI `10.1016/j.disc.2019.04.003`.
-/

public section

namespace PaperLib.Nat

/-- The `n`-th central Delannoy number `D(n, n)` counting lattice paths to `(n, n)`. -/
def centralDelannoyNumber (n : ℕ) : ℕ := delannoyNumber n n

/-- Definitional unfolding lemma for `PaperLib.Nat.centralDelannoyNumber`. -/
theorem centralDelannoyNumber_def (n : ℕ) : centralDelannoyNumber n = delannoyNumber n n := by
  unfold centralDelannoyNumber; rfl

@[simp, grind =]
theorem centralDelannoyNumber_zero : centralDelannoyNumber 0 = 1 := by simp [centralDelannoyNumber]

@[simp, grind =]
theorem centralDelannoyNumber_one : centralDelannoyNumber 1 = 3 := by
  rw [centralDelannoyNumber_def, delannoyNumber_one_right]

@[simp, grind =]
theorem centralDelannoyNumber_two : centralDelannoyNumber 2 = 13 := delannoyNumber_two_two

/-- Every central Delannoy number is strictly positive. -/
theorem centralDelannoyNumber_pos (n : ℕ) : 0 < centralDelannoyNumber n := delannoyNumber_pos n n

/-- Boundary evaluation of `Nat.delannoyNumber` when `m * n = 0`. -/
theorem delannoyNumber_of_mul_eq_zero {m n : ℕ} (h : m * n = 0) : delannoyNumber m n = 1 := by
  rcases mul_eq_zero.mp h with rfl | rfl <;> simp

/-- Recurrence evaluation of `Nat.delannoyNumber` when `0 < m * n`. -/
theorem delannoyNumber_of_mul_pos {m n : ℕ} (h : 0 < m * n) : delannoyNumber m n =
    delannoyNumber (m - 1) n + delannoyNumber m (n - 1) + delannoyNumber (m - 1) (n - 1) := by
  obtain ⟨m, rfl⟩ := _root_.Nat.exists_eq_succ_of_ne_zero (left_ne_zero_of_mul h.ne')
  obtain ⟨n, rfl⟩ := _root_.Nat.exists_eq_succ_of_ne_zero (right_ne_zero_of_mul h.ne')
  rw [delannoyNumber_succ_succ]; simp only [_root_.Nat.succ_sub_one]; ac_rfl

/-- Piecewise recurrence characterization of `Nat.delannoyNumber`. -/
theorem delannoyNumber_eq_ite (m n : ℕ) :
    delannoyNumber m n = if m * n = 0 then 1 else
      delannoyNumber (m - 1) n + delannoyNumber m (n - 1) + delannoyNumber (m - 1) (n - 1) := by
  split_ifs with h
  · exact delannoyNumber_of_mul_eq_zero h
  · exact delannoyNumber_of_mul_pos (_root_.Nat.pos_of_ne_zero h)

end PaperLib.Nat

namespace PaperLib.Combinatorics

private lemma choose_add_succ_succ (m n : ℕ) :
    (m + 1 + (n + 1)).choose (m + 1) = (m + (n + 1)).choose m + (m + 1 + n).choose (m + 1) := by
  rw [show m + 1 + (n + 1) = (m + n + 1) + 1 by omega, show m + (n + 1) = m + n + 1 by omega,
    show m + 1 + n = m + n + 1 by omega, Nat.choose_succ_succ]

section Semiring

variable {R : Type*} [Semiring R]

/-- Row-wise structural recursion step for `weightedDelannoy`: given row `m` (`prev`), computes
row `m + 1` with boundary `α ^ (m + 1)` and recurrence
`row (n + 1) = α * prev (n + 1) + β * row n + γ * prev n`. -/
def weightedDelannoyRow (α β γ : R) (m : ℕ) (prev : ℕ → R) : ℕ → R
  | 0 => α ^ (m + 1)
  | n + 1 => α * prev (n + 1) + β * weightedDelannoyRow α β γ m prev n + γ * prev n

/-- The weighted Delannoy number `D_{α, β, γ}(m, n)` over a semiring `R`, with boundary values
`D(0, n) = β ^ n`, `D(m, 0) = α ^ m`, and recurrence
`D(m + 1, n + 1) = α * D(m, n + 1) + β * D(m + 1, n) + γ * D(m, n)`. -/
def weightedDelannoy (α β γ : R) : ℕ → ℕ → R
  | 0 => (β ^ ·)
  | m + 1 => weightedDelannoyRow α β γ m (weightedDelannoy α β γ m)

/-- The next weighted Delannoy row is obtained by applying `weightedDelannoyRow` once to the
preceding row. -/
theorem weightedDelannoy_succ_row (α β γ : R) (m : ℕ) :
    weightedDelannoy α β γ (m + 1) =
      weightedDelannoyRow α β γ m (weightedDelannoy α β γ m) := by
  rw [weightedDelannoy]

@[simp, grind =]
theorem weightedDelannoy_zero_left (α β γ : R) (n : ℕ) : weightedDelannoy α β γ 0 n = β ^ n := by
  unfold weightedDelannoy; rfl

@[simp, grind =]
theorem weightedDelannoy_zero_right (α β γ : R) (m : ℕ) : weightedDelannoy α β γ m 0 = α ^ m := by
  cases m with | zero => simp [weightedDelannoy_zero_left] | succ _ => rfl

@[grind =]
theorem weightedDelannoy_zero_zero (α β γ : R) : weightedDelannoy α β γ 0 0 = 1 := pow_zero β

@[simp, grind =]
theorem weightedDelannoy_succ_succ (α β γ : R) (m n : ℕ) :
    weightedDelannoy α β γ (m + 1) (n + 1) = α * weightedDelannoy α β γ m (n + 1) +
      β * weightedDelannoy α β γ (m + 1) n + γ * weightedDelannoy α β γ m n := by
  conv_lhs => rw [weightedDelannoy_succ_row, weightedDelannoyRow]
  rfl

private lemma weightedDelannoy_ind (P : ℕ → ℕ → Prop) (h0l : ∀ n, P 0 n) (h0r : ∀ m, P (m + 1) 0)
    (hss : ∀ m n, P m (n + 1) → P (m + 1) n → P m n → P (m + 1) (n + 1)) (m n : ℕ) : P m n := by
  induction m generalizing n with
  | zero => exact h0l n
  | succ m ihm => induction n with | zero => exact h0r m | succ n ihn =>
      exact hss m n (ihm (n + 1)) ihn (ihm n)

private lemma weightedDelannoy_eq_of_rec (α β γ : R) (F : ℕ → ℕ → R)
    (h0l : ∀ n, F 0 n = β ^ n) (h0r : ∀ m, F (m + 1) 0 = α ^ (m + 1))
    (hss : ∀ m n, F (m + 1) (n + 1) = α * F m (n + 1) + β * F (m + 1) n + γ * F m n) (m n : ℕ) :
    weightedDelannoy α β γ m n = F m n :=
  weightedDelannoy_ind (fun m n ↦ weightedDelannoy α β γ m n = F m n) (fun n ↦ (h0l n).symm)
    (fun m ↦ (h0r m).symm) (fun m n h1 h2 h3 ↦ by rw [weightedDelannoy_succ_succ, hss, h1, h2, h3])
    m n

/-- Boundary evaluation of `PaperLib.Combinatorics.weightedDelannoy` when `m * n = 0`. -/
theorem weightedDelannoy_of_mul_eq_zero (α β γ : R) {m n : ℕ} (h : m * n = 0) :
    weightedDelannoy α β γ m n = α ^ m * β ^ n := by
  rcases mul_eq_zero.mp h with rfl | rfl <;> simp

/-- Recurrence evaluation of `PaperLib.Combinatorics.weightedDelannoy` when `0 < m * n`. -/
theorem weightedDelannoy_of_mul_pos (α β γ : R) {m n : ℕ} (h : 0 < m * n) :
    weightedDelannoy α β γ m n = α * weightedDelannoy α β γ (m - 1) n +
      β * weightedDelannoy α β γ m (n - 1) + γ * weightedDelannoy α β γ (m - 1) (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (left_ne_zero_of_mul h.ne')
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (right_ne_zero_of_mul h.ne')
  simp

/-- Piecewise recurrence characterization of `PaperLib.Combinatorics.weightedDelannoy`. -/
theorem weightedDelannoy_eq_ite (α β γ : R) (m n : ℕ) :
    weightedDelannoy α β γ m n = if m * n = 0 then α ^ m * β ^ n
      else α * weightedDelannoy α β γ (m - 1) n + β * weightedDelannoy α β γ m (n - 1) +
        γ * weightedDelannoy α β γ (m - 1) (n - 1) := by
  split_ifs with h
  · exact weightedDelannoy_of_mul_eq_zero α β γ h
  · exact weightedDelannoy_of_mul_pos α β γ (Nat.pos_of_ne_zero h)

/-- Swapping `(α, m)` and `(β, n)` preserves `PaperLib.Combinatorics.weightedDelannoy` over any
semiring. -/
theorem weightedDelannoy_swap (α β γ : R) (m n : ℕ) :
    weightedDelannoy β α γ n m = weightedDelannoy α β γ m n :=
  (weightedDelannoy_eq_of_rec α β γ (fun m n ↦ weightedDelannoy β α γ n m) (fun _ ↦ by simp)
    (fun _ ↦ by simp) (fun _ _ ↦ by rw [weightedDelannoy_succ_succ]; ac_rfl) m n).symm

/-- Weighted Delannoy numbers commute with semiring homomorphisms. -/
@[simp, grind =]
theorem weightedDelannoy_map {S : Type*} [Semiring S] (f : R →+* S) (α β γ : R) (m n : ℕ) :
    f (weightedDelannoy α β γ m n) = weightedDelannoy (f α) (f β) (f γ) m n :=
  (weightedDelannoy_eq_of_rec (f α) (f β) (f γ) (fun m n ↦ f (weightedDelannoy α β γ m n))
    (fun _ ↦ by simp) (fun _ ↦ by simp) (fun _ _ ↦ by simp) m n).symm

/-- At `(1, 1, 1)`, `PaperLib.Combinatorics.weightedDelannoy` recovers `Nat.delannoyNumber`. -/
@[simp, grind =]
theorem weightedDelannoy_one_one_one (m n : ℕ) :
    weightedDelannoy (1 : R) 1 1 m n = (Nat.delannoyNumber m n : R) :=
  weightedDelannoy_eq_of_rec 1 1 1 (fun m n ↦ (Nat.delannoyNumber m n : R)) (fun _ ↦ by simp)
    (fun _ ↦ by simp)
    (fun _ _ ↦ by rw [Nat.delannoyNumber_succ_succ]; simp only [one_mul, Nat.cast_add]; ac_rfl) m n

/-- At `(1, 1, 0)`, `PaperLib.Combinatorics.weightedDelannoy` recovers `(m + n).choose m`. -/
@[simp, grind =]
theorem weightedDelannoy_one_one_zero (m n : ℕ) :
    weightedDelannoy (1 : R) 1 0 m n = ((m + n).choose m : R) :=
  weightedDelannoy_eq_of_rec 1 1 0 (fun m n ↦ ((m + n).choose m : R)) (fun _ ↦ by simp)
    (fun _ ↦ by simp) (fun _ _ ↦ by rw [choose_add_succ_succ]; simp) m n

/-- The `n`-th central weighted Delannoy number `D_{α, β, γ}(n, n)` over a semiring `R`. -/
def centralWeightedDelannoy (α β γ : R) (n : ℕ) : R := weightedDelannoy α β γ n n

/-- Definitional unfolding lemma for `PaperLib.Combinatorics.centralWeightedDelannoy`. -/
theorem centralWeightedDelannoy_def (α β γ : R) (n : ℕ) :
    centralWeightedDelannoy α β γ n = weightedDelannoy α β γ n n := by
  unfold centralWeightedDelannoy; rfl

@[simp, grind =]
theorem centralWeightedDelannoy_zero (α β γ : R) : centralWeightedDelannoy α β γ 0 = 1 := pow_zero β

/-- Swapping `α` and `β` preserves `PaperLib.Combinatorics.centralWeightedDelannoy`. -/
theorem centralWeightedDelannoy_swap (α β γ : R) (n : ℕ) :
    centralWeightedDelannoy β α γ n = centralWeightedDelannoy α β γ n :=
  weightedDelannoy_swap α β γ n n

/-- Central weighted Delannoy numbers commute with semiring homomorphisms. -/
@[simp, grind =]
theorem centralWeightedDelannoy_map {S : Type*} [Semiring S] (f : R →+* S) (α β γ : R) (n : ℕ) :
    f (centralWeightedDelannoy α β γ n) = centralWeightedDelannoy (f α) (f β) (f γ) n :=
  weightedDelannoy_map f α β γ n n

/-- At `(1, 1, 1)`, `PaperLib.Combinatorics.centralWeightedDelannoy` recovers
`PaperLib.Nat.centralDelannoyNumber`. -/
@[simp, grind =]
theorem centralWeightedDelannoy_one_one_one (n : ℕ) :
    centralWeightedDelannoy (1 : R) 1 1 n = (PaperLib.Nat.centralDelannoyNumber n : R) :=
  weightedDelannoy_one_one_one n n

end Semiring

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- Specialization of `PaperLib.Combinatorics.weightedDelannoy` at `γ = 0`. -/
@[simp, grind =]
theorem weightedDelannoy_zero_gamma (α β : R) (m n : ℕ) :
    weightedDelannoy α β 0 m n = α ^ m * β ^ n * ((m + n).choose m : R) :=
  weightedDelannoy_eq_of_rec α β 0 (fun m n ↦ α ^ m * β ^ n * ((m + n).choose m : R))
    (fun _ ↦ by simp) (fun _ ↦ by simp)
    (fun _ _ ↦ by rw [choose_add_succ_succ, Nat.cast_add]; ring) m n

/-- Specialization of `PaperLib.Combinatorics.weightedDelannoy` at `α = 0`. -/
@[simp, grind =]
theorem weightedDelannoy_zero_left_param (β γ : R) (m n : ℕ) :
    weightedDelannoy 0 β γ m n = (n.choose m : R) * β ^ (n - m) * γ ^ m :=
  weightedDelannoy_eq_of_rec 0 β γ (fun m n ↦ (n.choose m : R) * β ^ (n - m) * γ ^ m)
    (fun _ ↦ by simp) (fun _ ↦ by simp) (fun m n ↦ by
      simp only [zero_mul, zero_add, Nat.add_sub_add_right]
      rcases lt_trichotomy m n with hmn | rfl | hnm
      · rw [Nat.choose_succ_succ, Nat.cast_add, show n - m = (n - (m + 1)) + 1 by omega, pow_succ]
        ring
      · simp [pow_succ']
      · simp [Nat.choose_eq_zero_of_lt hnm, Nat.choose_eq_zero_of_lt (by omega : n < m + 1),
          Nat.choose_eq_zero_of_lt (by omega : n + 1 < m + 1)]) m n

/-- Specialization of `PaperLib.Combinatorics.weightedDelannoy` at `β = 0`. -/
@[simp, grind =]
theorem weightedDelannoy_zero_right_param (α γ : R) (m n : ℕ) :
    weightedDelannoy α 0 γ m n = (m.choose n : R) * α ^ (m - n) * γ ^ n := by
  rw [← weightedDelannoy_swap, weightedDelannoy_zero_left_param]

/-- Rescaling identity: `D_{c*α, d*β, c*d*γ}(m, n) = c ^ m * d ^ n * D_{α, β, γ}(m, n)`. -/
theorem weightedDelannoy_rescale (c d α β γ : R) (m n : ℕ) :
    weightedDelannoy (c * α) (d * β) (c * d * γ) m n =
      c ^ m * d ^ n * weightedDelannoy α β γ m n :=
  weightedDelannoy_eq_of_rec (c * α) (d * β) (c * d * γ)
    (fun m n ↦ c ^ m * d ^ n * weightedDelannoy α β γ m n) (fun _ ↦ by simp [mul_pow])
    (fun _ ↦ by simp [mul_pow]) (fun _ _ ↦ by rw [weightedDelannoy_succ_succ]; ring) m n

@[simp, grind =]
theorem centralWeightedDelannoy_one (α β γ : R) :
    centralWeightedDelannoy α β γ 1 = 2 * α * β + γ := by
  rw [centralWeightedDelannoy_def, weightedDelannoy_succ_succ]
  simp only [weightedDelannoy_zero_left, weightedDelannoy_zero_right, pow_zero, mul_one]; ring

@[simp, grind =]
theorem centralWeightedDelannoy_two (α β γ : R) :
    centralWeightedDelannoy α β γ 2 = 6 * α ^ 2 * β ^ 2 + 6 * α * β * γ + γ ^ 2 := by
  rw [centralWeightedDelannoy_def, weightedDelannoy_succ_succ, weightedDelannoy_succ_succ,
    weightedDelannoy_succ_succ, weightedDelannoy_succ_succ, weightedDelannoy_succ_succ]
  simp only [weightedDelannoy_zero_left, weightedDelannoy_zero_right, pow_zero, pow_one, mul_one]
  ring

/-- Rescaling identity for `PaperLib.Combinatorics.centralWeightedDelannoy`. -/
theorem centralWeightedDelannoy_rescale (c d α β γ : R) (n : ℕ) :
    centralWeightedDelannoy (c * α) (d * β) (c * d * γ) n =
      (c * d) ^ n * centralWeightedDelannoy α β γ n := by
  rw [centralWeightedDelannoy_def, centralWeightedDelannoy_def, weightedDelannoy_rescale, mul_pow]

private lemma frayRoselleSum_eq_of_le (α β γ : R) {m n N : ℕ} (h : min m n ≤ N) :
    ∑ k ∈ Finset.range (min m n + 1),
        ((m + n - k).choose m : R) * (m.choose k : R) * α ^ (m - k) * β ^ (n - k) * γ ^ k =
      ∑ k ∈ Finset.range (N + 1),
        ((m + n - k).choose m : R) * (m.choose k : R) * α ^ (m - k) * β ^ (n - k) * γ ^ k :=
  Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ h)) fun k hk hnot ↦ by
    simp only [Finset.mem_range, not_lt] at hk hnot
    by_cases hkm : m < k
    · simp [Nat.choose_eq_zero_of_lt hkm]
    · simp [Nat.choose_eq_zero_of_lt (by omega : m + n - k < m)]

/-- First Fray–Roselle closed form for weighted Delannoy numbers over any commutative semiring:
`D_{α, β, γ}(m, n) = ∑ k ≤ min m n, C(m + n - k, m) * C(m, k) * α^(m - k) * β^(n - k) * γ^k`. -/
theorem weightedDelannoy_eq_sum_range (α β γ : R) (m n : ℕ) :
    weightedDelannoy α β γ m n = ∑ k ∈ Finset.range (min m n + 1),
      ((m + n - k).choose m : R) * (m.choose k : R) * α ^ (m - k) * β ^ (n - k) * γ ^ k := by
  let T (m n k : ℕ) : R :=
    ((m + n - k).choose m : R) * (m.choose k : R) * α ^ (m - k) * β ^ (n - k) * γ ^ k
  refine weightedDelannoy_eq_of_rec α β γ (fun m n ↦ ∑ k ∈ Finset.range (min m n + 1), T m n k)
    (fun _ ↦ by simp [T]) (fun _ ↦ by simp [T]) (fun m n ↦ ?_) m n
  let M : ℕ := min m n + 1
  rw [show min (m + 1) (n + 1) = M by omega,
    show ∑ k ∈ Finset.range (min m (n + 1) + 1), T m (n + 1) k = ∑ k ∈ Finset.range (M + 1),
      T m (n + 1) k from frayRoselleSum_eq_of_le α β γ (by omega),
    show ∑ k ∈ Finset.range (min (m + 1) n + 1), T (m + 1) n k = ∑ k ∈ Finset.range (M + 1),
      T (m + 1) n k from frayRoselleSum_eq_of_le α β γ (by omega),
    Finset.sum_range_succ' _ M, Finset.sum_range_succ' _ M, Finset.sum_range_succ' _ M]
  have h0 : T (m + 1) (n + 1) 0 = α * T m (n + 1) 0 + β * T (m + 1) n 0 := by
    simp only [T, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, pow_zero,
      choose_add_succ_succ, Nat.cast_add]; ring
  have hstep : ∀ j ∈ Finset.range M, T (m + 1) (n + 1) (j + 1) =
      α * T m (n + 1) (j + 1) + β * T (m + 1) n (j + 1) + γ * T m n j := by
    intro j hj
    have hjm : j ≤ m := by simp only [Finset.mem_range, M] at hj; omega
    have hjn : j ≤ n := by simp only [Finset.mem_range, M] at hj; omega
    have hα : (m.choose (j + 1) : R) * (α * α ^ (m - (j + 1))) =
        (m.choose (j + 1) : R) * α ^ (m - j) := by
      by_cases h : j < m
      · rw [show m - j = (m - (j + 1)) + 1 by omega, pow_succ']
      · simp [Nat.choose_eq_zero_of_lt (by omega : m < j + 1)]
    have hβ : ((m + n - j).choose (m + 1) : R) * (β * β ^ (n - (j + 1))) =
        ((m + n - j).choose (m + 1) : R) * β ^ (n - j) := by
      by_cases h : j < n
      · rw [show n - j = (n - (j + 1)) + 1 by omega, pow_succ']
      · simp [Nat.choose_eq_zero_of_lt (by omega : m + n - j < m + 1)]
    simp only [T, show m + 1 + (n + 1) - (j + 1) = (m + n - j) + 1 by omega,
      show m + (n + 1) - (j + 1) = m + n - j by omega,
      show m + 1 + n - (j + 1) = m + n - j by omega, Nat.add_sub_add_right]
    rw [Nat.choose_succ_succ (m + n - j) m, Nat.choose_succ_succ m j, Nat.cast_add, Nat.cast_add,
      pow_succ' γ j]
    trans ((m + n - j).choose m : R) * ((m.choose (j + 1) : R) * α ^ (m - j)) *
        β ^ (n - j) * (γ * γ ^ j) + (((m + n - j).choose (m + 1) : R) * β ^ (n - j)) *
        ((m.choose j : R) + (m.choose (j + 1) : R)) * α ^ (m - j) * (γ * γ ^ j) +
      γ * (((m + n - j).choose m : R) * (m.choose j : R) * α ^ (m - j) * β ^ (n - j) * γ ^ j)
    · ring
    · rw [← hα, ← hβ]; ring
  rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, h0]; ring

private lemma sum_choose_mul_choose_mul_choose (m n j : ℕ) (hj : j ≤ min m n) :
    ∑ k ∈ Finset.Icc j (min m n), m.choose k * n.choose k * k.choose j =
      (m + n - j).choose m * m.choose j := by
  have hstep : ∑ k ∈ Finset.Icc j (min m n), m.choose k * n.choose k * k.choose j =
      m.choose j * ∑ r ∈ Finset.range (min m n - j + 1), (m - j).choose r * n.choose (r + j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_nbij' (· - j) (· + j)
      (fun k hk ↦ by simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega)
      (fun r hr ↦ by simp only [Finset.mem_range, Finset.mem_Icc] at hr ⊢; omega)
      (fun k hk ↦ by simp only [Finset.mem_Icc] at hk; omega) (fun _ _ ↦ by omega) (fun k hk ↦ ?_)
    simp only [Finset.mem_Icc] at hk
    rw [show k - j + j = k by omega, mul_right_comm, Nat.choose_mul (by omega : j ≤ k)]; ring
  rw [hstep, mul_comm]; congr 1
  have hext : ∑ r ∈ Finset.range (min m n - j + 1), (m - j).choose r * n.choose (r + j) =
      ∑ r ∈ Finset.range (m - j + 1), (m - j).choose r * n.choose (r + j) :=
    Finset.sum_subset (Finset.range_mono (by omega)) fun r hr hnot ↦ by
      simp only [Finset.mem_range, not_lt] at hr hnot
      simp [Nat.choose_eq_zero_of_lt (by omega : n < r + j)]
  have htrunc : ∑ x ∈ Finset.range (m - j + 1), (m - j).choose x * n.choose (m - x) =
      ∑ x ∈ Finset.range (m + 1), (m - j).choose x * n.choose (m - x) :=
    Finset.sum_subset (Finset.range_mono (by omega)) fun x hx hnot ↦ by
      simp only [Finset.mem_range, not_lt] at hx hnot
      simp [Nat.choose_eq_zero_of_lt (by omega : m - j < x)]
  rw [hext, show m + n - j = (m - j) + n by omega, Nat.add_choose_eq,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y ↦ (m - j).choose x * n.choose y),
    ← htrunc, ← Finset.sum_range_reflect (fun x ↦ (m - j).choose x * n.choose (m - x)) (m - j + 1)]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  simp only [Finset.mem_range] at hr
  rw [show m - j + 1 - 1 - r = m - j - r by omega, show m - (m - j - r) = r + j by omega,
    Nat.choose_symm (by omega : r ≤ m - j)]

/-- Second Fray–Roselle closed form for weighted Delannoy numbers over any commutative semiring:
`D_{α, β, γ}(m, n) = ∑ k ≤ min m n, C(m, k) * C(n, k) * α^(m - k) * β^(n - k) * (α * β + γ)^k`. -/
theorem weightedDelannoy_eq_sum_choose_mul_choose (α β γ : R) (m n : ℕ) :
    weightedDelannoy α β γ m n = ∑ k ∈ Finset.range (min m n + 1),
      (m.choose k : R) * (n.choose k : R) * α ^ (m - k) * β ^ (n - k) * (α * β + γ) ^ k := by
  rw [weightedDelannoy_eq_sum_range]; let N : ℕ := min m n; symm
  trans ∑ k ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
      if j ≤ k then ((m.choose k * n.choose k * k.choose j : ℕ) : R) *
        α ^ (m - j) * β ^ (n - j) * γ ^ j else 0
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [add_comm (α * β) γ, add_pow, Finset.mul_sum, ← Finset.sum_filter,
      show (Finset.range (N + 1)).filter (fun j ↦ j ≤ k) = Finset.range (k + 1) by
        ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [show m - j = (m - k) + (k - j) by omega, show n - j = (n - k) + (k - j) by omega,
      pow_add, pow_add, mul_pow]
    push_cast; ring
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [← Finset.sum_filter,
      show (Finset.range (N + 1)).filter (fun k ↦ j ≤ k) = Finset.Icc j N by
        ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega,
      ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum,
      sum_choose_mul_choose_mul_choose m n j hjN]
    push_cast; ring

/-- Squared-binomial closed form for central weighted Delannoy numbers over any commutative
semiring. -/
theorem centralWeightedDelannoy_eq_sum_range (α β γ : R) (n : ℕ) :
    centralWeightedDelannoy α β γ n =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : R) ^ 2 * (α * β) ^ (n - k) * (α * β + γ) ^ k := by
  rw [centralWeightedDelannoy_def, weightedDelannoy_eq_sum_choose_mul_choose, min_self]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [sq, mul_pow]; ring

end CommSemiring

section Field

/-- Field factorization of the second Fray–Roselle closed form when `α ≠ 0` and `β ≠ 0`. -/
theorem weightedDelannoy_eq_pow_mul_sum_binom {K : Type*} [Field K] {α β : K}
    (hα : α ≠ 0) (hβ : β ≠ 0) (γ : K) (m n : ℕ) :
    weightedDelannoy α β γ m n = α ^ m * β ^ n *
      ∑ k ∈ Finset.range (min m n + 1),
        (m.choose k : K) * (n.choose k : K) * (1 + γ / (α * β)) ^ k := by
  rw [weightedDelannoy_eq_sum_choose_mul_choose, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkmin : k ≤ min m n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hαβ : α * β ≠ 0 := mul_ne_zero hα hβ
  rw [one_add_div hαβ, div_pow, show α ^ m = α ^ (m - k) * α ^ k by
      rw [← pow_add, Nat.sub_add_cancel (le_trans hkmin (min_le_left m n))],
    show β ^ n = β ^ (n - k) * β ^ k by
      rw [← pow_add, Nat.sub_add_cancel (le_trans hkmin (min_le_right m n))]]
  have hdiv := mul_div_cancel₀ ((α * β + γ) ^ k) (pow_ne_zero k hαβ)
  rw [mul_pow] at hdiv
  linear_combination -(m.choose k : K) * (n.choose k : K) * α ^ (m - k) * β ^ (n - k) * hdiv

end Field

section PathWeights

/-- Weight assigned to each `DelannoyStep`: East `α`, North `β`, North-East `γ`. -/
def DelannoyStep.weight {R : Type*} (α β γ : R) : DelannoyStep → R
  | .east => α | .north => β | .northEast => γ

@[simp, grind =]
theorem DelannoyStep.weight_east {R : Type*} (α β γ : R) :
    DelannoyStep.weight α β γ .east = α := by unfold DelannoyStep.weight; rfl

@[simp, grind =]
theorem DelannoyStep.weight_north {R : Type*} (α β γ : R) :
    DelannoyStep.weight α β γ .north = β := by unfold DelannoyStep.weight; rfl

@[simp, grind =]
theorem DelannoyStep.weight_northEast {R : Type*} (α β γ : R) :
    DelannoyStep.weight α β γ .northEast = γ := by unfold DelannoyStep.weight; rfl

/-- Multiplicative weight of a Delannoy lattice path `p`. -/
def delannoyPathWeight {R : Type*} [Monoid R] (α β γ : R) (p : List DelannoyStep) : R :=
  (p.map (DelannoyStep.weight α β γ)).prod

/-- Definitional unfolding lemma for `PaperLib.Combinatorics.delannoyPathWeight`. -/
theorem delannoyPathWeight_def {R : Type*} [Monoid R] (α β γ : R) (p : List DelannoyStep) :
    delannoyPathWeight α β γ p = (p.map (DelannoyStep.weight α β γ)).prod := by
  unfold delannoyPathWeight; rfl

@[simp, grind =]
theorem delannoyPathWeight_nil {R : Type*} [Monoid R] (α β γ : R) :
    delannoyPathWeight α β γ [] = 1 := by unfold delannoyPathWeight; rfl

@[simp, grind =]
theorem delannoyPathWeight_cons {R : Type*} [Monoid R] (α β γ : R) (s : DelannoyStep)
    (t : List DelannoyStep) :
    delannoyPathWeight α β γ (s :: t) =
      DelannoyStep.weight α β γ s * delannoyPathWeight α β γ t := by
  unfold delannoyPathWeight; rfl

@[simp]
theorem delannoyPathWeight_append {R : Type*} [Monoid R] (α β γ : R) (p q : List DelannoyStep) :
    delannoyPathWeight α β γ (p ++ q) =
      delannoyPathWeight α β γ p * delannoyPathWeight α β γ q := by simp [delannoyPathWeight_def]

@[simp]
theorem delannoyPathWeight_replicate {R : Type*} [Monoid R] (α β γ : R) (n : ℕ) (s : DelannoyStep) :
    delannoyPathWeight α β γ (List.replicate n s) = (DelannoyStep.weight α β γ s) ^ n := by
  simp [delannoyPathWeight_def]

/-- Path-weight interpretation of weighted Delannoy numbers over any semiring `R`: the sum of
`delannoyPathWeight α β γ` over `delannoyPaths n m` equals `weightedDelannoy α β γ m n`. -/
theorem sum_delannoyPathWeight_eq_weightedDelannoy {R : Type*} [Semiring R]
    (α β γ : R) (m n : ℕ) :
    ∑ p ∈ delannoyPaths n m, delannoyPathWeight α β γ p = weightedDelannoy α β γ m n := by
  refine (weightedDelannoy_eq_of_rec α β γ
    (fun m n ↦ ∑ p ∈ delannoyPaths n m, delannoyPathWeight α β γ p)
    (fun _ ↦ by
      rw [delannoyPaths_zero_right, Finset.sum_singleton, delannoyPathWeight_replicate]; rfl)
    (fun _ ↦ by
      rw [delannoyPaths_zero_left, Finset.sum_singleton, delannoyPathWeight_replicate]; rfl)
    (fun m n ↦ ?_) m n).symm
  have hdisj : ∀ (s₁ s₂ : Finset (List DelannoyStep)) {a₁ a₂ : DelannoyStep}, a₁ ≠ a₂ →
      Disjoint (s₁.image (a₁ :: ·)) (s₂.image (a₂ :: ·)) := fun s₁ s₂ _ _ h ↦
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
      rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨_, _, heq⟩
      exact h (List.cons.inj heq).1.symm
  have hunion : delannoyPaths (n + 1) (m + 1) =
      (((delannoyPaths (n + 1) m).image (DelannoyStep.east :: ·) ∪
        (delannoyPaths n (m + 1)).image (DelannoyStep.north :: ·)) ∪
        (delannoyPaths n m).image (DelannoyStep.northEast :: ·)) := by
    ext p; simp only [Finset.mem_union, Finset.mem_image, mem_delannoyPaths]
    cases p with
    | nil => simp
    | cons s _ =>
      cases s <;>
        simp only [List.count_cons, beq_iff_eq, ↓reduceIte, reduceCtorEq, List.cons.injEq,
          true_and, false_and, and_false, exists_eq_right, exists_false, or_false, false_or,
          or_self] <;> omega
  rw [hunion, Finset.sum_union (Finset.disjoint_union_left.mpr
      ⟨hdisj _ _ (by decide), hdisj _ _ (by decide)⟩), Finset.sum_union (hdisj _ _ (by decide)),
    Finset.sum_image fun _ _ _ _ h ↦ (List.cons.inj h).2,
    Finset.sum_image fun _ _ _ _ h ↦ (List.cons.inj h).2,
    Finset.sum_image fun _ _ _ _ h ↦ (List.cons.inj h).2]
  simp only [delannoyPathWeight_cons, DelannoyStep.weight_east, DelannoyStep.weight_north,
    DelannoyStep.weight_northEast, ← Finset.mul_sum]

/-- Underlying Delannoy step of a colored step in `Fin a ⊕ Fin b ⊕ Fin c`. -/
def delannoyStepOfColor {a b c : ℕ} : Fin a ⊕ Fin b ⊕ Fin c → DelannoyStep
  | Sum.inl _ => .east | Sum.inr (Sum.inl _) => .north | Sum.inr (Sum.inr _) => .northEast

@[simp, grind =]
theorem delannoyStepOfColor_inl {a b c : ℕ} (i : Fin a) :
    delannoyStepOfColor (a := a) (b := b) (c := c) (Sum.inl i) = .east := by
  unfold delannoyStepOfColor; rfl

@[simp, grind =]
theorem delannoyStepOfColor_inr_inl {a b c : ℕ} (j : Fin b) :
    delannoyStepOfColor (a := a) (b := b) (c := c) (Sum.inr (Sum.inl j)) = .north := by
  unfold delannoyStepOfColor; rfl

@[simp, grind =]
theorem delannoyStepOfColor_inr_inr {a b c : ℕ} (k : Fin c) :
    delannoyStepOfColor (a := a) (b := b) (c := c) (Sum.inr (Sum.inr k)) = .northEast := by
  unfold delannoyStepOfColor; rfl

private def coloredLifts (a b c : ℕ) :
    List DelannoyStep → Finset (List (Fin a ⊕ Fin b ⊕ Fin c))
  | [] => {[]}
  | s :: t => ((Finset.univ.filter fun x ↦ delannoyStepOfColor x = s) ×ˢ
      coloredLifts a b c t).map
        ⟨fun q ↦ q.1 :: q.2, fun _ _ h ↦ Prod.ext (List.cons.inj h).1 (List.cons.inj h).2⟩

private lemma mem_coloredLifts {a b c : ℕ} {p : List DelannoyStep}
    {w : List (Fin a ⊕ Fin b ⊕ Fin c)} :
    w ∈ coloredLifts a b c p ↔ w.map delannoyStepOfColor = p := by
  induction p generalizing w with
  | nil => cases w <;> simp [coloredLifts]
  | cons s t ih =>
    cases w with
    | nil => simp [coloredLifts]
    | cons x u =>
      rw [coloredLifts, Finset.mem_map]
      constructor
      · rintro ⟨⟨y, v⟩, hmem, heq⟩
        change y :: v = x :: u at heq
        rcases List.cons.inj heq with ⟨rfl, rfl⟩
        obtain ⟨hy, hv⟩ := Finset.mem_product.mp hmem
        exact congrArg₂ List.cons (Finset.mem_filter.mp hy).2 (ih.mp hv)
      · intro h
        change delannoyStepOfColor x :: u.map delannoyStepOfColor = s :: t at h
        obtain ⟨hx, hu⟩ := List.cons.inj h
        exact ⟨(x, u), Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, ih.mpr hu⟩, rfl⟩

private lemma card_coloredLifts (a b c : ℕ) (p : List DelannoyStep) :
    (coloredLifts a b c p).card = delannoyPathWeight a b c p := by
  induction p with
  | nil => simp [coloredLifts]
  | cons s _ ih =>
    have hcs : (Finset.univ.filter fun x : Fin a ⊕ Fin b ⊕ Fin c ↦ delannoyStepOfColor x = s).card =
        DelannoyStep.weight a b c s := by
      have hc : ∀ (k : ℕ) (f : Fin k → Fin a ⊕ Fin b ⊕ Fin c), Function.Injective f →
          (∀ x, delannoyStepOfColor x = s ↔ x ∈ Finset.univ.image f) →
          (Finset.univ.filter fun x ↦ delannoyStepOfColor x = s).card = k := fun k f hf hiff ↦ by
        rw [show (Finset.univ.filter fun x ↦ delannoyStepOfColor x = s) = Finset.univ.image f by
          ext x; simp [hiff x], Finset.card_image_of_injective _ hf, Finset.card_univ,
          Fintype.card_fin]
      cases s with
      | east =>
        exact hc a Sum.inl Sum.inl_injective fun x ↦ by
          cases x with | inl _ => simp | inr y => cases y <;> simp
      | north =>
        exact hc b (Sum.inr ∘ Sum.inl) (Sum.inr_injective.comp Sum.inl_injective) fun x ↦ by
          cases x with | inl _ => simp | inr y => cases y <;> simp
      | northEast =>
        exact hc c (Sum.inr ∘ Sum.inr) (Sum.inr_injective.comp Sum.inr_injective) fun x ↦ by
          cases x with | inl _ => simp | inr y => cases y <;> simp
    rw [coloredLifts, Finset.card_map, Finset.card_product, hcs, ih, delannoyPathWeight_cons]

-- On a boundary there is exactly one possible step sequence.  Do not build all words
-- in the three-letter uncolored alphabet merely to recover that singleton.
private def pathShapesForColoring : ℕ → ℕ → Finset (List DelannoyStep)
  | 0, n => {List.replicate n .north}
  | m + 1, 0 => {List.replicate (m + 1) .east}
  | m + 1, n + 1 => delannoyPaths (n + 1) (m + 1)

private lemma pathShapesForColoring_eq (m n : ℕ) :
    pathShapesForColoring m n = delannoyPaths n m := by
  cases m with
  | zero => exact (delannoyPaths_zero_right n).symm
  | succ m =>
    cases n with
    | zero => exact (delannoyPaths_zero_left (m + 1)).symm
    | succ n => rfl

private lemma pairwiseDisjoint_coloredLifts (a b c : ℕ) (S : Set (List DelannoyStep)) :
    S.PairwiseDisjoint (coloredLifts a b c) :=
  fun _ _ _ _ hpq ↦ Finset.disjoint_left.mpr fun _ hp hq ↦
    hpq ((mem_coloredLifts.mp hp).symm.trans (mem_coloredLifts.mp hq))

/-- The finite set of colored Delannoy lattice words to `(m, n)` with `(a, b, c)` step colors.
Generate the colorings of each admissible step sequence; different underlying paths have
disjoint sets of colorings. -/
def coloredDelannoyWords (a b c m n : ℕ) : Finset (List (Fin a ⊕ Fin b ⊕ Fin c)) :=
  (pathShapesForColoring m n).disjiUnion (coloredLifts a b c)
    (pairwiseDisjoint_coloredLifts _ _ _ _)

/-- Membership characterization for `PaperLib.Combinatorics.coloredDelannoyWords`. -/
@[simp, grind =]
theorem mem_coloredDelannoyWords {a b c m n : ℕ} {w : List (Fin a ⊕ Fin b ⊕ Fin c)} :
    w ∈ coloredDelannoyWords a b c m n ↔ w.map delannoyStepOfColor ∈ delannoyPaths n m := by
  simp [coloredDelannoyWords, mem_coloredLifts, pathShapesForColoring_eq]

/-- Colored-word interpretation of `PaperLib.Combinatorics.weightedDelannoy` over `ℕ`: the number
of colored Delannoy words to `(m, n)` with `(a, b, c)` step colors equals
`weightedDelannoy a b c m n`. -/
theorem card_coloredDelannoyWords_eq_weightedDelannoy (a b c m n : ℕ) :
    (coloredDelannoyWords a b c m n).card = weightedDelannoy a b c m n := by
  calc
    _ = ∑ p ∈ pathShapesForColoring m n, (coloredLifts a b c p).card :=
      Finset.card_disjiUnion _ _ (pairwiseDisjoint_coloredLifts _ _ _ _)
    _ = ∑ p ∈ delannoyPaths n m, delannoyPathWeight a b c p := by
      simp only [pathShapesForColoring_eq, card_coloredLifts]
    _ = _ := sum_delannoyPathWeight_eq_weightedDelannoy _ _ _ _ _

/-- Concrete witness: `D_{2, 1, 3}(2, 2) = 69`. -/
theorem weightedDelannoy_two_one_three_two_two : weightedDelannoy (2 : ℕ) 1 3 2 2 = 69 := by decide

/-- Concrete witness: `D_{2, 1, 3}(1, 2) = 12`. -/
theorem weightedDelannoy_two_one_three_one_two : weightedDelannoy (2 : ℕ) 1 3 1 2 = 12 := by decide

end PathWeights

section RealOrder

/-- Nonnegativity of real weighted Delannoy numbers for nonnegative weights. -/
theorem weightedDelannoy_nonneg {α β γ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (m n : ℕ) :
    0 ≤ weightedDelannoy α β γ m n :=
  weightedDelannoy_ind (fun m n ↦ 0 ≤ weightedDelannoy α β γ m n)
    (fun _ ↦ by rw [weightedDelannoy_zero_left]; positivity)
    (fun _ ↦ by rw [weightedDelannoy_zero_right]; positivity)
    (fun _ _ _ _ _ ↦ by rw [weightedDelannoy_succ_succ]; positivity) m n

/-- Strict positivity of real weighted Delannoy numbers when `0 < α`, `0 < β`, and `0 ≤ γ`. -/
theorem weightedDelannoy_pos {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 ≤ γ) (m n : ℕ) :
    0 < weightedDelannoy α β γ m n :=
  weightedDelannoy_ind (fun m n ↦ 0 < weightedDelannoy α β γ m n)
    (fun _ ↦ by rw [weightedDelannoy_zero_left]; positivity)
    (fun _ ↦ by rw [weightedDelannoy_zero_right]; positivity)
    (fun _ _ _ _ _ ↦ by rw [weightedDelannoy_succ_succ]; positivity) m n

/-- Monotonicity of real weighted Delannoy numbers in nonnegative step weights `(α, β, γ)`. -/
theorem weightedDelannoy_mono {α₁ β₁ γ₁ α₂ β₂ γ₂ : ℝ}
    (hα₁ : 0 ≤ α₁) (hβ₁ : 0 ≤ β₁) (hγ₁ : 0 ≤ γ₁)
    (hα : α₁ ≤ α₂) (hβ : β₁ ≤ β₂) (hγ : γ₁ ≤ γ₂) (m n : ℕ) :
    weightedDelannoy α₁ β₁ γ₁ m n ≤ weightedDelannoy α₂ β₂ γ₂ m n := by
  have : 0 ≤ α₂ := le_trans hα₁ hα; have : 0 ≤ β₂ := le_trans hβ₁ hβ
  have : 0 ≤ γ₂ := le_trans hγ₁ hγ
  exact weightedDelannoy_ind (fun m n ↦
      weightedDelannoy α₁ β₁ γ₁ m n ≤ weightedDelannoy α₂ β₂ γ₂ m n)
    (fun _ ↦ by rw [weightedDelannoy_zero_left, weightedDelannoy_zero_left]; gcongr)
    (fun _ ↦ by rw [weightedDelannoy_zero_right, weightedDelannoy_zero_right]; gcongr)
    (fun m n _ _ _ ↦ by
      rw [weightedDelannoy_succ_succ, weightedDelannoy_succ_succ]
      have := weightedDelannoy_nonneg hα₁ hβ₁ hγ₁ m (n + 1)
      have := weightedDelannoy_nonneg hα₁ hβ₁ hγ₁ (m + 1) n
      have := weightedDelannoy_nonneg hα₁ hβ₁ hγ₁ m n; gcongr) m n

/-- Sub-stochastic upper bound: `weightedDelannoy α β γ m n ≤ 1` when `α, β, γ ≥ 0` and
`α + β + γ ≤ 1`. -/
theorem weightedDelannoy_le_one_of_sum_le_one {α β γ : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hsum : α + β + γ ≤ 1) (m n : ℕ) :
    weightedDelannoy α β γ m n ≤ 1 :=
  weightedDelannoy_ind (fun m n ↦ weightedDelannoy α β γ m n ≤ 1)
    (fun _ ↦ by rw [weightedDelannoy_zero_left]; exact pow_le_one₀ hβ (by linarith))
    (fun _ ↦ by rw [weightedDelannoy_zero_right]; exact pow_le_one₀ hα (by linarith))
    (fun _ _ _ _ _ ↦ by rw [weightedDelannoy_succ_succ]; nlinarith) m n

/-- Stochastic unit-interval bound: `weightedDelannoy α β γ m n ∈ Set.Icc 0 1` when `α, β, γ ≥ 0`
and `α + β + γ = 1`. -/
theorem weightedDelannoy_mem_Icc_of_sum_eq_one {α β γ : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hsum : α + β + γ = 1) (m n : ℕ) :
    weightedDelannoy α β γ m n ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨weightedDelannoy_nonneg hα hβ hγ m n,
    weightedDelannoy_le_one_of_sum_le_one hα hβ hγ hsum.le m n⟩

end RealOrder

section HandaMohanty

private lemma legendre_coeff_recurrence (n k : ℕ) :
    (n + 2 : ℤ) * ((n + 2).choose k : ℤ) ^ 2 - (2 * n + 3 : ℤ) * ((n + 1).choose k : ℤ) ^ 2 -
      (2 * n + 3 : ℤ) * (if k = 0 then 0 else ((n + 1).choose (k - 1) : ℤ) ^ 2) +
      (n + 1 : ℤ) * (n.choose k : ℤ) ^ 2 -
      2 * (n + 1 : ℤ) * (if k = 0 then 0 else (n.choose (k - 1) : ℤ) ^ 2) +
      (n + 1 : ℤ) * (if k < 2 then 0 else (n.choose (k - 2) : ℤ) ^ 2) = 0 := by
  match k with
  | 0 => simp; ring
  | 1 =>
    simp only [Nat.choose_one_right, one_ne_zero, ↓reduceIte, Nat.sub_self, Nat.choose_zero_right,
      Nat.cast_one, one_pow, mul_one, Nat.reduceLT, mul_zero, add_zero, Nat.cast_add,
      Nat.cast_ofNat]; ring
  | j + 2 =>
    simp only [show j + 2 ≠ 0 by omega, show ¬ j + 2 < 2 by omega, ↓reduceIte, Nat.add_sub_cancel,
      show j + 2 - 1 = j + 1 by omega]
    by_cases hjn : n ≤ j
    · rw [Nat.choose_succ_succ (n + 1) (j + 1), Nat.choose_succ_succ n (j + 1),
        Nat.choose_succ_succ n j, Nat.choose_eq_zero_of_lt (by omega : n < j + 1),
        Nat.choose_eq_zero_of_lt (by omega : n < j + 2)]
      push_cast; ring
    · have hjlt : j < n := by omega
      have habs : ∀ r, r ≤ n → ((r : ℤ) + 1) * (n.choose (r + 1) : ℤ) =
          ((n : ℤ) - r) * (n.choose r : ℤ) := fun r hr ↦ by
        have h : ((n.choose (r + 1) * (r + 1) : ℕ) : ℤ) = ((n.choose r * (n - r) : ℕ) : ℤ) := by
          exact_mod_cast Nat.choose_succ_right_eq n r
        push_cast [Nat.cast_sub hr] at h; linarith
      have habs1 := habs j hjlt.le
      have habs2 : ((j : ℤ) + 2) * (n.choose (j + 2) : ℤ) =
          ((n : ℤ) - j - 1) * (n.choose (j + 1) : ℤ) := by
        have h := habs (j + 1) hjlt; push_cast at h; linarith
      have hpos : (0 : ℤ) < (n : ℤ) - j := by omega
      apply mul_left_cancel₀ (show (((n : ℤ) - j) * ((j : ℤ) + 2)) ≠ 0 by positivity)
      rw [mul_zero, Nat.choose_succ_succ (n + 1) (j + 1), Nat.choose_succ_succ n j,
        Nat.choose_succ_succ n (j + 1)]; push_cast
      linear_combination 2 * ((n : ℤ) + 2) * ((n : ℤ) - j) * (n.choose j : ℤ) * habs2 -
        2 * ((n : ℤ) + 2) * ((n : ℤ) - j - 1) * (n.choose (j + 1) : ℤ) * habs1 -
        2 * ((j : ℤ) + 2) * (n.choose (j + 1) : ℤ) * habs1 +
        2 * ((n : ℤ) - j) * (n.choose (j + 1) : ℤ) * habs2

private lemma sum_shift_v {R : Type*} [CommRing R] (f : ℕ → R) (u v : R) (m : ℕ) :
    v * ∑ k ∈ Finset.range (m + 1), f k * u ^ (m - k) * v ^ k = ∑ k ∈ Finset.range (m + 2),
      (if k = 0 then 0 else f (k - 1)) * u ^ (m + 1 - k) * v ^ k := by
  rw [Finset.sum_range_succ' _ (m + 1)]
  simp only [ite_true, zero_mul, add_zero, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel,
    Nat.add_sub_add_right, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [pow_succ']; ring

private lemma sum_shift_u {R : Type*} [CommRing R] (f : ℕ → R) (u v : R) (m : ℕ) :
    u * ∑ k ∈ Finset.range (m + 1), f k * u ^ (m - k) * v ^ k = ∑ k ∈ Finset.range (m + 2),
      (if k = m + 1 then 0 else f k) * u ^ (m + 1 - k) * v ^ k := by
  rw [Finset.sum_range_succ _ (m + 1)]
  simp only [ite_true, zero_mul, add_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [ite_eq_right (by omega : k ≠ m + 1), show m + 1 - k = (m - k) + 1 by omega, pow_succ']; ring

/-- Handa–Mohanty three-term recurrence for central weighted Delannoy numbers over any commutative
ring `R`:
`(n + 2) * d_{n + 2} = (2 * n + 3) * (2 * α * β + γ) * d_{n + 1} - (n + 1) * γ ^ 2 * d_n`. -/
theorem centralWeightedDelannoy_recurrence {R : Type*} [CommRing R] (α β γ : R) (n : ℕ) :
    (n + 2 : R) * centralWeightedDelannoy α β γ (n + 2) =
      (2 * n + 3 : R) * (2 * α * β + γ) * centralWeightedDelannoy α β γ (n + 1) -
        (n + 1 : R) * γ ^ 2 * centralWeightedDelannoy α β γ n := by
  rw [centralWeightedDelannoy_eq_sum_range, centralWeightedDelannoy_eq_sum_range,
    centralWeightedDelannoy_eq_sum_range]
  set u : R := α * β; set v : R := α * β + γ
  rw [show 2 * α * β + γ = u + v by simp only [u, v]; ring,
    show γ ^ 2 = u ^ 2 - 2 * u * v + v ^ 2 by simp only [u, v]; ring]
  let S (m : ℕ) : R := ∑ k ∈ Finset.range (m + 1), (m.choose k : R) ^ 2 * u ^ (m - k) * v ^ k
  have hSu : ∀ m, u * S m =
      ∑ k ∈ Finset.range (m + 2), (m.choose k : R) ^ 2 * u ^ (m + 1 - k) * v ^ k := fun m ↦ by
    rw [show S m = _ from rfl, sum_shift_u]
    exact Finset.sum_congr rfl fun k _ ↦ by split_ifs with hk <;> [subst hk; rfl]; simp
  have hS0uu : u ^ 2 * S n =
      ∑ k ∈ Finset.range (n + 3), (n.choose k : R) ^ 2 * u ^ (n + 2 - k) * v ^ k := by
    rw [sq, mul_assoc, hSu n, sum_shift_u]
    exact Finset.sum_congr rfl fun k _ ↦ by
      split_ifs with hk <;> [subst hk; rfl]; simp [Nat.choose_eq_zero_of_lt (by omega : n < n + 2)]
  have hS0vv : v ^ 2 * S n = ∑ k ∈ Finset.range (n + 3),
      (if k < 2 then 0 else (n.choose (k - 2) : R) ^ 2) * u ^ (n + 2 - k) * v ^ k := by
    rw [sq, mul_assoc, show v * S n = _ from sum_shift_v (fun k ↦ (n.choose k : R) ^ 2) u v n,
      sum_shift_v]
    exact Finset.sum_congr rfl fun k _ ↦ match k with
      | 0 | 1 => by simp
      | j + 2 => by simp [show ¬ j + 2 < 2 by omega]
  suffices hcomb : (n + 2 : R) * S (n + 2) - (2 * n + 3 : R) * (u + v) * S (n + 1) +
      (n + 1 : R) * (u ^ 2 - 2 * u * v + v ^ 2) * S n = 0 from
    eq_of_sub_eq_zero (by linear_combination hcomb)
  trans (n + 2 : R) * S (n + 2) - (2 * n + 3 : R) * (u * S (n + 1)) -
      (2 * n + 3 : R) * (v * S (n + 1)) + (n + 1 : R) * (u ^ 2 * S n) -
      2 * (n + 1 : R) * (v * (u * S n)) + (n + 1 : R) * (v ^ 2 * S n)
  · ring
  · rw [hSu (n + 1), show v * S (n + 1) = _ from
        sum_shift_v (fun k ↦ ((n + 1).choose k : R) ^ 2) u v (n + 1),
      hS0uu, hSu n, sum_shift_v, hS0vv]
    simp only [S, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hcast := congrArg (Int.cast : ℤ → R) (legendre_coeff_recurrence n k)
    simp only [Int.cast_zero, Int.cast_one, Int.cast_add, Int.cast_sub, Int.cast_mul,
      Int.cast_pow, Int.cast_natCast, Int.cast_ofNat, apply_ite (Int.cast : ℤ → R)] at hcast
    linear_combination (u ^ (n + 2 - k) * v ^ k) * hcast

end HandaMohanty

end PaperLib.Combinatorics

namespace PaperLib.Nat

/-- Vandermonde-style binomial closed form for Delannoy numbers:
`D(m, n) = ∑ k ∈ Finset.range (min m n + 1), (m + n - k).choose m * m.choose k`. -/
theorem delannoyNumber_eq_sum_range_choose_mul_choose (m n : ℕ) :
    delannoyNumber m n = ∑ k ∈ Finset.range (min m n + 1), (m + n - k).choose m * m.choose k := by
  simpa using PaperLib.Combinatorics.weightedDelannoy_eq_sum_range (1 : ℕ) 1 1 m n

/-- Comtet's three-term recurrence for central Delannoy numbers:
`(n + 2) * D(n + 2) + (n + 1) * D(n) = 3 * (2 * n + 3) * D(n + 1)`. -/
theorem centralDelannoyNumber_comtet_recurrence (n : ℕ) :
    (n + 2) * centralDelannoyNumber (n + 2) + (n + 1) * centralDelannoyNumber n =
      3 * (2 * n + 3) * centralDelannoyNumber (n + 1) := by
  have h := PaperLib.Combinatorics.centralWeightedDelannoy_recurrence (1 : ℤ) 1 1 n
  simp only [PaperLib.Combinatorics.centralWeightedDelannoy_one_one_one] at h; zify; linarith

private lemma centralDelannoyNumber_of_step {n a b c : ℕ}
    (ha : centralDelannoyNumber n = a) (hb : centralDelannoyNumber (n + 1) = b)
    (hc : (n + 2) * c + (n + 1) * a = 3 * (2 * n + 3) * b) :
    centralDelannoyNumber (n + 2) = c := by
  have h := centralDelannoyNumber_comtet_recurrence n; rw [ha, hb, ← hc] at h
  exact _root_.Nat.eq_of_mul_eq_mul_left (_root_.Nat.succ_pos (n + 1))
    (_root_.Nat.add_right_cancel h)

/-- Concrete evaluation witness: `D(3, 3) = 63`. -/
theorem centralDelannoyNumber_three : centralDelannoyNumber 3 = 63 :=
  centralDelannoyNumber_of_step centralDelannoyNumber_one centralDelannoyNumber_two rfl

/-- Concrete evaluation witness: `D(4, 4) = 321`. -/
theorem centralDelannoyNumber_four : centralDelannoyNumber 4 = 321 :=
  centralDelannoyNumber_of_step centralDelannoyNumber_two centralDelannoyNumber_three rfl

/-- Concrete evaluation witness: `D(5, 5) = 1683`. -/
theorem centralDelannoyNumber_five : centralDelannoyNumber 5 = 1683 :=
  centralDelannoyNumber_of_step centralDelannoyNumber_three centralDelannoyNumber_four rfl

/-- Concrete evaluation witness: `D(6, 6) = 8989`. -/
theorem centralDelannoyNumber_six : centralDelannoyNumber 6 = 8989 :=
  centralDelannoyNumber_of_step centralDelannoyNumber_four centralDelannoyNumber_five rfl

/-- Concrete evaluation witness: `D(7, 7) = 48639`. -/
theorem centralDelannoyNumber_seven : centralDelannoyNumber 7 = 48639 :=
  centralDelannoyNumber_of_step centralDelannoyNumber_five centralDelannoyNumber_six rfl

/-- Concrete evaluation witness: `D(8, 8) = 265729`. -/
theorem centralDelannoyNumber_eight : centralDelannoyNumber 8 = 265729 :=
  centralDelannoyNumber_of_step centralDelannoyNumber_six centralDelannoyNumber_seven rfl

end PaperLib.Nat

end
