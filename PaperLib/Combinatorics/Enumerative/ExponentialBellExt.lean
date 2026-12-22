module

public import PaperLib.Combinatorics.Enumerative.BellPolynomial
public import PaperLib.Combinatorics.Enumerative.ExponentialBell

/-!
# Partial and Complete Exponential Bell Polynomials

This module develops the algebraic and enumerative theory of the *partial* and *complete
exponential Bell polynomials* $B_{n, k}(x_1, \dots, x_{n-k+1})$ and $B_n(x_1, \dots, x_n)$ over
arbitrary commutative semirings, together with the sub-leading Bell remainder
$B_n^{\mathrm{rem}}(x)$ and the factorial and partition-multiplicity bridges to partial ordinary
Bell polynomials over characteristic-zero fields.

## Main declarations

- `Combinatorics.partialExpBell`, `Combinatorics.partialExpBell_def`,
  `Combinatorics.partialExpBell_zero_zero`, `Combinatorics.partialExpBell_succ_zero`,
  `Combinatorics.partialExpBell_zero_succ`, `Combinatorics.partialExpBell_succ_succ`,
  `Combinatorics.partialExpBell_eq_zero_of_lt`, `Combinatorics.partialExpBell_self`,
  `Combinatorics.partialExpBell_one`, `Combinatorics.partialExpBell_congr`,
  `Combinatorics.partialExpBell_smul`, `Combinatorics.map_partialExpBell`:
  triangular recurrence definition, boundary/diagonal/first-column evaluations, sharp support
  congruence, homogeneity, and ring homomorphism compatibility over commutative semirings.
- `Combinatorics.completeExpBell`, `Combinatorics.completeExpBell_def`,
  `Combinatorics.completeExpBell_zero`, `Combinatorics.completeExpBell_one`,
  `Combinatorics.completeExpBell_two`, `Combinatorics.completeExpBell_three`,
  `Combinatorics.completeExpBell_succ`, `Combinatorics.completeExpBell_eq_add_sum`,
  `Combinatorics.completeExpBell_congr`, `Combinatorics.map_completeExpBell`,
  `Combinatorics.completeExpBellRem`, `Combinatorics.completeExpBellRem_def`,
  `Combinatorics.completeExpBellRem_zero`, `Combinatorics.completeExpBellRem_one`,
  `Combinatorics.completeExpBell_eq_add_rem`, `Combinatorics.completeExpBellRem_two`,
  `Combinatorics.completeExpBellRem_three`, `Combinatorics.completeExpBellRem_congr`,
  `Combinatorics.map_completeExpBellRem`:
  complete exponential Bell polynomials, low-order evaluations, complete recurrence, leading-term
  decomposition $B_n(x) = x_n + B_n^{\mathrm{rem}}(x)$, and strict sub-leading support congruence.
- `Combinatorics.partialExpBell_eq_factorial_div_mul_ordBellPoly`,
  `Combinatorics.partialExpBell_eq_sum_multiplicity`:
  factorial bridge to `ordBellPoly` and explicit partition-multiplicity sum over any
  characteristic-zero field.

## References

- E. T. Bell, *Exponential polynomials*, Ann. of Math. **35** (1934), no. 2, 258–277.
- L. Comtet, *Advanced Combinatorics*, Reidel, Dordrecht, 1974.
- C. A. Charalambides, *Enumerative Combinatorics*, Chapman and Hall/CRC, 2018.
- D. Cvijović, *New identities for the partial Bell polynomials*, Appl. Math. Lett. **24** (2011),
  no. 9, 1544–1547.
-/

public section

namespace Combinatorics

/-! ### Partial and complete exponential Bell polynomials over commutative semirings -/

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- The partial exponential Bell polynomial $B_{n, k}(x_1, \dots, x_{n-k+1})$ evaluated on a
$1$-indexed sequence `x : ℕ → R` (with `x 0` unused), defined via
`Combinatorics.incompleteBellPoly`. -/
@[expose] def partialExpBell (n k : ℕ) (x : ℕ → R) : R :=
  incompleteBellPoly n k x

/-- Definitional pattern-matching unfolding of `partialExpBell`. -/
theorem partialExpBell_def (n k : ℕ) (x : ℕ → R) :
    partialExpBell n k x =
      match n, k with
      | 0, 0 => 1
      | _ + 1, 0 => 0
      | 0, _ + 1 => 0
      | m + 1, l + 1 =>
        ∑ j ∈ Finset.range (m + 1), (m.choose j : R) * x (j + 1) * partialExpBell (m - j) l x := by
  cases n <;> cases k <;> rfl

/-- Base value $B_{0, 0}(x) = 1$. -/
theorem partialExpBell_zero_zero (x : ℕ → R) : partialExpBell 0 0 x = 1 :=
  incompleteBellPoly_zero_zero x

/-- Boundary vanishing $B_{n + 1, 0}(x) = 0$. -/
@[simp] theorem partialExpBell_succ_zero (n : ℕ) (x : ℕ → R) :
    partialExpBell (n + 1) 0 x = 0 :=
  incompleteBellPoly_succ_zero n x

/-- Boundary vanishing $B_{0, k + 1}(x) = 0$. -/
@[simp] theorem partialExpBell_zero_succ (k : ℕ) (x : ℕ → R) :
    partialExpBell 0 (k + 1) x = 0 :=
  incompleteBellPoly_zero_succ k x

/-- Triangular recurrence formula for $B_{n + 1, k + 1}(x)$. -/
theorem partialExpBell_succ_succ (n k : ℕ) (x : ℕ → R) :
    partialExpBell (n + 1) (k + 1) x =
      ∑ j ∈ Finset.range (n + 1), (n.choose j : R) * x (j + 1) * partialExpBell (n - j) k x :=
  incompleteBellPoly_succ_succ n k x

/-- Vanishing above the diagonal: $B_{n, k}(x) = 0$ whenever $n < k$. -/
theorem partialExpBell_eq_zero_of_lt {n k : ℕ} (h : n < k) (x : ℕ → R) :
    partialExpBell n k x = 0 :=
  incompleteBellPoly_eq_zero_of_lt h x

/-- Diagonal evaluation: $B_{n, n}(x) = x_1^n$. -/
@[simp] theorem partialExpBell_self (n : ℕ) (x : ℕ → R) :
    partialExpBell n n x = x 1 ^ n :=
  incompleteBellPoly_self n x

/-- First-column evaluation: $B_{n, 1}(x) = x_n$ for $n \ge 1$. -/
theorem partialExpBell_one {n : ℕ} (hn : 1 ≤ n) (x : ℕ → R) :
    partialExpBell n 1 x = x n :=
  incompleteBellPoly_one hn x

/-- Sharp support congruence: $B_{n, k}(x)$ depends only on $x_1, \dots, x_{n - k + 1}$. -/
theorem partialExpBell_congr {n k : ℕ} {x y : ℕ → R}
    (h : ∀ m, 1 ≤ m → m ≤ n - k + 1 → x m = y m) :
    partialExpBell n k x = partialExpBell n k y := by
  rcases k with _ | k
  · cases n <;> rfl
  · rcases lt_or_ge n (k + 1) with hlt | hle
    · rw [partialExpBell_eq_zero_of_lt hlt, partialExpBell_eq_zero_of_lt hlt]
    · exact incompleteBellPoly_congr_sub (Nat.succ_pos k) hle h

/-- Homogeneity in the variable sequence: $B_{n, k}(c x) = c^k B_{n, k}(x)$. -/
theorem partialExpBell_smul (n k : ℕ) (c : R) (x : ℕ → R) :
    partialExpBell n k (fun j ↦ c * x j) = c ^ k * partialExpBell n k x :=
  incompleteBellPoly_smul n k c x

/-- Ring homomorphism compatibility of `partialExpBell`. -/
theorem map_partialExpBell {S : Type*} [CommSemiring S] (f : R →+* S) (n k : ℕ) (x : ℕ → R) :
    f (partialExpBell n k x) = partialExpBell n k (fun m ↦ f (x m)) :=
  map_incompleteBellPoly f n k x

/-- The complete exponential Bell polynomial $B_n(x_1, \dots, x_n) = \sum_{k=0}^{n} B_{n, k}(x)$
over any commutative semiring. -/
@[expose] def completeExpBell (n : ℕ) (x : ℕ → R) : R :=
  completeBellPoly n x

/-- Definitional unfolding of `completeExpBell`. -/
theorem completeExpBell_def (n : ℕ) (x : ℕ → R) :
    completeExpBell n x = ∑ k ∈ Finset.range (n + 1), partialExpBell n k x :=
  completeBellPoly_def n x

/-- Zeroth complete exponential Bell polynomial: $B_0(x) = 1$. -/
@[simp] theorem completeExpBell_zero (x : ℕ → R) : completeExpBell 0 x = 1 :=
  completeBellPoly_zero x

/-- First complete exponential Bell polynomial: $B_1(x) = x_1$. -/
@[simp] theorem completeExpBell_one (x : ℕ → R) : completeExpBell 1 x = x 1 :=
  completeBellPoly_one x

/-- Second complete exponential Bell polynomial: $B_2(x) = x_1^2 + x_2$. -/
theorem completeExpBell_two (x : ℕ → R) : completeExpBell 2 x = x 1 ^ 2 + x 2 := by
  rw [completeExpBell, completeBellPoly_two, add_comm]

/-- Third complete exponential Bell polynomial: $B_3(x) = x_1^3 + 3 x_1 x_2 + x_3$. -/
theorem completeExpBell_three (x : ℕ → R) :
    completeExpBell 3 x = x 1 ^ 3 + 3 * x 1 * x 2 + x 3 := by
  rw [completeExpBell, completeBellPoly_three]; ring

/-- Complete exponential Bell recurrence:
$B_{n+1}(x) = \sum_{j=0}^{n} \binom{n}{j} x_{j+1} B_{n-j}(x)$. -/
theorem completeExpBell_succ (n : ℕ) (x : ℕ → R) :
    completeExpBell (n + 1) x =
      ∑ j ∈ Finset.range (n + 1), (n.choose j : R) * x (j + 1) * completeExpBell (n - j) x :=
  completeBellPoly_succ_eq_sum_choose n x

/-- Leading-term decomposition of the complete exponential Bell polynomial:
for $n \ge 1$, $B_n(x) = x_n + \sum_{k=2}^{n} B_{n, k}(x)$. -/
theorem completeExpBell_eq_add_sum {n : ℕ} (hn : 1 ≤ n) (x : ℕ → R) :
    completeExpBell n x = x n + ∑ k ∈ Finset.Icc 2 n, partialExpBell n k x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [completeExpBell_def, Finset.sum_range_succ', partialExpBell_succ_zero, add_zero,
    Finset.sum_range_succ', partialExpBell_one (Nat.succ_pos m), add_comm]
  congr 1
  refine Finset.sum_bij (fun k _ ↦ k + 2) ?_ ?_ ?_ ?_
  · intro k hk; rw [Finset.mem_range] at hk; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro a _ b _ hab; exact Nat.add_right_cancel hab
  · intro k hk; rw [Finset.mem_Icc] at hk
    exact ⟨k - 2, Finset.mem_range.mpr (by omega), by omega⟩
  · intro k _; rfl

/-- Support congruence for `completeExpBell`: $B_n(x)$ depends only on $x_1, \dots, x_n$. -/
theorem completeExpBell_congr {n : ℕ} {x y : ℕ → R}
    (h : ∀ m, 1 ≤ m → m ≤ n → x m = y m) :
    completeExpBell n x = completeExpBell n y :=
  completeBellPoly_congr h

/-- Ring homomorphism compatibility of `completeExpBell`. -/
theorem map_completeExpBell {S : Type*} [CommSemiring S] (f : R →+* S) (n : ℕ) (x : ℕ → R) :
    f (completeExpBell n x) = completeExpBell n (fun m ↦ f (x m)) :=
  map_completeBellPoly f n x

/-- The Bell remainder $B_n^{\mathrm{rem}}(x) = \sum_{k=2}^{n} B_{n, k}(x)$ obtained by
removing the linear leading term $x_n$ from $B_n(x)$; it depends only on $x_1, \dots, x_{n-1}$. -/
@[expose] def completeExpBellRem (n : ℕ) (x : ℕ → R) : R :=
  ∑ k ∈ Finset.Icc 2 n, partialExpBell n k x

/-- Definitional unfolding of `completeExpBellRem`. -/
theorem completeExpBellRem_def (n : ℕ) (x : ℕ → R) :
    completeExpBellRem n x = ∑ k ∈ Finset.Icc 2 n, partialExpBell n k x := by rfl

/-- Zeroth Bell remainder: $B_0^{\mathrm{rem}}(x) = 0$. -/
@[simp] theorem completeExpBellRem_zero (x : ℕ → R) : completeExpBellRem 0 x = 0 := by
  simp [completeExpBellRem]

/-- First Bell remainder: $B_1^{\mathrm{rem}}(x) = 0$. -/
@[simp] theorem completeExpBellRem_one (x : ℕ → R) : completeExpBellRem 1 x = 0 := by
  simp [completeExpBellRem]

/-- Decomposition $B_n(x) = x_n + B_n^{\mathrm{rem}}(x)$ for $n \ge 1$. -/
theorem completeExpBell_eq_add_rem {n : ℕ} (hn : 1 ≤ n) (x : ℕ → R) :
    completeExpBell n x = x n + completeExpBellRem n x :=
  completeExpBell_eq_add_sum hn x

/-- Second Bell remainder: $B_2^{\mathrm{rem}}(x) = x_1^2$. -/
theorem completeExpBellRem_two (x : ℕ → R) : completeExpBellRem 2 x = x 1 ^ 2 := by
  simp [completeExpBellRem]

/-- Third Bell remainder: $B_3^{\mathrm{rem}}(x) = x_1^3 + 3 x_1 x_2$. -/
theorem completeExpBellRem_three (x : ℕ → R) :
    completeExpBellRem 3 x = x 1 ^ 3 + 3 * x 1 * x 2 := by
  rw [completeExpBellRem, show Finset.Icc 2 3 = {2, 3} by decide]
  rw [Finset.sum_pair (by decide), partialExpBell, partialExpBell,
    incompleteBellPoly_three_two, incompleteBellPoly_self]
  ring

/-- Strict sub-leading support congruence: $B_n^{\mathrm{rem}}(x)$ depends only on
$x_1, \dots, x_{n-1}$. -/
theorem completeExpBellRem_congr {n : ℕ} {x y : ℕ → R}
    (h : ∀ m, 1 ≤ m → m < n → x m = y m) :
    completeExpBellRem n x = completeExpBellRem n y := by
  rw [completeExpBellRem_def, completeExpBellRem_def]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  exact partialExpBell_congr fun m hm1 hm2 ↦ h m hm1 (by omega)

/-- Ring homomorphism compatibility of `completeExpBellRem`. -/
theorem map_completeExpBellRem {S : Type*} [CommSemiring S] (f : R →+* S) (n : ℕ) (x : ℕ → R) :
    f (completeExpBellRem n x) = completeExpBellRem n (fun m ↦ f (x m)) := by
  rw [completeExpBellRem_def, completeExpBellRem_def, map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ map_partialExpBell f n k x

end CommSemiring

/-! ### Bridge to partial ordinary Bell polynomials and partition-multiplicity sums -/

section FieldBridge

variable {R : Type*} [Field R] [CharZero R]

/-- Bridge between partial exponential Bell polynomials and partial ordinary Bell polynomials
over any characteristic-zero field:
$B_{n, k}(x) = \frac{n!}{k!} \widehat{B}_{n, k}(x_1 / 1!, x_2 / 2!, \dots)$. -/
theorem partialExpBell_eq_factorial_div_mul_ordBellPoly (n k : ℕ) (x : ℕ → R) :
    partialExpBell n k x =
      (n.factorial : R) / (k.factorial : R) *
        ordBellPoly n k (fun j ↦ x j / (j.factorial : R)) := by
  rw [partialExpBell, incompleteBellPoly_def]
  simp only [eq_ratCast, Rat.cast_div, Rat.cast_natCast, Rat.cast_inv, inv_mul_eq_div]

/-- Explicit partition-multiplicity expansion of the partial exponential Bell polynomial over any
characteristic-zero field: for $1 \le k \le n$,
$$B_{n, k}(x) = \sum_{\substack{j : \mathrm{Fin}(n - k + 1) \to \{0, \dots, k\} \\
  \sum j_i = k,\; \sum (i+1) j_i = n}}
  \frac{n!}{\prod_i j_i!} \prod_i \left(\frac{x_{i+1}}{(i+1)!}\right)^{j_i}.$$ -/
theorem partialExpBell_eq_sum_multiplicity {n k : ℕ} (_hk : 1 ≤ k) (hkn : k ≤ n) (x : ℕ → R) :
    partialExpBell n k x =
      ∑ j ∈ (Fintype.piFinset fun _ : Fin (n - k + 1) ↦ Finset.range (k + 1)).filter
          (fun j ↦ (∑ i, j i) = k ∧ (∑ i, (i.val + 1) * j i) = n),
        (n.factorial : R) / (∏ i, ((j i).factorial : R)) *
          ∏ i, (x (i.val + 1) / ((i.val + 1).factorial : R)) ^ (j i) := by
  rw [partialExpBell, incompleteBellPoly_eq_sum_fin hkn x]
  have hset :
      (Finset.finAntidiagonal (n - k + 1) k).filter
          (fun c ↦ ∑ j : Fin (n - k + 1), (j.val + 1) * c j = n) =
        (Fintype.piFinset fun _ : Fin (n - k + 1) ↦ Finset.range (k + 1)).filter
          (fun j ↦ (∑ i, j i) = k ∧ (∑ i, (i.val + 1) * j i) = n) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_finAntidiagonal, Fintype.mem_piFinset,
      Finset.mem_range]
    refine ⟨fun ⟨hsum, hwt⟩ ↦ ⟨fun i ↦ Nat.lt_succ_of_le ?_, hsum, hwt⟩,
      fun ⟨_, hsum, hwt⟩ ↦ ⟨hsum, hwt⟩⟩
    rw [← hsum]
    exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  rw [hset]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [eq_ratCast, Rat.cast_div, Rat.cast_natCast, Rat.cast_prod, Rat.cast_inv,
    inv_mul_eq_div]

end FieldBridge

end Combinatorics
