module

public import PaperLib.Combinatorics.Enumerative.BallotPath.SlopeBallot
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Combinatorics.Enumerative.Catalan.Basic
import TauCeti.Combinatorics.Enumerative.Catalan.Determinant
import TauCeti.Combinatorics.Enumerative.Catalan.Hankel
import TauCeti.Combinatorics.Enumerative.Catalan.Triangulation

/-!
# Catalan--Ballot Triangle, Power Moments, and Ratio Asymptotics

This module develops the algebraic, enumerative, and asymptotic theory of the transposed
Catalan--ballot triangle `Nat.ballotTriangle`
($C(n, k) = \frac{k}{n}\binom{2n - k - 1}{n - 1}$ for $1 \le k \le n$), bridged directly via
$C(n, k) = T(n - 1, n - k)$ to the Catalan triangle `PaperLib.Nat.catalanTriangle`
($T(s, t) = \binom{s + t}{s} - \binom{s + t}{s + 1}$ for $t \le s$) from
`PaperLib.Combinatorics.Enumerative.BallotPath.SlopeBallot`.

## Main declarations

- `Nat.catalanTriangle_pos`, `Nat.catalanTriangle_eq_choose_sub`, `Nat.catalanTriangle_one_right`:
  positivity, symmetric binomial-difference reflection, and column-`1` evaluation of
  `PaperLib.Nat.catalanTriangle`.
- `Nat.ballotTriangle`, `Nat.ballotTriangle_def`, `Nat.ballotTriangle_zero_right`,
  `Nat.ballotTriangle_zero_left`, `Nat.ballotTriangle_of_lt`,
  `Nat.ballotTriangle_eq_catalanTriangle`, `Nat.ballotTriangle_eq_of_le`,
  `Nat.mul_ballotTriangle_eq`, `Nat.ballotTriangle_eq_choose_sub_choose`,
  `Nat.ballotTriangle_eq_choose_sub`, `Nat.ballotTriangle_pos`: Catalan--ballot triangle
  $C(n, k)$, bridge to $T(n - 1, n - k)$, exact multiplication by $n$, and binomial-difference
  representations.
- `Nat.ballotTriangle_succ_succ`, `Nat.ballotTriangle_self`, `Nat.ballotTriangle_succ_self`,
  `Nat.ballotTriangle_pred_self`, `Nat.ballotTriangle_one`, `Nat.ballotTriangle_two`,
  `Nat.ballotTriangle_three_add_catalan`, `Nat.ballotTriangle_three`,
  `Nat.cast_ballotTriangle_three`, `Nat.ballotTriangle_four_add_two_mul_catalan`,
  `Nat.ballotTriangle_four`, `Nat.cast_ballotTriangle_four`: step recurrence and closed formulas
  for diagonal, subdiagonal, and columns $k = 1, 2, 3, 4$.
- `Nat.sum_Icc_ballotTriangle`, `Nat.sum_Icc_one_ballotTriangle`, `Nat.catalan_le_catalan_succ`,
  `Nat.sum_Icc_mul_ballotTriangle_add`, `Nat.sum_Icc_mul_ballotTriangle`,
  `Nat.cast_sum_Icc_mul_ballotTriangle`, `Nat.five_mul_catalan_succ_le_two_mul_catalan_add_two`,
  `Nat.sum_Icc_sq_mul_ballotTriangle_add`, `Nat.sum_Icc_sq_mul_ballotTriangle`,
  `Nat.cast_sum_Icc_sq_mul_ballotTriangle`: upper-tail telescoping sum, full-row Catalan sum, and
  exact first and second power moments over $\mathbb{N}$ and arbitrary rings.
- `Nat.sum_catalan_mul_ballotTriangle_one`, `Nat.sum_catalan_mul_ballotTriangle`:
  Catalan--ballot convolution identities.
- `Nat.tendsto_catalan_succ_div_catalan`, `Nat.tendsto_catalan_div_catalan_succ`,
  `Nat.tendsto_catalan_sub_one_div_catalan`, `Nat.tendsto_ballotTriangle_div_catalan`,
  `Nat.choose_mul_two_pow_le_choose`, `Nat.ballotTriangle_mul_two_pow_le`,
  `Nat.ballotTriangle_div_catalan_le`, `Nat.summable_mul_div_two_pow_of_bdd`,
  `Nat.tendsto_sum_ballotTriangle_div_catalan`: consecutive Catalan ratio limits, fixed-column
  asymptotic $C(n, k) / C_n \to k / 2^{k + 1}$, uniform $k / 2^{k - 1}$ domination, and Tannery
  dominated convergence for bounded-weight row sums.
- `Nat.hasSum_mul_add_div_two_pow`, `Nat.tsum_mul_add_div_two_pow`,
  `Nat.hasSum_four_mul_add_div_two_pow`, `Nat.tsum_four_mul_add_div_two_pow`,
  `Nat.hasSum_four_mul_add_one_div_two_pow`, `Nat.hasSum_four_mul_add_two_div_two_pow`,
  `Nat.hasSum_four_mul_add_three_div_two_pow`, `Nat.hasSum_four_mul_add_four_div_two_pow`,
  `Nat.hasSum_add_two_div_two_pow`, `Nat.tsum_add_two_div_two_pow`,
  `Nat.tendsto_sum_filter_mod_ballotTriangle_div_catalan`,
  `Nat.tendsto_sum_filter_mod_four_ballotTriangle_div_catalan`,
  `Nat.sum_Icc_two_ballotTriangle_four_mul`,
  `Nat.tendsto_sum_four_mul_ballotTriangle_div_catalan_succ`,
  `Nat.tendsto_sum_four_mul_ballotTriangle_div_catalan`: residue-class arithmetic-geometric series
  and asymptotic residue-class sums of the Catalan triangle.

## References

* Darren Glass, Joshua Wagner, *Arithmetical Structures on Paths With a Doubled Edge*,
  arXiv:1903.01398 (2019) (source licensed under CC BY 4.0).
-/

public section

open Filter Finset
open scoped Topology

namespace Nat

open PaperLib.Nat (catalanTriangle catalanTriangle_def catalanTriangle_zero_right
  catalanTriangle_eq_sub succ_mul_catalanTriangle catalanTriangle_eq_div catalanTriangle_self
  catalanTriangle_succ_self catalanTriangle_succ_recurrence)

/-! ### Auxiliary `catalanTriangle` identities and the transposed Catalan--ballot triangle -/

/-- Every Catalan-triangle entry `PaperLib.Nat.catalanTriangle s t` with `t ≤ s` is strictly
positive. -/
theorem catalanTriangle_pos {s t : ℕ} (h : t ≤ s) : 0 < catalanTriangle s t := by
  have hpos : 0 < (s + 1) * catalanTriangle s t := by
    rw [succ_mul_catalanTriangle h]
    exact Nat.mul_pos (Nat.succ_pos _) (Nat.choose_pos (Nat.le_add_right s t))
  exact Nat.pos_of_mul_pos_left hpos

/-- Symmetric binomial-difference formula `T(s, t) = \binom{s+t}{t} - \binom{s+t}{t-1}` for
`1 ≤ t ≤ s`. -/
theorem catalanTriangle_eq_choose_sub {s t : ℕ} (ht : 1 ≤ t) (h : t ≤ s) :
    catalanTriangle s t = (s + t).choose t - (s + t).choose (t - 1) := by
  rw [catalanTriangle_eq_sub h, Nat.choose_symm_add,
    Nat.choose_symm_of_eq_add (a := s + 1) (b := t - 1) (by lia)]

/-- Column `t = 1` of the Catalan triangle: `PaperLib.Nat.catalanTriangle s 1 = s` for all
`s : ℕ`. -/
theorem catalanTriangle_one_right (s : ℕ) : catalanTriangle s 1 = s := by
  rcases s with _ | m
  · simp
  · rw [catalanTriangle_eq_choose_sub le_rfl (Nat.succ_le_succ (Nat.zero_le m))]
    simp

/-- The Catalan--ballot triangle $C(n, k) = \frac{k}{n}\binom{2n - k - 1}{n - 1}$ for
$1 \le k \le n$ (equivalently `PaperLib.Nat.catalanTriangle (n - 1) (n - k)`), extended by $0$
outside $1 \le k \le n$. -/
@[expose] def ballotTriangle (n k : ℕ) : ℕ :=
  if 1 ≤ k ∧ k ≤ n then catalanTriangle (n - 1) (n - k) else 0

/-- Definitional expansion of `Nat.ballotTriangle`. -/
theorem ballotTriangle_def (n k : ℕ) :
    ballotTriangle n k = if 1 ≤ k ∧ k ≤ n then catalanTriangle (n - 1) (n - k) else 0 :=
  rfl

@[simp, grind =]
theorem ballotTriangle_zero_right (n : ℕ) : ballotTriangle n 0 = 0 := by
  simp [ballotTriangle_def]

@[simp, grind =]
theorem ballotTriangle_zero_left (k : ℕ) : ballotTriangle 0 k = 0 := by
  rw [ballotTriangle_def]
  split_ifs with h
  · lia
  · rfl

@[simp, grind =]
theorem ballotTriangle_of_lt {n k : ℕ} (h : n < k) : ballotTriangle n k = 0 := by
  rw [ballotTriangle_def]
  split_ifs with hle
  · lia
  · rfl

/-- Bridge identity `C(n, k) = PaperLib.Nat.catalanTriangle (n - 1) (n - k)` for `1 ≤ k ≤ n`. -/
theorem ballotTriangle_eq_catalanTriangle {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    ballotTriangle n k = catalanTriangle (n - 1) (n - k) := by
  rw [ballotTriangle_def]
  split_ifs with hle
  · rfl
  · lia

/-- Closed binomial quotient formula for `Nat.ballotTriangle n k` when `1 ≤ k ≤ n`. -/
theorem ballotTriangle_eq_of_le {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    ballotTriangle n k = k * (2 * n - k - 1).choose (n - 1) / n := by
  rw [ballotTriangle_eq_catalanTriangle hk hkn, catalanTriangle_eq_div (by lia),
    show n - 1 - (n - k) + 1 = k by lia, show n - 1 + (n - k) = 2 * n - k - 1 by lia,
    show n - 1 + 1 = n by lia]

/-- Exact multiplication identity `n * C(n, k) = k * (2 * n - k - 1).choose (n - 1)` for
`1 ≤ k ≤ n`. -/
theorem mul_ballotTriangle_eq {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    n * ballotTriangle n k = k * (2 * n - k - 1).choose (n - 1) := by
  have h := succ_mul_catalanTriangle (n := n - 1) (k := n - k) (by lia)
  rw [← ballotTriangle_eq_catalanTriangle hk hkn, show n - 1 + 1 = n by lia,
    show n - 1 - (n - k) + 1 = k by lia, show n - 1 + (n - k) = 2 * n - k - 1 by lia] at h
  exact h

/-- Difference-of-binomials formula `C(n, k) = (2 * n - k - 1).choose (n - 1) -
(2 * n - k - 1).choose n` for `1 ≤ k ≤ n`. -/
theorem ballotTriangle_eq_choose_sub_choose {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    ballotTriangle n k = (2 * n - k - 1).choose (n - 1) - (2 * n - k - 1).choose n := by
  rw [ballotTriangle_eq_catalanTriangle hk hkn, catalanTriangle_eq_sub (by lia)]
  congr 2 <;> lia

/-- Difference-of-binomials formula `C(n, k) = (2 * n - k - 1).choose (n - k) -
(2 * n - k - 1).choose (n - k - 1)` for `1 ≤ k < n`. -/
theorem ballotTriangle_eq_choose_sub {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    ballotTriangle n k = (2 * n - k - 1).choose (n - k) - (2 * n - k - 1).choose (n - k - 1) := by
  rw [ballotTriangle_eq_catalanTriangle hk hkn.le,
    catalanTriangle_eq_choose_sub (by lia) (by lia)]
  congr 2 <;> lia

/-- Every entry `C(n, k)` in the triangle `1 ≤ k ≤ n` is strictly positive. -/
theorem ballotTriangle_pos {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) : 0 < ballotTriangle n k := by
  rw [ballotTriangle_eq_catalanTriangle hk hkn]
  exact catalanTriangle_pos (by lia)

/-! ### Step recurrence, boundary columns, row sums, and power moments -/

/-- Step recurrence `C(n + 1, k + 1) = C(n, k) + C(n + 1, k + 2)` for all `n : ℕ` and `1 ≤ k`. -/
theorem ballotTriangle_succ_succ {n k : ℕ} (hk : 1 ≤ k) :
    ballotTriangle (n + 1) (k + 1) = ballotTriangle n k + ballotTriangle (n + 1) (k + 2) := by
  obtain hnk | hkn := lt_or_ge n k
  · rw [ballotTriangle_of_lt (by lia), ballotTriangle_of_lt hnk, ballotTriangle_of_lt (by lia)]
  · rcases eq_or_lt_of_le hkn with rfl | hlt
    · rw [ballotTriangle_eq_catalanTriangle (by lia) le_rfl,
        ballotTriangle_eq_catalanTriangle hk le_rfl, ballotTriangle_of_lt (by lia)]
      simp
    · rw [ballotTriangle_eq_catalanTriangle (by lia) (by lia),
        ballotTriangle_eq_catalanTriangle hk hkn,
        ballotTriangle_eq_catalanTriangle (by lia) (by lia)]
      have hb := catalanTriangle_succ_recurrence (n := n - 1) (k := n - k) (by lia) (by lia)
      have hs : n - 1 + 1 = n := by lia
      have hs1 : n + 1 - 1 = n := by lia
      have hk1 : n + 1 - (k + 1) = n - k := by lia
      have ht2 : n + 1 - (k + 2) = n - k - 1 := by lia
      rw [hs] at hb
      rw [hs1, hk1, ht2, hb, add_comm]

@[simp, grind =]
theorem ballotTriangle_self {n : ℕ} (hn : 1 ≤ n) : ballotTriangle n n = 1 := by
  rw [ballotTriangle_eq_catalanTriangle hn le_rfl, Nat.sub_self, catalanTriangle_zero_right]

@[simp, grind =]
theorem ballotTriangle_succ_self (n : ℕ) : ballotTriangle (n + 1) n = n := by
  rcases n with _ | m
  · simp
  · rw [ballotTriangle_eq_catalanTriangle (Nat.succ_pos m) (Nat.le_succ (m + 1)),
      show m + 1 + 1 - 1 = m + 1 by lia, show m + 1 + 1 - (m + 1) = 1 by lia,
      catalanTriangle_one_right]

/-- Subdiagonal evaluation `C(n, n - 1) = n - 1` for `1 ≤ n`. -/
theorem ballotTriangle_pred_self {n : ℕ} (hn : 1 ≤ n) : ballotTriangle n (n - 1) = n - 1 := by
  simpa only [Nat.sub_add_cancel hn] using ballotTriangle_succ_self (n - 1)

/-- First column evaluation `C(n, 1) = catalan (n - 1)` for `1 ≤ n`. -/
theorem ballotTriangle_one {n : ℕ} (hn : 1 ≤ n) : ballotTriangle n 1 = catalan (n - 1) := by
  rw [ballotTriangle_eq_catalanTriangle le_rfl hn, catalanTriangle_self]

/-- Second column evaluation `C(n, 2) = catalan (n - 1)` for `2 ≤ n`. -/
theorem ballotTriangle_two {n : ℕ} (hn : 2 ≤ n) : ballotTriangle n 2 = catalan (n - 1) := by
  rw [ballotTriangle_eq_catalanTriangle (by lia) hn,
    show n - 1 = n - 2 + 1 by lia, ← catalanTriangle_succ_self (n - 2), catalanTriangle_self]

/-- Addition-form third column identity `C(n, 3) + catalan (n - 2) = catalan (n - 1)` for
`2 ≤ n`. -/
theorem ballotTriangle_three_add_catalan {n : ℕ} (hn : 2 ≤ n) :
    ballotTriangle n 3 + catalan (n - 2) = catalan (n - 1) := by
  have hrec := ballotTriangle_succ_succ (n := n - 1) (k := 1) le_rfl
  rw [Nat.sub_add_cancel (by lia : 1 ≤ n), ballotTriangle_two hn,
    ballotTriangle_one (by lia : 1 ≤ n - 1), show n - 1 - 1 = n - 2 by lia] at hrec
  lia

/-- Third column evaluation `C(n, 3) = catalan (n - 1) - catalan (n - 2)` for `2 ≤ n`. -/
theorem ballotTriangle_three {n : ℕ} (hn : 2 ≤ n) :
    ballotTriangle n 3 = catalan (n - 1) - catalan (n - 2) :=
  eq_tsub_of_add_eq (ballotTriangle_three_add_catalan hn)

/-- Ring-cast third column identity `(C(n, 3) : R) = catalan (n - 1) - catalan (n - 2)` for
`2 ≤ n`. -/
theorem cast_ballotTriangle_three {R : Type*} [Ring R] {n : ℕ} (hn : 2 ≤ n) :
    (ballotTriangle n 3 : R) = (catalan (n - 1) : R) - (catalan (n - 2) : R) := by
  have h := congrArg (Nat.cast : ℕ → R) (ballotTriangle_three_add_catalan hn)
  push_cast at h
  exact eq_sub_of_add_eq h

/-- Addition-form fourth column identity `C(n, 4) + 2 * catalan (n - 2) = catalan (n - 1)` for
`3 ≤ n`. -/
theorem ballotTriangle_four_add_two_mul_catalan {n : ℕ} (hn : 3 ≤ n) :
    ballotTriangle n 4 + 2 * catalan (n - 2) = catalan (n - 1) := by
  have hrec := ballotTriangle_succ_succ (n := n - 1) (k := 2) (by lia)
  rw [Nat.sub_add_cancel (by lia : 1 ≤ n), ballotTriangle_two (by lia : 2 ≤ n - 1),
    show n - 1 - 1 = n - 2 by lia] at hrec
  have h3 := ballotTriangle_three_add_catalan (by lia : 2 ≤ n)
  lia

/-- Fourth column evaluation `C(n, 4) = catalan (n - 1) - 2 * catalan (n - 2)` for `3 ≤ n`. -/
theorem ballotTriangle_four {n : ℕ} (hn : 3 ≤ n) :
    ballotTriangle n 4 = catalan (n - 1) - 2 * catalan (n - 2) :=
  eq_tsub_of_add_eq (ballotTriangle_four_add_two_mul_catalan hn)

/-- Ring-cast fourth column identity `(C(n, 4) : R) = catalan (n - 1) - 2 * catalan (n - 2)` for
`3 ≤ n`. -/
theorem cast_ballotTriangle_four {R : Type*} [Ring R] {n : ℕ} (hn : 3 ≤ n) :
    (ballotTriangle n 4 : R) = (catalan (n - 1) : R) - 2 * (catalan (n - 2) : R) := by
  have h := congrArg (Nat.cast : ℕ → R) (ballotTriangle_four_add_two_mul_catalan hn)
  push_cast at h
  exact eq_sub_of_add_eq h

/-- Upper-tail telescoping identity `∑ k ∈ Finset.Icc s n, C(n, k) = C(n + 1, s + 1)` for all
`n : ℕ` and `1 ≤ s`. -/
theorem sum_Icc_ballotTriangle {n s : ℕ} (hs : 1 ≤ s) :
    ∑ k ∈ Finset.Icc s n, ballotTriangle n k = ballotTriangle (n + 1) (s + 1) := by
  obtain hns | hsn := lt_or_ge n s
  · rw [Finset.Icc_eq_empty (not_le.mpr hns), Finset.sum_empty,
      ballotTriangle_of_lt (Nat.succ_lt_succ hns)]
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hsn
    induction d generalizing s with
    | zero =>
      have hsn_eq : n = s := by lia
      subst hsn_eq
      rw [Finset.Icc_self, Finset.sum_singleton, ballotTriangle_self hs,
        ballotTriangle_self (by lia)]
    | succ d ih =>
      rw [← Finset.insert_Icc_add_one_left_eq_Icc hsn,
        Finset.sum_insert (by simp), ih (by lia) (by lia) (by lia),
        ← ballotTriangle_succ_succ hs]

/-- Full-row Catalan sum `∑ k ∈ Finset.Icc 1 n, C(n, k) = catalan n` for `1 ≤ n`. -/
theorem sum_Icc_one_ballotTriangle {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n, ballotTriangle n k = catalan n := by
  rw [sum_Icc_ballotTriangle le_rfl, ballotTriangle_two (by lia), Nat.add_sub_cancel]

private lemma sum_Icc_Icc_comm {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → ℕ → M) :
    ∑ s ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc s n, f s k =
      ∑ k ∈ Finset.Icc 1 n, ∑ s ∈ Finset.Icc 1 k, f s k := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_Icc] at hp ⊢
    lia
  · rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
    cases h
    rfl
  · intro q hq
    refine ⟨⟨q.2, q.1⟩, ?_, rfl⟩
    simp only [Finset.mem_sigma, Finset.mem_Icc] at hq ⊢
    lia
  · intro _ _
    rfl

private lemma sum_Icc_add_shift {M : Type*} [AddCommMonoid M] (a b c : ℕ) (g : ℕ → M) :
    ∑ s ∈ Finset.Icc a b, g (s + c) = ∑ m ∈ Finset.Icc (a + c) (b + c), g m := by
  refine Finset.sum_bij (fun s _ ↦ s + c) ?_ ?_ ?_ ?_
  · intro s hs
    simp only [Finset.mem_Icc] at hs ⊢
    lia
  · intro s₁ _ s₂ _ h
    lia
  · intro m hm
    simp only [Finset.mem_Icc] at hm
    exact ⟨m - c, Finset.mem_Icc.mpr ⟨by lia, by lia⟩, by lia⟩
  · intro _ _
    rfl

/-- Addition-form first moment `(∑ k ∈ Finset.Icc 1 n, k * C(n, k)) + catalan n = catalan (n + 1)`
for all `n : ℕ`. -/
theorem sum_Icc_mul_ballotTriangle_add (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, k * ballotTriangle n k) + catalan n = catalan (n + 1) := by
  have hdouble :
      ∑ k ∈ Finset.Icc 1 n, k * ballotTriangle n k =
        ∑ s ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc s n, ballotTriangle n k := by
    rw [sum_Icc_Icc_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul, Nat.add_sub_cancel]
  have htele :
      ∑ s ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc s n, ballotTriangle n k =
        ∑ j ∈ Finset.Icc 2 (n + 1), ballotTriangle (n + 1) j := by
    calc
      ∑ s ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc s n, ballotTriangle n k
        = ∑ s ∈ Finset.Icc 1 n, ballotTriangle (n + 1) (s + 1) := by
          refine Finset.sum_congr rfl fun s hs ↦ ?_
          exact sum_Icc_ballotTriangle (Finset.mem_Icc.mp hs).1
      _ = ∑ j ∈ Finset.Icc 2 (n + 1), ballotTriangle (n + 1) j :=
          sum_Icc_add_shift 1 n 1 (ballotTriangle (n + 1))
  have hc1 : catalan n = ballotTriangle (n + 1) 1 :=
    (ballotTriangle_one (Nat.succ_pos n)).symm
  have hsplit : insert 1 (Finset.Icc 2 (n + 1)) = Finset.Icc 1 (n + 1) :=
    Finset.insert_Icc_add_one_left_eq_Icc (Nat.succ_pos n)
  rw [hdouble, htele, hc1, add_comm,
    ← Finset.sum_insert (a := 1) (s := Finset.Icc 2 (n + 1)) (by simp),
    hsplit, sum_Icc_one_ballotTriangle (Nat.succ_pos n)]

/-- Monotonicity step `catalan n ≤ catalan (n + 1)` for all `n : ℕ`. -/
theorem catalan_le_catalan_succ (n : ℕ) : catalan n ≤ catalan (n + 1) := by
  rw [← sum_Icc_mul_ballotTriangle_add n]
  exact Nat.le_add_left _ _

/-- First-moment identity `∑ k ∈ Finset.Icc 1 n, k * C(n, k) = catalan (n + 1) - catalan n`
for all `n : ℕ`. -/
theorem sum_Icc_mul_ballotTriangle (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, k * ballotTriangle n k = catalan (n + 1) - catalan n :=
  eq_tsub_of_add_eq (sum_Icc_mul_ballotTriangle_add n)

/-- Ring-cast first-moment identity
`∑ k ∈ Finset.Icc 1 n, (k : R) * C(n, k) = catalan (n + 1) - catalan n` for all `n : ℕ`. -/
theorem cast_sum_Icc_mul_ballotTriangle {R : Type*} [Ring R] (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, (k : R) * (ballotTriangle n k : R) =
      (catalan (n + 1) : R) - (catalan n : R) := by
  have h := congrArg (Nat.cast : ℕ → R) (sum_Icc_mul_ballotTriangle_add n)
  push_cast at h
  exact eq_sub_of_add_eq h

/-- Growth inequality `5 * catalan (n + 1) ≤ 2 * catalan (n + 2)` for all `1 ≤ n`. -/
theorem five_mul_catalan_succ_le_two_mul_catalan_add_two {n : ℕ} (hn : 1 ≤ n) :
    5 * catalan (n + 1) ≤ 2 * catalan (n + 2) := by
  refine Nat.le_of_mul_le_mul_left ?_ (show 0 < n + 3 by lia)
  have hrec := add_two_mul_catalan_succ (n + 1)
  calc
    (n + 3) * (5 * catalan (n + 1))
      = (5 * n + 15) * catalan (n + 1) := by ring
    _ ≤ (8 * n + 12) * catalan (n + 1) := Nat.mul_le_mul_right _ (by lia)
    _ = 2 * (2 * (2 * (n + 1) + 1) * catalan (n + 1)) := by ring
    _ = 2 * ((n + 3) * catalan (n + 2)) := by rw [← hrec]
    _ = (n + 3) * (2 * catalan (n + 2)) := by ring

private lemma two_mul_card_pairs_Icc (k : ℕ) :
    2 * ∑ j ∈ Finset.Icc 1 k, j = k ^ 2 + k := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos m), Nat.mul_add, ih]
    ring

/-- Addition-form second moment
`(∑ k ∈ Finset.Icc 1 n, k ^ 2 * C(n, k)) + 5 * catalan (n + 1) = 2 * catalan (n + 2) + catalan n`
for all `n : ℕ`. -/
theorem sum_Icc_sq_mul_ballotTriangle_add (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, k ^ 2 * ballotTriangle n k) + 5 * catalan (n + 1) =
      2 * catalan (n + 2) + catalan n := by
  have htriple_lhs :
      2 * (∑ s ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc s n, ∑ k ∈ Finset.Icc j n,
          ballotTriangle n k) =
        (∑ k ∈ Finset.Icc 1 n, k ^ 2 * ballotTriangle n k) +
          ∑ k ∈ Finset.Icc 1 n, k * ballotTriangle n k := by
    have hswap1 :
        ∑ s ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc s n, ∑ k ∈ Finset.Icc j n, ballotTriangle n k =
          ∑ j ∈ Finset.Icc 1 n, j * ∑ k ∈ Finset.Icc j n, ballotTriangle n k := by
      rw [sum_Icc_Icc_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul, Nat.add_sub_cancel]
    have hswap2 :
        ∑ j ∈ Finset.Icc 1 n, j * ∑ k ∈ Finset.Icc j n, ballotTriangle n k =
          ∑ k ∈ Finset.Icc 1 n, (∑ j ∈ Finset.Icc 1 k, j) * ballotTriangle n k := by
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      exact sum_Icc_Icc_comm n (fun j k ↦ j * ballotTriangle n k)
    rw [hswap1, hswap2, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← mul_assoc, two_mul_card_pairs_Icc k, add_mul]
  have htriple_rhs :
      ∑ s ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc s n, ∑ k ∈ Finset.Icc j n, ballotTriangle n k =
        ∑ m ∈ Finset.Icc 3 (n + 2), ballotTriangle (n + 2) m := by
    calc
      ∑ s ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc s n, ∑ k ∈ Finset.Icc j n, ballotTriangle n k
        = ∑ s ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc s n, ballotTriangle (n + 1) (j + 1) := by
          refine Finset.sum_congr rfl fun s hs ↦ Finset.sum_congr rfl fun j hj ↦ ?_
          exact sum_Icc_ballotTriangle (le_trans (Finset.mem_Icc.mp hs).1 (Finset.mem_Icc.mp hj).1)
      _ = ∑ s ∈ Finset.Icc 1 n, ∑ m ∈ Finset.Icc (s + 1) (n + 1), ballotTriangle (n + 1) m :=
          Finset.sum_congr rfl fun s _ ↦ sum_Icc_add_shift s n 1 (ballotTriangle (n + 1))
      _ = ∑ s ∈ Finset.Icc 1 n, ballotTriangle (n + 2) (s + 2) := by
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          exact sum_Icc_ballotTriangle (Nat.le_add_left 1 s)
      _ = ∑ m ∈ Finset.Icc 3 (n + 2), ballotTriangle (n + 2) m :=
          sum_Icc_add_shift 1 n 2 (ballotTriangle (n + 2))
  have hrow :
      catalan (n + 2) =
        2 * catalan (n + 1) + ∑ m ∈ Finset.Icc 3 (n + 2), ballotTriangle (n + 2) m := by
    have h1 := sum_Icc_one_ballotTriangle (n := n + 2) (by lia)
    have hsplit1 : Finset.Icc 1 (n + 2) = insert 1 (Finset.Icc 2 (n + 2)) :=
      (Finset.insert_Icc_add_one_left_eq_Icc (a := 1) (b := n + 2) (by lia)).symm
    have hsplit2 : Finset.Icc 2 (n + 2) = insert 2 (Finset.Icc 3 (n + 2)) :=
      (Finset.insert_Icc_add_one_left_eq_Icc (a := 2) (b := n + 2) (by lia)).symm
    rw [hsplit1, Finset.sum_insert (by simp), hsplit2, Finset.sum_insert (by simp),
      ballotTriangle_one (by lia), ballotTriangle_two (by lia),
      show n + 2 - 1 = n + 1 by lia] at h1
    lia
  have hm1 := sum_Icc_mul_ballotTriangle_add n
  rw [htriple_rhs] at htriple_lhs
  lia

/-- Exact non-truncated second-moment identity
`∑ k ∈ Finset.Icc 1 n, k ^ 2 * C(n, k) = 2 * catalan (n + 2) - 5 * catalan (n + 1) + catalan n`
for all `1 ≤ n`. -/
theorem sum_Icc_sq_mul_ballotTriangle {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n, k ^ 2 * ballotTriangle n k =
      2 * catalan (n + 2) - 5 * catalan (n + 1) + catalan n := by
  have hle := five_mul_catalan_succ_le_two_mul_catalan_add_two hn
  have hadd := sum_Icc_sq_mul_ballotTriangle_add n
  lia

/-- Ring-cast second-moment identity
`∑ k ∈ Finset.Icc 1 n, (k : R) ^ 2 * C(n, k) = 2 * catalan (n + 2) - 5 * catalan (n + 1) +
catalan n` for all `n : ℕ`. -/
theorem cast_sum_Icc_sq_mul_ballotTriangle {R : Type*} [Ring R] (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, (k : R) ^ 2 * (ballotTriangle n k : R) =
      2 * (catalan (n + 2) : R) - 5 * (catalan (n + 1) : R) + (catalan n : R) := by
  have h := congrArg (Nat.cast : ℕ → R) (sum_Icc_sq_mul_ballotTriangle_add n)
  push_cast at h
  rw [eq_sub_of_add_eq h]
  abel

/-! ### Catalan--ballot convolution identities -/

/-- Column-one Catalan--ballot convolution
`∑ i ∈ Finset.Icc 1 (n - 1), catalan (i - 1) * C(n - i, 1) = C(n, 1)` for `2 ≤ n`. -/
theorem sum_catalan_mul_ballotTriangle_one {n : ℕ} (hn : 2 ≤ n) :
    ∑ i ∈ Finset.Icc 1 (n - 1), catalan (i - 1) * ballotTriangle (n - i) 1 =
      ballotTriangle n 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [show 2 + m - 1 = m + 1 by lia, ballotTriangle_one (by lia), show 2 + m - 1 = m + 1 by lia,
    catalan_succ, Fin.sum_univ_eq_sum_range (fun j ↦ catalan j * catalan (m - j))]
  refine Finset.sum_bij (fun i _ ↦ i - 1) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_Icc, Finset.mem_range] at hi ⊢
    lia
  · intro i₁ hi₁ i₂ hi₂ h
    simp only [Finset.mem_Icc] at hi₁ hi₂
    lia
  · intro j hj
    simp only [Finset.mem_range] at hj
    exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by lia, by lia⟩, by lia⟩
  · intro i hi
    simp only [Finset.mem_Icc] at hi
    rw [ballotTriangle_one (by lia), show 2 + m - i - 1 = m - (i - 1) by lia]

/-- General Catalan--ballot convolution
`∑ i ∈ Finset.Icc 1 (n - k + 1), catalan (i - 1) * C(n - i, k - 1) = C(n, k)` for `2 ≤ k ≤ n`. -/
theorem sum_catalan_mul_ballotTriangle {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) :
    ∑ i ∈ Finset.Icc 1 (n - k + 1), catalan (i - 1) * ballotTriangle (n - i) (k - 1) =
      ballotTriangle n k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction d using Nat.strongRecOn generalizing n with
  | ind d ih =>
    rcases d with _ | _ | m
    · rw [show n - (2 + 0) + 1 = n - 1 by lia, show 2 + 0 - 1 = 1 from rfl,
        sum_catalan_mul_ballotTriangle_one hkn, ballotTriangle_one (by lia),
        ballotTriangle_two hkn]
    · have h1 := sum_catalan_mul_ballotTriangle_one (n := n) (by lia)
      rw [show n - 1 = (n - 2) + 1 by lia, Finset.sum_Icc_succ_top (by lia),
        show n - (n - 2 + 1) = 1 by lia, ballotTriangle_self le_rfl, mul_one,
        show n - 2 + 1 - 1 = n - 2 by lia, ballotTriangle_one (by lia)] at h1
      have hcongr :
          ∑ i ∈ Finset.Icc 1 (n - 2), catalan (i - 1) * ballotTriangle (n - i) 2 =
            ∑ i ∈ Finset.Icc 1 (n - 2), catalan (i - 1) * ballotTriangle (n - i) 1 := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        simp only [Finset.mem_Icc] at hi
        rw [ballotTriangle_two (by lia), ballotTriangle_one (by lia)]
      rw [show n - (2 + 1) + 1 = n - 2 by lia, show 2 + 1 - 1 = 2 from rfl, hcongr]
      have h3 := ballotTriangle_three_add_catalan (n := n) (by lia)
      lia
    · have ih_prev := ih (m + 1) (by lia) (n := n) (by lia) (by lia)
      have ih_prev2 := ih m (by lia) (n := n - 1) (by lia) (by lia)
      have hstep_sum :
          ∑ i ∈ Finset.Icc 1 (n - (2 + (m + 1)) + 1),
              catalan (i - 1) * ballotTriangle (n - i) (2 + (m + 1) - 1) =
            (∑ i ∈ Finset.Icc 1 (n - 1 - (2 + m) + 1),
                catalan (i - 1) * ballotTriangle (n - 1 - i) (2 + m - 1)) +
              ∑ i ∈ Finset.Icc 1 (n - (2 + (m + 2)) + 1),
                catalan (i - 1) * ballotTriangle (n - i) (2 + (m + 2) - 1) := by
        have hrange : n - 1 - (2 + m) + 1 = n - (2 + (m + 1)) + 1 := by lia
        rw [hrange]
        have hsplit :
            ∑ i ∈ Finset.Icc 1 (n - (2 + (m + 1)) + 1),
                catalan (i - 1) * ballotTriangle (n - i) (2 + (m + 1) - 1) =
              (∑ i ∈ Finset.Icc 1 (n - (2 + (m + 1)) + 1),
                  catalan (i - 1) * ballotTriangle (n - 1 - i) (2 + m - 1)) +
                ∑ i ∈ Finset.Icc 1 (n - (2 + (m + 1)) + 1),
                  catalan (i - 1) * ballotTriangle (n - i) (2 + (m + 2) - 1) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          simp only [Finset.mem_Icc] at hi
          have hrec : ballotTriangle (n - i) (2 + (m + 1) - 1) =
              ballotTriangle (n - 1 - i) (2 + m - 1) +
                ballotTriangle (n - i) (2 + (m + 2) - 1) := by
            have hr := ballotTriangle_succ_succ (n := n - 1 - i) (k := m + 1) (by lia)
            have hl : ballotTriangle (n - i) (2 + (m + 1) - 1) =
                ballotTriangle (n - 1 - i + 1) (m + 1 + 1) := by congr 1 <;> lia
            have hr1 : ballotTriangle (n - 1 - i) (m + 1) =
                ballotTriangle (n - 1 - i) (2 + m - 1) := by congr 1; lia
            have hr2 : ballotTriangle (n - 1 - i + 1) (m + 1 + 2) =
                ballotTriangle (n - i) (2 + (m + 2) - 1) := by congr 1 <;> lia
            rw [hl, hr, hr1, hr2]
          rw [hrec, mul_add]
        rw [hsplit]
        congr 1
        have htop : n - (2 + (m + 1)) + 1 = (n - (2 + (m + 2)) + 1) + 1 := by lia
        rw [htop, Finset.sum_Icc_succ_top (by lia),
          ballotTriangle_of_lt (by lia : n - (n - (2 + (m + 2)) + 1 + 1) < 2 + (m + 2) - 1),
          mul_zero, add_zero]
      rw [ih_prev, ih_prev2] at hstep_sum
      have htri : ballotTriangle n (2 + (m + 1)) =
          ballotTriangle (n - 1) (2 + m) + ballotTriangle n (2 + (m + 2)) := by
        have ht := ballotTriangle_succ_succ (n := n - 1) (k := m + 2) (by lia)
        have hl : ballotTriangle n (2 + (m + 1)) =
            ballotTriangle (n - 1 + 1) (m + 2 + 1) := by congr 1 <;> lia
        have hr1 : ballotTriangle (n - 1) (m + 2) =
            ballotTriangle (n - 1) (2 + m) := by congr 1; lia
        have hr2 : ballotTriangle (n - 1 + 1) (m + 2 + 2) =
            ballotTriangle n (2 + (m + 2)) := by congr 1 <;> lia
        rw [hl, ht, hr1, hr2]
      exact Nat.add_left_cancel (hstep_sum.symm.trans htri)

/-! ### Ratio asymptotics, uniform domination, and residue-class series -/

private lemma catalan_pos_aux (n : ℕ) : 0 < catalan n := by
  have h : 0 < (n + 1) * catalan n := by
    rw [succ_mul_catalan_eq_centralBinom]
    exact centralBinom_pos n
  exact Nat.pos_of_mul_pos_left h

/-- The ratio of consecutive Catalan numbers `catalan (n + 1) / catalan n` tends to `4` as
`n → ∞`. -/
theorem tendsto_catalan_succ_div_catalan :
    Filter.Tendsto (fun n ↦ (catalan (n + 1) : ℝ) / (catalan n : ℝ)) Filter.atTop (nhds 4) := by
  have hden : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
  have hlim : Filter.Tendsto (fun n : ℕ ↦ (4 : ℝ) - 6 / ((n : ℝ) + 2)) Filter.atTop (nhds 4) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hden)
  refine hlim.congr fun n ↦ ?_
  have hcat : (catalan n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (catalan_pos_aux n).ne'
  have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
  have hrec : ((n : ℝ) + 2) * (catalan (n + 1) : ℝ) = (4 * (n : ℝ) + 2) * (catalan n : ℝ) := by
    have hnat : ((n + 2 : ℕ) : ℝ) * (catalan (n + 1) : ℝ) =
        ((2 * (2 * n + 1) : ℕ) : ℝ) * (catalan n : ℝ) := by
      exact_mod_cast add_two_mul_catalan_succ n
    push_cast at hnat
    linarith
  field_simp [hcat, hn2]
  linarith

/-- The reciprocal Catalan ratio `catalan n / catalan (n + 1)` tends to `1 / 4` as `n → ∞`. -/
theorem tendsto_catalan_div_catalan_succ :
    Filter.Tendsto (fun n ↦ (catalan n : ℝ) / (catalan (n + 1) : ℝ))
      Filter.atTop (nhds (1 / 4)) := by
  have h := tendsto_catalan_succ_div_catalan.inv₀ (by norm_num : (4 : ℝ) ≠ 0)
  simpa only [inv_div, one_div] using h

/-- The shifted Catalan ratio `catalan (n - 1) / catalan n` tends to `1 / 4` as `n → ∞`. -/
theorem tendsto_catalan_sub_one_div_catalan :
    Filter.Tendsto (fun n ↦ (catalan (n - 1) : ℝ) / (catalan n : ℝ))
      Filter.atTop (nhds (1 / 4)) := by
  refine (tendsto_catalan_div_catalan_succ.comp (tendsto_sub_atTop_nat 1)).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  simp only [Function.comp_apply, Nat.sub_add_cancel hn]

/-- For every fixed `k : ℕ`, the Catalan-triangle ratio `C(n, k) / catalan n` tends to
`k / 2 ^ (k + 1)` as `n → ∞`. -/
theorem tendsto_ballotTriangle_div_catalan (k : ℕ) :
    Filter.Tendsto (fun n ↦ (ballotTriangle n k : ℝ) / (catalan n : ℝ))
      Filter.atTop (nhds ((k : ℝ) / 2 ^ (k + 1))) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    rcases k with _ | _ | _ | m
    · simp only [ballotTriangle_zero_right, Nat.cast_zero, zero_div, tendsto_const_nhds]
    · rw [show ((1 : ℕ) : ℝ) / 2 ^ (1 + 1) = 1 / 4 by norm_num]
      refine tendsto_catalan_sub_one_div_catalan.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      rw [ballotTriangle_one hn]
    · rw [show ((2 : ℕ) : ℝ) / 2 ^ (2 + 1) = 1 / 4 by norm_num]
      refine tendsto_catalan_sub_one_div_catalan.congr' ?_
      filter_upwards [eventually_ge_atTop 2] with n hn
      rw [ballotTriangle_two hn]
    · have ih1 := ih (m + 2) (by lia)
      have ih0 := (ih (m + 1) (by lia)).comp (tendsto_sub_atTop_nat 1)
      have hcomb := ih1.sub (ih0.mul tendsto_catalan_sub_one_div_catalan)
      have htarget :
          ((m + 2 : ℕ) : ℝ) / 2 ^ (m + 2 + 1) -
              ((m + 1 : ℕ) : ℝ) / 2 ^ (m + 1 + 1) * (1 / 4) =
            ((m + 3 : ℕ) : ℝ) / 2 ^ (m + 3 + 1) := by
        push_cast
        ring
      rw [htarget] at hcomb
      refine hcomb.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      simp only [Function.comp_apply]
      have hrec : (ballotTriangle n (m + 2) : ℝ) =
          (ballotTriangle (n - 1) (m + 1) : ℝ) + (ballotTriangle n (m + 3) : ℝ) := by
        have h := ballotTriangle_succ_succ (n := n - 1) (k := m + 1) (by lia)
        rw [Nat.sub_add_cancel hn] at h
        exact_mod_cast h
      have hcat_prev : (catalan (n - 1) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (catalan_pos_aux (n - 1)).ne'
      rw [div_mul_div_cancel₀ hcat_prev, ← sub_div,
        show (ballotTriangle n (m + 2) : ℝ) - (ballotTriangle (n - 1) (m + 1) : ℝ) =
          (ballotTriangle n (m + 3) : ℝ) by linarith]

/-- Uniform binomial halving bound
`(2 * n - k - 1).choose (n - 1) * 2 ^ (k - 1) ≤ (2 * n - 2).choose (n - 1)` for `1 ≤ k ≤ n`. -/
theorem choose_mul_two_pow_le_choose {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    (2 * n - k - 1).choose (n - 1) * 2 ^ (k - 1) ≤ (2 * n - 2).choose (n - 1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction d with
  | zero =>
    rw [show 2 * n - (1 + 0) - 1 = 2 * n - 2 by lia, Nat.add_sub_cancel_left, pow_zero, mul_one]
  | succ d ih =>
    have hstep : (2 * n - (1 + (d + 1)) - 1).choose (n - 1) * 2 ≤
        (2 * n - (1 + d) - 1).choose (n - 1) := by
      set m := 2 * n - (1 + (d + 1)) - 1
      have hm1 : m + 1 = 2 * n - (1 + d) - 1 := by lia
      rw [← hm1]
      refine Nat.le_of_mul_le_mul_right ?_ (Nat.succ_pos m)
      have hchoose := Nat.choose_mul_succ_eq m (n - 1)
      calc
        m.choose (n - 1) * 2 * (m + 1)
          = 2 * (m.choose (n - 1) * (m + 1)) := by ring
        _ = 2 * ((m + 1).choose (n - 1) * (m + 1 - (n - 1))) := by rw [hchoose]
        _ = (m + 1).choose (n - 1) * (2 * (m + 1 - (n - 1))) := by ring
        _ ≤ (m + 1).choose (n - 1) * (m + 1) := Nat.mul_le_mul_left _ (by lia)
    calc
      (2 * n - (1 + (d + 1)) - 1).choose (n - 1) * 2 ^ (1 + (d + 1) - 1)
        = (2 * n - (1 + (d + 1)) - 1).choose (n - 1) * 2 * 2 ^ d := by
          rw [Nat.add_sub_cancel_left, pow_succ']
          ring
      _ ≤ (2 * n - (1 + d) - 1).choose (n - 1) * 2 ^ d := Nat.mul_le_mul_right _ hstep
      _ ≤ (2 * n - 2).choose (n - 1) := by
        simpa only [Nat.add_sub_cancel_left] using ih (by lia) (by lia)

/-- Uniform exact bound `C(n, k) * 2 ^ (k - 1) ≤ k * catalan n` for all `n, k : ℕ`. -/
theorem ballotTriangle_mul_two_pow_le (n k : ℕ) :
    ballotTriangle n k * 2 ^ (k - 1) ≤ k * catalan n := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  · obtain hnk | hkn := lt_or_ge n k
    · simp [ballotTriangle_of_lt hnk]
    · have hk : 1 ≤ k := Nat.pos_of_ne_zero hk0
      have hn : 0 < n := lt_of_lt_of_le hk hkn
      have hprev : ballotTriangle n k * 2 ^ (k - 1) ≤ k * catalan (n - 1) := by
        refine Nat.le_of_mul_le_mul_left ?_ hn
        calc
          n * (ballotTriangle n k * 2 ^ (k - 1))
            = (n * ballotTriangle n k) * 2 ^ (k - 1) := by ring
          _ = k * ((2 * n - k - 1).choose (n - 1) * 2 ^ (k - 1)) := by
            rw [mul_ballotTriangle_eq hk hkn]
            ring
          _ ≤ k * (2 * n - 2).choose (n - 1) :=
            Nat.mul_le_mul_left k (choose_mul_two_pow_le_choose hk hkn)
          _ = k * (n - 1).centralBinom := by
            rw [centralBinom_eq_two_mul_choose, show 2 * (n - 1) = 2 * n - 2 by lia]
          _ = k * (n * catalan (n - 1)) := by
            rw [← succ_mul_catalan_eq_centralBinom (n - 1), Nat.sub_add_cancel (hk.trans hkn)]
          _ = n * (k * catalan (n - 1)) := by ring
      refine hprev.trans (Nat.mul_le_mul_left k ?_)
      simpa only [Nat.sub_add_cancel (hk.trans hkn)] using catalan_le_catalan_succ (n - 1)

/-- Uniform real ratio upper bound `C(n, k) / catalan n ≤ k / 2 ^ (k - 1)` for all `n, k : ℕ`. -/
theorem ballotTriangle_div_catalan_le (n k : ℕ) :
    (ballotTriangle n k : ℝ) / (catalan n : ℝ) ≤ (k : ℝ) / 2 ^ (k - 1) := by
  have hcat : (0 : ℝ) < catalan n := Nat.cast_pos.mpr (catalan_pos_aux n)
  have hpow : (0 : ℝ) < 2 ^ (k - 1) := by positivity
  rw [div_le_div_iff₀ hcat hpow]
  exact_mod_cast ballotTriangle_mul_two_pow_le n k

private lemma k_div_two_pow_pred_eq (k : ℕ) :
    (k : ℝ) / 2 ^ (k - 1) = 2 * ((k : ℝ) * (1 / 2 : ℝ) ^ k) := by
  rcases k with _ | m
  · simp
  · rw [Nat.add_sub_cancel, one_div_pow, pow_succ]
    field_simp

/-- Every bounded weight sequence `w : ℕ → ℝ` produces a summable series
`fun k ↦ w k * (k / 2 ^ (k + 1))`. -/
theorem summable_mul_div_two_pow_of_bdd {w : ℕ → ℝ} (hw : ∃ C, ∀ k, |w k| ≤ C) :
    Summable (fun k : ℕ ↦ w k * ((k : ℝ) / 2 ^ (k + 1))) := by
  obtain ⟨C, hC⟩ := hw
  have hgeom : Summable (fun k : ℕ ↦ 2 * C * ((k : ℝ) * (1 / 2 : ℝ) ^ k)) :=
    (hasSum_coe_mul_geometric_of_norm_lt_one (r := (1 / 2 : ℝ)) (by norm_num)).summable.mul_left
      (2 * C)
  refine hgeom.of_norm_bounded fun k ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (k : ℝ) / 2 ^ (k + 1)),
    show 2 * C * ((k : ℝ) * (1 / 2 : ℝ) ^ k) = C * ((k : ℝ) / 2 ^ (k - 1)) by
      rw [k_div_two_pow_pred_eq]; ring]
  have hle : (k : ℝ) / 2 ^ (k + 1) ≤ (k : ℝ) / 2 ^ (k - 1) := by
    gcongr
    · exact one_le_two
    · lia
  exact mul_le_mul (hC k) hle (by positivity) ((abs_nonneg _).trans (hC 0))

/-- **Dominated convergence for weighted Catalan-triangle sums**: for any bounded weight sequence
`w : ℕ → ℝ`, `(∑ k ∈ Finset.Icc 1 n, w k * C(n, k)) / catalan n` tends to
`∑' k : ℕ, w k * (k / 2 ^ (k + 1))` as `n → ∞`. -/
theorem tendsto_sum_ballotTriangle_div_catalan {w : ℕ → ℝ} (hw : ∃ C, ∀ k, |w k| ≤ C) :
    Filter.Tendsto
      (fun n ↦ (∑ k ∈ Finset.Icc 1 n, w k * (ballotTriangle n k : ℝ)) / (catalan n : ℝ))
      Filter.atTop
      (nhds (∑' k : ℕ, w k * ((k : ℝ) / 2 ^ (k + 1)))) := by
  obtain ⟨C, hC⟩ := hw
  have hC0 : 0 ≤ C := (abs_nonneg (w 0)).trans (hC 0)
  have hbound_sum : Summable (fun k : ℕ ↦ 2 * C * ((k : ℝ) * (1 / 2 : ℝ) ^ k)) :=
    (hasSum_coe_mul_geometric_of_norm_lt_one (r := (1 / 2 : ℝ)) (by norm_num)).summable.mul_left
      (2 * C)
  have htannery := tendsto_tsum_of_dominated_convergence
    (f := fun n k ↦ w k * ((ballotTriangle n k : ℝ) / (catalan n : ℝ)))
    (g := fun k ↦ w k * ((k : ℝ) / 2 ^ (k + 1)))
    hbound_sum
    (fun k ↦ (tendsto_ballotTriangle_div_catalan k).const_mul (w k))
    (Eventually.of_forall fun n k ↦ by
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ (ballotTriangle n k : ℝ) / (catalan n : ℝ)),
        show 2 * C * ((k : ℝ) * (1 / 2 : ℝ) ^ k) = C * ((k : ℝ) / 2 ^ (k - 1)) by
          rw [k_div_two_pow_pred_eq]; ring]
      exact mul_le_mul (hC k) (ballotTriangle_div_catalan_le n k) (by positivity) hC0)
  refine htannery.congr fun n ↦ ?_
  rw [tsum_eq_sum (s := Finset.Icc 1 n)]
  · simp_rw [div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul]
  · intro k hk
    simp only [Finset.mem_Icc, not_and_or, not_le] at hk
    rcases hk with hk0 | hnk
    · rw [Nat.lt_one_iff.mp hk0, ballotTriangle_zero_right, Nat.cast_zero, zero_div, mul_zero]
    · rw [ballotTriangle_of_lt hnk, Nat.cast_zero, zero_div, mul_zero]

/-- Closed-form `HasSum` for the modulus-`m` arithmetic-geometric progression
`fun j ↦ (m * j + r) / 2 ^ (m * j + r + 1)` whenever `1 ≤ m`. -/
theorem hasSum_mul_add_div_two_pow {m : ℕ} (hm : 1 ≤ m) (r : ℕ) :
    HasSum (fun j : ℕ ↦ ((m : ℝ) * (j : ℝ) + (r : ℝ)) / 2 ^ (m * j + r + 1))
      (((m : ℝ) * 2 ^ m + (r : ℝ) * 2 ^ m * (2 ^ m - 1)) /
        (2 ^ (r + 1) * (2 ^ m - 1) ^ 2)) := by
  set q : ℝ := (1 / 2 : ℝ) ^ m
  have hpow_gt : (1 : ℝ) < 2 ^ m := one_lt_pow₀ one_lt_two (by lia)
  have hsub_ne : (2 : ℝ) ^ m - 1 ≠ 0 := sub_ne_zero.mpr hpow_gt.ne'
  have hpow_ne : (2 : ℝ) ^ m ≠ 0 := by positivity
  have hq_norm : ‖q‖ < 1 := by
    rw [Real.norm_of_nonneg (by positivity), show q = 1 / 2 ^ m by simp [q]]
    exact (div_lt_one (by positivity)).mpr hpow_gt
  have h1 := (hasSum_coe_mul_geometric_of_norm_lt_one hq_norm).mul_left (m : ℝ)
  have h2 := (hasSum_geometric_of_norm_lt_one hq_norm).mul_left (r : ℝ)
  have hcomb := (h1.add h2).div_const ((2 : ℝ) ^ (r + 1))
  have hval :
      ((m : ℝ) * (q / (1 - q) ^ 2) + (r : ℝ) * (1 - q)⁻¹) / 2 ^ (r + 1) =
        ((m : ℝ) * 2 ^ m + (r : ℝ) * 2 ^ m * (2 ^ m - 1)) /
          (2 ^ (r + 1) * (2 ^ m - 1) ^ 2) := by
    have hq_eq : q = 1 / 2 ^ m := by simp [q]
    have h1q : 1 - q ≠ 0 := by
      rw [hq_eq]
      intro hc
      have : (2 : ℝ) ^ m = 1 := by
        field_simp [hpow_ne] at hc
        linarith
      exact hpow_gt.ne' this
    rw [hq_eq]
    field_simp [hpow_ne, hsub_ne, h1q]
  rw [hval] at hcomb
  have hfun :
      (fun x : ℕ ↦ ((m : ℝ) * ((x : ℝ) * q ^ x) + (r : ℝ) * q ^ x) / 2 ^ (r + 1)) =
        (fun j : ℕ ↦ ((m : ℝ) * (j : ℝ) + (r : ℝ)) / 2 ^ (m * j + r + 1)) := by
    funext j
    have hqj : q ^ j = 1 / 2 ^ (m * j) := by
      rw [show q = 1 / 2 ^ m by simp [q], one_div_pow, ← pow_mul]
    rw [hqj, show m * j + r + 1 = m * j + (r + 1) by lia, pow_add (2 : ℝ) (m * j) (r + 1)]
    field_simp
  rwa [← hfun]

/-- Closed-form `tsum` for the modulus-`m` arithmetic-geometric progression
`∑' j : ℕ, (m * j + r) / 2 ^ (m * j + r + 1)` whenever `1 ≤ m`. -/
theorem tsum_mul_add_div_two_pow {m : ℕ} (hm : 1 ≤ m) (r : ℕ) :
    (∑' j : ℕ, ((m : ℝ) * (j : ℝ) + (r : ℝ)) / 2 ^ (m * j + r + 1)) =
      ((m : ℝ) * 2 ^ m + (r : ℝ) * 2 ^ m * (2 ^ m - 1)) /
        (2 ^ (r + 1) * (2 ^ m - 1) ^ 2) :=
  (hasSum_mul_add_div_two_pow hm r).tsum_eq

/-- Closed-form `HasSum` for the modulo-`4` arithmetic-geometric progression
`fun j ↦ (4 * j + r) / 2 ^ (4 * j + r + 1)` for any `r : ℕ`. -/
theorem hasSum_four_mul_add_div_two_pow (r : ℕ) :
    HasSum (fun j : ℕ ↦ (4 * (j : ℝ) + (r : ℝ)) / 2 ^ (4 * j + r + 1))
      ((64 + 240 * (r : ℝ)) / (225 * 2 ^ (r + 1))) := by
  have h := hasSum_mul_add_div_two_pow (m := 4) (by lia) r
  have hfun : (fun j : ℕ ↦ (((4 : ℕ) : ℝ) * (j : ℝ) + (r : ℝ)) / 2 ^ (4 * j + r + 1)) =
      (fun j : ℕ ↦ (4 * (j : ℝ) + (r : ℝ)) / 2 ^ (4 * j + r + 1)) := by
    funext j
    norm_num
  have hval : (((4 : ℕ) : ℝ) * 2 ^ 4 + (r : ℝ) * 2 ^ 4 * (2 ^ 4 - 1)) /
      (2 ^ (r + 1) * (2 ^ 4 - 1) ^ 2) = (64 + 240 * (r : ℝ)) / (225 * 2 ^ (r + 1)) := by
    norm_num
    ring
  rwa [hfun, hval] at h

/-- Closed-form `tsum` for `(4 * j + r) / 2 ^ (4 * j + r + 1)`:
`(64 + 240 * r) / (225 * 2 ^ (r + 1))`. -/
theorem tsum_four_mul_add_div_two_pow (r : ℕ) :
    (∑' j : ℕ, (4 * (j : ℝ) + (r : ℝ)) / 2 ^ (4 * j + r + 1)) =
      (64 + 240 * (r : ℝ)) / (225 * 2 ^ (r + 1)) :=
  (hasSum_four_mul_add_div_two_pow r).tsum_eq

/-- Residue `1 mod 4` geometric-arithmetical evaluation:
`∑_{j = 0}^∞ (4j + 1) / 2 ^ (4j + 2) = 76 / 225`. -/
theorem hasSum_four_mul_add_one_div_two_pow :
    HasSum (fun j : ℕ ↦ (4 * (j : ℝ) + 1) / 2 ^ (4 * j + 2)) (76 / 225) := by
  have h := hasSum_four_mul_add_div_two_pow 1
  norm_num at h
  exact h

/-- Residue `2 mod 4` geometric-arithmetical evaluation:
`∑_{j = 0}^∞ (4j + 2) / 2 ^ (4j + 3) = 68 / 225`. -/
theorem hasSum_four_mul_add_two_div_two_pow :
    HasSum (fun j : ℕ ↦ (4 * (j : ℝ) + 2) / 2 ^ (4 * j + 3)) (68 / 225) := by
  have h := hasSum_four_mul_add_div_two_pow 2
  norm_num at h
  exact h

/-- Residue `3 mod 4` geometric-arithmetical evaluation:
`∑_{j = 0}^∞ (4j + 3) / 2 ^ (4j + 4) = 49 / 225`. -/
theorem hasSum_four_mul_add_three_div_two_pow :
    HasSum (fun j : ℕ ↦ (4 * (j : ℝ) + 3) / 2 ^ (4 * j + 4)) (49 / 225) := by
  have h := hasSum_four_mul_add_div_two_pow 3
  norm_num at h
  exact h

/-- Residue `0 mod 4` (`r = 4`) geometric-arithmetical evaluation:
`∑_{j = 0}^∞ (4j + 4) / 2 ^ (4j + 5) = 32 / 225`. -/
theorem hasSum_four_mul_add_four_div_two_pow :
    HasSum (fun j : ℕ ↦ (4 * (j : ℝ) + 4) / 2 ^ (4 * j + 5)) (32 / 225) := by
  have h := hasSum_four_mul_add_div_two_pow 4
  norm_num at h
  exact h

/-- Shifted geometric-arithmetical evaluation
`∑_{j = 0}^∞ (j + 2) / 2 ^ (4 * (j + 2) - 3) = 31 / 450`. -/
theorem hasSum_add_two_div_two_pow :
    HasSum (fun j : ℕ ↦ ((j : ℝ) + 2) / 2 ^ (4 * (j + 2) - 3)) (31 / 450) := by
  have h4 := hasSum_four_mul_add_four_div_two_pow
  rw [← hasSum_nat_add_iff' 1] at h4
  simp only [Finset.sum_range_one, Nat.cast_zero, mul_zero, zero_add] at h4
  have hmul := h4.mul_left (4 : ℝ)
  have hval : 4 * ((32 : ℝ) / 225 - 4 / 2 ^ 5) = 31 / 450 := by norm_num
  rw [hval] at hmul
  have hfun :
      (fun n : ℕ ↦ 4 * ((4 * ((n + 1 : ℕ) : ℝ) + 4) / 2 ^ (4 * (n + 1) + 5))) =
        (fun j : ℕ ↦ ((j : ℝ) + 2) / 2 ^ (4 * (j + 2) - 3)) := by
    funext j
    have hexp : 4 * (j + 1) + 5 = (4 * (j + 2) - 3) + 4 := by lia
    rw [hexp, pow_add, Nat.cast_add, Nat.cast_one]
    field_simp
    ring
  rwa [hfun] at hmul

/-- Shifted `tsum` evaluation `∑' j : ℕ, (j + 2) / 2 ^ (4 * (j + 2) - 3) = 31 / 450`. -/
theorem tsum_add_two_div_two_pow :
    (∑' j : ℕ, ((j : ℝ) + 2) / 2 ^ (4 * (j + 2) - 3)) = 31 / 450 :=
  hasSum_add_two_div_two_pow.tsum_eq

/-- General residue-class asymptotic limit for the Catalan triangle: for `1 ≤ r ≤ m`,
`(∑_{1 ≤ k ≤ n, k ≡ r (mod m)} C(n, k)) / catalan n` tends to
`(m * 2 ^ m + r * 2 ^ m * (2 ^ m - 1)) / (2 ^ (r + 1) * (2 ^ m - 1) ^ 2)`. -/
theorem tendsto_sum_filter_mod_ballotTriangle_div_catalan {m r : ℕ} (hr1 : 1 ≤ r) (hrm : r ≤ m) :
    Filter.Tendsto
      (fun n ↦ (∑ k ∈ (Finset.Icc 1 n).filter (fun k ↦ k % m = r % m),
          (ballotTriangle n k : ℝ)) / (catalan n : ℝ))
      Filter.atTop
      (nhds (((m : ℝ) * 2 ^ m + (r : ℝ) * 2 ^ m * (2 ^ m - 1)) /
        (2 ^ (r + 1) * (2 ^ m - 1) ^ 2))) := by
  classical
  have hm : 1 ≤ m := hr1.trans hrm
  set w : ℕ → ℝ := fun k ↦ if k % m = r % m then 1 else 0
  have hw : ∃ C, ∀ k, |w k| ≤ C := ⟨1, fun k ↦ by
    dsimp [w]
    split_ifs <;> norm_num⟩
  have hlim := tendsto_sum_ballotTriangle_div_catalan hw
  have htsum :
      (∑' k : ℕ, w k * ((k : ℝ) / 2 ^ (k + 1))) =
        ((m : ℝ) * 2 ^ m + (r : ℝ) * 2 ^ m * (2 ^ m - 1)) /
          (2 ^ (r + 1) * (2 ^ m - 1) ^ 2) := by
    let e : ℕ → ℕ := fun j ↦ m * j + r
    have he : Function.Injective e := fun j₁ j₂ h ↦ by
      dsimp [e] at h
      exact Nat.eq_of_mul_eq_mul_left hm (Nat.add_right_cancel h)
    have hhas : HasSum (fun k : ℕ ↦ w k * ((k : ℝ) / 2 ^ (k + 1)))
        (((m : ℝ) * 2 ^ m + (r : ℝ) * 2 ^ m * (2 ^ m - 1)) /
          (2 ^ (r + 1) * (2 ^ m - 1) ^ 2)) := by
      rw [← he.hasSum_iff]
      · have hcomp :
            ((fun k : ℕ ↦ w k * ((k : ℝ) / 2 ^ (k + 1))) ∘ e) =
              (fun j : ℕ ↦ ((m : ℝ) * (j : ℝ) + (r : ℝ)) / 2 ^ (m * j + r + 1)) := by
          funext j
          dsimp [Function.comp, e, w]
          have hmod_eq : (m * j + r) % m = r % m := Nat.mul_add_mod m j r
          simp only [hmod_eq, ↓reduceIte, one_mul]
          push_cast
          ring
        rw [hcomp]
        exact hasSum_mul_add_div_two_pow hm r
      · intro k hk
        by_contra hne
        apply hk
        rcases eq_or_ne k 0 with rfl | hk0
        · simp at hne
        · have hmod : k % m = r % m := by
            dsimp [w] at hne
            split_ifs at hne with hm_eq
            · exact hm_eq
            · simp at hne
          rcases lt_or_eq_of_le hrm with hlt | hr_eq
          · rw [Nat.mod_eq_of_lt hlt] at hmod
            refine ⟨k / m, ?_⟩
            dsimp [e]
            have hdiv := Nat.div_add_mod k m
            lia
          · subst hr_eq
            rw [Nat.mod_self] at hmod
            have hq : 1 ≤ k / r := by
              have hdiv := Nat.div_add_mod k r
              rw [hmod, add_zero] at hdiv
              rcases eq_or_ne (k / r) 0 with hq0 | hq0
              · rw [hq0, mul_zero] at hdiv
                exact absurd hdiv.symm hk0
              · exact Nat.pos_of_ne_zero hq0
            refine ⟨k / r - 1, ?_⟩
            dsimp [e]
            have hdiv := Nat.div_add_mod k r
            rw [hmod, add_zero] at hdiv
            calc
              r * (k / r - 1) + r = r * (k / r - 1 + 1) := by ring
              _ = r * (k / r) := by rw [Nat.sub_add_cancel hq]
              _ = k := hdiv
    exact hhas.tsum_eq
  rw [htsum] at hlim
  refine hlim.congr fun n ↦ ?_
  congr 1
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  dsimp [w]
  split_ifs <;> simp

/-- Modulo-`4` residue-class asymptotic limit for the Catalan triangle: for `1 ≤ r ≤ 4`,
`(∑_{1 ≤ k ≤ n, k ≡ r (mod 4)} C(n, k)) / catalan n` tends to
`(64 + 240 * r) / (225 * 2 ^ (r + 1))`. -/
theorem tendsto_sum_filter_mod_four_ballotTriangle_div_catalan {r : ℕ}
    (hr1 : 1 ≤ r) (hr4 : r ≤ 4) :
    Filter.Tendsto
      (fun n ↦ (∑ k ∈ (Finset.Icc 1 n).filter (fun k ↦ k % 4 = r % 4),
          (ballotTriangle n k : ℝ)) / (catalan n : ℝ))
      Filter.atTop
      (nhds ((64 + 240 * (r : ℝ)) / (225 * 2 ^ (r + 1)))) := by
  have h := tendsto_sum_filter_mod_ballotTriangle_div_catalan (m := 4) hr1 hr4
  convert h using 2
  norm_num
  ring

/-- Reindexing identity expressing `∑ j ∈ Finset.Icc 2 (m / 4), C(m, 4 * j)` as the `0 mod 4`
row sum minus `C(m, 4)` in any additive commutative group. -/
theorem sum_Icc_two_ballotTriangle_four_mul {R : Type*} [Ring R] (m : ℕ) :
    (∑ j ∈ Finset.Icc 2 (m / 4), (ballotTriangle m (4 * j) : R)) =
      (∑ k ∈ (Finset.Icc 1 m).filter (fun k ↦ k % 4 = 0), (ballotTriangle m k : R)) -
        (ballotTriangle m 4 : R) := by
  obtain hm4 | h4m := lt_or_ge m 4
  · have hdiv : m / 4 = 0 := Nat.div_eq_of_lt hm4
    have hempty : (Finset.Icc 1 m).filter (fun k ↦ k % 4 = 0) = ∅ := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false, not_and]
      intro hk
      lia
    rw [hdiv, Finset.Icc_eq_empty (by lia), hempty, Finset.sum_empty, Finset.sum_empty,
      ballotTriangle_of_lt hm4, Nat.cast_zero, sub_zero]
  · have hbij :
        (∑ j ∈ Finset.Icc 1 (m / 4), (ballotTriangle m (4 * j) : R)) =
          ∑ k ∈ (Finset.Icc 1 m).filter (fun k ↦ k % 4 = 0), (ballotTriangle m k : R) := by
      refine Finset.sum_bij (fun j _ ↦ 4 * j) ?_ ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_Icc, Finset.mem_filter] at hj ⊢
        lia
      · intro j₁ _ j₂ _ h
        lia
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_Icc] at hk
        exact ⟨k / 4, Finset.mem_Icc.mpr ⟨by lia, by lia⟩, by lia⟩
      · intro _ _
        rfl
    have hsplit : Finset.Icc 1 (m / 4) = insert 1 (Finset.Icc 2 (m / 4)) :=
      (Finset.insert_Icc_add_one_left_eq_Icc (Nat.div_pos h4m (by lia))).symm
    rw [hsplit, Finset.sum_insert (by simp), mul_one] at hbij
    exact eq_sub_of_add_eq' hbij

/-- Asymptotic limit `(∑ j ∈ Finset.Icc 2 ((n + 1) / 4), C(n + 1, 4 * j)) / catalan (n + 1) →
31 / 1800` as `n → ∞`. -/
theorem tendsto_sum_four_mul_ballotTriangle_div_catalan_succ :
    Filter.Tendsto
      (fun n ↦ (∑ j ∈ Finset.Icc 2 ((n + 1) / 4),
          (ballotTriangle (n + 1) (4 * j) : ℝ)) / (catalan (n + 1) : ℝ))
      Filter.atTop (nhds (31 / 1800)) := by
  have hmod := (tendsto_sum_filter_mod_four_ballotTriangle_div_catalan
    (r := 4) (by lia) le_rfl).comp (tendsto_add_atTop_nat 1)
  have hc4 := (tendsto_ballotTriangle_div_catalan 4).comp (tendsto_add_atTop_nat 1)
  have hsub := hmod.sub hc4
  have hval : (64 + 240 * ((4 : ℕ) : ℝ)) / (225 * 2 ^ (4 + 1)) -
      ((4 : ℕ) : ℝ) / 2 ^ (4 + 1) = 31 / 1800 := by norm_num
  rw [hval] at hsub
  refine hsub.congr fun n ↦ ?_
  simp only [Function.comp_apply, Nat.mod_self, ← sub_div, sum_Icc_two_ballotTriangle_four_mul]

/-- Asymptotic limit `(∑ j ∈ Finset.Icc 2 ((n + 1) / 4), C(n + 1, 4 * j)) / catalan n → 31 / 450`
as `n → ∞`. -/
theorem tendsto_sum_four_mul_ballotTriangle_div_catalan :
    Filter.Tendsto
      (fun n ↦ (∑ j ∈ Finset.Icc 2 ((n + 1) / 4),
          (ballotTriangle (n + 1) (4 * j) : ℝ)) / (catalan n : ℝ))
      Filter.atTop (nhds (31 / 450)) := by
  have hprod := tendsto_sum_four_mul_ballotTriangle_div_catalan_succ.mul
    tendsto_catalan_succ_div_catalan
  have hval : (31 : ℝ) / 1800 * 4 = 31 / 450 := by norm_num
  rw [hval] at hprod
  refine hprod.congr fun n ↦ ?_
  have hcat_succ : (catalan (n + 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (catalan_pos_aux (n + 1)).ne'
  exact div_mul_div_cancel₀ hcat_succ

end Nat
