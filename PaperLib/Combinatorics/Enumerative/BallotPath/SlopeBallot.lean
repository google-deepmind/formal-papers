module

public import PaperLib.Combinatorics.Analytic.LagrangeInversion
public import PaperLib.Combinatorics.Enumerative.CylindricPartition.LatticePath

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.TakeDrop
import Mathlib.Tactic.FieldSimp

/-!
# Catalan Triangle and the Slope-$1/l$ Ballot Theorem

This module formalizes the Catalan triangle `PaperLib.Nat.catalanTriangle n k`, divisibility and
Pascal-recurrence identities, order-$3$ Raney Fuss–Catalan numbers `Nat.raneyCatalan 3 n`, and the
general slope-$1/l$ ballot theorem for East–North lattice paths on $\mathbb{Z}^2$ staying on or
below the line $x = l y$.

## Main definitions

- `PaperLib.Nat.catalanTriangle`: entry $(n, k)$ of the Catalan triangle,
  $\binom{n+k}{n} - \binom{n+k}{n+1}$ for $k \le n$ and $0$ otherwise.
- `PaperLib.Combinatorics.IsSlopeSubdiagonal`,
  `PaperLib.Combinatorics.instDecidableIsSlopeSubdiagonal`: slope-$1/l$ subdiagonal predicate for
  `PaperLib.CylindricPartition.LatticePath`, with vertex characterization
  `PaperLib.Combinatorics.isSlopeSubdiagonal_iff_vertices`.

## Main results

- `PaperLib.Nat.catalanTriangle_def`, `PaperLib.Nat.catalanTriangle_zero_right`,
  `PaperLib.Nat.catalanTriangle_eq_zero_of_lt`, `PaperLib.Nat.catalanTriangle_self`,
  `PaperLib.Nat.catalanTriangle_eq_sub`, `PaperLib.Nat.choose_succ_le_choose_of_le`,
  `PaperLib.Nat.succ_mul_catalanTriangle`,
  `PaperLib.Nat.add_one_dvd_mul_choose_catalanTriangle`,
  `PaperLib.Nat.catalanTriangle_eq_div`, `PaperLib.Nat.cast_catalanTriangle_eq_rat`,
  `PaperLib.Nat.catalanTriangle_succ_self`, `PaperLib.Nat.catalanTriangle_succ_recurrence`,
  `PaperLib.Nat.sum_catalanTriangle_eq_catalan_succ`: Catalan triangle numbers, closed forms,
  divisibility, Pascal recurrence, and row sums.
- `PaperLib.Nat.two_mul_add_one_dvd_three_mul_choose`,
  `PaperLib.Nat.two_mul_add_one_mul_raneyCatalan_three`,
  `PaperLib.Nat.raneyCatalan_three_eq_choose_div`, `PaperLib.Nat.cast_raneyCatalan_three_eq_rat`:
  order-$3$ Fuss–Catalan divisibility and exact binomial expressions.
- `PaperLib.Combinatorics.isSlopeSubdiagonal_def`,
  `PaperLib.Combinatorics.mul_card_isSlopeSubdiagonal`,
  `PaperLib.Combinatorics.card_isSlopeSubdiagonal_eq_div`,
  `PaperLib.Combinatorics.isEmpty_isSlopeSubdiagonal_of_lt`,
  `PaperLib.Combinatorics.card_isSlopeSubdiagonal_one`,
  `PaperLib.Combinatorics.card_isSlopeSubdiagonal_two_eq_raneyCatalan`,
  `PaperLib.Combinatorics.catalanTriangle_four_two`,
  `PaperLib.Combinatorics.raneyCatalan_three_three`,
  `PaperLib.Combinatorics.exists_isSlopeSubdiagonal_two_one`: general slope-$1/l$ ballot theorem,
  vanishing beyond the boundary, specializations to Catalan triangle and order-$3$ Fuss–Catalan
  numbers, and concrete evaluation and path witnesses.

## References

- G. N. Raney, *Functional Composition Patterns and Power Series Reversion*,
  Trans. Amer. Math. Soc. **94** (1960), no. 3, 441–451,
  DOI `10.1090/s0002-9947-1960-0114765-9`.
- K. Humphreys, *A history and a survey of lattice path enumeration*,
  J. Statist. Plann. Inference **140** (2010), no. 8, 2237–2254,
  DOI `10.1016/j.jspi.2010.01.020`.
- R. P. Stanley, *Enumerative Combinatorics*, Vol. 1, 2nd ed.,
  Cambridge Univ. Press, 2012, ISBN `9781107602625`, DOI `10.1017/cbo9781139058520`.
- R. P. Stanley, *Catalan Numbers*, Cambridge Univ. Press, 2015,
  ISBN `9781107075092`, DOI `10.1017/cbo9781139871495`.
* Jovan Mikić, *On a New Congruence in the Catalan Triangle*, arXiv:2503.05013 (2025) (source
  licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Nat

/-! ### Catalan Triangle and Order-3 Fuss–Catalan Identities -/

/-- Entry $(n, k)$ of the Catalan triangle, defined as $\binom{n+k}{n} - \binom{n+k}{n+1}$ when
$k \le n$ and $0$ otherwise. -/
@[expose] def catalanTriangle (n k : ℕ) : ℕ :=
  if k ≤ n then (n + k).choose n - (n + k).choose (n + 1) else 0

/-- Definitional unfolding lemma for `PaperLib.Nat.catalanTriangle`. -/
theorem catalanTriangle_def (n k : ℕ) :
    catalanTriangle n k = if k ≤ n then (n + k).choose n - (n + k).choose (n + 1) else 0 :=
  rfl

/-- Every row of the Catalan triangle starts with `1`. -/
@[simp, grind =]
theorem catalanTriangle_zero_right (n : ℕ) : catalanTriangle n 0 = 1 := by
  rw [catalanTriangle_def, ite_eq_left (_root_.Nat.zero_le n), add_zero, _root_.Nat.choose_self,
    _root_.Nat.choose_succ_self, _root_.Nat.sub_zero]

/-- Entries strictly beyond the diagonal vanish. -/
@[simp, grind =]
theorem catalanTriangle_eq_zero_of_lt {n k : ℕ} (h : n < k) : catalanTriangle n k = 0 := by
  rw [catalanTriangle_def, ite_eq_right (_root_.Nat.not_le_of_gt h)]

/-- Explicit subtraction formula for `PaperLib.Nat.catalanTriangle n k` when `k ≤ n`. -/
theorem catalanTriangle_eq_sub {n k : ℕ} (hk : k ≤ n) :
    catalanTriangle n k = (n + k).choose n - (n + k).choose (n + 1) := by
  rw [catalanTriangle_def, ite_eq_left hk]

/-- For `k ≤ n`, $\binom{n+k}{n+1} \le \binom{n+k}{n}$. -/
theorem choose_succ_le_choose_of_le {n k : ℕ} (hk : k ≤ n) :
    (n + k).choose (n + 1) ≤ (n + k).choose n := by
  have h1 := _root_.Nat.choose_succ_right_eq (n + k) n
  have hsub : n + k - n = k := _root_.Nat.add_sub_cancel_left n k
  rw [hsub] at h1
  exact _root_.Nat.le_of_mul_le_mul_right (by nlinarith) (_root_.Nat.succ_pos n)

/-- Diagonal entries of the Catalan triangle equal the Catalan numbers. -/
@[simp, grind =]
theorem catalanTriangle_self (n : ℕ) : catalanTriangle n n = _root_.catalan n := by
  rw [catalanTriangle_eq_sub le_rfl]
  have hmul : (n + 1) * ((n + n).choose n - (n + n).choose (n + 1)) =
      (n + 1) * _root_.catalan n := by
    have hle := choose_succ_le_choose_of_le (n := n) (k := n) le_rfl
    have h1 := _root_.Nat.choose_succ_right_eq (n + n) n
    rw [_root_.Nat.add_sub_cancel_left] at h1
    have hcb : (n + n).choose n = (n + 1) * _root_.catalan n := by
      rw [← two_mul, ← _root_.Nat.centralBinom_eq_two_mul_choose,
        _root_.succ_mul_catalan_eq_centralBinom]
    zify [hle]
    zify at h1 hcb
    linarith
  exact _root_.Nat.eq_of_mul_eq_mul_left (_root_.Nat.succ_pos n) hmul

/-- Multiplicative identity $(n + 1) T(n, k) = (n - k + 1) \binom{n+k}{n}$ for `k ≤ n`. -/
theorem succ_mul_catalanTriangle {n k : ℕ} (hk : k ≤ n) :
    (n + 1) * catalanTriangle n k = (n - k + 1) * (n + k).choose n := by
  rw [catalanTriangle_eq_sub hk]
  have hle := choose_succ_le_choose_of_le hk
  have h1 := _root_.Nat.choose_succ_right_eq (n + k) n
  rw [_root_.Nat.add_sub_cancel_left] at h1
  zify [hle, hk]
  zify at h1
  linarith

/-- Divisibility of $(n - k + 1) \binom{n+k}{n}$ by $n + 1$ for `k ≤ n`. -/
theorem add_one_dvd_mul_choose_catalanTriangle {n k : ℕ} (hk : k ≤ n) :
    n + 1 ∣ (n - k + 1) * (n + k).choose n :=
  ⟨catalanTriangle n k, (succ_mul_catalanTriangle hk).symm⟩

/-- Exact division formula for `PaperLib.Nat.catalanTriangle n k` when `k ≤ n`. -/
theorem catalanTriangle_eq_div {n k : ℕ} (hk : k ≤ n) :
    catalanTriangle n k = (n - k + 1) * (n + k).choose n / (n + 1) := by
  rw [← succ_mul_catalanTriangle hk, _root_.Nat.mul_div_cancel_left _ (_root_.Nat.succ_pos n)]

/-- Rational closed-form formula for `PaperLib.Nat.catalanTriangle n k` when `k ≤ n`. -/
theorem cast_catalanTriangle_eq_rat {n k : ℕ} (hk : k ≤ n) :
    (catalanTriangle n k : ℚ) = ((n - k + 1 : ℚ) / (n + 1 : ℚ)) * ((n + k).choose n : ℚ) := by
  have hmul : ((n + 1 : ℕ) : ℚ) * (catalanTriangle n k : ℚ) =
      (((n - k + 1) * (n + k).choose n : ℕ) : ℚ) := by
    exact_mod_cast succ_mul_catalanTriangle hk
  have hn0 : (n : ℚ) + 1 ≠ 0 := by positivity
  push_cast [hk] at hmul
  field_simp [hn0]
  linarith

/-- The last two entries of row `n + 1` of the Catalan triangle are equal. -/
theorem catalanTriangle_succ_self (n : ℕ) :
    catalanTriangle (n + 1) (n + 1) = catalanTriangle (n + 1) n := by
  have h1 := succ_mul_catalanTriangle (n := n + 1) (k := n + 1) le_rfl
  have h2 := succ_mul_catalanTriangle (n := n + 1) (k := n) (_root_.Nat.le_succ n)
  have hchoose : (n + 1 + (n + 1)).choose (n + 1) = 2 * (n + 1 + n).choose (n + 1) := by
    have ha := _root_.Nat.choose_succ_succ' (n + 1 + n) n
    have hsym : (n + 1 + n).choose n = (n + 1 + n).choose (n + 1) :=
      _root_.Nat.choose_symm_of_eq_add (by omega)
    rw [show n + 1 + (n + 1) = n + 1 + n + 1 by omega, ha, hsym, two_mul]
  rw [_root_.Nat.sub_self, zero_add, one_mul, hchoose] at h1
  rw [show n + 1 - n + 1 = 2 by omega] at h2
  exact _root_.Nat.eq_of_mul_eq_mul_left (_root_.Nat.succ_pos (n + 1)) (by linarith)

/-- Pascal recurrence for `PaperLib.Nat.catalanTriangle`: for `1 ≤ k ≤ n`,
$T(n + 1, k) = T(n + 1, k - 1) + T(n, k)$. -/
theorem catalanTriangle_succ_recurrence {n k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ n) :
    catalanTriangle (n + 1) k = catalanTriangle (n + 1) (k - 1) + catalanTriangle n k := by
  have hP1 : (n + 1 + k).choose (n + 1) =
      (n + 1 + (k - 1)).choose (n + 1) + (n + k).choose n := by
    have h := _root_.Nat.choose_succ_succ' (n + k) n
    rw [show n + k + 1 = n + 1 + k by omega, show n + 1 + (k - 1) = n + k by omega] at *
    linarith
  have hP2 : (n + 1 + k).choose (n + 2) =
      (n + 1 + (k - 1)).choose (n + 2) + (n + k).choose (n + 1) := by
    have h := _root_.Nat.choose_succ_succ' (n + k) (n + 1)
    rw [show n + k + 1 = n + 1 + k by omega, show n + 1 + (k - 1) = n + k by omega] at *
    linarith
  have hsubL := catalanTriangle_eq_sub (n := n + 1) (k := k) (by omega)
  have hsubA := catalanTriangle_eq_sub (n := n + 1) (k := k - 1) (by omega)
  have hsubB := catalanTriangle_eq_sub (n := n) (k := k) hk2
  have hleL := choose_succ_le_choose_of_le (n := n + 1) (k := k) (by omega)
  have hleA := choose_succ_le_choose_of_le (n := n + 1) (k := k - 1) (by omega)
  have hleB := choose_succ_le_choose_of_le (n := n) (k := k) hk2
  zify [hsubL, hsubA, hsubB, hleL, hleA, hleB]
  zify at hP1 hP2
  linarith

/-- Row sum of the Catalan triangle: $\sum_{k=0}^n T(n, k) = C_{n+1}$. -/
theorem sum_catalanTriangle_eq_catalan_succ (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), catalanTriangle n k = _root_.catalan (n + 1) := by
  have hsum : ∀ m ≤ n,
      ∑ k ∈ Finset.range (m + 1), catalanTriangle n k = catalanTriangle (n + 1) m := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih (by omega)]
      have hrec := catalanTriangle_succ_recurrence (n := n) (k := m + 1) (by omega) hm
      rw [_root_.Nat.add_sub_cancel] at hrec
      omega
  rw [hsum n le_rfl, ← catalanTriangle_succ_self n, catalanTriangle_self]

/-- Divisibility $(2n + 1) \mid \binom{3n}{n}$ for the order-$3$ Fuss–Catalan numbers. -/
theorem two_mul_add_one_dvd_three_mul_choose (n : ℕ) : 2 * n + 1 ∣ (3 * n).choose n := by
  have hcop : _root_.Nat.Coprime (2 * n + 1) (3 * n + 1) := by
    have h1 : 3 * n + 1 = (2 * n + 1) + n := by omega
    have h2 : 2 * n + 1 = (n + 1) + n := by omega
    rw [h1, _root_.Nat.coprime_self_add_right, h2, _root_.Nat.coprime_add_self_left, add_comm n 1,
      _root_.Nat.coprime_add_self_left]
    exact _root_.Nat.coprime_one_left n
  have hbin : (2 * n + 1) * (3 * n + 1).choose n = (3 * n + 1) * (3 * n).choose n := by
    have h := _root_.Nat.choose_mul_succ_eq (3 * n) n
    rw [show 3 * n + 1 - n = 2 * n + 1 by omega] at h
    rw [mul_comm (2 * n + 1), ← h, mul_comm]
  refine hcop.dvd_of_dvd_mul_left ?_
  rw [← hbin]
  exact dvd_mul_right _ _

/-- Exact multiplicative relation $(2n + 1) C_n^{(3)} = \binom{3n}{n}$. -/
theorem two_mul_add_one_mul_raneyCatalan_three (n : ℕ) :
    (2 * n + 1) * _root_.Nat.raneyCatalan 3 n = (3 * n).choose n := by
  have hcop_pos : 0 < 3 * n + 1 := _root_.Nat.succ_pos _
  have hbin : (2 * n + 1) * (3 * n + 1).choose n = (3 * n + 1) * (3 * n).choose n := by
    have h := _root_.Nat.choose_mul_succ_eq (3 * n) n
    rw [show 3 * n + 1 - n = 2 * n + 1 by omega] at h
    rw [mul_comm (2 * n + 1), ← h, mul_comm]
  have hmul := _root_.Nat.mul_raneyCatalan_eq_choose 3 n
  exact _root_.Nat.eq_of_mul_eq_mul_left hcop_pos (by
    calc
      (3 * n + 1) * ((2 * n + 1) * _root_.Nat.raneyCatalan 3 n)
        = (2 * n + 1) * ((3 * n + 1) * _root_.Nat.raneyCatalan 3 n) := by ring
      _ = (2 * n + 1) * (3 * n + 1).choose n := by rw [hmul]
      _ = (3 * n + 1) * (3 * n).choose n := hbin)

/-- Exact binomial division formula $C_n^{(3)} = \binom{3n}{n} / (2n + 1)$. -/
theorem raneyCatalan_three_eq_choose_div (n : ℕ) :
    _root_.Nat.raneyCatalan 3 n = (3 * n).choose n / (2 * n + 1) := by
  rw [← two_mul_add_one_mul_raneyCatalan_three n, _root_.Nat.mul_div_cancel_left _ (by omega)]

/-- Rational closed-form formula $C_n^{(3)} = \binom{3n}{n} / (2n + 1)$ over $\mathbb{Q}$. -/
theorem cast_raneyCatalan_three_eq_rat (n : ℕ) :
    (_root_.Nat.raneyCatalan 3 n : ℚ) = ((3 * n).choose n : ℚ) / (2 * n + 1 : ℚ) := by
  have hmul : ((2 * n + 1 : ℕ) : ℚ) * (_root_.Nat.raneyCatalan 3 n : ℚ) =
      ((3 * n).choose n : ℚ) := by
    exact_mod_cast two_mul_add_one_mul_raneyCatalan_three n
  have hne : (2 * (n : ℚ) + 1) ≠ 0 := by positivity
  push_cast at hmul
  field_simp [hne]
  linarith

end PaperLib.Nat

namespace PaperLib.Combinatorics

open _root_.PaperLib.CylindricPartition

/-! ### Slope-1/l Subdiagonal Lattice Paths and the Ballot Theorem -/

/-- Predicate stating that every vertex $(x, y)$ along an East–North lattice path `P` satisfies
$l \cdot y \le x$ (the path remains on or below the line $x = l y$, i.e. $y \le x / l$). -/
def IsSlopeSubdiagonal (l : ℕ) {A E : ℤ × ℤ} (P : LatticePath A E) : Prop :=
  ∀ i ≤ P.steps.length, (l : ℤ) * (P.vertex i).2 ≤ (P.vertex i).1

/-- Definitional characterization of `PaperLib.Combinatorics.IsSlopeSubdiagonal`. -/
theorem isSlopeSubdiagonal_def (l : ℕ) {A E : ℤ × ℤ} (P : LatticePath A E) :
    IsSlopeSubdiagonal l P ↔ ∀ i ≤ P.steps.length, (l : ℤ) * (P.vertex i).2 ≤ (P.vertex i).1 :=
  Iff.rfl

/-- Decidability of `PaperLib.Combinatorics.IsSlopeSubdiagonal`. -/
instance instDecidableIsSlopeSubdiagonal (l : ℕ) {A E : ℤ × ℤ} (P : LatticePath A E) :
    Decidable (IsSlopeSubdiagonal l P) :=
  decidable_of_iff
    (∀ i ≤ P.steps.length, (l : ℤ) * (P.vertex i).2 ≤ (P.vertex i).1)
    (isSlopeSubdiagonal_def l P).symm

/-- Characterization of `IsSlopeSubdiagonal` in terms of membership in `P.vertices`. -/
theorem isSlopeSubdiagonal_iff_vertices (l : ℕ) {A E : ℤ × ℤ} (P : LatticePath A E) :
    IsSlopeSubdiagonal l P ↔ ∀ p ∈ P.vertices, (l : ℤ) * p.2 ≤ p.1 := by
  rw [isSlopeSubdiagonal_def]
  constructor
  · intro h p hp
    rcases P.mem_vertices.mp hp with ⟨k, hk, rfl⟩
    exact h k hk
  · intro h i hi
    exact h (P.vertex i) (P.mem_vertices.mpr ⟨i, hi, rfl⟩)

private lemma isSlopeSubdiagonal_append_last (l : ℕ) {B E : ℤ × ℤ} (Q : LatticePath (0, 0) B)
    (S : LatticePath B E) (hS : S.steps.length = 1) :
    IsSlopeSubdiagonal l (Q.append S) ↔ IsSlopeSubdiagonal l Q ∧ (l : ℤ) * E.2 ≤ E.1 := by
  rw [isSlopeSubdiagonal_def, isSlopeSubdiagonal_def]
  constructor
  · intro h
    refine ⟨fun i hi ↦ ?_, ?_⟩
    · have hi' : i ≤ (Q.append S).steps.length := by
        rw [Q.append_steps S, List.length_append]
        omega
      simpa [Q.vertex_append_left S hi] using h i hi'
    · have hend := h (Q.append S).steps.length le_rfl
      rwa [LatticePath.vertex_length] at hend
  · rintro ⟨hQ, hE⟩ i hi
    rw [Q.append_steps S, List.length_append, hS] at hi
    rcases eq_or_lt_of_le hi with rfl | hlt
    · have hlen : Q.steps.length + 1 = (Q.append S).steps.length := by
        rw [Q.append_steps S, List.length_append, hS]
      rw [hlen, LatticePath.vertex_length]
      exact hE
    · have hi' : i ≤ Q.steps.length := by omega
      rw [Q.vertex_append_left S hi']
      exact hQ i hi'

private def slopeSubdiagonalNilEquiv (l : ℕ) :
    {P : LatticePath (0, 0) (0, 0) // IsSlopeSubdiagonal l P} ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨LatticePath.nilPath (0, 0), fun i hi ↦ by
    have hlen : (LatticePath.nilPath (0, 0)).steps.length = 0 := by simp
    have hi0 : i = 0 := by omega
    subst hi0
    simp⟩
  left_inv P := Subtype.ext (LatticePath.eq_nilPath P.val).symm
  right_inv _ := rfl

private def slopeSubdiagonalEastOnlyEquiv (l n : ℕ) :
    {P : LatticePath (0, 0) ((n : ℤ), 0) // IsSlopeSubdiagonal l P} ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨⟨List.replicate n false, by
    ext <;> simp [endPoint_def, List.count_replicate]⟩, fun i _hi ↦ by
      simp only [LatticePath.vertex_def, endPoint_def, List.take_replicate, List.count_replicate]
      norm_num⟩
  left_inv P := by
    apply Subtype.ext
    apply LatticePath.ext
    symm
    have hcf := P.val.count_false
    have hct := P.val.count_true
    have hlen := count_false_add_count_true P.val.steps
    dsimp only at hcf hct
    refine List.eq_replicate_iff.mpr ⟨by omega, fun b hb ↦ ?_⟩
    cases b
    · rfl
    · exfalso
      have hpos : 0 < P.val.steps.count true := List.count_pos_iff.mpr hb
      omega
  right_inv _ := rfl

private def slopeSubdiagonalNorthOnlyEquiv (k : ℕ) :
    {P : LatticePath (0, 0) (0, (k : ℤ)) // IsSlopeSubdiagonal 0 P} ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨⟨List.replicate k true, by
    ext <;> simp [endPoint_def, List.count_replicate]⟩, fun i _hi ↦ by
      simp only [LatticePath.vertex_def, endPoint_def, List.take_replicate, List.count_replicate]
      norm_num⟩
  left_inv P := by
    apply Subtype.ext
    apply LatticePath.ext
    symm
    have hcf := P.val.count_false
    have hct := P.val.count_true
    have hlen := count_false_add_count_true P.val.steps
    dsimp only at hcf hct
    refine List.eq_replicate_iff.mpr ⟨by omega, fun b hb ↦ ?_⟩
    cases b
    · exfalso
      have hpos : 0 < P.val.steps.count false := List.count_pos_iff.mpr hb
      omega
    · rfl
  right_inv _ := rfl

private lemma isSlopeSubdiagonal_split_card {l n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hlk : l * k ≤ n) :
    Fintype.card {P : LatticePath (0, 0) ((n : ℤ), (k : ℤ)) // IsSlopeSubdiagonal l P} =
      Fintype.card {P : LatticePath (0, 0) (((n - 1 : ℕ) : ℤ), (k : ℤ)) //
        IsSlopeSubdiagonal l P} +
      Fintype.card {P : LatticePath (0, 0) ((n : ℤ), ((k - 1 : ℕ) : ℤ)) //
        IsSlopeSubdiagonal l P} := by
  let BE : ℤ × ℤ := (((n - 1 : ℕ) : ℤ), (k : ℤ))
  let BN : ℤ × ℤ := ((n : ℤ), ((k - 1 : ℕ) : ℤ))
  let E : ℤ × ℤ := ((n : ℤ), (k : ℤ))
  let sE : LatticePath BE E := ⟨[false], by
    have hcf : [false].count false = 1 := by decide
    have hct : [false].count true = 0 := by decide
    ext <;> simp only [BE, E, endPoint_def, hcf, hct] <;> omega⟩
  let sN : LatticePath BN E := ⟨[true], by
    have hcf : [true].count false = 0 := by decide
    have hct : [true].count true = 1 := by decide
    ext <;> simp only [BN, E, endPoint_def, hcf, hct] <;> omega⟩
  have hendE : (l : ℤ) * E.2 ≤ E.1 := by
    dsimp only [E]
    exact_mod_cast hlk
  let e : {P : LatticePath (0, 0) E // IsSlopeSubdiagonal l P} ≃
      {Q : LatticePath (0, 0) BE // IsSlopeSubdiagonal l Q} ⊕
      {Q : LatticePath (0, 0) BN // IsSlopeSubdiagonal l Q} :=
    { toFun := fun P ↦
        have hlen_pos : 0 < P.val.steps.length := by
          have h1 := P.val.count_false
          have h2 := P.val.count_true
          have h3 := count_false_add_count_true P.val.steps
          dsimp only [E] at h1 h2
          omega
        let hne := List.ne_nil_of_length_pos hlen_pos
        let q := P.val.steps.dropLast
        let s := P.val.steps.getLast hne
        have hqs : q ++ [s] = P.val.steps := List.dropLast_append_getLast hne
        have hcf : P.val.steps.count false = q.count false + [s].count false := by
          rw [← hqs, List.count_append]
        have hct : P.val.steps.count true = q.count true + [s].count true := by
          rw [← hqs, List.count_append]
        have hPcf := P.val.count_false
        have hPct := P.val.count_true
        if hs : s = false then
          have hqend : endPoint (0, 0) q = BE := by
            rw [hs] at hcf hct
            have hcf0 : [false].count false = 1 := by decide
            have hct0 : [false].count true = 0 := by decide
            rw [hcf0] at hcf
            rw [hct0] at hct
            dsimp only [E] at hPcf hPct
            ext <;> simp only [BE, endPoint_def] <;> omega
          let Q : LatticePath (0, 0) BE := ⟨q, hqend⟩
          have hPeq : Q.append sE = P.val := by
            apply LatticePath.ext
            simpa [Q, sE, hs] using hqs
          have hQsl : IsSlopeSubdiagonal l Q := by
            have hP' := P.property
            rw [← hPeq, isSlopeSubdiagonal_append_last l Q sE rfl] at hP'
            exact hP'.1
          Sum.inl ⟨Q, hQsl⟩
        else
          have hs_true : s = true := Bool.eq_true_of_not_eq_false hs
          have hqend : endPoint (0, 0) q = BN := by
            rw [hs_true] at hcf hct
            have hcf0 : [true].count false = 0 := by decide
            have hct0 : [true].count true = 1 := by decide
            rw [hcf0] at hcf
            rw [hct0] at hct
            dsimp only [E] at hPcf hPct
            ext <;> simp only [BN, endPoint_def] <;> omega
          let Q : LatticePath (0, 0) BN := ⟨q, hqend⟩
          have hPeq : Q.append sN = P.val := by
            apply LatticePath.ext
            simpa [Q, sN, hs_true] using hqs
          have hQsl : IsSlopeSubdiagonal l Q := by
            have hP' := P.property
            rw [← hPeq, isSlopeSubdiagonal_append_last l Q sN rfl] at hP'
            exact hP'.1
          Sum.inr ⟨Q, hQsl⟩
      invFun := fun
        | Sum.inl Q => ⟨Q.val.append sE,
            (isSlopeSubdiagonal_append_last l Q.val sE rfl).mpr ⟨Q.property, hendE⟩⟩
        | Sum.inr Q => ⟨Q.val.append sN,
            (isSlopeSubdiagonal_append_last l Q.val sN rfl).mpr ⟨Q.property, hendE⟩⟩
      left_inv := fun P ↦ by
        dsimp only
        split_ifs with hs
        · apply Subtype.ext
          apply LatticePath.ext
          rw [LatticePath.append_steps]
          simpa [sE, ← hs] using List.dropLast_append_getLast _
        · have hs_true : P.val.steps.getLast _ = true :=
            Bool.eq_true_of_not_eq_false hs
          apply Subtype.ext
          apply LatticePath.ext
          rw [LatticePath.append_steps]
          simpa [sN, ← hs_true] using List.dropLast_append_getLast _
      right_inv := fun
        | Sum.inl Q => by
          dsimp only
          have hne : (Q.val.append sE).steps ≠ [] := by
            simp [LatticePath.append_steps, sE]
          have hlast : (Q.val.append sE).steps.getLast hne = false := by
            simp [LatticePath.append_steps, sE]
          split_ifs with hs
          · apply congrArg Sum.inl
            apply Subtype.ext
            apply LatticePath.ext
            simp [LatticePath.append_steps, sE]
          · exact absurd hlast hs
        | Sum.inr Q => by
          dsimp only
          have hne : (Q.val.append sN).steps ≠ [] := by
            simp [LatticePath.append_steps, sN]
          have hlast : (Q.val.append sN).steps.getLast hne = true := by
            simp [LatticePath.append_steps, sN]
          split_ifs with hs
          · exact absurd (hlast.symm.trans hs) (by decide)
          · apply congrArg Sum.inr
            apply Subtype.ext
            apply LatticePath.ext
            simp [LatticePath.append_steps, sN] }
  rw [Fintype.card_congr e, Fintype.card_sum]

/-- There are no slope-$1/l$ subdiagonal paths from $(0, 0)$ to $(n, k)$ when $n < l \cdot k$. -/
theorem isEmpty_isSlopeSubdiagonal_of_lt {l n k : ℕ} (h : n < l * k) :
    IsEmpty {P : LatticePath (0, 0) ((n : ℤ), (k : ℤ)) // IsSlopeSubdiagonal l P} := by
  refine ⟨fun P ↦ ?_⟩
  have hend := P.property P.val.steps.length le_rfl
  rw [P.val.vertex_length] at hend
  dsimp only at hend
  have _hle : l * k ≤ n := by exact_mod_cast hend
  omega

private lemma mul_card_isSlopeSubdiagonal_aux :
    ∀ s l n k : ℕ, n + k = s → l * k ≤ n →
      (n + 1) * Fintype.card {P : LatticePath (0, 0) ((n : ℤ), (k : ℤ)) //
        IsSlopeSubdiagonal l P} =
        (n - l * k + 1) * (n + k).choose k := by
  intro s
  induction s with
  | zero =>
    intro l n k hs _
    obtain rfl : n = 0 := by omega
    obtain rfl : k = 0 := by omega
    have hcard : Fintype.card {P : LatticePath (0, 0) (0, 0) //
        IsSlopeSubdiagonal l P} = 1 := by
      rw [Fintype.card_congr (slopeSubdiagonalNilEquiv l), Fintype.card_unit]
    change (0 + 1) * Fintype.card {P : LatticePath (0, 0) (0, 0) //
        IsSlopeSubdiagonal l P} = (0 - l * 0 + 1) * (0 + 0).choose 0
    rw [hcard]
    simp
  | succ s ih =>
    intro l n k hs hlk
    rcases _root_.Nat.eq_zero_or_pos k with rfl | hk_pos
    · have hcard : Fintype.card {P : LatticePath (0, 0) ((n : ℤ), 0) //
          IsSlopeSubdiagonal l P} = 1 := by
        rw [Fintype.card_congr (slopeSubdiagonalEastOnlyEquiv l n), Fintype.card_unit]
      change (n + 1) * Fintype.card {P : LatticePath (0, 0) ((n : ℤ), 0) //
          IsSlopeSubdiagonal l P} = (n - l * 0 + 1) * (n + 0).choose 0
      rw [hcard]
      simp
    rcases _root_.Nat.eq_zero_or_pos n with rfl | hn_pos
    · obtain rfl : l = 0 := by
        have hmul0 : l * k = 0 := _root_.Nat.eq_zero_of_le_zero hlk
        exact (_root_.Nat.mul_eq_zero.mp hmul0).resolve_right (_root_.Nat.ne_of_gt hk_pos)
      have hcard : Fintype.card {P : LatticePath (0, 0) (0, (k : ℤ)) //
          IsSlopeSubdiagonal 0 P} = 1 := by
        rw [Fintype.card_congr (slopeSubdiagonalNorthOnlyEquiv k), Fintype.card_unit]
      change (0 + 1) * Fintype.card {P : LatticePath (0, 0) (0, (k : ℤ)) //
          IsSlopeSubdiagonal 0 P} = (0 - 0 * k + 1) * (0 + k).choose k
      rw [hcard]
      simp
    have hsplit := isSlopeSubdiagonal_split_card hn_pos hk_pos hlk
    have hN : (n + 1) * Fintype.card {P : LatticePath (0, 0) ((n : ℤ), ((k - 1 : ℕ) : ℤ)) //
        IsSlopeSubdiagonal l P} = (n - l * (k - 1) + 1) * (n + (k - 1)).choose (k - 1) := by
      apply ih l n (k - 1) (by omega)
      have : l * (k - 1) ≤ l * k := _root_.Nat.mul_le_mul_left l (_root_.Nat.sub_le k 1)
      omega
    have hE : n * Fintype.card {P : LatticePath (0, 0) (((n - 1 : ℕ) : ℤ), (k : ℤ)) //
        IsSlopeSubdiagonal l P} =
        if n - 1 < l * k then 0 else ((n - 1) - l * k + 1) * ((n - 1) + k).choose k := by
      split_ifs with hlt
      · have hemp := isEmpty_isSlopeSubdiagonal_of_lt hlt
        rw [Fintype.card_eq_zero, mul_zero]
      · have hle : l * k ≤ n - 1 := by omega
        have hih := ih l (n - 1) k (by omega) hle
        rwa [_root_.Nat.sub_add_cancel hn_pos] at hih
    have hmul : n * ((n + 1) * Fintype.card {P : LatticePath (0, 0) ((n : ℤ), (k : ℤ)) //
        IsSlopeSubdiagonal l P}) =
        (n + 1) * (n * Fintype.card {P : LatticePath (0, 0) (((n - 1 : ℕ) : ℤ), (k : ℤ)) //
          IsSlopeSubdiagonal l P}) +
        n * ((n + 1) * Fintype.card {P : LatticePath (0, 0) ((n : ℤ), ((k - 1 : ℕ) : ℤ)) //
          IsSlopeSubdiagonal l P}) := by
      rw [hsplit]
      ring
    rw [hE, hN] at hmul
    have hsum_eq : n - 1 + k + 1 = n + k := by omega
    have hk_eq : k - 1 + 1 = k := by omega
    have hC_E : (n + k) * (n - 1 + k).choose k = n * (n + k).choose k := by
      have h := _root_.Nat.choose_mul_succ_eq (n - 1 + k) k
      rw [hsum_eq, show n + k - k = n by omega] at h
      rw [mul_comm (n + k), h, mul_comm]
    have hC_N : (n + k) * (n + (k - 1)).choose (k - 1) = k * (n + k).choose k := by
      have h := _root_.Nat.add_one_mul_choose_eq (n + (k - 1)) (k - 1)
      rw [show n + (k - 1) + 1 = n + k by omega, hk_eq] at h
      rw [h, mul_comm]
    have hmain : (n + k) * (n * ((n + 1) * Fintype.card {P : LatticePath (0, 0)
        ((n : ℤ), (k : ℤ)) // IsSlopeSubdiagonal l P})) =
        (n + k) * (n * ((n - l * k + 1) * (n + k).choose k)) := by
      split_ifs at hmul with hlt
      · have hlk_eq : n = l * k := by omega
        have hstep1 : l * (k - 1) = l * k - l := by
          rw [_root_.Nat.mul_sub_left_distrib, mul_one]
        have hcoeffN : n - l * (k - 1) + 1 = l + 1 := by
          have hl_pos : 1 ≤ l := by
            rcases _root_.Nat.eq_zero_or_pos l with rfl | hl0
            · simp at hlt
            · exact hl0
          rw [hstep1, hlk_eq]
          have : l ≤ l * k := _root_.Nat.le_mul_of_pos_right l hk_pos
          omega
        rw [mul_zero, zero_add] at hmul
        rw [hmul, hcoeffN, hlk_eq, _root_.Nat.sub_self, zero_add, one_mul]
        calc
          (l * k + k) * (l * k * ((l + 1) * (l * k + (k - 1)).choose (k - 1)))
            = l * k * (l + 1) * ((l * k + k) * (l * k + (k - 1)).choose (k - 1)) := by ring
          _ = l * k * (l + 1) * (k * (l * k + k).choose k) := by
                rw [← hlk_eq, hC_N, hlk_eq]
          _ = (l * k + k) * (l * k * (l * k + k).choose k) := by ring
      · have hle : l * k ≤ n - 1 := by omega
        have hlk_le : l * (k - 1) ≤ n := by
          have : l * (k - 1) ≤ l * k := _root_.Nat.mul_le_mul_left l (_root_.Nat.sub_le k 1)
          omega
        have halg : (n + 1) * ((n - 1 - l * k + 1) * n) + n * ((n - l * (k - 1) + 1) * k) =
            (n + k) * (n * (n - l * k + 1)) := by
          zify [hn_pos, hk_pos, hlk, hle, hlk_le]
          ring
        calc
          (n + k) * (n * ((n + 1) * Fintype.card {P : LatticePath (0, 0) ((n : ℤ), (k : ℤ)) //
              IsSlopeSubdiagonal l P}))
            = (n + 1) * (n - 1 - l * k + 1) * ((n + k) * (n - 1 + k).choose k) +
              n * (n - l * (k - 1) + 1) * ((n + k) * (n + (k - 1)).choose (k - 1)) := by
                rw [hmul]; ring
          _ = (n + 1) * (n - 1 - l * k + 1) * (n * (n + k).choose k) +
              n * (n - l * (k - 1) + 1) * (k * (n + k).choose k) := by
                rw [hC_E, hC_N]
          _ = ((n + 1) * ((n - 1 - l * k + 1) * n) + n * ((n - l * (k - 1) + 1) * k)) *
              (n + k).choose k := by ring
          _ = ((n + k) * (n * (n - l * k + 1))) * (n + k).choose k := by rw [halg]
          _ = (n + k) * (n * ((n - l * k + 1) * (n + k).choose k)) := by ring
    exact _root_.Nat.eq_of_mul_eq_mul_left hn_pos
      (_root_.Nat.eq_of_mul_eq_mul_left (by omega) hmain)

/-- **General Slope-$1/l$ Ballot Theorem (multiplicative form).** For $l, n, k \in \mathbb{N}$
with $l \cdot k \le n$, $(n + 1) \cdot |\{P : (0,0) \to (n,k) \mid \text{slope-}1/l\text{
subdiagonal}\}| = (n - l k + 1) \binom{n + k}{k}$. -/
theorem mul_card_isSlopeSubdiagonal {l n k : ℕ} (hlk : l * k ≤ n) :
    (n + 1) * Fintype.card {P : LatticePath (0, 0) ((n : ℤ), (k : ℤ)) //
      IsSlopeSubdiagonal l P} = (n - l * k + 1) * (n + k).choose k :=
  mul_card_isSlopeSubdiagonal_aux (n + k) l n k rfl hlk

/-- **General Slope-$1/l$ Ballot Theorem (division form).** For $l, n, k \in \mathbb{N}$ with
$l \cdot k \le n$, the number of slope-$1/l$ subdiagonal paths from $(0,0)$ to $(n,k)$ equals
$\frac{n - l k + 1}{n + 1} \binom{n + k}{k}$. -/
theorem card_isSlopeSubdiagonal_eq_div {l n k : ℕ} (hlk : l * k ≤ n) :
    Fintype.card {P : LatticePath (0, 0) ((n : ℤ), (k : ℤ)) // IsSlopeSubdiagonal l P} =
      (n - l * k + 1) * (n + k).choose k / (n + 1) := by
  rw [← mul_card_isSlopeSubdiagonal hlk, _root_.Nat.mul_div_cancel_left _ (_root_.Nat.succ_pos n)]

/-- At slope $l = 1$, the number of subdiagonal lattice paths from $(0, 0)$ to $(n, k)$ equals the
Catalan triangle entry `PaperLib.Nat.catalanTriangle n k`. -/
theorem card_isSlopeSubdiagonal_one {n k : ℕ} (hk : k ≤ n) :
    Fintype.card {P : LatticePath (0, 0) ((n : ℤ), (k : ℤ)) // IsSlopeSubdiagonal 1 P} =
      Nat.catalanTriangle n k := by
  have h1k : 1 * k ≤ n := by simpa using hk
  rw [card_isSlopeSubdiagonal_eq_div h1k, one_mul, ← _root_.Nat.choose_symm_add,
    Nat.catalanTriangle_eq_div hk]

/-- At slope $l = 2$ and endpoint $(2n, n)$, the number of subdiagonal lattice paths from $(0, 0)$
to $(2n, n)$ equals the order-$3$ Raney Fuss–Catalan number `Nat.raneyCatalan 3 n`. -/
theorem card_isSlopeSubdiagonal_two_eq_raneyCatalan (n : ℕ) :
    Fintype.card {P : LatticePath (0, 0) (((2 * n : ℕ) : ℤ), (n : ℤ)) //
      IsSlopeSubdiagonal 2 P} = _root_.Nat.raneyCatalan 3 n := by
  rw [card_isSlopeSubdiagonal_eq_div (l := 2) (n := 2 * n) (k := n) le_rfl, _root_.Nat.sub_self,
    zero_add, one_mul, show 2 * n + n = 3 * n by omega, Nat.raneyCatalan_three_eq_choose_div]

/-! ### Concrete Evaluation and Path Witnesses -/

/-- Concrete evaluation witness: `PaperLib.Nat.catalanTriangle 4 2 = 9`. -/
theorem catalanTriangle_four_two : Nat.catalanTriangle 4 2 = 9 := by
  rw [Nat.catalanTriangle_eq_sub (by decide)]
  decide

/-- Concrete evaluation witness: `Nat.raneyCatalan 3 3 = 12`. -/
theorem raneyCatalan_three_three : _root_.Nat.raneyCatalan 3 3 = 12 := by
  rw [Nat.raneyCatalan_three_eq_choose_div]
  decide

/-- Concrete slope-$1/2$ subdiagonal path witness from $(0, 0)$ to $(2, 1)$ (`E, E, N`). -/
theorem exists_isSlopeSubdiagonal_two_one :
    ∃ P : LatticePath (0, 0) (((2 : ℕ) : ℤ), ((1 : ℕ) : ℤ)), IsSlopeSubdiagonal 2 P :=
  ⟨⟨[false, false, true], by decide⟩, by rw [isSlopeSubdiagonal_def]; decide⟩

end PaperLib.Combinatorics
