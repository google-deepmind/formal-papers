module

public import PaperLib.Probability.ProbabilityMassFunction.SimplexRounding

import Mathlib.Data.Nat.Choose.Vandermonde

/-!
# Hypergeometric Sampling, Ehm's Binomial Approximation, and Finite Urn Exchangeability

Finite-support binomial and hypergeometric count distributions on `Fin (r + 1)`, Ehm's (1991)
Stein-method total variation bound `r / m`, multi-color finite urn sampling without and with
replacement, the permutation-class prefix marginal bridge, and Diaconis–Freedman's (1980)
`((k - 1) * r) / m` total variation bound.

## Main declarations

- Binomial & Hypergeometric: `ProbabilityTheory.binomProbDist`,
  `ProbabilityTheory.isProbDist_binomProbDist`, `ProbabilityTheory.sum_mul_binomProbDist`,
  `ProbabilityTheory.hypergeomProbDist`, `ProbabilityTheory.isProbDist_hypergeomProbDist`,
  `ProbabilityTheory.sum_mul_hypergeomProbDist`, `ProbabilityTheory.sum_sub_mul_hypergeomProbDist`,
  `ProbabilityTheory.finTvDist_hypergeomProbDist_binomProbDist_le`.
- Multi-color urns & Diaconis–Freedman: `ProbabilityTheory.urnWithoutReplacementDist`,
  `ProbabilityTheory.urnWithReplacementDist`, `ProbabilityTheory.isProbDist_urnWithReplacementDist`,
  `ProbabilityTheory.isProbDist_urnWithoutReplacementDist`, `ProbabilityTheory.permClass`,
  `ProbabilityTheory.card_permClass_mul_prod_factorial`, `ProbabilityTheory.permClass_nonempty`,
  `ProbabilityTheory.urnWithoutReplacementDist_eq_sum_permClass`,
  `ProbabilityTheory.finTvDist_urnWithoutReplacementDist_le`,
  `ProbabilityTheory.finTvDist_urnWithoutReplacementDist_le_two_mul`,
  `ProbabilityTheory.finTvDist_hypergeomProbDist_four_two_two`,
  `ProbabilityTheory.finTvDist_urnWithoutReplacementDist_two_two_two`.

## References

* Dor Tsur, Carol Xuan Long, Claudio Mayrink Verdun, Hsiang Hsu, Haim Permuter, et al.,
  *Optimized Couplings for Watermarking Large Language Models*, arXiv:2505.08878 (2025) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators Finset Nat

namespace ProbabilityTheory

section BinomialAndHypergeometric

private lemma nat_mul_choose (a : ℕ) {b : ℕ} (hb : 1 ≤ b) :
    a * (a - 1).choose (b - 1) = b * a.choose b := by
  rcases b with _ | b; · omega
  cases a with | zero => simp | succ a => simpa [Nat.mul_comm] using Nat.add_one_mul_choose_eq a b

private lemma sum_vandermonde_choose (a b k : ℕ) :
    ∑ c ∈ Finset.range (k + 1), a.choose c * b.choose (k - c) = (a + b).choose k :=
  (Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ a.choose i * b.choose j) k).symm.trans (Nat.add_choose_eq a b k).symm

/-- Binomial probability distribution on `Fin (r + 1)` with parameter $p \in \mathbb{R}$,
assigning to count $c \in \{0, \dots, r\}$ the value $\binom{r}{c} p^c (1 - p)^{r - c}$. -/
def binomProbDist (r : ℕ) (p : ℝ) (c : Fin (r + 1)) : ℝ :=
  (r.choose c.val : ℝ) * p ^ c.val * (1 - p) ^ (r - c.val)

/-- Unfolding formula for `ProbabilityTheory.binomProbDist`. -/
lemma binomProbDist_def (r : ℕ) (p : ℝ) : binomProbDist r p =
    fun c : Fin (r + 1) ↦ (r.choose c.val : ℝ) * p ^ c.val * (1 - p) ^ (r - c.val) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.binomProbDist`. -/
@[simp, grind =]
lemma binomProbDist_apply (r : ℕ) (p : ℝ) (c : Fin (r + 1)) :
    binomProbDist r p c = (r.choose c.val : ℝ) * p ^ c.val * (1 - p) ^ (r - c.val) := rfl

private def bNat (r : ℕ) (p : ℝ) (c : ℕ) : ℝ := (r.choose c : ℝ) * p ^ c * (1 - p) ^ (r - c)

private lemma sum_bNat_eq_one (r : ℕ) (p : ℝ) : ∑ c ∈ Finset.range (r + 1), bNat r p c = 1 := by
  have h : (p + (1 - p)) ^ r = 1 := by simp
  rw [add_pow] at h; exact (Finset.sum_congr rfl fun c _ ↦ by simp only [bNat]; ring).trans h

/-- For every $r \in \mathbb{N}$ and $p \in [0, 1]$, `ProbabilityTheory.binomProbDist r p` is a
valid probability distribution on `Fin (r + 1)`. -/
theorem isProbDist_binomProbDist (r : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbDist (binomProbDist r p) := by
  refine isProbDist_iff.mpr ⟨fun _ ↦ by dsimp [binomProbDist]; positivity [sub_nonneg.mpr hp1], ?_⟩
  change ∑ c : Fin (r + 1), bNat r p c.val = 1
  rw [Fin.sum_univ_eq_sum_range (bNat r p), sum_bNat_eq_one]

/-- First moment of the binomial count distribution:
$\sum_{c=0}^r c \binom{r}{c} p^c (1 - p)^{r - c} = r p$. -/
theorem sum_mul_binomProbDist (r : ℕ) (p : ℝ) :
    ∑ c : Fin (r + 1), (c.val : ℝ) * binomProbDist r p c = (r : ℝ) * p := by
  change ∑ c : Fin (r + 1), (c.val : ℝ) * bNat r p c.val = (r : ℝ) * p
  rw [Fin.sum_univ_eq_sum_range (fun c ↦ (c : ℝ) * bNat r p c)]
  cases r with | zero => simp | succ r =>
    rw [Finset.sum_range_succ']; simp only [Nat.cast_zero, zero_mul, add_zero]
    have ht (c : ℕ) : ((c + 1 : ℕ) : ℝ) * bNat (r + 1) p (c + 1) =
        ((r + 1 : ℕ) : ℝ) * p * bNat r p c := by
      have hid : ((c + 1 : ℕ) : ℝ) * ((r + 1).choose (c + 1) : ℝ) =
          ((r + 1 : ℕ) : ℝ) * (r.choose c : ℝ) :=
        by exact_mod_cast (nat_mul_choose (r + 1) (Nat.succ_pos c)).symm
      simp only [bNat, Nat.succ_sub_succ, pow_succ]
      linear_combination p * p ^ c * (1 - p) ^ (r - c) * hid
    simp_rw [ht, ← Finset.mul_sum, sum_bNat_eq_one, mul_one]

/-- Hypergeometric probability distribution on `Fin (r + 1)` with population size $m$, $N$ marked
items, and sample size $r$: $c \mapsto \binom{N}{c}\binom{m - N}{r - c} / \binom{m}{r}$. -/
noncomputable def hypergeomProbDist (m N r : ℕ) (c : Fin (r + 1)) : ℝ :=
  ((N.choose c.val * (m - N).choose (r - c.val) : ℕ) : ℝ) / (m.choose r : ℝ)

/-- Unfolding formula for `ProbabilityTheory.hypergeomProbDist`. -/
lemma hypergeomProbDist_def (m N r : ℕ) : hypergeomProbDist m N r = fun c : Fin (r + 1) ↦
    ((N.choose c.val * (m - N).choose (r - c.val) : ℕ) : ℝ) / (m.choose r : ℝ) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.hypergeomProbDist`. -/
@[simp, grind =]
lemma hypergeomProbDist_apply (m N r : ℕ) (c : Fin (r + 1)) : hypergeomProbDist m N r c =
    ((N.choose c.val * (m - N).choose (r - c.val) : ℕ) : ℝ) / (m.choose r : ℝ) := rfl

/-- Whenever $N \le m$ and $r \le m$, `ProbabilityTheory.hypergeomProbDist m N r` is a valid
probability distribution on `Fin (r + 1)`. -/
theorem isProbDist_hypergeomProbDist {m N r : ℕ} (hNm : N ≤ m) (hrm : r ≤ m) :
    IsProbDist (hypergeomProbDist m N r) := by
  refine isProbDist_iff.mpr ⟨fun _ ↦ by dsimp [hypergeomProbDist]; positivity, ?_⟩
  have hvan : ∑ c : Fin (r + 1), N.choose c.val * (m - N).choose (r - c.val) = m.choose r := by
    rw [Fin.sum_univ_eq_sum_range (fun c ↦ N.choose c * (m - N).choose (r - c)),
      sum_vandermonde_choose, Nat.add_sub_of_le hNm]
  simp_rw [hypergeomProbDist_apply, ← Finset.sum_div]
  rw [show (∑ c : Fin (r + 1), ((N.choose c.val * (m - N).choose (r - c.val) : ℕ) : ℝ)) =
      (m.choose r : ℝ) by exact_mod_cast hvan, div_self (by exact_mod_cast Nat.choose_ne_zero hrm)]

/-- First moment of the hypergeometric count distribution:
$\sum_{c=0}^r c \frac{\binom{N}{c}\binom{m - N}{r - c}}{\binom{m}{r}} = r \cdot \frac{N}{m}$. -/
theorem sum_mul_hypergeomProbDist {m N r : ℕ} (hm : 1 ≤ m) (hNm : N ≤ m) (hrm : r ≤ m) :
    ∑ c : Fin (r + 1), (c.val : ℝ) * hypergeomProbDist m N r c = (r : ℝ) * ((N : ℝ) / (m : ℝ)) := by
  simp_rw [hypergeomProbDist_apply]; cases r with | zero => simp | succ r =>
    have ht (c : ℕ) : (c + 1) * (N.choose (c + 1) * (m - N).choose (r + 1 - (c + 1))) =
        N * ((N - 1).choose c * (m - N).choose (r - c)) := by
      have hid : N * (N - 1).choose c = (c + 1) * N.choose (c + 1) :=
        by simpa using nat_mul_choose N (Nat.succ_pos c)
      rw [Nat.succ_sub_succ, ← mul_assoc, ← hid]; ring
    have hnum : ∑ c ∈ Finset.range (r + 2), c * (N.choose c * (m - N).choose (r + 1 - c)) =
        N * (m - 1).choose r := by
      rw [Finset.sum_range_succ']; simp only [zero_mul, add_zero]
      simp_rw [ht, ← Finset.mul_sum, sum_vandermonde_choose]
      cases N with | zero => simp | succ N => rw [show N + 1 - 1 + (m - (N + 1)) = m - 1 by omega]
    have hchR : (m : ℝ) * ((m - 1).choose r : ℝ) = ((r + 1 : ℕ) : ℝ) * (m.choose (r + 1) : ℝ) :=
      by exact_mod_cast nat_mul_choose m (Nat.succ_pos r)
    have hnumR : ∑ c : Fin (r + 2),
        (c.val : ℝ) * ((N.choose c.val * (m - N).choose (r + 1 - c.val) : ℕ) : ℝ) =
        (N : ℝ) * ((m - 1).choose r : ℝ) := by
      rw [Fin.sum_univ_eq_sum_range (fun c ↦
        (c : ℝ) * ((N.choose c * (m - N).choose (r + 1 - c) : ℕ) : ℝ))]; exact_mod_cast hnum
    simp_rw [← mul_div_assoc, ← Finset.sum_div, hnumR]
    field_simp [(by exact_mod_cast (by omega : m ≠ 0) : (m : ℝ) ≠ 0),
      (by exact_mod_cast Nat.choose_ne_zero hrm : (m.choose (r + 1) : ℝ) ≠ 0)]
    nlinarith [hchR]

/-- Expected number of unmarked balls drawn under `ProbabilityTheory.hypergeomProbDist`:
$\sum_{c=0}^r (r - c)\,\frac{\binom{N}{c}\binom{m - N}{r - c}}{\binom{m}{r}} =
r \cdot \frac{m - N}{m}$. -/
theorem sum_sub_mul_hypergeomProbDist {m N r : ℕ} (hm : 1 ≤ m) (hNm : N ≤ m) (hrm : r ≤ m) :
    ∑ c : Fin (r + 1), ((r - c.val : ℕ) : ℝ) * hypergeomProbDist m N r c =
      (r : ℝ) * (((m - N : ℕ) : ℝ) / (m : ℝ)) := by
  have hsum : ∑ c : Fin (r + 1), ((r - c.val : ℕ) : ℝ) * hypergeomProbDist m N r c =
      ∑ c : Fin (r + 1), ((r : ℝ) - (c.val : ℝ)) * hypergeomProbDist m N r c :=
    Finset.sum_congr rfl fun c _ ↦ by rw [Nat.cast_sub (Nat.lt_succ_iff.mp c.isLt)]
  rw [hsum]; simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
    (isProbDist_hypergeomProbDist hNm hrm).sum_eq_one, mul_one,
    sum_mul_hypergeomProbDist hm hNm hrm, Nat.cast_sub hNm]
  field_simp [(by exact_mod_cast (by omega : m ≠ 0) : (m : ℝ) ≠ 0)]

end BinomialAndHypergeometric

section EhmTotalVariation

private lemma bNat_pos {r : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {c : ℕ} (hc : c ≤ r) :
    0 < bNat r p c :=
  mul_pos (mul_pos (by exact_mod_cast Nat.choose_pos hc) (pow_pos hp0 _))
    (pow_pos (sub_pos.mpr hp1) _)

private lemma bNat_tel {r : ℕ} (p : ℝ) {c : ℕ} (hc : c ≤ r) :
    ((c + 1 : ℕ) : ℝ) * (1 - p) * bNat r p (c + 1) = ((r - c : ℕ) : ℝ) * p * bNat r p c := by
  simp only [bNat]; rcases eq_or_lt_of_le hc with rfl | hlt; · simp
  have hid : (r.choose (c + 1) : ℝ) * ((c + 1 : ℕ) : ℝ) = (r.choose c : ℝ) * ((r - c : ℕ) : ℝ) :=
    by exact_mod_cast Nat.choose_succ_right_eq r c
  rw [show r - c = (r - (c + 1)) + 1 by omega, pow_succ (1 - p), pow_succ p,
    ← show r - c = (r - (c + 1)) + 1 by omega]
  linear_combination p ^ c * (1 - p) ^ (r - (c + 1)) * (1 - p) * p * hid

private lemma bNat_succ_ratio {r : ℕ} (p : ℝ) {c : ℕ} (hc : c ≤ r) :
    ((r + 1 : ℕ) : ℝ) * (1 - p) * bNat r p c = ((r + 1 - c : ℕ) : ℝ) * bNat (r + 1) p c := by
  simp only [bNat]
  have hid : (r.choose c : ℝ) * ((r + 1 : ℕ) : ℝ) =
      ((r + 1).choose c : ℝ) * ((r + 1 - c : ℕ) : ℝ) := by exact_mod_cast Nat.choose_mul_succ_eq r c
  rw [show r + 1 - c = (r - c) + 1 by omega, pow_succ (1 - p),
    ← show r + 1 - c = (r - c) + 1 by omega]
  linear_combination p ^ c * (1 - p) ^ (r - c) * (1 - p) * hid

private lemma bNat_succ_shift (r : ℕ) (p : ℝ) (j : ℕ) :
    ((r + 1 : ℕ) : ℝ) * p * bNat r p j = ((j + 1 : ℕ) : ℝ) * bNat (r + 1) p (j + 1) := by
  simp only [bNat]
  have hid : ((r + 1 : ℕ) : ℝ) * (r.choose j : ℝ) =
      ((r + 1).choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) :=
    by exact_mod_cast Nat.add_one_mul_choose_eq r j
  rw [Nat.succ_sub_succ, pow_succ p]; linear_combination p ^ j * p * (1 - p) ^ (r - j) * hid

private noncomputable def steinG (r : ℕ) (p : ℝ) (f : ℕ → ℝ) (c : ℕ) : ℝ :=
  if 1 ≤ c ∧ c ≤ r then (∑ j ∈ Finset.range c, bNat r p j *
      (f j - ∑ u ∈ Finset.range (r + 1), bNat r p u * f u)) / ((c : ℝ) * (1 - p) * bNat r p c)
  else 0

private lemma steinG_eq_f_sub_mu {r : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (f : ℕ → ℝ)
    {c : ℕ} (hc : c ≤ r) :
    ((r - c : ℕ) : ℝ) * p * steinG r p f (c + 1) - (c : ℝ) * (1 - p) * steinG r p f c =
      f c - ∑ u ∈ Finset.range (r + 1), bNat r p u * f u := by
  let μ := ∑ u ∈ Finset.range (r + 1), bNat r p u * f u; have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hmul {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ r) : (k : ℝ) * (1 - p) * steinG r p f k =
      (∑ j ∈ Finset.range k, bNat r p j * (f j - μ)) / bNat r p k := by
    simp only [steinG, hk1, hk2, and_self, ite_true]
    field_simp [(bNat_pos hp0 hp1 hk2).ne', h1p.ne', (by positivity : (k : ℝ) ≠ 0)]; rfl
  have hb_ne : bNat r p c ≠ 0 := (bNat_pos hp0 hp1 hc).ne'
  rcases eq_or_lt_of_le hc with rfl | hclt
  · rw [show steinG c p f (c + 1) = 0 by simp [steinG], mul_zero, zero_sub]
    rcases eq_or_ne c 0 with rfl | hc0; · simp [steinG, bNat]
    have hsum0 : ∑ j ∈ Finset.range (c + 1), bNat c p j * (f j - μ) = 0 := by
      simp [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_bNat_eq_one, μ]
    have hsp : ∑ j ∈ Finset.range c, bNat c p j * (f j - μ) = -(bNat c p c * (f c - μ)) := by
      linarith [hsum0, Finset.sum_range_succ (fun j ↦ bNat c p j * (f j - μ)) c]
    rw [hmul (Nat.pos_of_ne_zero hc0) le_rfl, hsp, neg_div, mul_div_cancel_left₀ _ hb_ne]; ring
  · have hfirst : ((r - c : ℕ) : ℝ) * p * steinG r p f (c + 1) =
        (∑ j ∈ Finset.range (c + 1), bNat r p j * (f j - μ)) / bNat r p c := by
      rw [eq_div_iff hb_ne]; have h1 := hmul (by omega : 1 ≤ c + 1) hclt
      rw [eq_div_iff (bNat_pos hp0 hp1 hclt).ne'] at h1
      linear_combination steinG r p f (c + 1) * (bNat_tel p hc).symm + h1
    rw [hfirst]; rcases eq_or_ne c 0 with rfl | hc0; · simp [steinG, μ, hb_ne]
    rw [hmul (Nat.pos_of_ne_zero hc0) hc, ← sub_div, Finset.sum_range_succ, add_sub_cancel_left,
      mul_div_cancel_left₀ _ hb_ne]

private lemma choose_cast_sub (a b : ℕ) :
    (a.choose b : ℝ) * ((a : ℝ) - (b : ℝ)) = (a.choose b : ℝ) * ((a - b : ℕ) : ℝ) := by
  by_cases hle : b ≤ a <;>
    [simp [Nat.cast_sub hle]; simp [Nat.choose_eq_zero_of_lt (by omega : a < b)]]

private lemma ehm_stein_identity {m N r : ℕ} (hm : 1 ≤ m) (hNm : N ≤ m) (hrm : r ≤ m)
    (g : ℕ → ℝ) (hg0 : g 0 = 0) :
    let p : ℝ := (N : ℝ) / (m : ℝ)
    let h := fun k ↦ ((N.choose k * (m - N).choose (r - k) : ℕ) : ℝ) / (m.choose r : ℝ)
    ∑ c ∈ Finset.range (r + 1), h c * (((r - c : ℕ) : ℝ) * p * g (c + 1) - (c : ℝ) * (1 - p) * g c)
      = (1 / (m : ℝ)) * ∑ c ∈ Finset.Ico 1 r, h c * (c : ℝ) * ((r - c : ℕ) : ℝ) * (g (c + 1) - g c)
    := by
  intro p h; cases r with | zero => simp | succ r =>
  let F : ℕ → ℝ := fun c ↦ h c * (c : ℝ) * ((r + 1 - c : ℕ) : ℝ)
  have h1 : ∑ c ∈ Finset.range (r + 2), h c * (((r + 1 - c : ℕ) : ℝ) * p * g (c + 1)) =
      ∑ c ∈ Finset.range (r + 1), h c * ((r + 1 - c : ℕ) : ℝ) * p * g (c + 1) := by
    rw [Finset.sum_range_succ]; simp [mul_assoc]
  have h2 : ∑ c ∈ Finset.range (r + 2), h c * ((c : ℝ) * (1 - p) * g c) =
      ∑ c ∈ Finset.range (r + 1), h (c + 1) * ((c + 1 : ℕ) : ℝ) * (1 - p) * g (c + 1) := by
    rw [Finset.sum_range_succ']; simp [hg0, mul_assoc]
  have hcomb : ∑ c ∈ Finset.range (r + 1), (h c * ((r + 1 - c : ℕ) : ℝ) * p -
        h (c + 1) * ((c + 1 : ℕ) : ℝ) * (1 - p)) * g (c + 1) =
      (1 / (m : ℝ)) * ∑ c ∈ Finset.range (r + 1), (F c - F (c + 1)) * g (c + 1) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c hc ↦ ?_
    have hc' : c < r + 1 := Finset.mem_range.mp hc
    have hN1 : (N.choose (c + 1) : ℝ) * ((c : ℝ) + 1) = (N.choose c : ℝ) * ((N : ℝ) - c) := by
      rw [choose_cast_sub N c]; exact_mod_cast Nat.choose_succ_right_eq N c
    have hrc1 : ((r + 1 - c : ℕ) : ℝ) = ((r - c : ℕ) : ℝ) + 1 := by
      rw [Nat.cast_sub hc'.le, Nat.cast_sub (by omega : c ≤ r)]; push_cast; ring
    have hN2 : ((m - N).choose (r + 1 - c) : ℝ) * (((r - c : ℕ) : ℝ) + 1) =
        ((m - N).choose (r - c) : ℝ) * ((m : ℝ) - N - ((r - c : ℕ) : ℝ)) := by
      rw [← hrc1, show (m : ℝ) - N - ((r - c : ℕ) : ℝ) = ((m - N : ℕ) : ℝ) - ((r - c : ℕ) : ℝ)
        by rw [Nat.cast_sub hNm], choose_cast_sub (m - N) (r - c),
        show r + 1 - c = (r - c) + 1 by omega]
      exact_mod_cast Nat.choose_succ_right_eq (m - N) (r - c)
    simp only [F, h, p, Nat.cast_mul, Nat.succ_sub_succ, hrc1, Nat.cast_add, Nat.cast_one]
    field_simp [(by exact_mod_cast (by omega : m ≠ 0) : (m : ℝ) ≠ 0),
      (by exact_mod_cast Nat.choose_ne_zero hrm : (m.choose (r + 1) : ℝ) ≠ 0)]
    linear_combination g (c + 1) * (((m - N).choose (r + 1 - c) : ℝ) *
      (((r - c : ℕ) : ℝ) + 1) * (-hN1) + (N.choose (c + 1) : ℝ) * ((c : ℝ) + 1) * hN2)
  have hshift : ∑ c ∈ Finset.range (r + 1), F (c + 1) * g (c + 1) =
      ∑ c ∈ Finset.range (r + 1), F c * g c := by
    have hL := Finset.sum_range_succ' (fun c ↦ F c * g c) (r + 1)
    have hR := Finset.sum_range_succ (fun c ↦ F c * g c) (r + 1)
    simp only [F, Nat.cast_zero, mul_zero, zero_mul, add_zero, Nat.sub_self] at hL hR
    exact hL.symm.trans hR
  rw [Finset.sum_congr rfl fun c _ ↦ mul_sub (h c) _ _, Finset.sum_sub_distrib, h1, h2,
    ← Finset.sum_sub_distrib, Finset.sum_congr rfl fun c _ ↦ (sub_mul _ _ _).symm, hcomb]
  congr 1; simp_rw [sub_mul, Finset.sum_sub_distrib, hshift, ← Finset.sum_sub_distrib]
  rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos r)]; simp [F, mul_sub]

private lemma bNat_ratio_le {r : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {a b s : ℕ} (hab : a ≤ b) (hb : b + s ≤ r) :
    bNat r p a * bNat r p (b + s) ≤ bNat r p b * bNat r p (a + s) := by
  have hpos {k : ℕ} (hk : k ≤ r) : 0 < bNat r p k := bNat_pos hp0 hp1 hk
  have hstep {u v : ℕ} (huv : u ≤ v) (hv : v + 1 ≤ r) :
      bNat r p u * bNat r p (v + 1) ≤ bNat r p v * bNat r p (u + 1) := by
    have hcmp : ((u + 1 : ℕ) : ℝ) * ((r - v : ℕ) : ℝ) ≤ ((v + 1 : ℕ) : ℝ) * ((r - u : ℕ) : ℝ) :=
      by exact_mod_cast Nat.mul_le_mul (by omega) (by omega)
    refine le_of_mul_le_mul_left ?_
      (by positivity : (0 : ℝ) < ((u + 1 : ℕ) : ℝ) * ((v + 1 : ℕ) : ℝ) * (1 - p))
    have hmul := mul_le_mul_of_nonneg_right hcmp
      (mul_nonneg hp0.le (mul_nonneg (hpos (by omega : u ≤ r)).le (hpos (by omega : v ≤ r)).le))
    linear_combination ((u + 1 : ℕ) : ℝ) * bNat r p u * (bNat_tel p (by omega : v ≤ r)) -
      ((v + 1 : ℕ) : ℝ) * bNat r p v * (bNat_tel p (by omega : u ≤ r)) + hmul
  induction s with | zero => simp [mul_comm] | succ s ih =>
    refine le_of_mul_le_mul_left ?_
      (mul_pos (hpos (by omega : a + s ≤ r)) (hpos (by omega : b + s ≤ r)))
    have hm := mul_le_mul (ih (by omega)) (hstep (u := a + s) (v := b + s) (by omega) (by omega))
      (mul_nonneg (hpos (by omega)).le (hpos (by omega : b + s + 1 ≤ r)).le)
      (mul_nonneg (hpos (by omega)).le (hpos (by omega)).le)
    rw [show b + (s + 1) = b + s + 1 by omega, show a + (s + 1) = a + s + 1 by omega]
    simpa only [mul_assoc, mul_left_comm, mul_comm] using hm

private noncomputable def ehmW (r : ℕ) (p : ℝ) (k j : ℕ) : ℝ :=
  (if j < k then bNat r p j * (1 - ∑ u ∈ Finset.range k, bNat r p u)
   else -(bNat r p j * ∑ u ∈ Finset.range k, bNat r p u)) / ((k : ℝ) * (1 - p) * bNat r p k)

private lemma steinG_eq_sum_ehmW {r : ℕ} (p : ℝ) {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ r) (q : ℕ → ℝ) :
    steinG r p q k = ∑ j ∈ Finset.range (r + 1), ehmW r p k j * q j := by
  simp only [steinG, hk1, hk2, and_self, ite_true, ehmW]
  simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]; congr 1
  have hsplit : ∑ u ∈ Finset.range k, bNat r p u * q u =
      ∑ j ∈ Finset.range (r + 1), if j < k then bNat r p j * q j else 0 := by
    rw [← Finset.sum_filter, show (Finset.range (r + 1)).filter (· < k) = Finset.range k by
      ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega]
  rw [show ∑ j ∈ Finset.range k, bNat r p j * (q j - ∑ u ∈ Finset.range (r + 1), bNat r p u * q u)
      = (∑ j ∈ Finset.range (r + 1), if j < k then bNat r p j * q j else 0) -
        (∑ u ∈ Finset.range k, bNat r p u) * ∑ u ∈ Finset.range (r + 1), bNat r p u * q u by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsplit], Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by by_cases hj : j < k <;> simp [hj] <;> ring

private lemma ehm_kernel_nonpos {r : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {c j : ℕ}
    (hc1 : 1 ≤ c) (hcr : c < r) (hjr : j ≤ r) (hjc : j ≠ c) :
    ehmW r p (c + 1) j - ehmW r p c j ≤ 0 := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hb {k : ℕ} (hk : k ≤ r) : 0 < bNat r p k := bNat_pos hp0 hp1 hk
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc1
  have hrc_pos : (0 : ℝ) < ((r - c : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hcr
  have hcompl {k : ℕ} (hk : k ≤ r + 1) :
      1 - ∑ u ∈ Finset.range k, bNat r p u = ∑ l ∈ Finset.Ico k (r + 1), bNat r p l := by
    linarith [Finset.sum_range_add_sum_Ico (bNat r p) hk, sum_bNat_eq_one r p]
  rcases lt_or_gt_of_ne hjc with hlt | hgt
  · rw [show ehmW r p (c + 1) j - ehmW r p c j = bNat r p j / (1 - p) *
        ((∑ l ∈ Finset.Ico (c + 1) (r + 1), bNat r p l) / (((c + 1 : ℕ) : ℝ) * bNat r p (c + 1))
        - (∑ l ∈ Finset.Ico c (r + 1), bNat r p l) / ((c : ℝ) * bNat r p c)) by
      simp only [ehmW, hlt, show j < c + 1 by omega, ite_true,
        hcompl (by omega : c + 1 ≤ r + 1), hcompl (by omega : c ≤ r + 1)]
      push_cast; field_simp [h1p.ne', hc_pos.ne', (hb hcr).ne', (hb hcr.le).ne']]
    refine mul_nonpos_of_nonneg_of_nonpos (div_nonneg (hb hjr).le h1p.le) (sub_nonpos.mpr ?_)
    rw [Finset.sum_Ico_eq_sum_range, show r + 1 - (c + 1) = r - c by omega, Finset.sum_div,
      Finset.sum_Ico_eq_sum_range, show r + 1 - c = (r - c) + 1 by omega, Finset.sum_range_succ,
      add_div, Finset.sum_div]
    refine (Finset.sum_le_sum fun s hs ↦ ?_).trans
      (le_add_of_nonneg_right (div_nonneg (hb (by omega)).le (mul_pos hc_pos (hb hcr.le)).le))
    have hs_lt : s < r - c := Finset.mem_range.mp hs
    rw [div_le_div_iff₀ (mul_pos (by positivity) (hb hcr)) (mul_pos hc_pos (hb hcr.le))]
    simpa only [mul_assoc, mul_left_comm, mul_comm] using mul_le_mul
      (by exact_mod_cast (by omega : c ≤ c + 1) : (c : ℝ) ≤ ((c + 1 : ℕ) : ℝ))
      (bNat_ratio_le hp0 hp1 (by omega : c ≤ c + 1) (by omega : c + 1 + s ≤ r))
      (mul_nonneg (hb hcr.le).le (hb (by omega)).le) (by positivity)
  · have htel2 : ((c : ℕ) : ℝ) * (1 - p) * bNat r p c =
        ((r - (c - 1) : ℕ) : ℝ) * p * bNat r p (c - 1) := by
      simpa [show c - 1 + 1 = c by omega] using bNat_tel p (by omega : c - 1 ≤ r)
    have hrc1_pos : (0 : ℝ) < ((r - (c - 1) : ℕ) : ℝ) :=
      by exact_mod_cast (by omega : 0 < r - (c - 1))
    rw [show ehmW r p (c + 1) j - ehmW r p c j = -(bNat r p j / p) *
        ((∑ u ∈ Finset.range (c + 1), bNat r p u) / (((r - c : ℕ) : ℝ) * bNat r p c) -
        (∑ u ∈ Finset.range c, bNat r p u) / (((r - (c - 1) : ℕ) : ℝ) * bNat r p (c - 1))) by
      simp only [ehmW, show ¬ j < c + 1 by omega, show ¬ j < c by omega, ite_false,
        bNat_tel p hcr.le, htel2]
      field_simp [hp0.ne', hrc_pos.ne', hrc1_pos.ne', (hb hcr.le).ne',
        (hb (by omega : c - 1 ≤ r)).ne']; ring]
    refine mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (div_nonneg (hb hjr).le hp0.le))
      (sub_nonneg.mpr ?_)
    rw [← Finset.sum_range_reflect (bNat r p) c, Finset.sum_div,
      ← Finset.sum_range_reflect (bNat r p) (c + 1), Finset.sum_range_succ, add_div, Finset.sum_div]
    refine (Finset.sum_le_sum fun s hs ↦ ?_).trans
      (le_add_of_nonneg_right (div_nonneg (hb (by omega)).le (mul_pos hrc_pos (hb hcr.le)).le))
    have hsc : s ≤ c - 1 := by have := Finset.mem_range.mp hs; omega
    rw [show c + 1 - 1 - s = c - s by omega, div_le_div_iff₀
      (mul_pos hrc1_pos (hb (by omega : c - 1 ≤ r))) (mul_pos hrc_pos (hb hcr.le))]
    have hm1 := bNat_ratio_le hp0 hp1 (by omega : c - 1 - s ≤ c - s) (by omega : c - s + s ≤ r)
    rw [show c - 1 - s + s = c - 1 by omega, show c - s + s = c by omega] at hm1
    simpa only [mul_assoc, mul_left_comm, mul_comm] using mul_le_mul (by exact_mod_cast
      (by omega : r - c ≤ r - (c - 1)) : ((r - c : ℕ) : ℝ) ≤ ((r - (c - 1) : ℕ) : ℝ))
      hm1 (mul_nonneg (hb (by omega)).le (hb hcr.le).le) hrc1_pos.le

private lemma ehm_stein_diff_bound {r : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {f : ℕ → ℝ} (hf : ∀ j ≤ r, f j ∈ Set.Icc 0 1) {c : ℕ} (hc1 : 1 ≤ c) (hcr : c < r) :
    |steinG r p f (c + 1) - steinG r p f c| ≤ 1 / (((r + 1 : ℕ) : ℝ) * p * (1 - p)) := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hb1 {k : ℕ} (hk : k ≤ r + 1) : 0 < bNat (r + 1) p k := bNat_pos hp0 hp1 hk
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc1
  have hrc_pos : (0 : ℝ) < ((r - c : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hcr
  let K : ℕ → ℝ := fun j ↦ ehmW r p (c + 1) j - ehmW r p c j
  have hK_nonpos {j : ℕ} (hj : j ∈ (Finset.range (r + 1)).erase c) : K j ≤ 0 :=
    ehm_kernel_nonpos hp0 hp1 hc1 hcr (Nat.lt_succ_iff.mp (Finset.mem_range.mp
      (Finset.mem_erase.mp hj).2)) (Finset.mem_erase.mp hj).1
  have hsum_K : ∑ j ∈ Finset.range (r + 1), K j = 0 := by
    have hz (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ r) : ∑ j ∈ Finset.range (r + 1), ehmW r p k j = 0 := by
      have h2 : steinG r p (fun _ ↦ 1) k = 0 := by simp [steinG, hk1, hk2, sum_bNat_eq_one]
      simpa [mul_one, h2] using (steinG_eq_sum_ehmW p hk1 hk2 (fun _ ↦ 1)).symm
    simp_rw [K, Finset.sum_sub_distrib, hz (c + 1) (by omega) hcr, hz c hc1 hcr.le, sub_self]
  have hc_mem : c ∈ Finset.range (r + 1) := Finset.mem_range.mpr (by omega)
  have hKc_nn : 0 ≤ K c := by
    linarith [Finset.add_sum_erase (Finset.range (r + 1)) K hc_mem,
      Finset.sum_nonpos (s := (Finset.range (r + 1)).erase c) fun _ hj ↦ hK_nonpos hj]
  have habs_le : |steinG r p f (c + 1) - steinG r p f c| ≤ K c := by
    rw [steinG_eq_sum_ehmW p (by omega) hcr f, steinG_eq_sum_ehmW p hc1 hcr.le f,
      ← Finset.sum_sub_distrib, show (∑ j ∈ Finset.range (r + 1),
        (ehmW r p (c + 1) j * f j - ehmW r p c j * f j)) =
      ∑ j ∈ Finset.range (r + 1), K j * f j
        from Finset.sum_congr rfl fun _ _ ↦ (sub_mul _ _ _).symm]
    have hj_r {j : ℕ} (hj : j ∈ (Finset.range (r + 1)).erase c) : j ≤ r :=
      Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_erase.mp hj).2)
    have hneg : ∑ j ∈ (Finset.range (r + 1)).erase c, K j * f j ≤ 0 := Finset.sum_nonpos fun j hj ↦
      mul_nonpos_of_nonpos_of_nonneg (hK_nonpos hj) (hf j (hj_r hj)).1
    have hlow : ∑ j ∈ (Finset.range (r + 1)).erase c, K j ≤
        ∑ j ∈ (Finset.range (r + 1)).erase c, K j * f j :=
      Finset.sum_le_sum fun j hj ↦ by nlinarith [hK_nonpos hj, (hf j (hj_r hj)).2]
    have hsK := Finset.add_sum_erase (Finset.range (r + 1)) K hc_mem
    have hsKf := Finset.add_sum_erase (Finset.range (r + 1)) (fun j ↦ K j * f j) hc_mem
    exact abs_le.mpr ⟨by nlinarith [hKc_nn, (hf c hcr.le).1],
      by nlinarith [hKc_nn, (hf c hcr.le).2]⟩
  have hpart1 : ((r + 1 : ℕ) : ℝ) * p * (1 - p) *
      ((∑ l ∈ Finset.Ico (c + 1) (r + 1), bNat r p l) / (((r - c : ℕ) : ℝ) * p)) ≤
      ∑ l ∈ Finset.Ico (c + 1) (r + 1), bNat (r + 1) p l := by
    rw [mul_div_assoc', div_le_iff₀ (mul_pos hrc_pos hp0), Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun l hl ↦ ?_; have hl' := Finset.mem_Ico.mp hl
    have hst : ((r + 1 : ℕ) : ℝ) * p * (1 - p) * bNat r p l =
        ((r + 1 - l : ℕ) : ℝ) * bNat (r + 1) p l * p :=
      by rw [← bNat_succ_ratio p (by omega : l ≤ r)]; ring
    nlinarith [mul_nonneg (hb1 (by omega : l ≤ r + 1)).le hp0.le,
      (by exact_mod_cast (by omega : r + 1 - l ≤ r - c) :
        ((r + 1 - l : ℕ) : ℝ) ≤ ((r - c : ℕ) : ℝ))]
  have hpart2 : ((r + 1 : ℕ) : ℝ) * p * (1 - p) *
      ((∑ j ∈ Finset.range c, bNat r p j) / ((c : ℝ) * (1 - p))) ≤
      ∑ j ∈ Finset.range c, bNat (r + 1) p (j + 1) := by
    rw [mul_div_assoc', div_le_iff₀ (mul_pos hc_pos h1p), Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun j hj ↦ ?_; have hj' := Finset.mem_range.mp hj
    have hst : ((r + 1 : ℕ) : ℝ) * p * (1 - p) * bNat r p j =
        ((j + 1 : ℕ) : ℝ) * bNat (r + 1) p (j + 1) * (1 - p) := by rw [← bNat_succ_shift]; ring
    nlinarith [mul_nonneg (hb1 (by omega : j + 1 ≤ r + 1)).le h1p.le,
      (by exact_mod_cast (by omega : j + 1 ≤ c) : ((j + 1 : ℕ) : ℝ) ≤ (c : ℝ))]
  have hsum_le_one : (∑ l ∈ Finset.Ico (c + 1) (r + 1), bNat (r + 1) p l) +
      ∑ j ∈ Finset.range c, bNat (r + 1) p (j + 1) ≤ 1 := by
    rw [show ∑ j ∈ Finset.range c, bNat (r + 1) p (j + 1) =
        ∑ u ∈ Finset.Ico 1 (c + 1), bNat (r + 1) p u by
      rw [Finset.sum_Ico_eq_sum_range, show c + 1 - 1 = c by omega]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [add_comm 1 j],
      add_comm, Finset.sum_Ico_consecutive _ (by omega : 1 ≤ c + 1) (by omega : c + 1 ≤ r + 1),
      ← sum_bNat_eq_one (r + 1) p]
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun u hu ↦ Finset.mem_range.mpr
      (by have := Finset.mem_Ico.mp hu; omega))
      fun u hu _ ↦ (hb1 (by have := Finset.mem_range.mp hu; omega)).le
  have hKc_eval : K c = (∑ l ∈ Finset.Ico (c + 1) (r + 1), bNat r p l) / (((r - c : ℕ) : ℝ) * p) +
      (∑ j ∈ Finset.range c, bNat r p j) / ((c : ℝ) * (1 - p)) := by
    have hcompl : 1 - ∑ u ∈ Finset.range (c + 1), bNat r p u =
        ∑ l ∈ Finset.Ico (c + 1) (r + 1), bNat r p l := by
      linarith [Finset.sum_range_add_sum_Ico (bNat r p) (by omega : c + 1 ≤ r + 1),
        sum_bNat_eq_one r p]
    simp only [K, ehmW, Nat.lt_succ_self c, lt_irrefl c, ite_true, ite_false, hcompl,
      bNat_tel p hcr.le]
    field_simp [(bNat_pos hp0 hp1 hcr.le).ne', hrc_pos.ne', hp0.ne', hc_pos.ne', h1p.ne']; ring
  refine habs_le.trans ?_; rw [le_div_iff₀' (mul_pos (mul_pos (by positivity) hp0) h1p), hKc_eval,
    mul_add]; linarith [hpart1, hpart2, hsum_le_one]

/-- Ehm's (1991) total variation bound comparing hypergeometric sampling with binomial sampling:
for $1 \le m$, $N \le m$, and $r \le m$,
$d_{\mathrm{TV}}(\mathrm{Hyp}(m, N, r), \mathrm{Bin}(r, N / m)) \le r / m$. -/
theorem finTvDist_hypergeomProbDist_binomProbDist_le {m N r : ℕ}
    (hm : 1 ≤ m) (hNm : N ≤ m) (hrm : r ≤ m) :
    finTvDist (hypergeomProbDist m N r) (binomProbDist r ((N : ℝ) / (m : ℝ))) ≤
      (r : ℝ) / (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hprobH := isProbDist_hypergeomProbDist hNm hrm
  have hprobB := isProbDist_binomProbDist r (div_nonneg (Nat.cast_nonneg N) hm_pos.le)
    (div_le_one_of_le₀ (by exact_mod_cast hNm) hm_pos.le)
  by_cases hbd : r = 0 ∨ N = 0 ∨ N = m ∨ r = m
  · rcases hbd with rfl | rfl | rfl | rfl
    · simp [show hypergeomProbDist m N 0 = binomProbDist 0 ((N : ℝ) / (m : ℝ)) from
        funext fun c ↦ by fin_cases c; simp]
    · have heq : hypergeomProbDist m 0 r = binomProbDist r ((0 : ℝ) / (m : ℝ)) := by
        ext c; rcases eq_or_ne c.val 0 with hc | hc <;>
          [simp [hc, (by exact_mod_cast Nat.choose_ne_zero hrm : (m.choose r : ℝ) ≠ 0)];
           simp [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hc), hc]]
      simpa [heq] using div_nonneg (Nat.cast_nonneg r) hm_pos.le
    · have heq : hypergeomProbDist N N r = binomProbDist r ((N : ℝ) / (N : ℝ)) := by
        ext c; simp only [hypergeomProbDist_apply, binomProbDist_apply, Nat.sub_self,
          div_self hm_pos.ne', one_pow, mul_one, sub_self]
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp c.isLt) with hc | hc
        · simp [hc, div_self (by exact_mod_cast Nat.choose_ne_zero hrm : (N.choose r : ℝ) ≠ 0)]
        · simp [Nat.sub_ne_zero_iff_lt.mpr hc, Nat.choose_eq_zero_of_lt (Nat.sub_pos_of_lt hc)]
      rw [heq, finTvDist_self]; exact div_nonneg (Nat.cast_nonneg r) hm_pos.le
    · rw [div_self hm_pos.ne', finTvDist_apply]
      have hsum : ∑ c, |hypergeomProbDist r N r c - binomProbDist r ((N : ℝ) / r) c| ≤
          ∑ c, (hypergeomProbDist r N r c + binomProbDist r ((N : ℝ) / r) c) :=
        Finset.sum_le_sum fun c _ ↦ (abs_sub _ _).trans_eq (by
          rw [abs_of_nonneg (hprobH.nonneg c), abs_of_nonneg (hprobB.nonneg c)])
      rw [Finset.sum_add_distrib, hprobH.sum_eq_one, hprobB.sum_eq_one] at hsum; linarith
  have ⟨hr1, hN1, hNm_lt, hm2⟩ : 1 ≤ r ∧ 1 ≤ N ∧ N < m ∧ 2 ≤ m := by omega
  set p : ℝ := (N : ℝ) / (m : ℝ)
  have hp0' : 0 < p := div_pos (Nat.cast_pos.mpr hN1) hm_pos
  have hp1' : p < 1 := (div_lt_one hm_pos).mpr (by exact_mod_cast hNm_lt)
  classical
  let h : ℕ → ℝ := fun k ↦ ((N.choose k * (m - N).choose (r - k) : ℕ) : ℝ) / (m.choose r : ℝ)
  let f : ℕ → ℝ := fun c ↦ if bNat r p c ≤ h c then 1 else 0
  have hf_mem : ∀ c ≤ r, f c ∈ Set.Icc 0 1 := fun c _ ↦ by
    by_cases hle : bNat r p c ≤ h c <;> simp [f, hle]
  have hsum_h : ∑ c ∈ Finset.range (r + 1), h c = 1 := by
    rw [← Fin.sum_univ_eq_sum_range h]; simpa [h, hypergeomProbDist_apply] using hprobH.sum_eq_one
  have htv_stein : finTvDist (hypergeomProbDist m N r) (binomProbDist r p) =
      ∑ c ∈ Finset.range (r + 1), h c * (((r - c : ℕ) : ℝ) * p * steinG r p f (c + 1) -
        (c : ℝ) * (1 - p) * steinG r p f c) := by
    have hpt (c : Fin (r + 1)) : |h c.val - bNat r p c.val| + (h c.val - bNat r p c.val) =
        2 * (h c.val * f c.val - bNat r p c.val * f c.val) := by
      by_cases hle : bNat r p c.val ≤ h c.val
      · simp [f, hle, abs_of_nonneg (sub_nonneg.mpr hle)]; ring
      · simp [f, hle, abs_of_neg (sub_neg.mpr (not_le.mp hle))]
    have hs := Finset.sum_congr rfl fun c (_ : c ∈ Finset.univ) ↦ hpt c
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hs
    rw [show ∑ c : Fin (r + 1), h c.val = 1 by
          simpa [h, hypergeomProbDist_apply] using hprobH.sum_eq_one,
      show ∑ c : Fin (r + 1), bNat r p c.val = 1 by simpa [bNat, binomProbDist_apply] using
        hprobB.sum_eq_one, sub_self, add_zero] at hs
    let μ := ∑ u ∈ Finset.range (r + 1), bNat r p u * f u
    have htv_eq : finTvDist (hypergeomProbDist m N r) (binomProbDist r p) =
        (∑ c ∈ Finset.range (r + 1), h c * f c) - μ := by
      rw [finTvDist_apply, ← Fin.sum_univ_eq_sum_range (fun c ↦ h c * f c),
        show μ = ∑ c : Fin (r + 1), bNat r p c.val * f c.val from
          (Fin.sum_univ_eq_sum_range (fun c ↦ bNat r p c * f c) (r + 1)).symm]
      change (1 / 2 : ℝ) * ∑ c : Fin (r + 1), |h c.val - bNat r p c.val| = _; linarith
    rw [htv_eq, show (∑ c ∈ Finset.range (r + 1), h c * f c) - μ =
      ∑ c ∈ Finset.range (r + 1), h c * (f c - μ) by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_h, one_mul]]
    exact Finset.sum_congr rfl fun c hc ↦ by
      rw [steinG_eq_f_sub_mu hp0' hp1' f (Nat.lt_succ_iff.mp (Finset.mem_range.mp hc))]
  rw [htv_stein, ehm_stein_identity hm hNm hrm (steinG r p f) (by simp [steinG])]
  rcases eq_or_lt_of_le hr1 with rfl | hr2; · simp
  have h_abs_bound : (1 / (m : ℝ)) * ∑ c ∈ Finset.Ico 1 r,
          h c * (c : ℝ) * ((r - c : ℕ) : ℝ) * (steinG r p f (c + 1) - steinG r p f c) ≤
        (1 / (m : ℝ)) * (∑ c ∈ Finset.Ico 1 r, h c * (c : ℝ) * ((r - c : ℕ) : ℝ)) *
          (1 / (((r + 1 : ℕ) : ℝ) * p * (1 - p))) := by
    rw [mul_assoc (1 / (m : ℝ)), Finset.sum_mul]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c hc ↦ mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans (ehm_stein_diff_bound hp0' hp1' hf_mem
        (Finset.mem_Ico.mp hc).1 (Finset.mem_Ico.mp hc).2)) (by dsimp [h]; positivity))
      (by positivity)
  have h_mom : ∑ c ∈ Finset.Ico 1 r, h c * (c : ℝ) * ((r - c : ℕ) : ℝ) =
      (r : ℝ) * ((r - 1 : ℕ) : ℝ) * (N : ℝ) * ((m - N : ℕ) : ℝ) /
        ((m : ℝ) * ((m - 1 : ℕ) : ℝ)) := by
    have hnum : ∑ c ∈ Finset.Ico 1 r, N.choose c * (m - N).choose (r - c) * c * (r - c) =
        N * (m - N) * (m - 2).choose (r - 2) := by
      have ht (c : ℕ) (hc : c ∈ Finset.Ico 1 r) : N.choose c * (m - N).choose (r - c) * c * (r - c)
          = N * (m - N) * ((N - 1).choose (c - 1) * (m - N - 1).choose (r - 2 - (c - 1))) := by
        have hcr := Finset.mem_Ico.mp hc; have h2 := nat_mul_choose (m - N) (by omega : 1 ≤ r - c)
        rw [show r - c - 1 = r - 2 - (c - 1) by omega] at h2
        linear_combination (r - c) * (m - N).choose (r - c) * (nat_mul_choose N hcr.1).symm +
          N * (N - 1).choose (c - 1) * h2.symm
      rw [Finset.sum_congr rfl ht, ← Finset.mul_sum, Finset.sum_Ico_eq_sum_range,
        Finset.sum_congr rfl fun k _ ↦ by rw [Nat.add_sub_cancel_left],
        show r - 1 = (r - 2) + 1 by omega, sum_vandermonde_choose,
        show N - 1 + (m - N - 1) = m - 2 by omega]
    have hprod : m * (m - 1) * (m - 2).choose (r - 2) = r * (r - 1) * m.choose r := by
      have hc2 := nat_mul_choose (m - 1) (by omega : 1 ≤ r - 1)
      rw [show m - 1 - 1 = m - 2 by omega, show r - 1 - 1 = r - 2 by omega] at hc2
      linear_combination m * hc2 + (r - 1) * nat_mul_choose m (by omega : 1 ≤ r)
    rw [show ∑ c ∈ Finset.Ico 1 r, h c * (c : ℝ) * ((r - c : ℕ) : ℝ) =
        (∑ c ∈ Finset.Ico 1 r, ((N.choose c * (m - N).choose (r - c) * c * (r - c) : ℕ) : ℝ)) /
          (m.choose r : ℝ) by
        rw [Finset.sum_div]; refine Finset.sum_congr rfl fun c _ ↦ ?_; simp only [h]; push_cast
        ring,
      ← Nat.cast_sum, hnum, Nat.cast_mul, Nat.cast_mul,
      div_eq_div_iff (by exact_mod_cast Nat.choose_ne_zero hrm) (mul_ne_zero
        (by exact_mod_cast (by omega : m ≠ 0)) (by exact_mod_cast (by omega : m - 1 ≠ 0)))]
    linear_combination (N : ℝ) * ((m - N : ℕ) : ℝ) * (by exact_mod_cast hprod :
      (m : ℝ) * ((m - 1 : ℕ) : ℝ) * ((m - 2).choose (r - 2) : ℝ) =
        (r : ℝ) * ((r - 1 : ℕ) : ℝ) * (m.choose r : ℝ))
  have hp1_eq : p * (1 - p) = (N : ℝ) * ((m - N : ℕ) : ℝ) / ((m : ℝ) * (m : ℝ)) := by
    simp only [p]; field_simp [hm_pos.ne']; rw [Nat.cast_sub hNm]
  have hmN_pos : (0 : ℝ) < ((m - N : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hNm_lt
  have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - 1)
  have hrp1_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
  rw [h_mom, show (1 / (m : ℝ)) * ((r : ℝ) * ((r - 1 : ℕ) : ℝ) * (N : ℝ) * ((m - N : ℕ) : ℝ) /
      ((m : ℝ) * ((m - 1 : ℕ) : ℝ))) * (1 / (((r + 1 : ℕ) : ℝ) * p * (1 - p))) =
    ((r : ℝ) * ((r - 1 : ℕ) : ℝ)) / (((r + 1 : ℕ) : ℝ) * ((m - 1 : ℕ) : ℝ)) by
      rw [mul_assoc (((r + 1 : ℕ) : ℝ)) p (1 - p), hp1_eq]
      field_simp [hm_pos.ne', hm1_pos.ne', (Nat.cast_pos.mpr hN1).ne', hmN_pos.ne', hrp1_pos.ne']]
    at h_abs_bound
  refine h_abs_bound.trans ?_
  rw [div_le_div_iff₀ (mul_pos hrp1_pos hm1_pos) hm_pos,
    show ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 by simpa using Nat.cast_sub hm,
    show ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 by simpa using Nat.cast_sub hr1,
    show ((r + 1 : ℕ) : ℝ) = (r : ℝ) + 1 by norm_cast]
  have hrm_cast : (r : ℝ) ≤ (m : ℝ) := by exact_mod_cast hrm
  nlinarith [mul_nonneg (Nat.cast_nonneg r)
    (by linarith [show (2 : ℝ) ≤ (m : ℝ) by exact_mod_cast hm2] : 0 ≤ 2 * (m : ℝ) - (r : ℝ) - 1)]

end EhmTotalVariation

section MultiColorUrn

private abbrev cnt {k r : ℕ} (b : Fin r → Fin k) (s : Fin k) : ℕ :=
  #(Finset.univ.filter (fun i ↦ b i = s))

private lemma sum_cnt {k r : ℕ} (b : Fin r → Fin k) : ∑ s : Fin k, cnt b s = r := by
  simpa [cnt] using (Finset.card_eq_sum_card_fiberwise (f := b)
    (s := (Finset.univ : Finset (Fin r))) (t := (Finset.univ : Finset (Fin k)))
    (fun _ _ ↦ Finset.mem_univ _)).symm

private lemma cnt_snoc {k r : ℕ} (b' : Fin r → Fin k) (x s : Fin k) :
    cnt (Fin.snoc b' x) s = cnt b' s + if x = s then 1 else 0 := by
  simp only [cnt, Finset.card_filter, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]

private def cardFin {r : ℕ} (S : Finset (Fin r)) : Fin (r + 1) :=
  ⟨#S, Nat.lt_succ_of_le (by simpa using Finset.card_le_univ S)⟩

/-- Probability distribution on draw sequences `Fin r → Fin k` obtained by sampling $r$ balls
without replacement from an urn containing $n(s)$ balls of color $s \in \mathrm{Fin}\,k$:
$b \mapsto \bigl(\prod_s (n(s))_{(c_s(b))}\bigr) / m_{(r)}$ where $m = \sum_s n(s)$. -/
noncomputable def urnWithoutReplacementDist {k : ℕ} (n : Fin k → ℕ) (r : ℕ)
    (b : Fin r → Fin k) : ℝ :=
  ((∏ s : Fin k, (n s).descFactorial #(Finset.univ.filter (fun i ↦ b i = s)) : ℕ) : ℝ) /
    (((∑ s, n s).descFactorial r : ℕ) : ℝ)

/-- Unfolding formula for `ProbabilityTheory.urnWithoutReplacementDist`. -/
lemma urnWithoutReplacementDist_def {k : ℕ} (n : Fin k → ℕ) (r : ℕ) :
    urnWithoutReplacementDist n r = fun b : Fin r → Fin k ↦
      ((∏ s : Fin k, (n s).descFactorial #(Finset.univ.filter (fun i ↦ b i = s)) : ℕ) : ℝ) /
        (((∑ s, n s).descFactorial r : ℕ) : ℝ) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.urnWithoutReplacementDist`. -/
@[simp, grind =]
lemma urnWithoutReplacementDist_apply {k : ℕ} (n : Fin k → ℕ) (r : ℕ) (b : Fin r → Fin k) :
    urnWithoutReplacementDist n r b =
      ((∏ s : Fin k, (n s).descFactorial #(Finset.univ.filter (fun i ↦ b i = s)) : ℕ) : ℝ) /
        (((∑ s, n s).descFactorial r : ℕ) : ℝ) := rfl

/-- Probability distribution on draw sequences `Fin r → Fin k` obtained by sampling $r$ balls with
replacement from an urn containing $n(s)$ balls of color $s \in \mathrm{Fin}\,k$:
$b \mapsto \prod_{i=0}^{r-1} \frac{n(b_i)}{\sum_s n(s)}$. -/
noncomputable def urnWithReplacementDist {k : ℕ} (n : Fin k → ℕ) (r : ℕ) (b : Fin r → Fin k) : ℝ :=
  ∏ i : Fin r, (n (b i) : ℝ) / ((∑ s, n s : ℕ) : ℝ)

/-- Unfolding formula for `ProbabilityTheory.urnWithReplacementDist`. -/
lemma urnWithReplacementDist_def {k : ℕ} (n : Fin k → ℕ) (r : ℕ) : urnWithReplacementDist n r =
    fun b : Fin r → Fin k ↦ ∏ i : Fin r, (n (b i) : ℝ) / ((∑ s, n s : ℕ) : ℝ) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.urnWithReplacementDist`. -/
@[simp, grind =]
lemma urnWithReplacementDist_apply {k : ℕ} (n : Fin k → ℕ) (r : ℕ) (b : Fin r → Fin k) :
    urnWithReplacementDist n r b = ∏ i : Fin r, (n (b i) : ℝ) / ((∑ s, n s : ℕ) : ℝ) := rfl

/-- Sampling $r$ balls with replacement from an urn of total size $m = \sum_s n(s) \ge 1$ defines a
valid probability distribution on `Fin r → Fin k`. -/
theorem isProbDist_urnWithReplacementDist {k : ℕ} (n : Fin k → ℕ) (r : ℕ) (hm : 1 ≤ ∑ s, n s) :
    IsProbDist (urnWithReplacementDist n r) := by
  refine isProbDist_iff.mpr ⟨fun _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity, ?_⟩
  simp_rw [urnWithReplacementDist_apply]
  rw [(Fintype.prod_sum (fun (_ : Fin r) (s : Fin k) ↦
    (n s : ℝ) / ((∑ u, n u : ℕ) : ℝ))).symm, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Finset.sum_div, ← Nat.cast_sum, div_self (by exact_mod_cast (by omega : ∑ u, n u ≠ 0)),
    one_pow]

/-- Sampling $r$ balls without replacement from an urn of size $m = \sum_s n(s)$ with $r \le m$
defines a valid probability distribution on `Fin r → Fin k`. -/
theorem isProbDist_urnWithoutReplacementDist {k : ℕ} (n : Fin k → ℕ) (r : ℕ)
    (hk : 1 ≤ k) (hrm : r ≤ ∑ s, n s) : IsProbDist (urnWithoutReplacementDist n r) := by
  have hne : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  let w {u : ℕ} (b : Fin u → Fin k) : ℕ := ∏ s, (n s).descFactorial (cnt b s)
  refine isProbDist_iff.mpr ⟨fun _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), ?_⟩
  simp_rw [urnWithoutReplacementDist_apply, ← Finset.sum_div]
  have hsum : ∀ r ≤ ∑ s, n s, ∑ b : Fin r → Fin k, w b = (∑ s, n s).descFactorial r := by
    intro r hr; induction r with | zero => simp [w, cnt] | succ r ih =>
      have hconst : ∑ b' : Fin r → Fin k, ∑ x : Fin k, w (Fin.snoc b' x) =
          (∑ s, n s - r) * ∑ b' : Fin r → Fin k, w b' := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b' _ ↦ ?_
        have ht (x : Fin k) : w (Fin.snoc b' x) = (n x - cnt b' x) * w b' := by
          dsimp only [w]
          have herase : ∏ s ∈ Finset.univ.erase x, (n s).descFactorial (cnt (Fin.snoc b' x) s) =
              ∏ s ∈ Finset.univ.erase x, (n s).descFactorial (cnt b' s) :=
            Finset.prod_congr rfl fun s hs ↦ by simp [cnt_snoc, Ne.symm (Finset.mem_erase.mp hs).1]
          rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ x),
            ← Finset.prod_erase_mul _ _ (Finset.mem_univ x), herase,
            show cnt (Fin.snoc b' x) x = cnt b' x + 1 by simp [cnt_snoc],
            Nat.descFactorial_succ]; ring
        rw [Finset.sum_congr rfl fun x _ ↦ ht x, ← Finset.sum_mul]
        by_cases hp : w b' = 0; · simp [hp]
        have hle (x : Fin k) : cnt b' x ≤ n x := by
          by_contra! hg; exact hp (Finset.prod_eq_zero (Finset.mem_univ x)
            (Nat.descFactorial_eq_zero_iff_lt.mpr hg))
        have ha : (∑ x, (n x - cnt b' x)) + ∑ x, cnt b' x = ∑ x, n x :=
          (Finset.sum_add_distrib).symm.trans (Finset.sum_congr rfl fun x _ ↦ Nat.sub_add_cancel
            (hle x))
        rw [sum_cnt] at ha; rw [show ∑ x, (n x - cnt b' x) = ∑ s, n s - r by omega]
      rw [← Fintype.sum_equiv (Fin.snocEquiv (fun _ ↦ Fin k))
        (fun p ↦ w (Fin.snoc p.2 p.1)) w (fun _ ↦ rfl), Fintype.sum_prod_type, Finset.sum_comm,
        hconst, ih (Nat.le_of_succ_le hr), ← Nat.descFactorial_succ]
  rw [show (∑ b : Fin r → Fin k, ((w b : ℕ) : ℝ)) = (((∑ s, n s).descFactorial r : ℕ) : ℝ) by
      exact_mod_cast hsum r hrm, div_self (by exact_mod_cast (Nat.descFactorial_pos.mpr hrm).ne')]

/-- Finite set of all $m$-tuples in `Fin m → Fin k` having exact color multiplicities `n`. -/
def permClass {k m : ℕ} (n : Fin k → ℕ) : Finset (Fin m → Fin k) :=
  Finset.univ.filter (fun b ↦ ∀ s : Fin k, #(Finset.univ.filter (fun i ↦ b i = s)) = n s)

/-- Unfolding formula for `ProbabilityTheory.permClass`. -/
lemma permClass_def {k m : ℕ} (n : Fin k → ℕ) : permClass (m := m) n =
    Finset.univ.filter (fun b ↦ ∀ s : Fin k, #(Finset.univ.filter (fun i ↦ b i = s)) = n s) := rfl

/-- Membership characterization for `ProbabilityTheory.permClass`. -/
@[simp, grind =]
lemma mem_permClass {k m : ℕ} {n : Fin k → ℕ} {b : Fin m → Fin k} :
    b ∈ permClass n ↔ ∀ s : Fin k, #(Finset.univ.filter (fun i ↦ b i = s)) = n s := by
  simp [permClass_def]

/-- Exact multinomial cardinality formula for `ProbabilityTheory.permClass`:
$\lvert\Pi(n)\rvert \prod_{s} n(s)! = m!$ whenever $\sum_s n(s) = m$. -/
theorem card_permClass_mul_prod_factorial {k m : ℕ} (n : Fin k → ℕ) (hn : ∑ s, n s = m) :
    #(permClass (m := m) n) * ∏ s : Fin k, (n s)! = m ! := by
  induction m generalizing n with
  | zero =>
    have h0 (s : Fin k) : n s = 0 := by
      have := Finset.single_le_sum (fun u _ ↦ Nat.zero_le (n u)) (Finset.mem_univ s); omega
    have hu : permClass (m := 0) n = Finset.univ := by
      ext b; simp only [Finset.mem_univ, iff_true, mem_permClass, h0]
      exact fun s ↦ by rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; exact fun i ↦ i.elim0
    simp [hu, h0]
  | succ m ih =>
    let upd (x : Fin k) := Function.update n x (n x - 1)
    have hiff (x : Fin k) (b' : Fin m → Fin k) :
        Fin.snoc b' x ∈ permClass n ↔ n x ≠ 0 ∧ b' ∈ permClass (upd x) := by
      simp only [mem_permClass]
      change (∀ s, cnt (Fin.snoc b' x) s = n s) ↔ n x ≠ 0 ∧ ∀ s, cnt b' s = upd x s
      simp_rw [cnt_snoc]; constructor
      · intro h; refine ⟨by have := h x; simp at this; omega, fun s ↦ ?_⟩
        have hs := h s; by_cases hxs : x = s
        · subst hxs; simp only [ite_true] at hs; simp only [upd, Function.update_self]; omega
        · simp only [hxs, ite_false, add_zero] at hs
          simpa [upd, Function.update_of_ne (Ne.symm hxs)] using hs
      · rintro ⟨hnx, h⟩ s; have hs := h s; by_cases hxs : x = s
        · subst hxs; simp only [upd, Function.update_self] at hs; simp only [ite_true]; omega
        · simp only [upd, Function.update_of_ne (Ne.symm hxs)] at hs
          simpa [hxs] using hs
    have hcf {u : ℕ} (S : Finset (Fin u → Fin k)) :
        (∑ b : Fin u → Fin k, if b ∈ S then 1 else 0) = #S := by
      rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    have hpart : #(permClass (m := m + 1) n) =
        ∑ x : Fin k, if n x = 0 then 0 else #(permClass (m := m) (upd x)) := by
      rw [← hcf (permClass (m := m + 1) n), ← Fintype.sum_equiv (Fin.snocEquiv (fun _ ↦ Fin k))
        (fun p ↦ if Fin.snoc p.2 p.1 ∈ permClass n then 1 else 0)
        (fun b ↦ if b ∈ permClass n then 1 else 0) (fun _ ↦ rfl), Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hnx : n x = 0 <;> [simp [hnx, hiff];
        (simp only [hnx, hiff, ne_eq, not_false_eq_true, true_and, ite_false]; exact hcf _)]
    rw [hpart, Finset.sum_mul, Nat.factorial_succ, ← hn, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_; by_cases hnx : n x = 0; · simp [hnx]
    have hsum_upd : ∑ s : Fin k, upd x s = m := by
      dsimp only [upd]; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x), Function.update_self,
        Finset.sum_congr rfl fun s hs ↦ Function.update_of_ne (Finset.mem_erase.mp hs).1 _ _]
      have := Finset.add_sum_erase Finset.univ n (Finset.mem_univ x); omega
    have hfac : ∏ s : Fin k, (n s)! = n x * ∏ s : Fin k, (upd x s)! := by
      dsimp only [upd]; rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ x),
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ x), Function.update_self,
        ← Nat.mul_assoc, Nat.mul_factorial_pred hnx]
      congr 1; exact Finset.prod_congr rfl fun s hs ↦ congrArg Nat.factorial
        (Function.update_of_ne (Finset.mem_erase.mp hs).1 (n x - 1) n).symm
    simp only [hnx, ite_false]; rw [hfac, show #(permClass (upd x)) * (n x * ∏ s, (upd x s)!) =
      n x * (#(permClass (upd x)) * ∏ s, (upd x s)!) by ring, ih _ hsum_upd]

/-- Whenever $\sum_s n(s) = m$, the permutation class `ProbabilityTheory.permClass n` is
nonempty. -/
theorem permClass_nonempty {k m : ℕ} (n : Fin k → ℕ) (hn : ∑ s, n s = m) :
    (permClass (m := m) n).Nonempty := by
  refine Finset.card_pos.mp (Nat.pos_of_ne_zero fun hz ↦ ?_)
  have hpos : 0 < #(permClass (m := m) n) * ∏ s : Fin k, (n s)! := by
    rw [card_permClass_mul_prod_factorial n hn]; exact Nat.factorial_pos m
  simp [hz] at hpos

/-- Prefix marginal bridge: for $\sum_s n(s) = m$ and $r \le m$ with $1 \le k$, the fraction of
configurations in `permClass n` whose first $r$ coordinates match $b_0 : \mathrm{Fin}\,r \to
\mathrm{Fin}\,k$ equals `ProbabilityTheory.urnWithoutReplacementDist n r b₀`. -/
theorem urnWithoutReplacementDist_eq_sum_permClass {k m r : ℕ} (n : Fin k → ℕ)
    (hn : ∑ s, n s = m) (hr : r ≤ m) (b₀ : Fin r → Fin k) :
    (#((permClass (m := m) n).filter
        (fun b : Fin m → Fin k ↦ (fun i : Fin r ↦ b (i.castLE hr)) = b₀)) : ℝ) /
      (#(permClass (m := m) n) : ℝ) = urnWithoutReplacementDist n r b₀ := by
  let c : Fin k → ℕ := cnt b₀
  by_cases hle : ∀ s : Fin k, c s ≤ n s
  · let n' : Fin k → ℕ := fun s ↦ n s - c s
    have hn' : ∑ s : Fin k, n' s = m - r := by
      have ha : (∑ s, n' s) + ∑ s, c s = m :=
        (Finset.sum_add_distrib).symm.trans ((Finset.sum_congr rfl fun s _ ↦
          Nat.sub_add_cancel (hle s)).trans hn)
      rw [sum_cnt] at ha; omega
    let mapT : (Fin (m - r) → Fin k) → (Fin m → Fin k) := fun t i ↦
      if h : i.val < r then b₀ ⟨i.val, h⟩ else t ⟨i.val - r, by have := i.isLt; omega⟩
    have hcs (t : Fin (m - r) → Fin k) (s : Fin k) : cnt (mapT t) s = c s + cnt t s := by
      let e := finCongr (Nat.add_sub_of_le hr); simp only [cnt, c, Finset.card_filter]
      rw [← Fintype.sum_equiv e (fun i ↦ if mapT t (e i) = s then 1 else 0)
        (fun i : Fin m ↦ if mapT t i = s then 1 else 0) (fun _ ↦ rfl), Fin.sum_univ_add]
      exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ ↦ by simp [e, mapT, j.isLt])
        (Finset.sum_congr rfl fun j _ ↦ by simp [e, mapT, show ¬ r + j.val < r by omega])
    have hbi : (permClass (m := m) n).filter
        (fun b : Fin m → Fin k ↦ (fun i : Fin r ↦ b (i.castLE hr)) = b₀) =
        (permClass (m := m - r) n').image mapT := by
      ext b; simp only [Finset.mem_filter, Finset.mem_image, mem_permClass]; constructor
      · rintro ⟨hb, hpref⟩
        let t : Fin (m - r) → Fin k := fun j ↦ b ⟨r + j.val, by have := j.isLt; omega⟩
        have hbt : mapT t = b := funext fun i ↦ by
          by_cases h : i.val < r
          · simp only [mapT, h, dite_true]; exact (congr_fun hpref ⟨i.val, h⟩).symm
          · simp only [mapT, h, dite_false, t]
            exact congr_arg b (Fin.ext (Nat.add_sub_cancel' (le_of_not_gt h)))
        refine ⟨t, fun s ↦ ?_, hbt⟩
        have htot := hcs t s; rw [hbt] at htot; have hbs : cnt b s = n s := hb s
        change cnt t s = n s - c s; omega
      · rintro ⟨t, ht, rfl⟩; refine ⟨fun s ↦ ?_, funext fun i ↦ by simp [mapT, i.isLt]⟩
        have htot := hcs t s; have hts : cnt t s = n' s := ht s
        have hles : c s ≤ n s := hle s; change cnt (mapT t) s = n s; dsimp [n'] at hts; omega
    have hinj : Function.Injective mapT := fun t₁ t₂ h ↦ funext fun j ↦ by
      simpa [mapT, show ¬ r + j.val < r by omega] using
        congr_fun h ⟨r + j.val, by have := j.isLt; omega⟩
    have hnum_nat : #(permClass (m := m - r) n') * m.descFactorial r =
        (∏ s : Fin k, (n s).descFactorial (c s)) * #(permClass (m := m) n) := by
      have hdesc : (∏ s : Fin k, (n' s)!) * (∏ s : Fin k, (n s).descFactorial (c s)) =
          ∏ s : Fin k, (n s)! := (Finset.prod_mul_distrib).symm.trans
        (Finset.prod_congr rfl fun s _ ↦ Nat.factorial_mul_descFactorial (hle s))
      have hpos : 0 < (∏ s : Fin k, (n' s)!) * (m - r)! :=
        mul_pos (Finset.prod_pos fun s _ ↦ Nat.factorial_pos (n' s)) (Nat.factorial_pos (m - r))
      refine Nat.eq_of_mul_eq_mul_right hpos ?_
      calc (#(permClass (m := m - r) n') * m.descFactorial r) * ((∏ s : Fin k, (n' s)!) * (m - r)!)
          = (#(permClass (m := m - r) n') * ∏ s : Fin k, (n' s)!) *
              ((m - r)! * m.descFactorial r) := by ring
        _ = (m - r)! * (#(permClass (m := m) n) * ∏ s : Fin k, (n s)!) := by
            rw [card_permClass_mul_prod_factorial n' hn', Nat.factorial_mul_descFactorial hr,
              card_permClass_mul_prod_factorial n hn]
        _ = ((∏ s : Fin k, (n s).descFactorial (c s)) * #(permClass (m := m) n)) *
              ((∏ s : Fin k, (n' s)!) * (m - r)!) := by rw [← hdesc]; ring
    rw [hbi, Finset.card_image_of_injective _ hinj, urnWithoutReplacementDist_apply, div_eq_div_iff
      (by exact_mod_cast (Finset.card_pos.mpr (permClass_nonempty n hn)).ne')
      (by rw [hn]; exact_mod_cast (Nat.descFactorial_pos.mpr hr).ne'), hn]; exact_mod_cast hnum_nat
  · obtain ⟨s₀, hs₀⟩ := not_forall.mp hle; have hs₀' : ¬ cnt b₀ s₀ ≤ n s₀ := hs₀
    have hemp : (permClass (m := m) n).filter
        (fun b : Fin m → Fin k ↦ (fun i : Fin r ↦ b (i.castLE hr)) = b₀) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro b hb hpref
      have hcl : cnt b₀ s₀ ≤ cnt b s₀ := Finset.card_le_card_of_injOn (fun i ↦ i.castLE hr)
        (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (congr_fun hpref i).trans (Finset.mem_filter.mp hi).2⟩)
        fun _ _ _ _ h ↦ Fin.castLE_injective hr h
      have hbs : cnt b s₀ = n s₀ := (mem_permClass.mp hb) s₀; omega
    have hprod0 :
        (∏ s : Fin k, (n s).descFactorial #(Finset.univ.filter (fun i ↦ b₀ i = s))) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ s₀)
        (Nat.descFactorial_eq_zero_iff_lt.mpr (by dsimp [cnt] at hs₀'; omega))
    rw [hemp, Finset.card_empty, Nat.cast_zero, zero_div, urnWithoutReplacementDist_apply,
      hprod0, Nat.cast_zero, zero_div]

private lemma urn_eq_of_single_color {k r : ℕ} (n : Fin k → ℕ) (hk : 1 ≤ k)
    (hm : 1 ≤ ∑ s, n s) (hrm : r ≤ ∑ s, n s) (hzero : ∀ s : Fin k, s ≠ ⟨0, hk⟩ → n s = 0) :
    urnWithoutReplacementDist n r = urnWithReplacementDist n r := by
  let s₀ : Fin k := ⟨0, hk⟩
  have htot : ∑ s : Fin k, n s = n s₀ :=
    Finset.sum_eq_single s₀ (fun s _ hs ↦ hzero s hs) (fun h ↦ absurd (Finset.mem_univ s₀) h)
  ext b; by_cases h0 : ∀ i : Fin r, b i = s₀
  · have hc_eq (s : Fin k) : cnt b s = if s = s₀ then r else 0 := by
      by_cases hs : s = s₀
      · subst hs; simp [cnt, Finset.filter_true_of_mem fun i _ ↦ h0 i]
      · simp [cnt, Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr
          fun i _ ↦ (h0 i).symm ▸ Ne.symm hs), hs]
    simp only [urnWithoutReplacementDist_apply, urnWithReplacementDist_apply]
    change ((∏ s, (n s).descFactorial (cnt b s) : ℕ) : ℝ) /
      (((∑ s, n s).descFactorial r : ℕ) : ℝ) = _
    rw [Finset.prod_eq_single s₀ (fun s _ hs ↦ by simp [hc_eq s, hs])
        (fun h ↦ absurd (Finset.mem_univ s₀) h), hc_eq s₀,
      show (if s₀ = s₀ then r else 0) = r by simp, htot,
      div_self (by exact_mod_cast (Nat.descFactorial_pos.mpr (htot ▸ hrm)).ne')]
    exact (Finset.prod_eq_one fun i _ ↦ by
      rw [h0 i, div_self (by exact_mod_cast (by omega : n s₀ ≠ 0) : (n s₀ : ℝ) ≠ 0)]).symm
  · obtain ⟨i₀, hi₀⟩ := not_forall.mp h0
    have hpos : 1 ≤ cnt b (b i₀) :=
      Finset.card_pos.mpr ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    rw [urnWithoutReplacementDist_apply, Finset.prod_eq_zero (Finset.mem_univ (b i₀))
      (Nat.descFactorial_eq_zero_iff_lt.mpr (by rw [hzero _ hi₀]; exact hpos)), Nat.cast_zero,
      zero_div, urnWithReplacementDist_apply,
      Finset.prod_eq_zero (Finset.mem_univ i₀) (by rw [hzero _ hi₀]; simp)]

private def urnCompl {r : ℕ} (S : Finset (Fin r)) : Fin (r - #S) ≃ ↥(Sᶜ) :=
  (Sᶜ.orderIsoOfFin (by rw [Finset.card_compl, Fintype.card_fin])).toEquiv

private def urnExt {k' r : ℕ} (S : Finset (Fin r)) (b' : Fin (r - #S) → Fin (k' + 1)) :
    Fin r → Fin (k' + 2) :=
  fun i ↦ if hi : i ∈ S then 0 else (b' ((urnCompl S).symm ⟨i, Finset.mem_compl.mpr hi⟩)).succ

private lemma urnExt_compl {k' r : ℕ} (S : Finset (Fin r)) (b' : Fin (r - #S) → Fin (k' + 1))
    (j : Fin (r - #S)) : urnExt S b' (urnCompl S j).val = (b' j).succ := by
  simp [urnExt, Finset.mem_compl.mp (urnCompl S j).property]

private def urnExt_fiber_equiv {k' r : ℕ} (S : Finset (Fin r)) :
    (Fin (r - #S) → Fin (k' + 1)) ≃
      {b : Fin r → Fin (k' + 2) // Finset.univ.filter (fun i ↦ b i = 0) = S} where
  toFun b' := ⟨urnExt S b', by ext i; by_cases hi : i ∈ S <;> simp [urnExt, hi, Fin.succ_ne_zero]⟩
  invFun b j := Fin.pred (b.val ((urnCompl S j).val)) fun hz ↦ by
    have hmem : (urnCompl S j).val ∈ Finset.univ.filter (fun i ↦ b.val i = 0) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩
    rw [b.property] at hmem; exact (Finset.mem_compl.mp (urnCompl S j).property) hmem
  left_inv b' := funext fun j ↦ by simp [urnExt_compl]
  right_inv b := Subtype.ext (funext fun i ↦ by
    by_cases hi : i ∈ S
    · simp [urnExt, hi, (Finset.mem_filter.mp (b.property.symm ▸ hi)).2]
    · simp only [urnExt, hi, dite_false, Fin.succ_pred]
      exact congr_arg b.val (congr_arg Subtype.val
        ((urnCompl S).apply_symm_apply ⟨i, Finset.mem_compl.mpr hi⟩)))

private lemma urnExt_without_split {k' r : ℕ} (n : Fin (k' + 2) → ℕ)
    (hrm : r ≤ ∑ s, n s) (S : Finset (Fin r)) (b' : Fin (r - #S) → Fin (k' + 1)) :
    let m := ∑ s, n s; let n' : Fin (k' + 1) → ℕ := fun j ↦ n j.succ
    urnWithoutReplacementDist n r (urnExt S b') =
      (hypergeomProbDist m (n 0) r (cardFin S) / (r.choose #S : ℝ)) *
        urnWithoutReplacementDist n' (r - #S) b' := by
  intro m n'; set m' := ∑ j, n' j
  have hm_split : n 0 + m' = m := by simpa [m, m', n'] using (Fin.sum_univ_succ n).symm
  have hS_le : #S ≤ r := by simpa using Finset.card_le_univ S
  have hc0 : cnt (urnExt S b') 0 = #S := by
    rw [cnt, show Finset.univ.filter (fun i ↦ urnExt S b' i = 0) = S by
      ext i; by_cases hi : i ∈ S <;> simp [urnExt, hi, Fin.succ_ne_zero]]
  have hcj (j : Fin (k' + 1)) : cnt (urnExt S b') j.succ = cnt b' j := by
    simp only [cnt, Finset.card_filter]
    rw [← Finset.sum_add_sum_compl S (fun i ↦ if urnExt S b' i = j.succ then 1 else 0),
      Finset.sum_eq_zero fun i hi ↦ by simp [urnExt, hi, (Fin.succ_ne_zero j).symm], zero_add,
      ← Finset.sum_coe_sort Sᶜ]
    exact (Fintype.sum_equiv (urnCompl S) (fun u ↦ if b' u = j then 1 else 0)
      (fun x : ↥(Sᶜ) ↦ if urnExt S b' x.val = j.succ then 1 else 0)
      fun u ↦ by simp [urnExt_compl]).symm
  simp only [urnWithoutReplacementDist_apply, hypergeomProbDist_apply, cardFin]
  change ((∏ s, (n s).descFactorial (cnt (urnExt S b') s) : ℕ) : ℝ) / ((m.descFactorial r : ℕ) : ℝ)
    = (((n 0).choose #S * (m - n 0).choose (r - #S) : ℕ) : ℝ) / (m.choose r : ℝ) / (r.choose #S : ℝ)
      * (((∏ j, (n' j).descFactorial (cnt b' j) : ℕ) : ℝ) / ((m'.descFactorial (r - #S) : ℕ) : ℝ))
  rw [Fin.prod_univ_succ, hc0, show ∏ j : Fin (k' + 1),
      (n j.succ).descFactorial (cnt (urnExt S b') j.succ) =
      ∏ j : Fin (k' + 1), (n' j).descFactorial (cnt b' j) from
    Finset.prod_congr rfl fun j _ ↦ by rw [hcj j], Nat.cast_mul, show m - n 0 = m' by omega]
  by_cases hcond : #S ≤ n 0 ∧ r - #S ≤ m'
  · have hnat : (n 0).descFactorial #S * m'.descFactorial (r - #S) * (m.choose r * r.choose #S) =
        ((n 0).choose #S * m'.choose (r - #S)) * m.descFactorial r := by
      rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose,
        Nat.descFactorial_eq_factorial_mul_choose (n := m)]
      linear_combination (n 0).choose #S * m'.choose (r - #S) * m.choose r *
        (Nat.choose_mul_factorial_mul_factorial hS_le)
    have hm_df_ne : (m.descFactorial r : ℝ) ≠ 0 :=
      by exact_mod_cast (Nat.descFactorial_pos.mpr hrm).ne'
    field_simp [hm_df_ne,
      (by exact_mod_cast (Nat.descFactorial_pos.mpr hcond.2).ne' :
        (m'.descFactorial (r - #S) : ℝ) ≠ 0),
      (by exact_mod_cast (Nat.choose_pos hS_le).ne' : (r.choose #S : ℝ) ≠ 0),
      (by exact_mod_cast (Nat.choose_pos hrm).ne' : (m.choose r : ℝ) ≠ 0)]
    linear_combination ((∏ j, (n' j).descFactorial (cnt b' j) : ℕ) : ℝ) *
      (by exact_mod_cast hnat : ((n 0).descFactorial #S : ℝ) * (m'.descFactorial (r - #S) : ℝ) *
        ((m.choose r : ℝ) * (r.choose #S : ℝ)) =
        (((n 0).choose #S * m'.choose (r - #S) : ℕ) : ℝ) * (m.descFactorial r : ℝ))
  · rcases (by omega : n 0 < #S ∨ m' < r - #S) with h1 | h2
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr h1, Nat.choose_eq_zero_of_lt h1]; simp
    · obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin (k' + 1), n' j₀ < cnt b' j₀ := by
        by_contra! hle
        have hs := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (k' + 1)))) fun j _ ↦ hle j
        rw [sum_cnt] at hs; change r - #S ≤ m' at hs; omega
      rw [Finset.prod_eq_zero (Finset.mem_univ j₀) (Nat.descFactorial_eq_zero_iff_lt.mpr hj₀),
        Nat.choose_eq_zero_of_lt h2]; simp

private lemma urnExt_with_split {k' r : ℕ} (n : Fin (k' + 2) → ℕ)
    (hm : 1 ≤ ∑ s, n s) (hm' : 1 ≤ ∑ j : Fin (k' + 1), n j.succ)
    (S : Finset (Fin r)) (b' : Fin (r - #S) → Fin (k' + 1)) :
    let m := ∑ s, n s; let n' : Fin (k' + 1) → ℕ := fun j ↦ n j.succ
    urnWithReplacementDist n r (urnExt S b') =
      (binomProbDist r ((n 0 : ℝ) / (m : ℝ)) (cardFin S) / (r.choose #S : ℝ)) *
        urnWithReplacementDist n' (r - #S) b' := by
  intro m n'; have hm_split : n 0 + ∑ j, n' j = m := (Fin.sum_univ_succ n).symm
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm'_pos : (0 : ℝ) < (∑ j, n' j : ℕ) := Nat.cast_pos.mpr hm'
  have h1p0 : 1 - (n 0 : ℝ) / (m : ℝ) = ((∑ j, n' j : ℕ) : ℝ) / (m : ℝ) := by
    have : ((∑ j, n' j : ℕ) : ℝ) + (n 0 : ℝ) = (m : ℝ) := by exact_mod_cast (by omega)
    field_simp [hm_pos.ne']; linarith
  have hch_ne : (r.choose #S : ℝ) ≠ 0 :=
    by exact_mod_cast (Nat.choose_pos (by simpa using Finset.card_le_univ S : #S ≤ r)).ne'
  simp only [urnWithReplacementDist_apply, binomProbDist_apply, cardFin]
  rw [← Finset.prod_mul_prod_compl S (fun i ↦ (n (urnExt S b' i) : ℝ) / ((m : ℕ) : ℝ))]
  have hleft : ∏ i ∈ S, (n (urnExt S b' i) : ℝ) / ((m : ℕ) : ℝ) = ((n 0 : ℝ) / (m : ℝ)) ^ #S := by
    have heq : ∀ i ∈ S, (n (urnExt S b' i) : ℝ) / ((m : ℕ) : ℝ) = (n 0 : ℝ) / (m : ℝ) :=
      fun i hi ↦ by simp [urnExt, hi]
    rw [Finset.prod_congr rfl heq, Finset.prod_const]
  have hright : ∏ i ∈ Sᶜ, (n (urnExt S b' i) : ℝ) / ((m : ℕ) : ℝ) =
      (1 - (n 0 : ℝ) / (m : ℝ)) ^ (r - #S) *
        ∏ j : Fin (r - #S), (n' (b' j) : ℝ) / ((∑ u, n' u : ℕ) : ℝ) := by
    rw [← Finset.prod_coe_sort Sᶜ, (Fintype.prod_equiv (urnCompl S)
      (fun j ↦ (1 - (n 0 : ℝ) / (m : ℝ)) * ((n' (b' j) : ℝ) / ((∑ u, n' u : ℕ) : ℝ)))
      (fun x : ↥(Sᶜ) ↦ (n (urnExt S b' x.val) : ℝ) / ((m : ℕ) : ℝ)) fun j ↦ by
        rw [urnExt_compl, h1p0]; simp only [n']; field_simp [hm_pos.ne', hm'_pos.ne']).symm,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  change (∏ i ∈ S, (n (urnExt S b' i) : ℝ) / (m : ℝ)) *
      ∏ i ∈ Sᶜ, (n (urnExt S b' i) : ℝ) / (m : ℝ) =
    (r.choose #S : ℝ) * ((n 0 : ℝ) / (m : ℝ)) ^ #S * (1 - (n 0 : ℝ) / (m : ℝ)) ^ (r - #S) /
      (r.choose #S : ℝ) * ∏ j : Fin (r - #S), (n' (b' j) : ℝ) / ((∑ u, n' u : ℕ) : ℝ)
  rw [hleft, hright]; field_simp [hch_ne]

private lemma sum_powerset_div_choose (r : ℕ) (g : Fin (r + 1) → ℝ) :
    ∑ S : Finset (Fin r), g (cardFin S) / (r.choose #S : ℝ) = ∑ c : Fin (r + 1), g c := by
  change ∑ S : Finset (Fin r), g (cardFin S) / (r.choose (cardFin S).val : ℝ) = _
  rw [← Finset.sum_fiberwise_of_maps_to (fun (S : Finset (Fin r)) _ ↦ Finset.mem_univ (cardFin S))]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hfib : (Finset.univ.filter fun S : Finset (Fin r) ↦ cardFin S = c) =
      Finset.univ.powersetCard c.val := by
          ext S; simp [cardFin, Finset.mem_powersetCard, Fin.ext_iff]
  rw [Finset.sum_congr rfl fun S hS ↦ by rw [(Finset.mem_filter.mp hS).2], Finset.sum_const,
    hfib, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_div_cancel₀ _ (by exact_mod_cast (Nat.choose_pos (Nat.lt_succ_iff.mp c.isLt)).ne')]

/-- **Diaconis–Freedman (1980, Theorem 3)**: total variation distance between sampling $r$ balls
without replacement and with replacement from a $k$-color urn of total size $m = \sum_s n(s)$ is at
most $(k - 1) r / m$. -/
theorem finTvDist_urnWithoutReplacementDist_le {k r : ℕ} (n : Fin k → ℕ)
    (hk : 1 ≤ k) (hm : 1 ≤ ∑ s, n s) (hrm : r ≤ ∑ s, n s) :
    finTvDist (urnWithoutReplacementDist n r) (urnWithReplacementDist n r) ≤
      ((k - 1 : ℕ) : ℝ) * (r : ℝ) / ((∑ s, n s : ℕ) : ℝ) := by
  induction k generalizing r with | zero => omega | succ k ih =>
    cases k with
    | zero =>
      rw [urn_eq_of_single_color n hk hm hrm fun s hs ↦ absurd (Fin.ext (by omega)) hs,
        finTvDist_self]; simp
    | succ k' =>
      let P := urnWithoutReplacementDist n r; let Q := urnWithReplacementDist n r
      set m : ℕ := ∑ s : Fin (k' + 2), n s; set n' : Fin (k' + 1) → ℕ := fun j ↦ n j.succ
      set m' : ℕ := ∑ j : Fin (k' + 1), n' j
      have hm_split : n 0 + m' = m := by simpa [m, m', n'] using (Fin.sum_univ_succ n).symm
      by_cases hm'0 : m' = 0
      · have hzero : ∀ s : Fin (k' + 2), s ≠ ⟨0, hk⟩ → n s = 0 := fun s hs ↦ by
          obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hs
          have hle := Finset.single_le_sum (f := n') (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
          change n j.succ ≤ m' at hle; omega
        rw [urn_eq_of_single_color n hk hm hrm hzero, finTvDist_self]; positivity
      have hm'_pos : 1 ≤ m' := Nat.pos_of_ne_zero hm'0
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
      have hm'_posR : (0 : ℝ) < (m' : ℝ) := Nat.cast_pos.mpr hm'_pos
      set H := hypergeomProbDist m (n 0) r; set B := binomProbDist r ((n 0 : ℝ) / (m : ℝ))
      have htv_eq : finTvDist P Q = ∑ S : Finset (Fin r),
          (1 / 2 : ℝ) * ∑ b', |P (urnExt S b') - Q (urnExt S b')| := by
        rw [finTvDist_apply, ← Fintype.sum_fiberwise
          (fun b : Fin r → Fin (k' + 2) ↦ Finset.univ.filter (fun i ↦ b i = 0))
          (fun b ↦ |P b - Q b|), Finset.mul_sum]
        refine Finset.sum_congr rfl fun S _ ↦ ?_; congr 1
        exact (Fintype.sum_equiv (urnExt_fiber_equiv S)
          (fun b' ↦ |P (urnExt S b') - Q (urnExt S b')|) (fun b ↦ |P b.val -
              Q b.val|) fun _ ↦ rfl).symm
      have hfiber (S : Finset (Fin r)) :
          (1 / 2 : ℝ) * ∑ b', |P (urnExt S b') - Q (urnExt S b')| ≤ (H (cardFin S) *
            (if r - #S ≤ m' then (k' : ℝ) * ((r - #S : ℕ) : ℝ) / (m' : ℝ) else 0) +
            (1 / 2 : ℝ) * |H (cardFin S) - B (cardFin S)|) / (r.choose #S : ℝ) := by
        let P' := urnWithoutReplacementDist n' (r - #S)
        let Q' := urnWithReplacementDist n' (r - #S)
        let hW := H (cardFin S) / (r.choose #S : ℝ); let bW := B (cardFin S) / (r.choose #S : ℝ)
        have hW_nn : 0 ≤ hW := by dsimp [hW, H, hypergeomProbDist]; positivity
        have hprobQ' := isProbDist_urnWithReplacementDist n' (r - #S) hm'_pos
        have hsum_le : ∑ b', |P (urnExt S b') - Q (urnExt S b')| ≤
            hW * (∑ b', |P' b' - Q' b'|) + |hW - bW| := by
          rw [← mul_one |hW - bW|, ← hprobQ'.sum_eq_one, Finset.mul_sum, Finset.mul_sum,
            ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun b' _ ↦ ?_; dsimp only [P, Q]
          rw [urnExt_without_split n hrm S b', urnExt_with_split n hm hm'_pos S b']
          have htri := abs_sub_le (hW * P' b') (hW * Q' b') (bW * Q' b')
          rwa [← mul_sub, ← sub_mul, abs_mul, abs_of_nonneg hW_nn, abs_mul,
            abs_of_nonneg (hprobQ'.nonneg b')] at htri
        have hpart1 : hW * finTvDist P' Q' ≤ H (cardFin S) *
            (if r - #S ≤ m' then (k' : ℝ) * ((r - #S : ℕ) : ℝ) / (m' : ℝ) else 0) /
              (r.choose #S : ℝ) := by
          by_cases hrm' : r - #S ≤ m'
          · have hbnd := ih n' (Nat.succ_pos k') hm'_pos hrm'
            simp only [Nat.add_sub_cancel] at hbnd
            simp only [hrm', ite_true, hW, div_mul_eq_mul_div]
            exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hbnd
              (by dsimp [H, hypergeomProbDist]; positivity)) (Nat.cast_nonneg _)
          · simp [hrm', hW, show H (cardFin S) = 0 by simp [H, hypergeomProbDist_apply, cardFin,
              show m - n 0 = m' by omega, Nat.choose_eq_zero_of_lt (by omega : m' < r - #S)]]
        have hmul := mul_le_mul_of_nonneg_left hsum_le (by norm_num : (0 : ℝ) ≤ 1 / 2)
        rw [mul_add, show (1 / 2 : ℝ) * (hW * ∑ b', |P' b' - Q' b'|) = hW * finTvDist P' Q' by
          rw [finTvDist_apply]; ring] at hmul
        refine hmul.trans ?_; rw [add_div]; refine add_le_add hpart1 ?_
        simp only [hW, bW, ← sub_div, abs_div,
          abs_of_nonneg (Nat.cast_nonneg (r.choose #S) : (0 : ℝ) ≤ _), mul_div_assoc, le_rfl]
      have hterm1 : ∑ c : Fin (r + 1),
            H c * (if r - c.val ≤ m' then (k' : ℝ) * ((r - c.val : ℕ) : ℝ) / (m' : ℝ) else 0) =
          ((k' : ℝ) / (m' : ℝ)) * ∑ c : Fin (r + 1), ((r - c.val : ℕ) : ℝ) * H c := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ ↦ ?_
        by_cases hrm' : r - c.val ≤ m'
        · simp only [hrm', ite_true]; ring
        · simp [hrm', show H c = 0 by simp [H, hypergeomProbDist_apply, show m - n 0 = m' by omega,
            Nat.choose_eq_zero_of_lt (by omega : m' < r - c.val)]]
      have hcol := sum_powerset_div_choose r (fun c : Fin (r + 1) ↦
        H c * (if r - c.val ≤ m' then (k' : ℝ) * ((r - c.val : ℕ) : ℝ) / (m' : ℝ) else 0) +
          (1 / 2 : ℝ) * |H c - B c|)
      change finTvDist P Q ≤ _; rw [htv_eq]; refine (Finset.sum_le_sum fun S _ ↦ hfiber S).trans ?_
      change (∑ S : Finset (Fin r), (H (cardFin S) * (if r - (cardFin S).val ≤ m' then
          (k' : ℝ) * ((r - (cardFin S).val : ℕ) : ℝ) / (m' : ℝ) else 0) +
        (1 / 2 : ℝ) * |H (cardFin S) - B (cardFin S)|) / (r.choose #S : ℝ)) ≤ _
      rw [hcol, Finset.sum_add_distrib, hterm1,
        sum_sub_mul_hypergeomProbDist hm (by omega : n 0 ≤ m) hrm,
        show m - n 0 = m' by omega, ← Finset.mul_sum, ← finTvDist_apply,
        show ((k' : ℝ) / (m' : ℝ)) * ((r : ℝ) * ((m' : ℝ) / (m : ℝ))) =
          (k' : ℝ) * (r : ℝ) / (m : ℝ) by field_simp [hm_pos.ne', hm'_posR.ne'],
        show k' + 2 - 1 = k' + 1 by omega]
      linarith [finTvDist_hypergeomProbDist_binomProbDist_le hm (by omega : n 0 ≤ m) hrm,
        show (k' : ℝ) * (r : ℝ) / (m : ℝ) + (r : ℝ) / (m : ℝ) =
          ((k' + 1 : ℕ) : ℝ) * (r : ℝ) / (m : ℝ) by push_cast; ring]

/-- Two-times-color-count form of Diaconis–Freedman (1980, Theorem 3):
$d_{\mathrm{TV}}(P_{\mathrm{wo}}, P_{\mathrm{wi}}) \le 2 k r / m$. -/
theorem finTvDist_urnWithoutReplacementDist_le_two_mul {k r : ℕ} (n : Fin k → ℕ)
    (hk : 1 ≤ k) (hm : 1 ≤ ∑ s, n s) (hrm : r ≤ ∑ s, n s) :
    finTvDist (urnWithoutReplacementDist n r) (urnWithReplacementDist n r) ≤
      2 * (k : ℝ) * (r : ℝ) / ((∑ s, n s : ℕ) : ℝ) :=
  (finTvDist_urnWithoutReplacementDist_le n hk hm hrm).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by exact_mod_cast (by omega : k - 1 ≤ 2 * k)) (Nat.cast_nonneg r)) (Nat.cast_nonneg _))

/-- Non-vacuity and sharpness witness for Ehm's bound: for $m = 4$, $N = 2$, $r = 2$,
$0 < d_{\mathrm{TV}}(\mathrm{Hyp}(4, 2, 2), \mathrm{Bin}(2, 1/2)) = 1/6 \le 2/4$. -/
theorem finTvDist_hypergeomProbDist_four_two_two :
    finTvDist (hypergeomProbDist 4 2 2) (binomProbDist 2 ((2 : ℝ) / 4)) = 1 / 6 ∧
      (0 : ℝ) < 1 / 6 ∧ (1 / 6 : ℝ) ≤ (2 : ℝ) / 4 := by
  refine ⟨?_, by norm_num, by norm_num⟩
  rw [finTvDist_apply, Fin.sum_univ_three]
  simp only [hypergeomProbDist_apply, binomProbDist_apply, Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num [Nat.choose]

/-- Concrete non-vacuity witness for Diaconis–Freedman's bound: for $k = 2$, $n = ![2, 2]$, $r = 2$,
$d_{\mathrm{TV}}(P_{\mathrm{wo}}, P_{\mathrm{wi}}) = 1/6 \in (0, (2 - 1) \cdot 2 / 4]$. -/
theorem finTvDist_urnWithoutReplacementDist_two_two_two :
    finTvDist (urnWithoutReplacementDist ![2, 2] 2) (urnWithReplacementDist ![2, 2] 2) = 1 / 6 ∧
      (0 : ℝ) < 1 / 6 ∧
      (1 / 6 : ℝ) ≤ ((2 - 1 : ℕ) : ℝ) * (2 : ℝ) / ((∑ s, ![2, 2] s : ℕ) : ℝ) := by
  let P := urnWithoutReplacementDist ![2, 2] 2; let Q := urnWithReplacementDist ![2, 2] 2
  refine ⟨?_, by norm_num, by norm_num [Fin.sum_univ_two]⟩
  rw [finTvDist_apply, Fintype.sum_equiv (piFinTwoEquiv fun _ ↦ Fin 2) (fun b ↦ |P b - Q b|)
    (fun p ↦ |P (fun i ↦ if i = 0 then p.1 else p.2) - Q (fun i ↦ if i = 0 then p.1 else p.2)|)
    (fun b ↦ by
      have hb : b = fun i : Fin 2 ↦ if i = 0 then b 0 else b 1 := by ext i; fin_cases i <;> rfl
      conv_lhs => rw [hb]
      rfl), Fintype.sum_prod_type]
  have hf (a b s : Fin 2) :
      #(Finset.univ.filter (fun i : Fin 2 ↦ (if i = 0 then a else b) = s)) =
        (if a = s then 1 else 0) + if b = s then 1 else 0 := by
    rw [Finset.card_filter, Fin.sum_univ_two]; simp
  simp only [P, Q, Fin.sum_univ_two, urnWithoutReplacementDist_apply, urnWithReplacementDist_apply,
    Fin.prod_univ_two, hf]
  norm_num [Nat.descFactorial]

end MultiColorUrn

end ProbabilityTheory
