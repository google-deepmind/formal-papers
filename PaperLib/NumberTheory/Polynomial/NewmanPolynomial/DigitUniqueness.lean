module

public import PaperLib.NumberTheory.Polynomial.KroneckerPolynomial.Basic

/-!
# Digit Uniqueness for Integer Polynomials Evaluated at Integer Bases

This module establishes uniqueness of base-$b$ polynomial representations for integer polynomials
whose coefficients lie in consecutive or asymmetric small digit alphabets, together with
specializations for base $3$ and for Newman and Borwein polynomials.

In any integer base $b \ge 2$, two polynomials $a, c \in \mathbb{Z}[X]$ satisfying $a(b) = c(b)$
with all coefficients of index up to $\mathrm{natDegree}$ in a common consecutive half-open
interval $[n, n + b) \cap \mathbb{Z}$ must be equal. Unlike the zero-containing case, intervals
with $0 \notin [n, n + b)$ exclude the zero polynomial and require a sign-definiteness check on
nonzero tails so that a constant polynomial cannot match a polynomial of positive degree. In base
$b \ge 3$, uniqueness also holds asymmetrically when the coefficients of $a$ lie in
$[0, b - 1) \cap \mathbb{Z}$ and those of $c$ lie in $[-1, b) \cap \mathbb{Z}$ (in particular,
in base $3$, when $a$ has coefficients in $\{0, 1\}$ and $c$ has coefficients in
$\{-1, 0, 1, 2\}$).

## Main results

- `PaperLib.Polynomial.eq_of_eval_eq_of_coeff_mem_Ico`,
  `PaperLib.Polynomial.eq_of_eval_eq_of_hasCoeffsIn_Ico`: consecutive-digit uniqueness in
  arbitrary base $b \ge 2$ over $[n, n + b) \cap \mathbb{Z}$.
- `PaperLib.Polynomial.eq_of_eval_three_eq_of_coeff_mem_Ico`,
  `PaperLib.Polynomial.eq_of_eval_three_eq_of_coeff_mem_consecutive`,
  `PaperLib.Polynomial.eq_of_eval_three_eq_of_hasCoeffsIn_Ico`,
  `PaperLib.Polynomial.IsNewmanPoly.eq_of_eval_eq`: base-$3$ specializations for
  $\{n, n + 1, n + 2\}$ and uniqueness of Newman polynomials evaluated at $b \ge 2$.
- `PaperLib.Polynomial.eq_of_eval_eq_of_coeff_mem_Ico_zero_neg_one`,
  `PaperLib.Polynomial.eq_of_eval_eq_of_hasCoeffsIn_Ico_zero_neg_one`: asymmetric-alphabet
  uniqueness in base $b \ge 3$ comparing $[0, b - 1) \cap \mathbb{Z}$ against
  $[-1, b) \cap \mathbb{Z}$.
- `PaperLib.Polynomial.eq_of_eval_three_eq_of_coeff_le_natDegree_mem_zero_one_neg_one_two`,
  `PaperLib.Polynomial.eq_of_eval_three_eq_of_coeff_mem_zero_one_neg_one_two`,
  `PaperLib.Polynomial.eq_of_eval_three_eq_of_hasCoeffsIn_zero_one_neg_one_two`,
  `PaperLib.Polynomial.IsNewmanPoly.eq_of_eval_three_eq_of_coeff_mem`,
  `PaperLib.Polynomial.IsNewmanPoly.eq_of_eval_eq_of_isBorweinPoly`: base-$3$ uniqueness
  comparing $\{0, 1\}$ against $\{-1, 0, 1, 2\}$, and consequences for Newman and Borwein
  polynomials.
- `PaperLib.Polynomial.digitUniqueness_witness_one_two_three`,
  `PaperLib.Polynomial.digitUniqueness_witness_newman_base_three`,
  `PaperLib.Polynomial.digitUniqueness_sharpness_X_sub_one_C_two`,
  `PaperLib.Polynomial.digitUniqueness_sharpness_width_succ`: positive witnesses in base $3$
  (including the zero-excluding alphabet $\{1, 2, 3\}$) and sharpness counterexamples at interval
  width $b + 1$.

## References

- P. Borwein and T. Erdélyi, *Polynomials and Polynomial Inequalities*,
  Graduate Texts in Mathematics, Springer New York (1995),
  DOI: `10.1007/978-1-4612-0793-1`.
- G. H. Hardy, E. M. Wright, D. R. Heath-Brown, and J. H. Silverman,
  *An Introduction to the Theory of Numbers*, 6th ed., Oxford University Press (2008),
  DOI: `10.1093/oso/9780199219858.001.0001`.
- P. Borwein, *Computational Excursions in Analysis and Number Theory*,
  Springer (2002), DOI: `10.1007/978-0-387-21652-2`.
- P. Borwein and M. Mossinghoff, *Newman polynomials with prescribed vanishing and integer sets
  with distinct subset sums*, Mathematics of Computation **72** (2002/2003), 787–800,
  DOI: `10.1090/s0025-5718-02-01460-6`.
- A. Dubickas and J. Jankauskas, *On Newman polynomials which divide no Littlewood polynomial*,
  Mathematics of Computation **78** (2009), DOI: `10.1090/s0025-5718-08-02138-8`.
* Katie Anders, Madeline Locus Dawsey, Bruce Reznick, Simone Sisneros-Thiry, *Representations of
  integers as quotients of sums of distinct powers of three*, arXiv:2308.07252 (2023) (source
  licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Polynomial

open _root_.Polynomial

/-! ### Helper Lemmas -/

private lemma eq_of_sub_mem_Ioo_of_dvd {b x y : ℤ} (hb : 0 < b)
    (hlo : -b < x - y) (hhi : x - y < b) (hdvd : b ∣ x - y) : x = y := by
  obtain ⟨k, hk⟩ := hdvd
  have hk_lt : k < 1 := by nlinarith
  have hk_gt : -1 < k := by nlinarith
  have hk0 : k = 0 := by omega
  rw [hk0, mul_zero] at hk
  omega

private lemma coeff_zero_eq_and_eval_divX_eq {b : ℤ} (hb : 0 < b) {a c : ℤ[X]}
    (hlo : -b < a.coeff 0 - c.coeff 0) (hhi : a.coeff 0 - c.coeff 0 < b)
    (heval : a.eval b = c.eval b) :
    a.coeff 0 = c.coeff 0 ∧ a.divX.eval b = c.divX.eval b := by
  have ha_eval : a.eval b = b * a.divX.eval b + a.coeff 0 := by
    conv_lhs => rw [← X_mul_divX_add a]
    simp
  have hc_eval : c.eval b = b * c.divX.eval b + c.coeff 0 := by
    conv_lhs => rw [← X_mul_divX_add c]
    simp
  have hdvd : b ∣ a.coeff 0 - c.coeff 0 := by
    refine ⟨c.divX.eval b - a.divX.eval b, ?_⟩
    linarith
  have hc0 : a.coeff 0 = c.coeff 0 := eq_of_sub_mem_Ioo_of_dvd hb hlo hhi hdvd
  have hmul : b * a.divX.eval b = b * c.divX.eval b := by linarith
  exact ⟨hc0, mul_left_cancel₀ hb.ne' hmul⟩

private lemma coeff_divX_mem_of_natDegree_pos {S : Set ℤ} {p : ℤ[X]}
    (hp : ∀ i ≤ p.natDegree, p.coeff i ∈ S) (hdeg : 0 < p.natDegree) :
    ∀ i ≤ p.divX.natDegree, p.divX.coeff i ∈ S := by
  intro i hi
  rw [natDegree_divX_eq_natDegree_tsub_one] at hi
  rw [coeff_divX]
  exact hp (i + 1) (by omega)

private lemma coeff_divX_mem_of_zero_mem {S : Set ℤ} (h0 : (0 : ℤ) ∈ S) {p : ℤ[X]}
    (hp : ∀ i ≤ p.natDegree, p.coeff i ∈ S) :
    ∀ i ≤ p.divX.natDegree, p.divX.coeff i ∈ S := by
  intro i _
  rw [coeff_divX]
  by_cases hi : i + 1 ≤ p.natDegree
  · exact hp (i + 1) hi
  · rw [coeff_eq_zero_of_natDegree_lt (Nat.lt_of_not_ge hi)]
    exact h0

private lemma eval_ne_zero_of_coeff_mem_Ico {b : ℤ} (hb : 2 ≤ b) {n : ℤ}
    (hn0 : (0 : ℤ) ∉ Set.Ico n (n + b)) {q : ℤ[X]}
    (hq : ∀ i ≤ q.natDegree, q.coeff i ∈ Set.Ico n (n + b)) : q.eval b ≠ 0 := by
  rw [eval_eq_sum_range]
  have hne : (Finset.range (q.natDegree + 1)).Nonempty :=
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
  have hsplit : 1 ≤ n ∨ n + b ≤ 0 := by
    rw [Set.mem_Ico] at hn0
    omega
  rcases hsplit with hn | hnb
  · have hpos :
        0 < ∑ i ∈ Finset.range (q.natDegree + 1), q.coeff i * b ^ i := by
      refine Finset.sum_pos (fun i hi ↦ ?_) hne
      have hi_le : i ≤ q.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hcoeff : 1 ≤ q.coeff i := le_trans hn (hq i hi_le).1
      have hpow : 0 < b ^ i := pow_pos (by omega) i
      exact mul_pos (by omega) hpow
    exact hpos.ne'
  · have hpos :
        0 < ∑ i ∈ Finset.range (q.natDegree + 1), -(q.coeff i * b ^ i) := by
      refine Finset.sum_pos (fun i hi ↦ ?_) hne
      have hi_le : i ≤ q.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hcoeff : q.coeff i < 0 := lt_of_lt_of_le (hq i hi_le).2 hnb
      have hpow : 0 < b ^ i := pow_pos (by omega) i
      have hneg : q.coeff i * b ^ i < 0 := mul_neg_of_neg_of_pos hcoeff hpow
      omega
    rw [Finset.sum_neg_distrib] at hpos
    omega

private lemma eval_divX_ne_zero_of_natDegree_pos {b : ℤ} (hb : 2 ≤ b) {n : ℤ}
    (hn0 : (0 : ℤ) ∉ Set.Ico n (n + b)) {p : ℤ[X]} (hdeg : 0 < p.natDegree)
    (hp : ∀ i ≤ p.natDegree, p.coeff i ∈ Set.Ico n (n + b)) : p.divX.eval b ≠ 0 :=
  eval_ne_zero_of_coeff_mem_Ico hb hn0 (coeff_divX_mem_of_natDegree_pos hp hdeg)

private lemma eq_of_eval_eq_of_zero_mem_sets {b : ℤ} (hb : 0 < b) {S₁ S₂ : Set ℤ}
    (h0₁ : (0 : ℤ) ∈ S₁) (h0₂ : (0 : ℤ) ∈ S₂)
    (hdiff : ∀ x ∈ S₁, ∀ y ∈ S₂, -b < x - y ∧ x - y < b) {a c : ℤ[X]}
    (ha : ∀ i ≤ a.natDegree, a.coeff i ∈ S₁)
    (hc : ∀ i ≤ c.natDegree, c.coeff i ∈ S₂)
    (heval : a.eval b = c.eval b) : a = c := by
  induction hm : a.natDegree + c.natDegree using Nat.strong_induction_on generalizing a c with
  | ind m ih =>
    have ha0 := ha 0 (Nat.zero_le _)
    have hc0 := hc 0 (Nat.zero_le _)
    obtain ⟨hlo, hhi⟩ := hdiff _ ha0 _ hc0
    obtain ⟨hcoeff0, hdiv_eval⟩ := coeff_zero_eq_and_eval_divX_eq hb hlo hhi heval
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · have had : a.natDegree = 0 := by omega
      have hcd : c.natDegree = 0 := by omega
      rw [eq_C_of_natDegree_eq_zero had, eq_C_of_natDegree_eq_zero hcd, hcoeff0]
    · have hdiv_deg : a.divX.natDegree + c.divX.natDegree < m := by
        rw [natDegree_divX_eq_natDegree_tsub_one, natDegree_divX_eq_natDegree_tsub_one]
        omega
      have hdiv_eq : a.divX = c.divX :=
        ih (a.divX.natDegree + c.divX.natDegree) hdiv_deg
          (coeff_divX_mem_of_zero_mem h0₁ ha)
          (coeff_divX_mem_of_zero_mem h0₂ hc)
          hdiv_eval rfl
      rw [← X_mul_divX_add a, ← X_mul_divX_add c, hdiv_eq, hcoeff0]

/-! ### Consecutive-Digit Uniqueness in Base `b ≥ 2` -/

section Consecutive

/-- **Consecutive-digit uniqueness in arbitrary base $b \ge 2$**: if $a, c \in \mathbb{Z}[X]$
satisfy $a(b) = c(b)$ and all coefficients of $a$ and $c$ of degree up to $\mathrm{natDegree}$
belong to a common consecutive integer interval $[n, n + b) \cap \mathbb{Z}$, then $a = c$. -/
theorem eq_of_eval_eq_of_coeff_mem_Ico {b : ℤ} (hb : 2 ≤ b) {n : ℤ} {a c : ℤ[X]}
    (ha : ∀ i ≤ a.natDegree, a.coeff i ∈ Set.Ico n (n + b))
    (hc : ∀ i ≤ c.natDegree, c.coeff i ∈ Set.Ico n (n + b))
    (heval : a.eval b = c.eval b) : a = c := by
  by_cases h0 : (0 : ℤ) ∈ Set.Ico n (n + b)
  · refine eq_of_eval_eq_of_zero_mem_sets (by omega) h0 h0 (fun x hx y hy ↦ ?_) ha hc heval
    rw [Set.mem_Ico] at hx hy
    omega
  · induction hm : a.natDegree + c.natDegree using Nat.strong_induction_on generalizing a c with
    | ind m ih =>
      have ha0 := ha 0 (Nat.zero_le _)
      have hc0 := hc 0 (Nat.zero_le _)
      rw [Set.mem_Ico] at ha0 hc0
      obtain ⟨hcoeff0, hdiv_eval⟩ :=
        coeff_zero_eq_and_eval_divX_eq (by omega) (by omega) (by omega) heval
      rcases Nat.eq_zero_or_pos a.natDegree with had | had <;>
        rcases Nat.eq_zero_or_pos c.natDegree with hcd | hcd
      · rw [eq_C_of_natDegree_eq_zero had, eq_C_of_natDegree_eq_zero hcd, hcoeff0]
      · exfalso
        have ha_zero : a.divX = 0 := by
          rw [eq_C_of_natDegree_eq_zero had, divX_C]
        rw [ha_zero, eval_zero] at hdiv_eval
        exact eval_divX_ne_zero_of_natDegree_pos hb h0 hcd hc hdiv_eval.symm
      · exfalso
        have hc_zero : c.divX = 0 := by
          rw [eq_C_of_natDegree_eq_zero hcd, divX_C]
        rw [hc_zero, eval_zero] at hdiv_eval
        exact eval_divX_ne_zero_of_natDegree_pos hb h0 had ha hdiv_eval
      · have hdiv_deg : a.divX.natDegree + c.divX.natDegree < m := by
          rw [natDegree_divX_eq_natDegree_tsub_one, natDegree_divX_eq_natDegree_tsub_one]
          omega
        have hdiv_eq : a.divX = c.divX :=
          ih (a.divX.natDegree + c.divX.natDegree) hdiv_deg
            (coeff_divX_mem_of_natDegree_pos ha had)
            (coeff_divX_mem_of_natDegree_pos hc hcd)
            hdiv_eval rfl
        rw [← X_mul_divX_add a, ← X_mul_divX_add c, hdiv_eq, hcoeff0]

/-- Consecutive-digit uniqueness in base $b \ge 2$ phrased using
`PaperLib.Polynomial.HasCoeffsIn`: if `PaperLib.Polynomial.HasCoeffsIn (Set.Ico n (n + b)) a`,
`PaperLib.Polynomial.HasCoeffsIn (Set.Ico n (n + b)) c`, and $a(b) = c(b)$, then $a = c$. -/
theorem eq_of_eval_eq_of_hasCoeffsIn_Ico {b : ℤ} (hb : 2 ≤ b) {n : ℤ} {a c : ℤ[X]}
    (ha : PaperLib.Polynomial.HasCoeffsIn (Set.Ico n (n + b)) a)
    (hc : PaperLib.Polynomial.HasCoeffsIn (Set.Ico n (n + b)) c)
    (heval : a.eval b = c.eval b) : a = c :=
  eq_of_eval_eq_of_coeff_mem_Ico hb (fun _ hk ↦ ha.coeff_mem hk) (fun _ hk ↦ hc.coeff_mem hk) heval

/-- Consecutive-digit uniqueness in base $3$ over `Set.Ico n (n + 3)`: if all coefficients of
$a, c \in \mathbb{Z}[X]$ up to $\mathrm{natDegree}$ lie in $[n, n + 3) \cap \mathbb{Z}$ and
$a(3) = c(3)$, then $a = c$. -/
theorem eq_of_eval_three_eq_of_coeff_mem_Ico {n : ℤ} {a c : ℤ[X]}
    (ha : ∀ i ≤ a.natDegree, a.coeff i ∈ Set.Ico n (n + 3))
    (hc : ∀ i ≤ c.natDegree, c.coeff i ∈ Set.Ico n (n + 3))
    (heval : a.eval 3 = c.eval 3) : a = c :=
  eq_of_eval_eq_of_coeff_mem_Ico (by omega) ha hc heval

/-- Consecutive-digit uniqueness in base $3$ over $\{n, n + 1, n + 2\}$: if all coefficients of
$a, c \in \mathbb{Z}[X]$ up to $\mathrm{natDegree}$ lie in $\{n, n + 1, n + 2\}$ and
$a(3) = c(3)$, then $a = c$. -/
theorem eq_of_eval_three_eq_of_coeff_mem_consecutive {n : ℤ} {a c : ℤ[X]}
    (ha : ∀ i ≤ a.natDegree, a.coeff i ∈ ({n, n + 1, n + 2} : Set ℤ))
    (hc : ∀ i ≤ c.natDegree, c.coeff i ∈ ({n, n + 1, n + 2} : Set ℤ))
    (heval : a.eval 3 = c.eval 3) : a = c := by
  refine eq_of_eval_three_eq_of_coeff_mem_Ico (n := n) (fun i hi ↦ ?_) (fun i hi ↦ ?_) heval
  · have hmem := ha i hi
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rw [Set.mem_Ico]
    omega
  · have hmem := hc i hi
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rw [Set.mem_Ico]
    omega

/-- Consecutive-digit uniqueness in base $3$ phrased using `PaperLib.Polynomial.HasCoeffsIn` on
`Set.Ico n (n + 3)`. -/
theorem eq_of_eval_three_eq_of_hasCoeffsIn_Ico {n : ℤ} {a c : ℤ[X]}
    (ha : PaperLib.Polynomial.HasCoeffsIn (Set.Ico n (n + 3)) a)
    (hc : PaperLib.Polynomial.HasCoeffsIn (Set.Ico n (n + 3)) c)
    (heval : a.eval 3 = c.eval 3) : a = c :=
  eq_of_eval_eq_of_hasCoeffsIn_Ico (by omega) ha hc heval

/-- Any two Newman polynomials having the same evaluation at an integer base $b \ge 2$ are equal. -/
theorem IsNewmanPoly.eq_of_eval_eq {b : ℤ} (hb : 2 ≤ b) {a c : ℤ[X]}
    (ha : PaperLib.Polynomial.IsNewmanPoly a) (hc : PaperLib.Polynomial.IsNewmanPoly c)
    (heval : a.eval b = c.eval b) : a = c := by
  refine eq_of_eval_eq_of_coeff_mem_Ico hb (n := 0) (fun i _ ↦ ?_) (fun i _ ↦ ?_) heval
  · have hmem := ha.coeff_mem i
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rw [Set.mem_Ico]
    omega
  · have hmem := hc.coeff_mem i
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rw [Set.mem_Ico]
    omega

end Consecutive

/-! ### Asymmetric-Alphabet Uniqueness -/

section Asymmetric

/-- **Asymmetric-alphabet uniqueness in base $b \ge 3$**: if $a, c \in \mathbb{Z}[X]$ satisfy
$a(b) = c(b)$, every coefficient of $a$ up to $\mathrm{natDegree}$ belongs to
$[0, b - 1) \cap \mathbb{Z}$, and every coefficient of $c$ up to $\mathrm{natDegree}$ belongs to
$[-1, b) \cap \mathbb{Z}$, then $a = c$. -/
theorem eq_of_eval_eq_of_coeff_mem_Ico_zero_neg_one {b : ℤ} (hb : 3 ≤ b) {a c : ℤ[X]}
    (ha : ∀ i ≤ a.natDegree, a.coeff i ∈ Set.Ico (0 : ℤ) (b - 1))
    (hc : ∀ i ≤ c.natDegree, c.coeff i ∈ Set.Ico (-1 : ℤ) b)
    (heval : a.eval b = c.eval b) : a = c := by
  refine eq_of_eval_eq_of_zero_mem_sets (by omega) (by rw [Set.mem_Ico]; omega)
    (by rw [Set.mem_Ico]; omega) (fun x hx y hy ↦ ?_) ha hc heval
  rw [Set.mem_Ico] at hx hy
  omega

/-- Asymmetric-alphabet uniqueness in base $b \ge 3$ phrased using
`PaperLib.Polynomial.HasCoeffsIn`: if `PaperLib.Polynomial.HasCoeffsIn (Set.Ico 0 (b - 1)) a`,
`PaperLib.Polynomial.HasCoeffsIn (Set.Ico (-1) b) c`, and $a(b) = c(b)$, then $a = c$. -/
theorem eq_of_eval_eq_of_hasCoeffsIn_Ico_zero_neg_one {b : ℤ} (hb : 3 ≤ b) {a c : ℤ[X]}
    (ha : PaperLib.Polynomial.HasCoeffsIn (Set.Ico (0 : ℤ) (b - 1)) a)
    (hc : PaperLib.Polynomial.HasCoeffsIn (Set.Ico (-1 : ℤ) b) c)
    (heval : a.eval b = c.eval b) : a = c :=
  eq_of_eval_eq_of_coeff_mem_Ico_zero_neg_one hb
    (fun _ hk ↦ ha.coeff_mem hk) (fun _ hk ↦ hc.coeff_mem hk) heval

/-- **Asymmetric base-$3$ uniqueness** ($\mathrm{natDegree}$-bounded form): if
$a, c \in \mathbb{Z}[X]$ satisfy $a(3) = c(3)$, all coefficients of $a$ up to $\mathrm{natDegree}$
lie in $\{0, 1\}$, and all coefficients of $c$ up to $\mathrm{natDegree}$ lie in
$\{-1, 0, 1, 2\}$, then $a = c$. -/
theorem eq_of_eval_three_eq_of_coeff_le_natDegree_mem_zero_one_neg_one_two {a c : ℤ[X]}
    (ha : ∀ i ≤ a.natDegree, a.coeff i ∈ ({0, 1} : Set ℤ))
    (hc : ∀ i ≤ c.natDegree, c.coeff i ∈ ({-1, 0, 1, 2} : Set ℤ))
    (heval : a.eval 3 = c.eval 3) : a = c := by
  refine eq_of_eval_eq_of_coeff_mem_Ico_zero_neg_one (b := 3) (by omega)
    (fun i hi ↦ ?_) (fun i hi ↦ ?_) heval
  · have hmem := ha i hi
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rw [Set.mem_Ico]
    omega
  · have hmem := hc i hi
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rw [Set.mem_Ico]
    omega

/-- **Asymmetric base-$3$ uniqueness**: if $a, c \in \mathbb{Z}[X]$ satisfy $a(3) = c(3)$, every
coefficient of $a$ lies in $\{0, 1\}$, and every coefficient of $c$ lies in $\{-1, 0, 1, 2\}$,
then $a = c$. -/
theorem eq_of_eval_three_eq_of_coeff_mem_zero_one_neg_one_two {a c : ℤ[X]}
    (ha : ∀ i, a.coeff i ∈ ({0, 1} : Set ℤ))
    (hc : ∀ i, c.coeff i ∈ ({-1, 0, 1, 2} : Set ℤ))
    (heval : a.eval 3 = c.eval 3) : a = c :=
  eq_of_eval_three_eq_of_coeff_le_natDegree_mem_zero_one_neg_one_two
    (fun i _ ↦ ha i) (fun i _ ↦ hc i) heval

/-- Asymmetric base-$3$ uniqueness phrased using `PaperLib.Polynomial.HasCoeffsIn`: if
`PaperLib.Polynomial.HasCoeffsIn {0, 1} a`, `PaperLib.Polynomial.HasCoeffsIn {-1, 0, 1, 2} c`,
and $a(3) = c(3)$, then $a = c$. -/
theorem eq_of_eval_three_eq_of_hasCoeffsIn_zero_one_neg_one_two {a c : ℤ[X]}
    (ha : PaperLib.Polynomial.HasCoeffsIn ({0, 1} : Set ℤ) a)
    (hc : PaperLib.Polynomial.HasCoeffsIn ({-1, 0, 1, 2} : Set ℤ) c)
    (heval : a.eval 3 = c.eval 3) : a = c :=
  eq_of_eval_three_eq_of_coeff_le_natDegree_mem_zero_one_neg_one_two
    (fun _ hk ↦ ha.coeff_mem hk) (fun _ hk ↦ hc.coeff_mem hk) heval

/-- If a Newman polynomial $a$ and an integer polynomial $c$ with all coefficients in
$\{-1, 0, 1, 2\}$ satisfy $a(3) = c(3)$, then $a = c$. -/
theorem IsNewmanPoly.eq_of_eval_three_eq_of_coeff_mem {a c : ℤ[X]}
    (ha : PaperLib.Polynomial.IsNewmanPoly a)
    (hc : ∀ i, c.coeff i ∈ ({-1, 0, 1, 2} : Set ℤ)) (heval : a.eval 3 = c.eval 3) : a = c :=
  eq_of_eval_three_eq_of_coeff_mem_zero_one_neg_one_two ha.coeff_mem hc heval

/-- If a Newman polynomial $a$ and a Borwein polynomial $c$ satisfy $a(b) = c(b)$ at an integer
base $b \ge 3$, then $a = c$. -/
theorem IsNewmanPoly.eq_of_eval_eq_of_isBorweinPoly {b : ℤ} (hb : 3 ≤ b) {a c : ℤ[X]}
    (ha : PaperLib.Polynomial.IsNewmanPoly a) (hc : PaperLib.Polynomial.IsBorweinPoly c)
    (heval : a.eval b = c.eval b) : a = c := by
  refine eq_of_eval_eq_of_coeff_mem_Ico_zero_neg_one hb (fun i _ ↦ ?_) (fun i _ ↦ ?_) heval
  · have hmem := ha.coeff_mem i
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rw [Set.mem_Ico]
    omega
  · have hmem := hc.coeff_mem i
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rw [Set.mem_Ico]
    omega

end Asymmetric

/-! ### Positive and Sharpness Witnesses -/

section Witnesses

private lemma natDegree_two_X_sq_add_three_X_add_one :
    (2 * X ^ 2 + 3 * X + 1 : ℤ[X]).natDegree = 2 := by
  have h1 : (2 * X ^ 2 + (3 * X + 1) : ℤ[X]) = 2 * X ^ 2 + 3 * X + 1 := by ring
  have hlt : (3 * X + 1 : ℤ[X]).natDegree < (2 * X ^ 2 : ℤ[X]).natDegree := by
    have hdeg3x1 : (3 * X + 1 : ℤ[X]).natDegree ≤ 1 := by
      compute_degree!
    have hdeg2x2 : (2 * X ^ 2 : ℤ[X]).natDegree = 2 := by
      compute_degree!
    omega
  rw [← h1, natDegree_add_eq_left_of_natDegree_lt hlt]
  compute_degree!

/-- Positive witness in base $3$ for the zero-excluding consecutive alphabet $\{1, 2, 3\}$
($n = 1$): $0 \notin [1, 4)$, the degree-$2$ polynomial $2 X^2 + 3 X + 1$ has all coefficients up
to its degree in $\{1, 2, 3\}$ and evaluates to $28$ at $3$, and any polynomial
$c \in \mathbb{Z}[X]$ with coefficients up to $\mathrm{natDegree}(c)$ in $\{1, 2, 3\}$ and
$c(3) = 28$ equals $2 X^2 + 3 X + 1$. -/
theorem digitUniqueness_witness_one_two_three :
    (0 : ℤ) ∉ Set.Ico (1 : ℤ) (1 + 3) ∧
      (2 * X ^ 2 + 3 * X + 1 : ℤ[X]).natDegree = 2 ∧
      PaperLib.Polynomial.HasCoeffsIn (Set.Ico (1 : ℤ) (1 + 3)) (2 * X ^ 2 + 3 * X + 1 : ℤ[X]) ∧
      (2 * X ^ 2 + 3 * X + 1 : ℤ[X]).eval 3 = 28 ∧
      ∀ c : ℤ[X],
        (∀ i ≤ c.natDegree, c.coeff i ∈ ({1, 2, 3} : Set ℤ)) →
          c.eval 3 = 28 → c = 2 * X ^ 2 + 3 * X + 1 := by
  have hdeg : (2 * X ^ 2 + 3 * X + 1 : ℤ[X]).natDegree = 2 :=
    natDegree_two_X_sq_add_three_X_add_one
  have hne : (2 * X ^ 2 + 3 * X + 1 : ℤ[X]) ≠ 0 := by
    intro h0
    rw [h0, natDegree_zero] at hdeg
    omega
  have hcoeff :
      ∀ i ≤ (2 * X ^ 2 + 3 * X + 1 : ℤ[X]).natDegree,
        (2 * X ^ 2 + 3 * X + 1 : ℤ[X]).coeff i ∈ Set.Ico (1 : ℤ) (1 + 3) := by
    intro i hi
    rw [hdeg] at hi
    rw [Set.mem_Ico]
    rcases i with _ | _ | _ | k
    · norm_num [coeff_add, coeff_X, coeff_one]
    · norm_num [coeff_add, coeff_X, coeff_one]
    · norm_num [coeff_add, coeff_X, coeff_one]
    · omega
  have heval : (2 * X ^ 2 + 3 * X + 1 : ℤ[X]).eval 3 = 28 := by
    norm_num [eval_add, eval_mul, eval_pow, eval_X, eval_one]
  refine ⟨by rw [Set.mem_Ico]; omega, hdeg,
    (PaperLib.Polynomial.hasCoeffsIn_def _ _).mpr ⟨hne, hcoeff⟩, heval,
    fun c hc hceval ↦ ?_⟩
  refine eq_of_eval_three_eq_of_coeff_mem_consecutive hc (fun i hi ↦ ?_) (hceval.trans heval.symm)
  have hci := hcoeff i hi
  rw [Set.mem_Ico] at hci
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  omega

/-- Positive witness for asymmetric base-$3$ uniqueness: $X^2 + 1$ is a Newman polynomial with
$(X^2 + 1)(3) = 10$, and any polynomial $c \in \mathbb{Z}[X]$ with all coefficients in
$\{-1, 0, 1, 2\}$ and $c(3) = 10$ equals $X^2 + 1$. -/
theorem digitUniqueness_witness_newman_base_three :
    PaperLib.Polynomial.IsNewmanPoly (X ^ 2 + 1 : ℤ[X]) ∧
      (X ^ 2 + 1 : ℤ[X]).eval 3 = 10 ∧
      ∀ c : ℤ[X],
        (∀ i, c.coeff i ∈ ({-1, 0, 1, 2} : Set ℤ)) → c.eval 3 = 10 → c = X ^ 2 + 1 := by
  have hnew : PaperLib.Polynomial.IsNewmanPoly (X ^ 2 + 1 : ℤ[X]) := by
    rw [PaperLib.Polynomial.isNewmanPoly_iff]
    refine ⟨fun k ↦ ?_, by simp⟩
    rcases k with _ | _ | _ | k <;> simp [coeff_X_pow, coeff_one]
  have heval : (X ^ 2 + 1 : ℤ[X]).eval 3 = 10 := by
    norm_num [eval_add, eval_pow, eval_X, eval_one]
  refine ⟨hnew, heval, fun c hc hceval ↦ ?_⟩
  exact (IsNewmanPoly.eq_of_eval_three_eq_of_coeff_mem hnew hc (heval.trans hceval.symm)).symm

/-- Sharpness counterexample at base $b = 3$ and width $b + 1 = 4$: the distinct polynomials
$X - 1$ and $C\ 2$ both have coefficients in $\{-1, 0, 1, 2\} = [-1, 3) \cap \mathbb{Z}$ and both
evaluate to $2$ at $3$. This also witnesses that the coefficient asymmetry in
`PaperLib.Polynomial.eq_of_eval_three_eq_of_coeff_mem_zero_one_neg_one_two` cannot be relaxed to
allow $2$ in $a$ (since $C\ 2$ uses coefficients in $\{0, 2\}$ while $X - 1$ uses
$\{-1, 0, 1\}$). -/
theorem digitUniqueness_sharpness_X_sub_one_C_two :
    PaperLib.Polynomial.HasCoeffsIn ({-1, 0, 1, 2} : Set ℤ) (X - 1 : ℤ[X]) ∧
      PaperLib.Polynomial.HasCoeffsIn ({-1, 0, 1, 2} : Set ℤ) (C 2 : ℤ[X]) ∧
      (∀ i ≤ (X - 1 : ℤ[X]).natDegree,
        (X - 1 : ℤ[X]).coeff i ∈ Set.Ico (-1 : ℤ) ((-1) + (3 + 1))) ∧
      (∀ i ≤ (C 2 : ℤ[X]).natDegree,
        (C 2 : ℤ[X]).coeff i ∈ Set.Ico (-1 : ℤ) ((-1) + (3 + 1))) ∧
      (X - 1 : ℤ[X]).eval 3 = (C 2 : ℤ[X]).eval 3 ∧
      (X - 1 : ℤ[X]) ≠ C 2 := by
  have h1_ne : (X - 1 : ℤ[X]) ≠ 0 := by
    intro h0
    have hc : ((X - 1 : ℤ[X])).coeff 0 = (0 : ℤ[X]).coeff 0 := congrArg (fun p ↦ p.coeff 0) h0
    simp at hc
  have h2_ne : (C (2 : ℤ) : ℤ[X]) ≠ 0 := C_ne_zero.mpr (by norm_num)
  have hc1 : ∀ i ≤ (X - 1 : ℤ[X]).natDegree,
      (X - 1 : ℤ[X]).coeff i ∈ ({-1, 0, 1, 2} : Set ℤ) := by
    intro i _
    rcases i with _ | _ | k <;> simp [coeff_X, coeff_one]
  have hc2 : ∀ i ≤ (C (2 : ℤ) : ℤ[X]).natDegree,
      (C (2 : ℤ) : ℤ[X]).coeff i ∈ ({-1, 0, 1, 2} : Set ℤ) := by
    intro i hi
    rw [natDegree_C, Nat.le_zero] at hi
    subst hi
    simp
  have hico1 : ∀ i ≤ (X - 1 : ℤ[X]).natDegree,
      (X - 1 : ℤ[X]).coeff i ∈ Set.Ico (-1 : ℤ) ((-1) + (3 + 1)) := by
    intro i hi
    have hmem := hc1 i hi
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rw [Set.mem_Ico]
    omega
  have hico2 : ∀ i ≤ (C (2 : ℤ) : ℤ[X]).natDegree,
      (C (2 : ℤ) : ℤ[X]).coeff i ∈ Set.Ico (-1 : ℤ) ((-1) + (3 + 1)) := by
    intro i hi
    have hmem := hc2 i hi
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rw [Set.mem_Ico]
    omega
  have heval : (X - 1 : ℤ[X]).eval 3 = (C 2 : ℤ[X]).eval 3 := by
    norm_num [eval_sub, eval_X, eval_one, eval_C]
  have hne : (X - 1 : ℤ[X]) ≠ C 2 := by
    intro heq
    have hc : (X - 1 : ℤ[X]).coeff 1 = (C (2 : ℤ) : ℤ[X]).coeff 1 :=
      congrArg (fun p ↦ p.coeff 1) heq
    simp [coeff_one] at hc
  exact ⟨(PaperLib.Polynomial.hasCoeffsIn_def _ _).mpr ⟨h1_ne, hc1⟩,
    (PaperLib.Polynomial.hasCoeffsIn_def _ _).mpr ⟨h2_ne, hc2⟩,
    hico1, hico2, heval, hne⟩

/-- Parametric sharpness counterexample for consecutive-digit uniqueness when the interval width is
widened from $b$ to $b + 1$: for every base $b \ge 2$ and every $n \in \mathbb{Z}$, the distinct
polynomials $n X + (n + b)$ and $(n + 1) X + n$ both have `PaperLib.Polynomial.HasCoeffsIn`
$[n, n + (b + 1)) \cap \mathbb{Z}$ and equal evaluation at $b$. -/
theorem digitUniqueness_sharpness_width_succ {b : ℤ} (hb : 2 ≤ b) (n : ℤ) :
    ∃ a c : ℤ[X],
      PaperLib.Polynomial.HasCoeffsIn (Set.Ico n (n + (b + 1))) a ∧
      PaperLib.Polynomial.HasCoeffsIn (Set.Ico n (n + (b + 1))) c ∧
      a.eval b = c.eval b ∧
      a ≠ c := by
  let a : ℤ[X] := C n * X + C (n + b)
  let c : ℤ[X] := C (n + 1) * X + C n
  have ha0 : a.coeff 0 = n + b := by
    simp only [a, coeff_add, coeff_C_mul, coeff_X_zero, mul_zero, coeff_C_zero, zero_add]
  have ha1 : a.coeff 1 = n := by
    simp only [a, coeff_add, coeff_C_mul, coeff_X_one, mul_one, coeff_C_succ, add_zero]
  have hc0 : c.coeff 0 = n := by
    simp only [c, coeff_add, coeff_C_mul, coeff_X_zero, mul_zero, coeff_C_zero, zero_add]
  have hc1 : c.coeff 1 = n + 1 := by
    simp only [c, coeff_add, coeff_C_mul, coeff_X_one, mul_one, coeff_C_succ, add_zero]
  have ha_ne : a ≠ 0 := by
    intro h0
    have h0' : a.coeff 0 = 0 := by rw [h0, coeff_zero]
    have h1' : a.coeff 1 = 0 := by rw [h0, coeff_zero]
    omega
  have hc_ne : c ≠ 0 := by
    intro h0
    have h0' : c.coeff 0 = 0 := by rw [h0, coeff_zero]
    have h1' : c.coeff 1 = 0 := by rw [h0, coeff_zero]
    omega
  have ha_deg : a.natDegree ≤ 1 := by
    dsimp [a]
    compute_degree!
  have hc_deg : c.natDegree ≤ 1 := by
    dsimp [c]
    compute_degree!
  have ha_mem : ∀ i ≤ a.natDegree, a.coeff i ∈ Set.Ico n (n + (b + 1)) := by
    intro i hi
    have hi1 : i ≤ 1 := hi.trans ha_deg
    rw [Set.mem_Ico]
    rcases i with _ | _ | k
    · rw [ha0]; omega
    · rw [ha1]; omega
    · omega
  have hc_mem : ∀ i ≤ c.natDegree, c.coeff i ∈ Set.Ico n (n + (b + 1)) := by
    intro i hi
    have hi1 : i ≤ 1 := hi.trans hc_deg
    rw [Set.mem_Ico]
    rcases i with _ | _ | k
    · rw [hc0]; omega
    · rw [hc1]; omega
    · omega
  have heval : a.eval b = c.eval b := by
    simp only [a, c, eval_add, eval_mul, eval_C, eval_X]
    ring
  have hne : a ≠ c := by
    intro heq
    have h0eq : a.coeff 0 = c.coeff 0 := congrArg (fun p ↦ p.coeff 0) heq
    omega
  exact ⟨a, c, (PaperLib.Polynomial.hasCoeffsIn_def _ _).mpr ⟨ha_ne, ha_mem⟩,
    (PaperLib.Polynomial.hasCoeffsIn_def _ _).mpr ⟨hc_ne, hc_mem⟩, heval, hne⟩

end Witnesses

end PaperLib.Polynomial
