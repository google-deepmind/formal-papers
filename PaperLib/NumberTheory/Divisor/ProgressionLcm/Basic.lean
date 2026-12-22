module

public import PaperLib.NumberTheory.Sieve.BombieriVinogradov

/-!
# Least Common Multiples of Arithmetic Progressions and Farhi's Lower Bound

This module defines the least common multiple of a finite arithmetic progression on `ℕ` and `ℤ`,
the coprime reciprocal mean governing the Bateman–Kalb–Stenger asymptotic growth constant, and the
progression Chebyshev prime-logarithm function, together with their core arithmetic API and Farhi's
unconditional exponential lower bound, proved under standard Lean axioms.

## Main definitions

- `PaperLib.Nat.progressionLcm`: least common multiple
  $L_{a,b,n} = \mathrm{lcm}(a, a + b, \dots, a + nb)$ with divisibility, monotonicity, coprimality,
  and $p$-adic valuation APIs.
- `PaperLib.Nat.coprimeRecipMean`: mean reciprocal
  $M(r) = \frac{1}{\varphi(r)} \sum_{\substack{1 \le i \le r \\ \gcd(i, r) = 1}} \frac{1}{i}$ of
  reduced residues modulo $r$.
- `PaperLib.Int.progressionLcm`, `PaperLib.Int.progressionLcmIcc`: $0$-indexed and $1$-indexed
  integer-parameter progression least common multiples.
- `PaperLib.Chebyshev.thetaProgression`: progression Chebyshev prime-logarithm function
  $\theta(x; k, \ell)$.

## Main results

- `PaperLib.Nat.prod_progression_dvd_factorial_mul_progressionLcm`,
  `PaperLib.Nat.mul_pow_pred_le_progressionLcm`, `PaperLib.Nat.mul_zpow_sub_one_le_progressionLcm`:
  Farhi's $p$-adic divisibility lemma and universal exponential lower bound
  $L_{a,b,n} \ge a (b + 1)^{n - 1}$.
- `PaperLib.Chebyshev.thetaProgression_le_thetaIntMod`,
  `PaperLib.Chebyshev.thetaProgression_eq_thetaIntMod_of_lt`,
  `PaperLib.Chebyshev.thetaProgression_eq_thetaMod_of_lt`,
  `PaperLib.Chebyshev.thetaProgression_le_log_progressionLcm`: comparison bridges to
  `Chebyshev.thetaIntMod`, `Chebyshev.thetaMod`, and $\log L_{\ell, k, n}$.

## References

- B. Farhi, *Nontrivial lower bounds for the least common multiple of some finite sequences of
  integers*, J. Number Theory **125** (2007), 393–411, `doi:10.1016/j.jnt.2006.10.017`.
- P. Bateman, J. Kalb, and A. Stenger, *A Limit Involving Least Common Multiples: 10797*,
  Amer. Math. Monthly **109** (2002), 393–394, `doi:10.2307/2695513`.
- M. Nair, *On Chebyshev-Type Inequalities for Primes*, Amer. Math. Monthly **89** (1982),
  126–129, `doi:10.1080/00029890.1982.11995398`.
* István Miklós, Logan Post, *Superpolynomial period lengths of the winning positions in the
  subtraction game*, arXiv:2312.02426 (2023) (source licensed under CC BY 4.0).
-/

public section

open Finset

namespace PaperLib

namespace Nat

/-! ### Least common multiple of a natural-number arithmetic progression -/

/-- Least common multiple $L_{a,b,n} = \mathrm{lcm}(a, a + b, \dots, a + nb)$ of the arithmetic
progression with initial term $a$, common difference $b$, and $n + 1$ terms. -/
def progressionLcm (a b n : ℕ) : ℕ :=
  (Finset.range (n + 1)).lcm fun j ↦ a + j * b

/-- Definitional formula for `PaperLib.Nat.progressionLcm`. -/
theorem progressionLcm_def (a b n : ℕ) :
    progressionLcm a b n = (Finset.range (n + 1)).lcm fun j ↦ a + j * b := by
  unfold progressionLcm
  rfl

@[simp]
theorem progressionLcm_zero_right (a b : ℕ) : progressionLcm a b 0 = a := by
  simp [progressionLcm_def]

/-- Step recurrence for `PaperLib.Nat.progressionLcm`. -/
theorem progressionLcm_succ (a b n : ℕ) :
    progressionLcm a b (n + 1) = Nat.lcm (progressionLcm a b n) (a + (n + 1) * b) := by
  rw [progressionLcm_def, progressionLcm_def, Finset.range_add_one, Finset.lcm_insert]
  exact Nat.lcm_comm _ _

@[simp]
theorem progressionLcm_zero_left (b n : ℕ) : progressionLcm 0 b n = 0 := by
  rw [progressionLcm_def, Finset.lcm_eq_zero_iff]
  exact ⟨0, Finset.mem_range.mpr (Nat.succ_pos n), by simp⟩

@[simp]
theorem progressionLcm_zero_step (a n : ℕ) : progressionLcm a 0 n = a := by
  induction n with
  | zero => simp
  | succ n ih => simp [progressionLcm_succ, ih]

/-- For $a = b = 1$, `PaperLib.Nat.progressionLcm 1 1 n` is $\mathrm{lcm}(1, 2, \dots, n + 1)$. -/
theorem progressionLcm_one_one (n : ℕ) :
    progressionLcm 1 1 n = (Finset.Icc 1 (n + 1)).lcm id := by
  rw [progressionLcm_def]
  have himg : Finset.Icc 1 (n + 1) = (Finset.range (n + 1)).image (fun j ↦ 1 + j * 1) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · intro ⟨h1, h2⟩
      exact ⟨k - 1, by omega, by omega⟩
    · rintro ⟨j, hj, rfl⟩
      omega
  rw [himg, Finset.lcm_image]
  rfl

/-- Concrete evaluation witness $\mathrm{lcm}(1, 3, 5) = 15$. -/
theorem progressionLcm_one_two_two : progressionLcm 1 2 2 = 15 := by
  rw [progressionLcm_succ, progressionLcm_succ, progressionLcm_zero_right]
  decide

/-- Positivity of `PaperLib.Nat.progressionLcm` when the initial term $a$ is positive. -/
theorem progressionLcm_pos {a b n : ℕ} (ha : 0 < a) : 0 < progressionLcm a b n := by
  rw [Nat.pos_iff_ne_zero, progressionLcm_def, Finset.lcm_ne_zero_iff]
  intro j _
  omega

/-- Nonvanishing of `PaperLib.Nat.progressionLcm` when the initial term $a$ is positive. -/
theorem progressionLcm_ne_zero {a b n : ℕ} (ha : 0 < a) : progressionLcm a b n ≠ 0 :=
  (progressionLcm_pos ha).ne'

/-- Every progression term $a + jb$ with $j \le n$ divides $L_{a,b,n}$. -/
theorem dvd_progressionLcm {a b n j : ℕ} (hj : j ≤ n) :
    a + j * b ∣ progressionLcm a b n := by
  rw [progressionLcm_def]
  exact Finset.dvd_lcm (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))

/-- Universal divisibility characterization of `PaperLib.Nat.progressionLcm`. -/
theorem progressionLcm_dvd_iff {a b n m : ℕ} :
    progressionLcm a b n ∣ m ↔ ∀ j ≤ n, a + j * b ∣ m := by
  rw [progressionLcm_def, Finset.lcm_dvd_iff]
  simp only [Finset.mem_range, Nat.lt_succ_iff]

/-- Divisibility monotonicity of `PaperLib.Nat.progressionLcm` in the length $n$. -/
theorem progressionLcm_dvd_progressionLcm {a b m n : ℕ} (hmn : m ≤ n) :
    progressionLcm a b m ∣ progressionLcm a b n := by
  rw [progressionLcm_def, progressionLcm_def]
  exact Finset.lcm_mono (Finset.range_mono (Nat.succ_le_succ hmn))

/-- Order monotonicity of `PaperLib.Nat.progressionLcm` in the length $n$. -/
theorem progressionLcm_mono {a b m n : ℕ} (hmn : m ≤ n) :
    progressionLcm a b m ≤ progressionLcm a b n := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  · exact Nat.le_of_dvd (progressionLcm_pos ha) (progressionLcm_dvd_progressionLcm hmn)

/-- If $\gcd(a, b) = 1$, then $b$ is coprime to $L_{a,b,n}$. -/
theorem coprime_progressionLcm_of_coprime {a b n : ℕ} (hab : a.Coprime b) :
    b.Coprime (progressionLcm a b n) := by
  induction n with
  | zero => simpa using hab.symm
  | succ n ih =>
    rw [progressionLcm_succ]
    have hterm : b.Coprime (a + (n + 1) * b) := by
      rw [Nat.Coprime, Nat.mul_comm (n + 1) b, Nat.gcd_add_mul_left_right]
      exact hab.symm
    exact (ih.mul_right hterm).coprime_dvd_right (Nat.lcm_dvd_mul _ _)

/-- A prime $p$ divides $L_{a,b,n}$ if and only if $p$ divides some term $a + jb$ ($j \le n$). -/
theorem prime_dvd_progressionLcm_iff {a b n p : ℕ} (hp : p.Prime) :
    p ∣ progressionLcm a b n ↔ ∃ j ≤ n, p ∣ a + j * b := by
  constructor
  · intro hdvd
    induction n with
    | zero =>
      rw [progressionLcm_zero_right] at hdvd
      exact ⟨0, le_rfl, by simpa using hdvd⟩
    | succ n ih =>
      rw [progressionLcm_succ] at hdvd
      have hmul : p ∣ progressionLcm a b n * (a + (n + 1) * b) :=
        dvd_trans hdvd (Nat.lcm_dvd_mul _ _)
      rcases hp.dvd_mul.mp hmul with h1 | h2
      · obtain ⟨j, hj, hjp⟩ := ih h1
        exact ⟨j, Nat.le_succ_of_le hj, hjp⟩
      · exact ⟨n + 1, le_rfl, h2⟩
  · rintro ⟨j, hj, hjp⟩
    exact dvd_trans hjp (dvd_progressionLcm hj)

/-- For prime $p$ and $a > 0$, the $p$-adic valuation of $L_{a,b,n}$ is the supremum of
$v_p(a + jb)$ over $0 \le j \le n$. -/
theorem padicValNat_progressionLcm_eq_sup {a b n p : ℕ} (hp : p.Prime) (ha : 0 < a) :
    padicValNat p (progressionLcm a b n) =
      (Finset.range (n + 1)).sup fun j ↦ padicValNat p (a + j * b) := by
  have hval : ∀ m : ℕ, padicValNat p m = m.factorization p := fun m ↦ by
    rw [Nat.padicValNat_def, Nat.factorization_def m hp]
  simp_rw [hval]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [progressionLcm_succ, Finset.range_add_one, Finset.sup_insert, sup_comm]
    rw [Nat.factorization_lcm (progressionLcm_ne_zero ha) (by omega), Finsupp.sup_apply, ih]

/-- For $a > 0$ and $j \le n$, the $p$-adic valuation of $a + jb$ is bounded by that of
$L_{a,b,n}$. -/
theorem le_padicValNat_progressionLcm {a b n j p : ℕ} (ha : 0 < a) (hj : j ≤ n) :
    padicValNat p (a + j * b) ≤ padicValNat p (progressionLcm a b n) := by
  rcases eq_or_ne p 1 with rfl | hp1
  · simp [Nat.padicValNat_def]
  · rw [Nat.padicValNat_def, Nat.padicValNat_def,
      ← Nat.pow_dvd_iff_le_multiplicity hp1 (progressionLcm_ne_zero ha)]
    exact dvd_trans (pow_multiplicity_dvd p (a + j * b)) (dvd_progressionLcm hj)

/-- Upper bound on $v_p(L_{a,b,n})$ from a uniform upper bound on $v_p(a + jb)$ ($j \le n$). -/
theorem padicValNat_progressionLcm_le {a b n p k : ℕ} (hp : p.Prime)
    (h : ∀ j ≤ n, padicValNat p (a + j * b) ≤ k) :
    padicValNat p (progressionLcm a b n) ≤ k := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp [Nat.padicValNat_def]
  · rw [padicValNat_progressionLcm_eq_sup hp ha]
    exact Finset.sup_le fun j hj ↦ h j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))

/-- For any prime $p$, the $p$-adic valuation of $L_{a,b,n}$ is attained at some term
$a + jb$ ($j \le n$). -/
theorem exists_padicValNat_progressionLcm_eq {a b n p : ℕ} (hp : p.Prime) :
    ∃ j ≤ n, padicValNat p (progressionLcm a b n) = padicValNat p (a + j * b) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · exact ⟨0, Nat.zero_le n, by simp⟩
  · have hne : (Finset.range (n + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩
    obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image (Finset.range (n + 1))
      (fun j ↦ padicValNat p (a + j * b)) hne
    refine ⟨j, Nat.lt_succ_iff.mp (Finset.mem_range.mp hj), ?_⟩
    rw [padicValNat_progressionLcm_eq_sup hp ha]
    exact le_antisymm (Finset.sup_le hmax)
      (Finset.le_sup (f := fun i ↦ padicValNat p (a + i * b)) hj)

/-- For prime $p$ and $a > 0$, the exact $p$-power dividing $L_{a,b,n}$ is at most $a + nb$. -/
theorem pow_padicValNat_progressionLcm_le {a b n p : ℕ} (hp : p.Prime) (ha : 0 < a) :
    p ^ padicValNat p (progressionLcm a b n) ≤ a + n * b := by
  obtain ⟨j, hj, heq⟩ := exists_padicValNat_progressionLcm_eq (a := a) (b := b) (n := n) hp
  rw [heq, Nat.padicValNat_def]
  have h1 : p ^ multiplicity p (a + j * b) ≤ a + j * b :=
    Nat.le_of_dvd (by omega) (pow_multiplicity_dvd p (a + j * b))
  exact le_trans h1 (Nat.add_le_add_left (Nat.mul_le_mul_right b hj) a)

/-! ### Coprime reciprocal mean -/

/-- The coprime reciprocal mean
$M(r) = \frac{1}{\varphi(r)} \sum_{\substack{1 \le i \le r \\ \gcd(i, r) = 1}} \frac{1}{i}$. -/
noncomputable def coprimeRecipMean (r : ℕ) : ℝ :=
  ((r.totient : ℝ)⁻¹) * ∑ i ∈ (Finset.Icc 1 r).filter (Nat.Coprime · r), (i : ℝ)⁻¹

/-- Definitional formula for `PaperLib.Nat.coprimeRecipMean`. -/
theorem coprimeRecipMean_def (r : ℕ) :
    coprimeRecipMean r =
      ((r.totient : ℝ)⁻¹) * ∑ i ∈ (Finset.Icc 1 r).filter (Nat.Coprime · r), (i : ℝ)⁻¹ := by
  unfold coprimeRecipMean
  rfl

@[simp]
theorem coprimeRecipMean_zero : coprimeRecipMean 0 = 0 := by
  simp [coprimeRecipMean_def]

@[simp]
theorem coprimeRecipMean_one : coprimeRecipMean 1 = 1 := by
  simp [coprimeRecipMean_def]

/-- Exact evaluation witness $M(2) = 1$. -/
theorem coprimeRecipMean_two : coprimeRecipMean 2 = 1 := by
  have hset : (Finset.Icc 1 2).filter (Nat.Coprime · 2) = {1} := by decide
  rw [coprimeRecipMean_def, hset]
  norm_num [Nat.totient_two]

/-- Exact evaluation witness $M(3) = 3/4$. -/
theorem coprimeRecipMean_three : coprimeRecipMean 3 = 3 / 4 := by
  have hset : (Finset.Icc 1 3).filter (Nat.Coprime · 3) = {1, 2} := by decide
  have htot : Nat.totient 3 = 2 := by decide
  rw [coprimeRecipMean_def, hset, htot]
  norm_num

private lemma filter_coprime_Icc_eq_range {r : ℕ} (hr : 2 ≤ r) :
    (Finset.Icc 1 r).filter (Nat.Coprime · r) = (Finset.range r).filter (Nat.Coprime · r) := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
  constructor
  · rintro ⟨⟨_, hir⟩, hcop⟩
    refine ⟨lt_of_le_of_ne hir ?_, hcop⟩
    intro heq
    rw [heq] at hcop
    have h1 : r = 1 := by simpa using hcop
    omega
  · rintro ⟨hir, hcop⟩
    refine ⟨⟨?_, le_of_lt hir⟩, hcop⟩
    by_contra hi0
    have hi : i = 0 := by omega
    rw [hi] at hcop
    have h1 : r = 1 := by simpa using hcop
    omega

/-- For $r \ge 2$, the coprime reciprocal mean equals the average over $0 \le i < r$ with
$\gcd(i, r) = 1$. -/
theorem coprimeRecipMean_eq_sum_range {r : ℕ} (hr : 2 ≤ r) :
    coprimeRecipMean r =
      ((r.totient : ℝ)⁻¹) * ∑ i ∈ (Finset.range r).filter (Nat.Coprime · r), (i : ℝ)⁻¹ := by
  rw [coprimeRecipMean_def, filter_coprime_Icc_eq_range hr]

/-- For a prime $p$, $M(p) = \frac{1}{p - 1} \sum_{i = 1}^{p - 1} \frac{1}{i}$. -/
theorem coprimeRecipMean_prime {p : ℕ} (hp : p.Prime) :
    coprimeRecipMean p = ((p - 1 : ℝ)⁻¹) * ∑ i ∈ Finset.Ico 1 p, (i : ℝ)⁻¹ := by
  rw [coprimeRecipMean_def, Nat.totient_prime hp, Nat.cast_sub hp.one_le, Nat.cast_one]
  congr 1
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext i
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]
  constructor
  · rintro ⟨⟨h1, hle⟩, hcop⟩
    refine ⟨h1, lt_of_le_of_ne hle ?_⟩
    intro heq
    rw [heq] at hcop
    have hp1 : p = 1 := by simpa using hcop
    exact hp.ne_one hp1
  · rintro ⟨h1, hlt⟩
    refine ⟨⟨h1, le_of_lt hlt⟩, ?_⟩
    exact (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) hlt)).symm

private lemma card_filter_coprime_Icc {r : ℕ} (hr : 0 < r) :
    ((Finset.Icc 1 r).filter (Nat.Coprime · r)).card = r.totient := by
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hr) with rfl | hr2
  · decide
  · rw [filter_coprime_Icc_eq_range hr2, Nat.totient_eq_card_coprime]
    congr 1
    ext i
    simp [Nat.coprime_comm]

/-- Positivity of `PaperLib.Nat.coprimeRecipMean` for every $r > 0$. -/
theorem coprimeRecipMean_pos {r : ℕ} (hr : 0 < r) : 0 < coprimeRecipMean r := by
  rw [coprimeRecipMean_def]
  have htot : (0 : ℝ) < r.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hr)
  have h1mem : 1 ∈ (Finset.Icc 1 r).filter (Nat.Coprime · r) := by
    simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨le_rfl, hr⟩, Nat.coprime_one_left r⟩
  have hsum : (0 : ℝ) < ∑ i ∈ (Finset.Icc 1 r).filter (Nat.Coprime · r), (i : ℝ)⁻¹ :=
    Finset.sum_pos' (fun i _ ↦ inv_nonneg.mpr (Nat.cast_nonneg i)) ⟨1, h1mem, by norm_num⟩
  exact mul_pos (inv_pos.mpr htot) hsum

/-- Upper bound $M(r) \le 1$ for every $r \in \mathbb{N}$. -/
theorem coprimeRecipMean_le_one (r : ℕ) : coprimeRecipMean r ≤ 1 := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  · rw [coprimeRecipMean_def]
    have htot : (0 : ℝ) < r.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hr)
    have hsum :
        ∑ i ∈ (Finset.Icc 1 r).filter (Nat.Coprime · r), (i : ℝ)⁻¹ ≤ (r.totient : ℝ) := by
      calc
        ∑ i ∈ (Finset.Icc 1 r).filter (Nat.Coprime · r), (i : ℝ)⁻¹
            ≤ ∑ _i ∈ (Finset.Icc 1 r).filter (Nat.Coprime · r), (1 : ℝ) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hi1 : (1 : ℝ) ≤ i :=
            Nat.one_le_cast.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1).1
          exact inv_le_one_of_one_le₀ hi1
        _ = (r.totient : ℝ) := by
          simp [card_filter_coprime_Icc hr]
    calc
      ((r.totient : ℝ)⁻¹) * ∑ i ∈ (Finset.Icc 1 r).filter (Nat.Coprime · r), (i : ℝ)⁻¹
          ≤ ((r.totient : ℝ)⁻¹) * (r.totient : ℝ) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr htot.le)
      _ = 1 := inv_mul_cancel₀ htot.ne'

/-! ### Farhi's universal lower bound -/

private lemma prod_Ico_sub_eq_factorial {m j₀ : ℕ} (hm : m ≤ j₀) :
    (∏ j ∈ Finset.Ico m j₀, (j₀ - j)) = (j₀ - m).factorial := by
  have hbij :
      (∏ j ∈ Finset.Ico m j₀, (j₀ - j)) = ∏ k ∈ Finset.range (j₀ - m), (k + 1) := by
    refine Finset.prod_bij (fun j _ ↦ j₀ - j - 1) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_Ico] at hj
      exact Finset.mem_range.mpr (by omega)
    · intro j₁ hj₁ j₂ hj₂ heq
      simp only [Finset.mem_Ico] at hj₁ hj₂
      omega
    · intro k hk
      simp only [Finset.mem_range] at hk
      exact ⟨j₀ - (k + 1), Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro j hj
      simp only [Finset.mem_Ico] at hj
      omega
  rw [hbij, Finset.prod_range_add_one_eq_factorial]

private lemma prod_Ioc_sub_eq_factorial {j₀ n : ℕ} (hn : j₀ ≤ n) :
    (∏ j ∈ Finset.Ioc j₀ n, (j - j₀)) = (n - j₀).factorial := by
  have hbij :
      (∏ j ∈ Finset.Ioc j₀ n, (j - j₀)) = ∏ k ∈ Finset.range (n - j₀), (k + 1) := by
    refine Finset.prod_bij (fun j _ ↦ j - j₀ - 1) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_Ioc] at hj
      exact Finset.mem_range.mpr (by omega)
    · intro j₁ hj₁ j₂ hj₂ heq
      simp only [Finset.mem_Ioc] at hj₁ hj₂
      omega
    · intro k hk
      simp only [Finset.mem_range] at hk
      exact ⟨j₀ + k + 1, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro j hj
      simp only [Finset.mem_Ioc] at hj
      omega
  rw [hbij, Finset.prod_range_add_one_eq_factorial]

private lemma prod_erase_natAbs_sub_eq_factorial_mul {n r j₀ : ℕ} (hlo : n - r ≤ j₀)
    (hhi : j₀ ≤ n) :
    (∏ j ∈ (Finset.Icc (n - r) n).erase j₀, ((j : ℤ) - (j₀ : ℤ)).natAbs) =
      (j₀ - (n - r)).factorial * (n - j₀).factorial := by
  have hsplit : (Finset.Icc (n - r) n).erase j₀ = Finset.Ico (n - r) j₀ ∪ Finset.Ioc j₀ n := by
    ext j
    simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico, Finset.mem_Ioc]
    omega
  have hdisj : Disjoint (Finset.Ico (n - r) j₀) (Finset.Ioc j₀ n) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    simp only [Finset.mem_Ico, Finset.mem_Ioc] at hj1 hj2
    omega
  rw [hsplit, Finset.prod_union hdisj]
  have h1 :
      ∏ j ∈ Finset.Ico (n - r) j₀, ((j : ℤ) - (j₀ : ℤ)).natAbs =
        ∏ j ∈ Finset.Ico (n - r) j₀, (j₀ - j) := by
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hlt : j < j₀ := (Finset.mem_Ico.mp hj).2
    omega
  have h2 :
      ∏ j ∈ Finset.Ioc j₀ n, ((j : ℤ) - (j₀ : ℤ)).natAbs =
        ∏ j ∈ Finset.Ioc j₀ n, (j - j₀) := by
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hlt : j₀ < j := (Finset.mem_Ioc.mp hj).1
    omega
  rw [h1, h2, prod_Ico_sub_eq_factorial hlo, prod_Ioc_sub_eq_factorial hhi]

/-- Farhi's $p$-adic divisibility lemma: for coprime $a, b \in \mathbb{N}$ with $a > 0$ and
$r \le n$, the trailing block product $\prod_{j = n - r}^n (a + jb)$ divides $r! \, L_{a,b,n}$. -/
theorem prod_progression_dvd_factorial_mul_progressionLcm {a b n r : ℕ} (ha : 0 < a)
    (hab : a.Coprime b) (hr : r ≤ n) :
    (∏ j ∈ Finset.Icc (n - r) n, (a + j * b)) ∣ r.factorial * progressionLcm a b n := by
  have hPne : (∏ j ∈ Finset.Icc (n - r) n, (a + j * b)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ by omega
  have hQne : r.factorial * progressionLcm a b n ≠ 0 :=
    mul_ne_zero (Nat.factorial_ne_zero r) (progressionLcm_ne_zero ha)
  rw [← Nat.factorization_prime_le_iff_dvd hPne hQne]
  intro p hp
  rw [Nat.factorization_prod_apply (fun j _ ↦ by omega),
    Nat.factorization_mul (Nat.factorial_ne_zero r) (progressionLcm_ne_zero ha),
    add_apply]
  have hne : (Finset.Icc (n - r) n).Nonempty := ⟨n, Finset.mem_Icc.mpr ⟨Nat.sub_le n r, le_rfl⟩⟩
  obtain ⟨j₀, hj₀, hmax⟩ := Finset.exists_max_image (Finset.Icc (n - r) n)
    (fun j ↦ (a + j * b).factorization p) hne
  have hj₀_bounds := Finset.mem_Icc.mp hj₀
  rw [← Finset.add_sum_erase _ _ hj₀, add_comm]
  refine Nat.add_le_add ?_ ?_
  · have hterm_le : ∀ j ∈ (Finset.Icc (n - r) n).erase j₀,
        (a + j * b).factorization p ≤ (((j : ℤ) - (j₀ : ℤ)).natAbs).factorization p := by
      intro j hj
      have hne_j : j ≠ j₀ := (Finset.mem_erase.mp hj).1
      have hj_mem : j ∈ Finset.Icc (n - r) n := (Finset.mem_erase.mp hj).2
      set e := (a + j * b).factorization p
      rcases Nat.eq_zero_or_pos e with he0 | hepos
      · exact he0 ▸ Nat.zero_le _
      · have hdvd_j : p ^ e ∣ a + j * b := Nat.ordProj_dvd (a + j * b) p
        have hle_j₀ : e ≤ (a + j₀ * b).factorization p := hmax j hj_mem
        have hdvd_j₀ : p ^ e ∣ a + j₀ * b :=
          dvd_trans (Nat.pow_dvd_pow p hle_j₀) (Nat.ordProj_dvd (a + j₀ * b) p)
        have hp_dvd_j : p ∣ a + j * b := dvd_trans (dvd_pow_self p (Nat.ne_of_gt hepos)) hdvd_j
        have hnot_dvd_b : ¬ p ∣ b := by
          intro hpb
          have hpa : p ∣ a := (Nat.dvd_add_left (dvd_mul_of_dvd_right hpb j)).mp hp_dvd_j
          exact hp.not_dvd_one (by simpa [hab.gcd_eq_one] using Nat.dvd_gcd hpa hpb)
        have hcop_pe : (p ^ e).Coprime b := (hp.coprime_iff_not_dvd.mpr hnot_dvd_b).pow_left e
        have hdvd_dist_mul : p ^ e ∣ ((j : ℤ) - (j₀ : ℤ)).natAbs * b := by
          rcases le_total j j₀ with hle | hle
          · have hnat : ((j : ℤ) - (j₀ : ℤ)).natAbs = j₀ - j := by omega
            have hsub : (a + j₀ * b) - (a + j * b) = (j₀ - j) * b := by
              rw [Nat.sub_mul]
              omega
            rw [hnat, ← hsub]
            exact Nat.dvd_sub hdvd_j₀ hdvd_j
          · have hnat : ((j : ℤ) - (j₀ : ℤ)).natAbs = j - j₀ := by omega
            have hsub : (a + j * b) - (a + j₀ * b) = (j - j₀) * b := by
              rw [Nat.sub_mul]
              omega
            rw [hnat, ← hsub]
            exact Nat.dvd_sub hdvd_j hdvd_j₀
        have hdvd_dist : p ^ e ∣ ((j : ℤ) - (j₀ : ℤ)).natAbs :=
          hcop_pe.dvd_of_dvd_mul_right hdvd_dist_mul
        have hdist_ne : ((j : ℤ) - (j₀ : ℤ)).natAbs ≠ 0 := by omega
        exact (hp.pow_dvd_iff_le_factorization hdist_ne).mp hdvd_dist
    have hnz : ∀ j ∈ (Finset.Icc (n - r) n).erase j₀, ((j : ℤ) - (j₀ : ℤ)).natAbs ≠ 0 := by
      intro j hj
      have hne_j : j ≠ j₀ := (Finset.mem_erase.mp hj).1
      omega
    calc
      ∑ j ∈ (Finset.Icc (n - r) n).erase j₀, (a + j * b).factorization p
          ≤ ∑ j ∈ (Finset.Icc (n - r) n).erase j₀, (((j : ℤ) - (j₀ : ℤ)).natAbs).factorization p :=
        Finset.sum_le_sum hterm_le
      _ = (∏ j ∈ (Finset.Icc (n - r) n).erase j₀, ((j : ℤ) - (j₀ : ℤ)).natAbs).factorization p := by
        rw [Nat.factorization_prod_apply hnz]
      _ = ((j₀ - (n - r)).factorial * (n - j₀).factorial).factorization p := by
        rw [prod_erase_natAbs_sub_eq_factorial_mul hj₀_bounds.1 hj₀_bounds.2]
      _ ≤ r.factorial.factorization p := by
        have hdvd_fac : (j₀ - (n - r)).factorial * (n - j₀).factorial ∣ r.factorial := by
          convert Nat.factorial_mul_factorial_dvd_factorial_add (j₀ - (n - r)) (n - j₀) using 2
          omega
        exact (Nat.factorization_le_iff_dvd
          (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
          (Nat.factorial_ne_zero r)).mpr hdvd_fac p
  · exact (Nat.factorization_le_iff_dvd (by omega) (progressionLcm_ne_zero ha)).mpr
      (dvd_progressionLcm hj₀_bounds.2) p

private lemma prod_Icc_id_eq_mul_choose_mul_factorial {n r : ℕ} (hn : 1 ≤ n) (hr : r ≤ n - 1) :
    (∏ j ∈ Finset.Icc (n - r) n, j) = n * (n - 1).choose r * r.factorial := by
  have h1 : (n - 1 - r) + 1 = n - r := by omega
  have h2 : 1 ≤ n - r := by omega
  have h3 : n - r ≤ n + 1 := by omega
  have hprod : (n - 1 - r).factorial * (∏ j ∈ Finset.Icc (n - r) n, j) = n.factorial := by
    have hIcc : Finset.Icc (n - r) n = Finset.Ico (n - r) (n + 1) := rfl
    rw [hIcc, ← Finset.prod_Ico_id_eq_factorial (n - 1 - r), h1,
      Finset.prod_Ico_consecutive _ h2 h3, Finset.prod_Ico_id_eq_factorial n]
  have hrhs : (n - 1 - r).factorial * (n * (n - 1).choose r * r.factorial) = n.factorial := by
    calc
      (n - 1 - r).factorial * (n * (n - 1).choose r * r.factorial)
          = n * ((n - 1).choose r * r.factorial * (n - 1 - r).factorial) := by ring
      _ = n * (n - 1).factorial := by rw [Nat.choose_mul_factorial_mul_factorial hr]
      _ = n.factorial := Nat.mul_factorial_pred (by omega)
  exact Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos (n - 1 - r)) (hprod.trans hrhs.symm)

private lemma one_add_pow_ge_quad {u : ℝ} (hu : 0 ≤ u) (m : ℕ) :
    1 + (m : ℝ) * u + (m : ℝ) * ((m : ℝ) - 1) / 2 * u ^ 2 ≤ (1 + u) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1u : 0 ≤ 1 + u := by linarith
    have hm : 0 ≤ (m : ℝ) * ((m : ℝ) - 1) := by
      rcases Nat.eq_zero_or_pos m with rfl | hmpos
      · simp
      · have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hmpos
        nlinarith
    have hstep := mul_le_mul_of_nonneg_left ih h1u
    have hcub : 0 ≤ (m : ℝ) * ((m : ℝ) - 1) / 2 * u ^ 3 := by
      have hu3 : 0 ≤ u ^ 3 := pow_nonneg hu 3
      nlinarith
    push_cast
    rw [_root_.pow_succ' (1 + u) m]
    nlinarith

private lemma farhi_beta_mul_pow_le {a b n : ℕ} (ha : 0 < a) (hn : 1 ≤ n) (hab : a.Coprime b) :
    ((b : ℝ) + (a : ℝ) / n) * ((b : ℝ) + (a : ℝ) / n + 1) ^ (n - 1) ≤
      (progressionLcm a b n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set β : ℝ := (b : ℝ) + (a : ℝ) / n
  have hterm_ge : ∀ r < n,
      (n : ℝ) * ((n - 1).choose r : ℝ) * β ^ (r + 1) ≤ (progressionLcm a b n : ℝ) := by
    intro r hr
    have hr_le : r ≤ n - 1 := by omega
    have hdvd := prod_progression_dvd_factorial_mul_progressionLcm (n := n) (r := r) ha hab
      (by omega)
    have hle_nat : (∏ j ∈ Finset.Icc (n - r) n, (a + j * b)) ≤
        r.factorial * progressionLcm a b n :=
      Nat.le_of_dvd (mul_pos (Nat.factorial_pos r) (progressionLcm_pos ha)) hdvd
    have hle_real : (∏ j ∈ Finset.Icc (n - r) n, ((a : ℝ) + (j : ℝ) * (b : ℝ))) ≤
        (r.factorial : ℝ) * (progressionLcm a b n : ℝ) := by
      exact_mod_cast hle_nat
    have hprod_ge :
        (∏ j ∈ Finset.Icc (n - r) n, ((j : ℝ) * β)) ≤
          ∏ j ∈ Finset.Icc (n - r) n, ((a : ℝ) + (j : ℝ) * (b : ℝ)) := by
      gcongr with j hj
      have hjn : (j : ℝ) ≤ n := Nat.cast_le.mpr (Finset.mem_Icc.mp hj).2
      have hdiv : (j : ℝ) / n ≤ 1 := (div_le_one hn_pos).mpr hjn
      have ha_nonneg : (0 : ℝ) ≤ a := Nat.cast_nonneg a
      have hja : (j : ℝ) * ((a : ℝ) / n) ≤ (a : ℝ) := by
        calc
          (j : ℝ) * ((a : ℝ) / n) = (a : ℝ) * ((j : ℝ) / n) := by ring
          _ ≤ (a : ℝ) * 1 := mul_le_mul_of_nonneg_left hdiv ha_nonneg
          _ = a := mul_one _
      dsimp only [β]
      linarith
    have hcard : (Finset.Icc (n - r) n).card = r + 1 := by
      rw [Nat.card_Icc]
      omega
    have hprod_eq :
        (∏ j ∈ Finset.Icc (n - r) n, ((j : ℝ) * β)) =
          (r.factorial : ℝ) * ((n : ℝ) * ((n - 1).choose r : ℝ) * β ^ (r + 1)) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, hcard, ← Nat.cast_prod,
        prod_Icc_id_eq_mul_choose_mul_factorial hn hr_le]
      push_cast
      ring
    have hfac_pos : (0 : ℝ) < r.factorial := Nat.cast_pos.mpr (Nat.factorial_pos r)
    exact le_of_mul_le_mul_left (hprod_eq ▸ hprod_ge.trans hle_real) hfac_pos
  have hsum_le :
      (n : ℝ) * (β * (β + 1) ^ (n - 1)) ≤ (n : ℝ) * (progressionLcm a b n : ℝ) := by
    have hbinom : (β + 1) ^ (n - 1) = ∑ r ∈ Finset.range n, ((n - 1).choose r : ℝ) * β ^ r := by
      have hnr : n = (n - 1) + 1 := by omega
      rw [add_pow, hnr]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      ring
    calc
      (n : ℝ) * (β * (β + 1) ^ (n - 1))
          = ∑ r ∈ Finset.range n, (n : ℝ) * ((n - 1).choose r : ℝ) * β ^ (r + 1) := by
        rw [hbinom, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [_root_.pow_succ]
        ring
      _ ≤ ∑ _r ∈ Finset.range n, (progressionLcm a b n : ℝ) :=
        Finset.sum_le_sum fun r hr ↦ hterm_ge r (Finset.mem_range.mp hr)
      _ = (n : ℝ) * (progressionLcm a b n : ℝ) := by simp
  exact le_of_mul_le_mul_left hsum_le hn_pos

private lemma farhi_poly_lower_bound {n : ℕ} (hn2 : 2 ≤ n) {t : ℝ} (ht : 0 ≤ t) :
    t ≤ (1 / 2 + t / n) * (1 + t / n) ^ (n - 1) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn_ge2 : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn2
  have hquad := one_add_pow_ge_quad (div_nonneg ht hn_pos.le) (n - 1)
  have hcast_pred : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [hcast_pred] at hquad
  have hprod1 := mul_le_mul_of_nonneg_left hquad (by positivity : (0 : ℝ) ≤ 1 / 2 + t / n)
  have hdiff_t : (1 : ℝ) / 2 ≤ ((n : ℝ) + 1) / (2 * n) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hdiff_t2 : (1 : ℝ) / 4 ≤ ((n : ℝ) - 1) * ((n : ℝ) + 2) / (4 * n ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hcub : 0 ≤ ((n : ℝ) - 1) * ((n : ℝ) - 2) / (2 * n ^ 3) * t ^ 3 := by
    have h1 : 0 ≤ (n : ℝ) - 1 := by linarith
    have h2 : 0 ≤ (n : ℝ) - 2 := by linarith
    exact mul_nonneg (div_nonneg (mul_nonneg h1 h2) (by positivity)) (pow_nonneg ht 3)
  have hexpand :
      (1 / 2 + t / n) *
          (1 + ((n : ℝ) - 1) * (t / n) +
            ((n : ℝ) - 1) * (((n : ℝ) - 1) - 1) / 2 * (t / n) ^ 2) =
        1 / 2 + ((n : ℝ) + 1) / (2 * n) * t +
          ((n : ℝ) - 1) * ((n : ℝ) + 2) / (4 * n ^ 2) * t ^ 2 +
          ((n : ℝ) - 1) * ((n : ℝ) - 2) / (2 * n ^ 3) * t ^ 3 := by
    field_simp
    ring
  have hpoly :
      t ≤ (1 / 2 + t / n) *
          (1 + ((n : ℝ) - 1) * (t / n) +
            ((n : ℝ) - 1) * (((n : ℝ) - 1) - 1) / 2 * (t / n) ^ 2) := by
    rw [hexpand]
    nlinarith [sq_nonneg (t - 1), mul_le_mul_of_nonneg_right hdiff_t ht,
      mul_le_mul_of_nonneg_right hdiff_t2 (sq_nonneg t)]
  exact hpoly.trans hprod1

/-- Farhi's universal lower bound: for coprime positive integers $a, b$ and $n \ge 1$,
$a (b + 1)^{n - 1} \le L_{a,b,n}$. -/
theorem mul_pow_pred_le_progressionLcm {a b n : ℕ} (ha : 0 < a) (hb : 0 < b) (hn : 1 ≤ n)
    (hab : a.Coprime b) :
    a * (b + 1) ^ (n - 1) ≤ progressionLcm a b n := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · simpa using
      Nat.le_of_dvd (progressionLcm_pos ha) (dvd_progressionLcm (n := 1) (j := 0) (by omega))
  · suffices hreal : ((a * (b + 1) ^ (n - 1) : ℕ) : ℝ) ≤ (progressionLcm a b n : ℝ) by
      exact_mod_cast hreal
    have hβ_bound := farhi_beta_mul_pow_le ha hn hab
    set β : ℝ := (b : ℝ) + (a : ℝ) / n
    set t : ℝ := (a : ℝ) / ((b : ℝ) + 1)
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hb1_ne : (b : ℝ) + 1 ≠ 0 := by positivity
    have hβ1_eq : β + 1 = ((b : ℝ) + 1) * (1 + t / n) := by
      dsimp only [β, t]
      field_simp [hn_ne, hb1_ne]
      ring
    have hβ_ge : ((b : ℝ) + 1) * (1 / 2 + t / n) ≤ β := by
      have hb1 : (1 : ℝ) ≤ b := Nat.one_le_cast.mpr hb
      have hmul : ((b : ℝ) + 1) * (t / n) = (a : ℝ) / n := by
        dsimp only [t]
        field_simp [hn_ne, hb1_ne]
      dsimp only [β]
      linarith [hmul]
    have hkey := farhi_poly_lower_bound hn2 (by positivity : (0 : ℝ) ≤ t)
    have hpow : ((b : ℝ) + 1) * ((b : ℝ) + 1) ^ (n - 1) = ((b : ℝ) + 1) ^ n := by
      rw [← _root_.pow_succ', Nat.sub_add_cancel hn]
    have ha_eq : (a : ℝ) = ((b : ℝ) + 1) * t := by
      dsimp only [t]
      field_simp
    have hmain : ((a * (b + 1) ^ (n - 1) : ℕ) : ℝ) ≤ β * (β + 1) ^ (n - 1) := by
      calc
        ((a * (b + 1) ^ (n - 1) : ℕ) : ℝ)
            = ((b : ℝ) + 1) ^ n * t := by
          push_cast
          rw [ha_eq, ← hpow]
          ring
        _ ≤ ((b : ℝ) + 1) ^ n * ((1 / 2 + t / n) * (1 + t / n) ^ (n - 1)) :=
          mul_le_mul_of_nonneg_left hkey (by positivity)
        _ = (((b : ℝ) + 1) * (1 / 2 + t / n)) * (((b : ℝ) + 1) * (1 + t / n)) ^ (n - 1) := by
          rw [mul_pow, ← hpow]
          ring
        _ ≤ β * (β + 1) ^ (n - 1) := by
          rw [← hβ1_eq]
          exact mul_le_mul_of_nonneg_right hβ_ge (by positivity)
    exact hmain.trans hβ_bound

/-- Real-valued form of Farhi's lower bound, valid for all $n \in \mathbb{N}$ including $n = 0$. -/
theorem mul_zpow_sub_one_le_progressionLcm {a b n : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : a.Coprime b) :
    (a : ℝ) * ((b : ℝ) + 1) ^ ((n : ℤ) - 1) ≤ (progressionLcm a b n : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [progressionLcm_zero_right, Nat.cast_zero, zero_sub, zpow_neg, zpow_one]
    have hb1 : (1 : ℝ) ≤ (b : ℝ) + 1 := by
      have : (1 : ℝ) ≤ b := Nat.one_le_cast.mpr hb
      linarith
    calc
      (a : ℝ) * ((b : ℝ) + 1)⁻¹ ≤ (a : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ hb1) (Nat.cast_nonneg a)
      _ = (a : ℝ) := mul_one _
  · have hsub : ((n : ℤ) - 1) = ((n - 1 : ℕ) : ℤ) := by omega
    rw [hsub, zpow_natCast]
    exact_mod_cast mul_pow_pred_le_progressionLcm ha hb hn hab

end Nat

namespace Int

/-! ### Integer-parameter progression least common multiples -/

/-- The $0$-indexed integer-parameter progression least common multiple
$L^{\mathbb{Z}}_{a,b,n} = \mathrm{lcm}\{|a + jb| : 0 \le j \le n\}$. -/
def progressionLcm (a b : ℤ) (n : ℕ) : ℕ :=
  (Finset.range (n + 1)).lcm fun j ↦ (a + (j : ℤ) * b).natAbs

/-- Definitional formula for `PaperLib.Int.progressionLcm`. -/
theorem progressionLcm_def (a b : ℤ) (n : ℕ) :
    progressionLcm a b n = (Finset.range (n + 1)).lcm fun j ↦ (a + (j : ℤ) * b).natAbs := by
  unfold progressionLcm
  rfl

@[simp]
theorem progressionLcm_zero_right (a b : ℤ) : progressionLcm a b 0 = a.natAbs := by
  simp [progressionLcm_def]

@[simp]
theorem progressionLcm_natCast (a b : ℕ) (n : ℕ) :
    progressionLcm (a : ℤ) (b : ℤ) n = Nat.progressionLcm a b n := by
  rw [progressionLcm_def, Nat.progressionLcm_def]
  refine Finset.lcm_congr rfl fun j _ ↦ ?_
  exact_mod_cast Int.natAbs_natCast (a + j * b)

/-- Boundary degeneracy witness: the $0$-indexed integer progression at $a = 0, b = 1$ vanishes. -/
theorem progressionLcm_zero_one (n : ℕ) : progressionLcm 0 1 n = 0 := by
  simpa using progressionLcm_natCast 0 1 n

/-- The $1$-indexed integer-parameter progression least common multiple
$L^{\mathrm{Icc}}_{a,b,n} = \mathrm{lcm}\{|a + jb| : 1 \le j \le n\}$. -/
def progressionLcmIcc (a b : ℤ) (n : ℕ) : ℕ :=
  (Finset.Icc 1 n).lcm fun j ↦ (a + (j : ℤ) * b).natAbs

/-- Definitional formula for `PaperLib.Int.progressionLcmIcc`. -/
theorem progressionLcmIcc_def (a b : ℤ) (n : ℕ) :
    progressionLcmIcc a b n = (Finset.Icc 1 n).lcm fun j ↦ (a + (j : ℤ) * b).natAbs := by
  unfold progressionLcmIcc
  rfl

@[simp]
theorem progressionLcmIcc_zero (a b : ℤ) : progressionLcmIcc a b 0 = 1 := by
  simp [progressionLcmIcc_def]

/-- Decomposition of the $0$-indexed integer progression lcm into $|a|$ and the $1$-indexed lcm. -/
theorem progressionLcm_eq_lcm_progressionLcmIcc (a b : ℤ) (n : ℕ) :
    progressionLcm a b n = Nat.lcm a.natAbs (progressionLcmIcc a b n) := by
  rw [progressionLcm_def, progressionLcmIcc_def]
  have hset : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
    ext j
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hset, Finset.lcm_insert]
  simp only [Nat.cast_zero, zero_mul, add_zero]
  rfl

/-- Reduction of the $1$-indexed integer progression lcm to `PaperLib.Nat.progressionLcm` when
$a + b > 0$, $b \ge 0$, and $n \ge 1$. -/
theorem progressionLcmIcc_eq_progressionLcm_of_pos {a b : ℤ} {n : ℕ} (h1 : 0 < a + b)
    (hb : 0 ≤ b) (hn : 1 ≤ n) :
    progressionLcmIcc a b n = Nat.progressionLcm (a + b).toNat b.toNat (n - 1) := by
  rw [progressionLcmIcc_def, Nat.progressionLcm_def]
  have himg : Finset.Icc 1 n = (Finset.range ((n - 1) + 1)).image (· + 1) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · intro ⟨hj1, hjn⟩
      exact ⟨j - 1, by omega, by omega⟩
    · rintro ⟨k, hk, rfl⟩
      omega
  rw [himg, Finset.lcm_image]
  refine Finset.lcm_congr rfl fun k _ ↦ ?_
  have hcast_ab : ((a + b).toNat : ℤ) = a + b := Int.toNat_of_nonneg (le_of_lt h1)
  have hcast_b : (b.toNat : ℤ) = b := Int.toNat_of_nonneg hb
  have heq : a + ((k + 1 : ℕ) : ℤ) * b = (((a + b).toNat + k * b.toNat : ℕ) : ℤ) := by
    push_cast
    rw [hcast_ab, hcast_b]
    ring
  rw [Function.comp_apply, heq, Int.natAbs_natCast]

/-- At $a = 0, b = 1$, the $1$-indexed integer progression lcm is $\mathrm{lcm}(1, \dots, n)$. -/
theorem progressionLcmIcc_zero_one (n : ℕ) :
    progressionLcmIcc 0 1 n = (Finset.Icc 1 n).lcm id := by
  rw [progressionLcmIcc_def]
  refine Finset.lcm_congr rfl fun j _ ↦ ?_
  simp

/-- Positivity of `PaperLib.Int.progressionLcmIcc` whenever $a + b > 0$ and $b \ge 0$. -/
theorem progressionLcmIcc_pos {a b : ℤ} {n : ℕ} (h1 : 0 < a + b) (hb : 0 ≤ b) :
    0 < progressionLcmIcc a b n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [progressionLcmIcc_eq_progressionLcm_of_pos h1 hb hn]
    exact Nat.progressionLcm_pos (Int.pos_iff_toNat_pos.mp h1)

end Int

namespace Chebyshev

open _root_.Chebyshev

/-! ### Chebyshev progression prime-logarithm function -/

/-- Progression Chebyshev prime-logarithm function
$\theta(x; k, \ell) = \sum_{\substack{p \le x,\, p \text{ prime} \\ p \in \{\ell + mk : m \ge 0\}}}
\log p$, encoded via the decidable membership condition $\ell \le p \land k \mid (p - \ell)$. -/
noncomputable def thetaProgression (x : ℝ) (k l : ℕ) : ℝ :=
  ∑ p ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun p ↦ p.Prime ∧ l ≤ p ∧ k ∣ p - l), Real.log p

/-- Definitional formula for `PaperLib.Chebyshev.thetaProgression`. -/
theorem thetaProgression_def (x : ℝ) (k l : ℕ) :
    thetaProgression x k l =
      ∑ p ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun p ↦ p.Prime ∧ l ≤ p ∧ k ∣ p - l), Real.log p := by
  unfold thetaProgression
  rfl

/-- Boundary vanishing of `PaperLib.Chebyshev.thetaProgression` for $x < 2$. -/
@[simp]
theorem thetaProgression_of_lt_two {x : ℝ} (hx : x < 2) (k l : ℕ) :
    thetaProgression x k l = 0 := by
  rw [thetaProgression_def]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  have hp_mem := Finset.mem_filter.mp hp
  have hp_prime : p.Prime := hp_mem.2.1
  have hp_le : p ≤ ⌊x⌋₊ := (Finset.mem_Ioc.mp hp_mem.1).2
  have hfl : ⌊x⌋₊ < 2 := by
    by_cases h0 : 0 ≤ x
    · exact (Nat.floor_lt h0).mpr (by exact_mod_cast hx)
    · rw [Nat.floor_of_nonpos (le_of_not_ge h0)]
      omega
  have := hp_prime.two_le
  omega

/-- Zero-endpoint value of `PaperLib.Chebyshev.thetaProgression`. -/
theorem thetaProgression_zero (k l : ℕ) : thetaProgression 0 k l = 0 :=
  thetaProgression_of_lt_two (by norm_num) k l

/-- Concrete witness evaluating $\theta(5; 2, 1) = \log 3 + \log 5$. -/
theorem thetaProgression_five_two_one :
    thetaProgression 5 2 1 = Real.log 3 + Real.log 5 := by
  rw [thetaProgression_def]
  have hfl : Nat.floor (5 : ℝ) = 5 := by norm_num
  rw [hfl]
  have hset :
      (Finset.Ioc 0 5).filter (fun p ↦ p.Prime ∧ 1 ≤ p ∧ 2 ∣ p - 1) = {3, 5} := by
    decide
  rw [hset, Finset.sum_pair (by norm_num)]
  norm_num

private lemma progression_mem_iff {p k l : ℕ} :
    (l ≤ p ∧ k ∣ p - l) ↔ ∃ m : ℕ, p = l + m * k := by
  constructor
  · rintro ⟨hlp, m, hm⟩
    exact ⟨m, by rw [Nat.mul_comm, ← hm, Nat.add_sub_of_le hlp]⟩
  · rintro ⟨m, rfl⟩
    exact ⟨Nat.le_add_right l _, m, by rw [Nat.add_sub_cancel_left, Nat.mul_comm]⟩

/-- Nonnegativity of `PaperLib.Chebyshev.thetaProgression`. -/
theorem thetaProgression_nonneg (x : ℝ) (k l : ℕ) : 0 ≤ thetaProgression x k l := by
  rw [thetaProgression_def]
  refine Finset.sum_nonneg fun p hp ↦ ?_
  have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2.1
  exact Real.log_nonneg (Nat.one_le_cast.mpr hp_prime.one_le)

/-- Monotonicity of `PaperLib.Chebyshev.thetaProgression` in the upper bound $x$. -/
theorem thetaProgression_mono {x y : ℝ} (hxy : x ≤ y) (k l : ℕ) :
    thetaProgression x k l ≤ thetaProgression y k l := by
  rw [thetaProgression_def, thetaProgression_def]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
  · refine Finset.filter_subset_filter _ ?_
    exact Finset.Ioc_subset_Ioc_right (Nat.floor_mono hxy)
  · intro p hp _
    exact Real.log_nonneg (Nat.one_le_cast.mpr (Finset.mem_filter.mp hp).2.1.one_le)

/-- Comparison $\theta(x; k, \ell) \le \vartheta(x; k, \ell)$ with the congruence-class Chebyshev
function. -/
theorem thetaProgression_le_thetaIntMod (x : ℝ) (k l : ℕ) :
    thetaProgression x k l ≤ thetaIntMod x k (l : ℤ) := by
  rw [thetaProgression_def, thetaIntMod_def]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter] at hp ⊢
    refine ⟨hp.1, hp.2.1, ?_⟩
    obtain ⟨m, rfl⟩ := progression_mem_iff.mp hp.2.2
    rw [Int.ModEq]
    push_cast
    rw [Int.add_mul_emod_self_right]
  · intro p hp _
    exact Real.log_nonneg (Nat.one_le_cast.mpr (Finset.mem_filter.mp hp).2.1.one_le)

/-- Exact identification $\theta(x; k, \ell) = \vartheta(x; k, \ell)$ whenever $\ell < k$. -/
theorem thetaProgression_eq_thetaIntMod_of_lt (x : ℝ) {k l : ℕ} (hlk : l < k) :
    thetaProgression x k l = thetaIntMod x k (l : ℤ) := by
  rw [thetaProgression_def, thetaIntMod_def]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext p
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hp_mem, hp_prime, hprog⟩
    refine ⟨hp_mem, hp_prime, ?_⟩
    obtain ⟨m, rfl⟩ := progression_mem_iff.mp hprog
    rw [Int.ModEq]
    push_cast
    rw [Int.add_mul_emod_self_right]
  · rintro ⟨hp_mem, hp_prime, hmod⟩
    refine ⟨hp_mem, hp_prime, progression_mem_iff.mpr ⟨p / k, ?_⟩⟩
    have hnat_mod : p ≡ l [MOD k] := Int.natCast_modEq_iff.mp hmod
    have hrem : p % k = l := Eq.trans hnat_mod (Nat.mod_eq_of_lt hlk)
    have hdiv := Nat.mod_add_div p k
    rw [hrem, Nat.mul_comm] at hdiv
    exact hdiv.symm

/-- Exact identification $\theta(x; k, \ell) = \vartheta(x; k, (\ell : \mathbb{Z}/k\mathbb{Z}))$
whenever $\ell < k$. -/
theorem thetaProgression_eq_thetaMod_of_lt (x : ℝ) {k l : ℕ} (hlk : l < k) :
    thetaProgression x k l = thetaMod k (l : ZMod k) x := by
  rw [thetaProgression_eq_thetaIntMod_of_lt x hlk, thetaIntMod_eq_thetaMod, Int.cast_natCast]

private lemma prod_primes_dvd_of_forall_dvd (s : Finset ℕ) (m : ℕ)
    (hprime : ∀ p ∈ s, p.Prime) (hdvd : ∀ p ∈ s, p ∣ m) :
    (∏ p ∈ s, p) ∣ m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert p s hp ih =>
    rw [Finset.prod_insert hp]
    have hp_prime : p.Prime := hprime p (Finset.mem_insert_self p s)
    have hs_dvd : (∏ q ∈ s, q) ∣ m :=
      ih (fun q hq ↦ hprime q (Finset.mem_insert_of_mem hq))
        (fun q hq ↦ hdvd q (Finset.mem_insert_of_mem hq))
    have hcop : p.Coprime (∏ q ∈ s, q) := by
      refine Nat.coprime_prod_right_iff.mpr fun q hq ↦ ?_
      have hq_prime : q.Prime := hprime q (Finset.mem_insert_of_mem hq)
      have hne : p ≠ q := fun h ↦ hp (h ▸ hq)
      exact (Nat.coprime_primes hp_prime hq_prime).mpr hne
    exact hcop.mul_dvd_of_dvd_of_dvd (hdvd p (Finset.mem_insert_self p s)) hs_dvd

/-- Logarithmic progression bound $\theta(x; k, \ell) \le \log L_{\ell, k, n}$ whenever
$\ell \ge 1$ and $x \le \ell + nk$. -/
theorem thetaProgression_le_log_progressionLcm {x : ℝ} {k l n : ℕ} (hl : 1 ≤ l)
    (hx : x ≤ l + n * k) :
    thetaProgression x k l ≤ Real.log (Nat.progressionLcm l k n) := by
  rw [thetaProgression_def]
  set S := (Finset.Ioc 0 ⌊x⌋₊).filter (fun p ↦ p.Prime ∧ l ≤ p ∧ k ∣ p - l)
  have hS_prime : ∀ p ∈ S, p.Prime := fun p hp ↦ (Finset.mem_filter.mp hp).2.1
  have hS_dvd : ∀ p ∈ S, p ∣ Nat.progressionLcm l k n := by
    intro p hp
    have hp_mem := Finset.mem_filter.mp hp
    have hp_le_floor : p ≤ ⌊x⌋₊ := (Finset.mem_Ioc.mp hp_mem.1).2
    have hp_pos : 0 < p := (Finset.mem_Ioc.mp hp_mem.1).1
    have hx_nonneg : 0 ≤ x := by
      by_contra hlt
      have hfl : ⌊x⌋₊ = 0 := Nat.floor_of_nonpos (le_of_not_ge hlt)
      omega
    have hp_le_x : (p : ℝ) ≤ x := (Nat.le_floor_iff hx_nonneg).mp hp_le_floor
    have hp_le_end : p ≤ l + n * k := by
      have : (p : ℝ) ≤ ((l + n * k : ℕ) : ℝ) := by
        push_cast
        exact hp_le_x.trans hx
      exact_mod_cast this
    obtain ⟨m, rfl⟩ := progression_mem_iff.mp hp_mem.2.2
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · have hm : m ≤ n := Nat.le_of_mul_le_mul_right (by omega) hk
      exact Nat.dvd_progressionLcm hm
  have hprod_dvd : (∏ p ∈ S, p) ∣ Nat.progressionLcm l k n :=
    prod_primes_dvd_of_forall_dvd S _ hS_prime hS_dvd
  have hprod_pos : (0 : ℝ) < ((∏ p ∈ S, p : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Finset.prod_pos fun p hp ↦ (hS_prime p hp).pos)
  have hprod_le : ((∏ p ∈ S, p : ℕ) : ℝ) ≤ (Nat.progressionLcm l k n : ℝ) :=
    Nat.cast_le.mpr (Nat.le_of_dvd (Nat.progressionLcm_pos hl) hprod_dvd)
  have hsum_eq : ∑ p ∈ S, Real.log (p : ℝ) = Real.log ((∏ p ∈ S, p : ℕ) : ℝ) := by
    rw [Nat.cast_prod, Real.log_prod fun p hp ↦ Nat.cast_ne_zero.mpr (hS_prime p hp).ne_zero]
  rw [hsum_eq]
  exact Real.log_le_log hprod_pos hprod_le

end Chebyshev

end PaperLib
