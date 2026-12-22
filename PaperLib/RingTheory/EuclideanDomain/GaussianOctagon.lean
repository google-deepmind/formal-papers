module

public import PaperLib.NumberTheory.Zsqrtd.GaussianValuation

/-!
# Octagonal Bounds, Snowflakes, and Doilies in the Gaussian Integers

This module defines and analyzes the octagonal radius sequence $w_n$ (`GaussianInt.wSeq`), the
octagonal lattice regions (`GaussianInt.octagonalBound`), the snowflake strata $S_n$
(`GaussianInt.snowflakeSet`), and the doily strata $D_n$ (`GaussianInt.doilySet`) on `GaussianInt`,
establishing their symmetries, monotonicity, base cases, and the disjoint partition
$S_n = D_n \sqcup (1 + i) D_{n-1}$ for $n \ge 1$.

## Main declarations

- `GaussianInt.wSeq`: radius sequence with $w_{2k} = 2^{k+1} + 2^k$ and $w_{2k+1} = 2^{k+2}$.
- `GaussianInt.octagonalBound`: octagonal lattice region
  $\{z \in \mathbb{Z}[i] \mid \ell_\infty(z) \le w_n - 2 \land \ell_1(z) \le w_{n+1} - 3\}$.
- `GaussianInt.snowflakeSet`: snowflake stratum $S_n$ of elements in `octagonalBound n` with
  $2 \nmid \gcd(\mathrm{Re}(z), \mathrm{Im}(z))$.
- `GaussianInt.doilySet`: doily stratum $D_n$ of elements in `octagonalBound n` with
  $2 \nmid (\mathrm{Re}(z) + \mathrm{Im}(z))$.
- `GaussianInt.snowflakeSet_eq_doilySet_union`, `GaussianInt.disjoint_doilySet_one_add_i_mul`:
  disjoint partition $S_n = D_n \sqcup (1 + i) D_{n-1}$ for $n \ge 1$.

## References

* Hester Graves, *The Minimal Euclidean Function on the Gaussian Integers*, arXiv:2110.13112
  (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace GaussianInt

open Zsqrtd

/-! ### The octagonal radius sequence `wSeq` -/

/-- The radius sequence $w_n$ governing the $\ell_\infty$ and $\ell_1$ bounds of the octagonal
snowflakes $S_n$ and doilies $D_n$: $w_{2k} = 2^{k+1} + 2^k$ and $w_{2k+1} = 2^{k+2}$. -/
def wSeq (n : ℕ) : ℕ :=
  if n % 2 = 0 then 2 ^ (n / 2 + 1) + 2 ^ (n / 2) else 2 ^ (n / 2 + 2)

/-- Definitional formula for `GaussianInt.wSeq`. -/
theorem wSeq_def (n : ℕ) :
    wSeq n = if n % 2 = 0 then 2 ^ (n / 2 + 1) + 2 ^ (n / 2) else 2 ^ (n / 2 + 2) :=
  rfl

/-- Evaluation of `GaussianInt.wSeq` at even indices $2k$: $w_{2k} = 2^{k+1} + 2^k$. -/
@[simp, grind =]
theorem wSeq_two_mul (k : ℕ) : wSeq (2 * k) = 2 ^ (k + 1) + 2 ^ k := by
  rw [wSeq_def, ite_eq_left]
  · simp [Nat.mul_div_right k (by decide : 0 < 2)]
  · omega

/-- Evaluation of `GaussianInt.wSeq` at odd indices $2k + 1$: $w_{2k+1} = 2^{k+2}$. -/
@[simp, grind =]
theorem wSeq_two_mul_add_one (k : ℕ) : wSeq (2 * k + 1) = 2 ^ (k + 2) := by
  rw [wSeq_def, ite_eq_right]
  · simp [(by omega : (2 * k + 1) / 2 = k)]
  · omega

@[simp, grind =] theorem wSeq_zero : wSeq 0 = 3 := by simpa using wSeq_two_mul 0

@[simp, grind =] theorem wSeq_one : wSeq 1 = 4 := by simpa using wSeq_two_mul_add_one 0

/-- Evaluation of `GaussianInt.wSeq` at $2$: $w_2 = 6$. -/
theorem wSeq_two : wSeq 2 = 6 := by simpa using wSeq_two_mul 1

/-- Evaluation of `GaussianInt.wSeq` at $3$: $w_3 = 8$. -/
theorem wSeq_three : wSeq 3 = 8 := by simpa using wSeq_two_mul_add_one 1

/-- Doubling recurrence for `GaussianInt.wSeq`: $w_{n + 2} = 2 w_n$ for all $n \in \mathbb{N}$. -/
@[simp, grind =]
theorem wSeq_add_two (n : ℕ) : wSeq (n + 2) = 2 * wSeq n := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · have h : 2 * k + 2 = 2 * (k + 1) := by ring
    rw [h, wSeq_two_mul, wSeq_two_mul]; ring
  · have h : 2 * k + 1 + 2 = 2 * (k + 1) + 1 := by ring
    rw [h, wSeq_two_mul_add_one, wSeq_two_mul_add_one]; ring

/-- Scaling identity for `GaussianInt.wSeq`: $w_{n + 2j} = 2^j w_n$. -/
theorem wSeq_add_two_mul (n j : ℕ) : wSeq (n + 2 * j) = 2 ^ j * wSeq n := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show n + 2 * (j + 1) = n + 2 * j + 2 by ring, wSeq_add_two, ih, pow_succ]; ring

/-- First half-step difference: $w_{2k + 1} - w_{2k} = 2^k$ for all $k \in \mathbb{N}$. -/
theorem wSeq_two_mul_add_one_sub (k : ℕ) : wSeq (2 * k + 1) - wSeq (2 * k) = 2 ^ k := by
  rw [wSeq_two_mul_add_one, wSeq_two_mul]
  have h1 : 2 ^ (k + 2) = 4 * 2 ^ k := by ring
  have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
  omega

/-- First half-step additive relation: $w_{2k} + 2^k = w_{2k + 1}$. -/
theorem wSeq_two_mul_add_pow (k : ℕ) : wSeq (2 * k) + 2 ^ k = wSeq (2 * k + 1) := by
  rw [wSeq_two_mul, wSeq_two_mul_add_one]; ring

/-- Second half-step difference: $w_{2k} - w_{2k - 1} = 2^k$ for all $k \ge 1$. -/
theorem wSeq_two_mul_sub_pred {k : ℕ} (hk : 1 ≤ k) :
    wSeq (2 * k) - wSeq (2 * k - 1) = 2 ^ k := by
  rcases Nat.exists_eq_add_of_le' hk with ⟨m, rfl⟩
  rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega, wSeq_two_mul, wSeq_two_mul_add_one]
  have h1 : 2 ^ (m + 1 + 1) = 4 * 2 ^ m := by ring
  have h2 : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
  have h3 : 2 ^ (m + 2) = 4 * 2 ^ m := by ring
  omega

/-- Second half-step additive relation: $w_{2k - 1} + 2^k = w_{2k}$ for $k \ge 1$. -/
theorem wSeq_pred_two_mul_add_pow {k : ℕ} (hk : 1 ≤ k) :
    wSeq (2 * k - 1) + 2 ^ k = wSeq (2 * k) := by
  rcases Nat.exists_eq_add_of_le' hk with ⟨m, rfl⟩
  rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega, wSeq_two_mul_add_one, wSeq_two_mul]

/-- Unified step difference: $w_{n + 1} - w_n = 2^{\lfloor (n + 1) / 2 \rfloor}$ for all
$n \ge 1$. -/
theorem wSeq_succ_sub {n : ℕ} (hn : 1 ≤ n) :
    wSeq (n + 1) - wSeq n = 2 ^ ((n + 1) / 2) := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [show (2 * k + 1) / 2 = k by omega]
    exact wSeq_two_mul_add_one_sub k
  · have hdiv : (2 * k + 1 + 1) / 2 = k + 1 := by omega
    rw [hdiv, show 2 * k + 1 + 1 = 2 * (k + 1) by ring]
    have hpred := wSeq_two_mul_sub_pred (k := k + 1) (by omega)
    rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega] at hpred
    exact hpred

/-- For all $n \in \mathbb{N}$, $3 \le w_n$. -/
theorem three_le_wSeq (n : ℕ) : 3 ≤ wSeq n := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [wSeq_two_mul]
    have h1 := Nat.one_le_two_pow (n := k)
    have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    omega
  · rw [wSeq_two_mul_add_one]
    have h1 := Nat.one_le_two_pow (n := k)
    have h2 : 2 ^ (k + 2) = 4 * 2 ^ k := by ring
    omega

/-- For all $n \ge 1$, $4 \le w_n$. -/
theorem four_le_wSeq {n : ℕ} (hn : 1 ≤ n) : 4 ≤ wSeq n := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · have hk : 1 ≤ k := by omega
    rw [wSeq_two_mul]
    have h : 2 ≤ 2 ^ k := le_trans (by decide) (Nat.pow_le_pow_right (by decide) hk)
    have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    omega
  · rw [wSeq_two_mul_add_one]
    have h : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have h2 : 2 ^ (k + 2) = 4 * 2 ^ k := by ring
    omega

/-- For all $n \ge 1$, $w_n$ is even. -/
theorem even_wSeq {n : ℕ} (hn : 1 ≤ n) : Even (wSeq n) := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rcases Nat.exists_eq_add_of_le' (by omega : 1 ≤ k) with ⟨m, rfl⟩
    rw [wSeq_two_mul]
    refine ⟨2 ^ m * 3, ?_⟩; ring
  · rw [wSeq_two_mul_add_one]
    exact ⟨2 ^ (k + 1), by ring⟩

/-- Strict monotonicity of `GaussianInt.wSeq`. -/
theorem strictMono_wSeq : StrictMono wSeq := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [wSeq_two_mul, wSeq_two_mul_add_one]
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    have h3 : 2 ^ (k + 2) = 4 * 2 ^ k := by ring
    omega
  · rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, wSeq_two_mul_add_one, wSeq_two_mul]
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have h2 : 2 ^ (k + 2) = 4 * 2 ^ k := by ring
    have h3 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    omega

/-- Monotonicity of `GaussianInt.wSeq`. -/
theorem wSeq_le_wSeq {m n : ℕ} (hmn : m ≤ n) : wSeq m ≤ wSeq n :=
  strictMono_wSeq.monotone hmn

/-- Dyadic divisibility: $2^{\lfloor (n + 1) / 2 \rfloor} \mid w_n$ for every $n \in \mathbb{N}$. -/
theorem two_pow_dvd_wSeq (n : ℕ) : 2 ^ ((n + 1) / 2) ∣ wSeq n := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [show (2 * k + 1) / 2 = k by omega, wSeq_two_mul]
    exact ⟨3, by ring⟩
  · rw [show (2 * k + 1 + 1) / 2 = k + 1 by omega, wSeq_two_mul_add_one]
    exact ⟨2, by ring⟩

/-! ### Octagonal bounds, snowflakes, and doilies -/

/-- The octagonal lattice region at level $n$:
`{z : GaussianInt | z.linfNorm ≤ wSeq n - 2 ∧ z.l1Norm ≤ wSeq (n + 1) - 3}`. -/
def octagonalBound (n : ℕ) : Set GaussianInt :=
  {z : GaussianInt | z.linfNorm ≤ (wSeq n : ℤ) - 2 ∧ z.l1Norm ≤ (wSeq (n + 1) : ℤ) - 3}

/-- Characterization of `GaussianInt.octagonalBound`. -/
@[simp, grind =]
theorem mem_octagonalBound_iff (n : ℕ) (z : GaussianInt) :
    z ∈ octagonalBound n ↔ z.linfNorm ≤ (wSeq n : ℤ) - 2 ∧ z.l1Norm ≤ (wSeq (n + 1) : ℤ) - 3 :=
  Iff.rfl

/-- Zero belongs to `octagonalBound n` for every $n \in \mathbb{N}$. -/
theorem zero_mem_octagonalBound (n : ℕ) : (0 : GaussianInt) ∈ octagonalBound n := by
  have hw0 := three_le_wSeq n
  have hw1 := three_le_wSeq (n + 1)
  rw [mem_octagonalBound_iff, linfNorm_zero, l1Norm_zero]
  omega

/-- Monotonicity of `GaussianInt.octagonalBound`: $m \le n \implies$
`octagonalBound m ⊆ octagonalBound n`. -/
theorem octagonalBound_mono {m n : ℕ} (hmn : m ≤ n) : octagonalBound m ⊆ octagonalBound n := by
  intro z hz
  rw [mem_octagonalBound_iff] at hz ⊢
  have h1 : wSeq m ≤ wSeq n := wSeq_le_wSeq hmn
  have h2 : wSeq (m + 1) ≤ wSeq (n + 1) := wSeq_le_wSeq (Nat.add_le_add_right hmn 1)
  omega

theorem neg_mem_octagonalBound_iff (n : ℕ) (z : GaussianInt) :
    -z ∈ octagonalBound n ↔ z ∈ octagonalBound n := by
  simp [mem_octagonalBound_iff]

theorem star_mem_octagonalBound_iff (n : ℕ) (z : GaussianInt) :
    star z ∈ octagonalBound n ↔ z ∈ octagonalBound n := by
  simp [mem_octagonalBound_iff]

theorem unit_mul_mem_octagonalBound_iff {u : GaussianInt} (hu : IsUnit u) (n : ℕ)
    (z : GaussianInt) : u * z ∈ octagonalBound n ↔ z ∈ octagonalBound n := by
  simp [mem_octagonalBound_iff, linfNorm_mul_of_isUnit_left hu, l1Norm_mul_of_isUnit_left hu]

/-- Every element of `octagonalBound n` satisfies $\mathrm{Nm}(z) \le 2 (w_n - 2)^2$. -/
theorem norm_le_of_mem_octagonalBound {n : ℕ} {z : GaussianInt} (hz : z ∈ octagonalBound n) :
    z.norm ≤ 2 * ((wSeq n : ℤ) - 2) ^ 2 := by
  have h1 := norm_le_two_mul_linfNorm_sq z
  have h2 : z.linfNorm ≤ (wSeq n : ℤ) - 2 := (mem_octagonalBound_iff n z).mp hz |>.1
  have h3 := linfNorm_nonneg z
  nlinarith

/-- The $n$-th octagonal snowflake set $S_n$:
$\{z \in \mathbb{Z}[i] \setminus \{0\} \mid 2 \nmid \gcd(\mathrm{Re}(z), \mathrm{Im}(z))
  \land |x|, |y| \le w_n - 2 \land |x| + |y| \le w_{n+1} - 3\}$. -/
def snowflakeSet (n : ℕ) : Set GaussianInt :=
  {z : GaussianInt |
    z ≠ 0 ∧ ¬ (2 ∣ Int.gcd z.re z.im) ∧
      |z.re| ≤ (wSeq n : ℤ) - 2 ∧ |z.im| ≤ (wSeq n : ℤ) - 2 ∧
      |z.re| + |z.im| ≤ (wSeq (n + 1) : ℤ) - 3}

/-- Characterization of `GaussianInt.snowflakeSet` using `linfNorm`, `l1Norm`, and `twoVal`. -/
theorem mem_snowflakeSet_iff (n : ℕ) (z : GaussianInt) :
    z ∈ snowflakeSet n ↔ z ≠ 0 ∧ z.twoVal = 0 ∧ z ∈ octagonalBound n := by
  simp only [snowflakeSet, Set.mem_ofPred_eq, mem_octagonalBound_iff, linfNorm_def, l1Norm_def,
    max_le_iff]
  constructor
  · rintro ⟨hz, hgcd, hre, him, hl1⟩
    refine ⟨hz, ?_, ⟨hre, him⟩, hl1⟩
    rw [twoVal_eq_iff hz 0, pow_zero, pow_one]
    refine ⟨one_dvd _, fun h ↦ hgcd ?_⟩
    have h2 : (2 : GaussianInt) ^ 1 ∣ z := by rw [pow_one]; exact h
    rw [two_pow_dvd_iff, pow_one] at h2
    rw [Int.gcd_eq_natAbs_gcd_natAbs, Nat.dvd_gcd_iff]
    exact ⟨Int.ofNat_dvd_left.mp h2.1, Int.ofNat_dvd_left.mp h2.2⟩
  · rintro ⟨hz, htv, ⟨hre, him⟩, hl1⟩
    refine ⟨hz, fun hgcd ↦ ?_, hre, him, hl1⟩
    rw [twoVal_eq_iff hz 0, pow_zero, pow_one] at htv
    rw [Int.gcd_eq_natAbs_gcd_natAbs, Nat.dvd_gcd_iff] at hgcd
    exact htv.2 ((two_pow_dvd_iff 1 z).mpr (by
      rw [pow_one]
      exact ⟨Int.ofNat_dvd_left.mpr hgcd.1, Int.ofNat_dvd_left.mpr hgcd.2⟩))

/-- Definitional characterization of `GaussianInt.snowflakeSet`. -/
theorem mem_snowflakeSet_def (n : ℕ) (z : GaussianInt) :
    z ∈ snowflakeSet n ↔
      z ≠ 0 ∧ ¬ (2 ∣ Int.gcd z.re z.im) ∧
        |z.re| ≤ (wSeq n : ℤ) - 2 ∧ |z.im| ≤ (wSeq n : ℤ) - 2 ∧
        |z.re| + |z.im| ≤ (wSeq (n + 1) : ℤ) - 3 :=
  Iff.rfl

/-- Monotonicity of `GaussianInt.snowflakeSet`: $m \le n \implies S_m \subseteq S_n$. -/
theorem snowflakeSet_mono {m n : ℕ} (hmn : m ≤ n) : snowflakeSet m ⊆ snowflakeSet n := by
  intro z hz
  rw [mem_snowflakeSet_iff] at hz ⊢
  exact ⟨hz.1, hz.2.1, octagonalBound_mono hmn hz.2.2⟩

@[simp]
theorem neg_mem_snowflakeSet_iff (n : ℕ) (z : GaussianInt) :
    -z ∈ snowflakeSet n ↔ z ∈ snowflakeSet n := by
  simp [mem_snowflakeSet_iff]

@[simp]
theorem star_mem_snowflakeSet_iff (n : ℕ) (z : GaussianInt) :
    star z ∈ snowflakeSet n ↔ z ∈ snowflakeSet n := by
  simp [mem_snowflakeSet_iff]

theorem unit_mul_mem_snowflakeSet_iff {u : GaussianInt} (hu : IsUnit u) (n : ℕ)
    (z : GaussianInt) : u * z ∈ snowflakeSet n ↔ z ∈ snowflakeSet n := by
  simp [mem_snowflakeSet_iff, hu.ne_zero, twoVal_mul_of_isUnit_left hu,
    unit_mul_mem_octagonalBound_iff hu]

/-- The $n$-th doily set $D_n$:
$\{z \in \mathbb{Z}[i] \mid 2 \nmid (\mathrm{Re}(z) + \mathrm{Im}(z))
  \land |x|, |y| \le w_n - 2 \land |x| + |y| \le w_{n+1} - 3\}$. -/
def doilySet (n : ℕ) : Set GaussianInt :=
  {z : GaussianInt |
    ¬ ((2 : ℤ) ∣ z.re + z.im) ∧
      |z.re| ≤ (wSeq n : ℤ) - 2 ∧ |z.im| ≤ (wSeq n : ℤ) - 2 ∧
      |z.re| + |z.im| ≤ (wSeq (n + 1) : ℤ) - 3}

/-- Characterization of `GaussianInt.doilySet` using `(1 + i) ∤ z` and `octagonalBound n`. -/
theorem mem_doilySet_iff (n : ℕ) (z : GaussianInt) :
    z ∈ doilySet n ↔ ¬ (⟨1, 1⟩ : GaussianInt) ∣ z ∧ z ∈ octagonalBound n := by
  simp only [doilySet, Set.mem_ofPred_eq, mem_octagonalBound_iff, linfNorm_def, l1Norm_def,
    max_le_iff, one_add_i_dvd_iff_even_add, even_iff_two_dvd, and_assoc]

/-- Definitional characterization of `GaussianInt.doilySet`. -/
theorem mem_doilySet_def (n : ℕ) (z : GaussianInt) :
    z ∈ doilySet n ↔
      ¬ ((2 : ℤ) ∣ z.re + z.im) ∧
        |z.re| ≤ (wSeq n : ℤ) - 2 ∧ |z.im| ≤ (wSeq n : ℤ) - 2 ∧
        |z.re| + |z.im| ≤ (wSeq (n + 1) : ℤ) - 3 :=
  Iff.rfl

/-- Every element of `doilySet n` is nonzero. -/
theorem ne_zero_of_mem_doilySet {n : ℕ} {z : GaussianInt} (hz : z ∈ doilySet n) : z ≠ 0 := by
  rintro rfl
  exact ((mem_doilySet_iff n 0).mp hz).1 (dvd_zero _)

theorem mem_doilySet_iff_mem_snowflakeSet (n : ℕ) (z : GaussianInt) :
    z ∈ doilySet n ↔ z ∈ snowflakeSet n ∧ ¬ (⟨1, 1⟩ : GaussianInt) ∣ z := by
  rw [mem_doilySet_iff, mem_snowflakeSet_iff]
  refine ⟨fun ⟨hnd, ho⟩ ↦ ⟨⟨?_, ?_, ho⟩, hnd⟩, fun ⟨⟨_, _, ho⟩, hnd⟩ ↦ ⟨hnd, ho⟩⟩
  · intro hz0; subst hz0; exact hnd (dvd_zero _)
  · have hz : z ≠ 0 := by intro hz0; subst hz0; exact hnd (dvd_zero _)
    have h0 := (onePlusIVal_eq_zero_iff_not_one_add_i_dvd hz).mpr hnd
    rw [twoVal_eq_onePlusIVal_div_two, h0]

/-- Monotonicity of `GaussianInt.doilySet`: $m \le n \implies D_m \subseteq D_n$. -/
theorem doilySet_mono {m n : ℕ} (hmn : m ≤ n) : doilySet m ⊆ doilySet n := by
  intro z hz
  rw [mem_doilySet_iff] at hz ⊢
  exact ⟨hz.1, octagonalBound_mono hmn hz.2⟩

@[simp]
theorem neg_mem_doilySet_iff (n : ℕ) (z : GaussianInt) :
    -z ∈ doilySet n ↔ z ∈ doilySet n := by
  simp [mem_doilySet_iff]

@[simp]
theorem star_mem_doilySet_iff (n : ℕ) (z : GaussianInt) :
    star z ∈ doilySet n ↔ z ∈ doilySet n := by
  rw [mem_doilySet_iff_mem_snowflakeSet, mem_doilySet_iff_mem_snowflakeSet,
    star_mem_snowflakeSet_iff]
  have hst : (⟨1, 1⟩ : GaussianInt) ∣ star z ↔ (⟨1, 1⟩ : GaussianInt) ∣ z := by
    rw [one_add_i_dvd_iff_even_add, one_add_i_dvd_iff_even_add, Zsqrtd.re_star, Zsqrtd.im_star,
      Int.even_add, Int.even_add, even_neg]
  rw [hst]

theorem unit_mul_mem_doilySet_iff {u : GaussianInt} (hu : IsUnit u) (n : ℕ) (z : GaussianInt) :
    u * z ∈ doilySet n ↔ z ∈ doilySet n := by
  rw [mem_doilySet_iff_mem_snowflakeSet, mem_doilySet_iff_mem_snowflakeSet,
    unit_mul_mem_snowflakeSet_iff hu, hu.dvd_mul_left]

/-- Explicit enumeration of the zeroth doily: $D_0 = \{1, -1, i, -i\}$. -/
@[simp]
theorem doilySet_zero_eq : doilySet 0 = {1, -1, ⟨0, 1⟩, ⟨0, -1⟩} := by
  ext z
  rw [mem_doilySet_def]
  simp only [zero_add, wSeq_zero, wSeq_one, Nat.cast_ofNat, Int.reduceSub, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨hnd, hre, him, hl1⟩
    have hre_cases : z.re = -1 ∨ z.re = 0 ∨ z.re = 1 := by
      rw [abs_le] at hre; omega
    have him_cases : z.im = -1 ∨ z.im = 0 ∨ z.im = 1 := by
      rw [abs_le] at him; omega
    rcases hre_cases with hre' | hre' | hre' <;> rcases him_cases with him' | him' | him'
    · exfalso; simp [hre', him'] at hl1
    · right; left; ext <;> simp [hre', him']
    · exfalso; simp [hre', him'] at hl1
    · right; right; right; ext <;> simp [hre', him']
    · exfalso; apply hnd; rw [hre', him']; decide
    · right; right; left; ext <;> simp [hre', him']
    · exfalso; simp [hre', him'] at hl1
    · left; ext <;> simp [hre', him']
    · exfalso; simp [hre', him'] at hl1
  · rintro (rfl | rfl | rfl | rfl) <;> decide

/-- Explicit enumeration of the zeroth snowflake: $S_0 = \{1, -1, i, -i\}$. -/
@[simp]
theorem snowflakeSet_zero_eq : snowflakeSet 0 = {1, -1, ⟨0, 1⟩, ⟨0, -1⟩} := by
  ext z
  rw [mem_snowflakeSet_def]
  simp only [zero_add, wSeq_zero, wSeq_one, Nat.cast_ofNat, Int.reduceSub, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨hz, _, hre, him, hl1⟩
    have hre_cases : z.re = -1 ∨ z.re = 0 ∨ z.re = 1 := by
      rw [abs_le] at hre; omega
    have him_cases : z.im = -1 ∨ z.im = 0 ∨ z.im = 1 := by
      rw [abs_le] at him; omega
    rcases hre_cases with hre' | hre' | hre' <;> rcases him_cases with him' | him' | him'
    · exfalso; simp [hre', him'] at hl1
    · right; left; ext <;> simp [hre', him']
    · exfalso; simp [hre', him'] at hl1
    · right; right; right; ext <;> simp [hre', him']
    · exfalso; apply hz; ext <;> simp [hre', him']
    · right; right; left; ext <;> simp [hre', him']
    · exfalso; simp [hre', him'] at hl1
    · left; ext <;> simp [hre', him']
    · exfalso; simp [hre', him'] at hl1
  · rintro (rfl | rfl | rfl | rfl) <;> decide

/-- Every element in `octagonalBound n` not divisible by $2$ belongs to `doilySet n` (when
$(1 + i) \nmid z$) or `(1 + i) • doilySet (n - 1)` (when $(1 + i) \mid z$ and $n \ge 1$). -/
theorem mem_doilySet_or_one_add_i_mul_of_mem_octagonalBound {n : ℕ} (hn : 1 ≤ n)
    {z : GaussianInt} (hz : z ∈ octagonalBound n) (hz2 : ¬ (2 : GaussianInt) ∣ z) :
    z ∈ doilySet n ∨ ∃ d ∈ doilySet (n - 1), z = ⟨1, 1⟩ * d := by
  by_cases hdvd : (⟨1, 1⟩ : GaussianInt) ∣ z
  · right
    rcases hdvd with ⟨d, rfl⟩
    refine ⟨d, ?_, rfl⟩
    rw [mem_doilySet_iff]
    refine ⟨fun ⟨w, hw⟩ ↦ hz2 ?_, ?_⟩
    · refine ⟨⟨0, 1⟩ * w, ?_⟩
      calc (⟨1, 1⟩ : GaussianInt) * d
          = (⟨1, 1⟩ : GaussianInt) * (⟨1, 1⟩ * w) := by rw [hw]
        _ = ((⟨1, 1⟩ : GaussianInt) * ⟨1, 1⟩) * w := by ring
        _ = (⟨0, 2⟩ : GaussianInt) * w := by
            rw [show (⟨1, 1⟩ : GaussianInt) * ⟨1, 1⟩ = ⟨0, 2⟩ by decide]
        _ = (2 : GaussianInt) * (⟨0, 1⟩ * w) := by
            rw [show (⟨0, 2⟩ : GaussianInt) = (2 : GaussianInt) * ⟨0, 1⟩ by decide]; ring
    · rw [mem_octagonalBound_iff] at hz ⊢
      have hlinf := linfNorm_one_add_i_mul d
      have hl1 := l1Norm_one_add_i_mul d
      have hwn : Even (wSeq n) := even_wSeq hn
      have hw_double : wSeq (n + 1) = 2 * wSeq (n - 1) := by
        calc wSeq (n + 1) = wSeq (n - 1 + 1 + 1) := by rw [Nat.sub_add_cancel hn]
          _ = wSeq (n - 1 + 2) := rfl
          _ = 2 * wSeq (n - 1) := wSeq_add_two (n - 1)
      have hne_d : d ≠ 0 := by
        rintro rfl; exact hz2 (dvd_zero _)
      have hodd : ¬ (⟨1, 1⟩ : GaussianInt) ∣ d := fun ⟨w, hw⟩ ↦ hz2 ⟨⟨0, 1⟩ * w, by
        calc (⟨1, 1⟩ : GaussianInt) * d
            = ((⟨1, 1⟩ : GaussianInt) * ⟨1, 1⟩) * w := by rw [hw]; ring
          _ = (⟨0, 2⟩ : GaussianInt) * w := by
              rw [show (⟨1, 1⟩ : GaussianInt) * ⟨1, 1⟩ = ⟨0, 2⟩ by decide]
          _ = (2 : GaussianInt) * (⟨0, 1⟩ * w) := by
              rw [show (⟨0, 2⟩ : GaussianInt) = (2 : GaussianInt) * ⟨0, 1⟩ by decide]; ring⟩
      have hodd_l1 : Odd (l1Norm d) := (onePlusIVal_eq_zero_iff_odd_l1Norm hne_d).mp
        ((onePlusIVal_eq_zero_iff_not_one_add_i_dvd hne_d).mpr hodd)
      rcases hwn with ⟨k, hk⟩
      rcases hodd_l1 with ⟨m, hm⟩
      rw [Nat.sub_add_cancel hn]
      rw [hlinf] at hz
      rw [hl1, hw_double] at hz
      omega
  · exact Or.inl ((mem_doilySet_iff n z).mpr ⟨hdvd, hz⟩)

/-- **Snowflake–Doily Decomposition**: for $n \ge 1$,
$S_n = D_n \cup (1 + i) D_{n-1}$, and the union is disjoint. -/
theorem snowflakeSet_eq_doilySet_union {n : ℕ} (hn : 1 ≤ n) :
    snowflakeSet n = doilySet n ∪ (fun d : GaussianInt ↦ ⟨1, 1⟩ * d) '' doilySet (n - 1) := by
  ext z
  constructor
  · intro hz
    rw [mem_snowflakeSet_iff] at hz
    have hz2 : ¬ (2 : GaussianInt) ∣ z := fun h ↦ by
      have hle := (two_pow_dvd_iff_le_twoVal hz.1 1).mp (by simpa using h)
      omega
    rcases mem_doilySet_or_one_add_i_mul_of_mem_octagonalBound hn hz.2.2 hz2 with
      h | ⟨d, hd, rfl⟩
    · exact Or.inl h
    · exact Or.inr ⟨d, hd, rfl⟩
  · rintro (h | ⟨d, hd, rfl⟩)
    · exact (mem_doilySet_iff_mem_snowflakeSet n z).mp h |>.1
    · rw [mem_doilySet_iff] at hd
      rw [mem_snowflakeSet_iff]
      have hd_ne : d ≠ 0 := by rintro rfl; exact hd.1 (dvd_zero _)
      have hz_ne : (⟨1, 1⟩ : GaussianInt) * d ≠ 0 := mul_ne_zero (by decide) hd_ne
      have hval1 : onePlusIVal ((⟨1, 1⟩ : GaussianInt) * d) = 1 := by
        rw [onePlusIVal_one_add_i_mul hd_ne,
          (onePlusIVal_eq_zero_iff_not_one_add_i_dvd hd_ne).mpr hd.1]
      have htv : twoVal ((⟨1, 1⟩ : GaussianInt) * d) = 0 := by
        rw [twoVal_eq_onePlusIVal_div_two, hval1]
      refine ⟨hz_ne, htv, ?_⟩
      rw [mem_octagonalBound_iff, linfNorm_one_add_i_mul, l1Norm_one_add_i_mul]
      have hbound := (mem_octagonalBound_iff (n - 1) d).mp hd.2
      rw [Nat.sub_add_cancel hn] at hbound
      have hw_double : wSeq (n + 1) = 2 * wSeq (n - 1) := by
        calc wSeq (n + 1) = wSeq (n - 1 + 1 + 1) := by rw [Nat.sub_add_cancel hn]
          _ = wSeq (n - 1 + 2) := rfl
          _ = 2 * wSeq (n - 1) := wSeq_add_two (n - 1)
      omega

/-- Disjointness of `doilySet n` and `(1 + i) • doilySet (n - 1)` for every $n \in \mathbb{N}$. -/
theorem disjoint_doilySet_one_add_i_mul (n : ℕ) :
    Disjoint (doilySet n) ((fun d : GaussianInt ↦ ⟨1, 1⟩ * d) '' doilySet (n - 1)) := by
  rw [Set.disjoint_left]
  rintro z hz ⟨d, _, rfl⟩
  exact ((mem_doilySet_iff n _).mp hz).1 (dvd_mul_right _ _)

end GaussianInt
