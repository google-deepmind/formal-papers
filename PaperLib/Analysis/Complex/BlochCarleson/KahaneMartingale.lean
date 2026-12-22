module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Dyadic Random Walk, Kahane's $4$-adic Martingale, and Stopping-Time Growth

This module develops two foundational discrete martingale constructions on $[0, 1)$ for Bloch and
interpolating-sequence counterexamples:

1. **Dyadic Random Walk vs. Kahane's $4$-adic Martingale**: defines `Complex.dyadicBit`,
   `Complex.rademacherStep`, and `Complex.dyadicRandomWalkNode`, proving step-function agreement,
   martingale averaging, unit parent-child increments, and unbounded adjacent jumps of size
   $2(k - 2)$ at $1/2$; then defines `Complex.quadDigit`, `Complex.kahaneSign`,
   `Complex.kahaneStep`, and `Complex.kahaneNode`, proving step-function agreement at even
   generations, dyadic martingale averaging at every generation, parent-child increments $\le 1$,
   and uniformly bounded circular and linear adjacent jumps $\le 2$.
2. **Combinatorial Stopping-Time Growth**: proves the (under standard Lean axioms) finite $4$-adic
   subtree
   stopping-time theorem `Complex.exists_disjoint_quadSubintervals_kahaneNode_ge`, constructing
   pairwise disjoint subintervals of measure $\ge \frac{7}{8} \cdot 4^{-m_0}$ where
   $|K_{2n,k}| \ge B \sqrt{2n} + C_0$.

## Main declarations

* `Complex.dyadicBit`, `Complex.rademacherStep`, `Complex.dyadicRandomWalkNode`,
  `Complex.sum_rademacherStep_eq_dyadicRandomWalkNode`, `Complex.dyadicRandomWalkNode_martingale`,
  `Complex.abs_dyadicRandomWalkNode_succ_sub_parent`,
  `Complex.dyadicRandomWalkNode_left_of_half`, `Complex.dyadicRandomWalkNode_right_of_half`,
  `Complex.abs_dyadicRandomWalkNode_half_jump`.
* `Complex.quadDigit`, `Complex.kahaneSign`, `Complex.kahaneStep`, `Complex.kahaneNode`,
  `Complex.sum_kahaneStep_eq_kahaneNode`, `Complex.kahaneNode_martingale`,
  `Complex.abs_kahaneNode_succ_sub_parent_le`, `Complex.abs_kahaneNode_mod_sub_le`,
  `Complex.abs_kahaneNode_succ_sub_le`.
* `Complex.exists_disjoint_quadSubintervals_kahaneNode_ge`.
-/

@[expose] public section

namespace Complex

open Filter Finset Metric Set Topology

/-! ### 1. Dyadic Random Walk and Kahane's 4-adic Martingale -/

section DyadicAndKahane

private lemma mem_parent_Ico_of_mem_Ico {b n k : ℕ} (hb : 0 < b) {x : ℝ}
    (hx : x ∈ Ico ((k : ℝ) / (b : ℝ) ^ (n + 1)) (((k + 1 : ℕ) : ℝ) / (b : ℝ) ^ (n + 1))) :
    x ∈ Ico (((k / b : ℕ) : ℝ) / (b : ℝ) ^ n) ((((k / b + 1 : ℕ) : ℝ)) / (b : ℝ) ^ n) ∧
      ⌊x * (b : ℝ) ^ (n + 1)⌋₊ = k := by
  have hbn : (0 : ℝ) < (b : ℝ) ^ n := by positivity
  have hbn1 : (0 : ℝ) < (b : ℝ) ^ (n + 1) := by positivity
  have hpow : (b : ℝ) ^ (n + 1) = (b : ℝ) ^ n * b := pow_succ (b : ℝ) n
  have hk_lo : ((k / b : ℕ) : ℝ) * b ≤ (k : ℝ) := by exact_mod_cast Nat.div_mul_le_self k b
  have hk_hi : ((k + 1 : ℕ) : ℝ) ≤ (((k / b + 1 : ℕ) : ℝ)) * b := by
    have hlt := Nat.lt_div_mul_add hb (a := k)
    exact_mod_cast (by linarith [Nat.add_one_mul (k / b) b] : k + 1 ≤ (k / b + 1) * b)
  have hx1 := (div_le_iff₀ hbn1).mp hx.1
  have hx2 := (lt_div_iff₀ hbn1).mp hx.2
  refine ⟨⟨(div_le_iff₀ hbn).mpr (by nlinarith), (lt_div_iff₀ hbn).mpr (by nlinarith)⟩, ?_⟩
  exact (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg _) hx1)).mpr
    ⟨hx1, by push_cast at hx2; exact hx2⟩

/-- The $m$-th dyadic bit $\lfloor x \cdot 2^m \rfloor \bmod 2$ of $x \in \mathbb{R}$. -/
noncomputable def dyadicBit (m : ℕ) (x : ℝ) : ℕ := ⌊x * (2 : ℝ) ^ m⌋₊ % 2

lemma dyadicBit_def (m : ℕ) (x : ℝ) : dyadicBit m x = ⌊x * (2 : ℝ) ^ m⌋₊ % 2 := rfl

@[simp, grind =] lemma dyadicBit_zero (x : ℝ) : dyadicBit 0 x = ⌊x⌋₊ % 2 := by simp [dyadicBit_def]

/-- Every dyadic bit is strictly less than $2$. -/
lemma dyadicBit_lt_two (m : ℕ) (x : ℝ) : dyadicBit m x < 2 := Nat.mod_lt _ (by omega)

/-- The $m$-th Rademacher step $2 \varepsilon_m(x) - 1 \in \{-1, 1\}$ of $x \in \mathbb{R}$. -/
noncomputable def rademacherStep (m : ℕ) (x : ℝ) : ℝ := 2 * (dyadicBit m x : ℝ) - 1

lemma rademacherStep_def (m : ℕ) (x : ℝ) : rademacherStep m x = 2 * (dyadicBit m x : ℝ) - 1 := rfl

@[simp, grind =] lemma abs_rademacherStep (m : ℕ) (x : ℝ) : |rademacherStep m x| = 1 := by
  rw [rademacherStep_def]; have h := dyadicBit_lt_two m x
  rcases (by omega : dyadicBit m x = 0 ∨ dyadicBit m x = 1) with hb | hb <;> norm_num [hb]

/-- Value of the dyadic random walk at generation $n$ and node $k$. -/
def dyadicRandomWalkNode : ℕ → ℕ → ℝ
  | 0, _ => 0
  | n + 1, k => dyadicRandomWalkNode n (k / 2) + if k % 2 = 1 then 1 else -1

lemma dyadicRandomWalkNode_def (n k : ℕ) :
    dyadicRandomWalkNode n k = match n with
      | 0 => 0
      | m + 1 => dyadicRandomWalkNode m (k / 2) + if k % 2 = 1 then 1 else -1 := by
  cases n <;> rfl

@[simp, grind =] lemma dyadicRandomWalkNode_zero (k : ℕ) : dyadicRandomWalkNode 0 k = 0 := rfl

@[simp, grind =] lemma dyadicRandomWalkNode_succ (n k : ℕ) :
    dyadicRandomWalkNode (n + 1) k =
      dyadicRandomWalkNode n (k / 2) + if k % 2 = 1 then 1 else -1 := rfl

/-- Step-function agreement of the Rademacher partial sum with `dyadicRandomWalkNode n k` on
$[k / 2^n, (k + 1) / 2^n)$. -/
theorem sum_rademacherStep_eq_dyadicRandomWalkNode {n k : ℕ} {x : ℝ}
    (hx : x ∈ Ico ((k : ℝ) / (2 : ℝ) ^ n) (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n)) :
    ∑ m ∈ Finset.Icc 1 n, rademacherStep m x = dyadicRandomWalkNode n k := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    obtain ⟨hx_p, hfl⟩ := mem_parent_Ico_of_mem_Ico (b := 2) (by omega) (by simpa using hx)
    rw [Finset.sum_Icc_succ_top (by omega), ih (by simpa using hx_p), dyadicRandomWalkNode_succ]
    congr 1; rw [rademacherStep_def, dyadicBit_def,
      show ⌊x * (2 : ℝ) ^ (n + 1)⌋₊ = k by simpa using hfl]
    rcases (by omega : k % 2 = 0 ∨ k % 2 = 1) with hm | hm <;> norm_num [hm]

/-- Dyadic martingale averaging identity for `dyadicRandomWalkNode`. -/
theorem dyadicRandomWalkNode_martingale (n k : ℕ) :
    dyadicRandomWalkNode n k =
      (dyadicRandomWalkNode (n + 1) (2 * k) + dyadicRandomWalkNode (n + 1) (2 * k + 1)) / 2 := by
  have h0 : (2 * k) / 2 = k := by omega
  have h1 : (2 * k + 1) / 2 = k := by omega
  simp [dyadicRandomWalkNode_succ, h0, h1, show (2 * k) % 2 = 0 by omega,
    show (2 * k + 1) % 2 = 1 by omega]; ring

/-- Unit parent-child increments for `dyadicRandomWalkNode`. -/
theorem abs_dyadicRandomWalkNode_succ_sub_parent (n k : ℕ) :
    |dyadicRandomWalkNode (n + 1) k - dyadicRandomWalkNode n (k / 2)| = 1 := by
  rw [dyadicRandomWalkNode_succ, add_sub_cancel_left]; split_ifs <;> norm_num

/-- Left-of-$1/2$ value of `dyadicRandomWalkNode`: at node $2^{k-1} - 1$ ($k \ge 2$), the random
walk equals $k - 2$. -/
theorem dyadicRandomWalkNode_left_of_half {k : ℕ} (hk : 2 ≤ k) :
    dyadicRandomWalkNode k (2 ^ (k - 1) - 1) = (k : ℝ) - 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩; clear hk
  induction m with
  | zero => norm_num [dyadicRandomWalkNode_succ, dyadicRandomWalkNode_zero]
  | succ m ih =>
    have hpow : 0 < 2 ^ (m + 1) := by positivity
    have hsplit : 2 ^ (m + 2) - 1 = (2 ^ (m + 1) - 1) * 2 + 1 := by rw [pow_succ 2 (m + 1)]; omega
    change dyadicRandomWalkNode (m + 2 + 1) (2 ^ (m + 2) - 1) = ((m + 3 : ℕ) : ℝ) - 2
    have ih' : dyadicRandomWalkNode (m + 2) (2 ^ (m + 1) - 1) = ((m + 2 : ℕ) : ℝ) - 2 := ih
    rw [dyadicRandomWalkNode_succ, show (2 ^ (m + 2) - 1) / 2 = 2 ^ (m + 1) - 1 by omega,
      show (2 ^ (m + 2) - 1) % 2 = 1 by omega, ih']; simp; ring

/-- Right-of-$1/2$ value of `dyadicRandomWalkNode`: at node $2^{k-1}$ ($k \ge 2$), the random
walk equals $-(k - 2)$. -/
theorem dyadicRandomWalkNode_right_of_half {k : ℕ} (hk : 2 ≤ k) :
    dyadicRandomWalkNode k (2 ^ (k - 1)) = -((k : ℝ) - 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩; clear hk
  induction m with
  | zero => norm_num [dyadicRandomWalkNode_succ, dyadicRandomWalkNode_zero]
  | succ m ih =>
    change dyadicRandomWalkNode (m + 2 + 1) (2 ^ (m + 2)) = -(((m + 3 : ℕ) : ℝ) - 2)
    have ih' : dyadicRandomWalkNode (m + 2) (2 ^ (m + 1)) = -(((m + 2 : ℕ) : ℝ) - 2) := ih
    rw [dyadicRandomWalkNode_succ, show 2 ^ (m + 2) / 2 = 2 ^ (m + 1) by rw [pow_succ]; omega,
      show 2 ^ (m + 2) % 2 = 0 by rw [pow_succ]; omega, ih']; simp; ring

/-- Unbounded jump of size $2(k - 2)$ across $1/2$ at generation $k \ge 2$ for the dyadic random
walk. -/
theorem abs_dyadicRandomWalkNode_half_jump {k : ℕ} (hk : 2 ≤ k) :
    |dyadicRandomWalkNode k (2 ^ (k - 1)) - dyadicRandomWalkNode k (2 ^ (k - 1) - 1)| =
      2 * ((k : ℝ) - 2) := by
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  rw [dyadicRandomWalkNode_right_of_half hk, dyadicRandomWalkNode_left_of_half hk,
    show -((k : ℝ) - 2) - ((k : ℝ) - 2) = -(2 * ((k : ℝ) - 2)) by ring, abs_neg,
    abs_of_nonneg (by linarith)]

/-- The $m$-th $4$-adic digit $\lfloor x \cdot 4^m \rfloor \bmod 4$ of $x \in \mathbb{R}$. -/
noncomputable def quadDigit (m : ℕ) (x : ℝ) : ℕ := ⌊x * (4 : ℝ) ^ m⌋₊ % 4

lemma quadDigit_def (m : ℕ) (x : ℝ) : quadDigit m x = ⌊x * (4 : ℝ) ^ m⌋₊ % 4 := rfl

@[simp, grind =] lemma quadDigit_zero (x : ℝ) : quadDigit 0 x = ⌊x⌋₊ % 4 := by simp [quadDigit_def]

/-- Every $4$-adic digit is strictly less than $4$. -/
lemma quadDigit_lt_four (m : ℕ) (x : ℝ) : quadDigit m x < 4 := Nat.mod_lt _ (by omega)

/-- Kahane's balanced $4$-adic sign: $+1$ on $\{0, 3\} \pmod 4$ and $-1$ on $\{1, 2\} \pmod 4$. -/
def kahaneSign (q : ℕ) : ℝ := if q % 4 = 0 ∨ q % 4 = 3 then 1 else -1

lemma kahaneSign_def (q : ℕ) : kahaneSign q = if q % 4 = 0 ∨ q % 4 = 3 then 1 else -1 := rfl

@[simp, grind =] lemma kahaneSign_mod_four (q : ℕ) : kahaneSign (q % 4) = kahaneSign q := by
  simp [kahaneSign_def]

@[simp, grind =] lemma abs_kahaneSign (q : ℕ) : |kahaneSign q| = 1 := by
  rw [kahaneSign_def]; split_ifs <;> norm_num

@[simp, grind =] lemma sq_kahaneSign (q : ℕ) : kahaneSign q ^ 2 = 1 := by
  rw [kahaneSign_def]; split_ifs <;> norm_num

@[simp] lemma sum_range_four_kahaneSign : ∑ q ∈ Finset.range 4, kahaneSign q = 0 := by
  norm_num [Finset.sum_range_succ, kahaneSign_def]

/-- The $m$-th step $W_m(x) \in \{-1, 1\}$ of Kahane's $4$-adic martingale. -/
noncomputable def kahaneStep (m : ℕ) (x : ℝ) : ℝ := kahaneSign (quadDigit m x)

lemma kahaneStep_def (m : ℕ) (x : ℝ) : kahaneStep m x = kahaneSign (quadDigit m x) := rfl

@[simp, grind =] lemma abs_kahaneStep (m : ℕ) (x : ℝ) : |kahaneStep m x| = 1 := abs_kahaneSign _

/-- Value of Kahane's $4$-adic martingale on the dyadic tree at generation $n$ and node $k$:
constant across odd splits $2m \to 2m + 1$ and incremented by `kahaneSign k` at even generations
$2m + 2$. -/
def kahaneNode (n k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (n / 2), kahaneSign ((if n % 2 = 0 then k else k / 2) / 4 ^ j)

lemma kahaneNode_def (n k : ℕ) :
    kahaneNode n k =
      ∑ j ∈ Finset.range (n / 2), kahaneSign ((if n % 2 = 0 then k else k / 2) / 4 ^ j) := rfl

@[simp, grind =] lemma kahaneNode_zero (k : ℕ) : kahaneNode 0 k = 0 := by simp [kahaneNode_def]

@[simp, grind =] lemma kahaneNode_odd (m k : ℕ) :
    kahaneNode (2 * m + 1) k = kahaneNode (2 * m) (k / 2) := by
  simp [kahaneNode_def, show (2 * m + 1) / 2 = m by omega, show (2 * m) / 2 = m by omega,
    show (2 * m + 1) % 2 = 1 by omega, show (2 * m) % 2 = 0 by omega]

@[simp, grind =] lemma kahaneNode_even_succ (m k : ℕ) :
    kahaneNode (2 * m + 2) k = kahaneNode (2 * m) (k / 4) + kahaneSign k := by
  simp only [kahaneNode_def, show (2 * m + 2) / 2 = m + 1 by omega, show (2 * m) / 2 = m by omega,
    show (2 * m + 2) % 2 = 0 by omega, show (2 * m) % 2 = 0 by omega, ↓reduceIte,
    Finset.sum_range_succ', pow_zero, Nat.div_one]
  congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [Nat.div_div_eq_div_mul, ← pow_succ']

/-- Explicit digit-sum representation of `kahaneNode (2 * n) k` at even generations. -/
lemma kahaneNode_two_mul (n k : ℕ) :
    kahaneNode (2 * n) k = ∑ j ∈ Finset.range n, kahaneSign (k / 4 ^ j) := by
  simp [kahaneNode_def, show (2 * n) / 2 = n by omega, show (2 * n) % 2 = 0 by omega]

/-- Step-function agreement of Kahane's $4$-adic partial sum with `kahaneNode (2 * n) k` on
$[k / 2^{2n}, (k + 1) / 2^{2n})$. -/
theorem sum_kahaneStep_eq_kahaneNode {n k : ℕ} {x : ℝ}
    (hx : x ∈ Ico ((k : ℝ) / (2 : ℝ) ^ (2 * n)) (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (2 * n))) :
    ∑ m ∈ Finset.Icc 1 n, kahaneStep m x = kahaneNode (2 * n) k := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    have hx4 : x ∈ Ico ((k : ℝ) / (4 : ℝ) ^ (n + 1)) (((k + 1 : ℕ) : ℝ) / (4 : ℝ) ^ (n + 1)) := by
      rwa [← show (2 : ℝ) ^ (2 * (n + 1)) = (4 : ℝ) ^ (n + 1) by rw [pow_mul]; norm_num]
    obtain ⟨hx_p, hfl⟩ := mem_parent_Ico_of_mem_Ico (b := 4) (by omega) (by simpa using hx4)
    have hx_p2 : x ∈ Ico (((k / 4 : ℕ) : ℝ) / (2 : ℝ) ^ (2 * n))
        ((((k / 4 + 1 : ℕ) : ℝ)) / (2 : ℝ) ^ (2 * n)) := by
      rwa [show (2 : ℝ) ^ (2 * n) = (4 : ℝ) ^ n by rw [pow_mul]; norm_num]
    rw [Finset.sum_Icc_succ_top (by omega), ih hx_p2,
      show 2 * (n + 1) = 2 * n + 2 by omega, kahaneNode_even_succ]
    congr 1; rw [kahaneStep_def, quadDigit_def,
      show ⌊x * (4 : ℝ) ^ (n + 1)⌋₊ = k by simpa using hfl, kahaneSign_mod_four]

/-- Dyadic martingale averaging identity for `kahaneNode` at every generation $n$. -/
theorem kahaneNode_martingale (n k : ℕ) :
    kahaneNode n k = (kahaneNode (n + 1) (2 * k) + kahaneNode (n + 1) (2 * k + 1)) / 2 := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · simp only [kahaneNode_odd, show (2 * k) / 2 = k by omega, show (2 * k + 1) / 2 = k by omega]
    ring
  · rw [show 2 * m + 1 + 1 = 2 * m + 2 by omega]
    simp only [kahaneNode_odd, kahaneNode_even_succ, show (2 * k) / 4 = k / 2 by omega,
      show (2 * k + 1) / 4 = k / 2 by omega]
    have hsign : kahaneSign (2 * k) + kahaneSign (2 * k + 1) = 0 := by
      rw [kahaneSign_def, kahaneSign_def]
      rcases (by omega : k % 2 = 0 ∨ k % 2 = 1) with hk | hk
      · simp [show (2 * k) % 4 = 0 by omega, show (2 * k + 1) % 4 = 1 by omega]
      · simp [show (2 * k) % 4 = 2 by omega, show (2 * k + 1) % 4 = 3 by omega]
    linarith

/-- Parent-child increments of `kahaneNode` are bounded by $1$ at every generation. -/
theorem abs_kahaneNode_succ_sub_parent_le (n k : ℕ) :
    |kahaneNode (n + 1) k - kahaneNode n (k / 2)| ≤ 1 := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · simp [kahaneNode_odd]
  · rw [show 2 * m + 1 + 1 = 2 * m + 2 by omega, kahaneNode_even_succ, kahaneNode_odd,
      Nat.div_div_eq_div_mul, add_sub_cancel_left, abs_kahaneSign]

private lemma abs_kahaneNode_even_mod_sub_le (m : ℕ) :
    ∀ {k : ℕ}, k < 4 ^ m → |kahaneNode (2 * m) ((k + 1) % 4 ^ m) - kahaneNode (2 * m) k| ≤ 2 := by
  induction m with
  | zero => intro _ _; simp
  | succ m ih =>
    intro k hk
    rw [show 2 * (m + 1) = 2 * m + 2 by omega, kahaneNode_even_succ, kahaneNode_even_succ]
    have hk_div : k / 4 < 4 ^ m := by rw [pow_succ] at hk; omega
    by_cases hwrap : k + 1 = 4 ^ (m + 1)
    · have hk3 : k % 4 = 3 := by
        have := dvd_pow_self 4 (Nat.succ_ne_zero m); omega
      have hdiv_wrap : (k / 4 + 1) % 4 ^ m = 0 := by
        have : k / 4 + 1 = 4 ^ m := by rw [pow_succ] at hwrap; omega
        simp [this]
      rw [hwrap, Nat.mod_self, Nat.zero_div, show kahaneSign 0 = 1 by simp [kahaneSign_def],
        show kahaneSign k = 1 by simp [kahaneSign_def, hk3], add_sub_add_right_eq_sub]
      simpa [hdiv_wrap] using ih hk_div
    · have hk1 : k + 1 < 4 ^ (m + 1) := by omega
      rw [Nat.mod_eq_of_lt hk1]
      rcases (by omega : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3) with h0 | h1 | h2 | h3
      · rw [show (k + 1) / 4 = k / 4 by omega]
        simp [kahaneSign_def, h0, show (k + 1) % 4 = 1 by omega]; norm_num
      · rw [show (k + 1) / 4 = k / 4 by omega]
        simp [kahaneSign_def, h1, show (k + 1) % 4 = 2 by omega]
      · rw [show (k + 1) / 4 = k / 4 by omega]
        simp [kahaneSign_def, h2, show (k + 1) % 4 = 3 by omega]; norm_num
      · have hd : (k + 1) / 4 = (k / 4 + 1) % 4 ^ m := by
          rw [show (k + 1) / 4 = k / 4 + 1 by omega,
            Nat.mod_eq_of_lt (by rw [pow_succ] at hk1; omega)]
        rw [hd, show kahaneSign (k + 1) = 1 by simp [kahaneSign_def, show (k + 1) % 4 = 0 by omega],
          show kahaneSign k = 1 by simp [kahaneSign_def, h3], add_sub_add_right_eq_sub]
        exact ih hk_div

/-- Uniform circular adjacent-jump bound $\le 2$ for Kahane's martingale at every generation $n$
and node $k < 2^n$. -/
theorem abs_kahaneNode_mod_sub_le {n k : ℕ} (hk : k < 2 ^ n) :
    |kahaneNode n ((k + 1) % 2 ^ n) - kahaneNode n k| ≤ 2 := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · have hpow : 2 ^ (2 * m) = 4 ^ m := by rw [pow_mul]; norm_num
    rw [hpow] at hk ⊢; exact abs_kahaneNode_even_mod_sub_le m hk
  · have hpow : 2 ^ (2 * m + 1) = 2 * 4 ^ m := by rw [pow_succ', pow_mul]; norm_num
    simp only [kahaneNode_odd]
    have hk_div : k / 2 < 4 ^ m := by omega
    by_cases hwrap : k + 1 = 2 ^ (2 * m + 1)
    · rw [hwrap, Nat.mod_self, Nat.zero_div]
      simpa [show (k / 2 + 1) % 4 ^ m = 0 by simp [show k / 2 + 1 = 4 ^ m by omega]] using
        abs_kahaneNode_even_mod_sub_le m hk_div
    · have hk1 : k + 1 < 2 ^ (2 * m + 1) := by omega
      rw [Nat.mod_eq_of_lt hk1]
      rcases (by omega : k % 2 = 0 ∨ k % 2 = 1) with hev | hodd
      · rw [show (k + 1) / 2 = k / 2 by omega, sub_self, abs_zero]; norm_num
      · rw [show (k + 1) / 2 = k / 2 + 1 by omega,
          ← Nat.mod_eq_of_lt (show k / 2 + 1 < 4 ^ m by omega)]
        exact abs_kahaneNode_even_mod_sub_le m hk_div

/-- Uniform linear adjacent-jump bound $\le 2$ for Kahane's martingale across interior dyadic
intervals ($k + 1 < 2^n$). -/
theorem abs_kahaneNode_succ_sub_le {n k : ℕ} (hk : k + 1 < 2 ^ n) :
    |kahaneNode n (k + 1) - kahaneNode n k| ≤ 2 := by
  simpa [Nat.mod_eq_of_lt hk] using abs_kahaneNode_mod_sub_le (n := n) (k := k) (by omega)

end DyadicAndKahane

/-! ### 2. Combinatorial Stopping-Time Growth of `kahaneNode` -/

section StoppingTimeGrowth

private def kahaneBlockSum (d u : ℕ) : ℝ := ∑ j ∈ Finset.range d, kahaneSign (u / 4 ^ j)

private lemma kahaneBlockSum_zero (u : ℕ) : kahaneBlockSum 0 u = 0 := by simp [kahaneBlockSum]

private lemma kahaneBlockSum_succ_mul_add (d v q : ℕ) (hq : q < 4) :
    kahaneBlockSum (d + 1) (4 * v + q) = kahaneBlockSum d v + kahaneSign q := by
  rw [kahaneBlockSum, Finset.sum_range_succ', pow_zero, Nat.div_one,
    ← kahaneSign_mod_four (4 * v + q), show (4 * v + q) % 4 = q by omega, kahaneBlockSum]
  refine congrArg (· + kahaneSign q) (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [show 4 ^ (j + 1) = 4 * 4 ^ j from pow_succ' 4 j, ← Nat.div_div_eq_div_mul,
    show (4 * v + q) / 4 = v by omega]

private lemma sum_range_four_pow_succ (d : ℕ) (f : ℕ → ℝ) :
    ∑ u ∈ Finset.range (4 ^ (d + 1)), f u =
      ∑ v ∈ Finset.range (4 ^ d), ∑ q ∈ Finset.range 4, f (4 * v + q) := by
  rw [← Finset.sum_product']
  refine Finset.sum_bij' (fun u _ ↦ (u / 4, u % 4)) (fun p _ ↦ 4 * p.1 + p.2) ?_ ?_ ?_ ?_ ?_
  · intro u hu; rw [Finset.mem_range, pow_succ] at hu
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
  · rintro ⟨v, q⟩ hp; rcases Finset.mem_product.mp hp with ⟨hv, hq⟩
    rw [Finset.mem_range] at hv hq ⊢; rw [pow_succ]; omega
  · intro _ _; dsimp; omega
  · rintro ⟨v, q⟩ hp; rcases Finset.mem_product.mp hp with ⟨_, hq⟩
    rw [Finset.mem_range] at hq; ext <;> dsimp <;> omega
  · intro _ _; dsimp; congr 1; omega

private lemma sum_kahaneBlockSum_sq (d : ℕ) :
    ∑ u ∈ Finset.range (4 ^ d), kahaneBlockSum d u ^ 2 = (d : ℝ) * (4 : ℝ) ^ d := by
  induction d with
  | zero => simp [kahaneBlockSum_zero]
  | succ d ih =>
    rw [sum_range_four_pow_succ]
    have hinner : ∀ v, ∑ q ∈ Finset.range 4, kahaneBlockSum (d + 1) (4 * v + q) ^ 2 =
        4 * kahaneBlockSum d v ^ 2 + 4 := fun v ↦ by
      rw [Finset.sum_congr rfl fun q hq ↦ by
        rw [kahaneBlockSum_succ_mul_add d v q (Finset.mem_range.mp hq)]]
      have hexp : ∀ q ∈ Finset.range 4, (kahaneBlockSum d v + kahaneSign q) ^ 2 =
          kahaneBlockSum d v ^ 2 + 2 * kahaneBlockSum d v * kahaneSign q + 1 :=
        fun q _ ↦ by nlinarith [sq_kahaneSign q]
      rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, sum_range_four_kahaneSign, mul_zero, add_zero,
        Finset.sum_const, Finset.sum_const, Finset.card_range, nsmul_eq_mul, nsmul_eq_mul]
      norm_num
    simp_rw [hinner, Finset.sum_add_distrib, ← Finset.mul_sum, ih]
    simp [pow_succ]; ring

private lemma sum_kahaneBlockSum_pow_four_le (d : ℕ) :
    ∑ u ∈ Finset.range (4 ^ d), kahaneBlockSum d u ^ 4 ≤ 3 * (d : ℝ) ^ 2 * (4 : ℝ) ^ d := by
  induction d with
  | zero => simp [kahaneBlockSum_zero]
  | succ d ih =>
    rw [sum_range_four_pow_succ]
    have hinner : ∀ v, ∑ q ∈ Finset.range 4, kahaneBlockSum (d + 1) (4 * v + q) ^ 4 =
        4 * kahaneBlockSum d v ^ 4 + 24 * kahaneBlockSum d v ^ 2 + 4 := fun v ↦ by
      rw [Finset.sum_congr rfl fun q hq ↦ by
        rw [kahaneBlockSum_succ_mul_add d v q (Finset.mem_range.mp hq)]]
      have hexp : ∀ q ∈ Finset.range 4, (kahaneBlockSum d v + kahaneSign q) ^ 4 =
          (kahaneBlockSum d v ^ 4 + 6 * kahaneBlockSum d v ^ 2 + 1) +
            (4 * kahaneBlockSum d v ^ 3 + 4 * kahaneBlockSum d v) * kahaneSign q := fun q _ ↦ by
        have hsq := sq_kahaneSign q
        have h4 : kahaneSign q ^ 4 = 1 := by nlinarith
        have h3 : kahaneSign q ^ 3 = kahaneSign q := by nlinarith
        calc (kahaneBlockSum d v + kahaneSign q) ^ 4
            = kahaneBlockSum d v ^ 4 + 4 * kahaneBlockSum d v ^ 3 * kahaneSign q +
                6 * kahaneBlockSum d v ^ 2 * kahaneSign q ^ 2 +
                4 * kahaneBlockSum d v * kahaneSign q ^ 3 + kahaneSign q ^ 4 := by ring
          _ = _ := by rw [hsq, h3, h4]; ring
      rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, ← Finset.mul_sum,
        sum_range_four_kahaneSign, mul_zero, add_zero, Finset.sum_add_distrib,
        Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul]
      ring
    simp_rw [hinner]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      sum_kahaneBlockSum_sq, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one, pow_succ (4 : ℝ) d]
    have h4d : (0 : ℝ) ≤ (4 : ℝ) ^ d := by positivity
    nlinarith [ih]

private def flipQuadDigit (q : ℕ) : ℕ := if q % 2 = 0 then q + 1 else q - 1

private lemma flipQuadDigit_lt_four {q : ℕ} (hq : q < 4) : flipQuadDigit q < 4 := by
  dsimp [flipQuadDigit]; split_ifs <;> omega

private lemma flipQuadDigit_involutive {q : ℕ} (hq : q < 4) :
    flipQuadDigit (flipQuadDigit q) = q := by
  rcases (by omega : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3) with rfl | rfl | rfl | rfl <;> rfl

private lemma kahaneSign_flipQuadDigit {q : ℕ} (hq : q < 4) :
    kahaneSign (flipQuadDigit q) = -kahaneSign q := by
  rcases (by omega : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3) with rfl | rfl | rfl | rfl <;>
    norm_num [flipQuadDigit, kahaneSign_def]

private def flipQuadNum : ℕ → ℕ → ℕ
  | 0, _ => 0
  | d + 1, u => 4 * flipQuadNum d (u / 4) + flipQuadDigit (u % 4)

private lemma flipQuadNum_lt (d : ℕ) {u : ℕ} (hu : u < 4 ^ d) : flipQuadNum d u < 4 ^ d := by
  induction d generalizing u with
  | zero => simp [flipQuadNum]
  | succ d ih =>
    rw [flipQuadNum, pow_succ]
    have h1 := ih (u := u / 4) (by rw [pow_succ] at hu; omega)
    have h2 := flipQuadDigit_lt_four (q := u % 4) (by omega); omega

private lemma flipQuadNum_involutive (d : ℕ) {u : ℕ} (hu : u < 4 ^ d) :
    flipQuadNum d (flipQuadNum d u) = u := by
  induction d generalizing u with
  | zero => simp [flipQuadNum]; omega
  | succ d ih =>
    have hq : flipQuadDigit (u % 4) < 4 := flipQuadDigit_lt_four (by omega)
    rw [flipQuadNum, flipQuadNum, show (4 * flipQuadNum d (u / 4) + flipQuadDigit (u % 4)) / 4 =
        flipQuadNum d (u / 4) by omega,
      show (4 * flipQuadNum d (u / 4) + flipQuadDigit (u % 4)) % 4 = flipQuadDigit (u % 4) by omega,
      ih (by rw [pow_succ] at hu; omega), flipQuadDigit_involutive (by omega)]; omega

private lemma kahaneBlockSum_flipQuadNum (d u : ℕ) :
    kahaneBlockSum d (flipQuadNum d u) = -kahaneBlockSum d u := by
  induction d generalizing u with
  | zero => simp [kahaneBlockSum_zero]
  | succ d ih =>
    have hu_eq : 4 * (u / 4) + u % 4 = u := by omega
    rw [flipQuadNum, kahaneBlockSum_succ_mul_add d _ _ (flipQuadDigit_lt_four (by omega)),
      ih (u / 4), kahaneSign_flipQuadDigit (by omega), ← hu_eq,
      kahaneBlockSum_succ_mul_add d (u / 4) (u % 4) (by omega), hu_eq]; ring

private lemma card_flip_neg_eq (d : ℕ) (P : ℝ → Prop) [DecidablePred P]
    [DecidablePred fun x ↦ P (-x)] :
    ((Finset.range (4 ^ d)).filter fun u ↦ P (kahaneBlockSum d u)).card =
      ((Finset.range (4 ^ d)).filter fun u ↦ P (-kahaneBlockSum d u)).card := by
  refine Finset.card_bij (fun u _ ↦ flipQuadNum d u) ?_ ?_ ?_
  · intro u hu; rcases Finset.mem_filter.mp hu with ⟨hur, hup⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (flipQuadNum_lt d (Finset.mem_range.mp hur)),
      by rwa [kahaneBlockSum_flipQuadNum, neg_neg]⟩
  · intro u₁ hu₁ u₂ hu₂ heq
    have := congrArg (flipQuadNum d) heq
    rwa [flipQuadNum_involutive d (Finset.mem_range.mp (Finset.mem_filter.mp hu₁).1),
      flipQuadNum_involutive d (Finset.mem_range.mp (Finset.mem_filter.mp hu₂).1)] at this
  · intro v hv; rcases Finset.mem_filter.mp hv with ⟨hvr, hvn⟩
    have hv_lt := Finset.mem_range.mp hvr
    exact ⟨flipQuadNum d v, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (flipQuadNum_lt d hv_lt),
      by rwa [kahaneBlockSum_flipQuadNum]⟩, flipQuadNum_involutive d hv_lt⟩

private lemma card_kahaneBlockSum_gt_sqrt (L : ℕ) (hL : 1 ≤ L) :
    (4 ^ (4 * L) : ℝ) ≤
      24 * (((Finset.range (4 ^ (4 * L))).filter fun u ↦
        Real.sqrt (2 * L : ℝ) < kahaneBlockSum (4 * L) u).card : ℝ) := by
  set d := 4 * L
  let S_sq := (Finset.range (4 ^ d)).filter fun u ↦ (2 * L : ℝ) < kahaneBlockSum d u ^ 2
  let S_pos := (Finset.range (4 ^ d)).filter fun u ↦ Real.sqrt (2 * L : ℝ) < kahaneBlockSum d u
  let S_neg := (Finset.range (4 ^ d)).filter fun u ↦ Real.sqrt (2 * L : ℝ) < -kahaneBlockSum d u
  have h2L : (0 : ℝ) ≤ 2 * L := by positivity
  have hL_pos : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.range (4 ^ d))
    (fun u ↦ (2 * L : ℝ) < kahaneBlockSum d u ^ 2) (fun u ↦ kahaneBlockSum d u ^ 2)).symm
  have hsmall : ∑ u ∈ (Finset.range (4 ^ d)).filter
        (fun u ↦ ¬ (2 * L : ℝ) < kahaneBlockSum d u ^ 2),
      kahaneBlockSum d u ^ 2 ≤ (2 * L : ℝ) * (4 : ℝ) ^ d :=
    (Finset.sum_le_sum fun _ hu ↦ not_lt.mp (Finset.mem_filter.mp hu).2).trans <|
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ h2L).trans_eq
        (by simp [mul_comm])
  have hbig : (2 * L : ℝ) * (4 : ℝ) ^ d ≤ ∑ u ∈ S_sq, kahaneBlockSum d u ^ 2 := by
    have htot := sum_kahaneBlockSum_sq d
    rw [show (d : ℝ) = 4 * (L : ℝ) by dsimp [d]; push_cast; ring] at htot; linarith
  have hcs : (∑ u ∈ S_sq, kahaneBlockSum d u ^ 2) ^ 2 ≤
      (S_sq.card : ℝ) * ∑ u ∈ S_sq, kahaneBlockSum d u ^ 4 := by
    have hcs0 := Finset.sum_mul_sq_le_sq_mul_sq S_sq (fun _ ↦ (1 : ℝ))
      (fun u ↦ kahaneBlockSum d u ^ 2)
    simpa only [one_pow, Finset.sum_const, nsmul_eq_mul, one_mul, mul_one, ← pow_mul] using hcs0
  have h4_le : ∑ u ∈ S_sq, kahaneBlockSum d u ^ 4 ≤ 48 * (L : ℝ) ^ 2 * (4 : ℝ) ^ d :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ by positivity)
      |>.trans ((sum_kahaneBlockSum_pow_four_le d).trans_eq (by dsimp [d]; push_cast; ring))
  have hcard_sq : (4 : ℝ) ^ d ≤ 12 * (S_sq.card : ℝ) := by
    refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < 4 * (L : ℝ) ^ 2 * (4 : ℝ) ^ d)
    calc (4 * (L : ℝ) ^ 2 * (4 : ℝ) ^ d) * (4 : ℝ) ^ d
        = ((2 * L : ℝ) * (4 : ℝ) ^ d) ^ 2 := by ring
      _ ≤ (∑ u ∈ S_sq, kahaneBlockSum d u ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) hbig 2
      _ ≤ (S_sq.card : ℝ) * ∑ u ∈ S_sq, kahaneBlockSum d u ^ 4 := hcs
      _ ≤ (S_sq.card : ℝ) * (48 * (L : ℝ) ^ 2 * (4 : ℝ) ^ d) :=
          mul_le_mul_of_nonneg_left h4_le (Nat.cast_nonneg _)
      _ = (4 * (L : ℝ) ^ 2 * (4 : ℝ) ^ d) * (12 * (S_sq.card : ℝ)) := by ring
  have hS_sub : S_sq ⊆ S_pos ∪ S_neg := fun u hu ↦ by
    rcases Finset.mem_filter.mp hu with ⟨hur, hsq⟩
    have habs : Real.sqrt (2 * L : ℝ) < |kahaneBlockSum d u| := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt h2L hsq
    rcases lt_abs.mp habs with hp | hn
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hur, hp⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hur, hn⟩)
  have hcard_eq : S_pos.card = S_neg.card := card_flip_neg_eq d (fun x ↦ Real.sqrt (2 * L : ℝ) < x)
  have hcard_le : S_sq.card ≤ 2 * S_pos.card :=
    (Finset.card_le_card hS_sub).trans ((Finset.card_union_le S_pos S_neg).trans_eq (by omega))
  have : (S_sq.card : ℝ) ≤ 2 * (S_pos.card : ℝ) := by exact_mod_cast hcard_le
  linarith

private lemma kahaneNode_two_mul_shift (n D k u : ℕ) (hu : u < 4 ^ D) :
    kahaneNode (2 * (n + D)) (k * 4 ^ D + u) = kahaneNode (2 * n) k + kahaneBlockSum D u := by
  rw [kahaneNode_two_mul, kahaneNode_two_mul, kahaneBlockSum, add_comm n D,
    Finset.sum_range_add, add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h4D : 0 < 4 ^ D := by positivity
    rw [pow_add, ← Nat.div_div_eq_div_mul, show (k * 4 ^ D + u) / 4 ^ D = k by
      rw [add_comm, Nat.add_mul_div_right _ _ h4D, Nat.div_eq_of_lt hu, zero_add]]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    have hpow : 4 ^ D = 4 * (4 ^ (D - j - 1) * 4 ^ j) := by
      have hD : D = (D - j - 1) + j + 1 := by omega
      conv_lhs => rw [hD, pow_succ, pow_add]
      ring
    have hdiv : (k * 4 ^ D + u) / 4 ^ j = 4 * (k * 4 ^ (D - j - 1)) + u / 4 ^ j := by
      rw [show k * 4 ^ D + u = u + (4 * (k * 4 ^ (D - j - 1))) * 4 ^ j by rw [hpow]; ring,
        Nat.add_mul_div_right _ _ (by positivity), add_comm]
    rw [hdiv, ← kahaneSign_mod_four (4 * _ + _),
      show (4 * (k * 4 ^ (D - j - 1)) + u / 4 ^ j) % 4 = (u / 4 ^ j) % 4 by omega,
      kahaneSign_mod_four]

private lemma kahaneBlockSum_add (d₁ d₂ u : ℕ) :
    kahaneBlockSum (d₁ + d₂) u = kahaneBlockSum d₁ u + kahaneBlockSum d₂ (u / 4 ^ d₁) := by
  rw [kahaneBlockSum, Finset.sum_range_add, kahaneBlockSum, kahaneBlockSum]
  exact congrArg (kahaneBlockSum d₁ u + ·) (Finset.sum_congr rfl fun _ _ ↦ by
    rw [Nat.div_div_eq_div_mul, ← pow_add])

private lemma card_kahaneBlockSum_multi_gt (L N : ℕ) (hL : 1 ≤ L) :
    (4 ^ (4 * L * N) : ℝ) * ((1 / 24 : ℝ) ^ N) ≤
      (((Finset.range (4 ^ (4 * L * N))).filter fun u ↦
        (N : ℝ) * Real.sqrt (2 * L : ℝ) ≤ kahaneBlockSum (4 * L * N) u).card : ℝ) := by
  induction N with
  | zero => simp [kahaneBlockSum_zero]
  | succ N ih =>
    set d := 4 * L; set D := 4 * L * N
    let A := (Finset.range (4 ^ D)).filter fun v ↦
      (N : ℝ) * Real.sqrt (2 * L : ℝ) ≤ kahaneBlockSum D v
    let B := (Finset.range (4 ^ d)).filter fun w ↦ Real.sqrt (2 * L : ℝ) < kahaneBlockSum d w
    let T := (Finset.range (4 ^ (4 * L * (N + 1)))).filter fun u ↦
      ((N + 1 : ℕ) : ℝ) * Real.sqrt (2 * L : ℝ) ≤ kahaneBlockSum (4 * L * (N + 1)) u
    have hD_add : 4 * L * (N + 1) = D + d := by dsimp [D, d]; ring
    have hprod_le : A.card * B.card ≤ T.card := by
      rw [← Finset.card_product]
      refine Finset.card_le_card_of_injOn (fun p : ℕ × ℕ ↦ p.2 * 4 ^ D + p.1) ?_ ?_
      · rintro ⟨v, w⟩ hp
        rcases Finset.mem_product.mp hp with ⟨hvA, hwB⟩
        rcases Finset.mem_filter.mp hvA with ⟨hvr, hv_sum⟩
        rcases Finset.mem_filter.mp hwB with ⟨hwr, hw_sum⟩
        rw [Finset.mem_range] at hvr hwr
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩
        · rw [hD_add, pow_add]; nlinarith [pow_pos (by omega : 0 < 4) D]
        · have hshift := kahaneNode_two_mul_shift d D w v hvr
          rw [kahaneNode_two_mul, kahaneNode_two_mul] at hshift
          change _ ≤ kahaneBlockSum (4 * L * (N + 1)) (w * 4 ^ D + v)
          rw [show 4 * L * (N + 1) = d + D by dsimp [d, D]; ring, kahaneBlockSum,
            show ∑ j ∈ Finset.range (d + D), kahaneSign ((w * 4 ^ D + v) / 4 ^ j) =
              kahaneBlockSum d w + kahaneBlockSum D v by simpa [kahaneBlockSum] using hshift]
          push_cast; linarith
      · rintro ⟨v₁, w₁⟩ hp₁ ⟨v₂, w₂⟩ hp₂ heq
        have hv₁ := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_product.mp hp₁).1).1
        have hv₂ := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_product.mp hp₂).1).1
        dsimp at heq; have h4D : 0 < 4 ^ D := by positivity
        have hw_eq : w₁ = w₂ := by
          have h1 : (w₁ * 4 ^ D + v₁) / 4 ^ D = w₁ := by
            rw [add_comm, Nat.add_mul_div_right _ _ h4D, Nat.div_eq_of_lt hv₁, zero_add]
          have h2 : (w₂ * 4 ^ D + v₂) / 4 ^ D = w₂ := by
            rw [add_comm, Nat.add_mul_div_right _ _ h4D, Nat.div_eq_of_lt hv₂, zero_add]
          rw [← h1, heq, h2]
        subst hw_eq; ext <;> omega
    have hB_card : (4 ^ d : ℝ) * (1 / 24 : ℝ) ≤ (B.card : ℝ) := by
      linarith [card_kahaneBlockSum_gt_sqrt L hL]
    calc (4 ^ (4 * L * (N + 1)) : ℝ) * ((1 / 24 : ℝ) ^ (N + 1))
        = ((4 ^ D : ℝ) * ((1 / 24 : ℝ) ^ N)) * ((4 ^ d : ℝ) * (1 / 24 : ℝ)) := by
            rw [hD_add, pow_add, pow_succ]; ring
      _ ≤ (A.card : ℝ) * (B.card : ℝ) := mul_le_mul ih hB_card (by positivity) (Nat.cast_nonneg _)
      _ = ((A.card * B.card : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ (T.card : ℝ) := by exact_mod_cast hprod_le

private lemma card_kahaneBlockSum_multi_lt_neg (L N : ℕ) (hL : 1 ≤ L) :
    (4 ^ (4 * L * N) : ℝ) * ((1 / 24 : ℝ) ^ N) ≤
      (((Finset.range (4 ^ (4 * L * N))).filter fun u ↦
        kahaneBlockSum (4 * L * N) u ≤ -(N : ℝ) * Real.sqrt (2 * L : ℝ)).card : ℝ) := by
  classical
  have hbij := card_flip_neg_eq (4 * L * N) (fun x ↦ (N : ℝ) * Real.sqrt (2 * L : ℝ) ≤ x)
  have heq : ((Finset.range (4 ^ (4 * L * N))).filter fun u ↦
      (N : ℝ) * Real.sqrt (2 * L : ℝ) ≤ -kahaneBlockSum (4 * L * N) u) =
      ((Finset.range (4 ^ (4 * L * N))).filter fun u ↦
        kahaneBlockSum (4 * L * N) u ≤ -(N : ℝ) * Real.sqrt (2 * L : ℝ)) := by
    ext u; simp only [Finset.mem_filter]; exact and_congr_right fun _ ↦ ⟨ fun h ↦ by linarith,
      fun h ↦ by linarith⟩
  rw [← heq, ← hbij]; exact card_kahaneBlockSum_multi_gt L N hL

private noncomputable def quadInterval (p : ℕ × ℕ) : Set ℝ :=
  Ico ((p.2 : ℝ) / (4 : ℝ) ^ p.1) (((p.2 + 1 : ℕ) : ℝ) / (4 : ℝ) ^ p.1)

private lemma quadInterval_child_subset {n D k u : ℕ} (hu : u < 4 ^ D) :
    quadInterval (n + D, k * 4 ^ D + u) ⊆ quadInterval (n, k) := by
  intro x hx; dsimp [quadInterval] at hx ⊢
  have h4n : (0 : ℝ) < (4 : ℝ) ^ n := by positivity
  have h4nD : (0 : ℝ) < (4 : ℝ) ^ (n + D) := by positivity
  have hpow : (4 : ℝ) ^ (n + D) = (4 : ℝ) ^ n * (4 : ℝ) ^ D := pow_add 4 n D
  have hu1 : ((u + 1 : ℕ) : ℝ) ≤ (4 : ℝ) ^ D := by exact_mod_cast (show u + 1 ≤ 4 ^ D by omega)
  have hx1 := (div_le_iff₀ h4nD).mp hx.1; rw [hpow] at hx1
  have hx2 := (lt_div_iff₀ h4nD).mp hx.2; rw [hpow] at hx2
  have hk_le : (k : ℝ) * (4 : ℝ) ^ D ≤ ((k * 4 ^ D + u : ℕ) : ℝ) := by
    push_cast; linarith [Nat.cast_nonneg (α := ℝ) u]
  have hk_hi : ((k * 4 ^ D + u + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * (4 : ℝ) ^ D := by
    push_cast; push_cast at hu1; linarith
  exact ⟨(div_le_iff₀ h4n).mpr (by nlinarith), (lt_div_iff₀ h4n).mpr (by nlinarith)⟩

private lemma quadInterval_disjoint_of_ne_same_level {n k₁ k₂ : ℕ} (hne : k₁ ≠ k₂) :
    Disjoint (quadInterval (n, k₁)) (quadInterval (n, k₂)) := by
  rw [Set.disjoint_iff]; rintro x ⟨hx₁, hx₂⟩
  have h4n : (0 : ℝ) < (4 : ℝ) ^ n := by positivity
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : ((k₁ + 1 : ℕ) : ℝ) / (4 : ℝ) ^ n ≤ (k₂ : ℝ) / (4 : ℝ) ^ n :=
      div_le_div_of_nonneg_right (by exact_mod_cast (show k₁ + 1 ≤ k₂ by omega)) h4n.le
    linarith [hx₁.2, hx₂.1]
  · have : ((k₂ + 1 : ℕ) : ℝ) / (4 : ℝ) ^ n ≤ (k₁ : ℝ) / (4 : ℝ) ^ n :=
      div_le_div_of_nonneg_right (by exact_mod_cast (show k₂ + 1 ≤ k₁ by omega)) h4n.le
    linarith [hx₂.2, hx₁.1]

private lemma epoch_split_node (K n k : ℕ) (hn : 1 ≤ n) (hk : k < 4 ^ n) :
    let D := 4 * n * K ^ 2
    ∃ G_stop G_surv : Finset ℕ,
      (∀ k' ∈ G_stop, k' < 4 ^ (n + D) ∧ quadInterval (n + D, k') ⊆ quadInterval (n, k) ∧
        (K ^ 2 : ℝ) * Real.sqrt (2 * n : ℝ) ≤ |kahaneNode (2 * (n + D)) k'|) ∧
      (∀ k' ∈ G_surv, k' < 4 ^ (n + D) ∧ quadInterval (n + D, k') ⊆ quadInterval (n, k)) ∧
      Disjoint G_stop G_surv ∧ (G_stop ∪ G_surv).card = 4 ^ D ∧
      (4 ^ D : ℝ) * ((1 / 24 : ℝ) ^ (K ^ 2)) ≤ (G_stop.card : ℝ) := by
  classical
  intro D
  let U_good : Finset ℕ :=
    if 0 ≤ kahaneNode (2 * n) k then
      (Finset.range (4 ^ D)).filter fun u ↦ (K ^ 2 : ℝ) * Real.sqrt (2 * n : ℝ) ≤ kahaneBlockSum D u
    else
      (Finset.range (4 ^ D)).filter fun u ↦
        kahaneBlockSum D u ≤ -(K ^ 2 : ℝ) * Real.sqrt (2 * n : ℝ)
  let U_bad : Finset ℕ := (Finset.range (4 ^ D)) \ U_good
  let shiftFun : ℕ → ℕ := fun u ↦ k * 4 ^ D + u
  have hshift_inj : Function.Injective shiftFun := fun _ _ h ↦ by dsimp [shiftFun] at h; omega
  have hu_sub : U_good ⊆ Finset.range (4 ^ D) := by
    dsimp [U_good]; split_ifs <;> exact Finset.filter_subset _ _
  refine ⟨U_good.image shiftFun, U_bad.image shiftFun, ?_, ?_, ?_, ?_, ?_⟩
  · intro k' hk'; rcases Finset.mem_image.mp hk' with ⟨u, hu, rfl⟩
    have hu_lt : u < 4 ^ D := Finset.mem_range.mp (hu_sub hu)
    refine ⟨by rw [pow_add]; dsimp [shiftFun]; nlinarith [pow_pos (by omega : 0 < 4) D],
      quadInterval_child_subset hu_lt, ?_⟩
    dsimp [shiftFun]; rw [kahaneNode_two_mul_shift n D k u hu_lt]
    have hnonneg : 0 ≤ (K ^ 2 : ℝ) * Real.sqrt (2 * n : ℝ) := by positivity
    by_cases hsign : 0 ≤ kahaneNode (2 * n) k
    · have hu' : (K ^ 2 : ℝ) * Real.sqrt (2 * n : ℝ) ≤ kahaneBlockSum D u := by
        dsimp [U_good] at hu; rw [ite_eq_left_iff.mpr fun h ↦ absurd hsign h] at hu
        exact (Finset.mem_filter.mp hu).2
      rw [abs_of_nonneg (by linarith)]; linarith
    · have hu' : kahaneBlockSum D u ≤ -(K ^ 2 : ℝ) * Real.sqrt (2 * n : ℝ) := by
        dsimp [U_good] at hu; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hsign] at hu
        exact (Finset.mem_filter.mp hu).2
      rw [abs_of_nonpos (by linarith)]; linarith
  · intro k' hk'; rcases Finset.mem_image.mp hk' with ⟨u, hu, rfl⟩
    have hu_lt : u < 4 ^ D := Finset.mem_range.mp (Finset.mem_sdiff.mp hu).1
    exact ⟨by rw [pow_add]; dsimp [shiftFun]; nlinarith [pow_pos (by omega : 0 < 4) D],
      quadInterval_child_subset hu_lt⟩
  · rw [Finset.disjoint_left]; intro _ hk₁ hk₂
    rcases Finset.mem_image.mp hk₁ with ⟨u₁, hu₁, rfl⟩
    rcases Finset.mem_image.mp hk₂ with ⟨u₂, hu₂, heq⟩
    have hu_eq := hshift_inj heq; subst hu_eq
    exact Finset.disjoint_left.mp disjoint_sdiff_self_right hu₁ hu₂
  · rw [← Finset.image_union, Finset.card_image_of_injective _ hshift_inj,
      Finset.union_sdiff_of_subset hu_sub, Finset.card_range]
  · rw [Finset.card_image_of_injective _ hshift_inj]; dsimp [U_good]; split_ifs
    · have h := card_kahaneBlockSum_multi_gt n (K ^ 2) hn
      simpa only [D, Nat.cast_pow] using h
    · have h := card_kahaneBlockSum_multi_lt_neg n (K ^ 2) hn
      simpa only [D, Nat.cast_pow] using h

/-- **Finite Combinatorial Stopping-Time Growth of Kahane's $4$-adic Martingale**:
inside any $4$-adic interval $[k_0 / 4^{m_0}, (k_0 + 1) / 4^{m_0})$ ($m_0 \ge 1$, $k_0 < 4^{m_0}$),
for any growth slope $B > 0$, offset $C_0 \ge 0$, and minimum generation $M_{\min} \ge m_0 + 1$,
there exists a finite family $F$ of pairwise disjoint $4$-adic subintervals at levels
$p_1 \ge M_{\min}$ covering at least $\frac{7}{8}$ of the parent interval's length on each of which
$|K_{2 p_1, p_2}| \ge B \sqrt{2 p_1} + C_0$. -/
theorem exists_disjoint_quadSubintervals_kahaneNode_ge {m₀ k₀ M_min : ℕ} (hm₀ : 1 ≤ m₀)
    (hk₀ : k₀ < 4 ^ m₀) {B C₀ : ℝ} (hB : 0 < B) (hC₀ : 0 ≤ C₀) (hM : m₀ + 1 ≤ M_min) :
    ∃ F : Finset (ℕ × ℕ),
      (∀ p ∈ F, M_min ≤ p.1 ∧ p.2 < 4 ^ p.1 ∧
        Ico ((p.2 : ℝ) / (4 : ℝ) ^ p.1) (((p.2 + 1 : ℕ) : ℝ) / (4 : ℝ) ^ p.1) ⊆
          Ico ((k₀ : ℝ) / (4 : ℝ) ^ m₀) (((k₀ + 1 : ℕ) : ℝ) / (4 : ℝ) ^ m₀)) ∧
      (∀ p ∈ F, ∀ q ∈ F, p ≠ q →
        Disjoint (Ico ((p.2 : ℝ) / (4 : ℝ) ^ p.1) (((p.2 + 1 : ℕ) : ℝ) / (4 : ℝ) ^ p.1))
          (Ico ((q.2 : ℝ) / (4 : ℝ) ^ q.1) (((q.2 + 1 : ℕ) : ℝ) / (4 : ℝ) ^ q.1))) ∧
      (∀ p ∈ F, B * Real.sqrt (2 * p.1 : ℝ) + C₀ ≤ |kahaneNode (2 * p.1) p.2|) ∧
      (7 / 8 : ℝ) * ((4 : ℝ)⁻¹ ^ m₀) ≤ ∑ p ∈ F, ((4 : ℝ)⁻¹ ^ p.1) := by
  classical
  let K : ℕ := ⌈3 * (B + 1)⌉₊ + 1
  have hK_pos : 1 ≤ K := by omega
  have hK_real : 3 * (B + 1) ≤ (K : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈3 * (B + 1)⌉₊ ≤ K))
  have hK_slope : ∀ n : ℕ, 1 ≤ n →
      (B + 1) * Real.sqrt (2 * (((1 + 4 * K ^ 2) * n : ℕ) : ℝ)) ≤
        (K ^ 2 : ℝ) * Real.sqrt (2 * n : ℝ) := fun n _ ↦ by
    have hK1 : (3 : ℝ) ≤ (K : ℝ) := by linarith
    have hsq : ((B + 1) ^ 2) * (1 + 4 * (K : ℝ) ^ 2) ≤ ((K : ℝ) ^ 2) ^ 2 := by
      have hB1 : (B + 1) ^ 2 ≤ (K : ℝ) ^ 2 / 9 := by nlinarith
      have hK2 : (9 : ℝ) ≤ (K : ℝ) ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right hB1 (by positivity : (0 : ℝ) ≤ 1 + 4 * (K : ℝ) ^ 2)]
    rw [show (2 * (((1 + 4 * K ^ 2) * n : ℕ) : ℝ)) = (1 + 4 * (K : ℝ) ^ 2) * (2 * n : ℝ) by
      push_cast; ring, Real.sqrt_mul (by positivity), ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    rw [show (B + 1) * Real.sqrt (1 + 4 * (K : ℝ) ^ 2) =
      Real.sqrt (((B + 1) ^ 2) * (1 + 4 * (K : ℝ) ^ 2)) by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]]
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (sq_nonneg (K : ℝ)))
  let n₀ : ℕ := max M_min (⌈C₀ ^ 2⌉₊ + 1)
  have hn₀_ge_m₀ : m₀ ≤ n₀ := le_trans (by omega) (le_max_left _ _)
  have hn₀_pos : 1 ≤ n₀ := by omega
  have hC₀_sqrt : ∀ n : ℕ, n₀ ≤ n → C₀ ≤ Real.sqrt (2 * n : ℝ) := fun n hn ↦ by
    have hc : C₀ ^ 2 ≤ (n₀ : ℝ) := (Nat.le_ceil _).trans
      (by exact_mod_cast (le_trans (Nat.le_succ _) (le_max_right M_min _)))
    have hn_r : (n₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rw [← Real.sqrt_sq hC₀]; exact Real.sqrt_le_sqrt (by linarith)
  let qFactor : ℕ := 1 + 4 * K ^ 2
  let nSeq : ℕ → ℕ := fun r ↦ qFactor ^ r * n₀
  have hnSeq_ge : ∀ r, n₀ ≤ nSeq r := fun r ↦
    Nat.le_mul_of_pos_left n₀ (pow_pos (by dsimp [qFactor]; positivity) r)
  have hnSeq_succ : ∀ r, nSeq (r + 1) = nSeq r + 4 * nSeq r * K ^ 2 := fun r ↦ by
    dsimp [nSeq, qFactor]; rw [pow_succ']; ring
  let α : ℝ := (1 / 24 : ℝ) ^ (K ^ 2)
  have hα_pos : 0 < α := by dsimp [α]; positivity
  have hα_lt_one : α < 1 := by
    dsimp [α]; exact pow_lt_one₀ (by norm_num) (by norm_num) (pow_ne_zero 2 (by omega))
  have hepoch_ind : ∀ r : ℕ, ∃ (F_r : Finset (ℕ × ℕ)) (S_r : Finset ℕ),
      (∀ p ∈ F_r, M_min ≤ p.1 ∧ p.1 < nSeq (r + 1) ∧ p.2 < 4 ^ p.1 ∧
        quadInterval p ⊆ quadInterval (m₀, k₀) ∧
        B * Real.sqrt (2 * p.1 : ℝ) + C₀ ≤ |kahaneNode (2 * p.1) p.2|) ∧
      (∀ k ∈ S_r, k < 4 ^ nSeq r ∧ quadInterval (nSeq r, k) ⊆ quadInterval (m₀, k₀)) ∧
      (∀ p ∈ F_r, ∀ q ∈ F_r, p ≠ q → Disjoint (quadInterval p) (quadInterval q)) ∧
      (∀ p ∈ F_r, ∀ k ∈ S_r, Disjoint (quadInterval p) (quadInterval (nSeq r, k))) ∧
      ∑ p ∈ F_r, ((4 : ℝ)⁻¹ ^ p.1) + (S_r.card : ℝ) * ((4 : ℝ)⁻¹ ^ nSeq r) = (4 : ℝ)⁻¹ ^ m₀ ∧
      (S_r.card : ℝ) * ((4 : ℝ)⁻¹ ^ nSeq r) ≤ ((1 - α) ^ r) * ((4 : ℝ)⁻¹ ^ m₀) := by
    intro r; induction r with
    | zero =>
      let d₀ := n₀ - m₀; let shift₀ : ℕ → ℕ := fun u ↦ k₀ * 4 ^ d₀ + u
      have hshift₀_inj : Function.Injective shift₀ := fun _ _ h ↦ by dsimp [shift₀] at h; omega
      have hnSeq0 : nSeq 0 = n₀ := by simp [nSeq]
      have hmass₀ : ((4 ^ d₀ : ℕ) : ℝ) * ((4 : ℝ)⁻¹ ^ n₀) = (4 : ℝ)⁻¹ ^ m₀ := by
        rw [show n₀ = m₀ + d₀ from (Nat.add_sub_of_le hn₀_ge_m₀).symm, pow_add, Nat.cast_pow,
          Nat.cast_ofNat]
        calc (4 : ℝ) ^ d₀ * ((4 : ℝ)⁻¹ ^ m₀ * (4 : ℝ)⁻¹ ^ d₀)
            = (4 : ℝ)⁻¹ ^ m₀ * ((4 * (4 : ℝ)⁻¹) ^ d₀) := by rw [mul_pow]; ring
          _ = (4 : ℝ)⁻¹ ^ m₀ := by norm_num
      refine ⟨∅, (Finset.range (4 ^ d₀)).image shift₀, by simp, ?_, by simp, by simp, ?_, ?_⟩
      · intro k hk; rcases Finset.mem_image.mp hk with ⟨u, hu, rfl⟩
        rw [hnSeq0, ← Nat.add_sub_of_le hn₀_ge_m₀]
        exact ⟨by rw [pow_add]; dsimp [shift₀]; nlinarith [pow_pos (by omega : 0 < 4) d₀,
          Finset.mem_range.mp hu], quadInterval_child_subset (Finset.mem_range.mp hu)⟩
      · simpa [hnSeq0, Finset.card_image_of_injective _ hshift₀_inj] using hmass₀
      · simpa [hnSeq0, Finset.card_image_of_injective _ hshift₀_inj] using hmass₀.le
    | succ r ih =>
      rcases ih with ⟨F_r, S_r, hF_props, hS_props, hF_disj, hFS_disj, hmass_eq, hsurv_bd⟩
      set n := nSeq r; set D := 4 * n * K ^ 2
      have hn_ge : n₀ ≤ n := hnSeq_ge r
      have hn_pos : 1 ≤ n := le_trans hn₀_pos hn_ge
      have hn1_eq : nSeq (r + 1) = n + D := hnSeq_succ r
      have hn1_lt : n + D < nSeq (r + 2) := by
        rw [← hn1_eq, hnSeq_succ (r + 1)]
        have : 0 < 4 * nSeq (r + 1) * K ^ 2 := by positivity
        omega
      choose G_stop G_surv hG using fun a : S_r ↦
        epoch_split_node K n a.val hn_pos (hS_props a.val a.property).1
      let newStopNodes : Finset ℕ := S_r.attach.biUnion G_stop
      let S_next : Finset ℕ := S_r.attach.biUnion G_surv
      let pairFun : ℕ → ℕ × ℕ := fun k' ↦ (n + D, k')
      have hpair_inj : Function.Injective pairFun := fun _ _ h ↦ by injection h
      have hparent_disj : ∀ (a b : S_r), a ≠ b →
          ∀ k₁ ∈ G_stop a ∪ G_surv a, ∀ k₂ ∈ G_stop b ∪ G_surv b, k₁ ≠ k₂ := by
        intro a b hab k₁ hk₁ k₂ hk₂ heq; subst heq
        have hsub₁ : quadInterval (n + D, k₁) ⊆ quadInterval (n, a.val) :=
          (Finset.mem_union.mp hk₁).elim (fun h ↦ ((hG a).1 k₁ h).2.1) (fun h ↦ ((hG a).2.1 k₁ h).2)
        have hsub₂ : quadInterval (n + D, k₁) ⊆ quadInterval (n, b.val) :=
          (Finset.mem_union.mp hk₂).elim (fun h ↦ ((hG b).1 k₁ h).2.1) (fun h ↦ ((hG b).2.1 k₁ h).2)
        have hdisj := quadInterval_disjoint_of_ne_same_level (n := n)
          (fun h ↦ hab (Subtype.ext h))
        have x₀_mem : ((k₁ : ℝ) / (4 : ℝ) ^ (n + D)) ∈ quadInterval (n + D, k₁) :=
          ⟨le_rfl, div_lt_div_of_pos_right (by exact_mod_cast Nat.lt_succ_self k₁) (by positivity)⟩
        exact Set.disjoint_left.mp hdisj (hsub₁ x₀_mem) (hsub₂ x₀_mem)
      have hcard_stop : newStopNodes.card = ∑ a ∈ S_r.attach, (G_stop a).card :=
        Finset.card_biUnion fun a _ b _ hab ↦ Finset.disjoint_left.mpr fun k' ha hb ↦
          hparent_disj a b hab k' (Finset.mem_union_left _ ha) k' (Finset.mem_union_left _ hb) rfl
      have hcard_surv : S_next.card = ∑ a ∈ S_r.attach, (G_surv a).card :=
        Finset.card_biUnion fun a _ b _ hab ↦ Finset.disjoint_left.mpr fun k' ha hb ↦
          hparent_disj a b hab k' (Finset.mem_union_right _ ha) k' (Finset.mem_union_right _ hb) rfl
      have hstop_surv_disj : Disjoint newStopNodes S_next :=
        Finset.disjoint_left.mpr fun k' hs hv ↦ by
          rcases Finset.mem_biUnion.mp hs with ⟨a, _, ha⟩
          rcases Finset.mem_biUnion.mp hv with ⟨b, _, hb⟩
          by_cases hab : a = b
          · subst hab; exact Finset.disjoint_left.mp (hG a).2.2.1 ha hb
          · exact hparent_disj a b hab k' (Finset.mem_union_left _ ha) k'
              (Finset.mem_union_right _ hb) rfl
      have hcancel : (4 : ℝ) ^ D * ((4 : ℝ)⁻¹ ^ D) = 1 := by rw [← mul_pow]; norm_num
      refine ⟨F_r ∪ newStopNodes.image pairFun, S_next, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro p hp; rcases Finset.mem_union.mp hp with hp_old | hp_new
        · obtain ⟨hM_p, hlt_p, hk_p, hsub_p, hval_p⟩ := hF_props p hp_old
          exact ⟨hM_p, lt_trans hlt_p (by rw [hn1_eq]; exact hn1_lt), hk_p, hsub_p, hval_p⟩
        · rcases Finset.mem_image.mp hp_new with ⟨k', hk'_mem, rfl⟩
          rcases Finset.mem_biUnion.mp hk'_mem with ⟨a, _, ha_stop⟩
          obtain ⟨hk'_lt, hsub_c, hval_raw⟩ := (hG a).1 k' ha_stop; dsimp [pairFun]
          have hsl := hK_slope n hn_pos
          rw [← show n + D = (1 + 4 * K ^ 2) * n by dsimp [D]; ring] at hsl
          exact ⟨le_trans (le_max_left M_min _) (le_trans hn_ge (Nat.le_add_right n D)),
            hn1_lt, hk'_lt, hsub_c.trans (hS_props a.val a.property).2,
            by linarith [hC₀_sqrt (n + D) (le_trans hn_ge (Nat.le_add_right n D))]⟩
      · intro k' hk'; rcases Finset.mem_biUnion.mp hk' with ⟨a, _, ha_surv⟩
        rw [hn1_eq]; exact ⟨((hG a).2.1 k' ha_surv).1,
          ((hG a).2.1 k' ha_surv).2.trans (hS_props a.val a.property).2⟩
      · intro p hp q hq hpq
        rcases Finset.mem_union.mp hp with hp_old | hp_new <;>
          rcases Finset.mem_union.mp hq with hq_old | hq_new
        · exact hF_disj p hp_old q hq_old hpq
        · rcases Finset.mem_image.mp hq_new with ⟨k', hk'_mem, rfl⟩
          rcases Finset.mem_biUnion.mp hk'_mem with ⟨a, _, ha_s⟩
          exact (hFS_disj p hp_old a.val a.property).mono_right ((hG a).1 k' ha_s).2.1
        · rcases Finset.mem_image.mp hp_new with ⟨k', hk'_mem, rfl⟩
          rcases Finset.mem_biUnion.mp hk'_mem with ⟨a, _, ha_s⟩
          exact ((hFS_disj q hq_old a.val a.property).mono_right ((hG a).1 k' ha_s).2.1).symm
        · rcases Finset.mem_image.mp hp_new with ⟨k₁, _, rfl⟩
          rcases Finset.mem_image.mp hq_new with ⟨k₂, _, rfl⟩
          exact quadInterval_disjoint_of_ne_same_level (fun hk ↦ hpq (by simp [pairFun, hk]))
      · intro p hp k' hk'; rcases Finset.mem_biUnion.mp hk' with ⟨b, _, hb_surv⟩; rw [hn1_eq]
        rcases Finset.mem_union.mp hp with hp_old | hp_new
        · exact (hFS_disj p hp_old b.val b.property).mono_right ((hG b).2.1 k' hb_surv).2
        · rcases Finset.mem_image.mp hp_new with ⟨k₁, hk₁_mem, rfl⟩
          exact quadInterval_disjoint_of_ne_same_level
            (fun heq ↦ Finset.disjoint_left.mp hstop_surv_disj hk₁_mem (heq ▸ hk'))
      · have hdisj_F : Disjoint F_r (newStopNodes.image pairFun) := Finset.disjoint_left.mpr
          fun p hp_old hp_new ↦ by
            rcases Finset.mem_image.mp hp_new with ⟨k', _, rfl⟩
            have := (hF_props (n + D, k') hp_old).2.1; omega
        rw [Finset.sum_union hdisj_F, Finset.sum_image (fun _ _ _ _ h ↦ hpair_inj h), hn1_eq]
        simp only [pairFun, Finset.sum_const, nsmul_eq_mul]
        have hcard_sum : newStopNodes.card + S_next.card = S_r.card * 4 ^ D := by
          rw [hcard_stop, hcard_surv, ← Finset.sum_add_distrib]
          have hper : ∀ a : S_r, (G_stop a).card + (G_surv a).card = 4 ^ D := fun a ↦ by
            rw [← Finset.card_union_of_disjoint (hG a).2.2.1, (hG a).2.2.2.1]
          simp_rw [hper, Finset.sum_const, Finset.card_attach, smul_eq_mul]
        have hcard_r : (newStopNodes.card : ℝ) + (S_next.card : ℝ) = (S_r.card : ℝ) * (4 : ℝ) ^ D :=
          by exact_mod_cast hcard_sum
        calc ∑ x ∈ F_r, (4 : ℝ)⁻¹ ^ x.1 + (newStopNodes.card : ℝ) * (4 : ℝ)⁻¹ ^ (n + D) +
              (S_next.card : ℝ) * (4 : ℝ)⁻¹ ^ (n + D)
            = ∑ x ∈ F_r, (4 : ℝ)⁻¹ ^ x.1 +
                ((newStopNodes.card : ℝ) + (S_next.card : ℝ)) *
                  ((4 : ℝ)⁻¹ ^ n * (4 : ℝ)⁻¹ ^ D) := by rw [pow_add (4 : ℝ)⁻¹ n D]; ring
          _ = ∑ x ∈ F_r, (4 : ℝ)⁻¹ ^ x.1 +
                (S_r.card : ℝ) * ((4 : ℝ)⁻¹ ^ n) * ((4 : ℝ) ^ D * (4 : ℝ)⁻¹ ^ D) := by
              rw [hcard_r]; ring
          _ = (4 : ℝ)⁻¹ ^ m₀ := by rw [hcancel, mul_one, hmass_eq]
      · rw [hn1_eq]
        have hsurv_le : (S_next.card : ℝ) ≤ (S_r.card : ℝ) * (4 : ℝ) ^ D * (1 - α) := by
          have hper : ∀ a : S_r, ((G_surv a).card : ℝ) ≤ (4 : ℝ) ^ D * (1 - α) := fun a ↦ by
            have h := (hG a).2.2.2.1; rw [Finset.card_union_of_disjoint (hG a).2.2.1] at h
            have htot : ((G_stop a).card : ℝ) + ((G_surv a).card : ℝ) = (4 : ℝ) ^ D :=
              by exact_mod_cast h
            linarith [(hG a).2.2.2.2]
          rw [hcard_surv, Nat.cast_sum]
          exact (Finset.sum_le_sum fun a _ ↦ hper a).trans_eq
            (by simp [Finset.card_attach, mul_assoc])
        calc (S_next.card : ℝ) * (4 : ℝ)⁻¹ ^ (n + D)
            ≤ ((S_r.card : ℝ) * (4 : ℝ) ^ D * (1 - α)) * (((4 : ℝ)⁻¹ ^ n) * ((4 : ℝ)⁻¹ ^ D)) := by
              rw [pow_add]; exact mul_le_mul_of_nonneg_right hsurv_le (by positivity)
          _ = (1 - α) * ((S_r.card : ℝ) * (4 : ℝ)⁻¹ ^ n) * ((4 : ℝ) ^ D * (4 : ℝ)⁻¹ ^ D) := by ring
          _ ≤ (1 - α) * (((1 - α) ^ r) * (4 : ℝ)⁻¹ ^ m₀) := by
              rw [hcancel, mul_one]; exact mul_le_mul_of_nonneg_left hsurv_bd (by linarith)
          _ = (1 - α) ^ (r + 1) * (4 : ℝ)⁻¹ ^ m₀ := by rw [pow_succ']; ring
  have htend : Tendsto (fun r : ℕ ↦ (1 - α) ^ r) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)
  obtain ⟨R, hR⟩ := (tendsto_order.mp htend).2 (1 / 8 : ℝ) (by norm_num) |>.exists
  obtain ⟨F_R, S_R, hF_props, _, hF_disj, _, hmass_eq, hsurv_bd⟩ := hepoch_ind R
  refine ⟨F_R, fun p hp ↦ ⟨(hF_props p hp).1, (hF_props p hp).2.2.1, (hF_props p hp).2.2.2.1⟩,
    hF_disj, fun p hp ↦ (hF_props p hp).2.2.2.2, ?_⟩
  have h18 : (S_R.card : ℝ) * ((4 : ℝ)⁻¹ ^ nSeq R) ≤ (1 / 8 : ℝ) * ((4 : ℝ)⁻¹ ^ m₀) :=
    hsurv_bd.trans (mul_le_mul_of_nonneg_right hR.le (by positivity))
  linarith

end StoppingTimeGrowth


end Complex
