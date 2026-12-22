module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Order.IntermediateValue

/-!
# Weierstrass's Continuous Nowhere-Differentiable Cosine Series

This module defines the classical Weierstrass cosine series
$$W_{a, b}(x) = \sum_{n=0}^{\infty} a^n \cos(b^n \pi x)$$
and establishes its fundamental real-analytic properties under standard Lean axioms:

1. **Uniform convergence, global continuity, and global bound**: for $|a| < 1$ and any
   $b \in \mathbb{R}$, the Weierstrass $M$-test with geometric majorant $|a|^n$ proves that
   $W_{a, b}$ is everywhere continuous on $\mathbb{R}$ and satisfies
   $|W_{a, b}(x)| \le (1 - |a|)^{-1}$ everywhere on $\mathbb{R}$ (in particular
   $|W_{a, b}(x)| \le (1 - a)^{-1}$ for $0 \le a < 1$).
2. **Exact integer evaluations and sign-change zeros**: for $|a| < 1$, $W_{a, b}(0) = (1 - a)^{-1}$,
   and whenever $b \in \mathbb{N}$ is odd, $W_{a, b}(k) = (-1)^k (1 - a)^{-1}$ for every
   $k \in \mathbb{Z}$. The intermediate value theorem then guarantees at least one zero in every
   unit open interval $(k, k + 1)$.
3. **Nowhere differentiability (Weierstrass 1872 / Hardy 1916)**: whenever $0 < a < 1$,
   $b \in \mathbb{N}$ is odd, and $a b > 1 + \frac{3\pi}{2}$, $W_{a, b}$ is not differentiable at
   any point $x \in \mathbb{R}$. Following the classical nearest-integer bracketing argument
   ($\alpha_m = \mathrm{round}(b^m x)$, $y_m = (\alpha_m - 1) b^{-m}$,
   $z_m = (\alpha_m + 1) b^{-m}$), splitting the difference quotients at index $m$ separates a
   Lipschitz-bounded geometric head of size $O\bigl(\frac{\pi}{a b - 1} (a b)^m\bigr)$ from a
   coherent sign-aligned tail whose left and right slopes diverge in opposite directions at rate
   at least $\frac{4}{3}(a b)^m$.

## Main declarations

- `Real.weierstrassCosineSeries`, `Real.weierstrassCosineSeries_def`: the Weierstrass cosine
  series $\sum_{n=0}^{\infty} a^n \cos(b^n \pi x)$ and its definitional equation.
- `Real.continuous_weierstrassCosineSeries`: global continuity on $\mathbb{R}$ for $|a| < 1$.
- `Real.abs_weierstrassCosineSeries_le_of_abs_lt_one`, `Real.abs_weierstrassCosineSeries_le`:
  global uniform bounds $|W_{a, b}(x)| \le (1 - |a|)^{-1}$ for $|a| < 1$ and
  $|W_{a, b}(x)| \le (1 - a)^{-1}$ for $0 \le a < 1$.
- `Real.weierstrassCosineSeries_zero`, `Real.weierstrassCosineSeries_int`: exact evaluations at $0$
  and at all integers $k \in \mathbb{Z}$ when $b \in \mathbb{N}$ is odd.
- `Real.exists_zero_weierstrassCosineSeries_Ioo_of_abs_lt_one`,
  `Real.exists_zero_weierstrassCosineSeries_Ioo`: existence of a zero in $(k, k + 1)$ for every
  $k \in \mathbb{Z}$ when $|a| < 1$ (or $0 \le a < 1$) and $b \in \mathbb{N}$ is odd.
- `Real.not_differentiableAt_weierstrassCosineSeries`: nowhere differentiability on $\mathbb{R}$ for
  $0 < a < 1$, odd $b \in \mathbb{N}$, and $a b > 1 + 3\pi / 2$.

## References

- K. Weierstrass, *Über continuirliche Functionen eines reellen Arguments, die für keinen Werth
  des Letzteren einen bestimmten Differentialquotienten besitzen* (1872).
- G. H. Hardy, *Weierstrass's non-differentiable function*, Trans. Amer. Math. Soc. **17**
  (1916), 301–325.
- W. Rudin, *Principles of Mathematical Analysis*, 3rd ed., Theorem 7.15.
* Mohsen Soltanifar, *A Classification of Elements of Function Space
  $F(\mathbb{R},\mathbb{R})$*, arXiv:2308.06297 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Set
open scoped Topology

namespace Real

/-! ### Definition, Convergence, and Continuity -/

/-- The Weierstrass cosine series
$W_{a, b}(x) = \sum_{n=0}^{\infty} a^n \cos(b^n \pi x)$. -/
@[expose] noncomputable def weierstrassCosineSeries (a b : ℝ) (x : ℝ) : ℝ :=
  ∑' n : ℕ, a ^ n * Real.cos (b ^ n * Real.pi * x)

/-- Definitional expansion of `Real.weierstrassCosineSeries`. -/
theorem weierstrassCosineSeries_def (a b x : ℝ) :
    weierstrassCosineSeries a b x = ∑' n : ℕ, a ^ n * Real.cos (b ^ n * Real.pi * x) := rfl

private lemma abs_weierstrassTerm_le (a b x : ℝ) (n : ℕ) :
    |a ^ n * Real.cos (b ^ n * Real.pi * x)| ≤ |a| ^ n := by
  rw [abs_mul, abs_pow]
  exact mul_le_of_le_one_right (pow_nonneg (abs_nonneg a) n) (Real.abs_cos_le_one _)

private lemma summable_weierstrassTerm {a : ℝ} (b : ℝ) (ha : |a| < 1) (x : ℝ) :
    Summable (fun n : ℕ ↦ a ^ n * Real.cos (b ^ n * Real.pi * x)) :=
  (summable_geometric_of_lt_one (abs_nonneg a) ha).of_norm_bounded fun n ↦ by
    rw [Real.norm_eq_abs]
    exact abs_weierstrassTerm_le a b x n

/-- For $|a| < 1$ and any $b \in \mathbb{R}$, the Weierstrass cosine series
$x \mapsto \sum_{n=0}^{\infty} a^n \cos(b^n \pi x)$ is continuous on $\mathbb{R}$. -/
theorem continuous_weierstrassCosineSeries {a : ℝ} (b : ℝ) (ha : |a| < 1) :
    Continuous (weierstrassCosineSeries a b) := by
  unfold weierstrassCosineSeries
  refine continuous_tsum ?_ (summable_geometric_of_lt_one (abs_nonneg a) ha) ?_
  · intro n
    fun_prop
  · intro n x
    rw [Real.norm_eq_abs]
    exact abs_weierstrassTerm_le a b x n

/-- For $|a| < 1$ and all $b, x \in \mathbb{R}$, the Weierstrass cosine series satisfies
$|W_{a, b}(x)| \le (1 - |a|)^{-1}$. -/
theorem abs_weierstrassCosineSeries_le_of_abs_lt_one {a : ℝ} (b : ℝ) (ha : |a| < 1) (x : ℝ) :
    |weierstrassCosineSeries a b x| ≤ (1 - |a|)⁻¹ := by
  have hnorm : Summable (fun n : ℕ ↦ ‖a ^ n * Real.cos (b ^ n * Real.pi * x)‖) :=
    (summable_geometric_of_lt_one (abs_nonneg a) ha).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun n ↦ by
        rw [Real.norm_eq_abs]
        exact abs_weierstrassTerm_le a b x n
  rw [weierstrassCosineSeries_def, ← Real.norm_eq_abs]
  calc
    ‖∑' n : ℕ, a ^ n * Real.cos (b ^ n * Real.pi * x)‖
      ≤ ∑' n : ℕ, ‖a ^ n * Real.cos (b ^ n * Real.pi * x)‖ :=
        norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' n : ℕ, |a| ^ n := by
        refine Summable.tsum_le_tsum (fun n ↦ ?_) hnorm
          (summable_geometric_of_lt_one (abs_nonneg a) ha)
        rw [Real.norm_eq_abs]
        exact abs_weierstrassTerm_le a b x n
    _ = (1 - |a|)⁻¹ := tsum_geometric_of_lt_one (abs_nonneg a) ha

/-- For $0 \le a < 1$ and all $b, x \in \mathbb{R}$, the Weierstrass cosine series satisfies
$|W_{a, b}(x)| \le (1 - a)^{-1}$. -/
theorem abs_weierstrassCosineSeries_le {a : ℝ} (b : ℝ) (ha0 : 0 ≤ a) (ha1 : a < 1) (x : ℝ) :
    |weierstrassCosineSeries a b x| ≤ (1 - a)⁻¹ := by
  have ha : |a| < 1 := by rwa [abs_of_nonneg ha0]
  have h := abs_weierstrassCosineSeries_le_of_abs_lt_one b ha x
  rwa [abs_of_nonneg ha0] at h

/-! ### Exact Evaluations at Zero and Integers, and Zeros in Unit Intervals -/

/-- At $x = 0$, $W_{a, b}(0) = (1 - a)^{-1}$ whenever $|a| < 1$. -/
theorem weierstrassCosineSeries_zero {a : ℝ} (b : ℝ) (ha : |a| < 1) :
    weierstrassCosineSeries a b 0 = (1 - a)⁻¹ := by
  rw [weierstrassCosineSeries_def]
  simp only [mul_zero, Real.cos_zero, mul_one]
  exact tsum_geometric_of_abs_lt_one ha

private lemma neg_one_zpow_odd_nat_mul {b : ℕ} (hb : Odd b) (k : ℤ) :
    (-1 : ℝ) ^ ((b : ℤ) * k) = (-1 : ℝ) ^ k := by
  rw [zpow_mul, zpow_natCast, hb.neg_one_pow]

/-- For $|a| < 1$, odd $b \in \mathbb{N}$, and any integer $k \in \mathbb{Z}$,
$W_{a, b}(k) = (-1)^k (1 - a)^{-1}$. -/
theorem weierstrassCosineSeries_int {a : ℝ} {b : ℕ} (ha : |a| < 1) (hb : Odd b) (k : ℤ) :
    weierstrassCosineSeries a b k = (-1 : ℝ) ^ k * (1 - a)⁻¹ := by
  rw [weierstrassCosineSeries_def]
  have hterm : ∀ n : ℕ,
      a ^ n * Real.cos ((b : ℝ) ^ n * Real.pi * (k : ℝ)) = (-1 : ℝ) ^ k * a ^ n := by
    intro n
    have harg : (b : ℝ) ^ n * Real.pi * (k : ℝ) = (((b ^ n : ℕ) : ℤ) * k : ℤ) * Real.pi := by
      push_cast
      ring
    rw [harg, Real.cos_int_mul_pi, neg_one_zpow_odd_nat_mul (hb.pow) k, mul_comm]
  simp_rw [hterm]
  rw [tsum_mul_left, tsum_geometric_of_abs_lt_one ha]

/-- For $|a| < 1$, odd $b \in \mathbb{N}$, and every integer $k \in \mathbb{Z}$,
$W_{a, b}$ has at least one zero in the open interval $(k, k + 1)$. -/
theorem exists_zero_weierstrassCosineSeries_Ioo_of_abs_lt_one {a : ℝ} {b : ℕ} (ha : |a| < 1)
    (hb : Odd b) (k : ℤ) :
    ∃ x ∈ Set.Ioo (k : ℝ) (k + 1 : ℝ), weierstrassCosineSeries a b x = 0 := by
  have ha1 : a < 1 := (abs_lt.mp ha).2
  have hpos : 0 < (1 - a)⁻¹ := inv_pos.mpr (sub_pos.mpr ha1)
  have hk : weierstrassCosineSeries a b k = (-1 : ℝ) ^ k * (1 - a)⁻¹ :=
    weierstrassCosineSeries_int ha hb k
  have hk1 : weierstrassCosineSeries a b (k + 1 : ℤ) = -((-1 : ℝ) ^ k * (1 - a)⁻¹) := by
    rw [weierstrassCosineSeries_int ha hb (k + 1),
      zpow_add_one₀ (by norm_num : (-1 : ℝ) ≠ 0) k]
    ring
  have hcont : ContinuousOn (weierstrassCosineSeries a b) (Set.Icc (k : ℝ) (k + 1 : ℝ)) :=
    (continuous_weierstrassCosineSeries (b : ℝ) ha).continuousOn
  have hle : (k : ℝ) ≤ (k : ℝ) + 1 := by linarith
  have hex : ∃ x ∈ Set.Icc (k : ℝ) (k + 1 : ℝ), weierstrassCosineSeries a b x = 0 := by
    rcases le_or_gt (0 : ℝ) ((-1 : ℝ) ^ k) with hs | hs
    · have h0_mem : (0 : ℝ) ∈ Set.Icc (weierstrassCosineSeries a b ((k : ℝ) + 1))
          (weierstrassCosineSeries a b (k : ℝ)) := by
        refine ⟨?_, ?_⟩
        · have : ((k + 1 : ℤ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
          rw [← this, hk1]
          nlinarith
        · rw [hk]
          nlinarith
      exact intermediate_value_Icc' hle hcont h0_mem
    · have h0_mem : (0 : ℝ) ∈ Set.Icc (weierstrassCosineSeries a b (k : ℝ))
          (weierstrassCosineSeries a b ((k : ℝ) + 1)) := by
        refine ⟨?_, ?_⟩
        · rw [hk]
          nlinarith
        · have : ((k + 1 : ℤ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
          rw [← this, hk1]
          nlinarith
      exact intermediate_value_Icc hle hcont h0_mem
  rcases hex with ⟨x, hxIcc, hx0⟩
  have hne0 : (-1 : ℝ) ^ k * (1 - a)⁻¹ ≠ 0 :=
    mul_ne_zero (zpow_ne_zero k (by norm_num)) hpos.ne'
  refine ⟨x, ⟨?_, ?_⟩, hx0⟩
  · refine lt_of_le_of_ne hxIcc.1 ?_
    rintro rfl
    rw [hk] at hx0
    exact hne0 hx0
  · refine lt_of_le_of_ne hxIcc.2 ?_
    rintro rfl
    have : (k : ℝ) + 1 = ((k + 1 : ℤ) : ℝ) := by push_cast; ring
    rw [this, hk1] at hx0
    exact hne0 (neg_eq_zero.mp hx0)

/-- For $0 \le a < 1$, odd $b \in \mathbb{N}$, and every integer $k \in \mathbb{Z}$,
$W_{a, b}$ has at least one zero in the open interval $(k, k + 1)$. -/
theorem exists_zero_weierstrassCosineSeries_Ioo {a : ℝ} {b : ℕ} (ha0 : 0 ≤ a) (ha1 : a < 1)
    (hb : Odd b) (k : ℤ) :
    ∃ x ∈ Set.Ioo (k : ℝ) (k + 1 : ℝ), weierstrassCosineSeries a b x = 0 :=
  exists_zero_weierstrassCosineSeries_Ioo_of_abs_lt_one (abs_lt.mpr ⟨by linarith, ha1⟩) hb k

/-! ### Nowhere Differentiability (Weierstrass 1872 / Hardy 1916) -/

private noncomputable def weierstrassLeftProbe (b : ℕ) (x : ℝ) (m : ℕ) : ℝ :=
  ((round ((b : ℝ) ^ m * x) : ℝ) - 1) / (b : ℝ) ^ m

private noncomputable def weierstrassRightProbe (b : ℕ) (x : ℝ) (m : ℕ) : ℝ :=
  ((round ((b : ℝ) ^ m * x) : ℝ) + 1) / (b : ℝ) ^ m

private lemma one_lt_real_of_odd_of_pi_bound {a : ℝ} {b : ℕ} (ha1 : a < 1)
    (hab : 1 + 3 * Real.pi / 2 < a * b) : (1 : ℝ) < b := by
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  nlinarith

private lemma leftProbe_sub_bounds {b : ℕ} (hb1 : (1 : ℝ) < b) (x : ℝ) (m : ℕ) :
    (1 / 2 : ℝ) / (b : ℝ) ^ m ≤ x - weierstrassLeftProbe b x m ∧
      x - weierstrassLeftProbe b x m ≤ (3 / 2 : ℝ) / (b : ℝ) ^ m := by
  have hbm : (0 : ℝ) < (b : ℝ) ^ m := pow_pos (by linarith) m
  have hround : |(b : ℝ) ^ m * x - round ((b : ℝ) ^ m * x)| ≤ 1 / 2 := abs_sub_round _
  rw [abs_le] at hround
  have hdiff : x - weierstrassLeftProbe b x m =
      (1 + ((b : ℝ) ^ m * x - round ((b : ℝ) ^ m * x))) / (b : ℝ) ^ m := by
    unfold weierstrassLeftProbe
    field_simp [hbm.ne']
    ring
  rw [hdiff]
  constructor
  · exact div_le_div_of_nonneg_right (by linarith) hbm.le
  · exact div_le_div_of_nonneg_right (by linarith) hbm.le

private lemma rightProbe_sub_bounds {b : ℕ} (hb1 : (1 : ℝ) < b) (x : ℝ) (m : ℕ) :
    (1 / 2 : ℝ) / (b : ℝ) ^ m ≤ weierstrassRightProbe b x m - x ∧
      weierstrassRightProbe b x m - x ≤ (3 / 2 : ℝ) / (b : ℝ) ^ m := by
  have hbm : (0 : ℝ) < (b : ℝ) ^ m := pow_pos (by linarith) m
  have hround : |(b : ℝ) ^ m * x - round ((b : ℝ) ^ m * x)| ≤ 1 / 2 := abs_sub_round _
  rw [abs_le] at hround
  have hdiff : weierstrassRightProbe b x m - x =
      (1 - ((b : ℝ) ^ m * x - round ((b : ℝ) ^ m * x))) / (b : ℝ) ^ m := by
    unfold weierstrassRightProbe
    field_simp [hbm.ne']
    ring
  rw [hdiff]
  constructor
  · exact div_le_div_of_nonneg_right (by linarith) hbm.le
  · exact div_le_div_of_nonneg_right (by linarith) hbm.le

private lemma tendsto_leftProbe {b : ℕ} (hb1 : (1 : ℝ) < b) (x : ℝ) :
    Tendsto (weierstrassLeftProbe b x) atTop (𝓝 x) := by
  have hlim : Tendsto (fun m : ℕ ↦ (3 / 2 : ℝ) / (b : ℝ) ^ m) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt hb1)
  refine tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hlim)
  have hbnd := leftProbe_sub_bounds hb1 x m
  have hbm : (0 : ℝ) < (b : ℝ) ^ m := pow_pos (by linarith) m
  have hpos : 0 < x - weierstrassLeftProbe b x m :=
    lt_of_lt_of_le (div_pos (by norm_num) hbm) hbnd.1
  rw [Real.norm_eq_abs, abs_sub_comm, abs_of_pos hpos]
  exact hbnd.2

private lemma tendsto_rightProbe {b : ℕ} (hb1 : (1 : ℝ) < b) (x : ℝ) :
    Tendsto (weierstrassRightProbe b x) atTop (𝓝 x) := by
  have hlim : Tendsto (fun m : ℕ ↦ (3 / 2 : ℝ) / (b : ℝ) ^ m) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt hb1)
  refine tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hlim)
  have hbnd := rightProbe_sub_bounds hb1 x m
  have hbm : (0 : ℝ) < (b : ℝ) ^ m := pow_pos (by linarith) m
  have hpos : 0 < weierstrassRightProbe b x m - x :=
    lt_of_lt_of_le (div_pos (by norm_num) hbm) hbnd.1
  rw [Real.norm_eq_abs, abs_of_pos hpos]
  exact hbnd.2

private lemma weierstrass_head_bound {a : ℝ} {b : ℕ} (ha0 : 0 < a) (hab1 : 1 < a * b)
    (u x : ℝ) (hu : u ≠ x) (m : ℕ) :
    |(∑ n ∈ Finset.range m,
        a ^ n * (Real.cos ((b : ℝ) ^ n * Real.pi * u) -
          Real.cos ((b : ℝ) ^ n * Real.pi * x))) / (u - x)| ≤
      Real.pi * (a * b) ^ m / (a * b - 1) := by
  have hux : 0 < |u - x| := abs_pos.mpr (sub_ne_zero.mpr hu)
  have hterm : ∀ n ∈ Finset.range m,
      |a ^ n * (Real.cos ((b : ℝ) ^ n * Real.pi * u) -
        Real.cos ((b : ℝ) ^ n * Real.pi * x))| ≤
        Real.pi * |u - x| * (a * b) ^ n := by
    intro n _
    rw [abs_mul, abs_of_pos (pow_pos ha0 n)]
    have hcos : |Real.cos ((b : ℝ) ^ n * Real.pi * u) - Real.cos ((b : ℝ) ^ n * Real.pi * x)| ≤
        (b : ℝ) ^ n * Real.pi * |u - x| := by
      have hlip := Real.lipschitzWith_cos.dist_le_mul
        ((b : ℝ) ^ n * Real.pi * u) ((b : ℝ) ^ n * Real.pi * x)
      rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul] at hlip
      have hfac : (b : ℝ) ^ n * Real.pi * u - (b : ℝ) ^ n * Real.pi * x =
          (b : ℝ) ^ n * Real.pi * (u - x) := by ring
      rw [hfac, abs_mul, abs_of_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg b) n)
        Real.pi_pos.le)] at hlip
      exact hlip
    calc
      a ^ n * |Real.cos ((b : ℝ) ^ n * Real.pi * u) - Real.cos ((b : ℝ) ^ n * Real.pi * x)|
        ≤ a ^ n * ((b : ℝ) ^ n * Real.pi * |u - x|) :=
          mul_le_mul_of_nonneg_left hcos (pow_nonneg ha0.le n)
      _ = Real.pi * |u - x| * (a * b) ^ n := by
          rw [mul_pow]
          ring
  have hsum : |∑ n ∈ Finset.range m,
      a ^ n * (Real.cos ((b : ℝ) ^ n * Real.pi * u) -
        Real.cos ((b : ℝ) ^ n * Real.pi * x))| ≤
      Real.pi * |u - x| * ∑ n ∈ Finset.range m, (a * b) ^ n := by
    calc
      |∑ n ∈ Finset.range m,
          a ^ n * (Real.cos ((b : ℝ) ^ n * Real.pi * u) -
            Real.cos ((b : ℝ) ^ n * Real.pi * x))|
        ≤ ∑ n ∈ Finset.range m,
            |a ^ n * (Real.cos ((b : ℝ) ^ n * Real.pi * u) -
              Real.cos ((b : ℝ) ^ n * Real.pi * x))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ Finset.range m, Real.pi * |u - x| * (a * b) ^ n := Finset.sum_le_sum hterm
      _ = Real.pi * |u - x| * ∑ n ∈ Finset.range m, (a * b) ^ n := by rw [← Finset.mul_sum]
  have hgeom : ∑ n ∈ Finset.range m, (a * b) ^ n ≤ (a * b) ^ m / (a * b - 1) := by
    rw [geom_sum_eq hab1.ne']
    exact div_le_div_of_nonneg_right (by linarith) (by linarith)
  rw [abs_div]
  calc
    |∑ n ∈ Finset.range m,
        a ^ n * (Real.cos ((b : ℝ) ^ n * Real.pi * u) -
          Real.cos ((b : ℝ) ^ n * Real.pi * x))| / |u - x|
      ≤ (Real.pi * |u - x| * ∑ n ∈ Finset.range m, (a * b) ^ n) / |u - x| :=
        div_le_div_of_nonneg_right hsum hux.le
    _ = Real.pi * ∑ n ∈ Finset.range m, (a * b) ^ n := by
        field_simp [hux.ne']
    _ ≤ Real.pi * ((a * b) ^ m / (a * b - 1)) :=
        mul_le_mul_of_nonneg_left hgeom Real.pi_pos.le
    _ = Real.pi * (a * b) ^ m / (a * b - 1) := by ring

private lemma cos_tail_leftProbe {b : ℕ} (hb : Odd b) (hb1 : (1 : ℝ) < b) (x : ℝ) (m k : ℕ) :
    Real.cos ((b : ℝ) ^ (k + m) * Real.pi * weierstrassLeftProbe b x m) =
      -((-1 : ℝ) ^ round ((b : ℝ) ^ m * x)) := by
  have hbm : (0 : ℝ) < (b : ℝ) ^ m := pow_pos (by linarith) m
  set α : ℤ := round ((b : ℝ) ^ m * x)
  have harg : (b : ℝ) ^ (k + m) * Real.pi * weierstrassLeftProbe b x m =
      (((b ^ k : ℕ) : ℤ) * (α - 1) : ℤ) * Real.pi := by
    unfold weierstrassLeftProbe
    rw [pow_add]
    push_cast
    field_simp [hbm.ne']
    ring
  rw [harg, Real.cos_int_mul_pi, neg_one_zpow_odd_nat_mul (hb.pow) (α - 1),
    sub_eq_add_neg, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]
  norm_num

private lemma cos_tail_rightProbe {b : ℕ} (hb : Odd b) (hb1 : (1 : ℝ) < b) (x : ℝ) (m k : ℕ) :
    Real.cos ((b : ℝ) ^ (k + m) * Real.pi * weierstrassRightProbe b x m) =
      -((-1 : ℝ) ^ round ((b : ℝ) ^ m * x)) := by
  have hbm : (0 : ℝ) < (b : ℝ) ^ m := pow_pos (by linarith) m
  set α : ℤ := round ((b : ℝ) ^ m * x)
  have harg : (b : ℝ) ^ (k + m) * Real.pi * weierstrassRightProbe b x m =
      (((b ^ k : ℕ) : ℤ) * (α + 1) : ℤ) * Real.pi := by
    unfold weierstrassRightProbe
    rw [pow_add]
    push_cast
    field_simp [hbm.ne']
    ring
  rw [harg, Real.cos_int_mul_pi, neg_one_zpow_odd_nat_mul (hb.pow) (α + 1),
    zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]
  norm_num

private lemma cos_tail_center {b : ℕ} (hb : Odd b) (x : ℝ) (m k : ℕ) :
    Real.cos ((b : ℝ) ^ (k + m) * Real.pi * x) =
      (-1 : ℝ) ^ round ((b : ℝ) ^ m * x) *
        Real.cos ((b : ℝ) ^ k * Real.pi * ((b : ℝ) ^ m * x - round ((b : ℝ) ^ m * x))) := by
  set α : ℤ := round ((b : ℝ) ^ m * x)
  set xm : ℝ := (b : ℝ) ^ m * x - (α : ℝ)
  have harg : (b : ℝ) ^ (k + m) * Real.pi * x =
      (((b ^ k : ℕ) : ℤ) * α : ℤ) * Real.pi + (b : ℝ) ^ k * Real.pi * xm := by
    dsimp [xm]
    rw [pow_add]
    push_cast
    ring
  rw [harg, Real.cos_add, Real.cos_int_mul_pi, Real.sin_int_mul_pi,
    neg_one_zpow_odd_nat_mul (hb.pow) α]
  ring

private noncomputable def weierstrassTailFactor (a : ℝ) (b : ℕ) (x : ℝ) (m : ℕ) : ℝ :=
  a ^ m * ∑' k : ℕ, a ^ k *
    (1 + Real.cos ((b : ℝ) ^ k * Real.pi * ((b : ℝ) ^ m * x - round ((b : ℝ) ^ m * x))))

private lemma weierstrassTailFactor_ge {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (b : ℕ) (x : ℝ)
    (m : ℕ) : a ^ m ≤ weierstrassTailFactor a b x m := by
  set xm : ℝ := (b : ℝ) ^ m * x - round ((b : ℝ) ^ m * x)
  have hnonneg : ∀ k : ℕ, 0 ≤ a ^ k * (1 + Real.cos ((b : ℝ) ^ k * Real.pi * xm)) := by
    intro k
    have hcos : -1 ≤ Real.cos ((b : ℝ) ^ k * Real.pi * xm) := Real.neg_one_le_cos _
    exact mul_nonneg (pow_nonneg ha0.le k) (by linarith)
  have hsum : Summable (fun k : ℕ ↦ a ^ k * (1 + Real.cos ((b : ℝ) ^ k * Real.pi * xm))) := by
    refine (summable_geometric_of_lt_one ha0.le ha1).mul_left 2 |>.of_nonneg_of_le hnonneg ?_
    intro k
    have hcos : Real.cos ((b : ℝ) ^ k * Real.pi * xm) ≤ 1 := Real.cos_le_one _
    nlinarith [pow_nonneg ha0.le k]
  have h0_le : a ^ 0 * (1 + Real.cos ((b : ℝ) ^ 0 * Real.pi * xm)) ≤
      ∑' k : ℕ, a ^ k * (1 + Real.cos ((b : ℝ) ^ k * Real.pi * xm)) :=
    hsum.le_tsum 0 (fun k _ ↦ hnonneg k)
  have hround : |xm| ≤ 1 / 2 := abs_sub_round _
  rw [abs_le] at hround
  have hcos0 : 0 ≤ Real.cos (Real.pi * xm) := by
    refine Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩
    · nlinarith [Real.pi_pos]
    · nlinarith [Real.pi_pos]
  have h1_le : 1 ≤ ∑' k : ℕ, a ^ k * (1 + Real.cos ((b : ℝ) ^ k * Real.pi * xm)) := by
    simp only [pow_zero, one_mul] at h0_le
    linarith
  unfold weierstrassTailFactor
  nlinarith [pow_pos ha0 m]

private lemma weierstrass_tail_leftProbe {a : ℝ} {b : ℕ} (hb : Odd b) (hb1 : (1 : ℝ) < b)
    (x : ℝ) (m : ℕ) :
    (∑' k : ℕ,
      a ^ (k + m) * (Real.cos ((b : ℝ) ^ (k + m) * Real.pi * weierstrassLeftProbe b x m) -
        Real.cos ((b : ℝ) ^ (k + m) * Real.pi * x))) =
      -((-1 : ℝ) ^ round ((b : ℝ) ^ m * x)) * weierstrassTailFactor a b x m := by
  have hterm : ∀ k : ℕ,
      a ^ (k + m) * (Real.cos ((b : ℝ) ^ (k + m) * Real.pi * weierstrassLeftProbe b x m) -
        Real.cos ((b : ℝ) ^ (k + m) * Real.pi * x)) =
      (-((-1 : ℝ) ^ round ((b : ℝ) ^ m * x)) * a ^ m) *
        (a ^ k * (1 + Real.cos ((b : ℝ) ^ k * Real.pi *
          ((b : ℝ) ^ m * x - round ((b : ℝ) ^ m * x))))) := by
    intro k
    rw [cos_tail_leftProbe hb hb1 x m k, cos_tail_center hb x m k, pow_add]
    ring
  simp_rw [hterm]
  rw [tsum_mul_left]
  unfold weierstrassTailFactor
  ring

private lemma weierstrass_tail_rightProbe {a : ℝ} {b : ℕ} (hb : Odd b) (hb1 : (1 : ℝ) < b)
    (x : ℝ) (m : ℕ) :
    (∑' k : ℕ,
      a ^ (k + m) * (Real.cos ((b : ℝ) ^ (k + m) * Real.pi * weierstrassRightProbe b x m) -
        Real.cos ((b : ℝ) ^ (k + m) * Real.pi * x))) =
      -((-1 : ℝ) ^ round ((b : ℝ) ^ m * x)) * weierstrassTailFactor a b x m := by
  have hterm : ∀ k : ℕ,
      a ^ (k + m) * (Real.cos ((b : ℝ) ^ (k + m) * Real.pi * weierstrassRightProbe b x m) -
        Real.cos ((b : ℝ) ^ (k + m) * Real.pi * x)) =
      (-((-1 : ℝ) ^ round ((b : ℝ) ^ m * x)) * a ^ m) *
        (a ^ k * (1 + Real.cos ((b : ℝ) ^ k * Real.pi *
          ((b : ℝ) ^ m * x - round ((b : ℝ) ^ m * x))))) := by
    intro k
    rw [cos_tail_rightProbe hb hb1 x m k, cos_tail_center hb x m k, pow_add]
    ring
  simp_rw [hterm]
  rw [tsum_mul_left]
  unfold weierstrassTailFactor
  ring

private lemma tsum_sub_of_summable {f g : ℕ → ℝ} (hf : Summable f) (hg : Summable g) :
    (∑' k : ℕ, f k) - (∑' k : ℕ, g k) = ∑' k : ℕ, (f k - g k) :=
  (hf.tsum_sub hg).symm

private lemma weierstrass_slope_decomp {a : ℝ} (ha : |a| < 1) (b : ℝ) (u x : ℝ)
    (m : ℕ) :
    (weierstrassCosineSeries a b u - weierstrassCosineSeries a b x) / (u - x) =
      (∑ n ∈ Finset.range m,
        a ^ n * (Real.cos (b ^ n * Real.pi * u) - Real.cos (b ^ n * Real.pi * x))) / (u - x) +
      (∑' k : ℕ,
        a ^ (k + m) * (Real.cos (b ^ (k + m) * Real.pi * u) -
          Real.cos (b ^ (k + m) * Real.pi * x))) / (u - x) := by
  have hsu := summable_weierstrassTerm b ha u
  have hsx := summable_weierstrassTerm b ha x
  have hfin : (∑ n ∈ Finset.range m,
      a ^ n * (Real.cos (b ^ n * Real.pi * u) - Real.cos (b ^ n * Real.pi * x))) =
      (∑ n ∈ Finset.range m, a ^ n * Real.cos (b ^ n * Real.pi * u)) -
      (∑ n ∈ Finset.range m, a ^ n * Real.cos (b ^ n * Real.pi * x)) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
  have htail : (∑' k : ℕ, a ^ (k + m) * Real.cos (b ^ (k + m) * Real.pi * u)) -
      (∑' k : ℕ, a ^ (k + m) * Real.cos (b ^ (k + m) * Real.pi * x)) =
      ∑' k : ℕ, a ^ (k + m) * (Real.cos (b ^ (k + m) * Real.pi * u) -
        Real.cos (b ^ (k + m) * Real.pi * x)) := by
    rw [tsum_sub_of_summable ((summable_nat_add_iff m).mpr hsu) ((summable_nat_add_iff m).mpr hsx)]
    congr 1 with k
    ring
  rw [weierstrassCosineSeries_def, weierstrassCosineSeries_def,
    ← hsu.sum_add_tsum_nat_add m, ← hsx.sum_add_tsum_nat_add m, hfin, ← htail]
  ring

private lemma weierstrass_probe_gap_lower {a : ℝ} {b : ℕ} (ha0 : 0 < a) (ha1 : a < 1)
    (hb : Odd b) (hab : 1 + 3 * Real.pi / 2 < a * b) (x : ℝ) (m : ℕ) :
    (4 / 3 - 2 * Real.pi / (a * b - 1)) * (a * b) ^ m ≤
      |(weierstrassCosineSeries a b (weierstrassRightProbe b x m) -
          weierstrassCosineSeries a b x) / (weierstrassRightProbe b x m - x) -
        (weierstrassCosineSeries a b (weierstrassLeftProbe b x m) -
          weierstrassCosineSeries a b x) / (weierstrassLeftProbe b x m - x)| := by
  have ha : |a| < 1 := by rwa [abs_of_nonneg ha0.le]
  have hb1 : (1 : ℝ) < b := one_lt_real_of_odd_of_pi_bound ha1 hab
  have hab1 : 1 < a * b := by linarith [Real.pi_pos]
  have hbm : (0 : ℝ) < (b : ℝ) ^ m := pow_pos (by linarith) m
  have hly := leftProbe_sub_bounds hb1 x m
  have hry := rightProbe_sub_bounds hb1 x m
  have hxy_pos : 0 < x - weierstrassLeftProbe b x m :=
    lt_of_lt_of_le (div_pos (by norm_num) hbm) hly.1
  have hzx_pos : 0 < weierstrassRightProbe b x m - x :=
    lt_of_lt_of_le (div_pos (by norm_num) hbm) hry.1
  have hy_ne : weierstrassLeftProbe b x m ≠ x := by linarith
  have hz_ne : weierstrassRightProbe b x m ≠ x := by linarith
  have hdecomp_z := weierstrass_slope_decomp ha (b : ℝ) (weierstrassRightProbe b x m) x m
  have hdecomp_y := weierstrass_slope_decomp ha (b : ℝ) (weierstrassLeftProbe b x m) x m
  have htail_z := weierstrass_tail_rightProbe (a := a) hb hb1 x m
  have htail_y := weierstrass_tail_leftProbe (a := a) hb hb1 x m
  have hQ_ge_raw : a ^ m ≤ weierstrassTailFactor a b x m :=
    weierstrassTailFactor_ge ha0 ha1 b x m
  set yl := weierstrassLeftProbe b x m
  set zr := weierstrassRightProbe b x m
  set Q := weierstrassTailFactor a b x m
  set α := round ((b : ℝ) ^ m * x)
  have hQ_ge : a ^ m ≤ Q := hQ_ge_raw
  have hQ_pos : 0 < Q := lt_of_lt_of_le (pow_pos ha0 m) hQ_ge
  set Hz := (∑ n ∈ Finset.range m,
    a ^ n * (Real.cos ((b : ℝ) ^ n * Real.pi * zr) -
      Real.cos ((b : ℝ) ^ n * Real.pi * x))) / (zr - x)
  set Hy := (∑ n ∈ Finset.range m,
    a ^ n * (Real.cos ((b : ℝ) ^ n * Real.pi * yl) -
      Real.cos ((b : ℝ) ^ n * Real.pi * x))) / (yl - x)
  have hHz_le : |Hz| ≤ Real.pi * (a * b) ^ m / (a * b - 1) :=
    weierstrass_head_bound ha0 hab1 zr x hz_ne m
  have hHy_le : |Hy| ≤ Real.pi * (a * b) ^ m / (a * b - 1) :=
    weierstrass_head_bound ha0 hab1 yl x hy_ne m
  have hsplit : (weierstrassCosineSeries a b zr - weierstrassCosineSeries a b x) / (zr - x) -
      (weierstrassCosineSeries a b yl - weierstrassCosineSeries a b x) / (yl - x) =
      (-((-1 : ℝ) ^ α) * Q * ((zr - x)⁻¹ + (x - yl)⁻¹)) + (Hz - Hy) := by
    rw [hdecomp_z, hdecomp_y, htail_z, htail_y]
    have hyl_neg : yl - x = -(x - yl) := by ring
    dsimp only [α, Q, Hz, Hy]
    rw [hyl_neg]
    simp only [div_neg]
    ring
  rw [hsplit]
  set T := -((-1 : ℝ) ^ α) * Q * ((zr - x)⁻¹ + (x - yl)⁻¹)
  have htail_abs : |T| = Q * ((zr - x)⁻¹ + (x - yl)⁻¹) := by
    dsimp only [T]
    rw [abs_mul, abs_mul, abs_neg, abs_zpow, abs_neg, abs_one, one_zpow, one_mul,
      abs_of_pos hQ_pos, abs_of_pos (add_pos (inv_pos.mpr hzx_pos) (inv_pos.mpr hxy_pos))]
  have hinv_z : (2 / 3 : ℝ) * (b : ℝ) ^ m ≤ (zr - x)⁻¹ := by
    rw [le_inv_comm₀ (by positivity) hzx_pos]
    calc
      zr - x ≤ (3 / 2 : ℝ) / (b : ℝ) ^ m := hry.2
      _ = ((2 / 3 : ℝ) * (b : ℝ) ^ m)⁻¹ := by field_simp [hbm.ne']
  have hinv_y : (2 / 3 : ℝ) * (b : ℝ) ^ m ≤ (x - yl)⁻¹ := by
    rw [le_inv_comm₀ (by positivity) hxy_pos]
    calc
      x - yl ≤ (3 / 2 : ℝ) / (b : ℝ) ^ m := hly.2
      _ = ((2 / 3 : ℝ) * (b : ℝ) ^ m)⁻¹ := by field_simp [hbm.ne']
  have htail_lower : (4 / 3 : ℝ) * (a * b) ^ m ≤ |T| := by
    rw [htail_abs]
    calc
      (4 / 3 : ℝ) * (a * b) ^ m =
          a ^ m * ((2 / 3 : ℝ) * (b : ℝ) ^ m + (2 / 3 : ℝ) * (b : ℝ) ^ m) := by
        rw [mul_pow]; ring
      _ ≤ Q * ((zr - x)⁻¹ + (x - yl)⁻¹) :=
        mul_le_mul hQ_ge (add_le_add hinv_z hinv_y) (by positivity) hQ_pos.le
  have hhead_upper : |Hz - Hy| ≤ 2 * Real.pi / (a * b - 1) * (a * b) ^ m := by
    calc
      |Hz - Hy| ≤ |Hz| + |Hy| := abs_sub Hz Hy
      _ ≤ Real.pi * (a * b) ^ m / (a * b - 1) + Real.pi * (a * b) ^ m / (a * b - 1) :=
          add_le_add hHz_le hHy_le
      _ = 2 * Real.pi / (a * b - 1) * (a * b) ^ m := by ring
  have hrev : |T| - |Hz - Hy| ≤ |T + (Hz - Hy)| := by
    simpa only [sub_neg_eq_add, abs_neg] using abs_sub_abs_le_abs_sub T (-(Hz - Hy))
  linarith

/-- For $0 < a < 1$, odd $b \in \mathbb{N}$, and $a b > 1 + \frac{3\pi}{2}$, the Weierstrass
cosine series $W_{a, b}$ is not differentiable at any $x \in \mathbb{R}$. -/
theorem not_differentiableAt_weierstrassCosineSeries {a : ℝ} {b : ℕ} (ha0 : 0 < a) (ha1 : a < 1)
    (hb : Odd b) (hab : 1 + 3 * Real.pi / 2 < a * b) (x : ℝ) :
    ¬ DifferentiableAt ℝ (weierstrassCosineSeries a b) x := by
  intro hdiff
  have hb1 : (1 : ℝ) < b := one_lt_real_of_odd_of_pi_bound ha1 hab
  have hab1 : 1 < a * b := by linarith [Real.pi_pos]
  have hsl : Tendsto (slope (weierstrassCosineSeries a b) x) (𝓝[≠] x)
      (𝓝 (deriv (weierstrassCosineSeries a b) x)) :=
    hasDerivAt_iff_tendsto_slope.mp hdiff.hasDerivAt
  have hly_nhds : Tendsto (weierstrassLeftProbe b x) atTop (𝓝[≠] x) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_leftProbe hb1 x, Eventually.of_forall fun m ↦ ?_⟩
    have hbm : (0 : ℝ) < (b : ℝ) ^ m := pow_pos (by linarith) m
    have hpos : 0 < x - weierstrassLeftProbe b x m :=
      lt_of_lt_of_le (div_pos (by norm_num) hbm) (leftProbe_sub_bounds hb1 x m).1
    exact mem_compl_singleton_iff.mpr (by linarith)
  have hry_nhds : Tendsto (weierstrassRightProbe b x) atTop (𝓝[≠] x) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_rightProbe hb1 x, Eventually.of_forall fun m ↦ ?_⟩
    have hbm : (0 : ℝ) < (b : ℝ) ^ m := pow_pos (by linarith) m
    have hpos : 0 < weierstrassRightProbe b x m - x :=
      lt_of_lt_of_le (div_pos (by norm_num) hbm) (rightProbe_sub_bounds hb1 x m).1
    exact mem_compl_singleton_iff.mpr (by linarith)
  have hlim_y : Tendsto (fun m : ℕ ↦
      (weierstrassCosineSeries a b (weierstrassLeftProbe b x m) -
        weierstrassCosineSeries a b x) / (weierstrassLeftProbe b x m - x))
      atTop (𝓝 (deriv (weierstrassCosineSeries a b) x)) := by
    simpa only [Function.comp_def, slope_def_field] using hsl.comp hly_nhds
  have hlim_z : Tendsto (fun m : ℕ ↦
      (weierstrassCosineSeries a b (weierstrassRightProbe b x m) -
        weierstrassCosineSeries a b x) / (weierstrassRightProbe b x m - x))
      atTop (𝓝 (deriv (weierstrassCosineSeries a b) x)) := by
    simpa only [Function.comp_def, slope_def_field] using hsl.comp hry_nhds
  have hlim_diff : Tendsto (fun m : ℕ ↦
      |(weierstrassCosineSeries a b (weierstrassRightProbe b x m) -
          weierstrassCosineSeries a b x) / (weierstrassRightProbe b x m - x) -
        (weierstrassCosineSeries a b (weierstrassLeftProbe b x m) -
          weierstrassCosineSeries a b x) / (weierstrassLeftProbe b x m - x)|)
      atTop (𝓝 0) := by
    simpa only [sub_self, norm_zero, Real.norm_eq_abs] using (hlim_z.sub hlim_y).norm
  have hc_pos : 0 < 4 / 3 - 2 * Real.pi / (a * b - 1) := by
    rw [sub_pos, div_lt_div_iff₀ (by linarith) (by norm_num : (0 : ℝ) < 3)]
    linarith
  have hev : ∀ᶠ m : ℕ in atTop,
      |(weierstrassCosineSeries a b (weierstrassRightProbe b x m) -
          weierstrassCosineSeries a b x) / (weierstrassRightProbe b x m - x) -
        (weierstrassCosineSeries a b (weierstrassLeftProbe b x m) -
          weierstrassCosineSeries a b x) / (weierstrassLeftProbe b x m - x)| <
        4 / 3 - 2 * Real.pi / (a * b - 1) :=
    hlim_diff.eventually (gt_mem_nhds hc_pos)
  rcases hev.exists with ⟨m, hm⟩
  have hpow : (1 : ℝ) ≤ (a * b) ^ m := one_le_pow₀ hab1.le
  have hgap := weierstrass_probe_gap_lower ha0 ha1 hb hab x m
  nlinarith

end Real
