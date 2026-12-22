module

public import TauCeti.Probability.GeneratingFunction
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Probability.Independence.Basic

/-!
# Probability Generating Functions, Exponential Tilting, and Saddlepoints on `ℕ`

This module develops generating-function calculus, exponential tilting, moment bounds, exact
sum-tilting identities, and saddlepoint asymptotics for probability measures $\eta$ on $\mathbb{N}$
with $\eta(\{0\}) > 0$:

1. **Probability generating function and log-derivative on $[0, 1)$**:
   `ProbabilityTheory.natGenFun`, `ProbabilityTheory.natGenFunDeriv`,
   `ProbabilityTheory.natGenFunDeriv2`, and `ProbabilityTheory.natTiltLogDeriv`
   ($m_\eta(x) = x G_\eta'(x) / G_\eta(x)$), with termwise differentiability on $(-1, 1)$,
   continuity of $m_\eta'$ at $0$ on $[0, 1)$, strict monotonicity on $[0, 1)$ via
   $x\,m_\eta'(x) = \mathrm{Var}(\eta_x) > 0$, and $m_\eta'(0) = \eta(\{1\}) / \eta(\{0\})$.
2. **Exponential tilting, exact tilting identity, and saddlepoint asymptotics**:
   the tilted measure `ProbabilityTheory.natTiltedMeasure` ($\eta_b$), its mean, variance, and
   $O(b)$ third central moment bound on $[0, 1/2]$, the exact sum tilting identity
   `ProbabilityTheory.iidWalk_prob_eq_tilted`, and eventual existence and first-order asymptotics
   of the saddlepoint $b_n$ solving $m_\eta(b_n) = k_n / (n - k_n)$ in the sublinear regime
   $k_n \to \infty$, $k_n / n \to 0$
   (`ProbabilityTheory.exists_eventually_saddlepoint`, `ProbabilityTheory.tendsto_saddlepoint_div`).

## Main declarations

- `ProbabilityTheory.natGenFun`, `ProbabilityTheory.natGenFunDeriv`,
  `ProbabilityTheory.natGenFunDeriv2`, `ProbabilityTheory.natTiltLogDeriv`: generating function,
  formal derivatives, and tilted mean function on $[0, 1)$.
- `ProbabilityTheory.natTiltedMeasure`: exponentially tilted measure $\eta_b$ on $\mathbb{N}$.
- `ProbabilityTheory.hasDerivAt_natGenFun`, `ProbabilityTheory.hasDerivAt_natGenFunDeriv`,
  `ProbabilityTheory.hasDerivAt_natTiltLogDeriv`, `ProbabilityTheory.strictMonoOn_natTiltLogDeriv`:
  analyticity and monotonicity on $[0, 1)$.
- `ProbabilityTheory.tsum_natTiltedMeasure_mean`,
  `ProbabilityTheory.tsum_natTiltedMeasure_variance`,
  `ProbabilityTheory.tsum_natTiltedMeasure_abs_sub_cube_le`: moments of $\eta_b$.
- `ProbabilityTheory.iidWalk_prob_eq_tilted`, `ProbabilityTheory.exists_eventually_saddlepoint`,
  `ProbabilityTheory.tendsto_saddlepoint_div`: exact sum tilting and saddlepoint asymptotics.

## References

* Vanessa Dan, *On the degree distribution of large tentacular Bienaymé-Galton-Watson trees*,
  arXiv:2607.14792 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace ProbabilityTheory

open Filter MeasureTheory Topology

/-! ### 1. Generating function and derivatives on `[0, 1)` -/

section GeneratingFunctionCalculus

/-- The probability generating function $G_\eta(x) = \sum_{j=0}^\infty \eta(\{j\}) x^j$ of a
measure $\eta$ on $\mathbb{N}$. -/
def natGenFun (η : Measure ℕ) (x : ℝ) : ℝ :=
  ∑' j : ℕ, η.real {j} * x ^ j

/-- Definitional unfolding of `ProbabilityTheory.natGenFun`. -/
theorem natGenFun_def (η : Measure ℕ) (x : ℝ) :
    natGenFun η x = ∑' j : ℕ, η.real {j} * x ^ j := by rfl

/-- At $x = 0$, $G_\eta(0) = \eta(\{0\})$. -/
@[simp]
theorem natGenFun_zero (η : Measure ℕ) : natGenFun η 0 = η.real {0} := by
  rw [natGenFun_def, tsum_eq_single 0] <;> simp +contextual

/-- For $x \ge 0$, every term of $G_\eta(x)$ is nonnegative, so $G_\eta(x) \ge 0$. -/
theorem natGenFun_nonneg (η : Measure ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ natGenFun η x :=
  tsum_nonneg fun j ↦ mul_nonneg measureReal_nonneg (pow_nonneg hx j)

/-- The formal first derivative $G_\eta'(x) = \sum_{j=0}^\infty j\,\eta(\{j\}) x^{j-1}$. -/
def natGenFunDeriv (η : Measure ℕ) (x : ℝ) : ℝ :=
  ∑' j : ℕ, (j : ℝ) * η.real {j} * x ^ (j - 1)

/-- Definitional unfolding of `ProbabilityTheory.natGenFunDeriv`. -/
theorem natGenFunDeriv_def (η : Measure ℕ) (x : ℝ) :
    natGenFunDeriv η x = ∑' j : ℕ, (j : ℝ) * η.real {j} * x ^ (j - 1) := by rfl

/-- At $x = 0$, $G_\eta'(0) = \eta(\{1\})$. -/
@[simp]
theorem natGenFunDeriv_zero (η : Measure ℕ) : natGenFunDeriv η 0 = η.real {1} := by
  rw [natGenFunDeriv_def, tsum_eq_single 1]
  · simp
  · intro j hj; rcases eq_or_ne j 0 with rfl | hj0
    · simp
    · simp [show j - 1 ≠ 0 by omega]

/-- For $x \ge 0$, $G_\eta'(x) \ge 0$. -/
theorem natGenFunDeriv_nonneg (η : Measure ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ natGenFunDeriv η x :=
  tsum_nonneg fun _ ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg)
    (pow_nonneg hx _)

/-- The formal second derivative $G_\eta''(x) = \sum_{j=0}^\infty j(j-1)\,\eta(\{j\}) x^{j-2}$. -/
def natGenFunDeriv2 (η : Measure ℕ) (x : ℝ) : ℝ :=
  ∑' j : ℕ, (j : ℝ) * ((j : ℝ) - 1) * η.real {j} * x ^ (j - 2)

/-- Definitional unfolding of `ProbabilityTheory.natGenFunDeriv2`. -/
theorem natGenFunDeriv2_def (η : Measure ℕ) (x : ℝ) :
    natGenFunDeriv2 η x =
      ∑' j : ℕ, (j : ℝ) * ((j : ℝ) - 1) * η.real {j} * x ^ (j - 2) := by rfl

/-- The tilted mean function $m_\eta(x) = x\,G_\eta'(x) / G_\eta(x)$. -/
def natTiltLogDeriv (η : Measure ℕ) (x : ℝ) : ℝ :=
  x * natGenFunDeriv η x / natGenFun η x

/-- Definitional unfolding of `ProbabilityTheory.natTiltLogDeriv`. -/
theorem natTiltLogDeriv_def (η : Measure ℕ) (x : ℝ) :
    natTiltLogDeriv η x = x * natGenFunDeriv η x / natGenFun η x := by rfl

/-- At $x = 0$, $m_\eta(0) = 0$. -/
@[simp]
theorem natTiltLogDeriv_zero (η : Measure ℕ) : natTiltLogDeriv η 0 = 0 := by
  simp [natTiltLogDeriv_def]

private lemma summable_natCast_pow_mul_geom {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (k : ℕ) :
    Summable (fun j : ℕ ↦ (j : ℝ) ^ k * r ^ j) := by
  rcases eq_or_lt_of_le hr0 with rfl | hrpos
  · exact summable_of_ne_finset_zero (s := {0}) fun j hj ↦ by simp [Finset.notMem_singleton.mp hj]
  · refine summable_of_ratio_norm_eventually_le (r := (r + 1) / 2) (by linarith) ?_
    have h1 : Tendsto (fun j : ℕ ↦ ((j + 1 : ℕ) : ℝ) / (j : ℝ)) atTop (𝓝 1) := by
      have h' : Tendsto (fun j : ℕ ↦ (1 : ℝ) + (j : ℝ)⁻¹) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add tendsto_natCast_atTop_atTop.inv_tendsto_atTop
      rw [add_zero] at h'; refine h'.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with j hj
      have hj' : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hj.ne'
      push_cast; field_simp [hj']
    have hlim : Tendsto (fun j : ℕ ↦ (((j + 1 : ℕ) : ℝ) / (j : ℝ)) ^ k * r) atTop (𝓝 r) := by
      simpa using (h1.pow k).mul_const r
    filter_upwards [eventually_gt_atTop 0,
      hlim.eventually (gt_mem_nhds (by linarith : r < (r + 1) / 2))] with j hj hq
    have hj' : (0 : ℝ) < j := Nat.cast_pos.mpr hj
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), pow_succ,
      show ((j + 1 : ℕ) : ℝ) ^ k * (r ^ j * r) =
        ((((j + 1 : ℕ) : ℝ) / (j : ℝ)) ^ k * r) * ((j : ℝ) ^ k * r ^ j) by
        rw [div_pow]; field_simp [pow_ne_zero k hj'.ne']]
    gcongr

private lemma measureReal_singleton_le_one (η : Measure ℕ) [IsProbabilityMeasure η] (j : ℕ) :
    η.real {j} ≤ 1 :=
  (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

private lemma summable_natGenFun_terms (η : Measure ℕ) [IsProbabilityMeasure η] {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) : Summable (fun j : ℕ ↦ η.real {j} * r ^ j) :=
  Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun j ↦ by
    simpa using mul_le_mul_of_nonneg_right (measureReal_singleton_le_one η j) (pow_nonneg hr0 j))
    (summable_natCast_pow_mul_geom hr0 hr1 0)

private lemma summable_natGenFunDeriv_majorant {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun j : ℕ ↦ (j : ℝ) * r ^ (j - 1)) := by
  rw [← summable_nat_add_iff 1]
  simpa [add_mul, pow_one] using
    (summable_natCast_pow_mul_geom hr0 hr1 1).add (summable_natCast_pow_mul_geom hr0 hr1 0)

private lemma summable_natGenFunDeriv2_majorant {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun j : ℕ ↦ (j : ℝ) ^ 2 * r ^ (j - 2)) := by
  rw [← summable_nat_add_iff 2]
  refine ((summable_natCast_pow_mul_geom hr0 hr1 2).add
    (((summable_natCast_pow_mul_geom hr0 hr1 1).mul_left 4).add
      ((summable_natCast_pow_mul_geom hr0 hr1 0).mul_left 4))).congr fun m ↦ ?_
  push_cast; ring

private lemma summable_natGenFunDeriv_terms (η : Measure ℕ) [IsProbabilityMeasure η] {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun j : ℕ ↦ (j : ℝ) * η.real {j} * r ^ (j - 1)) :=
  Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun j ↦ by
    simpa using mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (Nat.cast_nonneg j) (measureReal_singleton_le_one η j))
      (pow_nonneg hr0 (j - 1)))
    (summable_natGenFunDeriv_majorant hr0 hr1)

/-- When $\eta$ is a probability measure, $G_\eta(x)$ agrees with `TauCeti.Probability.pgf id η x`
for $|x| \le 1$. -/
theorem natGenFun_eq_pgf (η : Measure ℕ) [IsProbabilityMeasure η] {x : ℝ} (hx : |x| ≤ 1) :
    natGenFun η x = TauCeti.Probability.pgf id η x :=
  (TauCeti.Probability.pgf_eq_tsum η hx).symm

/-- For $x \in [0, 1)$ and $\eta(\{0\}) > 0$, $G_\eta(x) \ge \eta(\{0\}) > 0$. -/
theorem natGenFun_pos (η : Measure ℕ) [IsProbabilityMeasure η] (h0 : 0 < η.real {0})
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) : 0 < natGenFun η x := by
  have hle : η.real {0} ≤ natGenFun η x := by
    rw [natGenFun_def]
    simpa using (summable_natGenFun_terms η hx0 hx1).le_tsum 0 (fun _ _ ↦ by positivity)
  exact lt_of_lt_of_le h0 hle

/-- Monotonicity of $G_\eta$ on $[0, 1]$: $G_\eta(x) \le G_\eta(y)$ for $0 \le x \le y \le 1$. -/
theorem monotoneOn_natGenFun (η : Measure ℕ) [IsProbabilityMeasure η] :
    MonotoneOn (natGenFun η) (Set.Icc 0 1) := by
  intro x hx y hy hxy
  have hsum1 : Summable (fun j : ℕ ↦ η.real {j}) := by
    simpa using (TauCeti.Probability.hasSum_pgf η (by norm_num : |(1 : ℝ)| ≤ 1)).summable
  have hsumy : Summable (fun j : ℕ ↦ η.real {j} * y ^ j) :=
    Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg measureReal_nonneg (pow_nonneg hy.1 _))
      (fun j ↦ by
        simpa only [mul_one] using
          mul_le_mul_of_nonneg_left (pow_le_one₀ hy.1 hy.2) measureReal_nonneg)
      hsum1
  have hsumx : Summable (fun j : ℕ ↦ η.real {j} * x ^ j) :=
    Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg measureReal_nonneg (pow_nonneg hx.1 _))
      (fun j ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1 hxy j) measureReal_nonneg) hsumy
  rw [natGenFun_def, natGenFun_def]
  exact hsumx.tsum_le_tsum
    (fun j ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1 hxy j) measureReal_nonneg) hsumy

/-- Upper bound $G_\eta(x) \le 1$ on $[0, 1]$ for any probability measure $\eta$. -/
theorem natGenFun_le_one (η : Measure ℕ) [IsProbabilityMeasure η] {x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : natGenFun η x ≤ 1 := by
  have h1 : natGenFun η 1 = 1 := by
    rw [natGenFun_eq_pgf η (by norm_num), TauCeti.Probability.pgf_one, probReal_univ]
  exact (monotoneOn_natGenFun η ⟨hx0, hx1⟩ ⟨zero_le_one, le_rfl⟩ hx1).trans_eq h1

/-- Monotonicity of $G_\eta'$ on $[0, 1)$: $G_\eta'(x) \le G_\eta'(y)$ for
$0 \le x \le y < 1$. -/
theorem monotoneOn_natGenFunDeriv (η : Measure ℕ) [IsProbabilityMeasure η] :
    MonotoneOn (natGenFunDeriv η) (Set.Ico 0 1) := by
  intro x hx y hy hxy
  rw [natGenFunDeriv_def, natGenFunDeriv_def]
  exact (summable_natGenFunDeriv_terms η hx.1 (lt_of_le_of_lt hxy hy.2)).tsum_le_tsum
    (fun j ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1 hxy (j - 1))
      (mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg))
    (summable_natGenFunDeriv_terms η hy.1 hy.2)

/-- Termwise differentiability of $G_\eta$ on $(-1, 1)$ with derivative $G_\eta'$. -/
theorem hasDerivAt_natGenFun (η : Measure ℕ) [IsProbabilityMeasure η]
    {x : ℝ} (hx : x ∈ Set.Ioo (-1) 1) :
    HasDerivAt (natGenFun η) (natGenFunDeriv η x) x := by
  have habs : |x| < 1 := abs_lt.mpr hx
  set r := (|x| + 1) / 2
  have hrpos : 0 < r := by have := abs_nonneg x; dsimp [r]; linarith
  have hr1 : r < 1 := by dsimp [r]; linarith
  exact hasDerivAt_tsum_of_isPreconnected (g := fun j y ↦ η.real {j} * y ^ j)
    (g' := fun j y ↦ (j : ℝ) * η.real {j} * y ^ (j - 1))
    (summable_natGenFunDeriv_majorant hrpos.le hr1) isOpen_Ioo isPreconnected_Ioo
    (fun j y _ ↦ by convert (hasDerivAt_pow j y).const_mul (η.real {j}) using 1; ring)
    (fun j y hy ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg j),
        abs_of_nonneg measureReal_nonneg, abs_pow]
      have hyr : |y| ≤ r := (abs_lt.mpr hy).le
      exact mul_le_mul
        (mul_le_of_le_one_right (Nat.cast_nonneg j) (measureReal_singleton_le_one η j))
        (pow_le_pow_left₀ (abs_nonneg y) hyr (j - 1))
        (pow_nonneg (abs_nonneg y) (j - 1)) (Nat.cast_nonneg j))
    ⟨by linarith, hrpos⟩ (summable_natGenFun_terms η le_rfl zero_lt_one)
    (abs_lt.mp (by dsimp [r]; linarith))

private lemma natGenFunDeriv_eq_tsum_succ (η : Measure ℕ) [IsProbabilityMeasure η] {x : ℝ}
    (hx : |x| < 1) :
    natGenFunDeriv η x = ∑' m : ℕ, ((m + 1 : ℕ) : ℝ) * η.real {m + 1} * x ^ m := by
  have hsum : Summable (fun j : ℕ ↦ (j : ℝ) * η.real {j} * x ^ (j - 1)) :=
    Summable.of_norm_bounded (summable_natGenFunDeriv_majorant (abs_nonneg x) hx) fun j ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg j),
        abs_of_nonneg measureReal_nonneg, abs_pow]
      exact mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right (Nat.cast_nonneg j) (measureReal_singleton_le_one η j))
        (pow_nonneg (abs_nonneg x) _)
  rw [natGenFunDeriv_def, hsum.tsum_eq_zero_add]; simp

private lemma natGenFunDeriv2_eq_tsum_succ (η : Measure ℕ) [IsProbabilityMeasure η] {x : ℝ}
    (hx : |x| < 1) :
    natGenFunDeriv2 η x =
      ∑' m : ℕ, (m : ℝ) * (((m + 1 : ℕ) : ℝ) * η.real {m + 1}) * x ^ (m - 1) := by
  have hsum : Summable (fun j : ℕ ↦ (j : ℝ) * ((j : ℝ) - 1) * η.real {j} * x ^ (j - 2)) :=
    Summable.of_norm_bounded (summable_natGenFunDeriv2_majorant (abs_nonneg x) hx) fun j ↦ by
      rcases j with _ | _ | k
      · simp
      · simp
      · rw [show k + 1 + 1 - 2 = k by omega, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
          abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (by push_cast; linarith),
          abs_of_nonneg measureReal_nonneg, abs_pow]
        have hpoly : ((k + 1 + 1 : ℕ) : ℝ) * (((k + 1 + 1 : ℕ) : ℝ) - 1) ≤
            ((k + 1 + 1 : ℕ) : ℝ) ^ 2 := by push_cast; nlinarith
        exact mul_le_mul_of_nonneg_right
          (mul_le_of_le_one_right (by push_cast; ring_nf; positivity)
            (measureReal_singleton_le_one η _) |>.trans hpoly)
          (pow_nonneg (abs_nonneg x) _)
  rw [natGenFunDeriv2_def, hsum.tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_sub, mul_neg, mul_one, neg_zero, zero_mul, zero_add]
  congr 1; funext m; rcases m with _ | k
  · simp
  · rw [show k + 1 - 1 = k by omega]; push_cast; ring

/-- Termwise differentiability of $G_\eta'$ on $(-1, 1)$ with derivative $G_\eta''$. -/
theorem hasDerivAt_natGenFunDeriv (η : Measure ℕ) [IsProbabilityMeasure η]
    {x : ℝ} (hx : x ∈ Set.Ioo (-1) 1) :
    HasDerivAt (natGenFunDeriv η) (natGenFunDeriv2 η x) x := by
  have habs : |x| < 1 := abs_lt.mpr hx
  set r := (|x| + 1) / 2
  have hrpos : 0 < r := by have := abs_nonneg x; dsimp [r]; linarith
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hmaj : Summable (fun m : ℕ ↦ (m : ℝ) * ((m + 1 : ℕ) : ℝ) * r ^ (m - 1)) := by
    rw [← summable_nat_add_iff 1]
    refine ((summable_natCast_pow_mul_geom hrpos.le hr1 2).add
      (((summable_natCast_pow_mul_geom hrpos.le hr1 1).mul_left 3).add
        ((summable_natCast_pow_mul_geom hrpos.le hr1 0).mul_left 2))).congr fun n ↦ ?_
    simp only [Nat.add_sub_cancel, pow_succ]; push_cast; ring
  have hd : HasDerivAt (fun y : ℝ ↦ ∑' m : ℕ, ((m + 1 : ℕ) : ℝ) * η.real {m + 1} * y ^ m)
      (∑' m : ℕ, (m : ℝ) * (((m + 1 : ℕ) : ℝ) * η.real {m + 1}) * x ^ (m - 1)) x :=
    hasDerivAt_tsum_of_isPreconnected
      (g := fun m y ↦ ((m + 1 : ℕ) : ℝ) * η.real {m + 1} * y ^ m)
      (g' := fun m y ↦ (m : ℝ) * (((m + 1 : ℕ) : ℝ) * η.real {m + 1}) * y ^ (m - 1))
      hmaj isOpen_Ioo isPreconnected_Ioo
      (fun m y _ ↦ by
        convert (hasDerivAt_pow m y).const_mul (((m + 1 : ℕ) : ℝ) * η.real {m + 1}) using 1; ring)
      (fun m y hy ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg m),
          abs_of_nonneg (by positivity), abs_pow]
        have hyr : |y| ≤ r := (abs_lt.mpr hy).le
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left
            (mul_le_of_le_one_right (by positivity) (measureReal_singleton_le_one η _))
            (Nat.cast_nonneg m))
          (pow_le_pow_left₀ (abs_nonneg y) hyr (m - 1))
          (pow_nonneg (abs_nonneg y) (m - 1)) (by positivity))
      ⟨by linarith, hrpos⟩
      (summable_of_ne_finset_zero (s := {0}) fun m hm ↦ by
        simp [zero_pow (Finset.notMem_singleton.mp hm)])
      (abs_lt.mp (by dsimp [r]; linarith))
  rw [← natGenFunDeriv2_eq_tsum_succ η habs] at hd
  exact hd.congr_of_eventuallyEq (by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact natGenFunDeriv_eq_tsum_succ η (abs_lt.mpr hy))

/-- Explicit derivative of $m_\eta(x) = x\,G_\eta'(x) / G_\eta(x)$ at any $x \in [0, 1)$ when
$\eta(\{0\}) > 0$. -/
theorem hasDerivAt_natTiltLogDeriv (η : Measure ℕ) [IsProbabilityMeasure η] (h0 : 0 < η.real {0})
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    HasDerivAt (natTiltLogDeriv η)
      (((natGenFunDeriv η x + x * natGenFunDeriv2 η x) * natGenFun η x -
        (x * natGenFunDeriv η x) * natGenFunDeriv η x) / natGenFun η x ^ 2) x := by
  have hx : x ∈ Set.Ioo (-1) 1 := ⟨by linarith, hx1⟩
  have hnum := (hasDerivAt_id x).mul (hasDerivAt_natGenFunDeriv η hx)
  rw [one_mul] at hnum
  exact hnum.div (hasDerivAt_natGenFun η hx) (natGenFun_pos η h0 hx0 hx1).ne'

/-- Derivative of $m_\eta$ at $0$: $m_\eta'(0) = \eta(\{1\}) / \eta(\{0\})$. -/
theorem hasDerivAt_natTiltLogDeriv_zero (η : Measure ℕ) [IsProbabilityMeasure η]
    (h0 : 0 < η.real {0}) :
    HasDerivAt (natTiltLogDeriv η) (η.real {1} / η.real {0}) 0 := by
  have h := hasDerivAt_natTiltLogDeriv η h0 le_rfl zero_lt_one
  simp only [natGenFun_zero, natGenFunDeriv_zero, zero_mul, add_zero, sub_zero] at h
  convert h using 1; field_simp [h0.ne']

/-- Right-hand continuity of $m_\eta$ at $0$: $m_\eta(x) \to 0$ as $x \to 0^+$. -/
theorem tendsto_natTiltLogDeriv_nhdsGE_zero (η : Measure ℕ) [IsProbabilityMeasure η]
    (h0 : 0 < η.real {0}) : Tendsto (natTiltLogDeriv η) (𝓝[≥] 0) (𝓝 0) := by
  have hc := (hasDerivAt_natTiltLogDeriv_zero η h0).continuousAt
  rw [ContinuousAt, natTiltLogDeriv_zero] at hc
  exact hc.mono_left nhdsWithin_le_nhds

/-- Right-hand continuity of $m_\eta'$ at $0$ on $[0, 1)$. -/
theorem continuousWithinAt_deriv_natTiltLogDeriv_zero (η : Measure ℕ)
    [IsProbabilityMeasure η] (h0 : 0 < η.real {0}) :
    ContinuousWithinAt (deriv (natTiltLogDeriv η)) (Set.Ico 0 1) 0 := by
  have hG_cont : ContinuousAt (natGenFun η) 0 :=
    (hasDerivAt_natGenFun η ⟨by norm_num, by norm_num⟩).continuousAt
  have hG'_cont : ContinuousAt (natGenFunDeriv η) 0 :=
    (hasDerivAt_natGenFunDeriv η ⟨by norm_num, by norm_num⟩).continuousAt
  have hG''_cont : ContinuousAt (natGenFunDeriv2 η) 0 := by
    have hcont_tsum : ContinuousOn
        (fun x : ℝ ↦ ∑' j : ℕ, (j : ℝ) * ((j : ℝ) - 1) * η.real {j} * x ^ (j - 2))
        (Set.Icc (-1 / 2) (1 / 2)) := by
      refine continuousOn_tsum (fun j ↦ by fun_prop)
        (summable_natGenFunDeriv2_majorant (r := 1 / 2) (by norm_num) (by norm_num))
        fun j x hx ↦ ?_
      rcases j with _ | _ | k
      · simp
      · simp
      · rw [show k + 1 + 1 - 2 = k by omega, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
          abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (by push_cast; linarith),
          abs_of_nonneg measureReal_nonneg, abs_pow]
        have hx12 : |x| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
        have hpoly : ((k + 1 + 1 : ℕ) : ℝ) * (((k + 1 + 1 : ℕ) : ℝ) - 1) ≤
            ((k + 1 + 1 : ℕ) : ℝ) ^ 2 := by push_cast; nlinarith
        exact mul_le_mul
          (mul_le_of_le_one_right (by push_cast; ring_nf; positivity)
            (measureReal_singleton_le_one η _) |>.trans hpoly)
          (pow_le_pow_left₀ (abs_nonneg x) hx12 k) (pow_nonneg (abs_nonneg x) k) (by positivity)
    exact hcont_tsum.continuousAt (Icc_mem_nhds (by norm_num) (by norm_num))
  have hformula_cont : ContinuousAt (fun x : ℝ ↦
      ((natGenFunDeriv η x + x * natGenFunDeriv2 η x) * natGenFun η x -
        (x * natGenFunDeriv η x) * natGenFunDeriv η x) / natGenFun η x ^ 2) 0 :=
    ContinuousAt.div
      (((hG'_cont.add (continuousAt_id.mul hG''_cont)).mul hG_cont).sub
        ((continuousAt_id.mul hG'_cont).mul hG'_cont))
      (hG_cont.pow 2) (by rw [natGenFun_zero]; positivity)
  refine (hformula_cont.continuousWithinAt).congr_of_eventuallyEq ?_
    (hasDerivAt_natTiltLogDeriv η h0 le_rfl zero_lt_one).deriv
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (hasDerivAt_natTiltLogDeriv η h0 hx.1 hx.2).deriv

end GeneratingFunctionCalculus

/-! ### 2. Exponential tilting, moments, and saddlepoint asymptotics -/

section ExponentialTilting

/-- The exponentially tilted measure $\eta_b = \sum_{j=0}^\infty \frac{\eta(\{j\}) b^j}{G_\eta(b)}
\delta_j$ on $\mathbb{N}$. -/
def natTiltedMeasure (η : Measure ℕ) (b : ℝ) : Measure ℕ :=
  Measure.sum fun j : ℕ ↦
    ENNReal.ofReal (η.real {j} * b ^ j / natGenFun η b) • Measure.dirac j

/-- Definitional unfolding of `ProbabilityTheory.natTiltedMeasure`. -/
theorem natTiltedMeasure_def (η : Measure ℕ) (b : ℝ) :
    natTiltedMeasure η b =
      Measure.sum fun j : ℕ ↦
        ENNReal.ofReal (η.real {j} * b ^ j / natGenFun η b) • Measure.dirac j := by rfl

/-- Singleton measure of `ProbabilityTheory.natTiltedMeasure`. -/
@[simp]
theorem natTiltedMeasure_singleton (η : Measure ℕ) (b : ℝ) (j : ℕ) :
    natTiltedMeasure η b {j} = ENNReal.ofReal (η.real {j} * b ^ j / natGenFun η b) := by
  rw [natTiltedMeasure_def, Measure.sum_smul_dirac_singleton]

/-- Real singleton mass of `ProbabilityTheory.natTiltedMeasure` for $b \in [0, 1)$. -/
@[simp]
theorem natTiltedMeasure_real_singleton (η : Measure ℕ) [IsProbabilityMeasure η]
    (h0 : 0 < η.real {0}) {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) (j : ℕ) :
    (natTiltedMeasure η b).real {j} = η.real {j} * b ^ j / natGenFun η b := by
  rw [Measure.real, natTiltedMeasure_singleton, ENNReal.toReal_ofReal
    (div_nonneg (mul_nonneg measureReal_nonneg (pow_nonneg hb0 j))
      (natGenFun_pos η h0 hb0 hb1).le)]

/-- For $b \in [0, 1)$ and $\eta(\{0\}) > 0$, $\eta_b$ is a probability measure on $\mathbb{N}$. -/
theorem isProbabilityMeasure_natTiltedMeasure (η : Measure ℕ) [IsProbabilityMeasure η]
    (h0 : 0 < η.real {0}) {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) :
    IsProbabilityMeasure (natTiltedMeasure η b) where
  measure_univ := by
    rw [natTiltedMeasure_def, Measure.sum_apply _ MeasurableSet.univ]
    simp only [smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
    have hG := natGenFun_pos η h0 hb0 hb1
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
      ((summable_natGenFun_terms η hb0 hb1).div_const _),
      tsum_div_const, ← natGenFun_def, div_self hG.ne', ENNReal.ofReal_one]

/-- Summability of $j^k \eta_b(\{j\})$ for all $k \in \mathbb{N}$ and $b \in [0, 1)$. -/
theorem summable_natTiltedMeasure_pow_mul (η : Measure ℕ) [IsProbabilityMeasure η]
    (h0 : 0 < η.real {0}) {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) (k : ℕ) :
    Summable (fun j : ℕ ↦ (j : ℝ) ^ k * (natTiltedMeasure η b).real {j}) :=
  Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun j ↦ by
    rw [natTiltedMeasure_real_singleton η h0 hb0 hb1 j, ← mul_div_assoc, mul_left_comm]
    have hG := natGenFun_pos η h0 hb0 hb1
    exact div_le_div_of_nonneg_right
      (mul_le_of_le_one_left (by positivity) (measureReal_singleton_le_one η j)) hG.le)
    ((summable_natCast_pow_mul_geom hb0 hb1 k).div_const (natGenFun η b))

/-- Total mass of the tilted singleton probabilities on $\mathbb{N}$. -/
theorem tsum_natTiltedMeasure_real_singleton (η : Measure ℕ) [IsProbabilityMeasure η]
    (h0 : 0 < η.real {0}) {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) :
    ∑' j : ℕ, (natTiltedMeasure η b).real {j} = 1 := by
  simp_rw [natTiltedMeasure_real_singleton η h0 hb0 hb1]
  rw [tsum_div_const, ← natGenFun_def, div_self (natGenFun_pos η h0 hb0 hb1).ne']

/-- Mean of the tilted measure $\eta_b$: $\sum_{j=0}^\infty j\,\eta_b(\{j\}) = m_\eta(b)$. -/
theorem tsum_natTiltedMeasure_mean (η : Measure ℕ) [IsProbabilityMeasure η]
    (h0 : 0 < η.real {0}) {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) :
    ∑' j : ℕ, (j : ℝ) * (natTiltedMeasure η b).real {j} = natTiltLogDeriv η b := by
  have hrewrite : (fun j : ℕ ↦ (j : ℝ) * (natTiltedMeasure η b).real {j}) =
      (fun j : ℕ ↦ ((j : ℝ) * η.real {j} * b ^ (j - 1)) * (b / natGenFun η b)) := by
    ext j; rw [natTiltedMeasure_real_singleton η h0 hb0 hb1 j]; rcases j with _ | k
    · simp
    · simp only [Nat.add_sub_cancel, pow_succ]; ring
  rw [hrewrite, tsum_mul_right, ← natGenFunDeriv_def, natTiltLogDeriv_def]; ring

/-- Variance of the tilted measure $\eta_b$:
$\sum_{j=0}^\infty (j - m_\eta(b))^2 \eta_b(\{j\}) = b\,m_\eta'(b)$. -/
theorem tsum_natTiltedMeasure_variance (η : Measure ℕ) [IsProbabilityMeasure η]
    (h0 : 0 < η.real {0}) {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) :
    ∑' j : ℕ, ((j : ℝ) - natTiltLogDeriv η b) ^ 2 * (natTiltedMeasure η b).real {j} =
      b * deriv (natTiltLogDeriv η) b := by
  have hG := natGenFun_pos η h0 hb0 hb1
  have h0sum : Summable (fun j : ℕ ↦ (natTiltedMeasure η b).real {j}) := by
    simpa using summable_natTiltedMeasure_pow_mul η h0 hb0 hb1 0
  have h1sum : Summable (fun j : ℕ ↦ (j : ℝ) * (natTiltedMeasure η b).real {j}) := by
    simpa using summable_natTiltedMeasure_pow_mul η h0 hb0 hb1 1
  have h2sum := summable_natTiltedMeasure_pow_mul η h0 hb0 hb1 2
  have hfact2 : ∑' j : ℕ, (j : ℝ) * ((j : ℝ) - 1) * (natTiltedMeasure η b).real {j} =
      b ^ 2 * natGenFunDeriv2 η b / natGenFun η b := by
    have hrewrite : (fun j : ℕ ↦ (j : ℝ) * ((j : ℝ) - 1) * (natTiltedMeasure η b).real {j}) =
        (fun j : ℕ ↦
          ((j : ℝ) * ((j : ℝ) - 1) * η.real {j} * b ^ (j - 2)) * (b ^ 2 / natGenFun η b)) := by
      ext j; rw [natTiltedMeasure_real_singleton η h0 hb0 hb1 j]; rcases j with _ | _ | k
      · simp
      · simp
      · rw [show k + 1 + 1 - 2 = k by omega, show b ^ (k + 1 + 1) = b ^ k * b ^ 2 by ring]; ring
    rw [hrewrite, tsum_mul_right, ← natGenFunDeriv2_def]; ring
  have hfact2_sum :
      Summable (fun j : ℕ ↦ (j : ℝ) * ((j : ℝ) - 1) * (natTiltedMeasure η b).real {j}) := by
    convert h2sum.sub h1sum using 1; ext j; ring
  have hsq : ∑' j : ℕ, (j : ℝ) ^ 2 * (natTiltedMeasure η b).real {j} =
      (b * natGenFunDeriv η b + b ^ 2 * natGenFunDeriv2 η b) / natGenFun η b := by
    have hsplit : (fun j : ℕ ↦ (j : ℝ) ^ 2 * (natTiltedMeasure η b).real {j}) =
        (fun j : ℕ ↦ (j : ℝ) * ((j : ℝ) - 1) * (natTiltedMeasure η b).real {j} +
          (j : ℝ) * (natTiltedMeasure η b).real {j}) := by ext j; ring
    rw [hsplit, hfact2_sum.tsum_add h1sum, hfact2, tsum_natTiltedMeasure_mean η h0 hb0 hb1,
      natTiltLogDeriv_def]; ring
  have hexpand :
      (fun j : ℕ ↦ ((j : ℝ) - natTiltLogDeriv η b) ^ 2 * (natTiltedMeasure η b).real {j}) =
      (fun j : ℕ ↦ (j : ℝ) ^ 2 * (natTiltedMeasure η b).real {j} +
        ((-2 * natTiltLogDeriv η b) * ((j : ℝ) * (natTiltedMeasure η b).real {j}) +
          (natTiltLogDeriv η b ^ 2) * (natTiltedMeasure η b).real {j})) := by ext j; ring
  rw [hexpand, h2sum.tsum_add ((h1sum.mul_left _).add (h0sum.mul_left _)),
    (h1sum.mul_left _).tsum_add (h0sum.mul_left _), tsum_mul_left, tsum_mul_left,
    hsq, tsum_natTiltedMeasure_mean η h0 hb0 hb1,
    tsum_natTiltedMeasure_real_singleton η h0 hb0 hb1,
    (hasDerivAt_natTiltLogDeriv η h0 hb0 hb1).deriv, natTiltLogDeriv_def]
  field_simp [hG.ne']; ring

/-- Nonnegativity of $m_\eta(x)$ for $x \in [0, 1)$ when $\eta(\{0\}) > 0$. -/
theorem natTiltLogDeriv_nonneg (η : Measure ℕ) [IsProbabilityMeasure η]
    (h0 : 0 < η.real {0}) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    0 ≤ natTiltLogDeriv η x := by
  rw [← tsum_natTiltedMeasure_mean η h0 hx0 hx1]
  exact tsum_nonneg fun _ ↦ by positivity

/-- Strict monotonicity of $m_\eta(x) = x\,G_\eta'(x) / G_\eta(x)$ on $[0, 1)$ whenever
$\eta(\{0\}) > 0$ and $\eta(\{1\}) > 0$. -/
theorem strictMonoOn_natTiltLogDeriv (η : Measure ℕ) [IsProbabilityMeasure η]
    (h0 : 0 < η.real {0}) (h1 : 0 < η.real {1}) :
    StrictMonoOn (natTiltLogDeriv η) (Set.Ico 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ico 0 1)
    (fun x hx ↦ (hasDerivAt_natTiltLogDeriv η h0 hx.1 hx.2).continuousAt.continuousWithinAt) ?_
  rw [interior_Ico]; intro x hx
  have hvar := tsum_natTiltedMeasure_variance η h0 hx.1.le hx.2
  have hvar_pos :
      0 < ∑' j : ℕ, ((j : ℝ) - natTiltLogDeriv η x) ^ 2 * (natTiltedMeasure η x).real {j} := by
    have hsum : Summable (fun j : ℕ ↦
        ((j : ℝ) - natTiltLogDeriv η x) ^ 2 * (natTiltedMeasure η x).real {j}) := by
      convert (summable_natTiltedMeasure_pow_mul η h0 hx.1.le hx.2 2).add
        (((summable_natTiltedMeasure_pow_mul η h0 hx.1.le hx.2 1).mul_left
          (-2 * natTiltLogDeriv η x)).add
          ((summable_natTiltedMeasure_pow_mul η h0 hx.1.le hx.2 0).mul_left
            (natTiltLogDeriv η x ^ 2))) using 1; ext j; ring
    have hge0 : ((0 : ℝ) - natTiltLogDeriv η x) ^ 2 * (natTiltedMeasure η x).real {0} ≤
        ∑' j : ℕ, ((j : ℝ) - natTiltLogDeriv η x) ^ 2 * (natTiltedMeasure η x).real {j} := by
      simpa using hsum.le_tsum 0 fun _ _ ↦ by positivity
    have hge1 : ((1 : ℝ) - natTiltLogDeriv η x) ^ 2 * (natTiltedMeasure η x).real {1} ≤
        ∑' j : ℕ, ((j : ℝ) - natTiltLogDeriv η x) ^ 2 * (natTiltedMeasure η x).real {j} := by
      simpa using hsum.le_tsum 1 fun _ _ ↦ by positivity
    have hp0 : 0 < (natTiltedMeasure η x).real {0} := by
      rw [natTiltedMeasure_real_singleton η h0 hx.1.le hx.2 0]
      exact div_pos (by simpa using h0) (natGenFun_pos η h0 hx.1.le hx.2)
    have hp1 : 0 < (natTiltedMeasure η x).real {1} := by
      rw [natTiltedMeasure_real_singleton η h0 hx.1.le hx.2 1]
      exact div_pos (by simpa using mul_pos h1 hx.1) (natGenFun_pos η h0 hx.1.le hx.2)
    by_cases hm : natTiltLogDeriv η x = 0
    · have hpos1 : 0 < ((1 : ℝ) - natTiltLogDeriv η x) ^ 2 * (natTiltedMeasure η x).real {1} := by
        rw [hm]; positivity
      linarith
    · have hsq0 : 0 < ((0 : ℝ) - natTiltLogDeriv η x) ^ 2 := sq_pos_of_ne_zero (by simp [hm])
      linarith [mul_pos hsq0 hp0]
  rw [hvar] at hvar_pos
  exact pos_of_mul_pos_right hvar_pos hx.1.le

private lemma abs_sub_cube_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |x - y| ^ 3 ≤ 4 * (x ^ 3 + y ^ 3) := by
  have h1 : |x - y| ≤ x + y := by
    simpa [abs_of_nonneg hx, abs_of_nonneg hy] using abs_sub x y
  have h2 : (x + y) ^ 3 ≤ 4 * (x ^ 3 + y ^ 3) := by nlinarith [sq_nonneg (x - y)]
  exact le_trans (pow_le_pow_left₀ (abs_nonneg _) h1 3) h2

/-- Uniform $O(b)$ third central moment bound for $\eta_b$ on $[0, 1/2]$. -/
theorem tsum_natTiltedMeasure_abs_sub_cube_le (η : Measure ℕ) [IsProbabilityMeasure η]
    (h0 : 0 < η.real {0}) :
    ∃ C > 0, ∀ b : ℝ, 0 ≤ b → b ≤ 1 / 2 →
      ∑' j : ℕ, |(j : ℝ) - natTiltLogDeriv η b| ^ 3 * (natTiltedMeasure η b).real {j} ≤ C * b := by
  have h12 : (1 / 2 : ℝ) < 1 := by norm_num
  set M1 := natGenFunDeriv η (1 / 2)
  set M3 := ∑' j : ℕ, (j : ℝ) ^ 3 * (1 / 2 : ℝ) ^ j
  have hM1_nonneg : 0 ≤ M1 := tsum_nonneg fun _ ↦ by positivity
  have hM3_sum := summable_natCast_pow_mul_geom (by norm_num) h12 3
  set A := M1 / η.real {0}
  set D := M3 / η.real {0}
  refine ⟨4 * (2 * D + A ^ 3) + 1, by positivity, fun b hb0 hb12 ↦ ?_⟩
  have hb1 : b < 1 := lt_of_le_of_lt hb12 h12
  have hGb : η.real {0} ≤ natGenFun η b := by
    rw [natGenFun_def]
    simpa using (summable_natGenFun_terms η hb0 hb1).le_tsum 0 (fun _ _ ↦ by positivity)
  have hm_le : natTiltLogDeriv η b ≤ A * b := by
    rw [natTiltLogDeriv_def]
    have hG'le : natGenFunDeriv η b ≤ M1 :=
      monotoneOn_natGenFunDeriv η ⟨hb0, hb1⟩ ⟨by norm_num, h12⟩ hb12
    calc b * natGenFunDeriv η b / natGenFun η b ≤ b * M1 / η.real {0} := by gcongr
      _ = A * b := by dsimp [A]; ring
  have h3_sum := summable_natTiltedMeasure_pow_mul η h0 hb0 hb1 3
  have h0_sum : Summable (fun j : ℕ ↦ (natTiltedMeasure η b).real {j}) := by
    simpa using summable_natTiltedMeasure_pow_mul η h0 hb0 hb1 0
  have hm_nonneg := natTiltLogDeriv_nonneg η h0 hb0 hb1
  have hpointwise : ∀ j : ℕ,
      |(j : ℝ) - natTiltLogDeriv η b| ^ 3 * (natTiltedMeasure η b).real {j} ≤
        4 * ((j : ℝ) ^ 3 * (natTiltedMeasure η b).real {j} +
          natTiltLogDeriv η b ^ 3 * (natTiltedMeasure η b).real {j}) := fun j ↦ by
    have := mul_le_mul_of_nonneg_right (abs_sub_cube_le (Nat.cast_nonneg j) hm_nonneg)
      (measureReal_nonneg (μ := natTiltedMeasure η b) (s := {j}))
    linarith
  have hlhs_sum := Summable.of_nonneg_of_le (fun _ ↦ by positivity) hpointwise
    ((h3_sum.add (h0_sum.mul_left _)).mul_left 4)
  have htsum_le :
      ∑' j : ℕ, |(j : ℝ) - natTiltLogDeriv η b| ^ 3 * (natTiltedMeasure η b).real {j} ≤
        4 * ((∑' j : ℕ, (j : ℝ) ^ 3 * (natTiltedMeasure η b).real {j}) +
          natTiltLogDeriv η b ^ 3 * (∑' j : ℕ, (natTiltedMeasure η b).real {j})) := by
    calc ∑' j : ℕ, |(j : ℝ) - natTiltLogDeriv η b| ^ 3 * (natTiltedMeasure η b).real {j}
        ≤ ∑' j : ℕ, 4 * ((j : ℝ) ^ 3 * (natTiltedMeasure η b).real {j} +
            natTiltLogDeriv η b ^ 3 * (natTiltedMeasure η b).real {j}) :=
          hlhs_sum.tsum_le_tsum hpointwise ((h3_sum.add (h0_sum.mul_left _)).mul_left 4)
      _ = 4 * ((∑' j : ℕ, (j : ℝ) ^ 3 * (natTiltedMeasure η b).real {j}) +
            natTiltLogDeriv η b ^ 3 * (∑' j : ℕ, (natTiltedMeasure η b).real {j})) := by
          rw [tsum_mul_left, h3_sum.tsum_add (h0_sum.mul_left _), tsum_mul_left]
  have h3_le : ∑' j : ℕ, (j : ℝ) ^ 3 * (natTiltedMeasure η b).real {j} ≤ 2 * D * b := by
    have hpt2 : ∀ j : ℕ, (j : ℝ) ^ 3 * (natTiltedMeasure η b).real {j} ≤
        (2 * b / η.real {0}) * ((j : ℝ) ^ 3 * (1 / 2 : ℝ) ^ j) := by
      intro j; rw [natTiltedMeasure_real_singleton η h0 hb0 hb1 j]; rcases j with _ | k
      · simp
      · have hpow2 : b ^ (k + 1) ≤ b * (1 / 2 : ℝ) ^ k := by rw [pow_succ']; gcongr
        have hpow3 : (1 / 2 : ℝ) ^ k = 2 * (1 / 2 : ℝ) ^ (k + 1) := by rw [pow_succ']; ring
        have h1 := measureReal_singleton_le_one η (k + 1)
        calc ((k + 1 : ℕ) : ℝ) ^ 3 * (η.real {k + 1} * b ^ (k + 1) / natGenFun η b)
            ≤ ((k + 1 : ℕ) : ℝ) ^ 3 * (1 * (b * (1 / 2 : ℝ) ^ k) / η.real {0}) := by gcongr
          _ = (2 * b / η.real {0}) * (((k + 1 : ℕ) : ℝ) ^ 3 * (1 / 2 : ℝ) ^ (k + 1)) := by
              rw [hpow3]; ring
    calc ∑' j : ℕ, (j : ℝ) ^ 3 * (natTiltedMeasure η b).real {j}
        ≤ ∑' j : ℕ, (2 * b / η.real {0}) * ((j : ℝ) ^ 3 * (1 / 2 : ℝ) ^ j) :=
          h3_sum.tsum_le_tsum hpt2 (hM3_sum.mul_left _)
      _ = 2 * D * b := by rw [tsum_mul_left]; dsimp [D, M3]; ring
  have hm_cube_le : natTiltLogDeriv η b ^ 3 ≤ A ^ 3 * b := by
    have hA_nonneg : 0 ≤ A := div_nonneg hM1_nonneg h0.le
    have hb2 : b ^ 2 ≤ b := by nlinarith
    have hb3 : b ^ 3 ≤ b := by nlinarith
    calc natTiltLogDeriv η b ^ 3 ≤ (A * b) ^ 3 := pow_le_pow_left₀ hm_nonneg hm_le 3
      _ = A ^ 3 * b ^ 3 := by ring
      _ ≤ A ^ 3 * b := by gcongr
  rw [tsum_natTiltedMeasure_real_singleton η h0 hb0 hb1, mul_one] at htsum_le
  linarith

/-- Discrete convolution decomposition for the sum of two independent $\mathbb{N}$-valued random
variables. -/
theorem indepFun_prob_add_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {U V : Ω → ℕ} (hUV : IndepFun U V P)
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) (s : ℕ) :
    P.real {ω | U ω + V ω = s} =
      ∑ u ∈ Finset.range (s + 1), P.real {ω | U ω = u} * P.real {ω | V ω = s - u} := by
  set U' := hU.mk U; set V' := hV.mk V
  have hU'_ae : U' =ᵐ[P] U := hU.ae_eq_mk.symm
  have hV'_ae : V' =ᵐ[P] V := hV.ae_eq_mk.symm
  have hUV' : IndepFun U' V' P := hUV.congr hU.ae_eq_mk hV.ae_eq_mk
  have hset_eq : {ω | U' ω + V' ω = s} =
      ⋃ u ∈ Finset.range (s + 1), ({ω | U' ω = u} ∩ {ω | V' ω = s - u}) := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range, Set.mem_inter_iff]
    exact ⟨fun h ↦ ⟨U' ω, by omega, rfl, by omega⟩, fun ⟨u, _, hu, hv⟩ ↦ by omega⟩
  have hdisj : Set.PairwiseDisjoint (Finset.range (s + 1) : Set ℕ)
      (fun u ↦ {ω | U' ω = u} ∩ {ω | V' ω = s - u}) := fun u _ v _ huv ↦
    Set.disjoint_left.mpr fun _ h1 h2 ↦ huv (h1.1.symm.trans h2.1)
  have hmeas_term : ∀ u ∈ Finset.range (s + 1),
      MeasurableSet ({ω | U' ω = u} ∩ {ω | V' ω = s - u}) := fun u _ ↦
    (hU.measurable_mk (measurableSet_singleton u)).inter
      (hV.measurable_mk (measurableSet_singleton (s - u)))
  rw [measureReal_congr (t := {ω | U' ω + V' ω = s})
      (by filter_upwards [hU'_ae, hV'_ae] with ω hu hv; simp only [hu, hv]),
    hset_eq, measureReal_biUnion_finset hdisj hmeas_term]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hm := congrArg ENNReal.toReal
    (indepFun_iff_measure_inter_preimage_eq_mul.mp hUV' {u} {s - u}
      (measurableSet_singleton u) (measurableSet_singleton (s - u)))
  simp only [ENNReal.toReal_mul] at hm
  change P.real ({ω | U' ω = u} ∩ {ω | V' ω = s - u}) =
    P.real {ω | U' ω = u} * P.real {ω | V' ω = s - u} at hm
  have hU_eq : P.real {ω | U' ω = u} = P.real {ω | U ω = u} :=
    measureReal_congr (hU'_ae.mono fun _ hu ↦ by simp only [Set.mem_ofPred_eq, hu])
  have hV_eq : P.real {ω | V' ω = s - u} = P.real {ω | V ω = s - u} :=
    measureReal_congr (hV'_ae.mono fun _ hv ↦ by simp only [Set.mem_ofPred_eq, hv])
  rw [hm, hU_eq, hV_eq]

/-- Exact exponential-tilting identity for sums of i.i.d. $\mathbb{N}$-valued random variables:
$\mathbb{P}(\sum_{i < m} X_i = s) = \frac{G_\eta(b)^m}{b^s}\,\mathbb{P}'(\sum_{i < m} Y_i = s)$. -/
theorem iidWalk_prob_eq_tilted {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} {η : Measure ℕ} [IsProbabilityMeasure η]
    (h0 : 0 < η.real {0}) {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1)
    {X : ℕ → Ω → ℕ} (hX_indep : iIndepFun X P) (hX_law : ∀ i, HasLaw (X i) η P)
    {Y : ℕ → Ω' → ℕ} (hY_indep : iIndepFun Y P')
    (hY_law : ∀ i, HasLaw (Y i) (natTiltedMeasure η b) P')
    (m s : ℕ) :
    P.real {ω | ∑ i ∈ Finset.range m, X i ω = s} =
      (natGenFun η b ^ m / b ^ s) * P'.real {ω | ∑ i ∈ Finset.range m, Y i ω = s} := by
  have : IsProbabilityMeasure P := (hX_law 0).isProbabilityMeasure
  have : IsProbabilityMeasure (natTiltedMeasure η b) :=
    isProbabilityMeasure_natTiltedMeasure η h0 hb0.le hb1
  have : IsProbabilityMeasure P' := (hY_law 0).isProbabilityMeasure
  have hG := natGenFun_pos η h0 hb0.le hb1
  induction m generalizing s with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, pow_zero]
    rcases eq_or_ne s 0 with rfl | hs
    · simp [probReal_univ]
    · have hemp1 : {ω : Ω | (0 : ℕ) = s} = ∅ := by ext; simp [Ne.symm hs]
      have hemp2 : {ω : Ω' | (0 : ℕ) = s} = ∅ := by ext; simp [Ne.symm hs]
      simp [hemp1, hemp2]
  | succ m ih =>
    have hX_sum_meas : AEMeasurable (∑ i ∈ Finset.range m, X i) P :=
      Finset.aemeasurable_sum (Finset.range m) fun i _ ↦ (hX_law i).aemeasurable
    have hY_sum_meas : AEMeasurable (∑ i ∈ Finset.range m, Y i) P' :=
      Finset.aemeasurable_sum (Finset.range m) fun i _ ↦ (hY_law i).aemeasurable
    have hX_split : P.real {ω | ∑ i ∈ Finset.range (m + 1), X i ω = s} =
        ∑ u ∈ Finset.range (s + 1),
          P.real {ω | ∑ i ∈ Finset.range m, X i ω = u} * P.real {ω | X m ω = s - u} := by
      have hind := hX_indep.indepFun_finsetSum_of_notMem₀ (fun i ↦ (hX_law i).aemeasurable)
        (Finset.notMem_range_self (n := m))
      rw [show {ω | ∑ i ∈ Finset.range (m + 1), X i ω = s} =
          {ω | (∑ i ∈ Finset.range m, X i) ω + X m ω = s} by ext ω; simp [Finset.sum_range_succ]]
      simpa [Finset.sum_apply] using indepFun_prob_add_eq hind hX_sum_meas (hX_law m).aemeasurable s
    have hY_split : P'.real {ω | ∑ i ∈ Finset.range (m + 1), Y i ω = s} =
        ∑ u ∈ Finset.range (s + 1),
          P'.real {ω | ∑ i ∈ Finset.range m, Y i ω = u} * P'.real {ω | Y m ω = s - u} := by
      have hind := hY_indep.indepFun_finsetSum_of_notMem₀ (fun i ↦ (hY_law i).aemeasurable)
        (Finset.notMem_range_self (n := m))
      rw [show {ω | ∑ i ∈ Finset.range (m + 1), Y i ω = s} =
          {ω | (∑ i ∈ Finset.range m, Y i) ω + Y m ω = s} by ext ω; simp [Finset.sum_range_succ]]
      simpa [Finset.sum_apply] using indepFun_prob_add_eq hind hY_sum_meas (hY_law m).aemeasurable s
    rw [hX_split, hY_split, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hu_le : u ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
    have hXm := (hX_law m).measureReal_eq (measurableSet_singleton (s - u))
    have hYm := (hY_law m).measureReal_eq (measurableSet_singleton (s - u))
    rw [show {x : ℕ | x = s - u} = {s - u} by ext; simp] at hXm hYm
    rw [ih u, hXm, hYm, natTiltedMeasure_real_singleton η h0 hb0.le hb1 (s - u), pow_succ,
      show b ^ s = b ^ u * b ^ (s - u) by rw [← pow_add, Nat.add_sub_of_le hu_le]]
    field_simp [hG.ne', hb0.ne']

private lemma tendsto_sublinear_ratio {k : ℕ → ℕ}
    (hk_sub : Tendsto (fun n ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hk_top : Tendsto k atTop atTop) :
    Tendsto (fun n ↦ (k n : ℝ) / ((n : ℝ) - (k n : ℝ))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n ↦ ((k n : ℝ) / (n : ℝ)) / (1 - (k n : ℝ) / (n : ℝ))) atTop
      (𝓝 (0 / (1 - 0))) := hk_sub.div (tendsto_const_nhds.sub hk_sub) (by norm_num)
  rw [sub_zero, zero_div] at h1; refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0, hk_top.eventually_ge_atTop 1,
    hk_sub.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n hn _ hlt
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hkn_lt : (k n : ℝ) < (n : ℝ) / 2 := by rw [div_lt_iff₀ hn_pos] at hlt; linarith
  field_simp [hn_pos.ne', (by linarith : (n : ℝ) - (k n : ℝ) ≠ 0)]

/-- Eventual existence of the saddlepoint $b_n \in (0, 1)$ solving
$m_\eta(b_n) = k_n / (n - k_n)$ in the sublinear regime $k_n \to \infty$, $k_n / n \to 0$. -/
theorem exists_eventually_saddlepoint (η : Measure ℕ) [IsProbabilityMeasure η]
    (h0 : 0 < η.real {0}) (h1 : 0 < η.real {1}) {k : ℕ → ℕ}
    (hk_sub : Tendsto (fun n ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hk_top : Tendsto k atTop atTop) :
    ∃ b : ℕ → ℝ, ∀ᶠ n in atTop,
      0 < b n ∧ b n < 1 ∧ natTiltLogDeriv η (b n) = (k n : ℝ) / ((n : ℝ) - (k n : ℝ)) := by
  have hmono := strictMonoOn_natTiltLogDeriv η h0 h1
  have hm_half_pos : 0 < natTiltLogDeriv η (1 / 2) := by
    rw [← natTiltLogDeriv_zero η]
    exact hmono ⟨le_rfl, zero_lt_one⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
  have hcont : ContinuousOn (natTiltLogDeriv η) (Set.Icc 0 (1 / 2)) := fun x hx ↦
    (hasDerivAt_natTiltLogDeriv η h0 hx.1 (by linarith [hx.2])).continuousAt.continuousWithinAt
  have hev : ∀ᶠ n in atTop,
      ∃ x : ℝ, 0 < x ∧ x < 1 ∧ natTiltLogDeriv η x = (k n : ℝ) / ((n : ℝ) - (k n : ℝ)) := by
    filter_upwards [eventually_gt_atTop 0, hk_top.eventually_ge_atTop 1,
      hk_sub.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      (tendsto_sublinear_ratio hk_sub hk_top).eventually (gt_mem_nhds hm_half_pos)] with
      n hn hk1 hlt htop
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hk_pos : (0 : ℝ) < k n := Nat.cast_pos.mpr (by omega)
    have hkn_lt : (k n : ℝ) < (n : ℝ) / 2 := by rw [div_lt_iff₀ hn_pos] at hlt; linarith
    obtain ⟨x, hx_Icc, hx_eq⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2) hcont
      (by rw [natTiltLogDeriv_zero]; exact ⟨(div_pos hk_pos (by linarith)).le, htop.le⟩)
    have hx0 : x ≠ 0 := by
      rintro rfl; rw [natTiltLogDeriv_zero] at hx_eq
      linarith [div_pos hk_pos (by linarith : 0 < (n : ℝ) - (k n : ℝ))]
    exact ⟨x, lt_of_le_of_ne hx_Icc.1 (Ne.symm hx0), by linarith [hx_Icc.2], hx_eq⟩
  classical
  refine ⟨fun n ↦ if h : ∃ x : ℝ, 0 < x ∧ x < 1 ∧
      natTiltLogDeriv η x = (k n : ℝ) / ((n : ℝ) - (k n : ℝ)) then h.choose else 0, ?_⟩
  filter_upwards [hev] with n hn
  have h : ∃ x : ℝ, 0 < x ∧ x < 1 ∧
      natTiltLogDeriv η x = (k n : ℝ) / ((n : ℝ) - (k n : ℝ)) := hn
  simp only [h, ↓reduceDIte]; exact h.choose_spec

/-- Convergence $b_n \to 0$ for any saddlepoint sequence solving $m_\eta(b_n) = k_n / (n - k_n)$
in the sublinear regime. -/
theorem tendsto_saddlepoint_zero (η : Measure ℕ) [IsProbabilityMeasure η]
    (h0 : 0 < η.real {0}) (h1 : 0 < η.real {1}) {k : ℕ → ℕ}
    (hk_sub : Tendsto (fun n ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hk_top : Tendsto k atTop atTop) {b : ℕ → ℝ}
    (hb : ∀ᶠ n in atTop,
      0 < b n ∧ b n < 1 ∧ natTiltLogDeriv η (b n) = (k n : ℝ) / ((n : ℝ) - (k n : ℝ))) :
    Tendsto b atTop (𝓝 0) := by
  have hmono := strictMonoOn_natTiltLogDeriv η h0 h1
  rw [Metric.tendsto_atTop]; intro ε hε
  set δ := min ε (1 / 2)
  have hδ_pos : 0 < δ := lt_min hε (by norm_num)
  have hδ_lt1 : δ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hmδ_pos : 0 < natTiltLogDeriv η δ := by
    rw [← natTiltLogDeriv_zero η]; exact hmono ⟨le_rfl, zero_lt_one⟩ ⟨hδ_pos.le, hδ_lt1⟩ hδ_pos
  refine Filter.eventually_atTop.mp ?_
  filter_upwards [hb, (tendsto_sublinear_ratio hk_sub hk_top).eventually (gt_mem_nhds hmδ_pos)] with
    n ⟨hb0, hb1, hbeq⟩ hlt
  have hb_lt_δ := (hmono.lt_iff_lt ⟨hb0.le, hb1⟩ ⟨hδ_pos.le, hδ_lt1⟩).mp (hbeq.symm ▸ hlt)
  rw [Real.dist_eq, sub_zero, abs_of_pos hb0]; exact lt_of_lt_of_le hb_lt_δ (min_le_left _ _)

/-- First-order saddlepoint asymptotics: any sequence $b_n \in (0, 1)$ solving
$m_\eta(b_n) = k_n / (n - k_n)$ satisfies
$b_n / \bigl((k_n / n)(\eta(\{0\}) / \eta(\{1\}))\bigr) \to 1$. -/
theorem tendsto_saddlepoint_div (η : Measure ℕ) [IsProbabilityMeasure η]
    (h0 : 0 < η.real {0}) (h1 : 0 < η.real {1}) {k : ℕ → ℕ}
    (hk_sub : Tendsto (fun n ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hk_top : Tendsto k atTop atTop) {b : ℕ → ℝ}
    (hb : ∀ᶠ n in atTop,
      0 < b n ∧ b n < 1 ∧ natTiltLogDeriv η (b n) = (k n : ℝ) / ((n : ℝ) - (k n : ℝ))) :
    Tendsto (fun n ↦ b n / (((k n : ℝ) / (n : ℝ)) * (η.real {0} / η.real {1}))) atTop (𝓝 1) := by
  have hb_zero := tendsto_saddlepoint_zero η h0 h1 hk_sub hk_top hb
  have hderiv0 := hasDerivAt_natTiltLogDeriv_zero η h0
  rw [hasDerivAt_iff_tendsto_slope] at hderiv0
  have hb_nhds : Tendsto b atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hb_zero, hb.mono fun _ ⟨hb0, _, _⟩ ↦ hb0.ne'⟩
  have hslope : Tendsto (fun n ↦ natTiltLogDeriv η (b n) / b n) atTop
      (𝓝 (η.real {1} / η.real {0})) := by
    refine (hderiv0.comp hb_nhds).congr' ?_
    filter_upwards [hb] with n _; simp [slope_def_field]
  have hinv_slope : Tendsto (fun n ↦ b n / natTiltLogDeriv η (b n)) atTop
      (𝓝 (η.real {0} / η.real {1})) := by
    have hinv := hslope.inv₀ (div_pos h1 h0).ne'; rw [inv_div] at hinv
    refine hinv.congr' ?_; filter_upwards [hb] with n _; rw [inv_div]
  have hkn_ratio : Tendsto (fun n ↦ ((k n : ℝ) / ((n : ℝ) - (k n : ℝ))) / ((k n : ℝ) / (n : ℝ)))
      atTop (𝓝 1) := by
    have h1 : Tendsto (fun n ↦ (1 - (k n : ℝ) / (n : ℝ))⁻¹) atTop (𝓝 ((1 - 0)⁻¹)) :=
      (tendsto_const_nhds.sub hk_sub).inv₀ (by norm_num)
    rw [sub_zero, inv_one] at h1; refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0, hk_top.eventually_ge_atTop 1,
      hk_sub.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n hn hk1 hlt
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hk_pos : (0 : ℝ) < k n := Nat.cast_pos.mpr (by omega)
    have hkn_lt : (k n : ℝ) < (n : ℝ) / 2 := by rw [div_lt_iff₀ hn_pos] at hlt; linarith
    field_simp [hn_pos.ne', hk_pos.ne', (by linarith : (n : ℝ) - (k n : ℝ) ≠ 0)]
  have hprod := (hinv_slope.mul hkn_ratio).div_const (η.real {0} / η.real {1})
  rw [mul_one, div_self (div_pos h0 h1).ne'] at hprod; refine hprod.congr' ?_
  filter_upwards [hb, eventually_gt_atTop 0, hk_top.eventually_ge_atTop 1,
    hk_sub.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n ⟨_, _, hbeq⟩ hn hk1 hlt
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hk_pos : (0 : ℝ) < k n := Nat.cast_pos.mpr (by omega)
  have hkn_lt : (k n : ℝ) < (n : ℝ) / 2 := by rw [div_lt_iff₀ hn_pos] at hlt; linarith
  rw [hbeq]; field_simp [hn_pos.ne', hk_pos.ne', (by linarith : (n : ℝ) - (k n : ℝ) ≠ 0),
    h0.ne', h1.ne']

end ExponentialTilting

end ProbabilityTheory
