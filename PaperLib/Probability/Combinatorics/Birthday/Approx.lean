module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TauCeti.Probability.UniformSampling
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Poisson Approximation, Scaling Limits, and Thresholds for Birthday Collisions

Quantitative exponential and Poisson approximations, asymptotic scaling limits, and sharp
square-root versus linear thresholds for uniform sampling with replacement and birthday collisions.

For $n$ independent uniform draws from a finite set of size $N \ge 1$, the non-collision
probability is $N^{\underline{n}} / N^n = \prod_{k=0}^{n-1} (1 - k / N)$. We establish:

- the exact product representation `descFactorial_div_pow_eq_prod_one_sub` (valid for all $n$,
  including $n > N$),
- one-sided exponential and Poisson bounds on both descending factorials and
  `ProbabilityTheory.uniformOn (Set.univ : Set (ι → κ))`,
- the quantitative logarithmic lower bound `neg_sub_sq_le_log_one_sub` and the explicit
  $O(n^3 / N^2)$ Poisson approximation error bound `abs_birthdayCollision_sub_poisson_le`,
- the asymptotic Poisson scaling limit $n / \sqrt{N} \to c \implies N^{\underline{n}} / N^n \to
  e^{-c^2 / 2}$,
- the continuous Poisson threshold `birthdayPoissonThreshold`, numerical bounds on
  $\sqrt{2 \log 2}$, and the rigorous two-sided $\Theta(\sqrt{N})$ birthday collision threshold
  contrasted with the linear $\Theta(N)$ fixed-target matching threshold,
- concrete nontrivial threshold witnesses at $N = 4$.

## Main declarations

- `PaperLib.ProbabilityTheory.descFactorial_div_pow_eq_prod_one_sub`,
  `PaperLib.ProbabilityTheory.descFactorial_div_pow_le_exp`,
  `PaperLib.ProbabilityTheory.one_sub_exp_le_one_sub_descFactorial_div_pow`,
  `PaperLib.ProbabilityTheory.uniformOn_injective_toReal_le_exp`,
  `PaperLib.ProbabilityTheory.one_sub_exp_le_uniformOn_not_injective_toReal`,
  `PaperLib.ProbabilityTheory.uniformOn_not_injective_toReal_le_choose_two_div`:
  exact product formula and one-sided exponential and union bounds.
- `PaperLib.ProbabilityTheory.neg_sub_sq_le_log_one_sub`,
  `PaperLib.ProbabilityTheory.exp_le_descFactorial_div_pow`,
  `PaperLib.ProbabilityTheory.abs_birthdayCollision_sub_poisson_le`,
  `PaperLib.ProbabilityTheory.abs_uniformOn_not_injective_toReal_sub_poisson_le`:
  quantitative lower bound and explicit $n^3 / (3 N^2)$ Poisson approximation error bound.
- `PaperLib.ProbabilityTheory.tendsto_descFactorial_div_pow_poisson`,
  `PaperLib.ProbabilityTheory.tendsto_birthdayCollision_poisson`:
  asymptotic Poisson scaling limits in the $n / \sqrt{N} \to c$ regime.
- `PaperLib.ProbabilityTheory.birthdayPoissonThreshold`,
  `PaperLib.ProbabilityTheory.birthdayPoissonThreshold_def`,
  `PaperLib.ProbabilityTheory.one_le_birthdayPoissonThreshold`,
  `PaperLib.ProbabilityTheory.birthdayPoissonThreshold_nonneg`,
  `PaperLib.ProbabilityTheory.one_sub_exp_birthdayPoissonThreshold_eq`,
  `PaperLib.ProbabilityTheory.birthdayPoissonThreshold_half_eq`,
  `PaperLib.ProbabilityTheory.birthdayPoissonThreshold_half_bounds`,
  `PaperLib.ProbabilityTheory.sqrt_two_mul_log_two_bounds`,
  `PaperLib.ProbabilityTheory.half_le_birthdayCollision_of_threshold`,
  `PaperLib.ProbabilityTheory.half_le_birthdayCollision_of_ge_sqrt`,
  `PaperLib.ProbabilityTheory.half_le_uniformOn_not_injective_toReal_of_threshold`,
  `PaperLib.ProbabilityTheory.half_le_uniformOn_not_injective_toReal_of_ge_sqrt`,
  `PaperLib.ProbabilityTheory.birthdayCollision_lt_half_of_le_sqrt`,
  `PaperLib.ProbabilityTheory.uniformOn_not_injective_toReal_lt_half_of_le_sqrt`,
  `PaperLib.ProbabilityTheory.fixedTargetNoMatch_le_exp`,
  `PaperLib.ProbabilityTheory.half_le_fixedTargetMatch_of_ge_mul_log_two`,
  `PaperLib.ProbabilityTheory.fixedTargetMatch_lt_half_of_lt_half_mul`:
  Poisson threshold inversion, $\Theta(\sqrt{N})$ collision threshold, and $\Theta(N)$ fixed-target
  threshold.

## References

* Chijul B. Tripathy, *The Strong Birthday Problem Revisited*, arXiv:2510.26056 (2026) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Topology ProbabilityTheory
open scoped ENNReal

namespace PaperLib.ProbabilityTheory

/-! ### Auxiliary summation and uniform-measure helpers -/

private lemma sum_range_cast_real (n : ℕ) :
    ∑ k ∈ Finset.range n, (k : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private lemma sum_range_sq_cast_real (n : ℕ) :
    ∑ k ∈ Finset.range n, (k : ℝ) ^ 2 =
      (n : ℝ) * ((n : ℝ) - 1) * (2 * (n : ℝ) - 1) / 6 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private lemma sum_range_sq_cast_real_le (n : ℕ) :
    ∑ k ∈ Finset.range n, (k : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 / 3 := by
  rw [sum_range_sq_cast_real]
  cases n with
  | zero => norm_num
  | succ m =>
    have hm : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
    have hdiff :
        ((m + 1 : ℕ) : ℝ) ^ 3 / 3 -
          ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) - 1) *
            (2 * ((m + 1 : ℕ) : ℝ) - 1) / 6 =
          ((m + 1 : ℕ) : ℝ) * (3 * ((m + 1 : ℕ) : ℝ) - 1) / 6 := by ring
    linarith [show (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * (3 * ((m + 1 : ℕ) : ℝ) - 1) / 6 by nlinarith]

private lemma descFactorial_le_pow (N n : ℕ) : N.descFactorial n ≤ N ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.descFactorial_succ, pow_succ']
    exact Nat.mul_le_mul (Nat.sub_le N n) ih

private lemma uniformOn_injective_toReal_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    [MeasurableSpace κ] [MeasurableSingletonClass κ] :
    (uniformOn (Set.univ : Set (ι → κ)) {f | Function.Injective f}).toReal =
      ((Fintype.card κ).descFactorial (Fintype.card ι) : ℝ) /
        (Fintype.card κ : ℝ) ^ Fintype.card ι := by
  rw [TauCeti.Probability.uniformOn_injective_apply_eq, ENNReal.toReal_div,
    ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_natCast]

private lemma uniformOn_not_injective_toReal_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    [MeasurableSpace κ] [MeasurableSingletonClass κ] [Nonempty κ] :
    (uniformOn (Set.univ : Set (ι → κ)) {f | ¬ Function.Injective f}).toReal =
      1 - ((Fintype.card κ).descFactorial (Fintype.card ι) : ℝ) /
        (Fintype.card κ : ℝ) ^ Fintype.card ι := by
  let _ : IsProbabilityMeasure (uniformOn (Set.univ : Set (ι → κ))) :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  have hle :
      ((Fintype.card κ).descFactorial (Fintype.card ι) : ℝ≥0∞) /
          (Fintype.card κ : ℝ≥0∞) ^ Fintype.card ι ≤ 1 := by
    rw [← TauCeti.Probability.uniformOn_injective_apply_eq (ι := ι) (κ := κ)]
    exact prob_le_one
  rw [TauCeti.Probability.uniformOn_not_injective_apply_eq,
    ENNReal.toReal_sub_of_le hle ENNReal.one_ne_top, ENNReal.toReal_one, ENNReal.toReal_div,
    ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_natCast]

/-! ### Product identity and one-sided exponential and Poisson bounds -/

/-- Exact product representation of the normalized descending factorial: for any `n : ℕ` and
positive `N : ℕ` (including `n > N`, where both sides vanish),
`N.descFactorial n / N ^ n = ∏ k ∈ Finset.range n, (1 - k / N)`. -/
theorem descFactorial_div_pow_eq_prod_one_sub (n : ℕ) {N : ℕ} (hN : 0 < N) :
    (N.descFactorial n : ℝ) / (N : ℝ) ^ n =
      ∏ k ∈ Finset.range n, (1 - (k : ℝ) / (N : ℝ)) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  by_cases hle : n ≤ N
  · induction n with
    | zero => simp
    | succ k ih =>
      have hk : k ≤ N := Nat.le_of_succ_le hle
      rw [Finset.prod_range_succ, ← ih hk, Nat.descFactorial_succ, Nat.cast_mul,
        Nat.cast_sub hk, pow_succ]
      field_simp [hN0]
  · have hlt : N < n := Nat.lt_of_not_ge hle
    rw [Nat.descFactorial_of_lt hlt, Nat.cast_zero, zero_div]
    symm
    exact Finset.prod_eq_zero (Finset.mem_range.mpr hlt) (by rw [div_self hN0, sub_self])

/-- One-sided exponential upper bound on the normalized descending factorial: for any `n : ℕ` and
positive `N : ℕ`, `N.descFactorial n / N ^ n ≤ exp (-(n * (n - 1)) / (2 * N))`. -/
theorem descFactorial_div_pow_le_exp (n : ℕ) {N : ℕ} (hN : 0 < N) :
    (N.descFactorial n : ℝ) / (N : ℝ) ^ n ≤
      Real.exp (-((n : ℝ) * ((n : ℝ) - 1)) / (2 * (N : ℝ))) := by
  by_cases hle : n ≤ N
  · have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    rw [descFactorial_div_pow_eq_prod_one_sub n hN]
    calc
      ∏ k ∈ Finset.range n, (1 - (k : ℝ) / (N : ℝ))
          ≤ ∏ k ∈ Finset.range n, Real.exp (-((k : ℝ) / (N : ℝ))) := by
        apply Finset.prod_le_prod₀
        · intro k hk
          have hkN : (k : ℝ) ≤ (N : ℝ) := by
            exact_mod_cast le_trans (Nat.le_of_lt (Finset.mem_range.mp hk)) hle
          rw [sub_nonneg, div_le_one hNpos]
          exact hkN
        · intro k _
          linarith [Real.add_one_le_exp (-((k : ℝ) / (N : ℝ)))]
      _ = Real.exp (∑ k ∈ Finset.range n, -((k : ℝ) / (N : ℝ))) := by
        rw [Real.exp_sum]
      _ = Real.exp (-((n : ℝ) * ((n : ℝ) - 1)) / (2 * (N : ℝ))) := by
        congr 1
        simp only [Finset.sum_neg_distrib, div_eq_mul_inv, ← Finset.sum_mul, sum_range_cast_real]
        ring
  · have hlt : N < n := Nat.lt_of_not_ge hle
    rw [Nat.descFactorial_of_lt hlt, Nat.cast_zero, zero_div]
    exact (Real.exp_pos _).le

/-- One-sided Poisson lower bound on the birthday collision probability: for any `n : ℕ` and
positive `N : ℕ`, `1 - exp (-(n * (n - 1)) / (2 * N)) ≤ 1 - N.descFactorial n / N ^ n`. -/
theorem one_sub_exp_le_one_sub_descFactorial_div_pow (n : ℕ) {N : ℕ} (hN : 0 < N) :
    1 - Real.exp (-((n : ℝ) * ((n : ℝ) - 1)) / (2 * (N : ℝ))) ≤
      1 - (N.descFactorial n : ℝ) / (N : ℝ) ^ n :=
  sub_le_sub_left (descFactorial_div_pow_le_exp n hN) 1

/-- Algebraic union upper bound on the birthday collision probability: for any `n : ℕ` and
positive `N : ℕ`, `1 - N.descFactorial n / N ^ n ≤ n * (n - 1) / (2 * N)`. -/
private lemma one_sub_descFactorial_div_pow_le_mul_pred_div (n : ℕ) {N : ℕ} (hN : 0 < N) :
    1 - (N.descFactorial n : ℝ) / (N : ℝ) ^ n ≤
      (n : ℝ) * ((n : ℝ) - 1) / (2 * (N : ℝ)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hN0 : (N : ℝ) ≠ 0 := hNpos.ne'
  induction n with
  | zero => simp
  | succ k ih =>
    by_cases hk : k < N
    · have hkN : k ≤ N := hk.le
      have hP_le : (N.descFactorial k : ℝ) / (N : ℝ) ^ k ≤ 1 := by
        rw [div_le_one (pow_pos hNpos k)]
        exact_mod_cast descFactorial_le_pow N k
      have hstep :
          (N.descFactorial (k + 1) : ℝ) / (N : ℝ) ^ (k + 1) =
            (1 - (k : ℝ) / (N : ℝ)) * ((N.descFactorial k : ℝ) / (N : ℝ) ^ k) := by
        rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub hkN, pow_succ]
        field_simp [hN0]
      have h1 :
          1 - (N.descFactorial (k + 1) : ℝ) / (N : ℝ) ^ (k + 1) =
            (1 - (N.descFactorial k : ℝ) / (N : ℝ) ^ k) +
              (k : ℝ) / (N : ℝ) * ((N.descFactorial k : ℝ) / (N : ℝ) ^ k) := by
        rw [hstep]
        ring
      have h2 :
          (k : ℝ) / (N : ℝ) * ((N.descFactorial k : ℝ) / (N : ℝ) ^ k) ≤ (k : ℝ) / (N : ℝ) :=
        mul_le_of_le_one_right (div_nonneg (Nat.cast_nonneg k) hNpos.le) hP_le
      have h3 :
          (k : ℝ) * ((k : ℝ) - 1) / (2 * (N : ℝ)) + (k : ℝ) / (N : ℝ) =
            ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - 1) / (2 * (N : ℝ)) := by
        push_cast
        field_simp [hN0]
        ring
      linarith
    · have hNk : N ≤ k := Nat.le_of_not_lt hk
      rw [Nat.descFactorial_of_lt (Nat.lt_succ_of_le hNk), Nat.cast_zero, zero_div, sub_zero,
        le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (N : ℝ)), one_mul]
      have h2 : (2 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
        have : 2 ≤ k + 1 := by omega
        exact_mod_cast this
      have hk_ge : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hNk
      have hsub : (((k + 1 : ℕ) : ℝ) - 1) = (k : ℝ) := by push_cast; ring
      rw [hsub]
      nlinarith

section UniformMeasure

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  [MeasurableSpace κ] [MeasurableSingletonClass κ] [Nonempty κ]

/-- Exponential upper bound on the real-valued probability that a uniform random map `ι → κ` is
injective. -/
theorem uniformOn_injective_toReal_le_exp :
    (uniformOn (Set.univ : Set (ι → κ)) {f | Function.Injective f}).toReal ≤
      Real.exp (-((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1)) /
        (2 * (Fintype.card κ : ℝ))) := by
  rw [uniformOn_injective_toReal_eq]
  exact descFactorial_div_pow_le_exp (Fintype.card ι) Fintype.card_pos

/-- One-sided Poisson lower bound on the real-valued collision probability of a uniform random
map `ι → κ`. -/
theorem one_sub_exp_le_uniformOn_not_injective_toReal :
    1 - Real.exp (-((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1)) /
        (2 * (Fintype.card κ : ℝ))) ≤
      (uniformOn (Set.univ : Set (ι → κ)) {f | ¬ Function.Injective f}).toReal := by
  rw [uniformOn_not_injective_toReal_eq]
  exact one_sub_exp_le_one_sub_descFactorial_div_pow (Fintype.card ι) Fintype.card_pos

/-- Real-valued union upper bound on the collision probability of a uniform random map `ι → κ`,
converting `TauCeti.Probability.uniformOn_not_injective_le` to `ℝ`. -/
theorem uniformOn_not_injective_toReal_le_choose_two_div :
    (uniformOn (Set.univ : Set (ι → κ)) {f | ¬ Function.Injective f}).toReal ≤
      ((Fintype.card ι).choose 2 : ℝ) / (Fintype.card κ : ℝ) := by
  have hne : ((Fintype.card ι).choose 2 : ℝ≥0∞) / (Fintype.card κ : ℝ≥0∞) ≠ ⊤ :=
    ENNReal.div_ne_top (ENNReal.natCast_ne_top _)
      (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')
  calc
    (uniformOn (Set.univ : Set (ι → κ)) {f | ¬ Function.Injective f}).toReal
        ≤ (((Fintype.card ι).choose 2 : ℝ≥0∞) / (Fintype.card κ : ℝ≥0∞)).toReal :=
      ENNReal.toReal_mono hne TauCeti.Probability.uniformOn_not_injective_le
    _ = ((Fintype.card ι).choose 2 : ℝ) / (Fintype.card κ : ℝ) := by
      rw [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]

end UniformMeasure

/-! ### Quantitative lower bound and explicit Poisson error bound -/

/-- Elementary quadratic lower bound on `Real.log (1 - x)` for `x ∈ [0, 1 / 2]`:
`-x - x ^ 2 ≤ Real.log (1 - x)`. -/
theorem neg_sub_sq_le_log_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    -x - x ^ 2 ≤ Real.log (1 - x) := by
  let g : ℝ → ℝ := fun t ↦ Real.log (1 - t) + t + t ^ 2
  have hcont : ContinuousOn g (Set.Icc 0 (1 / 2)) := by
    have hlog : ContinuousOn (fun t : ℝ ↦ Real.log (1 - t)) (Set.Icc 0 (1 / 2)) :=
      (continuousOn_const.sub continuousOn_id).log fun t ht ↦ by
        change 1 - t ≠ 0
        linarith [ht.2]
    exact (hlog.add continuousOn_id).add (continuousOn_id.pow 2)
  have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 2),
      HasDerivAt g (-1 / (1 - t) + 1 + 2 * t) t := by
    intro t ht
    have h1t : 1 - t ≠ 0 := by linarith [ht.2]
    have hsub : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t :=
      (hasDerivAt_id t).const_sub 1
    have hlog : HasDerivAt (fun s : ℝ ↦ Real.log (1 - s)) (-1 / (1 - t)) t := by
      simpa [div_eq_mul_inv] using hsub.log h1t
    have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
      simpa using hasDerivAt_pow 2 t
    exact (hlog.add (hasDerivAt_id t)).add hsq
  have hmono : MonotoneOn g (Set.Icc 0 (1 / 2)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2)) hcont
    · rw [interior_Icc]
      intro t ht
      exact (hderiv t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      rw [(hderiv t ht).deriv]
      have h1t : 0 < 1 - t := by linarith [ht.2]
      have hrew : -1 / (1 - t) + 1 + 2 * t = t * (1 - 2 * t) / (1 - t) := by
        field_simp [h1t.ne']
        ring
      rw [hrew]
      exact div_nonneg (mul_nonneg ht.1.le (by linarith [ht.2])) h1t.le
  have hg0 : g 0 ≤ g x := hmono ⟨le_rfl, by norm_num⟩ ⟨hx0, hx1⟩ hx0
  simp only [g, sub_zero, Real.log_one, add_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow] at hg0
  linarith

/-- Quantitative exponential lower bound on the normalized descending factorial when
`2 * (n - 1) ≤ N` and `0 < N`:
`exp (-(n * (n - 1)) / (2 * N) - n ^ 3 / (3 * N ^ 2)) ≤ N.descFactorial n / N ^ n`. -/
theorem exp_le_descFactorial_div_pow {n N : ℕ} (hN : 0 < N) (hn : 2 * (n - 1) ≤ N) :
    Real.exp (-((n : ℝ) * ((n : ℝ) - 1)) / (2 * (N : ℝ)) -
        (n : ℝ) ^ 3 / (3 * (N : ℝ) ^ 2)) ≤
      (N.descFactorial n : ℝ) / (N : ℝ) ^ n := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [descFactorial_div_pow_eq_prod_one_sub n hN]
  have hsum_le :
      -((n : ℝ) * ((n : ℝ) - 1)) / (2 * (N : ℝ)) - (n : ℝ) ^ 3 / (3 * (N : ℝ) ^ 2) ≤
        ∑ k ∈ Finset.range n, (-((k : ℝ) / (N : ℝ)) - ((k : ℝ) / (N : ℝ)) ^ 2) := by
    have hrew :
        ∑ k ∈ Finset.range n, (-((k : ℝ) / (N : ℝ)) - ((k : ℝ) / (N : ℝ)) ^ 2) =
          -((n : ℝ) * ((n : ℝ) - 1)) / (2 * (N : ℝ)) -
            (∑ k ∈ Finset.range n, (k : ℝ) ^ 2) / (N : ℝ) ^ 2 := by
      simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib, div_eq_mul_inv, mul_pow,
        ← Finset.sum_mul, sum_range_cast_real]
      ring
    rw [hrew]
    have hsq :
        (∑ k ∈ Finset.range n, (k : ℝ) ^ 2) / (N : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 / (3 * (N : ℝ) ^ 2) := by
      calc
        (∑ k ∈ Finset.range n, (k : ℝ) ^ 2) / (N : ℝ) ^ 2
            ≤ ((n : ℝ) ^ 3 / 3) / (N : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right (sum_range_sq_cast_real_le n) (sq_nonneg _)
        _ = (n : ℝ) ^ 3 / (3 * (N : ℝ) ^ 2) := by ring
    linarith
  calc
    Real.exp (-((n : ℝ) * ((n : ℝ) - 1)) / (2 * (N : ℝ)) - (n : ℝ) ^ 3 / (3 * (N : ℝ) ^ 2))
        ≤ Real.exp (∑ k ∈ Finset.range n, (-((k : ℝ) / (N : ℝ)) - ((k : ℝ) / (N : ℝ)) ^ 2)) :=
      Real.exp_le_exp.mpr hsum_le
    _ = ∏ k ∈ Finset.range n, Real.exp (-((k : ℝ) / (N : ℝ)) - ((k : ℝ) / (N : ℝ)) ^ 2) := by
      rw [Real.exp_sum]
    _ ≤ ∏ k ∈ Finset.range n, (1 - (k : ℝ) / (N : ℝ)) := by
      apply Finset.prod_le_prod₀
      · intro k _
        exact (Real.exp_pos _).le
      · intro k hk
        have hk_le : 2 * k ≤ N := by
          have : k ≤ n - 1 := Nat.le_sub_one_of_lt (Finset.mem_range.mp hk)
          omega
        have hx0 : 0 ≤ (k : ℝ) / (N : ℝ) := div_nonneg (Nat.cast_nonneg k) hNpos.le
        have hx1 : (k : ℝ) / (N : ℝ) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ hNpos (by norm_num : (0 : ℝ) < 2)]
          have : (2 * k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hk_le
          linarith
        have hpos : 0 < 1 - (k : ℝ) / (N : ℝ) := by linarith
        calc
          Real.exp (-((k : ℝ) / (N : ℝ)) - ((k : ℝ) / (N : ℝ)) ^ 2)
              ≤ Real.exp (Real.log (1 - (k : ℝ) / (N : ℝ))) :=
            Real.exp_le_exp.mpr (neg_sub_sq_le_log_one_sub hx0 hx1)
          _ = 1 - (k : ℝ) / (N : ℝ) := Real.exp_log hpos

/-- Explicit quantitative error bound for the Poisson approximation to the birthday collision
probability: when `0 < N` and `2 * (n - 1) ≤ N`,
`|(1 - N.descFactorial n / N ^ n) - (1 - exp (-(n * (n - 1)) / (2 * N)))| ≤ n ^ 3 / (3 * N ^ 2)`.
-/
theorem abs_birthdayCollision_sub_poisson_le {n N : ℕ} (hN : 0 < N) (hn : 2 * (n - 1) ≤ N) :
    |(1 - (N.descFactorial n : ℝ) / (N : ℝ) ^ n) -
        (1 - Real.exp (-((n : ℝ) * ((n : ℝ) - 1)) / (2 * (N : ℝ))))| ≤
      (n : ℝ) ^ 3 / (3 * (N : ℝ) ^ 2) := by
  set A : ℝ := -((n : ℝ) * ((n : ℝ) - 1)) / (2 * (N : ℝ))
  set E : ℝ := (n : ℝ) ^ 3 / (3 * (N : ℝ) ^ 2)
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hA_nonpos : A ≤ 0 := by
    have hprod : 0 ≤ (n : ℝ) * ((n : ℝ) - 1) := by
      cases n with
      | zero => simp
      | succ m =>
        have : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
        nlinarith
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hprod) (by positivity)
  have hE_nonneg : 0 ≤ E := by positivity
  have hupper : (N.descFactorial n : ℝ) / (N : ℝ) ^ n ≤ Real.exp A :=
    descFactorial_div_pow_le_exp n hN
  have hlower : Real.exp (A - E) ≤ (N.descFactorial n : ℝ) / (N : ℝ) ^ n :=
    exp_le_descFactorial_div_pow hN hn
  have hrew :
      (1 - (N.descFactorial n : ℝ) / (N : ℝ) ^ n) - (1 - Real.exp A) =
        Real.exp A - (N.descFactorial n : ℝ) / (N : ℝ) ^ n := by ring
  rw [hrew, abs_of_nonneg (sub_nonneg.mpr hupper)]
  have hexpA_le : Real.exp A ≤ 1 := Real.exp_le_one_iff.mpr hA_nonpos
  have h1sub : 1 - Real.exp (-E) ≤ E := by linarith [Real.add_one_le_exp (-E)]
  have h1sub_nonneg : 0 ≤ 1 - Real.exp (-E) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hE_nonneg))
  calc
    Real.exp A - (N.descFactorial n : ℝ) / (N : ℝ) ^ n
        ≤ Real.exp A - Real.exp (A - E) := sub_le_sub_left hlower _
    _ = Real.exp A * (1 - Real.exp (-E)) := by
      rw [show A - E = A + (-E) by ring, Real.exp_add]
      ring
    _ ≤ 1 * E := mul_le_mul hexpA_le h1sub h1sub_nonneg zero_le_one
    _ = E := one_mul E

/-- Measure-level Poisson approximation error bound for uniform random maps `ι → κ` when
`2 * (Fintype.card ι - 1) ≤ Fintype.card κ`. -/
theorem abs_uniformOn_not_injective_toReal_sub_poisson_le {ι κ : Type*}
    [Fintype ι] [Fintype κ] [MeasurableSpace κ] [MeasurableSingletonClass κ] [Nonempty κ]
    (hcard : 2 * (Fintype.card ι - 1) ≤ Fintype.card κ) :
    |(uniformOn (Set.univ : Set (ι → κ)) {f | ¬ Function.Injective f}).toReal -
        (1 - Real.exp (-((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1)) /
          (2 * (Fintype.card κ : ℝ))))| ≤
      (Fintype.card ι : ℝ) ^ 3 / (3 * (Fintype.card κ : ℝ) ^ 2) := by
  rw [uniformOn_not_injective_toReal_eq]
  exact abs_birthdayCollision_sub_poisson_le Fintype.card_pos hcard

/-! ### Asymptotic Poisson scaling limit -/

/-- Asymptotic Poisson scaling limit for the birthday non-collision probability: if `N m → ∞` and
`n m / √(N m) → c`, then `(N m).descFactorial (n m) / (N m) ^ (n m) → exp (-(c ^ 2 / 2))`. -/
theorem tendsto_descFactorial_div_pow_poisson {N n : ℕ → ℕ} {c : ℝ}
    (hN : Tendsto (fun m ↦ (N m : ℝ)) atTop atTop)
    (hn : Tendsto (fun m ↦ (n m : ℝ) / Real.sqrt (N m)) atTop (nhds c)) :
    Tendsto (fun m ↦ ((N m).descFactorial (n m) : ℝ) / (N m : ℝ) ^ (n m))
      atTop (nhds (Real.exp (-(c ^ 2 / 2)))) := by
  have hsqrt : Tendsto (fun m ↦ Real.sqrt (N m)) atTop atTop :=
    Filter.tendsto_atTop.mpr fun b ↦ by
      filter_upwards [Filter.tendsto_atTop.mp hN (max b 0 ^ 2)] with m hm
      calc
        b ≤ max b 0 := le_max_left b 0
        _ = Real.sqrt (max b 0 ^ 2) := (Real.sqrt_sq (le_max_right b 0)).symm
        _ ≤ Real.sqrt (N m) := Real.sqrt_le_sqrt hm
  have hinv_sqrt : Tendsto (fun m ↦ (Real.sqrt (N m))⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hsqrt
  have hratio : Tendsto (fun m ↦ (n m : ℝ) / (N m : ℝ)) atTop (nhds 0) := by
    have hmul : Tendsto (fun m ↦ ((n m : ℝ) / Real.sqrt (N m)) * (Real.sqrt (N m))⁻¹)
        atTop (nhds (c * 0)) := hn.mul hinv_sqrt
    rw [mul_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [Filter.tendsto_atTop.mp hN 1] with m hm
    have hpos : (0 : ℝ) < (N m : ℝ) := by linarith
    rw [div_eq_mul_inv, mul_assoc, ← mul_inv, Real.mul_self_sqrt hpos.le, ← div_eq_mul_inv]
  have hexp_arg :
      Tendsto (fun m ↦ -((n m : ℝ) * ((n m : ℝ) - 1)) / (2 * (N m : ℝ)))
        atTop (nhds (-(c ^ 2 / 2))) := by
    have hlim :
        Tendsto (fun m ↦ -(((n m : ℝ) / Real.sqrt (N m)) ^ 2 / 2 -
            ((n m : ℝ) / (N m : ℝ)) / 2))
          atTop (nhds (-(c ^ 2 / 2 - 0 / 2))) :=
      (((hn.pow 2).div_const 2).sub (hratio.div_const 2)).neg
    have htarget : -(c ^ 2 / 2 - (0 : ℝ) / 2) = -(c ^ 2 / 2) := by ring
    rw [htarget] at hlim
    refine hlim.congr' ?_
    filter_upwards [Filter.tendsto_atTop.mp hN 1] with m hm
    have hpos : (0 : ℝ) < (N m : ℝ) := by linarith
    have hsq : Real.sqrt (N m) ^ 2 = (N m : ℝ) := Real.sq_sqrt hpos.le
    rw [div_pow, hsq]
    field_simp [hpos.ne']
  have herr :
      Tendsto (fun m ↦ (n m : ℝ) ^ 3 / (3 * (N m : ℝ) ^ 2)) atTop (nhds 0) := by
    have hlim :
        Tendsto (fun m ↦ ((n m : ℝ) / Real.sqrt (N m)) ^ 3 * (Real.sqrt (N m))⁻¹ / 3)
          atTop (nhds (c ^ 3 * 0 / 3)) :=
      (((hn.pow 3).mul hinv_sqrt).div_const 3)
    have htarget : c ^ 3 * 0 / 3 = (0 : ℝ) := by ring
    rw [htarget] at hlim
    refine hlim.congr' ?_
    filter_upwards [Filter.tendsto_atTop.mp hN 1] with m hm
    have hpos : (0 : ℝ) < (N m : ℝ) := by linarith
    have hspos : 0 < Real.sqrt (N m) := Real.sqrt_pos.mpr hpos
    have hsq : Real.sqrt (N m) ^ 2 = (N m : ℝ) := Real.sq_sqrt hpos.le
    have h4 : Real.sqrt (N m) ^ 4 = (N m : ℝ) ^ 2 := by
      calc
        Real.sqrt (N m) ^ 4 = (Real.sqrt (N m) ^ 2) ^ 2 := by ring
        _ = (N m : ℝ) ^ 2 := by rw [hsq]
    rw [div_pow]
    field_simp [hpos.ne', hspos.ne']
    calc
      (n m : ℝ) ^ 3 * (N m : ℝ) ^ 2 = (n m : ℝ) ^ 3 * Real.sqrt (N m) ^ 4 := by rw [h4]
      _ = (n m : ℝ) ^ 3 * (Real.sqrt (N m) ^ 3 * Real.sqrt (N m)) := by ring
  have hupper_lim :
      Tendsto (fun m ↦ Real.exp (-((n m : ℝ) * ((n m : ℝ) - 1)) / (2 * (N m : ℝ))))
        atTop (nhds (Real.exp (-(c ^ 2 / 2)))) :=
    Real.continuous_exp.continuousAt.tendsto.comp hexp_arg
  have hlower_lim :
      Tendsto (fun m ↦ Real.exp (-((n m : ℝ) * ((n m : ℝ) - 1)) / (2 * (N m : ℝ)) -
          (n m : ℝ) ^ 3 / (3 * (N m : ℝ) ^ 2)))
        atTop (nhds (Real.exp (-(c ^ 2 / 2)))) := by
    have hsub :
        Tendsto (fun m ↦ -((n m : ℝ) * ((n m : ℝ) - 1)) / (2 * (N m : ℝ)) -
            (n m : ℝ) ^ 3 / (3 * (N m : ℝ) ^ 2))
          atTop (nhds (-(c ^ 2 / 2))) := by
      simpa [sub_zero] using hexp_arg.sub herr
    exact Real.continuous_exp.continuousAt.tendsto.comp hsub
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower_lim hupper_lim ?_ ?_
  · have hev_ratio : ∀ᶠ m in atTop, (n m : ℝ) / (N m : ℝ) < 1 / 2 :=
      hratio.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    filter_upwards [Filter.tendsto_atTop.mp hN 1, hev_ratio] with m hNm hrm
    have hNpos : 0 < N m := by
      have : (0 : ℝ) < (N m : ℝ) := by linarith
      exact_mod_cast this
    have hNposR : (0 : ℝ) < (N m : ℝ) := Nat.cast_pos.mpr hNpos
    have h2n : 2 * (n m - 1) ≤ N m := by
      have h1 : 2 * (n m : ℝ) < (N m : ℝ) := by
        have := (div_lt_iff₀ hNposR).mp hrm
        linarith
      have h2 : 2 * n m ≤ N m := by
        have : ((2 * n m : ℕ) : ℝ) < (N m : ℝ) := by push_cast; linarith
        exact (Nat.cast_lt (α := ℝ).mp this).le
      omega
    exact exp_le_descFactorial_div_pow hNpos h2n
  · filter_upwards [Filter.tendsto_atTop.mp hN 1] with m hNm
    have hNpos : 0 < N m := by
      have : (0 : ℝ) < (N m : ℝ) := by linarith
      exact_mod_cast this
    exact descFactorial_div_pow_le_exp (n m) hNpos

/-- Asymptotic Poisson scaling limit for the birthday collision probability: if `N m → ∞` and
`n m / √(N m) → c`, then `1 - (N m).descFactorial (n m) / (N m) ^ (n m) → 1 - exp (-(c ^ 2 / 2))`.
-/
theorem tendsto_birthdayCollision_poisson {N n : ℕ → ℕ} {c : ℝ}
    (hN : Tendsto (fun m ↦ (N m : ℝ)) atTop atTop)
    (hn : Tendsto (fun m ↦ (n m : ℝ) / Real.sqrt (N m)) atTop (nhds c)) :
    Tendsto (fun m ↦ 1 - ((N m).descFactorial (n m) : ℝ) / (N m : ℝ) ^ (n m))
      atTop (nhds (1 - Real.exp (-(c ^ 2 / 2)))) :=
  tendsto_const_nhds.sub (tendsto_descFactorial_div_pow_poisson hN hn)

/-! ### Poisson threshold inversion, square-root threshold, and linear fixed-target threshold -/

/-- The continuous Poisson threshold at which the birthday collision approximation
`1 - exp (-(n * (n - 1)) / (2 * N))` attains target probability `p ∈ [0, 1)`. -/
@[expose] def birthdayPoissonThreshold (N p : ℝ) : ℝ :=
  (1 + Real.sqrt (1 + 8 * N * Real.log (1 / (1 - p)))) / 2

/-- Definitional unfolding of `birthdayPoissonThreshold`. -/
theorem birthdayPoissonThreshold_def (N p : ℝ) :
    birthdayPoissonThreshold N p =
      (1 + Real.sqrt (1 + 8 * N * Real.log (1 / (1 - p)))) / 2 := rfl

@[simp, grind =]
theorem birthdayPoissonThreshold_zero_left (p : ℝ) :
    birthdayPoissonThreshold 0 p = 1 := by
  rw [birthdayPoissonThreshold_def]
  norm_num

@[simp, grind =]
theorem birthdayPoissonThreshold_zero_right (N : ℝ) :
    birthdayPoissonThreshold N 0 = 1 := by
  rw [birthdayPoissonThreshold_def]
  norm_num

/-- For `0 ≤ N` and `0 ≤ p < 1`, the continuous Poisson threshold is at least `1`. -/
theorem one_le_birthdayPoissonThreshold {N p : ℝ} (hN : 0 ≤ N) (hp0 : 0 ≤ p) (hp1 : p < 1) :
    1 ≤ birthdayPoissonThreshold N p := by
  rw [birthdayPoissonThreshold_def]
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hge1 : 1 ≤ 1 / (1 - p) := (one_le_div h1p).mpr (by linarith)
  have hlog : 0 ≤ Real.log (1 / (1 - p)) := Real.log_nonneg hge1
  have hdisc : 1 ≤ 1 + 8 * N * Real.log (1 / (1 - p)) := by
    nlinarith [mul_nonneg hN hlog]
  have hsqrt : 1 ≤ Real.sqrt (1 + 8 * N * Real.log (1 / (1 - p))) := by
    simpa using Real.sqrt_le_sqrt hdisc
  linarith

/-- For `0 ≤ N` and `0 ≤ p < 1`, the continuous Poisson threshold is nonnegative. -/
theorem birthdayPoissonThreshold_nonneg {N p : ℝ} (hN : 0 ≤ N) (hp0 : 0 ≤ p) (hp1 : p < 1) :
    0 ≤ birthdayPoissonThreshold N p :=
  zero_le_one.trans (one_le_birthdayPoissonThreshold hN hp0 hp1)

/-- Exact inversion identity for `birthdayPoissonThreshold`: for `0 < N` and `0 ≤ p < 1`,
evaluating the Poisson collision approximation at `t = birthdayPoissonThreshold N p` yields `p`. -/
theorem one_sub_exp_birthdayPoissonThreshold_eq {N p : ℝ}
    (hN : 0 < N) (hp0 : 0 ≤ p) (hp1 : p < 1) :
    1 - Real.exp (-(birthdayPoissonThreshold N p *
        (birthdayPoissonThreshold N p - 1)) / (2 * N)) = p := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hge1 : 1 ≤ 1 / (1 - p) := (one_le_div h1p).mpr (by linarith)
  have hlog : 0 ≤ Real.log (1 / (1 - p)) := Real.log_nonneg hge1
  have hdisc : 0 ≤ 1 + 8 * N * Real.log (1 / (1 - p)) := by
    nlinarith [mul_nonneg hN.le hlog]
  have hprod :
      birthdayPoissonThreshold N p * (birthdayPoissonThreshold N p - 1) =
        2 * N * Real.log (1 / (1 - p)) := by
    rw [birthdayPoissonThreshold_def]
    have hsq : Real.sqrt (1 + 8 * N * Real.log (1 / (1 - p))) ^ 2 =
        1 + 8 * N * Real.log (1 / (1 - p)) := Real.sq_sqrt hdisc
    nlinarith
  rw [hprod]
  have hdiv : -(2 * N * Real.log (1 / (1 - p))) / (2 * N) = Real.log (1 - p) := by
    rw [one_div, Real.log_inv]
    field_simp [hN.ne']
  rw [hdiv, Real.exp_log h1p]
  ring

/-- Simplified expression for the `1 / 2` Poisson birthday threshold. -/
theorem birthdayPoissonThreshold_half_eq (N : ℝ) :
    birthdayPoissonThreshold N (1 / 2) = (1 + Real.sqrt (1 + 8 * N * Real.log 2)) / 2 := by
  rw [birthdayPoissonThreshold_def]
  have h : (1 : ℝ) / (1 - 1 / 2) = 2 := by norm_num
  rw [h]

/-- Two-sided asymptotic enclosure for the `1 / 2` Poisson birthday threshold: for `0 < N`,
`√(2 * log 2) * √N ≤ birthdayPoissonThreshold N (1 / 2) ≤ √(2 * log 2) * √N + 1`. -/
theorem birthdayPoissonThreshold_half_bounds {N : ℝ} (hN : 0 < N) :
    Real.sqrt (2 * Real.log 2) * Real.sqrt N ≤ birthdayPoissonThreshold N (1 / 2) ∧
      birthdayPoissonThreshold N (1 / 2) ≤ Real.sqrt (2 * Real.log 2) * Real.sqrt N + 1 := by
  rw [birthdayPoissonThreshold_half_eq]
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  set c : ℝ := Real.sqrt (2 * Real.log 2) * Real.sqrt N
  have hc0 : 0 ≤ c := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hc_sq : c ^ 2 = 2 * Real.log 2 * N := by
    simp only [c, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * Real.log 2),
      Real.sq_sqrt hN.le]
  constructor
  · have h2c : 2 * c ≤ Real.sqrt (1 + 8 * N * Real.log 2) := by
      rw [Real.le_sqrt (by linarith) (by positivity)]
      nlinarith
    linarith
  · have hup : Real.sqrt (1 + 8 * N * Real.log 2) ≤ 2 * c + 1 := by
      rw [Real.sqrt_le_left (by linarith)]
      nlinarith
    linarith

/-- Explicit four-decimal-place enclosure for the birthday threshold constant `√(2 * log 2)`. -/
theorem sqrt_two_mul_log_two_bounds :
    (11774 : ℝ) / 10000 < Real.sqrt (2 * Real.log 2) ∧
      Real.sqrt (2 * Real.log 2) < (11775 : ℝ) / 10000 := by
  have hlo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hhi : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  constructor
  · rw [Real.lt_sqrt (by norm_num)]
    nlinarith
  · rw [Real.sqrt_lt' (by norm_num)]
    nlinarith

/-- Above the continuous `1 / 2` Poisson threshold, the exact birthday collision probability is at
least `1 / 2`. -/
theorem half_le_birthdayCollision_of_threshold {n N : ℕ} (hN : 0 < N)
    (hn : birthdayPoissonThreshold (N : ℝ) (1 / 2) ≤ (n : ℝ)) :
    (1 / 2 : ℝ) ≤ 1 - (N.descFactorial n : ℝ) / (N : ℝ) ^ n := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  set t : ℝ := birthdayPoissonThreshold (N : ℝ) (1 / 2)
  have ht1 : 1 ≤ t := one_le_birthdayPoissonThreshold hNpos.le (by norm_num) (by norm_num)
  have hprod : t * (t - 1) ≤ (n : ℝ) * ((n : ℝ) - 1) :=
    mul_le_mul hn (sub_le_sub_right hn 1) (sub_nonneg.mpr ht1) (by linarith)
  have hexp :
      Real.exp (-((n : ℝ) * ((n : ℝ) - 1)) / (2 * (N : ℝ))) ≤
        Real.exp (-(t * (t - 1)) / (2 * (N : ℝ))) := by
    apply Real.exp_le_exp.mpr
    exact div_le_div_of_nonneg_right (neg_le_neg hprod) (by positivity)
  have hhalf : 1 - Real.exp (-(t * (t - 1)) / (2 * (N : ℝ))) = 1 / 2 :=
    one_sub_exp_birthdayPoissonThreshold_eq hNpos (by norm_num) (by norm_num)
  have hbd : 1 - Real.exp (-((n : ℝ) * ((n : ℝ) - 1)) / (2 * (N : ℝ))) ≤
      1 - (N.descFactorial n : ℝ) / (N : ℝ) ^ n :=
    one_sub_exp_le_one_sub_descFactorial_div_pow n hN
  linarith

/-- Explicit square-root sufficiency bound: if `√(2 * log 2) * √N + 1 ≤ n`, then the exact
birthday collision probability is at least `1 / 2`. -/
theorem half_le_birthdayCollision_of_ge_sqrt {n N : ℕ} (hN : 0 < N)
    (hn : Real.sqrt (2 * Real.log 2) * Real.sqrt (N : ℝ) + 1 ≤ (n : ℝ)) :
    (1 / 2 : ℝ) ≤ 1 - (N.descFactorial n : ℝ) / (N : ℝ) ^ n :=
  half_le_birthdayCollision_of_threshold hN
    ((birthdayPoissonThreshold_half_bounds (Nat.cast_pos.mpr hN)).2.trans hn)

/-- Below `√N` samples, the exact birthday collision probability is strictly less than `1 / 2`. -/
theorem birthdayCollision_lt_half_of_le_sqrt {n N : ℕ} (hN : 0 < N)
    (hn : (n : ℝ) ≤ Real.sqrt (N : ℝ)) :
    1 - (N.descFactorial n : ℝ) / (N : ℝ) ^ n < 1 / 2 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hsq : (n : ℝ) ^ 2 ≤ (N : ℝ) := by
    calc
      (n : ℝ) ^ 2 ≤ Real.sqrt (N : ℝ) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg n) hn 2
      _ = (N : ℝ) := Real.sq_sqrt hNpos.le
  have hprod_lt : (n : ℝ) * ((n : ℝ) - 1) < (N : ℝ) := by
    cases n with
    | zero => simpa using hNpos
    | succ m =>
      have hm : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
      nlinarith
  calc
    1 - (N.descFactorial n : ℝ) / (N : ℝ) ^ n
        ≤ (n : ℝ) * ((n : ℝ) - 1) / (2 * (N : ℝ)) :=
      one_sub_descFactorial_div_pow_le_mul_pred_div n hN
    _ < (N : ℝ) / (2 * (N : ℝ)) :=
      div_lt_div_of_pos_right hprod_lt (by positivity)
    _ = 1 / 2 := by field_simp [hNpos.ne']

section UniformMeasureThresholds

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  [MeasurableSpace κ] [MeasurableSingletonClass κ] [Nonempty κ]

/-- Measure-level collision threshold: if `Fintype.card ι` is at least the continuous `1 / 2`
Poisson threshold for `Fintype.card κ`, then the collision probability of a uniform random map
`ι → κ` is at least `1 / 2`. -/
theorem half_le_uniformOn_not_injective_toReal_of_threshold
    (hcard : birthdayPoissonThreshold (Fintype.card κ : ℝ) (1 / 2) ≤ (Fintype.card ι : ℝ)) :
    (1 / 2 : ℝ) ≤
      (uniformOn (Set.univ : Set (ι → κ)) {f | ¬ Function.Injective f}).toReal := by
  rw [uniformOn_not_injective_toReal_eq]
  exact half_le_birthdayCollision_of_threshold Fintype.card_pos hcard

/-- Measure-level square-root sufficiency threshold for uniform random maps `ι → κ`. -/
theorem half_le_uniformOn_not_injective_toReal_of_ge_sqrt
    (hcard : Real.sqrt (2 * Real.log 2) * Real.sqrt (Fintype.card κ : ℝ) + 1 ≤
      (Fintype.card ι : ℝ)) :
    (1 / 2 : ℝ) ≤
      (uniformOn (Set.univ : Set (ι → κ)) {f | ¬ Function.Injective f}).toReal := by
  rw [uniformOn_not_injective_toReal_eq]
  exact half_le_birthdayCollision_of_ge_sqrt Fintype.card_pos hcard

/-- Measure-level sub-threshold bound: if `Fintype.card ι ≤ √(Fintype.card κ)`, then the
collision probability of a uniform random map `ι → κ` is strictly less than `1 / 2`. -/
theorem uniformOn_not_injective_toReal_lt_half_of_le_sqrt
    (hcard : (Fintype.card ι : ℝ) ≤ Real.sqrt (Fintype.card κ : ℝ)) :
    (uniformOn (Set.univ : Set (ι → κ)) {f | ¬ Function.Injective f}).toReal < 1 / 2 := by
  rw [uniformOn_not_injective_toReal_eq]
  exact birthdayCollision_lt_half_of_le_sqrt Fintype.card_pos hcard

end UniformMeasureThresholds

/-- Exponential upper bound on the probability that `m` independent uniform draws from a set of
size `N > 0` all miss a fixed target element. -/
theorem fixedTargetNoMatch_le_exp (m : ℕ) {N : ℕ} (hN : 0 < N) :
    (((N - 1 : ℕ) : ℝ) / (N : ℝ)) ^ m ≤ Real.exp (-(m : ℝ) / (N : ℝ)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hN1 : 1 ≤ N := hN
  have hbase : ((N - 1 : ℕ) : ℝ) / (N : ℝ) = 1 - 1 / (N : ℝ) := by
    rw [Nat.cast_sub hN1, Nat.cast_one]
    field_simp [hNpos.ne']
  have hbase_nonneg : 0 ≤ ((N - 1 : ℕ) : ℝ) / (N : ℝ) := by positivity
  have hstep : ((N - 1 : ℕ) : ℝ) / (N : ℝ) ≤ Real.exp (-(1 / (N : ℝ))) := by
    rw [hbase]
    linarith [Real.add_one_le_exp (-(1 / (N : ℝ)))]
  calc
    (((N - 1 : ℕ) : ℝ) / (N : ℝ)) ^ m
        ≤ (Real.exp (-(1 / (N : ℝ)))) ^ m := pow_le_pow_left₀ hbase_nonneg hstep m
    _ = Real.exp ((m : ℝ) * (-(1 / (N : ℝ)))) := (Real.exp_natCast_mul m _).symm
    _ = Real.exp (-(m : ℝ) / (N : ℝ)) := by congr 1; ring

/-- Linear upper threshold for matching a fixed target element: if `N * log 2 ≤ m`, then the
match probability `1 - ((N - 1) / N) ^ m` is at least `1 / 2`. -/
theorem half_le_fixedTargetMatch_of_ge_mul_log_two {m N : ℕ} (hN : 0 < N)
    (hm : (N : ℝ) * Real.log 2 ≤ (m : ℝ)) :
    (1 / 2 : ℝ) ≤ 1 - (((N - 1 : ℕ) : ℝ) / (N : ℝ)) ^ m := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hdiv : -(m : ℝ) / (N : ℝ) ≤ -Real.log 2 := by
    have : Real.log 2 ≤ (m : ℝ) / (N : ℝ) := (le_div_iff₀ hNpos).mpr (by linarith)
    rw [neg_div]
    linarith
  have hexp : Real.exp (-(m : ℝ) / (N : ℝ)) ≤ 1 / 2 := by
    calc
      Real.exp (-(m : ℝ) / (N : ℝ)) ≤ Real.exp (-Real.log 2) := Real.exp_le_exp.mpr hdiv
      _ = 1 / 2 := by rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), one_div]
  linarith [fixedTargetNoMatch_le_exp m hN]

/-- Linear lower threshold for matching a fixed target element: if `m < N / 2`, then the match
probability `1 - ((N - 1) / N) ^ m` is strictly less than `1 / 2`. -/
theorem fixedTargetMatch_lt_half_of_lt_half_mul {m N : ℕ} (hN : 0 < N)
    (hm : (m : ℝ) < (N : ℝ) / 2) :
    1 - (((N - 1 : ℕ) : ℝ) / (N : ℝ)) ^ m < 1 / 2 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hbase : ((N - 1 : ℕ) : ℝ) / (N : ℝ) = 1 + (-(1 / (N : ℝ))) := by
    rw [Nat.cast_sub hN, Nat.cast_one]
    field_simp [hNpos.ne']
    ring
  have hge : -2 ≤ -(1 / (N : ℝ)) := by
    have : 1 / (N : ℝ) ≤ 1 := (div_le_one hNpos).mpr hN1
    linarith
  have hbern : 1 + (m : ℝ) * (-(1 / (N : ℝ))) ≤ (((N - 1 : ℕ) : ℝ) / (N : ℝ)) ^ m := by
    rw [hbase]
    exact one_add_mul_le_pow hge m
  have hlt : (m : ℝ) / (N : ℝ) < 1 / 2 := by
    rw [div_lt_iff₀ hNpos]
    linarith
  have hrew : 1 + (m : ℝ) * (-(1 / (N : ℝ))) = 1 - (m : ℝ) / (N : ℝ) := by ring
  linarith

/-! ### Concrete threshold non-vacuity witnesses -/

/-- Concrete sub-threshold witness at `(n, N) = (2, 4)`: `2 ≤ √4` and the exact collision
probability on `Fin 2 → Fin 4` is `1 / 4 < 1 / 2`. -/
private theorem witness_birthdayCollision_lt_half_two_four :
    (2 : ℝ) ≤ Real.sqrt (4 : ℝ) ∧
      (uniformOn (Set.univ : Set (Fin 2 → Fin 4)) {f | ¬ Function.Injective f}).toReal = 1 / 4 ∧
      (uniformOn (Set.univ : Set (Fin 2 → Fin 4)) {f | ¬ Function.Injective f}).toReal < 1 / 2 := by
  have hsqrt : (2 : ℝ) ≤ Real.sqrt (4 : ℝ) := by
    have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [h4, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  have hval :
      (uniformOn (Set.univ : Set (Fin 2 → Fin 4)) {f | ¬ Function.Injective f}).toReal = 1 / 4 := by
    rw [uniformOn_not_injective_toReal_eq]
    norm_num [Fintype.card_fin, Nat.descFactorial]
  exact ⟨hsqrt, hval, by linarith⟩

/-- Concrete super-threshold witness at `(n, N) = (3, 4)`: `birthdayPoissonThreshold 4 (1 / 2) ≤ 3`
and the exact collision probability on `Fin 3 → Fin 4` is `5 / 8 ≥ 1 / 2`. -/
private theorem witness_half_le_birthdayCollision_three_four :
    birthdayPoissonThreshold (4 : ℝ) (1 / 2) ≤ (3 : ℝ) ∧
      (uniformOn (Set.univ : Set (Fin 3 → Fin 4)) {f | ¬ Function.Injective f}).toReal = 5 / 8 ∧
      (1 / 2 : ℝ) ≤
        (uniformOn (Set.univ : Set (Fin 3 → Fin 4)) {f | ¬ Function.Injective f}).toReal := by
  have hthresh : birthdayPoissonThreshold (4 : ℝ) (1 / 2) ≤ (3 : ℝ) := by
    rw [birthdayPoissonThreshold_half_eq]
    have hlog2 : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
    have hsq : Real.sqrt (1 + 8 * (4 : ℝ) * Real.log 2) ≤ 5 := by
      rw [Real.sqrt_le_left (by norm_num)]
      nlinarith
    calc
      (1 + Real.sqrt (1 + 8 * (4 : ℝ) * Real.log 2)) / 2 ≤ (1 + 5) / 2 := by gcongr
      _ = 3 := by norm_num
  have hval :
      (uniformOn (Set.univ : Set (Fin 3 → Fin 4)) {f | ¬ Function.Injective f}).toReal = 5 / 8 := by
    rw [uniformOn_not_injective_toReal_eq]
    norm_num [Fintype.card_fin, Nat.descFactorial]
  exact ⟨hthresh, hval, by linarith⟩

/-- Concrete two-sided witnesses for the linear fixed-target threshold at `N = 4`: `m = 1` lies
below `N / 2` with match probability `1 / 4 < 1 / 2`, while `m = 3` exceeds `N * log 2` with match
probability `37 / 64 ≥ 1 / 2`. -/
private theorem witness_fixedTarget_thresholds_four :
    ((1 : ℕ) : ℝ) < (4 : ℝ) / 2 ∧
      1 - (((4 - 1 : ℕ) : ℝ) / (4 : ℝ)) ^ 1 < 1 / 2 ∧
      (4 : ℝ) * Real.log 2 ≤ ((3 : ℕ) : ℝ) ∧
      (1 / 2 : ℝ) ≤ 1 - (((4 - 1 : ℕ) : ℝ) / (4 : ℝ)) ^ 3 := by
  have hlog2 : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  refine ⟨by norm_num, by norm_num, ?_, by norm_num⟩
  push_cast
  linarith

end PaperLib.ProbabilityTheory

end
