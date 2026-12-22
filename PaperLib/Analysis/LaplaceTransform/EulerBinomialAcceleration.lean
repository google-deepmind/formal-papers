module

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Euler Binomial Series Acceleration and Quantitative Alternating Error Bounds

Develops Euler binomial series acceleration via symmetric binomial averaging weights and iterated
pairwise averaging, establishes unit-mass convex-combination bounds and limit regularity, derives
exact finite and remainder forward-difference identities on alternating partial sums, and proves
quantitative alternating remainder bounds with geometric-series instantiations.

## Main declarations

- `eulerBinomWeight`, `eulerAccel`, `eulerStep`, `alternatingPartialSum`: symmetric binomial
  weights, Euler binomial acceleration operator, pairwise averaging step, and alternating partial
  sums.
- `sum_eulerBinomWeight`, `abs_eulerAccel_sub_le_sup'`, `abs_eulerAccel_sub_le_sSup`,
  `tendsto_eulerAccel_atTop`: unit-mass normalization, convex-combination error bounds, and limit
  preservation.
- `eulerStep_iter_eq_eulerAccel`, `eulerAccel_alternatingPartialSum`,
  `eulerAccel_alternatingPartialSum_succ_sub`, `eulerAccel_alternatingPartialSum_sub_limit`:
  iterated-averaging equivalence and finite/remainder forward-difference identities.
- `abs_eulerAccel_alternatingPartialSum_sub_le`, `abs_eulerAccel_geometric_alternating_le`:
  quantitative alternating remainder bound and closed-form geometric alternating bound.

## References

* Mark Fackrell, Hritika Gupta, Peter G. Taylor, *Performance Evaluation of Small Call Centres
  in a Transient Regime*, arXiv:2403.16399 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

section EulerBinomialAcceleration

open Filter Set
open scoped fwdDiff

/-- Symmetric binomial averaging weight $w_{M_1, k} = \binom{M_1}{k} 2^{-M_1}$. -/
noncomputable def eulerBinomWeight (M₁ k : ℕ) : ℝ :=
  (Nat.choose M₁ k : ℝ) * (2 : ℝ) ^ (-(M₁ : ℤ))

/-- Unfolding lemma for `eulerBinomWeight`. -/
lemma eulerBinomWeight_def (M₁ k : ℕ) :
    eulerBinomWeight M₁ k = (Nat.choose M₁ k : ℝ) * (2 : ℝ) ^ (-(M₁ : ℤ)) := rfl

/-- Euler binomial acceleration operator $\mathcal{E}(s, M_1, M_2)$ of order $M_1$. -/
noncomputable def eulerAccel (s : ℕ → ℝ) (M₁ M₂ : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (M₁ + 1), eulerBinomWeight M₁ k * s (M₂ + k)

/-- Unfolding lemma for `eulerAccel`. -/
lemma eulerAccel_def (s : ℕ → ℝ) (M₁ M₂ : ℕ) :
    eulerAccel s M₁ M₂ = ∑ k ∈ Finset.range (M₁ + 1), eulerBinomWeight M₁ k * s (M₂ + k) := rfl

/-- Single-step symmetric binomial averaging operator $(\mathcal{A} s)(n) = (s_n + s_{n+1}) / 2$. -/
noncomputable def eulerStep (s : ℕ → ℝ) (n : ℕ) : ℝ := (s n + s (n + 1)) / 2

/-- Pointwise evaluation of `eulerStep`. -/
@[simp, grind =] lemma eulerStep_apply (s : ℕ → ℝ) (n : ℕ) :
    eulerStep s n = (s n + s (n + 1)) / 2 := rfl

/-- Alternating partial sum $S_b(n) = \sum_{j=0}^n (-1)^j b(j)$ associated to $b : \mathbb{N} \to
\mathbb{R}$. -/
noncomputable def alternatingPartialSum (b : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1), (-1 : ℝ) ^ j * b j

/-- Unfolding lemma for `alternatingPartialSum`. -/
lemma alternatingPartialSum_def (b : ℕ → ℝ) (n : ℕ) :
    alternatingPartialSum b n = ∑ j ∈ Finset.range (n + 1), (-1 : ℝ) ^ j * b j := rfl

/-- At $n = 0$, `alternatingPartialSum` evaluates to the initial term $b(0)$. -/
@[simp, grind =] theorem alternatingPartialSum_zero (b : ℕ → ℝ) :
    alternatingPartialSum b 0 = b 0 := by
  simp [alternatingPartialSum_def]

/-- Step-up recurrence $S_b(n + 1) = S_b(n) + (-1)^{n + 1} b(n + 1)$ for `alternatingPartialSum`. -/
@[simp, grind =] theorem alternatingPartialSum_succ (b : ℕ → ℝ) (n : ℕ) :
    alternatingPartialSum b (n + 1) = alternatingPartialSum b n + (-1 : ℝ) ^ (n + 1) * b (n + 1) :=
  Finset.sum_range_succ _ (n + 1)

/-- Equivalence between `eulerBinomWeight` and $\binom{M_1}{k} / 2^{M_1}$. -/
theorem eulerBinomWeight_eq_div_pow (M₁ k : ℕ) :
    eulerBinomWeight M₁ k = (Nat.choose M₁ k : ℝ) / (2 : ℝ) ^ M₁ := by
  rw [eulerBinomWeight_def, zpow_neg, zpow_natCast, div_eq_mul_inv]

/-- Every `eulerBinomWeight` is nonnegative. -/
theorem eulerBinomWeight_nonneg (M₁ k : ℕ) : 0 ≤ eulerBinomWeight M₁ k := by
  rw [eulerBinomWeight_eq_div_pow]; positivity

/-- The binomial weights `eulerBinomWeight` of order $M_1$ sum to $1$ over $0 \le k \le M_1$. -/
@[simp, grind =] theorem sum_eulerBinomWeight (M₁ : ℕ) :
    ∑ k ∈ Finset.range (M₁ + 1), eulerBinomWeight M₁ k = 1 := by
  simp_rw [eulerBinomWeight_eq_div_pow, ← Finset.sum_div]
  have hsum : (∑ k ∈ Finset.range (M₁ + 1), (Nat.choose M₁ k : ℝ)) = (2 : ℝ) ^ M₁ := by
    exact_mod_cast Nat.sum_range_choose M₁
  rw [hsum, div_self (by positivity)]

/-- At order $M_1 = 0$, `eulerAccel` evaluates to $s(M_2)$. -/
@[simp, grind =] theorem eulerAccel_zero_left (s : ℕ → ℝ) (M₂ : ℕ) :
    eulerAccel s 0 M₂ = s M₂ := by
  simp [eulerAccel_def, eulerBinomWeight_def]

/-- `eulerAccel` preserves constant sequences: $\mathcal{E}(L, M_1, M_2) = L$. -/
@[simp] theorem eulerAccel_const (L : ℝ) (M₁ M₂ : ℕ) :
    eulerAccel (fun _ ↦ L) M₁ M₂ = L := by
  rw [eulerAccel_def, ← Finset.sum_mul, sum_eulerBinomWeight, one_mul]

/-- Error identity $\mathcal{E}(s, M_1, M_2) - L = \sum_{k=0}^{M_1} w_{M_1, k}(s(M_2 + k) - L)$ for
`eulerAccel`. -/
theorem eulerAccel_sub_const (s : ℕ → ℝ) (L : ℝ) (M₁ M₂ : ℕ) :
    eulerAccel s M₁ M₂ - L =
      ∑ k ∈ Finset.range (M₁ + 1), eulerBinomWeight M₁ k * (s (M₂ + k) - L) := by
  rw [eulerAccel_def]
  simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_eulerBinomWeight, one_mul]

/-- Convex-combination error bound for `eulerAccel` via `Finset.sup'` over $0 \le k \le M_1$. -/
theorem abs_eulerAccel_sub_le_sup' (s : ℕ → ℝ) (L : ℝ) (M₁ M₂ : ℕ) :
    |eulerAccel s M₁ M₂ - L| ≤
      (Finset.range (M₁ + 1)).sup' Finset.nonempty_range_add_one (fun k ↦ |s (M₂ + k) - L|) := by
  rw [eulerAccel_sub_const]; refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun k hk ↦ ?_).trans_eq
    (by rw [← Finset.sum_mul, sum_eulerBinomWeight, one_mul])
  rw [abs_mul, abs_of_nonneg (eulerBinomWeight_nonneg M₁ k)]
  exact mul_le_mul_of_nonneg_left
    (Finset.le_sup' (fun j ↦ |s (M₂ + j) - L|) hk) (eulerBinomWeight_nonneg M₁ k)

/-- Convex-combination error bound for `eulerAccel` via `sSup` over
$\{|s(M_2 + k) - L| : 0 \le k \le M_1\}$. -/
theorem abs_eulerAccel_sub_le_sSup (s : ℕ → ℝ) (L : ℝ) (M₁ M₂ : ℕ) :
    |eulerAccel s M₁ M₂ - L| ≤ sSup ((fun k ↦ |s (M₂ + k) - L|) '' Iic M₁) := by
  refine (abs_eulerAccel_sub_le_sup' s L M₁ M₂).trans (Finset.sup'_le _ _ fun k hk ↦ ?_)
  exact le_csSup ((Set.finite_Iic M₁).image _).bddAbove
    ⟨k, mem_Iic.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)), rfl⟩

/-- Regularity of `eulerAccel`: if $s_n \to L$, then $\mathcal{E}(s, M_1, M_2) \to L$. -/
theorem tendsto_eulerAccel_atTop {s : ℕ → ℝ} {L : ℝ} (hs : Tendsto s atTop (nhds L)) (M₁ : ℕ) :
    Tendsto (fun M₂ : ℕ ↦ eulerAccel s M₁ M₂) atTop (nhds L) := by
  have hlim : Tendsto (fun M₂ : ℕ ↦ ∑ k ∈ Finset.range (M₁ + 1),
      eulerBinomWeight M₁ k * s (M₂ + k)) atTop
      (nhds (∑ k ∈ Finset.range (M₁ + 1), eulerBinomWeight M₁ k * L)) :=
    tendsto_finsetSum _ fun k _ ↦
      (hs.comp (tendsto_add_atTop_nat k)).const_mul (eulerBinomWeight M₁ k)
  rwa [← Finset.sum_mul, sum_eulerBinomWeight, one_mul] at hlim

/-- $M_1$-fold iteration of `eulerStep` at index $M_2$ equals `eulerAccel` at $(s, M_1, M_2)$. -/
theorem eulerStep_iter_eq_eulerAccel (s : ℕ → ℝ) (M₁ M₂ : ℕ) :
    (eulerStep^[M₁] s) M₂ = eulerAccel s M₁ M₂ := by
  induction M₁ generalizing M₂ with
  | zero => simp
  | succ M₁ ih =>
    rw [Function.iterate_succ_apply', eulerStep_apply, ih M₂, ih (M₂ + 1)]
    simp_rw [eulerAccel_def, eulerBinomWeight_eq_div_pow, mul_comm _ (s _), ← mul_div_assoc,
      ← Finset.sum_div]
    apply mul_right_cancel₀ (by positivity : ((2 : ℝ) ^ (M₁ + 1)) ≠ 0)
    have hpow : (2 : ℝ) ^ (M₁ + 1) = (2 : ℝ) ^ M₁ * 2 := pow_succ 2 M₁
    have hlhs : ((∑ k ∈ Finset.range (M₁ + 1), s (M₂ + k) * (Nat.choose M₁ k : ℝ)) / (2 : ℝ) ^ M₁ +
        (∑ k ∈ Finset.range (M₁ + 1), s (M₂ + 1 + k) * (Nat.choose M₁ k : ℝ)) / (2 : ℝ) ^ M₁) /
          2 * (2 : ℝ) ^ (M₁ + 1) =
        (∑ k ∈ Finset.range (M₁ + 1), (Nat.choose M₁ k : ℝ) * s (M₂ + k)) +
          ∑ k ∈ Finset.range (M₁ + 1), (Nat.choose M₁ k : ℝ) * s (M₂ + (k + 1)) := by
      rw [hpow]; field_simp [show (2 : ℝ) ^ M₁ ≠ 0 by positivity]
      congr 1
      · exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [show M₂ + 1 + k = M₂ + (k + 1) by omega, mul_comm]
    rw [hlhs, div_mul_cancel₀ _ (by positivity)]
    have hrhs : (∑ k ∈ Finset.range (M₁ + 2), s (M₂ + k) * (Nat.choose (M₁ + 1) k : ℝ)) =
        ∑ k ∈ Finset.range (M₁ + 2), (Nat.choose (M₁ + 1) k : ℝ) * s (M₂ + k) :=
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [hrhs, Finset.sum_range_succ' (fun k ↦ (Nat.choose M₁ k : ℝ) * s (M₂ + k)) M₁,
      Finset.sum_range_succ (fun k ↦ (Nat.choose M₁ k : ℝ) * s (M₂ + (k + 1))) M₁,
      Finset.sum_range_succ' (fun k ↦ (Nat.choose (M₁ + 1) k : ℝ) * s (M₂ + k)) (M₁ + 1),
      Finset.sum_range_succ (fun k ↦ (Nat.choose (M₁ + 1) (k + 1) : ℝ) * s (M₂ + (k + 1))) M₁]
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul, add_zero]
    have hmid : (∑ k ∈ Finset.range M₁, (Nat.choose M₁ (k + 1) : ℝ) * s (M₂ + (k + 1))) +
        (∑ k ∈ Finset.range M₁, (Nat.choose M₁ k : ℝ) * s (M₂ + (k + 1))) =
        ∑ k ∈ Finset.range M₁, (Nat.choose (M₁ + 1) (k + 1) : ℝ) * s (M₂ + (k + 1)) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← add_mul, add_comm (Nat.choose M₁ (k + 1) : ℝ), ← Nat.cast_add,
        ← Nat.choose_succ_succ M₁ k]
    linarith [hmid]

/-- Iterated `eulerStep` distributes over sequence subtraction. -/
lemma eulerStep_iter_sub (u v : ℕ → ℝ) (k n : ℕ) :
    (eulerStep^[k] (u - v)) n = (eulerStep^[k] u) n - (eulerStep^[k] v) n := by
  induction k generalizing u v n with
  | zero => rfl
  | succ k ih =>
    have hsub : eulerStep (u - v) = eulerStep u - eulerStep v := by
      ext m; simp only [Pi.sub_apply, eulerStep_apply]; ring
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply,
      hsub, ih]

/-- Iterated `eulerStep` commutes with constant scalar multiplication. -/
lemma eulerStep_iter_const_mul (r : ℝ) (u : ℕ → ℝ) (k n : ℕ) :
    (eulerStep^[k] (fun m ↦ r * u m)) n = r * (eulerStep^[k] u) n := by
  induction k generalizing u n with
  | zero => rfl
  | succ k ih =>
    have hmul : eulerStep (fun m ↦ r * u m) = fun m ↦ r * eulerStep u m := by
      ext m; simp only [eulerStep_apply]; ring
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hmul, ih]

/-- Iterated `eulerStep` on an alternating sequence `(-1)^m * c(m)` via forward differences. -/
lemma eulerStep_iter_alt_mul (c : ℕ → ℝ) (k n : ℕ) :
    (eulerStep^[k] (fun m ↦ (-1 : ℝ) ^ m * c m)) n =
      (-1 / 2 : ℝ) ^ k * ((-1 : ℝ) ^ n * ((Δ_[1]^[k] c) n)) := by
  induction k generalizing c n with
  | zero => simp
  | succ k ih =>
    have h1 : eulerStep (fun m ↦ (-1 : ℝ) ^ m * c m) =
        fun m ↦ (-1 / 2 : ℝ) * ((-1 : ℝ) ^ m * (Δ_[1] c m)) := by
      ext m; simp only [eulerStep_apply, fwdDiff, pow_succ]; ring
    rw [Function.iterate_succ_apply, h1, eulerStep_iter_const_mul, ih,
      Function.iterate_succ_apply, pow_succ]; ring

/-- Finite forward-difference expansion of `eulerAccel` on `alternatingPartialSum`. -/
theorem eulerAccel_alternatingPartialSum (b : ℕ → ℝ) (M₁ M₂ : ℕ) :
    eulerAccel (alternatingPartialSum b) M₁ M₂ = alternatingPartialSum b M₂ + (-1 : ℝ) ^ M₂ *
      ∑ k ∈ Finset.range M₁, (-1 / 2 : ℝ) ^ (k + 1) * ((Δ_[1]^[k] b) (M₂ + 1)) := by
  let s := alternatingPartialSum b
  have hdiff : eulerStep s - s = fun m ↦ (-1 / 2 : ℝ) * ((-1 : ℝ) ^ m * b (m + 1)) := by
    ext m; simp only [Pi.sub_apply, eulerStep_apply, s, alternatingPartialSum_succ, pow_succ]; ring
  have hstep : ∀ k : ℕ, (eulerStep^[k + 1] s) M₂ - (eulerStep^[k] s) M₂ =
      (-1 : ℝ) ^ M₂ * ((-1 / 2 : ℝ) ^ (k + 1) * ((Δ_[1]^[k] b) (M₂ + 1))) := fun k ↦ by
    rw [Function.iterate_succ_apply, ← eulerStep_iter_sub, hdiff, eulerStep_iter_const_mul,
      eulerStep_iter_alt_mul (fun m ↦ b (m + 1)) k M₂, fwdDiff_iter_comp_add 1 b 1 k M₂,
      pow_succ]; ring
  have htele := Finset.sum_range_sub (fun k ↦ (eulerStep^[k] s) M₂) M₁
  have h0 : (eulerStep^[0] s) M₂ = s M₂ := rfl; rw [h0, eulerStep_iter_eq_eulerAccel] at htele
  simp_rw [hstep, ← Finset.mul_sum] at htele; linarith

/-- Consecutive-order difference identity for `eulerAccel` on `alternatingPartialSum`. -/
theorem eulerAccel_alternatingPartialSum_succ_sub (b : ℕ → ℝ) (M₁ M₂ : ℕ) :
    eulerAccel (alternatingPartialSum b) (M₁ + 1) M₂ - eulerAccel (alternatingPartialSum b) M₁ M₂ =
      (-1 : ℝ) ^ M₂ * (-1 / 2 : ℝ) ^ (M₁ + 1) * ((Δ_[1]^[M₁] b) (M₂ + 1)) := by
  rw [eulerAccel_alternatingPartialSum b (M₁ + 1) M₂, eulerAccel_alternatingPartialSum b M₁ M₂,
    Finset.sum_range_succ, mul_add]; ring

/-- Exact signed-remainder forward-difference identity for $\mathcal{E}(s, M_1, M_2) - L$ via
`eulerAccel`. -/
theorem eulerAccel_alternatingPartialSum_sub_limit (s : ℕ → ℝ) (L : ℝ) (M₁ M₂ : ℕ) :
    eulerAccel s M₁ M₂ - L = (-1 : ℝ) ^ M₂ * (-1 / 2 : ℝ) ^ M₁ *
      ((Δ_[1]^[M₁] (fun n ↦ (-1 : ℝ) ^ n * (s n - L))) M₂) := by
  let R : ℕ → ℝ := fun n ↦ (-1 : ℝ) ^ n * (s n - L)
  have hs_sub : (s - fun _ ↦ L) = fun n ↦ (-1 : ℝ) ^ n * R n := by
    ext n; dsimp [R]; rw [← mul_assoc, ← pow_add, ← two_mul, Even.neg_one_pow ⟨n, by omega⟩,
      one_mul]
  nth_rw 1 [← eulerAccel_const L M₁ M₂, ← eulerStep_iter_eq_eulerAccel s M₁ M₂,
    ← eulerStep_iter_eq_eulerAccel (fun _ ↦ L) M₁ M₂]
  rw [← eulerStep_iter_sub, hs_sub, eulerStep_iter_alt_mul]; ring

private lemma abs_neg_one_pow_mul (n : ℕ) (y : ℝ) : |(-1 : ℝ) ^ n * y| = |y| := by
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]

/-- Quantitative alternating remainder bound
$|\mathcal{E}(S_b, M_1, M_2) - L| \le 2^{-M_1}|(\Delta^{M_1} b)(M_2 + 1)|$ for `eulerAccel` on
`alternatingPartialSum`. -/
theorem abs_eulerAccel_alternatingPartialSum_sub_le {b : ℕ → ℝ} {L : ℝ} {M₁ M₂ : ℕ}
    (hs : Tendsto (alternatingPartialSum b) atTop (nhds L))
    (hsign1 : ∀ n ≥ M₂ + 1, 0 ≤ (-1 : ℝ) ^ M₁ * ((Δ_[1]^[M₁] b) n))
    (hsign2 : ∀ n ≥ M₂ + 1, 0 ≤ (-1 : ℝ) ^ (M₁ + 1) * ((Δ_[1]^[M₁ + 1] b) n)) :
    |eulerAccel (alternatingPartialSum b) M₁ M₂ - L| ≤
      (2 : ℝ) ^ (-(M₁ : ℤ)) * |(Δ_[1]^[M₁] b) (M₂ + 1)| := by
  let s : ℕ → ℝ := alternatingPartialSum b
  let R : ℕ → ℝ := fun n ↦ (-1 : ℝ) ^ n * (s n - L)
  have hR_add : R + (fun n ↦ R (n + 1)) = fun n ↦ b (n + 1) := by
    ext n; simp only [Pi.add_apply, R]
    calc (-1 : ℝ) ^ n * (s n - L) + (-1 : ℝ) ^ (n + 1) * (s (n + 1) - L)
      _ = b (n + 1) * ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) := by
          simp only [s, alternatingPartialSum_succ, pow_succ]; ring
      _ = b (n + 1) := by rw [← pow_add, ← two_mul, Even.neg_one_pow ⟨n, by omega⟩, mul_one]
  have hΔR_add : ∀ n : ℕ, ((Δ_[1]^[M₁] R) n) + ((Δ_[1]^[M₁] R) (n + 1)) =
      ((Δ_[1]^[M₁] b) (n + 1)) := fun n ↦ by
    have h := congr_fun (congr_arg (Δ_[1]^[M₁]) hR_add) n
    simpa only [fwdDiff_iter_add, Pi.add_apply, fwdDiff_iter_comp_add 1 R 1 M₁ n,
      fwdDiff_iter_comp_add 1 b 1 M₁ n] using h
  have hR_tendsto : Tendsto R atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : (fun n : ℕ ↦ ‖R n‖) = fun n ↦ ‖s n - L‖ := funext fun n ↦ abs_neg_one_pow_mul n _
    rw [hnorm, ← tendsto_zero_iff_norm_tendsto_zero]; exact tendsto_sub_nhds_zero_iff.mpr hs
  have hΔR_tendsto : Tendsto (Δ_[1]^[M₁] R) atTop (nhds 0) := by
    have hshift : (Δ_[1]^[M₁] R) = fun n ↦ ∑ k ∈ Finset.range (M₁ + 1),
        (((-1 : ℤ) ^ (M₁ - k) * (Nat.choose M₁ k : ℤ) : ℤ) : ℝ) * R (n + k) := by
      ext n; rw [fwdDiff_iter_eq_sum_shift]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp [zsmul_eq_mul]
    rw [hshift]; simpa using tendsto_finsetSum (Finset.range (M₁ + 1)) fun k _ ↦
      (hR_tendsto.comp (tendsto_add_atTop_nat k)).const_mul _
  let d : ℕ → ℝ := fun n ↦ (-1 : ℝ) ^ M₁ * ((Δ_[1]^[M₁] R) n)
  let c : ℕ → ℝ := fun n ↦ (-1 : ℝ) ^ M₁ * ((Δ_[1]^[M₁] b) (n + 1))
  have hd_tendsto : Tendsto d atTop (nhds 0) := by simpa [d] using hΔR_tendsto.const_mul _
  have hdc : ∀ n : ℕ, d n + d (n + 1) = c n := fun n ↦ by dsimp [d, c]; rw [← mul_add, hΔR_add]
  have hc_nonneg : ∀ n ≥ M₂, 0 ≤ c n := fun n _ ↦ hsign1 (n + 1) (by omega)
  have hc_anti : ∀ n ≥ M₂, c (n + 1) ≤ c n := fun n _ ↦ by
    have h2 := hsign2 (n + 1) (by omega)
    rw [Function.iterate_succ_apply', fwdDiff, pow_succ] at h2; dsimp [c]; linarith
  have hd_step : ∀ n ≥ M₂, ∀ m : ℕ, d (n + 2 * m) ≤ d n := by
    intro n hn m; induction m with
    | zero => simp
    | succ m ih =>
      have hsub : d (n + 2 * m + 2) ≤ d (n + 2 * m) := by
        linarith [hdc (n + 2 * m), hdc (n + 2 * m + 1), hc_anti (n + 2 * m) (by omega)]
      have hsub' : d (n + 2 * (m + 1)) ≤ d (n + 2 * m) := by
        simpa [Nat.mul_succ, add_assoc] using hsub
      exact hsub'.trans ih
  have hd_nonneg : ∀ n ≥ M₂, 0 ≤ d n := fun n hn ↦
    le_of_tendsto (hd_tendsto.comp (tendsto_atTop_mono (fun m ↦ by dsimp only [id]; omega)
      tendsto_id)) (Eventually.of_forall fun m ↦ hd_step n hn m)
  have hd0 : 0 ≤ d M₂ := hd_nonneg M₂ le_rfl
  have hd_le_c : d M₂ ≤ c M₂ := by linarith [hdc M₂, hd_nonneg (M₂ + 1) (Nat.le_succ M₂)]
  have habs_d : |((Δ_[1]^[M₁] R) M₂)| ≤ |((Δ_[1]^[M₁] b) (M₂ + 1))| := by
    rw [← abs_neg_one_pow_mul M₁ ((Δ_[1]^[M₁] R) M₂),
      ← abs_neg_one_pow_mul M₁ ((Δ_[1]^[M₁] b) (M₂ + 1)), abs_of_nonneg hd0,
      abs_of_nonneg (hc_nonneg M₂ le_rfl)]; exact hd_le_c
  rw [eulerAccel_alternatingPartialSum_sub_limit s L M₁ M₂, abs_mul, abs_neg_one_pow_mul, abs_pow,
    show |(-1 / 2 : ℝ)| = (2 : ℝ)⁻¹ by norm_num, inv_pow, zpow_neg, zpow_natCast]
  exact mul_le_mul_of_nonneg_left habs_d (by positivity)

/-- Closed-form geometric alternating error bound for `eulerAccel` on
`alternatingPartialSum` of $j \mapsto r^j$ ($0 \le r < 1$). -/
theorem abs_eulerAccel_geometric_alternating_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (M₁ M₂ : ℕ) :
    |eulerAccel (alternatingPartialSum (fun j ↦ r ^ j)) M₁ M₂ - (1 + r)⁻¹| ≤
      (2 : ℝ) ^ (-(M₁ : ℤ)) * (r ^ (M₂ + 1) * (1 - r) ^ M₁) := by
  have hfdiff : ∀ (k n : ℕ), (Δ_[1]^[k] (fun m : ℕ ↦ r ^ m)) n = r ^ n * (r - 1) ^ k := by
    intro k; induction k with
    | zero => intro n; simp
    | succ k ih =>
      intro n; rw [Function.iterate_succ_apply', fwdDiff, ih (n + 1), ih n, pow_succ r n,
        pow_succ (r - 1) k]; ring
  have hsign : ∀ (k n : ℕ), 0 ≤ (-1 : ℝ) ^ k * (Δ_[1]^[k] (fun m : ℕ ↦ r ^ m)) n := fun k n ↦ by
    rw [hfdiff, mul_comm ((-1 : ℝ) ^ k), mul_assoc, ← mul_pow,
      show (r - 1) * (-1 : ℝ) = 1 - r by ring]
    exact mul_nonneg (pow_nonneg hr0 n) (pow_nonneg (by linarith) k)
  have hgeom : HasSum (fun j : ℕ ↦ (-r) ^ j) (1 - (-r))⁻¹ := by
    refine hasSum_geometric_of_norm_lt_one ?_; rwa [Real.norm_eq_abs, abs_neg, abs_of_nonneg hr0]
  have hs_tendsto : Tendsto (alternatingPartialSum (fun j ↦ r ^ j)) atTop (nhds (1 + r)⁻¹) := by
    have heq : alternatingPartialSum (fun j ↦ r ^ j) =
        fun n ↦ ∑ j ∈ Finset.range (n + 1), (-r) ^ j := by
      ext n; simp_rw [alternatingPartialSum_def, ← mul_pow, neg_one_mul]
    rw [heq]; have hcomp : Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.range (n + 1), (-r) ^ j)
        atTop (nhds (1 - (-r))⁻¹) := hgeom.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    rwa [sub_neg_eq_add] at hcomp
  have hbound := abs_eulerAccel_alternatingPartialSum_sub_le (M₂ := M₂) hs_tendsto
    (fun n _ ↦ hsign M₁ n) (fun n _ ↦ hsign (M₁ + 1) n)
  rwa [hfdiff, abs_mul, abs_of_nonneg (pow_nonneg hr0 _), abs_pow,
    show |r - 1| = 1 - r from abs_sub_comm r 1 ▸ abs_of_pos (by linarith)] at hbound

end EulerBinomialAcceleration
