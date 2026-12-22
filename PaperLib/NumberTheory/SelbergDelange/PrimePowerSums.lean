module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.PrimeIdealTheorem
import TauCeti.NumberTheory.LFunctions.Mertens
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.SumPrimePow

/-!
# Prime-Power Summatory Bounds and Reciprocal Sums for Distinct Prime Factors

Elementary (under standard Lean axioms) analytic and combinatorial building blocks for the uniform
Sathe–Selberg
theorem:

1. Rational-prime bridges from `TauCeti`'s Prime Ideal Theorem and Mertens's theorem over `ℚ` to
   `Chebyshev.theta`, `Nat.primeCounting`, and `Nat.primesLE`.
2. Convergent prime series bounds for `∑_{p ≤ N} (log p) / p^2`, `∑_{p ≤ N} 1 / p^2`, and
   `∑_{p ≤ x} 1 / (p - 1)`.
3. Log-weighted sum identities and bounds on the level sets `omegaSet j N` and `sqfreeOmegaSet j N`
   of integers `1 ≤ m ≤ N` with `ω(m) = j`, together with the weighted prime-power function
   `thetaTilde x = ∑_{p^a ≤ x} a * log p`.
4. Inductive factorial-weighted bounds for the reciprocal sums `∑_{b ≤ z, sqfree, ω(b) = j} 1 / b`
   (lower bound) and `∑_{b ≤ N, ω(b) = j} 1 / b` (upper bound).

## Main declarations

- `ArithmeticFunction.theta_isEquivalent_id`,
  `ArithmeticFunction.primeCounting_floor_isEquivalent_div_log`,
  `ArithmeticFunction.exists_abs_sum_primesLE_inv_sub_log_log_le`: rational-prime PNT and Mertens
  bridges from `TauCeti`.
- `ArithmeticFunction.exists_sum_primesLE_log_div_sq_le`,
  `ArithmeticFunction.sum_primesLE_inv_sq_le_two`,
  `ArithmeticFunction.exists_sum_primesLE_inv_pred_sub_log_log_le`: convergent prime-series bounds.
- `ArithmeticFunction.omegaSet`, `ArithmeticFunction.sqfreeOmegaSet`,
  `ArithmeticFunction.thetaTilde`: level sets for `ω(m) = j` and weighted prime-power summatory
  function.
- `ArithmeticFunction.exists_thetaTilde_upper_bound`: asymptotic upper bound
  `thetaTilde x ≤ (1 + δ) * x` for large `x`.
- `ArithmeticFunction.sum_sqfreeOmegaSet_log_ge_of_theta_ge`: logarithmic lower bound for
  `sqfreeOmegaSet k ⌊y⌋₊`.
- `ArithmeticFunction.factorial_mul_sum_sqfreeOmegaSet_inv_ge`: inductive lower bound for
  `j! * ∑_{b ≤ z, sqfree, ω(b) = j} 1 / b`.
- `ArithmeticFunction.sum_omegaSet_log_le_sum_thetaTilde`: logarithmic upper bound for
  `omegaSet k ⌊y⌋₊`.
- `ArithmeticFunction.factorial_mul_sum_omegaSet_inv_le`: inductive upper bound for
  `j! * ∑_{b ≤ N, ω(b) = j} 1 / b`.

## References

* Asaf Cohen Antonir, Asaf Shapira, *An Elementary Proof of a Theorem of Hardy and Ramanujan*,
  arXiv:2207.09410 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Finset
open scoped Asymptotics Nat NumberField

namespace ArithmeticFunction

/-! ### Bridging `TauCeti` rational-prime asymptotics to `Chebyshev.theta`, `Nat.primeCounting`,
and `Nat.primesLE` -/

private lemma rat_primeSummatory_eq_sum_primesLE (f : ℕ → ℝ) (x : ℝ) :
    TauCeti.primeSummatory ℚ (fun v ↦ f (Ideal.absNorm v.asIdeal)) x =
      ∑ p ∈ Nat.primesLE ⌊x⌋₊, f p := by
  classical
  rw [TauCeti.primeSummatory_apply]
  refine Finset.sum_bij (fun v _ ↦ Ideal.absNorm v.asIdeal) ?_ ?_ ?_ ?_
  · intro v hv
    rw [TauCeti.mem_normLE] at hv
    have hp : (Ideal.absNorm v.asIdeal).Prime := by
      rw [Rat.HeightOneSpectrum.absNorm_asIdeal]
      exact Rat.HeightOneSpectrum.prime_natGenerator v
    exact Nat.mem_primesLE.mpr ⟨Nat.le_floor hv, hp⟩
  · intro v₁ _ v₂ _ h
    rw [Rat.HeightOneSpectrum.absNorm_asIdeal, Rat.HeightOneSpectrum.absNorm_asIdeal] at h
    exact (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).injective (Subtype.ext h)
  · intro p hp
    rw [Nat.mem_primesLE] at hp
    obtain ⟨v, hv⟩ := Rat.HeightOneSpectrum.exists_absNorm_eq hp.2
    refine ⟨v, ?_, hv⟩
    rw [TauCeti.mem_normLE, hv]
    have hx0 : 0 ≤ x := by
      by_contra hlt
      push Not at hlt
      have hfl : ⌊x⌋₊ = 0 := Nat.floor_eq_zero.mpr (hlt.trans zero_lt_one)
      exact hp.2.ne_zero (Nat.eq_zero_of_le_zero (hfl ▸ hp.1))
    exact (Nat.le_floor_iff hx0).mp hp.1
  · intro _ _; rfl

private lemma rat_primeTheta_eq_chebyshev_theta (x : ℝ) :
    TauCeti.primeTheta ℚ Set.univ x = Chebyshev.theta x := by
  rw [TauCeti.primeTheta_apply, Chebyshev.theta_eq_sum_primesLE, ← TauCeti.primeSummatory_apply]
  simpa [Set.indicator_univ] using rat_primeSummatory_eq_sum_primesLE (fun p ↦ Real.log (p : ℝ)) x

private lemma rat_primeCount_eq_primeCounting (x : ℝ) :
    TauCeti.primeCount ℚ Set.univ x = (Nat.primeCounting ⌊x⌋₊ : ℝ) := by
  rw [TauCeti.primeCount_apply]
  have h := rat_primeSummatory_eq_sum_primesLE (fun _ ↦ (1 : ℝ)) x
  rw [TauCeti.primeSummatory_apply] at h
  have hcard : (Nat.primesLE ⌊x⌋₊).card = Nat.primeCounting ⌊x⌋₊ := by
    rw [Nat.primesLE, Nat.primeCounting, Nat.primeCounting',
      Nat.count_eq_card_filter_range, Nat.primesBelow_eq_filter_range]
  simpa [Set.indicator_univ, hcard] using h

/-- Chebyshev's first function satisfies `Chebyshev.theta x ~ x` as `x → ∞`. -/
theorem theta_isEquivalent_id :
    Chebyshev.theta ~[atTop] (fun x : ℝ ↦ x) := by
  have h := (TauCeti.primeIdealTheorem ℚ).2.1
  rwa [show TauCeti.primeTheta ℚ Set.univ = Chebyshev.theta from
    funext rat_primeTheta_eq_chebyshev_theta] at h

/-- The prime counting function satisfies `π(⌊x⌋) ~ x / log x` as `x → ∞`. -/
theorem primeCounting_floor_isEquivalent_div_log :
    (fun x : ℝ ↦ (Nat.primeCounting ⌊x⌋₊ : ℝ)) ~[atTop] (fun x : ℝ ↦ x / Real.log x) := by
  have h := TauCeti.primeCount_univ_isEquivalent_div_log ℚ
  rwa [show TauCeti.primeCount ℚ Set.univ = (fun x : ℝ ↦ (Nat.primeCounting ⌊x⌋₊ : ℝ)) from
    funext rat_primeCount_eq_primeCounting] at h

/-- Uniform Mertens bound: there exists `B ≥ 0` such that
`|∑_{p ≤ x} 1 / p - log (log x)| ≤ B` for all `x ≥ 3`. -/
theorem exists_abs_sum_primesLE_inv_sub_log_log_le :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : ℝ, 3 ≤ x →
      |(∑ p ∈ Nat.primesLE ⌊x⌋₊, (p : ℝ)⁻¹) - Real.log (Real.log x)| ≤ B := by
  have hlim : Tendsto
      (fun x : ℝ ↦ (∑ p ∈ Nat.primesLE ⌊x⌋₊, (p : ℝ)⁻¹) - Real.log (Real.log x))
      atTop (nhds (TauCeti.LFunctions.mertensConstant ℚ)) := by
    refine (TauCeti.LFunctions.tendsto_primeSummatory_inv_absNorm_sub_log_log ℚ).congr fun x ↦ ?_
    rw [rat_primeSummatory_eq_sum_primesLE (fun p ↦ (p : ℝ)⁻¹) x]
  obtain ⟨X₀, hX₀⟩ := Metric.tendsto_atTop.mp hlim 1 zero_lt_one
  set M := max X₀ 3
  set B := (∑ p ∈ Nat.primesLE ⌊M⌋₊, (p : ℝ)⁻¹) + |Real.log (Real.log 3)| +
    |Real.log (Real.log M)| + |TauCeti.LFunctions.mertensConstant ℚ| + 1
  refine ⟨B, by positivity, fun x hx ↦ ?_⟩
  by_cases hle : M ≤ x
  · have hdist := hX₀ x ((le_max_left X₀ 3).trans hle)
    rw [Real.dist_eq] at hdist
    have htri := abs_sub_abs_le_abs_sub
      ((∑ p ∈ Nat.primesLE ⌊x⌋₊, (p : ℝ)⁻¹) - Real.log (Real.log x))
      (TauCeti.LFunctions.mertensConstant ℚ)
    have hsum_nn : 0 ≤ ∑ p ∈ Nat.primesLE ⌊M⌋₊, (p : ℝ)⁻¹ :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    linarith [abs_nonneg (Real.log (Real.log 3)), abs_nonneg (Real.log (Real.log M))]
  · push Not at hle
    have hsub : Nat.primesLE ⌊x⌋₊ ⊆ Nat.primesLE ⌊M⌋₊ := fun p hp ↦
      Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp hp).1.trans (Nat.floor_mono hle.le),
        (Nat.mem_primesLE.mp hp).2⟩
    have hsum_le : ∑ p ∈ Nat.primesLE ⌊x⌋₊, (p : ℝ)⁻¹ ≤ ∑ p ∈ Nat.primesLE ⌊M⌋₊, (p : ℝ)⁻¹ :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    have hsum_nn : 0 ≤ ∑ p ∈ Nat.primesLE ⌊x⌋₊, (p : ℝ)⁻¹ :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
    have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
    have hll_lo : Real.log (Real.log 3) ≤ Real.log (Real.log x) :=
      Real.log_le_log hlog3_pos (Real.log_le_log (by norm_num) hx)
    have hll_hi : Real.log (Real.log x) ≤ Real.log (Real.log M) :=
      Real.log_le_log hlogx_pos (Real.log_le_log (by linarith) hle.le)
    have hll_abs : |Real.log (Real.log x)| ≤ |Real.log (Real.log 3)| + |Real.log (Real.log M)| := by
      rw [abs_le]
      constructor
      · linarith [neg_abs_le (Real.log (Real.log 3)), abs_nonneg (Real.log (Real.log M))]
      · linarith [le_abs_self (Real.log (Real.log M)), abs_nonneg (Real.log (Real.log 3))]
    calc |(∑ p ∈ Nat.primesLE ⌊x⌋₊, (p : ℝ)⁻¹) - Real.log (Real.log x)|
        ≤ |∑ p ∈ Nat.primesLE ⌊x⌋₊, (p : ℝ)⁻¹| + |Real.log (Real.log x)| := abs_sub _ _
      _ = (∑ p ∈ Nat.primesLE ⌊x⌋₊, (p : ℝ)⁻¹) + |Real.log (Real.log x)| := by
          rw [abs_of_nonneg hsum_nn]
      _ ≤ B := by linarith [abs_nonneg (TauCeti.LFunctions.mertensConstant ℚ)]

/-! ### Convergent prime series bounds -/

/-- The partial sums `∑_{p ≤ N} (log p) / p^2` are uniformly bounded above. -/
theorem exists_sum_primesLE_log_div_sq_le :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, ∑ p ∈ Nat.primesLE N, Real.log (p : ℝ) / (p : ℝ) ^ 2 ≤ C := by
  have hsum : Summable (fun n : ℕ ↦ ((n : ℝ) ^ ((3 : ℝ) / 2))⁻¹) := by
    simpa using Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3 / 2)
  have hnn : ∀ n : ℕ, 0 ≤ Real.log (n : ℝ) / (n : ℝ) ^ 2 := fun n ↦ by
    rcases eq_zero_or_pos n with rfl | hn
    · simp
    · exact div_nonneg (Real.log_nonneg (by exact_mod_cast hn)) (by positivity)
  have hdom : Summable (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ) ^ 2) := by
    refine Summable.of_nonneg_of_le hnn (fun n ↦ ?_) (hsum.mul_left 2)
    rcases eq_zero_or_pos n with rfl | hn
    · simp
    · have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
      have hlog_le : Real.log (n : ℝ) ≤ 2 * (n : ℝ) ^ ((1 : ℝ) / 2) := by
        have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos ((1 : ℝ) / 2))
        rw [Real.log_rpow hn_pos] at h1; linarith
      calc Real.log (n : ℝ) / (n : ℝ) ^ 2
          ≤ (2 * (n : ℝ) ^ ((1 : ℝ) / 2)) / (n : ℝ) ^ 2 :=
            div_le_div_of_nonneg_right hlog_le (by positivity)
        _ = 2 * ((n : ℝ) ^ ((3 : ℝ) / 2))⁻¹ := by
            rw [← Real.rpow_natCast (n : ℝ) 2, Nat.cast_ofNat, mul_div_assoc]
            congr 1
            rw [div_eq_iff (Real.rpow_pos_of_pos hn_pos 2).ne', inv_mul_eq_div,
              eq_div_iff (Real.rpow_pos_of_pos hn_pos _).ne', ← Real.rpow_add hn_pos]
            norm_num
  refine ⟨(∑' n : ℕ, Real.log (n : ℝ) / (n : ℝ) ^ 2) + 1, ?_, fun N ↦ ?_⟩
  · have hts : 0 ≤ ∑' n : ℕ, Real.log (n : ℝ) / (n : ℝ) ^ 2 := tsum_nonneg hnn
    linarith
  · linarith [hdom.sum_le_tsum (Nat.primesLE N) fun n _ ↦ hnn n]

/-- Elementary telescoping bound `∑_{p ≤ N} 1 / p^2 ≤ 2`. -/
theorem sum_primesLE_inv_sq_le_two (N : ℕ) :
    ∑ p ∈ Nat.primesLE N, ((p : ℝ) ^ 2)⁻¹ ≤ 2 := by
  have himg_eq : Finset.Icc 2 (N + 2) = (Finset.range (N + 1)).image (· + 2) := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    exact ⟨fun h ↦ ⟨n - 2, by omega, by omega⟩, by rintro ⟨k, hk, rfl⟩; omega⟩
  have hsub : Nat.primesLE N ⊆ Finset.Icc 2 (N + 2) := fun p hp ↦ by
    obtain ⟨hpN, hpr⟩ := Nat.mem_primesLE.mp hp
    exact Finset.mem_Icc.mpr ⟨hpr.two_le, by omega⟩
  have htel : ∀ m : ℕ, ∑ k ∈ Finset.range m,
      ((((k + 2 : ℕ) : ℝ) - 1)⁻¹ - ((k + 2 : ℕ) : ℝ)⁻¹) = 1 - ((m + 1 : ℕ) : ℝ)⁻¹ := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, show ((m + 2 : ℕ) : ℝ) - 1 = (m + 1 : ℕ) by push_cast; ring,
        show ((m + 1 + 1 : ℕ) : ℝ) = (m + 2 : ℕ) by push_cast; ring]; ring
  calc ∑ p ∈ Nat.primesLE N, ((p : ℝ) ^ 2)⁻¹
      ≤ ∑ n ∈ Finset.Icc 2 (N + 2), ((n : ℝ) ^ 2)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    _ = ∑ k ∈ Finset.range (N + 1), (((k + 2 : ℕ) : ℝ) ^ 2)⁻¹ := by
        rw [himg_eq, Finset.sum_image fun _ _ _ _ h ↦ by omega]
    _ ≤ ∑ k ∈ Finset.range (N + 1), ((((k + 2 : ℕ) : ℝ) - 1)⁻¹ - ((k + 2 : ℕ) : ℝ)⁻¹) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have hn2 : (2 : ℝ) ≤ (k + 2 : ℕ) := by exact_mod_cast Nat.le_add_left 2 k
        have hn0 : (0 : ℝ) < (k + 2 : ℕ) := by linarith
        have hn1 : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) - 1 := by linarith
        rw [inv_sub_inv hn1.ne' hn0.ne', sub_sub_cancel, one_div]
        exact inv_anti₀ (mul_pos hn1 hn0) (by nlinarith)
    _ ≤ 2 := by
        rw [htel (N + 1)]
        linarith [show (0 : ℝ) ≤ ((N + 1 + 1 : ℕ) : ℝ)⁻¹ by positivity]

/-- Upper Mertens bound for shifted prime reciprocals: there exists `B' > 0` such that
`∑_{p ≤ x} 1 / (p - 1) ≤ log (log x) + B'` for all `x ≥ 3`. -/
theorem exists_sum_primesLE_inv_pred_sub_log_log_le :
    ∃ B' : ℝ, 0 < B' ∧ ∀ x : ℝ, 3 ≤ x →
      ∑ p ∈ Nat.primesLE ⌊x⌋₊, ((p : ℝ) - 1)⁻¹ ≤ Real.log (Real.log x) + B' := by
  obtain ⟨B, hB0, hB⟩ := exists_abs_sum_primesLE_inv_sub_log_log_le
  refine ⟨B + 5, by linarith, fun x hx ↦ ?_⟩
  have h1 := (abs_le.mp (hB x hx)).2
  have hdiff :
      ∑ p ∈ Nat.primesLE ⌊x⌋₊, ((p : ℝ) - 1)⁻¹ - ∑ p ∈ Nat.primesLE ⌊x⌋₊, (p : ℝ)⁻¹ ≤ 4 := by
    rw [← Finset.sum_sub_distrib]
    calc ∑ p ∈ Nat.primesLE ⌊x⌋₊, (((p : ℝ) - 1)⁻¹ - (p : ℝ)⁻¹)
        ≤ ∑ p ∈ Nat.primesLE ⌊x⌋₊, 2 * ((p : ℝ) ^ 2)⁻¹ := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).two_le
          have hp0 : (0 : ℝ) < p := by linarith
          have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
          rw [inv_sub_inv hp1.ne' hp0.ne', sub_sub_cancel, div_le_iff₀ (mul_pos hp1 hp0)]
          have hsq : (p : ℝ) ^ 2 ≤ 2 * ((p : ℝ) - 1) * p := by nlinarith
          have hsq_pos : (0 : ℝ) < (p : ℝ) ^ 2 := by positivity
          calc 1 = ((p : ℝ) ^ 2)⁻¹ * (p : ℝ) ^ 2 := (inv_mul_cancel₀ hsq_pos.ne').symm
            _ ≤ ((p : ℝ) ^ 2)⁻¹ * (2 * ((p : ℝ) - 1) * p) :=
                mul_le_mul_of_nonneg_left hsq (by positivity)
            _ = 2 * ((p : ℝ) ^ 2)⁻¹ * (((p : ℝ) - 1) * p) := by ring
      _ ≤ 4 := by rw [← Finset.mul_sum]; linarith [sum_primesLE_inv_sq_le_two ⌊x⌋₊]
  linarith

/-! ### Level sets for `ω(m) = j` and the weighted prime-power summatory function `thetaTilde` -/

/-- The finite set of integers `1 ≤ m ≤ N` with exactly `j` distinct prime factors. -/
noncomputable def omegaSet (j N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun m ↦ ArithmeticFunction.cardDistinctFactors m = j)

/-- Unfolded definition of `omegaSet`. -/
theorem omegaSet_def (j N : ℕ) :
    omegaSet j N =
      (Finset.Icc 1 N).filter (fun m ↦ ArithmeticFunction.cardDistinctFactors m = j) :=
  rfl

@[simp]
theorem mem_omegaSet {j N m : ℕ} :
    m ∈ omegaSet j N ↔ 1 ≤ m ∧ m ≤ N ∧ ArithmeticFunction.cardDistinctFactors m = j := by
  simp only [omegaSet, Finset.mem_filter, Finset.mem_Icc, and_assoc]

/-- The finite set of squarefree integers `1 ≤ m ≤ N` with exactly `j` distinct prime factors. -/
noncomputable def sqfreeOmegaSet (j N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun m ↦ Squarefree m ∧ ArithmeticFunction.cardDistinctFactors m = j)

/-- Unfolded definition of `sqfreeOmegaSet`. -/
theorem sqfreeOmegaSet_def (j N : ℕ) :
    sqfreeOmegaSet j N =
      (Finset.Icc 1 N).filter
        (fun m ↦ Squarefree m ∧ ArithmeticFunction.cardDistinctFactors m = j) :=
  rfl

@[simp]
theorem mem_sqfreeOmegaSet {j N m : ℕ} :
    m ∈ sqfreeOmegaSet j N ↔
      1 ≤ m ∧ m ≤ N ∧ Squarefree m ∧ ArithmeticFunction.cardDistinctFactors m = j := by
  simp only [sqfreeOmegaSet, Finset.mem_filter, Finset.mem_Icc, and_assoc]

/-- The prime-power log-weighted summatory function `∑_{p^a ≤ x, a ≥ 1} a * log p`. -/
noncomputable def thetaTilde (x : ℝ) : ℝ :=
  ∑ p ∈ Nat.primesLE ⌊x⌋₊, ∑ a ∈ Finset.Icc 1 (Nat.log p ⌊x⌋₊), (a : ℝ) * Real.log (p : ℝ)

/-- Unfolded definition of `thetaTilde`. -/
theorem thetaTilde_def (x : ℝ) :
    thetaTilde x =
      ∑ p ∈ Nat.primesLE ⌊x⌋₊,
        ∑ a ∈ Finset.Icc 1 (Nat.log p ⌊x⌋₊), (a : ℝ) * Real.log (p : ℝ) :=
  rfl

/-- `thetaTilde x` is nonnegative for all `x : ℝ`. -/
theorem thetaTilde_nonneg (x : ℝ) : 0 ≤ thetaTilde x :=
  Finset.sum_nonneg fun p hp ↦ Finset.sum_nonneg fun a _ ↦
    mul_nonneg (Nat.cast_nonneg a)
      (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_le))

/-- `thetaTilde` is monotone on `ℝ`. -/
theorem thetaTilde_mono : Monotone thetaTilde := by
  intro x₁ x₂ hx
  have hfl : ⌊x₁⌋₊ ≤ ⌊x₂⌋₊ := Nat.floor_mono hx
  have hsub_p : Nat.primesLE ⌊x₁⌋₊ ⊆ Nat.primesLE ⌊x₂⌋₊ := fun p hp ↦
    Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp hp).1.trans hfl, (Nat.mem_primesLE.mp hp).2⟩
  refine (Finset.sum_le_sum fun p hp ↦ ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg hsub_p fun p hp _ ↦
      Finset.sum_nonneg fun a _ ↦
        mul_nonneg (Nat.cast_nonneg a)
          (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_le)))
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Icc_subset_Icc_right (Nat.log_mono_right hfl)) fun a _ _ ↦
      mul_nonneg (Nat.cast_nonneg a)
        (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_le))

/-- Quantitative comparison `thetaTilde x - Chebyshev.theta x ≤ (2 / log 2) * √x * (log x)^2`. -/
theorem thetaTilde_sub_theta_le {x : ℝ} (hx : 2 ≤ x) :
    thetaTilde x - Chebyshev.theta x ≤
      2 / Real.log 2 * Real.sqrt x * (Real.log x) ^ 2 := by
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 ≤ x := by linarith
  have hfl1 : 1 ≤ ⌊x⌋₊ := (Nat.one_le_floor_iff x).mpr hx1
  have hfl0 : ⌊x⌋₊ ≠ 0 := by omega
  have htheta_eq :
      Chebyshev.theta x =
        ∑ p ∈ Nat.primesLE ⌊x⌋₊,
          ∑ a ∈ (Finset.Icc 1 (Nat.log p ⌊x⌋₊)).filter (· = 1), (a : ℝ) * Real.log (p : ℝ) := by
    rw [Chebyshev.theta_eq_sum_primesLE]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hlog_ge : 1 ≤ Nat.log p ⌊x⌋₊ :=
      Nat.log_pos (Nat.prime_of_mem_primesLE hp).one_lt (Nat.mem_primesLE.mp hp).1
    have hset : (Finset.Icc 1 (Nat.log p ⌊x⌋₊)).filter (· = 1) = {1} := by
      ext a; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]; omega
    rw [hset, Finset.sum_singleton, Nat.cast_one, one_mul]
  have hdiff_eq :
      thetaTilde x - Chebyshev.theta x =
        ∑ p ∈ Nat.primesLE ⌊x⌋₊,
          ∑ a ∈ (Finset.Icc 1 (Nat.log p ⌊x⌋₊)).filter (¬· = 1), (a : ℝ) * Real.log (p : ℝ) := by
    rw [thetaTilde, htheta_eq, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (Nat.log p ⌊x⌋₊)) (· = 1)]
    ring
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have ha_le : ∀ p ∈ Nat.primesLE ⌊x⌋₊, ∀ a ∈ Finset.Icc 1 (Nat.log p ⌊x⌋₊),
      (a : ℝ) ≤ Real.log x / Real.log 2 := by
    intro p hp a ha
    have hp_prime := Nat.prime_of_mem_primesLE hp
    have hpow_le : p ^ a ≤ ⌊x⌋₊ :=
      (Nat.pow_le_pow_right hp_prime.pos (Finset.mem_Icc.mp ha).2).trans
        (Nat.pow_log_le_self p hfl0)
    have h2pow : (2 : ℝ) ^ a ≤ x :=
      (pow_le_pow_left₀ zero_le_two (by exact_mod_cast hp_prime.two_le) a).trans
        ((by exact_mod_cast hpow_le : (p : ℝ) ^ a ≤ ⌊x⌋₊).trans (Nat.floor_le hx0))
    have hlog_le := Real.log_le_log (by positivity) h2pow
    rw [Real.log_pow] at hlog_le
    exact (le_div_iff₀ hlog2).mpr hlog_le
  have hpsi_sub :
      Chebyshev.psi x - Chebyshev.theta x =
        ∑ p ∈ Nat.primesLE ⌊x⌋₊,
          ∑ a ∈ (Finset.Icc 1 (Nat.log p ⌊x⌋₊)).filter (¬· = 1), Real.log (p : ℝ) := by
    rw [Chebyshev.psi_sub_theta_eq_sum_not_prime]
    have hIcc : (Finset.Ioc 0 ⌊x⌋₊).filter (fun n ↦ ¬n.Prime) =
        (Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ ¬n.Prime) := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc]
      exact and_congr_left fun _ ↦ ⟨fun h ↦ ⟨by omega, h.2⟩, fun h ↦ ⟨by omega, h.2⟩⟩
    rw [hIcc]
    set f : ℕ → ℝ := fun n ↦ if ¬n.Prime then ArithmeticFunction.vonMangoldt n else 0
    rw [Finset.sum_filter, Nat.sum_Icc_eq_sum_primesLE_sum_Icc_log
      (f := f) (fun n hn ↦ by simp [f, ArithmeticFunction.vonMangoldt_apply, hn])]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp_prime := Nat.prime_of_mem_primesLE hp
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    by_cases ha_eq : a = 1
    · subst ha_eq; simp [f, hp_prime]
    · have hnot_p : ¬(p ^ a).Prime := fun hpa ↦ by
        rcases hpa.eq_one_or_self_of_dvd p (dvd_pow_self p (by omega)) with h1 | hpeq
        · exact hp_prime.ne_one h1
        · have hlt : p ^ 1 < p ^ a := Nat.pow_lt_pow_right hp_prime.one_lt (by omega)
          rw [pow_one] at hlt; omega
      simp only [f, hnot_p, not_false_eq_true, ↓reduceIte, ha_eq]
      rw [ArithmeticFunction.vonMangoldt_apply_pow (by omega),
        ArithmeticFunction.vonMangoldt_apply_prime hp_prime]
  calc thetaTilde x - Chebyshev.theta x
      ≤ ∑ p ∈ Nat.primesLE ⌊x⌋₊,
          ∑ a ∈ (Finset.Icc 1 (Nat.log p ⌊x⌋₊)).filter (¬· = 1),
            (Real.log x / Real.log 2) * Real.log (p : ℝ) := by
        rw [hdiff_eq]
        exact Finset.sum_le_sum fun p hp ↦ Finset.sum_le_sum fun a ha ↦
          mul_le_mul_of_nonneg_right (ha_le p hp a (Finset.mem_filter.mp ha).1)
            (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_le))
    _ = (Real.log x / Real.log 2) * (Chebyshev.psi x - Chebyshev.theta x) := by
        rw [hpsi_sub, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
    _ ≤ (Real.log x / Real.log 2) * (2 * Real.sqrt x * Real.log x) :=
        mul_le_mul_of_nonneg_left (Chebyshev.psi_sub_theta_le hx1)
          (div_nonneg (Real.log_nonneg hx1) hlog2.le)
    _ = 2 / Real.log 2 * Real.sqrt x * (Real.log x) ^ 2 := by ring

private lemma tendsto_sqrt_atTop : Tendsto Real.sqrt atTop atTop := by
  rw [Tendsto, Filter.map_le_iff_le_comap]
  intro s hs
  obtain ⟨t, ht, hts⟩ := Filter.mem_comap.mp hs
  rw [Filter.mem_atTop_sets] at ht ⊢
  obtain ⟨b, hb⟩ := ht
  refine ⟨(max b 0) ^ 2, fun y hy ↦ hts (hb (Real.sqrt y) ?_)⟩
  exact (le_max_left b 0).trans ((Real.sqrt_sq (le_max_right b 0)).symm ▸ Real.sqrt_le_sqrt hy)

/-- For every `δ > 0`, there exists `X₁ ≥ 2` such that `thetaTilde x ≤ (1 + δ) * x` for all
`x ≥ X₁` and `thetaTilde x ≤ thetaTilde X₁` for all `x ≤ X₁`. -/
theorem exists_thetaTilde_upper_bound {δ : ℝ} (hδ : 0 < δ) :
    ∃ X₁ : ℝ, 2 ≤ X₁ ∧ (∀ x : ℝ, X₁ ≤ x → thetaTilde x ≤ (1 + δ) * x) ∧
      ∀ x : ℝ, x ≤ X₁ → thetaTilde x ≤ thetaTilde X₁ := by
  have htheta_ev : ∀ᶠ x : ℝ in atTop, Chebyshev.theta x ≤ (1 + δ / 2) * x := by
    have hlim : Tendsto (fun x : ℝ ↦ Chebyshev.theta x / x) atTop (nhds 1) := by
      refine (Asymptotics.isEquivalent_iff_tendsto_one ?_).mp theta_isEquivalent_id
      filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx using by linarith
    obtain ⟨M₁, hM₁⟩ := Metric.tendsto_atTop.mp hlim (δ / 2) (half_pos hδ)
    filter_upwards [eventually_ge_atTop (max M₁ 2)] with x hx
    have hx_pos : 0 < x := by linarith [le_max_right M₁ 2]
    have hdist := (hM₁ x ((le_max_left M₁ 2).trans hx)).le
    rw [Real.dist_eq] at hdist
    exact (div_le_iff₀ hx_pos).mp (by linarith [(abs_le.mp hdist).2])
  have herr_ev : ∀ᶠ x : ℝ in atTop,
      2 / Real.log 2 * Real.sqrt x * (Real.log x) ^ 2 ≤ (δ / 2) * x := by
    have hcomp := ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp
      tendsto_sqrt_atTop).const_mul (8 / Real.log 2)
    rw [mul_zero, Metric.tendsto_atTop] at hcomp
    obtain ⟨M₂, hM₂⟩ := hcomp (δ / 2) (half_pos hδ)
    filter_upwards [eventually_ge_atTop (max M₂ 2)] with x hx
    have hx0 : 0 < x := by linarith [le_max_right M₂ 2]
    have hdist := (hM₂ x ((le_max_left M₂ 2).trans hx)).le
    rw [Real.dist_eq, sub_zero] at hdist
    dsimp only [Function.comp_apply] at hdist
    rw [Real.log_sqrt hx0.le, one_mul, add_zero] at hdist
    have hnn : 0 ≤ 8 / Real.log 2 * ((Real.log x / 2) ^ 2 / Real.sqrt x) := by
      have : 0 < Real.log 2 := Real.log_pos one_lt_two
      positivity
    rw [abs_of_nonneg hnn] at hdist
    have hsq_sy : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0.le
    have hident :
        8 / Real.log 2 * ((Real.log x / 2) ^ 2 / Real.sqrt x) * x =
          2 / Real.log 2 * Real.sqrt x * (Real.log x) ^ 2 := by
      have hsy_ne : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx0).ne'
      have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
      field_simp
      nlinarith [hsq_sy]
    exact hident ▸ mul_le_mul_of_nonneg_right hdist hx0.le
  obtain ⟨A₁, hA₁⟩ := Filter.eventually_atTop.mp htheta_ev
  obtain ⟨A₂, hA₂⟩ := Filter.eventually_atTop.mp herr_ev
  set X := max 2 (max A₁ A₂)
  refine ⟨X, le_max_left _ _, fun x hx ↦ ?_, fun x hx ↦ thetaTilde_mono hx⟩
  linarith [hA₁ x ((le_max_left A₁ A₂).trans ((le_max_right 2 _).trans hx)),
    hA₂ x ((le_max_right A₁ A₂).trans ((le_max_right 2 _).trans hx)),
    thetaTilde_sub_theta_le ((le_max_left 2 _).trans hx)]

/-! ### Squarefree logarithmic lower bound and inductive reciprocal lower bound -/

private lemma log_eq_sum_primeFactors_of_squarefree {m : ℕ} (hm : Squarefree m) :
    Real.log (m : ℝ) = ∑ p ∈ m.primeFactors, Real.log (p : ℝ) := by
  conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hm]
  rw [Nat.cast_prod, Real.log_prod]
  intro p hp
  exact Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero

private lemma sum_sqfreeOmegaSet_log_eq (k : ℕ) (hk : 2 ≤ k) {y : ℝ} (hy : 2 ≤ y) :
    ∑ m ∈ sqfreeOmegaSet k ⌊y⌋₊, Real.log (m : ℝ) =
      ∑ b ∈ sqfreeOmegaSet (k - 1) ⌊y / 2⌋₊,
        ∑ p ∈ (Nat.primesLE ⌊y / (b : ℝ)⌋₊).filter (fun p ↦ ¬p ∣ b), Real.log (p : ℝ) := by
  have hy0 : 0 ≤ y := by linarith
  have h1 :
      ∑ m ∈ sqfreeOmegaSet k ⌊y⌋₊, Real.log (m : ℝ) =
        ∑ x ∈ (sqfreeOmegaSet k ⌊y⌋₊).sigma (fun m ↦ m.primeFactors), Real.log (x.2 : ℝ) := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    exact log_eq_sum_primeFactors_of_squarefree (mem_sqfreeOmegaSet.mp hm).2.2.1
  have h2 :
      ∑ b ∈ sqfreeOmegaSet (k - 1) ⌊y / 2⌋₊,
          ∑ p ∈ (Nat.primesLE ⌊y / (b : ℝ)⌋₊).filter (fun p ↦ ¬p ∣ b), Real.log (p : ℝ) =
        ∑ z ∈ (sqfreeOmegaSet (k - 1) ⌊y / 2⌋₊).sigma
            (fun b ↦ (Nat.primesLE ⌊y / (b : ℝ)⌋₊).filter (fun p ↦ ¬p ∣ b)),
          Real.log (z.2 : ℝ) := by
    rw [Finset.sum_sigma]
  rw [h1, h2]
  refine Finset.sum_bij (fun x _ ↦ ⟨x.1 / x.2, x.2⟩) ?_ ?_ ?_ ?_
  · rintro ⟨m, p⟩ hx
    simp only [Finset.mem_sigma, mem_sqfreeOmegaSet, Finset.mem_filter,
      Nat.mem_primeFactors, Nat.mem_primesLE] at hx ⊢
    obtain ⟨⟨hm1, hmy, hmsq, hmk⟩, hp_prime, hpm, _⟩ := hx
    set b := m / p
    have hpb : p * b = m := Nat.mul_div_cancel' hpm
    have hmsq' : Squarefree (p * b) := hpb.symm ▸ hmsq
    have hcop : p.Coprime b := Nat.coprime_of_squarefree_mul hmsq'
    have hnpb : ¬p ∣ b := fun hdiv ↦ hp_prime.ne_one (hcop.eq_one_of_dvd hdiv)
    have hb1 : 1 ≤ b := Nat.one_le_iff_ne_zero.mpr fun hbz ↦ by rw [hbz, mul_zero] at hpb; omega
    have hm_le_y : (m : ℝ) ≤ y := (Nat.le_floor_iff hy0).mp hmy
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp_prime.two_le
    have hb_le_half : (b : ℝ) ≤ y / 2 := by
      have : (2 : ℝ) * b ≤ y :=
        (mul_le_mul_of_nonneg_right hp2 (Nat.cast_nonneg b)).trans
          ((by exact_mod_cast hpb : (p : ℝ) * b = m).trans_le hm_le_y)
      linarith
    have hb_om : ArithmeticFunction.cardDistinctFactors b = k - 1 := by
      have hmul := cardDistinctFactors_mul hcop
      rw [hpb, cardDistinctFactors_apply_prime hp_prime] at hmul; omega
    have hp_le : p ≤ ⌊y / (b : ℝ)⌋₊ := by
      rw [Nat.le_floor_iff (by positivity), le_div_iff₀ (by exact_mod_cast hb1 : (0 : ℝ) < b)]
      exact (by exact_mod_cast hpb : (p : ℝ) * b = m).trans_le hm_le_y
    exact ⟨⟨hb1, (Nat.le_floor_iff (by positivity)).mpr hb_le_half, hmsq'.of_mul_right, hb_om⟩,
      ⟨hp_le, hp_prime⟩, hnpb⟩
  · rintro ⟨m₁, p₁⟩ hx₁ ⟨m₂, p₂⟩ hx₂ heq
    simp only [Sigma.mk.inj_iff] at heq
    obtain ⟨hb_eq, hp_eq⟩ := heq
    subst hp_eq
    simp only [Finset.mem_sigma, Nat.mem_primeFactors] at hx₁ hx₂
    ext
    · rw [← Nat.mul_div_cancel' hx₁.2.2.1, hb_eq, Nat.mul_div_cancel' hx₂.2.2.1]
    · rfl
  · rintro ⟨b, p⟩ hz
    simp only [Finset.mem_sigma, mem_sqfreeOmegaSet, Finset.mem_filter,
      Nat.mem_primesLE, Nat.mem_primeFactors] at hz ⊢
    obtain ⟨⟨hb1, _, hbsq, hbom⟩, ⟨hp_le, hp_prime⟩, hnpb⟩ := hz
    set m := p * b
    have hcop : p.Coprime b := hp_prime.coprime_iff_not_dvd.mpr hnpb
    have hmsq : Squarefree m := (Nat.squarefree_mul hcop).mpr ⟨hp_prime.squarefree, hbsq⟩
    have hm_ne : m ≠ 0 := mul_ne_zero hp_prime.ne_zero (by omega)
    have hmy : m ≤ ⌊y⌋₊ := by
      rw [Nat.le_floor_iff hy0]
      have hp_real : (p : ℝ) ≤ y / (b : ℝ) := (Nat.le_floor_iff (by positivity)).mp hp_le
      exact_mod_cast (le_div_iff₀ (by exact_mod_cast hb1 : (0 : ℝ) < b)).mp hp_real
    have hmom : ArithmeticFunction.cardDistinctFactors m = k := by
      have hmul := cardDistinctFactors_mul hcop
      rw [cardDistinctFactors_apply_prime hp_prime, hbom] at hmul
      exact hmul.trans (by omega)
    refine ⟨⟨m, p⟩,
      ⟨⟨Nat.one_le_iff_ne_zero.mpr hm_ne, hmy, hmsq, hmom⟩, hp_prime, dvd_mul_right p b, hm_ne⟩, ?_⟩
    ext
    · exact Nat.mul_div_cancel_left b hp_prime.pos
    · rfl
  · rintro ⟨_, _⟩ _; rfl

private lemma sum_sqfreeOmegaSet_primeFactors_log_le (j : ℕ) {y : ℝ} (hy : 2 ≤ y) :
    ∑ b ∈ sqfreeOmegaSet j ⌊y / 2⌋₊,
      ∑ p ∈ (Nat.primesLE ⌊y / (b : ℝ)⌋₊).filter (fun p ↦ p ∣ b), Real.log (p : ℝ) ≤
        y * ∑ p ∈ Nat.primesLE ⌊y⌋₊, Real.log (p : ℝ) / (p : ℝ) ^ 2 := by
  have hy0 : 0 ≤ y := by linarith
  calc ∑ b ∈ sqfreeOmegaSet j ⌊y / 2⌋₊,
          ∑ p ∈ (Nat.primesLE ⌊y / (b : ℝ)⌋₊).filter (fun p ↦ p ∣ b), Real.log (p : ℝ)
      ≤ ∑ b ∈ Finset.Icc 1 ⌊y⌋₊,
          ∑ p ∈ (Nat.primesLE ⌊y⌋₊).filter (fun p ↦ p ∣ b ∧ p ≤ ⌊y / (b : ℝ)⌋₊),
            Real.log (p : ℝ) := by
        have hsub_b : sqfreeOmegaSet j ⌊y / 2⌋₊ ⊆ Finset.Icc 1 ⌊y⌋₊ := fun b hb ↦ by
          obtain ⟨hb1, hb2, _, _⟩ := mem_sqfreeOmegaSet.mp hb
          exact Finset.mem_Icc.mpr ⟨hb1, hb2.trans (Nat.floor_mono (by linarith))⟩
        refine (Finset.sum_le_sum fun b hb ↦ ?_).trans
          (Finset.sum_le_sum_of_subset_of_nonneg hsub_b fun _ _ _ ↦
            Finset.sum_nonneg fun p hp ↦
              Real.log_nonneg (by exact_mod_cast
                (Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hp).1).one_le))
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp ↦ ?_) fun p hp _ ↦
          Real.log_nonneg (by exact_mod_cast
            (Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hp).1).one_le)
        simp only [Finset.mem_filter, Nat.mem_primesLE] at hp ⊢
        have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (mem_sqfreeOmegaSet.mp hb).1
        exact ⟨⟨hp.1.1.trans (Nat.floor_mono (div_le_self hy0 hb1)), hp.1.2⟩, hp.2, hp.1.1⟩
    _ = ∑ p ∈ Nat.primesLE ⌊y⌋₊,
          ∑ b ∈ (Finset.Icc 1 ⌊y⌋₊).filter (fun b ↦ p ∣ b ∧ p ≤ ⌊y / (b : ℝ)⌋₊),
            Real.log (p : ℝ) := by
        simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
    _ ≤ ∑ p ∈ Nat.primesLE ⌊y⌋₊, Real.log (p : ℝ) * (y / (p : ℝ) ^ 2) := by
        refine Finset.sum_le_sum fun p hp ↦ ?_
        have hprime := Nat.prime_of_mem_primesLE hp
        have hp_rpos : (0 : ℝ) < p := by exact_mod_cast hprime.pos
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        refine mul_le_mul_of_nonneg_left ?_ (Real.log_nonneg (by exact_mod_cast hprime.one_le))
        set S := (Finset.Icc 1 ⌊y⌋₊).filter (fun b ↦ p ∣ b ∧ p ≤ ⌊y / (b : ℝ)⌋₊)
        have hcard : S.card ≤ ⌊y / (p : ℝ) ^ 2⌋₊ := by
          have hinj : ∀ b₁ ∈ S, ∀ b₂ ∈ S, b₁ / p = b₂ / p → b₁ = b₂ := by
            intro b₁ hb₁ b₂ hb₂ heq
            rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp hb₁).2.1, heq,
              Nat.mul_div_cancel' (Finset.mem_filter.mp hb₂).2.1]
          have himg : S.image (fun b ↦ b / p) ⊆ Finset.Icc 1 ⌊y / (p : ℝ) ^ 2⌋₊ := by
            intro q hq
            rcases Finset.mem_image.mp hq with ⟨b, hb, rfl⟩
            simp only [S, Finset.mem_filter, Finset.mem_Icc] at hb
            have hpb : p * (b / p) = b := Nat.mul_div_cancel' hb.2.1
            have hq1 : 1 ≤ b / p := Nat.one_le_iff_ne_zero.mpr fun hqz ↦ by
              rw [hqz, mul_zero] at hpb; omega
            have hpb_le_y : (p : ℝ) * b ≤ y :=
              (le_div_iff₀ (by exact_mod_cast hb.1.1 : (0 : ℝ) < b)).mp
                ((Nat.le_floor_iff (by positivity)).mp hb.2.2)
            have hp2_q : ((b / p : ℕ) : ℝ) * (p : ℝ) ^ 2 ≤ y := by
              have hpb_r : (p : ℝ) * ((b / p : ℕ) : ℝ) = b := by exact_mod_cast hpb
              calc ((b / p : ℕ) : ℝ) * (p : ℝ) ^ 2 = (p : ℝ) * ((p : ℝ) * ((b / p : ℕ) : ℝ)) := by
                    ring
                _ = (p : ℝ) * b := by rw [hpb_r]
                _ ≤ y := hpb_le_y
            exact Finset.mem_Icc.mpr ⟨hq1, (Nat.le_floor_iff (by positivity)).mpr
              ((le_div_iff₀ (sq_pos_of_pos hp_rpos)).mpr hp2_q)⟩
          calc S.card = (S.image (fun b ↦ b / p)).card := (Finset.card_image_of_injOn hinj).symm
            _ ≤ (Finset.Icc 1 ⌊y / (p : ℝ) ^ 2⌋₊).card := Finset.card_le_card himg
            _ = ⌊y / (p : ℝ) ^ 2⌋₊ := by simp
        exact (by exact_mod_cast hcard : (S.card : ℝ) ≤ ⌊y / (p : ℝ) ^ 2⌋₊).trans
          (Nat.floor_le (by positivity))
    _ = y * ∑ p ∈ Nat.primesLE ⌊y⌋₊, Real.log (p : ℝ) / (p : ℝ) ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Logarithmic lower bound for `(sqfreeOmegaSet k ⌊y⌋₊).card * log y` in terms of the
`(k - 1)`-factor squarefree reciprocal sum. -/
theorem sum_sqfreeOmegaSet_log_ge_of_theta_ge {δ X₀ : ℝ}
    (hX₀ : 2 ≤ X₀) (htheta : ∀ x : ℝ, X₀ ≤ x → (1 - δ) * x ≤ Chebyshev.theta x)
    {C₂ : ℝ} (hC₂ : ∀ N : ℕ, ∑ p ∈ Nat.primesLE N, Real.log (p : ℝ) / (p : ℝ) ^ 2 ≤ C₂)
    {k : ℕ} (hk : 2 ≤ k) {y : ℝ} (hy : 2 * X₀ ≤ y) :
    (1 - δ) * y * (∑ b ∈ sqfreeOmegaSet (k - 1) ⌊y / X₀⌋₊, ((b : ℝ)⁻¹)) - C₂ * y ≤
      ((sqfreeOmegaSet k ⌊y⌋₊).card : ℝ) * Real.log y := by
  have hy2 : 2 ≤ y := by linarith
  have hS_le :
      ∑ m ∈ sqfreeOmegaSet k ⌊y⌋₊, Real.log (m : ℝ) ≤
        ((sqfreeOmegaSet k ⌊y⌋₊).card : ℝ) * Real.log y := by
    calc ∑ m ∈ sqfreeOmegaSet k ⌊y⌋₊, Real.log (m : ℝ)
        ≤ ∑ _ ∈ sqfreeOmegaSet k ⌊y⌋₊, Real.log y := by
          refine Finset.sum_le_sum fun m hm ↦ ?_
          obtain ⟨hm1, hm2, _, _⟩ := mem_sqfreeOmegaSet.mp hm
          exact Real.log_le_log (by exact_mod_cast hm1) ((Nat.le_floor_iff (by linarith)).mp hm2)
      _ = ((sqfreeOmegaSet k ⌊y⌋₊).card : ℝ) * Real.log y := by rw [Finset.sum_const, nsmul_eq_mul]
  have hsub : sqfreeOmegaSet (k - 1) ⌊y / X₀⌋₊ ⊆ sqfreeOmegaSet (k - 1) ⌊y / 2⌋₊ := fun b hb ↦ by
    obtain ⟨hb1, hb2, hbsq, hbom⟩ := mem_sqfreeOmegaSet.mp hb
    exact mem_sqfreeOmegaSet.mpr ⟨hb1,
      hb2.trans (Nat.floor_mono (div_le_div_of_nonneg_left (by linarith) zero_lt_two hX₀)),
      hbsq, hbom⟩
  have hS_ge :
      ∑ b ∈ sqfreeOmegaSet (k - 1) ⌊y / X₀⌋₊,
        ∑ p ∈ (Nat.primesLE ⌊y / (b : ℝ)⌋₊).filter (fun p ↦ ¬p ∣ b), Real.log (p : ℝ) ≤
          ∑ m ∈ sqfreeOmegaSet k ⌊y⌋₊, Real.log (m : ℝ) := by
    rw [sum_sqfreeOmegaSet_log_eq k hk hy2]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
      Finset.sum_nonneg fun p hp ↦ Real.log_nonneg (by exact_mod_cast
        (Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hp).1).one_le)
  have hsplit :
      ∑ b ∈ sqfreeOmegaSet (k - 1) ⌊y / X₀⌋₊,
        ∑ p ∈ (Nat.primesLE ⌊y / (b : ℝ)⌋₊).filter (fun p ↦ ¬p ∣ b), Real.log (p : ℝ) =
        (∑ b ∈ sqfreeOmegaSet (k - 1) ⌊y / X₀⌋₊, Chebyshev.theta (y / (b : ℝ))) -
        (∑ b ∈ sqfreeOmegaSet (k - 1) ⌊y / X₀⌋₊,
          ∑ p ∈ (Nat.primesLE ⌊y / (b : ℝ)⌋₊).filter (fun p ↦ p ∣ b), Real.log (p : ℝ)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Chebyshev.theta_eq_sum_primesLE,
      ← Finset.sum_filter_add_sum_filter_not (Nat.primesLE ⌊y / (b : ℝ)⌋₊) (fun p ↦ p ∣ b)]
    ring
  have hmain :
      (1 - δ) * y * (∑ b ∈ sqfreeOmegaSet (k - 1) ⌊y / X₀⌋₊, ((b : ℝ)⁻¹)) ≤
        ∑ b ∈ sqfreeOmegaSet (k - 1) ⌊y / X₀⌋₊, Chebyshev.theta (y / (b : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun b hb ↦ ?_
    obtain ⟨hb1, hb2, _, _⟩ := mem_sqfreeOmegaSet.mp hb
    have hb_pos : (0 : ℝ) < b := by exact_mod_cast hb1
    have hX₀_le : X₀ ≤ y / (b : ℝ) := by
      rw [le_div_iff₀ hb_pos, mul_comm]
      exact (le_div_iff₀ (by linarith)).mp ((Nat.le_floor_iff (by positivity)).mp hb2)
    calc (1 - δ) * y * (b : ℝ)⁻¹ = (1 - δ) * (y / (b : ℝ)) := by ring
      _ ≤ Chebyshev.theta (y / (b : ℝ)) := htheta (y / (b : ℝ)) hX₀_le
  have herr_sub :
      ∑ b ∈ sqfreeOmegaSet (k - 1) ⌊y / X₀⌋₊,
        ∑ p ∈ (Nat.primesLE ⌊y / (b : ℝ)⌋₊).filter (fun p ↦ p ∣ b), Real.log (p : ℝ) ≤
        C₂ * y := by
    calc ∑ b ∈ sqfreeOmegaSet (k - 1) ⌊y / X₀⌋₊,
            ∑ p ∈ (Nat.primesLE ⌊y / (b : ℝ)⌋₊).filter (fun p ↦ p ∣ b), Real.log (p : ℝ)
        ≤ ∑ b ∈ sqfreeOmegaSet (k - 1) ⌊y / 2⌋₊,
            ∑ p ∈ (Nat.primesLE ⌊y / (b : ℝ)⌋₊).filter (fun p ↦ p ∣ b), Real.log (p : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
            Finset.sum_nonneg fun p hp ↦ Real.log_nonneg (by exact_mod_cast
              (Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hp).1).one_le)
      _ ≤ y * ∑ p ∈ Nat.primesLE ⌊y⌋₊, Real.log (p : ℝ) / (p : ℝ) ^ 2 :=
          sum_sqfreeOmegaSet_primeFactors_log_le (k - 1) hy2
      _ ≤ C₂ * y := by linarith [mul_le_mul_of_nonneg_left (hC₂ ⌊y⌋₊) (by linarith : 0 ≤ y)]
  linarith

private noncomputable def sqfreeSmoothOmegaSet (j N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (N ^ j)).filter fun m ↦
    Squarefree m ∧ ArithmeticFunction.cardDistinctFactors m = j ∧
      ∀ p ∈ m.primeFactors, p ≤ N

private lemma sqfreeSmooth_le_pow {m j N : ℕ} (hmsq : Squarefree m)
    (hmom : ArithmeticFunction.cardDistinctFactors m = j)
    (hpf : ∀ p ∈ m.primeFactors, p ≤ N) : m ≤ N ^ j := by
  calc m = ∏ p ∈ m.primeFactors, p := (Nat.prod_primeFactors_of_squarefree hmsq).symm
    _ ≤ ∏ _ ∈ m.primeFactors, N := Finset.prod_le_prod hpf
    _ = N ^ j := by rw [Finset.prod_const, ← cardDistinctFactors_eq_card_primeFactors, hmom]

private lemma factorial_mul_sum_sqfreeSmooth_inv_le : ∀ j N : ℕ,
    (j.factorial : ℝ) * ∑ b ∈ sqfreeSmoothOmegaSet j N, (b : ℝ)⁻¹ ≤
      (∑ p ∈ Nat.primesLE N, (p : ℝ)⁻¹) ^ j
  | 0, N => by
    have hset : sqfreeSmoothOmegaSet 0 N = {1} := by
      ext m
      simp only [sqfreeSmoothOmegaSet, pow_zero, Finset.mem_filter, Finset.mem_Icc,
        Finset.mem_singleton, cardDistinctFactors_eq_zero]
      constructor
      · rintro ⟨⟨_, _⟩, _, _, _⟩; omega
      · rintro rfl; exact ⟨⟨le_rfl, le_rfl⟩, squarefree_one, le_rfl, by simp⟩
    simp [hset]
  | j + 1, N => by
    set S := (sqfreeSmoothOmegaSet (j + 1) N ×ˢ Nat.primesLE N).filter (fun mp ↦ mp.2 ∣ mp.1)
    have hstep :
        ((j + 1 : ℕ) : ℝ) * ∑ m ∈ sqfreeSmoothOmegaSet (j + 1) N, (m : ℝ)⁻¹ ≤
          (∑ b ∈ sqfreeSmoothOmegaSet j N, (b : ℝ)⁻¹) * ∑ p ∈ Nat.primesLE N, (p : ℝ)⁻¹ := by
      have hlhs :
          ((j + 1 : ℕ) : ℝ) * ∑ m ∈ sqfreeSmoothOmegaSet (j + 1) N, (m : ℝ)⁻¹ =
            ∑ mp ∈ S, (mp.1 : ℝ)⁻¹ := by
        rw [Finset.mul_sum]
        have h1 : ∑ mp ∈ S, (mp.1 : ℝ)⁻¹ =
            ∑ m ∈ sqfreeSmoothOmegaSet (j + 1) N,
              ∑ p ∈ (Nat.primesLE N).filter (fun p ↦ p ∣ m), (m : ℝ)⁻¹ := by
          simp only [S, Finset.sum_filter, Finset.sum_product]
        rw [h1]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        simp only [sqfreeSmoothOmegaSet, Finset.mem_filter, Finset.mem_Icc] at hm
        have hpf : (Nat.primesLE N).filter (fun p ↦ p ∣ m) = m.primeFactors := by
          ext p
          simp only [Finset.mem_filter, Nat.mem_primesLE, Nat.mem_primeFactors]
          exact ⟨fun ⟨⟨_, hpr⟩, hpm⟩ ↦ ⟨hpr, hpm, by omega⟩,
            fun ⟨hpr, hpm, hm0⟩ ↦ ⟨⟨hm.2.2.2 p (Nat.mem_primeFactors.mpr ⟨hpr, hpm, hm0⟩), hpr⟩,
              hpm⟩⟩
        rw [hpf, Finset.sum_const, nsmul_eq_mul, ← cardDistinctFactors_eq_card_primeFactors,
          hm.2.2.1]
      let ψ : ℕ × ℕ → ℕ × ℕ := fun mp ↦ (mp.1 / mp.2, mp.2)
      have hmaps : ∀ mp ∈ S, ψ mp ∈ sqfreeSmoothOmegaSet j N ×ˢ Nat.primesLE N := by
        rintro ⟨m, p⟩ hmp
        simp only [S, sqfreeSmoothOmegaSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
          Nat.mem_primesLE, ψ] at hmp ⊢
        obtain ⟨⟨⟨⟨hm1, _⟩, hmsq, hmom, hpf⟩, hpN, hp_pr⟩, hpm⟩ := hmp
        have hmul : p * (m / p) = m := Nat.mul_div_cancel' hpm
        have hsq' : Squarefree (p * (m / p)) := hmul.symm ▸ hmsq
        have hcop : p.Coprime (m / p) := Nat.coprime_of_squarefree_mul hsq'
        have hb1 : 1 ≤ m / p := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ by
          rw [h0, mul_zero] at hmul; omega
        have hbom : ArithmeticFunction.cardDistinctFactors (m / p) = j := by
          have hm := cardDistinctFactors_mul hcop
          rw [hmul, cardDistinctFactors_apply_prime hp_pr] at hm; omega
        have hpf_b : ∀ q ∈ (m / p).primeFactors, q ≤ N := fun q hq ↦ by
          rw [Nat.mem_primeFactors] at hq
          exact hpf q (Nat.mem_primeFactors.mpr
            ⟨hq.1, hq.2.1.trans (Nat.div_dvd_of_dvd hpm), by omega⟩)
        exact ⟨⟨⟨hb1, sqfreeSmooth_le_pow hsq'.of_mul_right hbom hpf_b⟩,
          hsq'.of_mul_right, hbom, hpf_b⟩, hpN, hp_pr⟩
      have hinj : ∀ mp₁ ∈ S, ∀ mp₂ ∈ S, ψ mp₁ = ψ mp₂ → mp₁ = mp₂ := by
        rintro ⟨m₁, p₁⟩ h₁ ⟨m₂, p₂⟩ h₂ heq
        simp only [ψ, Prod.mk.injEq] at heq
        obtain ⟨hb_eq, rfl⟩ := heq
        exact Prod.ext
          (by rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp h₁).2, hb_eq,
                Nat.mul_div_cancel' (Finset.mem_filter.mp h₂).2]) rfl
      let g : ℕ × ℕ → ℝ := fun bp ↦ (bp.1 : ℝ)⁻¹ * (bp.2 : ℝ)⁻¹
      calc ((j + 1 : ℕ) : ℝ) * ∑ m ∈ sqfreeSmoothOmegaSet (j + 1) N, (m : ℝ)⁻¹
          = ∑ mp ∈ S, g (ψ mp) := by
            rw [hlhs]
            refine Finset.sum_congr rfl fun ⟨m, p⟩ hmp ↦ ?_
            have hmul : (p : ℝ) * ((m / p : ℕ) : ℝ) = m := by
              exact_mod_cast Nat.mul_div_cancel' (Finset.mem_filter.mp hmp).2
            simp only [g, ψ, ← hmul, mul_inv, mul_comm]
        _ = ∑ bp ∈ S.image ψ, g bp := (Finset.sum_image hinj).symm
        _ ≤ ∑ bp ∈ sqfreeSmoothOmegaSet j N ×ˢ Nat.primesLE N, g bp :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps)
              fun _ _ _ ↦ by positivity
        _ = (∑ b ∈ sqfreeSmoothOmegaSet j N, (b : ℝ)⁻¹) * ∑ p ∈ Nat.primesLE N, (p : ℝ)⁻¹ := by
            simp only [g, Finset.sum_product, Finset.sum_mul]
            exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
    have ih := factorial_mul_sum_sqfreeSmooth_inv_le j N
    have hP_nn : 0 ≤ ∑ p ∈ Nat.primesLE N, (p : ℝ)⁻¹ := Finset.sum_nonneg fun _ _ ↦ by positivity
    calc ((j + 1).factorial : ℝ) * ∑ m ∈ sqfreeSmoothOmegaSet (j + 1) N, (m : ℝ)⁻¹
        = (j.factorial : ℝ) *
            (((j + 1 : ℕ) : ℝ) * ∑ m ∈ sqfreeSmoothOmegaSet (j + 1) N, (m : ℝ)⁻¹) := by
          rw [Nat.factorial_succ, Nat.cast_mul]; ring
      _ ≤ (j.factorial : ℝ) *
            ((∑ b ∈ sqfreeSmoothOmegaSet j N, (b : ℝ)⁻¹) * ∑ p ∈ Nat.primesLE N, (p : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg _)
      _ = ((j.factorial : ℝ) * ∑ b ∈ sqfreeSmoothOmegaSet j N, (b : ℝ)⁻¹) *
            ∑ p ∈ Nat.primesLE N, (p : ℝ)⁻¹ := by ring
      _ ≤ (∑ p ∈ Nat.primesLE N, (p : ℝ)⁻¹) ^ j * ∑ p ∈ Nat.primesLE N, (p : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right ih hP_nn
      _ = (∑ p ∈ Nat.primesLE N, (p : ℝ)⁻¹) ^ (j + 1) := (pow_succ _ _).symm

private lemma factorial_mul_sum_sqfreeSmooth_inv_ge : ∀ j N : ℕ,
    (∑ p ∈ Nat.primesLE N, (p : ℝ)⁻¹) ^ j -
      2 * ((j * (j - 1) : ℕ) : ℝ) * (∑ p ∈ Nat.primesLE N, (p : ℝ)⁻¹) ^ (j - 2) ≤
      (j.factorial : ℝ) * ∑ b ∈ sqfreeSmoothOmegaSet j N, (b : ℝ)⁻¹
  | 0, N => by
    have hset : sqfreeSmoothOmegaSet 0 N = {1} := by
      ext m
      simp only [sqfreeSmoothOmegaSet, pow_zero, Finset.mem_filter, Finset.mem_Icc,
        Finset.mem_singleton, cardDistinctFactors_eq_zero]
      constructor
      · rintro ⟨⟨_, _⟩, _, _, _⟩; omega
      · rintro rfl; exact ⟨⟨le_rfl, le_rfl⟩, squarefree_one, le_rfl, by simp⟩
    simp [hset]
  | 1, N => by
    have hset : sqfreeSmoothOmegaSet 1 N = Nat.primesLE N := by
      ext m
      simp only [sqfreeSmoothOmegaSet, pow_one, Finset.mem_filter, Finset.mem_Icc,
        Nat.mem_primesLE, cardDistinctFactors_eq_one_iff]
      constructor
      · rintro ⟨⟨_, hmN⟩, hsq, hpp, _⟩
        exact ⟨hmN, Nat.squarefree_and_prime_pow_iff_prime.mp ⟨hsq, hpp⟩⟩
      · rintro ⟨hmN, hpr⟩
        obtain ⟨hsq, hpp⟩ := Nat.squarefree_and_prime_pow_iff_prime.mpr hpr
        exact ⟨⟨hpr.one_le, hmN⟩, hsq, hpp, fun q hq ↦ by
          rw [hpr.primeFactors, Finset.mem_singleton] at hq; omega⟩
    simp [hset]
  | j + 2, N => by
    set P := ∑ p ∈ Nat.primesLE N, (p : ℝ)⁻¹
    have hP_nn : 0 ≤ P := Finset.sum_nonneg fun _ _ ↦ by positivity
    have hstep :
        (∑ b ∈ sqfreeSmoothOmegaSet (j + 1) N, (b : ℝ)⁻¹) * P -
          2 * ∑ d ∈ sqfreeSmoothOmegaSet j N, (d : ℝ)⁻¹ ≤
          ((j + 2 : ℕ) : ℝ) * ∑ m ∈ sqfreeSmoothOmegaSet (j + 2) N, (m : ℝ)⁻¹ := by
      have hrhs :
          ((j + 2 : ℕ) : ℝ) * ∑ m ∈ sqfreeSmoothOmegaSet (j + 2) N, (m : ℝ)⁻¹ =
            ∑ x ∈ (sqfreeSmoothOmegaSet (j + 2) N).sigma (fun m ↦ m.primeFactors),
              (x.1 : ℝ)⁻¹ := by
        rw [Finset.sum_sigma, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        simp only [sqfreeSmoothOmegaSet, Finset.mem_filter] at hm
        change ((j + 2 : ℕ) : ℝ) * (m : ℝ)⁻¹ = ∑ _ ∈ m.primeFactors, (m : ℝ)⁻¹
        rw [Finset.sum_const, nsmul_eq_mul, ← cardDistinctFactors_eq_card_primeFactors, hm.2.2.1]
      set Good := (sqfreeSmoothOmegaSet (j + 1) N ×ˢ Nat.primesLE N).filter (fun bp ↦ ¬bp.2 ∣ bp.1)
      set Bad := (sqfreeSmoothOmegaSet (j + 1) N ×ˢ Nat.primesLE N).filter (fun bp ↦ bp.2 ∣ bp.1)
      have hsplit :
          (∑ b ∈ sqfreeSmoothOmegaSet (j + 1) N, (b : ℝ)⁻¹) * P =
            ∑ bp ∈ Good, (bp.1 : ℝ)⁻¹ * (bp.2 : ℝ)⁻¹ +
            ∑ bp ∈ Bad, (bp.1 : ℝ)⁻¹ * (bp.2 : ℝ)⁻¹ := by
        have hprod :
            (∑ b ∈ sqfreeSmoothOmegaSet (j + 1) N, (b : ℝ)⁻¹) * P =
              ∑ bp ∈ sqfreeSmoothOmegaSet (j + 1) N ×ˢ Nat.primesLE N,
                (bp.1 : ℝ)⁻¹ * (bp.2 : ℝ)⁻¹ := by
          rw [Finset.sum_product, Finset.sum_mul]
          exact Finset.sum_congr rfl fun b _ ↦
            Finset.mul_sum (Nat.primesLE N) (fun p ↦ (p : ℝ)⁻¹) (b : ℝ)⁻¹
        rw [hprod, ← Finset.sum_filter_add_sum_filter_not
          (sqfreeSmoothOmegaSet (j + 1) N ×ˢ Nat.primesLE N) (fun bp ↦ bp.2 ∣ bp.1), add_comm]
      have hgood_le :
          ∑ bp ∈ Good, (bp.1 : ℝ)⁻¹ * (bp.2 : ℝ)⁻¹ ≤
            ∑ x ∈ (sqfreeSmoothOmegaSet (j + 2) N).sigma (fun m ↦ m.primeFactors),
              (x.1 : ℝ)⁻¹ := by
        let f : ℕ × ℕ → (m : ℕ) × (fun _ ↦ ℕ) m := fun bp ↦ ⟨bp.2 * bp.1, bp.2⟩
        have hmaps : ∀ bp ∈ Good, f bp ∈
            (sqfreeSmoothOmegaSet (j + 2) N).sigma (fun m ↦ m.primeFactors) := by
          rintro ⟨b, p⟩ hbp
          simp only [Good, sqfreeSmoothOmegaSet, Finset.mem_filter, Finset.mem_product,
            Finset.mem_Icc, Nat.mem_primesLE, Finset.mem_sigma, f] at hbp ⊢
          obtain ⟨⟨⟨⟨hb1, _⟩, hbsq, hbom, hpf⟩, hpN, hp_pr⟩, hnpb⟩ := hbp
          have hcop : p.Coprime b := hp_pr.coprime_iff_not_dvd.mpr hnpb
          have hmsq : Squarefree (p * b) := (Nat.squarefree_mul hcop).mpr ⟨hp_pr.squarefree, hbsq⟩
          have hmom : ArithmeticFunction.cardDistinctFactors (p * b) = j + 2 := by
            have hm := cardDistinctFactors_mul hcop
            rw [cardDistinctFactors_apply_prime hp_pr, hbom] at hm; omega
          have hpf_m : ∀ q ∈ (p * b).primeFactors, q ≤ N := fun q hq ↦ by
            rw [Nat.mem_primeFactors] at hq
            rcases hq.1.dvd_mul.mp hq.2.1 with hqp | hqb
            · rw [(Nat.prime_dvd_prime_iff_eq hq.1 hp_pr).mp hqp]; exact hpN
            · exact hpf q (Nat.mem_primeFactors.mpr ⟨hq.1, hqb, by omega⟩)
          have hne : p * b ≠ 0 := mul_ne_zero hp_pr.ne_zero (by omega)
          refine ⟨⟨⟨Nat.one_le_iff_ne_zero.mpr hne, sqfreeSmooth_le_pow hmsq hmom hpf_m⟩,
            hmsq, hmom, hpf_m⟩, Nat.mem_primeFactors.mpr ⟨hp_pr, dvd_mul_right p b, hne⟩⟩
        have hinj : ∀ bp₁ ∈ Good, ∀ bp₂ ∈ Good, f bp₁ = f bp₂ → bp₁ = bp₂ := by
          rintro ⟨b₁, p₁⟩ h₁ ⟨b₂, p₂⟩ _ heq
          simp only [f, Sigma.mk.inj_iff] at heq
          obtain ⟨hmul_eq, hp_eq⟩ := heq
          have hp_eq' : p₁ = p₂ := eq_of_heq hp_eq
          subst hp_eq'
          have hp_pos : 0 < p₁ :=
            (Nat.prime_of_mem_primesLE (Finset.mem_product.mp (Finset.mem_filter.mp h₁).1).2).pos
          exact Prod.ext (Nat.eq_of_mul_eq_mul_left hp_pos hmul_eq) rfl
        let g : (m : ℕ) × (fun _ ↦ ℕ) m → ℝ := fun x ↦ (x.1 : ℝ)⁻¹
        calc ∑ bp ∈ Good, (bp.1 : ℝ)⁻¹ * (bp.2 : ℝ)⁻¹
            = ∑ bp ∈ Good, g (f bp) := Finset.sum_congr rfl fun ⟨b, p⟩ _ ↦ by
                simp only [g, f, Nat.cast_mul, mul_inv, mul_comm]
          _ = ∑ x ∈ Good.image f, g x := (Finset.sum_image hinj).symm
          _ ≤ ∑ x ∈ (sqfreeSmoothOmegaSet (j + 2) N).sigma (fun m ↦ m.primeFactors), g x :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps)
                fun _ _ _ ↦ by positivity
      have hbad_le :
          ∑ bp ∈ Bad, (bp.1 : ℝ)⁻¹ * (bp.2 : ℝ)⁻¹ ≤
            2 * ∑ d ∈ sqfreeSmoothOmegaSet j N, (d : ℝ)⁻¹ := by
        let ψ : ℕ × ℕ → ℕ × ℕ := fun bp ↦ (bp.1 / bp.2, bp.2)
        set Target := sqfreeSmoothOmegaSet j N ×ˢ Nat.primesLE N
        have hmaps : ∀ bp ∈ Bad, ψ bp ∈ Target := by
          rintro ⟨b, p⟩ hbp
          simp only [Bad, Target, sqfreeSmoothOmegaSet, Finset.mem_filter, Finset.mem_product,
            Finset.mem_Icc, Nat.mem_primesLE, ψ] at hbp ⊢
          obtain ⟨⟨⟨⟨hb1, _⟩, hbsq, hbom, hpf⟩, hpN, hp_pr⟩, hpb⟩ := hbp
          have hmul : p * (b / p) = b := Nat.mul_div_cancel' hpb
          have hsq' : Squarefree (p * (b / p)) := hmul.symm ▸ hbsq
          have hcop : p.Coprime (b / p) := Nat.coprime_of_squarefree_mul hsq'
          have hd1 : 1 ≤ b / p := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ by
            rw [h0, mul_zero] at hmul; omega
          have hdom : ArithmeticFunction.cardDistinctFactors (b / p) = j := by
            have hm := cardDistinctFactors_mul hcop
            rw [hmul, cardDistinctFactors_apply_prime hp_pr] at hm; omega
          have hpf_d : ∀ q ∈ (b / p).primeFactors, q ≤ N := fun q hq ↦ by
            rw [Nat.mem_primeFactors] at hq
            exact hpf q (Nat.mem_primeFactors.mpr
              ⟨hq.1, hq.2.1.trans (Nat.div_dvd_of_dvd hpb), by omega⟩)
          exact ⟨⟨⟨hd1, sqfreeSmooth_le_pow hsq'.of_mul_right hdom hpf_d⟩,
            hsq'.of_mul_right, hdom, hpf_d⟩, hpN, hp_pr⟩
        have hinj : ∀ bp₁ ∈ Bad, ∀ bp₂ ∈ Bad, ψ bp₁ = ψ bp₂ → bp₁ = bp₂ := by
          rintro ⟨b₁, p₁⟩ h₁ ⟨b₂, p₂⟩ h₂ heq
          simp only [ψ, Prod.mk.injEq] at heq
          obtain ⟨hd_eq, rfl⟩ := heq
          exact Prod.ext
            (by rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp h₁).2, hd_eq,
                  Nat.mul_div_cancel' (Finset.mem_filter.mp h₂).2]) rfl
        let h : ℕ × ℕ → ℝ := fun dp ↦ (dp.1 : ℝ)⁻¹ * ((dp.2 : ℝ) ^ 2)⁻¹
        calc ∑ bp ∈ Bad, (bp.1 : ℝ)⁻¹ * (bp.2 : ℝ)⁻¹
            = ∑ bp ∈ Bad, h (ψ bp) := Finset.sum_congr rfl fun ⟨b, p⟩ hbp ↦ by
                have hmul : (p : ℝ) * ((b / p : ℕ) : ℝ) = b := by
                  exact_mod_cast Nat.mul_div_cancel' (Finset.mem_filter.mp hbp).2
                simp only [h, ψ, ← hmul]; ring
          _ = ∑ dp ∈ Bad.image ψ, h dp := (Finset.sum_image hinj).symm
          _ ≤ ∑ dp ∈ Target, h dp :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps)
                fun _ _ _ ↦ by positivity
          _ = (∑ d ∈ sqfreeSmoothOmegaSet j N, (d : ℝ)⁻¹) *
                ∑ p ∈ Nat.primesLE N, ((p : ℝ) ^ 2)⁻¹ := by
              simp only [Target, h, Finset.sum_product, Finset.sum_mul]
              exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
          _ ≤ 2 * ∑ d ∈ sqfreeSmoothOmegaSet j N, (d : ℝ)⁻¹ := by
              have hnn : 0 ≤ ∑ d ∈ sqfreeSmoothOmegaSet j N, (d : ℝ)⁻¹ :=
                Finset.sum_nonneg fun _ _ ↦ by positivity
              linarith [mul_le_mul_of_nonneg_left (sum_primesLE_inv_sq_le_two N) hnn]
      linarith
    have ih1 := factorial_mul_sum_sqfreeSmooth_inv_ge (j + 1) N
    have hup := factorial_mul_sum_sqfreeSmooth_inv_le j N
    have hstep_fac :
        ((j + 1).factorial : ℝ) * (∑ b ∈ sqfreeSmoothOmegaSet (j + 1) N, (b : ℝ)⁻¹) * P -
          2 * ((j + 1 : ℕ) : ℝ) * ((j.factorial : ℝ) * ∑ d ∈ sqfreeSmoothOmegaSet j N, (d : ℝ)⁻¹) ≤
          ((j + 2).factorial : ℝ) * ∑ m ∈ sqfreeSmoothOmegaSet (j + 2) N, (m : ℝ)⁻¹ := by
      have hmul := mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg (j + 1).factorial)
      have hfac1 : ((j + 2).factorial : ℝ) = ((j + 1).factorial : ℝ) * ((j + 2 : ℕ) : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul]; ring
      have hfac2 : ((j + 1).factorial : ℝ) = ((j + 1 : ℕ) : ℝ) * (j.factorial : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
      calc ((j + 1).factorial : ℝ) * (∑ b ∈ sqfreeSmoothOmegaSet (j + 1) N, (b : ℝ)⁻¹) * P -
            2 * ((j + 1 : ℕ) : ℝ) * ((j.factorial : ℝ) * ∑ d ∈ sqfreeSmoothOmegaSet j N, (d : ℝ)⁻¹)
          = ((j + 1).factorial : ℝ) *
              ((∑ b ∈ sqfreeSmoothOmegaSet (j + 1) N, (b : ℝ)⁻¹) * P -
                2 * ∑ d ∈ sqfreeSmoothOmegaSet j N, (d : ℝ)⁻¹) := by
            rw [hfac2]; ring
        _ ≤ ((j + 1).factorial : ℝ) *
              (((j + 2 : ℕ) : ℝ) * ∑ m ∈ sqfreeSmoothOmegaSet (j + 2) N, (m : ℝ)⁻¹) := hmul
        _ = ((j + 2).factorial : ℝ) * ∑ m ∈ sqfreeSmoothOmegaSet (j + 2) N, (m : ℝ)⁻¹ := by
            rw [hfac1]; ring
    have hterm1 :
        P ^ (j + 2) - 2 * (((j + 1) * j : ℕ) : ℝ) * P ^ j ≤
          ((j + 1).factorial : ℝ) * (∑ b ∈ sqfreeSmoothOmegaSet (j + 1) N, (b : ℝ)⁻¹) * P := by
      have hmul := mul_le_mul_of_nonneg_right ih1 hP_nn
      cases j with
      | zero =>
        simp only [Nat.zero_add, Nat.sub_self, mul_zero, Nat.cast_zero, zero_mul, sub_zero,
          pow_one] at hmul ⊢
        simpa [pow_two] using hmul
      | succ j' =>
        have hsub1 : j' + 1 + 1 - 1 = j' + 1 := by omega
        have hsub2 : j' + 1 + 1 - 2 = j' := by omega
        rw [hsub1, hsub2] at hmul
        calc P ^ (j' + 1 + 2) - 2 * (((j' + 1 + 1) * (j' + 1) : ℕ) : ℝ) * P ^ (j' + 1)
            = (P ^ (j' + 1 + 1) - 2 * (((j' + 1 + 1) * (j' + 1) : ℕ) : ℝ) * P ^ j') * P := by
              rw [sub_mul, ← pow_succ, mul_assoc (2 * (((j' + 1 + 1) * (j' + 1) : ℕ) : ℝ)),
                ← pow_succ]
          _ ≤ ((j' + 1 + 1).factorial : ℝ) *
                (∑ b ∈ sqfreeSmoothOmegaSet (j' + 1 + 1) N, (b : ℝ)⁻¹) * P := by
              simpa [mul_assoc] using hmul
    have hterm2 :
        2 * ((j + 1 : ℕ) : ℝ) * ((j.factorial : ℝ) * ∑ d ∈ sqfreeSmoothOmegaSet j N, (d : ℝ)⁻¹) ≤
          2 * ((j + 1 : ℕ) : ℝ) * P ^ j :=
      mul_le_mul_of_nonneg_left hup (by positivity)
    have hcoeff :
        (((j + 1) * j : ℕ) : ℝ) + ((j + 1 : ℕ) : ℝ) ≤ (((j + 2) * (j + 1) : ℕ) : ℝ) := by
      push_cast; nlinarith
    have hcomb :
        2 * (((j + 1) * j : ℕ) : ℝ) * P ^ j + 2 * ((j + 1 : ℕ) : ℝ) * P ^ j ≤
          2 * (((j + 2) * (j + 1) : ℕ) : ℝ) * P ^ j := by
      have : 2 * ((((j + 1) * j : ℕ) : ℝ) + ((j + 1 : ℕ) : ℝ)) * P ^ j ≤
          2 * (((j + 2) * (j + 1) : ℕ) : ℝ) * P ^ j :=
        mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hP_nn j)
      linarith
    have hsub1 : j + 2 - 1 = j + 1 := by omega
    have hsub2 : j + 2 - 2 = j := by omega
    rw [hsub1, hsub2]
    linarith

/-- Lower bound for the factorial-weighted reciprocal sum over squarefree integers with `j`
distinct prime factors up to `z`, evaluated at the `j`-th root truncation `w = z ^ (1 / j)`. -/
theorem factorial_mul_sum_sqfreeOmegaSet_inv_ge {j : ℕ} (hj : 1 ≤ j) {z : ℝ} (hz : 1 ≤ z) :
    (∑ p ∈ Nat.primesLE ⌊z ^ ((j : ℝ)⁻¹)⌋₊, (p : ℝ)⁻¹) ^ j -
      2 * ((j * (j - 1) : ℕ) : ℝ) *
        (∑ p ∈ Nat.primesLE ⌊z ^ ((j : ℝ)⁻¹)⌋₊, (p : ℝ)⁻¹) ^ (j - 2) ≤
      (j.factorial : ℝ) * ∑ b ∈ sqfreeOmegaSet j ⌊z⌋₊, (b : ℝ)⁻¹ := by
  set w := z ^ ((j : ℝ)⁻¹)
  set N := ⌊w⌋₊
  have hw0 : 0 ≤ w := Real.rpow_nonneg (by linarith) _
  have hN_pow : (N : ℝ) ^ j ≤ z := by
    calc (N : ℝ) ^ j ≤ w ^ j := pow_le_pow_left₀ (Nat.cast_nonneg N) (Nat.floor_le hw0) j
      _ = w ^ (j : ℝ) := (Real.rpow_natCast w j).symm
      _ = z := by
          rw [← Real.rpow_mul (by linarith), inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)),
            Real.rpow_one]
  have hsub : sqfreeSmoothOmegaSet j N ⊆ sqfreeOmegaSet j ⌊z⌋₊ := fun b hb ↦ by
    simp only [sqfreeSmoothOmegaSet, Finset.mem_filter, Finset.mem_Icc] at hb
    have hbz : b ≤ ⌊z⌋₊ := (Nat.le_floor_iff (by linarith)).mpr
      ((by exact_mod_cast hb.1.2 : (b : ℝ) ≤ (N : ℝ) ^ j).trans hN_pow)
    exact mem_sqfreeOmegaSet.mpr ⟨hb.1.1, hbz, hb.2.1, hb.2.2.1⟩
  calc (∑ p ∈ Nat.primesLE N, (p : ℝ)⁻¹) ^ j -
        2 * ((j * (j - 1) : ℕ) : ℝ) * (∑ p ∈ Nat.primesLE N, (p : ℝ)⁻¹) ^ (j - 2)
      ≤ (j.factorial : ℝ) * ∑ b ∈ sqfreeSmoothOmegaSet j N, (b : ℝ)⁻¹ :=
        factorial_mul_sum_sqfreeSmooth_inv_ge j N
    _ ≤ (j.factorial : ℝ) * ∑ b ∈ sqfreeOmegaSet j ⌊z⌋₊, (b : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity)
          (Nat.cast_nonneg _)

/-! ### General logarithmic upper bound and inductive reciprocal upper bound -/

private lemma log_eq_sum_primeFactors_factorization {m : ℕ} (hm : m ≠ 0) :
    Real.log (m : ℝ) =
      ∑ p ∈ m.primeFactors, (m.factorization p : ℝ) * Real.log (p : ℝ) := by
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hm]
  rw [Finsupp.prod, Nat.support_factorization, Nat.cast_prod, Real.log_prod]
  · refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Nat.cast_pow, Real.log_pow]
  · intro p hp
    exact Nat.cast_ne_zero.mpr (pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero)

/-- Logarithmic upper bound for `omegaSet k ⌊y⌋₊` via prime-power extraction `m = p^a * b`. -/
theorem sum_omegaSet_log_le_sum_thetaTilde (k : ℕ) (hk : 2 ≤ k) {y : ℝ} (hy : 2 ≤ y) :
    ∑ m ∈ omegaSet k ⌊y⌋₊, Real.log (m : ℝ) ≤
      ∑ b ∈ omegaSet (k - 1) ⌊y / 2⌋₊, thetaTilde (y / (b : ℝ)) := by
  have hy0 : 0 ≤ y := by linarith
  have h1 :
      ∑ m ∈ omegaSet k ⌊y⌋₊, Real.log (m : ℝ) =
        ∑ x ∈ (omegaSet k ⌊y⌋₊).sigma (fun m ↦ m.primeFactors),
          ((x.1.factorization x.2 : ℝ) * Real.log (x.2 : ℝ)) := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    exact log_eq_sum_primeFactors_factorization (by have := (mem_omegaSet.mp hm).1; omega)
  set Target : Finset (ℕ × ℕ × ℕ) :=
    (omegaSet (k - 1) ⌊y / 2⌋₊).biUnion fun b ↦
      ({b} : Finset ℕ) ×ˢ
        ((Nat.primesLE ⌊y / (b : ℝ)⌋₊).biUnion fun p ↦
          ({p} : Finset ℕ) ×ˢ Finset.Icc 1 (Nat.log p ⌊y / (b : ℝ)⌋₊))
  have hmem_T : ∀ b p a : ℕ, (b, p, a) ∈ Target ↔
      b ∈ omegaSet (k - 1) ⌊y / 2⌋₊ ∧ p ∈ Nat.primesLE ⌊y / (b : ℝ)⌋₊ ∧
        a ∈ Finset.Icc 1 (Nat.log p ⌊y / (b : ℝ)⌋₊) := fun b p a ↦ by simp [Target]
  have h2 :
      ∑ b ∈ omegaSet (k - 1) ⌊y / 2⌋₊, thetaTilde (y / (b : ℝ)) =
        ∑ z ∈ Target, (z.2.2 : ℝ) * Real.log (z.2.1 : ℝ) := by
    simp only [Target, thetaTilde]
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Finset.sum_product, Finset.sum_singleton, Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Finset.sum_product, Finset.sum_singleton]
      · intro p₁ _ p₂ _ hne
        refine Finset.disjoint_left.mpr fun z hz₁ hz₂ ↦ hne ?_
        exact (Finset.mem_singleton.mp (Finset.mem_product.mp hz₁).1).symm.trans
          (Finset.mem_singleton.mp (Finset.mem_product.mp hz₂).1)
    · intro b₁ _ b₂ _ hne
      refine Finset.disjoint_left.mpr fun z hz₁ hz₂ ↦ hne ?_
      exact (Finset.mem_singleton.mp (Finset.mem_product.mp hz₁).1).symm.trans
        (Finset.mem_singleton.mp (Finset.mem_product.mp hz₂).1)
  rw [h1, h2]
  let f : (m : ℕ) × (fun _ ↦ ℕ) m → ℕ × ℕ × ℕ :=
    fun x ↦ (ordCompl[x.2] x.1, x.2, x.1.factorization x.2)
  have hmaps : ∀ x ∈ (omegaSet k ⌊y⌋₊).sigma (fun m ↦ m.primeFactors), f x ∈ Target := by
    rintro ⟨m, p⟩ hx
    simp only [Finset.mem_sigma, mem_omegaSet, Nat.mem_primeFactors, f] at hx ⊢
    rw [hmem_T]
    obtain ⟨⟨_, hmy, hmk⟩, hp_prime, hpm, hm0⟩ := hx
    set a := m.factorization p
    set b := ordCompl[p] m
    have ha_pos : 1 ≤ a := (hp_prime.dvd_iff_one_le_factorization hm0).mp hpm
    have hmul : p ^ a * b = m := Nat.ordProj_mul_ordCompl_eq_self m p
    have hb_pos : 1 ≤ b := Nat.ordCompl_pos p hm0
    have hm_le_y : (m : ℝ) ≤ y := (Nat.le_floor_iff hy0).mp hmy
    have hpa_ge_2 : (2 : ℝ) ≤ (p : ℝ) ^ a :=
      (pow_one (2 : ℝ) ▸ pow_le_pow_right₀ one_le_two ha_pos).trans
        (pow_le_pow_left₀ zero_le_two (by exact_mod_cast hp_prime.two_le) a)
    have hb_le_half : (b : ℝ) ≤ y / 2 := by
      have : (2 : ℝ) * b ≤ y :=
        (mul_le_mul_of_nonneg_right hpa_ge_2 (Nat.cast_nonneg b)).trans
          ((by exact_mod_cast hmul : (p : ℝ) ^ a * b = m).trans_le hm_le_y)
      linarith
    have hb_om : ArithmeticFunction.cardDistinctFactors b = k - 1 := by
      have hom_mul := cardDistinctFactors_mul ((Nat.coprime_ordCompl hp_prime hm0).pow_left a)
      change ArithmeticFunction.cardDistinctFactors (p ^ a * b) =
        ArithmeticFunction.cardDistinctFactors (p ^ a) +
          ArithmeticFunction.cardDistinctFactors b at hom_mul
      rw [hmul, hmk, cardDistinctFactors_apply_prime_pow hp_prime (by omega)] at hom_mul
      omega
    have hpa_le_yb : p ^ a ≤ ⌊y / (b : ℝ)⌋₊ := by
      rw [Nat.le_floor_iff (by positivity), le_div_iff₀ (by exact_mod_cast hb_pos : (0 : ℝ) < b)]
      exact (by exact_mod_cast hmul : ((p ^ a : ℕ) : ℝ) * b = m).trans_le hm_le_y
    exact ⟨mem_omegaSet.mpr ⟨hb_pos, (Nat.le_floor_iff (by positivity)).mpr hb_le_half, hb_om⟩,
      Nat.mem_primesLE.mpr ⟨(Nat.le_self_pow (by omega) p).trans hpa_le_yb, hp_prime⟩,
      Finset.mem_Icc.mpr ⟨ha_pos, Nat.le_log_of_pow_le hp_prime.one_lt hpa_le_yb⟩⟩
  have hinj : ∀ x₁ ∈ (omegaSet k ⌊y⌋₊).sigma (fun m ↦ m.primeFactors),
      ∀ x₂ ∈ (omegaSet k ⌊y⌋₊).sigma (fun m ↦ m.primeFactors), f x₁ = f x₂ → x₁ = x₂ := by
    rintro ⟨m₁, p₁⟩ _ ⟨m₂, p₂⟩ _ heq
    simp only [f, Prod.mk.injEq] at heq
    obtain ⟨hb_eq, hp_eq, ha_eq⟩ := heq
    subst hp_eq
    have hm_eq : m₁ = m₂ := by
      have h1' := Nat.ordProj_mul_ordCompl_eq_self m₁ p₁
      have h2' := Nat.ordProj_mul_ordCompl_eq_self m₂ p₁
      change p₁ ^ m₁.factorization p₁ * ordCompl[p₁] m₁ = m₁ at h1'
      change p₁ ^ m₂.factorization p₁ * ordCompl[p₁] m₂ = m₂ at h2'
      rw [← h1', ← h2', hb_eq, ha_eq]
    ext <;> [exact hm_eq; rfl]
  let g : ℕ × ℕ × ℕ → ℝ := fun z ↦ (z.2.2 : ℝ) * Real.log (z.2.1 : ℝ)
  calc ∑ x ∈ (omegaSet k ⌊y⌋₊).sigma (fun m ↦ m.primeFactors),
          ((x.1.factorization x.2 : ℝ) * Real.log (x.2 : ℝ))
      = ∑ x ∈ (omegaSet k ⌊y⌋₊).sigma (fun m ↦ m.primeFactors), g (f x) := rfl
    _ = ∑ z ∈ ((omegaSet k ⌊y⌋₊).sigma (fun m ↦ m.primeFactors)).image f, g z :=
        (Finset.sum_image hinj).symm
    _ ≤ ∑ z ∈ Target, g z := by
        refine Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.image_subset_iff.mpr hmaps) fun ⟨b, p, a⟩ hz _ ↦ ?_
        have hp := (hmem_T b p a).mp hz
        exact mul_nonneg (Nat.cast_nonneg _)
          (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesLE hp.2.1).one_le))

private lemma sum_Icc_inv_pow_le_inv_pred {p M : ℕ} (hp : 2 ≤ p) :
    ∑ a ∈ Finset.Icc 1 M, ((p : ℝ) ^ a)⁻¹ ≤ ((p : ℝ) - 1)⁻¹ := by
  have hp_r : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hp_pos : (0 : ℝ) < p := by linarith
  have htel : ∀ m : ℕ,
      ((p : ℝ) - 1) * ∑ k ∈ Finset.range m, ((p : ℝ) ^ (k + 1))⁻¹ = 1 - ((p : ℝ) ^ m)⁻¹ := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ, mul_inv]
      have hp_ne : (p : ℝ) ≠ 0 := hp_pos.ne'
      have hpow_ne : (p : ℝ) ^ m ≠ 0 := pow_ne_zero m hp_ne
      field_simp; ring
  have hbij : ∑ a ∈ Finset.Icc 1 M, ((p : ℝ) ^ a)⁻¹ =
      ∑ k ∈ Finset.range M, ((p : ℝ) ^ (k + 1))⁻¹ := by
    have himg : Finset.Icc 1 M = (Finset.range M).image (· + 1) := by
      ext a; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      exact ⟨fun h ↦ ⟨a - 1, by omega, by omega⟩, by rintro ⟨k, hk, rfl⟩; omega⟩
    rw [himg, Finset.sum_image fun _ _ _ _ h ↦ by omega]
  rw [hbij, ← mul_le_mul_iff_right₀ hp1_pos, htel M, mul_inv_cancel₀ hp1_pos.ne']
  linarith [show (0 : ℝ) ≤ ((p : ℝ) ^ M)⁻¹ by positivity]

/-- Inductive upper bound `j! * ∑_{b ≤ N, ω(b) = j} 1 / b ≤ (∑_{p ≤ N} 1 / (p - 1)) ^ j`. -/
theorem factorial_mul_sum_omegaSet_inv_le : ∀ j N : ℕ,
    (j.factorial : ℝ) * ∑ b ∈ omegaSet j N, (b : ℝ)⁻¹ ≤
      (∑ p ∈ Nat.primesLE N, ((p : ℝ) - 1)⁻¹) ^ j
  | 0, N => by
    rcases eq_zero_or_pos N with rfl | hN
    · simp [omegaSet]
    · have hset : omegaSet 0 N = {1} := by
        ext m; simp only [mem_omegaSet, Finset.mem_singleton, cardDistinctFactors_eq_zero]; omega
      simp [hset]
  | j + 1, N => by
    have hstep :
        ((j + 1 : ℕ) : ℝ) * ∑ m ∈ omegaSet (j + 1) N, (m : ℝ)⁻¹ ≤
          (∑ b ∈ omegaSet j N, (b : ℝ)⁻¹) * ∑ p ∈ Nat.primesLE N, ((p : ℝ) - 1)⁻¹ := by
      have hlhs :
          ((j + 1 : ℕ) : ℝ) * ∑ m ∈ omegaSet (j + 1) N, (m : ℝ)⁻¹ =
            ∑ x ∈ (omegaSet (j + 1) N).sigma (fun m ↦ m.primeFactors), (x.1 : ℝ)⁻¹ := by
        rw [Finset.sum_sigma, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        change ((j + 1 : ℕ) : ℝ) * (m : ℝ)⁻¹ = ∑ _ ∈ m.primeFactors, (m : ℝ)⁻¹
        rw [Finset.sum_const, nsmul_eq_mul, ← cardDistinctFactors_eq_card_primeFactors,
          (mem_omegaSet.mp hm).2.2]
      set Target : Finset (ℕ × ℕ × ℕ) :=
        omegaSet j N ×ˢ (Nat.primesLE N ×ˢ Finset.Icc 1 N)
      let ψ : (m : ℕ) × (fun _ ↦ ℕ) m → ℕ × ℕ × ℕ :=
        fun x ↦ (ordCompl[x.2] x.1, x.2, x.1.factorization x.2)
      have hmaps :
          ∀ x ∈ (omegaSet (j + 1) N).sigma (fun m ↦ m.primeFactors), ψ x ∈ Target := by
        rintro ⟨m, p⟩ hx
        simp only [Finset.mem_sigma, mem_omegaSet, Nat.mem_primeFactors, Target,
          Finset.mem_product, Nat.mem_primesLE, Finset.mem_Icc, ψ] at hx ⊢
        obtain ⟨⟨_, hmN, hmj⟩, hp_prime, hpm, hm0⟩ := hx
        have ha1 : 1 ≤ m.factorization p := (hp_prime.dvd_iff_one_le_factorization hm0).mp hpm
        have hmul : p ^ (m.factorization p) * ordCompl[p] m = m :=
          Nat.ordProj_mul_ordCompl_eq_self m p
        have hbom : ArithmeticFunction.cardDistinctFactors (ordCompl[p] m) = j := by
          have hom_mul := cardDistinctFactors_mul
            ((Nat.coprime_ordCompl hp_prime hm0).pow_left (m.factorization p))
          rw [hmul, cardDistinctFactors_apply_prime_pow hp_prime (by omega)] at hom_mul; omega
        have haN : m.factorization p ≤ N := by
          have hlt : m.factorization p < 2 ^ (m.factorization p) := Nat.lt_two_pow_self
          have hpow_le : 2 ^ (m.factorization p) ≤ m :=
            (Nat.pow_le_pow_left hp_prime.two_le _).trans
              (Nat.le_of_dvd (by omega) (Nat.ordProj_dvd m p))
          omega
        exact ⟨⟨Nat.ordCompl_pos p hm0, (Nat.ordCompl_le m p).trans hmN, hbom⟩,
          ⟨(Nat.le_of_dvd (by omega) hpm).trans hmN, hp_prime⟩, ha1, haN⟩
      have hinj :
          ∀ x₁ ∈ (omegaSet (j + 1) N).sigma (fun m ↦ m.primeFactors),
            ∀ x₂ ∈ (omegaSet (j + 1) N).sigma (fun m ↦ m.primeFactors),
              ψ x₁ = ψ x₂ → x₁ = x₂ := by
        rintro ⟨m₁, p₁⟩ _ ⟨m₂, p₂⟩ _ heq
        simp only [ψ, Prod.mk.injEq] at heq
        obtain ⟨hb_eq, hp_eq, ha_eq⟩ := heq
        subst hp_eq
        have hm_eq : m₁ = m₂ := by
          have h1' := Nat.ordProj_mul_ordCompl_eq_self m₁ p₁
          have h2' := Nat.ordProj_mul_ordCompl_eq_self m₂ p₁
          change p₁ ^ m₁.factorization p₁ * ordCompl[p₁] m₁ = m₁ at h1'
          change p₁ ^ m₂.factorization p₁ * ordCompl[p₁] m₂ = m₂ at h2'
          rw [← h1', ← h2', hb_eq, ha_eq]
        ext <;> [exact hm_eq; rfl]
      let g : ℕ × ℕ × ℕ → ℝ := fun z ↦ (z.1 : ℝ)⁻¹ * ((z.2.1 : ℝ) ^ z.2.2)⁻¹
      have hval_eq :
          ∀ x ∈ (omegaSet (j + 1) N).sigma (fun m ↦ m.primeFactors), (x.1 : ℝ)⁻¹ = g (ψ x) := by
        rintro ⟨m, p⟩ _
        set b := ordCompl[p] m
        have hmul : p ^ (m.factorization p) * b = m := Nat.ordProj_mul_ordCompl_eq_self m p
        have hmul_r : (p : ℝ) ^ (m.factorization p) * (b : ℝ) = (m : ℝ) := by exact_mod_cast hmul
        change (m : ℝ)⁻¹ = (b : ℝ)⁻¹ * ((p : ℝ) ^ (m.factorization p))⁻¹
        rw [← hmul_r, mul_inv, mul_comm]
      calc ((j + 1 : ℕ) : ℝ) * ∑ m ∈ omegaSet (j + 1) N, (m : ℝ)⁻¹
          = ∑ x ∈ (omegaSet (j + 1) N).sigma (fun m ↦ m.primeFactors), g (ψ x) := by
            rw [hlhs]; exact Finset.sum_congr rfl hval_eq
        _ = ∑ z ∈ ((omegaSet (j + 1) N).sigma (fun m ↦ m.primeFactors)).image ψ, g z :=
            (Finset.sum_image hinj).symm
        _ ≤ ∑ z ∈ Target, g z :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps)
              fun _ _ _ ↦ by positivity
        _ = (∑ b ∈ omegaSet j N, (b : ℝ)⁻¹) *
              ∑ p ∈ Nat.primesLE N, ∑ a ∈ Finset.Icc 1 N, ((p : ℝ) ^ a)⁻¹ := by
            simp only [Target, g]
            rw [Finset.sum_product, Finset.sum_mul]
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            rw [Finset.sum_product, Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            exact (Finset.mul_sum (Finset.Icc 1 N) (fun a ↦ ((p : ℝ) ^ a)⁻¹) (b : ℝ)⁻¹).symm
        _ ≤ (∑ b ∈ omegaSet j N, (b : ℝ)⁻¹) * ∑ p ∈ Nat.primesLE N, ((p : ℝ) - 1)⁻¹ := by
            refine mul_le_mul_of_nonneg_left ?_ (Finset.sum_nonneg fun _ _ ↦ by positivity)
            exact Finset.sum_le_sum fun p hp ↦
              sum_Icc_inv_pow_le_inv_pred (Nat.prime_of_mem_primesLE hp).two_le
    have ih := factorial_mul_sum_omegaSet_inv_le j N
    have hP_nn : 0 ≤ ∑ p ∈ Nat.primesLE N, ((p : ℝ) - 1)⁻¹ := by
      refine Finset.sum_nonneg fun p hp ↦ ?_
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).two_le
      have : (0 : ℝ) ≤ (p : ℝ) - 1 := by linarith
      positivity
    calc ((j + 1).factorial : ℝ) * ∑ m ∈ omegaSet (j + 1) N, (m : ℝ)⁻¹
        = (j.factorial : ℝ) * (((j + 1 : ℕ) : ℝ) * ∑ m ∈ omegaSet (j + 1) N, (m : ℝ)⁻¹) := by
          rw [Nat.factorial_succ, Nat.cast_mul]; ring
      _ ≤ (j.factorial : ℝ) *
            ((∑ b ∈ omegaSet j N, (b : ℝ)⁻¹) * ∑ p ∈ Nat.primesLE N, ((p : ℝ) - 1)⁻¹) :=
          mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg _)
      _ = ((j.factorial : ℝ) * ∑ b ∈ omegaSet j N, (b : ℝ)⁻¹) *
            ∑ p ∈ Nat.primesLE N, ((p : ℝ) - 1)⁻¹ := by ring
      _ ≤ (∑ p ∈ Nat.primesLE N, ((p : ℝ) - 1)⁻¹) ^ j *
            ∑ p ∈ Nat.primesLE N, ((p : ℝ) - 1)⁻¹ :=
          mul_le_mul_of_nonneg_right ih hP_nn
      _ = (∑ p ∈ Nat.primesLE N, ((p : ℝ) - 1)⁻¹) ^ (j + 1) := (pow_succ _ _).symm

end ArithmeticFunction
