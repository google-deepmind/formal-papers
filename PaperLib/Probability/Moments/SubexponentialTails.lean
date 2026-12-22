module

public import TauCeti.Probability.Moments.SubExponential

/-!
# Log-Subexponential Tails and Super-Polynomial Moment Growth

Formalizes the equivalence between log-stretched subexponential tail decay and exponential-power
moment growth for real random variables (Tao, *Topics in Random Matrix Theory*),
together with its bridge to Vershynin subexponential MGFs
(`TauCeti.Probability.HasSubexponentialMGF`) and concrete positive and negative witnesses:

1. **Predicates and equivalent characterizations**:
   - `ProbabilityTheory.HasLogSubexponentialTail X P`: there exist $a, b > 0$ and $\beta > 1$ such
     that $P(|X| \ge t) \le a \exp(-b (\log t)^\beta)$ for all $t \ge 1$.
   - `ProbabilityTheory.HasExpPowerMomentBound X P`: there exists $C > 0$ such that
     $\mathbb{E}[|X|^k] \le \exp(C k^C)$ for every positive integer $k \ge 1$ (proved equivalent to
     both the `lintegral` and Bochner `Integrable` + `integral` formulations).
2. **Main equivalence (`hasLogSubexponentialTail_iff_hasExpPowerMomentBound`)**:
   - Forward direction: logarithmic shell decomposition on $[e^n, e^{n+1})$ yields a convergent
     geometric series after optimizing the shell cutoff $n \approx (2 k / b)^{1 / (\beta - 1)}$.
   - Converse direction: Markov's inequality at optimized integer moment order
     $k = \lfloor (\log t / (2 C))^{1 / (C - 1)} \rfloor$ yields $\beta = 1 + 1 / (C - 1) > 1$.
3. **Bridge and separation witnesses**:
   - Every `TauCeti.Probability.HasSubexponentialMGF` random variable has log-subexponential tails
     and exponential-power moment bounds.
   - Positive witness: every almost-surely bounded random variable (in particular, a non-constant
     Bernoulli variable on `Bool`).
   - Negative witness: $X(n) = 2^n$ under the fair geometric law on $\mathbb{N}$ has infinite
     first moment and satisfies neither predicate.

## Main declarations

* `ProbabilityTheory.HasLogSubexponentialTail`, `ProbabilityTheory.hasLogSubexponentialTail_def`,
  `ProbabilityTheory.hasLogSubexponentialTail_iff`,
  `ProbabilityTheory.hasLogSubexponentialTail_iff_measureReal`.
* `ProbabilityTheory.HasExpPowerMomentBound`, `ProbabilityTheory.hasExpPowerMomentBound_def`,
  `ProbabilityTheory.hasExpPowerMomentBound_iff`,
  `ProbabilityTheory.hasExpPowerMomentBound_iff_integrable_integral`.
* `ProbabilityTheory.hasExpPowerMomentBound_of_hasLogSubexponentialTail`,
  `ProbabilityTheory.hasLogSubexponentialTail_of_hasExpPowerMomentBound`,
  `ProbabilityTheory.hasLogSubexponentialTail_iff_hasExpPowerMomentBound`.
* `TauCeti.Probability.HasSubexponentialMGF.hasLogSubexponentialTail`,
  `TauCeti.Probability.HasSubexponentialMGF.hasExpPowerMomentBound`.
* `ProbabilityTheory.hasLogSubexponentialTail_of_ae_bdd`,
  `ProbabilityTheory.exists_nontrivial_hasLogSubexponentialTail_witness`,
  `ProbabilityTheory.exists_nontrivial_not_hasLogSubexponentialTail_witness`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Real TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Predicates and equivalent forms -/

section Definitions

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A real random variable $X$ has **log-subexponential tails** under $P$ if there exist
constants $a, b > 0$ and $\beta > 1$ such that
$P(|X| \ge t) \le a \exp(-b (\log t)^\beta)$ for all $t \ge 1$. -/
def HasLogSubexponentialTail (X : Ω → ℝ) (P : Measure Ω) : Prop :=
  ∃ a b β : ℝ, 0 < a ∧ 0 < b ∧ 1 < β ∧
    ∀ t : ℝ, 1 ≤ t → P {ω | t ≤ |X ω|} ≤ ENNReal.ofReal (a * exp (-b * (log t) ^ β))

/-- Definitional expansion of `HasLogSubexponentialTail`. -/
lemma hasLogSubexponentialTail_def (X : Ω → ℝ) (P : Measure Ω) :
    HasLogSubexponentialTail X P =
      (∃ a b β : ℝ, 0 < a ∧ 0 < b ∧ 1 < β ∧
        ∀ t : ℝ, 1 ≤ t → P {ω | t ≤ |X ω|} ≤ ENNReal.ofReal (a * exp (-b * (log t) ^ β))) :=
  rfl

/-- Characterization of `HasLogSubexponentialTail` via `ENNReal`-valued tail probabilities. -/
@[simp, grind =] theorem hasLogSubexponentialTail_iff (X : Ω → ℝ) (P : Measure Ω) :
    HasLogSubexponentialTail X P ↔
      ∃ a b β : ℝ, 0 < a ∧ 0 < b ∧ 1 < β ∧
        ∀ t : ℝ, 1 ≤ t → P {ω | t ≤ |X ω|} ≤ ENNReal.ofReal (a * exp (-b * (log t) ^ β)) :=
  Iff.rfl

/-- Characterization of `HasLogSubexponentialTail` via real-valued tail probabilities `P.real`
on a finite measure space. -/
theorem hasLogSubexponentialTail_iff_measureReal {X : Ω → ℝ} {P : Measure Ω} [IsFiniteMeasure P] :
    HasLogSubexponentialTail X P ↔
      ∃ a b β : ℝ, 0 < a ∧ 0 < b ∧ 1 < β ∧
        ∀ t : ℝ, 1 ≤ t → P.real {ω | t ≤ |X ω|} ≤ a * exp (-b * (log t) ^ β) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨a, b, β, ha, hb, hβ, htail⟩
    refine ⟨a, b, β, ha, hb, hβ, fun t ht ↦ ?_⟩
    exact (ENNReal.toReal_le_of_le_ofReal (by positivity) (htail t ht))
  · rintro ⟨a, b, β, ha, hb, hβ, htail⟩
    refine ⟨a, b, β, ha, hb, hβ, fun t ht ↦ ?_⟩
    rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]
    exact ENNReal.ofReal_le_ofReal (htail t ht)

/-- A real random variable $X$ satisfies an **exponential-power moment bound** under $P$ if
there exists $C > 0$ such that $\int^- |X|^k \,dP \le \exp(C k^C)$ for every integer $k \ge 1$. -/
def HasExpPowerMomentBound (X : Ω → ℝ) (P : Measure Ω) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k →
    ∫⁻ ω, ENNReal.ofReal (|X ω| ^ k) ∂P ≤ ENNReal.ofReal (exp (C * (k : ℝ) ^ C))

/-- Definitional expansion of `HasExpPowerMomentBound`. -/
lemma hasExpPowerMomentBound_def (X : Ω → ℝ) (P : Measure Ω) :
    HasExpPowerMomentBound X P =
      (∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k →
        ∫⁻ ω, ENNReal.ofReal (|X ω| ^ k) ∂P ≤ ENNReal.ofReal (exp (C * (k : ℝ) ^ C))) :=
  rfl

/-- Characterization of `HasExpPowerMomentBound` via `lintegral`. -/
@[simp, grind =] theorem hasExpPowerMomentBound_iff (X : Ω → ℝ) (P : Measure Ω) :
    HasExpPowerMomentBound X P ↔
      ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k →
        ∫⁻ ω, ENNReal.ofReal (|X ω| ^ k) ∂P ≤ ENNReal.ofReal (exp (C * (k : ℝ) ^ C)) :=
  Iff.rfl

/-- For measurable $X$, `HasExpPowerMomentBound X P` is equivalent to $L^k$-integrability
together with the Bochner integral bound $\int |X|^k\,dP \le \exp(C k^C)$ for all $k \ge 1$. -/
theorem hasExpPowerMomentBound_iff_integrable_integral {X : Ω → ℝ} {P : Measure Ω}
    (hX : Measurable X) :
    HasExpPowerMomentBound X P ↔
      ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k →
        Integrable (fun ω ↦ |X ω| ^ k) P ∧ ∫ ω, |X ω| ^ k ∂P ≤ exp (C * (k : ℝ) ^ C) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨C, hC, hmom⟩
    refine ⟨C, hC, fun k hk ↦ ?_⟩
    have hfin : ∫⁻ ω, ENNReal.ofReal (|X ω| ^ k) ∂P < ⊤ :=
      (hmom k hk).trans_lt ENNReal.ofReal_lt_top
    have hXabs : Measurable (fun ω ↦ |X ω| ^ k) := (continuous_abs.measurable.comp hX).pow_const k
    have hint : Integrable (fun ω ↦ |X ω| ^ k) P := by
      refine ⟨hXabs.aestronglyMeasurable, ?_⟩
      simpa [HasFiniteIntegral, Real.eNorm_eq_ofReal (pow_nonneg (abs_nonneg _) k)] using hfin
    refine ⟨hint, ?_⟩
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω ↦ pow_nonneg (abs_nonneg _) k)
      hXabs.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (exp_nonneg _) (hmom k hk)
  · rintro ⟨C, hC, hmom⟩
    refine ⟨C, hC, fun k hk ↦ ?_⟩
    obtain ⟨hint, hle⟩ := hmom k hk
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun ω ↦ pow_nonneg (abs_nonneg _) k)]
    exact ENNReal.ofReal_le_ofReal hle

end Definitions

/-! ### Auxiliary analytic estimates -/

section Helpers

private lemma rpow_inv_cancel_pos {x a : ℝ} (hx : 0 < x) (ha : 0 < a) :
    (x ^ (1 / a)) ^ a = x := by
  rw [← rpow_mul hx.le, one_div_mul_cancel ha.ne', rpow_one]

private lemma pointwise_moment_shell_bound {Ω : Type*} (X : Ω → ℝ) (k : ℕ) (ω : Ω) :
    ENNReal.ofReal (|X ω| ^ k) ≤
      1 + ∑' n : ℕ, ENNReal.ofReal (exp ((k : ℝ) * ((n : ℝ) + 1))) *
        ({ω' | exp (n : ℝ) ≤ |X ω'|}.indicator 1 ω) := by
  by_cases h1 : |X ω| < 1
  · have hpow : |X ω| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg _) h1.le
    calc ENNReal.ofReal (|X ω| ^ k)
        ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal hpow
      _ = 1 := ENNReal.ofReal_one
      _ ≤ 1 + _ := le_self_add
  · push Not at h1
    have hlog_nn : 0 ≤ log |X ω| := log_nonneg h1
    set n : ℕ := ⌊log |X ω|⌋₊
    have hn_le : (n : ℝ) ≤ log |X ω| := Nat.floor_le hlog_nn
    have hlt_n1 : log |X ω| < (n : ℝ) + 1 := Nat.lt_floor_add_one _
    have hX_pos : 0 < |X ω| := zero_lt_one.trans_le h1
    have hmem : exp (n : ℝ) ≤ |X ω| := by
      rw [← exp_log hX_pos]
      exact exp_le_exp.mpr hn_le
    have hle_exp : |X ω| ^ k ≤ exp ((k : ℝ) * ((n : ℝ) + 1)) := by
      have hX_le : |X ω| ≤ exp ((n : ℝ) + 1) := by
        rw [← exp_log hX_pos]
        exact exp_le_exp.mpr hlt_n1.le
      calc |X ω| ^ k
          ≤ (exp ((n : ℝ) + 1)) ^ k := pow_le_pow_left₀ (abs_nonneg _) hX_le k
        _ = exp ((k : ℝ) * ((n : ℝ) + 1)) := by rw [← exp_natCast_mul]
    have hterm :
        ENNReal.ofReal (exp ((k : ℝ) * ((n : ℝ) + 1))) ≤
          ∑' m : ℕ, ENNReal.ofReal (exp ((k : ℝ) * ((m : ℝ) + 1))) *
            ({ω' | exp (m : ℝ) ≤ |X ω'|}.indicator 1 ω) := by
      have hle := le_tsum (f := fun m : ℕ ↦
        ENNReal.ofReal (exp ((k : ℝ) * ((m : ℝ) + 1))) *
          ({ω' | exp (m : ℝ) ≤ |X ω'|}.indicator 1 ω)) n
      simpa [Set.indicator_of_mem (show ω ∈ {ω' | exp (n : ℝ) ≤ |X ω'|} from hmem)] using hle
    exact (ENNReal.ofReal_le_ofReal hle_exp).trans (hterm.trans le_add_self)

private lemma shell_exponent_bound {b β : ℝ} (hb : 0 < b) (hβ : 1 < β) {k : ℕ} (hk : 1 ≤ k)
    (n : ℕ) :
    (k : ℝ) * ((n : ℝ) + 1) - b * (n : ℝ) ^ β ≤
      (2 * (k : ℝ) * (2 * (k : ℝ) / b) ^ (1 / (β - 1)) + (k : ℝ)) - (n : ℝ) := by
  have hk_real : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  have hβ1 : 0 < β - 1 := sub_pos.mpr hβ
  set N₀ : ℝ := (2 * (k : ℝ) / b) ^ (1 / (β - 1))
  have hkn : (n : ℝ) ≤ (k : ℝ) * (n : ℝ) := le_mul_of_one_le_left (Nat.cast_nonneg n) hk_real
  have hmain : 2 * (k : ℝ) * (n : ℝ) - b * (n : ℝ) ^ β ≤ 2 * (k : ℝ) * N₀ := by
    by_cases hle : (n : ℝ) ≤ N₀
    · have hbn : 0 ≤ b * (n : ℝ) ^ β := by positivity
      have hmul : 2 * (k : ℝ) * (n : ℝ) ≤ 2 * (k : ℝ) * N₀ :=
        mul_le_mul_of_nonneg_left hle (by positivity)
      linarith
    · push Not at hle
      have hn_pos : 0 < (n : ℝ) := lt_of_le_of_lt (by positivity : 0 ≤ N₀) hle
      have hrpow : N₀ ^ (β - 1) ≤ (n : ℝ) ^ (β - 1) :=
        rpow_le_rpow (by positivity) hle.le hβ1.le
      rw [show N₀ ^ (β - 1) = 2 * (k : ℝ) / b from rpow_inv_cancel_pos (by positivity) hβ1] at hrpow
      have hbn1 : 2 * (k : ℝ) ≤ b * (n : ℝ) ^ (β - 1) := by
        have := mul_le_mul_of_nonneg_left hrpow hb.le
        rwa [mul_div_cancel₀ _ hb.ne'] at this
      have hbn : 2 * (k : ℝ) * (n : ℝ) ≤ b * (n : ℝ) ^ β := by
        calc 2 * (k : ℝ) * (n : ℝ)
            ≤ b * (n : ℝ) ^ (β - 1) * (n : ℝ) := mul_le_mul_of_nonneg_right hbn1 hn_pos.le
          _ = b * ((n : ℝ) ^ (β - 1) * (n : ℝ) ^ (1 : ℝ)) := by rw [rpow_one]; ring
          _ = b * (n : ℝ) ^ β := by rw [← rpow_add hn_pos, sub_add_cancel]
      have hN₀_nn : 0 ≤ 2 * (k : ℝ) * N₀ := by positivity
      linarith
  linarith

end Helpers

/-! ### Main equivalence between log-subexponential tails and moment bounds -/

section Equivalence

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Log-subexponential tails imply an exponential-power moment bound. -/
theorem hasExpPowerMomentBound_of_hasLogSubexponentialTail {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : Measurable X) (htails : HasLogSubexponentialTail X P) :
    HasExpPowerMomentBound X P := by
  rcases htails with ⟨a, b, β, ha, hb, hβ, htail⟩
  have hβ1 : 0 < β - 1 := sub_pos.mpr hβ
  have h_one_sub : 0 < 1 - exp (-1) := by
    have : exp (-1) < exp 0 := exp_lt_exp.mpr (by norm_num)
    rw [exp_zero] at this
    linarith
  set A : ℝ := 1 + a / (1 - exp (-1))
  have hA1 : 1 < A := by dsimp [A]; linarith [div_pos ha h_one_sub]
  have hlogA : 0 < log A := log_pos hA1
  set p : ℝ := 1 + 1 / (β - 1)
  have hp1 : 1 < p := by dsimp [p]; linarith [one_div_pos.mpr hβ1]
  set C : ℝ := max p (log A + 2 * (2 / b) ^ (1 / (β - 1)) + 1)
  have hCp : p ≤ C := le_max_left _ _
  have hCc : log A + 2 * (2 / b) ^ (1 / (β - 1)) + 1 ≤ C := le_max_right _ _
  have hC1 : 1 < C := hp1.trans_le hCp
  have hC0 : 0 < C := zero_lt_one.trans hC1
  refine ⟨C, hC0, fun k hk ↦ ?_⟩
  have hk_real : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  have hk_pos : 0 < (k : ℝ) := zero_lt_one.trans_le hk_real
  set N₀ : ℝ := (2 * (k : ℝ) / b) ^ (1 / (β - 1))
  set M : ℝ := 2 * (k : ℝ) * N₀ + (k : ℝ)
  have hM0 : 0 ≤ M := by positivity
  have hms : ∀ n : ℕ, MeasurableSet {ω' | exp (n : ℝ) ≤ |X ω'|} := fun _ ↦
    measurableSet_Ici.preimage (continuous_abs.measurable.comp hX)
  have hint_le :
      ∫⁻ ω, ENNReal.ofReal (|X ω| ^ k) ∂P ≤
        1 + ∑' n : ℕ, ENNReal.ofReal (exp ((k : ℝ) * ((n : ℝ) + 1))) *
          P {ω | exp (n : ℝ) ≤ |X ω|} := by
    calc ∫⁻ ω, ENNReal.ofReal (|X ω| ^ k) ∂P
        ≤ ∫⁻ ω, (1 + ∑' n : ℕ, ENNReal.ofReal (exp ((k : ℝ) * ((n : ℝ) + 1))) *
            ({ω' | exp (n : ℝ) ≤ |X ω'|}.indicator 1 ω)) ∂P :=
          lintegral_mono (pointwise_moment_shell_bound X k)
      _ = 1 + ∑' n : ℕ, ∫⁻ ω, ENNReal.ofReal (exp ((k : ℝ) * ((n : ℝ) + 1))) *
            ({ω' | exp (n : ℝ) ≤ |X ω'|}.indicator 1 ω) ∂P := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
            lintegral_tsum (f := fun (n : ℕ) ω ↦ ENNReal.ofReal (exp ((k : ℝ) * ((n : ℝ) + 1))) *
              ({ω' | exp (n : ℝ) ≤ |X ω'|}.indicator 1 ω))
              fun n ↦ (measurable_const.mul (measurable_one.indicator (hms n))).aemeasurable]
      _ = 1 + ∑' n : ℕ, ENNReal.ofReal (exp ((k : ℝ) * ((n : ℝ) + 1))) *
            P {ω | exp (n : ℝ) ≤ |X ω|} := by
          congr 1; refine tsum_congr fun n ↦ ?_
          rw [lintegral_const_mul _ (measurable_one.indicator (hms n)),
            lintegral_indicator_one (hms n)]
  have hterm : ∀ n : ℕ,
      ENNReal.ofReal (exp ((k : ℝ) * ((n : ℝ) + 1))) * P {ω | exp (n : ℝ) ≤ |X ω|} ≤
        ENNReal.ofReal (a * exp M) * (ENNReal.ofReal (exp (-1))) ^ n := fun n ↦ by
    have htn := htail (exp (n : ℝ)) (one_le_exp (Nat.cast_nonneg n))
    rw [log_exp] at htn
    have hsh := shell_exponent_bound hb hβ hk n
    have hsplit : a * exp (M - (n : ℝ)) = a * exp M * (exp (-1)) ^ n := by
      rw [← exp_natCast_mul, mul_assoc, ← exp_add]; congr 2; ring
    calc ENNReal.ofReal (exp ((k : ℝ) * ((n : ℝ) + 1))) * P {ω | exp (n : ℝ) ≤ |X ω|}
        ≤ ENNReal.ofReal (exp ((k : ℝ) * ((n : ℝ) + 1))) *
            ENNReal.ofReal (a * exp (-b * (n : ℝ) ^ β)) := mul_le_mul_right htn _
      _ = ENNReal.ofReal (a * exp ((k : ℝ) * ((n : ℝ) + 1) - b * (n : ℝ) ^ β)) := by
          rw [← ENNReal.ofReal_mul (exp_nonneg _)]; congr 1
          rw [mul_comm (exp _), mul_assoc, ← exp_add]; congr 2; ring
      _ ≤ ENNReal.ofReal (a * exp (M - (n : ℝ))) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hsh) ha.le)
      _ = ENNReal.ofReal (a * exp M) * (ENNReal.ofReal (exp (-1))) ^ n := by
          rw [hsplit, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (exp_nonneg _)]
  have htsum :
      (∑' n : ℕ, ENNReal.ofReal (exp ((k : ℝ) * ((n : ℝ) + 1))) * P {ω | exp (n : ℝ) ≤ |X ω|}) ≤
        ENNReal.ofReal (a / (1 - exp (-1)) * exp M) := by
    calc _ ≤ ∑' n : ℕ, ENNReal.ofReal (a * exp M) * (ENNReal.ofReal (exp (-1))) ^ n :=
          tsum_le_tsum hterm
      _ = ENNReal.ofReal (a * exp M) * (1 - ENNReal.ofReal (exp (-1)))⁻¹ := by
          rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
      _ = ENNReal.ofReal (a / (1 - exp (-1)) * exp M) := by
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (exp_nonneg _),
            ← ENNReal.ofReal_inv_of_pos h_one_sub, ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
  have h1plus :
      (1 : ℝ≥0∞) + ENNReal.ofReal (a / (1 - exp (-1)) * exp M) ≤ ENNReal.ofReal (A * exp M) := by
    have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (exp M) := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (one_le_exp hM0)
    calc _ ≤ ENNReal.ofReal (exp M) + ENNReal.ofReal (a / (1 - exp (-1)) * exp M) :=
          add_le_add h1 le_rfl
      _ = ENNReal.ofReal (A * exp M) := by
          rw [← ENNReal.ofReal_add (exp_nonneg _) (by positivity)]; congr 1; dsimp [A]; ring
  have hAM : A * exp M ≤ exp (C * (k : ℝ) ^ C) := by
    rw [← exp_log (zero_lt_one.trans hA1), ← exp_add]
    apply exp_le_exp.mpr
    have hMeq : M = 2 * (2 / b) ^ (1 / (β - 1)) * (k : ℝ) ^ p + (k : ℝ) := by
      dsimp [M, N₀, p]
      rw [show 2 * (k : ℝ) / b = (2 / b) * (k : ℝ) by ring,
        mul_rpow (by positivity) hk_pos.le, rpow_add hk_pos, rpow_one]
      ring
    have hkp : (k : ℝ) ^ p ≤ (k : ℝ) ^ C := rpow_le_rpow_of_exponent_le hk_real hCp
    have hk1 : (k : ℝ) ≤ (k : ℝ) ^ C := by
      simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hk_real hC1.le
    have h1k : 1 ≤ (k : ℝ) ^ C := one_le_rpow hk_real hC0.le
    calc log A + M
        = log A + 2 * (2 / b) ^ (1 / (β - 1)) * (k : ℝ) ^ p + (k : ℝ) := by rw [hMeq]; ring
      _ ≤ log A * (k : ℝ) ^ C + 2 * (2 / b) ^ (1 / (β - 1)) * (k : ℝ) ^ C + 1 * (k : ℝ) ^ C := by
          have h1 : log A ≤ log A * (k : ℝ) ^ C := le_mul_of_one_le_right hlogA.le h1k
          have h2 : 2 * (2 / b) ^ (1 / (β - 1)) * (k : ℝ) ^ p ≤
              2 * (2 / b) ^ (1 / (β - 1)) * (k : ℝ) ^ C :=
            mul_le_mul_of_nonneg_left hkp (by positivity)
          linarith
      _ = (log A + 2 * (2 / b) ^ (1 / (β - 1)) + 1) * (k : ℝ) ^ C := by ring
      _ ≤ C * (k : ℝ) ^ C := mul_le_mul_of_nonneg_right hCc (by positivity)
  exact hint_le.trans ((add_le_add le_rfl htsum).trans
    (h1plus.trans (ENNReal.ofReal_le_ofReal hAM)))

/-- An exponential-power moment bound implies log-subexponential tails via Markov's inequality
at an optimized integer moment order. -/
theorem hasLogSubexponentialTail_of_hasExpPowerMomentBound {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : Measurable X) (hmom : HasExpPowerMomentBound X P) :
    HasLogSubexponentialTail X P := by
  rcases hmom with ⟨C₀, hC₀, hbound₀⟩
  set C : ℝ := max C₀ 2
  have hC2 : 2 ≤ C := le_max_right _ _
  have hC1 : 0 < C - 1 := by linarith
  have hC_pos : 0 < C := by linarith
  have hbound : ∀ k : ℕ, 1 ≤ k →
      ∫⁻ ω, ENNReal.ofReal (|X ω| ^ k) ∂P ≤ ENNReal.ofReal (exp (C * (k : ℝ) ^ C)) := by
    intro k hk
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
    refine (hbound₀ k hk).trans (ENNReal.ofReal_le_ofReal (exp_le_exp.mpr ?_))
    exact mul_le_mul (le_max_left _ _) (rpow_le_rpow_of_exponent_le hk1 (le_max_left _ _))
      (rpow_nonneg (zero_le_one.trans hk1) _) hC_pos.le
  set β : ℝ := 1 + 1 / (C - 1)
  have hβ : 1 < β := by dsimp [β]; linarith [one_div_pos.mpr hC1]
  set b : ℝ := (1 / 4) * (1 / (2 * C)) ^ (1 / (C - 1))
  have hb : 0 < b := by positivity
  set L₀ : ℝ := 2 * C * 2 ^ (C - 1)
  have hL₀ : 0 < L₀ := by positivity
  set a : ℝ := exp (b * L₀ ^ β)
  have ha : 0 < a := exp_pos _
  refine ⟨a, b, β, ha, hb, hβ, fun t ht ↦ ?_⟩
  have hlog_nn : 0 ≤ log t := log_nonneg ht
  by_cases hsmall : log t < L₀
  · have h1 : (1 : ℝ) ≤ a * exp (-b * (log t) ^ β) := by
      dsimp [a]
      rw [← exp_add]
      refine one_le_exp ?_
      have hpow : (log t) ^ β ≤ L₀ ^ β := rpow_le_rpow hlog_nn hsmall.le (zero_le_one.trans hβ.le)
      nlinarith
    exact (prob_le_one (μ := P)).trans <| by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal h1
  · push Not at hsmall
    have hlog_pos : 0 < log t := hL₀.trans_le hsmall
    set u : ℝ := (log t / (2 * C)) ^ (1 / (C - 1))
    have hu2 : 2 ≤ u := by
      have hge : 2 ^ (C - 1) ≤ log t / (2 * C) := (le_div_iff₀ (by positivity)).mpr (by linarith)
      calc (2 : ℝ) = (2 ^ (C - 1)) ^ (1 / (C - 1)) := by
            rw [← rpow_mul (by norm_num), mul_one_div_cancel hC1.ne', rpow_one]
        _ ≤ u := rpow_le_rpow (by positivity) hge (by positivity)
    set k : ℕ := ⌊u⌋₊
    have hk_ge1 : 1 ≤ k := by
      have : 2 ≤ k := Nat.le_floor hu2
      omega
    have hk_le : (k : ℝ) ≤ u := Nat.floor_le (by linarith)
    have hu_div2 : u / 2 ≤ (k : ℝ) := by
      have hlt : u - 1 < (k : ℝ) := by linarith [Nat.lt_floor_add_one u]
      linarith
    have hmarkov :
        P {ω | t ≤ |X ω|} ≤ ENNReal.ofReal (exp (C * (k : ℝ) ^ C - (k : ℝ) * log t)) := by
      have htk_pos : 0 < t ^ k := pow_pos (zero_lt_one.trans_le ht) k
      have hsub : {ω | t ≤ |X ω|} ⊆ {ω | ENNReal.ofReal (t ^ k) ≤ ENNReal.ofReal (|X ω| ^ k)} := by
        intro ω hω
        exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (zero_le_one.trans ht) hω k)
      have hm := mul_meas_ge_le_lintegral₀ (μ := P)
        (((continuous_abs.measurable.comp hX).pow_const k).ennreal_ofReal.aemeasurable)
        (ENNReal.ofReal (t ^ k))
      have hne0 : ENNReal.ofReal (t ^ k) ≠ 0 := (ENNReal.ofReal_pos.mpr htk_pos).ne'
      have hle1 : P {ω | t ≤ |X ω|} ≤
          ENNReal.ofReal (exp (C * (k : ℝ) ^ C)) / ENNReal.ofReal (t ^ k) := by
        rw [ENNReal.le_div_iff_mul_le (Or.inl hne0) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
        exact (mul_le_mul_right (measure_mono hsub) _).trans (hm.trans (hbound k hk_ge1))
      refine hle1.trans_eq ?_
      rw [← ENNReal.ofReal_div_of_pos htk_pos]
      congr 1
      rw [div_eq_iff htk_pos.ne', show t ^ k = exp ((k : ℝ) * log t) by
        rw [exp_natCast_mul, exp_log (zero_lt_one.trans_le ht)], ← exp_add, sub_add_cancel]
    have hCk : C * (k : ℝ) ^ C ≤ (1 / 2) * (k : ℝ) * log t := by
      have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      have h1 : (k : ℝ) ^ (C - 1) ≤ log t / (2 * C) := by
        calc (k : ℝ) ^ (C - 1)
            ≤ u ^ (C - 1) := rpow_le_rpow hk_pos.le hk_le hC1.le
          _ = log t / (2 * C) := rpow_inv_cancel_pos (by positivity) hC1
      have h2 : C * (k : ℝ) ^ (C - 1) ≤ (1 / 2) * log t := by
        have := mul_le_mul_of_nonneg_left h1 hC_pos.le
        have hEq : C * (log t / (2 * C)) = (1 / 2) * log t := by field_simp [hC_pos.ne']
        linarith
      calc C * (k : ℝ) ^ C
          = C * ((k : ℝ) ^ (C - 1) * (k : ℝ) ^ (1 : ℝ)) := by rw [← rpow_add hk_pos, sub_add_cancel]
        _ = (C * (k : ℝ) ^ (C - 1)) * (k : ℝ) := by rw [rpow_one]; ring
        _ ≤ ((1 / 2) * log t) * (k : ℝ) := mul_le_mul_of_nonneg_right h2 hk_pos.le
        _ = (1 / 2) * (k : ℝ) * log t := by ring
    have hexp : C * (k : ℝ) ^ C - (k : ℝ) * log t ≤ -b * (log t) ^ β := by
      have hu_eq : u * log t = (1 / (2 * C)) ^ (1 / (C - 1)) * (log t) ^ β := by
        dsimp [u, β]
        rw [show log t / (2 * C) = (1 / (2 * C)) * log t by ring,
          mul_rpow (by positivity) hlog_pos.le, mul_assoc, ← rpow_add_one hlog_pos.ne', add_comm]
      have h1 : (1 / 2) * (u / 2) * log t ≤ (1 / 2) * (k : ℝ) * log t := by
        nlinarith [hu_div2, hlog_pos]
      have h2 : (1 / 2) * (u / 2) * log t = b * (log t) ^ β := by
        dsimp [b]; linarith [hu_eq]
      linarith
    have ha1 : 1 ≤ a := one_le_exp (by positivity)
    refine hmarkov.trans (ENNReal.ofReal_le_ofReal ?_)
    calc exp (C * (k : ℝ) ^ C - (k : ℝ) * log t)
        ≤ exp (-b * (log t) ^ β) := exp_le_exp.mpr hexp
      _ ≤ a * exp (-b * (log t) ^ β) := le_mul_of_one_le_left (exp_nonneg _) ha1

/-- **Equivalence of log-subexponential tails and exponential-power moment bounds**
(Tao, *Topics in Random Matrix Theory*): for a measurable real random variable $X$
on a probability space, $X$ has log-subexponential tails if and only if its moments satisfy
$\mathbb{E}[|X|^k] \le \exp(C k^C)$ for all integers $k \ge 1$. -/
theorem hasLogSubexponentialTail_iff_hasExpPowerMomentBound {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : Measurable X) :
    HasLogSubexponentialTail X P ↔ HasExpPowerMomentBound X P :=
  ⟨hasExpPowerMomentBound_of_hasLogSubexponentialTail hX,
   hasLogSubexponentialTail_of_hasExpPowerMomentBound hX⟩

end Equivalence

/-! ### Bridge from Vershynin sub-exponential MGFs and witnesses -/

section BridgeAndWitnesses

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Any almost-surely bounded random variable has log-subexponential tails on a probability
space. -/
theorem hasLogSubexponentialTail_of_ae_bdd {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
    {M : ℝ} (hbdd : ∀ᵐ ω ∂P, |X ω| ≤ M) :
    HasLogSubexponentialTail X P := by
  set T₀ : ℝ := max 1 (M + 1)
  have hT₀ : 1 ≤ T₀ := le_max_left _ _
  refine ⟨exp ((log T₀) ^ (2 : ℝ)), 1, 2, exp_pos _, zero_lt_one, by norm_num, fun t ht ↦ ?_⟩
  by_cases hle : t ≤ T₀
  · have h1 : (1 : ℝ) ≤ exp ((log T₀) ^ (2 : ℝ)) * exp (-1 * (log t) ^ (2 : ℝ)) := by
      rw [← exp_add]
      refine one_le_exp ?_
      have hlog : log t ≤ log T₀ := log_le_log (zero_lt_one.trans_le ht) hle
      have hsq : (log t) ^ (2 : ℝ) ≤ (log T₀) ^ (2 : ℝ) :=
        rpow_le_rpow (log_nonneg ht) hlog (by norm_num)
      linarith
    exact (prob_le_one (μ := P)).trans
      (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal h1)
  · push Not at hle
    have hzero : P {ω | t ≤ |X ω|} = 0 := by
      refine measure_mono_null (t := {ω | M < |X ω|}) (fun ω hω ↦ ?_) ?_
      · exact (lt_of_lt_of_le (by linarith [le_max_right 1 (M + 1)]) hle.le).trans_le hω
      · rw [ae_iff] at hbdd
        simpa only [not_le] using hbdd
    rw [hzero]
    exact bot_le

/-- Every Vershynin sub-exponential random variable (`TauCeti.Probability.HasSubexponentialMGF`)
has log-subexponential tails (in fact, exponential tail decay). -/
theorem _root_.TauCeti.Probability.HasSubexponentialMGF.hasLogSubexponentialTail
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} {K : ℝ}
    (hX : HasSubexponentialMGF X K P) :
    HasLogSubexponentialTail X P := by
  have hK : 0 < K := hX.parameter_pos
  set m : ℝ := |P[X]|
  set c : ℝ := K⁻¹
  have hc : 0 < c := inv_pos.mpr hK
  have hint_pos : Integrable (fun ω ↦ exp (c * (X ω - P[X]))) P :=
    hX.integrable_exp_mul_centered c (by simp [c, abs_of_pos hc])
  have hint_neg : Integrable (fun ω ↦ exp ((-c) * (X ω - P[X]))) P :=
    hX.integrable_exp_mul_centered (-c) (by simp [c, abs_of_pos hc])
  have hmgf_pos : mgf (fun ω ↦ X ω - P[X]) P c ≤ exp 1 := by
    have h := hX.centered_mgf_le c (by simp [c, abs_of_pos hc])
    have h1 : K ^ 2 * c ^ 2 = 1 := by dsimp [c]; rw [← mul_pow, mul_inv_cancel₀ hK.ne', one_pow]
    rwa [h1] at h
  have hmgf_neg : mgf (fun ω ↦ X ω - P[X]) P (-c) ≤ exp 1 := by
    have h := hX.centered_mgf_le (-c) (by simp [c, abs_of_pos hc])
    have h1 : K ^ 2 * (-c) ^ 2 = 1 := by
      dsimp [c]; rw [neg_sq, ← mul_pow, mul_inv_cancel₀ hK.ne', one_pow]
    rwa [h1] at h
  have hexp_tail :
      ∀ t : ℝ, 0 ≤ t → P.real {ω | t ≤ |X ω|} ≤ 2 * exp (1 + c * m) * exp (-c * t) := by
    intro t _
    have hup : P.real {ω | t - m ≤ X ω - P[X]} ≤ exp (1 + c * m) * exp (-c * t) := by
      calc P.real {ω | t - m ≤ X ω - P[X]}
          ≤ exp (-c * (t - m)) * mgf (fun ω ↦ X ω - P[X]) P c :=
            measure_ge_le_exp_mul_mgf (t - m) hc.le hint_pos
        _ ≤ exp (-c * (t - m)) * exp 1 := mul_le_mul_of_nonneg_left hmgf_pos (exp_nonneg _)
        _ = exp (1 + c * m) * exp (-c * t) := by rw [← exp_add, ← exp_add]; congr 1; ring
    have hlo : P.real {ω | t - m ≤ -(X ω - P[X])} ≤ exp (1 + c * m) * exp (-c * t) := by
      have hint' : Integrable (fun ω ↦ exp (c * (-(X ω - P[X])))) P :=
        hint_neg.congr (ae_of_all _ fun ω ↦ by dsimp only; congr 1; ring)
      have hmgf' : mgf (fun ω ↦ -(X ω - P[X])) P c ≤ exp 1 := by
        change mgf (-(fun ω ↦ X ω - P[X])) P c ≤ exp 1
        rw [mgf_neg]
        exact hmgf_neg
      calc P.real {ω | t - m ≤ -(X ω - P[X])}
          ≤ exp (-c * (t - m)) * mgf (fun ω ↦ -(X ω - P[X])) P c :=
            measure_ge_le_exp_mul_mgf (t - m) hc.le hint'
        _ ≤ exp (-c * (t - m)) * exp 1 := mul_le_mul_of_nonneg_left hmgf' (exp_nonneg _)
        _ = exp (1 + c * m) * exp (-c * t) := by rw [← exp_add, ← exp_add]; congr 1; ring
    have hsub : {ω | t ≤ |X ω|} ⊆ {ω | t - m ≤ X ω - P[X]} ∪ {ω | t - m ≤ -(X ω - P[X])} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
      rcases le_total 0 (X ω) with hx | hx
      · left; rw [abs_of_nonneg hx] at hω; linarith [le_abs_self (P[X])]
      · right; rw [abs_of_nonpos hx] at hω; linarith [neg_le_abs (P[X])]
    calc P.real {ω | t ≤ |X ω|}
        ≤ P.real ({ω | t - m ≤ X ω - P[X]} ∪ {ω | t - m ≤ -(X ω - P[X])}) :=
          measureReal_mono hsub
      _ ≤ P.real {ω | t - m ≤ X ω - P[X]} + P.real {ω | t - m ≤ -(X ω - P[X])} :=
          measureReal_union_le _ _
      _ ≤ 2 * exp (1 + c * m) * exp (-c * t) := by linarith
  -- Compare linear exponent `-c * t` with `-b * (log t)^2` via `(log t)^2 ≤ 4 * t` for `t ≥ 1`.
  rw [hasLogSubexponentialTail_iff_measureReal]
  refine ⟨2 * exp (1 + c * m), c / 4, 2, by positivity, by positivity, by norm_num, fun t ht ↦ ?_⟩
  have hlog_le : log t ≤ 2 * t ^ (1 / 2 : ℝ) := by
    have h1 : log (t ^ (1 / 2 : ℝ)) ≤ t ^ (1 / 2 : ℝ) := by
      linarith [log_le_sub_one_of_pos (rpow_pos_of_pos (zero_lt_one.trans_le ht) (1 / 2 : ℝ))]
    rw [log_rpow (zero_lt_one.trans_le ht)] at h1
    linarith
  have hsq : (log t) ^ (2 : ℝ) ≤ 4 * t := by
    rw [rpow_two]
    have h2 : (log t) ^ 2 ≤ (2 * t ^ (1 / 2 : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (log_nonneg ht) hlog_le 2
    calc (log t) ^ 2
        ≤ 4 * (t ^ (1 / 2 : ℝ)) ^ 2 := by linarith
      _ = 4 * t := by rw [← rpow_two, ← rpow_mul (zero_le_one.trans ht)]; norm_num
  have hexp_le : -c * t ≤ -(c / 4) * (log t) ^ (2 : ℝ) := by nlinarith
  exact (hexp_tail t (zero_le_one.trans ht)).trans
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hexp_le) (by positivity))

/-- Every measurable Vershynin-type sub-exponential random variable satisfies an exponential-power
moment bound. -/
theorem _root_.TauCeti.Probability.HasSubexponentialMGF.hasExpPowerMomentBound
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} {K : ℝ}
    (hX : HasSubexponentialMGF X K P) (hXm : Measurable X) :
    HasExpPowerMomentBound X P :=
  hasExpPowerMomentBound_of_hasLogSubexponentialTail hXm hX.hasLogSubexponentialTail

/-- Positive nontrivial witness: a non-constant symmetric Bernoulli variable on `Bool` satisfies
both `HasLogSubexponentialTail` and `HasExpPowerMomentBound`. -/
theorem exists_nontrivial_hasLogSubexponentialTail_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (X : Ω → ℝ),
      Measurable X ∧ X ≠ Function.const Ω (X (Classical.arbitrary Ω)) ∧
      HasLogSubexponentialTail X P ∧ HasExpPowerMomentBound X P := by
  let P : Measure Bool :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false
  have hP : IsProbabilityMeasure P := ⟨by
    simp only [P, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
    exact ENNReal.add_halves 1⟩
  let X : Bool → ℝ := fun b ↦ if b then 1 else -1
  have hX : Measurable X := measurable_of_finite X
  have hne : X ≠ Function.const Bool (X (Classical.arbitrary Bool)) := fun h ↦ by
    have h1 := congrFun h true
    have h2 := congrFun h false
    dsimp [X, Function.const] at h1 h2
    linarith
  have htail : HasLogSubexponentialTail X P :=
    hasLogSubexponentialTail_of_ae_bdd (M := 1)
      (ae_of_all _ fun b ↦ by cases b <;> simp [X])
  exact ⟨Bool, inferInstance, inferInstance, P, hP, X, hX, hne, htail,
    hasExpPowerMomentBound_of_hasLogSubexponentialTail hX htail⟩

/-- Negative nontrivial witness: $X(n) = 2^n$ under the geometric law $P(\{n\}) = 2^{-(n+1)}$
on $\mathbb{N}$ has infinite first moment, hence satisfies neither `HasLogSubexponentialTail` nor
`HasExpPowerMomentBound`. -/
theorem exists_nontrivial_not_hasLogSubexponentialTail_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (X : Ω → ℝ),
      Measurable X ∧ ¬ HasLogSubexponentialTail X P ∧ ¬ HasExpPowerMomentBound X P := by
  let P : Measure ℕ := Measure.sum fun n : ℕ ↦ ((2 : ℝ≥0∞)⁻¹ ^ (n + 1)) • Measure.dirac n
  have hP_univ : P Set.univ = 1 := by
    rw [Measure.sum_apply _ MeasurableSet.univ]
    have hterm (n : ℕ) :
        (((2 : ℝ≥0∞)⁻¹ ^ (n + 1)) • Measure.dirac n) Set.univ =
          (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ ^ n := by
      simp [pow_succ']
    simp_rw [hterm, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    have hsub : (1 : ℝ≥0∞) - (2 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
      rw [← ENNReal.add_halves 1, one_div]
      exact ENNReal.add_sub_cancel_right (ENNReal.inv_ne_top.mpr two_ne_zero)
    rw [hsub, ENNReal.mul_inv_cancel (ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top)
      (ENNReal.inv_ne_top.mpr two_ne_zero)]
  have hP : IsProbabilityMeasure P := ⟨hP_univ⟩
  let X : ℕ → ℝ := fun n ↦ (2 : ℝ) ^ n
  have hX : Measurable X := measurable_of_countable X
  have hnot_mom : ¬ HasExpPowerMomentBound X P := by
    rintro ⟨C, _, hC⟩
    have h1 := hC 1 le_rfl
    have hlin : ∫⁻ n, ENNReal.ofReal (|X n| ^ 1) ∂P = ⊤ := by
      rw [lintegral_countable']
      have hterm (n : ℕ) : ENNReal.ofReal (|X n| ^ 1) * P {n} = (2 : ℝ≥0∞)⁻¹ := by
        have hPn : P {n} = (2 : ℝ≥0∞)⁻¹ ^ (n + 1) := by
          rw [Measure.sum_apply _ (measurableSet_singleton n),
            tsum_eq_single n (fun m hmn ↦ by simp [hmn])]
          simp
        rw [hPn]
        dsimp [X]
        rw [pow_one, abs_of_pos (pow_pos two_pos n), ENNReal.ofReal_pow zero_le_two,
          ENNReal.ofReal_ofNat, pow_succ, ← mul_assoc, ← mul_pow,
          ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_pow, one_mul]
      simp_rw [hterm]
      exact ENNReal.tsum_const_eq_top_of_ne_zero (ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top)
    rw [hlin] at h1
    exact absurd (top_le_iff.mp h1) ENNReal.ofReal_ne_top
  have hnot_tail : ¬ HasLogSubexponentialTail X P := fun h ↦
    hnot_mom (hasExpPowerMomentBound_of_hasLogSubexponentialTail hX h)
  exact ⟨ℕ, inferInstance, inferInstance, P, hP, X, hX, hnot_tail, hnot_mom⟩

end BridgeAndWitnesses

end ProbabilityTheory

end
