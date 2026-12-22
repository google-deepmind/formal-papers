module

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaLogDeriv
public import PaperLib.NumberTheory.RiemannHypothesis.Generalized

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.HuxleyZeroDensity
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaZeroMoment
import PaperLib.NumberTheory.LSeries.RiemannXi.HardyZeros

/-!
# Zero-Density Bounds and the Density Hypothesis for the Riemann Zeta Function

This module formalizes two-parameter zero-density bounds `RiemannZeta.HasZeroDensityBound A B` for
the multiplicity-weighted zero-counting function `RiemannZeta.zetaZeroCount σ T` of the Riemann zeta
function $\zeta(s)$, together with the canonical open-conjecture predicates for the logarithmic
Density Hypothesis (`RiemannZeta.LogDensityHypothesis`) and the $\varepsilon$-form Density
Hypothesis (`RiemannZeta.DensityHypothesis`).

We prove abscissa-truncation (`σ ≤ 1`) and height-threshold (`T ≥ 3`) equivalences, monotonicity in
both exponents `A` and `B`, the implication from `LogDensityHypothesis` to `DensityHypothesis`,
equivalence of `LogDensityHypothesis` between multiplicity-weighted and distinct-zero counts in
`[σ, 1] × [-T, T]`, conditional derivations from `RiemannHypothesis` and
`GeneralizedRiemannHypothesis`, Huxley's unconditional `A = 12 / 5` zero-density bound, and
critical-line sharpness refutations for `A < 0` and for `A = 0, B < 0` via Hardy's critical-line
zeros. Every theorem in this file is proved unconditionally under standard Lean axioms.

## Main declarations

- `RiemannZeta.HasZeroDensityBound`, `RiemannZeta.hasZeroDensityBound_def`,
  `RiemannZeta.hasZeroDensityBound_iff`: two-parameter zero-density bound predicate
  $N(\sigma, T) \le C T^{A(1 - \sigma)} (\log T)^B$ for $T \ge 2$ and $\sigma \ge 1 / 2$, together
  with its unfolding API.
- `RiemannZeta.zetaZeroCount_eq_zero_of_one_le`, `RiemannZeta.hasZeroDensityBound_iff_le_one`,
  `RiemannZeta.hasZeroDensityBound_iff_three_le`, `RiemannZeta.HasZeroDensityBound.mono_left`,
  `RiemannZeta.HasZeroDensityBound.mono_right`: vanishing of $N(\sigma, T)$ for $\sigma \ge 1$,
  equivalent $\sigma \in [1 / 2, 1]$ and $T \ge 3$ formulations, and monotonicity in $A$ and $B$.
- `RiemannZeta.LogDensityHypothesis`, `RiemannZeta.logDensityHypothesis_def`,
  `RiemannZeta.logDensityHypothesis_iff`, `RiemannZeta.DensityHypothesis`,
  `RiemannZeta.densityHypothesis_def`, `RiemannZeta.densityHypothesis_iff`,
  `RiemannZeta.LogDensityHypothesis.densityHypothesis`, `RiemannZeta.logDensityHypothesis_iff_card`:
  logarithmic and $\varepsilon$-form Density Hypothesis predicates, their implication, and
  equivalence between multiplicity-weighted and distinct-zero counts.
- `RiemannZeta.hasZeroDensityBound_two_one_of_riemannHypothesis`,
  `RiemannZeta.logDensityHypothesis_of_riemannHypothesis`,
  `RiemannZeta.densityHypothesis_of_riemannHypothesis`,
  `RiemannZeta.logDensityHypothesis_of_generalizedRiemannHypothesis`: conditional derivations of the
  $(2, 1)$ zero-density bound and both Density Hypotheses from `RiemannHypothesis` and
  `GeneralizedRiemannHypothesis`.
- `RiemannZeta.exists_hasZeroDensityBound_twelve_fifths`,
  `RiemannZeta.not_hasZeroDensityBound_of_neg`,
  `RiemannZeta.not_hasZeroDensityBound_zero_of_neg`: unconditional Huxley witness at $A = 12 / 5$
  and unconditional refutations for $A < 0$ and for $A = 0, B < 0$.

## References

* Xiumin Ren, Wei Zhang, *Averages of exponential twists of the von Mangoldt function*,
  arXiv:2203.12168 (2022) (source licensed under CC BY 4.0).
-/

public section

open Complex

namespace RiemannZeta

/-! ### 1. Zero-Density Bounds, Domain Equivalences, and Monotonicity -/

/-- Two-parameter **zero-density bound** for the Riemann zeta function $\zeta(s)$ with exponents
$(A, B) \in \mathbb{R}^2$: there exists a constant $C > 0$ such that
$N(\sigma, T) \le C T^{A(1 - \sigma)} (\log T)^B$ for all $T \ge 2$ and all $\sigma \ge 1 / 2$. -/
@[expose]
def HasZeroDensityBound (A B : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T → ∀ σ : ℝ, 1 / 2 ≤ σ →
    (zetaZeroCount σ T : ℝ) ≤ C * T ^ (A * (1 - σ)) * (Real.log T) ^ B

/-- Definitional equality for `RiemannZeta.HasZeroDensityBound`. -/
lemma hasZeroDensityBound_def (A B : ℝ) :
    HasZeroDensityBound A B =
      ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T → ∀ σ : ℝ, 1 / 2 ≤ σ →
        (zetaZeroCount σ T : ℝ) ≤ C * T ^ (A * (1 - σ)) * (Real.log T) ^ B :=
  rfl

/-- Unfolding characterization of `RiemannZeta.HasZeroDensityBound`. -/
theorem hasZeroDensityBound_iff (A B : ℝ) :
    HasZeroDensityBound A B ↔
      ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T → ∀ σ : ℝ, 1 / 2 ≤ σ →
        (zetaZeroCount σ T : ℝ) ≤ C * T ^ (A * (1 - σ)) * (Real.log T) ^ B :=
  Iff.rfl

private lemma zetaZeroCount_eq_sum (σ T : ℝ) :
    zetaZeroCount σ T = ∑ ρ ∈ zetaZerosInBox σ T, zetaZeroOrder ρ :=
  rfl

/-- For $\sigma \ge 1$ and any $T \in \mathbb{R}$, the zero-counting function $N(\sigma, T)$
vanishes identically because $\zeta(s)$ has no zeros on the closed half-plane
$\mathrm{Re}(s) \ge 1$. -/
theorem zetaZeroCount_eq_zero_of_one_le {σ : ℝ} (hσ : 1 ≤ σ) (T : ℝ) :
    zetaZeroCount σ T = 0 := by
  have hemp : zetaZerosInBox σ T = ∅ := by
    refine Finset.eq_empty_iff_forall_notMem.mpr fun ρ hρ ↦ ?_
    obtain ⟨hζ, hlo, _, _⟩ := mem_zetaZerosInBox.mp hρ
    exact riemannZeta_ne_zero_of_one_le_re (hσ.trans hlo) hζ
  rw [zetaZeroCount_eq_sum, hemp, Finset.sum_empty]

/-- Restricting the abscissa range from $\sigma \ge 1 / 2$ to $\sigma \in [1 / 2, 1]$ yields an
equivalent characterization of `HasZeroDensityBound A B`. -/
theorem hasZeroDensityBound_iff_le_one (A B : ℝ) :
    HasZeroDensityBound A B ↔
      ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T → ∀ σ : ℝ, 1 / 2 ≤ σ → σ ≤ 1 →
        (zetaZeroCount σ T : ℝ) ≤ C * T ^ (A * (1 - σ)) * (Real.log T) ^ B := by
  rw [hasZeroDensityBound_iff]
  refine ⟨fun ⟨C, hC, h⟩ ↦ ⟨C, hC, fun T hT σ hσ _ ↦ h T hT σ hσ⟩,
    fun ⟨C, hC, h⟩ ↦ ⟨C, hC, fun T hT σ hσ ↦ ?_⟩⟩
  rcases le_or_gt σ 1 with hσ1 | hσ1
  · exact h T hT σ hσ hσ1
  · rw [zetaZeroCount_eq_zero_of_one_le hσ1.le T, Nat.cast_zero]
    have hT_pos : 0 < T := by linarith
    have hlog_pos : 0 < Real.log T := Real.log_pos (by linarith)
    positivity

/-- Raising the height threshold from $T \ge 2$ to $T \ge 3$ on $\sigma \in [1 / 2, 1]$ yields an
equivalent characterization of `HasZeroDensityBound A B`. -/
theorem hasZeroDensityBound_iff_three_le (A B : ℝ) :
    HasZeroDensityBound A B ↔
      ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 3 ≤ T → ∀ σ : ℝ, 1 / 2 ≤ σ → σ ≤ 1 →
        (zetaZeroCount σ T : ℝ) ≤ C * T ^ (A * (1 - σ)) * (Real.log T) ^ B := by
  rw [hasZeroDensityBound_iff_le_one]
  refine ⟨fun ⟨C, hC, h⟩ ↦ ⟨C, hC, fun T hT σ hσlo hσhi ↦ h T (by linarith) σ hσlo hσhi⟩,
    fun ⟨C₃, hC₃, h₃⟩ ↦ ?_⟩
  set N₃ : ℝ := (zetaZeroCount 0 3 : ℝ) + 1
  set m_T : ℝ := min 1 ((3 : ℝ) ^ (A / 2))
  set m_L : ℝ := min ((Real.log 2) ^ B) ((Real.log 3) ^ B)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hm_T_pos : 0 < m_T := lt_min zero_lt_one (by positivity)
  have hm_L_pos : 0 < m_L := lt_min (Real.rpow_pos_of_pos hlog2_pos B)
    (Real.rpow_pos_of_pos hlog3_pos B)
  set C : ℝ := max C₃ (N₃ / (m_T * m_L))
  refine ⟨C, lt_of_lt_of_le hC₃ (le_max_left _ _), fun T hT2 σ hσlo hσhi ↦ ?_⟩
  have hT_pos : 0 < T := by linarith
  have hlogT_pos : 0 < Real.log T := Real.log_pos (by linarith)
  rcases le_or_gt 3 T with hT3 | hT3
  · calc (zetaZeroCount σ T : ℝ)
        ≤ C₃ * T ^ (A * (1 - σ)) * (Real.log T) ^ B := h₃ T hT3 σ hσlo hσhi
      _ ≤ C * T ^ (A * (1 - σ)) * (Real.log T) ^ B := by
          gcongr; exact le_max_left _ _
  · have hcnt_le : (zetaZeroCount σ T : ℝ) ≤ N₃ := by
      have h1 : zetaZeroCount σ T ≤ zetaZeroCount 0 T := zetaZeroCount_anti_left (by linarith)
      have h2 : zetaZeroCount 0 T ≤ zetaZeroCount 0 3 := zetaZeroCount_mono_right hT3.le
      have hcast : (zetaZeroCount σ T : ℝ) ≤ (zetaZeroCount 0 3 : ℝ) := by
        exact_mod_cast h1.trans h2
      dsimp only [N₃]
      linarith
    have hm_T_le : m_T ≤ T ^ (A * (1 - σ)) := by
      rcases le_or_gt 0 A with hA | hA
      · have h1 : 1 ≤ T ^ (A * (1 - σ)) :=
          Real.one_le_rpow (by linarith) (mul_nonneg hA (by linarith))
        exact (min_le_left _ _).trans h1
      · have hexp_ge : A / 2 ≤ A * (1 - σ) := by nlinarith
        have h1 : (3 : ℝ) ^ (A / 2) ≤ T ^ (A / 2) :=
          Real.rpow_le_rpow_of_nonpos hT_pos hT3.le (by linarith)
        have h2 : T ^ (A / 2) ≤ T ^ (A * (1 - σ)) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) hexp_ge
        exact (min_le_right _ _).trans (h1.trans h2)
    have hm_L_le : m_L ≤ (Real.log T) ^ B := by
      rcases le_or_gt 0 B with hB | hB
      · have h1 : (Real.log 2) ^ B ≤ (Real.log T) ^ B :=
          Real.rpow_le_rpow hlog2_pos.le (Real.log_le_log (by norm_num) hT2) hB
        exact (min_le_left _ _).trans h1
      · have h1 : (Real.log 3) ^ B ≤ (Real.log T) ^ B :=
          Real.rpow_le_rpow_of_nonpos hlogT_pos (Real.log_le_log hT_pos hT3.le) hB.le
        exact (min_le_right _ _).trans h1
    have hprod_le : m_T * m_L ≤ T ^ (A * (1 - σ)) * (Real.log T) ^ B :=
      mul_le_mul hm_T_le hm_L_le hm_L_pos.le (by positivity)
    have hm_pos : 0 < m_T * m_L := mul_pos hm_T_pos hm_L_pos
    calc (zetaZeroCount σ T : ℝ) ≤ N₃ := hcnt_le
      _ = (N₃ / (m_T * m_L)) * (m_T * m_L) := (div_mul_cancel₀ N₃ hm_pos.ne').symm
      _ ≤ (N₃ / (m_T * m_L)) * (T ^ (A * (1 - σ)) * (Real.log T) ^ B) :=
          mul_le_mul_of_nonneg_left hprod_le (by positivity)
      _ ≤ C * (T ^ (A * (1 - σ)) * (Real.log T) ^ B) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      _ = C * T ^ (A * (1 - σ)) * (Real.log T) ^ B := by ring

/-- Monotonicity of `HasZeroDensityBound` in the first exponent $A$: if $A_1 \le A_2$, then
`HasZeroDensityBound A₁ B` implies `HasZeroDensityBound A₂ B`. -/
theorem HasZeroDensityBound.mono_left {A₁ A₂ B : ℝ} (h : HasZeroDensityBound A₁ B)
    (hA : A₁ ≤ A₂) : HasZeroDensityBound A₂ B := by
  rw [hasZeroDensityBound_iff_le_one] at h ⊢
  obtain ⟨C, hC, hbd⟩ := h
  refine ⟨C, hC, fun T hT σ hσlo hσhi ↦ ?_⟩
  have hlog_nn : 0 ≤ (Real.log T) ^ B := Real.rpow_nonneg (Real.log_nonneg (by linarith)) B
  have hrpow : T ^ (A₁ * (1 - σ)) ≤ T ^ (A₂ * (1 - σ)) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (mul_le_mul_of_nonneg_right hA (by linarith))
  exact (hbd T hT σ hσlo hσhi).trans (by gcongr)

/-- Monotonicity of `HasZeroDensityBound` in the logarithmic exponent $B$: if $B_1 \le B_2$, then
`HasZeroDensityBound A B₁` implies `HasZeroDensityBound A B₂`. -/
theorem HasZeroDensityBound.mono_right {A B₁ B₂ : ℝ} (h : HasZeroDensityBound A B₁)
    (hB : B₁ ≤ B₂) : HasZeroDensityBound A B₂ := by
  rw [hasZeroDensityBound_iff_three_le] at h ⊢
  obtain ⟨C, hC, hbd⟩ := h
  have hlog3_ge1 : 1 ≤ Real.log 3 := by
    have h1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    have := Real.log_le_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at this
  refine ⟨C, hC, fun T hT σ hσlo hσhi ↦ ?_⟩
  have hT_pos : 0 < T := by linarith
  have hlog_ge1 : 1 ≤ Real.log T := hlog3_ge1.trans (Real.log_le_log (by norm_num) hT)
  have hlog_mono : (Real.log T) ^ B₁ ≤ (Real.log T) ^ B₂ :=
    Real.rpow_le_rpow_of_exponent_le hlog_ge1 hB
  exact (hbd T hT σ hσlo hσhi).trans (by gcongr)

/-! ### 2. Logarithmic and $\varepsilon$-Form Density Hypotheses -/

/-- The **logarithmic Density Hypothesis** for the Riemann zeta function $\zeta(s)$: there exists
$B > 0$ such that $N(\sigma, T) \ll T^{2(1 - \sigma)} (\log T)^B$ for all $T \ge 2$ and
$\sigma \ge 1 / 2$. -/
@[expose]
def LogDensityHypothesis : Prop :=
  ∃ B : ℝ, 0 < B ∧ HasZeroDensityBound 2 B

/-- Definitional equality for `RiemannZeta.LogDensityHypothesis`. -/
lemma logDensityHypothesis_def :
    LogDensityHypothesis = ∃ B : ℝ, 0 < B ∧ HasZeroDensityBound 2 B :=
  rfl

/-- Unfolding characterization of `RiemannZeta.LogDensityHypothesis`. -/
theorem logDensityHypothesis_iff :
    LogDensityHypothesis ↔ ∃ B : ℝ, 0 < B ∧ HasZeroDensityBound 2 B :=
  Iff.rfl

/-- The **$\varepsilon$-form Density Hypothesis** for the Riemann zeta function $\zeta(s)$: for
every $\varepsilon > 0$, there exists $C > 0$ such that
$N(\sigma, T) \le C T^{2(1 - \sigma) + \varepsilon}$ for all $T \ge 2$ and all
$\sigma \in [1 / 2, 1]$. -/
@[expose]
def DensityHypothesis : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T → ∀ σ : ℝ, 1 / 2 ≤ σ → σ ≤ 1 →
    (zetaZeroCount σ T : ℝ) ≤ C * T ^ (2 * (1 - σ) + ε)

/-- Definitional equality for `RiemannZeta.DensityHypothesis`. -/
lemma densityHypothesis_def :
    DensityHypothesis =
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T → ∀ σ : ℝ, 1 / 2 ≤ σ → σ ≤ 1 →
        (zetaZeroCount σ T : ℝ) ≤ C * T ^ (2 * (1 - σ) + ε) :=
  rfl

/-- Unfolding characterization of `RiemannZeta.DensityHypothesis`. -/
theorem densityHypothesis_iff :
    DensityHypothesis ↔
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T → ∀ σ : ℝ, 1 / 2 ≤ σ → σ ≤ 1 →
        (zetaZeroCount σ T : ℝ) ≤ C * T ^ (2 * (1 - σ) + ε) :=
  Iff.rfl

private lemma exists_log_rpow_le_mul_rpow {B ε : ℝ} (hB : 0 < B) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ T : ℝ, 2 ≤ T → (Real.log T) ^ B ≤ K * T ^ ε := by
  set δ : ℝ := ε / B
  have hδ : 0 < δ := div_pos hε hB
  refine ⟨(δ⁻¹) ^ B, by positivity, fun T hT ↦ ?_⟩
  have hT_pos : 0 < T := by linarith
  have hlog_nn : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have hexp : Real.log T * δ ≤ T ^ δ := by
    rw [Real.rpow_def_of_pos hT_pos]
    linarith [Real.add_one_le_exp (Real.log T * δ)]
  have hlog_le : Real.log T ≤ δ⁻¹ * T ^ δ := by
    rw [inv_mul_eq_div, le_div_iff₀ hδ]
    exact hexp
  calc (Real.log T) ^ B
      ≤ (δ⁻¹ * T ^ δ) ^ B := Real.rpow_le_rpow hlog_nn hlog_le hB.le
    _ = (δ⁻¹) ^ B * (T ^ δ) ^ B := Real.mul_rpow (by positivity) (by positivity)
    _ = (δ⁻¹) ^ B * T ^ (δ * B) := by rw [← Real.rpow_mul hT_pos.le]
    _ = (δ⁻¹) ^ B * T ^ ε := by rw [div_mul_cancel₀ ε hB.ne']

/-- The logarithmic Density Hypothesis implies the $\varepsilon$-form Density Hypothesis. -/
theorem LogDensityHypothesis.densityHypothesis (h : LogDensityHypothesis) :
    DensityHypothesis := by
  obtain ⟨B, hB, hbd⟩ := h
  obtain ⟨C₀, hC₀, hC₀_bd⟩ := (hasZeroDensityBound_iff_le_one 2 B).mp hbd
  intro ε hε
  obtain ⟨K, hK, hlog_le⟩ := exists_log_rpow_le_mul_rpow hB hε
  refine ⟨C₀ * K, mul_pos hC₀ hK, fun T hT σ hσlo hσhi ↦ ?_⟩
  have hT_pos : 0 < T := by linarith
  calc (zetaZeroCount σ T : ℝ)
      ≤ C₀ * T ^ (2 * (1 - σ)) * (Real.log T) ^ B := hC₀_bd T hT σ hσlo hσhi
    _ ≤ C₀ * T ^ (2 * (1 - σ)) * (K * T ^ ε) := by
        gcongr; exact hlog_le T hT
    _ = (C₀ * K) * (T ^ (2 * (1 - σ)) * T ^ ε) := by ring
    _ = (C₀ * K) * T ^ (2 * (1 - σ) + ε) := by rw [← Real.rpow_add hT_pos]

/-- `LogDensityHypothesis` holds if and only if the cardinality of distinct zeros in
`[σ, 1] × [-T, T]` satisfies an upper bound of the form $C T^{2(1 - \sigma)} (\log T)^B$ for some
$B > 0$ and $C > 0$. -/
theorem logDensityHypothesis_iff_card :
    LogDensityHypothesis ↔
      ∃ B : ℝ, 0 < B ∧ ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T → ∀ σ : ℝ, 1 / 2 ≤ σ →
        ((zetaZerosInBox σ T).card : ℝ) ≤ C * T ^ (2 * (1 - σ)) * (Real.log T) ^ B := by
  rw [logDensityHypothesis_iff]
  constructor
  · rintro ⟨B, hB, C, hC, hbd⟩
    refine ⟨B, hB, C, hC, fun T hT σ hσ ↦ ?_⟩
    have hcard_le : (zetaZerosInBox σ T).card ≤ zetaZeroCount σ T := by
      rw [zetaZeroCount_eq_sum, Finset.card_eq_sum_ones]
      refine Finset.sum_le_sum fun ρ hρ ↦ ?_
      obtain ⟨hζ, _, _, _⟩ := mem_zetaZerosInBox.mp hρ
      obtain ⟨_, hre1⟩ := re_mem_Ioo_of_mem_zetaZerosInBox (by linarith : 0 ≤ σ) hρ
      have hne1 : ρ ≠ 1 := fun h ↦ by rw [h, one_re] at hre1; linarith
      exact zetaZeroOrder_pos_of_eq_zero hζ hne1
    exact (Nat.cast_le.mpr hcard_le).trans (hbd T hT σ hσ)
  · rintro ⟨B, hB, C, hC, hcard⟩
    obtain ⟨C_J, hC_J, hball⟩ := exists_sum_zetaZeroOrder_closedBall_le
    refine ⟨B + 1, by linarith, 2 * C_J * C, by positivity, fun T hT σ hσ ↦ ?_⟩
    have hlogT_pos : 0 < Real.log T := Real.log_pos (by linarith)
    have hord_le : ∀ ρ ∈ zetaZerosInBox σ T, (zetaZeroOrder ρ : ℝ) ≤ 2 * C_J * Real.log T := by
      intro ρ hρ
      obtain ⟨hζ, _, _, him⟩ := mem_zetaZerosInBox.mp hρ
      obtain ⟨hre0, hre1⟩ := re_mem_Ioo_of_mem_zetaZerosInBox (by linarith : 0 ≤ σ) hρ
      have hne1 : ρ ≠ 1 := fun h ↦ by rw [h, one_re] at hre1; linarith
      have hζ₁ : riemannZeta₁ ρ = 0 := (riemannZeta₁_eq_zero_iff hne1).mpr hζ
      set c : ℂ := (2 : ℂ) + (ρ.im : ℂ) * I
      have hmem_ball : ρ ∈ zetaZerosInClosedBall c 4 := by
        rw [mem_zetaZerosInClosedBall]
        refine ⟨?_, hζ₁⟩
        rw [Metric.mem_closedBall, dist_eq_norm]
        have hre_diff : |(ρ - c).re| ≤ 2 := by
          simp only [c, sub_re, add_re, re_ofNat, ofReal_re, mul_re, I_re, mul_zero, ofReal_im,
            I_im, mul_one, sub_self, add_zero]
          rw [abs_le]; constructor <;> linarith
        have him_diff : |(ρ - c).im| = 0 := by
          simp [c]
        exact (Complex.norm_le_abs_re_add_abs_im (ρ - c)).trans (by linarith)
      have hle_sum : (zetaZeroOrder ρ : ℝ) ≤
          ((∑ u ∈ zetaZerosInClosedBall c 4, zetaZeroOrder u : ℕ) : ℝ) := by
        exact_mod_cast Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hmem_ball
      have hlog_im : Real.log (|ρ.im| + 2) ≤ 2 * Real.log T := by
        have hsq : |ρ.im| + 2 ≤ T ^ (2 : ℕ) := by nlinarith
        calc Real.log (|ρ.im| + 2)
            ≤ Real.log (T ^ (2 : ℕ)) := Real.log_le_log (by positivity) hsq
          _ = 2 * Real.log T := by rw [Real.log_pow]; push_cast; rfl
      calc (zetaZeroOrder ρ : ℝ)
          ≤ C_J * Real.log (|ρ.im| + 2) := hle_sum.trans (hball ρ.im)
        _ ≤ C_J * (2 * Real.log T) := mul_le_mul_of_nonneg_left hlog_im hC_J.le
        _ = 2 * C_J * Real.log T := by ring
    calc (zetaZeroCount σ T : ℝ)
        = ∑ ρ ∈ zetaZerosInBox σ T, (zetaZeroOrder ρ : ℝ) := by
          rw [zetaZeroCount_eq_sum, Nat.cast_sum]
      _ ≤ ∑ _ρ ∈ zetaZerosInBox σ T, (2 * C_J * Real.log T) := Finset.sum_le_sum hord_le
      _ = ((zetaZerosInBox σ T).card : ℝ) * (2 * C_J * Real.log T) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (C * T ^ (2 * (1 - σ)) * (Real.log T) ^ B) * (2 * C_J * Real.log T) := by
          gcongr; exact hcard T hT σ hσ
      _ = (2 * C_J * C) * T ^ (2 * (1 - σ)) * ((Real.log T) ^ B * Real.log T) := by ring
      _ = (2 * C_J * C) * T ^ (2 * (1 - σ)) * (Real.log T) ^ (B + 1) := by
          rw [Real.rpow_add_one hlogT_pos.ne' B]

/-! ### 3. Conditional Consequences of RH and GRH -/

/-- Under the classical `RiemannHypothesis`, $\zeta(s)$ satisfies the zero-density bound with
exponents $(2, 1)$: $N(\sigma, T) \ll T^{2(1 - \sigma)} \log T$ for all $T \ge 2$ and
$\sigma \ge 1 / 2$. -/
theorem hasZeroDensityBound_two_one_of_riemannHypothesis (hRH : _root_.RiemannHypothesis) :
    HasZeroDensityBound 2 1 := by
  obtain ⟨C, hC, hzero⟩ := exists_zetaZeroCount_zero_le
  refine ⟨C, hC, fun T hT σ hσ ↦ ?_⟩
  have hT_pos : 0 < T := by linarith
  have hlogT_pos : 0 < Real.log T := Real.log_pos (by linarith)
  rcases eq_or_lt_of_le hσ with rfl | hσ_gt
  · have hanti : (zetaZeroCount (1 / 2) T : ℝ) ≤ (zetaZeroCount 0 T : ℝ) := by
      exact_mod_cast zetaZeroCount_anti_left (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hexp : (2 : ℝ) * (1 - 1 / 2) = 1 := by norm_num
    rw [hexp, Real.rpow_one, Real.rpow_one]
    exact hanti.trans (hzero T hT)
  · have hemp : zetaZerosInBox σ T = ∅ := by
      refine Finset.eq_empty_iff_forall_notMem.mpr fun ρ hρ ↦ ?_
      obtain ⟨hζ, hlo, _, _⟩ := mem_zetaZerosInBox.mp hρ
      obtain ⟨hre0, hre1⟩ := re_mem_Ioo_of_mem_zetaZerosInBox (by linarith : 0 ≤ σ) hρ
      have hhalf : ρ.re = 1 / 2 := riemannHypothesis_iff_strip.mp hRH ρ hre0 hre1 hζ
      linarith
    rw [zetaZeroCount_eq_sum, hemp, Finset.sum_empty, Nat.cast_zero]
    positivity

/-- The classical `RiemannHypothesis` implies `LogDensityHypothesis`. -/
theorem logDensityHypothesis_of_riemannHypothesis (hRH : _root_.RiemannHypothesis) :
    LogDensityHypothesis :=
  ⟨1, zero_lt_one, hasZeroDensityBound_two_one_of_riemannHypothesis hRH⟩

/-- The classical `RiemannHypothesis` implies the $\varepsilon$-form `DensityHypothesis`. -/
theorem densityHypothesis_of_riemannHypothesis (hRH : _root_.RiemannHypothesis) :
    DensityHypothesis :=
  (logDensityHypothesis_of_riemannHypothesis hRH).densityHypothesis

/-- The `GeneralizedRiemannHypothesis` implies `LogDensityHypothesis`. -/
theorem logDensityHypothesis_of_generalizedRiemannHypothesis
    (hGRH : _root_.GeneralizedRiemannHypothesis) : LogDensityHypothesis :=
  logDensityHypothesis_of_riemannHypothesis hGRH.riemannHypothesis

/-! ### 4. Unconditional Huxley Witness and Critical-Line Sharpness -/

/-- **Huxley's unconditional zero-density bound:** there exists $B > 0$ such that
`HasZeroDensityBound (12 / 5) B` holds unconditionally. -/
theorem exists_hasZeroDensityBound_twelve_fifths :
    ∃ B : ℝ, 0 < B ∧ HasZeroDensityBound (12 / 5) B := by
  obtain ⟨C, B₀, hC, _, hhux⟩ := exists_huxley_zero_density
  have hB₀ : HasZeroDensityBound (12 / 5) B₀ :=
    (hasZeroDensityBound_iff_three_le (12 / 5) B₀).mpr ⟨C, hC, hhux⟩
  exact ⟨max B₀ 1, lt_of_lt_of_le zero_lt_one (le_max_right B₀ 1),
    hB₀.mono_right (le_max_left B₀ 1)⟩

private lemma one_le_zetaZeroCount_half {T : ℝ}
    (hT : riemannZetaCriticalLineOrdinate 0 ≤ T) :
    1 ≤ zetaZeroCount (1 / 2) T := by
  set ρ₀ : ℂ := riemannZetaCriticalLineZero 0
  have hζ : riemannZeta ρ₀ = 0 := riemannZeta_criticalLineZero_eq_zero 0
  have hre : ρ₀.re = 1 / 2 := riemannZetaCriticalLineZero_re 0
  have him : ρ₀.im = riemannZetaCriticalLineOrdinate 0 := riemannZetaCriticalLineZero_im 0
  have hpos : 0 < riemannZetaCriticalLineOrdinate 0 := riemannZetaCriticalLineOrdinate_pos 0
  have hmem : ρ₀ ∈ zetaZerosInBox (1 / 2) T :=
    mem_zetaZerosInBox.mpr ⟨hζ, by linarith, by linarith, by rw [him, abs_of_pos hpos]; exact hT⟩
  have hne1 : ρ₀ ≠ 1 := fun h ↦ by rw [h, one_re] at hre; norm_num at hre
  have hord : 1 ≤ zetaZeroOrder ρ₀ := zetaZeroOrder_pos_of_eq_zero hζ hne1
  rw [zetaZeroCount_eq_sum]
  exact hord.trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hmem)

/-- Unconditional sharpness via Hardy's critical-line zeros: `HasZeroDensityBound A B` is false
whenever $A < 0$, for every $B \in \mathbb{R}$. -/
theorem not_hasZeroDensityBound_of_neg {A B : ℝ} (hA : A < 0) :
    ¬ HasZeroDensityBound A B := by
  intro h
  set B₁ : ℝ := max B 1
  have hB₁_pos : 0 < B₁ := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
  obtain ⟨C, hC, hbd⟩ :=
    (hasZeroDensityBound_iff_three_le A B₁).mp (h.mono_right (le_max_left B 1))
  set η : ℝ := -A / 4
  have hη : 0 < η := by dsimp only [η]; linarith
  obtain ⟨K, hK, hlog⟩ := exists_log_rpow_le_mul_rpow hB₁_pos hη
  set τ₀ : ℝ := riemannZetaCriticalLineOrdinate 0
  set T : ℝ := max (max 3 τ₀) ((C * K + 1) ^ (η⁻¹))
  have hT3 : 3 ≤ T := (le_max_left 3 τ₀).trans (le_max_left _ _)
  have hTτ : τ₀ ≤ T := (le_max_right 3 τ₀).trans (le_max_left _ _)
  have hT_big : (C * K + 1) ^ (η⁻¹) ≤ T := le_max_right _ _
  have hT_pos : 0 < T := by linarith
  have h1_le : (1 : ℝ) ≤ (zetaZeroCount (1 / 2) T : ℝ) := by
    exact_mod_cast one_le_zetaZeroCount_half hTτ
  have hexp_eq : A * (1 - (1 / 2 : ℝ)) = -2 * η := by dsimp only [η]; ring
  have hub : (zetaZeroCount (1 / 2) T : ℝ) ≤ (C * K) * T ^ (-η) := by
    calc (zetaZeroCount (1 / 2) T : ℝ)
        ≤ C * T ^ (A * (1 - 1 / 2)) * (Real.log T) ^ B₁ :=
          hbd T hT3 (1 / 2) le_rfl (by norm_num)
      _ ≤ C * T ^ (-2 * η) * (K * T ^ η) := by
          rw [hexp_eq]; gcongr; exact hlog T (by linarith)
      _ = (C * K) * (T ^ (-2 * η) * T ^ η) := by ring
      _ = (C * K) * T ^ (-η) := by
          rw [← Real.rpow_add hT_pos]; congr 2; ring
  have hCK_le : C * K + 1 ≤ T ^ η := by
    calc C * K + 1
        = ((C * K + 1) ^ (η⁻¹)) ^ η := by
          rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hη.ne', Real.rpow_one]
      _ ≤ T ^ η := Real.rpow_le_rpow (by positivity) hT_big hη.le
  have hmul : T ^ η ≤ (C * K) * (T ^ (-η) * T ^ η) := by
    have hpos_eta : 0 < T ^ η := Real.rpow_pos_of_pos hT_pos η
    nlinarith [h1_le.trans hub]
  rw [← Real.rpow_add hT_pos, neg_add_cancel, Real.rpow_zero, mul_one] at hmul
  linarith

/-- Unconditional sharpness at $A = 0$ via Hardy's critical-line zeros: `HasZeroDensityBound 0 B`
is false whenever $B < 0$. -/
theorem not_hasZeroDensityBound_zero_of_neg {B : ℝ} (hB : B < 0) :
    ¬ HasZeroDensityBound 0 B := by
  rintro ⟨C, hC, hbd⟩
  set μ : ℝ := -B
  have hμ : 0 < μ := by dsimp only [μ]; linarith
  set L : ℝ := max 2 ((C + 1) ^ (μ⁻¹))
  set τ₀ : ℝ := riemannZetaCriticalLineOrdinate 0
  set T : ℝ := max (max 2 τ₀) (Real.exp L)
  have hT2 : 2 ≤ T := (le_max_left 2 τ₀).trans (le_max_left _ _)
  have hTτ : τ₀ ≤ T := (le_max_right 2 τ₀).trans (le_max_left _ _)
  have hT_exp : Real.exp L ≤ T := le_max_right _ _
  have h1_le : (1 : ℝ) ≤ (zetaZeroCount (1 / 2) T : ℝ) := by
    exact_mod_cast one_le_zetaZeroCount_half hTτ
  have hlog_ge : L ≤ Real.log T := by
    have := Real.log_le_log (Real.exp_pos L) hT_exp
    rwa [Real.log_exp] at this
  have hlog_pos : 0 < Real.log T := lt_of_lt_of_le (by positivity : 0 < L) hlog_ge
  have hC1_le : C + 1 ≤ (Real.log T) ^ μ := by
    have hL_ge : (C + 1) ^ (μ⁻¹) ≤ Real.log T := (le_max_right 2 _).trans hlog_ge
    calc C + 1
        = ((C + 1) ^ (μ⁻¹)) ^ μ := by
          rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hμ.ne', Real.rpow_one]
      _ ≤ (Real.log T) ^ μ := Real.rpow_le_rpow (by positivity) hL_ge hμ.le
  have hub := hbd T hT2 (1 / 2) le_rfl
  rw [zero_mul, Real.rpow_zero, mul_one, show B = -μ by dsimp only [μ]; ring,
    Real.rpow_neg hlog_pos.le] at hub
  have hpos_mu : 0 < (Real.log T) ^ μ := Real.rpow_pos_of_pos hlog_pos μ
  have hle_C : (Real.log T) ^ μ ≤ C := by
    have hmul := mul_le_mul_of_nonneg_right (h1_le.trans hub) hpos_mu.le
    rwa [one_mul, mul_assoc, inv_mul_cancel₀ hpos_mu.ne', mul_one] at hmul
  linarith

end RiemannZeta
