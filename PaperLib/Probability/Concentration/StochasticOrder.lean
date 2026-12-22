module

public import PaperLib.Statistics.Asymptotic.StochasticOrder
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.Linarith

/-!
# Stochastic Order Notation ($O_{\mathbb{P}}$ and $\Omega_{\mathbb{P}}$)

Probabilistic big-$O$ and big-$\Omega$ order relations for sequences of real-valued and
extended nonnegative real-valued (`ℝ≥0∞`) random variables on varying measurable spaces
$(\Omega_n, \mathcal{F}_n, \mu_n)$, factored onto `ProbabilityTheory.IsBigOInProbabilityAt`
from `PaperLib.Statistics.Asymptotic.StochasticOrder` and formulated in multiplication form to
avoid division-by-zero and `ENNReal.toReal ⊤ = 0` totalization artifacts, together with their
algebraic and probabilistic calculus under standard Lean axioms.

1. **Real-valued definitions, characterizations, and canonical bridges**:
   - `ProbabilityTheory.IsBigOProb` (`a = O_P(b)`): for every `δ ∈ (0, 1)`, there exist
     `N : ℕ` and `C > 0` such that `(μ n).real {ω | C * |b n ω| < |a n ω|} < δ` for all
     `n > N`, implemented via `ProbabilityTheory.IsBigOInProbabilityAt atTop`.
   - `ProbabilityTheory.IsBigOmegaProb` (`a = Ω_P(b)`): defined as `IsBigOProb μ b a`, with
     equivalent lower-bound formulation `ProbabilityTheory.isBigOmegaProb_iff` via `c = C⁻¹`.
   - `ProbabilityTheory.isBigOProb_iff_div`: equivalence with the ratio tail
     `(μ n).real {ω | C < |a n ω / b n ω|} < δ` under the pointwise nonvanishing guard
     `∀ n ω, b n ω ≠ 0`.
   - `ProbabilityTheory.isBigOProb_const_right_iff` and
     `ProbabilityTheory.isBigOmegaProb_const_right_iff`: direct bridges to
     `ProbabilityTheory.IsBigOInProbabilityAt` and `ProbabilityTheory.IsBigOmegaInProbabilityAt`
     for deterministic rate sequences.
2. **Algebraic and probabilistic calculus**:
   - Preorder properties (`IsBigOProb.refl`, `IsBigOProb.trans`, `IsBigOProb.mono_left`,
     `IsBigOProb.mono_right`), algebraic closure (`IsBigOProb.zero_left`,
     `IsBigOProb.const_mul_left`, `IsBigOProb.const_mul_right`, `IsBigOProb.neg_left`,
     `IsBigOProb.add`, `IsBigOProb.sub`, `IsBigOProb.mul`, `IsBigOProb.sum`).
   - Probabilistic criteria (`IsBigOProb.of_eventually_le`, `IsBigOProb.of_high_prob`,
     `IsBigOProb.of_high_prob_measurableSet`, `IsBigOProb.high_prob`,
     `IsBigOProb.of_tendsto_measureReal_gt_zero`).
   - Dual calculus for `IsBigOmegaProb` (`IsBigOmegaProb.refl`, `IsBigOmegaProb.trans`,
     `IsBigOmegaProb.mono_left`, `IsBigOmegaProb.mono_right`, `IsBigOmegaProb.const_mul_left`,
     `IsBigOmegaProb.neg_left`, `IsBigOmegaProb.mul`).
3. **Extended nonnegative real (`ℝ≥0∞`) stochastic orders**:
   - `ProbabilityTheory.IsBigOProbENNReal` and `ProbabilityTheory.IsBigOmegaProbENNReal`,
     which treat `a n ω = ⊤` faithfully (`⊤` satisfies `Ω_P` and fails `O_P`), agree with
     `IsBigOProb`/`IsBigOmegaProb` on `fun n ω ↦ ENNReal.ofReal |a n ω|`, and provide
     monotonicity, high-probability, eventual-bound, and vanishing-tail criteria.
4. **Concrete examples and sharpness**:
   - `ProbabilityTheory.isBigOProb_zero_one`, `ProbabilityTheory.not_isBigOmegaProb_zero_one`,
     `ProbabilityTheory.isBigOmegaProb_self_dirac`,
     `ProbabilityTheory.isBigOmegaProbENNReal_top_dirac`, and
     `ProbabilityTheory.not_isBigOProbENNReal_top_dirac` on `Unit` with `Measure.dirac ()`.

## Main declarations

- `ProbabilityTheory.IsBigOProb`, `ProbabilityTheory.IsBigOmegaProb`.
- `ProbabilityTheory.isBigOProb_def`, `ProbabilityTheory.isBigOmegaProb_def`,
  `ProbabilityTheory.isBigOmegaProb_iff`, `ProbabilityTheory.isBigOProb_iff_div`,
  `ProbabilityTheory.isBigOProb_const_right_iff`,
  `ProbabilityTheory.isBigOmegaProb_const_right_iff`.
- `ProbabilityTheory.IsBigOProb.refl`, `ProbabilityTheory.IsBigOProb.zero_left`,
  `ProbabilityTheory.IsBigOProb.mono_left`, `ProbabilityTheory.IsBigOProb.mono_right`,
  `ProbabilityTheory.IsBigOProb.trans`, `ProbabilityTheory.IsBigOProb.const_mul_left`,
  `ProbabilityTheory.IsBigOProb.const_mul_right`, `ProbabilityTheory.IsBigOProb.neg_left`,
  `ProbabilityTheory.IsBigOProb.add`, `ProbabilityTheory.IsBigOProb.sub`,
  `ProbabilityTheory.IsBigOProb.mul`, `ProbabilityTheory.IsBigOProb.sum`.
- `ProbabilityTheory.IsBigOProb.of_eventually_le`, `ProbabilityTheory.IsBigOProb.of_high_prob`,
  `ProbabilityTheory.IsBigOProb.of_high_prob_measurableSet`,
  `ProbabilityTheory.IsBigOProb.high_prob`,
  `ProbabilityTheory.IsBigOProb.of_tendsto_measureReal_gt_zero`.
- `ProbabilityTheory.IsBigOmegaProb.refl`, `ProbabilityTheory.IsBigOmegaProb.trans`,
  `ProbabilityTheory.IsBigOmegaProb.mono_left`, `ProbabilityTheory.IsBigOmegaProb.mono_right`,
  `ProbabilityTheory.IsBigOmegaProb.const_mul_left`, `ProbabilityTheory.IsBigOmegaProb.neg_left`,
  `ProbabilityTheory.IsBigOmegaProb.mul`.
- `ProbabilityTheory.IsBigOProbENNReal`, `ProbabilityTheory.IsBigOmegaProbENNReal`,
  `ProbabilityTheory.isBigOProbENNReal_def`, `ProbabilityTheory.isBigOmegaProbENNReal_def`,
  `ProbabilityTheory.isBigOProbENNReal_ofReal_abs_iff`,
  `ProbabilityTheory.isBigOmegaProbENNReal_ofReal_abs_iff`,
  `ProbabilityTheory.IsBigOProbENNReal.zero_left`,
  `ProbabilityTheory.IsBigOProbENNReal.mono_left`,
  `ProbabilityTheory.IsBigOProbENNReal.mono_right`,
  `ProbabilityTheory.IsBigOProbENNReal.of_eventually_le`,
  `ProbabilityTheory.IsBigOProbENNReal.of_high_prob_measurableSet`,
  `ProbabilityTheory.IsBigOProbENNReal.of_tendsto_measureReal_gt_zero`,
  `ProbabilityTheory.IsBigOmegaProbENNReal.top_left`,
  `ProbabilityTheory.IsBigOmegaProbENNReal.mono_left`,
  `ProbabilityTheory.IsBigOmegaProbENNReal.mono_right`,
  `ProbabilityTheory.IsBigOmegaProbENNReal.of_eventually_ge`,
  `ProbabilityTheory.IsBigOmegaProbENNReal.of_high_prob_measurableSet`,
  `ProbabilityTheory.IsBigOmegaProbENNReal.of_tendsto_measureReal_lt_zero`.
- `ProbabilityTheory.isBigOProb_zero_one`, `ProbabilityTheory.not_isBigOmegaProb_zero_one`,
  `ProbabilityTheory.isBigOmegaProb_self_dirac`,
  `ProbabilityTheory.isBigOmegaProbENNReal_top_dirac`,
  `ProbabilityTheory.not_isBigOProbENNReal_top_dirac`.

## References

* Ezequiel Smucler, Ludovico Lanni, David Masip, *A note on the properties of the confidence set
  for the local average treatment effect obtained by inverting the score test*, arXiv:2506.10449
  (2025) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal

namespace ProbabilityTheory

/-! ### Private canonical bridge helpers -/

private lemma isBigOInProbabilityAt_one_iff_prob {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} {X : ∀ n, Ω n → ℝ} {E : ∀ n, ℝ → Set (Ω n)}
    (hE : ∀ C : ℝ, 0 < C → ∀ n : ℕ, C < (n : ℝ) + 1 →
      {ω | C * |(1 : ℝ)| < |X n ω|} = E n C) :
    IsBigOInProbabilityAt atTop μ X (fun _ ↦ 1) ↔
      ∀ δ : ℝ, 0 < δ → δ < 1 →
        ∃ (N : ℕ) (C : ℝ), 0 < C ∧ ∀ n, N < n → (μ n).real (E n C) < δ := by
  rw [isBigOInProbabilityAt_iff]
  constructor
  · intro h δ hδ0 hδ1
    obtain ⟨M, hM, htail⟩ := h (δ / 2) (half_pos hδ0)
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp htail
    refine ⟨max N₀ ⌈M⌉₊, M, hM, fun n hn ↦ ?_⟩
    have hnN₀ : N₀ ≤ n := (le_max_left N₀ ⌈M⌉₊).trans hn.le
    have hMn : M < (n : ℝ) + 1 :=
      (Nat.le_ceil M).trans_lt (by
        exact_mod_cast ((le_max_right N₀ ⌈M⌉₊).trans_lt hn).trans (Nat.lt_succ_self n))
    rw [← hE M hM n hMn]
    exact (hN₀ n hnN₀).trans_lt (half_lt_self hδ0)
  · intro h ε hε
    let δ : ℝ := min ε (1 / 2)
    have hδ0 : 0 < δ := lt_min hε (by norm_num)
    have hδ1 : δ < 1 := (min_le_right ε (1 / 2)).trans_lt (by norm_num)
    obtain ⟨N, C, hC, hN⟩ := h δ hδ0 hδ1
    refine ⟨C, hC, eventually_atTop.mpr ⟨max (N + 1) ⌈C⌉₊, fun n hn ↦ ?_⟩⟩
    have hnN : N < n := Nat.lt_of_succ_le ((le_max_left (N + 1) ⌈C⌉₊).trans hn)
    have hCn : C < (n : ℝ) + 1 :=
      (Nat.le_ceil C).trans_lt (by
        exact_mod_cast ((le_max_right (N + 1) ⌈C⌉₊).trans hn).trans_lt (Nat.lt_succ_self n))
    rw [hE C hC n hCn]
    exact (hN n hnN).le.trans (min_le_left ε (1 / 2))

private noncomputable def stochasticProbRatio {Ω : ℕ → Type*} (a b : ∀ n, Ω n → ℝ)
    (n : ℕ) (ω : Ω n) : ℝ :=
  if b n ω = 0 then (if a n ω = 0 then 0 else (n : ℝ) + 1) else a n ω / b n ω

private lemma set_stochasticProbRatio_eq {Ω : ℕ → Type*} (a b : ∀ n, Ω n → ℝ)
    {C : ℝ} (hC : 0 < C) {n : ℕ} (hCn : C < (n : ℝ) + 1) :
    {ω : Ω n | C * |(1 : ℝ)| < |stochasticProbRatio a b n ω|} =
      {ω : Ω n | C * |b n ω| < |a n ω|} := by
  ext ω
  simp only [mem_ofPred_eq, abs_one, mul_one, stochasticProbRatio]
  by_cases hb : b n ω = 0
  · by_cases ha : a n ω = 0
    · simp [hb, ha, not_lt.mpr hC.le]
    · simp [hb, ha, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1), hCn, abs_pos.mpr ha]
  · simp [hb, abs_div, lt_div_iff₀ (abs_pos.mpr hb)]

/-! ### Definitions and characterizations -/

section Defs

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]

/-- Probabilistic big-$O$ notation (`a = O_P(b)`), factored onto
`ProbabilityTheory.IsBigOInProbabilityAt atTop`: for every `δ ∈ (0, 1)`, there exist a
threshold `N : ℕ` and a positive constant `C : ℝ` such that the tail event
`{ω | C * |b n ω| < |a n ω|}` has `μ n`-measure strictly less than `δ` for all `n > N`.

The multiplicative form `C * |b n ω| < |a n ω|` avoids division-by-zero artifacts when `b n ω`
vanishes. -/
def IsBigOProb (μ : ∀ n, Measure (Ω n)) (a b : ∀ n, Ω n → ℝ) : Prop :=
  IsBigOInProbabilityAt atTop μ (stochasticProbRatio a b) (fun _ ↦ 1)

/-- Probabilistic big-$\Omega$ notation (`a = Ω_P(b)`), defined dually as `IsBigOProb μ b a`. -/
def IsBigOmegaProb (μ : ∀ n, Measure (Ω n)) (a b : ∀ n, Ω n → ℝ) : Prop :=
  IsBigOProb μ b a

/-- Definitional unfolding lemma for `IsBigOProb`. -/
theorem isBigOProb_def (μ : ∀ n, Measure (Ω n)) (a b : ∀ n, Ω n → ℝ) :
    IsBigOProb μ a b ↔
      ∀ δ : ℝ, 0 < δ → δ < 1 →
        ∃ (N : ℕ) (C : ℝ), 0 < C ∧ ∀ n, N < n →
          (μ n).real {ω | C * |b n ω| < |a n ω|} < δ :=
  isBigOInProbabilityAt_one_iff_prob fun _ hC _ hCn ↦ set_stochasticProbRatio_eq a b hC hCn

/-- Definitional unfolding lemma for `IsBigOmegaProb`. -/
theorem isBigOmegaProb_def (μ : ∀ n, Measure (Ω n)) (a b : ∀ n, Ω n → ℝ) :
    IsBigOmegaProb μ a b ↔ IsBigOProb μ b a :=
  Iff.rfl

/-- Bridge to canonical filter-indexed stochastic boundedness: for a deterministic rate sequence
`r : ℕ → ℝ`, `IsBigOProb μ a (fun n _ ↦ r n)` coincides unconditionally with
`IsBigOInProbabilityAt atTop μ a r`. -/
theorem isBigOProb_const_right_iff (μ : ∀ n, Measure (Ω n)) (a : ∀ n, Ω n → ℝ)
    (r : ℕ → ℝ) :
    IsBigOProb μ a (fun n _ ↦ r n) ↔ IsBigOInProbabilityAt atTop μ a r := by
  rw [isBigOProb_def, isBigOInProbabilityAt_iff]
  constructor
  · intro h ε hε
    let δ : ℝ := min ε (1 / 2)
    have hδ0 : 0 < δ := lt_min hε (by norm_num)
    have hδ1 : δ < 1 := (min_le_right ε (1 / 2)).trans_lt (by norm_num)
    obtain ⟨N, C, hC, hN⟩ := h δ hδ0 hδ1
    refine ⟨C, hC, eventually_atTop.mpr ⟨N + 1, fun n hn ↦ ?_⟩⟩
    exact (hN n (Nat.lt_of_succ_le hn)).le.trans (min_le_left ε (1 / 2))
  · intro h δ hδ0 _
    obtain ⟨M, hM, htail⟩ := h (δ / 2) (half_pos hδ0)
    obtain ⟨N, hN⟩ := eventually_atTop.mp htail
    exact ⟨N, M, hM, fun n hn ↦ (hN n hn.le).trans_lt (half_lt_self hδ0)⟩

/-- Equivalent lower-tail characterization of `IsBigOmegaProb μ a b`: for every `δ ∈ (0, 1)`,
there exist `N : ℕ` and `c > 0` such that `(μ n).real {ω | |a n ω| < c * |b n ω|} < δ` for all
`n > N`. -/
theorem isBigOmegaProb_iff (μ : ∀ n, Measure (Ω n)) (a b : ∀ n, Ω n → ℝ) :
    IsBigOmegaProb μ a b ↔
      ∀ δ : ℝ, 0 < δ → δ < 1 →
        ∃ (N : ℕ) (c : ℝ), 0 < c ∧ ∀ n, N < n →
          (μ n).real {ω | |a n ω| < c * |b n ω|} < δ := by
  rw [isBigOmegaProb_def, isBigOProb_def]
  constructor
  · intro h δ hδ0 hδ1
    obtain ⟨N, C, hC, hN⟩ := h δ hδ0 hδ1
    refine ⟨N, C⁻¹, inv_pos.mpr hC, fun n hn ↦ ?_⟩
    have hset : {ω | |a n ω| < C⁻¹ * |b n ω|} = {ω | C * |a n ω| < |b n ω|} := by
      ext ω
      simp only [mem_ofPred_eq, lt_inv_mul_iff₀ hC]
    rw [hset]
    exact hN n hn
  · intro h δ hδ0 hδ1
    obtain ⟨N, c, hc, hN⟩ := h δ hδ0 hδ1
    refine ⟨N, c⁻¹, inv_pos.mpr hc, fun n hn ↦ ?_⟩
    have hset : {ω | c⁻¹ * |a n ω| < |b n ω|} = {ω | |a n ω| < c * |b n ω|} := by
      ext ω
      simp only [mem_ofPred_eq, inv_mul_lt_iff₀ hc]
    rw [hset]
    exact hN n hn

/-- Bridge to canonical filter-indexed stochastic lower boundedness: for finite measures and an
eventually nonzero deterministic rate sequence `r : ℕ → ℝ`, `IsBigOmegaProb μ a (fun n _ ↦ r n)`
coincides with `IsBigOmegaInProbabilityAt atTop μ a r`. -/
theorem isBigOmegaProb_const_right_iff {μ : ∀ n, Measure (Ω n)}
    [∀ n, IsFiniteMeasure (μ n)] {a : ∀ n, Ω n → ℝ} {r : ℕ → ℝ}
    (hr : ∀ᶠ n in atTop, r n ≠ 0) :
    IsBigOmegaProb μ a (fun n _ ↦ r n) ↔ IsBigOmegaInProbabilityAt atTop μ a r := by
  rw [isBigOmegaProb_iff, isBigOmegaInProbabilityAt_iff]
  constructor
  · intro h ε hε
    let δ : ℝ := min ε (1 / 2)
    have hδ0 : 0 < δ := lt_min hε (by norm_num)
    have hδ1 : δ < 1 := (min_le_right ε (1 / 2)).trans_lt (by norm_num)
    obtain ⟨N, c, hc, hN⟩ := h δ hδ0 hδ1
    refine ⟨c / 2, half_pos hc,
      ((eventually_gt_atTop N).and hr).mono fun n ⟨hn, hrn⟩ ↦ ?_⟩
    have hrpos : 0 < |r n| := abs_pos.mpr hrn
    have hsub : {ω | |a n ω| ≤ (c / 2) * |r n|} ⊆ {ω | |a n ω| < c * |r n|} :=
      fun ω hω ↦ by simp only [mem_ofPred_eq] at hω ⊢; nlinarith
    exact (measureReal_mono hsub).trans ((hN n hn).le.trans (min_le_left ε (1 / 2)))
  · intro h δ hδ0 _
    obtain ⟨c, hc, htail⟩ := h (δ / 2) (half_pos hδ0)
    obtain ⟨N, hN⟩ := eventually_atTop.mp htail
    refine ⟨N, c, hc, fun n hn ↦ ?_⟩
    have hsub : {ω | |a n ω| < c * |r n|} ⊆ {ω | |a n ω| ≤ c * |r n|} := fun ω hω ↦
      le_of_lt (show |a n ω| < c * |r n| from hω)
    exact (measureReal_mono (μ := μ n) hsub).trans_lt ((hN n hn.le).trans_lt (half_lt_self hδ0))

/-- Ratio characterization of `IsBigOProb μ a b` when the denominator `b` is everywhere
nonzero. -/
theorem isBigOProb_iff_div (μ : ∀ n, Measure (Ω n)) (a b : ∀ n, Ω n → ℝ)
    (hb : ∀ n ω, b n ω ≠ 0) :
    IsBigOProb μ a b ↔
      ∀ δ : ℝ, 0 < δ → δ < 1 →
        ∃ (N : ℕ) (C : ℝ), 0 < C ∧ ∀ n, N < n →
          (μ n).real {ω | C < |a n ω / b n ω|} < δ := by
  rw [isBigOProb_def]
  constructor <;> intro h δ hδ0 hδ1
  · obtain ⟨N, C, hC, hN⟩ := h δ hδ0 hδ1
    refine ⟨N, C, hC, fun n hn ↦ ?_⟩
    have hset : {ω | C < |a n ω / b n ω|} = {ω | C * |b n ω| < |a n ω|} := by
      ext ω
      simp only [mem_ofPred_eq, abs_div, lt_div_iff₀ (abs_pos.mpr (hb n ω))]
    rw [hset]
    exact hN n hn
  · obtain ⟨N, C, hC, hN⟩ := h δ hδ0 hδ1
    refine ⟨N, C, hC, fun n hn ↦ ?_⟩
    have hset : {ω | C * |b n ω| < |a n ω|} = {ω | C < |a n ω / b n ω|} := by
      ext ω
      simp only [mem_ofPred_eq, abs_div, lt_div_iff₀ (abs_pos.mpr (hb n ω))]
    rw [hset]
    exact hN n hn

end Defs

/-! ### Algebraic and probabilistic calculus for `IsBigOProb` -/

section BigOCalculus

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}

/-- Reflexivity of `IsBigOProb`: every sequence is $O_{\mathbb{P}}$ of itself. -/
theorem IsBigOProb.refl (μ : ∀ n, Measure (Ω n)) (a : ∀ n, Ω n → ℝ) :
    IsBigOProb μ a a := by
  refine isBigOInProbabilityAt_of_eventually_le (C := 1)
    (Eventually.of_forall fun n ↦ Eventually.of_forall fun ω ↦ ?_)
  by_cases ha : a n ω = 0
  · simp [stochasticProbRatio, ha]
  · simp [stochasticProbRatio, ha]

/-- The identically zero sequence is $O_{\mathbb{P}}(b)$ for every sequence `b`. -/
theorem IsBigOProb.zero_left (μ : ∀ n, Measure (Ω n)) (b : ∀ n, Ω n → ℝ) :
    IsBigOProb μ (fun _ _ ↦ 0) b := by
  refine isBigOInProbabilityAt_of_eventually_le (C := 0)
    (Eventually.of_forall fun n ↦ Eventually.of_forall fun ω ↦ ?_)
  simp [stochasticProbRatio]

/-- Left monotonicity of `IsBigOProb` under pointwise domination in absolute value. -/
theorem IsBigOProb.mono_left [∀ n, IsFiniteMeasure (μ n)] {a a' b : ∀ n, Ω n → ℝ}
    (hle : ∀ n ω, |a' n ω| ≤ |a n ω|) (h : IsBigOProb μ a b) :
    IsBigOProb μ a' b := by
  rw [isBigOProb_def] at h ⊢
  intro δ hδ0 hδ1
  obtain ⟨N, C, hC, hN⟩ := h δ hδ0 hδ1
  refine ⟨N, C, hC, fun n hn ↦ lt_of_le_of_lt (measureReal_mono ?_) (hN n hn)⟩
  intro ω hω
  exact lt_of_lt_of_le hω (hle n ω)

/-- Right monotonicity of `IsBigOProb` under pointwise domination in absolute value. -/
theorem IsBigOProb.mono_right [∀ n, IsFiniteMeasure (μ n)] {a b b' : ∀ n, Ω n → ℝ}
    (hle : ∀ n ω, |b n ω| ≤ |b' n ω|) (h : IsBigOProb μ a b) :
    IsBigOProb μ a b' := by
  rw [isBigOProb_def] at h ⊢
  intro δ hδ0 hδ1
  obtain ⟨N, C, hC, hN⟩ := h δ hδ0 hδ1
  refine ⟨N, C, hC, fun n hn ↦ lt_of_le_of_lt (measureReal_mono ?_) (hN n hn)⟩
  intro ω hω
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hle n ω) hC.le) hω

private lemma isBigOProb_of_union [∀ n, IsFiniteMeasure (μ n)]
    {a₁ b₁ a₂ b₂ a b : ∀ n, Ω n → ℝ}
    (h₁ : IsBigOProb μ a₁ b₁) (h₂ : IsBigOProb μ a₂ b₂)
    (combine : ℝ → ℝ → ℝ) (hpos : ∀ C₁ C₂, 0 < C₁ → 0 < C₂ → 0 < combine C₁ C₂)
    (himp : ∀ C₁ C₂, 0 < C₁ → 0 < C₂ → ∀ n ω,
      |a₁ n ω| ≤ C₁ * |b₁ n ω| → |a₂ n ω| ≤ C₂ * |b₂ n ω| →
      |a n ω| ≤ combine C₁ C₂ * |b n ω|) :
    IsBigOProb μ a b := by
  rw [isBigOProb_def] at h₁ h₂ ⊢
  intro δ hδ0 hδ1
  have hδ2_pos : 0 < δ / 2 := half_pos hδ0
  have hδ2_lt : δ / 2 < 1 := by linarith
  obtain ⟨N₁, C₁, hC₁, hN₁⟩ := h₁ (δ / 2) hδ2_pos hδ2_lt
  obtain ⟨N₂, C₂, hC₂, hN₂⟩ := h₂ (δ / 2) hδ2_pos hδ2_lt
  refine ⟨max N₁ N₂, combine C₁ C₂, hpos C₁ C₂ hC₁ hC₂, fun n hn ↦ ?_⟩
  have hsub :
      {ω | combine C₁ C₂ * |b n ω| < |a n ω|} ⊆
        {ω | C₁ * |b₁ n ω| < |a₁ n ω|} ∪ {ω | C₂ * |b₂ n ω| < |a₂ n ω|} := by
    intro ω hω
    by_contra hnot
    simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hnot
    exact not_lt.mpr (himp C₁ C₂ hC₁ hC₂ n ω hnot.1 hnot.2) hω
  calc
    (μ n).real {ω | combine C₁ C₂ * |b n ω| < |a n ω|}
      ≤ (μ n).real ({ω | C₁ * |b₁ n ω| < |a₁ n ω|} ∪ {ω | C₂ * |b₂ n ω| < |a₂ n ω|}) :=
        measureReal_mono hsub
    _ ≤ (μ n).real {ω | C₁ * |b₁ n ω| < |a₁ n ω|} +
        (μ n).real {ω | C₂ * |b₂ n ω| < |a₂ n ω|} :=
        measureReal_union_le _ _
    _ < δ / 2 + δ / 2 :=
        add_lt_add (hN₁ n (lt_of_le_of_lt (le_max_left _ _) hn))
          (hN₂ n (lt_of_le_of_lt (le_max_right _ _) hn))
    _ = δ := add_halves δ

/-- Transitivity of `IsBigOProb` via a union bound at level `δ / 2`. -/
theorem IsBigOProb.trans [∀ n, IsFiniteMeasure (μ n)] {a b c : ∀ n, Ω n → ℝ}
    (hab : IsBigOProb μ a b) (hbc : IsBigOProb μ b c) :
    IsBigOProb μ a c :=
  isBigOProb_of_union hab hbc (· * ·) (fun _ _ ↦ mul_pos) fun C₁ _ hC₁ _ n ω h1 h2 ↦ by
    rw [mul_assoc]
    exact le_trans h1 (mul_le_mul_of_nonneg_left h2 hC₁.le)

/-- Left scalar multiplication preserves `IsBigOProb` for every real scalar `c`. -/
theorem IsBigOProb.const_mul_left {a b : ∀ n, Ω n → ℝ} (c : ℝ) (h : IsBigOProb μ a b) :
    IsBigOProb μ (fun n ω ↦ c * a n ω) b := by
  rcases eq_or_ne c 0 with rfl | hc
  · simpa using IsBigOProb.zero_left μ b
  · rw [isBigOProb_def] at h ⊢
    intro δ hδ0 hδ1
    obtain ⟨N, C, hC, hN⟩ := h δ hδ0 hδ1
    have habs : 0 < |c| := abs_pos.mpr hc
    refine ⟨N, |c| * C, mul_pos habs hC, fun n hn ↦ ?_⟩
    have hset : {ω | (|c| * C) * |b n ω| < |c * a n ω|} = {ω | C * |b n ω| < |a n ω|} := by
      ext ω
      simp only [mem_ofPred_eq, abs_mul, mul_assoc, mul_lt_mul_iff_right₀ habs]
    rw [hset]
    exact hN n hn

/-- Right scalar multiplication by a nonzero scalar preserves `IsBigOProb`. -/
theorem IsBigOProb.const_mul_right {a b : ∀ n, Ω n → ℝ} {c : ℝ} (hc : c ≠ 0)
    (h : IsBigOProb μ a b) :
    IsBigOProb μ a (fun n ω ↦ c * b n ω) := by
  rw [isBigOProb_def] at h ⊢
  intro δ hδ0 hδ1
  obtain ⟨N, C, hC, hN⟩ := h δ hδ0 hδ1
  have habs : 0 < |c| := abs_pos.mpr hc
  refine ⟨N, C * |c|⁻¹, mul_pos hC (inv_pos.mpr habs), fun n hn ↦ ?_⟩
  have hset :
      {ω | (C * |c|⁻¹) * |c * b n ω| < |a n ω|} = {ω | C * |b n ω| < |a n ω|} := by
    ext ω
    simp only [mem_ofPred_eq, abs_mul]
    rw [mul_assoc, inv_mul_cancel_left₀ habs.ne']
  rw [hset]
  exact hN n hn

/-- Negation on the left preserves `IsBigOProb`. -/
theorem IsBigOProb.neg_left {a b : ∀ n, Ω n → ℝ} (h : IsBigOProb μ a b) :
    IsBigOProb μ (fun n ω ↦ -a n ω) b := by
  rw [isBigOProb_def] at h ⊢
  intro δ hδ0 hδ1
  obtain ⟨N, C, hC, hN⟩ := h δ hδ0 hδ1
  refine ⟨N, C, hC, fun n hn ↦ ?_⟩
  simpa only [abs_neg] using hN n hn

/-- Closure of `IsBigOProb` under pointwise addition. -/
theorem IsBigOProb.add [∀ n, IsFiniteMeasure (μ n)] {a b c : ∀ n, Ω n → ℝ}
    (hac : IsBigOProb μ a c) (hbc : IsBigOProb μ b c) :
    IsBigOProb μ (fun n ω ↦ a n ω + b n ω) c :=
  isBigOProb_of_union hac hbc (· + ·) (fun _ _ ↦ add_pos) fun _ _ _ _ n ω h1 h2 ↦ by
    have htri : |a n ω + b n ω| ≤ |a n ω| + |b n ω| := abs_add_le _ _
    linarith

/-- Closure of `IsBigOProb` under pointwise subtraction. -/
theorem IsBigOProb.sub [∀ n, IsFiniteMeasure (μ n)] {a b c : ∀ n, Ω n → ℝ}
    (hac : IsBigOProb μ a c) (hbc : IsBigOProb μ b c) :
    IsBigOProb μ (fun n ω ↦ a n ω - b n ω) c := by
  simpa only [sub_eq_add_neg] using hac.add hbc.neg_left

/-- Closure of `IsBigOProb` under pointwise multiplication. -/
theorem IsBigOProb.mul [∀ n, IsFiniteMeasure (μ n)] {a b c d : ∀ n, Ω n → ℝ}
    (hac : IsBigOProb μ a c) (hbd : IsBigOProb μ b d) :
    IsBigOProb μ (fun n ω ↦ a n ω * b n ω) (fun n ω ↦ c n ω * d n ω) :=
  isBigOProb_of_union hac hbd (· * ·) (fun _ _ ↦ mul_pos) fun C₁ _ hC₁ _ n ω h1 h2 ↦ by
    have hmul : |a n ω| * |b n ω| ≤ (C₁ * |c n ω|) * (_ * |d n ω|) :=
      mul_le_mul h1 h2 (abs_nonneg _) (mul_nonneg hC₁.le (abs_nonneg _))
    rw [abs_mul, abs_mul]
    linarith

/-- Closure of `IsBigOProb` under finite sums. -/
theorem IsBigOProb.sum [∀ n, IsFiniteMeasure (μ n)] {ι : Type*} (s : Finset ι)
    {a : ι → ∀ n, Ω n → ℝ} {b : ∀ n, Ω n → ℝ}
    (h : ∀ i ∈ s, IsBigOProb μ (a i) b) :
    IsBigOProb μ (fun n ω ↦ ∑ i ∈ s, a i n ω) b := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using IsBigOProb.zero_left μ b
  | @insert i s hi ih =>
    have h1 : IsBigOProb μ (a i) b := h i (Finset.mem_insert_self i s)
    have h2 : IsBigOProb μ (fun n ω ↦ ∑ j ∈ s, a j n ω) b :=
      ih (fun j hj ↦ h j (Finset.mem_insert_of_mem hj))
    simpa only [Finset.sum_insert hi] using h1.add h2

/-! ### Probabilistic criteria for `IsBigOProb` -/

/-- A deterministic eventual bound `|a n ω| ≤ C * |b n ω|` implies `IsBigOProb μ a b`. -/
theorem IsBigOProb.of_eventually_le {a b : ∀ n, Ω n → ℝ}
    (h : ∃ (N : ℕ) (C : ℝ), 0 < C ∧ ∀ n, N < n → ∀ ω, |a n ω| ≤ C * |b n ω|) :
    IsBigOProb μ a b := by
  rw [isBigOProb_def]
  intro δ hδ0 _
  obtain ⟨N, C, hC, hN⟩ := h
  refine ⟨N, C, hC, fun n hn ↦ ?_⟩
  have hset : {ω | C * |b n ω| < |a n ω|} = ∅ := by
    ext ω
    simp [not_lt.mpr (hN n hn ω)]
  rw [hset, measureReal_empty]
  exact hδ0

/-- High-probability criterion for `IsBigOProb` using explicit measurability of the good
events `{ω | |a n ω| ≤ C * |b n ω|}`. -/
theorem IsBigOProb.of_high_prob_measurableSet [∀ n, IsProbabilityMeasure (μ n)]
    {a b : ∀ n, Ω n → ℝ}
    (h : ∀ δ : ℝ, 0 < δ → δ < 1 →
      ∃ (N : ℕ) (C : ℝ), 0 < C ∧ ∀ n, N < n →
        MeasurableSet {ω | |a n ω| ≤ C * |b n ω|} ∧
          1 - δ < (μ n).real {ω | |a n ω| ≤ C * |b n ω|}) :
    IsBigOProb μ a b := by
  rw [isBigOProb_def]
  intro δ hδ0 hδ1
  obtain ⟨N, C, hC, hN⟩ := h δ hδ0 hδ1
  refine ⟨N, C, hC, fun n hn ↦ ?_⟩
  obtain ⟨hmeas, hprob⟩ := hN n hn
  have hcompl : {ω | C * |b n ω| < |a n ω|} = {ω | |a n ω| ≤ C * |b n ω|}ᶜ := by
    ext ω
    simp only [mem_ofPred_eq, mem_compl_iff, not_le]
  rw [hcompl, measureReal_compl hmeas, probReal_univ]
  linarith

/-- High-probability criterion for `IsBigOProb` for a.e.-measurable sequences of random
variables: if for every `δ ∈ (0, 1)` there exist `N` and `C > 0` such that
`1 - δ < (μ n).real {ω | |a n ω| ≤ C * |b n ω|}` for all `n > N`, then `IsBigOProb μ a b`. -/
theorem IsBigOProb.of_high_prob [∀ n, IsProbabilityMeasure (μ n)] {a b : ∀ n, Ω n → ℝ}
    (ha : ∀ n, AEMeasurable (a n) (μ n)) (hb : ∀ n, AEMeasurable (b n) (μ n))
    (h : ∀ δ : ℝ, 0 < δ → δ < 1 →
      ∃ (N : ℕ) (C : ℝ), 0 < C ∧ ∀ n, N < n →
        1 - δ < (μ n).real {ω | |a n ω| ≤ C * |b n ω|}) :
    IsBigOProb μ a b := by
  rw [isBigOProb_def]
  intro δ hδ0 hδ1
  obtain ⟨N, C, hC, hN⟩ := h δ hδ0 hδ1
  refine ⟨N, C, hC, fun n hn ↦ ?_⟩
  have hmeas : NullMeasurableSet {ω | |a n ω| ≤ C * |b n ω|} (μ n) :=
    nullMeasurableSet_le (continuous_abs.measurable.comp_aemeasurable' (ha n))
      ((continuous_const.mul continuous_abs).measurable.comp_aemeasurable' (hb n))
  have hcompl : {ω | C * |b n ω| < |a n ω|} = {ω | |a n ω| ≤ C * |b n ω|}ᶜ := by
    ext ω
    simp only [mem_ofPred_eq, mem_compl_iff, not_le]
  rw [hcompl, measureReal_compl₀ hmeas, probReal_univ]
  linarith [hN n hn]

/-- High-probability lower bound deduced from `IsBigOProb` for a.e.-measurable random
variables. -/
theorem IsBigOProb.high_prob [∀ n, IsProbabilityMeasure (μ n)] {a b : ∀ n, Ω n → ℝ}
    (ha : ∀ n, AEMeasurable (a n) (μ n)) (hb : ∀ n, AEMeasurable (b n) (μ n))
    (h : IsBigOProb μ a b) :
    ∀ δ : ℝ, 0 < δ → δ < 1 →
      ∃ (N : ℕ) (C : ℝ), 0 < C ∧ ∀ n, N < n →
        1 - δ < (μ n).real {ω | |a n ω| ≤ C * |b n ω|} := by
  rw [isBigOProb_def] at h
  intro δ hδ0 hδ1
  obtain ⟨N, C, hC, hN⟩ := h δ hδ0 hδ1
  refine ⟨N, C, hC, fun n hn ↦ ?_⟩
  have hmeas : NullMeasurableSet {ω | |a n ω| ≤ C * |b n ω|} (μ n) :=
    nullMeasurableSet_le (continuous_abs.measurable.comp_aemeasurable' (ha n))
      ((continuous_const.mul continuous_abs).measurable.comp_aemeasurable' (hb n))
  have hcompl : {ω | C * |b n ω| < |a n ω|} = {ω | |a n ω| ≤ C * |b n ω|}ᶜ := by
    ext ω
    simp only [mem_ofPred_eq, mem_compl_iff, not_le]
  have hlt := hN n hn
  rw [hcompl, measureReal_compl₀ hmeas, probReal_univ] at hlt
  linarith

/-- If the tail probability `(μ n).real {ω | C * |b n ω| < |a n ω|}` converges to `0` for
some `C > 0` (in particular, if `a = o_P(b)`), then `IsBigOProb μ a b`. -/
theorem IsBigOProb.of_tendsto_measureReal_gt_zero {a b : ∀ n, Ω n → ℝ} {C : ℝ} (hC : 0 < C)
    (h : Tendsto (fun n ↦ (μ n).real {ω | C * |b n ω| < |a n ω|}) atTop (nhds 0)) :
    IsBigOProb μ a b := by
  rw [isBigOProb_def]
  intro δ hδ0 _
  have hev : ∀ᶠ n in atTop, (μ n).real {ω | C * |b n ω| < |a n ω|} < δ :=
    h.eventually (Iio_mem_nhds hδ0)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  exact ⟨N, C, hC, fun n hn ↦ hN n hn.le⟩

end BigOCalculus

/-! ### Dual calculus for `IsBigOmegaProb` -/

section BigOmegaCalculus

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}

/-- Reflexivity of `IsBigOmegaProb`: every sequence is $\Omega_{\mathbb{P}}$ of itself. -/
theorem IsBigOmegaProb.refl (μ : ∀ n, Measure (Ω n)) (a : ∀ n, Ω n → ℝ) :
    IsBigOmegaProb μ a a :=
  IsBigOProb.refl μ a

/-- Transitivity of `IsBigOmegaProb`. -/
theorem IsBigOmegaProb.trans [∀ n, IsFiniteMeasure (μ n)] {a b c : ∀ n, Ω n → ℝ}
    (hab : IsBigOmegaProb μ a b) (hbc : IsBigOmegaProb μ b c) :
    IsBigOmegaProb μ a c :=
  IsBigOProb.trans hbc hab

/-- Left monotonicity of `IsBigOmegaProb`: enlarging `|a|` preserves `a = Ω_P(b)`. -/
theorem IsBigOmegaProb.mono_left [∀ n, IsFiniteMeasure (μ n)] {a a' b : ∀ n, Ω n → ℝ}
    (hle : ∀ n ω, |a n ω| ≤ |a' n ω|) (h : IsBigOmegaProb μ a b) :
    IsBigOmegaProb μ a' b :=
  IsBigOProb.mono_right hle h

/-- Right monotonicity of `IsBigOmegaProb`: shrinking `|b|` preserves `a = Ω_P(b)`. -/
theorem IsBigOmegaProb.mono_right [∀ n, IsFiniteMeasure (μ n)] {a b b' : ∀ n, Ω n → ℝ}
    (hle : ∀ n ω, |b' n ω| ≤ |b n ω|) (h : IsBigOmegaProb μ a b) :
    IsBigOmegaProb μ a b' :=
  IsBigOProb.mono_left hle h

/-- Left scalar multiplication by a nonzero real scalar preserves `IsBigOmegaProb`. -/
theorem IsBigOmegaProb.const_mul_left {a b : ∀ n, Ω n → ℝ} {c : ℝ} (hc : c ≠ 0)
    (h : IsBigOmegaProb μ a b) :
    IsBigOmegaProb μ (fun n ω ↦ c * a n ω) b :=
  IsBigOProb.const_mul_right hc h

/-- Negation on the left preserves `IsBigOmegaProb`. -/
theorem IsBigOmegaProb.neg_left {a b : ∀ n, Ω n → ℝ} (h : IsBigOmegaProb μ a b) :
    IsBigOmegaProb μ (fun n ω ↦ -a n ω) b := by
  simpa only [neg_one_mul] using h.const_mul_left (c := -1) (by norm_num)

/-- Closure of `IsBigOmegaProb` under pointwise multiplication. -/
theorem IsBigOmegaProb.mul [∀ n, IsFiniteMeasure (μ n)] {a b c d : ∀ n, Ω n → ℝ}
    (hac : IsBigOmegaProb μ a c) (hbd : IsBigOmegaProb μ b d) :
    IsBigOmegaProb μ (fun n ω ↦ a n ω * b n ω) (fun n ω ↦ c n ω * d n ω) :=
  IsBigOProb.mul hac hbd

end BigOmegaCalculus

/-! ### Extended nonnegative real (`ℝ≥0∞`) stochastic orders -/

section ENNRealOrder

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}

private noncomputable def stochasticENNRealUpperRatio {Ω : ℕ → Type*}
    (a : ∀ n, Ω n → ℝ≥0∞) (b : ∀ n, Ω n → ℝ) (n : ℕ) (ω : Ω n) : ℝ :=
  if a n ω = ⊤ then (n : ℝ) + 1
  else if b n ω = 0 then (if a n ω = 0 then 0 else (n : ℝ) + 1)
  else (a n ω).toReal / |b n ω|

private lemma set_stochasticENNRealUpperRatio_eq {Ω : ℕ → Type*}
    (a : ∀ n, Ω n → ℝ≥0∞) (b : ∀ n, Ω n → ℝ)
    {C : ℝ} (hC : 0 < C) {n : ℕ} (hCn : C < (n : ℝ) + 1) :
    {ω : Ω n | C * |(1 : ℝ)| < |stochasticENNRealUpperRatio a b n ω|} =
      {ω : Ω n | ENNReal.ofReal (C * |b n ω|) < a n ω} := by
  ext ω
  simp only [mem_ofPred_eq, abs_one, mul_one, stochasticENNRealUpperRatio]
  by_cases hat : a n ω = ⊤
  · simp [hat, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1), hCn, ENNReal.ofReal_lt_top]
  · by_cases hb : b n ω = 0
    · by_cases ha0 : a n ω = 0
      · simp [hb, ha0, not_lt.mpr hC.le]
      · have hpos : 0 < a n ω := pos_iff_ne_zero.mpr ha0
        simp [hat, hb, ha0, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1), hCn, hpos]
    · have hbpos : 0 < |b n ω| := abs_pos.mpr hb
      have hdivnn : 0 ≤ (a n ω).toReal / |b n ω| := div_nonneg ENNReal.toReal_nonneg hbpos.le
      simp only [hat, ↓reduceIte, hb, abs_of_nonneg hdivnn, lt_div_iff₀ hbpos]
      exact (ENNReal.ofReal_lt_iff_lt_toReal (mul_nonneg hC.le hbpos.le) hat).symm

private noncomputable def stochasticENNRealLowerRatio {Ω : ℕ → Type*}
    (a : ∀ n, Ω n → ℝ≥0∞) (b : ∀ n, Ω n → ℝ) (n : ℕ) (ω : Ω n) : ℝ :=
  if a n ω = ⊤ then 0
  else if a n ω = 0 then (if b n ω = 0 then 0 else (n : ℝ) + 1)
  else |b n ω| / (a n ω).toReal

private lemma set_stochasticENNRealLowerRatio_eq {Ω : ℕ → Type*}
    (a : ∀ n, Ω n → ℝ≥0∞) (b : ∀ n, Ω n → ℝ)
    {C : ℝ} (hC : 0 < C) {n : ℕ} (hCn : C < (n : ℝ) + 1) :
    {ω : Ω n | C * |(1 : ℝ)| < |stochasticENNRealLowerRatio a b n ω|} =
      {ω : Ω n | a n ω < ENNReal.ofReal (C⁻¹ * |b n ω|)} := by
  ext ω
  simp only [mem_ofPred_eq, abs_one, mul_one, stochasticENNRealLowerRatio]
  by_cases hat : a n ω = ⊤
  · simp [hat, not_lt.mpr hC.le]
  · by_cases ha0 : a n ω = 0
    · by_cases hb : b n ω = 0
      · simp [ha0, hb, not_lt.mpr hC.le]
      · have hpos : 0 < C⁻¹ * |b n ω| := mul_pos (inv_pos.mpr hC) (abs_pos.mpr hb)
        simp [ha0, hb, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1), hCn, hpos]
    · have hapos : 0 < (a n ω).toReal := ENNReal.toReal_pos ha0 hat
      have hdivnn : 0 ≤ |b n ω| / (a n ω).toReal := div_nonneg (abs_nonneg _) hapos.le
      simp only [hat, ↓reduceIte, ha0, abs_of_nonneg hdivnn, lt_div_iff₀ hapos]
      rw [← lt_inv_mul_iff₀ hC]
      exact (ENNReal.lt_ofReal_iff_toReal_lt hat).symm

/-- Probabilistic big-$O$ notation for `ℝ≥0∞`-valued sequences (`a = O_P(b)`), factored onto
`ProbabilityTheory.IsBigOInProbabilityAt atTop`: for every `δ ∈ (0, 1)`, there exist `N : ℕ`
and `C > 0` such that the tail event `{ω | ENNReal.ofReal (C * |b n ω|) < a n ω}` has
`μ n`-measure strictly less than `δ` for all `n > N`. In particular, `a n ω = ⊤` always lies in
the tail event and fails `O_P`. -/
def IsBigOProbENNReal (μ : ∀ n, Measure (Ω n)) (a : ∀ n, Ω n → ℝ≥0∞)
    (b : ∀ n, Ω n → ℝ) : Prop :=
  IsBigOInProbabilityAt atTop μ (stochasticENNRealUpperRatio a b) (fun _ ↦ 1)

/-- Probabilistic big-$\Omega$ notation for `ℝ≥0∞`-valued sequences (`a = Ω_P(b)`), factored
onto `ProbabilityTheory.IsBigOInProbabilityAt atTop`: for every `δ ∈ (0, 1)`, there exist
`N : ℕ` and `c > 0` such that the lower-tail event `{ω | a n ω < ENNReal.ofReal (c * |b n ω|)}`
has `μ n`-measure strictly less than `δ` for all `n > N`. In particular, `a n ω = ⊤` never lies
in the bad event and satisfies `Ω_P`. -/
def IsBigOmegaProbENNReal (μ : ∀ n, Measure (Ω n)) (a : ∀ n, Ω n → ℝ≥0∞)
    (b : ∀ n, Ω n → ℝ) : Prop :=
  IsBigOInProbabilityAt atTop μ (stochasticENNRealLowerRatio a b) (fun _ ↦ 1)

/-- Definitional unfolding lemma for `IsBigOProbENNReal`. -/
theorem isBigOProbENNReal_def (μ : ∀ n, Measure (Ω n)) (a : ∀ n, Ω n → ℝ≥0∞)
    (b : ∀ n, Ω n → ℝ) :
    IsBigOProbENNReal μ a b ↔
      ∀ δ : ℝ, 0 < δ → δ < 1 →
        ∃ (N : ℕ) (C : ℝ), 0 < C ∧ ∀ n, N < n →
          (μ n).real {ω | ENNReal.ofReal (C * |b n ω|) < a n ω} < δ :=
  isBigOInProbabilityAt_one_iff_prob
    fun _ hC _ hCn ↦ set_stochasticENNRealUpperRatio_eq a b hC hCn

/-- Definitional unfolding lemma for `IsBigOmegaProbENNReal`. -/
theorem isBigOmegaProbENNReal_def (μ : ∀ n, Measure (Ω n)) (a : ∀ n, Ω n → ℝ≥0∞)
    (b : ∀ n, Ω n → ℝ) :
    IsBigOmegaProbENNReal μ a b ↔
      ∀ δ : ℝ, 0 < δ → δ < 1 →
        ∃ (N : ℕ) (c : ℝ), 0 < c ∧ ∀ n, N < n →
          (μ n).real {ω | a n ω < ENNReal.ofReal (c * |b n ω|)} < δ := by
  rw [IsBigOmegaProbENNReal,
    isBigOInProbabilityAt_one_iff_prob
      fun _ hC _ hCn ↦ set_stochasticENNRealLowerRatio_eq a b hC hCn]
  constructor
  · intro h δ hδ0 hδ1
    obtain ⟨N, C, hC, hN⟩ := h δ hδ0 hδ1
    exact ⟨N, C⁻¹, inv_pos.mpr hC, hN⟩
  · intro h δ hδ0 hδ1
    obtain ⟨N, c, hc, hN⟩ := h δ hδ0 hδ1
    refine ⟨N, c⁻¹, inv_pos.mpr hc, fun n hn ↦ ?_⟩
    simpa only [inv_inv] using hN n hn

private lemma ofReal_lt_ofReal_iff_of_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ENNReal.ofReal x < ENNReal.ofReal y ↔ x < y := by
  rcases eq_or_lt_of_le hy with rfl | hypos
  · simp [not_lt.mpr hx]
  · exact ENNReal.ofReal_lt_ofReal_iff hypos

/-- Compatibility of `IsBigOProbENNReal` with `IsBigOProb` via `fun n ω ↦ ENNReal.ofReal |a n ω|`.
-/
@[simp]
theorem isBigOProbENNReal_ofReal_abs_iff (μ : ∀ n, Measure (Ω n)) (a b : ∀ n, Ω n → ℝ) :
    IsBigOProbENNReal μ (fun n ω ↦ ENNReal.ofReal |a n ω|) b ↔ IsBigOProb μ a b := by
  rw [isBigOProbENNReal_def, isBigOProb_def]
  refine forall₃_congr fun δ _ _ ↦ exists₂_congr fun N C ↦ and_congr_right fun hC ↦
    forall₂_congr fun n _ ↦ ?_
  have hset :
      {ω | ENNReal.ofReal (C * |b n ω|) < ENNReal.ofReal |a n ω|} =
        {ω | C * |b n ω| < |a n ω|} := by
    ext ω
    simp only [mem_ofPred_eq,
      ofReal_lt_ofReal_iff_of_nonneg (mul_nonneg hC.le (abs_nonneg _)) (abs_nonneg _)]
  rw [hset]

/-- Compatibility of `IsBigOmegaProbENNReal` with `IsBigOmegaProb` via
`fun n ω ↦ ENNReal.ofReal |a n ω|`. -/
@[simp]
theorem isBigOmegaProbENNReal_ofReal_abs_iff (μ : ∀ n, Measure (Ω n)) (a b : ∀ n, Ω n → ℝ) :
    IsBigOmegaProbENNReal μ (fun n ω ↦ ENNReal.ofReal |a n ω|) b ↔ IsBigOmegaProb μ a b := by
  rw [isBigOmegaProbENNReal_def, isBigOmegaProb_iff]
  refine forall₃_congr fun δ _ _ ↦ exists₂_congr fun N c ↦ and_congr_right fun hc ↦
    forall₂_congr fun n _ ↦ ?_
  have hset :
      {ω | ENNReal.ofReal |a n ω| < ENNReal.ofReal (c * |b n ω|)} =
        {ω | |a n ω| < c * |b n ω|} := by
    ext ω
    simp only [mem_ofPred_eq,
      ofReal_lt_ofReal_iff_of_nonneg (abs_nonneg _) (mul_nonneg hc.le (abs_nonneg _))]
  rw [hset]

/-- The identically zero `ℝ≥0∞` sequence is $O_{\mathbb{P}}(b)$ for every `b`. -/
@[simp]
theorem IsBigOProbENNReal.zero_left (μ : ∀ n, Measure (Ω n)) (b : ∀ n, Ω n → ℝ) :
    IsBigOProbENNReal μ (fun _ _ ↦ 0) b := by
  refine isBigOInProbabilityAt_of_eventually_le (C := 0)
    (Eventually.of_forall fun n ↦ Eventually.of_forall fun ω ↦ ?_)
  simp [stochasticENNRealUpperRatio]

/-- Left monotonicity of `IsBigOProbENNReal`: shrinking `a` preserves `O_P(b)`. -/
theorem IsBigOProbENNReal.mono_left [∀ n, IsFiniteMeasure (μ n)]
    {a a' : ∀ n, Ω n → ℝ≥0∞} {b : ∀ n, Ω n → ℝ}
    (hle : ∀ n ω, a' n ω ≤ a n ω) (h : IsBigOProbENNReal μ a b) :
    IsBigOProbENNReal μ a' b := by
  rw [isBigOProbENNReal_def] at h ⊢
  intro δ hδ0 hδ1
  obtain ⟨N, C, hC, hN⟩ := h δ hδ0 hδ1
  refine ⟨N, C, hC, fun n hn ↦ lt_of_le_of_lt (measureReal_mono ?_) (hN n hn)⟩
  intro ω hω
  exact lt_of_lt_of_le hω (hle n ω)

/-- Right monotonicity of `IsBigOProbENNReal`: enlarging `|b|` preserves `O_P(b)`. -/
theorem IsBigOProbENNReal.mono_right [∀ n, IsFiniteMeasure (μ n)]
    {a : ∀ n, Ω n → ℝ≥0∞} {b b' : ∀ n, Ω n → ℝ}
    (hle : ∀ n ω, |b n ω| ≤ |b' n ω|) (h : IsBigOProbENNReal μ a b) :
    IsBigOProbENNReal μ a b' := by
  rw [isBigOProbENNReal_def] at h ⊢
  intro δ hδ0 hδ1
  obtain ⟨N, C, hC, hN⟩ := h δ hδ0 hδ1
  refine ⟨N, C, hC, fun n hn ↦ lt_of_le_of_lt (measureReal_mono ?_) (hN n hn)⟩
  intro ω hω
  exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hle n ω) hC.le)) hω

/-- A deterministic eventual bound `a n ω ≤ ENNReal.ofReal (C * |b n ω|)` implies
`IsBigOProbENNReal μ a b`. -/
theorem IsBigOProbENNReal.of_eventually_le {a : ∀ n, Ω n → ℝ≥0∞} {b : ∀ n, Ω n → ℝ}
    (h : ∃ (N : ℕ) (C : ℝ), 0 < C ∧ ∀ n, N < n → ∀ ω,
      a n ω ≤ ENNReal.ofReal (C * |b n ω|)) :
    IsBigOProbENNReal μ a b := by
  rw [isBigOProbENNReal_def]
  intro δ hδ0 _
  obtain ⟨N, C, hC, hN⟩ := h
  refine ⟨N, C, hC, fun n hn ↦ ?_⟩
  have hset : {ω | ENNReal.ofReal (C * |b n ω|) < a n ω} = ∅ := by
    ext ω
    simp [not_lt.mpr (hN n hn ω)]
  rw [hset, measureReal_empty]
  exact hδ0

/-- High-probability criterion for `IsBigOProbENNReal` using measurable good events. -/
theorem IsBigOProbENNReal.of_high_prob_measurableSet [∀ n, IsProbabilityMeasure (μ n)]
    {a : ∀ n, Ω n → ℝ≥0∞} {b : ∀ n, Ω n → ℝ}
    (h : ∀ δ : ℝ, 0 < δ → δ < 1 →
      ∃ (N : ℕ) (C : ℝ), 0 < C ∧ ∀ n, N < n →
        MeasurableSet {ω | a n ω ≤ ENNReal.ofReal (C * |b n ω|)} ∧
          1 - δ < (μ n).real {ω | a n ω ≤ ENNReal.ofReal (C * |b n ω|)}) :
    IsBigOProbENNReal μ a b := by
  rw [isBigOProbENNReal_def]
  intro δ hδ0 hδ1
  obtain ⟨N, C, hC, hN⟩ := h δ hδ0 hδ1
  refine ⟨N, C, hC, fun n hn ↦ ?_⟩
  obtain ⟨hmeas, hprob⟩ := hN n hn
  have hcompl :
      {ω | ENNReal.ofReal (C * |b n ω|) < a n ω} =
        {ω | a n ω ≤ ENNReal.ofReal (C * |b n ω|)}ᶜ := by
    ext ω
    simp only [mem_ofPred_eq, mem_compl_iff, not_le]
  rw [hcompl, measureReal_compl hmeas, probReal_univ]
  linarith

/-- Vanishing upper-tail probability implies `IsBigOProbENNReal μ a b`. -/
theorem IsBigOProbENNReal.of_tendsto_measureReal_gt_zero
    {a : ∀ n, Ω n → ℝ≥0∞} {b : ∀ n, Ω n → ℝ} {C : ℝ} (hC : 0 < C)
    (h : Tendsto (fun n ↦ (μ n).real {ω | ENNReal.ofReal (C * |b n ω|) < a n ω})
      atTop (nhds 0)) :
    IsBigOProbENNReal μ a b := by
  rw [isBigOProbENNReal_def]
  intro δ hδ0 _
  have hev : ∀ᶠ n in atTop,
      (μ n).real {ω | ENNReal.ofReal (C * |b n ω|) < a n ω} < δ :=
    h.eventually (Iio_mem_nhds hδ0)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  exact ⟨N, C, hC, fun n hn ↦ hN n hn.le⟩

/-- The identically infinite sequence `⊤` satisfies `IsBigOmegaProbENNReal μ (fun _ _ ↦ ⊤) b` for
every `b`. -/
@[simp]
theorem IsBigOmegaProbENNReal.top_left (μ : ∀ n, Measure (Ω n)) (b : ∀ n, Ω n → ℝ) :
    IsBigOmegaProbENNReal μ (fun _ _ ↦ ⊤) b := by
  refine isBigOInProbabilityAt_of_eventually_le (C := 0)
    (Eventually.of_forall fun n ↦ Eventually.of_forall fun ω ↦ ?_)
  simp [stochasticENNRealLowerRatio]

/-- Left monotonicity of `IsBigOmegaProbENNReal`: enlarging `a` preserves `Ω_P(b)`. -/
theorem IsBigOmegaProbENNReal.mono_left [∀ n, IsFiniteMeasure (μ n)]
    {a a' : ∀ n, Ω n → ℝ≥0∞} {b : ∀ n, Ω n → ℝ}
    (hle : ∀ n ω, a n ω ≤ a' n ω) (h : IsBigOmegaProbENNReal μ a b) :
    IsBigOmegaProbENNReal μ a' b := by
  rw [isBigOmegaProbENNReal_def] at h ⊢
  intro δ hδ0 hδ1
  obtain ⟨N, c, hc, hN⟩ := h δ hδ0 hδ1
  refine ⟨N, c, hc, fun n hn ↦ lt_of_le_of_lt (measureReal_mono ?_) (hN n hn)⟩
  intro ω hω
  exact lt_of_le_of_lt (hle n ω) hω

/-- Right monotonicity of `IsBigOmegaProbENNReal`: shrinking `|b|` preserves `Ω_P(b)`. -/
theorem IsBigOmegaProbENNReal.mono_right [∀ n, IsFiniteMeasure (μ n)]
    {a : ∀ n, Ω n → ℝ≥0∞} {b b' : ∀ n, Ω n → ℝ}
    (hle : ∀ n ω, |b' n ω| ≤ |b n ω|) (h : IsBigOmegaProbENNReal μ a b) :
    IsBigOmegaProbENNReal μ a b' := by
  rw [isBigOmegaProbENNReal_def] at h ⊢
  intro δ hδ0 hδ1
  obtain ⟨N, c, hc, hN⟩ := h δ hδ0 hδ1
  refine ⟨N, c, hc, fun n hn ↦ lt_of_le_of_lt (measureReal_mono ?_) (hN n hn)⟩
  intro ω hω
  exact lt_of_lt_of_le hω (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hle n ω) hc.le))

/-- A deterministic eventual lower bound `ENNReal.ofReal (c * |b n ω|) ≤ a n ω` implies
`IsBigOmegaProbENNReal μ a b`. -/
theorem IsBigOmegaProbENNReal.of_eventually_ge {a : ∀ n, Ω n → ℝ≥0∞} {b : ∀ n, Ω n → ℝ}
    (h : ∃ (N : ℕ) (c : ℝ), 0 < c ∧ ∀ n, N < n → ∀ ω,
      ENNReal.ofReal (c * |b n ω|) ≤ a n ω) :
    IsBigOmegaProbENNReal μ a b := by
  rw [isBigOmegaProbENNReal_def]
  intro δ hδ0 _
  obtain ⟨N, c, hc, hN⟩ := h
  refine ⟨N, c, hc, fun n hn ↦ ?_⟩
  have hset : {ω | a n ω < ENNReal.ofReal (c * |b n ω|)} = ∅ := by
    ext ω
    simp [not_lt.mpr (hN n hn ω)]
  rw [hset, measureReal_empty]
  exact hδ0

/-- High-probability criterion for `IsBigOmegaProbENNReal` using measurable good events. -/
theorem IsBigOmegaProbENNReal.of_high_prob_measurableSet [∀ n, IsProbabilityMeasure (μ n)]
    {a : ∀ n, Ω n → ℝ≥0∞} {b : ∀ n, Ω n → ℝ}
    (h : ∀ δ : ℝ, 0 < δ → δ < 1 →
      ∃ (N : ℕ) (c : ℝ), 0 < c ∧ ∀ n, N < n →
        MeasurableSet {ω | ENNReal.ofReal (c * |b n ω|) ≤ a n ω} ∧
          1 - δ < (μ n).real {ω | ENNReal.ofReal (c * |b n ω|) ≤ a n ω}) :
    IsBigOmegaProbENNReal μ a b := by
  rw [isBigOmegaProbENNReal_def]
  intro δ hδ0 hδ1
  obtain ⟨N, c, hc, hN⟩ := h δ hδ0 hδ1
  refine ⟨N, c, hc, fun n hn ↦ ?_⟩
  obtain ⟨hmeas, hprob⟩ := hN n hn
  have hcompl :
      {ω | a n ω < ENNReal.ofReal (c * |b n ω|)} =
        {ω | ENNReal.ofReal (c * |b n ω|) ≤ a n ω}ᶜ := by
    ext ω
    simp only [mem_ofPred_eq, mem_compl_iff, not_le]
  rw [hcompl, measureReal_compl hmeas, probReal_univ]
  linarith

/-- Vanishing lower-tail probability implies `IsBigOmegaProbENNReal μ a b`. -/
theorem IsBigOmegaProbENNReal.of_tendsto_measureReal_lt_zero
    {a : ∀ n, Ω n → ℝ≥0∞} {b : ∀ n, Ω n → ℝ} {c : ℝ} (hc : 0 < c)
    (h : Tendsto (fun n ↦ (μ n).real {ω | a n ω < ENNReal.ofReal (c * |b n ω|)})
      atTop (nhds 0)) :
    IsBigOmegaProbENNReal μ a b := by
  rw [isBigOmegaProbENNReal_def]
  intro δ hδ0 _
  have hev : ∀ᶠ n in atTop,
      (μ n).real {ω | a n ω < ENNReal.ofReal (c * |b n ω|)} < δ :=
    h.eventually (Iio_mem_nhds hδ0)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  exact ⟨N, c, hc, fun n hn ↦ hN n hn.le⟩

end ENNRealOrder

/-! ### Concrete positive and negative examples on Dirac measures -/

section Examples

/-- The zero sequence is $O_{\mathbb{P}}(1)$ under the unit Dirac measure. -/
theorem isBigOProb_zero_one :
    IsBigOProb (fun _ : ℕ ↦ (Measure.dirac () : Measure Unit))
      (fun _ _ ↦ (0 : ℝ)) (fun _ _ ↦ (1 : ℝ)) :=
  IsBigOProb.zero_left _ _

/-- Sharpness check: the zero sequence is not $\Omega_{\mathbb{P}}(1)$ under the unit Dirac
measure. -/
theorem not_isBigOmegaProb_zero_one :
    ¬ IsBigOmegaProb (fun _ : ℕ ↦ (Measure.dirac () : Measure Unit))
      (fun _ _ ↦ (0 : ℝ)) (fun _ _ ↦ (1 : ℝ)) := by
  rw [isBigOmegaProb_def, isBigOProb_def]
  intro h
  obtain ⟨N, C, _, hN⟩ := h (1 / 2) (by norm_num) (by norm_num)
  have hlt := hN (N + 1) (Nat.lt_succ_self N)
  have hset : {ω : Unit | C * |(0 : ℝ)| < |(1 : ℝ)|} = Set.univ := by
    ext ω
    simp
  rw [hset, probReal_univ] at hlt
  linarith

/-- Positive witness: every sequence on `Unit` is $\Omega_{\mathbb{P}}$ of itself under the
unit Dirac measure. -/
theorem isBigOmegaProb_self_dirac (a : ∀ _ : ℕ, Unit → ℝ) :
    IsBigOmegaProb (fun _ : ℕ ↦ (Measure.dirac () : Measure Unit)) a a :=
  IsBigOmegaProb.refl _ a

/-- Positive witness for extended nonnegative reals: the constant `⊤` sequence is
$\Omega_{\mathbb{P}}(1)$ under the unit Dirac measure. -/
theorem isBigOmegaProbENNReal_top_dirac :
    IsBigOmegaProbENNReal (fun _ : ℕ ↦ (Measure.dirac () : Measure Unit))
      (fun _ _ ↦ (⊤ : ℝ≥0∞)) (fun _ _ ↦ (1 : ℝ)) :=
  IsBigOmegaProbENNReal.top_left _ _

/-- Sharpness check for extended nonnegative reals: the constant `⊤` sequence is not
$O_{\mathbb{P}}(1)$ under the unit Dirac measure. -/
theorem not_isBigOProbENNReal_top_dirac :
    ¬ IsBigOProbENNReal (fun _ : ℕ ↦ (Measure.dirac () : Measure Unit))
      (fun _ _ ↦ (⊤ : ℝ≥0∞)) (fun _ _ ↦ (1 : ℝ)) := by
  rw [isBigOProbENNReal_def]
  intro h
  obtain ⟨N, C, _, hN⟩ := h (1 / 2) (by norm_num) (by norm_num)
  have hlt := hN (N + 1) (Nat.lt_succ_self N)
  have hset : {ω : Unit | ENNReal.ofReal (C * |(1 : ℝ)|) < (⊤ : ℝ≥0∞)} = Set.univ := by
    ext ω
    simp [ENNReal.ofReal_lt_top]
  rw [hset, probReal_univ] at hlt
  linarith

end Examples

end ProbabilityTheory
