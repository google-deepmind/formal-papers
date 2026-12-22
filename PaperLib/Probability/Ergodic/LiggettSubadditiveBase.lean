module

public import PaperLib.Probability.Ergodic.StationaryProcess
public import PaperLib.Probability.ExtendedExpectation.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

import PaperLib.Probability.Ergodic.SubadditiveCocycle
import PaperLib.Probability.Ergodic.SublinearTracking
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.StrongLaw

/-!
# Liggett's Subadditive Ergodic Theorem — Definitions and Almost-Sure Convergence

This module establishes the core definitions, truncation and expectation bounds, upper Birkhoff–
Borel–Cantelli bound, Levental row-invariance and greedy stopping-horizon lower bound, and main
almost-sure limit theorem for Liggett subadditive arrays (Liggett 1985, *Ann. Probab.* 13,
1279–1285, Theorem 1.10) in Lean with standard axioms:

- Definition of Liggett subadditive arrays (`ProbabilityTheory.IsLiggettSubadditiveArray`) under
  strict-upper-triangle measurability, $\mathbb{E}[X_{0,1}^+] < \infty$, origin-anchored almost-sure
  subadditivity $X_{0,n} \le X_{0,m} + X_{m,n}$ ($0 < m < n$), row distribution stationarity, and
  diagonal block stationarity and ergodicity, together with the independent-block constructor
  `ProbabilityTheory.IsLiggettSubadditiveArray.of_iIndepFun_blocks`.
- Extended expectation (`ProbabilityTheory.liggettExtendedExpectation`) and asymptotic time constant
  (`ProbabilityTheory.liggettTimeConstant`) in `EReal`, avoiding `⊤`, together with the finite real
  projection (`ProbabilityTheory.liggettRealConstant`).
- Complete proof of the extended almost-sure limit
  (`ProbabilityTheory.IsLiggettSubadditiveArray.ae_tendsto_div_liggettTimeConstant`) via diagonal
  block Birkhoff ergodic bounds, Borel–Cantelli control of arithmetic-progression remainders, and
  Levental's (1988) row-invariance and greedy stopping-horizon block-tiling lower bound using only
  origin-anchored subadditivity.

Fekete expectation convergence, integrable real-valued corollaries ($L^1$ and real almost-sure
limits), and concrete benchmark/sharpness witnesses are provided in
`PaperLib.Probability.Ergodic.LiggettSubadditive`.

## Main declarations

- `ProbabilityTheory.IsLiggettSubadditiveArray`,
  `ProbabilityTheory.IsLiggettSubadditiveArray.of_iIndepFun_blocks`.
- `ProbabilityTheory.liggettExtendedExpectation`, `ProbabilityTheory.liggettTimeConstant`,
  `ProbabilityTheory.liggettRealConstant`.
- `ProbabilityTheory.IsLiggettSubadditiveArray.ae_limsup_div_le_liggettTimeConstant`,
  `ProbabilityTheory.IsLiggettSubadditiveArray.ae_tendsto_div_liggettTimeConstant`.

## References

* Lucas Leproult, Maria Eulália Vares, *Critical oriented percolation enhanced along random
  supercritical horizontal lines*, arXiv:2610.18312 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

noncomputable section

namespace ProbabilityTheory

section Definitions

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A two-parameter array `X : ℕ → ℕ → Ω → ℝ` is a *Liggett subadditive array* with respect to a
measure `P` if `X m n` is measurable for `m < n`, `max (X 0 1 ω) 0` is `P`-integrable,
`X 0 n ≤ X 0 m + X m n` holds `P`-a.e. for `0 < m < n`, every shifted row `(X m (m + (k + 1)))_k`
has the same pushforward law as `(X 0 (k + 1))_k`, and every diagonal block sequence
`j ↦ X (j * k) ((j + 1) * k)` (`k > 0`) is strictly stationary and ergodic under `P`. -/
@[expose] def IsLiggettSubadditiveArray (X : ℕ → ℕ → Ω → ℝ) (P : Measure Ω) : Prop :=
  (∀ {m n : ℕ}, m < n → Measurable (X m n)) ∧
    Integrable (fun ω ↦ max (X 0 1 ω) 0) P ∧
    (∀ {m n : ℕ}, 0 < m → m < n → ∀ᵐ ω ∂P, X 0 n ω ≤ X 0 m ω + X m n ω) ∧
    (∀ m : ℕ,
      Measure.map (fun ω (k : ℕ) ↦ X m (m + (k + 1)) ω) P =
        Measure.map (fun ω (k : ℕ) ↦ X 0 (k + 1) ω) P) ∧
    (∀ k : ℕ, 0 < k →
      IsStationaryProcess (fun j ω ↦ X (j * k) ((j + 1) * k) ω) P ∧
        IsErgodicProcess (fun j ω ↦ X (j * k) ((j + 1) * k) ω) P)

/-- Definitional expansion of `IsLiggettSubadditiveArray`. -/
lemma isLiggettSubadditiveArray_def (X : ℕ → ℕ → Ω → ℝ) (P : Measure Ω) :
    IsLiggettSubadditiveArray X P =
      ((∀ {m n : ℕ}, m < n → Measurable (X m n)) ∧
        Integrable (fun ω ↦ max (X 0 1 ω) 0) P ∧
        (∀ {m n : ℕ}, 0 < m → m < n → ∀ᵐ ω ∂P, X 0 n ω ≤ X 0 m ω + X m n ω) ∧
        (∀ m : ℕ,
          Measure.map (fun ω (k : ℕ) ↦ X m (m + (k + 1)) ω) P =
            Measure.map (fun ω (k : ℕ) ↦ X 0 (k + 1) ω) P) ∧
        (∀ k : ℕ, 0 < k →
          IsStationaryProcess (fun j ω ↦ X (j * k) ((j + 1) * k) ω) P ∧
            IsErgodicProcess (fun j ω ↦ X (j * k) ((j + 1) * k) ω) P)) := rfl

/-- Logical equivalence characterizing `IsLiggettSubadditiveArray`. -/
@[simp, grind =]
lemma isLiggettSubadditiveArray_iff {X : ℕ → ℕ → Ω → ℝ} {P : Measure Ω} :
    IsLiggettSubadditiveArray X P ↔
      (∀ {m n : ℕ}, m < n → Measurable (X m n)) ∧
        Integrable (fun ω ↦ max (X 0 1 ω) 0) P ∧
        (∀ {m n : ℕ}, 0 < m → m < n → ∀ᵐ ω ∂P, X 0 n ω ≤ X 0 m ω + X m n ω) ∧
        (∀ m : ℕ,
          Measure.map (fun ω (k : ℕ) ↦ X m (m + (k + 1)) ω) P =
            Measure.map (fun ω (k : ℕ) ↦ X 0 (k + 1) ω) P) ∧
        (∀ k : ℕ, 0 < k →
          IsStationaryProcess (fun j ω ↦ X (j * k) ((j + 1) * k) ω) P ∧
            IsErgodicProcess (fun j ω ↦ X (j * k) ((j + 1) * k) ω) P) := Iff.rfl

/-- Strict-upper-triangle measurability of a Liggett subadditive array. -/
theorem IsLiggettSubadditiveArray.measurable {X : ℕ → ℕ → Ω → ℝ} {P : Measure Ω}
    (hX : IsLiggettSubadditiveArray X P) {m n : ℕ} (hmn : m < n) :
    Measurable (X m n) := hX.1 hmn

/-- Integrability of the unit-step positive part `max (X 0 1 ω) 0`. -/
theorem IsLiggettSubadditiveArray.integrable_posPart_one {X : ℕ → ℕ → Ω → ℝ} {P : Measure Ω}
    (hX : IsLiggettSubadditiveArray X P) :
    Integrable (fun ω ↦ max (X 0 1 ω) 0) P := hX.2.1

/-- Origin-anchored almost-everywhere subadditivity `X 0 n ≤ X 0 m + X m n` for `0 < m < n`. -/
theorem IsLiggettSubadditiveArray.ae_subadditive {X : ℕ → ℕ → Ω → ℝ} {P : Measure Ω}
    (hX : IsLiggettSubadditiveArray X P) {m n : ℕ} (hm : 0 < m) (hmn : m < n) :
    ∀ᵐ ω ∂P, X 0 n ω ≤ X 0 m ω + X m n ω := hX.2.2.1 hm hmn

/-- Row pushforward-law stationarity of a Liggett subadditive array. -/
theorem IsLiggettSubadditiveArray.map_row_eq {X : ℕ → ℕ → Ω → ℝ} {P : Measure Ω}
    (hX : IsLiggettSubadditiveArray X P) (m : ℕ) :
    Measure.map (fun ω (k : ℕ) ↦ X m (m + (k + 1)) ω) P =
      Measure.map (fun ω (k : ℕ) ↦ X 0 (k + 1) ω) P := hX.2.2.2.1 m

/-- Strict stationarity of the `k`-step diagonal block process for `k > 0`. -/
theorem IsLiggettSubadditiveArray.isStationaryProcess_blocks {X : ℕ → ℕ → Ω → ℝ} {P : Measure Ω}
    (hX : IsLiggettSubadditiveArray X P) {k : ℕ} (hk : 0 < k) :
    IsStationaryProcess (fun j ω ↦ X (j * k) ((j + 1) * k) ω) P := (hX.2.2.2.2 k hk).1

/-- Ergodicity of the `k`-step diagonal block process for `k > 0`. -/
theorem IsLiggettSubadditiveArray.isErgodicProcess_blocks {X : ℕ → ℕ → Ω → ℝ} {P : Measure Ω}
    (hX : IsLiggettSubadditiveArray X P) {k : ℕ} (hk : 0 < k) :
    IsErgodicProcess (fun j ω ↦ X (j * k) ((j + 1) * k) ω) P := (hX.2.2.2.2 k hk).2

private lemma row_identDistrib_of_map_eq {X : ℕ → ℕ → Ω → ℝ} {P : Measure Ω}
    (hmeas : ∀ {m n : ℕ}, m < n → Measurable (X m n))
    (hrow : ∀ m : ℕ,
      Measure.map (fun ω (k : ℕ) ↦ X m (m + (k + 1)) ω) P =
        Measure.map (fun ω (k : ℕ) ↦ X 0 (k + 1) ω) P)
    (m : ℕ) {k : ℕ} (hk : 0 < k) :
    IdentDistrib (X m (m + k)) (X 0 k) P P := by
  have hm_row : Measurable (fun ω (i : ℕ) ↦ X m (m + (i + 1)) ω) :=
    Measurable.of_eval fun i ↦ hmeas (by omega)
  have h0_row : Measurable (fun ω (i : ℕ) ↦ X 0 (i + 1) ω) :=
    Measurable.of_eval fun i ↦ hmeas (by omega)
  refine ⟨(hmeas (by omega)).aemeasurable, (hmeas hk).aemeasurable, ?_⟩
  have heval := congrArg (fun μ : Measure (ℕ → ℝ) ↦ μ.map (fun u : ℕ → ℝ ↦ u (k - 1))) (hrow m)
  rw [Measure.map_map (measurable_pi_apply (k - 1)) hm_row,
    Measure.map_map (measurable_pi_apply (k - 1)) h0_row] at heval
  simpa only [Function.comp_def, Nat.sub_add_cancel hk] using heval

/-- Marginal distributional stationarity `IdentDistrib (X m (m + k)) (X 0 k) P P` for `k > 0`. -/
theorem IsLiggettSubadditiveArray.identDistrib_entry {X : ℕ → ℕ → Ω → ℝ} {P : Measure Ω}
    (hX : IsLiggettSubadditiveArray X P) (m : ℕ) {k : ℕ} (hk : 0 < k) :
    IdentDistrib (X m (m + k)) (X 0 k) P P :=
  row_identDistrib_of_map_eq (fun hmn ↦ hX.measurable hmn) hX.map_row_eq m hk

/-- **Independent-block constructor for `IsLiggettSubadditiveArray`.** On a probability space, when
each diagonal block sequence `j ↦ X (j * k) ((j + 1) * k)` (`k > 0`) is mutually independent under
`P`, row distribution stationarity automatically yields identical block marginals and hence both
strict stationarity and ergodicity of all diagonal block processes. -/
theorem IsLiggettSubadditiveArray.of_iIndepFun_blocks {X : ℕ → ℕ → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P]
    (hmeas : ∀ {m n : ℕ}, m < n → Measurable (X m n))
    (hint : Integrable (fun ω ↦ max (X 0 1 ω) 0) P)
    (hsub : ∀ {m n : ℕ}, 0 < m → m < n → ∀ᵐ ω ∂P, X 0 n ω ≤ X 0 m ω + X m n ω)
    (hrow : ∀ m : ℕ,
      Measure.map (fun ω (k : ℕ) ↦ X m (m + (k + 1)) ω) P =
        Measure.map (fun ω (k : ℕ) ↦ X 0 (k + 1) ω) P)
    (hindep : ∀ k : ℕ, 0 < k → iIndepFun (fun j ω ↦ X (j * k) ((j + 1) * k) ω) P) :
    IsLiggettSubadditiveArray X P := by
  refine ⟨hmeas, hint, hsub, hrow, fun k hk ↦ ?_⟩
  have hident : ∀ j : ℕ,
      IdentDistrib (fun ω ↦ X (j * k) ((j + 1) * k) ω)
        (fun ω ↦ X (0 * k) ((0 + 1) * k) ω) P P := fun j ↦ by
    simpa only [Nat.zero_mul, Nat.zero_add, Nat.one_mul, Nat.succ_mul] using
      row_identDistrib_of_map_eq hmeas hrow (j * k) hk
  have herg := isErgodicProcess_of_iIndepFun_identDistrib (hindep k hk) hident
  exact ⟨herg.isStationaryProcess, herg⟩

/-- Extended expectation $\widetilde{\mathbb{E}}[f] := \int f^+ \, dP - \int^- f^- \, dP \in
[-\infty, \infty)$ of a real-valued function `f : Ω → ℝ` whose positive part has finite integral,
factored onto `ProbabilityTheory.extendedExpectation`. -/
def liggettExtendedExpectation (f : Ω → ℝ) (P : Measure Ω) : EReal :=
  letI := Classical.propDecidable
  if Integrable (fun ω ↦ max (f ω) 0) P then extendedExpectation P f
  else extendedExpectation P (fun ω ↦ min (f ω) 0)

/-- When `max (f ω) 0` is `P`-integrable, `liggettExtendedExpectation f P` coincides with
`extendedExpectation P f`. -/
lemma liggettExtendedExpectation_eq_extendedExpectation {f : Ω → ℝ} {P : Measure Ω}
    (hf : Integrable (fun ω ↦ max (f ω) 0) P) :
    liggettExtendedExpectation f P = extendedExpectation P f := by
  classical
  simp [liggettExtendedExpectation, hf]

/-- Definitional expansion of `liggettExtendedExpectation`. -/
lemma liggettExtendedExpectation_def (f : Ω → ℝ) (P : Measure Ω) :
    liggettExtendedExpectation f P =
      ((∫ ω, max (f ω) 0 ∂P : ℝ) : EReal) -
        ((∫⁻ ω, ENNReal.ofReal (max (-f ω) 0) ∂P : ℝ≥0∞) : EReal) := by
  classical
  by_cases hf : Integrable (fun ω ↦ max (f ω) 0) P
  · have hpos_int :
        ∫⁻ ω, ENNReal.ofReal (max (f ω) 0) ∂P = ENNReal.ofReal (∫ ω, max (f ω) 0 ∂P) :=
      (ofReal_integral_eq_lintegral_ofReal hf (Eventually.of_forall fun _ ↦ le_max_right _ _)).symm
    have hpos_nn : 0 ≤ ∫ ω, max (f ω) 0 ∂P := integral_nonneg fun _ ↦ le_max_right _ _
    rw [liggettExtendedExpectation_eq_extendedExpectation hf,
      extendedExpectation_eq_posPart_sub_negPart, hpos_int, EReal.coe_ennreal_ofReal,
      max_eq_left hpos_nn]
  · have hpos_zero : ∀ ω, max (min (f ω) 0) 0 = 0 := fun ω ↦ by simp
    have hneg_eq : ∀ ω, max (-min (f ω) 0) 0 = max (-f ω) 0 := fun ω ↦ by
      rcases le_total (f ω) 0 with h | h <;> simp [h]
    have hite :
        liggettExtendedExpectation f P = extendedExpectation P (fun ω ↦ min (f ω) 0) := by
      classical
      simp [liggettExtendedExpectation, hf]
    rw [hite, extendedExpectation_eq_posPart_sub_negPart]
    simp_rw [hpos_zero, hneg_eq]
    simp only [ENNReal.ofReal_zero, lintegral_zero, EReal.coe_ennreal_zero,
      integral_undef hf, EReal.coe_zero]

/-- The *Liggett asymptotic time constant*
$\gamma(X, P) := \inf_{n \in \mathbb{N}} \widetilde{\mathbb{E}}[X_{0, n+1}] / (n + 1) \in
[-\infty, \infty)$ of an array `X : ℕ → ℕ → Ω → ℝ` under `P`. -/
def liggettTimeConstant (X : ℕ → ℕ → Ω → ℝ) (P : Measure Ω) : EReal :=
  ⨅ n : ℕ, liggettExtendedExpectation (X 0 (n + 1)) P / ((n + 1 : ℕ) : EReal)

/-- Definitional expansion of `liggettTimeConstant`. -/
lemma liggettTimeConstant_def (X : ℕ → ℕ → Ω → ℝ) (P : Measure Ω) :
    liggettTimeConstant X P =
      ⨅ n : ℕ, liggettExtendedExpectation (X 0 (n + 1)) P / ((n + 1 : ℕ) : EReal) :=
  liggettTimeConstant.eq_def X P

/-- Finite real projection `(liggettTimeConstant X P).toReal` of the Liggett asymptotic time
constant, meaningful when `liggettTimeConstant X P ≠ ⊥`. -/
@[expose] def liggettRealConstant (X : ℕ → ℕ → Ω → ℝ) (P : Measure Ω) : ℝ :=
  (liggettTimeConstant X P).toReal

/-- Definitional expansion of `liggettRealConstant`. -/
lemma liggettRealConstant_def (X : ℕ → ℕ → Ω → ℝ) (P : Measure Ω) :
    liggettRealConstant X P = (liggettTimeConstant X P).toReal := rfl

/-- `liggettExtendedExpectation f P` never takes the value `⊤`. -/
theorem liggettExtendedExpectation_ne_top (f : Ω → ℝ) (P : Measure Ω) :
    liggettExtendedExpectation f P ≠ ⊤ := by
  rw [liggettExtendedExpectation_def, sub_eq_add_neg]
  exact EReal.add_ne_top (EReal.coe_ne_top _)
    (by rw [ne_eq, EReal.neg_eq_top_iff]; exact EReal.coe_ennreal_ne_bot _)

/-- `liggettTimeConstant X P` never takes the value `⊤`. -/
theorem liggettTimeConstant_ne_top (X : ℕ → ℕ → Ω → ℝ) (P : Measure Ω) :
    liggettTimeConstant X P ≠ ⊤ := by
  have hle : liggettTimeConstant X P ≤ liggettExtendedExpectation (X 0 1) P := by
    rw [liggettTimeConstant_def]
    simpa only [Nat.zero_add, Nat.cast_one, div_one] using iInf_le
      (fun n : ℕ ↦ liggettExtendedExpectation (X 0 (n + 1)) P / ((n + 1 : ℕ) : EReal)) 0
  exact (hle.trans_lt (liggettExtendedExpectation_ne_top (X 0 1) P).lt_top).ne

/-- `liggettTimeConstant X P` is strictly less than `⊤`. -/
theorem liggettTimeConstant_lt_top (X : ℕ → ℕ → Ω → ℝ) (P : Measure Ω) :
    liggettTimeConstant X P < ⊤ := (liggettTimeConstant_ne_top X P).lt_top

/-- When `f` is `P`-integrable, `liggettExtendedExpectation f P` coincides with the real Bochner
expectation `((∫ ω, f ω ∂P : ℝ) : EReal)`. -/
theorem liggettExtendedExpectation_eq_coe_integral {f : Ω → ℝ} {P : Measure Ω}
    (hf : Integrable f P) :
    liggettExtendedExpectation f P = ((∫ ω, f ω ∂P : ℝ) : EReal) := by
  rw [liggettExtendedExpectation_eq_extendedExpectation hf.pos_part]
  exact extendedExpectation_of_integrable hf

end Definitions

section PositivePartAndUpperBound

variable {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → ℕ → Ω → ℝ} {P : Measure Ω}

/-- Integrability from measurability, integrable positive part, and finite negative-part
lintegral. -/
lemma integrable_of_measurable_posPart_and_lintegral_negPart {f : Ω → ℝ}
    (hf_meas : Measurable f) (hf_pos : Integrable (fun ω ↦ max (f ω) 0) P)
    (hf_neg : ∫⁻ ω, ENNReal.ofReal (max (-f ω) 0) ∂P ≠ ⊤) :
    Integrable f P :=
  integrable_of_aemeasurable_posPart_and_lintegral_negPart hf_meas.aemeasurable hf_pos <| by
    simpa only [show ∀ x : ℝ, ENNReal.ofReal (max (-x) 0) = ENNReal.ofReal (-x) from fun x ↦ by
      rcases le_total (-x) 0 with h | h <;> simp [h]] using hf_neg

/-- Positive part of unit-step `X i (i + 1)` is `P`-integrable with constant expectation. -/
lemma integrable_posPart_unit (hX : IsLiggettSubadditiveArray X P) (i : ℕ) :
    Integrable (fun ω ↦ max (X i (i + 1) ω) 0) P ∧
      ∫ ω, max (X i (i + 1) ω) 0 ∂P = ∫ ω, max (X 0 1 ω) 0 ∂P := by
  let p : ℝ → ℝ := fun x ↦ max x 0
  have hp : Measurable p := measurable_id.max measurable_const
  have hid : IdentDistrib (p ∘ X i (i + 1)) (p ∘ X 0 1) P P :=
    (hX.identDistrib_entry i Nat.one_pos).comp hp
  exact ⟨hid.integrable_iff.mpr hX.integrable_posPart_one, hid.integral_eq⟩

/-- Origin-anchored unit-step sum upper bound `X 0 n ≤ ∑ i < n, X i (i + 1)` `P`-almost
everywhere for `n ≥ 1`. -/
lemma ae_le_sum_unit (hX : IsLiggettSubadditiveArray X P) {n : ℕ} (hn : 1 ≤ n) :
    ∀ᵐ ω ∂P, X 0 n ω ≤ ∑ i ∈ Finset.range n, X i (i + 1) ω := by
  induction n with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm
    · simp
    · filter_upwards [hX.ae_subadditive hm (Nat.lt_succ_self m), ih hm] with ω hsub hih
      rw [Finset.sum_range_succ]; linarith

/-- For every `n ≥ 1`, the positive part `max (X 0 n ω) 0` of a Liggett subadditive array is
`P`-integrable. -/
theorem IsLiggettSubadditiveArray.integrable_posPart_zero (hX : IsLiggettSubadditiveArray X P)
    {n : ℕ} (hn : 1 ≤ n) :
    Integrable (fun ω ↦ max (X 0 n ω) 0) P := by
  have hsum_int : Integrable (fun ω ↦ ∑ i ∈ Finset.range n, max (X i (i + 1) ω) 0) P :=
    integrable_finsetSum (Finset.range n) fun i _ ↦ (integrable_posPart_unit hX i).1
  refine Integrable.mono' hsum_int
    ((hX.measurable (by omega)).max measurable_const).aestronglyMeasurable ?_
  filter_upwards [ae_le_sum_unit hX hn] with ω hle
  rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
  exact max_le (hle.trans (Finset.sum_le_sum fun _ _ ↦ le_max_left _ _))
    (Finset.sum_nonneg fun _ _ ↦ le_max_right _ _)

/-- For every `m : ℕ` and `k ≥ 1`, the positive part `max (X m (m + k) ω) 0` is `P`-integrable
and has expectation equal to `∫ ω, max (X 0 k ω) 0 ∂P`. -/
theorem IsLiggettSubadditiveArray.integrable_posPart_entry (hX : IsLiggettSubadditiveArray X P)
    (m : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    Integrable (fun ω ↦ max (X m (m + k) ω) 0) P ∧
      ∫ ω, max (X m (m + k) ω) 0 ∂P = ∫ ω, max (X 0 k ω) 0 ∂P := by
  let p : ℝ → ℝ := fun x ↦ max x 0
  have hp : Measurable p := measurable_id.max measurable_const
  have hid : IdentDistrib (p ∘ X m (m + k)) (p ∘ X 0 k) P P :=
    (hX.identDistrib_entry m hk).comp hp
  exact ⟨hid.integrable_iff.mpr (hX.integrable_posPart_zero hk), hid.integral_eq⟩

/-- Extended expectation is bounded above by the integral of the positive part. -/
lemma liggettExtendedExpectation_le_integral_posPart (f : Ω → ℝ) (P : Measure Ω) :
    liggettExtendedExpectation f P ≤ ((∫ ω, max (f ω) 0 ∂P : ℝ) : EReal) := by
  rw [liggettExtendedExpectation_def, sub_eq_add_neg]
  have hneg : -((∫⁻ ω, ENNReal.ofReal (max (-f ω) 0) ∂P : ℝ≥0∞) : EReal) ≤ 0 := by
    have h0 : (0 : EReal) = -(0 : EReal) := neg_zero.symm
    rw [h0, EReal.neg_le_neg_iff]
    exact EReal.coe_ennreal_nonneg _
  simpa using add_le_add_right hneg ((∫ ω, max (f ω) 0 ∂P : ℝ) : EReal)

/-- For every `X` and `P`, `liggettTimeConstant X P ≤ ∫ ω, max (X 0 1 ω) 0 ∂P`. -/
theorem liggettTimeConstant_le_integral_posPart_one (X : ℕ → ℕ → Ω → ℝ) (P : Measure Ω) :
    liggettTimeConstant X P ≤ ((∫ ω, max (X 0 1 ω) 0 ∂P : ℝ) : EReal) := by
  have hle : liggettTimeConstant X P ≤ liggettExtendedExpectation (X 0 1) P := by
    rw [liggettTimeConstant_def]
    simpa only [Nat.zero_add, Nat.cast_one, div_one] using iInf_le
      (fun n : ℕ ↦ liggettExtendedExpectation (X 0 (n + 1)) P / ((n + 1 : ℕ) : EReal)) 0
  exact hle.trans (liggettExtendedExpectation_le_integral_posPart (X 0 1) P)

private lemma integrable_max_neg_const [IsFiniteMeasure P] {f : Ω → ℝ}
    (hf_meas : Measurable f) (hf_pos : Integrable (fun ω ↦ max (f ω) 0) P) (M : ℕ) :
    Integrable (fun ω ↦ max (f ω) (-(M : ℝ))) P := by
  refine Integrable.mono' (hf_pos.add (integrable_const (M : ℝ)))
    (hf_meas.max measurable_const).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
  change |max (f ω) (-(M : ℝ))| ≤ max (f ω) 0 + (M : ℝ)
  rw [abs_le]
  have hlo : -(M : ℝ) ≤ max (f ω) (-(M : ℝ)) := le_max_right _ _
  have hup : max (f ω) (-(M : ℝ)) ≤ max (f ω) 0 :=
    max_le_max_left _ (neg_nonpos.mpr (Nat.cast_nonneg M))
  constructor <;> linarith [le_max_right (f ω) 0, Nat.cast_nonneg (α := ℝ) M]

private lemma iInf_integral_max_neg_eq_liggettExtendedExpectation [IsFiniteMeasure P]
    {f : Ω → ℝ} (hf_meas : Measurable f) (hf_pos : Integrable (fun ω ↦ max (f ω) 0) P) :
    (⨅ M : ℕ, ((∫ ω, max (f ω) (-(M : ℝ)) ∂P : ℝ) : EReal)) =
      liggettExtendedExpectation f P := by
  have hdecomp : ∀ (M : ℕ) (ω : Ω),
      max (f ω) (-(M : ℝ)) = max (f ω) 0 - min (max (-f ω) 0) (M : ℝ) := fun M ω ↦ by
    have hM : 0 ≤ (M : ℝ) := Nat.cast_nonneg M
    rcases le_total 0 (f ω) with h0 | h0
    · rw [max_eq_left (by linarith), max_eq_left h0, max_eq_right (neg_nonpos.mpr h0),
        min_eq_left hM, sub_zero]
    · rw [max_eq_right h0, max_eq_left (neg_nonneg.mpr h0), zero_sub]
      rcases le_total (-f ω) (M : ℝ) with h1 | h1
      · rw [min_eq_left h1, max_eq_left (by linarith)]; ring
      · rw [min_eq_right h1, max_eq_right (by linarith)]
  have hmin_int : ∀ M : ℕ, Integrable (fun ω ↦ min (max (-f ω) 0) (M : ℝ)) P := fun M ↦
    Integrable.of_bound
      ((hf_meas.neg.max measurable_const).min measurable_const).aestronglyMeasurable
      (M : ℝ) (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min (le_max_right _ _) (Nat.cast_nonneg M))]
        exact min_le_right _ _)
  have hlint_sup :
      (⨆ M : ℕ, ∫⁻ ω, ENNReal.ofReal (min (max (-f ω) 0) (M : ℝ)) ∂P) =
        ∫⁻ ω, ENNReal.ofReal (max (-f ω) 0) ∂P := by
    have hmeas_seq : ∀ M : ℕ,
        Measurable (fun ω ↦ ENNReal.ofReal (min (max (-f ω) 0) (M : ℝ))) :=
      fun M ↦ ((hf_meas.neg.max measurable_const).min measurable_const).ennreal_ofReal
    rw [(lintegral_iSup hmeas_seq fun M₁ M₂ hM ω ↦
      ENNReal.ofReal_le_ofReal (min_le_min_left _ (Nat.cast_le.mpr hM))).symm]
    refine lintegral_congr fun ω ↦ le_antisymm
      (iSup_le fun _ ↦ ENNReal.ofReal_le_ofReal (min_le_left _ _)) ?_
    let M₀ : ℕ := Nat.ceil (max (-f ω) 0)
    have heq : ENNReal.ofReal (max (-f ω) 0) =
        ENNReal.ofReal (min (max (-f ω) 0) (M₀ : ℝ)) := by rw [min_eq_left (Nat.le_ceil _)]
    exact heq ▸ le_iSup (fun M : ℕ ↦ ENNReal.ofReal (min (max (-f ω) 0) (M : ℝ))) M₀
  let C : ℝ := ∫ ω, max (f ω) 0 ∂P
  let v : ℕ → ℝ := fun M ↦ ∫ ω, min (max (-f ω) 0) (M : ℝ) ∂P
  let u : ℕ → ℝ≥0∞ := fun M ↦ ∫⁻ ω, ENNReal.ofReal (min (max (-f ω) 0) (M : ℝ)) ∂P
  have hv_nn : ∀ M : ℕ, 0 ≤ v M :=
    fun M ↦ integral_nonneg fun _ ↦ le_min (le_max_right _ _) (Nat.cast_nonneg M)
  have huv : ∀ M : ℕ, u M = ENNReal.ofReal (v M) := fun M ↦
    (ofReal_integral_eq_lintegral_ofReal (hmin_int M)
      (Eventually.of_forall fun _ ↦ le_min (le_max_right _ _) (Nat.cast_nonneg M))).symm
  have hterm_eq : ∀ M : ℕ,
      ((∫ ω, max (f ω) (-(M : ℝ)) ∂P : ℝ) : EReal) = ((C - v M : ℝ) : EReal) := fun M ↦ by
    congr 1; simp_rw [hdecomp M]; exact integral_sub hf_pos (hmin_int M)
  simp_rw [hterm_eq]
  rw [liggettExtendedExpectation_def, ← hlint_sup]
  change (⨅ M : ℕ, ((C - v M : ℝ) : EReal)) = (C : EReal) - ((⨆ M : ℕ, u M : ℝ≥0∞) : EReal)
  refine le_antisymm ?_ ?_
  · by_cases htop : (⨆ M : ℕ, u M) = ⊤
    · rw [htop, EReal.coe_ennreal_top, sub_eq_add_neg, EReal.neg_top, EReal.add_bot, le_bot_iff]
      by_contra hnb
      let r : ℝ := (⨅ M : ℕ, ((C - v M : ℝ) : EReal)).toReal
      have hr : (r : EReal) = ⨅ M : ℕ, ((C - v M : ℝ) : EReal) :=
        EReal.coe_toReal
          ((iInf_le (fun M : ℕ ↦ ((C - v M : ℝ) : EReal)) 0).trans_lt (EReal.coe_lt_top _)).ne hnb
      have hub : ∀ M : ℕ, u M ≤ ENNReal.ofReal (C - r) := fun M ↦ by
        have hle := EReal.coe_le_coe_iff.mp (hr ▸ iInf_le (fun m : ℕ ↦ ((C - v m : ℝ) : EReal)) M)
        exact huv M ▸ ENNReal.ofReal_le_ofReal (by linarith)
      exact ENNReal.ofReal_ne_top (top_le_iff.mp (htop ▸ iSup_le hub))
    · let S : ℝ := (⨆ M : ℕ, u M).toReal
      rw [(EReal.coe_ennreal_toReal htop).symm, ← EReal.coe_sub]
      by_contra hlt
      rw [not_le] at hlt
      let r : ℝ := (⨅ M : ℕ, ((C - v M : ℝ) : EReal)).toReal
      have hr : (r : EReal) = ⨅ M : ℕ, ((C - v M : ℝ) : EReal) :=
        EReal.coe_toReal
          ((iInf_le (fun M : ℕ ↦ ((C - v M : ℝ) : EReal)) 0).trans_lt (EReal.coe_lt_top _)).ne
          (ne_bot_of_gt hlt)
      have hlt_r : C - S < r := EReal.coe_lt_coe_iff.mp (hr ▸ hlt)
      have hr_le0 : r ≤ C - v 0 := EReal.coe_le_coe_iff.mp
        (hr ▸ iInf_le (fun m : ℕ ↦ ((C - v m : ℝ) : EReal)) 0)
      have hub : ⨆ M : ℕ, u M ≤ ENNReal.ofReal (C - r) := iSup_le fun M ↦ by
        have hle := EReal.coe_le_coe_iff.mp (hr ▸ iInf_le (fun m : ℕ ↦ ((C - v m : ℝ) : EReal)) M)
        exact huv M ▸ ENNReal.ofReal_le_ofReal (by linarith)
      have hS_le : S ≤ C - r := by
        have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hub
        rwa [ENNReal.toReal_ofReal (by linarith [hv_nn 0])] at h1
      linarith
  · refine le_iInf fun M ↦ ?_
    rw [EReal.coe_sub, sub_eq_add_neg, sub_eq_add_neg]
    refine add_le_add_right ?_ _
    rw [EReal.neg_le_neg_iff, ← max_eq_left (hv_nn M), ← EReal.coe_ennreal_ofReal, ← huv M,
      EReal.coe_ennreal_le_coe_ennreal_iff]
    exact le_iSup u M

private lemma ae_tendsto_div_zero_of_identDistrib_integrable [IsProbabilityMeasure P]
    {Y : ℕ → Ω → ℝ} {Z : Ω → ℝ}
    (hY_nn : ∀ m ω, 0 ≤ Y m ω) (hZ_nn : ∀ ω, 0 ≤ Z ω)
    (hZ_int : Integrable Z P) (hid : ∀ m : ℕ, IdentDistrib (Y m) Z P P) :
    ∀ᵐ ω ∂P, Tendsto (fun m : ℕ ↦ Y m ω / (m : ℝ)) atTop (𝓝 0) := by
  have hq : ∀ q : ℕ, ∀ᵐ ω ∂P, ∀ᶠ m : ℕ in atTop, Y m ω ≤ (1 / ((q : ℝ) + 1)) * (m : ℝ) := by
    intro q
    let c : ℝ := (q : ℝ) + 1
    have hc_pos : 0 < c := by positivity
    let msP : MeasureSpace Ω := ⟨P⟩
    have htsum_Z : (∑' m : ℕ, P {ω | (m : ℝ) < c * Z ω}) < ∞ :=
      @tsum_prob_mem_Ioi_lt_top Ω msP _ (fun ω ↦ c * Z ω) (hZ_int.const_mul c)
        (fun ω ↦ mul_nonneg hc_pos.le (hZ_nn ω))
    have hprob_eq : ∀ m : ℕ,
        P {ω | (1 / c) * (m : ℝ) < Y m ω} = P {ω | (m : ℝ) < c * Z ω} := fun m ↦ by
      have heq2 : {ω | (m : ℝ) < c * Z ω} = Z ⁻¹' Set.Ioi ((1 / c) * (m : ℝ)) := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ioi, one_div]
        rw [inv_mul_lt_iff₀ hc_pos]
      exact heq2 ▸ (hid m).measure_mem_eq measurableSet_Ioi
    have htsum_Y : (∑' m : ℕ, P {ω | (1 / c) * (m : ℝ) < Y m ω}) ≠ ∞ := by
      simp_rw [hprob_eq]; exact htsum_Z.ne
    filter_upwards [compl_mem_ae_iff.mpr (measure_limsup_atTop_eq_zero (μ := P) htsum_Y)]
      with ω hω
    change ω ∉ limsup (fun m : ℕ ↦ {ω' | (1 / c) * (m : ℝ) < Y m ω'}) atTop at hω
    rw [Filter.mem_limsup_iff_frequently_mem, Filter.frequently_atTop] at hω
    push Not at hω
    obtain ⟨N, hN⟩ := hω
    exact eventually_atTop.mpr ⟨N, fun m hm ↦ le_of_not_gt (hN m hm)⟩
  filter_upwards [ae_all_iff.mpr hq] with ω hω
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨q, hq_lt⟩ : ∃ q : ℕ, 1 / ((q : ℝ) + 1) < ε := ⟨Nat.ceil (1 / ε), by
    rw [div_lt_iff₀ (by positivity), mul_comm, ← div_lt_iff₀ hε]
    linarith [Nat.le_ceil (1 / ε)]⟩
  filter_upwards [eventually_ge_atTop 1, hω q] with m hm hle
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (hY_nn m ω) hm_pos.le)]
  exact ((div_le_iff₀ hm_pos).mpr hle).trans_lt hq_lt

private lemma ae_block_domination (hX : IsLiggettSubadditiveArray X P) {k : ℕ} (hk : 1 ≤ k) :
    ∀ m : ℕ, 1 ≤ m →
      ∀ᵐ ω ∂P, X 0 (m * k) ω ≤ ∑ j ∈ Finset.range m, X (j * k) ((j + 1) * k) ω := by
  intro m
  induction m with
  | zero => intro hm; omega
  | succ n ih =>
    intro _
    rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn
    · exact Eventually.of_forall fun _ ↦ by simp
    · have hlt : n * k < (n + 1) * k := by rw [Nat.succ_mul]; exact Nat.lt_add_of_pos_right hk
      filter_upwards [hX.ae_subadditive (Nat.mul_pos hn hk) hlt, ih hn] with ω hsub hih
      rw [Finset.sum_range_succ]
      linarith

/-- **Almost-sure upper bound in Liggett's Subadditive Ergodic Theorem.** On a probability space,
every Liggett subadditive array satisfies
`limsup (fun n : ℕ ↦ ((X 0 n ω / n : ℝ) : EReal)) atTop ≤ liggettTimeConstant X P` almost surely. -/
theorem IsLiggettSubadditiveArray.ae_limsup_div_le_liggettTimeConstant [IsProbabilityMeasure P]
    (hX : IsLiggettSubadditiveArray X P) :
    ∀ᵐ ω ∂P,
      limsup (fun n : ℕ ↦ ((X 0 n ω / (n : ℝ) : ℝ) : EReal)) atTop ≤
        liggettTimeConstant X P := by
  have hkM : ∀ (k M : ℕ),
      ∀ᵐ ω ∂P,
        limsup (fun n : ℕ ↦ ((X 0 n ω / (n : ℝ) : ℝ) : EReal)) atTop ≤
          (((∫ ω', max (X 0 (k + 1) ω') (-(M : ℝ)) ∂P) / ((k + 1 : ℕ) : ℝ) : ℝ) : EReal) := by
    intro k M
    let K : ℕ := k + 1
    have hK : 1 ≤ K := by omega
    have hK_pos : 0 < K := by omega
    let gM : ℝ → ℝ := fun x ↦ max x (-(M : ℝ))
    have hgM_int : Integrable (fun ω ↦ gM (X 0 K ω)) P :=
      integrable_max_neg_const (hX.measurable hK_pos) (hX.integrable_posPart_zero hK) M
    have herg : ∀ᵐ ω ∂P,
        Tendsto (fun m : ℕ ↦ (m : ℝ)⁻¹ * ∑ j ∈ Finset.range m, gM (X (j * K) ((j + 1) * K) ω))
          atTop (𝓝 (∫ ω', gM (X 0 K ω') ∂P)) := by
      have h1 := (hX.isErgodicProcess_blocks hK_pos).ae_tendsto_cesaro_integral
        (f := gM) (measurable_id.max measurable_const)
        (by simpa only [Nat.zero_mul, Nat.zero_add, Nat.one_mul] using hgM_int)
      simpa only [Nat.zero_mul, Nat.zero_add, Nat.one_mul] using h1
    have hdom_all : ∀ᵐ ω ∂P, ∀ m : ℕ, 1 ≤ m →
        X 0 (m * K) ω ≤ ∑ j ∈ Finset.range m, X (j * K) ((j + 1) * K) ω :=
      ae_all_iff.mpr fun m ↦ if hm : 1 ≤ m then
        (ae_block_domination hX hK m hm).mono fun _ h _ ↦ h
      else Eventually.of_forall fun _ h ↦ (hm h).elim
    have hrem_sub : ∀ r : ℕ, ∀ᵐ ω ∂P, ∀ m : ℕ, 1 ≤ m → 1 ≤ r → r < K →
        X 0 (m * K + r) ω ≤ X 0 (m * K) ω + max (X (m * K) (m * K + r) ω) 0 := fun r ↦
      ae_all_iff.mpr fun m ↦ if hcond : 1 ≤ m ∧ 1 ≤ r ∧ r < K then by
        filter_upwards [hX.ae_subadditive (Nat.mul_pos hcond.1 hK_pos)
          (Nat.lt_add_of_pos_right hcond.2.1)] with ω hsub _ _ _
        exact hsub.trans (add_le_add_right (le_max_left _ _) _)
      else Eventually.of_forall fun _ hm hr hrK ↦ (hcond ⟨hm, hr, hrK⟩).elim
    have hrem_lim : ∀ r : ℕ, ∀ᵐ ω ∂P, 1 ≤ r → r < K →
        Tendsto (fun m : ℕ ↦ max (X (m * K) (m * K + r) ω) 0 / (m : ℝ)) atTop (𝓝 0) := fun r ↦
      if hr : 1 ≤ r ∧ r < K then
        let p : ℝ → ℝ := fun x ↦ max x 0
        have hp : Measurable p := measurable_id.max measurable_const
        (ae_tendsto_div_zero_of_identDistrib_integrable
          (fun _ _ ↦ le_max_right _ _) (fun _ ↦ le_max_right _ _)
          (hX.integrable_posPart_zero hr.1)
          (fun m ↦ (hX.identDistrib_entry (m * K) hr.1).comp hp)).mono fun _ h _ _ ↦ h
      else Eventually.of_forall fun _ hr1 hrK ↦ (hr ⟨hr1, hrK⟩).elim
    filter_upwards [herg, hdom_all, ae_all_iff.mpr hrem_sub, ae_all_iff.mpr hrem_lim] with ω
      hbirk hdom hrsub hrlim
    let μM : ℝ := ∫ ω', gM (X 0 K ω') ∂P
    rw [limsup_le_iff]
    intro y hy
    obtain ⟨L, hμL, hLy⟩ : ∃ L : ℝ, μM / (K : ℝ) < L ∧ (L : EReal) ≤ y := by
      rcases eq_top_or_lt_top y with rfl | hyt
      · exact ⟨μM / (K : ℝ) + 1, by linarith, le_top⟩
      · lift y to ℝ using ⟨hyt.ne, ne_bot_of_gt hy⟩
        exact ⟨y, EReal.coe_lt_coe_iff.mp hy, le_rfl⟩
    suffices hev : ∀ᶠ n : ℕ in atTop, X 0 n ω / (n : ℝ) < L from
      hev.mono fun _ hn ↦ (EReal.coe_lt_coe_iff.mpr hn).trans_le hLy
    refine Filter.Eventually.atTop_of_arithmetic (Nat.ne_of_gt hK_pos) fun r hrK ↦ ?_
    have hratio : Tendsto (fun m : ℕ ↦ (m : ℝ) / ((K * m + r : ℕ) : ℝ)) atTop
        (𝓝 (1 / (K : ℝ))) := by
      have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have h1 : Tendsto (fun x : ℝ ↦ 1 / ((K : ℝ) + (r : ℝ) / x)) atTop
          (𝓝 (1 / ((K : ℝ) + 0))) :=
        tendsto_const_nhds.div
          (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)) (by simp [hK0])
      rw [add_zero] at h1
      refine (h1.comp tendsto_natCast_atTop_atTop).congr' ?_
      filter_upwards [eventually_ge_atTop 1] with m hm
      have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp only [Function.comp_apply, Nat.cast_add, Nat.cast_mul]; field_simp [hm0]
    have hbirk' : Tendsto
        (fun m : ℕ ↦ ((m : ℝ) / ((K * m + r : ℕ) : ℝ)) *
          ((m : ℝ)⁻¹ * ∑ j ∈ Finset.range m, gM (X (j * K) ((j + 1) * K) ω)))
        atTop (𝓝 ((1 / (K : ℝ)) * μM)) := hratio.mul hbirk
    rcases eq_or_lt_of_le (Nat.zero_le r) with rfl | hr1
    · have hlim0 : Tendsto
          (fun m : ℕ ↦ ((m : ℝ) / ((K * m + 0 : ℕ) : ℝ)) *
            ((m : ℝ)⁻¹ * ∑ j ∈ Finset.range m, gM (X (j * K) ((j + 1) * K) ω)))
          atTop (𝓝 (μM / (K : ℝ))) := by simpa [one_div, inv_mul_eq_div] using hbirk'
      filter_upwards [eventually_ge_atTop 1, hlim0.eventually (gt_mem_nhds hμL)] with m hm hlt
      have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hKm_pos : (0 : ℝ) < ((K * m + 0 : ℕ) : ℝ) :=
        Nat.cast_pos.mpr (by simp [Nat.mul_pos hK_pos hm])
      have hsum_le : X 0 (K * m + 0) ω ≤ ∑ j ∈ Finset.range m, gM (X (j * K) ((j + 1) * K) ω) := by
        rw [Nat.add_zero, mul_comm K m]
        exact (hdom m hm).trans (Finset.sum_le_sum fun _ _ ↦ le_max_left _ _)
      refine lt_of_le_of_lt ?_ hlt
      calc
        X 0 (K * m + 0) ω / ((K * m + 0 : ℕ) : ℝ)
            ≤ (∑ j ∈ Finset.range m, gM (X (j * K) ((j + 1) * K) ω)) / ((K * m + 0 : ℕ) : ℝ) :=
              div_le_div_of_nonneg_right hsum_le hKm_pos.le
        _ = ((m : ℝ) / ((K * m + 0 : ℕ) : ℝ)) *
              ((m : ℝ)⁻¹ * ∑ j ∈ Finset.range m, gM (X (j * K) ((j + 1) * K) ω)) := by
              field_simp [hm0, hKm_pos.ne']
    · have hrem_div : Tendsto
          (fun m : ℕ ↦ ((m : ℝ) / ((K * m + r : ℕ) : ℝ)) *
            (max (X (m * K) (m * K + r) ω) 0 / (m : ℝ))) atTop (𝓝 0) := by
        simpa using hratio.mul (hrlim r hr1 hrK)
      have hlimr : Tendsto
          (fun m : ℕ ↦ ((m : ℝ) / ((K * m + r : ℕ) : ℝ)) *
              ((m : ℝ)⁻¹ * ∑ j ∈ Finset.range m, gM (X (j * K) ((j + 1) * K) ω)) +
            ((m : ℝ) / ((K * m + r : ℕ) : ℝ)) *
              (max (X (m * K) (m * K + r) ω) 0 / (m : ℝ)))
          atTop (𝓝 (μM / (K : ℝ))) := by simpa [one_div, inv_mul_eq_div] using hbirk'.add hrem_div
      filter_upwards [eventually_ge_atTop 1, hlimr.eventually (gt_mem_nhds hμL)] with m hm hlt
      have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hKmr_pos : (0 : ℝ) < ((K * m + r : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hsum_le : X 0 (K * m + r) ω ≤
          (∑ j ∈ Finset.range m, gM (X (j * K) ((j + 1) * K) ω)) +
            max (X (m * K) (m * K + r) ω) 0 := by
        rw [mul_comm K m]
        linarith [hrsub r m hm hr1 hrK,
          (hdom m hm).trans (Finset.sum_le_sum (s := Finset.range m)
            fun j _ ↦ le_max_left (X (j * K) ((j + 1) * K) ω) (-(M : ℝ)))]
      refine lt_of_le_of_lt ?_ hlt
      calc
        X 0 (K * m + r) ω / ((K * m + r : ℕ) : ℝ)
            ≤ ((∑ j ∈ Finset.range m, gM (X (j * K) ((j + 1) * K) ω)) +
                max (X (m * K) (m * K + r) ω) 0) / ((K * m + r : ℕ) : ℝ) :=
              div_le_div_of_nonneg_right hsum_le hKmr_pos.le
        _ = ((m : ℝ) / ((K * m + r : ℕ) : ℝ)) *
              ((m : ℝ)⁻¹ * ∑ j ∈ Finset.range m, gM (X (j * K) ((j + 1) * K) ω)) +
            ((m : ℝ) / ((K * m + r : ℕ) : ℝ)) *
              (max (X (m * K) (m * K + r) ω) 0 / (m : ℝ)) := by
              field_simp [hm0, hKmr_pos.ne']
  filter_upwards [ae_all_iff.mpr fun k ↦ ae_all_iff.mpr fun M ↦ hkM k M] with ω hall
  rw [liggettTimeConstant_def]
  refine le_iInf fun k ↦ ?_
  have hk_pos : (0 : EReal) < ((k + 1 : ℕ) : EReal) := by
    rw [← EReal.coe_natCast, EReal.coe_pos]; positivity
  have hk_nt : ((k + 1 : ℕ) : EReal) ≠ ⊤ := EReal.natCast_ne_top _
  rw [← iInf_integral_max_neg_eq_liggettExtendedExpectation
    (hX.measurable (Nat.succ_pos k)) (hX.integrable_posPart_zero (by omega)),
    EReal.le_div_iff_mul_le hk_pos hk_nt]
  refine le_iInf fun M ↦ ?_
  rw [← EReal.le_div_iff_mul_le hk_pos hk_nt, ← EReal.coe_natCast, ← EReal.coe_div]
  exact hall k M

end PositivePartAndUpperBound

section LowerBoundAndMainTheorem

variable {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → ℕ → Ω → ℝ} {P : Measure Ω}

private def erealArctan (x : EReal) : ℝ :=
  if x = ⊥ then -(Real.pi / 2) else if x = ⊤ then Real.pi / 2 else Real.arctan x.toReal

private lemma erealArctan_strictMono : StrictMono erealArctan := by
  intro a b hab
  induction a <;> induction b
  · exact (lt_irrefl _ hab).elim
  · simp [erealArctan, Real.neg_pi_div_two_lt_arctan]
  · simp only [erealArctan, ↓reduceIte, top_ne_bot]; linarith [Real.pi_pos]
  · exact (not_lt_bot hab).elim
  · simp only [erealArctan, EReal.coe_ne_bot, EReal.coe_ne_top, ↓reduceIte, EReal.toReal_coe]
    exact Real.arctan_strictMono (EReal.coe_lt_coe_iff.mp hab)
  · simp [erealArctan, Real.arctan_lt_pi_div_two]
  · exact (not_top_lt hab).elim
  · exact (not_top_lt hab).elim
  · exact (lt_irrefl _ hab).elim

private lemma measurable_erealArctan : Measurable erealArctan :=
  EReal.measurable_of_measurable_real
    (by simpa [erealArctan] using Real.continuous_arctan.measurable)

private lemma norm_erealArctan_le (x : EReal) : ‖erealArctan x‖ ≤ Real.pi / 2 := by
  rw [Real.norm_eq_abs, abs_le]
  induction x with
  | bot => simp only [erealArctan, ↓reduceIte]; exact ⟨le_rfl, by linarith [Real.pi_pos]⟩
  | coe r =>
    simp only [erealArctan, EReal.coe_ne_bot, EReal.coe_ne_top, ↓reduceIte, EReal.toReal_coe]
    exact ⟨(Real.neg_pi_div_two_lt_arctan r).le, (Real.arctan_lt_pi_div_two r).le⟩
  | top =>
    simp only [erealArctan, top_ne_bot, ↓reduceIte]
    exact ⟨by linarith [Real.pi_pos], le_rfl⟩

private lemma ae_eq_of_ae_le_of_identDistrib_ereal [IsFiniteMeasure P] {Y Z : Ω → EReal}
    (hYZ : Y ≤ᵐ[P] Z) (hid : IdentDistrib Y Z P P) :
    Y =ᵐ[P] Z := by
  have hid_arc := hid.comp measurable_erealArctan
  have hintY : Integrable (fun ω ↦ erealArctan (Y ω)) P :=
    Integrable.of_bound
      (measurable_erealArctan.comp_aemeasurable hid.aemeasurable_fst).aestronglyMeasurable
      (Real.pi / 2) (Eventually.of_forall fun ω ↦ norm_erealArctan_le (Y ω))
  have hintZ : Integrable (fun ω ↦ erealArctan (Z ω)) P := hid_arc.integrable_iff.mp hintY
  have hnn : 0 ≤ᵐ[P] fun ω ↦ erealArctan (Z ω) - erealArctan (Y ω) :=
    hYZ.mono fun _ hle ↦ sub_nonneg.mpr (erealArctan_strictMono.monotone hle)
  have hdiff_zero : ∫ ω, (erealArctan (Z ω) - erealArctan (Y ω)) ∂P = 0 := by
    rw [integral_sub hintZ hintY]
    have heq : ∫ ω, erealArctan (Y ω) ∂P = ∫ ω, erealArctan (Z ω) ∂P := hid_arc.integral_eq
    linarith
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hnn (hintZ.sub hintY)).mp hdiff_zero]
    with _ hω
  exact erealArctan_strictMono.injective (sub_eq_zero.mp hω).symm

private def rowLiminfFun (u : ℕ → ℝ) : EReal :=
  liminf (fun k : ℕ ↦ ((u k / ((k + 1 : ℕ) : ℝ) : ℝ) : EReal)) atTop

private lemma measurable_rowLiminfFun : Measurable rowLiminfFun :=
  Measurable.liminf fun k ↦ by
    have hk : Measurable (fun u : ℕ → ℝ ↦ u k) := measurable_pi_apply k
    exact (hk.div_const ((k + 1 : ℕ) : ℝ)).coe_real_ereal

private def liggettRowLow (X : ℕ → ℕ → Ω → ℝ) (m : ℕ) : Ω → EReal :=
  rowLiminfFun ∘ fun ω k ↦ X m (m + (k + 1)) ω

omit [MeasurableSpace Ω] in
private lemma liggettRowLow_zero_eq (X : ℕ → ℕ → Ω → ℝ) (ω : Ω) :
    liggettRowLow X 0 ω = liminf (fun n : ℕ ↦ ((X 0 n ω / (n : ℝ) : ℝ) : EReal)) atTop := by
  simpa only [liggettRowLow, Function.comp_apply, rowLiminfFun, Nat.zero_add] using
    liminf_nat_add (fun n : ℕ ↦ ((X 0 n ω / (n : ℝ) : ℝ) : EReal)) 1

private lemma ae_liggettRowLow_eq_zero [IsProbabilityMeasure P]
    (hX : IsLiggettSubadditiveArray X P) (m : ℕ) :
    liggettRowLow X m =ᵐ[P] liggettRowLow X 0 := by
  rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm_pos
  · exact EventuallyEq.rfl
  have hm_row : Measurable (fun ω (k : ℕ) ↦ X m (m + (k + 1)) ω) :=
    Measurable.of_eval fun k ↦ hX.measurable (by omega)
  have h0_row : Measurable (fun ω (k : ℕ) ↦ X 0 (k + 1) ω) :=
    Measurable.of_eval fun k ↦ hX.measurable (by omega)
  have hid_row : IdentDistrib (fun ω (k : ℕ) ↦ X m (m + (k + 1)) ω)
      (fun ω (k : ℕ) ↦ X 0 (k + 1) ω) P P :=
    ⟨hm_row.aemeasurable, h0_row.aemeasurable, hX.map_row_eq m⟩
  have hid_low : IdentDistrib (liggettRowLow X m) (liggettRowLow X 0) P P := by
    have hcomp := hid_row.comp measurable_rowLiminfFun
    have h0_eq : (rowLiminfFun ∘ fun ω (k : ℕ) ↦ X 0 (k + 1) ω) = liggettRowLow X 0 := by
      ext ω; simp [liggettRowLow]
    rwa [h0_eq] at hcomp
  refine (ae_eq_of_ae_le_of_identDistrib_ereal ?_ hid_low.symm).symm
  filter_upwards [ae_all_iff.mpr fun k ↦ hX.ae_subadditive hm_pos (n := m + (k + 1)) (by omega)]
    with ω hω
  rw [liggettRowLow_zero_eq]
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨c, c', hc'm, hc'c, hc0⟩ : ∃ c c' : ℝ,
      liggettRowLow X m ω < (c' : EReal) ∧ c' < c ∧
        (c : EReal) < liminf (fun n : ℕ ↦ ((X 0 n ω / (n : ℝ) : ℝ) : EReal)) atTop := by
    rcases eq_top_or_lt_top (liminf (fun n : ℕ ↦ ((X 0 n ω / (n : ℝ) : ℝ) : EReal)) atTop) with
      htop | hlt_top
    · rw [htop] at hlt ⊢
      rcases eq_or_ne (liggettRowLow X m ω) ⊥ with hb | hnb
      · rw [hb]; exact ⟨1, 0, EReal.bot_lt_coe 0, zero_lt_one, EReal.coe_lt_top 1⟩
      · lift (liggettRowLow X m ω) to ℝ using ⟨hlt.ne, hnb⟩ with a
        exact ⟨a + 2, a + 1, EReal.coe_lt_coe_iff.mpr (by linarith), by linarith,
          EReal.coe_lt_top _⟩
    · rcases eq_or_ne (liggettRowLow X m ω) ⊥ with hb | hnb
      · let b : ℝ := (liminf (fun n : ℕ ↦ ((X 0 n ω / (n : ℝ) : ℝ) : EReal)) atTop).toReal
        have hb0 := EReal.coe_toReal hlt_top.ne (ne_bot_of_gt hlt)
        rw [hb, ← hb0]
        exact ⟨b - 1, b - 2, EReal.bot_lt_coe _, by linarith,
          EReal.coe_lt_coe_iff.mpr (by linarith)⟩
      · let a : ℝ := (liggettRowLow X m ω).toReal
        let b : ℝ := (liminf (fun n : ℕ ↦ ((X 0 n ω / (n : ℝ) : ℝ) : EReal)) atTop).toReal
        have ha : (a : EReal) = liggettRowLow X m ω := EReal.coe_toReal (hlt.trans hlt_top).ne hnb
        have hb : (b : EReal) = _ := EReal.coe_toReal hlt_top.ne (ne_bot_of_gt hlt)
        have hab : a < b := EReal.coe_lt_coe_iff.mp (ha.symm ▸ hb.symm ▸ hlt)
        exact ⟨(a + 2 * b) / 3, (2 * a + b) / 3,
          ha ▸ EReal.coe_lt_coe_iff.mpr (by linarith), by linarith,
          hb ▸ EReal.coe_lt_coe_iff.mpr (by linarith)⟩
  have hfreq_m : ∃ᶠ k : ℕ in atTop, X m (m + (k + 1)) ω / ((k + 1 : ℕ) : ℝ) < c' := by
    simpa only [liggettRowLow, Function.comp_apply, rowLiminfFun, EReal.coe_lt_coe_iff] using
      Filter.frequently_lt_of_liminf_lt (h := hc'm)
  have hshift_tendsto : Tendsto
      (fun k : ℕ ↦ (X 0 m ω + ((k + 1 : ℕ) : ℝ) * c') / ((m + (k + 1) : ℕ) : ℝ))
      atTop (𝓝 c') := by
    have h1 : Tendsto (fun x : ℝ ↦ (X 0 m ω / x + c') / ((m : ℝ) / x + 1))
        atTop (𝓝 ((0 + c') / (0 + 1))) :=
      ((tendsto_const_nhds.div_atTop tendsto_id).add tendsto_const_nhds).div
        ((tendsto_const_nhds.div_atTop tendsto_id).add tendsto_const_nhds) (by norm_num)
    rw [zero_add, zero_add, div_one] at h1
    refine ((h1.comp tendsto_natCast_atTop_atTop).comp (tendsto_add_atTop_nat 1)).congr' ?_
    filter_upwards [eventually_ge_atTop 0] with k _
    have hk0 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    simp only [Function.comp_apply, Nat.cast_add]; field_simp [hk0]
  have hfreq_0 : ∃ᶠ k : ℕ in atTop,
      ((X 0 (m + (k + 1)) ω / ((m + (k + 1) : ℕ) : ℝ) : ℝ) : EReal) ≤ (c : EReal) := by
    refine (hfreq_m.and_eventually (hshift_tendsto.eventually (gt_mem_nhds hc'c))).mono
      fun k ⟨hk1, hk2⟩ ↦ EReal.coe_le_coe_iff.mpr ?_
    have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hmk_pos : (0 : ℝ) < ((m + (k + 1) : ℕ) : ℝ) := by positivity
    have hmul : X m (m + (k + 1)) ω < ((k + 1 : ℕ) : ℝ) * c' := by
      rwa [div_lt_iff₀ hk_pos, mul_comm] at hk1
    exact (div_le_div_of_nonneg_right (by linarith [hω k]) hmk_pos.le).trans hk2.le
  have hle_liminf : liminf (fun n : ℕ ↦ ((X 0 n ω / (n : ℝ) : ℝ) : EReal)) atTop ≤ (c : EReal) := by
    rw [← liminf_nat_add (fun n : ℕ ↦ ((X 0 n ω / (n : ℝ) : ℝ) : EReal)) (m + 1)]
    exact Filter.liminf_le_of_frequently_le
      (hfreq_0.mono fun k hk ↦ by simpa only [show k + (m + 1) = m + (k + 1) by omega] using hk)
  exact not_le_of_gt hc0 hle_liminf

private def rowTruncFun (C : ℝ) (M : ℕ) (u : ℕ → ℝ) : ℝ :=
  (min (max (rowLiminfFun u) ((-(M : ℝ) : ℝ) : EReal)) (max C (-(M : ℝ)) : ℝ)).toReal

private lemma measurable_rowTruncFun (C : ℝ) (M : ℕ) : Measurable (rowTruncFun C M) :=
  measurable_ereal_toReal.comp
    ((measurable_rowLiminfFun.max measurable_const).min measurable_const)

private lemma coe_rowTruncFun (C : ℝ) (M : ℕ) (u : ℕ → ℝ) :
    ((rowTruncFun C M u : ℝ) : EReal) =
      min (max (rowLiminfFun u) ((-(M : ℝ) : ℝ) : EReal)) ((max C (-(M : ℝ)) : ℝ) : EReal) := by
  have hlo : ((-(M : ℝ) : ℝ) : EReal) ≤
      min (max (rowLiminfFun u) ((-(M : ℝ) : ℝ) : EReal)) ((max C (-(M : ℝ)) : ℝ) : EReal) :=
    le_min (le_max_right _ _) (EReal.coe_le_coe_iff.mpr (le_max_right _ _))
  have hhi : min (max (rowLiminfFun u) ((-(M : ℝ) : ℝ) : EReal))
      ((max C (-(M : ℝ)) : ℝ) : EReal) ≤ ((max C (-(M : ℝ)) : ℝ) : EReal) := min_le_right _ _
  exact EReal.coe_toReal (hhi.trans_lt (EReal.coe_lt_top _)).ne
    ((EReal.bot_lt_coe _).trans_le hlo).ne'

private lemma rowTruncFun_bounds (C : ℝ) (M : ℕ) (u : ℕ → ℝ) :
    -(M : ℝ) ≤ rowTruncFun C M u ∧ rowTruncFun C M u ≤ max C (-(M : ℝ)) := by
  refine ⟨?_, ?_⟩ <;> rw [← EReal.coe_le_coe_iff, coe_rowTruncFun]
  · exact le_min (le_max_right _ _) (EReal.coe_le_coe_iff.mpr (le_max_right _ _))
  · exact min_le_right _ _

private def rowBadPenaltyFun (C : ℝ) (M : ℕ) (ε : ℝ) (K : ℕ) (u : ℕ → ℝ) : ℝ :=
  if ∀ k ∈ Finset.range K, (((k + 1 : ℕ) : ℝ) * (rowTruncFun C M u + ε)) < u k then
    max (u 0) 0 + (M : ℝ)
  else 0

private lemma measurable_rowBadPenaltyFun (C : ℝ) (M : ℕ) (ε : ℝ) (K : ℕ) :
    Measurable (rowBadPenaltyFun C M ε K) := by
  have hset : MeasurableSet
      {u : ℕ → ℝ | ∀ k ∈ Finset.range K, (((k + 1 : ℕ) : ℝ) * (rowTruncFun C M u + ε)) < u k} := by
    rw [show {u : ℕ → ℝ |
          ∀ k ∈ Finset.range K, (((k + 1 : ℕ) : ℝ) * (rowTruncFun C M u + ε)) < u k} =
        ⋂ k ∈ (Finset.range K : Set ℕ),
          {u : ℕ → ℝ | (((k + 1 : ℕ) : ℝ) * (rowTruncFun C M u + ε)) < u k} by ext u; simp]
    refine MeasurableSet.biInter (Finset.countable_toSet (Finset.range K)) fun k _ ↦ ?_
    have hk : Measurable (fun u : ℕ → ℝ ↦ u k) := measurable_pi_apply k
    exact measurableSet_lt (((measurable_rowTruncFun C M).add_const ε).const_mul _) hk
  have hu0 : Measurable (fun u : ℕ → ℝ ↦ u 0) := measurable_pi_apply 0
  exact Measurable.ite hset ((hu0.max measurable_const).add measurable_const) measurable_const

private lemma rowBadPenaltyFun_nonneg (C : ℝ) (M : ℕ) (ε : ℝ) (K : ℕ) (u : ℕ → ℝ) :
    0 ≤ rowBadPenaltyFun C M ε K u := by
  dsimp only [rowBadPenaltyFun]; split_ifs
  · exact add_nonneg (le_max_right _ _) (Nat.cast_nonneg M)
  · exact le_rfl

private lemma rowBadPenaltyFun_le (C : ℝ) (M : ℕ) (ε : ℝ) (K : ℕ) (u : ℕ → ℝ) :
    rowBadPenaltyFun C M ε K u ≤ max (u 0) 0 + (M : ℝ) := by
  dsimp only [rowBadPenaltyFun]; split_ifs
  · exact le_rfl
  · exact add_nonneg (le_max_right _ _) (Nat.cast_nonneg M)

omit [MeasurableSpace Ω] in
private lemma levental_greedy_tiling {C : ℝ} {M : ℕ} {ε : ℝ} (_hε : 0 < ε) {K : ℕ} (_hK : 1 ≤ K)
    {ω : Ω}
    (hsub : ∀ {m n : ℕ}, 0 < m → m < n → X 0 n ω ≤ X 0 m ω + X m n ω)
    (hφ_eq : ∀ m : ℕ,
      rowTruncFun C M (fun k ↦ X m (m + (k + 1)) ω) =
        rowTruncFun C M (fun k ↦ X 0 (k + 1) ω))
    {N : ℕ} (hN : 1 ≤ N) :
    X 0 N ω ≤
      (N : ℝ) * (rowTruncFun C M (fun k ↦ X 0 (k + 1) ω) + ε) +
        (∑ m ∈ Finset.range N,
          rowBadPenaltyFun C M ε K (fun k ↦ X m (m + (k + 1)) ω)) +
        ∑ s ∈ Finset.Ico (N - min N K) N, (max (X s (s + 1) ω) 0 + (M : ℝ)) := by
  let φ : ℝ := rowTruncFun C M (fun k ↦ X 0 (k + 1) ω)
  have hφ_lo : -(M : ℝ) ≤ φ := (rowTruncFun_bounds C M (fun k ↦ X 0 (k + 1) ω)).1
  let Z : ℕ → ℝ := fun t ↦ if t = 0 then 0 else X 0 t ω
  have hZ_step : ∀ {t k : ℕ}, 0 < k → Z (t + k) ≤ Z t + X t (t + k) ω := fun {t k} hk ↦ by
    rcases eq_or_lt_of_le (Nat.zero_le t) with rfl | ht
    · simp [Z, Nat.ne_of_gt hk]
    · simp only [Z, Nat.ne_of_gt ht, Nat.ne_of_gt (Nat.add_pos_left ht k), ↓reduceIte]
      exact hsub ht (Nat.lt_add_of_pos_right hk)
  have hpen_nn : ∀ m : ℕ, 0 ≤ rowBadPenaltyFun C M ε K (fun k ↦ X m (m + (k + 1)) ω) :=
    fun _ ↦ rowBadPenaltyFun_nonneg C M ε K _
  have htail : ∀ d : ℕ, d ≤ N →
      Z N ≤ Z (N - d) + (d : ℝ) * (φ + ε) +
        (∑ m ∈ Finset.Ico (N - d) N,
          rowBadPenaltyFun C M ε K (fun k ↦ X m (m + (k + 1)) ω)) +
        ∑ s ∈ Finset.Ico (max (N - d) (N - min N K)) N, (max (X s (s + 1) ω) 0 + (M : ℝ)) := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro hdN
      rcases eq_or_lt_of_le (Nat.zero_le d) with rfl | hd_pos
      · simp
      by_cases hdK : d ≤ K
      · have hih := ih (d - 1) (by omega) (by omega)
        rw [max_eq_left (Nat.sub_le_sub_left (le_min hdN hdK) N)]
        rw [max_eq_left (Nat.sub_le_sub_left (by omega) N)] at hih
        have hstep1 : Z (N - (d - 1)) ≤ Z (N - d) + X (N - d) (N - d + 1) ω := by
          rw [show N - (d - 1) = N - d + 1 by omega]; exact hZ_step Nat.one_pos
        have hpen_mono := Finset.sum_le_sum_of_subset_of_nonneg
          (s := Finset.Ico (N - (d - 1)) N) (t := Finset.Ico (N - d) N)
          (f := fun m ↦ rowBadPenaltyFun C M ε K (fun k ↦ X m (m + (k + 1)) ω))
          (Finset.Ico_subset_Ico_left (by omega)) fun m _ _ ↦ hpen_nn m
        have hterm_split :
            ∑ s ∈ Finset.Ico (N - d) N, (max (X s (s + 1) ω) 0 + (M : ℝ)) =
              (max (X (N - d) (N - d + 1) ω) 0 + (M : ℝ)) +
                ∑ s ∈ Finset.Ico (N - (d - 1)) N, (max (X s (s + 1) ω) 0 + (M : ℝ)) := by
          rw [show N - (d - 1) = N - d + 1 by omega]
          exact Finset.sum_eq_sum_Ico_succ_bot (by omega) _
        have hcast : ((d - 1 : ℕ) : ℝ) + 1 = (d : ℝ) := by
          exact_mod_cast Nat.sub_add_cancel hd_pos
        rw [hterm_split, ← hcast, add_mul, one_mul]
        linarith [le_max_left (X (N - d) (N - d + 1) ω) 0]
      · rw [not_le] at hdK
        have hminK : min N K = K := min_eq_right (by omega)
        rw [max_eq_right (by rw [hminK]; omega)]
        let t : ℕ := N - d
        by_cases hbad :
            ∀ k ∈ Finset.range K,
              (((k + 1 : ℕ) : ℝ) *
                (rowTruncFun C M (fun i ↦ X t (t + (i + 1)) ω) + ε)) < X t (t + (k + 1)) ω
        · have hpen_t : rowBadPenaltyFun C M ε K (fun i ↦ X t (t + (i + 1)) ω) =
              max (X t (t + 1) ω) 0 + (M : ℝ) := by
            dsimp only [rowBadPenaltyFun]; rw [ite_eq_left hbad]
          have hih := ih (d - 1) (by omega) (by omega)
          rw [max_eq_right (by rw [hminK]; omega)] at hih
          have hstep1 : Z (N - (d - 1)) ≤ Z t + X t (t + 1) ω := by
            rw [show N - (d - 1) = t + 1 by omega]; exact hZ_step Nat.one_pos
          have hpen_split :
              ∑ m ∈ Finset.Ico t N,
                  rowBadPenaltyFun C M ε K (fun k ↦ X m (m + (k + 1)) ω) =
                rowBadPenaltyFun C M ε K (fun k ↦ X t (t + (k + 1)) ω) +
                  ∑ m ∈ Finset.Ico (N - (d - 1)) N,
                    rowBadPenaltyFun C M ε K (fun k ↦ X m (m + (k + 1)) ω) := by
            rw [show N - (d - 1) = t + 1 by omega]
            exact Finset.sum_eq_sum_Ico_succ_bot (by omega) _
          have hcast : ((d - 1 : ℕ) : ℝ) + 1 = (d : ℝ) := by
            exact_mod_cast Nat.sub_add_cancel hd_pos
          change Z N ≤ Z t + (d : ℝ) * (φ + ε) +
            (∑ m ∈ Finset.Ico t N, rowBadPenaltyFun C M ε K (fun k ↦ X m (m + (k + 1)) ω)) + _
          rw [hpen_split, ← hcast, add_mul, one_mul]
          linarith [hpen_t, le_max_left (X t (t + 1) ω) 0]
        · push Not at hbad
          obtain ⟨k, hk_mem, hk_le⟩ := hbad
          rw [Finset.mem_range] at hk_mem
          rw [hφ_eq t] at hk_le
          let τ : ℕ := k + 1
          have hih := ih (d - τ) (by omega) (by omega)
          have hterm_mono := Finset.sum_le_sum_of_subset_of_nonneg
            (s := Finset.Ico (max (N - (d - τ)) (N - min N K)) N)
            (t := Finset.Ico (N - min N K) N)
            (f := fun s ↦ max (X s (s + 1) ω) 0 + (M : ℝ))
            (Finset.Ico_subset_Ico_left (le_max_right _ _))
            fun _ _ _ ↦ add_nonneg (le_max_right _ _) (Nat.cast_nonneg M)
          have hstep_τ : Z (N - (d - τ)) ≤ Z t + X t (t + τ) ω := by
            rw [show N - (d - τ) = t + τ by omega]; exact hZ_step (by omega)
          have hpen_mono := Finset.sum_le_sum_of_subset_of_nonneg
            (s := Finset.Ico (N - (d - τ)) N) (t := Finset.Ico t N)
            (f := fun m ↦ rowBadPenaltyFun C M ε K (fun i ↦ X m (m + (i + 1)) ω))
            (Finset.Ico_subset_Ico_left (by omega)) fun m _ _ ↦ hpen_nn m
          have hcast : ((d - τ : ℕ) : ℝ) + (τ : ℝ) = (d : ℝ) := by
            exact_mod_cast Nat.sub_add_cancel (by omega : τ ≤ d)
          change X t (t + τ) ω ≤ (τ : ℝ) * (φ + ε) at hk_le
          change Z N ≤ Z t + (d : ℝ) * (φ + ε) +
            (∑ m ∈ Finset.Ico t N, rowBadPenaltyFun C M ε K (fun i ↦ X m (m + (i + 1)) ω)) + _
          rw [← hcast, add_mul]
          linarith
  have hmain := htail N le_rfl
  rw [show Z N = X 0 N ω by simp [Z, Nat.ne_of_gt hN], show Z (N - N) = 0 by simp [Z],
    Nat.sub_self, zero_add, Nat.Ico_zero_eq_range, max_eq_right (Nat.zero_le _)] at hmain
  exact hmain

/-- Comparison between extended expectation and Bochner integral under an almost-everywhere
integrable upper bound. -/
lemma liggettExtendedExpectation_le_integral_of_ae_le {f R : Ω → ℝ}
    (hf_meas : Measurable f) (hf_pos : Integrable (fun ω ↦ max (f ω) 0) P)
    (hR_int : Integrable R P) (hle : ∀ᵐ ω ∂P, f ω ≤ R ω) :
    liggettExtendedExpectation f P ≤ ((∫ ω, R ω ∂P : ℝ) : EReal) := by
  have _ := hf_meas
  rw [liggettExtendedExpectation_eq_extendedExpectation hf_pos,
    ← extendedExpectation_of_integrable hR_int]
  exact extendedExpectation_mono_ae hle

private lemma liggettTimeConstant_le_integral_rowTrunc [IsProbabilityMeasure P]
    (hX : IsLiggettSubadditiveArray X P) (M : ℕ) :
    liggettTimeConstant X P ≤
      ((∫ ω, rowTruncFun (∫ ω', max (X 0 1 ω') 0 ∂P) M (fun k ↦ X 0 (k + 1) ω) ∂P : ℝ) :
        EReal) := by
  let C : ℝ := ∫ ω', max (X 0 1 ω') 0 ∂P
  have hC_nn : 0 ≤ C := integral_nonneg fun _ ↦ le_max_right _ _
  have h0_row : Measurable (fun ω (k : ℕ) ↦ X 0 (k + 1) ω) :=
    Measurable.of_eval fun k ↦ hX.measurable (by omega)
  have hm_row : ∀ m : ℕ, Measurable (fun ω (k : ℕ) ↦ X m (m + (k + 1)) ω) :=
    fun m ↦ Measurable.of_eval fun k ↦ hX.measurable (by omega)
  let φ0 : Ω → ℝ := rowTruncFun C M ∘ fun ω k ↦ X 0 (k + 1) ω
  have hφ0_int : Integrable φ0 P :=
    Integrable.of_bound ((measurable_rowTruncFun C M).comp h0_row).aestronglyMeasurable
      (max |-(M : ℝ)| |max C (-(M : ℝ))|) (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]
        have hb := rowTruncFun_bounds C M (fun k ↦ X 0 (k + 1) ω)
        exact abs_le_max_abs_abs hb.1 hb.2)
  have hae_sub_all : ∀ᵐ ω ∂P, ∀ m n : ℕ, 0 < m → m < n → X 0 n ω ≤ X 0 m ω + X m n ω :=
    ae_all_iff.mpr fun m ↦ ae_all_iff.mpr fun n ↦
      if hmn : 0 < m ∧ m < n then (hX.ae_subadditive hmn.1 hmn.2).mono fun _ h _ _ ↦ h
      else Eventually.of_forall fun _ hm hn ↦ (hmn ⟨hm, hn⟩).elim
  have hae_low_all : ∀ᵐ ω ∂P, ∀ m : ℕ, liggettRowLow X m ω = liggettRowLow X 0 ω :=
    ae_all_iff.mpr fun m ↦ ae_liggettRowLow_eq_zero hX m
  have hae_up : ∀ᵐ ω ∂P, liggettRowLow X 0 ω ≤ (C : EReal) := by
    filter_upwards [hX.ae_limsup_div_le_liggettTimeConstant] with ω hω
    rw [liggettRowLow_zero_eq]
    exact le_trans Filter.liminf_le_limsup
      (hω.trans (liggettTimeConstant_le_integral_posPart_one X P))
  suffices hforall_eps : ∀ {ε : ℝ}, 0 < ε →
      liggettTimeConstant X P ≤ ((∫ ω, φ0 ω ∂P + ε : ℝ) : EReal) by
    by_cases hbot : liggettTimeConstant X P = ⊥
    · rw [hbot]; exact bot_le
    · lift (liggettTimeConstant X P) to ℝ using ⟨liggettTimeConstant_ne_top X P, hbot⟩ with γ hγ
      exact EReal.coe_le_coe_iff.mpr (le_of_forall_pos_le_add fun ε hε ↦
        EReal.coe_le_coe_iff.mp (hγ ▸ hforall_eps hε))
  intro ε hε
  let W : ℕ → ℕ → Ω → ℝ := fun K m ↦
    rowBadPenaltyFun C M ε (K + 1) ∘ fun ω k ↦ X m (m + (k + 1)) ω
  have hW_int_eq : ∀ (K m : ℕ),
      Integrable (W K m) P ∧ ∫ ω, W K m ω ∂P = ∫ ω, W K 0 ω ∂P := fun K m ↦ by
    have hdom0 : Integrable (fun ω ↦ max (X 0 1 ω) 0 + (M : ℝ)) P :=
      hX.integrable_posPart_one.add (integrable_const _)
    have hW0_eq : (rowBadPenaltyFun C M ε (K + 1) ∘ fun ω (k : ℕ) ↦ X 0 (k + 1) ω) = W K 0 := by
      ext ω; simp [W]
    have hW0_int : Integrable (W K 0) P := by
      rw [← hW0_eq]
      exact Integrable.mono' hdom0
        ((measurable_rowBadPenaltyFun C M ε (K + 1)).comp h0_row).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ by
          dsimp only [Function.comp_apply]
          rw [Real.norm_eq_abs, abs_of_nonneg (rowBadPenaltyFun_nonneg _ _ _ _ _)]
          exact rowBadPenaltyFun_le C M ε (K + 1) (fun k ↦ X 0 (k + 1) ω))
    have hid_row : IdentDistrib (fun ω (k : ℕ) ↦ X m (m + (k + 1)) ω)
        (fun ω (k : ℕ) ↦ X 0 (k + 1) ω) P P :=
      ⟨(hm_row m).aemeasurable, h0_row.aemeasurable, hX.map_row_eq m⟩
    have hid_W : IdentDistrib (W K m) (W K 0) P P := by
      have hc := hid_row.comp (measurable_rowBadPenaltyFun C M ε (K + 1))
      rwa [hW0_eq] at hc
    exact ⟨hid_W.integrable_iff.mpr hW0_int, hid_W.integral_eq⟩
  have hW_tendsto_zero : Tendsto (fun K : ℕ ↦ ∫ ω, W K 0 ω ∂P) atTop (𝓝 0) := by
    have hpt : ∀ᵐ ω ∂P, Tendsto (fun K : ℕ ↦ W K 0 ω) atTop (𝓝 0) := by
      filter_upwards [hae_up] with ω hω_up
      have hlow_le : rowLiminfFun (fun k ↦ X 0 (k + 1) ω) ≤ (φ0 ω : EReal) := by
        dsimp only [φ0, Function.comp_apply]
        rw [coe_rowTruncFun]
        refine le_min (le_max_left _ _) ?_
        have hCM : (C : EReal) ≤ ((max C (-(M : ℝ)) : ℝ) : EReal) :=
          EReal.coe_le_coe_iff.mpr (le_max_left _ _)
        have hup' : rowLiminfFun (fun k ↦ X 0 (k + 1) ω) ≤ (C : EReal) := by
          simpa only [liggettRowLow, Function.comp_apply, Nat.zero_add] using hω_up
        exact hup'.trans hCM
      have hlt_eps : rowLiminfFun (fun k ↦ X 0 (k + 1) ω) < ((φ0 ω + ε : ℝ) : EReal) :=
        hlow_le.trans_lt (EReal.coe_lt_coe_iff.mpr (by linarith))
      obtain ⟨k₀, hk₀⟩ := (Filter.frequently_lt_of_liminf_lt (h := hlt_eps)).exists
      rw [EReal.coe_lt_coe_iff, div_lt_iff₀ (by positivity : (0 : ℝ) < ((k₀ + 1 : ℕ) : ℝ)),
        mul_comm] at hk₀
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop k₀] with K hK
      dsimp only [W, Function.comp_apply, rowBadPenaltyFun]
      simp only [Nat.zero_add]
      rw [eq_comm, ite_eq_right_iff]
      intro hall
      exact (not_lt_of_ge hk₀.le (hall k₀ (Finset.mem_range.mpr (by omega)))).elim
    simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
      (fun ω ↦ max (X 0 1 ω) 0 + (M : ℝ))
      (fun K ↦ (hW_int_eq K 0).1.aestronglyMeasurable)
      (hX.integrable_posPart_one.add (integrable_const _))
      (fun K ↦ Eventually.of_forall fun ω ↦ by
        dsimp only [W, Function.comp_apply]
        rw [Real.norm_eq_abs, abs_of_nonneg (rowBadPenaltyFun_nonneg _ _ _ _ _)]
        simpa only [Nat.zero_add] using rowBadPenaltyFun_le C M ε (K + 1) _)
      hpt
  suffices hforall_K : ∀ K : ℕ,
      liggettTimeConstant X P ≤ ((∫ ω, φ0 ω ∂P + ε + ∫ ω, W K 0 ω ∂P : ℝ) : EReal) by
    by_cases hbot : liggettTimeConstant X P = ⊥
    · rw [hbot]; exact bot_le
    · lift (liggettTimeConstant X P) to ℝ using ⟨liggettTimeConstant_ne_top X P, hbot⟩ with γ hγ
      have hlim_rhs : Tendsto (fun K : ℕ ↦ (∫ ω, φ0 ω ∂P + ε) + ∫ ω, W K 0 ω ∂P) atTop
          (𝓝 (∫ ω, φ0 ω ∂P + ε)) := by
        simpa only [add_zero] using tendsto_const_nhds.add hW_tendsto_zero
      exact EReal.coe_le_coe_iff.mpr (ge_of_tendsto hlim_rhs (Eventually.of_forall fun K ↦
        EReal.coe_le_coe_iff.mp (hγ ▸ hforall_K K)))
  intro K
  suffices hforall_N : ∀ n : ℕ,
      liggettTimeConstant X P ≤
        (((∫ ω, φ0 ω ∂P + ε + ∫ ω, W K 0 ω ∂P) +
          (((K + 1 : ℕ) : ℝ) * (C + (M : ℝ))) / ((n + 1 : ℕ) : ℝ) : ℝ) : EReal) by
    by_cases hbot : liggettTimeConstant X P = ⊥
    · rw [hbot]; exact bot_le
    · lift (liggettTimeConstant X P) to ℝ using ⟨liggettTimeConstant_ne_top X P, hbot⟩ with γ hγ
      have htail_zero : Tendsto
          (fun n : ℕ ↦ (((K + 1 : ℕ) : ℝ) * (C + (M : ℝ))) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
        (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).comp (tendsto_add_atTop_nat 1)
      have hlim_N : Tendsto
          (fun n : ℕ ↦ (∫ ω, φ0 ω ∂P + ε + ∫ ω, W K 0 ω ∂P) +
            (((K + 1 : ℕ) : ℝ) * (C + (M : ℝ))) / ((n + 1 : ℕ) : ℝ))
          atTop (𝓝 (∫ ω, φ0 ω ∂P + ε + ∫ ω, W K 0 ω ∂P)) := by
        simpa only [add_zero] using tendsto_const_nhds.add htail_zero
      exact EReal.coe_le_coe_iff.mpr (ge_of_tendsto hlim_N (Eventually.of_forall fun n ↦
        EReal.coe_le_coe_iff.mp (hγ ▸ hforall_N n)))
  intro n
  let N : ℕ := n + 1
  have hN : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hN_ereal_pos : (0 : EReal) < (N : EReal) := by
    rw [← EReal.coe_natCast, EReal.coe_pos]; exact hN_pos
  have hle_N : liggettTimeConstant X P ≤ liggettExtendedExpectation (X 0 N) P / (N : EReal) :=
    iInf_le (fun m : ℕ ↦ liggettExtendedExpectation (X 0 (m + 1)) P / ((m + 1 : ℕ) : EReal)) n
  let R : Ω → ℝ := fun ω ↦
    (N : ℝ) * (φ0 ω + ε) + (∑ m ∈ Finset.range N, W K m ω) +
      ∑ s ∈ Finset.Ico (N - min N (K + 1)) N, (max (X s (s + 1) ω) 0 + (M : ℝ))
  have hint1 : Integrable (fun ω ↦ (N : ℝ) * (φ0 ω + ε)) P :=
    (hφ0_int.add (integrable_const ε)).const_mul (N : ℝ)
  have hint2 : Integrable (fun ω ↦ ∑ m ∈ Finset.range N, W K m ω) P :=
    integrable_finsetSum (Finset.range N) fun m _ ↦ (hW_int_eq K m).1
  have hint3 : Integrable
      (fun ω ↦ ∑ s ∈ Finset.Ico (N - min N (K + 1)) N, (max (X s (s + 1) ω) 0 + (M : ℝ))) P :=
    integrable_finsetSum (Finset.Ico (N - min N (K + 1)) N) fun s _ ↦
      (integrable_posPart_unit hX s).1.add (integrable_const (M : ℝ))
  have hae_XR : ∀ᵐ ω ∂P, X 0 N ω ≤ R ω := by
    filter_upwards [hae_sub_all, hae_low_all] with ω hsub hlow
    have hφ_eq : ∀ m : ℕ,
        rowTruncFun C M (fun k ↦ X m (m + (k + 1)) ω) =
          rowTruncFun C M (fun k ↦ X 0 (k + 1) ω) := fun m ↦ by
      rw [← EReal.coe_eq_coe_iff, coe_rowTruncFun, coe_rowTruncFun]
      simpa only [liggettRowLow, Function.comp_apply, Nat.zero_add] using
        congrArg (fun z : EReal ↦
          min (max z ((-(M : ℝ) : ℝ) : EReal)) ((max C (-(M : ℝ)) : ℝ) : EReal)) (hlow m)
    exact levental_greedy_tiling hε (by omega : 1 ≤ K + 1)
      (fun {a b} ha hab ↦ hsub a b ha hab) hφ_eq hN
  have hER_le : liggettExtendedExpectation (X 0 N) P ≤ ((∫ ω, R ω ∂P : ℝ) : EReal) :=
    liggettExtendedExpectation_le_integral_of_ae_le
      (hX.measurable (by omega)) (hX.integrable_posPart_zero hN) ((hint1.add hint2).add hint3)
      hae_XR
  have hint_R_le :
      (∫ ω, R ω ∂P) / (N : ℝ) ≤
        (∫ ω, φ0 ω ∂P + ε + ∫ ω, W K 0 ω ∂P) +
          (((K + 1 : ℕ) : ℝ) * (C + (M : ℝ))) / (N : ℝ) := by
    have hI1 : ∫ ω, (N : ℝ) * (φ0 ω + ε) ∂P = (N : ℝ) * (∫ ω, φ0 ω ∂P + ε) := by
      rw [integral_const_mul, integral_add hφ0_int (integrable_const ε), integral_const,
        probReal_univ, one_smul]
    have hI2 : ∫ ω, (∑ m ∈ Finset.range N, W K m ω) ∂P = (N : ℝ) * ∫ ω, W K 0 ω ∂P := by
      rw [integral_finsetSum (Finset.range N) fun m _ ↦ (hW_int_eq K m).1]
      simp_rw [(hW_int_eq K _).2]; simp
    have hI3 : ∫ ω, (∑ s ∈ Finset.Ico (N - min N (K + 1)) N,
          (max (X s (s + 1) ω) 0 + (M : ℝ))) ∂P ≤ ((K + 1 : ℕ) : ℝ) * (C + (M : ℝ)) := by
      let f3 : ℕ → Ω → ℝ := fun s ω ↦ max (X s (s + 1) ω) 0 + (M : ℝ)
      have hsum_f3 : ∫ ω, (∑ s ∈ Finset.Ico (N - min N (K + 1)) N, f3 s ω) ∂P =
          ∑ s ∈ Finset.Ico (N - min N (K + 1)) N, ∫ ω, f3 s ω ∂P :=
        integral_finsetSum (Finset.Ico (N - min N (K + 1)) N) fun s _ ↦
          (integrable_posPart_unit hX s).1.add (integrable_const (M : ℝ))
      have hterm_s : ∀ s : ℕ, ∫ ω, f3 s ω ∂P = C + (M : ℝ) := fun s ↦ by
        dsimp only [f3]
        rw [integral_add (integrable_posPart_unit hX s).1 (integrable_const (M : ℝ)),
          (integrable_posPart_unit hX s).2, integral_const, probReal_univ, one_smul]
      change ∫ ω, (∑ s ∈ Finset.Ico (N - min N (K + 1)) N, f3 s ω) ∂P ≤
        ((K + 1 : ℕ) : ℝ) * (C + (M : ℝ))
      rw [hsum_f3]
      simp_rw [hterm_s, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega))
        (add_nonneg hC_nn (Nat.cast_nonneg M))
    have hIR : ∫ ω, R ω ∂P ≤
        (N : ℝ) * (∫ ω, φ0 ω ∂P + ε + ∫ ω, W K 0 ω ∂P) + ((K + 1 : ℕ) : ℝ) * (C + (M : ℝ)) := by
      have hsum12 : ∫ ω, ((N : ℝ) * (φ0 ω + ε) + ∑ m ∈ Finset.range N, W K m ω) ∂P =
          (N : ℝ) * (∫ ω, φ0 ω ∂P + ε) + (N : ℝ) * ∫ ω, W K 0 ω ∂P := by
        rw [integral_add hint1 hint2, hI1, hI2]
      have hsum123 : ∫ ω, R ω ∂P =
          (∫ ω, ((N : ℝ) * (φ0 ω + ε) + ∑ m ∈ Finset.range N, W K m ω) ∂P) +
            ∫ ω, (∑ s ∈ Finset.Ico (N - min N (K + 1)) N, (max (X s (s + 1) ω) 0 + (M : ℝ))) ∂P :=
        integral_add (hint1.add hint2) hint3
      rw [hsum123, hsum12]; linarith
    exact (div_le_div_of_nonneg_right hIR hN_pos.le).trans_eq
      (by rw [add_div, mul_div_cancel_left₀ _ hN_pos.ne'])
  calc
    liggettTimeConstant X P
        ≤ liggettExtendedExpectation (X 0 N) P / (N : EReal) := hle_N
    _ ≤ ((∫ ω, R ω ∂P : ℝ) : EReal) / (N : EReal) :=
          EReal.div_le_div_right_of_nonneg hN_ereal_pos.le hER_le
    _ = (((∫ ω, R ω ∂P) / (N : ℝ) : ℝ) : EReal) := by rw [← EReal.coe_natCast, ← EReal.coe_div]
    _ ≤ (((∫ ω, φ0 ω ∂P + ε + ∫ ω, W K 0 ω ∂P) +
          (((K + 1 : ℕ) : ℝ) * (C + (M : ℝ))) / ((n + 1 : ℕ) : ℝ) : ℝ) : EReal) :=
          EReal.coe_le_coe_iff.mpr hint_R_le

/-- **Liggett's Subadditive Ergodic Theorem (Extended $[-\infty, \infty)$-Valued Limit).**
Let `(Ω, P)` be a probability space and let `X : ℕ → ℕ → Ω → ℝ` be a Liggett subadditive array
under `P`. Then `(X 0 n ω / n : EReal)` converges `P`-almost surely as `n → ∞` to the deterministic
constant `liggettTimeConstant X P ∈ [-∞, ∞)`. -/
theorem IsLiggettSubadditiveArray.ae_tendsto_div_liggettTimeConstant [IsProbabilityMeasure P]
    (hX : IsLiggettSubadditiveArray X P) :
    ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ ↦ ((X 0 n ω / (n : ℝ) : ℝ) : EReal)) atTop
        (𝓝 (liggettTimeConstant X P)) := by
  by_cases hbot : liggettTimeConstant X P = ⊥
  · filter_upwards [hX.ae_limsup_div_le_liggettTimeConstant] with ω hsup
    rw [hbot] at hsup ⊢
    exact tendsto_of_liminf_eq_limsup
      (le_bot_iff.mp (le_trans Filter.liminf_le_limsup hsup)) (le_bot_iff.mp hsup)
  · let γ : ℝ := liggettRealConstant X P
    have hγ_coe : (γ : EReal) = liggettTimeConstant X P :=
      EReal.coe_toReal (liggettTimeConstant_ne_top X P) hbot
    let C : ℝ := ∫ ω', max (X 0 1 ω') 0 ∂P
    have hγ_le_C : γ ≤ C :=
      EReal.coe_le_coe_iff.mp (hγ_coe ▸ liggettTimeConstant_le_integral_posPart_one X P)
    let M₀ : ℕ := Nat.ceil (max (-γ) 0)
    have hM₀_ge : -γ ≤ (M₀ : ℝ) := (le_max_left (-γ) 0).trans (Nat.le_ceil _)
    have h0_row : Measurable (fun ω (k : ℕ) ↦ X 0 (k + 1) ω) :=
      Measurable.of_eval fun k ↦ hX.measurable (by omega)
    let U : ℕ → Ω → ℝ≥0∞ := fun k ω ↦
      ENNReal.ofReal (γ - rowTruncFun C (M₀ + k) (fun i ↦ X 0 (i + 1) ω))
    have hU_meas : ∀ k : ℕ, Measurable (U k) := fun k ↦
      (measurable_const.sub ((measurable_rowTruncFun C (M₀ + k)).comp h0_row)).ennreal_ofReal
    have hU_mono : Monotone U := fun k₁ k₂ hk ω ↦ by
      refine ENNReal.ofReal_le_ofReal (sub_le_sub_left ?_ γ)
      rw [← EReal.coe_le_coe_iff, coe_rowTruncFun, coe_rowTruncFun]
      have hneg_le : ((-(M₀ + k₂ : ℕ) : ℝ) : EReal) ≤ ((-(M₀ + k₁ : ℕ) : ℝ) : EReal) :=
        EReal.coe_le_coe_iff.mpr (by exact_mod_cast Int.neg_le_neg (Nat.cast_le.mpr (by omega)))
      have h1 : (-(M₀ + k₂ : ℕ) : ℝ) ≤ C := by
        push_cast; linarith [Nat.cast_nonneg (α := ℝ) k₂]
      have h2 : (-(M₀ + k₁ : ℕ) : ℝ) ≤ C := by
        push_cast; linarith [Nat.cast_nonneg (α := ℝ) k₁]
      rw [max_eq_left h1, max_eq_left h2]
      exact min_le_min_right _ (max_le_max_left _ hneg_le)
    have hU_lint_zero : ∀ k : ℕ, ∫⁻ ω, U k ω ∂P = 0 := fun k ↦ by
      have hle_γ := EReal.coe_le_coe_iff.mp
        (hγ_coe ▸ liggettTimeConstant_le_integral_rowTrunc hX (M₀ + k))
      let φk : Ω → ℝ := rowTruncFun C (M₀ + k) ∘ fun ω i ↦ X 0 (i + 1) ω
      have hφk_int : Integrable φk P :=
        Integrable.of_bound
          ((measurable_rowTruncFun C (M₀ + k)).comp h0_row).aestronglyMeasurable
          (max |(-(M₀ + k : ℕ) : ℝ)| |max C (-(M₀ + k : ℕ) : ℝ)|)
          (Eventually.of_forall fun ω ↦ by
            rw [Real.norm_eq_abs]
            have hb := rowTruncFun_bounds C (M₀ + k) (fun i ↦ X 0 (i + 1) ω)
            exact abs_le_max_abs_abs hb.1 hb.2)
      have hae_le_γ : ∀ᵐ ω ∂P, φk ω ≤ γ := by
        filter_upwards [hX.ae_limsup_div_le_liggettTimeConstant] with ω hsup
        rw [← hγ_coe] at hsup
        have hlow_le_γ : rowLiminfFun (fun i ↦ X 0 (i + 1) ω) ≤ (γ : EReal) := by
          have h1 : liggettRowLow X 0 ω ≤ (γ : EReal) := by
            rw [liggettRowLow_zero_eq]; exact le_trans Filter.liminf_le_limsup hsup
          simpa only [liggettRowLow, Function.comp_apply, Nat.zero_add] using h1
        dsimp only [φk, Function.comp_apply]
        rw [← EReal.coe_le_coe_iff, coe_rowTruncFun]
        refine (min_le_left _ _).trans (max_le hlow_le_γ (EReal.coe_le_coe_iff.mpr ?_))
        push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
      have hsub_nn : ∀ᵐ ω ∂P, 0 ≤ γ - φk ω := hae_le_γ.mono fun _ h ↦ sub_nonneg.mpr h
      have hsub_int : Integrable (fun ω ↦ γ - φk ω) P := (integrable_const γ).sub hφk_int
      have hint_nonpos : ∫ ω, (γ - φk ω) ∂P ≤ 0 := by
        rw [integral_sub (integrable_const γ) hφk_int, integral_const, probReal_univ, one_smul]
        exact sub_nonpos.mpr hle_γ
      have hint_eq0 : ∫ ω, (γ - φk ω) ∂P = 0 :=
        le_antisymm hint_nonpos (integral_nonneg_of_ae hsub_nn)
      have hlint0 := (ofReal_integral_eq_lintegral_ofReal hsub_int hsub_nn).symm
      change ∫⁻ ω, ENNReal.ofReal (γ - φk ω) ∂P = 0
      rw [hlint0, hint_eq0, ENNReal.ofReal_zero]
    have hsup_lint_zero : ∫⁻ ω, (⨆ k : ℕ, U k ω) ∂P = 0 := by
      rw [lintegral_iSup hU_meas hU_mono]; simp [hU_lint_zero]
    filter_upwards [hX.ae_limsup_div_le_liggettTimeConstant,
      (lintegral_eq_zero_iff (Measurable.iSup hU_meas)).mp hsup_lint_zero] with ω hsup hU0
    rw [← hγ_coe] at hsup ⊢
    have hinf_ge : (γ : EReal) ≤ liminf (fun n : ℕ ↦ ((X 0 n ω / (n : ℝ) : ℝ) : EReal)) atTop := by
      rw [← liggettRowLow_zero_eq]
      have hlow_not_bot : liggettRowLow X 0 ω ≠ ⊥ := by
        intro hb
        have hUk1 : U 1 ω = 0 := le_bot_iff.mp ((le_iSup (fun k ↦ U k ω) 1).trans (le_of_eq hU0))
        have hφ1_ge_γ : γ ≤ rowTruncFun C (M₀ + 1) (fun i ↦ X 0 (i + 1) ω) := by
          linarith [ENNReal.ofReal_eq_zero.mp hUk1]
        have hφ1_eq : rowTruncFun C (M₀ + 1) (fun i ↦ X 0 (i + 1) ω) = -((M₀ + 1 : ℕ) : ℝ) := by
          rw [← EReal.coe_eq_coe_iff, coe_rowTruncFun]
          have hb' : rowLiminfFun (fun i ↦ X 0 (i + 1) ω) = ⊥ := by
            simpa only [liggettRowLow, Function.comp_apply, Nat.zero_add] using hb
          rw [hb', max_eq_right bot_le]
          exact min_eq_left (EReal.coe_le_coe_iff.mpr (le_max_right _ _))
        rw [hφ1_eq] at hφ1_ge_γ; push_cast at hφ1_ge_γ; linarith
      have hlow_le_γ : liggettRowLow X 0 ω ≤ (γ : EReal) := by
        rw [liggettRowLow_zero_eq]; exact le_trans Filter.liminf_le_limsup hsup
      lift (liggettRowLow X 0 ω) to ℝ using ⟨(hlow_le_γ.trans_lt (EReal.coe_lt_top γ)).ne,
        hlow_not_bot⟩ with r hr
      rw [EReal.coe_le_coe_iff]
      let k_r : ℕ := Nat.ceil (max (-r) 0)
      have hr_ge : -((M₀ + k_r : ℕ) : ℝ) ≤ r := by
        push_cast
        linarith [(le_max_left (-r) 0).trans (Nat.le_ceil (max (-r) 0)),
          Nat.cast_nonneg (α := ℝ) M₀]
      have hUkr : U k_r ω = 0 :=
        le_bot_iff.mp ((le_iSup (fun k ↦ U k ω) k_r).trans (le_of_eq hU0))
      have hφkr_ge : γ ≤ rowTruncFun C (M₀ + k_r) (fun i ↦ X 0 (i + 1) ω) := by
        linarith [ENNReal.ofReal_eq_zero.mp hUkr]
      have hφkr_le_r : rowTruncFun C (M₀ + k_r) (fun i ↦ X 0 (i + 1) ω) ≤ r := by
        rw [← EReal.coe_le_coe_iff, coe_rowTruncFun]
        have hr' : rowLiminfFun (fun i ↦ X 0 (i + 1) ω) = (r : EReal) := by
          simpa only [liggettRowLow, Function.comp_apply, Nat.zero_add] using hr.symm
        rw [hr', max_eq_left (EReal.coe_le_coe_iff.mpr hr_ge)]
        exact min_le_left _ _
      linarith
    exact tendsto_of_liminf_eq_limsup
      (le_antisymm (le_trans Filter.liminf_le_limsup hsup) hinf_ge)
      (le_antisymm hsup (le_trans hinf_ge Filter.liminf_le_limsup))

end LowerBoundAndMainTheorem

end ProbabilityTheory
