/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Distributions.Poisson.Basic

import TauCeti.Probability.Distributions.Binomial.Basic
import TauCeti.Probability.Distributions.Geometric.Basic
import TauCeti.Probability.Distributions.NegativeBinomial.Transforms
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Discrete Two-Moment Feasibility on `ℕ` and the Adan–van Eenige–Resing Construction

This module characterizes the exact set of mean–variance pairs `(μ, σSq) : ℝ × ℝ` realized by
square-integrable probability measures and random variables supported on `ℕ`, together with the
constructive four-class distribution-fitting procedure of Adan, van Eenige, and Resing (1995). All
results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

- `PaperLib.ProbabilityTheory.natMomentLowerBound`: sharp variance lower bound
  `(μ - ⌊μ⌋₊) * (1 - μ + ⌊μ⌋₊)` for a probability distribution on `ℕ` with mean `μ ≥ 0`.
- `PaperLib.ProbabilityTheory.IsNatMomentFeasible`: feasibility predicate for mean–variance pairs
  `(μ, σSq)` on `ℕ`.
- `PaperLib.ProbabilityTheory.adanDispersion`: Adan–van Eenige–Resing dispersion parameter
  `σSq / μ ^ 2 - 1 / μ`.
- `PaperLib.ProbabilityTheory.adanTwoMomentMeasure`: four-class distribution on `ℕ` (Dirac,
  adjacent binomial mixture, Poisson, adjacent negative-binomial mixture, and two-point geometric
  mixture) matching every feasible `(μ, σSq)`.

## Main results

- **Lower bound and feasibility properties**: `PaperLib.ProbabilityTheory.natMomentLowerBound_def`,
  `PaperLib.ProbabilityTheory.natMomentLowerBound_zero`,
  `PaperLib.ProbabilityTheory.natMomentLowerBound_natCast`,
  `PaperLib.ProbabilityTheory.natMomentLowerBound_nonneg`,
  `PaperLib.ProbabilityTheory.natMomentLowerBound_le_quarter`,
  `PaperLib.ProbabilityTheory.isNatMomentFeasible_def`,
  `PaperLib.ProbabilityTheory.isNatMomentFeasible_iff`,
  `PaperLib.ProbabilityTheory.IsNatMomentFeasible.nonneg_mean`,
  `PaperLib.ProbabilityTheory.IsNatMomentFeasible.nonneg_var`,
  `PaperLib.ProbabilityTheory.IsNatMomentFeasible.var_eq_zero_of_mean_eq_zero`,
  `PaperLib.ProbabilityTheory.IsNatMomentFeasible.lowerBound_le`,
  `PaperLib.ProbabilityTheory.IsNatMomentFeasible.of_pos`,
  `PaperLib.ProbabilityTheory.isNatMomentFeasible_zero_iff`,
  `PaperLib.ProbabilityTheory.not_isNatMomentFeasible_zero_one`.
- **Necessity on `ℕ`**: `PaperLib.ProbabilityTheory.isNatMomentFeasible_of_measure`,
  `PaperLib.ProbabilityTheory.isNatMomentFeasible_of_rv`,
  `PaperLib.ProbabilityTheory.not_exists_rv_nat_zero_one`.
- **Dispersion bounds, moment matching, and exact iff characterization**:
  `PaperLib.ProbabilityTheory.adanDispersion_def`,
  `PaperLib.ProbabilityTheory.adanDispersion_mono_right`,
  `PaperLib.ProbabilityTheory.adanDispersion_ge_floor_bound`,
  `PaperLib.ProbabilityTheory.neg_one_le_adanDispersion`,
  `PaperLib.ProbabilityTheory.adanTwoMomentMeasure_eq_dirac_of_nonpos`,
  `PaperLib.ProbabilityTheory.adanTwoMomentMeasure_eq_poissonMeasure`,
  `PaperLib.ProbabilityTheory.isProbabilityMeasure_adanTwoMomentMeasure`,
  `PaperLib.ProbabilityTheory.memLp_natCast_adanTwoMomentMeasure`,
  `PaperLib.ProbabilityTheory.integral_natCast_adanTwoMomentMeasure`,
  `PaperLib.ProbabilityTheory.variance_natCast_adanTwoMomentMeasure`,
  `PaperLib.ProbabilityTheory.exists_measure_nat_mean_var_eq_iff`,
  `PaperLib.ProbabilityTheory.exists_rv_nat_mean_var_eq_iff`.

## References

- I. Adan, M. van Eenige, and J. Resing, *Fitting Discrete Distributions on the First Two Moments*,
  Probab. Engrg. Inform. Sci. **9** (1995), no. 4, 623–632, doi:10.1017/s0269964800004101.
- N. L. Johnson, A. W. Kemp, and S. Kotz, *Univariate Discrete Distributions*, 3rd ed., Wiley,
  Hoboken, NJ, 2005, doi:10.1002/0471715816.
- M. Shaked and J. G. Shanthikumar, *Stochastic Orders*, Springer, New York, 2007,
  doi:10.1007/978-0-387-34675-5.
* Lotte van Hezewijk, Nico Dellaert, Willem van Jaarsveld, *On non-negative auto-correlated
  integer demand processes*, arXiv:2312.11273 (2023) (source licensed under CC BY 4.0).

## Tags

discrete distribution, two-moment problem, Adan-van Eenige-Resing, variance lower bound,
binomial mixture, negative binomial mixture
-/

public section

noncomputable section

open MeasureTheory Real Set _root_.ProbabilityTheory
open scoped NNReal unitInterval

namespace PaperLib.ProbabilityTheory

/-! ### Lower bound and feasibility predicate -/

/-- The sharp variance lower bound `(μ - ⌊μ⌋₊) * (1 - μ + ⌊μ⌋₊)` for a probability measure on `ℕ`
with mean `μ ≥ 0`. -/
@[expose]
def natMomentLowerBound (μ : ℝ) : ℝ :=
  (μ - ↑⌊μ⌋₊) * (1 - μ + ↑⌊μ⌋₊)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.natMomentLowerBound`. -/
theorem natMomentLowerBound_def (μ : ℝ) :
    natMomentLowerBound μ = (μ - ↑⌊μ⌋₊) * (1 - μ + ↑⌊μ⌋₊) := rfl

/-- At `μ = 0`, the `ℕ`-moment variance lower bound vanishes. -/
@[simp]
theorem natMomentLowerBound_zero : natMomentLowerBound 0 = 0 := by
  simp [natMomentLowerBound_def]

/-- At any natural number `k : ℕ`, the `ℕ`-moment variance lower bound vanishes. -/
@[simp]
theorem natMomentLowerBound_natCast (k : ℕ) : natMomentLowerBound k = 0 := by
  simp [natMomentLowerBound_def]

/-- For any `μ ≥ 0`, the `ℕ`-moment variance lower bound is nonnegative. -/
theorem natMomentLowerBound_nonneg {μ : ℝ} (hμ : 0 ≤ μ) : 0 ≤ natMomentLowerBound μ := by
  rw [natMomentLowerBound_def]
  have hFloorLe : (⌊μ⌋₊ : ℝ) ≤ μ := Nat.floor_le hμ
  have hLtAddOne : μ < (⌊μ⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one μ
  exact mul_nonneg (sub_nonneg.mpr hFloorLe) (by linarith)

/-- For every real `μ`, the `ℕ`-moment variance lower bound is at most `1 / 4`. -/
theorem natMomentLowerBound_le_quarter (μ : ℝ) : natMomentLowerBound μ ≤ 1 / 4 := by
  rw [natMomentLowerBound_def]
  nlinarith [sq_nonneg (μ - ↑⌊μ⌋₊ - 1 / 2)]

/-- Feasibility predicate for a mean–variance pair `(μ, σSq)` to be realized by a square-integrable
probability measure supported on `ℕ`. -/
@[expose]
def IsNatMomentFeasible (μ σSq : ℝ) : Prop :=
  0 ≤ μ ∧ (μ = 0 → σSq = 0) ∧ natMomentLowerBound μ ≤ σSq

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.IsNatMomentFeasible`. -/
theorem isNatMomentFeasible_def (μ σSq : ℝ) :
    IsNatMomentFeasible μ σSq ↔
      0 ≤ μ ∧ (μ = 0 → σSq = 0) ∧ natMomentLowerBound μ ≤ σSq :=
  Iff.rfl

/-- Characterization and `grind` normal form for
`PaperLib.ProbabilityTheory.IsNatMomentFeasible`. -/
@[grind =]
theorem isNatMomentFeasible_iff (μ σSq : ℝ) :
    IsNatMomentFeasible μ σSq ↔
      0 ≤ μ ∧ (μ = 0 → σSq = 0) ∧ natMomentLowerBound μ ≤ σSq :=
  Iff.rfl

/-- A feasible mean–variance pair has nonnegative mean. -/
theorem IsNatMomentFeasible.nonneg_mean {μ σSq : ℝ} (h : IsNatMomentFeasible μ σSq) : 0 ≤ μ :=
  h.1

/-- A feasible mean–variance pair with mean zero has variance zero. -/
theorem IsNatMomentFeasible.var_eq_zero_of_mean_eq_zero {μ σSq : ℝ}
    (h : IsNatMomentFeasible μ σSq) (hμ : μ = 0) : σSq = 0 :=
  h.2.1 hμ

/-- A feasible mean–variance pair satisfies the sharp `ℕ`-moment variance lower bound. -/
theorem IsNatMomentFeasible.lowerBound_le {μ σSq : ℝ} (h : IsNatMomentFeasible μ σSq) :
    natMomentLowerBound μ ≤ σSq :=
  h.2.2

/-- A feasible mean–variance pair has nonnegative variance. -/
theorem IsNatMomentFeasible.nonneg_var {μ σSq : ℝ} (h : IsNatMomentFeasible μ σSq) : 0 ≤ σSq :=
  (natMomentLowerBound_nonneg h.nonneg_mean).trans h.lowerBound_le

/-- Sufficient condition for feasibility when `μ > 0`. -/
theorem IsNatMomentFeasible.of_pos {μ σSq : ℝ} (hμ : 0 < μ)
    (hσ : natMomentLowerBound μ ≤ σSq) : IsNatMomentFeasible μ σSq :=
  ⟨hμ.le, fun h ↦ absurd h hμ.ne', hσ⟩

/-- At mean `0`, the only feasible variance is `0`. -/
@[simp]
theorem isNatMomentFeasible_zero_iff (σSq : ℝ) : IsNatMomentFeasible 0 σSq ↔ σSq = 0 := by
  rw [isNatMomentFeasible_iff, natMomentLowerBound_zero]
  exact ⟨fun h ↦ h.2.1 rfl, fun h ↦ ⟨le_rfl, fun _ ↦ h, h.ge⟩⟩

/-- Mean `0` and variance `1` is not feasible for any `ℕ`-valued random variable. -/
theorem not_isNatMomentFeasible_zero_one : ¬ IsNatMomentFeasible 0 1 := by
  rw [isNatMomentFeasible_zero_iff]
  norm_num

/-! ### Necessity for probability measures and random variables on `ℕ` -/

/-- Every square-integrable probability measure on `ℕ` has a feasible mean–variance pair. -/
theorem isNatMomentFeasible_of_measure (P : Measure ℕ) [IsProbabilityMeasure P]
    (hP : MemLp (fun n : ℕ ↦ (n : ℝ)) 2 P) :
    IsNatMomentFeasible (∫ n : ℕ, (n : ℝ) ∂P) Var[fun n : ℕ ↦ (n : ℝ); P] := by
  set μ : ℝ := ∫ n : ℕ, (n : ℝ) ∂P
  have hPInt : Integrable (fun n : ℕ ↦ (n : ℝ)) P := hP.integrable one_le_two
  refine ⟨integral_nonneg fun n ↦ Nat.cast_nonneg n, fun h0 ↦ ?_, ?_⟩
  · -- Step 1: When `μ = 0`, nonnegativity forces `n = 0` `P`-a.e., so the variance vanishes.
    have hae : (fun n : ℕ ↦ (n : ℝ)) =ᵐ[P] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun n ↦ Nat.cast_nonneg n) hPInt).1 h0
    rw [variance_congr hae, variance_zero]
  · -- Step 2: Integrate `(n - ⌊μ⌋₊) * (n - ⌊μ⌋₊ - 1) ≥ 0` expanded around `μ`.
    set k : ℕ := ⌊μ⌋₊
    have hPolyNonneg : ∀ n : ℕ, 0 ≤ ((n : ℝ) - k) * ((n : ℝ) - k - 1) := by
      intro n
      rcases le_or_gt n k with hnk | hkn
      · have hle : (n : ℝ) ≤ k := Nat.cast_le.mpr hnk
        exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hle) (by linarith)
      · have hkAddOne : (k : ℝ) + 1 ≤ n := by exact_mod_cast hkn
        exact mul_nonneg (by linarith) (by linarith)
    have hPolyEq : ∀ n : ℕ, ((n : ℝ) - k) * ((n : ℝ) - k - 1) =
        ((n : ℝ) - μ) ^ 2 + (2 * (μ - k) - 1) * ((n : ℝ) - μ) - natMomentLowerBound μ := by
      intro n
      rw [natMomentLowerBound_def]
      ring
    have hSubMemLp : MemLp (fun n : ℕ ↦ (n : ℝ) - μ) 2 P := hP.sub (memLp_const μ)
    have hVarInt : Integrable (fun n : ℕ ↦ ((n : ℝ) - μ) ^ 2) P := hSubMemLp.integrable_sq
    have hLinInt : Integrable (fun n : ℕ ↦ (2 * (μ - k) - 1) * ((n : ℝ) - μ)) P :=
      (hSubMemLp.integrable one_le_two).const_mul _
    have hSumInt : Integrable (fun n : ℕ ↦
        ((n : ℝ) - μ) ^ 2 + (2 * (μ - k) - 1) * ((n : ℝ) - μ)) P := hVarInt.add hLinInt
    have hConstInt : Integrable (fun _ : ℕ ↦ natMomentLowerBound μ) P := integrable_const _
    have hLinZero : ∫ n : ℕ, (2 * (μ - k) - 1) * ((n : ℝ) - μ) ∂P = 0 := by
      rw [integral_const_mul, integral_sub hPInt (integrable_const μ), integral_const,
        probReal_univ, smul_eq_mul, one_mul, sub_self, mul_zero]
    have hVarEq : ∫ n : ℕ, ((n : ℝ) - μ) ^ 2 ∂P = Var[fun n : ℕ ↦ (n : ℝ); P] :=
      (variance_eq_integral hP.aemeasurable).symm
    have hPolyIntNonneg : 0 ≤ ∫ n : ℕ, ((n : ℝ) - k) * ((n : ℝ) - k - 1) ∂P :=
      integral_nonneg hPolyNonneg
    simp_rw [hPolyEq] at hPolyIntNonneg
    rw [integral_sub hSumInt hConstInt, integral_add hVarInt hLinInt, hVarEq, hLinZero,
      integral_const, probReal_univ, smul_eq_mul, one_mul, add_zero] at hPolyIntNonneg
    linarith

/-- Every square-integrable `ℕ`-valued random variable on a probability space has a feasible
mean–variance pair. -/
theorem isNatMomentFeasible_of_rv {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {X : Ω → ℕ} (hXm : Measurable X)
    (hX : MemLp (fun ω ↦ (X ω : ℝ)) 2 P) :
    IsNatMomentFeasible (∫ ω, (X ω : ℝ) ∂P) Var[fun ω ↦ (X ω : ℝ); P] := by
  have hMapMemLp : MemLp (fun n : ℕ ↦ (n : ℝ)) 2 (P.map X) :=
    (memLp_map_measure_iff (by fun_prop) hXm.aemeasurable).2 hX
  have hIntEq : ∫ n : ℕ, (n : ℝ) ∂(P.map X) = ∫ ω, (X ω : ℝ) ∂P :=
    integral_map hXm.aemeasurable (by fun_prop)
  have hVarEq : Var[fun n : ℕ ↦ (n : ℝ); P.map X] = Var[fun ω ↦ (X ω : ℝ); P] :=
    variance_map (by fun_prop) hXm.aemeasurable
  rw [← hIntEq, ← hVarEq]
  exact isNatMomentFeasible_of_measure (P.map X) hMapMemLp

/-- No `ℕ`-valued random variable can have mean `0` and variance `1`. -/
theorem not_exists_rv_nat_zero_one.{u} :
    ¬ ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : Ω → ℕ), Measurable X ∧ MemLp (fun ω ↦ (X ω : ℝ)) 2 P ∧
        ∫ ω, (X ω : ℝ) ∂P = 0 ∧ Var[fun ω ↦ (X ω : ℝ); P] = 1 := by
  rintro ⟨Ω, _, P, _, X, hXm, hX, hmean, hvar⟩
  have h := isNatMomentFeasible_of_rv P hXm hX
  rw [hmean, hvar] at h
  exact not_isNatMomentFeasible_zero_one h

/-! ### Two-point measure mixtures and component moment helpers -/

private def twoPointMeasureMix (q : ℝ) (μ₁ μ₂ : Measure ℕ) : Measure ℕ :=
  ENNReal.ofReal q • μ₁ + ENNReal.ofReal (1 - q) • μ₂

private lemma isProbabilityMeasure_twoPointMeasureMix {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (μ₁ μ₂ : Measure ℕ) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] :
    IsProbabilityMeasure (twoPointMeasureMix q μ₁ μ₂) := by
  constructor
  rw [twoPointMeasureMix, add_apply, smul_apply, smul_apply, measure_univ, measure_univ,
    smul_eq_mul, smul_eq_mul, mul_one, mul_one,
    ← ENNReal.ofReal_add hq.1 (sub_nonneg.mpr hq.2), add_sub_cancel, ENNReal.ofReal_one]

private lemma memLp_natCast_twoPointMeasureMix (q : ℝ) {μ₁ μ₂ : Measure ℕ}
    (h1 : MemLp (fun n : ℕ ↦ (n : ℝ)) 2 μ₁) (h2 : MemLp (fun n : ℕ ↦ (n : ℝ)) 2 μ₂) :
    MemLp (fun n : ℕ ↦ (n : ℝ)) 2 (twoPointMeasureMix q μ₁ μ₂) := by
  rw [twoPointMeasureMix]
  exact (h1.smul_measure ENNReal.ofReal_ne_top).add_measure (h2.smul_measure ENNReal.ofReal_ne_top)

private lemma integral_fn_twoPointMeasureMix {f : ℕ → ℝ} {q : ℝ}
    (hq : q ∈ Set.Icc (0 : ℝ) 1) {μ₁ μ₂ : Measure ℕ}
    (h1 : Integrable f μ₁) (h2 : Integrable f μ₂) :
    ∫ n : ℕ, f n ∂twoPointMeasureMix q μ₁ μ₂ =
      q * (∫ n : ℕ, f n ∂μ₁) + (1 - q) * (∫ n : ℕ, f n ∂μ₂) := by
  rw [twoPointMeasureMix, integral_add_measure (h1.smul_measure ENNReal.ofReal_ne_top)
    (h2.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal hq.1, ENNReal.toReal_ofReal (sub_nonneg.mpr hq.2),
    smul_eq_mul, smul_eq_mul]

private lemma variance_natCast_twoPointMeasureMix {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1)
    {μ₁ μ₂ : Measure ℕ} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (h1 : MemLp (fun n : ℕ ↦ (n : ℝ)) 2 μ₁) (h2 : MemLp (fun n : ℕ ↦ (n : ℝ)) 2 μ₂) :
    Var[fun n : ℕ ↦ (n : ℝ); twoPointMeasureMix q μ₁ μ₂] =
      q * Var[fun n : ℕ ↦ (n : ℝ); μ₁] + (1 - q) * Var[fun n : ℕ ↦ (n : ℝ); μ₂] +
        q * (1 - q) * (∫ n : ℕ, (n : ℝ) ∂μ₁ - ∫ n : ℕ, (n : ℝ) ∂μ₂) ^ 2 := by
  let _ : IsProbabilityMeasure (twoPointMeasureMix q μ₁ μ₂) :=
    isProbabilityMeasure_twoPointMeasureMix hq μ₁ μ₂
  have hmem := memLp_natCast_twoPointMeasureMix q h1 h2
  rw [variance_eq_sub hmem, variance_eq_sub h1, variance_eq_sub h2]
  simp only [Pi.pow_apply]
  rw [integral_fn_twoPointMeasureMix hq h1.integrable_sq h2.integrable_sq,
    integral_fn_twoPointMeasureMix hq (h1.integrable one_le_two) (h2.integrable one_le_two)]
  ring

private lemma memLp_natCast_binomial (m : ℕ) (p : unitInterval) :
    MemLp (fun n : ℕ ↦ (n : ℝ)) 2 (binomial m p) :=
  (memLp_two_iff_integrable_sq (by fun_prop)).2 (integrable_binomial _)

private lemma integral_natCast_binomial (m : ℕ) (p : unitInterval) :
    ∫ n : ℕ, (n : ℝ) ∂binomial m p = (p : ℝ) * m := by
  have h := integral_of_hasLaw_binomial (HasLaw.id (μ := Bin(ℝ, m, p)))
  rwa [integral_map (by fun_prop) (by fun_prop)] at h

private lemma variance_natCast_binomial (m : ℕ) (p : unitInterval) :
    Var[fun n : ℕ ↦ (n : ℝ); binomial m p] = (p : ℝ) * (1 - p) * m := by
  have h := TauCeti.Probability.variance_id_map_cast_binomial m p
  rwa [variance_map (by fun_prop) (by fun_prop), Function.id_comp] at h

private lemma memLp_natCast_poissonMeasure (r : ℝ≥0) :
    MemLp (fun n : ℕ ↦ (n : ℝ)) 2 (poissonMeasure r) :=
  (memLp_map_measure_iff (f := (Nat.cast : ℕ → ℝ)) (g := (id : ℝ → ℝ))
    (by fun_prop) (by fun_prop)).1 (TauCeti.Probability.memLp_id_map_cast_poissonMeasure r 2)

private lemma memLp_natCast_negativeBinomialMeasure {r p : ℝ} (hr : 0 ≤ r) (hp : 0 < p)
    (hp1 : p ≤ 1) :
    MemLp (fun n : ℕ ↦ (n : ℝ)) 2 (TauCeti.Probability.negativeBinomialMeasure r p) := by
  let _ := TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure hr hp hp1
  exact (memLp_map_measure_iff (f := (Nat.cast : ℕ → ℝ)) (g := (id : ℝ → ℝ))
    (by fun_prop) (by fun_prop)).1
    (TauCeti.Probability.memLp_id_map_cast_negativeBinomialMeasure 2)

private lemma integral_natCast_negativeBinomialMeasure {r p : ℝ} (hr : 0 ≤ r) (hp : 0 < p)
    (hp1 : p ≤ 1) :
    ∫ n : ℕ, (n : ℝ) ∂TauCeti.Probability.negativeBinomialMeasure r p = r * (1 - p) / p := by
  have h := TauCeti.Probability.integral_id_map_cast_negativeBinomialMeasure hr hp hp1
  rwa [integral_map (by fun_prop) (by fun_prop)] at h

private lemma variance_natCast_negativeBinomialMeasure {r p : ℝ} (hr : 0 ≤ r) (hp : 0 < p)
    (hp1 : p ≤ 1) :
    Var[fun n : ℕ ↦ (n : ℝ); TauCeti.Probability.negativeBinomialMeasure r p] =
      r * (1 - p) / p ^ 2 := by
  have h := TauCeti.Probability.variance_id_map_cast_negativeBinomialMeasure hr hp hp1
  rwa [variance_map (by fun_prop) (by fun_prop), Function.id_comp] at h

private lemma memLp_natCast_geometricMeasure (p : unitInterval) :
    MemLp (fun n : ℕ ↦ (n : ℝ)) 2 (geometricMeasure p) := by
  by_cases hp : p = 0
  · subst p
    rw [TauCeti.Probability.geometricMeasure_zero]
    exact memLp_dirac (by simp)
  · rw [TauCeti.Probability.geometricMeasure_eq_negativeBinomialMeasure_one p hp]
    exact memLp_natCast_negativeBinomialMeasure zero_le_one
      (unitInterval.coe_pos.mpr (unitInterval.pos_iff_ne_zero.mpr hp)) p.property.2

private lemma integral_natCast_geometricMeasure (p : unitInterval) :
    ∫ n : ℕ, (n : ℝ) ∂geometricMeasure p = (1 - (p : ℝ)) / (p : ℝ) := by
  have h := TauCeti.Probability.integral_id_map_cast_geometricMeasure (p := p)
  rwa [integral_map (by fun_prop) (by fun_prop)] at h

private lemma variance_natCast_geometricMeasure (p : unitInterval) :
    Var[fun n : ℕ ↦ (n : ℝ); geometricMeasure p] = (1 - (p : ℝ)) / (p : ℝ) ^ 2 := by
  have h := TauCeti.Probability.variance_id_map_cast_geometricMeasure (p := p)
  rwa [variance_map (by fun_prop) (by fun_prop), Function.id_comp] at h

/-! ### Adan–van Eenige–Resing (1995) dispersion parameter and lower bounds -/

/-- The Adan–van Eenige–Resing dispersion parameter `a = σSq / μ ^ 2 - 1 / μ` measuring relative
deviation from the Poisson variance-to-mean law `σSq = μ`. -/
@[expose]
def adanDispersion (μ σSq : ℝ) : ℝ :=
  σSq / μ ^ 2 - 1 / μ

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.adanDispersion`. -/
theorem adanDispersion_def (μ σSq : ℝ) :
    adanDispersion μ σSq = σSq / μ ^ 2 - 1 / μ := rfl

/-- `PaperLib.ProbabilityTheory.adanDispersion` is monotone in the variance argument `σSq`. -/
@[gcongr]
theorem adanDispersion_mono_right {μ σ₁ σ₂ : ℝ} (h : σ₁ ≤ σ₂) :
    adanDispersion μ σ₁ ≤ adanDispersion μ σ₂ :=
  sub_le_sub_right (div_le_div_of_nonneg_right h (sq_nonneg μ)) (1 / μ)

/-- Floor-dependent lower bound on `adanDispersion μ σSq` for any feasible pair with `μ > 0`. -/
theorem adanDispersion_ge_floor_bound {μ σSq : ℝ} (hμ : 0 < μ)
    (hσ : natMomentLowerBound μ ≤ σSq) :
    -1 + 2 * (⌊μ⌋₊ : ℝ) / μ - (⌊μ⌋₊ : ℝ) * ((⌊μ⌋₊ : ℝ) + 1) / μ ^ 2 ≤
      adanDispersion μ σSq := by
  rw [adanDispersion_def, natMomentLowerBound_def] at *
  have hμNe : μ ≠ 0 := hμ.ne'
  have hDiv : (μ - ↑⌊μ⌋₊) * (1 - μ + ↑⌊μ⌋₊) / μ ^ 2 ≤ σSq / μ ^ 2 :=
    div_le_div_of_nonneg_right hσ (sq_nonneg μ)
  have hId : -1 + 2 * (⌊μ⌋₊ : ℝ) / μ - (⌊μ⌋₊ : ℝ) * ((⌊μ⌋₊ : ℝ) + 1) / μ ^ 2 =
      (μ - ↑⌊μ⌋₊) * (1 - μ + ↑⌊μ⌋₊) / μ ^ 2 - 1 / μ := by field_simp; ring
  linarith

/-- Uniform lower bound `-1 ≤ adanDispersion μ σSq` for any feasible pair with `μ > 0`. -/
theorem neg_one_le_adanDispersion {μ σSq : ℝ} (hμ : 0 < μ)
    (hσ : natMomentLowerBound μ ≤ σSq) :
    -1 ≤ adanDispersion μ σSq := by
  have hFloor := adanDispersion_ge_floor_bound hμ hσ
  set k : ℕ := ⌊μ⌋₊
  have hμNe : μ ≠ 0 := hμ.ne'
  have hNum : 0 ≤ (k : ℝ) * (2 * μ - (k : ℝ) - 1) := by
    rcases Nat.eq_zero_or_pos k with hk0 | hk
    · rw [hk0]; simp
    · have hkGeOne : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have hkLeμ : (k : ℝ) ≤ μ := Nat.floor_le hμ.le
      exact mul_nonneg (Nat.cast_nonneg k) (by linarith)
  have hId : 2 * (k : ℝ) / μ - (k : ℝ) * ((k : ℝ) + 1) / μ ^ 2 =
      (k : ℝ) * (2 * μ - (k : ℝ) - 1) / μ ^ 2 := by field_simp; ring
  linarith [div_nonneg hNum (sq_nonneg μ)]

/-! ### Four-class fitting construction (`adanTwoMomentMeasure`) -/

private def adanQuadRat (b c y : ℝ) : ℝ :=
  -1 + b / y - c / y ^ 2

private lemma continuousOn_adanQuadRat {b c : ℝ} {m : ℕ} (hm : 1 ≤ m) :
    ContinuousOn (adanQuadRat b c) (Set.Icc (m : ℝ) ((m : ℝ) + 1)) := by
  have hmPos : (0 : ℝ) < m := by positivity
  refine (continuousOn_const.add (continuousOn_const.div continuousOn_id fun y hy ↦ ?_)).sub
    (continuousOn_const.div (continuousOn_id.pow 2) fun y hy ↦ pow_ne_zero 2 (by linarith [hy.1]))
  change y ≠ 0
  linarith [hy.1]

private def adanBinomialPoly (m : ℕ) (y : ℝ) : ℝ :=
  adanQuadRat (2 * (m : ℝ)) ((m : ℝ) * ((m : ℝ) + 1)) y

private lemma adanBinomialPoly_self {m : ℕ} (hm : 1 ≤ m) :
    adanBinomialPoly m m = -1 / (m : ℝ) := by
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  rw [adanBinomialPoly, adanQuadRat]
  field_simp; ring

private lemma adanBinomialPoly_succ (m : ℕ) :
    adanBinomialPoly m ((m : ℝ) + 1) = -1 / ((m : ℝ) + 1) := by
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  rw [adanBinomialPoly, adanQuadRat]
  field_simp; ring

private lemma one_le_floor_neg_inv {a : ℝ} (ha1 : -1 ≤ a) (ha0 : a < 0) : 1 ≤ ⌊-1 / a⌋₊ := by
  have haNeg : 0 < -a := neg_pos.mpr ha0
  have hInvEq : -1 / a = 1 / (-a) := by ring
  exact Nat.le_floor (by simpa [hInvEq] using ((le_div_iff₀ haNeg).mpr (by linarith) :
    (1 : ℝ) ≤ 1 / (-a)))

private lemma exists_adanBinomialY {a : ℝ} (ha1 : -1 ≤ a) (ha0 : a < 0) :
    ∃ y ∈ Set.Ico (⌊-1 / a⌋₊ : ℝ) ((⌊-1 / a⌋₊ : ℝ) + 1),
      adanBinomialPoly ⌊-1 / a⌋₊ y = a := by
  set m : ℕ := ⌊-1 / a⌋₊
  have haNeg : 0 < -a := neg_pos.mpr ha0
  have hInvEq : -1 / a = 1 / (-a) := by ring
  have hmGe : 1 ≤ m := one_le_floor_neg_inv ha1 ha0
  have hmPos : (0 : ℝ) < m := by positivity
  have hmAddOnePos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hmLeInv : (m : ℝ) ≤ 1 / (-a) :=
    hInvEq ▸ Nat.floor_le (hInvEq ▸ div_nonneg one_pos.le haNeg.le)
  have hInvLtSucc : 1 / (-a) < (m : ℝ) + 1 := hInvEq ▸ Nat.lt_floor_add_one _
  have hfa : adanBinomialPoly m m ≤ a := by
    rw [adanBinomialPoly_self hmGe, div_le_iff₀ hmPos]
    linarith [(le_div_iff₀ haNeg).mp hmLeInv]
  have hfb : a < adanBinomialPoly m ((m : ℝ) + 1) := by
    rw [adanBinomialPoly_succ, lt_div_iff₀ hmAddOnePos]
    linarith [(div_lt_iff₀ haNeg).mp hInvLtSucc]
  obtain ⟨y, hyMem, hyEq⟩ := intermediate_value_Icc
    (by linarith : (m : ℝ) ≤ (m : ℝ) + 1) (continuousOn_adanQuadRat hmGe) ⟨hfa, hfb.le⟩
  refine ⟨y, ⟨hyMem.1, lt_of_le_of_ne hyMem.2 fun heq ↦ ?_⟩, hyEq⟩
  change adanBinomialPoly m y = a at hyEq
  rw [heq] at hyEq
  exact hfb.ne hyEq.symm

private def adanBinomialY (a : ℝ) : ℝ :=
  if h : -1 ≤ a ∧ a < 0 then Classical.choose (exists_adanBinomialY h.1 h.2) else 1

private lemma adanBinomialY_spec {a : ℝ} (ha1 : -1 ≤ a) (ha0 : a < 0) :
    adanBinomialY a ∈ Set.Ico (⌊-1 / a⌋₊ : ℝ) ((⌊-1 / a⌋₊ : ℝ) + 1) ∧
      adanBinomialPoly ⌊-1 / a⌋₊ (adanBinomialY a) = a := by
  rw [adanBinomialY, dite_eq_left ⟨ha1, ha0⟩]
  exact Classical.choose_spec (exists_adanBinomialY ha1 ha0)

private lemma le_adanBinomialY_of_feasible {μ σSq : ℝ} (hμ : 0 < μ)
    (hσ : natMomentLowerBound μ ≤ σSq) (ha0 : adanDispersion μ σSq < 0) :
    μ ≤ adanBinomialY (adanDispersion μ σSq) := by
  -- Step 1: Locate `m = ⌊-1 / a⌋₊ ≥ 1` and the root `y ∈ [m, m + 1)` of `adanBinomialPoly m y = a`.
  set a := adanDispersion μ σSq
  have ha1 : -1 ≤ a := neg_one_le_adanDispersion hμ hσ
  obtain ⟨hyMem, hyEq⟩ := adanBinomialY_spec ha1 ha0
  set m : ℕ := ⌊-1 / a⌋₊
  have haNeg : 0 < -a := neg_pos.mpr ha0
  have hInvEq : -1 / a = 1 / (-a) := by ring
  have hmGe : 1 ≤ m := one_le_floor_neg_inv ha1 ha0
  set k : ℕ := ⌊μ⌋₊
  rcases Nat.eq_zero_or_pos k with hk0 | hkPos
  · -- When `k = 0`, `μ < 1 ≤ m ≤ y` directly.
    have hμLt : μ < (k : ℝ) + 1 := Nat.lt_floor_add_one μ
    rw [hk0, Nat.cast_zero, zero_add] at hμLt
    have hmGeOne : (1 : ℝ) ≤ m := by exact_mod_cast hmGe
    linarith [hyMem.1]
  · -- Step 2: Show `k ≤ m` via `-1 / k ≤ adanBinomialPoly k μ ≤ a < -1 / (m + 1)`.
    have hFloorBound : adanBinomialPoly k μ ≤ a := by
      simpa [adanBinomialPoly, adanQuadRat] using adanDispersion_ge_floor_bound hμ hσ
    have hkLeμ : (k : ℝ) ≤ μ := Nat.floor_le hμ.le
    have hμLtSucc : μ < (k : ℝ) + 1 := Nat.lt_floor_add_one μ
    have hkPosR : (0 : ℝ) < k := by positivity
    have hPolyKGe : -1 / (k : ℝ) ≤ adanBinomialPoly k μ := by
      have hDiff : adanBinomialPoly k μ - (-1 / (k : ℝ)) =
          (μ - k) * ((k + 1) * k - (k - 1) * μ) / (k * μ ^ 2) := by
        rw [adanBinomialPoly, adanQuadRat]; field_simp; ring
      have hFac : 0 < (k + 1 : ℝ) * k - (k - 1) * μ := by
        nlinarith [show (1 : ℝ) ≤ k from by exact_mod_cast hkPos]
      have hNonneg : 0 ≤ adanBinomialPoly k μ - (-1 / (k : ℝ)) :=
        hDiff ▸ div_nonneg (mul_nonneg (by linarith) hFac.le) (by positivity)
      linarith
    have haLtSucc : a < -1 / ((m : ℝ) + 1) := by
      have hmAddOnePos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hInv : 1 / (-a) < (m : ℝ) + 1 := hInvEq ▸ Nat.lt_floor_add_one _
      rw [lt_div_iff₀ hmAddOnePos]
      linarith [(div_lt_iff₀ haNeg).mp hInv]
    have hkLtSucc : (k : ℝ) < (m : ℝ) + 1 := by
      have hlt : -1 / (k : ℝ) < -1 / ((m : ℝ) + 1) := by linarith
      have hmAddOnePos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      rwa [neg_div, neg_div, neg_lt_neg_iff, one_div_lt_one_div hmAddOnePos hkPosR] at hlt
    -- Step 3: Compare `μ` and `y` across `[k, k + 1)` vs `[m, m + 1)`.
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp (by exact_mod_cast hkLtSucc) : k ≤ m) with hkm | hkm
    · have hkSuccLeM : (k : ℝ) + 1 ≤ m := by exact_mod_cast hkm
      linarith [hyMem.1]
    · set y := adanBinomialY a
      have hyGeM : (m : ℝ) ≤ y := hyMem.1
      have hyLtSucc : y < (m : ℝ) + 1 := hyMem.2
      rw [← hkm] at hyGeM hyLtSucc
      have hyPos : 0 < y := by linarith
      have hDiff : adanBinomialPoly k y - adanBinomialPoly k μ =
          (k : ℝ) * (((k : ℝ) + 1 - y) * μ + ((k : ℝ) + 1 - μ) * y) /
            (y ^ 2 * μ ^ 2) * (y - μ) := by
        rw [adanBinomialPoly, adanBinomialPoly, adanQuadRat, adanQuadRat]; field_simp; ring
      have hPrePos : 0 < (k : ℝ) * (((k : ℝ) + 1 - y) * μ + ((k : ℝ) + 1 - μ) * y) /
          (y ^ 2 * μ ^ 2) := by
        have hTerm1 : 0 < ((k : ℝ) + 1 - y) * μ := mul_pos (by linarith) hμ
        have hTerm2 : 0 < ((k : ℝ) + 1 - μ) * y := mul_pos (by linarith) hyPos
        exact div_pos (mul_pos hkPosR (by linarith)) (by positivity)
      have hSubNonneg : 0 ≤ adanBinomialPoly k y - adanBinomialPoly k μ := by
        have hyEq' : adanBinomialPoly k y = a := hkm ▸ hyEq
        linarith
      rw [hDiff] at hSubNonneg
      linarith [nonneg_of_mul_nonneg_right hSubNonneg hPrePos]

private def adanBinomialMix (μ a : ℝ) : Measure ℕ :=
  let m := ⌊-1 / a⌋₊
  let y := adanBinomialY a
  let q : ℝ := (Set.projIcc 0 1 zero_le_one ((m : ℝ) + 1 - y) : ℝ)
  let p : unitInterval := Set.projIcc 0 1 zero_le_one (μ / y)
  twoPointMeasureMix q (binomial m p) (binomial (m + 1) p)

private lemma isProbabilityMeasure_adanBinomialMix (μ a : ℝ) :
    IsProbabilityMeasure (adanBinomialMix μ a) :=
  isProbabilityMeasure_twoPointMeasureMix (Set.projIcc 0 1 zero_le_one _).property _ _

private lemma memLp_natCast_adanBinomialMix (μ a : ℝ) :
    MemLp (fun n : ℕ ↦ (n : ℝ)) 2 (adanBinomialMix μ a) :=
  memLp_natCast_twoPointMeasureMix _ (memLp_natCast_binomial _ _) (memLp_natCast_binomial _ _)

private def adanNegBinPoly (m : ℕ) (y : ℝ) : ℝ :=
  adanQuadRat (2 * ((m : ℝ) + 1)) ((m : ℝ) * ((m : ℝ) + 1)) y

private lemma adanNegBinPoly_self {m : ℕ} (hm : 1 ≤ m) :
    adanNegBinPoly m m = 1 / (m : ℝ) := by
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  rw [adanNegBinPoly, adanQuadRat]
  field_simp; ring

private lemma adanNegBinPoly_succ (m : ℕ) :
    adanNegBinPoly m ((m : ℝ) + 1) = 1 / ((m : ℝ) + 1) := by
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  rw [adanNegBinPoly, adanQuadRat]
  field_simp; ring

private lemma exists_adanNegBinY {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    ∃ y ∈ Set.Ico (⌊1 / a⌋₊ : ℝ) ((⌊1 / a⌋₊ : ℝ) + 1),
      adanNegBinPoly ⌊1 / a⌋₊ y = a := by
  set m : ℕ := ⌊1 / a⌋₊
  have hmGe : 1 ≤ m := Nat.le_floor (by simpa using ((one_lt_div ha0).mpr ha1).le)
  have hmPos : (0 : ℝ) < m := by positivity
  have hmAddOnePos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hfb : adanNegBinPoly m ((m : ℝ) + 1) < a := by
    rw [adanNegBinPoly_succ, div_lt_iff₀ hmAddOnePos]
    linarith [(div_lt_iff₀ ha0).mp (Nat.lt_floor_add_one (1 / a))]
  have hfa : a ≤ adanNegBinPoly m m := by
    rw [adanNegBinPoly_self hmGe, le_div_iff₀ hmPos]
    linarith [(le_div_iff₀ ha0).mp (Nat.floor_le (by positivity : 0 ≤ 1 / a))]
  obtain ⟨y, hyMem, hyEq⟩ := intermediate_value_Icc'
    (by linarith : (m : ℝ) ≤ (m : ℝ) + 1) (continuousOn_adanQuadRat hmGe) ⟨hfb.le, hfa⟩
  refine ⟨y, ⟨hyMem.1, lt_of_le_of_ne hyMem.2 fun heq ↦ ?_⟩, hyEq⟩
  change adanNegBinPoly m y = a at hyEq
  rw [heq] at hyEq
  exact hfb.ne hyEq

private def adanNegBinY (a : ℝ) : ℝ :=
  if h : 0 < a ∧ a < 1 then Classical.choose (exists_adanNegBinY h.1 h.2) else 1

private lemma adanNegBinY_spec {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    adanNegBinY a ∈ Set.Ico (⌊1 / a⌋₊ : ℝ) ((⌊1 / a⌋₊ : ℝ) + 1) ∧
      adanNegBinPoly ⌊1 / a⌋₊ (adanNegBinY a) = a := by
  rw [adanNegBinY, dite_eq_left ⟨ha0, ha1⟩]
  exact Classical.choose_spec (exists_adanNegBinY ha0 ha1)

private def adanNegBinMix (μ a : ℝ) : Measure ℕ :=
  let m := ⌊1 / a⌋₊
  let y := adanNegBinY a
  let q : ℝ := (Set.projIcc 0 1 zero_le_one ((m : ℝ) + 1 - y) : ℝ)
  let p : ℝ := if 0 < μ ∧ 0 < y then 1 / (1 + μ / y) else 1
  twoPointMeasureMix q
    (TauCeti.Probability.negativeBinomialMeasure m p)
    (TauCeti.Probability.negativeBinomialMeasure (m + 1) p)

private lemma adanNegBinMix_p_bounds (μ y : ℝ) :
    0 < (if 0 < μ ∧ 0 < y then 1 / (1 + μ / y) else 1) ∧
      (if 0 < μ ∧ 0 < y then 1 / (1 + μ / y) else 1) ≤ 1 := by
  split_ifs with h
  · have hpos : 0 < μ / y := div_pos h.1 h.2
    exact ⟨by positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩
  · norm_num

private lemma isProbabilityMeasure_adanNegBinMix (μ a : ℝ) :
    IsProbabilityMeasure (adanNegBinMix μ a) := by
  have hp := adanNegBinMix_p_bounds μ (adanNegBinY a)
  let _ := TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure
    (Nat.cast_nonneg ⌊1 / a⌋₊) hp.1 hp.2
  let _ := TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure
    (by positivity : (0 : ℝ) ≤ (⌊1 / a⌋₊ : ℝ) + 1) hp.1 hp.2
  exact isProbabilityMeasure_twoPointMeasureMix (Set.projIcc 0 1 zero_le_one _).property _ _

private lemma memLp_natCast_adanNegBinMix (μ a : ℝ) :
    MemLp (fun n : ℕ ↦ (n : ℝ)) 2 (adanNegBinMix μ a) := by
  have hp := adanNegBinMix_p_bounds μ (adanNegBinY a)
  exact memLp_natCast_twoPointMeasureMix _
    (memLp_natCast_negativeBinomialMeasure (Nat.cast_nonneg _) hp.1 hp.2)
    (memLp_natCast_negativeBinomialMeasure (by positivity) hp.1 hp.2)

private def adanGeomMix (μ a : ℝ) : Measure ℕ :=
  let s : ℝ := Real.sqrt ((a - 1) / (a + 1))
  let q : ℝ := (Set.projIcc 0 1 zero_le_one ((1 + s) / 2) : ℝ)
  let p₁ : unitInterval := Set.projIcc 0 1 zero_le_one (1 / (1 + μ * (a + 1) / 2 * (1 - s)))
  let p₂ : unitInterval := Set.projIcc 0 1 zero_le_one (1 / (1 + μ * (a + 1) / 2 * (1 + s)))
  twoPointMeasureMix q (geometricMeasure p₁) (geometricMeasure p₂)

private lemma isProbabilityMeasure_adanGeomMix (μ a : ℝ) :
    IsProbabilityMeasure (adanGeomMix μ a) :=
  isProbabilityMeasure_twoPointMeasureMix (Set.projIcc 0 1 zero_le_one _).property _ _

private lemma memLp_natCast_adanGeomMix (μ a : ℝ) :
    MemLp (fun n : ℕ ↦ (n : ℝ)) 2 (adanGeomMix μ a) :=
  memLp_natCast_twoPointMeasureMix _
    (memLp_natCast_geometricMeasure _) (memLp_natCast_geometricMeasure _)

/-- The Adan–van Eenige–Resing (1995) four-class distribution on `ℕ` matching mean `μ` and
variance `σSq` across all feasible pairs `(μ, σSq)`. -/
def adanTwoMomentMeasure (μ σSq : ℝ) : Measure ℕ :=
  if μ ≤ 0 then
    Measure.dirac 0
  else if adanDispersion μ σSq < 0 then
    adanBinomialMix μ (adanDispersion μ σSq)
  else if adanDispersion μ σSq = 0 then
    poissonMeasure (Real.toNNReal μ)
  else if adanDispersion μ σSq < 1 then
    adanNegBinMix μ (adanDispersion μ σSq)
  else
    adanGeomMix μ (adanDispersion μ σSq)

/-- When `μ ≤ 0`, `PaperLib.ProbabilityTheory.adanTwoMomentMeasure μ σSq` defaults to `δ₀`. -/
theorem adanTwoMomentMeasure_eq_dirac_of_nonpos {μ σSq : ℝ} (hμ : μ ≤ 0) :
    adanTwoMomentMeasure μ σSq = Measure.dirac 0 := by
  rw [adanTwoMomentMeasure, ite_eq_left_iff.mpr fun h ↦ absurd hμ h]

/-- In the equidispersed regime (`μ > 0` and `adanDispersion μ σSq = 0`),
`PaperLib.ProbabilityTheory.adanTwoMomentMeasure μ σSq` equals `poissonMeasure μ.toNNReal`. -/
theorem adanTwoMomentMeasure_eq_poissonMeasure {μ σSq : ℝ} (hμ : 0 < μ)
    (ha : adanDispersion μ σSq = 0) :
    adanTwoMomentMeasure μ σSq = poissonMeasure (Real.toNNReal μ) := by
  rw [adanTwoMomentMeasure]
  split_ifs with h1 h2
  · exact absurd hμ (not_lt.mpr h1)
  · exact absurd ha (ne_of_lt h2)
  · rfl

/-- For every `(μ, σSq) : ℝ × ℝ`, `adanTwoMomentMeasure μ σSq` is a probability measure on `ℕ`. -/
theorem isProbabilityMeasure_adanTwoMomentMeasure (μ σSq : ℝ) :
    IsProbabilityMeasure (adanTwoMomentMeasure μ σSq) := by
  rw [adanTwoMomentMeasure]
  split_ifs
  · infer_instance
  · exact isProbabilityMeasure_adanBinomialMix _ _
  · infer_instance
  · exact isProbabilityMeasure_adanNegBinMix _ _
  · exact isProbabilityMeasure_adanGeomMix _ _

/-- For every `(μ, σSq) : ℝ × ℝ`, `Nat.cast : ℕ → ℝ` is in `L²(adanTwoMomentMeasure μ σSq)`. -/
theorem memLp_natCast_adanTwoMomentMeasure (μ σSq : ℝ) :
    MemLp (fun n : ℕ ↦ (n : ℝ)) 2 (adanTwoMomentMeasure μ σSq) := by
  rw [adanTwoMomentMeasure]
  split_ifs
  · exact memLp_dirac (by simp)
  · exact memLp_natCast_adanBinomialMix _ _
  · exact memLp_natCast_poissonMeasure _
  · exact memLp_natCast_adanNegBinMix _ _
  · exact memLp_natCast_adanGeomMix _ _

private lemma coe_projIcc_unit {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ((Set.projIcc 0 1 zero_le_one x : unitInterval) : ℝ) = x :=
  congrArg Subtype.val (Set.projIcc_of_mem zero_le_one hx)

private lemma add_sq_mul_adanDispersion {μ σSq : ℝ} (hμ : μ ≠ 0) :
    μ + μ ^ 2 * adanDispersion μ σSq = σSq := by
  rw [adanDispersion_def]
  field_simp
  ring

private lemma adanBinomialMix_mean_var {μ σSq : ℝ} (hμ : 0 < μ)
    (hσ : natMomentLowerBound μ ≤ σSq) (ha0 : adanDispersion μ σSq < 0) :
    ∫ n : ℕ, (n : ℝ) ∂adanBinomialMix μ (adanDispersion μ σSq) = μ ∧
      Var[fun n : ℕ ↦ (n : ℝ); adanBinomialMix μ (adanDispersion μ σSq)] = σSq := by
  set a := adanDispersion μ σSq
  obtain ⟨hyMem, hyEq⟩ := adanBinomialY_spec (neg_one_le_adanDispersion hμ hσ) ha0
  set m : ℕ := ⌊-1 / a⌋₊
  set y : ℝ := adanBinomialY a
  have hqMem : (m : ℝ) + 1 - y ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by linarith [hyMem.2], by linarith [hyMem.1]⟩
  have hμLeY : μ ≤ y := le_adanBinomialY_of_feasible hμ hσ ha0
  have hyPos : 0 < y := lt_of_lt_of_le hμ hμLeY
  have hpMem : μ / y ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hμ.le hyPos.le, div_le_one_of_le₀ hμLeY hyPos.le⟩
  set q : ℝ := (Set.projIcc 0 1 zero_le_one ((m : ℝ) + 1 - y) : ℝ)
  set p : unitInterval := Set.projIcc 0 1 zero_le_one (μ / y)
  have hqIcc : q ∈ Set.Icc (0 : ℝ) 1 := (Set.projIcc 0 1 zero_le_one _).property
  have hmCast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
  have hyNe : y ≠ 0 := hyPos.ne'
  have hμNe : μ ≠ 0 := hμ.ne'
  refine ⟨?_, ?_⟩
  · rw [adanBinomialMix, integral_fn_twoPointMeasureMix hqIcc
      ((memLp_natCast_binomial m p).integrable one_le_two)
      ((memLp_natCast_binomial (m + 1) p).integrable one_le_two),
      integral_natCast_binomial, integral_natCast_binomial]
    dsimp only [q, p]
    rw [coe_projIcc_unit hqMem, coe_projIcc_unit hpMem, hmCast]
    field_simp; ring
  · rw [adanBinomialMix, variance_natCast_twoPointMeasureMix hqIcc
      (memLp_natCast_binomial m p) (memLp_natCast_binomial (m + 1) p),
      variance_natCast_binomial, variance_natCast_binomial,
      integral_natCast_binomial, integral_natCast_binomial]
    dsimp only [q, p]
    rw [coe_projIcc_unit hqMem, coe_projIcc_unit hpMem, hmCast]
    have hPoly : -1 + 2 * (m : ℝ) / y - (m : ℝ) * ((m : ℝ) + 1) / y ^ 2 = a := by
      simpa [adanBinomialPoly, adanQuadRat] using hyEq
    calc
      _ = μ + μ ^ 2 * (-1 + 2 * (m : ℝ) / y - (m : ℝ) * ((m : ℝ) + 1) / y ^ 2) := by
          field_simp; ring
      _ = σSq := by rw [hPoly]; exact add_sq_mul_adanDispersion hμNe

private lemma adanNegBinMix_mean_var {μ σSq : ℝ} (hμ : 0 < μ)
    (ha0 : 0 < adanDispersion μ σSq) (ha1 : adanDispersion μ σSq < 1) :
    ∫ n : ℕ, (n : ℝ) ∂adanNegBinMix μ (adanDispersion μ σSq) = μ ∧
      Var[fun n : ℕ ↦ (n : ℝ); adanNegBinMix μ (adanDispersion μ σSq)] = σSq := by
  set a := adanDispersion μ σSq
  obtain ⟨hyMem, hyEq⟩ := adanNegBinY_spec ha0 ha1
  set m : ℕ := ⌊1 / a⌋₊
  set y : ℝ := adanNegBinY a
  have hmGe : 1 ≤ m := Nat.le_floor (by simpa using ((one_lt_div ha0).mpr ha1).le)
  have hyPos : 0 < y := lt_of_lt_of_le (by positivity) hyMem.1
  have hqMem : (m : ℝ) + 1 - y ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by linarith [hyMem.2], by linarith [hyMem.1]⟩
  set q : ℝ := (Set.projIcc 0 1 zero_le_one ((m : ℝ) + 1 - y) : ℝ)
  have hqIcc : q ∈ Set.Icc (0 : ℝ) 1 := (Set.projIcc 0 1 zero_le_one _).property
  have hpBounds := adanNegBinMix_p_bounds μ y
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hm1 : (0 : ℝ) ≤ (m : ℝ) + 1 := by positivity
  let _ := TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure
    hm0 hpBounds.1 hpBounds.2
  let _ := TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure
    hm1 hpBounds.1 hpBounds.2
  have hyNe : y ≠ 0 := hyPos.ne'
  have hμNe : μ ≠ 0 := hμ.ne'
  refine ⟨?_, ?_⟩
  · rw [adanNegBinMix, integral_fn_twoPointMeasureMix hqIcc
      ((memLp_natCast_negativeBinomialMeasure hm0 hpBounds.1 hpBounds.2).integrable one_le_two)
      ((memLp_natCast_negativeBinomialMeasure hm1 hpBounds.1 hpBounds.2).integrable one_le_two),
      integral_natCast_negativeBinomialMeasure hm0 hpBounds.1 hpBounds.2,
      integral_natCast_negativeBinomialMeasure hm1 hpBounds.1 hpBounds.2]
    dsimp only [q]
    rw [coe_projIcc_unit hqMem, ite_eq_left ⟨hμ, hyPos⟩]
    field_simp; ring
  · rw [adanNegBinMix, variance_natCast_twoPointMeasureMix hqIcc
      (memLp_natCast_negativeBinomialMeasure hm0 hpBounds.1 hpBounds.2)
      (memLp_natCast_negativeBinomialMeasure hm1 hpBounds.1 hpBounds.2),
      variance_natCast_negativeBinomialMeasure hm0 hpBounds.1 hpBounds.2,
      variance_natCast_negativeBinomialMeasure hm1 hpBounds.1 hpBounds.2,
      integral_natCast_negativeBinomialMeasure hm0 hpBounds.1 hpBounds.2,
      integral_natCast_negativeBinomialMeasure hm1 hpBounds.1 hpBounds.2]
    dsimp only [q]
    rw [coe_projIcc_unit hqMem, ite_eq_left ⟨hμ, hyPos⟩]
    have hPoly : -1 + 2 * ((m : ℝ) + 1) / y - (m : ℝ) * ((m : ℝ) + 1) / y ^ 2 = a := by
      simpa [adanNegBinPoly, adanQuadRat] using hyEq
    calc
      _ = μ + μ ^ 2 * (-1 + 2 * ((m : ℝ) + 1) / y - (m : ℝ) * ((m : ℝ) + 1) / y ^ 2) := by
          field_simp; ring
      _ = σSq := by rw [hPoly]; exact add_sq_mul_adanDispersion hμNe

private lemma adanGeomMix_mean_var {μ σSq : ℝ} (hμ : 0 < μ)
    (ha1 : 1 ≤ adanDispersion μ σSq) :
    ∫ n : ℕ, (n : ℝ) ∂adanGeomMix μ (adanDispersion μ σSq) = μ ∧
      Var[fun n : ℕ ↦ (n : ℝ); adanGeomMix μ (adanDispersion μ σSq)] = σSq := by
  set a := adanDispersion μ σSq
  set s : ℝ := Real.sqrt ((a - 1) / (a + 1))
  have ha1Pos : 0 < a + 1 := by linarith
  have hRatioNN : 0 ≤ (a - 1) / (a + 1) := div_nonneg (by linarith) ha1Pos.le
  have hRatioLt : (a - 1) / (a + 1) < 1 := (div_lt_one ha1Pos).mpr (by linarith)
  have hsNN : 0 ≤ s := Real.sqrt_nonneg _
  have hsSq : s ^ 2 = (a - 1) / (a + 1) := Real.sq_sqrt hRatioNN
  have hsLt : s < 1 := by nlinarith
  have hqMem : (1 + s) / 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hcPos : 0 < μ * (a + 1) / 2 := by positivity
  have hd1Gt : 1 < 1 + μ * (a + 1) / 2 * (1 - s) := by nlinarith
  have hd2Gt : 1 < 1 + μ * (a + 1) / 2 * (1 + s) := by nlinarith
  have hp1Mem : 1 / (1 + μ * (a + 1) / 2 * (1 - s)) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one (by linarith)).mpr hd1Gt.le⟩
  have hp2Mem : 1 / (1 + μ * (a + 1) / 2 * (1 + s)) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one (by linarith)).mpr hd2Gt.le⟩
  set q : ℝ := (Set.projIcc 0 1 zero_le_one ((1 + s) / 2) : ℝ)
  set p₁ : unitInterval := Set.projIcc 0 1 zero_le_one (1 / (1 + μ * (a + 1) / 2 * (1 - s)))
  set p₂ : unitInterval := Set.projIcc 0 1 zero_le_one (1 / (1 + μ * (a + 1) / 2 * (1 + s)))
  have hqIcc : q ∈ Set.Icc (0 : ℝ) 1 := (Set.projIcc 0 1 zero_le_one _).property
  have ha1Ne : a + 1 ≠ 0 := ha1Pos.ne'
  have hμNe : μ ≠ 0 := hμ.ne'
  refine ⟨?_, ?_⟩
  · rw [adanGeomMix, integral_fn_twoPointMeasureMix hqIcc
      ((memLp_natCast_geometricMeasure p₁).integrable one_le_two)
      ((memLp_natCast_geometricMeasure p₂).integrable one_le_two),
      integral_natCast_geometricMeasure p₁, integral_natCast_geometricMeasure p₂]
    dsimp only [q, p₁, p₂]
    rw [coe_projIcc_unit hqMem, coe_projIcc_unit hp1Mem, coe_projIcc_unit hp2Mem]
    calc
      _ = μ * (a + 1) / 2 * (1 - s ^ 2) := by field_simp; ring
      _ = μ := by rw [hsSq]; field_simp; ring
  · rw [adanGeomMix, variance_natCast_twoPointMeasureMix hqIcc
      (memLp_natCast_geometricMeasure p₁) (memLp_natCast_geometricMeasure p₂),
      variance_natCast_geometricMeasure p₁, variance_natCast_geometricMeasure p₂,
      integral_natCast_geometricMeasure p₁, integral_natCast_geometricMeasure p₂]
    dsimp only [q, p₁, p₂]
    rw [coe_projIcc_unit hqMem, coe_projIcc_unit hp1Mem, coe_projIcc_unit hp2Mem]
    have hAlg : μ * (a + 1) / 2 * (1 - (a - 1) / (a + 1)) +
        (μ * (a + 1) / 2) ^ 2 * (1 - ((a - 1) / (a + 1)) ^ 2) = μ + μ ^ 2 * a := by
      field_simp; ring
    calc
      _ = μ * (a + 1) / 2 * (1 - s ^ 2) +
          (μ * (a + 1) / 2) ^ 2 * (1 - (s ^ 2) ^ 2) := by field_simp; ring
      _ = σSq := by rw [hsSq, hAlg]; exact add_sq_mul_adanDispersion hμNe

/-- For any feasible pair `(μ, σSq)`, `adanTwoMomentMeasure μ σSq` has expectation `μ`. -/
theorem integral_natCast_adanTwoMomentMeasure {μ σSq : ℝ} (h : IsNatMomentFeasible μ σSq) :
    ∫ n : ℕ, (n : ℝ) ∂(adanTwoMomentMeasure μ σSq) = μ := by
  rw [adanTwoMomentMeasure]
  split_ifs with hμ ha0 ha1 ha2
  · have hμ0 : μ = 0 := le_antisymm hμ h.nonneg_mean
    subst hμ0
    simp
  · exact (adanBinomialMix_mean_var (lt_of_not_ge hμ) h.lowerBound_le ha0).1
  · rw [TauCeti.Probability.integral_natCast_poissonMeasure,
      Real.coe_toNNReal μ (le_of_not_ge hμ)]
  · exact (adanNegBinMix_mean_var (lt_of_not_ge hμ)
      (lt_of_le_of_ne (not_lt.mp ha0) (Ne.symm ha1)) ha2).1
  · exact (adanGeomMix_mean_var (lt_of_not_ge hμ) (not_lt.mp ha2)).1

/-- For any feasible pair `(μ, σSq)`, `adanTwoMomentMeasure μ σSq` has variance `σSq`. -/
theorem variance_natCast_adanTwoMomentMeasure {μ σSq : ℝ} (h : IsNatMomentFeasible μ σSq) :
    Var[fun n : ℕ ↦ (n : ℝ); adanTwoMomentMeasure μ σSq] = σSq := by
  rw [adanTwoMomentMeasure]
  split_ifs with hμ ha0 ha1 ha2
  · have hμ0 : μ = 0 := le_antisymm hμ h.nonneg_mean
    have hσ0 : σSq = 0 := h.var_eq_zero_of_mean_eq_zero hμ0
    subst hμ0 hσ0
    have hae : (fun n : ℕ ↦ (n : ℝ)) =ᵐ[Measure.dirac (0 : ℕ)] 0 := by
      simp [Filter.EventuallyEq]
    rw [variance_congr hae, variance_zero]
  · exact (adanBinomialMix_mean_var (lt_of_not_ge hμ) h.lowerBound_le ha0).2
  · have hμPos : 0 < μ := lt_of_not_ge hμ
    rw [TauCeti.Probability.variance_natCast_poissonMeasure,
      Real.coe_toNNReal μ (le_of_not_ge hμ)]
    have hEq := add_sq_mul_adanDispersion (σSq := σSq) hμPos.ne'
    rw [ha1, mul_zero, add_zero] at hEq
    exact hEq
  · exact (adanNegBinMix_mean_var (lt_of_not_ge hμ)
      (lt_of_le_of_ne (not_lt.mp ha0) (Ne.symm ha1)) ha2).2
  · exact (adanGeomMix_mean_var (lt_of_not_ge hμ) (not_lt.mp ha2)).2

/-- A pair `(μ, σSq)` is the mean and variance of a square-integrable probability measure on `ℕ`
if and only if `IsNatMomentFeasible μ σSq`. -/
theorem exists_measure_nat_mean_var_eq_iff (μ σSq : ℝ) :
    (∃ P : Measure ℕ, IsProbabilityMeasure P ∧ MemLp (fun n : ℕ ↦ (n : ℝ)) 2 P ∧
      ∫ n : ℕ, (n : ℝ) ∂P = μ ∧ Var[fun n : ℕ ↦ (n : ℝ); P] = σSq) ↔
      IsNatMomentFeasible μ σSq := by
  constructor
  · rintro ⟨P, _, hP2, hmean, hvar⟩
    rw [← hmean, ← hvar]
    exact isNatMomentFeasible_of_measure P hP2
  · intro h
    exact ⟨adanTwoMomentMeasure μ σSq, isProbabilityMeasure_adanTwoMomentMeasure μ σSq,
      memLp_natCast_adanTwoMomentMeasure μ σSq, integral_natCast_adanTwoMomentMeasure h,
      variance_natCast_adanTwoMomentMeasure h⟩

/-- A pair `(μ, σSq)` is the mean and variance of a square-integrable `ℕ`-valued random variable
on a probability space if and only if `IsNatMomentFeasible μ σSq`. -/
theorem exists_rv_nat_mean_var_eq_iff.{u} (μ σSq : ℝ) :
    (∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : Ω → ℕ), Measurable X ∧ MemLp (fun ω ↦ (X ω : ℝ)) 2 P ∧
        ∫ ω, (X ω : ℝ) ∂P = μ ∧ Var[fun ω ↦ (X ω : ℝ); P] = σSq) ↔
      IsNatMomentFeasible μ σSq := by
  constructor
  · rintro ⟨Ω, _, P, _, X, hXm, hX, hmean, hvar⟩
    rw [← hmean, ← hvar]
    exact isNatMomentFeasible_of_rv P hXm hX
  · intro h
    let _ : MeasurableSpace (ULift.{u} ℕ) := ⊤
    let _ : DiscreteMeasurableSpace (ULift.{u} ℕ) := ⟨fun _ ↦ trivial⟩
    let P₀ : Measure ℕ := adanTwoMomentMeasure μ σSq
    let _ : IsProbabilityMeasure P₀ := isProbabilityMeasure_adanTwoMomentMeasure μ σSq
    have hup : Measurable (ULift.up : ℕ → ULift.{u} ℕ) := Measurable.of_discrete
    have hdown : Measurable (ULift.down : ULift.{u} ℕ → ℕ) := Measurable.of_discrete
    let P : Measure (ULift.{u} ℕ) := P₀.map ULift.up
    let _ : IsProbabilityMeasure P :=
      ⟨by rw [Measure.map_apply hup MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    have hmap : P.map ULift.down = P₀ := by
      rw [Measure.map_map hdown hup]
      exact Measure.map_id
    refine ⟨ULift.{u} ℕ, inferInstance, P, inferInstance, ULift.down, hdown, ?_, ?_, ?_⟩
    · exact (memLp_map_measure_iff (by fun_prop) hdown.aemeasurable).mp
        (hmap.symm ▸ memLp_natCast_adanTwoMomentMeasure μ σSq)
    · rw [← integral_map hdown.aemeasurable (by fun_prop), hmap]
      exact integral_natCast_adanTwoMomentMeasure h
    · have hv := variance_map (X := fun n : ℕ ↦ (n : ℝ)) (Y := ULift.down)
        (by fun_prop) hdown.aemeasurable (μ := P)
      rw [Function.comp_def] at hv
      rw [← hv, hmap]
      exact variance_natCast_adanTwoMomentMeasure h

/-! ### Private positive witnesses across all four dispersion regimes -/

private lemma adanTwoMomentMeasure_regime_witness {μ σSq a : ℝ}
    (hfeas : IsNatMomentFeasible μ σSq) (ha : adanDispersion μ σSq = a) :
    IsNatMomentFeasible μ σSq ∧
      adanDispersion μ σSq = a ∧
      ∫ n : ℕ, (n : ℝ) ∂(adanTwoMomentMeasure μ σSq) = μ ∧
      Var[fun n : ℕ ↦ (n : ℝ); adanTwoMomentMeasure μ σSq] = σSq :=
  ⟨hfeas, ha, integral_natCast_adanTwoMomentMeasure hfeas,
    variance_natCast_adanTwoMomentMeasure hfeas⟩

private theorem isNatMomentFeasible_witness_binomial_boundary :
    IsNatMomentFeasible (1 / 2) (1 / 4) ∧
      adanDispersion (1 / 2) (1 / 4) = -1 ∧
      ∫ n : ℕ, (n : ℝ) ∂(adanTwoMomentMeasure (1 / 2) (1 / 4)) = 1 / 2 ∧
      Var[fun n : ℕ ↦ (n : ℝ); adanTwoMomentMeasure (1 / 2) (1 / 4)] = 1 / 4 := by
  have hfeas : IsNatMomentFeasible (1 / 2) (1 / 4) := by
    rw [isNatMomentFeasible_iff, natMomentLowerBound_def, Nat.floor_eq_zero.mpr (by norm_num)]
    norm_num
  exact adanTwoMomentMeasure_regime_witness hfeas (by rw [adanDispersion_def]; norm_num)

private theorem isNatMomentFeasible_witness_binomial_interior :
    IsNatMomentFeasible (3 / 2) (3 / 4) ∧
      adanDispersion (3 / 2) (3 / 4) = -1 / 3 ∧
      ∫ n : ℕ, (n : ℝ) ∂(adanTwoMomentMeasure (3 / 2) (3 / 4)) = 3 / 2 ∧
      Var[fun n : ℕ ↦ (n : ℝ); adanTwoMomentMeasure (3 / 2) (3 / 4)] = 3 / 4 := by
  have hfloor : ⌊(3 / 2 : ℝ)⌋₊ = 1 := (Nat.floor_eq_iff (by norm_num)).mpr (by norm_num)
  have hfeas : IsNatMomentFeasible (3 / 2) (3 / 4) := by
    rw [isNatMomentFeasible_iff, natMomentLowerBound_def, hfloor]; norm_num
  exact adanTwoMomentMeasure_regime_witness hfeas (by rw [adanDispersion_def]; norm_num)

private theorem isNatMomentFeasible_witness_poisson :
    IsNatMomentFeasible 1 1 ∧
      adanDispersion 1 1 = 0 ∧
      ∫ n : ℕ, (n : ℝ) ∂(adanTwoMomentMeasure 1 1) = 1 ∧
      Var[fun n : ℕ ↦ (n : ℝ); adanTwoMomentMeasure 1 1] = 1 := by
  have hfeas : IsNatMomentFeasible 1 1 := by
    rw [isNatMomentFeasible_iff, natMomentLowerBound_def]; norm_num
  exact adanTwoMomentMeasure_regime_witness hfeas (by rw [adanDispersion_def]; norm_num)

private theorem isNatMomentFeasible_witness_negBin_boundary :
    IsNatMomentFeasible 2 3 ∧
      adanDispersion 2 3 = 1 / 4 ∧
      ∫ n : ℕ, (n : ℝ) ∂(adanTwoMomentMeasure 2 3) = 2 ∧
      Var[fun n : ℕ ↦ (n : ℝ); adanTwoMomentMeasure 2 3] = 3 := by
  have hfeas : IsNatMomentFeasible 2 3 := by
    rw [isNatMomentFeasible_iff, natMomentLowerBound_def]; norm_num
  exact adanTwoMomentMeasure_regime_witness hfeas (by rw [adanDispersion_def]; norm_num)

private theorem isNatMomentFeasible_witness_negBin_interior :
    IsNatMomentFeasible 2 (7 / 2) ∧
      adanDispersion 2 (7 / 2) = 3 / 8 ∧
      ∫ n : ℕ, (n : ℝ) ∂(adanTwoMomentMeasure 2 (7 / 2)) = 2 ∧
      Var[fun n : ℕ ↦ (n : ℝ); adanTwoMomentMeasure 2 (7 / 2)] = 7 / 2 := by
  have hfeas : IsNatMomentFeasible 2 (7 / 2) := by
    rw [isNatMomentFeasible_iff, natMomentLowerBound_def]; norm_num
  exact adanTwoMomentMeasure_regime_witness hfeas (by rw [adanDispersion_def]; norm_num)

private theorem isNatMomentFeasible_witness_geometric :
    IsNatMomentFeasible 2 10 ∧
      adanDispersion 2 10 = 2 ∧
      ∫ n : ℕ, (n : ℝ) ∂(adanTwoMomentMeasure 2 10) = 2 ∧
      Var[fun n : ℕ ↦ (n : ℝ); adanTwoMomentMeasure 2 10] = 10 := by
  have hfeas : IsNatMomentFeasible 2 10 := by
    rw [isNatMomentFeasible_iff, natMomentLowerBound_def]; norm_num
  exact adanTwoMomentMeasure_regime_witness hfeas (by rw [adanDispersion_def]; norm_num)

end PaperLib.ProbabilityTheory

end

end
