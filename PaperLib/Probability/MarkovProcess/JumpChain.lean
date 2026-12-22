/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.MarkovProcess.MatrixUniformization
public import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic
public import TauCeti.Probability.Process.MarkovChain
public import TauCeti.Probability.Renewal.Exponential.Basic

import TauCeti.Probability.Renewal.Exponential.Independence
import TauCeti.Probability.Renewal.Restart.Exponential

/-!
# Right-Constant Jump Processes, Uniformized Pure-Jump Construction, and Two-State Semigroups

Finite-state continuous-time Markov jump processes via right-constant sample paths and finite
cylinder masses, Poisson uniformized pure-jump constructions from discrete Markov chains and
exponential renewal counts, exact two-state generator semigroups, and `[Nontrivial]` witnesses:

1. **Right-constant paths, cylinder masses, and `ProbabilityTheory.IsMarkovJumpProcess`**:
   `ProbabilityTheory.IsRightConstantPath`, `ProbabilityTheory.ctmcCylinderMass`,
   `ProbabilityTheory.IsMarkovJumpProcess`, marginal probability and expectation laws,
   almost-everywhere congruence, finite state-space equivalence equivariance, and the first-sojourn
   holding-time law `ProbabilityTheory.IsMarkovJumpProcess.prob_forall_mem_Icc_eq_exp_diag`.
2. **Uniformized pure-jump construction**: `Matrix.uniformizedRowStochastic`,
   `ProbabilityTheory.uniformizedJumpProcess`,
   `ProbabilityTheory.isMarkovJumpProcess_uniformized_of_poisson`,
   `ProbabilityTheory.hasIndepIncrements_renewalCountNat_of_expMeasure`, and
   `ProbabilityTheory.isMarkovJumpProcess_uniformized_of_expMeasure`.
3. **Closed-form two-state Markov jump generator and semigroup (`Fin 2`)**:
   `Matrix.twoStateGenerator`, `Matrix.isMarkovGenerator_twoStateGenerator`,
   `Matrix.twoStateGenerator_one_one_eq_flipGeneratorFinTwo`,
   `Matrix.exp_smul_twoStateGenerator`, and `Matrix.uniformizedChain_twoStateGenerator_pow`.
4. **Domain-authentic `[Nontrivial]` witnesses**: canonical asymmetric two-state Markov jump
   process on `(ℕ → ℝ) × (ℕ → Fin 2)` and negative / sharpness witnesses on `Fin 2`.

## Main declarations

* `ProbabilityTheory.IsRightConstantPath`, `ProbabilityTheory.ctmcCylinderMass`,
  `ProbabilityTheory.IsMarkovJumpProcess`, `ProbabilityTheory.IsMarkovJumpProcess.prob_eval_eq`,
  `ProbabilityTheory.IsMarkovJumpProcess.probReal_eval_eq`,
  `ProbabilityTheory.IsMarkovJumpProcess.hasLaw_eval`,
  `ProbabilityTheory.IsMarkovJumpProcess.integral_eval_eq`,
  `ProbabilityTheory.IsMarkovJumpProcess.congr`, `ProbabilityTheory.IsMarkovJumpProcess.comp_equiv`,
  `ProbabilityTheory.IsMarkovJumpProcess.prob_forall_mem_Icc_eq_exp_diag`.
* `Matrix.uniformizedRowStochastic`, `ProbabilityTheory.uniformizedJumpProcess`,
  `ProbabilityTheory.isMarkovJumpProcess_uniformized_of_poisson`,
  `ProbabilityTheory.hasIndepIncrements_renewalCountNat_of_expMeasure`,
  `ProbabilityTheory.isMarkovJumpProcess_uniformized_of_expMeasure`.
* `Matrix.twoStateGenerator`, `Matrix.isMarkovGenerator_twoStateGenerator`,
  `Matrix.twoStateGenerator_one_one_eq_flipGeneratorFinTwo`,
  `Matrix.exp_smul_twoStateGenerator`, `Matrix.uniformizedChain_twoStateGenerator_pow`.
* `ProbabilityTheory.twoStateJumpMeasure`, `ProbabilityTheory.twoStateJumpProcess`,
  `ProbabilityTheory.isMarkovJumpProcess_twoStateJumpProcess`,
  `ProbabilityTheory.not_isMarkovJumpProcess_stepFinTwo`.

## References

* Guy Latouche, Giang T. Nguyen, Oscar Peralta, *Strong convergence to two-dimensional
  alternating Brownian motion processes*, arXiv:1910.06495 (2019) (source licensed under CC BY
  4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Matrix NNReal Topology

/-! ### 1. Right-constant paths, cylinder masses, and `IsMarkovJumpProcess` -/

namespace ProbabilityTheory

section RightConstantPath
variable {S : Type*}

/-- A trajectory `x : ℝ≥0 → S` is right-constant if at every `t ≥ 0` it equals `x t` on some
half-open interval `[t, t + δ)` (`δ > 0`). -/
def IsRightConstantPath (x : ℝ≥0 → S) : Prop :=
  ∀ t : ℝ≥0, ∃ δ : ℝ≥0, 0 < δ ∧ ∀ s ∈ Set.Ico t (t + δ), x s = x t

/-- Definitional expansion of `ProbabilityTheory.IsRightConstantPath`. -/
theorem isRightConstantPath_def (x : ℝ≥0 → S) :
    IsRightConstantPath x ↔
      ∀ t : ℝ≥0, ∃ δ : ℝ≥0, 0 < δ ∧ ∀ s ∈ Set.Ico t (t + δ), x s = x t := Iff.rfl

/-- Characterization of `ProbabilityTheory.IsRightConstantPath`. -/
@[simp, grind =]
theorem isRightConstantPath_iff {x : ℝ≥0 → S} :
    IsRightConstantPath x ↔
      ∀ t : ℝ≥0, ∃ δ : ℝ≥0, 0 < δ ∧ ∀ s ∈ Set.Ico t (t + δ), x s = x t := Iff.rfl

/-- Every constant trajectory on `ℝ≥0` is right-constant. -/
theorem isRightConstantPath_const (c : S) : IsRightConstantPath (fun _ : ℝ≥0 ↦ c) :=
  fun _ ↦ ⟨1, one_pos, fun _ _ ↦ rfl⟩

/-- Post-composition by any map preserves `ProbabilityTheory.IsRightConstantPath`. -/
theorem IsRightConstantPath.comp {S' : Type*} {x : ℝ≥0 → S} (hx : IsRightConstantPath x)
    (f : S → S') : IsRightConstantPath (fun t ↦ f (x t)) := fun t ↦
  let ⟨δ, hδ, hc⟩ := hx t; ⟨δ, hδ, fun s hs ↦ congrArg f (hc s hs)⟩

/-- Every sample path of `renewalCountNat T · ω` is right-constant on `ℝ≥0`. -/
theorem isRightConstantPath_renewalCountNat {Ω : Type*} (T : ℕ → Ω → ℝ≥0) (ω : Ω) :
    IsRightConstantPath (fun t ↦ TauCeti.Probability.renewalCountNat T t ω) := by
  intro t
  obtain ⟨b, htb, hb⟩ := mem_nhdsGE_iff_exists_Ico_subset.mp
    (TauCeti.Probability.eventually_renewalCountNat_eq_nhdsGE T t ω)
  exact ⟨b - t, tsub_pos_of_lt htb, fun s hs ↦
    hb ⟨hs.1, hs.2.trans_le (add_tsub_cancel_of_le (a := t) (b := b) htb.le).le⟩⟩

private lemma eq_const_on_Icc_of_forall_dyadic {x : ℝ≥0 → S} (hx : IsRightConstantPath x)
    {t : ℝ≥0} (ht : 0 < t) {i : S}
    (hdyad : ∀ (n : ℕ) (k : Fin (2 ^ n + 1)), x ((k : ℕ) * (t / (2 ^ n : ℝ≥0))) = i) :
    ∀ s ∈ Set.Icc (0 : ℝ≥0) t, x s = i := by
  intro s hs
  rcases eq_or_lt_of_le hs.2 with rfl | hst
  · simpa using hdyad 0 ⟨1, by decide⟩
  · obtain ⟨δ, hδ, hconst⟩ := hx s
    have hpow : Tendsto (fun n : ℕ ↦ ((2 : ℝ≥0)⁻¹) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
    have htend : Tendsto (fun n : ℕ ↦ t / (2 ^ n : ℝ≥0)) atTop (𝓝 0) := by
      simpa only [mul_zero, div_eq_mul_inv, inv_pow] using tendsto_const_nhds.mul hpow
    obtain ⟨n, hn⟩ := (htend.eventually (gt_mem_nhds hδ)).exists
    set h : ℝ≥0 := t / (2 ^ n : ℝ≥0)
    have hhpos : 0 < h := div_pos ht (by positivity)
    have hlt : s / h < ((2 ^ n : ℕ) : ℝ≥0) := by
      rw [div_lt_iff₀ hhpos, Nat.cast_pow, Nat.cast_ofNat, mul_div_cancel₀ t (by positivity)]
      exact hst
    have hm_lt : ⌊s / h⌋₊ < 2 ^ n := (Nat.floor_lt zero_le).mpr hlt
    have hmem : ((⌊s / h⌋₊ + 1 : ℕ) : ℝ≥0) * h ∈ Set.Ico s (s + δ) := by
      refine ⟨(div_le_iff₀ hhpos).mp (by exact_mod_cast (Nat.lt_floor_add_one (s / h)).le), ?_⟩
      push_cast; rw [add_mul, one_mul]
      exact (add_le_add_left ((le_div_iff₀ hhpos).mp (Nat.floor_le zero_le)) h).trans_lt
        (add_lt_add_right hn s)
    exact (hconst _ hmem).symm.trans (hdyad n ⟨⌊s / h⌋₊ + 1, Nat.add_lt_add_right hm_lt 1⟩)
end RightConstantPath

section CylinderMass

/-- Finite-dimensional cylinder mass of a continuous-time Markov jump process with initial measure
`ν` and generator `Q` along time grid `t : Fin (m + 1) → ℝ≥0` and states `s : Fin (m + 1) → S`. -/
noncomputable def ctmcCylinderMass {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S]
    (ν : Measure S) (Q : Matrix S S ℝ) {m : ℕ} (t : Fin (m + 1) → ℝ≥0) (s : Fin (m + 1) → S) :
    ℝ≥0∞ :=
  (∑ i₀ : S, ν {i₀} * ENNReal.ofReal (NormedSpace.exp ((t 0 : ℝ) • Q) i₀ (s 0))) *
    ∏ k : Fin m, ENNReal.ofReal
      (NormedSpace.exp (((t k.succ : ℝ) - t k.castSucc) • Q) (s k.castSucc) (s k.succ))

/-- Definitional expansion of `ProbabilityTheory.ctmcCylinderMass`. -/
theorem ctmcCylinderMass_def {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S]
    (ν : Measure S) (Q : Matrix S S ℝ) {m : ℕ} (t : Fin (m + 1) → ℝ≥0) (s : Fin (m + 1) → S) :
    ctmcCylinderMass ν Q t s =
      (∑ i₀ : S, ν {i₀} * ENNReal.ofReal (NormedSpace.exp ((t 0 : ℝ) • Q) i₀ (s 0))) *
        ∏ k : Fin m, ENNReal.ofReal
          (NormedSpace.exp (((t k.succ : ℝ) - t k.castSucc) • Q) (s k.castSucc) (s k.succ)) := rfl

/-- When `t 0 = 0`, `ctmcCylinderMass` simplifies its initial factor to `ν {s 0}`. -/
theorem ctmcCylinderMass_zero_head {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S]
    (ν : Measure S) (Q : Matrix S S ℝ) {m : ℕ} {t : Fin (m + 1) → ℝ≥0} (ht0 : t 0 = 0)
    (s : Fin (m + 1) → S) :
    ctmcCylinderMass ν Q t s = ν {s 0} * ∏ k : Fin m, ENNReal.ofReal
      (NormedSpace.exp (((t k.succ : ℝ) - t k.castSucc) • Q) (s k.castSucc) (s k.succ)) := by
  rw [ctmcCylinderMass_def, ht0]
  have hhead : (∑ i₀ : S,
      ν {i₀} * ENNReal.ofReal (NormedSpace.exp (((0 : ℝ≥0) : ℝ) • Q) i₀ (s 0))) = ν {s 0} := by
    simp only [NNReal.coe_zero, zero_smul, NormedSpace.exp_zero, Matrix.one_apply]
    rw [Finset.sum_eq_single (s 0) (fun i₀ _ hi₀ ↦ by simp [hi₀]) (by simp)]; simp
  rw [hhead]

/-- Single-time specialization (`m = 0`) of `ProbabilityTheory.ctmcCylinderMass`. -/
theorem ctmcCylinderMass_fin_one {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S]
    (ν : Measure S) (Q : Matrix S S ℝ) (t : Fin 1 → ℝ≥0) (s : Fin 1 → S) :
    ctmcCylinderMass ν Q t s =
      ∑ i₀ : S, ν {i₀} * ENNReal.ofReal (NormedSpace.exp ((t 0 : ℝ) • Q) i₀ (s 0)) := by
  simp [ctmcCylinderMass_def]

private theorem exp_smul_reindex {S S' : Type*} [Fintype S] [DecidableEq S] [Fintype S']
    [DecidableEq S'] (e : S ≃ S') (Q : Matrix S S ℝ) (r : ℝ) :
    NormedSpace.exp (r • Q.reindex e e) = (NormedSpace.exp (r • Q)).reindex e e := by
  open scoped Matrix.Norms.Operator in
  let φ : Matrix S S ℝ ≃ₐ[ℝ] Matrix S' S' ℝ := Matrix.reindexAlgEquiv ℝ ℝ e
  open scoped Matrix.Norms.Operator in
  have hmap := NormedSpace.map_exp φ.toRingHom φ.toLinearMap.continuous_of_finiteDimensional (r • Q)
  have hsmul : φ (r • Q) = r • Q.reindex e e := map_smul φ r Q
  change NormedSpace.exp (r • Q.reindex e e) = φ (NormedSpace.exp (r • Q))
  rw [← hsmul]; exact hmap.symm

/-- `ProbabilityTheory.ctmcCylinderMass` is invariant under bijection reindexing `e : S ≃ S'`. -/
theorem ctmcCylinderMass_reindex {S S' : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S]
    [MeasurableSingletonClass S] [Fintype S'] [DecidableEq S'] [MeasurableSpace S']
    [MeasurableSingletonClass S'] (e : S ≃ S') (ν : Measure S) (Q : Matrix S S ℝ) {m : ℕ}
    (t : Fin (m + 1) → ℝ≥0) (s : Fin (m + 1) → S) :
    ctmcCylinderMass (ν.map e) (Q.reindex e e) t (fun i ↦ e (s i)) =
      ctmcCylinderMass ν Q t s := by
  rw [ctmcCylinderMass_def, ctmcCylinderMass_def]; congr 1
  · refine Fintype.sum_equiv e.symm _ _ fun i₀' ↦ ?_
    have hpre : (e ⁻¹' {i₀'} : Set S) = {e.symm i₀'} := by ext x; simp [e.eq_symm_apply]
    rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton i₀'), hpre,
      exp_smul_reindex, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
  · refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [exp_smul_reindex, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      Equiv.symm_apply_apply]
end CylinderMass

section MarkovJumpProcess

/-- A process `X : ℝ≥0 → Ω → S` on `(Ω, P)` is a finite-state **Markov jump process** with
initial law `ν` and generator `Q` if `P` and `ν` are probability measures, `Q` is a Markov
generator, each `X t` is measurable, `P`-a.e. sample path is right-constant, and monotone
cylinder events match `ctmcCylinderMass ν Q`. -/
def IsMarkovJumpProcess {Ω S : Type*} [MeasurableSpace Ω] [Fintype S] [DecidableEq S]
    [MeasurableSpace S] (P : Measure Ω) (X : ℝ≥0 → Ω → S) (ν : Measure S)
    (Q : Matrix S S ℝ) : Prop :=
  IsProbabilityMeasure P ∧ IsProbabilityMeasure ν ∧ Q.IsMarkovGenerator ∧
    (∀ t : ℝ≥0, Measurable (X t)) ∧ (∀ᵐ ω ∂P, IsRightConstantPath (X · ω)) ∧
    (∀ (m : ℕ) (t : Fin (m + 1) → ℝ≥0), Monotone t → ∀ s : Fin (m + 1) → S,
      P {ω | ∀ i, X (t i) ω = s i} = ctmcCylinderMass ν Q t s)

section CoreAPI
variable {Ω S : Type*} [MeasurableSpace Ω] [Fintype S] [DecidableEq S] [MeasurableSpace S]
  {P : Measure Ω} {X : ℝ≥0 → Ω → S} {ν : Measure S} {Q : Matrix S S ℝ}

/-- Definitional expansion of `ProbabilityTheory.IsMarkovJumpProcess`. -/
theorem isMarkovJumpProcess_def (P : Measure Ω) (X : ℝ≥0 → Ω → S) (ν : Measure S)
    (Q : Matrix S S ℝ) :
    IsMarkovJumpProcess P X ν Q ↔
      IsProbabilityMeasure P ∧ IsProbabilityMeasure ν ∧ Q.IsMarkovGenerator ∧
        (∀ t : ℝ≥0, Measurable (X t)) ∧ (∀ᵐ ω ∂P, IsRightConstantPath (X · ω)) ∧
        (∀ (m : ℕ) (t : Fin (m + 1) → ℝ≥0), Monotone t → ∀ s : Fin (m + 1) → S,
          P {ω | ∀ i, X (t i) ω = s i} = ctmcCylinderMass ν Q t s) := Iff.rfl

/-- Unfolding characterization of `ProbabilityTheory.IsMarkovJumpProcess`. -/
@[simp, grind =]
theorem isMarkovJumpProcess_iff :
    IsMarkovJumpProcess P X ν Q ↔
      IsProbabilityMeasure P ∧ IsProbabilityMeasure ν ∧ Q.IsMarkovGenerator ∧
        (∀ t : ℝ≥0, Measurable (X t)) ∧ (∀ᵐ ω ∂P, IsRightConstantPath (X · ω)) ∧
        (∀ (m : ℕ) (t : Fin (m + 1) → ℝ≥0), Monotone t → ∀ s : Fin (m + 1) → S,
          P {ω | ∀ i, X (t i) ω = s i} = ctmcCylinderMass ν Q t s) := Iff.rfl

/-- The ambient measure `P` of a Markov jump process is a probability measure. -/
theorem IsMarkovJumpProcess.isProbabilityMeasure (hX : IsMarkovJumpProcess P X ν Q) :
    IsProbabilityMeasure P := hX.1

/-- The initial law `ν` of a Markov jump process is a probability measure. -/
theorem IsMarkovJumpProcess.isProbabilityMeasure_init (hX : IsMarkovJumpProcess P X ν Q) :
    IsProbabilityMeasure ν := hX.2.1

/-- The rate matrix `Q` of a Markov jump process is a Markov generator. -/
theorem IsMarkovJumpProcess.isMarkovGenerator (hX : IsMarkovJumpProcess P X ν Q) :
    Q.IsMarkovGenerator := hX.2.2.1

/-- Every time evaluation `X t` of a Markov jump process is measurable. -/
theorem IsMarkovJumpProcess.measurable_eval (hX : IsMarkovJumpProcess P X ν Q) (t : ℝ≥0) :
    Measurable (X t) := hX.2.2.2.1 t

/-- Almost every sample path of a Markov jump process is right-constant. -/
theorem IsMarkovJumpProcess.ae_isRightConstantPath (hX : IsMarkovJumpProcess P X ν Q) :
    ∀ᵐ ω ∂P, IsRightConstantPath (X · ω) := hX.2.2.2.2.1

/-- Finite-dimensional cylinder probabilities of a Markov jump process match `ctmcCylinderMass`. -/
theorem IsMarkovJumpProcess.prob_cylinder_eq (hX : IsMarkovJumpProcess P X ν Q) (m : ℕ)
    (t : Fin (m + 1) → ℝ≥0) (ht : Monotone t) (s : Fin (m + 1) → S) :
    P {ω | ∀ i, X (t i) ω = s i} = ctmcCylinderMass ν Q t s := hX.2.2.2.2.2 m t ht s

/-- One-dimensional marginal probability `P {ω | X t ω = j}` in `ℝ≥0∞`. -/
theorem IsMarkovJumpProcess.prob_eval_eq (hX : IsMarkovJumpProcess P X ν Q) (t : ℝ≥0) (j : S) :
    P {ω | X t ω = j} =
      ∑ i₀ : S, ν {i₀} * ENNReal.ofReal (NormedSpace.exp ((t : ℝ) • Q) i₀ j) := by
  have hcyl := hX.prob_cylinder_eq 0 (fun _ ↦ t) monotone_const (fun _ ↦ j)
  rw [ctmcCylinderMass_fin_one] at hcyl; simpa using hcyl

/-- At time `0`, `P {ω | X 0 ω = j} = ν {j}`. -/
theorem IsMarkovJumpProcess.prob_eval_zero_eq_init (hX : IsMarkovJumpProcess P X ν Q) (j : S) :
    P {ω | X 0 ω = j} = ν {j} := by
  have hcyl := hX.prob_cylinder_eq 0 (fun _ ↦ 0) monotone_const (fun _ ↦ j)
  rw [ctmcCylinderMass_zero_head ν Q rfl (fun _ ↦ j)] at hcyl; simpa using hcyl

/-- One-dimensional marginal probability `P.real {ω | X t ω = j}` in `ℝ`. -/
theorem IsMarkovJumpProcess.probReal_eval_eq (hX : IsMarkovJumpProcess P X ν Q) (t : ℝ≥0)
    (j : S) :
    P.real {ω | X t ω = j} = ∑ i₀ : S, ν.real {i₀} * NormedSpace.exp ((t : ℝ) • Q) i₀ j := by
  have := hX.isProbabilityMeasure_init
  rw [measureReal_def, hX.prob_eval_eq t j, ENNReal.toReal_sum fun i₀ _ ↦
    ENNReal.mul_ne_top (measure_ne_top ν {i₀}) ENNReal.ofReal_ne_top]
  refine Finset.sum_congr rfl fun i₀ _ ↦ ?_
  have hnn := (Matrix.isStochasticMatrix_exp_smul hX.isMarkovGenerator t.coe_nonneg).nonneg i₀ j
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hnn, measureReal_def]

/-- Row-vector form of the time-`t` marginal probability of a Markov jump process. -/
theorem IsMarkovJumpProcess.probReal_eval_eq_vecMul (hX : IsMarkovJumpProcess P X ν Q) (t : ℝ≥0)
    (j : S) :
    P.real {ω | X t ω = j} = ((fun i₀ ↦ ν.real {i₀}) ᵥ* NormedSpace.exp ((t : ℝ) • Q)) j := by
  simpa only [Matrix.vecMul, dotProduct] using hX.probReal_eval_eq t j

/-- Congruence of `IsMarkovJumpProcess` under a.e. equality for a measurable, a.s. right-constant
modification `Y`. -/
theorem IsMarkovJumpProcess.congr (hX : IsMarkovJumpProcess P X ν Q) {Y : ℝ≥0 → Ω → S}
    (hY_meas : ∀ t : ℝ≥0, Measurable (Y t))
    (hY_rc : ∀ᵐ ω ∂P, IsRightConstantPath (Y · ω)) (hae : ∀ t : ℝ≥0, X t =ᵐ[P] Y t) :
    IsMarkovJumpProcess P Y ν Q := by
  refine ⟨hX.isProbabilityMeasure, hX.isProbabilityMeasure_init, hX.isMarkovGenerator,
    hY_meas, hY_rc, fun m t ht s ↦ ?_⟩
  have hset : ({ω | ∀ i, Y (t i) ω = s i} : Set Ω) =ᵐ[P] {ω | ∀ i, X (t i) ω = s i} := by
    filter_upwards [ae_all_iff.mpr fun i ↦ hae (t i)] with ω hω
    exact forall_congr' fun i ↦ by rw [hω i]
  rw [measure_congr hset]; exact hX.prob_cylinder_eq m t ht s
end CoreAPI

section ExpStochastic
variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Row-stochastic `ℝ≥0` transition matrix of `NormedSpace.exp ((t : ℝ) • Q)` for `t ≥ 0`. -/
noncomputable def _root_.Matrix.expSmulRowStochastic {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator)
    (t : ℝ≥0) : Matrix.rowStochastic ℝ≥0 S :=
  let M : Matrix S S ℝ≥0 := fun i j ↦ ⟨NormedSpace.exp ((t : ℝ) • Q) i j,
      (Matrix.isStochasticMatrix_exp_smul hQ t.coe_nonneg).nonneg i j⟩
  ⟨M, (Matrix.mem_rowStochastic_iff_sum).mpr ⟨fun _ _ ↦ zero_le, fun i ↦ by
      apply NNReal.coe_injective; change ((∑ j : S, M i j : ℝ≥0) : ℝ) = 1; rw [NNReal.coe_sum]
      exact (Matrix.isStochasticMatrix_exp_smul hQ t.coe_nonneg).row_sum i⟩⟩

/-- Entrywise evaluation of `Matrix.expSmulRowStochastic`. -/
@[simp, grind =]
theorem _root_.Matrix.expSmulRowStochastic_val_apply {Q : Matrix S S ℝ}
    (hQ : Q.IsMarkovGenerator) (t : ℝ≥0) (i j : S) :
    ((Matrix.expSmulRowStochastic hQ t).val i j : ℝ) = NormedSpace.exp ((t : ℝ) • Q) i j := rfl
end ExpStochastic

section DiscreteAndHolding
variable {Ω S : Type*} [MeasurableSpace Ω] [Fintype S] [DecidableEq S] [MeasurableSpace S]
  [MeasurableSingletonClass S] {P : Measure Ω} {X : ℝ≥0 → Ω → S} {ν : Measure S}
  {Q : Matrix S S ℝ}

private lemma measurableSet_forall_eq {α β κ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass β] [Finite κ] {f : κ → α → β} (hf : ∀ k, Measurable (f k))
    (s : κ → β) : MeasurableSet {ω : α | ∀ k : κ, f k ω = s k} := by
  have heq : {ω : α | ∀ k : κ, f k ω = s k} = ⋂ k : κ, f k ⁻¹' {s k} := by ext; simp
  rw [heq]; exact MeasurableSet.iInter fun k ↦ (hf k) (measurableSet_singleton (s k))

/-- Time-`t` marginal distribution of a Markov jump process as a `HasLaw` statement. -/
theorem IsMarkovJumpProcess.hasLaw_eval (hX : IsMarkovJumpProcess P X ν Q) (t : ℝ≥0) :
    HasLaw (X t)
      ((Matrix.rowStochastic.toKernel (Matrix.expSmulRowStochastic hX.isMarkovGenerator t)) ∘ₘ ν)
      P := by
  have := hX.isProbabilityMeasure; have := hX.isProbabilityMeasure_init
  refine ⟨(hX.measurable_eval t).aemeasurable, Measure.ext_of_singleton fun j ↦ ?_⟩
  rw [Measure.map_apply (hX.measurable_eval t) (measurableSet_singleton j),
    Measure.bind_apply (measurableSet_singleton j) (Kernel.aemeasurable _), lintegral_fintype]
  change P {ω | X t ω = j} = _; rw [hX.prob_eval_eq t j]
  refine Finset.sum_congr rfl fun i₀ _ ↦ ?_
  rw [Matrix.rowStochastic.toKernel_apply_singleton, mul_comm]
  congr 1; exact ENNReal.ofReal_eq_coe_nnreal _

/-- Expectation of any observable `f : S → ℝ` along a Markov jump process at time `t`. -/
theorem IsMarkovJumpProcess.integral_eval_eq (hX : IsMarkovJumpProcess P X ν Q) (t : ℝ≥0)
    (f : S → ℝ) :
    ∫ ω, f (X t ω) ∂P =
      ∑ j : S, ((fun i₀ ↦ ν.real {i₀}) ᵥ* NormedSpace.exp ((t : ℝ) • Q)) j * f j := by
  have := hX.isProbabilityMeasure
  have hdecomp (ω : Ω) : f (X t ω) = ∑ j : S, Set.indicator (X t ⁻¹' {j}) (fun _ ↦ f j) ω := by
    rw [Finset.sum_eq_single (X t ω) (fun c _ hc ↦ Set.indicator_of_notMem (by simp [Ne.symm hc]) _)
      (by simp)]; simp
  have hint : ∀ j ∈ (Finset.univ : Finset S),
      Integrable (Set.indicator (X t ⁻¹' {j}) (fun _ ↦ f j)) P := fun j _ ↦
    (integrable_const (f j)).indicator ((hX.measurable_eval t) (measurableSet_singleton j))
  simp_rw [hdecomp]; rw [integral_finsetSum _ hint]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_indicator ((hX.measurable_eval t) (measurableSet_singleton j)),
    setIntegral_const, smul_eq_mul, ← hX.probReal_eval_eq_vecMul t j]; rfl

/-- Equivariance of `ProbabilityTheory.IsMarkovJumpProcess` under a bijection `e : S ≃ S'`. -/
theorem IsMarkovJumpProcess.comp_equiv {S' : Type*} [Fintype S'] [DecidableEq S']
    [MeasurableSpace S'] [MeasurableSingletonClass S'] (hX : IsMarkovJumpProcess P X ν Q)
    (e : S ≃ S') :
    IsMarkovJumpProcess P (fun t ω ↦ e (X t ω)) (ν.map e) (Q.reindex e e) := by
  have := hX.isProbabilityMeasure_init
  have hQ' : (Q.reindex e e).IsMarkovGenerator := by
    rw [Matrix.isMarkovGenerator_iff, Matrix.isMetzler_iff]
    refine ⟨fun i' j' hij' ↦ ?_, fun i' ↦ ?_⟩
    · rw [Matrix.reindex_apply, Matrix.submatrix_apply]
      exact hX.isMarkovGenerator.offDiag (fun heq ↦ hij' (e.symm.injective heq))
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
      rw [Fintype.sum_equiv e.symm _ (fun j ↦ Q (e.symm i') j) (fun _ ↦ rfl)]
      exact hX.isMarkovGenerator.row_sum (e.symm i')
  refine ⟨hX.isProbabilityMeasure,
    (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr inferInstance,
    hQ', fun t ↦ Measurable.of_discrete.comp (hX.measurable_eval t), ?_, fun m t ht s' ↦ ?_⟩
  · filter_upwards [hX.ae_isRightConstantPath] with ω hω; exact hω.comp e
  · have hset : {ω | ∀ i, e (X (t i) ω) = s' i} = {ω | ∀ i, X (t i) ω = e.symm (s' i)} := by
      ext ω; simp [e.eq_symm_apply]
    rw [hset, hX.prob_cylinder_eq m t ht (fun i ↦ e.symm (s' i)),
      ← ctmcCylinderMass_reindex e ν Q t (fun i ↦ e.symm (s' i))]; simp

/-- **First-sojourn holding-time law**: started deterministically at `i` (`ν = Measure.dirac i`),
the probability that the process stays in `i` on `[0, t]` equals `exp (t * Q i i)`. -/
theorem IsMarkovJumpProcess.prob_forall_mem_Icc_eq_exp_diag {i : S}
    (hX : IsMarkovJumpProcess P X (Measure.dirac i) Q) (t : ℝ≥0) :
    P {ω | ∀ s ∈ Set.Icc (0 : ℝ≥0) t, X s ω = i} = ENNReal.ofReal (Real.exp ((t : ℝ) * Q i i)) := by
  have := hX.isProbabilityMeasure
  by_cases ht0 : t = 0
  · subst ht0
    have hset : {ω | ∀ s ∈ Set.Icc (0 : ℝ≥0) 0, X s ω = i} = {ω | X 0 ω = i} := by ext ω; simp
    rw [hset, hX.prob_eval_zero_eq_init i]; simp
  · have ht : 0 < t := pos_iff_ne_zero.mpr ht0
    let tGrid (n : ℕ) (k : Fin (2 ^ n + 1)) : ℝ≥0 := ((k : ℕ) : ℝ≥0) * (t / (2 ^ n : ℝ≥0))
    let B (n : ℕ) : Set Ω := {ω | ∀ k : Fin (2 ^ n + 1), X (tGrid n k) ω = i}
    have hB_meas (n : ℕ) : MeasurableSet (B n) :=
      measurableSet_forall_eq (fun k ↦ hX.measurable_eval (tGrid n k)) (fun _ ↦ i)
    have hB_anti : Antitone B := fun m n hmn ω hω k ↦ by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
      have hk_lt : 2 ^ d * (k : ℕ) < 2 ^ (m + d) + 1 := by
        have hk := Nat.lt_succ_iff.mp k.isLt; rw [pow_add, mul_comm (2 ^ m)]
        nlinarith [Nat.one_le_pow d 2 (by decide)]
      have hgrid : tGrid (m + d) ⟨2 ^ d * (k : ℕ), hk_lt⟩ = tGrid m k := by
        dsimp only [tGrid]; push_cast; rw [pow_add, mul_comm ((2 : ℝ≥0) ^ m) ((2 : ℝ≥0) ^ d)]
        have h2d : (2 : ℝ≥0) ^ d ≠ 0 := by positivity
        have h2m : (2 : ℝ≥0) ^ m ≠ 0 := by positivity
        field_simp
      exact hgrid ▸ hω ⟨2 ^ d * (k : ℕ), hk_lt⟩
    have hae : {ω | ∀ s ∈ Set.Icc (0 : ℝ≥0) t, X s ω = i} =ᵐ[P] ⋂ n, B n := by
      filter_upwards [hX.ae_isRightConstantPath] with ω hω
      refine ⟨fun hA ↦ Set.mem_iInter.mpr fun n k ↦ hA _ ⟨zero_le, ?_⟩, fun hmem s hs ↦
        eq_const_on_Icc_of_forall_dyadic hω ht (fun n k ↦ Set.mem_iInter.mp hmem n k) s hs⟩
      dsimp only [tGrid]
      calc ((k : ℕ) : ℝ≥0) * (t / (2 ^ n : ℝ≥0))
          ≤ ((2 ^ n : ℕ) : ℝ≥0) * (t / (2 ^ n : ℝ≥0)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.lt_succ_iff.mp k.isLt) zero_le
        _ = t := by push_cast; exact mul_div_cancel₀ t (by positivity)
    have hPB (n : ℕ) : P (B n) =
        ENNReal.ofReal ((NormedSpace.exp (((t : ℝ) / (2 ^ n : ℝ)) • Q) i i) ^ (2 ^ n)) := by
      have hcyl := hX.prob_cylinder_eq (2 ^ n) (tGrid n)
        (fun _ _ hab ↦ mul_le_mul_of_nonneg_right (by exact_mod_cast hab) zero_le) (fun _ ↦ i)
      rw [ctmcCylinderMass_zero_head _ _ (by simp [tGrid]) _,
        Measure.dirac_apply' _ (measurableSet_singleton i)] at hcyl
      simp only [Set.mem_singleton_iff, Set.indicator_of_mem, Pi.one_apply, one_mul] at hcyl
      have hstep (k : Fin (2 ^ n)) :
          (tGrid n k.succ : ℝ) - (tGrid n k.castSucc : ℝ) = (t : ℝ) / (2 ^ n : ℝ) := by
        simp only [tGrid, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_div, NNReal.coe_pow,
          NNReal.coe_ofNat, Fin.val_succ, Fin.val_castSucc]; push_cast; ring
      have hnn := (Matrix.isStochasticMatrix_exp_smul hX.isMarkovGenerator
        (div_nonneg t.coe_nonneg (pow_nonneg zero_le_two n))).nonneg i i
      change P (B n) = _; rw [hcyl]
      simp_rw [hstep, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.ofReal_pow hnn]
    have hlim_P := tendsto_measure_iInter_atTop (fun n ↦ (hB_meas n).nullMeasurableSet) hB_anti
      ⟨0, measure_ne_top P (B 0)⟩
    have ht_real : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
    let g (m : ℕ) : ℝ := NormedSpace.exp (((t : ℝ) / (m : ℝ)) • Q) i i - 1
    have hmg : Tendsto (fun m : ℕ ↦ (m : ℝ) * g m) atTop (𝓝 ((t : ℝ) * Q i i)) := by
      have hu : Tendsto (fun m : ℕ ↦ (t : ℝ) / (m : ℝ)) atTop (𝓝[≠] 0) :=
        tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop,
          (eventually_ge_atTop 1).mono fun m hm ↦
            div_ne_zero ht_real.ne' (Nat.cast_pos.mpr hm).ne'⟩
      have hderiv : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • Q) i i) (Q i i) 0 := by
        simpa using Matrix.hasDerivAt_exp_smul_apply Q i i (0 : ℝ)
      refine ((tendsto_const_nhds (x := (t : ℝ))).mul
        (hderiv.tendsto_slope_zero.comp hu)).congr'
          ((eventually_ge_atTop 1).mono fun m hm ↦ ?_)
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
      simp only [Function.comp_apply, zero_add, zero_smul, NormedSpace.exp_zero,
        Matrix.one_apply_eq, smul_eq_mul, inv_div, g]; field_simp
    have hpow2 : Tendsto (fun n : ℕ ↦
        (NormedSpace.exp (((t : ℝ) / (2 ^ n : ℝ)) • Q) i i) ^ (2 ^ n))
        atTop (𝓝 (Real.exp ((t : ℝ) * Q i i))) := by
      have h2_top : Tendsto (fun n : ℕ ↦ 2 ^ n) atTop atTop :=
        tendsto_atTop_mono (fun n ↦ (Nat.lt_pow_self (by norm_num : 1 < 2)).le) tendsto_id
      simpa only [Function.comp_def, g, add_sub_cancel, Nat.cast_pow, Nat.cast_ofNat] using
        (Real.tendsto_one_add_pow_exp_of_tendsto hmg).comp h2_top
    have hlim_R : Tendsto (fun n ↦ P (B n)) atTop
        (𝓝 (ENNReal.ofReal (Real.exp ((t : ℝ) * Q i i)))) := by
      simp_rw [hPB]; exact (ENNReal.continuous_ofReal.continuousAt.tendsto).comp hpow2
    rw [measure_congr hae]; exact tendsto_nhds_unique hlim_P hlim_R
end DiscreteAndHolding

end MarkovJumpProcess

end ProbabilityTheory

/-! ### 2. Uniformized pure-jump construction -/

namespace Matrix

/-- Row-stochastic `ℝ≥0` transition matrix of `uniformizedChain Q Λ` (`P_Λ = I + Λ⁻¹ • Q`). -/
noncomputable def uniformizedRowStochastic {S : Type*} [Fintype S] [DecidableEq S]
    {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) {Λ : ℝ} (hΛ : 0 < Λ)
    (hbound : ∀ i, departureRate Q i ≤ Λ) : Matrix.rowStochastic ℝ≥0 S :=
  let M : Matrix S S ℝ≥0 := fun i j ↦ ⟨uniformizedChain Q Λ i j,
      (isStochasticMatrix_uniformizedChain hQ hΛ hbound).nonneg i j⟩
  ⟨M, (Matrix.mem_rowStochastic_iff_sum).mpr ⟨fun _ _ ↦ zero_le, fun i ↦ by
      apply NNReal.coe_injective; change ((∑ j : S, M i j : ℝ≥0) : ℝ) = 1; rw [NNReal.coe_sum]
      exact (isStochasticMatrix_uniformizedChain hQ hΛ hbound).row_sum i⟩⟩

/-- Definitional expansion of `Matrix.uniformizedRowStochastic`. -/
theorem uniformizedRowStochastic_def {S : Type*} [Fintype S] [DecidableEq S]
    {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) {Λ : ℝ} (hΛ : 0 < Λ)
    (hbound : ∀ i, departureRate Q i ≤ Λ) :
    (uniformizedRowStochastic hQ hΛ hbound).val =
      fun i j ↦ ⟨uniformizedChain Q Λ i j,
        (isStochasticMatrix_uniformizedChain hQ hΛ hbound).nonneg i j⟩ := rfl

/-- Real-valued entrywise evaluation of `Matrix.uniformizedRowStochastic`. -/
@[simp, grind =]
theorem uniformizedRowStochastic_val_apply {S : Type*} [Fintype S] [DecidableEq S]
    {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) {Λ : ℝ} (hΛ : 0 < Λ)
    (hbound : ∀ i, departureRate Q i ≤ Λ) (i j : S) :
    ((uniformizedRowStochastic hQ hΛ hbound).val i j : ℝ) = uniformizedChain Q Λ i j := rfl

end Matrix

namespace ProbabilityTheory

section UniformizedJumpProcess

/-- Time-changed pure-jump process `X t ω = Y (N t ω) ω` driven by a chain `Y` and count `N`. -/
def uniformizedJumpProcess {Ω S : Type*} (Y : ℕ → Ω → S) (N : ℝ≥0 → Ω → ℕ)
    (t : ℝ≥0) (ω : Ω) : S := Y (N t ω) ω

/-- Definitional expansion of `ProbabilityTheory.uniformizedJumpProcess`. -/
theorem uniformizedJumpProcess_def {Ω S : Type*} (Y : ℕ → Ω → S) (N : ℝ≥0 → Ω → ℕ) :
    uniformizedJumpProcess Y N = fun t ω ↦ Y (N t ω) ω := rfl

/-- Pointwise evaluation of `ProbabilityTheory.uniformizedJumpProcess`. -/
@[simp, grind =]
theorem uniformizedJumpProcess_apply {Ω S : Type*} (Y : ℕ → Ω → S) (N : ℝ≥0 → Ω → ℕ)
    (t : ℝ≥0) (ω : Ω) : uniformizedJumpProcess Y N t ω = Y (N t ω) ω := rfl

/-- At time `0`, `uniformizedJumpProcess Y N 0 ω = Y 0 ω` whenever `N 0 ω = 0`. -/
theorem uniformizedJumpProcess_zero {Ω S : Type*} {Y : ℕ → Ω → S} {N : ℝ≥0 → Ω → ℕ} {ω : Ω}
    (h0 : N 0 ω = 0) : uniformizedJumpProcess Y N 0 ω = Y 0 ω := by
  rw [uniformizedJumpProcess_apply, h0]

/-- Measurability of `uniformizedJumpProcess Y N t` from coordinate measurability of `Y` and
`N t`. -/
theorem measurable_uniformizedJumpProcess {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {Y : ℕ → Ω → S} {N : ℝ≥0 → Ω → ℕ} (hY : ∀ n, Measurable (Y n)) {t : ℝ≥0}
    (hNt : Measurable (N t)) : Measurable (uniformizedJumpProcess Y N t) :=
  (measurable_pi_iff.mpr hY).eval_index hNt

/-- Pathwise right-constancy of `N · ω` transfers to `uniformizedJumpProcess Y N · ω`. -/
theorem isRightConstantPath_uniformizedJumpProcess {Ω S : Type*} {Y : ℕ → Ω → S}
    {N : ℝ≥0 → Ω → ℕ} {ω : Ω} (hN : IsRightConstantPath (N · ω)) :
    IsRightConstantPath (uniformizedJumpProcess Y N · ω) := hN.comp (fun n ↦ Y n ω)

private lemma markovChainLaw_prefix_inter_add_eq {S : Type*} [Finite S]
    [MeasurableSpace S] [MeasurableSingletonClass S] (ν : Measure S) [IsProbabilityMeasure ν]
    (κ : Kernel S S) [IsMarkovKernel κ] (K : ℕ) (z y : S)
    {A : Set (Fin (K + 1) → S)} (hA : MeasurableSet A) (hAz : ∀ w ∈ A, w (Fin.last K) = z) :
    ∀ d : ℕ,
      TauCeti.Probability.markovChainLaw ν κ
          {x : ℕ → S | (fun j : Fin (K + 1) ↦ x j.val) ∈ A ∧ x (K + d) = y} =
        TauCeti.Probability.markovChainLaw ν κ
            {x : ℕ → S | (fun j : Fin (K + 1) ↦ x j.val) ∈ A} * (κ ^ d) z {y}
  | 0 => by
    by_cases hyz : y = z
    · subst hyz
      have hset : {x : ℕ → S | (fun j : Fin (K + 1) ↦ x j.val) ∈ A ∧ x K = y} =
          {x : ℕ → S | (fun j : Fin (K + 1) ↦ x j.val) ∈ A} :=
        Set.ext fun x ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, hAz _ h⟩⟩
      simp only [Nat.add_zero]; rw [hset]; simp [Kernel.one_def, Kernel.id_apply]
    · have hset : {x : ℕ → S | (fun j : Fin (K + 1) ↦ x j.val) ∈ A ∧ x K = y} = ∅ := by
        ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        exact fun hx hxy ↦ hyz (hxy.symm.trans (hAz _ hx))
      simp only [Nat.add_zero]; rw [hset]; simp [Kernel.one_def, Kernel.id_apply, Ne.symm hyz]
  | d + 1 => by
    classical
    let _ : Fintype S := Fintype.ofFinite S
    let Pmc := TauCeti.Probability.markovChainLaw ν κ
    let slice (a : S) : Set (ℕ → S) :=
      {x : ℕ → S | ((fun j : Fin (K + 1) ↦ x j.val) ∈ A ∧ x (K + d) = a) ∧ x (K + d + 1) = y}
    have hsplit : {x : ℕ → S | (fun j : Fin (K + 1) ↦ x j.val) ∈ A ∧ x (K + (d + 1)) = y} =
        ⋃ a ∈ (Finset.univ : Finset S), slice a := by ext x; simp [slice, Nat.add_assoc]
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset S) slice := fun a _ b _ hab ↦
      Set.disjoint_left.mpr fun _ hxa hxb ↦ hab (hxa.1.2.symm.trans hxb.1.2)
    have hm_kd (a : S) :
        MeasurableSet {x : ℕ → S | (fun j : Fin (K + 1) ↦ x j.val) ∈ A ∧ x (K + d) = a} :=
      (hA.preimage (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.val)).inter
        ((measurable_pi_apply (K + d) : Measurable fun x : ℕ → S ↦ x (K + d))
          (measurableSet_singleton a))
    rw [hsplit, measure_biUnion_finset hdisj fun a _ ↦ (hm_kd a).inter
      ((measurable_pi_apply (K + d + 1) : Measurable fun x : ℕ → S ↦ x (K + d + 1))
        (measurableSet_singleton y))]
    have hstep (a : S) : Pmc (slice a) =
        Pmc {x : ℕ → S | (fun j : Fin (K + 1) ↦ x j.val) ∈ A} * ((κ ^ d) z {a} * κ a {y}) := by
      let A' : Set (Fin (K + d + 1) → S) :=
        {w | (fun j : Fin (K + 1) ↦ w ⟨j.val, by omega⟩) ∈ A ∧ w (Fin.last (K + d)) = a}
      have hA' : MeasurableSet A' := MeasurableSet.of_discrete
      have hpre : (fun x (i : Fin (K + d + 1)) ↦ x i.val) ⁻¹' A' =
          {x : ℕ → S | (fun j : Fin (K + 1) ↦ x j.val) ∈ A ∧ x (K + d) = a} := by ext; simp [A']
      have hprod_meas : Measurable
          (fun x : ℕ → S ↦ ((fun i : Fin (K + d + 1) ↦ x i.val), x (K + d + 1))) :=
        (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.val).prodMk
          (measurable_pi_apply (K + d + 1))
      have heval := congrArg (fun m : Measure ((Fin (K + d + 1) → S) × S) ↦ m (A' ×ˢ {y}))
        (TauCeti.Probability.markovChainLaw_map_prefix_succ_eq_compProd ν κ (K + d))
      rw [Measure.map_apply hprod_meas (hA'.prod (measurableSet_singleton y))] at heval
      have hcomp := TauCeti.Probability.prefixLaw_compProd_apply_prod (μ := Pmc)
        (X := fun n (x : ℕ → S) ↦ x n) (κ := κ) (fun n ↦ measurable_pi_apply n) (K + d)
        hA' (measurableSet_singleton y)
      rw [TauCeti.Probability.prefixLaw_def, TauCeti.Probability.blockLaw_def] at hcomp
      change Pmc (slice a) = _ at heval
      rw [heval, hcomp, hpre, setLIntegral_congr_fun (hm_kd a) (fun x hx ↦ by rw [hx.2]),
        setLIntegral_const, markovChainLaw_prefix_inter_add_eq ν κ K z a hA hAz d]; ring
    rw [Finset.sum_congr rfl fun a _ ↦ hstep a, ← Finset.mul_sum]; congr 1
    rw [add_comm d 1, Kernel.pow_add, pow_one,
      Kernel.comp_apply' κ (κ ^ d) z (measurableSet_singleton y), lintegral_fintype]
    exact (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _).symm

private lemma markovChainLaw_cylinder_eq {S : Type*} [Fintype S]
    [MeasurableSpace S] [MeasurableSingletonClass S] (ν : Measure S) [IsProbabilityMeasure ν]
    (κ : Kernel S S) [IsMarkovKernel κ] :
    ∀ (m : ℕ) (u : Fin (m + 1) → ℕ), Monotone u → ∀ s : Fin (m + 1) → S,
      TauCeti.Probability.markovChainLaw ν κ {x : ℕ → S | ∀ i, x (u i) = s i} =
        (∑ i₀ : S, ν {i₀} * (κ ^ u 0) i₀ {s 0}) *
          ∏ k : Fin m, (κ ^ (u k.succ - u k.castSucc)) (s k.castSucc) {s k.succ}
  | 0, u, _, s => by
    have hset : {x : ℕ → S | ∀ i : Fin 1, x (u i) = s i} = {x : ℕ → S | x (u 0) = s 0} :=
      Set.ext fun _ ↦ Fin.forall_fin_one
    rw [hset, Measure.markovChainLaw_setOf_apply_eq_comp ν κ (u 0) (s 0),
      Measure.bind_apply (measurableSet_singleton (s 0)) (Kernel.aemeasurable _), lintegral_fintype]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  | m + 1, u, hu, s => by
    let K : ℕ := u (Fin.last m).castSucc
    let d : ℕ := u (Fin.last (m + 1)) - K
    have hd_eq : K + d = u (Fin.last (m + 1)) :=
      Nat.add_sub_of_le (hu ((Fin.last m).castSucc_le_succ))
    let A : Set (Fin (K + 1) → S) := {w | ∀ i : Fin (m + 1), w ⟨u i.castSucc,
      Nat.lt_succ_of_le (hu (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last i)))⟩ = s i.castSucc}
    have hAz : ∀ w ∈ A, w (Fin.last K) = s (Fin.last m).castSucc := fun w hw ↦ hw (Fin.last m)
    have hsplit : {x : ℕ → S | ∀ i : Fin (m + 2), x (u i) = s i} =
        {x : ℕ → S | (fun j : Fin (K + 1) ↦ x j.val) ∈ A ∧ x (K + d) = s (Fin.last (m + 1))} := by
      ext x; simp only [Set.mem_ofPred_eq, A, hd_eq]
      exact ⟨fun h ↦ ⟨fun i ↦ h i.castSucc, h _⟩, fun ⟨h1, h2⟩ i ↦ Fin.lastCases h2 h1 i⟩
    have hbase : {x : ℕ → S | (fun j : Fin (K + 1) ↦ x j.val) ∈ A} =
        {x : ℕ → S | ∀ i : Fin (m + 1), x (u i.castSucc) = s i.castSucc} := by ext; simp [A]
    rw [hsplit, markovChainLaw_prefix_inter_add_eq ν κ K (s (Fin.last m).castSucc)
      (s (Fin.last (m + 1))) MeasurableSet.of_discrete hAz d, hbase,
      markovChainLaw_cylinder_eq ν κ m (fun i ↦ u i.castSucc)
        (fun _ _ hij ↦ hu (Fin.castSucc_le_castSucc_iff.mpr hij)) (fun i ↦ s i.castSucc),
      mul_assoc, Fin.prod_univ_castSucc]; rfl

private def cumCount {m : ℕ} (n₀ : ℕ) (d : Fin m → ℕ) (i : Fin (m + 1)) : ℕ :=
  n₀ + ∑ k : Fin m, if (k : ℕ) < (i : ℕ) then d k else 0

private lemma cumCount_zero {m : ℕ} (n₀ : ℕ) (d : Fin m → ℕ) : cumCount n₀ d 0 = n₀ := by
  simp [cumCount]

private lemma cumCount_succ {m : ℕ} (n₀ : ℕ) (d : Fin m → ℕ) (k : Fin m) :
    cumCount n₀ d k.succ = cumCount n₀ d k.castSucc + d k := by
  dsimp only [cumCount]; rw [add_assoc]; congr 1
  have hsplit : (fun j : Fin m ↦ if (j : ℕ) < (k.succ : ℕ) then d j else 0) = fun j : Fin m ↦
      (if (j : ℕ) < (k.castSucc : ℕ) then d j else 0) + (if j = k then d j else 0) := by
    ext j; simp only [Fin.val_succ, Fin.val_castSucc]
    by_cases hjk : j = k
    · subst hjk; simp
    · have hlt : (j : ℕ) < (k : ℕ) + 1 ↔ (j : ℕ) < (k : ℕ) := by
        have : (j : ℕ) ≠ (k : ℕ) := fun h ↦ hjk (Fin.ext h); omega
      simp [hjk, hlt]
  rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ k d,
    ite_eq_left (Finset.mem_univ k)]

private lemma monotone_cumCount {m : ℕ} (n₀ : ℕ) (d : Fin m → ℕ) : Monotone (cumCount n₀ d) :=
  Fin.monotone_iff_le_succ.mpr fun k ↦ by rw [cumCount_succ]; exact Nat.le_add_right _ _

private lemma tsum_prod_fin_nat :
    ∀ (m : ℕ) (h : Fin m → ℕ → ℝ≥0∞),
      (∑' d : Fin m → ℕ, ∏ k : Fin m, h k (d k)) = ∏ k : Fin m, ∑' n : ℕ, h k n
  | 0, _ => by simp
  | m + 1, h => by
    let e : ℕ × (Fin m → ℕ) ≃ (Fin (m + 1) → ℕ) :=
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℕ) 0).toEquiv.symm
    rw [← e.tsum_eq]
    have hprod (p : ℕ × (Fin m → ℕ)) :
        (∏ k : Fin (m + 1), h k (e p k)) = h 0 p.1 * ∏ k : Fin m, h k.succ (p.2 k) := by
      rw [Fin.prod_univ_succ]; simp [e, MeasurableEquiv.piFinSuccAbove]
    simp_rw [hprod]
    rw [tsum_prod' (f := fun p : ℕ × (Fin m → ℕ) ↦ h 0 p.1 * ∏ k : Fin m, h k.succ (p.2 k))]
    dsimp only; simp_rw [ENNReal.tsum_mul_left]; rw [ENNReal.tsum_mul_right, Fin.prod_univ_succ,
      tsum_prod_fin_nat m (fun k ↦ h k.succ)]

private lemma kernel_pow_toMatrix_eq {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S] {Q : Matrix S S ℝ} {Λ : ℝ}
    (κ : Kernel S S) [IsMarkovKernel κ]
    (hκ : ∀ i j, (κ.toMatrix i j : ℝ) = Q.uniformizedChain Λ i j) :
    ∀ (n : ℕ) (i j : S), ((κ ^ n).toMatrix i j : ℝ) = (Q.uniformizedChain Λ ^ n) i j
  | 0, i, j => by
    rw [Kernel.toMatrix_pow, pow_zero, pow_zero, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp
  | n + 1, i, j => by
    rw [Kernel.toMatrix_pow, pow_succ', pow_succ', Matrix.mul_apply, Matrix.mul_apply]; push_cast
    exact Finset.sum_congr rfl fun c _ ↦ by
      rw [hκ i c, ← Kernel.toMatrix_pow, kernel_pow_toMatrix_eq κ hκ n c j]

private lemma poisson_series_kernel_eq_exp {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S] {Q : Matrix S S ℝ} {Λ : ℝ} (hΛ : 0 < Λ)
    (κ : Kernel S S) [IsMarkovKernel κ]
    (hκ : ∀ i j, (κ.toMatrix i j : ℝ) = Q.uniformizedChain Λ i j)
    (τ : ℝ≥0) (i j : S) :
    (∑' n : ℕ, poissonMeasure (Λ.toNNReal * τ) {n} * (κ ^ n) i {j}) =
      ENNReal.ofReal (NormedSpace.exp ((τ : ℝ) • Q) i j) := by
  have hk_eq (n : ℕ) : (κ ^ n) i {j} = ENNReal.ofReal ((Q.uniformizedChain Λ ^ n) i j) := by
    rw [← Kernel.coe_toMatrix_apply, ← kernel_pow_toMatrix_eq κ hκ n i j, ENNReal.ofReal_coe_nnreal]
  have hterm (n : ℕ) :
      poissonMeasure (Λ.toNNReal * τ) {n} * (κ ^ n) i {j} =
        ENNReal.ofReal (Real.exp (-(Λ * (τ : ℝ))) * ((Λ * (τ : ℝ)) ^ n / (n.factorial : ℝ)) *
          (Q.uniformizedChain Λ ^ n) i j) := by
    rw [poissonMeasure_singleton, hk_eq n, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; simp only [NNReal.coe_mul, Real.coe_toNNReal Λ hΛ.le]; ring
  simp_rw [hterm]
  have hsum := Matrix.hasSum_exp_smul_uniformizedChain_apply Q hΛ.ne' (τ : ℝ) i j
  have hnn (n : ℕ) : 0 ≤ Real.exp (-(Λ * (τ : ℝ))) * ((Λ * (τ : ℝ)) ^ n / (n.factorial : ℝ)) *
      (Q.uniformizedChain Λ ^ n) i j :=
    mul_nonneg (by positivity) ((kernel_pow_toMatrix_eq κ hκ n i j) ▸ NNReal.coe_nonneg _)
  rw [← ENNReal.ofReal_tsum_of_nonneg hnn hsum.summable, hsum.tsum_eq]

private lemma prob_poisson_increments_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℝ≥0 → Ω → ℕ} (hN_meas : ∀ t, Measurable (N t)) (hN_zero : ∀ᵐ ω ∂P, N 0 ω = 0)
    (hN_indep : HasIndepIncrements N P) {Λ : ℝ}
    (hN_law : ∀ s t, s ≤ t →
      HasLaw (fun ω ↦ N t ω - N s ω) (poissonMeasure (Λ.toNNReal * (t - s))) P)
    {m : ℕ} {t : Fin (m + 1) → ℝ≥0} (ht : Monotone t) (n₀ : ℕ) (d : Fin m → ℕ) :
    P {ω | N (t 0) ω = n₀ ∧ ∀ k : Fin m, N (t k.succ) ω - N (t k.castSucc) ω = d k} =
      poissonMeasure (Λ.toNNReal * t 0) {n₀} *
        ∏ k : Fin m, poissonMeasure (Λ.toNNReal * (t k.succ - t k.castSucc)) {d k} := by
  let t' : Fin (m + 2) → ℝ≥0 := Fin.cons 0 t
  have ht' : Monotone t' := Fin.monotone_iff_le_succ.mpr fun j ↦
    Fin.cases (by simp [t']) (fun k ↦ by simpa [t'] using ht k.castSucc_le_succ) j
  let A' : Set Ω :=
    {ω | N (t 0) ω - N 0 ω = n₀ ∧ ∀ k : Fin m, N (t k.succ) ω - N (t k.castSucc) ω = d k}
  have haeA : {ω | N (t 0) ω = n₀ ∧ ∀ k : Fin m, N (t k.succ) ω - N (t k.castSucc) ω = d k} =ᵐ[P]
      A' := by filter_upwards [hN_zero] with ω hω; simp [A', hω]
  have hA'_inter : A' = ⋂ j ∈ (Finset.univ : Finset (Fin (m + 1))),
      (fun ω ↦ N (t' j.succ) ω - N (t' j.castSucc) ω) ⁻¹' {Fin.cases n₀ d j} := by
    ext ω; simp only [Set.mem_iInter, Finset.mem_univ, forall_true_left, Set.mem_preimage,
      Set.mem_singleton_iff, Set.mem_ofPred_eq, A']
    exact ⟨fun ⟨h0, hk⟩ j ↦ Fin.cases (by simpa [t'] using h0) (fun k ↦ by simpa [t'] using hk k) j,
      fun hj ↦ ⟨by simpa [t'] using hj 0, fun k ↦ by simpa [t'] using hj k.succ⟩⟩
  rw [measure_congr haeA, hA'_inter,
    (hN_indep (m + 1) t' ht').measure_inter_preimage_eq_mul _ fun _ _ ↦ measurableSet_singleton _,
    Fin.prod_univ_succ]
  have hm_diff (a b : ℝ≥0) : Measurable (fun ω ↦ N a ω - N b ω) := (hN_meas a).sub (hN_meas b)
  congr 1
  · have hlaw0 := hN_law 0 (t 0) zero_le; rw [tsub_zero] at hlaw0
    simpa [t'] using (Measure.map_apply (hm_diff (t 0) 0)
      (measurableSet_singleton n₀)).symm.trans (congrArg (fun μ : Measure ℕ ↦ μ {n₀}) hlaw0.map_eq)
  · refine Finset.prod_congr rfl fun k _ ↦ ?_
    have hlawk := hN_law (t k.castSucc) (t k.succ) (ht k.castSucc_le_succ)
    simpa [t'] using (Measure.map_apply (hm_diff (t k.succ) (t k.castSucc))
      (measurableSet_singleton (d k))).symm.trans
        (congrArg (fun μ : Measure ℕ ↦ μ {d k}) hlawk.map_eq)

/-- **Uniformized pure-jump construction (general Markov kernel version)**: evaluating a discrete
Markov chain `Y` with kernel `κ` matching `uniformizedChain Q Λ` at an independent Poisson count
process `N` yields a `ProbabilityTheory.IsMarkovJumpProcess` with initial law `ν` and generator
`Q`. -/
theorem isMarkovJumpProcess_uniformized_of_kernel_poisson {Ω S : Type*} [MeasurableSpace Ω]
    [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
    {P : Measure Ω} {ν : Measure S} {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator)
    (hν : IsProbabilityMeasure ν) {Λ : ℝ} (hΛ : 0 < Λ)
    (κ : Kernel S S) [IsMarkovKernel κ]
    (hκ : ∀ i j, (κ.toMatrix i j : ℝ) = Q.uniformizedChain Λ i j)
    {Y : ℕ → Ω → S} {N : ℝ≥0 → Ω → ℕ} (hY_meas : ∀ n, Measurable (Y n))
    (hY : HasLaw (fun ω n ↦ Y n ω) (TauCeti.Probability.markovChainLaw ν κ) P)
    (hNY : IndepFun (fun ω t ↦ N t ω) (fun ω n ↦ Y n ω) P) (hN_meas : ∀ t, Measurable (N t))
    (hN_ae : ∀ᵐ ω ∂P, N 0 ω = 0 ∧ Monotone (N · ω) ∧ IsRightConstantPath (N · ω))
    (hN_indep : HasIndepIncrements N P)
    (hN_law : ∀ s t, s ≤ t →
      HasLaw (fun ω ↦ N t ω - N s ω) (poissonMeasure (Λ.toNNReal * (t - s))) P) :
    IsMarkovJumpProcess P (uniformizedJumpProcess Y N) ν Q := by
  have := hY.isProbabilityMeasure
  refine ⟨hY.isProbabilityMeasure, hν, hQ,
    fun t ↦ measurable_uniformizedJumpProcess hY_meas (hN_meas t), ?_, fun m t ht s ↦ ?_⟩
  · filter_upwards [hN_ae] with ω hω; exact isRightConstantPath_uniformizedJumpProcess hω.2.2
  · let A (n₀ : ℕ) (d : Fin m → ℕ) : Set Ω :=
      {ω | N (t 0) ω = n₀ ∧ ∀ k : Fin m, N (t k.succ) ω - N (t k.castSucc) ω = d k}
    let SB (n₀ : ℕ) (d : Fin m → ℕ) : Set (ℕ → S) :=
      {y | ∀ i : Fin (m + 1), y (cumCount n₀ d i) = s i}
    let B (n₀ : ℕ) (d : Fin m → ℕ) : Set Ω := (fun ω n ↦ Y n ω) ⁻¹' SB n₀ d
    have hA_meas (n₀ : ℕ) (d : Fin m → ℕ) : MeasurableSet (A n₀ d) := by
      have hm1 : MeasurableSet {ω | N (t 0) ω = n₀} := (hN_meas (t 0)) (measurableSet_singleton n₀)
      have hm2 : MeasurableSet {ω | ∀ k : Fin m, N (t k.succ) ω - N (t k.castSucc) ω = d k} :=
        measurableSet_forall_eq (f := fun k ω ↦ N (t k.succ) ω - N (t k.castSucc) ω)
          (fun k ↦ (hN_meas (t k.succ)).sub (hN_meas (t k.castSucc))) d
      exact hm1.inter hm2
    have hSB_meas (n₀ : ℕ) (d : Fin m → ℕ) : MeasurableSet (SB n₀ d) :=
      measurableSet_forall_eq (f := fun i (y : ℕ → S) ↦ y (cumCount n₀ d i))
        (fun i ↦ measurable_pi_apply (cumCount n₀ d i)) s
    have hae_union :
        {ω | ∀ i : Fin (m + 1), uniformizedJumpProcess Y N (t i) ω = s i} =ᵐ[P]
          ⋃ p : ℕ × (Fin m → ℕ), (A p.1 p.2 ∩ B p.1 p.2) := by
      filter_upwards [hN_ae] with ω ⟨_, hmono, _⟩
      refine ⟨fun hω ↦ Set.mem_iUnion.mpr
          ⟨(N (t 0) ω, fun k ↦ N (t k.succ) ω - N (t k.castSucc) ω), ⟨rfl, fun _ ↦ rfl⟩,
            fun i ↦ ?_⟩, fun h ↦ ?_⟩
      · have hcum : cumCount (N (t 0) ω) (fun k ↦ N (t k.succ) ω - N (t k.castSucc) ω) i =
            N (t i) ω := Fin.induction (cumCount_zero _ _) (fun k ih ↦ by
          rw [cumCount_succ, ih, add_tsub_cancel_of_le (hmono (ht k.castSucc_le_succ))]) i
        exact hcum ▸ hω i
      · rcases Set.mem_iUnion.mp h with ⟨⟨n₀, d⟩, hAn, hBn⟩; dsimp only at hAn hBn; intro i
        have hcum : cumCount n₀ d i = N (t i) ω := Fin.induction (by rw [cumCount_zero, hAn.1])
          (fun k ih ↦ by
            rw [cumCount_succ, ih, ← hAn.2 k,
              add_tsub_cancel_of_le (hmono (ht k.castSucc_le_succ))]) i
        rw [uniformizedJumpProcess_apply, ← hcum]; exact hBn i
    have hdisj : Pairwise (Function.onFun Disjoint fun p : ℕ × (Fin m → ℕ) ↦
        A p.1 p.2 ∩ B p.1 p.2) := fun p q hpq ↦ by
      dsimp only [Function.onFun]; rw [Set.disjoint_left]; intro ω hp hq; apply hpq; ext
      · exact hp.1.1.symm.trans hq.1.1
      · exact (hp.1.2 _).symm.trans (hq.1.2 _)
    rw [measure_congr hae_union, measure_iUnion hdisj fun p ↦
      (hA_meas p.1 p.2).inter ((measurable_pi_iff.mpr hY_meas) (hSB_meas p.1 p.2))]
    have hAB_indep (n₀ : ℕ) (d : Fin m → ℕ) : P (A n₀ d ∩ B n₀ d) = P (A n₀ d) * P (B n₀ d) := by
      let SA : Set (ℝ≥0 → ℕ) :=
        {u | u (t 0) = n₀ ∧ ∀ k : Fin m, u (t k.succ) - u (t k.castSucc) = d k}
      have hSA : MeasurableSet SA := by
        have hm1 : MeasurableSet {u : ℝ≥0 → ℕ | u (t 0) = n₀} :=
          (measurable_pi_apply (t 0) : Measurable fun u : ℝ≥0 → ℕ ↦ u (t 0))
            (measurableSet_singleton n₀)
        have hm2 :
            MeasurableSet {u : ℝ≥0 → ℕ | ∀ k : Fin m, u (t k.succ) - u (t k.castSucc) = d k} :=
          measurableSet_forall_eq (f := fun k (u : ℝ≥0 → ℕ) ↦ u (t k.succ) - u (t k.castSucc))
            (fun k ↦ (measurable_pi_apply (t k.succ)).sub (measurable_pi_apply (t k.castSucc))) d
        exact hm1.inter hm2
      exact hNY.measure_inter_preimage_eq_mul SA (SB n₀ d) hSA (hSB_meas n₀ d)
    have hB_prob (n₀ : ℕ) (d : Fin m → ℕ) :
        P (B n₀ d) = (∑ i₀ : S, ν {i₀} * (κ ^ n₀) i₀ {s 0}) *
            ∏ k : Fin m, (κ ^ (d k)) (s k.castSucc) {s k.succ} := by
      have hmapB : P (B n₀ d) = TauCeti.Probability.markovChainLaw ν κ (SB n₀ d) := by
        rw [← hY.map_eq, Measure.map_apply (measurable_pi_iff.mpr hY_meas) (hSB_meas n₀ d)]
      rw [hmapB]; simpa [cumCount_zero, cumCount_succ, add_tsub_cancel_left] using
        markovChainLaw_cylinder_eq ν κ m (cumCount n₀ d) (monotone_cumCount n₀ d) s
    have hA_prob (n₀ : ℕ) (d : Fin m → ℕ) : P (A n₀ d) =
        poissonMeasure (Λ.toNNReal * t 0) {n₀} *
          ∏ k : Fin m, poissonMeasure (Λ.toNNReal * (t k.succ - t k.castSucc)) {d k} :=
      prob_poisson_increments_eq hN_meas (hN_ae.mono fun _ h ↦ h.1) hN_indep hN_law ht n₀ d
    simp_rw [hAB_indep, hA_prob, hB_prob]
    have hrearr (p : ℕ × (Fin m → ℕ)) :
        (poissonMeasure (Λ.toNNReal * t 0) {p.1} *
            ∏ k : Fin m, poissonMeasure (Λ.toNNReal * (t k.succ - t k.castSucc)) {p.2 k}) *
          ((∑ i₀ : S, ν {i₀} * (κ ^ p.1) i₀ {s 0}) *
            ∏ k : Fin m, (κ ^ p.2 k) (s k.castSucc) {s k.succ}) =
        (∑ i₀ : S, ν {i₀} * (poissonMeasure (Λ.toNNReal * t 0) {p.1} * (κ ^ p.1) i₀ {s 0})) *
          ∏ k : Fin m, (poissonMeasure (Λ.toNNReal * (t k.succ - t k.castSucc)) {p.2 k} *
              (κ ^ p.2 k) (s k.castSucc) {s k.succ}) := by
      have hhead :
          poissonMeasure (Λ.toNNReal * t 0) {p.1} * (∑ i₀ : S, ν {i₀} * (κ ^ p.1) i₀ {s 0}) =
            ∑ i₀ : S, ν {i₀} * (poissonMeasure (Λ.toNNReal * t 0) {p.1} * (κ ^ p.1) i₀ {s 0}) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
      have htail : (∏ k : Fin m, poissonMeasure (Λ.toNNReal * (t k.succ - t k.castSucc)) {p.2 k}) *
            (∏ k : Fin m, (κ ^ p.2 k) (s k.castSucc) {s k.succ}) =
          ∏ k : Fin m, (poissonMeasure (Λ.toNNReal * (t k.succ - t k.castSucc)) {p.2 k} *
            (κ ^ p.2 k) (s k.castSucc) {s k.succ}) := Finset.prod_mul_distrib.symm
      calc _ = (poissonMeasure (Λ.toNNReal * t 0) {p.1} * (∑ i₀ : S, ν {i₀} * (κ ^ p.1) i₀ {s 0})) *
            ((∏ k : Fin m, poissonMeasure (Λ.toNNReal * (t k.succ - t k.castSucc)) {p.2 k}) *
              ∏ k : Fin m, (κ ^ p.2 k) (s k.castSucc) {s k.succ}) := by ring
        _ = _ := by rw [hhead, htail]
    simp_rw [hrearr]
    rw [tsum_prod' (f := fun p : ℕ × (Fin m → ℕ) ↦
      (∑ i₀ : S, ν {i₀} * (poissonMeasure (Λ.toNNReal * t 0) {p.1} * (κ ^ p.1) i₀ {s 0})) *
        ∏ k : Fin m, (poissonMeasure (Λ.toNNReal * (t k.succ - t k.castSucc)) {p.2 k} *
          (κ ^ p.2 k) (s k.castSucc) {s k.succ}))]
    dsimp only; simp_rw [ENNReal.tsum_mul_left]; rw [ENNReal.tsum_mul_right, ctmcCylinderMass_def]
    congr 1
    · have hswap : (∑' n₀ : ℕ, ∑ i₀ : S,
            ν {i₀} * (poissonMeasure (Λ.toNNReal * t 0) {n₀} * (κ ^ n₀) i₀ {s 0})) =
          ∑ i₀ : S, ν {i₀} *
            ∑' n₀ : ℕ, poissonMeasure (Λ.toNNReal * t 0) {n₀} * (κ ^ n₀) i₀ {s 0} := by
        rw [show (fun n₀ : ℕ ↦ ∑ i₀ : S,
              ν {i₀} * (poissonMeasure (Λ.toNNReal * t 0) {n₀} * (κ ^ n₀) i₀ {s 0})) =
            fun n₀ : ℕ ↦ ∑' i₀ : S,
              ν {i₀} * (poissonMeasure (Λ.toNNReal * t 0) {n₀} * (κ ^ n₀) i₀ {s 0}) from
            funext fun _ ↦ (tsum_fintype _).symm, tsum_comm, tsum_fintype]
        exact Finset.sum_congr rfl fun _ _ ↦ ENNReal.tsum_mul_left
      rw [hswap]; exact Finset.sum_congr rfl fun i₀ _ ↦ by
        rw [poisson_series_kernel_eq_exp hΛ κ hκ (t 0) i₀ (s 0)]
    · rw [tsum_prod_fin_nat m (fun k n ↦
          poissonMeasure (Λ.toNNReal * (t k.succ - t k.castSucc)) {n} *
            (κ ^ n) (s k.castSucc) {s k.succ})]
      exact Finset.prod_congr rfl fun k _ ↦ by
        rw [poisson_series_kernel_eq_exp hΛ κ hκ (t k.succ - t k.castSucc) (s k.castSucc)
          (s k.succ), NNReal.coe_sub (ht k.castSucc_le_succ)]

/-- **Uniformized pure-jump construction from a Poisson counting process**: evaluating a discrete
Markov chain `Y` for `uniformizedRowStochastic hQ hΛ hbound` at an independent Poisson count
process `N` of rate `Λ > 0` yields a `ProbabilityTheory.IsMarkovJumpProcess`. -/
theorem isMarkovJumpProcess_uniformized_of_poisson {Ω S : Type*} [MeasurableSpace Ω]
    [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
    {P : Measure Ω} {ν : Measure S} {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator)
    (hν : IsProbabilityMeasure ν) {Λ : ℝ} (hΛ : 0 < Λ)
    (hbound : ∀ i, Q.departureRate i ≤ Λ) {Y : ℕ → Ω → S} {N : ℝ≥0 → Ω → ℕ}
    (hY_meas : ∀ n, Measurable (Y n))
    (hY : HasLaw (fun ω n ↦ Y n ω)
      (TauCeti.Probability.markovChainLaw ν
        (Matrix.rowStochastic.toKernel (Matrix.uniformizedRowStochastic hQ hΛ hbound))) P)
    (hNY : IndepFun (fun ω t ↦ N t ω) (fun ω n ↦ Y n ω) P) (hN_meas : ∀ t, Measurable (N t))
    (hN_ae : ∀ᵐ ω ∂P, N 0 ω = 0 ∧ Monotone (N · ω) ∧ IsRightConstantPath (N · ω))
    (hN_indep : HasIndepIncrements N P)
    (hN_law : ∀ s t, s ≤ t →
      HasLaw (fun ω ↦ N t ω - N s ω) (poissonMeasure (Λ.toNNReal * (t - s))) P) :
    IsMarkovJumpProcess P (uniformizedJumpProcess Y N) ν Q :=
  isMarkovJumpProcess_uniformized_of_kernel_poisson hQ hν hΛ
    (Matrix.rowStochastic.toKernel (Matrix.uniformizedRowStochastic hQ hΛ hbound))
    (fun _ _ ↦ by rw [Matrix.rowStochastic.toMatrix_toKernel,
      Matrix.uniformizedRowStochastic_val_apply])
    hY_meas hY hNY hN_meas hN_ae hN_indep hN_law

private lemma iIndepFun_snoc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    {D : Fin (n + 1) → Ω → ℕ}
    (hinit : iIndepFun (fun i : Fin n ↦ D i.castSucc) P)
    (hlast : IndepFun (D (Fin.last n)) (fun ω (i : Fin n) ↦ D i.castSucc ω) P) :
    iIndepFun D P := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets _
  let S' : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ j.castSucc ∈ S
  by_cases hmem : Fin.last n ∈ S
  · have hS_eq : (⋂ i ∈ S, D i ⁻¹' sets i) = (D (Fin.last n) ⁻¹' sets (Fin.last n)) ∩
        ((fun ω (j : Fin n) ↦ D j.castSucc ω) ⁻¹' {x | ∀ j ∈ S', x j ∈ sets j.castSucc}) := by
      ext ω; simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq, S',
        Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ ⟨h (Fin.last n) hmem, fun j hj ↦ h j.castSucc hj⟩,
        fun ⟨hl, hi⟩ i hiS ↦ Fin.lastCases (fun _ ↦ hl) (fun j hj ↦ hi j hj) i hiS⟩
    have hSB : MeasurableSet {x : Fin n → ℕ | ∀ j ∈ S', x j ∈ sets j.castSucc} :=
      MeasurableSet.of_discrete
    rw [hS_eq, hlast.measure_inter_preimage_eq_mul (sets (Fin.last n)) _
      MeasurableSet.of_discrete hSB]
    have hinit_eq : (fun ω (j : Fin n) ↦ D j.castSucc ω) ⁻¹' {x | ∀ j ∈ S', x j ∈ sets j.castSucc} =
        ⋂ j ∈ S', D j.castSucc ⁻¹' sets j.castSucc := by ext ω; simp
    rw [hinit_eq, hinit.measure_inter_preimage_eq_mul S' fun _ _ ↦ MeasurableSet.of_discrete,
      ← Finset.mul_prod_erase S (fun i ↦ P (D i ⁻¹' sets i)) hmem]
    congr 1
    refine Finset.prod_bij (fun j _ ↦ j.castSucc)
      (fun j hj ↦ Finset.mem_erase.mpr ⟨Fin.castSucc_ne_last j, by simpa [S'] using hj⟩)
      (fun _ _ _ _ h ↦ Fin.castSucc_injective n h) (fun i hi ↦ ?_) (fun _ _ ↦ rfl)
    rw [Finset.mem_erase] at hi
    obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hi.1
    exact ⟨j, by simpa [S'] using hi.2, rfl⟩
  · have hS_eq : (⋂ i ∈ S, D i ⁻¹' sets i) = ⋂ j ∈ S', D j.castSucc ⁻¹' sets j.castSucc := by
      ext ω; simp only [Set.mem_iInter, Set.mem_preimage, S', Finset.mem_filter, Finset.mem_univ,
        true_and]
      refine ⟨fun h j hj ↦ h j.castSucc hj, fun h i hi ↦ ?_⟩
      obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr (fun heq ↦ hmem (heq ▸ hi))
      exact h j hi
    rw [hS_eq, hinit.measure_inter_preimage_eq_mul S' fun _ _ ↦ MeasurableSet.of_discrete]
    refine Finset.prod_bij (fun j _ ↦ j.castSucc) (fun j hj ↦ by simpa [S'] using hj)
      (fun _ _ _ _ h ↦ Fin.castSucc_injective n h) (fun i hi ↦ ?_) (fun _ _ ↦ rfl)
    obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr (fun heq ↦ hmem (heq ▸ hi))
    exact ⟨j, by simpa [S'] using hi, rfl⟩

/-- **Independent increments of exponential renewal counts**: for i.i.d. exponential interarrival
times `E` of rate `r`, `renewalCountNat E` has independent increments on `ℝ≥0`. -/
theorem hasIndepIncrements_renewalCountNat_of_expMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {E : ℕ → Ω → ℝ≥0} {r : ℝ≥0} (hE_meas : ∀ n, Measurable (E n))
    (hE_indep : iIndepFun E P)
    (hE_law : ∀ n, HasLaw (fun ω ↦ (E n ω : ℝ)) (expMeasure r) P) :
    HasIndepIncrements (TauCeti.Probability.renewalCountNat E) P := by
  have := hE_indep.isProbabilityMeasure
  intro n
  induction n with
  | zero => intro _ _; exact iIndepFun.of_subsingleton
  | succ n ih =>
    intro t ht
    let s : ℝ≥0 := t (Fin.last n).castSucc
    have hfuture := TauCeti.Probability.indepFun_renewalCountNat_future_history_of_expMeasure
      hE_meas hE_indep hE_law s
    let f : (ℝ≥0 → ℕ) → ℕ := fun u ↦ u (t (Fin.last (n + 1)) - s)
    let g : (Set.Iic s → ℕ) → Fin n → ℕ := fun v i ↦
      v ⟨t i.castSucc.succ, ht (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last i.succ))⟩ -
      v ⟨t i.castSucc.castSucc, ht (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last i.castSucc))⟩
    have hg : Measurable g :=
      measurable_pi_iff.mpr fun _ ↦ (measurable_pi_apply _).sub (measurable_pi_apply _)
    have hcomp := hfuture.comp (measurable_pi_apply (t (Fin.last (n + 1)) - s) : Measurable f) hg
    have hlast_eq :
        f ∘ (fun ω u ↦ TauCeti.Probability.renewalCountNat E (s + u) ω -
            TauCeti.Probability.renewalCountNat E s ω) =
          fun ω ↦ TauCeti.Probability.renewalCountNat E (t (Fin.last (n + 1))) ω -
            TauCeti.Probability.renewalCountNat E s ω := by
      ext ω; dsimp only [Function.comp_apply, f, s]
      rw [add_tsub_cancel_of_le (ht (show (Fin.last n).castSucc ≤ Fin.last (n + 1) from
        Fin.le_last _))]
    rw [hlast_eq] at hcomp
    exact iIndepFun_snoc (ih (fun i ↦ t i.castSucc) fun _ _ hij ↦
      ht (Fin.castSucc_le_castSucc_iff.mpr hij)) hcomp

/-- **Uniformized pure-jump construction from i.i.d. exponential interarrivals**: given a discrete
Markov chain `Y` for `uniformizedRowStochastic hQ hΛ hbound` and an independent i.i.d.
`expMeasure Λ` sequence `E`, `uniformizedJumpProcess Y (renewalCountNat E)` is a
`ProbabilityTheory.IsMarkovJumpProcess`. -/
theorem isMarkovJumpProcess_uniformized_of_expMeasure {Ω S : Type*} [MeasurableSpace Ω]
    [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
    {P : Measure Ω} {ν : Measure S} {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator)
    (hν : IsProbabilityMeasure ν) {Λ : ℝ} (hΛ : 0 < Λ)
    (hbound : ∀ i, Q.departureRate i ≤ Λ) {Y : ℕ → Ω → S} {E : ℕ → Ω → ℝ≥0}
    (hY_meas : ∀ n, Measurable (Y n))
    (hY : HasLaw (fun ω n ↦ Y n ω)
      (TauCeti.Probability.markovChainLaw ν
        (Matrix.rowStochastic.toKernel (Matrix.uniformizedRowStochastic hQ hΛ hbound))) P)
    (hE_meas : ∀ n, Measurable (E n)) (hE_indep : iIndepFun E P)
    (hE_law : ∀ n, HasLaw (fun ω ↦ (E n ω : ℝ)) (expMeasure Λ) P)
    (hEY : IndepFun (fun ω n ↦ E n ω) (fun ω n ↦ Y n ω) P) :
    IsMarkovJumpProcess P
      (uniformizedJumpProcess Y (TauCeti.Probability.renewalCountNat E)) ν Q := by
  have hE_nn : ∀ n, HasLaw (fun ω ↦ (E n ω : ℝ)) (expMeasure (Λ.toNNReal : ℝ)) P := by
    simpa only [Real.coe_toNNReal Λ hΛ.le] using hE_law
  have hcount_meas :
      Measurable (fun (w : ℕ → ℝ≥0) t ↦
        TauCeti.Probability.renewalCountNat (fun n u ↦ u n) t w) :=
    measurable_pi_iff.mpr fun t ↦
      TauCeti.Probability.measurable_renewalCountNat (fun n ↦ measurable_pi_apply n) t
  have hNY : IndepFun (fun ω t ↦ TauCeti.Probability.renewalCountNat E t ω)
      (fun ω n ↦ Y n ω) P := by
    convert hEY.comp hcount_meas measurable_id using 1
    · ext ω t; exact TauCeti.Probability.renewalCountNat_comp (fun n (u : ℕ → ℝ≥0) ↦ u n)
        (fun ω n ↦ E n ω) t ω
    · rfl
  have hN_ae : ∀ᵐ ω ∂P, TauCeti.Probability.renewalCountNat E 0 ω = 0 ∧
      Monotone (TauCeti.Probability.renewalCountNat E · ω) ∧
      IsRightConstantPath (TauCeti.Probability.renewalCountNat E · ω) := by
    filter_upwards [TauCeti.Probability.ae_tendsto_arrival_atTop_of_expMeasure hE_indep hE_nn,
      TauCeti.Probability.ae_pos_of_hasLaw_expMeasure (hE_law 0)] with ω hω h0pos
    refine ⟨(TauCeti.Probability.renewalCountNat_eq_iff hω).mpr ⟨by simp, ?_⟩,
      TauCeti.Probability.monotone_renewalCountNat E ω, isRightConstantPath_renewalCountNat E ω⟩
    simpa [TauCeti.Probability.arrival_def] using h0pos
  refine isMarkovJumpProcess_uniformized_of_poisson hQ hν hΛ hbound hY_meas hY hNY
    (fun t ↦ TauCeti.Probability.measurable_renewalCountNat hE_meas t) hN_ae
    (hasIndepIncrements_renewalCountNat_of_expMeasure hE_meas hE_indep hE_nn)
    fun s t hst ↦ ?_
  simpa only [add_tsub_cancel_of_le hst] using
    TauCeti.Probability.hasLaw_renewalCountNat_sub_poissonMeasure hE_meas hE_indep hE_nn s (t - s)

end UniformizedJumpProcess

end ProbabilityTheory

/-! ### 3. Closed-form two-state Markov jump generator and semigroup (`Fin 2`) -/

namespace Matrix

/-- Two-state continuous-time Markov rate matrix on `Fin 2` with transition rates `α` from `0` to
`1` and `β` from `1` to `0`. -/
def twoStateGenerator (α β : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then -α else α) else (if j = 0 then β else -β)

/-- Definitional expansion of `Matrix.twoStateGenerator`. -/
theorem twoStateGenerator_def (α β : ℝ) :
    twoStateGenerator α β =
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then -α else α) else (if j = 0 then β else -β) := rfl

/-- Entrywise evaluation of `Matrix.twoStateGenerator`. -/
@[simp, grind =]
theorem twoStateGenerator_apply (α β : ℝ) (i j : Fin 2) :
    twoStateGenerator α β i j =
      if i = 0 then (if j = 0 then -α else α) else (if j = 0 then β else -β) := rfl

/-- For `0 ≤ α` and `0 ≤ β`, `Matrix.twoStateGenerator α β` is a Markov generator on `Fin 2`. -/
theorem isMarkovGenerator_twoStateGenerator {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    (twoStateGenerator α β).IsMarkovGenerator := by
  rw [isMarkovGenerator_iff, isMetzler_iff]
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp_all [twoStateGenerator_apply]
  · fin_cases i <;> norm_num [twoStateGenerator_apply, Fin.sum_univ_two]

/-- Departure rates of `Matrix.twoStateGenerator α β` at states `0` and `1`. -/
theorem departureRate_twoStateGenerator (α β : ℝ) (i : Fin 2) :
    departureRate (twoStateGenerator α β) i = if i = 0 then α else β := by
  fin_cases i <;> norm_num [departureRate_def, twoStateGenerator_apply, Fin.sum_univ_two]

/-- At unit rates `α = β = 1`, `Matrix.twoStateGenerator` equals `Matrix.flipGeneratorFinTwo`. -/
theorem twoStateGenerator_one_one_eq_flipGeneratorFinTwo :
    twoStateGenerator 1 1 = flipGeneratorFinTwo := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [twoStateGenerator_apply, flipGeneratorFinTwo_apply]

/-- Closed-form transition semigroup `NormedSpace.exp (t • twoStateGenerator α β)` for
`0 < α + β`, proved via entrywise ODE uniqueness. -/
theorem exp_smul_twoStateGenerator {α β : ℝ} (h : 0 < α + β) (t : ℝ) :
    NormedSpace.exp (t • twoStateGenerator α β) =
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 then
          (if j = 0 then (β + α * Real.exp (-(α + β) * t)) / (α + β)
            else α * (1 - Real.exp (-(α + β) * t)) / (α + β))
        else
          (if j = 0 then β * (1 - Real.exp (-(α + β) * t)) / (α + β)
            else (α + β * Real.exp (-(α + β) * t)) / (α + β)) := by
  let A (u : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then (β + α * Real.exp (-(α + β) * u)) / (α + β)
        else α * (1 - Real.exp (-(α + β) * u)) / (α + β))
    else (if j = 0 then β * (1 - Real.exp (-(α + β) * u)) / (α + β)
        else (α + β * Real.exp (-(α + β) * u)) / (α + β))
  have hA_deriv (u : ℝ) (i j : Fin 2) :
      HasDerivAt (fun x ↦ A x i j) ((A u * twoStateGenerator α β) i j) u := by
    have hexp : HasDerivAt (fun x ↦ Real.exp (-(α + β) * x))
        (-(α + β) * Real.exp (-(α + β) * u)) u := by
      simpa [mul_comm] using ((hasDerivAt_id u).const_mul (-(α + β))).exp
    have h00 : HasDerivAt (fun x ↦ (β + α * Real.exp (-(α + β) * x)) / (α + β))
        (((β + α * Real.exp (-(α + β) * u)) / (α + β) * (-α)) +
          (α * (1 - Real.exp (-(α + β) * u)) / (α + β) * β)) u :=
      (((hasDerivAt_const u β).add (hexp.const_mul α)).div_const (α + β)).congr_deriv
        (by field_simp [h.ne']; ring)
    have h01 : HasDerivAt (fun x ↦ α * (1 - Real.exp (-(α + β) * x)) / (α + β))
        (((β + α * Real.exp (-(α + β) * u)) / (α + β) * α) +
          (α * (1 - Real.exp (-(α + β) * u)) / (α + β) * (-β))) u :=
      ((((hasDerivAt_const u (1 : ℝ)).sub hexp).const_mul α).div_const (α + β)).congr_deriv
        (by field_simp [h.ne']; ring)
    have h10 : HasDerivAt (fun x ↦ β * (1 - Real.exp (-(α + β) * x)) / (α + β))
        ((β * (1 - Real.exp (-(α + β) * u)) / (α + β) * (-α)) +
          ((α + β * Real.exp (-(α + β) * u)) / (α + β) * β)) u :=
      ((((hasDerivAt_const u (1 : ℝ)).sub hexp).const_mul β).div_const (α + β)).congr_deriv
        (by field_simp [h.ne']; ring)
    have h11 : HasDerivAt (fun x ↦ (α + β * Real.exp (-(α + β) * x)) / (α + β))
        ((β * (1 - Real.exp (-(α + β) * u)) / (α + β) * α) +
          ((α + β * Real.exp (-(α + β) * u)) / (α + β) * (-β))) u :=
      (((hasDerivAt_const u α).add (hexp.const_mul β)).div_const (α + β)).congr_deriv
        (by field_simp [h.ne']; ring)
    fin_cases i <;> fin_cases j
    · simpa [A, Matrix.mul_apply, Fin.sum_univ_two, twoStateGenerator_apply] using h00
    · simpa [A, Matrix.mul_apply, Fin.sum_univ_two, twoStateGenerator_apply] using h01
    · simpa [A, Matrix.mul_apply, Fin.sum_univ_two, twoStateGenerator_apply] using h10
    · simpa [A, Matrix.mul_apply, Fin.sum_univ_two, twoStateGenerator_apply] using h11
  have hE_deriv (u : ℝ) (k j : Fin 2) :
      HasDerivAt (fun x ↦ NormedSpace.exp ((-x) • twoStateGenerator α β) k j)
        (-(twoStateGenerator α β * NormedSpace.exp ((-u) • twoStateGenerator α β)) k j) u := by
    have hd := (Matrix.hasDerivAt_exp_smul_apply (twoStateGenerator α β) k j (-u)).scomp u
      (hasDerivAt_neg u)
    refine hd.congr_deriv ?_; rw [exp_smul_mul_self]; ring
  have hG_deriv (u : ℝ) (i j : Fin 2) :
      HasDerivAt (fun x ↦ (A x * NormedSpace.exp ((-x) • twoStateGenerator α β)) i j) 0 u := by
    simp_rw [Matrix.mul_apply]
    refine (HasDerivAt.fun_sum fun k _ ↦ (hA_deriv u i k).mul (hE_deriv u k j)).congr_deriv ?_
    have hzero :
        (∑ k : Fin 2, ((A u * twoStateGenerator α β) i k *
            NormedSpace.exp ((-u) • twoStateGenerator α β) k j + A u i k *
            -(twoStateGenerator α β * NormedSpace.exp ((-u) • twoStateGenerator α β)) k j)) =
          ((A u * twoStateGenerator α β) * NormedSpace.exp ((-u) • twoStateGenerator α β)) i j -
            (A u *
              (twoStateGenerator α β * NormedSpace.exp ((-u) • twoStateGenerator α β))) i j := by
      simp [Matrix.mul_apply, Finset.sum_add_distrib, sub_eq_add_neg, mul_neg]
    rw [hzero, Matrix.mul_assoc, sub_self]
  have hconst (i j : Fin 2) :
      (A t * NormedSpace.exp ((-t) • twoStateGenerator α β)) i j =
        (A 0 * NormedSpace.exp ((-0 : ℝ) • twoStateGenerator α β)) i j := by
    have hcont : Continuous (fun x ↦ (A x * NormedSpace.exp ((-x) • twoStateGenerator α β)) i j) :=
      continuous_iff_continuousAt.mpr fun x ↦ (hG_deriv x i j).continuousAt
    rcases le_total 0 t with ht0 | ht0
    · exact constant_of_has_deriv_right_zero hcont.continuousOn
        (fun x _ ↦ (hG_deriv x i j).hasDerivWithinAt) t ⟨ht0, le_rfl⟩
    · exact (constant_of_has_deriv_right_zero hcont.continuousOn
        (fun x _ ↦ (hG_deriv x i j).hasDerivWithinAt) 0 ⟨ht0, le_rfl⟩).symm
  have hA0 : A 0 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j
    · change (β + α * Real.exp (-(α + β) * 0)) / (α + β) = 1; simp [add_comm β α, h.ne']
    · change α * (1 - Real.exp (-(α + β) * 0)) / (α + β) = 0; simp
    · change β * (1 - Real.exp (-(α + β) * 0)) / (α + β) = 0; simp
    · change (α + β * Real.exp (-(α + β) * 0)) / (α + β) = 1; simp [h.ne']
  have hG_eq : A t * NormedSpace.exp ((-t) • twoStateGenerator α β) = 1 := by
    ext i j; rw [hconst i j, hA0, neg_zero, zero_smul, NormedSpace.exp_zero, Matrix.one_mul]
  calc NormedSpace.exp (t • twoStateGenerator α β)
      = (A t * NormedSpace.exp ((-t) • twoStateGenerator α β)) *
          NormedSpace.exp (t • twoStateGenerator α β) := by rw [hG_eq, Matrix.one_mul]
    _ = A t := by
        rw [Matrix.mul_assoc, ← exp_add_smul, neg_add_cancel, zero_smul, NormedSpace.exp_zero,
          Matrix.mul_one]

/-- Entrywise closed form for `NormedSpace.exp (t • twoStateGenerator α β)` when `0 < α + β`. -/
theorem exp_smul_twoStateGenerator_apply {α β : ℝ} (h : 0 < α + β) (t : ℝ) (i j : Fin 2) :
    NormedSpace.exp (t • twoStateGenerator α β) i j =
      if i = 0 then
        (if j = 0 then (β + α * Real.exp (-(α + β) * t)) / (α + β)
          else α * (1 - Real.exp (-(α + β) * t)) / (α + β))
      else
        (if j = 0 then β * (1 - Real.exp (-(α + β) * t)) / (α + β)
          else (α + β * Real.exp (-(α + β) * t)) / (α + β)) := by
  rw [exp_smul_twoStateGenerator h t]; rfl

/-- At uniformization rate `γ = α + β > 0`, `uniformizedChain (twoStateGenerator α β) (α + β)` has
identical rows `(β / (α + β), α / (α + β))`. -/
theorem uniformizedChain_twoStateGenerator {α β : ℝ} (h : 0 < α + β) :
    uniformizedChain (twoStateGenerator α β) (α + β) =
      Matrix.of fun (_ j : Fin 2) ↦ if j = 0 then β / (α + β) else α / (α + β) := by
  ext i j; rw [uniformizedChain_apply]
  fin_cases i <;> fin_cases j <;> simp [twoStateGenerator_apply] <;> field_simp [h.ne'] <;> ring

/-- For every `m ≥ 1`, `(uniformizedChain (twoStateGenerator α β) (α + β)) ^ m` has identical rows
`(β / (α + β), α / (α + β))`. -/
theorem uniformizedChain_twoStateGenerator_pow {α β : ℝ} (h : 0 < α + β) {m : ℕ}
    (hm : 1 ≤ m) :
    uniformizedChain (twoStateGenerator α β) (α + β) ^ m =
      Matrix.of fun (_ j : Fin 2) ↦ if j = 0 then β / (α + β) else α / (α + β) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm; clear hm
  induction k with
  | zero => simpa only [zero_add, pow_one] using uniformizedChain_twoStateGenerator h
  | succ k ih =>
    rw [pow_succ, ih, uniformizedChain_twoStateGenerator h]; ext i j; fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp [h.ne'] <;> ring

end Matrix

/-! ### 4. Domain-authentic `[Nontrivial]` witnesses on `Fin 2` -/

namespace ProbabilityTheory

section Witnesses

/-- Uniformized discrete-time row-stochastic transition matrix for `Matrix.twoStateGenerator 1 2`
at clock rate `Λ = 3`. -/
noncomputable def twoStateUniformizedMatrix : Matrix.rowStochastic ℝ≥0 (Fin 2) :=
  Matrix.uniformizedRowStochastic (Q := Matrix.twoStateGenerator 1 2)
    (Matrix.isMarkovGenerator_twoStateGenerator (by norm_num) (by norm_num))
    (by norm_num : (0 : ℝ) < 3)
    (fun i ↦ by rw [Matrix.departureRate_twoStateGenerator]; fin_cases i <;> norm_num)

/-- Canonical product probability measure `(infinitePi (expMeasure 3)) × (markovChainLaw ν κ)` on
`((ℕ → ℝ) × (ℕ → Fin 2))` driving `Matrix.twoStateGenerator 1 2`. -/
noncomputable def twoStateJumpMeasure (ν : Measure (Fin 2)) :
    Measure ((ℕ → ℝ) × (ℕ → Fin 2)) :=
  (Measure.infinitePi (fun _ : ℕ ↦ expMeasure (3 : ℝ))).prod
    (TauCeti.Probability.markovChainLaw ν
      (Matrix.rowStochastic.toKernel twoStateUniformizedMatrix))

/-- Uniformized two-state jump trajectory on `((ℕ → ℝ) × (ℕ → Fin 2))` driven by exponential
interarrival times `ω.1` and the embedded Markov chain `ω.2`. -/
noncomputable def twoStateJumpProcess (t : ℝ≥0) (ω : (ℕ → ℝ) × (ℕ → Fin 2)) : Fin 2 :=
  uniformizedJumpProcess (fun n ω ↦ ω.2 n)
    (TauCeti.Probability.renewalCountNat (fun n ω ↦ Real.toNNReal (ω.1 n))) t ω

/-- Positive witness: for any initial probability measure `ν` on `Fin 2`,
`ProbabilityTheory.twoStateJumpProcess` under `ProbabilityTheory.twoStateJumpMeasure ν` is an
`IsMarkovJumpProcess` with generator `Matrix.twoStateGenerator 1 2`. -/
theorem isMarkovJumpProcess_twoStateJumpProcess (ν : Measure (Fin 2)) [IsProbabilityMeasure ν] :
    IsMarkovJumpProcess (twoStateJumpMeasure ν) twoStateJumpProcess ν
      (Matrix.twoStateGenerator 1 2) := by
  have : IsProbabilityMeasure (expMeasure (3 : ℝ)) := isProbabilityMeasure_expMeasure (by norm_num)
  let μE : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ expMeasure (3 : ℝ))
  let μY := TauCeti.Probability.markovChainLaw ν
    (Matrix.rowStochastic.toKernel twoStateUniformizedMatrix)
  let E : ℕ → ((ℕ → ℝ) × (ℕ → Fin 2)) → ℝ≥0 := fun n ω ↦ Real.toNNReal (ω.1 n)
  have hE_indep : iIndepFun E (μE.prod μY) := by
    have hi := (iIndepFun_infinitePi (P := fun _ : ℕ ↦ expMeasure (3 : ℝ))
      (X := fun (_ : ℕ) (x : ℝ) ↦ x) fun _ ↦ measurable_id).comp
      (fun _ ↦ Real.toNNReal) (fun _ ↦ measurable_real_toNNReal)
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hi ⊢
    intro S sets hS
    have hpre (n : ℕ) :
        E n ⁻¹' sets n = ((fun w : ℕ → ℝ ↦ Real.toNNReal (w n)) ⁻¹' sets n) ×ˢ Set.univ := by
      ext ω; simp [E]
    have hinter : (⋂ i ∈ S, E i ⁻¹' sets i) =
        (⋂ i ∈ S, (fun w : ℕ → ℝ ↦ Real.toNNReal (w i)) ⁻¹' sets i) ×ˢ Set.univ := by
      ext ω; simp [E]
    rw [hinter, Measure.prod_prod, measure_univ, mul_one]
    have hset : (⋂ i ∈ S, (fun w : ℕ → ℝ ↦ Real.toNNReal (w i)) ⁻¹' sets i) =
        ⋂ i ∈ S, (Real.toNNReal ∘ fun ω : ℕ → ℝ ↦ ω i) ⁻¹' sets i := rfl
    dsimp only [μE]; rw [hset, hi S fun i hiS ↦ hS i hiS]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [hpre i, Measure.prod_prod, measure_univ, mul_one]; rfl
  have hE_law : ∀ n, HasLaw (fun ω ↦ (E n ω : ℝ)) (expMeasure (3 : ℝ)) (μE.prod μY) := fun n ↦ by
    have hcoord :
        HasLaw (fun ω : (ℕ → ℝ) × (ℕ → Fin 2) ↦ ω.1 n) (expMeasure (3 : ℝ)) (μE.prod μY) :=
      ⟨((measurable_pi_apply n).comp measurable_fst).aemeasurable, by
        rw [← Function.comp_def (fun w : ℕ → ℝ ↦ w n) Prod.fst,
          ← Measure.map_map (measurable_pi_apply n) measurable_fst, measurePreserving_fst.map_eq,
          Measure.infinitePi_map_eval]⟩
    refine hcoord.congr ?_
    filter_upwards [TauCeti.Probability.ae_pos_of_hasLaw_expMeasure hcoord] with ω hω
    simpa [E] using (Real.coe_toNNReal (ω.1 n) hω.le).symm
  change IsMarkovJumpProcess (μE.prod μY) twoStateJumpProcess ν (Matrix.twoStateGenerator 1 2)
  exact isMarkovJumpProcess_uniformized_of_expMeasure (Q := Matrix.twoStateGenerator 1 2)
    (Matrix.isMarkovGenerator_twoStateGenerator (by norm_num) (by norm_num))
    ‹IsProbabilityMeasure ν› (by norm_num : (0 : ℝ) < 3)
    (fun i ↦ by rw [Matrix.departureRate_twoStateGenerator]; fin_cases i <;> norm_num)
    (fun n ↦ (measurable_pi_apply n).comp measurable_snd)
    (by convert (measurePreserving_snd (μ := μE) (ν := μY)).hasLaw; rfl)
    (fun n ↦ measurable_real_toNNReal.comp ((measurable_pi_apply n).comp measurable_fst))
    hE_indep hE_law (indepFun_prod
      (measurable_pi_iff.mpr fun n ↦ measurable_real_toNNReal.comp (measurable_pi_apply n))
      measurable_id)

/-- Non-vacuity witness: there exists a genuine finite-state Markov jump process on
`(ℕ → ℝ) × (ℕ → Fin 2)` for `Matrix.twoStateGenerator 1 2` started at state `0`, together with its
exact time-`t` jump probability `(1 - exp (-3t)) / 3` and first-sojourn holding probability
`exp (-t)`. -/
theorem exists_isMarkovJumpProcess_twoStateGenerator_one_two :
    ∃ (P : Measure ((ℕ → ℝ) × (ℕ → Fin 2))) (X : ℝ≥0 → (ℕ → ℝ) × (ℕ → Fin 2) → Fin 2),
      IsMarkovJumpProcess P X (Measure.dirac 0) (Matrix.twoStateGenerator 1 2) ∧
      (∀ t : ℝ≥0, P.real {ω | X t ω = 1} = (1 - Real.exp (-3 * (t : ℝ))) / 3) ∧
      (∀ t : ℝ≥0, P {ω | ∀ s ∈ Set.Icc (0 : ℝ≥0) t, X s ω = 0} =
        ENNReal.ofReal (Real.exp (-(t : ℝ)))) := by
  have h := isMarkovJumpProcess_twoStateJumpProcess (Measure.dirac 0)
  refine ⟨twoStateJumpMeasure (Measure.dirac 0), twoStateJumpProcess, h, fun t ↦ ?_, fun t ↦ ?_⟩
  · rw [h.probReal_eval_eq t 1, Fin.sum_univ_two]
    have h0 : (Measure.dirac (0 : Fin 2)).real {0} = 1 := by simp [measureReal_def]
    have h1 : (Measure.dirac (0 : Fin 2)).real {1} = 0 := by simp [measureReal_def]
    rw [h0, h1, Matrix.exp_smul_twoStateGenerator_apply (by norm_num : (0 : ℝ) < 1 + 2)]; norm_num
  · rw [h.prob_forall_mem_Icc_eq_exp_diag t, Matrix.twoStateGenerator_apply]; simp

/-- The deterministic step trajectory `t ↦ if t < 1 then 0 else 1` is right-constant. -/
theorem isRightConstantPath_stepFinTwo :
    IsRightConstantPath (fun t : ℝ≥0 ↦ if t < 1 then (0 : Fin 2) else 1) := by
  intro t
  by_cases ht : t < 1
  · refine ⟨1 - t, tsub_pos_of_lt ht, fun s hs ↦ ?_⟩
    rw [add_tsub_cancel_of_le ht.le] at hs; simp [ht, hs.2]
  · exact ⟨1, one_pos, fun s hs ↦ by simp [ht, not_lt.mpr ((not_lt.mp ht).trans hs.1)]⟩

/-- Sharpness / negative witness: the deterministic right-constant step process
`fun t _ ↦ if t < 1 then 0 else 1` fails `ProbabilityTheory.IsMarkovJumpProcess` for
`Matrix.twoStateGenerator 1 2` under every measure `P` and initial distribution `ν`. -/
theorem not_isMarkovJumpProcess_stepFinTwo {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ν : Measure (Fin 2)) :
    ¬ IsMarkovJumpProcess P (fun t _ ↦ if t < 1 then (0 : Fin 2) else 1) ν
      (Matrix.twoStateGenerator 1 2) := by
  intro h
  have := h.isProbabilityMeasure_init
  have hprob := h.prob_eval_eq (1 / 2 : ℝ≥0) 1
  have hzero : {ω : Ω | (if (1 / 2 : ℝ≥0) < 1 then (0 : Fin 2) else 1) = 1} = ∅ := by ext ω; simp
  rw [hzero, measure_empty] at hprob
  have hpos_exp : 0 < (1 - Real.exp (-(1 + 2 : ℝ) * ((1 / 2 : ℝ≥0) : ℝ))) / 3 := by
    have hlt : Real.exp (-(1 + 2 : ℝ) * ((1 / 2 : ℝ≥0) : ℝ)) < 1 :=
      Real.exp_lt_one_iff.mpr (by norm_num)
    linarith
  have hterm (i₀ : Fin 2) :
      ENNReal.ofReal ((1 - Real.exp (-(1 + 2 : ℝ) * ((1 / 2 : ℝ≥0) : ℝ))) / 3) ≤
        ENNReal.ofReal
          (NormedSpace.exp (((1 / 2 : ℝ≥0) : ℝ) • Matrix.twoStateGenerator 1 2) i₀ 1) := by
    apply ENNReal.ofReal_le_ofReal
    rw [Matrix.exp_smul_twoStateGenerator_apply (by norm_num : (0 : ℝ) < 1 + 2)]
    fin_cases i₀
    · norm_num
    · have hexp_pos : 0 < Real.exp (-(1 + 2 : ℝ) * ((1 / 2 : ℝ≥0) : ℝ)) := Real.exp_pos _
      norm_num at *; linarith
  have hsum1 : ∑ i₀ : Fin 2, ν {i₀} = 1 := by
    rw [Fin.sum_univ_two, ← measure_union (Set.disjoint_singleton.mpr (by decide))
      (measurableSet_singleton 1)]
    have huniv : ({(0 : Fin 2)} ∪ {1} : Set (Fin 2)) = Set.univ := by
      ext x; fin_cases x <;> simp
    rw [huniv, measure_univ]
  have hle :
      ENNReal.ofReal ((1 - Real.exp (-(1 + 2 : ℝ) * ((1 / 2 : ℝ≥0) : ℝ))) / 3) ≤
        ∑ i₀ : Fin 2, ν {i₀} * ENNReal.ofReal
          (NormedSpace.exp (((1 / 2 : ℝ≥0) : ℝ) • Matrix.twoStateGenerator 1 2) i₀ 1) := by
    calc ENNReal.ofReal ((1 - Real.exp (-(1 + 2 : ℝ) * ((1 / 2 : ℝ≥0) : ℝ))) / 3)
        = (∑ i₀ : Fin 2, ν {i₀}) *
            ENNReal.ofReal ((1 - Real.exp (-(1 + 2 : ℝ) * ((1 / 2 : ℝ≥0) : ℝ))) / 3) := by
          rw [hsum1, one_mul]
      _ = ∑ i₀ : Fin 2, ν {i₀} *
            ENNReal.ofReal ((1 - Real.exp (-(1 + 2 : ℝ) * ((1 / 2 : ℝ≥0) : ℝ))) / 3) :=
          Finset.sum_mul _ _ _
      _ ≤ _ := Finset.sum_le_sum fun i₀ _ ↦ mul_le_mul_of_nonneg_left (hterm i₀) zero_le
  rw [← hprob] at hle; exact (ENNReal.ofReal_pos.mpr hpos_exp).not_ge hle

/-- Sharpness witness for `ProbabilityTheory.IsRightConstantPath`: the left-constant step
trajectory `t ↦ if t ≤ 1 then 0 else 1` fails right-constancy at `t = 1`. -/
theorem not_isRightConstantPath_leftStepFinTwo :
    ¬ IsRightConstantPath (fun t : ℝ≥0 ↦ if t ≤ 1 then (0 : Fin 2) else 1) := by
  intro h
  obtain ⟨δ, hδ, hconst⟩ := h 1
  have heq := hconst (1 + δ / 2) ⟨le_self_add, add_lt_add_right (half_lt_self hδ) 1⟩
  have hgt : ¬ 1 + δ / 2 ≤ 1 := not_le.mpr (lt_add_of_pos_right 1 (half_pos hδ))
  simp [hgt] at heq

end Witnesses

end ProbabilityTheory
