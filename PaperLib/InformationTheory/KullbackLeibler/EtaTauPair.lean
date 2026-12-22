/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# The $(\eta, \tau)$-Pair Distribution and Relative Entropy Reduction

This module defines the two-parameter $(\eta, \tau)$-pair distribution
`InformationTheory.etaTauPairPMF` and `InformationTheory.etaTauPairMeasure` on `Bool × Bool`,
establishes its Bernoulli marginals and affine mixture identity in $\tau$, evaluates its
Kullback–Leibler divergence at $\eta = 1 / 2$ via `InformationTheory.binaryKL`, and proves
finiteness for $\tau_1 < 1$ and monotonicity in $\eta \in [0, 1 / 2]$
(`InformationTheory.etaTauPairKL_le`), all unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `InformationTheory.etaTauPairPMF`: the $(\eta, \tau)$-pair probability mass function on
  `Bool × Bool`.
* `InformationTheory.etaTauPairMeasure`,
  `InformationTheory.instIsProbabilityMeasureEtaTauPairMeasure`: the associated probability
  measure on `Bool × Bool` and its `IsProbabilityMeasure` instance.

## Main results

* `InformationTheory.etaTauPairPMF_def`, `InformationTheory.etaTauPairPMF_true_true`,
  `InformationTheory.etaTauPairPMF_true_false`, `InformationTheory.etaTauPairPMF_false_true`,
  `InformationTheory.etaTauPairPMF_false_false`: definitional unfolding and point-mass evaluations
  of `etaTauPairPMF`.
* `InformationTheory.etaTauPairPMF_fst`, `InformationTheory.etaTauPairPMF_snd`: both marginals
  equal `bernoulliMeasure true false (unitInterval.symm η)` independently of $\tau$.
* `InformationTheory.etaTauPairMeasure_def`,
  `InformationTheory.etaTauPairMeasure_real_true_true`,
  `InformationTheory.etaTauPairMeasure_real_true_false`,
  `InformationTheory.etaTauPairMeasure_real_false_true`,
  `InformationTheory.etaTauPairMeasure_real_false_false`,
  `InformationTheory.etaTauPairMeasure_finset_sum`: real singleton masses and the affine mixture
  identity in $\tau$.
* `InformationTheory.klDiv_etaTauPairMeasure_half`: closed-form reduction of `klDiv` at
  $\eta = 1 / 2$ to `InformationTheory.binaryKL`.
* `InformationTheory.etaTauPairKL_le`, `InformationTheory.etaTauPairKL_ne_top`,
  `InformationTheory.toReal_etaTauPairKL_le`: finiteness for $\tau_1 < 1$ and bias monotonicity
  maximizing relative entropy at $\eta = 1 / 2$.

## References

* T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley-Interscience,
  Hoboken, NJ, 2006, Ch. 2, doi:10.1002/047174882X, ISBN 978-0-471-24195-9.
* I. Csiszár and J. Körner, *Information Theory: Coding Theorems for Discrete Memoryless Systems*,
  2nd ed., Cambridge University Press, 2011, Ch. 1 and Ch. 3, ISBN 978-0-521-19681-9.
* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Probability Theory and Stochastic
  Modelling **99**, Springer Nature Switzerland, 2021, Ch. 1 and Ch. 4,
  doi:10.1007/978-3-030-61871-1, ISBN 978-3-030-61870-4.
* Jun Chen, Shun Watanabe, Lei Yu, *On The Most Discriminative Boolean Functions for Correlated
  Sources*, arXiv:2607.28162 (2026) (source licensed under CC BY 4.0).

## Tags

Kullback-Leibler divergence, binary KL, Bernoulli distribution, probability mass function,
monotonicity
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval

namespace InformationTheory

section EtaTauPair

private def etaTauWeight (η τ : unitInterval) : Bool × Bool → ℝ
  | (true, true) => (1 - (η : ℝ)) ^ 2 + (η : ℝ) * (1 - (η : ℝ)) * (τ : ℝ)
  | (true, false) => (η : ℝ) * (1 - (η : ℝ)) * (1 - (τ : ℝ))
  | (false, true) => (η : ℝ) * (1 - (η : ℝ)) * (1 - (τ : ℝ))
  | (false, false) => (η : ℝ) ^ 2 + (η : ℝ) * (1 - (η : ℝ)) * (τ : ℝ)

private lemma etaTauWeight_nonneg (η τ : unitInterval) (b : Bool × Bool) :
    0 ≤ etaTauWeight η τ b := by
  have hη0 : 0 ≤ (η : ℝ) := η.property.1
  have hη1 : 0 ≤ 1 - (η : ℝ) := sub_nonneg.mpr η.property.2
  have hτ0 : 0 ≤ (τ : ℝ) := τ.property.1
  have hτ1 : 0 ≤ 1 - (τ : ℝ) := sub_nonneg.mpr τ.property.2
  rcases b with ⟨_ | _, _ | _⟩ <;> dsimp [etaTauWeight] <;> positivity

/-- The `(η, τ)`-pair joint probability mass function on `Bool × Bool`, assigning mass
`(1 - η)^2 + η(1 - η)τ` to `(true, true)`, `η(1 - η)(1 - τ)` to `(true, false)` and
`(false, true)`, and `η^2 + η(1 - η)τ` to `(false, false)`. -/
@[expose]
def etaTauPairPMF (η τ : unitInterval) : PMF (Bool × Bool) :=
  PMF.ofFintype
    (fun b ↦ ENNReal.ofReal <| match b with
      | (true, true) => (1 - (η : ℝ)) ^ 2 + (η : ℝ) * (1 - (η : ℝ)) * (τ : ℝ)
      | (true, false) => (η : ℝ) * (1 - (η : ℝ)) * (1 - (τ : ℝ))
      | (false, true) => (η : ℝ) * (1 - (η : ℝ)) * (1 - (τ : ℝ))
      | (false, false) => (η : ℝ) ^ 2 + (η : ℝ) * (1 - (η : ℝ)) * (τ : ℝ))
    (by
      rw [← ENNReal.ofReal_sum_of_nonneg]
      · simp_rw [Fintype.sum_prod_type, Fintype.sum_bool]
        rw [show ((1 - (η : ℝ)) ^ 2 + (η : ℝ) * (1 - (η : ℝ)) * (τ : ℝ) +
            (η : ℝ) * (1 - (η : ℝ)) * (1 - (τ : ℝ))) +
            ((η : ℝ) * (1 - (η : ℝ)) * (1 - (τ : ℝ)) +
              ((η : ℝ) ^ 2 + (η : ℝ) * (1 - (η : ℝ)) * (τ : ℝ))) = 1 by ring,
          ENNReal.ofReal_one]
      · intro b _
        exact etaTauWeight_nonneg η τ b)

/-- Definitional unfolding of `InformationTheory.etaTauPairPMF`. -/
lemma etaTauPairPMF_def (η τ : unitInterval) : etaTauPairPMF η τ =
    PMF.ofFintype
      (fun b ↦ ENNReal.ofReal <| match b with
        | (true, true) => (1 - (η : ℝ)) ^ 2 + (η : ℝ) * (1 - (η : ℝ)) * (τ : ℝ)
        | (true, false) => (η : ℝ) * (1 - (η : ℝ)) * (1 - (τ : ℝ))
        | (false, true) => (η : ℝ) * (1 - (η : ℝ)) * (1 - (τ : ℝ))
        | (false, false) => (η : ℝ) ^ 2 + (η : ℝ) * (1 - (η : ℝ)) * (τ : ℝ))
      (by
        rw [← ENNReal.ofReal_sum_of_nonneg]
        · simp_rw [Fintype.sum_prod_type, Fintype.sum_bool]
          rw [show ((1 - (η : ℝ)) ^ 2 + (η : ℝ) * (1 - (η : ℝ)) * (τ : ℝ) +
              (η : ℝ) * (1 - (η : ℝ)) * (1 - (τ : ℝ))) +
              ((η : ℝ) * (1 - (η : ℝ)) * (1 - (τ : ℝ)) +
                ((η : ℝ) ^ 2 + (η : ℝ) * (1 - (η : ℝ)) * (τ : ℝ))) = 1 by ring,
            ENNReal.ofReal_one]
        · intro b _
          exact etaTauWeight_nonneg η τ b) :=
  rfl

private lemma etaTauPairPMF_apply (η τ : unitInterval) (b : Bool × Bool) :
    etaTauPairPMF η τ b = ENNReal.ofReal (etaTauWeight η τ b) := by
  rcases b with ⟨_ | _, _ | _⟩ <;> rfl

/-- Point mass of `etaTauPairPMF η τ` at `(true, true)`. -/
@[simp]
theorem etaTauPairPMF_true_true (η τ : unitInterval) :
    etaTauPairPMF η τ (true, true) =
      ENNReal.ofReal ((1 - (η : ℝ)) ^ 2 + (η : ℝ) * (1 - (η : ℝ)) * (τ : ℝ)) :=
  rfl

/-- Point mass of `etaTauPairPMF η τ` at `(true, false)`. -/
@[simp]
theorem etaTauPairPMF_true_false (η τ : unitInterval) :
    etaTauPairPMF η τ (true, false) =
      ENNReal.ofReal ((η : ℝ) * (1 - (η : ℝ)) * (1 - (τ : ℝ))) :=
  rfl

/-- Point mass of `etaTauPairPMF η τ` at `(false, true)`. -/
@[simp]
theorem etaTauPairPMF_false_true (η τ : unitInterval) :
    etaTauPairPMF η τ (false, true) =
      ENNReal.ofReal ((η : ℝ) * (1 - (η : ℝ)) * (1 - (τ : ℝ))) :=
  rfl

/-- Point mass of `etaTauPairPMF η τ` at `(false, false)`. -/
@[simp]
theorem etaTauPairPMF_false_false (η τ : unitInterval) :
    etaTauPairPMF η τ (false, false) =
      ENNReal.ofReal ((η : ℝ) ^ 2 + (η : ℝ) * (1 - (η : ℝ)) * (τ : ℝ)) :=
  rfl

private lemma bernoulliMeasure_symm_toPMF_apply (η : unitInterval) (x : Bool) :
    (bernoulliMeasure true false (unitInterval.symm η)).toPMF x =
      ENNReal.ofReal (if x then 1 - (η : ℝ) else (η : ℝ)) := by
  rw [Measure.toPMF_apply]
  rcases x with _ | _
  · rw [bernoulliMeasure_apply_of_notMem_of_mem _ (measurableSet_singleton false) (by simp) rfl,
      ← ENNReal.ofReal_coe_nnreal]
    simp only [Bool.false_eq_true, ↓reduceIte, unitInterval.coe_toNNReal, unitInterval.symm_symm]
  · rw [bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton true) rfl (by simp),
      ← ENNReal.ofReal_coe_nnreal]
    simp only [↓reduceIte, unitInterval.coe_toNNReal, unitInterval.coe_symm_eq]

/-- The first marginal of `etaTauPairPMF η τ` is `bernoulliMeasure true false (unitInterval.symm η)`
(independent of `τ`). -/
@[simp]
theorem etaTauPairPMF_fst (η τ : unitInterval) :
    (etaTauPairPMF η τ).map Prod.fst =
      (bernoulliMeasure true false (unitInterval.symm η)).toPMF := by
  ext x
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_bool]
  rw [bernoulliMeasure_symm_toPMF_apply]
  rcases x with _ | _
  · simp only [Bool.false_eq_true, ↓reduceIte, zero_add, add_zero]
    rw [etaTauPairPMF_apply, etaTauPairPMF_apply, add_comm,
      ← ENNReal.ofReal_add (etaTauWeight_nonneg η τ (false, false))
        (etaTauWeight_nonneg η τ (false, true))]
    congr 1
    dsimp only [etaTauWeight]
    ring
  · simp only [Bool.true_eq_false, ↓reduceIte, add_zero]
    rw [etaTauPairPMF_apply, etaTauPairPMF_apply, add_comm,
      ← ENNReal.ofReal_add (etaTauWeight_nonneg η τ (true, false))
        (etaTauWeight_nonneg η τ (true, true))]
    congr 1
    dsimp only [etaTauWeight]
    ring

/-- The second marginal of `etaTauPairPMF η τ` is
`bernoulliMeasure true false (unitInterval.symm η)` (independent of `τ`). -/
@[simp]
theorem etaTauPairPMF_snd (η τ : unitInterval) :
    (etaTauPairPMF η τ).map Prod.snd =
      (bernoulliMeasure true false (unitInterval.symm η)).toPMF := by
  ext y
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_bool]
  rw [bernoulliMeasure_symm_toPMF_apply]
  rcases y with _ | _
  · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
    rw [etaTauPairPMF_apply, etaTauPairPMF_apply, add_comm,
      ← ENNReal.ofReal_add (etaTauWeight_nonneg η τ (false, false))
        (etaTauWeight_nonneg η τ (true, false))]
    congr 1
    dsimp only [etaTauWeight]
    ring
  · simp only [Bool.true_eq_false, ↓reduceIte, add_zero]
    rw [etaTauPairPMF_apply, etaTauPairPMF_apply, add_comm,
      ← ENNReal.ofReal_add (etaTauWeight_nonneg η τ (false, true))
        (etaTauWeight_nonneg η τ (true, true))]
    congr 1
    dsimp only [etaTauWeight]
    ring

/-- The `(η, τ)`-pair probability measure on `Bool × Bool`. -/
@[expose]
def etaTauPairMeasure (η τ : unitInterval) : Measure (Bool × Bool) :=
  (etaTauPairPMF η τ).toMeasure

/-- Definitional unfolding of `InformationTheory.etaTauPairMeasure`. -/
lemma etaTauPairMeasure_def (η τ : unitInterval) :
    etaTauPairMeasure η τ = (etaTauPairPMF η τ).toMeasure := rfl

/-- `InformationTheory.etaTauPairMeasure η τ` is a probability measure. -/
instance instIsProbabilityMeasureEtaTauPairMeasure (η τ : unitInterval) :
    IsProbabilityMeasure (etaTauPairMeasure η τ) :=
  PMF.toMeasure.isProbabilityMeasure _

private lemma etaTauPairMeasure_real_singleton (η τ : unitInterval) (b : Bool × Bool) :
    (etaTauPairMeasure η τ).real {b} = etaTauWeight η τ b := by
  rw [etaTauPairMeasure, Measure.real,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    etaTauPairPMF_apply, ENNReal.toReal_ofReal (etaTauWeight_nonneg η τ b)]

/-- Real singleton mass of `etaTauPairMeasure η τ` at `(true, true)`. -/
@[simp]
theorem etaTauPairMeasure_real_true_true (η τ : unitInterval) :
    (etaTauPairMeasure η τ).real {(true, true)} =
      (1 - (η : ℝ)) ^ 2 + (η : ℝ) * (1 - (η : ℝ)) * (τ : ℝ) :=
  etaTauPairMeasure_real_singleton η τ (true, true)

/-- Real singleton mass of `etaTauPairMeasure η τ` at `(true, false)`. -/
@[simp]
theorem etaTauPairMeasure_real_true_false (η τ : unitInterval) :
    (etaTauPairMeasure η τ).real {(true, false)} =
      (η : ℝ) * (1 - (η : ℝ)) * (1 - (τ : ℝ)) :=
  etaTauPairMeasure_real_singleton η τ (true, false)

/-- Real singleton mass of `etaTauPairMeasure η τ` at `(false, true)`. -/
@[simp]
theorem etaTauPairMeasure_real_false_true (η τ : unitInterval) :
    (etaTauPairMeasure η τ).real {(false, true)} =
      (η : ℝ) * (1 - (η : ℝ)) * (1 - (τ : ℝ)) :=
  etaTauPairMeasure_real_singleton η τ (false, true)

/-- Real singleton mass of `etaTauPairMeasure η τ` at `(false, false)`. -/
@[simp]
theorem etaTauPairMeasure_real_false_false (η τ : unitInterval) :
    (etaTauPairMeasure η τ).real {(false, false)} =
      (η : ℝ) ^ 2 + (η : ℝ) * (1 - (η : ℝ)) * (τ : ℝ) :=
  etaTauPairMeasure_real_singleton η τ (false, false)

private lemma finset_sum_affine_weight {ι : Type*} (s : Finset ι) (w x : ι → ℝ)
    (hw : ∑ i ∈ s, w i = 1) (a b : ℝ) :
    ∑ i ∈ s, w i * (a + b * x i) = a + b * ∑ i ∈ s, w i * x i := by
  calc ∑ i ∈ s, w i * (a + b * x i)
      = ∑ i ∈ s, (w i * a + b * (w i * x i)) := Finset.sum_congr rfl fun i _ ↦ by ring
    _ = (∑ i ∈ s, w i) * a + b * ∑ i ∈ s, w i * x i := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    _ = a + b * ∑ i ∈ s, w i * x i := by rw [hw, one_mul]

/-- Affine mixture identity in `τ` for `etaTauPairMeasure`: any finite convex combination of
`etaTauPairMeasure η (τ i)` equals `etaTauPairMeasure η τ̄` where `τ̄ = ∑ i, w i * τ i`. -/
theorem etaTauPairMeasure_finset_sum {ι : Type*} (s : Finset ι) (w : ι → ℝ≥0)
    (hw : ∑ i ∈ s, w i = 1) (η : unitInterval) (τ : ι → unitInterval) :
    ∑ i ∈ s, w i • etaTauPairMeasure η (τ i) =
      etaTauPairMeasure η
        ⟨∑ i ∈ s, (w i : ℝ) * (τ i : ℝ), by
          have hw_real : ∑ i ∈ s, (w i : ℝ) = 1 := by exact_mod_cast hw
          refine ⟨Finset.sum_nonneg fun i _ ↦ mul_nonneg (w i).val_nonneg (τ i).property.1, ?_⟩
          calc ∑ i ∈ s, (w i : ℝ) * (τ i : ℝ)
              ≤ ∑ i ∈ s, (w i : ℝ) * 1 :=
                Finset.sum_le_sum fun i _ ↦
                  mul_le_mul_of_nonneg_left (τ i).property.2 (w i).val_nonneg
            _ = 1 := by simpa using hw_real⟩ := by
  classical
  have hw_real : ∑ i ∈ s, (w i : ℝ) = 1 := by exact_mod_cast hw
  refine Measure.ext_of_singleton fun b ↦ ?_
  rw [FunLike.coe_sum, Finset.sum_apply]
  have hsing : ∀ (p : PMF (Bool × Bool)) (x : Bool × Bool), p.toMeasure {x} = p x := fun p x ↦
    PMF.toMeasure_apply_singleton p x (measurableSet_singleton x)
  have hterm : ∀ i ∈ s, (w i • etaTauPairMeasure η (τ i)) {b} =
      ENNReal.ofReal ((w i : ℝ) * etaTauWeight η (τ i) b) := fun i _ ↦ by
    rw [Measure.coe_nnreal_smul_apply, etaTauPairMeasure, hsing, etaTauPairPMF_apply,
      ← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_mul (w i).val_nonneg).symm
  rw [Finset.sum_congr rfl hterm, etaTauPairMeasure, hsing, etaTauPairPMF_apply,
    ← ENNReal.ofReal_sum_of_nonneg]
  · congr 1
    rcases b with ⟨_ | _, _ | _⟩ <;> dsimp only [etaTauWeight]
    · exact finset_sum_affine_weight s (fun i ↦ (w i : ℝ)) (fun i ↦ (τ i : ℝ)) hw_real
        ((η : ℝ) ^ 2) ((η : ℝ) * (1 - (η : ℝ)))
    · simp_rw [show ∀ t : ℝ, (η : ℝ) * (1 - (η : ℝ)) * (1 - t) =
          (η : ℝ) * (1 - (η : ℝ)) + (-((η : ℝ) * (1 - (η : ℝ)))) * t from fun _ ↦ by ring]
      exact finset_sum_affine_weight s (fun i ↦ (w i : ℝ)) (fun i ↦ (τ i : ℝ)) hw_real
        ((η : ℝ) * (1 - (η : ℝ))) (-((η : ℝ) * (1 - (η : ℝ))))
    · simp_rw [show ∀ t : ℝ, (η : ℝ) * (1 - (η : ℝ)) * (1 - t) =
          (η : ℝ) * (1 - (η : ℝ)) + (-((η : ℝ) * (1 - (η : ℝ)))) * t from fun _ ↦ by ring]
      exact finset_sum_affine_weight s (fun i ↦ (w i : ℝ)) (fun i ↦ (τ i : ℝ)) hw_real
        ((η : ℝ) * (1 - (η : ℝ))) (-((η : ℝ) * (1 - (η : ℝ))))
    · exact finset_sum_affine_weight s (fun i ↦ (w i : ℝ)) (fun i ↦ (τ i : ℝ)) hw_real
        ((1 - (η : ℝ)) ^ 2) ((η : ℝ) * (1 - (η : ℝ)))
  · exact fun i _ ↦ mul_nonneg (w i).val_nonneg (etaTauWeight_nonneg η (τ i) b)

private noncomputable def etaTauKLPhi (η x y : ℝ) : ℝ :=
  (1 - η) * (1 - η * x) * Real.log ((1 - η * x) / (1 - η * y)) +
    2 * η * (1 - η) * x * Real.log (x / y) +
    η * (1 - (1 - η) * x) * Real.log ((1 - (1 - η) * x) / (1 - (1 - η) * y))

private noncomputable def etaTauKLF (η x y : ℝ) : ℝ :=
  (-1 - x + 2 * η * x) * Real.log ((1 - η * x) / (1 - η * y)) +
    2 * (1 - 2 * η) * x * Real.log (x / y) +
    (1 - x + 2 * η * x) * Real.log ((1 - (1 - η) * x) / (1 - (1 - η) * y)) +
    (1 - 2 * η) * (x - y) * (y - 1) / ((1 - η * y) * (1 - (1 - η) * y))

private noncomputable def etaTauKLF₁ (η x y : ℝ) : ℝ :=
  -(1 - 2 * η) * Real.log ((1 - η * x) / (1 - η * y)) +
    2 * (1 - 2 * η) * Real.log (x / y) -
    (1 - 2 * η) * Real.log ((1 - (1 - η) * x) / (1 - (1 - η) * y)) +
    (1 - 2 * η) * (1 - x) / ((1 - η * x) * (1 - (1 - η) * x)) +
    (1 - 2 * η) * (y - 1) / ((1 - η * y) * (1 - (1 - η) * y))

private noncomputable def etaTauKLF₂ (η x _y : ℝ) : ℝ :=
  (1 - 2 * η) * (1 - x) * (2 - x) /
    (x * (1 - x * η) ^ 2 * (1 - x * (1 - η)) ^ 2)

private lemma etaTau_pos_of_mem {η x : ℝ}
    (hη : η ∈ Set.Ioo (0 : ℝ) (2 / 3)) (hx : x ∈ Set.Ioo (0 : ℝ) (1 + η / 2)) :
    0 < 1 - η ∧ 0 < 1 - η * x ∧ 0 < 1 - (1 - η) * x := by
  have h1η : 0 < 1 - η := by linarith [hη.2]
  have hηx : η * x < 1 := by
    have hlt : η * x < η * (1 + η / 2) := mul_lt_mul_of_pos_left hx.2 hη.1
    nlinarith [hη.1, hη.2]
  have h1ηx : (1 - η) * x < 1 := by
    have hlt : (1 - η) * x < (1 - η) * (1 + η / 2) := mul_lt_mul_of_pos_left hx.2 h1η
    nlinarith [hη.1, hη.2]
  exact ⟨h1η, sub_pos.mpr hηx, sub_pos.mpr h1ηx⟩

private lemma klDiv_etaTauPairMeasure_eq_ofReal_etaTauKLPhi
    {τ₀ τ₁ η : unitInterval} (hτ₁ : (τ₁ : ℝ) < 1)
    (hη0 : 0 < (η : ℝ)) (hη1 : (η : ℝ) < 1) :
    klDiv (etaTauPairMeasure η τ₀) (etaTauPairMeasure η τ₁) =
      ENNReal.ofReal (etaTauKLPhi (η : ℝ) (1 - (τ₀ : ℝ)) (1 - (τ₁ : ℝ))) := by
  -- Step 1: Express `klDiv` via the finite `Bool × Bool` matrix relative-entropy identity.
  set P : Matrix Bool Bool ℝ :=
    Matrix.of fun i j ↦ (etaTauPairMeasure η τ₀).real {(i, j)}
  set K : Matrix Bool Bool ℝ :=
    Matrix.of fun i j ↦ (etaTauPairMeasure η τ₁).real {(i, j)}
  have h1η : 0 < 1 - (η : ℝ) := sub_pos.mpr hη1
  have hy_pos : 0 < 1 - (τ₁ : ℝ) := sub_pos.mpr hτ₁
  have hK_pos : ∀ i j : Bool, 0 < K i j := by
    rintro (_ | _) (_ | _) <;> simp only [K, Matrix.of_apply]
    · rw [etaTauPairMeasure_real_false_false]
      nlinarith [sq_pos_of_pos hη0, τ₁.property.1]
    · rw [etaTauPairMeasure_real_false_true]
      positivity
    · rw [etaTauPairMeasure_real_true_false]
      positivity
    · rw [etaTauPairMeasure_real_true_true]
      nlinarith [sq_pos_of_pos h1η, τ₁.property.1]
  have hkl := Measure.klDiv_eq_ofReal_relEntropy_add_mass_correction_of_real_singleton
    (etaTauPairMeasure η τ₀) (etaTauPairMeasure η τ₁) P K
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun i j h0 ↦ absurd h0 (hK_pos i j).ne')
  rw [probReal_univ, probReal_univ, add_sub_cancel_right] at hkl
  -- Step 2: Simplify the four-term matrix entropy sum into `etaTauKLPhi η (1 - τ₀) (1 - τ₁)`.
  rw [hkl]
  congr 1
  rw [Matrix.relEntropy_def]
  simp_rw [Fintype.sum_bool]
  simp only [P, K, Matrix.of_apply, etaTauPairMeasure_real_true_true,
    etaTauPairMeasure_real_true_false, etaTauPairMeasure_real_false_true,
    etaTauPairMeasure_real_false_false]
  set x : ℝ := 1 - (τ₀ : ℝ)
  set y : ℝ := 1 - (τ₁ : ℝ)
  have hx0 : 0 ≤ x := sub_nonneg.mpr τ₀.property.2
  have h1ηx : 0 < 1 - (η : ℝ) * x := by nlinarith [τ₀.property.1]
  have h1ηy : 0 < 1 - (η : ℝ) * y := by nlinarith [τ₁.property.1]
  have h11ηx : 0 < 1 - (1 - (η : ℝ)) * x := by nlinarith [τ₀.property.1]
  have h11ηy : 0 < 1 - (1 - (η : ℝ)) * y := by nlinarith [τ₁.property.1]
  have ha1 : (1 - (η : ℝ)) ^ 2 + (η : ℝ) * (1 - (η : ℝ)) * (τ₀ : ℝ) =
      (1 - (η : ℝ)) * (1 - (η : ℝ) * x) := by dsimp [x]; ring
  have hb1 : (1 - (η : ℝ)) ^ 2 + (η : ℝ) * (1 - (η : ℝ)) * (τ₁ : ℝ) =
      (1 - (η : ℝ)) * (1 - (η : ℝ) * y) := by dsimp [y]; ring
  have ha0 : (η : ℝ) ^ 2 + (η : ℝ) * (1 - (η : ℝ)) * (τ₀ : ℝ) =
      (η : ℝ) * (1 - (1 - (η : ℝ)) * x) := by dsimp [x]; ring
  have hb0 : (η : ℝ) ^ 2 + (η : ℝ) * (1 - (η : ℝ)) * (τ₁ : ℝ) =
      (η : ℝ) * (1 - (1 - (η : ℝ)) * y) := by dsimp [y]; ring
  have hlog_tt : Real.log (((1 - (η : ℝ)) * (1 - (η : ℝ) * x)) /
      ((1 - (η : ℝ)) * (1 - (η : ℝ) * y))) =
      Real.log ((1 - (η : ℝ) * x) / (1 - (η : ℝ) * y)) := by
    congr 1; field_simp [h1η.ne', h1ηy.ne']
  have hlog_ff : Real.log (((η : ℝ) * (1 - (1 - (η : ℝ)) * x)) /
      ((η : ℝ) * (1 - (1 - (η : ℝ)) * y))) =
      Real.log ((1 - (1 - (η : ℝ)) * x) / (1 - (1 - (η : ℝ)) * y)) := by
    congr 1; field_simp [hη0.ne', h11ηy.ne']
  have hlog_tf : Real.log (((η : ℝ) * (1 - (η : ℝ)) * x) /
      ((η : ℝ) * (1 - (η : ℝ)) * y)) = Real.log (x / y) := by
    congr 1; field_simp [hη0.ne', h1η.ne', hy_pos.ne']
  rw [ha1, hb1, ha0, hb0]
  change _ = etaTauKLPhi (η : ℝ) x y
  dsimp only [etaTauKLPhi]
  rw [← hlog_tt, ← hlog_ff, ← hlog_tf]
  have hp11 : 0 < (1 - (η : ℝ)) * (1 - (η : ℝ) * x) := mul_pos h1η h1ηx
  have hq11 : 0 < (1 - (η : ℝ)) * (1 - (η : ℝ) * y) := mul_pos h1η h1ηy
  have hp00 : 0 < (η : ℝ) * (1 - (1 - (η : ℝ)) * x) := mul_pos hη0 h11ηx
  have hq00 : 0 < (η : ℝ) * (1 - (1 - (η : ℝ)) * y) := mul_pos hη0 h11ηy
  have hq10 : 0 < (η : ℝ) * (1 - (η : ℝ)) * y := mul_pos (mul_pos hη0 h1η) hy_pos
  rw [Real.log_div hp11.ne' hq11.ne', Real.log_div hp00.ne' hq00.ne']
  rcases hx0.eq_or_lt with hx_eq | hx_pos
  · rw [← hx_eq]
    simp only [mul_zero, zero_mul, Real.log_zero, sub_zero, zero_div]
    ring
  · have hp10 : 0 < (η : ℝ) * (1 - (η : ℝ)) * x := mul_pos (mul_pos hη0 h1η) hx_pos
    rw [Real.log_div hp10.ne' hq10.ne']
    ring

/-- Closed-form evaluation of `klDiv` at `η = 1 / 2` in terms of `binaryKL`. -/
theorem klDiv_etaTauPairMeasure_half (τ₀ τ₁ : unitInterval) :
    klDiv (etaTauPairMeasure ⟨1 / 2, by norm_num⟩ τ₀)
        (etaTauPairMeasure ⟨1 / 2, by norm_num⟩ τ₁) =
      binaryKL
        ⟨(1 + (τ₀ : ℝ)) / 2, ⟨by linarith [τ₀.property.1], by linarith [τ₀.property.2]⟩⟩
        ⟨(1 + (τ₁ : ℝ)) / 2, ⟨by linarith [τ₁.property.1], by linarith [τ₁.property.2]⟩⟩ := by
  have hhalf_pos : (0 : ℝ) < (⟨1 / 2, by norm_num⟩ : unitInterval) := by norm_num
  have hhalf_lt : ((⟨1 / 2, by norm_num⟩ : unitInterval) : ℝ) < 1 := by norm_num
  rcases eq_or_lt_of_le τ₁.property.2 with hτ₁_one | hτ₁_lt
  · -- Case 1: Boundary `τ₁ = 1`, splitting on `τ₀ = 1` vs `τ₀ < 1`.
    have hτ₁_eq : τ₁ = 1 := Subtype.ext hτ₁_one
    have hp1 :
        (⟨(1 + (τ₁ : ℝ)) / 2, ⟨by linarith [τ₁.property.1], by linarith [τ₁.property.2]⟩⟩ :
          unitInterval) = 1 := by
      ext; simp [hτ₁_one]
    rw [hp1, binaryKL_one_right]
    rcases eq_or_lt_of_le τ₀.property.2 with hτ₀_one | hτ₀_lt
    · have hτ₀_eq : τ₀ = 1 := Subtype.ext hτ₀_one
      have hp0 :
          (⟨(1 + (τ₀ : ℝ)) / 2, ⟨by linarith [τ₀.property.1], by linarith [τ₀.property.2]⟩⟩ :
            unitInterval) = 1 := by
        ext; simp [hτ₀_one]
      have hite : (if (⟨(1 + (τ₀ : ℝ)) / 2,
          ⟨by linarith [τ₀.property.1], by linarith [τ₀.property.2]⟩⟩ : unitInterval) =
            1 then (0 : ℝ≥0∞)
          else ∞) = 0 := ite_eq_left hp0
      rw [hite, hτ₀_eq, hτ₁_eq, klDiv_self]
    · have hp0_ne :
          (⟨(1 + (τ₀ : ℝ)) / 2, ⟨by linarith [τ₀.property.1], by linarith [τ₀.property.2]⟩⟩ :
            unitInterval) ≠ 1 := by
        intro h
        have hv := congrArg Subtype.val h
        change (1 + (τ₀ : ℝ)) / 2 = 1 at hv
        linarith
      have hite : (if (⟨(1 + (τ₀ : ℝ)) / 2,
          ⟨by linarith [τ₀.property.1], by linarith [τ₀.property.2]⟩⟩ : unitInterval) =
            1 then (0 : ℝ≥0∞)
          else ∞) = ∞ := ite_eq_right hp0_ne
      rw [hite]
      refine klDiv_of_not_ac fun hac ↦ ?_
      have hsing0 := PMF.toMeasure_apply_singleton
        (etaTauPairPMF ⟨1 / 2, by norm_num⟩ τ₀) (true, false) (measurableSet_singleton _)
      have hsing1 := PMF.toMeasure_apply_singleton
        (etaTauPairPMF ⟨1 / 2, by norm_num⟩ τ₁) (true, false) (measurableSet_singleton _)
      have h0 : etaTauPairMeasure ⟨1 / 2, by norm_num⟩ τ₀ {(true, false)} = 0 := by
        refine hac ?_
        rw [etaTauPairMeasure, hsing1, etaTauPairPMF_true_false, hτ₁_one]
        simp
      rw [etaTauPairMeasure, hsing0, etaTauPairPMF_true_false, ENNReal.ofReal_eq_zero] at h0
      change (1 / 2 : ℝ) * (1 - 1 / 2) * (1 - (τ₀ : ℝ)) ≤ 0 at h0
      linarith
  · -- Case 2: Interior `τ₁ < 1`, matching `etaTauKLPhi` against `binaryKL_of_pos_of_lt_one`.
    rw [klDiv_etaTauPairMeasure_eq_ofReal_etaTauKLPhi hτ₁_lt hhalf_pos hhalf_lt]
    have hq0 : 0 < (1 + (τ₁ : ℝ)) / 2 := by linarith [τ₁.property.1]
    have hq1 : (1 + (τ₁ : ℝ)) / 2 < 1 := by linarith
    rw [binaryKL_of_pos_of_lt_one _ hq0 hq1]
    congr 1
    change etaTauKLPhi (1 / 2) (1 - (τ₀ : ℝ)) (1 - (τ₁ : ℝ)) =
      (1 + (τ₀ : ℝ)) / 2 * Real.log (((1 + (τ₀ : ℝ)) / 2) / ((1 + (τ₁ : ℝ)) / 2)) +
      (1 - (1 + (τ₀ : ℝ)) / 2) *
        Real.log ((1 - (1 + (τ₀ : ℝ)) / 2) / (1 - (1 + (τ₁ : ℝ)) / 2))
    dsimp only [etaTauKLPhi]
    have h1 : (1 - (1 / 2 : ℝ) * (1 - (τ₀ : ℝ))) / (1 - (1 / 2 : ℝ) * (1 - (τ₁ : ℝ))) =
        ((1 + (τ₀ : ℝ)) / 2) / ((1 + (τ₁ : ℝ)) / 2) := by
      have hpos : (1 + (τ₁ : ℝ)) / 2 ≠ 0 := hq0.ne'
      field_simp; ring
    have h2 : (1 - (1 - (1 / 2 : ℝ)) * (1 - (τ₀ : ℝ))) /
        (1 - (1 - (1 / 2 : ℝ)) * (1 - (τ₁ : ℝ))) =
        ((1 + (τ₀ : ℝ)) / 2) / ((1 + (τ₁ : ℝ)) / 2) := by
      have hpos : (1 + (τ₁ : ℝ)) / 2 ≠ 0 := hq0.ne'
      field_simp; ring
    have h3 : (1 - (τ₀ : ℝ)) / (1 - (τ₁ : ℝ)) =
        (1 - (1 + (τ₀ : ℝ)) / 2) / (1 - (1 + (τ₁ : ℝ)) / 2) := by
      have hden1 : 1 - (τ₁ : ℝ) ≠ 0 := (sub_pos.mpr hτ₁_lt).ne'
      have hsub : 1 - (1 + (τ₁ : ℝ)) / 2 = (1 - (τ₁ : ℝ)) / 2 := by ring
      have hnum : 1 - (1 + (τ₀ : ℝ)) / 2 = (1 - (τ₀ : ℝ)) / 2 := by ring
      rw [hsub, hnum]
      field_simp [hden1]
    rw [h1, h2, h3]
    ring

private lemma hasDerivAt_log_one_sub_mul_div_self {x y : ℝ} {f : ℝ → ℝ} {f' η : ℝ}
    (hf : HasDerivAt f f' η) (hx : 0 < 1 - f η * x) (hy : 0 < 1 - f η * y) :
    HasDerivAt (fun t ↦ Real.log ((1 - f t * x) / (1 - f t * y)))
      (-(f' * x) / (1 - f η * x) + f' * y / (1 - f η * y)) η := by
  have hlog1 := ((hasDerivAt_const η (1 : ℝ)).fun_sub (hf.mul_const x)).log hx.ne'
  have hlog2 := ((hasDerivAt_const η (1 : ℝ)).fun_sub (hf.mul_const y)).log hy.ne'
  have hev : (fun t ↦ Real.log (1 - f t * x) - Real.log (1 - f t * y)) =ᶠ[𝓝 η]
      fun t ↦ Real.log ((1 - f t * x) / (1 - f t * y)) := by
    have hc1 : ContinuousAt (fun t : ℝ ↦ 1 - f t * x) η := by
      exact (continuousAt_const.sub (hf.continuousAt.mul continuousAt_const))
    have hc2 : ContinuousAt (fun t : ℝ ↦ 1 - f t * y) η := by
      exact (continuousAt_const.sub (hf.continuousAt.mul continuousAt_const))
    filter_upwards [hc1.eventually (lt_mem_nhds hx), hc2.eventually (lt_mem_nhds hy)] with t
      ht1 ht2
    exact (Real.log_div ht1.ne' ht2.ne').symm
  refine ((hlog1.sub hlog2).congr_of_eventuallyEq hev.symm).congr_deriv ?_
  ring

private lemma hasDerivAt_log_one_sub_const_mul_div {c x y : ℝ}
    (hx : 0 < 1 - c * x) (hy : 0 < 1 - c * y) :
    HasDerivAt (fun u ↦ Real.log ((1 - c * u) / (1 - c * y))) (-c / (1 - c * x)) x := by
  have hid : HasDerivAt (fun u : ℝ ↦ u) 1 x := hasDerivAt_id x
  have hdiv := ((hasDerivAt_const x (1 : ℝ)).fun_sub (hid.const_mul c)).div_const (1 - c * y)
  refine (hdiv.log (div_pos hx hy).ne').congr_deriv ?_
  have h1 : 1 - c * x ≠ 0 := hx.ne'
  have h2 : 1 - c * y ≠ 0 := hy.ne'
  field_simp [h1, h2]
  ring

private lemma hasDerivAt_log_div_const_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    HasDerivAt (fun u ↦ Real.log (u / y)) (1 / x) x := by
  have hid : HasDerivAt (fun u : ℝ ↦ u) 1 x := hasDerivAt_id x
  refine ((hid.div_const y).log (div_pos hx hy).ne').congr_deriv ?_
  have hx0 : x ≠ 0 := hx.ne'
  have hy0 : y ≠ 0 := hy.ne'
  field_simp [hx0, hy0]

private lemma hasDerivAt_etaTauKLPhi {η x y : ℝ}
    (hη : η ∈ Set.Ioo (0 : ℝ) (2 / 3))
    (hx : x ∈ Set.Ioc (0 : ℝ) 1) (hy : y ∈ Set.Ioc (0 : ℝ) 1) :
    HasDerivAt (fun t ↦ etaTauKLPhi t x y) (etaTauKLF η x y) η := by
  have hx_open : x ∈ Set.Ioo (0 : ℝ) (1 + η / 2) := ⟨hx.1, by linarith [hx.2, hη.1]⟩
  have hy_open : y ∈ Set.Ioo (0 : ℝ) (1 + η / 2) := ⟨hy.1, by linarith [hy.2, hη.1]⟩
  obtain ⟨_, h1ηx, h11ηx⟩ := etaTau_pos_of_mem hη hx_open
  obtain ⟨_, h1ηy, h11ηy⟩ := etaTau_pos_of_mem hη hy_open
  -- Step 1: Differentiate each product/logarithm term of `etaTauKLPhi` with respect to `η`.
  have hid : HasDerivAt (fun t : ℝ ↦ t) 1 η := hasDerivAt_id η
  have h1sub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) η := by
    simpa using (hasDerivAt_const η (1 : ℝ)).fun_sub hid
  have hp1 : HasDerivAt (fun t ↦ (1 - t) * (1 - t * x)) (-1 - x + 2 * η * x) η := by
    have h := h1sub.fun_mul ((hasDerivAt_const η (1 : ℝ)).fun_sub (hid.mul_const x))
    refine h.congr_deriv ?_; ring
  have hl1 : HasDerivAt (fun t ↦ Real.log ((1 - t * x) / (1 - t * y)))
      (-x / (1 - η * x) + y / (1 - η * y)) η := by
    simpa using hasDerivAt_log_one_sub_mul_div_self hid h1ηx h1ηy
  have hp2 : HasDerivAt (fun t ↦ 2 * t * (1 - t) * x * Real.log (x / y))
      (2 * (1 - 2 * η) * x * Real.log (x / y)) η := by
    have h := ((hid.const_mul (2 : ℝ)).fun_mul h1sub).mul_const (x * Real.log (x / y))
    refine (h.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by ring)).congr_deriv ?_
    ring
  have hp3 : HasDerivAt (fun t ↦ t * (1 - (1 - t) * x)) (1 - x + 2 * η * x) η := by
    have h := hid.fun_mul ((hasDerivAt_const η (1 : ℝ)).fun_sub (h1sub.mul_const x))
    refine h.congr_deriv ?_; ring
  have hl3 : HasDerivAt (fun t ↦ Real.log ((1 - (1 - t) * x) / (1 - (1 - t) * y)))
      (x / (1 - (1 - η) * x) - y / (1 - (1 - η) * y)) η := by
    have h := hasDerivAt_log_one_sub_mul_div_self h1sub h11ηx h11ηy
    refine h.congr_deriv ?_; ring
  -- Step 2: Combine derivatives and simplify the rational remainder into `etaTauKLF η x y`.
  have hsum := ((hp1.fun_mul hl1).fun_add hp2).fun_add (hp3.fun_mul hl3)
  refine hsum.congr_deriv ?_
  have hc1 : (1 - η) * (1 - η * x) * (-x / (1 - η * x) + y / (1 - η * y)) =
      -(1 - η) * x + (1 - η) * (1 - η * x) * y / (1 - η * y) := by
    field_simp [h1ηx.ne', h1ηy.ne']
  have hc3 : η * (1 - (1 - η) * x) * (x / (1 - (1 - η) * x) - y / (1 - (1 - η) * y)) =
      η * x - η * (1 - (1 - η) * x) * y / (1 - (1 - η) * y) := by
    field_simp [h11ηx.ne', h11ηy.ne']
  have halg : -(1 - η) * x + (1 - η) * (1 - η * x) * y / (1 - η * y) +
      (η * x - η * (1 - (1 - η) * x) * y / (1 - (1 - η) * y)) =
      (1 - 2 * η) * (x - y) * (y - 1) / ((1 - η * y) * (1 - (1 - η) * y)) := by
    field_simp [h1ηy.ne', h11ηy.ne']; ring
  dsimp only [etaTauKLF]
  rw [hc1, hc3]
  linear_combination halg

private lemma hasDerivAt_etaTauKLF {η x y : ℝ}
    (hη : η ∈ Set.Ioo (0 : ℝ) (2 / 3))
    (hx : x ∈ Set.Ioo (0 : ℝ) (1 + η / 2)) (hy : y ∈ Set.Ioc (0 : ℝ) 1) :
    HasDerivAt (fun u ↦ etaTauKLF η u y) (etaTauKLF₁ η x y) x := by
  have hy_open : y ∈ Set.Ioo (0 : ℝ) (1 + η / 2) := ⟨hy.1, by linarith [hy.2, hη.1]⟩
  obtain ⟨_, h1ηx, h11ηx⟩ := etaTau_pos_of_mem hη hx
  obtain ⟨_, h1ηy, h11ηy⟩ := etaTau_pos_of_mem hη hy_open
  -- Step 1: Differentiate the four summands of `etaTauKLF η · y` at `x`.
  have hid : HasDerivAt (fun u : ℝ ↦ u) 1 x := hasDerivAt_id x
  have hp1 : HasDerivAt (fun u ↦ -1 - u + 2 * η * u) (-1 + 2 * η) x := by
    have h := ((hasDerivAt_const x (-1 : ℝ)).fun_sub hid).fun_add (hid.const_mul (2 * η))
    refine h.congr_deriv ?_; ring
  have hl1 := hasDerivAt_log_one_sub_const_mul_div h1ηx h1ηy
  have hp2 : HasDerivAt (fun u ↦ 2 * (1 - 2 * η) * u) (2 * (1 - 2 * η)) x := by
    simpa using hid.const_mul (2 * (1 - 2 * η))
  have hl2 := hasDerivAt_log_div_const_pos hx.1 hy.1
  have hp3 : HasDerivAt (fun u ↦ 1 - u + 2 * η * u) (-1 + 2 * η) x := by
    have h := ((hasDerivAt_const x (1 : ℝ)).fun_sub hid).fun_add (hid.const_mul (2 * η))
    refine h.congr_deriv ?_; ring
  have hl3 := hasDerivAt_log_one_sub_const_mul_div h11ηx h11ηy
  have hp4 : HasDerivAt
      (fun u ↦ (1 - 2 * η) * (u - y) * (y - 1) / ((1 - η * y) * (1 - (1 - η) * y)))
      ((1 - 2 * η) * (y - 1) / ((1 - η * y) * (1 - (1 - η) * y))) x := by
    have h := ((hid.fun_sub (hasDerivAt_const x y)).const_mul (1 - 2 * η)).mul_const
      (y - 1) |>.div_const ((1 - η * y) * (1 - (1 - η) * y))
    refine (h.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ by ring)).congr_deriv ?_
    ring
  -- Step 2: Combine and clear denominators to recover `etaTauKLF₁ η x y`.
  have hsum := (((hp1.fun_mul hl1).fun_add (hp2.fun_mul hl2)).fun_add (hp3.fun_mul hl3)).fun_add hp4
  refine hsum.congr_deriv ?_
  have ht1 : (-1 - x + 2 * η * x) * (-η / (1 - η * x)) =
      (1 + x - 2 * η * x) * η / (1 - η * x) := by
    field_simp [h1ηx.ne']; ring
  have ht2 : 2 * (1 - 2 * η) * x * (1 / x) = 2 * (1 - 2 * η) := by
    field_simp [hx.1.ne']
  have ht3 : (1 - x + 2 * η * x) * (-(1 - η) / (1 - (1 - η) * x)) =
      -(1 - x + 2 * η * x) * (1 - η) / (1 - (1 - η) * x) := by
    field_simp [h11ηx.ne']
  have halg : (1 + x - 2 * η * x) * η / (1 - η * x) + 2 * (1 - 2 * η) +
      -(1 - x + 2 * η * x) * (1 - η) / (1 - (1 - η) * x) =
      (1 - 2 * η) * (1 - x) / ((1 - η * x) * (1 - (1 - η) * x)) := by
    set d₁ : ℝ := 1 - η * x
    set d₂ : ℝ := 1 - (1 - η) * x
    rw [eq_div_iff (mul_ne_zero h1ηx.ne' h11ηx.ne')]
    have hmul : ((1 + x - 2 * η * x) * η / d₁ + 2 * (1 - 2 * η) +
        -(1 - x + 2 * η * x) * (1 - η) / d₂) * (d₁ * d₂) =
        (1 + x - 2 * η * x) * η * d₂ + 2 * (1 - 2 * η) * d₁ * d₂ -
          (1 - x + 2 * η * x) * (1 - η) * d₁ := by
      field_simp [h1ηx.ne', h11ηx.ne']; ring
    rw [hmul]
    dsimp only [d₁, d₂]
    ring
  dsimp only [etaTauKLF₁]
  rw [ht1, ht2, ht3]
  linear_combination halg

private lemma hasDerivAt_etaTauKLF₁ {η x y : ℝ}
    (hη : η ∈ Set.Ioo (0 : ℝ) (2 / 3))
    (hx : x ∈ Set.Ioo (0 : ℝ) (1 + η / 2)) (hy : y ∈ Set.Ioc (0 : ℝ) 1) :
    HasDerivAt (fun u ↦ etaTauKLF₁ η u y) (etaTauKLF₂ η x y) x := by
  have hy_open : y ∈ Set.Ioo (0 : ℝ) (1 + η / 2) := ⟨hy.1, by linarith [hy.2, hη.1]⟩
  obtain ⟨_, h1ηx, h11ηx⟩ := etaTau_pos_of_mem hη hx
  obtain ⟨_, h1ηy, h11ηy⟩ := etaTau_pos_of_mem hη hy_open
  -- Step 1: Differentiate the logarithmic and rational terms of `etaTauKLF₁ η · y` at `x`.
  have hid : HasDerivAt (fun u : ℝ ↦ u) 1 x := hasDerivAt_id x
  have hl1 := (hasDerivAt_log_one_sub_const_mul_div h1ηx h1ηy).const_mul (-(1 - 2 * η))
  have hl2 := (hasDerivAt_log_div_const_pos hx.1 hy.1).const_mul (2 * (1 - 2 * η))
  have hl3 := (hasDerivAt_log_one_sub_const_mul_div h11ηx h11ηy).const_mul (1 - 2 * η)
  have hnum : HasDerivAt (fun u ↦ (1 - 2 * η) * (1 - u)) (-(1 - 2 * η)) x := by
    have h := ((hasDerivAt_const x (1 : ℝ)).fun_sub hid).const_mul (1 - 2 * η)
    refine h.congr_deriv ?_; ring
  have hden : HasDerivAt (fun u ↦ (1 - η * u) * (1 - (1 - η) * u))
      (-η * (1 - (1 - η) * x) + (1 - η * x) * (-(1 - η))) x := by
    have h := ((hasDerivAt_const x (1 : ℝ)).fun_sub (hid.const_mul η)).fun_mul
      ((hasDerivAt_const x (1 : ℝ)).fun_sub (hid.const_mul (1 - η)))
    refine h.congr_deriv ?_; ring
  have hquot := hnum.fun_div hden (mul_pos h1ηx h11ηx).ne'
  have hc : HasDerivAt
      (fun _ : ℝ ↦ (1 - 2 * η) * (y - 1) / ((1 - η * y) * (1 - (1 - η) * y))) 0 x :=
    hasDerivAt_const x _
  -- Step 2: Combine all terms into the factored positive formula `etaTauKLF₂ η x y`.
  have hsum := (((hl1.fun_add hl2).fun_sub hl3).fun_add hquot).fun_add hc
  refine hsum.congr_deriv ?_
  set d₁ : ℝ := 1 - η * x
  set d₂ : ℝ := 1 - (1 - η) * x
  have hd1 : d₁ ≠ 0 := h1ηx.ne'
  have hd2 : d₂ ≠ 0 := h11ηx.ne'
  have hc1 : d₁ = 1 - x * η := by dsimp [d₁]; ring
  have hc3 : d₂ = 1 - x * (1 - η) := by dsimp [d₂]; ring
  dsimp only [etaTauKLF₂]
  rw [← hc1, ← hc3]
  change -(1 - 2 * η) * (-η / d₁) + 2 * (1 - 2 * η) * (1 / x) -
      (1 - 2 * η) * (-(1 - η) / d₂) +
      (-(1 - 2 * η) * (d₁ * d₂) - (1 - 2 * η) * (1 - x) * (-η * d₂ + d₁ * -(1 - η))) /
        (d₁ * d₂) ^ 2 + 0 =
      (1 - 2 * η) * (1 - x) * (2 - x) / (x * d₁ ^ 2 * d₂ ^ 2)
  rw [eq_div_iff (mul_ne_zero (mul_ne_zero hx.1.ne' (pow_ne_zero 2 hd1)) (pow_ne_zero 2 hd2))]
  have hmul :
      (-(1 - 2 * η) * (-η / d₁) + 2 * (1 - 2 * η) * (1 / x) -
        (1 - 2 * η) * (-(1 - η) / d₂) +
        (-(1 - 2 * η) * (d₁ * d₂) -
          (1 - 2 * η) * (1 - x) * (-η * d₂ + d₁ * -(1 - η))) / (d₁ * d₂) ^ 2 + 0) *
        (x * d₁ ^ 2 * d₂ ^ 2) =
      (1 - 2 * η) * η * x * d₁ * d₂ ^ 2 + 2 * (1 - 2 * η) * d₁ ^ 2 * d₂ ^ 2 +
        (1 - 2 * η) * (1 - η) * x * d₁ ^ 2 * d₂ - (1 - 2 * η) * x * d₁ * d₂ -
        (1 - 2 * η) * x * (1 - x) * (-η * d₂ + d₁ * -(1 - η)) := by
    field_simp [hx.1.ne', hd1, hd2]
    ring
  rw [hmul]
  dsimp only [d₁, d₂]
  ring

private lemma etaTauKLF_nonneg {η x y : ℝ}
    (hη : η ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hx : x ∈ Set.Ioc (0 : ℝ) 1) (hy : y ∈ Set.Ioc (0 : ℝ) 1) :
    0 ≤ etaTauKLF η x y := by
  have hη' : η ∈ Set.Ioo (0 : ℝ) (2 / 3) := ⟨hη.1, by linarith [hη.2]⟩
  have hsub : Set.Ioc (0 : ℝ) 1 ⊆ Set.Ioo (0 : ℝ) (1 + η / 2) := fun u hu ↦
    ⟨hu.1, by linarith [hu.2, hη.1]⟩
  -- Step 1: Show `etaTauKLF₁ η · y` is monotone on `(0, 1]` using `etaTauKLF₂ ≥ 0`.
  have hdiff1 : ∀ u ∈ Set.Ioc (0 : ℝ) 1,
      HasDerivAt (fun t ↦ etaTauKLF₁ η t y) (etaTauKLF₂ η u y) u :=
    fun u hu ↦ hasDerivAt_etaTauKLF₁ hη' (hsub hu) hy
  have hcont1 : ContinuousOn (fun t ↦ etaTauKLF₁ η t y) (Set.Ioc 0 1) :=
    fun u hu ↦ (hdiff1 u hu).continuousAt.continuousWithinAt
  have hmono1 : MonotoneOn (fun t ↦ etaTauKLF₁ η t y) (Set.Ioc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 1) hcont1
      (fun u hu ↦ (hdiff1 u (interior_subset hu)).differentiableAt.differentiableWithinAt)
      fun u hu ↦ ?_
    rw [interior_Ioc] at hu
    rw [(hdiff1 u (Set.Ioo_subset_Ioc_self hu)).deriv]
    dsimp only [etaTauKLF₂]
    have h12η : 0 ≤ 1 - 2 * η := by linarith [hη.2]
    have h1u : 0 ≤ 1 - u := by linarith [hu.2]
    have h2u : 0 ≤ 2 - u := by linarith [hu.2]
    have hu0 : 0 ≤ u := hu.1.le
    positivity
  -- Step 2: Evaluate `etaTauKLF₁ η y y = 0` and `etaTauKLF η y y = 0`.
  have hF1_yy : etaTauKLF₁ η y y = 0 := by
    obtain ⟨_, h1ηy, h11ηy⟩ := etaTau_pos_of_mem hη' (hsub hy)
    dsimp only [etaTauKLF₁]
    rw [div_self h1ηy.ne', div_self hy.1.ne', div_self h11ηy.ne', Real.log_one]
    ring
  have hdiff0 : ∀ u ∈ Set.Ioc (0 : ℝ) 1,
      HasDerivAt (fun t ↦ etaTauKLF η t y) (etaTauKLF₁ η u y) u :=
    fun u hu ↦ hasDerivAt_etaTauKLF hη' (hsub hu) hy
  have hF_yy : etaTauKLF η y y = 0 := by
    obtain ⟨_, h1ηy, h11ηy⟩ := etaTau_pos_of_mem hη' (hsub hy)
    dsimp only [etaTauKLF]
    rw [div_self h1ηy.ne', div_self hy.1.ne', div_self h11ηy.ne', Real.log_one]
    ring
  -- Step 3: Conclude `0 ≤ etaTauKLF η x y` via antitonicity on `(0, y]` and `[y, 1]`.
  rcases le_total x y with hxy | hyx
  · have hanti : AntitoneOn (fun t ↦ etaTauKLF η t y) (Set.Ioc 0 y) := by
      have hsub_y : Set.Ioc (0 : ℝ) y ⊆ Set.Ioc 0 1 := fun u hu ↦ ⟨hu.1, hu.2.trans hy.2⟩
      refine antitoneOn_of_deriv_nonpos (convex_Ioc 0 y)
        (fun u hu ↦ (hdiff0 u (hsub_y hu)).continuousAt.continuousWithinAt)
        (fun u hu ↦
          (hdiff0 u (hsub_y (interior_subset hu))).differentiableAt.differentiableWithinAt)
        fun u hu ↦ ?_
      rw [interior_Ioc] at hu
      have hu_mem : u ∈ Set.Ioc (0 : ℝ) 1 := hsub_y (Set.Ioo_subset_Ioc_self hu)
      rw [(hdiff0 u hu_mem).deriv, ← hF1_yy]
      exact hmono1 hu_mem hy hu.2.le
    rw [← hF_yy]
    exact hanti ⟨hx.1, hxy⟩ ⟨hy.1, le_rfl⟩ hxy
  · have hmono : MonotoneOn (fun t ↦ etaTauKLF η t y) (Set.Icc y 1) := by
      have hsub_y : Set.Icc y 1 ⊆ Set.Ioc 0 1 := fun u hu ↦ ⟨hy.1.trans_le hu.1, hu.2⟩
      refine monotoneOn_of_deriv_nonneg (convex_Icc y 1)
        (fun u hu ↦ (hdiff0 u (hsub_y hu)).continuousAt.continuousWithinAt)
        (fun u hu ↦
          (hdiff0 u (hsub_y (interior_subset hu))).differentiableAt.differentiableWithinAt)
        fun u hu ↦ ?_
      rw [interior_Icc] at hu
      have hu_mem : u ∈ Set.Ioc (0 : ℝ) 1 := hsub_y (Set.Ioo_subset_Icc_self hu)
      rw [(hdiff0 u hu_mem).deriv, ← hF1_yy]
      exact hmono1 hy hu_mem hu.1.le
    rw [← hF_yy]
    exact hmono ⟨le_rfl, hy.2⟩ ⟨hyx, hx.2⟩ hyx

private lemma klDiv_etaTauPairMeasure_eq_zero_of_coe_eq_zero
    {η τ₀ τ₁ : unitInterval} (hη0 : (η : ℝ) = 0) :
    klDiv (etaTauPairMeasure η τ₀) (etaTauPairMeasure η τ₁) = 0 := by
  have hpmf : etaTauPairPMF η τ₀ = etaTauPairPMF η τ₁ := by
    ext ⟨_ | _, _ | _⟩ <;> simp [hη0]
  rw [etaTauPairMeasure, etaTauPairMeasure, hpmf, klDiv_self]

private lemma klDiv_etaTauPairMeasure_eq_zero_of_coe_eq_one
    {η τ₀ τ₁ : unitInterval} (hη1 : (η : ℝ) = 1) :
    klDiv (etaTauPairMeasure η τ₀) (etaTauPairMeasure η τ₁) = 0 := by
  have hpmf : etaTauPairPMF η τ₀ = etaTauPairPMF η τ₁ := by
    ext ⟨_ | _, _ | _⟩ <;> simp [hη1]
  rw [etaTauPairMeasure, etaTauPairMeasure, hpmf, klDiv_self]

/-- **Monotonicity and midpoint reduction of `(η, τ)`-pair relative entropy**: for
`τ₀, τ₁ ∈ [0, 1)` and `η ∈ [0, 1/2]`, `klDiv (etaTauPairMeasure η τ₀) (etaTauPairMeasure η τ₁)` is
maximized at `η = 1 / 2`. -/
theorem etaTauPairKL_le {τ₀ τ₁ : unitInterval} (hτ₀ : (τ₀ : ℝ) < 1) (hτ₁ : (τ₁ : ℝ) < 1)
    {η : unitInterval} (hη : (η : ℝ) ≤ 1 / 2) :
    klDiv (etaTauPairMeasure η τ₀) (etaTauPairMeasure η τ₁) ≤
      klDiv (etaTauPairMeasure ⟨1 / 2, by norm_num⟩ τ₀)
        (etaTauPairMeasure ⟨1 / 2, by norm_num⟩ τ₁) := by
  rcases η.property.1.eq_or_lt with hη0 | hη_pos
  · rw [klDiv_etaTauPairMeasure_eq_zero_of_coe_eq_zero hη0.symm]
    exact bot_le
  · rcases hη.eq_or_lt with hη_half | hη_lt
    · have hη_eq : η = ⟨1 / 2, by norm_num⟩ := Subtype.ext hη_half
      rw [hη_eq]
    · -- Step 1: Rewrite both divergences in terms of `etaTauKLPhi`.
      have hhalf_pos : (0 : ℝ) < (⟨1 / 2, by norm_num⟩ : unitInterval) := by norm_num
      have hhalf_lt : ((⟨1 / 2, by norm_num⟩ : unitInterval) : ℝ) < 1 := by norm_num
      rw [klDiv_etaTauPairMeasure_eq_ofReal_etaTauKLPhi hτ₁ hη_pos (by linarith),
        klDiv_etaTauPairMeasure_eq_ofReal_etaTauKLPhi hτ₁ hhalf_pos hhalf_lt]
      refine ENNReal.ofReal_le_ofReal ?_
      -- Step 2: Apply mean-value monotonicity on `[η, 1 / 2]` using `etaTauKLF_nonneg`.
      set x : ℝ := 1 - (τ₀ : ℝ)
      set y : ℝ := 1 - (τ₁ : ℝ)
      have hx : x ∈ Set.Ioc (0 : ℝ) 1 := ⟨sub_pos.mpr hτ₀, sub_le_self _ τ₀.property.1⟩
      have hy : y ∈ Set.Ioc (0 : ℝ) 1 := ⟨sub_pos.mpr hτ₁, sub_le_self _ τ₁.property.1⟩
      have hsub : Set.Icc (η : ℝ) (1 / 2) ⊆ Set.Ioo (0 : ℝ) (2 / 3) := fun t ht ↦
        ⟨hη_pos.trans_le ht.1, by linarith [ht.2]⟩
      have hdiff : ∀ t ∈ Set.Icc (η : ℝ) (1 / 2),
          HasDerivAt (fun s ↦ etaTauKLPhi s x y) (etaTauKLF t x y) t :=
        fun t ht ↦ hasDerivAt_etaTauKLPhi (hsub ht) hx hy
      have hmono : MonotoneOn (fun s ↦ etaTauKLPhi s x y) (Set.Icc (η : ℝ) (1 / 2)) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc (η : ℝ) (1 / 2))
          (fun t ht ↦ (hdiff t ht).continuousAt.continuousWithinAt)
          (fun t ht ↦ (hdiff t (interior_subset ht)).differentiableAt.differentiableWithinAt)
          fun t ht ↦ ?_
        rw [interior_Icc] at ht
        rw [(hdiff t (Set.Ioo_subset_Icc_self ht)).deriv]
        exact etaTauKLF_nonneg ⟨hη_pos.trans_le ht.1.le, ht.2⟩ hx hy
      exact hmono ⟨le_rfl, hη⟩ ⟨hη, le_rfl⟩ hη

/-- Whenever `τ₁ < 1`, `klDiv (etaTauPairMeasure η τ₀) (etaTauPairMeasure η τ₁)` is finite for
all `η, τ₀ : unitInterval`. -/
theorem etaTauPairKL_ne_top {τ₀ τ₁ : unitInterval} (hτ₁ : (τ₁ : ℝ) < 1) (η : unitInterval) :
    klDiv (etaTauPairMeasure η τ₀) (etaTauPairMeasure η τ₁) ≠ ∞ := by
  rcases η.property.1.eq_or_lt with hη0 | hη_pos
  · rw [klDiv_etaTauPairMeasure_eq_zero_of_coe_eq_zero hη0.symm]
    exact ENNReal.zero_ne_top
  · rcases η.property.2.eq_or_lt with hη1 | hη_lt
    · rw [klDiv_etaTauPairMeasure_eq_zero_of_coe_eq_one hη1]
      exact ENNReal.zero_ne_top
    · rw [klDiv_etaTauPairMeasure_eq_ofReal_etaTauKLPhi hτ₁ hη_pos hη_lt]
      exact ENNReal.ofReal_ne_top

/-- Real-valued monotonicity and midpoint reduction of `(η, τ)`-pair relative entropy for
`τ₀, τ₁ ∈ [0, 1)` and `η ∈ [0, 1/2]`. -/
theorem toReal_etaTauPairKL_le {τ₀ τ₁ : unitInterval} (hτ₀ : (τ₀ : ℝ) < 1) (hτ₁ : (τ₁ : ℝ) < 1)
    {η : unitInterval} (hη : (η : ℝ) ≤ 1 / 2) :
    (klDiv (etaTauPairMeasure η τ₀) (etaTauPairMeasure η τ₁)).toReal ≤
      (klDiv (etaTauPairMeasure ⟨1 / 2, by norm_num⟩ τ₀)
        (etaTauPairMeasure ⟨1 / 2, by norm_num⟩ τ₁)).toReal :=
  ENNReal.toReal_mono (etaTauPairKL_ne_top hτ₁ _) (etaTauPairKL_le hτ₀ hτ₁ hη)

end EtaTauPair

end InformationTheory
