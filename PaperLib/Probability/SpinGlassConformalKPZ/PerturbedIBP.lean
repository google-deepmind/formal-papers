/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.SpinGlassConformalKPZ.PerturbedOverlap
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Basic
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Linear
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Multivariate
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Gaussian Integration by Parts for Perturbed Spin-Glass Weights

Proves the coordinatewise Gaussian integration-by-parts identity in the multi-spin perturbation
fields `z` for general perturbed finite-state Gibbs weights (`pertGibbsIBP_z_coord`,
`pertGibbsIBP_z`) at arbitrary truncation `P : ℕ`, perturbation scale `s : ℝ`, and replica
index `k : Fin n`, specializes it to the `(N + m)`-spin extended perturbed SK weights
(`pertExtIBP_z_coord`, `pertExtIBP_z`), and defines the quenched perturbation term mean
`pertExtTermMean` and variance `pertExtTermVar`.

## Main definitions

* `PaperLib.ProbabilityTheory.pertGibbsPartition`,
  `PaperLib.ProbabilityTheory.pertGibbsWeight`: perturbed Gibbs partition function and weights
  for a base Hamiltonian `H₀` at truncation `P` and scale `s`.
* `PaperLib.ProbabilityTheory.pertExtTermMean`, `PaperLib.ProbabilityTheory.pertExtTermVar`:
  quenched extended perturbed Gibbs average and variance of the `(p + 1)`-spin perturbation field.

## Main results

* `PaperLib.ProbabilityTheory.pertGibbsIBP_z_coord`, `PaperLib.ProbabilityTheory.pertGibbsIBP_z`:
  Gaussian integration by parts in `z` at arbitrary truncation `P`, scale `s`, and replica `k`.
* `PaperLib.ProbabilityTheory.prod_pertExtWeight_le_one`,
  `PaperLib.ProbabilityTheory.pertExtIBP_z_coord`, `PaperLib.ProbabilityTheory.pertExtIBP_z`:
  extended perturbed SK weight bounds and Gaussian integration by parts in `z` at arbitrary scale
  `s` and replica `k`.
* `PaperLib.ProbabilityTheory.continuous_pertExtTermMean`,
  `PaperLib.ProbabilityTheory.integrable_pertExtTermMean`: continuity and disorder integrability
  of the quenched perturbation term mean.

## References

* S. Ghirlanda and F. Guerra, *General properties of overlap probability distributions in
  disordered spin systems. Towards Parisi ultrametricity*, J. Phys. A **31** (1998), 9149–9155,
  doi:10.1088/0305-4470/31/46/006.
* M. Talagrand, *Mean Field Models for Spin Glasses*, Ergebnisse der Mathematik und ihrer
  Grenzgebiete, Springer, 2010, doi:10.1007/978-3-642-15202-3.
-/

public section

open Filter Finset MeasureTheory Set
open scoped NNReal Topology ENNReal InnerProductSpace
open _root_.ProbabilityTheory

namespace PaperLib.ProbabilityTheory

section PerturbedGibbsIBP

/-- Perturbed Gibbs partition function `∑ σ : S, exp (H₀ q₀ σ + pertHamiltonian s u z (restr σ))`
for a base Hamiltonian `H₀ : Ω₀ → S → ℝ`, spin projection `restr : S → (Fin N → Bool)`,
truncation order `P : ℕ`, perturbation scale `s : ℝ`, and parameter vector `u : Fin P → ℝ`. -/
@[expose] noncomputable def pertGibbsPartition {N P : ℕ} {Ω₀ S : Type*} [Fintype S]
    (H₀ : Ω₀ → S → ℝ) (restr : S → (Fin N → Bool)) (s : ℝ) (u : Fin P → ℝ)
    (q₀ : Ω₀) (z : PertSpinIdx N P → ℝ) : ℝ :=
  ∑ σ : S, Real.exp (H₀ q₀ σ + pertHamiltonian s u z (restr σ))

/-- Definitional unfolding of `pertGibbsPartition`. -/
lemma pertGibbsPartition_def {N P : ℕ} {Ω₀ S : Type*} [Fintype S]
    (H₀ : Ω₀ → S → ℝ) (restr : S → (Fin N → Bool)) (s : ℝ) (u : Fin P → ℝ)
    (q₀ : Ω₀) (z : PertSpinIdx N P → ℝ) :
    pertGibbsPartition H₀ restr s u q₀ z =
      ∑ σ : S, Real.exp (H₀ q₀ σ + pertHamiltonian s u z (restr σ)) := rfl

/-- Positivity of `pertGibbsPartition` on a nonempty finite configuration space `S`. -/
lemma pertGibbsPartition_pos {N P : ℕ} {Ω₀ S : Type*} [Fintype S] [Nonempty S]
    (H₀ : Ω₀ → S → ℝ) (restr : S → (Fin N → Bool)) (s : ℝ) (u : Fin P → ℝ)
    (q₀ : Ω₀) (z : PertSpinIdx N P → ℝ) :
    0 < pertGibbsPartition H₀ restr s u q₀ z :=
  Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty

/-- Perturbed Gibbs probability weight on `S` for base Hamiltonian `H₀`, truncation `P`,
and perturbation scale `s`. -/
@[expose] noncomputable def pertGibbsWeight {N P : ℕ} {Ω₀ S : Type*} [Fintype S]
    (H₀ : Ω₀ → S → ℝ) (restr : S → (Fin N → Bool)) (s : ℝ) (u : Fin P → ℝ)
    (q₀ : Ω₀) (z : PertSpinIdx N P → ℝ) (σ : S) : ℝ :=
  Real.exp (H₀ q₀ σ + pertHamiltonian s u z (restr σ)) /
    pertGibbsPartition H₀ restr s u q₀ z

/-- Definitional unfolding of `pertGibbsWeight`. -/
lemma pertGibbsWeight_def {N P : ℕ} {Ω₀ S : Type*} [Fintype S]
    (H₀ : Ω₀ → S → ℝ) (restr : S → (Fin N → Bool)) (s : ℝ) (u : Fin P → ℝ)
    (q₀ : Ω₀) (z : PertSpinIdx N P → ℝ) (σ : S) :
    pertGibbsWeight H₀ restr s u q₀ z σ =
      Real.exp (H₀ q₀ σ + pertHamiltonian s u z (restr σ)) /
        pertGibbsPartition H₀ restr s u q₀ z := rfl

/-- Nonnegativity of `pertGibbsWeight`. -/
lemma pertGibbsWeight_nonneg {N P : ℕ} {Ω₀ S : Type*} [Fintype S] [Nonempty S]
    (H₀ : Ω₀ → S → ℝ) (restr : S → (Fin N → Bool)) (s : ℝ) (u : Fin P → ℝ)
    (q₀ : Ω₀) (z : PertSpinIdx N P → ℝ) (σ : S) :
    0 ≤ pertGibbsWeight H₀ restr s u q₀ z σ :=
  div_nonneg (Real.exp_pos _).le (pertGibbsPartition_pos H₀ restr s u q₀ z).le

/-- The perturbed Gibbs weights sum to `1` over `S`. -/
@[simp]
lemma sum_pertGibbsWeight {N P : ℕ} {Ω₀ S : Type*} [Fintype S] [Nonempty S]
    (H₀ : Ω₀ → S → ℝ) (restr : S → (Fin N → Bool)) (s : ℝ) (u : Fin P → ℝ)
    (q₀ : Ω₀) (z : PertSpinIdx N P → ℝ) :
    ∑ σ : S, pertGibbsWeight H₀ restr s u q₀ z σ = 1 := by
  simp only [pertGibbsWeight_def, ← Finset.sum_div, ← pertGibbsPartition_def]
  exact div_self (pertGibbsPartition_pos H₀ restr s u q₀ z).ne'

/-- Any finite product of `pertGibbsWeight` values is at most `1`. -/
lemma prod_pertGibbsWeight_le_one {N P : ℕ} {Ω₀ S : Type*} [Fintype S] [Nonempty S]
    (H₀ : Ω₀ → S → ℝ) (restr : S → (Fin N → Bool)) (s : ℝ) (u : Fin P → ℝ)
    (q₀ : Ω₀) (z : PertSpinIdx N P → ℝ) {r : ℕ} (τ : Fin r → S) :
    ∏ i : Fin r, pertGibbsWeight H₀ restr s u q₀ z (τ i) ≤ 1 := by
  have hle1 (σ : S) : pertGibbsWeight H₀ restr s u q₀ z σ ≤ 1 := by
    rw [← sum_pertGibbsWeight H₀ restr s u q₀ z]
    exact Finset.single_le_sum (fun σ' _ ↦ pertGibbsWeight_nonneg H₀ restr s u q₀ z σ')
      (Finset.mem_univ σ)
  exact (Finset.prod_induction (fun i ↦ pertGibbsWeight H₀ restr s u q₀ z (τ i))
    (fun x ↦ 0 ≤ x ∧ x ≤ 1)
    (fun _ _ ha hb ↦ ⟨mul_nonneg ha.1 hb.1,
      le_trans (mul_le_mul_of_nonneg_left hb.2 ha.1) (by simpa using ha.2)⟩)
    ⟨zero_le_one, le_rfl⟩
    (fun i _ ↦ ⟨pertGibbsWeight_nonneg _ _ _ _ _ _ _, hle1 (τ i)⟩)).2

private lemma pertHamiltonian_update_eq {N P : ℕ} (s : ℝ) (u : Fin P → ℝ)
    (z : PertSpinIdx N P → ℝ) (p : Fin P) (α : Fin (p.val + 1) → Fin N) (x : ℝ)
    (σ : Fin N → Bool) :
    pertHamiltonian s u (Function.update z ⟨p, α⟩ x) σ =
      pertHamiltonian s u (Function.update z ⟨p, α⟩ 0) σ +
        (s * pertWeight p.val * u p * (Real.sqrt ((N : ℝ) ^ (p.val + 1)))⁻¹ *
          ∏ j : Fin (p.val + 1), isingSpin (σ (α j))) * x := by
  let z0 : PertSpinIdx N P → ℝ := Function.update z ⟨p, α⟩ 0
  have hterm_ne (q : Fin P) (hq : q ≠ p) :
      pertTermField q (Function.update z ⟨p, α⟩ x) σ = pertTermField q z0 σ := by
    simp only [pertTermField_def]
    congr 1
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    have hne : (⟨q, β⟩ : PertSpinIdx N P) ≠ ⟨p, α⟩ :=
      fun h ↦ hq (congrArg Sigma.fst h)
    simp [z0, Function.update_of_ne hne]
  have hterm_p :
      pertTermField p (Function.update z ⟨p, α⟩ x) σ =
        pertTermField p z0 σ +
          (Real.sqrt ((N : ℝ) ^ (p.val + 1)))⁻¹ *
            (x * ∏ j : Fin (p.val + 1), isingSpin (σ (α j))) := by
    simp only [pertTermField_def]
    have hsub (β : Fin (p.val + 1) → Fin N) :
        Function.update z ⟨p, α⟩ x ⟨p, β⟩ *
            (∏ j : Fin (p.val + 1), isingSpin (σ (β j))) -
          z0 ⟨p, β⟩ * (∏ j : Fin (p.val + 1), isingSpin (σ (β j))) =
          if β = α then x * ∏ j : Fin (p.val + 1), isingSpin (σ (α j)) else 0 := by
      by_cases hba : β = α
      · subst hba; simp [z0]
      · have hne : (⟨p, β⟩ : PertSpinIdx N P) ≠ ⟨p, α⟩ := by
          intro h; apply hba; cases h; rfl
        simp [z0, hba]
    have hdiff :
        (∑ β : Fin (p.val + 1) → Fin N,
          Function.update z ⟨p, α⟩ x ⟨p, β⟩ *
            ∏ j : Fin (p.val + 1), isingSpin (σ (β j))) -
        (∑ β : Fin (p.val + 1) → Fin N,
          z0 ⟨p, β⟩ * ∏ j : Fin (p.val + 1), isingSpin (σ (β j))) =
        x * ∏ j : Fin (p.val + 1), isingSpin (σ (α j)) := by
      rw [← Finset.sum_sub_distrib]
      simp_rw [hsub]
      simp
    rw [eq_add_of_sub_eq hdiff]
    ring
  rw [pertHamiltonian_def, pertHamiltonian_def]
  have hsum_diff :
      (∑ q : Fin P, pertWeight q.val * u q * pertTermField q (Function.update z ⟨p, α⟩ x) σ) -
      (∑ q : Fin P, pertWeight q.val * u q * pertTermField q z0 σ) =
        pertWeight p.val * u p *
          ((Real.sqrt ((N : ℝ) ^ (p.val + 1)))⁻¹ *
            (x * ∏ j : Fin (p.val + 1), isingSpin (σ (α j)))) := by
    rw [← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single p (fun q _ hqp ↦ by rw [hterm_ne q hqp, sub_self])
      (fun hm ↦ absurd (Finset.mem_univ p) hm)]
    rw [hterm_p]
    ring
  have heq :
      (∑ q : Fin P, pertWeight q.val * u q * pertTermField q (Function.update z ⟨p, α⟩ x) σ) =
        (∑ q : Fin P, pertWeight q.val * u q * pertTermField q z0 σ) +
          pertWeight p.val * u p *
            ((Real.sqrt ((N : ℝ) ^ (p.val + 1)))⁻¹ *
              (x * ∏ j : Fin (p.val + 1), isingSpin (σ (α j)))) := by linarith
  rw [heq]
  ring

private lemma hasDerivAt_pertGibbsWeight_update {N P : ℕ} {Ω₀ S : Type*} [Fintype S] [Nonempty S]
    (H₀ : Ω₀ → S → ℝ) (restr : S → (Fin N → Bool)) (s : ℝ) (u : Fin P → ℝ)
    (q₀ : Ω₀) (z : PertSpinIdx N P → ℝ) (p : Fin P) (α : Fin (p.val + 1) → Fin N)
    (σ : S) (x : ℝ) :
    let a : S → ℝ := fun τ ↦
      s * pertWeight p.val * u p * (Real.sqrt ((N : ℝ) ^ (p.val + 1)))⁻¹ *
        ∏ j : Fin (p.val + 1), isingSpin (restr τ (α j))
    let w : ℝ → S → ℝ := fun t τ ↦
      pertGibbsWeight H₀ restr s u q₀ (Function.update z ⟨p, α⟩ t) τ
    HasDerivAt (fun t ↦ w t σ) (w x σ * (a σ - ∑ τ : S, w x τ * a τ)) x := by
  intro a w
  let b : S → ℝ := fun τ ↦ H₀ q₀ τ + pertHamiltonian s u (Function.update z ⟨p, α⟩ 0) (restr τ)
  have hexp_eq (t : ℝ) (τ : S) :
      Real.exp (H₀ q₀ τ + pertHamiltonian s u (Function.update z ⟨p, α⟩ t) (restr τ)) =
        Real.exp (b τ + a τ * t) := by
    rw [pertHamiltonian_update_eq s u z p α t (restr τ)]
    congr 1; dsimp only [b, a]; ring
  have hnum (τ : S) :
      HasDerivAt (fun t ↦ Real.exp (b τ + a τ * t))
        (Real.exp (b τ + a τ * x) * a τ) x := by
    have hl : HasDerivAt (fun t : ℝ ↦ b τ + a τ * t) (a τ) x := by
      simpa using ((hasDerivAt_id x).const_mul (a τ)).const_add (b τ)
    simpa using hl.exp
  have hden :
      HasDerivAt (fun t ↦ pertGibbsPartition H₀ restr s u q₀ (Function.update z ⟨p, α⟩ t))
        (∑ τ : S, Real.exp (b τ + a τ * x) * a τ) x := by
    have hfun : (fun t ↦ pertGibbsPartition H₀ restr s u q₀ (Function.update z ⟨p, α⟩ t)) =
        fun t ↦ ∑ τ : S, Real.exp (b τ + a τ * t) := by
      ext t; rw [pertGibbsPartition_def]; exact Finset.sum_congr rfl fun τ _ ↦ hexp_eq t τ
    rw [hfun]
    exact HasDerivAt.fun_sum fun τ _ ↦ hnum τ
  have hnum_σ :
      HasDerivAt (fun t ↦ Real.exp (H₀ q₀ σ +
          pertHamiltonian s u (Function.update z ⟨p, α⟩ t) (restr σ)))
        (Real.exp (b σ + a σ * x) * a σ) x := by
    have hfun : (fun t ↦ Real.exp (H₀ q₀ σ +
          pertHamiltonian s u (Function.update z ⟨p, α⟩ t) (restr σ))) =
        fun t ↦ Real.exp (b σ + a σ * t) := funext fun t ↦ hexp_eq t σ
    rw [hfun]
    exact hnum σ
  have hz_pos := pertGibbsPartition_pos H₀ restr s u q₀ (Function.update z ⟨p, α⟩ x)
  have hdiv := hnum_σ.div hden hz_pos.ne'
  refine hdiv.congr_deriv ?_
  set Z := pertGibbsPartition H₀ restr s u q₀ (Function.update z ⟨p, α⟩ x)
  have hw_eq (τ : S) : w x τ = Real.exp (b τ + a τ * x) / Z := by
    rw [show w x τ = _ from pertGibbsWeight_def H₀ restr s u q₀ _ τ, hexp_eq x τ]
  simp_rw [hw_eq, hexp_eq x σ, div_mul_eq_mul_div]
  rw [← Finset.sum_div]
  field_simp [hz_pos.ne']

private lemma hasDerivAt_prod_pertWeight {S K : Type*} {s : Finset K}
    {w : ℝ → S → ℝ} {d : S → ℝ} {τ : K → S} {x : ℝ}
    (hw : ∀ i ∈ s, HasDerivAt (fun t ↦ w t (τ i)) (w x (τ i) * d (τ i)) x) :
    HasDerivAt (fun t ↦ ∏ i ∈ s, w t (τ i))
      ((∏ i ∈ s, w x (τ i)) * ∑ i ∈ s, d (τ i)) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const x (1 : ℝ)
  | @insert j s hj ih =>
    have hj_d := hw j (Finset.mem_insert_self j s)
    have hs_d := ih fun i hi ↦ hw i (Finset.mem_insert_of_mem hi)
    have hfun : (fun t ↦ ∏ i ∈ insert j s, w t (τ i)) =
        fun t ↦ w t (τ j) * ∏ i ∈ s, w t (τ i) := by
      ext t; rw [Finset.prod_insert hj]
    rw [hfun]
    refine (hj_d.mul hs_d).congr_deriv ?_
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    ring

private lemma continuous_pertGibbsWeight_z {N P : ℕ} {Ω₀ S : Type*} [Fintype S] [Nonempty S]
    (H₀ : Ω₀ → S → ℝ) (restr : S → (Fin N → Bool)) (s : ℝ) (u : Fin P → ℝ)
    (q₀ : Ω₀) (σ : S) :
    Continuous (fun z : PertSpinIdx N P → ℝ ↦ pertGibbsWeight H₀ restr s u q₀ z σ) := by
  have hnum (τ : S) :
      Continuous (fun z : PertSpinIdx N P → ℝ ↦
        Real.exp (H₀ q₀ τ + pertHamiltonian s u z (restr τ))) := by
    refine Real.continuous_exp.comp (continuous_const.add ?_)
    simp_rw [pertHamiltonian_def]
    exact continuous_const.mul (continuous_finsetSum Finset.univ fun p _ ↦
      continuous_const.mul (continuous_pertTermField p (restr τ)))
  simp_rw [pertGibbsWeight_def, pertGibbsPartition_def]
  exact (hnum σ).div (continuous_finsetSum Finset.univ fun τ _ ↦ hnum τ) fun z ↦
    (pertGibbsPartition_pos H₀ restr s u q₀ z).ne'

private lemma measurable_pertGibbsWeight {N P : ℕ} {Ω₀ S : Type*} [MeasurableSpace Ω₀]
    [Fintype S] (H₀ : Ω₀ → S → ℝ) (hH₀ : ∀ σ, Measurable fun q₀ ↦ H₀ q₀ σ)
    (restr : S → (Fin N → Bool)) (s : ℝ) (u : Fin P → ℝ) (σ : S) :
    Measurable (fun q : Ω₀ × (PertSpinIdx N P → ℝ) ↦
      pertGibbsWeight H₀ restr s u q.1 q.2 σ) := by
  have hnum (τ : S) :
      Measurable (fun q : Ω₀ × (PertSpinIdx N P → ℝ) ↦
        Real.exp (H₀ q.1 τ + pertHamiltonian s u q.2 (restr τ))) := by
    refine Real.continuous_exp.measurable.comp (((hH₀ τ).comp measurable_fst).add ?_)
    have hc : Continuous (fun z : PertSpinIdx N P → ℝ ↦ pertHamiltonian s u z (restr τ)) := by
      simp_rw [pertHamiltonian_def]
      exact continuous_const.mul (continuous_finsetSum Finset.univ fun p _ ↦
        continuous_const.mul (continuous_pertTermField p (restr τ)))
    exact hc.measurable.comp measurable_snd
  simp_rw [pertGibbsWeight_def, pertGibbsPartition_def]
  exact (hnum σ).div (Finset.measurable_sum Finset.univ fun τ _ ↦ hnum τ)

private lemma integrable_abs_eval_pertCoupling (N P : ℕ) (idx : PertSpinIdx N P) :
    Integrable (fun z : PertSpinIdx N P → ℝ ↦ |z idx|) (pertCouplingMeasure N P) :=
  (measurePreserving_eval (fun _ : PertSpinIdx N P ↦ gaussianReal 0 1) idx
    ).integrable_comp_of_integrable (TauCeti.Probability.integrable_abs_gaussianReal 0 1)

/-- Coordinatewise Gaussian integration-by-parts identity for general perturbed Gibbs weights
at arbitrary truncation `P : ℕ`, perturbation scale `s : ℝ`, and base disorder measure `P₀`. -/
lemma pertGibbsIBP_z_coord {N P : ℕ} {Ω₀ S : Type*} [MeasurableSpace Ω₀]
    (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀] [Fintype S] [Nonempty S]
    (H₀ : Ω₀ → S → ℝ) (hH₀ : ∀ σ, Measurable fun q₀ ↦ H₀ q₀ σ)
    (restr : S → (Fin N → Bool)) (s : ℝ) (u : Fin P → ℝ) (n : ℕ)
    (p : Fin P) (α : Fin (p.val + 1) → Fin N) (ψ : (Fin n → S) → ℝ) :
    let a : S → ℝ := fun τ ↦
      s * pertWeight p.val * u p * (Real.sqrt ((N : ℝ) ^ (p.val + 1)))⁻¹ *
        ∏ j : Fin (p.val + 1), isingSpin (restr τ (α j))
    (∫ q : Ω₀ × (PertSpinIdx N P → ℝ),
      q.2 ⟨p, α⟩ * ∑ τ : Fin n → S,
        (∏ i : Fin n, pertGibbsWeight H₀ restr s u q.1 q.2 (τ i)) * ψ τ
      ∂(P₀.prod (pertCouplingMeasure N P))) =
    ∫ q : Ω₀ × (PertSpinIdx N P → ℝ),
      ∑ τ : Fin n → S,
        (∏ i : Fin n, pertGibbsWeight H₀ restr s u q.1 q.2 (τ i)) *
          ψ τ * (∑ i : Fin n, a (τ i) -
            (n : ℝ) * ∑ σ' : S, pertGibbsWeight H₀ restr s u q.1 q.2 σ' * a σ')
      ∂(P₀.prod (pertCouplingMeasure N P)) := by
  intro a
  let M : ℝ := ∑ τ : Fin n → S, |ψ τ|
  let A : ℝ := |s * pertWeight p.val * u p * (Real.sqrt ((N : ℝ) ^ (p.val + 1)))⁻¹|
  have ha_le (σ : S) : |a σ| ≤ A := by
    dsimp only [a, A]
    rw [abs_mul, Finset.abs_prod]
    simp [abs_isingSpin]
  let F (q₀ : Ω₀) (z : PertSpinIdx N P → ℝ) : ℝ :=
    ∑ τ : Fin n → S, (∏ i : Fin n, pertGibbsWeight H₀ restr s u q₀ z (τ i)) * ψ τ
  let DF (q₀ : Ω₀) (z : PertSpinIdx N P → ℝ) : ℝ :=
    ∑ τ : Fin n → S,
      (∏ i : Fin n, pertGibbsWeight H₀ restr s u q₀ z (τ i)) *
        ψ τ * (∑ i : Fin n, a (τ i) -
          (n : ℝ) * ∑ σ' : S, pertGibbsWeight H₀ restr s u q₀ z σ' * a σ')
  have hF_le (q₀ : Ω₀) (z : PertSpinIdx N P → ℝ) : |F q₀ z| ≤ M := by
    calc |F q₀ z|
        ≤ ∑ τ : Fin n → S,
            (∏ i : Fin n, pertGibbsWeight H₀ restr s u q₀ z (τ i)) * |ψ τ| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
          exact Finset.sum_congr rfl fun τ _ ↦ by
            rw [abs_mul, abs_of_nonneg (Finset.prod_nonneg fun i _ ↦
              pertGibbsWeight_nonneg _ _ _ _ _ _ _)]
      _ ≤ ∑ τ : Fin n → S, 1 * |ψ τ| :=
          Finset.sum_le_sum fun τ _ ↦ mul_le_mul_of_nonneg_right
            (prod_pertGibbsWeight_le_one _ _ _ _ _ _ _) (abs_nonneg _)
      _ = M := by simp [M]
  have hDF_le (q₀ : Ω₀) (z : PertSpinIdx N P → ℝ) : |DF q₀ z| ≤ M * (2 * (n : ℝ) * A) := by
    have hdiff_le (τ : Fin n → S) :
        |∑ i : Fin n, a (τ i) -
          (n : ℝ) * ∑ σ' : S, pertGibbsWeight H₀ restr s u q₀ z σ' * a σ'| ≤
          2 * (n : ℝ) * A := by
      have h1 : |∑ i : Fin n, a (τ i)| ≤ (n : ℝ) * A :=
        (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦ ha_le (τ i)).trans_eq
          (by simp [Finset.sum_const, nsmul_eq_mul]))
      have h2 : |∑ σ' : S, pertGibbsWeight H₀ restr s u q₀ z σ' * a σ'| ≤ A := by
        calc |∑ σ' : S, pertGibbsWeight H₀ restr s u q₀ z σ' * a σ'|
            ≤ ∑ σ' : S, pertGibbsWeight H₀ restr s u q₀ z σ' * |a σ'| := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
              exact Finset.sum_congr rfl fun σ' _ ↦ by
                rw [abs_mul, abs_of_nonneg (pertGibbsWeight_nonneg _ _ _ _ _ _ _)]
          _ ≤ ∑ σ' : S, pertGibbsWeight H₀ restr s u q₀ z σ' * A :=
              Finset.sum_le_sum fun σ' _ ↦
                mul_le_mul_of_nonneg_left (ha_le σ') (pertGibbsWeight_nonneg _ _ _ _ _ _ _)
          _ = A := by rw [← Finset.sum_mul, sum_pertGibbsWeight, one_mul]
      calc |∑ i : Fin n, a (τ i) - (n : ℝ) * ∑ σ',
              pertGibbsWeight H₀ restr s u q₀ z σ' * a σ'|
          ≤ |∑ i : Fin n, a (τ i)| + |(n : ℝ) * ∑ σ',
              pertGibbsWeight H₀ restr s u q₀ z σ' * a σ'| :=
            abs_sub _ _
        _ ≤ (n : ℝ) * A + (n : ℝ) * A := by
            have h2n : |(n : ℝ) * ∑ σ' : S,
                pertGibbsWeight H₀ restr s u q₀ z σ' * a σ'| =
                (n : ℝ) * |∑ σ' : S,
                  pertGibbsWeight H₀ restr s u q₀ z σ' * a σ'| := by
              rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
            rw [h2n]
            exact add_le_add h1 (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg n))
        _ = 2 * (n : ℝ) * A := by ring
    calc |DF q₀ z|
        ≤ ∑ τ : Fin n → S,
            (∏ i : Fin n, pertGibbsWeight H₀ restr s u q₀ z (τ i)) *
              (|ψ τ| * (2 * (n : ℝ) * A)) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun τ _ ↦ ?_)
          rw [mul_assoc, abs_mul, abs_of_nonneg (Finset.prod_nonneg fun i _ ↦
            pertGibbsWeight_nonneg _ _ _ _ _ _ _)]
          refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun i _ ↦
            pertGibbsWeight_nonneg _ _ _ _ _ _ _)
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hdiff_le τ) (abs_nonneg _)
      _ ≤ ∑ τ : Fin n → S, 1 * (|ψ τ| * (2 * (n : ℝ) * A)) :=
          Finset.sum_le_sum fun τ _ ↦ mul_le_mul_of_nonneg_right
            (prod_pertGibbsWeight_le_one _ _ _ _ _ _ _) (by positivity)
      _ = M * (2 * (n : ℝ) * A) := by simp only [one_mul, ← Finset.sum_mul, M]
  have hF_meas : Measurable (fun q : Ω₀ × (PertSpinIdx N P → ℝ) ↦ F q.1 q.2) :=
    Finset.measurable_sum Finset.univ fun τ _ ↦
      (Finset.measurable_prod Finset.univ fun i _ ↦
        measurable_pertGibbsWeight H₀ hH₀ restr s u (τ i)).mul measurable_const
  have hDF_meas : Measurable (fun q : Ω₀ × (PertSpinIdx N P → ℝ) ↦ DF q.1 q.2) :=
    Finset.measurable_sum Finset.univ fun τ _ ↦
      ((Finset.measurable_prod Finset.univ fun i _ ↦
        measurable_pertGibbsWeight H₀ hH₀ restr s u (τ i)).mul measurable_const).mul
        (measurable_const.sub (measurable_const.mul (Finset.measurable_sum Finset.univ fun σ' _ ↦
          (measurable_pertGibbsWeight H₀ hH₀ restr s u σ').mul measurable_const)))
  let idx : PertSpinIdx N P := ⟨p, α⟩
  have hL_int : Integrable (fun q : Ω₀ × (PertSpinIdx N P → ℝ) ↦ q.2 idx * F q.1 q.2)
      (P₀.prod (pertCouplingMeasure N P)) := by
    have hdom : Integrable (fun q : Ω₀ × (PertSpinIdx N P → ℝ) ↦ M * |q.2 idx|)
        (P₀.prod (pertCouplingMeasure N P)) :=
      ((integrable_abs_eval_pertCoupling N P idx).comp_snd P₀).const_mul M
    have hL_meas : Measurable (fun q : Ω₀ × (PertSpinIdx N P → ℝ) ↦ q.2 idx * F q.1 q.2) :=
      ((measurable_pi_apply idx : Measurable fun z : PertSpinIdx N P → ℝ ↦ z idx).comp
        measurable_snd).mul hF_meas
    refine hdom.mono' hL_meas.aestronglyMeasurable (.of_forall fun q ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, mul_comm M]
    exact mul_le_mul_of_nonneg_left (hF_le q.1 q.2) (abs_nonneg _)
  have hR_int : Integrable (fun q : Ω₀ × (PertSpinIdx N P → ℝ) ↦ DF q.1 q.2)
      (P₀.prod (pertCouplingMeasure N P)) :=
    Integrable.of_bound hDF_meas.aestronglyMeasurable (M * (2 * (n : ℝ) * A))
      (.of_forall fun q ↦ by rw [Real.norm_eq_abs]; exact hDF_le q.1 q.2)
  rw [integral_prod _ hL_int, integral_prod _ hR_int]
  refine integral_congr_ae (.of_forall fun q₀ ↦ ?_)
  dsimp only
  have hF_cont (z₀ : Ω₀) : Continuous (fun z : PertSpinIdx N P → ℝ ↦ F z₀ z) :=
    continuous_finsetSum Finset.univ fun τ _ ↦
      (continuous_finsetProd Finset.univ fun i _ ↦
        continuous_pertGibbsWeight_z H₀ restr s u z₀ (τ i)).mul continuous_const
  have hDF_cont (z₀ : Ω₀) : Continuous (fun z : PertSpinIdx N P → ℝ ↦ DF z₀ z) :=
    continuous_finsetSum Finset.univ fun τ _ ↦
      ((continuous_finsetProd Finset.univ fun i _ ↦
        continuous_pertGibbsWeight_z H₀ restr s u z₀ (τ i)).mul continuous_const).mul
        (continuous_const.sub (continuous_const.mul (continuous_finsetSum Finset.univ fun σ' _ ↦
          (continuous_pertGibbsWeight_z H₀ restr s u z₀ σ').mul continuous_const)))
  have hLq₀ : Integrable (fun z : PertSpinIdx N P → ℝ ↦ z idx * F q₀ z)
      (pertCouplingMeasure N P) := by
    refine ((integrable_abs_eval_pertCoupling N P idx).const_mul M).mono'
      (((continuous_apply idx).mul (hF_cont q₀)).aestronglyMeasurable) (.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, mul_comm M]
    exact mul_le_mul_of_nonneg_left (hF_le q₀ z) (abs_nonneg _)
  have hRq₀ : Integrable (fun z : PertSpinIdx N P → ℝ ↦ DF q₀ z) (pertCouplingMeasure N P) :=
    Integrable.of_bound (hDF_cont q₀).aestronglyMeasurable
      (M * (2 * (n : ℝ) * A)) (.of_forall fun z ↦ by rw [Real.norm_eq_abs]; exact hDF_le q₀ z)
  rw [pertCouplingMeasure_def] at hLq₀ hRq₀ ⊢
  rw [← TauCeti.integral_integral_update_pi _ idx hLq₀,
    ← TauCeti.integral_integral_update_pi _ idx hRq₀]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  let φ : ℝ → ℝ := fun t ↦ F q₀ (Function.update z idx t)
  have hφ_deriv (t : ℝ) : HasDerivAt φ (DF q₀ (Function.update z idx t)) t := by
    have hsum : HasDerivAt (fun t' ↦ ∑ τ : Fin n → S,
        (∏ i : Fin n, pertGibbsWeight H₀ restr s u q₀
          (Function.update z idx t') (τ i)) * ψ τ)
        (∑ τ : Fin n → S,
          ((∏ i : Fin n, pertGibbsWeight H₀ restr s u q₀
              (Function.update z idx t) (τ i)) *
            ∑ i : Fin n, (a (τ i) - ∑ σ' : S,
              pertGibbsWeight H₀ restr s u q₀
                (Function.update z idx t) σ' * a σ')) * ψ τ) t := by
      refine HasDerivAt.fun_sum fun τ _ ↦ ?_
      refine (hasDerivAt_prod_pertWeight
        (w := fun t' σ ↦ pertGibbsWeight H₀ restr s u q₀ (Function.update z idx t') σ)
        (d := fun σ ↦ a σ - ∑ σ' : S,
          pertGibbsWeight H₀ restr s u q₀ (Function.update z idx t) σ' * a σ')
        (fun i _ ↦ hasDerivAt_pertGibbsWeight_update H₀ restr s u q₀ z p α (τ i) t)).mul_const
          (ψ τ)
    refine hsum.congr_deriv ?_
    dsimp only [DF]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hφ_diff : Differentiable ℝ φ := fun t ↦ (hφ_deriv t).differentiableAt
  have hφ_der : deriv φ = fun t ↦ DF q₀ (Function.update z idx t) :=
    funext fun t ↦ (hφ_deriv t).deriv
  have hxφ_int : Integrable (fun t : ℝ ↦ t * φ t) (gaussianReal 0 1) := by
    have habs := TauCeti.Probability.integrable_abs_gaussianReal 0 1
    refine (habs.const_mul M).mono'
      ((continuous_id.mul hφ_diff.continuous).aestronglyMeasurable) (.of_forall fun t ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, mul_comm M]
    exact mul_le_mul_of_nonneg_left (hF_le q₀ (Function.update z idx t)) (abs_nonneg _)
  have hdφ_int : Integrable (deriv φ) (gaussianReal 0 1) := by
    rw [hφ_der]
    have hupd_cont : Continuous (fun t : ℝ ↦ Function.update z idx t) := by
      refine continuous_pi fun j ↦ ?_
      by_cases hj : j = idx
      · subst hj
        exact continuous_id.congr (fun t ↦ (Function.update_self idx t z).symm)
      · exact continuous_const.congr (fun t ↦ (Function.update_of_ne hj t z).symm)
    have hcont_d : Continuous (fun t ↦ DF q₀ (Function.update z idx t)) :=
      (hDF_cont q₀).comp hupd_cont
    exact Integrable.of_bound hcont_d.aestronglyMeasurable (M * (2 * (n : ℝ) * A))
      (.of_forall fun t ↦ by rw [Real.norm_eq_abs]; exact hDF_le q₀ (Function.update z idx t))
  have hibp := TauCeti.Probability.integral_mul_eq_integral_deriv_gaussianReal φ hφ_diff
    hxφ_int hdφ_int
  simpa only [φ, Function.update_self, hφ_der] using hibp

private lemma inv_pow_mul_sum_prod_isingSpin_eq {N : ℕ} (_hN : 1 ≤ N) (k : ℕ)
    (σ τ : Fin N → Bool) :
    ((N : ℝ) ^ k)⁻¹ * ∑ α : Fin k → Fin N,
        (∏ j : Fin k, isingSpin (σ (α j))) * (∏ j : Fin k, isingSpin (τ (α j))) =
      (siteOverlap Finset.univ (isingSpin ∘ σ) (isingSpin ∘ τ)) ^ k := by
  have hprod : ∑ α : Fin k → Fin N,
      (∏ j : Fin k, isingSpin (σ (α j))) * (∏ j : Fin k, isingSpin (τ (α j))) =
      (∑ i : Fin N, isingSpin (σ i) * isingSpin (τ i)) ^ k := by
    have h1 : ∀ α : Fin k → Fin N,
        (∏ j : Fin k, isingSpin (σ (α j))) * (∏ j : Fin k, isingSpin (τ (α j))) =
          ∏ j : Fin k, isingSpin (σ (α j)) * isingSpin (τ (α j)) := fun α ↦ by
      rw [← Finset.prod_mul_distrib]
    simp_rw [h1]
    exact (Fintype.prod_sum fun (_ : Fin k) (i : Fin N) ↦
      isingSpin (σ i) * isingSpin (τ i)).symm.trans (by simp)
  rw [hprod, siteOverlap_def, Finset.card_univ, Fintype.card_fin, mul_pow, inv_pow]
  rfl

/-- Gaussian integration-by-parts identity in the `(p + 1)`-spin perturbation field `z` for
general perturbed Gibbs weights at arbitrary truncation `P : ℕ`, perturbation scale `s : ℝ`,
and distinguished replica index `k : Fin n`. -/
lemma pertGibbsIBP_z {N : ℕ} (hN : 1 ≤ N) {P : ℕ} {Ω₀ S : Type*} [MeasurableSpace Ω₀]
    (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀] [Fintype S] [Nonempty S]
    (H₀ : Ω₀ → S → ℝ) (hH₀ : ∀ σ, Measurable fun q₀ ↦ H₀ q₀ σ)
    (restr : S → (Fin N → Bool)) (n : ℕ) (k : Fin n) (s : ℝ)
    (u : Fin P → ℝ) (p : Fin P) (ψ : (Fin n → S) → ℝ) :
    (∫ q : Ω₀ × (PertSpinIdx N P → ℝ),
      ∑ τ : Fin n → S,
        (∏ i : Fin n, pertGibbsWeight H₀ restr s u q.1 q.2 (τ i)) *
          ψ τ * pertTermField p q.2 (restr (τ k))
      ∂(P₀.prod (pertCouplingMeasure N P))) =
    s * pertWeight p.val * u p *
      ∫ q : Ω₀ × (PertSpinIdx N P → ℝ),
        ∑ τ : Fin n → S,
          (∏ i : Fin n, pertGibbsWeight H₀ restr s u q.1 q.2 (τ i)) *
            ψ τ *
            ((∑ i : Fin n,
                (siteOverlap Finset.univ (isingSpin ∘ restr (τ k))
                  (isingSpin ∘ restr (τ i))) ^ (p.val + 1)) -
              (n : ℝ) * ∑ σ' : S,
                pertGibbsWeight H₀ restr s u q.1 q.2 σ' *
                  (siteOverlap Finset.univ (isingSpin ∘ restr (τ k))
                    (isingSpin ∘ restr σ')) ^ (p.val + 1))
        ∂(P₀.prod (pertCouplingMeasure N P)) := by
  let c₀ : ℝ := (Real.sqrt ((N : ℝ) ^ (p.val + 1)))⁻¹
  let ψ_α (α : Fin (p.val + 1) → Fin N) (τ : Fin n → S) : ℝ :=
    ψ τ * ∏ j : Fin (p.val + 1), isingSpin (restr (τ k) (α j))
  let L_α (α : Fin (p.val + 1) → Fin N) (q : Ω₀ × (PertSpinIdx N P → ℝ)) : ℝ :=
    c₀ * (q.2 ⟨p, α⟩ * ∑ τ : Fin n → S,
      (∏ i : Fin n, pertGibbsWeight H₀ restr s u q.1 q.2 (τ i)) * ψ_α α τ)
  let R_α (α : Fin (p.val + 1) → Fin N) (q : Ω₀ × (PertSpinIdx N P → ℝ)) : ℝ :=
    c₀ * ∑ τ : Fin n → S,
      (∏ i : Fin n, pertGibbsWeight H₀ restr s u q.1 q.2 (τ i)) *
        ψ_α α τ *
        (∑ i : Fin n, (s * pertWeight p.val * u p * c₀ *
            ∏ j : Fin (p.val + 1), isingSpin (restr (τ i) (α j))) -
          (n : ℝ) * ∑ σ' : S,
            pertGibbsWeight H₀ restr s u q.1 q.2 σ' *
              (s * pertWeight p.val * u p * c₀ *
                ∏ j : Fin (p.val + 1), isingSpin (restr σ' (α j))))
  have hcoord (α : Fin (p.val + 1) → Fin N) :
      (∫ q, L_α α q ∂(P₀.prod (pertCouplingMeasure N P))) =
        ∫ q, R_α α q ∂(P₀.prod (pertCouplingMeasure N P)) := by
    dsimp only [L_α, R_α]
    rw [integral_const_mul, integral_const_mul]
    congr 1
    exact pertGibbsIBP_z_coord P₀ H₀ hH₀ restr s u n p α (ψ_α α)
  have hL_int (α : Fin (p.val + 1) → Fin N) :
      Integrable (L_α α) (P₀.prod (pertCouplingMeasure N P)) := by
    let M : ℝ := ∑ τ : Fin n → S, |ψ τ|
    have hψ_bdd (τ : Fin n → S) : |ψ_α α τ| ≤ M := by
      dsimp only [ψ_α]
      rw [abs_mul, Finset.abs_prod]
      simp only [abs_isingSpin, Finset.prod_const_one, mul_one]
      exact Finset.single_le_sum (fun τ' _ ↦ abs_nonneg (ψ τ')) (Finset.mem_univ τ)
    have hF_le (q : Ω₀ × (PertSpinIdx N P → ℝ)) :
        |∑ τ : Fin n → S,
          (∏ i : Fin n, pertGibbsWeight H₀ restr s u q.1 q.2 (τ i)) * ψ_α α τ| ≤ M := by
      calc |∑ τ : Fin n → S,
              (∏ i : Fin n, pertGibbsWeight H₀ restr s u q.1 q.2 (τ i)) * ψ_α α τ|
          ≤ ∑ τ : Fin n → S,
              (∏ i : Fin n, pertGibbsWeight H₀ restr s u q.1 q.2 (τ i)) * |ψ_α α τ| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
            exact Finset.sum_congr rfl fun τ _ ↦ by
              rw [abs_mul, abs_of_nonneg (Finset.prod_nonneg fun i _ ↦
                pertGibbsWeight_nonneg _ _ _ _ _ _ _)]
        _ ≤ ∑ τ : Fin n → S,
              (∏ i : Fin n, pertGibbsWeight H₀ restr s u q.1 q.2 (τ i)) * M :=
            Finset.sum_le_sum fun τ _ ↦ mul_le_mul_of_nonneg_left (hψ_bdd τ)
              (Finset.prod_nonneg fun i _ ↦ pertGibbsWeight_nonneg _ _ _ _ _ _ _)
        _ = M := by
            rw [← Finset.sum_mul]
            have hsum1 : ∑ τ : Fin n → S,
                ∏ i : Fin n, pertGibbsWeight H₀ restr s u q.1 q.2 (τ i) = 1 := by
              rw [← Fintype.sum_pow (fun σ ↦ pertGibbsWeight H₀ restr s u q.1 q.2 σ) n]
              simp [sum_pertGibbsWeight]
            rw [hsum1, one_mul]
    have hmeas : Measurable (L_α α) :=
      measurable_const.mul
        (((measurable_pi_apply (⟨p, α⟩ : PertSpinIdx N P)).comp measurable_snd).mul
        (Finset.measurable_sum Finset.univ fun τ _ ↦
          (Finset.measurable_prod Finset.univ fun i _ ↦
            measurable_pertGibbsWeight H₀ hH₀ restr s u (τ i)).mul measurable_const))
    have hdom : Integrable (fun q : Ω₀ × (PertSpinIdx N P → ℝ) ↦ |c₀| * M * |q.2 ⟨p, α⟩|)
        (P₀.prod (pertCouplingMeasure N P)) :=
      ((integrable_abs_eval_pertCoupling N P ⟨p, α⟩).comp_snd P₀).const_mul (|c₀| * M)
    refine hdom.mono' hmeas.aestronglyMeasurable (.of_forall fun q ↦ ?_)
    rw [Real.norm_eq_abs]
    dsimp only [L_α]
    rw [abs_mul, abs_mul]
    calc |c₀| * (|q.2 ⟨p, α⟩| * |∑ τ, _|)
        ≤ |c₀| * (|q.2 ⟨p, α⟩| * M) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hF_le q) (abs_nonneg _))
            (abs_nonneg _)
      _ = |c₀| * M * |q.2 ⟨p, α⟩| := by ring
  have hR_int (α : Fin (p.val + 1) → Fin N) :
      Integrable (R_α α) (P₀.prod (pertCouplingMeasure N P)) := by
    have hmeas : Measurable (R_α α) :=
      measurable_const.mul (Finset.measurable_sum Finset.univ fun τ _ ↦
        ((Finset.measurable_prod Finset.univ fun i _ ↦
          measurable_pertGibbsWeight H₀ hH₀ restr s u (τ i)).mul measurable_const).mul
          (measurable_const.sub (measurable_const.mul
            (Finset.measurable_sum Finset.univ fun σ' _ ↦
              (measurable_pertGibbsWeight H₀ hH₀ restr s u σ').mul measurable_const))))
    let B : ℝ := |c₀| * (∑ τ : Fin n → S, |ψ τ|) *
      (2 * (n : ℝ) * |s * pertWeight p.val * u p * c₀|)
    refine Integrable.of_bound hmeas.aestronglyMeasurable B (.of_forall fun q ↦ ?_)
    rw [Real.norm_eq_abs]
    dsimp only [R_α]
    rw [abs_mul]
    have hdiff_le (τ : Fin n → S) :
        |∑ i : Fin n, (s * pertWeight p.val * u p * c₀ *
            ∏ j : Fin (p.val + 1), isingSpin (restr (τ i) (α j))) -
          (n : ℝ) * ∑ σ' : S, pertGibbsWeight H₀ restr s u q.1 q.2 σ' *
            (s * pertWeight p.val * u p * c₀ *
              ∏ j : Fin (p.val + 1), isingSpin (restr σ' (α j)))| ≤
          2 * (n : ℝ) * |s * pertWeight p.val * u p * c₀| := by
      have ha1 (σ : S) :
          |s * pertWeight p.val * u p * c₀ *
            ∏ j : Fin (p.val + 1), isingSpin (restr σ (α j))| =
            |s * pertWeight p.val * u p * c₀| := by
        rw [abs_mul, Finset.abs_prod]
        simp [abs_isingSpin]
      have h1 : |∑ i : Fin n, (s * pertWeight p.val * u p * c₀ *
          ∏ j : Fin (p.val + 1), isingSpin (restr (τ i) (α j)))| ≤
          (n : ℝ) * |s * pertWeight p.val * u p * c₀| :=
        (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦
          (ha1 (τ i)).le).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul]))
      have h2 : |∑ σ' : S, pertGibbsWeight H₀ restr s u q.1 q.2 σ' *
          (s * pertWeight p.val * u p * c₀ *
            ∏ j : Fin (p.val + 1), isingSpin (restr σ' (α j)))| ≤
          |s * pertWeight p.val * u p * c₀| := by
        calc |∑ σ' : S, _|
            ≤ ∑ σ' : S, pertGibbsWeight H₀ restr s u q.1 q.2 σ' *
                |s * pertWeight p.val * u p * c₀| := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
              exact Finset.sum_congr rfl fun σ' _ ↦ by
                rw [abs_mul, abs_of_nonneg (pertGibbsWeight_nonneg _ _ _ _ _ _ _), ha1 σ']
          _ = |s * pertWeight p.val * u p * c₀| := by
              rw [← Finset.sum_mul, sum_pertGibbsWeight, one_mul]
      calc |∑ i : Fin n, _ - (n : ℝ) * ∑ σ' : S, _|
          ≤ |∑ i : Fin n, _| + |(n : ℝ) * ∑ σ' : S, _| := abs_sub _ _
        _ ≤ (n : ℝ) * |s * pertWeight p.val * u p * c₀| +
              (n : ℝ) * |s * pertWeight p.val * u p * c₀| := by
            have h2n : |(n : ℝ) * ∑ σ' : S,
                pertGibbsWeight H₀ restr s u q.1 q.2 σ' *
                  (s * pertWeight p.val * u p * c₀ *
                    ∏ j : Fin (p.val + 1), isingSpin (restr σ' (α j)))| =
                (n : ℝ) * |∑ σ' : S,
                  pertGibbsWeight H₀ restr s u q.1 q.2 σ' *
                    (s * pertWeight p.val * u p * c₀ *
                      ∏ j : Fin (p.val + 1), isingSpin (restr σ' (α j)))| := by
              rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
            rw [h2n]
            exact add_le_add h1 (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg n))
        _ = 2 * (n : ℝ) * |s * pertWeight p.val * u p * c₀| := by ring
    have hψ_bdd (τ : Fin n → S) : |ψ_α α τ| ≤ |ψ τ| := by
      dsimp only [ψ_α]; rw [abs_mul, Finset.abs_prod]; simp [abs_isingSpin]
    calc |c₀| * |∑ τ : Fin n → S, _|
        ≤ |c₀| * ∑ τ : Fin n → S,
            (∏ i : Fin n, pertGibbsWeight H₀ restr s u q.1 q.2 (τ i)) *
              (|ψ τ| * (2 * (n : ℝ) * |s * pertWeight p.val * u p * c₀|)) := by
          refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun τ _ ↦ ?_)) (abs_nonneg _)
          rw [mul_assoc, abs_mul, abs_of_nonneg (Finset.prod_nonneg fun i _ ↦
            pertGibbsWeight_nonneg _ _ _ _ _ _ _)]
          refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun i _ ↦
            pertGibbsWeight_nonneg _ _ _ _ _ _ _)
          rw [abs_mul]
          exact mul_le_mul (hψ_bdd τ) (hdiff_le τ) (abs_nonneg _) (abs_nonneg _)
      _ ≤ |c₀| * ∑ τ : Fin n → S,
            1 * (|ψ τ| * (2 * (n : ℝ) * |s * pertWeight p.val * u p * c₀|)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun τ _ ↦
            mul_le_mul_of_nonneg_right (prod_pertGibbsWeight_le_one _ _ _ _ _ _ _) (by positivity))
            (abs_nonneg _)
      _ = B := by simp only [one_mul, ← Finset.sum_mul, B]; ring
  have hsum_eq :
      (∫ q, ∑ α : Fin (p.val + 1) → Fin N, L_α α q ∂(P₀.prod (pertCouplingMeasure N P))) =
        ∫ q, ∑ α : Fin (p.val + 1) → Fin N, R_α α q ∂(P₀.prod (pertCouplingMeasure N P)) := by
    rw [integral_finsetSum Finset.univ fun α _ ↦ hL_int α,
      integral_finsetSum Finset.univ fun α _ ↦ hR_int α]
    exact Finset.sum_congr rfl fun α _ ↦ hcoord α
  have hL_pt (q : Ω₀ × (PertSpinIdx N P → ℝ)) :
      (∑ α : Fin (p.val + 1) → Fin N, L_α α q) =
        ∑ τ : Fin n → S,
          (∏ i : Fin n, pertGibbsWeight H₀ restr s u q.1 q.2 (τ i)) *
            ψ τ * pertTermField p q.2 (restr (τ k)) := by
    dsimp only [L_α, ψ_α]
    rw [← Finset.mul_sum]
    have hswap : (∑ α : Fin (p.val + 1) → Fin N, q.2 ⟨p, α⟩ *
        ∑ τ : Fin n → S,
          (∏ i : Fin n, pertGibbsWeight H₀ restr s u q.1 q.2 (τ i)) *
            (ψ τ * ∏ j : Fin (p.val + 1), isingSpin (restr (τ k) (α j)))) =
        ∑ τ : Fin n → S,
          (∏ i : Fin n, pertGibbsWeight H₀ restr s u q.1 q.2 (τ i)) *
            ψ τ * ∑ α : Fin (p.val + 1) → Fin N,
              q.2 ⟨p, α⟩ *
                ∏ j : Fin (p.val + 1), isingSpin (restr (τ k) (α j)) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun τ _ ↦ Finset.sum_congr rfl fun α _ ↦ by ring
    rw [hswap, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [pertTermField_def]
    dsimp only [c₀]
    ring
  have hR_pt (q : Ω₀ × (PertSpinIdx N P → ℝ)) :
      (∑ α : Fin (p.val + 1) → Fin N, R_α α q) =
        s * pertWeight p.val * u p *
          ∑ τ : Fin n → S,
            (∏ i : Fin n, pertGibbsWeight H₀ restr s u q.1 q.2 (τ i)) *
              ψ τ *
              ((∑ i : Fin n,
                  (siteOverlap Finset.univ (isingSpin ∘ restr (τ k))
                    (isingSpin ∘ restr (τ i))) ^ (p.val + 1)) -
                (n : ℝ) * ∑ σ' : S,
                  pertGibbsWeight H₀ restr s u q.1 q.2 σ' *
                    (siteOverlap Finset.univ (isingSpin ∘ restr (τ k))
                      (isingSpin ∘ restr σ')) ^ (p.val + 1)) := by
    have hc₀ : c₀ * c₀ = ((N : ℝ) ^ (p.val + 1))⁻¹ := by
      dsimp only [c₀]
      rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
    dsimp only [R_α, ψ_α]
    rw [← Finset.mul_sum]
    have hswap : (∑ α : Fin (p.val + 1) → Fin N, ∑ τ : Fin n → S,
        (∏ i : Fin n, pertGibbsWeight H₀ restr s u q.1 q.2 (τ i)) *
          (ψ τ * ∏ j : Fin (p.val + 1), isingSpin (restr (τ k) (α j))) *
          (∑ i : Fin n, (s * pertWeight p.val * u p * c₀ *
              ∏ j : Fin (p.val + 1), isingSpin (restr (τ i) (α j))) -
            (n : ℝ) * ∑ σ' : S,
              pertGibbsWeight H₀ restr s u q.1 q.2 σ' *
                (s * pertWeight p.val * u p * c₀ *
                  ∏ j : Fin (p.val + 1), isingSpin (restr σ' (α j))))) =
        ∑ τ : Fin n → S,
          (∏ i : Fin n, pertGibbsWeight H₀ restr s u q.1 q.2 (τ i)) *
            ψ τ * (s * pertWeight p.val * u p * c₀) *
            ((∑ i : Fin n, ∑ α : Fin (p.val + 1) → Fin N,
                (∏ j : Fin (p.val + 1), isingSpin (restr (τ k) (α j))) *
                  (∏ j : Fin (p.val + 1), isingSpin (restr (τ i) (α j)))) -
              (n : ℝ) * ∑ σ' : S,
                pertGibbsWeight H₀ restr s u q.1 q.2 σ' *
                  ∑ α : Fin (p.val + 1) → Fin N,
                    (∏ j : Fin (p.val + 1), isingSpin (restr (τ k) (α j))) *
                      (∏ j : Fin (p.val + 1), isingSpin (restr σ' (α j)))) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      have hterm_α (α : Fin (p.val + 1) → Fin N) :
          (∏ i : Fin n, pertGibbsWeight H₀ restr s u q.1 q.2 (τ i)) *
            (ψ τ * ∏ j : Fin (p.val + 1), isingSpin (restr (τ k) (α j))) *
            (∑ i : Fin n, (s * pertWeight p.val * u p * c₀ *
                ∏ j : Fin (p.val + 1), isingSpin (restr (τ i) (α j))) -
              (n : ℝ) * ∑ σ' : S,
                pertGibbsWeight H₀ restr s u q.1 q.2 σ' *
                  (s * pertWeight p.val * u p * c₀ *
                    ∏ j : Fin (p.val + 1), isingSpin (restr σ' (α j)))) =
            (∏ i : Fin n, pertGibbsWeight H₀ restr s u q.1 q.2 (τ i)) *
              ψ τ * (s * pertWeight p.val * u p * c₀) *
              ((∑ i : Fin n,
                  (∏ j : Fin (p.val + 1), isingSpin (restr (τ k) (α j))) *
                    (∏ j : Fin (p.val + 1), isingSpin (restr (τ i) (α j)))) -
                (n : ℝ) * ∑ σ' : S,
                  pertGibbsWeight H₀ restr s u q.1 q.2 σ' *
                    ((∏ j : Fin (p.val + 1), isingSpin (restr (τ k) (α j))) *
                      (∏ j : Fin (p.val + 1), isingSpin (restr σ' (α j))))) := by
        simp only [Finset.mul_sum, mul_sub]
        ring_nf
      simp_rw [hterm_α, ← Finset.mul_sum, Finset.sum_sub_distrib]
      congr 1
      refine congrArg₂ (fun a b : ℝ ↦ a - b) ?_ ?_
      · simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      · rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun σ' _ ↦ by rw [← Finset.mul_sum]
    rw [hswap, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    let Sτ : ℝ :=
      (∑ i : Fin n, ∑ α : Fin (p.val + 1) → Fin N,
          (∏ j : Fin (p.val + 1), isingSpin (restr (τ k) (α j))) *
            (∏ j : Fin (p.val + 1), isingSpin (restr (τ i) (α j)))) -
        (n : ℝ) * ∑ σ' : S,
          pertGibbsWeight H₀ restr s u q.1 q.2 σ' *
            ∑ α : Fin (p.val + 1) → Fin N,
              (∏ j : Fin (p.val + 1), isingSpin (restr (τ k) (α j))) *
                (∏ j : Fin (p.val + 1), isingSpin (restr σ' (α j)))
    have hscale : c₀ * ((∏ i : Fin n, pertGibbsWeight H₀ restr s u q.1 q.2 (τ i)) *
        ψ τ * (s * pertWeight p.val * u p * c₀) * Sτ) =
        s * pertWeight p.val * u p *
          ((∏ i : Fin n, pertGibbsWeight H₀ restr s u q.1 q.2 (τ i)) *
            ψ τ) * (((N : ℝ) ^ (p.val + 1))⁻¹ * Sτ) := by
      calc c₀ * ((∏ i, _) * ψ τ * (s * pertWeight p.val * u p * c₀) * Sτ)
          = s * pertWeight p.val * u p * ((∏ i, _) * ψ τ) * ((c₀ * c₀) * Sτ) := by ring
        _ = _ := by rw [hc₀]
    calc c₀ * ((∏ i, _) * ψ τ * (s * pertWeight p.val * u p * c₀) * Sτ)
        = s * pertWeight p.val * u p * ((∏ i, _) * ψ τ) *
            (((N : ℝ) ^ (p.val + 1))⁻¹ * Sτ) := hscale
      _ = _ := by
          dsimp only [Sτ]
          rw [mul_sub, Finset.mul_sum, mul_left_comm ((N : ℝ) ^ (p.val + 1))⁻¹ (n : ℝ),
            Finset.mul_sum]
          have h1 (i : Fin n) :
              ((N : ℝ) ^ (p.val + 1))⁻¹ * ∑ α : Fin (p.val + 1) → Fin N,
                (∏ j : Fin (p.val + 1), isingSpin (restr (τ k) (α j))) *
                  (∏ j : Fin (p.val + 1), isingSpin (restr (τ i) (α j))) =
                (siteOverlap Finset.univ (isingSpin ∘ restr (τ k))
                  (isingSpin ∘ restr (τ i))) ^ (p.val + 1) :=
            inv_pow_mul_sum_prod_isingSpin_eq hN (p.val + 1) (restr (τ k)) (restr (τ i))
          have h2 (σ' : S) :
              ((N : ℝ) ^ (p.val + 1))⁻¹ *
                (pertGibbsWeight H₀ restr s u q.1 q.2 σ' *
                  ∑ α : Fin (p.val + 1) → Fin N,
                    (∏ j : Fin (p.val + 1), isingSpin (restr (τ k) (α j))) *
                      (∏ j : Fin (p.val + 1), isingSpin (restr σ' (α j)))) =
                pertGibbsWeight H₀ restr s u q.1 q.2 σ' *
                  (siteOverlap Finset.univ (isingSpin ∘ restr (τ k))
                    (isingSpin ∘ restr σ')) ^ (p.val + 1) := by
            rw [mul_left_comm, inv_pow_mul_sum_prod_isingSpin_eq hN (p.val + 1)
              (restr (τ k)) (restr σ')]
          simp_rw [h1, h2]
          ring
  simp_rw [hL_pt, hR_pt] at hsum_eq
  rwa [integral_const_mul] at hsum_eq

end PerturbedGibbsIBP

section ExtendedPerturbedIBP

private noncomputable def pertExtBaseHam (N m : ℕ) (β_eff h : ℝ)
    (g : Fin (N + m) × Fin (N + m) → ℝ) (σ : Fin (N + m) → Bool) : ℝ :=
  β_eff * skHamiltonian g σ + h * ∑ i : Fin (N + m), isingSpin (σ i)

private lemma measurable_pertExtBaseHam (N m : ℕ) (β_eff h : ℝ) (σ : Fin (N + m) → Bool) :
    Measurable fun g : Fin (N + m) × Fin (N + m) → ℝ ↦ pertExtBaseHam N m β_eff h g σ := by
  have hc : Continuous fun g : Fin (N + m) × Fin (N + m) → ℝ ↦
      pertExtBaseHam N m β_eff h g σ := by
    unfold pertExtBaseHam
    simp_rw [skHamiltonian_def]
    exact (continuous_const.mul (continuous_const.mul (continuous_finsetSum Finset.univ
      fun q _ ↦ ((continuous_apply q).mul continuous_const).mul continuous_const))).add
      continuous_const
  exact hc.measurable

private lemma pertExtWeight_eq_pertGibbsWeight {N m : ℕ} (β_eff h s : ℝ) (u : Fin N → ℝ)
    (g : Fin (N + m) × Fin (N + m) → ℝ) (z : PertSpinIdx N N → ℝ) (σ : Fin (N + m) → Bool) :
    pertExtWeight β_eff h s u g z σ =
      pertGibbsWeight (pertExtBaseHam N m β_eff h) pertExtSpinRestr s u g z σ := rfl

/-- Any finite product of extended perturbed SK Gibbs weights is at most `1`. -/
lemma prod_pertExtWeight_le_one {N m : ℕ} (β_eff h s : ℝ) (u : Fin N → ℝ)
    (g : Fin (N + m) × Fin (N + m) → ℝ) (z : PertSpinIdx N N → ℝ)
    {r : ℕ} (τ : Fin r → (Fin (N + m) → Bool)) :
    ∏ i : Fin r, pertExtWeight β_eff h s u g z (τ i) ≤ 1 := by
  simp_rw [pertExtWeight_eq_pertGibbsWeight]
  exact prod_pertGibbsWeight_le_one (pertExtBaseHam N m β_eff h) pertExtSpinRestr s u g z τ

/-- Coordinatewise Gaussian integration-by-parts identity in the perturbation field `z` for
the `(N + m)`-spin extended perturbed SK Gibbs weights at arbitrary scale `s : ℝ`. -/
lemma pertExtIBP_z_coord {N m : ℕ} (β_eff h s : ℝ) (u : Fin N → ℝ) (n : ℕ)
    (p : Fin N) (α : Fin (p.val + 1) → Fin N)
    (ψ : (Fin n → (Fin (N + m) → Bool)) → ℝ) :
    let a : (Fin (N + m) → Bool) → ℝ := fun τ ↦
      s * pertWeight p.val * u p * (Real.sqrt ((N : ℝ) ^ (p.val + 1)))⁻¹ *
        ∏ j : Fin (p.val + 1), isingSpin (pertExtSpinRestr τ (α j))
    (∫ q : (Fin (N + m) × Fin (N + m) → ℝ) × (PertSpinIdx N N → ℝ),
      q.2 ⟨p, α⟩ * ∑ τ : Fin n → (Fin (N + m) → Bool),
        (∏ i : Fin n, pertExtWeight β_eff h s u q.1 q.2 (τ i)) * ψ τ
      ∂pertExtGZMeasure N m) =
    ∫ q : (Fin (N + m) × Fin (N + m) → ℝ) × (PertSpinIdx N N → ℝ),
      ∑ τ : Fin n → (Fin (N + m) → Bool),
        (∏ i : Fin n, pertExtWeight β_eff h s u q.1 q.2 (τ i)) *
          ψ τ * (∑ i : Fin n, a (τ i) -
            (n : ℝ) * ∑ σ' : Fin (N + m) → Bool,
              pertExtWeight β_eff h s u q.1 q.2 σ' * a σ')
      ∂pertExtGZMeasure N m := by
  rw [pertExtGZMeasure_def]
  simp_rw [pertExtWeight_eq_pertGibbsWeight]
  exact pertGibbsIBP_z_coord (skCouplingMeasure (N + m)) (pertExtBaseHam N m β_eff h)
    (measurable_pertExtBaseHam N m β_eff h) pertExtSpinRestr s u n p α ψ

/-- Gaussian integration-by-parts identity in the `(p + 1)`-spin perturbation field `z` for the
`(N + m)`-spin extended perturbed SK model at arbitrary scale `s : ℝ` and replica index `k : Fin n`.
-/
lemma pertExtIBP_z {N : ℕ} (hN : 1 ≤ N) (m n : ℕ) (k : Fin n) (β_eff h s : ℝ)
    (u : Fin N → ℝ) (p : Fin N) (ψ : (Fin n → (Fin (N + m) → Bool)) → ℝ) :
    (∫ q : (Fin (N + m) × Fin (N + m) → ℝ) × (PertSpinIdx N N → ℝ),
      ∑ τ : Fin n → (Fin (N + m) → Bool),
        (∏ i : Fin n, pertExtWeight β_eff h s u q.1 q.2 (τ i)) *
          ψ τ * pertTermField p q.2 (pertExtSpinRestr (τ k))
      ∂pertExtGZMeasure N m) =
    s * pertWeight p.val * u p *
      ∫ q : (Fin (N + m) × Fin (N + m) → ℝ) × (PertSpinIdx N N → ℝ),
        ∑ τ : Fin n → (Fin (N + m) → Bool),
          (∏ i : Fin n, pertExtWeight β_eff h s u q.1 q.2 (τ i)) *
            ψ τ *
            ((∑ i : Fin n,
                (siteOverlap Finset.univ (isingSpin ∘ pertExtSpinRestr (τ k))
                  (isingSpin ∘ pertExtSpinRestr (τ i))) ^ (p.val + 1)) -
              (n : ℝ) * ∑ σ' : Fin (N + m) → Bool,
                pertExtWeight β_eff h s u q.1 q.2 σ' *
                  (siteOverlap Finset.univ (isingSpin ∘ pertExtSpinRestr (τ k))
                    (isingSpin ∘ pertExtSpinRestr σ')) ^ (p.val + 1))
        ∂pertExtGZMeasure N m := by
  rw [pertExtGZMeasure_def]
  simp_rw [pertExtWeight_eq_pertGibbsWeight]
  exact pertGibbsIBP_z hN (skCouplingMeasure (N + m)) (pertExtBaseHam N m β_eff h)
    (measurable_pertExtBaseHam N m β_eff h) pertExtSpinRestr n k s u p ψ

/-- Quenched extended perturbed Gibbs average of the `(p + 1)`-spin field. -/
@[expose] noncomputable def pertExtTermMean (N m : ℕ) (β_eff h : ℝ) (u : Fin N → ℝ) (p : Fin N)
    (q : (Fin (N + m) × Fin (N + m) → ℝ) × (PertSpinIdx N N → ℝ)) : ℝ :=
  ∑ σ : Fin (N + m) → Bool,
    pertExtWeight β_eff h (pertScale N) u q.1 q.2 σ *
      pertTermField p q.2 (pertExtSpinRestr σ)

/-- Quenched extended perturbed Gibbs variance of the `(p + 1)`-spin field. -/
@[expose] noncomputable def pertExtTermVar (N m : ℕ) (β_eff h : ℝ) (u : Fin N → ℝ) (p : Fin N)
    (q : (Fin (N + m) × Fin (N + m) → ℝ) × (PertSpinIdx N N → ℝ)) : ℝ :=
  ∑ σ : Fin (N + m) → Bool,
    pertExtWeight β_eff h (pertScale N) u q.1 q.2 σ *
      (pertTermField p q.2 (pertExtSpinRestr σ) - pertExtTermMean N m β_eff h u p q) ^ 2

/-- Definitional unfolding of `pertExtTermMean`. -/
lemma pertExtTermMean_def (N m : ℕ) (β_eff h : ℝ) (u : Fin N → ℝ) (p : Fin N)
    (q : (Fin (N + m) × Fin (N + m) → ℝ) × (PertSpinIdx N N → ℝ)) :
    pertExtTermMean N m β_eff h u p q = ∑ σ : Fin (N + m) → Bool,
      pertExtWeight β_eff h (pertScale N) u q.1 q.2 σ *
        pertTermField p q.2 (pertExtSpinRestr σ) := rfl

/-- Definitional unfolding of `pertExtTermVar`. -/
lemma pertExtTermVar_def (N m : ℕ) (β_eff h : ℝ) (u : Fin N → ℝ) (p : Fin N)
    (q : (Fin (N + m) × Fin (N + m) → ℝ) × (PertSpinIdx N N → ℝ)) :
    pertExtTermVar N m β_eff h u p q = ∑ σ : Fin (N + m) → Bool,
      pertExtWeight β_eff h (pertScale N) u q.1 q.2 σ *
        (pertTermField p q.2 (pertExtSpinRestr σ) - pertExtTermMean N m β_eff h u p q) ^ 2 := rfl

/-- The quenched perturbation term mean is continuous in the disorder `(g, z)`. -/
lemma continuous_pertExtTermMean (N m : ℕ) (β_eff h : ℝ) (u : Fin N → ℝ) (p : Fin N) :
    Continuous (pertExtTermMean N m β_eff h u p) :=
  continuous_finsetSum Finset.univ fun σ _ ↦
    (continuous_pertExtWeight_gz N m β_eff h (pertScale N) u σ).mul
      ((continuous_pertTermField p (pertExtSpinRestr σ)).comp continuous_snd)

/-- The quenched perturbation term mean is integrable under `pertExtGZMeasure N m`. -/
lemma integrable_pertExtTermMean (N m : ℕ) (β_eff h : ℝ) (u : Fin N → ℝ) (p : Fin N) :
    Integrable (pertExtTermMean N m β_eff h u p) (pertExtGZMeasure N m) := by
  let B (q : (Fin (N + m) × Fin (N + m) → ℝ) × (PertSpinIdx N N → ℝ)) : ℝ :=
    (Real.sqrt ((N : ℝ) ^ (p.val + 1)))⁻¹ * ∑ α : Fin (p.val + 1) → Fin N, |q.2 ⟨p, α⟩|
  have hB_int : Integrable B (pertExtGZMeasure N m) := by
    exact (integrable_finsetSum Finset.univ fun α _ ↦
      ((integrable_abs_eval_pertCoupling N N ⟨p, α⟩).comp_snd
        (skCouplingMeasure (N + m)))).const_mul _
  refine hB_int.mono' (continuous_pertExtTermMean N m β_eff h u p).aestronglyMeasurable
    (.of_forall fun q ↦ ?_)
  have hX (σ : Fin (N + m) → Bool) : |pertTermField p q.2 (pertExtSpinRestr σ)| ≤ B q := by
    rw [pertTermField_def, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans_eq ?_)
      (inv_nonneg.mpr (Real.sqrt_nonneg _))
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [abs_mul, Finset.abs_prod]
    simp [abs_isingSpin]
  rw [Real.norm_eq_abs]
  calc |pertExtTermMean N m β_eff h u p q|
      ≤ ∑ σ : Fin (N + m) → Bool,
          pertExtWeight β_eff h (pertScale N) u q.1 q.2 σ *
            |pertTermField p q.2 (pertExtSpinRestr σ)| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
        exact Finset.sum_congr rfl fun σ _ ↦ by
          rw [abs_mul, abs_of_nonneg (pertExtWeight_nonneg _ _ _ _ _ _ _)]
    _ ≤ ∑ σ : Fin (N + m) → Bool,
          pertExtWeight β_eff h (pertScale N) u q.1 q.2 σ * B q :=
        Finset.sum_le_sum fun σ _ ↦
          mul_le_mul_of_nonneg_left (hX σ) (pertExtWeight_nonneg _ _ _ _ _ _ _)
    _ = B q := by rw [← Finset.sum_mul, sum_pertExtWeight, one_mul]

end ExtendedPerturbedIBP

end PaperLib.ProbabilityTheory
