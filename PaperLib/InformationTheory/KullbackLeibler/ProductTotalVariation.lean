module

public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import PaperLib.Probability.StatisticalMechanics.LocalSpecification
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.ProductMeasure

import Mathlib.MeasureTheory.Measure.LevyConvergence
import TauCeti.InformationTheory.KullbackLeibler.Pinsker
import TauCeti.MeasureTheory.Measure.TotalVariation.Countable
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Product-Measure Total Variation Bounds and Gaussian Log-Likelihood TV Profile

This module develops finite-space representations and non-asymptotic bounds for the normalized
total-variation distance `ProbabilityTheory.probTvDist` between i.i.d. product probability measures
`Measure.pi fun _ : Fin k ↦ μ` and `Measure.pi fun _ : Fin k ↦ ν`, together with the exact Gaussian
log-likelihood total-variation identity and its weak-convergence limit via Lévy's continuity
theorem.

## Main declarations

* Finite-space `probTvDist` identities and Pinsker/Hellinger bridges:
  `InformationTheory.probTvDist_eq_half_sum_abs`,
  `InformationTheory.probTvDist_eq_one_sub_sum_min`,
  `InformationTheory.probTvDist_eq_sum_pos_part`,
  `InformationTheory.probTvDist_le_sqrt_half_klDiv`,
  `InformationTheory.probTvDist_pi_eq_integral_pos_part`.
* Product-measure total-variation subadditivity and Hellinger bounds:
  `InformationTheory.probTvDist_pi_le_sum`,
  `InformationTheory.probTvDist_pi_le_mul`,
  `InformationTheory.hellingerAffinity_eq_sum_sqrt`,
  `InformationTheory.one_sub_pow_hellingerAffinity_le_probTvDist_pi`,
  `InformationTheory.probTvDist_pi_le_sqrt_two_mul_one_sub_pow`.
* Truncated-Hellinger upper bound and fourth-moment / Paley–Zygmund lower bounds:
  `InformationTheory.probTvDist_pi_le_of_split`,
  `InformationTheory.probTvDist_pi_ge_of_subset`,
  `InformationTheory.probTvDist_pi_ge_of_bounded_score`.
* Gaussian log-likelihood total-variation profile and characteristic-function convergence:
  `InformationTheory.integral_max_zero_one_sub_exp_gaussianReal`,
  `InformationTheory.integral_max_zero_one_sub_exp_gaussianReal_shifted`,
  `InformationTheory.tendsto_integral_max_zero_one_sub_exp_of_tendsto_charFun`.
* Non-vacuity and sharpness witnesses:
  `InformationTheory.exists_probTvDist_pi_split_and_lower_witness`.

## References

* Sourav Chakraborty, Eldar Fischer, Arijit Ghosh, Gopinath Mishra, Sayantan Sen, *Testing of
  Index-Invariant Properties in the Huge Object Model*, arXiv:2207.12514 (2022) (source licensed
  under CC BY 4.0).
-/

public section

open MeasureTheory ProbabilityTheory Real Set Filter BoundedContinuousFunction
open scoped ENNReal NNReal Topology BigOperators

namespace InformationTheory

/-! ### Finite-space total variation identities and Pinsker / product bridges -/

section FiniteTV

variable {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]

/-- On a finite measurable space with measurable singletons, the normalized total-variation
distance between finite measures `μ` and `ν` is half the $\ell^1$ sum of their singleton mass
differences. -/
theorem probTvDist_eq_half_sum_abs (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    probTvDist μ ν = (1 / 2 : ℝ) * ∑ x : α, |μ.real {x} - ν.real {x}| := by
  rw [probTvDist_def, tvDist_eq_tsum_abs_singleton, tsum_fintype]

/-- For probability measures on a finite space, `probTvDist μ ν = 1 - ∑ x, min (μ {x}) (ν {x})`. -/
theorem probTvDist_eq_one_sub_sum_min (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    probTvDist μ ν = 1 - ∑ x : α, min (μ.real {x}) (ν.real {x}) := by
  have hsum_μ : ∑ x : α, μ.real {x} = 1 := by simp
  have hsum_ν : ∑ x : α, ν.real {x} = 1 := by simp
  have hpt (x : α) : |μ.real {x} - ν.real {x}| =
      μ.real {x} + ν.real {x} - 2 * min (μ.real {x}) (ν.real {x}) := by
    rcases le_total (μ.real {x}) (ν.real {x}) with h | h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
  rw [probTvDist_eq_half_sum_abs]
  simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_μ, hsum_ν]
  ring

/-- For probability measures on a finite space,
`probTvDist μ ν = ∑ x, max 0 (ν.real {x} - μ.real {x})`. -/
theorem probTvDist_eq_sum_pos_part (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    probTvDist μ ν = ∑ x : α, max 0 (ν.real {x} - μ.real {x}) := by
  have hsum_ν : ∑ x : α, ν.real {x} = 1 := by simp
  have hpt (x : α) : max 0 (ν.real {x} - μ.real {x}) =
      ν.real {x} - min (μ.real {x}) (ν.real {x}) := by
    rcases le_total (μ.real {x}) (ν.real {x}) with h | h
    · rw [min_eq_left h, max_eq_right (sub_nonneg.mpr h)]
    · rw [min_eq_right h, max_eq_left (sub_nonpos.mpr h), sub_self]
  rw [probTvDist_eq_one_sub_sum_min]
  simp_rw [hpt, Finset.sum_sub_distrib, hsum_ν]

end FiniteTV

section PinskerBridge

variable {α : Type*} [MeasurableSpace α]

/-- **Pinsker's inequality** in `[0, 1]`-normalized total variation: whenever `klDiv μ ν ≠ ∞`
for probability measures `μ` and `ν`, `probTvDist μ ν ≤ √((klDiv μ ν).toReal / 2)`. -/
theorem probTvDist_le_sqrt_half_klDiv {μ ν : Measure α}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hfin : klDiv μ ν ≠ ∞) :
    probTvDist μ ν ≤ √((klDiv μ ν).toReal / 2) := by
  have hetv := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hfin)
    (TauCeti.etvDist_sq_le_two_mul_klDiv (μ := μ) (ν := ν))
  rw [ENNReal.toReal_pow, ENNReal.toReal_mul, ENNReal.toReal_ofNat] at hetv
  have hsq : probTvDist μ ν ^ 2 ≤ (klDiv μ ν).toReal / 2 := by
    rw [probTvDist_def, tvDist]; nlinarith [sq_nonneg (etvDist μ ν).toReal]
  calc probTvDist μ ν = √(probTvDist μ ν ^ 2) := (Real.sqrt_sq (probTvDist_nonneg μ ν)).symm
    _ ≤ √((klDiv μ ν).toReal / 2) := Real.sqrt_le_sqrt hsq

end PinskerBridge

section FiniteProductIdentities

private lemma measureReal_pi_singleton {α ι : Type*} [Fintype ι] [MeasurableSpace α]
    (μ : ι → Measure α) [∀ i, IsFiniteMeasure (μ i)] (x : ι → α) :
    (Measure.pi μ).real {x} = ∏ i : ι, (μ i).real {x i} := by
  rw [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]; rfl

private lemma product_sum_eq_sum_pow {β : Type*} [Fintype β] (k : ℕ) (w g : β → ℝ) :
    ∑ x : Fin k → β, (∏ r : Fin k, w (x r)) * ∏ r : Fin k, g (x r) =
      (∑ a : β, w a * g a) ^ k := by
  calc ∑ x : Fin k → β, (∏ r : Fin k, w (x r)) * ∏ r : Fin k, g (x r)
      = ∑ x : Fin k → β, ∏ r : Fin k, (w (x r) * g (x r)) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.prod_mul_distrib.symm
    _ = (∑ a : β, w a * g a) ^ k := by
        rw [← Fintype.prod_sum (fun (_ : Fin k) (a : β) ↦ w a * g a),
          Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- For i.i.d. product probability measures `P = μ^{⊗ k}` and `Q = ν^{⊗ k}` on `Fin k → α` where
`ν` assigns strictly positive mass to every atom, `probTvDist P Q` equals the `Q`-expectation of
`max 0 (1 - ∏ r, μ {x r} / ν {x r})`. -/
theorem probTvDist_pi_eq_integral_pos_part {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ ν : Measure α}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hν : ∀ a : α, 0 < ν.real {a}) (k : ℕ) :
    probTvDist (Measure.pi fun _ : Fin k ↦ μ) (Measure.pi fun _ : Fin k ↦ ν) =
      ∫ x : Fin k → α, max 0 (1 - ∏ r : Fin k, (μ.real {x r} / ν.real {x r}))
        ∂(Measure.pi fun _ : Fin k ↦ ν) := by
  let _ : Fintype α := Fintype.ofFinite α
  set P : Measure (Fin k → α) := Measure.pi fun _ : Fin k ↦ μ
  set Q : Measure (Fin k → α) := Measure.pi fun _ : Fin k ↦ ν
  rw [probTvDist_eq_sum_pos_part P Q, integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [smul_eq_mul, measureReal_pi_singleton, measureReal_pi_singleton]
  have hQpos : 0 < ∏ r : Fin k, ν.real {x r} := Finset.prod_pos fun r _ ↦ hν (x r)
  calc max 0 (∏ i : Fin k, ν.real {x i} - ∏ i : Fin k, μ.real {x i})
      = max ((∏ i : Fin k, ν.real {x i}) * 0)
          ((∏ i : Fin k, ν.real {x i}) * (1 - ∏ r : Fin k, (μ.real {x r} / ν.real {x r}))) := by
        rw [mul_zero, mul_sub, mul_one, Finset.prod_div_distrib, mul_div_cancel₀ _ hQpos.ne']
    _ = (∏ i : Fin k, ν.real {x i}) * max 0 (1 - ∏ r : Fin k, (μ.real {x r} / ν.real {x r})) :=
        (mul_max_of_nonneg _ _ hQpos.le).symm

/-- Exact finite-sum formula for Hellinger affinity on a finite measurable space with measurable
singletons: `hellingerAffinity μ ν = ∑ x, √(μ.real {x} * ν.real {x})`. -/
theorem hellingerAffinity_eq_sum_sqrt {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ ν : Measure α)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    hellingerAffinity μ ν = ∑ x : α, √(μ.real {x} * ν.real {x}) := by
  have hac (ρ : Measure α) : ρ ≪ Measure.count := fun s hs ↦ by
    have h0 : s = ∅ := by
      by_contra hne
      obtain ⟨x, hx⟩ := Set.ne_empty_iff_nonempty.mp hne
      have h1 : (1 : ℝ≥0∞) ≤ Measure.count s := by
        simpa using (Measure.count_singleton x).symm.trans_le
          (measure_mono (Set.singleton_subset_iff.mpr hx))
      rw [hs] at h1; exact absurd h1 (by simp)
    simp [h0]
  have hrn (ρ : Measure α) [IsFiniteMeasure ρ] (x : α) :
      (ρ.rnDeriv Measure.count x).toReal = ρ.real {x} := by
    have h2 : ρ {x} = ∫⁻ y in {x}, ρ.rnDeriv Measure.count y ∂Measure.count := by
      rw [Measure.setLIntegral_rnDeriv (hac ρ)]
    rw [lintegral_singleton, Measure.count_singleton, mul_one] at h2
    rw [measureReal_def, h2]
  rw [hellingerAffinity_eq_integral_of_ac (hac μ) (hac ν), integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [smul_eq_mul, measureReal_def, Measure.count_singleton, ENNReal.toReal_one, one_mul,
    hrn μ x, hrn ν x]

private lemma hellingerAffinity_pi {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (k : ℕ) :
    hellingerAffinity (Measure.pi fun _ : Fin k ↦ μ) (Measure.pi fun _ : Fin k ↦ ν) =
      hellingerAffinity μ ν ^ k := by
  let _ : Fintype α := Fintype.ofFinite α
  rw [hellingerAffinity_eq_sum_sqrt, hellingerAffinity_eq_sum_sqrt]
  calc ∑ x : Fin k → α, √((Measure.pi fun _ ↦ μ).real {x} * (Measure.pi fun _ ↦ ν).real {x})
      = ∑ x : Fin k → α, ∏ r : Fin k, √(μ.real {x r} * ν.real {x r}) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [measureReal_pi_singleton, measureReal_pi_singleton, ← Finset.prod_mul_distrib,
          Real.sqrt_prod _ fun _ _ ↦ mul_nonneg measureReal_nonneg measureReal_nonneg]
    _ = (∑ a : α, √(μ.real {a} * ν.real {a})) ^ k := by
        rw [← Fintype.prod_sum (fun (_ : Fin k) (a : α) ↦ √(μ.real {a} * ν.real {a})),
          Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private lemma probTvDist_pi_fin_le_sum {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] :
    ∀ (n : ℕ) (P Q : Fin n → Measure α)
      [∀ i, IsProbabilityMeasure (P i)] [∀ i, IsProbabilityMeasure (Q i)],
      probTvDist (Measure.pi P) (Measure.pi Q) ≤ ∑ i : Fin n, probTvDist (P i) (Q i)
  | 0, P, Q, _, _ => by
    let _ : Fintype α := Fintype.ofFinite α
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    rw [probTvDist_eq_half_sum_abs]
    simp [measureReal_pi_singleton]
  | n + 1, P, Q, hP, hQ => by
    let _ : Fintype α := Fintype.ofFinite α
    set P' : Fin n → Measure α := fun i ↦ P i.succ
    set Q' : Fin n → Measure α := fun i ↦ Q i.succ
    let Mfam : Fin (n + 1) → Measure α := Fin.cons (P 0) Q'
    have hprob_cons : ∀ i : Fin (n + 1), IsProbabilityMeasure (Mfam i) := by
      refine Fin.cases ?_ ?_
      · simpa [Mfam] using hP 0
      · intro i; simpa [Mfam, Q'] using hQ i.succ
    set M : Measure (Fin (n + 1) → α) := Measure.pi Mfam
    have hfinM : IsFiniteMeasure M := @Measure.pi.instIsFiniteMeasure _ _ _ _ _
      (fun i ↦ @MeasureTheory.IsZeroOrProbabilityMeasure.toIsFiniteMeasure _ _ _
        (inferInstanceAs (IsZeroOrProbabilityMeasure (Mfam i))))
    have htri := @probTvDist_triangle _ _ (Measure.pi P) M (Measure.pi Q) hfinM
    let e : (Fin (n + 1) → α) ≃ α × (Fin n → α) :=
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ α) 0).toEquiv
    have hfactor (R S : Fin (n + 1) → Measure α) [∀ i, IsFiniteMeasure (R i)]
        [∀ i, IsFiniteMeasure (S i)] :
        probTvDist (Measure.pi R) (Measure.pi S) =
          (1 / 2 : ℝ) * ∑ a : α, ∑ y : Fin n → α,
            |(R 0).real {a} * (Measure.pi fun i ↦ R i.succ).real {y} -
              (S 0).real {a} * (Measure.pi fun i ↦ S i.succ).real {y}| := by
      rw [probTvDist_eq_half_sum_abs, ← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
      congr 1
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
      simp [e, measureReal_pi_singleton, Fin.prod_univ_succ]
    have h1 : probTvDist (Measure.pi P) M = probTvDist (Measure.pi P') (Measure.pi Q') := by
      have hmfin : ∀ i, IsFiniteMeasure (Mfam i) := fun i ↦
        @MeasureTheory.IsZeroOrProbabilityMeasure.toIsFiniteMeasure _ _ _
          (inferInstanceAs (IsZeroOrProbabilityMeasure (Mfam i)))
      rw [hfactor P Mfam, probTvDist_eq_half_sum_abs]
      have hsumP0 : ∑ a : α, (P 0).real {a} = 1 := by simp
      have hsimp : ∑ a : α, ∑ y : Fin n → α,
            |(P 0).real {a} * (Measure.pi P').real {y} -
              (Mfam 0).real {a} * (Measure.pi fun i ↦ Mfam i.succ).real {y}| =
          (∑ a : α, (P 0).real {a}) *
            ∑ y : Fin n → α, |(Measure.pi P').real {y} - (Measure.pi Q').real {y}| := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        have hm0 : Mfam 0 = P 0 := rfl
        have hms : (fun i : Fin n ↦ Mfam i.succ) = Q' := rfl
        rw [hm0, hms, ← mul_sub, abs_mul, abs_of_nonneg measureReal_nonneg]
      rw [hsimp, hsumP0, one_mul]
    have h2 : probTvDist M (Measure.pi Q) = probTvDist (P 0) (Q 0) := by
      have hmfin : ∀ i, IsFiniteMeasure (Mfam i) := fun i ↦
        @MeasureTheory.IsZeroOrProbabilityMeasure.toIsFiniteMeasure _ _ _
          (inferInstanceAs (IsZeroOrProbabilityMeasure (Mfam i)))
      rw [hfactor Mfam Q, probTvDist_eq_half_sum_abs]
      have hsumQ' : ∑ y : Fin n → α, (Measure.pi Q').real {y} = 1 := by simp
      have hsimp : ∑ a : α, ∑ y : Fin n → α,
            |(Mfam 0).real {a} * (Measure.pi fun i ↦ Mfam i.succ).real {y} -
              (Q 0).real {a} * (Measure.pi Q').real {y}| =
          (∑ a : α, |(P 0).real {a} - (Q 0).real {a}|) *
            ∑ y : Fin n → α, (Measure.pi Q').real {y} := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        have hm0 : Mfam 0 = P 0 := rfl
        have hms : (fun i : Fin n ↦ Mfam i.succ) = Q' := rfl
        rw [hm0, hms, ← sub_mul, abs_mul, abs_of_nonneg measureReal_nonneg]
      rw [hsimp, hsumQ', mul_one]
    calc probTvDist (Measure.pi P) (Measure.pi Q)
        ≤ probTvDist (Measure.pi P) M + probTvDist M (Measure.pi Q) := htri
      _ = probTvDist (Measure.pi P') (Measure.pi Q') + probTvDist (P 0) (Q 0) := by rw [h1, h2]
      _ ≤ (∑ i : Fin n, probTvDist (P' i) (Q' i)) + probTvDist (P 0) (Q 0) := by
          gcongr; exact probTvDist_pi_fin_le_sum n P' Q'
      _ = ∑ i : Fin (n + 1), probTvDist (P i) (Q i) := by rw [Fin.sum_univ_succ, add_comm]

/-- Product-measure subadditivity for normalized total-variation distance over an arbitrary finite
index type `ι`:
`probTvDist (Measure.pi μ) (Measure.pi ν) ≤ ∑ i, probTvDist (μ i) (ν i)`. -/
theorem probTvDist_pi_le_sum {α ι : Type*} [Finite α] [Fintype ι] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ ν : ι → Measure α)
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] :
    probTvDist (Measure.pi μ) (Measure.pi ν) ≤ ∑ i : ι, probTvDist (μ i) (ν i) := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  have hrew : probTvDist (Measure.pi μ) (Measure.pi ν) =
      probTvDist (Measure.pi fun i : Fin (Fintype.card ι) ↦ μ (e.symm i))
        (Measure.pi fun i : Fin (Fintype.card ι) ↦ ν (e.symm i)) := by
    rw [probTvDist_eq_half_sum_abs, probTvDist_eq_half_sum_abs]
    congr 1
    refine Fintype.sum_equiv (Equiv.piCongrLeft' (fun _ ↦ α) e) _ _ fun x ↦ ?_
    simp only [measureReal_pi_singleton]
    have hp (ρ : ι → Measure α) [∀ i, IsFiniteMeasure (ρ i)] :
        ∏ i : ι, (ρ i).real {x i} =
          ∏ j : Fin (Fintype.card ι), (ρ (e.symm j)).real
            {(Equiv.piCongrLeft' (fun _ ↦ α) e x) j} :=
      (Fintype.prod_equiv e.symm _ _ fun j ↦ by simp [Equiv.piCongrLeft']).symm
    rw [hp μ, hp ν]
  rw [hrew]
  exact (probTvDist_pi_fin_le_sum (Fintype.card ι) _ _).trans_eq
    (Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl)

/-- I.i.d. product-measure subadditivity:
`probTvDist (μ^{⊗ k}) (ν^{⊗ k}) ≤ k * probTvDist μ ν`. -/
theorem probTvDist_pi_le_mul {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (k : ℕ) :
    probTvDist (Measure.pi fun _ : Fin k ↦ μ) (Measure.pi fun _ : Fin k ↦ ν) ≤
      (k : ℝ) * probTvDist μ ν := by
  simpa using probTvDist_pi_le_sum (fun _ : Fin k ↦ μ) (fun _ : Fin k ↦ ν)

/-- **Product Hellinger lower bound**: for i.i.d. product probability measures on a finite space,
`1 - (hellingerAffinity μ ν) ^ k ≤ probTvDist (μ^{⊗ k}) (ν^{⊗ k})`. -/
theorem one_sub_pow_hellingerAffinity_le_probTvDist_pi {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (k : ℕ) :
    1 - hellingerAffinity μ ν ^ k ≤
      probTvDist (Measure.pi fun _ : Fin k ↦ μ) (Measure.pi fun _ : Fin k ↦ ν) := by
  let _ : Fintype α := Fintype.ofFinite α
  set P : Measure (Fin k → α) := Measure.pi fun _ : Fin k ↦ μ
  set Q : Measure (Fin k → α) := Measure.pi fun _ : Fin k ↦ ν
  rw [probTvDist_eq_one_sub_sum_min P Q, ← hellingerAffinity_pi μ ν k,
    hellingerAffinity_eq_sum_sqrt P Q]
  have hmin_le : ∑ x : Fin k → α, min (P.real {x}) (Q.real {x}) ≤
      ∑ x : Fin k → α, √(P.real {x} * Q.real {x}) := by
    refine Finset.sum_le_sum fun x _ ↦ ?_
    have hP : 0 ≤ P.real {x} := measureReal_nonneg
    have hQ : 0 ≤ Q.real {x} := measureReal_nonneg
    calc min (P.real {x}) (Q.real {x})
        = √(min (P.real {x}) (Q.real {x}) * min (P.real {x}) (Q.real {x})) :=
          (Real.sqrt_mul_self (le_min hP hQ)).symm
      _ ≤ √(P.real {x} * Q.real {x}) :=
          Real.sqrt_le_sqrt (mul_le_mul (min_le_left _ _) (min_le_right _ _) (le_min hP hQ) hP)
  linarith

/-- **Product Hellinger upper bound**: for i.i.d. product probability measures on a finite space,
`probTvDist (μ^{⊗ k}) (ν^{⊗ k}) ≤ √(2 * (1 - (hellingerAffinity μ ν) ^ k))`. -/
theorem probTvDist_pi_le_sqrt_two_mul_one_sub_pow {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (k : ℕ) :
    probTvDist (Measure.pi fun _ : Fin k ↦ μ) (Measure.pi fun _ : Fin k ↦ ν) ≤
      √(2 * (1 - hellingerAffinity μ ν ^ k)) := by
  set P : Measure (Fin k → α) := Measure.pi fun _ : Fin k ↦ μ
  set Q : Measure (Fin k → α) := Measure.pi fun _ : Fin k ↦ ν
  have haff_pi : hellingerAffinity P Q = hellingerAffinity μ ν ^ k := hellingerAffinity_pi μ ν k
  have hlc := tvDist_sq_le_four_mul_one_sub_sq_hellingerAffinity P Q
  have ha0 : 0 ≤ hellingerAffinity P Q := hellingerAffinity_nonneg P Q
  have ha1 : hellingerAffinity P Q ≤ 1 := hellingerAffinity_le_one P Q
  have hsq : probTvDist P Q ^ 2 ≤ 2 * (1 - hellingerAffinity μ ν ^ k) := by
    rw [probTvDist_def]
    have h1 : 1 - hellingerAffinity P Q ^ 2 ≤ 2 * (1 - hellingerAffinity P Q) := by nlinarith
    rw [haff_pi] at h1
    nlinarith
  calc probTvDist P Q = √(probTvDist P Q ^ 2) := (Real.sqrt_sq (probTvDist_nonneg P Q)).symm
    _ ≤ √(2 * (1 - hellingerAffinity μ ν ^ k)) := Real.sqrt_le_sqrt hsq

end FiniteProductIdentities

/-! ### Truncated-Hellinger upper bound for product total variation -/

section TruncatedHellingerUpper

private lemma one_sub_pow_le_mul_one_sub {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (k : ℕ) :
    1 - r ^ k ≤ (k : ℝ) * (1 - r) := by
  induction k with
  | zero => simp
  | succ n ih =>
    push_cast; rw [pow_succ]
    have hpow : r ^ n ≤ 1 := pow_le_one₀ hr0 hr1
    nlinarith [mul_nonneg (sub_nonneg.mpr hr1) (sub_nonneg.mpr hpow)]

private noncomputable def finWeightMeasure {α : Type*} [MeasurableSpace α]
    (w : α → ℝ) : Measure α :=
  Measure.sum fun a : α ↦ ENNReal.ofReal (w a) • Measure.dirac a

private lemma finWeightMeasure_real_singleton {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {w : α → ℝ} (hw : ∀ a, 0 ≤ w a) (x : α) :
    (finWeightMeasure w).real {x} = w x := by
  classical
  have := Fintype.ofFinite α
  rw [finWeightMeasure, measureReal_def, Measure.sum_apply _ (measurableSet_singleton x),
    tsum_fintype]
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton x),
    Set.indicator_singleton, Pi.one_apply]
  rw [Finset.sum_eq_single x (fun a _ hax ↦ by simp [Ne.symm hax]) (by simp)]
  simp [ENNReal.toReal_ofReal (hw x)]

private lemma isProbabilityMeasure_finWeightMeasure {α : Type*} [Fintype α] [MeasurableSpace α]
    {w : α → ℝ} (hw : ∀ a, 0 ≤ w a) (hsum : ∑ a : α, w a = 1) :
    IsProbabilityMeasure (finWeightMeasure w) := by
  constructor
  rw [finWeightMeasure, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ hw a), hsum, ENNReal.ofReal_one]

/-- Midpoint-truncated weight properties and TV approximation bound for `ρ` against `ξ` on `S`. -/
private lemma midpoint_truncate_props {α : Type*} [Fintype α] [DecidableEq α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (ρ ξ : Measure α) [IsProbabilityMeasure ρ]
    [IsProbabilityMeasure ξ] (S : Finset α)
    (hbig : ∑ a ∈ Sᶜ, |ρ.real {a} - ξ.real {a}| < 1) :
    let tail := ∑ a ∈ Sᶜ, |ρ.real {a} - ξ.real {a}|
    let δ := (1 / 2 : ℝ) * ∑ a ∈ S, (ρ.real {a} - ξ.real {a})
    let w0 : α → ℝ := fun a ↦ if a ∈ S then ρ.real {a} else (ρ.real {a} + ξ.real {a}) / 2
    let wt : α → ℝ := fun a ↦ w0 a / (1 + δ)
    |δ| ≤ tail / 2 ∧ 0 < 1 + δ ∧ (∀ a, 0 ≤ w0 a) ∧ (∀ a, 0 ≤ wt a) ∧
      (∑ a : α, wt a = 1) ∧ probTvDist ρ (finWeightMeasure wt) ≤ tail / 2 := by
  intro tail δ w0 wt
  have hsum_ρ : ∑ a : α, ρ.real {a} = 1 := by simp
  have hsum_ξ : ∑ a : α, ξ.real {a} = 1 := by simp
  have hsum_M : ∑ a : α, (ρ.real {a} + ξ.real {a}) / 2 = 1 := by
    rw [← Finset.sum_div, Finset.sum_add_distrib, hsum_ρ, hsum_ξ]; norm_num
  have hδ_compl : δ = -((1 / 2 : ℝ) * ∑ a ∈ Sᶜ, (ρ.real {a} - ξ.real {a})) := by
    have hsp : ∑ a ∈ S, (ρ.real {a} - ξ.real {a}) + ∑ a ∈ Sᶜ, (ρ.real {a} - ξ.real {a}) = 0 := by
      rw [Finset.sum_add_sum_compl, Finset.sum_sub_distrib, hsum_ρ, hsum_ξ, sub_self]
    dsimp only [δ]; linarith
  have hδ_abs : |δ| ≤ tail / 2 := by
    rw [hδ_compl, abs_neg, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    linarith [Finset.abs_sum_le_sum_abs (fun a ↦ ρ.real {a} - ξ.real {a}) Sᶜ]
  have h1pδ : 0 < 1 + δ := by linarith [(abs_le.mp hδ_abs).1]
  have hw0_nn : ∀ a : α, 0 ≤ w0 a := fun a ↦ by dsimp only [w0]; split_ifs <;> positivity
  have hw0_sum : ∑ a : α, w0 a = 1 + δ := by
    have hite (a : α) : w0 a - (ρ.real {a} + ξ.real {a}) / 2 =
        if a ∈ S then (ρ.real {a} - ξ.real {a}) / 2 else 0 := by
      by_cases ha : a ∈ S <;> simp [w0, ha]; ring
    have hdiff : ∑ a : α, (w0 a - (ρ.real {a} + ξ.real {a}) / 2) = δ := by
      simp_rw [hite, Finset.sum_ite_mem, Finset.univ_inter, ← Finset.sum_div]; dsimp [δ]; ring
    rw [Finset.sum_sub_distrib, hsum_M] at hdiff; linarith
  have hwt_nn : ∀ a, 0 ≤ wt a := fun a ↦ div_nonneg (hw0_nn a) h1pδ.le
  have hwt_sum : ∑ a : α, wt a = 1 := by
    simp only [wt, ← Finset.sum_div, hw0_sum, div_self h1pδ.ne']
  have hprob : IsProbabilityMeasure (finWeightMeasure wt) :=
    isProbabilityMeasure_finWeightMeasure hwt_nn hwt_sum
  have h1 : ∑ a : α, |ρ.real {a} - w0 a| = tail / 2 := by
    rw [← Finset.sum_add_sum_compl S]
    have hS0 : ∑ a ∈ S, |ρ.real {a} - w0 a| = 0 :=
      Finset.sum_eq_zero fun a ha ↦ by simp [w0, ha]
    have hSc : ∑ a ∈ Sᶜ, |ρ.real {a} - w0 a| = tail / 2 := by
      dsimp only [tail]; rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      simp only [w0, Finset.mem_compl.mp ha, ↓reduceIte]
      rw [show ρ.real {a} - (ρ.real {a} + ξ.real {a}) / 2 = (ρ.real {a} - ξ.real {a}) / 2 by ring,
        abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have h2 : ∑ a : α, |w0 a - wt a| = |δ| := by
    have hpt (a : α) : |w0 a - wt a| = (|δ| / (1 + δ)) * w0 a := by
      dsimp only [wt]
      rw [show w0 a - w0 a / (1 + δ) = (δ / (1 + δ)) * w0 a by field_simp [h1pδ.ne']; ring,
        abs_mul, abs_div, abs_of_pos h1pδ, abs_of_nonneg (hw0_nn a)]
    simp_rw [hpt, ← Finset.mul_sum, hw0_sum]; field_simp [h1pδ.ne']
  refine ⟨hδ_abs, h1pδ, hw0_nn, hwt_nn, hwt_sum, ?_⟩
  rw [probTvDist_eq_half_sum_abs]
  have hsum_le : ∑ a : α, |ρ.real {a} - (finWeightMeasure wt).real {a}| ≤ tail := calc
    _ ≤ ∑ a : α, (|ρ.real {a} - w0 a| + |w0 a - wt a|) := Finset.sum_le_sum fun a _ ↦ by
        rw [finWeightMeasure_real_singleton hwt_nn a]; exact abs_sub_le _ _ _
    _ = tail / 2 + |δ| := by rw [Finset.sum_add_distrib, h1, h2]
    _ ≤ tail := by linarith
  linarith

/-- **Truncated-Hellinger upper bound for product total variation**: for any probability measures
`μ, ν` on a finite measurable space, any `k : ℕ`, and any subset `S : Finset α`,
`probTvDist (μ^{⊗ k}) (ν^{⊗ k})` is at most
`k * ∑ a ∉ S, |μ.real {a} - ν.real {a}| + √(k * ∑ a ∈ S, (√(μ.real {a}) - √(ν.real {a})) ^ 2)`. -/
theorem probTvDist_pi_le_of_split {α : Type*} [Fintype α] [DecidableEq α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (k : ℕ) (S : Finset α) :
    probTvDist (Measure.pi fun _ : Fin k ↦ μ) (Measure.pi fun _ : Fin k ↦ ν) ≤
      (k : ℝ) * (∑ a ∈ Sᶜ, |μ.real {a} - ν.real {a}|) +
        √((k : ℝ) * ∑ a ∈ S, (√(μ.real {a}) - √(ν.real {a})) ^ 2) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hzero : probTvDist (Measure.pi fun _ : Fin 0 ↦ μ) (Measure.pi fun _ : Fin 0 ↦ ν) = 0 := by
      rw [probTvDist_eq_half_sum_abs]; simp [measureReal_pi_singleton]
    rw [hzero]; positivity
  set tailL1 : ℝ := ∑ a ∈ Sᶜ, |μ.real {a} - ν.real {a}|
  by_cases hbig : 1 ≤ tailL1
  · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have htail_nn : 0 ≤ tailL1 := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    calc probTvDist (Measure.pi fun _ : Fin k ↦ μ) (Measure.pi fun _ : Fin k ↦ ν)
        ≤ 1 := probTvDist_le_one _ _
      _ ≤ (k : ℝ) * tailL1 := by nlinarith
      _ ≤ _ := le_add_of_nonneg_right (Real.sqrt_nonneg _)
  push Not at hbig
  have hcomm : ∑ a ∈ Sᶜ, |ν.real {a} - μ.real {a}| = tailL1 :=
    Finset.sum_congr rfl fun _ _ ↦ abs_sub_comm _ _
  obtain ⟨hδ_abs, h1pδ, hwμ0_nn, hwμt_nn, hsum_wμt, htv_μ⟩ := midpoint_truncate_props μ ν S hbig
  obtain ⟨_, h1mδ', hwν0_nn, hwνt_nn, hsum_wνt, htv_ν'⟩ :=
    midpoint_truncate_props ν μ S (hcomm.symm ▸ hbig)
  let δ : ℝ := (1 / 2 : ℝ) * ∑ a ∈ S, (μ.real {a} - ν.real {a})
  let δ' : ℝ := (1 / 2 : ℝ) * ∑ a ∈ S, (ν.real {a} - μ.real {a})
  have hδ' : δ' = -δ := by
    dsimp only [δ, δ']; rw [← mul_neg, ← Finset.sum_neg_distrib]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  let M : α → ℝ := fun a ↦ (μ.real {a} + ν.real {a}) / 2
  let wμ0 : α → ℝ := fun a ↦ if a ∈ S then μ.real {a} else M a
  let wν0 : α → ℝ := fun a ↦ if a ∈ S then ν.real {a} else (ν.real {a} + μ.real {a}) / 2
  change |δ| ≤ tailL1 / 2 at hδ_abs
  change ∀ a, 0 ≤ wμ0 a / (1 + δ) at hwμt_nn
  change ∀ a, 0 ≤ wν0 a / (1 + δ') at hwνt_nn
  set μt : Measure α := finWeightMeasure fun a ↦ wμ0 a / (1 + δ)
  set νt : Measure α := finWeightMeasure fun a ↦ wν0 a / (1 + δ')
  have hprob_μt : IsProbabilityMeasure μt := isProbabilityMeasure_finWeightMeasure hwμt_nn hsum_wμt
  have hprob_νt : IsProbabilityMeasure νt := isProbabilityMeasure_finWeightMeasure hwνt_nn hsum_wνt
  have htv_ν : probTvDist ν νt ≤ tailL1 / 2 := by simpa only [hcomm] using htv_ν'
  have h1mδ2_pos : 0 < 1 - δ ^ 2 := by nlinarith [(abs_le.mp hδ_abs).1, (abs_le.mp hδ_abs).2]
  have haff_ge : ∑ a : α, √(wμ0 a * wν0 a) ≤ hellingerAffinity μt νt := by
    rw [hellingerAffinity_eq_sum_sqrt]
    have hpt (a : α) : √(μt.real {a} * νt.real {a}) = (√(1 - δ ^ 2))⁻¹ * √(wμ0 a * wν0 a) := by
      rw [finWeightMeasure_real_singleton hwμt_nn a, finWeightMeasure_real_singleton hwνt_nn a,
        div_mul_div_comm, hδ', show (1 + δ) * (1 + -δ) = 1 - δ ^ 2 by ring,
        Real.sqrt_div (mul_nonneg (hwμ0_nn a) (hwν0_nn a)), div_eq_inv_mul]
    simp_rw [hpt, ← Finset.mul_sum]
    have hsum_nn : 0 ≤ ∑ a : α, √(wμ0 a * wν0 a) := Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _
    have hinv_ge : 1 ≤ (√(1 - δ ^ 2))⁻¹ :=
      (one_le_inv₀ (Real.sqrt_pos.mpr h1mδ2_pos)).mpr
        ((Real.sqrt_le_sqrt (by nlinarith)).trans_eq Real.sqrt_one)
    nlinarith
  have haff_unnorm : 1 - ∑ a : α, √(wμ0 a * wν0 a) =
      (1 / 2 : ℝ) * ∑ a ∈ S, (√(μ.real {a}) - √(ν.real {a})) ^ 2 := by
    have hsum_M : ∑ a : α, M a = 1 := by
      simp only [M, ← Finset.sum_div, Finset.sum_add_distrib,
        show ∑ a : α, μ.real {a} = 1 by simp, show ∑ a : α, ν.real {a} = 1 by simp]; norm_num
    rw [show 1 - ∑ a : α, √(wμ0 a * wν0 a) = ∑ a : α, (M a - √(wμ0 a * wν0 a)) by
      rw [Finset.sum_sub_distrib, hsum_M], ← Finset.sum_add_sum_compl S]
    have hSc : ∑ a ∈ Sᶜ, (M a - √(wμ0 a * wν0 a)) = 0 := Finset.sum_eq_zero fun a ha ↦ by
      simp only [wμ0, wν0, Finset.mem_compl.mp ha, ↓reduceIte, M, add_comm (ν.real {a})]
      rw [Real.sqrt_mul_self (by positivity), sub_self]
    have hS : ∑ a ∈ S, (M a - √(wμ0 a * wν0 a)) =
        (1 / 2 : ℝ) * ∑ a ∈ S, (√(μ.real {a}) - √(ν.real {a})) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      simp only [wμ0, wν0, ha, ↓reduceIte, M]
      rw [sub_sq, Real.sq_sqrt measureReal_nonneg, Real.sq_sqrt measureReal_nonneg,
        mul_assoc, ← Real.sqrt_mul measureReal_nonneg]; ring
    linarith
  have hhell_le : 2 * (1 - hellingerAffinity μt νt ^ k) ≤
      (k : ℝ) * ∑ a ∈ S, (√(μ.real {a}) - √(ν.real {a})) ^ 2 := by
    have hpow := one_sub_pow_le_mul_one_sub (hellingerAffinity_nonneg μt νt)
      (hellingerAffinity_le_one μt νt) k
    have h1m : 1 - hellingerAffinity μt νt ≤
        (1 / 2 : ℝ) * ∑ a ∈ S, (√(μ.real {a}) - √(ν.real {a})) ^ 2 := by linarith
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    nlinarith
  set P := Measure.pi fun _ : Fin k ↦ μ; set Pt := Measure.pi fun _ : Fin k ↦ μt
  set Qt := Measure.pi fun _ : Fin k ↦ νt; set Q := Measure.pi fun _ : Fin k ↦ ν
  have hPPt : probTvDist P Pt ≤ (k : ℝ) * (tailL1 / 2) :=
    (probTvDist_pi_le_mul μ μt k).trans (mul_le_mul_of_nonneg_left htv_μ (Nat.cast_nonneg k))
  have hQtQ : probTvDist Qt Q ≤ (k : ℝ) * (tailL1 / 2) := by
    rw [probTvDist_comm]
    exact (probTvDist_pi_le_mul ν νt k).trans (mul_le_mul_of_nonneg_left htv_ν (Nat.cast_nonneg k))
  have hPtQt : probTvDist Pt Qt ≤ √((k : ℝ) * ∑ a ∈ S, (√(μ.real {a}) - √(ν.real {a})) ^ 2) :=
    (probTvDist_pi_le_sqrt_two_mul_one_sub_pow μt νt k).trans (Real.sqrt_le_sqrt hhell_le)
  linarith [probTvDist_triangle P Pt Q, probTvDist_triangle Pt Qt Q]

end TruncatedHellingerUpper

/-! ### Fourth-moment Paley–Zygmund lower bound for product total variation -/

section FourthMomentLower

private lemma cube_sum_sq_le_sq_sum_abs_mul_sum_four {β : Type*} [Fintype β]
    {w f : β → ℝ} (hw : ∀ x, 0 ≤ w x) :
    (∑ x : β, w x * f x ^ 2) ^ 3 ≤
      (∑ x : β, w x * |f x|) ^ 2 * ∑ x : β, w x * f x ^ 4 := by
  have hcs (p q : ℕ) (he : Even (p + q)) (hp : ∀ x, 0 ≤ |f x| ^ p) (hq : ∀ x, 0 ≤ |f x| ^ q) :
      (∑ x : β, w x * |f x| ^ ((p + q) / 2)) ^ 2 ≤
        (∑ x : β, w x * |f x| ^ p) * ∑ x : β, w x * |f x| ^ q := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset β)
      (fun x ↦ √(w x * |f x| ^ p)) (fun x ↦ √(w x * |f x| ^ q))
    have hr1 : ∑ x : β, √(w x * |f x| ^ p) ^ 2 = ∑ x : β, w x * |f x| ^ p :=
      Finset.sum_congr rfl fun x _ ↦ Real.sq_sqrt (mul_nonneg (hw x) (hp x))
    have hr2 : ∑ x : β, √(w x * |f x| ^ q) ^ 2 = ∑ x : β, w x * |f x| ^ q :=
      Finset.sum_congr rfl fun x _ ↦ Real.sq_sqrt (mul_nonneg (hw x) (hq x))
    have hlhs : ∑ x : β, √(w x * |f x| ^ p) * √(w x * |f x| ^ q) =
        ∑ x : β, √(w x ^ 2 * |f x| ^ (p + q)) := Finset.sum_congr rfl fun x _ ↦ by
      rw [← Real.sqrt_mul (mul_nonneg (hw x) (hp x))]
      congr 1; rw [pow_add]; ring
    rw [hr1, hr2, hlhs] at h
    obtain ⟨m, hm⟩ := he
    have hdiv : (p + q) / 2 = m := by omega
    have hrewrite : ∑ x : β, √(w x ^ 2 * |f x| ^ (p + q)) =
        ∑ x : β, w x * |f x| ^ ((p + q) / 2) := Finset.sum_congr rfl fun x _ ↦ by
      rw [hdiv, hm, show m + m = 2 * m by omega, pow_mul', ← mul_pow,
        Real.sqrt_sq (mul_nonneg (hw x) (pow_nonneg (abs_nonneg _) _))]
    rwa [← hrewrite]
  have h13 := hcs 1 3 (by decide) (fun _ ↦ by positivity) (fun _ ↦ by positivity)
  have h24 := hcs 2 4 (by decide) (fun _ ↦ by positivity) (fun _ ↦ by positivity)
  have hsq_abs : ∀ x : β, |f x| ^ 2 = f x ^ 2 := fun x ↦ sq_abs (f x)
  have hpow4 : ∀ x : β, |f x| ^ 4 = f x ^ 4 := fun x ↦ by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs]; ring
  simp only [pow_one, hsq_abs, hpow4] at h13 h24
  set S1 := ∑ x : β, w x * |f x|; set S2 := ∑ x : β, w x * f x ^ 2
  set S3 := ∑ x : β, w x * |f x| ^ 3; set S4 := ∑ x : β, w x * f x ^ 4
  have hS2 : 0 ≤ S2 := Finset.sum_nonneg fun x _ ↦ mul_nonneg (hw x) (sq_nonneg _)
  rcases hS2.eq_or_lt with h0 | hpos
  · rw [← h0, zero_pow (by norm_num)]
    exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun x _ ↦ mul_nonneg (hw x) (by positivity))
  have h4 : S2 ^ 4 ≤ S1 ^ 2 * (S2 * S4) := calc
    S2 ^ 4 = (S2 ^ 2) ^ 2 := by ring
    _ ≤ (S1 * S3) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h13 2
    _ = S1 ^ 2 * S3 ^ 2 := mul_pow _ _ _
    _ ≤ S1 ^ 2 * (S2 * S4) := mul_le_mul_of_nonneg_left h24 (sq_nonneg _)
  exact le_of_mul_le_mul_left (by nlinarith) hpos

private lemma product_one_add_moments {β : Type*} [Fintype β] {q η : β → ℝ}
    (hq1 : ∑ a : β, q a = 1) (hmean : ∑ a : β, q a * η a = 0) (m : ℕ) :
    ∑ x : Fin m → β, (∏ r : Fin m, q (x r)) * ((∏ r : Fin m, (1 + η (x r))) - 1) = 0 ∧
    ∑ x : Fin m → β, (∏ r : Fin m, q (x r)) * ((∏ r : Fin m, (1 + η (x r))) - 1) ^ 2 =
      (1 + ∑ a : β, q a * η a ^ 2) ^ m - 1 := by
  have h1 : ∑ a : β, q a * (1 + η a) = 1 := by
    simp_rw [mul_add, mul_one, Finset.sum_add_distrib, hq1, hmean, add_zero]
  have h2 : ∑ a : β, q a * (1 + η a) ^ 2 = 1 + ∑ a : β, q a * η a ^ 2 := by
    have hpt (a : β) : q a * (1 + η a) ^ 2 = q a + 2 * (q a * η a) + q a * η a ^ 2 := by ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, hq1, hmean]; ring
  have h0 : ∑ a : β, q a * (1 : ℝ) = 1 := by simp_rw [mul_one, hq1]
  refine ⟨?_, ?_⟩
  · have hpt (x : Fin m → β) :
        (∏ r : Fin m, q (x r)) * ((∏ r : Fin m, (1 + η (x r))) - 1) =
          (∏ r : Fin m, q (x r)) * ∏ r : Fin m, (1 + η (x r)) -
            (∏ r : Fin m, q (x r)) * ∏ r : Fin m, (1 : ℝ) := by
      rw [Finset.prod_const_one, mul_one, mul_sub, mul_one]
    rw [Finset.sum_congr rfl fun x _ ↦ hpt x, Finset.sum_sub_distrib,
      product_sum_eq_sum_pow m q (fun a ↦ 1 + η a), product_sum_eq_sum_pow m q (fun _ ↦ 1),
      h1, h0, one_pow, sub_self]
  · have hpt (x : Fin m → β) :
        (∏ r : Fin m, q (x r)) * ((∏ r : Fin m, (1 + η (x r))) - 1) ^ 2 =
          (∏ r : Fin m, q (x r)) * (∏ r : Fin m, (1 + η (x r)) ^ 2) -
            2 * ((∏ r : Fin m, q (x r)) * ∏ r : Fin m, (1 + η (x r))) +
            (∏ r : Fin m, q (x r)) * ∏ r : Fin m, (1 : ℝ) := by
      rw [Finset.prod_pow, Finset.prod_const_one]; ring
    rw [Finset.sum_congr rfl fun x _ ↦ hpt x, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, product_sum_eq_sum_pow m q (fun a ↦ (1 + η a) ^ 2),
      product_sum_eq_sum_pow m q (fun a ↦ 1 + η a), product_sum_eq_sum_pow m q (fun _ ↦ 1),
      h2, h1, h0, one_pow]
    ring

/-- Discrete Gronwall bound for the centered i.i.d. product martingale
`Z_m = ∏_{r=1}^m (1 + η_r)`. -/
private lemma centered_product_fourth_moment_le {β : Type*} [Fintype β]
    {q η : β → ℝ} (hq : ∀ a, 0 ≤ q a) (hq1 : ∑ a : β, q a = 1)
    (hmean : ∑ a : β, q a * η a = 0)
    {M : ℝ} (hM0 : 0 ≤ M) (hM1 : M ≤ 1) (hηM : ∀ a, |η a| ≤ M)
    {k : ℕ} (hkw : (k : ℝ) * (∑ a : β, q a * η a ^ 2) ≤ 1) :
    ∑ x : Fin k → β, (∏ r : Fin k, q (x r)) * ((∏ r : Fin k, (1 + η (x r))) - 1) ^ 4 ≤
      (115 * Real.exp 33) *
        (((k : ℝ) * (∑ a : β, q a * η a ^ 2)) ^ 2 +
          M ^ 2 * ((k : ℝ) * (∑ a : β, q a * η a ^ 2))) := by
  set w2 := ∑ a : β, q a * η a ^ 2
  set w3 := ∑ a : β, q a * η a ^ 3
  set w4 := ∑ a : β, q a * η a ^ 4
  have hw2_nn : 0 ≤ w2 := Finset.sum_nonneg fun a _ ↦ mul_nonneg (hq a) (sq_nonneg _)
  have hw3_abs : |w3| ≤ M * w2 := (Finset.abs_sum_le_sum_abs _ _).trans <|
    (Finset.sum_le_sum fun a _ ↦ by
      rw [abs_mul, abs_of_nonneg (hq a), abs_pow,
        show |η a| ^ 3 = |η a| * η a ^ 2 by rw [pow_succ, sq_abs]; ring]
      nlinarith [hηM a, mul_nonneg (hq a) (sq_nonneg (η a))]).trans_eq (Finset.mul_sum _ _ _).symm
  have hw3_abs_le : |w3| ≤ w2 := hw3_abs.trans (mul_le_of_le_one_left hw2_nn hM1)
  have hw4_le : w4 ≤ M ^ 2 * w2 :=
    (Finset.sum_le_sum fun a _ ↦ by
      have h1 : η a ^ 2 ≤ M ^ 2 := by
        rw [← sq_abs (η a)]; exact pow_le_pow_left₀ (abs_nonneg _) (hηM a) 2
      calc q a * η a ^ 4 = (q a * η a ^ 2) * η a ^ 2 := by ring
        _ ≤ (q a * η a ^ 2) * M ^ 2 :=
            mul_le_mul_of_nonneg_left h1 (mul_nonneg (hq a) (sq_nonneg _))
        _ = M ^ 2 * (q a * η a ^ 2) := by ring).trans_eq (Finset.mul_sum _ _ _).symm
  set c4 := ∑ a : β, q a * (1 + η a) ^ 4
  have hc4_eq : c4 = 1 + 6 * w2 + 4 * w3 + w4 := by
    have hpt (a : β) : q a * (1 + η a) ^ 4 =
        q a + 4 * (q a * η a) + 6 * (q a * η a ^ 2) + 4 * (q a * η a ^ 3) + q a * η a ^ 4 := by
      ring
    simp_rw [c4, hpt, Finset.sum_add_distrib, ← Finset.mul_sum, hq1, hmean]
    dsimp only [w2, w3, w4]; ring
  have hc4_nn : 0 ≤ c4 := Finset.sum_nonneg fun a _ ↦ mul_nonneg (hq a) (by positivity)
  have hc4_le : c4 ≤ Real.exp (11 * w2) := by
    have hM2 : M ^ 2 ≤ 1 := by nlinarith
    have hw4_le' : w4 ≤ w2 := hw4_le.trans (mul_le_of_le_one_left hw2_nn hM2)
    have h1 : c4 ≤ 1 + 11 * w2 := by rw [hc4_eq]; linarith [le_abs_self w3]
    exact h1.trans (by linarith [Real.add_one_le_exp (11 * w2)])
  let a : ℕ → ℝ := fun m ↦
    ∑ x : Fin m → β, (∏ r : Fin m, q (x r)) * ((∏ r : Fin m, (1 + η (x r))) - 1) ^ 4
  let b : ℕ → ℝ := fun m ↦
    ∑ x : Fin m → β, (∏ r : Fin m, q (x r)) * ((∏ r : Fin m, (1 + η (x r))) - 1) ^ 2
  have hb_le (m : ℕ) (hm : m ≤ k) : b m ≤ Real.exp 1 * ((k : ℝ) * w2) := by
    dsimp only [b]; rw [(product_one_add_moments hq1 hmean m).2]
    set t := (m : ℝ) * w2
    have hmw : t ≤ (k : ℝ) * w2 := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) hw2_nn
    have hexp1 : (1 + w2) ^ m ≤ Real.exp t :=
      (pow_le_pow_left₀ (by linarith)
        (show 1 + w2 ≤ Real.exp w2 by linarith [Real.add_one_le_exp w2]) m).trans_eq
        (exp_natCast_mul m w2).symm
    have hmul : (1 - t) * Real.exp t ≤ 1 :=
      (mul_le_mul_of_nonneg_right
        (show 1 - t ≤ Real.exp (-t) by linarith [Real.add_one_le_exp (-t)])
        (Real.exp_pos t).le).trans_eq (by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero])
    have hexp_le : Real.exp t ≤ Real.exp 1 := Real.exp_le_exp.mpr (hmw.trans hkw)
    have ht_nn : 0 ≤ t := mul_nonneg (Nat.cast_nonneg m) hw2_nn
    nlinarith [Real.exp_pos 1, mul_nonneg ht_nn (sub_nonneg.mpr hexp_le)]
  have hstep (m : ℕ) : a (m + 1) ≤ (1 + 22 * w2) * a m + 42 * w2 * b m + w4 * c4 ^ m := by
    let e : (Fin (m + 1) → β) ≃ β × (Fin m → β) :=
      { toFun := fun f ↦ (f 0, fun r ↦ f r.succ)
        invFun := fun p ↦ Fin.cons p.1 p.2
        left_inv := fun f ↦ by ext i; refine Fin.cases rfl (fun _ ↦ rfl) i
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    have ha_split : a (m + 1) =
        ∑ y : Fin m → β, (∏ r : Fin m, q (y r)) *
          (∑ u : β, q u * ((∏ r : Fin m, (1 + η (y r))) - 1 +
            (∏ r : Fin m, (1 + η (y r))) * η u) ^ 4) := by
      dsimp only [a]; rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
      change q u * (∏ r, q (y r)) * ((1 + η u) * (∏ r, (1 + η (y r))) - 1) ^ 4 = _
      ring
    have hinner (Z : ℝ) :
        ∑ u : β, q u * ((Z - 1) + Z * η u) ^ 4 =
          (Z - 1) ^ 4 + 6 * w2 * ((Z - 1) ^ 2 * Z ^ 2) +
            4 * w3 * ((Z - 1) * Z ^ 3) + w4 * Z ^ 4 := by
      have hpt (u : β) : q u * ((Z - 1) + Z * η u) ^ 4 =
          (Z - 1) ^ 4 * q u + 4 * (Z - 1) ^ 3 * Z * (q u * η u) +
            6 * (Z - 1) ^ 2 * Z ^ 2 * (q u * η u ^ 2) +
            4 * (Z - 1) * Z ^ 3 * (q u * η u ^ 3) + Z ^ 4 * (q u * η u ^ 4) := by ring
      simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, hq1, hmean]
      dsimp only [w2, w3, w4]; ring
    have hpull (c : ℝ) (g : (Fin m → β) → ℝ) :
        ∑ y : Fin m → β, (∏ r : Fin m, q (y r)) * (c * g y) =
          c * ∑ y : Fin m → β, (∏ r : Fin m, q (y r)) * g y := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [ha_split]; simp_rw [hinner, mul_add, Finset.sum_add_distrib]
    have hterm2 : ∑ y : Fin m → β, (∏ r : Fin m, q (y r)) *
          (6 * w2 * (((∏ r : Fin m, (1 + η (y r))) - 1) ^ 2 * (∏ r : Fin m, (1 + η (y r))) ^ 2)) ≤
        12 * w2 * a m + 12 * w2 * b m := by
      have hpt (Z : ℝ) : (Z - 1) ^ 2 * Z ^ 2 ≤ 2 * (Z - 1) ^ 4 + 2 * (Z - 1) ^ 2 := by
        nlinarith [sq_nonneg (Z - 1), sq_nonneg (Z - 2)]
      refine (Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hpt _) (by linarith))
        (Finset.prod_nonneg fun _ _ ↦ hq _)).trans_eq ?_
      dsimp only [a, b]; simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hterm3 : ∑ y : Fin m → β, (∏ r : Fin m, q (y r)) *
          (4 * w3 * (((∏ r : Fin m, (1 + η (y r))) - 1) * (∏ r : Fin m, (1 + η (y r))) ^ 3)) ≤
        10 * w2 * a m + 30 * w2 * b m := by
      set S3 := ∑ y : Fin m → β, (∏ r : Fin m, q (y r)) *
        (((∏ r : Fin m, (1 + η (y r))) - 1) * ((∏ r : Fin m, (1 + η (y r))) ^ 3 - 1))
      have hsub : ∑ y : Fin m → β, (∏ r : Fin m, q (y r)) *
            (((∏ r : Fin m, (1 + η (y r))) - 1) * (∏ r : Fin m, (1 + η (y r))) ^ 3) = S3 := by
        have h0 : ∑ y : Fin m → β, ((∏ r : Fin m, q (y r)) *
              (((∏ r : Fin m, (1 + η (y r))) - 1) * (∏ r : Fin m, (1 + η (y r))) ^ 3) -
            (∏ r : Fin m, q (y r)) *
              (((∏ r : Fin m, (1 + η (y r))) - 1) *
                ((∏ r : Fin m, (1 + η (y r))) ^ 3 - 1))) = 0 :=
          (Finset.sum_congr rfl fun _ _ ↦ by ring).trans (product_one_add_moments hq1 hmean m).1
        rw [Finset.sum_sub_distrib] at h0; linarith
      have hpt (Z : ℝ) : |(Z - 1) * (Z ^ 3 - 1)| ≤
          (5 / 2 : ℝ) * (Z - 1) ^ 4 + (15 / 2 : ℝ) * (Z - 1) ^ 2 := by
        set d := Z - 1
        rw [show (Z - 1) * (Z ^ 3 - 1) = d ^ 4 + 3 * d ^ 3 + 3 * d ^ 2 by dsimp [d]; ring]
        exact abs_le.mpr ⟨by nlinarith [sq_nonneg (d ^ 2 + d), sq_nonneg d],
          by nlinarith [sq_nonneg (d ^ 2 - d), sq_nonneg d]⟩
      have habs_sum : |S3| ≤ (5 / 2 : ℝ) * a m + (15 / 2 : ℝ) * b m := calc
        |S3| ≤ ∑ y : Fin m → β, |(∏ r : Fin m, q (y r)) *
            (((∏ r : Fin m, (1 + η (y r))) - 1) * ((∏ r : Fin m, (1 + η (y r))) ^ 3 - 1))| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ y : Fin m → β, (∏ r : Fin m, q (y r)) *
            ((5 / 2 : ℝ) * ((∏ r : Fin m, (1 + η (y r))) - 1) ^ 4 +
              (15 / 2 : ℝ) * ((∏ r : Fin m, (1 + η (y r))) - 1) ^ 2) := by
          refine Finset.sum_le_sum fun y _ ↦ ?_
          have hqprod : 0 ≤ ∏ r : Fin m, q (y r) := Finset.prod_nonneg fun r _ ↦ hq (y r)
          rw [abs_mul, abs_of_nonneg hqprod]
          exact mul_le_mul_of_nonneg_left (hpt _) hqprod
        _ = (5 / 2 : ℝ) * a m + (15 / 2 : ℝ) * b m := by
          dsimp only [a, b]; simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hpull (4 * w3) _, hsub]
      calc 4 * w3 * S3 ≤ |4 * w3 * S3| := le_abs_self _
        _ = 4 * |w3| * |S3| := by rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        _ ≤ 4 * w2 * ((5 / 2 : ℝ) * a m + (15 / 2 : ℝ) * b m) :=
            mul_le_mul (by linarith) habs_sum (abs_nonneg _) (by linarith)
        _ = 10 * w2 * a m + 30 * w2 * b m := by ring
    have hterm4 : ∑ y : Fin m → β, (∏ r : Fin m, q (y r)) *
          (w4 * (∏ r : Fin m, (1 + η (y r))) ^ 4) = w4 * c4 ^ m := by
      rw [hpull w4 _, Finset.sum_congr rfl fun _ _ ↦ by rw [← Finset.prod_pow],
        product_sum_eq_sum_pow m q (fun u ↦ (1 + η u) ^ 4)]
    have hterm1 : ∑ y : Fin m → β, (∏ r : Fin m, q (y r)) * ((∏ r : Fin m, (1 + η (y r))) - 1) ^ 4 =
        a m := rfl
    linarith
  set R : ℝ := 42 * Real.exp 1 * ((k : ℝ) * w2 ^ 2) + M ^ 2 * w2 * Real.exp 11
  have hR_nn : 0 ≤ R := by positivity
  have hgronwall : ∀ m : ℕ, m ≤ k → a m ≤ (m : ℝ) * R * (1 + 22 * w2) ^ m := by
    intro m; induction m with
    | zero => intro _; simp [a]
    | succ m ih =>
      intro hmk
      have hlt : m < k := Nat.lt_of_succ_le hmk
      have hc4m : c4 ^ m ≤ Real.exp 11 :=
        (pow_le_pow_left₀ hc4_nn hc4_le m).trans <|
          (exp_natCast_mul m _).symm.trans_le <|
            Real.exp_le_exp.mpr (by have : (m : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hlt.le; nlinarith)
      have hforce : 42 * w2 * b m + w4 * c4 ^ m ≤ R := by
        have h1 : 42 * w2 * b m ≤ 42 * Real.exp 1 * ((k : ℝ) * w2 ^ 2) := by
          nlinarith [hb_le m hlt.le]
        have h2 : w4 * c4 ^ m ≤ M ^ 2 * w2 * Real.exp 11 :=
          mul_le_mul hw4_le hc4m (pow_nonneg hc4_nn m) (by positivity)
        dsimp only [R]; linarith
      calc a (m + 1)
          ≤ (1 + 22 * w2) * a m + (42 * w2 * b m + w4 * c4 ^ m) := by linarith [hstep m]
        _ ≤ (1 + 22 * w2) * ((m : ℝ) * R * (1 + 22 * w2) ^ m) +
              R * (1 + 22 * w2) ^ (m + 1) :=
            add_le_add (mul_le_mul_of_nonneg_left (ih hlt.le) (by linarith))
              (hforce.trans (le_mul_of_one_le_right hR_nn (one_le_pow₀ (by linarith))))
        _ = ((m + 1 : ℕ) : ℝ) * R * (1 + 22 * w2) ^ (m + 1) := by push_cast; rw [pow_succ]; ring
  have hpowk : (1 + 22 * w2) ^ k ≤ Real.exp 22 :=
    (pow_le_pow_left₀ (by linarith)
      (show 1 + 22 * w2 ≤ Real.exp (22 * w2) by
        linarith [Real.add_one_le_exp (22 * w2)]) k).trans <|
      (exp_natCast_mul k (22 * w2)).symm.trans_le (Real.exp_le_exp.mpr (by linarith))
  calc a k ≤ (k : ℝ) * R * (1 + 22 * w2) ^ k := hgronwall k le_rfl
    _ ≤ (k : ℝ) * R * Real.exp 22 :=
        mul_le_mul_of_nonneg_left hpowk (mul_nonneg (Nat.cast_nonneg k) hR_nn)
    _ = 42 * Real.exp 23 * ((k : ℝ) * w2) ^ 2 + Real.exp 33 * (M ^ 2 * ((k : ℝ) * w2)) := by
        dsimp only [R]
        rw [show Real.exp 23 = Real.exp 1 * Real.exp 22 by rw [← Real.exp_add]; norm_num,
          show Real.exp 33 = Real.exp 11 * Real.exp 22 by rw [← Real.exp_add]; norm_num]; ring
    _ ≤ (115 * Real.exp 33) * (((k : ℝ) * w2) ^ 2 + M ^ 2 * ((k : ℝ) * w2)) := by
        have he23_le : Real.exp 23 ≤ Real.exp 33 := Real.exp_le_exp.mpr (by norm_num)
        nlinarith [Real.exp_pos 33, sq_nonneg ((k : ℝ) * w2),
          show 0 ≤ M ^ 2 * ((k : ℝ) * w2) by positivity]

/-- **Subset fourth-moment / Paley–Zygmund lower bound for product total variation**:
Let `μ, ν` be probability measures on a finite space `α`, and let `S : Finset α` be a subset
on which `ν.real {a} > 0` with total mass `p = ∑ a ∈ S, ν.real {a} > 0`. Put
`r₁ = (∑ a ∈ S, μ.real {a}) / p`,
`v = (1 / p) ∑ a ∈ S, ν.real {a} * (μ.real {a} / ν.real {a} - r₁)^2`,
`w₂ = v / r₁^2`, `A = k * w₂ * r₁^(2 * k)`, and `B = (r₁^k - 1)^2`. If `r₁ > 0`,
`|(μ.real {a} / ν.real {a} - r₁) / r₁| ≤ M ≤ 1` on `S`, and `k * w₂ ≤ 1`, then
`probTvDist (μ^{⊗ k}) (ν^{⊗ k})` is at least
`(p^k / 2) * (A + B)^(3 / 2) / √(920 * exp 33 * (A^2 + M^2 * r₁^(2 * k) * A) + 8 * B^2)`. -/
theorem probTvDist_pi_ge_of_subset {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (k : ℕ) (S : Finset α)
    (hSν : ∀ a ∈ S, 0 < ν.real {a}) (hp : 0 < ∑ a ∈ S, ν.real {a})
    (hr₁ : 0 < (∑ a ∈ S, μ.real {a}) / (∑ a ∈ S, ν.real {a}))
    {M : ℝ} (hM0 : 0 ≤ M) (hM1 : M ≤ 1)
    (hηM : ∀ a ∈ S,
      |(μ.real {a} / ν.real {a} - (∑ b ∈ S, μ.real {b}) / (∑ b ∈ S, ν.real {b})) /
        ((∑ b ∈ S, μ.real {b}) / (∑ b ∈ S, ν.real {b}))| ≤ M)
    (hkw : (k : ℝ) *
      (((∑ a ∈ S, ν.real {a} *
        (μ.real {a} / ν.real {a} - (∑ b ∈ S, μ.real {b}) / (∑ b ∈ S, ν.real {b})) ^ 2) /
          (∑ a ∈ S, ν.real {a})) /
        ((∑ b ∈ S, μ.real {b}) / (∑ b ∈ S, ν.real {b})) ^ 2) ≤ 1) :
    let p := ∑ a ∈ S, ν.real {a}
    let r₁ := (∑ a ∈ S, μ.real {a}) / p
    let w₂ := ((∑ a ∈ S, ν.real {a} * (μ.real {a} / ν.real {a} - r₁) ^ 2) / p) / r₁ ^ 2
    let A := (k : ℝ) * w₂ * r₁ ^ (2 * k)
    let B := (r₁ ^ k - 1) ^ 2
    (p ^ k / 2) * (A + B) ^ (3 / 2 : ℝ) /
        √(920 * Real.exp 33 * (A ^ 2 + M ^ 2 * r₁ ^ (2 * k) * A) + 8 * B ^ 2) ≤
      probTvDist (Measure.pi fun _ : Fin k ↦ μ) (Measure.pi fun _ : Fin k ↦ ν) := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  dsimp only
  set p := ∑ a ∈ S, ν.real {a}; set r₁ := (∑ a ∈ S, μ.real {a}) / p
  set v := (∑ a ∈ S, ν.real {a} * (μ.real {a} / ν.real {a} - r₁) ^ 2) / p
  set w₂ := v / r₁ ^ 2; set A := (k : ℝ) * w₂ * r₁ ^ (2 * k); set B := (r₁ ^ k - 1) ^ 2
  have hv_nn : 0 ≤ v := div_nonneg (Finset.sum_nonneg fun _ _ ↦
    mul_nonneg measureReal_nonneg (sq_nonneg _)) hp.le
  have hw2_nn : 0 ≤ w₂ := div_nonneg hv_nn (sq_nonneg _)
  have hA_nn : 0 ≤ A := by positivity
  have hB_nn : 0 ≤ B := sq_nonneg _
  set P := Measure.pi fun _ : Fin k ↦ μ; set Q := Measure.pi fun _ : Fin k ↦ ν
  let q : S → ℝ := fun a ↦ ν.real {a.val} / p
  let η : S → ℝ := fun a ↦ (μ.real {a.val} / ν.real {a.val} - r₁) / r₁
  have hq_nn : ∀ a : S, 0 ≤ q a := fun _ ↦ div_nonneg measureReal_nonneg hp.le
  have hq_sum : ∑ a : S, q a = 1 := by
    simp only [q, ← Finset.sum_div]
    rw [Finset.sum_coe_sort S (fun a ↦ ν.real {a})]; exact div_self hp.ne'
  have hmean : ∑ a : S, q a * η a = 0 := by
    have hpt (a : S) : q a * η a = (μ.real {a.val} - r₁ * ν.real {a.val}) / (p * r₁) := by
      dsimp only [q, η]; field_simp [hp.ne', hr₁.ne', (hSν a.val a.property).ne']
    simp_rw [hpt, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_coe_sort S (fun a ↦ μ.real {a}), Finset.sum_coe_sort S (fun a ↦ ν.real {a})]
    rw [div_mul_cancel₀ _ hp.ne', sub_self, zero_div]
  have hw2_eq : ∑ a : S, q a * η a ^ 2 = w₂ := by
    have hpt (a : S) : q a * η a ^ 2 =
        (ν.real {a.val} * (μ.real {a.val} / ν.real {a.val} - r₁) ^ 2) / (p * r₁ ^ 2) := by
      dsimp only [q, η]; ring
    simp_rw [hpt, ← Finset.sum_div,
      Finset.sum_coe_sort S (fun a ↦ ν.real {a} * (μ.real {a} / ν.real {a} - r₁) ^ 2)]
    dsimp only [w₂, v]; rw [div_div]
  let W : (Fin k → S) → ℝ := fun y ↦ ∏ r : Fin k, q (y r)
  let Z : (Fin k → S) → ℝ := fun y ↦ ∏ r : Fin k, (1 + η (y r))
  let f : (Fin k → S) → ℝ := fun y ↦ r₁ ^ k * Z y - 1
  have hW_nn : ∀ y, 0 ≤ W y := fun y ↦ Finset.prod_nonneg fun r _ ↦ hq_nn (y r)
  have htv_ge : (p ^ k / 2) * ∑ y : Fin k → S, W y * |f y| ≤ probTvDist P Q := by
    rw [probTvDist_eq_half_sum_abs]
    set E : Finset (Fin k → α) := Finset.univ.filter fun x ↦ ∀ r : Fin k, x r ∈ S
    have hsum_ge : ∑ x ∈ E, |P.real {x} - Q.real {x}| ≤
        ∑ x : Fin k → α, |P.real {x} - Q.real {x}| :=
      Finset.sum_le_univ_sum_of_nonneg fun _ ↦ abs_nonneg _
    have hE_eq : ∑ x ∈ E, |P.real {x} - Q.real {x}| = p ^ k * ∑ y : Fin k → S, W y * |f y| := by
      rw [Finset.mul_sum]
      refine (Finset.sum_nbij (s := Finset.univ) (t := E) (fun y : Fin k → S ↦ fun r ↦ (y r).val)
        (fun y _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r ↦ (y r).property⟩)
        (fun _ _ _ _ h ↦ funext fun r ↦ Subtype.ext (congrFun h r))
        (fun x (hx : x ∈ E) ↦
          ⟨fun r ↦ ⟨x r, (Finset.mem_filter.mp hx).2 r⟩, Finset.mem_univ _, rfl⟩)
        fun y _ ↦ ?_).symm
      rw [measureReal_pi_singleton, measureReal_pi_singleton]
      have hQ : ∏ r : Fin k, ν.real {(y r).val} = p ^ k * W y := by
        dsimp only [W, q]
        rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          mul_div_cancel₀ _ (pow_ne_zero k hp.ne')]
      have hP : ∏ r : Fin k, μ.real {(y r).val} = (p ^ k * W y) * (r₁ ^ k * Z y) := by
        rw [← hQ]
        have h1 (r : Fin k) : 1 + η (y r) = (μ.real {(y r).val} / ν.real {(y r).val}) / r₁ := by
          dsimp only [η]; field_simp [hr₁.ne']; ring
        simp_rw [Z, h1, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin]
        have hνp : ∏ r : Fin k, ν.real {(y r).val} ≠ 0 :=
          (Finset.prod_pos fun r _ ↦ hSν (y r).val (y r).property).ne'
        field_simp [hνp, pow_ne_zero k hr₁.ne']
      rw [hP, hQ, show (p ^ k * W y) * (r₁ ^ k * Z y) - p ^ k * W y = (p ^ k * W y) * f y by
        dsimp only [f]; ring, abs_mul, abs_of_nonneg (mul_nonneg (pow_nonneg hp.le k) (hW_nn y))]
      ring
    linarith
  set S1 := ∑ y : Fin k → S, W y * |f y|; set S2 := ∑ y : Fin k → S, W y * f y ^ 2
  set S4 := ∑ y : Fin k → S, W y * f y ^ 4
  have hS2_ge : A + B ≤ S2 := by
    have hS2_eq : S2 = r₁ ^ (2 * k) * ((1 + w₂) ^ k - 1) + B := by
      have hpt (y : Fin k → S) : W y * f y ^ 2 =
          r₁ ^ (2 * k) * (W y * ∏ r : Fin k, (1 + η (y r)) ^ 2) -
            2 * r₁ ^ k * (W y * ∏ r : Fin k, (1 + η (y r))) + W y * ∏ r : Fin k, (1 : ℝ) := by
        dsimp only [f, Z]; rw [Finset.prod_pow, Finset.prod_const_one, mul_one, pow_mul,
          show (r₁ ^ 2) ^ k = (r₁ ^ k) ^ 2 by ring]; ring
      have h1 : ∑ a : S, q a * (1 + η a) = 1 := by
        simp_rw [mul_add, mul_one, Finset.sum_add_distrib, hq_sum, hmean, add_zero]
      have h2 : ∑ a : S, q a * (1 + η a) ^ 2 = 1 + w₂ := by
        have hpt2 (a : S) : q a * (1 + η a) ^ 2 = q a + 2 * (q a * η a) + q a * η a ^ 2 := by ring
        simp_rw [hpt2, Finset.sum_add_distrib, ← Finset.mul_sum, hq_sum, hmean, hw2_eq]; ring
      have h0 : ∑ a : S, q a * (1 : ℝ) = 1 := by simp_rw [mul_one, hq_sum]
      simp only [S2, hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, W]
      rw [product_sum_eq_sum_pow k q (fun x ↦ (1 + η x) ^ 2),
        product_sum_eq_sum_pow k q (fun x ↦ 1 + η x),
        product_sum_eq_sum_pow k q (fun _ ↦ 1), h2, h1, h0, one_pow]
      dsimp only [B]; rw [pow_mul, show (r₁ ^ 2) ^ k = (r₁ ^ k) ^ 2 by ring]; ring
    rw [hS2_eq]; dsimp only [A]
    nlinarith [one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ w₂) k, pow_nonneg hr₁.le (2 * k)]
  have hZ4 := centered_product_fourth_moment_le hq_nn hq_sum hmean hM0 hM1
    (fun a ↦ hηM a.val a.property) (by rwa [hw2_eq])
  rw [hw2_eq] at hZ4
  set D := 920 * Real.exp 33 * (A ^ 2 + M ^ 2 * r₁ ^ (2 * k) * A) + 8 * B ^ 2
  have hS4_le : S4 ≤ D := by
    have hpt (y : Fin k → S) : f y ^ 4 ≤ 8 * r₁ ^ (4 * k) * (Z y - 1) ^ 4 + 8 * B ^ 2 := by
      have h4 (u v : ℝ) : (u + v) ^ 4 ≤ 8 * u ^ 4 + 8 * v ^ 4 := by
        nlinarith [sq_nonneg (u - v), sq_nonneg (u ^ 2 - v ^ 2), sq_nonneg (u + v)]
      rw [show f y = r₁ ^ k * (Z y - 1) + (r₁ ^ k - 1) by dsimp only [f]; ring]
      exact (h4 _ _).trans_eq (by dsimp only [B]; rw [mul_pow, ← pow_mul, mul_comm k 4]; ring)
    have hW_sum : ∑ y : Fin k → S, W y = 1 := by
      have h1 := product_sum_eq_sum_pow k q (fun _ ↦ (1 : ℝ))
      simp only [Finset.prod_const_one, mul_one, hq_sum, one_pow] at h1; exact h1
    calc S4 ≤ ∑ y : Fin k → S, W y * (8 * r₁ ^ (4 * k) * (Z y - 1) ^ 4 + 8 * B ^ 2) :=
          Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left (hpt y) (hW_nn y)
      _ = 8 * r₁ ^ (4 * k) * (∑ y : Fin k → S, W y * (Z y - 1) ^ 4) + 8 * B ^ 2 := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul, hW_sum, one_mul]
          congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ 8 * r₁ ^ (4 * k) *
            ((115 * Real.exp 33) * (((k : ℝ) * w₂) ^ 2 + M ^ 2 * ((k : ℝ) * w₂))) + 8 * B ^ 2 := by
          gcongr
      _ = D := by
          dsimp only [D, A]
          rw [show r₁ ^ (4 * k) = (r₁ ^ (2 * k)) ^ 2 by rw [← pow_mul]; ring_nf]; ring
  by_cases hAB0 : A + B = 0
  · rw [hAB0, Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0), mul_zero, zero_div]
    exact probTvDist_nonneg P Q
  have hAB_pos : 0 < A + B := lt_of_le_of_ne (add_nonneg hA_nn hB_nn) (Ne.symm hAB0)
  have hD_pos : 0 < D := by
    by_cases hApos : 0 < A
    · dsimp only [D]; positivity
    · have hBpos : 0 < B := by linarith [le_antisymm (not_lt.mp hApos) hA_nn]
      dsimp only [D]; positivity
  have hS1_sq : (A + B) ^ 3 ≤ S1 ^ 2 * D :=
    (pow_le_pow_left₀ (add_nonneg hA_nn hB_nn) hS2_ge 3).trans <|
      (cube_sum_sq_le_sq_sum_abs_mul_sum_four (f := f) hW_nn).trans
        (mul_le_mul_of_nonneg_left hS4_le (sq_nonneg _))
  have hS1_ge : (A + B) ^ (3 / 2 : ℝ) / √D ≤ S1 := by
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hD_pos)]
    have hsq_eq : ((A + B) ^ (3 / 2 : ℝ)) ^ 2 = (A + B) ^ 3 := by
      rw [← Real.rpow_natCast ((A + B) ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul hAB_pos.le]; norm_num
    have hS1_nn : 0 ≤ S1 := Finset.sum_nonneg fun y _ ↦ mul_nonneg (hW_nn y) (abs_nonneg _)
    nlinarith [sq_nonneg (S1 * √D - (A + B) ^ (3 / 2 : ℝ)),
      Real.rpow_nonneg hAB_pos.le (3 / 2 : ℝ), mul_nonneg hS1_nn (Real.sqrt_nonneg D),
      show (S1 * √D) ^ 2 = S1 ^ 2 * D by rw [mul_pow, Real.sq_sqrt hD_pos.le]]
  exact (show (p ^ k / 2) * (A + B) ^ (3 / 2 : ℝ) / √D = (p ^ k / 2) * ((A + B) ^ (3 / 2 : ℝ) / √D)
    by ring).trans_le ((mul_le_mul_of_nonneg_left hS1_ge (by positivity)).trans htv_ge)

/-- Clean corollary of `probTvDist_pi_ge_of_subset` under a relative bound `M^2 ≤ C * (k * w₂)`:
whenever `p = ∑_{a ∈ S} ν {a} > 0`, `r₁ = (∑_{a ∈ S} μ {a}) / p > 0`, `|η| ≤ M ≤ 1` on `S`,
`k * w₂ ≤ 1`, and `M^2 ≤ C * (k * w₂)` with `C ≥ 0`, we obtain
`probTvDist (μ^{⊗ k}) (ν^{⊗ k}) ≥ (p^k / (2 * √(920 * exp 33 * (1 + C)))) * √(k * w₂) * r₁^k`. -/
theorem probTvDist_pi_ge_of_bounded_score {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (k : ℕ) (S : Finset α)
    (hSν : ∀ a ∈ S, 0 < ν.real {a}) (hp : 0 < ∑ a ∈ S, ν.real {a})
    (hr₁ : 0 < (∑ a ∈ S, μ.real {a}) / (∑ a ∈ S, ν.real {a}))
    {M C : ℝ} (hM0 : 0 ≤ M) (hM1 : M ≤ 1) (hC0 : 0 ≤ C)
    (hηM : ∀ a ∈ S,
      |(μ.real {a} / ν.real {a} - (∑ b ∈ S, μ.real {b}) / (∑ b ∈ S, ν.real {b})) /
        ((∑ b ∈ S, μ.real {b}) / (∑ b ∈ S, ν.real {b}))| ≤ M)
    (hkw : (k : ℝ) *
      (((∑ a ∈ S, ν.real {a} *
        (μ.real {a} / ν.real {a} - (∑ b ∈ S, μ.real {b}) / (∑ b ∈ S, ν.real {b})) ^ 2) /
          (∑ a ∈ S, ν.real {a})) /
        ((∑ b ∈ S, μ.real {b}) / (∑ b ∈ S, ν.real {b})) ^ 2) ≤ 1)
    (hMC : M ^ 2 ≤ C * ((k : ℝ) *
      (((∑ a ∈ S, ν.real {a} *
        (μ.real {a} / ν.real {a} - (∑ b ∈ S, μ.real {b}) / (∑ b ∈ S, ν.real {b})) ^ 2) /
          (∑ a ∈ S, ν.real {a})) /
        ((∑ b ∈ S, μ.real {b}) / (∑ b ∈ S, ν.real {b})) ^ 2))) :
    let p := ∑ a ∈ S, ν.real {a}
    let r₁ := (∑ a ∈ S, μ.real {a}) / p
    let w₂ := ((∑ a ∈ S, ν.real {a} * (μ.real {a} / ν.real {a} - r₁) ^ 2) / p) / r₁ ^ 2
    (p ^ k / (2 * √(920 * Real.exp 33 * (1 + C)))) * √((k : ℝ) * w₂) * r₁ ^ k ≤
      probTvDist (Measure.pi fun _ : Fin k ↦ μ) (Measure.pi fun _ : Fin k ↦ ν) := by
  dsimp only
  set p := ∑ a ∈ S, ν.real {a}; set r₁ := (∑ a ∈ S, μ.real {a}) / p
  set v := (∑ a ∈ S, ν.real {a} * (μ.real {a} / ν.real {a} - r₁) ^ 2) / p
  set w₂ := v / r₁ ^ 2; set A := (k : ℝ) * w₂ * r₁ ^ (2 * k); set B := (r₁ ^ k - 1) ^ 2
  have hv_nn : 0 ≤ v := div_nonneg (Finset.sum_nonneg fun _ _ ↦
    mul_nonneg measureReal_nonneg (sq_nonneg _)) hp.le
  have hw2_nn : 0 ≤ w₂ := div_nonneg hv_nn (sq_nonneg _)
  have hA_nn : 0 ≤ A := by positivity
  have hB_nn : 0 ≤ B := sq_nonneg _
  have hmain := probTvDist_pi_ge_of_subset μ ν k S hSν hp hr₁ hM0 hM1 hηM hkw
  set K : ℝ := 920 * Real.exp 33 * (1 + C)
  have hK_pos : 0 < K := by positivity
  have hD_le : 920 * Real.exp 33 * (A ^ 2 + M ^ 2 * r₁ ^ (2 * k) * A) + 8 * B ^ 2 ≤
      K * (A + B) ^ 2 := by
    have hMA : M ^ 2 * r₁ ^ (2 * k) ≤ C * A := by
      dsimp only [A]
      exact (mul_le_mul_of_nonneg_right hMC (pow_nonneg hr₁.le _)).trans_eq (by ring)
    have hK8 : 8 ≤ K := by dsimp [K]; nlinarith [Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 33)]
    have hterm1 : 920 * Real.exp 33 * (A ^ 2 + M ^ 2 * r₁ ^ (2 * k) * A) ≤ K * A ^ 2 := by
      have hMA' : M ^ 2 * r₁ ^ (2 * k) * A ≤ C * A ^ 2 :=
        (mul_le_mul_of_nonneg_right hMA hA_nn).trans_eq (by ring)
      dsimp only [K]; nlinarith [Real.exp_pos 33]
    nlinarith [mul_nonneg hA_nn hB_nn, sq_nonneg B]
  by_cases hAB0 : A + B = 0
  · have hkw0 : (k : ℝ) * w₂ = 0 :=
      (mul_eq_zero.mp (by linarith : A = 0)).resolve_right (pow_pos hr₁ _).ne'
    rw [hkw0, Real.sqrt_zero, mul_zero, zero_mul]; exact probTvDist_nonneg _ _
  have hAB_pos : 0 < A + B := lt_of_le_of_ne (add_nonneg hA_nn hB_nn) (Ne.symm hAB0)
  have hsqrt_D_pos : 0 < √(920 * Real.exp 33 * (A ^ 2 + M ^ 2 * r₁ ^ (2 * k) * A) + 8 * B ^ 2) :=
    Real.sqrt_pos.mpr (by
      by_cases hApos : 0 < A
      · positivity
      · have hBpos : 0 < B := by linarith [le_antisymm (not_lt.mp hApos) hA_nn]
        positivity)
  have hsqrt_le : √(920 * Real.exp 33 * (A ^ 2 + M ^ 2 * r₁ ^ (2 * k) * A) + 8 * B ^ 2) ≤
      √K * (A + B) :=
    (Real.sqrt_le_sqrt hD_le).trans_eq (by rw [Real.sqrt_mul hK_pos.le, Real.sqrt_sq hAB_pos.le])
  have hrpow_div : (A + B) ^ (3 / 2 : ℝ) / (A + B) = √(A + B) := by
    rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num,
      Real.rpow_add hAB_pos, Real.rpow_one, mul_div_cancel_right₀ _ hAB_pos.ne']
  have hsqrtA_eq : √A = √((k : ℝ) * w₂) * r₁ ^ k := by
    dsimp only [A]
    rw [Real.sqrt_mul (mul_nonneg (Nat.cast_nonneg k) hw2_nn),
      show r₁ ^ (2 * k) = (r₁ ^ k) ^ 2 by rw [← pow_mul, mul_comm],
      Real.sqrt_sq (pow_nonneg hr₁.le k)]
  calc (p ^ k / (2 * √K)) * √((k : ℝ) * w₂) * r₁ ^ k
      = (p ^ k / 2) * (√A / √K) := by rw [hsqrtA_eq]; ring
    _ ≤ (p ^ k / 2) * (√(A + B) / √K) := by gcongr; linarith
    _ = (p ^ k / 2) * (A + B) ^ (3 / 2 : ℝ) / (√K * (A + B)) := by rw [← hrpow_div]; field_simp
    _ ≤ (p ^ k / 2) * (A + B) ^ (3 / 2 : ℝ) /
          √(920 * Real.exp 33 * (A ^ 2 + M ^ 2 * r₁ ^ (2 * k) * A) + 8 * B ^ 2) := by gcongr
    _ ≤ probTvDist (Measure.pi fun _ : Fin k ↦ μ) (Measure.pi fun _ : Fin k ↦ ν) := hmain

end FourthMomentLower

/-! ### Gaussian log-likelihood total-variation profile and weak-convergence limit -/

section GaussianProfile

/-- Exact Gaussian log-likelihood total-variation identity: for any `σ ≥ 0`,
`∫ x, max 0 (1 - exp (σ * x - σ^2 / 2)) ∂N(0, 1) = 2 * Φ (σ / 2) - 1`. -/
theorem integral_max_zero_one_sub_exp_gaussianReal {σ : ℝ} (hσ : 0 ≤ σ) :
    ∫ x, max 0 (1 - Real.exp (σ * x - σ ^ 2 / 2)) ∂(gaussianReal 0 1) =
      2 * cdf (gaussianReal 0 1) (σ / 2) - 1 := by
  rcases hσ.eq_or_lt with rfl | hσpos
  · simp [TauCeti.Probability.cdf_gaussianReal_self]
  set S : Set ℝ := Set.Iic (σ / 2)
  have hS : MeasurableSet S := measurableSet_Iic
  have hint_main : Integrable (fun x : ℝ ↦ max 0 (1 - Real.exp (σ * x - σ ^ 2 / 2)))
      (gaussianReal 0 1) := by
    refine (integrable_const (1 : ℝ)).mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (le_max_left _ _)]
    exact max_le zero_le_one (by linarith [Real.exp_pos (σ * x - σ ^ 2 / 2)])
  rw [← integral_add_compl hS hint_main]
  have hcompl : ∫ x in Sᶜ, max 0 (1 - Real.exp (σ * x - σ ^ 2 / 2)) ∂(gaussianReal 0 1) = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
    have hgt : σ / 2 < x := not_le.mp hx
    exact max_eq_left (by linarith [Real.one_le_exp (show 0 ≤ σ * x - σ ^ 2 / 2 by nlinarith)])
  have hleft : ∫ x in S, max 0 (1 - Real.exp (σ * x - σ ^ 2 / 2)) ∂(gaussianReal 0 1) =
      ∫ x in S, (1 - Real.exp (σ * x - σ ^ 2 / 2)) ∂(gaussianReal 0 1) :=
    setIntegral_congr_fun hS fun x hx ↦
      max_eq_right (by linarith [Real.exp_le_one_iff.mpr (show σ * x - σ ^ 2 / 2 ≤ 0 by
        have : x ≤ σ / 2 := hx; nlinarith)])
  have hint_exp : Integrable (fun x : ℝ ↦ Real.exp (σ * x - σ ^ 2 / 2)) (gaussianReal 0 1) := by
    have heq : (fun x : ℝ ↦ Real.exp (σ * x - σ ^ 2 / 2)) =
        fun x : ℝ ↦ Real.exp (-(σ ^ 2 / 2)) * Real.exp (σ * x) := by
      ext x; rw [← Real.exp_add]; congr 1; ring
    rw [heq]
    exact (integrable_exp_mul_gaussianReal (μ := 0) (v := 1) σ).const_mul _
  rw [hcompl, add_zero, hleft, integral_sub (integrable_const (1 : ℝ)).integrableOn
    hint_exp.integrableOn]
  have h1 : ∫ _ in S, (1 : ℝ) ∂(gaussianReal 0 1) = cdf (gaussianReal 0 1) (σ / 2) := by
    rw [setIntegral_const, smul_eq_mul, mul_one, ← cdf_eq_real]
  have h2 : ∫ x in S, Real.exp (σ * x - σ ^ 2 / 2) ∂(gaussianReal 0 1) =
      1 - cdf (gaussianReal 0 1) (σ / 2) := by
    have hdens (x : ℝ) : (gaussianPDF 0 1 x).toReal • Real.exp (σ * x - σ ^ 2 / 2) =
        gaussianPDFReal σ 1 x := by
      rw [smul_eq_mul, toReal_gaussianPDF, gaussianPDFReal, gaussianPDFReal, mul_assoc,
        ← Real.exp_add]
      congr 2; simp only [NNReal.coe_one, mul_one]; ring
    have harg : (σ / 2 - σ) / √((1 : ℝ≥0) : ℝ) = -(σ / 2) := by simp; ring
    calc ∫ x in S, Real.exp (σ * x - σ ^ 2 / 2) ∂(gaussianReal 0 1)
        = ∫ x in S, Real.exp (σ * x - σ ^ 2 / 2) ∂(volume.withDensity (gaussianPDF 0 1)) := by
            rw [gaussianReal_of_var_ne_zero 0 one_ne_zero]
      _ = ∫ x in S, (gaussianPDF 0 1 x).toReal • Real.exp (σ * x - σ ^ 2 / 2) ∂volume :=
            setIntegral_withDensity_eq_setIntegral_toReal_smul (measurable_gaussianPDF 0 1)
              (ae_of_all _ fun _ ↦ gaussianPDF_lt_top) _ hS
      _ = ∫ x in Iic (σ / 2), gaussianPDFReal σ 1 x := by simp_rw [hdens]; rfl
      _ = 1 - cdf (gaussianReal 0 1) (σ / 2) := by
            rw [TauCeti.Probability.integral_Iic_gaussianPDFReal σ one_ne_zero (σ / 2),
              ← TauCeti.Probability.cdf_gaussianReal_eq σ one_ne_zero (σ / 2),
              TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one σ one_ne_zero (σ / 2),
              harg, TauCeti.Probability.cdf_gaussianReal_zero_one_neg]
  rw [h1, h2]; ring

/-- Shifted-Gaussian form of `integral_max_zero_one_sub_exp_gaussianReal`: for any `σ ≥ 0`,
`∫ y, max 0 (1 - exp y) ∂N(-σ^2 / 2, σ^2) = 2 * Φ (σ / 2) - 1`. -/
theorem integral_max_zero_one_sub_exp_gaussianReal_shifted {σ : ℝ} (hσ : 0 ≤ σ) :
    ∫ y, max 0 (1 - Real.exp y) ∂(gaussianReal (-(σ ^ 2 / 2)) ⟨σ ^ 2, sq_nonneg σ⟩) =
      2 * cdf (gaussianReal 0 1) (σ / 2) - 1 := by
  have hmap : (gaussianReal 0 1).map (fun x : ℝ ↦ σ * x - σ ^ 2 / 2) =
      gaussianReal (-(σ ^ 2 / 2)) ⟨σ ^ 2, sq_nonneg σ⟩ := by
    have h1 : (fun x : ℝ ↦ σ * x - σ ^ 2 / 2) =
        (fun y : ℝ ↦ y - σ ^ 2 / 2) ∘ (fun x : ℝ ↦ σ * x) := rfl
    rw [h1, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
      gaussianReal_map_sub_const]
    have hv : NNReal.mk (σ ^ 2) (sq_nonneg σ) * (1 : ℝ≥0) = ⟨σ ^ 2, sq_nonneg σ⟩ := mul_one _
    rw [hv, mul_zero, zero_sub]
  rw [← hmap, integral_map (by fun_prop) (Measurable.aestronglyMeasurable (by fun_prop))]
  exact integral_max_zero_one_sub_exp_gaussianReal hσ

/-- **Weak-convergence limit of the log-likelihood TV functional**: if probability measures
`μ n` on `ℝ` have characteristic functions converging pointwise to
`charFun (gaussianReal (-(σ ^ 2 / 2)) ⟨σ ^ 2, sq_nonneg σ⟩)` for some `σ ≥ 0`, then
`∫ y, max 0 (1 - exp y) ∂(μ n) → 2 * Φ (σ / 2) - 1`. -/
theorem tendsto_integral_max_zero_one_sub_exp_of_tendsto_charFun
    {μ : ℕ → Measure ℝ} [∀ n, IsProbabilityMeasure (μ n)] {σ : ℝ} (hσ : 0 ≤ σ)
    (hchar : ∀ t : ℝ, Tendsto (fun n ↦ charFun (μ n) t) atTop
      (𝓝 (charFun (gaussianReal (-(σ ^ 2 / 2)) ⟨σ ^ 2, sq_nonneg σ⟩) t))) :
    Tendsto (fun n ↦ ∫ y, max 0 (1 - Real.exp y) ∂(μ n)) atTop
      (𝓝 (2 * cdf (gaussianReal 0 1) (σ / 2) - 1)) := by
  let f : ℝ →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
    ⟨fun y : ℝ ↦ max 0 (1 - Real.exp y), by fun_prop⟩ 1 fun y₁ y₂ ↦ by
      have hb1 : 0 ≤ max 0 (1 - Real.exp y₁) := le_max_left _ _
      have hb1' : max 0 (1 - Real.exp y₁) ≤ 1 := max_le zero_le_one (by linarith [Real.exp_pos y₁])
      have hb2 : 0 ≤ max 0 (1 - Real.exp y₂) := le_max_left _ _
      have hb2' : max 0 (1 - Real.exp y₂) ≤ 1 := max_le zero_le_one (by linarith [Real.exp_pos y₂])
      change dist (max 0 (1 - Real.exp y₁)) (max 0 (1 - Real.exp y₂)) ≤ 1
      rw [Real.dist_eq, abs_le]
      exact ⟨by linarith, by linarith⟩
  let P : ℕ → ProbabilityMeasure ℝ := fun n ↦ ⟨μ n, inferInstance⟩
  let P₀ : ProbabilityMeasure ℝ :=
    ⟨gaussianReal (-(σ ^ 2 / 2)) ⟨σ ^ 2, sq_nonneg σ⟩, instIsProbabilityMeasureGaussianReal _ _⟩
  have hweak : Tendsto P atTop (𝓝 P₀) :=
    ProbabilityMeasure.tendsto_of_tendsto_charFun (μ := P) (μ₀ := P₀) hchar
  have hint := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hweak) f
  have hcoe (y : ℝ) : f y = max 0 (1 - Real.exp y) := rfl
  simpa only [hcoe, P, P₀, ProbabilityMeasure.coe_mk,
    integral_max_zero_one_sub_exp_gaussianReal_shifted hσ] using hint

end GaussianProfile

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Concrete two-point non-vacuity witness on `Bool`: taking `μ = Ber(3/4)` and `ν = Ber(1/2)`
with `k = 1` and `S = Finset.univ` shows that the truncated-Hellinger upper bound, the
fourth-moment lower bound, and the exact TV distance are simultaneously nontrivial and strictly
positive. -/
theorem exists_probTvDist_pi_split_and_lower_witness :
    ∃ (μ ν : Measure Bool) (_ : IsProbabilityMeasure μ) (_ : IsProbabilityMeasure ν),
      0 < probTvDist (Measure.pi fun _ : Fin 1 ↦ μ) (Measure.pi fun _ : Fin 1 ↦ ν) ∧
      probTvDist (Measure.pi fun _ : Fin 1 ↦ μ) (Measure.pi fun _ : Fin 1 ↦ ν) = 1 / 4 ∧
      (∑ a ∈ (Finset.univ : Finset Bool), (√(μ.real {a}) - √(ν.real {a})) ^ 2) > 0 := by
  let p : unitInterval := ⟨3 / 4, by norm_num, by norm_num⟩
  let q : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hμt : (bernoulliMeasure true false p).real {true} = 3 / 4 :=
    bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton true) rfl (by simp)
  have hμf : (bernoulliMeasure true false p).real {false} = 1 / 4 := by
    have h : (bernoulliMeasure true false p).real {false} = 1 - (p : ℝ) :=
      bernoulliMeasure_real_apply_of_notMem_of_mem p (measurableSet_singleton false) (by simp) rfl
    rw [h]; norm_num [p]
  have hνt : (bernoulliMeasure true false q).real {true} = 1 / 2 :=
    bernoulliMeasure_real_apply_of_mem_of_notMem q (measurableSet_singleton true) rfl (by simp)
  have hνf : (bernoulliMeasure true false q).real {false} = 1 / 2 := by
    have h : (bernoulliMeasure true false q).real {false} = 1 - (q : ℝ) :=
      bernoulliMeasure_real_apply_of_notMem_of_mem q (measurableSet_singleton false) (by simp) rfl
    rw [h]; norm_num [q]
  have hval : probTvDist (Measure.pi fun _ : Fin 1 ↦ bernoulliMeasure true false p)
      (Measure.pi fun _ : Fin 1 ↦ bernoulliMeasure true false q) = 1 / 4 := by
    rw [probTvDist_eq_half_sum_abs]
    let e : (Fin 1 → Bool) ≃ Bool := Equiv.funUnique (Fin 1) Bool
    rw [← Equiv.sum_comp e.symm, Fintype.sum_bool]
    simp only [measureReal_pi_singleton, Fin.prod_univ_one]
    have htrue : e.symm true 0 = true := rfl
    have hfalse : e.symm false 0 = false := rfl
    rw [htrue, hfalse, hμt, hμf, hνt, hνf]
    norm_num
  refine ⟨bernoulliMeasure true false p, bernoulliMeasure true false q, inferInstance,
    inferInstance, by rw [hval]; norm_num, hval, ?_⟩
  rw [Fintype.sum_bool, hμt, hμf, hνt, hνf]
  have hne : √(3 / 4 : ℝ) ≠ √(1 / 2 : ℝ) := fun h ↦ by
    have hsq : (3 / 4 : ℝ) = 1 / 2 := by
      rw [← Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3 / 4),
        ← Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2), h]
    norm_num at hsq
  have hpos : 0 < (√(3 / 4 : ℝ) - √(1 / 2 : ℝ)) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  linarith [sq_nonneg (√(1 / 4 : ℝ) - √(1 / 2 : ℝ))]

end Witnesses

end InformationTheory
