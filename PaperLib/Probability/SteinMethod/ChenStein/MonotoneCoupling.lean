module

public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Poisson.Basic

import PaperLib.Probability.Distributions.ChenStein.Approximation

/-!
# Barbour–Holst–Janson Monotone Coupling Bound for Poisson Approximation

This module formalizes the Barbour–Holst–Janson monotone coupling bound (Barbour, Holst, and
Janson, *Poisson Approximation*, 1992) for total-variation Poisson approximation of finite sums of
indicator random variables `(I α)_{α ∈ Γ}`. Whenever conditioned couplings `(J β α)_{β ∈ Γ}` with
law `L(I | I α = 1)` exist on a common probability space and satisfy coordinatewise monotonicity
`J β α ≤ I β` on `ΓNeg α` and `I β ≤ J β α` on `ΓPos α` for a partition
`Γ \ {α} = ΓNeg α ⊔ ΓPos α ⊔ ΓZero α`, the Barbour–Eagleson magic factor bounds
`tvDist (P.map (fun ω ↦ ∑ α, I α ω)) (poissonMeasure lam.toNNReal) / 2` in terms of the marginal
means `π α`, pairwise covariances on `ΓNeg α` and `ΓPos α`, and second-order moments on `ΓZero α`.

## Main declarations

* `ProbabilityTheory.tvDist_map_sum_indicator_poissonMeasure_div_two_le_of_monotoneCoupling`:
  probability-scale (`tvDist / 2`) Barbour–Holst–Janson monotone coupling inequality for all
  `lam ≥ 0` (handling both `lam = 0` and `0 < lam`, as well as zero-mean summands).
* `ProbabilityTheory.tvDist_map_sum_indicator_poissonMeasure_le_of_monotoneCoupling`:
  total-variation (`tvDist ≤ 2 * ...`) Barbour–Holst–Janson monotone coupling inequality.

## References

* Dudley Stark, *Poisson approximations of the number of fixed points in random multiset
  permutations*, arXiv:2608.00710 (2026) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory

namespace ProbabilityTheory

open PaperLib.ProbabilityTheory

section MonotoneCoupling

private lemma natCast_indicator_eq_set_indicator {Ω : Type*} {f : Ω → ℕ}
    (hf_ind : ∀ ω, f ω = 0 ∨ f ω = 1) (ω : Ω) :
    (f ω : ℝ) = ({ω' | f ω' = 1} : Set Ω).indicator (fun _ ↦ (1 : ℝ)) ω := by
  rcases hf_ind ω with h | h <;> simp [h]

private lemma memLp_two_natCast_of_indicator {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {f : Ω → ℕ} (hf_meas : Measurable f)
    (hf_ind : ∀ ω, f ω = 0 ∨ f ω = 1) :
    MemLp (fun ω ↦ (f ω : ℝ)) 2 P :=
  MemLp.of_bound (measurable_from_nat.comp hf_meas).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
      rcases hf_ind ω with h | h <;> simp [h])

private lemma integral_natCast_eq_measureReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℕ} (hf_meas : Measurable f)
    (hf_ind : ∀ ω, f ω = 0 ∨ f ω = 1) :
    ∫ ω, (f ω : ℝ) ∂P = P.real {ω | f ω = 1} := by
  have hf_eq : (fun ω ↦ (f ω : ℝ)) = (f ⁻¹' {1}).indicator (fun _ ↦ (1 : ℝ)) :=
    funext (natCast_indicator_eq_set_indicator hf_ind)
  rw [hf_eq, integral_indicator_const _ (hf_meas (measurableSet_singleton 1)), smul_eq_mul, mul_one]
  rfl

private lemma ae_eq_zero_of_measure_one_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℕ} (hf_ind : ∀ ω, f ω = 0 ∨ f ω = 1) (h0 : P {ω | f ω = 1} = 0) :
    ∀ᵐ ω ∂P, f ω = 0 := by
  rw [ae_iff]
  refine measure_mono_null (fun ω hω ↦ ?_) h0
  rcases hf_ind ω with h | h
  · exact absurd h hω
  · exact h

private lemma integral_natCast_mul_eq_measureReal_mul_integral_cond {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → ℕ} (hf_meas : Measurable f)
    (hf_ind : ∀ ω, f ω = 0 ∨ f ω = 1) (hf_ne : P {ω | f ω = 1} ≠ 0) (φ : Ω → ℝ) :
    ∫ ω, (f ω : ℝ) * φ ω ∂P =
      (∫ ω, (f ω : ℝ) ∂P) * ∫ ω, φ ω ∂(P[|{ω | f ω = 1}]) := by
  let E : Set Ω := {ω | f ω = 1}
  have hE_meas : MeasurableSet E := hf_meas (measurableSet_singleton 1)
  have hpi : ∫ ω, (f ω : ℝ) ∂P = P.real E := integral_natCast_eq_measureReal hf_meas hf_ind
  have hE_pos : 0 < P.real E :=
    ENNReal.toReal_pos hf_ne (measure_ne_top P E)
  have hmul_eq : (fun ω ↦ (f ω : ℝ) * φ ω) = E.indicator φ := by
    ext ω
    rcases hf_ind ω with h0 | h1
    · have hmem : ω ∉ E := by simp [E, h0]
      simp [h0, hmem]
    · have hmem : ω ∈ E := by simp [E, h1]
      simp [h1, hmem]
  have hcond_eq : ∫ ω, φ ω ∂(P[|E]) = (P.real E)⁻¹ * ∫ ω in E, φ ω ∂P := by
    rw [cond, integral_smul_measure, ENNReal.toReal_inv, ← measureReal_def, smul_eq_mul]
  rw [hmul_eq, integral_indicator hE_meas, hpi, hcond_eq, ← mul_assoc,
    mul_inv_cancel₀ hE_pos.ne', one_mul]

private lemma integrable_of_abs_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {φ : Ω → ℝ} (hφ_meas : Measurable φ) (hφ_bdd : ∃ M, ∀ ω, |φ ω| ≤ M) :
    Integrable φ P := by
  obtain ⟨M, hM⟩ := hφ_bdd
  exact Integrable.of_bound hφ_meas.aestronglyMeasurable M
    (Filter.Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hM ω)

private lemma ae_coupling_eq_one_and_indicator {Ω Γ : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {I : Γ → Ω → ℕ}
    (hI_meas : ∀ α, Measurable (I α)) (hI_ind : ∀ α ω, I α ω = 0 ∨ I α ω = 1)
    {J : Γ → Γ → Ω → ℕ} (hJ_meas : ∀ α β, Measurable (J β α)) {α : Γ}
    (hα : P {ω | I α ω = 1} ≠ 0)
    (hc : P.map (fun ω β ↦ J β α ω) = (P[|{ω | I α ω = 1}]).map (fun ω β ↦ I β ω)) :
    (∀ᵐ ω ∂P, J α α ω = 1) ∧ ∀ β, ∀ᵐ ω ∂P, J β α ω = 0 ∨ J β α ω = 1 := by
  let Eα : Set Ω := {ω | I α ω = 1}
  have hJvec : Measurable (fun ω β ↦ J β α ω) := measurable_pi_iff.mpr fun β ↦ hJ_meas α β
  have hIvec : Measurable (fun ω β ↦ I β ω) := measurable_pi_iff.mpr fun β ↦ hI_meas β
  have hcoord (β : Γ) : P.map (J β α) = (P[|Eα]).map (I β) := by
    have heval : Measurable (fun x : Γ → ℕ ↦ x β) := measurable_pi_apply β
    calc P.map (J β α) = (P.map (fun ω γ ↦ J γ α ω)).map (fun x ↦ x β) :=
          (Measure.map_map heval hJvec).symm
      _ = ((P[|Eα]).map (fun ω γ ↦ I γ ω)).map (fun x ↦ x β) := by rw [hc]
      _ = (P[|Eα]).map (I β) := Measure.map_map heval hIvec
  refine ⟨?_, fun β ↦ ?_⟩
  · have h1 : P {ω | J α α ω = 1} = 1 := by
      have hm := congrArg (fun μ : Measure ℕ ↦ μ {1}) (hcoord α)
      rw [Measure.map_apply (hJ_meas α α) (measurableSet_singleton 1),
        Measure.map_apply (hI_meas α) (measurableSet_singleton 1),
        show I α ⁻¹' {1} = Eα from rfl,
        cond_apply_self hα (measure_ne_top P Eα)] at hm
      exact hm
    rw [ae_iff]
    have hcomp : {ω | ¬ J α α ω = 1} = {ω | J α α ω = 1}ᶜ := rfl
    have hJ_set : MeasurableSet {ω | J α α ω = 1} := hJ_meas α α (measurableSet_singleton 1)
    rw [hcomp, measure_compl hJ_set (measure_ne_top P _), h1]
    simp
  · have hnull : P {ω | ¬ (J β α ω = 0 ∨ J β α ω = 1)} = 0 := by
      let s01 : Set ℕ := {0, 1}
      have hm := congrArg (fun μ : Measure ℕ ↦ μ s01ᶜ) (hcoord β)
      rw [Measure.map_apply (hJ_meas α β) MeasurableSet.of_discrete,
        Measure.map_apply (hI_meas β) MeasurableSet.of_discrete] at hm
      have hempty : I β ⁻¹' s01ᶜ = ∅ := by
        ext ω
        rcases hI_ind β ω with h | h <;> simp [s01, h]
      rw [hempty, measure_empty] at hm
      exact hm
    exact hnull

private lemma memLp_two_and_integral_coupling {Ω Γ : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {I : Γ → Ω → ℕ}
    (hI_meas : ∀ α, Measurable (I α)) (hI_ind : ∀ α ω, I α ω = 0 ∨ I α ω = 1)
    {J : Γ → Γ → Ω → ℕ} (hJ_meas : ∀ α β, Measurable (J β α)) {α : Γ}
    (hα : P {ω | I α ω = 1} ≠ 0)
    (hc : P.map (fun ω β ↦ J β α ω) = (P[|{ω | I α ω = 1}]).map (fun ω β ↦ I β ω))
    (β : Γ) :
    Integrable (fun ω ↦ (J β α ω : ℝ)) P ∧
      (∫ ω, (I α ω : ℝ) ∂P) * ∫ ω, (J β α ω : ℝ) ∂P =
        ∫ ω, (I α ω : ℝ) * (I β ω : ℝ) ∂P := by
  let Eα : Set Ω := {ω | I α ω = 1}
  have hJvec : Measurable (fun ω γ ↦ J γ α ω) := measurable_pi_iff.mpr fun γ ↦ hJ_meas α γ
  have hIvec : Measurable (fun ω γ ↦ I γ ω) := measurable_pi_iff.mpr fun γ ↦ hI_meas γ
  have hcoord : P.map (J β α) = (P[|Eα]).map (I β) := by
    have heval : Measurable (fun x : Γ → ℕ ↦ x β) := measurable_pi_apply β
    calc P.map (J β α) = (P.map (fun ω γ ↦ J γ α ω)).map (fun x ↦ x β) :=
          (Measure.map_map heval hJvec).symm
      _ = ((P[|Eα]).map (fun ω γ ↦ I γ ω)).map (fun x ↦ x β) := by rw [hc]
      _ = (P[|Eα]).map (I β) := Measure.map_map heval hIvec
  have hae01 := (ae_coupling_eq_one_and_indicator hI_meas hI_ind hJ_meas hα hc).2 β
  have hJ_int : Integrable (fun ω ↦ (J β α ω : ℝ)) P :=
    Integrable.of_bound (measurable_from_nat.comp (hJ_meas α β)).aestronglyMeasurable 1
      (hae01.mono fun ω hω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
        rcases hω with h | h <;> simp [h])
  have hJ_int_eq : ∫ ω, (J β α ω : ℝ) ∂P = ∫ ω, (I β ω : ℝ) ∂(P[|Eα]) := by
    calc ∫ ω, (J β α ω : ℝ) ∂P
        = ∫ k : ℕ, (k : ℝ) ∂(P.map (J β α)) :=
          (integral_map (hJ_meas α β).aemeasurable
            Measurable.of_discrete.aestronglyMeasurable).symm
      _ = ∫ k : ℕ, (k : ℝ) ∂((P[|Eα]).map (I β)) := by rw [hcoord]
      _ = ∫ ω, (I β ω : ℝ) ∂(P[|Eα]) :=
          integral_map (hI_meas β).aemeasurable Measurable.of_discrete.aestronglyMeasurable
  refine ⟨hJ_int, ?_⟩
  rw [hJ_int_eq]
  exact (integral_natCast_mul_eq_measureReal_mul_integral_cond (hI_meas α) (hI_ind α) hα
    (fun ω ↦ (I β ω : ℝ))).symm

private lemma abs_sub_sum_le_of_partition {Γ : Type*} [Fintype Γ] [DecidableEq Γ] (α : Γ)
    {ΓNeg ΓPos ΓZero : Finset Γ} (hpart_union : ΓNeg ∪ ΓPos ∪ ΓZero = Finset.univ.erase α)
    (hpart_disj1 : Disjoint ΓNeg ΓPos) (hpart_disj2 : Disjoint (ΓNeg ∪ ΓPos) ΓZero)
    (I J : Γ → ℕ) :
    |(∑ γ, (I γ : ℝ)) - ∑ β ∈ Finset.univ.erase α, (J β : ℝ)| ≤
      (I α : ℝ) +
        ∑ β ∈ ΓNeg, |(I β : ℝ) - (J β : ℝ)| +
        ∑ β ∈ ΓPos, |(I β : ℝ) - (J β : ℝ)| +
        ∑ β ∈ ΓZero, |(I β : ℝ) - (J β : ℝ)| := by
  have hcast_eq :
      (∑ γ, (I γ : ℝ)) - ∑ β ∈ Finset.univ.erase α, (J β : ℝ) =
        (I α : ℝ) +
          (∑ β ∈ ΓNeg, ((I β : ℝ) - (J β : ℝ))) +
          (∑ β ∈ ΓPos, ((I β : ℝ) - (J β : ℝ))) +
          (∑ β ∈ ΓZero, ((I β : ℝ) - (J β : ℝ))) := by
    rw [← Finset.add_sum_erase Finset.univ (fun β ↦ (I β : ℝ)) (Finset.mem_univ α),
      ← hpart_union, Finset.sum_union hpart_disj2, Finset.sum_union hpart_disj1,
      Finset.sum_union hpart_disj2, Finset.sum_union hpart_disj1]
    simp only [Finset.sum_sub_distrib]
    ring
  rw [hcast_eq]
  have h1 := abs_add_le
    ((I α : ℝ) + (∑ β ∈ ΓNeg, ((I β : ℝ) - (J β : ℝ))) +
      (∑ β ∈ ΓPos, ((I β : ℝ) - (J β : ℝ))))
    (∑ β ∈ ΓZero, ((I β : ℝ) - (J β : ℝ)))
  have h2 := abs_add_le
    ((I α : ℝ) + (∑ β ∈ ΓNeg, ((I β : ℝ) - (J β : ℝ))))
    (∑ β ∈ ΓPos, ((I β : ℝ) - (J β : ℝ)))
  have h3 := abs_add_le (I α : ℝ) (∑ β ∈ ΓNeg, ((I β : ℝ) - (J β : ℝ)))
  have h4 := Finset.abs_sum_le_sum_abs (fun β ↦ (I β : ℝ) - (J β : ℝ)) ΓNeg
  have h5 := Finset.abs_sum_le_sum_abs (fun β ↦ (I β : ℝ) - (J β : ℝ)) ΓPos
  have h6 := Finset.abs_sum_le_sum_abs (fun β ↦ (I β : ℝ) - (J β : ℝ)) ΓZero
  have h_nonneg : |(I α : ℝ)| = (I α : ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
  linarith

private lemma abs_summand_le_of_pos {Ω Γ : Type*} [MeasurableSpace Ω] [Fintype Γ]
    [DecidableEq Γ] {P : Measure Ω} [IsProbabilityMeasure P] {I : Γ → Ω → ℕ}
    (hI_meas : ∀ α, Measurable (I α)) (hI_ind : ∀ α ω, I α ω = 0 ∨ I α ω = 1)
    {J : Γ → Γ → Ω → ℕ} (hJ_meas : ∀ α β, Measurable (J β α))
    {α : Γ} (hα : P {ω | I α ω = 1} ≠ 0)
    (hcoup : P.map (fun ω β ↦ J β α ω) = (P[|{ω | I α ω = 1}]).map (fun ω β ↦ I β ω))
    {ΓNeg ΓPos ΓZero : Γ → Finset Γ}
    (hpart_union : ∀ γ, ΓNeg γ ∪ ΓPos γ ∪ ΓZero γ = Finset.univ.erase γ)
    (hpart_disj1 : ∀ γ, Disjoint (ΓNeg γ) (ΓPos γ))
    (hpart_disj2 : ∀ γ, Disjoint (ΓNeg γ ∪ ΓPos γ) (ΓZero γ))
    (hmono_neg : ∀ β ∈ ΓNeg α, ∀ᵐ ω ∂P, J β α ω ≤ I β ω)
    (hmono_pos : ∀ β ∈ ΓPos α, ∀ᵐ ω ∂P, I β ω ≤ J β α ω)
    {g : ℕ → ℝ} {M c : ℝ} (hc : 0 ≤ c) (hg_sup : ∀ k, |g k| ≤ M)
    (hg_diff : ∀ k, |g (k + 1) - g k| ≤ c) :
    let π : Γ → ℝ := fun γ ↦ ∫ ω, (I γ ω : ℝ) ∂P
    let W : Ω → ℕ := fun ω ↦ ∑ γ, I γ ω
    |π α * ∫ ω, g (W ω + 1) ∂P - ∫ ω, (I α ω : ℝ) * g (W ω) ∂P| ≤
      c * (π α ^ 2 +
        ∑ β ∈ ΓNeg α, |cov[fun ω ↦ (I α ω : ℝ), fun ω ↦ (I β ω : ℝ); P]| +
        ∑ β ∈ ΓPos α, cov[fun ω ↦ (I α ω : ℝ), fun ω ↦ (I β ω : ℝ); P] +
        ∑ β ∈ ΓZero α, (π α * π β + ∫ ω, (I α ω : ℝ) * (I β ω : ℝ) ∂P)) := by
  intro π W
  let Eα : Set Ω := {ω | I α ω = 1}
  have hI_memLp (γ : Γ) : MemLp (fun ω ↦ (I γ ω : ℝ)) 2 P :=
    memLp_two_natCast_of_indicator (hI_meas γ) (hI_ind γ)
  have hI_int (γ : Γ) : Integrable (fun ω ↦ (I γ ω : ℝ)) P :=
    (hI_memLp γ).integrable one_le_two
  have hW_meas : Measurable W := Finset.measurable_sum Finset.univ fun γ _ ↦ hI_meas γ
  have hpi_nn : 0 ≤ π α := integral_nonneg fun ω ↦ Nat.cast_nonneg _
  have hW_int : Integrable (fun ω ↦ g (W ω + 1)) P :=
    integrable_of_abs_le (Measurable.of_discrete.comp (hW_meas.add_const 1))
      ⟨M, fun ω ↦ hg_sup (W ω + 1)⟩
  let Wstar : Ω → ℕ := fun ω ↦ ∑ β ∈ Finset.univ.erase α, J β α ω
  have hWstar_meas : Measurable Wstar :=
    Finset.measurable_sum (Finset.univ.erase α) fun β _ ↦ hJ_meas α β
  have hWstar_int : Integrable (fun ω ↦ g (Wstar ω + 1)) P :=
    integrable_of_abs_le (Measurable.of_discrete.comp (hWstar_meas.add_const 1))
      ⟨M, fun ω ↦ hg_sup (Wstar ω + 1)⟩
  have hsum_map : P.map (fun ω ↦ ∑ β, J β α ω) = (P[|Eα]).map W := by
    have hsum_fn : Measurable (fun x : Γ → ℕ ↦ ∑ β, x β) :=
      Finset.measurable_sum Finset.univ fun β _ ↦ measurable_pi_apply β
    calc P.map (fun ω ↦ ∑ β, J β α ω)
        = (P.map (fun ω β ↦ J β α ω)).map (fun x ↦ ∑ β, x β) :=
          (Measure.map_map hsum_fn (measurable_pi_iff.mpr fun β ↦ hJ_meas α β)).symm
      _ = ((P[|Eα]).map (fun ω β ↦ I β ω)).map (fun x ↦ ∑ β, x β) := by rw [hcoup]
      _ = (P[|Eα]).map W :=
          Measure.map_map hsum_fn (measurable_pi_iff.mpr fun β ↦ hI_meas β)
  have hJaa_ae : ∀ᵐ ω ∂P, J α α ω = 1 :=
    (ae_coupling_eq_one_and_indicator hI_meas hI_ind hJ_meas hα hcoup).1
  have hIg_eq : ∫ ω, (I α ω : ℝ) * g (W ω) ∂P = π α * ∫ ω, g (Wstar ω + 1) ∂P := by
    have h1 := integral_natCast_mul_eq_measureReal_mul_integral_cond (hI_meas α) (hI_ind α) hα
      (fun ω ↦ g (W ω))
    have h2 : ∫ ω, g (W ω) ∂(P[|Eα]) = ∫ ω, g (Wstar ω + 1) ∂P := by
      calc ∫ ω, g (W ω) ∂(P[|Eα])
          = ∫ k, g k ∂((P[|Eα]).map W) :=
            (integral_map hW_meas.aemeasurable Measurable.of_discrete.aestronglyMeasurable).symm
        _ = ∫ k, g k ∂(P.map (fun ω ↦ ∑ β, J β α ω)) := by rw [hsum_map]
        _ = ∫ ω, g (∑ β, J β α ω) ∂P :=
            integral_map (Finset.measurable_sum Finset.univ fun β _ ↦ hJ_meas α β).aemeasurable
              Measurable.of_discrete.aestronglyMeasurable
        _ = ∫ ω, g (Wstar ω + 1) ∂P := by
            refine integral_congr_ae (hJaa_ae.mono fun ω hω ↦ ?_)
            have hsplit : ∑ β, J β α ω = Wstar ω + 1 := by
              rw [← Finset.add_sum_erase Finset.univ (fun β ↦ J β α ω) (Finset.mem_univ α), hω,
                add_comm]
            dsimp only; rw [hsplit]
    rw [h1, h2]
  have hJ_int (β : Γ) : Integrable (fun ω ↦ (J β α ω : ℝ)) P :=
    (memLp_two_and_integral_coupling hI_meas hI_ind hJ_meas hα hcoup β).1
  have hJ_mul_eq (β : Γ) :
      π α * ∫ ω, (J β α ω : ℝ) ∂P = ∫ ω, (I α ω : ℝ) * (I β ω : ℝ) ∂P :=
    (memLp_two_and_integral_coupling hI_meas hI_ind hJ_meas hα hcoup β).2
  have hdiff_int (β : Γ) : Integrable (fun ω ↦ |(I β ω : ℝ) - (J β α ω : ℝ)|) P :=
    ((hI_int β).sub (hJ_int β)).abs
  have hpt (ω : Ω) :
      |g (W ω + 1) - g (Wstar ω + 1)| ≤
        c * ((I α ω : ℝ) +
          ∑ β ∈ ΓNeg α, |(I β ω : ℝ) - (J β α ω : ℝ)| +
          ∑ β ∈ ΓPos α, |(I β ω : ℝ) - (J β α ω : ℝ)| +
          ∑ β ∈ ΓZero α, |(I β ω : ℝ) - (J β α ω : ℝ)|) := by
    refine (abs_sub_le_mul_abs_sub_of_fwdDiff_le hg_diff (W ω + 1) (Wstar ω + 1)).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hc
    have hdiff_cast :
        ((W ω + 1 : ℕ) : ℝ) - ((Wstar ω + 1 : ℕ) : ℝ) =
          (∑ γ, (I γ ω : ℝ)) - ∑ β ∈ Finset.univ.erase α, (J β α ω : ℝ) := by
      dsimp only [W, Wstar]; push_cast; ring
    rw [hdiff_cast]
    exact abs_sub_sum_le_of_partition α (hpart_union α) (hpart_disj1 α) (hpart_disj2 α)
      (fun γ ↦ I γ ω) (fun β ↦ J β α ω)
  have hrhs_int : Integrable (fun ω ↦ c * ((I α ω : ℝ) +
      ∑ β ∈ ΓNeg α, |(I β ω : ℝ) - (J β α ω : ℝ)| +
      ∑ β ∈ ΓPos α, |(I β ω : ℝ) - (J β α ω : ℝ)| +
      ∑ β ∈ ΓZero α, |(I β ω : ℝ) - (J β α ω : ℝ)|)) P :=
    (((hI_int α).add (integrable_finsetSum (ΓNeg α) fun β _ ↦ hdiff_int β)).add
      (integrable_finsetSum (ΓPos α) fun β _ ↦ hdiff_int β)).add
      (integrable_finsetSum (ΓZero α) fun β _ ↦ hdiff_int β) |>.const_mul c
  have hint_le :
      |∫ ω, (g (W ω + 1) - g (Wstar ω + 1)) ∂P| ≤
        c * (π α +
          ∑ β ∈ ΓNeg α, ∫ ω, |(I β ω : ℝ) - (J β α ω : ℝ)| ∂P +
          ∑ β ∈ ΓPos α, ∫ ω, |(I β ω : ℝ) - (J β α ω : ℝ)| ∂P +
          ∑ β ∈ ΓZero α, ∫ ω, |(I β ω : ℝ) - (J β α ω : ℝ)| ∂P) := by
    refine abs_integral_le_integral_abs.trans <|
      (integral_mono (hW_int.sub hWstar_int).abs hrhs_int hpt).trans_eq ?_
    rw [integral_const_mul, integral_add, integral_add, integral_add,
      integral_finsetSum (ΓNeg α) fun β _ ↦ hdiff_int β,
      integral_finsetSum (ΓPos α) fun β _ ↦ hdiff_int β,
      integral_finsetSum (ΓZero α) fun β _ ↦ hdiff_int β]
    · exact hI_int α
    · exact integrable_finsetSum _ fun β _ ↦ hdiff_int β
    · exact (hI_int α).add (integrable_finsetSum _ fun β _ ↦ hdiff_int β)
    · exact integrable_finsetSum _ fun β _ ↦ hdiff_int β
    · exact ((hI_int α).add (integrable_finsetSum _ fun β _ ↦ hdiff_int β)).add
        (integrable_finsetSum _ fun β _ ↦ hdiff_int β)
    · exact integrable_finsetSum _ fun β _ ↦ hdiff_int β
  have hneg_term (β : Γ) (hβ : β ∈ ΓNeg α) :
      π α * ∫ ω, |(I β ω : ℝ) - (J β α ω : ℝ)| ∂P ≤
        |cov[fun ω ↦ (I α ω : ℝ), fun ω ↦ (I β ω : ℝ); P]| := by
    have hae : ∀ᵐ ω ∂P, |(I β ω : ℝ) - (J β α ω : ℝ)| = (I β ω : ℝ) - (J β α ω : ℝ) :=
      (hmono_neg β hβ).mono fun ω hω ↦ abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hω))
    rw [integral_congr_ae hae, integral_sub (hI_int β) (hJ_int β), mul_sub, hJ_mul_eq β]
    have hcov := covariance_eq_sub (hI_memLp α) (hI_memLp β)
    change cov[fun ω ↦ (I α ω : ℝ), fun ω ↦ (I β ω : ℝ); P] =
      ∫ ω, (I α ω : ℝ) * (I β ω : ℝ) ∂P - π α * π β at hcov
    rw [show π α * π β - ∫ ω, (I α ω : ℝ) * (I β ω : ℝ) ∂P =
      -cov[fun ω ↦ (I α ω : ℝ), fun ω ↦ (I β ω : ℝ); P] by linarith]
    exact neg_le_abs _
  have hpos_term (β : Γ) (hβ : β ∈ ΓPos α) :
      π α * ∫ ω, |(I β ω : ℝ) - (J β α ω : ℝ)| ∂P =
        cov[fun ω ↦ (I α ω : ℝ), fun ω ↦ (I β ω : ℝ); P] := by
    have hae : ∀ᵐ ω ∂P, |(I β ω : ℝ) - (J β α ω : ℝ)| = (J β α ω : ℝ) - (I β ω : ℝ) :=
      (hmono_pos β hβ).mono fun ω hω ↦
        abs_sub_comm (I β ω : ℝ) (J β α ω : ℝ) ▸
          abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hω))
    rw [integral_congr_ae hae, integral_sub (hJ_int β) (hI_int β), mul_sub, hJ_mul_eq β]
    exact (covariance_eq_sub (hI_memLp α) (hI_memLp β)).symm
  have hzero_term (β : Γ) :
      π α * ∫ ω, |(I β ω : ℝ) - (J β α ω : ℝ)| ∂P ≤
        π α * π β + ∫ ω, (I α ω : ℝ) * (I β ω : ℝ) ∂P := by
    have hle : ∫ ω, |(I β ω : ℝ) - (J β α ω : ℝ)| ∂P ≤
        ∫ ω, ((I β ω : ℝ) + (J β α ω : ℝ)) ∂P := by
      refine integral_mono (hdiff_int β) ((hI_int β).add (hJ_int β)) fun ω ↦ ?_
      have h1 : 0 ≤ (I β ω : ℝ) := Nat.cast_nonneg _
      have h2 : 0 ≤ (J β α ω : ℝ) := Nat.cast_nonneg _
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    rw [integral_add (hI_int β) (hJ_int β)] at hle
    calc π α * ∫ ω, |(I β ω : ℝ) - (J β α ω : ℝ)| ∂P
        ≤ π α * (π β + ∫ ω, (J β α ω : ℝ) ∂P) := mul_le_mul_of_nonneg_left hle hpi_nn
      _ = π α * π β + ∫ ω, (I α ω : ℝ) * (I β ω : ℝ) ∂P := by rw [mul_add, hJ_mul_eq β]
  rw [hIg_eq, ← mul_sub, ← integral_sub hW_int hWstar_int, abs_mul, abs_of_nonneg hpi_nn]
  calc π α * |∫ ω, (g (W ω + 1) - g (Wstar ω + 1)) ∂P|
      ≤ π α * (c * (π α +
          ∑ β ∈ ΓNeg α, ∫ ω, |(I β ω : ℝ) - (J β α ω : ℝ)| ∂P +
          ∑ β ∈ ΓPos α, ∫ ω, |(I β ω : ℝ) - (J β α ω : ℝ)| ∂P +
          ∑ β ∈ ΓZero α, ∫ ω, |(I β ω : ℝ) - (J β α ω : ℝ)| ∂P)) :=
        mul_le_mul_of_nonneg_left hint_le hpi_nn
    _ = c * (π α ^ 2 +
          (∑ β ∈ ΓNeg α, π α * ∫ ω, |(I β ω : ℝ) - (J β α ω : ℝ)| ∂P) +
          (∑ β ∈ ΓPos α, π α * ∫ ω, |(I β ω : ℝ) - (J β α ω : ℝ)| ∂P) +
          (∑ β ∈ ΓZero α, π α * ∫ ω, |(I β ω : ℝ) - (J β α ω : ℝ)| ∂P)) := by
        rw [mul_left_comm]; congr 1; simp only [mul_add, Finset.mul_sum]; ring
    _ ≤ c * (π α ^ 2 +
          ∑ β ∈ ΓNeg α, |cov[fun ω ↦ (I α ω : ℝ), fun ω ↦ (I β ω : ℝ); P]| +
          ∑ β ∈ ΓPos α, cov[fun ω ↦ (I α ω : ℝ), fun ω ↦ (I β ω : ℝ); P] +
          ∑ β ∈ ΓZero α, (π α * π β + ∫ ω, (I α ω : ℝ) * (I β ω : ℝ) ∂P)) := by
        refine mul_le_mul_of_nonneg_left ?_ hc
        exact add_le_add (add_le_add (add_le_add le_rfl (Finset.sum_le_sum hneg_term))
          (Finset.sum_le_sum fun β hβ ↦ (hpos_term β hβ).le))
          (Finset.sum_le_sum fun β _ ↦ hzero_term β)

private lemma abs_summand_le_of_monotoneCoupling {Ω Γ : Type*} [MeasurableSpace Ω] [Fintype Γ]
    [DecidableEq Γ] {P : Measure Ω} [IsProbabilityMeasure P] {I : Γ → Ω → ℕ}
    (hI_meas : ∀ α, Measurable (I α)) (hI_ind : ∀ α ω, I α ω = 0 ∨ I α ω = 1)
    {J : Γ → Γ → Ω → ℕ} (hJ_meas : ∀ α β, Measurable (J β α))
    (hcoupling : ∀ α, P {ω | I α ω = 1} ≠ 0 →
      P.map (fun ω β ↦ J β α ω) = (P[|{ω | I α ω = 1}]).map (fun ω β ↦ I β ω))
    {ΓNeg ΓPos ΓZero : Γ → Finset Γ}
    (hpart_union : ∀ α, ΓNeg α ∪ ΓPos α ∪ ΓZero α = Finset.univ.erase α)
    (hpart_disj1 : ∀ α, Disjoint (ΓNeg α) (ΓPos α))
    (hpart_disj2 : ∀ α, Disjoint (ΓNeg α ∪ ΓPos α) (ΓZero α))
    (hmono_neg : ∀ α, ∀ β ∈ ΓNeg α, ∀ᵐ ω ∂P, J β α ω ≤ I β ω)
    (hmono_pos : ∀ α, ∀ β ∈ ΓPos α, ∀ᵐ ω ∂P, I β ω ≤ J β α ω)
    {g : ℕ → ℝ} {M c : ℝ} (hc : 0 ≤ c) (hg_sup : ∀ k, |g k| ≤ M)
    (hg_diff : ∀ k, |g (k + 1) - g k| ≤ c) (α : Γ) :
    let π : Γ → ℝ := fun γ ↦ ∫ ω, (I γ ω : ℝ) ∂P
    let W : Ω → ℕ := fun ω ↦ ∑ γ, I γ ω
    |π α * ∫ ω, g (W ω + 1) ∂P - ∫ ω, (I α ω : ℝ) * g (W ω) ∂P| ≤
      c * (π α ^ 2 +
        ∑ β ∈ ΓNeg α, |cov[fun ω ↦ (I α ω : ℝ), fun ω ↦ (I β ω : ℝ); P]| +
        ∑ β ∈ ΓPos α, cov[fun ω ↦ (I α ω : ℝ), fun ω ↦ (I β ω : ℝ); P] +
        ∑ β ∈ ΓZero α, (π α * π β + ∫ ω, (I α ω : ℝ) * (I β ω : ℝ) ∂P)) := by
  intro π W
  by_cases hα : P {ω | I α ω = 1} = 0
  · have hI_memLp (γ : Γ) : MemLp (fun ω ↦ (I γ ω : ℝ)) 2 P :=
      memLp_two_natCast_of_indicator (hI_meas γ) (hI_ind γ)
    have hIα_ae : ∀ᵐ ω ∂P, I α ω = 0 := ae_eq_zero_of_measure_one_eq_zero (hI_ind α) hα
    have hpi_zero : π α = 0 := by
      rw [show π α = P.real {ω | I α ω = 1} from
        integral_natCast_eq_measureReal (hI_meas α) (hI_ind α), measureReal_def, hα,
        ENNReal.toReal_zero]
    have hIg_zero : ∫ ω, (I α ω : ℝ) * g (W ω) ∂P = 0 :=
      integral_eq_zero_of_ae (hIα_ae.mono fun ω hω ↦ by simp [hω])
    have hcov_zero (β : Γ) : cov[fun ω ↦ (I α ω : ℝ), fun ω ↦ (I β ω : ℝ); P] = 0 := by
      rw [covariance_eq_sub (hI_memLp α) (hI_memLp β)]
      have hprod_zero : ∫ ω, (I α ω : ℝ) * (I β ω : ℝ) ∂P = 0 :=
        integral_eq_zero_of_ae (hIα_ae.mono fun ω hω ↦ by simp [hω])
      change ∫ ω, (I α ω : ℝ) * (I β ω : ℝ) ∂P - π α * π β = 0
      rw [hprod_zero, hpi_zero, zero_mul, sub_zero]
    have hprod_zero (β : Γ) : ∫ ω, (I α ω : ℝ) * (I β ω : ℝ) ∂P = 0 :=
      integral_eq_zero_of_ae (hIα_ae.mono fun ω hω ↦ by simp [hω])
    simp [hpi_zero, hIg_zero, hcov_zero, hprod_zero]
  · exact abs_summand_le_of_pos hI_meas hI_ind hJ_meas hα (hcoupling α hα) hpart_union
      hpart_disj1 hpart_disj2 (hmono_neg α) (hmono_pos α) hc hg_sup hg_diff

/-- **Barbour–Holst–Janson Monotone Coupling Bound** (probability-scale `tvDist / 2` form):
if `W = ∑ α, I α` is a finite sum of measurable `{0, 1}` indicators with expectations
`π α = ∫ ω, (I α ω : ℝ) ∂P`, total mean `lam = ∑ α, π α`, conditioned couplings
`(J β α)_{β ∈ Γ}` distributed as `(I β)_{β ∈ Γ} ∣ (I α = 1)` whenever `P {ω | I α ω = 1} ≠ 0`,
and coordinatewise monotone partitions `Γ \ {α} = ΓNeg α ⊔ ΓPos α ⊔ ΓZero α`, then
`tvDist (P.map W) (poissonMeasure lam.toNNReal) / 2` is bounded by the magic-factor multiple of
the squared means, negative-monotone absolute covariances, positive-monotone covariances, and
unconstrained `ΓZero` second moments (with `(1 - exp (-0)) / 0 = 0` at `lam = 0`). -/
theorem tvDist_map_sum_indicator_poissonMeasure_div_two_le_of_monotoneCoupling
    {Ω Γ : Type*} [MeasurableSpace Ω] [Fintype Γ] [DecidableEq Γ]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {I : Γ → Ω → ℕ} (hI_meas : ∀ α, Measurable (I α))
    (hI_ind : ∀ α ω, I α ω = 0 ∨ I α ω = 1)
    {J : Γ → Γ → Ω → ℕ} (hJ_meas : ∀ α β, Measurable (J β α))
    (hcoupling : ∀ α, P {ω | I α ω = 1} ≠ 0 →
      P.map (fun ω β ↦ J β α ω) = (P[|{ω | I α ω = 1}]).map (fun ω β ↦ I β ω))
    {ΓNeg ΓPos ΓZero : Γ → Finset Γ}
    (hpart_union : ∀ α, ΓNeg α ∪ ΓPos α ∪ ΓZero α = Finset.univ.erase α)
    (hpart_disj1 : ∀ α, Disjoint (ΓNeg α) (ΓPos α))
    (hpart_disj2 : ∀ α, Disjoint (ΓNeg α ∪ ΓPos α) (ΓZero α))
    (hmono_neg : ∀ α, ∀ β ∈ ΓNeg α, ∀ᵐ ω ∂P, J β α ω ≤ I β ω)
    (hmono_pos : ∀ α, ∀ β ∈ ΓPos α, ∀ᵐ ω ∂P, I β ω ≤ J β α ω) :
    let π : Γ → ℝ := fun α ↦ ∫ ω, (I α ω : ℝ) ∂P
    let lam : ℝ := ∑ α, π α
    tvDist (P.map (fun ω ↦ ∑ α, I α ω)) (poissonMeasure lam.toNNReal) / 2 ≤
      ((1 - Real.exp (-lam)) / lam) *
        (∑ α, π α ^ 2 +
          ∑ α, ∑ β ∈ ΓNeg α, |cov[fun ω ↦ (I α ω : ℝ), fun ω ↦ (I β ω : ℝ); P]| +
          ∑ α, ∑ β ∈ ΓPos α, cov[fun ω ↦ (I α ω : ℝ), fun ω ↦ (I β ω : ℝ); P] +
          ∑ α, ∑ β ∈ ΓZero α, (π α * π β + ∫ ω, (I α ω : ℝ) * (I β ω : ℝ) ∂P)) := by
  intro π lam
  let W : Ω → ℕ := fun ω ↦ ∑ α, I α ω
  have hW_meas : Measurable W := Finset.measurable_sum Finset.univ fun α _ ↦ hI_meas α
  have hpi_nn (α : Γ) : 0 ≤ π α := integral_nonneg fun ω ↦ Nat.cast_nonneg _
  have hlam_nn : 0 ≤ lam := Finset.sum_nonneg fun α _ ↦ hpi_nn α
  rcases eq_or_lt_of_le hlam_nn with hlam0 | hlam_pos
  · have hpi_zero (α : Γ) : π α = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun β _ ↦ hpi_nn β).mp hlam0.symm α (Finset.mem_univ α)
    have hP_zero (α : Γ) : P {ω | I α ω = 1} = 0 := by
      have hm := integral_natCast_eq_measureReal (P := P) (hI_meas α) (hI_ind α)
      rw [show ∫ ω, (I α ω : ℝ) ∂P = π α from rfl, hpi_zero α] at hm
      exact (measureReal_eq_zero_iff (h := measure_ne_top P _)).mp hm.symm
    have hW_ae : W =ᵐ[P] fun _ ↦ 0 := by
      have hall : ∀ᵐ ω ∂P, ∀ α, I α ω = 0 :=
        ae_all_iff.mpr fun α ↦ ae_eq_zero_of_measure_one_eq_zero (hI_ind α) (hP_zero α)
      filter_upwards [hall] with ω hω using Finset.sum_eq_zero fun α _ ↦ hω α
    rw [Measure.map_congr hW_ae, Measure.map_const, measure_univ, one_smul, ← hlam0,
      Real.toNNReal_zero, tvDist_dirac_left, poissonMeasure_real_singleton]
    simp
  · let r : ℝ≥0 := lam.toNNReal
    have hr_coe : (r : ℝ) = lam := Real.coe_toNNReal lam hlam_nn
    have hr_ne : r ≠ 0 := NNReal.coe_ne_zero.mp (hr_coe ▸ hlam_pos.ne')
    have hmagic_nn : 0 ≤ (1 - Real.exp (-lam)) / lam :=
      div_nonneg (by linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hlam_nn)]) hlam_nn
    let μ : Measure ℕ := P.map W
    have _ : IsProbabilityMeasure μ :=
      ⟨by rw [Measure.map_apply hW_meas MeasurableSet.univ]; simp⟩
    have hint_W : Integrable (fun ω ↦ (W ω : ℝ)) P :=
      integrable_of_abs_le (measurable_from_nat.comp hW_meas) ⟨(Fintype.card Γ : ℝ), fun ω ↦ by
        rw [abs_of_nonneg (Nat.cast_nonneg _)]
        have hle : W ω ≤ ∑ _α : Γ, 1 := Finset.sum_le_sum fun α _ ↦ by
          rcases hI_ind α ω with h | h <;> simp [h]
        exact_mod_cast hle.trans_eq (by simp)⟩
    have hint_μ : Integrable (fun k : ℕ ↦ (k : ℝ)) μ :=
      (integrable_map_measure Measurable.of_discrete.aestronglyMeasurable
        hW_meas.aemeasurable).mpr hint_W
    let S : ℝ := ∑ α, π α ^ 2 +
      ∑ α, ∑ β ∈ ΓNeg α, |cov[fun ω ↦ (I α ω : ℝ), fun ω ↦ (I β ω : ℝ); P]| +
      ∑ α, ∑ β ∈ ΓPos α, cov[fun ω ↦ (I α ω : ℝ), fun ω ↦ (I β ω : ℝ); P] +
      ∑ α, ∑ β ∈ ΓZero α, (π α * π β + ∫ ω, (I α ω : ℝ) * (I β ω : ℝ) ∂P)
    suffices htv : tvDist μ (poissonMeasure r) ≤ 2 * (((1 - Real.exp (-lam)) / lam) * S) by
      linarith
    refine tvDist_poissonMeasure_le_of_forall_poissonSteinOp_le hr_ne hint_μ
      fun g hg_sup hg_diff ↦ ?_
    rw [hr_coe] at hg_sup hg_diff
    rw [integral_map hW_meas.aemeasurable Measurable.of_discrete.aestronglyMeasurable]
    let M : ℝ := min 1 (4 / Real.sqrt lam)
    have hM_nn : 0 ≤ M := (abs_nonneg _).trans (hg_sup 0)
    have hg1_int : Integrable (fun ω ↦ g (W ω + 1)) P :=
      integrable_of_abs_le (Measurable.of_discrete.comp (hW_meas.add_const 1))
        ⟨M, fun ω ↦ hg_sup (W ω + 1)⟩
    have hIg_int (α : Γ) : Integrable (fun ω ↦ (I α ω : ℝ) * g (W ω)) P :=
      integrable_of_abs_le
        ((measurable_from_nat.comp (hI_meas α)).mul (Measurable.of_discrete.comp hW_meas))
        ⟨M, fun ω ↦ by
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
          rcases hI_ind α ω with h0 | h1
          · simpa [h0] using hM_nn
          · rw [h1, Nat.cast_one, one_mul]; exact hg_sup (W ω)⟩
    have hexp_eq :
        ∫ ω, poissonSteinOp r g (W ω) ∂P =
          ∑ α, (π α * ∫ ω, g (W ω + 1) ∂P - ∫ ω, (I α ω : ℝ) * g (W ω) ∂P) := by
      have hpt (ω : Ω) :
          poissonSteinOp r g (W ω) =
            ∑ α, (π α * g (W ω + 1) - (I α ω : ℝ) * g (W ω)) := by
        rw [poissonSteinOp_apply, hr_coe, Finset.sum_sub_distrib, ← Finset.sum_mul,
          ← Finset.sum_mul]
        congr 1
        dsimp only [W]
        rw [Nat.cast_sum]
      simp_rw [hpt]
      rw [integral_finsetSum Finset.univ (f := fun α ω ↦ π α * g (W ω + 1) - (I α ω : ℝ) * g (W ω))
        fun α _ ↦ (hg1_int.const_mul (π α)).sub (hIg_int α)]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [integral_sub (hg1_int.const_mul (π α)) (hIg_int α), integral_const_mul]
    have hterm (α : Γ) :=
      abs_summand_le_of_monotoneCoupling hI_meas hI_ind hJ_meas hcoupling hpart_union hpart_disj1
        hpart_disj2 hmono_neg hmono_pos hmagic_nn hg_sup hg_diff α
    have hS_eq :
        (∑ α : Γ, ((1 - Real.exp (-lam)) / lam) * (π α ^ 2 +
          ∑ β ∈ ΓNeg α, |cov[fun ω ↦ (I α ω : ℝ), fun ω ↦ (I β ω : ℝ); P]| +
          ∑ β ∈ ΓPos α, cov[fun ω ↦ (I α ω : ℝ), fun ω ↦ (I β ω : ℝ); P] +
          ∑ β ∈ ΓZero α, (π α * π β + ∫ ω, (I α ω : ℝ) * (I β ω : ℝ) ∂P))) =
          ((1 - Real.exp (-lam)) / lam) * S := by
      rw [← Finset.mul_sum]
      simp only [Finset.sum_add_distrib, S]
    rw [hexp_eq]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun α _ ↦ hterm α).trans_eq hS_eq)

/-- **Barbour–Holst–Janson Monotone Coupling Bound** (signed-measure `tvDist` normalization):
total-variation distance `tvDist (P.map (fun ω ↦ ∑ α, I α ω)) (poissonMeasure lam.toNNReal)` is at
most twice the Barbour–Holst–Janson monotone-coupling bound. -/
theorem tvDist_map_sum_indicator_poissonMeasure_le_of_monotoneCoupling
    {Ω Γ : Type*} [MeasurableSpace Ω] [Fintype Γ] [DecidableEq Γ]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {I : Γ → Ω → ℕ} (hI_meas : ∀ α, Measurable (I α))
    (hI_ind : ∀ α ω, I α ω = 0 ∨ I α ω = 1)
    {J : Γ → Γ → Ω → ℕ} (hJ_meas : ∀ α β, Measurable (J β α))
    (hcoupling : ∀ α, P {ω | I α ω = 1} ≠ 0 →
      P.map (fun ω β ↦ J β α ω) = (P[|{ω | I α ω = 1}]).map (fun ω β ↦ I β ω))
    {ΓNeg ΓPos ΓZero : Γ → Finset Γ}
    (hpart_union : ∀ α, ΓNeg α ∪ ΓPos α ∪ ΓZero α = Finset.univ.erase α)
    (hpart_disj1 : ∀ α, Disjoint (ΓNeg α) (ΓPos α))
    (hpart_disj2 : ∀ α, Disjoint (ΓNeg α ∪ ΓPos α) (ΓZero α))
    (hmono_neg : ∀ α, ∀ β ∈ ΓNeg α, ∀ᵐ ω ∂P, J β α ω ≤ I β ω)
    (hmono_pos : ∀ α, ∀ β ∈ ΓPos α, ∀ᵐ ω ∂P, I β ω ≤ J β α ω) :
    let π : Γ → ℝ := fun α ↦ ∫ ω, (I α ω : ℝ) ∂P
    let lam : ℝ := ∑ α, π α
    tvDist (P.map (fun ω ↦ ∑ α, I α ω)) (poissonMeasure lam.toNNReal) ≤
      2 * (((1 - Real.exp (-lam)) / lam) *
        (∑ α, π α ^ 2 +
          ∑ α, ∑ β ∈ ΓNeg α, |cov[fun ω ↦ (I α ω : ℝ), fun ω ↦ (I β ω : ℝ); P]| +
          ∑ α, ∑ β ∈ ΓPos α, cov[fun ω ↦ (I α ω : ℝ), fun ω ↦ (I β ω : ℝ); P] +
          ∑ α, ∑ β ∈ ΓZero α, (π α * π β + ∫ ω, (I α ω : ℝ) * (I β ω : ℝ) ∂P))) := by
  have h := tvDist_map_sum_indicator_poissonMeasure_div_two_le_of_monotoneCoupling hI_meas hI_ind
    hJ_meas hcoupling hpart_union hpart_disj1 hpart_disj2 hmono_neg hmono_pos
  dsimp only at h ⊢
  linarith

private lemma bernoulli_pair_coupling :
    let p : unitInterval := ⟨1 / 2, by norm_num⟩
    let P : Measure (Fin 2 → Bool) := Measure.pi fun _ : Fin 2 ↦ Ber(true, false, p)
    let I : Fin 2 → (Fin 2 → Bool) → ℕ := fun α ω ↦ if ω α then 1 else 0
    let J : Fin 2 → Fin 2 → (Fin 2 → Bool) → ℕ := fun β α ω ↦ if β = α then 1 else I β ω
    (∀ α, P {ω | I α ω = 1} = (1 / 2 : ℝ≥0∞)) ∧
      (∀ α, P {ω | I α ω = 1} ≠ 0 →
        P.map (fun ω β ↦ J β α ω) = (P[|{ω | I α ω = 1}]).map (fun ω β ↦ I β ω)) := by
  intro p P I J
  have hp_coe : (unitInterval.toNNReal p : ℝ≥0∞) = 2⁻¹ := by
    rw [show (2⁻¹ : ℝ≥0∞) = ((2⁻¹ : ℝ≥0) : ℝ≥0∞) by norm_num, ENNReal.coe_inj]
    ext
    simp [p]
  have hber_true : Ber(true, false, p) {true} = 2⁻¹ := by
    rw [bernoulliMeasure_apply_of_mem_of_notMem p (measurableSet_singleton true) rfl (by simp)]
    exact hp_coe
  have hα_cases (α : Fin 2) : α = 0 ∨ α = 1 := by
    rw [Fin.ext_iff, Fin.ext_iff]
    simp only [Fin.val_zero, Fin.val_one]
    omega
  have hI_meas : ∀ α, Measurable (I α) := fun α ↦
    (Measurable.of_discrete (f := fun b : Bool ↦ if b then (1 : ℕ) else 0)).comp
      (measurable_pi_apply α)
  have hJ_meas : ∀ α β, Measurable (J β α) := fun α β ↦ by
    by_cases hβα : β = α
    · simp [J, hβα]
    · simp [J, hβα, hI_meas β]
  have hpi_eval (α : Fin 2) : P {ω | I α ω = 1} = (1 / 2 : ℝ≥0∞) := by
    have hset : {ω : Fin 2 → Bool | I α ω = 1} =
        Set.univ.pi fun β ↦ if β = α then {true} else Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ_pi]
      constructor
      · intro hω β
        by_cases hβα : β = α
        · subst hβα; cases hb : ω β <;> simp_all [I]
        · simp [hβα]
      · intro hω
        have hα := hω α
        simp only [↓reduceIte, Set.mem_singleton_iff] at hα
        simp [I, hα]
    rw [hset, Measure.pi_pi, Fin.prod_univ_two]
    rcases hα_cases α with rfl | rfl
    · simp [hp_coe]
    · simp [hp_coe]
  refine ⟨hpi_eval, fun α _ ↦ ?_⟩
  have hJvec : Measurable (fun ω β ↦ J β α ω) := measurable_pi_iff.mpr fun β ↦ hJ_meas α β
  have hIvec : Measurable (fun ω β ↦ I β ω) := measurable_pi_iff.mpr fun β ↦ hI_meas β
  have hEα_meas : MeasurableSet {ω : Fin 2 → Bool | I α ω = 1} :=
    hI_meas α (measurableSet_singleton 1)
  apply Measure.ext_of_singleton
  intro v
  rw [Measure.map_apply hJvec (measurableSet_singleton v),
    Measure.map_apply hIvec (measurableSet_singleton v),
    cond_apply hEα_meas, hpi_eval α]
  by_cases hv : v α = 1
  · let S : Fin 2 → Set Bool := fun β ↦
      if β = α then Set.univ else {b : Bool | (if b then (1 : ℕ) else 0) = v β}
    have hpre_J : (fun ω β ↦ J β α ω) ⁻¹' {v} = Set.univ.pi S := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ_pi, S]
      constructor
      · intro hω β
        by_cases hβα : β = α
        · simp [hβα]
        · have hβ := congrFun hω β
          simpa [J, hβα, I] using hβ
      · intro hω
        ext β
        by_cases hβα : β = α
        · subst hβα; simp [J, hv]
        · have hβ := hω β
          simpa [J, hβα, I] using hβ
    let T : Fin 2 → Set Bool := fun β ↦
      if β = α then {true} else {b : Bool | (if b then (1 : ℕ) else 0) = v β}
    have hpre_I : {ω | I α ω = 1} ∩ (fun ω β ↦ I β ω) ⁻¹' {v} = Set.univ.pi T := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff,
        Set.mem_univ_pi, T]
      constructor
      · rintro ⟨hα1, hω⟩ β
        by_cases hβα : β = α
        · subst hβα; cases hb : ω β <;> simp_all [I]
        · have hβ := congrFun hω β
          simpa [hβα, I] using hβ
      · intro hω
        have hαt : ω α = true := by simpa using hω α
        refine ⟨by simp [I, hαt], funext fun β ↦ ?_⟩
        by_cases hβα : β = α
        · subst hβα; simp [I, hαt, hv]
        · simpa [hβα, I] using hω β
    rw [hpre_J, hpre_I, Measure.pi_pi, Measure.pi_pi, Fin.prod_univ_two, Fin.prod_univ_two]
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    have hhalf_inv : (1 / 2 : ℝ≥0∞)⁻¹ * 2⁻¹ = 1 := by
      rw [one_div, inv_inv, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
    rcases hα_cases α with rfl | rfl
    · simp only [S, T, ↓reduceIte, h10, measure_univ, one_mul, hber_true, ← mul_assoc, hhalf_inv]
    · simp only [S, T, ↓reduceIte, h01, measure_univ, mul_one, hber_true]
      rw [mul_comm _ (2⁻¹ : ℝ≥0∞), ← mul_assoc, hhalf_inv, one_mul]
  · have hpre_J : (fun ω β ↦ J β α ω) ⁻¹' {v} = ∅ := by
      ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false,
        iff_false]
      intro hω
      have hval := congrFun hω α
      simp only [J, ↓reduceIte] at hval
      exact hv hval.symm
    have hpre_I : {ω | I α ω = 1} ∩ (fun ω β ↦ I β ω) ⁻¹' {v} = ∅ := by
      ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage,
        Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hα1, hω⟩
      have hval := congrFun hω α
      exact hv (hval.symm.trans hα1)
    simp [hpre_J, hpre_I]

/-- Positive witness for the Barbour–Holst–Janson monotone coupling bound on a pair of independent
fair-coin indicators on `Fin 2 → Bool`, showing `0 < tvDist / 2 ≤ (1 - exp (-1)) / 2`. -/
theorem tvDist_bernoulli_pair_monotoneCoupling_witness :
    let p : unitInterval := ⟨1 / 2, by norm_num⟩
    let P : Measure (Fin 2 → Bool) := Measure.pi fun _ : Fin 2 ↦ Ber(true, false, p)
    let I : Fin 2 → (Fin 2 → Bool) → ℕ := fun α ω ↦ if ω α then 1 else 0
    tvDist (P.map fun ω ↦ ∑ α : Fin 2, I α ω) (poissonMeasure 1) / 2 ≤
      (1 - Real.exp (-1)) / 2 ∧
      0 < tvDist (P.map fun ω ↦ ∑ α : Fin 2, I α ω) (poissonMeasure 1) / 2 := by
  intro p P I
  let J : Fin 2 → Fin 2 → (Fin 2 → Bool) → ℕ := fun β α ω ↦ if β = α then 1 else I β ω
  let ΓNeg : Fin 2 → Finset (Fin 2) := fun _ ↦ ∅
  let ΓPos : Fin 2 → Finset (Fin 2) := fun α ↦ Finset.univ.erase α
  let ΓZero : Fin 2 → Finset (Fin 2) := fun _ ↦ ∅
  have hI_meas : ∀ α, Measurable (I α) := fun α ↦
    (Measurable.of_discrete (f := fun b : Bool ↦ if b then (1 : ℕ) else 0)).comp
      (measurable_pi_apply α)
  have hI_ind : ∀ α ω, I α ω = 0 ∨ I α ω = 1 := fun α ω ↦ by cases ω α <;> simp [I]
  have hJ_meas : ∀ α β, Measurable (J β α) := fun α β ↦ by
    by_cases hβα : β = α
    · simp [J, hβα]
    · simp [J, hβα, hI_meas β]
  obtain ⟨hpi_eval, hcoupling⟩ := bernoulli_pair_coupling
  change ∀ α, P {ω | I α ω = 1} = (1 / 2 : ℝ≥0∞) at hpi_eval
  change ∀ α, P {ω | I α ω = 1} ≠ 0 →
      P.map (fun ω β ↦ J β α ω) = (P[|{ω | I α ω = 1}]).map (fun ω β ↦ I β ω) at hcoupling
  have hbound := tvDist_map_sum_indicator_poissonMeasure_div_two_le_of_monotoneCoupling
    hI_meas hI_ind hJ_meas hcoupling
    (ΓNeg := ΓNeg) (ΓPos := ΓPos) (ΓZero := ΓZero)
    (fun α ↦ by simp [ΓNeg, ΓPos, ΓZero])
    (fun α ↦ Finset.disjoint_empty_left _)
    (fun α ↦ Finset.disjoint_empty_right _)
    (fun α β hβ ↦ by simp [ΓNeg] at hβ)
    (fun α β hβ ↦ Filter.Eventually.of_forall fun ω ↦ by
      have hne : β ≠ α := (Finset.mem_erase.mp hβ).1
      simp [J, hne])
  have hpi_val (α : Fin 2) : ∫ ω, (I α ω : ℝ) ∂P = 1 / 2 := by
    rw [integral_natCast_eq_measureReal (hI_meas α) (hI_ind α), measureReal_def, hpi_eval α]
    norm_num
  have hlam_val : (∑ α : Fin 2, ∫ ω, (I α ω : ℝ) ∂P) = 1 := by
    rw [Fin.sum_univ_two, hpi_val, hpi_val]; norm_num
  have hI_indep : iIndepFun I P := by
    have hbase : iIndepFun (fun (α : Fin 2) (ω : Fin 2 → Bool) ↦ ω α) P :=
      iIndepFun_pi (X := fun _ ↦ (id : Bool → Bool)) fun _ ↦ aemeasurable_id
    exact hbase.comp (fun _ (b : Bool) ↦ if b then (1 : ℕ) else 0) fun _ ↦ .of_discrete
  have hcov_zero (α β : Fin 2) (hβα : β ∈ ΓPos α) :
      cov[fun ω ↦ (I α ω : ℝ), fun ω ↦ (I β ω : ℝ); P] = 0 := by
    have hne : α ≠ β := (Finset.mem_erase.mp hβα).1.symm
    have hind : IndepFun (fun ω ↦ (I α ω : ℝ)) (fun ω ↦ (I β ω : ℝ)) P :=
      (hI_indep.indepFun hne).comp measurable_from_nat measurable_from_nat
    exact hind.covariance_eq_zero (memLp_two_natCast_of_indicator (hI_meas α) (hI_ind α))
      (memLp_two_natCast_of_indicator (hI_meas β) (hI_ind β))
  have hcov_sum (α : Fin 2) :
      ∑ β ∈ ΓPos α, cov[fun ω ↦ (I α ω : ℝ), fun ω ↦ (I β ω : ℝ); P] = 0 :=
    Finset.sum_eq_zero fun β hβ ↦ hcov_zero α β hβ
  have hpos_tv : 0 < tvDist (P.map fun ω ↦ ∑ α : Fin 2, I α ω) (poissonMeasure 1) / 2 := by
    have hW_meas : Measurable (fun ω ↦ ∑ α : Fin 2, I α ω) :=
      Finset.measurable_sum Finset.univ fun α _ ↦ hI_meas α
    have _ : IsProbabilityMeasure (P.map fun ω ↦ ∑ α : Fin 2, I α ω) :=
      ⟨by rw [Measure.map_apply hW_meas MeasurableSet.univ]; simp⟩
    have hzero3 : (P.map fun ω ↦ ∑ α : Fin 2, I α ω).real {3} = 0 := by
      rw [measureReal_def, Measure.map_apply hW_meas (measurableSet_singleton 3)]
      have hempty : (fun ω ↦ ∑ α : Fin 2, I α ω) ⁻¹' {3} = ∅ := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false,
          Fin.sum_univ_two]
        rcases hI_ind 0 ω with h0 | h0 <;> rcases hI_ind 1 ω with h1 | h1 <;> omega
      rw [hempty, measure_empty, ENNReal.toReal_zero]
    have hpos3 : 0 < (poissonMeasure 1).real {3} := poissonMeasure_real_singleton_pos 3 zero_lt_one
    have hle := abs_measureReal_sub_le_tvDist (μ := P.map fun ω ↦ ∑ α : Fin 2, I α ω)
      (ν := poissonMeasure 1) (measurableSet_singleton 3)
    rw [hzero3, zero_sub, abs_neg, abs_of_pos hpos3] at hle
    linarith
  refine ⟨?_, hpos_tv⟩
  have hbound' :
      tvDist (P.map fun ω ↦ ∑ α : Fin 2, I α ω) (poissonMeasure (1 : ℝ).toNNReal) / 2 ≤
        ((1 - Real.exp (-1)) / 1) *
          (∑ α : Fin 2, (∫ ω, (I α ω : ℝ) ∂P) ^ 2 +
            ∑ α : Fin 2, ∑ β ∈ ΓNeg α, |cov[fun ω ↦ (I α ω : ℝ), fun ω ↦ (I β ω : ℝ); P]| +
            ∑ α : Fin 2, ∑ β ∈ ΓPos α, cov[fun ω ↦ (I α ω : ℝ), fun ω ↦ (I β ω : ℝ); P] +
            ∑ α : Fin 2, ∑ β ∈ ΓZero α,
              ((∫ ω, (I α ω : ℝ) ∂P) * (∫ ω, (I β ω : ℝ) ∂P) +
                ∫ ω, (I α ω : ℝ) * (I β ω : ℝ) ∂P)) := by
    simpa only [hlam_val] using hbound
  rw [Real.toNNReal_one] at hbound'
  have hinner :
      ((1 - Real.exp (-1)) / 1) *
        (∑ α : Fin 2, (∫ ω, (I α ω : ℝ) ∂P) ^ 2 +
          ∑ α : Fin 2, ∑ β ∈ ΓNeg α, |cov[fun ω ↦ (I α ω : ℝ), fun ω ↦ (I β ω : ℝ); P]| +
          ∑ α : Fin 2, ∑ β ∈ ΓPos α, cov[fun ω ↦ (I α ω : ℝ), fun ω ↦ (I β ω : ℝ); P] +
          ∑ α : Fin 2, ∑ β ∈ ΓZero α,
            ((∫ ω, (I α ω : ℝ) ∂P) * (∫ ω, (I β ω : ℝ) ∂P) +
              ∫ ω, (I α ω : ℝ) * (I β ω : ℝ) ∂P)) =
        (1 - Real.exp (-1)) / 2 := by
    simp only [ΓNeg, ΓZero, Finset.sum_empty, hcov_sum, Finset.sum_const_zero, add_zero]
    rw [Fin.sum_univ_two]
    simp only [hpi_val]
    ring
  exact hbound'.trans_eq hinner

/-- Negative sharpness witness: on `Bool` with fair coin `Bernoulli (1 / 2)` and complementary
indicators `I false ω = 1_{ω = true}` and `I true ω = 1_{ω = false}`, taking deterministic
couplings `J β α ω = 1_{β = α}` and placing the opposite index in `ΓPos α` satisfies the
conditional-law coupling equality and partition hypotheses, violates coordinatewise monotonicity on
`ΓPos`, makes the Barbour–Holst–Janson right-hand side vanish, and yields
`tvDist (P.map (fun ω ↦ ∑ α, I α ω)) (poissonMeasure 1) / 2 = 1 - exp (-1) > 0`. -/
theorem exists_not_tvDist_le_without_monotonicity :
    ∃ (P : Measure Bool) (_ : IsProbabilityMeasure P)
      (I : Bool → Bool → ℕ) (J : Bool → Bool → Bool → ℕ)
      (ΓNeg ΓPos ΓZero : Bool → Finset Bool),
      (∀ α, Measurable (I α)) ∧
      (∀ α ω, I α ω = 0 ∨ I α ω = 1) ∧
      (∀ α β, Measurable (J β α)) ∧
      (∀ α, P {ω | I α ω = 1} ≠ 0 →
        P.map (fun ω β ↦ J β α ω) = (P[|{ω | I α ω = 1}]).map (fun ω β ↦ I β ω)) ∧
      (∀ α, ΓNeg α ∪ ΓPos α ∪ ΓZero α = Finset.univ.erase α) ∧
      (∀ α, Disjoint (ΓNeg α) (ΓPos α)) ∧
      (∀ α, Disjoint (ΓNeg α ∪ ΓPos α) (ΓZero α)) ∧
      (∀ α, ∀ β ∈ ΓNeg α, ∀ᵐ ω ∂P, J β α ω ≤ I β ω) ∧
      (¬ ∀ α, ∀ β ∈ ΓPos α, ∀ᵐ ω ∂P, I β ω ≤ J β α ω) ∧
      let π : Bool → ℝ := fun α ↦ ∫ ω, (I α ω : ℝ) ∂P
      let lam : ℝ := ∑ α, π α
      ((1 - Real.exp (-lam)) / lam) *
        (∑ α, π α ^ 2 +
          ∑ α, ∑ β ∈ ΓNeg α, |cov[fun ω ↦ (I α ω : ℝ), fun ω ↦ (I β ω : ℝ); P]| +
          ∑ α, ∑ β ∈ ΓPos α, cov[fun ω ↦ (I α ω : ℝ), fun ω ↦ (I β ω : ℝ); P] +
          ∑ α, ∑ β ∈ ΓZero α, (π α * π β + ∫ ω, (I α ω : ℝ) * (I β ω : ℝ) ∂P)) = 0 ∧
      0 < 1 - Real.exp (-1) ∧
      tvDist (P.map (fun ω ↦ ∑ α, I α ω)) (poissonMeasure lam.toNNReal) / 2 =
        1 - Real.exp (-1) ∧
      ¬ (tvDist (P.map (fun ω ↦ ∑ α, I α ω)) (poissonMeasure lam.toNNReal) / 2 ≤
        ((1 - Real.exp (-lam)) / lam) *
          (∑ α, π α ^ 2 +
            ∑ α, ∑ β ∈ ΓNeg α, |cov[fun ω ↦ (I α ω : ℝ), fun ω ↦ (I β ω : ℝ); P]| +
            ∑ α, ∑ β ∈ ΓPos α, cov[fun ω ↦ (I α ω : ℝ), fun ω ↦ (I β ω : ℝ); P] +
            ∑ α, ∑ β ∈ ΓZero α, (π α * π β + ∫ ω, (I α ω : ℝ) * (I β ω : ℝ) ∂P))) := by
  let p : unitInterval := ⟨1 / 2, by norm_num⟩
  let P : Measure Bool := Ber(true, false, p)
  let I : Bool → Bool → ℕ := fun α ω ↦ if α then (if ω then 0 else 1) else (if ω then 1 else 0)
  let J : Bool → Bool → Bool → ℕ := fun β α _ ↦ if β = α then 1 else 0
  let ΓNeg : Bool → Finset Bool := fun _ ↦ ∅
  let ΓPos : Bool → Finset Bool := fun α ↦ Finset.univ.erase α
  let ΓZero : Bool → Finset Bool := fun _ ↦ ∅
  have hP_true : P {true} ≠ 0 := by
    rw [bernoulliMeasure_apply_of_mem_of_notMem p (measurableSet_singleton true) rfl (by simp)]
    intro h0
    have := congrArg (↑· : ℝ≥0 → ℝ) (ENNReal.coe_eq_zero.mp h0)
    norm_num [p] at this
  have hP_false : P {false} ≠ 0 := by
    rw [bernoulliMeasure_apply_of_notMem_of_mem p (measurableSet_singleton false) (by simp) rfl]
    intro h0
    have := congrArg (↑· : ℝ≥0 → ℝ) (ENNReal.coe_eq_zero.mp h0)
    simp [p, unitInterval.coe_symm_eq] at this
    norm_num at this
  refine ⟨P, inferInstance, I, J, ΓNeg, ΓPos, ΓZero,
    fun _ ↦ .of_discrete, fun α ω ↦ by cases α <;> cases ω <;> simp [I],
    fun _ _ ↦ .of_discrete, ?_, fun α ↦ by simp [ΓNeg, ΓPos, ΓZero],
    fun _ ↦ Finset.disjoint_empty_left _, fun _ ↦ Finset.disjoint_empty_right _,
    fun _ _ hβ ↦ by simp [ΓNeg] at hβ, ?_, ?_⟩
  · intro α _
    have hcond_dirac (b : Bool) (hb : P {b} ≠ 0) : P[|{b}] = Measure.dirac b := by
      ext s hs
      rw [cond_apply (measurableSet_singleton b)]
      by_cases hbs : b ∈ s
      · rw [Set.singleton_inter_of_mem hbs, ENNReal.inv_mul_cancel hb (measure_ne_top P {b}),
          Measure.dirac_apply' _ hs, Set.indicator_of_mem hbs, Pi.one_apply]
      · rw [Set.singleton_inter_of_notMem hbs, measure_empty, mul_zero,
          Measure.dirac_apply' _ hs, Set.indicator_of_notMem hbs]
    cases α with
    | false =>
      have hset : {ω : Bool | I false ω = 1} = {true} := by
        ext ω; cases ω <;> simp [I]
      rw [hset, hcond_dirac true hP_true, Measure.map_dirac' Measurable.of_discrete,
        show (fun ω β ↦ J β false ω) = fun _ ↦ (fun β ↦ if β = false then 1 else 0) from rfl,
        Measure.map_const, measure_univ, one_smul]
      congr 1; ext β; cases β <;> rfl
    | true =>
      have hset : {ω : Bool | I true ω = 1} = {false} := by
        ext ω; cases ω <;> simp [I]
      rw [hset, hcond_dirac false hP_false, Measure.map_dirac' Measurable.of_discrete,
        show (fun ω β ↦ J β true ω) = fun _ ↦ (fun β ↦ if β = true then 1 else 0) from rfl,
        Measure.map_const, measure_univ, one_smul]
      congr 1
  · intro hmono
    have hae := hmono false true (by simp [ΓPos])
    rw [ae_iff] at hae
    have hsub : ({false} : Set Bool) ⊆ {ω | ¬ I true ω ≤ J true false ω} := by
      intro ω hω
      simp only [Set.mem_singleton_iff] at hω
      subst hω
      simp [I, J]
    exact hP_false (measure_mono_null hsub hae)
  · have hpi_false : ∫ ω, (I false ω : ℝ) ∂P = 1 / 2 := by
      rw [integral_bernoulliMeasure]; norm_num [I, p]
    have hpi_true : ∫ ω, (I true ω : ℝ) ∂P = 1 / 2 := by
      rw [integral_bernoulliMeasure]; norm_num [I, p]
    have hlam_val : (∑ α : Bool, ∫ ω, (I α ω : ℝ) ∂P) = 1 := by
      rw [Fintype.sum_bool, hpi_false, hpi_true]; norm_num
    have hcov_ft : cov[fun ω ↦ (I false ω : ℝ), fun ω ↦ (I true ω : ℝ); P] = -1 / 4 := by
      rw [covariance_eq_sub
        (memLp_two_natCast_of_indicator .of_discrete (fun ω ↦ by cases ω <;> simp [I]))
        (memLp_two_natCast_of_indicator .of_discrete (fun ω ↦ by cases ω <;> simp [I]))]
      have hmul : ∫ ω, (I false ω : ℝ) * (I true ω : ℝ) ∂P = 0 :=
        integral_eq_zero_of_ae (Filter.Eventually.of_forall fun ω ↦ by cases ω <;> simp [I])
      change ∫ ω, (I false ω : ℝ) * (I true ω : ℝ) ∂P -
        (∫ ω, (I false ω : ℝ) ∂P) * (∫ ω, (I true ω : ℝ) ∂P) = -1 / 4
      rw [hmul, hpi_false, hpi_true]; norm_num
    have hcov_tf : cov[fun ω ↦ (I true ω : ℝ), fun ω ↦ (I false ω : ℝ); P] = -1 / 4 := by
      rw [covariance_comm]; exact hcov_ft
    have hinner_zero :
        (∑ α : Bool, (∫ ω, (I α ω : ℝ) ∂P) ^ 2 +
          ∑ α : Bool, ∑ β ∈ ΓNeg α, |cov[fun ω ↦ (I α ω : ℝ), fun ω ↦ (I β ω : ℝ); P]| +
          ∑ α : Bool, ∑ β ∈ ΓPos α, cov[fun ω ↦ (I α ω : ℝ), fun ω ↦ (I β ω : ℝ); P] +
          ∑ α : Bool, ∑ β ∈ ΓZero α,
            ((∫ ω, (I α ω : ℝ) ∂P) * (∫ ω, (I β ω : ℝ) ∂P) +
              ∫ ω, (I α ω : ℝ) * (I β ω : ℝ) ∂P)) = 0 := by
      simp only [ΓNeg, ΓZero, Finset.sum_empty, Finset.sum_const_zero, add_zero]
      have hgp_f : ΓPos false = {true} := by decide
      have hgp_t : ΓPos true = {false} := by decide
      rw [Fintype.sum_bool, Fintype.sum_bool, hgp_f, hgp_t]
      simp only [Finset.sum_singleton, hpi_false, hpi_true, hcov_ft, hcov_tf]
      norm_num
    have hrhs_zero :
        let π : Bool → ℝ := fun α ↦ ∫ ω, (I α ω : ℝ) ∂P
        let lam : ℝ := ∑ α, π α
        ((1 - Real.exp (-lam)) / lam) *
          (∑ α, π α ^ 2 +
            ∑ α, ∑ β ∈ ΓNeg α, |cov[fun ω ↦ (I α ω : ℝ), fun ω ↦ (I β ω : ℝ); P]| +
            ∑ α, ∑ β ∈ ΓPos α, cov[fun ω ↦ (I α ω : ℝ), fun ω ↦ (I β ω : ℝ); P] +
            ∑ α, ∑ β ∈ ΓZero α, (π α * π β + ∫ ω, (I α ω : ℝ) * (I β ω : ℝ) ∂P)) = 0 := by
      change _ * _ = 0
      rw [hinner_zero, mul_zero]
    have hlhs_eq :
        let π : Bool → ℝ := fun α ↦ ∫ ω, (I α ω : ℝ) ∂P
        let lam : ℝ := ∑ α, π α
        tvDist (P.map (fun ω ↦ ∑ α, I α ω)) (poissonMeasure lam.toNNReal) / 2 =
          1 - Real.exp (-1) := by
      change tvDist (P.map (fun ω ↦ ∑ α, I α ω))
          (poissonMeasure (∑ α : Bool, ∫ ω, (I α ω : ℝ) ∂P).toNNReal) / 2 = 1 - Real.exp (-1)
      rw [hlam_val, Real.toNNReal_one]
      have hW_const : (fun ω : Bool ↦ ∑ α : Bool, I α ω) = fun _ ↦ 1 := by
        ext ω; rw [Fintype.sum_bool]; cases ω <;> simp [I]
      rw [hW_const, Measure.map_const, measure_univ, one_smul, tvDist_dirac_left,
        poissonMeasure_real_singleton]
      simp [Nat.factorial_one]
    have hexp_pos : 0 < 1 - Real.exp (-1) := by
      linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)]
    refine ⟨hrhs_zero, hexp_pos, hlhs_eq, ?_⟩
    change ¬ (tvDist (P.map (fun ω ↦ ∑ α, I α ω))
        (poissonMeasure (∑ α : Bool, ∫ ω, (I α ω : ℝ) ∂P).toNNReal) / 2 ≤ _)
    rw [hrhs_zero, hlhs_eq]
    linarith

end MonotoneCoupling

end ProbabilityTheory
