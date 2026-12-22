module

public import PaperLib.Probability.StochasticDifferentialEquation.MonotoneCoercive

import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Basic
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Stopping
import PaperLib.Probability.StochasticDifferentialEquation.GlobalLipschitzPicard
import PaperLib.Probability.StochasticDifferentialEquation.OneSidedSDE
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import TauCeti.Probability.Process.HittingTime
import TauCeti.Probability.Process.StochasticInterval

/-!
# Khasminskii–Mao Monotone Coercive Existence and Uniqueness for Multivariate Itô SDEs

This module proves unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) the Khasminskii–Mao strong $L^2$ existence and pathwise uniqueness theorem (Mao 2007,
*Stochastic Differential Equations and Applications*, 2nd ed., Section 2.3, Theorem 2.3.6) on
finite horizons $[0, T]$ for non-autonomous multivariate Itô stochastic differential equations under
joint measurability, local Lipschitz continuity on bounded balls, and Khasminskii's one-sided
monotone growth condition, together with its matrix Frobenius formulation, global $[0, \infty)$
horizon patching, autonomous globally Lipschitz base case, and quadratic blow-up sharpness theorem.

## Main declarations

- Trajectory congruence (`namespace ProbabilityTheory`):
  `IsStrongItoSDESolutionOn.of_ae_forall_le_eq`.
- Khasminskii–Mao strong existence and pathwise uniqueness (`namespace ProbabilityTheory`):
  `exists_unique_isStrongItoSDESolutionOn_of_monotoneGrowth`,
  `exists_unique_isStrongItoSDESolutionOn_of_frobenius_monotoneGrowth`,
  `exists_unique_isStrongItoSDESolution_of_monotoneGrowth`.
- Positive base-case and sharpness counterexample (`namespace ProbabilityTheory`):
  `exists_isStrongItoSDESolution_of_globalLipschitz`,
  `not_exists_isStrongItoSDESolutionOn_quadratic_blowup`.

## References

- X. Mao, *Stochastic Differential Equations and Applications*, 2nd ed., Horwood Publishing,
  Chichester, 2007, Section 2.3, Theorem 2.3.6, pp. 58–61 (DOI: `10.1533/9780857099402`).
- R. Khasminskii, *Stochastic Stability of Differential Equations*, 2nd ed., Springer, Berlin,
  2012 (DOI: `10.1007/978-3-642-23280-0`).
* Tomás Caraballo, Macarena Gómez-Mármol, Ignacio Roldán, *A Stochastic Model of Intracellular
  Calcium Concentrations*, arXiv:2609.13213 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset Matrix TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology InnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Trajectory Congruence for Strong $L^2$ SDE Solutions (Standard Lean Axioms) -/

private lemma isStronglyPredictable_fst {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) : IsStronglyPredictable ℱ (fun (t : ℝ≥0) (_ : Ω) ↦ t) :=
  StronglyAdapted.isStronglyPredictable_of_continuous
    (fun _ ↦ stronglyMeasurable_const) (fun _ ↦ continuous_id)

private lemma isStronglyPredictable_ite_le_comp {Ω : Type*} {d : ℕ} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} (T : ℝ≥0)
    {g : ℝ≥0 → EuclideanSpace ℝ (Fin d) → ℝ} (hg : Measurable (Function.uncurry g))
    {U : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hU : IsStronglyPredictable ℱ U) :
    IsStronglyPredictable ℱ (fun s ω ↦ if s ≤ T then g s (U s ω) else 0) := by
  have ht : @Measurable (ℝ≥0 × Ω) ℝ≥0 ℱ.predictable _ Prod.fst :=
    (isStronglyPredictable_fst ℱ).measurable
  have hcomp : @Measurable (ℝ≥0 × Ω) ℝ ℱ.predictable _
      (fun p ↦ g p.1 (U p.1 p.2)) :=
    hg.comp (ht.prodMk hU.measurable)
  exact Measurable.stronglyMeasurable
    (Measurable.ite (ht measurableSet_Iic) hcomp measurable_const)

/-- **Trajectory and coefficient congruence on `[0, T]`**: if `V` is a strong $L^2$ solution of
`(f₁, σ₁)` on `[0, T]`, `U` is strongly predictable with `P`-almost surely continuous paths, each
`σ₂ k` is jointly measurable, and `P`-almost surely for all `t ≤ T` we have `U t = V t`,
`f₂ t (U t) = f₁ t (V t)`, and `σ₂ k t (U t) = σ₁ k t (V t)`, then `U` is a strong $L^2$ solution
of `(f₂, σ₂)` on `[0, T]`. -/
theorem IsStrongItoSDESolutionOn.of_ae_forall_le_eq
    {Ω : Type*} {d m : ℕ} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hB : IsFilteredIndepPreBrownian ℱ W P}
    (hcW : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {T : ℝ≥0}
    {f₁ f₂ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ₁ σ₂ : Fin m → ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {U₀ : Ω → EuclideanSpace ℝ (Fin d)}
    {V U : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hV : IsStrongItoSDESolutionOn hB T f₁ σ₁ U₀ V)
    (hU_pred : IsStronglyPredictable ℱ U)
    (hU_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ U t ω))
    (hσ₂_meas : ∀ k, Measurable (Function.uncurry (σ₂ k)))
    (heq : ∀ᵐ ω ∂P, ∀ t ≤ T, U t ω = V t ω ∧ f₂ t (U t ω) = f₁ t (V t ω) ∧
      ∀ k, σ₂ k t (U t ω) = σ₁ k t (V t ω)) :
    IsStrongItoSDESolutionOn hB T f₂ σ₂ U₀ U := by
  have := hB.isProbabilityMeasure
  have hσ₂_coord_meas (k : Fin m) (i : Fin d) :
      Measurable (Function.uncurry fun s x ↦ (σ₂ k s x).ofLp i) :=
    ((EuclideanSpace.proj i).continuous.measurable).comp (hσ₂_meas k)
  have hG_pred (k : Fin m) (i : Fin d) :
      IsStronglyPredictable ℱ (fun s ω ↦ if s ≤ T then (σ₂ k s (U s ω)).ofLp i else 0) :=
    isStronglyPredictable_ite_le_comp T (hσ₂_coord_meas k i) hU_pred
  have hH_ae (k : Fin m) (i : Fin d) (S : ℝ≥0) :
      ∀ᵐ ω ∂P, ∀ᵐ s ∂(nnvolume.restrict (Ioc 0 S)),
        (if s ≤ T then (σ₁ k s (V s ω)).ofLp i else 0) =
          (if s ≤ T then (σ₂ k s (U s ω)).ofLp i else 0) := by
    filter_upwards [heq] with ω hω
    exact .of_forall fun s ↦ by
      by_cases hsT : s ≤ T
      · simp only [hsT, ↓reduceIte, (hω s hsT).2.2 k]
      · simp [hsT]
  refine ⟨hV.stronglyMeasurable_init, hV.memLp_init, hU_pred, hU_cont, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    exact (hV.memLp ht).ae_eq (heq.mono fun ω hω ↦ (hω t ht).1.symm)
  · refine hV.memLp_timeMeasure.ae_eq ?_
    have hprod_ae : ∀ᵐ p : ℝ≥0 × Ω ∂((timeMeasure T).prod P), V p.1 p.2 = U p.1 p.2 := by
      have hmset : MeasurableSet {p : ℝ≥0 × Ω | V p.1 p.2 = U p.1 p.2} :=
        measurableSet_eq_fun (hV.isStronglyPredictable.measurable.mono ℱ.predictable_le_prod le_rfl)
          (hU_pred.measurable.mono ℱ.predictable_le_prod le_rfl)
      rw [Measure.ae_prod_iff_ae_ae hmset,
        show timeMeasure T = nnvolume.restrict (Ioc 0 T) by rw [nnvolume_def, timeMeasure_def]]
      refine (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ?_
      filter_upwards [heq] with ω hω using (hω s hs.2).1.symm
    exact hprod_ae
  · intro k i
    exact locallyBrownianIntegrable_iff_nat.mpr ⟨hG_pred k i, fun n ↦ by
      filter_upwards [(hV.locallyBrownianIntegrable_diff k i).ae_memLp, hH_ae k i n]
        with ω hω heq_ω
      have hm := hω n
      rw [← NNReal.coe_zero, Measure.comap_coe_nnreal_restrict_Ioc, ← nnvolume_def] at hm
      rw [← NNReal.coe_zero, ← NNReal.coe_natCast n,
        Measure.comap_coe_nnreal_restrict_Ioc, ← nnvolume_def]
      exact hm.ae_eq heq_ω⟩
  · intro i
    filter_upwards [hV.ae_integrableOn_drift i, heq] with ω hω heq_ω
    exact hω.congr_fun (fun s hs ↦ congrArg (fun v ↦ v.ofLp i) (heq_ω s hs).2.1.symm)
      measurableSet_Iic
  · intro t ht
    have hind (k : Fin m) (i : Fin d) :=
      (hB.coord_isFilteredPreBrownianReal k).localItoIntegral_congr_indist (hcW k)
        (hV.locallyBrownianIntegrable_diff k i) (hG_pred k i) (hH_ae k i)
    filter_upwards [hV.ae_eq_at ht, heq,
      ae_all_iff.mpr fun k ↦ ae_all_iff.mpr fun i ↦ (hind k i).ae_eq_eval t]
      with ω hVω heq_ω hind_ω i
    have hdrift_eq : (∫ s in Ioc 0 t, (f₁ s (V s ω)).ofLp i ∂nnvolume) =
        ∫ s in Ioc 0 t, (f₂ s (U s ω)).ofLp i ∂nnvolume :=
      setIntegral_congr_fun measurableSet_Ioc fun s hs ↦
        congrArg (fun v ↦ v.ofLp i) (heq_ω s (hs.2.trans ht)).2.1.symm
    have hdiff_eq :
        multiLocalItoIntegral hB
          (fun k s ω' ↦ if s ≤ T then (σ₁ k s (V s ω')).ofLp i else 0) t ω =
        multiLocalItoIntegral hB
          (fun k s ω' ↦ if s ≤ T then (σ₂ k s (U s ω')).ofLp i else 0) t ω := by
      simp only [multiLocalItoIntegral_apply]
      exact Finset.sum_congr rfl fun k _ ↦ hind_ω k i
    rw [(heq_ω t ht).1, hVω i, hdrift_eq, hdiff_eq]

/-! ### 2. Khasminskii–Mao Strong Existence and Pathwise Uniqueness (Standard Lean Axioms) -/

section KhasminskiiProofHelpers

private def radialClamp {d : ℕ} (R : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  if ‖x‖ ≤ R then x else (R / ‖x‖) • x

private lemma radialClamp_eq_self {d : ℕ} {R : ℝ} {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ ≤ R) :
    radialClamp R x = x := ite_eq_left hx

private lemma norm_radialClamp_le {d : ℕ} {R : ℝ} (hR : 0 ≤ R) (x : EuclideanSpace ℝ (Fin d)) :
    ‖radialClamp R x‖ ≤ R := by
  unfold radialClamp; split_ifs with hx
  · exact hx
  · have hpos : 0 < ‖x‖ := lt_of_le_of_lt hR (lt_of_not_ge hx)
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hR hpos.le), div_mul_cancel₀ _ hpos.ne']

private lemma norm_radialClamp_sub_le {d : ℕ} {R : ℝ} (hR : 0 ≤ R)
    (x y : EuclideanSpace ℝ (Fin d)) : ‖radialClamp R x - radialClamp R y‖ ≤ ‖x - y‖ := by
  have hsq_le : ‖radialClamp R x - radialClamp R y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
    have hcase : ∀ a b : EuclideanSpace ℝ (Fin d), ‖a‖ ≤ R → R < ‖b‖ →
        ‖a - (R / ‖b‖) • b‖ ^ 2 ≤ ‖a - b‖ ^ 2 := fun a b ha hb ↦ by
      have hbpos : 0 < ‖b‖ := lt_of_le_of_lt hR hb
      rw [norm_sub_sq_real, norm_sub_sq_real, norm_smul,
        Real.norm_of_nonneg (div_nonneg hR hbpos.le), div_mul_cancel₀ _ hbpos.ne', inner_smul_right]
      have h1 : ⟪a, b⟫_ℝ ≤ R * ‖b‖ :=
        (real_inner_le_norm a b).trans (mul_le_mul_of_nonneg_right ha hbpos.le)
      have hmul : (1 - R / ‖b‖) * ⟪a, b⟫_ℝ ≤ (1 - R / ‖b‖) * (R * ‖b‖) :=
        mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr ((div_le_one hbpos).mpr hb.le))
      have hsimp : (1 - R / ‖b‖) * (R * ‖b‖) = R * ‖b‖ - R ^ 2 := by field_simp [hbpos.ne']
      nlinarith [sq_nonneg (‖b‖ - R)]
    unfold radialClamp
    by_cases hx : ‖x‖ ≤ R <;> by_cases hy : ‖y‖ ≤ R
    · simp only [hx, hy, ↓reduceIte, le_rfl]
    · simpa only [hx, hy, ↓reduceIte] using hcase x y hx (lt_of_not_ge hy)
    · simp only [hx, hy, ↓reduceIte]; rw [norm_sub_rev, norm_sub_rev x y]
      exact hcase y x hy (lt_of_not_ge hx)
    · simp only [hx, hy, ↓reduceIte]
      have hxpos : 0 < ‖x‖ := lt_of_le_of_lt hR (lt_of_not_ge hx)
      have hypos : 0 < ‖y‖ := lt_of_le_of_lt hR (lt_of_not_ge hy)
      rw [norm_sub_sq_real, norm_sub_sq_real, norm_smul, norm_smul,
        Real.norm_of_nonneg (div_nonneg hR hxpos.le), Real.norm_of_nonneg (div_nonneg hR hypos.le),
        div_mul_cancel₀ _ hxpos.ne', div_mul_cancel₀ _ hypos.ne',
        inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      have hratio : R ^ 2 / (‖x‖ * ‖y‖) ≤ 1 :=
        (div_le_one (mul_pos hxpos hypos)).mpr (by nlinarith [lt_of_not_ge hx, lt_of_not_ge hy])
      have hprod : R / ‖x‖ * (R / ‖y‖) = R ^ 2 / (‖x‖ * ‖y‖) := by ring
      rw [← mul_assoc (R / ‖x‖), hprod]
      have h1 : (1 - R ^ 2 / (‖x‖ * ‖y‖)) * ⟪x, y⟫_ℝ ≤ (1 - R ^ 2 / (‖x‖ * ‖y‖)) * (‖x‖ * ‖y‖) :=
        mul_le_mul_of_nonneg_left (real_inner_le_norm x y) (sub_nonneg.mpr hratio)
      have h2 : (1 - R ^ 2 / (‖x‖ * ‖y‖)) * (‖x‖ * ‖y‖) = ‖x‖ * ‖y‖ - R ^ 2 := by
        field_simp [hxpos.ne', hypos.ne']
      nlinarith [sq_nonneg (‖x‖ - ‖y‖)]
  have h := Real.sqrt_le_sqrt hsq_le
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at h

private lemma continuous_radialClamp {d : ℕ} {R : ℝ} (hR : 0 ≤ R) :
    Continuous (radialClamp (d := d) R) :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun x y ↦ by
    simpa [dist_eq_norm] using norm_radialClamp_sub_le hR x y).continuous

private lemma colMat_frobNorm_sq {d m : ℕ} (v : Fin m → EuclideanSpace ℝ (Fin d)) :
    frobNorm (Matrix.of fun i k ↦ (v k).ofLp i) ^ 2 = ∑ k : Fin m, ‖v k‖ ^ 2 := by
  rw [frobNorm_sq, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [EuclideanSpace.norm_sq_eq]; exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs]

private lemma colMat_sub_frobNorm_sq {d m : ℕ} (u v : Fin m → EuclideanSpace ℝ (Fin d)) :
    frobNorm (Matrix.of (fun i k ↦ (u k).ofLp i) - Matrix.of (fun i k ↦ (v k).ofLp i)) ^ 2 =
      ∑ k : Fin m, ‖u k - v k‖ ^ 2 := by
  have heq : Matrix.of (fun i k ↦ (u k).ofLp i) - Matrix.of (fun i k ↦ (v k).ofLp i) =
      Matrix.of fun i k ↦ (u k - v k).ofLp i := by ext i k; rfl
  rw [heq, colMat_frobNorm_sq]

private lemma coe_untopA_min (t : ℝ≥0) (x : WithTop ℝ≥0) :
    ((min (t : WithTop ℝ≥0) x).untopA : WithTop ℝ≥0) = min (t : WithTop ℝ≥0) x := by
  cases x with
  | top => simp; rfl
  | coe a => rw [← WithTop.coe_min]; rfl

private lemma isMultiBrownianSDESolution_ambientNullAugmentation
    {Ω : Type*} {d m : ℕ} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hB : IsFilteredIndepPreBrownian ℱ W P}
    (hcW : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω)) {T : ℝ≥0}
    {b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σM : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ}
    {ξ : Ω → EuclideanSpace ℝ (Fin d)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : IsMultiBrownianSDESolution hB T b σM ξ X) :
    IsMultiBrownianSDESolution hB.ambientNullAugmentation T b σM ξ X := by
  have := hB.isProbabilityMeasure
  refine isMultiBrownianSDESolution_iff.mpr
    ⟨hX.isStronglyPredictable.mono
      (predictable_mono ((Filtration.ambientNullAugmentation P).le_closure ℱ)),
    hX.ae_continuous, hX.ae_integrableOn_drift,
    fun i k ↦ locallyBrownianIntegrable_mono ((Filtration.ambientNullAugmentation P).le_closure ℱ)
      (hX.locallyBrownianIntegrable_diff i k), fun i ↦ ?_⟩
  have haug (k : Fin m) :=
    (hB.coord_isFilteredPreBrownianReal k).localItoIntegral_ambientNullAugmentation_indist
      (hcW k) (hX.locallyBrownianIntegrable_diff i k)
  filter_upwards [hX.ae_eq_coord i, ae_all_iff.mpr haug] with ω hω hA t ht
  rw [hω t ht]; congr 1; simp only [multiLocalItoIntegral_apply]
  exact Finset.sum_congr rfl fun k _ ↦ (hA k t).symm

private lemma isMultiBrownianSDESolution_of_isStrongItoSDESolutionOn
    {Ω : Type*} {d m : ℕ} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hB : IsFilteredIndepPreBrownian ℱ W P}
    (hcW : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω)) {T : ℝ≥0}
    {f : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : Fin m → ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {U₀ : Ω → EuclideanSpace ℝ (Fin d)} {U : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hU : IsStrongItoSDESolutionOn hB T f σ U₀ U) :
    IsMultiBrownianSDESolution hB T f
      (fun s x ↦ if s ≤ T then Matrix.of fun i k ↦ (σ k s x).ofLp i else 0) U₀ U := by
  have hσ_eq (i : Fin d) (k : Fin m) :
      (fun s ω ↦ (if s ≤ T then Matrix.of fun i' k' ↦ (σ k' s (U s ω)).ofLp i' else 0) i k) =
        fun s ω ↦ if s ≤ T then (σ k s (U s ω)).ofLp i else 0 := by
    ext s ω; by_cases hs : s ≤ T <;> simp [hs]
  refine isMultiBrownianSDESolution_iff.mpr ⟨hU.isStronglyPredictable, hU.ae_continuous,
    hU.ae_integrableOn_drift,
    fun i k ↦ by rw [hσ_eq i k]; exact hU.locallyBrownianIntegrable_diff k i, fun i ↦ ?_⟩
  have hIic : ∀ t : ℝ≥0, nnvolume.restrict (Iic t) = nnvolume.restrict (Ioc 0 t) := fun t ↦ by
    rw [← Set.Icc_bot, ← restrict_Ioc_eq_restrict_Icc]; rfl
  filter_upwards [hU.ae_forall_le_eq hcW] with ω hω t ht
  rw [show (fun k s ω' ↦ (if s ≤ T then Matrix.of fun i' k' ↦ (σ k' s (U s ω')).ofLp i'
      else 0) i k) = fun k s ω' ↦ if s ≤ T then (σ k s (U s ω')).ofLp i else 0 by
    ext k s ω'; by_cases hs : s ≤ T <;> simp [hs], hIic t]
  exact hω t ht i

private lemma exists_everywhere_continuous_aug_euc
    {Ω : Type*} {d : ℕ} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hZ_pred : IsStronglyPredictable ℱ Z) (hZ_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ Z t ω)) :
    ∃ Zc : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d),
      StronglyAdapted (ℱ.ambientNullAugmentation P) Zc ∧
      (∀ ω, Continuous (fun t ↦ Zc t ω)) ∧ Z ≡ᵐ[P] Zc := by
  classical
  obtain ⟨N, hN_sub, hN_meas, hN_null⟩ := exists_measurable_superset_of_null hZ_cont
  let Zc : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) := fun t ω ↦ if ω ∈ Nᶜ then Z t ω else 0
  refine ⟨Zc, fun t ↦ ((hZ_pred.stronglyAdapted t).mono
      ((Filtration.ambientNullAugmentation P).le_closure ℱ t)).ite
      (ℱ.measurableSet_ambientNullAugmentation_of_null P t hN_meas hN_null).compl
      stronglyMeasurable_const, fun ω ↦ ?_, ?_⟩
  · by_cases hω : ω ∈ Nᶜ
    · simpa only [Zc, ite_eq_left hω] using show Continuous (fun t ↦ Z t ω) by
        by_contra hnc; exact hω (hN_sub hnc)
    · simpa only [Zc, ite_eq_right hω] using continuous_const
  · filter_upwards [compl_mem_ae_iff.mpr hN_null] with ω hω t
    exact (ite_eq_left hω).symm

private lemma hitting_norm_ge_props_euc
    {Ω : Type*} {d : ℕ} {mΩ : MeasurableSpace Ω} {𝒢 : Filtration ℝ≥0 mΩ}
    {Zc : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hZc_sa : StronglyAdapted 𝒢 Zc) (hZc_cont : ∀ ω, Continuous (fun t ↦ Zc t ω)) (R : ℝ) :
    let τ : Ω → WithTop ℝ≥0 := fun ω ↦ Function.hittingAfter (fun t ↦ ‖Zc t ω‖) (Set.Ici R) 0
    IsStoppingTime 𝒢 τ ∧
    (∀ ω (s : ℝ≥0), (s : WithTop ℝ≥0) < τ ω → ‖Zc s ω‖ < R) ∧
    (∀ ω (u : ℝ≥0), 0 < τ ω → (u : WithTop ℝ≥0) ≤ τ ω → ‖Zc u ω‖ ≤ R) ∧
    (∀ ω (T : ℝ≥0), τ ω ≤ (T : WithTop ℝ≥0) →
      R ≤ ‖stoppedProcess Zc (fun ω' ↦ min (T : WithTop ℝ≥0) (τ ω')) T ω‖) := by
  intro τ
  have hstop : IsStoppingTime 𝒢 τ :=
    (show Adapted 𝒢 (fun t ω ↦ ‖Zc t ω‖) from fun t ↦ (hZc_sa t).norm.measurable)
      |>.isStoppingTime_hittingAfter_of_isClosed (fun ω ↦ (hZc_cont ω).norm) isClosed_Ici 0
  have hlt : ∀ ω (s : ℝ≥0), (s : WithTop ℝ≥0) < τ ω → ‖Zc s ω‖ < R := fun ω s hs ↦ by
    by_contra hge
    exact not_lt_of_ge ((isClosed_Ici.hittingAfter_le_iff_of_isRightContinuous
      (X := fun t ω' ↦ ‖Zc t ω'‖) (hZc_cont ω).norm.isRightContinuous).mpr
      ⟨s, ⟨zero_le, le_rfl⟩, not_lt.mp hge⟩) hs
  have hle : ∀ ω (u : ℝ≥0), 0 < τ ω → (u : WithTop ℝ≥0) ≤ τ ω → ‖Zc u ω‖ ≤ R := fun ω u hpos hu ↦
    Continuous.le_of_le_hittingAfter_Ici (X := fun t ω ↦ ‖Zc t ω‖) ((hZc_cont ω).norm)
      zero_le (hlt ω 0 hpos).le hu
  have hhit : ∀ ω (T : ℝ≥0), τ ω ≤ (T : WithTop ℝ≥0) →
      R ≤ ‖stoppedProcess Zc (fun ω' ↦ min (T : WithTop ℝ≥0) (τ ω')) T ω‖ := by
    intro ω T hτT
    obtain ⟨v, hv, -, hRv⟩ := isClosed_Ici.exists_hittingAfter_eq_of_isRightContinuous
      (X := fun t ω' ↦ ‖Zc t ω'‖) (hZc_cont ω).norm.isRightContinuous
      (ne_top_of_le_ne_top WithTop.coe_ne_top hτT)
    have hvT : (v : WithTop ℝ≥0) ≤ (T : WithTop ℝ≥0) := hv ▸ hτT
    have hstop_eq : stoppedProcess Zc (fun ω' ↦ min (T : WithTop ℝ≥0) (τ ω')) T ω = Zc v ω := by
      dsimp only [stoppedProcess, τ]
      rw [hv, min_eq_right hvT, min_eq_right hvT]; rfl
    rw [hstop_eq]; exact Set.mem_Ici.mp hRv
  exact ⟨hstop, hlt, hle, hhit⟩

private lemma stopped_norm_sq_dom_integrable
    {Ω : Type*} {d : ℕ} {mΩ : MeasurableSpace Ω} {𝒢 : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    [IsProbabilityMeasure P]
    {U₀ : Ω → EuclideanSpace ℝ (Fin d)} {Un Uc : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {τ : Ω → WithTop ℝ≥0} {T : ℝ≥0} {R : ℝ} (hU₀_lp : MemLp U₀ 2 P)
    (hUc_sa : StronglyAdapted 𝒢 Uc) (hUc_cont : ∀ ω, Continuous (fun t ↦ Uc t ω))
    (hUc_ind : Un ≡ᵐ[P] Uc) (hU0 : Un 0 =ᵐ[P] U₀) (hτ_stop : IsStoppingTime 𝒢 τ)
    (hτ_le : ∀ ω (u : ℝ≥0), 0 < τ ω → (u : WithTop ℝ≥0) ≤ τ ω → ‖Uc u ω‖ ≤ R) :
    let Y := stoppedProcess Uc (fun ω' ↦ min (T : WithTop ℝ≥0) (τ ω'))
    (∀ᵐ ω ∂P, ∀ t : ℝ≥0, ‖Y t ω‖ ^ 2 ≤ ‖U₀ ω‖ ^ 2 + R ^ 2) ∧
    ∀ t : ℝ≥0, Integrable (fun ω ↦ ‖Y t ω‖ ^ 2) P := by
  intro Y
  have hY_dom : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ‖Y t ω‖ ^ 2 ≤ ‖U₀ ω‖ ^ 2 + R ^ 2 := by
    filter_upwards [hUc_ind, hU0] with ω hind h0 t
    let u := (min (t : WithTop ℝ≥0) (min (T : WithTop ℝ≥0) (τ ω))).untopA
    have hu_eq : (u : WithTop ℝ≥0) = min (t : WithTop ℝ≥0) (min (T : WithTop ℝ≥0) (τ ω)) :=
      coe_untopA_min t _
    change ‖Uc u ω‖ ^ 2 ≤ ‖U₀ ω‖ ^ 2 + R ^ 2
    rcases eq_or_lt_of_le (zero_le : (0 : WithTop ℝ≥0) ≤ τ ω) with hτ0 | hτpos
    · have hu0 : u = 0 := WithTop.coe_eq_zero.mp <| le_antisymm
        (hu_eq ▸ (min_le_right _ _).trans ((min_le_right _ _).trans hτ0.symm.le)) zero_le
      rw [hu0, ← hind 0, h0]; linarith [sq_nonneg R]
    · have hle := hτ_le ω u hτpos (hu_eq ▸ (min_le_right _ _).trans (min_le_right _ _))
      linarith [pow_le_pow_left₀ (norm_nonneg _) hle 2, sq_nonneg ‖U₀ ω‖]
  have hY_sa : StronglyAdapted 𝒢 Y :=
    StronglyAdapted.stoppedProcess hUc_sa hUc_cont ((isStoppingTime_const 𝒢 T).min hτ_stop)
  refine ⟨hY_dom, fun t ↦ (hU₀_lp.norm.integrable_sq.add (integrable_const _)).mono'
    (((hY_sa t).mono (𝒢.le t)).norm.pow 2).aestronglyMeasurable
    (hY_dom.mono fun ω hω ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hω t)⟩

private lemma uniform_origin_bounds_of_monotoneGrowth {d m : ℕ} {T : ℝ≥0}
    {f : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : Fin m → ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {K : ℝ}
    (hLip1 : ∃ L : ℝ, 0 ≤ L ∧ ∀ t ≤ T, ∀ x y, ‖x‖ ≤ (1 : ℕ) → ‖y‖ ≤ (1 : ℕ) →
      ‖f t x - f t y‖ ^ 2 + ∑ k, ‖σ k t x - σ k t y‖ ^ 2 ≤ L ^ 2 * ‖x - y‖ ^ 2)
    (hK : 0 ≤ K)
    (hMono : ∀ t ≤ T, ∀ x,
      ⟪x, f t x⟫_ℝ + (1 / 2) * ∑ k, ‖σ k t x‖ ^ 2 ≤ K * (1 + ‖x‖ ^ 2)) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ t ≤ T,
      ‖f t 0‖ ≤ C₀ ∧ frobNorm (Matrix.of fun i k ↦ (σ k t 0).ofLp i) ≤ C₀ := by
  obtain ⟨L₁, hL₁0, hL₁⟩ := hLip1
  refine ⟨max (2 * K + L₁) (Real.sqrt (2 * K)), by positivity, fun t ht ↦ ⟨?_, ?_⟩⟩
  · refine le_trans ?_ (le_max_left _ _)
    by_cases hf0 : f t 0 = 0
    · rw [hf0, norm_zero]; positivity
    · have hn0 : 0 < ‖f t 0‖ := norm_pos_iff.mpr hf0
      let v : EuclideanSpace ℝ (Fin d) := (‖f t 0‖⁻¹) • f t 0
      have hv_norm : ‖v‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn0.le), inv_mul_cancel₀ hn0.ne']
      have hmv := hMono t ht v
      have hinner_v : ⟪v, f t v⟫_ℝ ≤ 2 * K := by
        rw [hv_norm] at hmv
        linarith [Finset.sum_nonneg (s := Finset.univ) fun k _ ↦ sq_nonneg ‖σ k t v‖]
      have hlip_v := hL₁ t ht v 0 (by simp [hv_norm]) (by simp)
      have hf_diff_sq : ‖f t v - f t 0‖ ^ 2 ≤ L₁ ^ 2 := by
        rw [sub_zero, hv_norm, one_pow, mul_one] at hlip_v
        linarith [Finset.sum_nonneg (s := Finset.univ) fun k _ ↦ sq_nonneg ‖σ k t v - σ k t 0‖]
      have hf_diff : ‖f t v - f t 0‖ ≤ L₁ := by
        have h := Real.sqrt_le_sqrt hf_diff_sq
        rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hL₁0] at h
      have hinner_0 : ⟪v, f t 0⟫_ℝ = ‖f t 0‖ := by
        rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
          show ‖f t 0‖⁻¹ * ‖f t 0‖ ^ 2 = ‖f t 0‖ by field_simp [hn0.ne']]
      have hcs : ⟪v, f t 0 - f t v⟫_ℝ ≤ L₁ :=
        (real_inner_le_norm _ _).trans (by rw [hv_norm, one_mul, norm_sub_rev]; exact hf_diff)
      have hsplit : ⟪v, f t 0⟫_ℝ = ⟪v, f t v⟫_ℝ + ⟪v, f t 0 - f t v⟫_ℝ := by
        rw [inner_sub_right]; ring
      linarith
  · refine le_trans ?_ (le_max_right _ _)
    have hm0 := hMono t ht 0
    simp only [inner_zero_left, zero_add, norm_zero, zero_pow two_ne_zero, add_zero, mul_one] at hm0
    have hsq : frobNorm (Matrix.of fun i k ↦ (σ k t 0).ofLp i) ^ 2 ≤ 2 * K := by
      rw [colMat_frobNorm_sq]; linarith
    have h := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (frobNorm_nonneg _)] at h

private lemma isStronglyPredictable_lim_of_seq
    {Ω : Type*} {d : ℕ} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    (V : ℕ → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (hV : ∀ n, IsStronglyPredictable ℱ (V n)) :
    ∃ U : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d),
      IsStronglyPredictable ℱ U ∧
      ∀ t ω L, Tendsto (fun n ↦ V n t ω) atTop (𝓝 L) → U t ω = L := by
  classical
  let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  let Cset : Set (ℝ≥0 × Ω) :=
    ⋂ k : ℕ, ⋃ N : ℕ, ⋂ a ≥ N, ⋂ b ≥ N,
      {p : ℝ≥0 × Ω | ‖V a p.1 p.2 - V b p.1 p.2‖ ≤ 1 / ((k : ℝ) + 1)}
  have hCset_meas : MeasurableSet Cset :=
    MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun _ ↦
      MeasurableSet.iInter fun a ↦ MeasurableSet.iInter fun _ ↦
        MeasurableSet.iInter fun b ↦ MeasurableSet.iInter fun _ ↦
          measurableSet_le ((hV a).sub (hV b)).norm.measurable measurable_const
  have hCset_iff (p : ℝ≥0 × Ω) : p ∈ Cset ↔ CauchySeq (fun n ↦ V n p.1 p.2) := by
    rw [Metric.cauchySeq_iff]
    simp only [Cset, Set.mem_iInter, Set.mem_iUnion, Set.mem_ofPred_eq, dist_eq_norm]
    refine ⟨fun h ε hε ↦ ?_, fun h k ↦ ?_⟩
    · obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
      obtain ⟨N, hN⟩ := h k; exact ⟨N, fun a ha b hb ↦ (hN a ha b hb).trans_lt hk⟩
    · obtain ⟨N, hN⟩ := h (1 / ((k : ℝ) + 1)) (by positivity)
      exact ⟨N, fun a ha b hb ↦ (hN a ha b hb).le⟩
  let W : ℕ → ℝ≥0 × Ω → EuclideanSpace ℝ (Fin d) := fun n ↦ Cset.indicator (Function.uncurry (V n))
  let Uf : ℝ≥0 × Ω → EuclideanSpace ℝ (Fin d) := fun p ↦
    if p ∈ Cset then limUnder atTop (fun n ↦ V n p.1 p.2) else 0
  have hW_lim (p : ℝ≥0 × Ω) : Tendsto (fun n ↦ W n p) atTop (𝓝 (Uf p)) := by
    by_cases hp : p ∈ Cset
    · obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete ((hCset_iff p).mp hp)
      simpa only [W, Uf, Set.indicator_of_mem hp, Function.uncurry, hp, ↓reduceIte,
        hL.limUnder_eq] using hL
    · simpa only [W, Uf, Set.indicator_of_notMem hp, hp, ↓reduceIte] using tendsto_const_nhds
  have hUf_sm : StronglyMeasurable Uf :=
    stronglyMeasurable_of_tendsto atTop (fun n ↦ (hV n).indicator hCset_meas)
      (tendsto_pi_nhds.mpr hW_lim)
  refine ⟨fun t ω ↦ Uf (t, ω), hUf_sm, fun t ω L hL ↦ ?_⟩
  have hp : (t, ω) ∈ Cset := (hCset_iff (t, ω)).mpr hL.cauchySeq
  simp only [Uf, hp, ↓reduceIte, hL.limUnder_eq]

private lemma stopped_norm_sq_lyapunov_bound
    {Ω : Type*} {d m : ℕ} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredIndepPreBrownian ℱ W P)
    (hcW : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    (T : ℝ≥0)
    {b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σM : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ}
    {U₀ : Ω → EuclideanSpace ℝ (Fin d)}
    {Un Uc : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {τ : Ω → WithTop ℝ≥0} {R K Mσ : ℝ}
    (hR : 0 ≤ R) (hK : 0 ≤ K) (hMσ : 0 ≤ Mσ)
    (hU₀_lp : MemLp U₀ 2 P)
    (hUn : IsMultiBrownianSDESolution hB T b σM U₀ Un)
    (hUc_sa : StronglyAdapted (ℱ.ambientNullAugmentation P) Uc)
    (hUc_cont : ∀ ω, Continuous (fun t ↦ Uc t ω))
    (hUc_ind : Un ≡ᵐ[P] Uc)
    (hτ_stop : IsStoppingTime (ℱ.ambientNullAugmentation P) τ)
    (hτ_lt : ∀ ω (s : ℝ≥0), (s : WithTop ℝ≥0) < τ ω → ‖Uc s ω‖ < R)
    (hτ_le : ∀ ω (u : ℝ≥0), 0 < τ ω → (u : WithTop ℝ≥0) ≤ τ ω → ‖Uc u ω‖ ≤ R)
    (hσ_bdd : ∀ s ≤ T, ∀ x, ‖x‖ ≤ R → frobNorm (σM s x) ≤ Mσ)
    (hMono_ball : ∀ s ≤ T, ∀ x, ‖x‖ ≤ R →
      2 * ⟪x, b s x⟫_ℝ + frobNorm (σM s x) ^ 2 ≤ 2 * K * (1 + ‖x‖ ^ 2)) :
    ∀ t ≤ T, ∫ ω, ‖stoppedProcess Uc (fun ω' ↦ min (T : WithTop ℝ≥0) (τ ω')) t ω‖ ^ 2 ∂P ≤
      (1 + ∫ ω, ‖U₀ ω‖ ^ 2 ∂P) * Real.exp (2 * K * (T : ℝ)) := by
  have := hB.isProbabilityMeasure
  let 𝒢 := ℱ.ambientNullAugmentation P
  let hB' := hB.ambientNullAugmentation
  let ρ : Ω → WithTop ℝ≥0 := fun ω ↦ min (T : WithTop ℝ≥0) (τ ω)
  let Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) := stoppedProcess Uc ρ
  have hρ_stop : IsStoppingTime 𝒢 ρ := (isStoppingTime_const 𝒢 T).min hτ_stop
  have hY_cont (ω : Ω) : Continuous (fun t ↦ Y t ω) := continuous_stoppedProcess (hUc_cont ω) ρ
  have hY_sa : StronglyAdapted 𝒢 Y := StronglyAdapted.stoppedProcess hUc_sa hUc_cont hρ_stop
  obtain ⟨hY_dom, hY_int⟩ := stopped_norm_sq_dom_integrable hU₀_lp hUc_sa hUc_cont hUc_ind
    (hUn.zero_ae_eq hcW) hτ_stop hτ_le
  have hU₀_sq_int : Integrable (fun ω ↦ ‖U₀ ω‖ ^ 2) P := hU₀_lp.norm.integrable_sq
  have hdom_int : Integrable (fun ω ↦ ‖U₀ ω‖ ^ 2 + R ^ 2) P := hU₀_sq_int.add (integrable_const _)
  have hY_sm : StronglyMeasurable (fun z : ℝ≥0 × Ω ↦ ‖Y z.1 z.2‖ ^ 2) :=
    stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
      (fun ω ↦ (hY_cont ω).norm.pow 2) (fun t ↦ ((hY_sa t).mono (𝒢.le t)).norm.pow 2)
  have hY_prod_int (t : ℝ≥0) :
      Integrable (Function.uncurry fun s ω ↦ ‖Y s ω‖ ^ 2) ((timeMeasure t).prod P) :=
    ((integrable_const (1 : ℝ)).mul_prod hdom_int).mono' hY_sm.aestronglyMeasurable
      ((Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually hY_dom).mono fun z hz ↦ by
        rw [Function.uncurry_apply_pair, Real.norm_of_nonneg (sq_nonneg _), one_mul]; exact hz z.1)
  have hφ_cont : Continuous (fun r : ℝ ↦ 1 + ∫ ω, ‖Y r.toNNReal ω‖ ^ 2 ∂P) :=
    continuous_const.add <| MeasureTheory.continuous_of_dominated
      (F := fun (r : ℝ) ω ↦ ‖Y r.toNNReal ω‖ ^ 2) (bound := fun ω ↦ ‖U₀ ω‖ ^ 2 + R ^ 2)
      (fun r ↦ (hY_int r.toNNReal).aestronglyMeasurable)
      (fun r ↦ hY_dom.mono fun ω hω ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hω _)
      hdom_int (.of_forall fun ω ↦ ((hY_cont ω).norm.pow 2).comp continuous_real_toNNReal)
  let H (k : Fin m) (s : ℝ≥0) (ω : Ω) : ℝ :=
    2 * ∑ i : Fin d, (Un s ω).ofLp i * σM s (Un s ω) i k
  have hH_loc (k : Fin m) : LocallyBrownianIntegrable ℱ P (H k) := by
    have hterm (i : Fin d) :
        LocallyBrownianIntegrable ℱ P (fun s ω ↦ (Un s ω).ofLp i * σM s (Un s ω) i k) := by
      refine (hUn.locallyBrownianIntegrable_diff i k).mul_continuous_predictable ?_
        (hUn.ae_continuous.mono fun _ hcU ↦ (EuclideanSpace.proj i).continuous.comp hcU)
      let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
      exact (EuclideanSpace.proj i).continuous.comp_stronglyMeasurable hUn.isStronglyPredictable
    have hsum : ∀ s : Finset (Fin d),
        LocallyBrownianIntegrable ℱ P (fun t ω ↦ ∑ i ∈ s, (Un t ω).ofLp i * σM t (Un t ω) i k) :=
      fun s ↦ by
        classical
        induction s using Finset.induction_on with
        | empty =>
          simpa only [Finset.sum_empty] using
            (locallyBrownianIntegrable_const_iff (P := P)).mpr stronglyMeasurable_const
        | @insert a s h ih => simpa only [Finset.sum_insert h, Pi.add_apply] using (hterm a).add ih
    exact (hsum Finset.univ).const_mul 2
  let Hρ (k : Fin m) (s : ℝ≥0) (ω : Ω) : ℝ := if (s : WithTop ℝ≥0) ≤ ρ ω then H k s ω else 0
  have hHρ_bi (k : Fin m) : BrownianIntegrable 𝒢 P (Hρ k) := by
    have hpred :=
      ((locallyBrownianIntegrable_mono ((Filtration.ambientNullAugmentation P).le_closure ℱ)
        (hH_loc k)).isStronglyPredictable).ite_le hρ_stop
    refine ⟨hpred, fun S ↦ ?_⟩
    rw [← NNReal.coe_zero, Measure.comap_coe_nnreal_restrict_Ioc, ← timeMeasure_def]
    refine MemLp.of_bound (hpred.mono 𝒢.predictable_le_prod).aestronglyMeasurable (2 * R * Mσ) ?_
    have hne : ∀ᵐ z : ℝ≥0 × Ω ∂((timeMeasure S).prod P), (z.1 : WithTop ℝ≥0) ≠ ρ z.2 := by
      have hmeas : MeasurableSet {z : ℝ≥0 × Ω | (z.1 : WithTop ℝ≥0) = ρ z.2} :=
        measurableSet_eq_fun (WithTop.continuous_coe.measurable.comp measurable_fst)
          ((hρ_stop.measurable.mono hρ_stop.measurableSpace_le le_rfl).comp measurable_snd)
      rw [ae_iff]; simp only [not_not]; rw [Measure.prod_apply_symm hmeas]
      refine lintegral_eq_zero_of_ae_eq_zero (.of_forall fun ω ↦ ?_)
      change timeMeasure S {s : ℝ≥0 | (s : WithTop ℝ≥0) = ρ ω} = 0
      cases hρω : ρ ω with
      | top => rw [show {s : ℝ≥0 | (s : WithTop ℝ≥0) = ⊤} = ∅ by
          ext s; exact ⟨fun h ↦ WithTop.coe_ne_top h, False.elim⟩]; simp
      | coe u =>
        rw [timeMeasure_def, ← nnvolume_def]
        exact measure_mono_null (fun s (hs : (s : WithTop ℝ≥0) = (u : WithTop ℝ≥0)) ↦
          Set.mem_singleton_iff.mpr (WithTop.coe_inj.mp hs))
          (le_antisymm ((Measure.restrict_le_self _).trans_eq (measure_singleton u)) zero_le)
    filter_upwards [Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually hUc_ind, hne]
      with z hUz hnez
    change |if (z.1 : WithTop ℝ≥0) ≤ ρ z.2 then H k z.1 z.2 else 0| ≤ 2 * R * Mσ
    by_cases hle : (z.1 : WithTop ℝ≥0) ≤ ρ z.2
    · rw [ite_eq_left hle]
      have hlt : (z.1 : WithTop ℝ≥0) < ρ z.2 := lt_of_le_of_ne hle hnez
      have hzT : z.1 ≤ T := WithTop.coe_le_coe.mp (hlt.le.trans (min_le_left _ _))
      have hzR : ‖Un z.1 z.2‖ ≤ R := by
        rw [hUz z.1]; exact (hτ_lt z.2 z.1 (hlt.trans_le (min_le_right _ _))).le
      have hcs : |∑ i : Fin d, (Un z.1 z.2).ofLp i * σM z.1 (Un z.1 z.2) i k| ≤
          ‖Un z.1 z.2‖ * frobNorm (σM z.1 (Un z.1 z.2)) := by
        have hsq := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
          (fun i : Fin d ↦ (Un z.1 z.2).ofLp i) (fun i : Fin d ↦ σM z.1 (Un z.1 z.2) i k)
        have hv : ∑ i : Fin d, ((Un z.1 z.2).ofLp i) ^ 2 = ‖Un z.1 z.2‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          exact Finset.sum_congr rfl fun _ _ ↦ by rw [Real.norm_eq_abs, sq_abs]
        have hcol : ∑ i : Fin d, (σM z.1 (Un z.1 z.2) i k) ^ 2 ≤
            frobNorm (σM z.1 (Un z.1 z.2)) ^ 2 := by
          rw [frobNorm_sq]; exact Finset.sum_le_sum fun i _ ↦
            Finset.single_le_sum (fun j _ ↦ sq_nonneg (σM z.1 (Un z.1 z.2) i j)) (Finset.mem_univ k)
        have hprod : (∑ i : Fin d, (Un z.1 z.2).ofLp i * σM z.1 (Un z.1 z.2) i k) ^ 2 ≤
            (‖Un z.1 z.2‖ * frobNorm (σM z.1 (Un z.1 z.2))) ^ 2 := by
          rw [hv] at hsq
          exact hsq.trans (by rw [mul_pow]; exact mul_le_mul_of_nonneg_left hcol (sq_nonneg _))
        have hrt := Real.sqrt_le_sqrt hprod
        rwa [Real.sqrt_sq_eq_abs,
          Real.sqrt_sq (mul_nonneg (norm_nonneg _) (frobNorm_nonneg _))] at hrt
      have hσb := hσ_bdd z.1 hzT (Un z.1 z.2) hzR
      dsimp only [H]; rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      nlinarith [norm_nonneg (Un z.1 z.2), frobNorm_nonneg (σM z.1 (Un z.1 z.2))]
    · rw [ite_eq_right hle, abs_zero]; positivity
  have hstop_mart : stoppedProcess (multiLocalItoIntegral hB H) ρ ≡ᵐ[P] indepMultiIto hB' Hρ := by
    filter_upwards [ae_all_iff.mpr fun k ↦
      (hB.coord_isFilteredPreBrownianReal k).localItoIntegral_ambientNullAugmentation_indist
        (hcW k) (hH_loc k),
      ae_all_iff.mpr fun k ↦
      (hB'.coord_isFilteredPreBrownianReal k).stoppedProcess_localItoIntegral_eq_itoIntegral_indist
        (hcW k)
        (locallyBrownianIntegrable_mono ((Filtration.ambientNullAugmentation P).le_closure ℱ)
          (hH_loc k))
        hρ_stop (hHρ_bi k)] with ω haug hstop t
    simp only [stoppedProcess, multiLocalItoIntegral_apply, indepMultiIto_apply]
    exact Finset.sum_congr rfl fun k _ ↦
      (haug k (min (t : WithTop ℝ≥0) (ρ ω)).untopA).symm.trans (hstop k t)
  let φ (r : ℝ) : ℝ := 1 + ∫ ω, ‖Y r.toNNReal ω‖ ^ 2 ∂P
  have hgron : ∀ r ∈ Set.Icc (0 : ℝ) (T : ℝ),
      φ r ≤ (1 + ∫ ω, ‖U₀ ω‖ ^ 2 ∂P) + (2 * K) * ∫ s in (0 : ℝ)..r, φ s := by
    intro r hr
    let t : ℝ≥0 := r.toNNReal
    have htT : t ≤ T := Real.toNNReal_le_iff_le_coe.mpr hr.2
    have hpw : ∀ᵐ ω ∂P, 1 + ‖Y t ω‖ ^ 2 ≤ (1 + ‖U₀ ω‖ ^ 2) + indepMultiIto hB' Hρ t ω +
        (2 * K) * ∫ s in Set.Ioc 0 t, (1 + ‖Y s ω‖ ^ 2) ∂nnvolume := by
      filter_upwards [hUn.ito_norm_sq hcW, hUc_ind, hstop_mart,
        ae_all_iff.mpr hUn.ae_integrableOn_drift,
        ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun k ↦
          (hUn.locallyBrownianIntegrable_diff i k).ae_integrableOn_sq]
        with ω hito hind hmart hdb hσsq
      let v : ℝ≥0 := (min (t : WithTop ℝ≥0) (ρ ω)).untopA
      have hv_eq : (v : WithTop ℝ≥0) = min (t : WithTop ℝ≥0) (ρ ω) := coe_untopA_min t _
      have hvt : v ≤ t := WithTop.coe_le_coe.mp (hv_eq ▸ min_le_left _ _)
      have hvT : v ≤ T := hvt.trans htT
      have hito_v := hito v hvT
      have hY_v : Y t ω = Un v ω := (hind v).symm
      have hM_v : multiLocalItoIntegral hB H v ω = indepMultiIto hB' Hρ t ω := hmart t
      have hIic_Ioo : nnvolume.restrict (Set.Iic v) = nnvolume.restrict (Set.Ioo 0 v) := by
        rw [← Set.Icc_bot, ← restrict_Ioc_eq_restrict_Icc, ← restrict_Ioo_eq_restrict_Ioc]; rfl
      have hdrift_int : IntegrableOn (fun s ↦ 2 * ⟪Un s ω, b s (Un s ω)⟫_ℝ +
          ∑ i : Fin d, ∑ k : Fin m, (σM s (Un s ω) i k) ^ 2) (Set.Ioo 0 v) nnvolume := by
        have h1 : IntegrableOn (fun s ↦ 2 * ⟪Un s ω, b s (Un s ω)⟫_ℝ) (Set.Ioo 0 v) nnvolume := by
          have heq : (fun s ↦ 2 * ⟪Un s ω, b s (Un s ω)⟫_ℝ) =
              fun s ↦ ∑ i : Fin d, 2 * (Uc s ω).ofLp i * (b s (Un s ω)).ofLp i := by
            ext s; rw [PiLp.inner_apply, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ by simp [hind s, mul_comm, mul_assoc]
          rw [heq]; refine integrable_finsetSum Finset.univ fun i _ ↦ ?_
          have hc : Continuous (fun s ↦ 2 * (Uc s ω).ofLp i) :=
            continuous_const.mul ((EuclideanSpace.proj i).continuous.comp (hUc_cont ω))
          obtain ⟨C₁, hC₁⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := v)).exists_bound_of_continuousOn
            hc.continuousOn
          have hbi := (hdb i).mono_set (fun (_ : ℝ≥0) (hs : _ ∈ Set.Ioo 0 v) ↦ hs.2.le.trans hvT)
          exact (hbi.norm.const_mul C₁).mono' (hc.aestronglyMeasurable.mul hbi.aestronglyMeasurable)
            ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ by
              rw [Real.norm_eq_abs, abs_mul]
              exact mul_le_mul_of_nonneg_right
                (by simpa [Real.norm_eq_abs] using hC₁ s ⟨hs.1.le, hs.2.le⟩) (abs_nonneg _))
        exact h1.add (integrable_finsetSum Finset.univ fun i _ ↦
          integrable_finsetSum Finset.univ fun k _ ↦ (hσsq i k v).mono_set Set.Ioo_subset_Ioc_self)
      have hrhs_int : IntegrableOn (fun s ↦ 2 * K * (1 + ‖Y s ω‖ ^ 2)) (Set.Ioc 0 t) nnvolume :=
        ((continuous_const.mul (continuous_const.add ((hY_cont ω).norm.pow 2))).continuousOn
          |>.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
      have hmono_int : (∫ s in Set.Iic v, (2 * ⟪Un s ω, b s (Un s ω)⟫_ℝ +
            ∑ i : Fin d, ∑ k : Fin m, (σM s (Un s ω) i k) ^ 2) ∂nnvolume) ≤
          ∫ s in Set.Ioc 0 t, (2 * K * (1 + ‖Y s ω‖ ^ 2)) ∂nnvolume := by
        rw [hIic_Ioo]
        refine (setIntegral_mono_on hdrift_int
          (hrhs_int.mono_set fun s hs ↦ ⟨hs.1, hs.2.le.trans hvt⟩) measurableSet_Ioo
          fun s hs ↦ ?_).trans (setIntegral_mono_set hrhs_int (.of_forall fun _ ↦ by positivity)
            (.of_forall fun s hs ↦ ⟨hs.1, hs.2.le.trans hvt⟩))
        have hs_lt_ρ : (s : WithTop ℝ≥0) < ρ ω :=
          (WithTop.coe_lt_coe.mpr hs.2).trans_le (hv_eq ▸ min_le_right _ _)
        have hs_R : ‖Un s ω‖ ≤ R := by
          rw [hind s]; exact (hτ_lt ω s (hs_lt_ρ.trans_le (min_le_right _ _))).le
        have hYs : Y s ω = Un s ω := by rw [hind s]; exact stoppedProcess_eq_of_le hs_lt_ρ.le
        rw [hYs, ← frobNorm_sq]; exact hMono_ball s (hs.2.le.trans hvT) (Un s ω) hs_R
      rw [integral_const_mul] at hmono_int; rw [hM_v] at hito_v; rw [hY_v]; linarith
    have hint_lhs : Integrable (fun ω ↦ 1 + ‖Y t ω‖ ^ 2) P := (integrable_const 1).add (hY_int t)
    have hint_U₀ : Integrable (fun ω ↦ 1 + ‖U₀ ω‖ ^ 2) P := (integrable_const 1).add hU₀_sq_int
    have hint_mart : Integrable (indepMultiIto hB' Hρ t) P :=
      (hB'.martingale_indepMultiIto hcW hHρ_bi).integrable t
    have hprod_one_add : Integrable (Function.uncurry fun s ω ↦ 1 + ‖Y s ω‖ ^ 2)
        ((timeMeasure t).prod P) := (integrable_const 1).add (hY_prod_int t)
    have hint_iter : Integrable (fun ω ↦ ∫ s in Set.Ioc 0 t, (1 + ‖Y s ω‖ ^ 2) ∂nnvolume) P := by
      simpa only [timeMeasure_def, ← nnvolume_def, Function.uncurry_apply_pair] using
        hprod_one_add.integral_prod_right
    have hE := integral_mono_ae hint_lhs ((hint_U₀.add hint_mart).add (hint_iter.const_mul _)) hpw
    have hfub : ∫ ω, (∫ s in Set.Ioc 0 t, (1 + ‖Y s ω‖ ^ 2) ∂nnvolume) ∂P =
        ∫ s in (0 : ℝ)..r, φ s := by
      have h1 : ∫ ω, (∫ s in Set.Ioc 0 t, (1 + ‖Y s ω‖ ^ 2) ∂nnvolume) ∂P =
          ∫ s in Set.Ioc 0 t, (∫ ω, (1 + ‖Y s ω‖ ^ 2) ∂P) ∂nnvolume := by
        simpa only [timeMeasure_def, ← nnvolume_def, Function.uncurry_apply_pair] using
          (integral_integral_swap hprod_one_add).symm
      have hmap : (nnvolume.restrict (Set.Ioc 0 t)).map ((↑) : ℝ≥0 → ℝ) =
          volume.restrict (Set.Ioc (0 : ℝ) (t : ℝ)) := by
        rw [← show ((↑) : ℝ≥0 → ℝ) ⁻¹' Set.Ioc (0 : ℝ) (t : ℝ) = Set.Ioc 0 t by ext s; simp,
          ← Measure.restrict_map NNReal.continuous_coe.measurable measurableSet_Ioc,
          map_coe_nnvolume, Measure.restrict_restrict measurableSet_Ioc,
          Set.inter_eq_left.mpr fun (x : ℝ) (hx : x ∈ Set.Ioc (0 : ℝ) (t : ℝ)) ↦ hx.1.le]
      rw [h1, show r = (t : ℝ) from (Real.coe_toNNReal r hr.1).symm,
        intervalIntegral.integral_of_le t.coe_nonneg, ← hmap,
        integral_map NNReal.continuous_coe.aemeasurable hφ_cont.aestronglyMeasurable]
      exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by
        rw [integral_add (integrable_const 1) (hY_int s), integral_const, probReal_univ, one_smul]
        simp only [Real.toNNReal_coe]; rfl
    have hint12 : Integrable (fun ω ↦ (1 + ‖U₀ ω‖ ^ 2) + indepMultiIto hB' Hρ t ω) P :=
      hint_U₀.add hint_mart
    simp only [Pi.add_apply] at hE
    rw [integral_add (integrable_const 1) (hY_int t), integral_const, probReal_univ, one_smul,
      integral_add hint12 (hint_iter.const_mul (2 * K)), integral_add hint_U₀ hint_mart,
      integral_add (integrable_const 1) hU₀_sq_int, integral_const, probReal_univ, one_smul,
      hB'.integral_indepMultiIto_eq_zero hcW hHρ_bi t, add_zero, integral_const_mul, hfub] at hE
    exact hE
  have hG := gronwall_integral_le T.coe_nonneg (by positivity : 0 ≤ 2 * K)
    hφ_cont.continuousOn.integrableOn_Icc
    (fun _ _ ↦ add_nonneg zero_le_one (integral_nonneg fun _ ↦ sq_nonneg _)) hgron
  intro t ht
  have hGt := hG (t : ℝ) ⟨t.coe_nonneg, NNReal.coe_le_coe.mpr ht⟩
  simp only [Real.toNNReal_coe] at hGt
  change 1 + ∫ ω, ‖stoppedProcess Uc (fun ω' ↦ min (T : WithTop ℝ≥0) (τ ω')) t ω‖ ^ 2 ∂P ≤ _ at hGt
  have hexp := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr ht)
    (by positivity : 0 ≤ 2 * K))
  have h1_nn : (0 : ℝ) ≤ 1 + ∫ ω, ‖U₀ ω‖ ^ 2 ∂P :=
    add_nonneg zero_le_one (integral_nonneg fun _ ↦ sq_nonneg _)
  exact (le_add_of_nonneg_left zero_le_one).trans (hGt.trans (mul_le_mul_of_nonneg_left hexp h1_nn))

end KhasminskiiProofHelpers

/-- **Khasminskii–Mao Strong Existence and Uniqueness Theorem under Monotone Growth**
(X. Mao, *Stochastic Differential Equations and Applications*, 2nd ed., Horwood Publishing,
Chichester, 2007, Section 2.3, Theorem 2.3.6, pp. 58–61).

Let $W = (W^{(1)}, \dots, W^{(m)})$ be mutually independent continuous filtered Brownian motions on
$(\Omega, \mathcal{F}, (\mathcal{F}_t)_{t \ge 0}, P)$, let $T \ge 0$, and let
$f \colon [0, \infty) \times \mathbb{R}^d \to \mathbb{R}^d$ and
$\sigma_1, \dots, \sigma_m \colon [0, \infty) \times \mathbb{R}^d \to \mathbb{R}^d$ be jointly
measurable maps satisfying:
1. **Local Lipschitz condition**: for every integer $n \ge 1$, there exists $L_n \ge 0$ such that
   for all $t \in [0, T]$ and all $x, y \in \mathbb{R}^d$ with $\|x\| \le n$ and $\|y\| \le n$,
   $$\|f(t, x) - f(t, y)\|^2 + \sum_{k=1}^m \|\sigma_k(t, x) - \sigma_k(t, y)\|^2
     \le L_n^2 \|x - y\|^2;$$
2. **Monotone (coercive) condition**: there exists $K \ge 0$ such that for all $t \in [0, T]$ and
   all $x \in \mathbb{R}^d$,
   $$\langle x, f(t, x)\rangle + \frac{1}{2} \sum_{k=1}^m \|\sigma_k(t, x)\|^2
     \le K(1 + \|x\|^2).$$

Then for every $\mathcal{F}_0$-strongly measurable initial random vector $U_0 \in L^2(\Omega;
\mathbb{R}^d)$, there exists a strong $L^2$ solution $U$ on $[0, T]$ (`IsStrongItoSDESolutionOn`),
and any other strong $L^2$ solution $U'$ on $[0, T]$ starting from $U_0' = U_0$ $P$-a.s. satisfies
$P(\forall t \in [0, T],\; U'_t = U_t) = 1$. -/
theorem exists_unique_isStrongItoSDESolutionOn_of_monotoneGrowth
    {Ω : Type*} {d m : ℕ} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredIndepPreBrownian ℱ W P)
    (hcW : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    (T : ℝ≥0)
    {f : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : Fin m → ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {U₀ : Ω → EuclideanSpace ℝ (Fin d)} {K : ℝ}
    (hf_meas : Measurable (Function.uncurry f))
    (hσ_meas : ∀ k, Measurable (Function.uncurry (σ k)))
    (hLip : ∀ n : ℕ, 1 ≤ n → ∃ L : ℝ, 0 ≤ L ∧ ∀ t ≤ T, ∀ x y,
      ‖x‖ ≤ n → ‖y‖ ≤ n →
        ‖f t x - f t y‖ ^ 2 + ∑ k, ‖σ k t x - σ k t y‖ ^ 2 ≤ L ^ 2 * ‖x - y‖ ^ 2)
    (hK : 0 ≤ K)
    (hMono : ∀ t ≤ T, ∀ x,
      ⟪x, f t x⟫_ℝ + (1 / 2) * ∑ k, ‖σ k t x‖ ^ 2 ≤ K * (1 + ‖x‖ ^ 2))
    (hU₀_meas : StronglyMeasurable[ℱ 0] U₀)
    (hU₀_lp : MemLp U₀ 2 P) :
    ∃ U : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d),
      IsStrongItoSDESolutionOn hB T f σ U₀ U ∧
        ∀ (U₀' : Ω → EuclideanSpace ℝ (Fin d))
          (U' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)),
          U₀' =ᵐ[P] U₀ → IsStrongItoSDESolutionOn hB T f σ U₀' U' →
            ∀ᵐ ω ∂P, ∀ t ≤ T, U' t ω = U t ω := by
  have := hB.isProbabilityMeasure
  let 𝒢 := ℱ.ambientNullAugmentation P; let hB' := hB.ambientNullAugmentation
  obtain ⟨C₀, hC₀0, hC₀⟩ := uniform_origin_bounds_of_monotoneGrowth (hLip 1 le_rfl) hK hMono
  choose Lseq hLseq_nn hLseq using fun n : ℕ ↦ hLip (n + 1) (Nat.succ_pos n)
  let E := EuclideanSpace ℝ (Fin d)
  let σMat (t : ℝ≥0) (x : E) : Matrix (Fin d) (Fin m) ℝ := Matrix.of fun i k ↦ (σ k t x).ofLp i
  let fn (n : ℕ) (t : ℝ≥0) (x : E) := f t (radialClamp ((n + 1 : ℕ) : ℝ) x)
  let σn (n : ℕ) (t : ℝ≥0) (x : E) := σMat t (radialClamp ((n + 1 : ℕ) : ℝ) x)
  let σnT (n : ℕ) (t : ℝ≥0) (x : E) := if t ≤ T then σn n t x else 0
  have hfn_meas (n : ℕ) : Measurable (Function.uncurry (fn n)) :=
    hf_meas.comp (measurable_fst.prodMk
      ((continuous_radialClamp (by positivity : (0 : ℝ) ≤ (n + 1 : ℕ))).measurable.comp
        measurable_snd))
  have hσn_meas (n : ℕ) (i : Fin d) (k : Fin m) :
      Measurable (fun p : ℝ≥0 × E ↦ σn n p.1 p.2 i k) :=
    ((EuclideanSpace.proj i).continuous.measurable.comp (hσ_meas k)).comp (measurable_fst.prodMk
      ((continuous_radialClamp (by positivity : (0 : ℝ) ≤ (n + 1 : ℕ))).measurable.comp
        measurable_snd))
  have hfn_lip (n : ℕ) : ∀ s ≤ T, ∀ x y, ‖fn n s x - fn n s y‖ ≤ Lseq n * ‖x - y‖ := by
    intro s hs x y
    let R : ℝ := ((n + 1 : ℕ) : ℝ); have hR : 0 ≤ R := by positivity
    have h1 := hLseq n s hs (radialClamp R x) (radialClamp R y)
      (norm_radialClamp_le hR x) (norm_radialClamp_le hR y)
    have hsq : ‖fn n s x - fn n s y‖ ^ 2 ≤ (Lseq n * ‖x - y‖) ^ 2 := by
      have hrc := pow_le_pow_left₀ (norm_nonneg _) (norm_radialClamp_sub_le hR x y) 2
      have hmul := mul_le_mul_of_nonneg_left hrc (sq_nonneg (Lseq n))
      rw [mul_pow]; linarith [Finset.sum_nonneg (s := Finset.univ)
        fun k _ ↦ sq_nonneg ‖σ k s (radialClamp R x) - σ k s (radialClamp R y)‖]
    have h := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (mul_nonneg (hLseq_nn n) (norm_nonneg _))] at h
  have hσn_lip (n : ℕ) : ∀ s ≤ T, ∀ x y, frobNorm (σn n s x - σn n s y) ≤ Lseq n * ‖x - y‖ := by
    intro s hs x y
    let R : ℝ := ((n + 1 : ℕ) : ℝ); have hR : 0 ≤ R := by positivity
    have h1 := hLseq n s hs (radialClamp R x) (radialClamp R y)
      (norm_radialClamp_le hR x) (norm_radialClamp_le hR y)
    have hsq : frobNorm (σn n s x - σn n s y) ^ 2 ≤ (Lseq n * ‖x - y‖) ^ 2 := by
      rw [show σn n s x - σn n s y = Matrix.of (fun i k ↦ (σ k s (radialClamp R x)).ofLp i) -
        Matrix.of (fun i k ↦ (σ k s (radialClamp R y)).ofLp i) from rfl, colMat_sub_frobNorm_sq]
      have hrc := pow_le_pow_left₀ (norm_nonneg _) (norm_radialClamp_sub_le hR x y) 2
      have hmul := mul_le_mul_of_nonneg_left hrc (sq_nonneg (Lseq n))
      rw [mul_pow]; linarith [sq_nonneg ‖f s (radialClamp R x) - f s (radialClamp R y)‖]
    have h := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (frobNorm_nonneg _),
      Real.sqrt_sq (mul_nonneg (hLseq_nn n) (norm_nonneg _))] at h
  have hclamp0 (n : ℕ) : radialClamp ((n + 1 : ℕ) : ℝ) (0 : E) = 0 :=
    radialClamp_eq_self (by rw [norm_zero]; positivity)
  have hex_n (n : ℕ) : ∃ Un : ℝ≥0 → Ω → E,
      IsMultiBrownianSDESolution hB T (fn n) (σnT n) U₀ Un := by
    obtain ⟨Un, hUn, -, -⟩ := exists_isMultiBrownianSDESolution_of_lipschitz_on_Iic hB hcW T
      hU₀_meas hU₀_lp (hfn_meas n) (hσn_meas n) hC₀0 (hLseq_nn n)
      (fun s hs ↦ by simpa only [fn, hclamp0 n] using (hC₀ s hs).1)
      (fun s hs ↦ by simpa only [σn, σMat, hclamp0 n] using (hC₀ s hs).2)
      (hfn_lip n) (hσn_lip n)
    exact ⟨Un, hUn⟩
  choose Useq hUseq using hex_n
  choose Uc hUc_sa hUc_cont hUc_ind using fun n : ℕ ↦
    exists_everywhere_continuous_aug_euc (hUseq n).isStronglyPredictable (hUseq n).ae_continuous
  let τ : ℕ → Ω → WithTop ℝ≥0 := fun n ω ↦
    Function.hittingAfter (fun t ↦ ‖Uc n t ω‖) (Set.Ici ((n + 1 : ℕ) : ℝ)) 0
  have hτ_props (n : ℕ) := hitting_norm_ge_props_euc (hUc_sa n) (hUc_cont n) ((n + 1 : ℕ) : ℝ)
  have hconsist (n k : ℕ) (hnk : n ≤ k) :
      ∀ᵐ ω ∂P, ∀ t ≤ T, (t : WithTop ℝ≥0) ≤ τ n ω → Useq n t ω = Useq k t ω := by
    refine eq_ae_of_isMultiBrownianSDESolution_of_eq_on_stopped hB' hcW
      (isMultiBrownianSDESolution_ambientNullAugmentation hcW (hUseq n))
      (isMultiBrownianSDESolution_ambientNullAugmentation hcW (hUseq k))
      EventuallyEq.rfl (hτ_props n).1 (U := Set.univ) ?_ ?_
    · filter_upwards [hUc_ind n] with ω hind s hs hlt
      have hnorm : ‖Useq n s ω‖ ≤ ((n + 1 : ℕ) : ℝ) := by
        rw [hind s]; exact ((hτ_props n).2.1 ω s hlt).le
      have hnormk : ‖Useq n s ω‖ ≤ ((k + 1 : ℕ) : ℝ) :=
        hnorm.trans (by exact_mod_cast Nat.add_le_add_right hnk 1)
      refine ⟨Set.mem_univ _, Set.mem_univ _,
        by simp only [fn, radialClamp_eq_self hnorm, radialClamp_eq_self hnormk],
        by simp only [σnT, hs, ↓reduceIte, σn, radialClamp_eq_self hnorm,
          radialClamp_eq_self hnormk]⟩
    · refine ⟨Lseq k, hLseq_nn k, fun s hs x _ y _ ↦ ⟨?_, ?_⟩⟩
      · calc ⟪x - y, fn k s x - fn k s y⟫_ℝ
            ≤ ‖x - y‖ * ‖fn k s x - fn k s y‖ := real_inner_le_norm _ _
          _ ≤ ‖x - y‖ * (Lseq k * ‖x - y‖) :=
              mul_le_mul_of_nonneg_left (hfn_lip k s hs x y) (norm_nonneg _)
          _ = Lseq k * ‖x - y‖ ^ 2 := by ring
      · simpa only [σnT, hs, ↓reduceIte] using hσn_lip k s hs x y
  let C_lyap : ℝ := (1 + ∫ ω, ‖U₀ ω‖ ^ 2 ∂P) * Real.exp (2 * K * (T : ℝ))
  have hC_lyap_nn : 0 ≤ C_lyap :=
    mul_nonneg (add_nonneg zero_le_one (integral_nonneg fun _ ↦ sq_nonneg _)) (Real.exp_pos _).le
  have hlyap (n : ℕ) (t : ℝ≥0) (ht : t ≤ T) :
      ∫ ω, ‖stoppedProcess (Uc n) (fun ω' ↦ min (T : WithTop ℝ≥0) (τ n ω')) t ω‖ ^ 2 ∂P ≤
        C_lyap := by
    have hR : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by positivity
    refine stopped_norm_sq_lyapunov_bound hB hcW T hR hK
      (add_nonneg hC₀0 (mul_nonneg (hLseq_nn n) hR)) hU₀_lp (hUseq n) (hUc_sa n) (hUc_cont n)
      (hUc_ind n) (hτ_props n).1 (hτ_props n).2.1 (hτ_props n).2.2.1 ?_ ?_ t ht
    · intro s hs x hx
      have h0 : frobNorm (σnT n s 0) ≤ C₀ := by
        simpa only [σnT, hs, ↓reduceIte, σn, σMat, hclamp0 n] using (hC₀ s hs).2
      have hsub : frobNorm (σnT n s x - σnT n s 0) ≤ Lseq n * ‖x‖ := by
        simpa only [σnT, hs, ↓reduceIte, sub_zero] using hσn_lip n s hs x 0
      have htri := frobNorm_add_le (σnT n s 0) (σnT n s x - σnT n s 0)
      rw [add_sub_cancel] at htri; nlinarith [mul_le_mul_of_nonneg_left hx (hLseq_nn n)]
    · intro s hs x hx
      have h1 := hMono s hs x
      have hfnx : fn n s x = f s x := by simp only [fn, radialClamp_eq_self hx]
      have hσnx : frobNorm (σnT n s x) ^ 2 = ∑ k : Fin m, ‖σ k s x‖ ^ 2 := by
        simp only [σnT, hs, ↓reduceIte, σn, radialClamp_eq_self hx, σMat, colMat_frobNorm_sq]
      rw [hfnx, hσnx]; linarith
  -- Step 4: Non-explosion P(∀ n, τ n ≤ T) = 0
  have hno_explode : ∀ᵐ ω ∂P, ∃ N : ℕ, (T : WithTop ℝ≥0) < τ N ω := by
    have hnull : P {ω | ∀ n : ℕ, τ n ω ≤ (T : WithTop ℝ≥0)} = 0 := by
      refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) zero_le
      rw [zero_add]
      by_cases hε_top : ε = ⊤
      · subst hε_top; exact le_top
      have hε_pos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hε_top
      obtain ⟨N, hN⟩ := exists_nat_gt (Real.sqrt (C_lyap / ε.toReal))
      have hYN_int := (stopped_norm_sq_dom_integrable hU₀_lp (hUc_sa N) (hUc_cont N) (hUc_ind N)
        ((hUseq N).zero_ae_eq hcW) (hτ_props N).1 (hτ_props N).2.2.1 (T := T)).2 T
      have hsub : {ω | ∀ n : ℕ, τ n ω ≤ (T : WithTop ℝ≥0)} ⊆
          {ω | ((N + 1 : ℕ) : ℝ) ^ 2 ≤
            ‖stoppedProcess (Uc N) (fun ω' ↦ min (T : WithTop ℝ≥0) (τ N ω')) T ω‖ ^ 2} :=
        fun ω hω ↦ pow_le_pow_left₀ (by positivity) ((hτ_props N).2.2.2 ω T (hω N)) 2
      have hmark := mul_meas_ge_le_integral_of_nonneg (.of_forall fun _ ↦ sq_nonneg _)
        hYN_int (((N + 1 : ℕ) : ℝ) ^ 2)
      have hN_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
      have hreal : P.real {ω | ∀ n : ℕ, τ n ω ≤ (T : WithTop ℝ≥0)} ≤
          C_lyap / ((N + 1 : ℕ) : ℝ) ^ 2 := by
        rw [le_div_iff₀ (sq_pos_of_pos hN_pos), mul_comm]
        exact (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (sq_nonneg _)).trans
          (hmark.trans (hlyap N T le_rfl))
      have hN_sq : C_lyap / ε.toReal < ((N + 1 : ℕ) : ℝ) ^ 2 := by
        have hlt : Real.sqrt (C_lyap / ε.toReal) < ((N + 1 : ℕ) : ℝ) :=
          hN.trans (by exact_mod_cast Nat.lt_succ_self N)
        have hsq := pow_lt_pow_left₀ hlt (Real.sqrt_nonneg _) two_ne_zero
        rwa [Real.sq_sqrt (div_nonneg hC_lyap_nn hε_pos.le)] at hsq
      have hdiv_le : C_lyap / ((N + 1 : ℕ) : ℝ) ^ 2 ≤ ε.toReal := by
        rw [div_le_iff₀ (sq_pos_of_pos hN_pos)]; linarith [(div_lt_iff₀ hε_pos).mp hN_sq]
      calc P {ω | ∀ n : ℕ, τ n ω ≤ (T : WithTop ℝ≥0)}
          = ENNReal.ofReal (P.real {ω | ∀ n : ℕ, τ n ω ≤ (T : WithTop ℝ≥0)}) :=
            (ENNReal.ofReal_toReal (measure_ne_top P _)).symm
        _ ≤ ENNReal.ofReal ε.toReal := ENNReal.ofReal_le_ofReal (hreal.trans hdiv_le)
        _ = ε := ENNReal.ofReal_toReal hε_top
    rw [ae_iff]
    exact measure_mono_null (t := {ω | ∀ n : ℕ, τ n ω ≤ (T : WithTop ℝ≥0)})
      (fun ω hω n ↦ not_lt.mp (not_exists.mp hω n)) hnull
  let V : ℕ → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) :=
    fun n t ω ↦ if t ≤ T then Useq n t ω else Useq n T ω
  have hV_pred (n : ℕ) : IsStronglyPredictable ℱ (V n) := by
    classical
    let A : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) :=
      fun t ω ↦ if (t : WithTop ℝ≥0) ≤ (T : WithTop ℝ≥0) then Useq n t ω else 0
    let B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) := fun t ω ↦ if T < t then Useq n T ω else 0
    have hA : IsStronglyPredictable ℱ A :=
      (hUseq n).isStronglyPredictable.ite_le (isStoppingTime_const ℱ T)
    have hB_pred : IsStronglyPredictable ℱ B := by
      let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
      refine Measurable.stronglyMeasurable fun S hS ↦ ?_
      have hpre : Function.uncurry B ⁻¹' S =
          (Set.Ioi T ×ˢ (Useq n T ⁻¹' S)) ∪
            if (0 : EuclideanSpace ℝ (Fin d)) ∈ S then (Set.Ioi T ×ˢ Set.univ)ᶜ else ∅ := by
        ext ⟨t, ω⟩
        simp only [Set.mem_preimage, Function.uncurry, B, Set.mem_union, Set.mem_prod, Set.mem_Ioi]
        by_cases ht : T < t <;> by_cases h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ S <;> simp [ht, h0]
      rw [hpre]
      refine (measurableSet_predictable_Ioi_prod
        (((hUseq n).isStronglyPredictable.stronglyAdapted T).measurable hS)).union ?_
      by_cases h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ S
      · rw [ite_eq_left h0]; exact (measurableSet_predictable_Ioi_prod MeasurableSet.univ).compl
      · rw [ite_eq_right h0]; exact MeasurableSet.empty
    have hsum : V n = A + B := by
      ext t ω; simp only [Pi.add_apply, V, A, B, WithTop.coe_le_coe]
      by_cases ht : t ≤ T <;> simp [ht, not_lt.mpr, lt_of_not_ge]
    rw [hsum]; exact hA.add hB_pred
  obtain ⟨U, hU_pred, hU_lim⟩ := isStronglyPredictable_lim_of_seq V hV_pred
  have hconsist_all : ∀ᵐ ω ∂P, ∀ n k : ℕ, n ≤ k →
      ∀ t ≤ T, (t : WithTop ℝ≥0) ≤ τ n ω → Useq n t ω = Useq k t ω := by
    rw [ae_all_iff]; intro n; rw [ae_all_iff]; intro k
    by_cases hnk : n ≤ k
    · exact (hconsist n k hnk).mono fun ω hω _ ↦ hω
    · exact .of_forall fun _ h ↦ absurd h hnk
  have hstab : ∀ᵐ ω ∂P, ∃ N : ℕ, (T : WithTop ℝ≥0) < τ N ω ∧
      (∀ k ≥ N, ∀ t ≤ T, Useq k t ω = Useq N t ω ∧ (T : WithTop ℝ≥0) < τ k ω) ∧
      (∀ t : ℝ≥0, U t ω = V N t ω) ∧ Continuous (fun t ↦ U t ω) ∧
      (∀ t ≤ T, ‖U t ω‖ ≤ ((N + 1 : ℕ) : ℝ)) := by
    filter_upwards [hno_explode, hconsist_all, ae_all_iff.mpr hUc_ind,
      ae_all_iff.mpr fun n ↦ (hUseq n).ae_continuous] with ω ⟨N, hNT⟩ hcon hind hcont
    have hagree : ∀ k ≥ N, ∀ t ≤ T, Useq k t ω = Useq N t ω ∧ (T : WithTop ℝ≥0) < τ k ω := by
      intro k hk
      have heq_t : ∀ t ≤ T, Useq k t ω = Useq N t ω := fun t ht ↦
        (hcon N k hk t ht ((WithTop.coe_le_coe.mpr ht).trans hNT.le)).symm
      have hτk : (T : WithTop ℝ≥0) < τ k ω := by
        by_contra hle
        have hhit := (hτ_props k).2.2.2 ω T (not_lt.mp hle)
        let u := (min (T : WithTop ℝ≥0) (min (T : WithTop ℝ≥0) (τ k ω))).untopA
        have huT : u ≤ T := WithTop.coe_le_coe.mp (coe_untopA_min T _ ▸ min_le_left _ _)
        have hnorm_lt : ‖Uc k u ω‖ < ((N + 1 : ℕ) : ℝ) := by
          rw [← hind k u, heq_t u huT, hind N u]
          exact (hτ_props N).2.1 ω u ((WithTop.coe_le_coe.mpr huT).trans_lt hNT)
        have hle_Nk : ((N + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
          exact_mod_cast Nat.add_le_add_right hk 1
        change ((k + 1 : ℕ) : ℝ) ≤ ‖Uc k u ω‖ at hhit; linarith
      exact fun t ht ↦ ⟨heq_t t ht, hτk⟩
    have hUV : ∀ t : ℝ≥0, U t ω = V N t ω := fun t ↦ hU_lim t ω (V N t ω) <|
      tendsto_atTop_of_eventually_const (i₀ := N) fun k hk ↦ by
        dsimp only [V]; split_ifs with ht
        · exact (hagree k hk t ht).1
        · exact (hagree k hk T le_rfl).1
    have hUcont : Continuous (fun t ↦ U t ω) := by
      rw [show (fun t ↦ U t ω) = fun t ↦ Useq N (min t T) ω by
        ext t; rw [hUV t]; dsimp only [V]; split_ifs with ht <;> simp [ht, le_of_not_ge]]
      exact (hcont N).comp (continuous_id.min continuous_const)
    have hUnorm : ∀ t ≤ T, ‖U t ω‖ ≤ ((N + 1 : ℕ) : ℝ) := fun t ht ↦ by
      rw [hUV t]; simp only [V, ht, ↓reduceIte, hind N t]
      exact ((hτ_props N).2.1 ω t ((WithTop.coe_le_coe.mpr ht).trans_lt hNT)).le
    exact ⟨N, hNT, hagree, hUV, hUcont, hUnorm⟩
  have hU_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ U t ω) := hstab.mono fun _ ⟨_, _, _, _, hc, _⟩ ↦ hc
  have hU_enorm_bound (t : ℝ≥0) (ht : t ≤ T) :
      ∫⁻ ω, ‖U t ω‖ₑ ^ 2 ∂P ≤ ENNReal.ofReal C_lyap := by
    let g : ℕ → Ω → ℝ≥0∞ := fun n ω ↦
      ‖stoppedProcess (Uc n) (fun ω' ↦ min (T : WithTop ℝ≥0) (τ n ω')) t ω‖ₑ ^ 2
    have hg_meas (n : ℕ) : AEMeasurable (g n) P := by
      have hYN_sa := StronglyAdapted.stoppedProcess (hUc_sa n) (hUc_cont n)
        ((isStoppingTime_const 𝒢 T).min (hτ_props n).1)
      exact ((((hYN_sa t).mono (𝒢.le t)).eNorm).aemeasurable).pow_const 2
    have hlim_ae : ∀ᵐ ω ∂P, ‖U t ω‖ₑ ^ 2 = Filter.liminf (fun n ↦ g n ω) Filter.atTop := by
      filter_upwards [hstab, ae_all_iff.mpr hUc_ind] with ω ⟨N, _, hagree, hUV, _, _⟩ hind
      have hev : (fun k ↦ g k ω) =ᶠ[Filter.atTop] fun _ ↦ ‖U t ω‖ₑ ^ 2 := by
        refine Filter.eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩
        have ht_le : (t : WithTop ℝ≥0) ≤ min (T : WithTop ℝ≥0) (τ k ω) :=
          le_min (WithTop.coe_le_coe.mpr ht)
            ((WithTop.coe_le_coe.mpr ht).trans (hagree k hk t ht).2.le)
        have hst : stoppedProcess (Uc k) (fun ω' ↦ min (T : WithTop ℝ≥0) (τ k ω')) t ω = U t ω := by
          simp only [stoppedProcess, min_eq_left ht_le]; change Uc k t ω = U t ω
          rw [← hind k t, (hagree k hk t ht).1, hUV t]; simp [V, ht]
        simp only [g, hst]
      exact ((tendsto_const_nhds.congr' hev.symm).liminf_eq).symm
    have hg_le (n : ℕ) : ∫⁻ ω, g n ω ∂P ≤ ENNReal.ofReal C_lyap := by
      have hYN_int := (stopped_norm_sq_dom_integrable hU₀_lp (hUc_sa n) (hUc_cont n) (hUc_ind n)
        ((hUseq n).zero_ae_eq hcW) (hτ_props n).1 (hτ_props n).2.2.1 (T := T)).2 t
      have heq_ofReal : (∫⁻ ω, g n ω ∂P) = ENNReal.ofReal
          (∫ ω, ‖stoppedProcess (Uc n) (fun ω' ↦ min (T : WithTop ℝ≥0) (τ n ω')) t ω‖ ^ 2 ∂P) := by
        rw [ofReal_integral_eq_lintegral_ofReal hYN_int (.of_forall fun _ ↦ sq_nonneg _)]
        refine lintegral_congr fun ω ↦ ?_
        dsimp only [g]; rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
      rw [heq_ofReal]; exact ENNReal.ofReal_le_ofReal (hlyap n t ht)
    calc ∫⁻ ω, ‖U t ω‖ₑ ^ 2 ∂P
        = ∫⁻ ω, Filter.liminf (fun n ↦ g n ω) Filter.atTop ∂P := lintegral_congr_ae hlim_ae
      _ ≤ Filter.liminf (fun n ↦ ∫⁻ ω, g n ω ∂P) Filter.atTop := lintegral_liminf_le' hg_meas
      _ ≤ ENNReal.ofReal C_lyap :=
          Filter.liminf_le_of_frequently_le' (Filter.Eventually.of_forall hg_le).frequently
  have hU_memLp (t : ℝ≥0) (ht : t ≤ T) : MemLp (U t) 2 P := by
    rw [memLp_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num)
      ((hU_pred.stronglyAdapted t).mono (ℱ.le t)).aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
    exact (hU_enorm_bound t ht).trans_lt ENNReal.ofReal_lt_top
  have hU_memLp_prod : MemLp (Function.uncurry U) 2 ((timeMeasure T).prod P) := by
    rw [memLp_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num)
      (hU_pred.mono ℱ.predictable_le_prod).aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
    have hm : AEMeasurable (fun p : ℝ≥0 × Ω ↦ ‖Function.uncurry U p‖ₑ ^ 2)
        ((timeMeasure T).prod P) :=
      (((hU_pred.mono ℱ.predictable_le_prod).eNorm).aemeasurable).pow_const 2
    rw [lintegral_prod _ hm]
    have hle : (∫⁻ t, ∫⁻ ω, ‖U t ω‖ₑ ^ 2 ∂P ∂timeMeasure T) ≤
        ∫⁻ _t, ENNReal.ofReal C_lyap ∂timeMeasure T := by
      refine lintegral_mono_ae ?_
      rw [timeMeasure_def, ← nnvolume_def]
      exact (ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ hU_enorm_bound t ht.2
    exact hle.trans_lt (by
      rw [lintegral_const]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top (timeMeasure T) Set.univ))
  have hU_diff_lbi (k : Fin m) (i : Fin d) :
      LocallyBrownianIntegrable ℱ P (fun s ω ↦ if s ≤ T then (σ k s (U s ω)).ofLp i else 0) := by
    have hpred := isStronglyPredictable_ite_le_comp T (g := fun s x ↦ (σ k s x).ofLp i)
      (((EuclideanSpace.proj i).continuous.measurable).comp (hσ_meas k)) hU_pred
    refine locallyBrownianIntegrable_iff_nat.mpr ⟨hpred, fun M ↦ ?_⟩
    filter_upwards [hstab, ae_all_iff.mpr fun N ↦
      (hUseq N).locallyBrownianIntegrable_diff i k |>.ae_memLp] with ω
      ⟨N, _, _, hUV, _, hUnorm⟩ hmem
    have hm := hmem N M
    rw [← NNReal.coe_zero, Measure.comap_coe_nnreal_restrict_Ioc, ← nnvolume_def] at hm
    rw [← NNReal.coe_zero, ← NNReal.coe_natCast M,
      Measure.comap_coe_nnreal_restrict_Ioc, ← nnvolume_def]
    refine hm.ae_eq (.of_forall fun s ↦ ?_)
    by_cases hs : s ≤ T
    · have hUs : U s ω = Useq N s ω := (hUV s).trans (ite_eq_left hs)
      have hnorm : ‖Useq N s ω‖ ≤ ((N + 1 : ℕ) : ℝ) := hUs ▸ hUnorm s hs
      simp only [σnT, hs, ↓reduceIte, σn, σMat, radialClamp_eq_self hnorm, Matrix.of_apply, hUs]
    · simp [σnT, hs]
  have hU_drift_int (i : Fin d) :
      ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ (f s (U s ω)).ofLp i) (Set.Iic T) nnvolume := by
    filter_upwards [hstab, ae_all_iff.mpr fun N ↦ (hUseq N).ae_integrableOn_drift i] with ω
      ⟨N, _, _, hUV, _, hUnorm⟩ hint
    refine (hint N).congr_fun (fun s hs ↦ ?_) measurableSet_Iic
    have hUs : U s ω = Useq N s ω := (hUV s).trans (ite_eq_left hs)
    have hnorm : ‖Useq N s ω‖ ≤ ((N + 1 : ℕ) : ℝ) := hUs ▸ hUnorm s hs
    simp only [fn, radialClamp_eq_self hnorm, hUs]
  have hU_eq_at (t : ℝ≥0) (ht : t ≤ T) :
      ∀ᵐ ω ∂P, ∀ i : Fin d, (U t ω).ofLp i = (U₀ ω).ofLp i +
          (∫ s in Set.Ioc 0 t, (f s (U s ω)).ofLp i ∂nnvolume) +
          multiLocalItoIntegral hB
            (fun k s ω' ↦ if s ≤ T then (σ k s (U s ω')).ofLp i else 0) t ω := by
    have hloc (N : ℕ) (k : Fin m) (i : Fin d) :
        ∀ᵐ ω ∂P, (∀ s ∈ Set.Ioc 0 t,
            (if s ≤ T then (σ k s (U s ω)).ofLp i else 0) = σnT N s (Useq N s ω) i k) →
          (hB.coord_isFilteredPreBrownianReal k).localItoIntegral
            (fun s ω' ↦ if s ≤ T then (σ k s (U s ω')).ofLp i else 0) t ω =
          (hB.coord_isFilteredPreBrownianReal k).localItoIntegral
            (fun s ω' ↦ σnT N s (Useq N s ω') i k) t ω := by
      have hWk := hB.coord_isFilteredPreBrownianReal k
      have hH1 := hU_diff_lbi k i; have hH2 := (hUseq N).locallyBrownianIntegrable_diff i k
      filter_upwards [hWk.localItoIntegral_eq_zero_on_event_ae (hcW k) (hH1.sub hH2) t,
        (hWk.localItoIntegral_sub_indist (hcW k) hH1 hH2).ae_eq_eval t] with ω hloc0 hsub heq
      have h0 := hloc0 fun s hs ↦ sub_eq_zero.mpr (heq s hs)
      simp only [Pi.sub_apply] at hsub; linarith [hsub, h0]
    have hIic : nnvolume.restrict (Set.Iic t) = nnvolume.restrict (Set.Ioc 0 t) := by
      rw [← Set.Icc_bot, ← restrict_Ioc_eq_restrict_Icc]; rfl
    filter_upwards [hstab, ae_all_iff.mpr fun N ↦ ae_all_iff.mpr fun i ↦ (hUseq N).ae_eq_coord i,
      ae_all_iff.mpr fun N ↦ ae_all_iff.mpr fun k ↦ ae_all_iff.mpr fun i ↦ hloc N k i] with ω
      ⟨N, _, _, hUV, _, hUnorm⟩ hNeq hlocω i
    have hUt : U t ω = Useq N t ω := (hUV t).trans (ite_eq_left ht)
    have hdrift_eq : (∫ s in Set.Iic t, (fn N s (Useq N s ω)).ofLp i ∂nnvolume) =
        ∫ s in Set.Ioc 0 t, (f s (U s ω)).ofLp i ∂nnvolume := by
      rw [hIic]; refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
      have hsT : s ≤ T := hs.2.trans ht
      have hUs : U s ω = Useq N s ω := (hUV s).trans (ite_eq_left hsT)
      simp only [fn, radialClamp_eq_self (hUs ▸ hUnorm s hsT), hUs]
    have hdiff_eq :
        multiLocalItoIntegral hB (fun k s ω' ↦ σnT N s (Useq N s ω') i k) t ω =
        multiLocalItoIntegral hB
          (fun k s ω' ↦ if s ≤ T then (σ k s (U s ω')).ofLp i else 0) t ω := by
      simp only [multiLocalItoIntegral_apply]
      refine Finset.sum_congr rfl fun k _ ↦ (hlocω N k i fun s hs ↦ ?_).symm
      have hsT : s ≤ T := hs.2.trans ht
      have hUs : U s ω = Useq N s ω := (hUV s).trans (ite_eq_left hsT)
      simp only [σnT, hsT, ↓reduceIte, σn, σMat, radialClamp_eq_self (hUs ▸ hUnorm s hsT),
        Matrix.of_apply, hUs]
    rw [hUt, hNeq N i t ht, hdrift_eq, hdiff_eq]
  have hU_sol : IsStrongItoSDESolutionOn hB T f σ U₀ U :=
    ⟨hU₀_meas, hU₀_lp, hU_pred, hU_cont, hU_memLp, hU_memLp_prod, hU_diff_lbi, hU_drift_int,
      hU_eq_at⟩
  refine ⟨U, hU_sol, fun U₀' U' hU₀'_eq hU' ↦ ?_⟩
  let σMatT : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ :=
    fun t x ↦ if t ≤ T then σMat t x else 0
  have hU_multi := isMultiBrownianSDESolution_ambientNullAugmentation hcW
    (isMultiBrownianSDESolution_of_isStrongItoSDESolutionOn hcW hU_sol)
  have hU'_multi := isMultiBrownianSDESolution_ambientNullAugmentation hcW
    (isMultiBrownianSDESolution_of_isStrongItoSDESolutionOn hcW hU')
  obtain ⟨Uc1, hUc1_sa, hUc1_cont, hUc1_ind⟩ :=
    exists_everywhere_continuous_aug_euc hU_sol.isStronglyPredictable hU_sol.ae_continuous
  obtain ⟨Uc2, hUc2_sa, hUc2_cont, hUc2_ind⟩ :=
    exists_everywhere_continuous_aug_euc hU'.isStronglyPredictable hU'.ae_continuous
  let η1 (n : ℕ) (ω : Ω) :=
    Function.hittingAfter (fun t ↦ ‖Uc1 t ω‖) (Set.Ici ((n + 1 : ℕ) : ℝ)) 0
  let η2 (n : ℕ) (ω : Ω) :=
    Function.hittingAfter (fun t ↦ ‖Uc2 t ω‖) (Set.Ici ((n + 1 : ℕ) : ℝ)) 0
  have hη1_props (n : ℕ) := hitting_norm_ge_props_euc hUc1_sa hUc1_cont ((n + 1 : ℕ) : ℝ)
  have hη2_props (n : ℕ) := hitting_norm_ge_props_euc hUc2_sa hUc2_cont ((n + 1 : ℕ) : ℝ)
  have heq_n (n : ℕ) :
      ∀ᵐ ω ∂P, ∀ t ≤ T, (t : WithTop ℝ≥0) ≤ min (η1 n ω) (η2 n ω) → U' t ω = U t ω := by
    refine eq_ae_of_isMultiBrownianSDESolution_of_eq_on_stopped hB' hcW hU'_multi hU_multi
      hU₀'_eq ((hη1_props n).1.min (hη2_props n).1)
      (U := Metric.closedBall 0 ((n + 1 : ℕ) : ℝ)) ?_ ?_
    · filter_upwards [hUc1_ind, hUc2_ind] with ω hind1 hind2 s _ hlt
      refine ⟨?_, ?_, rfl, rfl⟩
      · rw [Metric.mem_closedBall, dist_zero_right, hind2 s]
        exact ((hη2_props n).2.1 ω s (hlt.trans_le (min_le_right _ _))).le
      · rw [Metric.mem_closedBall, dist_zero_right, hind1 s]
        exact ((hη1_props n).2.1 ω s (hlt.trans_le (min_le_left _ _))).le
    · refine ⟨Lseq n, hLseq_nn n, fun s hs x hx y hy ↦ ⟨?_, ?_⟩⟩
      · rw [Metric.mem_closedBall, dist_zero_right] at hx hy
        have h1 := hLseq n s hs x y hx hy
        have hsq : ‖f s x - f s y‖ ^ 2 ≤ (Lseq n * ‖x - y‖) ^ 2 := by
          rw [mul_pow]
          linarith [Finset.sum_nonneg (s := Finset.univ) fun k _ ↦ sq_nonneg ‖σ k s x - σ k s y‖]
        have hnorm_le : ‖f s x - f s y‖ ≤ Lseq n * ‖x - y‖ := by
          have := Real.sqrt_le_sqrt hsq
          rwa [Real.sqrt_sq (norm_nonneg _),
            Real.sqrt_sq (mul_nonneg (hLseq_nn n) (norm_nonneg _))] at this
        calc ⟪x - y, f s x - f s y⟫_ℝ
            ≤ ‖x - y‖ * ‖f s x - f s y‖ := real_inner_le_norm _ _
          _ ≤ ‖x - y‖ * (Lseq n * ‖x - y‖) := mul_le_mul_of_nonneg_left hnorm_le (norm_nonneg _)
          _ = Lseq n * ‖x - y‖ ^ 2 := by ring
      · rw [Metric.mem_closedBall, dist_zero_right] at hx hy
        have h1 := hLseq n s hs x y hx hy
        have hsq : frobNorm (σMatT s x - σMatT s y) ^ 2 ≤ (Lseq n * ‖x - y‖) ^ 2 := by
          simp only [σMatT, hs, ↓reduceIte, σMat, colMat_sub_frobNorm_sq]
          rw [mul_pow]; linarith [sq_nonneg ‖f s x - f s y‖]
        have := Real.sqrt_le_sqrt hsq
        rwa [Real.sqrt_sq (frobNorm_nonneg _),
          Real.sqrt_sq (mul_nonneg (hLseq_nn n) (norm_nonneg _))] at this
  filter_upwards [ae_all_iff.mpr heq_n] with ω heq t ht
  obtain ⟨C1, hC1⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_bound_of_continuousOn
    (hUc1_cont ω).continuousOn
  obtain ⟨C2, hC2⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_bound_of_continuousOn
    (hUc2_cont ω).continuousOn
  obtain ⟨n, hn⟩ := exists_nat_gt (max C1 C2)
  have hT_le_1 : (T : WithTop ℝ≥0) ≤ η1 n ω := by
    by_contra hlt
    have hhit := (hη1_props n).2.2.2 ω T (not_le.mp hlt).le
    let u := (min (T : WithTop ℝ≥0) (min (T : WithTop ℝ≥0) (η1 n ω))).untopA
    have huT : u ≤ T := WithTop.coe_le_coe.mp (coe_untopA_min T _ ▸ min_le_left _ _)
    have hltN : C1 < ((n + 1 : ℕ) : ℝ) :=
      (le_max_left C1 C2).trans_lt (hn.trans (by exact_mod_cast Nat.lt_succ_self n))
    change ((n + 1 : ℕ) : ℝ) ≤ ‖Uc1 u ω‖ at hhit; linarith [hC1 u ⟨zero_le, huT⟩]
  have hT_le_2 : (T : WithTop ℝ≥0) ≤ η2 n ω := by
    by_contra hlt
    have hhit := (hη2_props n).2.2.2 ω T (not_le.mp hlt).le
    let u := (min (T : WithTop ℝ≥0) (min (T : WithTop ℝ≥0) (η2 n ω))).untopA
    have huT : u ≤ T := WithTop.coe_le_coe.mp (coe_untopA_min T _ ▸ min_le_left _ _)
    have hltN : C2 < ((n + 1 : ℕ) : ℝ) :=
      (le_max_right C1 C2).trans_lt (hn.trans (by exact_mod_cast Nat.lt_succ_self n))
    change ((n + 1 : ℕ) : ℝ) ≤ ‖Uc2 u ω‖ at hhit; linarith [hC2 u ⟨zero_le, huT⟩]
  exact heq n t ht ((WithTop.coe_le_coe.mpr ht).trans (le_min hT_le_1 hT_le_2))

/-! ### 3. Matrix Frobenius Form and Global $[0, \infty)$ Patching -/

section Corollaries

open scoped Matrix.Norms.Frobenius

/-- **Matrix-dispersion Frobenius form of the Khasminskii–Mao theorem**: when the dispersion is
given as a matrix map `g : ℝ≥0 → ℝ^d → ℝ^{d × m}` with Frobenius norm `‖g t x‖` and additive local
Lipschitz bound `‖f t x - f t y‖ + ‖g t x - g t y‖ ≤ L * ‖x - y‖` on balls, the SDE with columns
`matrixColVec (g t x) k` has a pathwise unique strong $L^2$ solution on `[0, T]`. -/
theorem exists_unique_isStrongItoSDESolutionOn_of_frobenius_monotoneGrowth
    {Ω : Type*} {d m : ℕ} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredIndepPreBrownian ℱ W P)
    (hcW : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    (T : ℝ≥0)
    {f : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ}
    {U₀ : Ω → EuclideanSpace ℝ (Fin d)} {K : ℝ}
    (hf_meas : Measurable (Function.uncurry f))
    (hg_meas : ∀ i k, Measurable (fun p : ℝ≥0 × EuclideanSpace ℝ (Fin d) ↦ g p.1 p.2 i k))
    (hLip : ∀ n : ℕ, 1 ≤ n → ∃ L : ℝ, 0 ≤ L ∧ ∀ t ≤ T, ∀ x y,
      ‖x‖ ≤ n → ‖y‖ ≤ n →
        ‖f t x - f t y‖ + ‖g t x - g t y‖ ≤ L * ‖x - y‖)
    (hK : 0 ≤ K)
    (hMono : ∀ t ≤ T, ∀ x,
      ⟪x, f t x⟫_ℝ + (1 / 2) * ‖g t x‖ ^ 2 ≤ K * (1 + ‖x‖ ^ 2))
    (hU₀_meas : StronglyMeasurable[ℱ 0] U₀)
    (hU₀_lp : MemLp U₀ 2 P) :
    ∃ U : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d),
      IsStrongItoSDESolutionOn hB T f (fun k t x ↦ matrixColVec (g t x) k) U₀ U ∧
        ∀ (U₀' : Ω → EuclideanSpace ℝ (Fin d))
          (U' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)),
          U₀' =ᵐ[P] U₀ →
            IsStrongItoSDESolutionOn hB T f (fun k t x ↦ matrixColVec (g t x) k) U₀' U' →
              ∀ᵐ ω ∂P, ∀ t ≤ T, U' t ω = U t ω := by
  have hσ_meas (k : Fin m) :
      Measurable (Function.uncurry fun t x ↦ matrixColVec (g t x) k) :=
    (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.measurable.comp
      (Measurable.of_eval fun i ↦ hg_meas i k)
  have hLip_sq : ∀ n : ℕ, 1 ≤ n → ∃ L : ℝ, 0 ≤ L ∧ ∀ t ≤ T, ∀ x y,
      ‖x‖ ≤ n → ‖y‖ ≤ n →
        ‖f t x - f t y‖ ^ 2 +
          ∑ k, ‖matrixColVec (g t x) k - matrixColVec (g t y) k‖ ^ 2 ≤
            L ^ 2 * ‖x - y‖ ^ 2 := by
    intro n hn
    obtain ⟨L, hL0, hL⟩ := hLip n hn
    refine ⟨L, hL0, fun t ht x y hx hy ↦ ?_⟩
    rw [← frobenius_norm_sub_sq_eq_sum_norm_matrixColVec_sub_sq]
    have hsum := hL t ht x y hx hy
    have hsq : (‖f t x - f t y‖ + ‖g t x - g t y‖) ^ 2 ≤ (L * ‖x - y‖) ^ 2 :=
      pow_le_pow_left₀ (add_nonneg (norm_nonneg _) (norm_nonneg _)) hsum 2
    nlinarith [mul_nonneg (norm_nonneg (f t x - f t y)) (norm_nonneg (g t x - g t y)),
      show (L * ‖x - y‖) ^ 2 = L ^ 2 * ‖x - y‖ ^ 2 by ring]
  have hMono_col : ∀ t ≤ T, ∀ x,
      ⟪x, f t x⟫_ℝ + (1 / 2) * ∑ k, ‖matrixColVec (g t x) k‖ ^ 2 ≤
        K * (1 + ‖x‖ ^ 2) := fun t ht x ↦ by
    rw [← frobenius_norm_sq_eq_sum_norm_matrixColVec_sq]
    exact hMono t ht x
  exact exists_unique_isStrongItoSDESolutionOn_of_monotoneGrowth
    hB hcW T hf_meas hσ_meas hLip_sq hK hMono_col hU₀_meas hU₀_lp

/-- **Global $[0, \infty)$ Khasminskii–Mao strong existence and uniqueness**: when local Lipschitz
continuity and Khasminskii monotone growth hold on every compact horizon $[0, T]$, the finite
horizon solutions on $[0, N + 1]$ patch consistently to a pathwise unique global strong $L^2$
solution `IsStrongItoSDESolution` on $[0, \infty)$. -/
theorem exists_unique_isStrongItoSDESolution_of_monotoneGrowth
    {Ω : Type*} {d m : ℕ} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredIndepPreBrownian ℱ W P)
    (hcW : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {f : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : Fin m → ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {U₀ : Ω → EuclideanSpace ℝ (Fin d)}
    (hf_meas : Measurable (Function.uncurry f))
    (hσ_meas : ∀ k, Measurable (Function.uncurry (σ k)))
    (hLip : ∀ (T : ℝ≥0) (n : ℕ), 1 ≤ n → ∃ L : ℝ, 0 ≤ L ∧ ∀ t ≤ T, ∀ x y,
      ‖x‖ ≤ n → ‖y‖ ≤ n →
        ‖f t x - f t y‖ ^ 2 + ∑ k, ‖σ k t x - σ k t y‖ ^ 2 ≤ L ^ 2 * ‖x - y‖ ^ 2)
    (hMono : ∀ T : ℝ≥0, ∃ K : ℝ, 0 ≤ K ∧ ∀ t ≤ T, ∀ x,
      ⟪x, f t x⟫_ℝ + (1 / 2) * ∑ k, ‖σ k t x‖ ^ 2 ≤ K * (1 + ‖x‖ ^ 2))
    (hU₀_meas : StronglyMeasurable[ℱ 0] U₀)
    (hU₀_lp : MemLp U₀ 2 P) :
    ∃ U : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d),
      IsStrongItoSDESolution hB f σ U₀ U ∧
        ∀ (U₀' : Ω → EuclideanSpace ℝ (Fin d))
          (U' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)),
          U₀' =ᵐ[P] U₀ → IsStrongItoSDESolution hB f σ U₀' U' →
            ∀ᵐ ω ∂P, ∀ t : ℝ≥0, U' t ω = U t ω := by
  have hex (N : ℕ) :
      ∃ UN : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d),
        IsStrongItoSDESolutionOn hB (N + 1 : ℝ≥0) f σ U₀ UN ∧
          ∀ U₀' U', U₀' =ᵐ[P] U₀ →
            IsStrongItoSDESolutionOn hB (N + 1 : ℝ≥0) f σ U₀' U' →
              ∀ᵐ ω ∂P, ∀ t ≤ (N + 1 : ℝ≥0), U' t ω = UN t ω := by
    obtain ⟨K, hK0, hKN⟩ := hMono (N + 1 : ℝ≥0)
    exact exists_unique_isStrongItoSDESolutionOn_of_monotoneGrowth
      hB hcW (N + 1 : ℝ≥0) hf_meas hσ_meas (hLip (N + 1 : ℝ≥0)) hK0 hKN hU₀_meas hU₀_lp
  choose Useq hUseq_sol hUseq_uniq using hex
  let U : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) := fun t ω ↦ Useq ⌊(t : ℝ)⌋₊ t ω
  have hU_pred : IsStronglyPredictable ℱ U := by
    have hidx (N : ℕ) :
        MeasurableSet[ℱ.predictable] ((fun p : ℝ≥0 × Ω ↦ ⌊(p.1 : ℝ)⌋₊) ⁻¹' {N}) := by
      have hpre : ((fun p : ℝ≥0 × Ω ↦ ⌊(p.1 : ℝ)⌋₊) ⁻¹' {N}) =
          Prod.fst ⁻¹' Set.Ico (N : ℝ≥0) (N + 1 : ℝ≥0) := by
        ext ⟨t, ω⟩
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Ico,
          Nat.floor_eq_iff (NNReal.coe_nonneg t)]
        exact_mod_cast Iff.rfl
      rw [hpre]
      exact (isStronglyPredictable_fst ℱ).measurable measurableSet_Ico
    refine Measurable.stronglyMeasurable fun S hS ↦ ?_
    have hset : (Function.uncurry U) ⁻¹' S =
        ⋃ N : ℕ, ((fun p : ℝ≥0 × Ω ↦ ⌊(p.1 : ℝ)⌋₊) ⁻¹' {N}) ∩
          (Function.uncurry (Useq N) ⁻¹' S) := by
      ext p; simp [U, Function.uncurry]
    rw [hset]
    exact MeasurableSet.iUnion fun N ↦
      (hidx N).inter ((hUseq_sol N).isStronglyPredictable.measurable hS)
  have hcoh_pair (N M : ℕ) :
      ∀ᵐ ω ∂P, N ≤ M → ∀ t ≤ (N + 1 : ℝ≥0), Useq M t ω = Useq N t ω := by
    by_cases hNM : N ≤ M
    · have hle : (N + 1 : ℝ≥0) ≤ (M + 1 : ℝ≥0) := by exact_mod_cast Nat.add_le_add_right hNM 1
      have hM_on_N := (hUseq_sol M).mono_horizon hcW hle
      filter_upwards [hUseq_uniq N U₀ (Useq M) EventuallyEq.rfl hM_on_N] with ω hω _
      exact hω
    · exact .of_forall fun _ h ↦ (hNM h).elim
  have hcoh : ∀ᵐ ω ∂P, (∀ N, Continuous (fun t ↦ Useq N t ω)) ∧
      ∀ (N M : ℕ), N ≤ M → ∀ t ≤ (N + 1 : ℝ≥0), Useq M t ω = Useq N t ω := by
    filter_upwards [ae_all_iff.mpr fun N ↦ (hUseq_sol N).ae_continuous,
      ae_all_iff.mpr fun N ↦ ae_all_iff.mpr fun M ↦ hcoh_pair N M] with ω hc hpair
    exact ⟨hc, hpair⟩
  have hU_eq_Useq : ∀ᵐ ω ∂P, ∀ (M : ℕ), ∀ t ≤ (M + 1 : ℝ≥0), U t ω = Useq M t ω := by
    filter_upwards [hcoh] with ω ⟨_, hpair⟩ M t htM
    dsimp only [U]
    have ht_lt : (t : ℝ) < (⌊(t : ℝ)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (t : ℝ)
    have ht_le : t ≤ (⌊(t : ℝ)⌋₊ + 1 : ℝ≥0) := by exact_mod_cast ht_lt.le
    rcases le_total ⌊(t : ℝ)⌋₊ M with hNM | hMN
    · exact (hpair ⌊(t : ℝ)⌋₊ M hNM t ht_le).symm
    · exact hpair M ⌊(t : ℝ)⌋₊ hMN t htM
  have hU_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ U t ω) := by
    filter_upwards [hcoh, hU_eq_Useq] with ω ⟨hc, _⟩ heq
    refine continuous_iff_continuousAt.mpr fun t₀ ↦ ?_
    let M := ⌊(t₀ : ℝ)⌋₊
    have ht₀_lt : t₀ < (M + 1 : ℝ≥0) := by
      exact_mod_cast (Nat.lt_floor_add_one (t₀ : ℝ) : (t₀ : ℝ) < (M : ℝ) + 1)
    have hev : (fun t ↦ U t ω) =ᶠ[𝓝 t₀] (fun t ↦ Useq M t ω) :=
      Filter.eventually_of_mem (Iio_mem_nhds ht₀_lt) fun t ht ↦ heq M t (le_of_lt ht)
    exact (hc M).continuousAt.congr hev.symm
  have hU_sol : IsStrongItoSDESolution hB f σ U₀ U := by
    intro T
    let M := ⌊(T : ℝ)⌋₊
    have hTM : T ≤ (M + 1 : ℝ≥0) := by
      exact_mod_cast (Nat.lt_floor_add_one (T : ℝ)).le
    have hV_T := (hUseq_sol M).mono_horizon hcW hTM
    refine hV_T.of_ae_forall_le_eq hcW hU_pred hU_cont hσ_meas ?_
    filter_upwards [hU_eq_Useq] with ω heq t htT
    have heqt : U t ω = Useq M t ω := heq M t (htT.trans hTM)
    exact ⟨heqt, by rw [heqt], fun k ↦ by rw [heqt]⟩
  refine ⟨U, hU_sol, fun U₀' U' hU₀' hU' ↦ ?_⟩
  have hN_eq (N : ℕ) : ∀ᵐ ω ∂P, ∀ t ≤ (N + 1 : ℝ≥0), U' t ω = U t ω := by
    filter_upwards [hUseq_uniq N U₀' U' hU₀' (hU' (N + 1 : ℝ≥0)), hU_eq_Useq] with ω h1 h2 t ht
    exact (h1 t ht).trans (h2 N t ht).symm
  filter_upwards [ae_all_iff.mpr hN_eq] with ω hω t
  have ht_le : t ≤ (⌊(t : ℝ)⌋₊ + 1 : ℝ≥0) := by
    exact_mod_cast (Nat.lt_floor_add_one (t : ℝ)).le
  exact hω ⌊(t : ℝ)⌋₊ t ht_le

end Corollaries

/-! ### 4. Positive Base Case and Quadratic Blow-Up Sharpness (Standard Lean Axioms) -/

section StandardAxiomWitnesses

/-- **Positive base case under standard Lean axioms**: when `b` and `σ_k` are autonomous and
globally Lipschitz, a global strong $L^2$ solution `IsStrongItoSDESolution` exists without invoking
any `megatheorem` axiom, via `MultidimLipschitz` Picard iteration. -/
theorem exists_isStrongItoSDESolution_of_globalLipschitz
    {Ω : Type*} {d m : ℕ} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredIndepPreBrownian ℱ W P)
    (hcW : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {L_b L_σ : ℝ}
    (hb_lip : ∀ x y, ‖b x - b y‖ ≤ L_b * ‖x - y‖)
    (hσ_lip : ∀ x y, ∑ k, ‖σ k x - σ k y‖ ^ 2 ≤ L_σ ^ 2 * ‖x - y‖ ^ 2)
    {U₀ : Ω → EuclideanSpace ℝ (Fin d)}
    (hU₀_meas : StronglyMeasurable[ℱ 0] U₀)
    (hU₀_lp : MemLp U₀ 2 P) :
    ∃ U : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d),
      IsStrongItoSDESolution hB (fun _ ↦ b) (fun k _ ↦ σ k) U₀ U := by
  have := hB.isProbabilityMeasure
  obtain ⟨U, hU, _⟩ := exists_isMultidimItoSDESolution
    (fun k ↦ hB.coord_isFilteredPreBrownianReal k) hcW hb_lip hσ_lip hU₀_meas hU₀_lp
  exact ⟨U, hU.isStrongItoSDESolution hB hcW⟩

/-- **Sharpness counterexample under standard Lean axioms**: dropping Khasminskii's monotone
growth condition while keeping joint measurability and local Lipschitz continuity on bounded balls
allows finite-time explosion. Specifically, for $d = 1$, $m = 0$, quadratic drift $f(t, u) = u^2$,
and constant initial state $U_0 \equiv 1$, no strong $L^2$ solution `IsStrongItoSDESolutionOn`
exists on $[0, 1]$ (and hence none on $[0, T]$ for any $T \ge 1$). -/
theorem not_exists_isStrongItoSDESolutionOn_quadratic_blowup
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin 0 → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredIndepPreBrownian ℱ W P)
    {T : ℝ≥0} (hT : (1 : ℝ≥0) ≤ T) :
    let f : ℝ≥0 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun _ x ↦ WithLp.toLp 2 ![(x.ofLp 0) ^ 2]
    let σ : Fin 0 → ℝ≥0 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := finZeroElim
    let U₀ : Ω → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 ![1]
    (Measurable (Function.uncurry f) ∧
      ∀ n : ℕ, 1 ≤ n → ∃ L : ℝ, 0 ≤ L ∧ ∀ t ≤ T, ∀ x y : EuclideanSpace ℝ (Fin 1),
        ‖x‖ ≤ n → ‖y‖ ≤ n →
          ‖f t x - f t y‖ ^ 2 + ∑ k : Fin 0, ‖σ k t x - σ k t y‖ ^ 2 ≤
            L ^ 2 * ‖x - y‖ ^ 2) ∧
    ¬ ∃ U : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1),
        IsStrongItoSDESolutionOn hB T f σ U₀ U := by
  intro f σ U₀
  have := hB.isProbabilityMeasure
  have hnorm1 (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x.ofLp 0| := by
    have hsq : ‖x‖ ^ 2 = (x.ofLp 0) ^ 2 := by rw [EuclideanSpace.norm_sq_eq]; simp
    rw [← Real.sqrt_sq (norm_nonneg x), hsq, Real.sqrt_sq_eq_abs]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact (EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.measurable.comp
      (Measurable.of_eval fun i : Fin 1 ↦ by
        fin_cases i
        exact (((EuclideanSpace.proj 0).continuous.measurable.comp measurable_snd).pow_const 2))
  · intro n _
    refine ⟨2 * n, by positivity, fun _ _ x y hx hy ↦ ?_⟩
    rw [hnorm1] at hx hy
    have hfx : ‖f 0 x - f 0 y‖ ^ 2 = ((x.ofLp 0) ^ 2 - (y.ofLp 0) ^ 2) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [f]
    have hxy : ‖x - y‖ ^ 2 = (x.ofLp 0 - y.ofLp 0) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp
    have hsum_le : |x.ofLp 0 + y.ofLp 0| ≤ 2 * (n : ℝ) := by
      linarith [abs_add_le (x.ofLp 0) (y.ofLp 0)]
    have hprod_sq : (x.ofLp 0 + y.ofLp 0) ^ 2 ≤ (2 * (n : ℝ)) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hsum_le 2
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    change ‖f 0 x - f 0 y‖ ^ 2 ≤ (2 * (n : ℝ)) ^ 2 * ‖x - y‖ ^ 2
    rw [hfx, hxy, show (x.ofLp 0) ^ 2 - (y.ofLp 0) ^ 2 =
      (x.ofLp 0 + y.ofLp 0) * (x.ofLp 0 - y.ofLp 0) by ring, mul_pow]
    exact mul_le_mul_of_nonneg_right hprod_sq (sq_nonneg _)
  · rintro ⟨U, hU⟩
    have hcW0 : ∀ k : Fin 0, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω) := fun k ↦ k.elim0
    have hU1 := hU.mono_horizon hcW0 hT
    have hae := hU1.ae_continuous.and (hU1.ae_forall_le_eq hcW0)
    obtain ⟨ω, hcU, heqU⟩ := hae.exists
    let y : ℝ → ℝ := fun r ↦ (U r.toNNReal ω).ofLp 0
    have hcy : Continuous y :=
      (EuclideanSpace.proj 0).continuous.comp (hcU.comp continuous_real_toNNReal)
    have hy_eq (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
        y r = 1 + ∫ s in (0 : ℝ)..r, (y s) ^ 2 := by
      let t : ℝ≥0 := ⟨r, hr0⟩
      have ht1 : t ≤ 1 := by exact_mod_cast hr1
      have h0 := heqU t ht1 0
      simp only [U₀, f, Matrix.cons_val_zero, multiLocalItoIntegral_apply,
        Finset.univ_eq_empty, Finset.sum_empty, add_zero] at h0
      have hrt : r.toNNReal = t := NNReal.eq (Real.coe_toNNReal r hr0)
      have hsub : Set.Ioc (0 : ℝ) (t : ℝ) ⊆ Set.Ici 0 := fun _ hx ↦ hx.1.le
      have hmap : ∫ s in (0 : ℝ)..(t : ℝ), (y s) ^ 2 =
          ∫ s in Set.Ioc (0 : ℝ≥0) t, (y (s : ℝ)) ^ 2 ∂nnvolume := by
        rw [intervalIntegral.integral_of_le (NNReal.coe_nonneg t),
          ← Set.inter_eq_self_of_subset_left hsub, ← Measure.restrict_restrict measurableSet_Ioc,
          ← TauCeti.map_coe_nnvolume,
          MeasureTheory.setIntegral_map (f := fun x : ℝ ↦ y x ^ 2) measurableSet_Ioc
            (hcy.pow 2).aestronglyMeasurable NNReal.continuous_coe.measurable.aemeasurable,
          show ((↑) : ℝ≥0 → ℝ) ⁻¹' Set.Ioc (0 : ℝ) (t : ℝ) = Set.Ioc (0 : ℝ≥0) t by ext u; simp]
      change (U r.toNNReal ω).ofLp 0 = 1 + ∫ s in (0 : ℝ)..(t : ℝ), (y s) ^ 2
      rw [hrt, h0, hmap]
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
      dsimp [y]
      rw [Real.toNNReal_coe]
    have hy0 : y 0 = 1 := by rw [hy_eq 0 le_rfl zero_le_one, intervalIntegral.integral_same]; ring
    have hy_ge_one (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : 1 ≤ y r := by
      rw [hy_eq r hr.1 hr.2]
      have hint : 0 ≤ ∫ s in (0 : ℝ)..r, (y s) ^ 2 :=
        intervalIntegral.integral_nonneg hr.1 fun s _ ↦ sq_nonneg (y s)
      linarith
    have hy_deriv (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) : HasDerivAt y ((y r) ^ 2) r := by
      have hftc := intervalIntegral.integral_hasDerivAt_right
        ((hcy.pow 2).intervalIntegrable 0 r)
        ((hcy.pow 2).stronglyMeasurableAtFilter volume (𝓝 r))
        (hcy.pow 2).continuousAt
      have hev : y =ᶠ[𝓝 r] fun u ↦ 1 + ∫ s in (0 : ℝ)..u, (y s) ^ 2 :=
        Filter.eventually_of_mem (Ioo_mem_nhds hr.1 hr.2) fun u hu ↦
          hy_eq u (le_of_lt hu.1) (le_of_lt hu.2)
      exact (hftc.const_add 1).congr_of_eventuallyEq hev
    let g : ℝ → ℝ := fun r ↦ (y r)⁻¹ + r
    have hcg : ContinuousOn g (Icc 0 1) := by
      intro r hr
      have hpos : y r ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (hy_ge_one r hr))
      exact ((hcy.continuousAt.inv₀ hpos).add continuousAt_id).continuousWithinAt
    have hdg : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt g 0 r := by
      intro r hr
      have hpos : y r ≠ 0 :=
        ne_of_gt (lt_of_lt_of_le zero_lt_one (hy_ge_one r ⟨le_of_lt hr.1, le_of_lt hr.2⟩))
      have hd1 : HasDerivAt g (-((y r) ^ 2) / (y r) ^ 2 + 1) r :=
        ((hy_deriv r hr).inv hpos).add (hasDerivAt_id r)
      have hzero : -((y r) ^ 2) / (y r) ^ 2 + 1 = 0 := by
        field_simp [pow_ne_zero 2 hpos]; ring
      rwa [hzero] at hd1
    obtain ⟨c, _, hc_slope⟩ := exists_hasDerivAt_eq_slope g (fun _ ↦ (0 : ℝ))
      zero_lt_one hcg hdg
    have hg01 : g 1 - g 0 = 0 := by linarith [show (g 1 - g 0) / (1 - 0) = 0 from hc_slope.symm]
    have hy1_ge : 1 ≤ y 1 := hy_ge_one 1 ⟨zero_le_one, le_rfl⟩
    have hy1_inv_pos : 0 < (y 1)⁻¹ := inv_pos.mpr (lt_of_lt_of_le zero_lt_one hy1_ge)
    dsimp [g] at hg01
    rw [hy0, inv_one, add_zero] at hg01
    linarith

end StandardAxiomWitnesses

end ProbabilityTheory

end

end
