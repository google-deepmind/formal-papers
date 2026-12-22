module

public import PaperLib.Analysis.SeveralComplexVariablesDbar.WeightedKohnMorrey.Adjoint
public import PaperLib.Analysis.SeveralComplexVariablesDbar.WeightedKohnMorrey.Estimate
public import PaperLib.Analysis.SeveralComplexVariablesDbar.WeylRegularity

import PaperLib.Analysis.SeveralComplexVariablesDbar.FriedrichsApproximation.Mollifier
import PaperLib.Analysis.SeveralComplexVariablesDbar.FriedrichsApproximation.WeightedSpace
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-!
# Global Weighted `L²` Friedrichs Coercivity and Orthogonal-Projection Duality

Radial-cutoff exhaustion of the Friedrichs mollifier inequality to global weighted `L²` coercivity
(`Complex.friedrichs_weighted_l2_estimate`), weighted `L²` membership of `weightedDelBarAdjOne`,
orthogonal projection onto `Complex.weakDelBarClosedSubspace`, and the Cauchy–Schwarz duality bound
(`Complex.norm_sum_integral_le_sqrt_mul_sqrt_weightedDelBarAdjOne`).

## Main declarations

* `Complex.memLp_weightedDelBarAdjOne_of_c2Compact`: `L²(expWeightMeasure μ φ)` membership of
  `weightedDelBarAdjOne φ ψ` for compactly supported `C²` `(0, 1)`-forms.
* `Complex.friedrichs_weighted_l2_estimate`: global weighted `L²` Friedrichs–Hörmander coercivity
  for distributionally `∂̄`-closed `(0, 1)`-forms.
* `Complex.exists_memLp_isWeakDelBarClosedOn_div_eq`: orthogonal projection onto
  `Complex.weakDelBarClosedSubspace` preserving pairing and weak `ϑ_φ^{(1)}`-divergence.
* `Complex.norm_sum_integral_le_sqrt_mul_sqrt_weightedDelBarAdjOne`: orthogonal-projection
  Cauchy–Schwarz duality bound for `weightedDelBarAdjOne`.
-/

@[expose] public section

open ComplexConjugate ContinuousLinearMap Filter Finset InnerProductSpace MeasureTheory Metric Set
  TauCeti TopologicalSpace
open scoped ContDiff ENNReal NNReal Topology

namespace Complex

section Coercivity
variable {ι : Type*} [Fintype ι]

private lemma continuous_wirtingerDeriv_of_contDiff {g : (ι → ℂ) → ℂ} (hg : ContDiff ℝ 1 g)
    (v : ι → ℂ) : Continuous fun z ↦ wirtingerDeriv g z v := by
  have d := hg.continuous_fderiv one_ne_zero
  simp only [wirtingerDeriv_apply]
  exact (((d.clm_apply continuous_const).sub
    ((d.clm_apply continuous_const).const_smul I)).const_smul (2 : ℂ)⁻¹)

private lemma hasCompactSupport_wirtingerDeriv {g : (ι → ℂ) → ℂ} (hgc : HasCompactSupport g)
    (v : ι → ℂ) : HasCompactSupport fun z ↦ wirtingerDeriv g z v :=
  .of_support_subset_isCompact hgc fun z hz ↦ by_contra fun hz0 ↦ hz <| by
    change wirtingerDeriv g z v = 0
    rw [(notMem_tsupport_iff_eventuallyEq.1 hz0).wirtingerDeriv_eq, wirtingerDeriv_apply]
    simp

variable [DecidableEq ι] [MeasurableSpace (ι → ℂ)] [BorelSpace (ι → ℂ)]

/-- Weighted formal adjoint `weightedDelBarAdjOne φ ψ` of a compactly supported `C²` `(0, 1)`-form
lies in `L²(expWeightMeasure μ φ)`. -/
theorem memLp_weightedDelBarAdjOne_of_c2Compact (μ : Measure (ι → ℂ))
    [IsFiniteMeasureOnCompacts μ] {φ : (ι → ℂ) → ℝ} (hφ : ContDiff ℝ 2 φ)
    {ψ : ι → (ι → ℂ) → ℂ} (hψ : ∀ j, ContDiff ℝ 2 (ψ j) ∧ HasCompactSupport (ψ j)) :
    MemLp (weightedDelBarAdjOne φ ψ) 2 (expWeightMeasure μ φ) :=
  memLp_two_expWeightMeasure_of_continuous_hasCompactSupport hφ.continuous
    (Continuous.neg (continuous_finsetSum Finset.univ fun j _ ↦
      (continuous_wirtingerDeriv_of_contDiff ((hψ j).1.of_le (by norm_num)) _).sub
        ((continuous_wirtingerDeriv_of_contDiff
          (ofRealCLM.contDiff.comp (hφ.of_le (by norm_num))) _).mul (hψ j).1.continuous)))
    (by
      rw [show weightedDelBarAdjOne φ ψ = -∑ j ∈ Finset.univ, fun z ↦
          wirtingerDeriv (ψ j) z (Pi.single j 1) -
            wirtingerDeriv (fun y ↦ (φ y : ℂ)) z (Pi.single j 1) * ψ j z by
        ext; simp [weightedDelBarAdjOne_def, twistedWirtingerDeriv_def]]
      exact (HasCompactSupport.finset_sum fun j _ ↦
        (hasCompactSupport_wirtingerDeriv (hψ j).2 (Pi.single j 1)).sub (hψ j).2.mul_left).neg)

variable {μ : Measure (ι → ℂ)}

private noncomputable abbrev exhaustionRHS (d : ℕ) (C R G Θ : ℝ) : ℝ :=
  (1 + R⁻¹) * Θ + (3 + R) * (C * R⁻¹) ^ 2 * d * G

omit [BorelSpace (ι → ℂ)] in
private lemma cutoff_rhs_exhaustion_bound {φ : (ι → ℂ) → ℝ} {g : ι → (ι → ℂ) → ℂ}
    {θ : (ι → ℂ) → ℂ} (hg_l2 : ∀ j, Integrable (fun z ↦ ‖g j z‖ ^ 2 * Real.exp (-φ z)) μ)
    (hθ_l2 : Integrable (fun z ↦ ‖θ z‖ ^ 2 * Real.exp (-φ z)) μ) {R : ℝ} (hR : 0 < R)
    {C : ℝ} {χ : (ι → ℂ) → ℝ} (hχ_01 : ∀ z, 0 ≤ χ z ∧ χ z ≤ 1)
    (hdχ_le : ∀ j z,
      ‖conjWirtingerDeriv (fun t ↦ (χ t : ℂ)) z (Pi.single j 1)‖ ≤ C * R⁻¹ ∧
        ‖wirtingerDeriv (fun t ↦ (χ t : ℂ)) z (Pi.single j 1)‖ ≤ C * R⁻¹) :
    let χC : (ι → ℂ) → ℂ := fun z ↦ (χ z : ℂ)
    (2 : ℝ)⁻¹ * ∑ j : ι, ∑ k : ι,
        ∫ z, ‖conjWirtingerDeriv χC z (Pi.single j 1) * g k z -
            conjWirtingerDeriv χC z (Pi.single k 1) * g j z‖ ^ 2 * Real.exp (-φ z) ∂μ +
      ∫ z, ‖χC z * θ z - ∑ j : ι, wirtingerDeriv χC z (Pi.single j 1) * g j z‖ ^ 2 *
          Real.exp (-φ z) ∂μ ≤
        exhaustionRHS (Fintype.card ι) C R
          (∑ j : ι, ∫ z, ‖g j z‖ ^ 2 * Real.exp (-φ z) ∂μ)
          (∫ z, ‖θ z‖ ^ 2 * Real.exp (-φ z) ∂μ) := by
  intro χC
  let G_sum := ∑ j : ι, ∫ z, ‖g j z‖ ^ 2 * Real.exp (-φ z) ∂μ
  let Θ_int := ∫ z, ‖θ z‖ ^ 2 * Real.exp (-φ z) ∂μ
  have hcurl_le (j k : ι) :
      ∫ z, ‖conjWirtingerDeriv χC z (Pi.single j 1) * g k z -
          conjWirtingerDeriv χC z (Pi.single k 1) * g j z‖ ^ 2 * Real.exp (-φ z) ∂μ ≤
        2 * (C * R⁻¹) ^ 2 *
          (∫ z, ‖g k z‖ ^ 2 * Real.exp (-φ z) ∂μ + ∫ z, ‖g j z‖ ^ 2 * Real.exp (-φ z) ∂μ) := by
    refine (integral_mono_of_nonneg (.of_forall fun _ ↦ by positivity)
      (((hg_l2 k).add (hg_l2 j)).const_mul (2 * (C * R⁻¹) ^ 2)) (.of_forall fun z ↦ ?_)).trans_eq
      (by rw [integral_const_mul]; exact congrArg (_ * ·) (integral_add (hg_l2 k) (hg_l2 j)))
    have ha : ‖conjWirtingerDeriv χC z (Pi.single j 1) * g k z‖ ≤ C * R⁻¹ * ‖g k z‖ :=
      (norm_mul _ _).le.trans (mul_le_mul_of_nonneg_right (hdχ_le j z).1 (norm_nonneg _))
    have hb : ‖conjWirtingerDeriv χC z (Pi.single k 1) * g j z‖ ≤ C * R⁻¹ * ‖g j z‖ :=
      (norm_mul _ _).le.trans (mul_le_mul_of_nonneg_right (hdχ_le k z).1 (norm_nonneg _))
    have hsq : ‖conjWirtingerDeriv χC z (Pi.single j 1) * g k z -
          conjWirtingerDeriv χC z (Pi.single k 1) * g j z‖ ^ 2 ≤
        2 * (C * R⁻¹) ^ 2 * (‖g k z‖ ^ 2 + ‖g j z‖ ^ 2) := by
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add ha hb)) 2,
        sq_nonneg (‖g k z‖ - ‖g j z‖)]
    exact (mul_le_mul_of_nonneg_right hsq (Real.exp_nonneg _)).trans_eq
      (by simp only [Pi.add_apply]; ring)
  have hcurl_sum :
      ∑ j : ι, ∑ k : ι,
        ∫ z, ‖conjWirtingerDeriv χC z (Pi.single j 1) * g k z -
            conjWirtingerDeriv χC z (Pi.single k 1) * g j z‖ ^ 2 * Real.exp (-φ z) ∂μ ≤
          2 * (C * R⁻¹) ^ 2 * (2 * Fintype.card ι * G_sum) := by
    refine (Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ hcurl_le j k).trans_eq ?_
    simp only [G_sum, ← mul_sum, sum_add_distrib, sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  have hsum_int := integrable_finsetSum Finset.univ fun j _ ↦ hg_l2 j
  have hdiv_le :
      ∫ z, ‖χC z * θ z - ∑ j : ι, wirtingerDeriv χC z (Pi.single j 1) * g j z‖ ^ 2 *
          Real.exp (-φ z) ∂μ ≤
        (1 + R⁻¹) * Θ_int + (1 + R) * (C * R⁻¹) ^ 2 * Fintype.card ι * G_sum := by
    have hdom_d := (hθ_l2.const_mul (1 + R⁻¹)).add
      (hsum_int.const_mul ((1 + R) * (C * R⁻¹) ^ 2 * Fintype.card ι))
    refine (integral_mono_of_nonneg (.of_forall fun _ ↦ by positivity) hdom_d
      (.of_forall fun z ↦ ?_)).trans_eq
      ((integral_add (hθ_l2.const_mul _) (hsum_int.const_mul _)).trans
        (by rw [integral_const_mul, integral_const_mul,
          integral_finsetSum Finset.univ fun j _ ↦ hg_l2 j]))
    let A := ‖χC z * θ z‖
    let B := ‖∑ j : ι, wirtingerDeriv χC z (Pi.single j 1) * g j z‖
    have hA_le : A ^ 2 ≤ ‖θ z‖ ^ 2 := by
      have hχ1 : ‖χC z‖ ≤ 1 := by
        simp only [χC, norm_real, Real.norm_of_nonneg (hχ_01 z).1]; exact (hχ_01 z).2
      exact pow_le_pow_left₀ (norm_nonneg _)
        ((norm_mul (χC z) (θ z)).le.trans (mul_le_of_le_one_left (norm_nonneg _) hχ1)) 2
    have hB_le : B ^ 2 ≤ (C * R⁻¹) ^ 2 * Fintype.card ι * ∑ j : ι, ‖g j z‖ ^ 2 := by
      have hB1 : B ≤ (C * R⁻¹) * ∑ j : ι, ‖g j z‖ :=
        (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ ↦ by
            rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hdχ_le j z).2 (norm_nonneg _))
          |>.trans_eq (mul_sum _ _ _).symm)
      have hcs : (∑ j : ι, ‖g j z‖) ^ 2 ≤ Fintype.card ι * ∑ j : ι, ‖g j z‖ ^ 2 := by
        simpa [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _),
          Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _)] using pow_le_pow_left₀
          (sum_nonneg fun _ _ ↦ by positivity)
          (Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun _ : ι ↦ (1 : ℝ)) fun j : ι ↦ ‖g j z‖) 2
      exact (pow_le_pow_left₀ (norm_nonneg _) hB1 2).trans <| by
        rw [mul_pow, mul_assoc]; exact mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
    have hyoung : (A + B) ^ 2 ≤ (1 + R⁻¹) * A ^ 2 + (1 + R) * B ^ 2 := by
      suffices 0 ≤ (1 + R⁻¹) * A ^ 2 + (1 + R) * B ^ 2 - (A + B) ^ 2 by linarith
      rw [show (1 + R⁻¹) * A ^ 2 + (1 + R) * B ^ 2 - (A + B) ^ 2 = R⁻¹ * (A - R * B) ^ 2 by
        field_simp [hR.ne']; ring]
      positivity
    have hnsq : ‖χC z * θ z - ∑ j : ι, wirtingerDeriv χC z (Pi.single j 1) * g j z‖ ^ 2 ≤
        (1 + R⁻¹) * ‖θ z‖ ^ 2 +
          (1 + R) * (C * R⁻¹) ^ 2 * Fintype.card ι * ∑ j : ι, ‖g j z‖ ^ 2 := by
      linarith [pow_le_pow_left₀ (norm_nonneg _)
          (norm_sub_le (χC z * θ z) (∑ j : ι, wirtingerDeriv χC z (Pi.single j 1) * g j z)) 2,
        mul_le_mul_of_nonneg_left hA_le (by positivity : 0 ≤ 1 + R⁻¹),
        mul_le_mul_of_nonneg_left hB_le (by positivity : 0 ≤ 1 + R)]
    exact (mul_le_mul_of_nonneg_right hnsq (Real.exp_nonneg _)).trans_eq
      (by dsimp only [Pi.add_apply]; simp only [add_mul, sum_mul, mul_assoc])
  exact (add_le_add (mul_le_mul_of_nonneg_left hcurl_sum (by positivity)) hdiv_le).trans_eq
    (by dsimp [exhaustionRHS, G_sum, Θ_int]; ring)

omit [DecidableEq ι] in
private lemma norm_inner_proj_le_sqrt_mul_norm {φ c : (ι → ℂ) → ℝ} (hφ : Continuous φ)
    (hc : Continuous c) (hc_pos : ∀ z, 0 < c z) {f g : ι → (ι → ℂ) → ℂ}
    (hf_meas : ∀ j, AEStronglyMeasurable (f j) μ)
    (hg_mem : ∀ j, MemLp (g j) 2 (expWeightMeasure μ φ))
    (hvar_int : Integrable (fun z ↦ (∑ j : ι, ‖f j z‖ ^ 2) / c z * Real.exp (-φ z)) μ)
    (hg_c_int : Integrable (fun z ↦ c z * (∑ j : ι, ‖g j z‖ ^ 2) * Real.exp (-φ z)) μ) :
    ‖∑ j : ι, ∫ z, conj (f j z) * g j z * Real.exp (-φ z) ∂μ‖ ≤
      √(∫ z, (∑ j : ι, ‖f j z‖ ^ 2) / c z * Real.exp (-φ z) ∂μ) *
        √(∫ z, c z * (∑ j : ι, ‖g j z‖ ^ 2) * Real.exp (-φ z) ∂μ) := by
  have hmk {w : (ι → ℂ) → ℝ} (hw : Continuous w) {q : ι → (ι → ℂ) → ℂ}
      (hq : ∀ j, AEStronglyMeasurable (q j) μ) {D : (ι → ℂ) → ℝ} (hD : Integrable D μ)
      (hsq : ∀ z, (∑ j : ι, ‖w z • q j z‖ ^ 2) * Real.exp (-φ z) = D z) :
      ∃ hm : ∀ j, MemLp (fun z ↦ w z • q j z) 2 (expWeightMeasure μ φ),
        ‖WithLp.toLp 2 fun j ↦ (hm j).toLp _‖ ≤ √(∫ z, D z ∂μ) := by
    have hm (j : ι) : MemLp (fun z ↦ w z • q j z) 2 (expWeightMeasure μ φ) :=
      (memLp_two_expWeightMeasure_iff hφ.measurable).2 ⟨hw.aestronglyMeasurable.smul (hq j),
        hD.mono' (((hw.aestronglyMeasurable.smul (hq j)).norm.pow 2).mul
          (Real.continuous_exp.comp hφ.neg).aestronglyMeasurable) (.of_forall fun z ↦ by
            rw [Real.norm_of_nonneg (by positivity), ← hsq z]
            exact mul_le_mul_of_nonneg_right
              (single_le_sum (fun i _ ↦ sq_nonneg ‖w z • q i z‖) (mem_univ j))
              (Real.exp_nonneg _))⟩
    refine ⟨hm, ?_⟩
    rw [← Real.sqrt_sq (norm_nonneg _)]
    refine Real.sqrt_le_sqrt ?_
    rw [PiLp.norm_sq_eq_of_L2]
    simp_rw [fun j ↦ norm_toLp_expWeightMeasure_sq hφ.measurable (hm j),
      ← integral_finsetSum Finset.univ fun j _ ↦
        ((memLp_two_expWeightMeasure_iff hφ.measurable).1 (hm j)).2, ← sum_mul, hsq]
    exact le_rfl
  obtain ⟨hSF_m, hSF_n⟩ := hmk (w := fun z ↦ (√(c z))⁻¹)
    ((Real.continuous_sqrt.comp hc).inv₀ fun z ↦ (Real.sqrt_pos.2 (hc_pos z)).ne')
    hf_meas hvar_int fun z ↦ by
      simp only [norm_smul, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow,
        Real.sq_sqrt (hc_pos z).le, ← mul_sum]
      ring
  obtain ⟨hSG_m, hSG_n⟩ := hmk (w := fun z ↦ √(c z)) (Real.continuous_sqrt.comp hc)
    (fun j ↦ ((memLp_two_expWeightMeasure_iff hφ.measurable).1 (hg_mem j)).1) hg_c_int fun z ↦ by
      simp only [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
        Real.sq_sqrt (hc_pos z).le, ← mul_sum]
  let SF := WithLp.toLp 2 fun j ↦ (hSF_m j).toLp _
  let SG := WithLp.toLp 2 fun j ↦ (hSG_m j).toLp _
  have heq : ∑ j : ι, ∫ z, conj (f j z) * g j z * Real.exp (-φ z) ∂μ = ⟪SF, SG⟫_ℂ := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change _ = ⟪(hSF_m j).toLp _, (hSG_m j).toLp _⟫_ℂ
    rw [inner_toLp_expWeightMeasure hφ.measurable]
    exact integral_congr_ae (.of_forall fun z ↦ by
      have hc1 : (((√(c z))⁻¹ : ℝ) : ℂ) * (√(c z) : ℂ) = 1 := by
        exact_mod_cast inv_mul_cancel₀ (Real.sqrt_pos.2 (hc_pos z)).ne'
      simp only [real_smul, map_mul, conj_ofReal]
      linear_combination -(conj (f j z) * g j z * (Real.exp (-φ z) : ℂ)) * hc1)
  rw [heq]
  exact (norm_inner_le_norm SF SG).trans
    (mul_le_mul hSF_n hSG_n (norm_nonneg _) (Real.sqrt_nonneg _))

variable [μ.IsAddHaarMeasure]

/-- **Global weighted `L²` Friedrichs–Hörmander coercivity** for `∂̄`-closed `(0, 1)`-forms. -/
theorem friedrichs_weighted_l2_estimate {φ c : (ι → ℂ) → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hc : Continuous c) (hc_pos : ∀ z, 0 < c z)
    (hlevi : ∀ z v : ι → ℂ, c z * ∑ j : ι, ‖v j‖ ^ 2 ≤ (leviForm φ z v v).re)
    {g : ι → (ι → ℂ) → ℂ} {θ : (ι → ℂ) → ℂ}
    (hg_mem : ∀ j, MemLp (g j) 2 (expWeightMeasure μ φ))
    (hθ_mem : MemLp θ 2 (expWeightMeasure μ φ)) (hg_closed : IsWeakDelBarClosedOn μ univ g)
    (hg_div : ∀ w : (ι → ℂ) → ℂ, ContDiff ℝ 2 w → HasCompactSupport w →
      ∑ j : ι, ∫ z, conj (conjWirtingerDeriv w z (Pi.single j 1)) * g j z * Real.exp (-φ z) ∂μ =
        ∫ z, conj (w z) * θ z * Real.exp (-φ z) ∂μ) :
    Integrable (fun z ↦ c z * (∑ j : ι, ‖g j z‖ ^ 2) * Real.exp (-φ z)) μ ∧
      ∫ z, c z * (∑ j : ι, ‖g j z‖ ^ 2) * Real.exp (-φ z) ∂μ ≤
        ∫ z, ‖θ z‖ ^ 2 * Real.exp (-φ z) ∂μ := by
  have hφ_cont : Continuous φ := hφ.continuous
  have hexp_cont : Continuous (fun z ↦ Real.exp (-φ z)) := Real.continuous_exp.comp hφ_cont.neg
  have hg_pair (j : ι) := (memLp_two_expWeightMeasure_iff hφ_cont.measurable).1 (hg_mem j)
  have hθ_l2 := ((memLp_two_expWeightMeasure_iff hφ_cont.measurable).1 hθ_mem).2
  obtain ⟨C, -, hcut⟩ := exists_cutoff_fderiv_bound (E := ι → ℂ)
  let Rn (n : ℕ) : ℝ := (n : ℝ) + 1
  have hRn_pos (n : ℕ) : 0 < Rn n := by positivity
  choose χ χ' hχ_sm hχ_01 hχ_one hχ_zero hχ_fd hχ_norm _ _ using fun n ↦ hcut 0 (Rn n) (hRn_pos n)
  have hχ_cpt (n : ℕ) : HasCompactSupport (χ n) :=
    HasCompactSupport.intro (isCompact_closedBall 0 (2 * Rn n)) fun z hz ↦
      hχ_zero n z (by simpa using hz)
  have hdχ_le (n : ℕ) (j : ι) (z : ι → ℂ) :
      ‖conjWirtingerDeriv (fun t ↦ (χ n t : ℂ)) z (Pi.single j 1)‖ ≤ C * (Rn n)⁻¹ ∧
        ‖wirtingerDeriv (fun t ↦ (χ n t : ℂ)) z (Pi.single j 1)‖ ≤ C * (Rn n)⁻¹ := by
    have hfd_le : ‖fderiv ℝ (fun t ↦ (χ n t : ℂ)) z‖ ≤ C * (Rn n)⁻¹ := by
      have hc_fd : HasFDerivAt (fun t ↦ (χ n t : ℂ)) (ofRealCLM.comp (χ' n z)) z :=
        ofRealCLM.hasFDerivAt.comp z (hχ_fd n z)
      rw [hc_fd.fderiv]
      exact (opNorm_le_bound _ (norm_nonneg (χ' n z)) fun v ↦ by
        simpa using (χ' n z).le_opNorm v).trans (hχ_norm n z)
    have hej : ‖(Pi.single j 1 : ι → ℂ)‖ ≤ 1 :=
      (pi_norm_le_iff_of_nonneg zero_le_one).2 fun r ↦ by by_cases hr : r = j <;> simp [hr]
    exact ⟨(norm_conjWirtingerDeriv_apply_le _ _ _).trans
        ((mul_le_of_le_one_right (norm_nonneg _) hej).trans hfd_le),
      (norm_wirtingerDeriv_apply_le _ _ _).trans
        ((mul_le_of_le_one_right (norm_nonneg _) hej).trans hfd_le)⟩
  let G_sum : ℝ := ∑ j : ι, ∫ z, ‖g j z‖ ^ 2 * Real.exp (-φ z) ∂μ
  let Θ_int : ℝ := ∫ z, ‖θ z‖ ^ 2 * Real.exp (-φ z) ∂μ
  let Bn (n : ℕ) : ℝ := exhaustionRHS (Fintype.card ι) C (Rn n) G_sum Θ_int
  let Fn (n : ℕ) (z : ι → ℂ) : ℝ := c z * (∑ j : ι, ‖χ n z • g j z‖ ^ 2) * Real.exp (-φ z)
  let F (z : ι → ℂ) : ℝ := c z * (∑ j : ι, ‖g j z‖ ^ 2) * Real.exp (-φ z)
  have hFn_pr (n : ℕ) : Integrable (Fn n) μ ∧ ∫ z, Fn n z ∂μ ≤ Bn n := by
    obtain ⟨hint, hle⟩ := cutoff_friedrichs_weighted_l2_estimate hφ hc hc_pos hlevi hg_mem hθ_mem
      hg_closed hg_div (hχ_sm n (⊤ : ℕ∞)) (hχ_cpt n)
    exact ⟨hint, hle.trans (cutoff_rhs_exhaustion_bound (fun j ↦ (hg_pair j).2) hθ_l2 (hRn_pos n)
      (hχ_01 n) (hdχ_le n))⟩
  have hRn_inv_lim : Tendsto (fun n ↦ (Rn n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hBn_lim : Tendsto Bn atTop (𝓝 Θ_int) := by
    rw [show Bn = fun n ↦ (1 + (Rn n)⁻¹) * Θ_int +
        C ^ 2 * Fintype.card ι * G_sum * (3 * (Rn n)⁻¹ ^ 2 + (Rn n)⁻¹) by
      ext n
      have := (hRn_pos n).ne'
      dsimp [Bn, exhaustionRHS]
      field_simp]
    simpa using (((tendsto_const_nhds (x := (1 : ℝ))).add hRn_inv_lim).mul_const Θ_int).add
      ((((hRn_inv_lim.pow 2).const_mul 3).add hRn_inv_lim).const_mul
        (C ^ 2 * Fintype.card ι * G_sum))
  have hF_nn (z : ι → ℂ) : 0 ≤ F z :=
    mul_nonneg (mul_nonneg (hc_pos z).le (sum_nonneg fun _ _ ↦ sq_nonneg _)) (Real.exp_nonneg _)
  have hFn_nn (n : ℕ) : 0 ≤ᶠ[ae μ] Fn n := .of_forall fun z ↦
    mul_nonneg (mul_nonneg (hc_pos z).le (sum_nonneg fun _ _ ↦ sq_nonneg _)) (Real.exp_nonneg _)
  have hFn_ev (z : ι → ℂ) : ∀ᶠ n in atTop, Fn n z = F z :=
    (Filter.eventually_ge_atTop (Nat.ceil ‖z‖)).mono fun n hn ↦ by
      simp [Fn, F, hχ_one n z (mem_closedBall_zero_iff.2
        ((Nat.le_ceil ‖z‖).trans ((Nat.cast_le.2 hn).trans (by dsimp [Rn]; linarith))))]
  have hlint_le : ∫⁻ z, ENNReal.ofReal (F z) ∂μ ≤ ENNReal.ofReal Θ_int :=
    calc ∫⁻ z, ENNReal.ofReal (F z) ∂μ = ∫⁻ z, liminf (fun n ↦ ENNReal.ofReal (Fn n z)) atTop ∂μ :=
          lintegral_congr fun z ↦ ((tendsto_const_nhds.congr' ((hFn_ev z).mono fun _ hn ↦
            congrArg ENNReal.ofReal hn.symm))).liminf_eq.symm
      _ ≤ liminf (fun n ↦ ∫⁻ z, ENNReal.ofReal (Fn n z) ∂μ) atTop :=
          lintegral_liminf_le' fun n ↦ (hFn_pr n).1.aemeasurable.ennreal_ofReal
      _ ≤ liminf (fun n ↦ ENNReal.ofReal (Bn n)) atTop := liminf_le_liminf (.of_forall fun n ↦
          (ofReal_integral_eq_lintegral_ofReal (hFn_pr n).1 (hFn_nn n)).symm ▸
            ENNReal.ofReal_le_ofReal (hFn_pr n).2)
      _ = ENNReal.ofReal Θ_int := (ENNReal.continuous_ofReal.tendsto _ |>.comp hBn_lim).liminf_eq
  have hF_int : Integrable F μ :=
    ⟨(hc.aestronglyMeasurable.mul
      (Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦ ((hg_pair j).1).norm.pow 2)).mul
      hexp_cont.aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_eNorm]
      simp_rw [fun z ↦ Real.eNorm_eq_ofReal (hF_nn z)]
      exact hlint_le.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨hF_int, (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ by positivity)).1 ?_⟩
  rwa [ofReal_integral_eq_lintegral_ofReal hF_int (.of_forall hF_nn)]

/-- Orthogonal projection `g` of a `C²_c` `(0, 1)`-form `ψ` onto `weakDelBarClosedSubspace μ
hφ.continuous`, preserving pairing with `f` and weak `ϑ_φ^{(1)}`-divergence `weightedDelBarAdjOne φ
ψ`. -/
theorem exists_memLp_isWeakDelBarClosedOn_div_eq {φ : (ι → ℂ) → ℝ} (hφ : ContDiff ℝ 2 φ)
    {f : ι → (ι → ℂ) → ℂ} (hf_mem : ∀ j, MemLp (f j) 2 (expWeightMeasure μ φ))
    (hf_closed : IsWeakDelBarClosedOn μ univ f) {ψ : ι → (ι → ℂ) → ℂ}
    (hψ : ∀ j, ContDiff ℝ 2 (ψ j) ∧ HasCompactSupport (ψ j)) :
    ∃ g : ι → (ι → ℂ) → ℂ,
      (∀ j, MemLp (g j) 2 (expWeightMeasure μ φ)) ∧
      (∑ j : ι, ∫ z, conj (f j z) * ψ j z * Real.exp (-φ z) ∂μ =
        ∑ j : ι, ∫ z, conj (f j z) * g j z * Real.exp (-φ z) ∂μ) ∧
      IsWeakDelBarClosedOn μ univ g ∧
      (∀ w : (ι → ℂ) → ℂ, ContDiff ℝ 2 w → HasCompactSupport w →
        ∑ j : ι, ∫ z, conj (conjWirtingerDeriv w z (Pi.single j 1)) * g j z * Real.exp (-φ z) ∂μ =
          ∫ z, conj (w z) * weightedDelBarAdjOne φ ψ z * Real.exp (-φ z) ∂μ) := by
  have hφ_cont : Continuous φ := hφ.continuous
  have hψ_mem (j : ι) := memLp_two_expWeightMeasure_of_continuous_hasCompactSupport (μ := μ)
    hφ_cont (hψ j).1.continuous (hψ j).2
  let Z1 := weakDelBarClosedSubspace μ hφ_cont
  have : CompleteSpace Z1 := (isClosed_weakDelBarClosedSubspace μ hφ_cont).completeSpace_coe
  obtain ⟨G_H1, hG_Z1, R_H1, hR_orth, hΨ_split⟩ :=
    Z1.exists_add_mem_mem_orthogonal (WithLp.toLp 2 fun j ↦ (hψ_mem j).toLp (ψ j))
  let g_fn (j : ι) : (ι → ℂ) → ℂ := (G_H1 j : (ι → ℂ) → ℂ)
  have hg_mem (j : ι) : MemLp (g_fn j) 2 (expWeightMeasure μ φ) := Lp.memLp (G_H1 j)
  have hpair {p : ι → (ι → ℂ) → ℂ} (hp : ∀ j, MemLp (p j) 2 (expWeightMeasure μ φ))
      (hpZ : (WithLp.toLp 2 fun j ↦ (hp j).toLp (p j)) ∈ Z1) :
      ∑ j : ι, ∫ z, conj (p j z) * ψ j z * Real.exp (-φ z) ∂μ =
        ∑ j : ι, ∫ z, conj (p j z) * g_fn j z * Real.exp (-φ z) ∂μ := by
    let P_H1 : PiLp 2 (fun _ : ι ↦ Lp ℂ 2 (expWeightMeasure μ φ)) :=
      WithLp.toLp 2 fun j ↦ (hp j).toLp (p j)
    have hinner {q : ι → (ι → ℂ) → ℂ} (hq : ∀ j, MemLp (q j) 2 (expWeightMeasure μ φ)) :
        ⟪P_H1, WithLp.toLp 2 fun j ↦ (hq j).toLp (q j)⟫_ℂ =
          ∑ j : ι, ∫ z, conj (p j z) * q j z * Real.exp (-φ z) ∂μ := by
      rw [PiLp.inner_apply]
      exact Finset.sum_congr rfl fun j _ ↦
        inner_toLp_expWeightMeasure hφ_cont.measurable (hp j) (hq j)
    have hG_eq : G_H1 = WithLp.toLp 2 fun j ↦ (hg_mem j).toLp (g_fn j) := by
      ext1 j; exact Lp.ext (hg_mem j).coeFn_toLp.symm
    rw [← hinner hψ_mem, hΨ_split, inner_add_right,
      (Submodule.mem_orthogonal Z1 R_H1).1 hR_orth P_H1 hpZ, add_zero, hG_eq, hinner hg_mem]
  have hf_ae (j : ι) : ((hf_mem j).toLp (f j) : (ι → ℂ) → ℂ) =ᵐ[μ] f j :=
    (ae_expWeightMeasure_iff hφ_cont.measurable).1 (hf_mem j).coeFn_toLp
  have hg_ae (j : ι) : (G_H1 j : (ι → ℂ) → ℂ) =ᵐ[μ] g_fn j := EventuallyEq.rfl
  refine ⟨g_fn, hg_mem, hpair hf_mem ((mem_weakDelBarClosedSubspace_iff hφ_cont hf_ae).2 hf_closed),
    (mem_weakDelBarClosedSubspace_iff hφ_cont hg_ae).1 hG_Z1, fun w hw hwc ↦ ?_⟩
  rw [← hpair
    (fun j ↦ memLp_conjWirtingerDeriv_expWeightMeasure (μ := μ) hφ_cont
      (hw.of_le (by norm_num)) hwc (Pi.single j 1))
    (conjWirtingerDeriv_mem_weakDelBarClosedSubspace hφ_cont hw hwc)]
  exact sum_integral_conj_conjWirtingerDeriv_eq_weightedDelBarAdjOne (μ := μ) isOpen_univ
    (hφ.contDiffOn.of_le (by norm_num)) (hw.contDiffOn.of_le (by norm_num))
    (fun j ↦ ((hψ j).1.of_le (by norm_num)).contDiffOn) (Or.inl ⟨hwc, subset_univ _⟩)

/-- **Orthogonal-projection Cauchy–Schwarz duality bound** for `weightedDelBarAdjOne`. -/
theorem norm_sum_integral_le_sqrt_mul_sqrt_weightedDelBarAdjOne {φ c : (ι → ℂ) → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hc : Continuous c) (hc_pos : ∀ z, 0 < c z)
    (hlevi : ∀ z v : ι → ℂ, c z * ∑ j : ι, ‖v j‖ ^ 2 ≤ (leviForm φ z v v).re)
    {f : ι → (ι → ℂ) → ℂ} (hf_mem : ∀ j, MemLp (f j) 2 (expWeightMeasure μ φ))
    (hvar_int : Integrable (fun z ↦ (∑ j : ι, ‖f j z‖ ^ 2) / c z * Real.exp (-φ z)) μ)
    (hf_closed : IsWeakDelBarClosedOn μ univ f) {ψ : ι → (ι → ℂ) → ℂ}
    (hψ : ∀ j, ContDiff ℝ 2 (ψ j) ∧ HasCompactSupport (ψ j)) :
    ‖∑ j : ι, ∫ z, conj (f j z) * ψ j z * Real.exp (-φ z) ∂μ‖ ≤
      √(∫ z, (∑ j : ι, ‖f j z‖ ^ 2) / c z * Real.exp (-φ z) ∂μ) *
        √(∫ z, ‖weightedDelBarAdjOne φ ψ z‖ ^ 2 * Real.exp (-φ z) ∂μ) := by
  obtain ⟨g, hg_mem, hsum_eq, hg_closed, hg_div⟩ :=
    exists_memLp_isWeakDelBarClosedOn_div_eq hφ hf_mem hf_closed hψ
  obtain ⟨hg_c_int, hg_c_le⟩ := friedrichs_weighted_l2_estimate hφ hc hc_pos hlevi hg_mem
    (memLp_weightedDelBarAdjOne_of_c2Compact μ hφ hψ) hg_closed hg_div
  rw [hsum_eq]
  exact (norm_inner_proj_le_sqrt_mul_norm hφ.continuous hc hc_pos
    (fun j ↦ ((memLp_two_expWeightMeasure_iff hφ.continuous.measurable).1 (hf_mem j)).1)
    hg_mem hvar_int hg_c_int).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hg_c_le) (Real.sqrt_nonneg _))

end Coercivity

end Complex
