module

public import PaperLib.Analysis.SeveralComplexVariablesDbar.CompoundProjection

import PaperLib.Analysis.SeveralComplexVariablesDbar.CompoundMollifier

/-!
# Fixed-Threshold Three-Weight Compound A Priori Curvature Estimate

Under standard Lean axioms, fixed-threshold three-weight Hörmander a priori curvature bound on an
open set
`U ⊆ Fin n → ℂ` with smooth strictly plurisubharmonic exhaustion `Ψt` and smooth plurisubharmonic
base weight `ρt`.

## Main declarations

* `Complex.compound_three_weight_curvature_est_of_nonneg`: for a weakly `∂̄`-closed `L²(U, φ₂)`
  form `g` whose formal `φ₂`-adjoint matches that of a `C²` compactly supported form `ψ` and whose
  compound Levi-form quadratic form `Q` of `ρt` is pointwise nonnegative on `U`, proves
  `∫_U Q * e^{-φ₃} ≤ 2 * Eθ`, where `Eθ` is the `φ₁`-weighted `L²` norm squared of
  `e^{-ψk} ϑ_{φ₂} ψ`.
* `Complex.compound_three_weight_curvature_est`: specialization to plurisubharmonic base weight
  `ρt`.
-/

@[expose] public section

open ComplexConjugate ContinuousLinearMap Filter Finset InnerProductSpace MeasureTheory Metric Set
  TauCeti TopologicalSpace
open scoped ComplexOrder ContDiff ENNReal Matrix NNReal Topology

namespace Complex

/-- **Fixed-threshold three-weight compound curvature a priori estimate (nonnegative compound
curvature)**: given an open domain `U ⊆ Fin n → ℂ` with exhaustion `Ψt`, smooth cutoffs `η m`,
convex ramps `γ`, `r`, and weights `φ₁ = ρt + r ∘ Ψt - γ ∘ Ψt`, `φ₂ = ρt + r ∘ Ψt`,
`φ₃ = ρt + r ∘ Ψt + γ ∘ Ψt`, any weakly `∂̄`-closed form `g ∈ L²(U, φ₂)` with `ϑ_{φ₂} g = ϑ_{φ₂} ψ`
whose compound Levi-form quadratic form `Q` with respect to `ρt` is pointwise nonnegative on `U`
satisfies `∫_U Q * e^{-φ₃} ≤ 2 * ∑_K ∫_U ‖e^{-γ ∘ Ψt} * ϑ_{φ₂} ψ K‖² * e^{-φ₁}`. -/
theorem compound_three_weight_curvature_est_of_nonneg {n q : ℕ}
    {U : Set (Fin n → ℂ)} (hU : IsOpen U)
    {Ψt ρt : (Fin n → ℂ) → ℝ}
    (hΨt_sm : ContDiffOn ℝ ∞ Ψt U)
    (hΨt_levi : ∀ z ∈ U, ∀ w : Fin n → ℂ, ∑ j : Fin n, ‖w j‖ ^ 2 ≤ (leviForm Ψt z w w).re)
    (hK_cpt : ∀ m : ℕ, IsCompact {z ∈ U | Ψt z ≤ (m : ℝ)})
    (hρt_c2 : ContDiffOn ℝ 2 ρt U)
    {η : ℕ → (Fin n → ℂ) → ℝ}
    (hη_sm : ∀ m, ContDiff ℝ ∞ (η m))
    (hη_01 : ∀ m z, 0 ≤ η m z ∧ η m z ≤ 1)
    (hη_one : ∀ m : ℕ, ∀ z ∈ {z ∈ U | Ψt z ≤ (m : ℝ)}, η m =ᶠ[𝓝 z] 1)
    (hη_cpt : ∀ m, HasCompactSupport (η m))
    (hη_ts : ∀ m, tsupport (η m) ⊆ {z ∈ U | Ψt z < ((m + 1 : ℕ) : ℝ)})
    {Sη : ℕ → ℝ} (hSη_nn : ∀ m, 0 ≤ Sη m)
    (hSη_bound : ∀ m z,
      ∑ j : Fin n, (‖dbarC (fun w ↦ (η m w : ℂ)) j z‖ ^ 2 +
        ‖wderivC (fun w ↦ (η m w : ℂ)) j z‖ ^ 2) ≤ Sη m)
    (k : ℕ) {γ r : ℝ → ℝ}
    (hγ_sm : ContDiff ℝ ∞ γ)
    (hγ_pos : ∀ t, 0 ≤ γ t ∧ 0 ≤ deriv γ t ∧ 0 ≤ iteratedDeriv 2 γ t)
    (hγ_ge : ∀ j : ℕ, ∀ t, ((k : ℝ) + 1) + (j : ℝ) + 1 ≤ t →
      Real.log ((Sη (k + j + 2) + 1) * (((k + j + 2 : ℕ) : ℝ) + 1)) ≤ γ t)
    (hr_sm : ContDiff ℝ ∞ r)
    (hr_pos : ∀ t, 0 ≤ r t ∧ 0 ≤ deriv r t ∧ 0 ≤ iteratedDeriv 2 r t)
    (hgrad_dom : ∀ z ∈ U,
      4 * ∑ j : Fin n, ‖wderivC (fun y ↦ (γ (Ψt y) : ℂ)) j z‖ ^ 2 ≤ deriv r (Ψt z))
    {ψ : c2CompactFormsOn U (q + 1)}
    {g : Finset (Fin n) → (Fin n → ℂ) → ℂ}
    (hQ_nn : ∀ z ∈ U,
      0 ≤ ∑ K ∈ powersetCard q (Finset.univ : Finset (Fin n)),
        (leviForm ρt z (signedFormSlice g K z) (signedFormSlice g K z)).re)
    (hg_mem₂ : ∀ I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)),
      MemLp (g I) 2 (expWeightMeasure ((piMeasure n).restrict U)
        (U.indicator (fun z ↦ ρt z + r (Ψt z)))))
    (hg_cl : HasWeakDelBarFormOn (piMeasure n) U (q + 1) g 0)
    (hg_adj₂ : HasWeakDelBarAdjOn (piMeasure n) U (fun z ↦ ρt z + r (Ψt z)) q g
      (weightedDelBarAdj (fun z ↦ ρt z + r (Ψt z)) ψ.val))
    (hθ₁_prop : ∀ K ∈ powersetCard q (Finset.univ : Finset (Fin n)),
      Continuous (fun z ↦ (Real.exp (-γ (Ψt z)) : ℂ) *
          weightedDelBarAdj (fun w ↦ ρt w + r (Ψt w)) ψ.val K z) ∧
        HasCompactSupport (fun z ↦ (Real.exp (-γ (Ψt z)) : ℂ) *
          weightedDelBarAdj (fun w ↦ ρt w + r (Ψt w)) ψ.val K z) ∧
        tsupport (fun z ↦ (Real.exp (-γ (Ψt z)) : ℂ) *
          weightedDelBarAdj (fun w ↦ ρt w + r (Ψt w)) ψ.val K z) ⊆ U ∧
        MemLp (fun z ↦ (Real.exp (-γ (Ψt z)) : ℂ) *
            weightedDelBarAdj (fun w ↦ ρt w + r (Ψt w)) ψ.val K z) 2
          (expWeightMeasure ((piMeasure n).restrict U)
            (U.indicator (fun z ↦ ρt z + r (Ψt z) - γ (Ψt z))))) :
    let μ := piMeasure n
    let φ₁ : (Fin n → ℂ) → ℝ := fun z ↦ ρt z + r (Ψt z) - γ (Ψt z)
    let φ₂ : (Fin n → ℂ) → ℝ := fun z ↦ ρt z + r (Ψt z)
    let φ₃ : (Fin n → ℂ) → ℝ := fun z ↦ ρt z + r (Ψt z) + γ (Ψt z)
    let Q (z : Fin n → ℂ) : ℝ :=
      ∑ K ∈ powersetCard q (Finset.univ : Finset (Fin n)),
        (leviForm ρt z (signedFormSlice g K z) (signedFormSlice g K z)).re
    IntegrableOn (fun z ↦ Q z * Real.exp (-φ₃ z)) U μ ∧
      ∫ z in U, Q z * Real.exp (-φ₃ z) ∂μ ≤
        2 * ∑ K ∈ powersetCard q (Finset.univ : Finset (Fin n)),
          ∫ z in U, ‖(Real.exp (-γ (Ψt z)) : ℂ) *
            weightedDelBarAdj φ₂ ψ.val K z‖ ^ 2 * Real.exp (-φ₁ z) ∂μ := by
  classical
  intro μ φ₁ φ₂ φ₃ Q
  let ψk : (Fin n → ℂ) → ℝ := γ ∘ Ψt
  let χk : (Fin n → ℂ) → ℝ := r ∘ Ψt
  let Kset (m : ℕ) : Set (Fin n → ℂ) := {z ∈ U | Ψt z ≤ (m : ℝ)}
  let Oset (m : ℕ) : Set (Fin n → ℂ) := {z ∈ U | Ψt z < (m : ℝ)}
  let ηC (m : ℕ) (z : Fin n → ℂ) : ℂ := (η m z : ℂ)
  let Mγ (j : ℕ) : ℝ := Real.log ((Sη (k + j + 2) + 1) * (((k + j + 2 : ℕ) : ℝ) + 1))
  let θ₁ (ψ₀ : Finset (Fin n) → (Fin n → ℂ) → ℂ) (K : Finset (Fin n)) (z : Fin n → ℂ) : ℂ :=
    (Real.exp (-ψk z) : ℂ) * weightedDelBarAdj φ₂ ψ₀ K z
  have hK_sub (m : ℕ) : Kset m ⊆ U := fun _ hz ↦ hz.1
  have hO_open (m : ℕ) : IsOpen (Oset m) :=
    hΨt_sm.continuousOn.isOpen_inter_preimage hU isOpen_Iio
  have hO_sub (m : ℕ) : Oset m ⊆ U := fun _ hz ↦ hz.1
  have hK_sub_O (m : ℕ) : Kset m ⊆ Oset (m + 1) := fun z ⟨hzU, hle⟩ ↦
    ⟨hzU, by push_cast; linarith⟩
  have hO_sub_K (m : ℕ) : Oset m ⊆ Kset m := fun z ⟨hzU, hlt⟩ ↦ ⟨hzU, hlt.le⟩
  have hψk_sm : ContDiffOn ℝ ∞ ψk U := hγ_sm.comp_contDiffOn hΨt_sm
  have hχk_sm : ContDiffOn ℝ ∞ χk U := hr_sm.comp_contDiffOn hΨt_sm
  have hφ₁_c2 : ContDiffOn ℝ 2 φ₁ U :=
    (hρt_c2.add (hχk_sm.of_le (by simp))).sub (hψk_sm.of_le (by simp))
  have hφ₂_c2 : ContDiffOn ℝ 2 φ₂ U := hρt_c2.add (hχk_sm.of_le (by simp))
  have hφ₃_c2 : ContDiffOn ℝ 2 φ₃ U := hφ₂_c2.add (hψk_sm.of_le (by simp))
  have hφ₁_meas : Measurable (U.indicator φ₁) :=
    measurable_indicator_of_continuousOn_open hU hφ₁_c2.continuousOn
  have hφ₂_meas : Measurable (U.indicator φ₂) :=
    measurable_indicator_of_continuousOn_open hU hφ₂_c2.continuousOn
  let θ₃ (K : Finset (Fin n)) (z : Fin n → ℂ) : ℂ :=
    weightedDelBarAdj φ₂ ψ.val K z +
      ∑ j ∈ Finset.univ \ K, (-1 : ℂ) ^ #{i ∈ K | i < j} *
        wderivC (fun y ↦ (ψk y : ℂ)) j z * g (insert j K) z
  have hg_adj₃ : HasWeakDelBarAdjOn μ U φ₃ q g θ₃ :=
    hasWeakDelBarAdjOn_add_weight hU hφ₂_c2.continuousOn (hψk_sm.of_le (by simp)) hg_adj₂
  let Eθ : ℝ := ∑ K ∈ powersetCard q (Finset.univ : Finset (Fin n)),
    ∫ z in U, ‖θ₁ ψ.val K z‖ ^ 2 * Real.exp (-φ₁ z) ∂μ
  have hEθ_nn : 0 ≤ Eθ := Finset.sum_nonneg fun _ _ ↦
    setIntegral_nonneg hU.measurableSet fun _ _ ↦ mul_nonneg (sq_nonneg _) (Real.exp_nonneg _)
  let Gnorm : ℝ := ∑ I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)),
    ∫ z in U, ‖g I z‖ ^ 2 * Real.exp (-φ₂ z) ∂μ
  have hGnorm_nn : 0 ≤ Gnorm := Finset.sum_nonneg fun _ _ ↦
    setIntegral_nonneg hU.measurableSet fun _ _ ↦ mul_nonneg (sq_nonneg _) (Real.exp_nonneg _)
  have hg_int₂ (I : Finset (Fin n))
      (hI : I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n))) :
      IntegrableOn (fun z ↦ ‖g I z‖ ^ 2 * Real.exp (-φ₂ z)) U μ :=
    (integrableOn_exp_neg_iff_indicator_open hU).2
      ((memLp_two_expWeightMeasure_iff hφ₂_meas).1 (hg_mem₂ I hI)).2
  have hg_measU (I : Finset (Fin n))
      (hI : I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n))) :
      AEStronglyMeasurable (g I) (μ.restrict U) :=
    ((memLp_two_expWeightMeasure_iff hφ₂_meas).1 (hg_mem₂ I hI)).1
  -- `g I` lies in unweighted `L²(Oset m, μ)` for every `m`.
  have hg_memO (m : ℕ) (I : Finset (Fin n))
      (hI : I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n))) :
      MemLp (g I) 2 (μ.restrict (Oset m)) := by
    have hexp_c : ContinuousOn (fun z ↦ Real.exp (φ₂ z)) (Kset m) :=
      Real.continuous_exp.comp_continuousOn (hφ₂_c2.continuousOn.mono (hK_sub m))
    obtain ⟨C, hC⟩ := (hK_cpt m).exists_bound_of_continuousOn hexp_c
    have hm_meas : AEStronglyMeasurable (g I) (μ.restrict (Oset m)) :=
      (hg_measU I hI).mono_measure (Measure.restrict_mono (hO_sub m) le_rfl)
    rw [memLp_two_iff_integrable_sq_norm hm_meas]
    refine (((hg_int₂ I hI).mono_set (hO_sub m)).const_mul (max C 0)).mono'
      (hm_meas.norm.pow 2) ?_
    refine (ae_restrict_iff' (hO_open m).measurableSet).2 (.of_forall fun z hz ↦ ?_)
    have hleC : Real.exp (φ₂ z) ≤ max C 0 :=
      (Real.norm_of_nonneg (Real.exp_nonneg _) ▸ hC z (hO_sub_K m hz)).trans (le_max_left _ _)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hexp1 : Real.exp (φ₂ z) * Real.exp (-φ₂ z) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc ‖g I z‖ ^ 2 = Real.exp (φ₂ z) * (‖g I z‖ ^ 2 * Real.exp (-φ₂ z)) := by
          linear_combination -‖g I z‖ ^ 2 * hexp1
      _ ≤ max C 0 * (‖g I z‖ ^ 2 * Real.exp (-φ₂ z)) :=
          mul_le_mul_of_nonneg_right hleC (mul_nonneg (sq_nonneg _) (Real.exp_nonneg _))
  -- Step A: For every compact sublevel `Kset m₀`, `∫_{Kset m₀} Q * e^{-φ₃} ≤ 2 * Eθ`.
  have hK_est (m₀ : ℕ) :
      ∫ z in Kset m₀, Q z * Real.exp (-φ₃ z) ∂μ ≤ 2 * Eθ := by
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    let ε : ℝ := min 1 (δ / (2 * Eθ + 1))
    have hε_pos : 0 < ε := lt_min zero_lt_one (div_pos hδ (by linarith))
    have hε_le1 : ε ≤ 1 := min_le_left _ _
    have h2ε_le : 2 * (1 + ε) * Eθ ≤ 2 * Eθ + δ := by
      have hε_le2 : ε ≤ δ / (2 * Eθ + 1) := min_le_right _ _
      have h1 : 2 * Eθ * ε ≤ 2 * Eθ * (δ / (2 * Eθ + 1)) :=
        mul_le_mul_of_nonneg_left hε_le2 (by linarith)
      have h2 : 2 * Eθ * (δ / (2 * Eθ + 1)) ≤ δ := by
        rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith
      linarith
    suffices hlim_est : ∫ z in Kset m₀, Q z * Real.exp (-φ₃ z) ∂μ ≤ 2 * (1 + ε) * Eθ by
      linarith
    -- Bound for each `m ≥ max m₀ (k + 2)`.
    let C_err : ℝ := ((Nat.choose n (q + 2) * (q + 2) : ℝ) +
        (1 + ε⁻¹) * (Nat.choose n q * (n : ℝ))) * Gnorm
    have hm_est (m : ℕ) (hm0 : m₀ ≤ m) (hmk : k + 2 ≤ m) :
        ∫ z in Kset m₀, Q z * Real.exp (-φ₃ z) ∂μ ≤
          2 * (1 + ε) * Eθ + C_err * ((m : ℝ) + 1)⁻¹ := by
      have hO_sub2 : Oset (m + 2) ⊆ U := hO_sub (m + 2)
      have hη_sub2 : tsupport (η m) ⊆ Oset (m + 2) :=
        (hη_ts m).trans ((hO_sub_K (m + 1)).trans (hK_sub_O (m + 1)))
      -- `θ₃ K ∈ L²(Oset (m + 2), μ)`
      have hθ₃_memO (K : Finset (Fin n))
          (hK : K ∈ powersetCard q (Finset.univ : Finset (Fin n))) :
          MemLp (θ₃ K) 2 (μ.restrict (Oset (m + 2))) := by
        have hfin : Fact (μ (Oset (m + 2)) < ⊤) :=
          ⟨(measure_mono (hO_sub_K (m + 2))).trans_lt (hK_cpt (m + 2)).measure_lt_top⟩
        have h1_cont : ContinuousOn (weightedDelBarAdj φ₂ ψ.val K) (Kset (m + 2)) := by
          have hc : ContinuousOn (weightedDelBarAdj φ₂ ψ.val K) U := by
            rw [funext (weightedDelBarAdj_def φ₂ ψ.val K)]
            refine (continuousOn_finsetSum _ fun j hj ↦ ?_).neg
            have hI : insert j K ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)) :=
              Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, by
                rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.1 hj).2,
                  (Finset.mem_powersetCard.1 hK).2]⟩
            exact continuousOn_const.mul
              ((contDiffOn_twistedWirtingerDeriv_of_isOpen hU (m := 0) hφ₂_c2
                ((ψ.property _ hI).1.contDiffOn.of_le (by norm_num)) (by norm_num) j).continuousOn)
          exact hc.mono (hK_sub (m + 2))
        obtain ⟨B1, hB1⟩ := (hK_cpt (m + 2)).exists_bound_of_continuousOn h1_cont
        have h1_mem : MemLp (weightedDelBarAdj φ₂ ψ.val K) 2 (μ.restrict (Oset (m + 2))) :=
          MemLp.of_bound
            ((h1_cont.mono (hO_sub_K (m + 2))).aestronglyMeasurable
              (hO_open (m + 2)).measurableSet)
            B1 ((ae_restrict_iff' (hO_open (m + 2)).measurableSet).2
              (.of_forall fun z hz ↦ hB1 z (hO_sub_K (m + 2) hz)))
        have h2_mem : MemLp (fun z ↦ ∑ j ∈ Finset.univ \ K, (-1 : ℂ) ^ #{i ∈ K | i < j} *
            wderivC (fun y ↦ (ψk y : ℂ)) j z * g (insert j K) z) 2
            (μ.restrict (Oset (m + 2))) := by
          refine memLp_finsetSum _ fun j hj ↦ ?_
          have hI : insert j K ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)) :=
            Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, by
              rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.1 hj).2,
                (Finset.mem_powersetCard.1 hK).2]⟩
          have hw_cont : ContinuousOn (fun z ↦ (-1 : ℂ) ^ #{i ∈ K | i < j} *
              wderivC (fun y ↦ (ψk y : ℂ)) j z) U := by
            have hdf := ((Complex.ofRealCLM.contDiff.comp_contDiffOn hψk_sm).fderiv_of_isOpen hU
              (m := 0) (by simp)).continuousOn
            refine continuousOn_const.mul (show ContinuousOn
              (fun z ↦ wderivC (fun y ↦ (ψk y : ℂ)) j z) U from ?_)
            simp only [wderivC_def, wirtingerDeriv_apply]
            exact (((hdf.clm_apply continuousOn_const).sub
              ((hdf.clm_apply continuousOn_const).const_smul Complex.I)).const_smul (2 : ℂ)⁻¹)
          obtain ⟨B2, hB2⟩ :=
            (hK_cpt (m + 2)).exists_bound_of_continuousOn (hw_cont.mono (hK_sub (m + 2)))
          refine MemLp.of_le_mul (c := max B2 0) (hg_memO (m + 2) _ hI)
            (((hw_cont.mono hO_sub2).aestronglyMeasurable (hO_open (m + 2)).measurableSet).mul
              (hg_memO (m + 2) _ hI).aestronglyMeasurable) ?_
          refine (ae_restrict_iff' (hO_open (m + 2)).measurableSet).2 (.of_forall fun z hz ↦ ?_)
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right
            ((hB2 z (hO_sub_K (m + 2) hz)).trans (le_max_left _ _)) (norm_nonneg _)
        exact h1_mem.add h2_mem
      have hcut := cutoff_compound_hormander_estimate (μ := μ) (hO_open (m + 2))
        (hφ₃_c2.mono hO_sub2) q (hg_memO (m + 2)) (fun _ _ ↦ MemLp.zero) hθ₃_memO
        (hg_cl.mono hO_sub2) (hg_adj₃.mono hO_sub2) (hη_sm m) (hη_cpt m) hη_sub2
      dsimp only at hcut
      -- On `Oset (m + 1) \ Kset m`, `e^{-ψk} * (∑ ‖∂̄η‖² + ‖∂η‖²) ≤ (m + 1)⁻¹`.
      have hgrad_η_small (z : Fin n → ℂ) :
          Real.exp (-ψk z) *
              (∑ j : Fin n, (‖dbarC (ηC m) j z‖ ^ 2 + ‖wderivC (ηC m) j z‖ ^ 2)) ≤
            ((m : ℝ) + 1)⁻¹ := by
        by_cases hzK : z ∈ Kset m
        · have h1 : ηC m =ᶠ[𝓝 z] 1 :=
            (hη_one m z hzK).mono fun y hy ↦ by simp [ηC, hy]
          have h0 : ∑ j : Fin n, (‖dbarC (ηC m) j z‖ ^ 2 + ‖wderivC (ηC m) j z‖ ^ 2) = 0 :=
            Finset.sum_eq_zero fun j _ ↦ by
              have hd1 : dbarC (ηC m) j z = 0 := by
                rw [dbarC_def, h1.conjWirtingerDeriv_eq, conjWirtingerDeriv_apply]; simp
              have hd2 : wderivC (ηC m) j z = 0 := by
                rw [wderivC_def, h1.wirtingerDeriv_eq, wirtingerDeriv_apply]; simp
              simp [hd1, hd2]
          rw [h0, mul_zero]; positivity
        · by_cases hzS : z ∈ tsupport (η m)
          · have hzU : z ∈ U := hO_sub (m + 1) (hη_ts m hzS)
            have hgt : (m : ℝ) < Ψt z := by
              by_contra hle; push Not at hle; exact hzK ⟨hzU, hle⟩
            let j : ℕ := m - (k + 2)
            have hkj : ((k : ℝ) + 1) + (j : ℝ) + 1 ≤ Ψt z := by
              have hm_eq : k + j + 2 = m := by omega
              have : ((k : ℝ) + 1) + (j : ℝ) + 1 = (m : ℝ) := by
                exact_mod_cast (by omega : k + 1 + j + 1 = m)
              linarith
            have hγ_lo : Mγ j ≤ ψk z := hγ_ge j (Ψt z) hkj
            have hmj : k + j + 2 = m := by omega
            have hMγ_eq : Mγ j = Real.log ((Sη m + 1) * ((m : ℝ) + 1)) := by
              simp only [Mγ, hmj]
            have harg_pos : 0 < (Sη m + 1) * ((m : ℝ) + 1) := by
              have := hSη_nn m; positivity
            have hexp_le : Real.exp (-ψk z) ≤ ((Sη m + 1) * ((m : ℝ) + 1))⁻¹ := by
              rw [Real.exp_neg]
              exact inv_anti₀ harg_pos (by
                rw [← Real.exp_log harg_pos]; exact Real.exp_le_exp.2 (hMγ_eq ▸ hγ_lo))
            calc Real.exp (-ψk z) *
                  (∑ j : Fin n, (‖dbarC (ηC m) j z‖ ^ 2 + ‖wderivC (ηC m) j z‖ ^ 2))
                ≤ ((Sη m + 1) * ((m : ℝ) + 1))⁻¹ * Sη m :=
                  mul_le_mul hexp_le (hSη_bound m z)
                    (Finset.sum_nonneg fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _))
                    (by positivity)
              _ ≤ ((Sη m + 1) * ((m : ℝ) + 1))⁻¹ * (Sη m + 1) :=
                  mul_le_mul_of_nonneg_left (by linarith) (by positivity)
              _ = ((m : ℝ) + 1)⁻¹ := by
                  have hne : Sη m + 1 ≠ 0 := by have := hSη_nn m; positivity
                  field_simp [hne]
          · have h0 : ηC m =ᶠ[𝓝 z] 0 :=
              (notMem_tsupport_iff_eventuallyEq.1 hzS).mono fun y hy ↦ by simp [ηC, hy]
            have hs0 : ∑ j : Fin n, (‖dbarC (ηC m) j z‖ ^ 2 + ‖wderivC (ηC m) j z‖ ^ 2) = 0 :=
              Finset.sum_eq_zero fun j _ ↦ by
                have hd1 : dbarC (ηC m) j z = 0 := by
                  rw [dbarC_def, h0.conjWirtingerDeriv_eq, conjWirtingerDeriv_apply]; simp
                have hd2 : wderivC (ηC m) j z = 0 := by
                  rw [wderivC_def, h0.wirtingerDeriv_eq, wirtingerDeriv_apply]; simp
                simp [hd1, hd2]
            rw [hs0, mul_zero]; positivity
      -- Bound curl term on RHS of `hcut`.
      have hcurl_le :
          ∑ M ∈ powersetCard (q + 2) (Finset.univ : Finset (Fin n)),
              ∫ z, ‖ηC m z * 0 + ∑ j ∈ M, (-1 : ℂ) ^ #{i ∈ M | i < j} *
                conjWirtingerDeriv (ηC m) z (Pi.single j 1) * g (M.erase j) z‖ ^ 2 *
                Real.exp (-φ₃ z) ∂μ ≤
            (Nat.choose n (q + 2) * (q + 2) : ℝ) * Gnorm * ((m : ℝ) + 1)⁻¹ := by
        have hterm (M : Finset (Fin n))
            (hM : M ∈ powersetCard (q + 2) (Finset.univ : Finset (Fin n))) :
            ∫ z, ‖ηC m z * 0 + ∑ j ∈ M, (-1 : ℂ) ^ #{i ∈ M | i < j} *
                conjWirtingerDeriv (ηC m) z (Pi.single j 1) * g (M.erase j) z‖ ^ 2 *
                Real.exp (-φ₃ z) ∂μ ≤
              (q + 2 : ℝ) * ((m : ℝ) + 1)⁻¹ * Gnorm := by
          have hpt (z : Fin n → ℂ) :
              ‖ηC m z * 0 + ∑ j ∈ M, (-1 : ℂ) ^ #{i ∈ M | i < j} *
                  conjWirtingerDeriv (ηC m) z (Pi.single j 1) * g (M.erase j) z‖ ^ 2 *
                  Real.exp (-φ₃ z) ≤
                (q + 2 : ℝ) * ((m : ℝ) + 1)⁻¹ *
                  ∑ I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)),
                    ‖g I z‖ ^ 2 * Real.exp (-φ₂ z) := by
            rw [mul_zero, zero_add]
            have hcs : ‖∑ j ∈ M, (-1 : ℂ) ^ #{i ∈ M | i < j} *
                  dbarC (ηC m) j z * g (M.erase j) z‖ ^ 2 ≤
                (M.card : ℝ) * ∑ j ∈ M, ‖dbarC (ηC m) j z‖ ^ 2 * ‖g (M.erase j) z‖ ^ 2 := by
              have h1 : ‖∑ j ∈ M, (-1 : ℂ) ^ #{i ∈ M | i < j} *
                    dbarC (ηC m) j z * g (M.erase j) z‖ ≤
                  ∑ j ∈ M, (1 : ℝ) * (‖dbarC (ηC m) j z‖ * ‖g (M.erase j) z‖) :=
                (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ by
                  rw [one_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
                    one_mul])
              have h2 := (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans
                (Finset.sum_mul_sq_le_sq_mul_sq M (fun _ ↦ (1 : ℝ))
                  (fun j ↦ ‖dbarC (ηC m) j z‖ * ‖g (M.erase j) z‖))
              simpa only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, mul_pow] using h2
            have hMcard : (M.card : ℝ) = (q + 2 : ℝ) := by
              exact_mod_cast (Finset.mem_powersetCard.1 hM).2
            have hsum_le : ∑ j ∈ M, ‖dbarC (ηC m) j z‖ ^ 2 * ‖g (M.erase j) z‖ ^ 2 ≤
                (∑ j : Fin n, (‖dbarC (ηC m) j z‖ ^ 2 + ‖wderivC (ηC m) j z‖ ^ 2)) *
                  ∑ I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)), ‖g I z‖ ^ 2 := by
              calc ∑ j ∈ M, ‖dbarC (ηC m) j z‖ ^ 2 * ‖g (M.erase j) z‖ ^ 2
                  ≤ ∑ j ∈ M, ‖dbarC (ηC m) j z‖ ^ 2 *
                      ∑ I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)), ‖g I z‖ ^ 2 := by
                    refine Finset.sum_le_sum fun j hj ↦ ?_
                    have hIm : M.erase j ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)) :=
                      Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, by
                        rw [Finset.card_erase_of_mem hj, (Finset.mem_powersetCard.1 hM).2]; rfl⟩
                    exact mul_le_mul_of_nonneg_left
                      (Finset.single_le_sum (f := fun I ↦ ‖g I z‖ ^ 2)
                        (fun _ _ ↦ sq_nonneg _) hIm) (sq_nonneg _)
                _ = (∑ j ∈ M, ‖dbarC (ηC m) j z‖ ^ 2) *
                      ∑ I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)), ‖g I z‖ ^ 2 :=
                    (Finset.sum_mul _ _ _).symm
                _ ≤ (∑ j : Fin n, (‖dbarC (ηC m) j z‖ ^ 2 + ‖wderivC (ηC m) j z‖ ^ 2)) *
                      ∑ I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)), ‖g I z‖ ^ 2 := by
                    refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
                    exact (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _).trans
                      (Finset.sum_le_sum fun j _ ↦ le_add_of_nonneg_right (sq_nonneg _))
            have hexp_split : Real.exp (-φ₃ z) = Real.exp (-ψk z) * Real.exp (-φ₂ z) := by
              simp only [φ₃, φ₂, ψk, Function.comp_apply, neg_add, Real.exp_add]; ring
            rw [hexp_split]
            calc ‖∑ j ∈ M, (-1 : ℂ) ^ #{i ∈ M | i < j} *
                    dbarC (ηC m) j z * g (M.erase j) z‖ ^ 2 *
                    (Real.exp (-ψk z) * Real.exp (-φ₂ z))
                ≤ ((q + 2 : ℝ) * ((∑ j : Fin n, (‖dbarC (ηC m) j z‖ ^ 2 +
                      ‖wderivC (ηC m) j z‖ ^ 2)) *
                    ∑ I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)), ‖g I z‖ ^ 2)) *
                    (Real.exp (-ψk z) * Real.exp (-φ₂ z)) := by
                  rw [← hMcard]
                  exact mul_le_mul_of_nonneg_right
                    (hcs.trans (mul_le_mul_of_nonneg_left hsum_le (Nat.cast_nonneg _)))
                    (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))
              _ = (q + 2 : ℝ) * (Real.exp (-ψk z) *
                    ∑ j : Fin n, (‖dbarC (ηC m) j z‖ ^ 2 + ‖wderivC (ηC m) j z‖ ^ 2)) *
                    ((∑ I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)), ‖g I z‖ ^ 2) *
                      Real.exp (-φ₂ z)) := by ring
              _ ≤ (q + 2 : ℝ) * ((m : ℝ) + 1)⁻¹ *
                    ((∑ I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)), ‖g I z‖ ^ 2) *
                      Real.exp (-φ₂ z)) :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left (hgrad_η_small z) (by positivity))
                    (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Real.exp_nonneg _))
              _ = (q + 2 : ℝ) * ((m : ℝ) + 1)⁻¹ *
                    ∑ I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)),
                      ‖g I z‖ ^ 2 * Real.exp (-φ₂ z) := by rw [Finset.sum_mul]
          have hdrop :
              ∫ z, ‖ηC m z * 0 + ∑ j ∈ M, (-1 : ℂ) ^ #{i ∈ M | i < j} *
                  conjWirtingerDeriv (ηC m) z (Pi.single j 1) * g (M.erase j) z‖ ^ 2 *
                  Real.exp (-φ₃ z) ∂μ =
                ∫ z in U, ‖ηC m z * 0 + ∑ j ∈ M, (-1 : ℂ) ^ #{i ∈ M | i < j} *
                  conjWirtingerDeriv (ηC m) z (Pi.single j 1) * g (M.erase j) z‖ ^ 2 *
                  Real.exp (-φ₃ z) ∂μ := by
            symm
            refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ ?_
            have h0 : ηC m =ᶠ[𝓝 z] 0 :=
              (notMem_tsupport_iff_eventuallyEq.1 fun hm ↦
                hz (hO_sub (m + 1) (hη_ts m hm))).mono fun y hy ↦ by simp [ηC, hy]
            have hs0 : ∑ j ∈ M, (-1 : ℂ) ^ #{i ∈ M | i < j} *
                conjWirtingerDeriv (ηC m) z (Pi.single j 1) * g (M.erase j) z = 0 :=
              Finset.sum_eq_zero fun j _ ↦ by
                rw [h0.conjWirtingerDeriv_eq, conjWirtingerDeriv_apply]; simp
            simp [hs0]
          have hR_int : IntegrableOn (fun z ↦ (q + 2 : ℝ) * ((m : ℝ) + 1)⁻¹ *
              ∑ I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)),
                ‖g I z‖ ^ 2 * Real.exp (-φ₂ z)) U μ :=
            (integrable_finsetSum _ fun I hI ↦ hg_int₂ I hI).const_mul _
          have hL_meas : AEStronglyMeasurable (fun z ↦ ‖ηC m z * 0 +
              ∑ j ∈ M, (-1 : ℂ) ^ #{i ∈ M | i < j} *
                conjWirtingerDeriv (ηC m) z (Pi.single j 1) * g (M.erase j) z‖ ^ 2 *
              Real.exp (-φ₃ z)) (μ.restrict U) := by
            have hηC_sm : ContDiff ℝ ∞ (ηC m) := Complex.ofRealCLM.contDiff.comp (hη_sm m)
            have hsum_m : AEStronglyMeasurable (fun z ↦ ∑ j ∈ M, (-1 : ℂ) ^ #{i ∈ M | i < j} *
                conjWirtingerDeriv (ηC m) z (Pi.single j 1) * g (M.erase j) z) (μ.restrict U) := by
              refine Finset.aestronglyMeasurable_fun_sum M fun j hj ↦ ?_
              have hIm : M.erase j ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)) :=
                Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, by
                  rw [Finset.card_erase_of_mem hj, (Finset.mem_powersetCard.1 hM).2]; rfl⟩
              have hd_cont : Continuous fun z ↦ conjWirtingerDeriv (ηC m) z (Pi.single j 1) := by
                have d := (hηC_sm.of_le (by simp)).continuous_fderiv one_ne_zero
                simp only [conjWirtingerDeriv_apply]
                exact (((d.clm_apply continuous_const).add
                  ((d.clm_apply continuous_const).const_smul Complex.I)).const_smul (2 : ℂ)⁻¹)
              exact (aestronglyMeasurable_const.mul hd_cont.aestronglyMeasurable).mul
                (hg_measU _ hIm)
            exact ((hsum_m.norm.pow 2).mul
              (Real.continuous_exp.comp_continuousOn hφ₃_c2.continuousOn.neg
                |>.aestronglyMeasurable hU.measurableSet)).congr (.of_forall fun z ↦ by simp)
          have hL_int : IntegrableOn (fun z ↦ ‖ηC m z * 0 +
              ∑ j ∈ M, (-1 : ℂ) ^ #{i ∈ M | i < j} *
                conjWirtingerDeriv (ηC m) z (Pi.single j 1) * g (M.erase j) z‖ ^ 2 *
              Real.exp (-φ₃ z)) U μ :=
            hR_int.mono' hL_meas (.of_forall fun z ↦ by
              rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_nonneg _))]
              exact hpt z)
          rw [hdrop]
          calc ∫ z in U, ‖ηC m z * 0 + ∑ j ∈ M, (-1 : ℂ) ^ #{i ∈ M | i < j} *
                  conjWirtingerDeriv (ηC m) z (Pi.single j 1) * g (M.erase j) z‖ ^ 2 *
                  Real.exp (-φ₃ z) ∂μ
              ≤ ∫ z in U, (q + 2 : ℝ) * ((m : ℝ) + 1)⁻¹ *
                  ∑ I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)),
                    ‖g I z‖ ^ 2 * Real.exp (-φ₂ z) ∂μ :=
                integral_mono hL_int hR_int hpt
            _ = (q + 2 : ℝ) * ((m : ℝ) + 1)⁻¹ * Gnorm := by
                rw [integral_const_mul, integral_finsetSum _ fun I hI ↦ hg_int₂ I hI]
        calc ∑ M ∈ powersetCard (q + 2) (Finset.univ : Finset (Fin n)),
                ∫ z, ‖ηC m z * 0 + ∑ j ∈ M, (-1 : ℂ) ^ #{i ∈ M | i < j} *
                  conjWirtingerDeriv (ηC m) z (Pi.single j 1) * g (M.erase j) z‖ ^ 2 *
                  Real.exp (-φ₃ z) ∂μ
            ≤ ∑ _M ∈ powersetCard (q + 2) (Finset.univ : Finset (Fin n)),
                (q + 2 : ℝ) * ((m : ℝ) + 1)⁻¹ * Gnorm := Finset.sum_le_sum hterm
          _ = (Nat.choose n (q + 2) * (q + 2) : ℝ) * Gnorm * ((m : ℝ) + 1)⁻¹ := by
              rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
                nsmul_eq_mul]; ring
      -- Bound adjoint term on RHS of `hcut`, keeping the `χk`-absorbable piece explicit.
      let AbsTerm (K : Finset (Fin n)) (z : Fin n → ℂ) : ℝ :=
        (η m z) ^ 2 * deriv r (Ψt z) *
          (∑ j : Fin n, ‖signedFormSlice g K z j‖ ^ 2) * Real.exp (-φ₃ z)
      have hAbs_int (K : Finset (Fin n))
          (hK : K ∈ powersetCard q (Finset.univ : Finset (Fin n))) :
          Integrable (AbsTerm K) μ := by
        have hsupp : ∀ z, z ∉ tsupport (η m) → AbsTerm K z = 0 := fun z hz ↦ by
          simp [AbsTerm, image_eq_zero_of_notMem_tsupport hz]
        have hK_ts : tsupport (η m) ⊆ Kset (m + 1) := (hη_ts m).trans (hO_sub_K (m + 1))
        have hcoeff_cont : ContinuousOn (fun z ↦ (η m z) ^ 2 * deriv r (Ψt z) *
            Real.exp (-φ₃ z)) (tsupport (η m)) := by
          have hdr : Continuous (deriv r) :=
            (hr_sm.continuous_deriv (by simp))
          exact (((hη_sm m).continuous.pow 2).continuousOn.mul
            (hdr.comp_continuousOn (hΨt_sm.continuousOn.mono
              (hK_ts.trans (hK_sub (m + 1)))))).mul
            (Real.continuous_exp.comp_continuousOn
              (hφ₃_c2.continuousOn.mono (hK_ts.trans (hK_sub (m + 1)))).neg)
        obtain ⟨B, hB⟩ := (hη_cpt m).exists_bound_of_continuousOn hcoeff_cont
        have hsum_int : IntegrableOn (fun z ↦ ∑ j : Fin n, ‖signedFormSlice g K z j‖ ^ 2)
            (tsupport (η m)) μ := by
          refine integrable_finsetSum Finset.univ fun j _ ↦ ?_
          by_cases hj : j ∈ K
          · simp [hj]
          · have hI : insert j K ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)) :=
              Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, by
                rw [Finset.card_insert_of_notMem hj, (Finset.mem_powersetCard.1 hK).2]⟩
            have hsq : IntegrableOn (fun x ↦ ‖g (insert j K) x‖ ^ 2) (Oset (m + 1)) μ :=
              (memLp_two_iff_integrable_sq_norm
                (hg_memO (m + 1) _ hI).aestronglyMeasurable).1 (hg_memO (m + 1) _ hI)
            refine (hsq.mono_set (hη_ts m)).congr (.of_forall fun z ↦ ?_)
            simp [hj]
        have hInt_ts : IntegrableOn (AbsTerm K) (tsupport (η m)) μ := by
          refine (hsum_int.const_mul (max B 0)).mono' ?_ ?_
          · refine ((hcoeff_cont.aestronglyMeasurable (isClosed_tsupport _).measurableSet).mul
              hsum_int.aestronglyMeasurable).congr (.of_forall fun z ↦ ?_)
            dsimp only [AbsTerm, Pi.mul_apply]; ring
          · refine (ae_restrict_iff' (isClosed_tsupport _).measurableSet).2
              (.of_forall fun z hz ↦ ?_)
            have hnn : 0 ≤ AbsTerm K z :=
              mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (hr_pos _).2.1)
                (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) (Real.exp_nonneg _)
            have hnn_c : 0 ≤ (η m z) ^ 2 * deriv r (Ψt z) * Real.exp (-φ₃ z) :=
              mul_nonneg (mul_nonneg (sq_nonneg _) (hr_pos _).2.1) (Real.exp_nonneg _)
            rw [Real.norm_of_nonneg hnn]
            calc AbsTerm K z = ((η m z) ^ 2 * deriv r (Ψt z) * Real.exp (-φ₃ z)) *
                  ∑ j : Fin n, ‖signedFormSlice g K z j‖ ^ 2 := by dsimp only [AbsTerm]; ring
              _ ≤ max B 0 * ∑ j : Fin n, ‖signedFormSlice g K z j‖ ^ 2 :=
                  mul_le_mul_of_nonneg_right
                    ((Real.norm_of_nonneg hnn_c ▸ hB z hz).trans (le_max_left _ _))
                    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        have hind : AbsTerm K = (tsupport (η m)).indicator (AbsTerm K) := by
          ext z; by_cases hz : z ∈ tsupport (η m) <;> simp [hz, hsupp]
        rw [hind, integrable_indicator_iff (isClosed_tsupport _).measurableSet]
        exact hInt_ts
      have hadj_le :
          ∑ K ∈ powersetCard q (Finset.univ : Finset (Fin n)),
              ∫ z, ‖ηC m z * θ₃ K z - ∑ j ∈ Finset.univ \ K, (-1 : ℂ) ^ #{i ∈ K | i < j} *
                wirtingerDeriv (ηC m) z (Pi.single j 1) * g (insert j K) z‖ ^ 2 *
                Real.exp (-φ₃ z) ∂μ ≤
            2 * (1 + ε) * Eθ +
              (∑ K ∈ powersetCard q (Finset.univ : Finset (Fin n)), ∫ z, AbsTerm K z ∂μ) +
              (1 + ε⁻¹) * (Nat.choose n q * (n : ℝ)) * Gnorm * ((m : ℝ) + 1)⁻¹ := by
        have hterm (K : Finset (Fin n))
            (hK : K ∈ powersetCard q (Finset.univ : Finset (Fin n))) :
            ∫ z, ‖ηC m z * θ₃ K z - ∑ j ∈ Finset.univ \ K, (-1 : ℂ) ^ #{i ∈ K | i < j} *
                wirtingerDeriv (ηC m) z (Pi.single j 1) * g (insert j K) z‖ ^ 2 *
                Real.exp (-φ₃ z) ∂μ ≤
              2 * (1 + ε) * (∫ z in U, ‖θ₁ ψ.val K z‖ ^ 2 * Real.exp (-φ₁ z) ∂μ) +
                (∫ z, AbsTerm K z ∂μ) +
                (1 + ε⁻¹) * (n : ℝ) * ((m : ℝ) + 1)⁻¹ * Gnorm := by
          have hpt (z : Fin n → ℂ) (hz : z ∈ U) :
              ‖ηC m z * θ₃ K z - ∑ j ∈ Finset.univ \ K, (-1 : ℂ) ^ #{i ∈ K | i < j} *
                  wirtingerDeriv (ηC m) z (Pi.single j 1) * g (insert j K) z‖ ^ 2 *
                  Real.exp (-φ₃ z) ≤
                2 * (1 + ε) * (‖θ₁ ψ.val K z‖ ^ 2 * Real.exp (-φ₁ z)) + AbsTerm K z +
                  (1 + ε⁻¹) * (n : ℝ) * ((m : ℝ) + 1)⁻¹ *
                    ∑ I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)),
                      ‖g I z‖ ^ 2 * Real.exp (-φ₂ z) := by
            have h1 := norm_sub_sq_le_eps
              (a := ηC m z * θ₃ K z)
              (b := ∑ j ∈ Finset.univ \ K, (-1 : ℂ) ^ #{i ∈ K | i < j} *
                wirtingerDeriv (ηC m) z (Pi.single j 1) * g (insert j K) z) hε_pos
            have hη_sq_le1 : (η m z) ^ 2 ≤ 1 := by
              have ⟨h0, hle1⟩ := hη_01 m z; nlinarith
            have ha_le : (1 + ε) * ‖ηC m z * θ₃ K z‖ ^ 2 * Real.exp (-φ₃ z) ≤
                2 * (1 + ε) * (‖θ₁ ψ.val K z‖ ^ 2 * Real.exp (-φ₁ z)) + AbsTerm K z := by
              have hsplit : ‖ηC m z * θ₃ K z‖ ^ 2 =
                  (η m z) ^ 2 * ‖weightedDelBarAdj φ₂ ψ.val K z +
                    ∑ j ∈ Finset.univ \ K, (-1 : ℂ) ^ #{i ∈ K | i < j} *
                      wderivC (fun y ↦ (ψk y : ℂ)) j z * g (insert j K) z‖ ^ 2 := by
                rw [norm_mul, mul_pow, show ‖ηC m z‖ ^ 2 = (η m z) ^ 2 by
                  simp [ηC, Complex.norm_real, Real.norm_eq_abs, sq_abs]]
              have h2 := norm_add_sq_le_two
                (a := weightedDelBarAdj φ₂ ψ.val K z)
                (b := ∑ j ∈ Finset.univ \ K, (-1 : ℂ) ^ #{i ∈ K | i < j} *
                  wderivC (fun y ↦ (ψk y : ℂ)) j z * g (insert j K) z)
              have hpiece1 : (η m z) ^ 2 * ‖weightedDelBarAdj φ₂ ψ.val K z‖ ^ 2 *
                    Real.exp (-φ₃ z) ≤ ‖θ₁ ψ.val K z‖ ^ 2 * Real.exp (-φ₁ z) := by
                have heq : ‖θ₁ ψ.val K z‖ ^ 2 * Real.exp (-φ₁ z) =
                    ‖weightedDelBarAdj φ₂ ψ.val K z‖ ^ 2 * Real.exp (-φ₃ z) := by
                  simp only [θ₁, norm_mul, mul_pow, Complex.norm_real,
                    Real.norm_of_nonneg (Real.exp_nonneg _), ← Real.exp_natCast_mul]
                  have he : Real.exp (2 * -ψk z) * Real.exp (-φ₁ z) = Real.exp (-φ₃ z) := by
                    rw [← Real.exp_add]; congr 1
                    simp only [φ₁, φ₃, ψk, Function.comp_apply]; ring
                  calc Real.exp ((2 : ℕ) * -ψk z) * ‖weightedDelBarAdj φ₂ ψ.val K z‖ ^ 2 *
                        Real.exp (-φ₁ z)
                      = ‖weightedDelBarAdj φ₂ ψ.val K z‖ ^ 2 *
                          (Real.exp (2 * -ψk z) * Real.exp (-φ₁ z)) := by push_cast; ring
                    _ = ‖weightedDelBarAdj φ₂ ψ.val K z‖ ^ 2 * Real.exp (-φ₃ z) := by rw [he]
                rw [heq]
                calc (η m z) ^ 2 * ‖weightedDelBarAdj φ₂ ψ.val K z‖ ^ 2 * Real.exp (-φ₃ z)
                    ≤ 1 * ‖weightedDelBarAdj φ₂ ψ.val K z‖ ^ 2 * Real.exp (-φ₃ z) := by
                      gcongr
                  _ = ‖weightedDelBarAdj φ₂ ψ.val K z‖ ^ 2 * Real.exp (-φ₃ z) := by ring
              have hpiece2 : 2 * (1 + ε) * ((η m z) ^ 2 *
                    ‖∑ j ∈ Finset.univ \ K, (-1 : ℂ) ^ #{i ∈ K | i < j} *
                      wderivC (fun y ↦ (ψk y : ℂ)) j z * g (insert j K) z‖ ^ 2) *
                    Real.exp (-φ₃ z) ≤ AbsTerm K z := by
                have hsum_sl : ∑ j ∈ Finset.univ \ K, (-1 : ℂ) ^ #{i ∈ K | i < j} *
                      wderivC (fun y ↦ (ψk y : ℂ)) j z * g (insert j K) z =
                    ∑ j : Fin n, wderivC (fun y ↦ (ψk y : ℂ)) j z *
                      signedFormSlice g K z j := by
                  symm
                  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ \ K)) (fun j _ hj ↦ by
                    have hjK : j ∈ K := by
                      by_contra h; exact hj (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, h⟩)
                    simp [hjK])]
                  refine Finset.sum_congr rfl fun j hj ↦ ?_
                  rw [signedFormSlice_of_notMem _ _ (Finset.mem_sdiff.1 hj).2]; ring
                have hcs : ‖∑ j : Fin n, wderivC (fun y ↦ (ψk y : ℂ)) j z *
                      signedFormSlice g K z j‖ ^ 2 ≤
                    (∑ j : Fin n, ‖wderivC (fun y ↦ (ψk y : ℂ)) j z‖ ^ 2) *
                      ∑ j : Fin n, ‖signedFormSlice g K z j‖ ^ 2 := by
                  have h1' : ‖∑ j : Fin n, wderivC (fun y ↦ (ψk y : ℂ)) j z *
                        signedFormSlice g K z j‖ ≤
                      ∑ j : Fin n, ‖wderivC (fun y ↦ (ψk y : ℂ)) j z‖ *
                        ‖signedFormSlice g K z j‖ :=
                    (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ by rw [norm_mul])
                  exact (pow_le_pow_left₀ (norm_nonneg _) h1' 2).trans
                    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _)
                rw [hsum_sl]
                have hdom : 4 * ∑ j : Fin n, ‖wderivC (fun y ↦ (ψk y : ℂ)) j z‖ ^ 2 ≤
                    deriv r (Ψt z) := hgrad_dom z hz
                have h4 : 2 * (1 + ε) ≤ 4 := by linarith
                calc 2 * (1 + ε) * ((η m z) ^ 2 *
                        ‖∑ j : Fin n, wderivC (fun y ↦ (ψk y : ℂ)) j z *
                          signedFormSlice g K z j‖ ^ 2) * Real.exp (-φ₃ z)
                    ≤ 4 * ((η m z) ^ 2 * ((∑ j : Fin n, ‖wderivC (fun y ↦ (ψk y : ℂ)) j z‖ ^ 2) *
                        ∑ j : Fin n, ‖signedFormSlice g K z j‖ ^ 2)) * Real.exp (-φ₃ z) := by
                      gcongr
                  _ = (η m z) ^ 2 * (4 * ∑ j : Fin n, ‖wderivC (fun y ↦ (ψk y : ℂ)) j z‖ ^ 2) *
                        (∑ j : Fin n, ‖signedFormSlice g K z j‖ ^ 2) * Real.exp (-φ₃ z) := by ring
                  _ ≤ (η m z) ^ 2 * deriv r (Ψt z) *
                        (∑ j : Fin n, ‖signedFormSlice g K z j‖ ^ 2) * Real.exp (-φ₃ z) := by
                      gcongr
              have hcomb : (1 + ε) * ‖ηC m z * θ₃ K z‖ ^ 2 * Real.exp (-φ₃ z) ≤
                  2 * (1 + ε) * ((η m z) ^ 2 * ‖weightedDelBarAdj φ₂ ψ.val K z‖ ^ 2 *
                    Real.exp (-φ₃ z)) +
                  2 * (1 + ε) * ((η m z) ^ 2 *
                    ‖∑ j ∈ Finset.univ \ K, (-1 : ℂ) ^ #{i ∈ K | i < j} *
                      wderivC (fun y ↦ (ψk y : ℂ)) j z * g (insert j K) z‖ ^ 2) *
                    Real.exp (-φ₃ z) := by
                rw [hsplit]
                have h2' := mul_le_mul_of_nonneg_left h2 (sq_nonneg (η m z))
                have h2'' := mul_le_mul_of_nonneg_left h2' (by linarith : 0 ≤ 1 + ε)
                have h2''' := mul_le_mul_of_nonneg_right h2'' (Real.exp_nonneg (-φ₃ z))
                linarith
              have hp1' := mul_le_mul_of_nonneg_left hpiece1 (by linarith : 0 ≤ 2 * (1 + ε))
              linarith
            have hb_le : (1 + ε⁻¹) * ‖∑ j ∈ Finset.univ \ K, (-1 : ℂ) ^ #{i ∈ K | i < j} *
                  wirtingerDeriv (ηC m) z (Pi.single j 1) * g (insert j K) z‖ ^ 2 *
                  Real.exp (-φ₃ z) ≤
                (1 + ε⁻¹) * (n : ℝ) * ((m : ℝ) + 1)⁻¹ *
                  ∑ I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)),
                    ‖g I z‖ ^ 2 * Real.exp (-φ₂ z) := by
              have hcs : ‖∑ j ∈ Finset.univ \ K, (-1 : ℂ) ^ #{i ∈ K | i < j} *
                    wderivC (ηC m) j z * g (insert j K) z‖ ^ 2 ≤
                  (n : ℝ) * ∑ j ∈ Finset.univ \ K,
                    ‖wderivC (ηC m) j z‖ ^ 2 * ‖g (insert j K) z‖ ^ 2 := by
                have h1' : ‖∑ j ∈ Finset.univ \ K, (-1 : ℂ) ^ #{i ∈ K | i < j} *
                      wderivC (ηC m) j z * g (insert j K) z‖ ≤
                    ∑ j ∈ Finset.univ \ K,
                      (1 : ℝ) * (‖wderivC (ηC m) j z‖ * ‖g (insert j K) z‖) :=
                  (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ by
                    rw [one_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
                      one_mul])
                have h2' := (pow_le_pow_left₀ (norm_nonneg _) h1' 2).trans
                  (Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ \ K) (fun _ ↦ (1 : ℝ))
                    (fun j ↦ ‖wderivC (ηC m) j z‖ * ‖g (insert j K) z‖))
                simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, mul_pow] at h2'
                have hcard : ((Finset.univ \ K).card : ℝ) ≤ (n : ℝ) := by
                  exact_mod_cast (Finset.card_le_univ (Finset.univ \ K)).trans_eq
                    (by simp)
                exact h2'.trans (mul_le_mul_of_nonneg_right hcard
                  (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)))
              have hsum_le : ∑ j ∈ Finset.univ \ K,
                    ‖wderivC (ηC m) j z‖ ^ 2 * ‖g (insert j K) z‖ ^ 2 ≤
                  (∑ j : Fin n, (‖dbarC (ηC m) j z‖ ^ 2 + ‖wderivC (ηC m) j z‖ ^ 2)) *
                    ∑ I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)), ‖g I z‖ ^ 2 := by
                calc ∑ j ∈ Finset.univ \ K,
                        ‖wderivC (ηC m) j z‖ ^ 2 * ‖g (insert j K) z‖ ^ 2
                    ≤ ∑ j ∈ Finset.univ \ K, ‖wderivC (ηC m) j z‖ ^ 2 *
                        ∑ I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)), ‖g I z‖ ^ 2 := by
                      refine Finset.sum_le_sum fun j hj ↦ ?_
                      have hIm :
                          insert j K ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)) :=
                        Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, by
                          rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.1 hj).2,
                            (Finset.mem_powersetCard.1 hK).2]⟩
                      exact mul_le_mul_of_nonneg_left
                        (Finset.single_le_sum (f := fun I ↦ ‖g I z‖ ^ 2)
                          (fun _ _ ↦ sq_nonneg _) hIm) (sq_nonneg _)
                  _ = (∑ j ∈ Finset.univ \ K, ‖wderivC (ηC m) j z‖ ^ 2) *
                        ∑ I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)), ‖g I z‖ ^ 2 :=
                      (Finset.sum_mul _ _ _).symm
                  _ ≤ (∑ j : Fin n, (‖dbarC (ηC m) j z‖ ^ 2 + ‖wderivC (ηC m) j z‖ ^ 2)) *
                        ∑ I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)), ‖g I z‖ ^ 2 := by
                      refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
                      exact (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _).trans
                        (Finset.sum_le_sum fun j _ ↦ le_add_of_nonneg_left (sq_nonneg _))
              have hexp_split : Real.exp (-φ₃ z) = Real.exp (-ψk z) * Real.exp (-φ₂ z) := by
                simp only [φ₃, φ₂, ψk, Function.comp_apply, neg_add, Real.exp_add]; ring
              rw [hexp_split]
              calc (1 + ε⁻¹) * ‖∑ j ∈ Finset.univ \ K, (-1 : ℂ) ^ #{i ∈ K | i < j} *
                      wderivC (ηC m) j z * g (insert j K) z‖ ^ 2 *
                      (Real.exp (-ψk z) * Real.exp (-φ₂ z))
                  ≤ (1 + ε⁻¹) * ((n : ℝ) * ((∑ j : Fin n, (‖dbarC (ηC m) j z‖ ^ 2 +
                        ‖wderivC (ηC m) j z‖ ^ 2)) *
                      ∑ I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)), ‖g I z‖ ^ 2)) *
                      (Real.exp (-ψk z) * Real.exp (-φ₂ z)) := by
                    have hpos : 0 ≤ 1 + ε⁻¹ := by positivity
                    exact mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_left
                        (hcs.trans (mul_le_mul_of_nonneg_left hsum_le (Nat.cast_nonneg _))) hpos)
                      (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))
                _ = (1 + ε⁻¹) * (n : ℝ) * (Real.exp (-ψk z) *
                      ∑ j : Fin n, (‖dbarC (ηC m) j z‖ ^ 2 + ‖wderivC (ηC m) j z‖ ^ 2)) *
                      ((∑ I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)), ‖g I z‖ ^ 2) *
                        Real.exp (-φ₂ z)) := by ring
                _ ≤ (1 + ε⁻¹) * (n : ℝ) * ((m : ℝ) + 1)⁻¹ *
                      ((∑ I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)), ‖g I z‖ ^ 2) *
                        Real.exp (-φ₂ z)) := by
                    have hpos : 0 ≤ (1 + ε⁻¹) * (n : ℝ) := by positivity
                    exact mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_left (hgrad_η_small z) hpos)
                      (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Real.exp_nonneg _))
                _ = (1 + ε⁻¹) * (n : ℝ) * ((m : ℝ) + 1)⁻¹ *
                      ∑ I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)),
                        ‖g I z‖ ^ 2 * Real.exp (-φ₂ z) := by rw [Finset.sum_mul]
            have h1' := mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg (-φ₃ z))
            linarith
          have hdrop :
              ∫ z, ‖ηC m z * θ₃ K z - ∑ j ∈ Finset.univ \ K, (-1 : ℂ) ^ #{i ∈ K | i < j} *
                  wirtingerDeriv (ηC m) z (Pi.single j 1) * g (insert j K) z‖ ^ 2 *
                  Real.exp (-φ₃ z) ∂μ =
                ∫ z in U, ‖ηC m z * θ₃ K z - ∑ j ∈ Finset.univ \ K,
                  (-1 : ℂ) ^ #{i ∈ K | i < j} *
                  wirtingerDeriv (ηC m) z (Pi.single j 1) * g (insert j K) z‖ ^ 2 *
                  Real.exp (-φ₃ z) ∂μ := by
            symm
            refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ ?_
            have h0 : ηC m =ᶠ[𝓝 z] 0 :=
              (notMem_tsupport_iff_eventuallyEq.1 fun hm ↦
                hz (hO_sub (m + 1) (hη_ts m hm))).mono fun y hy ↦ by simp [ηC, hy]
            have hs0 : ∑ j ∈ Finset.univ \ K, (-1 : ℂ) ^ #{i ∈ K | i < j} *
                wirtingerDeriv (ηC m) z (Pi.single j 1) * g (insert j K) z = 0 :=
              Finset.sum_eq_zero fun j _ ↦ by
                rw [h0.wirtingerDeriv_eq, wirtingerDeriv_apply]; simp
            simp [h0.self_of_nhds, hs0]
          have hAbs_drop : ∫ z in U, AbsTerm K z ∂μ = ∫ z, AbsTerm K z ∂μ :=
            setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by
              have hnot : z ∉ tsupport (η m) := fun hm ↦ hz (hO_sub (m + 1) (hη_ts m hm))
              simp [AbsTerm, image_eq_zero_of_notMem_tsupport hnot]
          have hθ₁_int : IntegrableOn (fun z ↦ ‖θ₁ ψ.val K z‖ ^ 2 * Real.exp (-φ₁ z)) U μ :=
            (integrableOn_exp_neg_iff_indicator_open hU).2
              ((memLp_two_expWeightMeasure_iff hφ₁_meas).1 (hθ₁_prop K hK).2.2.2).2
          have hR1_int : IntegrableOn (fun z ↦
              2 * (1 + ε) * (‖θ₁ ψ.val K z‖ ^ 2 * Real.exp (-φ₁ z))) U μ := hθ₁_int.const_mul _
          have hR2_int : IntegrableOn (AbsTerm K) U μ := (hAbs_int K hK).integrableOn
          have hR3_int : IntegrableOn (fun z ↦ (1 + ε⁻¹) * (n : ℝ) * ((m : ℝ) + 1)⁻¹ *
              ∑ I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)),
                ‖g I z‖ ^ 2 * Real.exp (-φ₂ z)) U μ :=
            (integrable_finsetSum _ fun I hI ↦ hg_int₂ I hI).const_mul _
          have hR12_int : IntegrableOn (fun z ↦
              2 * (1 + ε) * (‖θ₁ ψ.val K z‖ ^ 2 * Real.exp (-φ₁ z)) + AbsTerm K z) U μ :=
            hR1_int.add hR2_int
          have hL_meas : AEStronglyMeasurable (fun z ↦
              ‖ηC m z * θ₃ K z - ∑ j ∈ Finset.univ \ K, (-1 : ℂ) ^ #{i ∈ K | i < j} *
                wirtingerDeriv (ηC m) z (Pi.single j 1) * g (insert j K) z‖ ^ 2 *
              Real.exp (-φ₃ z)) (μ.restrict U) := by
            have hηC_sm : ContDiff ℝ ∞ (ηC m) := Complex.ofRealCLM.contDiff.comp (hη_sm m)
            have hθ₃_m : AEStronglyMeasurable (θ₃ K) (μ.restrict U) := by
              have hc1 : ContinuousOn (weightedDelBarAdj φ₂ ψ.val K) U := by
                rw [funext (weightedDelBarAdj_def φ₂ ψ.val K)]
                refine (continuousOn_finsetSum _ fun j hj ↦ ?_).neg
                have hI : insert j K ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)) :=
                  Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, by
                    rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.1 hj).2,
                      (Finset.mem_powersetCard.1 hK).2]⟩
                exact continuousOn_const.mul
                  ((contDiffOn_twistedWirtingerDeriv_of_isOpen hU (m := 0) hφ₂_c2
                    ((ψ.property _ hI).1.contDiffOn.of_le (by norm_num))
                        (by norm_num) j).continuousOn)
              refine (hc1.aestronglyMeasurable hU.measurableSet).add
                (Finset.aestronglyMeasurable_fun_sum _ fun j hj ↦ ?_)
              have hI : insert j K ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)) :=
                Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, by
                  rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.1 hj).2,
                    (Finset.mem_powersetCard.1 hK).2]⟩
              have hw_c : ContinuousOn (fun z ↦ wderivC (fun y ↦ (ψk y : ℂ)) j z) U := by
                have hdf := ((Complex.ofRealCLM.contDiff.comp_contDiffOn hψk_sm).fderiv_of_isOpen
                  hU (m := 0) (by simp)).continuousOn
                simp only [wderivC_def, wirtingerDeriv_apply]
                exact (((hdf.clm_apply continuousOn_const).sub
                  ((hdf.clm_apply continuousOn_const).const_smul Complex.I)).const_smul (2 : ℂ)⁻¹)
              exact (aestronglyMeasurable_const.mul
                (hw_c.aestronglyMeasurable hU.measurableSet)).mul (hg_measU _ hI)
            have hsub_m : AEStronglyMeasurable (fun z ↦ ∑ j ∈ Finset.univ \ K,
                (-1 : ℂ) ^ #{i ∈ K | i < j} *
                wirtingerDeriv (ηC m) z (Pi.single j 1) * g (insert j K) z) (μ.restrict U) := by
              refine Finset.aestronglyMeasurable_fun_sum _ fun j hj ↦ ?_
              have hI : insert j K ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)) :=
                Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, by
                  rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.1 hj).2,
                    (Finset.mem_powersetCard.1 hK).2]⟩
              have hd_c : Continuous fun z ↦ wirtingerDeriv (ηC m) z (Pi.single j 1) := by
                have d := (hηC_sm.of_le (by simp)).continuous_fderiv one_ne_zero
                simp only [wirtingerDeriv_apply]
                exact (((d.clm_apply continuous_const).sub
                  ((d.clm_apply continuous_const).const_smul Complex.I)).const_smul (2 : ℂ)⁻¹)
              exact (aestronglyMeasurable_const.mul hd_c.aestronglyMeasurable).mul
                (hg_measU _ hI)
            exact (((hηC_sm.continuous.aestronglyMeasurable.mul hθ₃_m).sub hsub_m).norm.pow 2).mul
              (Real.continuous_exp.comp_continuousOn hφ₃_c2.continuousOn.neg
                |>.aestronglyMeasurable hU.measurableSet)
          have hL_int : IntegrableOn (fun z ↦
              ‖ηC m z * θ₃ K z - ∑ j ∈ Finset.univ \ K, (-1 : ℂ) ^ #{i ∈ K | i < j} *
                wirtingerDeriv (ηC m) z (Pi.single j 1) * g (insert j K) z‖ ^ 2 *
              Real.exp (-φ₃ z)) U μ :=
            (hR12_int.add hR3_int).mono' hL_meas
              ((ae_restrict_iff' hU.measurableSet).2 (.of_forall fun z hz ↦ by
                rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_nonneg _))]
                exact hpt z hz))
          rw [hdrop]
          calc ∫ z in U, ‖ηC m z * θ₃ K z - ∑ j ∈ Finset.univ \ K,
                  (-1 : ℂ) ^ #{i ∈ K | i < j} *
                  wirtingerDeriv (ηC m) z (Pi.single j 1) * g (insert j K) z‖ ^ 2 *
                  Real.exp (-φ₃ z) ∂μ
              ≤ ∫ z in U, (2 * (1 + ε) * (‖θ₁ ψ.val K z‖ ^ 2 * Real.exp (-φ₁ z)) + AbsTerm K z +
                  (1 + ε⁻¹) * (n : ℝ) * ((m : ℝ) + 1)⁻¹ *
                    ∑ I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)),
                      ‖g I z‖ ^ 2 * Real.exp (-φ₂ z)) ∂μ :=
                setIntegral_mono_on hL_int (hR12_int.add hR3_int) hU.measurableSet hpt
            _ = 2 * (1 + ε) * (∫ z in U, ‖θ₁ ψ.val K z‖ ^ 2 * Real.exp (-φ₁ z) ∂μ) +
                  (∫ z, AbsTerm K z ∂μ) +
                  (1 + ε⁻¹) * (n : ℝ) * ((m : ℝ) + 1)⁻¹ * Gnorm := by
                rw [integral_add hR12_int hR3_int, integral_add hR1_int hR2_int,
                  integral_const_mul, integral_const_mul, hAbs_drop,
                  integral_finsetSum _ fun I hI ↦ hg_int₂ I hI]
        calc ∑ K ∈ powersetCard q (Finset.univ : Finset (Fin n)),
                ∫ z, ‖ηC m z * θ₃ K z - ∑ j ∈ Finset.univ \ K, (-1 : ℂ) ^ #{i ∈ K | i < j} *
                  wirtingerDeriv (ηC m) z (Pi.single j 1) * g (insert j K) z‖ ^ 2 *
                  Real.exp (-φ₃ z) ∂μ
            ≤ ∑ K ∈ powersetCard q (Finset.univ : Finset (Fin n)),
                (2 * (1 + ε) * (∫ z in U, ‖θ₁ ψ.val K z‖ ^ 2 * Real.exp (-φ₁ z) ∂μ) +
                  (∫ z, AbsTerm K z ∂μ) +
                  (1 + ε⁻¹) * (n : ℝ) * ((m : ℝ) + 1)⁻¹ * Gnorm) := Finset.sum_le_sum hterm
          _ = 2 * (1 + ε) * Eθ +
                (∑ K ∈ powersetCard q (Finset.univ : Finset (Fin n)), ∫ z, AbsTerm K z ∂μ) +
                (1 + ε⁻¹) * (Nat.choose n q * (n : ℝ)) * Gnorm * ((m : ℝ) + 1)⁻¹ := by
              simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
                Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Eθ]
              ring
      -- Lower-bound LHS of `hcut` by `∫_{Kset m₀} Q * e^{-φ₃} + ∑_K ∫ AbsTerm K`.
      have hLHS_ge :
          (∫ z in Kset m₀, Q z * Real.exp (-φ₃ z) ∂μ) +
              ∑ K ∈ powersetCard q (Finset.univ : Finset (Fin n)), ∫ z, AbsTerm K z ∂μ ≤
            ∑ K ∈ powersetCard q (Finset.univ : Finset (Fin n)),
              ∫ z, (leviForm φ₃ z
                (signedFormSlice (fun I w ↦ ηC m w * g I w) K z)
                (signedFormSlice (fun I w ↦ ηC m w * g I w) K z)).re *
                Real.exp (-φ₃ z) ∂μ := by
        have hslice_sm (K : Finset (Fin n)) (z : Fin n → ℂ) :
            signedFormSlice (fun I w ↦ ηC m w * g I w) K z =
              ηC m z • signedFormSlice g K z := by
          ext j; by_cases hj : j ∈ K
          · simp [hj]
          · simp [hj]; ring
        have hlevi_sm (φ : (Fin n → ℂ) → ℝ) (z : Fin n → ℂ) (c : ℂ) (w : Fin n → ℂ) :
            (leviForm φ z (c • w) (c • w)).re = ‖c‖ ^ 2 * (leviForm φ z w w).re := by
          rw [map_smul, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul,
            ← mul_assoc, Complex.mul_conj,
            Complex.normSq_eq_norm_sq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, sub_zero]
        let fR (K : Finset (Fin n)) (z : Fin n → ℂ) : ℝ :=
          (η m z) ^ 2 * (leviForm ρt z (signedFormSlice g K z)
            (signedFormSlice g K z)).re * Real.exp (-φ₃ z)
        have hfR_int (K : Finset (Fin n))
            (hK : K ∈ powersetCard q (Finset.univ : Finset (Fin n))) :
            Integrable (fR K) μ := by
          have hsupp : ∀ z, z ∉ tsupport (η m) → fR K z = 0 := fun z hz ↦ by
            simp [fR, image_eq_zero_of_notMem_tsupport hz]
          have hts_U : tsupport (η m) ⊆ U := (hη_ts m).trans (hO_sub (m + 1))
          have hw_c : ContinuousOn (fun z ↦ (η m z) ^ 2 * Real.exp (-φ₃ z))
              (tsupport (η m)) :=
            (((hη_sm m).continuous.pow 2).continuousOn).mul
              (Real.continuous_exp.comp_continuousOn (hφ₃_c2.continuousOn.mono hts_U).neg)
          have hts_int : IntegrableOn (fR K) (tsupport (η m)) μ := by
            have hbase := integrableOn_re_leviForm_signedFormSlice hU (hη_cpt m) hts_U
              hρt_c2 hw_c (fun I hI ↦ (hg_memO (m + 1) I hI).mono_measure
                (Measure.restrict_mono (hη_ts m) le_rfl)) hK
            exact hbase.congr_fun (fun z _ ↦ by dsimp only [fR]; ring)
              (isClosed_tsupport _).measurableSet
          have hind : fR K = (tsupport (η m)).indicator (fR K) := by
            ext z; by_cases hz : z ∈ tsupport (η m) <;> simp [hz, hsupp]
          rw [hind, integrable_indicator_iff (isClosed_tsupport _).measurableSet]
          exact hts_int
        have hK_low (K : Finset (Fin n))
            (hK : K ∈ powersetCard q (Finset.univ : Finset (Fin n))) :
            (∫ z, fR K z ∂μ) + ∫ z, AbsTerm K z ∂μ ≤
              ∫ z, (leviForm φ₃ z
                (signedFormSlice (fun I w ↦ ηC m w * g I w) K z)
                (signedFormSlice (fun I w ↦ ηC m w * g I w) K z)).re *
                Real.exp (-φ₃ z) ∂μ := by
          have hpt_low (z : Fin n → ℂ) :
              fR K z + AbsTerm K z ≤
                (leviForm φ₃ z (signedFormSlice (fun I w ↦ ηC m w * g I w) K z)
                  (signedFormSlice (fun I w ↦ ηC m w * g I w) K z)).re *
                  Real.exp (-φ₃ z) := by
            rw [hslice_sm, hlevi_sm, show ‖ηC m z‖ ^ 2 = (η m z) ^ 2 by
              simp [ηC, Complex.norm_real, Real.norm_eq_abs, sq_abs]]
            by_cases hz : z ∈ tsupport (η m)
            · have hzU : z ∈ U := hO_sub (m + 1) (hη_ts m hz)
              have hnhds := hU.mem_nhds hzU
              have hadd : (leviForm φ₃ z (signedFormSlice g K z) (signedFormSlice g K z)).re =
                  (leviForm ρt z (signedFormSlice g K z) (signedFormSlice g K z)).re +
                  (leviForm χk z (signedFormSlice g K z) (signedFormSlice g K z)).re +
                  (leviForm ψk z (signedFormSlice g K z) (signedFormSlice g K z)).re := by
                have h2c : ContDiffAt ℝ 2 (ρt + χk) z :=
                  (hρt_c2.add (hχk_sm.of_le (by simp))).contDiffAt hnhds
                have h1 : φ₃ = (ρt + χk) + ψk := rfl
                rw [h1, TauCeti.leviForm_add h2c ((hψk_sm.of_le (by simp)).contDiffAt hnhds),
                  TauCeti.leviForm_add (hρt_c2.contDiffAt hnhds)
                    ((hχk_sm.of_le (by simp)).contDiffAt hnhds)]
                simp
              have hχ_low : deriv r (Ψt z) * ∑ j : Fin n, ‖signedFormSlice g K z j‖ ^ 2 ≤
                  (leviForm χk z (signedFormSlice g K z) (signedFormSlice g K z)).re :=
                (mul_le_mul_of_nonneg_left (hΨt_levi z hzU _) (hr_pos (Ψt z)).2.1).trans
                  (re_leviForm_comp_real_ge ((hr_sm.of_le (by simp)).contDiffAt)
                    ((hΨt_sm.of_le (by simp)).contDiffAt hnhds) (hr_pos (Ψt z)).2.2 _)
              have hψ_nn : 0 ≤ (leviForm ψk z (signedFormSlice g K z)
                  (signedFormSlice g K z)).re :=
                (mul_nonneg (hγ_pos (Ψt z)).2.1 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans
                  ((mul_le_mul_of_nonneg_left (hΨt_levi z hzU _) (hγ_pos (Ψt z)).2.1).trans
                    (re_leviForm_comp_real_ge ((hγ_sm.of_le (by simp)).contDiffAt)
                      ((hΨt_sm.of_le (by simp)).contDiffAt hnhds) (hγ_pos (Ψt z)).2.2 _))
              rw [hadd]
              dsimp only [fR, AbsTerm]
              have hsum : (leviForm ρt z (signedFormSlice g K z) (signedFormSlice g K z)).re +
                  deriv r (Ψt z) * ∑ j : Fin n, ‖signedFormSlice g K z j‖ ^ 2 ≤
                  (leviForm ρt z (signedFormSlice g K z) (signedFormSlice g K z)).re +
                  (leviForm χk z (signedFormSlice g K z) (signedFormSlice g K z)).re +
                  (leviForm ψk z (signedFormSlice g K z) (signedFormSlice g K z)).re := by
                linarith
              have hmul := mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hsum (sq_nonneg (η m z))) (Real.exp_nonneg (-φ₃ z))
              linarith
            · have h0 : η m z = 0 := image_eq_zero_of_notMem_tsupport hz
              simp [fR, AbsTerm, h0]
          have hRHS_int : Integrable (fun z ↦ (leviForm φ₃ z
              (signedFormSlice (fun I w ↦ ηC m w * g I w) K z)
              (signedFormSlice (fun I w ↦ ηC m w * g I w) K z)).re *
              Real.exp (-φ₃ z)) μ := by
            have hsupp : ∀ z, z ∉ tsupport (η m) → (leviForm φ₃ z
                (signedFormSlice (fun I w ↦ ηC m w * g I w) K z)
                (signedFormSlice (fun I w ↦ ηC m w * g I w) K z)).re *
                Real.exp (-φ₃ z) = 0 := fun z hz ↦ by
              rw [hslice_sm, hlevi_sm]
              simp [ηC, image_eq_zero_of_notMem_tsupport hz]
            have hts_U : tsupport (η m) ⊆ U := (hη_ts m).trans (hO_sub (m + 1))
            have hw_c : ContinuousOn (fun z ↦ (η m z) ^ 2 * Real.exp (-φ₃ z))
                (tsupport (η m)) :=
              (((hη_sm m).continuous.pow 2).continuousOn).mul
                (Real.continuous_exp.comp_continuousOn (hφ₃_c2.continuousOn.mono hts_U).neg)
            have hts_int : IntegrableOn (fun z ↦ (leviForm φ₃ z
                (signedFormSlice (fun I w ↦ ηC m w * g I w) K z)
                (signedFormSlice (fun I w ↦ ηC m w * g I w) K z)).re *
                Real.exp (-φ₃ z)) (tsupport (η m)) μ := by
              have hbase := integrableOn_re_leviForm_signedFormSlice hU (hη_cpt m) hts_U
                hφ₃_c2 hw_c (fun I hI ↦ (hg_memO (m + 1) I hI).mono_measure
                  (Measure.restrict_mono (hη_ts m) le_rfl)) hK
              refine hbase.congr_fun (fun z _ ↦ ?_) (isClosed_tsupport _).measurableSet
              rw [hslice_sm, hlevi_sm, show ‖ηC m z‖ ^ 2 = (η m z) ^ 2 by
                simp [ηC, Complex.norm_real, Real.norm_eq_abs, sq_abs]]
              ring
            have hind : (fun z ↦ (leviForm φ₃ z
                  (signedFormSlice (fun I w ↦ ηC m w * g I w) K z)
                  (signedFormSlice (fun I w ↦ ηC m w * g I w) K z)).re * Real.exp (-φ₃ z)) =
                (tsupport (η m)).indicator (fun z ↦ (leviForm φ₃ z
                  (signedFormSlice (fun I w ↦ ηC m w * g I w) K z)
                  (signedFormSlice (fun I w ↦ ηC m w * g I w) K z)).re * Real.exp (-φ₃ z)) := by
              ext z; by_cases hz : z ∈ tsupport (η m)
              · simp [hz]
              · simp only [Set.indicator_of_notMem hz]; exact hsupp z hz
            rw [hind, integrable_indicator_iff (isClosed_tsupport _).measurableSet]
            exact hts_int
          calc (∫ z, fR K z ∂μ) + ∫ z, AbsTerm K z ∂μ
              = ∫ z, (fR K z + AbsTerm K z) ∂μ := (integral_add (hfR_int K hK) (hAbs_int K hK)).symm
            _ ≤ ∫ z, (leviForm φ₃ z
                  (signedFormSlice (fun I w ↦ ηC m w * g I w) K z)
                  (signedFormSlice (fun I w ↦ ηC m w * g I w) K z)).re *
                  Real.exp (-φ₃ z) ∂μ :=
                integral_mono ((hfR_int K hK).add (hAbs_int K hK)) hRHS_int hpt_low
        have hQ_le_fR_sum : ∫ z in Kset m₀, Q z * Real.exp (-φ₃ z) ∂μ ≤
            ∑ K ∈ powersetCard q (Finset.univ : Finset (Fin n)), ∫ z, fR K z ∂μ := by
          have hfR_sum_int : Integrable (fun z ↦ (η m z) ^ 2 * Q z * Real.exp (-φ₃ z)) μ := by
            have hsum_eq : (fun z ↦ (η m z) ^ 2 * Q z * Real.exp (-φ₃ z)) =
                fun z ↦ ∑ K ∈ powersetCard q (Finset.univ : Finset (Fin n)), fR K z := by
              ext z; simp only [fR, Q, Finset.mul_sum, Finset.sum_mul]
            rw [hsum_eq]
            exact integrable_finsetSum _ fun K hK ↦ hfR_int K hK
          have hsum_eq_int : ∑ K ∈ powersetCard q (Finset.univ : Finset (Fin n)),
                ∫ z, fR K z ∂μ = ∫ z, (η m z) ^ 2 * Q z * Real.exp (-φ₃ z) ∂μ := by
            rw [← integral_finsetSum _ fun K hK ↦ hfR_int K hK]
            refine integral_congr_ae (.of_forall fun z ↦ ?_)
            simp only [fR, Q, Finset.mul_sum, Finset.sum_mul]
          rw [hsum_eq_int]
          have hK0_eq : ∫ z in Kset m₀, Q z * Real.exp (-φ₃ z) ∂μ =
              ∫ z in Kset m₀, (η m z) ^ 2 * Q z * Real.exp (-φ₃ z) ∂μ := by
            refine setIntegral_congr_fun (hK_cpt m₀).isClosed.measurableSet fun z hz ↦ ?_
            have hzKm : z ∈ Kset m := ⟨hz.1, hz.2.trans (Nat.cast_le.2 hm0)⟩
            have h1 : η m z = 1 := (hη_one m z hzKm).self_of_nhds
            simp [h1]
          rw [hK0_eq]
          refine setIntegral_le_integral hfR_sum_int (.of_forall fun z ↦ ?_)
          by_cases hz : z ∈ tsupport (η m)
          · exact mul_nonneg (mul_nonneg (sq_nonneg _)
              (hQ_nn z (hO_sub (m + 1) (hη_ts m hz)))) (Real.exp_nonneg _)
          · simp [image_eq_zero_of_notMem_tsupport hz]
        calc (∫ z in Kset m₀, Q z * Real.exp (-φ₃ z) ∂μ) +
              ∑ K ∈ powersetCard q (Finset.univ : Finset (Fin n)), ∫ z, AbsTerm K z ∂μ
            ≤ (∑ K ∈ powersetCard q (Finset.univ : Finset (Fin n)), ∫ z, fR K z ∂μ) +
                ∑ K ∈ powersetCard q (Finset.univ : Finset (Fin n)), ∫ z, AbsTerm K z ∂μ :=
              add_le_add hQ_le_fR_sum le_rfl
          _ = ∑ K ∈ powersetCard q (Finset.univ : Finset (Fin n)),
                ((∫ z, fR K z ∂μ) + ∫ z, AbsTerm K z ∂μ) := (Finset.sum_add_distrib).symm
          _ ≤ ∑ K ∈ powersetCard q (Finset.univ : Finset (Fin n)),
                ∫ z, (leviForm φ₃ z
                  (signedFormSlice (fun I w ↦ ηC m w * g I w) K z)
                  (signedFormSlice (fun I w ↦ ηC m w * g I w) K z)).re *
                  Real.exp (-φ₃ z) ∂μ :=
              Finset.sum_le_sum hK_low
      dsimp only [ηC, Pi.zero_apply] at hLHS_ge hcurl_le hadj_le hcut
      linarith
    -- Let `m → ∞`.
    have hlim0 : Tendsto (fun m : ℕ ↦ 2 * (1 + ε) * Eθ + C_err * ((m : ℝ) + 1)⁻¹) atTop
        (𝓝 (2 * (1 + ε) * Eθ)) := by
      simpa only [Function.comp_def, mul_zero, add_zero] using
        tendsto_const_nhds.add ((tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).const_mul C_err)
    exact ge_of_tendsto hlim0
      ((Filter.eventually_ge_atTop (max m₀ (k + 2))).mono fun m hm ↦
        hm_est m ((le_max_left _ _).trans hm) ((le_max_right _ _).trans hm))
  -- Step B: Monotone convergence over `Kset m₀ ↑ U` gives `IntegrableOn (Q * e^{-φ₃}) U μ`
  -- and `∫_U Q * e^{-φ₃} ≤ 2 * Eθ`.
  have hK_union : (⋃ m : ℕ, Kset m) = U := by
    refine Subset.antisymm (iUnion_subset hK_sub) fun z hz ↦ ?_
    obtain ⟨m, hm⟩ := exists_nat_ge (Ψt z)
    exact mem_iUnion.2 ⟨m, hz, hm⟩
  have hQ_int_Km (m : ℕ) : IntegrableOn (fun z ↦ Q z * Real.exp (-φ₃ z)) (Kset m) μ := by
    have hpt (z : Fin n → ℂ) : Q z * Real.exp (-φ₃ z) =
        ∑ K ∈ powersetCard q (Finset.univ : Finset (Fin n)),
          (leviForm ρt z (signedFormSlice g K z) (signedFormSlice g K z)).re *
            Real.exp (-φ₃ z) := by simp only [Q, Finset.sum_mul]
    simp_rw [hpt]
    exact integrable_finsetSum _ fun K hK ↦
      integrableOn_re_leviForm_signedFormSlice hU (hK_cpt m) (hK_sub m) hρt_c2
        (Real.continuous_exp.comp_continuousOn (hφ₃_c2.continuousOn.mono (hK_sub m)).neg)
        (fun I hI ↦ (hg_memO (m + 1) I hI).mono_measure
          (Measure.restrict_mono (hK_sub_O m) le_rfl)) hK
  have hQ_measU : AEStronglyMeasurable (fun z ↦ Q z * Real.exp (-φ₃ z)) (μ.restrict U) := by
    rw [← hK_union]
    exact aestronglyMeasurable_iUnion_iff.2 fun m ↦ (hQ_int_Km m).aestronglyMeasurable
  have hQ_lint : ∫⁻ z in U, ENNReal.ofReal (Q z * Real.exp (-φ₃ z)) ∂μ ≤
      ENNReal.ofReal (2 * Eθ) := by
    have hK_mono : Monotone Kset := fun _ _ hle z hz ↦ ⟨hz.1, hz.2.trans (Nat.cast_le.2 hle)⟩
    have hsup : (fun z ↦ U.indicator (fun w ↦ ENNReal.ofReal (Q w * Real.exp (-φ₃ w))) z) =
        fun z ↦ ⨆ m : ℕ, (Kset m).indicator
          (fun w ↦ ENNReal.ofReal (Q w * Real.exp (-φ₃ w))) z := by
      ext z
      by_cases hz : z ∈ U
      · rw [Set.indicator_of_mem hz]
        obtain ⟨m₀, hm₀⟩ := mem_iUnion.1 (hK_union.symm ▸ hz)
        refine le_antisymm (le_iSup_of_le m₀ (by simp [hm₀])) (iSup_le fun m ↦ ?_)
        by_cases hzm : z ∈ Kset m <;> simp [hzm]
      · rw [Set.indicator_of_notMem hz]
        symm
        exact le_antisymm
          (iSup_le fun m ↦ by simp [Set.indicator_of_notMem (fun hm ↦ hz (hK_sub m hm))])
          zero_le
    have hmono_ind : Monotone fun m : ℕ ↦ (Kset m).indicator
        (fun w ↦ ENNReal.ofReal (Q w * Real.exp (-φ₃ w))) := fun m₁ m₂ hle z ↦ by
      by_cases hz : z ∈ Kset m₁
      · simp [hz, hK_mono hle hz]
      · simp [hz]
    have hae_m (m : ℕ) : AEMeasurable ((Kset m).indicator
        (fun w ↦ ENNReal.ofReal (Q w * Real.exp (-φ₃ w)))) μ :=
      (aemeasurable_indicator_iff (hK_cpt m).isClosed.measurableSet).2
        (hQ_int_Km m).aestronglyMeasurable.aemeasurable.ennreal_ofReal
    rw [← lintegral_indicator hU.measurableSet, hsup,
      lintegral_iSup' hae_m (.of_forall fun z _ _ hle ↦ hmono_ind hle z)]
    refine iSup_le fun m ↦ ?_
    rw [lintegral_indicator (hK_cpt m).isClosed.measurableSet,
      ← ofReal_integral_eq_lintegral_ofReal (hQ_int_Km m)
        ((ae_restrict_iff' (hK_cpt m).isClosed.measurableSet).2
          (.of_forall fun z hz ↦ mul_nonneg (hQ_nn z (hK_sub m hz)) (Real.exp_nonneg _)))]
    exact ENNReal.ofReal_le_ofReal (hK_est m)
  have hQ_intU : IntegrableOn (fun z ↦ Q z * Real.exp (-φ₃ z)) U μ := by
    refine ⟨hQ_measU, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have heq : ∫⁻ z in U, ‖Q z * Real.exp (-φ₃ z)‖ₑ ∂μ =
        ∫⁻ z in U, ENNReal.ofReal (Q z * Real.exp (-φ₃ z)) ∂μ :=
      setLIntegral_congr_fun hU.measurableSet fun z hz ↦
        Real.eNorm_eq_ofReal (mul_nonneg (hQ_nn z hz) (Real.exp_nonneg _))
    rw [heq]
    exact hQ_lint.trans_lt ENNReal.ofReal_lt_top
  have hQ_bound : ∫ z in U, Q z * Real.exp (-φ₃ z) ∂μ ≤ 2 * Eθ := by
    rw [← ENNReal.ofReal_le_ofReal_iff (by linarith)]
    rw [ofReal_integral_eq_lintegral_ofReal hQ_intU
      ((ae_restrict_iff' hU.measurableSet).2
        (.of_forall fun z hz ↦ mul_nonneg (hQ_nn z hz) (Real.exp_nonneg _)))]
    exact hQ_lint
  exact ⟨hQ_intU, hQ_bound⟩

/-- **Fixed-threshold three-weight compound curvature a priori estimate**: given an open domain
`U ⊆ Fin n → ℂ` with exhaustion `Ψt`, smooth cutoffs `η m`, convex ramps `γ`, `r`, and weights
`φ₁ = ρt + r ∘ Ψt - γ ∘ Ψt`, `φ₂ = ρt + r ∘ Ψt`, `φ₃ = ρt + r ∘ Ψt + γ ∘ Ψt`, any weakly
`∂̄`-closed form `g ∈ L²(U, φ₂)` with `ϑ_{φ₂} g = ϑ_{φ₂} ψ` satisfies
`∫_U Q * e^{-φ₃} ≤ 2 * ∑_K ∫_U ‖e^{-γ ∘ Ψt} * ϑ_{φ₂} ψ K‖² * e^{-φ₁}`. -/
theorem compound_three_weight_curvature_est {n q : ℕ}
    {U : Set (Fin n → ℂ)} (hU : IsOpen U)
    {Ψt ρt : (Fin n → ℂ) → ℝ}
    (hΨt_sm : ContDiffOn ℝ ∞ Ψt U)
    (hΨt_levi : ∀ z ∈ U, ∀ w : Fin n → ℂ, ∑ j : Fin n, ‖w j‖ ^ 2 ≤ (leviForm Ψt z w w).re)
    (hK_cpt : ∀ m : ℕ, IsCompact {z ∈ U | Ψt z ≤ (m : ℝ)})
    (hρt_c2 : ContDiffOn ℝ 2 ρt U)
    (hlevi_ρt_nn : ∀ z ∈ U, ∀ w : Fin n → ℂ, 0 ≤ (leviForm ρt z w w).re)
    {η : ℕ → (Fin n → ℂ) → ℝ}
    (hη_sm : ∀ m, ContDiff ℝ ∞ (η m))
    (hη_01 : ∀ m z, 0 ≤ η m z ∧ η m z ≤ 1)
    (hη_one : ∀ m : ℕ, ∀ z ∈ {z ∈ U | Ψt z ≤ (m : ℝ)}, η m =ᶠ[𝓝 z] 1)
    (hη_cpt : ∀ m, HasCompactSupport (η m))
    (hη_ts : ∀ m, tsupport (η m) ⊆ {z ∈ U | Ψt z < ((m + 1 : ℕ) : ℝ)})
    {Sη : ℕ → ℝ} (hSη_nn : ∀ m, 0 ≤ Sη m)
    (hSη_bound : ∀ m z,
      ∑ j : Fin n, (‖dbarC (fun w ↦ (η m w : ℂ)) j z‖ ^ 2 +
        ‖wderivC (fun w ↦ (η m w : ℂ)) j z‖ ^ 2) ≤ Sη m)
    (k : ℕ) {γ r : ℝ → ℝ}
    (hγ_sm : ContDiff ℝ ∞ γ)
    (hγ_pos : ∀ t, 0 ≤ γ t ∧ 0 ≤ deriv γ t ∧ 0 ≤ iteratedDeriv 2 γ t)
    (hγ_ge : ∀ j : ℕ, ∀ t, ((k : ℝ) + 1) + (j : ℝ) + 1 ≤ t →
      Real.log ((Sη (k + j + 2) + 1) * (((k + j + 2 : ℕ) : ℝ) + 1)) ≤ γ t)
    (hr_sm : ContDiff ℝ ∞ r)
    (hr_pos : ∀ t, 0 ≤ r t ∧ 0 ≤ deriv r t ∧ 0 ≤ iteratedDeriv 2 r t)
    (hgrad_dom : ∀ z ∈ U,
      4 * ∑ j : Fin n, ‖wderivC (fun y ↦ (γ (Ψt y) : ℂ)) j z‖ ^ 2 ≤ deriv r (Ψt z))
    {ψ : c2CompactFormsOn U (q + 1)}
    {g : Finset (Fin n) → (Fin n → ℂ) → ℂ}
    (hg_mem₂ : ∀ I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)),
      MemLp (g I) 2 (expWeightMeasure ((piMeasure n).restrict U)
        (U.indicator (fun z ↦ ρt z + r (Ψt z)))))
    (hg_cl : HasWeakDelBarFormOn (piMeasure n) U (q + 1) g 0)
    (hg_adj₂ : HasWeakDelBarAdjOn (piMeasure n) U (fun z ↦ ρt z + r (Ψt z)) q g
      (weightedDelBarAdj (fun z ↦ ρt z + r (Ψt z)) ψ.val))
    (hθ₁_prop : ∀ K ∈ powersetCard q (Finset.univ : Finset (Fin n)),
      Continuous (fun z ↦ (Real.exp (-γ (Ψt z)) : ℂ) *
          weightedDelBarAdj (fun w ↦ ρt w + r (Ψt w)) ψ.val K z) ∧
        HasCompactSupport (fun z ↦ (Real.exp (-γ (Ψt z)) : ℂ) *
          weightedDelBarAdj (fun w ↦ ρt w + r (Ψt w)) ψ.val K z) ∧
        tsupport (fun z ↦ (Real.exp (-γ (Ψt z)) : ℂ) *
          weightedDelBarAdj (fun w ↦ ρt w + r (Ψt w)) ψ.val K z) ⊆ U ∧
        MemLp (fun z ↦ (Real.exp (-γ (Ψt z)) : ℂ) *
            weightedDelBarAdj (fun w ↦ ρt w + r (Ψt w)) ψ.val K z) 2
          (expWeightMeasure ((piMeasure n).restrict U)
            (U.indicator (fun z ↦ ρt z + r (Ψt z) - γ (Ψt z))))) :
    let μ := piMeasure n
    let φ₁ : (Fin n → ℂ) → ℝ := fun z ↦ ρt z + r (Ψt z) - γ (Ψt z)
    let φ₂ : (Fin n → ℂ) → ℝ := fun z ↦ ρt z + r (Ψt z)
    let φ₃ : (Fin n → ℂ) → ℝ := fun z ↦ ρt z + r (Ψt z) + γ (Ψt z)
    let Q (z : Fin n → ℂ) : ℝ :=
      ∑ K ∈ powersetCard q (Finset.univ : Finset (Fin n)),
        (leviForm ρt z (signedFormSlice g K z) (signedFormSlice g K z)).re
    IntegrableOn (fun z ↦ Q z * Real.exp (-φ₃ z)) U μ ∧
      ∫ z in U, Q z * Real.exp (-φ₃ z) ∂μ ≤
        2 * ∑ K ∈ powersetCard q (Finset.univ : Finset (Fin n)),
          ∫ z in U, ‖(Real.exp (-γ (Ψt z)) : ℂ) *
            weightedDelBarAdj φ₂ ψ.val K z‖ ^ 2 * Real.exp (-φ₁ z) ∂μ :=
  compound_three_weight_curvature_est_of_nonneg hU hΨt_sm hΨt_levi hK_cpt hρt_c2 hη_sm hη_01
    hη_one hη_cpt hη_ts hSη_nn hSη_bound k hγ_sm hγ_pos hγ_ge hr_sm hr_pos hgrad_dom
    (fun z hz ↦ Finset.sum_nonneg fun _ _ ↦ hlevi_ρt_nn z hz _) hg_mem₂ hg_cl hg_adj₂ hθ₁_prop

end Complex
