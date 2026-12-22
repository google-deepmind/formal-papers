module

public import PaperLib.Probability.BrownianMotion.ExcursionPath
public import PaperLib.Probability.Copula.Measure

import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence

/-!
# Sample-Path Regularity of the Standard Brownian Bridge

This module establishes the almost-sure sample-path regularity of `stdBrownianBridgeMeasure` on
`C(unitInterval, ℝ)` needed for Vervaat excursion transfers:

1. **Distinct interval minima and unique global minimizer**:
   Gaussian orthogonal decoupling proves `ae_distinct_interval_min_stdBrownianBridge` for disjoint
   closed intervals in `(0, 1)`, yielding `ae_unique_globalArgmin_stdBrownianBridge`.
2. **Nowhere monotonicity**:
   reducing monotonicity on `[p, q]` to a left-endpoint drift-free minimum gives
   `ae_nowhere_monotone_stdBrownianBridge`.
3. **Tonelli/Fubini uniform interiority**:
   `ae_interior_min_stdBrownianBridge` shows that for almost every Brownian bridge and
   `unitUniformMeasure.prod unitUniformMeasure`-almost every `(x, y)`, every minimizer on
   `[min x y, max x y]` lies strictly in the interior `Set.Ioo (min x y) (max x y)`, and
   `ae_one_sided_min_stdBrownianBridge` provides the one-sided boundary version.

## Main declarations

* `ProbabilityTheory.ae_distinct_interval_min_stdBrownianBridge`,
  `ProbabilityTheory.ae_unique_globalArgmin_stdBrownianBridge`,
  `ProbabilityTheory.ae_nowhere_monotone_stdBrownianBridge`,
  `ProbabilityTheory.ae_interior_min_stdBrownianBridge`,
  `ProbabilityTheory.ae_one_sided_min_stdBrownianBridge`.

## References

* Valentin Féray, Kelvin Rivera-Lopez, *The permuton limit of random recursive separable
  permutations*, arXiv:2306.04278 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology unitInterval

namespace ProbabilityTheory

section BridgeRegularity

private lemma isCompact_image_Icc (γ : C(unitInterval, ℝ)) (a b : unitInterval) :
    IsCompact (γ '' Set.Icc a b) :=
  isCompact_Icc.image γ.continuous

private lemma sInf_image_Icc_mem (γ : C(unitInterval, ℝ)) {a b : unitInterval} (hab : a ≤ b) :
    sInf (γ '' Set.Icc a b) ∈ γ '' Set.Icc a b :=
  (isCompact_image_Icc γ a b).sInf_mem ((nonempty_Icc.mpr hab).image γ)

private lemma memLp_eval_bridge (u : unitInterval) :
    MemLp (fun γ : C(unitInterval, ℝ) ↦ γ u) 2 stdBrownianBridgeMeasure :=
  (isGaussianProcess_eval_stdBrownianBridgeMeasure.hasGaussianLaw_eval u).memLp_two

private lemma projIcc_rat_coe {q : ℚ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ((Set.projIcc (0 : ℝ) 1 zero_le_one (q : ℝ) : unitInterval) : ℝ) = (q : ℝ) := by
  rw [Set.coe_projIcc, min_eq_right (by exact_mod_cast hq1), max_eq_right (by exact_mod_cast hq0)]

private lemma projIcc_rat_lt {p q : ℚ} (hp0 : 0 ≤ p) (hpq : p < q) (hq1 : q ≤ 1) :
    Set.projIcc (0 : ℝ) 1 zero_le_one (p : ℝ) < Set.projIcc (0 : ℝ) 1 zero_le_one (q : ℝ) := by
  rw [← Subtype.coe_lt_coe, projIcc_rat_coe hp0 (hpq.le.trans hq1),
    projIcc_rat_coe (hp0.trans hpq.le) hq1]
  exact_mod_cast hpq

private lemma projIcc_min_lt_max {x y : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (hy : y ∈ Set.Ioo (0 : ℝ) 1) (hne : x ≠ y) :
    Set.projIcc 0 1 zero_le_one (min x y) < Set.projIcc 0 1 zero_le_one (max x y) := by
  rw [← Subtype.coe_lt_coe, Set.coe_projIcc, Set.coe_projIcc,
    min_eq_right ((min_le_left _ _).trans hx.2.le), max_eq_right (le_min hx.1.le hy.1.le),
    min_eq_right (max_le hx.2.le hy.2.le), max_eq_right (hx.1.le.trans (le_max_left _ _))]
  exact min_lt_max.mpr hne

private lemma monotoneOn_Icc_isClosed (a b : unitInterval) :
    IsClosed {γ : C(unitInterval, ℝ) | MonotoneOn γ (Set.Icc a b)} := by
  have heq : {γ : C(unitInterval, ℝ) | MonotoneOn γ (Set.Icc a b)} =
      ⋂ u ∈ Set.Icc a b, ⋂ v ∈ Set.Icc a b, ⋂ _ : u ≤ v,
        {γ : C(unitInterval, ℝ) | γ u ≤ γ v} := by
    ext γ
    simp only [mem_ofPred_eq, mem_iInter]
    exact ⟨fun h _ hu _ hv huv ↦ h hu hv huv, fun h _ hu _ hv huv ↦ h _ hu _ hv huv⟩
  rw [heq]
  exact isClosed_biInter fun u _ ↦ isClosed_biInter fun v _ ↦ isClosed_iInter fun _ ↦
    isClosed_le (continuous_eval_const u) (continuous_eval_const v)

/-- **Distinct interval minima for Brownian bridges**: for any `0 < a₁ ≤ b₁ < a₂ ≤ b₂ < 1` in
`unitInterval`, almost surely `sInf (γ '' Set.Icc a₁ b₁) ≠ sInf (γ '' Set.Icc a₂ b₂)`. -/
theorem ae_distinct_interval_min_stdBrownianBridge
    {a₁ b₁ a₂ b₂ : unitInterval} (ha₁ : 0 < a₁) (h₁ : a₁ ≤ b₁) (h12 : b₁ < a₂)
    (h₂ : a₂ ≤ b₂) (hb₂ : b₂ < 1) :
    ∀ᵐ (γ : C(unitInterval, ℝ)) ∂(stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)),
      sInf (γ '' Set.Icc a₁ b₁) ≠ sInf (γ '' Set.Icc a₂ b₂) := by
  have hd0 : 0 < (a₁ : ℝ) := ha₁
  have hd1 : 0 < (a₂ : ℝ) - (b₁ : ℝ) := sub_pos.mpr (Subtype.coe_lt_coe.mpr h12)
  have hd2 : 0 < 1 - (b₂ : ℝ) := sub_pos.mpr (Subtype.coe_lt_coe.mpr hb₂)
  let c₀ : ℝ := (a₁ : ℝ)⁻¹
  let c₁ : ℝ := ((a₂ : ℝ) - (b₁ : ℝ))⁻¹
  let c₂ : ℝ := (1 - (b₂ : ℝ))⁻¹
  let v : ℝ := c₀ + 4 * c₁ + c₂
  have hv_pos : 0 < v := by positivity
  let Z : C(unitInterval, ℝ) → ℝ := fun γ ↦ -c₀ * γ a₁ + 2 * c₁ * (γ a₂ - γ b₁) + c₂ * γ b₂
  let h : unitInterval → ℝ := fun t ↦
    -c₀ * (min (t : ℝ) (a₁ : ℝ) - (t : ℝ) * (a₁ : ℝ)) +
      2 * c₁ * ((min (t : ℝ) (a₂ : ℝ) - (t : ℝ) * (a₂ : ℝ)) -
        (min (t : ℝ) (b₁ : ℝ) - (t : ℝ) * (b₁ : ℝ))) +
      c₂ * (min (t : ℝ) (b₂ : ℝ) - (t : ℝ) * (b₂ : ℝ))
  have hh_cont : Continuous h := by
    refine Continuous.add (Continuous.add ?_ ?_) ?_
    · exact continuous_const.mul ((continuous_subtypeVal.min continuous_const).sub
        (continuous_subtypeVal.mul continuous_const))
    · exact continuous_const.mul
        (((continuous_subtypeVal.min continuous_const).sub
          (continuous_subtypeVal.mul continuous_const)).sub
          ((continuous_subtypeVal.min continuous_const).sub
            (continuous_subtypeVal.mul continuous_const)))
    · exact continuous_const.mul
        ((continuous_subtypeVal.min continuous_const).sub
          (continuous_subtypeVal.mul continuous_const))
  have hh_mem_I₁ : ∀ t : unitInterval, t ∈ Set.Icc a₁ b₁ → h t = -1 := fun t ⟨hta₁, htb₁⟩ ↦ by
    have hta₁' : (a₁ : ℝ) ≤ (t : ℝ) := hta₁
    have htb₁' : (t : ℝ) ≤ (b₁ : ℝ) := htb₁
    have hta₂' : (t : ℝ) ≤ (a₂ : ℝ) := htb₁'.trans (Subtype.coe_le_coe.mpr h12.le)
    have htb₂' : (t : ℝ) ≤ (b₂ : ℝ) := hta₂'.trans (Subtype.coe_le_coe.mpr h₂)
    simp only [h, min_eq_right hta₁', min_eq_left htb₁', min_eq_left hta₂', min_eq_left htb₂',
      c₀, c₁, c₂]
    field_simp [hd0.ne', hd1.ne', hd2.ne']; ring
  have hh_mem_I₂ : ∀ t : unitInterval, t ∈ Set.Icc a₂ b₂ → h t = 1 := fun t ⟨hta₂, htb₂⟩ ↦ by
    have hta₂' : (a₂ : ℝ) ≤ (t : ℝ) := hta₂
    have htb₂' : (t : ℝ) ≤ (b₂ : ℝ) := htb₂
    have htb₁' : (b₁ : ℝ) ≤ (t : ℝ) := (Subtype.coe_le_coe.mpr h12.le).trans hta₂'
    have hta₁' : (a₁ : ℝ) ≤ (t : ℝ) := (Subtype.coe_le_coe.mpr h₁).trans htb₁'
    simp only [h, min_eq_right hta₁', min_eq_right hta₂', min_eq_right htb₁',
      min_eq_left htb₂', c₀, c₁, c₂]
    field_simp [hd0.ne', hd1.ne', hd2.ne']; ring
  have hcov_Z : ∀ t : unitInterval,
      cov[fun γ : C(unitInterval, ℝ) ↦ γ t, Z; stdBrownianBridgeMeasure] = h t := fun t ↦ by
    let Z₀ : C(unitInterval, ℝ) → ℝ := fun γ ↦ -c₀ * γ a₁
    let Z₁ : C(unitInterval, ℝ) → ℝ := fun γ ↦ 2 * c₁ * (γ a₂ - γ b₁)
    let Z₂ : C(unitInterval, ℝ) → ℝ := fun γ ↦ c₂ * γ b₂
    have hZ₀_m : MemLp Z₀ 2 stdBrownianBridgeMeasure := (memLp_eval_bridge a₁).const_mul (-c₀)
    have hZ₁_m : MemLp Z₁ 2 stdBrownianBridgeMeasure :=
      ((memLp_eval_bridge a₂).sub (memLp_eval_bridge b₁)).const_mul (2 * c₁)
    have hZ₂_m : MemLp Z₂ 2 stdBrownianBridgeMeasure := (memLp_eval_bridge b₂).const_mul c₂
    have hZ_eq : Z = (Z₀ + Z₁) + Z₂ := rfl
    rw [hZ_eq, covariance_add_right (memLp_eval_bridge t) (hZ₀_m.add hZ₁_m) hZ₂_m,
      covariance_add_right (memLp_eval_bridge t) hZ₀_m hZ₁_m]
    dsimp only [Z₀, Z₁, Z₂]
    rw [covariance_const_mul_right, covariance_const_mul_right, covariance_const_mul_right,
      covariance_fun_sub_right (memLp_eval_bridge t) (memLp_eval_bridge a₂)
        (memLp_eval_bridge b₁),
      covariance_eval_stdBrownianBridgeMeasure, covariance_eval_stdBrownianBridgeMeasure,
      covariance_eval_stdBrownianBridgeMeasure, covariance_eval_stdBrownianBridgeMeasure]
  have hvar_Z : Var[Z; stdBrownianBridgeMeasure] = v := by
    let Z₀ : C(unitInterval, ℝ) → ℝ := fun γ ↦ -c₀ * γ a₁
    let Z₁ : C(unitInterval, ℝ) → ℝ := fun γ ↦ 2 * c₁ * (γ a₂ - γ b₁)
    let Z₂ : C(unitInterval, ℝ) → ℝ := fun γ ↦ c₂ * γ b₂
    have hZ₀_m : MemLp Z₀ 2 stdBrownianBridgeMeasure := (memLp_eval_bridge a₁).const_mul (-c₀)
    have hZ₁_m : MemLp Z₁ 2 stdBrownianBridgeMeasure :=
      ((memLp_eval_bridge a₂).sub (memLp_eval_bridge b₁)).const_mul (2 * c₁)
    have hZ₂_m : MemLp Z₂ 2 stdBrownianBridgeMeasure := (memLp_eval_bridge b₂).const_mul c₂
    have hZm : MemLp Z 2 stdBrownianBridgeMeasure := (hZ₀_m.add hZ₁_m).add hZ₂_m
    rw [← covariance_self (by fun_prop : Measurable Z).aemeasurable]
    have hZ_eq : Z = (Z₀ + Z₁) + Z₂ := rfl
    nth_rw 1 [hZ_eq]
    rw [covariance_add_left (hZ₀_m.add hZ₁_m) hZ₂_m hZm, covariance_add_left hZ₀_m hZ₁_m hZm]
    dsimp only [Z₀, Z₁, Z₂]
    rw [covariance_const_mul_left, covariance_const_mul_left, covariance_const_mul_left,
      covariance_fun_sub_left (memLp_eval_bridge a₂) (memLp_eval_bridge b₁) hZm,
      hcov_Z a₁, hcov_Z a₂, hcov_Z b₁, hcov_Z b₂,
      hh_mem_I₁ a₁ ⟨le_rfl, h₁⟩, hh_mem_I₂ a₂ ⟨le_rfl, h₂⟩, hh_mem_I₁ b₁ ⟨h₁, le_rfl⟩,
      hh_mem_I₂ b₂ ⟨h₂, le_rfl⟩]
    dsimp only [v]; ring
  let decouple : C(unitInterval, ℝ) → C(unitInterval, ℝ) := fun γ ↦
    ⟨fun t ↦ γ t - (h t / v) * Z γ,
      γ.continuous.sub ((hh_cont.div_const v).mul continuous_const)⟩
  have hZ_cont : Continuous Z := by
    change Continuous (fun γ : C(unitInterval, ℝ) ↦
      -c₀ * γ a₁ + 2 * c₁ * (γ a₂ - γ b₁) + c₂ * γ b₂)
    exact ((continuous_const.mul (continuous_eval_const a₁)).add
      (continuous_const.mul ((continuous_eval_const a₂).sub (continuous_eval_const b₁)))).add
      (continuous_const.mul (continuous_eval_const b₂))
  have hdec_cont : Continuous decouple := by
    refine ContinuousMap.continuous_of_continuous_uncurry decouple ?_
    change Continuous (fun p : C(unitInterval, ℝ) × unitInterval ↦
      p.1 p.2 - (h p.2 / v) * Z p.1)
    exact continuous_eval.sub (((hh_cont.comp continuous_snd).div_const v).mul
      (hZ_cont.comp continuous_fst))
  have hgp : IsGaussianProcess
      (Sum.elim (fun (t : unitInterval) (γ : C(unitInterval, ℝ)) ↦ decouple γ t)
        (fun (_ : Unit) (γ : C(unitInterval, ℝ)) ↦ Z γ)) stdBrownianBridgeMeasure := by
    classical
    apply isGaussianProcess_eval_stdBrownianBridgeMeasure.of_isGaussianProcess
    rintro (t | _)
    · exact ⟨{t, a₁, a₂, b₁, b₂},
        { toFun x := x ⟨t, by simp⟩ - (h t / v) *
            (-c₀ * x ⟨a₁, by simp⟩ + 2 * c₁ * (x ⟨a₂, by simp⟩ - x ⟨b₁, by simp⟩) +
              c₂ * x ⟨b₂, by simp⟩)
          map_add' x y := by simp; ring
          map_smul' r x := by simp; ring },
        fun γ ↦ by simp [Sum.elim_inl, decouple, Z]⟩
    · exact ⟨{a₁, a₂, b₁, b₂},
        { toFun x := -c₀ * x ⟨a₁, by simp⟩ + 2 * c₁ * (x ⟨a₂, by simp⟩ - x ⟨b₁, by simp⟩) +
            c₂ * x ⟨b₂, by simp⟩
          map_add' x y := by simp; ring
          map_smul' r x := by simp; ring },
        fun γ ↦ by simp [Sum.elim_inr, Z]⟩
  have hind_proc : IndepFun (fun γ t ↦ decouple γ t) (fun γ (_ : Unit) ↦ Z γ)
      stdBrownianBridgeMeasure := by
    refine IsGaussianProcess.indepFun_of_covariance_eq_zero hgp
      (fun t ↦ ((continuous_eval_const t).comp hdec_cont).measurable.aemeasurable)
      (fun _ ↦ hZ_cont.measurable.aemeasurable) fun t _ ↦ ?_
    have hZm : MemLp Z 2 stdBrownianBridgeMeasure :=
      (((memLp_eval_bridge a₁).const_mul (-c₀)).add
        (((memLp_eval_bridge a₂).sub (memLp_eval_bridge b₁)).const_mul (2 * c₁))).add
        ((memLp_eval_bridge b₂).const_mul c₂)
    change cov[fun γ ↦ γ t - (h t / v) * Z γ, Z; stdBrownianBridgeMeasure] = 0
    rw [covariance_fun_sub_left (memLp_eval_bridge t) (hZm.const_mul _) hZm,
      covariance_const_mul_left, hcov_Z t, covariance_self hZm.aemeasurable, hvar_Z]
    field_simp [hv_pos.ne']; ring
  have hind_dec : IndepFun decouple Z stdBrownianBridgeMeasure := by
    have hcomap :
        MeasurableSpace.comap decouple inferInstance ≤
          MeasurableSpace.comap (fun γ t ↦ decouple γ t) inferInstance := by
      have hborel : (inferInstance : MeasurableSpace C(unitInterval, ℝ)) =
          ⨆ t : unitInterval, (inferInstance : MeasurableSpace ℝ).comap (fun f ↦ f t) :=
        ContinuousMap.borel_eq_iSup_comap_eval
      rw [hborel, MeasurableSpace.comap_iSup, iSup_le_iff]
      intro t
      rw [MeasurableSpace.comap_comp]
      have heq : ((fun f : C(unitInterval, ℝ) ↦ f t) ∘ decouple) =
          (fun g : unitInterval → ℝ ↦ g t) ∘ (fun γ s ↦ decouple γ s) := rfl
      rw [heq, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (measurable_pi_apply t).comap_le
    have hind_comp := hind_proc.comp measurable_id (measurable_pi_apply ())
    rw [IndepFun_iff_Indep] at hind_comp ⊢
    exact indep_of_indep_of_le_left hind_comp hcomap
  let D : C(unitInterval, ℝ) → ℝ := fun η ↦
    sInf (η '' Set.Icc a₂ b₂) - sInf (η '' Set.Icc a₁ b₁)
  have hD_cont : Continuous D := by
    have hc1 : Continuous (fun η : C(unitInterval, ℝ) ↦ sInf (η '' Set.Icc a₂ b₂)) :=
      sInf_Icc_continuousOn.comp_continuous (continuous_id.prodMk (continuous_const :
        Continuous fun _ : C(unitInterval, ℝ) ↦ (a₂, b₂))) fun _ ↦ h₂
    have hc2 : Continuous (fun η : C(unitInterval, ℝ) ↦ sInf (η '' Set.Icc a₁ b₁)) :=
      sInf_Icc_continuousOn.comp_continuous (continuous_id.prodMk (continuous_const :
        Continuous fun _ : C(unitInterval, ℝ) ↦ (a₁, b₁))) fun _ ↦ h₁
    exact hc1.sub hc2
  have hind_real : IndepFun (D ∘ decouple) (fun γ ↦ (2 * v⁻¹) * Z γ) stdBrownianBridgeMeasure :=
    hind_dec.comp hD_cont.measurable (measurable_const_mul (2 * v⁻¹))
  let vNN : ℝ≥0 := Real.toNNReal v
  have hlaw_Z : HasLaw Z (gaussianReal 0 vNN) stdBrownianBridgeMeasure := by
    have hgauss := hgp.hasGaussianLaw_eval (.inr ())
    refine ⟨hgauss.aemeasurable, ?_⟩
    change (stdBrownianBridgeMeasure : Measure _).map
      (Sum.elim (fun t γ ↦ decouple γ t) (fun _ γ ↦ Z γ) (Sum.inr ())) = _
    rw [hgauss.map_eq_gaussianReal]
    have hmean : (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ))[Z] = 0 := by
      have hint (u : unitInterval) : Integrable (fun γ : C(unitInterval, ℝ) ↦ γ u)
          stdBrownianBridgeMeasure :=
        (isGaussianProcess_eval_stdBrownianBridgeMeasure.hasGaussianLaw_eval u).integrable
      let f₀ : C(unitInterval, ℝ) → ℝ := fun γ ↦ -c₀ * γ a₁
      let f₁ : C(unitInterval, ℝ) → ℝ := fun γ ↦ 2 * c₁ * (γ a₂ - γ b₁)
      let f₂ : C(unitInterval, ℝ) → ℝ := fun γ ↦ c₂ * γ b₂
      have hf₀ : Integrable f₀ stdBrownianBridgeMeasure := (hint a₁).const_mul (-c₀)
      have hf₁ : Integrable f₁ stdBrownianBridgeMeasure :=
        ((hint a₂).sub (hint b₁)).const_mul (2 * c₁)
      have hf₂ : Integrable f₂ stdBrownianBridgeMeasure := (hint b₂).const_mul c₂
      change ∫ (γ : C(unitInterval, ℝ)), (f₀ + f₁) γ + f₂ γ
        ∂(stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)) = 0
      rw [integral_add (hf₀.add hf₁) hf₂]
      simp only [Pi.add_apply]
      rw [integral_add hf₀ hf₁]
      dsimp only [f₀, f₁, f₂]
      rw [integral_const_mul, integral_const_mul, integral_sub (hint a₂) (hint b₁),
        integral_const_mul, integral_eval_stdBrownianBridgeMeasure,
        integral_eval_stdBrownianBridgeMeasure, integral_eval_stdBrownianBridgeMeasure,
        integral_eval_stdBrownianBridgeMeasure]
      ring
    change gaussianReal ((stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ))[Z])
        Var[Z; stdBrownianBridgeMeasure].toNNReal = gaussianReal 0 vNN
    rw [hmean, hvar_Z]
  let vInvNN : ℝ≥0 := Real.toNNReal ((2 * v⁻¹) * (2 * v⁻¹) * v)
  have hlaw_vZ : HasLaw (fun γ ↦ (2 * v⁻¹) * Z γ)
      (gaussianReal 0 vInvNN) stdBrownianBridgeMeasure := by
    refine ⟨hlaw_Z.aemeasurable.const_mul (2 * v⁻¹), ?_⟩
    change (stdBrownianBridgeMeasure : Measure _).map ((fun x : ℝ ↦ (2 * v⁻¹) * x) ∘ Z) = _
    rw [← AEMeasurable.map_map_of_aemeasurable (measurable_const_mul (2 * v⁻¹)).aemeasurable
        hlaw_Z.aemeasurable, hlaw_Z.map_eq,
      gaussianReal_map_const_mul (μ := 0) (v := vNN) (2 * v⁻¹)]
    congr 1
    · ring
    · ext; simp only [vInvNN, vNN, NNReal.coe_mul, NNReal.coe_mk,
        Real.coe_toNNReal _ hv_pos.le,
        Real.coe_toNNReal _ (by positivity : 0 ≤ (2 * v⁻¹) * (2 * v⁻¹) * v)]; ring
  have hns : NullSingletonClass ((stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)).map
      (fun γ ↦ (2 * v⁻¹) * Z γ)) := by
    rw [hlaw_vZ.map_eq]
    refine nullSingletonClass_gaussianReal ?_
    intro h0
    have hc : (2 * v⁻¹) * (2 * v⁻¹) * v = 0 := by
      have := congrArg NNReal.toReal h0
      simpa [vInvNN, Real.coe_toNNReal _ (by positivity : 0 ≤ (2 * v⁻¹) * (2 * v⁻¹) * v)]
        using this
    have : (2 * v⁻¹) * (2 * v⁻¹) * v = 4 * v⁻¹ := by field_simp [hv_pos.ne']; ring
    rw [this] at hc
    exact (mul_pos (by norm_num) (inv_pos.mpr hv_pos)).ne' hc
  have sInf_add_const (η : C(unitInterval, ℝ)) {u w : unitInterval} (huw : u ≤ w) (c : ℝ) :
      sInf ((fun t : unitInterval ↦ η t + c) '' Set.Icc u w) = sInf (η '' Set.Icc u w) + c := by
    have himg : (fun t : unitInterval ↦ η t + c) '' Set.Icc u w =
        (fun r : ℝ ↦ r + c) '' (η '' Set.Icc u w) := by
      rw [Set.image_image]
    rw [himg]
    have hne : (η '' Set.Icc u w).Nonempty := (nonempty_Icc.mpr huw).image _
    have hbdd : BddBelow (η '' Set.Icc u w) := (isCompact_image_Icc η u w).bddBelow
    have hbdd2 : BddBelow ((fun r : ℝ ↦ r + c) '' (η '' Set.Icc u w)) :=
      ⟨sInf (η '' Set.Icc u w) + c, fun _ ⟨y, hy, hy'⟩ ↦ by
        have := csInf_le hbdd hy; linarith⟩
    obtain ⟨t, ht, hmin⟩ := sInf_image_Icc_mem η huw
    refine le_antisymm ?_ ?_
    · exact csInf_le hbdd2 ⟨η t, ⟨t, ht, rfl⟩, by rw [hmin]⟩
    · refine le_csInf (hne.image _) ?_
      rintro x ⟨y, hy, hxy⟩
      have := csInf_le hbdd hy; linarith
  have hdiff_eq : ∀ γ : C(unitInterval, ℝ),
      sInf (γ '' Set.Icc a₂ b₂) - sInf (γ '' Set.Icc a₁ b₁) =
        D (decouple γ) + (2 * v⁻¹) * Z γ := by
    intro γ
    have hI₁ : sInf (γ '' Set.Icc a₁ b₁) =
        sInf ((decouple γ) '' Set.Icc a₁ b₁) - v⁻¹ * Z γ := by
      have himg : γ '' Set.Icc a₁ b₁ =
          (fun t : unitInterval ↦ decouple γ t + (-v⁻¹ * Z γ)) '' Set.Icc a₁ b₁ :=
        Set.image_congr fun t ht ↦ by simp [decouple, hh_mem_I₁ t ht]; ring
      rw [himg, sInf_add_const (decouple γ) h₁ (-v⁻¹ * Z γ)]
      ring
    have hI₂ : sInf (γ '' Set.Icc a₂ b₂) =
        sInf ((decouple γ) '' Set.Icc a₂ b₂) + v⁻¹ * Z γ := by
      have himg : γ '' Set.Icc a₂ b₂ =
          (fun t : unitInterval ↦ decouple γ t + v⁻¹ * Z γ) '' Set.Icc a₂ b₂ :=
        Set.image_congr fun t ht ↦ by simp [decouple, hh_mem_I₂ t ht]
      rw [himg, sInf_add_const (decouple γ) h₂ (v⁻¹ * Z γ)]
    rw [hI₁, hI₂]
    dsimp only [D]; ring
  rw [ae_iff]
  have hsub_eq :
      {γ : C(unitInterval, ℝ) | ¬ sInf (γ '' Set.Icc a₁ b₁) ≠ sInf (γ '' Set.Icc a₂ b₂)} =
      (fun γ ↦ (D (decouple γ), (2 * v⁻¹) * Z γ)) ⁻¹' {p : ℝ × ℝ | p.1 + p.2 = 0} := by
    ext γ
    simp only [mem_ofPred_eq, not_not, mem_preimage, ← hdiff_eq γ]
    rw [eq_comm, ← sub_eq_zero, eq_comm]
  rw [hsub_eq]
  have hprod_eq := hind_real.map_prod_eq_prod_map_map
    (hD_cont.measurable.comp hdec_cont.measurable).aemeasurable hlaw_vZ.aemeasurable
  dsimp only [Function.comp_def] at hprod_eq
  have hae_pair : AEMeasurable (fun γ ↦ (D (decouple γ), (2 * v⁻¹) * Z γ))
      stdBrownianBridgeMeasure :=
    (hD_cont.measurable.comp hdec_cont.measurable).aemeasurable.prodMk hlaw_vZ.aemeasurable
  have hmeas_sum0 : MeasurableSet {p : ℝ × ℝ | p.1 + p.2 = 0} :=
    (isClosed_eq (continuous_fst.add continuous_snd) continuous_const).measurableSet
  rw [← Measure.map_apply_of_aemeasurable hae_pair hmeas_sum0, hprod_eq,
    Measure.prod_apply hmeas_sum0]
  have hzero : ∀ x : ℝ, ((stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)).map
      (fun γ ↦ (2 * v⁻¹) * Z γ)) (Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 + p.2 = 0}) = 0 := by
    intro x
    have hpre : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 + p.2 = 0} = {-x} := by
      ext y; simp [add_eq_zero_iff_eq_neg']
    rw [hpre, @measure_singleton _ _ _ hns]
  have hzero' : ∀ x : ℝ, (Measure.map (fun γ ↦ (2 * v⁻¹) * Z γ)
      (Measure.map bridgeProjCLM stdWienerMeasure)) {a | x + a = 0} = 0 := fun x ↦ by
    rw [← coe_stdBrownianBridgeMeasure]
    exact hzero x
  simp [hzero']

/-- Under `stdBrownianBridgeMeasure`, almost every path has a unique global minimizer, which lies
strictly inside `(0, 1)`. -/
theorem ae_unique_globalArgmin_stdBrownianBridge :
    ∀ᵐ (γ : C(unitInterval, ℝ)) ∂(stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)),
      unitIntervalArgmin γ ∈ Set.Ioo (0 : unitInterval) 1 ∧
        ∀ t : unitInterval, γ t = sInf (Set.range γ) → t = unitIntervalArgmin γ := by
  let Q := {q : (ℚ × ℚ) × (ℚ × ℚ) // 0 < q.1.1 ∧ q.1.1 ≤ q.1.2 ∧ q.1.2 < q.2.1 ∧
    q.2.1 ≤ q.2.2 ∧ q.2.2 < 1}
  have hall_q : ∀ᵐ (γ : C(unitInterval, ℝ))
      ∂(stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)),
      ∀ q : Q,
        let a₁ : unitInterval := ⟨q.val.1.1, Rat.cast_nonneg.mpr q.property.1.le,
          (Rat.cast_le.mpr (q.property.2.1.trans
            (q.property.2.2.1.le.trans
                (q.property.2.2.2.1.trans q.property.2.2.2.2.le)))).trans Rat.cast_one.le⟩
        let b₁ : unitInterval :=
            ⟨q.val.1.2, Rat.cast_nonneg.mpr (q.property.1.le.trans q.property.2.1),
          (Rat.cast_le.mpr (q.property.2.2.1.le.trans
              (q.property.2.2.2.1.trans q.property.2.2.2.2.le))).trans
            Rat.cast_one.le⟩
        let a₂ : unitInterval := ⟨q.val.2.1,
          Rat.cast_nonneg.mpr (q.property.1.le.trans (q.property.2.1.trans q.property.2.2.1.le)),
          (Rat.cast_le.mpr (q.property.2.2.2.1.trans q.property.2.2.2.2.le)).trans Rat.cast_one.le⟩
        let b₂ : unitInterval := ⟨q.val.2.2,
          Rat.cast_nonneg.mpr (q.property.1.le.trans (q.property.2.1.trans
              (q.property.2.2.1.le.trans q.property.2.2.2.1))),
          (Rat.cast_le.mpr q.property.2.2.2.2.le).trans Rat.cast_one.le⟩
        sInf (γ '' Set.Icc a₁ b₁) ≠ sInf (γ '' Set.Icc a₂ b₂) := by
    refine ae_all_iff.mpr fun q ↦ ?_
    exact ae_distinct_interval_min_stdBrownianBridge
      (Subtype.coe_lt_coe.mp (Rat.cast_pos.mpr q.property.1))
      (Subtype.coe_le_coe.mp (Rat.cast_le.mpr q.property.2.1))
      (Subtype.coe_lt_coe.mp (Rat.cast_lt.mpr q.property.2.2.1))
      (Subtype.coe_le_coe.mp (Rat.cast_le.mpr q.property.2.2.2.1))
      (Subtype.coe_lt_coe.mp (by change (q.val.2.2 : ℝ) < 1; exact_mod_cast q.property.2.2.2.2))
  filter_upwards [ae_eval_zero_one_stdBrownianBridge, ae_min_neg_stdBrownianBridge, hall_q] with
    γ ⟨h0, h1⟩ ⟨t₀, ht₀⟩ hdistinct
  have hmin_neg : sInf (Set.range γ) < 0 :=
    (csInf_le (isCompact_range γ.continuous).bddBelow (Set.mem_range_self t₀)).trans_lt ht₀
  have hmem_Ioo : ∀ u : unitInterval, γ u = sInf (Set.range γ) →
      u ∈ Set.Ioo (0 : unitInterval) 1 := by
    intro u hu
    have hu0 : u ≠ 0 := fun h ↦ hmin_neg.ne (by rw [← hu, h, h0])
    have hu1 : u ≠ 1 := fun h ↦ hmin_neg.ne (by rw [← hu, h, h1])
    exact ⟨lt_of_le_of_ne (show (0 : unitInterval) ≤ u from u.property.1) hu0.symm,
      lt_of_le_of_ne (show u ≤ 1 from u.property.2) hu1⟩
  refine ⟨hmem_Ioo _ (apply_globalArgmin_eq_sInf γ), fun t ht ↦ ?_⟩
  by_contra hne
  have ht_Ioo := hmem_Ioo t ht
  have hτ_Ioo := hmem_Ioo (unitIntervalArgmin γ) (apply_globalArgmin_eq_sInf γ)
  have hτ_lt : unitIntervalArgmin γ < t :=
    lt_of_le_of_ne (globalArgmin_le_of_eq_sInf γ ht) (Ne.symm hne)
  obtain ⟨r₁, hr₁0, hr₁τ⟩ :=
    exists_rat_btwn (show (0 : ℝ) < (unitIntervalArgmin γ : ℝ) from hτ_Ioo.1)
  obtain ⟨s₁, hs₁τ, hs₁t⟩ := exists_rat_btwn (Subtype.coe_lt_coe.mpr hτ_lt)
  obtain ⟨r₂, hr₂s, hr₂t⟩ := exists_rat_btwn hs₁t
  obtain ⟨s₂, hs₂t, hs₂1⟩ := exists_rat_btwn (show (t : ℝ) < 1 from ht_Ioo.2)
  let q : Q := ⟨((r₁, s₁), (r₂, s₂)),
    Rat.cast_pos.mp hr₁0,
    Rat.cast_le.mp (hr₁τ.le.trans hs₁τ.le),
    Rat.cast_lt.mp hr₂s,
    Rat.cast_le.mp (hr₂t.le.trans hs₂t.le),
    Rat.cast_lt.mp (hs₂1.trans_eq Rat.cast_one.symm)⟩
  have hinf_eq (a b u : unitInterval) (hu : u ∈ Set.Icc a b)
      (hu_min : γ u = sInf (Set.range γ)) :
      sInf (γ '' Set.Icc a b) = sInf (Set.range γ) := by
    refine le_antisymm ?_ ?_
    · rw [← hu_min]; exact csInf_le (isCompact_image_Icc γ a b).bddBelow ⟨u, hu, rfl⟩
    · exact csInf_le_csInf (isCompact_range γ.continuous).bddBelow
        ((Set.nonempty_of_mem hu).image γ) (Set.image_subset_range _ _)
  exact hdistinct q ((hinf_eq _ _ (unitIntervalArgmin γ) ⟨hr₁τ.le, hs₁τ.le⟩
    (apply_globalArgmin_eq_sInf γ)).trans (hinf_eq _ _ t ⟨hr₂t.le, hs₂t.le⟩ ht).symm)

private lemma ae_not_monotoneOn_bridge_Icc {p q : unitInterval} (hpq : p < q) :
    (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ))
      {γ : C(unitInterval, ℝ) | MonotoneOn γ (Set.Icc p q)} = 0 := by
  refine measure_mono_null (fun (γ : C(unitInterval, ℝ)) hmono ↦ ?_)
    (ae_not_min_at_left_of_bridge_drift hpq 0)
  intro t ht
  simpa only [zero_mul, add_zero] using hmono ⟨le_rfl, hpq.le⟩ ht ht.1

/-- **Nowhere monotonicity of Brownian bridge**: almost every path under `stdBrownianBridgeMeasure`
is neither monotone nor antitone on any nondegenerate rational interval `[p, q] ⊆ [0, 1]`. -/
theorem ae_nowhere_monotone_stdBrownianBridge :
    ∀ᵐ (γ : C(unitInterval, ℝ)) ∂(stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)),
      ∀ (p q : ℚ), 0 ≤ p → p < q → q ≤ 1 →
        ¬ MonotoneOn γ (Set.Icc (Set.projIcc 0 1 zero_le_one (p : ℝ))
            (Set.projIcc 0 1 zero_le_one (q : ℝ))) ∧
        ¬ AntitoneOn γ (Set.Icc (Set.projIcc 0 1 zero_le_one (p : ℝ))
            (Set.projIcc 0 1 zero_le_one (q : ℝ))) := by
  let Q := {r : ℚ × ℚ // 0 ≤ r.1 ∧ r.1 < r.2 ∧ r.2 ≤ 1}
  have hsingle : ∀ r : Q,
      ∀ᵐ (γ : C(unitInterval, ℝ)) ∂(stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)),
        ¬ MonotoneOn γ (Set.Icc (Set.projIcc 0 1 zero_le_one (r.val.1 : ℝ))
            (Set.projIcc 0 1 zero_le_one (r.val.2 : ℝ))) ∧
        ¬ AntitoneOn γ (Set.Icc (Set.projIcc 0 1 zero_le_one (r.val.1 : ℝ))
            (Set.projIcc 0 1 zero_le_one (r.val.2 : ℝ))) := fun r ↦ by
    let p : unitInterval := Set.projIcc 0 1 zero_le_one (r.val.1 : ℝ)
    let q : unitInterval := Set.projIcc 0 1 zero_le_one (r.val.2 : ℝ)
    have hpq : p < q := projIcc_rat_lt r.property.1 r.property.2.1 r.property.2.2
    have h1 : ∀ᵐ (γ : C(unitInterval, ℝ))
        ∂(stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)), ¬ MonotoneOn γ (Set.Icc p q) :=
      ae_iff.mpr (by simpa using ae_not_monotoneOn_bridge_Icc hpq)
    have hanti_null : (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ))
        {γ : C(unitInterval, ℝ) | AntitoneOn γ (Set.Icc p q)} = 0 := by
      have heq_set : bridgeReverse ⁻¹' {γ : C(unitInterval, ℝ) |
          MonotoneOn γ (Set.Icc (unitInterval.symm q) (unitInterval.symm p))} =
          {γ : C(unitInterval, ℝ) | AntitoneOn γ (Set.Icc p q)} := by
        ext γ
        simp only [mem_preimage, mem_ofPred_eq, bridgeReverse_apply, MonotoneOn, AntitoneOn]
        constructor
        · intro h a ha b hb hab
          have hle := h ⟨unitInterval.symm_le_symm.mpr hb.2, unitInterval.symm_le_symm.mpr hb.1⟩
            ⟨unitInterval.symm_le_symm.mpr ha.2, unitInterval.symm_le_symm.mpr ha.1⟩
            (unitInterval.symm_le_symm.mpr hab)
          simpa only [unitInterval.symm_symm] using hle
        · intro h a ha b hb hab
          have hb_mem : unitInterval.symm b ∈ Set.Icc p q :=
            ⟨unitInterval.le_symm_comm.mp hb.2, unitInterval.symm_le_comm.mp hb.1⟩
          have ha_mem : unitInterval.symm a ∈ Set.Icc p q :=
            ⟨unitInterval.le_symm_comm.mp ha.2, unitInterval.symm_le_comm.mp ha.1⟩
          exact h hb_mem ha_mem (unitInterval.symm_le_symm.mpr hab)
      rw [← heq_set, ← Measure.map_apply continuous_bridgeReverse.measurable
          (monotoneOn_Icc_isClosed _ _).measurableSet, stdBrownianBridgeMeasure_map_bridgeReverse]
      exact ae_not_monotoneOn_bridge_Icc (unitInterval.symm_lt_symm.mpr hpq)
    exact h1.and (ae_iff.mpr (by simpa using hanti_null))
  filter_upwards [ae_all_iff.mpr hsingle] with γ hγ p q hp0 hpq hq1
  exact hγ ⟨(p, q), hp0, hpq, hq1⟩

/-- **Tonelli/Fubini interiority of interval minimizers for Brownian bridges**: for
`stdBrownianBridgeMeasure`-almost every `γ`, for `(unitUniformMeasure.prod unitUniformMeasure)`-
almost every `(x, y)`, every minimizer of `γ` on `[min x y, max x y]` lies strictly in
`Set.Ioo (min x y) (max x y)`. -/
theorem ae_interior_min_stdBrownianBridge :
    ∀ᵐ (γ : C(unitInterval, ℝ)) ∂(stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)),
      ∀ᵐ p ∂(unitUniformMeasure.prod unitUniformMeasure),
        let x := Set.projIcc 0 1 zero_le_one (min p.1 p.2)
        let y := Set.projIcc 0 1 zero_le_one (max p.1 p.2)
        x < y ∧ ∀ t ∈ Set.Icc x y, γ t = sInf (γ '' Set.Icc x y) → t ∈ Set.Ioo x y := by
  let xFn : ℝ × ℝ → unitInterval := fun p ↦ Set.projIcc 0 1 zero_le_one (min p.1 p.2)
  let yFn : ℝ × ℝ → unitInterval := fun p ↦ Set.projIcc 0 1 zero_le_one (max p.1 p.2)
  have hxFn_cont : Continuous xFn :=
    (continuous_projIcc (a := (0 : ℝ)) (b := 1)).comp (continuous_fst.min continuous_snd)
  have hyFn_cont : Continuous yFn :=
    (continuous_projIcc (a := (0 : ℝ)) (b := 1)).comp (continuous_fst.max continuous_snd)
  have hxy_le : ∀ p : ℝ × ℝ, xFn p ≤ yFn p := fun p ↦
    Set.monotone_projIcc zero_le_one (min_le_max (a := p.1) (b := p.2))
  let Bad : Set (C(unitInterval, ℝ) × (ℝ × ℝ)) :=
    {q | ¬ (q.2.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ q.2.2 ∈ Set.Ioo (0 : ℝ) 1 ∧ q.2.1 ≠ q.2.2 ∧
      sInf (q.1 '' Set.Icc (xFn q.2) (yFn q.2)) < q.1 (xFn q.2) ∧
      sInf (q.1 '' Set.Icc (xFn q.2) (yFn q.2)) < q.1 (yFn q.2))}
  have hBad_meas : MeasurableSet Bad := by
    have h1 : MeasurableSet {q : C(unitInterval, ℝ) × (ℝ × ℝ) | q.2.1 ∈ Set.Ioo (0 : ℝ) 1} :=
      (isOpen_Ioo.preimage (continuous_fst.comp continuous_snd)).measurableSet
    have h2 : MeasurableSet {q : C(unitInterval, ℝ) × (ℝ × ℝ) | q.2.2 ∈ Set.Ioo (0 : ℝ) 1} :=
      (isOpen_Ioo.preimage (continuous_snd.comp continuous_snd)).measurableSet
    have h3 : MeasurableSet {q : C(unitInterval, ℝ) × (ℝ × ℝ) | q.2.1 ≠ q.2.2} :=
      (isClosed_eq (continuous_fst.comp continuous_snd)
        (continuous_snd.comp continuous_snd)).measurableSet.compl
    have hsInf_cont : Continuous (fun q : C(unitInterval, ℝ) × (ℝ × ℝ) ↦
        sInf (q.1 '' Set.Icc (xFn q.2) (yFn q.2))) :=
      sInf_Icc_continuousOn.comp_continuous
        (continuous_fst.prodMk ((hxFn_cont.comp continuous_snd).prodMk
          (hyFn_cont.comp continuous_snd)))
        fun q ↦ hxy_le q.2
    have hqx_cont : Continuous (fun q : C(unitInterval, ℝ) × (ℝ × ℝ) ↦ q.1 (xFn q.2)) :=
      continuous_eval.comp (continuous_fst.prodMk (hxFn_cont.comp continuous_snd))
    have hqy_cont : Continuous (fun q : C(unitInterval, ℝ) × (ℝ × ℝ) ↦ q.1 (yFn q.2)) :=
      continuous_eval.comp (continuous_fst.prodMk (hyFn_cont.comp continuous_snd))
    exact (h1.inter (h2.inter (h3.inter ((isOpen_lt hsInf_cont hqx_cont).measurableSet.inter
      (isOpen_lt hsInf_cont hqy_cont).measurableSet)))).compl
  let μB : Measure C(unitInterval, ℝ) := stdBrownianBridgeMeasure
  let μU₂ : Measure (ℝ × ℝ) := unitUniformMeasure.prod unitUniformMeasure
  have hprod_zero : (μB.prod μU₂) Bad = 0 := by
    rw [← Measure.prod_swap, Measure.map_apply measurable_swap hBad_meas,
      Measure.prod_apply (measurable_swap hBad_meas)]
    have hslice : ∀ᵐ p ∂μU₂, μB (Prod.mk p ⁻¹' (Prod.swap ⁻¹' Bad)) = 0 := by
      have hae_p : ∀ᵐ p ∂μU₂, p.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ p.2 ∈ Set.Ioo (0 : ℝ) 1 ∧ p.1 ≠ p.2 := by
        have h1 : ∀ᵐ p : ℝ × ℝ ∂μU₂, p.1 ∈ Set.Ioo (0 : ℝ) 1 :=
          Measure.quasiMeasurePreserving_fst.ae ae_mem_Ioo_unitUniformMeasure
        have h2 : ∀ᵐ p : ℝ × ℝ ∂μU₂, p.2 ∈ Set.Ioo (0 : ℝ) 1 :=
          Measure.quasiMeasurePreserving_snd.ae ae_mem_Ioo_unitUniformMeasure
        have hdiag : μU₂ {p : ℝ × ℝ | p.1 = p.2} = 0 := by
          rw [Measure.prod_apply (isClosed_eq continuous_fst continuous_snd).measurableSet]
          have hz : ∀ a : ℝ, unitUniformMeasure (Prod.mk a ⁻¹' {p : ℝ × ℝ | p.1 = p.2}) = 0 :=
            fun a ↦ by
              have hpre : Prod.mk a ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {a} := by ext b; simp [eq_comm]
              rw [hpre, measure_singleton]
          simp_rw [hz]; simp
        exact h1.and (h2.and (ae_iff.mpr (by simpa using hdiag)))
      filter_upwards [hae_p] with p ⟨hp1, hp2, hne⟩
      have hae_γ := ae_interior_min_at_stdBrownianBridge (projIcc_min_lt_max hp1 hp2 hne)
      rw [ae_iff] at hae_γ
      refine measure_mono_null (fun (γ : C(unitInterval, ℝ)) hγ ↦ ?_) hae_γ
      simp only [mem_preimage, Prod.swap_prod_mk, mem_ofPred_eq, Bad] at hγ
      exact fun ⟨h₁, h₂⟩ ↦ hγ ⟨hp1, hp2, hne, h₁, h₂⟩
    exact (lintegral_eq_zero_iff (measurable_measure_prodMk_left
      (measurable_swap hBad_meas))).mpr hslice
  rw [Measure.prod_apply hBad_meas, lintegral_eq_zero_iff
    (measurable_measure_prodMk_left hBad_meas)] at hprod_zero
  filter_upwards [hprod_zero] with γ hγ_null
  have hae_γ : ∀ᵐ p ∂μU₂, (γ, p) ∉ Bad := by
    rw [ae_iff]
    have h := hγ_null
    simp only [Pi.zero_apply] at h
    simp only [not_not]
    exact h
  filter_upwards [hae_γ] with p hp
  simp only [mem_ofPred_eq, not_not, Bad] at hp
  rcases hp with ⟨hp1, hp2, hne, hlt1, hlt2⟩
  dsimp only [xFn, yFn] at hlt1 hlt2
  refine ⟨projIcc_min_lt_max hp1 hp2 hne, fun t ht hmin ↦ ?_⟩
  exact ⟨lt_of_le_of_ne ht.1 fun heq ↦ absurd (congrArg γ heq) (hmin ▸ hlt1).ne.symm,
    lt_of_le_of_ne ht.2 fun heq ↦ absurd (congrArg γ heq) (hmin ▸ hlt2).ne⟩

/-- For `stdBrownianBridgeMeasure`-almost every path `γ` and `unitUniformMeasure`-almost every
`u`, `γ` attains strictly smaller values on both `[u, 1]` and `[0, u]` than at `u`. -/
theorem ae_one_sided_min_stdBrownianBridge :
    ∀ᵐ (γ : C(unitInterval, ℝ)) ∂(stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)),
      ∀ᵐ u ∂unitUniformMeasure,
        let u₀ := Set.projIcc 0 1 zero_le_one u
        sInf (γ '' Set.Icc u₀ 1) < γ u₀ ∧ sInf (γ '' Set.Icc 0 u₀) < γ u₀ := by
  let uFn : ℝ → unitInterval := Set.projIcc 0 1 zero_le_one
  have huFn_cont : Continuous uFn := continuous_projIcc (a := (0 : ℝ)) (b := 1)
  let Bad : Set (C(unitInterval, ℝ) × ℝ) :=
    {q | ¬ (q.2 ∈ Set.Ioo (0 : ℝ) 1 ∧
      sInf (q.1 '' Set.Icc (uFn q.2) 1) < q.1 (uFn q.2) ∧
      sInf (q.1 '' Set.Icc 0 (uFn q.2)) < q.1 (uFn q.2))}
  have hBad_meas : MeasurableSet Bad := by
    have h1 : MeasurableSet {q : C(unitInterval, ℝ) × ℝ | q.2 ∈ Set.Ioo (0 : ℝ) 1} :=
      (isOpen_Ioo.preimage continuous_snd).measurableSet
    have hs1 : Continuous (fun q : C(unitInterval, ℝ) × ℝ ↦ sInf (q.1 '' Set.Icc (uFn q.2) 1)) :=
      sInf_Icc_continuousOn.comp_continuous
        (continuous_fst.prodMk ((huFn_cont.comp continuous_snd).prodMk continuous_const))
        fun q ↦ (uFn q.2).property.2
    have hs2 : Continuous (fun q : C(unitInterval, ℝ) × ℝ ↦ sInf (q.1 '' Set.Icc 0 (uFn q.2))) :=
      sInf_Icc_continuousOn.comp_continuous
        (continuous_fst.prodMk (continuous_const.prodMk (huFn_cont.comp continuous_snd)))
        fun q ↦ (uFn q.2).property.1
    have hq : Continuous (fun q : C(unitInterval, ℝ) × ℝ ↦ q.1 (uFn q.2)) :=
      continuous_eval.comp (continuous_fst.prodMk (huFn_cont.comp continuous_snd))
    exact (h1.inter ((isOpen_lt hs1 hq).measurableSet.inter
      (isOpen_lt hs2 hq).measurableSet)).compl
  let μB : Measure C(unitInterval, ℝ) := stdBrownianBridgeMeasure
  have hprod_zero : (μB.prod unitUniformMeasure) Bad = 0 := by
    rw [← Measure.prod_swap, Measure.map_apply measurable_swap hBad_meas,
      Measure.prod_apply (measurable_swap hBad_meas)]
    have hslice : ∀ᵐ u ∂unitUniformMeasure, μB (Prod.mk u ⁻¹' (Prod.swap ⁻¹' Bad)) = 0 := by
      filter_upwards [ae_mem_Ioo_unitUniformMeasure] with u hu
      have h0u : (0 : unitInterval) < uFn u := Subtype.coe_lt_coe.mp (by
        change 0 < (Set.projIcc (0 : ℝ) 1 zero_le_one u : ℝ)
        rw [Set.coe_projIcc, min_eq_right hu.2.le, max_eq_right hu.1.le]; exact hu.1)
      have hu1 : uFn u < (1 : unitInterval) := Subtype.coe_lt_coe.mp (by
        change (Set.projIcc (0 : ℝ) 1 zero_le_one u : ℝ) < 1
        rw [Set.coe_projIcc, min_eq_right hu.2.le, max_eq_right hu.1.le]; exact hu.2)
      have hae_γ := (ae_interior_min_at_stdBrownianBridge hu1).and
        (ae_interior_min_at_stdBrownianBridge h0u)
      rw [ae_iff] at hae_γ
      refine measure_mono_null (fun (γ : C(unitInterval, ℝ)) hγ ↦ ?_) hae_γ
      simp only [mem_preimage, Prod.swap_prod_mk, mem_ofPred_eq, Bad] at hγ
      exact fun ⟨hR, hL⟩ ↦ hγ ⟨hu, hR.1, hL.2⟩
    exact (lintegral_eq_zero_iff (measurable_measure_prodMk_left
      (measurable_swap hBad_meas))).mpr hslice
  rw [Measure.prod_apply hBad_meas, lintegral_eq_zero_iff
    (measurable_measure_prodMk_left hBad_meas)] at hprod_zero
  filter_upwards [hprod_zero] with γ hγ_null
  have hae_γ : ∀ᵐ u ∂unitUniformMeasure, (γ, u) ∉ Bad := by
    rw [ae_iff]
    have h := hγ_null
    simp only [Pi.zero_apply] at h
    simp only [not_not]
    exact h
  filter_upwards [hae_γ] with u hu
  simp only [mem_ofPred_eq, not_not, Bad] at hu
  exact hu.2

end BridgeRegularity

end ProbabilityTheory
