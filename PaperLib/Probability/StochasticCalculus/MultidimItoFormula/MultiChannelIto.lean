module

public import PaperLib.Probability.ParabolicSPDE.MartingaleBDG
public import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.OneDimIto
public import PaperLib.Probability.StochasticCalculus.StochasticExponential

import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Stopping
import PaperLib.Probability.StochasticCalculus.MultiExponentialCLT
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Probability.Process.HittingTime
import TauCeti.Probability.Process.StochasticInterval

/-!
# Multi-Channel 1D `C²` Itô Formulas, Continuous-Time $L^p$ BDG Bounds, and Doléans–Dade Martingales

Stochastic calculus for scalar continuous semimartingales and multidimensional Brownian Itô
integrals driven by a finite family of mutually independent filtered Brownian motions
`hB : ProbabilityTheory.IsFilteredIndepPreBrownian ℱ B P` (`[Fintype ι]`) on a raw filtration `ℱ`:

1. **Multi-channel 1D `C²` Itô formulas**: strongly predictable dyadic Riemann–Itô convergence,
   global `ContDiff ℝ 2` formulas (bounded-horizon and all-time), and open-domain
   `ContDiffOn ℝ 2 f U` formulas (general, strongly predictable, direct locally integrable,
   stopped, `Real.log`, and `rpow`).
2. **Multi-channel continuous-time $L^p$ BDG inequalities (`p > 0`)**: running-supremum,
   fixed-time, and `[s, t]` increment bounds for `indepMultiIto hB H` in `lintegral` and Bochner
   forms via ambient null augmentation.
3. **Multi-channel Doléans–Dade stochastic exponential**: linear SDE characterization, general
   supermartingale expectation bound `≤ 1`, and true `L²`-martingale property with unit expectation
   and explicit second-moment bound for uniformly bounded predictable integrands.
4. **Non-degenerate two-channel witnesses** on `piGluedWienerProcess (Fin 2)`.

## Main declarations

* `ProbabilityTheory.IsFilteredIndepPreBrownian`:
  `tendstoInMeasure_dyadic_riemannIto_multiLocal_predictable`, `ito_formula_contDiff_multi`,
  `ito_formula_contDiff_multi_predictable`, `ito_formula_contDiff_multi_all_time`,
  `ito_formula_contDiff_multi_all_time_predictable`, `ito_formula_contDiffOn_multi`,
  `ito_formula_contDiffOn_multi_predictable`, `ito_formula_contDiffOn_multi_of_locInt`,
  `ito_formula_contDiffOn_multi_stopped`, `ito_formula_log_multi`, `ito_formula_rpow_multi`,
  `lintegral_enorm_sSup_rpow_indepMultiIto_le_bdg`, `lintegral_enorm_rpow_indepMultiIto_le_bdg`,
  `lintegral_enorm_indepMultiIto_sub_rpow_le_bdg`, `integrable_sSup_abs_rpow_indepMultiIto`,
  `integral_sSup_abs_rpow_indepMultiIto_le_bdg`, `integrable_abs_rpow_indepMultiIto_sub`,
  `integral_abs_rpow_indepMultiIto_sub_le_bdg`, `doleansDadeExp_multiLocalItoIntegral_sde`,
  `doleansDadeExp_indepMultiIto_sde`, `integral_doleansDadeExp_indepMultiIto_le_one`,
  `martingale_doleansDadeExp_indepMultiIto_of_bdd`,
  `martingale_doleansDadeExp_indepMultiIto_min_of_bdd_on_Ioc`.
* `ProbabilityTheory`: `piGluedWienerProcess_fin2_sq_ito_witness`,
  `not_piGluedWienerProcess_fin2_sq_zero_drift`.

## References

* Minh-Thang Do, Hoang-Long Ngo, Dai Taguchi, *Strong solution and approximation of
  time-dependent radial Dunkl processes with multiplicative noise*, arXiv:2410.10457 (2024)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace ProbabilityTheory

/-! ### Private shared measure, predictability, and localizing-sequence helpers -/

section PrivateHelpers

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}

private lemma nnvolume_restrict_Iic_eq_Ioc (t : ℝ≥0) :
    nnvolume.restrict (Iic t) = nnvolume.restrict (Ioc 0 t) := by
  rw [← Set.Icc_bot, ← restrict_Ioc_eq_restrict_Icc]; rfl

private lemma integral_Iic_eq_Ioc {f : ℝ≥0 → ℝ} (t : ℝ≥0) :
    ∫ s in Iic t, f s ∂nnvolume = ∫ s in Ioc 0 t, f s ∂nnvolume := by
  rw [nnvolume_restrict_Iic_eq_Ioc]

private lemma integrableOn_Iic_iff_Ioc {f : ℝ≥0 → ℝ} (t : ℝ≥0) :
    IntegrableOn f (Iic t) nnvolume ↔ IntegrableOn f (Ioc 0 t) nnvolume := by
  simp only [IntegrableOn, nnvolume_restrict_Iic_eq_Ioc]

private lemma untopA_coe (x : ℝ≥0) : (x : WithTop ℝ≥0).untopA = x := rfl

private lemma coe_untopA_min_coe {t : ℝ≥0} {x : WithTop ℝ≥0} :
    ((min (t : WithTop ℝ≥0) x).untopA : WithTop ℝ≥0) = min (t : WithTop ℝ≥0) x := by
  cases x with | top => simp; rfl | coe _ => rw [← WithTop.coe_min]; rfl

private lemma measurableSet_predictable_Iic_prod (ℱ : Filtration ℝ≥0 mΩ) (T : ℝ≥0) :
    MeasurableSet[ℱ.predictable] ((Iic T : Set ℝ≥0) ×ˢ (Set.univ : Set Ω)) := by
  have heq : (Iic T : Set ℝ≥0) ×ˢ (Set.univ : Set Ω) =
      ({0} ×ˢ (Set.univ : Set Ω)) ∪ (Ioc 0 T ×ˢ (Set.univ : Set Ω)) := by
    ext ⟨s, ω⟩; simp only [Set.mem_prod, Set.mem_Iic, Set.mem_univ, and_true, Set.mem_union,
      Set.mem_singleton_iff, Set.mem_Ioc]
    exact ⟨fun h ↦ (eq_or_lt_of_le (zero_le : 0 ≤ s)).imp Eq.symm fun h0 ↦ ⟨h0, h⟩,
      fun h ↦ h.elim (fun h0 ↦ h0 ▸ zero_le) fun h1 ↦ h1.2⟩
  rw [heq]; exact (measurableSet_predictable_singleton_bot_prod MeasurableSet.univ).union
    (measurableSet_predictable_Ioc_prod 0 T MeasurableSet.univ)

private lemma isStronglyPredictable_mul {f g : ℝ≥0 → Ω → ℝ} (hf : IsStronglyPredictable ℱ f)
    (hg : IsStronglyPredictable ℱ g) : IsStronglyPredictable ℱ (fun s ω ↦ f s ω * g s ω) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable; exact hf.mul hg

private lemma isStronglyPredictable_set_indicator {S : Set ℝ≥0} {f : ℝ≥0 → Ω → ℝ}
    (hf : IsStronglyPredictable ℱ f) (hS : MeasurableSet[ℱ.predictable] (S ×ˢ (Set.univ : Set Ω))) :
    IsStronglyPredictable ℱ (fun s ω ↦ S.indicator (fun _ ↦ f s ω) s) := by
  classical
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  have heq : Function.uncurry (fun s ω ↦ S.indicator (fun _ ↦ f s ω) s) =
      (S ×ˢ (Set.univ : Set Ω)).indicator (Function.uncurry f) := by
    ext ⟨s, ω⟩; by_cases hs : s ∈ S <;> simp [Function.uncurry, hs]
  change StronglyMeasurable[ℱ.predictable] (Function.uncurry _); rw [heq]; exact hf.indicator hS

private lemma isStronglyPredictable_Iic_indicator {f : ℝ≥0 → Ω → ℝ}
    (hf : IsStronglyPredictable ℱ f) (T : ℝ≥0) :
    IsStronglyPredictable ℱ (fun s ω ↦ (Iic T).indicator (fun _ ↦ f s ω) s) :=
  isStronglyPredictable_set_indicator hf (measurableSet_predictable_Iic_prod ℱ T)

private lemma isStronglyPredictable_doleansDadeExp {M A : ℝ≥0 → Ω → ℝ}
    (hM : IsStronglyPredictable ℱ M) (hA : IsStronglyPredictable ℱ A) :
    IsStronglyPredictable ℱ (doleansDadeExp M A) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable; rw [doleansDadeExp_def]
  exact Real.continuous_exp.comp_stronglyMeasurable (hM.sub (stronglyMeasurable_const.mul hA))

private lemma isStronglyPredictable_indicator_deriv_mul {U : Set ℝ} (hU : IsOpen U) {f : ℝ → ℝ}
    {X σ : ℝ≥0 → Ω → ℝ} (hX : IsStronglyPredictable ℱ X) (hσ : IsStronglyPredictable ℱ σ) :
    IsStronglyPredictable ℱ (fun s ω ↦ U.indicator (deriv f) (X s ω) * σ s ω) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  exact isStronglyPredictable_mul
    (((measurable_deriv f).indicator hU.measurableSet).comp hX.measurable).stronglyMeasurable hσ

private lemma brownianIntegrable_of_bdd [IsFiniteMeasure P] {F : ℝ≥0 → Ω → ℝ} {K : ℝ}
    (hF : IsStronglyPredictable ℱ F) (hFb : ∀ s ω, |F s ω| ≤ K) : BrownianIntegrable ℱ P F :=
  ⟨hF, fun _ ↦ MemLp.of_bound (hF.mono ℱ.predictable_le_prod).aestronglyMeasurable K
    (.of_forall fun p ↦ by simpa [Real.norm_eq_abs, Function.uncurry] using hFb p.1 p.2)⟩

private lemma brownianIntegrable_of_lintegral_sq_le [IsFiniteMeasure P] {F : ℝ≥0 → Ω → ℝ}
    (hF : IsStronglyPredictable ℱ F) (hbd : ∀ T : ℝ≥0, ∃ C : ℝ, ∀ s ∈ Set.Ioc 0 T,
      ∫⁻ ω, ‖F s ω‖ₑ ^ (2 : ℝ) ∂P ≤ ENNReal.ofReal C) : BrownianIntegrable ℱ P F := by
  refine ⟨hF, fun T ↦ ?_⟩
  rw [← NNReal.coe_zero, Measure.comap_coe_nnreal_restrict_Ioc, ← timeMeasure_def]
  have hsm := (hF.mono ℱ.predictable_le_prod).aestronglyMeasurable (μ := (timeMeasure T).prod P)
  rw [memLp_iff_lintegral_rpow_eNorm_lt_top (OfNat.ofNat_ne_zero 2) ENNReal.ofNat_ne_top hsm,
    ENNReal.toReal_ofNat]
  obtain ⟨C, hC⟩ := hbd T
  refine (?_ : ∫⁻ p : ℝ≥0 × Ω, ‖Function.uncurry F p‖ₑ ^ (2 : ℝ) ∂((timeMeasure T).prod P) ≤
    ∫⁻ _s, ENNReal.ofReal C ∂(timeMeasure T)).trans_lt ?_
  · rw [lintegral_prod _ (hsm.eNorm.pow_const 2), timeMeasure_def]
    exact lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ hC s hs)
  · rw [lintegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top (timeMeasure T) Set.univ)

private lemma integrable_and_integral_rpow_le_of_lintegral {F G : Ω → ℝ} {C p : ℝ}
    (hC : 0 ≤ C) (hp : 0 < p) (hF_asm : AEStronglyMeasurable (fun ω ↦ F ω ^ p) P)
    (hF_nn : ∀ ω, 0 ≤ F ω) (hG_nn : ∀ ω, 0 ≤ G ω)
    (hG_int : Integrable (fun ω ↦ G ω ^ (p / 2)) P)
    (hbd : ∫⁻ ω, ‖F ω‖ₑ ^ p ∂P ≤ ENNReal.ofReal C * ∫⁻ ω, ENNReal.ofReal (G ω) ^ (p / 2) ∂P) :
    Integrable (fun ω ↦ F ω ^ p) P ∧ ∫ ω, F ω ^ p ∂P ≤ C * ∫ ω, G ω ^ (p / 2) ∂P := by
  have hR_eq : ENNReal.ofReal (C * ∫ ω, G ω ^ (p / 2) ∂P) =
      ENNReal.ofReal C * ∫⁻ ω, ENNReal.ofReal (G ω) ^ (p / 2) ∂P := by
    rw [ENNReal.ofReal_mul hC, ofReal_integral_eq_lintegral_ofReal hG_int
      (.of_forall fun ω ↦ Real.rpow_nonneg (hG_nn ω) _)]
    congr 1; exact lintegral_congr fun ω ↦
      (ENNReal.ofReal_rpow_of_nonneg (hG_nn ω) (half_pos hp).le).symm
  have hL_eq : (∫⁻ ω, ‖F ω ^ p‖ₑ ∂P) = ∫⁻ ω, ‖F ω‖ₑ ^ p ∂P := lintegral_congr fun ω ↦ by
    rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg (hF_nn ω) p), Real.eNorm_eq_ofReal (hF_nn ω),
      ENNReal.ofReal_rpow_of_nonneg (hF_nn ω) hp.le]
  have hF_int : Integrable (fun ω ↦ F ω ^ p) P :=
    ⟨hF_asm, hasFiniteIntegral_iff_eNorm.mpr (hL_eq ▸ hbd.trans_lt (hR_eq ▸ ENNReal.ofReal_lt_top))⟩
  refine ⟨hF_int, (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC
    (integral_nonneg fun ω ↦ Real.rpow_nonneg (hG_nn ω) _))).mp ?_⟩
  rw [hR_eq, ofReal_integral_eq_lintegral_ofReal hF_int
    (.of_forall fun ω ↦ Real.rpow_nonneg (hF_nn ω) p)]
  exact (lintegral_congr fun ω ↦ by
    rw [Real.eNorm_eq_ofReal (hF_nn ω), ENNReal.ofReal_rpow_of_nonneg (hF_nn ω) hp.le]).trans_le hbd

private lemma ae_continuousOn_ito_rhs {M d : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
    (hMc : ∀ᵐ ω ∂P, Continuous (fun t ↦ M t ω))
    (hd : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ d s ω) (Iic T) nnvolume) :
    ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ M t ω + ∫ s in Iic t, d s ω ∂nnvolume) (Icc 0 T) :=
  (hMc.and hd).mono fun _ ⟨hcM, hdω⟩ ↦ hcM.continuousOn.add
    ((continuousOn_and_boundedVariationOn_integral_Ioc
      ((integrableOn_Iic_iff_Ioc T).mp hdω)).1.congr fun _ ht ↦ by
        dsimp only; rw [min_eq_left ht.2, integral_Iic_eq_Ioc])

private lemma integrableOn_ito_multi_drift {ι : Type*} [Fintype ι]
    {g₁ g₂ b : ℝ≥0 → ℝ} {σ : ι → ℝ≥0 → ℝ} {t : ℝ≥0}
    (hg₁ : ContinuousOn g₁ (Icc 0 t)) (hg₂ : ContinuousOn g₂ (Icc 0 t))
    (hb : IntegrableOn b (Iic t) nnvolume)
    (hσ : ∀ j, IntegrableOn (fun s ↦ (σ j s) ^ 2) (Ioc 0 t) nnvolume) :
    IntegrableOn (fun s ↦ g₁ s * b s) (Iic t) nnvolume ∧
      IntegrableOn (fun s ↦ (1 / 2) * g₂ s * ∑ j : ι, (σ j s) ^ 2) (Iic t) nnvolume := by
  obtain ⟨C₁, hC₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hg₁
  obtain ⟨C₂, hC₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hg₂
  have hsum : IntegrableOn (fun s ↦ ∑ j : ι, (σ j s) ^ 2) (Iic t) nnvolume :=
    (integrableOn_Iic_iff_Ioc t).mpr (integrable_finsetSum Finset.univ fun j _ ↦ hσ j)
  have hsm₁ : AEStronglyMeasurable g₁ (nnvolume.restrict (Iic t)) :=
    (hg₁.mono fun _ hs ↦ ⟨zero_le, hs⟩).aestronglyMeasurable measurableSet_Iic
  have hsm₂ : AEStronglyMeasurable g₂ (nnvolume.restrict (Iic t)) :=
    (hg₂.mono fun _ hs ↦ ⟨zero_le, hs⟩).aestronglyMeasurable measurableSet_Iic
  refine ⟨(hb.norm.const_mul C₁).mono' (hsm₁.mul hb.aestronglyMeasurable)
      ((ae_restrict_mem measurableSet_Iic).mono fun s hs ↦ by
        rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_right
          (by simpa [Real.norm_eq_abs] using hC₁ s ⟨zero_le, hs⟩) (abs_nonneg _)),
    (hsum.const_mul ((1 / 2) * C₂)).mono'
      ((aestronglyMeasurable_const.mul hsm₂).mul hsum.aestronglyMeasurable)
      ((ae_restrict_mem measurableSet_Iic).mono fun s hs ↦ by
        have hnn : 0 ≤ ∑ j : ι, (σ j s) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        rw [Real.norm_eq_abs, abs_mul, abs_mul,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2), abs_of_nonneg hnn]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (by simpa [Real.norm_eq_abs] using hC₂ s ⟨zero_le, hs⟩) (by positivity)) hnn)⟩

private lemma exists_joint_localizing_stopping_fin {ι : Type*} [Finite ι] [IsFiniteMeasure P]
    {σ : ι → ℝ≥0 → Ω → ℝ} (hσ : ∀ j, LocallyBrownianIntegrable ℱ P (σ j)) :
    ∃ τ : ℕ → Ω → WithTop ℝ≥0, (∀ R, IsStoppingTime ℱ (τ R)) ∧
      (∀ᵐ ω ∂P, Tendsto (fun R ↦ τ R ω) atTop (𝓝 ⊤)) ∧
      ∀ R j, BrownianIntegrable ℱ P
        (fun s ω ↦ if (s : WithTop ℝ≥0) ≤ τ R ω then σ j s ω else 0) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  choose τj hτ_loc _ _ hτ_bi using fun j ↦ (hσ j).exists_isLocalizingSequence_brownianIntegrable
  let τ (R : ℕ) (ω : Ω) : WithTop ℝ≥0 := Finset.univ.inf (fun j ↦ τj j R ω)
  have hlt_iff {R : ℕ} {ω : Ω} {a : WithTop ℝ≥0} :
      a < τ R ω ↔ a < ⊤ ∧ ∀ j : ι, a < τj j R ω := by
    by_cases ha : a = ⊤
    · subst ha; simp [not_top_lt]
    · simp only [ha, lt_top_iff_ne_top, ne_eq, not_false_eq_true, true_and]
      refine ⟨fun h j ↦ h.trans_le (Finset.inf_le (Finset.mem_univ j)), fun h ↦ ?_⟩
      rcases (Finset.univ : Finset ι).eq_empty_or_nonempty with hemp | hne
      · dsimp only [τ]; rw [hemp, Finset.inf_empty]; exact lt_top_iff_ne_top.mpr ha
      · obtain ⟨j₀, _, hj₀⟩ := Finset.exists_min_image Finset.univ (fun j ↦ τj j R ω) hne
        have hinf : τ R ω = τj j₀ R ω := le_antisymm (Finset.inf_le (Finset.mem_univ j₀))
          (Finset.le_inf fun j _ ↦ hj₀ j (Finset.mem_univ j))
        exact hinf.symm ▸ h j₀
  have hτ_stop (R : ℕ) : IsStoppingTime ℱ (τ R) := fun t ↦ by
    have heq : {ω | τ R ω ≤ (t : WithTop ℝ≥0)} = ⋃ j : ι, {ω | τj j R ω ≤ (t : WithTop ℝ≥0)} := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
      refine ⟨fun h ↦ ?_, fun ⟨j, hj⟩ ↦ (Finset.inf_le (Finset.mem_univ j)).trans hj⟩
      by_contra hno; push Not at hno
      exact (hlt_iff.mpr ⟨WithTop.coe_lt_top t, hno⟩).not_ge h
    rw [heq]; exact MeasurableSet.iUnion fun j ↦ (hτ_loc j).isStoppingTime R t
  refine ⟨τ, hτ_stop, ?_, fun R j ↦ ?_⟩
  · filter_upwards [ae_all_iff.mpr fun j ↦ (hτ_loc j).tendsto_top] with ω hω
    refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun _ h ↦ absurd h not_top_lt⟩
    filter_upwards [Filter.eventually_all.mpr fun j ↦ (tendsto_order.mp (hω j)).1 a ha] with R hR
    exact hlt_iff.mpr ⟨ha, hR⟩
  · have heq : (fun (s : ℝ≥0) ω ↦ if (s : WithTop ℝ≥0) ≤ τ R ω then σ j s ω else 0) =
        fun (s : ℝ≥0) ω ↦ if (s : WithTop ℝ≥0) ≤ τ R ω then
          (if (s : WithTop ℝ≥0) ≤ τj j R ω then σ j s ω else 0) else 0 := by
      ext s ω; by_cases h : (s : WithTop ℝ≥0) ≤ τ R ω
      · rw [ite_eq_left h, ite_eq_left h,
          ite_eq_left (h.trans (Finset.inf_le (f := fun k ↦ τj k R ω) (Finset.mem_univ j)))]
      · rw [ite_eq_right h, ite_eq_right h]
    rw [heq]; exact (hτ_bi j R).ite_le (hτ_stop R)

private lemma multiLocalItoIntegral_congr_indist {ι : Type*} [Fintype ι] {B : ι → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P) (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    {F₁ F₂ : ι → ℝ≥0 → Ω → ℝ} (hF₁ : ∀ j, LocallyBrownianIntegrable ℱ P (F₁ j))
    (hF₂ : ∀ j, IsStronglyPredictable ℱ (F₂ j))
    (heq : ∀ j, ∀ᵐ ω ∂P, ∀ s : ℝ≥0, F₁ j s ω = F₂ j s ω) :
    multiLocalItoIntegral hB F₁ ≡ᵐ[P] multiLocalItoIntegral hB F₂ := by
  have hcoord (j : ι) := (hB.coord_isFilteredPreBrownianReal j).localItoIntegral_congr_indist
    (hc j) (hF₁ j) (hF₂ j) fun _ ↦ (heq j).mono fun _ h ↦ .of_forall h
  filter_upwards [ae_all_iff.mpr hcoord] with ω hω t
  simp only [multiLocalItoIntegral_apply]; exact Finset.sum_congr rfl fun j _ ↦ hω j t

private lemma multiLocalItoIntegral_eq_of_ae_eq_on_Ioc {ι : Type*} [Fintype ι]
    {B : ι → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    {F₁ F₂ : ι → ℝ≥0 → Ω → ℝ} (hF₁ : ∀ j, LocallyBrownianIntegrable ℱ P (F₁ j))
    (hF₂ : ∀ j, LocallyBrownianIntegrable ℱ P (F₂ j)) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, (∀ j, ∀ s ∈ Ioc 0 t, F₁ j s ω = F₂ j s ω) →
      multiLocalItoIntegral hB F₁ t ω = multiLocalItoIntegral hB F₂ t ω := by
  have hcoord (j : ι) : ∀ᵐ ω ∂P, (∀ s ∈ Ioc 0 t, F₁ j s ω = F₂ j s ω) →
      (hB.coord_isFilteredPreBrownianReal j).localItoIntegral (F₁ j) t ω =
        (hB.coord_isFilteredPreBrownianReal j).localItoIntegral (F₂ j) t ω := by
    let hBj := hB.coord_isFilteredPreBrownianReal j
    filter_upwards [(hBj.localItoIntegral_sub_indist (hc j) (hF₁ j) (hF₂ j)).ae_eq_eval t,
      hBj.localItoIntegral_eq_zero_on_event_ae (hc j) ((hF₁ j).sub (hF₂ j)) t]
      with ω hsub hzero heq
    have h0 := hzero fun s hs ↦ sub_eq_zero.mpr (heq s hs)
    dsimp only [Pi.sub_apply] at hsub; linarith
  filter_upwards [ae_all_iff.mpr hcoord] with ω hω heq
  simp only [multiLocalItoIntegral_apply]; exact Finset.sum_congr rfl fun j _ ↦ hω j (heq j)

end PrivateHelpers

/-! ### Section 1: Multi-channel 1D `C²` Itô formulas (global `ContDiff ℝ 2`) -/

namespace IsFilteredIndepPreBrownian

variable {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ}

/-- Strongly predictable specialization of
`IsFilteredIndepPreBrownian.tendstoInMeasure_dyadic_riemannIto_multiLocal` where `G` appears
directly inside `multiLocalItoIntegral`. -/
theorem tendstoInMeasure_dyadic_riemannIto_multiLocal_predictable
    (hB : IsFilteredIndepPreBrownian ℱ B P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {G Z b : ℝ≥0 → Ω → ℝ} {σ : ι → ℝ≥0 → Ω → ℝ}
    (hG_pred : IsStronglyPredictable ℱ G) (hG_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ G t ω))
    (hZ_ad : Adapted ℱ Z) (hσ : ∀ i, LocallyBrownianIntegrable ℱ P (σ i))
    {T : ℝ≥0} (hb : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ b s ω) (Iic T) nnvolume)
    (hZ : ∀ᵐ ω ∂P, ∀ t ≤ T,
      Z t ω = Z 0 ω + multiLocalItoIntegral hB σ t ω + ∫ s in Iic t, b s ω ∂nnvolume) :
    TendstoInMeasure P
      (fun m ω ↦ ∑ k ∈ Finset.range (2 ^ m),
        G (((k : ℝ≥0) * T) / (2 ^ m : ℝ≥0)) ω *
          (Z ((((k + 1 : ℕ) : ℝ≥0) * T) / (2 ^ m : ℝ≥0)) ω -
            Z (((k : ℝ≥0) * T) / (2 ^ m : ℝ≥0)) ω))
      atTop
      (fun ω ↦ multiLocalItoIntegral hB (fun i s ω' ↦ G s ω' * σ i s ω') T ω +
        ∫ s in Iic T, G s ω * b s ω ∂nnvolume) := by
  refine (hB.tendstoInMeasure_dyadic_riemannIto_multiLocal hc
    (fun t ↦ (hG_pred.stronglyAdapted t).measurable) hG_cont hZ_ad hσ hb hZ).congr_right ?_
  have heq := (multiLocalItoIntegral_congr_indist hB hc
    (fun i ↦ (hσ i).mul_continuous_predictable
      (isStronglyPredictable_predictableLeftSample hG_pred.stronglyAdapted)
      (hG_cont.mono fun _ hcω ↦ by
        simpa only [fun s ↦ predictableLeftSample_eq_of_continuous hcω s] using hcω))
    (fun i ↦ isStronglyPredictable_mul hG_pred (hσ i).isStronglyPredictable)
    fun _ ↦ hG_cont.mono fun _ hcω s ↦ by
      rw [predictableLeftSample_eq_of_continuous hcω s]).ae_eq_eval T
  exact heq.mono fun ω hω ↦ congrArg (· + ∫ s in Iic T, G s ω * b s ω ∂nnvolume) hω

private lemma ito_formula_contDiff_multi_fixed_time
    (hB : IsFilteredIndepPreBrownian ℱ B P) (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (t : ℝ≥0) {X b : ℝ≥0 → Ω → ℝ} {σ : ι → ℝ≥0 → Ω → ℝ}
    (hX_ad : Adapted ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun s ↦ X s ω))
    (hσ : ∀ j, LocallyBrownianIntegrable ℱ P (σ j))
    (hb : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ b s ω) (Iic t) nnvolume)
    (hX : ∀ᵐ ω ∂P, ∀ s ≤ t,
      X s ω = X 0 ω + multiLocalItoIntegral hB σ s ω + ∫ u in Iic s, b u ω ∂nnvolume) :
    (fun ω ↦ f (X t ω) - f (X 0 ω)) =ᵐ[P] fun ω ↦
      multiLocalItoIntegral hB
        (fun j s ω' ↦ deriv f (predictableLeftSample X s ω') * σ j s ω') t ω +
      ∫ s in Iic t, (deriv f (X s ω) * b s ω +
        (1 / 2) * deriv (deriv f) (X s ω) * ∑ j : ι, (σ j s ω) ^ 2) ∂nnvolume := by
  classical
  have := hB.isProbabilityMeasure
  let hB' := hB.ambientNullAugmentation
  have hσ' (j : ι) :=
    locallyBrownianIntegrable_mono ((Filtration.ambientNullAugmentation P).le_closure ℱ) (hσ j)
  have hdf_cont : Continuous (deriv f) := hf.continuous_deriv (by norm_num)
  have hddf_cont : Continuous (deriv (deriv f)) :=
    (show ContDiff ℝ 1 (deriv f) from (hf : ContDiff ℝ ((1 : ℕ) + 1) f).deriv').continuous_deriv
      le_rfl
  have hS := hB.tendstoInMeasure_dyadic_riemannIto_multiLocal hc
    (G := fun s ω ↦ deriv f (X s ω)) (fun s ↦ hdf_cont.measurable.comp (hX_ad s))
    (hX_cont.mono fun _ h ↦ hdf_cont.comp h) hX_ad hσ hb hX
  have hG_pred_eq := multiLocalItoIntegral_congr_indist hB hc
    (fun j ↦ (hσ j).mul_continuous_predictable
      (isStronglyPredictable_predictableLeftSample (X := fun u ω ↦ deriv f (X u ω))
        fun u ↦ (hdf_cont.measurable.comp (hX_ad u)).stronglyMeasurable)
      (hX_cont.mono fun _ hcω ↦ (hdf_cont.comp hcω).congr fun s ↦
        (predictableLeftSample_eq_of_continuous (X := fun u ω' ↦ deriv f (X u ω'))
          (hdf_cont.comp hcω) s).symm))
    (fun j ↦ (locallyBrownianIntegrable_deriv_comp_mul hf hX_ad hX_cont (hσ j))
      |>.isStronglyPredictable)
    fun _ ↦ hX_cont.mono fun _ hcω s ↦ by
      rw [predictableLeftSample_eq_of_continuous (X := fun u ω' ↦ deriv f (X u ω'))
        (hdf_cont.comp hcω) s, predictableLeftSample_eq_of_continuous hcω s]
  obtain ⟨τ, hτ_stop, hτ_top, hτ_bi⟩ := exists_joint_localizing_stopping_fin hσ'
  have hπ (m : ℕ) := isGridPartition_uniformNNRealGrid t m
  have hmesh : Tendsto (fun m ↦ (partitionMesh (uniformNNRealGrid t m) : ℝ)) atTop (𝓝 0) := by
    simpa only [NNReal.coe_zero] using
      NNReal.tendsto_coe.mpr (tendsto_partitionMesh_uniformNNRealGrid t)
  have hon_R (R : ℕ) : ∀ᵐ ω ∂P, (t : WithTop ℝ≥0) < τ R ω → f (X t ω) - f (X 0 ω) =
      multiLocalItoIntegral hB
        (fun j s ω' ↦ deriv f (predictableLeftSample X s ω') * σ j s ω') t ω +
      ∫ s in Iic t, (deriv f (X s ω) * b s ω +
        (1 / 2) * deriv (deriv f) (X s ω) * ∑ j : ι, (σ j s ω) ^ 2) ∂nnvolume := by
    let σR (j : ι) (s : ℝ≥0) (ω : Ω) : ℝ := if (s : WithTop ℝ≥0) ≤ τ R ω then σ j s ω else 0
    have hσR_sq : ∀ᵐ ω ∂P, ∀ S : ℝ≥0,
        IntegrableOn (fun s ↦ ∑ j : ι, (σR j s ω) ^ 2) (Ioc 0 S) nnvolume :=
      (ae_all_iff.mpr fun j ↦ (hτ_bi R j).locallyBrownianIntegrable.ae_integrableOn_sq).mono
        fun _ hω S ↦ integrable_finsetSum Finset.univ fun j _ ↦ hω j S
    have hclip (u : ℝ≥0) (hu : u ≤ t) : TendstoInMeasure P
        (fun m ω ↦ covariationSum (fun s ↦ indepMultiIto hB' σR s ω)
          (fun s ↦ indepMultiIto hB' σR s ω) (fun i ↦ min (uniformNNRealGrid t m i) u))
        atTop (fun ω ↦ ∫ s in Ioc 0 u, (∑ j : ι, (σR j s ω) ^ 2) ∂nnvolume) :=
      (hB'.tendstoInMeasure_covariationSum_indepMultiIto hc (hτ_bi R)
        (fun m ↦ isGridPartition_min hu (hπ m)) (squeeze_zero (fun _ ↦ NNReal.coe_nonneg _)
          (fun m ↦ NNReal.coe_le_coe.mpr (partitionMesh_min_le (hπ m).monotone u)) hmesh))
        |>.congr_right ((ae_all_iff.mpr fun j ↦
          (hτ_bi R j).locallyBrownianIntegrable.ae_integrableOn_sq).mono fun _ hω ↦ by
            simp only [multiItoQuadVar_apply, itoQuadVar_apply]
            exact (integral_finsetSum Finset.univ fun j _ ↦ hω j u).symm)
    obtain ⟨φ, hφ, hqv⟩ := exists_strictMono_ae_hasPathwiseQuadVarAlong_of_tendstoInMeasure
      (M := indepMultiIto hB' σR) (g := fun s ω ↦ ∑ j : ι, (σR j s ω) ^ 2)
      (hB'.ae_continuous_indepMultiIto hc (hτ_bi R))
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hσR_sq hπ hmesh hclip
    obtain ⟨ψ, hψ, hS_ae⟩ := (hS.comp hφ.tendsto_atTop).exists_seq_tendsto_ae
    filter_upwards [hX_cont, hb, hX, ae_all_iff.mpr fun j ↦ (hσ j).ae_integrableOn_sq, hqv, hS_ae,
      ae_all_iff.mpr fun j ↦ (hB.coord_isFilteredPreBrownianReal j)
        |>.localItoIntegral_ambientNullAugmentation_indist (hc j) (hσ j),
      ae_all_iff.mpr fun j ↦ (hB'.coord_isFilteredPreBrownianReal j)
        |>.stoppedProcess_localItoIntegral_eq_itoIntegral_indist (hc j) (hσ' j) (hτ_stop R)
          (hτ_bi R j),
      hG_pred_eq.ae_eq_eval t]
      with ω hcX hbω hXω hσsq ⟨hgω, hqvω⟩ hSω hloc_aug hstop hGeq htτ
    have hAbv := continuousOn_and_bv_real_integral (X 0 ω) ((integrableOn_Iic_iff_Ioc t).mp hbω)
    have hqv_X : HasPathwiseQuadVarAlong (fun r ↦ X r.toNNReal ω)
        (densityStieltjes (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hgω) 0 (t : ℝ) atTop
        (fun k i ↦ (uniformNNRealGrid t (φ (ψ k)) i : ℝ)) := by
      refine hasPathwiseQuadVarAlong_congr_Icc
        ((hasPathwiseQuadVarAlong_comp_nat hqvω hψ).add_of_boundedVariationOn t.coe_nonneg
          hAbv.1 hAbv.2) fun r hr ↦ ?_
      have hr_le : r.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.mpr hr.2
      have hM_eq : multiLocalItoIntegral hB σ r.toNNReal ω = indepMultiIto hB' σR r.toNNReal ω := by
        simp only [multiLocalItoIntegral_apply, indepMultiIto_apply]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hst := hstop j r.toNNReal
        rw [stoppedProcess_eq_of_le ((WithTop.coe_le_coe.mpr hr_le).trans htτ.le)] at hst
        exact (hloc_aug j r.toNNReal).symm.trans hst
      dsimp only [Pi.add_apply]
      rw [hXω r.toNNReal hr_le, hM_eq, min_eq_left hr_le, integral_Iic_eq_Ioc]; ring
    have hpath := hqv_X.tendsto_leftItoSum_comp t.coe_nonneg hf
    rw [Real.toNNReal_coe, Real.toNNReal_zero, setIntegral_densityStieltjes_eq _ hgω t
      (h := fun r ↦ deriv (deriv f) (X r.toNNReal ω))
      ((hddf_cont.comp (hcX.comp continuous_real_toNNReal)).continuousOn)] at hpath
    have hSω' : Tendsto (fun k ↦ leftItoSum (deriv f ∘ fun r : ℝ ↦ X r.toNNReal ω)
        (fun r : ℝ ↦ X r.toNNReal ω) (fun i ↦ (uniformNNRealGrid t (φ (ψ k)) i : ℝ))) atTop
        (𝓝 (multiLocalItoIntegral hB
              (fun j s ω' ↦ deriv f (predictableLeftSample X s ω') * σ j s ω') t ω +
            ∫ s in Iic t, deriv f (X s ω) * b s ω ∂nnvolume)) := by
      rw [← hGeq]; refine hSω.congr fun k ↦ ?_
      dsimp only [Function.comp_apply]; rw [leftItoSum_def, ← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun _ _ ↦ by
        simp only [Function.comp_apply, Real.toNNReal_coe, uniformNNRealGrid_apply,
          Fin.val_castSucc, Fin.val_succ]
    have heq := tendsto_nhds_unique hSω' hpath
    have hsq_eq : ∫ s in Ioc 0 t, deriv (deriv f) (X s ω) * (∑ j : ι, (σR j s ω) ^ 2) ∂nnvolume =
        ∫ s in Iic t, deriv (deriv f) (X s ω) * (∑ j : ι, (σ j s ω) ^ 2) ∂nnvolume := by
      rw [integral_Iic_eq_Ioc]
      exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ congrArg _ <|
        Finset.sum_congr rfl fun j _ ↦ by
          dsimp only [σR]; rw [ite_eq_left ((WithTop.coe_le_coe.mpr hs.2).trans htτ.le)]
    obtain ⟨hI1, hI2⟩ := integrableOn_ito_multi_drift (g₁ := fun s ↦ deriv f (X s ω))
      (g₂ := fun s ↦ deriv (deriv f) (X s ω))
      (hdf_cont.comp hcX).continuousOn (hddf_cont.comp hcX).continuousOn hbω fun j ↦ hσsq j t
    simp_rw [Real.toNNReal_coe] at heq; rw [hsq_eq] at heq
    rw [integral_add hI1 hI2, show ∫ s in Iic t,
        (1 / 2) * deriv (deriv f) (X s ω) * ∑ j : ι, (σ j s ω) ^ 2 ∂nnvolume =
        (1 / 2) * ∫ s in Iic t, deriv (deriv f) (X s ω) * ∑ j : ι, (σ j s ω) ^ 2 ∂nnvolume by
      simp_rw [mul_assoc]; exact integral_const_mul _ _]
    linarith
  filter_upwards [hτ_top, ae_all_iff.mpr hon_R] with ω htop hR
  obtain ⟨R, hR'⟩ := (htop.eventually (eventually_gt_nhds (WithTop.coe_lt_top t))).exists
  exact hR R hR'

/-- **Multi-channel 1D `C²` Itô formula (`ContDiff ℝ 2 f`) on a raw filtration `ℱ`**:
simultaneous `P`-almost-sure identity for all `t ≤ T`. -/
theorem ito_formula_contDiff_multi
    (hB : IsFilteredIndepPreBrownian ℱ B P) (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {T : ℝ≥0} {X b : ℝ≥0 → Ω → ℝ} {σ : ι → ℝ≥0 → Ω → ℝ}
    (hX_ad : Adapted ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hσ : ∀ j, LocallyBrownianIntegrable ℱ P (σ j))
    (hb : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ b s ω) (Iic T) nnvolume)
    (hX : ∀ᵐ ω ∂P, ∀ t ≤ T,
      X t ω = X 0 ω + multiLocalItoIntegral hB σ t ω + ∫ s in Iic t, b s ω ∂nnvolume) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, f (X t ω) - f (X 0 ω) =
      multiLocalItoIntegral hB
        (fun j s ω' ↦ deriv f (predictableLeftSample X s ω') * σ j s ω') t ω +
      ∫ s in Iic t, (deriv f (X s ω) * b s ω +
        (1 / 2) * deriv (deriv f) (X s ω) * ∑ j : ι, (σ j s ω) ^ 2) ∂nnvolume := by
  have hdf_cont : Continuous (deriv f) := hf.continuous_deriv (by norm_num)
  have hddf_cont : Continuous (deriv (deriv f)) :=
    (show ContDiff ℝ 1 (deriv f) from (hf : ContDiff ℝ ((1 : ℕ) + 1) f).deriv').continuous_deriv
      le_rfl
  have hd_int : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ deriv f (X s ω) * b s ω +
      (1 / 2) * deriv (deriv f) (X s ω) * ∑ j : ι, (σ j s ω) ^ 2) (Iic T) nnvolume := by
    filter_upwards [hX_cont, hb, ae_all_iff.mpr fun j ↦ (hσ j).ae_integrableOn_sq]
      with ω hcX hbω hσsq
    have h := integrableOn_ito_multi_drift (hdf_cont.comp hcX).continuousOn
      (hddf_cont.comp hcX).continuousOn hbω fun j ↦ hσsq j T
    exact h.1.add h.2
  have hfix (t : ℝ≥0) (ht : t ≤ T) := ito_formula_contDiff_multi_fixed_time hB hc hf t hX_ad
    hX_cont hσ (hb.mono fun _ h ↦ h.mono_set (Iic_subset_Iic.mpr ht))
    (hX.mono fun _ h s hs ↦ h s (hs.trans ht))
  exact ae_forall_Iic_of_rat_and_T
    (hX_cont.mono fun _ h ↦ ((hf.continuous.comp h).sub continuous_const).continuousOn)
    (ae_continuousOn_ito_rhs (hB.ae_continuous_multiLocalItoIntegral hc
      fun j ↦ locallyBrownianIntegrable_deriv_comp_mul hf hX_ad hX_cont (hσ j)) hd_int)
    (hfix T le_rfl) (hfix 0 zero_le) fun q hq ↦ hfix ⟨q, hq.1⟩ (NNReal.coe_le_coe.mp hq.2)

/-- Strongly predictable specialization of `ito_formula_contDiff_multi` where `deriv f (X s ω')`
appears directly inside `multiLocalItoIntegral`. -/
theorem ito_formula_contDiff_multi_predictable
    (hB : IsFilteredIndepPreBrownian ℱ B P) (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {T : ℝ≥0} {X b : ℝ≥0 → Ω → ℝ} {σ : ι → ℝ≥0 → Ω → ℝ}
    (hX_pred : IsStronglyPredictable ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hσ : ∀ j, LocallyBrownianIntegrable ℱ P (σ j))
    (hb : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ b s ω) (Iic T) nnvolume)
    (hX : ∀ᵐ ω ∂P, ∀ t ≤ T,
      X t ω = X 0 ω + multiLocalItoIntegral hB σ t ω + ∫ s in Iic t, b s ω ∂nnvolume) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, f (X t ω) - f (X 0 ω) =
      multiLocalItoIntegral hB (fun j s ω' ↦ deriv f (X s ω') * σ j s ω') t ω +
      ∫ s in Iic t, (deriv f (X s ω) * b s ω +
        (1 / 2) * deriv (deriv f) (X s ω) * ∑ j : ι, (σ j s ω) ^ 2) ∂nnvolume := by
  have hX_ad : Adapted ℱ X := fun t ↦ (hX_pred.stronglyAdapted t).measurable
  have hdf_pred : IsStronglyPredictable ℱ (fun s ω ↦ deriv f (X s ω)) := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact (hf.continuous_deriv (by norm_num)).stronglyMeasurable.comp_measurable hX_pred.measurable
  have heq := multiLocalItoIntegral_congr_indist hB hc
    (fun j ↦ locallyBrownianIntegrable_deriv_comp_mul hf hX_ad hX_cont (hσ j))
    (fun j ↦ isStronglyPredictable_mul hdf_pred (hσ j).isStronglyPredictable)
    fun _ ↦ hX_cont.mono fun _ hcω s ↦ by rw [predictableLeftSample_eq_of_continuous hcω s]
  filter_upwards [hB.ito_formula_contDiff_multi hc hf hX_ad hX_cont hσ hb hX, heq]
    with ω hito hI t ht; rw [← hI t]; exact hito t ht

/-- Global all-time multi-channel 1D `C²` Itô formula (`∀ᵐ ω ∂P, ∀ t : ℝ≥0, ...`). -/
theorem ito_formula_contDiff_multi_all_time
    (hB : IsFilteredIndepPreBrownian ℱ B P) (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {X b : ℝ≥0 → Ω → ℝ} {σ : ι → ℝ≥0 → Ω → ℝ}
    (hX_ad : Adapted ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hσ : ∀ j, LocallyBrownianIntegrable ℱ P (σ j))
    (hb : ∀ T : ℝ≥0, ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ b s ω) (Iic T) nnvolume)
    (hX : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      X t ω = X 0 ω + multiLocalItoIntegral hB σ t ω + ∫ s in Iic t, b s ω ∂nnvolume) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, f (X t ω) - f (X 0 ω) =
      multiLocalItoIntegral hB
        (fun j s ω' ↦ deriv f (predictableLeftSample X s ω') * σ j s ω') t ω +
      ∫ s in Iic t, (deriv f (X s ω) * b s ω +
        (1 / 2) * deriv (deriv f) (X s ω) * ∑ j : ι, (σ j s ω) ^ 2) ∂nnvolume := by
  filter_upwards [ae_all_iff.mpr fun N : ℕ ↦ hB.ito_formula_contDiff_multi hc hf hX_ad hX_cont hσ
    (hb (N : ℝ≥0)) (hX.mono fun _ h t _ ↦ h t)] with ω hN t
  obtain ⟨N, hle⟩ := exists_nat_ge (t : ℝ); exact hN N t (NNReal.coe_le_coe.mp hle)

/-- Global all-time strongly predictable multi-channel 1D `C²` Itô formula. -/
theorem ito_formula_contDiff_multi_all_time_predictable
    (hB : IsFilteredIndepPreBrownian ℱ B P) (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {X b : ℝ≥0 → Ω → ℝ} {σ : ι → ℝ≥0 → Ω → ℝ}
    (hX_pred : IsStronglyPredictable ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hσ : ∀ j, LocallyBrownianIntegrable ℱ P (σ j))
    (hb : ∀ T : ℝ≥0, ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ b s ω) (Iic T) nnvolume)
    (hX : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      X t ω = X 0 ω + multiLocalItoIntegral hB σ t ω + ∫ s in Iic t, b s ω ∂nnvolume) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, f (X t ω) - f (X 0 ω) =
      multiLocalItoIntegral hB (fun j s ω' ↦ deriv f (X s ω') * σ j s ω') t ω +
      ∫ s in Iic t, (deriv f (X s ω) * b s ω +
        (1 / 2) * deriv (deriv f) (X s ω) * ∑ j : ι, (σ j s ω) ^ 2) ∂nnvolume := by
  filter_upwards [ae_all_iff.mpr fun N : ℕ ↦
    hB.ito_formula_contDiff_multi_predictable hc hf hX_pred hX_cont hσ
      (hb (N : ℝ≥0)) (hX.mono fun _ h t _ ↦ h t)] with ω hN t
  obtain ⟨N, hle⟩ := exists_nat_ge (t : ℝ); exact hN N t (NNReal.coe_le_coe.mp hle)

/-! ### Section 2: Open-domain multi-channel `C²(U)`, stopped, `log`, and `rpow` Itô formulas -/

/-- **Open-domain multi-channel 1D `C²` Itô formula (`ContDiffOn ℝ 2 f U`, `IsOpen U`)** on a raw
filtration `ℱ`, simultaneous for all `t ≤ T`. -/
theorem ito_formula_contDiffOn_multi
    (hB : IsFilteredIndepPreBrownian ℱ B P) (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    {U : Set ℝ} (hU : IsOpen U) {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f U) {T : ℝ≥0}
    {X b : ℝ≥0 → Ω → ℝ} {σ : ι → ℝ≥0 → Ω → ℝ}
    (hX_ad : Adapted ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hX_mem : ∀ᵐ ω ∂P, ∀ t ≤ T, X t ω ∈ U) (hσ : ∀ j, LocallyBrownianIntegrable ℱ P (σ j))
    (hb : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ b s ω) (Iic T) nnvolume)
    (hX : ∀ᵐ ω ∂P, ∀ t ≤ T,
      X t ω = X 0 ω + multiLocalItoIntegral hB σ t ω + ∫ s in Iic t, b s ω ∂nnvolume) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, f (X t ω) - f (X 0 ω) =
      multiLocalItoIntegral hB (fun j s ω' ↦ (Iic T).indicator (fun _ ↦
        U.indicator (deriv f) (predictableLeftSample X s ω') * σ j s ω') s) t ω +
      ∫ s in Iic t, (deriv f (X s ω) * b s ω +
        (1 / 2) * deriv (deriv f) (X s ω) * ∑ j : ι, (σ j s ω) ^ 2) ∂nnvolume := by
  have hHf (j : ι) := locallyBrownianIntegrable_deriv_comp_mul_on hU hf hX_ad hX_cont hX_mem (hσ j)
  choose W_n g_n hWn_open hKn_sub hWn_sub hgn_c2 hgn_eq using fun n : ℕ ↦
    exists_contDiff_two_eq_on_open_nhds_of_isCompact hU
      (isCompact_closure_openExhaustion U n) (closure_openExhaustion_subset hU n) hf
  have hloc_eq (n : ℕ) (t : ℝ≥0) (ht : t ≤ T) : ∀ᵐ ω ∂P, (∀ s ≤ T, X s ω ∈ W_n n) →
      multiLocalItoIntegral hB (fun j s ω' ↦ (Iic T).indicator (fun _ ↦
        U.indicator (deriv f) (predictableLeftSample X s ω') * σ j s ω') s) t ω =
      multiLocalItoIntegral hB
        (fun j s ω' ↦ deriv (g_n n) (predictableLeftSample X s ω') * σ j s ω') t ω := by
    filter_upwards [hX_cont, multiLocalItoIntegral_eq_of_ae_eq_on_Ioc hB hc hHf
      (fun j ↦ locallyBrownianIntegrable_deriv_comp_mul (hgn_c2 n) hX_ad hX_cont (hσ j)) t]
      with ω hcX heq hmemW
    refine heq fun j s hs ↦ ?_
    have hsT : s ∈ Iic T := hs.2.trans ht
    have hdg : deriv (g_n n) (X s ω) = deriv f (X s ω) := Filter.EventuallyEq.deriv_eq
      (Filter.eventually_of_mem ((hWn_open n).mem_nhds (hmemW s hsT)) fun y hy ↦ hgn_eq n y hy)
    simp only [predictableLeftSample_eq_of_continuous hcX s, indicator_of_mem hsT,
      indicator_of_mem (hWn_sub n (hmemW s hsT)), hdg]
  have hd_int : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ deriv f (X s ω) * b s ω +
      (1 / 2) * deriv (deriv f) (X s ω) * ∑ j : ι, (σ j s ω) ^ 2) (Iic T) nnvolume := by
    have hdf1 : ContDiffOn ℝ 1 (deriv f) U := hf.deriv_of_isOpen (m := 1) hU le_rfl
    have hddf0 : ContDiffOn ℝ 0 (deriv (deriv f)) U := hdf1.deriv_of_isOpen (m := 0) hU le_rfl
    filter_upwards [hX_cont, hX_mem, hb, ae_all_iff.mpr fun j ↦ (hσ j).ae_integrableOn_sq]
      with ω hcX hmem hbω hσsq
    have h := integrableOn_ito_multi_drift
      (hdf1.continuousOn.comp hcX.continuousOn fun s (hs : s ∈ Icc 0 T) ↦ hmem s hs.2)
      (hddf0.continuousOn.comp hcX.continuousOn fun s (hs : s ∈ Icc 0 T) ↦ hmem s hs.2)
      hbω fun j ↦ hσsq j T
    exact h.1.add h.2
  have hpoint (t : ℝ≥0) (ht : t ≤ T) : (fun ω ↦ f (X t ω) - f (X 0 ω)) =ᵐ[P] fun ω ↦
      multiLocalItoIntegral hB (fun j s ω' ↦ (Iic T).indicator (fun _ ↦
        U.indicator (deriv f) (predictableLeftSample X s ω') * σ j s ω') s) t ω +
      ∫ s in Iic t, (deriv f (X s ω) * b s ω +
        (1 / 2) * deriv (deriv f) (X s ω) * ∑ j : ι, (σ j s ω) ^ 2) ∂nnvolume := by
    filter_upwards [hX_cont, hX_mem, ae_all_iff.mpr fun n ↦
        hB.ito_formula_contDiff_multi hc (hgn_c2 n) hX_ad hX_cont hσ hb hX,
      ae_all_iff.mpr fun n ↦ hloc_eq n t ht] with ω hcX hmem hgn_ito hlocω
    obtain ⟨F, hF⟩ := ((isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).image_of_continuousOn
      hcX.continuousOn).elim_finite_subcover (openExhaustion U) (isOpen_openExhaustion U)
      fun _ ⟨s, hs, hxs⟩ ↦ Set.mem_iUnion.mpr (hxs ▸ mem_openExhaustion_eventually hU (hmem s hs.2))
    let n := F.sup id
    have hmemW (s : ℝ≥0) (hs : s ≤ T) : X s ω ∈ W_n n := by
      obtain ⟨k, hkF, hxk⟩ := Set.mem_iUnion₂.mp (hF ⟨s, ⟨zero_le, hs⟩, rfl⟩)
      exact hKn_sub n (subset_closure (monotone_openExhaustion U (Finset.le_sup (f := id) hkF) hxk))
    have h1 := hgn_ito n t ht
    rw [hgn_eq n _ (hmemW t ht), hgn_eq n _ (hmemW 0 zero_le), ← hlocω n hmemW] at h1
    refine h1.trans (congrArg _ (setIntegral_congr_fun measurableSet_Iic fun s hs ↦ ?_))
    have hdg_ev : deriv (g_n n) =ᶠ[𝓝 (X s ω)] deriv f := Filter.EventuallyEq.deriv
      (Filter.eventually_of_mem ((hWn_open n).mem_nhds (hmemW s (hs.trans ht)))
        fun y hy ↦ hgn_eq n y hy)
    rw [hdg_ev.self_of_nhds, hdg_ev.deriv_eq]
  exact ae_forall_Iic_of_rat_and_T
    ((hX_cont.and hX_mem).mono fun _ ⟨hcX, hmem⟩ ↦ (hf.continuousOn.comp hcX.continuousOn
      fun s (hs : s ∈ Icc 0 T) ↦ hmem s hs.2).sub continuousOn_const)
    (ae_continuousOn_ito_rhs (hB.ae_continuous_multiLocalItoIntegral hc hHf) hd_int)
    (hpoint T le_rfl) (hpoint 0 zero_le) fun q hq ↦ hpoint ⟨q, hq.1⟩ (NNReal.coe_le_coe.mp hq.2)

/-- Strongly predictable specialization of `ito_formula_contDiffOn_multi` where `X` appears
directly inside `multiLocalItoIntegral`. -/
theorem ito_formula_contDiffOn_multi_predictable
    (hB : IsFilteredIndepPreBrownian ℱ B P) (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    {U : Set ℝ} (hU : IsOpen U) {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f U) {T : ℝ≥0}
    {X b : ℝ≥0 → Ω → ℝ} {σ : ι → ℝ≥0 → Ω → ℝ}
    (hX_pred : IsStronglyPredictable ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hX_mem : ∀ᵐ ω ∂P, ∀ t ≤ T, X t ω ∈ U) (hσ : ∀ j, LocallyBrownianIntegrable ℱ P (σ j))
    (hb : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ b s ω) (Iic T) nnvolume)
    (hX : ∀ᵐ ω ∂P, ∀ t ≤ T,
      X t ω = X 0 ω + multiLocalItoIntegral hB σ t ω + ∫ s in Iic t, b s ω ∂nnvolume) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, f (X t ω) - f (X 0 ω) =
      multiLocalItoIntegral hB (fun j s ω' ↦ (Iic T).indicator (fun _ ↦
        U.indicator (deriv f) (X s ω') * σ j s ω') s) t ω +
      ∫ s in Iic t, (deriv f (X s ω) * b s ω +
        (1 / 2) * deriv (deriv f) (X s ω) * ∑ j : ι, (σ j s ω) ^ 2) ∂nnvolume := by
  have hX_ad : Adapted ℱ X := fun t ↦ (hX_pred.stronglyAdapted t).measurable
  have heq := multiLocalItoIntegral_congr_indist hB hc
    (fun j ↦ locallyBrownianIntegrable_deriv_comp_mul_on hU hf hX_ad hX_cont hX_mem (hσ j))
    (fun j ↦ isStronglyPredictable_Iic_indicator
      (isStronglyPredictable_indicator_deriv_mul hU hX_pred (hσ j).isStronglyPredictable) T)
    fun _ ↦ hX_cont.mono fun _ hcω s ↦ by rw [predictableLeftSample_eq_of_continuous hcω s]
  filter_upwards [hB.ito_formula_contDiffOn_multi hc hU hf hX_ad hX_cont hX_mem hσ hb hX, heq]
    with ω hito hI t ht; rw [← hI t]; exact hito t ht

/-- Open-domain multi-channel 1D `C²` Itô formula without indicator wrappers whenever the direct
integrands `deriv f (X s ω) * σ j s ω` are already `LocallyBrownianIntegrable ℱ P`. -/
theorem ito_formula_contDiffOn_multi_of_locInt
    (hB : IsFilteredIndepPreBrownian ℱ B P) (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    {U : Set ℝ} (hU : IsOpen U) {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f U) {T : ℝ≥0}
    {X b : ℝ≥0 → Ω → ℝ} {σ : ι → ℝ≥0 → Ω → ℝ}
    (hX_pred : IsStronglyPredictable ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hX_mem : ∀ᵐ ω ∂P, ∀ t ≤ T, X t ω ∈ U) (hσ : ∀ j, LocallyBrownianIntegrable ℱ P (σ j))
    (hG : ∀ j, LocallyBrownianIntegrable ℱ P (fun s ω ↦ deriv f (X s ω) * σ j s ω))
    (hb : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ b s ω) (Iic T) nnvolume)
    (hX : ∀ᵐ ω ∂P, ∀ t ≤ T,
      X t ω = X 0 ω + multiLocalItoIntegral hB σ t ω + ∫ s in Iic t, b s ω ∂nnvolume) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, f (X t ω) - f (X 0 ω) =
      multiLocalItoIntegral hB (fun j s ω' ↦ deriv f (X s ω') * σ j s ω') t ω +
      ∫ s in Iic t, (deriv f (X s ω) * b s ω +
        (1 / 2) * deriv (deriv f) (X s ω) * ∑ j : ι, (σ j s ω) ^ 2) ∂nnvolume := by
  have hX_ad : Adapted ℱ X := fun t ↦ (hX_pred.stronglyAdapted t).measurable
  have hHf (j : ι) : LocallyBrownianIntegrable ℱ P (fun s ω ↦ (Iic T).indicator
      (fun _ ↦ U.indicator (deriv f) (X s ω) * σ j s ω) s) :=
    ⟨isStronglyPredictable_Iic_indicator
      (isStronglyPredictable_indicator_deriv_mul hU hX_pred (hσ j).isStronglyPredictable) T,
      (hX_cont.and (locallyBrownianIntegrable_deriv_comp_mul_on hU hf hX_ad hX_cont hX_mem
        (hσ j)).ae_memLp).mono fun _ ⟨hcX, hlp⟩ S ↦
          (hlp S).ae_eq (.of_forall fun s ↦ by rw [predictableLeftSample_eq_of_continuous hcX s])⟩
  have hpoint (t : ℝ≥0) (ht : t ≤ T) :
      multiLocalItoIntegral hB (fun j s ω' ↦ (Iic T).indicator (fun _ ↦
        U.indicator (deriv f) (X s ω') * σ j s ω') s) t =ᵐ[P]
      multiLocalItoIntegral hB (fun j s ω' ↦ deriv f (X s ω') * σ j s ω') t := by
    filter_upwards [hX_mem, multiLocalItoIntegral_eq_of_ae_eq_on_Ioc hB hc hHf hG t]
      with ω hmem heq; exact heq fun j s hs ↦ by
        simp only [indicator_of_mem (show s ∈ Iic T from hs.2.trans ht),
          indicator_of_mem (hmem s (hs.2.trans ht))]
  have hI_eq := ae_forall_Iic_of_rat_and_T
    ((hB.ae_continuous_multiLocalItoIntegral hc hHf).mono fun _ h ↦ h.continuousOn)
    ((hB.ae_continuous_multiLocalItoIntegral hc hG).mono fun _ h ↦ h.continuousOn)
    (hpoint T le_rfl) (hpoint 0 zero_le) fun q hq ↦ hpoint ⟨q, hq.1⟩ (NNReal.coe_le_coe.mp hq.2)
  filter_upwards [hB.ito_formula_contDiffOn_multi_predictable hc hU hf hX_pred hX_cont hX_mem hσ hb
    hX, hI_eq] with ω hito heq t ht; rw [← heq t ht]; exact hito t ht

/-- **Stopped open-domain multi-channel 1D `C²` Itô formula**: if `τ` is an `ℱ`-stopping time
such that `X s ω ∈ U` for all `s ≤ T` with `(s : WithTop ℝ≥0) ≤ τ ω`, then `f (stoppedProcess X τ)`
satisfies the stopped multi-channel `C²` Itô formula simultaneously for all `t ≤ T`. -/
theorem ito_formula_contDiffOn_multi_stopped
    (hB : IsFilteredIndepPreBrownian ℱ B P) (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    {U : Set ℝ} (hU : IsOpen U) {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f U) {T : ℝ≥0}
    {X b : ℝ≥0 → Ω → ℝ} {σ : ι → ℝ≥0 → Ω → ℝ}
    (hX_pred : IsStronglyPredictable ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ)
    (hX_mem : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, (s : WithTop ℝ≥0) ≤ τ ω → s ≤ T → X s ω ∈ U)
    (hσ : ∀ j, LocallyBrownianIntegrable ℱ P (σ j))
    (hb : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ b s ω) (Iic T) nnvolume)
    (hX : ∀ᵐ ω ∂P, ∀ t ≤ T,
      X t ω = X 0 ω + multiLocalItoIntegral hB σ t ω + ∫ s in Iic t, b s ω ∂nnvolume) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, f (stoppedProcess X τ t ω) - f (X 0 ω) =
      multiLocalItoIntegral hB (fun j s ω' ↦ (Iic T).indicator (fun _ ↦
        if (s : WithTop ℝ≥0) ≤ τ ω' then U.indicator (deriv f) (X s ω') * σ j s ω' else 0) s) t ω +
      ∫ s in Iic t, (if (s : WithTop ℝ≥0) ≤ τ ω then deriv f (X s ω) * b s ω +
        (1 / 2) * deriv (deriv f) (X s ω) * ∑ j : ι, (σ j s ω) ^ 2 else 0) ∂nnvolume := by
  classical
  let Y := stoppedProcess X τ
  let στ (j : ι) (s : ℝ≥0) (ω : Ω) : ℝ := if (s : WithTop ℝ≥0) ≤ τ ω then σ j s ω else 0
  let bτ (s : ℝ≥0) (ω : Ω) : ℝ := if (s : WithTop ℝ≥0) ≤ τ ω then b s ω else 0
  have hY_ad : Adapted ℱ Y := fun t ↦
    ((hX_pred.isStronglyProgressive.stoppedProcess hτ).stronglyAdapted t).measurable
  have hY_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ Y t ω) :=
    hX_cont.mono fun _ hcω ↦ continuous_stoppedProcess hcω τ
  have hY_mem : ∀ᵐ ω ∂P, ∀ t ≤ T, Y t ω ∈ U := hX_mem.mono fun ω hmem t ht ↦
    hmem _ (coe_untopA_min_coe.trans_le (min_le_right _ _))
      ((WithTop.coe_le_coe.mp (coe_untopA_min_coe.trans_le (min_le_left _ _))).trans ht)
  have hστ (j : ι) : LocallyBrownianIntegrable ℱ P (στ j) := (hσ j).ite_le hτ
  have hbτ_coe (ω : Ω) {c : ℝ≥0} (hτw : τ ω = (c : WithTop ℝ≥0)) :
      (fun s ↦ bτ s ω) = (Iic c).indicator (fun s ↦ b s ω) := by
    ext s; by_cases hs : s ≤ c
    · simp only [bτ, hτw, indicator_of_mem (show s ∈ Iic c from hs),
        ite_eq_left (WithTop.coe_le_coe.mpr hs)]
    · simp only [bτ, hτw, indicator_of_notMem (show s ∉ Iic c from hs),
        ite_eq_right (mt WithTop.coe_le_coe.mp hs)]
  have hbτ : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ bτ s ω) (Iic T) nnvolume := hb.mono fun ω hbω ↦ by
    cases hτw : τ ω with
    | top =>
      exact hbω.congr_fun (fun _ _ ↦ by simp only [bτ, hτw, le_top, ↓reduceIte]) measurableSet_Iic
    | coe u => rw [hbτ_coe ω hτw]; exact hbω.indicator measurableSet_Iic
  have hY_eq : ∀ᵐ ω ∂P, ∀ t ≤ T,
      Y t ω = Y 0 ω + multiLocalItoIntegral hB στ t ω + ∫ s in Iic t, bτ s ω ∂nnvolume := by
    filter_upwards [hX, hb, hB.stoppedProcess_multiLocalItoIntegral_indist hc hσ hτ]
      with ω hXω _ hstop t ht
    let u := (min (t : WithTop ℝ≥0) (τ ω)).untopA
    have hu_coe : (u : WithTop ℝ≥0) = min (t : WithTop ℝ≥0) (τ ω) := coe_untopA_min_coe
    have hb_eq : ∫ s in Iic u, b s ω ∂nnvolume = ∫ s in Iic t, bτ s ω ∂nnvolume := by
      cases hτw : τ ω with
      | top =>
        rw [show u = t from WithTop.coe_injective (by rw [hu_coe, hτw]; exact min_eq_left le_top)]
        exact setIntegral_congr_fun measurableSet_Iic fun _ _ ↦ by
          simp only [bτ, hτw, le_top, ↓reduceIte]
      | coe c =>
        rw [hbτ_coe ω hτw, setIntegral_indicator measurableSet_Iic, Set.inter_comm,
          Set.Iic_inter_Iic, show u = min c t from WithTop.coe_injective (by
            rw [hu_coe, hτw, min_comm, WithTop.coe_min])]
    have hXu := hXω u ((WithTop.coe_le_coe.mp (hu_coe.trans_le (min_le_left _ _))).trans ht)
    change X u ω = _; rw [hXu, show X 0 ω = Y 0 ω by simp [Y, stoppedProcess], ← hstop t, hb_eq]
    rfl
  have hI_eq := multiLocalItoIntegral_congr_indist hB hc
    (fun j ↦ locallyBrownianIntegrable_deriv_comp_mul_on hU hf hY_ad hY_cont hY_mem (hστ j))
    (fun j ↦ isStronglyPredictable_Iic_indicator (IsStronglyPredictable.ite_le
      (isStronglyPredictable_indicator_deriv_mul (f := f) hU hX_pred
        (hσ j).isStronglyPredictable) hτ) T)
    fun _ ↦ hY_cont.mono fun ω hcY s ↦ by
      by_cases hsT : s ≤ T
      · simp only [indicator_of_mem (show s ∈ Iic T from hsT),
          predictableLeftSample_eq_of_continuous hcY s, στ]
        by_cases hsτ : (s : WithTop ℝ≥0) ≤ τ ω
        · simp only [hsτ, ↓reduceIte, Y, stoppedProcess_eq_of_le hsτ]
        · simp only [hsτ, ↓reduceIte, mul_zero]
      · simp [indicator_of_notMem (show s ∉ Iic T from hsT)]
  filter_upwards [hB.ito_formula_contDiffOn_multi hc hU hf hY_ad hY_cont hY_mem hστ hbτ hY_eq,
    hI_eq] with ω hito heq t ht
  have h1 := hito t ht; rw [show Y 0 ω = X 0 ω by simp [Y, stoppedProcess], heq t] at h1
  refine h1.trans (congrArg _ (setIntegral_congr_fun measurableSet_Iic fun s _ ↦ ?_))
  dsimp only [bτ, στ]; split_ifs with h
  · simp [Y, stoppedProcess_eq_of_le h]
  · simp

/-- **Multi-channel `Real.log` Itô formula** on `U = Set.Ioi 0`: for a positive continuous
strongly predictable multi-channel Brownian semimartingale on `[0, T]`,
`log (X t) - log (X 0) = ∑_j ∫ (X_s)⁻¹ σ_j dB_j + ∫ (b_s / X_s - (1/2) (∑ σ_j^2) / X_s^2) ds`. -/
theorem ito_formula_log_multi
    (hB : IsFilteredIndepPreBrownian ℱ B P) (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    {T : ℝ≥0} {X b : ℝ≥0 → Ω → ℝ} {σ : ι → ℝ≥0 → Ω → ℝ}
    (hX_pred : IsStronglyPredictable ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hX_pos : ∀ᵐ ω ∂P, ∀ t ≤ T, 0 < X t ω) (hσ : ∀ j, LocallyBrownianIntegrable ℱ P (σ j))
    (hb : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ b s ω) (Iic T) nnvolume)
    (hX : ∀ᵐ ω ∂P, ∀ t ≤ T,
      X t ω = X 0 ω + multiLocalItoIntegral hB σ t ω + ∫ s in Iic t, b s ω ∂nnvolume) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, Real.log (X t ω) - Real.log (X 0 ω) =
      multiLocalItoIntegral hB (fun j s ω' ↦ (Iic T).indicator (fun _ ↦
        (Ioi (0 : ℝ)).indicator (fun x ↦ x⁻¹) (X s ω') * σ j s ω') s) t ω +
      ∫ s in Iic t, (b s ω / X s ω -
        (1 / 2) * (∑ j : ι, (σ j s ω) ^ 2) / (X s ω) ^ 2) ∂nnvolume := by
  have hd_eq : (Ioi (0 : ℝ)).indicator (deriv Real.log) = (Ioi (0 : ℝ)).indicator (fun x ↦ x⁻¹) :=
    Set.indicator_congr fun x _ ↦ Real.deriv_log x
  filter_upwards [hB.ito_formula_contDiffOn_multi_predictable hc isOpen_Ioi
    (Real.contDiffOn_log.mono fun _ hx ↦ ne_of_gt hx) hX_pred hX_cont hX_pos hσ hb hX, hX_pos]
    with ω hito hpos t ht
  have h1 := hito t ht; simp_rw [hd_eq] at h1
  refine h1.trans (congrArg _ (setIntegral_congr_fun measurableSet_Iic fun s hs ↦ ?_))
  have hdd : deriv (deriv Real.log) (X s ω) = -((X s ω) ^ 2)⁻¹ := by
    rw [show deriv Real.log = fun x : ℝ ↦ x⁻¹ from funext Real.deriv_log]
    exact (hasDerivAt_inv (hpos s (hs.trans ht)).ne').deriv
  rw [Real.deriv_log, hdd]; ring

/-- **Multi-channel real-power `x ^ r` Itô formula** on `U = Set.Ioi 0` (covering `x ^ (-p)`):
for any `r : ℝ` and positive continuous strongly predictable multi-channel semimartingale on
`[0, T]`. -/
theorem ito_formula_rpow_multi
    (hB : IsFilteredIndepPreBrownian ℱ B P) (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    (r : ℝ) {T : ℝ≥0} {X b : ℝ≥0 → Ω → ℝ} {σ : ι → ℝ≥0 → Ω → ℝ}
    (hX_pred : IsStronglyPredictable ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hX_pos : ∀ᵐ ω ∂P, ∀ t ≤ T, 0 < X t ω) (hσ : ∀ j, LocallyBrownianIntegrable ℱ P (σ j))
    (hb : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ b s ω) (Iic T) nnvolume)
    (hX : ∀ᵐ ω ∂P, ∀ t ≤ T,
      X t ω = X 0 ω + multiLocalItoIntegral hB σ t ω + ∫ s in Iic t, b s ω ∂nnvolume) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, X t ω ^ r - X 0 ω ^ r =
      multiLocalItoIntegral hB (fun j s ω' ↦ (Iic T).indicator (fun _ ↦
        (Ioi (0 : ℝ)).indicator (fun x ↦ r * x ^ (r - 1)) (X s ω') * σ j s ω') s) t ω +
      ∫ s in Iic t, (r * X s ω ^ (r - 1) * b s ω +
        (1 / 2) * (r * (r - 1) * X s ω ^ (r - 2)) * ∑ j : ι, (σ j s ω) ^ 2) ∂nnvolume := by
  have hd_on (x : ℝ) (hx : x ∈ Ioi (0 : ℝ)) : deriv (fun y : ℝ ↦ y ^ r) x = r * x ^ (r - 1) :=
    (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hx))).deriv
  have hd_eq : (Ioi (0 : ℝ)).indicator (deriv (fun y : ℝ ↦ y ^ r)) =
      (Ioi (0 : ℝ)).indicator (fun x ↦ r * x ^ (r - 1)) := Set.indicator_congr hd_on
  filter_upwards [hB.ito_formula_contDiffOn_multi_predictable hc isOpen_Ioi (f := fun y : ℝ ↦ y ^ r)
    (fun _ hx ↦ (Real.contDiffAt_rpow_const (Or.inl (ne_of_gt hx))).contDiffWithinAt)
    hX_pred hX_cont hX_pos hσ hb hX, hX_pos] with ω hito hpos t ht
  have h1 := hito t ht; simp_rw [hd_eq] at h1
  refine h1.trans (congrArg _ (setIntegral_congr_fun measurableSet_Iic fun s hs ↦ ?_))
  have hxpos : 0 < X s ω := hpos s (hs.trans ht)
  have hdd : deriv (deriv (fun y : ℝ ↦ y ^ r)) (X s ω) = r * (r - 1) * X s ω ^ (r - 2) := by
    rw [Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hxpos) hd_on),
      ((Real.hasDerivAt_rpow_const (p := r - 1) (Or.inl hxpos.ne')).const_mul r).deriv,
      show r - 1 - 1 = r - 2 by ring]; ring
  rw [hd_on _ hxpos, hdd]

/-! ### Section 3: Multi-channel continuous-time $L^p$ BDG inequalities (`p > 0`) -/

variable {H : ι → ℝ≥0 → Ω → ℝ}

private lemma exists_everywhere_indepMultiIto_quadVar_aug
    (hB : IsFilteredIndepPreBrownian ℱ B P) (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    (hH : ∀ j, BrownianIntegrable ℱ P (H j)) :
    let 𝒢 := ℱ.ambientNullAugmentation P
    ∃ (Mc Ac : ℝ≥0 → Ω → ℝ),
      Martingale Mc 𝒢 P ∧ (∀ ω, Continuous (fun t ↦ Mc t ω)) ∧ (∀ ω, Mc 0 ω = 0) ∧
      StronglyAdapted 𝒢 Ac ∧ (∀ ω, Continuous (fun t ↦ Ac t ω)) ∧
      (∀ ω, Monotone (fun t ↦ Ac t ω)) ∧ (∀ ω, Ac 0 ω = 0) ∧
      Martingale (fun t ω ↦ Mc t ω ^ 2 - Ac t ω) 𝒢 P ∧
      Mc ≡ᵐ[P] indepMultiIto hB H ∧ Ac ≡ᵐ[P] multiItoQuadVar H := by
  classical
  have := hB.isProbabilityMeasure
  let 𝒢 := ℱ.ambientNullAugmentation P; let hB' := hB.ambientNullAugmentation
  have hH' (j : ι) :=
    brownianIntegrable_mono ((Filtration.ambientNullAugmentation P).le_closure ℱ) (hH j)
  let M' := indepMultiIto hB' H; let A := multiItoQuadVar H
  have hM'_ind : M' ≡ᵐ[P] indepMultiIto hB H :=
    (ae_all_iff.mpr fun j ↦ (hB.coord_isFilteredPreBrownianReal j)
      |>.itoIntegral_ambientNullAugmentation_indist (hc j) (hH j)).mono fun _ hω t ↦ by
        simp only [M', indepMultiIto_apply]; exact Finset.sum_congr rfl fun j _ ↦ hω j t
  have hgood : ∀ᵐ ω ∂P, Continuous (fun t ↦ M' t ω) ∧ M' 0 ω = 0 ∧
      Continuous (fun t ↦ A t ω) ∧ Monotone (fun t ↦ A t ω) := by
    filter_upwards [hB'.ae_continuous_indepMultiIto hc hH',
      hB'.indepMultiIto_zero_time_ae_eq hc hH',
      ae_continuous_multiItoQuadVar fun j ↦ (hH' j).locallyBrownianIntegrable,
      ae_monotone_multiItoQuadVar fun j ↦ (hH' j).locallyBrownianIntegrable]
      with _ h1 h2 h3 h4; exact ⟨h1, h2, h3, h4⟩
  obtain ⟨N, hN_sub, hN_meas, hN_null⟩ := exists_measurable_superset_of_null hgood
  have hN_ae : ∀ᵐ ω ∂P, ω ∈ Nᶜ := compl_mem_ae_iff.mpr hN_null
  have hN_good {ω : Ω} (hω : ω ∈ Nᶜ) := not_not.mp fun hc' ↦ hω (hN_sub hc')
  have hN_m (t : ℝ≥0) : MeasurableSet[𝒢 t] Nᶜ :=
    (ℱ.measurableSet_ambientNullAugmentation_of_null P t hN_meas hN_null).compl
  let Mc (t : ℝ≥0) (ω : Ω) : ℝ := Nᶜ.indicator (M' t) ω
  let Ac (t : ℝ≥0) (ω : Ω) : ℝ := Nᶜ.indicator (A t) ω
  have hMc_sa : StronglyAdapted 𝒢 Mc := fun t ↦
    ((hB'.martingale_indepMultiIto hc hH').stronglyAdapted t).indicator (hN_m t)
  have hAc_sa : StronglyAdapted 𝒢 Ac := fun t ↦ ((isStronglyPredictable_multiItoQuadVar fun j ↦
    (hH' j).isStronglyPredictable).stronglyAdapted t).indicator (hN_m t)
  have hMc_ae (t : ℝ≥0) : M' t =ᵐ[P] Mc t := hN_ae.mono fun _ hω ↦ (indicator_of_mem hω _).symm
  have hAc_ae (t : ℝ≥0) : A t =ᵐ[P] Ac t := hN_ae.mono fun _ hω ↦ (indicator_of_mem hω _).symm
  refine ⟨Mc, Ac, (hB'.martingale_indepMultiIto hc hH').congr hMc_sa hMc_ae,
    fun ω ↦ by by_cases hω : ω ∈ Nᶜ <;> simp only [Mc, hω, indicator_of_mem, indicator_of_notMem,
      not_false_eq_true]; exacts [(hN_good hω).1, continuous_const],
    fun ω ↦ by by_cases hω : ω ∈ Nᶜ <;> simp [Mc, hω, (hN_good · |>.2.1)], hAc_sa,
    fun ω ↦ by by_cases hω : ω ∈ Nᶜ <;> simp only [Ac, hω, indicator_of_mem, indicator_of_notMem,
      not_false_eq_true]; exacts [(hN_good hω).2.2.1, continuous_const],
    fun ω ↦ by by_cases hω : ω ∈ Nᶜ <;> simp only [Ac, hω, indicator_of_mem, indicator_of_notMem,
      not_false_eq_true]; exacts [(hN_good hω).2.2.2, monotone_const],
    fun ω ↦ by simp [Ac, A, Set.indicator_apply],
    (hB'.martingale_sq_indepMultiIto_sub_quadVar hc hH').congr
      (fun t ↦ ((hMc_sa t).pow 2).sub (hAc_sa t)) fun t ↦
        ((hMc_ae t).and (hAc_ae t)).mono fun _ ⟨h1, h2⟩ ↦ by
          dsimp only [M', A] at h1 h2 ⊢; rw [h1, h2],
    (hN_ae.and hM'_ind).mono fun _ ⟨hω, hM⟩ t ↦ (indicator_of_mem hω (M' t)).trans (hM t),
    hN_ae.mono fun _ hω t ↦ indicator_of_mem hω (A t)⟩

/-- **Multi-channel continuous-time $L^p$ BDG inequality (`lintegral` running-supremum form)**:
for any raw filtration `ℱ`, `p > 0`, and `BrownianIntegrable` family `H`. -/
theorem lintegral_enorm_sSup_rpow_indepMultiIto_le_bdg
    (hB : IsFilteredIndepPreBrownian ℱ B P) (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    (hH : ∀ j, BrownianIntegrable ℱ P (H j)) (T : ℝ≥0) {p : ℝ} (hp : 0 < p) :
    ∫⁻ ω, ‖sSup ((fun t ↦ |indepMultiIto hB H t ω|) '' Set.Icc 0 T)‖ₑ ^ p ∂P ≤
      ENNReal.ofReal (bdgConst p) * ∫⁻ ω, ENNReal.ofReal (multiItoQuadVar H T ω) ^ (p / 2) ∂P := by
  have := hB.isProbabilityMeasure
  obtain ⟨Mc, Ac, hM, hMc_cont, hMc0, hAc_sa, hAc_cont, hAc_mono, hAc0, hQV, hM_ind, hA_ind⟩ :=
    exists_everywhere_indepMultiIto_quadVar_aug hB hc hH
  rw [lintegral_congr_ae (hM_ind.mono fun ω hω ↦ show
        ‖sSup ((fun t ↦ |indepMultiIto hB H t ω|) '' Set.Icc 0 T)‖ₑ ^ p =
        ‖sSup ((fun t ↦ |Mc t ω|) '' Set.Icc 0 T)‖ₑ ^ p by simp only [hω]),
    ← lintegral_congr_ae ((hA_ind.ae_eq_eval T).mono fun ω hω ↦ show
        ENNReal.ofReal (Ac T ω) ^ (p / 2) = ENNReal.ofReal (multiItoQuadVar H T ω) ^ (p / 2) by
      rw [hω])]
  exact lintegral_enorm_sSup_rpow_le_of_martingale_quadVar hM hMc_cont hMc0 hAc_sa hAc_cont
    hAc_mono hAc0 hQV T hp

/-- **Multi-channel continuous-time $L^p$ BDG inequality (`lintegral` fixed-time form)**. -/
theorem lintegral_enorm_rpow_indepMultiIto_le_bdg
    (hB : IsFilteredIndepPreBrownian ℱ B P) (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    (hH : ∀ j, BrownianIntegrable ℱ P (H j)) (T : ℝ≥0) {p : ℝ} (hp : 0 < p) :
    ∫⁻ ω, ‖indepMultiIto hB H T ω‖ₑ ^ p ∂P ≤
      ENNReal.ofReal (bdgConst p) * ∫⁻ ω, ENNReal.ofReal (multiItoQuadVar H T ω) ^ (p / 2) ∂P := by
  refine (lintegral_mono_ae ((hB.ae_continuous_indepMultiIto hc hH).mono fun ω hcM ↦
    ENNReal.rpow_le_rpow ?_ hp.le)).trans
    (hB.lintegral_enorm_sSup_rpow_indepMultiIto_le_bdg hc hH T hp)
  have hle : |indepMultiIto hB H T ω| ≤
      sSup ((fun t ↦ |indepMultiIto hB H t ω|) '' Set.Icc 0 T) :=
    le_csSup (isCompact_Icc.image hcM.abs).bddAbove ⟨T, ⟨bot_le, le_rfl⟩, rfl⟩
  rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal ((abs_nonneg _).trans hle)]
  exact ENNReal.ofReal_le_ofReal hle

/-- **Multi-channel continuous-time $L^p$ BDG inequality for `[s, t]` increments (`lintegral`)**:
for `s ≤ t` and `p > 0`. -/
theorem lintegral_enorm_indepMultiIto_sub_rpow_le_bdg
    (hB : IsFilteredIndepPreBrownian ℱ B P) (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    (hH : ∀ j, BrownianIntegrable ℱ P (H j)) {s t : ℝ≥0} (hst : s ≤ t) {p : ℝ} (hp : 0 < p) :
    ∫⁻ ω, ‖indepMultiIto hB H t ω - indepMultiIto hB H s ω‖ₑ ^ p ∂P ≤
      ENNReal.ofReal (bdgConst p) * ∫⁻ ω, ENNReal.ofReal
        (∫ u in Set.Ioc s t, ∑ j : ι, (H j u ω) ^ 2 ∂nnvolume) ^ (p / 2) ∂P := by
  classical
  have := hB.isProbabilityMeasure
  let Hs (j : ι) (u : ℝ≥0) (ω : Ω) : ℝ :=
    if (u : WithTop ℝ≥0) ≤ (s : WithTop ℝ≥0) then H j u ω else 0
  let H' (j : ι) (u : ℝ≥0) (ω : Ω) : ℝ := H j u ω - Hs j u ω
  have hHs_bi (j : ι) : BrownianIntegrable ℱ P (Hs j) := (hH j).ite_le (isStoppingTime_const ℱ s)
  have hH'_bi (j : ι) : BrownianIntegrable ℱ P (H' j) := (hH j).sub (hHs_bi j)
  have hM_eq : (fun ω ↦ indepMultiIto hB H t ω - indepMultiIto hB H s ω) =ᵐ[P]
      indepMultiIto hB H' t := by
    filter_upwards [ae_all_iff.mpr fun j ↦ ((hB.coord_isFilteredPreBrownianReal j)
        |>.itoIntegral_sub_indist (hc j) (hH j) (hHs_bi j)).ae_eq_eval t,
      (hB.stoppedProcess_indepMultiIto_indist hc hH (isStoppingTime_const ℱ s)).ae_eq_eval t]
      with ω hsub hstop
    have hst_eq : indepMultiIto hB Hs t ω = indepMultiIto hB H s ω := by
      simpa only [stoppedProcess, ← WithTop.coe_min, min_eq_right hst, untopA_coe] using hstop.symm
    rw [← hst_eq, indepMultiIto_apply, indepMultiIto_apply, indepMultiIto_apply,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ (hsub j).symm
  have hQ_eq : multiItoQuadVar H' t =ᵐ[P]
      fun ω ↦ ∫ u in Set.Ioc s t, ∑ j : ι, (H j u ω) ^ 2 ∂nnvolume := by
    filter_upwards [ae_all_iff.mpr fun j ↦ (hH j).locallyBrownianIntegrable.ae_integrableOn_sq]
      with ω hsq
    rw [multiItoQuadVar_apply,
      integral_finsetSum Finset.univ fun j _ ↦ (hsq j t).mono_set (Ioc_subset_Ioc_left zero_le)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h0_eq : Set.EqOn (fun u ↦ (H' j u ω) ^ 2) (fun _ ↦ (0 : ℝ)) (Ioc 0 s) := fun _ hu ↦ by
      simp only [H', Hs, ite_eq_left (WithTop.coe_le_coe.mpr hu.2), sub_self,
        zero_pow (OfNat.ofNat_ne_zero 2)]
    have h1_eq : Set.EqOn (fun u ↦ (H' j u ω) ^ 2) (fun u ↦ (H j u ω) ^ 2) (Ioc s t) :=
      fun _ hu ↦ by simp only [H', Hs, ite_eq_right (mt WithTop.coe_le_coe.mp (not_le_of_gt hu.1)),
        sub_zero]
    rw [itoQuadVar_apply, ← Ioc_union_Ioc_eq_Ioc zero_le hst,
      setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        ((integrableOn_zero (μ := nnvolume)).congr_fun h0_eq.symm measurableSet_Ioc)
        (((hsq j t).mono_set (Ioc_subset_Ioc_left zero_le)).congr_fun h1_eq.symm
          measurableSet_Ioc),
      setIntegral_congr_fun measurableSet_Ioc h0_eq, integral_zero, zero_add,
      setIntegral_congr_fun measurableSet_Ioc h1_eq]
  rw [lintegral_congr_ae (hM_eq.mono fun ω hω ↦ show ‖indepMultiIto hB H t ω -
        indepMultiIto hB H s ω‖ₑ ^ p = ‖indepMultiIto hB H' t ω‖ₑ ^ p by dsimp only at hω; rw [hω]),
    ← lintegral_congr_ae (hQ_eq.mono fun ω hω ↦ show ENNReal.ofReal (multiItoQuadVar H' t ω) ^
        (p / 2) = ENNReal.ofReal (∫ u in Set.Ioc s t, ∑ j : ι, (H j u ω) ^ 2 ∂nnvolume) ^ (p / 2)
      by dsimp only at hω; rw [hω])]
  exact hB.lintegral_enorm_rpow_indepMultiIto_le_bdg hc hH'_bi t hp

private lemma sSup_abs_rpow_indepMultiIto_bdg_aux
    (hB : IsFilteredIndepPreBrownian ℱ B P) (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    (hH : ∀ j, BrownianIntegrable ℱ P (H j)) (T : ℝ≥0) {p : ℝ} (hp : 0 < p)
    (hQ_int : Integrable (fun ω ↦ multiItoQuadVar H T ω ^ (p / 2)) P) :
    Integrable (fun ω ↦ sSup ((fun t ↦ |indepMultiIto hB H t ω|) '' Set.Icc 0 T) ^ p) P ∧
      ∫ ω, sSup ((fun t ↦ |indepMultiIto hB H t ω|) '' Set.Icc 0 T) ^ p ∂P ≤
        bdgConst p * ∫ ω, multiItoQuadVar H T ω ^ (p / 2) ∂P := by
  have := hB.isProbabilityMeasure
  obtain ⟨Mc, _, hM, hMc_cont, _, _, _, _, _, _, hM_ind, _⟩ :=
    exists_everywhere_indepMultiIto_quadVar_aug hB hc hH
  have hS_meas : Measurable (fun ω ↦ sSup ((fun t ↦ |Mc t ω|) '' Set.Icc 0 T)) := by
    have hA : Adapted (ℱ.ambientNullAugmentation P) (fun u ω ↦ |Mc u ω|) := fun t ↦
      continuous_abs.measurable.comp (hM.stronglyAdapted t).measurable
    refine (measurable_of_Ici fun c ↦ ?_).mono ((ℱ.ambientNullAugmentation P).le T) le_rfl
    have heq : (fun ω ↦ sSup ((fun t ↦ |Mc t ω|) '' Set.Icc 0 T)) ⁻¹' Set.Ici c =
        {ω | Function.hittingAfter (fun u ↦ |Mc u ω|) (Set.Ici c) 0 ≤ (T : WithTop ℝ≥0)} := by
      ext ω; rw [Set.mem_preimage, Set.mem_Ici, Set.mem_ofPred_eq,
        isClosed_Ici.hittingAfter_le_iff_of_isRightContinuous (X := fun u ω' ↦ |Mc u ω'|)
          (hMc_cont ω).abs.isRightContinuous]
      obtain ⟨t₀, ht₀, hmax⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_isMaxOn
        (Set.nonempty_Icc.mpr (zero_le : (0 : ℝ≥0) ≤ T)) (hMc_cont ω).abs.continuousOn
      rw [le_antisymm (csSup_le ((Set.nonempty_Icc.mpr (zero_le : (0 : ℝ≥0) ≤ T)).image _)
          fun _ ⟨_, hu, hr⟩ ↦ hr ▸ hmax hu)
        (le_csSup (isCompact_Icc.image (hMc_cont ω).abs).bddAbove ⟨t₀, ht₀, rfl⟩)]
      exact ⟨fun h ↦ ⟨t₀, ht₀, h⟩, fun ⟨_, hu, hcu⟩ ↦ hcu.trans (hmax hu)⟩
    rw [heq]; exact hA.isStoppingTime_hittingAfter_of_isClosed (fun ω ↦ (hMc_cont ω).abs)
      isClosed_Ici 0 T
  exact integrable_and_integral_rpow_le_of_lintegral (bdgConst_nonneg p) hp
    ((hS_meas.pow_const p).aestronglyMeasurable.congr (hM_ind.mono fun _ hω ↦ by simp only [hω]))
    (fun _ ↦ Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ abs_nonneg _)
    (fun ω ↦ multiItoQuadVar_nonneg H T ω) hQ_int
    (hB.lintegral_enorm_sSup_rpow_indepMultiIto_le_bdg hc hH T hp)

/-- Integrability of `(sup_{t ∈ [0, T]} |indepMultiIto hB H t|) ^ p` (`p > 0`) whenever
`multiItoQuadVar H T ^ (p / 2)` is `P`-integrable. -/
theorem integrable_sSup_abs_rpow_indepMultiIto
    (hB : IsFilteredIndepPreBrownian ℱ B P) (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    (hH : ∀ j, BrownianIntegrable ℱ P (H j)) (T : ℝ≥0) {p : ℝ} (hp : 0 < p)
    (hQ_int : Integrable (fun ω ↦ multiItoQuadVar H T ω ^ (p / 2)) P) :
    Integrable (fun ω ↦ sSup ((fun t ↦ |indepMultiIto hB H t ω|) '' Set.Icc 0 T) ^ p) P :=
  (sSup_abs_rpow_indepMultiIto_bdg_aux hB hc hH T hp hQ_int).1

/-- **Multi-channel continuous-time $L^p$ BDG inequality (Bochner running-supremum form)**:
for `p > 0` and `multiItoQuadVar H T ^ (p / 2) ∈ L¹(P)`. -/
theorem integral_sSup_abs_rpow_indepMultiIto_le_bdg
    (hB : IsFilteredIndepPreBrownian ℱ B P) (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    (hH : ∀ j, BrownianIntegrable ℱ P (H j)) (T : ℝ≥0) {p : ℝ} (hp : 0 < p)
    (hQ_int : Integrable (fun ω ↦ multiItoQuadVar H T ω ^ (p / 2)) P) :
    ∫ ω, sSup ((fun t ↦ |indepMultiIto hB H t ω|) '' Set.Icc 0 T) ^ p ∂P ≤
      bdgConst p * ∫ ω, multiItoQuadVar H T ω ^ (p / 2) ∂P :=
  (sSup_abs_rpow_indepMultiIto_bdg_aux hB hc hH T hp hQ_int).2

private lemma abs_rpow_indepMultiIto_sub_bdg_aux
    (hB : IsFilteredIndepPreBrownian ℱ B P) (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    (hH : ∀ j, BrownianIntegrable ℱ P (H j)) {s t : ℝ≥0} (hst : s ≤ t) {p : ℝ} (hp : 0 < p)
    (hQ_int : Integrable (fun ω ↦ (∫ u in Set.Ioc s t, ∑ j : ι, (H j u ω) ^ 2 ∂nnvolume) ^ (p / 2))
      P) :
    Integrable (fun ω ↦ |indepMultiIto hB H t ω - indepMultiIto hB H s ω| ^ p) P ∧
      ∫ ω, |indepMultiIto hB H t ω - indepMultiIto hB H s ω| ^ p ∂P ≤
        bdgConst p * ∫ ω, (∫ u in Set.Ioc s t, ∑ j : ι, (H j u ω) ^ 2 ∂nnvolume) ^ (p / 2) ∂P := by
  have hM_asm : AEStronglyMeasurable (fun ω ↦ indepMultiIto hB H t ω - indepMultiIto hB H s ω) P :=
    (((hB.martingale_indepMultiIto hc hH).stronglyAdapted t).mono (ℱ.le t)).aestronglyMeasurable.sub
      (((hB.martingale_indepMultiIto hc hH).stronglyAdapted s).mono (ℱ.le s)).aestronglyMeasurable
  refine integrable_and_integral_rpow_le_of_lintegral (bdgConst_nonneg p) hp
    (((Real.continuous_rpow_const hp.le).comp continuous_abs).comp_aestronglyMeasurable hM_asm)
    (fun _ ↦ abs_nonneg _)
    (fun _ ↦ setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    hQ_int ?_
  simpa only [Real.eNorm_eq_ofReal (abs_nonneg _), Real.eNorm_eq_ofReal_abs] using
    hB.lintegral_enorm_indepMultiIto_sub_rpow_le_bdg hc hH hst hp

/-- Integrability of `|indepMultiIto hB H t - indepMultiIto hB H s| ^ p` (`s ≤ t`, `p > 0`)
whenever `(∫ u in Ioc s t, ∑ j, (H j u)^2) ^ (p / 2)` is `P`-integrable. -/
theorem integrable_abs_rpow_indepMultiIto_sub
    (hB : IsFilteredIndepPreBrownian ℱ B P) (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    (hH : ∀ j, BrownianIntegrable ℱ P (H j)) {s t : ℝ≥0} (hst : s ≤ t) {p : ℝ} (hp : 0 < p)
    (hQ_int : Integrable (fun ω ↦ (∫ u in Set.Ioc s t, ∑ j : ι, (H j u ω) ^ 2 ∂nnvolume) ^ (p / 2))
      P) :
    Integrable (fun ω ↦ |indepMultiIto hB H t ω - indepMultiIto hB H s ω| ^ p) P :=
  (abs_rpow_indepMultiIto_sub_bdg_aux hB hc hH hst hp hQ_int).1

/-- **Multi-channel continuous-time $L^p$ BDG inequality for `[s, t]` increments (Bochner form)**:
for `s ≤ t`, `p > 0`, and `(∫ u in Ioc s t, ∑ j, (H j u)^2) ^ (p / 2) ∈ L¹(P)`. -/
theorem integral_abs_rpow_indepMultiIto_sub_le_bdg
    (hB : IsFilteredIndepPreBrownian ℱ B P) (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    (hH : ∀ j, BrownianIntegrable ℱ P (H j)) {s t : ℝ≥0} (hst : s ≤ t) {p : ℝ} (hp : 0 < p)
    (hQ_int : Integrable (fun ω ↦ (∫ u in Set.Ioc s t, ∑ j : ι, (H j u ω) ^ 2 ∂nnvolume) ^ (p / 2))
      P) :
    ∫ ω, |indepMultiIto hB H t ω - indepMultiIto hB H s ω| ^ p ∂P ≤
      bdgConst p * ∫ ω, (∫ u in Set.Ioc s t, ∑ j : ι, (H j u ω) ^ 2 ∂nnvolume) ^ (p / 2) ∂P :=
  (abs_rpow_indepMultiIto_sub_bdg_aux hB hc hH hst hp hQ_int).2

/-! ### Section 4: Multi-channel Doléans–Dade exponential SDE and bounded-integrand martingales -/

/-- **Linear SDE for the multi-channel Doléans–Dade exponential** of any locally Brownian-integrable
integrand family `H`: `Z_t = 1 + ∑_j ∫_0^t Z_s H_j(s) dB_j(s)` simultaneously for all `t : ℝ≥0`. -/
theorem doleansDadeExp_multiLocalItoIntegral_sde
    (hB : IsFilteredIndepPreBrownian ℱ B P) (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    (hH : ∀ j, LocallyBrownianIntegrable ℱ P (H j)) :
    let Z := doleansDadeExp (multiLocalItoIntegral hB H) (multiItoQuadVar H)
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      Z t ω = 1 + multiLocalItoIntegral hB (fun j s ω' ↦ Z s ω' * H j s ω') t ω := by
  intro Z
  let X (t : ℝ≥0) (ω : Ω) : ℝ := multiLocalItoIntegral hB H t ω - (1 / 2) * multiItoQuadVar H t ω
  let b (s : ℝ≥0) (ω : Ω) : ℝ := -(1 / 2) * ∑ j : ι, (H j s ω) ^ 2
  have hX_pred : IsStronglyPredictable ℱ X := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact (hB.isStronglyPredictable_multiLocalItoIntegral H).sub
      (stronglyMeasurable_const.mul
        (isStronglyPredictable_multiItoQuadVar fun j ↦ (hH j).isStronglyPredictable))
  have hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω) :=
    ((hB.ae_continuous_multiLocalItoIntegral hc hH).and (ae_continuous_multiItoQuadVar hH)).mono
      fun _ ⟨hM, hQ⟩ ↦ hM.sub (continuous_const.mul hQ)
  have hb (T : ℝ≥0) : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ b s ω) (Iic T) nnvolume :=
    (ae_all_iff.mpr fun j ↦ (hH j).ae_integrableOn_sq).mono fun _ hsq ↦
      (integrableOn_Iic_iff_Ioc T).mpr
        ((integrable_finsetSum Finset.univ fun j _ ↦ hsq j T).const_mul (-(1 / 2)))
  have hX_eq : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      X t ω = X 0 ω + multiLocalItoIntegral hB H t ω + ∫ s in Iic t, b s ω ∂nnvolume := by
    filter_upwards [hB.multiLocalItoIntegral_zero_time_ae_eq hc hH,
      ae_all_iff.mpr fun j ↦ (hH j).ae_integrableOn_sq] with ω h0 hsq t
    have hM0 : multiLocalItoIntegral hB H 0 ω = 0 := h0
    have hX0 : X 0 ω = 0 := by dsimp only [X]; rw [hM0, multiItoQuadVar_zero_time]; ring
    rw [hX0, zero_add, integral_Iic_eq_Ioc]
    simp only [X, b, integral_const_mul, multiItoQuadVar_apply, itoQuadVar_apply,
      integral_finsetSum Finset.univ fun j _ ↦ hsq j t]; ring
  filter_upwards [hB.ito_formula_contDiff_multi_all_time_predictable hc Real.contDiff_exp
    hX_pred hX_cont hH hb hX_eq, hB.multiLocalItoIntegral_zero_time_ae_eq hc hH] with ω hω h0 t
  have hM0 : multiLocalItoIntegral hB H 0 ω = 0 := h0
  have hX0 : X 0 ω = 0 := by dsimp only [X]; rw [hM0, multiItoQuadVar_zero_time]; ring
  have h1 := hω t; simp only [Real.deriv_exp, hX0, Real.exp_zero] at h1
  rw [setIntegral_congr_fun measurableSet_Iic (g := fun _ ↦ (0 : ℝ)) fun s _ ↦ by
      dsimp only [b]; ring, integral_zero, add_zero,
    show (fun j s ω' ↦ Real.exp (X s ω') * H j s ω') = fun j s ω' ↦ Z s ω' * H j s ω' by
      ext j s ω'; simp [Z, X, doleansDadeExp_apply]] at h1
  have hZt : Z t ω = Real.exp (X t ω) := by simp [Z, X, doleansDadeExp_apply]
  linarith

/-- **Linear SDE for `doleansDadeExp (indepMultiIto hB H) (multiItoQuadVar H)`** for any
`BrownianIntegrable` family `H`. -/
theorem doleansDadeExp_indepMultiIto_sde
    (hB : IsFilteredIndepPreBrownian ℱ B P) (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    (hH : ∀ j, BrownianIntegrable ℱ P (H j)) :
    let Z := doleansDadeExp (indepMultiIto hB H) (multiItoQuadVar H)
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      Z t ω = 1 + multiLocalItoIntegral hB (fun j s ω' ↦ Z s ω' * H j s ω') t ω := by
  have := hB.isProbabilityMeasure; intro Z
  let Zloc := doleansDadeExp (multiLocalItoIntegral hB H) (multiItoQuadVar H)
  have hH_loc (j : ι) := (hH j).locallyBrownianIntegrable
  have hZ_eq : Zloc ≡ᵐ[P] Z := (hB.multiLocalItoIntegral_eq_indepMultiIto_indist hc hH).mono
    fun _ hω t ↦ by simp only [Zloc, Z, doleansDadeExp_apply, hω t]
  have hQ_pred := isStronglyPredictable_multiItoQuadVar fun j ↦ (hH j).isStronglyPredictable
  have hZloc_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ Zloc t ω) := by
    filter_upwards [hB.ae_continuous_multiLocalItoIntegral hc hH_loc,
      ae_continuous_multiItoQuadVar hH_loc] with _ hM hQ
    simp_rw [Zloc, doleansDadeExp_apply]
    exact Real.continuous_exp.comp (hM.sub (continuous_const.mul hQ))
  have hI_eq := multiLocalItoIntegral_congr_indist hB hc
    (fun j ↦ (hH_loc j).mul_continuous_predictable
      (isStronglyPredictable_doleansDadeExp (hB.isStronglyPredictable_multiLocalItoIntegral H)
        hQ_pred) hZloc_cont)
    (fun j ↦ isStronglyPredictable_mul
      (isStronglyPredictable_doleansDadeExp (hB.isStronglyPredictable_indepMultiIto hc hH) hQ_pred)
      (hH j).isStronglyPredictable)
    fun j ↦ hZ_eq.mono fun ω hω s ↦ congrArg (· * H j s ω) (hω s)
  filter_upwards [hB.doleansDadeExp_multiLocalItoIntegral_sde hc hH_loc, hZ_eq, hI_eq]
    with ω hsde hzeq hI t
  have h1 : Zloc t ω = 1 + multiLocalItoIntegral hB (fun j s ω' ↦ Zloc s ω' * H j s ω') t ω :=
    hsde t
  rw [hzeq t, hI t] at h1; exact h1

/-- **Multi-channel Doléans–Dade supermartingale bound**: for any `BrownianIntegrable` family `H`,
`∫ ω, doleansDadeExp (indepMultiIto hB H) (multiItoQuadVar H) t ω ∂P ≤ 1`. -/
theorem integral_doleansDadeExp_indepMultiIto_le_one
    (hB : IsFilteredIndepPreBrownian ℱ B P) (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    (hH : ∀ j, BrownianIntegrable ℱ P (H j)) (t : ℝ≥0) :
    ∫ ω, doleansDadeExp (indepMultiIto hB H) (multiItoQuadVar H) t ω ∂P ≤ 1 := by
  have := hB.isProbabilityMeasure
  rw [integral_congr_ae (((hB.multiLocalItoIntegral_eq_indepMultiIto_indist hc hH).ae_eq_eval t)
    |>.mono fun ω hω ↦ show doleansDadeExp (indepMultiIto hB H) (multiItoQuadVar H) t ω =
      Real.exp (1 * multiLocalItoIntegral hB H t ω - 1 ^ 2 / 2 * multiItoQuadVar H t ω) by
      simp only [doleansDadeExp_apply, hω, one_mul, one_pow])]
  exact (hB.integral_exp_multiLocalItoIntegral_sub_half_quadVar_le_one hc
    (fun j ↦ (hH j).locallyBrownianIntegrable) 1 t).2

private lemma multiItoQuadVar_le_of_bdd {K : ℝ}
    (hH_pred : ∀ j, IsStronglyPredictable ℱ (H j)) (hHb : ∀ j s ω, |H j s ω| ≤ K)
    (t : ℝ≥0) (ω : Ω) : multiItoQuadVar H t ω ≤ (Fintype.card ι : ℝ) * K ^ 2 * (t : ℝ) := by
  rw [multiItoQuadVar_apply]
  refine (Finset.sum_le_sum fun j _ ↦ ?_).trans_eq (by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc])
  have hbd (s : ℝ≥0) : (H j s ω) ^ 2 ≤ K ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hHb j s ω) 2
  have hint : IntegrableOn (fun s ↦ (H j s ω) ^ 2) (Ioc 0 t) nnvolume :=
    IntegrableOn.of_bound (by rw [nnvolume_Ioc]; exact ENNReal.coe_lt_top)
      ((((hH_pred j).mono ℱ.predictable_le_prod).measurable.comp
        (measurable_id.prodMk measurable_const)).pow_const 2).aestronglyMeasurable
      (K ^ 2) (.of_forall fun s ↦ by rw [Real.norm_eq_abs, abs_sq]; exact hbd s)
  rw [itoQuadVar_apply]
  exact (setIntegral_mono_on hint
    (integrableOn_const (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top))
    measurableSet_Ioc fun s _ ↦ hbd s).trans_eq (by
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, nnvolume_Ioc, tsub_zero,
        ENNReal.coe_toReal, mul_comm])

/-- **Multi-channel Doléans–Dade exponential martingale for uniformly bounded predictable
integrands**: if every `H j` is strongly predictable and `|H j s ω| ≤ K`, then
`Z = doleansDadeExp (indepMultiIto hB H) (multiItoQuadVar H)` is a true `L²`-martingale on
`(ℱ, P)` with `∫ Z_t = 1` and `∫ (Z_t)^2 ≤ exp (|ι| K^2 t)` for all `t : ℝ≥0`. -/
theorem martingale_doleansDadeExp_indepMultiIto_of_bdd
    (hB : IsFilteredIndepPreBrownian ℱ B P) (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    (hH_pred : ∀ j, IsStronglyPredictable ℱ (H j)) {K : ℝ} (hHb : ∀ j s ω, |H j s ω| ≤ K) :
    let Z := doleansDadeExp (indepMultiIto hB H) (multiItoQuadVar H)
    Martingale Z ℱ P ∧ (∀ t : ℝ≥0, ∫ ω, Z t ω ∂P = 1) ∧
      (∀ t : ℝ≥0, ∫ ω, (Z t ω) ^ 2 ∂P ≤ Real.exp ((Fintype.card ι : ℝ) * K ^ 2 * (t : ℝ))) := by
  intro Z; have := hB.isProbabilityMeasure
  have hH_bi (j : ι) := brownianIntegrable_of_bdd (P := P) (hH_pred j) (hHb j)
  have hZ_pred : IsStronglyPredictable ℱ Z :=
    isStronglyPredictable_doleansDadeExp (hB.isStronglyPredictable_indepMultiIto hc hH_bi)
      (isStronglyPredictable_multiItoQuadVar hH_pred)
  have hZ_sq_lint (t : ℝ≥0) : ∫⁻ ω, ‖Z t ω‖ₑ ^ (2 : ℝ) ∂P ≤
      ENNReal.ofReal (Real.exp ((Fintype.card ι : ℝ) * K ^ 2 * (t : ℝ))) := by
    let c := ENNReal.ofReal (Real.exp ((Fintype.card ι : ℝ) * K ^ 2 * (t : ℝ)))
    let g (ω : Ω) := ENNReal.ofReal (Real.exp (2 * multiLocalItoIntegral hB H t ω -
      2 ^ 2 / 2 * multiItoQuadVar H t ω))
    have hsup : ∫⁻ ω, g ω ∂P ≤ 1 := hB.lintegral_exp_multiLocalItoIntegral_sub_half_quadVar_le_one
      hc (fun j ↦ (hH_bi j).locallyBrownianIntegrable) 2 t
    have hae : ∀ᵐ ω ∂P, ‖Z t ω‖ₑ ^ (2 : ℝ) ≤ c * g ω :=
      ((hB.multiLocalItoIntegral_eq_indepMultiIto_indist hc hH_bi).ae_eq_eval t).mono fun ω hω ↦ by
        rw [Real.eNorm_eq_ofReal (doleansDadeExp_nonneg _ _ t ω), ENNReal.rpow_two,
          ← ENNReal.ofReal_pow (doleansDadeExp_nonneg _ _ t ω) 2,
          ← ENNReal.ofReal_mul (Real.exp_pos _).le]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [doleansDadeExp_apply, ← hω, ← Real.exp_natCast_mul, ← Real.exp_add]
        exact Real.exp_le_exp.mpr (by
          have hQ := multiItoQuadVar_le_of_bdd hH_pred hHb t ω; push_cast; linarith)
    exact (lintegral_mono_ae hae).trans <| by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact (show c * ∫⁻ ω, g ω ∂P ≤ c * 1 by gcongr).trans_eq (mul_one c)
  have hZH_bi (j : ι) : BrownianIntegrable ℱ P (fun s ω ↦ Z s ω * H j s ω) :=
    brownianIntegrable_of_lintegral_sq_le (isStronglyPredictable_mul hZ_pred (hH_pred j)) fun T ↦
      ⟨K ^ 2 * Real.exp ((Fintype.card ι : ℝ) * K ^ 2 * (T : ℝ)), fun s hs ↦ by
        rw [ENNReal.ofReal_mul (sq_nonneg K)]
        refine (lintegral_mono (g := fun ω ↦ ENNReal.ofReal (K ^ 2) * ‖Z s ω‖ₑ ^ (2 : ℝ))
          fun ω ↦ ?_).trans ?_
        · dsimp only; rw [eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), mul_comm]
          gcongr
          rw [Real.eNorm_eq_ofReal_abs, ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg _) 2]
          exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (abs_nonneg _) (hHb j s ω) 2)
        · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; gcongr
          exact (hZ_sq_lint s).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hs.2) (by positivity))))⟩
  have hZ_ind : Z ≡ᵐ[P] fun t ω ↦ 1 + indepMultiIto hB (fun j s ω' ↦ Z s ω' * H j s ω') t ω := by
    filter_upwards [hB.doleansDadeExp_indepMultiIto_sde hc hH_bi,
      hB.multiLocalItoIntegral_eq_indepMultiIto_indist hc hZH_bi] with _ hsde hloc t
    exact (hsde t).trans (congrArg (1 + ·) (hloc t))
  have hM1 : Martingale (fun t ω ↦ 1 + indepMultiIto hB (fun j s ω' ↦ Z s ω' * H j s ω') t ω) ℱ P :=
    (martingale_const ℱ P (1 : ℝ)).add (hB.martingale_indepMultiIto hc hZH_bi)
  refine ⟨hM1.congr hZ_pred.stronglyAdapted fun t ↦ (hZ_ind.ae_eq_eval t).symm,
    fun t ↦ by
      rw [integral_congr_ae (hZ_ind.ae_eq_eval t),
        integral_add (integrable_const 1) ((hB.martingale_indepMultiIto hc hZH_bi).integrable t),
        hB.integral_indepMultiIto_eq_zero hc hZH_bi t, integral_const, probReal_univ, smul_eq_mul,
        mul_one, add_zero], fun t ↦ ?_⟩
  have hZ_sq_int : Integrable (fun ω ↦ (Z t ω) ^ 2) P :=
    ⟨(((hZ_pred.stronglyAdapted t).mono (ℱ.le t)).pow 2).aestronglyMeasurable,
      hasFiniteIntegral_iff_eNorm.mpr <| (lintegral_congr fun ω ↦ by
        rw [eNorm_pow, ENNReal.rpow_two]).trans_lt ((hZ_sq_lint t).trans_lt ENNReal.ofReal_lt_top)⟩
  refine (ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).mp ?_
  rw [ofReal_integral_eq_lintegral_ofReal hZ_sq_int (.of_forall fun _ ↦ sq_nonneg _)]
  exact (lintegral_congr fun ω ↦ by
    rw [Real.eNorm_eq_ofReal (doleansDadeExp_nonneg _ _ t ω), ENNReal.rpow_two,
      ENNReal.ofReal_pow (doleansDadeExp_nonneg _ _ t ω) 2]).trans_le (hZ_sq_lint t)

/-- **Stopped-at-`T` multi-channel Doléans–Dade exponential martingale** for a `BrownianIntegrable`
family `H` bounded by `K` on `(0, T] × Ω`. -/
theorem martingale_doleansDadeExp_indepMultiIto_min_of_bdd_on_Ioc
    (hB : IsFilteredIndepPreBrownian ℱ B P) (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    (hH : ∀ j, BrownianIntegrable ℱ P (H j)) {T : ℝ≥0} {K : ℝ} (hK : 0 ≤ K)
    (hHb : ∀ j, ∀ s ∈ Set.Ioc 0 T, ∀ ω, |H j s ω| ≤ K) :
    let Z := doleansDadeExp (indepMultiIto hB H) (multiItoQuadVar H)
    Martingale (fun t ω ↦ Z (min t T) ω) ℱ P ∧ (∫ ω, Z T ω ∂P = 1) ∧
      (∫ ω, (Z T ω) ^ 2 ∂P ≤ Real.exp ((Fintype.card ι : ℝ) * K ^ 2 * (T : ℝ))) := by
  classical
  have := hB.isProbabilityMeasure; intro Z
  let HT (j : ι) (s : ℝ≥0) (ω : Ω) : ℝ := (Ioc 0 T).indicator (fun _ ↦ H j s ω) s
  have hHT_pred (j : ι) : IsStronglyPredictable ℱ (HT j) :=
    isStronglyPredictable_set_indicator (hH j).isStronglyPredictable
      (measurableSet_predictable_Ioc_prod 0 T MeasurableSet.univ)
  have hHT_bdd (j : ι) (s : ℝ≥0) (ω : Ω) : |HT j s ω| ≤ K := by
    by_cases hs : s ∈ Ioc 0 T
    · simpa [HT, hs] using hHb j s hs ω
    · simpa [HT, hs] using hK
  have hHT_bi (j : ι) := brownianIntegrable_of_bdd (P := P) (hHT_pred j) (hHT_bdd j)
  have hHT_ite {j : ι} {s : ℝ≥0} (hs : 0 < s) (ω : Ω) :
      HT j s ω = if (s : WithTop ℝ≥0) ≤ (T : WithTop ℝ≥0) then H j s ω else 0 := by
    by_cases hsT : s ≤ T
    · simp only [HT, Set.indicator_apply, Set.mem_Ioc, hs, hsT, and_self, ↓reduceIte,
        ite_eq_left (WithTop.coe_le_coe.mpr hsT)]
    · simp only [HT, Set.indicator_apply, Set.mem_Ioc, hsT, and_false, ↓reduceIte,
        ite_eq_right (mt WithTop.coe_le_coe.mp hsT)]
  obtain ⟨hMT, hInt1, hSq⟩ :=
    hB.martingale_doleansDadeExp_indepMultiIto_of_bdd hc hHT_pred hHT_bdd
  have hM_stop : indepMultiIto hB HT ≡ᵐ[P] fun t ω ↦ indepMultiIto hB H (min t T) ω := by
    have hcoord (j : ι) := (hB.coord_isFilteredPreBrownianReal j).itoIntegral_congr_indist (hc j)
      (hHT_bi j) ((hH j).ite_le (isStoppingTime_const ℱ T)).isStronglyPredictable fun _ ↦
        (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun
          ((hHT_pred j).mono ℱ.predictable_le_prod).measurable
          (((hH j).ite_le (isStoppingTime_const ℱ T)).isStronglyPredictable.mono
            ℱ.predictable_le_prod).measurable)).mpr <| by
          rw [timeMeasure_def]; exact (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦
            .of_forall fun ω ↦ hHT_ite hs.1 ω
    filter_upwards [hB.stoppedProcess_indepMultiIto_indist hc hH (isStoppingTime_const ℱ T),
      ae_all_iff.mpr hcoord] with ω hstop hcongr t
    have h2 : indepMultiIto hB (fun j s ω' ↦ if (s : WithTop ℝ≥0) ≤ (T : WithTop ℝ≥0) then
        H j s ω' else 0) t ω = indepMultiIto hB H (min t T) ω := by
      simpa only [stoppedProcess, ← WithTop.coe_min, untopA_coe] using (hstop t).symm
    rw [← h2, indepMultiIto_apply, indepMultiIto_apply]
    exact Finset.sum_congr rfl fun j _ ↦ hcongr j t
  have hQ_stop : multiItoQuadVar HT ≡ᵐ[P] fun t ω ↦ multiItoQuadVar H (min t T) ω := by
    filter_upwards [stoppedProcess_multiItoQuadVar_indist
      (fun j ↦ (hH j).locallyBrownianIntegrable) (fun _ ↦ (T : WithTop ℝ≥0))] with ω hstop t
    have h2 : multiItoQuadVar (fun j s ω' ↦ if (s : WithTop ℝ≥0) ≤ (T : WithTop ℝ≥0) then
        H j s ω' else 0) t ω = multiItoQuadVar H (min t T) ω := by
      simpa only [stoppedProcess, ← WithTop.coe_min, untopA_coe] using (hstop t).symm
    rw [← h2, multiItoQuadVar_apply, multiItoQuadVar_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [itoQuadVar_apply, itoQuadVar_apply]
      exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ congrArg (· ^ 2) (hHT_ite hs.1 ω)
  have hZ_eq : doleansDadeExp (indepMultiIto hB HT) (multiItoQuadVar HT) ≡ᵐ[P]
      fun t ω ↦ Z (min t T) ω := (hM_stop.and hQ_stop).mono fun _ ⟨hM, hQ⟩ t ↦ by
    simp only [Z, doleansDadeExp_apply, hM t, hQ t]
  have hZ_sa : StronglyAdapted ℱ (fun t ω ↦ Z (min t T) ω) := fun t ↦
    ((isStronglyPredictable_doleansDadeExp (hB.isStronglyPredictable_indepMultiIto hc hH)
      (isStronglyPredictable_multiItoQuadVar fun j ↦ (hH j).isStronglyPredictable)).stronglyAdapted
      (min t T)).mono (ℱ.mono (min_le_left t T))
  have hZT_eq : doleansDadeExp (indepMultiIto hB HT) (multiItoQuadVar HT) T =ᵐ[P] Z T := by
    simpa only [min_self] using hZ_eq.ae_eq_eval T
  refine ⟨hMT.congr hZ_sa fun t ↦ hZ_eq.ae_eq_eval t,
    by rw [← integral_congr_ae hZT_eq]; exact hInt1 T,
    by rw [← integral_congr_ae (hZT_eq.mono fun ω hω ↦ show
        doleansDadeExp (indepMultiIto hB HT) (multiItoQuadVar HT) T ω ^ 2 = Z T ω ^ 2 by
          rw [hω])]; exact hSq T⟩

end IsFilteredIndepPreBrownian

/-! ### Section 5: Non-degenerate two-channel intended-domain witnesses -/

private abbrev fin2Filt :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace (Fin 2 → ℕ → C(unitInterval, ℝ))) :=
  Filtration.natural (fun u ω (i : Fin 2) ↦ piGluedWienerProcess (Fin 2) i u ω) fun u ↦
    (Measurable.of_eval fun i ↦
      (measurable_gluedWienerProcess u).comp (measurable_pi_apply i)).stronglyMeasurable

private lemma fin2_ae_continuous (j : Fin 2) :
    ∀ᵐ ω ∂piGluedWienerMeasure (Fin 2), Continuous (fun t ↦ piGluedWienerProcess (Fin 2) j t ω) :=
  .of_forall fun ω ↦ continuous_gluedWienerProcess (ω j)

private lemma fin2_const_stronglyPredictable (c : ℝ) :
    IsStronglyPredictable fin2Filt (fun _ _ ↦ c) := by
  let : MeasurableSpace (ℝ≥0 × (Fin 2 → ℕ → C(unitInterval, ℝ))) := fin2Filt.predictable
  exact stronglyMeasurable_const

/-- **Positive two-channel witness**: on canonical two-dimensional Wiener space
`piGluedWienerProcess (Fin 2)` under `piGluedWienerMeasure (Fin 2)` with constant unit integrands
`σ j = 1`, the multi-channel `C²` Itô formula for `f(x) = x ^ 2`, the `L^p` BDG inequality, and
the Doléans–Dade exponential martingale theorem all instantiate non-degenerately with exact
quadratic variation `2 * t`. -/
theorem piGluedWienerProcess_fin2_sq_ito_witness (T : ℝ≥0) {p : ℝ} (hp : 0 < p) :
    let hB := isFilteredIndepPreBrownian_piGluedWienerProcess (Fin 2)
    let σ : Fin 2 → ℝ≥0 → (Fin 2 → ℕ → C(unitInterval, ℝ)) → ℝ := fun _ _ _ ↦ 1
    let X := indepMultiIto hB σ
    let Z := doleansDadeExp X (multiItoQuadVar σ)
    (∀ᵐ ω ∂piGluedWienerMeasure (Fin 2), ∀ t ≤ T,
      X t ω ^ 2 = multiLocalItoIntegral hB (fun _ s ω' ↦ 2 * X s ω') t ω + 2 * (t : ℝ)) ∧
    (∫ ω, |X T ω| ^ p ∂piGluedWienerMeasure (Fin 2) ≤ bdgConst p * (2 * (T : ℝ)) ^ (p / 2)) ∧
    (∫ ω, Z T ω ∂piGluedWienerMeasure (Fin 2) = 1) := by
  intro hB σ X Z
  have hσ_pred (j : Fin 2) : IsStronglyPredictable fin2Filt (σ j) :=
    fin2_const_stronglyPredictable 1
  have hσ_bi (j : Fin 2) : BrownianIntegrable fin2Filt (piGluedWienerMeasure (Fin 2)) (σ j) :=
    ⟨hσ_pred j, fun _ ↦ memLp_const 1⟩
  have hX_eq : ∀ᵐ ω ∂piGluedWienerMeasure (Fin 2), ∀ t ≤ T,
      X t ω = X 0 ω + multiLocalItoIntegral hB σ t ω + ∫ s in Iic t, (0 : ℝ) ∂nnvolume := by
    filter_upwards [hB.indepMultiIto_zero_time_ae_eq fin2_ae_continuous hσ_bi,
      hB.multiLocalItoIntegral_eq_indepMultiIto_indist fin2_ae_continuous hσ_bi] with ω h0 hloc t _
    have h0' : X 0 ω = 0 := h0; rw [h0', zero_add, hloc t, integral_zero, add_zero]
  have hito := hB.ito_formula_contDiff_multi_predictable fin2_ae_continuous
    (show ContDiff ℝ 2 (fun x : ℝ ↦ x ^ 2) from contDiff_id.pow 2)
    (hB.isStronglyPredictable_indepMultiIto fin2_ae_continuous hσ_bi)
    (hB.ae_continuous_indepMultiIto fin2_ae_continuous hσ_bi)
    (fun j ↦ (hσ_bi j).locallyBrownianIntegrable) (.of_forall fun _ ↦ integrableOn_zero) hX_eq
  refine ⟨?_, ?_, (hB.martingale_doleansDadeExp_indepMultiIto_of_bdd fin2_ae_continuous hσ_pred
      (K := 1) (fun _ _ _ ↦ by simp [σ])).2.1 T⟩
  · filter_upwards [hito, hB.indepMultiIto_zero_time_ae_eq fin2_ae_continuous hσ_bi]
      with ω hω h0 t ht
    have h0' : indepMultiIto hB σ 0 ω = 0 := h0
    have h1 := hω t ht
    have hd1 : deriv (fun x : ℝ ↦ x ^ 2) = fun x ↦ 2 * x := funext fun x ↦ by simp
    have hd2 : deriv (deriv (fun x : ℝ ↦ x ^ 2)) = fun _ ↦ 2 := by
      rw [hd1]; exact funext fun _ ↦ by simp
    rw [hd2, hd1, h0'] at h1
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, mul_zero,
      zero_add, σ, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one, Nat.cast_ofNat] at h1
    rw [show (1 / 2 : ℝ) * 2 * 2 = 2 by norm_num, integral_Iic_eq_Ioc, setIntegral_const,
      smul_eq_mul, Measure.real_def, nnvolume_Ioc, tsub_zero, ENNReal.coe_toReal, mul_comm] at h1
    exact h1
  · have hconst (ω : Fin 2 → ℕ → C(unitInterval, ℝ)) :
        ∫ u in Set.Ioc 0 T, ∑ j : Fin 2, (σ j u ω) ^ 2 ∂nnvolume = 2 * (T : ℝ) := by
      simp [σ, nnvolume_Ioc, Measure.real_def, mul_comm]
    have hbd := hB.integral_abs_rpow_indepMultiIto_sub_le_bdg fin2_ae_continuous hσ_bi
      (zero_le : 0 ≤ T) hp (by simp_rw [hconst]; exact integrable_const _)
    simp_rw [hconst, integral_const, probReal_univ, smul_eq_mul, one_mul] at hbd
    rw [integral_congr_ae ((hB.indepMultiIto_zero_time_ae_eq fin2_ae_continuous hσ_bi).mono
      fun ω h0 ↦ show |X T ω| ^ p = |X T ω - X 0 ω| ^ p by have h0' : X 0 ω = 0 := h0; simp [h0'])]
    exact hbd

/-- **Negative two-channel witness**: on `piGluedWienerProcess (Fin 2)`, omitting the Itô
quadratic-variation correction `2 * t` in the chain rule for `f(x) = x ^ 2` fails at `t = 1`. -/
theorem not_piGluedWienerProcess_fin2_sq_zero_drift :
    let hB := isFilteredIndepPreBrownian_piGluedWienerProcess (Fin 2)
    let σ : Fin 2 → ℝ≥0 → (Fin 2 → ℕ → C(unitInterval, ℝ)) → ℝ := fun _ _ _ ↦ 1
    let X := indepMultiIto hB σ
    ¬ ((fun ω ↦ X 1 ω ^ 2) =ᵐ[piGluedWienerMeasure (Fin 2)]
      indepMultiIto hB (fun _ s ω' ↦ 2 * X s ω') 1) := by
  intro hB σ X hEq
  have hσ_bi (j : Fin 2) : BrownianIntegrable fin2Filt (piGluedWienerMeasure (Fin 2)) (σ j) :=
    ⟨fin2_const_stronglyPredictable 1, fun _ ↦ memLp_const 1⟩
  have h2X_bi (j : Fin 2) : BrownianIntegrable fin2Filt (piGluedWienerMeasure (Fin 2))
      (fun s ω' ↦ 2 * X s ω') := by
    refine brownianIntegrable_of_lintegral_sq_le (isStronglyPredictable_mul
      (fin2_const_stronglyPredictable 2)
      (hB.isStronglyPredictable_indepMultiIto fin2_ae_continuous hσ_bi)) fun T ↦
        ⟨8 * (T : ℝ), fun s hs ↦ ?_⟩
    have hsq : ∫ ω, X s ω ^ 2 ∂piGluedWienerMeasure (Fin 2) = 2 * (s : ℝ) := by
      rw [hB.integral_sq_indepMultiIto fin2_ae_continuous hσ_bi s]
      simp [multiItoQuadVar_apply, itoQuadVar_apply, σ, nnvolume_Ioc, Measure.real_def, mul_comm]
    have hint := (((hB.memLp_indepMultiIto fin2_ae_continuous hσ_bi s).integrable_sq).const_mul 4)
      |>.congr (.of_forall fun _ ↦ show 4 * X s _ ^ 2 = (2 * X s _) ^ 2 by ring)
    rw [show (∫⁻ ω, ‖2 * X s ω‖ₑ ^ (2 : ℝ) ∂piGluedWienerMeasure (Fin 2)) =
        ENNReal.ofReal (∫ ω, (2 * X s ω) ^ 2 ∂piGluedWienerMeasure (Fin 2)) by
      rw [ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ sq_nonneg _)]
      exact lintegral_congr fun _ ↦ by
        rw [Real.eNorm_eq_ofReal_abs, ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg _) 2,
          sq_abs],
      show ∫ ω, (2 * X s ω) ^ 2 ∂piGluedWienerMeasure (Fin 2) = 8 * (s : ℝ) by
        rw [show (fun ω ↦ (2 * X s ω) ^ 2) = fun ω ↦ 4 * X s ω ^ 2 from funext fun _ ↦ by ring,
          integral_const_mul, hsq]; ring]
    exact ENNReal.ofReal_le_ofReal (by linarith [NNReal.coe_le_coe.mpr hs.2])
  have hL : ∫ ω, X 1 ω ^ 2 ∂piGluedWienerMeasure (Fin 2) = 2 := by
    rw [hB.integral_sq_indepMultiIto fin2_ae_continuous hσ_bi 1]
    simp [multiItoQuadVar_apply, itoQuadVar_apply, σ, nnvolume_Ioc, Measure.real_def]
  have h0 : (2 : ℝ) = 0 := by
    rw [← hL, integral_congr_ae hEq, hB.integral_indepMultiIto_eq_zero fin2_ae_continuous h2X_bi 1]
  norm_num at h0

end ProbabilityTheory

end
end
