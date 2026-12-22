module

public import PaperLib.Probability.FunctionalLimit.BrownianGluing
public import PaperLib.Probability.FunctionalLimit.Donsker
public import PaperLib.Probability.StochasticIntegration.VolterraMeasurable

import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import TauCeti.Probability.Process.Predictable.Basic

/-!
# Progressive Versions of Parametric Brownian and Poisson Volterra Integrals

Instantiates the abstract `π`-`λ` and Borel-selector lifting theorem
(`ProbabilityTheory.exists_global_progressive_of_rect` from
`PaperLib.Probability.StochasticIntegration.VolterraMeasurable`) to construct canonical
globally strongly `ℱ`-progressive versions of parametric stochastic Volterra integrals on general
filtered probability spaces `(Ω, ℱ, P)`:

1. **Brownian stochastic Volterra integral**:
   `ProbabilityTheory.volterraItoIntegralScalar` (scalar `ℝ`-valued) and
   `ProbabilityTheory.volterraItoIntegral` (vector `EuclideanSpace ℝ ι`-valued, `[Finite ι]`),
   together with global strong progressiveness (`isStronglyProgressive_volterraItoIntegralScalar`,
   `isStronglyProgressive_volterraItoIntegral`) and `P`-almost-sure agreement at every deterministic
   time `t : ℝ≥0` (`volterraItoIntegralScalar_ae_eq`, `volterraItoIntegral_ae_eq`).
2. **Compensated Poisson stochastic Volterra integral**:
   `ProbabilityTheory.volterraCompensatedPoissonIntegralScalar` and
   `ProbabilityTheory.volterraCompensatedPoissonIntegral`, together with global strong
   progressiveness and `P`-almost-sure agreement at every deterministic time `t : ℝ≥0`.
3. **Domain-authentic witnesses**:
   `ProbabilityTheory.exists_nontrivial_volterraItoIntegral_witness` (non-vanishing `L²(P)` second
   moment `4 > 0` for a parametric Brownian Volterra kernel) and
   `ProbabilityTheory.exists_progressive_not_predictable_with_predictable_ae_version`
   (strongly progressive process that is not strongly predictable yet admits a globally strongly
   predictable `(timeMeasure T).prod P`-a.e. version for every `T : ℝ≥0`).

## Main declarations

* `ProbabilityTheory.volterraItoIntegralScalar`,
  `ProbabilityTheory.isStronglyProgressive_volterraItoIntegralScalar`,
  `ProbabilityTheory.volterraItoIntegralScalar_ae_eq`.
* `ProbabilityTheory.volterraItoIntegral`,
  `ProbabilityTheory.volterraItoIntegral_def`,
  `ProbabilityTheory.volterraItoIntegral_apply`,
  `ProbabilityTheory.isStronglyProgressive_volterraItoIntegral`,
  `ProbabilityTheory.volterraItoIntegral_ae_eq`.
* `ProbabilityTheory.volterraCompensatedPoissonIntegralScalar`,
  `ProbabilityTheory.isStronglyProgressive_volterraCompensatedPoissonIntegralScalar`,
  `ProbabilityTheory.volterraCompensatedPoissonIntegralScalar_ae_eq`.
* `ProbabilityTheory.volterraCompensatedPoissonIntegral`,
  `ProbabilityTheory.volterraCompensatedPoissonIntegral_def`,
  `ProbabilityTheory.volterraCompensatedPoissonIntegral_apply`,
  `ProbabilityTheory.isStronglyProgressive_volterraCompensatedPoissonIntegral`,
  `ProbabilityTheory.volterraCompensatedPoissonIntegral_ae_eq`.
* `ProbabilityTheory.exists_nontrivial_volterraItoIntegral_witness`,
  `ProbabilityTheory.exists_progressive_not_predictable_with_predictable_ae_version`.

## References

* Anas Dheyab Khalaf, Xiangjun Wang, *Stochastic Volterra integral equations with jumps and
  non-Lipschitz coefficients*, arXiv:2009.06449 (2020) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Part 1: Parametric Brownian stochastic Volterra integral -/

section VolterraBrownian

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}

private lemma memLp_trim_iff_of_stronglyMeasurable {α E : Type*} {m₀ m : MeasurableSpace α}
    [NormedAddCommGroup E] (hm : m₀ ≤ m) {μ : Measure α} {f : α → E}
    (hf : StronglyMeasurable[m₀] f) {p : ℝ≥0∞} :
    MemLp (m0 := m₀) f p (μ.trim hm) ↔ MemLp f p μ := by
  simp only [memLp_iff, inhmgELpNorm_trim hm hf]

private lemma exists_volterraItoIntegralScalar (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {G : ℝ≥0 → ℝ≥0 → Ω → ℝ}
    (hG_sm : StronglyMeasurable[(inferInstance : MeasurableSpace ℝ≥0).prod ℱ.predictable]
      (fun q : ℝ≥0 × (ℝ≥0 × Ω) ↦ G q.1 q.2.1 q.2.2))
    (hG_int : ∀ t : ℝ≥0, BrownianIntegrable ℱ P (fun s ω ↦ if s ≤ t then G t s ω else 0)) :
    ∃ Y : ℝ≥0 → Ω → ℝ, IsStronglyProgressive ℱ Y ∧
      ∀ t : ℝ≥0, Y t =ᵐ[P] hW.itoIntegral (fun s ω ↦ if s ≤ t then G t s ω else 0) t := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let μ : ℕ → @Measure (ℝ≥0 × Ω) ℱ.predictable := fun M ↦
    ((TauCeti.Probability.timeMeasure (M : ℝ≥0)).prod P).trim ℱ.predictable_le_prod
  have hμ_sf (M : ℕ) : SigmaFinite (μ M) := by
    have : IsFiniteMeasure (μ M) := ⟨by
      rw [trim_measurableSet_eq ℱ.predictable_le_prod MeasurableSet.univ]
      exact measure_lt_top _ _⟩
    infer_instance
  let I_op : (ℝ≥0 × Ω → ℝ) → ℝ≥0 → Ω → ℝ := fun f t ↦
    hW.itoIntegral (fun s ω ↦ if s ≤ t then f (s, ω) else 0) t
  have hf_bi {M : ℕ} {f : ℝ≥0 × Ω → ℝ} (hf_sm : StronglyMeasurable[ℱ.predictable] f)
      (hf_lp : MemLp (m0 := ℱ.predictable) f 2 (μ M)) {t : ℝ≥0} (ht : t ≤ (M : ℝ≥0)) :
      BrownianIntegrable ℱ P (fun s ω ↦ if s ≤ t then f (s, ω) else 0) := by
    have hf_lp' : MemLp f 2 ((TauCeti.Probability.timeMeasure (M : ℝ≥0)).prod P) :=
      (memLp_trim_iff_of_stronglyMeasurable ℱ.predictable_le_prod hf_sm).mp hf_lp
    refine brownianIntegrable_ite_le_of_memLp (g := Function.curry f) hf_sm t ?_
    refine hf_lp'.mono_measure (Measure.prod_mono ?_ le_rfl)
    rw [timeMeasure_def, timeMeasure_def]
    exact Measure.restrict_mono (Set.Ioc_subset_Ioc_right ht) le_rfl
  obtain ⟨Y, hY_prog, hY_ae⟩ := exists_global_progressive_of_rect
    (mα := ℱ.predictable) μ hμ_sf le_rfl
    (fun p : ℝ≥0 × Ω ↦ p.1) ℱ.measurable_fst_predictable
    ℱ.elementarySets ℱ.predictable_eq_generateFrom_elementarySets
    ℱ.isPiSystem_elementarySets ℱ.isCountablySpanning_elementarySets
    (fun _ : ℕ ↦ (Set.univ : Set (ℝ≥0 × Ω))) (fun _ ↦ MeasurableSet.univ)
    (fun _ _ _ ↦ Set.Subset.rfl) (fun M _ ↦ measure_lt_top (μ M) Set.univ)
    (Set.iUnion_const Set.univ) I_op
    (fun t ↦ by
      have h0 : (fun (s : ℝ≥0) (_ : Ω) ↦ if s ≤ t then (0 : ℝ) else 0) = 0 := by
        ext s ω; simp
      dsimp [I_op]; rw [h0]; exact (hW.itoIntegral_zero_indist hc).ae_eq_eval t)
    (fun M f g hf_sm hg_sm hf_lp hg_lp t ht ↦ by
      have hsum : (fun s ω ↦ if s ≤ t then f (s, ω) + g (s, ω) else 0) =
          (fun s ω ↦ if s ≤ t then f (s, ω) else 0) +
            (fun s ω ↦ if s ≤ t then g (s, ω) else 0) := by
        ext s ω; by_cases hs : s ≤ t <;> simp [hs]
      dsimp [I_op]; rw [hsum]
      exact (hW.itoIntegral_add_indist hc (hf_bi hf_sm hf_lp ht)
        (hf_bi hg_sm hg_lp ht)).ae_eq_eval t)
    (fun M c f hf_sm hf_lp t ht ↦ by
      have hmul : (fun s ω ↦ if s ≤ t then c * f (s, ω) else 0) =
          fun s ω ↦ c * (if s ≤ t then f (s, ω) else 0) := by
        ext s ω; by_cases hs : s ≤ t <;> simp [hs]
      dsimp [I_op]; rw [hmul]
      exact (hW.itoIntegral_const_mul_indist hc (hf_bi hf_sm hf_lp ht) c).ae_eq_eval t)
    (fun M f g hf_sm hg_sm hf_lp hg_lp t ht ↦ by
      let ft : ℝ≥0 → Ω → ℝ := fun s ω ↦ if s ≤ t then f (s, ω) else 0
      let gt : ℝ≥0 → Ω → ℝ := fun s ω ↦ if s ≤ t then g (s, ω) else 0
      have hft := hf_bi hf_sm hf_lp ht
      have hgt := hf_bi hg_sm hg_lp ht
      have hfg_lp : MemLp (Function.uncurry (ft - gt)) 2
          ((TauCeti.Probability.timeMeasure t).prod P) := (hft.sub hgt).memLp_timeMeasure t
      have hsub_ae : I_op f t - I_op g t =ᵐ[P] hW.itoIntegral (ft - gt) t :=
        ((hW.itoIntegral_sub_indist hc hft hgt).ae_eq_eval t).symm
      rw [eLpNorm_congr_ae hsub_ae, hW.eLpNorm_itoIntegral_eq hc (hft.sub hgt) t,
        eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
          hfg_lp.aestronglyMeasurable,
        eLpNorm'_eq_lintegral_eNorm, ENNReal.toReal_ofNat,
        ← ENNReal.rpow_ofNat (_ ^ (1 / (2 : ℝ))) 2, ← ENNReal.rpow_mul,
        show (1 / (2 : ℝ)) * (2 : ℝ) = 1 by norm_num, ENNReal.rpow_one]
      have hmono_meas : (TauCeti.Probability.timeMeasure t).prod P ≤
          (TauCeti.Probability.timeMeasure (M : ℝ≥0)).prod P := by
        refine Measure.prod_mono ?_ le_rfl
        rw [timeMeasure_def, timeMeasure_def]
        exact Measure.restrict_mono (Set.Ioc_subset_Ioc_right ht) le_rfl
      have hfn_meas : Measurable[ℱ.predictable]
          (fun a : ℝ≥0 × Ω ↦ if a.1 ≤ t then ‖f a - g a‖ₑ ^ 2 else 0) := by
        have hm_le_t : MeasurableSet[ℱ.predictable] {a : ℝ≥0 × Ω | a.1 ≤ t} :=
          (measurableSet_Iic (a := t)).preimage ℱ.measurable_fst_predictable
        have hsub_enorm : Measurable[ℱ.predictable] (fun a : ℝ≥0 × Ω ↦ ‖f a - g a‖ₑ ^ 2) :=
          ((hf_sm.sub hg_sm).eNorm).pow_const 2
        have hite_eq : (fun a : ℝ≥0 × Ω ↦ if a.1 ≤ t then ‖f a - g a‖ₑ ^ 2 else 0) =
            {a | a.1 ≤ t}.indicator (fun a ↦ ‖f a - g a‖ₑ ^ 2) := by
          ext a; by_cases ha : a.1 ≤ t <;> simp [ha]
        rw [hite_eq]; exact hsub_enorm.indicator hm_le_t
      rw [lintegral_trim ℱ.predictable_le_prod hfn_meas]
      refine (lintegral_mono' hmono_meas le_rfl).trans (lintegral_mono fun p ↦ ?_)
      dsimp only [Function.uncurry, Pi.sub_apply, ft, gt]
      by_cases hp : p.1 ≤ t
      · simp [hp, ENNReal.rpow_ofNat]
      · simp [hp])
    (fun N V hV ↦ by
      let fV : ℝ≥0 × Ω → ℝ := (V ∩ Set.univ).indicator fun _ ↦ 1
      have hmV : MeasurableSet[ℱ.predictable] (V ∩ Set.univ) :=
        (ℱ.measurableSet_predictable_of_mem_elementarySets hV).inter MeasurableSet.univ
      have hfV_bi : BrownianIntegrable ℱ P (Function.curry fV) := by
        refine ⟨by
          let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
          exact stronglyMeasurable_const.indicator hmV, fun S ↦ ?_⟩
        rw [← NNReal.coe_zero, Measure.comap_coe_nnreal_restrict_Ioc, ← timeMeasure_def]
        exact memLp_indicator_const 2 (ℱ.predictable_le_prod _ hmV).nullMeasurableSet 1
          (Or.inr (measure_lt_top _ _).ne)
      refine ⟨hW.itoIntegral (Function.curry fV),
        (hW.isStronglyPredictable_itoIntegral hc hfV_bi).isStronglyProgressive, fun t ↦ ?_⟩
      have hstop := (hW.itoIntegral_indicator_Iic_indist hc hfV_bi t).ae_eq_eval t
      have hfV_eq : (fun t_1 ω ↦ if t_1 ≤ t then fV (t_1, ω) else 0) =
          fun s ω ↦ if s ≤ t then V.indicator (fun _ ↦ (1 : ℝ)) (s, ω) else 0 := by
        ext s ω; simp [fV]
      filter_upwards [hstop] with ω hω
      simpa [I_op, Function.curry, hfV_eq] using hω.symm)
    (fun N ↦ by
      let fU : ℝ≥0 × Ω → ℝ := (Set.univ : Set (ℝ≥0 × Ω)).indicator fun _ ↦ 1
      have hfU_bi : BrownianIntegrable ℱ P (Function.curry fU) := by
        refine ⟨by
          let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
          exact stronglyMeasurable_const.indicator MeasurableSet.univ, fun S ↦ ?_⟩
        rw [← NNReal.coe_zero, Measure.comap_coe_nnreal_restrict_Ioc, ← timeMeasure_def]
        exact memLp_indicator_const 2 MeasurableSet.univ.nullMeasurableSet 1
          (Or.inr (measure_lt_top _ _).ne)
      refine ⟨hW.itoIntegral (Function.curry fU),
        (hW.isStronglyPredictable_itoIntegral hc hfU_bi).isStronglyProgressive, fun t ↦ ?_⟩
      have hstop := (hW.itoIntegral_indicator_Iic_indist hc hfU_bi t).ae_eq_eval t
      have hfU_eq : (fun t_1 ω ↦ if t_1 ≤ t then fU (t_1, ω) else 0) =
          fun s ω ↦ if s ≤ t then (1 : ℝ) else 0 := by
        ext s ω; simp [fU]
      filter_upwards [hstop] with ω hω
      simpa [I_op, Function.curry, hfU_eq] using hω.symm)
    (Φ := fun t (p : ℝ≥0 × Ω) ↦ G t p.1 p.2) hG_sm
    (fun M t _ ↦ by
      have hm_le_t : MeasurableSet[ℱ.predictable] {a : ℝ≥0 × Ω | a.1 ≤ t} :=
        (measurableSet_Iic (a := t)).preimage ℱ.measurable_fst_predictable
      have hGt_sm : StronglyMeasurable[ℱ.predictable] (fun a : ℝ≥0 × Ω ↦ G t a.1 a.2) :=
        hG_sm.comp_measurable (measurable_const.prodMk measurable_id)
      have hite_sm : StronglyMeasurable[ℱ.predictable]
          (fun a : ℝ≥0 × Ω ↦ if a.1 ≤ t then G t a.1 a.2 else 0) := by
        have heq : (fun a : ℝ≥0 × Ω ↦ if a.1 ≤ t then G t a.1 a.2 else 0) =
            {a | a.1 ≤ t}.indicator fun a ↦ G t a.1 a.2 := by
          ext a; by_cases ha : a.1 ≤ t <;> simp [ha]
        rw [heq]; exact hGt_sm.indicator hm_le_t
      rw [memLp_trim_iff_of_stronglyMeasurable ℱ.predictable_le_prod hite_sm]
      exact (hG_int t).memLp_timeMeasure (M : ℝ≥0))
  refine ⟨Y, hY_prog, fun t ↦ ?_⟩
  refine (hY_ae t).trans (EventuallyEq.of_eq ?_)
  dsimp [I_op]; congr 1; ext s ω; by_cases hs : s ≤ t <;> simp [hs]

/-- Canonical globally strongly `ℱ`-progressive version of the scalar parametric Brownian
Volterra integral `t ↦ ∫₀^t 1_{s ≤ t} G(t, s) dW_s`. -/
def volterraItoIntegralScalar (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (G : ℝ≥0 → ℝ≥0 → Ω → ℝ)
    (hG_sm : StronglyMeasurable[(inferInstance : MeasurableSpace ℝ≥0).prod ℱ.predictable]
      (fun q : ℝ≥0 × (ℝ≥0 × Ω) ↦ G q.1 q.2.1 q.2.2))
    (hG_int : ∀ t : ℝ≥0, BrownianIntegrable ℱ P (fun s ω ↦ if s ≤ t then G t s ω else 0)) :
    ℝ≥0 → Ω → ℝ :=
  (exists_volterraItoIntegralScalar hW hc hG_sm hG_int).choose

/-- `ProbabilityTheory.volterraItoIntegralScalar` is globally strongly `ℱ`-progressive. -/
theorem isStronglyProgressive_volterraItoIntegralScalar (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (G : ℝ≥0 → ℝ≥0 → Ω → ℝ)
    (hG_sm : StronglyMeasurable[(inferInstance : MeasurableSpace ℝ≥0).prod ℱ.predictable]
      (fun q : ℝ≥0 × (ℝ≥0 × Ω) ↦ G q.1 q.2.1 q.2.2))
    (hG_int : ∀ t : ℝ≥0, BrownianIntegrable ℱ P (fun s ω ↦ if s ≤ t then G t s ω else 0)) :
    IsStronglyProgressive ℱ (volterraItoIntegralScalar hW hc G hG_sm hG_int) :=
  (exists_volterraItoIntegralScalar hW hc hG_sm hG_int).choose_spec.1

/-- At every deterministic time `t : ℝ≥0`, `ProbabilityTheory.volterraItoIntegralScalar` agrees
`P`-almost surely with `hW.itoIntegral (fun s ω ↦ if s ≤ t then G t s ω else 0) t`. -/
theorem volterraItoIntegralScalar_ae_eq (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (G : ℝ≥0 → ℝ≥0 → Ω → ℝ)
    (hG_sm : StronglyMeasurable[(inferInstance : MeasurableSpace ℝ≥0).prod ℱ.predictable]
      (fun q : ℝ≥0 × (ℝ≥0 × Ω) ↦ G q.1 q.2.1 q.2.2))
    (hG_int : ∀ t : ℝ≥0, BrownianIntegrable ℱ P (fun s ω ↦ if s ≤ t then G t s ω else 0))
    (t : ℝ≥0) :
    volterraItoIntegralScalar hW hc G hG_sm hG_int t =ᵐ[P]
      hW.itoIntegral (fun s ω ↦ if s ≤ t then G t s ω else 0) t :=
  (exists_volterraItoIntegralScalar hW hc hG_sm hG_int).choose_spec.2 t

/-- Canonical globally strongly `ℱ`-progressive version of the vector-valued
(`EuclideanSpace ℝ ι`) parametric Brownian Volterra integral
`t ↦ ∫₀^t 1_{s ≤ t} G(t, s) dW_s`. -/
@[expose] def volterraItoIntegral (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (G : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ ι)
    (hG_sm : StronglyMeasurable[(inferInstance : MeasurableSpace ℝ≥0).prod ℱ.predictable]
      (fun q : ℝ≥0 × (ℝ≥0 × Ω) ↦ G q.1 q.2.1 q.2.2))
    (hG_int : ∀ t : ℝ≥0,
      EuclideanBrownianIntegrable ℱ P (fun s ω ↦ if s ≤ t then G t s ω else 0))
    (t : ℝ≥0) (ω : Ω) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i ↦ volterraItoIntegralScalar hW hc (fun t' s ω' ↦ G t' s ω' i)
    ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_stronglyMeasurable hG_sm)
    (fun t' ↦ by
      have heq : (fun s ω' ↦ if s ≤ t' then G t' s ω' i else 0) =
          fun s ω' ↦ (if s ≤ t' then G t' s ω' else 0) i := by
        ext s ω'; split_ifs <;> simp
      rw [heq]; exact hG_int t' i) t ω

/-- Function-level unfolding lemma for `ProbabilityTheory.volterraItoIntegral`. -/
lemma volterraItoIntegral_def (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (G : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ ι)
    (hG_sm : StronglyMeasurable[(inferInstance : MeasurableSpace ℝ≥0).prod ℱ.predictable]
      (fun q : ℝ≥0 × (ℝ≥0 × Ω) ↦ G q.1 q.2.1 q.2.2))
    (hG_int : ∀ t : ℝ≥0,
      EuclideanBrownianIntegrable ℱ P (fun s ω ↦ if s ≤ t then G t s ω else 0)) :
    volterraItoIntegral hW hc G hG_sm hG_int = fun t ω ↦
      WithLp.toLp 2 fun i ↦ volterraItoIntegralScalar hW hc (fun t' s ω' ↦ G t' s ω' i)
        ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_stronglyMeasurable hG_sm)
        (fun t' ↦ by
          have heq : (fun s ω' ↦ if s ≤ t' then G t' s ω' i else 0) =
              fun s ω' ↦ (if s ≤ t' then G t' s ω' else 0) i := by
            ext s ω'; split_ifs <;> simp
          rw [heq]; exact hG_int t' i) t ω := rfl

/-- Coordinatewise evaluation of `ProbabilityTheory.volterraItoIntegral`. -/
@[simp, grind =]
theorem volterraItoIntegral_apply (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (G : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ ι)
    (hG_sm : StronglyMeasurable[(inferInstance : MeasurableSpace ℝ≥0).prod ℱ.predictable]
      (fun q : ℝ≥0 × (ℝ≥0 × Ω) ↦ G q.1 q.2.1 q.2.2))
    (hG_int : ∀ t : ℝ≥0,
      EuclideanBrownianIntegrable ℱ P (fun s ω ↦ if s ≤ t then G t s ω else 0))
    (t : ℝ≥0) (ω : Ω) (i : ι) :
    volterraItoIntegral hW hc G hG_sm hG_int t ω i =
      volterraItoIntegralScalar hW hc (fun t' s ω' ↦ G t' s ω' i)
        ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_stronglyMeasurable hG_sm)
        (fun t' ↦ by
          have heq : (fun s ω' ↦ if s ≤ t' then G t' s ω' i else 0) =
              fun s ω' ↦ (if s ≤ t' then G t' s ω' else 0) i := by
            ext s ω'; split_ifs <;> simp
          rw [heq]; exact hG_int t' i) t ω := rfl

/-- `ProbabilityTheory.volterraItoIntegral` is globally strongly `ℱ`-progressive. -/
theorem isStronglyProgressive_volterraItoIntegral [Finite ι]
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (G : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ ι)
    (hG_sm : StronglyMeasurable[(inferInstance : MeasurableSpace ℝ≥0).prod ℱ.predictable]
      (fun q : ℝ≥0 × (ℝ≥0 × Ω) ↦ G q.1 q.2.1 q.2.2))
    (hG_int : ∀ t : ℝ≥0,
      EuclideanBrownianIntegrable ℱ P (fun s ω ↦ if s ≤ t then G t s ω else 0)) :
    IsStronglyProgressive ℱ (volterraItoIntegral hW hc G hG_sm hG_int) := by
  intro T
  let : MeasurableSpace (Set.Iic T × Ω) :=
    (inferInstance : MeasurableSpace (Set.Iic T)).prod (ℱ T)
  exact stronglyMeasurable_euclideanSpace_iff.mpr fun i ↦
    isStronglyProgressive_volterraItoIntegralScalar hW hc (fun t' s ω' ↦ G t' s ω' i)
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_stronglyMeasurable hG_sm)
      (fun t' ↦ by
        have heq : (fun s ω' ↦ if s ≤ t' then G t' s ω' i else 0) =
            fun s ω' ↦ (if s ≤ t' then G t' s ω' else 0) i := by
          ext s ω'; split_ifs <;> simp
        rw [heq]; exact hG_int t' i) T

/-- At every deterministic time `t : ℝ≥0`, `ProbabilityTheory.volterraItoIntegral` agrees
`P`-almost surely with `euclideanItoIntegral hW (fun s ω ↦ if s ≤ t then G t s ω else 0) t`. -/
theorem volterraItoIntegral_ae_eq [Finite ι] (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (G : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ ι)
    (hG_sm : StronglyMeasurable[(inferInstance : MeasurableSpace ℝ≥0).prod ℱ.predictable]
      (fun q : ℝ≥0 × (ℝ≥0 × Ω) ↦ G q.1 q.2.1 q.2.2))
    (hG_int : ∀ t : ℝ≥0,
      EuclideanBrownianIntegrable ℱ P (fun s ω ↦ if s ≤ t then G t s ω else 0))
    (t : ℝ≥0) :
    volterraItoIntegral hW hc G hG_sm hG_int t =ᵐ[P]
      euclideanItoIntegral hW (fun s ω ↦ if s ≤ t then G t s ω else 0) t := by
  filter_upwards [ae_all_iff.mpr fun i : ι ↦
    volterraItoIntegralScalar_ae_eq hW hc (fun t' s ω' ↦ G t' s ω' i)
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_stronglyMeasurable hG_sm)
      (fun t' ↦ by
        have heq : (fun s ω' ↦ if s ≤ t' then G t' s ω' i else 0) =
            fun s ω' ↦ (if s ≤ t' then G t' s ω' else 0) i := by
          ext s ω'; split_ifs <;> simp
        rw [heq]; exact hG_int t' i) t] with ω hω
  ext i
  have hi_eq : (fun s ω' ↦ if s ≤ t then G t s ω' i else 0) =
      fun s ω' ↦ (if s ≤ t then G t s ω' else 0) i := by
    ext s ω'; split_ifs <;> simp
  simpa only [volterraItoIntegral, euclideanItoIntegral_apply, hi_eq] using hω i

end VolterraBrownian

/-! ### Part 2: Parametric compensated Poisson stochastic Volterra integral -/

section VolterraPoisson

variable {Ω Z ι : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace Z]
  {ℱ : Filtration ℝ≥0 mΩ} {N : Ω → Measure (ℝ≥0 × Z)} {ν : Measure Z} [SigmaFinite ν]
  {P : Measure Ω}

private lemma exists_volterraCompensatedPoissonIntegralScalar
    (hN : IsFilteredPoissonRandomMeasure ℱ N ν P) {H : ℝ≥0 → ℝ≥0 → Ω → Z → ℝ}
    (hH_sm : StronglyMeasurable[(inferInstance : MeasurableSpace ℝ≥0).prod
        (ℱ.predictable.prod inferInstance)]
      (fun q : ℝ≥0 × ((ℝ≥0 × Ω) × Z) ↦ H q.1 q.2.1.1 q.2.1.2 q.2.2))
    (hH_int : ∀ t : ℝ≥0,
      IsCompensatedPoissonIntegrable ℱ ν P (fun s ω z ↦ if s ≤ t then H t s ω z else 0)) :
    ∃ Y : ℝ≥0 → Ω → ℝ, IsStronglyProgressive ℱ Y ∧
      ∀ t : ℝ≥0, Y t =ᵐ[P]
        compensatedPoissonIntegral ℱ N ν P (fun s ω z ↦ if s ≤ t then H t s ω z else 0) t := by
  have := hN.isProbabilityMeasure
  let α := (ℝ≥0 × Ω) × Z
  let mα : MeasurableSpace α := ℱ.predictable.prod inferInstance
  have hm_le : mα ≤ Prod.instMeasurableSpace :=
    sup_le (le_sup_of_le_left (MeasurableSpace.comap_mono ℱ.predictable_le_prod))
      (le_sup_of_le_right le_rfl)
  let μ : ℕ → @Measure α mα :=
    fun M ↦ (((TauCeti.Probability.timeMeasure (M : ℝ≥0)).prod P).prod ν).trim hm_le
  let I_op : (α → ℝ) → ℝ≥0 → Ω → ℝ := fun f t ↦
    compensatedPoissonIntegral ℱ N ν P (fun s ω z ↦ if s ≤ t then f ((s, ω), z) else 0) t
  have hf_ci {M : ℕ} {f : α → ℝ} (hf_sm : StronglyMeasurable[mα] f)
      (hf_lp : MemLp (m0 := mα) f 2 (μ M)) {t : ℝ≥0} (ht : t ≤ (M : ℝ≥0)) :
      IsCompensatedPoissonIntegrable ℱ ν P (fun s ω z ↦ if s ≤ t then f ((s, ω), z) else 0) := by
    have hf_lp' : MemLp f 2 (((TauCeti.Probability.timeMeasure (M : ℝ≥0)).prod P).prod ν) :=
      (memLp_trim_iff_of_stronglyMeasurable hm_le hf_sm).mp hf_lp
    refine isCompensatedPoissonIntegrable_ite_le_of_memLp
      (h := fun s ω z ↦ f ((s, ω), z)) hf_sm t ?_
    have hmeas_le : ((TauCeti.Probability.timeMeasure t).prod P).prod ν ≤
        ((TauCeti.Probability.timeMeasure (M : ℝ≥0)).prod P).prod ν := by
      refine Measure.prod_mono (Measure.prod_mono ?_ le_rfl) le_rfl
      rw [timeMeasure_def, timeMeasure_def]
      exact Measure.restrict_mono (Set.Ioc_subset_Ioc_right ht) le_rfl
    exact hf_lp'.mono_measure hmeas_le
  let RectZ : Set (Set Z) := {B : Set Z | MeasurableSet B ∧ ν B < ∞}
  have hRectZ_gen : (inferInstance : MeasurableSpace Z) = MeasurableSpace.generateFrom RectZ := by
    refine le_antisymm ?_ (MeasurableSpace.generateFrom_le fun B hB ↦ hB.1)
    intro B hB
    have hunion : B = ⋃ n : ℕ, (B ∩ spanningSets ν n) := by
      rw [← Set.inter_iUnion, iUnion_spanningSets ν, Set.inter_univ]
    rw [hunion]
    refine MeasurableSet.iUnion fun n ↦ MeasurableSpace.measurableSet_generateFrom
      ⟨hB.inter (measurableSet_spanningSets ν n),
        (measure_mono Set.inter_subset_right).trans_lt (measure_spanningSets_lt_top ν n)⟩
  have hRectZ_pi : IsPiSystem RectZ := fun A hA B hB _ ↦
    ⟨hA.1.inter hB.1, (measure_mono Set.inter_subset_left).trans_lt hA.2⟩
  have hRectZ_cs : IsCountablySpanning RectZ :=
    ⟨fun n ↦ spanningSets ν n,
      fun n ↦ ⟨measurableSet_spanningSets ν n, measure_spanningSets_lt_top ν n⟩,
      iUnion_spanningSets ν⟩
  let Rect_α : Set (Set α) := Set.image2 (· ×ˢ ·) ℱ.elementarySets RectZ
  have hRect_gen : mα = MeasurableSpace.generateFrom Rect_α :=
    (@generateFrom_eq_prod (ℝ≥0 × Ω) Z ℱ.predictable inferInstance
      ℱ.elementarySets RectZ
      ℱ.predictable_eq_generateFrom_elementarySets.symm hRectZ_gen.symm
      ℱ.isCountablySpanning_elementarySets hRectZ_cs).symm
  let Z_exh : ℕ → Set α := fun N' ↦ (Set.univ : Set (ℝ≥0 × Ω)) ×ˢ spanningSets ν N'
  have hZ_meas (N' : ℕ) : MeasurableSet[mα] (Z_exh N') :=
    MeasurableSet.univ.prod (measurableSet_spanningSets ν N')
  have hZ_fin (M N' : ℕ) : μ M (Z_exh N') < ∞ := by
    dsimp [μ]
    rw [trim_measurableSet_eq hm_le (hZ_meas N'), Measure.prod_prod]
    exact ENNReal.mul_lt_top (measure_lt_top _ _) (measure_spanningSets_lt_top ν N')
  have hZ_union : ⋃ N', Z_exh N' = Set.univ := by
    rw [← Set.prod_iUnion, iUnion_spanningSets ν, Set.univ_prod_univ]
  have hμ_sf (M : ℕ) : SigmaFinite (μ M) :=
    ⟨⟨⟨Z_exh, fun _ ↦ Set.mem_univ _, hZ_fin M, hZ_union⟩⟩⟩
  obtain ⟨Y, hY_prog, hY_ae⟩ := exists_global_progressive_of_rect
    (mα := mα) μ hμ_sf le_rfl
    (fun p : α ↦ p.1.1)
    (ℱ.measurable_fst_predictable.comp (@measurable_fst _ _ ℱ.predictable inferInstance))
    Rect_α hRect_gen (ℱ.isPiSystem_elementarySets.prod hRectZ_pi)
    (ℱ.isCountablySpanning_elementarySets.prod hRectZ_cs)
    Z_exh hZ_meas
    (fun _ _ hmn ↦ Set.prod_mono_right (monotone_spanningSets ν hmn))
    hZ_fin hZ_union I_op
    (fun t ↦ by
      have h0_int : IsCompensatedPoissonIntegrable ℱ ν P 0 :=
        ⟨by
          let : MeasurableSpace α := mα
          exact stronglyMeasurable_zero, fun _ ↦ MemLp.zero⟩
      have h0_mul : (fun (s : ℝ≥0) (_ : Ω) (_ : Z) ↦ if s ≤ t then (0 : ℝ) else 0) =
          fun s ω z ↦ (0 : ℝ) * (0 : ℝ≥0 → Ω → Z → ℝ) s ω z := by
        ext s ω z; simp
      dsimp [I_op]; rw [h0_mul]
      filter_upwards [(compensatedPoissonIntegral_const_mul_indist hN h0_int 0).ae_eq_eval t]
        with ω hω
      simpa using hω)
    (fun M f g hf_sm hg_sm hf_lp hg_lp t ht ↦ by
      have hsum : (fun s ω z ↦ if s ≤ t then f ((s, ω), z) + g ((s, ω), z) else 0) =
          (fun s ω z ↦ if s ≤ t then f ((s, ω), z) else 0) +
            (fun s ω z ↦ if s ≤ t then g ((s, ω), z) else 0) := by
        ext s ω z; by_cases hs : s ≤ t <;> simp [hs]
      dsimp [I_op]; rw [hsum]
      exact (compensatedPoissonIntegral_add_indist hN (hf_ci hf_sm hf_lp ht)
        (hf_ci hg_sm hg_lp ht)).ae_eq_eval t)
    (fun M c f hf_sm hf_lp t ht ↦ by
      have hmul : (fun s ω z ↦ if s ≤ t then c * f ((s, ω), z) else 0) =
          fun s ω z ↦ c * (if s ≤ t then f ((s, ω), z) else 0) := by
        ext s ω z; by_cases hs : s ≤ t <;> simp [hs]
      dsimp [I_op]; rw [hmul]
      exact (compensatedPoissonIntegral_const_mul_indist hN (hf_ci hf_sm hf_lp ht) c).ae_eq_eval t)
    (fun M f g hf_sm hg_sm hf_lp hg_lp t ht ↦ by
      let ft : ℝ≥0 → Ω → Z → ℝ := fun s ω z ↦ if s ≤ t then f ((s, ω), z) else 0
      let gt : ℝ≥0 → Ω → Z → ℝ := fun s ω z ↦ if s ≤ t then g ((s, ω), z) else 0
      have hft := hf_ci hf_sm hf_lp ht
      have hgt := hf_ci hg_sm hg_lp ht
      have hfg_lp : MemLp (fun p : α ↦ (ft - gt) p.1.1 p.1.2 p.2) 2
          (((TauCeti.Probability.timeMeasure t).prod P).prod ν) := (hft.sub hgt).2 t
      have hsub_ae : I_op f t - I_op g t =ᵐ[P] compensatedPoissonIntegral ℱ N ν P (ft - gt) t :=
        ((compensatedPoissonIntegral_sub_indist hN hft hgt).ae_eq_eval t).symm
      rw [eLpNorm_congr_ae hsub_ae, eLpNorm_compensatedPoissonIntegral_eq hN (hft.sub hgt) t,
        eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
          hfg_lp.aestronglyMeasurable,
        eLpNorm'_eq_lintegral_eNorm, ENNReal.toReal_ofNat,
        ← ENNReal.rpow_ofNat (_ ^ (1 / (2 : ℝ))) 2, ← ENNReal.rpow_mul,
        show (1 / (2 : ℝ)) * (2 : ℝ) = 1 by norm_num, ENNReal.rpow_one]
      have hmono_meas : ((TauCeti.Probability.timeMeasure t).prod P).prod ν ≤
          ((TauCeti.Probability.timeMeasure (M : ℝ≥0)).prod P).prod ν := by
        refine Measure.prod_mono (Measure.prod_mono ?_ le_rfl) le_rfl
        rw [timeMeasure_def, timeMeasure_def]
        exact Measure.restrict_mono (Set.Ioc_subset_Ioc_right ht) le_rfl
      have hfn_meas : Measurable[mα]
          (fun p : α ↦ if p.1.1 ≤ t then ‖f p - g p‖ₑ ^ 2 else 0) := by
        have hm_le_t : MeasurableSet[mα] {p : α | p.1.1 ≤ t} :=
          (measurableSet_Iic (a := t)).preimage
            (ℱ.measurable_fst_predictable.comp (@measurable_fst _ _ ℱ.predictable inferInstance))
        have hsub_enorm : Measurable[mα] (fun p : α ↦ ‖f p - g p‖ₑ ^ 2) :=
          ((hf_sm.sub hg_sm).eNorm).pow_const 2
        have hite_eq : (fun p : α ↦ if p.1.1 ≤ t then ‖f p - g p‖ₑ ^ 2 else 0) =
            {p | p.1.1 ≤ t}.indicator (fun p ↦ ‖f p - g p‖ₑ ^ 2) := by
          ext p; by_cases hp : p.1.1 ≤ t <;> simp [hp]
        rw [hite_eq]; exact hsub_enorm.indicator hm_le_t
      rw [lintegral_trim hm_le hfn_meas]
      refine (lintegral_mono' hmono_meas le_rfl).trans (lintegral_mono fun p ↦ ?_)
      dsimp only [Pi.sub_apply, ft, gt]
      by_cases hp : p.1.1 ≤ t
      · simp [hp, ENNReal.rpow_ofNat]
      · simp [hp])
    (fun N' W hW ↦ by
      rcases hW with ⟨V, hV, B, ⟨hB_m, hB_fin⟩, rfl⟩
      let S_set : Set α := (V ×ˢ B) ∩ ((Set.univ : Set (ℝ≥0 × Ω)) ×ˢ spanningSets ν N')
      have hmS : MeasurableSet[mα] S_set :=
        ((ℱ.measurableSet_predictable_of_mem_elementarySets hV).prod hB_m).inter
          (MeasurableSet.univ.prod (measurableSet_spanningSets ν N'))
      have hS_sub : S_set ⊆ (Set.univ : Set (ℝ≥0 × Ω)) ×ˢ B :=
        Set.inter_subset_left.trans (Set.prod_mono_left (Set.subset_univ _))
      have hfS_ci : IsCompensatedPoissonIntegrable ℱ ν P
          (fun s ω z ↦ S_set.indicator (fun _ ↦ (1 : ℝ)) ((s, ω), z)) := by
        refine ⟨by
          let : MeasurableSpace α := mα
          exact stronglyMeasurable_const.indicator hmS, fun S ↦ ?_⟩
        refine memLp_indicator_const 2 (hm_le _ hmS).nullMeasurableSet (1 : ℝ) (Or.inr ?_)
        refine ((measure_mono hS_sub).trans_lt ?_).ne
        rw [Measure.prod_prod]
        exact ENNReal.mul_lt_top (measure_lt_top _ _) hB_fin
      obtain ⟨J, hJ_pred, hJ_ae⟩ :=
        exists_isStronglyPredictable_ae_eq_compensatedPoissonIntegral hN hfS_ci
      refine ⟨J, hJ_pred.isStronglyProgressive, fun t ↦ ?_⟩
      have hstop := (compensatedPoissonIntegral_indicator_Iic_indist hN hfS_ci t).ae_eq_eval t
      simp only [min_self] at hstop
      have hfS_eq :
          (fun t_1 ω z ↦ if t_1 ≤ t then S_set.indicator (fun _ ↦ (1 : ℝ)) ((t_1, ω), z) else 0) =
            fun s ω z ↦ if s ≤ t then S_set.indicator (fun _ ↦ (1 : ℝ)) ((s, ω), z) else 0 := rfl
      filter_upwards [hJ_ae t, hstop] with ω h1 h2
      simpa [I_op, hfS_eq] using h1.trans h2.symm)
    (fun N' ↦ by
      let S_set : Set α := (Set.univ : Set (ℝ≥0 × Ω)) ×ˢ spanningSets ν N'
      have hmS : MeasurableSet[mα] S_set :=
        MeasurableSet.univ.prod (measurableSet_spanningSets ν N')
      have hfS_ci : IsCompensatedPoissonIntegrable ℱ ν P
          (fun s ω z ↦ S_set.indicator (fun _ ↦ (1 : ℝ)) ((s, ω), z)) := by
        refine ⟨by
          let : MeasurableSpace α := mα
          exact stronglyMeasurable_const.indicator hmS, fun S ↦ ?_⟩
        refine memLp_indicator_const 2 (hm_le _ hmS).nullMeasurableSet (1 : ℝ) (Or.inr ?_)
        rw [Measure.prod_prod]
        exact (ENNReal.mul_lt_top (measure_lt_top _ _) (measure_spanningSets_lt_top ν N')).ne
      obtain ⟨J, hJ_pred, hJ_ae⟩ :=
        exists_isStronglyPredictable_ae_eq_compensatedPoissonIntegral hN hfS_ci
      refine ⟨J, hJ_pred.isStronglyProgressive, fun t ↦ ?_⟩
      have hstop := (compensatedPoissonIntegral_indicator_Iic_indist hN hfS_ci t).ae_eq_eval t
      simp only [min_self] at hstop
      filter_upwards [hJ_ae t, hstop] with ω h1 h2
      simpa [I_op] using h1.trans h2.symm)
    (Φ := fun t (p : α) ↦ H t p.1.1 p.1.2 p.2) hH_sm
    (fun M t _ ↦ by
      have hm_le_t : MeasurableSet[mα] {p : α | p.1.1 ≤ t} :=
        (measurableSet_Iic (a := t)).preimage
          (ℱ.measurable_fst_predictable.comp (@measurable_fst _ _ ℱ.predictable inferInstance))
      have hHt_sm : StronglyMeasurable[mα] (fun p : α ↦ H t p.1.1 p.1.2 p.2) :=
        hH_sm.comp_measurable (measurable_const.prodMk measurable_id)
      have hite_sm :
          StronglyMeasurable[mα] (fun p : α ↦ if p.1.1 ≤ t then H t p.1.1 p.1.2 p.2 else 0) := by
        have heq : (fun p : α ↦ if p.1.1 ≤ t then H t p.1.1 p.1.2 p.2 else 0) =
            {p | p.1.1 ≤ t}.indicator fun p ↦ H t p.1.1 p.1.2 p.2 := by
          ext p; by_cases hp : p.1.1 ≤ t <;> simp [hp]
        rw [heq]; exact hHt_sm.indicator hm_le_t
      rw [memLp_trim_iff_of_stronglyMeasurable hm_le hite_sm]
      exact (hH_int t).2 (M : ℝ≥0))
  refine ⟨Y, hY_prog, fun t ↦ ?_⟩
  refine (hY_ae t).trans (EventuallyEq.of_eq ?_)
  dsimp [I_op]; congr 1; ext s ω z; by_cases hs : s ≤ t <;> simp [hs]

/-- Canonical globally strongly `ℱ`-progressive version of the scalar parametric compensated
Poisson Volterra integral `t ↦ ∫₀^t ∫_Z 1_{s ≤ t} H(t, s, z) \tilde{N}(ds, dz)`. -/
def volterraCompensatedPoissonIntegralScalar
    (hN : IsFilteredPoissonRandomMeasure ℱ N ν P) (H : ℝ≥0 → ℝ≥0 → Ω → Z → ℝ)
    (hH_sm : StronglyMeasurable[(inferInstance : MeasurableSpace ℝ≥0).prod
        (ℱ.predictable.prod inferInstance)]
      (fun q : ℝ≥0 × ((ℝ≥0 × Ω) × Z) ↦ H q.1 q.2.1.1 q.2.1.2 q.2.2))
    (hH_int : ∀ t : ℝ≥0,
      IsCompensatedPoissonIntegrable ℱ ν P (fun s ω z ↦ if s ≤ t then H t s ω z else 0)) :
    ℝ≥0 → Ω → ℝ :=
  (exists_volterraCompensatedPoissonIntegralScalar hN hH_sm hH_int).choose

/-- `ProbabilityTheory.volterraCompensatedPoissonIntegralScalar` is globally strongly
`ℱ`-progressive. -/
theorem isStronglyProgressive_volterraCompensatedPoissonIntegralScalar
    (hN : IsFilteredPoissonRandomMeasure ℱ N ν P) (H : ℝ≥0 → ℝ≥0 → Ω → Z → ℝ)
    (hH_sm : StronglyMeasurable[(inferInstance : MeasurableSpace ℝ≥0).prod
        (ℱ.predictable.prod inferInstance)]
      (fun q : ℝ≥0 × ((ℝ≥0 × Ω) × Z) ↦ H q.1 q.2.1.1 q.2.1.2 q.2.2))
    (hH_int : ∀ t : ℝ≥0,
      IsCompensatedPoissonIntegrable ℱ ν P (fun s ω z ↦ if s ≤ t then H t s ω z else 0)) :
    IsStronglyProgressive ℱ
      (volterraCompensatedPoissonIntegralScalar hN H hH_sm hH_int) :=
  (exists_volterraCompensatedPoissonIntegralScalar hN hH_sm hH_int).choose_spec.1

/-- At every deterministic time `t : ℝ≥0`,
`ProbabilityTheory.volterraCompensatedPoissonIntegralScalar` agrees `P`-almost surely with
`compensatedPoissonIntegral ℱ N ν P (fun s ω z ↦ if s ≤ t then H t s ω z else 0) t`. -/
theorem volterraCompensatedPoissonIntegralScalar_ae_eq
    (hN : IsFilteredPoissonRandomMeasure ℱ N ν P) (H : ℝ≥0 → ℝ≥0 → Ω → Z → ℝ)
    (hH_sm : StronglyMeasurable[(inferInstance : MeasurableSpace ℝ≥0).prod
        (ℱ.predictable.prod inferInstance)]
      (fun q : ℝ≥0 × ((ℝ≥0 × Ω) × Z) ↦ H q.1 q.2.1.1 q.2.1.2 q.2.2))
    (hH_int : ∀ t : ℝ≥0,
      IsCompensatedPoissonIntegrable ℱ ν P (fun s ω z ↦ if s ≤ t then H t s ω z else 0))
    (t : ℝ≥0) :
    volterraCompensatedPoissonIntegralScalar hN H hH_sm hH_int t =ᵐ[P]
      compensatedPoissonIntegral ℱ N ν P (fun s ω z ↦ if s ≤ t then H t s ω z else 0) t :=
  (exists_volterraCompensatedPoissonIntegralScalar hN hH_sm hH_int).choose_spec.2 t

/-- Canonical globally strongly `ℱ`-progressive version of the vector-valued
(`EuclideanSpace ℝ ι`) parametric compensated Poisson Volterra integral. -/
@[expose] def volterraCompensatedPoissonIntegral
    (hN : IsFilteredPoissonRandomMeasure ℱ N ν P)
    (H : ℝ≥0 → ℝ≥0 → Ω → Z → EuclideanSpace ℝ ι)
    (hH_sm : StronglyMeasurable[(inferInstance : MeasurableSpace ℝ≥0).prod
        (ℱ.predictable.prod inferInstance)]
      (fun q : ℝ≥0 × ((ℝ≥0 × Ω) × Z) ↦ H q.1 q.2.1.1 q.2.1.2 q.2.2))
    (hH_int : ∀ t : ℝ≥0, IsEuclideanCompensatedPoissonIntegrable ℱ ν P
      (fun s ω z ↦ if s ≤ t then H t s ω z else 0))
    (t : ℝ≥0) (ω : Ω) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i ↦
    volterraCompensatedPoissonIntegralScalar hN (fun t' s ω' z ↦ H t' s ω' z i)
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_stronglyMeasurable hH_sm)
      (fun t' ↦ by
        have heq : (fun s ω' z ↦ if s ≤ t' then H t' s ω' z i else 0) =
            fun s ω' z ↦ (if s ≤ t' then H t' s ω' z else 0) i := by
          ext s ω' z; split_ifs <;> simp
        rw [heq]; exact hH_int t' i) t ω

/-- Function-level unfolding lemma for `ProbabilityTheory.volterraCompensatedPoissonIntegral`. -/
lemma volterraCompensatedPoissonIntegral_def
    (hN : IsFilteredPoissonRandomMeasure ℱ N ν P)
    (H : ℝ≥0 → ℝ≥0 → Ω → Z → EuclideanSpace ℝ ι)
    (hH_sm : StronglyMeasurable[(inferInstance : MeasurableSpace ℝ≥0).prod
        (ℱ.predictable.prod inferInstance)]
      (fun q : ℝ≥0 × ((ℝ≥0 × Ω) × Z) ↦ H q.1 q.2.1.1 q.2.1.2 q.2.2))
    (hH_int : ∀ t : ℝ≥0, IsEuclideanCompensatedPoissonIntegrable ℱ ν P
      (fun s ω z ↦ if s ≤ t then H t s ω z else 0)) :
    volterraCompensatedPoissonIntegral hN H hH_sm hH_int = fun t ω ↦
      WithLp.toLp 2 fun i ↦
        volterraCompensatedPoissonIntegralScalar hN (fun t' s ω' z ↦ H t' s ω' z i)
          ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_stronglyMeasurable hH_sm)
          (fun t' ↦ by
            have heq : (fun s ω' z ↦ if s ≤ t' then H t' s ω' z i else 0) =
                fun s ω' z ↦ (if s ≤ t' then H t' s ω' z else 0) i := by
              ext s ω' z; split_ifs <;> simp
            rw [heq]; exact hH_int t' i) t ω := rfl

/-- Coordinatewise evaluation of `ProbabilityTheory.volterraCompensatedPoissonIntegral`. -/
@[simp, grind =]
theorem volterraCompensatedPoissonIntegral_apply
    (hN : IsFilteredPoissonRandomMeasure ℱ N ν P)
    (H : ℝ≥0 → ℝ≥0 → Ω → Z → EuclideanSpace ℝ ι)
    (hH_sm : StronglyMeasurable[(inferInstance : MeasurableSpace ℝ≥0).prod
        (ℱ.predictable.prod inferInstance)]
      (fun q : ℝ≥0 × ((ℝ≥0 × Ω) × Z) ↦ H q.1 q.2.1.1 q.2.1.2 q.2.2))
    (hH_int : ∀ t : ℝ≥0, IsEuclideanCompensatedPoissonIntegrable ℱ ν P
      (fun s ω z ↦ if s ≤ t then H t s ω z else 0))
    (t : ℝ≥0) (ω : Ω) (i : ι) :
    volterraCompensatedPoissonIntegral hN H hH_sm hH_int t ω i =
      volterraCompensatedPoissonIntegralScalar hN (fun t' s ω' z ↦ H t' s ω' z i)
        ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_stronglyMeasurable hH_sm)
        (fun t' ↦ by
          have heq : (fun s ω' z ↦ if s ≤ t' then H t' s ω' z i else 0) =
              fun s ω' z ↦ (if s ≤ t' then H t' s ω' z else 0) i := by
            ext s ω' z; split_ifs <;> simp
          rw [heq]; exact hH_int t' i) t ω := rfl

/-- `ProbabilityTheory.volterraCompensatedPoissonIntegral` is globally strongly `ℱ`-progressive. -/
theorem isStronglyProgressive_volterraCompensatedPoissonIntegral [Finite ι]
    (hN : IsFilteredPoissonRandomMeasure ℱ N ν P)
    (H : ℝ≥0 → ℝ≥0 → Ω → Z → EuclideanSpace ℝ ι)
    (hH_sm : StronglyMeasurable[(inferInstance : MeasurableSpace ℝ≥0).prod
        (ℱ.predictable.prod inferInstance)]
      (fun q : ℝ≥0 × ((ℝ≥0 × Ω) × Z) ↦ H q.1 q.2.1.1 q.2.1.2 q.2.2))
    (hH_int : ∀ t : ℝ≥0, IsEuclideanCompensatedPoissonIntegrable ℱ ν P
      (fun s ω z ↦ if s ≤ t then H t s ω z else 0)) :
    IsStronglyProgressive ℱ (volterraCompensatedPoissonIntegral hN H hH_sm hH_int) := by
  intro T
  let : MeasurableSpace (Set.Iic T × Ω) :=
    (inferInstance : MeasurableSpace (Set.Iic T)).prod (ℱ T)
  exact stronglyMeasurable_euclideanSpace_iff.mpr fun i ↦
    isStronglyProgressive_volterraCompensatedPoissonIntegralScalar hN
      (fun t' s ω' z ↦ H t' s ω' z i)
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_stronglyMeasurable hH_sm)
      (fun t' ↦ by
        have heq : (fun s ω' z ↦ if s ≤ t' then H t' s ω' z i else 0) =
            fun s ω' z ↦ (if s ≤ t' then H t' s ω' z else 0) i := by
          ext s ω' z; split_ifs <;> simp
        rw [heq]; exact hH_int t' i) T

/-- At every deterministic time `t : ℝ≥0`, `ProbabilityTheory.volterraCompensatedPoissonIntegral`
agrees `P`-almost surely with
`euclideanCompensatedPoissonIntegral ℱ N ν P (fun s ω z ↦ if s ≤ t then H t s ω z else 0) t`. -/
theorem volterraCompensatedPoissonIntegral_ae_eq [Finite ι]
    (hN : IsFilteredPoissonRandomMeasure ℱ N ν P)
    (H : ℝ≥0 → ℝ≥0 → Ω → Z → EuclideanSpace ℝ ι)
    (hH_sm : StronglyMeasurable[(inferInstance : MeasurableSpace ℝ≥0).prod
        (ℱ.predictable.prod inferInstance)]
      (fun q : ℝ≥0 × ((ℝ≥0 × Ω) × Z) ↦ H q.1 q.2.1.1 q.2.1.2 q.2.2))
    (hH_int : ∀ t : ℝ≥0, IsEuclideanCompensatedPoissonIntegrable ℱ ν P
      (fun s ω z ↦ if s ≤ t then H t s ω z else 0))
    (t : ℝ≥0) :
    volterraCompensatedPoissonIntegral hN H hH_sm hH_int t =ᵐ[P]
      euclideanCompensatedPoissonIntegral ℱ N ν P
        (fun s ω z ↦ if s ≤ t then H t s ω z else 0) t := by
  filter_upwards [ae_all_iff.mpr fun i : ι ↦
    volterraCompensatedPoissonIntegralScalar_ae_eq hN (fun t' s ω' z ↦ H t' s ω' z i)
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_stronglyMeasurable hH_sm)
      (fun t' ↦ by
        have heq : (fun s ω' z ↦ if s ≤ t' then H t' s ω' z i else 0) =
            fun s ω' z ↦ (if s ≤ t' then H t' s ω' z else 0) i := by
          ext s ω' z; split_ifs <;> simp
        rw [heq]; exact hH_int t' i) t] with ω hω
  ext i
  have hi_eq : (fun s ω' z ↦ if s ≤ t then H t s ω' z i else 0) =
      fun s ω' z ↦ (if s ≤ t then H t s ω' z else 0) i := by
    ext s ω' z; split_ifs <;> simp
  simpa only [volterraCompensatedPoissonIntegral, euclideanCompensatedPoissonIntegral_apply,
    hi_eq] using hω i

end VolterraPoisson

/-! ### Part 3: Domain-authentic witnesses -/

section Witnesses

/-- **Nontrivial parametric Brownian Volterra integral witness.**
On the glued Wiener space with natural filtration, the parametric Volterra kernel
`G(t, s, ω) = (t + 1) * 1_{s ≤ 1}` has strongly progressive Volterra integral `Y` with
second moment `∫ ω, (Y 1 ω)^2 ∂stdWienerInfinitePi = 4 > 0`. -/
theorem exists_nontrivial_volterraItoIntegral_witness :
    ∃ (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ℕ → C(Set.Icc (0 : ℝ) 1, ℝ))))
      (Y : ℝ≥0 → (ℕ → C(Set.Icc (0 : ℝ) 1, ℝ)) → ℝ),
      IsFilteredPreBrownianReal ℱ gluedWienerProcess stdWienerInfinitePi ∧
      IsStronglyProgressive ℱ Y ∧
      ∫ ω, (Y 1 ω) ^ 2 ∂stdWienerInfinitePi = 4 := by
  let P := stdWienerInfinitePi
  let W := gluedWienerProcess
  have hW_sm : ∀ t : ℝ≥0, StronglyMeasurable (W t) :=
    fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
  let ℱ := Filtration.natural W hW_sm
  have hW := isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural hW_sm
  have hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω) :=
    .of_forall continuous_gluedWienerProcess
  let G : ℝ≥0 → ℝ≥0 → (ℕ → C(Set.Icc (0 : ℝ) 1, ℝ)) → ℝ :=
    fun t s _ ↦ if s ≤ 1 then (t : ℝ) + 1 else 0
  have hG_sm : StronglyMeasurable[(inferInstance : MeasurableSpace ℝ≥0).prod ℱ.predictable]
      (fun q : ℝ≥0 × (ℝ≥0 × (ℕ → C(Set.Icc (0 : ℝ) 1, ℝ))) ↦ G q.1 q.2.1 q.2.2) := by
    let : MeasurableSpace (ℝ≥0 × (ℝ≥0 × (ℕ → C(Set.Icc (0 : ℝ) 1, ℝ)))) :=
      (inferInstance : MeasurableSpace ℝ≥0).prod ℱ.predictable
    have hm1 : MeasurableSet {q : ℝ≥0 × (ℝ≥0 × (ℕ → C(Set.Icc (0 : ℝ) 1, ℝ))) | q.2.1 ≤ 1} :=
      (measurableSet_Iic (a := (1 : ℝ≥0))).preimage
        (ℱ.measurable_fst_predictable.comp measurable_snd)
    have hf : StronglyMeasurable (fun q : ℝ≥0 × (ℝ≥0 × (ℕ → C(Set.Icc (0 : ℝ) 1, ℝ))) ↦
        (q.1 : ℝ) + 1) :=
      (NNReal.continuous_coe.measurable.comp measurable_fst).stronglyMeasurable.add
        stronglyMeasurable_const
    have heq : (fun q : ℝ≥0 × (ℝ≥0 × (ℕ → C(Set.Icc (0 : ℝ) 1, ℝ))) ↦ G q.1 q.2.1 q.2.2) =
        {q | q.2.1 ≤ 1}.indicator fun q ↦ (q.1 : ℝ) + 1 := by
      ext q; by_cases hq : q.2.1 ≤ 1 <;> simp [G, hq]
    rw [heq]; exact hf.indicator hm1
  have hG_int (t : ℝ≥0) : BrownianIntegrable ℱ P (fun s ω ↦ if s ≤ t then G t s ω else 0) := by
    have hpred : IsStronglyPredictable ℱ (fun s _ ↦ if s ≤ 1 then (t : ℝ) + 1 else 0) := by
      let : MeasurableSpace (ℝ≥0 × (ℕ → C(Set.Icc (0 : ℝ) 1, ℝ))) := ℱ.predictable
      have hm : MeasurableSet {p : ℝ≥0 × (ℕ → C(Set.Icc (0 : ℝ) 1, ℝ)) | p.1 ≤ 1} :=
        (measurableSet_Iic (a := (1 : ℝ≥0))).preimage ℱ.measurable_fst_predictable
      have heq : Function.uncurry (fun (s : ℝ≥0) (_ : ℕ → C(Set.Icc (0 : ℝ) 1, ℝ)) ↦
          if s ≤ 1 then (t : ℝ) + 1 else 0) =
          {p | p.1 ≤ 1}.indicator fun _ ↦ (t : ℝ) + 1 := by
        ext ⟨s, ω⟩; by_cases hs : s ≤ 1 <;> simp [hs]
      change StronglyMeasurable _; rw [heq]; exact stronglyMeasurable_const.indicator hm
    refine brownianIntegrable_ite_le_of_memLp hpred t ?_
    exact MemLp.of_bound (hpred.mono ℱ.predictable_le_prod).aestronglyMeasurable ((t : ℝ) + 1)
      (.of_forall fun p ↦ by
        dsimp [Function.uncurry]; split_ifs
        · exact (abs_of_nonneg (by positivity : 0 ≤ (t : ℝ) + 1)).le
        · simp only [abs_zero]; positivity)
  refine ⟨ℱ, volterraItoIntegralScalar hW hc G hG_sm hG_int, hW,
    isStronglyProgressive_volterraItoIntegralScalar hW hc G hG_sm hG_int, ?_⟩
  have hae1 := volterraItoIntegralScalar_ae_eq hW hc G hG_sm hG_int 1
  have hsq_eq : ∫ ω, (volterraItoIntegralScalar hW hc G hG_sm hG_int 1 ω) ^ 2 ∂P =
      ∫ ω, (hW.itoIntegral (fun s ω' ↦ if s ≤ 1 then G 1 s ω' else 0) 1 ω) ^ 2 ∂P :=
    integral_congr_ae (hae1.mono fun ω hω ↦ by simp [hω])
  rw [hsq_eq, hW.integral_sq_itoIntegral hc (hG_int 1) 1]
  have hfn : (fun p : ℝ≥0 × (ℕ → C(Set.Icc (0 : ℝ) 1, ℝ)) ↦
      (if p.1 ≤ 1 then G 1 p.1 p.2 else 0) ^ 2) =
      (Set.Iic (1 : ℝ≥0) ×ˢ (Set.univ : Set (ℕ → C(Set.Icc (0 : ℝ) 1, ℝ)))).indicator
        fun _ ↦ (4 : ℝ) := by
    ext ⟨s, ω⟩; by_cases hs : s ≤ 1 <;> simp [G, hs]; norm_num
  rw [hfn, integral_indicator (measurableSet_Iic.prod MeasurableSet.univ), setIntegral_const,
    smul_eq_mul, Measure.real, Measure.prod_prod, measure_univ, mul_one,
    timeMeasure_def, Measure.restrict_apply measurableSet_Iic,
    Set.inter_eq_right.mpr Set.Ioc_subset_Iic_self, ← TauCeti.nnvolume_def, TauCeti.nnvolume_Ioc]
  norm_num

/-- **Strongly progressive non-predictable witness with predictable a.e. version.**
On `Bool` with the filtration jumping from `⊥` before time `1` to `⊤` at time `1`, the adapted
indicator `X(t, ω) = 1_{1 ≤ t ∧ ω = true}` is globally strongly progressive, is not strongly
predictable, and agrees `(timeMeasure T).prod P`-a.e. for every `T : ℝ≥0` with the left-continuous
strongly predictable process `V(t, ω) = 1_{1 < t ∧ ω = true}`. -/
theorem exists_progressive_not_predictable_with_predictable_ae_version :
    ∃ (ℱ : Filtration ℝ≥0 (⊤ : MeasurableSpace Bool)) (P : Measure Bool)
      (X V : ℝ≥0 → Bool → ℝ),
      IsProbabilityMeasure P ∧ IsStronglyProgressive ℱ X ∧ ¬ IsStronglyPredictable ℱ X ∧
      IsStronglyPredictable ℱ V ∧
      ∀ T : ℝ≥0, Function.uncurry V =ᵐ[(TauCeti.Probability.timeMeasure T).prod P]
        Function.uncurry X := by
  let ℱ : Filtration ℝ≥0 (⊤ : MeasurableSpace Bool) :=
    { seq := fun t ↦ if 1 ≤ t then ⊤ else ⊥
      mono' := fun s t hst ↦ by
        dsimp only; split_ifs with h1 h2 h3
        · exact le_rfl
        · exact absurd (h1.trans hst) h2
        · exact bot_le
        · exact le_rfl
      le' := fun t ↦ by split_ifs <;> simp }
  let P : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false
  have hP : IsProbabilityMeasure P := ⟨by
    simp only [P, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one, one_div]
    exact ENNReal.inv_two_add_inv_two⟩
  let X : ℝ≥0 → Bool → ℝ := fun t ω ↦ if 1 ≤ t ∧ ω = true then 1 else 0
  let V : ℝ≥0 → Bool → ℝ := fun t ω ↦ if 1 < t ∧ ω = true then 1 else 0
  have hX_prog : IsStronglyProgressive ℱ X := by
    intro T
    let : MeasurableSpace (Set.Iic T × Bool) :=
      (inferInstance : MeasurableSpace (Set.Iic T)).prod (ℱ T)
    by_cases hT : 1 ≤ T
    · have hFT : ℱ T = ⊤ := ite_eq_left hT
      have hfst_val : Measurable (fun q : Set.Iic T × Bool ↦ (q.1.val : ℝ≥0)) :=
        measurable_subtypeVal.comp (@measurable_fst (Set.Iic T) Bool inferInstance (ℱ T))
      have hm1 : MeasurableSet {q : Set.Iic T × Bool | 1 ≤ q.1.val} :=
        (measurableSet_Ici (a := (1 : ℝ≥0))).preimage hfst_val
      have hm2 : MeasurableSet {q : Set.Iic T × Bool | q.2 = true} := by
        have htop : MeasurableSet[ℱ T] ({true} : Set Bool) := by rw [hFT]; trivial
        exact htop.preimage (@measurable_snd (Set.Iic T) Bool inferInstance (ℱ T))
      have hm : MeasurableSet {q : Set.Iic T × Bool | 1 ≤ q.1.val ∧ q.2 = true} := hm1.inter hm2
      have heq : (fun q : Set.Iic T × Bool ↦ X q.1.val q.2) =
          {q : Set.Iic T × Bool | 1 ≤ q.1.val ∧ q.2 = true}.indicator fun _ ↦ (1 : ℝ) := by
        ext q; by_cases hq : 1 ≤ q.1.val ∧ q.2 = true <;> simp [X, hq]
      rw [heq]; exact stronglyMeasurable_const.indicator hm
    · have heq : (fun q : Set.Iic T × Bool ↦ X q.1.val q.2) = 0 := by
        ext q; have hq : ¬ (1 ≤ q.1.val) := fun h ↦ hT (h.trans q.1.property)
        simp [X, hq]
      rw [heq]; exact stronglyMeasurable_zero
  have hX_not_pred : ¬ IsStronglyPredictable ℱ X := by
    intro hpred
    have hm_set : MeasurableSet[ℱ.predictable] {p : ℝ≥0 × Bool | X p.1 p.2 = 1} :=
      (measurableSet_singleton (1 : ℝ)).preimage hpred.measurable
    have hm_gen : MeasurableSet[MeasurableSpace.generateFrom ℱ.elementarySets]
        {p : ℝ≥0 × Bool | X p.1 p.2 = 1} := by
      rwa [← ℱ.predictable_eq_generateFrom_elementarySets]
    let Sym : (E : Set (ℝ≥0 × Bool)) →
        MeasurableSet[MeasurableSpace.generateFrom ℱ.elementarySets] E → Prop :=
      fun E _ ↦ (1, true) ∈ E ↔ (1, false) ∈ E
    have hsym : Sym {p : ℝ≥0 × Bool | X p.1 p.2 = 1} hm_gen := by
      refine MeasurableSpace.generateFrom_induction ℱ.elementarySets Sym
        (fun E hE ↦ ?_) (by simp [Sym]) (fun _ _ hA ↦ not_congr hA)
        (fun _ _ ih ↦ by simp only [Sym, Set.mem_iUnion]; exact exists_congr fun n ↦ ih n)
        {p : ℝ≥0 × Bool | X p.1 p.2 = 1} hm_gen
      rcases (ℱ.mem_elementarySets_iff.mp hE) with ⟨B, _, rfl⟩ | ⟨a, b, B, hB, rfl⟩
      · simp [Sym]
      · by_cases ha : a < 1
        · have hFa : ℱ a = ⊥ := ite_eq_right (not_le.mpr ha)
          rw [hFa] at hB
          rcases MeasurableSpace.measurableSet_bot_iff.mp hB with rfl | rfl <;> simp [Sym]
        · simp [Sym, ha]
    have h1 : (1, true) ∈ {p : ℝ≥0 × Bool | X p.1 p.2 = 1} := by simp [X]
    have h2 : (1, false) ∈ {p : ℝ≥0 × Bool | X p.1 p.2 = 1} := hsym.mp h1
    simp [X] at h2
  have hV_pred : IsStronglyPredictable ℱ V := by
    let : MeasurableSpace (ℝ≥0 × Bool) := ℱ.predictable
    have hF1 : MeasurableSet[ℱ 1] ({true} : Set Bool) := by
      change MeasurableSet[if 1 ≤ (1 : ℝ≥0) then ⊤ else ⊥] _
      rw [ite_eq_left le_rfl]; trivial
    have hIoi : {p : ℝ≥0 × Bool | 1 < p.1 ∧ p.2 = true} =
        ⋃ n : ℕ, Set.Ioc (1 : ℝ≥0) (1 + ((n : ℝ≥0) + 1)) ×ˢ ({true} : Set Bool) := by
      ext ⟨t, ω⟩
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_prod, Set.mem_Ioc,
        Set.mem_singleton_iff]
      constructor
      · rintro ⟨ht, hω⟩
        obtain ⟨n, hn⟩ := exists_nat_gt (t : ℝ)
        refine ⟨n, ⟨ht, ?_⟩, hω⟩
        exact_mod_cast (show (t : ℝ) ≤ 1 + ((n : ℝ) + 1) by linarith)
      · rintro ⟨n, ⟨ht, _⟩, hω⟩; exact ⟨ht, hω⟩
    have hmV : MeasurableSet[ℱ.predictable] {p : ℝ≥0 × Bool | 1 < p.1 ∧ p.2 = true} := by
      rw [hIoi]
      refine MeasurableSet.iUnion fun n ↦
        ℱ.measurableSet_predictable_of_mem_elementarySets
          (ℱ.Ioc_prod_mem_elementarySets 1 (1 + ((n : ℝ≥0) + 1)) hF1)
    have heq : Function.uncurry V =
        {p : ℝ≥0 × Bool | 1 < p.1 ∧ p.2 = true}.indicator fun _ ↦ (1 : ℝ) := by
      ext ⟨t, ω⟩; by_cases hq : 1 < t ∧ ω = true <;> simp [V, hq]
    change StronglyMeasurable (Function.uncurry V)
    rw [heq]; exact stronglyMeasurable_const.indicator hmV
  refine ⟨ℱ, P, X, V, hP, hX_prog, hX_not_pred, hV_pred, fun T ↦ ?_⟩
  have h1_vol : TauCeti.nnvolume ({1} : Set ℝ≥0) = 0 := by
    have hemb :=
      NNReal.isEmbedding_coe.measurableEmbedding (NNReal.range_coe ▸ measurableSet_Ici)
    rw [TauCeti.nnvolume_def,
      show ({1} : Set ℝ≥0) = ((↑) : ℝ≥0 → ℝ) ⁻¹' {(1 : ℝ)} by ext x; simp,
      Measure.comap_apply _ NNReal.coe_injective
        (fun _ hs ↦ hemb.measurableSet_image.mpr hs) _
        ((measurableSet_singleton (1 : ℝ)).preimage NNReal.continuous_coe.measurable)]
    exact measure_mono_null (Set.image_preimage_subset _ _) Real.volume_singleton
  have h1_null :
      ((TauCeti.Probability.timeMeasure T).prod P) (({1} : Set ℝ≥0) ×ˢ Set.univ) = 0 := by
    rw [Measure.prod_prod, timeMeasure_def, Measure.restrict_apply (measurableSet_singleton 1),
      ← TauCeti.nnvolume_def, measure_mono_null Set.inter_subset_left h1_vol, zero_mul]
  filter_upwards [compl_mem_ae_iff.mpr h1_null] with ⟨t, ω⟩ hp
  have ht1 : t ≠ 1 := fun h ↦ hp ⟨h, trivial⟩
  by_cases hlt : 1 < t
  · simp [V, X, hlt, hlt.le]
  · have hle : ¬ (1 ≤ t) := fun h ↦ ht1 (le_antisymm (not_lt.mp hlt) h)
    simp [V, X, hlt, hle]

end Witnesses

end ProbabilityTheory
