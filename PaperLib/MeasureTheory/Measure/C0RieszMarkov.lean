module

public import PaperLib.MeasureTheory.Measure.SignedRieszMarkov
public import PaperLib.Topology.ContinuousMap.Cocompact.Density
public import TauCeti.MeasureTheory.Integral.RieszMarkovKakutani.Signed

import TauCeti.MeasureTheory.Measure.Regular

/-!
# Signed Riesz–Markov–Kakutani Representation on `C₀(X, ℝ)`

Establishes the signed Riesz–Markov–Kakutani representation theorem for continuous linear
functionals on `C₀(X, ℝ)` over an arbitrary locally compact Hausdorff space `X` equipped with its
Borel `σ`-algebra, without metrizability or compactness assumptions.

## Main declarations

- `MeasureTheory.Measure.innerRegularCompactLTTop_of_regular`,
  `MeasureTheory.c0DualCompactlySupported`,
  `MeasureTheory.bddAbove_image_Icc_c0DualCompactlySupported`,
  `MeasureTheory.isFiniteMeasure_rieszMeasure_posPart`,
  `MeasureTheory.isFiniteMeasure_rieszMeasure_negPart`,
  `MeasureTheory.rieszMeasure_posPart_real_univ_add_negPart_real_univ_le`.
- `MeasureTheory.RadonSignedMeasure.toC0Dual`, `MeasureTheory.RadonSignedMeasure.toC0Dual_apply`,
  `MeasureTheory.RadonSignedMeasure.norm_toC0Dual_le`,
  `MeasureTheory.RadonSignedMeasure.norm_toC0Dual_of_innerRegular`,
  `MeasureTheory.RadonSignedMeasure.exists_isCompact_sdiff_lt_of_isOpen`,
  `MeasureTheory.c0DualToRadonSignedMeasure`, `MeasureTheory.toC0Dual_c0DualToRadonSignedMeasure`,
  `MeasureTheory.c0DualToRadonSignedMeasure_toC0Dual_of_innerRegular`,
  `MeasureTheory.c0DualToRadonSignedMeasure_apply_integral`,
  `MeasureTheory.posPart_c0DualToRadonSignedMeasure_regular`,
  `MeasureTheory.negPart_c0DualToRadonSignedMeasure_regular`,
  `MeasureTheory.c0DualToRadonSignedMeasure_nonneg_iff`.
- `MeasureTheory.exists_c0Dual_dirac_sub_witness`,
  `MeasureTheory.c0DualToRadonSignedMeasure_zero_real`,
  `MeasureTheory.exists_isCompact_sdiff_lt_Ioi_dirac_sub`.

## References

* Stefano Ciaci, *On the transfinite symmetric strong diameter two property*, arXiv:2302.14414
  (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Set Topology CompactlySupportedContinuousMap
open scoped ENNReal NNReal CompactlySupported ZeroAtInfty

namespace MeasureTheory

/-! ### 1. Inner regularity of finite regular measures -/

section RegularInner

variable {X : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]

/-- Every finite regular Borel measure on a Hausdorff space is inner regular for compact sets on
measurable sets. -/
theorem Measure.innerRegularCompactLTTop_of_regular (μ : Measure X) [IsFiniteMeasure μ]
    [μ.Regular] : μ.InnerRegularCompactLTTop := by
  refine ⟨fun A ⟨hA, _⟩ r hr ↦ ?_⟩
  let ε : ℝ≥0∞ := μ A - r; let δ : ℝ≥0∞ := ε / 2
  have hδ0 : δ ≠ 0 := (ENNReal.half_pos (tsub_pos_of_lt hr).ne').ne'
  obtain ⟨V, hAcV, hVo, -, hVlt⟩ := hA.compl.exists_isOpen_sdiff_lt (measure_ne_top μ Aᶜ) hδ0
  obtain ⟨K₀, -, hK₀c, hK₀lt⟩ := Measure.Regular.innerRegular.exists_subset_lt_add
    isCompact_empty isOpen_univ (measure_ne_top μ univ) hδ0
  have hK₀compl : μ K₀ᶜ < δ := by
    rw [compl_eq_univ_sdiff]
    exact measure_sdiff_lt_of_lt_add hK₀c.isClosed.measurableSet.nullMeasurableSet
      (subset_univ K₀) (measure_ne_top μ K₀) hK₀lt
  refine ⟨K₀ \ V, fun x ⟨_, hxV⟩ ↦ not_notMem.mp fun hxA ↦ hxV (hAcV hxA), hK₀c.diff hVo, ?_⟩
  have hdiff_sub : A \ (K₀ \ V) ⊆ K₀ᶜ ∪ (V \ Aᶜ) := fun x ⟨hxA, hxK⟩ ↦ by
    by_cases hxK₀ : x ∈ K₀
    · exact Or.inr ⟨by_contra fun hxV ↦ hxK ⟨hxK₀, hxV⟩, not_notMem.mpr hxA⟩
    · exact Or.inl hxK₀
  have hdiff_lt : μ (A \ (K₀ \ V)) < ε := calc
    μ (A \ (K₀ \ V)) ≤ μ (K₀ᶜ ∪ (V \ Aᶜ)) := measure_mono hdiff_sub
    _ ≤ μ K₀ᶜ + μ (V \ Aᶜ) := measure_union_le _ _
    _ < δ + δ := ENNReal.add_lt_add hK₀compl hVlt
    _ = ε := ENNReal.add_halves ε
  exact lt_of_tsub_lt_tsub_left (le_measure_sdiff.trans_lt hdiff_lt)

end RegularInner

/-! ### 2. Order-bounded restriction and finite regular Jordan parts -/

section OrderBounded

variable {X : Type*} [TopologicalSpace X]

/-- Restrict a continuous linear functional on `C₀(X, ℝ)` to compactly supported continuous
functions via the canonical inclusion `C_c(X, ℝ) → C₀(X, ℝ)`. -/
def c0DualCompactlySupported (φ : StrongDual ℝ C₀(X, ℝ)) : C_c(X, ℝ) →ₗ[ℝ] ℝ :=
  φ.toLinearMap.comp (CompactlySupportedContinuousMap.toZeroAtInftyLinearMap X ℝ ℝ)

/-- Definitional unfolding of `c0DualCompactlySupported`. -/
theorem c0DualCompactlySupported_def (φ : StrongDual ℝ C₀(X, ℝ)) :
    c0DualCompactlySupported φ =
      φ.toLinearMap.comp (CompactlySupportedContinuousMap.toZeroAtInftyLinearMap X ℝ ℝ) := rfl

@[simp, grind =]
theorem c0DualCompactlySupported_apply (φ : StrongDual ℝ C₀(X, ℝ)) (f : C_c(X, ℝ)) :
    c0DualCompactlySupported φ f = φ f.toZeroAtInfty := rfl

/-- Every continuous linear functional on `C₀(X, ℝ)` restricts to an order-bounded linear
functional on `C_c(X, ℝ)`. -/
theorem bddAbove_image_Icc_c0DualCompactlySupported (φ : StrongDual ℝ C₀(X, ℝ))
    (f : C_c(X, ℝ)) : BddAbove (c0DualCompactlySupported φ '' Icc 0 f) := by
  refine ⟨‖φ‖ * ‖f.toZeroAtInfty‖, ?_⟩
  rintro _ ⟨g, ⟨hg0, hgf⟩, rfl⟩
  have hgnorm : ‖g.toZeroAtInfty‖ ≤ ‖f.toZeroAtInfty‖ := by
    rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm,
      BoundedContinuousFunction.norm_le (norm_nonneg f.toZeroAtInfty)]
    intro x; change |g.toZeroAtInfty x| ≤ ‖f.toZeroAtInfty‖
    rw [CompactlySupportedContinuousMap.toZeroAtInfty_apply, abs_of_nonneg (hg0 x)]
    exact (hgf x).trans ((le_abs_self _).trans <| by
      simpa [ZeroAtInftyContinuousMap.toBCF_apply, Real.norm_eq_abs,
        CompactlySupportedContinuousMap.toZeroAtInfty_apply] using
        f.toZeroAtInfty.toBCF.norm_coe_le_norm x)
  calc c0DualCompactlySupported φ g = φ g.toZeroAtInfty := rfl
    _ ≤ ‖φ g.toZeroAtInfty‖ := Real.norm_eq_abs _ ▸ le_abs_self _
    _ ≤ ‖φ‖ * ‖g.toZeroAtInfty‖ := φ.le_opNorm g.toZeroAtInfty
    _ ≤ ‖φ‖ * ‖f.toZeroAtInfty‖ := mul_le_mul_of_nonneg_left hgnorm (norm_nonneg φ)

end OrderBounded

section CompactCutoff

variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]

private lemma exists_cc_eqOn_one_of_isCompact {K : Set X} (hK : IsCompact K) :
    ∃ u : C_c(X, ℝ), Set.EqOn u 1 K ∧ ∀ x, u x ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨L, hLc, hKL⟩ := exists_compact_superset hK
  obtain ⟨u₀, hu₀K, hu₀supp, hu₀Icc⟩ :=
    ZeroAtInftyContinuousMap.exists_eqOn_one_of_isCompact_subset_isOpen hK isOpen_interior hKL
  exact ⟨⟨u₀.toContinuousMap, hLc.of_isClosed_subset isClosed_closure
    (closure_minimal (hu₀supp.trans interior_subset) hLc.isClosed)⟩, hu₀K, hu₀Icc⟩

end CompactCutoff

section FiniteRieszParts

variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [MeasurableSpace X] [BorelSpace X]

private lemma rieszMeasure_posPart_add_negPart_le_of_isCompact (φ : StrongDual ℝ C₀(X, ℝ))
    {K₁ K₂ : Set X} (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂) :
    _root_.RealRMK.rieszMeasure (TauCeti.RealRMK.posPart (c0DualCompactlySupported φ)
        (bddAbove_image_Icc_c0DualCompactlySupported φ)) K₁ +
      _root_.RealRMK.rieszMeasure (TauCeti.RealRMK.negPart (c0DualCompactlySupported φ)
        (bddAbove_image_Icc_c0DualCompactlySupported φ)) K₂ ≤ ENNReal.ofReal ‖φ‖ := by
  let Λ := c0DualCompactlySupported φ; let hΛ := bddAbove_image_Icc_c0DualCompactlySupported φ
  obtain ⟨u, huK, huIcc⟩ := exists_cc_eqOn_one_of_isCompact (hK₁.union hK₂)
  have hu0 : (0 : C_c(X, ℝ)) ≤ u := fun x ↦ (huIcc x).1
  have hp_le := _root_.RealRMK.rieszMeasure_le_of_eq_one (TauCeti.RealRMK.posPart Λ hΛ)
    (fun x ↦ (huIcc x).1) hK₁ (fun x hx ↦ huK (mem_union_left K₂ hx))
  have hn_le := _root_.RealRMK.rieszMeasure_le_of_eq_one (TauCeti.RealRMK.negPart Λ hΛ)
    (fun x ↦ (huIcc x).1) hK₂ (fun x hx ↦ huK (mem_union_right K₁ hx))
  have hsum_le : TauCeti.RealRMK.posPart Λ hΛ u + TauCeti.RealRMK.negPart Λ hΛ u ≤ ‖φ‖ := by
    rw [TauCeti.RealRMK.posPart_apply_of_nonneg hΛ hu0,
      TauCeti.RealRMK.negPart_apply_of_nonneg hΛ hu0]
    have : Nonempty (Icc (0 : C_c(X, ℝ)) u) := ⟨⟨0, le_rfl, hu0⟩⟩
    have hpair (g h : Icc (0 : C_c(X, ℝ)) u) : Λ g.val + (-Λ h.val) ≤ ‖φ‖ := by
      have hnorm : ‖(g.val - h.val).toZeroAtInfty‖ ≤ 1 := by
        rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm,
          BoundedContinuousFunction.norm_le zero_le_one]
        intro x; change |(g.val - h.val).toZeroAtInfty x| ≤ 1
        rw [CompactlySupportedContinuousMap.toZeroAtInfty_apply,
          CompactlySupportedContinuousMap.sub_apply]
        have hg0 : 0 ≤ g.val x := g.property.1 x; have hgu : g.val x ≤ u x := g.property.2 x
        have hh0 : 0 ≤ h.val x := h.property.1 x; have hhu : h.val x ≤ u x := h.property.2 x
        exact abs_le.mpr ⟨by linarith [(huIcc x).2], by linarith [(huIcc x).2]⟩
      calc Λ g.val + (-Λ h.val) = φ (g.val - h.val).toZeroAtInfty := by
            rw [← sub_eq_add_neg, ← map_sub]; rfl
        _ ≤ ‖φ (g.val - h.val).toZeroAtInfty‖ := Real.norm_eq_abs _ ▸ le_abs_self _
        _ ≤ ‖φ‖ * ‖(g.val - h.val).toZeroAtInfty‖ := φ.le_opNorm _
        _ ≤ ‖φ‖ * 1 := mul_le_mul_of_nonneg_left hnorm (norm_nonneg φ)
        _ = ‖φ‖ := mul_one _
    refine le_sub_iff_add_le.mp (ciSup_le fun g ↦ le_sub_iff_add_le.mpr ?_)
    rw [add_comm, ← le_sub_iff_add_le]
    exact ciSup_le fun h ↦ le_sub_iff_add_le.mpr (by rw [add_comm]; exact hpair g h)
  calc _root_.RealRMK.rieszMeasure (TauCeti.RealRMK.posPart Λ hΛ) K₁ +
        _root_.RealRMK.rieszMeasure (TauCeti.RealRMK.negPart Λ hΛ) K₂
      ≤ ENNReal.ofReal (TauCeti.RealRMK.posPart Λ hΛ u) +
          ENNReal.ofReal (TauCeti.RealRMK.negPart Λ hΛ u) := add_le_add hp_le hn_le
    _ = ENNReal.ofReal (TauCeti.RealRMK.posPart Λ hΛ u + TauCeti.RealRMK.negPart Λ hΛ u) :=
        (ENNReal.ofReal_add ((TauCeti.RealRMK.posPart Λ hΛ).map_nonneg hu0)
          ((TauCeti.RealRMK.negPart Λ hΛ).map_nonneg hu0)).symm
    _ ≤ ENNReal.ofReal ‖φ‖ := ENNReal.ofReal_le_ofReal hsum_le

private lemma rieszMeasure_posPart_univ_le (φ : StrongDual ℝ C₀(X, ℝ)) :
    _root_.RealRMK.rieszMeasure (TauCeti.RealRMK.posPart (c0DualCompactlySupported φ)
      (bddAbove_image_Icc_c0DualCompactlySupported φ)) Set.univ ≤ ENNReal.ofReal ‖φ‖ := by
  rw [isOpen_univ.measure_eq_iSup_isCompact]
  exact iSup₂_le fun K _ ↦ iSup_le fun hK ↦ by
    simpa only [measure_empty, add_zero] using
      rieszMeasure_posPart_add_negPart_le_of_isCompact φ hK isCompact_empty

private lemma rieszMeasure_negPart_univ_le (φ : StrongDual ℝ C₀(X, ℝ)) :
    _root_.RealRMK.rieszMeasure (TauCeti.RealRMK.negPart (c0DualCompactlySupported φ)
      (bddAbove_image_Icc_c0DualCompactlySupported φ)) Set.univ ≤ ENNReal.ofReal ‖φ‖ := by
  rw [isOpen_univ.measure_eq_iSup_isCompact]
  exact iSup₂_le fun K _ ↦ iSup_le fun hK ↦ by
    simpa only [measure_empty, zero_add] using
      rieszMeasure_posPart_add_negPart_le_of_isCompact φ isCompact_empty hK

/-- The positive Riesz measure associated to `φ : StrongDual ℝ C₀(X, ℝ)` is finite. -/
theorem isFiniteMeasure_rieszMeasure_posPart (φ : StrongDual ℝ C₀(X, ℝ)) :
    IsFiniteMeasure (_root_.RealRMK.rieszMeasure (TauCeti.RealRMK.posPart
      (c0DualCompactlySupported φ) (bddAbove_image_Icc_c0DualCompactlySupported φ))) :=
  ⟨(rieszMeasure_posPart_univ_le φ).trans_lt ENNReal.ofReal_lt_top⟩

/-- The negative Riesz measure associated to `φ : StrongDual ℝ C₀(X, ℝ)` is finite. -/
theorem isFiniteMeasure_rieszMeasure_negPart (φ : StrongDual ℝ C₀(X, ℝ)) :
    IsFiniteMeasure (_root_.RealRMK.rieszMeasure (TauCeti.RealRMK.negPart
      (c0DualCompactlySupported φ) (bddAbove_image_Icc_c0DualCompactlySupported φ))) :=
  ⟨(rieszMeasure_negPart_univ_le φ).trans_lt ENNReal.ofReal_lt_top⟩

/-- Total mass bound: the positive and negative Riesz measures associated to
`φ : StrongDual ℝ C₀(X, ℝ)` satisfy `μ⁺(X) + μ⁻(X) ≤ ‖φ‖`. -/
theorem rieszMeasure_posPart_real_univ_add_negPart_real_univ_le (φ : StrongDual ℝ C₀(X, ℝ)) :
    (_root_.RealRMK.rieszMeasure (TauCeti.RealRMK.posPart (c0DualCompactlySupported φ)
      (bddAbove_image_Icc_c0DualCompactlySupported φ))).real Set.univ +
      (_root_.RealRMK.rieszMeasure (TauCeti.RealRMK.negPart (c0DualCompactlySupported φ)
        (bddAbove_image_Icc_c0DualCompactlySupported φ))).real Set.univ ≤ ‖φ‖ := by
  let μp := _root_.RealRMK.rieszMeasure (TauCeti.RealRMK.posPart (c0DualCompactlySupported φ)
    (bddAbove_image_Icc_c0DualCompactlySupported φ))
  let μn := _root_.RealRMK.rieszMeasure (TauCeti.RealRMK.negPart (c0DualCompactlySupported φ)
    (bddAbove_image_Icc_c0DualCompactlySupported φ))
  have hfp := isFiniteMeasure_rieszMeasure_posPart φ
  have hfn := isFiniteMeasure_rieszMeasure_negPart φ
  have hle_enn : μp Set.univ + μn Set.univ ≤ ENNReal.ofReal ‖φ‖ := by
    by_cases hp0 : μp Set.univ = 0
    · rw [hp0, zero_add]; exact rieszMeasure_negPart_univ_le φ
    · by_cases hn0 : μn Set.univ = 0
      · rw [hn0, add_zero]; exact rieszMeasure_posPart_univ_le φ
      · refine le_of_forall_lt fun r hr ↦ ?_
        obtain ⟨a, ha, b, hb, hrab⟩ := ENNReal.exists_lt_add_of_lt_add hr hp0 hn0
        obtain ⟨K₁, -, hK₁c, hK₁⟩ := isOpen_univ.exists_lt_isCompact ha
        obtain ⟨K₂, -, hK₂c, hK₂⟩ := isOpen_univ.exists_lt_isCompact hb
        calc r < a + b := hrab
          _ ≤ μp K₁ + μn K₂ := add_le_add hK₁.le hK₂.le
          _ ≤ ENNReal.ofReal ‖φ‖ := rieszMeasure_posPart_add_negPart_le_of_isCompact φ hK₁c hK₂c
  rw [measureReal_def, measureReal_def,
    ← ENNReal.toReal_add (measure_ne_top μp univ) (measure_ne_top μn univ),
    ← ENNReal.toReal_ofReal (norm_nonneg φ)]
  exact ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne hle_enn

end FiniteRieszParts

/-! ### 3. Signed Radon representation on `C₀(X, ℝ)` -/

section DualPairing

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Continuous linear map sending a `RadonSignedMeasure X` to the continuous dual functional
`f ↦ ∫ f dμ⁺ - ∫ f dμ⁻` on `C₀(X, ℝ)`. -/
def RadonSignedMeasure.toC0Dual : RadonSignedMeasure X →L[ℝ] StrongDual ℝ C₀(X, ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun μ ↦ μ.toSignedMeasure.toC0DualCLM
      map_add' := fun μ ν ↦ by rw [RadonSignedMeasure.toSignedMeasure_add, map_add]
      map_smul' := fun c μ ↦ by rw [RadonSignedMeasure.toSignedMeasure_smul, map_smul]; rfl }
    1 fun μ ↦ by
      rw [one_mul, RadonSignedMeasure.norm_def]; exact μ.toSignedMeasure.norm_toC0DualCLM_le

/-- Definitional unfolding of `RadonSignedMeasure.toC0Dual`. -/
theorem RadonSignedMeasure.toC0Dual_def (μ : RadonSignedMeasure X) :
    μ.toC0Dual = μ.toSignedMeasure.toC0DualCLM := rfl

@[grind =]
theorem RadonSignedMeasure.toC0Dual_apply (μ : RadonSignedMeasure X) (f : C₀(X, ℝ)) :
    μ.toC0Dual f =
      ∫ x, f x ∂μ.toSignedMeasure.toJordanDecomposition.posPart -
        ∫ x, f x ∂μ.toSignedMeasure.toJordanDecomposition.negPart := by
  rw [toC0Dual_def, SignedMeasure.toC0DualCLM_apply]

/-- Operator norm bound `‖μ.toC0Dual‖ ≤ ‖μ‖` for every `RadonSignedMeasure X`. -/
theorem RadonSignedMeasure.norm_toC0Dual_le (μ : RadonSignedMeasure X) : ‖μ.toC0Dual‖ ≤ ‖μ‖ := by
  rw [toC0Dual_def, RadonSignedMeasure.norm_def]; exact μ.toSignedMeasure.norm_toC0DualCLM_le

@[simp]
theorem RadonSignedMeasure.toC0Dual_ofMeasure (ρ : Measure X) [IsFiniteMeasure ρ] (f : C₀(X, ℝ)) :
    (RadonSignedMeasure.ofMeasure ρ).toC0Dual f = ∫ x, f x ∂ρ := by
  have hjd : ρ.toSignedMeasure.toJordanDecomposition =
      ⟨ρ, 0, Measure.MutuallySingular.zero_right⟩ :=
    SignedMeasure.toJordanDecomposition_eq (by simp [JordanDecomposition.toSignedMeasure])
  rw [toC0Dual_apply, ofMeasure_def, toSignedMeasure_ofSignedMeasure, hjd]; simp

end DualPairing

section DualPairingRegular

variable {X : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]

@[simp]
theorem RadonSignedMeasure.toC0Dual_dirac (x : X) (f : C₀(X, ℝ)) :
    (RadonSignedMeasure.dirac x).toC0Dual f = f x := by
  rw [dirac_def, toC0Dual_ofMeasure, integral_dirac]

/-- Helper for total variation inner regularity on open sets: when both Jordan parts of `μ` are
inner regular for compact sets on finite-measure sets, any open set `U` contains a compact subset
`K` whose complement in `U` has arbitrarily small total variation `|μ|(U \ K)`. -/
theorem RadonSignedMeasure.exists_isCompact_sdiff_lt_of_isOpen (μ : RadonSignedMeasure X)
    [μ.toSignedMeasure.toJordanDecomposition.posPart.InnerRegularCompactLTTop]
    [μ.toSignedMeasure.toJordanDecomposition.negPart.InnerRegularCompactLTTop]
    {U : Set X} (hU : IsOpen U) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ K, K ⊆ U ∧ IsCompact K ∧ μ.toSignedMeasure.totalVariation (U \ K) < ε := by
  rcases eq_or_ne ε ⊤ with rfl | hε_top
  · exact ⟨∅, empty_subset U, isCompact_empty, measure_lt_top _ _⟩
  let j := μ.toSignedMeasure.toJordanDecomposition
  have hε₂ : ε / 2 ≠ 0 := (ENNReal.half_pos hε).ne'
  obtain ⟨K₁, hK₁U, hK₁c, hK₁μ⟩ :=
    hU.measurableSet.exists_isCompact_sdiff_lt (measure_ne_top j.posPart U) hε₂
  obtain ⟨K₂, hK₂U, hK₂c, hK₂μ⟩ :=
    hU.measurableSet.exists_isCompact_sdiff_lt (measure_ne_top j.negPart U) hε₂
  refine ⟨K₁ ∪ K₂, union_subset hK₁U hK₂U, hK₁c.union hK₂c, ?_⟩
  rw [SignedMeasure.totalVariation, _root_.add_apply]
  calc j.posPart (U \ (K₁ ∪ K₂)) + j.negPart (U \ (K₁ ∪ K₂))
      ≤ j.posPart (U \ K₁) + j.negPart (U \ K₂) :=
        add_le_add (measure_mono (sdiff_subset_sdiff_right subset_union_left))
          (measure_mono (sdiff_subset_sdiff_right subset_union_right))
    _ < ε / 2 + ε / 2 := ENNReal.add_lt_add hK₁μ hK₂μ
    _ = ε := ENNReal.add_halves ε

private lemma variation_regular_of_parts {μ : RadonSignedMeasure X}
    (hp : μ.toSignedMeasure.toJordanDecomposition.posPart.Regular)
    (hn : μ.toSignedMeasure.toJordanDecomposition.negPart.Regular) :
    μ.toSignedMeasure.variation.Regular := by
  have hp_ir := Measure.innerRegularCompactLTTop_of_regular
    μ.toSignedMeasure.toJordanDecomposition.posPart
  have hn_ir := Measure.innerRegularCompactLTTop_of_regular
    μ.toSignedMeasure.toJordanDecomposition.negPart
  rw [← SignedMeasure.totalVariation_eq_variation, SignedMeasure.totalVariation]
  exact ⟨fun _ hU _ hr ↦ Measure.InnerRegular.innerRegular hU.measurableSet _ hr⟩

private lemma innerRegular_parts_of_variation_regular {σ : SignedMeasure X}
    (hσ : σ.variation.Regular) :
    σ.toJordanDecomposition.posPart.InnerRegularCompactLTTop ∧
      σ.toJordanDecomposition.negPart.InnerRegularCompactLTTop := by
  have hv : σ.toJordanDecomposition.posPart + σ.toJordanDecomposition.negPart = σ.variation :=
    SignedMeasure.totalVariation_eq_variation σ
  have hp_ac := Measure.absolutelyContinuous_of_le (hv ▸ Measure.le_add_right le_rfl)
  have hn_ac := Measure.absolutelyContinuous_of_le (hv ▸ Measure.le_add_left le_rfl)
  exact ⟨hp_ac.innerRegularCompactLTTop, hn_ac.innerRegularCompactLTTop⟩

end DualPairingRegular

section MeasureEqHelpers

private lemma eq_of_real_le_of_real_univ_eq {X : Type*} [MeasurableSpace X]
    {ν ρ : Measure X} [IsFiniteMeasure ν] [IsFiniteMeasure ρ]
    (hle : ∀ A, MeasurableSet A → ν.real A ≤ ρ.real A)
    (huniv : ν.real Set.univ = ρ.real Set.univ) : ν = ρ := by
  ext A hA
  have h1 : ν.real A + ν.real Aᶜ = ν.real Set.univ := by
    rw [← measureReal_union disjoint_compl_right hA.compl, union_compl_self]
  have h2 : ρ.real A + ρ.real Aᶜ = ρ.real Set.univ := by
    rw [← measureReal_union disjoint_compl_right hA.compl, union_compl_self]
  have hA_eq : ν.real A = ρ.real A := by linarith [hle A hA, hle Aᶜ hA.compl]
  rwa [← measureReal_eq_measureReal_iff]

private lemma jordan_of_toC0Dual_eq_of_mass_le {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] {μp μn : Measure X} [IsFiniteMeasure μp] [IsFiniteMeasure μn]
    {φ : StrongDual ℝ C₀(X, ℝ)}
    (hdual : (RadonSignedMeasure.ofMeasure μp - RadonSignedMeasure.ofMeasure μn).toC0Dual = φ)
    (hmass : μp.real Set.univ + μn.real Set.univ ≤ ‖φ‖) :
    let μ := RadonSignedMeasure.ofMeasure μp - RadonSignedMeasure.ofMeasure μn
    μ.toSignedMeasure.toJordanDecomposition.posPart = μp ∧
      μ.toSignedMeasure.toJordanDecomposition.negPart = μn ∧ ‖μ‖ = ‖φ‖ := by
  let μ := RadonSignedMeasure.ofMeasure μp - RadonSignedMeasure.ofMeasure μn
  let j := μ.toSignedMeasure.toJordanDecomposition
  have hj_pos_le : μ.posPart ≤ RadonSignedMeasure.ofMeasure μp :=
    RadonSignedMeasure.posPart_le_of_le (RadonSignedMeasure.ofMeasure_nonneg μp)
      (sub_le_self _ (RadonSignedMeasure.ofMeasure_nonneg μn))
  have hj_neg_le : μ.negPart ≤ RadonSignedMeasure.ofMeasure μn := by
    rw [RadonSignedMeasure.negPart_eq_neg_sup_zero, RadonSignedMeasure.sup_zero_eq_posPart]
    have hneg_le : -μ ≤ RadonSignedMeasure.ofMeasure μn := by
      change -(RadonSignedMeasure.ofMeasure μp - RadonSignedMeasure.ofMeasure μn) ≤ _
      rw [neg_sub]; exact sub_le_self _ (RadonSignedMeasure.ofMeasure_nonneg μp)
    exact RadonSignedMeasure.posPart_le_of_le (RadonSignedMeasure.ofMeasure_nonneg μn) hneg_le
  have hpos_le (A : Set X) (hA : MeasurableSet A) : j.posPart.real A ≤ μp.real A := by
    simpa [RadonSignedMeasure.posPart_def, RadonSignedMeasure.ofMeasure_apply hA] using
      RadonSignedMeasure.le_iff.mp hj_pos_le A hA
  have hneg_le (A : Set X) (hA : MeasurableSet A) : j.negPart.real A ≤ μn.real A := by
    simpa [RadonSignedMeasure.negPart_def, RadonSignedMeasure.ofMeasure_apply hA] using
      RadonSignedMeasure.le_iff.mp hj_neg_le A hA
  have hnorm_ge : ‖φ‖ ≤ ‖μ‖ := hdual ▸ RadonSignedMeasure.norm_toC0Dual_le μ
  have hnorm_eq : ‖μ‖ = j.posPart.real Set.univ + j.negPart.real Set.univ := by
    rw [RadonSignedMeasure.norm_def, SignedMeasure.radonNorm_def, SignedMeasure.totalVariation,
      measureReal_add_apply]
  refine ⟨eq_of_real_le_of_real_univ_eq hpos_le (by
      linarith [hpos_le Set.univ MeasurableSet.univ, hneg_le Set.univ MeasurableSet.univ]),
    eq_of_real_le_of_real_univ_eq hneg_le (by
      linarith [hpos_le Set.univ MeasurableSet.univ, hneg_le Set.univ MeasurableSet.univ]),
    by linarith [hpos_le Set.univ MeasurableSet.univ, hneg_le Set.univ MeasurableSet.univ]⟩

end MeasureEqHelpers

section Representation

variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [MeasurableSpace X] [BorelSpace X]

/-- Exact operator norm identity `‖μ.toC0Dual‖ = ‖μ‖` when both Jordan parts of `μ` are inner
regular for compact sets on finite-measure sets. -/
theorem RadonSignedMeasure.norm_toC0Dual_of_innerRegular (μ : RadonSignedMeasure X)
    [μ.toSignedMeasure.toJordanDecomposition.posPart.InnerRegularCompactLTTop]
    [μ.toSignedMeasure.toJordanDecomposition.negPart.InnerRegularCompactLTTop] :
    ‖μ.toC0Dual‖ = ‖μ‖ := by
  rw [toC0Dual_def, norm_def, μ.toSignedMeasure.norm_toC0DualCLM]

private lemma rieszSub_props (φ : StrongDual ℝ C₀(X, ℝ)) :
    let μ := @RadonSignedMeasure.ofMeasure X _ (_root_.RealRMK.rieszMeasure
        (TauCeti.RealRMK.posPart (c0DualCompactlySupported φ)
          (bddAbove_image_Icc_c0DualCompactlySupported φ)))
        (isFiniteMeasure_rieszMeasure_posPart φ) -
      @RadonSignedMeasure.ofMeasure X _ (_root_.RealRMK.rieszMeasure (TauCeti.RealRMK.negPart
        (c0DualCompactlySupported φ) (bddAbove_image_Icc_c0DualCompactlySupported φ)))
        (isFiniteMeasure_rieszMeasure_negPart φ)
    μ.toC0Dual = φ ∧
      μ.toSignedMeasure.toJordanDecomposition.posPart = _root_.RealRMK.rieszMeasure
        (TauCeti.RealRMK.posPart (c0DualCompactlySupported φ)
          (bddAbove_image_Icc_c0DualCompactlySupported φ)) ∧
      μ.toSignedMeasure.toJordanDecomposition.negPart = _root_.RealRMK.rieszMeasure
        (TauCeti.RealRMK.negPart (c0DualCompactlySupported φ)
          (bddAbove_image_Icc_c0DualCompactlySupported φ)) ∧
      ‖μ‖ = ‖φ‖ ∧ μ.toSignedMeasure.variation.Regular := by
  let Λ := c0DualCompactlySupported φ; let hΛ := bddAbove_image_Icc_c0DualCompactlySupported φ
  let μp := _root_.RealRMK.rieszMeasure (TauCeti.RealRMK.posPart Λ hΛ)
  let μn := _root_.RealRMK.rieszMeasure (TauCeti.RealRMK.negPart Λ hΛ)
  have hfp := isFiniteMeasure_rieszMeasure_posPart φ
  have hfn := isFiniteMeasure_rieszMeasure_negPart φ
  let μ : RadonSignedMeasure X := RadonSignedMeasure.ofMeasure μp - RadonSignedMeasure.ofMeasure μn
  have hdual : μ.toC0Dual = φ := by
    ext f
    refine congrFun ((CompactlySupportedContinuousMap.denseRange_toZeroAtInfty (X := X)
      (E := ℝ)).equalizer μ.toC0Dual.continuous φ.continuous (funext fun g ↦ ?_)) f
    change μ.toC0Dual g.toZeroAtInfty = φ g.toZeroAtInfty
    rw [map_sub, _root_.sub_apply, RadonSignedMeasure.toC0Dual_ofMeasure,
      RadonSignedMeasure.toC0Dual_ofMeasure]
    simp_rw [CompactlySupportedContinuousMap.toZeroAtInfty_apply]
    rw [TauCeti.RealRMK.integral_rieszMeasure_posPart_sub_integral_rieszMeasure_negPart]; rfl
  obtain ⟨hp, hn, hnorm⟩ := jordan_of_toC0Dual_eq_of_mass_le hdual
    (rieszMeasure_posPart_real_univ_add_negPart_real_univ_le φ)
  exact ⟨hdual, hp, hn, hnorm,
    variation_regular_of_parts (by rw [hp]; infer_instance) (by rw [hn]; infer_instance)⟩

private lemma eq_of_toC0Dual_eq_of_variation_regular {μ ν : RadonSignedMeasure X}
    (hμ : μ.toSignedMeasure.variation.Regular) (hν : ν.toSignedMeasure.variation.Regular)
    (h : μ.toC0Dual = ν.toC0Dual) : μ = ν := by
  obtain ⟨_, _⟩ := innerRegular_parts_of_variation_regular hμ
  obtain ⟨_, _⟩ := innerRegular_parts_of_variation_regular hν
  exact RadonSignedMeasure.ext (SignedMeasure.toC0DualCLM_injective h)

/-- **Signed Riesz–Markov–Kakutani Representation on `C₀(X, ℝ)`**: on any locally compact
Hausdorff space `X` equipped with its Borel `σ`-algebra, every continuous linear functional
`φ : StrongDual ℝ C₀(X, ℝ)` is represented isometrically by a finite signed Borel measure
`c0DualToRadonSignedMeasure φ` with regular Jordan parts. -/
def c0DualToRadonSignedMeasure : StrongDual ℝ C₀(X, ℝ) →ₗᵢ[ℝ] RadonSignedMeasure X where
  toFun φ :=
    @RadonSignedMeasure.ofMeasure X _ (_root_.RealRMK.rieszMeasure (TauCeti.RealRMK.posPart
        (c0DualCompactlySupported φ) (bddAbove_image_Icc_c0DualCompactlySupported φ)))
        (isFiniteMeasure_rieszMeasure_posPart φ) -
      @RadonSignedMeasure.ofMeasure X _ (_root_.RealRMK.rieszMeasure (TauCeti.RealRMK.negPart
        (c0DualCompactlySupported φ) (bddAbove_image_Icc_c0DualCompactlySupported φ)))
        (isFiniteMeasure_rieszMeasure_negPart φ)
  map_add' φ₁ φ₂ := by
    refine eq_of_toC0Dual_eq_of_variation_regular (rieszSub_props (φ₁ + φ₂)).2.2.2.2 ?_ ?_
    · have := (rieszSub_props φ₁).2.2.2.2; have := (rieszSub_props φ₂).2.2.2.2
      exact (Measure.absolutelyContinuous_of_le VectorMeasure.variation_add_le).regular
    · rw [map_add, (rieszSub_props (φ₁ + φ₂)).1, (rieszSub_props φ₁).1, (rieszSub_props φ₂).1]
  map_smul' c φ := by
    refine eq_of_toC0Dual_eq_of_variation_regular (rieszSub_props (c • φ)).2.2.2.2 ?_ ?_
    · have := (rieszSub_props φ).2.2.2.2
      change (c • _ : SignedMeasure X).variation.Regular
      rw [VectorMeasure.variation_smul]; infer_instance
    · rw [map_smul, (rieszSub_props (c • φ)).1, (rieszSub_props φ).1]; rfl
  norm_map' φ := by exact (rieszSub_props φ).2.2.2.1

/-- Definitional unfolding of `c0DualToRadonSignedMeasure`. -/
theorem c0DualToRadonSignedMeasure_def (φ : StrongDual ℝ C₀(X, ℝ)) :
    c0DualToRadonSignedMeasure φ =
      @RadonSignedMeasure.ofMeasure X _ (_root_.RealRMK.rieszMeasure (TauCeti.RealRMK.posPart
          (c0DualCompactlySupported φ) (bddAbove_image_Icc_c0DualCompactlySupported φ)))
          (isFiniteMeasure_rieszMeasure_posPart φ) -
        @RadonSignedMeasure.ofMeasure X _ (_root_.RealRMK.rieszMeasure (TauCeti.RealRMK.negPart
          (c0DualCompactlySupported φ) (bddAbove_image_Icc_c0DualCompactlySupported φ)))
          (isFiniteMeasure_rieszMeasure_negPart φ) := by
  rw [c0DualToRadonSignedMeasure]; rfl

@[simp]
theorem toC0Dual_c0DualToRadonSignedMeasure (φ : StrongDual ℝ C₀(X, ℝ)) :
    (c0DualToRadonSignedMeasure φ).toC0Dual = φ := by
  rw [c0DualToRadonSignedMeasure_def]; exact (rieszSub_props φ).1

/-- Positive Jordan part of `c0DualToRadonSignedMeasure φ` is regular. -/
theorem posPart_c0DualToRadonSignedMeasure_regular (φ : StrongDual ℝ C₀(X, ℝ)) :
    (c0DualToRadonSignedMeasure φ).toSignedMeasure.toJordanDecomposition.posPart.Regular := by
  rw [c0DualToRadonSignedMeasure_def, (rieszSub_props φ).2.1]; infer_instance

/-- Negative Jordan part of `c0DualToRadonSignedMeasure φ` is regular. -/
theorem negPart_c0DualToRadonSignedMeasure_regular (φ : StrongDual ℝ C₀(X, ℝ)) :
    (c0DualToRadonSignedMeasure φ).toSignedMeasure.toJordanDecomposition.negPart.Regular := by
  rw [c0DualToRadonSignedMeasure_def, (rieszSub_props φ).2.2.1]; infer_instance

@[simp]
theorem c0DualToRadonSignedMeasure_toC0Dual_of_innerRegular (μ : RadonSignedMeasure X)
    [μ.toSignedMeasure.toJordanDecomposition.posPart.InnerRegularCompactLTTop]
    [μ.toSignedMeasure.toJordanDecomposition.negPart.InnerRegularCompactLTTop] :
    c0DualToRadonSignedMeasure μ.toC0Dual = μ := by
  have := posPart_c0DualToRadonSignedMeasure_regular μ.toC0Dual
  have := negPart_c0DualToRadonSignedMeasure_regular μ.toC0Dual
  have := Measure.innerRegularCompactLTTop_of_regular
    (c0DualToRadonSignedMeasure μ.toC0Dual).toSignedMeasure.toJordanDecomposition.posPart
  have := Measure.innerRegularCompactLTTop_of_regular
    (c0DualToRadonSignedMeasure μ.toC0Dual).toSignedMeasure.toJordanDecomposition.negPart
  exact RadonSignedMeasure.ext (SignedMeasure.toC0DualCLM_injective
    (toC0Dual_c0DualToRadonSignedMeasure μ.toC0Dual))

/-- Integral representation formula for `c0DualToRadonSignedMeasure φ`. -/
theorem c0DualToRadonSignedMeasure_apply_integral (φ : StrongDual ℝ C₀(X, ℝ)) (f : C₀(X, ℝ)) :
    φ f =
      ∫ x, f x ∂(c0DualToRadonSignedMeasure φ).toSignedMeasure.toJordanDecomposition.posPart -
        ∫ x, f x ∂(c0DualToRadonSignedMeasure φ).toSignedMeasure.toJordanDecomposition.negPart := by
  have h := congrArg (fun L : StrongDual ℝ C₀(X, ℝ) ↦ L f)
    (toC0Dual_c0DualToRadonSignedMeasure φ)
  rw [RadonSignedMeasure.toC0Dual_apply] at h; exact h.symm

/-- Positivity characterization: `c0DualToRadonSignedMeasure φ` is nonnegative if and only if
`φ` takes nonnegative values on nonnegative functions in `C₀(X, ℝ)`. -/
theorem c0DualToRadonSignedMeasure_nonneg_iff (φ : StrongDual ℝ C₀(X, ℝ)) :
    0 ≤ c0DualToRadonSignedMeasure φ ↔ ∀ f : C₀(X, ℝ), (∀ x, 0 ≤ f x) → 0 ≤ φ f := by
  refine ⟨fun hμ f hf ↦ ?_, fun hφ ↦ ?_⟩
  · rw [c0DualToRadonSignedMeasure_apply_integral φ f,
      RadonSignedMeasure.negPart_eq_zero_of_nonneg hμ, integral_zero_measure, sub_zero]
    exact integral_nonneg hf
  · let Λ := c0DualCompactlySupported φ; let hΛ := bddAbove_image_Icc_c0DualCompactlySupported φ
    have hΛnn : ∀ g : C_c(X, ℝ), 0 ≤ g → 0 ≤ Λ g := fun g hg ↦
      c0DualCompactlySupported_apply φ g ▸ hφ g.toZeroAtInfty fun x ↦
        (CompactlySupportedContinuousMap.toZeroAtInfty_apply g x).symm ▸ hg x
    have hneg0 : TauCeti.RealRMK.negPart Λ hΛ = 0 := by
      ext g; change TauCeti.RealRMK.negPart Λ hΛ g = 0
      rw [TauCeti.RealRMK.negPart_apply, sub_eq_zero]
      have hpos_le (f : C_c(X, ℝ)) (hf : 0 ≤ f) : TauCeti.RealRMK.posPart Λ hΛ f = Λ f :=
        le_antisymm (TauCeti.RealRMK.posPart_apply_le hΛ hf fun u _ huf ↦ by
          have hd := hΛnn (f - u) (sub_nonneg.mpr huf); rw [map_sub] at hd; linarith)
          (TauCeti.RealRMK.apply_le_posPart_apply hΛ hf le_rfl)
      rw [← CompactlySupportedContinuousMap.nnrealPart_sub_nnrealPart_neg g, map_sub, map_sub,
        hpos_le _ CompactlySupportedContinuousMap.toReal_nonneg,
        hpos_le _ CompactlySupportedContinuousMap.toReal_nonneg]
    have hμn0 : _root_.RealRMK.rieszMeasure (TauCeti.RealRMK.negPart Λ hΛ) = 0 :=
      Measure.ext_of_integral_eq_on_compactlySupported fun g ↦ by
        rw [_root_.RealRMK.integral_rieszMeasure, hneg0, _root_.zero_apply, integral_zero_measure]
    have hfp := isFiniteMeasure_rieszMeasure_posPart φ
    have hfn := isFiniteMeasure_rieszMeasure_negPart φ
    have hsub0 : @RadonSignedMeasure.ofMeasure X _
        (_root_.RealRMK.rieszMeasure (TauCeti.RealRMK.negPart Λ hΛ)) hfn = 0 := by
      ext s hs; rw [RadonSignedMeasure.coe_toSignedMeasure, RadonSignedMeasure.coe_toSignedMeasure,
        RadonSignedMeasure.ofMeasure_apply hs, hμn0]; simp
    rw [c0DualToRadonSignedMeasure_def, hsub0, sub_zero]
    exact RadonSignedMeasure.ofMeasure_nonneg _

end Representation

/-! ### 4. Concrete witnesses on `ℝ` -/

section Witnesses

/-- Positive and negative witness on `ℝ`: `f ↦ f 0 - f 1` on `C₀(ℝ, ℝ)` has norm `2`, represents
`RadonSignedMeasure.dirac 0 - RadonSignedMeasure.dirac 1`, and fails nonnegativity. -/
theorem exists_c0Dual_dirac_sub_witness :
    ∃ φ : StrongDual ℝ C₀(ℝ, ℝ), (∀ f : C₀(ℝ, ℝ), φ f = f 0 - f 1) ∧ ‖φ‖ = 2 ∧
      c0DualToRadonSignedMeasure φ =
        RadonSignedMeasure.dirac (0 : ℝ) - RadonSignedMeasure.dirac (1 : ℝ) ∧
      ¬ (0 ≤ c0DualToRadonSignedMeasure φ) := by
  let μ : RadonSignedMeasure ℝ :=
    RadonSignedMeasure.dirac (0 : ℝ) - RadonSignedMeasure.dirac (1 : ℝ)
  have hms : Measure.dirac (0 : ℝ) ⟂ₘ Measure.dirac (1 : ℝ) :=
    ⟨{(0 : ℝ)}ᶜ, (measurableSet_singleton 0).compl, by simp, by simp⟩
  have hjd : μ.toSignedMeasure.toJordanDecomposition = ⟨Measure.dirac 0, Measure.dirac 1, hms⟩ :=
    SignedMeasure.toJordanDecomposition_eq (by
      simp [μ, RadonSignedMeasure.dirac_def, RadonSignedMeasure.ofMeasure_def,
        JordanDecomposition.toSignedMeasure])
  have hp_ir : μ.toSignedMeasure.toJordanDecomposition.posPart.InnerRegularCompactLTTop := by
    rw [hjd]; infer_instance
  have hn_ir : μ.toSignedMeasure.toJordanDecomposition.negPart.InnerRegularCompactLTTop := by
    rw [hjd]; infer_instance
  refine ⟨μ.toC0Dual, fun f ↦ ?_, ?_, c0DualToRadonSignedMeasure_toC0Dual_of_innerRegular μ,
    fun hle ↦ ?_⟩
  · rw [map_sub, _root_.sub_apply, RadonSignedMeasure.toC0Dual_dirac,
      RadonSignedMeasure.toC0Dual_dirac]
  · rw [RadonSignedMeasure.norm_toC0Dual_of_innerRegular, RadonSignedMeasure.norm_def,
      SignedMeasure.radonNorm_def, SignedMeasure.totalVariation, hjd, measureReal_add_apply,
      measureReal_def, measureReal_def]; simp; norm_num
  · rw [c0DualToRadonSignedMeasure_toC0Dual_of_innerRegular μ] at hle
    have h1 := RadonSignedMeasure.nonneg_iff.mp hle {(1 : ℝ)} (measurableSet_singleton 1)
    rw [RadonSignedMeasure.sub_apply, RadonSignedMeasure.dirac_apply 0 (measurableSet_singleton 1),
      RadonSignedMeasure.dirac_apply 1 (measurableSet_singleton 1)] at h1
    simp at h1; linarith

/-- Zero witness on `ℝ`: the zero functional in `StrongDual ℝ C₀(ℝ, ℝ)` maps to the zero signed
Radon measure with norm `0`. -/
theorem c0DualToRadonSignedMeasure_zero_real :
    c0DualToRadonSignedMeasure (0 : StrongDual ℝ C₀(ℝ, ℝ)) = 0 ∧
      ‖c0DualToRadonSignedMeasure (0 : StrongDual ℝ C₀(ℝ, ℝ))‖ = 0 := by simp [map_zero]

/-- Nonempty open compact-approximation witness on `ℝ`: on `Ioi (-1 : ℝ)`, total variation of
`c0DualToRadonSignedMeasure φ` for `φ f = f 0 - f 1` is approximated from inside by compact sets
to arbitrarily small positive tolerance. -/
theorem exists_isCompact_sdiff_lt_Ioi_dirac_sub {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ K, K ⊆ Set.Ioi (-1 : ℝ) ∧ IsCompact K ∧
      (c0DualToRadonSignedMeasure ((RadonSignedMeasure.dirac (0 : ℝ) -
        RadonSignedMeasure.dirac (1 : ℝ)).toC0Dual)).toSignedMeasure.totalVariation
        (Set.Ioi (-1 : ℝ) \ K) < ε := by
  let φ := (RadonSignedMeasure.dirac (0 : ℝ) - RadonSignedMeasure.dirac (1 : ℝ)).toC0Dual
  have := posPart_c0DualToRadonSignedMeasure_regular φ
  have := negPart_c0DualToRadonSignedMeasure_regular φ
  have := Measure.innerRegularCompactLTTop_of_regular
    (c0DualToRadonSignedMeasure φ).toSignedMeasure.toJordanDecomposition.posPart
  have := Measure.innerRegularCompactLTTop_of_regular
    (c0DualToRadonSignedMeasure φ).toSignedMeasure.toJordanDecomposition.negPart
  exact RadonSignedMeasure.exists_isCompact_sdiff_lt_of_isOpen
    (c0DualToRadonSignedMeasure φ) isOpen_Ioi hε

end Witnesses

end MeasureTheory
