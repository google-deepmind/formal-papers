module

public import PaperLib.MeasureTheory.Function.Lp.Compatible
public import TauCeti.MeasureTheory.Function.Lp.Dual

import TauCeti.Analysis.Normed.Module.Annihilator

/-!
# Continuous Dual of `Lᵖ(μ)` on `σ`-Finite Measure Spaces

This module builds on `TauCeti`'s `σ`-finite representation `MeasureTheory.Lp.toDual_surjective`
for all Hölder conjugate pairs `(p, q)` with `1 ≤ q < ∞` (`1 < p ≤ ∞`), providing the isometric
equivalences `MeasureTheory.Lp.dualOneEquivSigmaFinite` and
`MeasureTheory.Lp.dualEquivOfHolderConjugate` together with concrete witnesses on `(ℝ, volume)`
including the sharpness counterexample for `q = ∞`.

## Main declarations

* `MeasureTheory.Lp.exists_toDual_one_eq_of_sigmaFinite`: on a `σ`-finite measure space, every
  continuous linear functional on `L¹(μ)` is integration against some `g ∈ L^∞(μ)`.
* `MeasureTheory.Lp.dualOneEquivSigmaFinite`, `MeasureTheory.Lp.dualOneEquivSigmaFinite_apply`,
  `MeasureTheory.Lp.coe_dualOneEquivSigmaFinite`,
  `MeasureTheory.Lp.dualOneEquivSigmaFinite_symm_toDual`,
  `MeasureTheory.Lp.toDual_dualOneEquivSigmaFinite_symm`,
  `MeasureTheory.Lp.integral_dualOneEquivSigmaFinite_symm_mul`:
  the isometric equivalence `Lp 𝕜 ∞ μ ≃ₗᵢ[𝕜] StrongDual 𝕜 (Lp 𝕜 1 μ)` on `σ`-finite spaces.
* `MeasureTheory.Lp.dualEquivOfHolderConjugate`,
  `MeasureTheory.Lp.dualEquivOfHolderConjugate_apply`,
  `MeasureTheory.Lp.coe_dualEquivOfHolderConjugate`,
  `MeasureTheory.Lp.dualEquivOfHolderConjugate_symm_toDual`,
  `MeasureTheory.Lp.toDual_dualEquivOfHolderConjugate_symm`,
  `MeasureTheory.Lp.integral_dualEquivOfHolderConjugate_symm_mul`:
  the unified isometric equivalence `Lp 𝕜 p μ ≃ₗᵢ[𝕜] StrongDual 𝕜 (Lp 𝕜 q μ)` for all
  Hölder conjugates `p, q` with `q ≠ ∞` (`1 ≤ q < ∞`).
* `MeasureTheory.Lp.dualOneEquivSigmaFinite_volume_witness`,
  `MeasureTheory.Lp.not_surjective_toDual_one_top_volume`:
  concrete non-finite-measure witness on `(ℝ, volume)` and sharpness counterexample for `q = ∞`.

## References

* Jean-François Delmas, Dylan Dronnier, Pierre-André Zitt, *The effective reproduction number:
  convexity, concavity and invariance*, arXiv:2211.11862 (2022) (source licensed under CC BY
  4.0).
-/

@[expose] public noncomputable section

open Filter Set
open scoped ENNReal

namespace MeasureTheory.Lp

variable {α 𝕜 : Type*} [RCLike 𝕜] {mα : MeasurableSpace α} {μ : Measure α}

section SigmaFiniteL1Dual

/-- On a `σ`-finite measure space `(α, μ)`, every continuous linear functional on `L¹(μ)` is
integration against an essentially bounded function `g ∈ L^∞(μ)`. -/
theorem exists_toDual_one_eq_of_sigmaFinite [SigmaFinite μ] (φ : StrongDual 𝕜 (Lp 𝕜 1 μ)) :
    ∃ g : Lp 𝕜 ∞ μ, toDual 𝕜 μ ∞ 1 g = φ :=
  toDual_surjective (p := ∞) (q := 1) ENNReal.one_ne_top φ

variable (𝕜 μ) in
/-- On a `σ`-finite measure space, the integral pairing `g ↦ (f ↦ ∫ g f dμ)` is a linear
isometric equivalence between `L^∞(μ)` and the continuous dual of `L¹(μ)`. -/
def dualOneEquivSigmaFinite [SigmaFinite μ] :
    Lp 𝕜 ∞ μ ≃ₗᵢ[𝕜] StrongDual 𝕜 (Lp 𝕜 1 μ) :=
  LinearIsometryEquiv.ofSurjective (toDual 𝕜 μ ∞ 1) exists_toDual_one_eq_of_sigmaFinite

/-- Pointwise evaluation of `dualOneEquivSigmaFinite`. -/
theorem dualOneEquivSigmaFinite_apply [SigmaFinite μ] (g : Lp 𝕜 ∞ μ) (f : Lp 𝕜 1 μ) :
    dualOneEquivSigmaFinite 𝕜 μ g f = ∫ x, g x * f x ∂μ :=
  toDual_apply g f

@[simp]
theorem coe_dualOneEquivSigmaFinite [SigmaFinite μ] :
    ⇑(dualOneEquivSigmaFinite 𝕜 μ) = toDual 𝕜 μ ∞ 1 :=
  LinearIsometryEquiv.coe_ofSurjective _ _

@[simp]
theorem dualOneEquivSigmaFinite_symm_toDual [SigmaFinite μ] (g : Lp 𝕜 ∞ μ) :
    (dualOneEquivSigmaFinite 𝕜 μ).symm (toDual 𝕜 μ ∞ 1 g) = g := by
  rw [← coe_dualOneEquivSigmaFinite, LinearIsometryEquiv.symm_apply_apply]

@[simp]
theorem toDual_dualOneEquivSigmaFinite_symm [SigmaFinite μ] (φ : StrongDual 𝕜 (Lp 𝕜 1 μ)) :
    toDual 𝕜 μ ∞ 1 ((dualOneEquivSigmaFinite 𝕜 μ).symm φ) = φ := by
  rw [← coe_dualOneEquivSigmaFinite, LinearIsometryEquiv.apply_symm_apply]

/-- On a `σ`-finite measure space, a continuous linear functional `φ` on `L¹(μ)` is integration
against its density `(dualOneEquivSigmaFinite 𝕜 μ).symm φ ∈ L^∞(μ)`. -/
@[simp]
theorem integral_dualOneEquivSigmaFinite_symm_mul [SigmaFinite μ]
    (φ : StrongDual 𝕜 (Lp 𝕜 1 μ)) (f : Lp 𝕜 1 μ) :
    ∫ x, (dualOneEquivSigmaFinite 𝕜 μ).symm φ x * f x ∂μ = φ f := by
  rw [← toDual_apply, toDual_dualOneEquivSigmaFinite_symm]

end SigmaFiniteL1Dual

section UnifiedDualEquiv

variable [SigmaFinite μ] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [hpq : p.HolderConjugate q]

variable (𝕜 μ p q) in
/-- Unified norm-preserving integral representation `Lp 𝕜 p μ ≃ₗᵢ[𝕜] StrongDual 𝕜 (Lp 𝕜 q μ)`
on a `σ`-finite measure space for all Hölder conjugate exponents `p, q` with `q ≠ ∞`
(`1 ≤ q < ∞`, `1 < p ≤ ∞`). -/
def dualEquivOfHolderConjugate (hq_top : q ≠ ∞) :
    Lp 𝕜 p μ ≃ₗᵢ[𝕜] StrongDual 𝕜 (Lp 𝕜 q μ) :=
  LinearIsometryEquiv.ofSurjective (toDual 𝕜 μ p q) (toDual_surjective hq_top)

/-- Pointwise evaluation of `dualEquivOfHolderConjugate`. -/
theorem dualEquivOfHolderConjugate_apply (hq_top : q ≠ ∞) (g : Lp 𝕜 p μ) (f : Lp 𝕜 q μ) :
    dualEquivOfHolderConjugate 𝕜 μ p q hq_top g f = ∫ x, g x * f x ∂μ :=
  toDual_apply g f

@[simp]
theorem coe_dualEquivOfHolderConjugate (hq_top : q ≠ ∞) :
    ⇑(dualEquivOfHolderConjugate 𝕜 μ p q hq_top) = toDual 𝕜 μ p q :=
  LinearIsometryEquiv.coe_ofSurjective _ _

@[simp]
theorem dualEquivOfHolderConjugate_symm_toDual (hq_top : q ≠ ∞) (g : Lp 𝕜 p μ) :
    (dualEquivOfHolderConjugate 𝕜 μ p q hq_top).symm (toDual 𝕜 μ p q g) = g := by
  rw [← coe_dualEquivOfHolderConjugate hq_top, LinearIsometryEquiv.symm_apply_apply]

@[simp]
theorem toDual_dualEquivOfHolderConjugate_symm (hq_top : q ≠ ∞)
    (φ : StrongDual 𝕜 (Lp 𝕜 q μ)) :
    toDual 𝕜 μ p q ((dualEquivOfHolderConjugate 𝕜 μ p q hq_top).symm φ) = φ := by
  rw [← coe_dualEquivOfHolderConjugate hq_top, LinearIsometryEquiv.apply_symm_apply]

/-- A continuous linear functional on `L^q(μ)` (`1 ≤ q < ∞`, `[SigmaFinite μ]`) is integration
against its `Lᵖ(μ)` density `(dualEquivOfHolderConjugate 𝕜 μ p q hq_top).symm φ`. -/
@[simp]
theorem integral_dualEquivOfHolderConjugate_symm_mul (hq_top : q ≠ ∞)
    (φ : StrongDual 𝕜 (Lp 𝕜 q μ)) (f : Lp 𝕜 q μ) :
    ∫ x, (dualEquivOfHolderConjugate 𝕜 μ p q hq_top).symm φ x * f x ∂μ = φ f := by
  rw [← dualEquivOfHolderConjugate_apply hq_top, LinearIsometryEquiv.apply_symm_apply]

end UnifiedDualEquiv

section Witnesses

/-- Concrete `[Nontrivial]` non-finite-measure witness: on `(ℝ, volume)`,
`dualOneEquivSigmaFinite ℝ volume` identifies the nonzero functional `φ(f) = ∫_{[0,1]} f` on
`L¹(volume)` with the indicator `1_{[0, 1]} ∈ L^∞(volume)` of norm `1`. -/
theorem dualOneEquivSigmaFinite_volume_witness :
    let μ : Measure ℝ := volume
    let g : Lp ℝ ∞ μ :=
      indicatorConstLp ∞ (measurableSet_Icc (a := (0 : ℝ)) (b := 1))
        measure_Icc_lt_top.ne (1 : ℝ)
    let φ : StrongDual ℝ (Lp ℝ 1 μ) := dualOneEquivSigmaFinite ℝ μ g
    g ≠ 0 ∧ ‖φ‖ = 1 ∧ (dualOneEquivSigmaFinite ℝ μ).symm φ = g := by
  intro μ g φ
  have hnorm_g : ‖g‖ = 1 := by
    have hμs : μ.restrict (Icc (0 : ℝ) 1) ≠ 0 := fun h ↦ by
      have h0 := congrArg (fun m : Measure ℝ ↦ m univ) h
      simp [μ] at h0
    rw [Lp.norm_def, eLpNorm_congr_ae indicatorConstLp_coeFn,
      eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Icc.nullMeasurableSet,
      eLpNorm_const (c := (1 : ℝ)) ENNReal.top_ne_zero hμs]
    simp
  have hg0 : g ≠ 0 := fun h ↦ by simp [h] at hnorm_g
  refine ⟨hg0, ?_, dualOneEquivSigmaFinite_symm_toDual g⟩
  rw [show ‖φ‖ = ‖g‖ from (dualOneEquivSigmaFinite ℝ μ).norm_map g, hnorm_g]

/-- Sharpness counterexample for `q = ∞`: on `(ℝ, volume)`, `toDual ℝ volume 1 ∞` is not
surjective because `L^∞(volume) ∩ L¹(volume)` is not dense in `L^∞(volume)`, yielding a nonzero
functional on `L^∞(volume)` vanishing on all finite-measure indicator functions. -/
theorem not_surjective_toDual_one_top_volume :
    ¬ Function.Surjective (toDual ℝ (volume : Measure ℝ) 1 ∞) := by
  intro hsurj
  let μ : Measure ℝ := volume
  let S : Submodule ℝ (Lp ℝ ∞ μ) :=
    { carrier := {f : Lp ℝ ∞ μ | MemLp (f : ℝ → ℝ) 1 μ}
      add_mem' := fun hf hg ↦ (hf.add hg).ae_eq (Lp.coeFn_add _ _).symm
      zero_mem' := MemLp.zero.ae_eq (Lp.coeFn_zero ℝ ∞ μ).symm
      smul_mem' := fun c _ hf ↦ (hf.const_smul c).ae_eq (Lp.coeFn_smul c _).symm }
  have hnot_dense : S.topologicalClosure ≠ ⊤ := by
    intro htop
    apply not_dense_memLp_top_volume
    intro x
    have hx : x ∈ (S.topologicalClosure : Set (Lp ℝ ∞ μ)) := htop ▸ Submodule.mem_top
    rw [Submodule.topologicalClosure_coe] at hx
    exact hx
  obtain ⟨f₀, -, hf₀⟩ := exists_mem_notMem_of_lt (lt_top_iff_ne_top.mpr hnot_dense)
  obtain ⟨φ, hφS, hφ0⟩ := by
    have h := mt (S.mem_topologicalClosure_iff_forall_dual_eq_zero (𝕜 := ℝ) f₀).2 hf₀
    push Not at h
    exact h
  obtain ⟨u, hu⟩ := hsurj φ
  have hset_zero : ∀ {s : Set ℝ}, MeasurableSet s → μ s ≠ ∞ →
      ∫ x in s, (u : ℝ → ℝ) x ∂μ = 0 := by
    intro s hs hμs
    let ind : Lp ℝ ∞ μ := indicatorConstLp ∞ hs hμs (1 : ℝ)
    have hind_mem : ind ∈ S := by
      have hind1 : MemLp (s.indicator fun _ ↦ (1 : ℝ)) 1 μ :=
        memLp_indicator_const 1 hs.nullMeasurableSet 1 (Or.inr hμs)
      exact hind1.ae_eq indicatorConstLp_coeFn.symm
    have hpair : toDual ℝ μ 1 ∞ u (indicatorConstLp ∞ hs hμs (1 : ℝ)) = 0 := by
      rw [hu]; exact hφS ind hind_mem
    rw [toDual_indicatorConstLp u hs hμs (1 : ℝ), mul_one] at hpair
    exact hpair
  have hu_int : Integrable (u : ℝ → ℝ) μ := memLp_one_iff_integrable.mp (Lp.memLp u)
  have hu0 : u = 0 := by
    refine Lp.ext ?_
    have hpos_zero : μ {x | 0 < (u : ℝ → ℝ) x} = 0 := by
      have hcov : {x | 0 < (u : ℝ → ℝ) x} =
          ⋃ n, spanningSets μ n ∩ {x | 0 < (u : ℝ → ℝ) x} := by
        rw [← Set.iUnion_inter, iUnion_spanningSets, Set.univ_inter]
      rw [hcov]
      refine measure_iUnion_null fun n ↦ ?_
      have hmn : MeasurableSet (spanningSets μ n ∩ {x | 0 < (u : ℝ → ℝ) x}) :=
        (measurableSet_spanningSets μ n).inter
          (measurableSet_lt measurable_const (Lp.stronglyMeasurable u).measurable)
      have hμn : μ (spanningSets μ n ∩ {x | 0 < (u : ℝ → ℝ) x}) ≠ ∞ :=
        ((measure_mono Set.inter_subset_left).trans_lt (measure_spanningSets_lt_top μ n)).ne
      have hint : ∫ x in spanningSets μ n ∩ {x | 0 < (u : ℝ → ℝ) x}, (u : ℝ → ℝ) x ∂μ = 0 :=
        hset_zero hmn hμn
      by_contra hpos
      have hlt : 0 < ∫ x in spanningSets μ n ∩ {x | 0 < (u : ℝ → ℝ) x}, (u : ℝ → ℝ) x ∂μ :=
        (setIntegral_pos_iff_support_of_nonneg_ae
          ((ae_restrict_mem hmn).mono fun _ h ↦ h.2.le) hu_int.integrableOn).mpr (by
            refine pos_iff_ne_zero.mpr fun h0 ↦ hpos ?_
            refine measure_mono_null (fun x hx ↦ ?_) h0
            exact ⟨hx.2.ne', hx⟩)
      linarith
    have hneg_zero : μ {x | (u : ℝ → ℝ) x < 0} = 0 := by
      have hcov : {x | (u : ℝ → ℝ) x < 0} =
          ⋃ n, spanningSets μ n ∩ {x | (u : ℝ → ℝ) x < 0} := by
        rw [← Set.iUnion_inter, iUnion_spanningSets, Set.univ_inter]
      rw [hcov]
      refine measure_iUnion_null fun n ↦ ?_
      have hmn : MeasurableSet (spanningSets μ n ∩ {x | (u : ℝ → ℝ) x < 0}) :=
        (measurableSet_spanningSets μ n).inter
          (measurableSet_lt (Lp.stronglyMeasurable u).measurable measurable_const)
      have hμn : μ (spanningSets μ n ∩ {x | (u : ℝ → ℝ) x < 0}) ≠ ∞ :=
        ((measure_mono Set.inter_subset_left).trans_lt (measure_spanningSets_lt_top μ n)).ne
      have hint : ∫ x in spanningSets μ n ∩ {x | (u : ℝ → ℝ) x < 0}, -(u : ℝ → ℝ) x ∂μ = 0 := by
        rw [integral_neg, hset_zero hmn hμn, neg_zero]
      by_contra hpos
      have hlt : 0 < ∫ x in spanningSets μ n ∩ {x | (u : ℝ → ℝ) x < 0}, -(u : ℝ → ℝ) x ∂μ :=
        (setIntegral_pos_iff_support_of_nonneg_ae
          ((ae_restrict_mem hmn).mono fun _ h ↦ neg_nonneg.mpr h.2.le)
          hu_int.neg.integrableOn).mpr (by
            refine pos_iff_ne_zero.mpr fun h0 ↦ hpos ?_
            refine measure_mono_null (fun x hx ↦ ?_) h0
            exact ⟨neg_ne_zero.mpr hx.2.ne, hx⟩)
      linarith
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hpos_zero,
      measure_eq_zero_iff_ae_notMem.mp hneg_zero, Lp.coeFn_zero ℝ 1 μ] with x h1 h2 h0
    have hle : (u : ℝ → ℝ) x ≤ 0 := not_lt.mp h1
    have hge : 0 ≤ (u : ℝ → ℝ) x := not_lt.mp h2
    rw [h0]; exact le_antisymm hle hge
  rw [hu0, map_zero] at hu
  exact hφ0 (hu ▸ rfl)

end Witnesses

end MeasureTheory.Lp

end
