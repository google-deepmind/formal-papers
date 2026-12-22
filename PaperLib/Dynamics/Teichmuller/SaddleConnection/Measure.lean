module

public import PaperLib.Dynamics.Teichmuller.MasurVeechVolume.CuspTail
public import PaperLib.Dynamics.Teichmuller.SaddleConnection.Stratum

import TauCeti.NumberTheory.Modular

/-!
# Period-Cone Projection and Normalized Masur–Veech Probability Measure on $\mathcal{H}_1(0)$

We define the area-normalized $\mathrm{SL}_2(\mathbb{R})$ period matrix
`Dynamics.torusNormalizeSL2` and canonical period-cone projection `Dynamics.unitTorusConeProj`
from $\mathbb{C}^2$ to `Dynamics.UnitAreaTorusStratum`, prove their $\mathrm{SL}_2(\mathbb{R})$-
equivariance, measurability, and surjectivity from `Dynamics.torusUnitConeFundDomain`, construct
the normalized Masur–Veech Borel probability measure
$\nu_0 = \frac{12}{\pi^2} (\pi_{\mathrm{cone}})_*(\lambda|_{\mathcal{D}_1})$
(`Dynamics.torusMasurVeechProb`), and prove that every $h \in \mathrm{SL}_2(\mathbb{R})$ acts
measure-preservingly on `(UnitAreaTorusStratum, torusMasurVeechProb)`.

## Main declarations

- `Dynamics.torusNormalizeSL2`, `Dynamics.torusNormalizeSL2_of_mem`,
  `Dynamics.torusNormalizeSL2_of_notMem`, `Dynamics.sl2ColVec₀_torusNormalizeSL2`,
  `Dynamics.sl2ColVec₁_torusNormalizeSL2`, `Dynamics.torusNormalizeSL2_torusRealMatAct`.
- `Dynamics.unitTorusConeProj`, `Dynamics.unitTorusConeProj_def`,
  `Dynamics.unitTorusConeProj_torusRealMatAct`, `Dynamics.measurableSet_torusPeriodDomain`,
  `Dynamics.measurableSet_torusUnitConeDomain`, `Dynamics.measurable_unitTorusConeProj`,
  `Dynamics.exists_mem_torusUnitConeFundDomain_unitTorusConeProj_eq`.
- `Dynamics.torusMasurVeechProb`, `Dynamics.torusMasurVeechProb_def`,
  `Dynamics.torusMasurVeechProb_apply`, `Dynamics.instIsProbabilityMeasureTorusMasurVeechProb`,
  `Dynamics.measurePreserving_smul_torusMasurVeechProb`.
-/

public section

noncomputable section

open Matrix MeasureTheory Set UpperHalfPlane ModularGroup
open scoped Dynamics ENNReal NNReal MatrixGroups Pointwise

namespace Dynamics

/-! ### Period-cone projection and normalized Masur–Veech probability measure -/

section MasurVeechProbability

private def modularPeriodAct (γ : SL(2, ℤ)) (z : ℂ × ℂ) : ℂ × ℂ :=
  ((γ.val 1 1 : ℂ) * z.1 + (γ.val 1 0 : ℂ) * z.2,
   (γ.val 0 1 : ℂ) * z.1 + (γ.val 0 0 : ℂ) * z.2)

private theorem modularPeriodAct_one (z : ℂ × ℂ) : modularPeriodAct 1 z = z := by
  ext <;> simp [modularPeriodAct]

private theorem modularPeriodAct_mul (γ₁ γ₂ : SL(2, ℤ)) (z : ℂ × ℂ) :
    modularPeriodAct (γ₁ * γ₂) z = modularPeriodAct γ₁ (modularPeriodAct γ₂ z) := by
  ext <;> simp [modularPeriodAct, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private theorem modularPeriodAct_torusRealMatAct (γ : SL(2, ℤ)) (h : Matrix (Fin 2) (Fin 2) ℝ)
    (z : ℂ × ℂ) :
    modularPeriodAct γ (torusRealMatAct h z) = torusRealMatAct h (modularPeriodAct γ z) := by
  rcases z with ⟨z₁, z₂⟩
  apply Prod.ext <;>
    exact Complex.ext
      (by simp only [modularPeriodAct, torusRealMatAct_fst, torusRealMatAct_snd,
            matTwoRealAct_re, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
            Complex.intCast_re, Complex.intCast_im]; ring)
      (by simp only [modularPeriodAct, torusRealMatAct_fst, torusRealMatAct_snd,
            matTwoRealAct_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
            Complex.intCast_re, Complex.intCast_im]; ring)

private theorem torusPeriodArea_modularPeriodAct (γ : SL(2, ℤ)) (z : ℂ × ℂ) :
    torusPeriodArea (modularPeriodAct γ z) = torusPeriodArea z := by
  have hdet : (γ.val 0 0 : ℝ) * (γ.val 1 1 : ℝ) - (γ.val 0 1 : ℝ) * (γ.val 1 0 : ℝ) = 1 := by
    have h := γ.property; rw [Matrix.det_fin_two] at h; exact_mod_cast h
  rcases z with ⟨z₁, z₂⟩
  simp only [modularPeriodAct, torusPeriodArea_mk, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.intCast_re, Complex.intCast_im]
  linear_combination (z₁.re * z₂.im - z₁.im * z₂.re) * hdet

private theorem measurePreserving_modularPeriodAct (γ : SL(2, ℤ)) :
    MeasurePreserving (modularPeriodAct γ) volume volume := by
  let e₁ : (ℂ × ℂ) ≃ᵐ (Fin 2 → ℂ) :=
    (MeasurableEquiv.prodComm (α := ℂ) (β := ℂ)).trans (MeasurableEquiv.finTwoArrow (α := ℂ)).symm
  have he₁ : MeasurePreserving e₁ volume volume :=
    ((MeasureTheory.volume_preserving_finTwoArrow ℂ).symm).comp
      (Measure.measurePreserving_swap (μ := (volume : Measure ℂ)) (ν := (volume : Measure ℂ)))
  have hcomp : modularPeriodAct γ = e₁.symm ∘ periodMarkingAct γ.toGL ∘ e₁ := by
    ext ⟨z₁, z₂⟩ : 1
    have hv : e₁ (z₁, z₂) = ![z₂, z₁] := by ext i; fin_cases i <;> rfl
    change modularPeriodAct γ (z₁, z₂) = e₁.symm (periodMarkingAct γ.toGL (e₁ (z₁, z₂)))
    rw [hv]
    change modularPeriodAct γ (z₁, z₂) =
      (periodMarkingAct γ.toGL ![z₂, z₁] 1, periodMarkingAct γ.toGL ![z₂, z₁] 0)
    simp [modularPeriodAct, periodMarkingAct_apply, Fin.sum_univ_two, add_comm]
  rw [hcomp]
  exact he₁.symm.comp ((measurePreserving_periodMarkingAct γ.toGL).comp he₁)

/-- Area-normalized $\mathrm{SL}_2(\mathbb{R})$ period matrix associated to a torus period pair
$(z_1, z_2) \in \mathbb{C}^2$ (defaulting to `1` outside `Dynamics.torusPeriodDomain`). -/
def torusNormalizeSL2 (z : ℂ × ℂ) : SL(2, ℝ) :=
  if hz : 0 < torusPeriodArea z then
    let s := (Real.sqrt (torusPeriodArea z))⁻¹
    ⟨Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then s * z.1.re else s * z.2.re)
      else (if j = 0 then s * z.1.im else s * z.2.im),
     by
       rw [Matrix.det_fin_two]
       simp only [Matrix.of_apply, ↓reduceIte, Fin.one_eq_zero_iff, s]
       have harea : z.1.re * z.2.im - z.2.re * z.1.im = torusPeriodArea z := by
         rw [torusPeriodArea_mk]; ring
       calc (Real.sqrt (torusPeriodArea z))⁻¹ * z.1.re *
              ((Real.sqrt (torusPeriodArea z))⁻¹ * z.2.im) -
              (Real.sqrt (torusPeriodArea z))⁻¹ * z.2.re *
              ((Real.sqrt (torusPeriodArea z))⁻¹ * z.1.im)
           = ((Real.sqrt (torusPeriodArea z)) ^ 2)⁻¹ * (z.1.re * z.2.im - z.2.re * z.1.im) := by
             ring
         _ = (torusPeriodArea z)⁻¹ * torusPeriodArea z := by rw [Real.sq_sqrt hz.le, harea]
         _ = 1 := inv_mul_cancel₀ hz.ne'⟩
  else 1

/-- Coordinate formula for `Dynamics.torusNormalizeSL2` on `Dynamics.torusPeriodDomain`. -/
theorem torusNormalizeSL2_of_mem {z : ℂ × ℂ} (hz : z ∈ torusPeriodDomain) (i j : Fin 2) :
    (torusNormalizeSL2 z).val i j =
      (Real.sqrt (torusPeriodArea z))⁻¹ *
        (if i = 0 then (if j = 0 then z.1.re else z.2.re)
         else (if j = 0 then z.1.im else z.2.im)) := by
  have hpos : 0 < torusPeriodArea z := mem_torusPeriodDomain_iff.mp hz
  simp only [torusNormalizeSL2, hpos, ↓reduceDIte, Matrix.of_apply]
  fin_cases i <;> fin_cases j <;> simp

/-- Outside `Dynamics.torusPeriodDomain`, `Dynamics.torusNormalizeSL2` defaults to `1`. -/
theorem torusNormalizeSL2_of_notMem {z : ℂ × ℂ} (hz : z ∉ torusPeriodDomain) :
    torusNormalizeSL2 z = 1 := by
  have hnot : ¬ 0 < torusPeriodArea z := mem_torusPeriodDomain_iff.not.mp hz
  simp [torusNormalizeSL2, hnot]

/-- First column of `torusNormalizeSL2 z` for `z ∈ torusPeriodDomain`. -/
theorem sl2ColVec₀_torusNormalizeSL2 {z : ℂ × ℂ} (hz : z ∈ torusPeriodDomain) :
    sl2ColVec₀ (torusNormalizeSL2 z) =
      (Real.sqrt (torusPeriodArea z))⁻¹ • WithLp.toLp 2 ![z.1.re, z.1.im] := by
  ext i; fin_cases i <;> simp [torusNormalizeSL2_of_mem hz]

/-- Second column of `torusNormalizeSL2 z` for `z ∈ torusPeriodDomain`. -/
theorem sl2ColVec₁_torusNormalizeSL2 {z : ℂ × ℂ} (hz : z ∈ torusPeriodDomain) :
    sl2ColVec₁ (torusNormalizeSL2 z) =
      (Real.sqrt (torusPeriodArea z))⁻¹ • WithLp.toLp 2 ![z.2.re, z.2.im] := by
  ext i; fin_cases i <;> simp [torusNormalizeSL2_of_mem hz]

/-- `Dynamics.torusNormalizeSL2` is $\mathrm{SL}_2(\mathbb{R})$-equivariant on
`Dynamics.torusPeriodDomain`. -/
theorem torusNormalizeSL2_torusRealMatAct (h : SL(2, ℝ)) {z : ℂ × ℂ}
    (hz : z ∈ torusPeriodDomain) :
    torusNormalizeSL2 (torusRealMatAct (h : Matrix (Fin 2) (Fin 2) ℝ) z) =
      h * torusNormalizeSL2 z := by
  have hhz : torusRealMatAct (h : Matrix (Fin 2) (Fin 2) ℝ) z ∈ torusPeriodDomain :=
    (torusRealMatAct_mem_periodDomain h).mpr hz
  have harea : torusPeriodArea (torusRealMatAct (h : Matrix (Fin 2) (Fin 2) ℝ) z) =
      torusPeriodArea z := by
    rw [torusPeriodArea_torusRealMatAct, h.property, one_mul]
  ext i j
  rw [torusNormalizeSL2_of_mem hhz, harea]
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
    torusNormalizeSL2_of_mem hz]
  fin_cases i <;> fin_cases j <;>
    simp [torusRealMatAct_fst, torusRealMatAct_snd, matTwoRealAct_re,
      matTwoRealAct_im] <;> ring

private def modularSwapTranspose (γ : SL(2, ℤ)) : SL(2, ℤ) :=
  ⟨Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then γ.val 1 1 else γ.val 0 1)
    else (if j = 0 then γ.val 1 0 else γ.val 0 0),
   by
     rw [Matrix.det_fin_two]
     have h := γ.property; rw [Matrix.det_fin_two] at h
     change γ.val 1 1 * γ.val 0 0 - γ.val 0 1 * γ.val 1 0 = 1; linarith⟩

private theorem torusNormalizeSL2_modularPeriodAct (γ : SL(2, ℤ)) {z : ℂ × ℂ}
    (hz : z ∈ torusPeriodDomain) :
    torusNormalizeSL2 (modularPeriodAct γ z) =
      torusNormalizeSL2 z * (modularSwapTranspose γ : SL(2, ℝ)) := by
  have harea : torusPeriodArea (modularPeriodAct γ z) = torusPeriodArea z :=
    torusPeriodArea_modularPeriodAct γ z
  have hgz : modularPeriodAct γ z ∈ torusPeriodDomain := by
    rw [mem_torusPeriodDomain_iff, harea]; exact mem_torusPeriodDomain_iff.mp hz
  ext i j
  rw [torusNormalizeSL2_of_mem hgz, harea]
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
    torusNormalizeSL2_of_mem hz, Matrix.SpecialLinearGroup.map_apply_coe,
    Matrix.map_apply, Int.coe_castRingHom]
  fin_cases i <;> fin_cases j <;>
    simp [modularPeriodAct, modularSwapTranspose, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im] <;> ring

/-- Canonical projection from the period cone $\mathbb{C}^2$ to
`Dynamics.UnitAreaTorusStratum`. -/
def unitTorusConeProj (z : ℂ × ℂ) : UnitAreaTorusStratum :=
  QuotientGroup.mk (torusNormalizeSL2 z)

/-- Definitional formula for `Dynamics.unitTorusConeProj`. -/
theorem unitTorusConeProj_def (z : ℂ × ℂ) :
    unitTorusConeProj z = QuotientGroup.mk (torusNormalizeSL2 z) := by rfl

/-- `Dynamics.unitTorusConeProj` is $\mathrm{SL}_2(\mathbb{R})$-equivariant on
`Dynamics.torusPeriodDomain`. -/
theorem unitTorusConeProj_torusRealMatAct (h : SL(2, ℝ)) {z : ℂ × ℂ}
    (hz : z ∈ torusPeriodDomain) :
    unitTorusConeProj (torusRealMatAct (h : Matrix (Fin 2) (Fin 2) ℝ) z) =
      h • unitTorusConeProj z := by
  rw [unitTorusConeProj_def, unitTorusConeProj_def, torusNormalizeSL2_torusRealMatAct h hz]; rfl

private theorem unitTorusConeProj_modularPeriodAct (γ : SL(2, ℤ)) {z : ℂ × ℂ}
    (hz : z ∈ torusPeriodDomain) :
    unitTorusConeProj (modularPeriodAct γ z) = unitTorusConeProj z := by
  rw [unitTorusConeProj_def, unitTorusConeProj_def, torusNormalizeSL2_modularPeriodAct γ hz]
  symm; rw [QuotientGroup.eq, inv_mul_cancel_left]
  exact (TauCeti.Lie.mem_integralSL2Subgroup _).mpr ⟨modularSwapTranspose γ, rfl⟩

private theorem measurable_torusPeriodArea : Measurable torusPeriodArea := by
  have h : torusPeriodArea = fun z : ℂ × ℂ ↦ z.1.re * z.2.im - z.1.im * z.2.re := by
    ext ⟨z₁, z₂⟩; exact torusPeriodArea_mk z₁ z₂
  rw [h]; fun_prop

/-- `Dynamics.torusPeriodDomain` is Borel measurable in `ℂ × ℂ`. -/
theorem measurableSet_torusPeriodDomain : MeasurableSet torusPeriodDomain :=
  measurableSet_lt measurable_const measurable_torusPeriodArea

/-- `Dynamics.torusUnitConeDomain` is Borel measurable in `ℂ × ℂ`. -/
theorem measurableSet_torusUnitConeDomain : MeasurableSet torusUnitConeDomain :=
  measurableSet_torusPeriodDomain.inter
    (measurableSet_le measurable_torusPeriodArea measurable_const)

/-- Measurability of `Dynamics.unitTorusConeProj`. -/
theorem measurable_unitTorusConeProj : Measurable unitTorusConeProj := by
  classical
  let _ : MeasurableSpace (SL(2, ℝ)) := Subtype.instMeasurableSpace
  refine QuotientGroup.measurable_coe.comp
    (Measurable.subtype_mk (Matrix.measurable_iff.mpr fun i j ↦ ?_))
  have hfun : (fun z : ℂ × ℂ ↦ (torusNormalizeSL2 z).val i j) =
      torusPeriodDomain.piecewise
        (fun z ↦ (Real.sqrt (torusPeriodArea z))⁻¹ *
          (if i = 0 then (if j = 0 then z.1.re else z.2.re)
           else (if j = 0 then z.1.im else z.2.im)))
        (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ) i j) := by
    ext z
    by_cases hz : z ∈ torusPeriodDomain
    · rw [Set.piecewise_eq_of_mem _ _ _ hz, torusNormalizeSL2_of_mem hz]
    · rw [Set.piecewise_eq_of_notMem _ _ _ hz, torusNormalizeSL2_of_notMem hz]; rfl
  change Measurable (fun z : ℂ × ℂ ↦ (torusNormalizeSL2 z).val i j)
  rw [hfun]
  refine Measurable.piecewise measurableSet_torusPeriodDomain ?_ measurable_const
  have hsqrt : Measurable (fun z : ℂ × ℂ ↦ (Real.sqrt (torusPeriodArea z))⁻¹) :=
    (Real.continuous_sqrt.measurable.comp measurable_torusPeriodArea).inv
  fin_cases i <;> fin_cases j <;> exact hsqrt.mul (by fun_prop)

private theorem fst_ne_zero_of_mem_torusPeriodDomain {z : ℂ × ℂ} (hz : z ∈ torusPeriodDomain) :
    z.1 ≠ 0 := fun h0 ↦ by
  have hpos : 0 < torusPeriodArea z := mem_torusPeriodDomain_iff.mp hz
  rw [torusPeriodArea_def, h0] at hpos; simp at hpos

private def upperHalfParamOfPeriod (z : ℂ × ℂ) (hz : z ∈ torusPeriodDomain) : ℍ :=
  ⟨z.2 / z.1, by
    have him : (z.2 / z.1).im = torusPeriodArea z / Complex.normSq z.1 := by
      rw [div_eq_mul_inv, Complex.inv_def, torusPeriodArea_mk]
      simp only [Complex.mul_im, Complex.mul_re, Complex.conj_re, Complex.conj_im,
        Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [him]
    exact div_pos (mem_torusPeriodDomain_iff.mp hz)
      (Complex.normSq_pos.mpr (fst_ne_zero_of_mem_torusPeriodDomain hz))⟩

private theorem div_modularPeriodAct_eq_smul (γ : SL(2, ℤ)) {z : ℂ × ℂ}
    (hz : z ∈ torusPeriodDomain) :
    (modularPeriodAct γ z).2 / (modularPeriodAct γ z).1 =
      ((γ • upperHalfParamOfPeriod z hz : ℍ) : ℂ) := by
  have hz1 : z.1 ≠ 0 := fst_ne_zero_of_mem_torusPeriodDomain hz
  have hgz1 : (modularPeriodAct γ z).1 ≠ 0 :=
    fst_ne_zero_of_mem_torusPeriodDomain (by
      rw [mem_torusPeriodDomain_iff, torusPeriodArea_modularPeriodAct]
      exact mem_torusPeriodDomain_iff.mp hz)
  rw [UpperHalfPlane.specialLinearGroup_apply]
  change ((γ.val 0 1 : ℂ) * z.1 + (γ.val 0 0 : ℂ) * z.2) /
      ((γ.val 1 1 : ℂ) * z.1 + (γ.val 1 0 : ℂ) * z.2) =
    (((γ.val 0 0 : ℝ) : ℂ) * (z.2 / z.1) + ((γ.val 0 1 : ℝ) : ℂ)) /
      (((γ.val 1 0 : ℝ) : ℂ) * (z.2 / z.1) + ((γ.val 1 1 : ℝ) : ℂ))
  simp only [Complex.ofReal_intCast]
  have hden : (γ.val 1 0 : ℂ) * (z.2 / z.1) + (γ.val 1 1 : ℂ) ≠ 0 := fun h0 ↦ hgz1 <| by
    change (γ.val 1 1 : ℂ) * z.1 + (γ.val 1 0 : ℂ) * z.2 = 0
    have hm := congrArg (· * z.1) h0
    simp only [zero_mul, add_mul, mul_assoc, div_mul_cancel₀ _ hz1] at hm
    linear_combination hm
  field_simp [hz1, hgz1, hden]; ring

private theorem exists_modularPeriodAct_mem_torusUnitConeFundDomain {z : ℂ × ℂ}
    (hz : z ∈ torusUnitConeDomain) :
    ∃ γ : SL(2, ℤ), modularPeriodAct γ z ∈ torusUnitConeFundDomain := by
  have hz_dom : z ∈ torusPeriodDomain :=
    mem_torusPeriodDomain_iff.mpr (mem_torusUnitConeDomain_iff.mp hz).1
  have hz_le : torusPeriodArea z ≤ 1 := (mem_torusUnitConeDomain_iff.mp hz).2
  obtain ⟨γ₀, hγ₀⟩ := ModularGroup.exists_smul_mem_fd (upperHalfParamOfPeriod z hz_dom)
  let w := modularPeriodAct γ₀ z
  have hw_area : torusPeriodArea w = torusPeriodArea z := torusPeriodArea_modularPeriodAct γ₀ z
  have hw1 : w.1 ≠ 0 :=
    fst_ne_zero_of_mem_torusPeriodDomain (by
      rw [mem_torusPeriodDomain_iff, hw_area]; exact mem_torusPeriodDomain_iff.mp hz_dom)
  have hw_div : w.2 / w.1 ∈ UpperHalfPlane.coe '' fd :=
    ⟨γ₀ • upperHalfParamOfPeriod z hz_dom, hγ₀, (div_modularPeriodAct_eq_smul γ₀ hz_dom).symm⟩
  rcases mem_torusUpperRightHalf_or_neg hw1 with hpos | hneg
  · exact ⟨γ₀, (Set.ext_iff.mp torusUnitConeFundDomain_eq_polarCone _).mpr
      ⟨hpos, hw_area.symm ▸ hz_le, hw_div⟩⟩
  · refine ⟨-γ₀, (Set.ext_iff.mp torusUnitConeFundDomain_eq_polarCone _).mpr ?_⟩
    have hneg_act : modularPeriodAct (-γ₀) z = (-w.1, -w.2) := by
      ext <;> simp [modularPeriodAct, w] <;> ring
    refine ⟨by simpa [hneg_act] using hneg, ?_, ?_⟩
    · rw [torusPeriodArea_modularPeriodAct]; exact hz_le
    · rw [hneg_act]; simpa [neg_div_neg_eq] using hw_div

/-- Every point of `Dynamics.UnitAreaTorusStratum` is the projection under
`Dynamics.unitTorusConeProj` of a period pair in `Dynamics.torusUnitConeFundDomain`. -/
theorem exists_mem_torusUnitConeFundDomain_unitTorusConeProj_eq (x : UnitAreaTorusStratum) :
    ∃ z ∈ torusUnitConeFundDomain, unitTorusConeProj z = x := by
  induction x using QuotientGroup.induction_on with
  | H g₀ =>
    let z₀ : ℂ × ℂ := (⟨g₀.val 0 0, g₀.val 1 0⟩, ⟨g₀.val 0 1, g₀.val 1 1⟩)
    have hz₀_area : torusPeriodArea z₀ = 1 := by
      rw [torusPeriodArea_mk]; have h := g₀.property; rw [Matrix.det_fin_two] at h
      change g₀.val 0 0 * g₀.val 1 1 - g₀.val 1 0 * g₀.val 0 1 = 1; linarith
    have hz₀_dom : z₀ ∈ torusPeriodDomain :=
      mem_torusPeriodDomain_iff.mpr (by rw [hz₀_area]; exact zero_lt_one)
    have hz₀_cone : z₀ ∈ torusUnitConeDomain :=
      mem_torusUnitConeDomain_iff.mpr ⟨by rw [hz₀_area]; exact zero_lt_one, hz₀_area.le⟩
    have hz₀_norm : torusNormalizeSL2 z₀ = g₀ := by
      ext i j; rw [torusNormalizeSL2_of_mem hz₀_dom, hz₀_area, Real.sqrt_one, inv_one, one_mul]
      fin_cases i <;> fin_cases j <;> rfl
    obtain ⟨γ, hγ_fd⟩ := exists_modularPeriodAct_mem_torusUnitConeFundDomain hz₀_cone
    exact ⟨modularPeriodAct γ z₀, hγ_fd, by
      rw [unitTorusConeProj_modularPeriodAct γ hz₀_dom, unitTorusConeProj_def, hz₀_norm]⟩

private theorem volume_coe_image_fd_diff_fdo :
    (volume : Measure ℂ) (UpperHalfPlane.coe '' (fd \ fdo)) = 0 := by
  have h0 : (volume : Measure ℍ) (fd \ fdo) = 0 := (ae_eq_set.mp ModularGroup.fd_ae_eq_fdo).1
  rw [UpperHalfPlane.volume_eq_lintegral] at h0
  have hmeas : Measurable (fun z : ℂ ↦ (((1 / ‖z.im‖₊) ^ 2 : NNReal) : ℝ≥0∞)) := by fun_prop
  have hae : ∀ᵐ z ∂(volume.restrict (UpperHalfPlane.coe '' (fd \ fdo))),
      (((1 / ‖z.im‖₊) ^ 2 : NNReal) : ℝ≥0∞) = 0 := (lintegral_eq_zero_iff hmeas).mp h0
  have hS_meas : MeasurableSet {a : ℂ | ¬ (((1 / ‖a.im‖₊) ^ 2 : NNReal) : ℝ≥0∞) = 0} :=
    (hmeas (measurableSet_singleton 0)).compl
  rw [ae_iff, Measure.restrict_apply hS_meas] at hae
  rwa [inter_eq_right.mpr (by rintro _ ⟨τ, -, rfl⟩; simp [τ.im_pos.ne'])] at hae

private theorem volume_div_mem_fd_diff_fdo :
    (volume : Measure (ℂ × ℂ))
      {z : ℂ × ℂ | z.1 ≠ 0 ∧ z.2 / z.1 ∈ UpperHalfPlane.coe '' (fd \ fdo)} = 0 := by
  let S : Set (ℂ × ℂ) := {z | z.1 ≠ 0 ∧ z.2 / z.1 ∈ UpperHalfPlane.coe '' (fd \ fdo)}
  have hF_meas : MeasurableSet (UpperHalfPlane.coe '' (fd \ fdo)) :=
    UpperHalfPlane.isOpenEmbedding_coe.measurableEmbedding.measurableSet_image.mpr
      (isClosed_fd.measurableSet.diff isOpen_fdo.measurableSet)
  have hS_meas : MeasurableSet S :=
    (measurable_fst (measurableSet_singleton 0).compl).inter
      ((measurable_snd.div measurable_fst) hF_meas)
  rw [show (volume : Measure (ℂ × ℂ)) S = (volume.prod volume) S from rfl,
    Measure.prod_apply hS_meas]
  refine (lintegral_eq_zero_iff (measurable_measure_prodMk_left hS_meas)).mpr
    (Filter.Eventually.of_forall fun w ↦ ?_)
  change volume (Prod.mk w ⁻¹' S) = 0
  by_cases hw : w = 0
  · subst hw; rw [show Prod.mk (0 : ℂ) ⁻¹' S = ∅ by ext u; simp [S], measure_empty]
  · have hpre : Prod.mk w ⁻¹' S = (fun u : ℂ ↦ w * u) '' (UpperHalfPlane.coe '' (fd \ fdo)) := by
      ext z₂; constructor
      · rintro ⟨-, hmem⟩; exact ⟨z₂ / w, hmem, mul_div_cancel₀ z₂ hw⟩
      · rintro ⟨u, hu, rfl⟩; exact ⟨hw, by rwa [mul_div_cancel_left₀ u hw]⟩
    let L : ℂ →ₗ[ℝ] ℂ := (LinearMap.mulLeft ℂ w).restrictScalars ℝ
    have himg := Measure.addHaar_image_linearMap (volume : Measure ℂ) L
      (UpperHalfPlane.coe '' (fd \ fdo))
    rw [volume_coe_image_fd_diff_fdo, mul_zero] at himg
    rwa [hpre]

private theorem volume_inter_modularPeriodAct_torusUnitConeFundDomain {γ : SL(2, ℤ)} (hγ : γ ≠ 1) :
    (volume : Measure (ℂ × ℂ))
      (modularPeriodAct γ '' torusUnitConeFundDomain ∩ torusUnitConeFundDomain) = 0 := by
  refine measure_mono_null
    (t := {z : ℂ × ℂ | z.1 ≠ 0 ∧ z.2 / z.1 ∈ UpperHalfPlane.coe '' (fd \ fdo)})
    ?_ volume_div_mem_fd_diff_fdo
  rintro z ⟨⟨w, hw_fd, rfl⟩, hgw_fd⟩
  have hwp : w ∈ torusPeriodDomain :=
    mem_torusPeriodDomain_iff.mpr
      (mem_torusUnitConeDomain_iff.mp (torusUnitConeFundDomain_subset_unitConeDomain hw_fd)).1
  have hgw1 : (modularPeriodAct γ w).1 ≠ 0 :=
    fst_ne_zero_of_mem_torusPeriodDomain (mem_torusPeriodDomain_iff.mpr
      (mem_torusUnitConeDomain_iff.mp (torusUnitConeFundDomain_subset_unitConeDomain hgw_fd)).1)
  obtain ⟨hw1_half, -, ⟨τ, hτ_fd, hτ_eq⟩⟩ :=
    (Set.ext_iff.mp torusUnitConeFundDomain_eq_polarCone _).mp hw_fd
  obtain ⟨hgw1_half, -, ⟨τ', hτ'_fd, hτ'_eq⟩⟩ :=
    (Set.ext_iff.mp torusUnitConeFundDomain_eq_polarCone _).mp hgw_fd
  have hτ'_eq_smul : τ' = γ • τ := UpperHalfPlane.ext <| hτ'_eq.trans <| by
    rw [div_modularPeriodAct_eq_smul γ hwp,
      show upperHalfParamOfPeriod w hwp = τ from UpperHalfPlane.ext hτ_eq.symm]
  refine ⟨hgw1, τ', ⟨hτ'_fd, fun hτ'_fdo ↦ ?_⟩, hτ'_eq⟩
  have hγτ_fdo : γ • τ ∈ fdo := hτ'_eq_smul ▸ hτ'_fdo
  have hinv : γ⁻¹ • (γ • τ) ∈ fd := by rwa [inv_smul_smul]
  have hre : |(γ • τ).re| < 1 / 2 := hγτ_fdo.2
  have hns : 1 < Complex.normSq ((γ • τ : ℍ) : ℂ) := hγτ_fdo.1
  have hγ_pm : γ = 1 ∨ γ = -1 := by
    rcases ModularGroup.cases_of_mem_fd_smul_mem_fd (fdo_subset_fd hγτ_fdo) hinv with
      h | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩
    · exact h.imp inv_eq_one.mp (fun h1 ↦ by simpa using congrArg Inv.inv h1)
    · rw [h] at hre; norm_num at hre
    · rw [h] at hre; norm_num at hre
    · rw [Complex.normSq_eq_norm_sq, h] at hns; norm_num at hns
    all_goals rw [h] at hre; norm_num [UpperHalfPlane.ρ] at hre
  rcases hγ_pm with rfl | rfl
  · exact hγ rfl
  · rw [show (modularPeriodAct (-1) w).1 = -w.1 by simp [modularPeriodAct]] at hgw1_half
    exact not_mem_torusUpperRightHalf_and_neg hw1_half hgw1_half

/-- Normalized Masur–Veech Borel probability measure
$\nu_0 = \frac{3}{\pi^2}\nu_{\mathrm{MV}}^{(1)} =
\frac{12}{\pi^2} (\pi_{\mathrm{cone}})_*(\lambda|_{\mathcal{D}_1})$
on `Dynamics.UnitAreaTorusStratum`. -/
def torusMasurVeechProb : Measure UnitAreaTorusStratum :=
  ENNReal.ofReal (12 / Real.pi ^ 2) •
    Measure.map unitTorusConeProj (volume.restrict torusUnitConeFundDomain)

/-- Definitional formula for `Dynamics.torusMasurVeechProb`. -/
theorem torusMasurVeechProb_def :
    torusMasurVeechProb =
      ENNReal.ofReal (12 / Real.pi ^ 2) •
        Measure.map unitTorusConeProj (volume.restrict torusUnitConeFundDomain) := by rfl

/-- Evaluation of `Dynamics.torusMasurVeechProb` on a measurable subset of
`Dynamics.UnitAreaTorusStratum`. -/
@[simp, grind =]
theorem torusMasurVeechProb_apply {A : Set UnitAreaTorusStratum} (hA : MeasurableSet A) :
    torusMasurVeechProb A =
      ENNReal.ofReal (12 / Real.pi ^ 2) *
        volume (unitTorusConeProj ⁻¹' A ∩ torusUnitConeFundDomain) := by
  rw [torusMasurVeechProb_def, smul_apply, smul_eq_mul,
    Measure.map_apply measurable_unitTorusConeProj hA,
    Measure.restrict_apply (measurable_unitTorusConeProj hA)]

/-- `Dynamics.torusMasurVeechProb` is a probability measure on
`Dynamics.UnitAreaTorusStratum`. -/
instance instIsProbabilityMeasureTorusMasurVeechProb :
    IsProbabilityMeasure torusMasurVeechProb := by
  refine ⟨?_⟩
  rw [torusMasurVeechProb_apply MeasurableSet.univ, preimage_univ, univ_inter,
    volume_torusUnitConeFundDomain, ← ENNReal.ofReal_mul (by positivity)]
  rw [show 12 / Real.pi ^ 2 * (Real.pi ^ 2 / 12) = 1 by field_simp [Real.pi_ne_zero],
    ENNReal.ofReal_one]

/-- `Dynamics.torusMasurVeechProb` is $\mathrm{SL}_2(\mathbb{R})$-invariant: every
$h \in \mathrm{SL}_2(\mathbb{R})$ acts by a measure-preserving transformation of
`(UnitAreaTorusStratum, torusMasurVeechProb)`. -/
theorem measurePreserving_smul_torusMasurVeechProb (h : SL(2, ℝ)) :
    MeasurePreserving (h • · : UnitAreaTorusStratum → UnitAreaTorusStratum)
      torusMasurVeechProb torusMasurVeechProb := by
  have hmeas_h : Measurable (h • · : UnitAreaTorusStratum → UnitAreaTorusStratum) := by
    rw [measurable_from_unitAreaTorusStratum_iff]
    let _ : MeasurableSpace (SL(2, ℝ)) := Subtype.instMeasurableSpace
    have _ : BorelSpace (SL(2, ℝ)) :=
      inferInstanceAs (BorelSpace {A : Matrix (Fin 2) (Fin 2) ℝ // A.det = 1})
    exact QuotientGroup.measurable_coe.comp (continuous_const.mul continuous_id).measurable
  refine ⟨hmeas_h, Measure.ext fun A hA ↦ ?_⟩
  rw [Measure.map_apply hmeas_h hA, torusMasurVeechProb_apply (hmeas_h hA),
    torusMasurVeechProb_apply hA]
  congr 1
  let _ : MulAction (SL(2, ℤ)) (ℂ × ℂ) :=
    { smul := modularPeriodAct
      one_smul := modularPeriodAct_one
      mul_smul := modularPeriodAct_mul }
  let _ : MulAction (SL(2, ℝ)) (ℂ × ℂ) :=
    { smul := fun g z ↦ torusRealMatAct g.val z
      one_smul := fun z ↦ torusRealMatAct_one z
      mul_smul := fun g₁ g₂ z ↦ torusRealMatAct_mul g₁.val g₂.val z }
  let μ : Measure (ℂ × ℂ) := volume.restrict torusUnitConeDomain
  have hmp_Z : ∀ γ : SL(2, ℤ), MeasurePreserving (γ • · : ℂ × ℂ → ℂ × ℂ) μ μ := fun γ ↦ by
    have hpre : (modularPeriodAct γ) ⁻¹' torusUnitConeDomain = torusUnitConeDomain := by
      ext z; simp [mem_torusUnitConeDomain_iff, torusPeriodArea_modularPeriodAct]
    have hmp := (measurePreserving_modularPeriodAct γ).restrict_preimage
      measurableSet_torusUnitConeDomain
    rwa [hpre] at hmp
  have hmp_R : ∀ g : SL(2, ℝ), MeasurePreserving (g • · : ℂ × ℂ → ℂ × ℂ) μ μ := fun g ↦ by
    have hpre : (torusRealMatAct g.val) ⁻¹' torusUnitConeDomain = torusUnitConeDomain := by
      ext z; exact torusRealMatAct_mem_unitConeDomain g
    have hmp := (measurePreserving_torusRealMatAct_sl2 g).restrict_preimage
      measurableSet_torusUnitConeDomain
    rwa [hpre] at hmp
  have _ : MeasurableConstSMul (SL(2, ℤ)) (ℂ × ℂ) := ⟨fun γ ↦ (hmp_Z γ).measurable⟩
  have _ : MeasurableConstSMul (SL(2, ℝ)) (ℂ × ℂ) := ⟨fun g ↦ (hmp_R g).measurable⟩
  have _ : SMulInvariantMeasure (SL(2, ℤ)) (ℂ × ℂ) μ :=
    ⟨fun γ _ hs ↦ (hmp_Z γ).measure_preimage hs.nullMeasurableSet⟩
  have _ : SMulInvariantMeasure (SL(2, ℝ)) (ℂ × ℂ) μ :=
    ⟨fun g _ hs ↦ (hmp_R g).measure_preimage hs.nullMeasurableSet⟩
  have _ : SMulCommClass (SL(2, ℝ)) (SL(2, ℤ)) (ℂ × ℂ) :=
    ⟨fun g γ z ↦ (modularPeriodAct_torusRealMatAct γ g.val z).symm⟩
  have _ : Countable (Matrix (Fin 2) (Fin 2) ℤ) :=
    inferInstanceAs (Countable (Fin 2 → Fin 2 → ℤ))
  have _ : Countable (SL(2, ℤ)) :=
    inferInstanceAs (Countable {M : Matrix (Fin 2) (Fin 2) ℤ // M.det = 1})
  have hfd : IsFundamentalDomain (SL(2, ℤ)) torusUnitConeFundDomain μ :=
    IsFundamentalDomain.mk''
      measurableSet_torusUnitConeFundDomain.nullMeasurableSet
      (ae_restrict_of_forall_mem measurableSet_torusUnitConeDomain fun _ hz ↦
        exists_modularPeriodAct_mem_torusUnitConeFundDomain hz)
      (fun γ hγ ↦ by
        change μ (modularPeriodAct γ '' torusUnitConeFundDomain ∩ torusUnitConeFundDomain) = 0
        exact nonpos_iff_eq_zero.mp
          ((Measure.restrict_apply_le _ _).trans_eq
            (volume_inter_modularPeriodAct_torusUnitConeFundDomain hγ)))
      (fun γ ↦ (hmp_Z γ).quasiMeasurePreserving)
  let B : Set (ℂ × ℂ) := unitTorusConeProj ⁻¹' A ∩ torusUnitConeDomain
  have hB_meas : MeasurableSet B :=
    (measurable_unitTorusConeProj hA).inter measurableSet_torusUnitConeDomain
  have hB_inv : ∀ γ : SL(2, ℤ), (fun z : ℂ × ℂ ↦ γ • z) ⁻¹' B = B := fun γ ↦ by
    ext z
    simp only [B, mem_preimage, mem_inter_iff, mem_torusUnitConeDomain_iff]
    change (unitTorusConeProj (modularPeriodAct γ z) ∈ A ∧
        0 < torusPeriodArea (modularPeriodAct γ z) ∧ torusPeriodArea (modularPeriodAct γ z) ≤ 1) ↔
      (unitTorusConeProj z ∈ A ∧ 0 < torusPeriodArea z ∧ torusPeriodArea z ≤ 1)
    rw [torusPeriodArea_modularPeriodAct]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦
        ⟨by rwa [unitTorusConeProj_modularPeriodAct γ (mem_torusPeriodDomain_iff.mpr h2)] at h1,
          h2, h3⟩,
      fun ⟨h1, h2, h3⟩ ↦
        ⟨by rwa [unitTorusConeProj_modularPeriodAct γ (mem_torusPeriodDomain_iff.mpr h2)],
          h2, h3⟩⟩
  have hEq := hfd.measure_set_eq (hfd.smul_of_comm h) hB_meas hB_inv
  have hlhs : volume (unitTorusConeProj ⁻¹' ((h • ·) ⁻¹' A) ∩ torusUnitConeFundDomain) =
      μ (B ∩ h • torusUnitConeFundDomain) := by
    have hpre_eq : (h • · : ℂ × ℂ → ℂ × ℂ) ⁻¹' (B ∩ h • torusUnitConeFundDomain) =
        unitTorusConeProj ⁻¹' ((h • ·) ⁻¹' A) ∩ torusUnitConeFundDomain := by
      ext z
      simp only [B, mem_preimage, mem_inter_iff, Set.mem_smul_set_iff_inv_smul_mem, inv_smul_smul]
      refine ⟨fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨?_, h3⟩, fun ⟨h1, h3⟩ ↦ ?_⟩
      · have hact : unitTorusConeProj (h • z) = h • unitTorusConeProj z :=
          unitTorusConeProj_torusRealMatAct h (mem_torusPeriodDomain_iff.mpr
            (mem_torusUnitConeDomain_iff.mp (torusUnitConeFundDomain_subset_unitConeDomain h3)).1)
        rwa [← hact]
      · have hzc := torusUnitConeFundDomain_subset_unitConeDomain h3
        have hact : unitTorusConeProj (h • z) = h • unitTorusConeProj z :=
          unitTorusConeProj_torusRealMatAct h
            (mem_torusPeriodDomain_iff.mpr (mem_torusUnitConeDomain_iff.mp hzc).1)
        exact ⟨⟨by rwa [hact], (torusRealMatAct_mem_unitConeDomain h).mpr hzc⟩, h3⟩
    have hbm : MeasurableSet (B ∩ h • torusUnitConeFundDomain) :=
      hB_meas.inter <| by
        rw [← Set.preimage_smul_inv]
        exact (hmp_R h⁻¹).measurable measurableSet_torusUnitConeFundDomain
    rw [← (hmp_R h).measure_preimage hbm.nullMeasurableSet, hpre_eq,
      Measure.restrict_apply ((measurable_unitTorusConeProj (hmeas_h hA)).inter
        measurableSet_torusUnitConeFundDomain),
      inter_eq_left.mpr (inter_subset_right.trans torusUnitConeFundDomain_subset_unitConeDomain)]
  have hrhs : volume (unitTorusConeProj ⁻¹' A ∩ torusUnitConeFundDomain) =
      μ (B ∩ torusUnitConeFundDomain) := by
    rw [Measure.restrict_apply (hB_meas.inter measurableSet_torusUnitConeFundDomain)]
    congr 1; ext z; simp only [B, mem_inter_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨⟨h1, torusUnitConeFundDomain_subset_unitConeDomain h2⟩, h2⟩,
        torusUnitConeFundDomain_subset_unitConeDomain h2⟩,
      fun ⟨⟨⟨h1, _⟩, h2⟩, _⟩ ↦ ⟨h1, h2⟩⟩
  rw [hlhs, hrhs, hEq]

end MasurVeechProbability

end Dynamics
