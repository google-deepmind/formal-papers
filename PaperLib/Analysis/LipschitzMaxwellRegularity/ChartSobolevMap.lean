module

public import PaperLib.Analysis.LipschitzMaxwellRegularity.InterfaceChartMeasure
public import PaperLib.Analysis.LipschitzMaxwellRegularity.Defs.SobolevGraph
public import TauCeti.Analysis.Sobolev.Wkp.Basic
public import TauCeti.Analysis.Sobolev.W1p.ChangeOfVariables
public import TauCeti.Analysis.Sobolev.W1p.Zero

import Mathlib.Analysis.Calculus.LineDeriv.Basic
import TauCeti.Analysis.Calculus.LineDeriv.Measurable
import TauCeti.Analysis.Calculus.Rademacher
import TauCeti.Analysis.Sobolev.Leibniz
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Assembly
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Basic
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Classical
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Contraction
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Examples
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Iterated
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Seminorm
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Quantitative $W^{2,2}$ Chart Pullbacks and Sobolev Jet Bridges

This module supplies the Sobolev-space bridge and $C^{1,1}$ change-of-variables infrastructure
between the weak-derivative / Sobolev-jet predicates of `LipschitzMaxwellRegularity` and the
`TauCeti.W1p`, `TauCeti.W1p0`, and `TauCeti.Wkp` spaces:

* `MeasureTheory.exists_lp_lipschitzOnWith_smul_norm_le`: quantitative $L^2$ norm bound for the
  weak directional derivative of a product with a bounded Lipschitz coefficient.
* `MeasureTheory.exists_wkp_two_of_entry_weakLineDeriv`: assembly of a $W^{2,2}(\Omega)$ element
  from its $W^{1,2}(\Omega)$ first-order part and $L^2(\Omega)$ second partial derivatives, with
  explicit Hilbert-Schmidt and Sobolev norm bounds.
* `MeasureTheory.exists_wkp_two_comp_of_lipschitzOnWith_fderiv`,
  `MeasureTheory.exists_wkp_two_comp_chartUnflatten`,
  `MeasureTheory.exists_wkp_two_comp_chartFlatten`: quantitative $W^{2,2}$ pullbacks along $C^{1,1}$
  diffeomorphisms and boundary graph charts.
* `MeasureTheory.hasMultiIndexWeakDeriv_unit_iff_hasWeakLineDerivOn`,
  `MeasureTheory.exists_w1p0_real_imag_of_memComplexSobolevH01On`,
  `MeasureTheory.exists_hasComplexSobolevJetScalarOn_two_of_wkp`: exact bridges between
  `HasMultiIndexWeakDeriv`, `MemComplexSobolevH01On`, `HasWeakGradScalarOn`,
  `HasComplexSobolevJetScalarOn`, and `TauCeti.W1p0` / `TauCeti.Wkp`.
-/

@[expose] public section

namespace MeasureTheory

open Filter Set TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace NNReal Topology

section QuantitativeWkpAssembly

private lemma norm_op_sq_le_sum_entry_sq (A : Euclid3 →L[ℝ] Euclid3) :
    ‖A‖ ^ 2 ≤ ∑ i : Fin 3, ∑ j : Fin 3,
      ⟪A (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ ^ 2 := by
  let S : ℝ := ∑ i : Fin 3, ∑ j : Fin 3,
    ⟪A (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hop : ‖A‖ ≤ Real.sqrt S := by
    refine ContinuousLinearMap.opNorm_le_bound A (Real.sqrt_nonneg S) fun v ↦ ?_
    refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (Real.sqrt_nonneg S) (norm_nonneg v)) ?_
    rw [mul_pow, Real.sq_sqrt hS]
    have hv_exp : v = ∑ i : Fin 3, v i • EuclideanSpace.single i 1 := by
      ext k
      simp [Finset.sum_apply, Pi.single_apply]
    have hAv_sq : ‖A v‖ ^ 2 = ∑ j : Fin 3,
        (∑ i : Fin 3, v i * ⟪A (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj : A v j = ⟪A v, EuclideanSpace.single j 1⟫_ℝ := by
        simp [PiLp.inner_apply, PiLp.single_apply]
      rw [Real.norm_eq_abs, sq_abs, hj]
      congr 1
      conv_lhs => rw [hv_exp]
      rw [map_sum, sum_inner]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, real_inner_smul_left]
    rw [hAv_sq]
    have hcs : ∀ j : Fin 3,
        (∑ i : Fin 3, v i * ⟪A (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ) ^ 2 ≤
          (∑ i : Fin 3, v i ^ 2) *
            ∑ i : Fin 3, ⟪A (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ ^ 2 :=
      fun j ↦ Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun i ↦ v i) (fun i ↦ ⟪A (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ)
    have hvn : ∑ i : Fin 3, v i ^ 2 = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]
    calc ∑ j : Fin 3,
            (∑ i : Fin 3,
              v i * ⟪A (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ) ^ 2
        ≤ ∑ j : Fin 3, (∑ i : Fin 3, v i ^ 2) *
            ∑ i : Fin 3, ⟪A (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ ^ 2 :=
          Finset.sum_le_sum fun j _ ↦ hcs j
      _ = (∑ i : Fin 3, v i ^ 2) *
            ∑ j : Fin 3, ∑ i : Fin 3,
              ⟪A (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ ^ 2 := by
          rw [← Finset.mul_sum]
      _ = S * ‖v‖ ^ 2 := by
          rw [hvn, mul_comm]
          congr 1
          exact Finset.sum_comm
  calc ‖A‖ ^ 2 ≤ (Real.sqrt S) ^ 2 := pow_le_pow_left₀ (norm_nonneg A) hop 2
    _ = S := Real.sq_sqrt hS

/-- Quantitative $L^2$ norm bound for the weak directional derivative of a product `ψ * u` where
`ψ` is bounded by `M` and `K`-Lipschitz on an open set `Ω ⊆ ℝ³`. -/
theorem exists_lp_lipschitzOnWith_smul_norm_le {Ω : Opens Euclid3}
    {u u' ψ : Euclid3 → ℝ} {v : Euclid3} {K : ℝ≥0} {M : ℝ} (hM : 0 ≤ M)
    (h : TauCeti.HasWeakLineDerivOn volume Ω u u' v) (hψ : LipschitzOnWith K ψ Ω)
    (hψb : ∀ x ∈ (Ω : Set Euclid3), |ψ x| ≤ M)
    (hu : MemLp u 2 (volume.restrict Ω)) (hu' : MemLp u' 2 (volume.restrict Ω)) :
    ∃ G : Lp ℝ 2 (volume.restrict Ω),
      TauCeti.HasWeakLineDerivOn volume Ω (fun x ↦ ψ x * u x) G v ∧
      ‖G‖ ≤ M * ‖hu'.toLp u'‖ + (K : ℝ) * ‖v‖ * ‖hu.toLp u‖ := by
  have hΩm : MeasurableSet (Ω : Set Euclid3) := Ω.isOpen.measurableSet
  have hψ_top : MemLp ψ ⊤ (volume.restrict Ω) :=
    memLp_top_of_bound (hψ.continuousOn.aestronglyMeasurable hΩm) M
      ((ae_restrict_mem hΩm).mono fun x hx ↦ by simpa [Real.norm_eq_abs] using hψb x hx)
  have h1 : MemLp (fun x ↦ ψ x * u' x) 2 (volume.restrict Ω) := hψ_top.smul (r := 2) hu'
  have h2 : MemLp (fun x ↦ lineDeriv ℝ ψ x v * u x) 2 (volume.restrict Ω) :=
    (hψ.memLp_lineDeriv Ω.isOpen v).smul (r := 2) hu
  have hsum : MemLp (fun x ↦ ψ x * u' x + lineDeriv ℝ ψ x v * u x) 2 (volume.restrict Ω) :=
    h1.add h2
  refine ⟨hsum.toLp _, ?_, ?_⟩
  · simpa only [smul_eq_mul] using
      (h.lipschitzOnWith_smul hψ).congr_ae_deriv hsum.coeFn_toLp.symm
  · have hG_eq : hsum.toLp _ = h1.toLp _ + h2.toLp _ := (MemLp.toLp_add h1 h2).symm
    have h1_le : ‖h1.toLp _‖ ≤ M * ‖hu'.toLp u'‖ := by
      have hae : ∀ᵐ x ∂volume.restrict Ω,
          ‖h1.toLp _ x‖ ≤ M * ‖hu'.toLp u' x‖ := by
        filter_upwards [h1.coeFn_toLp, hu'.coeFn_toLp, ae_restrict_mem hΩm] with x hx1 hxu' hxΩ
        rw [hx1, hxu', Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hψb x hxΩ) (abs_nonneg _)
      have hlp := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (Lp.aestronglyMeasurable _) hae 2
      rw [Lp.norm_def, Lp.norm_def]
      calc (eLpNorm (h1.toLp _) 2 (volume.restrict Ω)).toReal
          ≤ (ENNReal.ofReal M * eLpNorm (hu'.toLp u') 2 (volume.restrict Ω)).toReal :=
            ENNReal.toReal_mono
              (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top _)) hlp
        _ = M * (eLpNorm (hu'.toLp u') 2 (volume.restrict Ω)).toReal := by
            rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM]
    have h2_le : ‖h2.toLp _‖ ≤ (K : ℝ) * ‖v‖ * ‖hu.toLp u‖ := by
      have hae : ∀ᵐ x ∂volume.restrict Ω,
          ‖h2.toLp _ x‖ ≤ ((K : ℝ) * ‖v‖) * ‖hu.toLp u x‖ := by
        filter_upwards [h2.coeFn_toLp, hu.coeFn_toLp, ae_restrict_mem hΩm] with x hx2 hxu hxΩ
        rw [hx2, hxu, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        have hld : |lineDeriv ℝ ψ x v| ≤ (K : ℝ) * ‖v‖ := by
          simpa [Real.norm_eq_abs] using
            norm_lineDeriv_le_of_lipschitzOn ℝ (Ω.isOpen.mem_nhds hxΩ) hψ (v := v)
        exact mul_le_mul_of_nonneg_right hld (abs_nonneg _)
      have hlp := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (Lp.aestronglyMeasurable _) hae 2
      rw [Lp.norm_def, Lp.norm_def]
      calc (eLpNorm (h2.toLp _) 2 (volume.restrict Ω)).toReal
          ≤ (ENNReal.ofReal ((K : ℝ) * ‖v‖) *
              eLpNorm (hu.toLp u) 2 (volume.restrict Ω)).toReal :=
            ENNReal.toReal_mono
              (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top _)) hlp
        _ = (K : ℝ) * ‖v‖ * (eLpNorm (hu.toLp u) 2 (volume.restrict Ω)).toReal := by
            rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    calc ‖hsum.toLp _‖ = ‖h1.toLp _ + h2.toLp _‖ := by rw [hG_eq]
      _ ≤ ‖h1.toLp _‖ + ‖h2.toLp _‖ := norm_add_le _ _
      _ ≤ M * ‖hu'.toLp u'‖ + (K : ℝ) * ‖v‖ * ‖hu.toLp u‖ := add_le_add h1_le h2_le

/-- Assemble a `W^{2,2}(Ω)` element from a `W^{1,2}(Ω)` function `u` and its `9` weak second
partial derivatives `G i j ∈ L²(Ω)`, together with quantitative Hilbert-Schmidt and Sobolev norm
bounds. -/
theorem exists_wkp_two_of_entry_weakLineDeriv {Ω : Opens Euclid3}
    (u : TauCeti.W1p volume Ω 2) (G : Fin 3 → Fin 3 → Lp ℝ 2 (volume.restrict Ω))
    (hG : ∀ i j : Fin 3, TauCeti.HasWeakLineDerivOn volume Ω
      (fun x ↦ ⟪TauCeti.W1p.gradient u x, EuclideanSpace.single j 1⟫_ℝ) (G i j)
      (EuclideanSpace.single i 1)) :
    ∃ W : TauCeti.Wkp volume Ω 2 2,
      TauCeti.Wkp.lowerOrder 1 W = u ∧
      ‖TauCeti.Wkp.iteratedGradient 1 W‖ ^ 2 ≤ ∑ i : Fin 3, ∑ j : Fin 3, ‖G i j‖ ^ 2 ∧
      ‖W‖ ≤ ‖u‖ + ∑ i : Fin 3, ∑ j : Fin 3, ‖G i j‖ := by
  let b : OrthonormalBasis (Fin 3) ℝ Euclid3 := EuclideanSpace.basisFun (Fin 3) ℝ
  have hb : ∀ i : Fin 3, b i = EuclideanSpace.single i 1 := fun i ↦ by
    ext k; simp [b, PiLp.single_apply, eq_comm]
  obtain ⟨W, hW⟩ := TauCeti.W1p.exists_lowerOrder_eq_of_forall_hasWeakLineDerivOn u b fun i j ↦
    ⟨G i j, by simpa only [hb] using hG i j⟩
  have hentry : ∀ i j : Fin 3,
      (fun x ↦ ⟪TauCeti.Wkp.iteratedGradient 1 W x (EuclideanSpace.single i 1),
          EuclideanSpace.single j 1⟫_ℝ) =ᵐ[volume.restrict Ω] G i j := fun i j ↦ by
    have h1 : TauCeti.HasWeakLineDerivOn volume Ω
        (fun x ↦ ⟪TauCeti.W1p.gradient u x, EuclideanSpace.single j 1⟫_ℝ)
        (fun x ↦ ⟪TauCeti.Wkp.iteratedGradient 1 W x (EuclideanSpace.single i 1),
          EuclideanSpace.single j 1⟫_ℝ) (EuclideanSpace.single i 1) := by
      let ej : Euclid3 := EuclideanSpace.single j 1
      let ei : Euclid3 := EuclideanSpace.single i 1
      have h := ((TauCeti.Wkp.hasWeakFDerivOn_iteratedGradient 0 W).clm_comp
        (innerSL ℝ ej)).hasWeakLineDerivOn ei
      rw [hW, TauCeti.Wkp.iteratedGradient_zero u] at h
      have h' : TauCeti.HasWeakLineDerivOn volume Ω
          (fun x ↦ ⟪ej, TauCeti.W1p.gradient u x⟫_ℝ)
          (fun x ↦ ⟪ej, TauCeti.Wkp.iteratedGradient 1 W x ei⟫_ℝ) ei := by
        simpa only [ContinuousLinearMap.comp_apply, innerSL_apply_apply] using h
      exact (h'.congr_ae (Eventually.of_forall fun x ↦ real_inner_comm _ _)).congr_ae_deriv
        (Eventually.of_forall fun x ↦ real_inner_comm _ _)
    exact h1.ae_eq (hG i j)
  have hsq : ‖TauCeti.Wkp.iteratedGradient 1 W‖ ^ 2 ≤
      ∑ i : Fin 3, ∑ j : Fin 3, ‖G i j‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq (TauCeti.Wkp.iteratedGradient 1 W)]
    have hG_int : ∀ i j : Fin 3, Integrable (fun x ↦ ‖G i j x‖ ^ 2) (volume.restrict Ω) :=
      fun i j ↦ (Lp.memLp (G i j)).norm.integrable_sq
    have hsum_int : Integrable (fun x ↦ ∑ i : Fin 3, ∑ j : Fin 3, ‖G i j x‖ ^ 2)
        (volume.restrict Ω) :=
      integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hG_int i j
    have hae_le : ∀ᵐ x ∂volume.restrict Ω,
        ‖TauCeti.Wkp.iteratedGradient 1 W x‖ ^ 2 ≤
          ∑ i : Fin 3, ∑ j : Fin 3, ‖G i j x‖ ^ 2 := by
      filter_upwards [ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦ hentry i j] with x hx
      refine (norm_op_sq_le_sum_entry_sq (TauCeti.Wkp.iteratedGradient 1 W x)).trans_eq ?_
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hx i j, Real.norm_eq_abs, sq_abs]
    calc ∫ x in Ω, ‖TauCeti.Wkp.iteratedGradient 1 W x‖ ^ 2
        ≤ ∫ x in Ω, ∑ i : Fin 3, ∑ j : Fin 3, ‖G i j x‖ ^ 2 :=
          integral_mono_ae (Lp.memLp (TauCeti.Wkp.iteratedGradient 1 W)).norm.integrable_sq
            hsum_int hae_le
      _ = ∑ i : Fin 3, ∑ j : Fin 3, ∫ x in Ω, ‖G i j x‖ ^ 2 := by
          rw [integral_finsetSum _ fun i _ ↦
            integrable_finsetSum _ fun j _ ↦ hG_int i j]
          refine Finset.sum_congr rfl fun i _ ↦ integral_finsetSum _ fun j _ ↦ hG_int i j
      _ = ∑ i : Fin 3, ∑ j : Fin 3, ‖G i j‖ ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
            Lp.integral_norm_sq_eq_norm_sq (G i j)
  have hhess_le : ‖TauCeti.Wkp.iteratedGradient 1 W‖ ≤
      ∑ i : Fin 3, ∑ j : Fin 3, ‖G i j‖ := by
    have hnonneg : 0 ≤ ∑ i : Fin 3, ∑ j : Fin 3, ‖G i j‖ :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    refine le_of_pow_le_pow_left₀ two_ne_zero hnonneg ?_
    refine hsq.trans ?_
    have h1 : ∀ a : Fin 3 → ℝ, (∀ i, 0 ≤ a i) →
        ∑ i : Fin 3, a i ^ 2 ≤ (∑ i : Fin 3, a i) ^ 2 := fun a ha ↦ by
      simp only [Fin.sum_univ_three]
      nlinarith [ha 0, ha 1, ha 2]
    have h2 : ∑ i : Fin 3, ∑ j : Fin 3, ‖G i j‖ ^ 2 ≤
        ∑ i : Fin 3, (∑ j : Fin 3, ‖G i j‖) ^ 2 :=
      Finset.sum_le_sum fun i _ ↦ h1 (fun j ↦ ‖G i j‖) (fun j ↦ norm_nonneg _)
    exact h2.trans (h1 (fun i ↦ ∑ j : Fin 3, ‖G i j‖)
      (fun i ↦ Finset.sum_nonneg fun j _ ↦ norm_nonneg _))
  refine ⟨W, hW, hsq, ?_⟩
  have htot := TauCeti.Wkp.norm_le_norm_lowerOrder_add_norm_iteratedGradient 1 W
  rw [hW] at htot
  exact htot.trans (add_le_add le_rfl hhess_le)

end QuantitativeWkpAssembly

section QuantitativeC11Pullback

private lemma norm_w1p_lineDeriv_le {V : Opens Euclid3} (u : TauCeti.Wkp volume V 2 2)
    (k : Fin 3) :
    ∃ d : TauCeti.W1p volume V 2,
      TauCeti.W1p.value d =ᵐ[volume.restrict V]
        (fun y ↦ ⟪TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 u) y,
          EuclideanSpace.single k 1⟫_ℝ) ∧
      ‖d‖ ≤ ‖u‖ := by
  let ek : Euclid3 := EuclideanSpace.single k 1
  have hek : ‖ek‖ = 1 := by
    simp [ek, PiLp.norm_single]
  obtain ⟨d, hd_val, hd_grad⟩ :=
    TauCeti.Wkp.exists_hasWeakLineDerivOn_value_and_inner_gradient_ae_eq u ek
  have hval_ae : TauCeti.W1p.value d =ᵐ[volume.restrict V]
      (fun y ↦ ⟪TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 u) y, ek⟫_ℝ) := by
    have h1 : TauCeti.HasWeakLineDerivOn volume V (TauCeti.Wkp.value 2 u)
        (fun y ↦ ⟪TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 u) y, ek⟫_ℝ) ek := by
      have h := (TauCeti.W1p.hasWeakFDerivOn (TauCeti.Wkp.lowerOrder 1 u)).hasWeakLineDerivOn ek
      rw [TauCeti.Wkp.value_lowerOrder_one] at h
      simpa only [innerSL_apply_apply] using h
    exact hd_val.ae_eq h1
  have hval_norm : ‖TauCeti.W1p.value d‖ ≤ ‖TauCeti.Wkp.lowerOrder 1 u‖ := by
    have hle : ∀ᵐ y ∂volume.restrict V,
        ‖TauCeti.W1p.value d y‖ ≤ ‖TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 u) y‖ := by
      filter_upwards [hval_ae] with y hy
      rw [hy, Real.norm_eq_abs]
      simpa [hek] using abs_real_inner_le_norm
        (TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 u) y) ek
    exact (Lp.norm_le_norm_of_ae_le hle).trans (TauCeti.W1p.norm_gradient_le _)
  have hgrad_norm : ‖TauCeti.W1p.gradient d‖ ≤ ‖TauCeti.Wkp.iteratedGradient 1 u‖ := by
    let b : OrthonormalBasis (Fin 3) ℝ Euclid3 := EuclideanSpace.basisFun (Fin 3) ℝ
    have hle : ∀ᵐ y ∂volume.restrict V,
        ‖TauCeti.W1p.gradient d y‖ ≤ ‖TauCeti.Wkp.iteratedGradient 1 u y‖ := by
      filter_upwards [ae_all_iff.2 fun i : Fin 3 ↦ hd_grad (b i)] with y hy
      have heq : TauCeti.W1p.gradient d y =
          (TauCeti.Wkp.iteratedGradient 1 u y).adjoint ek := by
        refine InnerProductSpace.ext_inner_right_basis b.toBasis fun i ↦ ?_
        simpa only [OrthonormalBasis.coe_toBasis, ContinuousLinearMap.adjoint_inner_right,
          real_inner_comm (b i)] using hy i
      rw [heq]
      calc ‖(TauCeti.Wkp.iteratedGradient 1 u y).adjoint ek‖
          ≤ ‖(TauCeti.Wkp.iteratedGradient 1 u y).adjoint‖ * ‖ek‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ = ‖TauCeti.Wkp.iteratedGradient 1 u y‖ := by
            rw [LinearIsometryEquiv.norm_map, hek, mul_one]
    exact Lp.norm_le_norm_of_ae_le hle
  refine ⟨d, hval_ae, ?_⟩
  refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg u) ?_
  rw [TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq d,
    TauCeti.Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq 1 u]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) hval_norm 2)
    (pow_le_pow_left₀ (norm_nonneg _) hgrad_norm 2)

private theorem exists_wkp_two_comp_aux {U V : Opens Euclid3}
    {Φ : Euclid3 → Euclid3} {L M_T : ℝ} {K : ℝ≥0}
    (hMT_nonneg : 0 ≤ M_T)
    (hΦ_meas : AEMeasurable Φ (volume.restrict U))
    (hmap_ac : Measure.map Φ (volume.restrict U) ≪ volume.restrict V)
    (hL : ∀ x ∈ (U : Set Euclid3), ‖fderiv ℝ Φ x‖ ≤ L)
    (hK : LipschitzOnWith K (fderiv ℝ Φ) U)
    (T : TauCeti.W1p volume V 2 →L[ℝ] TauCeti.W1p volume U 2)
    (hT_le : ∀ v : TauCeti.W1p volume V 2, ‖T v‖ ≤ M_T * ‖v‖)
    (hT_val : ∀ v : TauCeti.W1p volume V 2,
      TauCeti.W1p.value (T v) =ᵐ[volume.restrict U] (fun x ↦ TauCeti.W1p.value v (Φ x)))
    (hT_grad : ∀ v : TauCeti.W1p volume V 2,
      TauCeti.W1p.gradient (T v) =ᵐ[volume.restrict U]
        (fun x ↦ (fderiv ℝ Φ x).adjoint (TauCeti.W1p.gradient v (Φ x))))
    (u : TauCeti.Wkp volume V 2 2) :
    ∃ w : TauCeti.Wkp volume U 2 2,
      TauCeti.Wkp.lowerOrder 1 w = T (TauCeti.Wkp.lowerOrder 1 u) ∧
      TauCeti.Wkp.value 2 w =ᵐ[volume.restrict U] (fun x ↦ TauCeti.Wkp.value 2 u (Φ x)) ∧
      ‖w‖ ≤ M_T * (1 + 27 * (max 0 L + (K : ℝ))) * ‖u‖ := by
  let u₁ : TauCeti.W1p volume V 2 := TauCeti.Wkp.lowerOrder 1 u
  let w₁ : TauCeti.W1p volume U 2 := T u₁
  choose d hd_ae hd_norm using norm_w1p_lineDeriv_le u
  let a : Fin 3 → Fin 3 → Euclid3 → ℝ :=
    fun j k x ↦ ⟪fderiv ℝ Φ x (EuclideanSpace.single j 1), EuclideanSpace.single k 1⟫_ℝ
  have he_norm : ∀ m : Fin 3, ‖(EuclideanSpace.single m 1 : Euclid3)‖ = 1 := fun m ↦ by
    simp [PiLp.norm_single]
  have ha_bd : ∀ j k : Fin 3, ∀ x ∈ (U : Set Euclid3), |a j k x| ≤ max 0 L := fun j k x hx ↦ by
    calc |a j k x|
        ≤ ‖fderiv ℝ Φ x (EuclideanSpace.single j 1)‖ * ‖(EuclideanSpace.single k 1 : Euclid3)‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ (‖fderiv ℝ Φ x‖ * ‖(EuclideanSpace.single j 1 : Euclid3)‖) *
            ‖(EuclideanSpace.single k 1 : Euclid3)‖ := by
          gcongr; exact ContinuousLinearMap.le_opNorm _ _
      _ = ‖fderiv ℝ Φ x‖ := by rw [he_norm j, he_norm k, mul_one, mul_one]
      _ ≤ L := hL x hx
      _ ≤ max 0 L := le_max_right 0 L
  have ha_lip : ∀ j k : Fin 3, LipschitzOnWith K (a j k) U := fun j k ↦ by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    rw [Real.dist_eq]
    have hsub : a j k x - a j k y =
        ⟪(fderiv ℝ Φ x - fderiv ℝ Φ y) (EuclideanSpace.single j 1),
          EuclideanSpace.single k 1⟫_ℝ := by
      simp [a, inner_sub_left]
    rw [hsub]
    calc |⟪(fderiv ℝ Φ x - fderiv ℝ Φ y) (EuclideanSpace.single j 1),
              EuclideanSpace.single k 1⟫_ℝ|
        ≤ ‖(fderiv ℝ Φ x - fderiv ℝ Φ y) (EuclideanSpace.single j 1)‖ *
            ‖(EuclideanSpace.single k 1 : Euclid3)‖ := abs_real_inner_le_norm _ _
      _ ≤ (‖fderiv ℝ Φ x - fderiv ℝ Φ y‖ * ‖(EuclideanSpace.single j 1 : Euclid3)‖) *
            ‖(EuclideanSpace.single k 1 : Euclid3)‖ := by
          gcongr; exact ContinuousLinearMap.le_opNorm _ _
      _ = dist (fderiv ℝ Φ x) (fderiv ℝ Φ y) := by
          rw [he_norm j, he_norm k, mul_one, mul_one, dist_eq_norm]
      _ ≤ (K : ℝ) * dist x y := hK.dist_le_mul x hx y hy
  have hprod : ∀ i j k : Fin 3, ∃ G : Lp ℝ 2 (volume.restrict U),
      TauCeti.HasWeakLineDerivOn volume U
        (fun x ↦ a j k x * TauCeti.W1p.value (T (d k)) x) G (EuclideanSpace.single i 1) ∧
      ‖G‖ ≤ (max 0 L + (K : ℝ)) * M_T * ‖u‖ := fun i j k ↦ by
    let v_k : TauCeti.W1p volume U 2 := T (d k)
    have hderiv : TauCeti.HasWeakLineDerivOn volume U (TauCeti.W1p.value v_k)
        (fun x ↦ ⟪TauCeti.W1p.gradient v_k x, EuclideanSpace.single i 1⟫_ℝ)
        (EuclideanSpace.single i 1) := by
      simpa only [innerSL_apply_apply] using
        (TauCeti.W1p.hasWeakFDerivOn v_k).hasWeakLineDerivOn (EuclideanSpace.single i 1)
    have hu_lp : MemLp (TauCeti.W1p.value v_k) 2 (volume.restrict U) := Lp.memLp _
    have hu'_lp : MemLp (fun x ↦ ⟪TauCeti.W1p.gradient v_k x, EuclideanSpace.single i 1⟫_ℝ)
        2 (volume.restrict U) := (Lp.memLp (TauCeti.W1p.gradient v_k)).inner_const _
    obtain ⟨G, hG_wd, hG_norm⟩ := exists_lp_lipschitzOnWith_smul_norm_le (le_max_left 0 L)
      hderiv (ha_lip j k) (ha_bd j k) hu_lp hu'_lp
    have hu_eq : ‖hu_lp.toLp _‖ = ‖TauCeti.W1p.value v_k‖ := by
      congr 1; exact Lp.ext hu_lp.coeFn_toLp
    have hu'_le : ‖hu'_lp.toLp _‖ ≤ ‖TauCeti.W1p.gradient v_k‖ := by
      refine Lp.norm_le_norm_of_ae_le ?_
      filter_upwards [hu'_lp.coeFn_toLp] with x hx
      rw [hx, Real.norm_eq_abs]
      simpa [he_norm i] using abs_real_inner_le_norm (TauCeti.W1p.gradient v_k x)
        (EuclideanSpace.single i 1)
    have hv_le : ‖v_k‖ ≤ M_T * ‖u‖ :=
      (hT_le (d k)).trans (mul_le_mul_of_nonneg_left (hd_norm k) hMT_nonneg)
    refine ⟨G, hG_wd, hG_norm.trans ?_⟩
    rw [hu_eq, he_norm i, mul_one]
    calc max 0 L * ‖hu'_lp.toLp _‖ + (K : ℝ) * ‖TauCeti.W1p.value v_k‖
        ≤ max 0 L * ‖TauCeti.W1p.gradient v_k‖ + (K : ℝ) * ‖TauCeti.W1p.value v_k‖ :=
          add_le_add (mul_le_mul_of_nonneg_left hu'_le (le_max_left 0 L)) le_rfl
      _ ≤ max 0 L * ‖v_k‖ + (K : ℝ) * ‖v_k‖ :=
          add_le_add
            (mul_le_mul_of_nonneg_left (TauCeti.W1p.norm_gradient_le v_k) (le_max_left 0 L))
            (mul_le_mul_of_nonneg_left (TauCeti.W1p.norm_value_le v_k) K.coe_nonneg)
      _ = (max 0 L + (K : ℝ)) * ‖v_k‖ := by ring
      _ ≤ (max 0 L + (K : ℝ)) * (M_T * ‖u‖) :=
          mul_le_mul_of_nonneg_left hv_le (add_nonneg (le_max_left 0 L) K.coe_nonneg)
      _ = (max 0 L + (K : ℝ)) * M_T * ‖u‖ := by ring
  choose Gijk hGijk_wd hGijk_norm using hprod
  let Gij := fun i j : Fin 3 ↦ Gijk i j 0 + Gijk i j 1 + Gijk i j 2
  have hw₁_ae : ∀ j : Fin 3,
      (fun x ↦ ⟪TauCeti.W1p.gradient w₁ x, EuclideanSpace.single j 1⟫_ℝ) =ᵐ[volume.restrict U]
        (fun x ↦ ∑ k : Fin 3, a j k x * TauCeti.W1p.value (T (d k)) x) := fun j ↦ by
    filter_upwards [hT_grad u₁,
      ae_all_iff.2 fun k : Fin 3 ↦ hT_val (d k),
      ae_all_iff.2 fun k : Fin 3 ↦ ae_comp_of_map_absolutelyContinuous
        hΦ_meas hmap_ac (hd_ae k)]
        with x hgrad hval hdk
    rw [hgrad, ContinuousLinearMap.adjoint_inner_left]
    have hexp : fderiv ℝ Φ x (EuclideanSpace.single j 1) =
        ∑ k : Fin 3, a j k x • EuclideanSpace.single k 1 := by
      ext m
      simp [a, PiLp.inner_apply, Pi.single_apply]
    conv_lhs => rw [hexp]
    rw [inner_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [real_inner_smul_right, hval k, hdk k]
  have hGij_wd : ∀ i j : Fin 3, TauCeti.HasWeakLineDerivOn volume U
      (fun x ↦ ⟪TauCeti.W1p.gradient w₁ x, EuclideanSpace.single j 1⟫_ℝ) (Gij i j)
      (EuclideanSpace.single i 1) := fun i j ↦ by
    have hsum := ((hGijk_wd i j 0).add (hGijk_wd i j 1)).add (hGijk_wd i j 2)
    have hfn : ∀ᵐ x ∂volume.restrict U,
        (((fun y ↦ a j 0 y * TauCeti.W1p.value (T (d 0)) y) +
          (fun y ↦ a j 1 y * TauCeti.W1p.value (T (d 1)) y)) +
          (fun y ↦ a j 2 y * TauCeti.W1p.value (T (d 2)) y)) x =
        ⟪TauCeti.W1p.gradient w₁ x, EuclideanSpace.single j 1⟫_ℝ := by
      filter_upwards [hw₁_ae j] with x hx
      have h3 := Fin.sum_univ_three (fun k : Fin 3 ↦ a j k x * TauCeti.W1p.value (T (d k)) x)
      exact (hx.trans h3).symm
    have hder : ∀ᵐ x ∂volume.restrict U,
        (((Gijk i j 0 : Euclid3 → ℝ) + (Gijk i j 1 : Euclid3 → ℝ)) +
          (Gijk i j 2 : Euclid3 → ℝ)) x = (Gij i j : Euclid3 → ℝ) x := by
      filter_upwards [Lp.coeFn_add (Gijk i j 0 + Gijk i j 1) (Gijk i j 2),
        Lp.coeFn_add (Gijk i j 0) (Gijk i j 1)] with x h1 h2
      simp only [Pi.add_apply, Gij]
      rw [h1, Pi.add_apply, h2, Pi.add_apply]
    exact (hsum.congr_ae hfn).congr_ae_deriv hder
  obtain ⟨w, hw_lo, _, hw_norm⟩ := exists_wkp_two_of_entry_weakLineDeriv w₁ Gij hGij_wd
  have hw_val : TauCeti.Wkp.value 2 w =ᵐ[volume.restrict U]
      (fun x ↦ TauCeti.Wkp.value 2 u (Φ x)) := by
    rw [← TauCeti.Wkp.value_lowerOrder_one w, hw_lo]
    filter_upwards [hT_val u₁] with x hx
    rw [hx, TauCeti.Wkp.value_lowerOrder_one]
  have hw₁_le : ‖w₁‖ ≤ M_T * ‖u‖ :=
    (hT_le u₁).trans (mul_le_mul_of_nonneg_left (TauCeti.Wkp.norm_lowerOrder_le 1 u) hMT_nonneg)
  have hGij_le : ∀ i j : Fin 3, ‖Gij i j‖ ≤ 3 * ((max 0 L + (K : ℝ)) * M_T * ‖u‖) := fun i j ↦ by
    have h0 := hGijk_norm i j 0
    have h1 := hGijk_norm i j 1
    have h2 := hGijk_norm i j 2
    have htri : ‖Gij i j‖ ≤ ‖Gijk i j 0‖ + ‖Gijk i j 1‖ + ‖Gijk i j 2‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    linarith
  have hsum_le : ∑ i : Fin 3, ∑ j : Fin 3, ‖Gij i j‖ ≤
      27 * ((max 0 L + (K : ℝ)) * M_T * ‖u‖) := by
    calc ∑ i : Fin 3, ∑ j : Fin 3, ‖Gij i j‖
        ≤ ∑ _i : Fin 3, ∑ _j : Fin 3, (3 * ((max 0 L + (K : ℝ)) * M_T * ‖u‖)) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hGij_le i j
      _ = 27 * ((max 0 L + (K : ℝ)) * M_T * ‖u‖) := by simp; ring
  refine ⟨w, hw_lo, hw_val, ?_⟩
  calc ‖w‖ ≤ ‖w₁‖ + ∑ i : Fin 3, ∑ j : Fin 3, ‖Gij i j‖ := hw_norm
    _ ≤ M_T * ‖u‖ + 27 * ((max 0 L + (K : ℝ)) * M_T * ‖u‖) := add_le_add hw₁_le hsum_le
    _ = M_T * (1 + 27 * (max 0 L + (K : ℝ))) * ‖u‖ := by ring

/-- Quantitative $W^{2,2}$ change of variables along a $C^{1,1}$ map `Φ : ℝ³ → ℝ³`: if `Φ` is
differentiable and injective on open `U`, maps `U` into open `V`, satisfies `‖DΦ‖ ≤ L`,
`0 < c ≤ |det DΦ|`, and `DΦ` is `K`-Lipschitz on `U`, then precomposition pulls back any
`u ∈ W^{2,2}(V)` to `w ∈ W^{2,2}(U)` with explicit operator-norm bound. -/
theorem exists_wkp_two_comp_of_lipschitzOnWith_fderiv {U V : Opens Euclid3}
    {Φ : Euclid3 → Euclid3} {L c : ℝ} {K : ℝ≥0}
    (hΦ : DifferentiableOn ℝ Φ U) (hinj : InjOn Φ U) (hmaps : MapsTo Φ U V)
    (hL : ∀ x ∈ (U : Set Euclid3), ‖fderiv ℝ Φ x‖ ≤ L) (hc : 0 < c)
    (hdet : ∀ x ∈ (U : Set Euclid3), c ≤ |(fderiv ℝ Φ x).det|)
    (hK : LipschitzOnWith K (fderiv ℝ Φ) U) (u : TauCeti.Wkp volume V 2 2) :
    ∃ w : TauCeti.Wkp volume U 2 2,
      TauCeti.Wkp.lowerOrder 1 w =
        TauCeti.W1p.compL Φ (by simp) hΦ hinj hmaps hL hc hdet (TauCeti.Wkp.lowerOrder 1 u) ∧
      TauCeti.Wkp.value 2 w =ᵐ[volume.restrict U] (fun x ↦ TauCeti.Wkp.value 2 u (Φ x)) ∧
      ‖w‖ ≤ max 1 L * c⁻¹ ^ (1 / 2 : ℝ) * (1 + 27 * (max 0 L + (K : ℝ))) * ‖u‖ := by
  refine exists_wkp_two_comp_aux (by positivity)
    (hΦ.continuousOn.aemeasurable U.isOpen.measurableSet)
    (Measure.absolutelyContinuous_of_le_smul
      (map_restrict_le_smul_restrict_of_differentiableOn volume U.isOpen hΦ hinj hmaps hc hdet))
    hL hK (TauCeti.W1p.compL Φ (by simp) hΦ hinj hmaps hL hc hdet)
    (fun v ↦ by
      simpa only [show ((1 : ENNReal) / 2).toReal = (1 / 2 : ℝ) by norm_num] using
        TauCeti.W1p.norm_compL_le Φ (by simp) hΦ hinj hmaps hL hc hdet v)
    (fun v ↦ TauCeti.W1p.value_compL_ae Φ (by simp) hΦ hinj hmaps hL hc hdet v)
    (fun v ↦ TauCeti.W1p.gradient_compL_ae Φ (by simp) hΦ hinj hmaps hL hc hdet v) u

/-- Quantitative $W^{2,2}$ pullback along the boundary-unflattening diffeomorphism
`chartUnflatten C` of a $C^{1,1}$ boundary graph chart `C`. -/
theorem exists_wkp_two_comp_chartUnflatten {M : ℝ} (hM : 0 ≤ M) (C : BoundaryGraphChart 3)
    (hcd : ContDiff ℝ 1 C.profile) (hgrad : ∀ a : NsEuc2, ‖fderiv ℝ C.profile a‖ ≤ M)
    (hlip : LipschitzWith ⟨M, hM⟩ (fderiv ℝ C.profile))
    {U V : Opens Euclid3} (hmaps : MapsTo (chartUnflatten C) U V)
    (u : TauCeti.Wkp volume V 2 2) :
    ∃ w : TauCeti.Wkp volume U 2 2,
      TauCeti.Wkp.value 2 w =ᵐ[volume.restrict U]
        (fun x ↦ TauCeti.Wkp.value 2 u (chartUnflatten C x)) ∧
      ‖w‖ ≤ (1 + M) * (1 + 27 * (1 + 2 * M)) * ‖u‖ := by
  have hdiff_p : Differentiable ℝ C.profile := hcd.differentiable one_ne_zero
  have hdiff : DifferentiableOn ℝ (chartUnflatten C) U :=
    ((contDiff_chartUnflatten C hcd).differentiable one_ne_zero).differentiableOn
  have hinj : InjOn (chartUnflatten C) U := (chartUnflatten_injective C).injOn
  have hL : ∀ x ∈ (U : Set Euclid3), ‖fderiv ℝ (chartUnflatten C) x‖ ≤ 1 + M :=
    fun x _ ↦ norm_fderiv_chartUnflatten_le C hdiff_p hgrad x
  have hdet : ∀ x ∈ (U : Set Euclid3), (1 : ℝ) ≤ |(fderiv ℝ (chartUnflatten C) x).det| :=
    fun x _ ↦ (abs_det_fderiv_chartUnflatten C hdiff_p x).ge
  have hK : LipschitzOnWith ⟨M, hM⟩ (fderiv ℝ (chartUnflatten C)) U :=
    (lipschitzWith_fderiv_chartUnflatten C hdiff_p hlip).lipschitzOnWith
  obtain ⟨w, -, hval, hnorm⟩ := exists_wkp_two_comp_of_lipschitzOnWith_fderiv
    hdiff hinj hmaps hL one_pos hdet hK u
  have hmax1 : max 1 (1 + M) = 1 + M := max_eq_right (by linarith)
  have hmax0 : max 0 (1 + M) = 1 + M := max_eq_right (by linarith)
  refine ⟨w, hval, ?_⟩
  rw [hmax1, hmax0, inv_one, Real.one_rpow, mul_one] at hnorm
  change ‖w‖ ≤ (1 + M) * (1 + 27 * (1 + M + M)) * ‖u‖ at hnorm
  simpa [show 1 + M + M = 1 + 2 * M by ring] using hnorm

/-- Quantitative $W^{2,2}$ pullback along the boundary-flattening diffeomorphism
`chartFlatten C` of a $C^{1,1}$ boundary graph chart `C`. -/
theorem exists_wkp_two_comp_chartFlatten {M : ℝ} (hM : 0 ≤ M) (C : BoundaryGraphChart 3)
    (hcd : ContDiff ℝ 1 C.profile) (hgrad : ∀ a : NsEuc2, ‖fderiv ℝ C.profile a‖ ≤ M)
    (hlip : LipschitzWith ⟨M, hM⟩ (fderiv ℝ C.profile))
    {U V : Opens Euclid3} (hmaps : MapsTo (chartFlatten C) U V)
    (u : TauCeti.Wkp volume V 2 2) :
    ∃ w : TauCeti.Wkp volume U 2 2,
      TauCeti.Wkp.value 2 w =ᵐ[volume.restrict U]
        (fun x ↦ TauCeti.Wkp.value 2 u (chartFlatten C x)) ∧
      ‖w‖ ≤ (1 + M) * (1 + 27 * (1 + 2 * M)) * ‖u‖ := by
  have hdiff_p : Differentiable ℝ C.profile := hcd.differentiable one_ne_zero
  have hdiff : DifferentiableOn ℝ (chartFlatten C) U :=
    ((contDiff_chartFlatten C hcd).differentiable one_ne_zero).differentiableOn
  have hinj : InjOn (chartFlatten C) U := (chartFlatten_injective C).injOn
  have hL : ∀ x ∈ (U : Set Euclid3), ‖fderiv ℝ (chartFlatten C) x‖ ≤ 1 + M :=
    fun x _ ↦ norm_fderiv_chartFlatten_le C hdiff_p hgrad x
  have hdet : ∀ x ∈ (U : Set Euclid3), (1 : ℝ) ≤ |(fderiv ℝ (chartFlatten C) x).det| :=
    fun x _ ↦ (abs_det_fderiv_chartFlatten C hdiff_p x).ge
  have hK : LipschitzOnWith ⟨M, hM⟩ (fderiv ℝ (chartFlatten C)) U :=
    (lipschitzWith_fderiv_chartFlatten C hdiff_p hlip).lipschitzOnWith
  obtain ⟨w, -, hval, hnorm⟩ := exists_wkp_two_comp_of_lipschitzOnWith_fderiv
    hdiff hinj hmaps hL one_pos hdet hK u
  have hmax1 : max 1 (1 + M) = 1 + M := max_eq_right (by linarith)
  have hmax0 : max 0 (1 + M) = 1 + M := max_eq_right (by linarith)
  refine ⟨w, hval, ?_⟩
  rw [hmax1, hmax0, inv_one, Real.one_rpow, mul_one] at hnorm
  change ‖w‖ ≤ (1 + M) * (1 + 27 * (1 + M + M)) * ‖u‖ at hnorm
  simpa [show 1 + M + M = 1 + 2 * M by ring] using hnorm

end QuantitativeC11Pullback

section SobolevJetBridges

/-- Equivalence between first-order multi-index weak derivatives `HasMultiIndexWeakDeriv` and
`TauCeti.HasWeakLineDerivOn` along coordinate basis vectors on an open set `Ω ⊆ ℝ³`. -/
theorem hasMultiIndexWeakDeriv_unit_iff_hasWeakLineDerivOn {Ω : Set Euclid3} (hΩ : IsOpen Ω)
    (k : Fin 3) {u w : Euclid3 → ℝ} :
    HasMultiIndexWeakDeriv Ω (unitMultiIndex k) u w ↔
      TauCeti.HasWeakLineDerivOn volume ⟨Ω, hΩ⟩ u w (EuclideanSpace.single k 1) := by
  rw [hasMultiIndexWeakDeriv_iff, TauCeti.hasWeakLineDerivOn_iff_testFunction]
  constructor
  · rintro ⟨hu, hw, hint⟩
    refine ⟨inferInstance, hu, hw, fun φ ↦ ?_⟩
    have hφ : IsSmoothCompactSupportedOn Ω (φ : Euclid3 → ℝ) :=
      ⟨φ.hasCompactSupport, φ.contDiff, φ.tsupport_subset⟩
    have hld : ∀ x, lineDeriv ℝ (φ : Euclid3 → ℝ) x (EuclideanSpace.single k 1) =
        partialDerivReal k (φ : Euclid3 → ℝ) x := fun x ↦
      (φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv
    have hset1 : (∫ x, lineDeriv ℝ (φ : Euclid3 → ℝ) x (EuclideanSpace.single k 1) • u x) =
        ∫ x in Ω, u x * multiIndexPartialDeriv (unitMultiIndex k) (φ : Euclid3 → ℝ) x := by
      rw [← TauCeti.setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul φ
        (EuclideanSpace.single k 1)]
      refine setIntegral_congr_fun hΩ.measurableSet fun x _ ↦ ?_
      rw [hld x, multiIndexPartialDeriv_unitMultiIndex, smul_eq_mul, mul_comm]
    have hset2 : (∫ x, (φ : Euclid3 → ℝ) x • w x) = ∫ x in Ω, w x * (φ : Euclid3 → ℝ) x := by
      rw [← TauCeti.setIntegral_smul_eq_integral_smul φ]
      refine setIntegral_congr_fun hΩ.measurableSet fun x _ ↦ ?_
      rw [smul_eq_mul, mul_comm]
    rw [hset1, hset2, hint (φ : Euclid3 → ℝ) hφ, multiIndexAbs_unitMultiIndex, pow_one, neg_one_mul]
  · rintro ⟨-, hu, hw, hint⟩
    refine ⟨hu, hw, fun φ hφ ↦ ?_⟩
    let φ' : 𝓓((⟨Ω, hΩ⟩ : Opens Euclid3), ℝ) := ⟨φ, hφ.2.1, hφ.1, hφ.2.2⟩
    have hld : ∀ x, lineDeriv ℝ (φ' : Euclid3 → ℝ) x (EuclideanSpace.single k 1) =
        partialDerivReal k φ x := fun x ↦
      (hφ.2.1.differentiable (by simp) x).lineDeriv_eq_fderiv
    have hset1 : (∫ x in Ω, u x * multiIndexPartialDeriv (unitMultiIndex k) φ x) =
        ∫ x, lineDeriv ℝ (φ' : Euclid3 → ℝ) x (EuclideanSpace.single k 1) • u x := by
      rw [← TauCeti.setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul φ'
        (EuclideanSpace.single k 1)]
      refine setIntegral_congr_fun hΩ.measurableSet fun x _ ↦ ?_
      rw [hld x, multiIndexPartialDeriv_unitMultiIndex, smul_eq_mul, mul_comm]
    have hset2 : (∫ x in Ω, w x * φ x) = ∫ x, (φ' : Euclid3 → ℝ) x • w x := by
      rw [← TauCeti.setIntegral_smul_eq_integral_smul φ']
      refine setIntegral_congr_fun hΩ.measurableSet fun x _ ↦ ?_
      rw [smul_eq_mul, mul_comm]; rfl
    rw [hset1, hset2, hint φ', multiIndexAbs_unitMultiIndex, pow_one, neg_one_mul]

/-- Extract real and imaginary `TauCeti.W1p0` components from `MemComplexSobolevH01On Ω φ` and
`HasWeakGradScalarOn Ω φ Dφ`, identifying coordinatewise gradients and bounding `L²` norms by
`lpNorm φ 2 (volume.restrict Ω)`. -/
theorem exists_w1p0_real_imag_of_memComplexSobolevH01On {Ω : Set Euclid3}
    {φ : Euclid3 → ℂ} {Dφ : Euclid3 → Vec3C}
    (hφ : MemComplexSobolevH01On Ω φ) (hDφ : HasWeakGradScalarOn Ω φ Dφ) :
    ∃ (hΩ : IsOpen Ω) (u_re u_im : TauCeti.W1p0 volume ⟨Ω, hΩ⟩ 2),
      (fun x ↦ (φ x).re) =ᵐ[volume.restrict Ω] TauCeti.W1p0.valueL u_re ∧
      (fun x ↦ (φ x).im) =ᵐ[volume.restrict Ω] TauCeti.W1p0.valueL u_im ∧
      (∀ k : Fin 3, (fun x ↦ (Dφ x k).re) =ᵐ[volume.restrict Ω]
        fun x ↦ ⟪TauCeti.W1p.gradient (u_re : TauCeti.W1p volume ⟨Ω, hΩ⟩ 2) x,
          EuclideanSpace.single k 1⟫_ℝ) ∧
      (∀ k : Fin 3, (fun x ↦ (Dφ x k).im) =ᵐ[volume.restrict Ω]
        fun x ↦ ⟪TauCeti.W1p.gradient (u_im : TauCeti.W1p volume ⟨Ω, hΩ⟩ 2) x,
          EuclideanSpace.single k 1⟫_ℝ) ∧
      ‖TauCeti.W1p0.valueL u_re‖ ≤ lpNorm φ 2 (volume.restrict Ω) ∧
      ‖TauCeti.W1p0.valueL u_im‖ ≤ lpNorm φ 2 (volume.restrict Ω) := by
  obtain ⟨hΩ, u_re, u_im, hre, him⟩ := hφ
  have hφ_lp : MemLp φ 2 (volume.restrict Ω) := by
    have hre_lp : MemLp (fun x ↦ ((φ x).re : ℂ)) 2 (volume.restrict Ω) :=
      Complex.ofRealCLM.comp_memLp' ((Lp.memLp (TauCeti.W1p0.valueL u_re)).ae_eq hre.symm)
    have him_lp : MemLp (fun x ↦ Complex.I * ((φ x).im : ℂ)) 2 (volume.restrict Ω) :=
      (Complex.ofRealCLM.comp_memLp'
        ((Lp.memLp (TauCeti.W1p0.valueL u_im)).ae_eq him.symm)).const_mul Complex.I
    refine (hre_lp.add him_lp).ae_eq (Eventually.of_forall fun x ↦ ?_)
    simp [mul_comm Complex.I]
  have hre_grad : ∀ k : Fin 3, (fun x ↦ (Dφ x k).re) =ᵐ[volume.restrict Ω]
      fun x ↦ ⟪TauCeti.W1p.gradient (u_re : TauCeti.W1p volume ⟨Ω, hΩ⟩ 2) x,
        EuclideanSpace.single k 1⟫_ℝ := fun k ↦ by
    have h1 := (hasMultiIndexWeakDeriv_unit_iff_hasWeakLineDerivOn hΩ k).mp (hDφ k).1
    have h2 : TauCeti.HasWeakLineDerivOn volume ⟨Ω, hΩ⟩ (fun x ↦ (φ x).re)
        (fun x ↦ ⟪TauCeti.W1p.gradient (u_re : TauCeti.W1p volume ⟨Ω, hΩ⟩ 2) x,
          EuclideanSpace.single k 1⟫_ℝ) (EuclideanSpace.single k 1) := by
      have h := (TauCeti.W1p.hasWeakFDerivOn
        (u_re : TauCeti.W1p volume ⟨Ω, hΩ⟩ 2)).hasWeakLineDerivOn (EuclideanSpace.single k 1)
      have hre' : TauCeti.W1p.value (u_re : TauCeti.W1p volume ⟨Ω, hΩ⟩ 2) =ᵐ[volume.restrict Ω]
          fun x ↦ (φ x).re := by
        simpa only [TauCeti.W1p0.valueL_apply] using hre.symm
      simpa only [innerSL_apply_apply] using h.congr_ae hre'
    exact h1.ae_eq h2
  have him_grad : ∀ k : Fin 3, (fun x ↦ (Dφ x k).im) =ᵐ[volume.restrict Ω]
      fun x ↦ ⟪TauCeti.W1p.gradient (u_im : TauCeti.W1p volume ⟨Ω, hΩ⟩ 2) x,
        EuclideanSpace.single k 1⟫_ℝ := fun k ↦ by
    have h1 := (hasMultiIndexWeakDeriv_unit_iff_hasWeakLineDerivOn hΩ k).mp (hDφ k).2
    have h2 : TauCeti.HasWeakLineDerivOn volume ⟨Ω, hΩ⟩ (fun x ↦ (φ x).im)
        (fun x ↦ ⟪TauCeti.W1p.gradient (u_im : TauCeti.W1p volume ⟨Ω, hΩ⟩ 2) x,
          EuclideanSpace.single k 1⟫_ℝ) (EuclideanSpace.single k 1) := by
      have h := (TauCeti.W1p.hasWeakFDerivOn
        (u_im : TauCeti.W1p volume ⟨Ω, hΩ⟩ 2)).hasWeakLineDerivOn (EuclideanSpace.single k 1)
      have him' : TauCeti.W1p.value (u_im : TauCeti.W1p volume ⟨Ω, hΩ⟩ 2) =ᵐ[volume.restrict Ω]
          fun x ↦ (φ x).im := by
        simpa only [TauCeti.W1p0.valueL_apply] using him.symm
      simpa only [innerSL_apply_apply] using h.congr_ae him'
    exact h1.ae_eq h2
  have hre_norm : ‖TauCeti.W1p0.valueL u_re‖ ≤ lpNorm φ 2 (volume.restrict Ω) := by
    rw [Lp.norm_def, ← toReal_eLpNorm]
    refine ENNReal.toReal_mono hφ_lp.eLpNorm_ne_top ?_
    refine eLpNorm_mono_ae (Lp.aestronglyMeasurable _) ?_
    filter_upwards [hre] with x hx
    rw [← hx, Real.norm_eq_abs]
    exact Complex.abs_re_le_norm (φ x)
  have him_norm : ‖TauCeti.W1p0.valueL u_im‖ ≤ lpNorm φ 2 (volume.restrict Ω) := by
    rw [Lp.norm_def, ← toReal_eLpNorm]
    refine ENNReal.toReal_mono hφ_lp.eLpNorm_ne_top ?_
    refine eLpNorm_mono_ae (Lp.aestronglyMeasurable _) ?_
    filter_upwards [him] with x hx
    rw [← hx, Real.norm_eq_abs]
    exact Complex.abs_im_le_norm (φ x)
  exact ⟨hΩ, u_re, u_im, hre, him, hre_grad, him_grad, hre_norm, him_norm⟩

private lemma hasMultiIndexWeakDeriv_two_of_wkp {Ω : Set Euclid3} (hΩ : IsOpen Ω)
    (W : TauCeti.Wkp volume ⟨Ω, hΩ⟩ 2 2) (i j : Fin 3) :
    HasMultiIndexWeakDeriv Ω (unitMultiIndex i + unitMultiIndex j) (TauCeti.Wkp.value 2 W)
      (fun x ↦ ⟪TauCeti.Wkp.iteratedGradient 1 W x (EuclideanSpace.single i 1),
        EuclideanSpace.single j 1⟫_ℝ) := by
  let ei : Euclid3 := EuclideanSpace.single i 1
  let ej : Euclid3 := EuclideanSpace.single j 1
  obtain ⟨d, hd_val, hd_grad⟩ :=
    TauCeti.Wkp.exists_hasWeakLineDerivOn_value_and_inner_gradient_ae_eq W ej
  have hd_u : HasMultiIndexWeakDeriv Ω (unitMultiIndex j) (TauCeti.Wkp.value 2 W)
      (TauCeti.W1p.value d) :=
    (hasMultiIndexWeakDeriv_unit_iff_hasWeakLineDerivOn hΩ j).mpr hd_val
  have hd_d : HasMultiIndexWeakDeriv Ω (unitMultiIndex i) (TauCeti.W1p.value d)
      (fun x ↦ ⟪TauCeti.Wkp.iteratedGradient 1 W x ei, ej⟫_ℝ) := by
    refine (hasMultiIndexWeakDeriv_unit_iff_hasWeakLineDerivOn hΩ i).mpr ?_
    have h := (TauCeti.W1p.hasWeakFDerivOn d).hasWeakLineDerivOn ei
    simpa only [innerSL_apply_apply] using h.congr_ae_deriv (hd_grad ei)
  refine ⟨hd_u.1, hd_d.2.1, fun φ hφ ↦ ?_⟩
  have hcomm : multiIndexPartialDeriv (unitMultiIndex i + unitMultiIndex j) φ =
      multiIndexPartialDeriv (unitMultiIndex j) (partialDerivReal i φ) := by
    rw [add_comm, multiIndexPartialDeriv_add (unitMultiIndex j) (unitMultiIndex i) hφ.2.1]
    congr 1
    exact multiIndexPartialDeriv_unitMultiIndex i φ
  rw [hcomm, hd_u.2.2 (partialDerivReal i φ) (hφ.partialDerivReal i),
    multiIndexAbs_unitMultiIndex, pow_one, neg_one_mul]
  have hstep2 := hd_d.2.2 φ hφ
  rw [multiIndexPartialDeriv_unitMultiIndex, multiIndexAbs_unitMultiIndex, pow_one,
    neg_one_mul] at hstep2
  rw [hstep2, neg_neg, multiIndexAbs_add, multiIndexAbs_unitMultiIndex,
    multiIndexAbs_unitMultiIndex]
  norm_num
  rfl

private lemma exists_unit_of_multiIndexAbs_eq_one {α : Fin 3 → ℕ} (h : multiIndexAbs α = 1) :
    ∃ i : Fin 3, α = unitMultiIndex i := by
  have hsum : α 0 + α 1 + α 2 = 1 := by
    simpa [multiIndexAbs_apply, Fin.sum_univ_three, add_assoc] using h
  rcases Nat.eq_zero_or_pos (α 0) with h0 | h0
  · rcases Nat.eq_zero_or_pos (α 1) with h1 | h1
    · refine ⟨2, funext fun k ↦ by fin_cases k <;> simp <;> omega⟩
    · refine ⟨1, funext fun k ↦ by fin_cases k <;> simp <;> omega⟩
  · refine ⟨0, funext fun k ↦ by fin_cases k <;> simp <;> omega⟩

private lemma exists_unit_add_unit_of_multiIndexAbs_eq_two {α : Fin 3 → ℕ}
    (h : multiIndexAbs α = 2) :
    ∃ i j : Fin 3, α = unitMultiIndex i + unitMultiIndex j := by
  have hsum : α 0 + α 1 + α 2 = 2 := by
    simpa [multiIndexAbs_apply, Fin.sum_univ_three, add_assoc] using h
  have hne : ∃ i : Fin 3, 0 < α i := by
    by_contra hall; push Not at hall
    have h0 := Nat.le_zero.mp (hall 0)
    have h1 := Nat.le_zero.mp (hall 1)
    have h2 := Nat.le_zero.mp (hall 2)
    omega
  obtain ⟨i, hi⟩ := hne
  let β : Fin 3 → ℕ := fun k ↦ if k = i then α k - 1 else α k
  have hα_eq : α = unitMultiIndex i + β := funext fun k ↦ by
    by_cases hk : k = i
    · subst hk; simp [β]; omega
    · simp [β, hk]
  have hβ_abs : multiIndexAbs β = 1 := by
    have := multiIndexAbs_add (unitMultiIndex i) β
    rw [← hα_eq, h, multiIndexAbs_unitMultiIndex] at this
    omega
  obtain ⟨j, hj⟩ := exists_unit_of_multiIndexAbs_eq_one hβ_abs
  exact ⟨i, j, hα_eq.trans (by rw [hj])⟩

private lemma card_multiIndicesLe_three_two : (multiIndicesLe 3 2).card ≤ 16 := by
  have hcard : (multiIndicesLe 3 2).card = 10 := by
    let e : (Fin 3 → ℕ) ≃ ℕ × ℕ × ℕ :=
      { toFun := fun f ↦ (f 0, f 1, f 2)
        invFun := fun t ↦ ![t.1, t.2.1, t.2.2]
        left_inv := fun f ↦ funext fun k ↦ by fin_cases k <;> rfl
        right_inv := fun ⟨a, b, c⟩ ↦ rfl }
    have himg : (multiIndicesLe 3 2).map e.toEmbedding =
        {(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1),
         (2, 0, 0), (0, 2, 0), (0, 0, 2), (1, 1, 0), (1, 0, 1), (0, 1, 1)} := by
      ext ⟨a, b, c⟩
      simp only [Finset.mem_map, mem_multiIndicesLe, Equiv.coe_toEmbedding,
        Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨α, hα, rfl, rfl, rfl⟩
        have hsum : α 0 + α 1 + α 2 ≤ 2 := by
          simpa [multiIndexAbs_apply, Fin.sum_univ_three, add_assoc] using hα
        omega
      · intro h
        refine ⟨![a, b, c], ?_, rfl⟩
        rcases h with (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;>
          simp [multiIndexAbs_apply, Fin.sum_univ_three]
    rw [← Finset.card_map e.toEmbedding, himg]
    decide
  omega

/-- Construct a complex scalar $H^2(\Omega; \mathbb{C})$ Sobolev jet from real and imaginary
`TauCeti.Wkp volume ⟨Ω, hΩ⟩ 2 2` components, with explicit norm bound
`sobolevHmNormOn Ω 2 Φ ≤ 4 * (‖W_re‖ + ‖W_im‖)`. -/
theorem exists_hasComplexSobolevJetScalarOn_two_of_wkp {Ω : Set Euclid3} (hΩ : IsOpen Ω)
    {φ : Euclid3 → ℂ} (W_re W_im : TauCeti.Wkp volume ⟨Ω, hΩ⟩ 2 2)
    (hre : (fun x ↦ (φ x).re) =ᵐ[volume.restrict Ω] TauCeti.Wkp.value 2 W_re)
    (him : (fun x ↦ (φ x).im) =ᵐ[volume.restrict Ω] TauCeti.Wkp.value 2 W_im) :
    ∃ Φ : multiIndicesLe 3 2 → Euclid3 → ℂ,
      HasComplexSobolevJetScalarOn Ω 2 φ Φ ∧
      sobolevHmNormOn Ω 2 Φ ≤ 4 * (‖W_re‖ + ‖W_im‖) := by
  have hreal_entry : ∀ (W : TauCeti.Wkp volume ⟨Ω, hΩ⟩ 2 2) (α : multiIndicesLe 3 2),
      ∃ g : Euclid3 → ℝ,
        HasMultiIndexWeakDeriv Ω α.val (TauCeti.Wkp.value 2 W) g ∧
        MemLp g 2 (volume.restrict Ω) ∧
        lpNorm g 2 (volume.restrict Ω) ≤ ‖W‖ ∧
        (α.val = 0 → g =ᵐ[volume.restrict Ω] TauCeti.Wkp.value 2 W) := fun W α ↦ by
    have hle : multiIndexAbs α.val ≤ 2 := (mem_multiIndicesLe.mp α.property)
    have hcases : multiIndexAbs α.val = 0 ∨ multiIndexAbs α.val = 1 ∨ multiIndexAbs α.val = 2 := by
      omega
    rcases hcases with h0 | h1 | h2
    · have hα0 : α.val = 0 := funext fun k ↦ Nat.eq_zero_of_le_zero
        ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k)).trans h0.le)
      refine ⟨TauCeti.Wkp.value 2 W, ?_, Lp.memLp _, ?_, fun _ ↦ EventuallyEq.rfl⟩
      · rw [hα0]
        exact hasMultiIndexWeakDeriv_zero_index (Lp.locallyIntegrableOn _ one_le_two)
      · rw [← toReal_eLpNorm]
        exact (Lp.norm_def (TauCeti.Wkp.value 2 W)).symm.trans_le (TauCeti.Wkp.norm_value_le 2 W)
    · obtain ⟨i, hi⟩ := exists_unit_of_multiIndexAbs_eq_one h1
      let ei : Euclid3 := EuclideanSpace.single i 1
      let g : Euclid3 → ℝ := fun x ↦
        ⟪TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 W) x, ei⟫_ℝ
      have hg_wd : HasMultiIndexWeakDeriv Ω α.val (TauCeti.Wkp.value 2 W) g := by
        rw [hi]
        refine (hasMultiIndexWeakDeriv_unit_iff_hasWeakLineDerivOn hΩ i).mpr ?_
        have h := (TauCeti.W1p.hasWeakFDerivOn
          (TauCeti.Wkp.lowerOrder 1 W)).hasWeakLineDerivOn ei
        rw [TauCeti.Wkp.value_lowerOrder_one] at h
        simpa only [innerSL_apply_apply] using h
      have hg_lp : MemLp g 2 (volume.restrict Ω) :=
        (Lp.memLp (TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 W))).inner_const ei
      have hg_norm : lpNorm g 2 (volume.restrict Ω) ≤ ‖W‖ := by
        have hei : ‖ei‖ = 1 := by simp [ei, PiLp.norm_single]
        rw [← toReal_eLpNorm]
        have hle_eLp : eLpNorm g 2 (volume.restrict Ω) ≤
            eLpNorm (TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 W)) 2 (volume.restrict Ω) := by
          refine eLpNorm_mono_ae hg_lp.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
          rw [Real.norm_eq_abs]
          simpa [g, hei] using abs_real_inner_le_norm
            (TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 W) x) ei
        calc (eLpNorm g 2 (volume.restrict Ω)).toReal
            ≤ (eLpNorm (TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 W)) 2
                (volume.restrict Ω)).toReal :=
              ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) hle_eLp
          _ = ‖TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 W)‖ := (Lp.norm_def _).symm
          _ ≤ ‖TauCeti.Wkp.lowerOrder 1 W‖ := TauCeti.W1p.norm_gradient_le _
          _ ≤ ‖W‖ := TauCeti.Wkp.norm_lowerOrder_le 1 W
      refine ⟨g, hg_wd, hg_lp, hg_norm, fun hα0 ↦ ?_⟩
      simp [hα0] at h1
    · obtain ⟨i, j, hij⟩ := exists_unit_add_unit_of_multiIndexAbs_eq_two h2
      let ei : Euclid3 := EuclideanSpace.single i 1
      let ej : Euclid3 := EuclideanSpace.single j 1
      let g : Euclid3 → ℝ := fun x ↦ ⟪TauCeti.Wkp.iteratedGradient 1 W x ei, ej⟫_ℝ
      have hg_wd : HasMultiIndexWeakDeriv Ω α.val (TauCeti.Wkp.value 2 W) g := by
        rw [hij]
        exact hasMultiIndexWeakDeriv_two_of_wkp hΩ W i j
      have hg_lp : MemLp g 2 (volume.restrict Ω) := by
        let hclm : (Euclid3 →L[ℝ] Euclid3) →L[ℝ] ℝ :=
          (innerSL ℝ ej).comp (ContinuousLinearMap.apply ℝ Euclid3 ei)
        have hcomp := hclm.comp_memLp' (Lp.memLp (TauCeti.Wkp.iteratedGradient 1 W))
        refine hcomp.ae_eq (Eventually.of_forall fun x ↦ ?_)
        simp [hclm, g, real_inner_comm]
      have hg_norm : lpNorm g 2 (volume.restrict Ω) ≤ ‖W‖ := by
        have hei : ‖ei‖ = 1 := by simp [ei, PiLp.norm_single]
        have hej : ‖ej‖ = 1 := by simp [ej, PiLp.norm_single]
        rw [← toReal_eLpNorm]
        have hle_eLp : eLpNorm g 2 (volume.restrict Ω) ≤
            eLpNorm (TauCeti.Wkp.iteratedGradient 1 W) 2 (volume.restrict Ω) := by
          refine eLpNorm_mono_ae hg_lp.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
          rw [Real.norm_eq_abs]
          calc |⟪TauCeti.Wkp.iteratedGradient 1 W x ei, ej⟫_ℝ|
              ≤ ‖TauCeti.Wkp.iteratedGradient 1 W x ei‖ * ‖ej‖ := abs_real_inner_le_norm _ _
            _ ≤ (‖TauCeti.Wkp.iteratedGradient 1 W x‖ * ‖ei‖) * ‖ej‖ := by
                gcongr; exact ContinuousLinearMap.le_opNorm _ _
            _ = ‖TauCeti.Wkp.iteratedGradient 1 W x‖ := by rw [hei, hej, mul_one, mul_one]
        calc (eLpNorm g 2 (volume.restrict Ω)).toReal
            ≤ (eLpNorm (TauCeti.Wkp.iteratedGradient 1 W) 2 (volume.restrict Ω)).toReal :=
              ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) hle_eLp
          _ = ‖TauCeti.Wkp.iteratedGradient 1 W‖ := (Lp.norm_def _).symm
          _ ≤ ‖W‖ := TauCeti.Wkp.norm_iteratedGradient_le 1 W
      refine ⟨g, hg_wd, hg_lp, hg_norm, fun hα0 ↦ ?_⟩
      simp [hα0] at h2
  choose g_re hg_re_wd hg_re_lp hg_re_norm hg_re_zero using hreal_entry W_re
  choose g_im hg_im_wd hg_im_lp hg_im_norm hg_im_zero using hreal_entry W_im
  let Φ : multiIndicesLe 3 2 → Euclid3 → ℂ :=
    fun α x ↦ (g_re α x : ℂ) + Complex.I * (g_im α x : ℂ)
  have hΦ_re : ∀ α x, (Φ α x).re = g_re α x := fun α x ↦ by simp [Φ]
  have hΦ_im : ∀ α x, (Φ α x).im = g_im α x := fun α x ↦ by simp [Φ]
  have hΦ_lp : ∀ α : multiIndicesLe 3 2, MemLp (Φ α) 2 (volume.restrict Ω) := fun α ↦
    (Complex.ofRealCLM.comp_memLp' (hg_re_lp α)).add
      ((Complex.ofRealCLM.comp_memLp' (hg_im_lp α)).const_mul Complex.I)
  have hΦ_norm : ∀ α : multiIndicesLe 3 2,
      lpNorm (Φ α) 2 (volume.restrict Ω) ≤ ‖W_re‖ + ‖W_im‖ := fun α ↦ by
    have htri : eLpNorm (Φ α) 2 (volume.restrict Ω) ≤
        eLpNorm (fun x ↦ (g_re α x : ℂ)) 2 (volume.restrict Ω) +
          eLpNorm (fun x ↦ Complex.I * (g_im α x : ℂ)) 2 (volume.restrict Ω) :=
      eLpNorm_add_le one_le_two
    have hre_eq : eLpNorm (fun x ↦ (g_re α x : ℂ)) 2 (volume.restrict Ω) =
        eLpNorm (g_re α) 2 (volume.restrict Ω) :=
      eLpNorm_congr_norm_ae (Complex.ofRealCLM.comp_memLp' (hg_re_lp α)).aestronglyMeasurable
        (hg_re_lp α).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ by simp [Complex.norm_real])
    have him_eq : eLpNorm (fun x ↦ Complex.I * (g_im α x : ℂ)) 2 (volume.restrict Ω) =
        eLpNorm (g_im α) 2 (volume.restrict Ω) :=
      eLpNorm_congr_norm_ae
        ((Complex.ofRealCLM.comp_memLp' (hg_im_lp α)).const_mul Complex.I).aestronglyMeasurable
        (hg_im_lp α).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ by simp [Complex.norm_I, Complex.norm_real])
    rw [← toReal_eLpNorm]
    calc (eLpNorm (Φ α) 2 (volume.restrict Ω)).toReal
        ≤ (eLpNorm (g_re α) 2 (volume.restrict Ω) +
            eLpNorm (g_im α) 2 (volume.restrict Ω)).toReal := by
          rw [← hre_eq, ← him_eq]
          exact ENNReal.toReal_mono
            (ENNReal.add_ne_top.mpr ⟨by rw [hre_eq]; exact (hg_re_lp α).eLpNorm_ne_top,
              by rw [him_eq]; exact (hg_im_lp α).eLpNorm_ne_top⟩) htri
      _ = lpNorm (g_re α) 2 (volume.restrict Ω) + lpNorm (g_im α) 2 (volume.restrict Ω) := by
          rw [ENNReal.toReal_add (hg_re_lp α).eLpNorm_ne_top (hg_im_lp α).eLpNorm_ne_top,
            toReal_eLpNorm, toReal_eLpNorm]
      _ ≤ ‖W_re‖ + ‖W_im‖ := add_le_add (hg_re_norm α) (hg_im_norm α)
  refine ⟨Φ, ⟨fun α ↦ ⟨⟨?_, ?_⟩, hΦ_lp α⟩, ?_⟩, ?_⟩
  · simpa only [hΦ_re] using (hg_re_wd α).congr_ae hre.symm EventuallyEq.rfl
  · simpa only [hΦ_im] using (hg_im_wd α).congr_ae him.symm EventuallyEq.rfl
  · filter_upwards [hg_re_zero ⟨0, by simp⟩ rfl, hg_im_zero ⟨0, by simp⟩ rfl, hre, him]
      with x h1 h2 h3 h4
    apply Complex.ext
    · rw [hΦ_re, h1, ← h3]
    · rw [hΦ_im, h2, ← h4]
  · rw [sobolevHmNormOn_apply]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [sobolevHmNormSqOn_apply]
    calc ∑ α : multiIndicesLe 3 2, lpNorm (Φ α) 2 (volume.restrict Ω) ^ 2
        ≤ ∑ _α : multiIndicesLe 3 2, (‖W_re‖ + ‖W_im‖) ^ 2 :=
          Finset.sum_le_sum fun α _ ↦ pow_le_pow_left₀ lpNorm_nonneg (hΦ_norm α) 2
      _ = ((multiIndicesLe 3 2).card : ℝ) * (‖W_re‖ + ‖W_im‖) ^ 2 := by
          simp
      _ ≤ (16 : ℝ) * (‖W_re‖ + ‖W_im‖) ^ 2 := by
          gcongr
          exact_mod_cast card_multiIndicesLe_three_two
      _ = (4 * (‖W_re‖ + ‖W_im‖)) ^ 2 := by ring

end SobolevJetBridges

end MeasureTheory
