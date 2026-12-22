module

public import PaperLib.Analysis.MetricGraph.KirchhoffEigenspace
public import PaperLib.Combinatorics.SpectralGraph.NormalizedSignlessLaplacian

import PaperLib.Analysis.Sobolev.OneDimensionalHigher
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Kirchhoff Spectrum of Equilateral Metric Graphs

Relates the strong $W^{2,2}$ Kirchhoff eigenspaces $\mathcal{E}_\mu(\Gamma_L(G))$ of the
equilateral metric realization $\Gamma_L(G)$ ($L > 0$) of a finite simple graph $G = (V, E)$
without isolated vertices to the normalized discrete Laplacian $\Delta_G$
(`SimpleGraph.normLapMatrix`) and normalized signless Laplacian $\widetilde{Q}(G)$
(`SimpleGraph.normSignlessLapMatrix`).

## Main declarations

- `MetricGraph.kirchhoffEigenspaceEquilateralEquivKerOfSinNeZero`
- `MetricGraph.kirchhoffEigenspaceEquilateralZeroEquivKer`
- `MetricGraph.finrank_kirchhoffEigenspace_toEquilateralMetricGraph_of_cos_eq_one`
- `MetricGraph.finrank_kirchhoffEigenspace_toEquilateralMetricGraph_of_cos_eq_neg_one`
- `SimpleGraph.schrodingerEigval_toEquilateralMetricGraph_eq`
- `SimpleGraph.exists_completeThree_equilateral_kirchhoff_witness`

## References

* John Stewart Fabila-Carrasco, Fernando Lledó, Olaf Post, *Isospectral graphs via spectral
  bracketing*, arXiv:2207.03924 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Finset Matrix MeasureTheory Polynomial Set TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace Interval Topology

namespace MetricGraph

section IntervalOscillator

private lemma exists_edgeH2_of_contDiff_eq {ℓ : ℝ} (hℓ : 0 < ℓ) {g g' g'' : ℝ → ℝ}
    (hg : ContDiff ℝ 2 g) (hd1 : deriv g = g') (hd2 : iteratedDeriv 2 g = g'') :
    ∃ y : TauCeti.Wkp (volume : Measure ℝ) ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2,
      (∀ x ∈ Icc 0 ℓ, TauCeti.Wkp.intervalVal hℓ y x = g x) ∧
      (∀ x ∈ Icc 0 ℓ, TauCeti.Wkp.intervalDeriv hℓ y x = g' x) ∧
      (TauCeti.Wkp.secondDeriv ℓ y) =ᵐ[volume.restrict (Ioo 0 ℓ)] g'' := by
  have hmem : ∀ {f : ℝ → ℝ}, Continuous f → MemLp f 2 (volume.restrict (Ioo 0 ℓ)) := fun hf ↦
    hf.continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
      Ioo_subset_Icc_self 2
  have hc0 : Continuous g := hg.continuous
  have hc1 : Continuous g' := hd1 ▸ hg.continuous_deriv (by norm_num)
  have hc2 : Continuous g'' := hd2 ▸ hg.continuous_iteratedDeriv 2 (by norm_num)
  obtain ⟨y, hyv, hyd, hy2⟩ := TauCeti.Wkp.exists_two_of_contDiffOn hg.contDiffOn (hmem hc0)
    (hd1.symm ▸ hmem hc1) (hd2.symm ▸ hmem hc2)
  rw [hd1] at hyd; rw [hd2] at hy2
  refine ⟨y, fun x hx ↦ ?_, fun x hx ↦ ?_, hy2⟩
  · have hae := (TauCeti.Wkp.value_ae_eq_intervalVal hℓ y).symm.trans hyv
    rw [restrict_Ioo_eq_restrict_Icc] at hae
    exact Measure.eqOn_Icc_of_ae_eq volume hℓ.ne hae
      (TauCeti.Wkp.continuous_intervalVal hℓ y).continuousOn hc0.continuousOn hx
  · have hae := (TauCeti.Wkp.gradient_ae_eq_intervalDeriv hℓ y).symm.trans hyd
    rw [restrict_Ioo_eq_restrict_Icc] at hae
    exact Measure.eqOn_Icc_of_ae_eq volume hℓ.ne hae
      (TauCeti.Wkp.continuous_intervalDeriv hℓ y).continuousOn hc1.continuousOn hx

private def oscFun (μ a b x : ℝ) : ℝ :=
  if 0 < μ then a * Real.cos (Real.sqrt μ * x) + (b / Real.sqrt μ) * Real.sin (Real.sqrt μ * x)
  else a + b * x

private def oscDerivFun (μ a b x : ℝ) : ℝ :=
  if 0 < μ then -a * Real.sqrt μ * Real.sin (Real.sqrt μ * x) + b * Real.cos (Real.sqrt μ * x)
  else b

private lemma hasDerivAt_oscFun (μ a b x : ℝ) :
    HasDerivAt (oscFun μ a b) (oscDerivFun μ a b x) x := by
  by_cases hμ : 0 < μ
  · set w := Real.sqrt μ
    have hw : w ≠ 0 := (Real.sqrt_pos.mpr hμ).ne'
    have hmul : HasDerivAt (fun t : ℝ ↦ w * t) w x := by simpa using (hasDerivAt_id x).const_mul w
    have hcos := ((Real.hasDerivAt_cos (w * x)).comp x hmul).const_mul a
    have hsin := ((Real.hasDerivAt_sin (w * x)).comp x hmul).const_mul (b / w)
    rw [show oscFun μ a b = fun t ↦ a * Real.cos (w * t) + (b / w) * Real.sin (w * t) from
      funext fun t ↦ ite_eq_left_iff.mpr fun h ↦ absurd hμ h]
    convert hcos.add hsin using 1
    · ext t; simp
    · unfold oscDerivFun; rw [ite_eq_left_iff.mpr fun h ↦ absurd hμ h]
      field_simp [hw]; rw [mul_comm x w]
  · rw [show oscFun μ a b = fun t ↦ a + b * t from
      funext fun t ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hμ]
    convert (hasDerivAt_const x a).add ((hasDerivAt_id x).const_mul b) using 1
    · ext t; simp
    · dsimp only [oscDerivFun]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hμ]; ring

private lemma hasDerivAt_oscDerivFun {μ : ℝ} (hμ0 : 0 ≤ μ) (a b x : ℝ) :
    HasDerivAt (oscDerivFun μ a b) (-μ * oscFun μ a b x) x := by
  rcases hμ0.eq_or_lt with rfl | hμ
  · rw [show oscDerivFun 0 a b = fun _ ↦ b from
      funext fun t ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl 0)]
    convert hasDerivAt_const x b using 1
    unfold oscFun; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl 0)]; ring
  · set w := Real.sqrt μ
    have hw : w ≠ 0 := (Real.sqrt_pos.mpr hμ).ne'
    have hsq : Real.sqrt μ ^ 2 = μ := Real.sq_sqrt hμ.le
    have hmul : HasDerivAt (fun t : ℝ ↦ w * t) w x := by simpa using (hasDerivAt_id x).const_mul w
    have hsin := ((Real.hasDerivAt_sin (w * x)).comp x hmul).const_mul (-a * w)
    have hcos := ((Real.hasDerivAt_cos (w * x)).comp x hmul).const_mul b
    rw [show oscDerivFun μ a b = fun t ↦ -a * w * Real.sin (w * t) + b * Real.cos (w * t) from
      funext fun t ↦ ite_eq_left_iff.mpr fun h ↦ absurd hμ h]
    convert hsin.add hcos using 1
    · ext t; simp
    · unfold oscFun; rw [ite_eq_left_iff.mpr fun h ↦ absurd hμ h]
      field_simp [hw]; rw [mul_comm x w]
      linear_combination (a * Real.cos (Real.sqrt μ * x) * Real.sqrt μ +
        b * Real.sin (Real.sqrt μ * x)) * hsq

private lemma contDiff_oscFun (μ a b : ℝ) : ContDiff ℝ 2 (oscFun μ a b) := by
  by_cases hμ : 0 < μ
  · rw [show oscFun μ a b =
      fun t ↦ a * Real.cos (Real.sqrt μ * t) + (b / Real.sqrt μ) * Real.sin (Real.sqrt μ * t) from
      funext fun t ↦ ite_eq_left_iff.mpr fun h ↦ absurd hμ h]
    exact (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))).add
      (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)))
  · rw [show oscFun μ a b = fun t ↦ a + b * t from
      funext fun t ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hμ]
    exact contDiff_const.add (contDiff_const.mul contDiff_id)

private lemma oscFun_iteratedDeriv_two {μ : ℝ} (hμ0 : 0 ≤ μ) (a b : ℝ) :
    iteratedDeriv 2 (oscFun μ a b) = fun x ↦ -μ * oscFun μ a b x := by
  ext x
  rw [iteratedDeriv_succ, iteratedDeriv_one,
    show deriv (oscFun μ a b) = oscDerivFun μ a b from
      funext fun t ↦ (hasDerivAt_oscFun μ a b t).deriv]
  exact (hasDerivAt_oscDerivFun hμ0 a b x).deriv

private def edgeOsc {ℓ : ℝ} (hℓ : 0 < ℓ) {μ : ℝ} (hμ0 : 0 ≤ μ) (a b : ℝ) :
    TauCeti.Wkp (volume : Measure ℝ) ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2 :=
  (exists_edgeH2_of_contDiff_eq hℓ (contDiff_oscFun μ a b)
    (funext fun x ↦ (hasDerivAt_oscFun μ a b x).deriv)
    (oscFun_iteratedDeriv_two hμ0 a b)).choose

private lemma edgeOsc_spec {ℓ : ℝ} (hℓ : 0 < ℓ) {μ : ℝ} (hμ0 : 0 ≤ μ) (a b : ℝ) :
    (∀ x ∈ Icc 0 ℓ, TauCeti.Wkp.intervalVal hℓ (edgeOsc hℓ hμ0 a b) x = oscFun μ a b x) ∧
    (∀ x ∈ Icc 0 ℓ, TauCeti.Wkp.intervalDeriv hℓ (edgeOsc hℓ hμ0 a b) x = oscDerivFun μ a b x) ∧
    (TauCeti.Wkp.secondDeriv ℓ (edgeOsc hℓ hμ0 a b)) =ᵐ[volume.restrict (Ioo 0 ℓ)]
      fun x ↦ -μ * oscFun μ a b x :=
  (exists_edgeH2_of_contDiff_eq hℓ (contDiff_oscFun μ a b)
    (funext fun x ↦ (hasDerivAt_oscFun μ a b x).deriv)
    (oscFun_iteratedDeriv_two hμ0 a b)).choose_spec

private lemma edgeOsc_val_zero {ℓ : ℝ} (hℓ : 0 < ℓ) {μ : ℝ} (hμ0 : 0 ≤ μ) (a b : ℝ) :
    TauCeti.Wkp.intervalVal hℓ (edgeOsc hℓ hμ0 a b) 0 = a := by
  rw [(edgeOsc_spec hℓ hμ0 a b).1 0 (left_mem_Icc.mpr hℓ.le)]; dsimp only [oscFun]
  split_ifs <;> simp

private lemma edgeOsc_deriv_zero {ℓ : ℝ} (hℓ : 0 < ℓ) {μ : ℝ} (hμ0 : 0 ≤ μ) (a b : ℝ) :
    TauCeti.Wkp.intervalDeriv hℓ (edgeOsc hℓ hμ0 a b) 0 = b := by
  rw [(edgeOsc_spec hℓ hμ0 a b).2.1 0 (left_mem_Icc.mpr hℓ.le)]; dsimp only [oscDerivFun]
  split_ifs <;> simp

private lemma edgeOsc_val_len {ℓ : ℝ} (hℓ : 0 < ℓ) {μ : ℝ} (hμ0 : 0 ≤ μ) (a b : ℝ) :
    TauCeti.Wkp.intervalVal hℓ (edgeOsc hℓ hμ0 a b) ℓ = oscFun μ a b ℓ :=
  (edgeOsc_spec hℓ hμ0 a b).1 ℓ (right_mem_Icc.mpr hℓ.le)

private lemma edgeOsc_deriv_len {ℓ : ℝ} (hℓ : 0 < ℓ) {μ : ℝ} (hμ0 : 0 ≤ μ) (a b : ℝ) :
    TauCeti.Wkp.intervalDeriv hℓ (edgeOsc hℓ hμ0 a b) ℓ = oscDerivFun μ a b ℓ :=
  (edgeOsc_spec hℓ hμ0 a b).2.1 ℓ (right_mem_Icc.mpr hℓ.le)

private lemma intervalVal_sub {ℓ : ℝ} (hℓ : 0 < ℓ)
    (y z : TauCeti.Wkp (volume : Measure ℝ) ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2) (x : ℝ) :
    TauCeti.Wkp.intervalVal hℓ (y - z) x =
      TauCeti.Wkp.intervalVal hℓ y x - TauCeti.Wkp.intervalVal hℓ z x := by
  let y1 : TauCeti.W1p (volume : Measure ℝ) ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 := TauCeti.Wkp.lowerOrder 1 y
  let z1 : TauCeti.W1p (volume : Measure ℝ) ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 := TauCeti.Wkp.lowerOrder 1 z
  have hlo : (TauCeti.Wkp.lowerOrder 1 (y - z) :
      TauCeti.W1p (volume : Measure ℝ) ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2) = y1 - z1 := by
    simp only [y1, z1, ← TauCeti.Wkp.lowerOrderL_apply, map_sub]; rfl
  simp only [TauCeti.Wkp.intervalVal_def, hlo]
  exact congrFun (congrArg DFunLike.coe (map_sub (TauCeti.W1p.intervalRepresentativeL hℓ) y1 z1)) _

private lemma intervalDeriv_add {ℓ : ℝ} (hℓ : 0 < ℓ)
    (y z : TauCeti.Wkp (volume : Measure ℝ) ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2) (x : ℝ) :
    TauCeti.Wkp.intervalDeriv hℓ (y + z) x =
      TauCeti.Wkp.intervalDeriv hℓ y x + TauCeti.Wkp.intervalDeriv hℓ z x := by
  rw [TauCeti.Wkp.intervalDeriv_def, TauCeti.Wkp.intervalDeriv_def,
    TauCeti.Wkp.intervalDeriv_def, map_add, add_apply]

private lemma intervalDeriv_sub {ℓ : ℝ} (hℓ : 0 < ℓ)
    (y z : TauCeti.Wkp (volume : Measure ℝ) ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2) (x : ℝ) :
    TauCeti.Wkp.intervalDeriv hℓ (y - z) x =
      TauCeti.Wkp.intervalDeriv hℓ y x - TauCeti.Wkp.intervalDeriv hℓ z x := by
  rw [TauCeti.Wkp.intervalDeriv_def, TauCeti.Wkp.intervalDeriv_def,
    TauCeti.Wkp.intervalDeriv_def, map_sub, sub_apply]

private lemma eq_edgeOsc_of_ae_secondDeriv {ℓ : ℝ} (hℓ : 0 < ℓ) {μ : ℝ} (hμ0 : 0 ≤ μ)
    {y : TauCeti.Wkp (volume : Measure ℝ) ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2}
    (heq : (fun t ↦ -TauCeti.Wkp.secondDeriv ℓ y t) =ᵐ[volume.restrict (Ioo 0 ℓ)]
      fun t ↦ μ * TauCeti.Wkp.intervalVal hℓ y t) :
    y = edgeOsc hℓ hμ0 (TauCeti.Wkp.intervalVal hℓ y 0) (TauCeti.Wkp.intervalDeriv hℓ y 0) := by
  let a := TauCeti.Wkp.intervalVal hℓ y 0
  let b := TauCeti.Wkp.intervalDeriv hℓ y 0
  let z := edgeOsc hℓ hμ0 a b
  have hyz_ode : (fun t ↦ -TauCeti.Wkp.secondDeriv ℓ (y - z) t +
      (0 : Lp ℝ 2 (volume.restrict (Ioo 0 ℓ))) t * TauCeti.Wkp.intervalVal hℓ (y - z) t) =ᵐ[
      volume.restrict (Ioo 0 ℓ)] fun t ↦ μ * TauCeti.Wkp.intervalVal hℓ (y - z) t := by
    have hz_ode := (edgeOsc_spec hℓ hμ0 a b).2.2
    have hz_val := (edgeOsc_spec hℓ hμ0 a b).1
    have hgrad_sub : TauCeti.Wkp.iteratedGradient 1 (y - z) =
        TauCeti.Wkp.iteratedGradient 1 y - TauCeti.Wkp.iteratedGradient 1 z := by
      simp only [← TauCeti.Wkp.iteratedGradientL_apply, map_sub]
    filter_upwards [heq, hz_ode, Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo 0 ℓ)),
      Lp.coeFn_sub (TauCeti.Wkp.iteratedGradient 1 y) (TauCeti.Wkp.iteratedGradient 1 z),
      ae_restrict_mem measurableSet_Ioo] with t ht hzt h0 hsub htIoo
    have hsd : TauCeti.Wkp.secondDeriv ℓ (y - z) t =
        TauCeti.Wkp.secondDeriv ℓ y t - TauCeti.Wkp.secondDeriv ℓ z t := by
      simp only [TauCeti.Wkp.secondDeriv_def, hgrad_sub, hsub, Pi.sub_apply, sub_apply]
    rw [hsd, intervalVal_sub hℓ, h0, Pi.zero_apply, zero_mul, add_zero, hzt,
      hz_val t (Ioo_subset_Icc_self htIoo)]; linarith
  have hv0 : TauCeti.Wkp.intervalVal hℓ (y - z) 0 = 0 := by
    rw [intervalVal_sub hℓ, edgeOsc_val_zero]; ring
  have hd0 : TauCeti.Wkp.intervalDeriv hℓ (y - z) 0 = 0 := by
    rw [intervalDeriv_sub hℓ, edgeOsc_deriv_zero]; ring
  exact sub_eq_zero.mp (TauCeti.Wkp.eq_zero_of_schrodinger_cauchy_zero hℓ 0 μ hyz_ode hv0 hd0)

end IntervalOscillator

section EquilateralHelpers

private abbrev EquilGraph {V : Type*} (G : SimpleGraph V) (L : ℝ) (hL : 0 < L) :=
  G.toEquilateralMetricGraph L hL

private abbrev shiftedLin {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (c : ℝ) : (V → ℝ) →ₗ[ℝ] (V → ℝ) :=
  A.toLin' - c • LinearMap.id

private lemma mem_kirchhoffEigenspace_equilateral_iff {V : Type*} [Finite V]
    (G : SimpleGraph V) [Fintype G.edgeSet] (L : ℝ) (hL : 0 < L) {μ : ℝ} (hμ0 : 0 ≤ μ)
    (U : (EquilGraph G L hL).OperatorDomain ∅ 0) :
    U ∈ (EquilGraph G L hL).kirchhoffEigenspace μ ↔
      (∀ e : G.edgeSet, U.val e =
        edgeOsc ((EquilGraph G L hL).edgeLen_pos e) hμ0
          (edgeH2Val U.val e 0) (edgeH2Deriv U.val e 0)) := by
  rw [(EquilGraph G L hL).mem_kirchhoffEigenspace_iff]
  refine ⟨fun hact e ↦ ?_, fun hosc ↦ ?_⟩
  · have hae1 := OperatorDomain.schrodingerAction_ae_eq (0 : (EquilGraph G L hL).GraphL2) U e
    have hae2 : (OperatorDomain.schrodingerAction (0 : (EquilGraph G L hL).GraphL2) U e : ℝ → ℝ) =ᵐ[
        volume.restrict (Ioo 0 ((EquilGraph G L hL).edgeLen e))]
        fun x ↦ μ * edgeH2Val U.val e x := by
      rw [hact, PiLp.smul_apply]
      filter_upwards [FormDomain.toL2_ae_eq_edgeRep (OperatorDomain.toFormDomain U) e,
        Lp.coeFn_smul μ (OperatorDomain.toL2 U e)] with x hrep hsm
      rw [hsm, Pi.smul_apply, smul_eq_mul, OperatorDomain.toL2_eq, hrep,
        OperatorDomain.edgeH2Val_eq_edgeRep]
    refine eq_edgeOsc_of_ae_secondDeriv ((EquilGraph G L hL).edgeLen_pos e) hμ0 ?_
    filter_upwards [hae1, hae2, Lp.coeFn_zero ℝ 2
        (volume.restrict (Ioo 0 ((EquilGraph G L hL).edgeLen e)))] with x h1 h2 h0
    have h0e : (WithLp.ofLp (0 : (EquilGraph G L hL).GraphL2)) e = 0 := rfl
    rw [h0e, h0, Pi.zero_apply, zero_mul, add_zero] at h1
    exact h1.symm.trans h2
  · apply PiLp.ext; intro e
    have hae1 := OperatorDomain.schrodingerAction_ae_eq (0 : (EquilGraph G L hL).GraphL2) U e
    have hae2 : ((μ • OperatorDomain.toL2 U) e : ℝ → ℝ) =ᵐ[
        volume.restrict (Ioo 0 ((EquilGraph G L hL).edgeLen e))]
        fun x ↦ μ * edgeH2Val U.val e x := by
      rw [PiLp.smul_apply]
      filter_upwards [FormDomain.toL2_ae_eq_edgeRep (OperatorDomain.toFormDomain U) e,
        Lp.coeFn_smul μ (OperatorDomain.toL2 U e)] with x hrep hsm
      rw [hsm, Pi.smul_apply, smul_eq_mul, OperatorDomain.toL2_eq, hrep,
        OperatorDomain.edgeH2Val_eq_edgeRep]
    have hosc_e := (edgeOsc_spec ((EquilGraph G L hL).edgeLen_pos e) hμ0
      (edgeH2Val U.val e 0) (edgeH2Deriv U.val e 0)).2.2
    have hosc_val := (edgeOsc_spec ((EquilGraph G L hL).edgeLen_pos e) hμ0
      (edgeH2Val U.val e 0) (edgeH2Deriv U.val e 0)).1
    apply Lp.ext
    filter_upwards [hae1, hae2, hosc_e, Lp.coeFn_zero ℝ 2
        (volume.restrict (Ioo 0 ((EquilGraph G L hL).edgeLen e))),
      ae_restrict_mem measurableSet_Ioo] with x h1 h2 h3 h0 hxIoo
    have h0e : (WithLp.ofLp (0 : (EquilGraph G L hL).GraphL2)) e = 0 := rfl
    rw [h0e, h0, Pi.zero_apply, zero_mul, add_zero] at h1
    have hsd : edgeH2SecondDeriv U.val e x =
        TauCeti.Wkp.secondDeriv ((EquilGraph G L hL).edgeLen e)
          (edgeOsc ((EquilGraph G L hL).edgeLen_pos e) hμ0
            (edgeH2Val U.val e 0) (edgeH2Deriv U.val e 0)) x := by
      rw [edgeH2SecondDeriv_def, hosc e]
    have hval : edgeH2Val U.val e x =
        oscFun μ (edgeH2Val U.val e 0) (edgeH2Deriv U.val e 0) x := by
      rw [edgeH2Val_def, hosc e]; exact hosc_val x (Ioo_subset_Icc_self hxIoo)
    rw [h1, h2, hsd, h3, hval]; ring

private lemma kirchhoff_flux_iff_sum_edges {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [Fintype G.edgeSet] (L : ℝ) (hL : 0 < L)
    (U : (EquilGraph G L hL).GraphH2)
    (hu : (EquilGraph G L hL).graphH2ToH1 U ∈ (EquilGraph G L hL).formDomainSubmodule ∅) :
    U ∈ (EquilGraph G L hL).operatorDomainSubmodule ∅ 0 ↔
      ∀ v : V,
        (∑ e ∈ Finset.univ.filter (fun e : G.edgeSet ↦ (EquilGraph G L hL).src e = v),
          edgeH2Deriv U e 0) -
        (∑ e ∈ Finset.univ.filter (fun e : G.edgeSet ↦ (EquilGraph G L hL).tgt e = v),
          edgeH2Deriv U e L) = 0 := by
  classical
  rw [OperatorDomain.mem_operatorDomainSubmodule_iff]
  have hrew : ∀ v : V, ∀ [Fintype ((EquilGraph G L hL).IncidHalfEdge v)],
      (∑ h : (EquilGraph G L hL).IncidHalfEdge v,
        (EquilGraph G L hL).halfEdgeNormalDerivL h U) =
      (∑ e ∈ Finset.univ.filter (fun e : G.edgeSet ↦ (EquilGraph G L hL).src e = v),
        edgeH2Deriv U e 0) -
      (∑ e ∈ Finset.univ.filter (fun e : G.edgeSet ↦ (EquilGraph G L hL).tgt e = v),
        edgeH2Deriv U e L) := fun v _ ↦ by
    rw [← Equiv.sum_comp ((EquilGraph G L hL).incidHalfEdgeEquivSum v).symm,
      Fintype.sum_sum_type, Fintype.sum_sum_type,
      Finset.sum_eq_zero fun x : {r : Empty // (EquilGraph G L hL).rayOrigin r = v} ↦ fun _ ↦
        x.val.elim, add_zero]
    have h1 : (∑ x : {e : G.edgeSet // (EquilGraph G L hL).src e = v},
        (EquilGraph G L hL).halfEdgeNormalDerivL
          (((EquilGraph G L hL).incidHalfEdgeEquivSum v).symm (.inl x)) U) =
        ∑ e ∈ Finset.univ.filter (fun e : G.edgeSet ↦ (EquilGraph G L hL).src e = v),
          edgeH2Deriv U e 0 := by
      simp only [incidHalfEdgeEquivSum_symm_inl, halfEdgeNormalDerivL_outEdge]
      refine Finset.sum_bij (fun x _ ↦ x.val)
        (fun x _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.property⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun e he ↦ ⟨⟨e, (Finset.mem_filter.mp he).2⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)
    have h2 : (∑ x : {e : G.edgeSet // (EquilGraph G L hL).tgt e = v},
        (EquilGraph G L hL).halfEdgeNormalDerivL
          (((EquilGraph G L hL).incidHalfEdgeEquivSum v).symm (.inr (.inl x))) U) =
        -∑ e ∈ Finset.univ.filter (fun e : G.edgeSet ↦ (EquilGraph G L hL).tgt e = v),
          edgeH2Deriv U e L := by
      simp only [incidHalfEdgeEquivSum_symm_inr_inl, halfEdgeNormalDerivL_inEdge,
        Finset.sum_neg_distrib, SimpleGraph.toEquilateralMetricGraph_edgeLen]
      refine congrArg Neg.neg (Finset.sum_bij (fun x _ ↦ x.val)
        (fun x _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.property⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun e he ↦ ⟨⟨e, (Finset.mem_filter.mp he).2⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl))
    rw [h1, h2, ← sub_eq_add_neg]
  refine ⟨fun ⟨_, hrob⟩ v ↦ ?_, fun hflux ↦ ⟨hu, fun v _ _ ↦ ?_⟩⟩
  · let _ : Fintype ((EquilGraph G L hL).IncidHalfEdge v) := Fintype.ofFinite _
    have hv := hrob v (Set.notMem_empty v); rw [Pi.zero_apply, zero_mul, hrew v] at hv; exact hv
  · rw [Pi.zero_apply, zero_mul, hrew v]; exact hflux v

private lemma halfEdgeTraceL_outEdge_graphH2ToH1 {V : Type*} (G : SimpleGraph V) (L : ℝ)
    (hL : 0 < L) (U : (EquilGraph G L hL).GraphH2) (e : G.edgeSet) :
    (EquilGraph G L hL).halfEdgeTraceL (.outEdge e rfl) ((EquilGraph G L hL).graphH2ToH1 U) =
      edgeH2Val U e 0 := by
  rw [halfEdgeTraceL_outEdge, edgeH1RepMap_def, graphH2ToH1_apply, edgeH2Val_def,
    TauCeti.Wkp.intervalVal_def, projIcc_left]

private lemma halfEdgeTraceL_inEdge_graphH2ToH1 {V : Type*} (G : SimpleGraph V) (L : ℝ)
    (hL : 0 < L) (U : (EquilGraph G L hL).GraphH2) (e : G.edgeSet) :
    (EquilGraph G L hL).halfEdgeTraceL (.inEdge e rfl) ((EquilGraph G L hL).graphH2ToH1 U) =
      edgeH2Val U e L := by
  rw [halfEdgeTraceL_inEdge, edgeH1RepMap_def, graphH2ToH1_apply, edgeH2Val_def,
    TauCeti.Wkp.intervalVal_def]
  congr 1; ext; simp [projIcc_right hL.le]

private lemma formDomain_equilateral_iff_endpoint_values {V : Type*}
    (G : SimpleGraph V) (L : ℝ) (hL : 0 < L) (U : (EquilGraph G L hL).GraphH2) :
    (EquilGraph G L hL).graphH2ToH1 U ∈ (EquilGraph G L hL).formDomainSubmodule ∅ ↔
      ∃ f : V → ℝ, ∀ e : G.edgeSet,
        edgeH2Val U e 0 = f ((EquilGraph G L hL).src e) ∧
        edgeH2Val U e L = f ((EquilGraph G L hL).tgt e) := by
  classical
  rw [mem_formDomainSubmodule_iff]
  refine ⟨fun ⟨hcont, _⟩ ↦ ?_, fun ⟨f, hf⟩ ↦ ⟨fun v h₁ h₂ ↦ ?_, fun _ hv ↦ hv.elim⟩⟩
  · refine ⟨fun v ↦ if hne : Nonempty ((EquilGraph G L hL).IncidHalfEdge v) then
        (EquilGraph G L hL).halfEdgeTraceL (Classical.choice hne)
          ((EquilGraph G L hL).graphH2ToH1 U)
      else 0, fun e ↦ ⟨?_, ?_⟩⟩
    · have hne : Nonempty ((EquilGraph G L hL).IncidHalfEdge ((EquilGraph G L hL).src e)) :=
        ⟨.outEdge e rfl⟩
      dsimp only; split_ifs
      rw [hcont ((EquilGraph G L hL).src e) (Classical.choice hne) (.outEdge e rfl)]
      exact (halfEdgeTraceL_outEdge_graphH2ToH1 G L hL U e).symm
    · have hne : Nonempty ((EquilGraph G L hL).IncidHalfEdge ((EquilGraph G L hL).tgt e)) :=
        ⟨.inEdge e rfl⟩
      dsimp only; split_ifs
      rw [hcont ((EquilGraph G L hL).tgt e) (Classical.choice hne) (.inEdge e rfl)]
      exact (halfEdgeTraceL_inEdge_graphH2ToH1 G L hL U e).symm
  · have hval : ∀ h : (EquilGraph G L hL).IncidHalfEdge v,
        (EquilGraph G L hL).halfEdgeTraceL h ((EquilGraph G L hL).graphH2ToH1 U) = f v := by
      intro h; cases h with
      | ray r _ => exact r.elim
      | outEdge e hs => subst v; rw [halfEdgeTraceL_outEdge_graphH2ToH1]; exact (hf e).1
      | inEdge e ht => subst v; rw [halfEdgeTraceL_inEdge_graphH2ToH1]; exact (hf e).2
    rw [hval h₁, hval h₂]

private lemma incidHalfEdge_nonempty_of_degree_pos {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (L : ℝ) (hL : 0 < L)
    (hdeg : ∀ v : V, 0 < G.degree v) (v : V) :
    Nonempty ((EquilGraph G L hL).IncidHalfEdge v) := by
  have hne : (G.neighborFinset v).Nonempty :=
    Finset.card_pos.mp (G.card_neighborFinset_eq_degree v ▸ hdeg v)
  have hadj : G.Adj v hne.choose := (G.mem_neighborFinset v hne.choose).mp hne.choose_spec
  let e : G.edgeSet := ⟨s(v, hne.choose), G.mem_edgeSet.mpr hadj⟩
  have hvmem : v ∈ e.val := Sym2.mem_mk_left v hne.choose
  rw [← G.toEquilateralMetricGraph_endpoints L hL e, Sym2.mem_iff] at hvmem
  rcases hvmem with hs | ht
  · exact ⟨.outEdge e hs.symm⟩
  · exact ⟨.inEdge e ht.symm⟩

private lemma vertexVal_operatorDomain_add {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [Fintype G.edgeSet] (L : ℝ) (hL : 0 < L)
    (hdeg : ∀ v : V, 0 < G.degree v) (U₁ U₂ : (EquilGraph G L hL).OperatorDomain ∅ 0) (v : V) :
    FormDomain.vertexVal (OperatorDomain.toFormDomain (U₁ + U₂)) v =
      FormDomain.vertexVal (OperatorDomain.toFormDomain U₁) v +
        FormDomain.vertexVal (OperatorDomain.toFormDomain U₂) v := by
  obtain ⟨h⟩ := incidHalfEdge_nonempty_of_degree_pos G L hL hdeg v
  rw [FormDomain.vertexVal_eq_halfEdgeTraceL _ h, FormDomain.vertexVal_eq_halfEdgeTraceL _ h,
    FormDomain.vertexVal_eq_halfEdgeTraceL _ h, map_add, Submodule.coe_add, map_add]

private lemma vertexVal_operatorDomain_smul {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [Fintype G.edgeSet] (L : ℝ) (hL : 0 < L)
    (hdeg : ∀ v : V, 0 < G.degree v) (r : ℝ) (U : (EquilGraph G L hL).OperatorDomain ∅ 0) (v : V) :
    FormDomain.vertexVal (OperatorDomain.toFormDomain (r • U)) v =
      r * FormDomain.vertexVal (OperatorDomain.toFormDomain U) v := by
  obtain ⟨h⟩ := incidHalfEdge_nonempty_of_degree_pos G L hL hdeg v
  rw [FormDomain.vertexVal_eq_halfEdgeTraceL _ h, FormDomain.vertexVal_eq_halfEdgeTraceL _ h,
    map_smul, Submodule.coe_smul, map_smul, smul_eq_mul]

private lemma vertexVal_operatorDomain_eq_of_endpoint_values {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [Fintype G.edgeSet] (L : ℝ) (hL : 0 < L)
    (hdeg : ∀ v : V, 0 < G.degree v) (U : (EquilGraph G L hL).OperatorDomain ∅ 0)
    {f : V → ℝ}
    (hf : ∀ e : G.edgeSet, edgeH2Val U.val e 0 = f ((EquilGraph G L hL).src e) ∧
      edgeH2Val U.val e L = f ((EquilGraph G L hL).tgt e)) (v : V) :
    FormDomain.vertexVal (OperatorDomain.toFormDomain U) v = f v := by
  have hne : (G.neighborFinset v).Nonempty :=
    Finset.card_pos.mp (G.card_neighborFinset_eq_degree v ▸ hdeg v)
  have hadj : G.Adj v hne.choose := (G.mem_neighborFinset v hne.choose).mp hne.choose_spec
  let e : G.edgeSet := ⟨s(v, hne.choose), G.mem_edgeSet.mpr hadj⟩
  have hvmem : v ∈ e.val := Sym2.mem_mk_left v hne.choose
  rw [← G.toEquilateralMetricGraph_endpoints L hL e, Sym2.mem_iff] at hvmem
  rcases hvmem with hs | ht
  · rw [hs, ← FormDomain.edgeRep_at_zero, ← OperatorDomain.edgeH2Val_eq_edgeRep]; exact (hf e).1
  · rw [ht, ← FormDomain.edgeRep_at_edgeLen (e := e),
      ← OperatorDomain.edgeH2Val_eq_edgeRep, SimpleGraph.toEquilateralMetricGraph_edgeLen]
    exact (hf e).2

private lemma sum_neighbor_eq_incidence_sums {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [Fintype G.edgeSet] (L : ℝ) (hL : 0 < L)
    (f : V → ℝ) (v : V) :
    (∑ e ∈ Finset.univ.filter (fun e : G.edgeSet ↦ (EquilGraph G L hL).src e = v),
        f ((EquilGraph G L hL).tgt e)) +
      (∑ e ∈ Finset.univ.filter (fun e : G.edgeSet ↦ (EquilGraph G L hL).tgt e = v),
        f ((EquilGraph G L hL).src e)) =
      ∑ w ∈ G.neighborFinset v, f w := by
  classical
  let s₁ := Finset.univ.filter (fun e : G.edgeSet ↦ (EquilGraph G L hL).src e = v)
  let s₂ := Finset.univ.filter (fun e : G.edgeSet ↦ (EquilGraph G L hL).tgt e = v)
  have hdisj : Disjoint s₁ s₂ := Finset.disjoint_left.mpr fun e h1 h2 ↦ by
    simp only [s₁, s₂, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact G.toEquilateralMetricGraph_src_ne_tgt L hL e (h1.trans h2.symm)
  have hunion : s₁ ∪ s₂ = Finset.univ.filter (fun e : G.edgeSet ↦ v ∈ e.val) := by
    ext e; have hend := G.toEquilateralMetricGraph_endpoints L hL e
    simp only [s₁, s₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← hend, Sym2.mem_iff]
    exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
  have hsum12 : (∑ e ∈ s₁, f ((EquilGraph G L hL).tgt e)) +
      (∑ e ∈ s₂, f ((EquilGraph G L hL).src e)) =
      ∑ e ∈ s₁ ∪ s₂, (if (EquilGraph G L hL).src e = v then f ((EquilGraph G L hL).tgt e)
        else f ((EquilGraph G L hL).src e)) := by
    rw [Finset.sum_union hdisj]; congr 1
    · refine Finset.sum_congr rfl fun e he ↦ ?_
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_filter.mp he).2 h]
    · refine Finset.sum_congr rfl fun e he ↦ ?_
      have ht : (EquilGraph G L hL).tgt e = v := (Finset.mem_filter.mp he).2
      rw [ite_eq_right_iff.mpr fun hs ↦
        absurd (hs.trans ht.symm) (G.toEquilateralMetricGraph_src_ne_tgt L hL e)]
  rw [hsum12, hunion]
  refine Finset.sum_bij (fun e _ ↦ if (EquilGraph G L hL).src e = v then
      (EquilGraph G L hL).tgt e else (EquilGraph G L hL).src e) ?_ ?_ ?_ ?_
  · intro e he; have hend := G.toEquilateralMetricGraph_endpoints L hL e
    have hadj : G.Adj ((EquilGraph G L hL).src e) ((EquilGraph G L hL).tgt e) := by
      rw [← SimpleGraph.mem_edgeSet, hend]; exact e.property
    rw [Finset.mem_filter, ← hend, Sym2.mem_iff] at he
    split_ifs with hs
    · rw [SimpleGraph.mem_neighborFinset, ← hs]; exact hadj
    · have ht : (EquilGraph G L hL).tgt e = v := (he.2.resolve_left (Ne.symm hs)).symm
      rw [SimpleGraph.mem_neighborFinset, ← ht]; exact hadj.symm
  · intro e₁ he₁ e₂ he₂ heq
    have hend₁ := G.toEquilateralMetricGraph_endpoints L hL e₁
    have hend₂ := G.toEquilateralMetricGraph_endpoints L hL e₂
    rw [Finset.mem_filter, ← hend₁, Sym2.mem_iff] at he₁
    rw [Finset.mem_filter, ← hend₂, Sym2.mem_iff] at he₂
    apply Subtype.ext; rw [← hend₁, ← hend₂]
    split_ifs at heq with hs₁ hs₂ hs₂
    · rw [hs₁, hs₂, heq]
    · rw [hs₁, ← he₂.2.resolve_left (Ne.symm hs₂), heq, Sym2.eq_swap]
    · rw [← he₁.2.resolve_left (Ne.symm hs₁), hs₂, heq, Sym2.eq_swap]
    · rw [← he₁.2.resolve_left (Ne.symm hs₁), ← he₂.2.resolve_left (Ne.symm hs₂), heq]
  · intro w hw; have hadj : G.Adj v w := (G.mem_neighborFinset v w).mp hw
    let e : G.edgeSet := ⟨s(v, w), G.mem_edgeSet.mpr hadj⟩
    have hend : s((EquilGraph G L hL).src e, (EquilGraph G L hL).tgt e) = s(v, w) :=
      G.toEquilateralMetricGraph_endpoints L hL e
    refine ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Sym2.mem_mk_left v w⟩, ?_⟩
    rw [Sym2.eq_iff] at hend
    rcases hend with ⟨hs, ht⟩ | ⟨hs, ht⟩
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hs h, ht]
    · have hne : (EquilGraph G L hL).src e ≠ v := by rw [hs]; exact hadj.ne'
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, hs]
  · intro _ _; split_ifs <;> rfl

private lemma card_incidence_sums_eq_degree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [Fintype G.edgeSet] (L : ℝ) (hL : 0 < L) (v : V) :
    #(Finset.univ.filter (fun e : G.edgeSet ↦ (EquilGraph G L hL).src e = v)) +
      #(Finset.univ.filter (fun e : G.edgeSet ↦ (EquilGraph G L hL).tgt e = v)) =
      G.degree v := by
  classical
  have h := sum_neighbor_eq_incidence_sums G L hL (fun _ ↦ (1 : ℝ)) v
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, SimpleGraph.card_neighborFinset_eq_degree]
    at h
  exact_mod_cast h

private lemma sum_edge_sq_endpoint_eq_vertex_deg {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [Fintype G.edgeSet] (L : ℝ) (hL : 0 < L)
    (f : V → ℝ) :
    (∑ e : G.edgeSet, f ((EquilGraph G L hL).src e) ^ 2) +
      (∑ e : G.edgeSet, f ((EquilGraph G L hL).tgt e) ^ 2) =
      ∑ v : V, f v * ((G.degree v : ℝ) * f v) := by
  classical
  have hfib : ∀ (ep : G.edgeSet → V), ∑ e : G.edgeSet, f (ep e) ^ 2 =
      ∑ v : V, (#(Finset.univ.filter (fun e : G.edgeSet ↦ ep e = v)) : ℝ) * f v ^ 2 := fun ep ↦ by
    rw [← Finset.sum_fiberwise_of_maps_to (g := ep) (t := Finset.univ) fun _ _ ↦ Finset.mem_univ _]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.sum_congr rfl fun e he ↦ by rw [(Finset.mem_filter.mp he).2],
      Finset.sum_const, nsmul_eq_mul]
  rw [hfib (EquilGraph G L hL).src, hfib (EquilGraph G L hL).tgt, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hdeg_sum : (#(Finset.univ.filter (fun e : G.edgeSet ↦ (EquilGraph G L hL).src e = v)) : ℝ) +
      (#(Finset.univ.filter (fun e : G.edgeSet ↦ (EquilGraph G L hL).tgt e = v)) : ℝ) =
      G.degree v := by exact_mod_cast card_incidence_sums_eq_degree G L hL v
  calc _ = ((#(Finset.univ.filter (fun e : G.edgeSet ↦ (EquilGraph G L hL).src e = v)) : ℝ) +
        (#(Finset.univ.filter (fun e : G.edgeSet ↦ (EquilGraph G L hL).tgt e = v)) : ℝ)) *
        f v ^ 2 := by ring
    _ = f v * ((G.degree v : ℝ) * f v) := by rw [hdeg_sum]; ring

private lemma sum_edge_sq_sub_eq_vertex_quad {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [Fintype G.edgeSet] (L : ℝ) (hL : 0 < L)
    (f : V → ℝ) :
    ∑ e : G.edgeSet, (f ((EquilGraph G L hL).src e) - f ((EquilGraph G L hL).tgt e)) ^ 2 =
      ∑ v : V, f v * ((G.degree v : ℝ) * f v - ∑ w ∈ G.neighborFinset v, f w) := by
  classical
  have hdecomp : ∀ e : G.edgeSet,
      (f ((EquilGraph G L hL).src e) - f ((EquilGraph G L hL).tgt e)) ^ 2 =
        (f ((EquilGraph G L hL).src e) ^ 2 + f ((EquilGraph G L hL).tgt e) ^ 2) -
          (f ((EquilGraph G L hL).src e) * f ((EquilGraph G L hL).tgt e) +
            f ((EquilGraph G L hL).tgt e) * f ((EquilGraph G L hL).src e)) := fun _ ↦ by ring
  simp_rw [hdecomp, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hcross : (∑ e : G.edgeSet, f ((EquilGraph G L hL).src e) * f ((EquilGraph G L hL).tgt e)) +
      (∑ e : G.edgeSet, f ((EquilGraph G L hL).tgt e) * f ((EquilGraph G L hL).src e)) =
      ∑ v : V, f v * (∑ w ∈ G.neighborFinset v, f w) := by
    have hc : ∀ (ep₁ ep₂ : G.edgeSet → V), ∑ e : G.edgeSet, f (ep₁ e) * f (ep₂ e) =
        ∑ v : V, f v * ∑ e ∈ Finset.univ.filter (fun e : G.edgeSet ↦ ep₁ e = v), f (ep₂ e) :=
      fun ep₁ ep₂ ↦ by
        rw [← Finset.sum_fiberwise_of_maps_to (g := ep₁) (t := Finset.univ)
          fun _ _ ↦ Finset.mem_univ _]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun e he ↦ by rw [(Finset.mem_filter.mp he).2]
    rw [hc _ _, hc _ _, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [← mul_add, sum_neighbor_eq_incidence_sums G L hL f v]
  rw [sum_edge_sq_endpoint_eq_vertex_deg, hcross, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ by ring

private lemma sum_edge_sq_add_eq_vertex_quad {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [Fintype G.edgeSet] (L : ℝ) (hL : 0 < L)
    (f : V → ℝ) :
    ∑ e : G.edgeSet, (f ((EquilGraph G L hL).src e) + f ((EquilGraph G L hL).tgt e)) ^ 2 =
      ∑ v : V, f v * ((G.degree v : ℝ) * f v + ∑ w ∈ G.neighborFinset v, f w) := by
  classical
  have h1 := sum_edge_sq_sub_eq_vertex_quad G L hL f
  have h2 : (∑ e : G.edgeSet,
      (f ((EquilGraph G L hL).src e) + f ((EquilGraph G L hL).tgt e)) ^ 2) +
      (∑ e : G.edgeSet,
      (f ((EquilGraph G L hL).src e) - f ((EquilGraph G L hL).tgt e)) ^ 2) =
      2 * ∑ v : V, f v * ((G.degree v : ℝ) * f v) := by
    rw [← Finset.sum_add_distrib]
    have hpt : ∀ e : G.edgeSet,
        (f ((EquilGraph G L hL).src e) + f ((EquilGraph G L hL).tgt e)) ^ 2 +
          (f ((EquilGraph G L hL).src e) - f ((EquilGraph G L hL).tgt e)) ^ 2 =
          2 * (f ((EquilGraph G L hL).src e) ^ 2 + f ((EquilGraph G L hL).tgt e) ^ 2) :=
      fun _ ↦ by ring
    simp_rw [hpt, ← Finset.mul_sum, Finset.sum_add_distrib]
    rw [sum_edge_sq_endpoint_eq_vertex_deg]
  have hrhs : (∑ v : V, f v * ((G.degree v : ℝ) * f v + ∑ w ∈ G.neighborFinset v, f w)) +
      (∑ v : V, f v * ((G.degree v : ℝ) * f v - ∑ w ∈ G.neighborFinset v, f w)) =
      2 * ∑ v : V, f v * ((G.degree v : ℝ) * f v) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ by ring
  linarith

private lemma normLapMatrix_mulVec_apply_pos {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v : V, 0 < G.degree v)
    (g : V → ℝ) (v : V) :
    (G.normLapMatrix *ᵥ g) v = g v -
      ∑ u ∈ G.neighborFinset v, (1 / Real.sqrt ((G.degree v : ℝ) * G.degree u)) * g u := by
  rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v),
    G.normLapMatrix_apply_self_of_degree_pos (hdeg v), one_mul, sub_eq_add_neg]
  congr 1
  have hsub : G.neighborFinset v ⊆ Finset.univ.erase v := fun u hu ↦
    Finset.mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset v u).mp hu)).symm, Finset.mem_univ u⟩
  rw [← Finset.sum_neg_distrib, ← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun u hu ↦ ?_
    rw [G.normLapMatrix_apply_of_adj ((G.mem_neighborFinset v u).mp hu)]; ring
  · intro u hu hnot
    have huv : v ≠ u := (Finset.ne_of_mem_erase hu).symm
    have hadj : ¬ G.Adj v u := fun h ↦ hnot ((G.mem_neighborFinset v u).mpr h)
    rw [G.normLapMatrix_apply_of_ne_not_adj huv hadj]; ring

private lemma normLapMatrix_ker_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v : V, 0 < G.degree v)
    (c : ℝ) (f : V → ℝ) :
    shiftedLin G.normLapMatrix c (fun v ↦ Real.sqrt (G.degree v) * f v) = 0 ↔
      ∀ v : V, (∑ w ∈ G.neighborFinset v, f w) - (1 - c) * (G.degree v : ℝ) * f v = 0 := by
  rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, Matrix.toLin'_apply',
    Matrix.mulVecLin_apply, sub_eq_zero, funext_iff]
  refine forall_congr' fun v ↦ ?_
  rw [normLapMatrix_mulVec_apply_pos G hdeg, Pi.smul_apply, smul_eq_mul]
  have hdv : (0 : ℝ) < G.degree v := Nat.cast_pos.mpr (hdeg v)
  have hsv : Real.sqrt (G.degree v) ≠ 0 := (Real.sqrt_pos.mpr hdv).ne'
  have hsq : Real.sqrt (G.degree v) * Real.sqrt (G.degree v) = G.degree v :=
    Real.mul_self_sqrt hdv.le
  have hsum : (∑ u ∈ G.neighborFinset v,
      (1 / Real.sqrt ((G.degree v : ℝ) * G.degree u)) * (Real.sqrt (G.degree u) * f u)) =
      (∑ u ∈ G.neighborFinset v, f u) / Real.sqrt (G.degree v) := by
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hsu : Real.sqrt (G.degree u) ≠ 0 :=
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hdeg u))).ne'
    rw [Real.sqrt_mul hdv.le]; field_simp [hsv, hsu]
  have h1 : (Real.sqrt (G.degree v) * f v) * Real.sqrt (G.degree v) = (G.degree v : ℝ) * f v := by
    calc _ = (Real.sqrt (G.degree v) * Real.sqrt (G.degree v)) * f v := by ring
      _ = (G.degree v : ℝ) * f v := by rw [hsq]
  have h2 : (c * (Real.sqrt (G.degree v) * f v)) * Real.sqrt (G.degree v) =
      c * (G.degree v : ℝ) * f v := by
    calc _ = c * (Real.sqrt (G.degree v) * Real.sqrt (G.degree v)) * f v := by ring
      _ = c * (G.degree v : ℝ) * f v := by rw [hsq]
  rw [hsum, ← mul_left_inj' hsv, sub_mul, div_mul_cancel₀ _ hsv, h1, h2]
  constructor <;> intro h <;> linarith

private def orientedIncidenceMatrix {V : Type*} [DecidableEq V] (G : SimpleGraph V) (L : ℝ)
    (hL : 0 < L) (ε : ℝ) : Matrix V G.edgeSet ℝ :=
  Matrix.of fun v e ↦
    (if (EquilGraph G L hL).src e = v then (1 : ℝ) else 0) -
      ε * (if (EquilGraph G L hL).tgt e = v then (1 : ℝ) else 0)

private lemma orientedIncidenceMatrix_mulVec_apply {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [Fintype G.edgeSet] (L : ℝ) (hL : 0 < L) (ε : ℝ) (c : G.edgeSet → ℝ)
    (v : V) :
    (orientedIncidenceMatrix G L hL ε *ᵥ c) v =
      (∑ e ∈ Finset.univ.filter (fun e : G.edgeSet ↦ (EquilGraph G L hL).src e = v), c e) -
        ε * ∑ e ∈ Finset.univ.filter (fun e : G.edgeSet ↦ (EquilGraph G L hL).tgt e = v),
          c e := by
  simp only [Matrix.mulVec, dotProduct, orientedIncidenceMatrix, Matrix.of_apply, sub_mul,
    Finset.sum_sub_distrib, boole_mul, mul_assoc, ← Finset.mul_sum, ← Finset.sum_filter]

private lemma orientedIncidenceMatrix_transpose_mulVec_apply {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (L : ℝ) (hL : 0 < L) (ε : ℝ) (f : V → ℝ) (e : G.edgeSet) :
    ((orientedIncidenceMatrix G L hL ε)ᵀ *ᵥ f) e =
      f ((EquilGraph G L hL).src e) - ε * f ((EquilGraph G L hL).tgt e) := by
  rw [Matrix.mulVec, dotProduct]
  simp only [Matrix.transpose_apply, orientedIncidenceMatrix, Matrix.of_apply, sub_mul, boole_mul,
    mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte]

private lemma normLapMatrix_ker_of_incidence_scale {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (L : ℝ) (hL : 0 < L)
    (hdeg : ∀ v : V, 0 < G.degree v) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (f : V → ℝ)
    (hedge_eq : ∀ e : G.edgeSet,
      f ((EquilGraph G L hL).tgt e) = ε * f ((EquilGraph G L hL).src e)) :
    shiftedLin G.normLapMatrix (1 - ε) (fun v ↦ Real.sqrt (G.degree v) * f v) = 0 := by
  let _ : Fintype G.edgeSet := Fintype.ofFinite _
  rw [normLapMatrix_ker_iff G hdeg]; intro v
  have hsum_nb := sum_neighbor_eq_incidence_sums G L hL f v
  have hdeg_sum : (Finset.card (Finset.univ.filter (fun e : G.edgeSet ↦
        (EquilGraph G L hL).src e = v)) : ℝ) +
      (Finset.card (Finset.univ.filter (fun e : G.edgeSet ↦
        (EquilGraph G L hL).tgt e = v)) : ℝ) = G.degree v := by
    exact_mod_cast card_incidence_sums_eq_degree G L hL v
  have hs1 : ∑ e ∈ Finset.univ.filter (fun e : G.edgeSet ↦ (EquilGraph G L hL).src e = v),
      f ((EquilGraph G L hL).tgt e) =
      ε * (Finset.card (Finset.univ.filter (fun e : G.edgeSet ↦
        (EquilGraph G L hL).src e = v)) : ℝ) * f v := by
    have hc : ∑ _e ∈ Finset.univ.filter (fun e : G.edgeSet ↦ (EquilGraph G L hL).src e = v),
        f v = (Finset.card (Finset.univ.filter (fun e : G.edgeSet ↦
          (EquilGraph G L hL).src e = v)) : ℝ) * f v := by simp
    rw [mul_assoc, ← hc, Finset.mul_sum]
    exact Finset.sum_congr rfl fun e he ↦ by rw [hedge_eq e, (Finset.mem_filter.mp he).2]
  have hs2 : ∑ e ∈ Finset.univ.filter (fun e : G.edgeSet ↦ (EquilGraph G L hL).tgt e = v),
      f ((EquilGraph G L hL).src e) =
      ε * (Finset.card (Finset.univ.filter (fun e : G.edgeSet ↦
        (EquilGraph G L hL).tgt e = v)) : ℝ) * f v := by
    have hc : ∑ _e ∈ Finset.univ.filter (fun e : G.edgeSet ↦ (EquilGraph G L hL).tgt e = v),
        f v = (Finset.card (Finset.univ.filter (fun e : G.edgeSet ↦
          (EquilGraph G L hL).tgt e = v)) : ℝ) * f v := by simp
    rw [mul_assoc, ← hc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    have ht : (EquilGraph G L hL).tgt e = v := (Finset.mem_filter.mp he).2
    have heq := hedge_eq e; rw [ht] at heq; rcases hε with rfl | rfl <;> linarith
  rw [hs1, hs2] at hsum_nb
  rcases hε with rfl | rfl
  · simp only [one_mul, sub_self, sub_zero] at hsum_nb ⊢
    linear_combination -hsum_nb + f v * hdeg_sum
  · simp only [neg_one_mul, sub_neg_eq_add, one_add_one_eq_two] at hsum_nb ⊢
    linear_combination -hsum_nb - f v * hdeg_sum

private lemma finrank_ker_orientedIncidenceMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [Fintype G.edgeSet] (L : ℝ) (hL : 0 < L)
    (hdeg : ∀ v : V, 0 < G.degree v) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    Module.finrank ℝ (LinearMap.ker (orientedIncidenceMatrix G L hL ε).mulVecLin) +
      Fintype.card V =
      #G.edgeFinset +
        Module.finrank ℝ (LinearMap.ker (shiftedLin G.normLapMatrix (1 - ε))) := by
  let B := orientedIncidenceMatrix G L hL ε
  have hker_eq : LinearMap.ker Bᵀ.mulVecLin ≃ₗ[ℝ]
      LinearMap.ker (shiftedLin G.normLapMatrix (1 - ε)) :=
    { toFun := fun f ↦ ⟨fun v ↦ Real.sqrt (G.degree v) * f.val v, by
        rw [LinearMap.mem_ker]
        refine normLapMatrix_ker_of_incidence_scale G L hL hdeg hε f.val fun e ↦ ?_
        have he0 := congrFun (LinearMap.mem_ker.mp f.property) e
        rw [Matrix.mulVecLin_apply, orientedIncidenceMatrix_transpose_mulVec_apply,
          Pi.zero_apply] at he0
        rcases hε with rfl | rfl <;> linarith⟩
      map_add' := fun _ _ ↦ Subtype.ext <| funext fun v ↦ by simp [mul_add]
      map_smul' := fun r _ ↦ Subtype.ext <| funext fun v ↦ by simp [mul_left_comm]
      invFun := fun g ↦ ⟨fun v ↦ g.val v / Real.sqrt (G.degree v), by
        rw [LinearMap.mem_ker]; ext e
        rw [Matrix.mulVecLin_apply, orientedIncidenceMatrix_transpose_mulVec_apply, Pi.zero_apply]
        let f : V → ℝ := fun v ↦ g.val v / Real.sqrt (G.degree v)
        have hg : shiftedLin G.normLapMatrix (1 - ε)
            (fun v ↦ Real.sqrt (G.degree v) * f v) = 0 := by
          have hfn : (fun v ↦ Real.sqrt (G.degree v) * f v) = g.val := funext fun v ↦
            mul_div_cancel₀ _ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hdeg v))).ne'
          rw [hfn]; exact LinearMap.mem_ker.mp g.property
        have hgv := (normLapMatrix_ker_iff G hdeg (1 - ε) f).mp hg
        rcases hε with rfl | rfl
        · simp only [sub_self, sub_zero] at hgv
          have hdot : ∑ v : V, f v * ((G.degree v : ℝ) * f v - ∑ w ∈ G.neighborFinset v, f w) = 0 :=
            Finset.sum_eq_zero fun v _ ↦ by
              have hv : (G.degree v : ℝ) * f v - ∑ w ∈ G.neighborFinset v, f w = 0 := by
                linarith [hgv v]
              rw [hv, mul_zero]
          have hquad := (sum_edge_sq_sub_eq_vertex_quad G L hL f).trans hdot
          have hall0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hquad
          have h0 := sq_eq_zero_iff.mp (hall0 e (Finset.mem_univ e)); simp only [one_mul]; linarith
        · simp only [sub_neg_eq_add, one_add_one_eq_two] at hgv
          have hdot : ∑ v : V, f v * ((G.degree v : ℝ) * f v + ∑ w ∈ G.neighborFinset v, f w) = 0 :=
            Finset.sum_eq_zero fun v _ ↦ by
              have hv : (G.degree v : ℝ) * f v + ∑ w ∈ G.neighborFinset v, f w = 0 := by
                linarith [hgv v]
              rw [hv, mul_zero]
          have hquad := (sum_edge_sq_add_eq_vertex_quad G L hL f).trans hdot
          have hall0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hquad
          have h0 := sq_eq_zero_iff.mp (hall0 e (Finset.mem_univ e))
          simp only [neg_one_mul, sub_neg_eq_add]; linarith⟩
      left_inv := fun f ↦ Subtype.ext <| funext fun v ↦
        mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hdeg v))).ne'
      right_inv := fun g ↦ Subtype.ext <| funext fun v ↦
        mul_div_cancel₀ _ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hdeg v))).ne' }
  have hrk1 := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
  have hrk2 := LinearMap.finrank_range_add_finrank_ker Bᵀ.mulVecLin
  rw [Module.finrank_pi, ← Set.toFinset_card G.edgeSet] at hrk1
  rw [Module.finrank_pi] at hrk2
  have hrange : Module.finrank ℝ (LinearMap.range B.mulVecLin) =
      Module.finrank ℝ (LinearMap.range Bᵀ.mulVecLin) := by
    rw [Matrix.finrank_range_mulVecLin, Matrix.finrank_range_mulVecLin, Matrix.rank_transpose]
  rw [hker_eq.finrank_eq] at hrk2
  change Module.finrank ℝ (LinearMap.ker B.mulVecLin) + Fintype.card V =
    #G.edgeSet.toFinset + Module.finrank ℝ (LinearMap.ker (shiftedLin G.normLapMatrix (1 - ε)))
  omega

private lemma edgeH2Deriv_smul {V : Type*} (G : SimpleGraph V) (L : ℝ) (hL : 0 < L)
    (r : ℝ) (U : (EquilGraph G L hL).GraphH2) (e : G.edgeSet) (x : ℝ) :
    edgeH2Deriv (r • U) e x = r * edgeH2Deriv U e x := by
  simp only [edgeH2Deriv_def, PiLp.smul_apply, TauCeti.Wkp.intervalDeriv_def, map_smul,
    smul_apply, smul_eq_mul]

private def slopeLiftH2 {V : Type*} (G : SimpleGraph V) (L : ℝ) (hL : 0 < L)
    {μ : ℝ} (hμ0 : 0 ≤ μ) (α c : ℝ) (f : V → ℝ) : (EquilGraph G L hL).GraphH2 :=
  WithLp.toLp 2 fun e ↦ edgeOsc ((EquilGraph G L hL).edgeLen_pos e) hμ0
    (f ((EquilGraph G L hL).src e))
    (α * (f ((EquilGraph G L hL).tgt e) - c * f ((EquilGraph G L hL).src e)))

private def dirichletLiftH2 {V : Type*} (G : SimpleGraph V) (L : ℝ) (hL : 0 < L)
    {μ : ℝ} (hμ0 : 0 ≤ μ) (f : V → ℝ) (c : G.edgeSet → ℝ) : (EquilGraph G L hL).GraphH2 :=
  WithLp.toLp 2 fun e ↦ edgeOsc ((EquilGraph G L hL).edgeLen_pos e) hμ0
    (f ((EquilGraph G L hL).src e)) (c e)

private lemma slope_flux_identity {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [Fintype G.edgeSet] (L : ℝ) (hL : 0 < L)
    (α c : ℝ) (f : V → ℝ) (v : V) :
    (∑ e ∈ Finset.univ.filter (fun e : G.edgeSet ↦ (EquilGraph G L hL).src e = v),
      α * (f ((EquilGraph G L hL).tgt e) - c * f ((EquilGraph G L hL).src e))) -
    (∑ e ∈ Finset.univ.filter (fun e : G.edgeSet ↦ (EquilGraph G L hL).tgt e = v),
      α * (c * f ((EquilGraph G L hL).tgt e) - f ((EquilGraph G L hL).src e))) =
    α * ((∑ w ∈ G.neighborFinset v, f w) - c * (G.degree v : ℝ) * f v) := by
  have h1 : (∑ e ∈ Finset.univ.filter (fun e : G.edgeSet ↦ (EquilGraph G L hL).src e = v),
      α * (f ((EquilGraph G L hL).tgt e) - c * f ((EquilGraph G L hL).src e))) =
      α * ((∑ e ∈ Finset.univ.filter (fun e : G.edgeSet ↦ (EquilGraph G L hL).src e = v),
        f ((EquilGraph G L hL).tgt e)) -
        (Finset.card (Finset.univ.filter (fun e : G.edgeSet ↦
          (EquilGraph G L hL).src e = v)) : ℝ) * c * f v) := by
    rw [← Finset.mul_sum]; congr 1
    rw [Finset.sum_congr rfl fun e he ↦ by rw [(Finset.mem_filter.mp he).2],
      Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]; ring
  have h2 : (∑ e ∈ Finset.univ.filter (fun e : G.edgeSet ↦ (EquilGraph G L hL).tgt e = v),
      α * (c * f ((EquilGraph G L hL).tgt e) - f ((EquilGraph G L hL).src e))) =
      α * (c * (Finset.card (Finset.univ.filter (fun e : G.edgeSet ↦
          (EquilGraph G L hL).tgt e = v)) : ℝ) * f v -
        ∑ e ∈ Finset.univ.filter (fun e : G.edgeSet ↦ (EquilGraph G L hL).tgt e = v),
          f ((EquilGraph G L hL).src e)) := by
    rw [← Finset.mul_sum]; congr 1
    rw [Finset.sum_congr rfl fun e he ↦ by rw [(Finset.mem_filter.mp he).2],
      Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]; ring
  have hdeg_sum : (Finset.card (Finset.univ.filter (fun e : G.edgeSet ↦
        (EquilGraph G L hL).src e = v)) : ℝ) +
      (Finset.card (Finset.univ.filter (fun e : G.edgeSet ↦
        (EquilGraph G L hL).tgt e = v)) : ℝ) = G.degree v := by
    exact_mod_cast card_incidence_sums_eq_degree G L hL v
  rw [h1, h2, ← sum_neighbor_eq_incidence_sums G L hL f v, ← hdeg_sum]; ring

private lemma slopeLiftH2_endpoints {V : Type*} (G : SimpleGraph V) (L : ℝ) (hL : 0 < L)
    {μ α c : ℝ} (hμ0 : 0 ≤ μ) (hvalL : ∀ u w : ℝ, oscFun μ u (α * (w - c * u)) L = w)
    (f : V → ℝ) (e : G.edgeSet) :
    edgeH2Val (slopeLiftH2 G L hL hμ0 α c f) e 0 = f ((EquilGraph G L hL).src e) ∧
    edgeH2Val (slopeLiftH2 G L hL hμ0 α c f) e L = f ((EquilGraph G L hL).tgt e) := by
  refine ⟨?_, ?_⟩
  · simpa [edgeH2Val_def, slopeLiftH2] using
      edgeOsc_val_zero ((EquilGraph G L hL).edgeLen_pos e) hμ0 _ _
  · have hvl := edgeOsc_val_len ((EquilGraph G L hL).edgeLen_pos e) hμ0
      (f ((EquilGraph G L hL).src e))
      (α * (f ((EquilGraph G L hL).tgt e) - c * f ((EquilGraph G L hL).src e)))
    change TauCeti.Wkp.intervalVal _ _ L = oscFun μ _ _ L at hvl
    rw [hvalL] at hvl; simpa [edgeH2Val_def, slopeLiftH2] using hvl

private lemma slopeLiftH2_mem_operatorDomain {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [Fintype G.edgeSet] (L : ℝ) (hL : 0 < L)
    (hdeg : ∀ v : V, 0 < G.degree v) {μ α c : ℝ} (hμ0 : 0 ≤ μ)
    (hvalL : ∀ u w : ℝ, oscFun μ u (α * (w - c * u)) L = w)
    (hderL : ∀ u w : ℝ, oscDerivFun μ u (α * (w - c * u)) L = α * (c * w - u))
    (f : V → ℝ)
    (hf : shiftedLin G.normLapMatrix (1 - c) (fun v ↦ Real.sqrt (G.degree v) * f v) = 0) :
    slopeLiftH2 G L hL hμ0 α c f ∈ (EquilGraph G L hL).operatorDomainSubmodule ∅ 0 := by
  have hform : (EquilGraph G L hL).graphH2ToH1 (slopeLiftH2 G L hL hμ0 α c f) ∈
      (EquilGraph G L hL).formDomainSubmodule ∅ :=
    (formDomain_equilateral_iff_endpoint_values G L hL _).mpr
      ⟨f, slopeLiftH2_endpoints G L hL hμ0 hvalL f⟩
  rw [kirchhoff_flux_iff_sum_edges G L hL _ hform]; intro v
  have hfv := (normLapMatrix_ker_iff G hdeg (1 - c) f).mp hf v
  rw [sub_sub_cancel] at hfv
  have h1 : (∑ e ∈ Finset.univ.filter (fun e : G.edgeSet ↦ (EquilGraph G L hL).src e = v),
      edgeH2Deriv (slopeLiftH2 G L hL hμ0 α c f) e 0) =
      ∑ e ∈ Finset.univ.filter (fun e : G.edgeSet ↦ (EquilGraph G L hL).src e = v),
        α * (f ((EquilGraph G L hL).tgt e) - c * f ((EquilGraph G L hL).src e)) :=
    Finset.sum_congr rfl fun e _ ↦ by
      simpa [edgeH2Deriv_def, slopeLiftH2] using
        edgeOsc_deriv_zero ((EquilGraph G L hL).edgeLen_pos e) hμ0 _ _
  have h2 : (∑ e ∈ Finset.univ.filter (fun e : G.edgeSet ↦ (EquilGraph G L hL).tgt e = v),
      edgeH2Deriv (slopeLiftH2 G L hL hμ0 α c f) e L) =
      ∑ e ∈ Finset.univ.filter (fun e : G.edgeSet ↦ (EquilGraph G L hL).tgt e = v),
        α * (c * f ((EquilGraph G L hL).tgt e) - f ((EquilGraph G L hL).src e)) := by
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    have hdl := edgeOsc_deriv_len ((EquilGraph G L hL).edgeLen_pos e) hμ0
      (f ((EquilGraph G L hL).src e))
      (α * (f ((EquilGraph G L hL).tgt e) - c * f ((EquilGraph G L hL).src e)))
    change TauCeti.Wkp.intervalDeriv _ _ L = oscDerivFun μ _ _ L at hdl
    rw [hderL] at hdl; simpa [edgeH2Deriv_def, slopeLiftH2] using hdl
  rw [h1, h2, slope_flux_identity, hfv, mul_zero]

private def vertexScaledLin {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [Fintype G.edgeSet] (L : ℝ) (hL : 0 < L)
    (hdeg : ∀ v : V, 0 < G.degree v) (μ : ℝ) :
    (EquilGraph G L hL).kirchhoffEigenspace μ →ₗ[ℝ] (V → ℝ) where
  toFun U v :=
    Real.sqrt (G.degree v) * FormDomain.vertexVal (OperatorDomain.toFormDomain U.val) v
  map_add' U₁ U₂ := funext fun v ↦ by
    change Real.sqrt (G.degree v) *
      FormDomain.vertexVal (OperatorDomain.toFormDomain (U₁.val + U₂.val)) v = _
    rw [vertexVal_operatorDomain_add G L hL hdeg, mul_add]; rfl
  map_smul' r U := funext fun v ↦ by
    change Real.sqrt (G.degree v) *
      FormDomain.vertexVal (OperatorDomain.toFormDomain (r • U.val)) v = _
    rw [vertexVal_operatorDomain_smul G L hL hdeg, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply]; ring

private def edgeStartDerivLin {V : Type*} [Finite V]
    (G : SimpleGraph V) [Fintype G.edgeSet] (L : ℝ) (hL : 0 < L) (μ : ℝ) :
    (EquilGraph G L hL).kirchhoffEigenspace μ →ₗ[ℝ] (G.edgeSet → ℝ) where
  toFun U e := edgeH2Deriv U.val.val e 0
  map_add' U₁ U₂ := funext fun e ↦ intervalDeriv_add _ (U₁.val.val e) (U₂.val.val e) 0
  map_smul' r U := funext fun e ↦ edgeH2Deriv_smul G L hL r U.val e 0

end EquilateralHelpers

section EquilateralTheorems

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (L : ℝ) (hL : 0 < L)

private lemma nonempty_kirchhoffEigenspaceEquivKerOfSlope
    (hdeg : ∀ v : V, 0 < G.degree v) {μ α c : ℝ} (hμ0 : 0 ≤ μ) (hα : α ≠ 0)
    (hvalL : ∀ u w : ℝ, oscFun μ u (α * (w - c * u)) L = w)
    (hderL : ∀ u w : ℝ, oscDerivFun μ u (α * (w - c * u)) L = α * (c * w - u))
    (huniq : ∀ u b w : ℝ, oscFun μ u b L = w → b = α * (w - c * u)) :
    Nonempty ((G.toEquilateralMetricGraph L hL).kirchhoffEigenspace μ ≃ₗ[ℝ]
      LinearMap.ker (shiftedLin G.normLapMatrix (1 - c))) := by
  let toLin := (vertexScaledLin G L hL hdeg μ).codRestrict
    (LinearMap.ker (shiftedLin G.normLapMatrix (1 - c))) fun U ↦ by
      obtain ⟨f, hf⟩ :=
        (formDomain_equilateral_iff_endpoint_values G L hL U.val.val).mp U.val.property.1
      have hfv_eq := vertexVal_operatorDomain_eq_of_endpoint_values G L hL hdeg U.val hf
      simp only [vertexScaledLin, LinearMap.coe_mk, AddHom.coe_mk, hfv_eq]
      rw [LinearMap.mem_ker, normLapMatrix_ker_iff G hdeg, sub_sub_cancel]; intro v
      have hosc := (mem_kirchhoffEigenspace_equilateral_iff G L hL hμ0 U.val).mp U.property
      have hflux :=
        (kirchhoff_flux_iff_sum_edges G L hL U.val.val U.val.property.1).mp U.val.property v
      have hb_eq : ∀ e : G.edgeSet, edgeH2Deriv U.val.val e 0 =
          α * (f ((EquilGraph G L hL).tgt e) - c * f ((EquilGraph G L hL).src e)) := fun e ↦ by
        have hvl := congrArg (fun y ↦ TauCeti.Wkp.intervalVal
          ((EquilGraph G L hL).edgeLen_pos e) y ((EquilGraph G L hL).edgeLen e)) (hosc e)
        rw [edgeOsc_val_len] at hvl
        change edgeH2Val U.val.val e L =
          oscFun μ (edgeH2Val U.val.val e 0) (edgeH2Deriv U.val.val e 0) L at hvl
        rw [(hf e).1, (hf e).2] at hvl; exact huniq _ _ _ hvl.symm
      have hdL_eq : ∀ e : G.edgeSet, edgeH2Deriv U.val.val e L =
          α * (c * f ((EquilGraph G L hL).tgt e) - f ((EquilGraph G L hL).src e)) := fun e ↦ by
        have hdL := congrArg (fun y ↦ TauCeti.Wkp.intervalDeriv
          ((EquilGraph G L hL).edgeLen_pos e) y ((EquilGraph G L hL).edgeLen e)) (hosc e)
        rw [edgeOsc_deriv_len] at hdL
        change edgeH2Deriv U.val.val e L = oscDerivFun μ (edgeH2Val U.val.val e 0)
          (edgeH2Deriv U.val.val e 0) L at hdL
        rw [hdL, (hf e).1, hb_eq e, hderL]
      simp_rw [hb_eq, hdL_eq, slope_flux_identity] at hflux
      exact (mul_eq_zero.mp hflux).resolve_left hα
  refine ⟨LinearEquiv.ofBijective toLin ⟨fun U₁ U₂ hU ↦ ?_, fun g ↦ ?_⟩⟩
  · obtain ⟨f₁, hf₁⟩ :=
      (formDomain_equilateral_iff_endpoint_values G L hL U₁.val.val).mp U₁.val.property.1
    obtain ⟨f₂, hf₂⟩ :=
      (formDomain_equilateral_iff_endpoint_values G L hL U₂.val.val).mp U₂.val.property.1
    have hfv₁ := vertexVal_operatorDomain_eq_of_endpoint_values G L hL hdeg U₁.val hf₁
    have hfv₂ := vertexVal_operatorDomain_eq_of_endpoint_values G L hL hdeg U₂.val hf₂
    have hf_eq : f₁ = f₂ := funext fun v ↦ by
      have hv := congrFun (congrArg Subtype.val hU) v
      simp only [toLin, LinearMap.codRestrict_apply, vertexScaledLin, LinearMap.coe_mk,
        AddHom.coe_mk, hfv₁, hfv₂] at hv
      exact mul_left_cancel₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hdeg v))).ne' hv
    have hosc₁ := (mem_kirchhoffEigenspace_equilateral_iff G L hL hμ0 U₁.val).mp U₁.property
    have hosc₂ := (mem_kirchhoffEigenspace_equilateral_iff G L hL hμ0 U₂.val).mp U₂.property
    have h12 : U₁.val.val = U₂.val.val := PiLp.ext fun e ↦ by
      have hb_eq : edgeH2Deriv U₁.val.val e 0 = edgeH2Deriv U₂.val.val e 0 := by
        have hvl₁ := congrArg (fun y ↦ TauCeti.Wkp.intervalVal
          ((EquilGraph G L hL).edgeLen_pos e) y ((EquilGraph G L hL).edgeLen e)) (hosc₁ e)
        have hvl₂ := congrArg (fun y ↦ TauCeti.Wkp.intervalVal
          ((EquilGraph G L hL).edgeLen_pos e) y ((EquilGraph G L hL).edgeLen e)) (hosc₂ e)
        rw [edgeOsc_val_len] at hvl₁ hvl₂
        change edgeH2Val U₁.val.val e L =
          oscFun μ (edgeH2Val U₁.val.val e 0) (edgeH2Deriv U₁.val.val e 0) L at hvl₁
        change edgeH2Val U₂.val.val e L =
          oscFun μ (edgeH2Val U₂.val.val e 0) (edgeH2Deriv U₂.val.val e 0) L at hvl₂
        rw [(hf₁ e).1, (hf₁ e).2, hf_eq] at hvl₁; rw [(hf₂ e).1, (hf₂ e).2] at hvl₂
        rw [huniq _ _ _ hvl₁.symm, huniq _ _ _ hvl₂.symm]
      rw [hosc₁ e, hosc₂ e, (hf₁ e).1, (hf₂ e).1, hf_eq, hb_eq]
    exact Subtype.ext (Subtype.ext h12)
  · have hg : shiftedLin G.normLapMatrix (1 - c)
        (fun v ↦ Real.sqrt (G.degree v) * (g.val v / Real.sqrt (G.degree v))) = 0 := by
      have hfn :
          (fun v ↦ Real.sqrt (G.degree v) * (g.val v / Real.sqrt (G.degree v))) = g.val :=
        funext fun v ↦ mul_div_cancel₀ _ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hdeg v))).ne'
      rw [hfn]; exact LinearMap.mem_ker.mp g.property
    let f₀ : V → ℝ := fun v ↦ g.val v / Real.sqrt (G.degree v)
    let U₀ : (EquilGraph G L hL).OperatorDomain ∅ 0 :=
      ⟨slopeLiftH2 G L hL hμ0 α c f₀,
        slopeLiftH2_mem_operatorDomain G L hL hdeg hμ0 hvalL hderL f₀ hg⟩
    have hU₀ : U₀ ∈ (EquilGraph G L hL).kirchhoffEigenspace μ := by
      rw [mem_kirchhoffEigenspace_equilateral_iff G L hL hμ0]; intro e
      have hv0 : edgeH2Val U₀.val e 0 = f₀ ((EquilGraph G L hL).src e) := by
        simpa [U₀, edgeH2Val_def, slopeLiftH2] using
          edgeOsc_val_zero ((EquilGraph G L hL).edgeLen_pos e) hμ0 _ _
      have hd0 : edgeH2Deriv U₀.val e 0 =
          α * (f₀ ((EquilGraph G L hL).tgt e) - c * f₀ ((EquilGraph G L hL).src e)) := by
        simpa [U₀, edgeH2Deriv_def, slopeLiftH2] using
          edgeOsc_deriv_zero ((EquilGraph G L hL).edgeLen_pos e) hμ0 _ _
      rw [hv0, hd0]; rfl
    refine ⟨⟨U₀, hU₀⟩, Subtype.ext <| funext fun v ↦ ?_⟩
    have hfv₀ := vertexVal_operatorDomain_eq_of_endpoint_values G L hL hdeg U₀
      (slopeLiftH2_endpoints G L hL hμ0 hvalL f₀) v
    simp only [toLin, LinearMap.codRestrict_apply, vertexScaledLin, LinearMap.coe_mk,
      AddHom.coe_mk, hfv₀, f₀]
    exact mul_div_cancel₀ _ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hdeg v))).ne'

/-- **Non-Dirichlet Kirchhoff eigenspace isomorphism**: for `μ ≥ 0` with `sin(L √μ) ≠ 0`,
the strong Kirchhoff eigenspace of `G.toEquilateralMetricGraph L hL` is linearly isomorphic to
`ker(Δ_G - (1 - cos(L √μ)) I)`. -/
def kirchhoffEigenspaceEquilateralEquivKerOfSinNeZero
    (hdeg : ∀ v : V, 0 < G.degree v) {μ : ℝ} (hμ : 0 ≤ μ)
    (hsin : Real.sin (L * Real.sqrt μ) ≠ 0) :
    (G.toEquilateralMetricGraph L hL).kirchhoffEigenspace μ ≃ₗ[ℝ]
      LinearMap.ker (G.normLapMatrix.toLin' - (1 - Real.cos (L * Real.sqrt μ)) • LinearMap.id) := by
  have hμ_pos : 0 < μ := lt_of_le_of_ne hμ fun h0 ↦ by simp [← h0] at hsin
  let w := Real.sqrt μ
  have hw : 0 < w := Real.sqrt_pos.mpr hμ_pos
  have hsin' : Real.sin (w * L) ≠ 0 := by dsimp [w]; rwa [mul_comm]
  let s := Real.sin (w * L)
  let c := Real.cos (w * L)
  have hcs : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq (w * L)
  have hcos_comm : Real.cos (L * Real.sqrt μ) = c := by dsimp [c, w]; rw [mul_comm]
  rw [hcos_comm]
  refine Classical.choice (nonempty_kirchhoffEigenspaceEquivKerOfSlope G L hL hdeg hμ
    (div_ne_zero hw.ne' hsin') (fun u y ↦ ?_) (fun u y ↦ ?_) (fun u b y hby ↦ ?_))
  · unfold oscFun; rw [ite_eq_left_iff.mpr fun h ↦ absurd hμ_pos h]
    change u * c + ((w / s) * (y - c * u) / w) * s = y
    field_simp [hw.ne', hsin']; rw [mul_div_cancel_left₀ _ hsin']; ring
  · unfold oscDerivFun; rw [ite_eq_left_iff.mpr fun h ↦ absurd hμ_pos h]
    calc -u * w * s + ((w / s) * (y - c * u)) * c
        = (w / s) * (c * y - u * (c ^ 2 + s ^ 2)) := by field_simp [hsin']; ring
      _ = (w / s) * (c * y - u) := by rw [hcs, mul_one]
  · unfold oscFun at hby; rw [ite_eq_left_iff.mpr fun h ↦ absurd hμ_pos h] at hby
    have h2 : b / w = (y - c * u) / s := eq_div_of_mul_eq hsin' (by linarith)
    rw [div_eq_iff hw.ne'] at h2
    linarith [show ((y - c * u) / s) * w = (w / s) * (y - c * u) by ring]

/-- **Zero-mode Kirchhoff eigenspace isomorphism**: the strong Kirchhoff eigenspace at `μ = 0` of
`G.toEquilateralMetricGraph L hL` is linearly isomorphic to `ker(Δ_G)`. -/
def kirchhoffEigenspaceEquilateralZeroEquivKer
    (hdeg : ∀ v : V, 0 < G.degree v) :
    (G.toEquilateralMetricGraph L hL).kirchhoffEigenspace 0 ≃ₗ[ℝ]
      LinearMap.ker G.normLapMatrix.toLin' := by
  have heq := Classical.choice (nonempty_kirchhoffEigenspaceEquivKerOfSlope G L hL hdeg
    (μ := 0) (α := 1 / L) (c := 1) le_rfl (one_div_ne_zero hL.ne')
    (fun u y ↦ by
      unfold oscFun; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl 0)]
      field_simp [hL.ne']; ring)
    (fun u y ↦ by
      unfold oscDerivFun; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl 0)]; ring)
    (fun u b y hby ↦ by
      unfold oscFun at hby; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl 0)] at hby
      have hbl : b * L = y - u := by linarith
      rw [eq_div_of_mul_eq hL.ne' hbl, one_div_mul_eq_div]; ring))
  have h0 : shiftedLin G.normLapMatrix (1 - (1 : ℝ)) = G.normLapMatrix.toLin' := by
    ext x; simp [shiftedLin]
  rwa [h0] at heq

private lemma dirichletLiftH2_endpoints_and_mem [Fintype G.edgeSet]
    (hdeg : ∀ v : V, 0 < G.degree v) {μ ε : ℝ} (hμ : 0 < μ)
    (hsin : Real.sin (L * Real.sqrt μ) = 0)
    (hcos : Real.cos (L * Real.sqrt μ) = ε) (hε : ε = 1 ∨ ε = -1)
    (f : V → ℝ) (c : G.edgeSet → ℝ)
    (hf : shiftedLin G.normLapMatrix (1 - ε) (fun v ↦ Real.sqrt (G.degree v) * f v) = 0)
    (hc : (orientedIncidenceMatrix G L hL ε).mulVecLin c = 0) :
    (∀ e : G.edgeSet,
      edgeH2Val (dirichletLiftH2 G L hL hμ.le f c) e 0 = f ((EquilGraph G L hL).src e) ∧
      edgeH2Val (dirichletLiftH2 G L hL hμ.le f c) e L = f ((EquilGraph G L hL).tgt e)) ∧
    dirichletLiftH2 G L hL hμ.le f c ∈ (EquilGraph G L hL).operatorDomainSubmodule ∅ 0 := by
  have hsin' : Real.sin (Real.sqrt μ * L) = 0 := by rwa [mul_comm]
  have hcos' : Real.cos (Real.sqrt μ * L) = ε := by rwa [mul_comm]
  have hedge_eq : ∀ e : G.edgeSet,
      ε * f ((EquilGraph G L hL).src e) = f ((EquilGraph G L hL).tgt e) := by
    intro e
    have hfv := (normLapMatrix_ker_iff G hdeg (1 - ε) f).mp hf
    rcases hε with rfl | rfl
    · simp only [sub_self, sub_zero] at hfv
      have hdot : ∑ v : V, f v * ((G.degree v : ℝ) * f v - ∑ w ∈ G.neighborFinset v, f w) = 0 :=
        Finset.sum_eq_zero fun v _ ↦ by
          have hv : (G.degree v : ℝ) * f v - ∑ w ∈ G.neighborFinset v, f w = 0 := by
            linarith [hfv v]
          rw [hv, mul_zero]
      have hquad := (sum_edge_sq_sub_eq_vertex_quad G L hL f).trans hdot
      have hall0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hquad
      have h0 := sq_eq_zero_iff.mp (hall0 e (Finset.mem_univ e)); simp only [one_mul]; linarith
    · simp only [sub_neg_eq_add, one_add_one_eq_two] at hfv
      have hdot : ∑ v : V, f v * ((G.degree v : ℝ) * f v + ∑ w ∈ G.neighborFinset v, f w) = 0 :=
        Finset.sum_eq_zero fun v _ ↦ by
          have hv : (G.degree v : ℝ) * f v + ∑ w ∈ G.neighborFinset v, f w = 0 := by
            linarith [hfv v]
          rw [hv, mul_zero]
      have hquad := (sum_edge_sq_add_eq_vertex_quad G L hL f).trans hdot
      have hall0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hquad
      have h0 := sq_eq_zero_iff.mp (hall0 e (Finset.mem_univ e)); simp only [neg_one_mul]; linarith
  have hform : ∀ e : G.edgeSet,
      edgeH2Val (dirichletLiftH2 G L hL hμ.le f c) e 0 = f ((EquilGraph G L hL).src e) ∧
      edgeH2Val (dirichletLiftH2 G L hL hμ.le f c) e L = f ((EquilGraph G L hL).tgt e) :=
    fun e ↦ ⟨by
      simpa [edgeH2Val_def, dirichletLiftH2] using
        edgeOsc_val_zero ((EquilGraph G L hL).edgeLen_pos e) hμ.le _ _, by
      have hvl := edgeOsc_val_len ((EquilGraph G L hL).edgeLen_pos e) hμ.le
        (f ((EquilGraph G L hL).src e)) (c e)
      change TauCeti.Wkp.intervalVal _ _ L = oscFun μ _ _ L at hvl
      unfold oscFun at hvl
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hμ h, hcos', hsin', mul_zero, add_zero, mul_comm,
        hedge_eq e] at hvl
      simpa [edgeH2Val_def, dirichletLiftH2] using hvl⟩
  refine ⟨hform, ?_⟩
  have hform_mem : (EquilGraph G L hL).graphH2ToH1 (dirichletLiftH2 G L hL hμ.le f c) ∈
      (EquilGraph G L hL).formDomainSubmodule ∅ :=
    (formDomain_equilateral_iff_endpoint_values G L hL _).mpr ⟨f, hform⟩
  rw [kirchhoff_flux_iff_sum_edges G L hL _ hform_mem]; intro v
  have hcv := funext_iff.mp hc v
  rw [Matrix.mulVecLin_apply, orientedIncidenceMatrix_mulVec_apply, Pi.zero_apply] at hcv
  have h1 : (∑ e ∈ Finset.univ.filter (fun e : G.edgeSet ↦ (EquilGraph G L hL).src e = v),
      edgeH2Deriv (dirichletLiftH2 G L hL hμ.le f c) e 0) =
      ∑ e ∈ Finset.univ.filter (fun e : G.edgeSet ↦ (EquilGraph G L hL).src e = v), c e :=
    Finset.sum_congr rfl fun e _ ↦ by
      simpa [edgeH2Deriv_def, dirichletLiftH2] using
        edgeOsc_deriv_zero ((EquilGraph G L hL).edgeLen_pos e) hμ.le _ _
  have h2 : (∑ e ∈ Finset.univ.filter (fun e : G.edgeSet ↦ (EquilGraph G L hL).tgt e = v),
      edgeH2Deriv (dirichletLiftH2 G L hL hμ.le f c) e L) =
      ε * ∑ e ∈ Finset.univ.filter (fun e : G.edgeSet ↦ (EquilGraph G L hL).tgt e = v), c e := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ ↦ ?_
    have hdl := edgeOsc_deriv_len ((EquilGraph G L hL).edgeLen_pos e) hμ.le
      (f ((EquilGraph G L hL).src e)) (c e)
    change TauCeti.Wkp.intervalDeriv _ _ L = oscDerivFun μ _ _ L at hdl
    unfold oscDerivFun at hdl
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hμ h, hsin', hcos', mul_zero, zero_add] at hdl
    simpa [edgeH2Deriv_def, dirichletLiftH2, mul_comm] using hdl
  rw [h1, h2]; exact hcv

private def dirichletToLin1 [Fintype G.edgeSet]
    (hdeg : ∀ v : V, 0 < G.degree v) {μ ε : ℝ} (hμ : 0 < μ)
    (hsin : Real.sin (L * Real.sqrt μ) = 0)
    (hcos : Real.cos (L * Real.sqrt μ) = ε) (hε : ε = 1 ∨ ε = -1) :
    (G.toEquilateralMetricGraph L hL).kirchhoffEigenspace μ →ₗ[ℝ]
      LinearMap.ker (shiftedLin G.normLapMatrix (1 - ε)) :=
  (vertexScaledLin G L hL hdeg μ).codRestrict
    (LinearMap.ker (shiftedLin G.normLapMatrix (1 - ε))) fun U ↦ by
      have hsin' : Real.sin (Real.sqrt μ * L) = 0 := by rwa [mul_comm]
      have hcos' : Real.cos (Real.sqrt μ * L) = ε := by rwa [mul_comm]
      obtain ⟨f, hf⟩ :=
        (formDomain_equilateral_iff_endpoint_values G L hL U.val.val).mp U.val.property.1
      have hfv_eq := vertexVal_operatorDomain_eq_of_endpoint_values G L hL hdeg U.val hf
      simp only [vertexScaledLin, LinearMap.coe_mk, AddHom.coe_mk, hfv_eq]
      rw [LinearMap.mem_ker]
      refine normLapMatrix_ker_of_incidence_scale G L hL hdeg hε f fun e ↦ ?_
      have hosc := (mem_kirchhoffEigenspace_equilateral_iff G L hL hμ.le U.val).mp U.property e
      have hvl := congrArg (fun y ↦ TauCeti.Wkp.intervalVal
        ((EquilGraph G L hL).edgeLen_pos e) y ((EquilGraph G L hL).edgeLen e)) hosc
      rw [edgeOsc_val_len] at hvl
      change edgeH2Val U.val.val e L =
        oscFun μ (edgeH2Val U.val.val e 0) (edgeH2Deriv U.val.val e 0) L at hvl
      rw [(hf e).1, (hf e).2] at hvl; unfold oscFun at hvl
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hμ h, hcos', hsin', mul_zero, add_zero] at hvl
      linarith [mul_comm (f ((EquilGraph G L hL).src e)) ε]

private def dirichletToLin2 [Fintype G.edgeSet]
    {μ ε : ℝ} (hμ : 0 < μ)
    (hsin : Real.sin (L * Real.sqrt μ) = 0)
    (hcos : Real.cos (L * Real.sqrt μ) = ε) :
    (G.toEquilateralMetricGraph L hL).kirchhoffEigenspace μ →ₗ[ℝ]
      LinearMap.ker (orientedIncidenceMatrix G L hL ε).mulVecLin :=
  (edgeStartDerivLin G L hL μ).codRestrict
    (LinearMap.ker (orientedIncidenceMatrix G L hL ε).mulVecLin) fun U ↦ by
      have hsin' : Real.sin (Real.sqrt μ * L) = 0 := by rwa [mul_comm]
      have hcos' : Real.cos (Real.sqrt μ * L) = ε := by rwa [mul_comm]
      rw [LinearMap.mem_ker]; ext v
      rw [Matrix.mulVecLin_apply, orientedIncidenceMatrix_mulVec_apply, Pi.zero_apply]
      have hflux :=
        (kirchhoff_flux_iff_sum_edges G L hL U.val.val U.val.property.1).mp U.val.property v
      have hdL_eq : ∀ e : G.edgeSet, edgeH2Deriv U.val.val e L = ε * edgeH2Deriv U.val.val e 0 :=
        fun e ↦ by
          have hosc :=
            (mem_kirchhoffEigenspace_equilateral_iff G L hL hμ.le U.val).mp U.property e
          have hdL := congrArg (fun y ↦ TauCeti.Wkp.intervalDeriv
            ((EquilGraph G L hL).edgeLen_pos e) y ((EquilGraph G L hL).edgeLen e)) hosc
          rw [edgeOsc_deriv_len] at hdL
          change edgeH2Deriv U.val.val e L = oscDerivFun μ (edgeH2Val U.val.val e 0)
            (edgeH2Deriv U.val.val e 0) L at hdL
          unfold oscDerivFun at hdL
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hμ h, hsin', hcos', mul_zero, zero_add] at hdL
          linarith [mul_comm (edgeH2Deriv U.val.val e 0) ε]
      simp_rw [hdL_eq, ← Finset.mul_sum] at hflux; exact hflux

private lemma nonempty_kirchhoffEigenspaceEquivProdOfSinEqZero [Fintype G.edgeSet]
    (hdeg : ∀ v : V, 0 < G.degree v) {μ ε : ℝ} (hμ : 0 < μ)
    (hsin : Real.sin (L * Real.sqrt μ) = 0)
    (hcos : Real.cos (L * Real.sqrt μ) = ε) (hε : ε = 1 ∨ ε = -1) :
    Nonempty ((G.toEquilateralMetricGraph L hL).kirchhoffEigenspace μ ≃ₗ[ℝ]
      LinearMap.ker (shiftedLin G.normLapMatrix (1 - ε)) ×
        LinearMap.ker (orientedIncidenceMatrix G L hL ε).mulVecLin) := by
  let toLin1 := dirichletToLin1 G L hL hdeg hμ hsin hcos hε
  let toLin2 := dirichletToLin2 G L hL hμ hsin hcos
  refine ⟨LinearEquiv.ofBijective (toLin1.prod toLin2) ⟨fun U₁ U₂ hU ↦ ?_, fun p ↦ ?_⟩⟩
  · obtain ⟨f₁, hf₁⟩ :=
      (formDomain_equilateral_iff_endpoint_values G L hL U₁.val.val).mp U₁.val.property.1
    obtain ⟨f₂, hf₂⟩ :=
      (formDomain_equilateral_iff_endpoint_values G L hL U₂.val.val).mp U₂.val.property.1
    have hfv₁ := vertexVal_operatorDomain_eq_of_endpoint_values G L hL hdeg U₁.val hf₁
    have hfv₂ := vertexVal_operatorDomain_eq_of_endpoint_values G L hL hdeg U₂.val hf₂
    have hf_eq : f₁ = f₂ := funext fun v ↦ by
      have hv := congrFun (congrArg (fun q ↦ q.1.val) hU) v
      simp only [LinearMap.prod_apply, Function.prod_apply, toLin1, dirichletToLin1,
        LinearMap.codRestrict_apply, vertexScaledLin, LinearMap.coe_mk, AddHom.coe_mk,
        hfv₁, hfv₂] at hv
      exact mul_left_cancel₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hdeg v))).ne' hv
    have hd_eq : ∀ e : G.edgeSet, edgeH2Deriv U₁.val.val e 0 = edgeH2Deriv U₂.val.val e 0 :=
      fun e ↦ congrFun (congrArg (fun q ↦ q.2.val) hU) e
    have hosc₁ := (mem_kirchhoffEigenspace_equilateral_iff G L hL hμ.le U₁.val).mp U₁.property
    have hosc₂ := (mem_kirchhoffEigenspace_equilateral_iff G L hL hμ.le U₂.val).mp U₂.property
    have h12 : U₁.val.val = U₂.val.val := PiLp.ext fun e ↦ by
      rw [hosc₁ e, hosc₂ e, (hf₁ e).1, (hf₂ e).1, hf_eq, hd_eq e]
    exact Subtype.ext (Subtype.ext h12)
  · have hg : shiftedLin G.normLapMatrix (1 - ε)
        (fun v ↦ Real.sqrt (G.degree v) * (p.1.val v / Real.sqrt (G.degree v))) = 0 := by
      have hfn :
          (fun v ↦ Real.sqrt (G.degree v) * (p.1.val v / Real.sqrt (G.degree v))) = p.1.val :=
        funext fun v ↦ mul_div_cancel₀ _ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hdeg v))).ne'
      rw [hfn]; exact LinearMap.mem_ker.mp p.1.property
    let f₀ : V → ℝ := fun v ↦ p.1.val v / Real.sqrt (G.degree v)
    have hlift :=
      dirichletLiftH2_endpoints_and_mem G L hL hdeg hμ hsin hcos hε f₀ p.2.val hg p.2.property
    let U₀ : (EquilGraph G L hL).OperatorDomain ∅ 0 :=
      ⟨dirichletLiftH2 G L hL hμ.le f₀ p.2.val, hlift.2⟩
    have hU₀ : U₀ ∈ (EquilGraph G L hL).kirchhoffEigenspace μ := by
      rw [mem_kirchhoffEigenspace_equilateral_iff G L hL hμ.le]; intro e
      have hv0 : edgeH2Val U₀.val e 0 = f₀ ((EquilGraph G L hL).src e) := by
        simpa [U₀, edgeH2Val_def, dirichletLiftH2] using
          edgeOsc_val_zero ((EquilGraph G L hL).edgeLen_pos e) hμ.le _ _
      have hd0 : edgeH2Deriv U₀.val e 0 = p.2.val e := by
        simpa [U₀, edgeH2Deriv_def, dirichletLiftH2] using
          edgeOsc_deriv_zero ((EquilGraph G L hL).edgeLen_pos e) hμ.le _ _
      rw [hv0, hd0]; rfl
    refine ⟨⟨U₀, hU₀⟩, Prod.ext
      (Subtype.ext <| funext fun v ↦ ?_) (Subtype.ext <| funext fun e ↦ ?_)⟩
    · have hfv₀ := vertexVal_operatorDomain_eq_of_endpoint_values G L hL hdeg U₀ hlift.1 v
      simp only [LinearMap.prod_apply, Function.prod_apply, toLin1, dirichletToLin1,
        LinearMap.codRestrict_apply, vertexScaledLin, LinearMap.coe_mk, AddHom.coe_mk,
        hfv₀, f₀]
      exact mul_div_cancel₀ _ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hdeg v))).ne'
    · simpa [U₀, LinearMap.prod_apply, Function.prod_apply, toLin2, dirichletToLin2,
        LinearMap.codRestrict_apply, edgeStartDerivLin, edgeH2Deriv_def, dirichletLiftH2] using
        edgeOsc_deriv_zero ((EquilGraph G L hL).edgeLen_pos e) hμ.le _ _

/-- **Even Dirichlet-branch Kirchhoff eigenspace dimension**: for `μ > 0` with `sin(L √μ) = 0` and
`cos(L √μ) = 1`, `dim E_μ(Γ_L(G)) + |V| = |E| + 2 dim ker(Δ_G)`. -/
theorem finrank_kirchhoffEigenspace_toEquilateralMetricGraph_of_cos_eq_one
    (hdeg : ∀ v : V, 0 < G.degree v) {μ : ℝ} (hμ : 0 < μ)
    (hsin : Real.sin (L * Real.sqrt μ) = 0) (hcos : Real.cos (L * Real.sqrt μ) = 1) :
    Module.finrank ℝ ((G.toEquilateralMetricGraph L hL).kirchhoffEigenspace μ) + Fintype.card V =
      #G.edgeFinset + 2 * Module.finrank ℝ (LinearMap.ker G.normLapMatrix.toLin') := by
  classical
  obtain ⟨heq⟩ := nonempty_kirchhoffEigenspaceEquivProdOfSinEqZero G L hL hdeg hμ hsin hcos
    (Or.inl rfl)
  rw [heq.finrank_eq, Module.finrank_prod]
  have hB := finrank_ker_orientedIncidenceMatrix G L hL hdeg (Or.inl rfl)
  have h0 : LinearMap.ker (shiftedLin G.normLapMatrix (1 - (1 : ℝ))) =
      LinearMap.ker G.normLapMatrix.toLin' := by ext x; simp [shiftedLin]
  rw [h0] at hB ⊢; omega

/-- **Odd Dirichlet-branch Kirchhoff eigenspace dimension**: for `μ > 0` with `sin(L √μ) = 0` and
`cos(L √μ) = -1`, `dim E_μ(Γ_L(G)) + |V| = |E| + 2 dim ker(Q̃(G))`. -/
theorem finrank_kirchhoffEigenspace_toEquilateralMetricGraph_of_cos_eq_neg_one
    (hdeg : ∀ v : V, 0 < G.degree v) {μ : ℝ} (hμ : 0 < μ)
    (hsin : Real.sin (L * Real.sqrt μ) = 0) (hcos : Real.cos (L * Real.sqrt μ) = -1) :
    Module.finrank ℝ ((G.toEquilateralMetricGraph L hL).kirchhoffEigenspace μ) + Fintype.card V =
      #G.edgeFinset + 2 * Module.finrank ℝ (LinearMap.ker G.normSignlessLapMatrix.toLin') := by
  classical
  obtain ⟨heq⟩ := nonempty_kirchhoffEigenspaceEquivProdOfSinEqZero G L hL hdeg hμ hsin hcos
    (Or.inr rfl)
  rw [heq.finrank_eq, Module.finrank_prod]
  have hB := finrank_ker_orientedIncidenceMatrix G L hL hdeg (Or.inr rfl)
  have hkerQ : LinearMap.ker (shiftedLin G.normLapMatrix (1 - (-1 : ℝ))) =
      LinearMap.ker G.normSignlessLapMatrix.toLin' := by
    ext x
    rw [G.normSignlessLapMatrix_eq_two_smul_one_sub_normLapMatrix hdeg, LinearMap.mem_ker,
      LinearMap.mem_ker, shiftedLin, map_sub Matrix.toLin', map_smul Matrix.toLin',
      Matrix.toLin'_apply' 1, Matrix.mulVecLin_one, LinearMap.sub_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero, sub_eq_zero, eq_comm]
    norm_num
  rw [hkerQ] at hB ⊢; omega

end EquilateralTheorems

end MetricGraph

namespace SimpleGraph

section EquilateralIsospectrality

private lemma finrank_ker_sub_scalar_eq_roots_count {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsHermitian) (c : ℝ) :
    Module.finrank ℝ (LinearMap.ker (A.toLin' - c • LinearMap.id)) =
      Multiset.count c A.charpoly.roots := by
  let eV : EuclideanSpace ℝ V ≃ₗ[ℝ] (V → ℝ) := (WithLp.linearEquiv 2 ℝ (V → ℝ))
  let bU := hA.eigenvectorBasis.toBasis.map eV
  let T : (V → ℝ) →ₗ[ℝ] (V → ℝ) := A.toLin' - c • LinearMap.id
  have hb_eq : ∀ i : V, bU i = ⇑(hA.eigenvectorBasis i) := fun _ ↦ rfl
  have hT_diag : ∀ i : V, T (bU i) = (hA.eigenvalues i - c) • bU i := fun i ↦ by
    dsimp only [T]
    rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, Matrix.toLin'_apply',
      Matrix.mulVecLin_apply, hb_eq, hA.mulVec_eigenvectorBasis, sub_smul]
  let φ : (V → ℝ) ≃ₗ[ℝ] (V → ℝ) := bU.repr.trans (Finsupp.linearEquivFunOnFinite ℝ ℝ V)
  have hconj : ∀ x : V → ℝ, φ (T x) = fun i ↦ (hA.eigenvalues i - c) * φ x i := by
    intro x
    conv_lhs => rw [(bU.sum_repr x).symm]
    rw [map_sum]; ext i
    simp only [φ, LinearEquiv.trans_apply, map_sum, map_smul, hT_diag, smul_smul,
      Finsupp.linearEquivFunOnFinite_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Module.Basis.repr_self, Finsupp.single_apply]
    rw [Finset.sum_eq_single i]
    · simp [mul_comm]
    · intro j _ hji; simp [hji.symm]
    · intro hm; exact absurd (Finset.mem_univ i) hm
  let S_diag : Submodule ℝ (V → ℝ) :=
    { carrier := {y | ∀ i : V, hA.eigenvalues i ≠ c → y i = 0}
      add_mem' := fun hy₁ hy₂ i hi ↦ by simp [hy₁ i hi, hy₂ i hi]
      zero_mem' := fun _ _ ↦ rfl
      smul_mem' := fun _ _ hy i hi ↦ by simp [hy i hi] }
  have hker_iso : LinearMap.ker T ≃ₗ[ℝ] S_diag :=
    { toFun := fun x ↦ ⟨φ x.val, fun i hi ↦ by
        have h0 := congrFun (hconj x.val) i
        rw [LinearMap.mem_ker.mp x.property, map_zero, Pi.zero_apply] at h0
        exact (mul_eq_zero.mp h0.symm).resolve_left (sub_ne_zero.mpr hi)⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add φ _ _)
      map_smul' := fun r _ ↦ Subtype.ext (map_smul φ r _)
      invFun := fun y ↦ ⟨φ.symm y.val, by
        rw [LinearMap.mem_ker]; apply φ.injective
        rw [map_zero, hconj, φ.apply_symm_apply]; ext i
        by_cases hi : hA.eigenvalues i = c <;> simp [hi, y.property i]⟩
      left_inv := fun x ↦ Subtype.ext (φ.symm_apply_apply x.val)
      right_inv := fun y ↦ Subtype.ext (φ.apply_symm_apply y.val) }
  let subtypeEquiv : S_diag ≃ₗ[ℝ] ({i : V // hA.eigenvalues i = c} → ℝ) :=
    { toFun := fun y i ↦ y.val i.val
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun z ↦ ⟨fun i ↦ if hi : hA.eigenvalues i = c then z ⟨i, hi⟩ else 0,
        fun i hne ↦ dite_eq_right_iff.mpr fun h ↦ absurd h hne⟩
      left_inv := fun y ↦ Subtype.ext <| funext fun i ↦ by
        by_cases hi : hA.eigenvalues i = c <;> simp [hi, y.property i]
      right_inv := fun z ↦ funext fun i ↦ by simp [i.property] }
  rw [hker_iso.finrank_eq, subtypeEquiv.finrank_eq, Module.finrank_pi, Fintype.card_subtype,
    hA.roots_charpoly_eq_eigenvalues, Finset.card_filter, Multiset.count_map]
  simp only [RCLike.ofReal_real_eq_id, Function.id_comp, Finset.sum_boole, Nat.cast_id, eq_comm]
  rfl

private lemma finrank_ker_sub_scalar_eq_of_charpoly_eq {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] {A₁ : Matrix V₁ V₁ ℝ} {A₂ : Matrix V₂ V₂ ℝ}
    (hA₁ : A₁.IsHermitian) (hA₂ : A₂.IsHermitian) (hchar : A₁.charpoly = A₂.charpoly) (c : ℝ) :
    Module.finrank ℝ (LinearMap.ker (A₁.toLin' - c • LinearMap.id)) =
      Module.finrank ℝ (LinearMap.ker (A₂.toLin' - c • LinearMap.id)) := by
  rw [finrank_ker_sub_scalar_eq_roots_count hA₁, finrank_ker_sub_scalar_eq_roots_count hA₂, hchar]

private lemma charpoly_two_smul_one_sub {V : Type*} [Fintype V] [DecidableEq V] (A : Matrix V V ℝ) :
    ((2 : ℝ) • (1 : Matrix V V ℝ) - A).charpoly =
      (-1 : ℝ[X]) ^ Fintype.card V * A.charpoly.comp (Polynomial.C 2 - Polynomial.X) := by
  let ψ : ℝ[X] →+* ℝ[X] := Polynomial.eval₂RingHom Polynomial.C (Polynomial.C 2 - Polynomial.X)
  have hmat : ((2 : ℝ) • (1 : Matrix V V ℝ) - A).charmatrix = -(A.charmatrix.map ψ) := by
    ext i j; by_cases hij : i = j
    · subst hij; simp [ψ]; ring
    · simp [ψ, hij]
  rw [Matrix.charpoly, hmat, Matrix.det_neg, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
    ← Matrix.charpoly]; rfl

/-- **Kirchhoff isospectrality criterion for equilateral metric graphs**: if two nonempty finite
simple graphs without isolated vertices have equal normalized Laplacian characteristic polynomials
and equal edge counts, then for every `L > 0` their equilateral metric realizations have identical
ordered Kirchhoff spectra. -/
theorem schrodingerEigval_toEquilateralMetricGraph_eq {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Nonempty V₁] [Fintype V₂] [DecidableEq V₂] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (hdeg₁ : ∀ v : V₁, 0 < G₁.degree v) (hdeg₂ : ∀ v : V₂, 0 < G₂.degree v)
    (hchar : G₁.normLapMatrix.charpoly = G₂.normLapMatrix.charpoly)
    (hedges : #G₁.edgeFinset = #G₂.edgeFinset) (L : ℝ) (hL : 0 < L) :
    (G₁.toEquilateralMetricGraph L hL).schrodingerEigval ∅ 0 0 =
      (G₂.toEquilateralMetricGraph L hL).schrodingerEigval ∅ 0 0 := by
  classical
  have hcardV : Fintype.card V₁ = Fintype.card V₂ := by
    rw [← Matrix.charpoly_natDegree_eq_dim G₁.normLapMatrix,
      ← Matrix.charpoly_natDegree_eq_dim G₂.normLapMatrix, hchar]
  obtain ⟨v₀⟩ := ‹Nonempty V₁›
  have hnb₀ : (G₁.neighborFinset v₀).Nonempty :=
    Finset.card_pos.mp (G₁.card_neighborFinset_eq_degree v₀ ▸ hdeg₁ v₀)
  have hadj₀ : G₁.Adj v₀ hnb₀.choose := (G₁.mem_neighborFinset v₀ hnb₀.choose).mp hnb₀.choose_spec
  have hneE₁ : Nonempty G₁.edgeSet := ⟨⟨s(v₀, hnb₀.choose), G₁.mem_edgeSet.mpr hadj₀⟩⟩
  have hneE₂ : Nonempty G₂.edgeSet := by
    rw [← Fintype.card_pos_iff]
    have hpos1 : 0 < Fintype.card G₁.edgeSet := Fintype.card_pos
    have hc1 : Fintype.card G₁.edgeSet = #G₁.edgeFinset := (Set.toFinset_card G₁.edgeSet).symm
    have hc2 : Fintype.card G₂.edgeSet = #G₂.edgeFinset := (Set.toFinset_card G₂.edgeSet).symm
    omega
  have hker0_eq : Module.finrank ℝ (LinearMap.ker G₁.normLapMatrix.toLin') =
      Module.finrank ℝ (LinearMap.ker G₂.normLapMatrix.toLin') := by
    have h0 := finrank_ker_sub_scalar_eq_of_charpoly_eq G₁.isHermitian_normLapMatrix
      G₂.isHermitian_normLapMatrix hchar 0
    rwa [zero_smul, sub_zero, zero_smul, sub_zero] at h0
  rw [MetricGraph.schrodingerEigval_eq_iff_forall_finrank_kirchhoffEigenspace_eq]
  intro μ
  by_cases hμ_neg : μ < 0
  · rw [(G₁.toEquilateralMetricGraph L hL).kirchhoffEigenspace_eq_bot_of_neg hμ_neg,
      (G₂.toEquilateralMetricGraph L hL).kirchhoffEigenspace_eq_bot_of_neg hμ_neg,
      finrank_bot, finrank_bot]
  · push Not at hμ_neg
    rcases hμ_neg.eq_or_lt with rfl | hμ_pos
    · rw [(MetricGraph.kirchhoffEigenspaceEquilateralZeroEquivKer G₁ L hL
          hdeg₁).finrank_eq,
        (MetricGraph.kirchhoffEigenspaceEquilateralZeroEquivKer G₂ L hL
          hdeg₂).finrank_eq]
      exact hker0_eq
    · by_cases hsin : Real.sin (L * Real.sqrt μ) = 0
      · have hcs := Real.sin_sq_add_cos_sq (L * Real.sqrt μ)
        rw [hsin, sq, zero_mul, zero_add] at hcs
        rcases sq_eq_one_iff.mp hcs with hcos | hcos
        · have hf1 := MetricGraph.finrank_kirchhoffEigenspace_toEquilateralMetricGraph_of_cos_eq_one
            G₁ L hL hdeg₁ hμ_pos hsin hcos
          have hf2 := MetricGraph.finrank_kirchhoffEigenspace_toEquilateralMetricGraph_of_cos_eq_one
            G₂ L hL hdeg₂ hμ_pos hsin hcos
          omega
        · have hf1 :=
            MetricGraph.finrank_kirchhoffEigenspace_toEquilateralMetricGraph_of_cos_eq_neg_one
              G₁ L hL hdeg₁ hμ_pos hsin hcos
          have hf2 :=
            MetricGraph.finrank_kirchhoffEigenspace_toEquilateralMetricGraph_of_cos_eq_neg_one
              G₂ L hL hdeg₂ hμ_pos hsin hcos
          have hqchar : G₁.normSignlessLapMatrix.charpoly = G₂.normSignlessLapMatrix.charpoly := by
            rw [G₁.normSignlessLapMatrix_eq_two_smul_one_sub_normLapMatrix hdeg₁,
              G₂.normSignlessLapMatrix_eq_two_smul_one_sub_normLapMatrix hdeg₂,
              charpoly_two_smul_one_sub, charpoly_two_smul_one_sub, hcardV, hchar]
          have hkq0 : Module.finrank ℝ (LinearMap.ker G₁.normSignlessLapMatrix.toLin') =
              Module.finrank ℝ (LinearMap.ker G₂.normSignlessLapMatrix.toLin') := by
            have h0 := finrank_ker_sub_scalar_eq_of_charpoly_eq
              G₁.isHermitian_normSignlessLapMatrix G₂.isHermitian_normSignlessLapMatrix hqchar 0
            rwa [zero_smul, sub_zero, zero_smul, sub_zero] at h0
          omega
      · rw [(MetricGraph.kirchhoffEigenspaceEquilateralEquivKerOfSinNeZero
            G₁ L hL hdeg₁ hμ_pos.le hsin).finrank_eq,
          (MetricGraph.kirchhoffEigenspaceEquilateralEquivKerOfSinNeZero
            G₂ L hL hdeg₂ hμ_pos.le hsin).finrank_eq]
        exact finrank_ker_sub_scalar_eq_of_charpoly_eq G₁.isHermitian_normLapMatrix
          G₂.isHermitian_normLapMatrix hchar (1 - Real.cos (L * Real.sqrt μ))

/-- Concrete `[Nontrivial]` equilateral Kirchhoff spectrum benchmark on `K₃` with `L = 1`:
`dim E_{(2π)^2}(Γ_1(K_3)) = 2` whereas `dim E_{π^2}(Γ_1(K_3)) = 0`. -/
theorem exists_completeThree_equilateral_kirchhoff_witness :
    let K₃ := (⊤ : SimpleGraph (Fin 3)).toEquilateralMetricGraph 1 zero_lt_one
    Nontrivial K₃.Point ∧
    Module.finrank ℝ (K₃.kirchhoffEigenspace ((2 * Real.pi) ^ 2)) = 2 ∧
    Module.finrank ℝ (K₃.kirchhoffEigenspace (Real.pi ^ 2)) = 0 := by
  classical
  let G := (⊤ : SimpleGraph (Fin 3))
  have hneE : Nonempty G.edgeSet := ⟨⟨s(0, 1), by simp [G]⟩⟩
  have hdeg : ∀ v : Fin 3, 0 < G.degree v := fun v ↦ by
    have : G.degree v = 2 := by simp [G]
    omega
  have hedge : #G.edgeFinset = 3 := by decide
  have hkerL : Module.finrank ℝ (LinearMap.ker G.normLapMatrix.toLin') = 1 := by
    have hzero := (MetricGraph.kirchhoffEigenspaceEquilateralZeroEquivKer
      G 1 zero_lt_one hdeg).finrank_eq
    have hf0 :=
      (G.toEquilateralMetricGraph 1 zero_lt_one).finrank_kirchhoffEigenspace_zero_of_isConnected
        ((SimpleGraph.connected_top (V := Fin 3)).toEquilateralMetricGraph_isConnected 1
          zero_lt_one)
    linarith
  have hkerQ : Module.finrank ℝ (LinearMap.ker G.normSignlessLapMatrix.toLin') = 0 := by
    rw [Submodule.finrank_eq_zero, Submodule.eq_bot_iff]; intro x hx
    rw [LinearMap.mem_ker, Matrix.toLin'_apply', Matrix.mulVecLin_apply] at hx
    have hsum := (G.dotProduct_normSignlessLapMatrix_mulVec_eq_zero_iff x).mp
      (by rw [hx, dotProduct_zero])
    ext i
    have hd : ∀ v : Fin 3, (G.degree v : ℝ) = 2 := fun v ↦ by
      have : G.degree v = 2 := by simp [G]
      exact_mod_cast this
    have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hx01 : x 0 + x 1 = 0 := by
      have h01 := hsum 0 1 (by decide); simp only [hd] at h01
      have := congrArg (· * Real.sqrt 2) h01; field_simp [hs2] at this; linarith
    have hx02 : x 0 + x 2 = 0 := by
      have h02 := hsum 0 2 (by decide); simp only [hd] at h02
      have := congrArg (· * Real.sqrt 2) h02; field_simp [hs2] at this; linarith
    have hx12 : x 1 + x 2 = 0 := by
      have h12 := hsum 1 2 (by decide); simp only [hd] at h12
      have := congrArg (· * Real.sqrt 2) h12; field_simp [hs2] at this; linarith
    fin_cases i <;> dsimp <;> linarith
  have hsqrt1 : 1 * Real.sqrt ((2 * Real.pi) ^ 2) = 2 * Real.pi := by
    rw [one_mul, Real.sqrt_sq (by positivity)]
  have hsqrt2 : 1 * Real.sqrt (Real.pi ^ 2) = Real.pi := by
    rw [one_mul, Real.sqrt_sq Real.pi_pos.le]
  have hf1 := MetricGraph.finrank_kirchhoffEigenspace_toEquilateralMetricGraph_of_cos_eq_one
    (μ := (2 * Real.pi) ^ 2) G 1 zero_lt_one
    hdeg (by positivity) (by rw [hsqrt1, Real.sin_two_pi]) (by rw [hsqrt1, Real.cos_two_pi])
  have hf2 := MetricGraph.finrank_kirchhoffEigenspace_toEquilateralMetricGraph_of_cos_eq_neg_one
    (μ := Real.pi ^ 2) G 1 zero_lt_one
    hdeg (by positivity) (by rw [hsqrt2, Real.sin_pi]) (by rw [hsqrt2, Real.cos_pi])
  rw [Fintype.card_fin, hedge, hkerL] at hf1; rw [Fintype.card_fin, hedge, hkerQ] at hf2
  dsimp only [G] at hf1 hf2; simp only [mul_one, mul_zero, add_zero] at hf1 hf2
  exact ⟨inferInstance, by omega, by omega⟩

end EquilateralIsospectrality

end SimpleGraph

end
