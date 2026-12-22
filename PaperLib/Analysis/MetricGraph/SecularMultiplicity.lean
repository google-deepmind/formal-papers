module

public import PaperLib.Analysis.MetricGraph.KirchhoffEigenspace
public import PaperLib.Analysis.MetricGraph.KirchhoffSpectrum
public import PaperLib.Analysis.MetricGraph.SecularDeterminant
public import PaperLib.Analysis.MetricGraph.SecularRealOrder
public import Mathlib.Analysis.Analytic.Order

import PaperLib.Analysis.Sobolev.OneDimensionalHigher
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Rank
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Secular Determinant Nonzero-Mode Multiplicity and Kirchhoff Spectrum

Equates the analytic vanishing order of `MetricGraph.secularDet` at every nonzero real wavenumber
`k₀ ≠ 0` to the geometric multiplicity of `k₀ ^ 2` in `MetricGraph.kirchhoffEigenspace` and the
level-set cardinality in the variational Kirchhoff eigenfrequency sequence
`MetricGraph.kirchhoffEigenfreq`, on connected compact rayless metric multigraphs
`G : MetricGraph V BEdge Empty`:

1. **Nonzero real-axis multiplicity**:
   `MetricGraph.analyticOrderNatAt_secularDet_ne_zero`: for `k₀ ≠ 0`,
   `analyticOrderNatAt G.secularDet (k₀ : ℂ) = Module.finrank ℝ (G.kirchhoffEigenspace (k₀ ^ 2))`,
   proved via an `ℝ`-linear isomorphism with the paired plane-wave kernel of
   `1 - G.expProp k₀ * G.scatteringMatrixᵀ`.
2. **Spectral level-set equivalence**:
   `MetricGraph.analyticOrderNatAt_secularDet_eq_ncard_eigenfreq`,
   `MetricGraph.analyticOrderNatAt_secularDet_pos_iff`,
   `MetricGraph.secularDet_real_eq_zero_iff_exists_eigenfreq`, and
   `MetricGraph.secularDet_kirchhoffEigenfreq_eq_zero`.

## Main declarations

- `MetricGraph.analyticOrderNatAt_secularDet_ne_zero`
- `MetricGraph.analyticOrderNatAt_secularDet_eq_ncard_eigenfreq`
- `MetricGraph.analyticOrderNatAt_secularDet_pos_iff`
- `MetricGraph.secularDet_real_eq_zero_iff_exists_eigenfreq`
- `MetricGraph.secularDet_kirchhoffEigenfreq_eq_zero`

## References

* Corentin Léna, Andrea Serio, *Concrete method for recovering the Euler characteristic of
  quantum graphs*, arXiv:2002.02911 (2020) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace MetricGraph

open Complex Filter Finset Matrix MeasureTheory Set
open scoped BigOperators ContDiff InnerProductSpace Matrix Topology

section NonzeroMode

variable {V BEdge : Type*}

private lemma sum_ite_add {ι R : Type*} [Fintype ι] [AddCommMonoid R] (p : ι → Prop)
    [DecidablePred p] (f g : ι → R) :
    (∑ x : ι, if p x then f x + g x else 0) =
      (∑ x : ι, if p x then f x else 0) + ∑ x : ι, if p x then g x else 0 := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ by
    by_cases hx : p x <;> simp only [hx, ↓reduceIte, add_zero]

private lemma sum_ite_sub {ι R : Type*} [Fintype ι] [AddCommGroup R] (p : ι → Prop)
    [DecidablePred p] (f g : ι → R) :
    (∑ x : ι, if p x then f x - g x else 0) =
      (∑ x : ι, if p x then f x else 0) - ∑ x : ι, if p x then g x else 0 := by
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ by
    by_cases hx : p x <;> simp only [hx, ↓reduceIte, sub_zero]

private lemma mul_sum_ite {ι R : Type*} [Fintype ι] [NonUnitalNonAssocSemiring R] (p : ι → Prop)
    [DecidablePred p] (c : R) (f : ι → R) :
    (∑ x : ι, if p x then c * f x else 0) = c * ∑ x : ι, if p x then f x else 0 := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ by
    by_cases hx : p x <;> simp only [hx, ↓reduceIte, mul_zero]

private lemma sum_ite_const_mul {ι R : Type*} [Fintype ι] [Semiring R] (p : ι → Prop)
    [DecidablePred p] (c : R) :
    (∑ x : ι, if p x then (1 : R) else 0) * c = ∑ x : ι, if p x then c else 0 := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ ↦ by
    by_cases hx : p x <;> simp only [hx, ↓reduceIte, one_mul, zero_mul]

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

private lemma intervalVal_sub {ℓ : ℝ} (hℓ : 0 < ℓ)
    (y z : TauCeti.Wkp (volume : Measure ℝ) ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2) (x : ℝ) :
    TauCeti.Wkp.intervalVal hℓ (y - z) x =
      TauCeti.Wkp.intervalVal hℓ y x - TauCeti.Wkp.intervalVal hℓ z x := by
  let y1 := TauCeti.Wkp.lowerOrder 1 y
  let z1 := TauCeti.Wkp.lowerOrder 1 z
  have hlo : TauCeti.Wkp.lowerOrder 1 (y - z) = y1 - z1 := by
    simp only [y1, z1, ← TauCeti.Wkp.lowerOrderL_apply, map_sub]
  simp only [TauCeti.Wkp.intervalVal_def, hlo]
  exact congrFun (congrArg DFunLike.coe
    (map_sub (TauCeti.W1p.intervalRepresentativeL hℓ) y1 z1)) _

private lemma intervalDeriv_sub {ℓ : ℝ} (hℓ : 0 < ℓ)
    (y z : TauCeti.Wkp (volume : Measure ℝ) ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2) (x : ℝ) :
    TauCeti.Wkp.intervalDeriv hℓ (y - z) x =
      TauCeti.Wkp.intervalDeriv hℓ y x - TauCeti.Wkp.intervalDeriv hℓ z x := by
  rw [TauCeti.Wkp.intervalDeriv_def, TauCeti.Wkp.intervalDeriv_def,
    TauCeti.Wkp.intervalDeriv_def, map_sub, sub_apply]

private lemma kirchhoffEigenspace_edge_ode_formula [Finite V] [Fintype BEdge]
    {G : MetricGraph V BEdge Empty} {k₀ : ℝ} (hk₀ : k₀ ≠ 0)
    (U : G.kirchhoffEigenspace (k₀ ^ 2)) (e : BEdge) :
    let a := edgeH2Val U.val.val e 0
    let b := edgeH2Deriv U.val.val e 0
    (∀ x ∈ Icc 0 (G.edgeLen e),
      edgeH2Val U.val.val e x = a * Real.cos (k₀ * x) + (b / k₀) * Real.sin (k₀ * x)) ∧
    (∀ x ∈ Icc 0 (G.edgeLen e),
      edgeH2Deriv U.val.val e x = -a * k₀ * Real.sin (k₀ * x) + b * Real.cos (k₀ * x)) := by
  intro a b
  let g : ℝ → ℝ := fun x ↦ a * Real.cos (k₀ * x) + (b / k₀) * Real.sin (k₀ * x)
  let g' : ℝ → ℝ := fun x ↦ -a * k₀ * Real.sin (k₀ * x) + b * Real.cos (k₀ * x)
  let g'' : ℝ → ℝ := fun x ↦ -(k₀ ^ 2) * g x
  have hg_cd : ContDiff ℝ 2 g :=
    (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))).add
      (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)))
  have hgd1 : ∀ x : ℝ, HasDerivAt g (g' x) x := fun x ↦ by
    have hm : HasDerivAt (fun t : ℝ ↦ k₀ * t) k₀ x := by
      simpa using (hasDerivAt_id x).const_mul k₀
    have hc := ((Real.hasDerivAt_cos (k₀ * x)).comp x hm).const_mul a
    have hs := ((Real.hasDerivAt_sin (k₀ * x)).comp x hm).const_mul (b / k₀)
    rw [show g = (fun y ↦ a * (Real.cos ∘ HMul.hMul k₀) y) +
        (fun y ↦ (b / k₀) * (Real.sin ∘ HMul.hMul k₀) y) from rfl]
    exact (hc.add hs).congr_deriv (by dsimp [g']; field_simp [hk₀])
  have hgd2 : ∀ x : ℝ, HasDerivAt g' (g'' x) x := fun x ↦ by
    have hm : HasDerivAt (fun t : ℝ ↦ k₀ * t) k₀ x := by
      simpa using (hasDerivAt_id x).const_mul k₀
    have hs := ((Real.hasDerivAt_sin (k₀ * x)).comp x hm).const_mul (-a * k₀)
    have hc := ((Real.hasDerivAt_cos (k₀ * x)).comp x hm).const_mul b
    rw [show g' = (fun y ↦ (-a * k₀) * (Real.sin ∘ HMul.hMul k₀) y) +
        (fun y ↦ b * (Real.cos ∘ HMul.hMul k₀) y) from rfl]
    exact (hs.add hc).congr_deriv (by dsimp [g'', g]; field_simp [hk₀]; ring)
  have hd1 : deriv g = g' := funext fun x ↦ (hgd1 x).deriv
  have hd2 : iteratedDeriv 2 g = g'' := funext fun x ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]; exact (hgd2 x).deriv
  obtain ⟨y, hy_v, hy_d, hy_2⟩ := exists_edgeH2_of_contDiff_eq (G.edgeLen_pos e) hg_cd hd1 hd2
  have hU_mem := (G.mem_kirchhoffEigenspace_iff).mp U.property
  have hae1 := OperatorDomain.schrodingerAction_ae_eq (0 : G.GraphL2) U.val e
  have hae2 : (OperatorDomain.schrodingerAction (0 : G.GraphL2) U.val e : ℝ → ℝ) =ᵐ[
      volume.restrict (Ioo 0 (G.edgeLen e))] fun x ↦ k₀ ^ 2 * edgeH2Val U.val.val e x := by
    rw [hU_mem, PiLp.smul_apply]
    filter_upwards [FormDomain.toL2_ae_eq_edgeRep (OperatorDomain.toFormDomain U.val) e,
      Lp.coeFn_smul (k₀ ^ 2) (OperatorDomain.toL2 U.val e)] with x hrep hsm
    rw [hsm, Pi.smul_apply, smul_eq_mul, OperatorDomain.toL2_eq, hrep,
      OperatorDomain.edgeH2Val_eq_edgeRep]
  have hy_ode : (fun t ↦ -TauCeti.Wkp.secondDeriv (G.edgeLen e) (U.val.val e - y) t +
      (0 : Lp ℝ 2 (volume.restrict (Ioo 0 (G.edgeLen e)))) t *
        TauCeti.Wkp.intervalVal (G.edgeLen_pos e) (U.val.val e - y) t) =ᵐ[
      volume.restrict (Ioo 0 (G.edgeLen e))]
      fun t ↦ k₀ ^ 2 * TauCeti.Wkp.intervalVal (G.edgeLen_pos e) (U.val.val e - y) t := by
    have hgrad_sub : TauCeti.Wkp.iteratedGradient 1 (U.val.val e - y) =
        TauCeti.Wkp.iteratedGradient 1 (U.val.val e) - TauCeti.Wkp.iteratedGradient 1 y := by
      simp only [← TauCeti.Wkp.iteratedGradientL_apply, map_sub]
    filter_upwards [hae1, hae2, hy_2,
      Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo 0 (G.edgeLen e))),
      Lp.coeFn_sub (TauCeti.Wkp.iteratedGradient 1 (U.val.val e))
          (TauCeti.Wkp.iteratedGradient 1 y),
      ae_restrict_mem measurableSet_Ioo] with t ht1 ht2 ht3 h0 hsub htIoo
    have h0e : (WithLp.ofLp (0 : G.GraphL2)) e = 0 := rfl
    rw [h0e, h0, Pi.zero_apply, zero_mul, add_zero] at ht1
    have hode_U : -edgeH2SecondDeriv U.val.val e t = k₀ ^ 2 * edgeH2Val U.val.val e t := by
      linarith [ht1, ht2]
    have hsd : TauCeti.Wkp.secondDeriv (G.edgeLen e) (U.val.val e - y) t =
        edgeH2SecondDeriv U.val.val e t - TauCeti.Wkp.secondDeriv (G.edgeLen e) y t := by
      simp only [TauCeti.Wkp.secondDeriv_def, edgeH2SecondDeriv_def, hgrad_sub, hsub,
        Pi.sub_apply, sub_apply]
    rw [hsd, intervalVal_sub (G.edgeLen_pos e), h0, Pi.zero_apply, zero_mul, add_zero, ht3,
      ← edgeH2Val_def, hy_v t (Ioo_subset_Icc_self htIoo)]
    dsimp [g'']
    linear_combination hode_U
  have hv0 : TauCeti.Wkp.intervalVal (G.edgeLen_pos e) (U.val.val e - y) 0 = 0 := by
    rw [intervalVal_sub (G.edgeLen_pos e),
      hy_v 0 (left_mem_Icc.mpr (G.edgeLen_nonneg e)), ← edgeH2Val_def]
    simp [g, a]
  have hd0 : TauCeti.Wkp.intervalDeriv (G.edgeLen_pos e) (U.val.val e - y) 0 = 0 := by
    rw [intervalDeriv_sub (G.edgeLen_pos e),
      hy_d 0 (left_mem_Icc.mpr (G.edgeLen_nonneg e)), ← edgeH2Deriv_def]
    simp [g', b]
  have hUy : U.val.val e = y := sub_eq_zero.mp
    (TauCeti.Wkp.eq_zero_of_schrodinger_cauchy_zero (G.edgeLen_pos e) 0 (k₀ ^ 2) hy_ode hv0 hd0)
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [edgeH2Val_def, hUy]; exact hy_v x hx
  · rw [edgeH2Deriv_def, hUy]; exact hy_d x hx

private lemma kirchhoff_flux_sum_eq [Fintype BEdge] [DecidableEq V]
    (G : MetricGraph V BEdge Empty) (U : G.GraphH2) (w : V) [Fintype (G.IncidHalfEdge w)] :
    (∑ h : G.IncidHalfEdge w, G.halfEdgeNormalDerivL h U) =
      (∑ e : BEdge, if G.src e = w then edgeH2Deriv U e 0 else 0) -
        (∑ e : BEdge, if G.tgt e = w then edgeH2Deriv U e (G.edgeLen e) else 0) := by
  classical
  rw [← Equiv.sum_comp (G.incidHalfEdgeEquivSum w).symm, Fintype.sum_sum_type,
    Fintype.sum_sum_type, Finset.sum_eq_zero fun x : {r : Empty // G.rayOrigin r = w} ↦ fun _ ↦
      x.val.elim, add_zero]
  have h1 : (∑ x : {e : BEdge // G.src e = w},
      G.halfEdgeNormalDerivL ((G.incidHalfEdgeEquivSum w).symm (.inl x)) U) =
      ∑ e : BEdge, if G.src e = w then edgeH2Deriv U e 0 else 0 := by
    simp only [incidHalfEdgeEquivSum_symm_inl, halfEdgeNormalDerivL_outEdge]
    rw [← Finset.sum_filter]
    exact (Finset.sum_subtype (Finset.univ.filter fun e : BEdge ↦ G.src e = w)
      (fun _ ↦ by simp) (fun e ↦ edgeH2Deriv U e 0)).symm
  have h2 : (∑ x : {e : BEdge // G.tgt e = w},
      G.halfEdgeNormalDerivL ((G.incidHalfEdgeEquivSum w).symm (.inr (.inl x))) U) =
      -∑ e : BEdge, if G.tgt e = w then edgeH2Deriv U e (G.edgeLen e) else 0 := by
    simp only [incidHalfEdgeEquivSum_symm_inr_inl, halfEdgeNormalDerivL_inEdge,
      Finset.sum_neg_distrib]
    rw [← Finset.sum_filter]
    exact neg_inj.mpr (Finset.sum_subtype (Finset.univ.filter fun e : BEdge ↦ G.tgt e = w)
      (fun _ ↦ by simp) (fun e ↦ edgeH2Deriv U e (G.edgeLen e))).symm
  rw [h1, h2, sub_eq_add_neg]

private lemma halfEdgeTraceL_outEdge_graphH2ToH1 (G : MetricGraph V BEdge Empty) (U : G.GraphH2)
    {v : V} (e : BEdge) (hs : G.src e = v) :
    G.halfEdgeTraceL (.outEdge e hs) (G.graphH2ToH1 U) = edgeH2Val U e 0 := by
  rw [halfEdgeTraceL_outEdge, edgeH1RepMap_def, graphH2ToH1_apply, edgeH2Val_def,
    TauCeti.Wkp.intervalVal_def, projIcc_left]

private lemma halfEdgeTraceL_inEdge_graphH2ToH1 (G : MetricGraph V BEdge Empty) (U : G.GraphH2)
    {v : V} (e : BEdge) (ht : G.tgt e = v) :
    G.halfEdgeTraceL (.inEdge e ht) (G.graphH2ToH1 U) = edgeH2Val U e (G.edgeLen e) := by
  rw [halfEdgeTraceL_inEdge, edgeH1RepMap_def, graphH2ToH1_apply, edgeH2Val_def,
    TauCeti.Wkp.intervalVal_def]
  congr 1; ext; simp

private lemma graphH2ToH1_mem_formDomain_of_vertex_eq (G : MetricGraph V BEdge Empty)
    (U : G.GraphH2) (φ : V → ℝ)
    (hφ : ∀ e : BEdge,
      edgeH2Val U e 0 = φ (G.src e) ∧ edgeH2Val U e (G.edgeLen e) = φ (G.tgt e)) :
    G.graphH2ToH1 U ∈ G.formDomainSubmodule ∅ := by
  rw [G.mem_formDomainSubmodule_iff]
  refine ⟨fun v h₁ h₂ ↦ ?_, fun _ hv ↦ hv.elim⟩
  have htrace : ∀ h : G.IncidHalfEdge v, G.halfEdgeTraceL h (G.graphH2ToH1 U) = φ v := by
    intro h; cases h with
    | ray r _ => exact r.elim
    | outEdge e hs =>
      rw [halfEdgeTraceL_outEdge_graphH2ToH1]; exact (hφ e).1.trans (congrArg φ hs)
    | inEdge e ht =>
      rw [halfEdgeTraceL_inEdge_graphH2ToH1]; exact (hφ e).2.trans (congrArg φ ht)
  rw [htrace h₁, htrace h₂]

private lemma operatorDomain_eq_of_edgeH2Val_eq [Fintype BEdge]
    {G : MetricGraph V BEdge Empty} {U₁ U₂ : G.OperatorDomain ∅ 0}
    (h : ∀ e : BEdge, ∀ x ∈ Ioo 0 (G.edgeLen e), edgeH2Val U₁.val e x = edgeH2Val U₂.val e x) :
    U₁ = U₂ := by
  apply OperatorDomain.injective_toFormDomain
  apply FormDomain.injective_toL2
  apply PiLp.ext
  intro e
  apply Lp.ext
  filter_upwards [FormDomain.toL2_ae_eq_edgeRep (OperatorDomain.toFormDomain U₁) e,
    FormDomain.toL2_ae_eq_edgeRep (OperatorDomain.toFormDomain U₂) e,
    ae_restrict_mem measurableSet_Ioo] with x hx1 hx2 hxIoo
  rw [hx1, hx2, ← OperatorDomain.edgeH2Val_eq_edgeRep, ← OperatorDomain.edgeH2Val_eq_edgeRep]
  exact h e x hxIoo

private lemma sum_stepTgt_eq_sum_stepSrc_rev [Fintype BEdge] [DecidableEq V]
    (G : MetricGraph V BEdge Empty) (w : V) (v : BEdge × Bool → ℂ) :
    (∑ s : BEdge × Bool, if G.stepTgt s = w then v s else 0) =
      ∑ s : BEdge × Bool, if G.stepSrc s = w then v (s.1, !s.2) else 0 := by
  let rev : BEdge × Bool ≃ BEdge × Bool :=
    ⟨fun s ↦ (s.1, !s.2), fun s ↦ (s.1, !s.2),
      fun ⟨_, b⟩ ↦ by simp, fun ⟨_, b⟩ ↦ by simp⟩
  refine Fintype.sum_equiv rev _ _ fun ⟨e, b⟩ ↦ ?_
  simp only [rev, Equiv.coe_fn_mk, G.stepSrc_not, Bool.not_not]

private lemma transpose_scatteringMatrix_mulVec_apply [Fintype BEdge]
    (G : MetricGraph V BEdge Empty) (v : BEdge × Bool → ℂ) (s : BEdge × Bool) :
    (G.scatteringMatrixᵀ *ᵥ v) s =
      (2 : ℂ) / (G.vertexDegree (G.stepSrc s) : ℂ) *
        (∑ s' : BEdge × Bool, by
          classical exact if G.stepTgt s' = G.stepSrc s then v s' else 0) -
        v (s.1, !s.2) := by
  classical
  rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
  have hterm (s' : BEdge × Bool) :
      G.scatteringMatrixᵀ s s' * v s' =
        (if G.stepTgt s' = G.stepSrc s then
          ((2 : ℂ) / (G.vertexDegree (G.stepSrc s) : ℂ)) * v s' else 0) -
          (if s' = (s.1, !s.2) then v s' else 0) := by
    rw [Matrix.transpose_apply, G.scatteringMatrix_entry_eq s' s]
    have hrev : s = (s'.1, !s'.2) ↔ s' = (s.1, !s.2) := by
      constructor <;> rintro rfl <;> ext <;> simp
    by_cases hmeet : G.stepTgt s' = G.stepSrc s
    · rw [ite_eq_left hmeet, ite_eq_left hmeet]
      by_cases hrev' : s' = (s.1, !s.2)
      · rw [ite_eq_left (hrev.mpr hrev'), ite_eq_left hrev']; ring
      · rw [ite_eq_right (mt hrev.mp hrev'), ite_eq_right hrev', sub_zero, sub_zero]
    · have hrev' : s' ≠ (s.1, !s.2) := fun h ↦ hmeet (by
        rcases s with ⟨e, b⟩; rw [h]; cases b <;> simp)
      rw [ite_eq_right hmeet, ite_eq_right hmeet, ite_eq_right (mt hrev.mp hrev'),
        ite_eq_right hrev', sub_self, zero_mul]
  simp only [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  congr 1
  refine Finset.sum_congr rfl fun s' _ ↦ ?_
  by_cases hs : G.stepTgt s' = G.stepSrc s <;> simp only [hs, ↓reduceIte, mul_zero]

private lemma eq_transpose_scatteringMatrix_mulVec_of_continuity_flux [Fintype BEdge]
    [Nonempty BEdge] {G : MetricGraph V BEdge Empty} (hG : G.IsConnected)
    (u v : BEdge × Bool → ℂ) (φ : V → ℂ)
    (hcont : ∀ s : BEdge × Bool, u s + v (s.1, !s.2) = φ (G.stepSrc s))
    (hflux : ∀ w : V,
      (∑ s : BEdge × Bool, ((by
        classical exact if G.stepSrc s = w then u s - v (s.1, !s.2) else 0) : ℂ)) = 0) :
    u = G.scatteringMatrixᵀ *ᵥ v := by
  classical
  have hφ : ∀ w : V, φ w = (2 : ℂ) / (G.vertexDegree w : ℂ) *
      (∑ s' : BEdge × Bool, if G.stepTgt s' = w then v s' else 0) := fun w ↦ by
    have hdeg_ne : (G.vertexDegree w : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (G.vertexDegree_pos_of_isConnected hG w).ne'
    have hsum1 : (∑ s : BEdge × Bool, if G.stepSrc s = w then u s + v (s.1, !s.2) else 0) =
        (G.vertexDegree w : ℂ) * φ w := by
      rw [← G.card_stepSrc_eq_vertexDegree w, sum_ite_const_mul]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      split_ifs with hs <;> simp [hs, hcont]
    have hsum2 : (∑ s : BEdge × Bool, if G.stepSrc s = w then u s + v (s.1, !s.2) else 0) =
        2 * ∑ s' : BEdge × Bool, if G.stepTgt s' = w then v s' else 0 := by
      have hsub : (∑ s : BEdge × Bool, if G.stepSrc s = w then u s + v (s.1, !s.2) else 0) -
          (∑ s : BEdge × Bool, if G.stepSrc s = w then u s - v (s.1, !s.2) else 0) =
          2 * ∑ s : BEdge × Bool, if G.stepSrc s = w then v (s.1, !s.2) else 0 := by
        rw [← sum_ite_sub, ← mul_sum_ite]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        split_ifs <;> ring
      rw [hflux w, sub_zero, ← sum_stepTgt_eq_sum_stepSrc_rev] at hsub
      exact hsub
    have hmul : (G.vertexDegree w : ℂ) * φ w =
        2 * ∑ s' : BEdge × Bool, if G.stepTgt s' = w then v s' else 0 := hsum1.symm.trans hsum2
    calc φ w = (G.vertexDegree w : ℂ)⁻¹ * ((G.vertexDegree w : ℂ) * φ w) := by
          rw [← mul_assoc, inv_mul_cancel₀ hdeg_ne, one_mul]
      _ = (2 : ℂ) / (G.vertexDegree w : ℂ) *
            (∑ s' : BEdge × Bool, if G.stepTgt s' = w then v s' else 0) := by rw [hmul]; ring
  ext s
  rw [G.transpose_scatteringMatrix_mulVec_apply v s, ← hφ (G.stepSrc s)]
  exact eq_sub_of_add_eq (hcont s)

private noncomputable def planeWaveEdgeFun {V BEdge : Type*} (G : MetricGraph V BEdge Empty)
    (k₀ : ℝ) (u : BEdge × Bool → ℂ) (e : BEdge) (x : ℝ) : ℂ :=
  u (e, false) * Complex.exp (Complex.I * (k₀ : ℂ) * (x : ℂ)) +
    u (e, true) * Complex.exp (Complex.I * (k₀ : ℂ) * ((G.edgeLen e - x : ℝ) : ℂ))

private noncomputable def planeWaveEdgeDerivFun {V BEdge : Type*}
    (G : MetricGraph V BEdge Empty) (k₀ : ℝ) (u : BEdge × Bool → ℂ) (e : BEdge) (x : ℝ) : ℂ :=
  Complex.I * (k₀ : ℂ) *
    (u (e, false) * Complex.exp (Complex.I * (k₀ : ℂ) * (x : ℂ)) -
      u (e, true) * Complex.exp (Complex.I * (k₀ : ℂ) * ((G.edgeLen e - x : ℝ) : ℂ)))

private lemma hasDerivAt_planeWave_fwd (k₀ x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * (k₀ : ℂ) * (t : ℂ)))
      (Complex.I * (k₀ : ℂ) * Complex.exp (Complex.I * (k₀ : ℂ) * (x : ℂ))) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ Complex.I * (k₀ : ℂ) * (t : ℂ)) (Complex.I * (k₀ : ℂ)) x := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (Complex.I * (k₀ : ℂ))
  simpa only [mul_comm (Complex.exp _)] using h1.cexp

private lemma hasDerivAt_planeWave_bwd (G : MetricGraph V BEdge Empty) (k₀ : ℝ) (e : BEdge)
    (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * (k₀ : ℂ) * ((G.edgeLen e - t : ℝ) : ℂ)))
      (-(Complex.I * (k₀ : ℂ)) *
        Complex.exp (Complex.I * (k₀ : ℂ) * ((G.edgeLen e - x : ℝ) : ℂ))) x := by
  have hc : HasDerivAt (fun t : ℝ ↦ ((G.edgeLen e - t : ℝ) : ℂ)) (-1) x := by
    have hd := (hasDerivAt_const x (G.edgeLen e : ℂ)).sub
      (Complex.ofRealCLM.hasDerivAt (x := x))
    refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
    · simp [Complex.ofReal_sub]
    · simp
  have h2 : HasDerivAt (fun t : ℝ ↦ Complex.I * (k₀ : ℂ) * ((G.edgeLen e - t : ℝ) : ℂ))
      (-(Complex.I * (k₀ : ℂ))) x := by
    simpa using hc.const_mul (Complex.I * (k₀ : ℂ))
  simpa only [mul_comm (Complex.exp _)] using h2.cexp

private lemma hasDerivAt_planeWaveEdgeFun (G : MetricGraph V BEdge Empty)
    (k₀ : ℝ) (u : BEdge × Bool → ℂ) (e : BEdge) (x : ℝ) :
    HasDerivAt (planeWaveEdgeFun G k₀ u e) (planeWaveEdgeDerivFun G k₀ u e x) x := by
  have he1 := (hasDerivAt_planeWave_fwd k₀ x).const_mul (u (e, false))
  have he2 := (hasDerivAt_planeWave_bwd G k₀ e x).const_mul (u (e, true))
  exact (he1.add he2).congr_deriv (by dsimp [planeWaveEdgeDerivFun]; ring)

private lemma hasDerivAt_planeWaveEdgeDerivFun (G : MetricGraph V BEdge Empty)
    (k₀ : ℝ) (u : BEdge × Bool → ℂ) (e : BEdge) (x : ℝ) :
    HasDerivAt (planeWaveEdgeDerivFun G k₀ u e)
      ((-(k₀ ^ 2 : ℂ)) * planeWaveEdgeFun G k₀ u e x) x := by
  have he1 := (hasDerivAt_planeWave_fwd k₀ x).const_mul (u (e, false))
  have he2 := (hasDerivAt_planeWave_bwd G k₀ e x).const_mul (u (e, true))
  have hsub := (he1.sub he2).const_mul (Complex.I * (k₀ : ℂ))
  refine hsub.congr_deriv ?_
  dsimp only [planeWaveEdgeFun]
  calc (Complex.I * (k₀ : ℂ)) * (u (e, false) * (Complex.I * (k₀ : ℂ) *
        Complex.exp (Complex.I * (k₀ : ℂ) * (x : ℂ))) - u (e, true) *
        (-(Complex.I * (k₀ : ℂ)) *
          Complex.exp (Complex.I * (k₀ : ℂ) * ((G.edgeLen e - x : ℝ) : ℂ))))
      = (Complex.I * Complex.I) * (k₀ : ℂ) ^ 2 *
          (u (e, false) * Complex.exp (Complex.I * (k₀ : ℂ) * (x : ℂ)) +
            u (e, true) * Complex.exp (Complex.I * (k₀ : ℂ) * ((G.edgeLen e - x : ℝ) : ℂ))) := by
          ring
    _ = (-(k₀ ^ 2 : ℂ)) * planeWaveEdgeFun G k₀ u e x := by
          rw [Complex.I_mul_I]; dsimp [planeWaveEdgeFun]; ring

private lemma contDiff_proj_planeWaveEdgeFun (G : MetricGraph V BEdge Empty)
    (k₀ : ℝ) (u : BEdge × Bool → ℂ) (proj : ℂ →L[ℝ] ℝ) (e : BEdge) :
    ContDiff ℝ 2 (fun x : ℝ ↦ proj (planeWaveEdgeFun G k₀ u e x)) := by
  have hlin1 : ContDiff ℝ 2 (fun t : ℝ ↦ Complex.I * (k₀ : ℂ) * (t : ℂ)) :=
    contDiff_const.mul Complex.ofRealCLM.contDiff
  have hlin2 : ContDiff ℝ 2 (fun t : ℝ ↦ Complex.I * (k₀ : ℂ) * ((G.edgeLen e - t : ℝ) : ℂ)) :=
    contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_const.sub contDiff_id))
  exact proj.contDiff.comp ((contDiff_const.mul hlin1.cexp).add (contDiff_const.mul hlin2.cexp))

private lemma deriv_proj_planeWaveEdgeFun (G : MetricGraph V BEdge Empty)
    (k₀ : ℝ) (u : BEdge × Bool → ℂ) (proj : ℂ →L[ℝ] ℝ) (e : BEdge) :
    deriv (fun t : ℝ ↦ proj (planeWaveEdgeFun G k₀ u e t)) =
      fun t : ℝ ↦ proj (planeWaveEdgeDerivFun G k₀ u e t) :=
  funext fun t ↦
    (proj.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_planeWaveEdgeFun G k₀ u e t)).deriv

private lemma iteratedDeriv_two_proj_planeWaveEdgeFun (G : MetricGraph V BEdge Empty)
    (k₀ : ℝ) (u : BEdge × Bool → ℂ) (proj : ℂ →L[ℝ] ℝ) (e : BEdge) :
    iteratedDeriv 2 (fun t : ℝ ↦ proj (planeWaveEdgeFun G k₀ u e t)) =
      fun t : ℝ ↦ -(k₀ ^ 2) * proj (planeWaveEdgeFun G k₀ u e t) := by
  ext x
  rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_proj_planeWaveEdgeFun]
  have hd : HasDerivAt (fun t : ℝ ↦ proj (planeWaveEdgeDerivFun G k₀ u e t))
      (proj ((-(k₀ ^ 2 : ℂ)) * planeWaveEdgeFun G k₀ u e x)) x :=
    proj.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_planeWaveEdgeDerivFun G k₀ u e x)
  rw [hd.deriv]
  have hsmul : (-(k₀ ^ 2 : ℂ)) * planeWaveEdgeFun G k₀ u e x =
      (-(k₀ ^ 2 : ℝ)) • planeWaveEdgeFun G k₀ u e x := by
    rw [Complex.real_smul]; push_cast; ring
  rw [hsmul, proj.map_smul, smul_eq_mul]

private lemma exists_planeWaveEdgeH2 (G : MetricGraph V BEdge Empty)
    (k₀ : ℝ) (u : BEdge × Bool → ℂ) (proj : ℂ →L[ℝ] ℝ) (e : BEdge) :
    ∃ y : G.EdgeH2 e,
      (∀ x ∈ Icc 0 (G.edgeLen e),
        TauCeti.Wkp.intervalVal (G.edgeLen_pos e) y x = proj (planeWaveEdgeFun G k₀ u e x)) ∧
      (∀ x ∈ Icc 0 (G.edgeLen e),
        TauCeti.Wkp.intervalDeriv (G.edgeLen_pos e) y x =
          proj (planeWaveEdgeDerivFun G k₀ u e x)) ∧
      (TauCeti.Wkp.secondDeriv (G.edgeLen e) y) =ᵐ[volume.restrict (Ioo 0 (G.edgeLen e))]
        fun x ↦ -(k₀ ^ 2) * proj (planeWaveEdgeFun G k₀ u e x) :=
  exists_edgeH2_of_contDiff_eq (G.edgeLen_pos e)
    (contDiff_proj_planeWaveEdgeFun G k₀ u proj e)
    (deriv_proj_planeWaveEdgeFun G k₀ u proj e)
    (iteratedDeriv_two_proj_planeWaveEdgeFun G k₀ u proj e)

private noncomputable def planeWaveEdgeH2 (G : MetricGraph V BEdge Empty)
    (k₀ : ℝ) (u : BEdge × Bool → ℂ) (proj : ℂ →L[ℝ] ℝ) (e : BEdge) : G.EdgeH2 e :=
  (exists_planeWaveEdgeH2 G k₀ u proj e).choose

private lemma planeWaveEdgeH2_spec (G : MetricGraph V BEdge Empty)
    (k₀ : ℝ) (u : BEdge × Bool → ℂ) (proj : ℂ →L[ℝ] ℝ) (e : BEdge) :
    (∀ x ∈ Icc 0 (G.edgeLen e),
      TauCeti.Wkp.intervalVal (G.edgeLen_pos e) (planeWaveEdgeH2 G k₀ u proj e) x =
        proj (planeWaveEdgeFun G k₀ u e x)) ∧
    (∀ x ∈ Icc 0 (G.edgeLen e),
      TauCeti.Wkp.intervalDeriv (G.edgeLen_pos e) (planeWaveEdgeH2 G k₀ u proj e) x =
        proj (planeWaveEdgeDerivFun G k₀ u e x)) ∧
    (TauCeti.Wkp.secondDeriv (G.edgeLen e) (planeWaveEdgeH2 G k₀ u proj e)) =ᵐ[
        volume.restrict (Ioo 0 (G.edgeLen e))]
      fun x ↦ -(k₀ ^ 2) * proj (planeWaveEdgeFun G k₀ u e x) :=
  (exists_planeWaveEdgeH2 G k₀ u proj e).choose_spec

private noncomputable def planeWaveKirchhoffEig [Finite V] [Fintype BEdge] [DecidableEq BEdge]
    [Nonempty BEdge] {G : MetricGraph V BEdge Empty} (hG : G.IsConnected) (k₀ : ℝ)
    (v : LinearMap.ker (1 - G.expProp (k₀ : ℂ) * G.scatteringMatrixᵀ).mulVecLin)
    (proj : ℂ →L[ℝ] ℝ) : G.kirchhoffEigenspace (k₀ ^ 2) := by
  classical
  let u : BEdge × Bool → ℂ := G.scatteringMatrixᵀ *ᵥ v.val
  have hv_eq : G.expProp (k₀ : ℂ) *ᵥ u = v.val := by
    have hk := LinearMap.mem_ker.mp v.property
    rw [Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero,
      ← Matrix.mulVec_mulVec] at hk
    exact hk.symm
  have hv_entry : ∀ s : BEdge × Bool,
      v.val s = u s * Complex.exp (Complex.I * (k₀ : ℂ) * (G.edgeLen s.1 : ℂ)) := fun s ↦ by
    have hs := congrFun hv_eq s
    rw [Matrix.mulVec, dotProduct,
      Finset.sum_eq_single s (fun t _ ht ↦ by simp [expProp_apply, Ne.symm ht])
        (fun hm ↦ absurd (Finset.mem_univ _) hm),
      expProp_apply, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)] at hs
    rw [← hs, mul_comm]
  let φ : V → ℂ := fun w ↦ (2 : ℂ) / (G.vertexDegree w : ℂ) *
    (∑ s' : BEdge × Bool, if G.stepTgt s' = w then v.val s' else 0)
  have hcont : ∀ s : BEdge × Bool, u s + v.val (s.1, !s.2) = φ (G.stepSrc s) := fun s ↦ by
    have hs := G.transpose_scatteringMatrix_mulVec_apply v.val s
    change u s = _ at hs
    rw [hs]; dsimp only [φ]; ring
  have hflux : ∀ w : V,
      (∑ s : BEdge × Bool, if G.stepSrc s = w then u s - v.val (s.1, !s.2) else 0) = 0 := fun w ↦ by
    have hdeg_ne : (G.vertexDegree w : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (G.vertexDegree_pos_of_isConnected hG w).ne'
    have h1 : (∑ s : BEdge × Bool, if G.stepSrc s = w then u s - v.val (s.1, !s.2) else 0) =
        (∑ s : BEdge × Bool, if G.stepSrc s = w then φ w - 2 * v.val (s.1, !s.2) else 0) := by
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      split_ifs with hs
      · have hc := hcont s; rw [hs] at hc; linear_combination hc
      · rfl
    rw [h1, sum_ite_sub, ← sum_ite_const_mul, G.card_stepSrc_eq_vertexDegree w,
      mul_sum_ite, ← sum_stepTgt_eq_sum_stepSrc_rev]
    dsimp only [φ]
    field_simp [hdeg_ne]
    ring
  let U_raw : G.GraphH2 := WithLp.toLp 2 (planeWaveEdgeH2 G k₀ u proj)
  have hf0 : ∀ e : BEdge, planeWaveEdgeFun G k₀ u e 0 = φ (G.src e) := fun e ↦ by
    dsimp only [planeWaveEdgeFun]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, sub_zero]
    rw [← hv_entry (e, true)]
    simpa [stepSrc_false] using hcont (e, false)
  have hfL : ∀ e : BEdge, planeWaveEdgeFun G k₀ u e (G.edgeLen e) = φ (G.tgt e) := fun e ↦ by
    dsimp only [planeWaveEdgeFun]
    simp only [sub_self, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
    rw [← hv_entry (e, false), add_comm]
    simpa [stepSrc_true] using hcont (e, true)
  have hU_form : G.graphH2ToH1 U_raw ∈ G.formDomainSubmodule ∅ :=
    graphH2ToH1_mem_formDomain_of_vertex_eq G U_raw (fun w ↦ proj (φ w)) fun e ↦
      ⟨by rw [edgeH2Val_def]; exact ((planeWaveEdgeH2_spec G k₀ u proj e).1 0
            (left_mem_Icc.mpr (G.edgeLen_nonneg e))).trans (congrArg proj (hf0 e)),
       by rw [edgeH2Val_def]; exact ((planeWaveEdgeH2_spec G k₀ u proj e).1 (G.edgeLen e)
            (right_mem_Icc.mpr (G.edgeLen_nonneg e))).trans (congrArg proj (hfL e))⟩
  have hsum_flux_C : ∀ w : V,
      (∑ e : BEdge, if G.src e = w then Complex.I * (k₀ : ℂ) * (u (e, false) - v.val (e, true))
        else 0) +
      (∑ e : BEdge, if G.tgt e = w then Complex.I * (k₀ : ℂ) * (u (e, true) - v.val (e, false))
        else 0) = 0 := fun w ↦ by
    have hraw := hflux w
    rw [sum_stepSrc_eq] at hraw
    simp only [Bool.not_false, Bool.not_true] at hraw
    rw [mul_sum_ite, mul_sum_ite, ← mul_add, hraw, mul_zero]
  have hd0_val : ∀ e : BEdge, planeWaveEdgeDerivFun G k₀ u e 0 =
      Complex.I * (k₀ : ℂ) * (u (e, false) - v.val (e, true)) := fun e ↦ by
    dsimp only [planeWaveEdgeDerivFun]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, sub_zero]
    rw [hv_entry (e, true)]
  have hdL_val : ∀ e : BEdge, planeWaveEdgeDerivFun G k₀ u e (G.edgeLen e) =
      -(Complex.I * (k₀ : ℂ) * (u (e, true) - v.val (e, false))) := fun e ↦ by
    dsimp only [planeWaveEdgeDerivFun]
    simp only [sub_self, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
    rw [hv_entry (e, false)]; ring
  have hU_dom : U_raw ∈ G.operatorDomainSubmodule ∅ 0 := by
    rw [OperatorDomain.mem_operatorDomainSubmodule_iff]
    refine ⟨hU_form, fun w _ _ ↦ ?_⟩
    rw [Pi.zero_apply, zero_mul, kirchhoff_flux_sum_eq]
    have hs : (∑ e : BEdge, if G.src e = w then edgeH2Deriv U_raw e 0 else 0) -
        (∑ e : BEdge, if G.tgt e = w then edgeH2Deriv U_raw e (G.edgeLen e) else 0) =
        proj ((∑ e : BEdge, if G.src e = w then
            Complex.I * (k₀ : ℂ) * (u (e, false) - v.val (e, true)) else 0) +
          (∑ e : BEdge, if G.tgt e = w then
            Complex.I * (k₀ : ℂ) * (u (e, true) - v.val (e, false)) else 0)) := by
      rw [map_add, map_sum, map_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1 <;> refine Finset.sum_congr rfl fun e _ ↦ ?_
      · split_ifs
        · rw [edgeH2Deriv_def]
          exact ((planeWaveEdgeH2_spec G k₀ u proj e).2.1 0
            (left_mem_Icc.mpr (G.edgeLen_nonneg e))).trans (congrArg proj (hd0_val e))
        · simp
      · split_ifs
        · rw [edgeH2Deriv_def, (planeWaveEdgeH2_spec G k₀ u proj e).2.1 (G.edgeLen e)
              (right_mem_Icc.mpr (G.edgeLen_nonneg e)), hdL_val e, map_neg, neg_neg]
        · simp
    rw [hs, hsum_flux_C w, map_zero]
  let U : G.OperatorDomain ∅ 0 := ⟨U_raw, hU_dom⟩
  have hU_eig : U ∈ G.kirchhoffEigenspace (k₀ ^ 2) := by
    rw [G.mem_kirchhoffEigenspace_iff]
    apply PiLp.ext; intro e; apply Lp.ext
    filter_upwards [OperatorDomain.schrodingerAction_ae_eq (0 : G.GraphL2) U e,
      (planeWaveEdgeH2_spec G k₀ u proj e).2.2,
      FormDomain.toL2_ae_eq_edgeRep (OperatorDomain.toFormDomain U) e,
      Lp.coeFn_smul (k₀ ^ 2) (OperatorDomain.toL2 U e),
      Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo 0 (G.edgeLen e))),
      ae_restrict_mem measurableSet_Ioo] with x h1 h2 hrep hsm h0 hxIoo
    have h0e : (WithLp.ofLp (0 : G.GraphL2)) e = 0 := rfl
    rw [h0e, h0, Pi.zero_apply, zero_mul, add_zero] at h1
    have hval : edgeH2Val U.val e x = proj (planeWaveEdgeFun G k₀ u e x) := by
      rw [edgeH2Val_def]
      exact (planeWaveEdgeH2_spec G k₀ u proj e).1 x (Ioo_subset_Icc_self hxIoo)
    have hsec : edgeH2SecondDeriv U.val e x = -(k₀ ^ 2) * proj (planeWaveEdgeFun G k₀ u e x) := h2
    rw [h1, hsec, PiLp.smul_apply, hsm, Pi.smul_apply, smul_eq_mul, OperatorDomain.toL2_eq,
      hrep, ← OperatorDomain.edgeH2Val_eq_edgeRep, hval]
    ring
  exact ⟨U, hU_eig⟩

private lemma planeWaveKirchhoffEig_val_deriv [Finite V] [Fintype BEdge] [DecidableEq BEdge]
    [Nonempty BEdge] {G : MetricGraph V BEdge Empty} (hG : G.IsConnected) (k₀ : ℝ)
    (v : LinearMap.ker (1 - G.expProp (k₀ : ℂ) * G.scatteringMatrixᵀ).mulVecLin)
    (proj : ℂ →L[ℝ] ℝ) (e : BEdge) {x : ℝ} (hx : x ∈ Icc 0 (G.edgeLen e)) :
    let U := planeWaveKirchhoffEig hG k₀ v proj
    let u := G.scatteringMatrixᵀ *ᵥ v.val
    edgeH2Val U.val.val e x = proj (planeWaveEdgeFun G k₀ u e x) ∧
    edgeH2Deriv U.val.val e x = proj (planeWaveEdgeDerivFun G k₀ u e x) := by
  dsimp only [planeWaveKirchhoffEig]
  exact ⟨by rw [edgeH2Val_def]; exact (planeWaveEdgeH2_spec G k₀ _ proj e).1 x hx,
    by rw [edgeH2Deriv_def]; exact (planeWaveEdgeH2_spec G k₀ _ proj e).2.1 x hx⟩

private noncomputable def kirchhoffPairEdgeVal [Finite V] [Fintype BEdge]
    {G : MetricGraph V BEdge Empty} {μ : ℝ}
    (U : G.kirchhoffEigenspace μ × G.kirchhoffEigenspace μ) (e : BEdge) (x : ℝ) : ℂ :=
  (edgeH2Val U.1.val.val e x : ℂ) + Complex.I * (edgeH2Val U.2.val.val e x : ℂ)

private noncomputable def kirchhoffPairEdgeDeriv [Finite V] [Fintype BEdge]
    {G : MetricGraph V BEdge Empty} {μ : ℝ}
    (U : G.kirchhoffEigenspace μ × G.kirchhoffEigenspace μ) (e : BEdge) (x : ℝ) : ℂ :=
  (edgeH2Deriv U.1.val.val e x : ℂ) + Complex.I * (edgeH2Deriv U.2.val.val e x : ℂ)

private noncomputable def kirchhoffPairToWaveFun [Finite V] [Fintype BEdge]
    {G : MetricGraph V BEdge Empty} (k₀ : ℝ)
    (U : G.kirchhoffEigenspace (k₀ ^ 2) × G.kirchhoffEigenspace (k₀ ^ 2)) :
    BEdge × Bool → ℂ := fun s ↦
  if s.2 then
    (kirchhoffPairEdgeVal U s.1 0 -
      kirchhoffPairEdgeDeriv U s.1 0 / (Complex.I * (k₀ : ℂ))) / 2
  else
    (kirchhoffPairEdgeVal U s.1 (G.edgeLen s.1) +
      kirchhoffPairEdgeDeriv U s.1 (G.edgeLen s.1) / (Complex.I * (k₀ : ℂ))) / 2

private lemma kirchhoffPairToWave_mem_ker [Finite V] [Fintype BEdge] [DecidableEq BEdge]
    [Nonempty BEdge] {G : MetricGraph V BEdge Empty} (hG : G.IsConnected) {k₀ : ℝ} (hk₀ : k₀ ≠ 0)
    (U : G.kirchhoffEigenspace (k₀ ^ 2) × G.kirchhoffEigenspace (k₀ ^ 2)) :
    let v := kirchhoffPairToWaveFun k₀ U
    let u : BEdge × Bool → ℂ := fun s ↦
      if s.2 then
        (kirchhoffPairEdgeVal U s.1 (G.edgeLen s.1) -
          kirchhoffPairEdgeDeriv U s.1 (G.edgeLen s.1) / (Complex.I * (k₀ : ℂ))) / 2
      else
        (kirchhoffPairEdgeVal U s.1 0 +
          kirchhoffPairEdgeDeriv U s.1 0 / (Complex.I * (k₀ : ℂ))) / 2
    v = G.expProp (k₀ : ℂ) *ᵥ u ∧
    (∀ e : BEdge, ∀ x ∈ Icc 0 (G.edgeLen e),
      planeWaveEdgeFun G k₀ u e x = kirchhoffPairEdgeVal U e x) ∧
    u = G.scatteringMatrixᵀ *ᵥ v := by
  classical
  intro v u
  have hIk : Complex.I * (k₀ : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hk₀)
  have hk_c : (k₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk₀
  have hode1 := fun e ↦ kirchhoffEigenspace_edge_ode_formula hk₀ U.1 e
  have hode2 := fun e ↦ kirchhoffEigenspace_edge_ode_formula hk₀ U.2 e
  have hval_ode : ∀ (e : BEdge) {x : ℝ} (hx : x ∈ Icc 0 (G.edgeLen e)),
      kirchhoffPairEdgeVal U e x =
        kirchhoffPairEdgeVal U e 0 * Complex.cos ((k₀ : ℂ) * (x : ℂ)) +
          (kirchhoffPairEdgeDeriv U e 0 / (k₀ : ℂ)) * Complex.sin ((k₀ : ℂ) * (x : ℂ)) := by
    intro e x hx
    dsimp only [kirchhoffPairEdgeVal, kirchhoffPairEdgeDeriv]
    rw [(hode1 e).1 x hx, (hode2 e).1 x hx]
    push_cast
    ring
  have hder_ode : ∀ (e : BEdge) {x : ℝ} (hx : x ∈ Icc 0 (G.edgeLen e)),
      kirchhoffPairEdgeDeriv U e x =
        -kirchhoffPairEdgeVal U e 0 * (k₀ : ℂ) * Complex.sin ((k₀ : ℂ) * (x : ℂ)) +
          kirchhoffPairEdgeDeriv U e 0 * Complex.cos ((k₀ : ℂ) * (x : ℂ)) := by
    intro e x hx
    dsimp only [kirchhoffPairEdgeVal, kirchhoffPairEdgeDeriv]
    rw [(hode1 e).2 x hx, (hode2 e).2 x hx]
    push_cast
    ring
  have heul_pos : ∀ t : ℝ, Complex.exp (Complex.I * (k₀ : ℂ) * (t : ℂ)) =
      Complex.cos ((k₀ : ℂ) * (t : ℂ)) + Complex.I * Complex.sin ((k₀ : ℂ) * (t : ℂ)) := fun t ↦ by
    rw [show Complex.I * (k₀ : ℂ) * (t : ℂ) = ((k₀ : ℂ) * (t : ℂ)) * Complex.I by ring,
      Complex.exp_mul_I]
    ring
  have heul_neg : ∀ t : ℝ, Complex.exp (-(Complex.I * (k₀ : ℂ) * (t : ℂ))) =
      Complex.cos ((k₀ : ℂ) * (t : ℂ)) - Complex.I * Complex.sin ((k₀ : ℂ) * (t : ℂ)) := fun t ↦ by
    rw [show -(Complex.I * (k₀ : ℂ) * (t : ℂ)) = (-((k₀ : ℂ) * (t : ℂ))) * Complex.I by ring,
      Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
    ring
  have hv_exp_entry : ∀ s : BEdge × Bool,
      v s = u s * Complex.exp (Complex.I * (k₀ : ℂ) * (G.edgeLen s.1 : ℂ)) := fun ⟨e, b⟩ ↦ by
    have hxL : G.edgeLen e ∈ Icc 0 (G.edgeLen e) := right_mem_Icc.mpr (G.edgeLen_nonneg e)
    have hsin2 : Complex.sin ((k₀ : ℂ) * (G.edgeLen e : ℂ)) ^ 2 =
        1 - Complex.cos ((k₀ : ℂ) * (G.edgeLen e : ℂ)) ^ 2 := by
      linear_combination Complex.cos_sq_add_sin_sq ((k₀ : ℂ) * (G.edgeLen e : ℂ))
    cases b <;> dsimp only [v, u, kirchhoffPairToWaveFun] <;>
      simp only [Bool.false_eq_true, ↓reduceIte] <;>
      rw [hval_ode e hxL, hder_ode e hxL, heul_pos (G.edgeLen e)] <;>
      field_simp [hIk, hk_c] <;> ring_nf <;> simp only [Complex.I_sq, hsin2] <;> ring
  have hv_mat : v = G.expProp (k₀ : ℂ) *ᵥ u := by
    ext s
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single s
        (fun t _ ht ↦ by simp [expProp_apply, Ne.symm ht])
        (fun hm ↦ absurd (Finset.mem_univ _) hm),
      expProp_apply, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_comm]
    exact hv_exp_entry s
  have hwave : ∀ e : BEdge, ∀ x ∈ Icc 0 (G.edgeLen e),
      planeWaveEdgeFun G k₀ u e x = kirchhoffPairEdgeVal U e x := fun e x hx ↦ by
    dsimp only [planeWaveEdgeFun]
    have hx2 : u (e, true) * Complex.exp (Complex.I * (k₀ : ℂ) * ((G.edgeLen e - x : ℝ) : ℂ)) =
        v (e, true) * Complex.exp (-(Complex.I * (k₀ : ℂ) * (x : ℂ))) := by
      rw [hv_exp_entry (e, true), mul_assoc, mul_assoc, ← Complex.exp_add]
      congr 2; push_cast; ring
    rw [hx2, heul_pos x, heul_neg x, hval_ode e hx]
    dsimp only [u, v, kirchhoffPairToWaveFun]
    simp only [Bool.false_eq_true, ↓reduceIte]
    field_simp [hIk, hk_c]; ring
  let φ : V → ℂ := fun w ↦
    (FormDomain.vertexVal (OperatorDomain.toFormDomain U.1.val) w : ℂ) +
      Complex.I * (FormDomain.vertexVal (OperatorDomain.toFormDomain U.2.val) w : ℂ)
  have hcont : ∀ s : BEdge × Bool, u s + v (s.1, !s.2) = φ (G.stepSrc s) := fun ⟨e, b⟩ ↦ by
    cases b <;> dsimp only [u, v, φ, kirchhoffPairToWaveFun, kirchhoffPairEdgeVal]
    · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, stepSrc_false]
      have h1 := OperatorDomain.edgeH2Val_eq_edgeRep U.1.val e 0
      have h2 := OperatorDomain.edgeH2Val_eq_edgeRep U.2.val e 0
      rw [FormDomain.edgeRep_at_zero] at h1 h2
      rw [h1, h2]; ring
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, stepSrc_true]
      have h1 := OperatorDomain.edgeH2Val_eq_edgeRep U.1.val e (G.edgeLen e)
      have h2 := OperatorDomain.edgeH2Val_eq_edgeRep U.2.val e (G.edgeLen e)
      rw [FormDomain.edgeRep_at_edgeLen] at h1 h2
      rw [h1, h2]; ring
  have hflux_zero : ∀ (W : G.OperatorDomain ∅ 0) (w : V),
      (∑ e : BEdge, if G.src e = w then edgeH2Deriv W.val e 0 else 0) -
        (∑ e : BEdge, if G.tgt e = w then edgeH2Deriv W.val e (G.edgeLen e) else 0) = 0 :=
    fun W w ↦ by
      have hF : Fintype (G.IncidHalfEdge w) := Fintype.ofFinite _
      have hsum := OperatorDomain.sum_halfEdgeNormalDerivL_eq W (v := w) (by simp)
      rw [Pi.zero_apply, zero_mul, kirchhoff_flux_sum_eq] at hsum
      exact hsum
  have hflux : ∀ w : V,
      (∑ s : BEdge × Bool, if G.stepSrc s = w then u s - v (s.1, !s.2) else (0 : ℂ)) = 0 :=
    fun w ↦ by
      rw [sum_stepSrc_eq]
      simp only [Bool.not_false, Bool.not_true]
      have hs1 : (∑ e : BEdge, if G.src e = w then u (e, false) - v (e, true) else 0) =
          (∑ e : BEdge, if G.src e = w then kirchhoffPairEdgeDeriv U e 0 else 0) /
            (Complex.I * (k₀ : ℂ)) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        split_ifs
        · dsimp only [u, v, kirchhoffPairToWaveFun]
          simp only [Bool.false_eq_true, ↓reduceIte]
          ring
        · ring
      have hs2 : (∑ e : BEdge, if G.tgt e = w then u (e, true) - v (e, false) else 0) =
          -(∑ e : BEdge, if G.tgt e = w then kirchhoffPairEdgeDeriv U e (G.edgeLen e) else 0) /
            (Complex.I * (k₀ : ℂ)) := by
        rw [← Finset.sum_neg_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        split_ifs
        · dsimp only [u, v, kirchhoffPairToWaveFun]
          simp only [Bool.false_eq_true, ↓reduceIte]
          ring
        · ring
      rw [hs1, hs2, ← add_div, div_eq_zero_iff]
      left
      have hcast (W : G.OperatorDomain ∅ 0) :
          (∑ e : BEdge, if G.src e = w then (edgeH2Deriv W.val e 0 : ℂ) else 0) -
            (∑ e : BEdge, if G.tgt e = w then (edgeH2Deriv W.val e (G.edgeLen e) : ℂ) else 0) =
            0 := by
        have hc := congrArg ((↑) : ℝ → ℂ) (hflux_zero W w)
        push_cast at hc
        simp_rw [apply_ite ((↑) : ℝ → ℂ), Complex.ofReal_zero] at hc
        exact hc
      dsimp only [kirchhoffPairEdgeDeriv]
      rw [sum_ite_add, sum_ite_add, mul_sum_ite, mul_sum_ite]
      linear_combination hcast U.1.val + Complex.I * hcast U.2.val
  exact ⟨hv_mat, hwave,
    eq_transpose_scatteringMatrix_mulVec_of_continuity_flux hG u v φ hcont hflux⟩

private lemma kirchhoffPairToWaveFun_mem_ker [Finite V] [Fintype BEdge] [DecidableEq BEdge]
    [Nonempty BEdge] {G : MetricGraph V BEdge Empty} (hG : G.IsConnected) {k₀ : ℝ} (hk₀ : k₀ ≠ 0)
    (U : G.kirchhoffEigenspace (k₀ ^ 2) × G.kirchhoffEigenspace (k₀ ^ 2)) :
    kirchhoffPairToWaveFun k₀ U ∈
      LinearMap.ker (1 - G.expProp (k₀ : ℂ) * G.scatteringMatrixᵀ).mulVecLin := by
  obtain ⟨hv_mat, -, hu⟩ := kirchhoffPairToWave_mem_ker hG hk₀ U
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec,
    sub_eq_zero, ← Matrix.mulVec_mulVec, ← hu, ← hv_mat]

private noncomputable def kerWaveEquivKirchhoffPair [Finite V] [Fintype BEdge] [DecidableEq BEdge]
    [Nonempty BEdge] {G : MetricGraph V BEdge Empty} (hG : G.IsConnected) {k₀ : ℝ} (hk₀ : k₀ ≠ 0) :
    LinearMap.ker (1 - G.expProp (k₀ : ℂ) * G.scatteringMatrixᵀ).mulVecLin ≃ₗ[ℝ]
      (G.kirchhoffEigenspace (k₀ ^ 2) × G.kirchhoffEigenspace (k₀ ^ 2)) where
  toFun v :=
    (planeWaveKirchhoffEig hG k₀ v Complex.reCLM, planeWaveKirchhoffEig hG k₀ v Complex.imCLM)
  map_add' v₁ v₂ := by
    have heq (proj : ℂ →L[ℝ] ℝ) :
        planeWaveKirchhoffEig hG k₀ (v₁ + v₂) proj =
          planeWaveKirchhoffEig hG k₀ v₁ proj + planeWaveKirchhoffEig hG k₀ v₂ proj := by
      apply Subtype.ext; apply operatorDomain_eq_of_edgeH2Val_eq; intro e x hx
      have hxIcc := Ioo_subset_Icc_self hx
      have h12 := (planeWaveKirchhoffEig_val_deriv hG k₀ (v₁ + v₂) proj e hxIcc).1
      have h1 := (planeWaveKirchhoffEig_val_deriv hG k₀ v₁ proj e hxIcc).1
      have h2 := (planeWaveKirchhoffEig_val_deriv hG k₀ v₂ proj e hxIcc).1
      have hval_add : edgeH2Val ((planeWaveKirchhoffEig hG k₀ v₁ proj +
          planeWaveKirchhoffEig hG k₀ v₂ proj).val.val) e x =
          edgeH2Val (planeWaveKirchhoffEig hG k₀ v₁ proj).val.val e x +
            edgeH2Val (planeWaveKirchhoffEig hG k₀ v₂ proj).val.val e x := by
        change edgeH2Val ((planeWaveKirchhoffEig hG k₀ v₁ proj).val +
          (planeWaveKirchhoffEig hG k₀ v₂ proj).val).val e x = _
        rw [OperatorDomain.edgeH2Val_eq_edgeRep, map_add, FormDomain.edgeRep_add,
          ← OperatorDomain.edgeH2Val_eq_edgeRep, ← OperatorDomain.edgeH2Val_eq_edgeRep]
      rw [h12, hval_add, h1, h2, ← map_add]
      congr 1
      have hu : G.scatteringMatrixᵀ *ᵥ (v₁ + v₂).val =
          G.scatteringMatrixᵀ *ᵥ v₁.val + G.scatteringMatrixᵀ *ᵥ v₂.val :=
        Matrix.mulVec_add _ _ _
      simp only [planeWaveEdgeFun, hu, Pi.add_apply]; ring
    ext1 <;> exact heq _
  map_smul' c v := by
    have heq (proj : ℂ →L[ℝ] ℝ) :
        planeWaveKirchhoffEig hG k₀ (c • v) proj = c • planeWaveKirchhoffEig hG k₀ v proj := by
      apply Subtype.ext; apply operatorDomain_eq_of_edgeH2Val_eq; intro e x hx
      have hxIcc := Ioo_subset_Icc_self hx
      have hcv := (planeWaveKirchhoffEig_val_deriv hG k₀ (c • v) proj e hxIcc).1
      have hv := (planeWaveKirchhoffEig_val_deriv hG k₀ v proj e hxIcc).1
      have hval_smul : edgeH2Val ((c • planeWaveKirchhoffEig hG k₀ v proj).val.val) e x =
          c * edgeH2Val (planeWaveKirchhoffEig hG k₀ v proj).val.val e x := by
        change edgeH2Val (c • (planeWaveKirchhoffEig hG k₀ v proj).val).val e x = _
        rw [OperatorDomain.edgeH2Val_eq_edgeRep, map_smul, FormDomain.edgeRep_smul,
          ← OperatorDomain.edgeH2Val_eq_edgeRep]
      rw [hcv, hval_smul, hv, ← smul_eq_mul c, ← proj.map_smul]
      congr 1
      have hu : G.scatteringMatrixᵀ *ᵥ (c • v).val = (c : ℂ) • (G.scatteringMatrixᵀ *ᵥ v.val) := by
        change G.scatteringMatrixᵀ *ᵥ ((c : ℂ) • v.val) = _; exact Matrix.mulVec_smul _ _ _
      simp only [planeWaveEdgeFun, hu, Pi.smul_apply, smul_eq_mul, Complex.real_smul]; ring
    ext1 <;> exact heq _
  invFun U := ⟨kirchhoffPairToWaveFun k₀ U, kirchhoffPairToWaveFun_mem_ker hG hk₀ U⟩
  left_inv v := by
    apply Subtype.ext; ext ⟨e, b⟩
    have hv_eq : G.expProp (k₀ : ℂ) *ᵥ (G.scatteringMatrixᵀ *ᵥ v.val) = v.val := by
      have hk := LinearMap.mem_ker.mp v.property
      rw [Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero,
        ← Matrix.mulVec_mulVec] at hk
      exact hk.symm
    have hv_entry : ∀ t : BEdge × Bool, v.val t = (G.scatteringMatrixᵀ *ᵥ v.val) t *
        Complex.exp (Complex.I * (k₀ : ℂ) * (G.edgeLen t.1 : ℂ)) := fun t ↦ by
      have ht := congrFun hv_eq t
      rw [Matrix.mulVec, dotProduct,
        Finset.sum_eq_single t (fun s' _ hs' ↦ by simp [expProp_apply, Ne.symm hs'])
          (fun hm ↦ absurd (Finset.mem_univ _) hm),
        expProp_apply, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)] at ht
      rw [← ht, mul_comm]
    have hIk : Complex.I * (k₀ : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hk₀)
    have hk_c : (k₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk₀
    have hre_im (z : ℂ) :
        (Complex.reCLM z : ℂ) + Complex.I * (Complex.imCLM z : ℂ) = z := by
      apply Complex.ext <;> simp
    dsimp only [kirchhoffPairToWaveFun, kirchhoffPairEdgeVal, kirchhoffPairEdgeDeriv]
    cases b
    · have hL := Set.right_mem_Icc.mpr (G.edgeLen_nonneg e)
      have hre := planeWaveKirchhoffEig_val_deriv hG k₀ v Complex.reCLM e hL
      have him := planeWaveKirchhoffEig_val_deriv hG k₀ v Complex.imCLM e hL
      rw [hre.1, him.1, hre.2, him.2, hre_im, hre_im]
      dsimp only [planeWaveEdgeFun, planeWaveEdgeDerivFun]
      simp only [Bool.false_eq_true, ↓reduceIte, sub_self, Complex.ofReal_zero, mul_zero,
        Complex.exp_zero, mul_one]
      rw [← hv_entry (e, false)]; field_simp [hIk, hk_c]; ring
    · have h0 := Set.left_mem_Icc.mpr (G.edgeLen_nonneg e)
      have hre := planeWaveKirchhoffEig_val_deriv hG k₀ v Complex.reCLM e h0
      have him := planeWaveKirchhoffEig_val_deriv hG k₀ v Complex.imCLM e h0
      rw [hre.1, him.1, hre.2, him.2, hre_im, hre_im]
      dsimp only [planeWaveEdgeFun, planeWaveEdgeDerivFun]
      simp only [↓reduceIte, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, sub_zero]
      rw [← hv_entry (e, true)]; field_simp [hIk, hk_c]; ring
  right_inv U := by
    obtain ⟨-, hwave, hu⟩ := kirchhoffPairToWave_mem_ker hG hk₀ U
    let v₀ : LinearMap.ker (1 - G.expProp (k₀ : ℂ) * G.scatteringMatrixᵀ).mulVecLin :=
      ⟨kirchhoffPairToWaveFun k₀ U, kirchhoffPairToWaveFun_mem_ker hG hk₀ U⟩
    have heq (proj : ℂ →L[ℝ] ℝ) (W : G.kirchhoffEigenspace (k₀ ^ 2))
        (hproj : ∀ e x, proj (kirchhoffPairEdgeVal U e x) = edgeH2Val W.val.val e x) :
        planeWaveKirchhoffEig hG k₀ v₀ proj = W := by
      apply Subtype.ext; apply operatorDomain_eq_of_edgeH2Val_eq; intro e x hx
      have hxIcc := Ioo_subset_Icc_self hx
      rw [(planeWaveKirchhoffEig_val_deriv hG k₀ v₀ proj e hxIcc).1]
      change proj
        (planeWaveEdgeFun G k₀ (G.scatteringMatrixᵀ *ᵥ kirchhoffPairToWaveFun k₀ U) e x) = _
      rw [← hu, hwave e x hxIcc, hproj e x]
    ext1
    · exact heq Complex.reCLM U.1 fun e x ↦ by simp [kirchhoffPairEdgeVal]
    · exact heq Complex.imCLM U.2 fun e x ↦ by simp [kirchhoffPairEdgeVal]

private lemma finrank_ker_one_sub_stepOp_eq [Fintype BEdge] [DecidableEq BEdge]
    (G : MetricGraph V BEdge Empty) (k₀ : ℝ) :
    Module.finrank ℂ (LinearMap.ker (1 - G.stepOp (k₀ : ℂ)).mulVecLin) =
      Module.finrank ℂ
        (LinearMap.ker (1 - G.expProp (k₀ : ℂ) * G.scatteringMatrixᵀ).mulVecLin) := by
  have hexp_tr : (G.expProp (k₀ : ℂ))ᵀ = G.expProp (k₀ : ℂ) := by
    ext s₁ s₂
    rw [Matrix.transpose_apply, expProp_apply, expProp_apply]
    by_cases h : s₁ = s₂
    · subst h; simp
    · simp [h, Ne.symm h]
  have htr_mat : (1 - G.stepOp (k₀ : ℂ))ᵀ = 1 - G.scatteringMatrixᵀ * G.expProp (k₀ : ℂ) := by
    rw [G.stepOp_def, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul, hexp_tr]
  have hrk_tr : (1 - G.stepOp (k₀ : ℂ)).rank =
      (1 - G.scatteringMatrixᵀ * G.expProp (k₀ : ℂ)).rank := by
    rw [← Matrix.rank_transpose (1 - G.stepOp (k₀ : ℂ)), htr_mat]
  have hker_tr : Module.finrank ℂ (LinearMap.ker (1 - G.stepOp (k₀ : ℂ)).mulVecLin) =
      Module.finrank ℂ
        (LinearMap.ker (1 - G.scatteringMatrixᵀ * G.expProp (k₀ : ℂ)).mulVecLin) := by
    have hrk1 := (1 - G.stepOp (k₀ : ℂ)).mulVecLin.finrank_range_add_finrank_ker
    have hrk2 :=
      (1 - G.scatteringMatrixᵀ * G.expProp (k₀ : ℂ)).mulVecLin.finrank_range_add_finrank_ker
    rw [Matrix.finrank_range_mulVecLin] at hrk1 hrk2
    omega
  have hequiv : LinearMap.ker (1 - G.scatteringMatrixᵀ * G.expProp (k₀ : ℂ)).mulVecLin ≃ₗ[ℂ]
      LinearMap.ker (1 - G.expProp (k₀ : ℂ) * G.scatteringMatrixᵀ).mulVecLin :=
    { toFun := fun v ↦ ⟨G.expProp (k₀ : ℂ) *ᵥ v.val, by
        have hk := LinearMap.mem_ker.mp v.property
        rw [Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero,
          ← Matrix.mulVec_mulVec] at hk
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec,
          sub_eq_zero, ← Matrix.mulVec_mulVec, ← hk]⟩
      map_add' := fun _ _ ↦ Subtype.ext (Matrix.mulVec_add _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (Matrix.mulVec_smul _ _ _)
      invFun := fun w ↦ ⟨G.expProp (-(k₀ : ℂ)) *ᵥ w.val, by
        have hk := LinearMap.mem_ker.mp w.property
        rw [Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hk
        have hid1 : G.expProp (k₀ : ℂ) *ᵥ (G.expProp (-(k₀ : ℂ)) *ᵥ w.val) = w.val := by
          rw [Matrix.mulVec_mulVec, G.expProp_mul_neg, Matrix.one_mulVec]
        have hid2 : G.expProp (-(k₀ : ℂ)) *ᵥ (G.expProp (k₀ : ℂ) *ᵥ
            (G.scatteringMatrixᵀ *ᵥ w.val)) =
            G.scatteringMatrixᵀ *ᵥ w.val := by
          rw [Matrix.mulVec_mulVec, G.expProp_neg_mul, Matrix.one_mulVec]
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec,
          sub_eq_zero, ← Matrix.mulVec_mulVec, hid1]
        conv_lhs =>
          rw [hk, ← Matrix.mulVec_mulVec, hid2]⟩
      left_inv := fun v ↦ Subtype.ext <| by
        dsimp only; rw [Matrix.mulVec_mulVec, G.expProp_neg_mul, Matrix.one_mulVec]
      right_inv := fun w ↦ Subtype.ext <| by
        dsimp only; rw [Matrix.mulVec_mulVec, G.expProp_mul_neg, Matrix.one_mulVec] }
  exact hker_tr.trans hequiv.finrank_eq

/-- **Nonzero-mode multiplicity of `G.secularDet`**: for `k₀ ≠ 0`,
`analyticOrderNatAt G.secularDet (k₀ : ℂ)` equals
`Module.finrank ℝ (G.kirchhoffEigenspace (k₀ ^ 2))`. -/
theorem analyticOrderNatAt_secularDet_ne_zero {V BEdge : Type*} [Finite V] [Fintype BEdge]
    [DecidableEq BEdge] [Nonempty BEdge] {G : MetricGraph V BEdge Empty} (hG : G.IsConnected)
    {k₀ : ℝ} (hk₀ : k₀ ≠ 0) :
    analyticOrderNatAt G.secularDet (k₀ : ℂ) =
      Module.finrank ℝ (G.kirchhoffEigenspace (k₀ ^ 2)) := by
  have hord := G.analyticOrderNatAt_secularDet_eq hG k₀
  rw [G.finrank_ker_one_sub_stepOp_eq k₀] at hord
  have hreal := finrank_real_of_complex
    (LinearMap.ker (1 - G.expProp (k₀ : ℂ) * G.scatteringMatrixᵀ).mulVecLin)
  rw [(kerWaveEquivKirchhoffPair hG hk₀).finrank_eq, Module.finrank_prod] at hreal
  omega

/-- **Spectral-level-set multiplicity of `G.secularDet`**: for `k₀ ≠ 0`,
`analyticOrderNatAt G.secularDet (k₀ : ℂ)` equals
`{ m : ℕ | G.kirchhoffEigenfreq (m + 1) = |k₀| }.ncard`. -/
theorem analyticOrderNatAt_secularDet_eq_ncard_eigenfreq {V BEdge : Type*} [Finite V]
    [Fintype BEdge] [DecidableEq BEdge] [Nonempty BEdge] {G : MetricGraph V BEdge Empty}
    (hG : G.IsConnected) {k₀ : ℝ} (hk₀ : k₀ ≠ 0) :
    analyticOrderNatAt G.secularDet (k₀ : ℂ) =
      { m : ℕ | G.kirchhoffEigenfreq (m + 1) = |k₀| }.ncard := by
  rw [G.analyticOrderNatAt_secularDet_ne_zero hG hk₀,
    G.finrank_kirchhoffEigenspace_eq_ncard_schrodingerEigval (k₀ ^ 2)]
  have himg : { j : ℕ | G.schrodingerEigval ∅ 0 0 j = k₀ ^ 2 } =
      Nat.succ '' { m : ℕ | G.kirchhoffEigenfreq (m + 1) = |k₀| } := by
    ext j
    simp only [Set.mem_ofPred_eq, Set.mem_image, ← G.kirchhoffEigval_def]
    refine ⟨fun hj ↦ ?_, fun ⟨m, hm, hmj⟩ ↦ ?_⟩
    · rcases j with _ | m
      · rw [G.kirchhoffEigval_zero] at hj
        exact absurd hj.symm (pow_ne_zero 2 hk₀)
      · refine ⟨m, ?_, rfl⟩
        have hsq : G.kirchhoffEigenfreq (m + 1) ^ 2 = k₀ ^ 2 := by
          rw [G.sq_kirchhoffEigenfreq, hj]
        rw [sq_eq_sq_iff_abs_eq_abs, abs_of_nonneg (G.kirchhoffEigenfreq_nonneg (m + 1))] at hsq
        exact hsq
    · subst hmj
      rw [← G.sq_kirchhoffEigenfreq, hm, sq_abs]
  rw [himg, Set.ncard_image_of_injective _ Nat.succ_injective]

/-- **Vanishing-order positivity equivalence on `(0, ∞)`**: for `r > 0`,
`0 < analyticOrderNatAt G.secularDet (r : ℂ) ↔ G.secularDet (r : ℂ) = 0`. -/
theorem analyticOrderNatAt_secularDet_pos_iff {V BEdge : Type*} [Fintype BEdge]
    [DecidableEq BEdge] [Nonempty BEdge] {G : MetricGraph V BEdge Empty} (hG : G.IsConnected)
    {r : ℝ} (_hr : 0 < r) :
    0 < analyticOrderNatAt G.secularDet (r : ℂ) ↔ G.secularDet (r : ℂ) = 0 := by
  have hne : analyticOrderAt G.secularDet (r : ℂ) ≠ ⊤ := by
    rw [G.analyticOrderAt_secularDet_eq hG r]
    exact ENat.natCast_ne_top _
  rw [Nat.pos_iff_ne_zero, ← Nat.cast_ne_zero (R := ℕ∞), Nat.cast_analyticOrderNatAt hne,
    (G.analyticAt_secularDet (r : ℂ)).analyticOrderAt_ne_zero]

/-- **Positive-axis zero characterization of `G.secularDet`**: for `r > 0`,
`G.secularDet (r : ℂ) = 0 ↔ ∃ m : ℕ, G.kirchhoffEigenfreq (m + 1) = r`. -/
theorem secularDet_real_eq_zero_iff_exists_eigenfreq {V BEdge : Type*} [Finite V] [Fintype BEdge]
    [DecidableEq BEdge] [Nonempty BEdge] {G : MetricGraph V BEdge Empty} (hG : G.IsConnected)
    {r : ℝ} (hr : 0 < r) :
    G.secularDet (r : ℂ) = 0 ↔ ∃ m : ℕ, G.kirchhoffEigenfreq (m + 1) = r := by
  rw [← G.analyticOrderNatAt_secularDet_pos_iff hG hr,
    G.analyticOrderNatAt_secularDet_eq_ncard_eigenfreq hG hr.ne', abs_of_pos hr]
  have hfin : { m : ℕ | G.kirchhoffEigenfreq (m + 1) = r }.Finite := by
    refine Set.Finite.of_finite_image ?_ Nat.succ_injective.injOn
    refine (G.finite_setOf_schrodingerEigval_eq (r ^ 2)).subset fun j hj ↦ ?_
    obtain ⟨m, hm, rfl⟩ := hj
    simp only [Set.mem_ofPred_eq, ← G.kirchhoffEigval_def, ← G.sq_kirchhoffEigenfreq]
    rw [hm]
  rw [Set.ncard_pos hfin]
  rfl

/-- **Secular vanishing at every positive Kirchhoff eigenfrequency**:
`G.secularDet (G.kirchhoffEigenfreq (m + 1) : ℂ) = 0` for all `m : ℕ`. -/
theorem secularDet_kirchhoffEigenfreq_eq_zero {V BEdge : Type*} [Finite V] [Fintype BEdge]
    [DecidableEq BEdge] [Nonempty BEdge] {G : MetricGraph V BEdge Empty} (hG : G.IsConnected)
    (m : ℕ) :
    G.secularDet (G.kirchhoffEigenfreq (m + 1) : ℂ) = 0 := by
  have hr : 0 < G.kirchhoffEigenfreq (m + 1) :=
    (G.kirchhoffEigenfreq_pos_iff hG (m + 1)).mpr (Nat.succ_pos m)
  exact (G.secularDet_real_eq_zero_iff_exists_eigenfreq hG hr).mpr ⟨m, rfl⟩

end NonzeroMode

end MetricGraph

end
