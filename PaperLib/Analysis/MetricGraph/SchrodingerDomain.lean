module

public import PaperLib.Analysis.MetricGraph.MetricTree
public import PaperLib.Analysis.MetricGraph.Schrodinger
public import PaperLib.Analysis.Sobolev.OneDimensionalHigher

import PaperLib.Analysis.ODE.LebesgueGronwall
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Sobolev.W1p.Zero
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Operator Domain, $W^{2,2}$ Regularity, Cauchy Uniqueness, and Active Tree Edges

This module develops $W^{2,2}(0, \ell)$ $C^1$-traces and Sturm--Liouville Cauchy uniqueness, the
common $q$-independent operator domain $\mathcal{D}_0(\Gamma) \le \bigoplus_e H^2(0, \ell_e)$,
integration by parts, interior and vertex $W^{2,2}$ elliptic regularity, and active leaf-edge
boundary-condition theorems on finite metric trees for mixed-Dirichlet and $\delta$-coupled
Schrödinger operators $\mathcal{L}(q) = -\frac{d^2}{dx^2} + q$ on rayless metric multigraphs.

## Main declarations

- `TauCeti.Wkp.intervalVal`, `TauCeti.Wkp.intervalDeriv`, `TauCeti.Wkp.secondDeriv`,
  `TauCeti.Wkp.hasDerivWithinAt_intervalVal`,
  `TauCeti.Wkp.integral_secondDeriv_eq_intervalDeriv_sub`,
  `TauCeti.Wkp.eq_zero_of_ae_secondDeriv_eq_mul_of_trace_eq_zero`,
  `TauCeti.Wkp.eq_zero_of_schrodinger_cauchy_zero`,
  `TauCeti.Wkp.eq_zero_of_schrodinger_cauchy_right`
- `MetricGraph.EdgeH2`, `MetricGraph.GraphH2`, `MetricGraph.graphH2ToH1`,
  `MetricGraph.edgeH2Val`, `MetricGraph.edgeH2Deriv`, `MetricGraph.edgeH2SecondDeriv`,
  `MetricGraph.halfEdgeNormalDerivL`, `MetricGraph.operatorDomainSubmodule`,
  `MetricGraph.OperatorDomain`
- `MetricGraph.OperatorDomain.toFormDomain`, `MetricGraph.OperatorDomain.toL2`,
  `MetricGraph.OperatorDomain.schrodingerAction`,
  `MetricGraph.OperatorDomain.schrodingerForm_eq_inner`,
  `MetricGraph.existsUnique_operatorDomain_of_schrodingerForm_eq_inner`,
  `MetricGraph.schrodingerForm_eq_inner_iff_exists_operatorDomain`,
  `MetricGraph.existsUnique_operatorDomain_of_isWeakEigenfunction`,
  `MetricGraph.IsMetricTree.exists_unique_incident_mem_of_nonempty`,
  `MetricGraph.IsMetricTree.exists_leaf_edge_active_of_weakEigenfunction`,
  `MetricGraph.IsMetricTree.exists_active_edge_common_bc_of_weakEigenfunctions`,
  `MetricGraph.exists_segmentGraph_operatorDomain_witnesses`
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Interval Topology

/-! ### 1. One-dimensional $W^{2,2}(0, \ell)$ traces and Sturm--Liouville Cauchy uniqueness -/

namespace TauCeti.Wkp

section IntervalH2

variable {ℓ : ℝ}

/-- Scalar weak second derivative $y''(x) = D^2 y(x)(1)(1)$ of $y \in W^{2,2}(0, \ell)$. -/
def secondDeriv (ℓ : ℝ) (y : Wkp (volume : Measure ℝ) ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2) (x : ℝ) : ℝ :=
  Wkp.iteratedGradient 1 y x 1

lemma secondDeriv_def (ℓ : ℝ) (y : Wkp (volume : Measure ℝ) ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2) (x : ℝ) :
    secondDeriv ℓ y x = Wkp.iteratedGradient 1 y x 1 := rfl

theorem memLp_secondDeriv (y : Wkp (volume : Measure ℝ) ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2) :
    MemLp (secondDeriv ℓ y) 2 (volume.restrict (Ioo 0 ℓ)) :=
  (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).comp_memLp (Wkp.iteratedGradient 1 y)

theorem integrableOn_secondDeriv (y : Wkp (volume : Measure ℝ) ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2) :
    IntegrableOn (secondDeriv ℓ y) (Ioo 0 ℓ) volume := by
  have : IsFiniteMeasure (volume.restrict (Ioo 0 ℓ)) := Real.isFiniteMeasure_restrict_Ioo 0 ℓ
  exact (memLp_secondDeriv y).integrable one_le_two

/-- Continuous representative on $\mathbb{R}$ (clamped outside $[0, \ell]$) of $y \in H^2$. -/
def intervalVal (hℓ : 0 < ℓ) (y : Wkp (volume : Measure ℝ) ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2) (x : ℝ) :
    ℝ := W1p.intervalRepresentativeL hℓ (Wkp.lowerOrder 1 y) (projIcc 0 ℓ hℓ.le x)

lemma intervalVal_def (hℓ : 0 < ℓ) (y : Wkp (volume : Measure ℝ) ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2)
    (x : ℝ) : intervalVal hℓ y x =
      W1p.intervalRepresentativeL hℓ (Wkp.lowerOrder 1 y) (projIcc 0 ℓ hℓ.le x) := rfl

/-- Continuous representative on $\mathbb{R}$ (clamped outside $[0, \ell]$) of $y'$. -/
def intervalDeriv (hℓ : 0 < ℓ) (y : Wkp (volume : Measure ℝ) ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2) (x : ℝ) :
    ℝ := Wkp.derivIntervalRepresentativeL hℓ y (projIcc 0 ℓ hℓ.le x)

lemma intervalDeriv_def (hℓ : 0 < ℓ) (y : Wkp (volume : Measure ℝ) ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2)
    (x : ℝ) : intervalDeriv hℓ y x = Wkp.derivIntervalRepresentativeL hℓ y (projIcc 0 ℓ hℓ.le x) :=
  rfl

theorem continuous_intervalVal (hℓ : 0 < ℓ)
    (y : Wkp (volume : Measure ℝ) ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2) : Continuous (intervalVal hℓ y) :=
  (W1p.intervalRepresentativeL hℓ (Wkp.lowerOrder 1 y)).continuous.comp continuous_projIcc

theorem continuous_intervalDeriv (hℓ : 0 < ℓ)
    (y : Wkp (volume : Measure ℝ) ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2) : Continuous (intervalDeriv hℓ y) :=
  (Wkp.derivIntervalRepresentativeL hℓ y).continuous.comp continuous_projIcc

theorem value_ae_eq_intervalVal (hℓ : 0 < ℓ)
    (y : Wkp (volume : Measure ℝ) ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2) :
    (Wkp.value 2 y : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 ℓ)] intervalVal hℓ y := by
  rw [← Wkp.value_lowerOrder_one y]
  exact W1p.value_ae_eq_intervalRepresentativeL hℓ (Wkp.lowerOrder 1 y)

theorem gradient_ae_eq_intervalDeriv (hℓ : 0 < ℓ)
    (y : Wkp (volume : Measure ℝ) ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2) :
    (W1p.gradient (Wkp.lowerOrder 1 y) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 ℓ)] intervalDeriv hℓ y :=
  Wkp.gradient_lowerOrder_ae_eq_derivIntervalRepresentativeL hℓ y

private lemma intervalIntegral_congr_ae_Ioo {s t : ℝ} (hs : s ∈ Icc 0 ℓ) (ht : t ∈ Icc 0 ℓ)
    {f g : ℝ → ℝ} (hfg : f =ᵐ[volume.restrict (Ioo 0 ℓ)] g) :
    ∫ r in s..t, f r = ∫ r in s..t, g r := by
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 hfg, volume.ae_ne 0, volume.ae_ne ℓ]
    with r hr h0 h1 hmem
  have hrIcc : r ∈ Icc 0 ℓ := uIoc_subset_uIcc.trans (uIcc_subset_Icc hs ht) hmem
  exact hr ⟨lt_of_le_of_ne hrIcc.1 (Ne.symm h0), lt_of_le_of_ne hrIcc.2 h1⟩

/-- Fundamental theorem of calculus for `intervalVal` along $[0, \ell]$. -/
theorem integral_intervalDeriv_eq_intervalVal_sub (hℓ : 0 < ℓ)
    (y : Wkp (volume : Measure ℝ) ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2) {s t : ℝ} (hs : s ∈ Icc 0 ℓ)
    (ht : t ∈ Icc 0 ℓ) :
    ∫ r in s..t, intervalDeriv hℓ y r = intervalVal hℓ y t - intervalVal hℓ y s := by
  rw [← intervalIntegral_congr_ae_Ioo hs ht (gradient_ae_eq_intervalDeriv hℓ y),
    W1p.integral_gradient_eq_intervalRepresentativeL_sub hℓ (Wkp.lowerOrder 1 y) ⟨s, hs⟩ ⟨t, ht⟩]
  simp [intervalVal_def, projIcc_of_mem hℓ.le hs, projIcc_of_mem hℓ.le ht]

/-- Classical differentiability of `intervalVal hℓ y` within $[0, \ell]$ at $x \in [0, \ell]$. -/
theorem hasDerivWithinAt_intervalVal (hℓ : 0 < ℓ)
    (y : Wkp (volume : Measure ℝ) ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2) {x : ℝ} (hx : x ∈ Icc 0 ℓ) :
    HasDerivWithinAt (intervalVal hℓ y) (intervalDeriv hℓ y x) (Icc 0 ℓ) x := by
  have hc := continuous_intervalDeriv hℓ y
  have : Fact (x ∈ Icc 0 ℓ) := ⟨hx⟩
  have hprim : HasDerivWithinAt
      (fun t ↦ intervalVal hℓ y 0 + ∫ r in (0 : ℝ)..t, intervalDeriv hℓ y r)
      (intervalDeriv hℓ y x) (Icc 0 ℓ) x := by
    simpa using (intervalIntegral.integral_hasDerivWithinAt_right (hc.intervalIntegrable 0 x)
      (hc.stronglyMeasurableAtFilter volume (𝓝[Icc 0 ℓ] x))
      (hc.continuousOn x hx)).const_add (intervalVal hℓ y 0)
  refine hprim.congr (fun t ht ↦ ?_) ?_
  · linarith [integral_intervalDeriv_eq_intervalVal_sub hℓ y (left_mem_Icc.2 hℓ.le) ht]
  · linarith [integral_intervalDeriv_eq_intervalVal_sub hℓ y (left_mem_Icc.2 hℓ.le) hx]

/-- Fundamental theorem of calculus for `intervalDeriv` and `secondDeriv` along $[0, \ell]$. -/
theorem integral_secondDeriv_eq_intervalDeriv_sub (hℓ : 0 < ℓ)
    (y : Wkp (volume : Measure ℝ) ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2) {s t : ℝ} (hs : s ∈ Icc 0 ℓ)
    (ht : t ∈ Icc 0 ℓ) :
    ∫ r in s..t, secondDeriv ℓ y r = intervalDeriv hℓ y t - intervalDeriv hℓ y s := by
  have hae : (W1p.gradient (Wkp.derivW1pL 0 ℓ 2 y) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 ℓ)]
      secondDeriv ℓ y := Wkp.gradient_derivW1pL_ae y
  rw [← intervalIntegral_congr_ae_Ioo hs ht hae,
    W1p.integral_gradient_eq_intervalRepresentativeL_sub hℓ (Wkp.derivW1pL 0 ℓ 2 y) ⟨s, hs⟩ ⟨t, ht⟩,
    intervalDeriv_def, intervalDeriv_def, Wkp.derivIntervalRepresentativeL_def,
    projIcc_of_mem hℓ.le hs, projIcc_of_mem hℓ.le ht]

private lemma integrableOn_mul_continuousOn {a b : ℝ} {f g : ℝ → ℝ}
    (hf : IntegrableOn f (Ioo a b) volume) (hg : ContinuousOn g (Icc a b)) :
    IntegrableOn (fun x ↦ f x * g x) (Ioo a b) volume := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  exact hf.mul_bdd ((hg.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)
    ((ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ hC x (Ioo_subset_Icc_self hx))

private lemma eq_zero_on_Icc_of_coupled_integral_le {a b : ℝ} (hab : a < b) {A B w : ℝ → ℝ}
    (hA_cont : Continuous A) (hB_cont : Continuous B)
    (hA_nn : ∀ t, 0 ≤ A t) (hB_nn : ∀ t, 0 ≤ B t) (hw : IntegrableOn w (Ioo a b) volume)
    (hA_le : ∀ t ∈ Ioo a b, A t ≤ ∫ s in Ioo a t, B s)
    (hB_le : ∀ t ∈ Ioo a b, B t ≤ ∫ s in Ioo a t, |w s| * A s) :
    ∀ x ∈ Icc a b, A x = 0 := by
  let E : ℝ → ℝ := fun t ↦ A t + B t
  let W : ℝ → ℝ := fun s ↦ 1 + |w s|
  have hW : IntegrableOn W (Ioo a b) volume := (integrableOn_const (by simp)).add hw.abs
  have hE_cont : Continuous E := hA_cont.add hB_cont
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hE_cont.continuousOn (s := Icc a b)
  have hE_bdd : ∃ C, ∀ᵐ t ∂volume.restrict (Ioo a b), E t ≤ C :=
    ⟨M, (ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦
      (le_abs_self _).trans (by simpa using hM t (Ioo_subset_Icc_self ht))⟩
  have hineq : ∀ᵐ t ∂volume.restrict (Ioo a b), E t ≤ ∫ s in Ioo a t, W s * E s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hsub : Ioo a t ⊆ Ioo a b := Ioo_subset_Ioo_right ht.2.le
    have hiB : IntegrableOn B (Ioo a t) volume :=
      (hB_cont.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
    have hiwA := integrableOn_mul_continuousOn (hw.mono_set hsub).abs hA_cont.continuousOn
    have hiWE := integrableOn_mul_continuousOn (hW.mono_set hsub) hE_cont.continuousOn
    refine (add_le_add (hA_le t ht) (hB_le t ht)).trans (Eq.trans_le (integral_add hiB hiwA).symm
      (integral_mono_ae (hiB.add hiwA) hiWE (Eventually.of_forall fun s ↦ ?_)))
    dsimp [W, E]; nlinarith [abs_nonneg (w s), hA_nn s, hB_nn s]
  have hae0 := MeasureTheory.ae_eq_zero_of_ae_le_setIntegral
    (Eventually.of_forall fun t ↦ add_nonneg (hA_nn t) (hB_nn t)) hE_bdd hW hineq
  rw [restrict_Ioo_eq_restrict_Icc] at hae0
  have hEq0 := Measure.eqOn_Icc_of_ae_eq volume hab.ne hae0 hE_cont.continuousOn continuousOn_const
  exact fun x hx ↦ by have hx0 : A x + B x = 0 := hEq0 hx; linarith [hA_nn x, hB_nn x]

/-- **One-dimensional $W^{2,2}(0, \ell)$ Cauchy uniqueness with $L^1$ potential.**
If $y \in H^2(0, \ell)$ ($\ell > 0$) solves $y'' = w y$ a.e. on $(0, \ell)$ ($w \in L^1(0, \ell)$)
and $y(x_0) = y'(x_0) = 0$ at $x_0 \in [0, \ell]$, then $y = 0$ in $H^2(0, \ell)$. -/
theorem eq_zero_of_ae_secondDeriv_eq_mul_of_trace_eq_zero (hℓ : 0 < ℓ)
    {y : Wkp (volume : Measure ℝ) ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2} {w : ℝ → ℝ}
    (hw : IntegrableOn w (Ioo 0 ℓ) volume)
    (heq : (fun t ↦ secondDeriv ℓ y t) =ᵐ[volume.restrict (Ioo 0 ℓ)]
      fun t ↦ w t * intervalVal hℓ y t)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Icc 0 ℓ)
    (hy0 : intervalVal hℓ y x₀ = 0) (hd0 : intervalDeriv hℓ y x₀ = 0) : y = 0 := by
  have habs : ∀ᵐ t ∂volume.restrict (Ioo 0 ℓ),
      |secondDeriv ℓ y t| ≤ |w t| * |intervalVal hℓ y t| :=
    heq.mono fun t ht ↦ by dsimp only at ht; rw [ht, abs_mul]
  have hR : ∀ x ∈ Icc x₀ ℓ, intervalVal hℓ y x = 0 := by
    rcases hx₀.2.eq_or_lt with rfl | hlt
    · exact fun x hx ↦ le_antisymm hx.2 hx.1 ▸ hy0
    · have h0 := eq_zero_on_Icc_of_coupled_integral_le hlt
        (continuous_intervalVal hℓ y).abs (continuous_intervalDeriv hℓ y).abs
        (fun _ ↦ abs_nonneg _) (fun _ ↦ abs_nonneg _) (hw.mono_set (Ioo_subset_Ioo_left hx₀.1))
        (fun t ht ↦ by
          have hftc := integral_intervalDeriv_eq_intervalVal_sub hℓ y hx₀
            ⟨hx₀.1.trans ht.1.le, ht.2.le⟩
          rw [hy0, sub_zero, intervalIntegral.integral_of_le ht.1.le,
            integral_Ioc_eq_integral_Ioo] at hftc
          rw [← hftc]; exact MeasureTheory.abs_integral_le_integral_abs)
        (fun t ht ↦ by
          have hsub : Ioo x₀ t ⊆ Ioo 0 ℓ := Ioo_subset_Ioo hx₀.1 ht.2.le
          have hftc := integral_secondDeriv_eq_intervalDeriv_sub hℓ y hx₀
            ⟨hx₀.1.trans ht.1.le, ht.2.le⟩
          rw [hd0, sub_zero, intervalIntegral.integral_of_le ht.1.le,
            integral_Ioc_eq_integral_Ioo] at hftc
          rw [← hftc]
          exact MeasureTheory.abs_integral_le_integral_abs.trans (integral_mono_ae
            (((integrableOn_secondDeriv y).mono_set hsub).abs)
            (integrableOn_mul_continuousOn (hw.mono_set hsub).abs
              (continuous_intervalVal hℓ y).abs.continuousOn)
            (ae_mono (Measure.restrict_mono hsub le_rfl) habs)))
      exact fun x hx ↦ abs_eq_zero.mp (h0 x hx)
  have hL : ∀ x ∈ Icc 0 x₀, intervalVal hℓ y x = 0 := by
    rcases hx₀.1.eq_or_lt with h0eq | hpos
    · exact fun x hx ↦ le_antisymm hx.2 (h0eq ▸ hx.1) ▸ hy0
    · have hpres : MeasurePreserving (fun r : ℝ ↦ x₀ - r) volume volume :=
        volume.measurePreserving_sub_left x₀
      have hemb : MeasurableEmbedding (fun r : ℝ ↦ x₀ - r) :=
        ((Homeomorph.neg ℝ).trans (Homeomorph.addLeft x₀)).measurableEmbedding
      have hrefl_int : ∀ {g : ℝ → ℝ} {t : ℝ}, 0 ≤ t → t ≤ x₀ →
          IntegrableOn g (Ioo (x₀ - t) x₀) volume →
          IntegrableOn (fun s ↦ g (x₀ - s)) (Ioo 0 t) volume := fun {_} {t} _ _ hg ↦ by
        have hpre : (fun r : ℝ ↦ x₀ - r) ⁻¹' Ioo (x₀ - t) x₀ = Ioo 0 t := by
          ext r; simp only [mem_preimage, mem_Ioo]; constructor <;> intro ⟨h1, h2⟩ <;>
            exact ⟨by linarith, by linarith⟩
        have hr := (hpres.integrableOn_comp_preimage hemb).mpr hg
        rwa [hpre] at hr
      have habs_refl : ∀ᵐ s ∂volume.restrict (Ioo 0 x₀),
          |secondDeriv ℓ y (x₀ - s)| ≤ |w (x₀ - s)| * |intervalVal hℓ y (x₀ - s)| := by
        have hae0 := (ae_restrict_iff' measurableSet_Ioo).mp
          (ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_right hx₀.2) le_rfl) habs)
        rw [ae_restrict_iff' measurableSet_Ioo]
        filter_upwards [hpres.quasiMeasurePreserving.ae hae0] with s hs hsIoo
        exact hs ⟨by linarith [hsIoo.2], by linarith [hsIoo.1]⟩
      have hseg_le : ∀ {t : ℝ} (ht : 0 < t) (F f : ℝ → ℝ),
          F (x₀ - t) = -(∫ r in (x₀ - t)..x₀, f r) →
          |F (x₀ - t)| ≤ ∫ s in Ioo 0 t, |f (x₀ - s)| := fun {t} ht F f hF ↦ by
        have hc : (∫ s in (0 : ℝ)..t, |f (x₀ - s)|) = ∫ u in (x₀ - t)..(x₀ - 0), |f u| :=
          intervalIntegral.integral_comp_sub_left (fun u ↦ |f u|) x₀
        rw [sub_zero, intervalIntegral.integral_of_le ht.le, integral_Ioc_eq_integral_Ioo,
          intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo] at hc
        rw [hF, abs_neg, intervalIntegral.integral_of_le (by linarith),
          integral_Ioc_eq_integral_Ioo]
        exact MeasureTheory.abs_integral_le_integral_abs.trans_eq hc.symm
      let A : ℝ → ℝ := fun r ↦ |intervalVal hℓ y (x₀ - r)|
      let B : ℝ → ℝ := fun r ↦ |intervalDeriv hℓ y (x₀ - r)|
      have hA_cont : Continuous A :=
        ((continuous_intervalVal hℓ y).comp (continuous_const.sub continuous_id)).abs
      have hB_cont : Continuous B :=
        ((continuous_intervalDeriv hℓ y).comp (continuous_const.sub continuous_id)).abs
      have hw_refl := hrefl_int hpos.le le_rfl
        (by simpa [sub_self] using hw.mono_set (Ioo_subset_Ioo_right hx₀.2))
      have h0 := eq_zero_on_Icc_of_coupled_integral_le hpos hA_cont hB_cont
        (fun _ ↦ abs_nonneg _) (fun _ ↦ abs_nonneg _) hw_refl
        (fun t ht ↦ hseg_le ht.1 _ _ (by
          have hftc := integral_intervalDeriv_eq_intervalVal_sub hℓ y
            (s := x₀ - t) (t := x₀) ⟨by linarith [ht.2], by linarith [ht.1, hx₀.2]⟩ hx₀
          linarith [hftc, hy0]))
        (fun t ht ↦ by
          have hsub : Ioo 0 t ⊆ Ioo 0 x₀ := Ioo_subset_Ioo_right ht.2.le
          have hftc := integral_secondDeriv_eq_intervalDeriv_sub hℓ y
            (s := x₀ - t) (t := x₀) ⟨by linarith [ht.2], by linarith [ht.1, hx₀.2]⟩ hx₀
          exact (hseg_le ht.1 _ _ (by linarith [hftc, hd0])).trans (integral_mono_ae
            (hrefl_int ht.1.le ht.2.le (((integrableOn_secondDeriv y).mono_set
              (Ioo_subset_Ioo (by linarith [ht.2]) hx₀.2)).abs))
            (integrableOn_mul_continuousOn (hw_refl.mono_set hsub).abs hA_cont.continuousOn)
            (ae_mono (Measure.restrict_mono hsub le_rfl) habs_refl)))
      intro x hx
      have hx0 : intervalVal hℓ y (x₀ - (x₀ - x)) = 0 :=
        abs_eq_zero.mp (h0 (x₀ - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩)
      rwa [sub_sub_cancel] at hx0
  have hIcc : ∀ x ∈ Icc 0 ℓ, intervalVal hℓ y x = 0 := fun x hx ↦
    (le_total x x₀).elim (fun h ↦ hL x ⟨hx.1, h⟩) (fun h ↦ hR x ⟨h, hx.2⟩)
  apply Wkp.ext 2; apply Lp.ext
  rw [← Wkp.valueL_apply 2 0, map_zero]
  filter_upwards [value_ae_eq_intervalVal hℓ y, Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo 0 ℓ)),
    ae_restrict_mem measurableSet_Ioo] with t ht h0 htIoo
  rw [ht, hIcc t (Ioo_subset_Icc_self htIoo)]; exact h0.symm

/-- **Sturm--Liouville Cauchy uniqueness at $x = 0$** for $-y'' + q y = \lambda y$ a.e. on
$(0, \ell)$ with $q \in L^2(0, \ell)$. -/
theorem eq_zero_of_schrodinger_cauchy_zero (hℓ : 0 < ℓ)
    (q : Lp ℝ 2 (volume.restrict (Ioo 0 ℓ))) (lam : ℝ)
    {y : Wkp (volume : Measure ℝ) ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2}
    (heq : (fun t ↦ -secondDeriv ℓ y t + q t * intervalVal hℓ y t) =ᵐ[volume.restrict (Ioo 0 ℓ)]
      fun t ↦ lam * intervalVal hℓ y t)
    (hy0 : intervalVal hℓ y 0 = 0) (hd0 : intervalDeriv hℓ y 0 = 0) : y = 0 := by
  have : IsFiniteMeasure (volume.restrict (Ioo 0 ℓ)) := Real.isFiniteMeasure_restrict_Ioo 0 ℓ
  have hw : IntegrableOn (fun t ↦ q t - lam) (Ioo 0 ℓ) volume :=
    ((Lp.memLp q).integrable one_le_two).sub (integrableOn_const (by simp))
  exact eq_zero_of_ae_secondDeriv_eq_mul_of_trace_eq_zero hℓ hw
    (heq.mono fun t ht ↦ by dsimp only at ht ⊢; linarith) (left_mem_Icc.2 hℓ.le) hy0 hd0

/-- **Sturm--Liouville Cauchy uniqueness at $x = \ell$** for $-y'' + q y = \lambda y$ a.e. on
$(0, \ell)$ with $q \in L^2(0, \ell)$. -/
theorem eq_zero_of_schrodinger_cauchy_right (hℓ : 0 < ℓ)
    (q : Lp ℝ 2 (volume.restrict (Ioo 0 ℓ))) (lam : ℝ)
    {y : Wkp (volume : Measure ℝ) ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2}
    (heq : (fun t ↦ -secondDeriv ℓ y t + q t * intervalVal hℓ y t) =ᵐ[volume.restrict (Ioo 0 ℓ)]
      fun t ↦ lam * intervalVal hℓ y t)
    (hyℓ : intervalVal hℓ y ℓ = 0) (hdℓ : intervalDeriv hℓ y ℓ = 0) : y = 0 := by
  have : IsFiniteMeasure (volume.restrict (Ioo 0 ℓ)) := Real.isFiniteMeasure_restrict_Ioo 0 ℓ
  have hw : IntegrableOn (fun t ↦ q t - lam) (Ioo 0 ℓ) volume :=
    ((Lp.memLp q).integrable one_le_two).sub (integrableOn_const (by simp))
  exact eq_zero_of_ae_secondDeriv_eq_mul_of_trace_eq_zero hℓ hw
    (heq.mono fun t ht ↦ by dsimp only at ht ⊢; linarith) (right_mem_Icc.2 hℓ.le) hyℓ hdℓ

end IntervalH2

end TauCeti.Wkp

/-! ### 2. Ambient $H^2$ direct sum, operator domain $\mathcal{D}_0$, and integration by parts -/

namespace MetricGraph

section OperatorDomainDef

variable {V BEdge : Type*} (G : MetricGraph V BEdge Empty)

/-- Edgewise second-order real Sobolev space $H^2(0, \ell_e) = W^{2,2}(0, \ell_e)$ on edge `e`. -/
abbrev EdgeH2 (e : BEdge) : Type :=
  TauCeti.Wkp (volume : Measure ℝ) ⟨Ioo 0 (G.edgeLen e), isOpen_Ioo⟩ 2 2

/-- Ambient edgewise $H^2$ direct sum $\bigoplus_{e}^{\ell^2} H^2(0, \ell_e)$ on rayless `G`. -/
abbrev GraphH2 : Type _ := PiLp 2 G.EdgeH2

/-- Continuous linear forgetting map $\bigoplus_e H^2(0, \ell_e) \to \bigoplus_e H^1(0, \ell_e)$. -/
def graphH2ToH1 : G.GraphH2 →L[ℝ] G.GraphH1 :=
  (PiLp.continuousLinearEquiv 2 ℝ _).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun e ↦
      (TauCeti.Wkp.lowerOrderL 1).comp (PiLp.proj (p := 2) (𝕜 := ℝ) (β := G.EdgeH2) e))

lemma graphH2ToH1_def :
    G.graphH2ToH1 =
      (PiLp.continuousLinearEquiv 2 ℝ _).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun e ↦
          (TauCeti.Wkp.lowerOrderL 1).comp (PiLp.proj (p := 2) (𝕜 := ℝ) (β := G.EdgeH2) e)) := rfl

@[simp, grind =]
lemma graphH2ToH1_apply {G : MetricGraph V BEdge Empty} (U : G.GraphH2)
    (e : BEdge) : G.graphH2ToH1 U e = TauCeti.Wkp.lowerOrder 1 (U e) :=
  TauCeti.Wkp.lowerOrderL_apply 1 (U e)

theorem injective_graphH2ToH1 : Function.Injective G.graphH2ToH1 := by
  intro U₁ U₂ h; ext e
  have hv := congrArg TauCeti.W1p.value (congrArg (fun u : G.GraphH1 ↦ u e) h)
  rw [graphH2ToH1_apply, graphH2ToH1_apply, TauCeti.Wkp.value_lowerOrder_one,
    TauCeti.Wkp.value_lowerOrder_one] at hv
  exact TauCeti.Wkp.ext 2 hv

/-- Continuous linear map taking `U : G.GraphH2` to the continuous derivative on `[0, ℓ_e]`. -/
def edgeH2DerivMap (e : BEdge) : G.GraphH2 →L[ℝ] C(Icc 0 (G.edgeLen e), ℝ) :=
  (TauCeti.Wkp.derivIntervalRepresentativeL (G.edgeLen_pos e)).comp
    (PiLp.proj (p := 2) (𝕜 := ℝ) (β := G.EdgeH2) e)

/-- Pointwise continuous value representative of `U : G.GraphH2` on bounded edge `e`. -/
def edgeH2Val {G : MetricGraph V BEdge Empty} (U : G.GraphH2) (e : BEdge) (x : ℝ) : ℝ :=
  TauCeti.Wkp.intervalVal (G.edgeLen_pos e) (U e) x

lemma edgeH2Val_def {G : MetricGraph V BEdge Empty} (U : G.GraphH2) (e : BEdge) (x : ℝ) :
    edgeH2Val U e x = TauCeti.Wkp.intervalVal (G.edgeLen_pos e) (U e) x := rfl

/-- Pointwise continuous first-derivative representative of `U : G.GraphH2` on bounded edge `e`. -/
def edgeH2Deriv {G : MetricGraph V BEdge Empty} (U : G.GraphH2) (e : BEdge) (x : ℝ) : ℝ :=
  TauCeti.Wkp.intervalDeriv (G.edgeLen_pos e) (U e) x

lemma edgeH2Deriv_def {G : MetricGraph V BEdge Empty} (U : G.GraphH2) (e : BEdge) (x : ℝ) :
    edgeH2Deriv U e x = TauCeti.Wkp.intervalDeriv (G.edgeLen_pos e) (U e) x := rfl

/-- Scalar weak second derivative of `U : G.GraphH2` along bounded edge `e`. -/
def edgeH2SecondDeriv {G : MetricGraph V BEdge Empty} (U : G.GraphH2) (e : BEdge) (x : ℝ) : ℝ :=
  TauCeti.Wkp.secondDeriv (G.edgeLen e) (U e) x

lemma edgeH2SecondDeriv_def {G : MetricGraph V BEdge Empty} (U : G.GraphH2) (e : BEdge) (x : ℝ) :
    edgeH2SecondDeriv U e x = TauCeti.Wkp.secondDeriv (G.edgeLen e) (U e) x := rfl

/-- Inward half-edge normal derivative functional (`+U_e'(0)` on `.outEdge`, `-U_e'(ℓ_e)` on
`.inEdge`, counting self-loop ends separately). -/
def halfEdgeNormalDerivL {v : V} : G.IncidHalfEdge v → (G.GraphH2 →L[ℝ] ℝ)
  | .outEdge e _ =>
      (ContinuousMap.evalCLM ℝ ⟨0, left_mem_Icc.mpr (G.edgeLen_nonneg e)⟩).comp (G.edgeH2DerivMap e)
  | .inEdge e _ =>
      -((ContinuousMap.evalCLM ℝ ⟨G.edgeLen e, right_mem_Icc.mpr (G.edgeLen_nonneg e)⟩).comp
        (G.edgeH2DerivMap e))
  | .ray r _ => r.elim

@[simp, grind =]
lemma halfEdgeNormalDerivL_outEdge {G : MetricGraph V BEdge Empty} {v : V} (e : BEdge)
    (he : G.src e = v) (U : G.GraphH2) :
    G.halfEdgeNormalDerivL (.outEdge e he) U = edgeH2Deriv U e 0 := by
  simp [halfEdgeNormalDerivL, edgeH2Deriv, TauCeti.Wkp.intervalDeriv_def, edgeH2DerivMap,
    projIcc_left]

@[simp, grind =]
lemma halfEdgeNormalDerivL_inEdge {G : MetricGraph V BEdge Empty} {v : V} (e : BEdge)
    (he : G.tgt e = v) (U : G.GraphH2) :
    G.halfEdgeNormalDerivL (.inEdge e he) U = -edgeH2Deriv U e (G.edgeLen e) := by
  simp [halfEdgeNormalDerivL, edgeH2Deriv, TauCeti.Wkp.intervalDeriv_def, edgeH2DerivMap,
    projIcc_right]

/-- Continuous linear vertex-trace functional on `G.GraphH2` (`0` at isolated vertices). -/
def graphH2VertexTraceL (v : V) : G.GraphH2 →L[ℝ] ℝ :=
  @dite _ (Nonempty (G.IncidHalfEdge v)) (Classical.dec _)
    (fun h ↦ (G.halfEdgeTraceL (Classical.choice h)).comp G.graphH2ToH1) (fun _ ↦ 0)

/-- Common $q$-independent operator-domain submodule $\mathcal{D}_0(\Gamma) \le \bigoplus_e
H^2(0, \ell_e)$ cut out by `G.formDomainSubmodule D` and $\sum_{h \in \mathcal{H}(v)} \partial_h U =
\alpha(v) U(v)$ at every $v \notin D$. -/
def operatorDomainSubmodule [Fintype BEdge] (D : Set V) (α : V → ℝ) : Submodule ℝ G.GraphH2 :=
  (G.formDomainSubmodule D).comap G.graphH2ToH1.toLinearMap ⊓
    (⨅ (v : V) (_ : v ∉ D),
      LinearMap.ker (((@Finset.sum (G.IncidHalfEdge v) (G.GraphH2 →L[ℝ] ℝ) _
          (@Finset.univ _ (Fintype.ofFinite _)) (fun h ↦ G.halfEdgeNormalDerivL h)) -
        α v • G.graphH2VertexTraceL v : G.GraphH2 →L[ℝ] ℝ) : G.GraphH2 →ₗ[ℝ] ℝ))

lemma operatorDomainSubmodule_def [Fintype BEdge] (D : Set V) (α : V → ℝ) :
    G.operatorDomainSubmodule D α =
      (G.formDomainSubmodule D).comap G.graphH2ToH1.toLinearMap ⊓
        (⨅ (v : V) (_ : v ∉ D),
          LinearMap.ker (((@Finset.sum (G.IncidHalfEdge v) (G.GraphH2 →L[ℝ] ℝ) _
              (@Finset.univ _ (Fintype.ofFinite _)) (fun h ↦ G.halfEdgeNormalDerivL h)) -
            α v • G.graphH2VertexTraceL v : G.GraphH2 →L[ℝ] ℝ) : G.GraphH2 →ₗ[ℝ] ℝ)) := rfl

theorem isClosed_operatorDomainSubmodule [Fintype BEdge] (D : Set V) (α : V → ℝ) :
    IsClosed (G.operatorDomainSubmodule D α : Set G.GraphH2) := by
  rw [operatorDomainSubmodule_def, Submodule.coe_inf]
  refine IsClosed.inter ((G.isClosed_formDomainSubmodule D).preimage G.graphH2ToH1.continuous) ?_
  simp_rw [Submodule.coe_iInf]
  exact isClosed_iInter fun v ↦ isClosed_iInter fun _ ↦ ContinuousLinearMap.isClosed_ker _

/-- Common $q$-independent operator domain $\mathcal{D}_0(\Gamma)$ on `G`. -/
abbrev OperatorDomain [Fintype BEdge] (D : Set V) (α : V → ℝ) : Type _ :=
  G.operatorDomainSubmodule D α

instance instCompleteSpaceOperatorDomain [Fintype BEdge] (D : Set V) (α : V → ℝ) :
    CompleteSpace (G.OperatorDomain D α) :=
  (G.isClosed_operatorDomainSubmodule D α).completeSpace_coe

end OperatorDomainDef

private lemma memLp_two_mul_edgeRep {V BEdge : Type*} {G : MetricGraph V BEdge Empty} {D : Set V}
    (q : G.GraphL2) (u : G.FormDomain D) (e : BEdge) :
    MemLp (fun x ↦ q e x * FormDomain.edgeRep u e x) 2
      (volume.restrict (Ioo 0 (G.edgeLen e))) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (FormDomain.continuousOn_edgeRep u e)
  refine (Lp.memLp (q e)).of_le_mul (c := C) ((Lp.aestronglyMeasurable (q e)).mul
    ((FormDomain.continuousOn_edgeRep u e).mono Ioo_subset_Icc_self
      |>.aestronglyMeasurable measurableSet_Ioo)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  rw [norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hC x (Ioo_subset_Icc_self hx)) (norm_nonneg _)

private lemma vertexVal_eq_zero_of_not_nonempty {V BEdge : Type*} {G : MetricGraph V BEdge Empty}
    {D : Set V} (u : G.FormDomain D) {v : V} (h : ¬ Nonempty (G.IncidHalfEdge v)) :
    FormDomain.vertexVal u v = 0 := by
  have hclm : FormDomain.vertexValL (G := G) (D := D) v = 0 :=
    dite_eq_right_of_eq_false (eq_false h)
  rw [FormDomain.vertexVal_def, hclm, zero_apply]

namespace OperatorDomain

section BasicAPI

variable {V BEdge : Type*} [Fintype BEdge] {G : MetricGraph V BEdge Empty} {D : Set V} {α : V → ℝ}

/-- Continuous linear inclusion $\mathcal{D}_0(\Gamma) \to \mathcal{Q}_D(\Gamma)$. -/
def toFormDomain : G.OperatorDomain D α →L[ℝ] G.FormDomain D :=
  (G.graphH2ToH1.comp (G.operatorDomainSubmodule D α).subtypeL).codRestrict
    (G.formDomainSubmodule D) fun U ↦ U.property.1

@[simp, grind =]
lemma coe_toFormDomain (U : G.OperatorDomain D α) :
    (toFormDomain U : G.GraphH1) = G.graphH2ToH1 U.val := rfl

@[grind =]
lemma toFormDomain_apply_edge (U : G.OperatorDomain D α) (e : BEdge) :
    (toFormDomain U).val e = TauCeti.Wkp.lowerOrder 1 (U.val e) := G.graphH2ToH1_apply U.val e

theorem injective_toFormDomain :
    Function.Injective (toFormDomain (G := G) (D := D) (α := α)) := fun _ _ h ↦
  Subtype.ext (G.injective_graphH2ToH1 (congrArg Subtype.val h))

/-- Continuous linear $L^2$ inclusion $\mathcal{D}_0(\Gamma) \to L^2(\Gamma; \mathbb{R})$. -/
def toL2 : G.OperatorDomain D α →L[ℝ] G.GraphL2 := FormDomain.toL2.comp toFormDomain

@[simp, grind =]
lemma toL2_eq (U : G.OperatorDomain D α) : toL2 U = FormDomain.toL2 (toFormDomain U) := rfl

@[simp, grind =]
lemma edgeH2Val_eq_edgeRep (U : G.OperatorDomain D α) (e : BEdge) (x : ℝ) :
    edgeH2Val U.val e x = FormDomain.edgeRep (toFormDomain U) e x := by
  rw [FormDomain.edgeRep_def, FormDomain.edgeRepMap_apply, edgeH1RepMap_def,
    toFormDomain_apply_edge, edgeH2Val, TauCeti.Wkp.intervalVal_def]

omit [Fintype BEdge] in
lemma graphH2VertexTraceL_eq_vertexVal_of_mem {U : G.GraphH2}
    (hu : G.graphH2ToH1 U ∈ G.formDomainSubmodule D) (v : V) :
    G.graphH2VertexTraceL v U = FormDomain.vertexVal ⟨G.graphH2ToH1 U, hu⟩ v := by
  by_cases hne : Nonempty (G.IncidHalfEdge v)
  · rw [graphH2VertexTraceL, dite_eq_left_of_eq_true (eq_true hne),
      FormDomain.vertexVal_eq_halfEdgeTraceL ⟨G.graphH2ToH1 U, hu⟩ (Classical.choice hne)]; rfl
  · rw [graphH2VertexTraceL, dite_eq_right_of_eq_false (eq_false hne),
      vertexVal_eq_zero_of_not_nonempty _ hne, zero_apply]

/-- Membership characterization for `G.operatorDomainSubmodule D α`. -/
theorem mem_operatorDomainSubmodule_iff {U : G.GraphH2} :
    U ∈ G.operatorDomainSubmodule D α ↔
      ∃ hu : G.graphH2ToH1 U ∈ G.formDomainSubmodule D,
        ∀ v ∉ D, ∀ [Fintype (G.IncidHalfEdge v)],
          (∑ h : G.IncidHalfEdge v, G.halfEdgeNormalDerivL h U) =
            α v * FormDomain.vertexVal ⟨G.graphH2ToH1 U, hu⟩ v := by
  rw [operatorDomainSubmodule_def, Submodule.mem_inf]
  refine ⟨fun ⟨hu, hker⟩ ↦ ⟨hu, fun v hv _ ↦ ?_⟩, fun ⟨hu, hrob⟩ ↦ ⟨hu, ?_⟩⟩
  · simp only [Submodule.mem_iInf, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, sub_apply,
      FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul, sub_eq_zero] at hker
    have h1 := hker v hv
    rwa [show Fintype.ofFinite (G.IncidHalfEdge v) = ‹Fintype (G.IncidHalfEdge v)› from
      Subsingleton.elim _ _, graphH2VertexTraceL_eq_vertexVal_of_mem hu v] at h1
  · simp only [Submodule.mem_iInf, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, sub_apply,
      FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul, sub_eq_zero]
    intro v hv; let _ := Fintype.ofFinite (G.IncidHalfEdge v)
    rw [graphH2VertexTraceL_eq_vertexVal_of_mem hu v]; exact hrob v hv

/-- **Kirchhoff--Robin $\delta$-vertex law** for `U : G.OperatorDomain D α` at `v ∉ D`. -/
theorem sum_halfEdgeNormalDerivL_eq (U : G.OperatorDomain D α) {v : V} (hv : v ∉ D)
    [Fintype (G.IncidHalfEdge v)] :
    (∑ h : G.IncidHalfEdge v, G.halfEdgeNormalDerivL h U.val) =
      α v * FormDomain.vertexVal (toFormDomain U) v :=
  (mem_operatorDomainSubmodule_iff.mp U.property).2 v hv

theorem memLp_schrodingerAction (q : G.GraphL2) (U : G.OperatorDomain D α) (e : BEdge) :
    MemLp (fun x ↦ -edgeH2SecondDeriv U.val e x + q e x * edgeH2Val U.val e x) 2
      (volume.restrict (Ioo 0 (G.edgeLen e))) :=
  (TauCeti.Wkp.memLp_secondDeriv (U.val e)).neg.add
    (by simpa only [edgeH2Val_eq_edgeRep] using memLp_two_mul_edgeRep q (toFormDomain U) e)

/-- Strong $L^2$ differential action $\mathcal{L}(q) U \in L^2(\Gamma; \mathbb{R})$ defined
edgewise by $-U_e'' + q_e U_e$ for $q \in G.GraphL2$ and $U \in G.OperatorDomain D \alpha$. -/
def schrodingerAction (q : G.GraphL2) (U : G.OperatorDomain D α) : G.GraphL2 :=
  WithLp.toLp 2 fun e ↦ (memLp_schrodingerAction q U e).toLp _

/-- Almost everywhere on `(0, ℓ_e)`, `schrodingerAction q U e` equals `-U_e'' + q_e U_e`. -/
theorem schrodingerAction_ae_eq (q : G.GraphL2) (U : G.OperatorDomain D α) (e : BEdge) :
    (schrodingerAction q U e : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 (G.edgeLen e))]
      fun x ↦ -edgeH2SecondDeriv U.val e x + q e x * edgeH2Val U.val e x := by
  dsimp only [schrodingerAction]; exact (memLp_schrodingerAction q U e).coeFn_toLp

private lemma sum_edge_boundary_eq_neg_sum_vertices [Finite V]
    (U : G.GraphH2) (w : G.FormDomain D) :
    let _ := Fintype.ofFinite V
    (∑ e : BEdge, (edgeH2Deriv U e (G.edgeLen e) * FormDomain.vertexVal w (G.tgt e) -
        edgeH2Deriv U e 0 * FormDomain.vertexVal w (G.src e))) =
      -∑ v : V, (FormDomain.vertexVal w v *
        @Finset.sum (G.IncidHalfEdge v) ℝ _ (@Finset.univ _ (Fintype.ofFinite _))
          fun h ↦ G.halfEdgeNormalDerivL h U) := by
  classical
  let _ := Fintype.ofFinite V
  have hv_sum (v : V) :
      (@Finset.sum (G.IncidHalfEdge v) ℝ _ (@Finset.univ _ (Fintype.ofFinite _))
        fun h ↦ G.halfEdgeNormalDerivL h U) =
      (∑ e ∈ Finset.univ.filter (fun e ↦ G.src e = v), edgeH2Deriv U e 0) -
        (∑ e ∈ Finset.univ.filter (fun e ↦ G.tgt e = v), edgeH2Deriv U e (G.edgeLen e)) := by
    let _ : Fintype (G.IncidHalfEdge v) := Fintype.ofFinite _
    rw [← Equiv.sum_comp (G.incidHalfEdgeEquivSum v).symm, Fintype.sum_sum_type,
      Fintype.sum_sum_type, Finset.sum_eq_zero fun x : {r : Empty // G.rayOrigin r = v} ↦ fun _ ↦
        x.val.elim, add_zero]
    have h1 : (∑ x : {e : BEdge // G.src e = v},
        G.halfEdgeNormalDerivL ((G.incidHalfEdgeEquivSum v).symm (.inl x)) U) =
        ∑ e ∈ Finset.univ.filter (fun e ↦ G.src e = v), edgeH2Deriv U e 0 := by
      simp only [incidHalfEdgeEquivSum_symm_inl, halfEdgeNormalDerivL_outEdge]
      exact (Finset.sum_subtype (Finset.univ.filter fun e ↦ G.src e = v)
        (fun _ ↦ by simp) (fun e ↦ edgeH2Deriv U e 0)).symm
    have h2 : (∑ x : {e : BEdge // G.tgt e = v},
        G.halfEdgeNormalDerivL ((G.incidHalfEdgeEquivSum v).symm (.inr (.inl x))) U) =
        -∑ e ∈ Finset.univ.filter (fun e ↦ G.tgt e = v), edgeH2Deriv U e (G.edgeLen e) := by
      simp only [incidHalfEdgeEquivSum_symm_inr_inl, halfEdgeNormalDerivL_inEdge,
        Finset.sum_neg_distrib]
      exact neg_inj.mpr (Finset.sum_subtype (Finset.univ.filter fun e ↦ G.tgt e = v)
        (fun _ ↦ by simp) (fun e ↦ edgeH2Deriv U e (G.edgeLen e))).symm
    rw [h1, h2, sub_eq_add_neg]
  have hfib (ep : BEdge → V) (val : BEdge → ℝ) :
      (∑ v : V, FormDomain.vertexVal w v * ∑ e ∈ Finset.univ.filter (fun e ↦ ep e = v), val e) =
        ∑ e : BEdge, val e * FormDomain.vertexVal w (ep e) := by
    simp_rw [Finset.mul_sum]
    refine (Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun e he ↦ ?_).trans
      ((Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _).trans
        (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _))
    rw [(Finset.mem_filter.mp he).2]
  simp_rw [hv_sum, mul_sub, Finset.sum_sub_distrib]
  rw [hfib G.src (fun e ↦ edgeH2Deriv U e 0), hfib G.tgt (fun e ↦ edgeH2Deriv U e (G.edgeLen e))]
  ring

private lemma schrodingerForm_eq_sum_secondDeriv_add_vertices [Fintype V] [DecidablePred (· ∈ D)]
    (α : V → ℝ) (q : G.GraphL2) {u : G.FormDomain D} {U : G.GraphH2}
    (hU : G.graphH2ToH1 U = u.val) (w : G.FormDomain D) :
    G.schrodingerForm D α q u w =
      (∑ e : BEdge, ∫ x in Ioo 0 (G.edgeLen e),
          (-edgeH2SecondDeriv U e x + q e x * FormDomain.edgeRep u e x) *
            FormDomain.edgeRep w e x) +
        ((∑ v ∈ Finset.univ.filter (· ∉ D),
            α v * FormDomain.vertexVal u v * FormDomain.vertexVal w v) -
          ∑ v : V, FormDomain.vertexVal w v *
            @Finset.sum (G.IncidHalfEdge v) ℝ _ (@Finset.univ _ (Fintype.ofFinite _))
              fun h ↦ G.halfEdgeNormalDerivL h U) := by
  have hedge (e : BEdge) :
      ∫ x in Ioo 0 (G.edgeLen e), FormDomain.toDerivL2 u e x * FormDomain.toDerivL2 w e x =
        (edgeH2Deriv U e (G.edgeLen e) * FormDomain.vertexVal w (G.tgt e) -
          edgeH2Deriv U e 0 * FormDomain.vertexVal w (G.src e)) +
        ∫ x in Ioo 0 (G.edgeLen e), -edgeH2SecondDeriv U e x * FormDomain.edgeRep w e x := by
    have hlen := G.edgeLen_pos e
    have hue : u.val e = TauCeti.Wkp.lowerOrder 1 (U e) := by
      simpa only [graphH2ToH1_apply] using (congrArg (fun f : G.GraphH1 ↦ f e) hU).symm
    let dU : G.EdgeH1 e := TauCeti.Wkp.derivW1pL 0 (G.edgeLen e) 2 (U e)
    have hibp := TauCeti.W1p.integral_intervalRepresentativeL_mul_gradient_eq_sub hlen dU (w.val e)
    rw [intervalIntegral.integral_of_le hlen.le, integral_Ioc_eq_integral_Ioo,
      intervalIntegral.integral_of_le hlen.le, integral_Ioc_eq_integral_Ioo] at hibp
    have hL : ∫ x in Ioo 0 (G.edgeLen e), FormDomain.toDerivL2 u e x * FormDomain.toDerivL2 w e x =
        ∫ t in Ioo 0 (G.edgeLen e),
          TauCeti.W1p.intervalRepresentativeL hlen dU (projIcc 0 (G.edgeLen e) hlen.le t) *
            (TauCeti.W1p.gradient (w.val e) : ℝ → ℝ) t := by
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [TauCeti.Wkp.gradient_ae_eq_intervalDeriv hlen (U e)] with t ht
      rw [FormDomain.toDerivL2_apply u e, hue, ht, FormDomain.toDerivL2_apply w e,
        TauCeti.Wkp.intervalDeriv_def, TauCeti.Wkp.derivIntervalRepresentativeL_def]
    have hR : ∫ t in Ioo 0 (G.edgeLen e), (TauCeti.W1p.gradient dU : ℝ → ℝ) t *
          TauCeti.W1p.intervalRepresentativeL hlen (w.val e) (projIcc 0 (G.edgeLen e) hlen.le t) =
        ∫ x in Ioo 0 (G.edgeLen e), edgeH2SecondDeriv U e x * FormDomain.edgeRep w e x := by
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [TauCeti.Wkp.gradient_derivW1pL_ae (U e)] with t ht
      rw [ht, FormDomain.edgeRep_def, FormDomain.edgeRepMap_apply, edgeH1RepMap_def]; rfl
    have hdU_r : (TauCeti.W1p.intervalTraceL hlen dU).2 = edgeH2Deriv U e (G.edgeLen e) := by
      rw [TauCeti.W1p.intervalTraceL_apply, edgeH2Deriv, TauCeti.Wkp.intervalDeriv_def,
        TauCeti.Wkp.derivIntervalRepresentativeL_def, projIcc_right]
    have hdU_l : (TauCeti.W1p.intervalTraceL hlen dU).1 = edgeH2Deriv U e 0 := by
      rw [TauCeti.W1p.intervalTraceL_apply, edgeH2Deriv, TauCeti.Wkp.intervalDeriv_def,
        TauCeti.Wkp.derivIntervalRepresentativeL_def, projIcc_left]
    have hw_r : (TauCeti.W1p.intervalTraceL hlen (w.val e)).2 =
        FormDomain.vertexVal w (G.tgt e) := by
      rw [TauCeti.W1p.intervalTraceL_apply, ← FormDomain.edgeRep_at_edgeLen w e,
        FormDomain.edgeRep_def, FormDomain.edgeRepMap_apply, edgeH1RepMap_def, projIcc_right]
    have hw_l : (TauCeti.W1p.intervalTraceL hlen (w.val e)).1 =
        FormDomain.vertexVal w (G.src e) := by
      rw [TauCeti.W1p.intervalTraceL_apply, ← FormDomain.edgeRep_at_zero w e,
        FormDomain.edgeRep_def, FormDomain.edgeRepMap_apply, edgeH1RepMap_def, projIcc_left]
    have hneg : ∫ x in Ioo 0 (G.edgeLen e), -edgeH2SecondDeriv U e x * FormDomain.edgeRep w e x =
        -∫ x in Ioo 0 (G.edgeLen e), edgeH2SecondDeriv U e x * FormDomain.edgeRep w e x := by
      simp_rw [neg_mul]; exact integral_neg _
    rw [hL, hibp, hdU_r, hdU_l, hw_r, hw_l, hR, hneg]; ring
  have hq_merge : (∑ e : BEdge, ∫ x in Ioo 0 (G.edgeLen e),
        -edgeH2SecondDeriv U e x * FormDomain.edgeRep w e x) +
      (∑ e : BEdge, ∫ x in Ioo 0 (G.edgeLen e),
        q e x * FormDomain.edgeRep u e x * FormDomain.edgeRep w e x) =
      ∑ e : BEdge, ∫ x in Ioo 0 (G.edgeLen e),
        (-edgeH2SecondDeriv U e x + q e x * FormDomain.edgeRep u e x) *
          FormDomain.edgeRep w e x := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun e _ ↦ ?_
    obtain ⟨Cw, hCw⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (FormDomain.continuousOn_edgeRep w e)
    have hi1 : IntegrableOn (fun x ↦ -edgeH2SecondDeriv U e x * FormDomain.edgeRep w e x)
        (Ioo 0 (G.edgeLen e)) volume :=
      (TauCeti.Wkp.integrableOn_secondDeriv (U e)).neg.mul_bdd
        ((FormDomain.continuousOn_edgeRep w e).mono Ioo_subset_Icc_self
          |>.aestronglyMeasurable measurableSet_Ioo)
        ((ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ hCw x (Ioo_subset_Icc_self hx))
    rw [← integral_add hi1 (integrableOn_mul_edgeRep_mul_edgeRep q u w e)]
    exact MeasureTheory.integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
  have hform := G.schrodingerForm_apply D α q u w
  have hbnd := sum_edge_boundary_eq_neg_sum_vertices U w
  dsimp only at hbnd; rw [show Fintype.ofFinite V = ‹Fintype V› from Subsingleton.elim _ _] at hbnd
  rw [G.inner_graphL2_eq_sum, Finset.sum_congr rfl fun e _ ↦ hedge e, Finset.sum_add_distrib,
    hbnd] at hform
  linarith [hform, hq_merge]

/-- **Integration by parts on $\mathcal{D}_0(\Gamma)$**: for $U \in G.OperatorDomain D \alpha$ and
$w \in G.FormDomain D$, `G.schrodingerForm D α q (toFormDomain U) w = ⟪ℒ(q) U, J w⟫_ℝ`. -/
theorem schrodingerForm_eq_inner [Finite V] (q : G.GraphL2) (U : G.OperatorDomain D α)
    (w : G.FormDomain D) :
    G.schrodingerForm D α q (toFormDomain U) w = ⟪schrodingerAction q U, FormDomain.toL2 w⟫_ℝ := by
  classical
  let _ := Fintype.ofFinite V
  have hibp := schrodingerForm_eq_sum_secondDeriv_add_vertices α q (U := U.val)
    (u := toFormDomain U) rfl w
  have hvert : (∑ v ∈ Finset.univ.filter (· ∉ D),
        α v * FormDomain.vertexVal (toFormDomain U) v * FormDomain.vertexVal w v) -
      (∑ v : V, FormDomain.vertexVal w v *
        @Finset.sum (G.IncidHalfEdge v) ℝ _ (@Finset.univ _ (Fintype.ofFinite _))
          fun h ↦ G.halfEdgeNormalDerivL h U.val) = 0 := by
    rw [sub_eq_zero]; symm
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∉ D)]
    have hD0 : (∑ v ∈ Finset.univ.filter (fun v ↦ ¬v ∉ D), FormDomain.vertexVal w v *
        @Finset.sum (G.IncidHalfEdge v) ℝ _ (@Finset.univ _ (Fintype.ofFinite _))
          fun h ↦ G.halfEdgeNormalDerivL h U.val) = 0 :=
      Finset.sum_eq_zero fun v hv ↦ by
        rw [FormDomain.vertexVal_eq_zero_of_mem w (not_not.mp (Finset.mem_filter.mp hv).2),
          zero_mul]
    rw [hD0, add_zero]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    let _ : Fintype (G.IncidHalfEdge v) := Fintype.ofFinite _
    rw [sum_halfEdgeNormalDerivL_eq U (Finset.mem_filter.mp hv).2]; ring
  rw [hibp, hvert, add_zero, G.inner_graphL2_eq_sum]
  refine Finset.sum_congr rfl fun e _ ↦ MeasureTheory.integral_congr_ae ?_
  filter_upwards [schrodingerAction_ae_eq q U e, FormDomain.toL2_ae_eq_edgeRep w e] with x h1 h2
  rw [h1, h2, edgeH2Val_eq_edgeRep]

end BasicAPI

end OperatorDomain

/-! ### 3. Elliptic $W^{2,2}$ regularity of weak solutions and eigenfunctions -/

section EllipticRegularity

private lemma halfEdgeTraceL_single_ofTestFunction_eq_zero {V BEdge : Type*}
    [DecidableEq BEdge] {G : MetricGraph V BEdge Empty} (e : BEdge)
    (φ : 𝓓((⟨Ioo 0 (G.edgeLen e), isOpen_Ioo⟩ : Opens ℝ), ℝ)) (v : V) (h : G.IncidHalfEdge v) :
    G.halfEdgeTraceL h
      (PiLp.single 2 e (TauCeti.W1p.ofTestFunctionₗ volume ⟨Ioo 0 (G.edgeLen e), isOpen_Ioo⟩ 2 φ)) =
        0 := by
  have htr0 := TauCeti.W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule (p := 2) (G.edgeLen_pos e)
    (TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule (p := 2) φ)
  rw [TauCeti.W1p.intervalTraceL_apply] at htr0
  cases h with
  | outEdge e' _ =>
    rw [halfEdgeTraceL_outEdge]
    by_cases heq : e' = e
    · subst heq; simpa [edgeH1RepMap_def] using congrArg Prod.fst htr0
    · simp [heq]
  | inEdge e' _ =>
    rw [halfEdgeTraceL_inEdge]
    by_cases heq : e' = e
    · subst heq; simpa [edgeH1RepMap_def] using congrArg Prod.snd htr0
    · simp [heq]
  | ray r _ => exact r.elim

private def singleEdgeTestForm {V BEdge : Type*} {G : MetricGraph V BEdge Empty}
    (D : Set V) (e : BEdge)
    (φ : 𝓓((⟨Ioo 0 (G.edgeLen e), isOpen_Ioo⟩ : Opens ℝ), ℝ)) : G.FormDomain D := by
  classical
  refine ⟨PiLp.single 2 e
      (TauCeti.W1p.ofTestFunctionₗ volume ⟨Ioo 0 (G.edgeLen e), isOpen_Ioo⟩ 2 φ),
    G.mem_formDomainSubmodule_iff.mpr ⟨fun v h₁ h₂ ↦ ?_, fun v _ h ↦ ?_⟩⟩
  · rw [halfEdgeTraceL_single_ofTestFunction_eq_zero e φ v h₁,
      halfEdgeTraceL_single_ofTestFunction_eq_zero e φ v h₂]
  · exact halfEdgeTraceL_single_ofTestFunction_eq_zero e φ v h

private lemma vertexVal_singleEdgeTestForm {V BEdge : Type*}
    {G : MetricGraph V BEdge Empty} (D : Set V) (e : BEdge)
    (φ : 𝓓((⟨Ioo 0 (G.edgeLen e), isOpen_Ioo⟩ : Opens ℝ), ℝ)) (v : V) :
    FormDomain.vertexVal (singleEdgeTestForm D e φ) v = 0 := by
  classical
  by_cases hinc : Nonempty (G.IncidHalfEdge v)
  · obtain ⟨h⟩ := hinc
    exact (FormDomain.vertexVal_eq_halfEdgeTraceL _ h).trans
      (halfEdgeTraceL_single_ofTestFunction_eq_zero e φ v h)
  · exact vertexVal_eq_zero_of_not_nonempty _ hinc

private def vertexKroneckerH1 {V BEdge : Type*} (G : MetricGraph V BEdge Empty) (v₀ : V) :
    G.GraphH1 :=
  WithLp.toLp 2 fun e ↦ TauCeti.W1p.intervalLiftL (p := 2) 0 (G.edgeLen e)
    (@ite _ (G.src e = v₀) (Classical.dec _) 1 0, @ite _ (G.tgt e = v₀) (Classical.dec _) 1 0)

private lemma halfEdgeTraceL_vertexKroneckerH1 {V BEdge : Type*} {G : MetricGraph V BEdge Empty}
    (v₀ v : V) (h : G.IncidHalfEdge v) :
    G.halfEdgeTraceL h (vertexKroneckerH1 G v₀) = @ite _ (v = v₀) (Classical.dec _) 1 0 := by
  cases h with
  | outEdge e he =>
    have ht := congrArg Prod.fst (TauCeti.W1p.intervalTraceL_intervalLiftL (p := 2)
      (G.edgeLen_pos e) (@ite _ (G.src e = v₀) (Classical.dec _) 1 0,
        @ite _ (G.tgt e = v₀) (Classical.dec _) 1 0))
    rw [TauCeti.W1p.intervalTraceL_apply] at ht
    exact (halfEdgeTraceL_outEdge e he _).trans (by rw [edgeH1RepMap_def]; subst he; exact ht)
  | inEdge e he =>
    have ht := congrArg Prod.snd (TauCeti.W1p.intervalTraceL_intervalLiftL (p := 2)
      (G.edgeLen_pos e) (@ite _ (G.src e = v₀) (Classical.dec _) 1 0,
        @ite _ (G.tgt e = v₀) (Classical.dec _) 1 0))
    rw [TauCeti.W1p.intervalTraceL_apply] at ht
    exact (halfEdgeTraceL_inEdge e he _).trans (by rw [edgeH1RepMap_def]; subst he; exact ht)
  | ray r _ => exact r.elim

private def vertexKroneckerForm {V BEdge : Type*} {G : MetricGraph V BEdge Empty} {D : Set V}
    {v₀ : V} (hv₀ : v₀ ∉ D) : G.FormDomain D :=
  ⟨vertexKroneckerH1 G v₀, G.mem_formDomainSubmodule_iff.mpr
    ⟨fun v h₁ h₂ ↦ by
      rw [halfEdgeTraceL_vertexKroneckerH1 v₀ v h₁, halfEdgeTraceL_vertexKroneckerH1 v₀ v h₂],
     fun v hv h ↦ (halfEdgeTraceL_vertexKroneckerH1 v₀ v h).trans
      (@ite_eq_right_iff _ _ (Classical.dec _) 1 0 |>.mpr fun heq ↦ (hv₀ (heq ▸ hv)).elim)⟩⟩

private lemma vertexVal_vertexKroneckerForm {V BEdge : Type*} {G : MetricGraph V BEdge Empty}
    {D : Set V} {v₀ : V} (hv₀ : v₀ ∉ D) (v : V) (hinc : Nonempty (G.IncidHalfEdge v₀)) :
    FormDomain.vertexVal (vertexKroneckerForm (G := G) hv₀) v =
      @ite _ (v = v₀) (Classical.dec _) 1 0 := by
  by_cases hv : v = v₀
  · subst hv; obtain ⟨h⟩ := hinc
    exact (FormDomain.vertexVal_eq_halfEdgeTraceL _ h).trans
      (halfEdgeTraceL_vertexKroneckerH1 v v h)
  · by_cases hne : Nonempty (G.IncidHalfEdge v)
    · obtain ⟨h⟩ := hne
      exact (FormDomain.vertexVal_eq_halfEdgeTraceL _ h).trans
        (halfEdgeTraceL_vertexKroneckerH1 v₀ v h)
    · rw [vertexVal_eq_zero_of_not_nonempty _ hne,
        @ite_eq_right_iff _ _ (Classical.dec _) 1 0 |>.mpr fun h ↦ (hv h).elim]

variable {V BEdge : Type*} [Fintype BEdge]

/-- **Interior and vertex $W^{2,2}$ elliptic regularity for weak Schrödinger solutions.**
Every weak solution $u \in G.FormDomain D$ of `∀ w, G.schrodingerForm D α q u w = ⟪f, J w⟫_ℝ`
lifts to a unique $U \in G.OperatorDomain D \alpha$ with `toFormDomain U = u` and
`schrodingerAction q U = f`. -/
theorem existsUnique_operatorDomain_of_schrodingerForm_eq_inner [Finite V]
    (G : MetricGraph V BEdge Empty) (D : Set V) (α : V → ℝ) (q f : G.GraphL2)
    {u : G.FormDomain D}
    (hu : ∀ w : G.FormDomain D, G.schrodingerForm D α q u w = ⟪f, FormDomain.toL2 w⟫_ℝ) :
    ∃! U : G.OperatorDomain D α,
      OperatorDomain.toFormDomain U = u ∧ OperatorDomain.schrodingerAction q U = f := by
  classical
  let _ := Fintype.ofFinite V
  have hedge_H2 : ∀ e : BEdge, ∃ y : G.EdgeH2 e,
      TauCeti.Wkp.lowerOrder 1 y = u.val e ∧
      (fun x ↦ TauCeti.Wkp.secondDeriv (G.edgeLen e) y x) =ᵐ[volume.restrict (Ioo 0 (G.edgeLen e))]
        fun x ↦ q e x * FormDomain.edgeRep u e x - f e x := fun e ↦ by
    let Ω : Opens ℝ := ⟨Ioo 0 (G.edgeLen e), isOpen_Ioo⟩
    let rhs : ℝ → ℝ := fun x ↦ q e x * FormDomain.edgeRep u e x - f e x
    have hrhs_memLp : MemLp rhs 2 (volume.restrict (Ioo 0 (G.edgeLen e))) :=
      (memLp_two_mul_edgeRep q u e).sub (Lp.memLp (f e))
    have : IsFiniteMeasure (volume.restrict (Ioo 0 (G.edgeLen e))) :=
      Real.isFiniteMeasure_restrict_Ioo 0 (G.edgeLen e)
    have hd₁ : TauCeti.HasWeakLineDerivOn volume Ω (TauCeti.W1p.value (u.val e))
        (FormDomain.toDerivL2 u e) 1 := by
      simpa [FormDomain.toDerivL2_apply] using
        (TauCeti.W1p.hasWeakFDerivOn (u.val e)).hasWeakLineDerivOn 1
    have hd₂ : TauCeti.HasWeakLineDerivOn volume Ω (FormDomain.toDerivL2 u e) rhs 1 := by
      rw [TauCeti.hasWeakLineDerivOn_iff_testFunction]
      have hloc1 : IntegrableOn (FormDomain.toDerivL2 u e) (Ioo 0 (G.edgeLen e)) volume :=
        (Lp.memLp (FormDomain.toDerivL2 u e)).integrable one_le_two
      have hloc2 : IntegrableOn rhs (Ioo 0 (G.edgeLen e)) volume :=
        hrhs_memLp.integrable one_le_two
      refine ⟨inferInstance, hloc1.locallyIntegrableOn, hloc2.locallyIntegrableOn, fun φ ↦ ?_⟩
      let w : G.FormDomain D := singleEdgeTestForm D e φ
      have htest := hu w
      rw [G.schrodingerForm_apply D α q u w, G.inner_graphL2_eq_sum (FormDomain.toDerivL2 u)
        (FormDomain.toDerivL2 w), G.inner_graphL2_eq_sum f (FormDomain.toL2 w)] at htest
      have hw_other : ∀ e' ≠ e, w.val e' = 0 := fun e' hne ↦ by simp [w, singleEdgeTestForm, hne]
      have hw_e : w.val e = TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ := PiLp.single_eq_same 2 e _
      have hzero_int : ∀ {e' : BEdge} (g : ℝ → ℝ)
          (z : Lp ℝ 2 (volume.restrict (Ioo 0 (G.edgeLen e')))), z = 0 →
          ∫ x in Ioo 0 (G.edgeLen e'), g x * z x = 0 := fun {e'} g z hz ↦ by
        subst hz
        have hcongr : ∫ x in Ioo 0 (G.edgeLen e'),
            g x * (0 : Lp ℝ 2 (volume.restrict (Ioo 0 (G.edgeLen e')))) x =
            ∫ _ in Ioo 0 (G.edgeLen e'), (0 : ℝ) := by
          refine MeasureTheory.integral_congr_ae ?_
          filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo 0 (G.edgeLen e')))] with x hx
          rw [hx, Pi.zero_apply, mul_zero]
        rw [hcongr, MeasureTheory.integral_zero]
      have hsum_d : (∑ e' : BEdge, ∫ x in Ioo 0 (G.edgeLen e'),
          FormDomain.toDerivL2 u e' x * FormDomain.toDerivL2 w e' x) =
          ∫ x in Ioo 0 (G.edgeLen e),
            FormDomain.toDerivL2 u e x * FormDomain.toDerivL2 w e x :=
        Finset.sum_eq_single e (fun e' _ hne ↦ hzero_int _ _
          (by rw [FormDomain.toDerivL2_apply, hw_other e' hne, map_zero]))
          (fun h ↦ (h (Finset.mem_univ e)).elim)
      have hsum_q : (∑ e' : BEdge, ∫ x in Ioo 0 (G.edgeLen e'),
          q e' x * FormDomain.edgeRep u e' x * FormDomain.edgeRep w e' x) =
          ∫ x in Ioo 0 (G.edgeLen e),
            q e x * FormDomain.edgeRep u e x * FormDomain.edgeRep w e x :=
        Finset.sum_eq_single e (fun e' _ hne ↦ by
          have hrep0 : ∀ x, FormDomain.edgeRep w e' x = 0 := fun x ↦ by
            rw [FormDomain.edgeRep_def, FormDomain.edgeRepMap_apply, hw_other e' hne, map_zero,
              zero_apply]
          simp [hrep0]) (fun h ↦ (h (Finset.mem_univ e)).elim)
      have hsum_f : (∑ e' : BEdge, ∫ x in Ioo 0 (G.edgeLen e'),
          f e' x * FormDomain.toL2 w e' x) =
          ∫ x in Ioo 0 (G.edgeLen e), f e x * FormDomain.toL2 w e x :=
        Finset.sum_eq_single e (fun e' _ hne ↦ hzero_int _ _
          (by rw [FormDomain.toL2_apply, hw_other e' hne, map_zero]))
          (fun h ↦ (h (Finset.mem_univ e)).elim)
      have hsum_v : (∑ v ∈ Finset.univ.filter (· ∉ D),
          α v * FormDomain.vertexVal u v * FormDomain.vertexVal w v) = 0 :=
        Finset.sum_eq_zero fun v _ ↦ by rw [vertexVal_singleEdgeTestForm, mul_zero]
      rw [hsum_d, hsum_q, hsum_v, add_zero, hsum_f] at htest
      have hw_val_ae : (FormDomain.edgeRep w e : ℝ → ℝ) =ᵐ[volume.restrict Ω] (φ : ℝ → ℝ) :=
        (FormDomain.toL2_ae_eq_edgeRep w e).symm.trans
          (by rw [FormDomain.toL2_apply, hw_e]; exact TauCeti.W1p.value_ofTestFunctionₗ_ae φ)
      have hw_grad_ae : (FormDomain.toDerivL2 w e : ℝ → ℝ) =ᵐ[volume.restrict Ω]
          fun x ↦ lineDeriv ℝ (φ : ℝ → ℝ) x 1 := by
        rw [FormDomain.toDerivL2_apply, hw_e, TauCeti.W1p.gradient_ofTestFunctionₗ]
        filter_upwards [TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) 2 φ] with x hx
        rw [hx, ((φ.contDiff.differentiable (by simp)) x).lineDeriv_eq_fderiv, ← toDual_gradient,
          InnerProductSpace.toDual_apply_apply]; simp
      have hint_d : ∫ x, lineDeriv ℝ (φ : ℝ → ℝ) x 1 • FormDomain.toDerivL2 u e x =
          ∫ x in Ioo 0 (G.edgeLen e), FormDomain.toDerivL2 u e x * FormDomain.toDerivL2 w e x := by
        rw [← TauCeti.setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul φ 1]
        refine MeasureTheory.integral_congr_ae (hw_grad_ae.mono fun x hx ↦ ?_)
        dsimp only at hx ⊢; rw [hx, smul_eq_mul, mul_comm]
      have hint_rhs : ∫ x, (φ : ℝ → ℝ) x • rhs x =
          (∫ x in Ioo 0 (G.edgeLen e),
              q e x * FormDomain.edgeRep u e x * FormDomain.edgeRep w e x) -
            ∫ x in Ioo 0 (G.edgeLen e), f e x * FormDomain.toL2 w e x := by
        have hi_f : IntegrableOn (fun x ↦ f e x * FormDomain.toL2 w e x)
            (Ioo 0 (G.edgeLen e)) volume :=
          (Lp.memLp (f e)).integrable_mul (Lp.memLp (FormDomain.toL2 w e))
        rw [← TauCeti.setIntegral_smul_eq_integral_smul φ,
          ← integral_sub (integrableOn_mul_edgeRep_mul_edgeRep q u w e) hi_f]
        refine MeasureTheory.integral_congr_ae ?_
        filter_upwards [hw_val_ae, FormDomain.toL2_ae_eq_edgeRep w e] with x h1 h2
        dsimp only [rhs] at h1 h2 ⊢; rw [smul_eq_mul, h2, h1]; ring
      linarith [htest, hint_d, hint_rhs]
    obtain ⟨y, hy0, -, hy2⟩ := TauCeti.Wkp.exists_two_of_hasWeakLineDerivOn
      (Lp.memLp (TauCeti.W1p.value (u.val e))) (Lp.memLp (FormDomain.toDerivL2 u e)) hrhs_memLp
      hd₁ hd₂
    exact ⟨y, TauCeti.W1p.ext_value (by rw [TauCeti.Wkp.value_lowerOrder_one]; exact Lp.ext hy0),
      hy2⟩
  choose y hy_lo hy_sec using hedge_H2
  let U0 : G.GraphH2 := WithLp.toLp 2 y
  have hU0_toH1 : G.graphH2ToH1 U0 = u.val := by ext e; simp [U0, hy_lo e]
  have hU0_mem : U0 ∈ G.operatorDomainSubmodule D α := by
    rw [OperatorDomain.mem_operatorDomainSubmodule_iff]
    refine ⟨by rw [hU0_toH1]; exact u.property, fun v₀ hv₀ _ ↦ ?_⟩
    rw [show (⟨G.graphH2ToH1 U0, by rw [hU0_toH1]; exact u.property⟩ : G.FormDomain D) = u from
      Subtype.ext hU0_toH1]
    by_cases hinc : Nonempty (G.IncidHalfEdge v₀)
    · let w := vertexKroneckerForm (G := G) hv₀
      have htest := hu w
      have hibp := OperatorDomain.schrodingerForm_eq_sum_secondDeriv_add_vertices α q hU0_toH1 w
      have hsec_eq : (∑ e : BEdge, ∫ x in Ioo 0 (G.edgeLen e),
          (-edgeH2SecondDeriv U0 e x + q e x * FormDomain.edgeRep u e x) *
            FormDomain.edgeRep w e x) = ⟪f, FormDomain.toL2 w⟫_ℝ := by
        rw [G.inner_graphL2_eq_sum]
        refine Finset.sum_congr rfl fun e _ ↦ MeasureTheory.integral_congr_ae ?_
        filter_upwards [hy_sec e, FormDomain.toL2_ae_eq_edgeRep w e] with x hx1 hx2
        change (-TauCeti.Wkp.secondDeriv (G.edgeLen e) (y e) x + _) * _ = _
        rw [hx1, hx2]; ring
      have hv_lhs : (∑ v : V, FormDomain.vertexVal w v *
          @Finset.sum (G.IncidHalfEdge v) ℝ _ (@Finset.univ _ (Fintype.ofFinite _))
            fun h ↦ G.halfEdgeNormalDerivL h U0) =
          ∑ h : G.IncidHalfEdge v₀, G.halfEdgeNormalDerivL h U0 := by
        rw [Finset.sum_eq_single v₀
          (fun v _ hne ↦ by
            rw [vertexVal_vertexKroneckerForm hv₀ v hinc,
              @ite_eq_right_iff _ _ (Classical.dec _) 1 0 |>.mpr fun h ↦ (hne h).elim, zero_mul])
          (fun h ↦ (h (Finset.mem_univ v₀)).elim),
          vertexVal_vertexKroneckerForm hv₀ v₀ hinc,
          @ite_eq_left_iff _ _ (Classical.dec _) 1 0 |>.mpr fun h ↦ (h rfl).elim, one_mul,
          show Fintype.ofFinite (G.IncidHalfEdge v₀) = ‹Fintype (G.IncidHalfEdge v₀)› from
            Subsingleton.elim _ _]
      have hv_rhs : (∑ v ∈ Finset.univ.filter (· ∉ D),
          α v * FormDomain.vertexVal u v * FormDomain.vertexVal w v) =
          α v₀ * FormDomain.vertexVal u v₀ := by
        rw [Finset.sum_eq_single v₀
          (fun v _ hne ↦ by
            rw [vertexVal_vertexKroneckerForm hv₀ v hinc,
              @ite_eq_right_iff _ _ (Classical.dec _) 1 0 |>.mpr fun h ↦ (hne h).elim, mul_zero])
          (fun h ↦ (h (Finset.mem_filter.mpr ⟨Finset.mem_univ v₀, hv₀⟩)).elim),
          vertexVal_vertexKroneckerForm hv₀ v₀ hinc,
          @ite_eq_left_iff _ _ (Classical.dec _) 1 0 |>.mpr fun h ↦ (h rfl).elim, mul_one]
      linarith [htest, hibp, hsec_eq, hv_lhs, hv_rhs]
    · have : IsEmpty (G.IncidHalfEdge v₀) := not_nonempty_iff.mp hinc
      rw [Fintype.sum_empty, vertexVal_eq_zero_of_not_nonempty u hinc, mul_zero]
  let U : G.OperatorDomain D α := ⟨U0, hU0_mem⟩
  have hU_form : OperatorDomain.toFormDomain U = u := Subtype.ext hU0_toH1
  have hU_act : OperatorDomain.schrodingerAction q U = f := by
    ext e
    filter_upwards [OperatorDomain.schrodingerAction_ae_eq q U e, hy_sec e] with x h1 h2
    rw [h1, OperatorDomain.edgeH2Val_eq_edgeRep, hU_form]
    change -TauCeti.Wkp.secondDeriv (G.edgeLen e) (y e) x + q e x * FormDomain.edgeRep u e x = _
    linarith [h2]
  exact ⟨U, ⟨hU_form, hU_act⟩,
    fun U' ⟨hU'_form, _⟩ ↦ OperatorDomain.injective_toFormDomain (hU'_form.trans hU_form.symm)⟩

/-- Equivalence between the weak Schrödinger equation and strong operator-domain membership. -/
theorem schrodingerForm_eq_inner_iff_exists_operatorDomain [Finite V]
    (G : MetricGraph V BEdge Empty) (D : Set V) (α : V → ℝ) (q f : G.GraphL2)
    (u : G.FormDomain D) :
    (∀ w : G.FormDomain D, G.schrodingerForm D α q u w = ⟪f, FormDomain.toL2 w⟫_ℝ) ↔
      ∃ U : G.OperatorDomain D α,
        OperatorDomain.toFormDomain U = u ∧ OperatorDomain.schrodingerAction q U = f :=
  ⟨fun hu ↦ (G.existsUnique_operatorDomain_of_schrodingerForm_eq_inner D α q f hu).exists,
   fun ⟨U, hUf, hUa⟩ w ↦ by rw [← hUf, ← hUa]; exact OperatorDomain.schrodingerForm_eq_inner q U w⟩

/-- **Elliptic $W^{2,2}$ regularity of weak Schrödinger eigenfunctions.**
Every weak eigenfunction $u \in G.FormDomain D$ lifts uniquely to $U \in G.OperatorDomain D \alpha$
with `toFormDomain U = u`, `schrodingerAction q U = lam • FormDomain.toL2 u`, and
`-U_e'' + q_e U_e =ᵐ lam * U_e` on every edge `e`. -/
theorem existsUnique_operatorDomain_of_isWeakEigenfunction [Finite V]
    (G : MetricGraph V BEdge Empty) (D : Set V) (α : V → ℝ) (q : G.GraphL2) (lam : ℝ)
    {u : G.FormDomain D}
    (hu : ∀ w : G.FormDomain D,
      G.schrodingerForm D α q u w = lam * ⟪FormDomain.toL2 u, FormDomain.toL2 w⟫_ℝ) :
    ∃! U : G.OperatorDomain D α,
      OperatorDomain.toFormDomain U = u ∧
      OperatorDomain.schrodingerAction q U = lam • FormDomain.toL2 u ∧
      ∀ e : BEdge,
        (fun x ↦ -edgeH2SecondDeriv U.val e x + q e x * edgeH2Val U.val e x) =ᵐ[
          volume.restrict (Ioo 0 (G.edgeLen e))] fun x ↦ lam * edgeH2Val U.val e x := by
  obtain ⟨U, ⟨hUf, hUa⟩, _⟩ :=
    G.existsUnique_operatorDomain_of_schrodingerForm_eq_inner D α q (lam • FormDomain.toL2 u)
      fun w ↦ by rw [hu w, real_inner_smul_left]
  refine ⟨U, ⟨hUf, hUa, fun e ↦ ?_⟩,
    fun U' ⟨hU'f, _, _⟩ ↦ OperatorDomain.injective_toFormDomain (hU'f.trans hUf.symm)⟩
  have h1 := OperatorDomain.schrodingerAction_ae_eq q U e
  rw [hUa] at h1
  filter_upwards [h1.symm, Lp.coeFn_smul lam (FormDomain.toL2 u e),
    FormDomain.toL2_ae_eq_edgeRep u e] with x hx1 hx2 hx3
  have hsmul : (lam • FormDomain.toL2 u) e = lam • FormDomain.toL2 u e := rfl
  rw [hx1, hsmul, hx2, Pi.smul_apply, smul_eq_mul, hx3, ← hUf, OperatorDomain.edgeH2Val_eq_edgeRep]

end EllipticRegularity

/-! ### 4. Forest leaves and active leaf edges on finite metric trees -/

section ActiveLeafEdgesOnTrees

universe u₁ u₂ u₃

/-- **Forest-leaf existence on a finite metric tree.**
For any nonempty `S : Set BEdge` on `G.IsMetricTree`, there exist `v : V` and `e₀ ∈ S` incident to
`v` such that no other edge of `S` is incident to `v`. -/
theorem IsMetricTree.exists_unique_incident_mem_of_nonempty
    {V : Type u₁} {BEdge : Type u₂} {Ray : Type u₃}
    {G : MetricGraph V BEdge Ray} (hT : G.IsMetricTree) {S : Set BEdge} (hS : S.Nonempty) :
    ∃ (v : V) (e₀ : BEdge), e₀ ∈ S ∧ (G.src e₀ = v ∨ G.tgt e₀ = v) ∧
      ∀ e ∈ S, (G.src e = v ∨ G.tgt e = v) → e = e₀ := by
  classical
  have := hT.finite_vertex; have := hT.finite_bEdge; have := hT.isEmpty_ray
  cases nonempty_fintype V; cases nonempty_fintype BEdge
  let G₀ : MetricGraph V BEdge Empty := ⟨G.src, G.tgt, G.edgeLenPos, fun r ↦ r.elim⟩
  have hT₀ : G₀.IsMetricTree := by
    rw [isMetricTree_iff] at hT ⊢
    refine ⟨?_, hT.2.1, hT.2.2.1, inferInstance, hT.2.2.2.2⟩
    exact ({ vEquiv := Equiv.refl V, bEdgeEquiv := Equiv.refl BEdge,
             rayEquiv := Equiv.equivOfIsEmpty Ray Empty, edgeLen_eq := fun _ ↦ rfl,
             endpoints_eq := fun _ ↦ rfl,
             rayOrigin_eq := fun r ↦ ‹IsEmpty Ray›.false r |>.elim } :
      CombIso G G₀).isConnected_iff.mp hT.1
  suffices hmain : ∀ n : ℕ,
      ∀ {V' : Type u₁} {BEdge' : Type u₂} [Fintype V'] [Fintype BEdge']
        {H : MetricGraph V' BEdge' Empty}, H.IsMetricTree → Fintype.card BEdge' = n →
        ∀ {S' : Set BEdge'}, S'.Nonempty →
        ∃ (v : V') (e₀ : BEdge'), e₀ ∈ S' ∧ (H.src e₀ = v ∨ H.tgt e₀ = v) ∧
          ∀ e ∈ S', (H.src e = v ∨ H.tgt e = v) → e = e₀ from
    hmain (Fintype.card BEdge) hT₀ rfl hS
  intro n; induction n with
  | zero =>
    intro V' BEdge' _ _ _ _ hn _ ⟨e, _⟩
    exact absurd (Fintype.card_pos_iff.mpr ⟨e⟩) (by omega)
  | succ k ih =>
    intro V' BEdge' _ _ H hH hn S' hS'
    obtain ⟨u, _, _, hu, _⟩ := hH.exists_two_leaves (Fintype.card_pos_iff.mp (by omega))
    obtain ⟨e_leaf, he_leaf, huniq_leaf⟩ := hu.existsUnique_incident_bEdge
    by_cases hmem : e_leaf ∈ S'
    · exact ⟨u, e_leaf, hmem, he_leaf, fun e _ he ↦ huniq_leaf e he⟩
    · have hinc : ∀ e : BEdge', e ≠ e_leaf → H.src e ≠ u ∧ H.tgt e ≠ u :=
        fun e hne ↦ hu.incident_ne he_leaf hne
      have hH' := deleteLeaf_isMetricTree hH hinc he_leaf
      have hcard' : Fintype.card {e : BEdge' // e ≠ e_leaf} = k := by
        have h1 := Fintype.card_subtype_compl (fun e : BEdge' ↦ e = e_leaf)
        have h2 : Fintype.card {e : BEdge' // e = e_leaf} = 1 := Fintype.card_unique
        rw [h1, hn, h2]; omega
      obtain ⟨e₁, he₁S⟩ := hS'
      obtain ⟨v', e₀', he₀'S, he₀'inc, huniq'⟩ := ih hH' hcard'
        (S' := {e : {e : BEdge' // e ≠ e_leaf} | e.val ∈ S'})
        ⟨⟨e₁, fun h ↦ hmem (h ▸ he₁S)⟩, he₁S⟩
      exact ⟨v'.val, e₀'.val, he₀'S, he₀'inc.imp (congrArg Subtype.val) (congrArg Subtype.val),
        fun e heS he_inc ↦ congrArg Subtype.val
          (huniq' ⟨e, fun h ↦ hmem (h ▸ heS)⟩ heS (he_inc.imp Subtype.ext Subtype.ext))⟩

private lemma edgeH2Val_and_deriv_eq_zero_of_toL2_eq_zero {V BEdge : Type*} [Fintype BEdge]
    {G : MetricGraph V BEdge Empty} {D : Set V} {α : V → ℝ}
    (U : G.OperatorDomain D α) {e : BEdge}
    (h0 : FormDomain.toL2 (OperatorDomain.toFormDomain U) e = 0) :
    (∀ x, edgeH2Val U.val e x = 0) ∧ (∀ x, edgeH2Deriv U.val e x = 0) := by
  have hval_zero : U.val e = 0 := TauCeti.Wkp.ext 2 (by
    rw [← TauCeti.Wkp.value_lowerOrder_one, ← OperatorDomain.toFormDomain_apply_edge,
      ← FormDomain.toL2_apply, h0, ← TauCeti.Wkp.valueL_apply 2 (0 : G.EdgeH2 e), map_zero])
  have hform_e0 : (OperatorDomain.toFormDomain U).val e = 0 := by
    rw [OperatorDomain.toFormDomain_apply_edge, hval_zero,
      ← TauCeti.Wkp.lowerOrderL_apply 1 (0 : G.EdgeH2 e), map_zero]; rfl
  refine ⟨fun x ↦ ?_, fun x ↦ by simp [edgeH2Deriv, hval_zero, TauCeti.Wkp.intervalDeriv_def]⟩
  rw [OperatorDomain.edgeH2Val_eq_edgeRep, FormDomain.edgeRep_def, FormDomain.edgeRepMap_apply,
    hform_e0, map_zero, zero_apply]

private lemma vertexVal_eq_zero_of_incident_toL2_eq_zero {V BEdge : Type*} [Fintype BEdge]
    {G : MetricGraph V BEdge Empty} {D : Set V} {α : V → ℝ}
    (U : G.OperatorDomain D α) {v : V} {e : BEdge} (hinc : G.src e = v ∨ G.tgt e = v)
    (h0 : FormDomain.toL2 (OperatorDomain.toFormDomain U) e = 0) :
    FormDomain.vertexVal (OperatorDomain.toFormDomain U) v = 0 := by
  have ⟨hv0, _⟩ := edgeH2Val_and_deriv_eq_zero_of_toL2_eq_zero U h0
  rcases hinc with hs | ht
  · rw [← hs, ← FormDomain.edgeRep_at_zero, ← OperatorDomain.edgeH2Val_eq_edgeRep]; exact hv0 0
  · rw [← ht, ← FormDomain.edgeRep_at_edgeLen, ← OperatorDomain.edgeH2Val_eq_edgeRep]
    exact hv0 (G.edgeLen e)

private lemma sum_halfEdgeNormalDerivL_eq_single_edge {V BEdge : Type*} [DecidableEq V]
    {G : MetricGraph V BEdge Empty} {v : V} [Fintype (G.IncidHalfEdge v)]
    (U : G.GraphH2) {e₀ : BEdge} (hloop : G.src e₀ ≠ G.tgt e₀)
    (hinc : G.src e₀ = v ∨ G.tgt e₀ = v)
    (hrest : ∀ h : G.IncidHalfEdge v,
      (match h with | .outEdge e _ => e | .inEdge e _ => e | .ray r _ => r.elim) ≠ e₀ →
      G.halfEdgeNormalDerivL h U = 0) :
    ∑ h : G.IncidHalfEdge v, G.halfEdgeNormalDerivL h U =
      if G.src e₀ = v then edgeH2Deriv U e₀ 0 else -edgeH2Deriv U e₀ (G.edgeLen e₀) := by
  by_cases hs : G.src e₀ = v
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hs).elim, Finset.sum_eq_single (.outEdge e₀ hs)]
    · exact halfEdgeNormalDerivL_outEdge e₀ hs U
    · intro h _ hh_ne; refine hrest h fun heq ↦ ?_
      cases h with
      | outEdge _ _ => subst heq; exact hh_ne rfl
      | inEdge _ ht' => subst heq; exact hloop (hs.trans ht'.symm)
      | ray r _ => exact r.elim
    · exact fun hm ↦ (hm (Finset.mem_univ _)).elim
  · have ht : G.tgt e₀ = v := hinc.resolve_left hs
    rw [ite_eq_right_iff.mpr fun h ↦ (hs h).elim, Finset.sum_eq_single (.inEdge e₀ ht)]
    · exact halfEdgeNormalDerivL_inEdge e₀ ht U
    · intro h _ hh_ne; refine hrest h fun heq ↦ ?_
      cases h with
      | outEdge _ hs' => subst heq; exact hloop (hs'.trans ht.symm)
      | inEdge _ _ => subst heq; exact hh_ne rfl
      | ray r _ => exact r.elim
    · exact fun hm ↦ (hm (Finset.mem_univ _)).elim

/-- **Single-eigenfunction external-leaf activity on a finite metric tree.**
If `G.IsMetricTree` and `∀ v ∈ D, G.IsLeaf v`, then every nonzero weak eigenfunction `u ≠ 0` of
`G.schrodingerForm D α q` is active (`FormDomain.toL2 u e ≠ 0`) on some external edge `e` incident
to a leaf `v` of `G`. -/
theorem IsMetricTree.exists_leaf_edge_active_of_weakEigenfunction {V BEdge : Type*}
    [Finite V] [Fintype BEdge] {G : MetricGraph V BEdge Empty} (hT : G.IsMetricTree) {D : Set V}
    (hD : ∀ v ∈ D, G.IsLeaf v) (α : V → ℝ) (q : G.GraphL2) (lam : ℝ)
    {u : G.FormDomain D} (hu_ne : u ≠ 0)
    (hu : ∀ w : G.FormDomain D,
      G.schrodingerForm D α q u w = lam * ⟪FormDomain.toL2 u, FormDomain.toL2 w⟫_ℝ) :
    ∃ (v : V) (e : BEdge), G.IsLeaf v ∧ (G.src e = v ∨ G.tgt e = v) ∧
      FormDomain.toL2 u e ≠ 0 := by
  classical
  let _ := Fintype.ofFinite V
  let S : Set BEdge := {e | FormDomain.toL2 u e ≠ 0}
  have hS : S.Nonempty := by
    by_contra hemp
    have h0 : FormDomain.toL2 u = FormDomain.toL2 (0 : G.FormDomain D) := by
      rw [map_zero]; ext e
      rw [show FormDomain.toL2 u e = 0 by by_contra hne; exact hemp ⟨e, hne⟩]; rfl
    exact hu_ne (FormDomain.injective_toL2 h0)
  obtain ⟨v, e₀, he₀S, he₀inc, huniq⟩ := hT.exists_unique_incident_mem_of_nonempty hS
  refine ⟨v, e₀, ?_, he₀inc, he₀S⟩
  by_cases hvD : v ∈ D
  · exact hD v hvD
  · by_contra hv_not_leaf
    let _ : Fintype (G.IncidHalfEdge v) := Fintype.ofFinite _
    have hcard : 1 < Fintype.card (G.IncidHalfEdge v) := by
      have hdeg1 := hT.one_le_vertexDegree ⟨e₀⟩ v
      have hdeg_ne1 := mt isLeaf_iff_vertexDegree_eq_one.mpr hv_not_leaf
      rw [← Nat.card_eq_fintype_card, ← G.vertexDegree_def]; omega
    have hloop : G.src e₀ ≠ G.tgt e₀ := hT.src_ne_tgt e₀
    obtain ⟨U, ⟨hUf, -, hae⟩, -⟩ :=
      G.existsUnique_operatorDomain_of_isWeakEigenfunction D α q lam hu
    have h_other : ∃ e' : BEdge, e' ≠ e₀ ∧ (G.src e' = v ∨ G.tgt e' = v) := by
      rcases he₀inc with hs₀ | ht₀
      · obtain ⟨h', hh'_ne⟩ := Fintype.exists_ne_of_one_lt_card hcard (.outEdge e₀ hs₀)
        cases h' with
        | outEdge e' hs' => exact ⟨e', fun heq ↦ hh'_ne (by subst heq; rfl), Or.inl hs'⟩
        | inEdge e' ht' => exact ⟨e', fun heq ↦ hloop (hs₀.trans (heq ▸ ht').symm), Or.inr ht'⟩
        | ray r _ => exact r.elim
      · obtain ⟨h', hh'_ne⟩ := Fintype.exists_ne_of_one_lt_card hcard (.inEdge e₀ ht₀)
        cases h' with
        | outEdge e' hs' => exact ⟨e', fun heq ↦ hloop ((heq ▸ hs').trans ht₀.symm), Or.inl hs'⟩
        | inEdge e' ht' => exact ⟨e', fun heq ↦ hh'_ne (by subst heq; rfl), Or.inr ht'⟩
        | ray r _ => exact r.elim
    obtain ⟨e', he'_ne, he'_inc⟩ := h_other
    have huv0 := vertexVal_eq_zero_of_incident_toL2_eq_zero U he'_inc
      (by rw [hUf]; by_contra hne0; exact he'_ne (huniq e' hne0 he'_inc))
    have hrob := OperatorDomain.sum_halfEdgeNormalDerivL_eq U hvD
    rw [huv0, mul_zero, sum_halfEdgeNormalDerivL_eq_single_edge U.val hloop he₀inc fun h hne ↦ by
      cases h with
      | outEdge e hs =>
        exact (halfEdgeNormalDerivL_outEdge e hs U.val).trans
          ((edgeH2Val_and_deriv_eq_zero_of_toL2_eq_zero U
            (by rw [hUf]; by_contra hne0; exact hne (huniq e hne0 (Or.inl hs)))).2 0)
      | inEdge e ht =>
        rw [halfEdgeNormalDerivL_inEdge, neg_eq_zero]
        exact (edgeH2Val_and_deriv_eq_zero_of_toL2_eq_zero U
          (by rw [hUf]; by_contra hne0; exact hne (huniq e hne0 (Or.inr ht)))).2 (G.edgeLen e)
      | ray r _ => exact r.elim] at hrob
    have hU_e₀_zero : U.val e₀ = 0 := by
      by_cases hs₀ : G.src e₀ = v
      · rw [ite_eq_left_iff.mpr fun h ↦ (h hs₀).elim] at hrob
        have hy0 : edgeH2Val U.val e₀ 0 = 0 := by
          rw [OperatorDomain.edgeH2Val_eq_edgeRep, FormDomain.edgeRep_at_zero, hs₀, huv0]
        exact TauCeti.Wkp.eq_zero_of_schrodinger_cauchy_zero (G.edgeLen_pos e₀) (q e₀) lam (hae e₀)
          hy0 hrob
      · rw [ite_eq_right_iff.mpr fun h ↦ (hs₀ h).elim, neg_eq_zero] at hrob
        have hyℓ : edgeH2Val U.val e₀ (G.edgeLen e₀) = 0 := by
          rw [OperatorDomain.edgeH2Val_eq_edgeRep, FormDomain.edgeRep_at_edgeLen,
            he₀inc.resolve_left hs₀, huv0]
        exact TauCeti.Wkp.eq_zero_of_schrodinger_cauchy_right (G.edgeLen_pos e₀) (q e₀) lam (hae e₀)
          hyℓ hrob
    have hue₀_0 : u.val e₀ = 0 := by
      rw [← hUf, OperatorDomain.toFormDomain_apply_edge, hU_e₀_zero,
        ← TauCeti.Wkp.lowerOrderL_apply 1 (0 : G.EdgeH2 e₀), map_zero]; rfl
    refine he₀S ?_
    rw [FormDomain.toL2_apply, hue₀_0, map_zero]

/-- **Active-leaf-edge common boundary condition theorem on finite metric trees**
(valid for *arbitrary* Dirichlet vertex set `D : Set V` and arbitrary nonempty index type `ι`).
For any nonempty family `u : ι → G.FormDomain D` of nonzero weak eigenfunctions on
`G.IsMetricTree` with eigenvalues `lam : ι → ℝ`, there exist an edge `e₀`, an endpoint
`x₀ ∈ {0, ℓ_{e₀}}`, and `H^2` lifts `U i` (`toFormDomain (U i) = u i`) solving
`-U_i'' + q_{e₀} U_i = lam i * U_i` a.e. such that at least one `u i` is active on `e₀` and all
`U i` satisfy a **common** homogeneous Dirichlet or common Robin boundary condition at `x₀`. -/
theorem IsMetricTree.exists_active_edge_common_bc_of_weakEigenfunctions
    {V BEdge ι : Type*} [Finite V] [Nonempty ι] [Fintype BEdge]
    {G : MetricGraph V BEdge Empty} (hT : G.IsMetricTree) (D : Set V) (α : V → ℝ) (q : G.GraphL2)
    (lam : ι → ℝ) {u : ι → G.FormDomain D} (hu_ne : ∀ i, u i ≠ 0)
    (hu : ∀ (i : ι) (w : G.FormDomain D),
      G.schrodingerForm D α q (u i) w = lam i * ⟪FormDomain.toL2 (u i), FormDomain.toL2 w⟫_ℝ) :
    ∃ (e₀ : BEdge) (x₀ : ℝ) (U : ι → G.OperatorDomain D α),
      (∀ i, OperatorDomain.toFormDomain (U i) = u i) ∧
      (∀ (i : ι) (e : BEdge),
        (fun x ↦ -edgeH2SecondDeriv (U i).val e x + q e x * edgeH2Val (U i).val e x) =ᵐ[
          volume.restrict (Ioo 0 (G.edgeLen e))] fun x ↦ lam i * edgeH2Val (U i).val e x) ∧
      (∃ i : ι, FormDomain.toL2 (u i) e₀ ≠ 0) ∧
      (x₀ = 0 ∨ x₀ = G.edgeLen e₀) ∧
      ((∀ i : ι, edgeH2Val (U i).val e₀ x₀ = 0) ∨
        ∃ β : ℝ, ∀ i : ι, edgeH2Deriv (U i).val e₀ x₀ = β * edgeH2Val (U i).val e₀ x₀) := by
  classical
  let _ := Fintype.ofFinite V
  choose U hU using fun i : ι ↦
    (G.existsUnique_operatorDomain_of_isWeakEigenfunction D α q (lam i) (hu i)).exists
  have hUf : ∀ i, OperatorDomain.toFormDomain (U i) = u i := fun i ↦ (hU i).1
  let S : Set BEdge := {e | ∃ i : ι, FormDomain.toL2 (u i) e ≠ 0}
  have hS : S.Nonempty := by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    by_contra hemp
    have h0 : FormDomain.toL2 (u i₀) = FormDomain.toL2 (0 : G.FormDomain D) := by
      rw [map_zero]; ext e
      rw [show FormDomain.toL2 (u i₀) e = 0 by by_contra hne; exact hemp ⟨e, ⟨i₀, hne⟩⟩]; rfl
    exact hu_ne i₀ (FormDomain.injective_toL2 h0)
  obtain ⟨v, e₀, he₀S, he₀inc, huniq⟩ := hT.exists_unique_incident_mem_of_nonempty hS
  let x₀ : ℝ := if G.src e₀ = v then 0 else G.edgeLen e₀
  have hval_x₀ : ∀ i : ι, edgeH2Val (U i).val e₀ x₀ = FormDomain.vertexVal (u i) v := fun i ↦ by
    rw [OperatorDomain.edgeH2Val_eq_edgeRep, hUf i]; dsimp [x₀]; split_ifs with hs
    · rw [FormDomain.edgeRep_at_zero, hs]
    · rw [FormDomain.edgeRep_at_edgeLen, he₀inc.resolve_left hs]
  refine ⟨e₀, x₀, U, hUf, fun i ↦ (hU i).2.2, he₀S,
    by dsimp [x₀]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl], ?_⟩
  by_cases hvD : v ∈ D
  · exact Or.inl fun i ↦ (hval_x₀ i).trans (FormDomain.vertexVal_eq_zero_of_mem (u i) hvD)
  · by_cases hother : ∃ e' : BEdge, e' ≠ e₀ ∧ (G.src e' = v ∨ G.tgt e' = v)
    · obtain ⟨e', he'_ne, he'_inc⟩ := hother
      refine Or.inl fun i ↦ (hval_x₀ i).trans (hUf i ▸
        vertexVal_eq_zero_of_incident_toL2_eq_zero (U i) he'_inc ?_)
      rw [hUf i]; by_contra hne0; exact he'_ne (huniq e' ⟨i, hne0⟩ he'_inc)
    · right
      let _ : Fintype (G.IncidHalfEdge v) := Fintype.ofFinite _
      have hsingle : ∀ i : ι, ∑ h : G.IncidHalfEdge v, G.halfEdgeNormalDerivL h (U i).val =
          if G.src e₀ = v then edgeH2Deriv (U i).val e₀ 0
          else -edgeH2Deriv (U i).val e₀ (G.edgeLen e₀) := fun i ↦
        sum_halfEdgeNormalDerivL_eq_single_edge (U i).val (hT.src_ne_tgt e₀) he₀inc fun h hne ↦ by
          cases h with
          | outEdge e hs' => exact (hother ⟨e, hne, Or.inl hs'⟩).elim
          | inEdge e ht' => exact (hother ⟨e, hne, Or.inr ht'⟩).elim
          | ray r _ => exact r.elim
      by_cases hs : G.src e₀ = v
      · refine ⟨α v, fun i ↦ ?_⟩
        have hrob := OperatorDomain.sum_halfEdgeNormalDerivL_eq (U i) hvD
        rw [hsingle i, ite_eq_left_iff.mpr fun h ↦ (h hs).elim, hUf i, ← hval_x₀ i] at hrob
        simpa [x₀, hs] using hrob
      · refine ⟨-α v, fun i ↦ ?_⟩
        have hrob := OperatorDomain.sum_halfEdgeNormalDerivL_eq (U i) hvD
        rw [hsingle i, ite_eq_right_iff.mpr fun h ↦ (hs h).elim, hUf i, ← hval_x₀ i] at hrob
        have h2 : -edgeH2Deriv (U i).val e₀ (G.edgeLen e₀) =
            α v * edgeH2Val (U i).val e₀ (G.edgeLen e₀) := by simpa [x₀, hs] using hrob
        rw [show x₀ = G.edgeLen e₀ from ite_eq_right_iff.mpr fun h ↦ (hs h).elim]; linarith

end ActiveLeafEdgesOnTrees

/-! ### 5. Non-vacuity and sharpness witnesses on `segmentGraph 1` -/

private lemma exists_edgeH2_of_contDiff {ℓ : ℝ} (hℓ : 0 < ℓ) {g g' g'' : ℝ → ℝ}
    (hg : ContDiff ℝ 2 g) (hd1 : deriv g = g') (hd2 : iteratedDeriv 2 g = g'') :
    ∃ y : TauCeti.Wkp (volume : Measure ℝ) ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2,
      (∀ x ∈ Icc 0 ℓ, TauCeti.Wkp.intervalVal hℓ y x = g x) ∧
      (∀ x ∈ Icc 0 ℓ, TauCeti.Wkp.intervalDeriv hℓ y x = g' x) := by
  have hmem : ∀ {f : ℝ → ℝ}, Continuous f → MemLp f 2 (volume.restrict (Ioo 0 ℓ)) := fun hf ↦
    hf.continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
      Ioo_subset_Icc_self 2
  have hc0 : Continuous g := hg.continuous
  have hc1 : Continuous g' := hd1 ▸ hg.continuous_deriv (by norm_num)
  have hc2 : Continuous g'' := hd2 ▸ hg.continuous_iteratedDeriv 2 (by norm_num)
  obtain ⟨y, hyv, hyd, -⟩ := TauCeti.Wkp.exists_two_of_contDiffOn hg.contDiffOn (hmem hc0)
    (hd1.symm ▸ hmem hc1) (hd2.symm ▸ hmem hc2)
  rw [hd1] at hyd
  have hEq0 : EqOn (TauCeti.Wkp.intervalVal hℓ y) g (Icc 0 ℓ) := by
    have hae := (TauCeti.Wkp.value_ae_eq_intervalVal hℓ y).symm.trans hyv
    rw [restrict_Ioo_eq_restrict_Icc] at hae
    exact Measure.eqOn_Icc_of_ae_eq volume hℓ.ne hae
      (TauCeti.Wkp.continuous_intervalVal hℓ y).continuousOn hc0.continuousOn
  have hEq1 : EqOn (TauCeti.Wkp.intervalDeriv hℓ y) g' (Icc 0 ℓ) := by
    have hae := (TauCeti.Wkp.gradient_ae_eq_intervalDeriv hℓ y).symm.trans hyd
    rw [restrict_Ioo_eq_restrict_Icc] at hae
    exact Measure.eqOn_Icc_of_ae_eq volume hℓ.ne hae
      (TauCeti.Wkp.continuous_intervalDeriv hℓ y).continuousOn hc1.continuousOn
  exact ⟨y, fun x hx ↦ hEq0 hx, fun x hx ↦ hEq1 hx⟩

/-- Explicit positive and negative witnesses for `OperatorDomain` on `segmentGraph 1 zero_lt_one`
with Dirichlet vertex `D = {false}` and Kirchhoff coupling `α = 0`. -/
theorem exists_segmentGraph_operatorDomain_witnesses :
    let G := segmentGraph 1 zero_lt_one
    let D : Set Bool := {false}
    Nontrivial Bool ∧
    (∃ U : G.OperatorDomain D 0, OperatorDomain.toL2 U ≠ 0) ∧
    (∃ W : G.GraphH2, G.graphH2ToH1 W ∈ G.formDomainSubmodule D ∧
      W ∉ G.operatorDomainSubmodule D 0) := by
  let G := segmentGraph 1 zero_lt_one
  let D : Set Bool := {false}
  have h1 : (0 : ℝ) < G.edgeLen () := G.edgeLen_pos ()
  have hlen : G.edgeLen () = 1 := rfl
  have htgt : G.tgt () = true := rfl
  have huniq : ∀ (v : Bool) (h₁ h₂ : G.IncidHalfEdge v), h₁ = h₂ := by
    rintro v (⟨⟨⟩, he₁⟩ | ⟨⟨⟩, he₁⟩ | ⟨r, _⟩) (⟨⟨⟩, he₂⟩ | ⟨⟨⟩, he₂⟩ | ⟨r, _⟩) <;>
      first | rfl | exact r.elim | exact absurd (he₁.trans he₂.symm) (by decide)
  have hmem_form : ∀ (U0 : G.GraphH2), edgeH2Val U0 () 0 = 0 →
      G.graphH2ToH1 U0 ∈ G.formDomainSubmodule D := fun U0 h0 ↦ by
    rw [mem_formDomainSubmodule_iff]
    refine ⟨fun v h₁ h₂ ↦ by rw [huniq v h₁ h₂], fun v hv h ↦ ?_⟩
    rw [mem_singleton_iff] at hv; subst hv
    cases h with
    | outEdge e _ =>
      cases e; simpa [halfEdgeTraceL_outEdge, edgeH1RepMap_def, edgeH2Val,
        TauCeti.Wkp.intervalVal_def, projIcc_left] using h0
    | inEdge e he => cases e; exact absurd he (by decide)
    | ray r _ => exact r.elim
  have hd1 : deriv (fun x : ℝ ↦ 2 * x - x ^ 2) = fun x ↦ 2 - 2 * x := by
    ext x
    have hd : HasDerivAt (fun t : ℝ ↦ 2 * t - t * t) (2 * 1 - (1 * x + x * 1)) x :=
      ((hasDerivAt_id x).const_mul 2).sub ((hasDerivAt_id x).mul (hasDerivAt_id x))
    rw [show (fun t : ℝ ↦ 2 * t - t ^ 2) = fun t ↦ 2 * t - t * t by ext t; ring, hd.deriv]; ring
  have hd2 : iteratedDeriv 2 (fun x : ℝ ↦ 2 * x - x ^ 2) = fun _ ↦ -2 := by
    ext x; rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]
    have hd : HasDerivAt (fun t : ℝ ↦ 2 - 2 * t) (0 - 2 * 1) x :=
      (hasDerivAt_const x (2 : ℝ)).sub ((hasDerivAt_id x).const_mul 2)
    rw [hd.deriv]; ring
  obtain ⟨y₁, hy₁_v, hy₁_d⟩ := exists_edgeH2_of_contDiff (g := fun x ↦ 2 * x - x ^ 2) h1
    ((contDiff_const.mul contDiff_id).sub (contDiff_id.pow 2)) hd1 hd2
  let U0 : G.GraphH2 := WithLp.toLp 2 fun _ ↦ y₁
  have hU0_form := hmem_form U0 (by simpa [edgeH2Val, U0] using hy₁_v 0 (left_mem_Icc.2 h1.le))
  have hU0_dom : U0 ∈ G.operatorDomainSubmodule D 0 := by
    rw [OperatorDomain.mem_operatorDomainSubmodule_iff]
    refine ⟨hU0_form, fun v hv _ ↦ ?_⟩
    cases v
    · exact (hv (mem_singleton false)).elim
    · rw [Pi.zero_apply, zero_mul, Finset.sum_eq_single (.inEdge () htgt)
        (fun h _ hne ↦ (hne (huniq true h _)).elim) (fun hm ↦ (hm (Finset.mem_univ _)).elim),
        halfEdgeNormalDerivL_inEdge, neg_eq_zero]
      exact (hy₁_d (G.edgeLen ()) (right_mem_Icc.2 h1.le)).trans (by rw [hlen]; ring)
  let U : G.OperatorDomain D 0 := ⟨U0, hU0_dom⟩
  have hU_ne : OperatorDomain.toL2 U ≠ 0 := fun h0 ↦ by
    have hzero : OperatorDomain.toFormDomain U = 0 :=
      FormDomain.injective_toL2 (by rw [← OperatorDomain.toL2_eq, h0, map_zero])
    have hval1 : edgeH2Val U.val () (G.edgeLen ()) = 1 :=
      (hy₁_v (G.edgeLen ()) (right_mem_Icc.2 h1.le)).trans (by rw [hlen]; ring)
    rw [OperatorDomain.edgeH2Val_eq_edgeRep, hzero, FormDomain.edgeRep_zero] at hval1
    norm_num at hval1
  have hlin_d1 : deriv (fun x : ℝ ↦ x) = fun _ ↦ 1 := by ext x; simp
  have hlin_d2 : iteratedDeriv 2 (fun x : ℝ ↦ x) = fun _ ↦ 0 := by
    ext x; rw [iteratedDeriv_succ, iteratedDeriv_one, hlin_d1]; simp
  obtain ⟨y₂, hy₂_v, hy₂_d⟩ := exists_edgeH2_of_contDiff (g := fun x ↦ x) h1 contDiff_id
    hlin_d1 hlin_d2
  let W : G.GraphH2 := WithLp.toLp 2 fun _ ↦ y₂
  have hW_form := hmem_form W (by simpa [edgeH2Val, W] using hy₂_v 0 (left_mem_Icc.2 h1.le))
  have hW_not_dom : W ∉ G.operatorDomainSubmodule D 0 := fun hmem ↦ by
    obtain ⟨_, hrob⟩ := OperatorDomain.mem_operatorDomainSubmodule_iff.mp hmem
    let _ : Fintype (G.IncidHalfEdge true) := Fintype.ofFinite _
    have h0 := hrob true (by simp [D])
    rw [Pi.zero_apply, zero_mul, Finset.sum_eq_single (.inEdge () htgt)
      (fun h _ hne ↦ (hne (huniq true h _)).elim) (fun hm ↦ (hm (Finset.mem_univ _)).elim),
      halfEdgeNormalDerivL_inEdge] at h0
    have hd_at1 : edgeH2Deriv W () (G.edgeLen ()) = 1 :=
      hy₂_d (G.edgeLen ()) (right_mem_Icc.2 h1.le)
    linarith
  exact ⟨inferInstance, ⟨U, hU_ne⟩, ⟨W, hW_form, hW_not_dom⟩⟩

end MetricGraph

end
