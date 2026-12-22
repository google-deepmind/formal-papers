module

public import PaperLib.Analysis.Sobolev.ConvexPoincare.SmoothPayneWeinberger
public import TauCeti.Analysis.Sobolev.W1p.Basic

import TauCeti.Analysis.Convex.Exhaustion
import TauCeti.Analysis.Sobolev.W1p.Restriction
import TauCeti.Analysis.Sobolev.Wkp.Local.Approximation
import TauCeti.MeasureTheory.Function.Lp.Const
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Average.Tendsto

/-!
# Payne–Weinberger Inequality on `W^{1,2}(Ω)`

This module extends `ConvexPoincare.payne_weinberger_smooth_sub_average` from `C¹` functions to all
Sobolev functions `u ∈ W^{1,2}(Ω)` on any bounded, open, convex domain
`Ω ⊂ EuclideanSpace ℝ (Fin d)` (`d ≥ 0`).

Using the inner convex exhaustion
`TauCeti.exists_seq_isOpen_convex_isCompact_closure_subset_iUnion_eq` and local test-function
approximation `TauCeti.W1p.restrictL_mem_closure_range_ofTestFunctionₗ`, the smooth estimate is
transported first to relatively compact convex subdomains `V_n ⊂ Ω` and then passed to `Ω` via
mean convergence (`TauCeti.tendsto_setAverage_inter_of_monotone`) and Fatou's lemma
(`TauCeti.eLpNorm_sub_const_restrict_le_liminf`).

## Main declarations

* `ConvexPoincare.payne_weinberger_w1p_eLpNorm`: `eLpNorm` form of the Payne–Weinberger inequality
  on `W^{1,2}(Ω)`.
* `ConvexPoincare.payne_weinberger_w1p`: sharp integral form of the Payne–Weinberger inequality on
  `W^{1,2}(Ω)`.
* `ConvexPoincare.payne_weinberger_w1p_diam`: form using `Metric.diam (Ω : Set _)`.
* `ConvexPoincare.payne_weinberger_w1p_of_integral_eq_zero`: zero-mean form without subtracting the
  average.

## References

* L. E. Payne and H. F. Weinberger, *An optimal Poincaré inequality for convex domains*,
  Arch. Rational Mech. Anal. 5 (1960), 286–292.
* M. Bebendorf, *A note on the Poincaré inequality for convex domains*,
  Arch. Math. 80 (2003), 394–398.
* Mats K. Brun, Elyes Ahmed, Jan Martin Nordbotten, Nils Christian Stenseth, *Modeling the
  process of speciation using a multi-scale framework including error estimates*,
  arXiv:2102.04746 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace ConvexPoincare

open Filter MeasureTheory Set TopologicalSpace TauCeti
open scoped ContDiff Distributions ENNReal Gradient RealInnerProductSpace Topology

/-! ### 1. Approximation on Relatively Compact Convex Subdomains -/

private theorem norm_value_sub_average_restrictL_ofTestFunctionₗ_le {d : ℕ}
    {Ω U : Opens (EuclideanSpace ℝ (Fin d))} (hU : U ≤ Ω)
    (hUc : Convex ℝ (U : Set (EuclideanSpace ℝ (Fin d))))
    (hUb : Bornology.IsBounded (U : Set (EuclideanSpace ℝ (Fin d))))
    {D : ℝ} (hDU : ∀ x ∈ (U : Set (EuclideanSpace ℝ (Fin d))),
      ∀ y ∈ (U : Set (EuclideanSpace ℝ (Fin d))), ‖x - y‖ ≤ D)
    (φ : 𝓓(Ω, ℝ))
    [IsFiniteMeasure (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d))))] :
    ‖W1p.value (W1p.restrictL hU (W1p.ofTestFunctionₗ volume Ω 2 φ)) -
        Lp.const 2 (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d))))
          (⨍ y in (U : Set (EuclideanSpace ℝ (Fin d))),
            W1p.value (W1p.restrictL hU (W1p.ofTestFunctionₗ volume Ω 2 φ)) y)‖ ≤
      (|D| / Real.pi) *
        ‖W1p.gradient (W1p.restrictL hU (W1p.ofTestFunctionₗ volume Ω 2 φ))‖ := by
  set C : ℝ := |D| / Real.pi
  have hC0 : 0 ≤ C := by positivity
  set w := W1p.restrictL hU (W1p.ofTestFunctionₗ volume Ω 2 φ)
  have haeU : W1p.value w =ᵐ[volume.restrict (U : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ φ x := by
    refine (W1p.value_restrictL_ae hU _).trans ?_
    rw [W1p.value_ofTestFunctionₗ]
    exact (testFunctionLp_apply_ae (mu := volume) 2 φ).filter_mono
      (ae_mono (Measure.restrict_mono (SetLike.coe_subset_coe.2 hU) le_rfl))
  have hgradU : W1p.gradient w =ᵐ[volume.restrict (U : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ ∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x := by
    refine (W1p.gradient_restrictL_ae hU _).trans ?_
    rw [W1p.gradient_ofTestFunctionₗ]
    exact (gradientTestFunctionLp_apply_ae (mu := volume) 2 φ).filter_mono
      (ae_mono (Measure.restrict_mono (SetLike.coe_subset_coe.2 hU) le_rfl))
  have havg : (⨍ y in (U : Set (EuclideanSpace ℝ (Fin d))), W1p.value w y) =
      ⨍ y in (U : Set (EuclideanSpace ℝ (Fin d))), φ y := average_congr haeU
  have hsmooth := payne_weinberger_smooth_sub_average_univ U.isOpen hUb hUc
    (φ.contDiff.of_le (by simp)) hDU
  have hC_sq : (D / Real.pi) ^ 2 = C ^ 2 := by
    dsimp [C]
    rw [div_pow, div_pow, sq_abs]
  have hLHS : ‖W1p.value w - Lp.const 2 (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d))))
        (⨍ y in (U : Set (EuclideanSpace ℝ (Fin d))), W1p.value w y)‖ ^ 2 =
      ∫ x in (U : Set (EuclideanSpace ℝ (Fin d))),
        (φ x - ⨍ y in (U : Set (EuclideanSpace ℝ (Fin d))), φ y) ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (W1p.value w)
        (Lp.const 2 (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d))))
          (⨍ y in (U : Set (EuclideanSpace ℝ (Fin d))), W1p.value w y)),
      Lp.coeFn_const 2 (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d))))
        (⨍ y in (U : Set (EuclideanSpace ℝ (Fin d))), W1p.value w y), haeU] with x hsub hconst hval
    rw [hsub, Pi.sub_apply, hconst, Function.const_apply, hval, havg, Real.norm_eq_abs, sq_abs]
  have hRHS : ‖W1p.gradient w‖ ^ 2 =
      ∫ x in (U : Set (EuclideanSpace ℝ (Fin d))),
        ‖∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x‖ ^ 2 := by
    rw [← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq w]
    refine integral_congr_ae ?_
    filter_upwards [hgradU] with x hx
    rw [hx]
  have hsq : ‖W1p.value w - Lp.const 2 (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d))))
        (⨍ y in (U : Set (EuclideanSpace ℝ (Fin d))), W1p.value w y)‖ ^ 2 ≤
      (C * ‖W1p.gradient w‖) ^ 2 := by
    rw [hLHS, mul_pow, hRHS, ← hC_sq]
    exact hsmooth
  exact le_of_sq_le_sq hsq (mul_nonneg hC0 (norm_nonneg _))

private theorem eLpNorm_value_sub_average_le_of_mem_closure {d : ℕ}
    {Ω U : Opens (EuclideanSpace ℝ (Fin d))} (hU : U ≤ Ω)
    (hUc : Convex ℝ (U : Set (EuclideanSpace ℝ (Fin d))))
    (hUb : Bornology.IsBounded (U : Set (EuclideanSpace ℝ (Fin d))))
    {D : ℝ} (hDU : ∀ x ∈ (U : Set (EuclideanSpace ℝ (Fin d))),
      ∀ y ∈ (U : Set (EuclideanSpace ℝ (Fin d))), ‖x - y‖ ≤ D)
    {v : W1p volume U 2}
    (hv : v ∈ closure (Set.range fun (φ : 𝓓(Ω, ℝ)) ↦
      W1p.restrictL hU (W1p.ofTestFunctionₗ volume Ω 2 φ))) :
    eLpNorm (fun x ↦ W1p.value v x - ⨍ y in (U : Set (EuclideanSpace ℝ (Fin d))), W1p.value v y)
        2 (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d)))) ≤
      ENNReal.ofReal (|D| / Real.pi) * ‖W1p.gradient v‖ₑ := by
  have hUfin : volume (U : Set (EuclideanSpace ℝ (Fin d))) ≠ (∞ : ℝ≥0∞) :=
    ((measure_mono subset_closure).trans_lt hUb.isCompact_closure.measure_lt_top).ne
  have hfin : IsFiniteMeasure (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d)))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hUfin.lt_top⟩
  set C : ℝ := |D| / Real.pi
  have hC0 : 0 ≤ C := by positivity
  have hclosed : IsClosed {w : W1p volume U 2 |
      ‖W1p.value w - Lp.const 2 (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d))))
        (⨍ y in (U : Set (EuclideanSpace ℝ (Fin d))), W1p.value w y)‖ ≤
      C * ‖W1p.gradient w‖} := by
    have h1 : Continuous fun w : W1p volume U 2 ↦
        ‖W1p.value w - Lp.const 2 (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d))))
          (⨍ y in (U : Set (EuclideanSpace ℝ (Fin d))), W1p.value w y)‖ := by
      refine Continuous.norm (Continuous.sub ?_ ?_)
      · exact (W1p.value (mu := volume) (Omega := U) (p := 2)).continuous
      · exact (Lp.constL 2 (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d))))
          ℝ).continuous.comp (W1p.continuous_setAverage_value Subset.rfl)
    have h2 : Continuous fun w : W1p volume U 2 ↦ C * ‖W1p.gradient w‖ :=
      continuous_const.mul (W1p.gradient (mu := volume) (Omega := U) (p := 2)).continuous.norm
    exact isClosed_le h1 h2
  have hrange : (Set.range fun (φ : 𝓓(Ω, ℝ)) ↦
      W1p.restrictL hU (W1p.ofTestFunctionₗ volume Ω 2 φ)) ⊆ {w : W1p volume U 2 |
      ‖W1p.value w - Lp.const 2 (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d))))
        (⨍ y in (U : Set (EuclideanSpace ℝ (Fin d))), W1p.value w y)‖ ≤
      C * ‖W1p.gradient w‖} := by
    rintro _ ⟨φ, rfl⟩
    exact norm_value_sub_average_restrictL_ofTestFunctionₗ_le hU hUc hUb hDU φ
  have hv' := closure_minimal hrange hclosed hv
  rw [eLpNorm_sub_const_eq_enorm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hC0]
  exact ENNReal.ofReal_le_ofReal hv'

private theorem eLpNorm_value_sub_average_le_of_isCompact_closure {d : ℕ}
    {Ω V : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hVconv : Convex ℝ (V : Set (EuclideanSpace ℝ (Fin d))))
    (hVcompact : IsCompact (closure (V : Set (EuclideanSpace ℝ (Fin d)))))
    (hVclosure : closure (V : Set (EuclideanSpace ℝ (Fin d))) ⊆
      (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {D : ℝ} (hD : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))),
      ∀ y ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖x - y‖ ≤ D)
    (u : W1p volume Ω 2) :
    eLpNorm (fun x ↦ W1p.value u x - ⨍ y in (V : Set (EuclideanSpace ℝ (Fin d))), W1p.value u y)
        2 (volume.restrict (V : Set (EuclideanSpace ℝ (Fin d)))) ≤
      ENNReal.ofReal (|D| / Real.pi) * ‖W1p.gradient u‖ₑ := by
  have hVsub : (V : Set (EuclideanSpace ℝ (Fin d))) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
    subset_closure.trans hVclosure
  have hWle : V ≤ Ω := SetLike.coe_subset_coe.mp hVsub
  set v : W1p volume V 2 := W1p.restrictL hWle u
  have hval : W1p.value v =ᵐ[volume.restrict (V : Set (EuclideanSpace ℝ (Fin d)))] W1p.value u :=
    W1p.value_restrictL_ae _ u
  have hgrad : W1p.gradient v =ᵐ[volume.restrict (V : Set (EuclideanSpace ℝ (Fin d)))]
      W1p.gradient u := W1p.gradient_restrictL_ae _ u
  have havg : (⨍ y in (V : Set (EuclideanSpace ℝ (Fin d))), W1p.value v y) =
      ⨍ y in (V : Set (EuclideanSpace ℝ (Fin d))), W1p.value u y := average_congr hval
  have hDV : ∀ x ∈ (V : Set (EuclideanSpace ℝ (Fin d))),
      ∀ y ∈ (V : Set (EuclideanSpace ℝ (Fin d))), ‖x - y‖ ≤ D := fun x hx y hy ↦
    hD x (hVsub hx) y (hVsub hy)
  have hbase := eLpNorm_value_sub_average_le_of_mem_closure hWle hVconv (hb.subset hVsub) hDV
    (W1p.restrictL_mem_closure_range_ofTestFunctionₗ (U := V) (by simp) hVcompact hVclosure u)
  rw [havg] at hbase
  have hcongr : eLpNorm (fun x ↦ W1p.value v x -
        ⨍ y in (V : Set (EuclideanSpace ℝ (Fin d))), W1p.value u y) 2
        (volume.restrict (V : Set (EuclideanSpace ℝ (Fin d)))) =
      eLpNorm (fun x ↦ W1p.value u x -
        ⨍ y in (V : Set (EuclideanSpace ℝ (Fin d))), W1p.value u y) 2
        (volume.restrict (V : Set (EuclideanSpace ℝ (Fin d)))) := by
    refine eLpNorm_congr_ae ?_
    filter_upwards [hval] with x hx
    exact congrArg (· - ⨍ y in (V : Set (EuclideanSpace ℝ (Fin d))), W1p.value u y) hx
  have hgradle : ‖W1p.gradient v‖ₑ ≤ ‖W1p.gradient u‖ₑ :=
    calc ‖W1p.gradient v‖ₑ
        = eLpNorm (W1p.gradient u) 2 (volume.restrict (V : Set (EuclideanSpace ℝ (Fin d)))) := by
          rw [Lp.eNorm_def]
          exact eLpNorm_congr_ae hgrad
      _ ≤ eLpNorm (W1p.gradient u) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
          eLpNorm_mono_measure _ (Measure.restrict_mono hVsub le_rfl)
      _ = ‖W1p.gradient u‖ₑ := (Lp.eNorm_def _).symm
  exact hcongr ▸ hbase.trans (mul_le_mul' le_rfl hgradle)

/-! ### 2. Payne–Weinberger Inequality on `W^{1,2}(Ω)` -/

/-- **Payne–Weinberger Poincaré–Wirtinger inequality on `W^{1,2}(Ω)` (`eLpNorm` form).**
Let `Ω` be a bounded open convex subset of `EuclideanSpace ℝ (Fin d)` (`d ≥ 0`) and let
`‖x - y‖ ≤ D` for all `x, y ∈ Ω`. Then every `u ∈ W^{1,2}(Ω)` satisfies
`‖u - ⨍_Ω u‖_{L²(Ω)} ≤ (|D| / π) ‖∇u‖_{L²(Ω)}`. -/
theorem payne_weinberger_w1p_eLpNorm {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΩ_conv : Convex ℝ (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {D : ℝ}
    (hD : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))),
      ∀ y ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖x - y‖ ≤ D)
    (u : W1p volume Ω 2) :
    eLpNorm (fun x ↦ W1p.value u x -
        ⨍ y in (Ω : Set (EuclideanSpace ℝ (Fin d))), W1p.value u y) 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ≤
      ENNReal.ofReal (|D| / Real.pi) * ‖W1p.gradient u‖ₑ := by
  rcases (Ω : Set (EuclideanSpace ℝ (Fin d))).eq_empty_or_nonempty with hΩ_eq | _
  · have hzero : volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))) = 0 := by
      rw [hΩ_eq, Measure.restrict_empty]
    simp [hzero]
  obtain ⟨V, hVmono, hVopen, hVconv, hVcompact, -, hVclosure, hVunion⟩ :=
    exists_seq_isOpen_convex_isCompact_closure_subset_iUnion_eq Ω.isOpen hΩ_conv
  have hOfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) ≠ (∞ : ℝ≥0∞) :=
    ((measure_mono subset_closure).trans_lt hΩ_bdd.isCompact_closure.measure_lt_top).ne
  have hint : IntegrableOn (W1p.value u) (Ω : Set (EuclideanSpace ℝ (Fin d))) volume := by
    have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hOfin.lt_top⟩
    exact (Lp.memLp (W1p.value u)).integrable (by simp)
  have ha : Tendsto (fun n ↦ ⨍ y in V n, W1p.value u y) atTop
      (𝓝 (⨍ y in (Ω : Set (EuclideanSpace ℝ (Fin d))), W1p.value u y)) := by
    have h := tendsto_setAverage_inter_of_monotone hVmono (hVunion ▸ subset_rfl)
      (fun n ↦ Ω.isOpen.measurableSet.nullMeasurableSet.inter
        (hVopen n).measurableSet.nullMeasurableSet)
      hOfin hint
    refine h.congr fun n ↦ ?_
    rw [inter_eq_right.mpr (subset_closure.trans (hVclosure n))]
  have hpiece : ∀ n,
      eLpNorm (fun x ↦ W1p.value u x - ⨍ y in V n, W1p.value u y) 2 (volume.restrict (V n)) ≤
        ENNReal.ofReal (|D| / Real.pi) * ‖W1p.gradient u‖ₑ := fun n ↦
    eLpNorm_value_sub_average_le_of_isCompact_closure (V := ⟨V n, hVopen n⟩) hΩ_bdd
      (hVconv n) (hVcompact n) (hVclosure n) hD u
  have hlim := eLpNorm_sub_const_restrict_le_liminf (μ := volume) (p := 2)
    (Lp.aestronglyMeasurable (W1p.value u))
    (fun n ↦ (hVopen n).measurableSet) hVmono hVunion ha
  calc eLpNorm (fun x ↦ W1p.value u x -
          ⨍ y in (Ω : Set (EuclideanSpace ℝ (Fin d))), W1p.value u y) 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))
      ≤ atTop.liminf fun n ↦
          eLpNorm (fun x ↦ W1p.value u x - ⨍ y in V n, W1p.value u y) 2
            (volume.restrict (V n)) := hlim
    _ ≤ atTop.liminf fun _ : ℕ ↦ ENNReal.ofReal (|D| / Real.pi) * ‖W1p.gradient u‖ₑ :=
        Filter.liminf_le_liminf (Eventually.of_forall hpiece)
    _ = ENNReal.ofReal (|D| / Real.pi) * ‖W1p.gradient u‖ₑ := liminf_const _

/-- **Payne–Weinberger Poincaré–Wirtinger inequality on `W^{1,2}(Ω)`.**
For every bounded open convex domain `Ω ⊂ EuclideanSpace ℝ (Fin d)` (`d ≥ 0`), any `D` bounding
`‖x - y‖ ≤ D` on `Ω`, and any `u ∈ W^{1,2}(Ω)`,
$$\int_\Omega \left(u(x) - \fint_\Omega u\right)^2\,\mathrm{d}x
  \le \left(\frac{D}{\pi}\right)^2 \int_\Omega \|\nabla u(x)\|^2\,\mathrm{d}x.$$ -/
theorem payne_weinberger_w1p {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΩ_conv : Convex ℝ (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {D : ℝ}
    (hD : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))),
      ∀ y ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖x - y‖ ≤ D)
    (u : W1p volume Ω 2) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
      (W1p.value u x - ⨍ y in (Ω : Set (EuclideanSpace ℝ (Fin d))), W1p.value u y) ^ 2 ≤
      (D / Real.pi) ^ 2 *
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖W1p.gradient u x‖ ^ 2 := by
  have hfin : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    ⟨by rw [Measure.restrict_apply_univ]
        exact (measure_mono subset_closure).trans_lt hΩ_bdd.isCompact_closure.measure_lt_top⟩
  set m := ⨍ y in (Ω : Set (EuclideanSpace ℝ (Fin d))), W1p.value u y
  have hmem : MemLp (fun x ↦ W1p.value u x - m) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    (Lp.memLp (W1p.value u)).sub (memLp_const m)
  have hP := payne_weinberger_w1p_eLpNorm hΩ_bdd hΩ_conv hD u
  have hnorm : ‖hmem.toLp _‖ ≤ (|D| / Real.pi) * ‖W1p.gradient u‖ := by
    rw [Lp.norm_toLp, ← toReal_eNorm (W1p.gradient u),
      ← ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ |D| / Real.pi), ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (by finiteness) hP
  have hsq : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (W1p.value u x - m) ^ 2 =
      ‖hmem.toLp _‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    refine integral_congr_ae ?_
    filter_upwards [hmem.coeFn_toLp] with x hx
    rw [hx, Real.norm_eq_abs, sq_abs]
  have hgrad : ‖W1p.gradient u‖ ^ 2 =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖W1p.gradient u x‖ ^ 2 :=
    (W1p.integral_norm_gradient_sq_eq_norm_gradient_sq u).symm
  have hC_sq : (|D| / Real.pi) ^ 2 = (D / Real.pi) ^ 2 := by
    rw [div_pow, div_pow, sq_abs]
  rw [hsq, ← hgrad, ← hC_sq, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2

/-- Specialization of `ConvexPoincare.payne_weinberger_w1p` to `D = Metric.diam (Ω : Set _)`. -/
theorem payne_weinberger_w1p_diam {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΩ_conv : Convex ℝ (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (u : W1p volume Ω 2) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
      (W1p.value u x - ⨍ y in (Ω : Set (EuclideanSpace ℝ (Fin d))), W1p.value u y) ^ 2 ≤
      (Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin d))) / Real.pi) ^ 2 *
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖W1p.gradient u x‖ ^ 2 :=
  payne_weinberger_w1p hΩ_bdd hΩ_conv (fun x hx y hy ↦ by
    rw [← dist_eq_norm]
    exact Metric.dist_le_diam_of_mem hΩ_bdd hx hy) u

/-- Specialization of `ConvexPoincare.payne_weinberger_w1p` to functions with vanishing integral
over `Ω`. -/
theorem payne_weinberger_w1p_of_integral_eq_zero {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΩ_conv : Convex ℝ (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {D : ℝ}
    (hD : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))),
      ∀ y ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖x - y‖ ≤ D)
    {u : W1p volume Ω 2}
    (hint : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), W1p.value u x = 0) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (W1p.value u x) ^ 2 ≤
      (D / Real.pi) ^ 2 *
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖W1p.gradient u x‖ ^ 2 := by
  have havg : (⨍ y in (Ω : Set (EuclideanSpace ℝ (Fin d))), W1p.value u y) = 0 := by
    rw [setAverage_eq, hint, smul_zero]
  simpa only [havg, sub_zero] using payne_weinberger_w1p hΩ_bdd hΩ_conv hD u

end ConvexPoincare
