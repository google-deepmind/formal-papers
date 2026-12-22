module

public import PaperLib.Analysis.PDE.KimuraDrift.Eigenmodes

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.LineDeriv.Basic

/-!
# Quantitative Spectral Growth and $C^k([0, 1])$ Eigenmode Bounds

Dirichlet Green kernel Hilbert–Schmidt summability, Weyl lower eigenvalue growth, heat-kernel
spectral summability, and polynomial-in-$\lambda_j$ $C^k([0, 1])$ bounds on the primal and dual
Kimura eigenmodes.

## Main declarations

* `KimuraDrift.summable_inv_kimuraEigenval_sq`, `KimuraDrift.exists_sqrt_le_kimuraEigenval`,
  `KimuraDrift.summable_pow_mul_exp_neg_kimuraEigenval`: Hilbert–Schmidt summability
  $\sum_j \lambda_j^{-2} < \infty$, Weyl lower growth $\lambda_j \ge c\sqrt{j + 1}$, and
  heat-kernel summability $\sum_j (1 + \lambda_j)^m e^{-\lambda_j t} < \infty$ for $t > 0$.
* `KimuraDrift.exists_iteratedDerivWithin_eigenAlpha_bound`,
  `KimuraDrift.exists_iteratedDerivWithin_eigenEta_bound`: polynomial $C^k([0, 1])$ bounds
  $|\alpha_j^{(k)}(x)|, |\eta_j^{(k)}(x)| \le C_k (1 + \lambda_j)^{k + 2}$.

## References

* Chenghua Duan, Chun Liu, Xingye Yue, *The Cumulative Distribution Function Based Method for
  Random Drift Model*, arXiv:2310.17117 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

namespace KimuraDrift

open Filter MeasureTheory Metric Set TopologicalSpace Topology TauCeti.PDE
open scoped ENNReal NNReal ContDiff InnerProductSpace Interval Pointwise

/-! ### Green kernel Hilbert–Schmidt bound, Weyl growth, and heat-kernel summability -/

private def greenNorm (η β : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, Real.exp (kimuraPotential η β s)

private theorem greenNorm_pos (η β : ℝ) : 0 < greenNorm η β := by
  have hc : ContinuousOn (fun s ↦ Real.exp (kimuraPotential η β s)) (Icc (0 : ℝ) 1) :=
    (Real.continuous_exp.comp (contDiff_kimuraPotential η β (n := 0)).continuous).continuousOn
  exact intervalIntegral.integral_pos zero_lt_one hc (fun _ _ ↦ (Real.exp_pos _).le)
    ⟨0, left_mem_Icc.2 zero_le_one, Real.exp_pos _⟩

private def greenDeriv (η β y x : ℝ) : ℝ :=
  (greenNorm η β)⁻¹ * Real.exp (kimuraPotential η β x) *
    if x < y then ∫ s in y..(1 : ℝ), Real.exp (kimuraPotential η β s)
    else -(∫ s in (0 : ℝ)..y, Real.exp (kimuraPotential η β s))

private def greenFun (η β y x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..x, greenDeriv η β y t

private theorem integrableOn_greenDeriv (η β y : ℝ) :
    IntegrableOn (greenDeriv η β y) (Ioo (0 : ℝ) 1) := by
  have hexp_c : ContinuousOn (fun x ↦ Real.exp (kimuraPotential η β x)) (Icc (0 : ℝ) 1) :=
    (Real.continuous_exp.comp (contDiff_kimuraPotential η β (n := 0)).continuous).continuousOn
  obtain ⟨xmax, _, hxmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.2 zero_le_one⟩ hexp_c
  set B := |(greenNorm η β)⁻¹| * Real.exp (kimuraPotential η β xmax) *
    (|∫ s in y..(1 : ℝ), Real.exp (kimuraPotential η β s)| +
      |∫ s in (0 : ℝ)..y, Real.exp (kimuraPotential η β s)|)
  have hmeas : AEStronglyMeasurable (greenDeriv η β y) (volume.restrict (Ioo (0 : ℝ) 1)) := by
    have h1 : AEStronglyMeasurable
        (fun x ↦ (greenNorm η β)⁻¹ * Real.exp (kimuraPotential η β x))
        (volume.restrict (Ioo (0 : ℝ) 1)) :=
      (continuousOn_const.mul (hexp_c.mono Ioo_subset_Icc_self)).aestronglyMeasurable
        measurableSet_Ioo
    have h2 : AEStronglyMeasurable
        (fun x : ℝ ↦ if x < y then ∫ s in y..(1 : ℝ), Real.exp (kimuraPotential η β s)
          else -(∫ s in (0 : ℝ)..y, Real.exp (kimuraPotential η β s)))
        (volume.restrict (Ioo (0 : ℝ) 1)) :=
      (measurable_const.piecewise measurableSet_Iio measurable_const).aestronglyMeasurable
    exact h1.mul h2
  have hfin : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
    Real.isFiniteMeasure_restrict_Ioo 0 1
  refine (integrable_const B).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  rw [Real.norm_eq_abs, greenDeriv, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hbranch : |if x < y then ∫ s in y..(1 : ℝ), Real.exp (kimuraPotential η β s)
      else -(∫ s in (0 : ℝ)..y, Real.exp (kimuraPotential η β s))| ≤
      |∫ s in y..(1 : ℝ), Real.exp (kimuraPotential η β s)| +
        |∫ s in (0 : ℝ)..y, Real.exp (kimuraPotential η β s)| := by
    split_ifs <;> simp [abs_neg]
  have h1 : |(greenNorm η β)⁻¹| * Real.exp (kimuraPotential η β x) ≤
      |(greenNorm η β)⁻¹| * Real.exp (kimuraPotential η β xmax) :=
    mul_le_mul_of_nonneg_left (hxmax (Ioo_subset_Icc_self hx)) (abs_nonneg _)
  exact mul_le_mul h1 hbranch (abs_nonneg _)
    (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)

private theorem greenFun_formula (η β : ℝ) {y x : ℝ}
    (hy : y ∈ Ioo (0 : ℝ) 1) (hx : x ∈ Icc (0 : ℝ) 1) :
    greenFun η β y x =
      (greenNorm η β)⁻¹ * (∫ s in (0 : ℝ)..min x y, Real.exp (kimuraPotential η β s)) *
        (∫ s in max x y..(1 : ℝ), Real.exp (kimuraPotential η β s)) := by
  have hexp_c : ContinuousOn (fun s ↦ Real.exp (kimuraPotential η β s)) (Icc (0 : ℝ) 1) :=
    (Real.continuous_exp.comp (contDiff_kimuraPotential η β (n := 0)).continuous).continuousOn
  have hZ : greenNorm η β = (∫ s in (0 : ℝ)..y, Real.exp (kimuraPotential η β s)) +
      ∫ s in y..(1 : ℝ), Real.exp (kimuraPotential η β s) :=
    (intervalIntegral.integral_add_adjacent_intervals
      ((hexp_c.mono (Icc_subset_Icc_right hy.2.le)).intervalIntegrable_of_Icc (μ := volume) hy.1.le)
      ((hexp_c.mono (Icc_subset_Icc_left hy.1.le)).intervalIntegrable_of_Icc
        (μ := volume) hy.2.le)).symm
  by_cases hxy : x ≤ y
  · rw [min_eq_left hxy, max_eq_right hxy, greenFun, intervalIntegral.integral_of_le hx.1,
      integral_Ioc_eq_integral_Ioo]
    have hcongr : ∫ t in Ioo (0 : ℝ) x, greenDeriv η β y t =
        ∫ t in Ioo (0 : ℝ) x, (greenNorm η β)⁻¹ *
          (∫ s in y..(1 : ℝ), Real.exp (kimuraPotential η β s)) *
          Real.exp (kimuraPotential η β t) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      have hlt : t < y := ht.2.trans_le hxy
      simp only [greenDeriv, hlt, ↓reduceIte]; ring
    rw [hcongr, integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hx.1]; ring
  · have hyx : y ≤ x := le_of_not_ge hxy
    rw [min_eq_right hyx, max_eq_left hyx, greenFun]
    have hii := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2
      (integrableOn_greenDeriv η β y)
    have hy_mem : y ∈ uIcc (0 : ℝ) 1 := by rw [uIcc_of_le zero_le_one]; exact Ioo_subset_Icc_self hy
    have hx_mem : x ∈ uIcc (0 : ℝ) 1 := by rw [uIcc_of_le zero_le_one]; exact hx
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals
      (hii.mono_set (uIcc_subset_uIcc left_mem_uIcc hy_mem))
      (hii.mono_set (uIcc_subset_uIcc hy_mem hx_mem))).symm
    rw [hsplit]
    have hleft : ∫ t in (0 : ℝ)..y, greenDeriv η β y t =
        (greenNorm η β)⁻¹ * (∫ s in y..(1 : ℝ), Real.exp (kimuraPotential η β s)) *
          (∫ t in (0 : ℝ)..y, Real.exp (kimuraPotential η β t)) := by
      rw [intervalIntegral.integral_of_le hy.1.le, integral_Ioc_eq_integral_Ioo]
      have hcongr : ∫ t in Ioo (0 : ℝ) y, greenDeriv η β y t =
          ∫ t in Ioo (0 : ℝ) y, (greenNorm η β)⁻¹ *
            (∫ s in y..(1 : ℝ), Real.exp (kimuraPotential η β s)) *
            Real.exp (kimuraPotential η β t) := by
        refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
        simp only [greenDeriv, ht.2, ↓reduceIte]; ring
      rw [hcongr, integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hy.1.le]
    have hright : ∫ t in y..x, greenDeriv η β y t =
        -(greenNorm η β)⁻¹ * (∫ s in (0 : ℝ)..y, Real.exp (kimuraPotential η β s)) *
          (∫ t in y..x, Real.exp (kimuraPotential η β t)) := by
      rw [intervalIntegral.integral_of_le hyx, integral_Ioc_eq_integral_Ioo]
      have hcongr : ∫ t in Ioo y x, greenDeriv η β y t =
          ∫ t in Ioo y x, -(greenNorm η β)⁻¹ *
            (∫ s in (0 : ℝ)..y, Real.exp (kimuraPotential η β s)) *
            Real.exp (kimuraPotential η β t) := by
        refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
        have hnot : ¬t < y := not_lt.2 ht.1.le
        simp only [greenDeriv, hnot, ↓reduceIte]; ring
      rw [hcongr, integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hyx]
    have hadd_yx : (∫ t in y..x, Real.exp (kimuraPotential η β t)) +
        ∫ t in x..(1 : ℝ), Real.exp (kimuraPotential η β t) =
        ∫ t in y..(1 : ℝ), Real.exp (kimuraPotential η β t) :=
      intervalIntegral.integral_add_adjacent_intervals
        ((hexp_c.mono (Icc_subset_Icc hy.1.le hx.2)).intervalIntegrable_of_Icc (μ := volume) hyx)
        ((hexp_c.mono (Icc_subset_Icc_left hx.1)).intervalIntegrable_of_Icc (μ := volume) hx.2)
    rw [hleft, hright]
    have hsub_yx : ∫ t in y..x, Real.exp (kimuraPotential η β t) =
        (∫ t in y..(1 : ℝ), Real.exp (kimuraPotential η β t)) -
          ∫ t in x..(1 : ℝ), Real.exp (kimuraPotential η β t) := by linarith
    rw [hsub_yx]; ring

private theorem exists_greenH10 (η β : ℝ) {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    ∃ g : KimuraH10,
      (∀ x ∈ Icc (0 : ℝ) 1, kimuraContRep g x = greenFun η β y x) ∧
      (∀ v : KimuraH10, kimuraForm η β g v = kimuraContRep v y) := by
  have hgd_int := integrableOn_greenDeriv η β y
  have hgd_bdd : ∃ B : ℝ, ∀ x ∈ Ioo (0 : ℝ) 1, ‖greenDeriv η β y x‖ ≤ B := by
    have hexp_c : ContinuousOn (fun x ↦ Real.exp (kimuraPotential η β x)) (Icc (0 : ℝ) 1) :=
      (Real.continuous_exp.comp (contDiff_kimuraPotential η β (n := 0)).continuous).continuousOn
    obtain ⟨xmax, _, hxmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.2 zero_le_one⟩ hexp_c
    refine ⟨|(greenNorm η β)⁻¹| * Real.exp (kimuraPotential η β xmax) *
      (|∫ s in y..(1 : ℝ), Real.exp (kimuraPotential η β s)| +
        |∫ s in (0 : ℝ)..y, Real.exp (kimuraPotential η β s)|), fun x hx ↦ ?_⟩
    rw [Real.norm_eq_abs, greenDeriv, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hbranch : |if x < y then ∫ s in y..(1 : ℝ), Real.exp (kimuraPotential η β s)
        else -(∫ s in (0 : ℝ)..y, Real.exp (kimuraPotential η β s))| ≤
        |∫ s in y..(1 : ℝ), Real.exp (kimuraPotential η β s)| +
          |∫ s in (0 : ℝ)..y, Real.exp (kimuraPotential η β s)| := by
      split_ifs <;> simp [abs_neg]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hxmax (Ioo_subset_Icc_self hx)) (abs_nonneg _))
      hbranch (abs_nonneg _) (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)
  obtain ⟨B, hB⟩ := hgd_bdd
  have hfin : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
    Real.isFiniteMeasure_restrict_Ioo 0 1
  have hgd_mem : MemLp (greenDeriv η β y) 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
    MemLp.of_bound hgd_int.aestronglyMeasurable B
      ((ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ hB x hx)
  have hg_cont : ContinuousOn (greenFun η β y) (Icc (0 : ℝ) 1) := by
    have hii := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2 hgd_int
    change ContinuousOn (fun b ↦ ∫ t in (0 : ℝ)..b, greenDeriv η β y t) (Icc (0 : ℝ) 1)
    rw [← uIcc_of_le zero_le_one]
    exact intervalIntegral.continuousOn_primitive_interval' hii left_mem_uIcc
  have hg_mem : MemLp (greenFun η β y) 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
    obtain ⟨xmax, _, hxmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.2 zero_le_one⟩
      hg_cont.norm
    exact MemLp.of_bound
      ((hg_cont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)
      ‖greenFun η β y xmax‖ ((ae_restrict_mem measurableSet_Ioo).mono fun _ hx ↦
        hxmax (Ioo_subset_Icc_self hx))
  let D : ℝ → ℝ →L[ℝ] ℝ := fun x ↦ (greenDeriv η β y x) • ContinuousLinearMap.id ℝ ℝ
  have hD_mem : MemLp D 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
    hgd_mem.of_le
      (hgd_mem.aestronglyMeasurable.smul_const (ContinuousLinearMap.id ℝ ℝ))
      (ae_of_all _ fun _ ↦ by
        rw [norm_smul]
        exact mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_id_le))
  have hweak_line := TauCeti.hasWeakLineDerivOn_intervalIntegral_left hgd_int
  have hweak : TauCeti.HasWeakFDerivOn volume kimuraInterval (greenFun η β y) D := by
    rw [TauCeti.hasWeakFDerivOn_iff]
    intro v
    have h1 := hweak_line.smul_direction v
    have hfn : (fun x ↦ D x v) = v • greenDeriv η β y := by
      ext x; simp [D, smul_eq_mul, mul_comm]
    rw [hfn]
    have h1' : TauCeti.HasWeakLineDerivOn volume kimuraInterval
        (fun t ↦ ∫ s in (0 : ℝ)..t, greenDeriv η β y s) (v • greenDeriv η β y) v := by
      simpa [smul_eq_mul, mul_one] using h1
    exact h1'
  obtain ⟨u, hu_val, hu_grad⟩ :=
    TauCeti.W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn hg_mem hD_mem hweak
  have hu_grad_eq : TauCeti.W1p.gradient u =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      greenDeriv η β y := by
    filter_upwards [hu_grad] with x hx
    rw [hx]
    have hsymm := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := ℝ) (y := D x) (x := (1 : ℝ))
    simpa [D] using hsymm
  have hu_mem : u ∈ TauCeti.w1p0Submodule volume kimuraInterval 2 := by
    rw [TauCeti.W1p.mem_w1p0Submodule_Ioo_iff (by norm_num) zero_lt_one]
    refine ⟨?_, ?_⟩
    · filter_upwards [hu_val, ae_restrict_mem measurableSet_Ioo] with x hx hxI
      rw [hx, greenFun, intervalIntegral.integral_of_le hxI.1.le,
        intervalIntegral.integral_of_le hxI.1.le, integral_Ioc_eq_integral_Ioo,
        integral_Ioc_eq_integral_Ioo]
      exact integral_congr_ae
        (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hxI.2.le) hu_grad_eq.symm)
    · rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
        integral_congr_ae hu_grad_eq, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le zero_le_one]
      have h1 := greenFun_formula η β hy (right_mem_Icc.2 zero_le_one)
      simp only [greenFun, max_eq_left hy.2.le, intervalIntegral.integral_same, mul_zero] at h1
      exact h1
  refine ⟨⟨u, hu_mem⟩, ?_, ?_⟩
  · have hae : (fun x ↦ kimuraContRep ⟨u, hu_mem⟩ x) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
        greenFun η β y := (value_ae_eq_kimuraContRep ⟨u, hu_mem⟩).symm.trans hu_val
    rw [MeasureTheory.restrict_Ioo_eq_restrict_Icc] at hae
    exact Measure.eqOn_Icc_of_ae_eq volume zero_lt_one.ne hae
      (continuous_kimuraContRep ⟨u, hu_mem⟩).continuousOn hg_cont
  · intro v
    rw [kimuraForm_apply]
    have hgrad_int : IntegrableOn (TauCeti.W1p.gradient (v : KimuraW12)) (Ioo (0 : ℝ) 1) :=
      (Lp.memLp _).integrable one_le_two
    have hgrad_ii : IntervalIntegrable (TauCeti.W1p.gradient (v : KimuraW12)) volume (0 : ℝ) 1 :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2 hgrad_int
    set cL : ℝ := (greenNorm η β)⁻¹ * ∫ s in y..(1 : ℝ), Real.exp (kimuraPotential η β s)
    set cR : ℝ := (greenNorm η β)⁻¹ * -(∫ s in (0 : ℝ)..y, Real.exp (kimuraPotential η β s))
    have hy_mem : y ∈ uIcc (0 : ℝ) 1 := by rw [uIcc_of_le zero_le_one]; exact Ioo_subset_Icc_self hy
    have hcongr : ∫ x in Ioo (0 : ℝ) 1, Real.exp (-kimuraPotential η β x) *
          (TauCeti.W1p.gradient u x * TauCeti.W1p.gradient (v : KimuraW12) x) =
        ∫ x in Ioo (0 : ℝ) 1, (if x < y then cL else cR) *
          TauCeti.W1p.gradient (v : KimuraW12) x := by
      refine integral_congr_ae ?_
      filter_upwards [hu_grad_eq] with x hx
      rw [hx, greenDeriv]
      have hexp : Real.exp (-kimuraPotential η β x) * Real.exp (kimuraPotential η β x) = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      by_cases hxy : x < y
      · simp only [hxy, ↓reduceIte, cL]
        linear_combination cL * TauCeti.W1p.gradient (v : KimuraW12) x * hexp
      · simp only [hxy, ↓reduceIte, cR]
        linear_combination cR * TauCeti.W1p.gradient (v : KimuraW12) x * hexp
    rw [hcongr, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    have hsplit : ∫ x in (0 : ℝ)..1, (if x < y then cL else cR) *
          TauCeti.W1p.gradient (v : KimuraW12) x =
        (∫ x in (0 : ℝ)..y, cL * TauCeti.W1p.gradient (v : KimuraW12) x) +
        (∫ x in y..(1 : ℝ), cR * TauCeti.W1p.gradient (v : KimuraW12) x) := by
      have h1 : IntervalIntegrable (fun x ↦ (if x < y then cL else cR) *
            TauCeti.W1p.gradient (v : KimuraW12) x) volume 0 y := by
        refine (hgrad_ii.mono_set (uIcc_subset_uIcc left_mem_uIcc hy_mem)).const_mul cL
          |>.congr_ae ?_
        have hlt : ∀ᵐ x ∂volume, x ≠ y := by simp [ae_iff]
        filter_upwards [ae_restrict_mem measurableSet_uIoc, ae_restrict_of_ae hlt] with x hxI hne
        rw [uIoc_of_le hy.1.le] at hxI
        have hxy : x < y := lt_of_le_of_ne hxI.2 hne
        simp only [hxy, ↓reduceIte]
      have h2 : IntervalIntegrable (fun x ↦ (if x < y then cL else cR) *
            TauCeti.W1p.gradient (v : KimuraW12) x) volume y 1 := by
        refine (hgrad_ii.mono_set (uIcc_subset_uIcc hy_mem right_mem_uIcc)).const_mul cR
          |>.congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_uIoc] with x hxI
        rw [uIoc_of_le hy.2.le] at hxI
        have hnot : ¬x < y := not_lt.2 hxI.1.le
        simp only [hnot, ↓reduceIte]
      rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
      congr 1
      · rw [intervalIntegral.integral_of_le hy.1.le, intervalIntegral.integral_of_le hy.1.le,
          integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
        exact setIntegral_congr_fun measurableSet_Ioo fun _ hx ↦ by simp only [hx.2, ↓reduceIte]
      · rw [intervalIntegral.integral_of_le hy.2.le, intervalIntegral.integral_of_le hy.2.le,
          integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
        exact setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by
          have hnot : ¬x < y := not_lt.2 hx.1.le
          simp only [hnot, ↓reduceIte]
    rw [hsplit, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have hv_left : ∫ x in (0 : ℝ)..y, TauCeti.W1p.gradient (v : KimuraW12) x = kimuraContRep v y :=
      (kimuraContRep_eq_integral_gradient v (Ioo_subset_Icc_self hy)).symm
    have hv_right :
        ∫ x in y..(1 : ℝ), TauCeti.W1p.gradient (v : KimuraW12) x = -kimuraContRep v y := by
      have htot := TauCeti.W1p.intervalIntegral_gradient_eq_zero_of_mem_w1p0Submodule
        zero_le_one v.property
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (hgrad_ii.mono_set (uIcc_subset_uIcc left_mem_uIcc hy_mem))
        (hgrad_ii.mono_set (uIcc_subset_uIcc hy_mem right_mem_uIcc))
      linarith
    have hZ_split : (∫ s in (0 : ℝ)..y, Real.exp (kimuraPotential η β s)) +
        ∫ s in y..(1 : ℝ), Real.exp (kimuraPotential η β s) = greenNorm η β := by
      have hexp_c : ContinuousOn (fun s ↦ Real.exp (kimuraPotential η β s)) (Icc (0 : ℝ) 1) :=
        (Real.continuous_exp.comp (contDiff_kimuraPotential η β (n := 0)).continuous).continuousOn
      exact intervalIntegral.integral_add_adjacent_intervals
        ((hexp_c.mono (Icc_subset_Icc_right hy.2.le)).intervalIntegrable_of_Icc
          (μ := volume) hy.1.le)
        ((hexp_c.mono (Icc_subset_Icc_left hy.1.le)).intervalIntegrable_of_Icc
          (μ := volume) hy.2.le)
    rw [hv_left, hv_right]
    have hZ_ne : greenNorm η β ≠ 0 := (greenNorm_pos η β).ne'
    calc cL * kimuraContRep v y + cR * -kimuraContRep v y
        = (greenNorm η β)⁻¹ *
            ((∫ s in (0 : ℝ)..y, Real.exp (kimuraPotential η β s)) +
              ∫ s in y..(1 : ℝ), Real.exp (kimuraPotential η β s)) *
            kimuraContRep v y := by dsimp only [cL, cR]; ring
      _ = (greenNorm η β)⁻¹ * greenNorm η β * kimuraContRep v y := by rw [hZ_split]
      _ = kimuraContRep v y := by rw [inv_mul_cancel₀ hZ_ne, one_mul]

/-- Hilbert–Schmidt summability $\sum_{j=0}^\infty \lambda_j^{-2} < \infty$
of the Kimura spectrum. -/
theorem summable_inv_kimuraEigenval_sq (η β : ℝ) :
    Summable (fun j ↦ (kimuraEigenval η β j)⁻¹ ^ 2) := by
  obtain ⟨e₁, _, he₁, _, hexp⟩ := exists_exp_neg_potential_bounds η β
  obtain ⟨_, Mw, _, hMw, hw⟩ := exists_kimuraWeight_bounds η β
  have hZ := greenNorm_pos η β
  have hexp_c : ContinuousOn (fun s ↦ Real.exp (kimuraPotential η β s)) (Icc (0 : ℝ) 1) :=
    (Real.continuous_exp.comp (contDiff_kimuraPotential η β (n := 0)).continuous).continuousOn
  have hexp_le : ∀ s ∈ Icc (0 : ℝ) 1, Real.exp (kimuraPotential η β s) ≤ e₁⁻¹ := fun s hs ↦ by
    have h1 := (hexp s hs).1
    rw [Real.exp_neg] at h1
    exact (le_inv_comm₀ (Real.exp_pos _) he₁).2 h1
  set C := (greenNorm η β)⁻¹ * e₁⁻¹ ^ 2
  have hG_bound : ∀ {y x : ℝ}, y ∈ Ioo (0 : ℝ) 1 → x ∈ Ioo (0 : ℝ) 1 →
      (greenFun η β y x) ^ 2 ≤ C ^ 2 * (x * (1 - x)) * (y * (1 - y)) := fun {y x} hy hx ↦ by
    rw [greenFun_formula η β hy (Ioo_subset_Icc_self hx)]
    have hI1 : 0 ≤ ∫ s in (0 : ℝ)..min x y, Real.exp (kimuraPotential η β s) :=
      intervalIntegral.integral_nonneg (le_min hx.1.le hy.1.le) fun _ _ ↦ (Real.exp_pos _).le
    have hI2 : 0 ≤ ∫ s in max x y..(1 : ℝ), Real.exp (kimuraPotential η β s) :=
      intervalIntegral.integral_nonneg (max_le hx.2.le hy.2.le) fun _ _ ↦ (Real.exp_pos _).le
    have hI1_le : ∫ s in (0 : ℝ)..min x y, Real.exp (kimuraPotential η β s) ≤
        e₁⁻¹ * min x y := by
      have h1 := intervalIntegral.integral_mono_on (le_min hx.1.le hy.1.le)
        ((hexp_c.mono (Icc_subset_Icc_right (min_le_of_left_le hx.2.le))).intervalIntegrable_of_Icc
          (μ := volume) (le_min hx.1.le hy.1.le))
        intervalIntegrable_const fun s hs ↦
          hexp_le s ⟨hs.1, hs.2.trans (min_le_of_left_le hx.2.le)⟩
      simpa [mul_comm] using h1
    have hI2_le : ∫ s in max x y..(1 : ℝ), Real.exp (kimuraPotential η β s) ≤
        e₁⁻¹ * (1 - max x y) := by
      have h1 := intervalIntegral.integral_mono_on (max_le hx.2.le hy.2.le)
        ((hexp_c.mono (Icc_subset_Icc_left (le_max_of_le_left hx.1.le))).intervalIntegrable_of_Icc
          (μ := volume) (max_le hx.2.le hy.2.le))
        intervalIntegrable_const fun s hs ↦
          hexp_le s ⟨(le_max_of_le_left hx.1.le).trans hs.1, hs.2⟩
      simpa [mul_comm] using h1
    have hG_nn : 0 ≤ (greenNorm η β)⁻¹ *
        (∫ s in (0 : ℝ)..min x y, Real.exp (kimuraPotential η β s)) *
        (∫ s in max x y..(1 : ℝ), Real.exp (kimuraPotential η β s)) := by positivity
    have hG_le : (greenNorm η β)⁻¹ *
        (∫ s in (0 : ℝ)..min x y, Real.exp (kimuraPotential η β s)) *
        (∫ s in max x y..(1 : ℝ), Real.exp (kimuraPotential η β s)) ≤
        C * (min x y * (1 - max x y)) := by
      have hprod := mul_le_mul hI1_le hI2_le hI2
        (mul_nonneg (inv_pos.2 he₁).le (le_min hx.1.le hy.1.le))
      have hmul := mul_le_mul_of_nonneg_left hprod (inv_pos.2 hZ).le
      calc (greenNorm η β)⁻¹ * (∫ s in (0 : ℝ)..min x y, Real.exp (kimuraPotential η β s)) *
            (∫ s in max x y..(1 : ℝ), Real.exp (kimuraPotential η β s))
          = (greenNorm η β)⁻¹ * ((∫ s in (0 : ℝ)..min x y, Real.exp (kimuraPotential η β s)) *
              (∫ s in max x y..(1 : ℝ), Real.exp (kimuraPotential η β s))) := by ring
        _ ≤ (greenNorm η β)⁻¹ * ((e₁⁻¹ * min x y) * (e₁⁻¹ * (1 - max x y))) := hmul
        _ = C * (min x y * (1 - max x y)) := by dsimp only [C]; ring
    have hmin_sq : (min x y * (1 - max x y)) ^ 2 ≤ (x * (1 - x)) * (y * (1 - y)) := by
      have h1 : min x y * (1 - max x y) ≤ x * (1 - y) :=
        mul_le_mul (min_le_left x y) (sub_le_sub_left (le_max_right x y) 1)
          (sub_nonneg.2 (max_le hx.2.le hy.2.le)) hx.1.le
      have h2 : min x y * (1 - max x y) ≤ y * (1 - x) :=
        mul_le_mul (min_le_right x y) (sub_le_sub_left (le_max_left x y) 1)
          (sub_nonneg.2 (max_le hx.2.le hy.2.le)) hy.1.le
      have hnn : 0 ≤ min x y * (1 - max x y) :=
        mul_nonneg (le_min hx.1.le hy.1.le) (sub_nonneg.2 (max_le hx.2.le hy.2.le))
      calc (min x y * (1 - max x y)) ^ 2
          = (min x y * (1 - max x y)) * (min x y * (1 - max x y)) := sq _
        _ ≤ (x * (1 - y)) * (y * (1 - x)) :=
            mul_le_mul h1 h2 hnn (mul_nonneg hx.1.le (sub_nonneg.2 hy.2.le))
        _ = (x * (1 - x)) * (y * (1 - y)) := by ring
    calc ((greenNorm η β)⁻¹ * (∫ s in (0 : ℝ)..min x y, Real.exp (kimuraPotential η β s)) *
            (∫ s in max x y..(1 : ℝ), Real.exp (kimuraPotential η β s))) ^ 2
        ≤ (C * (min x y * (1 - max x y))) ^ 2 := pow_le_pow_left₀ hG_nn hG_le 2
      _ = C ^ 2 * (min x y * (1 - max x y)) ^ 2 := mul_pow _ _ 2
      _ ≤ C ^ 2 * ((x * (1 - x)) * (y * (1 - y))) := mul_le_mul_of_nonneg_left hmin_sq (sq_nonneg C)
      _ = C ^ 2 * (x * (1 - x)) * (y * (1 - y)) := by ring
  have hpt : ∀ (N : ℕ) {y : ℝ}, y ∈ Ioo (0 : ℝ) 1 →
      ∑ j ∈ Finset.range N, (kimuraEigenval η β j)⁻¹ ^ 2 *
        (kimuraWeight η β y * (eigenEta η β j y) ^ 2) ≤ C ^ 2 * Mw ^ 2 := by
    intro N y hy
    obtain ⟨g, hg_rep, hg_form⟩ := exists_greenH10 η β hy
    have hcoeff : ∀ j, ⟪eigenEtaLpBasis η β j, kimuraEmbed η β g⟫_ℝ =
        (kimuraEigenval η β j)⁻¹ * eigenEta η β j y := fun j ↦ by
      have h1 := kimuraForm_eigenEtaV η β j g
      rw [kimuraForm_symm η β, hg_form (eigenEtaV η β j), kimuraEmbed_eigenEtaV η β j,
        ← eigenEta_def] at h1
      have hlam_ne := (kimuraEigenval_pos η β j).ne'
      rw [real_inner_comm] at h1
      exact (eq_inv_mul_iff_mul_eq₀ hlam_ne).2 (by rw [real_inner_comm]; exact h1.symm)
    have hparse : HasSum (fun j ↦ (⟪eigenEtaLpBasis η β j, kimuraEmbed η β g⟫_ℝ) ^ 2)
        (‖kimuraEmbed η β g‖ ^ 2) := by
      have hp := (eigenEtaLpBasis η β).hasSum_inner_mul_inner
        (kimuraEmbed η β g) (kimuraEmbed η β g)
      rw [real_inner_self_eq_norm_sq] at hp
      exact hp.congr_fun fun _ ↦ by rw [real_inner_comm (kimuraEmbed η β g), sq]
    have hsum_le : ∑ j ∈ Finset.range N, ((kimuraEigenval η β j)⁻¹ * eigenEta η β j y) ^ 2 ≤
        ‖kimuraEmbed η β g‖ ^ 2 := by
      have hle := hparse.summable.sum_le_tsum (Finset.range N) (fun _ _ ↦ sq_nonneg _)
      rw [hparse.tsum_eq] at hle
      simpa [hcoeff] using hle
    have hnorm_g_le : ‖kimuraEmbed η β g‖ ^ 2 ≤ C ^ 2 * Mw * (y * (1 - y)) := by
      rw [← real_inner_self_eq_norm_sq, inner_kimuraEmbed]
      have hdom : IntegrableOn (fun _ : ℝ ↦ C ^ 2 * Mw * (y * (1 - y))) (Ioo (0 : ℝ) 1) :=
        integrableOn_const (by simp)
      have hint_g : IntegrableOn (fun x ↦ kimuraWeight η β x *
          (kimuraContRep g x * kimuraContRep g x)) (Ioo (0 : ℝ) 1) := by
        simpa [sq] using integrableOn_kimuraWeight_mul_sq η β g
      have hle_int := setIntegral_mono_ae_restrict hint_g hdom <| by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
        rw [hg_rep x (Ioo_subset_Icc_self hx), ← sq]
        have hpx : 0 < x * (1 - x) := mul_pos hx.1 (sub_pos.2 hx.2)
        calc kimuraWeight η β x * (greenFun η β y x) ^ 2
            ≤ (Mw / (x * (1 - x))) * (C ^ 2 * (x * (1 - x)) * (y * (1 - y))) :=
              mul_le_mul (hw x hx).2 (hG_bound hy hx) (sq_nonneg _) (div_nonneg hMw.le hpx.le)
          _ = C ^ 2 * Mw * (y * (1 - y)) := by
              have hcancel : Mw / (x * (1 - x)) * (x * (1 - x)) = Mw :=
                div_mul_cancel₀ Mw hpx.ne'
              calc (Mw / (x * (1 - x))) * (C ^ 2 * (x * (1 - x)) * (y * (1 - y)))
                  = (Mw / (x * (1 - x)) * (x * (1 - x))) * (C ^ 2 * (y * (1 - y))) := by ring
                _ = Mw * (C ^ 2 * (y * (1 - y))) := by rw [hcancel]
                _ = C ^ 2 * Mw * (y * (1 - y)) := by ring
      simpa [MeasureTheory.setIntegral_const, Real.volume_Ioo] using hle_int
    have hwy_le : kimuraWeight η β y * (y * (1 - y)) ≤ Mw := by
      have hpy : 0 < y * (1 - y) := mul_pos hy.1 (sub_pos.2 hy.2)
      have hmul := mul_le_mul_of_nonneg_right (hw y hy).2 hpy.le
      rwa [div_mul_cancel₀ _ hpy.ne'] at hmul
    calc ∑ j ∈ Finset.range N, (kimuraEigenval η β j)⁻¹ ^ 2 *
          (kimuraWeight η β y * (eigenEta η β j y) ^ 2)
        = kimuraWeight η β y *
            ∑ j ∈ Finset.range N, ((kimuraEigenval η β j)⁻¹ * eigenEta η β j y) ^ 2 := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ kimuraWeight η β y * ‖kimuraEmbed η β g‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hsum_le (kimuraWeight_pos η β hy).le
      _ ≤ kimuraWeight η β y * (C ^ 2 * Mw * (y * (1 - y))) :=
          mul_le_mul_of_nonneg_left hnorm_g_le (kimuraWeight_pos η β hy).le
      _ = C ^ 2 * Mw * (kimuraWeight η β y * (y * (1 - y))) := by ring
      _ ≤ C ^ 2 * Mw * Mw := mul_le_mul_of_nonneg_left hwy_le (by positivity)
      _ = C ^ 2 * Mw ^ 2 := by ring
  refine summable_of_sum_range_le (c := C ^ 2 * Mw ^ 2) (fun _ ↦ sq_nonneg _) fun N ↦ ?_
  have hint_j : ∀ j, IntegrableOn
      (fun y ↦ (kimuraEigenval η β j)⁻¹ ^ 2 * (kimuraWeight η β y * (eigenEta η β j y) ^ 2))
      (Ioo (0 : ℝ) 1) := fun j ↦
    (integrableOn_kimuraWeight_mul_sq η β (eigenEtaV η β j)).const_mul _
  have hsum_int : ∑ j ∈ Finset.range N, (kimuraEigenval η β j)⁻¹ ^ 2 =
      ∫ y in Ioo (0 : ℝ) 1, ∑ j ∈ Finset.range N,
        (kimuraEigenval η β j)⁻¹ ^ 2 * (kimuraWeight η β y * (eigenEta η β j y) ^ 2) := by
    rw [integral_finsetSum _ fun j _ ↦ hint_j j]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_const_mul]
    have h1 := integral_kimuraWeight_mul_eigenEta η β j j
    simp only [↓reduceIte] at h1
    have hsq : ∫ y in Ioo (0 : ℝ) 1, kimuraWeight η β y * (eigenEta η β j y) ^ 2 = 1 := by
      simpa [sq] using h1
    rw [hsq, mul_one]
  rw [hsum_int]
  have hle := setIntegral_mono_ae_restrict
    (integrable_finsetSum _ fun j _ ↦ hint_j j)
    (integrableOn_const (by simp))
    ((ae_restrict_mem measurableSet_Ioo).mono fun y hy ↦ hpt N hy)
  simpa [MeasureTheory.setIntegral_const, Real.volume_Ioo] using hle

/-- Weyl lower bound $c \sqrt{j + 1} \le \lambda_j$ on the Kimura eigenvalues. -/
theorem exists_sqrt_le_kimuraEigenval (η β : ℝ) :
    ∃ c > 0, ∀ j : ℕ, c * Real.sqrt ((j : ℝ) + 1) ≤ kimuraEigenval η β j := by
  have hsum := summable_inv_kimuraEigenval_sq η β
  set S := ∑' j, (kimuraEigenval η β j)⁻¹ ^ 2
  have hS_pos : 0 < S := by
    have h0 : (kimuraEigenval η β 0)⁻¹ ^ 2 ≤ S :=
      hsum.le_tsum 0 (fun _ _ ↦ sq_nonneg _)
    exact lt_of_lt_of_le (sq_pos_of_pos (inv_pos.2 (kimuraEigenval_pos η β 0))) h0
  refine ⟨(Real.sqrt S)⁻¹, inv_pos.2 (Real.sqrt_pos.2 hS_pos), fun j ↦ ?_⟩
  have hle_sum : ((j : ℝ) + 1) * (kimuraEigenval η β j)⁻¹ ^ 2 ≤ S := by
    have h1 : ∑ _i ∈ Finset.range (j + 1), (kimuraEigenval η β j)⁻¹ ^ 2 ≤
        ∑ i ∈ Finset.range (j + 1), (kimuraEigenval η β i)⁻¹ ^ 2 := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hij : i ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      have hinv : (kimuraEigenval η β j)⁻¹ ≤ (kimuraEigenval η β i)⁻¹ :=
        inv_anti₀ (kimuraEigenval_pos η β i) (monotone_kimuraEigenval η β hij)
      exact pow_le_pow_left₀ (inv_pos.2 (kimuraEigenval_pos η β j)).le hinv 2
    have h2 : ∑ i ∈ Finset.range (j + 1), (kimuraEigenval η β i)⁻¹ ^ 2 ≤ S :=
      hsum.sum_le_tsum (Finset.range (j + 1)) (fun _ _ ↦ sq_nonneg _)
    have hconst : ∑ _i ∈ Finset.range (j + 1), (kimuraEigenval η β j)⁻¹ ^ 2 =
        ((j : ℝ) + 1) * (kimuraEigenval η β j)⁻¹ ^ 2 := by
      simp [Finset.sum_const, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    linarith
  have hlam := kimuraEigenval_pos η β j
  have hsq : ((Real.sqrt S)⁻¹ * Real.sqrt ((j : ℝ) + 1)) ^ 2 ≤ (kimuraEigenval η β j) ^ 2 := by
    rw [mul_pow, inv_pow, Real.sq_sqrt hS_pos.le,
      Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (j : ℝ) + 1)]
    rw [inv_mul_le_iff₀ hS_pos]
    have hmul := mul_le_mul_of_nonneg_left hle_sum (sq_pos_of_pos hlam).le
    have hcancel : (kimuraEigenval η β j) ^ 2 * (((j : ℝ) + 1) * (kimuraEigenval η β j)⁻¹ ^ 2) =
        (j : ℝ) + 1 := by field_simp [hlam.ne']
    linarith
  have hnn : 0 ≤ (Real.sqrt S)⁻¹ * Real.sqrt ((j : ℝ) + 1) := by positivity
  nlinarith [sq_nonneg ((Real.sqrt S)⁻¹ * Real.sqrt ((j : ℝ) + 1) - kimuraEigenval η β j)]

/-- Heat-kernel spectral summability $\sum_j (1 + \lambda_j)^m e^{-\lambda_j t} < \infty$
for every $m \in \mathbb{N}$ and $t > 0$. -/
theorem summable_pow_mul_exp_neg_kimuraEigenval (η β : ℝ) (m : ℕ) {t : ℝ} (ht : 0 < t) :
    Summable (fun j ↦ (1 + kimuraEigenval η β j) ^ m * Real.exp (-kimuraEigenval η β j * t)) := by
  have hsum2 := summable_inv_kimuraEigenval_sq η β
  have hlam0_pos := kimuraEigenval_pos η β 0
  set k := m + 2
  set C := (2 : ℝ) ^ m * ((k.factorial : ℝ) / t ^ k) * (1 + (kimuraEigenval η β 0)⁻¹) ^ m
  refine Summable.of_nonneg_of_le (fun j ↦ ?_) (fun j ↦ ?_) (hsum2.mul_left C)
  · have hlam := kimuraEigenval_pos η β j; positivity
  have hlam := kimuraEigenval_pos η β j
  have hlam0 : kimuraEigenval η β 0 ≤ kimuraEigenval η β j :=
    monotone_kimuraEigenval η β (Nat.zero_le j)
  have h1plus : 1 + kimuraEigenval η β j ≤
      (1 + (kimuraEigenval η β 0)⁻¹) * kimuraEigenval η β j := by
    have h1 : 1 ≤ (kimuraEigenval η β 0)⁻¹ * kimuraEigenval η β j :=
      (one_le_inv_mul₀ hlam0_pos).2 hlam0
    nlinarith
  have hexp_bound : Real.exp (-kimuraEigenval η β j * t) ≤
      (k.factorial : ℝ) / (kimuraEigenval η β j * t) ^ k := by
    have hpos : 0 ≤ kimuraEigenval η β j * t := mul_nonneg hlam.le ht.le
    have hpow := Real.pow_div_factorial_le_exp (kimuraEigenval η β j * t) hpos k
    have hexp_eq : Real.exp (-kimuraEigenval η β j * t) =
        (Real.exp (kimuraEigenval η β j * t))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    rw [hexp_eq, div_eq_mul_inv]
    have h1 : (Real.exp (kimuraEigenval η β j * t))⁻¹ ≤
        ((kimuraEigenval η β j * t) ^ k / (k.factorial : ℝ))⁻¹ :=
      inv_anti₀ (div_pos (pow_pos (mul_pos hlam ht) k) (by positivity)) hpow
    rw [inv_div, div_eq_mul_inv] at h1
    exact h1
  have hpow_le : (1 + kimuraEigenval η β j) ^ m ≤
      (1 + (kimuraEigenval η β 0)⁻¹) ^ m * (kimuraEigenval η β j) ^ m := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) h1plus m
  have h2m : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
  calc (1 + kimuraEigenval η β j) ^ m * Real.exp (-kimuraEigenval η β j * t)
      ≤ ((1 + (kimuraEigenval η β 0)⁻¹) ^ m * (kimuraEigenval η β j) ^ m) *
          ((k.factorial : ℝ) / (kimuraEigenval η β j * t) ^ k) :=
        mul_le_mul hpow_le hexp_bound (Real.exp_pos _).le (by positivity)
    _ = ((k.factorial : ℝ) / t ^ k) * (1 + (kimuraEigenval η β 0)⁻¹) ^ m *
          (kimuraEigenval η β j)⁻¹ ^ 2 := by
        dsimp only [k]
        rw [mul_pow, pow_add]
        field_simp [hlam.ne', ht.ne']
    _ ≤ C * (kimuraEigenval η β j)⁻¹ ^ 2 := by
        dsimp only [C]
        have hnn : 0 ≤ ((k.factorial : ℝ) / t ^ k) * (1 + (kimuraEigenval η β 0)⁻¹) ^ m *
            (kimuraEigenval η β j)⁻¹ ^ 2 := by positivity
        nlinarith

/-! ### Polynomial $C^k([0, 1])$ bounds on primal and dual eigenmodes -/

private theorem iteratedDerivWithin_congr_set_of_eventuallyEq {r : ℕ} {f : ℝ → ℝ}
    {s t : Set ℝ} {x : ℝ} (h : s =ᶠ[𝓝 x] t) :
    iteratedDerivWithin r f s x = iteratedDerivWithin r f t x := by
  simp only [iteratedDerivWithin, iteratedFDerivWithin_congr_set h r]

private theorem abs_iteratedDerivWithin_mul_le {a b : ℝ} (hab : a < b) :
    ∀ (k : ℕ) {f g : ℝ → ℝ},
      ContDiffOn ℝ k f (Icc a b) → ContDiffOn ℝ k g (Icc a b) →
      ∀ {Mf Mg : ℝ}, 0 ≤ Mf → 0 ≤ Mg →
      (∀ i ≤ k, ∀ x ∈ Icc a b, |iteratedDerivWithin i f (Icc a b) x| ≤ Mf) →
      (∀ i ≤ k, ∀ x ∈ Icc a b, |iteratedDerivWithin i g (Icc a b) x| ≤ Mg) →
      ∀ x ∈ Icc a b, |iteratedDerivWithin k (fun y ↦ f y * g y) (Icc a b) x| ≤
        (2 : ℝ) ^ k * Mf * Mg := by
  intro k
  induction k with
  | zero =>
    intro f g _ _ Mf Mg hMf _ hf hg x hx
    simp only [iteratedDerivWithin_zero, pow_zero, one_mul, abs_mul]
    exact mul_le_mul (hf 0 le_rfl x hx) (hg 0 le_rfl x hx) (abs_nonneg _) hMf
  | succ k ih =>
    intro f g hf_cd hg_cd Mf Mg hMf hMg hf hg x hx
    have huniq := uniqueDiffOn_Icc hab
    have hf1 : ContDiffOn ℝ 1 f (Icc a b) := hf_cd.of_le (by exact_mod_cast Nat.succ_pos k)
    have hg1 : ContDiffOn ℝ 1 g (Icc a b) := hg_cd.of_le (by exact_mod_cast Nat.succ_pos k)
    have hf_k : ContDiffOn ℝ k f (Icc a b) := hf_cd.of_le (by exact_mod_cast Nat.le_succ k)
    have hg_k : ContDiffOn ℝ k g (Icc a b) := hg_cd.of_le (by exact_mod_cast Nat.le_succ k)
    have hf'_k : ContDiffOn ℝ k (derivWithin f (Icc a b)) (Icc a b) :=
      hf_cd.derivWithin huniq (by norm_cast)
    have hg'_k : ContDiffOn ℝ k (derivWithin g (Icc a b)) (Icc a b) :=
      hg_cd.derivWithin huniq (by norm_cast)
    have hd_mul : ∀ y ∈ Icc a b, derivWithin (fun z ↦ f z * g z) (Icc a b) y =
        derivWithin f (Icc a b) y * g y + f y * derivWithin g (Icc a b) y := fun y hy ↦ by
      have hdf := (hf1.differentiableOn one_ne_zero y hy).hasDerivWithinAt
      have hdg := (hg1.differentiableOn one_ne_zero y hy).hasDerivWithinAt
      exact (hdf.mul hdg).derivWithin (huniq y hy)
    rw [iteratedDerivWithin_succ', iteratedDerivWithin_congr hd_mul hx,
      iteratedDerivWithin_fun_add hx huniq ((hf'_k.mul hg_k) x hx) ((hf_k.mul hg'_k) x hx)]
    have h1 := ih hf'_k hg_k hMf hMg
      (fun i hi y hy ↦ by
        have hstep := hf (i + 1) (Nat.succ_le_succ hi) y hy
        rwa [iteratedDerivWithin_succ'] at hstep)
      (fun i hi y hy ↦ hg i (hi.trans (Nat.le_succ k)) y hy) x hx
    have h2 := ih hf_k hg'_k hMf hMg
      (fun i hi y hy ↦ hf i (hi.trans (Nat.le_succ k)) y hy)
      (fun i hi y hy ↦ by
        have hstep := hg (i + 1) (Nat.succ_le_succ hi) y hy
        rwa [iteratedDerivWithin_succ'] at hstep) x hx
    calc |iteratedDerivWithin k (fun y ↦ derivWithin f (Icc a b) y * g y) (Icc a b) x +
            iteratedDerivWithin k (fun y ↦ f y * derivWithin g (Icc a b) y) (Icc a b) x|
        ≤ |iteratedDerivWithin k (fun y ↦ derivWithin f (Icc a b) y * g y) (Icc a b) x| +
          |iteratedDerivWithin k (fun y ↦ f y * derivWithin g (Icc a b) y) (Icc a b) x| :=
          abs_add_le _ _
      _ ≤ (2 : ℝ) ^ k * Mf * Mg + (2 : ℝ) ^ k * Mf * Mg := add_le_add h1 h2
      _ = (2 : ℝ) ^ (k + 1) * Mf * Mg := by rw [pow_succ]; ring

private theorem exists_flux_alpha_Linf_bound (η β : ℝ) :
    ∃ C > 0, ∀ (j : ℕ), ∀ x ∈ Icc (0 : ℝ) 1,
      |eigenFlux η β j x| ≤ C * (1 + kimuraEigenval η β j) ^ 2 ∧
      |eigenAlpha η β j x| ≤ C * (1 + kimuraEigenval η β j) ^ 2 := by
  obtain ⟨_, Mw, _, hMw, hw⟩ := exists_kimuraWeight_bounds η β
  obtain ⟨Cgrad, hCgrad, hgrad_le⟩ := norm_gradient_eigenEtaV_sq_le η β
  obtain ⟨e₁, e₂, he₁, he₂, hexp⟩ := exists_exp_neg_potential_bounds η β
  have hexp_le : ∀ x ∈ Icc (0 : ℝ) 1, Real.exp (kimuraPotential η β x) ≤ e₁⁻¹ := fun x hx ↦ by
    have h1 := (hexp x hx).1
    rw [Real.exp_neg] at h1
    exact (le_inv_comm₀ (Real.exp_pos _) he₁).2 h1
  have hexp_ge : ∀ x ∈ Icc (0 : ℝ) 1, e₂⁻¹ ≤ Real.exp (kimuraPotential η β x) := fun x hx ↦ by
    have h1 := (hexp x hx).2
    rw [Real.exp_neg] at h1
    exact (inv_le_comm₀ he₂ (Real.exp_pos _)).2 h1
  have hint_half : ∫ x in (0 : ℝ)..1, x ^ (-(1 / 2 : ℝ)) = 2 := by
    have h1 := integral_rpow (a := (0 : ℝ)) (b := 1) (r := -(1 / 2 : ℝ)) (Or.inl (by norm_num))
    norm_num at h1; exact h1
  have hL1_alpha : ∀ j, ∫ y in (0 : ℝ)..1, |eigenAlpha η β j y| ≤
      8 * Mw * Real.sqrt Cgrad * (1 + kimuraEigenval η β j) := by
    intro j
    set G := ‖TauCeti.W1p.gradient (eigenEtaV η β j : KimuraW12)‖
    have hG_le : G ≤ Real.sqrt Cgrad * (1 + kimuraEigenval η β j) := by
      have hsq : G ^ 2 ≤ Cgrad * kimuraEigenval η β j := hgrad_le j
      have hlam := kimuraEigenval_pos η β j
      have hlam_sq : kimuraEigenval η β j ≤ (1 + kimuraEigenval η β j) ^ 2 := by nlinarith
      have h1 : G ^ 2 ≤ (Real.sqrt Cgrad * (1 + kimuraEigenval η β j)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hCgrad.le]
        exact hsq.trans (mul_le_mul_of_nonneg_left hlam_sq hCgrad.le)
      have hnn : 0 ≤ Real.sqrt Cgrad * (1 + kimuraEigenval η β j) := by positivity
      nlinarith [norm_nonneg (TauCeti.W1p.gradient (eigenEtaV η β j : KimuraW12)),
        sq_nonneg (G - Real.sqrt Cgrad * (1 + kimuraEigenval η β j))]
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    have hint_h : IntegrableOn (fun x : ℝ ↦ x ^ (-(1 / 2 : ℝ))) (Ioo (0 : ℝ) 1) := by
      rw [← integrableOn_Ioc_iff_integrableOn_Ioo,
        ← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      exact intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    have hint_1h : IntegrableOn (fun x : ℝ ↦ (1 - x) ^ (-(1 / 2 : ℝ))) (Ioo (0 : ℝ) 1) := by
      have hcomp := ((integrable_indicator_iff measurableSet_Ioo).2 hint_h).comp_sub_left (1 : ℝ)
      rw [← integrable_indicator_iff measurableSet_Ioo]
      refine hcomp.congr (ae_of_all _ fun x ↦ ?_)
      by_cases hx : x ∈ Ioo (0 : ℝ) 1
      · simp [indicator_of_mem hx, indicator_of_mem (show 1 - x ∈ Ioo (0 : ℝ) 1 from
          ⟨by linarith [hx.2], by linarith [hx.1]⟩)]
      · simp [indicator_of_notMem hx, indicator_of_notMem (show 1 - x ∉ Ioo (0 : ℝ) 1 from
          fun hm ↦ hx ⟨by linarith [hm.2], by linarith [hm.1]⟩)]
    have hsqrt_le : ∀ {a b : ℝ}, 0 < a → 1 / 2 ≤ b →
        Real.sqrt (2 * (a * b)) / (a * b) ≤ 2 * a ^ (-(1 / 2 : ℝ)) := fun {a b} ha hb ↦ by
      have hab : 0 < a * b := mul_pos ha (by linarith)
      have hsq_rpow : (a ^ (-(1 / 2 : ℝ))) ^ 2 = a⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le]; norm_num; exact Real.rpow_neg_one a
      have hsq : (Real.sqrt (2 * (a * b)) / (a * b)) ^ 2 ≤ (2 * a ^ (-(1 / 2 : ℝ))) ^ 2 := by
        rw [div_pow, Real.sq_sqrt (by positivity), mul_pow (2 : ℝ), hsq_rpow,
          div_le_iff₀ (sq_pos_of_pos hab)]
        have h2ab : 2 * (a * b) ≤ 2 ^ 2 * a⁻¹ * (a * b) ^ 2 := by field_simp [ha.ne']; nlinarith
        linarith
      have h1 : 0 ≤ Real.sqrt (2 * (a * b)) / (a * b) := by positivity
      have h2 : 0 ≤ 2 * a ^ (-(1 / 2 : ℝ)) := by positivity
      nlinarith [sq_nonneg (Real.sqrt (2 * (a * b)) / (a * b) - 2 * a ^ (-(1 / 2 : ℝ)))]
    have hpt : ∀ x ∈ Ioo (0 : ℝ) 1, |eigenAlpha η β j x| ≤
        2 * Mw * G * (x ^ (-(1 / 2 : ℝ)) + (1 - x) ^ (-(1 / 2 : ℝ))) := fun x hx ↦ by
      rw [eigenAlpha_eq_raw η β j hx, eigenAlphaRaw_def, abs_mul,
        abs_of_pos (kimuraWeight_pos η β hx)]
      have hpx : 0 < x * (1 - x) := mul_pos hx.1 (sub_pos.2 hx.2)
      have hη_abs : |eigenEta η β j x| ≤ Real.sqrt (2 * (x * (1 - x))) * G := by
        have hsq := kimuraContRep_sq_le_two_mul_x_one_sub_mul_norm_gradient_sq
          (eigenEtaV η β j) (Ioo_subset_Icc_self hx)
        rw [← eigenEta_def] at hsq
        have hnn : 0 ≤ Real.sqrt (2 * (x * (1 - x))) * G := by positivity
        nlinarith [sq_abs (eigenEta η β j x),
          Real.sq_sqrt (show 0 ≤ 2 * (x * (1 - x)) by positivity),
          sq_nonneg (|eigenEta η β j x| - Real.sqrt (2 * (x * (1 - x))) * G)]
      have hinv_le : Real.sqrt (2 * (x * (1 - x))) / (x * (1 - x)) ≤
          2 * (x ^ (-(1 / 2 : ℝ)) + (1 - x) ^ (-(1 / 2 : ℝ))) := by
        by_cases hhalf : x ≤ 1 / 2
        · linarith [hsqrt_le hx.1 (by linarith : (1 / 2 : ℝ) ≤ 1 - x),
            Real.rpow_nonneg (sub_pos.2 hx.2).le (-(1 / 2 : ℝ))]
        · have h1 := hsqrt_le (sub_pos.2 hx.2) (by linarith : (1 / 2 : ℝ) ≤ x)
          rw [mul_comm (1 - x) x] at h1
          linarith [Real.rpow_nonneg hx.1.le (-(1 / 2 : ℝ))]
      calc kimuraWeight η β x * |eigenEta η β j x|
          ≤ (Mw / (x * (1 - x))) * (Real.sqrt (2 * (x * (1 - x))) * G) :=
            mul_le_mul (hw x hx).2 hη_abs (abs_nonneg _) (div_nonneg hMw.le hpx.le)
        _ = (Mw * G) * (Real.sqrt (2 * (x * (1 - x))) / (x * (1 - x))) := by ring
        _ ≤ (Mw * G) * (2 * (x ^ (-(1 / 2 : ℝ)) + (1 - x) ^ (-(1 / 2 : ℝ)))) :=
            mul_le_mul_of_nonneg_left hinv_le (mul_nonneg hMw.le (norm_nonneg _))
        _ = 2 * Mw * G * (x ^ (-(1 / 2 : ℝ)) + (1 - x) ^ (-(1 / 2 : ℝ))) := by ring
    have hdom_int : IntegrableOn (fun x : ℝ ↦
        2 * Mw * G * (x ^ (-(1 / 2 : ℝ)) + (1 - x) ^ (-(1 / 2 : ℝ)))) (Ioo (0 : ℝ) 1) :=
      (hint_h.add hint_1h).const_mul (2 * Mw * G)
    have hle := setIntegral_mono_ae_restrict
      ((contDiffOn_eigenAlpha η β j).continuousOn.abs.integrableOn_Icc.mono_set
        Ioo_subset_Icc_self)
      hdom_int
      ((ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ hpt x hx)
    have hval_1 : ∫ x in Ioo (0 : ℝ) 1, x ^ (-(1 / 2 : ℝ)) = 2 := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
      exact hint_half
    have hval_2 : ∫ x in Ioo (0 : ℝ) 1, (1 - x) ^ (-(1 / 2 : ℝ)) = 2 := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_comp_sub_left (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ))) 1,
        sub_self, sub_zero]
      exact hint_half
    have hrhs_val : ∫ x in Ioo (0 : ℝ) 1,
        2 * Mw * G * (x ^ (-(1 / 2 : ℝ)) + (1 - x) ^ (-(1 / 2 : ℝ))) = 8 * Mw * G := by
      rw [integral_const_mul, integral_add hint_h hint_1h, hval_1, hval_2]; ring
    rw [hrhs_val] at hle
    exact hle.trans (by
      have hmul := mul_le_mul_of_nonneg_left hG_le (show 0 ≤ 8 * Mw by positivity)
      linarith)
  set CF := 8 * Mw * Real.sqrt Cgrad
  have hCF_pos : 0 < CF := by positivity
  have hF_bound : ∀ j, ∀ x ∈ Icc (0 : ℝ) 1,
      |eigenFlux η β j x| ≤ CF * (1 + kimuraEigenval η β j) ^ 2 := by
    intro j x hx
    have hmean_zero :
        ∫ z in (0 : ℝ)..1, Real.exp (kimuraPotential η β z) * eigenFlux η β j z = 0 := by
      rw [← eigenEta_eq_integral_exp_mul_eigenFlux η β j (right_mem_Icc.2 zero_le_one),
        eigenEta_one η β j]
    have hexists_zero : ∃ x₀ ∈ Icc (0 : ℝ) 1, eigenFlux η β j x₀ = 0 := by
      have hcont_ef : ContinuousOn
          (fun z ↦ Real.exp (kimuraPotential η β z) * eigenFlux η β j z) (Icc (0 : ℝ) 1) :=
        (Real.continuous_exp.comp
          (contDiff_kimuraPotential η β (n := 0)).continuous).continuousOn.mul
          (continuousOn_eigenFlux η β j)
      by_contra hno
      push Not at hno
      have hsign : (∀ z ∈ Icc (0 : ℝ) 1, 0 < eigenFlux η β j z) ∨
          (∀ z ∈ Icc (0 : ℝ) 1, eigenFlux η β j z < 0) := by
        rcases lt_or_gt_of_ne (hno 0 (left_mem_Icc.2 zero_le_one)) with hneg | hpos
        · right
          intro z hz
          by_contra hge
          have h0 : 0 ∈ Icc (eigenFlux η β j 0) (eigenFlux η β j z) := ⟨hneg.le, le_of_not_gt hge⟩
          obtain ⟨c, hcI, hc0⟩ := intermediate_value_Icc hz.1
            ((continuousOn_eigenFlux η β j).mono (Icc_subset_Icc_right hz.2)) h0
          exact hno c ⟨hcI.1, hcI.2.trans hz.2⟩ hc0
        · left
          intro z hz
          by_contra hle
          have h0 : 0 ∈ Icc (eigenFlux η β j z) (eigenFlux η β j 0) := ⟨le_of_not_gt hle, hpos.le⟩
          obtain ⟨c, hcI, hc0⟩ := intermediate_value_Icc' hz.1
            ((continuousOn_eigenFlux η β j).mono (Icc_subset_Icc_right hz.2)) h0
          exact hno c ⟨hcI.1, hcI.2.trans hz.2⟩ hc0
      rcases hsign with hpos | hneg
      · have hgt : 0 < ∫ z in (0 : ℝ)..1,
            Real.exp (kimuraPotential η β z) * eigenFlux η β j z :=
          intervalIntegral.integral_pos zero_lt_one hcont_ef
            (fun z hz ↦ (mul_pos (Real.exp_pos _) (hpos z (Ioc_subset_Icc_self hz))).le)
            ⟨0, left_mem_Icc.2 zero_le_one, mul_pos (Real.exp_pos _)
              (hpos 0 (left_mem_Icc.2 zero_le_one))⟩
        linarith
      · have hlt : 0 < ∫ z in (0 : ℝ)..1,
            -(Real.exp (kimuraPotential η β z) * eigenFlux η β j z) :=
          intervalIntegral.integral_pos zero_lt_one hcont_ef.neg
            (fun z hz ↦ (neg_pos.2 (mul_neg_of_pos_of_neg (Real.exp_pos _)
              (hneg z (Ioc_subset_Icc_self hz)))).le)
            ⟨0, left_mem_Icc.2 zero_le_one,
              neg_pos.2 (mul_neg_of_pos_of_neg (Real.exp_pos _)
                (hneg 0 (left_mem_Icc.2 zero_le_one)))⟩
        rw [intervalIntegral.integral_neg] at hlt
        linarith
    obtain ⟨x₀, hx₀, hFx₀⟩ := hexists_zero
    have hα_cont := (contDiffOn_eigenAlpha η β j).continuousOn
    have hdiff : eigenFlux η β j x =
        -kimuraEigenval η β j * ∫ y in x₀..x, eigenAlpha η β j y := by
      have h1 := eigenFlux_eq_integral_eigenAlpha η β j hx
      have h2 := eigenFlux_eq_integral_eigenAlpha η β j hx₀
      have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        ((hα_cont.mono (uIcc_subset_Icc (left_mem_Icc.2 zero_le_one) hx₀)).intervalIntegrable)
        ((hα_cont.mono (uIcc_subset_Icc hx₀ hx)).intervalIntegrable)
      rw [h1, ← hadd, mul_add]
      linarith
    have hint_le : |∫ y in x₀..x, eigenAlpha η β j y| ≤
        ∫ y in (0 : ℝ)..1, |eigenAlpha η β j y| := by
      rcases le_total x₀ x with hle | hle
      · refine (intervalIntegral.abs_integral_le_integral_abs hle).trans ?_
        rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le zero_le_one]
        exact setIntegral_mono_set
          (hα_cont.abs.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
          (ae_of_all _ fun _ ↦ abs_nonneg _)
          (Eventually.of_forall (Ioc_subset_Ioc hx₀.1 hx.2))
      · rw [intervalIntegral.integral_symm, abs_neg]
        refine (intervalIntegral.abs_integral_le_integral_abs hle).trans ?_
        rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le zero_le_one]
        exact setIntegral_mono_set
          (hα_cont.abs.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
          (ae_of_all _ fun _ ↦ abs_nonneg _)
          (Eventually.of_forall (Ioc_subset_Ioc hx.1 hx₀.2))
    have hlam := kimuraEigenval_pos η β j
    rw [hdiff, abs_mul, abs_neg, abs_of_pos hlam]
    have hlam_le : kimuraEigenval η β j ≤ 1 + kimuraEigenval η β j := by linarith
    calc kimuraEigenval η β j * |∫ y in x₀..x, eigenAlpha η β j y|
        ≤ (1 + kimuraEigenval η β j) * (CF * (1 + kimuraEigenval η β j)) :=
          mul_le_mul hlam_le (hint_le.trans (hL1_alpha j)) (abs_nonneg _) (by positivity)
      _ = CF * (1 + kimuraEigenval η β j) ^ 2 := by ring
  set C := max CF ((4 * e₂ / e₁) * CF)
  refine ⟨C, lt_of_lt_of_le hCF_pos (le_max_left _ _), fun j x hx ↦ ⟨?_, ?_⟩⟩
  · exact (hF_bound j x hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  · have hbound_α : |eigenAlpha η β j x| ≤
        (4 * e₂ / e₁ * CF) * (1 + kimuraEigenval η β j) ^ 2 := by
      by_cases hhalf : x ≤ 1 / 2
      · have hxL : x ∈ Icc (0 : ℝ) (3 / 4) := ⟨hx.1, by linarith⟩
        rw [eigenAlpha_eq_left η β j hxL, abs_mul,
          abs_of_pos (inv_pos.2 (mul_pos (Real.exp_pos _) (by linarith [hxL.2])))]
        have hinv_le : (Real.exp (kimuraPotential η β x) * (1 - x))⁻¹ ≤ 4 * e₂ := by
          calc (Real.exp (kimuraPotential η β x) * (1 - x))⁻¹
              ≤ (e₂⁻¹ * (1 / 4 : ℝ))⁻¹ := inv_anti₀ (mul_pos (inv_pos.2 he₂) (by norm_num))
                (mul_le_mul (hexp_ge x hx) (by linarith [hxL.2]) (by norm_num)
                  (Real.exp_pos _).le)
            _ = 4 * e₂ := by field_simp [he₂.ne']
        have hint_le : |∫ s in (0 : ℝ)..1,
            Real.exp (kimuraPotential η β (s * x)) * eigenFlux η β j (s * x)| ≤
            e₁⁻¹ * (CF * (1 + kimuraEigenval η β j) ^ 2) := by
          have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
            (f := fun s ↦ Real.exp (kimuraPotential η β (s * x)) * eigenFlux η β j (s * x))
            (C := e₁⁻¹ * (CF * (1 + kimuraEigenval η β j) ^ 2)) fun s hs ↦ by
              rw [uIoc_of_le zero_le_one] at hs
              have hsx : s * x ∈ Icc (0 : ℝ) 1 :=
                ⟨mul_nonneg hs.1.le hx.1, by nlinarith [hs.1, hs.2, hx.1, hx.2]⟩
              rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
              exact mul_le_mul (hexp_le _ hsx) (hF_bound j _ hsx) (abs_nonneg _)
                (inv_pos.2 he₁).le
          rw [Real.norm_eq_abs] at hnorm; simpa using hnorm
        calc (Real.exp (kimuraPotential η β x) * (1 - x))⁻¹ *
              |∫ s in (0 : ℝ)..1, Real.exp (kimuraPotential η β (s * x)) * eigenFlux η β j (s * x)|
            ≤ (4 * e₂) * (e₁⁻¹ * (CF * (1 + kimuraEigenval η β j) ^ 2)) :=
              mul_le_mul hinv_le hint_le (abs_nonneg _) (by positivity)
          _ = (4 * e₂ / e₁ * CF) * (1 + kimuraEigenval η β j) ^ 2 := by ring
      · have hxR : x ∈ Icc (1 / 4 : ℝ) 1 := ⟨by linarith, hx.2⟩
        rw [eigenAlpha_eq_right η β j hxR, abs_mul, abs_neg,
          abs_of_pos (inv_pos.2 (mul_pos (Real.exp_pos _) (by linarith [hxR.1])))]
        have hinv_le : (Real.exp (kimuraPotential η β x) * x)⁻¹ ≤ 4 * e₂ := by
          calc (Real.exp (kimuraPotential η β x) * x)⁻¹
              ≤ (e₂⁻¹ * (1 / 4 : ℝ))⁻¹ := inv_anti₀ (mul_pos (inv_pos.2 he₂) (by norm_num))
                (mul_le_mul (hexp_ge x hx) hxR.1 (by norm_num) (Real.exp_pos _).le)
            _ = 4 * e₂ := by field_simp [he₂.ne']
        have hint_le : |∫ s in (0 : ℝ)..1,
            Real.exp (kimuraPotential η β (1 - s * (1 - x))) *
              eigenFlux η β j (1 - s * (1 - x))| ≤
            e₁⁻¹ * (CF * (1 + kimuraEigenval η β j) ^ 2) := by
          have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
            (f := fun s ↦ Real.exp (kimuraPotential η β (1 - s * (1 - x))) *
              eigenFlux η β j (1 - s * (1 - x)))
            (C := e₁⁻¹ * (CF * (1 + kimuraEigenval η β j) ^ 2)) fun s hs ↦ by
              rw [uIoc_of_le zero_le_one] at hs
              have hsz : 1 - s * (1 - x) ∈ Icc (0 : ℝ) 1 :=
                ⟨by nlinarith [hs.1, hs.2, hx.1, hx.2], by nlinarith [hs.1, hx.2]⟩
              rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
              exact mul_le_mul (hexp_le _ hsz) (hF_bound j _ hsz) (abs_nonneg _)
                (inv_pos.2 he₁).le
          rw [Real.norm_eq_abs] at hnorm; simpa using hnorm
        calc (Real.exp (kimuraPotential η β x) * x)⁻¹ *
              |∫ s in (0 : ℝ)..1,
                Real.exp (kimuraPotential η β (1 - s * (1 - x))) *
                  eigenFlux η β j (1 - s * (1 - x))|
            ≤ (4 * e₂) * (e₁⁻¹ * (CF * (1 + kimuraEigenval η β j) ^ 2)) :=
              mul_le_mul hinv_le hint_le (abs_nonneg _) (by positivity)
          _ = (4 * e₂ / e₁ * CF) * (1 + kimuraEigenval η β j) ^ 2 := by ring
    exact hbound_α.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))

private theorem exists_sup_iteratedDerivWithin_le {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f (Icc a b)) (k : ℕ) :
    ∃ M > 0, ∀ i ≤ k, ∀ x ∈ Icc a b, |iteratedDerivWithin i f (Icc a b) x| ≤ M := by
  have h1 : ∀ i : ℕ, ∃ Mi > 0, ∀ x ∈ Icc a b, |iteratedDerivWithin i f (Icc a b) x| ≤ Mi := by
    intro i
    have hcont : ContinuousOn (iteratedDerivWithin i f (Icc a b)) (Icc a b) :=
      (hf.of_le (by simp : (i : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))).continuousOn_iteratedDerivWithin
        (by rfl) (uniqueDiffOn_Icc hab)
    obtain ⟨xmax, _, hxmax⟩ := isCompact_Icc.exists_isMaxOn ⟨a, left_mem_Icc.2 hab.le⟩ hcont.abs
    exact ⟨|iteratedDerivWithin i f (Icc a b) xmax| + 1, by positivity,
      fun x hx ↦ (hxmax hx).trans (by linarith)⟩
  choose Mi hMi_pos hMi using h1
  have hsum_nn : 0 ≤ (Finset.range (k + 1)).sum Mi :=
    Finset.sum_nonneg fun n _ ↦ (hMi_pos n).le
  refine ⟨(Finset.range (k + 1)).sum Mi + 1, by linarith, fun i hi x hx ↦ ?_⟩
  have hmem : i ∈ Finset.range (k + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le hi)
  have hle : Mi i ≤ (Finset.range (k + 1)).sum Mi :=
    Finset.single_le_sum (fun n _ ↦ (hMi_pos n).le) hmem
  exact (hMi i x hx).trans (by linarith)

private theorem exists_iteratedDerivWithin_flux_alpha_bound (η β : ℝ) :
    ∀ k : ℕ, ∃ C > 0, ∀ (j : ℕ), ∀ i ≤ k, ∀ x ∈ Icc (0 : ℝ) 1,
      |iteratedDerivWithin i (eigenFlux η β j) (Icc (0 : ℝ) 1) x| ≤
        C * (1 + kimuraEigenval η β j) ^ (i + 2) ∧
      |iteratedDerivWithin i (eigenAlpha η β j) (Icc (0 : ℝ) 1) x| ≤
        C * (1 + kimuraEigenval η β j) ^ (i + 2) := by
  intro k
  induction k with
  | zero =>
    obtain ⟨C, hC, hbound⟩ := exists_flux_alpha_Linf_bound η β
    refine ⟨C, hC, fun j i hi x hx ↦ ?_⟩
    obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hi
    simpa [iteratedDerivWithin_zero] using hbound j x hx
  | succ k ih =>
    obtain ⟨Ck, hCk, hih⟩ := ih
    have hexp_cd : ContDiffOn ℝ (∞ : WithTop ℕ∞)
        (fun z ↦ Real.exp (kimuraPotential η β z)) (Icc (0 : ℝ) 1) :=
      (contDiff_kimuraPotential η β).exp.contDiffOn
    have hmL_cd : ContDiffOn ℝ (∞ : WithTop ℕ∞)
        (fun x ↦ (Real.exp (kimuraPotential η β x) * (1 - x))⁻¹) (Icc (0 : ℝ) (3 / 4)) :=
      ((hexp_cd.mono (Icc_subset_Icc_right (by norm_num))).mul
        (contDiffOn_const.sub contDiffOn_id)).inv
        fun x hx ↦ by dsimp only [id]; exact (mul_pos (Real.exp_pos _) (by linarith [hx.2])).ne'
    have hmR_cd : ContDiffOn ℝ (∞ : WithTop ℕ∞)
        (fun x ↦ -(Real.exp (kimuraPotential η β x) * x)⁻¹) (Icc (1 / 4 : ℝ) 1) :=
      (((hexp_cd.mono (Icc_subset_Icc_left (by norm_num))).mul contDiffOn_id).inv
        fun x hx ↦ by
          dsimp only [id]; exact (mul_pos (Real.exp_pos _) (by linarith [hx.1])).ne').neg
    obtain ⟨Me, hMe, hMe_le⟩ := exists_sup_iteratedDerivWithin_le zero_lt_one hexp_cd (k + 1)
    obtain ⟨ML, hML, hML_le⟩ := exists_sup_iteratedDerivWithin_le (by norm_num : (0 : ℝ) < 3 / 4)
      hmL_cd (k + 1)
    obtain ⟨MR, _, hMR_le⟩ := exists_sup_iteratedDerivWithin_le (by norm_num : (1 / 4 : ℝ) < 1)
      hmR_cd (k + 1)
    set M := max ML MR
    have hM_pos : 0 < M := lt_of_lt_of_le hML (le_max_left _ _)
    set Cnext := max Ck ((2 : ℝ) ^ (k + 1) * M * ((2 : ℝ) ^ (k + 1) * Me * Ck))
    refine ⟨Cnext, lt_of_lt_of_le hCk (le_max_left _ _), fun j i hi x hx ↦ ?_⟩
    have hlam := kimuraEigenval_pos η β j
    rcases lt_or_eq_of_le hi with hlt | rfl
    · have hi' : i ≤ k := Nat.lt_succ_iff.1 hlt
      exact ⟨(hih j i hi' x hx).1.trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)),
        (hih j i hi' x hx).2.trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))⟩
    · have huniq01 := uniqueDiffOn_Icc zero_lt_one
      have hF_step : ∀ y ∈ Icc (0 : ℝ) 1,
          |iteratedDerivWithin (k + 1) (eigenFlux η β j) (Icc (0 : ℝ) 1) y| ≤
            Ck * (1 + kimuraEigenval η β j) ^ (k + 1 + 2) := fun y hy ↦ by
        have hdF : ∀ z ∈ Icc (0 : ℝ) 1,
            derivWithin (eigenFlux η β j) (Icc (0 : ℝ) 1) z =
              -kimuraEigenval η β j * eigenAlpha η β j z := fun z hz ↦
          (hasDerivWithinAt_eigenFlux η β j hz).derivWithin (huniq01 z hz)
        rw [iteratedDerivWithin_succ', iteratedDerivWithin_congr hdF hy,
          iteratedDerivWithin_const_mul_field, abs_mul, abs_neg, abs_of_pos hlam]
        have hlam_le : kimuraEigenval η β j ≤ 1 + kimuraEigenval η β j := by linarith
        calc kimuraEigenval η β j * |iteratedDerivWithin k (eigenAlpha η β j) (Icc (0 : ℝ) 1) y|
            ≤ (1 + kimuraEigenval η β j) * (Ck * (1 + kimuraEigenval η β j) ^ (k + 2)) :=
              mul_le_mul hlam_le (hih j k le_rfl y hy).2 (abs_nonneg _) (by positivity)
          _ = Ck * (1 + kimuraEigenval η β j) ^ (k + 1 + 2) := by ring
      have hF_all : ∀ r ≤ k + 1, ∀ y ∈ Icc (0 : ℝ) 1,
          |iteratedDerivWithin r (eigenFlux η β j) (Icc (0 : ℝ) 1) y| ≤
            Ck * (1 + kimuraEigenval η β j) ^ (k + 1 + 2) := fun r hr y hy ↦ by
        rcases lt_or_eq_of_le hr with hlt | rfl
        · have hge1 : (1 : ℝ) ≤ 1 + kimuraEigenval η β j := by linarith
          exact (hih j r (Nat.lt_succ_iff.1 hlt) y hy).1.trans
            (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hge1 (by omega)) hCk.le)
        · exact hF_step y hy
      have hG_all : ∀ r ≤ k + 1, ∀ y ∈ Icc (0 : ℝ) 1,
          |iteratedDerivWithin r
            (fun z ↦ Real.exp (kimuraPotential η β z) * eigenFlux η β j z) (Icc (0 : ℝ) 1) y| ≤
            (2 : ℝ) ^ (k + 1) * Me * (Ck * (1 + kimuraEigenval η β j) ^ (k + 1 + 2)) :=
        fun r hr y hy ↦ by
          have h1 := abs_iteratedDerivWithin_mul_le zero_lt_one r
            (hexp_cd.of_le (by simp)) ((contDiffOn_eigenFlux η β j).of_le (by simp))
            hMe.le (by positivity : 0 ≤ Ck * (1 + kimuraEigenval η β j) ^ (k + 1 + 2))
            (fun i hi z hz ↦ hMe_le i (hi.trans hr) z hz)
            (fun i hi z hz ↦ hF_all i (hi.trans hr) z hz) y hy
          have h2r : (2 : ℝ) ^ r ≤ (2 : ℝ) ^ (k + 1) := pow_le_pow_right₀ (by norm_num) hr
          calc |iteratedDerivWithin r
                (fun z ↦ Real.exp (kimuraPotential η β z) * eigenFlux η β j z) (Icc (0 : ℝ) 1) y|
              ≤ (2 : ℝ) ^ r * Me * (Ck * (1 + kimuraEigenval η β j) ^ (k + 1 + 2)) := h1
            _ ≤ (2 : ℝ) ^ (k + 1) * Me * (Ck * (1 + kimuraEigenval η β j) ^ (k + 1 + 2)) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2r hMe.le) (by positivity)
      have hα_step : |iteratedDerivWithin (k + 1) (eigenAlpha η β j) (Icc (0 : ℝ) 1) x| ≤
          ((2 : ℝ) ^ (k + 1) * M * ((2 : ℝ) ^ (k + 1) * Me * Ck)) *
            (1 + kimuraEigenval η β j) ^ (k + 1 + 2) := by
        set B := (2 : ℝ) ^ (k + 1) * Me * (Ck * (1 + kimuraEigenval η β j) ^ (k + 1 + 2))
        have hB_nn : 0 ≤ B := by positivity
        by_cases hhalf : x ≤ 1 / 2
        · have hxL : x ∈ Icc (0 : ℝ) (3 / 4) := ⟨hx.1, by linarith⟩
          have hsubL : Icc (0 : ℝ) (3 / 4) ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right (by norm_num)
          have heq_sub : ∀ r : ℕ, ∀ f : ℝ → ℝ, ∀ y, y < 3 / 4 →
              iteratedDerivWithin r f (Icc (0 : ℝ) 1) y =
                iteratedDerivWithin r f (Icc (0 : ℝ) (3 / 4)) y := fun r f y hy ↦ by
            have hev : (Icc (0 : ℝ) 1 : Set ℝ) =ᶠ[𝓝 y] Icc (0 : ℝ) (3 / 4) :=
              Filter.eventually_of_mem (Iio_mem_nhds hy) fun _ hz ↦
                ⟨fun h1 ↦ ⟨h1.1, hz.le⟩, fun h2 ↦ hsubL h2⟩
            exact iteratedDerivWithin_congr_set_of_eventuallyEq hev
          have hG_cdL : ContDiffOn ℝ (k + 1 : ℕ)
              (fun z ↦ Real.exp (kimuraPotential η β z) * eigenFlux η β j z)
              (Icc (0 : ℝ) (3 / 4)) :=
            ((hexp_cd.mul (contDiffOn_eigenFlux η β j)).of_le (by simp)).mono hsubL
          have hHL := fun r (hr : r ≤ k + 1) ↦
            contDiffOn_hadamard_pow_Icc (by norm_num : (0 : ℝ) < 3 / 4) r 0
              (hG_cdL.of_le (by exact_mod_cast hr))
          have hHL_bound : ∀ r ≤ k + 1, ∀ y ∈ Icc (0 : ℝ) (3 / 4),
              |iteratedDerivWithin r (fun z ↦ ∫ s in (0 : ℝ)..1,
                Real.exp (kimuraPotential η β (s * z)) * eigenFlux η β j (s * z))
                (Icc (0 : ℝ) (3 / 4)) y| ≤ B := by
            intro r hr y hy
            have hcongr_H : (fun z ↦ ∫ s in (0 : ℝ)..1,
                  Real.exp (kimuraPotential η β (s * z)) * eigenFlux η β j (s * z)) =
                fun z ↦ ∫ s in (0 : ℝ)..1,
                  s ^ 0 * (Real.exp (kimuraPotential η β (s * z)) * eigenFlux η β j (s * z)) :=
              funext fun _ ↦ by simp
            rw [hcongr_H, (hHL r hr).2 y hy]
            have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
              (f := fun s ↦ s ^ (0 + r) * iteratedDerivWithin r
                (fun z ↦ Real.exp (kimuraPotential η β z) * eigenFlux η β j z)
                (Icc (0 : ℝ) (3 / 4)) (s * y))
              (C := B) fun s hs ↦ by
                rw [uIoc_of_le zero_le_one] at hs
                have hsyL : s * y ∈ Icc (0 : ℝ) (3 / 4) :=
                  ⟨mul_nonneg hs.1.le hy.1, by nlinarith [hs.1, hs.2, hy.1, hy.2]⟩
                have hsy_eq : iteratedDerivWithin r
                    (fun z ↦ Real.exp (kimuraPotential η β z) * eigenFlux η β j z)
                    (Icc (0 : ℝ) (3 / 4)) (s * y) =
                    iteratedDerivWithin r
                      (fun z ↦ Real.exp (kimuraPotential η β z) * eigenFlux η β j z)
                      (Icc (0 : ℝ) 1) (s * y) := by
                  by_cases hlt : s * y < 3 / 4
                  · exact (heq_sub r _ (s * y) hlt).symm
                  · have h1 := (hG_cdL.of_le (by exact_mod_cast hr :
                        (r : WithTop ℕ∞) ≤ (k + 1 : ℕ))).continuousOn_iteratedDerivWithin
                      (by rfl) (uniqueDiffOn_Icc (by norm_num))
                    have h2 := (((hexp_cd.mul (contDiffOn_eigenFlux η β j)).of_le (by simp :
                        (r : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))).continuousOn_iteratedDerivWithin
                      (by rfl) huniq01).mono hsubL
                    have heq_34 : s * y = 3 / 4 := le_antisymm hsyL.2 (le_of_not_gt hlt)
                    rw [heq_34]
                    have ht1 := (h1 (3 / 4) (right_mem_Icc.2 (by norm_num))).mono_left
                      (nhdsWithin_le_iff.2 (Icc_mem_nhdsLT (by norm_num)))
                    have ht2 := (h2 (3 / 4) (right_mem_Icc.2 (by norm_num))).mono_left
                      (nhdsWithin_le_iff.2 (Icc_mem_nhdsLT (by norm_num)))
                    have hev : iteratedDerivWithin r
                        (fun w ↦ Real.exp (kimuraPotential η β w) * eigenFlux η β j w)
                        (Icc (0 : ℝ) (3 / 4)) =ᶠ[𝓝[<] (3 / 4 : ℝ)]
                        iteratedDerivWithin r
                          (fun w ↦ Real.exp (kimuraPotential η β w) * eigenFlux η β j w)
                          (Icc (0 : ℝ) 1) :=
                      Filter.eventually_of_mem (Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 3 / 4))
                        fun z hz ↦ (heq_sub r _ z hz.2).symm
                    exact tendsto_nhds_unique ht1 (ht2.congr' hev.symm)
                rw [hsy_eq, Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hs.1.le _)]
                calc s ^ (0 + r) * |iteratedDerivWithin r
                      (fun z ↦ Real.exp (kimuraPotential η β z) * eigenFlux η β j z)
                      (Icc (0 : ℝ) 1) (s * y)|
                    ≤ 1 * B := mul_le_mul (pow_le_one₀ hs.1.le hs.2)
                      (hG_all r hr (s * y) (hsubL hsyL)) (abs_nonneg _) zero_le_one
                  _ = B := one_mul B
            rw [Real.norm_eq_abs] at hnorm; simpa using hnorm
          rw [heq_sub (k + 1) (eigenAlpha η β j) x (by linarith),
            iteratedDerivWithin_congr (fun _ hy ↦ eigenAlpha_eq_left η β j hy) hxL]
          have hmul := abs_iteratedDerivWithin_mul_le (by norm_num : (0 : ℝ) < 3 / 4) (k + 1)
            (hmL_cd.of_le (by simp))
            ((hHL (k + 1) le_rfl).1.congr fun _ _ ↦ by simp)
            hM_pos.le hB_nn
            (fun r hr y hy ↦ (hML_le r hr y hy).trans (le_max_left _ _))
            hHL_bound x hxL
          simpa [B, mul_assoc] using hmul
        · have hxR : x ∈ Icc (1 / 4 : ℝ) 1 := ⟨by linarith, hx.2⟩
          have hsubR : Icc (1 / 4 : ℝ) 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_left (by norm_num)
          have heq_subR : ∀ r : ℕ, ∀ f : ℝ → ℝ, ∀ y, 1 / 4 < y →
              iteratedDerivWithin r f (Icc (0 : ℝ) 1) y =
                iteratedDerivWithin r f (Icc (1 / 4 : ℝ) 1) y := fun r f y hy ↦ by
            have hev : (Icc (0 : ℝ) 1 : Set ℝ) =ᶠ[𝓝 y] Icc (1 / 4 : ℝ) 1 :=
              Filter.eventually_of_mem (Ioi_mem_nhds hy) fun _ hz ↦
                ⟨fun h1 ↦ ⟨hz.le, h1.2⟩, fun h2 ↦ hsubR h2⟩
            exact iteratedDerivWithin_congr_set_of_eventuallyEq hev
          let gR : ℝ → ℝ :=
            fun t ↦ Real.exp (kimuraPotential η β (1 - t)) * eigenFlux η β j (1 - t)
          have hgR_cd : ContDiffOn ℝ (k + 1 : ℕ) gR (Icc (0 : ℝ) (3 / 4)) :=
            ((hexp_cd.mul (contDiffOn_eigenFlux η β j)).of_le (by simp)).comp
              (contDiffOn_const.sub contDiffOn_id) fun _ ht ↦
                ⟨by linarith [ht.2], by linarith [ht.1]⟩
          have hHR := fun r (hr : r ≤ k + 1) ↦
            contDiffOn_hadamard_pow_Icc (by norm_num : (0 : ℝ) < 3 / 4) r 0
              (hgR_cd.of_le (by exact_mod_cast hr))
          have hHR_comp_cd : ContDiffOn ℝ (k + 1 : ℕ)
              (fun z ↦ ∫ s in (0 : ℝ)..1,
                Real.exp (kimuraPotential η β (1 - s * (1 - z))) *
                  eigenFlux η β j (1 - s * (1 - z)))
              (Icc (1 / 4 : ℝ) 1) := by
            let hfun : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..1, gR (s * t)
            have hhfun : ContDiffOn ℝ (k + 1 : ℕ) hfun (Icc (0 : ℝ) (3 / 4)) :=
              (hHR (k + 1) le_rfl).1.congr fun _ _ ↦ by simp [hfun]
            have hsub : ContDiffOn ℝ (k + 1 : ℕ) (fun z : ℝ ↦ 1 - z) (Icc (1 / 4 : ℝ) 1) :=
              contDiffOn_const.sub contDiffOn_id
            exact (hhfun.comp hsub fun _ hy ↦ ⟨by linarith [hy.2], by linarith [hy.1]⟩).congr
              fun _ _ ↦ by simp [hfun, gR]
          have hstep_sub : ∀ (m : ℕ) (f : ℝ → ℝ) {a b : ℝ},
              ∀ y, iteratedDerivWithin m (fun z ↦ f (1 - z)) (Icc (1 - b) (1 - a)) y =
                (-1 : ℝ) ^ m * iteratedDerivWithin m f (Icc a b) (1 - y) := by
            intro m f a b y
            have hv : (1 : ℝ) +ᵥ -(Icc (1 - b) (1 - a)) = Icc a b := by
              ext z
              simp only [Set.mem_vadd_set, Set.mem_neg, mem_Icc, vadd_eq_add]
              constructor
              · rintro ⟨w, ⟨hw1, hw2⟩, rfl⟩; constructor <;> linarith
              · intro ⟨hz1, hz2⟩; exact ⟨z - 1, ⟨by linarith, by linarith⟩, by ring⟩
            have h1 := congr_fun (iteratedDerivWithin_comp_const_sub (𝕜 := ℝ) (n := m) (f := f)
              (s := Icc (1 - b) (1 - a)) 1) y
            simpa [hv, smul_eq_mul] using h1
          have hgR_deriv : ∀ r ≤ k + 1, ∀ t ∈ Icc (0 : ℝ) (3 / 4),
              |iteratedDerivWithin r gR (Icc (0 : ℝ) (3 / 4)) t| ≤ B := by
            intro r hr t ht
            have h1 := hstep_sub r
              (fun z ↦ Real.exp (kimuraPotential η β z) * eigenFlux η β j z)
              (a := 1 / 4) (b := 1) t
            have h1' : iteratedDerivWithin r gR (Icc (0 : ℝ) (3 / 4)) t =
                (-1 : ℝ) ^ r * iteratedDerivWithin r
                  (fun z ↦ Real.exp (kimuraPotential η β z) * eigenFlux η β j z)
                  (Icc (1 / 4 : ℝ) 1) (1 - t) := by
              have heq_set : Icc ((1 : ℝ) - 1) (1 - 1 / 4) = Icc (0 : ℝ) (3 / 4) := by norm_num
              rw [heq_set] at h1; exact h1
            have heq_I : iteratedDerivWithin r
                (fun z ↦ Real.exp (kimuraPotential η β z) * eigenFlux η β j z)
                (Icc (1 / 4 : ℝ) 1) (1 - t) =
                iteratedDerivWithin r
                  (fun z ↦ Real.exp (kimuraPotential η β z) * eigenFlux η β j z)
                  (Icc (0 : ℝ) 1) (1 - t) := by
              have h1t : 1 - t ∈ Icc (1 / 4 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
              by_cases hgt : 1 / 4 < 1 - t
              · exact (heq_subR r _ (1 - t) hgt).symm
              · have h1t_eq : 1 - t = 1 / 4 := le_antisymm (le_of_not_gt hgt) h1t.1
                rw [h1t_eq]
                have hcd1 := (((hexp_cd.mul (contDiffOn_eigenFlux η β j)).mono hsubR).of_le
                  (by simp : (r : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))).continuousOn_iteratedDerivWithin
                  (by rfl) (uniqueDiffOn_Icc (by norm_num))
                have hcd2 := (((hexp_cd.mul (contDiffOn_eigenFlux η β j)).of_le
                  (by simp : (r : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))).continuousOn_iteratedDerivWithin
                  (by rfl) huniq01).mono hsubR
                have ht1 := (hcd1 (1 / 4) (left_mem_Icc.2 (by norm_num))).mono_left
                  (nhdsWithin_le_iff.2 (Icc_mem_nhdsGT (by norm_num)))
                have ht2 := (hcd2 (1 / 4) (left_mem_Icc.2 (by norm_num))).mono_left
                  (nhdsWithin_le_iff.2 (Icc_mem_nhdsGT (by norm_num)))
                have hev : iteratedDerivWithin r
                    (fun z ↦ Real.exp (kimuraPotential η β z) * eigenFlux η β j z)
                    (Icc (1 / 4 : ℝ) 1) =ᶠ[𝓝[>] (1 / 4 : ℝ)]
                    iteratedDerivWithin r
                      (fun z ↦ Real.exp (kimuraPotential η β z) * eigenFlux η β j z)
                      (Icc (0 : ℝ) 1) :=
                  Filter.eventually_of_mem (Ioo_mem_nhdsGT (by norm_num : (1 / 4 : ℝ) < 1))
                    fun z hz ↦ (heq_subR r _ z hz.1).symm
                exact tendsto_nhds_unique ht1 (ht2.congr' hev.symm)
            rw [h1', heq_I, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
            exact hG_all r hr (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
          have hHR_bound : ∀ r ≤ k + 1, ∀ y ∈ Icc (1 / 4 : ℝ) 1,
              |iteratedDerivWithin r (fun z ↦ ∫ s in (0 : ℝ)..1,
                Real.exp (kimuraPotential η β (1 - s * (1 - z))) *
                  eigenFlux η β j (1 - s * (1 - z)))
                (Icc (1 / 4 : ℝ) 1) y| ≤ B := by
            intro r hr y hy
            have hcomp_eq : iteratedDerivWithin r (fun z ↦ ∫ s in (0 : ℝ)..1,
                  Real.exp (kimuraPotential η β (1 - s * (1 - z))) *
                    eigenFlux η β j (1 - s * (1 - z)))
                  (Icc (1 / 4 : ℝ) 1) y =
                (-1 : ℝ) ^ r * iteratedDerivWithin r
                  (fun t ↦ ∫ s in (0 : ℝ)..1, s ^ 0 * gR (s * t))
                  (Icc (0 : ℝ) (3 / 4)) (1 - y) := by
              have hfun : (fun z ↦ ∫ s in (0 : ℝ)..1,
                    Real.exp (kimuraPotential η β (1 - s * (1 - z))) *
                      eigenFlux η β j (1 - s * (1 - z))) =
                  fun z ↦ (fun t ↦ ∫ s in (0 : ℝ)..1, s ^ 0 * gR (s * t)) (1 - z) :=
                funext fun _ ↦ by simp [gR]
              rw [hfun]
              have h1 := hstep_sub r (fun t ↦ ∫ s in (0 : ℝ)..1, s ^ 0 * gR (s * t))
                (a := 0) (b := 3 / 4) y
              have heq_set : Icc ((1 : ℝ) - 3 / 4) (1 - 0) = Icc (1 / 4 : ℝ) 1 := by norm_num
              rw [heq_set] at h1; exact h1
            rw [hcomp_eq, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
              (hHR r hr).2 (1 - y) ⟨by linarith [hy.2], by linarith [hy.1]⟩]
            have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
              (f := fun s ↦ s ^ (0 + r) * iteratedDerivWithin r gR (Icc (0 : ℝ) (3 / 4))
                (s * (1 - y))) (C := B) fun s hs ↦ by
                rw [uIoc_of_le zero_le_one] at hs
                have hst : s * (1 - y) ∈ Icc (0 : ℝ) (3 / 4) :=
                  ⟨mul_nonneg hs.1.le (by linarith [hy.2]), by nlinarith [hs.1, hs.2, hy.1, hy.2]⟩
                rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hs.1.le _)]
                calc s ^ (0 + r) * |iteratedDerivWithin r gR (Icc (0 : ℝ) (3 / 4)) (s * (1 - y))|
                    ≤ 1 * B := mul_le_mul (pow_le_one₀ hs.1.le hs.2)
                      (hgR_deriv r hr _ hst) (abs_nonneg _) zero_le_one
                  _ = B := one_mul B
            rw [Real.norm_eq_abs] at hnorm; simpa using hnorm
          rw [heq_subR (k + 1) (eigenAlpha η β j) x (by linarith),
            iteratedDerivWithin_congr (fun _ hy ↦ eigenAlpha_eq_right η β j hy) hxR]
          have hmul := abs_iteratedDerivWithin_mul_le (by norm_num : (1 / 4 : ℝ) < 1) (k + 1)
            (hmR_cd.of_le (by simp)) hHR_comp_cd hM_pos.le hB_nn
            (fun r hr y hy ↦ (hMR_le r hr y hy).trans (le_max_right _ _))
            hHR_bound x hxR
          simpa [B, mul_assoc] using hmul
      exact ⟨(hF_step x hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)),
        hα_step.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))⟩

/-- Polynomial $C^k([0, 1])$ bound on the dual eigenmodes:
$|\alpha_j^{(k)}(x)| \le C (1 + \lambda_j)^{k + 2}$ uniformly on $[0, 1]$. -/
theorem exists_iteratedDerivWithin_eigenAlpha_bound (η β : ℝ) (k : ℕ) :
    ∃ C > 0, ∀ (j : ℕ), ∀ x ∈ Icc (0 : ℝ) 1,
      |iteratedDerivWithin k (eigenAlpha η β j) (Icc (0 : ℝ) 1) x| ≤
        C * (1 + kimuraEigenval η β j) ^ (k + 2) := by
  obtain ⟨C, hC, hbound⟩ := exists_iteratedDerivWithin_flux_alpha_bound η β k
  exact ⟨C, hC, fun j x hx ↦ (hbound j k le_rfl x hx).2⟩

/-- Polynomial $C^k([0, 1])$ bound on the primal eigenmodes:
$|\eta_j^{(k)}(x)| \le C (1 + \lambda_j)^{k + 2}$ uniformly on $[0, 1]$. -/
theorem exists_iteratedDerivWithin_eigenEta_bound (η β : ℝ) (k : ℕ) :
    ∃ C > 0, ∀ (j : ℕ), ∀ x ∈ Icc (0 : ℝ) 1,
      |iteratedDerivWithin k (eigenEta η β j) (Icc (0 : ℝ) 1) x| ≤
        C * (1 + kimuraEigenval η β j) ^ (k + 2) := by
  obtain ⟨C, hC, hbound⟩ := exists_iteratedDerivWithin_flux_alpha_bound η β k
  have hexp_cd : ContDiffOn ℝ (∞ : WithTop ℕ∞)
      (fun z ↦ Real.exp (kimuraPotential η β z)) (Icc (0 : ℝ) 1) :=
    (contDiff_kimuraPotential η β).exp.contDiffOn
  obtain ⟨Me, hMe, hMe_le⟩ := exists_sup_iteratedDerivWithin_le zero_lt_one hexp_cd k
  cases k with
  | zero =>
    refine ⟨Me * C, mul_pos hMe hC, fun j x hx ↦ ?_⟩
    simp only [iteratedDerivWithin_zero, zero_add]
    rw [eigenEta_eq_integral_exp_mul_eigenFlux η β j hx]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := x)
      (f := fun z ↦ Real.exp (kimuraPotential η β z) * eigenFlux η β j z)
      (C := Me * (C * (1 + kimuraEigenval η β j) ^ 2)) fun z hz ↦ by
        rw [uIoc_of_le hx.1] at hz
        have hzI : z ∈ Icc (0 : ℝ) 1 := ⟨hz.1.le, hz.2.trans hx.2⟩
        rw [Real.norm_eq_abs, abs_mul]
        have h1 := hMe_le 0 le_rfl z hzI
        have h2 := (hbound j 0 le_rfl z hzI).1
        simp only [iteratedDerivWithin_zero, zero_add] at h1 h2
        exact mul_le_mul h1 h2 (abs_nonneg _) hMe.le
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hx.1] at hnorm
    calc |∫ z in (0 : ℝ)..x, Real.exp (kimuraPotential η β z) * eigenFlux η β j z|
        ≤ Me * (C * (1 + kimuraEigenval η β j) ^ 2) * x := hnorm
      _ ≤ Me * (C * (1 + kimuraEigenval η β j) ^ 2) * 1 :=
          mul_le_mul_of_nonneg_left hx.2 (by positivity)
      _ = Me * C * (1 + kimuraEigenval η β j) ^ 2 := by ring
  | succ k =>
    refine ⟨(2 : ℝ) ^ k * Me * C, by positivity, fun j x hx ↦ ?_⟩
    have hlam := kimuraEigenval_pos η β j
    rw [iteratedDerivWithin_succ',
      iteratedDerivWithin_congr (fun _ hy ↦ derivWithin_eigenEta η β j hy) hx]
    have hge1 : (1 : ℝ) ≤ 1 + kimuraEigenval η β j := by linarith
    have h1 := abs_iteratedDerivWithin_mul_le zero_lt_one k
      (hexp_cd.of_le (by simp)) ((contDiffOn_eigenFlux η β j).of_le (by simp))
      hMe.le (by positivity : 0 ≤ C * (1 + kimuraEigenval η β j) ^ (k + 1 + 2))
      (fun i hi y hy ↦ hMe_le i (hi.trans (Nat.le_succ k)) y hy)
      (fun i hi y hy ↦ (hbound j i (hi.trans (Nat.le_succ k)) y hy).1.trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hge1 (by omega)) hC.le)) x hx
    simpa [mul_assoc] using h1

end KimuraDrift
