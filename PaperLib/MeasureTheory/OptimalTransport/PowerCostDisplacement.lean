/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.WithDensity
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import PaperLib.MeasureTheory.OptimalTransport.PowerCostApproximation
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Convex.MongeAmpere.Interpolation
import TauCeti.Analysis.Matrix.MinkowskiDeterminant
import TauCeti.MeasureTheory.OptimalTransport.Brenier
import TauCeti.MeasureTheory.OptimalTransport.Cost.Basic

/-!
# Displacement Interpolation Density Bounds for Power-Cost Optimal Transport

This module proves displacement interpolation $L^\infty$ density bounds on $\mathbb{R}^p$
for optimal transport with $\ell_q^r$ power costs ($1 < q < \infty$, $1 < r < \infty$)
unconditionally under standard Lean axioms, together with a direct Brenier proof in the quadratic
Euclidean case $(q, r) = (2, 2)$, a non-trivial translation witness for arbitrary $(p, q, r)$, and
a negative sharpness counterexample at $r = 1 / 2 < 1$.

## Main results

* `PaperLib.MeasureTheory.gangboMcCann_powerCost_displacement_density_le`:
  existence of a measurable optimal transport map $T : \mathbb{R}^p \to \mathbb{R}^p$ attaining
  the $\ell_q^r$ Wasserstein cost between bounded probability densities $f_1 \le M_1$ and
  $f_2 \le M_2$ and preserving the uniform density envelope $\max(M_1, M_2)$ along linear
  displacement interpolants $(1 - t) y + t T(y)$ for all $t \in (0, 1)$.
* `PaperLib.MeasureTheory.quadratic_powerCost_displacement_density_le`: unconditional proof of the
  $(q, r) = (2, 2)$ case under standard Lean axioms via Brenier's theorem, Monge–Ampère
  interpolation, and Minkowski's determinant inequality.
* `PaperLib.MeasureTheory.translation_powerCost_displacement_density_le`: positive non-trivial
  witness for translations $f_2(y) = f_1(y - v)$ and $T(y) = y + v$ across all $p \in \mathbb{N}$,
  $1 < q$, and $1 < r$.
* `PaperLib.MeasureTheory.not_powerCost_displacement_density_le_of_r_lt_one`: negative sharpness
  witness at $(p, q, r) = (1, 2, 1 / 2)$ showing that the uniform interpolant density bound fails
  when $1 < r$ is dropped.

## References

* W. Gangbo and R. J. McCann, *The geometry of optimal transportation*, Acta Math. **177** (1996),
  no. 2, 113–161, Theorems 1.2 and 4.4, doi:10.1007/BF02392620.
* S. Ohta, *Finsler interpolation inequalities*, Calc. Var. Partial Differential Equations **36**
  (2009), no. 2, 211–249, Theorem 1.1.
* C. Villani, *Optimal Transport: Old and New*, Springer (2008), Theorems 10.28 and 17.15.
* Edgar Dobriban, *Solving a Research Problem in Mathematical Statistics with AI Assistance*,
  arXiv:2511.18828 (2025) (source licensed under CC BY 4.0).

## Tags

optimal transport, displacement interpolation, Wasserstein distance, Gangbo-McCann, Brenier
-/

public section

noncomputable section

open Filter MeasureTheory Set

namespace PaperLib.MeasureTheory

open scoped ENNReal NNReal Topology Gradient

/-! ### 1. Gangbo–McCann Power-Cost Displacement Density Bound -/

/-- **Gangbo–McCann–Ohta–Villani Power-Cost Displacement Density Bound**
(W. Gangbo and R. J. McCann, *The geometry of optimal transportation*, Acta Math. **177** (1996),
no. 2, 113–161, Theorem 1.2 & Theorem 4.4, `doi:10.1007/BF02392620`; S. Ohta, *Finsler
interpolation inequalities*, Calc. Var. Partial Differential Equations **36** (2009), no. 2,
211–249, Theorem 1.1; C. Villani, *Optimal Transport: Old and New*, Springer (2008), Theorems 10.28
& 17.15):

For $1 \le p$, $1 < q < \infty$, and $1 < r$, let $f_1, f_2 : \mathbb{R}^p \to \mathbb{R}$ be
bounded probability densities with $f_1 \le M_1$ and $f_2 \le M_2$ whose pushforwards to
$\ell_q^p$ have finite $W_{q,r}$ Wasserstein distance. Because $z \mapsto \|z\|_q^r$ is strictly
convex and superlinear on $\mathbb{R}^p$ for $1 < q < \infty$ and $1 < r$, there exists a Borel
measurable optimal transport map $T : \mathbb{R}^p \to \mathbb{R}^p$ pushing $f_1 \, dx$ to
$f_2 \, dx$ that attains the $W_{q,r}^r$ transport cost and satisfies the displacement
interpolation density bound $((1 - t)\,\mathrm{id} + t T)_\#(f_1 \, dx) \le \max(M_1, M_2)\,dx$
for every $t \in (0, 1)$. -/
theorem gangboMcCann_powerCost_displacement_density_le
    {p : ℕ} (hp : 1 ≤ p) {q : ℝ≥0∞} (hq1 : 1 < q) (hq_top : q ≠ ∞)
    {r : ℝ} (hr : 1 < r) {M₁ M₂ : ℝ}
    {f₁ f₂ : EuclideanSpace ℝ (Fin p) → ℝ}
    (hf₁_nonneg : ∀ x, 0 ≤ f₁ x) (hf₁_int : Integrable f₁ volume)
    (hf₁_one : ∫ x, f₁ x = 1)
    (hf₂_nonneg : ∀ x, 0 ≤ f₂ x) (hf₂_int : Integrable f₂ volume)
    (hf₂_one : ∫ x, f₂ x = 1)
    (hf₁_bdd : ∀ x, f₁ x ≤ M₁) (hf₂_bdd : ∀ x, f₂ x ≤ M₂)
    (hfin : TauCeti.wassersteinEDist (ENNReal.ofReal r)
      ((volume.withDensity fun x ↦ ENNReal.ofReal (f₁ x)).map
        (WithLp.toLp q ∘ WithLp.ofLp))
      ((volume.withDensity fun x ↦ ENNReal.ofReal (f₂ x)).map
        (WithLp.toLp q ∘ WithLp.ofLp)) ≠ ∞) :
    ∃ T : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p),
      Measurable T ∧
      (volume.withDensity fun x ↦ ENNReal.ofReal (f₁ x)).map T =
        volume.withDensity (fun x ↦ ENNReal.ofReal (f₂ x)) ∧
      Integrable
        (fun y ↦ ‖WithLp.toLp q (WithLp.ofLp (T y - y))‖ ^ r * f₁ y) volume ∧
      ENNReal.ofReal
          (∫ y, ‖WithLp.toLp q (WithLp.ofLp (T y - y))‖ ^ r * f₁ y) ≤
        TauCeti.wassersteinEDist (ENNReal.ofReal r)
          ((volume.withDensity fun x ↦ ENNReal.ofReal (f₁ x)).map
            (WithLp.toLp q ∘ WithLp.ofLp))
          ((volume.withDensity fun x ↦ ENNReal.ofReal (f₂ x)).map
            (WithLp.toLp q ∘ WithLp.ofLp)) ^ r ∧
      ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        (volume.withDensity fun x ↦ ENNReal.ofReal (f₁ x)).map
          (fun y ↦ (1 - t) • y + t • T y) ≤
          ENNReal.ofReal (max M₁ M₂) • volume :=
  powerCost_displacement_density_le hp hq1 hq_top hr hf₁_nonneg hf₁_int hf₁_one hf₂_nonneg hf₂_int
    hf₂_one hf₁_bdd hf₂_bdd hfin

/-! ### 2. Unconditional Quadratic Euclidean Case `(q, r) = (2, 2)` -/

section QuadraticCase

private lemma isProbabilityMeasure_withDensity_ofReal {p : ℕ}
    {f : EuclideanSpace ℝ (Fin p) → ℝ}
    (hf_nonneg : ∀ x, 0 ≤ f x) (hf_int : Integrable f volume)
    (hf_one : ∫ x, f x = 1) :
    IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) :=
  ⟨by rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal hf_int (ae_of_all _ hf_nonneg), hf_one,
    ENNReal.ofReal_one]⟩

/-- **Unconditional `(q, r) = (2, 2)` Displacement Interpolation Density Bound.**
For any bounded probability densities `f₁ ≤ M₁` and `f₂ ≤ M₂` on `EuclideanSpace ℝ (Fin p)` at
finite `W_2` distance, the Brenier optimal transport map `T` attains the `W_2^2` transport cost
and satisfies `((1 - t) id + t T)_# (f₁ dx) ≤ max M₁ M₂ dx` for all `t ∈ (0, 1)`. -/
theorem quadratic_powerCost_displacement_density_le {p : ℕ} {M₁ M₂ : ℝ}
    {f₁ f₂ : EuclideanSpace ℝ (Fin p) → ℝ}
    (hf₁_nonneg : ∀ x, 0 ≤ f₁ x) (hf₁_int : Integrable f₁ volume)
    (hf₁_one : ∫ x, f₁ x = 1)
    (hf₂_nonneg : ∀ x, 0 ≤ f₂ x) (hf₂_int : Integrable f₂ volume)
    (hf₂_one : ∫ x, f₂ x = 1)
    (hf₁_bdd : ∀ x, f₁ x ≤ M₁) (hf₂_bdd : ∀ x, f₂ x ≤ M₂)
    (hfin : TauCeti.wassersteinEDist 2
      (volume.withDensity fun x ↦ ENNReal.ofReal (f₁ x))
      (volume.withDensity fun x ↦ ENNReal.ofReal (f₂ x)) ≠ ∞) :
    ∃ T : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p),
      Measurable T ∧
      (volume.withDensity fun x ↦ ENNReal.ofReal (f₁ x)).map T =
        volume.withDensity (fun x ↦ ENNReal.ofReal (f₂ x)) ∧
      Integrable (fun y ↦ ‖T y - y‖ ^ (2 : ℝ) * f₁ y) volume ∧
      ENNReal.ofReal (∫ y, ‖T y - y‖ ^ (2 : ℝ) * f₁ y) ≤
        TauCeti.wassersteinEDist 2
          (volume.withDensity fun x ↦ ENNReal.ofReal (f₁ x))
          (volume.withDensity fun x ↦ ENNReal.ofReal (f₂ x)) ^ (2 : ℝ) ∧
      ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        (volume.withDensity fun x ↦ ENNReal.ofReal (f₁ x)).map
          (fun y ↦ (1 - t) • y + t • T y) ≤
          ENNReal.ofReal (max M₁ M₂) • volume := by
  let E := EuclideanSpace ℝ (Fin p)
  set μ : Measure E := volume.withDensity fun x ↦ ENNReal.ofReal (f₁ x)
  set ν : Measure E := volume.withDensity fun x ↦ ENNReal.ofReal (f₂ x)
  have : IsProbabilityMeasure μ :=
    isProbabilityMeasure_withDensity_ofReal hf₁_nonneg hf₁_int hf₁_one
  have : IsProbabilityMeasure ν :=
    isProbabilityMeasure_withDensity_ofReal hf₂_nonneg hf₂_int hf₂_one
  have hμ_ac : μ ≪ volume := withDensity_absolutelyContinuous _ _
  have hν_ac : ν ≪ volume := withDensity_absolutelyContinuous _ _
  have hcost_fin : TauCeti.transportCost
      (fun z : E × E ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)) μ ν ≠ ∞ := by
    have h2 := TauCeti.wassersteinEDist_rpow_eq_transportCost measurable_edist two_ne_zero
      ENNReal.ofNat_ne_top μ ν
    rw [ENNReal.toReal_ofNat, funext TauCeti.edist_rpow_two_eq_two_mul_ofReal_norm_sub_sq_div_two,
      TauCeti.transportCost_const_mul two_ne_zero ENNReal.ofNat_ne_top] at h2
    refine fun htop ↦ ENNReal.rpow_ne_top_of_nonneg zero_le_two hfin ?_
    rw [h2, htop, ENNReal.mul_top two_ne_zero]
  open TauCeti in
  obtain ⟨u, hconv, _, hbot, hT_opt, H, hH, h_interp⟩ :=
    exists_isKantorovichOptimalTransportMap_gradient_and_rnDeriv_ae_eq_map_smul_add_smul_gradient
      (ρ := volume) hμ_ac hcost_fin
  set T : E → E := ∇ fun x ↦ (u x).toReal
  have hT_meas : Measurable T := TauCeti.measurable_gradient _
  have hopt_half : TauCeti.IsOptimalCoupling
      (fun z : E × E ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)) (TauCeti.graphPlan T μ) μ ν :=
    (TauCeti.isKantorovichOptimalTransportMap_iff_isOptimalCoupling_graphPlan hT_opt.toHasLaw
      (by fun_prop)).1 hT_opt
  have h2 := TauCeti.wassersteinEDist_rpow_eq_transportCost measurable_edist two_ne_zero
    ENNReal.ofNat_ne_top μ ν
  rw [ENNReal.toReal_ofNat, funext TauCeti.edist_rpow_two_eq_two_mul_ofReal_norm_sub_sq_div_two,
    TauCeti.transportCost_const_mul two_ne_zero ENNReal.ofNat_ne_top, ← hopt_half.lintegral_eq,
    ← lintegral_const_mul' 2 _ ENNReal.ofNat_ne_top] at h2
  have hlint : ∫⁻ y, ‖T y - y‖ₑ ^ 2 ∂μ = TauCeti.wassersteinEDist 2 μ ν ^ (2 : ℝ) := by
    calc ∫⁻ y, ‖T y - y‖ₑ ^ 2 ∂μ
        = ∫⁻ a : E × E, 2 * ENNReal.ofReal (‖a.1 - a.2‖ ^ 2 / 2) ∂TauCeti.graphPlan T μ := by
          rw [TauCeti.graphPlan_def, lintegral_map (by fun_prop) (by fun_prop)]
          refine lintegral_congr fun y ↦ ?_
          have hpt := TauCeti.edist_rpow_two_eq_two_mul_ofReal_norm_sub_sq_div_two (y, T y)
          simpa only [eDist_eq_eNorm_sub, eNorm_sub_rev, ENNReal.rpow_two] using hpt
      _ = TauCeti.wassersteinEDist 2 μ ν ^ (2 : ℝ) := h2.symm
  have hae_f : AEMeasurable (fun y ↦ ENNReal.ofReal (f₁ y)) volume :=
    ENNReal.measurable_ofReal.comp_aemeasurable hf₁_int.aemeasurable
  have hlint_vol : ∫⁻ y, ENNReal.ofReal (‖T y - y‖ ^ 2 * f₁ y) =
      TauCeti.wassersteinEDist 2 μ ν ^ (2 : ℝ) := by
    rw [← hlint]
    dsimp only [μ]
    rw [lintegral_withDensity_eq_lintegral_mul₀ hae_f (by fun_prop)]
    refine lintegral_congr fun y ↦ ?_
    simp only [Pi.mul_apply, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _) 2,
      ← ENNReal.ofReal_mul (hf₁_nonneg y), mul_comm]
  have hint_sq : Integrable (fun y ↦ ‖T y - y‖ ^ 2 * f₁ y) := by
    refine ⟨(((hT_meas.sub measurable_id).norm.pow_const 2).aemeasurable.mul
      hf₁_int.aemeasurable).aestronglyMeasurable, ?_⟩
    have habs : (fun y ↦ ‖‖T y - y‖ ^ 2 * f₁ y‖ₑ) =
        fun y ↦ ENNReal.ofReal (‖T y - y‖ ^ 2 * f₁ y) :=
      funext fun y ↦ Real.eNorm_eq_ofReal (mul_nonneg (sq_nonneg _) (hf₁_nonneg y))
    rw [HasFiniteIntegral, habs, hlint_vol]
    exact ENNReal.rpow_lt_top_of_nonneg zero_le_two hfin
  refine ⟨T, hT_meas, hT_opt.toHasLaw.map_eq, by simpa only [Real.rpow_two] using hint_sq, ?_, ?_⟩
  · simp only [Real.rpow_two]
    rw [ofReal_integral_eq_lintegral_ofReal hint_sq
      (ae_of_all _ fun y ↦ mul_nonneg (sq_nonneg _) (hf₁_nonneg y)), hlint_vol]
  · set D : Set E := interior {x | u x ≠ ⊤}
    have hμ_rn : μ.rnDeriv volume =ᵐ[volume] fun x ↦ ENNReal.ofReal (f₁ x) :=
      Measure.rnDeriv_withDensity₀ volume hae_f
    have hν_rn : ν.rnDeriv volume =ᵐ[volume] fun x ↦ ENNReal.ofReal (f₂ x) :=
      Measure.rnDeriv_withDensity₀ volume
        (ENNReal.measurable_ofReal.comp_aemeasurable hf₂_int.aemeasurable)
    have hν_rn_T : ∀ᵐ x ∂μ, ν.rnDeriv volume (T x) = ENNReal.ofReal (f₂ (T x)) :=
      ae_of_ae_map hT_meas.aemeasurable (by rw [hT_opt.toHasLaw.map_eq]; exact hν_ac.ae_le hν_rn)
    have hμD : ∀ᵐ x ∂μ, x ∈ D := by
      obtain ⟨_, h0⟩ := h_interp 0 le_rfl zero_lt_one
      have hnull : volume {x | x ∉ D ∧ μ.rnDeriv volume x ≠ 0} = 0 := by
        refine measure_mono_null (fun x hx ↦ ?_) h0
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, ne_eq] at hx ⊢
        rw [indicator_of_notMem hx.1]; exact hx.2
      rw [← Measure.withDensity_rnDeriv_eq μ volume hμ_ac, ae_iff, withDensity_apply' _]
      change ∫⁻ a in Dᶜ, μ.rnDeriv volume a ∂volume = 0
      rw [setLIntegral_eq_zero_iff' (MeasurableSet.compl measurableSet_interior)
        (Measure.measurable_rnDeriv _ _).aemeasurable]
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with x hx hxD
      by_contra hne; exact hx ⟨hxD, hne⟩
    have hdom : ∀ᵐ x ∂μ, u x ≠ ⊤ := hμD.mono fun _ hx ↦ interior_subset hx
    have hMA : TauCeti.mongeAmpereMeasure ν u = μ :=
      ((TauCeti.hasLaw_gradient_and_ae_ne_top_iff_mongeAmpereMeasure_eq_and_ae_mem_subgradientImage
        hconv hbot hμ_ac hν_ac).1 ⟨hT_opt.toHasLaw, hdom⟩).1
    have h_jac1 : μ.rnDeriv volume =ᵐ[volume] D.indicator fun x ↦
        ENNReal.ofReal (H x).det * ν.rnDeriv volume (T x) :=
      TauCeti.rnDeriv_ae_eq_indicator_ofReal_det_mul_rnDeriv_of_mongeAmpereMeasure_eq
        volume hconv hbot
        (by filter_upwards [hH] with x hx hxD; exact ⟨_, (hx (interior_subset hxD)).2⟩) hν_ac hMA
    have h_ae_νT : ∀ᵐ x ∂volume, μ.rnDeriv volume x ≠ 0 →
        ν.rnDeriv volume (T x) = ENNReal.ofReal (f₂ (T x)) := by
      rw [← Measure.withDensity_rnDeriv_eq μ volume hμ_ac] at hν_rn_T
      exact (ae_withDensity_iff (Measure.measurable_rnDeriv μ volume)).1 hν_rn_T
    set M := max M₁ M₂
    intro t ht
    set T_t : E → E := fun y ↦ (1 - t) • y + t • T y
    set μ_t : Measure E := μ.map T_t
    obtain ⟨hμ_t_ac, h_jact⟩ := h_interp t ht.1.le ht.2
    rw [← Measure.withDensity_rnDeriv_eq μ_t volume hμ_t_ac]
    set B : Set E := {z | ENNReal.ofReal M < μ_t.rnDeriv volume z}
    have hBm : MeasurableSet B := measurableSet_lt measurable_const (Measure.measurable_rnDeriv _ _)
    have hB_null : volume B = 0 := by
      by_contra hB_pos
      have hμ_t_B : μ_t B = 0 := by
        rw [Measure.map_apply (by fun_prop) hBm, ← Measure.withDensity_rnDeriv_eq μ volume hμ_ac,
          withDensity_apply' _, setLIntegral_eq_zero_iff' (hBm.preimage (by fun_prop))
            (Measure.measurable_rnDeriv _ _).aemeasurable]
        filter_upwards [hμ_rn, h_jac1, h_jact, hH, h_ae_νT] with
          x hx_rn hx_1 hx_t hx_H hx_νT hxB
        by_cases hxD : x ∈ D
        · simp only [indicator_of_mem hxD] at hx_1 hx_t
          have hH_pos : (H x).IsPositive := (hx_H (interior_subset hxD)).1
          have hJt_pos : 0 < ((1 - t) • ContinuousLinearMap.id ℝ E + t • H x).det :=
            hH_pos.det_one_sub_smul_id_add_smul_pos ht.1.le ht.2
          by_contra hne0
          have hfx_pos : 0 < f₁ x := by
            rcases (hf₁_nonneg x).eq_or_lt with h0 | hpos
            · exact absurd (hx_rn.trans (by simp [h0])) hne0
            · exact hpos
          have hM_pos : 0 < M := hfx_pos.trans_le ((hf₁_bdd x).trans (le_max_left _ _))
          have hH_det_nonneg : 0 ≤ (H x).det :=
            ((ContinuousLinearMap.isPositive_toLinearMap_iff _).2 hH_pos).det_nonneg
          have h_eq1 : f₁ x = (H x).det * f₂ (T x) := by
            have h1 := hx_rn.symm.trans hx_1
            rw [hx_νT hne0, ← ENNReal.ofReal_mul hH_det_nonneg,
              ENNReal.ofReal_eq_ofReal_iff hfx_pos.le (mul_nonneg hH_det_nonneg (hf₂_nonneg _))]
              at h1
            exact h1
          have hfx_le_Jt : f₁ x ≤ ((1 - t) • ContinuousLinearMap.id ℝ E + t • H x).det * M := by
            rcases Nat.eq_zero_or_pos p with rfl | hp
            · have hid_eq : ((1 - t) • ContinuousLinearMap.id ℝ E + t • H x).det = 1 := by
                have : Subsingleton E := Module.finrank_zero_iff.mp finrank_euclideanSpace_fin
                exact LinearMap.det_eq_one_of_subsingleton _
              rw [hid_eq, one_mul]; exact (hf₁_bdd x).trans (le_max_left _ _)
            · set n := Module.finrank ℝ E
              have hn : n ≠ 0 := by dsimp only [n, E]; rw [finrank_euclideanSpace_fin]; exact hp.ne'
              have hconc := LinearMap.concaveOn_det_rpow.2
                ((ContinuousLinearMap.isPositive_toLinearMap_iff _).2
                  ContinuousLinearMap.isPositive_id)
                ((ContinuousLinearMap.isPositive_toLinearMap_iff _).2 hH_pos)
                (sub_nonneg.2 ht.2.le) ht.1.le (sub_add_cancel 1 t)
              simp only [smul_eq_mul] at hconc
              have hid_det : ((ContinuousLinearMap.id ℝ E : E →ₗ[ℝ] E)).det = 1 :=
                LinearMap.det_id
              rw [hid_det, Real.one_rpow, mul_one] at hconc
              have hrpow_le : (f₁ x / M) ^ (n : ℝ)⁻¹ ≤
                  ((1 - t) • ContinuousLinearMap.id ℝ E + t • H x).det ^ (n : ℝ)⁻¹ := by
                have h1 : (f₁ x / M) ^ (n : ℝ)⁻¹ ≤ 1 :=
                  Real.rpow_le_one (div_nonneg hfx_pos.le hM_pos.le)
                    ((div_le_one hM_pos).2 ((hf₁_bdd x).trans (le_max_left _ _))) (by positivity)
                have h2 : (f₁ x / M) ^ (n : ℝ)⁻¹ ≤ (H x).det ^ (n : ℝ)⁻¹ :=
                  Real.rpow_le_rpow (div_nonneg hfx_pos.le hM_pos.le)
                    ((div_le_iff₀ hM_pos).2 (h_eq1 ▸ mul_le_mul_of_nonneg_left
                      ((hf₂_bdd _).trans (le_max_right _ _)) hH_det_nonneg)) (by positivity)
                calc (f₁ x / M) ^ (n : ℝ)⁻¹
                    = (1 - t) * (f₁ x / M) ^ (n : ℝ)⁻¹ + t * (f₁ x / M) ^ (n : ℝ)⁻¹ := by ring
                  _ ≤ (1 - t) + t * (H x).det ^ (n : ℝ)⁻¹ := by nlinarith [ht.1, sub_pos.2 ht.2]
                  _ ≤ ((1 - t) • ContinuousLinearMap.id ℝ E + t • H x).det ^ (n : ℝ)⁻¹ := hconc
              have hpow := pow_le_pow_left₀
                (Real.rpow_nonneg (div_nonneg hfx_pos.le hM_pos.le) _) hrpow_le n
              rw [Real.rpow_inv_natCast_pow (div_nonneg hfx_pos.le hM_pos.le) hn,
                Real.rpow_inv_natCast_pow hJt_pos.le hn] at hpow
              exact (div_le_iff₀ hM_pos).1 hpow
          have h_mul : ENNReal.ofReal (f₁ x) ≤ ENNReal.ofReal (
              ((1 - t) • ContinuousLinearMap.id ℝ E + t • H x).det * M) :=
            ENNReal.ofReal_le_ofReal hfx_le_Jt
          rw [hx_rn.symm.trans hx_t, ENNReal.ofReal_mul hJt_pos.le] at h_mul
          exact not_lt_of_ge ((ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 hJt_pos).ne'
            ENNReal.ofReal_ne_top).1 h_mul) hxB
        · simp only [indicator_of_notMem hxD] at hx_t; exact hx_t
      have hμ_t_eq_lint : μ_t B = ∫⁻ z in B, μ_t.rnDeriv volume z ∂volume := by
        conv_lhs =>
          rw [← Measure.withDensity_rnDeriv_eq μ_t volume hμ_t_ac, withDensity_apply _ hBm]
      rw [hμ_t_eq_lint, setLIntegral_eq_zero_iff' hBm (Measure.measurable_rnDeriv _ _).aemeasurable]
        at hμ_t_B
      exact hB_pos (measure_eq_zero_iff_ae_notMem.2 (hμ_t_B.mono fun z hz hzB ↦ by
        have h0 := hz hzB; change ENNReal.ofReal M < μ_t.rnDeriv volume z at hzB
        rw [h0] at hzB; exact not_lt_zero hzB))
    have hae_le : μ_t.rnDeriv volume ≤ᵐ[volume] fun _ ↦ ENNReal.ofReal M :=
      (measure_eq_zero_iff_ae_notMem.1 hB_null).mono fun z hz ↦ le_of_not_gt hz
    exact Measure.le_iff.2 fun s hs ↦ by
      rw [withDensity_apply _ hs, smul_apply, smul_eq_mul, ← setLIntegral_const]
      exact setLIntegral_mono_ae aemeasurable_const (hae_le.mono fun _ h _ ↦ h)

end QuadraticCase

/-! ### 3. Positive Translation Witness for Arbitrary `(p, q, r)` -/

section TranslationWitness

private lemma map_withDensity_add_right {p : ℕ}
    (g : EuclideanSpace ℝ (Fin p) → ℝ≥0∞) (v : EuclideanSpace ℝ (Fin p)) :
    (volume.withDensity g).map (· + v) = volume.withDensity (fun x ↦ g (x - v)) := by
  ext s hs
  have hmp : MeasurePreserving (· + v) volume volume := measurePreserving_add_right volume v
  have hemb : MeasurableEmbedding (· + v) := (MeasurableEquiv.addRight v).measurableEmbedding
  rw [Measure.map_apply hemb.measurable hs, withDensity_apply _ (hemb.measurable hs),
    withDensity_apply _ hs, ← lintegral_indicator (hemb.measurable hs), ← lintegral_indicator hs]
  have hcomp : (fun x ↦ s.indicator (fun y ↦ g (y - v)) (x + v)) =
      ((· + v) ⁻¹' s).indicator g := funext fun x ↦ by by_cases hx : x + v ∈ s <;> simp [hx]
  rw [← hcomp]
  exact hmp.lintegral_comp_emb hemb (s.indicator fun y ↦ g (y - v))

private lemma integrable_id_withDensity {p : ℕ}
    {f : EuclideanSpace ℝ (Fin p) → ℝ}
    (hf_nonneg : ∀ x, 0 ≤ f x) (hf_int : Integrable f volume)
    (hmom : Integrable (fun y ↦ ‖y‖ * f y) volume) :
    Integrable (fun y : EuclideanSpace ℝ (Fin p) ↦ y)
      (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) := by
  refine ⟨measurable_id.aestronglyMeasurable, ?_⟩
  have hae_f : AEMeasurable (fun x ↦ ENNReal.ofReal (f x)) volume :=
    ENNReal.measurable_ofReal.comp_aemeasurable hf_int.aemeasurable
  rw [HasFiniteIntegral, lintegral_withDensity_eq_lintegral_mul₀ hae_f
    (by fun_prop : AEMeasurable (fun x : EuclideanSpace ℝ (Fin p) ↦ ‖x‖ₑ) volume)]
  have hlint : ∫⁻ y, ENNReal.ofReal (f y) * ‖y‖ₑ = ∫⁻ y, ENNReal.ofReal (‖y‖ * f y) :=
    lintegral_congr fun y ↦ by rw [← ofReal_norm, ← ENNReal.ofReal_mul (hf_nonneg y), mul_comm]
  simp only [Pi.mul_apply]
  rw [hlint, ← ofReal_integral_eq_lintegral_ofReal hmom
    (ae_of_all _ fun y ↦ mul_nonneg (norm_nonneg y) (hf_nonneg y))]
  exact ENNReal.ofReal_lt_top

/-- **Positive Translation Witness.**
For all `p : ℕ`, `1 < q`, `1 < r`, and `v : EuclideanSpace ℝ (Fin p)`, if `f₁` is a bounded
probability density (`f₁ ≤ M₁`) with finite first moment and `f₂ y = f₁ (y - v)`, then
`T y = y + v` pushes `f₁ dx` to `f₂ dx`, attains equality in the `W_{q,r}^r` transport cost bound,
and preserves the uniform density envelope `M₁` along every displacement interpolant `t ∈ (0, 1)`.
-/
theorem translation_powerCost_displacement_density_le
    {p : ℕ} {q : ℝ≥0∞} (hq1 : 1 < q)
    {r : ℝ} (hr : 1 < r) {M₁ : ℝ}
    {f₁ f₂ : EuclideanSpace ℝ (Fin p) → ℝ} (v : EuclideanSpace ℝ (Fin p))
    (hf₁_nonneg : ∀ x, 0 ≤ f₁ x) (hf₁_int : Integrable f₁ volume)
    (hf₁_one : ∫ x, f₁ x = 1)
    (hf₁_bdd : ∀ x, f₁ x ≤ M₁)
    (hf₂_eq : ∀ y, f₂ y = f₁ (y - v))
    (hmom : Integrable (fun y ↦ ‖y‖ * f₁ y) volume) :
    ∃ T : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p),
      Measurable T ∧
      (volume.withDensity fun x ↦ ENNReal.ofReal (f₁ x)).map T =
        volume.withDensity (fun x ↦ ENNReal.ofReal (f₂ x)) ∧
      Integrable
        (fun y ↦ ‖WithLp.toLp q (WithLp.ofLp (T y - y))‖ ^ r * f₁ y) volume ∧
      ENNReal.ofReal
          (∫ y, ‖WithLp.toLp q (WithLp.ofLp (T y - y))‖ ^ r * f₁ y) ≤
        TauCeti.wassersteinEDist (ENNReal.ofReal r)
          ((volume.withDensity fun x ↦ ENNReal.ofReal (f₁ x)).map
            (WithLp.toLp q ∘ WithLp.ofLp))
          ((volume.withDensity fun x ↦ ENNReal.ofReal (f₂ x)).map
            (WithLp.toLp q ∘ WithLp.ofLp)) ^ r ∧
      ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        (volume.withDensity fun x ↦ ENNReal.ofReal (f₁ x)).map
          (fun y ↦ (1 - t) • y + t • T y) ≤
          ENNReal.ofReal M₁ • volume := by
  have : Fact (1 ≤ q) := ⟨hq1.le⟩
  let Lq := PiLp q (fun _ : Fin p ↦ ℝ)
  set φ : EuclideanSpace ℝ (Fin p) → Lq := WithLp.toLp q ∘ WithLp.ofLp
  have hφ_meas : Measurable φ :=
    ((WithLp.linearEquiv q ℝ (Fin p → ℝ)).symm.toContinuousLinearEquiv.continuous.comp
      (WithLp.linearEquiv 2 ℝ (Fin p → ℝ)).toContinuousLinearEquiv.continuous).measurable
  set μ : Measure (EuclideanSpace ℝ (Fin p)) := volume.withDensity fun x ↦ ENNReal.ofReal (f₁ x)
  set ν : Measure (EuclideanSpace ℝ (Fin p)) := volume.withDensity fun x ↦ ENNReal.ofReal (f₂ x)
  have : IsProbabilityMeasure μ :=
    isProbabilityMeasure_withDensity_ofReal hf₁_nonneg hf₁_int hf₁_one
  have : IsProbabilityMeasure (μ.map φ) := ⟨by
    rw [Measure.map_apply hφ_meas MeasurableSet.univ, preimage_univ, measure_univ]⟩
  set T : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) := fun y ↦ y + v
  have hT_meas : Measurable T := measurable_id.add measurable_const
  have hmap : μ.map T = ν := by
    rw [map_withDensity_add_right]; dsimp only [ν]; congr 1 with y; rw [hf₂_eq]
  set vq : Lq := φ v
  have hadd_meas : Measurable (fun x : Lq ↦ x + vq) :=
    (continuous_id.add continuous_const).measurable
  have hmap_q : ν.map φ = (μ.map φ).map (· + vq) := by
    rw [← hmap, Measure.map_map hφ_meas hT_meas, Measure.map_map hadd_meas hφ_meas]; rfl
  have hr_pos : 0 < r := zero_lt_one.trans hr
  have hsub : (fun y : EuclideanSpace ℝ (Fin p) ↦
      ‖WithLp.toLp q (WithLp.ofLp (T y - y))‖ ^ r * f₁ y) = fun y ↦ ‖vq‖ ^ r * f₁ y :=
    funext fun y ↦ by simp only [T, add_sub_cancel_left, vq, φ, Function.comp_apply]
  refine ⟨T, hT_meas, hmap, hsub ▸ hf₁_int.const_mul _, ?_, ?_⟩
  · rw [hsub, integral_const_mul, hf₁_one, mul_one,
      ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr_pos.le]
    refine ENNReal.rpow_le_rpow (TauCeti.le_wassersteinEDist fun π hπ ↦ ?_) hr_pos.le
    have : IsProbabilityMeasure π := ⟨by
      rw [← preimage_univ (f := Prod.fst), ← Measure.fst_apply MeasurableSet.univ, hπ.fst_eq,
        measure_univ]⟩
    have hr1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal r := by
      simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hr.le
    refine (eLpNorm_le_eLpNorm_of_exponent_le hr1).trans' ?_
    rw [eLpNorm_one_eq_lintegral_eNorm (continuous_fst.edist continuous_snd).aestronglyMeasurable]
    have hint_Lq : Integrable (fun x : Lq ↦ x) (μ.map φ) := by
      let e : EuclideanSpace ℝ (Fin p) ≃L[ℝ] Lq :=
        (WithLp.linearEquiv 2 ℝ (Fin p → ℝ)).toContinuousLinearEquiv.trans
          (WithLp.linearEquiv q ℝ (Fin p → ℝ)).symm.toContinuousLinearEquiv
      have hφ_eq : φ = e := rfl
      rw [hφ_eq]
      change Integrable id (μ.map e)
      rw [integrable_map_measure aestronglyMeasurable_id e.continuous.measurable.aemeasurable]
      exact (e.integrable_comp_iff).2 (integrable_id_withDensity hf₁_nonneg hf₁_int hmom)
    have h1_int : Integrable (fun z : Lq × Lq ↦ z.1) π := by
      change Integrable (id ∘ Prod.fst) π
      rw [← integrable_map_measure aestronglyMeasurable_id measurable_fst.aemeasurable]
      change Integrable id π.fst
      rw [hπ.fst_eq]
      exact hint_Lq
    have h2_int : Integrable (fun z : Lq × Lq ↦ z.2) π := by
      change Integrable (id ∘ Prod.snd) π
      rw [← integrable_map_measure aestronglyMeasurable_id measurable_snd.aemeasurable]
      change Integrable id π.snd
      rw [hπ.snd_eq, hmap_q, integrable_map_measure aestronglyMeasurable_id hadd_meas.aemeasurable]
      exact hint_Lq.add (integrable_const vq)
    have hint_eq : ∫ z : Lq × Lq, (z.2 - z.1) ∂π = vq := by
      rw [integral_sub h2_int h1_int]
      have h2_val : ∫ z : Lq × Lq, z.2 ∂π = ∫ x : Lq, x ∂(μ.map φ) + vq := by
        change ∫ z, id z.2 ∂π = _
        rw [← integral_map measurable_snd.aemeasurable aestronglyMeasurable_id]
        change ∫ x, id x ∂π.snd = _
        rw [hπ.snd_eq, hmap_q, integral_map hadd_meas.aemeasurable aestronglyMeasurable_id]
        simp only [id_eq]
        rw [integral_add hint_Lq (integrable_const vq), integral_const, probReal_univ, one_smul]
      have h1_val : ∫ z : Lq × Lq, z.1 ∂π = ∫ x : Lq, x ∂(μ.map φ) := by
        change ∫ z, id z.1 ∂π = _
        rw [← integral_map measurable_fst.aemeasurable aestronglyMeasurable_id]
        change ∫ x, id x ∂π.fst = _
        rw [hπ.fst_eq]; rfl
      rw [h2_val, h1_val, add_sub_cancel_left]
    have hsub_int : Integrable (fun z : Lq × Lq ↦ ‖z.2 - z.1‖) π := (h2_int.sub h1_int).norm
    refine (ENNReal.ofReal_le_ofReal (hint_eq ▸ norm_integral_le_integral_norm _)).trans_eq ?_
    rw [ofReal_integral_eq_lintegral_ofReal hsub_int (ae_of_all _ fun _ ↦ norm_nonneg _)]
    exact lintegral_congr fun z ↦ by
      simp only [eNorm_eq_self, eDist_eq_eNorm_sub, eNorm_sub_rev, ofReal_norm]
  · intro t _
    have hline : (fun y : EuclideanSpace ℝ (Fin p) ↦ (1 - t) • y + t • T y) =
        fun y ↦ y + t • v := funext fun y ↦ by
      calc (1 - t) • y + t • (y + v) = ((1 - t) • y + t • y) + t • v := by rw [smul_add, add_assoc]
        _ = (1 - t + t) • y + t • v := by rw [← add_smul]
        _ = y + t • v := by rw [sub_add_cancel, one_smul]
    rw [hline, map_withDensity_add_right]
    refine Measure.le_iff.2 fun s hs ↦ ?_
    rw [withDensity_apply _ hs, smul_apply, smul_eq_mul, ← setLIntegral_const]
    exact setLIntegral_mono' hs fun x _ ↦
      ENNReal.ofReal_le_ofReal (hf₁_bdd _)

end TranslationWitness

/-! ### 4. Negative Sharpness Witness for `r = 1 / 2 < 1` -/

section SharpnessCounterexample

private noncomputable def coordZeroEquiv : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)

private lemma volume_preserving_coordZeroEquiv :
    MeasurePreserving coordZeroEquiv volume volume :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin 1)).trans
    (volume_preserving_funUnique (Fin 1) ℝ)

private lemma norm_euclideanFinOne (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x 0| := by
  have h := EuclideanSpace.norm_sq_eq x
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Real.norm_eq_abs,
    sq_abs] at h
  exact (sq_eq_sq₀ (norm_nonneg x) (abs_nonneg _)).1 (by rw [h, sq_abs])

private noncomputable def indIcc (a : ℝ) : EuclideanSpace ℝ (Fin 1) → ℝ :=
  {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc a (a + 1)}.indicator (fun _ ↦ 1)

private lemma withDensity_indIcc_eq_restrict (a : ℝ) :
    (volume.withDensity fun x ↦ ENNReal.ofReal (indIcc a x)) =
      volume.restrict {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc a (a + 1)} := by
  have hmeas : MeasurableSet {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc a (a + 1)} :=
    measurableSet_Icc.preimage coordZeroEquiv.measurable
  have heq : (fun x ↦ ENNReal.ofReal (indIcc a x)) =
      {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc a (a + 1)}.indicator 1 := funext fun x ↦ by
    by_cases hx : x ∈ {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc a (a + 1)}
    · rw [indIcc, indicator_of_mem hx, indicator_of_mem hx, ENNReal.ofReal_one, Pi.one_apply]
    · rw [indIcc, indicator_of_notMem hx, indicator_of_notMem hx, ENNReal.ofReal_zero]
  rw [heq, withDensity_indicator hmeas, withDensity_one]

private lemma integrable_indIcc (a : ℝ) : Integrable (indIcc a) volume :=
  (volume_preserving_coordZeroEquiv.integrable_comp_emb coordZeroEquiv.measurableEmbedding).2
    ((integrableOn_const (by simp)).integrable_indicator measurableSet_Icc)

private lemma integral_indIcc (a : ℝ) : ∫ x, indIcc a x = 1 := by
  change ∫ x, ((Icc a (a + 1)).indicator (fun _ ↦ (1 : ℝ))) (coordZeroEquiv x) = 1
  rw [volume_preserving_coordZeroEquiv.integral_comp', integral_indicator measurableSet_Icc,
    setIntegral_const, Measure.real, Real.volume_Icc]
  simp

private lemma map_coordZeroEquiv_withDensity_indIcc (a : ℝ) :
    (volume.withDensity fun x ↦ ENNReal.ofReal (indIcc a x)).map coordZeroEquiv =
      volume.restrict (Icc a (a + 1)) := by
  rw [withDensity_indIcc_eq_restrict]
  ext s hs
  rw [Measure.map_apply coordZeroEquiv.measurable hs,
    Measure.restrict_apply (coordZeroEquiv.measurable hs), Measure.restrict_apply hs]
  exact volume_preserving_coordZeroEquiv.measure_preimage
    ((hs.inter measurableSet_Icc).nullMeasurableSet)

private lemma integral_sub_sq_Icc (a : ℝ) :
    ∫ u in Icc a (a + 1), (u - (a + 1 / 2)) ^ 2 = 1 / 12 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
  let F : ℝ → ℝ := fun u ↦ (u - (a + 1 / 2)) ^ 3 / 3
  have hderiv : ∀ u ∈ uIcc a (a + 1), HasDerivAt F ((u - (a + 1 / 2)) ^ 2) u := fun u _ ↦ by
    have h0 : HasDerivAt (fun x ↦ x - (a + 1 / 2)) 1 u := (hasDerivAt_id u).sub_const (a + 1 / 2)
    have h1 : HasDerivAt (fun x ↦ (x - (a + 1 / 2)) ^ 3)
        (3 * (u - (a + 1 / 2)) ^ 2) u :=
      (((h0.mul h0).mul h0).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun x ↦ by simp only [Pi.mul_apply]; ring)).congr_deriv
        (by simp only [Pi.mul_apply]; ring)
    convert h1.div_const 3 using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun u : ℝ ↦ (u - (a + 1 / 2)) ^ 2).intervalIntegrable _ _)]
  dsimp only [F]
  have h1 : a + 1 - (a + 1 / 2) = 1 / 2 := by ring
  have h2 : a - (a + 1 / 2) = -1 / 2 := by ring
  rw [h1, h2]; norm_num

private lemma integral_sub_sq_mul_indIcc (a : ℝ) :
    ∫ x, (x 0 - (a + 1 / 2)) ^ 2 * indIcc a x = 1 / 12 := by
  have hrew : (fun x : EuclideanSpace ℝ (Fin 1) ↦ (x 0 - (a + 1 / 2)) ^ 2 * indIcc a x) =
      fun x ↦ ((Icc a (a + 1)).indicator (fun u ↦ (u - (a + 1 / 2)) ^ 2)) (coordZeroEquiv x) :=
    funext fun x ↦ by
      by_cases hx : x 0 ∈ Icc a (a + 1)
      · have hx' : x ∈ {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc a (a + 1)} := hx
        rw [indIcc, indicator_of_mem hx', mul_one]
        change _ = (Icc a (a + 1)).indicator (fun u ↦ (u - (a + 1 / 2)) ^ 2) (x 0)
        rw [indicator_of_mem hx]
      · have hx' : x ∉ {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc a (a + 1)} := hx
        rw [indIcc, indicator_of_notMem hx', mul_zero]
        change (0 : ℝ) = (Icc a (a + 1)).indicator (fun u ↦ (u - (a + 1 / 2)) ^ 2) (x 0)
        rw [indicator_of_notMem hx]
  rw [hrew, volume_preserving_coordZeroEquiv.integral_comp'
    (g := (Icc a (a + 1)).indicator fun u ↦ (u - (a + 1 / 2)) ^ 2),
    integral_indicator measurableSet_Icc]
  exact integral_sub_sq_Icc a

private lemma bathtub_half_Icc {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    (hρ : ρ ≤ volume) (hint_tot : Integrable (fun u : ℝ ↦ (u - 3 / 4) ^ 2) ρ) :
    (1 / 12 : ℝ) ≤ ∫ u, (u - 3 / 4) ^ 2 ∂ρ := by
  let I₀ : Set ℝ := Icc (1 / 4 : ℝ) (5 / 4)
  have hI₀_meas : MeasurableSet I₀ := measurableSet_Icc
  have hI₀_vol : volume I₀ = 1 := by rw [Real.volume_Icc]; norm_num
  have hρ_I₀_le : ρ I₀ ≤ 1 := hI₀_vol ▸ hρ I₀
  have hρ_I₀_ne_top : ρ I₀ ≠ ∞ := (hρ_I₀_le.trans_lt ENNReal.one_lt_top).ne
  have hρ_compl_ne_top : ρ I₀ᶜ ≠ ∞ := measure_ne_top ρ I₀ᶜ
  have hsum : (ρ I₀).toReal + (ρ I₀ᶜ).toReal = 1 := by
    rw [← ENNReal.toReal_add hρ_I₀_ne_top hρ_compl_ne_top,
      measure_add_measure_compl hI₀_meas, measure_univ, ENNReal.toReal_one]
  rw [← integral_add_compl hI₀_meas hint_tot]
  have h_on_I₀ : (1 / 4 : ℝ) * (ρ I₀).toReal - 1 / 6 ≤ ∫ u in I₀, (u - 3 / 4) ^ 2 ∂ρ := by
    have hdiff_nonneg : ∀ u ∈ I₀, 0 ≤ (1 / 4 : ℝ) - (u - 3 / 4) ^ 2 := fun u hu ↦ by
      have h1 : -1 / 2 ≤ u - 3 / 4 := by linarith [hu.1]
      have h2 : u - 3 / 4 ≤ 1 / 2 := by linarith [hu.2]
      nlinarith
    have hmono : ∫ u in I₀, ((1 / 4 : ℝ) - (u - 3 / 4) ^ 2) ∂ρ ≤
        ∫ u in I₀, ((1 / 4 : ℝ) - (u - 3 / 4) ^ 2) ∂volume :=
      integral_mono_measure (Measure.restrict_mono le_rfl hρ)
        ((ae_restrict_mem hI₀_meas).mono hdiff_nonneg)
        ((by fun_prop : Continuous fun u : ℝ ↦ (1 / 4 : ℝ) - (u - 3 / 4) ^ 2).integrableOn_Icc)
    have hvol_val : ∫ u in I₀, ((1 / 4 : ℝ) - (u - 3 / 4) ^ 2) ∂volume = 1 / 6 := by
      rw [integral_sub (integrableOn_const (by rw [hI₀_vol]; exact ENNReal.one_ne_top))
        ((by fun_prop : Continuous fun u : ℝ ↦ (u - 3 / 4) ^ 2).integrableOn_Icc),
        setIntegral_const, Measure.real, hI₀_vol, ENNReal.toReal_one, smul_eq_mul, one_mul]
      have h12 := integral_sub_sq_Icc (1 / 4 : ℝ); norm_num at h12 ⊢; linarith
    have hρ_val : ∫ u in I₀, ((1 / 4 : ℝ) - (u - 3 / 4) ^ 2) ∂ρ =
        (1 / 4 : ℝ) * (ρ I₀).toReal - ∫ u in I₀, (u - 3 / 4) ^ 2 ∂ρ := by
      rw [integral_sub (integrableOn_const hρ_I₀_ne_top) hint_tot.integrableOn,
        setIntegral_const, Measure.real, smul_eq_mul, mul_comm]
    linarith
  have h_on_compl : (1 / 4 : ℝ) * (ρ I₀ᶜ).toReal ≤ ∫ u in I₀ᶜ, (u - 3 / 4) ^ 2 ∂ρ := by
    have hge : ∀ u ∈ I₀ᶜ, (1 / 4 : ℝ) ≤ (u - 3 / 4) ^ 2 := fun u hu ↦ by
      rw [mem_compl_iff, mem_Icc, not_and_or, not_le, not_le] at hu
      rcases hu with hlt | hgt <;> nlinarith
    calc (1 / 4 : ℝ) * (ρ I₀ᶜ).toReal
        = ∫ _ in I₀ᶜ, (1 / 4 : ℝ) ∂ρ := by
          rw [setIntegral_const, Measure.real, smul_eq_mul, mul_comm]
      _ ≤ ∫ u in I₀ᶜ, (u - 3 / 4) ^ 2 ∂ρ :=
          setIntegral_mono_on (integrableOn_const hρ_compl_ne_top) hint_tot.integrableOn
            hI₀_meas.compl hge
  linarith

/-- **Sharpness Witness at `r = 1 / 2 < 1`.**
At `(p, q, r) = (1, 2, 1 / 2)` for uniform densities on `[0, 1]` and `[1 / 2, 3 / 2]`
(`M₁ = M₂ = 1`), every hypothesis of `gangboMcCann_powerCost_displacement_density_le` except
`1 < r` holds, yet no transport map attains the `W_{2, 1/2}^{1/2}` cost while keeping the
midpoint interpolant density bounded by `1`. -/
theorem not_powerCost_displacement_density_le_of_r_lt_one :
    let p : ℕ := 1
    let q : ℝ≥0∞ := 2
    let r : ℝ := 1 / 2
    let M₁ : ℝ := 1
    let M₂ : ℝ := 1
    let f₁ : EuclideanSpace ℝ (Fin p) → ℝ :=
      {x : EuclideanSpace ℝ (Fin p) | x 0 ∈ Set.Icc 0 1}.indicator (fun _ ↦ 1)
    let f₂ : EuclideanSpace ℝ (Fin p) → ℝ :=
      {x : EuclideanSpace ℝ (Fin p) | x 0 ∈ Set.Icc (1 / 2) (3 / 2)}.indicator (fun _ ↦ 1)
    (∀ x, 0 ≤ f₁ x) ∧ Integrable f₁ volume ∧ ∫ x, f₁ x = 1 ∧
    (∀ x, 0 ≤ f₂ x) ∧ Integrable f₂ volume ∧ ∫ x, f₂ x = 1 ∧
    (∀ x, f₁ x ≤ M₁) ∧ (∀ x, f₂ x ≤ M₂) ∧
    TauCeti.wassersteinEDist (ENNReal.ofReal r)
      ((volume.withDensity fun x ↦ ENNReal.ofReal (f₁ x)).map
        (WithLp.toLp q ∘ WithLp.ofLp))
      ((volume.withDensity fun x ↦ ENNReal.ofReal (f₂ x)).map
        (WithLp.toLp q ∘ WithLp.ofLp)) ≠ ∞ ∧
    ¬ ∃ T : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p),
      Measurable T ∧
      (volume.withDensity fun x ↦ ENNReal.ofReal (f₁ x)).map T =
        volume.withDensity (fun x ↦ ENNReal.ofReal (f₂ x)) ∧
      Integrable
        (fun y ↦ ‖WithLp.toLp q (WithLp.ofLp (T y - y))‖ ^ r * f₁ y) volume ∧
      ENNReal.ofReal
          (∫ y, ‖WithLp.toLp q (WithLp.ofLp (T y - y))‖ ^ r * f₁ y) ≤
        TauCeti.wassersteinEDist (ENNReal.ofReal r)
          ((volume.withDensity fun x ↦ ENNReal.ofReal (f₁ x)).map
            (WithLp.toLp q ∘ WithLp.ofLp))
          ((volume.withDensity fun x ↦ ENNReal.ofReal (f₂ x)).map
            (WithLp.toLp q ∘ WithLp.ofLp)) ^ r ∧
      ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        (volume.withDensity fun x ↦ ENNReal.ofReal (f₁ x)).map
          (fun y ↦ (1 - t) • y + t • T y) ≤
          ENNReal.ofReal (max M₁ M₂) • volume := by
  dsimp only
  have hf₁_eq : ({x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc 0 1}.indicator
      (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (1 : ℝ))) = indIcc 0 :=
    funext fun x ↦ by simp [indIcc]
  have hf₂_eq : ({x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc (1 / 2) (3 / 2)}.indicator
      (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (1 : ℝ))) = indIcc (1 / 2) :=
    funext fun x ↦ by dsimp only [indIcc]; norm_num
  rw [hf₁_eq, hf₂_eq]
  set μ : Measure (EuclideanSpace ℝ (Fin 1)) :=
    volume.withDensity fun x ↦ ENNReal.ofReal (indIcc 0 x)
  set ν : Measure (EuclideanSpace ℝ (Fin 1)) :=
    volume.withDensity fun x ↦ ENNReal.ofReal (indIcc (1 / 2) x)
  have h0_nn : ∀ x, 0 ≤ indIcc 0 x := fun x ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) x
  have : IsProbabilityMeasure μ :=
    isProbabilityMeasure_withDensity_ofReal h0_nn (integrable_indIcc 0) (integral_indIcc 0)
  have : IsProbabilityMeasure ν := isProbabilityMeasure_withDensity_ofReal
    (fun x ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) x)
    (integrable_indIcc (1 / 2)) (integral_indIcc (1 / 2))
  have hμ_map_e : μ.map coordZeroEquiv = volume.restrict (Icc (0 : ℝ) 1) := by
    simpa using map_coordZeroEquiv_withDensity_indIcc 0
  have hν_map_e : ν.map coordZeroEquiv = volume.restrict (Icc (1 / 2 : ℝ) (3 / 2)) := by
    have h := map_coordZeroEquiv_withDensity_indIcc (1 / 2); norm_num at h; exact h
  let T₁ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun x ↦ if x 0 < 1 / 2 then x + EuclideanSpace.single 0 1 else x
  have hT₁_meas : Measurable T₁ :=
    Measurable.ite (measurableSet_lt coordZeroEquiv.measurable measurable_const)
      (measurable_id.add measurable_const) measurable_id
  have hT₁_map : μ.map T₁ = ν := by
    let τ : ℝ → ℝ := fun u ↦ if u < 1 / 2 then u + 1 else u
    have hτ_meas : Measurable τ :=
      Measurable.ite (measurableSet_lt measurable_id measurable_const)
        (measurable_id.add measurable_const) measurable_id
    have hcomm : coordZeroEquiv ∘ T₁ = τ ∘ coordZeroEquiv := funext fun x ↦ by
      dsimp only [Function.comp_apply, T₁, τ]
      change (if x 0 < 1 / 2 then x + EuclideanSpace.single 0 1 else x) 0 =
        if x 0 < 1 / 2 then x 0 + 1 else x 0
      split_ifs <;> simp
    have hmap1 : (μ.map T₁).map coordZeroEquiv = ν.map coordZeroEquiv := by
      rw [Measure.map_map coordZeroEquiv.measurable hT₁_meas, hcomm,
        ← Measure.map_map hτ_meas coordZeroEquiv.measurable, hμ_map_e, hν_map_e]
      ext s hs
      rw [Measure.map_apply hτ_meas hs, Measure.restrict_apply (hτ_meas hs),
        Measure.restrict_apply hs]
      have hpart1 : Icc (0 : ℝ) 1 = Ico (0 : ℝ) (1 / 2) ∪ Icc (1 / 2 : ℝ) 1 :=
        (Ico_union_Icc_eq_Icc (by norm_num) (by norm_num)).symm
      have hdisj1 : Disjoint (Ico (0 : ℝ) (1 / 2)) (Icc (1 / 2 : ℝ) 1) :=
        Set.disjoint_left.2 fun _ h1 h2 ↦ not_lt_of_ge h2.1 h1.2
      have hpart2 : Icc (1 / 2 : ℝ) (3 / 2) = Icc (1 / 2 : ℝ) 1 ∪ Ioc 1 (3 / 2) :=
        (Icc_union_Ioc_eq_Icc (by norm_num) (by norm_num)).symm
      have hdisj2 : Disjoint (Icc (1 / 2 : ℝ) 1) (Ioc (1 : ℝ) (3 / 2)) :=
        Set.disjoint_left.2 fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2.1
      have h_eq_R : τ ⁻¹' s ∩ Icc (1 / 2 : ℝ) 1 = s ∩ Icc (1 / 2 : ℝ) 1 := by
        ext u; simp only [mem_inter_iff, mem_preimage, mem_Icc, τ]
        exact and_congr_left fun hu ↦ by
          rw [ite_eq_right_iff.mpr fun hlt ↦ absurd hu.1 (not_le_of_gt hlt)]
      have h_eq_L : τ ⁻¹' s ∩ Ico (0 : ℝ) (1 / 2) = (· + (1 : ℝ)) ⁻¹' (s ∩ Ico 1 (3 / 2)) := by
        ext u; simp only [mem_inter_iff, mem_preimage, mem_Ico, τ]
        by_cases hlt : u < 1 / 2
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
          exact ⟨fun ⟨hs', hu0, _⟩ ↦ ⟨hs', by linarith, by linarith⟩,
            fun ⟨hs', hu1, hu3⟩ ↦ ⟨hs', by linarith, by linarith⟩⟩
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt]
          exact ⟨fun h ↦ absurd h.2.2 hlt, fun h ↦ absurd (by linarith [h.2.2]) hlt⟩
      rw [hpart1, inter_union_distrib_left, measure_union (hdisj1.mono inter_subset_right
          inter_subset_right) ((hτ_meas hs).inter measurableSet_Icc),
        hpart2, inter_union_distrib_left, measure_union (hdisj2.mono inter_subset_right
          inter_subset_right) (hs.inter measurableSet_Ioc), add_comm, h_eq_L, h_eq_R,
        (measurePreserving_add_right volume (1 : ℝ)).measure_preimage
          (hs.inter measurableSet_Ico).nullMeasurableSet,
        measure_congr (Filter.EventuallyEqSet.inter Filter.EventuallyEqSet.rfl Ico_ae_eq_Icc),
        measure_congr (Filter.EventuallyEqSet.inter Filter.EventuallyEqSet.rfl Ioc_ae_eq_Icc)]
    calc μ.map T₁ = ((μ.map T₁).map coordZeroEquiv).map coordZeroEquiv.symm := by
          rw [Measure.map_map coordZeroEquiv.symm.measurable coordZeroEquiv.measurable]; simp
      _ = (ν.map coordZeroEquiv).map coordZeroEquiv.symm := by rw [hmap1]
      _ = ν := by
          rw [Measure.map_map coordZeroEquiv.symm.measurable coordZeroEquiv.measurable]; simp
  have hW_rpow_le : TauCeti.wassersteinEDist (ENNReal.ofReal (1 / 2)) μ ν ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (1 / 2) := by
    have hrpow : TauCeti.wassersteinEDist (ENNReal.ofReal (1 / 2)) μ ν ^ (1 / 2 : ℝ) =
        TauCeti.transportCost (fun z ↦ edist z.1 z.2 ^ (1 / 2 : ℝ)) μ ν := by
      have hp0 : ENNReal.ofReal (1 / 2) ≠ 0 := (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
      simpa [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2)] using
        TauCeti.wassersteinEDist_rpow_eq_transportCost measurable_edist hp0 ENNReal.ofReal_ne_top
          μ ν
    rw [hrpow]
    refine (TauCeti.transportCost_le_lintegral_of_hasLaw ⟨hT₁_meas.aemeasurable,
      hT₁_map⟩ _).trans ?_
    let S₀ : Set (EuclideanSpace ℝ (Fin 1)) := {y | y 0 < 1 / 2}
    have hS₀_meas : MeasurableSet S₀ := measurableSet_lt coordZeroEquiv.measurable measurable_const
    have hint_le : ∫⁻ x, edist x (T₁ x) ^ (1 / 2 : ℝ) ∂μ ≤
        ∫⁻ x, S₀.indicator (fun _ ↦ (1 : ℝ≥0∞)) x ∂μ := lintegral_mono fun x ↦ by
      dsimp only [T₁, S₀]; split_ifs with hlt
      · rw [indicator_of_mem hlt, eDist_eq_eNorm_sub, sub_add_cancel_left, eNorm_neg,
          ← ofReal_norm, norm_euclideanFinOne]; simp
      · rw [indicator_of_notMem hlt, edist_self, ENNReal.zero_rpow_of_pos (by norm_num)]
    refine hint_le.trans ?_
    rw [lintegral_indicator hS₀_meas, setLIntegral_one]
    have hpre_eq : S₀ = coordZeroEquiv ⁻¹' Iio (1 / 2) := rfl
    rw [hpre_eq, ← Measure.map_apply coordZeroEquiv.measurable measurableSet_Iio, hμ_map_e,
      Measure.restrict_apply measurableSet_Iio]
    have hinter : Iio (1 / 2 : ℝ) ∩ Icc 0 1 = Ico 0 (1 / 2) := by
      ext u; simp only [mem_inter_iff, mem_Iio, mem_Icc, mem_Ico]
      exact ⟨fun h ↦ ⟨h.2.1, h.1⟩, fun h ↦ ⟨h.2, h.1, by linarith [h.2]⟩⟩
    rw [hinter, Real.volume_Ico]; norm_num
  have hid : (WithLp.toLp (2 : ℝ≥0∞) ∘ WithLp.ofLp :
      EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) = id := rfl
  have hfin : TauCeti.wassersteinEDist (ENNReal.ofReal (1 / 2))
      (μ.map (WithLp.toLp 2 ∘ WithLp.ofLp))
      (ν.map (WithLp.toLp 2 ∘ WithLp.ofLp)) ≠ ∞ := by
    rw [hid, Measure.map_id, Measure.map_id]
    intro htop; rw [htop, ENNReal.top_rpow_of_pos (by norm_num)] at hW_rpow_le
    simp at hW_rpow_le
  refine ⟨h0_nn, integrable_indIcc 0, integral_indIcc 0,
    fun x ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) x,
    integrable_indIcc (1 / 2), integral_indIcc (1 / 2),
    fun x ↦ indicator_le' (fun _ _ ↦ le_rfl) (fun _ _ ↦ zero_le_one) x,
    fun x ↦ indicator_le' (fun _ _ ↦ le_rfl) (fun _ _ ↦ zero_le_one) x, hfin, ?_⟩
  rintro ⟨T, hT_meas, hT_map, _, hT_cost, hT_dens⟩
  rw [hid, Measure.map_id, Measure.map_id] at hT_cost
  have hcost_real : ∫ y, ‖T y - y‖ ^ (1 / 2 : ℝ) * indIcc 0 y ≤ 1 / 2 :=
    (ENNReal.ofReal_le_ofReal_iff (by norm_num)).1 (hT_cost.trans hW_rpow_le)
  have h0_meas : MeasurableSet {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc (0 : ℝ) 1} :=
    measurableSet_Icc.preimage coordZeroEquiv.measurable
  have h12_meas : MeasurableSet {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc (1 / 2 : ℝ) (3 / 2)} :=
    measurableSet_Icc.preimage coordZeroEquiv.measurable
  have h0_eq : (0 : ℝ) + 1 = 1 := zero_add 1
  have h32_eq : (1 / 2 : ℝ) + 1 = 3 / 2 := by norm_num
  have hy_sq : ∫ y, (y 0 - 1 / 2) ^ 2 * indIcc 0 y = 1 / 12 := by
    simpa using integral_sub_sq_mul_indIcc 0
  have hint_y : Integrable (fun y ↦ (y 0 - 1 / 2) ^ 2 * indIcc 0 y) volume := by
    have hrew : (fun y : EuclideanSpace ℝ (Fin 1) ↦ (y 0 - 1 / 2) ^ 2 * indIcc 0 y) =
        ((Icc (0 : ℝ) 1).indicator (fun u ↦ (u - 1 / 2) ^ 2)) ∘ coordZeroEquiv := funext fun y ↦ by
      by_cases hy : y 0 ∈ Icc (0 : ℝ) 1
      · have hy' : y ∈ {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc (0 : ℝ) 1} := hy
        have hy'' : y ∈ {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc (0 : ℝ) (0 + 1)} := by
          simpa [h0_eq] using hy'
        rw [indIcc, indicator_of_mem hy'', mul_one]
        change _ = (Icc (0 : ℝ) 1).indicator (fun u ↦ (u - 1 / 2) ^ 2) (y 0)
        rw [indicator_of_mem hy]
      · have hy' : y ∉ {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc (0 : ℝ) 1} := hy
        have hy'' : y ∉ {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc (0 : ℝ) (0 + 1)} := by
          simpa [h0_eq] using hy'
        rw [indIcc, indicator_of_notMem hy'', mul_zero]
        change (0 : ℝ) = (Icc (0 : ℝ) 1).indicator (fun u ↦ (u - 1 / 2) ^ 2) (y 0)
        rw [indicator_of_notMem hy]
    rw [hrew]
    exact (volume_preserving_coordZeroEquiv.integrable_comp_emb
      coordZeroEquiv.measurableEmbedding).2
      (((by fun_prop : Continuous fun u : ℝ ↦ (u -
        1 / 2) ^ 2).integrableOn_Icc).integrable_indicator
        measurableSet_Icc)
  have hμ0 : μ = volume.restrict {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc (0 : ℝ) 1} := by
    dsimp only [μ]; rw [withDensity_indIcc_eq_restrict 0, h0_eq]
  have hint_Ty : Integrable (fun y ↦ (T y 0 - 1) ^ 2 * indIcc 0 y) volume := by
    have hrew0 : (fun y : EuclideanSpace ℝ (Fin 1) ↦ (T y 0 - 1) ^ 2 * indIcc 0 y) =
        {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc (0 : ℝ) 1}.indicator
          (fun y ↦ (T y 0 - 1) ^ 2) := funext fun y ↦ by
      by_cases hy : y 0 ∈ Icc (0 : ℝ) 1
      · have hy' : y ∈ {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc (0 : ℝ) 1} := hy
        have hy'' : y ∈ {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc (0 : ℝ) (0 + 1)} := by
          simpa [h0_eq] using hy'
        rw [indicator_of_mem hy', indIcc, indicator_of_mem hy'', mul_one]
      · have hy' : y ∉ {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc (0 : ℝ) 1} := hy
        have hy'' : y ∉ {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc (0 : ℝ) (0 + 1)} := by
          simpa [h0_eq] using hy'
        rw [indicator_of_notMem hy', indIcc, indicator_of_notMem hy'', mul_zero]
    rw [hrew0, integrable_indicator_iff h0_meas, IntegrableOn, ← hμ0]
    change Integrable ((fun z : EuclideanSpace ℝ (Fin 1) ↦ (z 0 - 1) ^ 2) ∘ T) μ
    rw [← integrable_map_measure
      (by fun_prop : AEStronglyMeasurable (fun z : EuclideanSpace ℝ (Fin 1) ↦ (z 0 - 1) ^ 2) _)
      hT_meas.aemeasurable, hT_map]
    dsimp only [ν]
    rw [withDensity_indIcc_eq_restrict (1 / 2), h32_eq]
    change IntegrableOn (fun z : EuclideanSpace ℝ (Fin 1) ↦ (z 0 - 1) ^ 2)
      {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc (1 / 2 : ℝ) (3 / 2)} volume
    rw [← integrable_indicator_iff h12_meas]
    have hrew2 : {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc (1 / 2 : ℝ) (3 / 2)}.indicator
        (fun z ↦ (z 0 - 1) ^ 2) =
        ((Icc (1 / 2 : ℝ) (3 / 2)).indicator (fun u ↦ (u - 1) ^ 2)) ∘ coordZeroEquiv :=
      funext fun z ↦ by
        dsimp only [Function.comp_apply]
        by_cases hz : z 0 ∈ Icc (1 / 2 : ℝ) (3 / 2)
        · have hz' : z ∈ {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc (1 / 2 : ℝ) (3 / 2)} := hz
          rw [indicator_of_mem hz']
          change _ = (Icc (1 / 2 : ℝ) (3 / 2)).indicator (fun u ↦ (u - 1) ^ 2) (z 0)
          rw [indicator_of_mem hz]
        · have hz' : z ∉ {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc (1 / 2 : ℝ) (3 / 2)} := hz
          rw [indicator_of_notMem hz']
          change (0 : ℝ) = (Icc (1 / 2 : ℝ) (3 / 2)).indicator (fun u ↦ (u - 1) ^ 2) (z 0)
          rw [indicator_of_notMem hz]
    rw [hrew2]
    exact (volume_preserving_coordZeroEquiv.integrable_comp_emb
      coordZeroEquiv.measurableEmbedding).2
      (((by fun_prop : Continuous fun u : ℝ ↦ (u - 1) ^ 2).integrableOn_Icc).integrable_indicator
        measurableSet_Icc)
  have hTy_sq : ∫ y, (T y 0 - 1) ^ 2 * indIcc 0 y = 1 / 12 := by
    have hrew0 : (fun y : EuclideanSpace ℝ (Fin 1) ↦ (T y 0 - 1) ^ 2 * indIcc 0 y) =
        {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc (0 : ℝ) 1}.indicator
          (fun y ↦ (T y 0 - 1) ^ 2) := funext fun y ↦ by
      by_cases hy : y 0 ∈ Icc (0 : ℝ) 1
      · have hy' : y ∈ {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc (0 : ℝ) 1} := hy
        have hy'' : y ∈ {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc (0 : ℝ) (0 + 1)} := by
          simpa [h0_eq] using hy'
        rw [indicator_of_mem hy', indIcc, indicator_of_mem hy'', mul_one]
      · have hy' : y ∉ {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc (0 : ℝ) 1} := hy
        have hy'' : y ∉ {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc (0 : ℝ) (0 + 1)} := by
          simpa [h0_eq] using hy'
        rw [indicator_of_notMem hy', indIcc, indicator_of_notMem hy'', mul_zero]
    rw [hrew0, integral_indicator h0_meas, ← hμ0]
    change ∫ y, (T y 0 - 1) ^ 2 ∂μ = 1 / 12
    rw [← integral_map hT_meas.aemeasurable
      (by fun_prop : AEStronglyMeasurable (fun z : EuclideanSpace ℝ (Fin 1) ↦ (z 0 - 1) ^ 2) _),
      hT_map]
    dsimp only [ν]
    rw [withDensity_indIcc_eq_restrict (1 / 2), h32_eq]
    change ∫ z in {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc (1 / 2 : ℝ) (3 / 2)},
      (z 0 - 1) ^ 2 = 1 / 12
    rw [← integral_indicator h12_meas]
    have h12 := integral_sub_sq_mul_indIcc (1 / 2); norm_num at h12
    refine Eq.trans (integral_congr_ae (ae_of_all _ fun z ↦ ?_)) h12
    by_cases hz : z 0 ∈ Icc (1 / 2 : ℝ) (3 / 2)
    · have hz' : z ∈ {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc (1 / 2 : ℝ) (3 / 2)} := hz
      have hz'' : z ∈ {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc (1 / 2 : ℝ) (1 / 2 + 1)} := by
        change z 0 ∈ Icc (1 / 2 : ℝ) (1 / 2 + 1)
        rwa [h32_eq]
      rw [indicator_of_mem hz', indIcc, indicator_of_mem hz'', mul_one]
    · have hz' : z ∉ {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc (1 / 2 : ℝ) (3 / 2)} := hz
      have hz'' : z ∉ {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc (1 / 2 : ℝ) (1 / 2 + 1)} := by
        change z 0 ∉ Icc (1 / 2 : ℝ) (1 / 2 + 1)
        rwa [h32_eq]
      rw [indicator_of_notMem hz', indIcc, indicator_of_notMem hz'', mul_zero]
  let S : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun y ↦ (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • T y
  have hS_meas : Measurable S := by fun_prop
  have hS_dens : μ.map S ≤ volume := by
    have h := hT_dens (1 / 2) ⟨by norm_num, by norm_num⟩
    have hsub : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rwa [hsub, max_self, ENNReal.ofReal_one, one_smul] at h
  have hS_push_dens : (μ.map S).map coordZeroEquiv ≤ volume :=
    Measure.le_iff.2 fun s hs ↦ by
      rw [Measure.map_apply coordZeroEquiv.measurable hs]
      exact (Measure.le_iff.1 hS_dens _ (coordZeroEquiv.measurable hs)).trans_eq
        (volume_preserving_coordZeroEquiv.measure_preimage hs.nullMeasurableSet)
  have : IsProbabilityMeasure ((μ.map S).map coordZeroEquiv) := ⟨by
    rw [Measure.map_apply coordZeroEquiv.measurable MeasurableSet.univ, preimage_univ,
      Measure.map_apply hS_meas MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hint_Sy : Integrable (fun y ↦ (S y 0 - 3 / 4) ^ 2 * indIcc 0 y) volume := by
    have hmeas_Sy : AEStronglyMeasurable (fun y ↦ (S y 0 - 3 / 4) ^ 2 * indIcc 0 y) volume :=
      ((by fun_prop : Continuous fun u : ℝ ↦ (u - 3 / 4) ^ 2).aestronglyMeasurable.comp_measurable
        (coordZeroEquiv.measurable.comp hS_meas)).mul (integrable_indIcc 0).1
    refine (hint_y.add hint_Ty).mono' hmeas_Sy (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (h0_nn y))]
    have hmid : S y 0 - 3 / 4 = ((y 0 - 1 / 2) + (T y 0 - 1)) / 2 := by
      dsimp only [S, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have hsq_le : (S y 0 - 3 / 4) ^ 2 ≤ (y 0 - 1 / 2) ^ 2 + (T y 0 - 1) ^ 2 := by
      rw [hmid]; nlinarith [sq_nonneg ((y 0 - 1 / 2) - (T y 0 - 1))]
    calc (S y 0 - 3 / 4) ^ 2 * indIcc 0 y
        ≤ ((y 0 - 1 / 2) ^ 2 + (T y 0 - 1) ^ 2) * indIcc 0 y :=
          mul_le_mul_of_nonneg_right hsq_le (h0_nn y)
      _ = (y 0 - 1 / 2) ^ 2 * indIcc 0 y + (T y 0 - 1) ^ 2 * indIcc 0 y := by ring
  have hS_int_eq : ∫ y, (S y 0 - 3 / 4) ^ 2 * indIcc 0 y =
      ∫ u, (u - 3 / 4) ^ 2 ∂((μ.map S).map coordZeroEquiv) := by
    have hrew0 : (fun y : EuclideanSpace ℝ (Fin 1) ↦ (S y 0 - 3 / 4) ^ 2 * indIcc 0 y) =
        {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc (0 : ℝ) 1}.indicator
          (fun y ↦ (S y 0 - 3 / 4) ^ 2) := funext fun y ↦ by
      by_cases hy : y 0 ∈ Icc (0 : ℝ) 1
      · have hy' : y ∈ {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc (0 : ℝ) 1} := hy
        have hy'' : y ∈ {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc (0 : ℝ) (0 + 1)} := by
          simpa [h0_eq] using hy'
        rw [indicator_of_mem hy', indIcc, indicator_of_mem hy'', mul_one]
      · have hy' : y ∉ {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc (0 : ℝ) 1} := hy
        have hy'' : y ∉ {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc (0 : ℝ) (0 + 1)} := by
          simpa [h0_eq] using hy'
        rw [indicator_of_notMem hy', indIcc, indicator_of_notMem hy'', mul_zero]
    rw [hrew0, integral_indicator h0_meas, ← hμ0,
      Measure.map_map coordZeroEquiv.measurable hS_meas,
      integral_map (coordZeroEquiv.measurable.comp hS_meas).aemeasurable
        (by fun_prop : AEStronglyMeasurable (fun u : ℝ ↦ (u - 3 / 4) ^ 2) _)]
    rfl
  have hint_S_push : Integrable (fun u : ℝ ↦ (u - 3 / 4) ^ 2) ((μ.map S).map coordZeroEquiv) := by
    rw [Measure.map_map coordZeroEquiv.measurable hS_meas,
      integrable_map_measure
        (by fun_prop : AEStronglyMeasurable (fun u : ℝ ↦ (u - 3 / 4) ^ 2) _)
        (coordZeroEquiv.measurable.comp hS_meas).aemeasurable]
    change Integrable (fun y ↦ (S y 0 - 3 / 4) ^ 2) μ
    rw [hμ0]
    change IntegrableOn (fun y ↦ (S y 0 - 3 / 4) ^ 2)
      {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc (0 : ℝ) 1} volume
    rw [← integrable_indicator_iff h0_meas]
    have hrew0 : {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc (0 : ℝ) 1}.indicator
        (fun y ↦ (S y 0 - 3 / 4) ^ 2) =
        fun y ↦ (S y 0 - 3 / 4) ^ 2 * indIcc 0 y := funext fun y ↦ by
      by_cases hy : y 0 ∈ Icc (0 : ℝ) 1
      · have hy' : y ∈ {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc (0 : ℝ) 1} := hy
        have hy'' : y ∈ {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc (0 : ℝ) (0 + 1)} := by
          simpa [h0_eq] using hy'
        rw [indicator_of_mem hy', indIcc, indicator_of_mem hy'', mul_one]
      · have hy' : y ∉ {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc (0 : ℝ) 1} := hy
        have hy'' : y ∉ {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc (0 : ℝ) (0 + 1)} := by
          simpa [h0_eq] using hy'
        rw [indicator_of_notMem hy', indIcc, indicator_of_notMem hy'', mul_zero]
    rwa [hrew0]
  have h_bathtub : (1 / 12 : ℝ) ≤ ∫ y, (S y 0 - 3 / 4) ^ 2 * indIcc 0 y :=
    hS_int_eq ▸ bathtub_half_Icc hS_push_dens hint_S_push
  have hint_diff : Integrable
      (fun y : EuclideanSpace ℝ (Fin 1) ↦ (T y 0 - y 0 - 1 / 2) ^ 2 * indIcc 0 y) volume := by
    have hid_alg : (fun y : EuclideanSpace ℝ (Fin 1) ↦ (T y 0 - y 0 - 1 / 2) ^ 2 * indIcc 0 y) =
        (fun y ↦ 2 * ((y 0 - 1 / 2) ^ 2 * indIcc 0 y) + 2 * ((T y 0 - 1) ^ 2 * indIcc 0 y)) -
          fun y ↦ 4 * ((S y 0 - 3 / 4) ^ 2 * indIcc 0 y) := funext fun y ↦ by
      dsimp only [Pi.sub_apply]
      have hS0 : S y 0 = (y 0 + T y 0) / 2 := by
        dsimp only [S, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [hS0]; ring
    rw [hid_alg]; exact ((hint_y.const_mul 2).add (hint_Ty.const_mul 2)).sub (hint_Sy.const_mul 4)
  have hint_diff_le : ∫ y, (T y 0 - y 0 - 1 / 2) ^ 2 * indIcc 0 y ≤ 0 := by
    have hpt : (fun y : EuclideanSpace ℝ (Fin 1) ↦ (T y 0 - y 0 - 1 / 2) ^ 2 * indIcc 0 y) =
        fun y ↦ (2 * ((y 0 - 1 / 2) ^ 2 * indIcc 0 y) + 2 * ((T y 0 - 1) ^ 2 * indIcc 0 y)) -
          (4 : ℝ) * ((S y 0 - 3 / 4) ^ 2 * indIcc 0 y) := funext fun y ↦ by
      have hS0 : S y 0 = (y 0 + T y 0) / 2 := by
        dsimp only [S, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [hS0]; ring
    have h12_int : Integrable
        (fun y ↦ 2 * ((y 0 - 1 / 2) ^ 2 * indIcc 0 y) + 2 * ((T y 0 - 1) ^ 2 * indIcc 0 y))
        volume := (hint_y.const_mul 2).add (hint_Ty.const_mul 2)
    rw [hpt]
    change (∫ y, (2 * ((y 0 - 1 / 2) ^ 2 * indIcc 0 y) + 2 * ((T y 0 - 1) ^ 2 * indIcc 0 y)) -
      (4 : ℝ) * ((S y 0 - 3 / 4) ^ 2 * indIcc 0 y)) ≤ 0
    rw [integral_sub h12_int (hint_Sy.const_mul 4)]
    change (∫ y, 2 * ((y 0 - 1 / 2) ^ 2 * indIcc 0 y) +
      2 * ((T y 0 - 1) ^ 2 * indIcc 0 y)) - _ ≤ 0
    rw [integral_add (hint_y.const_mul 2) (hint_Ty.const_mul 2),
      integral_const_mul, integral_const_mul, integral_const_mul, hy_sq, hTy_sq]
    linarith
  have hae_diff_zero :
      (fun y : EuclideanSpace ℝ (Fin 1) ↦ (T y 0 - y 0 - 1 / 2) ^ 2 * indIcc 0 y) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun y ↦ mul_nonneg (sq_nonneg _) (h0_nn y)) hint_diff).1
      (le_antisymm hint_diff_le (integral_nonneg fun y ↦ mul_nonneg (sq_nonneg _) (h0_nn y)))
  have hae_cost : (fun y : EuclideanSpace ℝ (Fin 1) ↦ ‖T y -
    y‖ ^ (1 / 2 : ℝ) * indIcc 0 y) =ᵐ[volume]
      fun y ↦ (1 / 2 : ℝ) ^ (1 / 2 : ℝ) * indIcc 0 y :=
    hae_diff_zero.mono fun y hy ↦ by
      dsimp only [Pi.zero_apply] at hy ⊢
      simp only [mul_eq_zero, sq_eq_zero_iff, sub_eq_zero] at hy
      rcases hy with hTy_eq | hf0
      · rw [norm_euclideanFinOne, PiLp.sub_apply, hTy_eq,
          abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      · simp [hf0]
  have hcost_val : ∫ y, ‖T y - y‖ ^ (1 / 2 : ℝ) * indIcc 0 y = (1 / 2 : ℝ) ^ (1 / 2 : ℝ) := by
    rw [integral_congr_ae hae_cost, integral_const_mul, integral_indIcc 0, mul_one]
  have hgt : (1 / 2 : ℝ) < (1 / 2 : ℝ) ^ (1 / 2 : ℝ) := by
    have h1 : ((1 / 2 : ℝ) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) = 1 / 2 := by
      rw [← Real.rpow_mul (by norm_num)]; norm_num
    conv_lhs => rw [← h1]
    exact Real.rpow_lt_rpow (by norm_num) (by norm_num) (by norm_num)
  linarith

end SharpnessCounterexample

end PaperLib.MeasureTheory
