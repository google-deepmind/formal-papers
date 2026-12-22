module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import TauCeti.Analysis.Convex.MongeAmpere.Basic

import PaperLib.Geometry.AffineDifferentialGeometry.ChengYauClassification.DirectionalCalculus
import PaperLib.Geometry.AffineDifferentialGeometry.ChengYauClassification.InteriorThirdOrder
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Convex.MongeAmpere.Affine

/-!
# Interior Pogorelov `C²`, Calabi `C³`, and Quadratic Lower Bounds for Constant-RHS Monge–Ampère

Under standard Lean axioms, this module establishes three foundational interior a priori estimates
for convex solutions of constant-right-hand-side Monge–Ampère equations on `ℝⁿ` (`1 ≤ n`).

## Main declarations

- `PaperLib.MongeAmpere.pogorelov_hessian_bound_of_const_det`: the classical Pogorelov interior `C²`
  estimate `(-v x) * ⟪D² v(x) w, w⟫ ≤ exp((1 / 2) * M₁ ^ 2) * (n + 3 * M₁ ^ 2) * ‖w‖ ^ 2`
  for smooth strictly convex solutions of `det (D² v) = c > 0` vanishing on `frontier U`.
- `PaperLib.MongeAmpere.exists_const_det_ball_c2_c3_bounds`: uniform interior `C³` bounds on a
  quantitative inner ball `ball 0 ρ₀` for smooth convex solutions of
  `det (D² w) = c` (`c_lo ≤ c`) uniformly close to a quadratic barrier `u₀` on the unit ball.
- `PaperLib.MongeAmpere.exists_quadratic_lower_bound_of_c11_mongeAmpere`: a quantitative
  strict-convexity (quadratic separation) lower bound for global `C^{1,1}` convex functions whose
  Monge–Ampère measure is bounded below by `lam₀ * volume` on a ball.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff Gradient InnerProductSpace Matrix NNReal Real

namespace PaperLib.MongeAmpere

section PogorelovConstDet

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

private lemma isSymmetric_hessian_of_contDiffAt {u : E → ℝ} {x : E} (hu : ContDiffAt ℝ 2 u x) :
    (fderiv ℝ (∇ u) x).toLinearMap.IsSymmetric := by
  have hgrad : ContDiffAt ℝ 1 (∇ u) x :=
    (InnerProductSpace.toDual ℝ E).symm.contDiff.contDiffAt.comp x
      (hu.fderiv_right (m := 1) (by norm_num))
  exact TauCeti.isSymmetric_of_hasFDerivAt_gradient
    ((hu.eventually (by norm_num)).mono fun y hy ↦ hy.differentiableAt (by norm_num))
    (hgrad.differentiableAt one_ne_zero).hasFDerivAt

private lemma const_det_W_derivs {v : E → ℝ} {x₀ : E}
    (hv_cd : ContDiffAt ℝ ∞ v x₀) (hV_pos : 0 < -v x₀)
    (b : OrthonormalBasis (Fin n) ℝ E) (i₀ : Fin n) {lam : Fin n → ℝ}
    (hlam_pos : ∀ i, 0 < lam i) (hdiag : TauCeti.hessMat b v x₀ = Matrix.diagonal lam) :
    let V : E → ℝ := fun x ↦ -v x
    let h11 : E → ℝ := fun x ↦ TauCeti.dirFDeriv (b i₀) (TauCeti.dirFDeriv (b i₀) v) x
    let Wfun : E → ℝ := fun x ↦
      Real.log (V x) + (1 / 2 : ℝ) * (∑ k : Fin n, (TauCeti.dirFDeriv (b k) v x) ^ 2) +
        Real.log (h11 x)
    ContDiffAt ℝ ∞ Wfun x₀ ∧
    (∀ i : Fin n,
      TauCeti.dirFDeriv (b i) Wfun x₀ =
        -TauCeti.dirFDeriv (b i) v x₀ / V x₀ + TauCeti.dirFDeriv (b i) v x₀ * lam i +
          TauCeti.dirFDeriv (b i) h11 x₀ / lam i₀) ∧
    (∀ i : Fin n,
      TauCeti.dirFDeriv (b i) (TauCeti.dirFDeriv (b i) Wfun) x₀ =
        -lam i / V x₀ - (TauCeti.dirFDeriv (b i) v x₀) ^ 2 / (V x₀) ^ 2 + (lam i) ^ 2 +
          (∑ k : Fin n, TauCeti.dirFDeriv (b k) v x₀ *
            TauCeti.dirFDeriv (b i) (TauCeti.dirFDeriv (b i) (TauCeti.dirFDeriv (b k) v)) x₀) +
          TauCeti.dirFDeriv (b i) (TauCeti.dirFDeriv (b i) h11) x₀ / lam i₀ -
          (TauCeti.dirFDeriv (b i) h11 x₀) ^ 2 / (lam i₀) ^ 2) := by
  intro V h11 Wfun
  have hh11_val : h11 x₀ = lam i₀ := by
    have := congrFun (congrFun hdiag i₀) i₀
    simpa [h11, TauCeti.hessMat_apply] using this
  have hh11_pos : 0 < h11 x₀ := by rw [hh11_val]; exact hlam_pos i₀
  have hcd_V : ContDiffAt ℝ ∞ V x₀ := hv_cd.neg
  have hcd_h11 : ContDiffAt ℝ ∞ h11 x₀ :=
    TauCeti.contDiffAt_dirDeriv_infty (TauCeti.contDiffAt_dirDeriv_infty hv_cd)
  have hcd_W : ContDiffAt ℝ ∞ Wfun x₀ :=
    ((hcd_V.log hV_pos.ne').add
      (contDiffAt_const.mul (ContDiffAt.sum fun k _ ↦
        (TauCeti.contDiffAt_dirDeriv_infty hv_cd).pow 2))).add (hcd_h11.log hh11_pos.ne')
  have hv2_diag : ∀ i j : Fin n,
      TauCeti.dirFDeriv (b i) (TauCeti.dirFDeriv (b j) v) x₀ = if i = j then lam i else 0 :=
    fun i j ↦ by
      have := congrFun (congrFun hdiag i) j
      simpa [TauCeti.hessMat_apply, Matrix.diagonal_apply] using this
  have hdV : ∀ i : Fin n, TauCeti.dirFDeriv (b i) V x₀ = -TauCeti.dirFDeriv (b i) v x₀ :=
    fun i ↦ by simp [V]
  have hd2V : ∀ i : Fin n, TauCeti.dirFDeriv (b i) (TauCeti.dirFDeriv (b i) V) x₀ = -lam i :=
    fun i ↦ by
      have hev : TauCeti.dirFDeriv (b i) V =ᶠ[𝓝 x₀] fun y ↦ -TauCeti.dirFDeriv (b i) v y :=
        Filter.Eventually.of_forall fun y ↦ by simp [V]
      rw [TauCeti.dirDeriv_congr_of_eventuallyEq hev, TauCeti.dirDeriv_neg, hv2_diag i i]
      simp
  have hd1_pt : ∀ (i : Fin n) (y : E), ContDiffAt ℝ 3 v y → 0 < V y → 0 < h11 y →
      TauCeti.dirFDeriv (b i) Wfun y =
        TauCeti.dirFDeriv (b i) V y * (V y)⁻¹ +
          (∑ k : Fin n,
            TauCeti.dirFDeriv (b k) v y * TauCeti.dirFDeriv (b i) (TauCeti.dirFDeriv (b k) v) y) +
          TauCeti.dirFDeriv (b i) h11 y * (h11 y)⁻¹ := by
    intro i y hvy hVy hhy
    have hcd_Vy : ContDiffAt ℝ 1 V y := (hvy.of_le (by norm_num)).neg
    have hcd_hy : ContDiffAt ℝ 1 h11 y :=
      TauCeti.contDiffAt_dirDeriv (r := 1)
        (TauCeti.contDiffAt_dirDeriv (r := 2) (hvy.of_le (by norm_num)))
    have hcd_vk : ∀ k : Fin n, DifferentiableAt ℝ (TauCeti.dirFDeriv (b k) v) y := fun k ↦
      (TauCeti.contDiffAt_dirDeriv (r := 1) (hvy.of_le (by norm_num))).differentiableAt one_ne_zero
    have hcd_Vlog : ContDiffAt ℝ 1 (fun z ↦ Real.log (V z)) y := hcd_Vy.log hVy.ne'
    have hcd_sum : ContDiffAt ℝ 1
        (fun z ↦ (1 / 2 : ℝ) * ∑ k : Fin n, (TauCeti.dirFDeriv (b k) v z) ^ 2) y :=
      contDiffAt_const.mul (ContDiffAt.sum
        (f := fun k z ↦ (TauCeti.dirFDeriv (b k) v z) ^ 2) fun k _ ↦
        (TauCeti.contDiffAt_dirDeriv (r := 1) (hvy.of_le (by norm_num))).pow 2)
    have h1 := TauCeti.dirDeriv_add (v := b i)
      ((hcd_Vlog.add hcd_sum).differentiableAt one_ne_zero)
      ((hcd_hy.log hhy.ne').differentiableAt one_ne_zero)
    have h2 := TauCeti.dirDeriv_add (v := b i)
      (hcd_Vlog.differentiableAt one_ne_zero) (hcd_sum.differentiableAt one_ne_zero)
    have h3 : TauCeti.dirFDeriv (b i) (fun z ↦ Real.log (V z)) y =
        TauCeti.dirFDeriv (b i) V y * (V y)⁻¹ := by
      rw [TauCeti.dirDeriv_log (hcd_Vy.differentiableAt one_ne_zero) hVy.ne', div_eq_mul_inv]
    have h4 : TauCeti.dirFDeriv (b i)
        (fun z ↦ (1 / 2 : ℝ) * ∑ k : Fin n, (TauCeti.dirFDeriv (b k) v z) ^ 2) y =
        ∑ k : Fin n,
          TauCeti.dirFDeriv (b k) v y * TauCeti.dirFDeriv (b i) (TauCeti.dirFDeriv (b k) v) y := by
      rw [TauCeti.dirDeriv_const_mul (1 / 2 : ℝ) (DifferentiableAt.fun_sum (u := Finset.univ)
          (A := fun k z ↦ (TauCeti.dirFDeriv (b k) v z) ^ 2) fun k _ ↦ (hcd_vk k).pow 2),
        TauCeti.dirDeriv_sum Finset.univ (F := fun k z ↦ (TauCeti.dirFDeriv (b k) v z) ^ 2)
          fun k _ ↦ (hcd_vk k).pow 2]
      simp_rw [TauCeti.dirDeriv_sq (hcd_vk _), Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    have h5 : TauCeti.dirFDeriv (b i) (fun z ↦ Real.log (h11 z)) y =
        TauCeti.dirFDeriv (b i) h11 y * (h11 y)⁻¹ := by
      rw [TauCeti.dirDeriv_log (hcd_hy.differentiableAt one_ne_zero) hhy.ne', div_eq_mul_inv]
    dsimp only [Wfun]
    rw [h1, h2, h3, h4, h5]
  refine ⟨hcd_W, fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [hd1_pt i x₀ (hv_cd.of_le (by norm_num)) hV_pos hh11_pos, hdV i, hh11_val]
    have hsumk : ∑ k : Fin n,
        TauCeti.dirFDeriv (b k) v x₀ * TauCeti.dirFDeriv (b i) (TauCeti.dirFDeriv (b k) v) x₀ =
        TauCeti.dirFDeriv (b i) v x₀ * lam i := by
      have ht : ∀ k : Fin n,
          TauCeti.dirFDeriv (b k) v x₀ * TauCeti.dirFDeriv (b i) (TauCeti.dirFDeriv (b k) v) x₀ =
          if i = k then TauCeti.dirFDeriv (b i) v x₀ * lam i else 0 := fun k ↦ by
        rw [hv2_diag i k]; split_ifs with hik <;> [subst hik; skip] <;> ring
      simp_rw [ht]; simp
    rw [hsumk]; ring
  · have hev_W : TauCeti.dirFDeriv (b i) Wfun =ᶠ[𝓝 x₀] fun y ↦
        TauCeti.dirFDeriv (b i) V y * (V y)⁻¹ +
          (∑ k : Fin n,
            TauCeti.dirFDeriv (b k) v y * TauCeti.dirFDeriv (b i) (TauCeti.dirFDeriv (b k) v) y) +
          TauCeti.dirFDeriv (b i) h11 y * (h11 y)⁻¹ := by
      filter_upwards [TauCeti.contDiffAt_eventually_nat 3 hv_cd,
        hcd_V.continuousAt.eventually (Ioi_mem_nhds hV_pos),
        hcd_h11.continuousAt.eventually (Ioi_mem_nhds hh11_pos)] with y hvy hVy hhy
      exact hd1_pt i y hvy hVy hhy
    rw [TauCeti.dirDeriv_congr_of_eventuallyEq hev_W]
    have hcd_Vinv : ContDiffAt ℝ ∞ (fun y ↦ (V y)⁻¹) x₀ := hcd_V.inv hV_pos.ne'
    have hcd_hinv : ContDiffAt ℝ ∞ (fun y ↦ (h11 y)⁻¹) x₀ := hcd_h11.inv hh11_pos.ne'
    have hcd1 : ContDiffAt ℝ ∞ (fun y ↦ TauCeti.dirFDeriv (b i) V y * (V y)⁻¹) x₀ :=
      (TauCeti.contDiffAt_dirDeriv_infty hcd_V).mul hcd_Vinv
    have hcd2 : ContDiffAt ℝ ∞ (fun y ↦
        ∑ k : Fin n,
          TauCeti.dirFDeriv (b k) v y * TauCeti.dirFDeriv (b i) (TauCeti.dirFDeriv (b k) v) y) x₀ :=
      ContDiffAt.sum fun k _ ↦
        (TauCeti.contDiffAt_dirDeriv_infty hv_cd).mul
          (TauCeti.contDiffAt_dirDeriv_infty (TauCeti.contDiffAt_dirDeriv_infty hv_cd))
    have hcd3 : ContDiffAt ℝ ∞ (fun y ↦ TauCeti.dirFDeriv (b i) h11 y * (h11 y)⁻¹) x₀ :=
      (TauCeti.contDiffAt_dirDeriv_infty hcd_h11).mul hcd_hinv
    rw [TauCeti.dirDeriv_add ((hcd1.add hcd2).differentiableAt (by simp))
        (hcd3.differentiableAt (by simp)),
      TauCeti.dirDeriv_add (hcd1.differentiableAt (by simp)) (hcd2.differentiableAt (by simp))]
    have ht1 : TauCeti.dirFDeriv (b i) (fun y ↦ TauCeti.dirFDeriv (b i) V y * (V y)⁻¹) x₀ =
        -lam i / V x₀ - (TauCeti.dirFDeriv (b i) v x₀) ^ 2 / (V x₀) ^ 2 := by
      rw [TauCeti.dirDeriv_mul
          ((TauCeti.contDiffAt_dirDeriv_infty hcd_V).differentiableAt (by simp))
          (hcd_Vinv.differentiableAt (by simp)),
        TauCeti.dirDeriv_inv (hcd_V.differentiableAt (by simp)) hV_pos.ne', hd2V i, hdV i]
      ring
    have ht2 : TauCeti.dirFDeriv (b i) (fun y ↦
        ∑ k : Fin n,
          TauCeti.dirFDeriv (b k) v y * TauCeti.dirFDeriv (b i) (TauCeti.dirFDeriv (b k) v) y) x₀ =
        (lam i) ^ 2 + ∑ k : Fin n, TauCeti.dirFDeriv (b k) v x₀ *
          TauCeti.dirFDeriv (b i) (TauCeti.dirFDeriv (b i) (TauCeti.dirFDeriv (b k) v)) x₀ := by
      have hd_prod : ∀ k : Fin n, DifferentiableAt ℝ
          (fun y ↦ TauCeti.dirFDeriv (b k) v y *
            TauCeti.dirFDeriv (b i) (TauCeti.dirFDeriv (b k) v) y) x₀ :=
        fun k ↦
          ((TauCeti.contDiffAt_dirDeriv_infty hv_cd).differentiableAt (by simp)).fun_mul
            ((TauCeti.contDiffAt_dirDeriv_infty
              (TauCeti.contDiffAt_dirDeriv_infty hv_cd)).differentiableAt (by simp))
      rw [TauCeti.dirDeriv_sum Finset.univ
        (F := fun k y ↦
          TauCeti.dirFDeriv (b k) v y * TauCeti.dirFDeriv (b i) (TauCeti.dirFDeriv (b k) v) y)
        fun k _ ↦ hd_prod k]
      have hterm : ∀ k : Fin n,
          TauCeti.dirFDeriv (b i) (fun y ↦ TauCeti.dirFDeriv (b k) v y *
            TauCeti.dirFDeriv (b i) (TauCeti.dirFDeriv (b k) v) y) x₀ =
          (if i = k then (lam i) ^ 2 else 0) +
            TauCeti.dirFDeriv (b k) v x₀ *
              TauCeti.dirFDeriv (b i) (TauCeti.dirFDeriv (b i) (TauCeti.dirFDeriv (b k) v)) x₀ :=
        fun k ↦ by
          rw [TauCeti.dirDeriv_mul
            ((TauCeti.contDiffAt_dirDeriv_infty hv_cd).differentiableAt (by simp))
            ((TauCeti.contDiffAt_dirDeriv_infty
              (TauCeti.contDiffAt_dirDeriv_infty hv_cd)).differentiableAt (by simp)), hv2_diag i k]
          split_ifs <;> ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    have ht3 : TauCeti.dirFDeriv (b i) (fun y ↦ TauCeti.dirFDeriv (b i) h11 y * (h11 y)⁻¹) x₀ =
        TauCeti.dirFDeriv (b i) (TauCeti.dirFDeriv (b i) h11) x₀ / lam i₀ -
          (TauCeti.dirFDeriv (b i) h11 x₀) ^ 2 / (lam i₀) ^ 2 := by
      rw [TauCeti.dirDeriv_mul
          ((TauCeti.contDiffAt_dirDeriv_infty hcd_h11).differentiableAt (by simp))
          (hcd_hinv.differentiableAt (by simp)),
        TauCeti.dirDeriv_inv (hcd_h11.differentiableAt (by simp)) hh11_pos.ne', hh11_val]
      ring
    rw [ht1, ht2, ht3]; ring

private lemma const_det_third_order_cancel {v : E → ℝ} {x₀ : E}
    (hv_cd : ContDiffAt ℝ ∞ v x₀) (b : OrthonormalBasis (Fin n) ℝ E) (i₀ : Fin n)
    {lam : Fin n → ℝ} (hlam_pos : ∀ i, 0 < lam i) :
    let h11 : E → ℝ := fun x ↦ TauCeti.dirFDeriv (b i₀) (TauCeti.dirFDeriv (b i₀) v) x
    ∑ i ∈ Finset.univ.erase i₀, (lam i)⁻¹ * (TauCeti.dirFDeriv (b i) h11 x₀ / lam i₀) ^ 2 ≤
      (lam i₀)⁻¹ * ∑ i : Fin n, ∑ j : Fin n, (lam i)⁻¹ * (lam j)⁻¹ *
        (TauCeti.dirFDeriv (b i₀) (TauCeti.dirFDeriv (b i) (TauCeti.dirFDeriv (b j) v)) x₀) ^ 2 -
      ∑ i : Fin n, (lam i)⁻¹ * (TauCeti.dirFDeriv (b i) h11 x₀ / lam i₀) ^ 2 := by
  intro h11
  have hsym3 : ∀ i : Fin n,
      TauCeti.dirFDeriv (b i₀) (TauCeti.dirFDeriv (b i) (TauCeti.dirFDeriv (b i₀) v)) x₀ =
        TauCeti.dirFDeriv (b i) h11 x₀ ∧
      TauCeti.dirFDeriv (b i₀) (TauCeti.dirFDeriv (b i₀) (TauCeti.dirFDeriv (b i) v)) x₀ =
        TauCeti.dirFDeriv (b i) h11 x₀ := fun i ↦ by
    have h1 : TauCeti.dirFDeriv (b i₀) (TauCeti.dirFDeriv (b i) (TauCeti.dirFDeriv (b i₀) v)) x₀ =
        TauCeti.dirFDeriv (b i) h11 x₀ :=
      TauCeti.dirDeriv_comm (v := b i₀) (w := b i) (f := TauCeti.dirFDeriv (b i₀) v)
        ((TauCeti.contDiffAt_dirDeriv_infty hv_cd).of_le (by norm_num))
    have hev : (fun y ↦ TauCeti.dirFDeriv (b i₀) (TauCeti.dirFDeriv (b i) v) y) =ᶠ[𝓝 x₀]
        (fun y ↦ TauCeti.dirFDeriv (b i) (TauCeti.dirFDeriv (b i₀) v) y) :=
      (TauCeti.contDiffAt_eventually_nat 2 hv_cd).mono fun y hy ↦ TauCeti.dirDeriv_comm hy
    exact ⟨h1, (TauCeti.dirDeriv_congr_of_eventuallyEq hev).trans h1⟩
  have hrow_i0 :
      ∑ j : Fin n, (lam i₀)⁻¹ * (lam j)⁻¹ *
        (TauCeti.dirFDeriv (b i₀) (TauCeti.dirFDeriv (b i₀) (TauCeti.dirFDeriv (b j) v)) x₀) ^ 2 =
      (lam i₀)⁻¹ * (lam i₀)⁻¹ * (TauCeti.dirFDeriv (b i₀) h11 x₀) ^ 2 +
        ∑ j ∈ Finset.univ.erase i₀,
          (lam i₀)⁻¹ * (lam j)⁻¹ * (TauCeti.dirFDeriv (b j) h11 x₀) ^ 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    exact congrArg₂ (· + ·) (by rw [(hsym3 i₀).2])
      (Finset.sum_congr rfl fun j _ ↦ by rw [(hsym3 j).2])
  have hcol_i0 :
      ∑ i ∈ Finset.univ.erase i₀, (lam i)⁻¹ * (lam i₀)⁻¹ *
        (TauCeti.dirFDeriv (b i₀) (TauCeti.dirFDeriv (b i) (TauCeti.dirFDeriv (b i₀) v)) x₀) ^ 2 ≤
      ∑ i ∈ Finset.univ.erase i₀, ∑ j : Fin n, (lam i)⁻¹ * (lam j)⁻¹ *
        (TauCeti.dirFDeriv (b i₀) (TauCeti.dirFDeriv (b i) (TauCeti.dirFDeriv (b j) v)) x₀) ^ 2 :=
    Finset.sum_le_sum fun i _ ↦
      Finset.single_le_sum
        (f := fun j ↦ (lam i)⁻¹ * (lam j)⁻¹ *
          (TauCeti.dirFDeriv (b i₀) (TauCeti.dirFDeriv (b i) (TauCeti.dirFDeriv (b j) v)) x₀) ^ 2)
        (fun j _ ↦ by have := hlam_pos i; have := hlam_pos j; positivity) (Finset.mem_univ i₀)
  have hdbl :
      (lam i₀)⁻¹ * (lam i₀)⁻¹ * (TauCeti.dirFDeriv (b i₀) h11 x₀) ^ 2 +
        2 * ∑ i ∈ Finset.univ.erase i₀,
          (lam i₀)⁻¹ * (lam i)⁻¹ * (TauCeti.dirFDeriv (b i) h11 x₀) ^ 2 ≤
      ∑ i : Fin n, ∑ j : Fin n, (lam i)⁻¹ * (lam j)⁻¹ *
        (TauCeti.dirFDeriv (b i₀)
          (TauCeti.dirFDeriv (b i) (TauCeti.dirFDeriv (b j) v)) x₀) ^ 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hrow_i0]
    have hcol_eq :
        ∑ i ∈ Finset.univ.erase i₀, (lam i)⁻¹ * (lam i₀)⁻¹ *
          (TauCeti.dirFDeriv (b i₀) (TauCeti.dirFDeriv (b i) (TauCeti.dirFDeriv (b i₀) v)) x₀) ^ 2 =
        ∑ i ∈ Finset.univ.erase i₀,
          (lam i₀)⁻¹ * (lam i)⁻¹ * (TauCeti.dirFDeriv (b i) h11 x₀) ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by rw [(hsym3 i).1]; ring
    linarith
  have hsub_split :
      ∑ i : Fin n, (lam i)⁻¹ * (TauCeti.dirFDeriv (b i) h11 x₀ / lam i₀) ^ 2 =
      (lam i₀)⁻¹ * ((lam i₀)⁻¹ * (lam i₀)⁻¹ * (TauCeti.dirFDeriv (b i₀) h11 x₀) ^ 2) +
        ∑ i ∈ Finset.univ.erase i₀, (lam i)⁻¹ * (TauCeti.dirFDeriv (b i) h11 x₀ / lam i₀) ^ 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]; congr 1; ring
  have hmul := mul_le_mul_of_nonneg_left hdbl (inv_pos.mpr (hlam_pos i₀)).le
  have hmul_eq :
      (lam i₀)⁻¹ * ((lam i₀)⁻¹ * (lam i₀)⁻¹ * (TauCeti.dirFDeriv (b i₀) h11 x₀) ^ 2 +
        2 * ∑ i ∈ Finset.univ.erase i₀,
          (lam i₀)⁻¹ * (lam i)⁻¹ * (TauCeti.dirFDeriv (b i) h11 x₀) ^ 2) =
      (lam i₀)⁻¹ * ((lam i₀)⁻¹ * (lam i₀)⁻¹ * (TauCeti.dirFDeriv (b i₀) h11 x₀) ^ 2) +
        2 * ∑ i ∈ Finset.univ.erase i₀,
          (lam i)⁻¹ * (TauCeti.dirFDeriv (b i) h11 x₀ / lam i₀) ^ 2 := by
    rw [mul_add]; congr 1
    rw [← mul_assoc, mul_comm (lam i₀)⁻¹ 2, mul_assoc]; congr 1
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hmul_eq] at hmul; rw [hsub_split]; linarith

private lemma const_det_max_point_bound (hn : 1 ≤ n)
    {W U : Set E} (hW : IsOpen W) (hU : IsOpen U) (hU_sub : U ⊆ W)
    {v : E → ℝ} {c M₁ : ℝ} (hv : ContDiffOn ℝ ∞ v W)
    (hv_lt : ∀ x ∈ U, v x < 0) (hpde : ∀ x ∈ U, (fderiv ℝ (∇ v) x).det = c)
    (hbd₁ : ∀ x ∈ U, ‖∇ v x‖ ≤ M₁) {x₀ : E} (hx₀ : x₀ ∈ U)
    (b : OrthonormalBasis (Fin n) ℝ E) (i₀ : Fin n) {lam : Fin n → ℝ}
    (hlam_pos : ∀ i, 0 < lam i) (hdiag : TauCeti.hessMat b v x₀ = Matrix.diagonal lam)
    (hmax_loc : IsLocalMax
      (fun x ↦ (-v x) * Real.exp ((1 / 2 : ℝ) * ‖∇ v x‖ ^ 2) *
        ⟪fderiv ℝ (∇ v) x (b i₀), b i₀⟫_ℝ) x₀) :
    (-v x₀) * lam i₀ ≤ (n : ℝ) + 3 * M₁ ^ 2 := by
  let V : E → ℝ := fun x ↦ -v x
  let h11 : E → ℝ := fun x ↦ TauCeti.dirFDeriv (b i₀) (TauCeti.dirFDeriv (b i₀) v) x
  let Wfun : E → ℝ := fun x ↦
    Real.log (V x) + (1 / 2 : ℝ) * (∑ k : Fin n, (TauCeti.dirFDeriv (b k) v x) ^ 2) +
      Real.log (h11 x)
  have hv_cd : ContDiffAt ℝ ∞ v x₀ := hv.contDiffAt (hW.mem_nhds (hU_sub hx₀))
  have hV_pos : 0 < V x₀ := by simp only [V]; linarith [hv_lt x₀ hx₀]
  have hh11_val : h11 x₀ = lam i₀ := by
    have := congrFun (congrFun hdiag i₀) i₀; simpa [h11, TauCeti.hessMat_apply] using this
  have hh11_pos : 0 < h11 x₀ := by rw [hh11_val]; exact hlam_pos i₀
  obtain ⟨hcd_W, hd1W, hd2W⟩ := const_det_W_derivs hv_cd hV_pos b i₀ hlam_pos hdiag
  have hW_max : IsLocalMax Wfun x₀ := by
    filter_upwards [hmax_loc, TauCeti.contDiffAt_eventually_nat 2 hv_cd,
      hv_cd.neg.continuousAt.eventually (Ioi_mem_nhds hV_pos),
      (TauCeti.contDiffAt_dirDeriv_infty
        (TauCeti.contDiffAt_dirDeriv_infty hv_cd)).continuousAt.eventually
        (Ioi_mem_nhds hh11_pos)] with x hmx hvx hVx hhx
    have hnorm : ∑ k : Fin n, (TauCeti.dirFDeriv (b k) v x) ^ 2 = ‖∇ v x‖ ^ 2 :=
      (TauCeti.norm_sq_gradient_eq_sum_dirDeriv_sq b v x).symm
    have hnorm₀ : ∑ k : Fin n, (TauCeti.dirFDeriv (b k) v x₀) ^ 2 = ‖∇ v x₀‖ ^ 2 :=
      (TauCeti.norm_sq_gradient_eq_sum_dirDeriv_sq b v x₀).symm
    have hexp_eq : ∀ y, 0 < V y → 0 < h11 y →
        Real.exp (Real.log (V y) + (1 / 2 : ℝ) * ‖∇ v y‖ ^ 2 + Real.log (h11 y)) =
        V y * Real.exp ((1 / 2 : ℝ) * ‖∇ v y‖ ^ 2) * h11 y := fun y hVy hhy ↦ by
      rw [Real.exp_add, Real.exp_add, Real.exp_log hVy, Real.exp_log hhy]
    rw [← Real.exp_le_exp]; simp only [Wfun, hnorm, hnorm₀]
    rw [hexp_eq x hVx hhx, hexp_eq x₀ hV_pos hh11_pos]
    dsimp only [V, h11]
    rw [TauCeti.dirDeriv_dirDeriv_eq_inner_hessian hvx,
      TauCeti.dirDeriv_dirDeriv_eq_inner_hessian (hv_cd.of_le (by norm_num))]
    exact hmx
  have hd1W_zero : ∀ i : Fin n,
      TauCeti.dirFDeriv (b i) h11 x₀ / lam i₀ =
        TauCeti.dirFDeriv (b i) v x₀ / V x₀ - TauCeti.dirFDeriv (b i) v x₀ * lam i := fun i ↦ by
    have h0 := TauCeti.dirDeriv_eq_zero_of_isLocalMax hW_max
      (hcd_W.differentiableAt (by simp)) (b i)
    have h1 := hd1W i; dsimp only [Wfun, V, h11] at h0 h1 ⊢; rw [neg_div] at h1; linarith
  have hpde_log : (fun y ↦ Real.log (fderiv ℝ (∇ v) y).det) =ᶠ[𝓝 x₀] fun _ ↦ Real.log c := by
    filter_upwards [hU.mem_nhds hx₀] with y hy; rw [hpde y hy]
  have hdet_pos : 0 < (fderiv ℝ (∇ v) x₀).det := by
    rw [← TauCeti.hessMat_det_eq b (hv_cd.of_le (by norm_num)), hdiag, Matrix.det_diagonal]
    exact Finset.prod_pos fun i _ ↦ hlam_pos i
  have hma1 : ∀ k : Fin n,
      ∑ i : Fin n, (lam i)⁻¹ *
        TauCeti.dirFDeriv (b i) (TauCeti.dirFDeriv (b i) (TauCeti.dirFDeriv (b k) v)) x₀ = 0 :=
    fun k ↦ by
      have h1 := TauCeti.mongeAmpere_first_deriv b (hv_cd.of_le (by norm_num)) hdet_pos
        hpde_log (b k)
      have hinv : (TauCeti.hessMat b v x₀)⁻¹ = Matrix.diagonal (fun i ↦ (lam i)⁻¹) := by
        rw [hdiag]; exact Matrix.inv_eq_right_inv (by
          ext i j; simp only [Matrix.mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
          split_ifs with hij <;> [subst hij; simp]; exact mul_inv_cancel₀ (hlam_pos i).ne')
      rw [hinv, TauCeti.dirFDeriv_const] at h1
      rw [h1]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
        ite_true]
      congr 1
      have hcomm1 : (fun y ↦ TauCeti.dirFDeriv (b i) (TauCeti.dirFDeriv (b k) v) y) =ᶠ[𝓝 x₀]
          (fun y ↦ TauCeti.dirFDeriv (b k) (TauCeti.dirFDeriv (b i) v) y) :=
        (TauCeti.contDiffAt_eventually_nat 2 hv_cd).mono fun y hy ↦ TauCeti.dirDeriv_comm hy
      rw [TauCeti.dirDeriv_congr_of_eventuallyEq hcomm1,
        TauCeti.dirDeriv_comm ((TauCeti.contDiffAt_dirDeriv_infty hv_cd).of_le (by norm_num))]
  have hma2 :
      ∑ i : Fin n, (lam i)⁻¹ * TauCeti.dirFDeriv (b i) (TauCeti.dirFDeriv (b i) h11) x₀ =
        ∑ i : Fin n, ∑ j : Fin n, (lam i)⁻¹ * (lam j)⁻¹ *
          (TauCeti.dirFDeriv (b i₀)
            (TauCeti.dirFDeriv (b i) (TauCeti.dirFDeriv (b j) v)) x₀) ^ 2 := by
    have h2 := TauCeti.mongeAmpere_second_deriv_diag b (hv_cd.of_le (by norm_num)) hlam_pos hdiag
      hpde_log (b i₀) (b i₀)
    have hcomm_lhs : ∀ i : Fin n,
        TauCeti.dirFDeriv (b i) (TauCeti.dirFDeriv (b i) h11) x₀ =
        TauCeti.dirFDeriv (b i₀) (TauCeti.dirFDeriv (b i₀)
          (TauCeti.dirFDeriv (b i) (TauCeti.dirFDeriv (b i) v))) x₀ := fun i ↦ by
      have hstep1 : TauCeti.dirFDeriv (b i) h11 =ᶠ[𝓝 x₀] fun y ↦
          TauCeti.dirFDeriv (b i₀) (TauCeti.dirFDeriv (b i) (TauCeti.dirFDeriv (b i₀) v)) y :=
        (TauCeti.contDiffAt_eventually_nat 3 hv_cd).mono fun y hy ↦
          TauCeti.dirDeriv_comm (TauCeti.contDiffAt_dirDeriv (r := 2) (hy.of_le (by norm_num)))
      have hstep2 : (fun y ↦ TauCeti.dirFDeriv (b i) (TauCeti.dirFDeriv (b i₀) v) y) =ᶠ[𝓝 x₀]
          (fun y ↦ TauCeti.dirFDeriv (b i₀) (TauCeti.dirFDeriv (b i) v) y) :=
        (TauCeti.contDiffAt_eventually_nat 2 hv_cd).mono fun y hy ↦ TauCeti.dirDeriv_comm hy
      have hstep3 := hstep1.trans (hstep2.eventually_nhds.mono fun y hy ↦
        TauCeti.dirDeriv_congr_of_eventuallyEq hy)
      rw [TauCeti.dirDeriv_congr_of_eventuallyEq hstep3,
        TauCeti.dirDeriv_comm ((TauCeti.contDiffAt_dirDeriv_infty
          (TauCeti.contDiffAt_dirDeriv_infty hv_cd)).of_le (by norm_num))]
      exact TauCeti.dirDeriv_congr_of_eventuallyEq
        ((TauCeti.contDiffAt_eventually_nat 3 hv_cd).mono fun y hy ↦
          TauCeti.dirDeriv_comm (TauCeti.contDiffAt_dirDeriv (r := 2) (hy.of_le (by norm_num))))
    have hconst2 : TauCeti.dirFDeriv (b i₀) (TauCeti.dirFDeriv (b i₀) (fun _ : E ↦ Real.log c)) x₀ =
        0 := by
      have hev : TauCeti.dirFDeriv (b i₀) (fun _ : E ↦ Real.log c) =ᶠ[𝓝 x₀] fun _ ↦ (0 : ℝ) :=
        Filter.Eventually.of_forall fun y ↦ TauCeti.dirFDeriv_const (b i₀) (Real.log c) y
      rw [TauCeti.dirDeriv_congr_of_eventuallyEq hev, TauCeti.dirFDeriv_const]
    simp_rw [hcomm_lhs]; rw [h2, hconst2, zero_add]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hsumW_nonpos :
      ∑ i : Fin n, (lam i)⁻¹ * TauCeti.dirFDeriv (b i) (TauCeti.dirFDeriv (b i) Wfun) x₀ ≤ 0 :=
    Finset.sum_nonpos fun i _ ↦
      mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr (hlam_pos i)).le
        (TauCeti.dirDeriv_dirDeriv_nonpos_of_isLocalMax hW_max
          (hcd_W.of_le (by norm_num)) (b i))
  have hsum_expand :
      ∑ i : Fin n, (lam i)⁻¹ * TauCeti.dirFDeriv (b i) (TauCeti.dirFDeriv (b i) Wfun) x₀ =
        -(n : ℝ) / V x₀ -
          (1 / (V x₀) ^ 2) * (∑ i : Fin n, (lam i)⁻¹ * (TauCeti.dirFDeriv (b i) v x₀) ^ 2) +
          (∑ i : Fin n, lam i) +
          ((lam i₀)⁻¹ * ∑ i : Fin n, ∑ j : Fin n, (lam i)⁻¹ * (lam j)⁻¹ *
            (TauCeti.dirFDeriv (b i₀)
              (TauCeti.dirFDeriv (b i) (TauCeti.dirFDeriv (b j) v)) x₀) ^ 2 -
          ∑ i : Fin n, (lam i)⁻¹ * (TauCeti.dirFDeriv (b i) h11 x₀ / lam i₀) ^ 2) := by
    have hsplit_i : ∀ i : Fin n,
        (lam i)⁻¹ * TauCeti.dirFDeriv (b i) (TauCeti.dirFDeriv (b i) Wfun) x₀ =
          (-1 / V x₀) +
          (-(1 / (V x₀) ^ 2) * ((lam i)⁻¹ * (TauCeti.dirFDeriv (b i) v x₀) ^ 2)) + lam i +
          (∑ k : Fin n, TauCeti.dirFDeriv (b k) v x₀ *
            ((lam i)⁻¹ *
              TauCeti.dirFDeriv (b i) (TauCeti.dirFDeriv (b i) (TauCeti.dirFDeriv (b k) v)) x₀)) +
          (lam i₀)⁻¹ * ((lam i)⁻¹ * TauCeti.dirFDeriv (b i) (TauCeti.dirFDeriv (b i) h11) x₀) +
          (-((lam i)⁻¹ * (TauCeti.dirFDeriv (b i) h11 x₀ / lam i₀) ^ 2)) := fun i ↦ by
      rw [hd2W i]
      have hli : lam i ≠ 0 := (hlam_pos i).ne'
      have hsumk : (lam i)⁻¹ * (∑ k : Fin n, TauCeti.dirFDeriv (b k) v x₀ *
            TauCeti.dirFDeriv (b i) (TauCeti.dirFDeriv (b i) (TauCeti.dirFDeriv (b k) v)) x₀) =
          ∑ k : Fin n, TauCeti.dirFDeriv (b k) v x₀ *
            ((lam i)⁻¹ *
              TauCeti.dirFDeriv (b i)
                (TauCeti.dirFDeriv (b i) (TauCeti.dirFDeriv (b k) v)) x₀) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
      have hrest : (lam i)⁻¹ * (-lam i / V x₀ -
            (TauCeti.dirFDeriv (b i) v x₀) ^ 2 / (V x₀) ^ 2 + (lam i) ^ 2) =
          -1 / V x₀ + -(1 / (V x₀) ^ 2) * ((lam i)⁻¹ * (TauCeti.dirFDeriv (b i) v x₀) ^ 2) +
            lam i := by field_simp [hli, hV_pos.ne']; ring
      rw [mul_sub, mul_add, mul_add, hrest, hsumk]
      dsimp only [h11]
      ring
    rw [Finset.sum_congr rfl fun i _ ↦ hsplit_i i]
    simp_rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]
    have hc1 : ∑ _i : Fin n, -1 / V x₀ = -(n : ℝ) / V x₀ := by
      simp [Finset.sum_const, nsmul_eq_mul]; ring
    have hc2 : ∑ i : Fin n, ∑ k : Fin n, TauCeti.dirFDeriv (b k) v x₀ *
          ((lam i)⁻¹ *
            TauCeti.dirFDeriv (b i)
              (TauCeti.dirFDeriv (b i) (TauCeti.dirFDeriv (b k) v)) x₀) = 0 := by
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun k _ ↦ by rw [← Finset.mul_sum, hma1 k, mul_zero]
    rw [hc1, hc2, hma2]; ring
  have hcancel := const_det_third_order_cancel hv_cd b i₀ hlam_pos
  have hv1_sum_le : ∑ k : Fin n, (TauCeti.dirFDeriv (b k) v x₀) ^ 2 ≤ M₁ ^ 2 := by
    rw [← TauCeti.norm_sq_gradient_eq_sum_dirDeriv_sq b v x₀]
    have := hbd₁ x₀ hx₀; nlinarith [norm_nonneg (∇ v x₀)]
  have hv1_i0_le : (TauCeti.dirFDeriv (b i₀) v x₀) ^ 2 ≤ M₁ ^ 2 :=
    (Finset.single_le_sum (f := fun k ↦ (TauCeti.dirFDeriv (b k) v x₀) ^ 2)
      (fun k _ ↦ sq_nonneg _) (Finset.mem_univ i₀)).trans hv1_sum_le
  have hoff_diag :
      -(2 * M₁ ^ 2 / V x₀) ≤
        ∑ i ∈ Finset.univ.erase i₀,
          ((lam i)⁻¹ * (TauCeti.dirFDeriv (b i) h11 x₀ / lam i₀) ^ 2 -
            (1 / (V x₀) ^ 2) * ((lam i)⁻¹ * (TauCeti.dirFDeriv (b i) v x₀) ^ 2)) := by
    have hpt : ∀ i ∈ Finset.univ.erase i₀,
        -(2 * (TauCeti.dirFDeriv (b i) v x₀) ^ 2 / V x₀) ≤
          (lam i)⁻¹ * (TauCeti.dirFDeriv (b i) h11 x₀ / lam i₀) ^ 2 -
            (1 / (V x₀) ^ 2) * ((lam i)⁻¹ * (TauCeti.dirFDeriv (b i) v x₀) ^ 2) := fun i _ ↦ by
      rw [hd1W_zero i]
      have hli : 0 < lam i := hlam_pos i
      have hsimp :
          (lam i)⁻¹ * (TauCeti.dirFDeriv (b i) v x₀ / V x₀ -
              TauCeti.dirFDeriv (b i) v x₀ * lam i) ^ 2 -
            (1 / (V x₀) ^ 2) * ((lam i)⁻¹ * (TauCeti.dirFDeriv (b i) v x₀) ^ 2) =
          -(2 * (TauCeti.dirFDeriv (b i) v x₀) ^ 2 / V x₀) +
            (TauCeti.dirFDeriv (b i) v x₀) ^ 2 * lam i := by
        field_simp [hli.ne', hV_pos.ne']; ring
      rw [hsimp]
      have : 0 ≤ (TauCeti.dirFDeriv (b i) v x₀) ^ 2 * lam i := by positivity
      linarith
    have h1 := Finset.sum_le_sum hpt
    have h2 : ∑ i ∈ Finset.univ.erase i₀, -(2 * (TauCeti.dirFDeriv (b i) v x₀) ^ 2 / V x₀) =
        -(2 / V x₀) * ∑ i ∈ Finset.univ.erase i₀, (TauCeti.dirFDeriv (b i) v x₀) ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    have h3 : ∑ i ∈ Finset.univ.erase i₀, (TauCeti.dirFDeriv (b i) v x₀) ^ 2 ≤ M₁ ^ 2 :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
        fun k _ _ ↦ sq_nonneg _).trans hv1_sum_le
    have hm := mul_le_mul_of_nonneg_left h3 (div_nonneg zero_le_two hV_pos.le)
    linarith [show 2 / V x₀ * M₁ ^ 2 = 2 * M₁ ^ 2 / V x₀ by ring]
  have hlam_sum_ge : lam i₀ ≤ ∑ i : Fin n, lam i :=
    Finset.single_le_sum (fun i _ ↦ (hlam_pos i).le) (Finset.mem_univ i₀)
  have hsplit_v := (Finset.add_sum_erase Finset.univ
    (fun i ↦ (lam i)⁻¹ * (TauCeti.dirFDeriv (b i) v x₀) ^ 2) (Finset.mem_univ i₀)).symm
  have hoff_eq :
      ∑ i ∈ Finset.univ.erase i₀,
        ((lam i)⁻¹ * (TauCeti.dirFDeriv (b i) h11 x₀ / lam i₀) ^ 2 -
          (1 / (V x₀) ^ 2) * ((lam i)⁻¹ * (TauCeti.dirFDeriv (b i) v x₀) ^ 2)) =
      (∑ i ∈ Finset.univ.erase i₀, (lam i)⁻¹ * (TauCeti.dirFDeriv (b i) h11 x₀ / lam i₀) ^ 2) -
        (1 / (V x₀) ^ 2) *
          (∑ i ∈ Finset.univ.erase i₀, (lam i)⁻¹ * (TauCeti.dirFDeriv (b i) v x₀) ^ 2) := by
    simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hcore :
      -(n : ℝ) / V x₀ - M₁ ^ 2 / (lam i₀ * (V x₀) ^ 2) + lam i₀ - 2 * M₁ ^ 2 / V x₀ ≤ 0 := by
    have hterm : (1 / (V x₀) ^ 2) * ((lam i₀)⁻¹ * (TauCeti.dirFDeriv (b i₀) v x₀) ^ 2) ≤
        M₁ ^ 2 / (lam i₀ * (V x₀) ^ 2) := by
      have hli0 := hlam_pos i₀
      have h1 := mul_le_mul_of_nonneg_left hv1_i0_le
        (mul_nonneg (div_nonneg zero_le_one (sq_nonneg (V x₀))) (inv_pos.mpr hli0).le)
      have heq : 1 / (V x₀) ^ 2 * (lam i₀)⁻¹ * M₁ ^ 2 = M₁ ^ 2 / (lam i₀ * (V x₀) ^ 2) := by
        field_simp [hli0.ne', hV_pos.ne']
      linarith [show 1 / (V x₀) ^ 2 * ((lam i₀)⁻¹ * (TauCeti.dirFDeriv (b i₀) v x₀) ^ 2) =
        1 / (V x₀) ^ 2 * (lam i₀)⁻¹ * (TauCeti.dirFDeriv (b i₀) v x₀) ^ 2 by ring]
    rw [hsum_expand, hsplit_v, mul_add] at hsumW_nonpos
    rw [hoff_eq] at hoff_diag
    linarith
  have hVlam : V x₀ * lam i₀ ≤ (n : ℝ) + 2 * M₁ ^ 2 + M₁ ^ 2 / (V x₀ * lam i₀) := by
    have hmulV := mul_nonpos_of_nonneg_of_nonpos hV_pos.le hcore
    have hli0 := hlam_pos i₀
    have hsimp : V x₀ * (-(n : ℝ) / V x₀ - M₁ ^ 2 / (lam i₀ * (V x₀) ^ 2) + lam i₀ -
        2 * M₁ ^ 2 / V x₀) =
        -(n : ℝ) - M₁ ^ 2 / (V x₀ * lam i₀) + V x₀ * lam i₀ - 2 * M₁ ^ 2 := by
      field_simp [hV_pos.ne', hli0.ne']
    rw [hsimp] at hmulV; linarith
  change V x₀ * lam i₀ ≤ (n : ℝ) + 3 * M₁ ^ 2
  by_cases hle1 : V x₀ * lam i₀ ≤ 1
  · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hsq : 0 ≤ 3 * M₁ ^ 2 := by positivity
    linarith
  · push Not at hle1
    have hdiv : M₁ ^ 2 / (V x₀ * lam i₀) ≤ M₁ ^ 2 := by
      rw [div_le_iff₀ (by linarith)]; nlinarith [sq_nonneg M₁]
    linarith

/-- **Interior Pogorelov `C²` a priori estimate for constant-right-hand-side Monge–Ampère.**
Let `1 ≤ n`, let `W, U ⊆ ℝⁿ` be open with `U` bounded and `closure U ⊆ W`, and let `v ∈ C^∞(W)`
satisfy `v < 0` on `U`, `v = 0` on `frontier U`, `D² v > 0` on `U`, `det (D² v) = c > 0` on `U`,
and `‖∇ v‖ ≤ M₁` on `U`. Then for every `x ∈ U` and `w ∈ ℝⁿ`,
`(-v x) * ⟪D² v(x) w, w⟫ ≤ exp((1 / 2) * M₁ ^ 2) * (n + 3 * M₁ ^ 2) * ‖w‖ ^ 2`. -/
theorem pogorelov_hessian_bound_of_const_det {n : ℕ} (hn : 1 ≤ n)
    {W U : Set (EuclideanSpace ℝ (Fin n))} (hW : IsOpen W) (hU : IsOpen U)
    (hU_bdd : Bornology.IsBounded U) (hU_cl : closure U ⊆ W)
    {v : EuclideanSpace ℝ (Fin n) → ℝ} {c M₁ : ℝ}
    (hv : ContDiffOn ℝ ∞ v W) (_hc : 0 < c) (_hM₁ : 0 ≤ M₁)
    (hv_lt : ∀ x ∈ U, v x < 0) (hv_fr : ∀ x ∈ frontier U, v x = 0)
    (hpd : ∀ x ∈ U, ∀ w : EuclideanSpace ℝ (Fin n), w ≠ 0 → 0 < ⟪fderiv ℝ (∇ v) x w, w⟫_ℝ)
    (hpde : ∀ x ∈ U, (fderiv ℝ (∇ v) x).det = c)
    (hbd₁ : ∀ x ∈ U, ‖∇ v x‖ ≤ M₁) :
    ∀ x ∈ U, ∀ w : EuclideanSpace ℝ (Fin n),
      (-v x) * ⟪fderiv ℝ (∇ v) x w, w⟫_ℝ ≤
        Real.exp ((1 / 2 : ℝ) * M₁ ^ 2) * ((n : ℝ) + 3 * M₁ ^ 2) * ‖w‖ ^ 2 := by
  intro x hx w
  by_cases hw : w = 0
  · subst hw; simp
  let Φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ := fun p ↦
    (-v p.1) * Real.exp ((1 / 2 : ℝ) * ‖∇ v p.1‖ ^ 2) * ⟪fderiv ℝ (∇ v) p.1 p.2, p.2⟫_ℝ
  have hgrad_cd : ContDiffOn ℝ ∞ (∇ v) W :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.contDiff.comp_contDiffOn
      (hv.fderiv_of_isOpen hW (by simp))
  have hhess_cont : ContinuousOn (fderiv ℝ (∇ v)) (closure U) :=
    (hgrad_cd.continuousOn_fderiv_of_isOpen hW (by simp)).mono hU_cl
  have hΦ_cont : ContinuousOn Φ (closure U ×ˢ sphere (0 : EuclideanSpace ℝ (Fin n)) 1) := by
    refine ContinuousOn.mul (ContinuousOn.mul ?_ ?_) ?_
    · exact ((hv.continuousOn.mono hU_cl).comp continuousOn_fst mapsTo_fst_prod).neg
    · exact Real.continuous_exp.comp_continuousOn (continuousOn_const.mul
        ((((hgrad_cd.continuousOn.mono hU_cl).comp continuousOn_fst mapsTo_fst_prod).norm).pow 2))
    · exact ((hhess_cont.comp continuousOn_fst mapsTo_fst_prod).clm_apply
        continuousOn_snd).inner continuousOn_snd
  have hK_comp : IsCompact (closure U ×ˢ sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    hU_bdd.isCompact_closure.prod (isCompact_sphere 0 1)
  let e_w : EuclideanSpace ℝ (Fin n) := ‖w‖⁻¹ • w
  have he_w : e_w ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
  obtain ⟨⟨x₀, e₀⟩, hp_mem, hmax⟩ := hK_comp.exists_isMaxOn ⟨(x, e_w), subset_closure hx, he_w⟩
    hΦ_cont
  have hΦ_x_pos : 0 < Φ (x, e_w) :=
    mul_pos (mul_pos (by linarith [hv_lt x hx]) (Real.exp_pos _))
      (hpd x hx e_w (fun h0 ↦ by have := mem_sphere_zero_iff_norm.mp he_w; simp [h0] at this))
  have hΦ_max_pos : 0 < Φ (x₀, e₀) := hΦ_x_pos.trans_le (hmax ⟨subset_closure hx, he_w⟩)
  have hx₀ : x₀ ∈ U := by
    by_contra hx_not
    have hfr : x₀ ∈ frontier U := ⟨hp_mem.1, by rwa [hU.interior_eq]⟩
    have h0 : Φ (x₀, e₀) = 0 := by simp [Φ, hv_fr x₀ hfr]
    linarith
  have hv_cd₀ : ContDiffAt ℝ ∞ v x₀ := hv.contDiffAt (hW.mem_nhds (hU_cl (subset_closure hx₀)))
  have hHerm₀ : (TauCeti.coordMatrix (fderiv ℝ (∇ v) x₀)).IsHermitian :=
    (TauCeti.coordMatrix_isHermitian_iff _).mpr
      (isSymmetric_hessian_of_contDiffAt (hv_cd₀.of_le (by norm_num)))
  let b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) := hHerm₀.eigenvectorBasis
  let lam : Fin n → ℝ := hHerm₀.eigenvalues
  have hHb : ∀ i : Fin n, fderiv ℝ (∇ v) x₀ (b i) = lam i • b i := fun i ↦ by
    apply WithLp.ofLp_injective 2; ext j
    simpa [b, lam] using (TauCeti.coordMatrix_mulVec (fderiv ℝ (∇ v) x₀) (b i) j).symm.trans
      (congrFun (hHerm₀.mulVec_eigenvectorBasis i) j)
  have hlam_pos : ∀ i : Fin n, 0 < lam i := fun i ↦ by
    have h1 : ⟪fderiv ℝ (∇ v) x₀ (b i), b i⟫_ℝ = lam i := by
      rw [hHb i, real_inner_smul_left, real_inner_self_eq_norm_sq, b.orthonormal.1 i]; ring
    rw [← h1]
    exact hpd x₀ hx₀ (b i) (fun h0 ↦ by have := b.orthonormal.1 i; simp [h0] at this)
  have hdiag : TauCeti.hessMat b v x₀ = Matrix.diagonal lam := by
    ext i j
    rw [TauCeti.hessMat_apply, TauCeti.dirDeriv_dirDeriv_eq_inner_hessian
        (hv_cd₀.of_le (by norm_num)),
      hHb i, real_inner_smul_left, orthonormal_iff_ite.mp b.orthonormal i j, Matrix.diagonal_apply]
    split_ifs <;> ring
  obtain ⟨i₀, -, hi₀_max⟩ := Finset.exists_max_image Finset.univ lam ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have he_i0 : b i₀ ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    rw [mem_sphere_zero_iff_norm]; exact b.orthonormal.1 i₀
  have hquad_le : ⟪fderiv ℝ (∇ v) x₀ e₀, e₀⟫_ℝ ≤ lam i₀ := by
    have hq : ⟪fderiv ℝ (∇ v) x₀ e₀, e₀⟫_ℝ = ∑ i : Fin n, lam i * ⟪b i, e₀⟫_ℝ ^ 2 := by
      calc ⟪fderiv ℝ (∇ v) x₀ e₀, e₀⟫_ℝ
          = ⟪fderiv ℝ (∇ v) x₀ (∑ i : Fin n, ⟪b i, e₀⟫_ℝ • b i), e₀⟫_ℝ := by rw [b.sum_repr']
        _ = ∑ i : Fin n, lam i * ⟪b i, e₀⟫_ℝ ^ 2 := by
            rw [map_sum, sum_inner]
            exact Finset.sum_congr rfl fun i _ ↦ by
              rw [map_smul, real_inner_smul_left, hHb i, real_inner_smul_left]; ring
    have hne : ∑ i : Fin n, ⟪b i, e₀⟫_ℝ ^ 2 = 1 := by
      simpa [Real.norm_eq_abs, sq_abs, mem_sphere_zero_iff_norm.mp hp_mem.2] using
        b.sum_sq_norm_inner_right e₀
    rw [hq]
    calc ∑ i : Fin n, lam i * ⟪b i, e₀⟫_ℝ ^ 2
        ≤ ∑ i : Fin n, lam i₀ * ⟪b i, e₀⟫_ℝ ^ 2 :=
          Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_right (hi₀_max i (Finset.mem_univ i)) (sq_nonneg _)
      _ = lam i₀ * ∑ i : Fin n, ⟪b i, e₀⟫_ℝ ^ 2 := (Finset.mul_sum ..).symm
      _ = lam i₀ := by rw [hne, mul_one]
  have hinner_i0 : ⟪fderiv ℝ (∇ v) x₀ (b i₀), b i₀⟫_ℝ = lam i₀ := by
    rw [hHb i₀, real_inner_smul_left, real_inner_self_eq_norm_sq, b.orthonormal.1 i₀]; ring
  have hmax_i0 : ∀ p ∈ closure U ×ˢ sphere (0 : EuclideanSpace ℝ (Fin n)) 1, Φ p ≤ Φ (x₀, b i₀) :=
    fun p hp ↦ (hmax hp).trans (by
      simp only [Φ, hinner_i0]
      exact mul_le_mul_of_nonneg_left hquad_le
        (mul_nonneg (by linarith [hv_lt x₀ hx₀]) (Real.exp_pos _).le))
  have hmax_loc : IsLocalMax (fun y ↦ Φ (y, b i₀)) x₀ := by
    filter_upwards [hU.mem_nhds hx₀] with y hy
    exact hmax_i0 (y, b i₀) ⟨subset_closure hy, he_i0⟩
  have hbound₀ := const_det_max_point_bound hn hW hU (subset_closure.trans hU_cl) hv
    hv_lt hpde hbd₁ hx₀ b i₀ hlam_pos hdiag hmax_loc
  have hexp_ge : 1 ≤ Real.exp ((1 / 2 : ℝ) * ‖∇ v x‖ ^ 2) := Real.one_le_exp (by positivity)
  have hexp_le : Real.exp ((1 / 2 : ℝ) * ‖∇ v x₀‖ ^ 2) ≤ Real.exp ((1 / 2 : ℝ) * M₁ ^ 2) := by
    apply Real.exp_le_exp.mpr
    have := hbd₁ x₀ hx₀; nlinarith [norm_nonneg (∇ v x₀)]
  have hunit : (-v x) * ⟪fderiv ℝ (∇ v) x e_w, e_w⟫_ℝ ≤
      Real.exp ((1 / 2 : ℝ) * M₁ ^ 2) * ((n : ℝ) + 3 * M₁ ^ 2) := by
    have hpd_e : 0 ≤ ⟪fderiv ℝ (∇ v) x e_w, e_w⟫_ℝ :=
      (hpd x hx e_w (fun h0 ↦ by have := mem_sphere_zero_iff_norm.mp he_w; simp [h0] at this)).le
    calc (-v x) * ⟪fderiv ℝ (∇ v) x e_w, e_w⟫_ℝ
        ≤ Φ (x, e_w) := by
          have h1 := mul_le_mul_of_nonneg_left hexp_ge (show 0 ≤ -v x by linarith [hv_lt x hx])
          rw [mul_one] at h1; exact mul_le_mul_of_nonneg_right h1 hpd_e
      _ ≤ Φ (x₀, b i₀) := hmax_i0 (x, e_w) ⟨subset_closure hx, he_w⟩
      _ = Real.exp ((1 / 2 : ℝ) * ‖∇ v x₀‖ ^ 2) * ((-v x₀) * lam i₀) := by
          simp only [Φ, hinner_i0]; ring
      _ ≤ Real.exp ((1 / 2 : ℝ) * M₁ ^ 2) * ((-v x₀) * lam i₀) :=
          mul_le_mul_of_nonneg_right hexp_le
            (mul_nonneg (by linarith [hv_lt x₀ hx₀]) (hlam_pos i₀).le)
      _ ≤ Real.exp ((1 / 2 : ℝ) * M₁ ^ 2) * ((n : ℝ) + 3 * M₁ ^ 2) :=
          mul_le_mul_of_nonneg_left hbound₀ (Real.exp_pos _).le
  have hsc : ⟪fderiv ℝ (∇ v) x e_w, e_w⟫_ℝ = ‖w‖⁻¹ ^ 2 * ⟪fderiv ℝ (∇ v) x w, w⟫_ℝ := by
    dsimp only [e_w]; rw [map_smul, real_inner_smul_left, real_inner_smul_right]; ring
  rw [hsc] at hunit
  have hfinal := mul_le_mul_of_nonneg_right hunit (sq_nonneg ‖w‖)
  have hlhs : (-v x) * (‖w‖⁻¹ ^ 2 * ⟪fderiv ℝ (∇ v) x w, w⟫_ℝ) * ‖w‖ ^ 2 =
      (-v x) * ⟪fderiv ℝ (∇ v) x w, w⟫_ℝ := by field_simp [norm_ne_zero_iff.mpr hw]
  linarith

end PogorelovConstDet

section ConvexGradientHelpers

private lemma inner_gradient_le_sub_of_convexOn {n : ℕ}
    {s : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ConvexOn ℝ s f) {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ s) (hy : y ∈ s)
    (hdiff : DifferentiableAt ℝ f x) :
    ⟪∇ f x, y - x⟫_ℝ ≤ f y - f x := by
  let g : ℝ → ℝ := fun t ↦ f (x + t • (y - x))
  have hgd : HasDerivAt g ⟪∇ f x, y - x⟫_ℝ 0 := by
    have hlin : HasDerivAt (fun t : ℝ ↦ x + t • (y - x)) (y - x) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (y - x)).const_add x
    have hf' : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • (y - x)) := by
      simpa using hdiff.hasFDerivAt
    have hval : (fderiv ℝ f x) (y - x) = ⟪∇ f x, y - x⟫_ℝ :=
      TauCeti.dirDeriv_eq_inner_gradient (y - x) f x
    rw [← hval]
    exact hf'.comp_hasDerivAt 0 hlin
  have hsec : ∀ t ∈ Ioo (0 : ℝ) 1, (g t - g 0) / t ≤ f y - f x := fun t ht ↦ by
    have hpt : x + t • (y - x) = (1 - t) • x + t • y := by module
    have hconv := hf.2 hx hy (show 0 ≤ 1 - t by linarith [ht.2]) ht.1.le (by ring)
    simp only [g, zero_smul, add_zero, hpt, smul_eq_mul] at hconv ⊢
    rw [div_le_iff₀ ht.1]; linarith
  have hlim : Tendsto (fun t : ℝ ↦ (g t - g 0) / t) (𝓝[>] 0) (𝓝 ⟪∇ f x, y - x⟫_ℝ) := by
    have h1 := (hasDerivAt_iff_tendsto_slope_zero.mp hgd).mono_left
      (nhdsWithin_mono (0 : ℝ) (s := Ioi (0 : ℝ)) fun t ht ↦ ne_of_gt ht)
    simpa [smul_eq_mul, div_eq_inv_mul] using h1
  exact le_of_tendsto hlim (Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) hsec)

private lemma gradient_norm_le_of_convexOn_ball {n : ℕ}
    {w : EuclideanSpace ℝ (Fin n) → ℝ} {M r₁ r₂ : ℝ}
    (hr : 0 < r₂ - r₁) (hw_conv : ConvexOn ℝ (Metric.ball 0 r₂) w)
    (hw_diff : ∀ z ∈ Metric.ball 0 r₂, DifferentiableAt ℝ w z)
    (hw_bd : ∀ z ∈ Metric.ball 0 r₂, |w z| ≤ M)
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ Metric.ball 0 r₁) :
    ‖∇ w z‖ ≤ (2 * M) / (r₂ - r₁) := by
  have hz_ball : z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r₂ :=
    Metric.ball_subset_ball (by linarith) hz
  have hM : 0 ≤ M := (abs_nonneg (w z)).trans (hw_bd z hz_ball)
  by_cases h0 : ∇ w z = 0
  · rw [h0, norm_zero]; positivity
  have hz_lt : ‖z‖ < r₁ := by simpa [Metric.mem_ball, dist_eq_norm] using hz
  set e : EuclideanSpace ℝ (Fin n) := ‖∇ w z‖⁻¹ • ∇ w z
  have he_norm : ‖e‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h0)]
  have hstep : ∀ δ : ℝ, 0 < δ → δ < r₂ - r₁ → ‖∇ w z‖ ≤ 2 * M / δ := fun δ hδ hδlt ↦ by
    have hy : z + δ • e ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r₂ := by
      rw [Metric.mem_ball, dist_zero_right]
      calc ‖z + δ • e‖ ≤ ‖z‖ + ‖δ • e‖ := norm_add_le _ _
        _ = ‖z‖ + δ := by rw [norm_smul, Real.norm_of_nonneg hδ.le, he_norm, mul_one]
        _ < r₂ := by linarith
    have hineq := inner_gradient_le_sub_of_convexOn hw_conv hz_ball hy (hw_diff z hz_ball)
    have hinner : ⟪∇ w z, z + δ • e - z⟫_ℝ = δ * ‖∇ w z‖ := by
      rw [add_sub_cancel_left, real_inner_smul_right]; dsimp only [e]
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [norm_ne_zero_iff.mpr h0]
    have hdiff_le : w (z + δ • e) - w z ≤ 2 * M := by
      linarith [(abs_le.mp (hw_bd (z + δ • e) hy)).2, (abs_le.mp (hw_bd z hz_ball)).1]
    rw [hinner] at hineq; rw [le_div_iff₀ hδ]; linarith
  by_contra hgt; push Not at hgt
  have hnorm_pos : 0 < ‖∇ w z‖ := norm_pos_iff.mpr h0
  have hlt : 2 * M < ‖∇ w z‖ * (r₂ - r₁) := (div_lt_iff₀ hr).mp hgt
  have hq_lt : 2 * M / ‖∇ w z‖ < r₂ - r₁ := (div_lt_iff₀ hnorm_pos).mpr (by linarith)
  set δ := (2 * M / ‖∇ w z‖ + (r₂ - r₁)) / 2
  have hδ_pos : 0 < δ := by positivity
  have hle := hstep δ hδ_pos (by dsimp only [δ]; linarith)
  have hmul := (le_div_iff₀ hδ_pos).mp hle
  have hmul' := (div_lt_iff₀ hnorm_pos).mp (show 2 * M / ‖∇ w z‖ < δ by dsimp only [δ]; linarith)
  nlinarith

end ConvexGradientHelpers

section BallC2C3Bounds

/-- **Uniform interior `C³` a priori bound on balls for constant-RHS Monge–Ampère.**
For `1 ≤ n` and positive constants `c₀, L, c_lo`, there exist uniform constants
`ρ₀ ∈ (0, 1/4]`, `δ₀ > 0`, and `C₃ ≥ 0` such that every smooth convex solution `w` of
`det (D² w) = c` (`c_lo ≤ c`) on `ball 0 1` within `δ₀` of a quadratic barrier `u₀`
satisfies `‖iteratedFDeriv ℝ 3 w z‖ ≤ C₃` on `ball 0 ρ₀`. -/
theorem exists_const_det_ball_c2_c3_bounds {n : ℕ} (hn : 1 ≤ n)
    {c₀ L c_lo : ℝ} (hc₀ : 0 < c₀) (hL : 0 < L) (hclo : 0 < c_lo) :
    ∃ (ρ₀ δ₀ C₃ : ℝ), 0 < ρ₀ ∧ ρ₀ ≤ 1 / 4 ∧ 0 < δ₀ ∧ 0 ≤ C₃ ∧
      ∀ {w u₀ : EuclideanSpace ℝ (Fin n) → ℝ} {c : ℝ},
        c_lo ≤ c →
        ContDiffOn ℝ ∞ w (Metric.ball 0 1) →
        ConvexOn ℝ (Metric.ball 0 1) w →
        (∀ z ∈ Metric.ball 0 1, ∀ v : EuclideanSpace ℝ (Fin n), v ≠ 0 →
          0 < ⟪fderiv ℝ (∇ w) z v, v⟫_ℝ) →
        (∀ z ∈ Metric.ball 0 1, (fderiv ℝ (∇ w) z).det = c) →
        (∀ z ∈ Metric.ball 0 1, c₀ * ‖z‖ ^ 2 ≤ u₀ z ∧ u₀ z ≤ (L / 2) * ‖z‖ ^ 2) →
        (∀ z ∈ Metric.ball 0 1, |w z - u₀ z| ≤ δ₀) →
        ∀ z ∈ Metric.ball 0 ρ₀, ‖iteratedFDeriv ℝ 3 w z‖ ≤ C₃ := by
  let δ₀ : ℝ := c₀ / 8
  let ρ₁ : ℝ := min (1 / 2 : ℝ) (Real.sqrt (c₀ / (4 * L)))
  let ρ₀ : ℝ := ρ₁ / 2
  let M₀ : ℝ := L / 2 + c₀ / 8
  let M₁ : ℝ := (2 * M₀) / (1 - (7 / 8 : ℝ))
  let Λ₂ : ℝ := (4 / c₀) * Real.exp ((1 / 2 : ℝ) * M₁ ^ 2) * ((n : ℝ) + 3 * M₁ ^ 2)
  let lam₂ : ℝ := c_lo / Λ₂ ^ (n - 1)
  let Lam : ℝ := max Λ₂ lam₂
  let C_cal : ℝ := TauCeti.calabiConst n lam₂ (ρ₁ ^ 2) (2 * ρ₁) 2 0 0 0
  let C₃ : ℝ := Lam * Real.sqrt Lam * Real.sqrt ((16 / (9 * ρ₁ ^ 4)) * C_cal)
  have hρ₁_pos : 0 < ρ₁ := lt_min (by norm_num) (Real.sqrt_pos.mpr (by positivity))
  have hρ₁_le : ρ₁ ≤ 1 / 2 := min_le_left _ _
  have hΛ₂_pos : 0 < Λ₂ := by
    have hn1 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    dsimp only [Λ₂]; positivity
  have hlam₂_pos : 0 < lam₂ := by dsimp only [lam₂]; positivity
  have hLam_ge : lam₂ ≤ Lam := le_max_right _ _
  refine ⟨ρ₀, δ₀, C₃, by dsimp only [ρ₀]; linarith, by dsimp only [ρ₀]; linarith,
    by dsimp only [δ₀]; positivity, by dsimp only [C₃]; positivity, ?_⟩
  intro w u₀ c hc_lo hw_cd hw_conv hpd hpde hu₀ hw_close z hz
  have hc_pos : 0 < c := hclo.trans_le hc_lo
  let S : Set (EuclideanSpace ℝ (Fin n)) := {y ∈ Metric.ball 0 1 | w y < c₀ / 2}
  have hS_open : IsOpen S := hw_cd.continuousOn.isOpen_inter_preimage isOpen_ball isOpen_Iio
  have hS_sub_78 : S ⊆ Metric.ball 0 (7 / 8 : ℝ) := by
    intro y hy; rw [Metric.mem_ball, dist_zero_right]; by_contra hge; push Not at hge
    have hu_ge : c₀ * (7 / 8 : ℝ) ^ 2 ≤ u₀ y := by
      have h1 := (hu₀ y hy.1).1; have hsq : (7 / 8 : ℝ) ^ 2 ≤ ‖y‖ ^ 2 := by nlinarith
      nlinarith
    have hw_ge : u₀ y - δ₀ ≤ w y := by linarith [(abs_le.mp (hw_close y hy.1)).1]
    dsimp only [δ₀] at hw_ge; nlinarith [hy.2]
  have hS_cl : closure S ⊆ Metric.ball 0 1 :=
    (closure_mono hS_sub_78).trans (closure_ball_subset_closedBall.trans
      (Metric.closedBall_subset_ball (by norm_num)))
  have hS_fr : ∀ y ∈ frontier S, w y = c₀ / 2 := by
    intro y hy
    have hy_ball : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 := hS_cl hy.1
    have hle : w y ≤ c₀ / 2 := by
      obtain ⟨seq, hseq_mem, hseq_lim⟩ := mem_closure_iff_seq_limit.mp hy.1
      have hcont : ContinuousAt w y :=
        hw_cd.continuousOn.continuousAt (isOpen_ball.mem_nhds hy_ball)
      exact le_of_tendsto (hcont.tendsto.comp hseq_lim)
        (Filter.Eventually.of_forall fun k ↦ (hseq_mem k).2.le)
    have hge : c₀ / 2 ≤ w y := by
      by_contra hlt; push Not at hlt
      exact hy.2 (hS_open.interior_eq.symm ▸ ⟨hy_ball, hlt⟩)
    linarith
  have hρ₁_sq : ρ₁ ^ 2 ≤ c₀ / (4 * L) := by
    have h1 := mul_self_le_mul_self hρ₁_pos.le (min_le_right (1 / 2 : ℝ) _)
    rwa [← sq, Real.mul_self_sqrt (by positivity)] at h1
  have hball_ρ₁_le : ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ₁,
      y ∈ Metric.ball 0 1 ∧ w y ≤ c₀ / 4 := by
    intro y hy
    have hy_norm : ‖y‖ ≤ ρ₁ := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
    have hy_ball : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 := by
      rw [Metric.mem_ball, dist_zero_right]; linarith
    have hu_le : u₀ y ≤ c₀ / 8 := by
      have h1 := (hu₀ y hy_ball).2
      have hsq : ‖y‖ ^ 2 ≤ ρ₁ ^ 2 := by nlinarith [norm_nonneg y]
      have h2 : (L / 2) * ρ₁ ^ 2 ≤ c₀ / 8 := by
        have hm := mul_le_mul_of_nonneg_left hρ₁_sq (by positivity : (0 : ℝ) ≤ L / 2)
        have heq : (L / 2) * (c₀ / (4 * L)) = c₀ / 8 := by field_simp [hL.ne']; ring
        linarith
      nlinarith
    have h1 := (abs_le.mp (hw_close y hy_ball)).2; dsimp only [δ₀] at h1
    exact ⟨hy_ball, by linarith⟩
  have hw_abs : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, |w y| ≤ M₀ := by
    intro y hy
    have hy_lt : ‖y‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hy
    have hsq_le : ‖y‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg y]
    have hu_lo : 0 ≤ u₀ y := by nlinarith [(hu₀ y hy).1, sq_nonneg ‖y‖]
    have hu_hi : u₀ y ≤ L / 2 := by nlinarith [(hu₀ y hy).2]
    have hcl := abs_le.mp (hw_close y hy)
    rw [abs_le]; dsimp only [M₀, δ₀] at hcl ⊢; constructor <;> linarith
  have hw_grad_bd : ∀ y ∈ S, ‖∇ w y‖ ≤ M₁ := fun y hy ↦
    gradient_norm_le_of_convexOn_ball (r₁ := 7 / 8) (r₂ := 1) (by norm_num) hw_conv
      (fun x hx ↦ (hw_cd.contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt (by simp))
      hw_abs (hS_sub_78 hy)
  let v : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ w y - c₀ / 2
  have hgrad_v : ∇ v = ∇ w := by
    ext y
    have hfv : fderiv ℝ v y = fderiv ℝ w y := by
      change fderiv ℝ (fun x ↦ w x + -(c₀ / 2)) y = fderiv ℝ w y; exact fderiv_add_const _
    simp [gradient, hfv]
  have hpog := pogorelov_hessian_bound_of_const_det hn isOpen_ball hS_open
    (Metric.isBounded_ball.subset hS_sub_78) hS_cl (v := v) (c := c) (M₁ := M₁)
    (hw_cd.sub contDiffOn_const) hc_pos (by dsimp only [M₁, M₀]; positivity)
    (fun y hy ↦ by simp only [v]; linarith [hy.2])
    (fun y hy ↦ by simp only [v]; linarith [hS_fr y hy])
    (fun y hy ξ hξ ↦ by rw [hgrad_v]; exact hpd y hy.1 ξ hξ)
    (fun y hy ↦ by rw [hgrad_v]; exact hpde y hy.1)
    (fun y hy ↦ by rw [hgrad_v]; exact hw_grad_bd y hy)
  have hHess_bounds : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ρ₁,
      ∀ ξ : EuclideanSpace ℝ (Fin n),
        lam₂ * ‖ξ‖ ^ 2 ≤ ⟪fderiv ℝ (∇ w) y ξ, ξ⟫_ℝ ∧
        ⟪fderiv ℝ (∇ w) y ξ, ξ⟫_ℝ ≤ Lam * ‖ξ‖ ^ 2 := by
    intro y hy ξ
    have hy_prop := hball_ρ₁_le y (Metric.ball_subset_closedBall hy)
    have hyS : y ∈ S := ⟨hy_prop.1, by linarith [hy_prop.2]⟩
    have hup_Λ₂ : ∀ ζ : EuclideanSpace ℝ (Fin n), ⟪fderiv ℝ (∇ w) y ζ, ζ⟫_ℝ ≤ Λ₂ * ‖ζ‖ ^ 2 := by
      intro ζ
      have hp := hpog y hyS ζ; rw [hgrad_v] at hp
      have hgap : c₀ / 4 ≤ -v y := by simp only [v]; linarith [hy_prop.2]
      have hpos : 0 ≤ ⟪fderiv ℝ (∇ w) y ζ, ζ⟫_ℝ := by
        by_cases hζ : ζ = 0
        · subst hζ; simp
        · exact (hpd y hyS.1 ζ hζ).le
      have h2 := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hgap hpos).trans hp)
        (show (0 : ℝ) ≤ 4 / c₀ by positivity)
      have hlhs : (4 / c₀) * ((c₀ / 4) * ⟪fderiv ℝ (∇ w) y ζ, ζ⟫_ℝ) =
          ⟪fderiv ℝ (∇ w) y ζ, ζ⟫_ℝ := by field_simp [hc₀.ne']
      rw [hlhs] at h2; dsimp only [Λ₂]; linarith
    have hlow : lam₂ * ‖ξ‖ ^ 2 ≤ ⟪fderiv ℝ (∇ w) y ξ, ξ⟫_ℝ :=
      TauCeti.hessian_lower_bound_of_upper_and_det hn
        (isSymmetric_hessian_of_contDiffAt
          ((hw_cd.contDiffAt (isOpen_ball.mem_nhds hyS.1)).of_le (by norm_num)))
        (fun ζ hζ ↦ hpd y hyS.1 ζ hζ) hΛ₂_pos hup_Λ₂ hclo (by rw [hpde y hyS.1]; exact hc_lo) ξ
    exact ⟨hlow, (hup_Λ₂ ξ).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))⟩
  have hcal := TauCeti.calabi_ball_bound_of_mongeAmpere hn isOpen_ball hρ₁_pos
    (Metric.closedBall_subset_ball (by linarith : ρ₁ < 1))
    (u := w) (f := fun _ ↦ Real.log c)
    (hw_cd.of_le (by norm_num)) contDiffOn_const hpd
    (fun y hy ↦ by rw [hpde y (Metric.ball_subset_ball (by linarith) hy)])
    (lam := lam₂) (Lam := Lam) (M_f2 := 0) (M_f3 := 0)
    hlam₂_pos hLam_ge le_rfl le_rfl hHess_bounds
    (fun y _ ↦ by rw [iteratedFDeriv_const_of_ne (by norm_num)]; simp)
    (fun y _ ↦ by rw [iteratedFDeriv_const_of_ne (by norm_num)]; simp)
    z hz
  simpa only [C₃, C_cal, mul_zero] using hcal.2

end BallC2C3Bounds

section QuadraticLowerBound

private lemma sub_linear_le_quadratic_of_lip_grad {n : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ}
    (hu_cd : ContDiff ℝ 1 u) (hu_lip : ∀ y z, ‖∇ u y - ∇ u z‖ ≤ L * ‖y - z‖)
    (x y : EuclideanSpace ℝ (Fin n)) :
    u y - u x - ⟪∇ u x, y - x⟫_ℝ ≤ (L / 2) * ‖y - x‖ ^ 2 := by
  let g : ℝ → ℝ := fun t ↦
    (L / 2) * t ^ 2 * ‖y - x‖ ^ 2 - (u (x + t • (y - x)) - u x - ⟪∇ u x, t • (y - x)⟫_ℝ)
  have hgd : ∀ t : ℝ, HasDerivAt g
      (L * t * ‖y - x‖ ^ 2 - ⟪∇ u (x + t • (y - x)) - ∇ u x, y - x⟫_ℝ) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ (L / 2) * s ^ 2 * ‖y - x‖ ^ 2)
        (L * t * ‖y - x‖ ^ 2) t := by
      have hp := ((hasDerivAt_pow 2 t).const_mul (L / 2)).mul_const (‖y - x‖ ^ 2)
      convert hp using 1; ring
    have hlin : HasDerivAt (fun s : ℝ ↦ x + s • (y - x)) (y - x) t := by
      simpa using ((hasDerivAt_id t).smul_const (y - x)).const_add x
    have hu' : HasDerivAt (fun s : ℝ ↦ u (x + s • (y - x)))
        ⟪∇ u (x + t • (y - x)), y - x⟫_ℝ t := by
      have hf := (hu_cd.differentiable one_ne_zero (x + t • (y - x))).hasFDerivAt
      have hval : (fderiv ℝ u (x + t • (y - x))) (y - x) = ⟪∇ u (x + t • (y - x)), y - x⟫_ℝ :=
        TauCeti.dirDeriv_eq_inner_gradient (y - x) u (x + t • (y - x))
      rw [← hval]
      exact hf.comp_hasDerivAt t hlin
    have haff : HasDerivAt (fun s : ℝ ↦ u x + ⟪∇ u x, s • (y - x)⟫_ℝ) ⟪∇ u x, y - x⟫_ℝ t := by
      have hi : (fun s : ℝ ↦ u x + ⟪∇ u x, s • (y - x)⟫_ℝ) =
          fun s : ℝ ↦ u x + s * ⟪∇ u x, y - x⟫_ℝ := by ext s; rw [real_inner_smul_right]
      rw [hi]; simpa using ((hasDerivAt_id t).mul_const ⟪∇ u x, y - x⟫_ℝ).const_add (u x)
    have hsub : (fun s : ℝ ↦ u (x + s • (y - x)) - u x - ⟪∇ u x, s • (y - x)⟫_ℝ) =
        fun s : ℝ ↦ u (x + s • (y - x)) - (u x + ⟪∇ u x, s • (y - x)⟫_ℝ) := by ext s; ring
    have h2 : HasDerivAt (fun s : ℝ ↦ u (x + s • (y - x)) - u x - ⟪∇ u x, s • (y - x)⟫_ℝ)
        ⟪∇ u (x + t • (y - x)) - ∇ u x, y - x⟫_ℝ t := by
      rw [hsub, inner_sub_left]; exact hu'.sub haff
    exact h1.sub h2
  have hmono : MonotoneOn g (Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun t _ ↦ (hgd t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hgd t).differentiableAt.differentiableWithinAt) ?_
    intro t ht; rw [interior_Icc] at ht; rw [(hgd t).deriv]
    have hcs : ⟪∇ u (x + t • (y - x)) - ∇ u x, y - x⟫_ℝ ≤
        ‖∇ u (x + t • (y - x)) - ∇ u x‖ * ‖y - x‖ :=
      (le_abs_self _).trans (abs_real_inner_le_norm _ _)
    have hlip := hu_lip (x + t • (y - x)) x
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1.le] at hlip
    have hm := mul_le_mul_of_nonneg_right hlip (norm_nonneg (y - x))
    linarith [show L * (t * ‖y - x‖) * ‖y - x‖ = L * t * ‖y - x‖ ^ 2 by ring]
  have h01 := hmono (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  simp only [g, zero_pow two_ne_zero, mul_zero, zero_mul, zero_smul, add_zero, sub_self,
    inner_zero_right, one_pow, mul_one, one_smul, add_sub_cancel] at h01
  linarith

private lemma volume_orthonormal_box_Ioo {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) (a c : Fin n → ℝ) :
    volume {y : EuclideanSpace ℝ (Fin n) | ∀ j : Fin n, ⟪y - x, b j⟫_ℝ ∈ Ioo (a j) (c j)} =
      ∏ j : Fin n, ENNReal.ofReal (c j - a j) := by
  let T : EuclideanSpace ℝ (Fin n) → (Fin n → ℝ) := fun y ↦ WithLp.ofLp (b.repr (y - x))
  have hT_mp : MeasurePreserving T volume volume :=
    (PiLp.volume_preserving_ofLp (ι := Fin n)).comp
      (b.measurePreserving_repr.comp (measurePreserving_sub_right volume x))
  have hset : {y : EuclideanSpace ℝ (Fin n) | ∀ j : Fin n, ⟪y - x, b j⟫_ℝ ∈ Ioo (a j) (c j)} =
      T ⁻¹' (Set.univ.pi fun j ↦ Ioo (a j) (c j)) := by
    ext y; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_univ_pi, T]
    refine forall_congr' fun j ↦ ?_
    have hcoord : (WithLp.ofLp (b.repr (y - x))) j = ⟪y - x, b j⟫_ℝ := by
      rw [b.repr_apply_apply, real_inner_comm]
    rw [hcoord]
  rw [hset,
    hT_mp.measure_preimage (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo).nullMeasurableSet,
    Real.volume_pi_Ioo]

private lemma volume_orthonormal_box_Icc {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (r : Fin n → ℝ) :
    volume {p : EuclideanSpace ℝ (Fin n) | ∀ j : Fin n, ⟪p, b j⟫_ℝ ∈ Icc (-r j) (r j)} =
      ∏ j : Fin n, ENNReal.ofReal (2 * r j) := by
  let T : EuclideanSpace ℝ (Fin n) → (Fin n → ℝ) := fun p ↦ WithLp.ofLp (b.repr p)
  have hT_mp : MeasurePreserving T volume volume :=
    (PiLp.volume_preserving_ofLp (ι := Fin n)).comp b.measurePreserving_repr
  have hset : {p : EuclideanSpace ℝ (Fin n) | ∀ j : Fin n, ⟪p, b j⟫_ℝ ∈ Icc (-r j) (r j)} =
      T ⁻¹' (Set.univ.pi fun j ↦ Icc (-r j) (r j)) := by
    ext p; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_univ_pi, T]
    refine forall_congr' fun j ↦ ?_
    have hcoord : (WithLp.ofLp (b.repr p)) j = ⟪p, b j⟫_ℝ := by
      rw [b.repr_apply_apply, real_inner_comm]
    rw [hcoord]
  rw [hset,
    hT_mp.measure_preimage (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet]
  change (Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ))
    (Set.univ.pi fun j ↦ Icc (-r j) (r j)) = _
  rw [Measure.pi_pi]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [Real.volume_Icc]; congr 1; ring

private lemma cylinder_bound_of_convex {n : ℕ}
    {u_t : EuclideanSpace ℝ (Fin n) → ℝ} {x z : EuclideanSpace ℝ (Fin n)} {L r h' ρ : ℝ}
    (hL : 0 < L) (hr_pos : 0 < r) (hρ_pos : 0 < ρ) (hρ_lt : ρ < r / 2)
    (hρ_sq : ρ ^ 2 = h' / (2 * L))
    (hu_t_conv : ConvexOn ℝ Set.univ u_t) (hu_t_x : u_t x = 0)
    (hu_t_nonneg : ∀ y, 0 ≤ u_t y) (hu_t_quad : ∀ y, u_t y ≤ (L / 2) * ‖y - x‖ ^ 2)
    (hz_le : u_t z ≤ h') (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (i₀ : Fin n)
    (hz_eq : z = x + r • b i₀) {y : EuclideanSpace ℝ (Fin n)}
    (ht0 : ⟪y - x, b i₀⟫_ℝ ∈ Icc 0 (r / 2))
    (hw_sq : ∑ j ∈ Finset.univ.erase i₀, ⟪y - x, b j⟫_ℝ ^ 2 ≤ ρ ^ 2) :
    y ∈ Metric.ball x r ∧ u_t y ≤ h' := by
  set t₀ : ℝ := ⟪y - x, b i₀⟫_ℝ
  set w : EuclideanSpace ℝ (Fin n) := ∑ j ∈ Finset.univ.erase i₀, ⟪y - x, b j⟫_ℝ • b j
  have he1_norm : ‖b i₀‖ = 1 := b.orthonormal.1 i₀
  have hy_decomp : y - x = t₀ • b i₀ + w := by
    have hrepr := (b.sum_repr' (y - x)).symm
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] at hrepr
    have heq_inner : ∀ j : Fin n, ⟪b j, y - x⟫_ℝ = ⟪y - x, b j⟫_ℝ := fun j ↦ real_inner_comm _ _
    simp_rw [heq_inner] at hrepr
    exact hrepr
  have hw_norm_sq : ‖w‖ ^ 2 = ∑ j ∈ Finset.univ.erase i₀, ⟪y - x, b j⟫_ℝ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]; dsimp only [w]; rw [sum_inner]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [inner_sum]
    have hterm : ∀ k ∈ Finset.univ.erase i₀,
        ⟪⟪y - x, b j⟫_ℝ • b j, ⟪y - x, b k⟫_ℝ • b k⟫_ℝ =
        if j = k then ⟪y - x, b j⟫_ℝ ^ 2 else 0 := fun k _ ↦ by
      rw [real_inner_smul_left, real_inner_smul_right, orthonormal_iff_ite.mp b.orthonormal j k]
      split_ifs with hjk <;> [subst hjk; skip] <;> ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq, ite_eq_left_iff.mpr fun h ↦ (h hj).elim]
  have hinner_ew : ⟪b i₀, w⟫_ℝ = 0 := by
    dsimp only [w]; rw [inner_sum]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [real_inner_smul_right, orthonormal_iff_ite.mp b.orthonormal i₀ j,
      ite_eq_right_iff.mpr fun h ↦ ((Finset.ne_of_mem_erase hj).symm h).elim, mul_zero]
  have hnorm_yx_sq : ‖y - x‖ ^ 2 = t₀ ^ 2 + ‖w‖ ^ 2 := by
    rw [hy_decomp, ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, he1_norm,
      real_inner_smul_left, hinner_ew, real_inner_comm (t₀ • b i₀) w, real_inner_smul_left,
      hinner_ew, real_inner_self_eq_norm_sq]
    ring
  have hy_ball : y ∈ Metric.ball x r := by
    rw [Metric.mem_ball, dist_eq_norm]
    have ht0_sq : t₀ ^ 2 ≤ (r / 2) ^ 2 := by nlinarith [ht0.1, ht0.2]
    have hρ_sq_lt : ρ ^ 2 < (r / 2) ^ 2 := by nlinarith
    have hsq : ‖y - x‖ ^ 2 < r ^ 2 := by
      rw [hnorm_yx_sq, hw_norm_sq]; nlinarith [sq_pos_of_pos hr_pos]
    nlinarith [norm_nonneg (y - x)]
  have hy_ut : u_t y ≤ h' := by
    have hmid : y = (1 / 2 : ℝ) • (x + (2 * t₀) • b i₀) + (1 / 2 : ℝ) • (x + (2 : ℝ) • w) := by
      have h1 : y = x + (t₀ • b i₀ + w) := by rw [← hy_decomp]; abel
      rw [h1]; module
    have hconv1 := hu_t_conv.2 (Set.mem_univ (x + (2 * t₀) • b i₀))
      (Set.mem_univ (x + (2 : ℝ) • w)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    rw [← hmid] at hconv1
    have hseg : u_t (x + (2 * t₀) • b i₀) ≤ h' := by
      set s : ℝ := (2 * t₀) / r
      have hs0 : 0 ≤ s := div_nonneg (by linarith [ht0.1]) hr_pos.le
      have hs1 : s ≤ 1 := (div_le_one hr_pos).mpr (by linarith [ht0.2])
      have hpt : x + (2 * t₀) • b i₀ = (1 - s) • x + s • z := by
        rw [hz_eq]
        have hsr : s * r = 2 * t₀ := div_mul_cancel₀ _ hr_pos.ne'
        calc x + (2 * t₀) • b i₀ = x + (s * r) • b i₀ := by rw [hsr]
          _ = (1 - s) • x + s • (x + r • b i₀) := by module
      have hconv2 := hu_t_conv.2 (Set.mem_univ x) (Set.mem_univ z)
        (by linarith : 0 ≤ 1 - s) hs0 (by ring)
      rw [← hpt, hu_t_x] at hconv2
      simp only [smul_eq_mul, mul_zero, zero_add] at hconv2
      have hsh : s * u_t z ≤ u_t z := by nlinarith [hu_t_nonneg z]
      linarith
    have hperp : u_t (x + (2 : ℝ) • w) ≤ h' := by
      have hq := hu_t_quad (x + (2 : ℝ) • w)
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hq
      have h2L : (L / 2) * (2 * ‖w‖) ^ 2 = 2 * L * ‖w‖ ^ 2 := by ring
      rw [h2L, hw_norm_sq] at hq
      have h2Lρ : 2 * L * ρ ^ 2 = h' := by rw [hρ_sq]; field_simp [hL.ne']
      nlinarith
    simp only [smul_eq_mul] at hconv1
    linarith
  exact ⟨hy_ball, hy_ut⟩

private lemma subgradient_box_inclusion {n : ℕ} (hn : 1 ≤ n)
    {u_t : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)} {r h' ρ : ℝ}
    (hr_pos : 0 < r) (hρ_pos : 0 < ρ) (hu_t_nonneg : ∀ y, 0 ≤ u_t y)
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (i₀ : Fin n)
    (hQ : ∀ y : EuclideanSpace ℝ (Fin n),
      ⟪y - x, b i₀⟫_ℝ ∈ Icc 0 (r / 2) →
      (∑ j ∈ Finset.univ.erase i₀, ⟪y - x, b j⟫_ℝ ^ 2) ≤ ρ ^ 2 → u_t y ≤ h') :
    let a_lo : Fin n → ℝ := fun j ↦ if j = i₀ then r / 8 else -ρ / (2 * Real.sqrt (n : ℝ))
    let a_hi : Fin n → ℝ := fun j ↦ if j = i₀ then 3 * r / 8 else ρ / (2 * Real.sqrt (n : ℝ))
    let C_in : Set (EuclideanSpace ℝ (Fin n)) :=
      {y | ∀ j : Fin n, ⟪y - x, b j⟫_ℝ ∈ Ioo (a_lo j) (a_hi j)}
    let b_rad : Fin n → ℝ := fun j ↦ if j = i₀ then 8 * h' / r else 2 * h' / ρ
    let B_out : Set (EuclideanSpace ℝ (Fin n)) :=
      {p | ∀ j : Fin n, ⟪p, b j⟫_ℝ ∈ Icc (-b_rad j) (b_rad j)}
    (∀ y ∈ C_in, ∑ j ∈ Finset.univ.erase i₀, ⟪y - x, b j⟫_ℝ ^ 2 ≤ ρ ^ 2 / 4) ∧
    TauCeti.subgradientImage (innerₗ (EuclideanSpace ℝ (Fin n)))
      (fun y ↦ (u_t y : EReal)) C_in ⊆ B_out := by
  intro a_lo a_hi C_in b_rad B_out
  have hC_sum_sq : ∀ y ∈ C_in, ∑ j ∈ Finset.univ.erase i₀, ⟪y - x, b j⟫_ℝ ^ 2 ≤ ρ ^ 2 / 4 := by
    intro y hy
    have hterm : ∀ j ∈ Finset.univ.erase i₀, ⟪y - x, b j⟫_ℝ ^ 2 ≤ ρ ^ 2 / (4 * (n : ℝ)) := by
      intro j hj
      have hmem := hy j
      simp only [a_lo, a_hi, ite_eq_right_iff.mpr fun h ↦ (Finset.ne_of_mem_erase hj h).elim,
        mem_Ioo] at hmem
      have habs : |⟪y - x, b j⟫_ℝ| ≤ ρ / (2 * Real.sqrt (n : ℝ)) := by
        have hneg : -(ρ / (2 * Real.sqrt (n : ℝ))) = -ρ / (2 * Real.sqrt (n : ℝ)) := by ring
        exact abs_le.mpr ⟨by linarith [hmem.1], hmem.2.le⟩
      have hsq : ⟪y - x, b j⟫_ℝ ^ 2 ≤ (ρ / (2 * Real.sqrt (n : ℝ))) ^ 2 := by
        rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg ⟪y - x, b j⟫_ℝ]) habs
      have hsimp : (ρ / (2 * Real.sqrt (n : ℝ))) ^ 2 = ρ ^ 2 / (4 * (n : ℝ)) := by
        rw [div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; ring
      linarith
    have h1 := Finset.sum_le_sum hterm
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    have hcard_le : ((Finset.univ.erase i₀).card : ℝ) ≤ (n : ℝ) := by
      simp
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have h2 : ((Finset.univ.erase i₀).card : ℝ) * (ρ ^ 2 / (4 * (n : ℝ))) ≤
        (n : ℝ) * (ρ ^ 2 / (4 * (n : ℝ))) := mul_le_mul_of_nonneg_right hcard_le (by positivity)
    have h3 : (n : ℝ) * (ρ ^ 2 / (4 * (n : ℝ))) = ρ ^ 2 / 4 := by field_simp [hn_pos.ne']
    linarith
  refine ⟨hC_sum_sq, fun p hp ↦ ?_⟩
  rw [TauCeti.mem_subgradientImage_iff] at hp
  obtain ⟨y, hyC, hpy⟩ := hp
  rw [TauCeti.mem_subdifferential_coe_iff] at hpy
  intro j
  have hbound_dir : ∀ δ : ℝ, 0 < δ → u_t (y + δ • b j) ≤ h' → u_t (y - δ • b j) ≤ h' →
      ⟪p, b j⟫_ℝ ∈ Icc (-(h' / δ)) (h' / δ) := fun δ hδ hplus hminus ↦ by
    have hp1 := hpy (y + δ • b j)
    have hp2 := hpy (y - δ • b j)
    simp only [innerₗ_apply_apply, add_sub_cancel_left, sub_sub_cancel_left] at hp1 hp2
    rw [real_inner_smul_left, real_inner_comm p (b j)] at hp1
    rw [inner_neg_left, real_inner_smul_left, real_inner_comm p (b j)] at hp2
    have huy0 : 0 ≤ u_t y := hu_t_nonneg y
    exact ⟨by rw [neg_le, le_div_iff₀ hδ]; linarith, by rw [le_div_iff₀ hδ]; linarith⟩
  have h0 := hyC i₀; simp only [a_lo, a_hi, ite_true, mem_Ioo] at h0
  by_cases hj : j = i₀
  · subst j
    have hshift : ∀ s : ℝ, |s| = r / 8 → u_t (y + s • b i₀) ≤ h' := fun s hs ↦ by
      have hcoord : ∀ k : Fin n, ⟪y + s • b i₀ - x, b k⟫_ℝ =
          ⟪y - x, b k⟫_ℝ + if i₀ = k then s else 0 := fun k ↦ by
        have h1 : y + s • b i₀ - x = (y - x) + s • b i₀ := by abel
        rw [h1, inner_add_left, real_inner_smul_left, orthonormal_iff_ite.mp b.orthonormal i₀ k]
        split_ifs <;> ring
      have ht0_s : ⟪y + s • b i₀ - x, b i₀⟫_ℝ ∈ Icc 0 (r / 2) := by
        rw [hcoord i₀]; simp only [↓reduceIte]
        have hsb := abs_le.mp hs.le
        exact ⟨by linarith [h0.1, hsb.1], by linarith [h0.2, hsb.2]⟩
      have hsq_s : ∑ k ∈ Finset.univ.erase i₀, ⟪y + s • b i₀ - x, b k⟫_ℝ ^ 2 ≤ ρ ^ 2 := by
        have heq : ∑ k ∈ Finset.univ.erase i₀, ⟪y + s • b i₀ - x, b k⟫_ℝ ^ 2 =
            ∑ k ∈ Finset.univ.erase i₀, ⟪y - x, b k⟫_ℝ ^ 2 :=
          Finset.sum_congr rfl fun k hk ↦ by
            rw [hcoord k, ite_eq_right_iff.mpr fun h ↦ ((Finset.ne_of_mem_erase hk).symm h).elim,
              add_zero]
        rw [heq]; exact (hC_sum_sq y hyC).trans (by nlinarith [sq_nonneg ρ])
      exact hQ _ ht0_s hsq_s
    have hbnd := hbound_dir (r / 8) (by positivity)
      (hshift (r / 8) (abs_of_pos (by positivity)))
      (by simpa [sub_eq_add_neg, neg_smul] using
        hshift (-(r / 8)) (by rw [abs_neg, abs_of_pos (by positivity)]))
    simpa only [b_rad, ite_true, show h' / (r / 8) = 8 * h' / r by ring] using hbnd
  · have hj_mem := hyC j; simp only [a_lo, a_hi, ite_eq_right_iff.mpr fun h ↦ (hj h).elim,
      mem_Ioo] at hj_mem
    have hshift : ∀ s : ℝ, |s| = ρ / 2 → u_t (y + s • b j) ≤ h' := fun s hs ↦ by
      have hcoord : ∀ k : Fin n, ⟪y + s • b j - x, b k⟫_ℝ =
          ⟪y - x, b k⟫_ℝ + if j = k then s else 0 := fun k ↦ by
        have h1 : y + s • b j - x = (y - x) + s • b j := by abel
        rw [h1, inner_add_left, real_inner_smul_left, orthonormal_iff_ite.mp b.orthonormal j k]
        split_ifs <;> ring
      have ht0_s : ⟪y + s • b j - x, b i₀⟫_ℝ ∈ Icc 0 (r / 2) := by
        rw [hcoord i₀, ite_eq_right_iff.mpr fun h ↦ (hj h).elim, add_zero]
        exact ⟨by linarith [h0.1], by linarith [h0.2]⟩
      have hsq_s : ∑ k ∈ Finset.univ.erase i₀, ⟪y + s • b j - x, b k⟫_ℝ ^ 2 ≤ ρ ^ 2 := by
        have hj_er : j ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩
        have hsum_eq : ∑ k ∈ Finset.univ.erase i₀, ⟪y + s • b j - x, b k⟫_ℝ ^ 2 =
            (∑ k ∈ Finset.univ.erase i₀, ⟪y - x, b k⟫_ℝ ^ 2) +
              2 * s * ⟪y - x, b j⟫_ℝ + s ^ 2 := by
          rw [← Finset.add_sum_erase _ _ hj_er,
            ← Finset.add_sum_erase (Finset.univ.erase i₀)
              (fun k ↦ ⟪y - x, b k⟫_ℝ ^ 2) hj_er]
          have hrest : ∑ k ∈ (Finset.univ.erase i₀).erase j, ⟪y + s • b j - x, b k⟫_ℝ ^ 2 =
              ∑ k ∈ (Finset.univ.erase i₀).erase j, ⟪y - x, b k⟫_ℝ ^ 2 :=
            Finset.sum_congr rfl fun k hk ↦ by
              rw [hcoord k, ite_eq_right_iff.mpr fun h ↦ ((Finset.ne_of_mem_erase hk).symm h).elim,
                add_zero]
          rw [hrest, hcoord j]; simp only [↓reduceIte]; ring
        rw [hsum_eq]
        have hsq_s_eq : s ^ 2 = ρ ^ 2 / 4 := by rw [← sq_abs, hs]; ring
        have hsqrt_ge : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
          rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg n)]
          exact_mod_cast hn
        have hyj_abs : |⟪y - x, b j⟫_ℝ| ≤ ρ / 2 := by
          have hdiv : ρ / (2 * Real.sqrt (n : ℝ)) ≤ ρ / 2 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
          have hneg : -(ρ / (2 * Real.sqrt (n : ℝ))) = -ρ / (2 * Real.sqrt (n : ℝ)) := by ring
          exact abs_le.mpr ⟨by linarith [hj_mem.1], by linarith [hj_mem.2]⟩
        have hcross : 2 * s * ⟪y - x, b j⟫_ℝ ≤ ρ ^ 2 / 2 := by
          have h1 := le_abs_self (2 * s * ⟪y - x, b j⟫_ℝ)
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), hs] at h1
          nlinarith
        linarith [hC_sum_sq y hyC]
      exact hQ _ ht0_s hsq_s
    have hbnd := hbound_dir (ρ / 2) (by positivity)
      (hshift (ρ / 2) (abs_of_pos (by positivity)))
      (by simpa [sub_eq_add_neg, neg_smul] using
        hshift (-(ρ / 2)) (by rw [abs_neg, abs_of_pos (by positivity)]))
    simpa only [b_rad, ite_eq_right_iff.mpr fun h ↦ (hj h).elim,
      show h' / (ρ / 2) = 2 * h' / ρ by ring] using hbnd

/-- **Quantitative quadratic lower bound for `C^{1,1}` convex solutions of `det(D²u) ≥ λ₀`.**
If `1 ≤ n`, `u : ℝⁿ → ℝ` is globally convex and `C¹` with `L`-Lipschitz gradient, and the
Monge–Ampère measure of `u` dominates `lam₀ * volume` on `ball x₀ R`, then for every
`x ∈ ball x₀ (R / 2)` and `z ∈ ball x (R / 2)`,
`c₀ * ‖z - x‖ ^ 2 ≤ u z - u x - ⟪∇ u x, z - x⟫`, where `c₀ > 0` depends only on `(n, L, lam₀)`. -/
theorem exists_quadratic_lower_bound_of_c11_mongeAmpere {n : ℕ} (hn : 1 ≤ n)
    {L lam₀ : ℝ} (hL : 0 < L) (hlam₀ : 0 < lam₀) :
    ∃ c₀ > 0, ∀ {u : EuclideanSpace ℝ (Fin n) → ℝ} {x₀ : EuclideanSpace ℝ (Fin n)} {R : ℝ},
      0 < R → ConvexOn ℝ Set.univ u → ContDiff ℝ 1 u →
      (∀ y z, ‖∇ u y - ∇ u z‖ ≤ L * ‖y - z‖) →
      ((volume.restrict (Metric.ball x₀ R)).withDensity (fun _ ↦ ENNReal.ofReal lam₀) ≤
        TauCeti.mongeAmpereMeasure volume (fun y ↦ (u y : EReal))) →
      ∀ x ∈ Metric.ball x₀ (R / 2), ∀ z ∈ Metric.ball x (R / 2),
        c₀ * ‖z - x‖ ^ 2 ≤ u z - u x - ⟪∇ u x, z - x⟫_ℝ := by
  let c₀ : ℝ := min (L / 2) (lam₀ / (64 * (8 * L * Real.sqrt (n : ℝ)) ^ (n - 1)))
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  refine ⟨c₀, lt_min (by positivity) (by positivity), ?_⟩
  intro u x₀ R hR hu_conv hu_cd hu_lip hMA x hx z hz
  by_cases hzx : z = x
  · subst hzx; simp
  set r : ℝ := ‖z - x‖
  have hr_pos : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr hzx)
  have hr_lt : r < R / 2 := by simpa [r, Metric.mem_ball, dist_eq_norm] using hz
  have hx_lt : dist x x₀ < R / 2 := by simpa [Metric.mem_ball] using hx
  have hball_sub : Metric.ball x r ⊆ Metric.ball x₀ R := fun y hy ↦ by
    rw [Metric.mem_ball] at hy ⊢
    linarith [dist_triangle y x x₀]
  let u_t : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ u y - u x - ⟪∇ u x, y - x⟫_ℝ
  have hu_t_conv : ConvexOn ℝ Set.univ u_t := by
    refine ⟨convex_univ, fun y _ y' _ a b ha hb hab ↦ ?_⟩
    have h1 := hu_conv.2 (Set.mem_univ y) (Set.mem_univ y') ha hb hab
    have hlin : a • y + b • y' - x = a • (y - x) + b • (y' - x) :=
      calc a • y + b • y' - x = a • y + b • y' - (a + b) • x := by rw [hab, one_smul]
        _ = a • (y - x) + b • (y' - x) := by module
    simp only [u_t, smul_eq_mul, hlin, inner_add_right, real_inner_smul_right] at h1 ⊢
    have hux : (a + b) * u x = u x := by rw [hab, one_mul]
    linarith
  have hu_t_nonneg : ∀ y, 0 ≤ u_t y := fun y ↦ by
    have := inner_gradient_le_sub_of_convexOn hu_conv (Set.mem_univ x) (Set.mem_univ y)
      (hu_cd.differentiable one_ne_zero x)
    dsimp only [u_t]; linarith
  have hu_t_quad : ∀ y, u_t y ≤ (L / 2) * ‖y - x‖ ^ 2 :=
    fun y ↦ sub_linear_le_quadratic_of_lip_grad hu_cd hu_lip x y
  have hu_t_x : u_t x = 0 := by simp [u_t]
  have hMA_ut : TauCeti.mongeAmpereMeasure volume (fun y ↦ (u_t y : EReal)) =
      TauCeti.mongeAmpereMeasure volume (fun y ↦ (u y : EReal)) := by
    have heq : (fun y ↦ (u_t y : EReal)) =
        fun y ↦ (u y : EReal) + ((⟪y, -∇ u x⟫_ℝ + (-u x + ⟪∇ u x, x⟫_ℝ) : ℝ) : EReal) := by
      ext y; rw [← EReal.coe_add]; congr 1; dsimp only [u_t]
      rw [inner_sub_right, inner_neg_right, real_inner_comm y (∇ u x)]; ring
    rw [heq]
    exact TauCeti.mongeAmpereMeasure_add_affine (μ := volume) (fun y ↦ (u y : EReal)) (-∇ u x)
      (-u x + ⟪∇ u x, x⟫_ℝ)
  set h : ℝ := u_t z
  change c₀ * r ^ 2 ≤ h
  by_contra hlt; push Not at hlt
  set h' : ℝ := (h + c₀ * r ^ 2) / 2
  have hh'_gt : h < h' := by dsimp only [h']; linarith
  have hh'_lt_c0 : h' < c₀ * r ^ 2 := by dsimp only [h']; linarith
  have hh'_pos : 0 < h' := (hu_t_nonneg z).trans_lt hh'_gt
  have hh'_lt_L : h' < (L / 2) * r ^ 2 :=
    hh'_lt_c0.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg r))
  set ρ : ℝ := Real.sqrt (h' / (2 * L))
  have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr (by positivity)
  have hρ_sq : ρ ^ 2 = h' / (2 * L) := Real.sq_sqrt (by positivity)
  have hρ_lt : ρ < r / 2 := by
    have hsq : ρ ^ 2 < (r / 2) ^ 2 := by
      rw [hρ_sq, div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * L)]
      linarith [show (r / 2) ^ 2 * (2 * L) = (L / 2) * r ^ 2 by ring]
    nlinarith
  set e₁ : EuclideanSpace ℝ (Fin n) := r⁻¹ • (z - x)
  have he₁_norm : ‖e₁‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hr_pos.ne']
  have hz_eq : z = x + r • e₁ := by
    dsimp only [e₁]; rw [smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul, add_sub_cancel]
  let i₀ : Fin n := ⟨0, hn⟩
  have horth_s : Orthonormal ℝ (({i₀} : Set (Fin n)).domRestrict (fun _ : Fin n ↦ e₁)) := by
    rw [orthonormal_iff_ite]
    intro ⟨a, ha⟩ ⟨a', ha'⟩
    have hsub_eq : (⟨a, ha⟩ : ({i₀} : Set (Fin n))) = ⟨a', ha'⟩ :=
      Subtype.ext ((Set.mem_singleton_iff.mp ha).trans (Set.mem_singleton_iff.mp ha').symm)
    simp [hsub_eq, he₁_norm]
  obtain ⟨b, hb_ext⟩ := horth_s.exists_orthonormalBasis_extension_of_card_eq
    (by simp [finrank_euclideanSpace])
  have hb_i0 : b i₀ = e₁ := hb_ext i₀ (Set.mem_singleton i₀)
  have hQ_all : ∀ y : EuclideanSpace ℝ (Fin n),
      ⟪y - x, b i₀⟫_ℝ ∈ Icc 0 (r / 2) →
      (∑ j ∈ Finset.univ.erase i₀, ⟪y - x, b j⟫_ℝ ^ 2) ≤ ρ ^ 2 →
      y ∈ Metric.ball x r ∧ u_t y ≤ h' := fun y ht0 hw_sq ↦
    cylinder_bound_of_convex hL hr_pos hρ_pos hρ_lt hρ_sq hu_t_conv hu_t_x hu_t_nonneg hu_t_quad
      hh'_gt.le b i₀ (by rw [hb_i0]; exact hz_eq) ht0 hw_sq
  obtain ⟨hC_sum_sq, hsubgrad_sub⟩ := subgradient_box_inclusion hn hr_pos hρ_pos hu_t_nonneg b i₀
    (fun y ht0 hw_sq ↦ (hQ_all y ht0 hw_sq).2)
  let a_lo : Fin n → ℝ := fun j ↦ if j = i₀ then r / 8 else -ρ / (2 * Real.sqrt (n : ℝ))
  let a_hi : Fin n → ℝ := fun j ↦ if j = i₀ then 3 * r / 8 else ρ / (2 * Real.sqrt (n : ℝ))
  let C_in : Set (EuclideanSpace ℝ (Fin n)) :=
    {y | ∀ j : Fin n, ⟪y - x, b j⟫_ℝ ∈ Ioo (a_lo j) (a_hi j)}
  let b_rad : Fin n → ℝ := fun j ↦ if j = i₀ then 8 * h' / r else 2 * h' / ρ
  let B_out : Set (EuclideanSpace ℝ (Fin n)) :=
    {p | ∀ j : Fin n, ⟪p, b j⟫_ℝ ∈ Icc (-b_rad j) (b_rad j)}
  have hC_meas : MeasurableSet C_in := by
    have hEq : C_in = ⋂ j : Fin n, (fun y : EuclideanSpace ℝ (Fin n) ↦ ⟪y - x, b j⟫_ℝ) ⁻¹'
        Ioo (a_lo j) (a_hi j) := by ext y; simp [C_in]
    rw [hEq]
    exact MeasurableSet.iInter fun j ↦
      measurableSet_Ioo.preimage
        ((continuous_id.sub continuous_const).inner continuous_const).measurable
  have hC_sub_ball : C_in ⊆ Metric.ball x₀ R := fun y hy ↦ by
    have h0 := hy i₀; simp only [a_lo, a_hi, ite_true, mem_Ioo] at h0
    exact hball_sub (hQ_all y ⟨by linarith [h0.1], by linarith [h0.2]⟩
      ((hC_sum_sq y hy).trans (by nlinarith [sq_nonneg ρ]))).1
  have hvol_C : volume C_in = ENNReal.ofReal ((r / 4) * (ρ / Real.sqrt (n : ℝ)) ^ (n - 1)) := by
    rw [volume_orthonormal_box_Ioo b x a_lo a_hi, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
    have hi0_val : a_hi i₀ - a_lo i₀ = r / 4 := by simp only [a_lo, a_hi, ite_true]; ring
    have hrest : ∏ j ∈ Finset.univ.erase i₀, ENNReal.ofReal (a_hi j - a_lo j) =
        ENNReal.ofReal ((ρ / Real.sqrt (n : ℝ)) ^ (n - 1)) := by
      have hterm : ∀ j ∈ Finset.univ.erase i₀,
          ENNReal.ofReal (a_hi j - a_lo j) = ENNReal.ofReal (ρ / Real.sqrt (n : ℝ)) := fun j hj ↦ by
        simp only [a_lo, a_hi, ite_eq_right_iff.mpr fun h ↦ (Finset.ne_of_mem_erase hj h).elim]
        congr 1; ring
      rw [Finset.prod_congr rfl hterm, Finset.prod_const,
        Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin,
        ENNReal.ofReal_pow (by positivity)]
    rw [hi0_val, hrest, ← ENNReal.ofReal_mul (by positivity)]
  have hvol_B : volume B_out = ENNReal.ofReal ((16 * h' / r) * (4 * h' / ρ) ^ (n - 1)) := by
    rw [volume_orthonormal_box_Icc b b_rad, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
    have hi0_val : 2 * b_rad i₀ = 16 * h' / r := by simp only [b_rad, ite_true]; ring
    have hrest : ∏ j ∈ Finset.univ.erase i₀, ENNReal.ofReal (2 * b_rad j) =
        ENNReal.ofReal ((4 * h' / ρ) ^ (n - 1)) := by
      have hterm : ∀ j ∈ Finset.univ.erase i₀,
          ENNReal.ofReal (2 * b_rad j) = ENNReal.ofReal (4 * h' / ρ) := fun j hj ↦ by
        simp only [b_rad, ite_eq_right_iff.mpr fun h ↦ (Finset.ne_of_mem_erase hj h).elim]
        congr 1; ring
      rw [Finset.prod_congr rfl hterm, Finset.prod_const,
        Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin,
        ENNReal.ofReal_pow (by positivity)]
    rw [hi0_val, hrest, ← ENNReal.ofReal_mul (by positivity)]
  have hepi_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | (u_t p.1 : EReal) ≤ p.2} := by
    intro ⟨x₁, t₁⟩ h₁ ⟨x₂, t₂⟩ h₂ a b ha hb hab
    simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul,
      EReal.coe_le_coe_iff] at h₁ h₂ ⊢
    have hc := hu_t_conv.2 (Set.mem_univ x₁) (Set.mem_univ x₂) ha hb hab
    simp only [smul_eq_mul] at hc; nlinarith
  have hmeas_ineq :
      ENNReal.ofReal (lam₀ * ((r / 4) * (ρ / Real.sqrt (n : ℝ)) ^ (n - 1))) ≤
        ENNReal.ofReal ((16 * h' / r) * (4 * h' / ρ) ^ (n - 1)) := by
    have h1 := hMA C_in
    rw [withDensity_apply _ hC_meas, MeasureTheory.setLIntegral_const,
      Measure.restrict_apply hC_meas, Set.inter_eq_left.mpr hC_sub_ball, hvol_C,
      ← ENNReal.ofReal_mul hlam₀.le, ← hMA_ut,
      TauCeti.mongeAmpereMeasure_apply volume hepi_conv (fun _ ↦ EReal.coe_ne_bot _)
        Measure.AbsolutelyContinuous.rfl hC_meas] at h1
    have hint : interior {y : EuclideanSpace ℝ (Fin n) | (u_t y : EReal) ≠ ⊤} = Set.univ := by
      rw [show {y : EuclideanSpace ℝ (Fin n) | (u_t y : EReal) ≠ ⊤} = Set.univ by ext y; simp,
        interior_univ]
    rw [hint, Set.inter_univ] at h1
    exact h1.trans ((measure_mono hsubgrad_sub).trans hvol_B.le)
  have hreal_ineq := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hmeas_ineq
  have hratio : (4 * h' / ρ) / (ρ / Real.sqrt (n : ℝ)) = 8 * L * Real.sqrt (n : ℝ) := by
    have h1 : (4 * h' / ρ) / (ρ / Real.sqrt (n : ℝ)) = 4 * Real.sqrt (n : ℝ) * (h' / ρ ^ 2) := by
      field_simp [hρ_pos.ne', hsqrt_pos.ne']
    rw [h1, hρ_sq]; field_simp [hL.ne', hh'_pos.ne']; ring
  have hpow_pos : 0 < (ρ / Real.sqrt (n : ℝ)) ^ (n - 1) := by positivity
  have hpow_eq : (4 * h' / ρ) ^ (n - 1) =
      (8 * L * Real.sqrt (n : ℝ)) ^ (n - 1) * (ρ / Real.sqrt (n : ℝ)) ^ (n - 1) := by
    rw [← mul_pow, ← hratio, div_mul_cancel₀ _ (by positivity)]
  rw [hpow_eq] at hreal_ineq
  have hcancel_pow : lam₀ * (r / 4) ≤ (16 * h' / r) * (8 * L * Real.sqrt (n : ℝ)) ^ (n - 1) :=
    le_of_mul_le_mul_right (by linarith) hpow_pos
  have hfinal : (lam₀ / (64 * (8 * L * Real.sqrt (n : ℝ)) ^ (n - 1))) * r ^ 2 ≤ h' := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have hm := mul_le_mul_of_nonneg_right hcancel_pow (by positivity : (0 : ℝ) ≤ 4 * r)
    have hlhs : lam₀ * (r / 4) * (4 * r) = lam₀ * r ^ 2 := by ring
    have hrhs : (16 * h' / r) * (8 * L * Real.sqrt (n : ℝ)) ^ (n - 1) * (4 * r) =
        h' * (64 * (8 * L * Real.sqrt (n : ℝ)) ^ (n - 1)) := by field_simp [hr_pos.ne']; ring
    linarith
  have hc0_le : c₀ * r ^ 2 ≤ h' :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg r)).trans hfinal
  linarith

end QuadraticLowerBound

end PaperLib.MongeAmpere
