module

public import PaperLib.Geometry.AffineDifferentialGeometry.ChengYauClassification.DirectionalCalculus
public import PaperLib.Geometry.AffineDifferentialGeometry.ChengYauClassification.RadialPot

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Interior Pogorelov `C²` A Priori Estimates for Cheng–Yau Monge–Ampère Equations

This file proves the interior Pogorelov `C²` estimate for smooth strictly convex solutions of the
Cheng–Yau Monge–Ampère equation `(-u(x))^(n + 2) * det (D² u(x)) = exp (g(x))` on bounded domains,
together with its specialization to sublevel sets of classical Cheng–Yau potentials
(`IsChengYauPotential`).

## Main declarations

- `TauCeti.pogorelovConst`: explicit constant depending only on `(n, M₀, M₁, M_g1, M_g2)`.
- `TauCeti.pogorelov_hessian_bound_of_chengYauPDE`: explicit interior Pogorelov `C²` bound
  `(-u x - c₀)^2 * ⟪D² u(x) w, w⟫ ≤ pogorelovConst n M₀ M₁ M_g1 M_g2 * ‖w‖^2`.
- `TauCeti.pogorelov_hessian_bound_of_isChengYauPotential`: specialization to sublevel sets
  `{x ∈ Ω | u x < -c₀}` of `IsChengYauPotential Ω u`.
-/

@[expose] public section

noncomputable section

open Filter Function Metric Set Topology
open scoped ContDiff Gradient InnerProductSpace Matrix NNReal Real

namespace TauCeti

section PogorelovEstimate

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- Explicit constant in the interior Pogorelov `C²` estimate for the Cheng–Yau Monge–Ampère
equation `(-u)^(n+2) det(D²u) = exp(g)`. -/
def pogorelovConst (n : ℕ) (M₀ M₁ M_g1 M_g2 : ℝ) : ℝ :=
  Real.exp (1 / 4) *
    (M₀ ^ 2 + 2 * (M₁ ^ 2 + 1) * (2 * (n : ℝ) * M₀ + 2 * M₁ ^ 2 + M_g2 * M₀ ^ 2) +
      M₁ * M_g1 * M₀ ^ 2)

@[simp]
lemma pogorelovConst_def (n : ℕ) (M₀ M₁ M_g1 M_g2 : ℝ) :
    pogorelovConst n M₀ M₁ M_g1 M_g2 =
      Real.exp (1 / 4) *
        (M₀ ^ 2 + 2 * (M₁ ^ 2 + 1) * (2 * (n : ℝ) * M₀ + 2 * M₁ ^ 2 + M_g2 * M₀ ^ 2) +
          M₁ * M_g1 * M₀ ^ 2) := rfl

lemma pogorelovConst_nonneg (n : ℕ) {M₀ M₁ M_g1 M_g2 : ℝ}
    (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁) (hMg1 : 0 ≤ M_g1) (hMg2 : 0 ≤ M_g2) :
    0 ≤ pogorelovConst n M₀ M₁ M_g1 M_g2 := by
  unfold pogorelovConst
  positivity

private lemma pogorelov_algebra_at_max {n : ℕ} {i₀ : Fin n}
    {v A M₀ M₁ M_g1 M_g2 : ℝ} {lam u₁ : Fin n → ℝ}
    (hv_pos : 0 < v) (hv_le : v ≤ M₀) (hM₁ : 0 ≤ M₁) (hMg1 : 0 ≤ M_g1) (hMg2 : 0 ≤ M_g2)
    (hlam_pos : ∀ i, 0 < lam i) (hA_def : A = 1 / (2 * (M₁ ^ 2 + 1)))
    (hu₁_sq : ∀ i, (u₁ i) ^ 2 ≤ M₁ ^ 2)
    (hineq : 0 ≥ -(2 * (n : ℝ)) / v - (2 / v ^ 2) * (lam i₀)⁻¹ * (u₁ i₀) ^ 2 +
      A * lam i₀ - A * M₁ * M_g1 - M_g2 / lam i₀) :
    v ^ 2 * lam i₀ ≤
      M₀ ^ 2 + 2 * (M₁ ^ 2 + 1) * (2 * (n : ℝ) * M₀ + 2 * M₁ ^ 2 + M_g2 * M₀ ^ 2) +
        M₁ * M_g1 * M₀ ^ 2 := by
  have hA_pos : 0 < A := by rw [hA_def]; positivity
  have hM₀ : 0 ≤ M₀ := hv_pos.le.trans hv_le
  have hlam₀ : 0 < lam i₀ := hlam_pos i₀
  by_cases hle1 : lam i₀ ≤ 1
  · have h1 : v ^ 2 * lam i₀ ≤ M₀ ^ 2 := by
      have hv2 : v ^ 2 ≤ M₀ ^ 2 := by nlinarith
      nlinarith
    have hrest : 0 ≤ 2 * (M₁ ^ 2 + 1) * (2 * (n : ℝ) * M₀ + 2 * M₁ ^ 2 + M_g2 * M₀ ^ 2) +
        M₁ * M_g1 * M₀ ^ 2 := by positivity
    linarith
  · push Not at hle1
    have hinv_le : (lam i₀)⁻¹ ≤ 1 := by
      rw [inv_le_one₀ hlam₀]; exact hle1.le
    have hterm_u : (2 / v ^ 2) * (lam i₀)⁻¹ * (u₁ i₀) ^ 2 ≤ 2 * M₁ ^ 2 / v ^ 2 := by
      have h1 : (lam i₀)⁻¹ * (u₁ i₀) ^ 2 ≤ M₁ ^ 2 := by
        calc (lam i₀)⁻¹ * (u₁ i₀) ^ 2
            ≤ 1 * M₁ ^ 2 := mul_le_mul hinv_le (hu₁_sq i₀) (sq_nonneg _) zero_le_one
          _ = M₁ ^ 2 := one_mul _
      have h2 := mul_le_mul_of_nonneg_left h1 (div_nonneg zero_le_two (sq_nonneg v))
      simpa [div_mul_eq_mul_div, mul_assoc] using h2
    have hterm_g2 : M_g2 / lam i₀ ≤ M_g2 := by
      rw [div_eq_mul_inv]
      calc M_g2 * (lam i₀)⁻¹ ≤ M_g2 * 1 := mul_le_mul_of_nonneg_left hinv_le hMg2
        _ = M_g2 := mul_one _
    rw [neg_div] at hineq
    have hA_bound : A * lam i₀ ≤ 2 * (n : ℝ) / v + 2 * M₁ ^ 2 / v ^ 2 + A * M₁ * M_g1 + M_g2 := by
      linarith
    have hv2_pos : 0 < v ^ 2 := sq_pos_of_pos hv_pos
    have hmul := mul_le_mul_of_nonneg_left hA_bound hv2_pos.le
    have hsimp : v ^ 2 * (2 * (n : ℝ) / v + 2 * M₁ ^ 2 / v ^ 2 + A * M₁ * M_g1 + M_g2) =
        2 * (n : ℝ) * v + 2 * M₁ ^ 2 + A * M₁ * M_g1 * v ^ 2 + M_g2 * v ^ 2 := by
      field_simp [hv_pos.ne']
    rw [hsimp] at hmul
    have hv2_le : v ^ 2 ≤ M₀ ^ 2 := by nlinarith
    have hA_v2 : A * (v ^ 2 * lam i₀) ≤
        2 * (n : ℝ) * M₀ + 2 * M₁ ^ 2 + A * M₁ * M_g1 * M₀ ^ 2 + M_g2 * M₀ ^ 2 := by
      have h1 : 2 * (n : ℝ) * v ≤ 2 * (n : ℝ) * M₀ := by nlinarith
      have h2 : A * M₁ * M_g1 * v ^ 2 ≤ A * M₁ * M_g1 * M₀ ^ 2 :=
        mul_le_mul_of_nonneg_left hv2_le (by positivity)
      have h3 : M_g2 * v ^ 2 ≤ M_g2 * M₀ ^ 2 := mul_le_mul_of_nonneg_left hv2_le hMg2
      linarith
    have hA_inv : A⁻¹ = 2 * (M₁ ^ 2 + 1) := by rw [hA_def]; simp
    have hdiv := mul_le_mul_of_nonneg_left hA_v2 (inv_pos.mpr hA_pos).le
    rw [← mul_assoc, inv_mul_cancel₀ hA_pos.ne', one_mul] at hdiv
    have hrhs : A⁻¹ * (2 * (n : ℝ) * M₀ + 2 * M₁ ^ 2 + A * M₁ * M_g1 * M₀ ^ 2 + M_g2 * M₀ ^ 2) =
        2 * (M₁ ^ 2 + 1) * (2 * (n : ℝ) * M₀ + 2 * M₁ ^ 2 + M_g2 * M₀ ^ 2) +
          M₁ * M_g1 * M₀ ^ 2 := by
      have hcancel : A⁻¹ * (A * M₁ * M_g1 * M₀ ^ 2) = M₁ * M_g1 * M₀ ^ 2 := by
        rw [show A * M₁ * M_g1 * M₀ ^ 2 = A * (M₁ * M_g1 * M₀ ^ 2) by ring,
          inv_mul_cancel_left₀ hA_pos.ne']
      calc A⁻¹ * (2 * (n : ℝ) * M₀ + 2 * M₁ ^ 2 + A * M₁ * M_g1 * M₀ ^ 2 + M_g2 * M₀ ^ 2)
          = A⁻¹ * (2 * (n : ℝ) * M₀ + 2 * M₁ ^ 2 + M_g2 * M₀ ^ 2) +
              A⁻¹ * (A * M₁ * M_g1 * M₀ ^ 2) := by ring
        _ = 2 * (M₁ ^ 2 + 1) * (2 * (n : ℝ) * M₀ + 2 * M₁ ^ 2 + M_g2 * M₀ ^ 2) +
              M₁ * M_g1 * M₀ ^ 2 := by rw [hcancel, hA_inv]
    rw [hrhs] at hdiv
    nlinarith [sq_nonneg M₀]

private lemma pogorelov_W_derivs {u : E → ℝ} {c₀ A : ℝ} {x₀ : E}
    (hu_cd : ContDiffAt ℝ ∞ u x₀) (hv_pos : 0 < -u x₀ - c₀)
    (b : OrthonormalBasis (Fin n) ℝ E) (i₀ : Fin n) {lam : Fin n → ℝ}
    (hlam_pos : ∀ i, 0 < lam i) (hdiag : hessMat b u x₀ = Matrix.diagonal lam) :
    let v : E → ℝ := fun x ↦ -u x - c₀
    let h11 : E → ℝ := fun x ↦ dirFDeriv (b i₀) (dirFDeriv (b i₀) u) x
    let Wfun : E → ℝ := fun x ↦
      2 * Real.log (v x) + (A / 2) * (∑ k : Fin n, (dirFDeriv (b k) u x) ^ 2) + Real.log (h11 x)
    ContDiffAt ℝ ∞ Wfun x₀ ∧
    (∀ i : Fin n,
      dirFDeriv (b i) Wfun x₀ =
        -2 * dirFDeriv (b i) u x₀ / v x₀ + A * dirFDeriv (b i) u x₀ * lam i +
          dirFDeriv (b i) h11 x₀ / lam i₀) ∧
    (∀ i : Fin n,
      dirFDeriv (b i) (dirFDeriv (b i) Wfun) x₀ =
        -2 * lam i / v x₀ - 2 * (dirFDeriv (b i) u x₀) ^ 2 / (v x₀) ^ 2 +
          A * (lam i) ^ 2 +
          A * (∑ k : Fin n, dirFDeriv (b k) u x₀ *
            dirFDeriv (b i) (dirFDeriv (b i) (dirFDeriv (b k) u)) x₀) +
          dirFDeriv (b i) (dirFDeriv (b i) h11) x₀ / lam i₀ -
          (dirFDeriv (b i) h11 x₀) ^ 2 / (lam i₀) ^ 2) := by
  intro v h11 Wfun
  have hh11_val : h11 x₀ = lam i₀ := by
    have := congrFun (congrFun hdiag i₀) i₀
    simpa [h11, hessMat_apply] using this
  have hh11_pos : 0 < h11 x₀ := by rw [hh11_val]; exact hlam_pos i₀
  have hcd_v : ContDiffAt ℝ ∞ v x₀ := hu_cd.neg.sub contDiffAt_const
  have hcd_h11 : ContDiffAt ℝ ∞ h11 x₀ :=
    contDiffAt_dirDeriv_infty (contDiffAt_dirDeriv_infty hu_cd)
  have hcd_W : ContDiffAt ℝ ∞ Wfun x₀ :=
    ((contDiffAt_const.mul (hcd_v.log hv_pos.ne')).add
      (contDiffAt_const.mul (ContDiffAt.sum fun k _ ↦
        (contDiffAt_dirDeriv_infty hu_cd).pow 2))).add (hcd_h11.log hh11_pos.ne')
  have hu2_diag : ∀ i j : Fin n,
      dirFDeriv (b i) (dirFDeriv (b j) u) x₀ = if i = j then lam i else 0 := fun i j ↦ by
    have := congrFun (congrFun hdiag i) j
    simpa [hessMat_apply, Matrix.diagonal_apply] using this
  have hdv : ∀ i : Fin n, dirFDeriv (b i) v x₀ = -dirFDeriv (b i) u x₀ := fun i ↦ by
    have hsub := dirDeriv_sub (v := b i) (hu_cd.neg.differentiableAt (by simp))
      (differentiableAt_const c₀)
    simpa [v, dirFDeriv_const, dirDeriv_neg] using hsub
  have hd2v : ∀ i : Fin n, dirFDeriv (b i) (dirFDeriv (b i) v) x₀ = -lam i := fun i ↦ by
    have hev : dirFDeriv (b i) v =ᶠ[𝓝 x₀] fun y ↦ -dirFDeriv (b i) u y :=
      (contDiffAt_eventually_nat 1 hu_cd).mono fun y hy ↦ by
        have hsub := dirDeriv_sub (v := b i) (hy.neg.differentiableAt one_ne_zero)
          (differentiableAt_const c₀)
        simpa [v, dirFDeriv_const, dirDeriv_neg] using hsub
    rw [dirDeriv_congr_of_eventuallyEq hev, dirDeriv_neg, hu2_diag i i]
    simp
  have hd1_pt : ∀ (i : Fin n) (y : E), ContDiffAt ℝ 3 u y → 0 < v y → 0 < h11 y →
      dirFDeriv (b i) Wfun y =
        2 * (dirFDeriv (b i) v y * (v y)⁻¹) +
          A * (∑ k : Fin n, dirFDeriv (b k) u y * dirFDeriv (b i) (dirFDeriv (b k) u) y) +
          dirFDeriv (b i) h11 y * (h11 y)⁻¹ := by
    intro i y huy hvy hhy
    have hcd_vy : ContDiffAt ℝ 1 v y := (huy.of_le (by norm_num)).neg.sub contDiffAt_const
    have hcd_hy : ContDiffAt ℝ 1 h11 y :=
      contDiffAt_dirDeriv (r := 1) (contDiffAt_dirDeriv (r := 2) (huy.of_le (by norm_num)))
    have hcd_uk : ∀ k : Fin n, DifferentiableAt ℝ (dirFDeriv (b k) u) y := fun k ↦
      (contDiffAt_dirDeriv (r := 1) (huy.of_le (by norm_num))).differentiableAt one_ne_zero
    have hcd_v_log : ContDiffAt ℝ 1 (fun z ↦ 2 * Real.log (v z)) y :=
      contDiffAt_const.mul (hcd_vy.log hvy.ne')
    have hcd_sum : ContDiffAt ℝ 1
        (fun z ↦ (A / 2) * ∑ k : Fin n, (dirFDeriv (b k) u z) ^ 2) y :=
      contDiffAt_const.mul (ContDiffAt.sum (f := fun k z ↦ (dirFDeriv (b k) u z) ^ 2) fun k _ ↦
        (contDiffAt_dirDeriv (r := 1) (huy.of_le (by norm_num))).pow 2)
    have h1 := dirDeriv_add (v := b i)
      ((hcd_v_log.add hcd_sum).differentiableAt one_ne_zero)
      ((hcd_hy.log hhy.ne').differentiableAt one_ne_zero)
    have h2 := dirDeriv_add (v := b i)
      (hcd_v_log.differentiableAt one_ne_zero)
      (hcd_sum.differentiableAt one_ne_zero)
    have h3 : dirFDeriv (b i) (fun z ↦ 2 * Real.log (v z)) y =
        2 * (dirFDeriv (b i) v y * (v y)⁻¹) := by
      rw [dirDeriv_const_mul 2 ((hcd_vy.log hvy.ne').differentiableAt one_ne_zero),
        dirDeriv_log (hcd_vy.differentiableAt one_ne_zero) hvy.ne', div_eq_mul_inv]
    have h4 : dirFDeriv (b i) (fun z ↦ (A / 2) * ∑ k : Fin n, (dirFDeriv (b k) u z) ^ 2) y =
        A * ∑ k : Fin n, dirFDeriv (b k) u y * dirFDeriv (b i) (dirFDeriv (b k) u) y := by
      rw [dirDeriv_const_mul (A / 2) (DifferentiableAt.fun_sum (u := Finset.univ)
          (A := fun k z ↦ (dirFDeriv (b k) u z) ^ 2) fun k _ ↦ (hcd_uk k).pow 2),
        dirDeriv_sum Finset.univ (F := fun k z ↦ (dirFDeriv (b k) u z) ^ 2)
          fun k _ ↦ (hcd_uk k).pow 2]
      simp_rw [dirDeriv_sq (hcd_uk _), Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    have h5 : dirFDeriv (b i) (fun z ↦ Real.log (h11 z)) y =
        dirFDeriv (b i) h11 y * (h11 y)⁻¹ := by
      rw [dirDeriv_log (hcd_hy.differentiableAt one_ne_zero) hhy.ne', div_eq_mul_inv]
    dsimp only [Wfun]
    rw [h1, h2, h3, h4, h5]
  refine ⟨hcd_W, fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [hd1_pt i x₀ (hu_cd.of_le (by norm_num)) hv_pos hh11_pos, hdv i, hh11_val]
    have hsumk : ∑ k : Fin n, dirFDeriv (b k) u x₀ * dirFDeriv (b i) (dirFDeriv (b k) u) x₀ =
        dirFDeriv (b i) u x₀ * lam i := by
      have ht : ∀ k : Fin n, dirFDeriv (b k) u x₀ * dirFDeriv (b i) (dirFDeriv (b k) u) x₀ =
          if i = k then dirFDeriv (b i) u x₀ * lam i else 0 := fun k ↦ by
        rw [hu2_diag i k]
        split_ifs with hik
        · subst hik; rfl
        · ring
      simp_rw [ht]; simp
    rw [hsumk]; ring
  · have hev_W : dirFDeriv (b i) Wfun =ᶠ[𝓝 x₀] fun y ↦
        2 * (dirFDeriv (b i) v y * (v y)⁻¹) +
          A * (∑ k : Fin n, dirFDeriv (b k) u y * dirFDeriv (b i) (dirFDeriv (b k) u) y) +
          dirFDeriv (b i) h11 y * (h11 y)⁻¹ := by
      have hev_v := hcd_v.continuousAt.eventually (Ioi_mem_nhds hv_pos)
      have hev_h := hcd_h11.continuousAt.eventually (Ioi_mem_nhds hh11_pos)
      filter_upwards [contDiffAt_eventually_nat 3 hu_cd, hev_v, hev_h] with y huy hvy hhy
      exact hd1_pt i y huy hvy hhy
    rw [dirDeriv_congr_of_eventuallyEq hev_W]
    have hcd_vinv : ContDiffAt ℝ ∞ (fun y ↦ (v y)⁻¹) x₀ := hcd_v.inv hv_pos.ne'
    have hcd_hinv : ContDiffAt ℝ ∞ (fun y ↦ (h11 y)⁻¹) x₀ := hcd_h11.inv hh11_pos.ne'
    have hcd1 : ContDiffAt ℝ ∞ (fun y ↦ 2 * (dirFDeriv (b i) v y * (v y)⁻¹)) x₀ :=
      contDiffAt_const.mul ((contDiffAt_dirDeriv_infty hcd_v).mul hcd_vinv)
    have hcd2 : ContDiffAt ℝ ∞ (fun y ↦
        A * ∑ k : Fin n, dirFDeriv (b k) u y * dirFDeriv (b i) (dirFDeriv (b k) u) y) x₀ :=
      contDiffAt_const.mul (ContDiffAt.sum fun k _ ↦
        (contDiffAt_dirDeriv_infty hu_cd).mul
          (contDiffAt_dirDeriv_infty (contDiffAt_dirDeriv_infty hu_cd)))
    have hcd3 : ContDiffAt ℝ ∞ (fun y ↦ dirFDeriv (b i) h11 y * (h11 y)⁻¹) x₀ :=
      (contDiffAt_dirDeriv_infty hcd_h11).mul hcd_hinv
    rw [dirDeriv_add ((hcd1.add hcd2).differentiableAt (by simp)) (hcd3.differentiableAt (by simp)),
      dirDeriv_add (hcd1.differentiableAt (by simp)) (hcd2.differentiableAt (by simp))]
    have ht1 : dirFDeriv (b i) (fun y ↦ 2 * (dirFDeriv (b i) v y * (v y)⁻¹)) x₀ =
        -2 * lam i / v x₀ - 2 * (dirFDeriv (b i) u x₀) ^ 2 / (v x₀) ^ 2 := by
      rw [dirDeriv_const_mul 2
        (((contDiffAt_dirDeriv_infty hcd_v).differentiableAt (by simp)).fun_mul
          (hcd_vinv.differentiableAt (by simp))),
        dirDeriv_mul ((contDiffAt_dirDeriv_infty hcd_v).differentiableAt (by simp))
          (hcd_vinv.differentiableAt (by simp)),
        dirDeriv_inv (hcd_v.differentiableAt (by simp)) hv_pos.ne', hd2v i, hdv i]
      ring
    have ht2 : dirFDeriv (b i) (fun y ↦
        A * ∑ k : Fin n, dirFDeriv (b k) u y * dirFDeriv (b i) (dirFDeriv (b k) u) y) x₀ =
        A * (lam i) ^ 2 +
          A * ∑ k : Fin n, dirFDeriv (b k) u x₀ *
            dirFDeriv (b i) (dirFDeriv (b i) (dirFDeriv (b k) u)) x₀ := by
      have hd_prod : ∀ k : Fin n, DifferentiableAt ℝ
          (fun y ↦ dirFDeriv (b k) u y * dirFDeriv (b i) (dirFDeriv (b k) u) y) x₀ := fun k ↦
        ((contDiffAt_dirDeriv_infty hu_cd).differentiableAt (by simp)).fun_mul
          ((contDiffAt_dirDeriv_infty (contDiffAt_dirDeriv_infty hu_cd)).differentiableAt (by simp))
      rw [dirDeriv_const_mul A (DifferentiableAt.fun_sum (u := Finset.univ)
          (A := fun k y ↦ dirFDeriv (b k) u y * dirFDeriv (b i) (dirFDeriv (b k) u) y)
          fun k _ ↦ hd_prod k),
        dirDeriv_sum Finset.univ
          (F := fun k y ↦ dirFDeriv (b k) u y * dirFDeriv (b i) (dirFDeriv (b k) u) y)
          fun k _ ↦ hd_prod k]
      have hterm : ∀ k : Fin n,
          dirFDeriv (b i) (fun y ↦ dirFDeriv (b k) u y * dirFDeriv (b i) (dirFDeriv (b k) u) y) x₀ =
          (if i = k then (lam i) ^ 2 else 0) +
            dirFDeriv (b k) u x₀ * dirFDeriv (b i) (dirFDeriv (b i) (dirFDeriv (b k) u)) x₀ :=
        fun k ↦ by
          rw [dirDeriv_mul ((contDiffAt_dirDeriv_infty hu_cd).differentiableAt (by simp))
            ((contDiffAt_dirDeriv_infty (contDiffAt_dirDeriv_infty hu_cd)).differentiableAt
              (by simp)), hu2_diag i k]
          split_ifs <;> ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
        mul_add]
    have ht3 : dirFDeriv (b i) (fun y ↦ dirFDeriv (b i) h11 y * (h11 y)⁻¹) x₀ =
        dirFDeriv (b i) (dirFDeriv (b i) h11) x₀ / lam i₀ -
          (dirFDeriv (b i) h11 x₀) ^ 2 / (lam i₀) ^ 2 := by
      rw [dirDeriv_mul ((contDiffAt_dirDeriv_infty hcd_h11).differentiableAt (by simp))
        (hcd_hinv.differentiableAt (by simp)),
        dirDeriv_inv (hcd_h11.differentiableAt (by simp)) hh11_pos.ne', hh11_val]
      ring
    rw [ht1, ht2, ht3]; ring

private lemma pogorelov_max_point_bound
    {W U : Set E} (hW : IsOpen W) (hU : IsOpen U) (hU_sub : U ⊆ W)
    {u g : E → ℝ} (hu : ContDiffOn ℝ ∞ u W) (hg : ContDiffOn ℝ ∞ g W)
    {c₀ M₀ M₁ M_g1 M_g2 : ℝ} (hc₀ : 0 ≤ c₀) (hM₁ : 0 ≤ M₁)
    (hMg1 : 0 ≤ M_g1) (hMg2 : 0 ≤ M_g2)
    (hu_lt : ∀ x ∈ U, u x < -c₀)
    (hpde : ∀ x ∈ U, (-u x) ^ (n + 2) * (fderiv ℝ (∇ u) x).det = Real.exp (g x))
    (hbd₀ : ∀ x ∈ U, -u x - c₀ ≤ M₀)
    (hbd₁ : ∀ x ∈ U, ‖∇ u x‖ ≤ M₁)
    (hbd_g1 : ∀ x ∈ U, ‖fderiv ℝ g x‖ ≤ M_g1)
    (hbd_g2 : ∀ x ∈ U, ‖iteratedFDeriv ℝ 2 g x‖ ≤ M_g2)
    {x₀ : E} (hx₀ : x₀ ∈ U)
    (b : OrthonormalBasis (Fin n) ℝ E) (i₀ : Fin n) {lam : Fin n → ℝ}
    (hlam_pos : ∀ i, 0 < lam i)
    (hdiag : hessMat b u x₀ = Matrix.diagonal lam)
    (hmax_loc : IsLocalMax
      (fun x ↦ (-u x - c₀) ^ 2 * Real.exp (((1 / (2 * (M₁ ^ 2 + 1))) / 2) * ‖∇ u x‖ ^ 2) *
        ⟪fderiv ℝ (∇ u) x (b i₀), b i₀⟫_ℝ) x₀) :
    (-u x₀ - c₀) ^ 2 * lam i₀ ≤
      M₀ ^ 2 + 2 * (M₁ ^ 2 + 1) * (2 * (n : ℝ) * M₀ + 2 * M₁ ^ 2 + M_g2 * M₀ ^ 2) +
        M₁ * M_g1 * M₀ ^ 2 := by
  set A : ℝ := 1 / (2 * (M₁ ^ 2 + 1))
  have hA_pos : 0 < A := by positivity
  let v : E → ℝ := fun x ↦ -u x - c₀
  let h11 : E → ℝ := fun x ↦ dirFDeriv (b i₀) (dirFDeriv (b i₀) u) x
  let f : E → ℝ := fun x ↦ -((n + 2 : ℕ) : ℝ) * Real.log (-u x) + g x
  let Wfun : E → ℝ := fun x ↦
    2 * Real.log (v x) + (A / 2) * (∑ k : Fin n, (dirFDeriv (b k) u x) ^ 2) + Real.log (h11 x)
  have hu_cd : ContDiffAt ℝ ∞ u x₀ := hu.contDiffAt (hW.mem_nhds (hU_sub hx₀))
  have hg_cd : ContDiffAt ℝ ∞ g x₀ := hg.contDiffAt (hW.mem_nhds (hU_sub hx₀))
  have hv_pos : 0 < v x₀ := by simp only [v]; linarith [hu_lt x₀ hx₀]
  have hneg_u_pos : 0 < -u x₀ := by linarith [hu_lt x₀ hx₀]
  have hh11_val : h11 x₀ = lam i₀ := by
    have := congrFun (congrFun hdiag i₀) i₀
    simpa [h11, hessMat_apply] using this
  have hh11_pos : 0 < h11 x₀ := by rw [hh11_val]; exact hlam_pos i₀
  have hcd_v : ContDiffAt ℝ ∞ v x₀ := hu_cd.neg.sub contDiffAt_const
  have hcd_h11 : ContDiffAt ℝ ∞ h11 x₀ :=
    contDiffAt_dirDeriv_infty (contDiffAt_dirDeriv_infty hu_cd)
  obtain ⟨hcd_W, hd1W, hd2W⟩ := pogorelov_W_derivs (A := A) hu_cd hv_pos b i₀ hlam_pos hdiag
  have hW_max : IsLocalMax Wfun x₀ := by
    have hev_v : ∀ᶠ x in 𝓝 x₀, 0 < v x :=
      hcd_v.continuousAt.eventually (Ioi_mem_nhds hv_pos)
    have hev_h : ∀ᶠ x in 𝓝 x₀, 0 < h11 x :=
      hcd_h11.continuousAt.eventually (Ioi_mem_nhds hh11_pos)
    filter_upwards [hmax_loc, contDiffAt_eventually_nat 2 hu_cd, hev_v, hev_h]
      with x hmx hux hvx hhx
    have hnorm : ∑ k : Fin n, (dirFDeriv (b k) u x) ^ 2 = ‖∇ u x‖ ^ 2 :=
      (norm_sq_gradient_eq_sum_dirDeriv_sq b u x).symm
    have hnorm₀ : ∑ k : Fin n, (dirFDeriv (b k) u x₀) ^ 2 = ‖∇ u x₀‖ ^ 2 :=
      (norm_sq_gradient_eq_sum_dirDeriv_sq b u x₀).symm
    have hinner : h11 x = ⟪fderiv ℝ (∇ u) x (b i₀), b i₀⟫_ℝ :=
      dirDeriv_dirDeriv_eq_inner_hessian hux
    have hinner₀ : h11 x₀ = ⟪fderiv ℝ (∇ u) x₀ (b i₀), b i₀⟫_ℝ :=
      dirDeriv_dirDeriv_eq_inner_hessian (hu_cd.of_le (by norm_num))
    have hexp_eq : ∀ y, 0 < v y → 0 < h11 y →
        Real.exp (2 * Real.log (v y) + (A / 2) * ‖∇ u y‖ ^ 2 + Real.log (h11 y)) =
        (v y) ^ 2 * Real.exp ((A / 2) * ‖∇ u y‖ ^ 2) * h11 y := fun y hvy hhy ↦ by
      rw [Real.exp_add, Real.exp_add, show 2 * Real.log (v y) = Real.log ((v y) ^ 2) by
        rw [Real.log_pow]; norm_num, Real.exp_log (sq_pos_of_pos hvy), Real.exp_log hhy]
    rw [← Real.exp_le_exp]
    simp only [Wfun, hnorm, hnorm₀]
    rw [hexp_eq x hvx hhx, hexp_eq x₀ hv_pos hh11_pos, hinner, hinner₀]
    exact hmx
  have hd1W_zero : ∀ i : Fin n,
      dirFDeriv (b i) h11 x₀ / lam i₀ =
        2 * dirFDeriv (b i) u x₀ / v x₀ - A * dirFDeriv (b i) u x₀ * lam i := fun i ↦ by
    have h0 := dirDeriv_eq_zero_of_isLocalMax hW_max (hcd_W.differentiableAt (by simp)) (b i)
    have h1 := hd1W i
    dsimp only [Wfun, v, h11] at h0 h1 ⊢
    rw [neg_mul, neg_div] at h1
    linarith
  have hpde_log : (fun y ↦ Real.log (fderiv ℝ (∇ u) y).det) =ᶠ[𝓝 x₀] f := by
    filter_upwards [hU.mem_nhds hx₀] with y hy
    have hny : 0 < -u y := by linarith [hu_lt y hy]
    have hpow : 0 < (-u y) ^ (n + 2) := pow_pos hny _
    have hdet_y : (fderiv ℝ (∇ u) y).det = Real.exp (g y) / (-u y) ^ (n + 2) :=
      eq_div_of_mul_eq hpow.ne' (by rw [mul_comm]; exact hpde y hy)
    rw [hdet_y, Real.log_div (Real.exp_pos _).ne' hpow.ne', Real.log_exp, Real.log_pow]
    simp only [f]; ring
  have hdet_pos : 0 < (fderiv ℝ (∇ u) x₀).det := by
    rw [← hessMat_det_eq b (hu_cd.of_le (by norm_num)), hdiag, Matrix.det_diagonal]
    exact Finset.prod_pos fun i _ ↦ hlam_pos i
  have hf_first : ∀ k : Fin n,
      dirFDeriv (b k) f x₀ =
        ((n + 2 : ℕ) : ℝ) * dirFDeriv (b k) u x₀ / (-u x₀) + dirFDeriv (b k) g x₀ := fun k ↦ by
    have hneg_cd : ContDiffAt ℝ ∞ (fun y ↦ -u y) x₀ := hu_cd.neg
    have hlog_cd : ContDiffAt ℝ ∞ (fun y ↦ Real.log (-u y)) x₀ := hneg_cd.log hneg_u_pos.ne'
    have hmul_cd : ContDiffAt ℝ ∞ (fun y ↦ -((n + 2 : ℕ) : ℝ) * Real.log (-u y)) x₀ :=
      contDiffAt_const.mul hlog_cd
    have h1 := dirDeriv_add (v := b k)
      (hmul_cd.differentiableAt (by simp)) (hg_cd.differentiableAt (by simp))
    have h2 := dirDeriv_const_mul (v := b k) (-((n + 2 : ℕ) : ℝ))
      (hlog_cd.differentiableAt (by simp))
    have h3 := dirDeriv_log (v := b k) (hneg_cd.differentiableAt (by simp)) hneg_u_pos.ne'
    dsimp only [f]
    rw [h1, h2, h3, dirDeriv_neg]
    ring
  have hf_second_ge : -M_g2 ≤ dirFDeriv (b i₀) (dirFDeriv (b i₀) f) x₀ := by
    have hev_f : dirFDeriv (b i₀) f =ᶠ[𝓝 x₀]
        fun y ↦ ((n + 2 : ℕ) : ℝ) * (dirFDeriv (b i₀) u y * (-u y)⁻¹) + dirFDeriv (b i₀) g y := by
      have hev_neg : ∀ᶠ y in 𝓝 x₀, 0 < -u y :=
        hu_cd.neg.continuousAt.eventually (Ioi_mem_nhds hneg_u_pos)
      filter_upwards [contDiffAt_eventually_nat 1 hu_cd, contDiffAt_eventually_nat 1 hg_cd,
        hev_neg] with y huy hgy hny
      have hlog_y : ContDiffAt ℝ 1 (fun z ↦ Real.log (-u z)) y := huy.neg.log hny.ne'
      have hmul_y : ContDiffAt ℝ 1 (fun z ↦ -((n + 2 : ℕ) : ℝ) * Real.log (-u z)) y :=
        contDiffAt_const.mul hlog_y
      have h1 := dirDeriv_add (v := b i₀)
        (hmul_y.differentiableAt one_ne_zero) (hgy.differentiableAt one_ne_zero)
      have h2 := dirDeriv_const_mul (v := b i₀) (-((n + 2 : ℕ) : ℝ))
        (hlog_y.differentiableAt one_ne_zero)
      have h3 := dirDeriv_log (v := b i₀) (huy.neg.differentiableAt one_ne_zero) hny.ne'
      dsimp only [f]
      rw [h1, h2, h3, dirDeriv_neg, div_eq_mul_inv]
      ring
    rw [dirDeriv_congr_of_eventuallyEq hev_f]
    have hcd_inv : ContDiffAt ℝ ∞ (fun y ↦ (-u y)⁻¹) x₀ := hu_cd.neg.inv hneg_u_pos.ne'
    have hcd_term : ContDiffAt ℝ ∞
        (fun y ↦ ((n + 2 : ℕ) : ℝ) * (dirFDeriv (b i₀) u y * (-u y)⁻¹)) x₀ :=
      contDiffAt_const.mul ((contDiffAt_dirDeriv_infty hu_cd).mul hcd_inv)
    rw [dirDeriv_add (hcd_term.differentiableAt (by simp))
        ((contDiffAt_dirDeriv_infty hg_cd).differentiableAt (by simp)),
      dirDeriv_const_mul _ (((contDiffAt_dirDeriv_infty hu_cd).differentiableAt (by simp)).fun_mul
        (hcd_inv.differentiableAt (by simp))),
      dirDeriv_mul ((contDiffAt_dirDeriv_infty hu_cd).differentiableAt (by simp))
        (hcd_inv.differentiableAt (by simp)),
      dirDeriv_inv (hu_cd.neg.differentiableAt (by simp)) hneg_u_pos.ne', dirDeriv_neg]
    have hu2_i0 : dirFDeriv (b i₀) (dirFDeriv (b i₀) u) x₀ = lam i₀ := hh11_val
    rw [hu2_i0]
    have hpos_part : 0 ≤ ((n + 2 : ℕ) : ℝ) * (lam i₀ * (-u x₀)⁻¹ +
        dirFDeriv (b i₀) u x₀ * (- -dirFDeriv (b i₀) u x₀ / (-u x₀) ^ 2)) := by
      have hlam_i0 := hlam_pos i₀
      have heq : lam i₀ * (-u x₀)⁻¹ +
          dirFDeriv (b i₀) u x₀ * (- -dirFDeriv (b i₀) u x₀ / (-u x₀) ^ 2) =
          lam i₀ * (-u x₀)⁻¹ + (dirFDeriv (b i₀) u x₀) ^ 2 / (-u x₀) ^ 2 := by ring
      rw [heq]; positivity
    have hg2 : -M_g2 ≤ dirFDeriv (b i₀) (dirFDeriv (b i₀) g) x₀ := by
      have habs := abs_dirDeriv_dirDeriv_le (v := b i₀) (w := b i₀) (hg_cd.of_le (by norm_num))
      rw [b.orthonormal.1 i₀, mul_one, mul_one] at habs
      exact (abs_le.mp (habs.trans (hbd_g2 x₀ hx₀))).1
    linarith
  have hma1 : ∀ k : Fin n,
      ∑ i : Fin n, (lam i)⁻¹ * dirFDeriv (b i) (dirFDeriv (b i) (dirFDeriv (b k) u)) x₀ =
        dirFDeriv (b k) f x₀ := fun k ↦ by
    have h1 := mongeAmpere_first_deriv b (hu_cd.of_le (by norm_num)) hdet_pos hpde_log (b k)
    have hinv : (hessMat b u x₀)⁻¹ = Matrix.diagonal (fun i ↦ (lam i)⁻¹) := by
      rw [hdiag]
      exact Matrix.inv_eq_right_inv (by
        ext i j
        simp only [Matrix.mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
        split_ifs with hij
        · subst hij; exact mul_inv_cancel₀ (hlam_pos i).ne'
        · simp)
    rw [hinv] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true]
    congr 1
    have hcomm1 : (fun y ↦ dirFDeriv (b i) (dirFDeriv (b k) u) y) =ᶠ[𝓝 x₀]
        (fun y ↦ dirFDeriv (b k) (dirFDeriv (b i) u) y) :=
      (contDiffAt_eventually_nat 2 hu_cd).mono fun y hy ↦ dirDeriv_comm hy
    rw [dirDeriv_congr_of_eventuallyEq hcomm1,
      dirDeriv_comm ((contDiffAt_dirDeriv_infty hu_cd).of_le (by norm_num))]
  have hma2 :
      ∑ i : Fin n, (lam i)⁻¹ * dirFDeriv (b i) (dirFDeriv (b i) h11) x₀ =
        dirFDeriv (b i₀) (dirFDeriv (b i₀) f) x₀ +
          ∑ i : Fin n, ∑ j : Fin n, (lam i)⁻¹ * (lam j)⁻¹ *
            (dirFDeriv (b i₀) (dirFDeriv (b i) (dirFDeriv (b j) u)) x₀) ^ 2 := by
    have h2 := mongeAmpere_second_deriv_diag b (hu_cd.of_le (by norm_num)) hlam_pos hdiag
      hpde_log (b i₀) (b i₀)
    have hcomm_lhs : ∀ i : Fin n,
        dirFDeriv (b i) (dirFDeriv (b i) h11) x₀ =
        dirFDeriv (b i₀) (dirFDeriv (b i₀) (dirFDeriv (b i) (dirFDeriv (b i) u))) x₀ := fun i ↦ by
      have hstep1 : dirFDeriv (b i) h11 =ᶠ[𝓝 x₀]
          fun y ↦ dirFDeriv (b i₀) (dirFDeriv (b i) (dirFDeriv (b i₀) u)) y :=
        (contDiffAt_eventually_nat 3 hu_cd).mono fun y hy ↦
          dirDeriv_comm (contDiffAt_dirDeriv (r := 2) (hy.of_le (by norm_num)))
      have hstep2 : (fun y ↦ dirFDeriv (b i) (dirFDeriv (b i₀) u) y) =ᶠ[𝓝 x₀]
          (fun y ↦ dirFDeriv (b i₀) (dirFDeriv (b i) u) y) :=
        (contDiffAt_eventually_nat 2 hu_cd).mono fun y hy ↦ dirDeriv_comm hy
      have hstep3 : dirFDeriv (b i) h11 =ᶠ[𝓝 x₀]
          fun y ↦ dirFDeriv (b i₀) (dirFDeriv (b i₀) (dirFDeriv (b i) u)) y :=
        hstep1.trans (hstep2.eventually_nhds.mono fun y hy ↦ dirDeriv_congr_of_eventuallyEq hy)
      rw [dirDeriv_congr_of_eventuallyEq hstep3,
        dirDeriv_comm ((contDiffAt_dirDeriv_infty (contDiffAt_dirDeriv_infty hu_cd)).of_le
          (by norm_num))]
      have hstep4 : (fun y ↦ dirFDeriv (b i) (dirFDeriv (b i₀) (dirFDeriv (b i) u)) y) =ᶠ[𝓝 x₀]
          (fun y ↦ dirFDeriv (b i₀) (dirFDeriv (b i) (dirFDeriv (b i) u)) y) :=
        (contDiffAt_eventually_nat 3 hu_cd).mono fun y hy ↦
          dirDeriv_comm (contDiffAt_dirDeriv (r := 2) (hy.of_le (by norm_num)))
      exact dirDeriv_congr_of_eventuallyEq hstep4
    simp_rw [hcomm_lhs]
    rw [h2]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hsumW_nonpos : ∑ i : Fin n, (lam i)⁻¹ * dirFDeriv (b i) (dirFDeriv (b i) Wfun) x₀ ≤ 0 :=
    Finset.sum_nonpos fun i _ ↦
      mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr (hlam_pos i)).le
        (dirDeriv_dirDeriv_nonpos_of_isLocalMax hW_max (hcd_W.of_le (by norm_num)) (b i))
  have hsum_expand :
      ∑ i : Fin n, (lam i)⁻¹ * dirFDeriv (b i) (dirFDeriv (b i) Wfun) x₀ =
        -(2 * (n : ℝ)) / v x₀ -
          (2 / (v x₀) ^ 2) * (∑ i : Fin n, (lam i)⁻¹ * (dirFDeriv (b i) u x₀) ^ 2) +
          A * (∑ i : Fin n, lam i) +
          A * (∑ k : Fin n, dirFDeriv (b k) u x₀ * dirFDeriv (b k) f x₀) +
          dirFDeriv (b i₀) (dirFDeriv (b i₀) f) x₀ / lam i₀ +
          ((lam i₀)⁻¹ * ∑ i : Fin n, ∑ j : Fin n, (lam i)⁻¹ * (lam j)⁻¹ *
            (dirFDeriv (b i₀) (dirFDeriv (b i) (dirFDeriv (b j) u)) x₀) ^ 2 -
          ∑ i : Fin n, (lam i)⁻¹ * (dirFDeriv (b i) h11 x₀ / lam i₀) ^ 2) := by
    have hsplit_i : ∀ i : Fin n,
        (lam i)⁻¹ * dirFDeriv (b i) (dirFDeriv (b i) Wfun) x₀ =
          (-2 / v x₀) +
          (-(2 / (v x₀) ^ 2) * ((lam i)⁻¹ * (dirFDeriv (b i) u x₀) ^ 2)) +
          A * lam i +
          A * (∑ k : Fin n, dirFDeriv (b k) u x₀ *
            ((lam i)⁻¹ * dirFDeriv (b i) (dirFDeriv (b i) (dirFDeriv (b k) u)) x₀)) +
          (lam i₀)⁻¹ * ((lam i)⁻¹ * dirFDeriv (b i) (dirFDeriv (b i) h11) x₀) +
          (-((lam i)⁻¹ * (dirFDeriv (b i) h11 x₀ / lam i₀) ^ 2)) := fun i ↦ by
      rw [hd2W i]
      have hli : lam i ≠ 0 := (hlam_pos i).ne'
      have hsumk : (lam i)⁻¹ * (A * ∑ k : Fin n, dirFDeriv (b k) u x₀ *
            dirFDeriv (b i) (dirFDeriv (b i) (dirFDeriv (b k) u)) x₀) =
          A * ∑ k : Fin n, dirFDeriv (b k) u x₀ *
            ((lam i)⁻¹ * dirFDeriv (b i) (dirFDeriv (b i) (dirFDeriv (b k) u)) x₀) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      have hrest : (lam i)⁻¹ * (-2 * lam i / v x₀ -
            2 * (dirFDeriv (b i) u x₀) ^ 2 / (v x₀) ^ 2 + A * (lam i) ^ 2) =
          -2 / v x₀ + -(2 / (v x₀) ^ 2) * ((lam i)⁻¹ * (dirFDeriv (b i) u x₀) ^ 2) +
            A * lam i := by
        field_simp [hli, hv_pos.ne']
        ring
      have hlast : (lam i)⁻¹ * (dirFDeriv (b i) (dirFDeriv (b i) h11) x₀ / lam i₀ -
            (dirFDeriv (b i) h11 x₀) ^ 2 / (lam i₀) ^ 2) =
          (lam i₀)⁻¹ * ((lam i)⁻¹ * dirFDeriv (b i) (dirFDeriv (b i) h11) x₀) +
            -((lam i)⁻¹ * (dirFDeriv (b i) h11 x₀ / lam i₀) ^ 2) := by ring
      calc (lam i)⁻¹ * (-2 * lam i / v x₀ - 2 * (dirFDeriv (b i) u x₀) ^ 2 / (v x₀) ^ 2 +
              A * (lam i) ^ 2 +
              A * (∑ k : Fin n, dirFDeriv (b k) u x₀ *
                dirFDeriv (b i) (dirFDeriv (b i) (dirFDeriv (b k) u)) x₀) +
              dirFDeriv (b i) (dirFDeriv (b i) h11) x₀ / lam i₀ -
              (dirFDeriv (b i) h11 x₀) ^ 2 / (lam i₀) ^ 2)
          = (lam i)⁻¹ * (-2 * lam i / v x₀ - 2 * (dirFDeriv (b i) u x₀) ^ 2 / (v x₀) ^ 2 +
              A * (lam i) ^ 2) +
            (lam i)⁻¹ * (A * ∑ k : Fin n, dirFDeriv (b k) u x₀ *
              dirFDeriv (b i) (dirFDeriv (b i) (dirFDeriv (b k) u)) x₀) +
            (lam i)⁻¹ * (dirFDeriv (b i) (dirFDeriv (b i) h11) x₀ / lam i₀ -
              (dirFDeriv (b i) h11 x₀) ^ 2 / (lam i₀) ^ 2) := by ring
        _ = _ := by rw [hrest, hsumk, hlast]; ring
    rw [Finset.sum_congr rfl fun i _ ↦ hsplit_i i]
    simp_rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]
    have hc1 : ∑ _i : Fin n, -2 / v x₀ = -(2 * (n : ℝ)) / v x₀ := by
      simp [Finset.sum_const, nsmul_eq_mul]; ring
    have hc2 : ∑ i : Fin n, ∑ k : Fin n, dirFDeriv (b k) u x₀ *
          ((lam i)⁻¹ * dirFDeriv (b i) (dirFDeriv (b i) (dirFDeriv (b k) u)) x₀) =
        ∑ k : Fin n, dirFDeriv (b k) u x₀ * dirFDeriv (b k) f x₀ := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [← Finset.mul_sum, hma1 k]
    rw [hc1, hc2, hma2]
    ring
  have hcancel :
      ∑ i ∈ Finset.univ.erase i₀, (lam i)⁻¹ * (dirFDeriv (b i) h11 x₀ / lam i₀) ^ 2 ≤
        (lam i₀)⁻¹ * ∑ i : Fin n, ∑ j : Fin n, (lam i)⁻¹ * (lam j)⁻¹ *
          (dirFDeriv (b i₀) (dirFDeriv (b i) (dirFDeriv (b j) u)) x₀) ^ 2 -
        ∑ i : Fin n, (lam i)⁻¹ * (dirFDeriv (b i) h11 x₀ / lam i₀) ^ 2 := by
    have hsym3 : ∀ i : Fin n,
        dirFDeriv (b i₀) (dirFDeriv (b i) (dirFDeriv (b i₀) u)) x₀ = dirFDeriv (b i) h11 x₀ ∧
        dirFDeriv (b i₀) (dirFDeriv (b i₀) (dirFDeriv (b i) u)) x₀ = dirFDeriv (b i) h11 x₀ :=
      fun i ↦ by
        have h1 : dirFDeriv (b i₀) (dirFDeriv (b i) (dirFDeriv (b i₀) u)) x₀ =
            dirFDeriv (b i) h11 x₀ :=
          dirDeriv_comm (v := b i₀) (w := b i) (f := dirFDeriv (b i₀) u)
            ((contDiffAt_dirDeriv_infty hu_cd).of_le (by norm_num))
        have hev : (fun y ↦ dirFDeriv (b i₀) (dirFDeriv (b i) u) y) =ᶠ[𝓝 x₀]
            (fun y ↦ dirFDeriv (b i) (dirFDeriv (b i₀) u) y) :=
          (contDiffAt_eventually_nat 2 hu_cd).mono fun y hy ↦ dirDeriv_comm hy
        exact ⟨h1, (dirDeriv_congr_of_eventuallyEq hev).trans h1⟩
    have hrow_i0 :
        ∑ j : Fin n, (lam i₀)⁻¹ * (lam j)⁻¹ *
          (dirFDeriv (b i₀) (dirFDeriv (b i₀) (dirFDeriv (b j) u)) x₀) ^ 2 =
        (lam i₀)⁻¹ * (lam i₀)⁻¹ * (dirFDeriv (b i₀) h11 x₀) ^ 2 +
          ∑ j ∈ Finset.univ.erase i₀, (lam i₀)⁻¹ * (lam j)⁻¹ * (dirFDeriv (b j) h11 x₀) ^ 2 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      exact congrArg₂ (· + ·) (by rw [(hsym3 i₀).2])
        (Finset.sum_congr rfl fun j _ ↦ by rw [(hsym3 j).2])
    have hcol_i0 :
        ∑ i ∈ Finset.univ.erase i₀, (lam i)⁻¹ * (lam i₀)⁻¹ *
          (dirFDeriv (b i₀) (dirFDeriv (b i) (dirFDeriv (b i₀) u)) x₀) ^ 2 ≤
        ∑ i ∈ Finset.univ.erase i₀, ∑ j : Fin n, (lam i)⁻¹ * (lam j)⁻¹ *
          (dirFDeriv (b i₀) (dirFDeriv (b i) (dirFDeriv (b j) u)) x₀) ^ 2 :=
      Finset.sum_le_sum fun i _ ↦
        Finset.single_le_sum
          (f := fun j ↦ (lam i)⁻¹ * (lam j)⁻¹ *
            (dirFDeriv (b i₀) (dirFDeriv (b i) (dirFDeriv (b j) u)) x₀) ^ 2)
          (fun j _ ↦ by have := hlam_pos i; have := hlam_pos j; positivity)
          (Finset.mem_univ i₀)
    have hdbl :
        (lam i₀)⁻¹ * (lam i₀)⁻¹ * (dirFDeriv (b i₀) h11 x₀) ^ 2 +
          2 * ∑ i ∈ Finset.univ.erase i₀, (lam i₀)⁻¹ * (lam i)⁻¹ * (dirFDeriv (b i) h11 x₀) ^ 2 ≤
        ∑ i : Fin n, ∑ j : Fin n, (lam i)⁻¹ * (lam j)⁻¹ *
          (dirFDeriv (b i₀) (dirFDeriv (b i) (dirFDeriv (b j) u)) x₀) ^ 2 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hrow_i0]
      have hcol_eq :
          ∑ i ∈ Finset.univ.erase i₀, (lam i)⁻¹ * (lam i₀)⁻¹ *
            (dirFDeriv (b i₀) (dirFDeriv (b i) (dirFDeriv (b i₀) u)) x₀) ^ 2 =
          ∑ i ∈ Finset.univ.erase i₀, (lam i₀)⁻¹ * (lam i)⁻¹ * (dirFDeriv (b i) h11 x₀) ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦ by rw [(hsym3 i).1]; ring
      linarith
    have hsub_split :
        ∑ i : Fin n, (lam i)⁻¹ * (dirFDeriv (b i) h11 x₀ / lam i₀) ^ 2 =
        (lam i₀)⁻¹ * ((lam i₀)⁻¹ * (lam i₀)⁻¹ * (dirFDeriv (b i₀) h11 x₀) ^ 2) +
          ∑ i ∈ Finset.univ.erase i₀, (lam i)⁻¹ * (dirFDeriv (b i) h11 x₀ / lam i₀) ^ 2 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      congr 1; ring
    have hmul := mul_le_mul_of_nonneg_left hdbl (inv_pos.mpr (hlam_pos i₀)).le
    have hmul_eq :
        (lam i₀)⁻¹ * ((lam i₀)⁻¹ * (lam i₀)⁻¹ * (dirFDeriv (b i₀) h11 x₀) ^ 2 +
          2 * ∑ i ∈ Finset.univ.erase i₀, (lam i₀)⁻¹ * (lam i)⁻¹ * (dirFDeriv (b i) h11 x₀) ^ 2) =
        (lam i₀)⁻¹ * ((lam i₀)⁻¹ * (lam i₀)⁻¹ * (dirFDeriv (b i₀) h11 x₀) ^ 2) +
          2 * ∑ i ∈ Finset.univ.erase i₀, (lam i)⁻¹ * (dirFDeriv (b i) h11 x₀ / lam i₀) ^ 2 := by
      rw [mul_add]
      congr 1
      rw [← mul_assoc, mul_comm (lam i₀)⁻¹ 2, mul_assoc]
      congr 1
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hmul_eq] at hmul
    rw [hsub_split]
    linarith
  have hu1_sq : ∀ i : Fin n, (dirFDeriv (b i) u x₀) ^ 2 ≤ M₁ ^ 2 := fun i ↦ by
    have h1 : (dirFDeriv (b i) u x₀) ^ 2 ≤ ‖∇ u x₀‖ ^ 2 := by
      rw [norm_sq_gradient_eq_sum_dirDeriv_sq b u x₀]
      exact Finset.single_le_sum (f := fun k ↦ (dirFDeriv (b k) u x₀) ^ 2)
        (fun k _ ↦ sq_nonneg _) (Finset.mem_univ i)
    have h2 : ‖∇ u x₀‖ ^ 2 ≤ M₁ ^ 2 := by
      have := hbd₁ x₀ hx₀; nlinarith [norm_nonneg (∇ u x₀)]
    linarith
  have hoff_diag :
      0 ≤ ∑ i ∈ Finset.univ.erase i₀,
        ((lam i)⁻¹ * (dirFDeriv (b i) h11 x₀ / lam i₀) ^ 2 -
          (2 / (v x₀) ^ 2) * ((lam i)⁻¹ * (dirFDeriv (b i) u x₀) ^ 2) + A * lam i) := by
    refine Finset.sum_nonneg fun i _ ↦ ?_
    rw [hd1W_zero i]
    have hli : 0 < lam i := hlam_pos i
    have hsq2 : 2 * (dirFDeriv (b i) u x₀ / v x₀) ^ 2 - (A * dirFDeriv (b i) u x₀ * lam i) ^ 2 ≤
        (2 * dirFDeriv (b i) u x₀ / v x₀ - A * dirFDeriv (b i) u x₀ * lam i) ^ 2 := by
      have h := sq_nonneg (dirFDeriv (b i) u x₀ / v x₀ - A * dirFDeriv (b i) u x₀ * lam i)
      have heq : 2 * dirFDeriv (b i) u x₀ / v x₀ = 2 * (dirFDeriv (b i) u x₀ / v x₀) := by ring
      rw [heq]
      nlinarith
    have h1 := mul_le_mul_of_nonneg_left hsq2 (inv_pos.mpr hli).le
    have h2 : (lam i)⁻¹ * (2 * (dirFDeriv (b i) u x₀ / v x₀) ^ 2 -
          (A * dirFDeriv (b i) u x₀ * lam i) ^ 2) =
        (2 / (v x₀) ^ 2) * ((lam i)⁻¹ * (dirFDeriv (b i) u x₀) ^ 2) -
          A ^ 2 * (dirFDeriv (b i) u x₀) ^ 2 * lam i := by
      field_simp [hli.ne']
    have hA_u : A * (dirFDeriv (b i) u x₀) ^ 2 ≤ 1 / 2 := by
      calc A * (dirFDeriv (b i) u x₀) ^ 2
          ≤ A * M₁ ^ 2 := mul_le_mul_of_nonneg_left (hu1_sq i) hA_pos.le
        _ ≤ A * (M₁ ^ 2 + 1) := by nlinarith
        _ = 1 / 2 := by simp only [A]; field_simp
    have hA_rem : 0 ≤ A * lam i - A ^ 2 * (dirFDeriv (b i) u x₀) ^ 2 * lam i := by
      have hfac : A * lam i - A ^ 2 * (dirFDeriv (b i) u x₀) ^ 2 * lam i =
          A * lam i * (1 - A * (dirFDeriv (b i) u x₀) ^ 2) := by ring
      rw [hfac]
      exact mul_nonneg (mul_nonneg hA_pos.le hli.le) (by linarith)
    linarith
  have hgrad_fg :
      -A * M₁ * M_g1 ≤ A * ∑ k : Fin n, dirFDeriv (b k) u x₀ * dirFDeriv (b k) f x₀ := by
    have hsum_f : ∑ k : Fin n, dirFDeriv (b k) u x₀ * dirFDeriv (b k) f x₀ =
        ((n + 2 : ℕ) : ℝ) / (-u x₀) * (∑ k : Fin n, (dirFDeriv (b k) u x₀) ^ 2) +
          ⟪∇ u x₀, ∇ g x₀⟫_ℝ := by
      simp_rw [hf_first, mul_add, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      · exact (inner_gradient_eq_sum_dirDeriv b u g x₀).symm
    have hpos_f : 0 ≤ ((n + 2 : ℕ) : ℝ) / (-u x₀) * ∑ k : Fin n, (dirFDeriv (b k) u x₀) ^ 2 :=
      mul_nonneg (div_nonneg (Nat.cast_nonneg _) hneg_u_pos.le)
        (Finset.sum_nonneg fun k _ ↦ sq_nonneg _)
    have hcs : -M₁ * M_g1 ≤ ⟪∇ u x₀, ∇ g x₀⟫_ℝ := by
      have h1 : |⟪∇ u x₀, ∇ g x₀⟫_ℝ| ≤ ‖∇ u x₀‖ * ‖∇ g x₀‖ := abs_real_inner_le_norm _ _
      rw [norm_gradient_eq_norm_fderiv g x₀] at h1
      have h2 : ‖∇ u x₀‖ * ‖fderiv ℝ g x₀‖ ≤ M₁ * M_g1 :=
        mul_le_mul (hbd₁ x₀ hx₀) (hbd_g1 x₀ hx₀) (norm_nonneg _) hM₁
      linarith [(abs_le.mp (h1.trans h2)).1]
    have h4 : -M₁ * M_g1 ≤ ∑ k : Fin n, dirFDeriv (b k) u x₀ * dirFDeriv (b k) f x₀ := by linarith
    have h5 := mul_le_mul_of_nonneg_left h4 hA_pos.le
    linarith
  have hcomb :
      0 ≥ -(2 * (n : ℝ)) / v x₀ - (2 / (v x₀) ^ 2) * (lam i₀)⁻¹ * (dirFDeriv (b i₀) u x₀) ^ 2 +
        A * lam i₀ - A * M₁ * M_g1 - M_g2 / lam i₀ := by
    have hsplit_u :
        ∑ i : Fin n, (lam i)⁻¹ * (dirFDeriv (b i) u x₀) ^ 2 =
        (lam i₀)⁻¹ * (dirFDeriv (b i₀) u x₀) ^ 2 +
          ∑ i ∈ Finset.univ.erase i₀, (lam i)⁻¹ * (dirFDeriv (b i) u x₀) ^ 2 :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ i₀)).symm
    have hsplit_lam : ∑ i : Fin n, lam i = lam i₀ + ∑ i ∈ Finset.univ.erase i₀, lam i :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ i₀)).symm
    have hoff_eq :
        ∑ i ∈ Finset.univ.erase i₀,
          ((lam i)⁻¹ * (dirFDeriv (b i) h11 x₀ / lam i₀) ^ 2 -
            (2 / (v x₀) ^ 2) * ((lam i)⁻¹ * (dirFDeriv (b i) u x₀) ^ 2) + A * lam i) =
        (∑ i ∈ Finset.univ.erase i₀, (lam i)⁻¹ * (dirFDeriv (b i) h11 x₀ / lam i₀) ^ 2) -
          (2 / (v x₀) ^ 2) *
            (∑ i ∈ Finset.univ.erase i₀, (lam i)⁻¹ * (dirFDeriv (b i) u x₀) ^ 2) +
          A * (∑ i ∈ Finset.univ.erase i₀, lam i) := by
      simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hg2_div : -(M_g2 / lam i₀) ≤ dirFDeriv (b i₀) (dirFDeriv (b i₀) f) x₀ / lam i₀ := by
      rw [← neg_div]
      exact div_le_div_of_nonneg_right hf_second_ge (hlam_pos i₀).le
    have hmul_assoc : 2 / (v x₀) ^ 2 * ((lam i₀)⁻¹ * (dirFDeriv (b i₀) u x₀) ^ 2) =
        2 / (v x₀) ^ 2 * (lam i₀)⁻¹ * (dirFDeriv (b i₀) u x₀) ^ 2 := by ring
    rw [hsum_expand, hsplit_u, hsplit_lam, mul_add, mul_add, hmul_assoc] at hsumW_nonpos
    rw [hoff_eq] at hoff_diag
    linarith
  exact pogorelov_algebra_at_max hv_pos (hbd₀ x₀ hx₀) hM₁ hMg1 hMg2 hlam_pos rfl hu1_sq hcomb

/-- **Interior Pogorelov `C²` a priori estimate for the Cheng–Yau Monge–Ampère equation.**
Let `1 ≤ n`, let `W, U ⊆ ℝⁿ` be open with `U` bounded and `closure U ⊆ W`, and let `u, g ∈ C^∞(W)`
satisfy `u < -c₀` on `U`, `u = -c₀` on `frontier U`, `D² u > 0` on `U`, and
`(-u) ^ (n + 2) * det (D² u) = exp g` on `U`. Then on `U`,
`(-u x - c₀) ^ 2 * ⟪D² u(x) w, w⟫ ≤ pogorelovConst n M₀ M₁ M_g1 M_g2 * ‖w‖ ^ 2`. -/
theorem pogorelov_hessian_bound_of_chengYauPDE (hn : 1 ≤ n)
    {W U : Set E} (hW : IsOpen W) (hU : IsOpen U) (hU_bdd : Bornology.IsBounded U)
    (hU_cl : closure U ⊆ W)
    {u g : E → ℝ} (hu : ContDiffOn ℝ ∞ u W) (hg : ContDiffOn ℝ ∞ g W)
    {c₀ M₀ M₁ M_g1 M_g2 : ℝ} (hc₀ : 0 ≤ c₀) (_hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (hMg1 : 0 ≤ M_g1) (hMg2 : 0 ≤ M_g2)
    (hu_lt : ∀ x ∈ U, u x < -c₀) (hu_fr : ∀ x ∈ frontier U, u x = -c₀)
    (hpd : ∀ x ∈ U, ∀ w : E, w ≠ 0 → 0 < ⟪fderiv ℝ (∇ u) x w, w⟫_ℝ)
    (hpde : ∀ x ∈ U, (-u x) ^ (n + 2) * (fderiv ℝ (∇ u) x).det = Real.exp (g x))
    (hbd₀ : ∀ x ∈ U, -u x - c₀ ≤ M₀)
    (hbd₁ : ∀ x ∈ U, ‖∇ u x‖ ≤ M₁)
    (hbd_g1 : ∀ x ∈ U, ‖fderiv ℝ g x‖ ≤ M_g1)
    (hbd_g2 : ∀ x ∈ U, ‖iteratedFDeriv ℝ 2 g x‖ ≤ M_g2) :
    ∀ x ∈ U, ∀ w : E,
      (-u x - c₀) ^ 2 * ⟪fderiv ℝ (∇ u) x w, w⟫_ℝ ≤
        pogorelovConst n M₀ M₁ M_g1 M_g2 * ‖w‖ ^ 2 := by
  intro x hx w
  by_cases hw : w = 0
  · subst hw; simp
  set A : ℝ := 1 / (2 * (M₁ ^ 2 + 1))
  have hA_pos : 0 < A := by positivity
  let Φ : E × E → ℝ := fun p ↦
    (-u p.1 - c₀) ^ 2 * Real.exp ((A / 2) * ‖∇ u p.1‖ ^ 2) *
      ⟪fderiv ℝ (∇ u) p.1 p.2, p.2⟫_ℝ
  have hgrad_cd : ContDiffOn ℝ ∞ (∇ u) W :=
    (InnerProductSpace.toDual ℝ E).symm.contDiff.comp_contDiffOn (hu.fderiv_of_isOpen hW (by simp))
  have hhess_cont : ContinuousOn (fderiv ℝ (∇ u)) (closure U) :=
    (hgrad_cd.continuousOn_fderiv_of_isOpen hW (by simp)).mono hU_cl
  have hΦ_cont : ContinuousOn Φ (closure U ×ˢ sphere (0 : E) 1) := by
    have h1 : ContinuousOn (fun p : E × E ↦ (-u p.1 - c₀) ^ 2) (closure U ×ˢ sphere (0 : E) 1) :=
      (((hu.continuousOn.mono hU_cl).comp continuousOn_fst mapsTo_fst_prod).neg.sub
        continuousOn_const).pow 2
    have h2 : ContinuousOn (fun p : E × E ↦ Real.exp ((A / 2) * ‖∇ u p.1‖ ^ 2))
        (closure U ×ˢ sphere (0 : E) 1) :=
      Real.continuous_exp.comp_continuousOn (continuousOn_const.mul
        ((((hgrad_cd.continuousOn.mono hU_cl).comp continuousOn_fst mapsTo_fst_prod).norm).pow 2))
    have h3 : ContinuousOn (fun p : E × E ↦ ⟪fderiv ℝ (∇ u) p.1 p.2, p.2⟫_ℝ)
        (closure U ×ˢ sphere (0 : E) 1) :=
      ((hhess_cont.comp continuousOn_fst mapsTo_fst_prod).clm_apply continuousOn_snd).inner
        continuousOn_snd
    exact (h1.mul h2).mul h3
  have hK_comp : IsCompact (closure U ×ˢ sphere (0 : E) 1) :=
    hU_bdd.isCompact_closure.prod (isCompact_sphere 0 1)
  let e_w : E := ‖w‖⁻¹ • w
  have he_w : e_w ∈ sphere (0 : E) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
  have hK_ne : (closure U ×ˢ sphere (0 : E) 1).Nonempty := ⟨(x, e_w), subset_closure hx, he_w⟩
  obtain ⟨⟨x₀, e₀⟩, hp_mem, hmax⟩ := hK_comp.exists_isMaxOn hK_ne hΦ_cont
  have hΦ_x_pos : 0 < Φ (x, e_w) := by
    have hvx : 0 < -u x - c₀ := by linarith [hu_lt x hx]
    have hhe : 0 < ⟪fderiv ℝ (∇ u) x e_w, e_w⟫_ℝ :=
      hpd x hx e_w (fun h0 ↦ by have := mem_sphere_zero_iff_norm.mp he_w; simp [h0] at this)
    exact mul_pos (mul_pos (sq_pos_of_pos hvx) (Real.exp_pos _)) hhe
  have hΦ_max_pos : 0 < Φ (x₀, e₀) := hΦ_x_pos.trans_le (hmax ⟨subset_closure hx, he_w⟩)
  have hx₀ : x₀ ∈ U := by
    by_contra hx_not
    have hfr : x₀ ∈ frontier U := ⟨hp_mem.1, by rwa [hU.interior_eq]⟩
    have h0 : Φ (x₀, e₀) = 0 := by simp [Φ, hu_fr x₀ hfr]
    linarith
  have hu_cd₀ : ContDiffAt ℝ ∞ u x₀ := hu.contDiffAt (hW.mem_nhds (hU_cl (subset_closure hx₀)))
  have hSym₀ : (fderiv ℝ (∇ u) x₀).toLinearMap.IsSymmetric :=
    isSymmetric_of_hasFDerivAt_gradient
      ((contDiffAt_eventually_nat 1 hu_cd₀).mono fun y hy ↦ hy.differentiableAt one_ne_zero)
      (((hgrad_cd.differentiableOn (by simp) x₀ (hU_cl (subset_closure hx₀))).differentiableAt
        (hW.mem_nhds (hU_cl (subset_closure hx₀)))).hasFDerivAt)
  have hHerm₀ : (coordMatrix (fderiv ℝ (∇ u) x₀)).IsHermitian :=
    (coordMatrix_isHermitian_iff _).mpr hSym₀
  let b : OrthonormalBasis (Fin n) ℝ E := hHerm₀.eigenvectorBasis
  let lam : Fin n → ℝ := hHerm₀.eigenvalues
  have hHb : ∀ i : Fin n, fderiv ℝ (∇ u) x₀ (b i) = lam i • b i := fun i ↦ by
    apply WithLp.ofLp_injective 2
    ext j
    have h1 := congrFun (hHerm₀.mulVec_eigenvectorBasis i) j
    have h2 := coordMatrix_mulVec (fderiv ℝ (∇ u) x₀) (b i) j
    simpa [b, lam] using h2.symm.trans h1
  have hlam_pos : ∀ i : Fin n, 0 < lam i := fun i ↦ by
    have h1 : ⟪fderiv ℝ (∇ u) x₀ (b i), b i⟫_ℝ = lam i := by
      rw [hHb i, real_inner_smul_left, real_inner_self_eq_norm_sq, b.orthonormal.1 i]; ring
    rw [← h1]
    exact hpd x₀ hx₀ (b i) (fun h0 ↦ by have := b.orthonormal.1 i; simp [h0] at this)
  have hdiag : hessMat b u x₀ = Matrix.diagonal lam := by
    ext i j
    rw [hessMat_apply, dirDeriv_dirDeriv_eq_inner_hessian (hu_cd₀.of_le (by norm_num)),
      hHb i, real_inner_smul_left, orthonormal_iff_ite.mp b.orthonormal i j,
      Matrix.diagonal_apply]
    split_ifs <;> ring
  have hfin_ne : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨i₀, -, hi₀_max⟩ := Finset.exists_max_image Finset.univ lam hfin_ne
  have he_i0 : b i₀ ∈ sphere (0 : E) 1 := by
    rw [mem_sphere_zero_iff_norm]; exact b.orthonormal.1 i₀
  have hquad_le : ⟪fderiv ℝ (∇ u) x₀ e₀, e₀⟫_ℝ ≤ lam i₀ := by
    have hq : ⟪fderiv ℝ (∇ u) x₀ e₀, e₀⟫_ℝ = ∑ i : Fin n, lam i * ⟪b i, e₀⟫_ℝ ^ 2 := by
      calc ⟪fderiv ℝ (∇ u) x₀ e₀, e₀⟫_ℝ
          = ⟪fderiv ℝ (∇ u) x₀ (∑ i : Fin n, ⟪b i, e₀⟫_ℝ • b i), e₀⟫_ℝ := by rw [b.sum_repr']
        _ = ∑ i : Fin n, lam i * ⟪b i, e₀⟫_ℝ ^ 2 := by
            rw [map_sum, sum_inner]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [map_smul, real_inner_smul_left, hHb i, real_inner_smul_left]
            ring
    have hne : ∑ i : Fin n, ⟪b i, e₀⟫_ℝ ^ 2 = 1 := by
      have h1 := b.sum_sq_norm_inner_right e₀
      have h2 : ‖e₀‖ = 1 := mem_sphere_zero_iff_norm.mp hp_mem.2
      simpa [Real.norm_eq_abs, sq_abs, h2] using h1
    rw [hq]
    calc ∑ i : Fin n, lam i * ⟪b i, e₀⟫_ℝ ^ 2
        ≤ ∑ i : Fin n, lam i₀ * ⟪b i, e₀⟫_ℝ ^ 2 :=
          Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_right (hi₀_max i (Finset.mem_univ i)) (sq_nonneg _)
      _ = lam i₀ * ∑ i : Fin n, ⟪b i, e₀⟫_ℝ ^ 2 := (Finset.mul_sum ..).symm
      _ = lam i₀ := by rw [hne, mul_one]
  have hΦ_le_i0 : Φ (x₀, e₀) ≤ Φ (x₀, b i₀) := by
    have hinner_i0 : ⟪fderiv ℝ (∇ u) x₀ (b i₀), b i₀⟫_ℝ = lam i₀ := by
      rw [hHb i₀, real_inner_smul_left, real_inner_self_eq_norm_sq, b.orthonormal.1 i₀]; ring
    simp only [Φ, hinner_i0]
    exact mul_le_mul_of_nonneg_left hquad_le (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
  have hmax_i0 : ∀ p ∈ closure U ×ˢ sphere (0 : E) 1, Φ p ≤ Φ (x₀, b i₀) :=
    fun p hp ↦ (hmax hp).trans hΦ_le_i0
  have hmax_loc : IsLocalMax (fun y ↦ Φ (y, b i₀)) x₀ := by
    filter_upwards [hU.mem_nhds hx₀] with y hy
    exact hmax_i0 (y, b i₀) ⟨subset_closure hy, he_i0⟩
  have hbound₀ := pogorelov_max_point_bound hW hU (subset_closure.trans hU_cl) hu hg
    hc₀ hM₁ hMg1 hMg2 hu_lt hpde hbd₀ hbd₁ hbd_g1 hbd_g2 hx₀ b i₀ hlam_pos hdiag hmax_loc
  have hexp_ge : 1 ≤ Real.exp ((A / 2) * ‖∇ u x‖ ^ 2) :=
    Real.one_le_exp (by positivity)
  have hexp_le : Real.exp ((A / 2) * ‖∇ u x₀‖ ^ 2) ≤ Real.exp (1 / 4) := by
    apply Real.exp_le_exp.mpr
    have h1 : ‖∇ u x₀‖ ^ 2 ≤ M₁ ^ 2 := by
      have := hbd₁ x₀ hx₀; nlinarith [norm_nonneg (∇ u x₀)]
    have h2 : A * M₁ ^ 2 ≤ 1 / 2 := by
      calc A * M₁ ^ 2 ≤ A * (M₁ ^ 2 + 1) := by nlinarith
        _ = 1 / 2 := by simp only [A]; field_simp
    nlinarith
  have hinner_i0 : ⟪fderiv ℝ (∇ u) x₀ (b i₀), b i₀⟫_ℝ = lam i₀ := by
    rw [hHb i₀, real_inner_smul_left, real_inner_self_eq_norm_sq, b.orthonormal.1 i₀]; ring
  have hunit : (-u x - c₀) ^ 2 * ⟪fderiv ℝ (∇ u) x e_w, e_w⟫_ℝ ≤
      pogorelovConst n M₀ M₁ M_g1 M_g2 := by
    have hpd_e : 0 ≤ ⟪fderiv ℝ (∇ u) x e_w, e_w⟫_ℝ :=
      (hpd x hx e_w (fun h0 ↦ by have := mem_sphere_zero_iff_norm.mp he_w; simp [h0] at this)).le
    calc (-u x - c₀) ^ 2 * ⟪fderiv ℝ (∇ u) x e_w, e_w⟫_ℝ
        ≤ (-u x - c₀) ^ 2 * Real.exp ((A / 2) * ‖∇ u x‖ ^ 2) *
            ⟪fderiv ℝ (∇ u) x e_w, e_w⟫_ℝ := by
          have h1 := mul_le_mul_of_nonneg_left hexp_ge (sq_nonneg (-u x - c₀))
          rw [mul_one] at h1
          exact mul_le_mul_of_nonneg_right h1 hpd_e
      _ = Φ (x, e_w) := rfl
      _ ≤ Φ (x₀, b i₀) := hmax_i0 (x, e_w) ⟨subset_closure hx, he_w⟩
      _ = Real.exp ((A / 2) * ‖∇ u x₀‖ ^ 2) * ((-u x₀ - c₀) ^ 2 * lam i₀) := by
          simp only [Φ, hinner_i0]; ring
      _ ≤ Real.exp (1 / 4) * ((-u x₀ - c₀) ^ 2 * lam i₀) :=
          mul_le_mul_of_nonneg_right hexp_le (mul_nonneg (sq_nonneg _) (hlam_pos i₀).le)
      _ ≤ pogorelovConst n M₀ M₁ M_g1 M_g2 :=
          mul_le_mul_of_nonneg_left hbound₀ (Real.exp_pos _).le
  have hsc : ⟪fderiv ℝ (∇ u) x e_w, e_w⟫_ℝ = ‖w‖⁻¹ ^ 2 * ⟪fderiv ℝ (∇ u) x w, w⟫_ℝ := by
    dsimp only [e_w]
    rw [map_smul, real_inner_smul_left, real_inner_smul_right]
    ring
  rw [hsc] at hunit
  have hsq : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw)
  have hfinal := mul_le_mul_of_nonneg_right hunit hsq.le
  have hne : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
  have hlhs : (-u x - c₀) ^ 2 * (‖w‖⁻¹ ^ 2 * ⟪fderiv ℝ (∇ u) x w, w⟫_ℝ) * ‖w‖ ^ 2 =
      (-u x - c₀) ^ 2 * ⟪fderiv ℝ (∇ u) x w, w⟫_ℝ := by
    field_simp [hne]
  linarith

/-- **Interior Pogorelov `C²` estimate on sublevel sets of a Cheng–Yau potential.**
If `u` is a classical Cheng–Yau potential (`IsChengYauPotential Ω u`) on a bounded open domain
`Ω ⊆ ℝⁿ` (`1 ≤ n`) and `c₀ > 0`, then on the open sublevel set `U := {x ∈ Ω | u x < -c₀}`,
`(-u x - c₀) ^ 2 * ⟪D² u(x) w, w⟫ ≤ pogorelovConst n M₀ M₁ 0 0 * ‖w‖ ^ 2`. -/
theorem pogorelov_hessian_bound_of_isChengYauPotential (hn : 1 ≤ n)
    {Ω : Set E} (hΩ : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {u : E → ℝ} (hu : IsChengYauPotential Ω u)
    {c₀ M₀ M₁ : ℝ} (hc₀ : 0 < c₀) (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (hbd₀ : ∀ x ∈ Ω, u x < -c₀ → -u x - c₀ ≤ M₀)
    (hbd₁ : ∀ x ∈ Ω, u x < -c₀ → ‖∇ u x‖ ≤ M₁) :
    ∀ x ∈ Ω, u x < -c₀ → ∀ w : E,
      (-u x - c₀) ^ 2 * ⟪fderiv ℝ (∇ u) x w, w⟫_ℝ ≤
        pogorelovConst n M₀ M₁ 0 0 * ‖w‖ ^ 2 := by
  let U : Set E := {x ∈ Ω | u x < -c₀}
  have hU : IsOpen U := hu.contDiffOn.continuousOn.isOpen_inter_preimage hΩ isOpen_Iio
  have hU_bdd : Bornology.IsBounded U := hΩ_bdd.subset fun _ hx ↦ hx.1
  have hcl_le : ∀ x ∈ closure U, u x ≤ -c₀ := fun x hx ↦ by
    have hsub : U ⊆ closure Ω ∩ u ⁻¹' Iic (-c₀) := fun y hy ↦ ⟨subset_closure hy.1, hy.2.le⟩
    have hmem : x ∈ closure (closure Ω ∩ u ⁻¹' Iic (-c₀)) := closure_mono hsub hx
    have hclosed : IsClosed (closure Ω ∩ u ⁻¹' Iic (-c₀)) := by
      have h1 := hu.continuousOn.preimage_isClosed_of_isClosed isClosed_closure
        (isClosed_Iic (a := -c₀))
      simpa [Set.inter_comm] using h1
    exact (hclosed.closure_eq ▸ hmem).2
  have hU_cl : closure U ⊆ Ω := fun x hx ↦ by
    by_contra hxΩ
    have hsub : U ⊆ Ω := fun _ hy ↦ hy.1
    have hfr : x ∈ frontier Ω := ⟨closure_mono hsub hx, by rwa [hΩ.interior_eq]⟩
    have h0 := hu.zero_on_frontier x hfr
    linarith [hcl_le x hx]
  have hu_fr : ∀ x ∈ frontier U, u x = -c₀ := fun x hx ↦ by
    have hle := hcl_le x hx.1
    have hxΩ : x ∈ Ω := hU_cl hx.1
    have hnot : x ∉ U := by simpa [hU.interior_eq] using hx.2
    have hge : -c₀ ≤ u x := by
      by_contra hlt; push Not at hlt; exact hnot ⟨hxΩ, hlt⟩
    linarith
  have hmain := pogorelov_hessian_bound_of_chengYauPDE hn hΩ hU hU_bdd hU_cl hu.contDiffOn
    (contDiffOn_const (c := (0 : ℝ))) hc₀.le hM₀ hM₁ le_rfl le_rfl
    (fun _ hx ↦ hx.2) hu_fr (fun x hx ↦ hu.posDef_hessian x hx.1)
    (fun x hx ↦ by simpa using hu.pde x hx.1)
    (fun x hx ↦ hbd₀ x hx.1 hx.2) (fun x hx ↦ hbd₁ x hx.1 hx.2)
    (fun x _ ↦ by simp) (fun x _ ↦ by simp [iteratedFDeriv_const_of_ne (by decide : (2 : ℕ) ≠ 0)])
  intro x hx hlt w
  exact hmain x ⟨hx, hlt⟩ w

end PogorelovEstimate

end TauCeti
