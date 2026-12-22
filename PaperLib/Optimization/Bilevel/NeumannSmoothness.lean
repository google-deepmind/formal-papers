module

public import PaperLib.Optimization.Bilevel.NeumannEstimator

import PaperLib.Optimization.FirstOrder.ConvexGradient
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mean-Square and Expected-Norm Smoothness of Truncated Neumann Hypergradient Estimators

Mean-square (`L²`) and expected-norm (`L¹`) smoothness bounds for the `K`-truncated Neumann
inverse-Hessian stochastic hypergradient estimator in smooth strongly-convex bilevel optimization
(Khanduri, Zeng, Hong, Wai, Wang, and Yang, NeurIPS 2021, Lemma 3.2), proved under standard Lean
axioms:

1. **Squared smoothness constant**: `neumannLipSqConst` and nonnegativity
   `neumannLipSqConst_nonneg`.
2. **Mean-square and `L¹` smoothness**: Bochner integrability of the squared estimator difference
   `integrable_norm_neumannHypergradEst_sub_sq`, mean-square smoothness bound
   `integral_norm_neumannHypergradEst_sub_sq_le`, and expected-norm bound
   `integral_norm_neumannHypergradEst_sub_le`.
3. **Random-Hessian joint witness**: `exists_stochastic_bilevel_neumann_witness` on `ℝ` with
   distinct strongly convex sample Hessians `3 / 2` and `1 / 2` jointly satisfying both the
   exponential bias bound and the mean-square smoothness bound.

## Main declarations

* `Optimization.Bilevel.neumannLipSqConst`, `Optimization.Bilevel.neumannLipSqConst_def`,
  `Optimization.Bilevel.neumannLipSqConst_apply`, `Optimization.Bilevel.neumannLipSqConst_nonneg`.
* `Optimization.Bilevel.integrable_norm_neumannHypergradEst_sub_sq`,
  `Optimization.Bilevel.integral_norm_neumannHypergradEst_sub_sq_le`,
  `Optimization.Bilevel.integral_norm_neumannHypergradEst_sub_le`.
* `Optimization.Bilevel.exists_stochastic_bilevel_neumann_witness`.

## References

* Peiwen Qiu, Yining Li, Zhuqing Liu, Prashant Khanduri, Jia Liu, et al., *DIAMOND: Taming
  Sample and Communication Complexities in Decentralized Bilevel Optimization*, arXiv:2212.02376
  (2022) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Set
open PaperLib.Optimization.FirstOrder
open scoped InnerProductSpace

namespace Optimization.Bilevel

/-! ### 1. Mean-Square Smoothness Constant -/

/-- Mean-square smoothness constant of the `K`-truncated Neumann hypergradient estimator
(Khanduri, Zeng, Hong, Wai, Wang, and Yang, NeurIPS 2021):
`2 L_fx² + 6 C_gxy² L_fy² K / (2 μ_g L_g - μ_g²) + 6 C_fy² L_gxy² K / (2 μ_g L_g - μ_g²) +
 6 C_gxy² C_fy² L_gyy² K³ / ((L_g - μ_g)² (2 μ_g L_g - μ_g²))`. -/
noncomputable def neumannLipSqConst
    (L_fx L_fy C_fy μ_g L_g L_gxy L_gyy C_gxy : ℝ) (K : ℕ) : ℝ :=
  2 * L_fx ^ 2 +
    6 * C_gxy ^ 2 * L_fy ^ 2 * (K : ℝ) / (2 * μ_g * L_g - μ_g ^ 2) +
    6 * C_fy ^ 2 * L_gxy ^ 2 * (K : ℝ) / (2 * μ_g * L_g - μ_g ^ 2) +
    6 * C_gxy ^ 2 * C_fy ^ 2 * L_gyy ^ 2 * (K : ℝ) ^ 3 /
      ((L_g - μ_g) ^ 2 * (2 * μ_g * L_g - μ_g ^ 2))

theorem neumannLipSqConst_def
    (L_fx L_fy C_fy μ_g L_g L_gxy L_gyy C_gxy : ℝ) :
    neumannLipSqConst L_fx L_fy C_fy μ_g L_g L_gxy L_gyy C_gxy = fun (K : ℕ) ↦
      2 * L_fx ^ 2 +
        6 * C_gxy ^ 2 * L_fy ^ 2 * (K : ℝ) / (2 * μ_g * L_g - μ_g ^ 2) +
        6 * C_fy ^ 2 * L_gxy ^ 2 * (K : ℝ) / (2 * μ_g * L_g - μ_g ^ 2) +
        6 * C_gxy ^ 2 * C_fy ^ 2 * L_gyy ^ 2 * (K : ℝ) ^ 3 /
          ((L_g - μ_g) ^ 2 * (2 * μ_g * L_g - μ_g ^ 2)) := by
  rfl

@[simp, grind =]
theorem neumannLipSqConst_apply
    (L_fx L_fy C_fy μ_g L_g L_gxy L_gyy C_gxy : ℝ) (K : ℕ) :
    neumannLipSqConst L_fx L_fy C_fy μ_g L_g L_gxy L_gyy C_gxy K =
      2 * L_fx ^ 2 +
        6 * C_gxy ^ 2 * L_fy ^ 2 * (K : ℝ) / (2 * μ_g * L_g - μ_g ^ 2) +
        6 * C_fy ^ 2 * L_gxy ^ 2 * (K : ℝ) / (2 * μ_g * L_g - μ_g ^ 2) +
        6 * C_gxy ^ 2 * C_fy ^ 2 * L_gyy ^ 2 * (K : ℝ) ^ 3 /
          ((L_g - μ_g) ^ 2 * (2 * μ_g * L_g - μ_g ^ 2)) := by
  rfl

/-- `neumannLipSqConst` is nonnegative whenever `0 < μ_g < L_g`. -/
theorem neumannLipSqConst_nonneg
    {L_fx L_fy C_fy μ_g L_g L_gxy L_gyy C_gxy : ℝ} (hμ_g : 0 < μ_g) (hμL : μ_g < L_g)
    (K : ℕ) :
    0 ≤ neumannLipSqConst L_fx L_fy C_fy μ_g L_g L_gxy L_gyy C_gxy K := by
  have hsub_pos : 0 < L_g - μ_g := sub_pos.mpr hμL
  have hdenom_pos : 0 < 2 * μ_g * L_g - μ_g ^ 2 := by nlinarith
  rw [neumannLipSqConst_apply]
  positivity

/-! ### 2. Mean-Square and `L¹` Smoothness Bounds -/

section NeumannSmoothnessBounds

variable {E F Ξ Ζ : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [MeasurableSpace Ξ] [MeasurableSpace Ζ]

private lemma norm_ofFn_prod_apply_le {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {q : ℝ} (hq : 0 ≤ q) :
    ∀ {m : ℕ} (B : Fin m → (G →L[ℝ] G)), (∀ j, ‖B j‖ ≤ q) →
      ∀ w : G, ‖(List.ofFn B).prod w‖ ≤ q ^ m * ‖w‖
  | 0, _, _, w => by simp
  | m + 1, B, hB, w => by
    rw [List.ofFn_succ, List.prod_cons]
    calc ‖(B 0 * (List.ofFn fun i ↦ B i.succ).prod) w‖
        = ‖B 0 ((List.ofFn fun i ↦ B i.succ).prod w)‖ := rfl
      _ ≤ ‖B 0‖ * ‖(List.ofFn fun i ↦ B i.succ).prod w‖ := (B 0).le_opNorm _
      _ ≤ q * (q ^ m * ‖w‖) :=
          mul_le_mul (hB 0) (norm_ofFn_prod_apply_le hq (fun i ↦ B i.succ) (fun i ↦ hB i.succ) w)
            (norm_nonneg _) hq
      _ = q ^ (m + 1) * ‖w‖ := by rw [_root_.pow_succ']; ring

private lemma norm_ofFn_prod_sub_apply_le {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {q δ : ℝ} (hq : 0 ≤ q) (hδ : 0 ≤ δ) :
    ∀ {m : ℕ} (B₁ B₂ : Fin m → (G →L[ℝ] G)),
      (∀ j, ‖B₁ j‖ ≤ q) → (∀ j, ‖B₂ j‖ ≤ q) → (∀ j, ‖B₁ j - B₂ j‖ ≤ δ) →
      ∀ w : G, ‖((List.ofFn B₁).prod - (List.ofFn B₂).prod) w‖ ≤
        (m : ℝ) * q ^ (m - 1) * δ * ‖w‖
  | 0, _, _, _, _, _, w => by simp
  | 1, B₁, B₂, _, _, hdiff, w => by
    have h1 : (List.ofFn B₁).prod = B₁ 0 := by
      rw [List.ofFn_succ, show (List.ofFn fun i : Fin 0 ↦ B₁ i.succ) = [] by simp,
        List.prod_singleton]
    have h2 : (List.ofFn B₂).prod = B₂ 0 := by
      rw [List.ofFn_succ, show (List.ofFn fun i : Fin 0 ↦ B₂ i.succ) = [] by simp,
        List.prod_singleton]
    rw [h1, h2]
    simpa using ((B₁ 0 - B₂ 0).le_opNorm w).trans
      (mul_le_mul_of_nonneg_right (hdiff 0) (norm_nonneg w))
  | k + 2, B₁, B₂, hB₁, hB₂, hdiff, w => by
    let P₁ := (List.ofFn fun i : Fin (k + 1) ↦ B₁ i.succ).prod
    let P₂ := (List.ofFn fun i : Fin (k + 1) ↦ B₂ i.succ).prod
    have hB1_eq : (List.ofFn B₁).prod = B₁ 0 * P₁ := by rw [List.ofFn_succ, List.prod_cons]
    have hB2_eq : (List.ofFn B₂).prod = B₂ 0 * P₂ := by rw [List.ofFn_succ, List.prod_cons]
    have hsplit : (B₁ 0 * P₁ - B₂ 0 * P₂) w = (B₁ 0 - B₂ 0) (P₁ w) + B₂ 0 ((P₁ - P₂) w) := by
      simp only [sub_apply, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, map_sub]
      abel
    rw [hB1_eq, hB2_eq, hsplit]
    have hp₁ : ‖(B₁ 0 - B₂ 0) (P₁ w)‖ ≤ q ^ (k + 1) * δ * ‖w‖ := by
      calc ‖(B₁ 0 - B₂ 0) (P₁ w)‖
          ≤ ‖B₁ 0 - B₂ 0‖ * ‖P₁ w‖ := (B₁ 0 - B₂ 0).le_opNorm _
        _ ≤ δ * (q ^ (k + 1) * ‖w‖) :=
            mul_le_mul (hdiff 0)
              (norm_ofFn_prod_apply_le hq (fun i ↦ B₁ i.succ) (fun i ↦ hB₁ i.succ) w)
              (norm_nonneg _) hδ
        _ = q ^ (k + 1) * δ * ‖w‖ := by ring
    have hp₂ : ‖B₂ 0 ((P₁ - P₂) w)‖ ≤ ((k + 1 : ℕ) : ℝ) * q ^ (k + 1) * δ * ‖w‖ := by
      have ih := norm_ofFn_prod_sub_apply_le hq hδ
        (fun i : Fin (k + 1) ↦ B₁ i.succ) (fun i : Fin (k + 1) ↦ B₂ i.succ)
        (fun i ↦ hB₁ i.succ) (fun i ↦ hB₂ i.succ) (fun i ↦ hdiff i.succ) w
      calc ‖B₂ 0 ((P₁ - P₂) w)‖
          ≤ ‖B₂ 0‖ * ‖(P₁ - P₂) w‖ := (B₂ 0).le_opNorm _
        _ ≤ q * (((k + 1 : ℕ) : ℝ) * q ^ k * δ * ‖w‖) :=
            mul_le_mul (hB₂ 0) (by simpa [P₁, P₂] using ih) (norm_nonneg _) hq
        _ = ((k + 1 : ℕ) : ℝ) * q ^ (k + 1) * δ * ‖w‖ := by rw [_root_.pow_succ']; ring
    have htri := norm_add_le ((B₁ 0 - B₂ 0) (P₁ w)) (B₂ 0 ((P₁ - P₂) w))
    have hring : q ^ (k + 1) * δ * ‖w‖ + ((k + 1 : ℕ) : ℝ) * q ^ (k + 1) * δ * ‖w‖ =
        ((k + 2 : ℕ) : ℝ) * q ^ ((k + 2) - 1) * δ * ‖w‖ := by
      change _ = ((k + 2 : ℕ) : ℝ) * q ^ (k + 1) * δ * ‖w‖
      push_cast; ring
    linarith

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
private lemma norm_sub_sq_le_two (u v : E) :
    ‖u - v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  have h1 := norm_sub_le u v
  have h2 : (‖u‖ + ‖v‖) ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
    nlinarith [sq_nonneg (‖u‖ - ‖v‖)]
  nlinarith [norm_nonneg (u - v), norm_nonneg u, norm_nonneg v]

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
private lemma norm_add3_sq_le_three (u₁ u₂ u₃ : E) :
    ‖u₁ + u₂ + u₃‖ ^ 2 ≤ 3 * ‖u₁‖ ^ 2 + 3 * ‖u₂‖ ^ 2 + 3 * ‖u₃‖ ^ 2 := by
  have h1 : ‖u₁ + u₂ + u₃‖ ≤ ‖u₁‖ + ‖u₂‖ + ‖u₃‖ :=
    (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  have h2 : (‖u₁‖ + ‖u₂‖ + ‖u₃‖) ^ 2 ≤ 3 * ‖u₁‖ ^ 2 + 3 * ‖u₂‖ ^ 2 + 3 * ‖u₃‖ ^ 2 := by
    nlinarith [sq_nonneg (‖u₁‖ - ‖u₂‖), sq_nonneg (‖u₁‖ - ‖u₃‖), sq_nonneg (‖u₂‖ - ‖u₃‖)]
  nlinarith [norm_nonneg (u₁ + u₂ + u₃), norm_nonneg u₁, norm_nonneg u₂, norm_nonneg u₃]

omit [MeasurableSpace Ξ] [MeasurableSpace Ζ] in
private lemma pointwise_neumannHypergradEst_sub_sq_le
    {fStoch : Ξ → E → F → ℝ} {gStoch : Ζ → E → F → ℝ}
    {L_fx L_fy C_fy μ_g L_g L_gxy L_gyy C_gxy : ℝ} {K : ℕ}
  (hμ_g : 0 < μ_g) (hμL : μ_g < L_g)
    (hL_gxy0 : 0 ≤ L_gxy) (hL_gyy0 : 0 ≤ L_gyy)
    (hg_cd : ∀ z x, ContDiff ℝ 2 (gStoch z x))
    (hg_conv : ∀ z x, StrongConvexOn univ μ_g (gStoch z x))
    (hg_sm : ∀ z x y' y'', ‖partialGradY (gStoch z) x y' - partialGradY (gStoch z) x y''‖ ≤
      L_g * ‖y' - y''‖)
    (hL_fx : ∀ ξ x₁ y₁ x₂ y₂,
      ‖partialGradX (fStoch ξ) x₁ y₁ - partialGradX (fStoch ξ) x₂ y₂‖ ≤
        L_fx * ‖WithLp.toLp 2 (x₁ - x₂, y₁ - y₂)‖)
    (hL_fy : ∀ ξ x₁ y₁ x₂ y₂,
      ‖partialGradY (fStoch ξ) x₁ y₁ - partialGradY (fStoch ξ) x₂ y₂‖ ≤
        L_fy * ‖WithLp.toLp 2 (x₁ - x₂, y₁ - y₂)‖)
    (hC_fy : ∀ ξ x y, ‖partialGradY (fStoch ξ) x y‖ ≤ C_fy)
    (hC_gxy : ∀ z x y, ‖partialHessXY (gStoch z) x y‖ ≤ C_gxy)
    (hL_gxy : ∀ z x₁ y₁ x₂ y₂,
      ‖partialHessXY (gStoch z) x₁ y₁ - partialHessXY (gStoch z) x₂ y₂‖ ≤
        L_gxy * ‖WithLp.toLp 2 (x₁ - x₂, y₁ - y₂)‖)
    (hL_gyy : ∀ z x₁ y₁ x₂ y₂,
      ‖partialHessYY (gStoch z) x₁ y₁ - partialHessYY (gStoch z) x₂ y₂‖ ≤
        L_gyy * ‖WithLp.toLp 2 (x₁ - x₂, y₁ - y₂)‖)
    (x₁ : E) (y₁ : F) (x₂ : E) (y₂ : F) (s : NeumannSample Ξ Ζ K) :
    let q := 1 - μ_g / L_g
    let m := s.2.2.val
    ‖neumannHypergradEst fStoch gStoch L_g K x₁ y₁ s -
        neumannHypergradEst fStoch gStoch L_g K x₂ y₂ s‖ ^ 2 ≤
      (2 * L_fx ^ 2 +
        6 * ((K : ℝ) / L_g) ^ 2 * C_gxy ^ 2 * L_fy ^ 2 * (q ^ 2) ^ m +
        6 * ((K : ℝ) / L_g) ^ 2 * C_fy ^ 2 * L_gxy ^ 2 * (q ^ 2) ^ m +
        6 * ((K : ℝ) / L_g) ^ 2 * C_gxy ^ 2 * C_fy ^ 2 * (L_gyy / L_g) ^ 2 *
          ((m : ℝ) ^ 2 * (q ^ 2) ^ (m - 1))) *
        (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2) := by
  intro q m
  have hL_pos : 0 < L_g := hμ_g.trans hμL
  have hq0 : 0 ≤ q := sub_nonneg.mpr ((div_le_one hL_pos).mpr hμL.le)
  let d : ℝ := ‖WithLp.toLp 2 (x₁ - x₂, y₁ - y₂)‖
  have hd_sq : d ^ 2 = ‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 _
  have hd0 : 0 ≤ d := norm_nonneg _
  have hC_fy0 : 0 ≤ C_fy := (norm_nonneg _).trans (hC_fy s.1 x₂ y₂)
  have hC_gxy0 : 0 ≤ C_gxy := (norm_nonneg _).trans (hC_gxy (s.2.1 0) x₁ y₁)
  let ξ := s.1
  let ζ := s.2.1
  let k := s.2.2
  let B₁ : Fin m → (F →L[ℝ] F) := fun j ↦
    ContinuousLinearMap.id ℝ F - L_g⁻¹ • partialHessYY (gStoch (ζ ⟨j.val + 1, by omega⟩)) x₁ y₁
  let B₂ : Fin m → (F →L[ℝ] F) := fun j ↦
    ContinuousLinearMap.id ℝ F - L_g⁻¹ • partialHessYY (gStoch (ζ ⟨j.val + 1, by omega⟩)) x₂ y₂
  have hB₁ : ∀ j, ‖B₁ j‖ ≤ q := fun j ↦
    norm_id_sub_inv_smul_partialHessYY_le hμ_g hμL.le (hg_conv _ x₁) (hg_cd _ x₁) (hg_sm _ x₁) y₁
  have hB₂ : ∀ j, ‖B₂ j‖ ≤ q := fun j ↦
    norm_id_sub_inv_smul_partialHessYY_le hμ_g hμL.le (hg_conv _ x₂) (hg_cd _ x₂) (hg_sm _ x₂) y₂
  have hB_diff : ∀ j, ‖B₁ j - B₂ j‖ ≤ (L_gyy / L_g) * d := fun j ↦ by
    have heq : B₁ j - B₂ j = L_g⁻¹ •
        (partialHessYY (gStoch (ζ ⟨j.val + 1, by omega⟩)) x₂ y₂ -
          partialHessYY (gStoch (ζ ⟨j.val + 1, by omega⟩)) x₁ y₁) := by
      simp only [B₁, B₂, smul_sub]; abel
    rw [heq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL_pos.le), norm_sub_rev]
    calc L_g⁻¹ * ‖partialHessYY (gStoch (ζ ⟨j.val + 1, by omega⟩)) x₁ y₁ -
            partialHessYY (gStoch (ζ ⟨j.val + 1, by omega⟩)) x₂ y₂‖
        ≤ L_g⁻¹ * (L_gyy * d) :=
          mul_le_mul_of_nonneg_left (hL_gyy _ x₁ y₁ x₂ y₂) (inv_nonneg.mpr hL_pos.le)
      _ = (L_gyy / L_g) * d := by ring
  let P₁ := neumannProdCLM L_g (fun j ↦ partialHessYY (gStoch (ζ j)) x₁ y₁) k
  let P₂ := neumannProdCLM L_g (fun j ↦ partialHessYY (gStoch (ζ j)) x₂ y₂) k
  have hP₁_eq : ∀ v, P₁ v = (List.ofFn B₁).prod v := fun v ↦
    neumannProdCLM_apply L_g (fun j ↦ partialHessYY (gStoch (ζ j)) x₁ y₁) k v
  have hP₂_eq : ∀ v, P₂ v = (List.ofFn B₂).prod v := fun v ↦
    neumannProdCLM_apply L_g (fun j ↦ partialHessYY (gStoch (ζ j)) x₂ y₂) k v
  let A₁ := partialHessXY (gStoch (ζ 0)) x₁ y₁
  let A₂ := partialHessXY (gStoch (ζ 0)) x₂ y₂
  let b₁ := partialGradY (fStoch ξ) x₁ y₁
  let b₂ := partialGradY (fStoch ξ) x₂ y₂
  have hEst_diff : neumannHypergradEst fStoch gStoch L_g K x₁ y₁ s -
      neumannHypergradEst fStoch gStoch L_g K x₂ y₂ s =
      (partialGradX (fStoch ξ) x₁ y₁ - partialGradX (fStoch ξ) x₂ y₂) -
        ((K : ℝ) / L_g) • (A₁ (P₁ (b₁ - b₂)) + (A₁ - A₂) (P₂ b₂) + A₁ ((P₁ - P₂) b₂)) := by
    rw [neumannHypergradEst_apply, neumannHypergradEst_apply]
    change (partialGradX (fStoch ξ) x₁ y₁ - ((K : ℝ) / L_g) • A₁ (P₁ b₁)) -
        (partialGradX (fStoch ξ) x₂ y₂ - ((K : ℝ) / L_g) • A₂ (P₂ b₂)) = _
    simp only [sub_apply, map_sub, smul_add, smul_sub]
    abel
  have hu₁ : ‖A₁ (P₁ (b₁ - b₂))‖ ≤ C_gxy * q ^ m * L_fy * d := by
    have hp : ‖P₁ (b₁ - b₂)‖ ≤ q ^ m * (L_fy * d) := by
      rw [hP₁_eq]
      exact (norm_ofFn_prod_apply_le hq0 B₁ hB₁ _).trans
        (mul_le_mul_of_nonneg_left (hL_fy ξ x₁ y₁ x₂ y₂) (pow_nonneg hq0 m))
    calc ‖A₁ (P₁ (b₁ - b₂))‖
        ≤ ‖A₁‖ * ‖P₁ (b₁ - b₂)‖ := A₁.le_opNorm _
      _ ≤ C_gxy * (q ^ m * (L_fy * d)) :=
          mul_le_mul (hC_gxy _ x₁ y₁) hp (norm_nonneg _) hC_gxy0
      _ = C_gxy * q ^ m * L_fy * d := by ring
  have hu₂ : ‖(A₁ - A₂) (P₂ b₂)‖ ≤ L_gxy * q ^ m * C_fy * d := by
    have hp : ‖P₂ b₂‖ ≤ q ^ m * C_fy := by
      rw [hP₂_eq]
      exact (norm_ofFn_prod_apply_le hq0 B₂ hB₂ _).trans
        (mul_le_mul_of_nonneg_left (hC_fy ξ x₂ y₂) (pow_nonneg hq0 m))
    calc ‖(A₁ - A₂) (P₂ b₂)‖
        ≤ ‖A₁ - A₂‖ * ‖P₂ b₂‖ := (A₁ - A₂).le_opNorm _
      _ ≤ (L_gxy * d) * (q ^ m * C_fy) :=
          mul_le_mul (hL_gxy _ x₁ y₁ x₂ y₂) hp (norm_nonneg _) (mul_nonneg hL_gxy0 hd0)
      _ = L_gxy * q ^ m * C_fy * d := by ring
  have hu₃ : ‖A₁ ((P₁ - P₂) b₂)‖ ≤ C_gxy * (m : ℝ) * q ^ (m - 1) * (L_gyy / L_g) * C_fy * d := by
    have hδ0 : 0 ≤ (L_gyy / L_g) * d := by positivity
    have hp : ‖(P₁ - P₂) b₂‖ ≤ (m : ℝ) * q ^ (m - 1) * ((L_gyy / L_g) * d) * C_fy := by
      have hp_sub : (P₁ - P₂) b₂ = ((List.ofFn B₁).prod - (List.ofFn B₂).prod) b₂ := by
        simp only [sub_apply, hP₁_eq, hP₂_eq]
      rw [hp_sub]
      exact (norm_ofFn_prod_sub_apply_le hq0 hδ0 B₁ B₂ hB₁ hB₂ hB_diff b₂).trans
        (mul_le_mul_of_nonneg_left (hC_fy ξ x₂ y₂) (by positivity))
    calc ‖A₁ ((P₁ - P₂) b₂)‖
        ≤ ‖A₁‖ * ‖(P₁ - P₂) b₂‖ := A₁.le_opNorm _
      _ ≤ C_gxy * ((m : ℝ) * q ^ (m - 1) * ((L_gyy / L_g) * d) * C_fy) :=
          mul_le_mul (hC_gxy _ x₁ y₁) hp (norm_nonneg _) hC_gxy0
      _ = C_gxy * (m : ℝ) * q ^ (m - 1) * (L_gyy / L_g) * C_fy * d := by ring
  rw [hEst_diff, ← hd_sq]
  have hsub2 := norm_sub_sq_le_two
    (partialGradX (fStoch ξ) x₁ y₁ - partialGradX (fStoch ξ) x₂ y₂)
    (((K : ℝ) / L_g) • (A₁ (P₁ (b₁ - b₂)) + (A₁ - A₂) (P₂ b₂) + A₁ ((P₁ - P₂) b₂)))
  rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ (K : ℝ) / L_g), mul_pow] at hsub2
  have hadd3 := norm_add3_sq_le_three (A₁ (P₁ (b₁ - b₂))) ((A₁ - A₂) (P₂ b₂)) (A₁ ((P₁ - P₂) b₂))
  have hx_sq : ‖partialGradX (fStoch ξ) x₁ y₁ - partialGradX (fStoch ξ) x₂ y₂‖ ^ 2 ≤
      L_fx ^ 2 * d ^ 2 := by
    have h := hL_fx ξ x₁ y₁ x₂ y₂
    nlinarith [norm_nonneg (partialGradX (fStoch ξ) x₁ y₁ - partialGradX (fStoch ξ) x₂ y₂)]
  have hu₁_sq : ‖A₁ (P₁ (b₁ - b₂))‖ ^ 2 ≤ C_gxy ^ 2 * L_fy ^ 2 * (q ^ 2) ^ m * d ^ 2 := by
    have hpow : (q ^ m) ^ 2 = (q ^ 2) ^ m := by rw [← pow_mul, mul_comm, pow_mul]
    have hsq : ‖A₁ (P₁ (b₁ - b₂))‖ ^ 2 ≤ (C_gxy * q ^ m * L_fy * d) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hu₁ 2
    calc ‖A₁ (P₁ (b₁ - b₂))‖ ^ 2
        ≤ C_gxy ^ 2 * L_fy ^ 2 * (q ^ m) ^ 2 * d ^ 2 := by linarith [show
          (C_gxy * q ^ m * L_fy * d) ^ 2 = C_gxy ^ 2 * L_fy ^ 2 * (q ^ m) ^ 2 * d ^ 2 by ring]
      _ = C_gxy ^ 2 * L_fy ^ 2 * (q ^ 2) ^ m * d ^ 2 := by rw [hpow]
  have hu₂_sq : ‖(A₁ - A₂) (P₂ b₂)‖ ^ 2 ≤ C_fy ^ 2 * L_gxy ^ 2 * (q ^ 2) ^ m * d ^ 2 := by
    have hpow : (q ^ m) ^ 2 = (q ^ 2) ^ m := by rw [← pow_mul, mul_comm, pow_mul]
    have hsq : ‖(A₁ - A₂) (P₂ b₂)‖ ^ 2 ≤ (L_gxy * q ^ m * C_fy * d) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hu₂ 2
    calc ‖(A₁ - A₂) (P₂ b₂)‖ ^ 2
        ≤ C_fy ^ 2 * L_gxy ^ 2 * (q ^ m) ^ 2 * d ^ 2 := by linarith [show
          (L_gxy * q ^ m * C_fy * d) ^ 2 = C_fy ^ 2 * L_gxy ^ 2 * (q ^ m) ^ 2 * d ^ 2 by ring]
      _ = C_fy ^ 2 * L_gxy ^ 2 * (q ^ 2) ^ m * d ^ 2 := by rw [hpow]
  have hu₃_sq : ‖A₁ ((P₁ - P₂) b₂)‖ ^ 2 ≤
      C_gxy ^ 2 * C_fy ^ 2 * (L_gyy / L_g) ^ 2 * ((m : ℝ) ^ 2 * (q ^ 2) ^ (m - 1)) * d ^ 2 := by
    have hpow : (q ^ (m - 1)) ^ 2 = (q ^ 2) ^ (m - 1) := by rw [← pow_mul, mul_comm, pow_mul]
    have hsq : ‖A₁ ((P₁ - P₂) b₂)‖ ^ 2 ≤
        (C_gxy * (m : ℝ) * q ^ (m - 1) * (L_gyy / L_g) * C_fy * d) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hu₃ 2
    calc ‖A₁ ((P₁ - P₂) b₂)‖ ^ 2
        ≤ C_gxy ^ 2 * C_fy ^ 2 * (L_gyy / L_g) ^ 2 *
            ((m : ℝ) ^ 2 * (q ^ (m - 1)) ^ 2) * d ^ 2 := by
          linarith [show (C_gxy * (m : ℝ) * q ^ (m - 1) * (L_gyy / L_g) * C_fy * d) ^ 2 =
            C_gxy ^ 2 * C_fy ^ 2 * (L_gyy / L_g) ^ 2 *
              ((m : ℝ) ^ 2 * (q ^ (m - 1)) ^ 2) * d ^ 2 by ring]
      _ = C_gxy ^ 2 * C_fy ^ 2 * (L_gyy / L_g) ^ 2 *
            ((m : ℝ) ^ 2 * (q ^ 2) ^ (m - 1)) * d ^ 2 := by rw [hpow]
  have hKL0 : 0 ≤ ((K : ℝ) / L_g) ^ 2 := sq_nonneg _
  nlinarith

private lemma sum_neumann_weights_le {L_fx L_fy C_fy μ_g L_g L_gxy L_gyy C_gxy : ℝ} {K : ℕ}
    [NeZero K] (hμ_g : 0 < μ_g) (hμL : μ_g < L_g) :
    let q := 1 - μ_g / L_g
    (K : ℝ)⁻¹ * ∑ k : Fin K,
      (2 * L_fx ^ 2 +
        6 * ((K : ℝ) / L_g) ^ 2 * C_gxy ^ 2 * L_fy ^ 2 * (q ^ 2) ^ k.val +
        6 * ((K : ℝ) / L_g) ^ 2 * C_fy ^ 2 * L_gxy ^ 2 * (q ^ 2) ^ k.val +
        6 * ((K : ℝ) / L_g) ^ 2 * C_gxy ^ 2 * C_fy ^ 2 * (L_gyy / L_g) ^ 2 *
          ((k.val : ℝ) ^ 2 * (q ^ 2) ^ (k.val - 1))) ≤
      neumannLipSqConst L_fx L_fy C_fy μ_g L_g L_gxy L_gyy C_gxy K := by
  intro q
  have hL_pos : 0 < L_g := hμ_g.trans hμL
  have hsub_pos : 0 < L_g - μ_g := sub_pos.mpr hμL
  have hdenom_pos : 0 < 2 * μ_g * L_g - μ_g ^ 2 := by nlinarith
  have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne K)
  have hq_eq : q = (L_g - μ_g) / L_g := by simp [q]; field_simp [hL_pos.ne']
  have hq_pos : 0 < q := by rw [hq_eq]; positivity
  have h1q2 : 1 - q ^ 2 = (2 * μ_g * L_g - μ_g ^ 2) / L_g ^ 2 := by
    rw [hq_eq]; field_simp [hL_pos.ne']; ring
  have h1q2_pos : 0 < 1 - q ^ 2 := by rw [h1q2]; positivity
  have hgeom_le : ∑ m ∈ Finset.range K, (q ^ 2) ^ m ≤ L_g ^ 2 / (2 * μ_g * L_g - μ_g ^ 2) := by
    have hne : q ^ 2 ≠ 1 := by linarith
    rw [geom_sum_eq hne K]
    have hneg : (q ^ 2) ^ K - 1 = -(1 - (q ^ 2) ^ K) := by ring
    have hneg2 : q ^ 2 - 1 = -(1 - q ^ 2) := by ring
    rw [hneg, hneg2, neg_div_neg_eq]
    have hnum : 1 - (q ^ 2) ^ K ≤ 1 := sub_le_self 1 (by positivity)
    calc (1 - (q ^ 2) ^ K) / (1 - q ^ 2)
        ≤ 1 / (1 - q ^ 2) := div_le_div_of_nonneg_right hnum h1q2_pos.le
      _ = L_g ^ 2 / (2 * μ_g * L_g - μ_g ^ 2) := by rw [h1q2]; field_simp [hL_pos.ne']
  have hterm3_pt : ∀ k : Fin K, (k.val : ℝ) ^ 2 * (q ^ 2) ^ (k.val - 1) ≤
      (K : ℝ) ^ 2 * (L_g ^ 2 / (L_g - μ_g) ^ 2) * (q ^ 2) ^ k.val := fun k ↦ by
    rcases eq_or_ne k.val 0 with hk0 | hk0
    · rw [hk0]
      simp only [CharP.cast_eq_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, zero_mul]
      positivity
    · have hk1 : 1 ≤ k.val := Nat.one_le_iff_ne_zero.mpr hk0
      have hpow_eq : (q ^ 2) ^ k.val = (q ^ 2) ^ (k.val - 1) * q ^ 2 := by
        conv_lhs => rw [← Nat.sub_add_cancel hk1, _root_.pow_succ]
      have hq2_inv : (q ^ 2) ^ (k.val - 1) =
          (L_g ^ 2 / (L_g - μ_g) ^ 2) * (q ^ 2) ^ k.val := by
        rw [hpow_eq, hq_eq]
        field_simp [hL_pos.ne', hsub_pos.ne']
      have hk_le : (k.val : ℝ) ^ 2 ≤ (K : ℝ) ^ 2 := by
        have : (k.val : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr k.isLt.le
        nlinarith
      rw [hq2_inv]
      calc (k.val : ℝ) ^ 2 * ((L_g ^ 2 / (L_g - μ_g) ^ 2) * (q ^ 2) ^ k.val)
          ≤ (K : ℝ) ^ 2 * ((L_g ^ 2 / (L_g - μ_g) ^ 2) * (q ^ 2) ^ k.val) :=
            mul_le_mul_of_nonneg_right hk_le (by positivity)
        _ = (K : ℝ) ^ 2 * (L_g ^ 2 / (L_g - μ_g) ^ 2) * (q ^ 2) ^ k.val := by ring
  have hsum_mono : ∑ k : Fin K,
        (2 * L_fx ^ 2 +
          6 * ((K : ℝ) / L_g) ^ 2 * C_gxy ^ 2 * L_fy ^ 2 * (q ^ 2) ^ k.val +
          6 * ((K : ℝ) / L_g) ^ 2 * C_fy ^ 2 * L_gxy ^ 2 * (q ^ 2) ^ k.val +
          6 * ((K : ℝ) / L_g) ^ 2 * C_gxy ^ 2 * C_fy ^ 2 * (L_gyy / L_g) ^ 2 *
            ((k.val : ℝ) ^ 2 * (q ^ 2) ^ (k.val - 1))) ≤
      ∑ k : Fin K,
        (2 * L_fx ^ 2 +
          (6 * ((K : ℝ) / L_g) ^ 2 * C_gxy ^ 2 * L_fy ^ 2 +
            6 * ((K : ℝ) / L_g) ^ 2 * C_fy ^ 2 * L_gxy ^ 2 +
            6 * ((K : ℝ) / L_g) ^ 2 * C_gxy ^ 2 * C_fy ^ 2 * (L_gyy / L_g) ^ 2 *
              ((K : ℝ) ^ 2 * (L_g ^ 2 / (L_g - μ_g) ^ 2))) * (q ^ 2) ^ k.val) := by
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hc0 : 0 ≤ 6 * ((K : ℝ) / L_g) ^ 2 * C_gxy ^ 2 * C_fy ^ 2 * (L_gyy / L_g) ^ 2 := by
      positivity
    have hmul := mul_le_mul_of_nonneg_left (hterm3_pt k) hc0
    linarith
  let C_comb := 6 * ((K : ℝ) / L_g) ^ 2 * C_gxy ^ 2 * L_fy ^ 2 +
    6 * ((K : ℝ) / L_g) ^ 2 * C_fy ^ 2 * L_gxy ^ 2 +
    6 * ((K : ℝ) / L_g) ^ 2 * C_gxy ^ 2 * C_fy ^ 2 * (L_gyy / L_g) ^ 2 *
      ((K : ℝ) ^ 2 * (L_g ^ 2 / (L_g - μ_g) ^ 2))
  have hC_comb0 : 0 ≤ C_comb := by positivity
  have hsum_eval : ∑ k : Fin K, (2 * L_fx ^ 2 + C_comb * (q ^ 2) ^ k.val) =
      (K : ℝ) * (2 * L_fx ^ 2) + C_comb * ∑ m ∈ Finset.range K, (q ^ 2) ^ m := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range]
  calc (K : ℝ)⁻¹ * ∑ k : Fin K, _
      ≤ (K : ℝ)⁻¹ * ((K : ℝ) * (2 * L_fx ^ 2) + C_comb * ∑ m ∈ Finset.range K, (q ^ 2) ^ m) :=
        mul_le_mul_of_nonneg_left (hsum_mono.trans_eq hsum_eval) (by positivity)
    _ ≤ (K : ℝ)⁻¹ * ((K : ℝ) * (2 * L_fx ^ 2) + C_comb * (L_g ^ 2 / (2 * μ_g * L_g - μ_g ^ 2))) :=
        mul_le_mul_of_nonneg_left
          (add_le_add le_rfl (mul_le_mul_of_nonneg_left hgeom_le hC_comb0)) (by positivity)
    _ = neumannLipSqConst L_fx L_fy C_fy μ_g L_g L_gxy L_gyy C_gxy K := by
        rw [neumannLipSqConst_apply]
        dsimp only [C_comb]
        field_simp [hKne, hL_pos.ne', hsub_pos.ne', hdenom_pos.ne']
        ring

/-- Bochner integrability of the squared difference norm of `neumannHypergradEst` under samplewise
regularity and integrability of the stochastic partial derivatives. -/
theorem integrable_norm_neumannHypergradEst_sub_sq
    {π_f : Measure Ξ} {π_g : Measure Ζ} {K : ℕ}
    [IsProbabilityMeasure π_f] [IsProbabilityMeasure π_g] [NeZero K]
    {fStoch : Ξ → E → F → ℝ} {gStoch : Ζ → E → F → ℝ}
    {L_fx L_fy C_fy μ_g L_g L_gxy L_gyy C_gxy : ℝ}
    (hμ_g : 0 < μ_g) (hμL : μ_g < L_g)
    (hL_gxy0 : 0 ≤ L_gxy) (hL_gyy0 : 0 ≤ L_gyy)
    (hg_cd : ∀ z x, ContDiff ℝ 2 (gStoch z x))
    (hg_conv : ∀ z x, StrongConvexOn univ μ_g (gStoch z x))
    (hg_sm : ∀ z x y' y'', ‖partialGradY (gStoch z) x y' - partialGradY (gStoch z) x y''‖ ≤
      L_g * ‖y' - y''‖)
    (hL_fx : ∀ ξ x₁ y₁ x₂ y₂,
      ‖partialGradX (fStoch ξ) x₁ y₁ - partialGradX (fStoch ξ) x₂ y₂‖ ≤
        L_fx * ‖WithLp.toLp 2 (x₁ - x₂, y₁ - y₂)‖)
    (hL_fy : ∀ ξ x₁ y₁ x₂ y₂,
      ‖partialGradY (fStoch ξ) x₁ y₁ - partialGradY (fStoch ξ) x₂ y₂‖ ≤
        L_fy * ‖WithLp.toLp 2 (x₁ - x₂, y₁ - y₂)‖)
    (hC_fy : ∀ ξ x y, ‖partialGradY (fStoch ξ) x y‖ ≤ C_fy)
    (hC_gxy : ∀ z x y, ‖partialHessXY (gStoch z) x y‖ ≤ C_gxy)
    (hL_gxy : ∀ z x₁ y₁ x₂ y₂,
      ‖partialHessXY (gStoch z) x₁ y₁ - partialHessXY (gStoch z) x₂ y₂‖ ≤
        L_gxy * ‖WithLp.toLp 2 (x₁ - x₂, y₁ - y₂)‖)
    (hL_gyy : ∀ z x₁ y₁ x₂ y₂,
      ‖partialHessYY (gStoch z) x₁ y₁ - partialHessYY (gStoch z) x₂ y₂‖ ≤
        L_gyy * ‖WithLp.toLp 2 (x₁ - x₂, y₁ - y₂)‖)
    (x₁ : E) (y₁ : F) (x₂ : E) (y₂ : F)
    (hEst₁ : Integrable (neumannHypergradEst fStoch gStoch L_g K x₁ y₁)
      (neumannSampleMeasure π_f π_g K))
    (hEst₂ : Integrable (neumannHypergradEst fStoch gStoch L_g K x₂ y₂)
      (neumannSampleMeasure π_f π_g K)) :
    Integrable
      (fun s ↦ ‖neumannHypergradEst fStoch gStoch L_g K x₁ y₁ s -
        neumannHypergradEst fStoch gStoch L_g K x₂ y₂ s‖ ^ 2)
      (neumannSampleMeasure π_f π_g K) := by
  have haesm : AEStronglyMeasurable
      (fun s ↦ ‖neumannHypergradEst fStoch gStoch L_g K x₁ y₁ s -
        neumannHypergradEst fStoch gStoch L_g K x₂ y₂ s‖ ^ 2)
      (neumannSampleMeasure π_f π_g K) :=
    ((hEst₁.sub hEst₂).norm.aestronglyMeasurable).pow 2
  let q := 1 - μ_g / L_g
  let Ψ : Fin K → ℝ := fun k ↦
    (2 * L_fx ^ 2 +
      6 * ((K : ℝ) / L_g) ^ 2 * C_gxy ^ 2 * L_fy ^ 2 * (q ^ 2) ^ k.val +
      6 * ((K : ℝ) / L_g) ^ 2 * C_fy ^ 2 * L_gxy ^ 2 * (q ^ 2) ^ k.val +
      6 * ((K : ℝ) / L_g) ^ 2 * C_gxy ^ 2 * C_fy ^ 2 * (L_gyy / L_g) ^ 2 *
        ((k.val : ℝ) ^ 2 * (q ^ 2) ^ (k.val - 1))) *
      (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2)
  refine Integrable.of_bound haesm (∑ k : Fin K, Ψ k) (Filter.Eventually.of_forall fun s ↦ ?_)
  have hpt := pointwise_neumannHypergradEst_sub_sq_le hμ_g hμL hL_gxy0 hL_gyy0
    hg_cd hg_conv hg_sm hL_fx hL_fy hC_fy hC_gxy hL_gxy hL_gyy x₁ y₁ x₂ y₂ s
  have hΨ_nonneg : ∀ k : Fin K, 0 ≤ Ψ k := fun k ↦ by
    have hL_pos : 0 < L_g := hμ_g.trans hμL
    have hq0 : 0 ≤ q := sub_nonneg.mpr ((div_le_one hL_pos).mpr hμL.le)
    dsimp only [Ψ]; positivity
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact hpt.trans (Finset.single_le_sum (fun k _ ↦ hΨ_nonneg k) (Finset.mem_univ s.2.2))

/-- Mean-square smoothness bound of the `K`-truncated Neumann stochastic hypergradient estimator
(Khanduri, Zeng, Hong, Wai, Wang, and Yang, NeurIPS 2021). -/
theorem integral_norm_neumannHypergradEst_sub_sq_le
    {π_f : Measure Ξ} {π_g : Measure Ζ} {K : ℕ}
    [IsProbabilityMeasure π_f] [IsProbabilityMeasure π_g] [NeZero K]
    {fStoch : Ξ → E → F → ℝ} {gStoch : Ζ → E → F → ℝ}
    {L_fx L_fy C_fy μ_g L_g L_gxy L_gyy C_gxy : ℝ}
    (hμ_g : 0 < μ_g) (hμL : μ_g < L_g)
    (hL_gxy0 : 0 ≤ L_gxy) (hL_gyy0 : 0 ≤ L_gyy)
    (hg_cd : ∀ z x, ContDiff ℝ 2 (gStoch z x))
    (hg_conv : ∀ z x, StrongConvexOn univ μ_g (gStoch z x))
    (hg_sm : ∀ z x y' y'', ‖partialGradY (gStoch z) x y' - partialGradY (gStoch z) x y''‖ ≤
      L_g * ‖y' - y''‖)
    (hL_fx : ∀ ξ x₁ y₁ x₂ y₂,
      ‖partialGradX (fStoch ξ) x₁ y₁ - partialGradX (fStoch ξ) x₂ y₂‖ ≤
        L_fx * ‖WithLp.toLp 2 (x₁ - x₂, y₁ - y₂)‖)
    (hL_fy : ∀ ξ x₁ y₁ x₂ y₂,
      ‖partialGradY (fStoch ξ) x₁ y₁ - partialGradY (fStoch ξ) x₂ y₂‖ ≤
        L_fy * ‖WithLp.toLp 2 (x₁ - x₂, y₁ - y₂)‖)
    (hC_fy : ∀ ξ x y, ‖partialGradY (fStoch ξ) x y‖ ≤ C_fy)
    (hC_gxy : ∀ z x y, ‖partialHessXY (gStoch z) x y‖ ≤ C_gxy)
    (hL_gxy : ∀ z x₁ y₁ x₂ y₂,
      ‖partialHessXY (gStoch z) x₁ y₁ - partialHessXY (gStoch z) x₂ y₂‖ ≤
        L_gxy * ‖WithLp.toLp 2 (x₁ - x₂, y₁ - y₂)‖)
    (hL_gyy : ∀ z x₁ y₁ x₂ y₂,
      ‖partialHessYY (gStoch z) x₁ y₁ - partialHessYY (gStoch z) x₂ y₂‖ ≤
        L_gyy * ‖WithLp.toLp 2 (x₁ - x₂, y₁ - y₂)‖)
    (x₁ : E) (y₁ : F) (x₂ : E) (y₂ : F)
    (hEst₁ : Integrable (neumannHypergradEst fStoch gStoch L_g K x₁ y₁)
      (neumannSampleMeasure π_f π_g K))
    (hEst₂ : Integrable (neumannHypergradEst fStoch gStoch L_g K x₂ y₂)
      (neumannSampleMeasure π_f π_g K)) :
    (∫ s, ‖neumannHypergradEst fStoch gStoch L_g K x₁ y₁ s -
        neumannHypergradEst fStoch gStoch L_g K x₂ y₂ s‖ ^ 2
        ∂neumannSampleMeasure π_f π_g K) ≤
      neumannLipSqConst L_fx L_fy C_fy μ_g L_g L_gxy L_gyy C_gxy K *
        (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2) := by
  have hsq_int := integrable_norm_neumannHypergradEst_sub_sq hμ_g hμL
    hL_gxy0 hL_gyy0 hg_cd hg_conv hg_sm hL_fx hL_fy hC_fy hC_gxy hL_gxy hL_gyy
    x₁ y₁ x₂ y₂ hEst₁ hEst₂
  let q := 1 - μ_g / L_g
  let w : Fin K → ℝ := fun k ↦
    2 * L_fx ^ 2 +
      6 * ((K : ℝ) / L_g) ^ 2 * C_gxy ^ 2 * L_fy ^ 2 * (q ^ 2) ^ k.val +
      6 * ((K : ℝ) / L_g) ^ 2 * C_fy ^ 2 * L_gxy ^ 2 * (q ^ 2) ^ k.val +
      6 * ((K : ℝ) / L_g) ^ 2 * C_gxy ^ 2 * C_fy ^ 2 * (L_gyy / L_g) ^ 2 *
        ((k.val : ℝ) ^ 2 * (q ^ 2) ^ (k.val - 1))
  let D2 : ℝ := ‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2
  let μ_ζ : Measure (Fin (K + 1) → Ζ) := Measure.pi fun _ : Fin (K + 1) ↦ π_g
  have hw_snd : Integrable (fun p : (Fin (K + 1) → Ζ) × Fin K ↦ w p.2 * D2)
      (μ_ζ.prod (uniformFinMeasure K)) :=
    (Integrable.of_finite (f := fun k ↦ w k * D2)).comp_snd μ_ζ
  have hw_int : Integrable (fun s : NeumannSample Ξ Ζ K ↦ w s.2.2 * D2)
      (neumannSampleMeasure π_f π_g K) := by
    rw [neumannSampleMeasure_def]
    exact hw_snd.comp_snd π_f
  have hmono : (∫ s, ‖neumannHypergradEst fStoch gStoch L_g K x₁ y₁ s -
        neumannHypergradEst fStoch gStoch L_g K x₂ y₂ s‖ ^ 2
        ∂neumannSampleMeasure π_f π_g K) ≤
      ∫ s, w s.2.2 * D2 ∂neumannSampleMeasure π_f π_g K :=
    integral_mono hsq_int hw_int fun s ↦
      pointwise_neumannHypergradEst_sub_sq_le hμ_g hμL hL_gxy0 hL_gyy0
        hg_cd hg_conv hg_sm hL_fx hL_fy hC_fy hC_gxy hL_gxy hL_gyy x₁ y₁ x₂ y₂ s
  have hrhs_eq : (∫ s, w s.2.2 * D2 ∂neumannSampleMeasure π_f π_g K) =
      ((K : ℝ)⁻¹ * ∑ k : Fin K, w k) * D2 := by
    rw [neumannSampleMeasure_def]
    change (∫ s, w s.2.2 * D2 ∂π_f.prod (μ_ζ.prod (uniformFinMeasure K))) = _
    rw [integral_prod _ (hw_snd.comp_snd π_f)]
    have hinner : ∀ _ξ : Ξ, (∫ p : (Fin (K + 1) → Ζ) × Fin K, w p.2 * D2
        ∂μ_ζ.prod (uniformFinMeasure K)) =
        ((K : ℝ)⁻¹ * ∑ k : Fin K, w k) * D2 := fun _ ↦ by
      rw [integral_prod _ hw_snd]
      have hk_eq : (∫ k : Fin K, w k * D2 ∂uniformFinMeasure K) =
          ((K : ℝ)⁻¹ * ∑ k : Fin K, w k) * D2 := by
        rw [integral_uniformFinMeasure, smul_eq_mul, ← Finset.sum_mul, mul_assoc]
      rw [integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ hk_eq),
        integral_const, probReal_univ, one_smul]
    rw [integral_congr_ae (Filter.Eventually.of_forall hinner),
      integral_const, probReal_univ, one_smul]
  calc (∫ s, ‖neumannHypergradEst fStoch gStoch L_g K x₁ y₁ s -
          neumannHypergradEst fStoch gStoch L_g K x₂ y₂ s‖ ^ 2
          ∂neumannSampleMeasure π_f π_g K)
      ≤ ((K : ℝ)⁻¹ * ∑ k : Fin K, w k) * D2 := hmono.trans_eq hrhs_eq
    _ ≤ neumannLipSqConst L_fx L_fy C_fy μ_g L_g L_gxy L_gyy C_gxy K * D2 :=
        mul_le_mul_of_nonneg_right (sum_neumann_weights_le hμ_g hμL) (by positivity)

/-- `L¹` expected-norm smoothness bound of `neumannHypergradEst`, obtained from the mean-square
smoothness bound via Jensen's inequality on the probability space `neumannSampleMeasure`. -/
theorem integral_norm_neumannHypergradEst_sub_le
    {π_f : Measure Ξ} {π_g : Measure Ζ} {K : ℕ}
    [IsProbabilityMeasure π_f] [IsProbabilityMeasure π_g] [NeZero K]
    {fStoch : Ξ → E → F → ℝ} {gStoch : Ζ → E → F → ℝ}
    {L_fx L_fy C_fy μ_g L_g L_gxy L_gyy C_gxy : ℝ}
    (hμ_g : 0 < μ_g) (hμL : μ_g < L_g)
    (hL_gxy0 : 0 ≤ L_gxy) (hL_gyy0 : 0 ≤ L_gyy)
    (hg_cd : ∀ z x, ContDiff ℝ 2 (gStoch z x))
    (hg_conv : ∀ z x, StrongConvexOn univ μ_g (gStoch z x))
    (hg_sm : ∀ z x y' y'', ‖partialGradY (gStoch z) x y' - partialGradY (gStoch z) x y''‖ ≤
      L_g * ‖y' - y''‖)
    (hL_fx : ∀ ξ x₁ y₁ x₂ y₂,
      ‖partialGradX (fStoch ξ) x₁ y₁ - partialGradX (fStoch ξ) x₂ y₂‖ ≤
        L_fx * ‖WithLp.toLp 2 (x₁ - x₂, y₁ - y₂)‖)
    (hL_fy : ∀ ξ x₁ y₁ x₂ y₂,
      ‖partialGradY (fStoch ξ) x₁ y₁ - partialGradY (fStoch ξ) x₂ y₂‖ ≤
        L_fy * ‖WithLp.toLp 2 (x₁ - x₂, y₁ - y₂)‖)
    (hC_fy : ∀ ξ x y, ‖partialGradY (fStoch ξ) x y‖ ≤ C_fy)
    (hC_gxy : ∀ z x y, ‖partialHessXY (gStoch z) x y‖ ≤ C_gxy)
    (hL_gxy : ∀ z x₁ y₁ x₂ y₂,
      ‖partialHessXY (gStoch z) x₁ y₁ - partialHessXY (gStoch z) x₂ y₂‖ ≤
        L_gxy * ‖WithLp.toLp 2 (x₁ - x₂, y₁ - y₂)‖)
    (hL_gyy : ∀ z x₁ y₁ x₂ y₂,
      ‖partialHessYY (gStoch z) x₁ y₁ - partialHessYY (gStoch z) x₂ y₂‖ ≤
        L_gyy * ‖WithLp.toLp 2 (x₁ - x₂, y₁ - y₂)‖)
    (x₁ : E) (y₁ : F) (x₂ : E) (y₂ : F)
    (hEst₁ : Integrable (neumannHypergradEst fStoch gStoch L_g K x₁ y₁)
      (neumannSampleMeasure π_f π_g K))
    (hEst₂ : Integrable (neumannHypergradEst fStoch gStoch L_g K x₂ y₂)
      (neumannSampleMeasure π_f π_g K)) :
    (∫ s, ‖neumannHypergradEst fStoch gStoch L_g K x₁ y₁ s -
        neumannHypergradEst fStoch gStoch L_g K x₂ y₂ s‖
        ∂neumannSampleMeasure π_f π_g K) ≤
      Real.sqrt (neumannLipSqConst L_fx L_fy C_fy μ_g L_g L_gxy L_gyy C_gxy K) *
        (‖x₁ - x₂‖ + ‖y₁ - y₂‖) := by
  let μ := neumannSampleMeasure π_f π_g K
  let φ : NeumannSample Ξ Ζ K → ℝ := fun s ↦
    ‖neumannHypergradEst fStoch gStoch L_g K x₁ y₁ s -
      neumannHypergradEst fStoch gStoch L_g K x₂ y₂ s‖
  have hφ_int : Integrable φ μ := (hEst₁.sub hEst₂).norm
  have hφ2_int : Integrable (fun s ↦ φ s ^ 2) μ :=
    integrable_norm_neumannHypergradEst_sub_sq hμ_g hμL hL_gxy0 hL_gyy0
      hg_cd hg_conv hg_sm hL_fx hL_fy hC_fy hC_gxy hL_gxy hL_gyy x₁ y₁ x₂ y₂ hEst₁ hEst₂
  let m : ℝ := ∫ s, φ s ∂μ
  have hm0 : 0 ≤ m := integral_nonneg fun _ ↦ norm_nonneg _
  have hm_sq : m ^ 2 ≤ ∫ s, φ s ^ 2 ∂μ := by
    have hvar_nonneg : 0 ≤ ∫ s, (φ s - m) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    have hexpand : (fun s ↦ (φ s - m) ^ 2) = fun s ↦ (φ s ^ 2 - 2 * m * φ s) + m ^ 2 := by
      ext s; ring
    have hint1 : Integrable (fun s ↦ φ s ^ 2 - 2 * m * φ s) μ :=
      hφ2_int.sub (hφ_int.const_mul (2 * m))
    rw [hexpand, integral_add hint1 (integrable_const (m ^ 2)),
      integral_sub hφ2_int (hφ_int.const_mul (2 * m)), integral_const_mul,
      integral_const, probReal_univ, one_smul] at hvar_nonneg
    change 0 ≤ (∫ s, φ s ^ 2 ∂μ) - 2 * m * m + m ^ 2 at hvar_nonneg
    nlinarith
  have hl2 := integral_norm_neumannHypergradEst_sub_sq_le hμ_g hμL hL_gxy0 hL_gyy0
    hg_cd hg_conv hg_sm hL_fx hL_fy hC_fy hC_gxy hL_gxy hL_gyy x₁ y₁ x₂ y₂ hEst₁ hEst₂
  let C := neumannLipSqConst L_fx L_fy C_fy μ_g L_g L_gxy L_gyy C_gxy K
  have hC0 : 0 ≤ C := neumannLipSqConst_nonneg hμ_g hμL K
  have hsq_rhs : m ^ 2 ≤ (Real.sqrt C * (‖x₁ - x₂‖ + ‖y₁ - y₂‖)) ^ 2 := by
    calc m ^ 2
        ≤ C * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2) := hm_sq.trans hl2
      _ ≤ C * (‖x₁ - x₂‖ + ‖y₁ - y₂‖) ^ 2 :=
          mul_le_mul_of_nonneg_left
            (by nlinarith [norm_nonneg (x₁ - x₂), norm_nonneg (y₁ - y₂)]) hC0
      _ = (Real.sqrt C * (‖x₁ - x₂‖ + ‖y₁ - y₂‖)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hC0]
  have hrhs0 : 0 ≤ Real.sqrt C * (‖x₁ - x₂‖ + ‖y₁ - y₂‖) := by positivity
  nlinarith

end NeumannSmoothnessBounds

/-! ### 3. Random-Hessian Joint Non-Vacuity Witness on `ℝ` -/

section RealRandomHessianWitness

private lemma gradient_linear_real' (a b x : ℝ) :
    gradient (fun z : ℝ ↦ a * z + b) x = a := by
  have hd : HasDerivAt (fun z : ℝ ↦ a * z + b) a x := by
    simpa only [mul_one, add_zero] using ((hasDerivAt_id' x).const_mul a).add_const b
  exact hd.hasGradientAt'.gradient

private lemma gradient_quad_real' (a c x y : ℝ) :
    gradient (fun z : ℝ ↦ a * (z ^ 2 / 2) - c * x * z) y = a * y - c * x := by
  have hd : HasDerivAt (fun z : ℝ ↦ a * (z ^ 2 / 2) - c * x * z) (a * y - c * x) y := by
    have h1 : HasDerivAt (fun z : ℝ ↦ z ^ 2 / 2) y y := by
      simpa using (((hasDerivAt_pow 2 y).div_const 2).congr_deriv (by ring))
    have h2 : HasDerivAt (fun z : ℝ ↦ c * x * z) (c * x) y := by
      simpa only [mul_one] using (hasDerivAt_id' y).const_mul (c * x)
    exact (h1.const_mul a).sub h2
  exact hd.hasGradientAt'.gradient

/-- **Non-constant random-Hessian witness instantiating all smooth and Neumann estimator
hypotheses**: on `Ξ = Fin 2`, `Ζ = Fin 2`, `G(x, y; ζ) = (1 + σ(ζ)/2)(y²/2) - x y` has distinct
strongly convex Hessians `3/2` (`ζ = 0`) and `1/2` (`ζ = 1`) with `0 < μ_g = 1/2 < L_g = 3/2`,
jointly satisfying both the exponential bias bound and the mean-square smoothness bound. -/
theorem exists_stochastic_bilevel_neumann_witness (K : ℕ) [NeZero K] :
    ∃ (f g : ℝ → ℝ → ℝ) (fStoch : Fin 2 → ℝ → ℝ → ℝ) (gStoch : Fin 2 → ℝ → ℝ → ℝ),
      partialHessYY (gStoch 0) 0 0 ≠ partialHessYY (gStoch 1) 0 0 ∧
      (∀ z x, StrongConvexOn univ (1 / 2 : ℝ) (gStoch z x)) ∧
      (∀ x y,
        ‖surrogateHypergrad f g x y -
          ∫ s, neumannHypergradEst fStoch gStoch (3 / 2) K x y s
            ∂neumannSampleMeasure (uniformFinMeasure 2) (uniformFinMeasure 2) K‖ ≤
          2 * (2 / 3 : ℝ) ^ K) ∧
      (∀ x₁ y₁ x₂ y₂,
        (∫ s, ‖neumannHypergradEst fStoch gStoch (3 / 2) K x₁ y₁ s -
            neumannHypergradEst fStoch gStoch (3 / 2) K x₂ y₂ s‖ ^ 2
            ∂neumannSampleMeasure (uniformFinMeasure 2) (uniformFinMeasure 2) K) ≤
          neumannLipSqConst 0 0 1 (1 / 2) (3 / 2) 0 0 1 K *
            (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2)) := by
  let rad : Fin 2 → ℝ := fun ζ ↦ if ζ.val = 0 then 1 else -1
  let f : ℝ → ℝ → ℝ := fun _ y ↦ y
  let g : ℝ → ℝ → ℝ := fun x y ↦ y ^ 2 / 2 - x * y
  let fStoch : Fin 2 → ℝ → ℝ → ℝ := fun _ _ y ↦ y
  let gStoch : Fin 2 → ℝ → ℝ → ℝ := fun ζ x y ↦
    (1 + rad ζ / 2) * (y ^ 2 / 2) - x * y
  have ha_ge : ∀ ζ : Fin 2, (1 / 2 : ℝ) ≤ 1 + rad ζ / 2 := by
    intro ζ; fin_cases ζ <;> norm_num [rad]
  have ha_le : ∀ ζ : Fin 2, 1 + rad ζ / 2 ≤ (3 / 2 : ℝ) := by
    intro ζ; fin_cases ζ <;> norm_num [rad]
  have hg_gy : ∀ ζ x y, gradient (gStoch ζ x) y = (1 + rad ζ / 2) * y - x :=
    fun ζ x y ↦ by simpa [gStoch] using gradient_quad_real' (1 + rad ζ / 2) 1 x y
  have hg_yy : ∀ ζ x y, partialHessYY (gStoch ζ) x y =
      (1 + rad ζ / 2) • ContinuousLinearMap.id ℝ ℝ := fun ζ x y ↦ by
    rw [partialHessYY_apply, show gradient (gStoch ζ x) =
      fun y' ↦ (1 + rad ζ / 2) * y' - x from funext (hg_gy ζ x)]
    have hd : HasDerivAt (fun y' : ℝ ↦ (1 + rad ζ / 2) * y' - x)
        (1 + rad ζ / 2) y := by
      simpa only [mul_one, sub_zero] using
        ((hasDerivAt_id' y).const_mul (1 + rad ζ / 2)).sub_const x
    rw [hd.hasFDerivAt.fderiv]
    ext
    simp
  have hg_xy : ∀ ζ x y, partialHessXY (gStoch ζ) x y = (-1 : ℝ) • ContinuousLinearMap.id ℝ ℝ :=
    fun ζ x y ↦ by
      rw [partialHessXY_apply, show (fun x' ↦ gradient (gStoch ζ x') y) =
        fun x' ↦ (1 + rad ζ / 2) * y - x' from funext fun x' ↦ hg_gy ζ x' y]
      have hd : HasDerivAt (fun x' : ℝ ↦ (1 + rad ζ / 2) * y - x') (-1) x := by
        have hd0 : HasDerivAt (fun x' : ℝ ↦ (1 + rad ζ / 2) * y - x') (0 - 1) x :=
          (hasDerivAt_const x ((1 + rad ζ / 2) * y)).sub (hasDerivAt_id' x)
        simpa only [zero_sub] using hd0
      have hfd : fderiv ℝ (fun x' : ℝ ↦ (1 + rad ζ / 2) * y - x') x =
          (-1 : ℝ) • ContinuousLinearMap.id ℝ ℝ := by
        rw [hd.hasFDerivAt.fderiv]
        ext
        simp
      rw [hfd, map_smul, ContinuousLinearMap.adjoint_id]
  have hg_conv : ∀ ζ x, StrongConvexOn univ (1 / 2 : ℝ) (gStoch ζ x) := fun ζ x ↦ by
    refine strongConvexOn_of_deriv2_ge convex_univ
      (g := fun y ↦ (1 + rad ζ / 2) * y - x)
      (g' := fun _ ↦ 1 + rad ζ / 2) (fun y _ ↦ ?_) (fun y _ ↦ ?_) (fun _ _ ↦ ha_ge ζ)
    · exact HasGradientAt.hasDerivAt'
        (by rw [← hg_gy ζ x y]; exact
          ((by dsimp [gStoch]; fun_prop : DifferentiableAt ℝ (gStoch ζ x) y)).hasGradientAt)
    · simpa only [mul_one, sub_zero] using
        ((hasDerivAt_id' y).const_mul (1 + rad ζ / 2)).sub_const x
  have hg_sm : ∀ ζ x y₁ y₂, ‖partialGradY (gStoch ζ) x y₁ - partialGradY (gStoch ζ) x y₂‖ ≤
      (3 / 2 : ℝ) * ‖y₁ - y₂‖ := fun ζ x y₁ y₂ ↦ by
    simp only [partialGradY_apply, hg_gy, sub_sub_sub_cancel_right, ← mul_sub, norm_mul]
    have h0 : 0 ≤ 1 + rad ζ / 2 := by linarith [ha_ge ζ]
    rw [Real.norm_of_nonneg h0]
    exact mul_le_mul_of_nonneg_right (ha_le ζ) (norm_nonneg _)
  have hg_cd : ∀ ζ x, ContDiff ℝ 2 (gStoch ζ x) := fun ζ x ↦ by dsimp [gStoch]; fun_prop
  have hfx_s : ∀ ξ x y, partialGradX (fStoch ξ) x y = 0 := fun _ x y ↦ by
    rw [partialGradX_apply]
    exact (hasDerivAt_const x y).hasGradientAt'.gradient
  have hfy_s : ∀ ξ x y, partialGradY (fStoch ξ) x y = 1 := fun _ _ y ↦ by
    rw [partialGradY_apply]
    simpa [fStoch] using gradient_linear_real' 1 0 y
  have hfy_det : ∀ x y, partialGradY f x y = 1 := fun _ y ↦ by
    rw [partialGradY_apply]
    simpa [f] using gradient_linear_real' 1 0 y
  refine ⟨f, g, fStoch, gStoch, ?_, hg_conv, ?_, ?_⟩
  · intro heq
    have h1 := DFunLike.congr_fun heq 1
    rw [hg_yy, hg_yy] at h1
    simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
      mul_one, rad] at h1
    norm_num at h1
  · intro x y
    have hg_det_conv : StrongConvexOn univ (1 / 2 : ℝ) (g x) := by
      refine strongConvexOn_of_deriv2_ge convex_univ (g := fun y' ↦ y' - x) (g' := fun _ ↦ 1)
        (fun y' _ ↦ ?_) (fun y' _ ↦ ?_) (fun _ _ ↦ by norm_num)
      · have hgy' : gradient (g x) y' = y' - x := by simpa [g] using gradient_quad_real' 1 1 x y'
        exact HasGradientAt.hasDerivAt'
          (by rw [← hgy']; exact
            ((by dsimp [g]; fun_prop : DifferentiableAt ℝ (g x) y')).hasGradientAt)
      · simpa using (hasDerivAt_id' y').sub_const x
    have hg_det_sm : ∀ y₁ y₂, ‖partialGradY g x y₁ - partialGradY g x y₂‖ ≤
        (3 / 2 : ℝ) * ‖y₁ - y₂‖ := fun y₁ y₂ ↦ by
      have hgy' : ∀ y', partialGradY g x y' = y' - x := fun y' ↦ by
        rw [partialGradY_apply]
        simpa [g] using gradient_quad_real' 1 1 x y'
      rw [hgy', hgy', sub_sub_sub_cancel_right]
      linarith [norm_nonneg (y₁ - y₂)]
    have hg_det_xy : partialHessXY g x y = (-1 : ℝ) • ContinuousLinearMap.id ℝ ℝ := by
      rw [partialHessXY_apply, show (fun x' ↦ gradient (g x') y) = fun x' ↦ y - x' from
        funext fun x' ↦ by simpa [g] using gradient_quad_real' 1 1 x' y]
      have hd : HasDerivAt (fun x' : ℝ ↦ y - x') (-1) x := by
        have hd0 : HasDerivAt (fun x' : ℝ ↦ y - x') (0 - 1) x :=
          (hasDerivAt_const x y).sub (hasDerivAt_id' x)
        simpa only [zero_sub] using hd0
      have hfd : fderiv ℝ (fun x' : ℝ ↦ y - x') x = (-1 : ℝ) • ContinuousLinearMap.id ℝ ℝ := by
        rw [hd.hasFDerivAt.fderiv]; ext; simp
      rw [hfd, map_smul, ContinuousLinearMap.adjoint_id]
    have hg_det_yy : partialHessYY g x y = ContinuousLinearMap.id ℝ ℝ := by
      rw [partialHessYY_apply, show gradient (g x) = fun y' ↦ y' - x from
        funext fun y' ↦ by simpa [g] using gradient_quad_real' 1 1 x y']
      have hd : HasDerivAt (fun y' : ℝ ↦ y' - x) 1 y := (hasDerivAt_id' y).sub_const x
      rw [hd.hasFDerivAt.fderiv]; ext; simp
    have hbias := norm_surrogateHypergrad_sub_integral_neumannHypergradEst_le
      (π_f := uniformFinMeasure 2) (π_g := uniformFinMeasure 2) (K := K)
      (f := f) (g := g) (fStoch := fStoch) (gStoch := gStoch)
      (μ_g := 1 / 2) (L_g := 3 / 2) (C_fy := 1) (C_gxy := 1)
      (by norm_num) (by norm_num) x y (by dsimp [g]; fun_prop) hg_det_conv hg_det_sm
      (by rw [hfy_det]; norm_num)
      (by rw [hg_det_xy, norm_smul]; simp)
      Integrable.of_finite Integrable.of_finite Integrable.of_finite Integrable.of_finite
      (by rw [integral_uniformFinMeasure, Fin.sum_univ_two, hfx_s 0]; norm_num)
      (by rw [integral_uniformFinMeasure, Fin.sum_univ_two, hfy_s 0]; norm_num)
      (by rw [integral_uniformFinMeasure, Fin.sum_univ_two, hg_xy, hg_xy, hg_det_xy];
          ext; simp; linarith)
      (by rw [integral_uniformFinMeasure, Fin.sum_univ_two, hg_yy, hg_yy, hg_det_yy];
          ext; simp [rad]; linarith)
    calc _ ≤ (1 : ℝ) * 1 / (1 / 2) * (1 - (1 / 2) / (3 / 2)) ^ K := hbias
      _ = 2 * (2 / 3 : ℝ) ^ K := by norm_num
  · intro x₁ y₁ x₂ y₂
    exact integral_norm_neumannHypergradEst_sub_sq_le
      (π_f := uniformFinMeasure 2) (π_g := uniformFinMeasure 2) (K := K)
      (by norm_num) (by norm_num) le_rfl le_rfl
      hg_cd hg_conv hg_sm
      (fun ξ u₁ v₁ u₂ v₂ ↦ by rw [hfx_s ξ, hfx_s ξ]; simp)
      (fun ξ u₁ v₁ u₂ v₂ ↦ by rw [hfy_s ξ, hfy_s ξ]; simp)
      (fun ξ u v ↦ by rw [hfy_s ξ]; norm_num)
      (fun ζ u v ↦ by rw [hg_xy, norm_smul]; simp)
      (fun ζ u₁ v₁ u₂ v₂ ↦ by rw [hg_xy, hg_xy]; simp)
      (fun ζ u₁ v₁ u₂ v₂ ↦ by rw [hg_yy, hg_yy]; simp)
      x₁ y₁ x₂ y₂
      (integrable_neumannHypergradEst _ x₁ y₁
        Integrable.of_finite Integrable.of_finite Integrable.of_finite Integrable.of_finite)
      (integrable_neumannHypergradEst _ x₂ y₂
        Integrable.of_finite Integrable.of_finite Integrable.of_finite Integrable.of_finite)

end RealRandomHessianWitness

end Optimization.Bilevel
