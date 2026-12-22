/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.RandomMatrix.GaussianComparison

import PaperLib.Probability.RandomMatrix.SmoothMinimax
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Gordon's Min-Max Gaussian Process Comparison

Finite-index Gordon Min-Max Gaussian process comparison via smooth softmin-of-softmax
interpolation and Gaussian integration by parts, together with singleton-index boundary cases.

## Main declarations

* `ProbabilityTheory.integral_inf'_sup'_ge_of_gordon_pi_gaussianReal`:
  finite-index Gordon Min-Max comparison `𝔼[inf_u sup_v Y_{u,v}] ≤ 𝔼[inf_u sup_v X_{u,v}]`
  under `𝔼[X_{u,v}^2] = 𝔼[Y_{u,v}^2]`, `𝔼[(Y_{u,v} - Y_{u,v'})^2] ≤ 𝔼[(X_{u,v} - X_{u,v'})^2]`,
  and `𝔼[(X_{u,v} - X_{u',v'})^2] ≤ 𝔼[(Y_{u,v} - Y_{u',v'})^2]` for `u ≠ u'`.
* `ProbabilityTheory.integral_inf'_sup'_ge_of_gordon_singleton_left`,
  `ProbabilityTheory.integral_inf'_sup'_ge_of_gordon_singleton_right`:
  singleton-index specializations of Gordon's Min-Max comparison.

## References

* Hang Zhang, Afshin Abdi, Faramarz Fekri, *Compressive Sensing with a Multiple Convex Sets
  Domain*, arXiv:1901.07512 (2019) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped BigOperators Matrix NNReal RealInnerProductSpace

namespace ProbabilityTheory

section FiniteGordonMinMax

private lemma abs_sub_le_two_mul {x y B : ℝ} (hx : |x| ≤ B) (hy : |y| ≤ B) :
    |x - y| ≤ 2 * B := by
  calc |x - y| ≤ |x| + |y| := abs_sub x y
    _ ≤ B + B := add_le_add hx hy
    _ = 2 * B := by ring

private lemma abs_unit_comb_le' {a b x y : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    |a * x + b * y| ≤ |x| + |y| := by
  calc |a * x + b * y| ≤ |a| * |x| + |b| * |y| :=
        (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
    _ ≤ 1 * |x| + 1 * |y| := by gcongr
    _ = |x| + |y| := by ring

private lemma integral_smoothMinimax_ibp_factor {I J ι : Type*} [Fintype I] [Nonempty I]
    [Fintype J] [Nonempty J] [Fintype ι]
    (C : I → J → ι → ℝ) (y : I → J → ℝ) (s α β : ℝ) (hα : 0 < α) (hβ : 0 < β) :
    let μ : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal 0 1
    let Z : (ι → ℝ) → I → J → ℝ := fun g u v ↦ s * (∑ a : ι, C u v a * g a) + y u v
    ∫ g, (∑ u : I, ∑ v : J, ∑ a : ι, C u v a *
      (g a * smoothMinimaxWeight α β (Z g) u v)) ∂μ =
      ∫ g, (1 / 2 : ℝ) * s * ∑ a : ι,
        (-(α * ∑ u : I, ∑ u' : I,
            softminWeight α (fun i ↦ lseMax β (Z g i)) u *
              softminWeight α (fun i ↦ lseMax β (Z g i)) u' *
              (∑ v : J, lseMaxWeight β (Z g u) v * C u v a -
                ∑ v' : J, lseMaxWeight β (Z g u') v' * C u' v' a) ^ 2) +
          β * ∑ u : I, softminWeight α (fun i ↦ lseMax β (Z g i)) u * ∑ v : J, ∑ v' : J,
            lseMaxWeight β (Z g u) v * lseMaxWeight β (Z g u) v' *
              (C u v a - C u v' a) ^ 2) ∂μ := by
  intro μ Z
  have hibp := integral_smoothMinimax_exp_ibp_factor C y s α β 0 hα hβ le_rfl
  dsimp only at hibp
  simp only [neg_zero, zero_mul, Real.exp_zero, one_mul, sub_zero] at hibp
  refine hibp.trans (integral_congr_ae (ae_of_all _ fun g ↦ ?_))
  have hrow := smoothMinimax_hessian_eq_row_mean α β (Z g) C
  dsimp only [Z] at hrow
  exact (congrArg (s * ·) hrow).trans (by ring)

private lemma integrable_gordon_quad_single
    {I J ι₁ ι₂ ι : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    [Fintype ι₁] [Fintype ι₂] [Fintype ι]
    (Z : (ι₁ → ℝ) × (ι₂ → ℝ) → I → J → ℝ) (hZ : ∀ u v, Continuous (fun p ↦ Z p u v))
    (C : I → J → ι → ℝ) (c0 α β : ℝ) :
    Integrable (fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦
      c0 * ∑ c : ι,
        (-(α * ∑ u : I, ∑ u' : I,
            softminWeight α (fun i ↦ lseMax β (Z p i)) u *
              softminWeight α (fun i ↦ lseMax β (Z p i)) u' *
              (∑ v : J, lseMaxWeight β (Z p u) v * C u v c -
                ∑ v' : J, lseMaxWeight β (Z p u') v' * C u' v' c) ^ 2) +
          β * ∑ u : I, softminWeight α (fun i ↦ lseMax β (Z p i)) u * ∑ v : J, ∑ v' : J,
            lseMaxWeight β (Z p u) v * lseMaxWeight β (Z p u) v' *
              (C u v c - C u v' c) ^ 2))
      ((Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1).prod
        (Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1)) := by
  classical
  have hp_cont := fun u v ↦ continuous_lseMaxWeight β (hZ u) v
  have hq_cont := fun u ↦ continuous_softminWeight α β hZ u
  set SC : ℝ := ∑ c : ι, ∑ u : I, ∑ v : J, |C u v c|
  set K : ℝ := |c0| * ((Fintype.card ι : ℝ) *
    (|α| * ((Fintype.card I : ℝ) * (Fintype.card I : ℝ) * (2 * SC) ^ 2) +
      |β| * ((Fintype.card I : ℝ) * (Fintype.card J : ℝ) * (Fintype.card J : ℝ) *
        (2 * SC) ^ 2)))
  refine (integrable_const K).mono' (by fun_prop : Continuous _).aestronglyMeasurable
    (ae_of_all _ fun p ↦ ?_)
  have hC_le (c : ι) (u : I) (v : J) : |C u v c| ≤ SC :=
    (Finset.single_le_sum (f := fun w : J ↦ |C u w c|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ v)).trans <|
      (Finset.single_le_sum (f := fun u' : I ↦ ∑ w : J, |C u' w c|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ u)).trans
        (Finset.single_le_sum (f := fun c' : ι ↦ ∑ u' : I, ∑ w : J, |C u' w c'|)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
          (Finset.mem_univ c))
  have hM_le (c : ι) (u : I) : |∑ v : J, lseMaxWeight β (Z p u) v * C u v c| ≤ SC := by
    calc |∑ v : J, lseMaxWeight β (Z p u) v * C u v c|
        ≤ ∑ v : J, |lseMaxWeight β (Z p u) v * C u v c| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ v : J, |C u v c| := Finset.sum_le_sum fun v _ ↦ by
          rw [abs_mul, abs_of_nonneg (lseMaxWeight_nonneg β (Z p u) v)]
          exact mul_le_of_le_one_left (abs_nonneg _) (lseMaxWeight_le_one β (Z p u) v)
      _ ≤ SC := (Finset.single_le_sum (f := fun u' : I ↦ ∑ w : J, |C u' w c|)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ u)).trans
          (Finset.single_le_sum (f := fun c' : ι ↦ ∑ u' : I, ∑ w : J, |C u' w c'|)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
            (Finset.mem_univ c))
  rw [Real.norm_eq_abs, abs_mul]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (abs_nonneg _)
  calc ∑ c : ι, |-(α * ∑ u : I, ∑ u' : I, softminWeight α (fun i ↦ lseMax β (Z p i)) u *
            softminWeight α (fun i ↦ lseMax β (Z p i)) u' *
            (∑ v : J, lseMaxWeight β (Z p u) v * C u v c -
              ∑ v' : J, lseMaxWeight β (Z p u') v' * C u' v' c) ^ 2) +
          β * ∑ u : I, softminWeight α (fun i ↦ lseMax β (Z p i)) u * ∑ v : J, ∑ v' : J,
            lseMaxWeight β (Z p u) v * lseMaxWeight β (Z p u) v' * (C u v c - C u v' c) ^ 2|
      ≤ ∑ c : ι, (|α| * ((Fintype.card I : ℝ) * (Fintype.card I : ℝ) * (2 * SC) ^ 2) +
          |β| * ((Fintype.card I : ℝ) * (Fintype.card J : ℝ) * (Fintype.card J : ℝ) *
            (2 * SC) ^ 2)) := by
        refine Finset.sum_le_sum fun c _ ↦ (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_neg, abs_mul]
          refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
            (abs_nonneg _)
          calc ∑ u : I, |∑ u' : I, softminWeight α (fun i ↦ lseMax β (Z p i)) u *
                  softminWeight α (fun i ↦ lseMax β (Z p i)) u' *
                  (∑ v : J, lseMaxWeight β (Z p u) v * C u v c -
                    ∑ v' : J, lseMaxWeight β (Z p u') v' * C u' v' c) ^ 2|
              ≤ ∑ u : I, ∑ u' : I, (2 * SC) ^ 2 :=
                Finset.sum_le_sum fun u _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans
                  (Finset.sum_le_sum fun u' _ ↦ by
                    rw [abs_mul, abs_mul,
                      abs_of_nonneg (softminWeight_nonneg _ _ u),
                      abs_of_nonneg (softminWeight_nonneg _ _ u'), abs_sq, ← sq_abs]
                    have h1 : softminWeight α (fun i ↦ lseMax β (Z p i)) u *
                        softminWeight α (fun i ↦ lseMax β (Z p i)) u' ≤ 1 :=
                      (mul_le_mul (softminWeight_le_one _ _ u) (softminWeight_le_one _ _ u')
                        (softminWeight_nonneg _ _ u') zero_le_one).trans_eq (one_mul 1)
                    exact (mul_le_of_le_one_left (sq_nonneg _) h1).trans
                      (pow_le_pow_left₀ (abs_nonneg _)
                        (abs_sub_le_two_mul (hM_le c u) (hM_le c u')) 2))
            _ = _ := by simp [mul_assoc]
        · rw [abs_mul]
          refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
            (abs_nonneg _)
          calc ∑ u : I, |softminWeight α (fun i ↦ lseMax β (Z p i)) u * ∑ v : J, ∑ v' : J,
                  lseMaxWeight β (Z p u) v * lseMaxWeight β (Z p u) v' *
                    (C u v c - C u v' c) ^ 2|
              ≤ ∑ u : I, ∑ v : J, ∑ v' : J, (2 * SC) ^ 2 :=
                Finset.sum_le_sum fun u _ ↦ by
                  rw [abs_mul, abs_of_nonneg (softminWeight_nonneg _ _ u)]
                  refine (mul_le_of_le_one_left (abs_nonneg _)
                    (softminWeight_le_one _ _ u)).trans ?_
                  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ ↦
                    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v' _ ↦ by
                      rw [abs_mul, abs_mul,
                        abs_of_nonneg (lseMaxWeight_nonneg _ _ v),
                        abs_of_nonneg (lseMaxWeight_nonneg _ _ v'), abs_sq, ← sq_abs]
                      have h1 : lseMaxWeight β (Z p u) v * lseMaxWeight β (Z p u) v' ≤ 1 :=
                        (mul_le_mul (lseMaxWeight_le_one _ _ v) (lseMaxWeight_le_one _ _ v')
                          (lseMaxWeight_nonneg _ _ v') zero_le_one).trans_eq (one_mul 1)
                      exact (mul_le_of_le_one_left (sq_nonneg _) h1).trans
                        (pow_le_pow_left₀ (abs_nonneg _)
                          (abs_sub_le_two_mul (hC_le c u v) (hC_le c u v')) 2)))
            _ = _ := by simp [mul_assoc]
    _ = _ := by simp; ring

private lemma integral_smoothMinimax_ge_of_gordon
    {I J ι₁ ι₂ : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    [Fintype ι₁] [Fintype ι₂]
    (A : I → J → ι₁ → ℝ) (B : I → J → ι₂ → ℝ)
    (hdiag : ∀ u v, ∑ a : ι₁, A u v a ^ 2 = ∑ b : ι₂, B u v b ^ 2)
    (hsame : ∀ u v₁ v₂, ∑ b : ι₂, (B u v₁ b - B u v₂ b) ^ 2 ≤
      ∑ a : ι₁, (A u v₁ a - A u v₂ a) ^ 2)
    (hdiff : ∀ u₁ u₂ v₁ v₂, u₁ ≠ u₂ →
      ∑ a : ι₁, (A u₁ v₁ a - A u₂ v₂ a) ^ 2 ≤ ∑ b : ι₂, (B u₁ v₁ b - B u₂ v₂ b) ^ 2)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∫ h, smoothMinimax α β (fun u v ↦ ∑ b : ι₂, B u v b * h b)
        ∂(Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1) ≤
      ∫ g, smoothMinimax α β (fun u v ↦ ∑ a : ι₁, A u v a * g a)
        ∂(Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1) := by
  classical
  set μ₁ : Measure (ι₁ → ℝ) := Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1
  set μ₂ : Measure (ι₂ → ℝ) := Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1
  let X : I → J → (ι₁ → ℝ) → ℝ := fun u v g ↦ ∑ a : ι₁, A u v a * g a
  let Y : I → J → (ι₂ → ℝ) → ℝ := fun u v h ↦ ∑ b : ι₂, B u v b * h b
  let Z : ℝ → (ι₁ → ℝ) × (ι₂ → ℝ) → I → J → ℝ :=
    fun θ p u v ↦ Real.cos θ * X u v p.1 + Real.sin θ * Y u v p.2
  let φ : ℝ → ℝ := fun θ ↦ ∫ p, smoothMinimax α β (Z θ p) ∂(μ₁.prod μ₂)
  have hZ_cont (θ : ℝ) (u : I) (v : J) : Continuous (fun p ↦ Z θ p u v) := by
    dsimp [Z, X, Y]; fun_prop
  have hsm_cont (θ : ℝ) : Continuous (fun p ↦ smoothMinimax α β (Z θ p)) :=
    continuous_smoothMinimax α β (hZ_cont θ)
  have hw_cont (θ : ℝ) := continuous_smoothMinimaxWeight α β (hZ_cont θ)
  have hbound_int : Integrable (fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦
      ∑ u : I, ∑ v : J, (|X u v p.1| + |Y u v p.2|)) (μ₁.prod μ₂) :=
    integrable_finsetSum Finset.univ fun u _ ↦ integrable_finsetSum Finset.univ fun v _ ↦
      ((integrable_linear_pi_gaussianReal (A u v)).comp_fst (ν := μ₂)).add
        ((integrable_linear_pi_gaussianReal (B u v)).comp_snd (μ := μ₁))
  have hF_int (θ : ℝ) : Integrable (fun p ↦ smoothMinimax α β (Z θ p)) (μ₁.prod μ₂) := by
    refine (hbound_int.add (integrable_const
      (α⁻¹ * Real.log (Fintype.card I) + β⁻¹ * Real.log (Fintype.card J)))).mono'
      (hsm_cont θ).aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_le]; simp only [Pi.add_apply]
    obtain ⟨u₀, _, hu₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun u : I ↦ Finset.univ.sup' Finset.univ_nonempty (Z θ p u))
    have hinf_le : (Finset.univ.inf' Finset.univ_nonempty fun u : I ↦
        Finset.univ.sup' Finset.univ_nonempty (Z θ p u)) ≤
        ∑ u : I, ∑ v : J, (|X u v p.1| + |Y u v p.2|) := by
      refine (Finset.inf'_le (fun u : I ↦ Finset.univ.sup' Finset.univ_nonempty (Z θ p u))
        (Finset.mem_univ u₀)).trans ?_
      obtain ⟨v₀, _, hv₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (Z θ p u₀)
      rw [hv₀]
      exact (le_abs_self _).trans <|
        (abs_unit_comb_le' (Real.abs_cos_le_one θ) (Real.abs_sin_le_one θ)).trans <|
          (Finset.single_le_sum (f := fun v : J ↦ |X u₀ v p.1| + |Y u₀ v p.2|)
            (fun _ _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _))
            (Finset.mem_univ v₀)).trans
            (Finset.single_le_sum (f := fun u : I ↦ ∑ v : J, (|X u v p.1| + |Y u v p.2|))
              (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
                add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ u₀))
    have hle_inf : -(∑ u : I, ∑ v : J, (|X u v p.1| + |Y u v p.2|)) ≤
        Finset.univ.inf' Finset.univ_nonempty fun u : I ↦
          Finset.univ.sup' Finset.univ_nonempty (Z θ p u) := by
      refine Finset.le_inf' _ _ fun u _ ↦ ?_
      obtain ⟨v₀, _, hv₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (Z θ p u)
      rw [hv₀]
      have huv : |Z θ p u v₀| ≤ ∑ u' : I, ∑ v' : J, (|X u' v' p.1| + |Y u' v' p.2|) :=
        (abs_unit_comb_le' (Real.abs_cos_le_one θ) (Real.abs_sin_le_one θ)).trans <|
          (Finset.single_le_sum (f := fun v : J ↦ |X u v p.1| + |Y u v p.2|)
            (fun _ _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _))
            (Finset.mem_univ v₀)).trans
            (Finset.single_le_sum (f := fun u' : I ↦ ∑ v' : J, (|X u' v' p.1| + |Y u' v' p.2|))
              (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
                add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ u))
      linarith [(abs_le.mp huv).1]
    have hαc : 0 ≤ α⁻¹ * Real.log (Fintype.card I) :=
      mul_nonneg (inv_nonneg.mpr hα.le) (Real.log_nonneg (Nat.one_le_cast.mpr Fintype.card_pos))
    have hlow := inf'_sub_le_smoothMinimax hα hβ (Z θ p)
    have hhigh := smoothMinimax_le_inf'_add hα hβ (Z θ p)
    refine ⟨?_, ?_⟩
    · calc -((∑ u : I, ∑ v : J, (|X u v p.1| + |Y u v p.2|)) +
            (α⁻¹ * Real.log (Fintype.card I) + β⁻¹ * Real.log (Fintype.card J)))
          = -(∑ u : I, ∑ v : J, (|X u v p.1| + |Y u v p.2|)) -
              (α⁻¹ * Real.log (Fintype.card I) + β⁻¹ * Real.log (Fintype.card J)) := by ring
        _ ≤ (Finset.univ.inf' Finset.univ_nonempty fun u : I ↦
              Finset.univ.sup' Finset.univ_nonempty (Z θ p u)) -
            (α⁻¹ * Real.log (Fintype.card I) + β⁻¹ * Real.log (Fintype.card J)) :=
            sub_le_sub_right hle_inf _
        _ ≤ smoothMinimax α β (Z θ p) := hlow
    · calc smoothMinimax α β (Z θ p)
          ≤ (Finset.univ.inf' Finset.univ_nonempty fun u : I ↦
              Finset.univ.sup' Finset.univ_nonempty (Z θ p u)) +
              β⁻¹ * Real.log (Fintype.card J) := hhigh
        _ ≤ (∑ u : I, ∑ v : J, (|X u v p.1| + |Y u v p.2|)) +
              (α⁻¹ * Real.log (Fintype.card I) + β⁻¹ * Real.log (Fintype.card J)) := by
            linarith [hinf_le, hαc]
  let F' : ℝ → (ι₁ → ℝ) × (ι₂ → ℝ) → ℝ := fun θ p ↦
    ∑ u : I, ∑ v : J,
      smoothMinimaxWeight α β (Z θ p) u v *
        (-Real.sin θ * X u v p.1 + Real.cos θ * Y u v p.2)
  have hderiv_φ (θ : ℝ) : HasDerivAt φ (∫ p, F' θ p ∂(μ₁.prod μ₂)) θ := by
    have hF'_cont : Continuous (F' θ) := by
      have h1 := hw_cont θ; dsimp only [F', X, Y]; fun_prop
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Set.univ) Filter.univ_mem
      (Filter.Eventually.of_forall fun t ↦ (hsm_cont t).aestronglyMeasurable)
      (hF_int θ) hF'_cont.aestronglyMeasurable (ae_of_all _ fun p t _ ↦ ?_) hbound_int
      (ae_of_all _ fun p t _ ↦ hasDerivAt_smoothMinimax hα hβ fun u v ↦
        ((Real.hasDerivAt_cos t).mul_const (X u v p.1)).add
          ((Real.hasDerivAt_sin t).mul_const (Y u v p.2)))).2
    rw [Real.norm_eq_abs]
    refine (abs_sum_smoothMinimaxWeight_le α β (Z t p) _).trans
      (Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ ?_)
    exact abs_unit_comb_le' (by rw [abs_neg]; exact Real.abs_sin_le_one t) (Real.abs_cos_le_one t)
  have hderiv_nonpos (θ : ℝ) (hθ : θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2)) : deriv φ θ ≤ 0 := by
    rw [(hderiv_φ θ).deriv]
    let quadB : (ι₁ → ℝ) × (ι₂ → ℝ) → ℝ := fun p ↦
      (1 / 2 : ℝ) * Real.sin θ * Real.cos θ * ∑ b : ι₂,
        (-(α * ∑ u : I, ∑ u' : I,
            softminWeight α (fun i ↦ lseMax β (Z θ p i)) u *
              softminWeight α (fun i ↦ lseMax β (Z θ p i)) u' *
              (∑ v : J, lseMaxWeight β (Z θ p u) v * B u v b -
                ∑ v' : J, lseMaxWeight β (Z θ p u') v' * B u' v' b) ^ 2) +
          β * ∑ u : I, softminWeight α (fun i ↦ lseMax β (Z θ p i)) u * ∑ v : J, ∑ v' : J,
            lseMaxWeight β (Z θ p u) v * lseMaxWeight β (Z θ p u) v' *
              (B u v b - B u v' b) ^ 2)
    let quadA : (ι₁ → ℝ) × (ι₂ → ℝ) → ℝ := fun p ↦
      (1 / 2 : ℝ) * Real.sin θ * Real.cos θ * ∑ a : ι₁,
        (-(α * ∑ u : I, ∑ u' : I,
            softminWeight α (fun i ↦ lseMax β (Z θ p i)) u *
              softminWeight α (fun i ↦ lseMax β (Z θ p i)) u' *
              (∑ v : J, lseMaxWeight β (Z θ p u) v * A u v a -
                ∑ v' : J, lseMaxWeight β (Z θ p u') v' * A u' v' a) ^ 2) +
          β * ∑ u : I, softminWeight α (fun i ↦ lseMax β (Z θ p i)) u * ∑ v : J, ∑ v' : J,
            lseMaxWeight β (Z θ p u) v * lseMaxWeight β (Z θ p u) v' *
              (A u v a - A u v' a) ^ 2)
    have hquadB_int : Integrable quadB (μ₁.prod μ₂) :=
      integrable_gordon_quad_single (Z θ) (hZ_cont θ) B ((1 / 2 : ℝ) * Real.sin θ * Real.cos θ) α β
    have hquadA_int : Integrable quadA (μ₁.prod μ₂) :=
      integrable_gordon_quad_single (Z θ) (hZ_cont θ) A ((1 / 2 : ℝ) * Real.sin θ * Real.cos θ) α β
    have hY_sum_int : Integrable (fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦
        ∑ u : I, ∑ v : J, ∑ b : ι₂, B u v b *
          (p.2 b * smoothMinimaxWeight α β (Z θ p) u v)) (μ₁.prod μ₂) :=
      integrable_finsetSum Finset.univ fun u _ ↦ integrable_finsetSum Finset.univ fun v _ ↦
        integrable_finsetSum Finset.univ fun b _ ↦
          (((integrable_linear_pi_gaussianReal (Pi.single b (1 : ℝ))).comp_snd (μ := μ₁)).mono'
            (((continuous_apply b).comp continuous_snd).mul
              (hw_cont θ u v)).aestronglyMeasurable
            (ae_of_all _ fun p ↦ by
              dsimp only [Pi.mul_apply, Function.comp_apply]
              simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
                Finset.mem_univ, ↓reduceIte]
              rw [Real.norm_eq_abs, abs_mul,
                abs_of_nonneg (smoothMinimaxWeight_nonneg _ _ _ _ _)]
              exact mul_le_of_le_one_right (abs_nonneg _)
                (smoothMinimaxWeight_le_one _ _ _ _ _))).const_mul _
    have hX_sum_int : Integrable (fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦
        ∑ u : I, ∑ v : J, ∑ a : ι₁, A u v a *
          (p.1 a * smoothMinimaxWeight α β (Z θ p) u v)) (μ₁.prod μ₂) :=
      integrable_finsetSum Finset.univ fun u _ ↦ integrable_finsetSum Finset.univ fun v _ ↦
        integrable_finsetSum Finset.univ fun a _ ↦
          (((integrable_linear_pi_gaussianReal (Pi.single a (1 : ℝ))).comp_fst (ν := μ₂)).mono'
            (((continuous_apply a).comp continuous_fst).mul
              (hw_cont θ u v)).aestronglyMeasurable
            (ae_of_all _ fun p ↦ by
              dsimp only [Pi.mul_apply, Function.comp_apply]
              simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
                Finset.mem_univ, ↓reduceIte]
              rw [Real.norm_eq_abs, abs_mul,
                abs_of_nonneg (smoothMinimaxWeight_nonneg _ _ _ _ _)]
              exact mul_le_of_le_one_right (abs_nonneg _)
                (smoothMinimaxWeight_le_one _ _ _ _ _))).const_mul _
    have hF'_eq (p : (ι₁ → ℝ) × (ι₂ → ℝ)) : F' θ p =
        (Real.cos θ * ∑ u : I, ∑ v : J, ∑ b : ι₂, B u v b *
          (p.2 b * smoothMinimaxWeight α β (Z θ p) u v)) -
        Real.sin θ * ∑ u : I, ∑ v : J, ∑ a : ι₁, A u v a *
          (p.1 a * smoothMinimaxWeight α β (Z θ p) u v) := by
      dsimp only [F', X, Y]
      simp only [Finset.mul_sum]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      simp only [mul_add, Finset.mul_sum]
      rw [add_comm, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun b _ ↦ by ring)
        (Finset.sum_congr rfl fun a _ ↦ by ring)
    have hY_part : Real.cos θ * ∫ p, ∑ u : I, ∑ v : J, ∑ b : ι₂,
          B u v b * (p.2 b * smoothMinimaxWeight α β (Z θ p) u v)
          ∂(μ₁.prod μ₂) = ∫ p, quadB p ∂(μ₁.prod μ₂) := by
      rw [integral_prod _ hY_sum_int, ← integral_const_mul, integral_prod _ hquadB_int]
      refine integral_congr_ae (ae_of_all _ fun g ↦ ?_); dsimp only [quadB]
      have hibp := integral_smoothMinimax_ibp_factor B (fun u v ↦ Real.cos θ * X u v g)
        (Real.sin θ) α β hα hβ
      dsimp only at hibp
      have hZeq (h : ι₂ → ℝ) :
          (fun u v ↦ Real.sin θ * (∑ b : ι₂, B u v b * h b) + Real.cos θ * X u v g) =
            Z θ (g, h) := by
        funext u v; simp [Z, Y, add_comm]
      have hZeq_u (h : ι₂ → ℝ) (u : I) :
          (fun v ↦ Real.sin θ * (∑ b : ι₂, B u v b * h b) + Real.cos θ * X u v g) =
            Z θ (g, h) u :=
        congrFun (hZeq h) u
      simp_rw [hZeq, hZeq_u] at hibp; rw [hibp, ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun h ↦ by ring)
    have hX_part : Real.sin θ * ∫ p, ∑ u : I, ∑ v : J, ∑ a : ι₁,
          A u v a * (p.1 a * smoothMinimaxWeight α β (Z θ p) u v)
          ∂(μ₁.prod μ₂) = ∫ p, quadA p ∂(μ₁.prod μ₂) := by
      rw [integral_prod_symm _ hX_sum_int, ← integral_const_mul, integral_prod_symm _ hquadA_int]
      refine integral_congr_ae (ae_of_all _ fun h ↦ ?_); dsimp only [quadA]
      have hibp := integral_smoothMinimax_ibp_factor A (fun u v ↦ Real.sin θ * Y u v h)
        (Real.cos θ) α β hα hβ
      dsimp only at hibp
      have hZeq (g : ι₁ → ℝ) :
          (fun u v ↦ Real.cos θ * (∑ a : ι₁, A u v a * g a) + Real.sin θ * Y u v h) =
            Z θ (g, h) := rfl
      have hZeq_u (g : ι₁ → ℝ) (u : I) :
          (fun v ↦ Real.cos θ * (∑ a : ι₁, A u v a * g a) + Real.sin θ * Y u v h) =
            Z θ (g, h) u := rfl
      simp_rw [hZeq, hZeq_u] at hibp; rw [hibp, ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun g ↦ by ring)
    have hdiff_id : ∫ p, F' θ p ∂(μ₁.prod μ₂) = ∫ p, (quadB p - quadA p) ∂(μ₁.prod μ₂) := by
      simp_rw [hF'_eq]
      rw [integral_sub (hY_sum_int.const_mul _) (hX_sum_int.const_mul _),
        integral_const_mul, integral_const_mul, hY_part, hX_part,
        integral_sub hquadB_int hquadA_int]
    rw [hdiff_id]
    refine integral_nonpos fun p ↦ ?_
    obtain ⟨hcomp1, hcomp2⟩ := smoothMinimax_quadratic_comparison A B hdiag hsame hdiff
      (softminWeight α (fun i ↦ lseMax β (Z θ p i))) (fun u ↦ softminWeight_nonneg _ _ _)
      (fun u v ↦ lseMaxWeight β (Z θ p u) v) (fun u v ↦ lseMaxWeight_nonneg β (Z θ p u) v)
    have hsin : 0 ≤ Real.sin θ :=
      Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
    have hcos : 0 ≤ Real.cos θ :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
    have hrew : quadB p - quadA p =
        (1 / 2 : ℝ) * Real.sin θ * Real.cos θ *
          (α * ((∑ a : ι₁, ∑ u : I, ∑ u' : I,
              softminWeight α (fun i ↦ lseMax β (Z θ p i)) u *
                softminWeight α (fun i ↦ lseMax β (Z θ p i)) u' *
                (∑ v : J, lseMaxWeight β (Z θ p u) v * A u v a -
                  ∑ v' : J, lseMaxWeight β (Z θ p u') v' * A u' v' a) ^ 2) -
            (∑ b : ι₂, ∑ u : I, ∑ u' : I,
              softminWeight α (fun i ↦ lseMax β (Z θ p i)) u *
                softminWeight α (fun i ↦ lseMax β (Z θ p i)) u' *
                (∑ v : J, lseMaxWeight β (Z θ p u) v * B u v b -
                  ∑ v' : J, lseMaxWeight β (Z θ p u') v' * B u' v' b) ^ 2)) +
          β * ∑ u : I, softminWeight α (fun i ↦ lseMax β (Z θ p i)) u *
            ((∑ b : ι₂, ∑ v : J, ∑ v' : J,
                lseMaxWeight β (Z θ p u) v * lseMaxWeight β (Z θ p u) v' *
                  (B u v b - B u v' b) ^ 2) -
              (∑ a : ι₁, ∑ v : J, ∑ v' : J,
                lseMaxWeight β (Z θ p u) v * lseMaxWeight β (Z θ p u) v' *
                  (A u v a - A u v' a) ^ 2))) := by
      dsimp only [quadB, quadA]
      rw [← mul_sub]
      simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]
      have hswapA : (∑ a : ι₁, ∑ u : I, softminWeight α (fun i ↦ lseMax β (Z θ p i)) u *
            ∑ v : J, ∑ v' : J,
              lseMaxWeight β (Z θ p u) v * lseMaxWeight β (Z θ p u) v' *
                (A u v a - A u v' a) ^ 2) =
          ∑ u : I, softminWeight α (fun i ↦ lseMax β (Z θ p i)) u *
            ∑ a : ι₁, ∑ v : J, ∑ v' : J,
              lseMaxWeight β (Z θ p u) v * lseMaxWeight β (Z θ p u) v' *
                (A u v a - A u v' a) ^ 2 := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun u _ ↦ (Finset.mul_sum _ _ _).symm
      have hswapB : (∑ b : ι₂, ∑ u : I, softminWeight α (fun i ↦ lseMax β (Z θ p i)) u *
            ∑ v : J, ∑ v' : J,
              lseMaxWeight β (Z θ p u) v * lseMaxWeight β (Z θ p u) v' *
                (B u v b - B u v' b) ^ 2) =
          ∑ u : I, softminWeight α (fun i ↦ lseMax β (Z θ p i)) u *
            ∑ b : ι₂, ∑ v : J, ∑ v' : J,
              lseMaxWeight β (Z θ p u) v * lseMaxWeight β (Z θ p u) v' *
                (B u v b - B u v' b) ^ 2 := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun u _ ↦ (Finset.mul_sum _ _ _).symm
      rw [hswapA, hswapB]
      have hsub_u : (∑ u : I, softminWeight α (fun i ↦ lseMax β (Z θ p i)) u *
            ∑ b : ι₂, ∑ v : J, ∑ v' : J,
              lseMaxWeight β (Z θ p u) v * lseMaxWeight β (Z θ p u) v' *
                (B u v b - B u v' b) ^ 2) -
          (∑ u : I, softminWeight α (fun i ↦ lseMax β (Z θ p i)) u *
            ∑ a : ι₁, ∑ v : J, ∑ v' : J,
              lseMaxWeight β (Z θ p u) v * lseMaxWeight β (Z θ p u) v' *
                (A u v a - A u v' a) ^ 2) =
          ∑ u : I, softminWeight α (fun i ↦ lseMax β (Z θ p i)) u *
            ((∑ b : ι₂, ∑ v : J, ∑ v' : J,
                lseMaxWeight β (Z θ p u) v * lseMaxWeight β (Z θ p u) v' *
                  (B u v b - B u v' b) ^ 2) -
              (∑ a : ι₁, ∑ v : J, ∑ v' : J,
                lseMaxWeight β (Z θ p u) v * lseMaxWeight β (Z θ p u) v' *
                  (A u v a - A u v' a) ^ 2)) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun u _ ↦ (mul_sub _ _ _).symm
      rw [← sub_add_sub_comm, ← mul_sub, hsub_u]
      ring
    rw [hrew]
    refine mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_
    refine add_nonpos (mul_nonpos_of_nonneg_of_nonpos hα.le (sub_nonpos.mpr hcomp1)) ?_
    refine mul_nonpos_of_nonneg_of_nonpos hβ.le ?_
    exact Finset.sum_nonpos fun u _ ↦
      mul_nonpos_of_nonneg_of_nonpos (softminWeight_nonneg _ _ _) (sub_nonpos.mpr (hcomp2 u))
  have hanti : MonotoneOn (fun θ ↦ -φ θ) (Set.Icc 0 (Real.pi / 2)) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 (Real.pi / 2))
      (fun θ _ ↦ (hderiv_φ θ).neg.continuousAt.continuousWithinAt)
      (fun θ _ ↦ (hderiv_φ θ).neg.differentiableAt.differentiableWithinAt)
      (fun θ hθ ↦ by
        rw [deriv.fun_neg, neg_nonneg]
        exact hderiv_nonpos θ (interior_subset hθ))
  have h0le := hanti ⟨le_rfl, by positivity⟩ ⟨by positivity, le_rfl⟩ (by positivity)
  have hφ0 : φ 0 = ∫ g, smoothMinimax α β (fun u v ↦ X u v g) ∂μ₁ := by
    dsimp only [φ, Z]; simp only [Real.cos_zero, one_mul, Real.sin_zero, zero_mul, add_zero]
    rw [integral_prod _ (by simpa [Z] using hF_int 0)]; simp [integral_const]
  have hφpi : φ (Real.pi / 2) = ∫ h, smoothMinimax α β (fun u v ↦ Y u v h) ∂μ₂ := by
    dsimp only [φ, Z]
    simp only [Real.cos_pi_div_two, zero_mul, Real.sin_pi_div_two, one_mul, zero_add]
    rw [integral_prod_symm _ (by simpa [Z] using hF_int (Real.pi / 2))]; simp [integral_const]
  linarith [h0le, hφ0, hφpi]

private lemma integrable_inf'_sup'_linear_pi_gaussianReal {I J ι : Type*} [Fintype I] [Nonempty I]
    [Fintype J] [Nonempty J] [Fintype ι] (C : I → J → ι → ℝ) :
    Integrable (fun x : ι → ℝ ↦ Finset.univ.inf' Finset.univ_nonempty fun u : I ↦
        Finset.univ.sup' Finset.univ_nonempty fun v : J ↦ ∑ a : ι, C u v a * x a)
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  refine (integrable_finsetSum Finset.univ fun u _ ↦
      integrable_finsetSum Finset.univ fun v _ ↦
        integrable_linear_pi_gaussianReal (C u v)).mono'
    (Continuous.finset_inf'_apply Finset.univ_nonempty fun u _ ↦
      Continuous.finset_sup'_apply Finset.univ_nonempty fun v _ ↦ by fun_prop).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_le]
  obtain ⟨u₀, _, hu₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun u : I ↦ Finset.univ.sup' Finset.univ_nonempty fun v : J ↦ ∑ a : ι, C u v a * x a)
  have h1 : (Finset.univ.inf' Finset.univ_nonempty fun u : I ↦
      Finset.univ.sup' Finset.univ_nonempty fun v : J ↦ ∑ a : ι, C u v a * x a) ≤
      ∑ u : I, ∑ v : J, |∑ a : ι, C u v a * x a| := by
    refine (Finset.inf'_le (fun u : I ↦
      Finset.univ.sup' Finset.univ_nonempty fun v : J ↦ ∑ a : ι, C u v a * x a)
      (Finset.mem_univ u₀)).trans ?_
    obtain ⟨v₀, _, hv₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun v : J ↦ ∑ a : ι, C u₀ v a * x a)
    rw [hv₀]
    exact (le_abs_self _).trans <|
      (Finset.single_le_sum (f := fun v : J ↦ |∑ a : ι, C u₀ v a * x a|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ v₀)).trans
        (Finset.single_le_sum (f := fun u : I ↦ ∑ v : J, |∑ a : ι, C u v a * x a|)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ u₀))
  have h2 : -(∑ u : I, ∑ v : J, |∑ a : ι, C u v a * x a|) ≤
      Finset.univ.inf' Finset.univ_nonempty fun u : I ↦
        Finset.univ.sup' Finset.univ_nonempty fun v : J ↦ ∑ a : ι, C u v a * x a := by
    refine Finset.le_inf' _ _ fun u _ ↦ ?_
    obtain ⟨v₀, _, hv₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun v : J ↦ ∑ a : ι, C u v a * x a)
    rw [hv₀]
    have hle : |∑ a : ι, C u v₀ a * x a| ≤ ∑ u' : I, ∑ v' : J, |∑ a : ι, C u' v' a * x a| :=
      (Finset.single_le_sum (f := fun v : J ↦ |∑ a : ι, C u v a * x a|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ v₀)).trans
        (Finset.single_le_sum (f := fun u' : I ↦ ∑ v' : J, |∑ a : ι, C u' v' a * x a|)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ u))
    linarith [(abs_le.mp hle).1]
  exact ⟨h2, h1⟩

private lemma integrable_smoothMinimax_linear_pi_gaussianReal {I J ι : Type*}
    [Fintype I] [Nonempty I] [Fintype J] [Nonempty J] [Fintype ι]
    (C : I → J → ι → ℝ) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    Integrable (fun x : ι → ℝ ↦ smoothMinimax α β fun u v ↦ ∑ a : ι, C u v a * x a)
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  refine (((integrable_inf'_sup'_linear_pi_gaussianReal C).abs).add
      (integrable_const (α⁻¹ * Real.log (Fintype.card I) + β⁻¹ * Real.log (Fintype.card J)))).mono'
    (continuous_smoothMinimax α β (fun u v ↦ by fun_prop)).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_le]; simp only [Pi.add_apply]
  have hcI : 0 ≤ α⁻¹ * Real.log (Fintype.card I) :=
    mul_nonneg (inv_nonneg.mpr hα.le) (Real.log_nonneg (Nat.one_le_cast.mpr Fintype.card_pos))
  set m := Finset.univ.inf' Finset.univ_nonempty fun u : I ↦
    Finset.univ.sup' Finset.univ_nonempty fun v : J ↦ ∑ a : ι, C u v a * x a
  have hlow := inf'_sub_le_smoothMinimax hα hβ (fun u v ↦ ∑ a : ι, C u v a * x a)
  have hhigh := smoothMinimax_le_inf'_add hα hβ (fun u v ↦ ∑ a : ι, C u v a * x a)
  refine ⟨?_, ?_⟩
  · calc -(|m| + (α⁻¹ * Real.log (Fintype.card I) + β⁻¹ * Real.log (Fintype.card J)))
        = -|m| - (α⁻¹ * Real.log (Fintype.card I) + β⁻¹ * Real.log (Fintype.card J)) := by ring
      _ ≤ m - (α⁻¹ * Real.log (Fintype.card I) + β⁻¹ * Real.log (Fintype.card J)) :=
          sub_le_sub_right (neg_abs_le m) _
      _ ≤ smoothMinimax α β (fun u v ↦ ∑ a : ι, C u v a * x a) := hlow
  · calc smoothMinimax α β (fun u v ↦ ∑ a : ι, C u v a * x a)
        ≤ m + β⁻¹ * Real.log (Fintype.card J) := hhigh
      _ ≤ |m| + (α⁻¹ * Real.log (Fintype.card I) + β⁻¹ * Real.log (Fintype.card J)) := by
          linarith [le_abs_self m, hcI]

/-- **Gordon's Min-Max Gaussian comparison theorem (finite index sets).** If `X_{u,v}` and
`Y_{u,v}` are centered Gaussian families with equal variances `𝔼[X_{u,v}^2] = 𝔼[Y_{u,v}^2]`,
larger same-`u` increments `𝔼[(Y_{u,v} - Y_{u,v'})^2] ≤ 𝔼[(X_{u,v} - X_{u,v'})^2]`, and smaller
distinct-`u` increments `𝔼[(X_{u,v} - X_{u',v'})^2] ≤ 𝔼[(Y_{u,v} - Y_{u',v'})^2]` for `u ≠ u'`,
then `𝔼[min_u max_v Y_{u,v}] ≤ 𝔼[min_u max_v X_{u,v}]`. -/
theorem integral_inf'_sup'_ge_of_gordon_pi_gaussianReal
    {I J ι₁ ι₂ : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    [Fintype ι₁] [Fintype ι₂]
    (A : I → J → ι₁ → ℝ) (B : I → J → ι₂ → ℝ)
    (hdiag : ∀ u v, ∑ a : ι₁, A u v a ^ 2 = ∑ b : ι₂, B u v b ^ 2)
    (hsame : ∀ u v₁ v₂, ∑ b : ι₂, (B u v₁ b - B u v₂ b) ^ 2 ≤
      ∑ a : ι₁, (A u v₁ a - A u v₂ a) ^ 2)
    (hdiff : ∀ u₁ u₂ v₁ v₂, u₁ ≠ u₂ →
      ∑ a : ι₁, (A u₁ v₁ a - A u₂ v₂ a) ^ 2 ≤ ∑ b : ι₂, (B u₁ v₁ b - B u₂ v₂ b) ^ 2) :
    ∫ h, (Finset.univ.inf' Finset.univ_nonempty fun u : I ↦
        Finset.univ.sup' Finset.univ_nonempty fun v : J ↦ ∑ b : ι₂, B u v b * h b)
        ∂(Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1) ≤
      ∫ g, (Finset.univ.inf' Finset.univ_nonempty fun u : I ↦
        Finset.univ.sup' Finset.univ_nonempty fun v : J ↦ ∑ a : ι₁, A u v a * g a)
        ∂(Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1) := by
  set μ₁ : Measure (ι₁ → ℝ) := Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1
  set μ₂ : Measure (ι₂ → ℝ) := Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1
  have hY_int := integrable_inf'_sup'_linear_pi_gaussianReal B
  have hX_int := integrable_inf'_sup'_linear_pi_gaussianReal A
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set cI : ℝ := Real.log (Fintype.card I)
  set cJ : ℝ := Real.log (Fintype.card J)
  have hcI : 0 ≤ cI := Real.log_nonneg (Nat.one_le_cast.mpr Fintype.card_pos)
  have hcJ : 0 ≤ cJ := Real.log_nonneg (Nat.one_le_cast.mpr Fintype.card_pos)
  set α : ℝ := (2 * cI + 2 * cJ + 1) / ε
  have hα : 0 < α := div_pos (by linarith) hε
  have h1 : (∫ h, (Finset.univ.inf' Finset.univ_nonempty fun u : I ↦
        Finset.univ.sup' Finset.univ_nonempty fun v : J ↦ ∑ b : ι₂, B u v b * h b) ∂μ₂) -
      (α⁻¹ * cI + α⁻¹ * cJ) ≤
      ∫ h, smoothMinimax α α (fun u v ↦ ∑ b : ι₂, B u v b * h b) ∂μ₂ := by
    calc _ = ∫ h, ((Finset.univ.inf' Finset.univ_nonempty fun u : I ↦
            Finset.univ.sup' Finset.univ_nonempty fun v : J ↦ ∑ b : ι₂, B u v b * h b) -
          (α⁻¹ * cI + α⁻¹ * cJ)) ∂μ₂ := by
          rw [integral_sub hY_int (integrable_const _), integral_const, probReal_univ, one_smul]
      _ ≤ _ := integral_mono (hY_int.sub (integrable_const _))
          (integrable_smoothMinimax_linear_pi_gaussianReal B hα hα) fun _ ↦
            inf'_sub_le_smoothMinimax hα hα _
  have h2 : (∫ g, smoothMinimax α α (fun u v ↦ ∑ a : ι₁, A u v a * g a) ∂μ₁) ≤
      (∫ g, (Finset.univ.inf' Finset.univ_nonempty fun u : I ↦
        Finset.univ.sup' Finset.univ_nonempty fun v : J ↦ ∑ a : ι₁, A u v a * g a) ∂μ₁) +
      α⁻¹ * cJ := by
    calc _ ≤ ∫ g, ((Finset.univ.inf' Finset.univ_nonempty fun u : I ↦
            Finset.univ.sup' Finset.univ_nonempty fun v : J ↦ ∑ a : ι₁, A u v a * g a) +
          α⁻¹ * cJ) ∂μ₁ :=
          integral_mono (integrable_smoothMinimax_linear_pi_gaussianReal A hα hα)
            (hX_int.add (integrable_const _)) fun _ ↦ smoothMinimax_le_inf'_add hα hα _
      _ = _ := by
          rw [integral_add hX_int (integrable_const _), integral_const, probReal_univ, one_smul]
  have hαc : α⁻¹ * cI + 2 * (α⁻¹ * cJ) ≤ ε := by
    rw [show α⁻¹ * cI + 2 * (α⁻¹ * cJ) = ε * ((cI + 2 * cJ) / (2 * cI + 2 * cJ + 1)) by
      dsimp only [α]; field_simp]
    exact mul_le_of_le_one_right hε.le ((div_le_one (by linarith)).mpr (by linarith))
  linarith [integral_smoothMinimax_ge_of_gordon A B hdiag hsame hdiff hα hα]

end FiniteGordonMinMax

/-- **Singleton-left base case (`I = Unit`):** when `I` has a single element, Gordon's Min-Max
comparison reduces to `𝔼[sup_v Y_v] ≤ 𝔼[sup_v X_v]` under `𝔼[X_v^2] = 𝔼[Y_v^2]` and
`𝔼[(Y_v - Y_{v'})^2] ≤ 𝔼[(X_v - X_{v'})^2]`. -/
theorem integral_inf'_sup'_ge_of_gordon_singleton_left
    {J ι₁ ι₂ : Type*} [Fintype J] [Nonempty J] [Fintype ι₁] [Fintype ι₂]
    (A : J → ι₁ → ℝ) (B : J → ι₂ → ℝ)
    (hdiag : ∀ v, ∑ a : ι₁, A v a ^ 2 = ∑ b : ι₂, B v b ^ 2)
    (hsame : ∀ v₁ v₂, ∑ b : ι₂, (B v₁ b - B v₂ b) ^ 2 ≤
      ∑ a : ι₁, (A v₁ a - A v₂ a) ^ 2) :
    ∫ h, (Finset.univ.sup' Finset.univ_nonempty fun v : J ↦ ∑ b : ι₂, B v b * h b)
        ∂(Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1) ≤
      ∫ g, (Finset.univ.sup' Finset.univ_nonempty fun v : J ↦ ∑ a : ι₁, A v a * g a)
        ∂(Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1) := by
  simpa using integral_inf'_sup'_ge_of_gordon_pi_gaussianReal
    (I := Unit) (J := J) (fun _ ↦ A) (fun _ ↦ B)
    (fun _ v ↦ hdiag v) (fun _ v₁ v₂ ↦ hsame v₁ v₂)
    (fun u₁ u₂ _ _ hne ↦ False.elim (hne (Subsingleton.elim u₁ u₂)))

/-- **Singleton-right base case (`J = Unit`):** when `J` has a single element, Gordon's Min-Max
comparison reduces to `𝔼[inf_u Y_u] ≤ 𝔼[inf_u X_u]` under `𝔼[X_u^2] = 𝔼[Y_u^2]` and
`𝔼[(X_u - X_{u'})^2] ≤ 𝔼[(Y_u - Y_{u'})^2]` for `u ≠ u'`. -/
theorem integral_inf'_sup'_ge_of_gordon_singleton_right
    {I ι₁ ι₂ : Type*} [Fintype I] [Nonempty I] [Fintype ι₁] [Fintype ι₂]
    (A : I → ι₁ → ℝ) (B : I → ι₂ → ℝ)
    (hdiag : ∀ u, ∑ a : ι₁, A u a ^ 2 = ∑ b : ι₂, B u b ^ 2)
    (hdiff : ∀ u₁ u₂, u₁ ≠ u₂ →
      ∑ a : ι₁, (A u₁ a - A u₂ a) ^ 2 ≤ ∑ b : ι₂, (B u₁ b - B u₂ b) ^ 2) :
    ∫ h, (Finset.univ.inf' Finset.univ_nonempty fun u : I ↦ ∑ b : ι₂, B u b * h b)
        ∂(Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1) ≤
      ∫ g, (Finset.univ.inf' Finset.univ_nonempty fun u : I ↦ ∑ a : ι₁, A u a * g a)
        ∂(Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1) := by
  simpa using integral_inf'_sup'_ge_of_gordon_pi_gaussianReal
    (I := I) (J := Unit) (fun u _ ↦ A u) (fun u _ ↦ B u)
    (fun u _ ↦ hdiag u) (fun u _ _ ↦ by simp)
    (fun u₁ u₂ _ _ hne ↦ hdiff u₁ u₂ hne)

end ProbabilityTheory
