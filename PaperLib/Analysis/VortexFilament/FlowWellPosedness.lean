module

public import PaperLib.Analysis.VortexFilament.PeriodicFlow

import PaperLib.Analysis.VortexFilament.PeriodicBinormalExistence
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Normed.Lp.DiscreteConvolution
import TauCeti.Topology.Algebra.InfiniteSum.DiscreteConvolution

/-!
# Periodic Da Rios Binormal Flow: Uniqueness and Well-Posedness

Unconditional $H^4$ forward-in-time uniqueness and global well-posedness under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) for the periodic Da Rios binormal curvature
flow $\partial_t x = \partial_s x \wedge \partial_s^2 x$ on $\mathbb{T}_L$: direct
$H^2(\mathbb{T}_L)$ energy estimates and Grönwall comparison for uniqueness, circular vortex
filament base-case and reality-sharpness witnesses, and the Tani–Nishiyama global $H^4$ existence
theorem proved unconditionally via the periodic Hasimoto transform and 1D periodic focusing cubic
NLS.

## Main declarations

- **Unconditional uniqueness (under standard Lean axioms)**:
  `VortexFilament.IsPeriodicBinormalSolution.eq_of_nonneg`,
  `VortexFilament.IsPeriodicBinormalSolution.eqOn_Ici`.
- **Circular base case and reality sharpness (under standard Lean axioms)**:
  `VortexFilament.exists_unique_circular_periodicBinormalSolution`,
  `VortexFilament.not_isRealPeriodic_i_smul_circularProfile`,
  `VortexFilament.not_exists_periodicBinormalSolution_of_not_isRealPeriodic`.
- **Tani–Nishiyama global existence and well-posedness (under standard Lean axioms)**:
  `VortexFilament.taniNishiyama_exists_periodicBinormalSolution`,
  `VortexFilament.exists_unique_periodicBinormalSolution`,
  `VortexFilament.taniNishiyamaSolution`,
  `VortexFilament.isPeriodicBinormalSolution_taniNishiyamaSolution`,
  `VortexFilament.eq_taniNishiyamaSolution`.

## References

* Masashi Aiki, Mitsuo Higaki, *Stability of the Shape for Circular Vortex Filaments under
  Non-Symmetric Perturbations*, arXiv:2602.18155 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace VortexFilament

open Complex Matrix Real TauCeti TauCeti.CircleSobolev

open scoped DiscreteConvolution ENNReal

local notation "E₃" => EuclideanSpace ℂ (Fin 3)

/-! ### 1. $H^1 \times H^0 \to H^0$ Cross Product and Unconditional $H^2$ Uniqueness -/

section Uniqueness

private lemma summable_crossC3_h1_h0 (a : CircleSobolev 1 E₃) (b : CircleSobolev 0 E₃) (n : ℤ) :
    Summable fun m : ℤ ↦ crossC3 (a.coeff (n - m)) (b.coeff m) := by
  have ha : Summable fun m : ℤ ↦ ‖a.coeff (n - m)‖ :=
    (summable_norm_coeff (by norm_num : (1 / 2 : ℝ) < 1) a).comp_injective
      (fun x y (h : n - x = n - y) ↦ by omega)
  refine Summable.of_norm_bounded (ha.mul_right ‖b‖) fun m ↦ ?_
  have hbm : ‖b.coeff m‖ ≤ ‖b‖ := by
    simpa [weight_zero_left] using norm_coeff_le b m
  exact (norm_crossC3_le _ _).trans (mul_le_mul_of_nonneg_left hbm (norm_nonneg _))

private noncomputable def crossH1H0Const : ℝ :=
  √(∑' k : ℤ, weight (-(2 * (1 : ℝ))) k)

private lemma crossH1H0Const_nonneg : 0 ≤ crossH1H0Const := Real.sqrt_nonneg _

private lemma memℓp_crossC3_h1_h0 (a : CircleSobolev 1 E₃) (b : CircleSobolev 0 E₃) :
    Memℓp (fun n : ℤ ↦ weight 0 n • ∑' m : ℤ, crossC3 (a.coeff (n - m)) (b.coeff m)) 2 ∧
      ∑' n : ℤ, ‖∑' m : ℤ, crossC3 (a.coeff (n - m)) (b.coeff m)‖ ^ 2 ≤
        (crossH1H0Const * ‖a‖ * ‖b‖) ^ 2 := by
  let c : ℤ → E₃ := fun n ↦ ∑' m : ℤ, crossC3 (a.coeff (n - m)) (b.coeff m)
  let α : ℤ → ℝ≥0∞ := fun k ↦ ‖a.coeff k‖ₑ
  let β : ℤ → ℝ≥0∞ := fun k ↦ ‖b.coeff k‖ₑ
  have hpt (n : ℤ) : ‖c n‖ₑ ≤ (α ⋆ᵣ₊ β) n := by
    rw [DiscreteConvolution.addRingConvolution_eq_tsum_sub]
    refine eNorm_tsum_le_tsum_eNorm.trans (_root_.tsum_le_tsum fun m ↦ ?_)
    have hle : ‖crossC3 (a.coeff (n - m)) (b.coeff m)‖ ≤ ‖a.coeff (n - m)‖ * ‖b.coeff m‖ :=
      norm_crossC3_le _ _
    have hle' := ENNReal.ofReal_le_ofReal hle
    rwa [ofReal_norm, ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm] at hle'
  have ha_sum : Summable fun k : ℤ ↦ ‖a.coeff k‖ :=
    summable_norm_coeff (by norm_num : (1 / 2 : ℝ) < 1) a
  have ha_tsum : ∑' k : ℤ, α k = ENNReal.ofReal (∑' k : ℤ, ‖a.coeff k‖) := by
    simp only [α, ← ofReal_norm]
    exact (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) ha_sum).symm
  have ha_bd : ∑' k : ℤ, ‖a.coeff k‖ ≤ crossH1H0Const * ‖a‖ :=
    tsum_norm_coeff_le (by norm_num : (1 / 2 : ℝ) < 1) a
  have hb_sum : HasSum (fun m : ℤ ↦ ‖b.coeff m‖ ^ 2) (‖b‖ ^ 2) := by
    simpa only [mul_zero, weight_zero_left, one_mul] using hasSum_norm_sq b
  have hb_tsum : ∑' m : ℤ, β m ^ 2 = ENNReal.ofReal (‖b‖ ^ 2) := by
    have hsq (m : ℤ) : β m ^ 2 = ENNReal.ofReal (‖b.coeff m‖ ^ 2) := by
      simp [β, ← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
    simp_rw [hsq]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hb_sum.summable, hb_sum.tsum_eq]
  have henn : ∑' n : ℤ, ENNReal.ofReal (‖c n‖ ^ 2) ≤
      ENNReal.ofReal ((crossH1H0Const * ‖a‖ * ‖b‖) ^ 2) := by
    have hc_eq (n : ℤ) : ENNReal.ofReal (‖c n‖ ^ 2) = ‖c n‖ₑ ^ 2 := by
      rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    simp_rw [hc_eq]
    calc ∑' n : ℤ, ‖c n‖ₑ ^ 2
        ≤ ∑' n : ℤ, (α ⋆ᵣ₊ β) n ^ 2 :=
          _root_.tsum_le_tsum fun n ↦ pow_le_pow_left (hpt n) 2
      _ ≤ (∑' k : ℤ, α k) ^ 2 * ∑' m : ℤ, β m ^ 2 :=
          DiscreteConvolution.tsum_addRingConvolution_sq_le' α β
      _ ≤ ENNReal.ofReal (crossH1H0Const * ‖a‖) ^ 2 * ENNReal.ofReal (‖b‖ ^ 2) := by
          rw [ha_tsum, hb_tsum]
          gcongr
      _ = ENNReal.ofReal ((crossH1H0Const * ‖a‖ * ‖b‖) ^ 2) := by
          rw [← ENNReal.ofReal_pow (mul_nonneg crossH1H0Const_nonneg (norm_nonneg a)),
            ← ENNReal.ofReal_mul (sq_nonneg _)]
          congr 1
          ring
  have hsum_sq : Summable fun n : ℤ ↦ ‖c n‖ ^ 2 := by
    have hne : ∑' n : ℤ, ENNReal.ofReal (‖c n‖ ^ 2) ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top henn
    exact (ENNReal.summable_toReal hne).congr fun n ↦ ENNReal.toReal_ofReal (sq_nonneg _)
  have hmem : Memℓp (fun n : ℤ ↦ weight 0 n • c n) 2 := by
    rw [memℓp_weight_smul_iff]
    simpa only [weight_zero_left, one_mul] using hsum_sq
  refine ⟨hmem, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff (sq_nonneg _),
    ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsum_sq]
  exact henn

private noncomputable def crossH1H0Aux (a : CircleSobolev 1 E₃) (b : CircleSobolev 0 E₃) :
    CircleSobolev 0 E₃ where
  coeff n := ∑' m : ℤ, crossC3 (a.coeff (n - m)) (b.coeff m)
  memℓp_weight_smul_coeff := (memℓp_crossC3_h1_h0 a b).1

private lemma norm_crossH1H0Aux_le (a : CircleSobolev 1 E₃) (b : CircleSobolev 0 E₃) :
    ‖crossH1H0Aux a b‖ ≤ crossH1H0Const * ‖a‖ * ‖b‖ := by
  have hsum : HasSum (fun n : ℤ ↦ ‖(crossH1H0Aux a b).coeff n‖ ^ 2)
      (‖crossH1H0Aux a b‖ ^ 2) := by
    simpa only [mul_zero, weight_zero_left, one_mul] using hasSum_norm_sq (crossH1H0Aux a b)
  have hsq : ‖crossH1H0Aux a b‖ ^ 2 ≤ (crossH1H0Const * ‖a‖ * ‖b‖) ^ 2 := by
    rw [← hsum.tsum_eq]
    exact (memℓp_crossC3_h1_h0 a b).2
  exact (pow_le_pow_iff_left₀ (norm_nonneg _)
    (mul_nonneg (mul_nonneg crossH1H0Const_nonneg (norm_nonneg a)) (norm_nonneg b))
    two_ne_zero).1 hsq

private noncomputable def crossH1H0 :
    CircleSobolev 1 E₃ →L[ℂ] CircleSobolev 0 E₃ →L[ℂ] CircleSobolev 0 E₃ :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℂ crossH1H0Aux
      (fun a₁ a₂ b ↦ CircleSobolev.ext (funext fun n ↦ by
        change (∑' m : ℤ, crossC3 (a₁.coeff (n - m) + a₂.coeff (n - m)) (b.coeff m)) =
          (∑' m : ℤ, crossC3 (a₁.coeff (n - m)) (b.coeff m)) +
            ∑' m : ℤ, crossC3 (a₂.coeff (n - m)) (b.coeff m)
        simp only [map_add, add_apply]
        exact (summable_crossC3_h1_h0 a₁ b n).tsum_add (summable_crossC3_h1_h0 a₂ b n)))
      (fun c a b ↦ CircleSobolev.ext (funext fun n ↦ by
        change (∑' m : ℤ, crossC3 (c • a.coeff (n - m)) (b.coeff m)) =
          c • ∑' m : ℤ, crossC3 (a.coeff (n - m)) (b.coeff m)
        simp only [map_smul, smul_apply]
        exact (summable_crossC3_h1_h0 a b n).tsum_const_smul c))
      (fun a b₁ b₂ ↦ CircleSobolev.ext (funext fun n ↦ by
        change (∑' m : ℤ, crossC3 (a.coeff (n - m)) (b₁.coeff m + b₂.coeff m)) =
          (∑' m : ℤ, crossC3 (a.coeff (n - m)) (b₁.coeff m)) +
            ∑' m : ℤ, crossC3 (a.coeff (n - m)) (b₂.coeff m)
        simp only [map_add]
        exact (summable_crossC3_h1_h0 a b₁ n).tsum_add (summable_crossC3_h1_h0 a b₂ n)))
      (fun c a b ↦ CircleSobolev.ext (funext fun n ↦ by
        change (∑' m : ℤ, crossC3 (a.coeff (n - m)) (c • b.coeff m)) =
          c • ∑' m : ℤ, crossC3 (a.coeff (n - m)) (b.coeff m)
        simp only [map_smul]
        exact (summable_crossC3_h1_h0 a b n).tsum_const_smul c)))
    crossH1H0Const norm_crossH1H0Aux_le

private lemma norm_crossH1H0_le (a : CircleSobolev 1 E₃) (b : CircleSobolev 0 E₃) :
    ‖crossH1H0 a b‖ ≤ crossH1H0Const * ‖a‖ * ‖b‖ :=
  norm_crossH1H0Aux_le a b

private lemma crossH1H0_single_single (k m : ℤ) (x y : E₃) :
    crossH1H0 (CircleSobolev.single k x) (CircleSobolev.single m y) =
      CircleSobolev.single (k + m) (crossC3 x y) := by
  refine CircleSobolev.ext (funext fun n ↦ ?_)
  change (∑' j : ℤ, crossC3 ((CircleSobolev.single (s := 1) k x).coeff (n - j))
      ((CircleSobolev.single (s := 0) m y).coeff j)) =
    (CircleSobolev.single (s := 0) (k + m) (crossC3 x y)).coeff n
  rw [tsum_eq_single m]
  · simp only [coeff_single, Pi.single_apply, ite_true]
    rcases eq_or_ne n (k + m) with rfl | hne
    · simp
    · have hk : n - m ≠ k := fun h ↦ hne (by omega)
      simp [hk, hne]
  · intro j hj
    simp [hj]

private lemma crossH1H0_inclusion_right (a b : CircleSobolev 1 E₃) :
    crossH1H0 a (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) b) =
      CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1)
        (crossPeriodic (by norm_num : (1 / 2 : ℝ) < 1) a b) := by
  let lhs₁ : CircleSobolev 1 E₃ →L[ℂ] CircleSobolev 0 E₃ :=
    (crossH1H0 a).comp (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1))
  let rhs₁ : CircleSobolev 1 E₃ →L[ℂ] CircleSobolev 0 E₃ :=
    (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1)).comp
      (crossPeriodic (by norm_num : (1 / 2 : ℝ) < 1) a)
  refine DFunLike.congr_fun (continuousLinearMap_ext_single (f := lhs₁) (g := rhs₁)
    fun m y ↦ ?_) b
  let lhs₂ : CircleSobolev 1 E₃ →L[ℂ] CircleSobolev 0 E₃ :=
    crossH1H0.flip (CircleSobolev.single m y)
  let rhs₂ : CircleSobolev 1 E₃ →L[ℂ] CircleSobolev 0 E₃ :=
    (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1)).comp
      ((crossPeriodic (by norm_num : (1 / 2 : ℝ) < 1)).flip (CircleSobolev.single m y))
  have h₂ := DFunLike.congr_fun (continuousLinearMap_ext_single (f := lhs₂) (g := rhs₂)
    fun k x ↦ ?_) a
  · simpa [lhs₁, rhs₁, lhs₂, rhs₂] using h₂
  · change crossH1H0 (CircleSobolev.single k x) (CircleSobolev.single m y) =
      CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1)
        (crossPeriodic (by norm_num : (1 / 2 : ℝ) < 1) (CircleSobolev.single k x)
          (CircleSobolev.single m y))
    rw [crossH1H0_single_single, crossPeriodic_def, convolution_single_single, inclusion_single]

private lemma derivative_crossPeriodic_h2_h1 (L : ℝ) [Fact (0 < L)]
    (u : CircleSobolev 2 E₃) (v : CircleSobolev 1 E₃) :
    CircleSobolev.derivative L (by norm_num : (0 : ℝ) + 1 ≤ 1)
        (crossPeriodic (by norm_num : (1 / 2 : ℝ) < 1)
          (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) u) v) =
      crossH1H0 (CircleSobolev.derivative L (by norm_num : (1 : ℝ) + 1 ≤ 2) u)
          (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) v) +
        crossH1H0 (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) u)
          (CircleSobolev.derivative L (by norm_num : (0 : ℝ) + 1 ≤ 1) v) := by
  let lhs₁ : CircleSobolev 1 E₃ →L[ℂ] CircleSobolev 0 E₃ :=
    (CircleSobolev.derivative L (by norm_num : (0 : ℝ) + 1 ≤ 1)).comp
      (crossPeriodic (by norm_num : (1 / 2 : ℝ) < 1)
        (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) u))
  let rhs₁ : CircleSobolev 1 E₃ →L[ℂ] CircleSobolev 0 E₃ :=
    (crossH1H0 (CircleSobolev.derivative L (by norm_num : (1 : ℝ) + 1 ≤ 2) u)).comp
        (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1)) +
      (crossH1H0 (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) u)).comp
        (CircleSobolev.derivative L (by norm_num : (0 : ℝ) + 1 ≤ 1))
  refine DFunLike.congr_fun (continuousLinearMap_ext_single (f := lhs₁) (g := rhs₁)
    fun m y ↦ ?_) v
  let lhs₂ : CircleSobolev 2 E₃ →L[ℂ] CircleSobolev 0 E₃ :=
    (CircleSobolev.derivative L (by norm_num : (0 : ℝ) + 1 ≤ 1)).comp
      (((crossPeriodic (by norm_num : (1 / 2 : ℝ) < 1)).flip (CircleSobolev.single m y)).comp
        (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2)))
  let rhs₂ : CircleSobolev 2 E₃ →L[ℂ] CircleSobolev 0 E₃ :=
    (crossH1H0.flip (CircleSobolev.single m y)).comp
        (CircleSobolev.derivative L (by norm_num : (1 : ℝ) + 1 ≤ 2)) +
      (crossH1H0.flip (CircleSobolev.derivative L (by norm_num : (0 : ℝ) + 1 ≤ 1)
        (CircleSobolev.single m y))).comp (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2))
  have h₂ := DFunLike.congr_fun (continuousLinearMap_ext_single (f := lhs₂) (g := rhs₂)
    fun k x ↦ ?_) u
  · simpa [lhs₁, rhs₁, lhs₂, rhs₂, inclusion_single] using h₂
  · change CircleSobolev.derivative L (by norm_num : (0 : ℝ) + 1 ≤ 1)
        (crossPeriodic (by norm_num : (1 / 2 : ℝ) < 1)
          (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (CircleSobolev.single k x))
          (CircleSobolev.single m y)) =
      crossH1H0 (CircleSobolev.derivative L (by norm_num : (1 : ℝ) + 1 ≤ 2)
          (CircleSobolev.single k x))
          (CircleSobolev.single m y) +
        crossH1H0 (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2)
            (CircleSobolev.single k x))
          (CircleSobolev.derivative L (by norm_num : (0 : ℝ) + 1 ≤ 1)
            (CircleSobolev.single m y))
    rw [inclusion_single, derivative_single, derivative_single,
      crossPeriodic_def, convolution_single_single, derivative_single, crossH1H0_single_single,
      crossH1H0_single_single, ← map_add]
    congr 1
    rw [map_smul, smul_apply, map_smul, ← add_smul]
    congr 1
    push_cast
    ring

private lemma l2Inner_crossPeriodic_left_eq_zero (L : ℝ) [Fact (0 < L)] {s : ℝ} (hs : 1 / 2 < s)
    {a b : CircleSobolev s E₃} (ha : IsRealPeriodic a) (hb : IsRealPeriodic b) :
    l2Inner L (CircleSobolev.inclusion (by linarith : (0 : ℝ) ≤ s) a)
      (CircleSobolev.inclusion (by linarith : (0 : ℝ) ≤ s) (crossPeriodic hs a b)) = 0 := by
  rw [l2Inner_eq_intervalIntegral L hs]
  refine (intervalIntegral.integral_congr fun ξ _ ↦ ?_).trans intervalIntegral.integral_zero
  rw [toContinuousMap_crossPeriodic, toContinuousMap_eq_ofRealE3_realRep L hs ha,
    toContinuousMap_eq_ofRealE3_realRep L hs hb, crossC3_ofRealE3, inner_ofRealE3,
    inner_self_crossR3_left, Complex.ofReal_zero]

private lemma l2Inner_crossPeriodic_right_eq_zero (L : ℝ) [Fact (0 < L)] {s : ℝ} (hs : 1 / 2 < s)
    {a b : CircleSobolev s E₃} (ha : IsRealPeriodic a) (hb : IsRealPeriodic b) :
    l2Inner L (CircleSobolev.inclusion (by linarith : (0 : ℝ) ≤ s) a)
      (CircleSobolev.inclusion (by linarith : (0 : ℝ) ≤ s) (crossPeriodic hs b a)) = 0 := by
  rw [l2Inner_eq_intervalIntegral L hs]
  refine (intervalIntegral.integral_congr fun ξ _ ↦ ?_).trans intervalIntegral.integral_zero
  rw [toContinuousMap_crossPeriodic, toContinuousMap_eq_ofRealE3_realRep L hs ha,
    toContinuousMap_eq_ofRealE3_realRep L hs hb, crossC3_ofRealE3, inner_ofRealE3,
    inner_self_crossR3_right, Complex.ofReal_zero]

private lemma intervalIntegral_norm_toContinuousMap_sq (L : ℝ) [hL : Fact (0 < L)]
    (u : CircleSobolev 2 E₃) :
    (∫ ξ in (0 : ℝ)..L,
        ‖toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 2) u (ξ : AddCircle L)‖ ^ 2) =
      l2Norm L (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) u) ^ 2 := by
  have hint_eq := l2Inner_eq_intervalIntegral L (by norm_num : (1 / 2 : ℝ) < 2) u u
  have hre := congrArg Complex.re hint_eq
  have hl2 : (l2Inner L (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) u)
      (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) u)).re =
      l2Norm L (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) u) ^ 2 := by
    rw [l2Inner_def, Complex.re_ofReal_mul, ← RCLike.re_to_complex, inner_self_eq_norm_sq,
      l2Norm_sq hL.out.le]
  have hcont : Continuous fun ξ : ℝ ↦
      inner ℂ (toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 2) u (ξ : AddCircle L))
        (toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 2) u (ξ : AddCircle L)) := by
    have hu : Continuous fun ξ : ℝ ↦
        toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 2) u (ξ : AddCircle L) :=
      (toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 2) u).continuous.comp
        QuotientAddGroup.continuous_mk
    exact hu.inner hu
  have hcomm := Complex.reCLM.intervalIntegral_comp_comm
    (hcont.intervalIntegrable (μ := MeasureTheory.volume) 0 L)
  simp only [Complex.reCLM_apply] at hcomm
  rw [hl2] at hre
  rw [hre, ← hcomm]
  refine intervalIntegral.integral_congr fun ξ _ ↦ ?_
  rw [← RCLike.re_to_complex, inner_self_eq_norm_sq]

private lemma abs_re_l2Inner_crossPeriodic_le_left (L : ℝ) [hL : Fact (0 < L)]
    (a b c : CircleSobolev 2 E₃) {K : ℝ} (hK : 0 ≤ K)
    (hc : ∀ θ : AddCircle L,
      ‖toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 2) c θ‖ ≤ K) :
    |(l2Inner L (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) a)
        (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2)
          (crossPeriodic (by norm_num : (1 / 2 : ℝ) < 2) b c))).re| ≤
      (K / 2) * (l2Norm L (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) a) ^ 2 +
        l2Norm L (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) b) ^ 2) := by
  let fa : ℝ → E₃ := fun ξ ↦
    toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 2) a (ξ : AddCircle L)
  let fb : ℝ → E₃ := fun ξ ↦
    toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 2) b (ξ : AddCircle L)
  let fc : ℝ → E₃ := fun ξ ↦
    toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 2) c (ξ : AddCircle L)
  have hca : Continuous fa :=
    (toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 2) a).continuous.comp
      QuotientAddGroup.continuous_mk
  have hcb : Continuous fb :=
    (toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 2) b).continuous.comp
      QuotientAddGroup.continuous_mk
  have hcc : Continuous fc :=
    (toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 2) c).continuous.comp
      QuotientAddGroup.continuous_mk
  have hcg : Continuous fun ξ : ℝ ↦ inner ℂ (fa ξ) (crossC3 (fb ξ) (fc ξ)) :=
    hca.inner ((crossC3.continuous.comp hcb).clm_apply hcc)
  rw [l2Inner_eq_intervalIntegral L (by norm_num : (1 / 2 : ℝ) < 2)]
  have hcomm := Complex.reCLM.intervalIntegral_comp_comm
    (hcg.intervalIntegrable (μ := MeasureTheory.volume) 0 L)
  simp only [Complex.reCLM_apply] at hcomm
  have hre_eq : (∫ ξ in (0 : ℝ)..L,
      inner ℂ (fa ξ) (toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 2)
        (crossPeriodic (by norm_num : (1 / 2 : ℝ) < 2) b c) (ξ : AddCircle L))).re =
      ∫ ξ in (0 : ℝ)..L, (inner ℂ (fa ξ) (crossC3 (fb ξ) (fc ξ))).re := by
    rw [hcomm]
    congr 1
    exact intervalIntegral.integral_congr fun ξ _ ↦ by
      simp [toContinuousMap_crossPeriodic, fb, fc]
  rw [hre_eq]
  have habs := intervalIntegral.abs_integral_le_integral_abs (μ := MeasureTheory.volume)
    (f := fun ξ : ℝ ↦ (inner ℂ (fa ξ) (crossC3 (fb ξ) (fc ξ))).re) hL.out.le
  have hpt (ξ : ℝ) : |(inner ℂ (fa ξ) (crossC3 (fb ξ) (fc ξ))).re| ≤
      (K / 2) * (‖fa ξ‖ ^ 2 + ‖fb ξ‖ ^ 2) := by
    have h1 : |(inner ℂ (fa ξ) (crossC3 (fb ξ) (fc ξ))).re| ≤
        ‖inner ℂ (fa ξ) (crossC3 (fb ξ) (fc ξ))‖ := Complex.abs_re_le_norm _
    have h2 : ‖inner ℂ (fa ξ) (crossC3 (fb ξ) (fc ξ))‖ ≤
        ‖fa ξ‖ * ‖crossC3 (fb ξ) (fc ξ)‖ := norm_inner_le_norm _ _
    have h3 : ‖crossC3 (fb ξ) (fc ξ)‖ ≤ ‖fb ξ‖ * ‖fc ξ‖ := norm_crossC3_le _ _
    have h4 : ‖fb ξ‖ * ‖fc ξ‖ ≤ ‖fb ξ‖ * K := mul_le_mul_of_nonneg_left (hc _) (norm_nonneg _)
    have hsq : ‖fa ξ‖ * ‖fb ξ‖ ≤ (‖fa ξ‖ ^ 2 + ‖fb ξ‖ ^ 2) / 2 := by
      linarith [two_mul_le_add_sq ‖fa ξ‖ ‖fb ξ‖]
    have h5 : ‖fa ξ‖ * (‖fb ξ‖ * K) ≤ (K / 2) * (‖fa ξ‖ ^ 2 + ‖fb ξ‖ ^ 2) := by
      calc ‖fa ξ‖ * (‖fb ξ‖ * K) = K * (‖fa ξ‖ * ‖fb ξ‖) := by ring
        _ ≤ K * ((‖fa ξ‖ ^ 2 + ‖fb ξ‖ ^ 2) / 2) := mul_le_mul_of_nonneg_left hsq hK
        _ = (K / 2) * (‖fa ξ‖ ^ 2 + ‖fb ξ‖ ^ 2) := by ring
    exact h1.trans (h2.trans ((mul_le_mul_of_nonneg_left (h3.trans h4) (norm_nonneg _)).trans h5))
  have hcg_re : Continuous fun ξ : ℝ ↦ |(inner ℂ (fa ξ) (crossC3 (fb ξ) (fc ξ))).re| :=
    (Complex.continuous_re.comp hcg).abs
  have ha2 : Continuous fun ξ : ℝ ↦ ‖fa ξ‖ ^ 2 := by fun_prop
  have hb2 : Continuous fun ξ : ℝ ↦ ‖fb ξ‖ ^ 2 := by fun_prop
  have hrhs : Continuous fun ξ : ℝ ↦ (K / 2) * (‖fa ξ‖ ^ 2 + ‖fb ξ‖ ^ 2) := by fun_prop
  calc |∫ ξ in (0 : ℝ)..L, (inner ℂ (fa ξ) (crossC3 (fb ξ) (fc ξ))).re|
      ≤ ∫ ξ in (0 : ℝ)..L, |(inner ℂ (fa ξ) (crossC3 (fb ξ) (fc ξ))).re| := habs
    _ ≤ ∫ ξ in (0 : ℝ)..L, (K / 2) * (‖fa ξ‖ ^ 2 + ‖fb ξ‖ ^ 2) :=
        intervalIntegral.integral_mono hL.out.le
          (hcg_re.intervalIntegrable (μ := MeasureTheory.volume) 0 L)
          (hrhs.intervalIntegrable (μ := MeasureTheory.volume) 0 L)
          hpt
    _ = (K / 2) * (l2Norm L (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) a) ^ 2 +
          l2Norm L (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) b) ^ 2) := by
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_add
            (ha2.intervalIntegrable (μ := MeasureTheory.volume) 0 L)
            (hb2.intervalIntegrable (μ := MeasureTheory.volume) 0 L),
          intervalIntegral_norm_toContinuousMap_sq L a,
          intervalIntegral_norm_toContinuousMap_sq L b]

private lemma abs_re_l2Inner_crossPeriodic_le_right (L : ℝ) [Fact (0 < L)]
    (a b c : CircleSobolev 2 E₃) {K : ℝ} (hK : 0 ≤ K)
    (hb : ∀ θ : AddCircle L,
      ‖toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 2) b θ‖ ≤ K) :
    |(l2Inner L (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) a)
        (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2)
          (crossPeriodic (by norm_num : (1 / 2 : ℝ) < 2) b c))).re| ≤
      (K / 2) * (l2Norm L (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) a) ^ 2 +
        l2Norm L (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) c) ^ 2) := by
  have hanti : crossPeriodic (by norm_num : (1 / 2 : ℝ) < 2) b c =
      -(crossPeriodic (by norm_num : (1 / 2 : ℝ) < 2) c b) := by
    refine toContinuousMap_injective L (by norm_num : (1 / 2 : ℝ) < 2)
      (ContinuousMap.ext fun θ ↦ ?_)
    simp only [toContinuousMap_crossPeriodic, map_neg, neg_apply]
    exact crossC3_anticomm _ _
  rw [hanti, map_neg, l2Inner_def, inner_neg_right, mul_neg, Complex.neg_re, abs_neg]
  exact abs_re_l2Inner_crossPeriodic_le_left L a c b hK hb

private lemma l2Norm_derivIter_le_hmNorm (L : ℝ) [Fact (0 < L)] (j : Fin 3)
    (u : CircleSobolev 2 E₃) :
    l2Norm L (derivIter (s := (0 : ℝ)) (t := (2 : ℝ)) L j.val
        (by rw [zero_add]; exact Nat.cast_le.mpr (Nat.lt_succ_iff.mp j.isLt)) u) ^ 2 ≤
      hmNorm L 2 u ^ 2 := by
  rw [hmNorm_sq_eq_sum]
  exact Finset.single_le_sum (f := fun k : Fin 3 ↦
    l2Norm L (derivIter (s := (0 : ℝ)) (t := (2 : ℝ)) L k.val
      (by rw [zero_add]; exact Nat.cast_le.mpr (Nat.lt_succ_iff.mp k.isLt)) u) ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)

private lemma derivative_cross_rhs_h1 (L : ℝ) [Fact (0 < L)] (x : CircleSobolev 4 E₃) :
    CircleSobolev.derivative L (by norm_num : (1 : ℝ) + 1 ≤ 2)
        (crossPeriodic (by norm_num : (1 / 2 : ℝ) < 2)
          (CircleSobolev.derivative L (by norm_num : (2 : ℝ) + 1 ≤ 4) x)
          (derivIter L 2 (by norm_num : (2 : ℝ) + 2 ≤ 4) x)) =
      crossPeriodic (by norm_num : (1 / 2 : ℝ) < 1)
        (CircleSobolev.derivative L (by norm_num : (1 : ℝ) + 1 ≤ 4) x)
        (derivIter L 3 (by norm_num : (1 : ℝ) + 3 ≤ 4) x) := by
  have hle := derivative_crossPeriodic L (s := 1) (t := 2) (by norm_num) (by norm_num)
    (CircleSobolev.derivative L (by norm_num : (2 : ℝ) + 1 ≤ 4) x)
    (derivIter L 2 (by norm_num : (2 : ℝ) + 2 ≤ 4) x)
  have h1 : CircleSobolev.derivative L (by norm_num : (1 : ℝ) + 1 ≤ 2)
        (CircleSobolev.derivative L (by norm_num : (2 : ℝ) + 1 ≤ 4) x) =
      CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2)
        (derivIter L 2 (by norm_num : (2 : ℝ) + 2 ≤ 4) x) :=
    CircleSobolev.ext (funext fun n ↦ by simp [sq, mul_smul])
  have h2 : CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2)
        (CircleSobolev.derivative L (by norm_num : (2 : ℝ) + 1 ≤ 4) x) =
      CircleSobolev.derivative L (by norm_num : (1 : ℝ) + 1 ≤ 4) x :=
    CircleSobolev.ext (funext fun n ↦ by simp)
  have h3 : CircleSobolev.derivative L (by norm_num : (1 : ℝ) + 1 ≤ 2)
        (derivIter L 2 (by norm_num : (2 : ℝ) + 2 ≤ 4) x) =
      derivIter L 3 (by norm_num : (1 : ℝ) + 3 ≤ 4) x :=
    CircleSobolev.ext (funext fun n ↦ by simp [pow_succ', mul_smul])
  have hzero : crossPeriodic (by norm_num : (1 / 2 : ℝ) < 1)
      (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2)
        (derivIter L 2 (by norm_num : (2 : ℝ) + 2 ≤ 4) x))
      (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2)
        (derivIter L 2 (by norm_num : (2 : ℝ) + 2 ≤ 4) x)) = 0 := by
    refine toContinuousMap_injective L (by norm_num : (1 / 2 : ℝ) < 1)
      (ContinuousMap.ext fun θ ↦ ?_)
    simp [toContinuousMap_crossPeriodic]
  rw [hle, h1, hzero, zero_add, h2, h3]

private lemma diff_rhs_eq (L : ℝ) [Fact (0 < L)] (x y : CircleSobolev 4 E₃) :
    crossPeriodic (by norm_num : (1 / 2 : ℝ) < 2)
          (CircleSobolev.derivative L (by norm_num : (2 : ℝ) + 1 ≤ 4) x)
          (derivIter L 2 (by norm_num : (2 : ℝ) + 2 ≤ 4) x) -
        crossPeriodic (by norm_num : (1 / 2 : ℝ) < 2)
          (CircleSobolev.derivative L (by norm_num : (2 : ℝ) + 1 ≤ 4) y)
          (derivIter L 2 (by norm_num : (2 : ℝ) + 2 ≤ 4) y) =
      crossPeriodic (by norm_num : (1 / 2 : ℝ) < 2)
          (CircleSobolev.derivative L (by norm_num : (2 : ℝ) + 1 ≤ 4) (x - y))
          (derivIter L 2 (by norm_num : (2 : ℝ) + 2 ≤ 4) x) +
        crossPeriodic (by norm_num : (1 / 2 : ℝ) < 2)
          (CircleSobolev.derivative L (by norm_num : (2 : ℝ) + 1 ≤ 4) y)
          (derivIter L 2 (by norm_num : (2 : ℝ) + 2 ≤ 4) (x - y)) := by
  have h1 : CircleSobolev.derivative L (by norm_num : (2 : ℝ) + 1 ≤ 4) (x - y) =
      CircleSobolev.derivative L (by norm_num : (2 : ℝ) + 1 ≤ 4) x -
        CircleSobolev.derivative L (by norm_num : (2 : ℝ) + 1 ≤ 4) y := map_sub _ x y
  have h2 : derivIter L 2 (by norm_num : (2 : ℝ) + 2 ≤ 4) (x - y) =
      derivIter L 2 (by norm_num : (2 : ℝ) + 2 ≤ 4) x -
        derivIter L 2 (by norm_num : (2 : ℝ) + 2 ≤ 4) y := map_sub _ x y
  rw [h1, h2, map_sub, sub_apply, map_sub]
  abel

private lemma energy_deriv_bound (L : ℝ) [hL : Fact (0 < L)] :
    ∃ C > 0, ∀ {x y : CircleSobolev 4 E₃}, IsRealPeriodic x → IsRealPeriodic y →
      let w : CircleSobolev 2 E₃ := CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (x - y)
      let F : CircleSobolev 2 E₃ :=
        crossPeriodic (by norm_num : (1 / 2 : ℝ) < 2)
            (CircleSobolev.derivative L (by norm_num : (2 : ℝ) + 1 ≤ 4) x)
            (derivIter L 2 (by norm_num : (2 : ℝ) + 2 ≤ 4) x) -
          crossPeriodic (by norm_num : (1 / 2 : ℝ) < 2)
            (CircleSobolev.derivative L (by norm_num : (2 : ℝ) + 1 ≤ 4) y)
            (derivIter L 2 (by norm_num : (2 : ℝ) + 2 ≤ 4) y)
      2 * ∑ j : Fin 3,
          (l2Inner L
            (derivIter (s := (0 : ℝ)) (t := (2 : ℝ)) L j.val
              (by rw [zero_add]; exact Nat.cast_le.mpr (Nat.lt_succ_iff.mp j.isLt)) w)
            (derivIter (s := (0 : ℝ)) (t := (2 : ℝ)) L j.val
              (by rw [zero_add]; exact Nat.cast_le.mpr (Nat.lt_succ_iff.mp j.isLt)) F)).re ≤
        C * (‖x‖ + ‖y‖) * hmNorm L 2 w ^ 2 := by
  have hL0 : 0 ≤ L := hL.out.le
  obtain ⟨Chm, hChm_pos, hChm⟩ := norm_le_mul_hmNorm (E := E₃) L 2
  let C2 : ℝ := √(∑' n : ℤ, weight (-(2 * (2 : ℝ))) n)
  let C : ℝ := 2 * (2 * C2 * (2 * π / L) ^ 2 + C2 * (2 * π / L) +
    Real.sqrt L * crossH1H0Const * (2 * π / L) * Chm * (2 * π / L) ^ 4) + 1
  have hc0 : 0 ≤ crossH1H0Const := crossH1H0Const_nonneg
  have hC_pos : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC_pos, fun {x y} hx hy ↦ ?_⟩
  dsimp only
  let z : CircleSobolev 4 E₃ := x - y
  let w : CircleSobolev 2 E₃ := CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) z
  let F : CircleSobolev 2 E₃ :=
    crossPeriodic (by norm_num : (1 / 2 : ℝ) < 2)
        (CircleSobolev.derivative L (by norm_num : (2 : ℝ) + 1 ≤ 4) x)
        (derivIter L 2 (by norm_num : (2 : ℝ) + 2 ≤ 4) x) -
      crossPeriodic (by norm_num : (1 / 2 : ℝ) < 2)
        (CircleSobolev.derivative L (by norm_num : (2 : ℝ) + 1 ≤ 4) y)
        (derivIter L 2 (by norm_num : (2 : ℝ) + 2 ≤ 4) y)
  have hz_real : IsRealPeriodic z := hx.sub hy
  let x2 : CircleSobolev 2 E₃ := derivIter L 2 (by norm_num : (2 : ℝ) + 2 ≤ 4) x
  let y1 : CircleSobolev 2 E₃ := CircleSobolev.derivative L (by norm_num : (2 : ℝ) + 1 ≤ 4) y
  let z1 : CircleSobolev 2 E₃ := CircleSobolev.derivative L (by norm_num : (2 : ℝ) + 1 ≤ 4) z
  let z2 : CircleSobolev 2 E₃ := derivIter L 2 (by norm_num : (2 : ℝ) + 2 ≤ 4) z
  have hy1_real : IsRealPeriodic y1 := hy.derivative L _
  have hz2_real : IsRealPeriodic z2 := derivIter_isRealPeriodic L 2 _ hz_real
  have hF_eq : F = crossPeriodic (by norm_num : (1 / 2 : ℝ) < 2) z1 x2 +
      crossPeriodic (by norm_num : (1 / 2 : ℝ) < 2) y1 z2 := diff_rhs_eq L x y
  have hx2_bd : ∀ θ : AddCircle L,
      ‖toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 2) x2 θ‖ ≤
        C2 * (2 * π / L) ^ 2 * ‖x‖ := fun θ ↦ by
    calc ‖toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 2) x2 θ‖
        ≤ ‖toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 2) x2‖ :=
          ContinuousMap.norm_coe_le_norm _ θ
      _ ≤ C2 * ‖x2‖ := norm_toContinuousMap_le L (by norm_num : (1 / 2 : ℝ) < 2) x2
      _ ≤ C2 * ((2 * π / L) ^ 2 * ‖x‖) :=
          mul_le_mul_of_nonneg_left (norm_derivIter_le L 2 _ x) (Real.sqrt_nonneg _)
      _ = C2 * (2 * π / L) ^ 2 * ‖x‖ := by ring
  have hy1_bd : ∀ θ : AddCircle L,
      ‖toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 2) y1 θ‖ ≤
        C2 * (2 * π / L) * ‖y‖ := fun θ ↦ by
    calc ‖toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 2) y1 θ‖
        ≤ ‖toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 2) y1‖ :=
          ContinuousMap.norm_coe_le_norm _ θ
      _ ≤ C2 * ‖y1‖ := norm_toContinuousMap_le L (by norm_num : (1 / 2 : ℝ) < 2) y1
      _ ≤ C2 * ((2 * π / L) * ‖y‖) :=
          mul_le_mul_of_nonneg_left (norm_derivative_le L _ y) (Real.sqrt_nonneg _)
      _ = C2 * (2 * π / L) * ‖y‖ := by ring
  have hw0_sq : l2Norm L (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) w) ^ 2 ≤
      hmNorm L 2 w ^ 2 := by
    have h0 := l2Norm_derivIter_le_hmNorm L 0 w
    have heq : derivIter (s := (0 : ℝ)) (t := (2 : ℝ)) L (0 : Fin 3).val
        (by rw [zero_add]; exact Nat.cast_le.mpr (Nat.lt_succ_iff.mp (0 : Fin 3).isLt)) w =
        CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) w :=
      CircleSobolev.ext (funext fun n ↦ by simp)
    rwa [heq] at h0
  have hw1_sq : l2Norm L (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) z1) ^ 2 ≤
      hmNorm L 2 w ^ 2 := by
    have h1 := l2Norm_derivIter_le_hmNorm L 1 w
    have heq : derivIter (s := (0 : ℝ)) (t := (2 : ℝ)) L (1 : Fin 3).val
        (by rw [zero_add]; exact Nat.cast_le.mpr (Nat.lt_succ_iff.mp (1 : Fin 3).isLt)) w =
        CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) z1 :=
      CircleSobolev.ext (funext fun n ↦ by simp [w, z1])
    rwa [heq] at h1
  have hw2_sq : l2Norm L (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) z2) ^ 2 ≤
      hmNorm L 2 w ^ 2 := by
    have h2 := l2Norm_derivIter_le_hmNorm L 2 w
    have heq : derivIter (s := (0 : ℝ)) (t := (2 : ℝ)) L (2 : Fin 3).val
        (by rw [zero_add]; exact Nat.cast_le.mpr (Nat.lt_succ_iff.mp (2 : Fin 3).isLt)) w =
        CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) z2 :=
      CircleSobolev.ext (funext fun n ↦ by simp [w, z2])
    rwa [heq] at h2
  -- Term j = 0
  have hj0 :
      (l2Inner L
          (derivIter (s := (0 : ℝ)) (t := (2 : ℝ)) L (0 : Fin 3).val
            (by rw [zero_add]; exact Nat.cast_le.mpr (Nat.lt_succ_iff.mp (0 : Fin 3).isLt)) w)
          (derivIter (s := (0 : ℝ)) (t := (2 : ℝ)) L (0 : Fin 3).val
            (by rw [zero_add]; exact Nat.cast_le.mpr (Nat.lt_succ_iff.mp (0 : Fin 3).isLt))
            F)).re ≤
        (C2 * (2 * π / L) ^ 2 * ‖x‖ + C2 * (2 * π / L) * ‖y‖) * hmNorm L 2 w ^ 2 := by
    have hd0 : ∀ u : CircleSobolev 2 E₃,
        derivIter (s := (0 : ℝ)) (t := (2 : ℝ)) L (0 : Fin 3).val
            (by rw [zero_add]; exact Nat.cast_le.mpr (Nat.lt_succ_iff.mp (0 : Fin 3).isLt)) u =
          CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) u :=
      fun u ↦ CircleSobolev.ext (funext fun n ↦ by simp)
    rw [hd0 w, hd0 F, hF_eq, map_add, l2Inner_def, inner_add_right, mul_add, Complex.add_re]
    have ha := abs_re_l2Inner_crossPeriodic_le_left L w z1 x2
      (by have : 0 ≤ C2 := Real.sqrt_nonneg _; positivity) hx2_bd
    have hb := abs_re_l2Inner_crossPeriodic_le_right L w y1 z2
      (by have : 0 ≤ C2 := Real.sqrt_nonneg _; positivity) hy1_bd
    have ha' : (l2Inner L (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) w)
        (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2)
          (crossPeriodic (by norm_num : (1 / 2 : ℝ) < 2) z1 x2))).re ≤
        C2 * (2 * π / L) ^ 2 * ‖x‖ * hmNorm L 2 w ^ 2 := by
      have hsub := (le_abs_self _).trans ha
      have hpos : 0 ≤ C2 * (2 * π / L) ^ 2 * ‖x‖ / 2 := by
        have : 0 ≤ C2 := Real.sqrt_nonneg _; positivity
      calc _ ≤ (C2 * (2 * π / L) ^ 2 * ‖x‖ / 2) *
              (l2Norm L (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) w) ^ 2 +
                l2Norm L (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) z1) ^ 2) := hsub
        _ ≤ (C2 * (2 * π / L) ^ 2 * ‖x‖ / 2) * (hmNorm L 2 w ^ 2 + hmNorm L 2 w ^ 2) :=
            mul_le_mul_of_nonneg_left (add_le_add hw0_sq hw1_sq) hpos
        _ = C2 * (2 * π / L) ^ 2 * ‖x‖ * hmNorm L 2 w ^ 2 := by ring
    have hb' : (l2Inner L (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) w)
        (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2)
          (crossPeriodic (by norm_num : (1 / 2 : ℝ) < 2) y1 z2))).re ≤
        C2 * (2 * π / L) * ‖y‖ * hmNorm L 2 w ^ 2 := by
      have hsub := (le_abs_self _).trans hb
      have hpos : 0 ≤ C2 * (2 * π / L) * ‖y‖ / 2 := by
        have : 0 ≤ C2 := Real.sqrt_nonneg _; positivity
      calc _ ≤ (C2 * (2 * π / L) * ‖y‖ / 2) *
              (l2Norm L (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) w) ^ 2 +
                l2Norm L (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) z2) ^ 2) := hsub
        _ ≤ (C2 * (2 * π / L) * ‖y‖ / 2) * (hmNorm L 2 w ^ 2 + hmNorm L 2 w ^ 2) :=
            mul_le_mul_of_nonneg_left (add_le_add hw0_sq hw2_sq) hpos
        _ = C2 * (2 * π / L) * ‖y‖ * hmNorm L 2 w ^ 2 := by ring
    change (l2Inner L (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) w)
        (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2)
          (crossPeriodic (by norm_num : (1 / 2 : ℝ) < 2) z1 x2))).re +
      (l2Inner L (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) w)
        (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2)
          (crossPeriodic (by norm_num : (1 / 2 : ℝ) < 2) y1 z2))).re ≤ _
    linarith
  -- Term j = 1
  have hj1 :
      (l2Inner L
          (derivIter (s := (0 : ℝ)) (t := (2 : ℝ)) L (1 : Fin 3).val
            (by rw [zero_add]; exact Nat.cast_le.mpr (Nat.lt_succ_iff.mp (1 : Fin 3).isLt)) w)
          (derivIter (s := (0 : ℝ)) (t := (2 : ℝ)) L (1 : Fin 3).val
            (by rw [zero_add]; exact Nat.cast_le.mpr (Nat.lt_succ_iff.mp (1 : Fin 3).isLt))
            F)).re ≤
        C2 * (2 * π / L) ^ 2 * ‖x‖ * hmNorm L 2 w ^ 2 := by
    let w1_h1 : CircleSobolev 1 E₃ := CircleSobolev.derivative L (by norm_num : (1 : ℝ) + 1 ≤ 2) w
    let F_h1 : CircleSobolev 1 E₃ := CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) F
    have hw1_eq : derivIter (s := (0 : ℝ)) (t := (2 : ℝ)) L (1 : Fin 3).val
        (by rw [zero_add]; exact Nat.cast_le.mpr (Nat.lt_succ_iff.mp (1 : Fin 3).isLt)) w =
        CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) w1_h1 :=
      CircleSobolev.ext (funext fun n ↦ by simp [w1_h1])
    have hF1_eq : derivIter (s := (0 : ℝ)) (t := (2 : ℝ)) L (1 : Fin 3).val
        (by rw [zero_add]; exact Nat.cast_le.mpr (Nat.lt_succ_iff.mp (1 : Fin 3).isLt)) F =
        CircleSobolev.derivative L (by norm_num : (0 : ℝ) + 1 ≤ 1) F_h1 :=
      CircleSobolev.ext (funext fun n ↦ by simp [F_h1])
    have hw2_eq : CircleSobolev.derivative L (by norm_num : (0 : ℝ) + 1 ≤ 1) w1_h1 =
        CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) z2 :=
      CircleSobolev.ext (funext fun n ↦ by simp [w1_h1, w, z2, sq, mul_smul])
    have hF0_eq : CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) F_h1 =
        CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) F :=
      inclusion_inclusion _ _ F
    rw [hw1_eq, hF1_eq, l2Inner_derivative_right L w1_h1 F_h1, hw2_eq, hF0_eq, hF_eq, map_add,
      l2Inner_def, inner_add_right, mul_add, Complex.neg_re, Complex.add_re]
    have hkill : l2Inner L (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) z2)
        (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2)
          (crossPeriodic (by norm_num : (1 / 2 : ℝ) < 2) y1 z2)) = 0 :=
      l2Inner_crossPeriodic_right_eq_zero L (by norm_num : (1 / 2 : ℝ) < 2) hz2_real hy1_real
    have ha := abs_re_l2Inner_crossPeriodic_le_left L z2 z1 x2
      (by have : 0 ≤ C2 := Real.sqrt_nonneg _; positivity) hx2_bd
    have hkill_re : ((L : ℂ) * inner ℂ (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) z2)
        (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2)
          (crossPeriodic (by norm_num : (1 / 2 : ℝ) < 2) y1 z2))).re = 0 := by
      simpa [l2Inner_def] using congrArg Complex.re hkill
    change -((l2Inner L (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) z2)
          (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2)
            (crossPeriodic (by norm_num : (1 / 2 : ℝ) < 2) z1 x2))).re +
        ((L : ℂ) * inner ℂ (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) z2)
          (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2)
            (crossPeriodic (by norm_num : (1 / 2 : ℝ) < 2) y1 z2))).re) ≤ _
    rw [hkill_re, add_zero]
    have hpos : 0 ≤ C2 * (2 * π / L) ^ 2 * ‖x‖ / 2 := by
      have : 0 ≤ C2 := Real.sqrt_nonneg _; positivity
    calc -(l2Inner L (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) z2)
          (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2)
            (crossPeriodic (by norm_num : (1 / 2 : ℝ) < 2) z1 x2))).re
        ≤ |(l2Inner L (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) z2)
            (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2)
              (crossPeriodic (by norm_num : (1 / 2 : ℝ) < 2) z1 x2))).re| :=
          neg_le_abs _
      _ ≤ (C2 * (2 * π / L) ^ 2 * ‖x‖ / 2) *
            (l2Norm L (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) z2) ^ 2 +
              l2Norm L (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) z1) ^ 2) := ha
      _ ≤ (C2 * (2 * π / L) ^ 2 * ‖x‖ / 2) * (hmNorm L 2 w ^ 2 + hmNorm L 2 w ^ 2) :=
          mul_le_mul_of_nonneg_left (add_le_add hw2_sq hw1_sq) hpos
      _ = C2 * (2 * π / L) ^ 2 * ‖x‖ * hmNorm L 2 w ^ 2 := by ring
  -- Term j = 2
  have hj2 :
      (l2Inner L
          (derivIter (s := (0 : ℝ)) (t := (2 : ℝ)) L (2 : Fin 3).val
            (by rw [zero_add]; exact Nat.cast_le.mpr (Nat.lt_succ_iff.mp (2 : Fin 3).isLt)) w)
          (derivIter (s := (0 : ℝ)) (t := (2 : ℝ)) L (2 : Fin 3).val
            (by rw [zero_add]; exact Nat.cast_le.mpr (Nat.lt_succ_iff.mp (2 : Fin 3).isLt))
            F)).re ≤
        Real.sqrt L * crossH1H0Const * (2 * π / L) * Chm * (2 * π / L) ^ 4 * ‖x‖ *
          hmNorm L 2 w ^ 2 := by
    let x1_1 : CircleSobolev 1 E₃ := CircleSobolev.derivative L (by norm_num : (1 : ℝ) + 1 ≤ 4) x
    let x3_1 : CircleSobolev 1 E₃ := derivIter L 3 (by norm_num : (1 : ℝ) + 3 ≤ 4) x
    let x4_0 : CircleSobolev 0 E₃ := derivIter L 4 (by norm_num : (0 : ℝ) + 4 ≤ 4) x
    let y1_1 : CircleSobolev 1 E₃ := CircleSobolev.derivative L (by norm_num : (1 : ℝ) + 1 ≤ 4) y
    let y3_1 : CircleSobolev 1 E₃ := derivIter L 3 (by norm_num : (1 : ℝ) + 3 ≤ 4) y
    let z1_2 : CircleSobolev 2 E₃ := CircleSobolev.derivative L (by norm_num : (2 : ℝ) + 1 ≤ 4) z
    let z1_1 : CircleSobolev 1 E₃ := CircleSobolev.derivative L (by norm_num : (1 : ℝ) + 1 ≤ 4) z
    let z2_1 : CircleSobolev 1 E₃ := derivIter L 2 (by norm_num : (1 : ℝ) + 2 ≤ 4) z
    let z3_1 : CircleSobolev 1 E₃ := derivIter L 3 (by norm_num : (1 : ℝ) + 3 ≤ 4) z
    have hx3_real : IsRealPeriodic x3_1 := derivIter_isRealPeriodic L 3 _ hx
    have hy1_1_real : IsRealPeriodic y1_1 := hy.derivative L _
    have hz2_1_real : IsRealPeriodic z2_1 := derivIter_isRealPeriodic L 2 _ hz_real
    have hz3_1_real : IsRealPeriodic z3_1 := derivIter_isRealPeriodic L 3 _ hz_real
    have hD1_F : CircleSobolev.derivative L (by norm_num : (1 : ℝ) + 1 ≤ 2) F =
        crossPeriodic (by norm_num : (1 / 2 : ℝ) < 1) z1_1 x3_1 +
          crossPeriodic (by norm_num : (1 / 2 : ℝ) < 1) y1_1 z3_1 := by
      have hz1_eq : z1_1 = x1_1 - y1_1 := map_sub _ x y
      have hz3_eq : z3_1 = x3_1 - y3_1 := map_sub _ x y
      dsimp only [F]
      rw [map_sub, derivative_cross_rhs_h1 L x, derivative_cross_rhs_h1 L y,
        hz1_eq, hz3_eq, map_sub, sub_apply, map_sub]
      abel
    have hD2_F : derivIter (s := (0 : ℝ)) (t := (2 : ℝ)) L (2 : Fin 3).val
          (by rw [zero_add]; exact Nat.cast_le.mpr (Nat.lt_succ_iff.mp (2 : Fin 3).isLt)) F =
        CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1)
            (crossPeriodic (by norm_num : (1 / 2 : ℝ) < 1) z2_1 x3_1) +
          crossH1H0 z1_1 x4_0 +
          CircleSobolev.derivative L (by norm_num : (0 : ℝ) + 1 ≤ 1)
            (crossPeriodic (by norm_num : (1 / 2 : ℝ) < 1) y1_1 z3_1) := by
      have hcomp : derivIter (s := (0 : ℝ)) (t := (2 : ℝ)) L (2 : Fin 3).val
            (by rw [zero_add]; exact Nat.cast_le.mpr (Nat.lt_succ_iff.mp (2 : Fin 3).isLt)) F =
          CircleSobolev.derivative L (by norm_num : (0 : ℝ) + 1 ≤ 1)
            (CircleSobolev.derivative L (by norm_num : (1 : ℝ) + 1 ≤ 2) F) :=
        CircleSobolev.ext (funext fun n ↦ by simp [sq, mul_smul])
      have hinc_z1 : CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) z1_2 = z1_1 :=
        CircleSobolev.ext (funext fun n ↦ by simp [z1_2, z1_1])
      have hder_z1 : CircleSobolev.derivative L (by norm_num : (1 : ℝ) + 1 ≤ 2) z1_2 = z2_1 :=
        CircleSobolev.ext (funext fun n ↦ by simp [z1_2, z2_1, sq, mul_smul])
      have hder_x3 : CircleSobolev.derivative L (by norm_num : (0 : ℝ) + 1 ≤ 1) x3_1 = x4_0 :=
        CircleSobolev.ext (funext fun n ↦ by simp [x3_1, x4_0, pow_succ', mul_smul])
      rw [hcomp, hD1_F, map_add, ← hinc_z1, derivative_crossPeriodic_h2_h1 L z1_2 x3_1,
        hder_z1, hinc_z1, hder_x3, crossH1H0_inclusion_right]
    have hw2_eq : derivIter (s := (0 : ℝ)) (t := (2 : ℝ)) L (2 : Fin 3).val
        (by rw [zero_add]; exact Nat.cast_le.mpr (Nat.lt_succ_iff.mp (2 : Fin 3).isLt)) w =
        CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) z2_1 :=
      CircleSobolev.ext (funext fun n ↦ by simp [w, z2_1])
    have hkill1 : l2Inner L (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) z2_1)
        (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1)
          (crossPeriodic (by norm_num : (1 / 2 : ℝ) < 1) z2_1 x3_1)) = 0 :=
      l2Inner_crossPeriodic_left_eq_zero L (by norm_num : (1 / 2 : ℝ) < 1) hz2_1_real hx3_real
    have hkill2 : l2Inner L (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) z2_1)
        (CircleSobolev.derivative L (by norm_num : (0 : ℝ) + 1 ≤ 1)
          (crossPeriodic (by norm_num : (1 / 2 : ℝ) < 1) y1_1 z3_1)) = 0 := by
      rw [l2Inner_derivative_right L z2_1]
      have hder_z2 : CircleSobolev.derivative L (by norm_num : (0 : ℝ) + 1 ≤ 1) z2_1 =
          CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) z3_1 :=
        CircleSobolev.ext (funext fun n ↦ by simp [z2_1, z3_1, pow_succ', mul_smul])
      rw [hder_z2, l2Inner_crossPeriodic_right_eq_zero L (by norm_num : (1 / 2 : ℝ) < 1)
        hz3_1_real hy1_1_real, neg_zero]
    rw [hw2_eq, hD2_F, l2Inner_def, inner_add_right, inner_add_right, mul_add, mul_add,
      Complex.add_re, Complex.add_re]
    have hkill1_re : ((L : ℂ) * inner ℂ (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) z2_1)
        (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1)
          (crossPeriodic (by norm_num : (1 / 2 : ℝ) < 1) z2_1 x3_1))).re = 0 := by
      simpa [l2Inner_def] using congrArg Complex.re hkill1
    have hkill2_re : ((L : ℂ) * inner ℂ (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) z2_1)
        (CircleSobolev.derivative L (by norm_num : (0 : ℝ) + 1 ≤ 1)
          (crossPeriodic (by norm_num : (1 / 2 : ℝ) < 1) y1_1 z3_1))).re = 0 := by
      simpa [l2Inner_def] using congrArg Complex.re hkill2
    change ((L : ℂ) * inner ℂ _ _).re + ((L : ℂ) * inner ℂ _ _).re +
        ((L : ℂ) * inner ℂ _ _).re ≤ _
    rw [hkill1_re, hkill2_re, zero_add, add_zero]
    have hz1_1_eq : z1_1 = CircleSobolev.derivative L (by norm_num : (1 : ℝ) + 1 ≤ 2) w :=
      CircleSobolev.ext (funext fun n ↦ by simp [z1_1, w])
    have hz1_bd : ‖z1_1‖ ≤ (2 * π / L) * Chm * hmNorm L 2 w := by
      rw [hz1_1_eq]
      calc ‖CircleSobolev.derivative L (by norm_num : (1 : ℝ) + 1 ≤ 2) w‖
          ≤ (2 * π / L) * ‖w‖ := norm_derivative_le L _ w
        _ ≤ (2 * π / L) * (Chm * hmNorm L 2 w) :=
            mul_le_mul_of_nonneg_left (hChm w) (div_nonneg (by positivity) hL0)
        _ = (2 * π / L) * Chm * hmNorm L 2 w := by ring
    have hx4_bd : ‖x4_0‖ ≤ (2 * π / L) ^ 4 * ‖x‖ := norm_derivIter_le L 4 _ x
    have hw2_l2 : Real.sqrt L * ‖CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) z2_1‖ ≤
        hmNorm L 2 w := by
      have hinc2 : CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) z2_1 =
          CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) z2 :=
        CircleSobolev.ext (funext fun n ↦ by simp [z2_1, z2])
      rw [hinc2, ← l2Norm_def]
      exact (pow_le_pow_iff_left₀ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
        (hmNorm_nonneg L 2 w) two_ne_zero).1 hw2_sq
    have hprod_bd : crossH1H0Const * ‖z1_1‖ * ‖x4_0‖ ≤
        crossH1H0Const * ((2 * π / L) * Chm * hmNorm L 2 w) * ((2 * π / L) ^ 4 * ‖x‖) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hz1_bd hc0) hx4_bd (norm_nonneg _)
        (mul_nonneg hc0 (mul_nonneg
          (mul_nonneg (div_nonneg (by positivity) hL0) hChm_pos.le) (hmNorm_nonneg L 2 w)))
    calc ((L : ℂ) * inner ℂ (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) z2_1)
          (crossH1H0 z1_1 x4_0)).re
        ≤ ‖(L : ℂ) * inner ℂ (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) z2_1)
            (crossH1H0 z1_1 x4_0)‖ := Complex.re_le_norm _
      _ = L * ‖inner ℂ (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) z2_1)
            (crossH1H0 z1_1 x4_0)‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hL0]
      _ ≤ L * (‖CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) z2_1‖ *
            ‖crossH1H0 z1_1 x4_0‖) :=
          mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) hL0
      _ = (Real.sqrt L * ‖CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) z2_1‖) *
            (Real.sqrt L * ‖crossH1H0 z1_1 x4_0‖) := by
          calc L * (‖CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) z2_1‖ *
                ‖crossH1H0 z1_1 x4_0‖)
              = (Real.sqrt L * Real.sqrt L) *
                  (‖CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) z2_1‖ *
                    ‖crossH1H0 z1_1 x4_0‖) := by rw [Real.mul_self_sqrt hL0]
            _ = _ := by ring
      _ ≤ hmNorm L 2 w * (Real.sqrt L * (crossH1H0Const * ‖z1_1‖ * ‖x4_0‖)) :=
          mul_le_mul hw2_l2
            (mul_le_mul_of_nonneg_left (norm_crossH1H0_le z1_1 x4_0) (Real.sqrt_nonneg L))
            (by positivity) (hmNorm_nonneg L 2 w)
      _ ≤ hmNorm L 2 w * (Real.sqrt L * (crossH1H0Const *
            ((2 * π / L) * Chm * hmNorm L 2 w) * ((2 * π / L) ^ 4 * ‖x‖))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprod_bd (Real.sqrt_nonneg L))
            (hmNorm_nonneg L 2 w)
      _ = Real.sqrt L * crossH1H0Const * (2 * π / L) * Chm * (2 * π / L) ^ 4 * ‖x‖ *
            hmNorm L 2 w ^ 2 := by ring
  -- Combine j = 0, 1, 2
  have h012 :
      (l2Inner L
          (derivIter (s := (0 : ℝ)) (t := (2 : ℝ)) L (0 : Fin 3).val
            (by rw [zero_add]; exact Nat.cast_le.mpr (Nat.lt_succ_iff.mp (0 : Fin 3).isLt)) w)
          (derivIter (s := (0 : ℝ)) (t := (2 : ℝ)) L (0 : Fin 3).val
            (by rw [zero_add]; exact Nat.cast_le.mpr (Nat.lt_succ_iff.mp (0 : Fin 3).isLt))
            F)).re +
        (l2Inner L
          (derivIter (s := (0 : ℝ)) (t := (2 : ℝ)) L (1 : Fin 3).val
            (by rw [zero_add]; exact Nat.cast_le.mpr (Nat.lt_succ_iff.mp (1 : Fin 3).isLt)) w)
          (derivIter (s := (0 : ℝ)) (t := (2 : ℝ)) L (1 : Fin 3).val
            (by rw [zero_add]; exact Nat.cast_le.mpr (Nat.lt_succ_iff.mp (1 : Fin 3).isLt))
            F)).re +
        (l2Inner L
          (derivIter (s := (0 : ℝ)) (t := (2 : ℝ)) L (2 : Fin 3).val
            (by rw [zero_add]; exact Nat.cast_le.mpr (Nat.lt_succ_iff.mp (2 : Fin 3).isLt)) w)
          (derivIter (s := (0 : ℝ)) (t := (2 : ℝ)) L (2 : Fin 3).val
            (by rw [zero_add]; exact Nat.cast_le.mpr (Nat.lt_succ_iff.mp (2 : Fin 3).isLt))
            F)).re ≤
      (2 * C2 * (2 * π / L) ^ 2 + C2 * (2 * π / L) +
        Real.sqrt L * crossH1H0Const * (2 * π / L) * Chm * (2 * π / L) ^ 4) *
        (‖x‖ + ‖y‖) * hmNorm L 2 w ^ 2 := by
    have hcoeff1 : 0 ≤ C2 * (2 * π / L) ^ 2 := by positivity
    have hcoeff2 : 0 ≤ C2 * (2 * π / L) := by positivity
    have hcoeff3 :
        0 ≤ Real.sqrt L * crossH1H0Const * (2 * π / L) * Chm * (2 * π / L) ^ 4 := by positivity
    calc _ ≤ (C2 * (2 * π / L) ^ 2 * ‖x‖ + C2 * (2 * π / L) * ‖y‖) * hmNorm L 2 w ^ 2 +
            C2 * (2 * π / L) ^ 2 * ‖x‖ * hmNorm L 2 w ^ 2 +
            Real.sqrt L * crossH1H0Const * (2 * π / L) * Chm * (2 * π / L) ^ 4 * ‖x‖ *
              hmNorm L 2 w ^ 2 := add_le_add (add_le_add hj0 hj1) hj2
      _ ≤ (2 * C2 * (2 * π / L) ^ 2 + C2 * (2 * π / L) +
            Real.sqrt L * crossH1H0Const * (2 * π / L) * Chm * (2 * π / L) ^ 4) *
            (‖x‖ + ‖y‖) * hmNorm L 2 w ^ 2 := by
          have hx0 : 0 ≤ ‖x‖ := norm_nonneg x
          have hy0 : 0 ≤ ‖y‖ := norm_nonneg y
          have hE : 0 ≤ hmNorm L 2 w ^ 2 := sq_nonneg _
          nlinarith [mul_nonneg hcoeff1 (mul_nonneg hy0 hE),
            mul_nonneg hcoeff2 (mul_nonneg hx0 hE),
            mul_nonneg hcoeff3 (mul_nonneg hy0 hE)]
  rw [Fin.sum_univ_three]
  have h2_le := mul_le_mul_of_nonneg_left h012 (by norm_num : (0 : ℝ) ≤ 2)
  refine h2_le.trans ?_
  have h0_xyE : 0 ≤ (‖x‖ + ‖y‖) * hmNorm L 2 w ^ 2 :=
    mul_nonneg (add_nonneg (norm_nonneg x) (norm_nonneg y)) (sq_nonneg _)
  dsimp [C]
  nlinarith

/-- **Unconditional $H^4$ uniqueness**: any two solutions of the periodic Da Rios binormal
curvature flow sharing the same initial datum $x_0 \in H^4(\mathbb{T}_L, \mathbb{R}^3)$ agree
for all $t \ge 0$ (without assuming arclength parametrization). -/
theorem IsPeriodicBinormalSolution.eq_of_nonneg {L : ℝ} [hL : Fact (0 < L)]
    {x y : ℝ → CircleSobolev 4 E₃} {x₀ : CircleSobolev 4 E₃}
    (hsol₁ : IsPeriodicBinormalSolution L x x₀)
    (hsol₂ : IsPeriodicBinormalSolution L y x₀)
    {t : ℝ} (ht : 0 ≤ t) : x t = y t := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [hsol₁.at_zero, hsol₂.at_zero]
  obtain ⟨C, hC_pos, hC⟩ := energy_deriv_bound L
  obtain ⟨M₁, hM₁⟩ := hsol₁.bddAbove_h4 ht
  obtain ⟨M₂, hM₂⟩ := hsol₂.bddAbove_h4 ht
  let K : ℝ := C * (max M₁ 0 + max M₂ 0)
  let w : ℝ → CircleSobolev 2 E₃ :=
    fun τ ↦ CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (x τ - y τ)
  let E : ℝ → ℝ := fun τ ↦ hmNorm L 2 (w τ) ^ 2
  let g : ℝ → ℝ := fun τ ↦ Real.exp (-K * τ) * E τ
  have hw_cont : ContinuousOn w (Set.Ici (0 : ℝ)) := by
    have heq : w = fun τ ↦
        CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (x τ) -
          CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (y τ) :=
      funext fun τ ↦ map_sub (CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4)) (x τ) (y τ)
    rw [heq]
    exact hsol₁.continuousOn_h2.sub hsol₂.continuousOn_h2
  have hE_cont : ContinuousOn E (Set.Ici (0 : ℝ)) := by
    have hcont : Continuous fun u : CircleSobolev 2 E₃ ↦ hmNorm L 2 u ^ 2 :=
      ((continuous_norm.comp (sobolevJet L 2).continuous).pow 2)
    exact hcont.comp_continuousOn hw_cont
  have hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) t) := by
    have hexp : Continuous fun τ : ℝ ↦ Real.exp (-K * τ) := by fun_prop
    exact hexp.continuousOn.mul (hE_cont.mono fun τ hτ ↦ hτ.1)
  let F : ℝ → CircleSobolev 2 E₃ := fun τ ↦
    crossPeriodic (by norm_num : (1 / 2 : ℝ) < 2)
        (CircleSobolev.derivative L (by norm_num : (2 : ℝ) + 1 ≤ 4) (x τ))
        (derivIter L 2 (by norm_num : (2 : ℝ) + 2 ≤ 4) (x τ)) -
      crossPeriodic (by norm_num : (1 / 2 : ℝ) < 2)
        (CircleSobolev.derivative L (by norm_num : (2 : ℝ) + 1 ≤ 4) (y τ))
        (derivIter L 2 (by norm_num : (2 : ℝ) + 2 ≤ 4) (y τ))
  let E' : ℝ → ℝ := fun τ ↦ 2 * ∑ j : Fin 3,
    (l2Inner L
      (derivIter (s := (0 : ℝ)) (t := (2 : ℝ)) L j.val
        (by rw [zero_add]; exact Nat.cast_le.mpr (Nat.lt_succ_iff.mp j.isLt)) (w τ))
      (derivIter (s := (0 : ℝ)) (t := (2 : ℝ)) L j.val
        (by rw [zero_add]; exact Nat.cast_le.mpr (Nat.lt_succ_iff.mp j.isLt)) (F τ))).re
  have hE_deriv : ∀ τ : ℝ, 0 < τ → HasDerivAt E (E' τ) τ := by
    intro τ hτ
    have hw_deriv : HasDerivAt w (F τ) τ := by
      have hsub : HasDerivAt (fun s ↦
          CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (x s) -
            CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (y s)) (F τ) τ :=
        (hsol₁.hasDerivAt_h2 hτ).sub (hsol₂.hasDerivAt_h2 hτ)
      exact hsub.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦
        map_sub (CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4)) (x s) (y s))
    have hterm (j : Fin 3) : HasDerivAt
        (fun s ↦ l2Norm L (derivIter (s := (0 : ℝ)) (t := (2 : ℝ)) L j.val
          (by rw [zero_add]; exact Nat.cast_le.mpr (Nat.lt_succ_iff.mp j.isLt)) (w s)) ^ 2)
        (2 * (l2Inner L
          (derivIter (s := (0 : ℝ)) (t := (2 : ℝ)) L j.val
            (by rw [zero_add]; exact Nat.cast_le.mpr (Nat.lt_succ_iff.mp j.isLt)) (w τ))
          (derivIter (s := (0 : ℝ)) (t := (2 : ℝ)) L j.val
            (by rw [zero_add]; exact Nat.cast_le.mpr (Nat.lt_succ_iff.mp j.isLt)) (F τ))).re)
        τ := by
      let Dj : CircleSobolev 2 E₃ →L[ℂ] CircleSobolev 0 E₃ :=
        derivIter (s := (0 : ℝ)) (t := (2 : ℝ)) L j.val
          (by rw [zero_add]; exact Nat.cast_le.mpr (Nat.lt_succ_iff.mp j.isLt))
      have hDj : HasDerivAt (fun s ↦ Dj (w s)) (Dj (F τ)) τ :=
        ((Dj.restrictScalars ℝ).hasFDerivAt (x := w τ)).comp_hasDerivAt τ hw_deriv
      have hin := hDj.inner ℂ hDj
      have hre := (Complex.reCLM.hasFDerivAt (x := _)).comp_hasDerivAt τ hin
      have hmul := hre.const_mul L
      have hfun : (fun s ↦ L * Complex.reCLM (inner ℂ (Dj (w s)) (Dj (w s)))) =
          fun s ↦ l2Norm L (Dj (w s)) ^ 2 := funext fun s ↦ by
        simp only [Complex.reCLM_apply, ← RCLike.re_to_complex, inner_self_eq_norm_sq,
          l2Norm_sq hL.out.le]
      dsimp only [Function.comp_def] at hmul
      rw [hfun] at hmul
      refine hmul.congr_deriv ?_
      have hconj : (inner ℂ (Dj (F τ)) (Dj (w τ))).re = (inner ℂ (Dj (w τ)) (Dj (F τ))).re := by
        rw [← inner_conj_symm, Complex.conj_re]
      simp only [Complex.reCLM_apply, Complex.add_re, hconj, l2Inner_def, Complex.re_ofReal_mul]
      ring
    have hsum := HasDerivAt.fun_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin 3))) ↦ hterm j
    have hE_eq : (fun s ↦ ∑ j : Fin 3,
        l2Norm L (derivIter (s := (0 : ℝ)) (t := (2 : ℝ)) L j.val
          (by rw [zero_add]; exact Nat.cast_le.mpr (Nat.lt_succ_iff.mp j.isLt)) (w s)) ^ 2) = E :=
      funext fun s ↦ (hmNorm_sq_eq_sum L 2 (w s)).symm
    rw [hE_eq, ← Finset.mul_sum] at hsum
    exact hsum
  have hg_deriv : ∀ τ ∈ interior (Set.Icc (0 : ℝ) t),
      HasDerivWithinAt g (Real.exp (-K * τ) * (E' τ - K * E τ))
        (interior (Set.Icc (0 : ℝ) t)) τ := by
    intro τ hτ
    rw [interior_Icc] at hτ
    have hexp : HasDerivAt (fun s ↦ Real.exp (-K * s)) (-K * Real.exp (-K * τ)) τ := by
      refine (((hasDerivAt_id τ).const_mul (-K)).exp).congr_deriv ?_
      simp [mul_comm]
    have hprod := hexp.mul (hE_deriv τ hτ.1)
    refine hprod.hasDerivWithinAt.congr_deriv ?_
    ring
  have hg_nonpos : ∀ τ ∈ interior (Set.Icc (0 : ℝ) t),
      Real.exp (-K * τ) * (E' τ - K * E τ) ≤ 0 := by
    intro τ hτ
    rw [interior_Icc] at hτ
    have hτ_Icc : τ ∈ Set.Icc (0 : ℝ) t := Set.Ioo_subset_Icc_self hτ
    have hx_bd : ‖x τ‖ ≤ max M₁ 0 := (hM₁ ⟨τ, hτ_Icc, rfl⟩).trans (le_max_left M₁ 0)
    have hy_bd : ‖y τ‖ ≤ max M₂ 0 := (hM₂ ⟨τ, hτ_Icc, rfl⟩).trans (le_max_left M₂ 0)
    have hbd := hC (hsol₁.isRealPeriodic hτ.1.le) (hsol₂.isRealPeriodic hτ.1.le)
    have hE_bd : E' τ ≤ K * E τ := by
      calc E' τ ≤ C * (‖x τ‖ + ‖y τ‖) * E τ := hbd
        _ ≤ C * (max M₁ 0 + max M₂ 0) * E τ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (add_le_add hx_bd hy_bd) hC_pos.le) (sq_nonneg _)
        _ = K * E τ := rfl
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr hE_bd)
  have hanti : AntitoneOn g (Set.Icc (0 : ℝ) t) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t) hg_cont hg_deriv hg_nonpos
  have hg_le : g t ≤ g 0 := hanti ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  have hE0 : E 0 = 0 := by
    simp [E, w, hsol₁.at_zero, hsol₂.at_zero]
  have hg0 : g 0 = 0 := by simp [g, hE0]
  rw [hg0] at hg_le
  have hEt_le : E t ≤ 0 := nonpos_of_mul_nonpos_right hg_le (Real.exp_pos _)
  have hEt_eq : E t = 0 := le_antisymm hEt_le (sq_nonneg _)
  have hw0_sq :
      l2Norm L (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) (w t)) ^ 2 ≤ E t := by
    have h0 := l2Norm_derivIter_le_hmNorm L 0 (w t)
    have heq : derivIter (s := (0 : ℝ)) (t := (2 : ℝ)) L (0 : Fin 3).val
        (by rw [zero_add]; exact Nat.cast_le.mpr (Nat.lt_succ_iff.mp (0 : Fin 3).isLt)) (w t) =
        CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) (w t) :=
      CircleSobolev.ext (funext fun n ↦ by simp)
    rwa [heq] at h0
  rw [hEt_eq, l2Norm_sq hL.out.le] at hw0_sq
  have hnorm0 : ‖CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) (w t)‖ ^ 2 ≤ 0 :=
    nonpos_of_mul_nonpos_right hw0_sq hL.out
  have hinc0 : CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 4) (x t - y t) = 0 := by
    rw [← inclusion_inclusion (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (2 : ℝ) ≤ 4) (x t - y t)]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hnorm0 (sq_nonneg _)))
  exact sub_eq_zero.mp (inclusion_injective (by norm_num : (0 : ℝ) ≤ 4) (by simpa using hinc0))

/-- **Unconditional $H^4$ uniqueness on $[0, \infty)$**: any two solutions of the periodic Da Rios
binormal curvature flow sharing the same initial datum agree on `Set.Ici (0 : ℝ)`. -/
theorem IsPeriodicBinormalSolution.eqOn_Ici {L : ℝ} [Fact (0 < L)]
    {x y : ℝ → CircleSobolev 4 E₃} {x₀ : CircleSobolev 4 E₃}
    (hsol₁ : IsPeriodicBinormalSolution L x x₀)
    (hsol₂ : IsPeriodicBinormalSolution L y x₀) :
    Set.EqOn x y (Set.Ici (0 : ℝ)) :=
  fun _ ht ↦ hsol₁.eq_of_nonneg hsol₂ ht

end Uniqueness

/-! ### 2. Circular Base Case and Real-Periodicity Sharpness -/

section BaseCasesAndSharpness

/-- **Circular vortex filament uniqueness (under standard Lean axioms)**: for every $R > 0$ at
period $L = 2\pi R$, `circularEvolution R` is the unique periodic binormal flow solution on
$[0, \infty)$ with initial datum `circularProfile R 4`. -/
theorem exists_unique_circular_periodicBinormalSolution (R : ℝ) (hR : 0 < R)
    [Fact (0 < 2 * π * R)] :
    IsPeriodicBinormalSolution (2 * π * R) (circularEvolution R) (circularProfile R 4) ∧
      ∀ x : ℝ → CircleSobolev 4 E₃,
        IsPeriodicBinormalSolution (2 * π * R) x (circularProfile R 4) →
          Set.EqOn x (circularEvolution R) (Set.Ici (0 : ℝ)) :=
  have hcirc := isPeriodicBinormalSolution_circularEvolution R hR
  ⟨hcirc, fun _ hx ↦ hx.eqOn_Ici hcirc⟩

/-- **Sharpness counterexample (under standard Lean axioms)**: for every $R \ne 0$, multiplying
`circularProfile R 4` by $\mathrm{i}$ destroys `IsRealPeriodic`. -/
theorem not_isRealPeriodic_i_smul_circularProfile (R : ℝ) (hR : R ≠ 0) :
    ¬ IsRealPeriodic ((Complex.I : ℂ) • circularProfile R 4) := by
  intro hreal
  have hcoeff := (isRealPeriodic_iff.mp hreal) 1 0
  simp only [coeff_smul, Pi.smul_apply, coeff_circularProfile, show (-1 : ℤ) ≠ 1 by norm_num,
    ↓reduceIte, PiLp.smul_apply, smul_eq_mul, conjVec3_apply, circularVecC1_apply, map_mul,
    Complex.conj_I, Complex.conj_ofReal] at hcoeff
  push_cast at hcoeff
  have hzero : Complex.I * (R : ℂ) = 0 := by
    linear_combination hcoeff
  rcases mul_eq_zero.mp hzero with hI | hRc
  · exact Complex.I_ne_zero hI
  · exact hR (Complex.ofReal_eq_zero.mp hRc)

/-- **Sharpness of real-periodicity (under standard Lean axioms)**: if $x_0$ fails
`IsRealPeriodic`, then no periodic binormal curvature flow solution with initial datum $x_0$
exists on $\mathbb{T}_L$. -/
theorem not_exists_periodicBinormalSolution_of_not_isRealPeriodic (L : ℝ) [Fact (0 < L)]
    {x₀ : CircleSobolev 4 E₃} (hx₀ : ¬ IsRealPeriodic x₀) :
    ¬ ∃ x : ℝ → CircleSobolev 4 E₃, IsPeriodicBinormalSolution L x x₀ :=
  fun ⟨_, hsol⟩ ↦ hx₀ hsol.isRealPeriodic_init

end BaseCasesAndSharpness

/-! ### 3. Tani–Nishiyama Global Existence and Well-Posedness API -/

section TaniNishiyamaWellPosedness

/-- **Tani–Nishiyama global existence theorem for periodic Da Rios binormal flow**
(Tani–Nishiyama 1997, *Publ. Res. Inst. Math. Sci.* **33**, no. 4, Theorem 1;
Nishiyama–Tani 1994, *Comm. Math. Phys.* **162**, 433–445): for every period $L > 0$ and every
real-periodic arclength-parametrized initial curve $x_0 \in H^4(\mathbb{T}_L, \mathbb{R}^3)$,
there exists a global periodic binormal curvature flow solution $x$ starting at $x(0) = x_0$.
Proved unconditionally under standard Lean axioms via the periodic Hasimoto transform and 1D
periodic focusing cubic NLS. -/
theorem taniNishiyama_exists_periodicBinormalSolution
    (L : ℝ) [Fact (0 < L)] {x₀ : CircleSobolev 4 E₃}
    (hreal : IsRealPeriodic x₀)
    (harc : IsArclengthPeriodicCurve L (by norm_num : (3 / 2 : ℝ) < 4) x₀) :
    ∃ x : ℝ → CircleSobolev 4 E₃, IsPeriodicBinormalSolution L x x₀ :=
  exists_periodicBinormalSolution L hreal harc

/-- **Global well-posedness (existence and $[0, \infty)$-uniqueness)** of the periodic Da Rios
binormal curvature flow in $H^4(\mathbb{T}_L, \mathbb{R}^3)$ for real-periodic
arclength-parametrized initial data. -/
theorem exists_unique_periodicBinormalSolution (L : ℝ) [Fact (0 < L)]
    {x₀ : CircleSobolev 4 E₃} (hreal : IsRealPeriodic x₀)
    (harc : IsArclengthPeriodicCurve L (by norm_num : (3 / 2 : ℝ) < 4) x₀) :
    ∃ x : ℝ → CircleSobolev 4 E₃, IsPeriodicBinormalSolution L x x₀ ∧
      ∀ y : ℝ → CircleSobolev 4 E₃, IsPeriodicBinormalSolution L y x₀ →
        Set.EqOn y x (Set.Ici (0 : ℝ)) := by
  obtain ⟨x, hx⟩ := taniNishiyama_exists_periodicBinormalSolution L hreal harc
  exact ⟨x, hx, fun _ hy ↦ hy.eqOn_Ici hx⟩

/-- Chosen global periodic Da Rios binormal curvature flow solution associated to real-periodic
arclength-parametrized initial datum $x_0 \in H^4(\mathbb{T}_L, \mathbb{R}^3)$. -/
noncomputable def taniNishiyamaSolution (L : ℝ) [Fact (0 < L)]
    {x₀ : CircleSobolev 4 E₃} (hreal : IsRealPeriodic x₀)
    (harc : IsArclengthPeriodicCurve L (by norm_num : (3 / 2 : ℝ) < 4) x₀) :
    ℝ → CircleSobolev 4 E₃ :=
  (taniNishiyama_exists_periodicBinormalSolution L hreal harc).choose

/-- `taniNishiyamaSolution L hreal harc` satisfies `IsPeriodicBinormalSolution L · x₀`. -/
theorem isPeriodicBinormalSolution_taniNishiyamaSolution (L : ℝ) [Fact (0 < L)]
    {x₀ : CircleSobolev 4 E₃} (hreal : IsRealPeriodic x₀)
    (harc : IsArclengthPeriodicCurve L (by norm_num : (3 / 2 : ℝ) < 4) x₀) :
    IsPeriodicBinormalSolution L (taniNishiyamaSolution L hreal harc) x₀ :=
  (taniNishiyama_exists_periodicBinormalSolution L hreal harc).choose_spec

/-- Any periodic binormal curvature flow solution with initial datum $x_0$ agrees with
`taniNishiyamaSolution L hreal harc` for all $t \ge 0$. -/
theorem eq_taniNishiyamaSolution (L : ℝ) [Fact (0 < L)]
    {x₀ : CircleSobolev 4 E₃} (hreal : IsRealPeriodic x₀)
    (harc : IsArclengthPeriodicCurve L (by norm_num : (3 / 2 : ℝ) < 4) x₀)
    {x : ℝ → CircleSobolev 4 E₃} (hsol : IsPeriodicBinormalSolution L x x₀)
    {t : ℝ} (ht : 0 ≤ t) :
    x t = taniNishiyamaSolution L hreal harc t :=
  hsol.eq_of_nonneg (isPeriodicBinormalSolution_taniNishiyamaSolution L hreal harc) ht

end TaniNishiyamaWellPosedness

end VortexFilament

end
