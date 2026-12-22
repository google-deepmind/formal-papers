module

public import TauCeti.Analysis.Sobolev.LipschitzDomain.Ball.Basic
public import TauCeti.Analysis.Sobolev.LipschitzDomain.SobolevEmbedding

import Mathlib.Algebra.Order.Chebyshev
import TauCeti.Analysis.Sobolev.W1p.ChangeOfVariables
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Bochner.Affine

/-!
# Three-Dimensional Ball and Whole-Space Sobolev--Hölder Inequalities

Scale-covariant $H^1 \hookrightarrow L^6$ Sobolev embeddings, Gagliardo--Nirenberg--Hölder
multiplicative interpolation bounds at exponents $10/3$, $18/7$, and $4$, whole-space
$L^3 \cap H^1 \hookrightarrow L^4$ bounds, and finite-measure ball $L^p \hookrightarrow L^1$
Hölder inequalities for vector fields on $\mathbb{R}^3$ (`EuclideanSpace ℝ (Fin 3)`).

On the open unit ball of $\mathbb{R} \times \mathbb{R}^2$
(`WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))`), `TauCeti.isLipschitzDomainWith_ball` and
`TauCeti.W1p.exists_eLpNorm_value_le_of_isLipschitzDomainWith` provide the critical
$W^{1,2} \hookrightarrow L^6$ inequality up to the boundary. Pulling back along a linear isometry
equivalence with `EuclideanSpace ℝ (Fin 3)`, rescaling and translating to any ball $B(x_0, a)$
($a > 0$) via `TauCeti.W1p.compL`, and summing over the three coordinates yields a positive
universal constant `ballH1L6Const` controlling $\|w\|_{L^6(B(x_0, a))}^2$ by
$\int_{B(x_0, a)} \|G\|_{\mathrm{HS}}^2 + a^{-2} \int_{B(x_0, a)} \|w\|^2$ together with all mixed
$L^2$--$L^6$ and $L^3$--$L^6$ interpolations needed in local regularity theory.

## Main declarations

* `IncompressibleNavierStokes.ballH1L6Const`, `IncompressibleNavierStokes.ballH1L6Const_def`,
  `IncompressibleNavierStokes.ballH1L6Const_pos`: positive universal constant for the
  scale-covariant three-dimensional ball $H^1 \hookrightarrow L^6$ embedding and its interpolations.
* `IncompressibleNavierStokes.integrableOn_ball_pow_six_of_w1p_coords`,
  `IncompressibleNavierStokes.setIntegral_ball_pow_six_rpow_one_third_le_of_w1p_coords`:
  $L^6(B(x_0, a))$ integrability and scale-covariant $H^1(B(x_0, a)) \hookrightarrow L^6(B(x_0, a))$
  inequality for coordinatewise $W^{1,2}$ vector fields on $\mathbb{R}^3$.
* `IncompressibleNavierStokes.integrableOn_ball_norm_rpow_of_w1p_coords`,
  `IncompressibleNavierStokes.setIntegral_ball_norm_rpow_ten_div_three_le_of_w1p_coords`,
  `IncompressibleNavierStokes.setIntegral_ball_norm_rpow_eighteen_div_seven_le_of_w1p_coords`,
  `IncompressibleNavierStokes.setIntegral_ball_norm_pow_four_le_of_w1p_coords`:
  $L^q(B(x_0, a))$ integrability for $q \in [2, 6]$ and multiplicative interpolation bounds at
  exponents $10/3$, $18/7$, and $4$.
* `IncompressibleNavierStokes.wholeSpaceH1L6Const`,
  `IncompressibleNavierStokes.wholeSpaceH1L6Const_def`,
  `IncompressibleNavierStokes.wholeSpaceH1L6Const_pos`,
  `IncompressibleNavierStokes.integrable_and_integral_norm_pow_four_le_of_w1p_top_coords`:
  whole-space $H^1(\mathbb{R}^3) \hookrightarrow L^6(\mathbb{R}^3)$ constant and
  $L^3(\mathbb{R}^3) \cap H^1(\mathbb{R}^3) \hookrightarrow L^4(\mathbb{R}^3)$ estimate.
* `IncompressibleNavierStokes.setIntegral_ball_norm_le_rpow`: Hölder $L^p \hookrightarrow L^1$
  bound on open balls in $\mathbb{R}^3$ for $1 \le p$.
-/

public section

noncomputable section

namespace IncompressibleNavierStokes

open Bornology MeasureTheory Metric Module Set TopologicalSpace
open scoped ENNReal NNReal Pointwise

/-! ### Unit-Ball Sobolev Embedding, Rescaling, and Hölder Helpers -/

private lemma finrank_splitR3 :
    finrank ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))) = 3 := by
  rw [(WithLp.linearEquiv 2 ℝ (ℝ × EuclideanSpace ℝ (Fin 2))).finrank_eq,
    Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin]

private lemma inv_six_add_inv_three : (6 : ℝ≥0∞)⁻¹ + (3 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
  simpa [ENNReal.coe_inv] using
    congrArg ((↑) : ℝ≥0 → ℝ≥0∞) (by norm_num : (6 : ℝ≥0)⁻¹ + 3⁻¹ = 2⁻¹)

private lemma inv_six_add_inv_finrank_splitR3 :
    (6 : ℝ≥0∞)⁻¹ + (finrank ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))) : ℝ≥0∞)⁻¹ =
      (2 : ℝ≥0∞)⁻¹ := by
  simpa [finrank_splitR3] using inv_six_add_inv_three

private lemma inv_six_add_inv_finrank_vec3 :
    (6 : ℝ≥0∞)⁻¹ + (finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
  simpa [finrank_euclideanSpace_fin] using inv_six_add_inv_three

private def unitBallScalarConst : ℝ≥0 :=
  (TauCeti.W1p.exists_eLpNorm_value_le_of_isLipschitzDomainWith
    (Ω := ⟨ball (0 : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))) 1, isOpen_ball⟩)
    (p := 2) (pstar := 6) (q := 6) ENNReal.ofNat_ne_top inv_six_add_inv_finrank_splitR3
    (TauCeti.isLipschitzDomainWith_ball (0 : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)))
      zero_lt_one zero_lt_one) isBounded_ball le_rfl).choose

private lemma unitBallScalarConst_spec
    (u : TauCeti.W1p volume
      ⟨ball (0 : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))) 1, isOpen_ball⟩ 2) :
    eLpNorm (TauCeti.W1p.value u) 6
      (volume.restrict (ball (0 : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))) 1)) ≤
        unitBallScalarConst * ‖u‖ₑ :=
  (TauCeti.W1p.exists_eLpNorm_value_le_of_isLipschitzDomainWith
    (Ω := ⟨ball (0 : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))) 1, isOpen_ball⟩)
    (p := 2) (pstar := 6) (q := 6) ENNReal.ofNat_ne_top inv_six_add_inv_finrank_splitR3
    (TauCeti.isLipschitzDomainWith_ball (0 : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)))
      zero_lt_one zero_lt_one) isBounded_ball le_rfl).choose_spec u

/-- Universal positive constant for the scale-covariant three-dimensional ball Sobolev embedding
$H^1(B(x_0, a)) \hookrightarrow L^6(B(x_0, a))$ and its Hölder interpolations on
`EuclideanSpace ℝ (Fin 3)`. -/
def ballH1L6Const : ℝ :=
  8 * (3 * (unitBallScalarConst : ℝ) ^ 2 + 1)

/-- Defining formula for `ballH1L6Const`. -/
lemma ballH1L6Const_def :
    ballH1L6Const =
      8 * (3 * ((TauCeti.W1p.exists_eLpNorm_value_le_of_isLipschitzDomainWith
        (Ω := ⟨ball (0 : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))) 1, isOpen_ball⟩)
        (p := 2) (pstar := 6) (q := 6) ENNReal.ofNat_ne_top
        (by
          rw [(WithLp.linearEquiv 2 ℝ (ℝ × EuclideanSpace ℝ (Fin 2))).finrank_eq,
            Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin,
            show (1 + 2 : ℕ) = 3 by rfl, Nat.cast_ofNat,
            show (6 : ℝ≥0∞) = (2 : ℝ≥0∞) * 3 by norm_num,
            ENNReal.mul_inv (by left; norm_num) (by left; norm_num),
            show (2 : ℝ≥0∞)⁻¹ * (3 : ℝ≥0∞)⁻¹ + (3 : ℝ≥0∞)⁻¹ =
              ((2 : ℝ≥0∞)⁻¹ + 1) * (3 : ℝ≥0∞)⁻¹ by ring,
            ← ENNReal.inv_two_add_inv_two,
            show ((2 : ℝ≥0∞)⁻¹ + ((2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹)) * (3 : ℝ≥0∞)⁻¹ =
              (2 : ℝ≥0∞)⁻¹ * ((3 : ℝ≥0∞)⁻¹ * 3) by ring,
            ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one])
        (TauCeti.isLipschitzDomainWith_ball (0 : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)))
          zero_lt_one zero_lt_one) isBounded_ball le_rfl).choose : ℝ) ^ 2 + 1) := (rfl)

/-- Positivity of the universal ball Sobolev constant `ballH1L6Const`. -/
theorem ballH1L6Const_pos : 0 < ballH1L6Const := by rw [ballH1L6Const_def]; positivity

private lemma unitBall_scalar_h1_l6
    (v : TauCeti.W1p volume ⟨ball (0 : EuclideanSpace ℝ (Fin 3)) 1, isOpen_ball⟩ 2) :
    MemLp (TauCeti.W1p.value v) 6 (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 3)) 1)) ∧
      (∫ z in ball (0 : EuclideanSpace ℝ (Fin 3)) 1,
          |TauCeti.W1p.value v z| ^ 6) ^ (1 / 3 : ℝ) ≤
        (unitBallScalarConst : ℝ) ^ 2 *
          ((∫ z in ball (0 : EuclideanSpace ℝ (Fin 3)) 1, ‖TauCeti.W1p.gradient v z‖ ^ 2) +
            ∫ z in ball (0 : EuclideanSpace ℝ (Fin 3)) 1, (TauCeti.W1p.value v z) ^ 2) := by
  let e : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (stdOrthonormalBasis ℝ _).repr.trans
      (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr finrank_splitR3))
  have hpre_ball : e ⁻¹' ball (0 : EuclideanSpace ℝ (Fin 3)) 1 =
      ball (0 : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))) 1 := by
    simp [e.preimage_ball]
  have hpre : ((⟨ball (0 : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))) 1, isOpen_ball⟩ :
      Opens _) : Set _) = e.toAffineIsometryEquiv ⁻¹'
        ((⟨ball (0 : EuclideanSpace ℝ (Fin 3)) 1, isOpen_ball⟩ : Opens _) : Set _) :=
    hpre_ball.symm
  have hmp : MeasurePreserving e
      (volume.restrict (ball (0 : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))) 1))
      (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 3)) 1)) :=
    hpre_ball ▸ e.measurePreserving.restrict_preimage measurableSet_ball
  set u := TauCeti.W1p.compAffineIsometryEquivL e.toAffineIsometryEquiv hpre v
  have heLp_eq : eLpNorm (TauCeti.W1p.value u) 6
      (volume.restrict (ball (0 : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))) 1)) =
      eLpNorm (TauCeti.W1p.value v) 6 (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 3)) 1)) :=
    (eLpNorm_congr_ae (TauCeti.W1p.value_compAffineIsometryEquivL_ae _ hpre v)).trans <|
      eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable (TauCeti.W1p.value v)) hmp
  have hle_v : eLpNorm (TauCeti.W1p.value v) 6
      (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 3)) 1)) ≤ unitBallScalarConst * ‖v‖ₑ :=
    (heLp_eq ▸ unitBallScalarConst_spec u).trans (mul_le_mul_right ((ofReal_norm u).symm.trans_le
      ((ENNReal.ofReal_le_ofReal (TauCeti.W1p.norm_compAffineIsometryEquivL_le _ _ v)).trans_eq
        (ofReal_norm v))) _)
  refine ⟨(memLp_iff_eLpNorm_of_ne_zero (by norm_num)).2 (hle_v.trans_lt (by finiteness)), ?_⟩
  have hreal : (eLpNorm (TauCeti.W1p.value v) 6
      (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 3)) 1))).toReal ≤
        unitBallScalarConst * ‖v‖ := by
    simpa only [ENNReal.toReal_mul, ENNReal.coe_toReal, toReal_eNorm] using
      ENNReal.toReal_mono (by finiteness) hle_v
  have hsq := pow_le_pow_left₀ ENNReal.toReal_nonneg hreal 2
  have hv_asm : AEStronglyMeasurable (TauCeti.W1p.value v)
      (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 3)) 1)) :=
    Lp.aestronglyMeasurable (TauCeti.W1p.value v)
  have hint_eq : (∫ z in ball (0 : EuclideanSpace ℝ (Fin 3)) 1,
      |TauCeti.W1p.value v z| ^ 6) ^ (1 / 3 : ℝ) =
      (eLpNorm (TauCeti.W1p.value v) 6
        (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 3)) 1))).toReal ^ 2 := by
    rw [toReal_eLpNorm, lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hv_asm]
    simp only [Real.norm_eq_abs, ENNReal.toReal_ofNat, Real.rpow_ofNat]
    rw [← Real.rpow_natCast _ 2,
      ← Real.rpow_mul (integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) 6)]
    norm_num
  have hv_norm_sq : ‖v‖ ^ 2 =
      (∫ z in ball (0 : EuclideanSpace ℝ (Fin 3)) 1, ‖TauCeti.W1p.gradient v z‖ ^ 2) +
        ∫ z in ball (0 : EuclideanSpace ℝ (Fin 3)) 1, (TauCeti.W1p.value v z) ^ 2 := by
    rw [TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq v,
      ← TauCeti.W1p.integral_value_sq_eq_norm_value_sq v,
      ← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq v, add_comm]; rfl
  rw [hint_eq]; nlinarith [hsq, hv_norm_sq]

private lemma scalar_ball_h1_l6 {x₀ : EuclideanSpace ℝ (Fin 3)} {a : ℝ} (ha : 0 < a)
    (u : TauCeti.W1p volume ⟨ball x₀ a, isOpen_ball⟩ 2) :
    MemLp (TauCeti.W1p.value u) 6 (volume.restrict (ball x₀ a)) ∧
      (∫ x in ball x₀ a, |TauCeti.W1p.value u x| ^ 6) ^ (1 / 3 : ℝ) ≤
        (unitBallScalarConst : ℝ) ^ 2 *
          ((∫ x in ball x₀ a, ‖TauCeti.W1p.gradient u x‖ ^ 2) +
            a⁻¹ ^ 2 * ∫ x in ball x₀ a, (TauCeti.W1p.value u x) ^ 2) := by
  let A : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    ContinuousLinearEquiv.smulLeft (Units.mk0 a ha.ne')
  let Φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun z ↦ x₀ + A z
  have hA_clm : (A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) =
      a • ContinuousLinearMap.id ℝ _ := by
    ext z i; simp [A, Units.smul_def]
  have hA_det : LinearMap.det (A : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) =
      a ^ 3 := by
    have hlin : (A : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) =
        a • LinearMap.id := by
      ext z i; simp [A, Units.smul_def]
    rw [hlin, LinearMap.det_smul, LinearMap.det_id, finrank_euclideanSpace_fin, mul_one]
  have himg : Φ '' ball (0 : EuclideanSpace ℝ (Fin 3)) 1 = ball x₀ a := by
    have hcomp : Φ '' ball (0 : EuclideanSpace ℝ (Fin 3)) 1 =
        x₀ +ᵥ a • ball (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
      rw [← Set.image_smul, ← Set.image_vadd, Set.image_image]
      rfl
    exact hcomp.trans (affinity_unitBall ha x₀)
  have hfderiv : ∀ z, fderiv ℝ Φ z = a • ContinuousLinearMap.id ℝ _ := fun z ↦ by
    rw [← hA_clm]; exact (A.hasFDerivAt.const_add x₀).fderiv
  have hint_ball : ∀ g : EuclideanSpace ℝ (Fin 3) → ℝ,
      ∫ x in ball x₀ a, g x = a ^ 3 * ∫ z in ball (0 : EuclideanSpace ℝ (Fin 3)) 1, g (Φ z) :=
    fun g ↦ by
      rw [← himg]
      have haff := (A : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] _).integral_image_affine x₀ g (ball 0 1)
        volume
      rw [hA_det, abs_of_pos (pow_pos ha 3)] at haff
      simp only [smul_eq_mul, integral_const_mul] at haff
      exact haff
  let U₁ : Opens (EuclideanSpace ℝ (Fin 3)) := ⟨ball 0 1, isOpen_ball⟩
  have hdiff : DifferentiableOn ℝ Φ (U₁ : Set (EuclideanSpace ℝ (Fin 3))) :=
    (A.differentiable.const_add x₀).differentiableOn
  have hinj : InjOn Φ (U₁ : Set (EuclideanSpace ℝ (Fin 3))) :=
    ((add_right_injective x₀).comp A.injective).injOn
  have hmaps : MapsTo Φ (U₁ : Set (EuclideanSpace ℝ (Fin 3)))
      ((⟨ball x₀ a, isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin 3))) :
        Set (EuclideanSpace ℝ (Fin 3))) := fun z hz ↦ by
    change Φ z ∈ ball x₀ a; rw [← himg]; exact mem_image_of_mem Φ hz
  have hL : ∀ z ∈ (U₁ : Set (EuclideanSpace ℝ (Fin 3))), ‖fderiv ℝ Φ z‖ ≤ a := fun z _ ↦ by
    rw [hfderiv z, norm_smul, Real.norm_of_nonneg ha.le]
    exact mul_le_of_le_one_right ha.le ContinuousLinearMap.norm_id_le
  have hdet : ∀ z ∈ (U₁ : Set (EuclideanSpace ℝ (Fin 3))), a ^ 3 ≤ |(fderiv ℝ Φ z).det| :=
    fun z _ ↦ by
      rw [hfderiv z, ← hA_clm]
      change a ^ 3 ≤ |LinearMap.det (A : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] _)|
      rw [hA_det, abs_of_pos (pow_pos ha 3)]
  set v := TauCeti.W1p.compL Φ (by norm_num) hdiff hinj hmaps hL (pow_pos ha 3) hdet u
  obtain ⟨hv_mem6, hv_est⟩ := unitBall_scalar_h1_l6 v
  have hval_ae : TauCeti.W1p.value v =ᵐ[volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 3)) 1)]
      fun z ↦ TauCeti.W1p.value u (Φ z) :=
    TauCeti.W1p.value_compL_ae _ _ _ _ _ _ _ _ u
  have hgrad_ae : TauCeti.W1p.gradient v =ᵐ[volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 3)) 1)]
      fun z ↦ a • TauCeti.W1p.gradient u (Φ z) := by
    filter_upwards [TauCeti.W1p.gradient_compL_ae Φ (by norm_num) hdiff hinj hmaps hL
      (pow_pos ha 3) hdet u] with z hz
    rw [hz, hfderiv z, map_smul, ContinuousLinearMap.adjoint_id, smul_apply,
      ContinuousLinearMap.id_apply]
  have hu_int6 : IntegrableOn (fun x ↦ |TauCeti.W1p.value u x| ^ 6) (ball x₀ a) volume := by
    have hiff := A.integrableOn_image_affine_iff x₀
      (fun x ↦ |TauCeti.W1p.value u x| ^ 6) (ball 0 1) volume
    rw [show (fun x ↦ x₀ + A x) '' ball 0 1 = ball x₀ a from himg] at hiff
    refine hiff.2 ((hv_mem6.integrable_norm_pow (by norm_num : (6 : ℕ) ≠ 0)).congr ?_)
    filter_upwards [hval_ae] with z hz
    simp only [Real.norm_eq_abs, hz, Φ]
  have hu_asm : AEStronglyMeasurable (TauCeti.W1p.value u) (volume.restrict (ball x₀ a)) :=
    Lp.aestronglyMeasurable (TauCeti.W1p.value u)
  have hu_mem6 : MemLp (TauCeti.W1p.value u) 6 (volume.restrict (ball x₀ a)) :=
    (integrable_norm_rpow_iff hu_asm (by norm_num) (by norm_num)).1
      (by simpa only [Real.norm_eq_abs, ENNReal.toReal_ofNat, Real.rpow_ofNat] using
        hu_int6.integrable)
  refine ⟨hu_mem6, ?_⟩
  have hint6 : ∫ x in ball x₀ a, |TauCeti.W1p.value u x| ^ 6 =
      a ^ 3 * ∫ z in ball (0 : EuclideanSpace ℝ (Fin 3)) 1, |TauCeti.W1p.value v z| ^ 6 := by
    rw [hint_ball]; congr 1
    exact (integral_congr_ae (hval_ae.mono fun _ hz ↦ by rw [hz])).symm
  have hint2 : ∫ z in ball (0 : EuclideanSpace ℝ (Fin 3)) 1, (TauCeti.W1p.value v z) ^ 2 =
      a⁻¹ ^ 3 * ∫ x in ball x₀ a, (TauCeti.W1p.value u x) ^ 2 := by
    rw [hint_ball, integral_congr_ae (hval_ae.mono fun _ hz ↦ by rw [hz]),
      ← mul_assoc, ← mul_pow, inv_mul_cancel₀ ha.ne', one_pow, one_mul]
  have hint_grad : ∫ z in ball (0 : EuclideanSpace ℝ (Fin 3)) 1, ‖TauCeti.W1p.gradient v z‖ ^ 2 =
      a⁻¹ * ∫ x in ball x₀ a, ‖TauCeti.W1p.gradient u x‖ ^ 2 := by
    rw [hint_ball]
    have hcongr : ∫ z in ball (0 : EuclideanSpace ℝ (Fin 3)) 1, ‖TauCeti.W1p.gradient v z‖ ^ 2 =
        a ^ 2 * ∫ z in ball (0 : EuclideanSpace ℝ (Fin 3)) 1,
          ‖TauCeti.W1p.gradient u (Φ z)‖ ^ 2 := by
      rw [← integral_const_mul]
      exact integral_congr_ae (hgrad_ae.mono fun z hz ↦ by
        change ‖TauCeti.W1p.gradient v z‖ ^ 2 = a ^ 2 * ‖TauCeti.W1p.gradient u (Φ z)‖ ^ 2
        rw [hz, norm_smul, Real.norm_of_nonneg ha.le, mul_pow])
    rw [hcongr]; field_simp [ha.ne']
  have hrpow6 : (∫ x in ball x₀ a, |TauCeti.W1p.value u x| ^ 6) ^ (1 / 3 : ℝ) =
      a * (∫ z in ball (0 : EuclideanSpace ℝ (Fin 3)) 1,
        |TauCeti.W1p.value v z| ^ 6) ^ (1 / 3 : ℝ) := by
    rw [hint6, Real.mul_rpow (pow_nonneg ha.le 3) (integral_nonneg fun _ ↦ by positivity),
      ← Real.rpow_natCast a 3, ← Real.rpow_mul ha.le]; norm_num
  rw [hrpow6]
  refine (mul_le_mul_of_nonneg_left hv_est ha.le).trans_eq ?_
  rw [hint_grad, hint2]
  linear_combination (unitBallScalarConst : ℝ) ^ 2 *
    ((∫ x in ball x₀ a, ‖TauCeti.W1p.gradient u x‖ ^ 2) +
      a⁻¹ ^ 2 * ∫ x in ball x₀ a, (TauCeti.W1p.value u x) ^ 2) * mul_inv_cancel₀ ha.ne'

private lemma integral_pow_six_rpow_one_third_le_sum_coords {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {w : α → EuclideanSpace ℝ (Fin 3)}
    (hw6 : Integrable (fun x ↦ ‖w x‖ ^ 6) μ)
    (hi6 : ∀ i : Fin 3, Integrable (fun x ↦ |w x i| ^ 6) μ) :
    (∫ x, ‖w x‖ ^ 6 ∂μ) ^ (1 / 3 : ℝ) ≤
      3 * ∑ i : Fin 3, (∫ x, |w x i| ^ 6 ∂μ) ^ (1 / 3 : ℝ) := by
  have hpt : ∀ x, ‖w x‖ ^ 6 ≤ 9 * ∑ i : Fin 3, |w x i| ^ 6 := fun x ↦ by
    have hcheb := pow_sum_le_card_mul_sum_pow (s := Finset.univ)
      (f := fun i : Fin 3 ↦ |w x i| ^ 2) (fun _ _ ↦ sq_nonneg _) 2
    have hsq : ‖w x‖ ^ 2 = ∑ i : Fin 3, |w x i| ^ 2 := by
      simp only [EuclideanSpace.real_norm_sq_eq, sq_abs]
    rw [show ‖w x‖ ^ 6 = (‖w x‖ ^ 2) ^ 3 by ring, hsq]
    simpa only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat, ← pow_mul,
      show (3 : ℝ) ^ 2 = 9 by norm_num] using hcheb
  have hint_le : ∫ x, ‖w x‖ ^ 6 ∂μ ≤ 9 * ∑ i : Fin 3, ∫ x, |w x i| ^ 6 ∂μ :=
    (integral_mono hw6
      ((integrable_finsetSum Finset.univ fun i _ ↦ hi6 i).const_mul 9) hpt).trans_eq
      ((integral_const_mul 9 _).trans
        (congrArg (9 * ·) (integral_finsetSum Finset.univ fun i _ ↦ hi6 i)))
  have hi_nn : ∀ i : Fin 3, 0 ≤ ∫ x, |w x i| ^ 6 ∂μ :=
    fun _ ↦ integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) 6
  have h9 : (9 : ℝ) ^ (1 / 3 : ℝ) ≤ 3 :=
    (Real.rpow_le_rpow (by positivity) (show (9 : ℝ) ≤ 3 ^ 3 by norm_num) (by positivity)).trans_eq
      (by rw [← Real.rpow_natCast (3 : ℝ) 3, ← Real.rpow_mul (by positivity)]; norm_num)
  have hsum_rpow : (∑ i : Fin 3, ∫ x, |w x i| ^ 6 ∂μ) ^ (1 / 3 : ℝ) ≤
      ∑ i : Fin 3, (∫ x, |w x i| ^ 6 ∂μ) ^ (1 / 3 : ℝ) := by
    simp only [Fin.sum_univ_three]
    exact (Real.rpow_add_le_add_rpow (p := 1 / 3) (add_nonneg (hi_nn 0) (hi_nn 1)) (hi_nn 2)
      (by norm_num) (by norm_num)).trans (add_le_add
        (Real.rpow_add_le_add_rpow (p := 1 / 3) (hi_nn 0) (hi_nn 1) (by norm_num) (by norm_num))
        le_rfl)
  exact ((Real.rpow_le_rpow (integral_nonneg fun _ ↦ by positivity) hint_le
    (by positivity)).trans_eq
      (Real.mul_rpow (by positivity) (Finset.sum_nonneg fun i _ ↦ hi_nn i))).trans
    (mul_le_mul h9 hsum_rpow (by positivity) (by positivity))

private lemma integral_norm_rpow_le_of_holder {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {w : α → EuclideanSpace ℝ (Fin 3)} (s α₁ α₂ : ℝ) {p q r₁ r₂ : ℝ}
    (hpq : p.HolderConjugate q) (hs : α₁ + α₂ ≠ 0) (hs_eq : α₁ + α₂ = s)
    (hr₁ : α₁ * p = r₁) (hr₂ : α₂ * q = r₂)
    (hw₁ : Integrable (fun x ↦ ‖w x‖ ^ r₁) μ) (hw₂ : Integrable (fun x ↦ ‖w x‖ ^ r₂) μ) :
    Integrable (fun x ↦ ‖w x‖ ^ s) μ ∧
      ∫ x, ‖w x‖ ^ s ∂μ ≤
        (∫ x, ‖w x‖ ^ r₁ ∂μ) ^ (1 / p) * (∫ x, ‖w x‖ ^ r₂ ∂μ) ^ (1 / q) := by
  have hfp_fn : (fun x ↦ (‖w x‖ ^ α₁) ^ p) = fun x ↦ ‖w x‖ ^ r₁ :=
    funext fun x ↦ by rw [← Real.rpow_mul (norm_nonneg (w x)), hr₁]
  have hgq_fn : (fun x ↦ (‖w x‖ ^ α₂) ^ q) = fun x ↦ ‖w x‖ ^ r₂ :=
    funext fun x ↦ by rw [← Real.rpow_mul (norm_nonneg (w x)), hr₂]
  have hmul_fn : (fun x ↦ ‖w x‖ ^ α₁ * ‖w x‖ ^ α₂) = fun x ↦ ‖w x‖ ^ s :=
    funext fun x ↦ by rw [← Real.rpow_add' (norm_nonneg (w x)) hs, hs_eq]
  have hf_asm : AEStronglyMeasurable (fun x ↦ ‖w x‖ ^ α₁) μ := by
    have hm := (hw₁.aestronglyMeasurable.aemeasurable.pow_const (1 / p)).aestronglyMeasurable
    rwa [show (fun x ↦ (‖w x‖ ^ r₁) ^ (1 / p)) = fun x ↦ ‖w x‖ ^ α₁ from funext fun x ↦ by
      rw [← Real.rpow_mul (norm_nonneg (w x)), ← hr₁, mul_assoc,
        mul_one_div_cancel hpq.pos.ne', mul_one]] at hm
  have hg_asm : AEStronglyMeasurable (fun x ↦ ‖w x‖ ^ α₂) μ := by
    have hm := (hw₂.aestronglyMeasurable.aemeasurable.pow_const (1 / q)).aestronglyMeasurable
    rwa [show (fun x ↦ (‖w x‖ ^ r₂) ^ (1 / q)) = fun x ↦ ‖w x‖ ^ α₂ from funext fun x ↦ by
      rw [← Real.rpow_mul (norm_nonneg (w x)), ← hr₂, mul_assoc,
        mul_one_div_cancel hpq.symm.pos.ne', mul_one]] at hm
  have hf_mem : MemLp (fun x ↦ ‖w x‖ ^ α₁) (ENNReal.ofReal p) μ :=
    (integrable_norm_rpow_iff hf_asm (ENNReal.ofReal_pos.2 hpq.pos).ne' ENNReal.ofReal_ne_top).1
      (by
        simpa only [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
          ENNReal.toReal_ofReal hpq.nonneg, ← Real.rpow_mul (norm_nonneg _), hr₁] using hw₁)
  have hg_mem : MemLp (fun x ↦ ‖w x‖ ^ α₂) (ENNReal.ofReal q) μ :=
    (integrable_norm_rpow_iff hg_asm (ENNReal.ofReal_pos.2 hpq.symm.pos).ne'
      ENNReal.ofReal_ne_top).1
      (by
        simpa only [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
          ENNReal.toReal_ofReal hpq.symm.nonneg, ← Real.rpow_mul (norm_nonneg _), hr₂] using hw₂)
  have : ENNReal.HolderConjugate (ENNReal.ofReal p) (ENNReal.ofReal q) := hpq.ennrealOfReal
  refine ⟨hmul_fn ▸ hf_mem.integrable_mul hg_mem, ?_⟩
  rw [← hmul_fn, ← hfp_fn, ← hgq_fn]
  exact integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
    (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hf_mem hg_mem

private lemma integral_norm_pow_four_le_of_three_and_six {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {w : α → EuclideanSpace ℝ (Fin 3)}
    (hw3 : Integrable (fun x ↦ ‖w x‖ ^ 3) μ) (hw6 : Integrable (fun x ↦ ‖w x‖ ^ 6) μ) :
    Integrable (fun x ↦ ‖w x‖ ^ 4) μ ∧
      ∫ x, ‖w x‖ ^ 4 ∂μ ≤
        ((∫ x, ‖w x‖ ^ 3 ∂μ) ^ (2 / 3 : ℝ)) * (∫ x, ‖w x‖ ^ 6 ∂μ) ^ (1 / 3 : ℝ) := by
  have hpq : Real.HolderConjugate (3 / 2 : ℝ) 3 :=
    Real.holderConjugate_iff.2 ⟨by norm_num, by norm_num⟩
  have h3_eq : (fun x ↦ ‖w x‖ ^ (3 : ℝ)) = fun x ↦ ‖w x‖ ^ 3 := funext fun _ ↦ Real.rpow_ofNat _ 3
  have h6_eq : (fun x ↦ ‖w x‖ ^ (6 : ℝ)) = fun x ↦ ‖w x‖ ^ 6 := funext fun _ ↦ Real.rpow_ofNat _ 6
  have h4_eq : (fun x ↦ ‖w x‖ ^ (4 : ℝ)) = fun x ↦ ‖w x‖ ^ 4 := funext fun _ ↦ Real.rpow_ofNat _ 4
  obtain ⟨hint, hle⟩ := integral_norm_rpow_le_of_holder 4 2 2 hpq
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (h3_eq.symm ▸ hw3) (h6_eq.symm ▸ hw6)
  refine ⟨h4_eq ▸ hint, ?_⟩
  rw [← h4_eq]; refine hle.trans_eq ?_; rw [h3_eq, h6_eq]; norm_num

/-! ### Three-Dimensional Ball Sobolev and Interpolation Estimates -/

/-- **Three-dimensional ball $H^1 \hookrightarrow L^6$ integrability.** If a vector field
$w : \mathbb{R}^3 \to \mathbb{R}^3$ has coordinate representatives in $W^{1,2}(B(x_0, a))$ on an
open ball of radius $a > 0$, then $\|w\|^6$ is integrable on $B(x_0, a)$. -/
theorem integrableOn_ball_pow_six_of_w1p_coords {x₀ : EuclideanSpace ℝ (Fin 3)} {a : ℝ}
    (ha : 0 < a) {w : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (u : Fin 3 → TauCeti.W1p volume ⟨ball x₀ a, isOpen_ball⟩ 2)
    (hw : ∀ i : Fin 3,
      TauCeti.W1p.value (u i) =ᵐ[volume.restrict (ball x₀ a)] fun x ↦ w x i) :
    IntegrableOn (fun x ↦ ‖w x‖ ^ 6) (ball x₀ a) volume :=
  (memLp_piLp_iff.2 fun i ↦ (scalar_ball_h1_l6 ha (u i)).1.ae_eq (hw i)).integrable_norm_pow
    (by norm_num)

private lemma setIntegral_ball_pow_six_rpow_one_third_le_quarter
    {x₀ : EuclideanSpace ℝ (Fin 3)} {a : ℝ} (ha : 0 < a)
    {w : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {G : EuclideanSpace ℝ (Fin 3) → Fin 3 → Fin 3 → ℝ}
    (u : Fin 3 → TauCeti.W1p volume ⟨ball x₀ a, isOpen_ball⟩ 2)
    (hw : ∀ i : Fin 3,
      TauCeti.W1p.value (u i) =ᵐ[volume.restrict (ball x₀ a)] fun x ↦ w x i)
    (hG : ∀ i : Fin 3,
      TauCeti.W1p.gradient (u i) =ᵐ[volume.restrict (ball x₀ a)] fun x ↦ WithLp.toLp 2 (G x i)) :
    (∫ x in ball x₀ a, ‖w x‖ ^ 6) ^ (1 / 3 : ℝ) ≤
      (ballH1L6Const / 4) *
        ((∫ x in ball x₀ a, ∑ i : Fin 3, ∑ j : Fin 3, G x i j ^ 2) +
          a⁻¹ ^ 2 * ∫ x in ball x₀ a, ‖w x‖ ^ 2) := by
  have hw6 := integrableOn_ball_pow_six_of_w1p_coords ha u hw
  have hi_int6 : ∀ i : Fin 3, Integrable (fun x ↦ |w x i| ^ 6) (volume.restrict (ball x₀ a)) :=
    fun i ↦ by
      simpa only [Real.norm_eq_abs] using
        ((scalar_ball_h1_l6 ha (u i)).1.ae_eq (hw i)).integrable_norm_pow
          (by norm_num : (6 : ℕ) ≠ 0)
  have hi_est : ∀ i : Fin 3, (∫ x in ball x₀ a, |w x i| ^ 6) ^ (1 / 3 : ℝ) ≤
      (unitBallScalarConst : ℝ) ^ 2 * ((∫ x in ball x₀ a, ∑ j : Fin 3, G x i j ^ 2) +
        a⁻¹ ^ 2 * ∫ x in ball x₀ a, (w x i) ^ 2) := fun i ↦ by
    have h6_eq : (∫ x in ball x₀ a, |TauCeti.W1p.value (u i) x| ^ 6) =
        ∫ x in ball x₀ a, |w x i| ^ 6 :=
      integral_congr_ae ((hw i).mono fun _ hx ↦ congr_arg (fun t : ℝ ↦ |t| ^ 6) hx)
    have h2_eq : (∫ x in ball x₀ a, (TauCeti.W1p.value (u i) x) ^ 2) =
        ∫ x in ball x₀ a, (w x i) ^ 2 :=
      integral_congr_ae ((hw i).mono fun _ hx ↦ congr_arg (fun t : ℝ ↦ t ^ 2) hx)
    have hg_eq : (∫ x in ball x₀ a, ‖TauCeti.W1p.gradient (u i) x‖ ^ 2) =
        ∫ x in ball x₀ a, ∑ j : Fin 3, G x i j ^ 2 :=
      integral_congr_ae ((hG i).mono fun _ hx ↦ by
        simp only [hx, EuclideanSpace.real_norm_sq_eq])
    rw [← h6_eq, ← h2_eq, ← hg_eq]; exact (scalar_ball_h1_l6 ha (u i)).2
  have hg_int : ∀ i : Fin 3, Integrable (fun x ↦ ∑ j : Fin 3, G x i j ^ 2)
      (volume.restrict (ball x₀ a)) := fun i ↦
    ((memLp_two_iff_integrable_sq_norm
      (Lp.memLp (TauCeti.W1p.gradient (u i))).aestronglyMeasurable).1
      (Lp.memLp (TauCeti.W1p.gradient (u i)))).congr ((hG i).mono fun _ hx ↦ by
      simp only [hx, EuclideanSpace.real_norm_sq_eq])
  have hw2_coord_int : ∀ i : Fin 3, Integrable (fun x ↦ (w x i) ^ 2)
      (volume.restrict (ball x₀ a)) := fun i ↦ by
    simpa only [Real.norm_eq_abs, sq_abs] using
      ((Lp.memLp (TauCeti.W1p.value (u i))).ae_eq (hw i)).integrable_norm_pow two_ne_zero
  have hsum_G : ∑ i : Fin 3, ∫ x in ball x₀ a, ∑ j : Fin 3, G x i j ^ 2 =
      ∫ x in ball x₀ a, ∑ i : Fin 3, ∑ j : Fin 3, G x i j ^ 2 :=
    (integral_finsetSum Finset.univ fun i _ ↦ hg_int i).symm
  have hsum_w2 : ∑ i : Fin 3, ∫ x in ball x₀ a, (w x i) ^ 2 = ∫ x in ball x₀ a, ‖w x‖ ^ 2 :=
    (integral_finsetSum Finset.univ fun i _ ↦ hw2_coord_int i).symm.trans <|
      integral_congr_ae (Filter.Eventually.of_forall fun _ ↦
        (EuclideanSpace.real_norm_sq_eq _).symm)
  have hsum_est : 3 * ∑ i : Fin 3, (∫ x in ball x₀ a, |w x i| ^ 6) ^ (1 / 3 : ℝ) ≤
      (3 * (unitBallScalarConst : ℝ) ^ 2) *
        ((∫ x in ball x₀ a, ∑ i : Fin 3, ∑ j : Fin 3, G x i j ^ 2) +
          a⁻¹ ^ 2 * ∫ x in ball x₀ a, ‖w x‖ ^ 2) := by
    calc 3 * ∑ i : Fin 3, (∫ x in ball x₀ a, |w x i| ^ 6) ^ (1 / 3 : ℝ)
        ≤ 3 * ∑ i : Fin 3, (unitBallScalarConst : ℝ) ^ 2 *
            ((∫ x in ball x₀ a, ∑ j : Fin 3, G x i j ^ 2) +
              a⁻¹ ^ 2 * ∫ x in ball x₀ a, (w x i) ^ 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hi_est i) (by norm_num)
      _ = (3 * (unitBallScalarConst : ℝ) ^ 2) *
            ((∑ i : Fin 3, ∫ x in ball x₀ a, ∑ j : Fin 3, G x i j ^ 2) +
              a⁻¹ ^ 2 * ∑ i : Fin 3, ∫ x in ball x₀ a, (w x i) ^ 2) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, mul_assoc]
      _ = _ := by rw [hsum_G, hsum_w2]
  have hconst : 3 * (unitBallScalarConst : ℝ) ^ 2 ≤ ballH1L6Const / 4 := by
    change 3 * (unitBallScalarConst : ℝ) ^ 2 ≤ 8 * (3 * (unitBallScalarConst : ℝ) ^ 2 + 1) / 4
    linarith [sq_nonneg (unitBallScalarConst : ℝ)]
  have hrhs_nn : 0 ≤ (∫ x in ball x₀ a, ∑ i : Fin 3, ∑ j : Fin 3, G x i j ^ 2) +
      a⁻¹ ^ 2 * ∫ x in ball x₀ a, ‖w x‖ ^ 2 :=
    add_nonneg (integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _))
  exact ((integral_pow_six_rpow_one_third_le_sum_coords hw6 hi_int6).trans hsum_est).trans
    (mul_le_mul_of_nonneg_right hconst hrhs_nn)

/-- **Scale-covariant three-dimensional ball $H^1 \hookrightarrow L^6$ inequality.** For any open
ball $B(x_0, a) \subset \mathbb{R}^3$ ($a > 0$) and any vector field $w$ with coordinatewise
$W^{1,2}(B(x_0, a))$ representatives $(w_i, G_{i, \cdot})$,
$(\int_{B(x_0, a)} \|w\|^6)^{1/3} \le C (\int_{B(x_0, a)} \|G\|_{\mathrm{HS}}^2 +
a^{-2} \int_{B(x_0, a)} \|w\|^2)$ with $C = \text{`ballH1L6Const`}$. -/
theorem setIntegral_ball_pow_six_rpow_one_third_le_of_w1p_coords
    {x₀ : EuclideanSpace ℝ (Fin 3)} {a : ℝ} (ha : 0 < a)
    {w : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {G : EuclideanSpace ℝ (Fin 3) → Fin 3 → Fin 3 → ℝ}
    (u : Fin 3 → TauCeti.W1p volume ⟨ball x₀ a, isOpen_ball⟩ 2)
    (hw : ∀ i : Fin 3,
      TauCeti.W1p.value (u i) =ᵐ[volume.restrict (ball x₀ a)] fun x ↦ w x i)
    (hG : ∀ i : Fin 3,
      TauCeti.W1p.gradient (u i) =ᵐ[volume.restrict (ball x₀ a)] fun x ↦ WithLp.toLp 2 (G x i)) :
    (∫ x in ball x₀ a, ‖w x‖ ^ 6) ^ (1 / 3 : ℝ) ≤
      ballH1L6Const *
        ((∫ x in ball x₀ a, ∑ i : Fin 3, ∑ j : Fin 3, G x i j ^ 2) +
          a⁻¹ ^ 2 * ∫ x in ball x₀ a, ‖w x‖ ^ 2) :=
  (setIntegral_ball_pow_six_rpow_one_third_le_quarter ha u hw hG).trans <|
    mul_le_mul_of_nonneg_right (by linarith [ballH1L6Const_pos]) <|
      add_nonneg (integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _))

/-- **Ball $L^q$ integrability across the Sobolev range $[2, 6]$.** For every $q \in [2, 6]$ and
every coordinatewise $W^{1,2}(B(x_0, a))$ vector field $w$ on $B(x_0, a)$ ($a > 0$), $\|w\|^q$ is
integrable on $B(x_0, a)$. -/
theorem integrableOn_ball_norm_rpow_of_w1p_coords {x₀ : EuclideanSpace ℝ (Fin 3)} {a q : ℝ}
    (ha : 0 < a) (hq : q ∈ Icc (2 : ℝ) 6)
    {w : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (u : Fin 3 → TauCeti.W1p volume ⟨ball x₀ a, isOpen_ball⟩ 2)
    (hw : ∀ i : Fin 3,
      TauCeti.W1p.value (u i) =ᵐ[volume.restrict (ball x₀ a)] fun x ↦ w x i) :
    IntegrableOn (fun x ↦ ‖w x‖ ^ q) (ball x₀ a) volume := by
  have : IsFiniteMeasure (volume.restrict (ball x₀ a)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have hw6 : MemLp w 6 (volume.restrict (ball x₀ a)) :=
    memLp_piLp_iff.2 fun i ↦ (scalar_ball_h1_l6 ha (u i)).1.ae_eq (hw i)
  exact integrable_norm_rpow_of_le hw6.aestronglyMeasurable (by linarith [hq.1]) (by norm_num) hq.2
    (by simpa [Real.rpow_ofNat] using hw6.integrable_norm_pow (by norm_num : (6 : ℕ) ≠ 0))

/-- **Multiplicative $L^{10/3}$ ball interpolation.** Combining Hölder's inequality
($10/3 = 4/3 + 2$ with conjugate exponents $3/2$ and $3$) and the ball $H^1 \hookrightarrow L^6$
embedding bounds $\int_{B(x_0, a)} \|w\|^{10/3}$ by $\|w\|_{L^2}^{4/3}$ times the scaled $H^1$
energy. -/
theorem setIntegral_ball_norm_rpow_ten_div_three_le_of_w1p_coords
    {x₀ : EuclideanSpace ℝ (Fin 3)} {a : ℝ} (ha : 0 < a)
    {w : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {G : EuclideanSpace ℝ (Fin 3) → Fin 3 → Fin 3 → ℝ}
    (u : Fin 3 → TauCeti.W1p volume ⟨ball x₀ a, isOpen_ball⟩ 2)
    (hw : ∀ i : Fin 3,
      TauCeti.W1p.value (u i) =ᵐ[volume.restrict (ball x₀ a)] fun x ↦ w x i)
    (hG : ∀ i : Fin 3,
      TauCeti.W1p.gradient (u i) =ᵐ[volume.restrict (ball x₀ a)] fun x ↦ WithLp.toLp 2 (G x i)) :
    ∫ x in ball x₀ a, ‖w x‖ ^ (10 / 3 : ℝ) ≤
      ballH1L6Const * ((∫ x in ball x₀ a, ‖w x‖ ^ 2) ^ (2 / 3 : ℝ)) *
        ((∫ x in ball x₀ a, ∑ i : Fin 3, ∑ j : Fin 3, G x i j ^ 2) +
          a⁻¹ ^ 2 * ∫ x in ball x₀ a, ‖w x‖ ^ 2) := by
  have hpq : Real.HolderConjugate (3 / 2 : ℝ) 3 :=
    Real.holderConjugate_iff.2 ⟨by norm_num, by norm_num⟩
  have h2_eq : (fun x ↦ ‖w x‖ ^ (2 : ℝ)) = fun x ↦ ‖w x‖ ^ 2 := funext fun _ ↦ Real.rpow_ofNat _ 2
  have h6_eq : (fun x ↦ ‖w x‖ ^ (6 : ℝ)) = fun x ↦ ‖w x‖ ^ 6 := funext fun _ ↦ Real.rpow_ofNat _ 6
  have hw2 : IntegrableOn (fun x ↦ ‖w x‖ ^ 2) (ball x₀ a) volume :=
    (memLp_piLp_iff.2 fun i ↦
      (Lp.memLp (TauCeti.W1p.value (u i))).ae_eq (hw i)).integrable_norm_pow two_ne_zero
  have hhold := (integral_norm_rpow_le_of_holder (10 / 3) (4 / 3) 2 hpq
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (h2_eq.symm ▸ hw2) (h6_eq.symm ▸ integrableOn_ball_pow_six_of_w1p_coords ha u hw)).2
  have h10 : ∫ x in ball x₀ a, ‖w x‖ ^ (10 / 3 : ℝ) ≤
      ((∫ x in ball x₀ a, ‖w x‖ ^ 2) ^ (2 / 3 : ℝ)) *
        (∫ x in ball x₀ a, ‖w x‖ ^ 6) ^ (1 / 3 : ℝ) :=
    hhold.trans_eq (by rw [h2_eq, h6_eq]; norm_num)
  have hI2 : 0 ≤ (∫ x in ball x₀ a, ‖w x‖ ^ 2) ^ (2 / 3 : ℝ) :=
    Real.rpow_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) _
  linarith [h10, mul_le_mul_of_nonneg_left
    (setIntegral_ball_pow_six_rpow_one_third_le_of_w1p_coords ha u hw hG) hI2]

/-- **Multiplicative $L^{18/7}$ ball interpolation.** Combining Hölder's inequality
($18/7 = 12/7 + 6/7$ with conjugate exponents $7/6$ and $7$), raising to the power $7/3$, and
applying the ball $H^1 \hookrightarrow L^6$ embedding bounds
$(\int_{B(x_0, a)} \|w\|^{18/7})^{7/3}$ by $(\int_{B(x_0, a)} \|w\|^2)^2$ times the scaled $H^1$
energy. -/
theorem setIntegral_ball_norm_rpow_eighteen_div_seven_le_of_w1p_coords
    {x₀ : EuclideanSpace ℝ (Fin 3)} {a : ℝ} (ha : 0 < a)
    {w : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {G : EuclideanSpace ℝ (Fin 3) → Fin 3 → Fin 3 → ℝ}
    (u : Fin 3 → TauCeti.W1p volume ⟨ball x₀ a, isOpen_ball⟩ 2)
    (hw : ∀ i : Fin 3,
      TauCeti.W1p.value (u i) =ᵐ[volume.restrict (ball x₀ a)] fun x ↦ w x i)
    (hG : ∀ i : Fin 3,
      TauCeti.W1p.gradient (u i) =ᵐ[volume.restrict (ball x₀ a)] fun x ↦ WithLp.toLp 2 (G x i)) :
    (∫ x in ball x₀ a, ‖w x‖ ^ (18 / 7 : ℝ)) ^ (7 / 3 : ℝ) ≤
      ballH1L6Const * ((∫ x in ball x₀ a, ‖w x‖ ^ 2) ^ 2) *
        ((∫ x in ball x₀ a, ∑ i : Fin 3, ∑ j : Fin 3, G x i j ^ 2) +
          a⁻¹ ^ 2 * ∫ x in ball x₀ a, ‖w x‖ ^ 2) := by
  have hpq : Real.HolderConjugate (7 / 6 : ℝ) 7 :=
    Real.holderConjugate_iff.2 ⟨by norm_num, by norm_num⟩
  have h2_eq : (fun x ↦ ‖w x‖ ^ (2 : ℝ)) = fun x ↦ ‖w x‖ ^ 2 := funext fun _ ↦ Real.rpow_ofNat _ 2
  have h6_eq : (fun x ↦ ‖w x‖ ^ (6 : ℝ)) = fun x ↦ ‖w x‖ ^ 6 := funext fun _ ↦ Real.rpow_ofNat _ 6
  have hw2 : IntegrableOn (fun x ↦ ‖w x‖ ^ 2) (ball x₀ a) volume :=
    (memLp_piLp_iff.2 fun i ↦
      (Lp.memLp (TauCeti.W1p.value (u i))).ae_eq (hw i)).integrable_norm_pow two_ne_zero
  have hhold := (integral_norm_rpow_le_of_holder (18 / 7) (12 / 7) (6 / 7) hpq
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (h2_eq.symm ▸ hw2) (h6_eq.symm ▸ integrableOn_ball_pow_six_of_w1p_coords ha u hw)).2
  have hI2_nn : 0 ≤ ∫ x in ball x₀ a, ‖w x‖ ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  have hI6_nn : 0 ≤ ∫ x in ball x₀ a, ‖w x‖ ^ 6 := integral_nonneg fun _ ↦ by positivity
  have h18_le : ∫ x in ball x₀ a, ‖w x‖ ^ (18 / 7 : ℝ) ≤
      (∫ x in ball x₀ a, ‖w x‖ ^ 2) ^ (6 / 7 : ℝ) * (∫ x in ball x₀ a, ‖w x‖ ^ 6) ^ (1 / 7 : ℝ) :=
    hhold.trans_eq (by rw [h2_eq, h6_eq]; norm_num)
  have hrpow : (∫ x in ball x₀ a, ‖w x‖ ^ (18 / 7 : ℝ)) ^ (7 / 3 : ℝ) ≤
      ((∫ x in ball x₀ a, ‖w x‖ ^ 2) ^ 2) * (∫ x in ball x₀ a, ‖w x‖ ^ 6) ^ (1 / 3 : ℝ) := by
    refine (Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      h18_le (by positivity)).trans_eq ?_
    rw [Real.mul_rpow (Real.rpow_nonneg hI2_nn _) (Real.rpow_nonneg hI6_nn _),
      ← Real.rpow_mul hI2_nn, ← Real.rpow_mul hI6_nn]; norm_num
  linarith [hrpow, mul_le_mul_of_nonneg_left
    (setIntegral_ball_pow_six_rpow_one_third_le_of_w1p_coords ha u hw hG)
    (sq_nonneg (∫ x in ball x₀ a, ‖w x‖ ^ 2))]

/-- **Concentric-ball $L^3 \cap H^1 \hookrightarrow L^4$ interpolation.** Given a coordinatewise
$W^{1,2}(B(x_0, 2r))$ vector field $w$ ($r > 0$) with $\|w\|^3$ integrable on $B(x_0, r)$,
$\|w\|^4$ is integrable on $B(x_0, r)$ and controlled by $\|w\|_{L^3(B(x_0, r))}^2$ times the
squared concentric $H^1(B(x_0, 2r))$ norm. -/
theorem setIntegral_ball_norm_pow_four_le_of_w1p_coords
    {x₀ : EuclideanSpace ℝ (Fin 3)} {r : ℝ} (hr : 0 < r)
    {w : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {G : EuclideanSpace ℝ (Fin 3) → Fin 3 → Fin 3 → ℝ}
    (u : Fin 3 → TauCeti.W1p volume ⟨ball x₀ (2 * r), isOpen_ball⟩ 2)
    (hw : ∀ i : Fin 3,
      TauCeti.W1p.value (u i) =ᵐ[volume.restrict (ball x₀ (2 * r))] fun x ↦ w x i)
    (hG : ∀ i : Fin 3,
      TauCeti.W1p.gradient (u i) =ᵐ[volume.restrict (ball x₀ (2 * r))]
        fun x ↦ WithLp.toLp 2 (G x i))
    (hw3 : IntegrableOn (fun x ↦ ‖w x‖ ^ 3) (ball x₀ r) volume) :
    IntegrableOn (fun x ↦ ‖w x‖ ^ 4) (ball x₀ r) volume ∧
      ∫ x in ball x₀ r, ‖w x‖ ^ 4 ≤
        ballH1L6Const * ((∫ x in ball x₀ r, ‖w x‖ ^ 3) ^ (2 / 3 : ℝ)) *
          (r⁻¹ * √(∫ x in ball x₀ (2 * r), ‖w x‖ ^ 2) +
            √(∫ x in ball x₀ (2 * r), ∑ i : Fin 3, ∑ j : Fin 3, G x i j ^ 2)) ^ 2 := by
  have h2r : 0 < 2 * r := by positivity
  have hsub : ball x₀ r ⊆ ball x₀ (2 * r) := ball_subset_ball (by linarith)
  have hw6_2r := integrableOn_ball_pow_six_of_w1p_coords h2r u hw
  obtain ⟨hw4_r, hhold⟩ := integral_norm_pow_four_le_of_three_and_six hw3 (hw6_2r.mono_set hsub)
  refine ⟨hw4_r, ?_⟩
  have h6_mono : (∫ x in ball x₀ r, ‖w x‖ ^ 6) ^ (1 / 3 : ℝ) ≤
      (∫ x in ball x₀ (2 * r), ‖w x‖ ^ 6) ^ (1 / 3 : ℝ) :=
    Real.rpow_le_rpow (integral_nonneg fun _ ↦ by positivity)
      (setIntegral_mono_set hw6_2r (Filter.Eventually.of_forall fun _ ↦ by positivity)
        hsub.eventuallySubset) (by positivity)
  have hW_nn : 0 ≤ ∫ x in ball x₀ (2 * r), ‖w x‖ ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  have hG_nn : 0 ≤ ∫ x in ball x₀ (2 * r), ∑ i : Fin 3, ∑ j : Fin 3, G x i j ^ 2 :=
    integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsq_le : (ballH1L6Const / 4) *
      ((∫ x in ball x₀ (2 * r), ∑ i : Fin 3, ∑ j : Fin 3, G x i j ^ 2) +
        (2 * r)⁻¹ ^ 2 * ∫ x in ball x₀ (2 * r), ‖w x‖ ^ 2) ≤
      ballH1L6Const * (r⁻¹ * √(∫ x in ball x₀ (2 * r), ‖w x‖ ^ 2) +
        √(∫ x in ball x₀ (2 * r), ∑ i : Fin 3, ∑ j : Fin 3, G x i j ^ 2)) ^ 2 := by
    have hA_sq : (r⁻¹ * √(∫ x in ball x₀ (2 * r), ‖w x‖ ^ 2)) ^ 2 =
        r⁻¹ ^ 2 * ∫ x in ball x₀ (2 * r), ‖w x‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt hW_nn]
    have hcross : 0 ≤ (r⁻¹ * √(∫ x in ball x₀ (2 * r), ‖w x‖ ^ 2)) *
        √(∫ x in ball x₀ (2 * r), ∑ i : Fin 3, ∑ j : Fin 3, G x i j ^ 2) := by positivity
    rw [show (2 * r)⁻¹ ^ 2 = r⁻¹ ^ 2 / 4 by rw [mul_inv]; ring]
    nlinarith [hA_sq, Real.sq_sqrt hG_nn, hcross, ballH1L6Const_pos, hW_nn, hG_nn]
  have hI3 : 0 ≤ (∫ x in ball x₀ r, ‖w x‖ ^ 3) ^ (2 / 3 : ℝ) :=
    Real.rpow_nonneg (integral_nonneg fun _ ↦ by positivity) _
  linarith [hhold, mul_le_mul_of_nonneg_left
    (h6_mono.trans ((setIntegral_ball_pow_six_rpow_one_third_le_quarter h2r u hw hG).trans hsq_le))
    hI3]

/-! ### Whole-Space $H^1(\mathbb{R}^3) \hookrightarrow L^6(\mathbb{R}^3)$ and $L^4$ Interpolation -/

/-- Universal positive constant for the whole-space Gagliardo--Nirenberg--Sobolev embedding
$H^1(\mathbb{R}^3) \hookrightarrow L^6(\mathbb{R}^3)$ and $L^3 \cap H^1 \hookrightarrow L^4$
interpolation on `EuclideanSpace ℝ (Fin 3)`. -/
def wholeSpaceH1L6Const : ℝ :=
  3 * (SNormLESNormFDerivOfEqConst ℝ (volume : Measure (EuclideanSpace ℝ (Fin 3))) 2 : ℝ) ^ 2 + 1

/-- Defining formula for `wholeSpaceH1L6Const`. -/
lemma wholeSpaceH1L6Const_def :
    wholeSpaceH1L6Const =
      3 * (SNormLESNormFDerivOfEqConst ℝ
        (volume : Measure (EuclideanSpace ℝ (Fin 3))) 2 : ℝ) ^ 2 + 1 := (rfl)

/-- Positivity of the whole-space Sobolev constant `wholeSpaceH1L6Const`. -/
theorem wholeSpaceH1L6Const_pos : 0 < wholeSpaceH1L6Const := by
  rw [wholeSpaceH1L6Const_def]; positivity

private lemma scalar_wholeSpace_h1_l6
    (u : TauCeti.W1p (volume : Measure (EuclideanSpace ℝ (Fin 3))) ⊤ 2) :
    MemLp (TauCeti.W1p.value u : EuclideanSpace ℝ (Fin 3) → ℝ) 6 volume ∧
      (∫ x : EuclideanSpace ℝ (Fin 3), |TauCeti.W1p.value u x| ^ 6) ^ (1 / 3 : ℝ) ≤
        (SNormLESNormFDerivOfEqConst ℝ (volume : Measure (EuclideanSpace ℝ (Fin 3))) 2 : ℝ) ^ 2 *
          ∫ x : EuclideanSpace ℝ (Fin 3), ‖TauCeti.W1p.gradient u x‖ ^ 2 := by
  have : Fact ((1 : ℝ≥0∞) ≤ 6) := ⟨by norm_num⟩
  let μ₃ : Measure (EuclideanSpace ℝ (Fin 3)) := volume
  let S := TauCeti.W1p.sobolevEmbeddingTopL (mu := μ₃) (by norm_num) inv_six_add_inv_finrank_vec3 u
  have hS_ae : (S : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[volume] TauCeti.W1p.value u := by
    simpa using TauCeti.W1p.coeFn_sobolevEmbeddingTopL (mu := μ₃)
      (by norm_num) inv_six_add_inv_finrank_vec3 u
  refine ⟨(by simpa using Lp.memLp S : MemLp (S : _ → ℝ) 6 volume).ae_eq hS_ae, ?_⟩
  have hnorm_le := TauCeti.W1p.norm_sobolevEmbeddingTopL_le (mu := μ₃)
    (by norm_num) inv_six_add_inv_finrank_vec3 u
  rw [ENNReal.toReal_ofNat] at hnorm_le
  have hsq_le := pow_le_pow_left₀ (norm_nonneg S) hnorm_le 2
  have h6 : ∫ x : EuclideanSpace ℝ (Fin 3), |TauCeti.W1p.value u x| ^ 6 = ‖S‖ ^ 6 := by
    have hLp := Lp.integral_norm_rpow_eq_norm_rpow (p := 6) (by norm_num) (by norm_num) S
    simp only [Opens.coe_top, Measure.restrict_univ, ENNReal.toReal_ofNat, Real.rpow_ofNat] at hLp
    exact (integral_congr_ae (hS_ae.mono fun x hx ↦ by
      change |TauCeti.W1p.value u x| ^ 6 = ‖S x‖ ^ 6; rw [← hx, Real.norm_eq_abs])).trans hLp
  have hgrad_sq : ∫ x : EuclideanSpace ℝ (Fin 3), ‖TauCeti.W1p.gradient u x‖ ^ 2 =
      ‖TauCeti.W1p.gradient u‖ ^ 2 := by
    simpa using TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq u
  rw [h6, show (‖S‖ ^ 6) ^ (1 / 3 : ℝ) = ‖S‖ ^ 2 by
    rw [← Real.rpow_natCast ‖S‖ 6, ← Real.rpow_mul (norm_nonneg S)]; norm_num, hgrad_sq]
  nlinarith [hsq_le]

/-- **Whole-space $L^3(\mathbb{R}^3) \cap H^1(\mathbb{R}^3) \hookrightarrow L^4(\mathbb{R}^3)$
estimate.** If $w : \mathbb{R}^3 \to \mathbb{R}^3$ lies in $L^3(\mathbb{R}^3)$ and has
coordinatewise $W^{1,2}(\mathbb{R}^3)$ representatives $(w_i, G_{i, \cdot})$, then $\|w\|^4$ is
integrable on $\mathbb{R}^3$ and bounded by `wholeSpaceH1L6Const` times
$(\int \|w\|^3)^{2/3} (\int \|G\|_{\mathrm{HS}}^2 + \int \|w\|^2)$. -/
theorem integrable_and_integral_norm_pow_four_le_of_w1p_top_coords
    {w : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {G : EuclideanSpace ℝ (Fin 3) → Fin 3 → Fin 3 → ℝ}
    (u : Fin 3 → TauCeti.W1p volume ⊤ 2)
    (hw : ∀ i : Fin 3, TauCeti.W1p.value (u i) =ᵐ[volume] fun x ↦ w x i)
    (hG : ∀ i : Fin 3,
      TauCeti.W1p.gradient (u i) =ᵐ[volume] fun x ↦ WithLp.toLp 2 (G x i))
    (hw3 : MemLp w 3 volume) :
    Integrable (fun x ↦ ‖w x‖ ^ 4) volume ∧
      ∫ x, ‖w x‖ ^ 4 ≤
        wholeSpaceH1L6Const * ((∫ x, ‖w x‖ ^ 3) ^ (2 / 3 : ℝ)) *
          ((∫ x, ∑ i : Fin 3, ∑ j : Fin 3, G x i j ^ 2) + ∫ x, ‖w x‖ ^ 2) := by
  have hi_mem6 : ∀ i : Fin 3, MemLp (fun x ↦ w x i) 6 volume :=
    fun i ↦ (scalar_wholeSpace_h1_l6 (u i)).1.ae_eq (hw i)
  have hi_int6 : ∀ i : Fin 3, Integrable (fun x ↦ |w x i| ^ 6) volume := fun i ↦ by
    simpa only [Real.norm_eq_abs] using (hi_mem6 i).integrable_norm_pow (by norm_num : (6 : ℕ) ≠ 0)
  have hw6 : Integrable (fun x ↦ ‖w x‖ ^ 6) volume :=
    (memLp_piLp_iff.2 hi_mem6).integrable_norm_pow (by norm_num)
  obtain ⟨hw4_int, hhold⟩ := integral_norm_pow_four_le_of_three_and_six
    (hw3.integrable_norm_pow (by norm_num : (3 : ℕ) ≠ 0)) hw6
  refine ⟨hw4_int, ?_⟩
  set C_gns : ℝ :=
    (SNormLESNormFDerivOfEqConst ℝ (volume : Measure (EuclideanSpace ℝ (Fin 3))) 2 : ℝ)
  have hi_est : ∀ i : Fin 3,
      (∫ x, |w x i| ^ 6) ^ (1 / 3 : ℝ) ≤ C_gns ^ 2 * ∫ x, ∑ j : Fin 3, G x i j ^ 2 := fun i ↦ by
    have h6_eq : (∫ x, |TauCeti.W1p.value (u i) x| ^ 6) = ∫ x, |w x i| ^ 6 :=
      integral_congr_ae ((hw i).mono fun _ hx ↦ congr_arg (fun t : ℝ ↦ |t| ^ 6) hx)
    have hg_eq : (∫ x, ‖TauCeti.W1p.gradient (u i) x‖ ^ 2) =
        ∫ x, ∑ j : Fin 3, G x i j ^ 2 :=
      integral_congr_ae ((hG i).mono fun _ hx ↦ by
        simp only [hx, EuclideanSpace.real_norm_sq_eq])
    rw [← h6_eq, ← hg_eq]; exact (scalar_wholeSpace_h1_l6 (u i)).2
  have hg_int : ∀ i : Fin 3, Integrable (fun x ↦ ∑ j : Fin 3, G x i j ^ 2) volume := fun i ↦ by
    have hgrad_int : Integrable (fun x ↦ ‖TauCeti.W1p.gradient (u i) x‖ ^ 2) volume := by
      simpa using (memLp_two_iff_integrable_sq_norm
        (Lp.memLp (TauCeti.W1p.gradient (u i))).aestronglyMeasurable).1
        (Lp.memLp (TauCeti.W1p.gradient (u i)))
    exact hgrad_int.congr ((hG i).mono fun _ hx ↦ by
      simp only [hx, EuclideanSpace.real_norm_sq_eq])
  have hsum_G : ∑ i : Fin 3, ∫ x, ∑ j : Fin 3, G x i j ^ 2 =
      ∫ x, ∑ i : Fin 3, ∑ j : Fin 3, G x i j ^ 2 :=
    (integral_finsetSum Finset.univ fun i _ ↦ hg_int i).symm
  have hG_nn : 0 ≤ ∫ x, ∑ i : Fin 3, ∑ j : Fin 3, G x i j ^ 2 :=
    integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hW2_nn : 0 ≤ ∫ x, ‖w x‖ ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  have h6_rpow_le : (∫ x, ‖w x‖ ^ 6) ^ (1 / 3 : ℝ) ≤
      wholeSpaceH1L6Const * ((∫ x, ∑ i : Fin 3, ∑ j : Fin 3, G x i j ^ 2) + ∫ x, ‖w x‖ ^ 2) := by
    refine (integral_pow_six_rpow_one_third_le_sum_coords hw6 hi_int6).trans ?_
    have hsum3 : 3 * ∑ i : Fin 3, (∫ x, |w x i| ^ 6) ^ (1 / 3 : ℝ) ≤
        (3 * C_gns ^ 2) * ∫ x, ∑ i : Fin 3, ∑ j : Fin 3, G x i j ^ 2 := by
      calc 3 * ∑ i : Fin 3, (∫ x, |w x i| ^ 6) ^ (1 / 3 : ℝ)
          ≤ 3 * ∑ i : Fin 3, C_gns ^ 2 * ∫ x, ∑ j : Fin 3, G x i j ^ 2 :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hi_est i) (by norm_num)
        _ = (3 * C_gns ^ 2) * ∑ i : Fin 3, ∫ x, ∑ j : Fin 3, G x i j ^ 2 := by
            rw [← Finset.mul_sum, mul_assoc]
        _ = _ := by rw [hsum_G]
    refine hsum3.trans ?_
    rw [wholeSpaceH1L6Const_def]
    change (3 * C_gns ^ 2) * ∫ x, ∑ i : Fin 3, ∑ j : Fin 3, G x i j ^ 2 ≤
      (3 * C_gns ^ 2 + 1) * ((∫ x, ∑ i : Fin 3, ∑ j : Fin 3, G x i j ^ 2) + ∫ x, ‖w x‖ ^ 2)
    nlinarith [sq_nonneg C_gns, hG_nn, hW2_nn]
  have hI3 : 0 ≤ (∫ x, ‖w x‖ ^ 3) ^ (2 / 3 : ℝ) :=
    Real.rpow_nonneg (integral_nonneg fun _ ↦ by positivity) _
  linarith [hhold, mul_le_mul_of_nonneg_left h6_rpow_le hI3]

/-! ### Finite-Measure Ball $L^p \hookrightarrow L^1$ Hölder Estimate -/

/-- **Ball $L^p \hookrightarrow L^1$ Hölder inequality.** On any open ball
$B(x_0, a) \subset \mathbb{R}^3$ ($a > 0$) and exponent $p \ge 1$, if $f$ is almost everywhere
strongly measurable on $B(x_0, a)$ and $\|f\|^p$ is integrable on $B(x_0, a)$, then $\|f\|$ is
integrable on $B(x_0, a)$ and
$\int_{B(x_0, a)} \|f\| \le |B(x_0, a)|^{1 - 1/p} (\int_{B(x_0, a)} \|f\|^p)^{1/p}$. -/
theorem setIntegral_ball_norm_le_rpow {x₀ : EuclideanSpace ℝ (Fin 3)} {a p : ℝ}
    (ha : 0 < a) (hp : 1 ≤ p)
    {f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hf_m : AEStronglyMeasurable f (volume.restrict (ball x₀ a)))
    (hf_p : IntegrableOn (fun x ↦ ‖f x‖ ^ p) (ball x₀ a) volume) :
    IntegrableOn (fun x ↦ ‖f x‖) (ball x₀ a) volume ∧
      ∫ x in ball x₀ a, ‖f x‖ ≤
        volume.real (ball x₀ a) ^ (1 - 1 / p) * (∫ x in ball x₀ a, ‖f x‖ ^ p) ^ (1 / p) := by
  have : IsFiniteMeasure (volume.restrict (ball x₀ a)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hf_mem : MemLp f (ENNReal.ofReal p) (volume.restrict (ball x₀ a)) :=
    (integrable_norm_rpow_iff hf_m (ENNReal.ofReal_pos.2 hp0).ne' ENNReal.ofReal_ne_top).1
      (by simpa only [ENNReal.toReal_ofReal hp0.le] using hf_p.integrable)
  refine ⟨(hf_mem.integrable (ENNReal.one_le_ofReal.2 hp)).norm, ?_⟩
  have hle := Measure.eLpNorm_ball_le_mul_rpow volume one_pos hp hf_m
  rw [ENNReal.ofReal_one, div_one, ← Measure.addHaar_real_ball_of_pos volume x₀ ha] at hle
  have hreal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top hf_mem.eLpNorm_ne_top ENNReal.ofReal_ne_top) hle
  rw [eLpNorm_one_eq_lintegral_eNorm hf_m, ← integral_norm_eq_lintegral_eNorm hf_m,
    ENNReal.toReal_mul, toReal_eLpNorm,
    lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_pos.2 hp0).ne' ENNReal.ofReal_ne_top hf_m,
    ENNReal.toReal_ofReal hp0.le,
    ENNReal.toReal_ofReal (Real.rpow_nonneg measureReal_nonneg _), ← one_div, mul_comm] at hreal
  exact hreal

end IncompressibleNavierStokes

end
