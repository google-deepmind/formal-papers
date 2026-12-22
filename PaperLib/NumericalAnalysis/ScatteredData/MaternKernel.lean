module

public import PaperLib.NumericalAnalysis.Approximation.PolyharmonicSpline.Basic

import PaperLib.NumericalAnalysis.Approximation.ExponentialKernel
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Strict Positive Definiteness, Matérn Kernels, and Native-Space Collocation Interpolation

Unconditional strict positive definiteness of scalar kernels (`Matrix.IsStrictlyPosDefKernel`),
Gaussian, Matérn-$C^0$ ($\nu = 1/2$), and Matérn-$C^2$ ($\nu = 3/2$) radial basis kernels on
arbitrary real inner-product spaces, and native-space collocation interpolation and bijective
Kolmogorov pullback isometries.

## Main declarations

* `Matrix.IsStrictlyPosDefKernel`, `Matrix.IsStrictlyPosDefKernel.posDef_of_injective`,
  `Matrix.isStrictlyPosDefKernel_iff_forall_posDef`, `Matrix.IsStrictlyPosDefKernel.posSemidef`
* `MeasureTheory.integral_Ioi_sq_mul_exp_neg_sq_sub_div_sq`,
  `MeasureTheory.one_add_mul_rexp_neg_mul_eq_integral`
* `RadialBasis.isStrictlyPosDefKernel_gaussianKernel`, `RadialBasis.maternC0Kernel`,
  `RadialBasis.maternC2Kernel`, `RadialBasis.isStrictlyPosDefKernel_maternC0Kernel`,
  `RadialBasis.isStrictlyPosDefKernel_maternC2Kernel`, `RadialBasis.contDiff_maternC2Kernel`
* `RKHS.collocationMatrix`, `RKHS.interpCoeffs`, `RKHS.kernelInterpolant`,
  `RKHS.kernelInterpolant_eq_starProjection`, `RKHS.powerFunction_eq_norm_sub_kernelInterpolant`,
  `RKHS.norm_kernelInterpolant_sq`, `RKHS.norm_sub_kernelInterpolant_sq`,
  `RKHS.powerFunction_pos_of_notMem_range`
* `Matrix.PosSemidef.compEquiv`, `Matrix.PosSemidef.kolmogorovPullbackEquiv`

## References

* Fabiana Camattari, Sabrina Guastavino, Francesco Marchetti, Emma Perracchione, *Feature
  Understanding and Sparsity Enhancement via 2-Layered kernel machines (2L-FUSE)*,
  arXiv:2509.07806 (2025) (source licensed under CC BY 4.0).
-/

public section
open MeasureTheory Set Filter Function ContinuousLinearMap InnerProductSpace Matrix
open scoped InnerProductSpace Topology ContDiff Matrix

/-! ### 1. Strict Positive Definiteness of Scalar Kernels -/

namespace Matrix

/-- A symmetric scalar kernel $K : \Omega \times \Omega \to \mathbb{R}$ is *strictly positive
definite* if it is strictly conditionally positive definite with respect to $\bot$. -/
def IsStrictlyPosDefKernel {Ω : Type*} (K : Ω → Ω → ℝ) : Prop :=
  Matrix.IsStrictlyCPD (⊥ : Submodule ℝ (Ω → ℝ)) K

theorem isStrictlyPosDefKernel_def {Ω : Type*} (K : Ω → Ω → ℝ) :
    IsStrictlyPosDefKernel K = Matrix.IsStrictlyCPD (⊥ : Submodule ℝ (Ω → ℝ)) K := by rfl

/-- Equivalence between `Matrix.IsStrictlyPosDefKernel` and `Matrix.IsStrictlyCPD ⊥`. -/
theorem isStrictlyPosDefKernel_iff_isStrictlyCPD_bot {Ω : Type*} {K : Ω → Ω → ℝ} :
    IsStrictlyPosDefKernel K ↔ Matrix.IsStrictlyCPD (⊥ : Submodule ℝ (Ω → ℝ)) K := by rfl

/-- Characterization of `Matrix.IsStrictlyPosDefKernel` by symmetry and strict positivity on all
nonzero finite weight vectors at pairwise distinct nodes. -/
@[simp, grind =] theorem isStrictlyPosDefKernel_iff {Ω : Type*} {K : Ω → Ω → ℝ} :
    IsStrictlyPosDefKernel K ↔ (∀ x y, K x y = K y x) ∧
      ∀ (N : ℕ) (x : Fin (N + 1) → Ω), Function.Injective x →
        ∀ c : Fin (N + 1) → ℝ, c ≠ 0 → 0 < ∑ j, ∑ k, c j * c k * K (x j) (x k) := by
  rw [isStrictlyPosDefKernel_iff_isStrictlyCPD_bot, Matrix.isStrictlyCPD_iff]; simp

/-- Every strictly positive-definite scalar kernel is symmetric. -/
theorem IsStrictlyPosDefKernel.symm {Ω : Type*} {K : Ω → Ω → ℝ}
    (hK : IsStrictlyPosDefKernel K) (x y : Ω) : K x y = K y x :=
  (isStrictlyPosDefKernel_iff.mp hK).1 x y

/-- Every strictly positive-definite scalar kernel is strictly CPD with respect to any `P`. -/
theorem IsStrictlyPosDefKernel.isStrictlyCPD {Ω : Type*} {K : Ω → Ω → ℝ}
    (hK : IsStrictlyPosDefKernel K) (P : Submodule ℝ (Ω → ℝ)) : Matrix.IsStrictlyCPD P K :=
  hK.mono bot_le

/-- For any injective node family `x : ι → Ω`, the Gram matrix of `K` is `Matrix.PosDef`. -/
theorem IsStrictlyPosDefKernel.posDef_of_injective {Ω ι : Type*} {K : Ω → Ω → ℝ}
    (hK : IsStrictlyPosDefKernel K) {x : ι → Ω} (hx : Function.Injective x) :
    (Matrix.of fun i j ↦ K (x i) (x j)).PosDef := by
  classical
  refine ⟨Matrix.IsHermitian.ext fun i j ↦ by simp [hK.symm (x j) (x i)], fun v hv ↦ ?_⟩
  obtain ⟨N, hN⟩ := Nat.exists_eq_succ_of_ne_zero
    (Fintype.card_pos_iff.mpr (Finsupp.support_nonempty_iff.mpr hv).to_subtype).ne'
  let e : Fin (N + 1) ≃ ↥v.support := (finCongr hN).symm.trans (Fintype.equivFin ↥v.support).symm
  let x' : Fin (N + 1) → Ω := fun a ↦ x (e a).val
  let c : Fin (N + 1) → ℝ := fun a ↦ v (e a).val
  have hpos := (isStrictlyPosDefKernel_iff.mp hK).2 N x'
    (hx.comp (Subtype.val_injective.comp e.injective)) c
    fun h0 ↦ (Finsupp.mem_support_iff.mp (e 0).property) (congrFun h0 0)
  rwa [show (v.sum fun i xi ↦ v.sum fun j xj ↦ star xi *
      (Matrix.of fun i j ↦ K (x i) (x j)) i j * xj) =
      ∑ a : Fin (N + 1), ∑ b : Fin (N + 1), c a * c b * K (x' a) (x' b) by
    simp only [Finsupp.sum, Matrix.of_apply, star_trivial]
    rw [← Finset.sum_coe_sort v.support, ← e.sum_comp]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_coe_sort v.support, ← e.sum_comp]
    exact Finset.sum_congr rfl fun b _ ↦ by dsimp [c, x']; ring]

/-- `K` is strictly positive definite iff all finite Gram matrices at injective `x : Fin n → Ω`
are `Matrix.PosDef`. -/
theorem isStrictlyPosDefKernel_iff_forall_posDef {Ω : Type*} {K : Ω → Ω → ℝ} :
    IsStrictlyPosDefKernel K ↔ ∀ (n : ℕ) (x : Fin n → Ω), Function.Injective x →
      (Matrix.of fun i j ↦ K (x i) (x j)).PosDef := by
  refine ⟨fun hK _ _ hx ↦ hK.posDef_of_injective hx, fun h ↦ isStrictlyPosDefKernel_iff.mpr
    ⟨fun a b ↦ ?_, fun N x hx c hc ↦ ?_⟩⟩
  · by_cases hab : a = b
    · subst hab; rfl
    · have hinj : Function.Injective ![a, b] := by
        intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
      simpa using ((h 2 ![a, b] hinj).isHermitian.apply 0 1).symm
  · have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp (h (N + 1) x hx)).2 hc
    rwa [show (∑ j, ∑ k, c j * c k * K (x j) (x k)) =
        star c ⬝ᵥ ((Matrix.of fun i j ↦ K (x i) (x j)) *ᵥ c) by
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, star_trivial,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring]

/-- Every strictly positive-definite scalar kernel is `Matrix.PosSemidef`. -/
theorem IsStrictlyPosDefKernel.posSemidef {Ω : Type*} {K : Ω → Ω → ℝ}
    (hK : IsStrictlyPosDefKernel K) : Matrix.PosSemidef K :=
  (hK.posDef_of_injective Function.injective_id).posSemidef

/-- Pulling back a strictly positive-definite kernel along an injection. -/
theorem IsStrictlyPosDefKernel.comp_injective {Ω Ψ : Type*} {K : Ψ → Ψ → ℝ}
    (hK : IsStrictlyPosDefKernel K) {f : Ω → Ψ} (hf : Function.Injective f) :
    IsStrictlyPosDefKernel (fun a b : Ω ↦ K (f a) (f b)) := by
  rw [isStrictlyPosDefKernel_iff] at hK ⊢
  exact ⟨fun a b ↦ hK.1 (f a) (f b), fun N x hx c hc ↦ hK.2 N (f ∘ x) (hf.comp hx) c hc⟩

/-- Along a bijection `f : Ω → Ψ`, the pullback kernel is strictly positive definite iff `K` is. -/
theorem isStrictlyPosDefKernel_comp_bijective_iff {Ω Ψ : Type*} {K : Ψ → Ψ → ℝ}
    {f : Ω → Ψ} (hf : Function.Bijective f) :
    IsStrictlyPosDefKernel (fun a b : Ω ↦ K (f a) (f b)) ↔ IsStrictlyPosDefKernel K := by
  refine ⟨fun h ↦ ?_, fun hK ↦ hK.comp_injective hf.injective⟩
  let e := Equiv.ofBijective f hf
  rw [show K = fun y₁ y₂ : Ψ ↦ (fun a b : Ω ↦ K (f a) (f b)) (e.symm y₁) (e.symm y₂) by
    ext y₁ y₂; simp [e, Equiv.ofBijective_apply_symm_apply]]
  exact h.comp_injective e.symm.injective
end Matrix

/-! ### 2. Matérn-$C^2$ Half-Line Subordination Integral -/

namespace MeasureTheory
private lemma mul_exp_neg_le_one {x : ℝ} : x * Real.exp (-x) ≤ 1 := by
  calc x * Real.exp (-x) ≤ Real.exp x * Real.exp (-x) :=
        mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp x]) (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

private lemma integrableOn_sq_mul_exp_neg_sq :
    IntegrableOn (fun t : ℝ ↦ t ^ 2 * Real.exp (-t ^ 2)) (Ioi 0) := by
  have hhalf := (integrableOn_Ioi_exp_neg_mul_sq_iff (b := (1 / 2 : ℝ))).mpr (by norm_num)
  refine (hhalf.const_mul 2).mono' (((continuous_pow 2).mul (by fun_prop)).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg t) (Real.exp_pos _).le)]
  have hexp : Real.exp (-t ^ 2) = Real.exp (-(t ^ 2 / 2)) * Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  calc t ^ 2 * Real.exp (-t ^ 2)
      = 2 * ((t ^ 2 / 2) * Real.exp (-(t ^ 2 / 2))) * Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by
        rw [hexp]; ring
    _ ≤ 2 * 1 * Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by gcongr; exact mul_exp_neg_le_one
    _ = 2 * Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by ring

private lemma integral_Ioi_div_sq_mul_exp_neg_sq_sub_div_sq {a : ℝ} (ha : 0 < a) :
    ∫ t in Ioi (0 : ℝ), (a / t ^ 2) * Real.exp (-t ^ 2 - a ^ 2 / t ^ 2) =
      ∫ t in Ioi (0 : ℝ), Real.exp (-t ^ 2 - a ^ 2 / t ^ 2) := by
  let f : ℝ → ℝ := fun t ↦ a / t
  have hf_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivWithinAt f (-a / t ^ 2) (Ioi 0) t := fun t ht ↦ by
    have hinv := (hasDerivAt_inv (ne_of_gt ht)).const_mul a
    rw [show (fun x : ℝ ↦ a * x⁻¹) = f by ext x; simp [f, div_eq_mul_inv]] at hinv
    exact hinv.hasDerivWithinAt.congr_deriv (by ring)
  have hf_inj : InjOn f (Ioi 0) := fun x hx y hy hxy ↦ by
    have hx0 : x ≠ 0 := ne_of_gt hx; have hy0 : y ≠ 0 := ne_of_gt hy
    simp only [f] at hxy; field_simp at hxy; exact hxy.symm
  have hf_img : f '' Ioi 0 = Ioi 0 := by
    ext y; simp only [mem_image, mem_Ioi, f]
    exact ⟨fun ⟨t, ht, hy⟩ ↦ hy ▸ div_pos ha ht, fun hy ↦ ⟨a / y, div_pos ha hy, by field_simp⟩⟩
  have hcov := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hf_deriv hf_inj
    (fun t ↦ Real.exp (-t ^ 2 - a ^ 2 / t ^ 2))
  rw [hf_img] at hcov; rw [hcov]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  rw [smul_eq_mul, abs_div, abs_neg, abs_of_pos ha, abs_of_pos (sq_pos_of_pos ht)]
  congr 1; congr 1; simp only [f]; field_simp [ha.ne', (ne_of_gt ht)]; ring

/-- **Matérn-$C^2$ half-line subordination integral**: for every $a \ge 0$,
$\int_0^\infty t^2 e^{-t^2 - a^2 / t^2}\,\mathrm{d}t = \frac{\sqrt{\pi}}{4} (1 + 2a) e^{-2a}$. -/
theorem integral_Ioi_sq_mul_exp_neg_sq_sub_div_sq {a : ℝ} (ha : 0 ≤ a) :
    ∫ t in Set.Ioi (0 : ℝ), t ^ 2 * Real.exp (-t ^ 2 - a ^ 2 / t ^ 2) =
      (Real.sqrt Real.pi / 4) * (1 + 2 * a) * Real.exp (-2 * a) := by
  let E : ℝ → ℝ := fun t ↦ Real.exp (-t ^ 2 - a ^ 2 / t ^ 2)
  have hE_le : ∀ t : ℝ, E t ≤ Real.exp (-t ^ 2) := fun t ↦
    Real.exp_le_exp.mpr (by linarith [show 0 ≤ a ^ 2 / t ^ 2 by positivity])
  have hE_le_one : ∀ t : ℝ, E t ≤ 1 := fun t ↦
    (hE_le t).trans (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t]))
  have hE_contOn : ContinuousOn E (Ioi 0) := fun t ht ↦
    (Real.continuous_exp.continuousAt.comp (((continuousAt_id.pow 2).neg).sub
      (continuousAt_const.div (continuousAt_id.pow 2)
        (pow_ne_zero 2 (ne_of_gt ht))))).continuousWithinAt
  have hgauss1 : IntegrableOn (fun t : ℝ ↦ Real.exp (-t ^ 2)) (Ioi 0) := by
    simpa using (integrableOn_Ioi_exp_neg_mul_sq_iff (b := 1)).mpr one_pos
  have hE_int : IntegrableOn E (Ioi 0) :=
    hgauss1.mono' (hE_contOn.aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_mem measurableSet_Ioi).mono fun t _ ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact hE_le t)
  have hsq_int : IntegrableOn (fun t : ℝ ↦ t ^ 2 * E t) (Ioi 0) :=
    integrableOn_sq_mul_exp_neg_sq.mono'
      (((continuousOn_pow 2).mul hE_contOn).aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_mem measurableSet_Ioi).mono fun t _ ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg t) (Real.exp_pos _).le)]
        exact mul_le_mul_of_nonneg_left (hE_le t) (sq_nonneg t))
  have hdiv_int : IntegrableOn (fun t : ℝ ↦ (a ^ 2 / t ^ 2) * E t) (Ioi 0) := by
    have hcont : ContinuousOn (fun t : ℝ ↦ (a ^ 2 / t ^ 2) * E t) (Ioi 0) := fun t ht ↦
      ((continuousAt_const.div (continuousAt_id.pow 2)
        (pow_ne_zero 2 (ne_of_gt ht))).continuousWithinAt).mul (hE_contOn t ht)
    refine hgauss1.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    rw [Real.norm_of_nonneg (by positivity)]
    calc (a ^ 2 / t ^ 2) * E t
        = Real.exp (-t ^ 2) * ((a ^ 2 / t ^ 2) * Real.exp (-(a ^ 2 / t ^ 2))) := by
          simp only [E, sub_eq_add_neg, Real.exp_add]; ring
      _ ≤ Real.exp (-t ^ 2) * 1 := mul_le_mul_of_nonneg_left mul_exp_neg_le_one (Real.exp_pos _).le
      _ = Real.exp (-t ^ 2) := mul_one _
  let g : ℝ → ℝ := fun t ↦ -t * E t
  let g' : ℝ → ℝ := fun t ↦ (-1 + 2 * t ^ 2 - 2 * (a ^ 2 / t ^ 2)) * E t
  have hg_zero : ContinuousWithinAt g (Ici 0) 0 := by
    rw [ContinuousWithinAt, show g 0 = 0 by simp [g]]
    refine squeeze_zero_norm' (a := id) ?_ continuous_id.continuousWithinAt
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 ≤ t)
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg ht, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right ht (hE_le_one t)
  have hg_top : Tendsto g atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun t : ℝ ↦ 1 / t) ?_ (tendsto_const_nhds.div_atTop tendsto_id)
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with t (ht : 0 < t)
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos ht, abs_of_pos (Real.exp_pos _)]
    calc t * E t ≤ t * Real.exp (-t ^ 2) := mul_le_mul_of_nonneg_left (hE_le t) ht.le
      _ = (t ^ 2 * Real.exp (-t ^ 2)) / t := by field_simp [ht.ne']
      _ ≤ 1 / t := by gcongr; exact mul_exp_neg_le_one
  have hg_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt g (g' t) t := fun t ht ↦ by
    have ht0 : t ≠ 0 := ne_of_gt ht
    have hpow : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t :=
      (hasDerivAt_pow 2 t).congr_deriv (by norm_num)
    have harg : HasDerivAt (fun s : ℝ ↦ -s ^ 2 - a ^ 2 / s ^ 2) (-2 * t + 2 * a ^ 2 / t ^ 3) t :=
      (hpow.fun_neg.fun_sub ((hasDerivAt_const t (a ^ 2)).div hpow
        (pow_ne_zero 2 ht0))).congr_deriv (by field_simp [ht0]; ring)
    have hexp : HasDerivAt E ((-2 * t + 2 * a ^ 2 / t ^ 3) * E t) t := by
      simpa only [E, mul_comm] using harg.exp
    exact ((hasDerivAt_id t).fun_neg.fun_mul hexp).congr_deriv
      (by dsimp only [g', id_eq]; field_simp [ht0]; ring)
  have h12_int : IntegrableOn (fun t : ℝ ↦ 2 * (t ^ 2 * E t) - E t) (Ioi 0) :=
    (hsq_int.const_mul 2).sub hE_int
  have h2_int : IntegrableOn (fun t : ℝ ↦ 2 * ((a ^ 2 / t ^ 2) * E t)) (Ioi 0) :=
    hdiv_int.const_mul 2
  have hg'_eq : g' = fun t ↦ (2 * (t ^ 2 * E t) - E t) - 2 * ((a ^ 2 / t ^ 2) * E t) := by
    ext t; simp only [g']; ring
  have hftc : ∫ t in Ioi (0 : ℝ), g' t = 0 := by
    rw [integral_Ioi_of_hasDerivAt_of_tendsto hg_zero hg_deriv (hg'_eq ▸ h12_int.sub h2_int) hg_top]
    simp [g]
  have hlin : ∫ t in Ioi (0 : ℝ), g' t = 2 * (∫ t in Ioi (0 : ℝ), t ^ 2 * E t) -
      (∫ t in Ioi (0 : ℝ), E t) - 2 * (∫ t in Ioi (0 : ℝ), (a ^ 2 / t ^ 2) * E t) := by
    rw [hg'_eq, integral_sub h12_int h2_int,
      integral_sub (hsq_int.const_mul 2) hE_int, integral_const_mul, integral_const_mul]
  have hdiv_val : ∫ t in Ioi (0 : ℝ), (a ^ 2 / t ^ 2) * E t = a * ∫ t in Ioi (0 : ℝ), E t := by
    rcases ha.eq_or_lt with rfl | ha_pos
    · simp
    · rw [show (fun t : ℝ ↦ (a ^ 2 / t ^ 2) * E t) = fun t ↦ a * ((a / t ^ 2) * E t) by
        ext t; ring, integral_const_mul, integral_Ioi_div_sq_mul_exp_neg_sq_sub_div_sq ha_pos]
  rw [hlin, hdiv_val, integral_Ioi_exp_neg_sq_sub_div_sq ha] at hftc
  change ∫ t in Ioi (0 : ℝ), t ^ 2 * E t = _; linarith

/-- **Matérn-$C^2$ Gaussian scale-mixture representation** for $c \ge 0$ and $r \ge 0$. -/
theorem one_add_mul_rexp_neg_mul_eq_integral {c r : ℝ} (hc : 0 ≤ c) (hr : 0 ≤ r) :
    (1 + c * r) * Real.exp (-(c * r)) = (4 / Real.sqrt Real.pi) *
      ∫ t in Set.Ioi (0 : ℝ),
        t ^ 2 * Real.exp (-t ^ 2) * Real.exp (-(c ^ 2 / (4 * t ^ 2) * r ^ 2)) := by
  have heq : (fun t : ℝ ↦ t ^ 2 * Real.exp (-t ^ 2) * Real.exp (-(c ^ 2 / (4 * t ^ 2) * r ^ 2))) =
      fun t : ℝ ↦ t ^ 2 * Real.exp (-t ^ 2 - (c * r / 2) ^ 2 / t ^ 2) := by
    ext t; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  rw [heq, integral_Ioi_sq_mul_exp_neg_sq_sub_div_sq (by positivity : 0 ≤ c * r / 2),
    show 1 + 2 * (c * r / 2) = 1 + c * r by ring, show -2 * (c * r / 2) = -(c * r) by ring]
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp
end MeasureTheory

/-! ### 3. Gaussian, Matérn-$C^0$, and Matérn-$C^2$ Kernels: Strict Positivity and Regularity -/

namespace RadialBasis
private lemma hasDerivAt_exp_const_mul (a x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Real.exp (a * y)) (a * Real.exp (a * x)) x := by
  simpa [mul_comm] using ((hasDerivAt_id x).const_mul a).exp

private lemma hasDerivAt_affine_mul_exp (a b k x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (a + b * y) * Real.exp (k * y))
      ((b + k * (a + b * x)) * Real.exp (k * x)) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ a + b * y) b x := by
    simpa using ((hasDerivAt_id x).const_mul b).const_add a
  exact (h1.mul (hasDerivAt_exp_const_mul k x)).congr_deriv (by ring)

/-- **Strict positive definiteness of `gaussianKernel`** on arbitrary real inner-product spaces. -/
theorem isStrictlyPosDefKernel_gaussianKernel {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {t : ℝ} (ht : 0 < t) :
    Matrix.IsStrictlyPosDefKernel (gaussianKernel t (E := V)) := by
  rw [Matrix.isStrictlyPosDefKernel_iff]; refine ⟨gaussianKernel_symm t, fun N x hx c hc ↦ ?_⟩
  let W : Submodule ℝ V := Submodule.span ℝ (Set.range x)
  have : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ (Set.finite_range x)
  let xW : Fin (N + 1) → W := fun j ↦ ⟨x j, Submodule.subset_span ⟨j, rfl⟩⟩
  have hpos := (Matrix.isStrictlyCPD_iff.mp (isStrictlyCPD_bot_gaussianKernel (V := W) ht)).2 N
    xW (fun i j hij ↦ hx (congrArg Subtype.val hij)) c hc (by simp)
  rwa [show (∑ j, ∑ k, c j * c k * gaussianKernel t (x j) (x k)) =
      ∑ j, ∑ k, c j * c k * gaussianKernel t (xW j) (xW k) from
    Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by
      have hnorm : ‖xW j - xW k‖ = ‖x j - x k‖ := rfl
      rw [gaussianKernel_def, gaussianKernel_def, hnorm]]

/-- The Matérn-$C^0$ (exponential / Matérn-$1/2$) radial profile $\phi_{C^0, c}(r) = e^{-c r}$. -/
noncomputable def maternC0Profile (c r : ℝ) : ℝ := Real.exp (-(c * r))

theorem maternC0Profile_def (c r : ℝ) : maternC0Profile c r = Real.exp (-(c * r)) := by rfl

@[simp, grind =] theorem maternC0Profile_zero_right (c : ℝ) : maternC0Profile c 0 = 1 := by
  simp [maternC0Profile]

@[simp, grind =] theorem maternC0Profile_zero_left (r : ℝ) : maternC0Profile 0 r = 1 := by
  simp [maternC0Profile]

/-- Continuity of `maternC0Profile c` on $\mathbb{R}$. -/
theorem continuous_maternC0Profile (c : ℝ) : Continuous (maternC0Profile c) := by
  rw [show maternC0Profile c = fun r ↦ Real.exp (-(c * r)) by rfl]; fun_prop

/-- The Matérn-$C^2$ (Matérn-$3/2$) radial profile $\phi_{C^2, c}(r) = (1 + c r) e^{-c r}$. -/
noncomputable def maternC2Profile (c r : ℝ) : ℝ := (1 + c * r) * Real.exp (-(c * r))

theorem maternC2Profile_def (c r : ℝ) :
    maternC2Profile c r = (1 + c * r) * Real.exp (-(c * r)) := by rfl

@[simp, grind =] theorem maternC2Profile_zero_right (c : ℝ) : maternC2Profile c 0 = 1 := by
  simp [maternC2Profile]

@[simp, grind =] theorem maternC2Profile_zero_left (r : ℝ) : maternC2Profile 0 r = 1 := by
  simp [maternC2Profile]

/-- Continuity of `maternC2Profile c` on $\mathbb{R}$. -/
theorem continuous_maternC2Profile (c : ℝ) : Continuous (maternC2Profile c) := by
  rw [show maternC2Profile c = fun r ↦ (1 + c * r) * Real.exp (-(c * r)) by rfl]; fun_prop

section SeminormedKernels
variable {E : Type*} [SeminormedAddCommGroup E]

/-- The Matérn-$C^0$ radial kernel $K_{C^0, c}(x, z) = \exp(-c \|x - z\|)$. -/
noncomputable def maternC0Kernel (c : ℝ) (x z : E) : ℝ := maternC0Profile c ‖x - z‖

theorem maternC0Kernel_def (c : ℝ) (x z : E) :
    maternC0Kernel c x z = maternC0Profile c ‖x - z‖ := by rfl

/-- Symmetry of `maternC0Kernel`. -/
theorem maternC0Kernel_symm (c : ℝ) (x z : E) : maternC0Kernel c x z = maternC0Kernel c z x := by
  rw [maternC0Kernel_def, maternC0Kernel_def, norm_sub_rev]

@[simp, grind =] theorem maternC0Kernel_self (c : ℝ) (x : E) : maternC0Kernel c x x = 1 := by
  simp [maternC0Kernel_def]

/-- Joint continuity of `maternC0Kernel c` on $E \times E$. -/
theorem continuous_maternC0Kernel (c : ℝ) :
    Continuous (fun p : E × E ↦ maternC0Kernel c p.1 p.2) :=
  (continuous_maternC0Profile c).comp (continuous_fst.sub continuous_snd).norm

/-- The Matérn-$C^2$ radial kernel $K_{C^2, c}(x, z) = (1 + c \|x - z\|) \exp(-c \|x - z\|)$. -/
noncomputable def maternC2Kernel (c : ℝ) (x z : E) : ℝ := maternC2Profile c ‖x - z‖

theorem maternC2Kernel_def (c : ℝ) (x z : E) :
    maternC2Kernel c x z = maternC2Profile c ‖x - z‖ := by rfl

/-- Symmetry of `maternC2Kernel`. -/
theorem maternC2Kernel_symm (c : ℝ) (x z : E) : maternC2Kernel c x z = maternC2Kernel c z x := by
  rw [maternC2Kernel_def, maternC2Kernel_def, norm_sub_rev]

@[simp, grind =] theorem maternC2Kernel_self (c : ℝ) (x : E) : maternC2Kernel c x x = 1 := by
  simp [maternC2Kernel_def]

/-- Joint continuity of `maternC2Kernel c` on $E \times E$. -/
theorem continuous_maternC2Kernel (c : ℝ) :
    Continuous (fun p : E × E ↦ maternC2Kernel c p.1 p.2) :=
  (continuous_maternC2Profile c).comp (continuous_fst.sub continuous_snd).norm
end SeminormedKernels

section InnerProductMatern
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private lemma isStrictlyPosDefKernel_of_gaussianScaleMixture {K : V → V → ℝ}
    (hsymm : ∀ x z, K x z = K z x) {α c : ℝ} (hα : 0 < α) (hc : 0 < c) {φ : ℝ → ℝ}
    (hφ_cont : ContinuousOn φ (Ioi 0)) (hφ_int : IntegrableOn φ (Ioi 0))
    (hφ_pos : ∀ t ∈ Ioi (0 : ℝ), 0 < φ t)
    (hrep : ∀ x z : V, K x z =
      α * ∫ t in Ioi (0 : ℝ), φ t * gaussianKernel (c ^ 2 / (4 * t ^ 2)) x z) :
    Matrix.IsStrictlyPosDefKernel K := by
  rw [Matrix.isStrictlyPosDefKernel_iff]; refine ⟨hsymm, fun N x hx w hw ↦ ?_⟩
  let g : Fin (N + 1) → Fin (N + 1) → ℝ → ℝ := fun j k t ↦
    w j * w k * (φ t * gaussianKernel (c ^ 2 / (4 * t ^ 2)) (x j) (x k))
  have hg_int : ∀ j k, IntegrableOn (g j k) (Ioi 0) := fun j k ↦ by
    have hgk_cont : ContinuousOn
        (fun t : ℝ ↦ gaussianKernel (c ^ 2 / (4 * t ^ 2)) (x j) (x k)) (Ioi 0) := fun t ht ↦ by
      rw [show (fun s : ℝ ↦ gaussianKernel (c ^ 2 / (4 * s ^ 2)) (x j) (x k)) =
        fun s : ℝ ↦ Real.exp (-(c ^ 2 / (4 * s ^ 2)) * ‖x j - x k‖ ^ 2) by
        ext s; rw [gaussianKernel_def]]
      exact (Real.continuous_exp.continuousAt.comp
        (((continuousAt_const.div (continuousAt_const.mul (continuousAt_id.pow 2))
          (mul_ne_zero four_ne_zero (pow_ne_zero 2 (ne_of_gt ht)))).neg).mul
          continuousAt_const)).continuousWithinAt
    refine (hφ_int.const_mul |w j * w k|).mono'
      ((continuousOn_const.mul (hφ_cont.mul hgk_cont)).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hφt : 0 ≤ φ t := (hφ_pos t ht).le
    have hgk_le : gaussianKernel (c ^ 2 / (4 * t ^ 2)) (x j) (x k) ≤ 1 := by
      rw [gaussianKernel_def]
      exact Real.exp_le_one_iff.mpr
        (by linarith [show 0 ≤ (c ^ 2 / (4 * t ^ 2)) * ‖x j - x k‖ ^ 2 by positivity])
    have hgk_nn : 0 ≤ gaussianKernel (c ^ 2 / (4 * t ^ 2)) (x j) (x k) := by
      rw [gaussianKernel_def]; exact (Real.exp_pos _).le
    rw [Real.norm_eq_abs, show |g j k t| =
        |w j * w k| * (φ t * gaussianKernel (c ^ 2 / (4 * t ^ 2)) (x j) (x k)) by
      simp only [g, abs_mul, abs_of_nonneg hφt, abs_of_nonneg hgk_nn]]
    calc |w j * w k| * (φ t * gaussianKernel (c ^ 2 / (4 * t ^ 2)) (x j) (x k))
        ≤ |w j * w k| * (φ t * 1) := by gcongr
      _ = |w j * w k| * φ t := by ring
  let F : ℝ → ℝ := fun t ↦ ∑ j, ∑ k, g j k t
  have hF_int : IntegrableOn F (Ioi 0) :=
    integrable_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hg_int j k
  have hquad : (∑ j, ∑ k, w j * w k * K (x j) (x k)) = α * ∫ t in Ioi (0 : ℝ), F t := by
    calc ∑ j, ∑ k, w j * w k * K (x j) (x k)
        = ∑ j, ∑ k, α * ∫ t in Ioi (0 : ℝ), g j k t :=
          Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by
            rw [hrep (x j) (x k), show g j k = fun t ↦ (w j * w k) *
              (φ t * gaussianKernel (c ^ 2 / (4 * t ^ 2)) (x j) (x k)) from rfl,
              integral_const_mul]; ring
      _ = α * ∑ j, ∑ k, ∫ t in Ioi (0 : ℝ), g j k t := by simp_rw [← Finset.mul_sum]
      _ = α * ∑ j, ∫ t in Ioi (0 : ℝ), ∑ k, g j k t :=
          congrArg _ (Finset.sum_congr rfl fun j _ ↦
            (integral_finsetSum _ fun k _ ↦ hg_int j k).symm)
      _ = α * ∫ t in Ioi (0 : ℝ), F t :=
          congrArg _ (integral_finsetSum _ fun j _ ↦
            integrable_finsetSum _ fun k _ ↦ hg_int j k).symm
  rw [hquad]; refine mul_pos hα ?_
  have hF_pos : ∀ t ∈ Ioi (0 : ℝ), 0 < F t := fun t (ht : 0 < t) ↦ by
    have hgauss_pos := (Matrix.isStrictlyPosDefKernel_iff.mp
      (isStrictlyPosDefKernel_gaussianKernel (V := V) (t := c ^ 2 / (4 * t ^ 2))
        (by positivity))).2 N x hx w hw
    rw [show F t = φ t * ∑ j, ∑ k, w j * w k * gaussianKernel (c ^ 2 / (4 * t ^ 2)) (x j) (x k) by
      simp only [F, g, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring]
    exact mul_pos (hφ_pos t ht) hgauss_pos
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ (hF_pos t ht).le) hF_int]
  exact (by simp [Real.volume_Ioo] : (0 : ENNReal) < volume (Ioo (1 : ℝ) 2)).trans_le
    (measure_mono fun t ht ↦ ⟨(hF_pos t (lt_trans zero_lt_one ht.1)).ne',
      lt_trans zero_lt_one ht.1⟩)

/-- **Strict positive definiteness of `maternC0Kernel`** for $c > 0$. -/
theorem isStrictlyPosDefKernel_maternC0Kernel {c : ℝ} (hc : 0 < c) :
    Matrix.IsStrictlyPosDefKernel (maternC0Kernel c (E := V)) := by
  refine isStrictlyPosDefKernel_of_gaussianScaleMixture (maternC0Kernel_symm c)
    (α := 2 / Real.sqrt Real.pi) (c := c) (φ := fun t ↦ Real.exp (-t ^ 2)) (by positivity) hc
    (by fun_prop) (by simpa using (integrableOn_Ioi_exp_neg_mul_sq_iff (b := 1)).mpr one_pos)
    (fun _ _ ↦ Real.exp_pos _) fun x z ↦ ?_
  rw [maternC0Kernel_def, maternC0Profile_def,
    MeasureTheory.rexp_neg_mul_eq_integral hc.le (norm_nonneg (x - z))]
  exact congrArg _ (setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by
    rw [gaussianKernel_def, neg_mul])

/-- **Strict positive definiteness of `maternC2Kernel`** for $c > 0$. -/
theorem isStrictlyPosDefKernel_maternC2Kernel {c : ℝ} (hc : 0 < c) :
    Matrix.IsStrictlyPosDefKernel (maternC2Kernel c (E := V)) := by
  refine isStrictlyPosDefKernel_of_gaussianScaleMixture (maternC2Kernel_symm c)
    (α := 4 / Real.sqrt Real.pi) (c := c) (φ := fun t ↦ t ^ 2 * Real.exp (-t ^ 2)) (by positivity)
    hc (by fun_prop) MeasureTheory.integrableOn_sq_mul_exp_neg_sq
    (fun t (ht : 0 < t) ↦ mul_pos (sq_pos_of_pos ht) (Real.exp_pos _)) fun x z ↦ ?_
  rw [maternC2Kernel_def, maternC2Profile_def,
    MeasureTheory.one_add_mul_rexp_neg_mul_eq_integral hc.le (norm_nonneg (x - z))]
  exact congrArg _ (setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by
    rw [gaussianKernel_def, neg_mul])

/-- Positive semidefiniteness of `maternC0Kernel c` for $c \ge 0$. -/
theorem posSemidef_maternC0Kernel {c : ℝ} (hc : 0 ≤ c) :
    Matrix.PosSemidef (maternC0Kernel c (E := V)) := by
  rw [show maternC0Kernel c (E := V) = fun x z : V ↦ Real.exp (-(c * ‖x - z‖)) by rfl]
  exact Matrix.posSemidef_rexp_neg_mul_norm hc

/-- Positive semidefiniteness of `maternC2Kernel c` for $c \ge 0$. -/
theorem posSemidef_maternC2Kernel {c : ℝ} (hc : 0 ≤ c) :
    Matrix.PosSemidef (maternC2Kernel c (E := V)) := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · rw [show maternC2Kernel 0 (E := V) = maternC0Kernel 0 (E := V) by
      ext x z; simp [maternC2Kernel_def, maternC0Kernel_def]]
    exact posSemidef_maternC0Kernel le_rfl
  · exact (isStrictlyPosDefKernel_maternC2Kernel hc_pos).posSemidef

private lemma hasFDerivAt_norm_of_ne_zero {w : V} (hw : w ≠ 0) :
    HasFDerivAt (fun v : V ↦ ‖v‖) (‖w‖⁻¹ • innerSL ℝ w) w := by
  have hnorm : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
  have hsqrt := (Real.hasDerivAt_sqrt (pow_ne_zero 2 hnorm)).comp_hasFDerivAt w
    (hasStrictFDerivAt_norm_sq w).hasFDerivAt
  change HasFDerivAt (fun v : V ↦ Real.sqrt (‖v‖ ^ 2)) _ w at hsqrt
  rw [show (fun v : V ↦ Real.sqrt (‖v‖ ^ 2)) = fun v : V ↦ ‖v‖ by
    ext v; exact Real.sqrt_sq (norm_nonneg v), Real.sqrt_sq (norm_nonneg w)] at hsqrt
  refine hsqrt.congr_fderiv ?_
  ext u; simp only [smul_apply, two_smul, add_apply, smul_eq_mul]; field_simp [hnorm]; ring

private lemma hasFDerivAt_maternC2_radial (c : ℝ) (w : V) :
    HasFDerivAt (fun v : V ↦ maternC2Profile c ‖v‖)
      (-(c ^ 2 * Real.exp (-(c * ‖w‖))) • innerSL ℝ w) w := by
  have hψ_all : ∀ r : ℝ, HasDerivAt (maternC2Profile c)
      (-c ^ 2 * r * Real.exp (-(c * r))) r := fun r ↦ by
    have hd := hasDerivAt_affine_mul_exp 1 c (-c) r
    rw [show (fun y : ℝ ↦ (1 + c * y) * Real.exp (-c * y)) = maternC2Profile c by
      ext y; rw [maternC2Profile_def, neg_mul]] at hd
    exact hd.congr_deriv (by rw [show -c * r = -(c * r) by ring]; ring)
  by_cases hw : w = 0
  · subst hw; simp only [norm_zero, mul_zero, neg_zero, Real.exp_zero, mul_one, map_zero, smul_zero]
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    have hψ0 : HasDerivAt (maternC2Profile c) 0 0 := (hψ_all 0).congr_deriv (by ring)
    have ho := hψ0.hasFDerivAt.isLittleO.comp_tendsto (continuous_norm.tendsto' (0 : V) 0 norm_zero)
    simpa using (ho.congr' (Eventually.of_forall fun _ ↦ by simp)
      (Eventually.of_forall fun _ ↦ by simp) :
        (fun h : V ↦ maternC2Profile c ‖h‖ - 1) =o[𝓝 0] (fun h : V ↦ ‖h‖)).of_norm_right
  · have hnorm : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
    refine ((hψ_all ‖w‖).comp_hasFDerivAt w (hasFDerivAt_norm_of_ne_zero hw)).congr_fderiv ?_
    ext u; simp only [smul_apply, smul_eq_mul]; field_simp [hnorm]

private lemma norm_smulRight_le_mul (A B : V →L[ℝ] ℝ) : ‖A.smulRight B‖ ≤ ‖A‖ * ‖B‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
  simp only [smulRight_apply, norm_smul, Real.norm_eq_abs]
  calc |A u| * ‖B‖ ≤ (‖A‖ * ‖u‖) * ‖B‖ := by gcongr; exact A.le_opNorm u
    _ = ‖A‖ * ‖B‖ * ‖u‖ := by ring

private lemma contDiff_one_exp_mul_innerSL (c : ℝ) :
    ContDiff ℝ 1 (fun w : V ↦ Real.exp (-(c * ‖w‖)) • innerSL ℝ w) := by
  let L₀ : V →L[ℝ] (V →L[ℝ] ℝ) := innerSL ℝ (E := V)
  let H : V → (V →L[ℝ] ℝ) := fun w ↦ Real.exp (-(c * ‖w‖)) • L₀ w
  let DH : V → (V →L[ℝ] (V →L[ℝ] ℝ)) := fun w ↦
    Real.exp (-(c * ‖w‖)) • L₀ - ((c * Real.exp (-(c * ‖w‖)) * ‖w‖⁻¹) • L₀ w).smulRight (L₀ w)
  have hH_deriv : ∀ w : V, HasFDerivAt H (DH w) w := fun w ↦ by
    by_cases hw : w = 0
    · subst hw; rw [show DH 0 = L₀ by simp [DH, L₀], hasFDerivAt_iff_isLittleO_nhds_zero,
        Asymptotics.isLittleO_iff]; intro ε hε
      have hcont : Continuous (fun v : V ↦ Real.exp (-(c * ‖v‖)) - 1) := by fun_prop
      have htend : Tendsto (fun v : V ↦ Real.exp (-(c * ‖v‖)) - 1) (𝓝 0) (𝓝 0) := by
        simpa using hcont.tendsto 0
      filter_upwards [Metric.tendsto_nhds.mp htend ε hε] with h hh
      simp only [H, zero_add, norm_zero, mul_zero, neg_zero, Real.exp_zero, map_zero, smul_zero,
        sub_zero]
      rw [show Real.exp (-(c * ‖h‖)) • L₀ h - L₀ h = (Real.exp (-(c * ‖h‖)) - 1) • L₀ h by
        rw [sub_smul, one_smul], norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (by simpa [Real.dist_eq] using hh.le) (innerSL_apply_norm ℝ h).le
        (norm_nonneg _) hε.le
    · have h1d : HasDerivAt (fun r : ℝ ↦ Real.exp (-(c * r)))
          (-c * Real.exp (-(c * ‖w‖))) ‖w‖ := by
        simpa [neg_mul] using hasDerivAt_exp_const_mul (-c) ‖w‖
      have hexp : HasFDerivAt (fun v : V ↦ Real.exp (-(c * ‖v‖)))
          (-(c * Real.exp (-(c * ‖w‖)) * ‖w‖⁻¹) • L₀ w) w := by
        refine (h1d.comp_hasFDerivAt w (hasFDerivAt_norm_of_ne_zero hw)).congr_fderiv ?_
        ext u; simp only [L₀, smul_apply, smul_eq_mul]; ring
      refine (hexp.smul (L₀.hasFDerivAt (x := w))).congr_fderiv ?_
      ext u v; simp only [DH, sub_apply, add_apply, smul_apply, smulRight_apply, smul_eq_mul]; ring
  have hDH_cont : Continuous DH := by
    let T : V → (V →L[ℝ] (V →L[ℝ] ℝ)) := fun v ↦
      ((c * Real.exp (-(c * ‖v‖)) * ‖v‖⁻¹) • L₀ v).smulRight (L₀ v)
    refine ((by fun_prop : Continuous fun v : V ↦ Real.exp (-(c * ‖v‖))).smul
      continuous_const).sub (continuous_iff_continuousAt.mpr fun w ↦ ?_)
    change ContinuousAt T w; by_cases hw : w = 0
    · subst hw; rw [ContinuousAt, show T 0 = 0 by simp [T]]
      refine squeeze_zero_norm (a := fun v : V ↦ |c| * Real.exp (-(c * ‖v‖)) * ‖v‖) (fun v ↦ ?_) ?_
      · calc ‖T v‖ ≤ ‖(c * Real.exp (-(c * ‖v‖)) * ‖v‖⁻¹) • L₀ v‖ * ‖L₀ v‖ :=
              norm_smulRight_le_mul _ _
          _ = |c| * Real.exp (-(c * ‖v‖)) * ‖v‖⁻¹ * ‖v‖ * ‖v‖ := by
              rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
                abs_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
                show ‖L₀ v‖ = ‖v‖ from innerSL_apply_norm ℝ v, mul_assoc]
          _ ≤ |c| * Real.exp (-(c * ‖v‖)) * ‖v‖ := by by_cases hv : ‖v‖ = 0 <;> simp [hv, mul_assoc]
      · have hc0 : Continuous (fun v : V ↦ |c| * Real.exp (-(c * ‖v‖)) * ‖v‖) := by fun_prop
        simpa using hc0.tendsto 0
    · have hscalar : ContinuousAt (fun v : V ↦ c * Real.exp (-(c * ‖v‖)) * ‖v‖⁻¹) w :=
        ((by fun_prop : Continuous fun v : V ↦ c * Real.exp (-(c * ‖v‖))).continuousAt).mul
          (continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr hw))
      exact (ContinuousLinearMap.smulRightL ℝ ℝ ℝ V (V →L[ℝ] ℝ)).isBoundedBilinearMap
        |>.continuous.continuousAt.comp
          ((hscalar.smul L₀.continuous.continuousAt).prodMk L₀.continuous.continuousAt)
  exact contDiff_one_iff_fderiv.mpr
    ⟨fun w ↦ (hH_deriv w).differentiableAt, (funext fun w ↦ (hH_deriv w).fderiv) ▸ hDH_cont⟩

/-- **Global $C^2$ regularity of the Matérn-$C^2$ kernel** on any real inner-product space $V$. -/
theorem contDiff_maternC2Kernel (c : ℝ) :
    ContDiff ℝ 2 (fun p : V × V ↦ maternC2Kernel c p.1 p.2) := by
  let G : V → ℝ := fun w ↦ maternC2Profile c ‖w‖
  have hG : ContDiff ℝ 2 G := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_fderiv]
    refine ⟨fun w ↦ (hasFDerivAt_maternC2_radial c w).differentiableAt, by simp, ?_⟩
    rw [show fderiv ℝ G = (-c ^ 2 : ℝ) • fun w : V ↦ Real.exp (-(c * ‖w‖)) • innerSL ℝ w by
      ext w u; rw [(hasFDerivAt_maternC2_radial c w).fderiv]; simp [smul_smul]]
    exact (contDiff_one_exp_mul_innerSL (V := V) c).const_smul (-c ^ 2)
  exact hG.comp (contDiff_fst.sub contDiff_snd)
end InnerProductMatern

section SharpnessWitnesses
/-- **Sharpness of $C^0$ regularity for `maternC0Kernel`**: on $\mathbb{R}$, for $c > 0$,
`x ↦ maternC0Kernel c x 0` is not differentiable at $x = 0$. -/
theorem not_differentiableAt_maternC0Kernel_diag {c : ℝ} (hc : 0 < c) :
    ¬ DifferentiableAt ℝ (fun x : ℝ ↦ maternC0Kernel c x 0) 0 := by
  intro hd
  have hpos_eq : EqOn (fun x : ℝ ↦ maternC0Kernel c x 0)
      (fun x : ℝ ↦ Real.exp (-c * x)) (Ici 0) := fun x (hx : 0 ≤ x) ↦ by
    simp [maternC0Kernel_def, maternC0Profile_def, abs_of_nonneg hx, neg_mul]
  have hneg_eq : EqOn (fun x : ℝ ↦ maternC0Kernel c x 0)
      (fun x : ℝ ↦ Real.exp (c * x)) (Iic 0) := fun x (hx : x ≤ 0) ↦ by
    simp [maternC0Kernel_def, maternC0Profile_def, abs_of_nonpos hx]
  have hd_pos : HasDerivWithinAt (fun x : ℝ ↦ maternC0Kernel c x 0) (-c) (Ici 0) 0 :=
    ((hasDerivAt_exp_const_mul (-c) 0).congr_deriv (by simp)).hasDerivWithinAt.congr
      hpos_eq (hpos_eq self_mem_Ici)
  have hd_neg : HasDerivWithinAt (fun x : ℝ ↦ maternC0Kernel c x 0) c (Iic 0) 0 :=
    ((hasDerivAt_exp_const_mul c 0).congr_deriv (by simp)).hasDerivWithinAt.congr
      hneg_eq (hneg_eq self_mem_Iic)
  linarith [(hd.hasDerivAt.hasDerivWithinAt (s := Ici 0)).derivWithin (uniqueDiffWithinAt_Ici 0),
    hd_pos.derivWithin (uniqueDiffWithinAt_Ici 0),
    (hd.hasDerivAt.hasDerivWithinAt (s := Iic 0)).derivWithin (uniqueDiffWithinAt_Iic 0),
    hd_neg.derivWithin (uniqueDiffWithinAt_Iic 0)]

private lemma eqOn_deriv_of_isOpen {U : Set ℝ} (hU : IsOpen U) {f₁ f₂ : ℝ → ℝ} (h : EqOn f₁ f₂ U) :
    EqOn (deriv f₁) (deriv f₂) U :=
  fun _ hx ↦ Filter.EventuallyEq.deriv_eq (Filter.eventuallyEq_of_mem (hU.mem_nhds hx) h)

private lemma deriv_three_maternBranch (a : ℝ) :
    deriv (deriv (deriv fun x : ℝ ↦ (1 + a * x) * Real.exp (-a * x))) =
      fun x ↦ (2 * a ^ 3 - a ^ 4 * x) * Real.exp (-a * x) := by
  have hd1 : deriv (fun x : ℝ ↦ (1 + a * x) * Real.exp (-a * x)) =
      fun x ↦ (0 + (-a ^ 2) * x) * Real.exp (-a * x) :=
    funext fun x ↦ ((hasDerivAt_affine_mul_exp 1 a (-a) x).congr_deriv (by ring)).deriv
  have hd2 : deriv (deriv fun x : ℝ ↦ (1 + a * x) * Real.exp (-a * x)) =
      fun x ↦ (-a ^ 2 + a ^ 3 * x) * Real.exp (-a * x) :=
    hd1 ▸ funext fun x ↦ ((hasDerivAt_affine_mul_exp 0 (-a ^ 2) (-a) x).congr_deriv (by ring)).deriv
  exact hd2 ▸ funext fun x ↦
    ((hasDerivAt_affine_mul_exp (-a ^ 2) (a ^ 3) (-a) x).congr_deriv (by ring)).deriv

/-- **Sharpness of $C^2$ regularity for `maternC2Kernel`**: on $\mathbb{R}$, for $c > 0$,
`x ↦ maternC2Kernel c x 0` does not belong to $C^3(\mathbb{R}, \mathbb{R})$. -/
theorem not_contDiff_three_maternC2Kernel_diag {c : ℝ} (hc : 0 < c) :
    ¬ ContDiff ℝ 3 (fun x : ℝ ↦ maternC2Kernel c x 0) := by
  let g : ℝ → ℝ := fun x ↦ maternC2Kernel c x 0; intro hg
  have hcont3 : Continuous (deriv (deriv (deriv g))) := by
    simpa [iteratedDeriv_succ, iteratedDeriv_zero] using hg.continuous_iteratedDeriv 3 le_rfl
  let b : ℝ → ℝ → ℝ := fun a x ↦ (1 + a * x) * Real.exp (-a * x)
  have heq_pos : EqOn g (b c) (Ioi 0) := fun x (hx : 0 < x) ↦ by
    simp [g, b, maternC2Kernel_def, maternC2Profile_def, abs_of_pos hx, neg_mul]
  have heq_neg : EqOn g (b (-c)) (Iio 0) := fun x (hx : x < 0) ↦ by
    simp [g, b, maternC2Kernel_def, maternC2Profile_def, abs_of_neg hx]
  have hd3_pos_eq := eqOn_deriv_of_isOpen isOpen_Ioi
    (eqOn_deriv_of_isOpen isOpen_Ioi (eqOn_deriv_of_isOpen isOpen_Ioi heq_pos))
  have hd3_neg_eq := eqOn_deriv_of_isOpen isOpen_Iio
    (eqOn_deriv_of_isOpen isOpen_Iio (eqOn_deriv_of_isOpen isOpen_Iio heq_neg))
  have htend_R : Tendsto (deriv (deriv (deriv g))) (𝓝[>] 0) (𝓝 (2 * c ^ 3)) := by
    have hcR : Continuous (fun x : ℝ ↦ (2 * c ^ 3 - c ^ 4 * x) * Real.exp (-c * x)) := by fun_prop
    have hw := hcR.continuousWithinAt (s := Ioi 0) (x := 0); rw [ContinuousWithinAt] at hw
    exact (deriv_three_maternBranch c ▸ by simpa using hw :
      Tendsto (deriv (deriv (deriv (b c)))) _ _).congr'
        (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun _ hx ↦ (hd3_pos_eq hx).symm)
  have htend_L : Tendsto (deriv (deriv (deriv g))) (𝓝[<] 0) (𝓝 (-2 * c ^ 3)) := by
    have hcL : Continuous
        (fun x : ℝ ↦ (2 * (-c) ^ 3 - (-c) ^ 4 * x) * Real.exp (-(-c) * x)) := by fun_prop
    have hw := hcL.continuousWithinAt (s := Iio 0) (x := 0); rw [ContinuousWithinAt] at hw
    have hw' : Tendsto (deriv (deriv (deriv (b (-c))))) (𝓝[<] 0) (𝓝 (-2 * c ^ 3)) := by
      rw [deriv_three_maternBranch (-c)]; convert hw using 2; simp; ring
    exact hw'.congr'
      (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun _ hx ↦ (hd3_neg_eq hx).symm)
  linarith [tendsto_nhds_unique hcont3.continuousWithinAt htend_R,
    tendsto_nhds_unique hcont3.continuousWithinAt htend_L, pow_pos hc 3]
end SharpnessWitnesses
end RadialBasis

/-! ### 4. Native-Space Collocation Interpolation, Power Function, and Norm Identities -/

namespace RKHS

section CollocationMatrix
variable {Ω ι : Type*} (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [RKHS ℝ H Ω ℝ]

/-- Every finite nodal subspace `nodalSubspace H x` is finite-dimensional. -/
instance instFiniteDimensionalNodalSubspace [Finite ι] (x : ι → Ω) :
    FiniteDimensional ℝ (nodalSubspace H x) := by
  rw [nodalSubspace_def]; exact FiniteDimensional.span_of_finite ℝ (Set.finite_range _)

private lemma inner_kerFun_one_eq (a b : Ω) :
    ⟪RKHS.kerFun H a 1, RKHS.kerFun H b 1⟫_ℝ = RKHS.kernel H b a 1 := by simp

private lemma kernel_one_symm (a b : Ω) : RKHS.kernel H a b 1 = RKHS.kernel H b a 1 := by
  simpa [inner_kerFun_one_eq] using (RKHS.kerFun_inner a (1 : ℝ) (RKHS.kerFun H b 1)).symm

private lemma posSemidef_kernel_one : Matrix.PosSemidef (fun a b : Ω ↦ RKHS.kernel H a b 1) := by
  refine ⟨Matrix.IsHermitian.ext fun a b ↦ by simp [kernel_one_symm H b a], fun v ↦ ?_⟩
  rw [show (v.sum fun a va ↦ v.sum fun b vb ↦ star va * RKHS.kernel H a b 1 * vb) =
      ‖v.sum fun a va ↦ va • RKHS.kerFun H a 1‖ ^ 2 by
    rw [← real_inner_self_eq_norm_sq]
    simp only [Finsupp.sum, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
      inner_kerFun_one_eq, star_trivial]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
      linarith [congrArg (fun r ↦ v a * v b * r) (kernel_one_symm H a b)]]
  exact sq_nonneg _

/-- The native-space collocation Gram matrix $K_X = (K(x_i, x_j))_{i, j \in \iota}$ of `H`. -/
noncomputable def collocationMatrix (x : ι → Ω) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ RKHS.kernel H (x i) (x j) 1

theorem collocationMatrix_def (x : ι → Ω) :
    collocationMatrix H x = Matrix.of fun i j ↦ RKHS.kernel H (x i) (x j) 1 := by rfl

@[simp, grind =] theorem collocationMatrix_apply (x : ι → Ω) (i j : ι) :
    collocationMatrix H x i j = RKHS.kernel H (x i) (x j) 1 := by rfl

/-- Symmetry of `RKHS.collocationMatrix H x`. -/
theorem isSymm_collocationMatrix (x : ι → Ω) : (collocationMatrix H x).IsSymm :=
  Matrix.IsSymm.ext fun i j ↦ kernel_one_symm H (x j) (x i)

/-- Positive semidefiniteness of `RKHS.collocationMatrix H x`. -/
theorem posSemidef_collocationMatrix (x : ι → Ω) : (collocationMatrix H x).PosSemidef :=
  (posSemidef_kernel_one H).submatrix x

/-- PositiveDef of `collocationMatrix H x` for injective `x` when `kernel` is SPD. -/
theorem posDef_collocationMatrix_of_isStrictlyPosDefKernel
    (hK : Matrix.IsStrictlyPosDefKernel (fun a b : Ω ↦ RKHS.kernel H a b 1))
    {x : ι → Ω} (hx : Function.Injective x) : (collocationMatrix H x).PosDef :=
  hK.posDef_of_injective hx
end CollocationMatrix

section PowerFunctionStarProjection
variable {Ω ι : Type*} [Fintype ι] (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [RKHS ℝ H Ω ℝ]

/-- Distance representation of `powerFunction H x z` via `(nodalSubspace H x).starProjection`. -/
theorem powerFunction_eq_norm_sub_starProjection (x : ι → Ω) (z : Ω) :
    powerFunction H x z =
      ‖RKHS.kerFun H z 1 - (nodalSubspace H x).starProjection (RKHS.kerFun H z 1)‖ := by
  rw [powerFunction_def, Submodule.starProjection_minimal, iInf]
  congr 1; ext r; simp only [mem_range]
  refine ⟨fun ⟨u, hu⟩ ↦ ⟨⟨∑ j, u j • RKHS.kerFun H (x j) 1, (nodalSubspace H x).sum_mem fun j _ ↦
    (nodalSubspace H x).smul_mem _ (kerFun_mem_nodalSubspace x j)⟩, hu⟩, fun ⟨⟨_, hw⟩, hr⟩ ↦ ?_⟩
  rw [nodalSubspace_def, Submodule.mem_span_range_iff_exists_fun] at hw; obtain ⟨u, rfl⟩ := hw
  exact ⟨u, hr⟩

/-- **Strict positivity of `powerFunction` off `Set.range x`** for strictly PD kernels. -/
theorem powerFunction_pos_of_notMem_range
    (hK_spd : Matrix.IsStrictlyPosDefKernel (fun a b : Ω ↦ RKHS.kernel H a b 1))
    {x : ι → Ω} (hx : Function.Injective x) {z : Ω} (hz : z ∉ Set.range x) :
    0 < powerFunction H x z := by
  refine lt_of_le_of_ne (powerFunction_nonneg x z) fun hzero ↦ ?_
  have hnorm0 : ‖RKHS.kerFun H z 1 - (nodalSubspace H x).starProjection (RKHS.kerFun H z 1)‖ = 0 :=
    (powerFunction_eq_norm_sub_starProjection H x z).symm.trans hzero.symm
  have hmem : RKHS.kerFun H z 1 ∈ nodalSubspace H x :=
    sub_eq_zero.mp (norm_eq_zero.mp hnorm0) ▸ Submodule.coe_mem _
  rw [nodalSubspace_def, Submodule.mem_span_range_iff_exists_fun] at hmem; obtain ⟨u, hu⟩ := hmem
  let x' : Option ι → Ω := fun o ↦ o.elim z x
  have hx' : Function.Injective x' := fun a b hij ↦ by
    cases a <;> cases b
    · rfl
    · exact (hz ⟨_, hij.symm⟩).elim
    · exact (hz ⟨_, hij⟩).elim
    · exact congrArg some (hx hij)
  let w : Option ι → ℝ := fun o ↦ o.elim 1 (-u)
  have hw : w ≠ 0 := fun h0 ↦ one_ne_zero (congrFun h0 none)
  have hsq : ‖∑ a : Option ι, w a • RKHS.kerFun H (x' a) 1‖ ^ 2 = 0 := by
    simp [x', w, Fintype.sum_option, ← hu]
  rw [← real_inner_self_eq_norm_sq] at hsq
  simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
    inner_kerFun_one_eq] at hsq
  have hquad0 : star w ⬝ᵥ ((Matrix.of fun a b : Option ι ↦ RKHS.kernel H (x' a) (x' b) 1) *ᵥ w) =
      0 := by
    rw [← hsq]; simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, star_trivial,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
      linarith [congrArg (fun r ↦ w a * w b * r) (kernel_one_symm H (x' a) (x' b))]
  linarith [(Matrix.posDef_iff_dotProduct_mulVec.mp (hK_spd.posDef_of_injective hx')).2 hw]
end PowerFunctionStarProjection

section KernelInterpolant
variable {Ω ι : Type*} [Fintype ι] [DecidableEq ι] (H : Type*) [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Ω ℝ]

/-- Nodal expansion coefficient vector $c = K_X^{-1} y$ for native-space kernel interpolation. -/
noncomputable def interpCoeffs (x : ι → Ω) (y : ι → ℝ) : ι → ℝ := (collocationMatrix H x)⁻¹ *ᵥ y

theorem interpCoeffs_def (x : ι → Ω) (y : ι → ℝ) :
    interpCoeffs H x y = (collocationMatrix H x)⁻¹ *ᵥ y := by rfl

/-- The native-space kernel interpolant $s_{X, y} = \sum_{i \in \iota} c_i k_{x_i}$. -/
noncomputable def kernelInterpolant (x : ι → Ω) (y : ι → ℝ) : H :=
  ∑ i, interpCoeffs H x y i • RKHS.kerFun H (x i) 1

theorem kernelInterpolant_def (x : ι → Ω) (y : ι → ℝ) :
    kernelInterpolant H x y = ∑ i, interpCoeffs H x y i • RKHS.kerFun H (x i) 1 := by rfl

/-- Every native-space kernel interpolant belongs to `nodalSubspace H x`. -/
theorem kernelInterpolant_mem_nodalSubspace (x : ι → Ω) (y : ι → ℝ) :
    kernelInterpolant H x y ∈ nodalSubspace H x :=
  (nodalSubspace H x).sum_mem fun i _ ↦
    (nodalSubspace H x).smul_mem _ (kerFun_mem_nodalSubspace x i)

/-- Dot-product formula for point evaluation of `kernelInterpolant H x y` at `z : Ω`. -/
theorem kernelInterpolant_apply_eq_dotProduct (x : ι → Ω) (y : ι → ℝ) (z : Ω) :
    kernelInterpolant H x y z =
      dotProduct (fun i ↦ RKHS.kernel H z (x i) 1) ((collocationMatrix H x)⁻¹ *ᵥ y) := by
  simp only [kernelInterpolant_def, interpCoeffs_def, dotProduct]
  rw [← RKHS.eval_apply z, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [RKHS.kerFun_apply, mul_comm]

/-- Symmetric cardinal-function dot-product formula $s(z) = y^\top (K_X^{-1} k_X(z))$. -/
theorem kernelInterpolant_apply_eq_dotProduct_symm (x : ι → Ω) (y : ι → ℝ) (z : Ω) :
    kernelInterpolant H x y z =
      dotProduct y ((collocationMatrix H x)⁻¹ *ᵥ fun i ↦ RKHS.kernel H (x i) z 1) := by
  rw [kernelInterpolant_apply_eq_dotProduct,
    show (fun i ↦ RKHS.kernel H z (x i) 1) = fun i ↦ RKHS.kernel H (x i) z 1 from
      funext fun i ↦ kernel_one_symm H z (x i),
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_nonsing_inv,
    (isSymm_collocationMatrix H x).eq, dotProduct_comm]

section PosDefCollocation
variable {H} {x : ι → Ω} (hK : (collocationMatrix H x).PosDef)
include hK

/-- When `(collocationMatrix H x).PosDef`, `collocationMatrix H x *ᵥ interpCoeffs H x y = y`. -/
theorem collocationMatrix_mulVec_interpCoeffs (y : ι → ℝ) :
    collocationMatrix H x *ᵥ interpCoeffs H x y = y := by
  rw [interpCoeffs_def, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hK.isUnit), Matrix.one_mulVec]

/-- Unique solvability `collocationMatrix H x *ᵥ c = y ↔ c = interpCoeffs H x y`. -/
theorem collocationMatrix_mulVec_eq_iff (c y : ι → ℝ) :
    collocationMatrix H x *ᵥ c = y ↔ c = interpCoeffs H x y := by
  refine ⟨fun hc ↦ ?_, fun hc ↦ hc ▸ collocationMatrix_mulVec_interpCoeffs hK y⟩
  rw [interpCoeffs_def, ← hc, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hK.isUnit), Matrix.one_mulVec]

/-- Nodal exactness `kernelInterpolant H x y (x j) = y j`. -/
theorem kernelInterpolant_apply_node (y : ι → ℝ) (j : ι) :
    kernelInterpolant H x y (x j) = y j := by
  rw [kernelInterpolant_apply_eq_dotProduct, ← interpCoeffs_def]
  exact congrFun (collocationMatrix_mulVec_interpCoeffs hK y) j

/-- `kernelInterpolant H x (fun i ↦ f (x i)) = (nodalSubspace H x).starProjection f`. -/
theorem kernelInterpolant_eq_starProjection (f : H) :
    kernelInterpolant H x (fun i ↦ f (x i)) = (nodalSubspace H x).starProjection f :=
  (Submodule.eq_starProjection_of_mem_of_inner_eq_zero (kernelInterpolant_mem_nodalSubspace H x _)
    fun _ hw ↦ inner_sub_eq_zero_of_mem_nodalSubspace
      (kernelInterpolant_apply_node hK (fun i ↦ f (x i))) hw).symm

/-- Orthogonal-projection characterization via `Submodule.orthogonalProjectionOnto`. -/
theorem kernelInterpolant_eq_orthogonalProjection (f : H) :
    kernelInterpolant H x (fun i ↦ f (x i)) =
      ((nodalSubspace H x).orthogonalProjectionOnto f : H) :=
  kernelInterpolant_eq_starProjection hK f

/-- Explicit representation of `powerFunction H x z` via the kernel interpolant of $k_z$. -/
theorem powerFunction_eq_norm_sub_kernelInterpolant (z : Ω) :
    powerFunction H x z =
      ‖RKHS.kerFun H z 1 - kernelInterpolant H x (fun i ↦ RKHS.kernel H (x i) z 1)‖ := by
  rw [powerFunction_eq_norm_sub_starProjection H x z,
    ← kernelInterpolant_eq_starProjection hK (RKHS.kerFun H z 1)]
  simp only [RKHS.kerFun_apply]

/-- Exact quadratic native-norm identity $\|s_{X, y}\|_{\mathcal{H}}^2 = y^\top K_X^{-1} y$. -/
theorem norm_kernelInterpolant_sq (y : ι → ℝ) :
    ‖kernelInterpolant H x y‖ ^ 2 = dotProduct y ((collocationMatrix H x)⁻¹ *ᵥ y) := by
  trans dotProduct (interpCoeffs H x y) (collocationMatrix H x *ᵥ interpCoeffs H x y)
  · rw [← real_inner_self_eq_norm_sq, kernelInterpolant_def]
    simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
      inner_kerFun_one_eq, dotProduct, Matrix.mulVec, collocationMatrix_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      linarith [congrArg (fun r ↦ interpCoeffs H x y i * interpCoeffs H x y j * r)
        (kernel_one_symm H (x i) (x j))]
  · rw [collocationMatrix_mulVec_interpCoeffs hK y, dotProduct_comm, interpCoeffs_def]

/-- Exact native-norm formula $\|s_{X, y}\|_{\mathcal{H}} = \sqrt{y^\top K_X^{-1} y}$. -/
theorem norm_kernelInterpolant (y : ι → ℝ) :
    ‖kernelInterpolant H x y‖ = Real.sqrt (dotProduct y ((collocationMatrix H x)⁻¹ *ᵥ y)) := by
  rw [← norm_kernelInterpolant_sq hK y, Real.sqrt_sq (norm_nonneg _)]

/-- Pythagorean residual-norm identity
$\|f - s_{f, X}\|_{\mathcal{H}}^2 = \|f\|_{\mathcal{H}}^2 - f|_X^\top K_X^{-1} f|_X$. -/
theorem norm_sub_kernelInterpolant_sq (f : H) :
    ‖f - kernelInterpolant H x (fun i ↦ f (x i))‖ ^ 2 =
      ‖f‖ ^ 2 - dotProduct (fun i ↦ f (x i)) ((collocationMatrix H x)⁻¹ *ᵥ fun i ↦ f (x i)) := by
  have hpyth := norm_sq_eq_add_norm_sub_sq_of_interpolates
    (kernelInterpolant_mem_nodalSubspace H x (fun i ↦ f (x i)))
    (kernelInterpolant_apply_node hK (fun i ↦ f (x i)))
  rw [norm_kernelInterpolant_sq hK (fun i ↦ f (x i))] at hpyth; linarith
end PosDefCollocation
end KernelInterpolant
end RKHS

/-! ### 5. Bijective Pullback Isometry of Kolmogorov Native Spaces -/

namespace Matrix.PosSemidef

/-- Pulling back a positive-semidefinite scalar kernel `K : Ψ → Ψ → ℝ` along `e : Ω ≃ Ψ`. -/
theorem compEquiv {Ω Ψ : Type*} {K : Ψ → Ψ → ℝ} (hk : Matrix.PosSemidef K) (e : Ω ≃ Ψ) :
    Matrix.PosSemidef (fun a b : Ω ↦ K (e a) (e b)) := hk.submatrix e

section Pullback
variable {Ω Ψ : Type*} {K : Ψ → Ψ → ℝ} (hk : Matrix.PosSemidef K) (e : Ω ≃ Ψ)
private lemma inner_pullback_feature (y₁ y₂ : Ψ) :
    ⟪(hk.compEquiv e).kolmogorovFeature (e.symm y₁),
      (hk.compEquiv e).kolmogorovFeature (e.symm y₂)⟫_ℝ = K y₁ y₂ := by
  rw [(hk.compEquiv e).inner_kolmogorovFeature]; simp

private lemma dense_pullback_feature :
    (Submodule.span ℝ
      (Set.range fun y : Ψ ↦ (hk.compEquiv e).kolmogorovFeature (e.symm y))).topologicalClosure =
        ⊤ := by
  change (Submodule.span ℝ
    (Set.range ((hk.compEquiv e).kolmogorovFeature ∘ e.symm))).topologicalClosure = ⊤
  rw [e.symm.surjective.range_comp (hk.compEquiv e).kolmogorovFeature]
  exact (hk.compEquiv e).kolmogorovFeature_dense

/-- **Bijective pullback linear isometry equivalence** between `hk.KolmogorovSpace` and
`(hk.compEquiv e).KolmogorovSpace`. -/
noncomputable def kolmogorovPullbackEquiv :
    hk.KolmogorovSpace ≃ₗᵢ[ℝ] (hk.compEquiv e).KolmogorovSpace :=
  hk.kolmogorovEquiv (fun y ↦ (hk.compEquiv e).kolmogorovFeature (e.symm y))
    (inner_pullback_feature hk e) (dense_pullback_feature hk e)

@[simp, grind =] theorem kolmogorovPullbackEquiv_feature_symm (y : Ψ) :
    hk.kolmogorovPullbackEquiv e (hk.kolmogorovFeature y) =
      (hk.compEquiv e).kolmogorovFeature (e.symm y) := hk.kolmogorovEquiv_apply _ _ _ y

/-- `kolmogorovPullbackEquiv` transports `hk.kolmogorovFeature (e a)` to
`(hk.compEquiv e).kolmogorovFeature a`. -/
@[grind =] theorem kolmogorovPullbackEquiv_feature (a : Ω) :
    hk.kolmogorovPullbackEquiv e (hk.kolmogorovFeature (e a)) =
      (hk.compEquiv e).kolmogorovFeature a := by
  rw [kolmogorovPullbackEquiv_feature_symm, e.symm_apply_apply]

@[simp, grind =] theorem kolmogorovPullbackEquiv_symm_feature (a : Ω) :
    (hk.kolmogorovPullbackEquiv e).symm ((hk.compEquiv e).kolmogorovFeature a) =
      hk.kolmogorovFeature (e a) :=
  (hk.kolmogorovPullbackEquiv e).symm_apply_eq.mpr (kolmogorovPullbackEquiv_feature hk e a).symm

/-- Pointwise evaluation compatibility `((hk.kolmogorovPullbackEquiv e g) a) = g (e a)`. -/
theorem kolmogorovPullbackEquiv_apply (g : hk.KolmogorovSpace) (a : Ω) :
    let : RKHS ℝ hk.KolmogorovSpace Ψ ℝ := hk.rkhs
    let : RKHS ℝ (hk.compEquiv e).KolmogorovSpace Ω ℝ := (hk.compEquiv e).rkhs
    (hk.kolmogorovPullbackEquiv e g) a = g (e a) := by
  intro _ _; rw [(hk.compEquiv e).rkhs_apply, hk.rkhs_apply,
    ← kolmogorovPullbackEquiv_feature hk e a, LinearIsometryEquiv.inner_map_map]

/-- Pointwise evaluation compatibility of `(kolmogorovPullbackEquiv e).symm`. -/
theorem kolmogorovPullbackEquiv_symm_apply (f : (hk.compEquiv e).KolmogorovSpace) (y : Ψ) :
    let : RKHS ℝ hk.KolmogorovSpace Ψ ℝ := hk.rkhs
    let : RKHS ℝ (hk.compEquiv e).KolmogorovSpace Ω ℝ := (hk.compEquiv e).rkhs
    ((hk.kolmogorovPullbackEquiv e).symm f) y = f (e.symm y) := by
  intro _ _; simpa using (kolmogorovPullbackEquiv_apply hk e
    ((hk.kolmogorovPullbackEquiv e).symm f) (e.symm y)).symm

/-- Collocation matrix invariance under pullback along `e : Ω ≃ Ψ`. -/
theorem collocationMatrix_compEquiv {ι : Type*} (x : ι → Ω) :
    let : RKHS ℝ hk.KolmogorovSpace Ψ ℝ := hk.rkhs
    let : RKHS ℝ (hk.compEquiv e).KolmogorovSpace Ω ℝ := (hk.compEquiv e).rkhs
    RKHS.collocationMatrix (hk.compEquiv e).KolmogorovSpace x =
      RKHS.collocationMatrix hk.KolmogorovSpace (e ∘ x) := by
  intro _ _; ext i j; simp

/-- Nodal coefficient vector invariance under pullback along `e : Ω ≃ Ψ`. -/
theorem interpCoeffs_compEquiv {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → Ω) (y : ι → ℝ) :
    let : RKHS ℝ hk.KolmogorovSpace Ψ ℝ := hk.rkhs
    let : RKHS ℝ (hk.compEquiv e).KolmogorovSpace Ω ℝ := (hk.compEquiv e).rkhs
    RKHS.interpCoeffs (hk.compEquiv e).KolmogorovSpace x y =
      RKHS.interpCoeffs hk.KolmogorovSpace (e ∘ x) y := by
  intro _ _; rw [RKHS.interpCoeffs_def, RKHS.interpCoeffs_def, collocationMatrix_compEquiv hk e x]

/-- Transport of `RKHS.kernelInterpolant` across `kolmogorovPullbackEquiv`. -/
theorem kolmogorovPullbackEquiv_kernelInterpolant {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → Ω) (y : ι → ℝ) :
    let : RKHS ℝ hk.KolmogorovSpace Ψ ℝ := hk.rkhs
    let : RKHS ℝ (hk.compEquiv e).KolmogorovSpace Ω ℝ := (hk.compEquiv e).rkhs
    hk.kolmogorovPullbackEquiv e (RKHS.kernelInterpolant hk.KolmogorovSpace (e ∘ x) y) =
      RKHS.kernelInterpolant (hk.compEquiv e).KolmogorovSpace x y := by
  intro _ _; rw [RKHS.kernelInterpolant_def, RKHS.kernelInterpolant_def, map_sum,
    interpCoeffs_compEquiv hk e x y]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [map_smul, Function.comp_apply, hk.rkhs_kerFun_one, kolmogorovPullbackEquiv_feature,
      (hk.compEquiv e).rkhs_kerFun_one]

/-- Transport of `RKHS.powerFunction` across `e : Ω ≃ Ψ`. -/
theorem powerFunction_compEquiv {ι : Type*} [Fintype ι] (x : ι → Ω) (z : Ω) :
    let : RKHS ℝ hk.KolmogorovSpace Ψ ℝ := hk.rkhs
    let : RKHS ℝ (hk.compEquiv e).KolmogorovSpace Ω ℝ := (hk.compEquiv e).rkhs
    RKHS.powerFunction (hk.compEquiv e).KolmogorovSpace x z =
      RKHS.powerFunction hk.KolmogorovSpace (e ∘ x) (e z) := by
  intro _ _; rw [RKHS.powerFunction_def, RKHS.powerFunction_def]
  congr 1; ext r; simp only [Set.mem_range]
  refine ⟨fun ⟨u, hu⟩ ↦ ⟨u, ?_⟩, fun ⟨u, hu⟩ ↦ ⟨u, ?_⟩⟩ <;>
  · rw [← hu]
    have hmap : hk.kolmogorovPullbackEquiv e
        (RKHS.kerFun hk.KolmogorovSpace (e z) 1 -
          ∑ j, u j • RKHS.kerFun hk.KolmogorovSpace (e (x j)) 1) =
        RKHS.kerFun (hk.compEquiv e).KolmogorovSpace z 1 -
          ∑ j, u j • RKHS.kerFun (hk.compEquiv e).KolmogorovSpace (x j) 1 := by
      rw [map_sub, map_sum, hk.rkhs_kerFun_one, kolmogorovPullbackEquiv_feature,
        (hk.compEquiv e).rkhs_kerFun_one]
      exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ by
        rw [map_smul, hk.rkhs_kerFun_one, kolmogorovPullbackEquiv_feature,
          (hk.compEquiv e).rkhs_kerFun_one])
    have hnorm := (hk.kolmogorovPullbackEquiv e).norm_map
      (RKHS.kerFun hk.KolmogorovSpace (e z) 1 -
        ∑ j, u j • RKHS.kerFun hk.KolmogorovSpace (e (x j)) 1)
    rw [hmap] at hnorm; first | exact hnorm.symm | exact hnorm
end Pullback

/-- `kolmogorovPullbackEquiv` along `Equiv.refl` is `LinearIsometryEquiv.refl`. -/
@[simp] theorem kolmogorovPullbackEquiv_refl {Ψ : Type*} {K : Ψ → Ψ → ℝ}
    (hk : Matrix.PosSemidef K) :
    hk.kolmogorovPullbackEquiv (Equiv.refl Ψ) = LinearIsometryEquiv.refl ℝ hk.KolmogorovSpace := by
  apply LinearIsometryEquiv.toLinearIsometry_injective
  exact (hk.kolmogorovIsometry_unique hk.kolmogorovFeature hk.inner_kolmogorovFeature
    (hk.kolmogorovPullbackEquiv (Equiv.refl Ψ)).toLinearIsometry
    fun y ↦ kolmogorovPullbackEquiv_feature hk (Equiv.refl Ψ) y).trans
    (hk.kolmogorovIsometry_unique hk.kolmogorovFeature hk.inner_kolmogorovFeature
      (LinearIsometryEquiv.refl ℝ hk.KolmogorovSpace).toLinearIsometry fun _ ↦ rfl).symm

/-- Functoriality of `kolmogorovPullbackEquiv` with respect to composition of equivalences. -/
theorem kolmogorovPullbackEquiv_trans {Ξ Ω Ψ : Type*} {K : Ψ → Ψ → ℝ}
    (hk : Matrix.PosSemidef K) (e₁ : Ξ ≃ Ω) (e₂ : Ω ≃ Ψ) :
    (hk.kolmogorovPullbackEquiv e₂).trans ((hk.compEquiv e₂).kolmogorovPullbackEquiv e₁) =
      hk.kolmogorovPullbackEquiv (e₁.trans e₂) := by
  apply LinearIsometryEquiv.toLinearIsometry_injective
  let φ : Ψ → (hk.compEquiv (e₁.trans e₂)).KolmogorovSpace :=
    fun y ↦ (hk.compEquiv (e₁.trans e₂)).kolmogorovFeature ((e₁.trans e₂).symm y)
  exact (hk.kolmogorovIsometry_unique φ (inner_pullback_feature hk (e₁.trans e₂))
    ((hk.kolmogorovPullbackEquiv e₂).trans
      ((hk.compEquiv e₂).kolmogorovPullbackEquiv e₁)).toLinearIsometry fun y ↦ by
      change (hk.compEquiv e₂).kolmogorovPullbackEquiv e₁
        (hk.kolmogorovPullbackEquiv e₂ (hk.kolmogorovFeature y)) = φ y; simp [φ]).trans
    (hk.kolmogorovIsometry_unique φ (inner_pullback_feature hk (e₁.trans e₂))
      (hk.kolmogorovPullbackEquiv (e₁.trans e₂)).toLinearIsometry
      fun y ↦ kolmogorovPullbackEquiv_feature_symm hk (e₁.trans e₂) y).symm
end Matrix.PosSemidef
