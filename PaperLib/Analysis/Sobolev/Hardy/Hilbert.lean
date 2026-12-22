module

public import PaperLib.Analysis.Sobolev.Hardy.Radial
public import TauCeti.Analysis.Sobolev.W1p.Zero

import Mathlib.Analysis.Calculus.FDeriv.Pow
import PaperLib.Analysis.Sobolev.Hardy.Operator
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.Operator.Multiplication

/-!
# Exact `L²` Ground-State Remainder Identity for the Hardy Inequality

This module proves the regularized test-function radial identity and the exact `L²` ground-state
remainder identity on `W^{1,2}_0(Ω, μ)` in dimension `n ≥ 3`:
`∫_Ω ‖∇u‖² - ((n - 2)/2)² ∫_Ω (u / ‖· - x₀‖)² = ∫_Ω ‖∇u + ((n - 2)/2 · u / ‖· - x₀‖²)(· - x₀)‖²`.

## Main declarations

* `TauCeti.reg_hilbert_remainder_testFunction`:
  regularized `L²` radial identity on smooth compactly supported test functions `φ ∈ 𝓓(Ω, ℝ)`.
* `TauCeti.W1p.integral_norm_gradient_sq_sub_eq_remainder`:
  exact `L²` ground-state remainder identity on `W^{1,2}_0(Ω, μ)` for `3 ≤ finrank ℝ E`.
-/

public section

noncomputable section

namespace TauCeti

open Filter MeasureTheory Module Set TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace Topology

/-! ### Exact `L²` ground-state remainder identity -/

section HilbertRemainder

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
    {Omega : Opens E}

private theorem bdd_mulLp (g : E → ℝ →L[ℝ] E) (hg : Continuous g) {M : ℝ} (hM : ∀ x, ‖g x‖ ≤ M) :
    ∃ T : Lp ℝ 2 (mu.restrict Omega) →L[ℝ] Lp E 2 (mu.restrict Omega),
      ∀ v : Lp ℝ 2 (mu.restrict Omega), T v =ᵐ[mu.restrict Omega] fun x ↦ g x (v x) := by
  let G : BoundedContinuousFunction E (ℝ →L[ℝ] E) :=
    BoundedContinuousFunction.mkOfBound ⟨g, hg⟩ (2 * max M 0) fun x y ↦ by
      calc dist (g x) (g y) ≤ ‖g x‖ + ‖g y‖ := dist_le_norm_add_norm _ _
        _ ≤ M + M := add_le_add (hM x) (hM y)
        _ ≤ max M 0 + max M 0 := add_le_add (le_max_left _ _) (le_max_left _ _)
        _ = 2 * max M 0 := by ring
  exact ⟨G.mulLp (mu.restrict Omega) 2 ENNReal.ofNat_ne_top, fun v ↦
    G.coeFn_mulLp ENNReal.ofNat_ne_top v⟩

private theorem continuous_integral_sq_mul_bdd {h : E → ℝ} (hh : Continuous h) {M : ℝ}
    (hM : ∀ x, 0 ≤ h x ∧ h x ≤ M) :
    Continuous (fun v : Lp ℝ 2 (mu.restrict Omega) ↦ ∫ x in Omega, h x * v x ^ 2 ∂mu) := by
  have hsqrt_cont : Continuous (fun x ↦ √(h x)) := hh.sqrt
  let g : E → ℝ →L[ℝ] ℝ := fun x ↦ √(h x) • ContinuousLinearMap.id ℝ ℝ
  have hg : Continuous g := hsqrt_cont.smul continuous_const
  let G : BoundedContinuousFunction E (ℝ →L[ℝ] ℝ) :=
    BoundedContinuousFunction.mkOfBound ⟨g, hg⟩ (2 * √(max M 0)) fun x y ↦ by
      have hg_le (z : E) : ‖g z‖ ≤ √(max M 0) := by
        dsimp [g]; rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        calc √(h z) * ‖ContinuousLinearMap.id ℝ ℝ‖ ≤ √(h z) * 1 :=
              mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (Real.sqrt_nonneg _)
          _ ≤ √(max M 0) := by
              rw [mul_one]; exact Real.sqrt_le_sqrt ((hM z).2.trans (le_max_left _ _))
      have hgx := hg_le x
      have hgy := hg_le y
      calc dist (g x) (g y) ≤ ‖g x‖ + ‖g y‖ := dist_le_norm_add_norm _ _
        _ ≤ √(max M 0) + √(max M 0) := add_le_add hgx hgy
        _ = 2 * √(max M 0) := by ring
  let T := G.mulLp (mu.restrict Omega) 2 ENNReal.ofNat_ne_top
  have heq (v : Lp ℝ 2 (mu.restrict Omega)) :
      (∫ x in Omega, h x * v x ^ 2 ∂mu) = ‖T v‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq (T v)]; refine integral_congr_ae ?_
    filter_upwards [G.coeFn_mulLp ENNReal.ofNat_ne_top v] with x hx
    dsimp [T] at hx ⊢; rw [hx]; change h x * v x ^ 2 = ‖√(h x) * v x‖ ^ 2
    rw [Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (hM x).1]
  simp_rw [heq]
  exact T.continuous.norm.pow 2

/-- Regularized `L²` radial identity on embedded smooth compactly supported test functions. -/
theorem reg_hilbert_remainder_testFunction (x₀ : E) {ε : ℝ} (hε : 0 < ε) (phi : 𝓓(Omega, ℝ)) :
    ∫ x in Omega, ‖∇ (phi : E → ℝ) x +
        (((finrank ℝ E : ℝ) - 2) / 2 * (phi : E → ℝ) x) • regRadialField x₀ 2 ε x‖ ^ 2 ∂mu =
      (∫ x in Omega, ‖∇ (phi : E → ℝ) x‖ ^ 2 ∂mu) -
        (((finrank ℝ E : ℝ) - 2) / 2) ^ 2 *
          ∫ x in Omega, ‖x - x₀‖ ^ 2 / (‖x - x₀‖ ^ 2 + ε ^ 2) ^ 2 * (phi : E → ℝ) x ^ 2 ∂mu -
        (finrank ℝ E : ℝ) * ((finrank ℝ E : ℝ) - 2) / 2 * ε ^ 2 *
          ∫ x in Omega, (phi : E → ℝ) x ^ 2 / (‖x - x₀‖ ^ 2 + ε ^ 2) ^ 2 ∂mu := by
  set n := (finrank ℝ E : ℝ); set Z := regRadialField x₀ 2 ε
  have hZ : ContDiff ℝ (⊤ : ℕ∞) Z := contDiff_regRadialField hε.ne'
  have hZ1 : ContDiff ℝ 1 Z := hZ.of_le (by simp)
  have hφ : ContDiff ℝ (⊤ : ℕ∞) (phi : E → ℝ) := phi.contDiff
  have hφ1 : ContDiff ℝ 1 (phi : E → ℝ) := hφ.of_le (by simp)
  have hgrad_cont : Continuous (∇ (phi : E → ℝ)) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hφ1.continuous_fderiv one_ne_zero)
  have hgrad_supp : Function.support (∇ (phi : E → ℝ)) ⊆ Omega :=
    support_gradient_testFunction_subset phi
  have hφ2c : HasCompactSupport (fun x ↦ (phi : E → ℝ) x ^ 2) :=
    phi.hasCompactSupport.comp_left (zero_pow two_ne_zero)
  let W : E → E := fun x ↦ ((phi : E → ℝ) x ^ 2) • Z x
  have hW : ContDiff ℝ 1 W := (hφ1.pow 2).smul hZ1
  have hWc : HasCompactSupport W := hφ2c.smul_right
  have hzero := integral_trace_fderiv_eq_zero (mu := mu) hW hWc
  have hleib (x : E) :
      LinearMap.trace ℝ E (fderiv ℝ W x : E →ₗ[ℝ] E) =
        (phi : E → ℝ) x ^ 2 * LinearMap.trace ℝ E (fderiv ℝ Z x : E →ₗ[ℝ] E) +
          2 * (phi : E → ℝ) x * ⟪∇ (phi : E → ℝ) x, Z x⟫_ℝ := by
    have hdφ2 : HasFDerivAt (fun y ↦ (phi : E → ℝ) y ^ 2)
        ((2 * (phi : E → ℝ) x) • fderiv ℝ (phi : E → ℝ) x) x := by
      refine (hφ1.differentiable one_ne_zero x |>.hasFDerivAt.pow 2).congr_fderiv ?_
      ext v
      simp only [smul_apply, Nat.add_one_sub_one, pow_one, nsmul_eq_mul, Nat.cast_ofNat,
        smul_eq_mul]
    rw [show W = fun y ↦ ((phi : E → ℝ) y ^ 2) • Z y from rfl,
      trace_fderiv_smul hdφ2.differentiableAt (hZ1.differentiable one_ne_zero x), hdφ2.fderiv]
    simp only [smul_apply, smul_eq_mul, ← toDual_gradient, InnerProductSpace.toDual_apply_apply]
  simp_rw [hleib] at hzero
  have htrZ_c : Continuous (fun x ↦ LinearMap.trace ℝ E (fderiv ℝ Z x : E →ₗ[ℝ] E)) := by
    simpa [Function.comp_def] using
      (traceCLM ℝ E).continuous.comp (hZ1.continuous_fderiv one_ne_zero)
  have hint_div : Integrable (fun x ↦
      (phi : E → ℝ) x ^ 2 * LinearMap.trace ℝ E (fderiv ℝ Z x : E →ₗ[ℝ] E)) mu :=
    ((hφ.continuous.pow 2).mul htrZ_c).integrable_of_hasCompactSupport hφ2c.mul_right
  have hint_ip : Integrable (fun x ↦ 2 * (phi : E → ℝ) x * ⟪∇ (phi : E → ℝ) x, Z x⟫_ℝ) mu :=
    ((continuous_const.mul hφ.continuous).mul
      (hgrad_cont.inner hZ.continuous)).integrable_of_hasCompactSupport
      (.of_support_subset_isCompact phi.hasCompactSupport fun x hx ↦ by
        by_contra hnx
        exact hx (by simp [image_eq_zero_of_notMem_tsupport hnx]))
  rw [integral_add hint_div hint_ip] at hzero
  have hset_eq {f : E → ℝ} (hvan : ∀ x ∉ (Omega : Set E), f x = 0) :
      ∫ x in Omega, f x ∂mu = ∫ x, f x ∂mu :=
    setIntegral_eq_integral_of_forall_compl_eq_zero hvan
  have hdiv_pt (x : E) :
      LinearMap.trace ℝ E (fderiv ℝ Z x : E →ₗ[ℝ] E) =
        (n - 2) * (‖x - x₀‖ ^ 2 / (‖x - x₀‖ ^ 2 + ε ^ 2) ^ 2) +
          n * ε ^ 2 / (‖x - x₀‖ ^ 2 + ε ^ 2) ^ 2 := by
    have hs : 0 < ‖x - x₀‖ ^ 2 + ε ^ 2 := by positivity
    dsimp only [Z]; rw [trace_fderiv_regRadialField x₀ 2 hε.ne' x, regRadialWeight_apply]
    have hp1 : (‖x - x₀‖ ^ 2 + ε ^ 2) ^ ((-2 : ℝ) / 2) =
        (‖x - x₀‖ ^ 2 + ε ^ 2) / (‖x - x₀‖ ^ 2 + ε ^ 2) ^ 2 := by
      have hexp : (-2 : ℝ) / 2 = -1 := by norm_num
      rw [hexp, Real.rpow_neg_one]; field_simp
    have hp2 : (‖x - x₀‖ ^ 2 + ε ^ 2) ^ ((-2 : ℝ) / 2 - 1) =
        ((‖x - x₀‖ ^ 2 + ε ^ 2) ^ 2)⁻¹ := by
      have hexp : (-2 : ℝ) / 2 - 1 = -(2 : ℕ) := by norm_num
      rw [hexp, Real.rpow_neg hs.le, Real.rpow_natCast]
    rw [hp1, hp2]; ring
  have hZ_norm_sq (x : E) : ‖Z x‖ ^ 2 = ‖x - x₀‖ ^ 2 / (‖x - x₀‖ ^ 2 + ε ^ 2) ^ 2 := by
    have hs : 0 < ‖x - x₀‖ ^ 2 + ε ^ 2 := by positivity
    dsimp only [Z]; rw [regRadialField_apply, regRadialWeight_apply]
    have hp1 : (‖x - x₀‖ ^ 2 + ε ^ 2) ^ ((-2 : ℝ) / 2) = (‖x - x₀‖ ^ 2 + ε ^ 2)⁻¹ := by
      have hexp : (-2 : ℝ) / 2 = -1 := by norm_num
      rw [hexp, Real.rpow_neg_one]
    rw [norm_smul, hp1, Real.norm_of_nonneg (inv_nonneg.2 hs.le)]; field_simp
  have hexpand (x : E) :
      ‖∇ (phi : E → ℝ) x + ((n - 2) / 2 * (phi : E → ℝ) x) • Z x‖ ^ 2 =
        ‖∇ (phi : E → ℝ) x‖ ^ 2 +
          ((n - 2) / 2) * (2 * (phi : E → ℝ) x * ⟪∇ (phi : E → ℝ) x, Z x⟫_ℝ) +
          ((n - 2) / 2) ^ 2 *
            (‖x - x₀‖ ^ 2 / (‖x - x₀‖ ^ 2 + ε ^ 2) ^ 2 * (phi : E → ℝ) x ^ 2) := by
    rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      hZ_norm_sq]
    ring
  have hq_cont : Continuous (fun x : E ↦ (‖x - x₀‖ ^ 2 + ε ^ 2) ^ 2) :=
    (((continuous_id.sub continuous_const).norm.pow 2).add continuous_const).pow 2
  have hq_ne (x : E) : (‖x - x₀‖ ^ 2 + ε ^ 2) ^ 2 ≠ 0 := by dsimp; positivity
  have hint_g2 : Integrable (fun x ↦ ‖∇ (phi : E → ℝ) x‖ ^ 2) mu :=
    (hgrad_cont.norm.pow 2).integrable_of_hasCompactSupport
      (.of_support_subset_isCompact (phi.hasCompactSupport.fderiv ℝ) fun x hx ↦ by
        by_contra hnx
        exact hx (by simp [gradient, image_eq_zero_of_notMem_tsupport hnx]))
  have hint_t1 : Integrable (fun x ↦
      ‖x - x₀‖ ^ 2 / (‖x - x₀‖ ^ 2 + ε ^ 2) ^ 2 * (phi : E → ℝ) x ^ 2) mu :=
    ((((continuous_id.sub continuous_const).norm.pow 2).div hq_cont hq_ne).mul
      (hφ.continuous.pow 2)).integrable_of_hasCompactSupport hφ2c.mul_left
  have hint_t2 : Integrable (fun x ↦ (phi : E → ℝ) x ^ 2 / (‖x - x₀‖ ^ 2 + ε ^ 2) ^ 2) mu :=
    ((hφ.continuous.pow 2).div hq_cont hq_ne).integrable_of_hasCompactSupport
      (.of_support_subset_isCompact phi.hasCompactSupport fun x hx ↦ by
        by_contra hnx; exact hx (by simp [image_eq_zero_of_notMem_tsupport hnx]))
  rw [hset_eq fun x hx ↦ by
        have h01 : (phi : E → ℝ) x = 0 :=
          image_eq_zero_of_notMem_tsupport fun hm ↦ hx (phi.tsupport_subset hm)
        have h02 : ∇ (phi : E → ℝ) x = 0 := Function.notMem_support.1 fun hm ↦ hx (hgrad_supp hm)
        simp [h01, h02],
      hset_eq fun x hx ↦ by
        have h02 : ∇ (phi : E → ℝ) x = 0 := Function.notMem_support.1 fun hm ↦ hx (hgrad_supp hm)
        simp [h02],
      hset_eq fun x hx ↦ by
        have h01 : (phi : E → ℝ) x = 0 :=
          image_eq_zero_of_notMem_tsupport fun hm ↦ hx (phi.tsupport_subset hm)
        simp [h01],
      hset_eq fun x hx ↦ by
        have h01 : (phi : E → ℝ) x = 0 :=
          image_eq_zero_of_notMem_tsupport fun hm ↦ hx (phi.tsupport_subset hm)
        simp [h01]]
  simp_rw [hexpand]
  rw [integral_add
        (f := fun x ↦ ‖∇ (phi : E → ℝ) x‖ ^ 2 +
          (n - 2) / 2 * (2 * (phi : E → ℝ) x * ⟪∇ (phi : E → ℝ) x, Z x⟫_ℝ))
        (g := fun x ↦ ((n - 2) / 2) ^ 2 *
          (‖x - x₀‖ ^ 2 / (‖x - x₀‖ ^ 2 + ε ^ 2) ^ 2 * (phi : E → ℝ) x ^ 2))
        (hint_g2.add (hint_ip.const_mul _)) (hint_t1.const_mul _),
      integral_add (f := fun x ↦ ‖∇ (phi : E → ℝ) x‖ ^ 2)
        (g := fun x ↦ (n - 2) / 2 * (2 * (phi : E → ℝ) x * ⟪∇ (phi : E → ℝ) x, Z x⟫_ℝ))
        hint_g2 (hint_ip.const_mul _),
      integral_const_mul, integral_const_mul]
  have hdiv_split :
      ∫ x, (phi : E → ℝ) x ^ 2 * LinearMap.trace ℝ E (fderiv ℝ Z x : E →ₗ[ℝ] E) ∂mu =
        (n - 2) * (∫ x, ‖x - x₀‖ ^ 2 / (‖x - x₀‖ ^ 2 + ε ^ 2) ^ 2 * (phi : E → ℝ) x ^ 2 ∂mu) +
          n * ε ^ 2 * ∫ x, (phi : E → ℝ) x ^ 2 / (‖x - x₀‖ ^ 2 + ε ^ 2) ^ 2 ∂mu := by
    have heq : (fun x ↦ (phi : E → ℝ) x ^ 2 * LinearMap.trace ℝ E (fderiv ℝ Z x : E →ₗ[ℝ] E)) =
        fun x ↦ (n - 2) * (‖x - x₀‖ ^ 2 / (‖x - x₀‖ ^ 2 + ε ^ 2) ^ 2 * (phi : E → ℝ) x ^ 2) +
          n * ε ^ 2 * ((phi : E → ℝ) x ^ 2 / (‖x - x₀‖ ^ 2 + ε ^ 2) ^ 2) := by
      ext x; rw [hdiv_pt x]; ring
    rw [heq, integral_add (hint_t1.const_mul _) (hint_t2.const_mul _), integral_const_mul,
      integral_const_mul]
  rw [hdiv_split] at hzero
  set I_g := ∫ x, ‖∇ (phi : E → ℝ) x‖ ^ 2 ∂mu
  set I_ip := ∫ x, 2 * (phi : E → ℝ) x * ⟪∇ (phi : E → ℝ) x, Z x⟫_ℝ ∂mu
  set I_1 := ∫ x, ‖x - x₀‖ ^ 2 / (‖x - x₀‖ ^ 2 + ε ^ 2) ^ 2 * (phi : E → ℝ) x ^ 2 ∂mu
  set I_2 := ∫ x, (phi : E → ℝ) x ^ 2 / (‖x - x₀‖ ^ 2 + ε ^ 2) ^ 2 ∂mu
  have hip_eq : I_ip = -((n - 2) * I_1 + n * ε ^ 2 * I_2) := eq_neg_of_add_eq_zero_right hzero
  rw [hip_eq]; ring

private theorem reg_hilbert_remainder_w1p0 (x₀ : E) {ε : ℝ} (hε : 0 < ε) {u : W1p mu Omega 2}
    (hu : u ∈ w1p0Submodule mu Omega 2) :
    ∫ x in Omega, ‖W1p.gradient u x +
        (((finrank ℝ E : ℝ) - 2) / 2 * W1p.value u x) • regRadialField x₀ 2 ε x‖ ^ 2 ∂mu =
      (∫ x in Omega, ‖W1p.gradient u x‖ ^ 2 ∂mu) -
        (((finrank ℝ E : ℝ) - 2) / 2) ^ 2 *
          ∫ x in Omega, ‖x - x₀‖ ^ 2 / (‖x - x₀‖ ^ 2 + ε ^ 2) ^ 2 * W1p.value u x ^ 2 ∂mu -
        (finrank ℝ E : ℝ) * ((finrank ℝ E : ℝ) - 2) / 2 * ε ^ 2 *
          ∫ x in Omega, W1p.value u x ^ 2 / (‖x - x₀‖ ^ 2 + ε ^ 2) ^ 2 ∂mu := by
  set n := (finrank ℝ E : ℝ); set α := (n - 2) / 2; set Z := regRadialField x₀ 2 ε
  have hZ_cont : Continuous Z := (contDiff_regRadialField hε.ne').continuous
  let g : E → ℝ →L[ℝ] E :=
    fun x ↦ ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (α • Z x)
  have hg_cont : Continuous g :=
    (ContinuousLinearMap.smulRightL ℝ ℝ ℝ ℝ E (ContinuousLinearMap.id ℝ ℝ)).continuous.comp
      (continuous_const.smul hZ_cont)
  have hg_bdd (x : E) : ‖g x‖ ≤ |α| * ε⁻¹ := by
    dsimp [g]; rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul, Real.norm_eq_abs]
    calc ‖ContinuousLinearMap.id ℝ ℝ‖ * (|α| * ‖Z x‖)
        ≤ 1 * (|α| * ‖Z x‖) :=
          mul_le_mul_of_nonneg_right ContinuousLinearMap.norm_id_le (by positivity)
      _ ≤ |α| * ε⁻¹ := by
          rw [one_mul]
          exact mul_le_mul_of_nonneg_left (norm_regRadialField_two_le x₀ hε x) (abs_nonneg _)
  obtain ⟨T_Z, hT_Z_ae⟩ := bdd_mulLp (mu := mu) (Omega := Omega) g hg_cont hg_bdd
  have hlhs_cont : Continuous (fun v : W1p mu Omega 2 ↦
      ∫ x in Omega, ‖W1p.gradient v x + (α * W1p.value v x) • Z x‖ ^ 2 ∂mu) := by
    let L : W1p mu Omega 2 →L[ℝ] Lp E 2 (mu.restrict Omega) := W1p.gradient + T_Z.comp W1p.value
    have heq (v : W1p mu Omega 2) :
        (∫ x in Omega, ‖W1p.gradient v x + (α * W1p.value v x) • Z x‖ ^ 2 ∂mu) = ‖L v‖ ^ 2 := by
      rw [← Lp.integral_norm_sq_eq_norm_sq (L v)]; refine integral_congr_ae ?_
      have hLv : L v = W1p.gradient v + T_Z (W1p.value v) := by
        simp [L]
      rw [hLv]
      filter_upwards [Lp.coeFn_add (W1p.gradient v) (T_Z (W1p.value v)), hT_Z_ae (W1p.value v)]
        with x hx1 hx2
      rw [hx1, Pi.add_apply, hx2]; dsimp [g]; rw [smul_smul, mul_comm]
    simp_rw [heq]
    exact L.continuous.norm.pow 2
  have hq_cont : Continuous (fun x : E ↦ (‖x - x₀‖ ^ 2 + ε ^ 2) ^ 2) :=
    (((continuous_id.sub continuous_const).norm.pow 2).add continuous_const).pow 2
  have hq_ne (x : E) : (‖x - x₀‖ ^ 2 + ε ^ 2) ^ 2 ≠ 0 := by dsimp; positivity
  have hc1 : Continuous (fun v : W1p mu Omega 2 ↦
      ∫ x in Omega, ‖x - x₀‖ ^ 2 / (‖x - x₀‖ ^ 2 + ε ^ 2) ^ 2 * W1p.value v x ^ 2 ∂mu) := by
    have h1 := continuous_integral_sq_mul_bdd (mu := mu) (Omega := Omega)
      (h := fun x ↦ ‖x - x₀‖ ^ 2 / (‖x - x₀‖ ^ 2 + ε ^ 2) ^ 2)
      (((continuous_id.sub continuous_const).norm.pow 2).div hq_cont hq_ne)
      (M := (ε ^ 2)⁻¹) fun x ↦ ⟨by positivity, by
        rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity)]
        nlinarith [sq_nonneg ‖x - x₀‖, sq_nonneg ε]⟩
    exact h1.comp (W1p.value (mu := mu) (Omega := Omega) (p := 2)).continuous
  have hc2 : Continuous (fun v : W1p mu Omega 2 ↦
      ∫ x in Omega, W1p.value v x ^ 2 / (‖x - x₀‖ ^ 2 + ε ^ 2) ^ 2 ∂mu) := by
    have h2 := continuous_integral_sq_mul_bdd (mu := mu) (Omega := Omega)
      (h := fun x ↦ ((‖x - x₀‖ ^ 2 + ε ^ 2) ^ 2)⁻¹) (hq_cont.inv₀ hq_ne)
      (M := (ε ^ 4)⁻¹) fun x ↦ ⟨by positivity, by
        refine inv_anti₀ (by positivity) ?_
        calc ε ^ 4 = (ε ^ 2) ^ 2 := by ring
          _ ≤ (‖x - x₀‖ ^ 2 + ε ^ 2) ^ 2 :=
              pow_le_pow_left₀ (by positivity) (by linarith [sq_nonneg ‖x - x₀‖]) 2⟩
    have heq_fn :
        (fun v : W1p mu Omega 2 ↦
          ∫ x in Omega, W1p.value v x ^ 2 / (‖x - x₀‖ ^ 2 + ε ^ 2) ^ 2 ∂mu) =
        fun v ↦ ∫ x in Omega, ((‖x - x₀‖ ^ 2 + ε ^ 2) ^ 2)⁻¹ * W1p.value v x ^ 2 ∂mu := by
      ext v; simp only [div_eq_inv_mul]
    rw [heq_fn]; exact h2.comp (W1p.value (mu := mu) (Omega := Omega) (p := 2)).continuous
  have hc_grad :
      Continuous (fun v : W1p mu Omega 2 ↦ ∫ x in Omega, ‖W1p.gradient v x‖ ^ 2 ∂mu) := by
    have heq_g : (fun v : W1p mu Omega 2 ↦ ∫ x in Omega, ‖W1p.gradient v x‖ ^ 2 ∂mu) =
        fun v ↦ ‖W1p.gradient v‖ ^ 2 := by
      ext v; simp [W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
    rw [heq_g]; exact (W1p.gradient (mu := mu) (Omega := Omega) (p := 2)).continuous.norm.pow 2
  have hrhs_cont : Continuous (fun v : W1p mu Omega 2 ↦
      (∫ x in Omega, ‖W1p.gradient v x‖ ^ 2 ∂mu) -
        α ^ 2 * (∫ x in Omega, ‖x - x₀‖ ^ 2 / (‖x - x₀‖ ^ 2 + ε ^ 2) ^ 2 * W1p.value v x ^ 2 ∂mu) -
        n * (n - 2) / 2 * ε ^ 2 *
          ∫ x in Omega, W1p.value v x ^ 2 / (‖x - x₀‖ ^ 2 + ε ^ 2) ^ 2 ∂mu) :=
    (hc_grad.sub (continuous_const.mul hc1)).sub (continuous_const.mul hc2)
  refine w1p0Submodule_subset_of_isClosed (isClosed_eq hlhs_cont hrhs_cont) (fun phi ↦ ?_) hu
  have hval := W1p.value_ofTestFunctionₗ_ae (mu := mu) (Omega := Omega) (p := 2) phi
  have hgrad : W1p.gradient (W1p.ofTestFunctionₗ mu Omega 2 phi) =ᵐ[mu.restrict Omega]
      ∇ (phi : E → ℝ) := by
    rw [W1p.gradient_ofTestFunctionₗ]; exact gradientTestFunctionLp_apply_ae (mu := mu) 2 phi
  have heq_lhs :
      ∫ x in Omega, ‖W1p.gradient (W1p.ofTestFunctionₗ mu Omega 2 phi) x +
          (α * W1p.value (W1p.ofTestFunctionₗ mu Omega 2 phi) x) • Z x‖ ^ 2 ∂mu =
        ∫ x in Omega, ‖∇ (phi : E → ℝ) x + (α * (phi : E → ℝ) x) • Z x‖ ^ 2 ∂mu :=
    integral_congr_ae (by filter_upwards [hval, hgrad] with x hv hg; rw [hv, hg])
  have heq_g :
      ∫ x in Omega, ‖W1p.gradient (W1p.ofTestFunctionₗ mu Omega 2 phi) x‖ ^ 2 ∂mu =
        ∫ x in Omega, ‖∇ (phi : E → ℝ) x‖ ^ 2 ∂mu :=
    integral_congr_ae (by filter_upwards [hgrad] with x hg; rw [hg])
  have heq_1 :
      ∫ x in Omega, ‖x - x₀‖ ^ 2 / (‖x - x₀‖ ^ 2 + ε ^ 2) ^ 2 *
          W1p.value (W1p.ofTestFunctionₗ mu Omega 2 phi) x ^ 2 ∂mu =
        ∫ x in Omega, ‖x - x₀‖ ^ 2 / (‖x - x₀‖ ^ 2 + ε ^ 2) ^ 2 * (phi : E → ℝ) x ^ 2 ∂mu :=
    integral_congr_ae (by filter_upwards [hval] with x hv; rw [hv])
  have heq_2 :
      ∫ x in Omega, W1p.value (W1p.ofTestFunctionₗ mu Omega 2 phi) x ^ 2 /
          (‖x - x₀‖ ^ 2 + ε ^ 2) ^ 2 ∂mu =
        ∫ x in Omega, (phi : E → ℝ) x ^ 2 / (‖x - x₀‖ ^ 2 + ε ^ 2) ^ 2 ∂mu :=
    integral_congr_ae (by filter_upwards [hval] with x hv; rw [hv])
  change ∫ x in Omega, ‖W1p.gradient (W1p.ofTestFunctionₗ mu Omega 2 phi) x +
      (α * W1p.value (W1p.ofTestFunctionₗ mu Omega 2 phi) x) • Z x‖ ^ 2 ∂mu = _
  rw [heq_lhs, heq_g, heq_1, heq_2]; exact reg_hilbert_remainder_testFunction x₀ hε phi

/-- **Exact `L²` ground-state remainder identity.** In dimension `3 ≤ finrank ℝ E`, every
`u ∈ W^{1,2}_0(Ω, μ)` satisfies
`∫_Ω ‖∇u‖² - ((n - 2)/2)² ∫_Ω (u / ‖· - x₀‖)² = ∫_Ω ‖∇u + ((n - 2)/2 · u / ‖· - x₀‖²)(· - x₀)‖²`.
-/
theorem W1p.integral_norm_gradient_sq_sub_eq_remainder (x₀ : E) (hn : 3 ≤ finrank ℝ E)
    {u : W1p mu Omega 2} (hu : u ∈ w1p0Submodule mu Omega 2) :
    (∫ x in Omega, ‖W1p.gradient u x‖ ^ 2 ∂mu) -
      (((finrank ℝ E : ℝ) - 2) / 2) ^ 2 * ∫ x in Omega, (W1p.value u x / ‖x - x₀‖) ^ 2 ∂mu =
      ∫ x in Omega, ‖W1p.gradient u x +
        (((finrank ℝ E : ℝ) - 2) / 2 * (W1p.value u x / ‖x - x₀‖ ^ 2)) • (x - x₀)‖ ^ 2 ∂mu := by
  have h2lt : (2 : ℝ≥0∞).toReal < finrank ℝ E := by
    simp only [ENNReal.toReal_ofNat]; exact_mod_cast hn
  have hnpos : 0 < finrank ℝ E := by omega
  have h_nontriv : Nontrivial E := Module.nontrivial_of_finrank_pos hnpos
  have hnull : ∀ᵐ x ∂mu.restrict Omega, x ≠ x₀ :=
    ae_restrict_of_ae (by rw [ae_iff]; simp [measure_singleton])
  have hmem_div : MemLp (fun x ↦ W1p.value u x / ‖x - x₀‖) 2 (mu.restrict Omega) :=
    W1p.memLp_value_div_norm_sub x₀ ENNReal.ofNat_ne_top h2lt hu
  have hint_div_sq : Integrable (fun x ↦ (W1p.value u x / ‖x - x₀‖) ^ 2) (mu.restrict Omega) := by
    simpa using hmem_div.integrable_sq
  have hint_grad_sq : Integrable (fun x ↦ ‖W1p.gradient u x‖ ^ 2) (mu.restrict Omega) :=
    (Lp.memLp (W1p.gradient u)).integrable_norm_pow two_ne_zero
  set n := (finrank ℝ E : ℝ); set α := (n - 2) / 2
  have hα_pos : 0 ≤ α := by
    have h3 : (3 : ℝ) ≤ (finrank ℝ E : ℝ) := by exact_mod_cast hn
    dsimp [α, n]; linarith
  let εseq : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
  have hεpos (k : ℕ) : 0 < εseq k := by dsimp [εseq]; positivity
  have hεlim : Tendsto εseq atTop (𝓝 0) := by
    simpa [εseq] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have htend_lhs :
      Tendsto (fun k ↦ ∫ x in Omega, ‖W1p.gradient u x +
          (α * W1p.value u x) • regRadialField x₀ 2 (εseq k) x‖ ^ 2 ∂mu) atTop
        (𝓝 (∫ x in Omega,
          ‖W1p.gradient u x + (α * (W1p.value u x / ‖x - x₀‖ ^ 2)) • (x - x₀)‖ ^ 2 ∂mu)) := by
    have hbound : Integrable (fun x ↦ 2 * ‖W1p.gradient u x‖ ^ 2 +
        2 * α ^ 2 * (W1p.value u x / ‖x - x₀‖) ^ 2) (mu.restrict Omega) :=
      (hint_grad_sq.const_mul 2).add (hint_div_sq.const_mul (2 * α ^ 2))
    refine tendsto_integral_of_dominated_convergence _ (fun k ↦ ?_) hbound (fun k ↦ ?_) ?_
    · have hz_m : AEStronglyMeasurable (regRadialField x₀ 2 (εseq k)) (mu.restrict Omega) :=
        (contDiff_regRadialField (hεpos k).ne').continuous.aestronglyMeasurable
      exact ((Lp.aestronglyMeasurable (W1p.gradient u)).add ((aestronglyMeasurable_const.mul
        (Lp.aestronglyMeasurable (W1p.value u))).smul hz_m)).norm.pow 2
    · filter_upwards [hnull] with x hx
      rw [Real.norm_of_nonneg (sq_nonneg _)]; have hp : 0 < ‖x - x₀‖ := norm_sub_pos_iff.2 hx
      have hs : 0 < ‖x - x₀‖ ^ 2 + εseq k ^ 2 := by positivity
      have hle_a_b (a b : ℝ) : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
        nlinarith [sq_nonneg (a - b)]
      have htri :
          ‖W1p.gradient u x + (α * W1p.value u x) • regRadialField x₀ 2 (εseq k) x‖ ^ 2 ≤
            2 * ‖W1p.gradient u x‖ ^ 2 +
              2 * ‖(α * W1p.value u x) • regRadialField x₀ 2 (εseq k) x‖ ^ 2 := by
        have h1 := norm_add_le (W1p.gradient u x)
          ((α * W1p.value u x) • regRadialField x₀ 2 (εseq k) x)
        exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (hle_a_b _ _)
      have hterm_le : ‖(α * W1p.value u x) • regRadialField x₀ 2 (εseq k) x‖ ^ 2 ≤
          α ^ 2 * (W1p.value u x / ‖x - x₀‖) ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hα_pos, regRadialField_apply,
          regRadialWeight_apply, norm_smul]
        have hp1 : (‖x - x₀‖ ^ 2 + εseq k ^ 2) ^ ((-2 : ℝ) / 2) =
            (‖x - x₀‖ ^ 2 + εseq k ^ 2)⁻¹ := by
          have hexp : (-2 : ℝ) / 2 = -1 := by norm_num
          rw [hexp, Real.rpow_neg_one]
        rw [hp1, Real.norm_of_nonneg (inv_nonneg.2 hs.le)]
        have hsub_le : (‖x - x₀‖ ^ 2 + εseq k ^ 2)⁻¹ * ‖x - x₀‖ ≤ (‖x - x₀‖)⁻¹ := by
          rw [inv_mul_eq_div, div_le_iff₀ hs, inv_mul_eq_div, le_div_iff₀ hp]
          nlinarith [sq_nonneg (εseq k)]
        have hprod_le : α * |W1p.value u x| * ((‖x - x₀‖ ^ 2 + εseq k ^ 2)⁻¹ * ‖x - x₀‖) ≤
            α * (|W1p.value u x| / ‖x - x₀‖) := by
          calc α * |W1p.value u x| * ((‖x - x₀‖ ^ 2 + εseq k ^ 2)⁻¹ * ‖x - x₀‖)
              ≤ α * |W1p.value u x| * (‖x - x₀‖)⁻¹ :=
                mul_le_mul_of_nonneg_left hsub_le (by positivity)
            _ = α * (|W1p.value u x| / ‖x - x₀‖) := by ring
        refine (pow_le_pow_left₀ (by positivity) hprod_le 2).trans_eq ?_
        have habs_div : (|W1p.value u x| / ‖x - x₀‖) ^ 2 = (W1p.value u x / ‖x - x₀‖) ^ 2 := by
          rw [div_pow, sq_abs, ← div_pow]
        rw [mul_pow, habs_div]
      linarith
    · filter_upwards [hnull] with x hx
      have hp : 0 < ‖x - x₀‖ := norm_sub_pos_iff.2 hx
      have h1 : Tendsto (fun k ↦ (‖x - x₀‖ ^ 2 + εseq k ^ 2) ^ ((-2 : ℝ) / 2)) atTop
          (𝓝 ((‖x - x₀‖ ^ 2 + 0 ^ 2) ^ ((-2 : ℝ) / 2))) :=
        (tendsto_const_nhds.add (hεlim.pow 2)).rpow_const (Or.inl (by positivity))
      have hval : (‖x - x₀‖ ^ 2 + 0 ^ 2) ^ ((-2 : ℝ) / 2) = (‖x - x₀‖ ^ 2)⁻¹ := by
        have hexp : (-2 : ℝ) / 2 = -1 := by norm_num
        rw [zero_pow two_ne_zero, add_zero, hexp, Real.rpow_neg_one]
      rw [hval] at h1
      have hvec : Tendsto (fun k ↦ W1p.gradient u x +
            (α * W1p.value u x) • regRadialField x₀ 2 (εseq k) x) atTop
          (𝓝 (W1p.gradient u x + (α * (W1p.value u x / ‖x - x₀‖ ^ 2)) • (x - x₀))) := by
        have h2 := (tendsto_const_nhds (x := W1p.gradient u x)).add
          (((tendsto_const_nhds (x := α * W1p.value u x)).mul h1).smul
            (tendsto_const_nhds (x := x - x₀)))
        have heq_fn :
            (fun k ↦ W1p.gradient u x +
              (α * W1p.value u x * (‖x - x₀‖ ^ 2 + εseq k ^ 2) ^ ((-2 : ℝ) / 2)) • (x - x₀)) =
            fun k ↦ W1p.gradient u x + (α * W1p.value u x) • regRadialField x₀ 2 (εseq k) x := by
          ext k; simp [regRadialField_apply, regRadialWeight_apply, smul_smul]
        rw [heq_fn, show α * W1p.value u x * (‖x - x₀‖ ^ 2)⁻¹ =
          α * (W1p.value u x / ‖x - x₀‖ ^ 2) by ring] at h2
        exact h2
      exact (hvec.norm).pow 2
  have htend_t1 :
      Tendsto (fun k ↦ ∫ x in Omega,
          ‖x - x₀‖ ^ 2 / (‖x - x₀‖ ^ 2 + εseq k ^ 2) ^ 2 * W1p.value u x ^ 2 ∂mu) atTop
        (𝓝 (∫ x in Omega, (W1p.value u x / ‖x - x₀‖) ^ 2 ∂mu)) := by
    refine tendsto_integral_of_dominated_convergence _ (fun k ↦ ?_) hint_div_sq (fun k ↦ ?_) ?_
    · have hq_m : Measurable (fun x : E ↦
          ‖x - x₀‖ ^ 2 / (‖x - x₀‖ ^ 2 + εseq k ^ 2) ^ 2) :=
        (((measurable_id.sub measurable_const).norm.pow_const 2).div ((((measurable_id.sub
          measurable_const).norm.pow_const 2).add measurable_const).pow_const 2))
      exact hq_m.aestronglyMeasurable.mul ((Lp.aestronglyMeasurable (W1p.value u)).pow 2)
    · filter_upwards [hnull] with x hx
      have hp : 0 < ‖x - x₀‖ := norm_sub_pos_iff.2 hx
      rw [Real.norm_of_nonneg (by positivity), div_pow]
      have h1 : ‖x - x₀‖ ^ 2 / (‖x - x₀‖ ^ 2 + εseq k ^ 2) ^ 2 ≤ (‖x - x₀‖ ^ 2)⁻¹ := by
        rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity)]
        nlinarith [sq_nonneg (εseq k), sq_nonneg ‖x - x₀‖]
      calc ‖x - x₀‖ ^ 2 / (‖x - x₀‖ ^ 2 + εseq k ^ 2) ^ 2 * W1p.value u x ^ 2
          ≤ (‖x - x₀‖ ^ 2)⁻¹ * W1p.value u x ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
        _ = W1p.value u x ^ 2 / ‖x - x₀‖ ^ 2 := by ring
    · filter_upwards [hnull] with x hx
      have hp : 0 < ‖x - x₀‖ := norm_sub_pos_iff.2 hx
      have h1 : Tendsto (fun k ↦
            ‖x - x₀‖ ^ 2 / (‖x - x₀‖ ^ 2 + εseq k ^ 2) ^ 2 * W1p.value u x ^ 2) atTop
          (𝓝 (‖x - x₀‖ ^ 2 / (‖x - x₀‖ ^ 2 + 0 ^ 2) ^ 2 * W1p.value u x ^ 2)) :=
        ((tendsto_const_nhds.div ((tendsto_const_nhds.add (hεlim.pow 2)).pow 2)
          (by positivity)).mul tendsto_const_nhds)
      have hval : ‖x - x₀‖ ^ 2 / (‖x - x₀‖ ^ 2 + 0 ^ 2) ^ 2 * W1p.value u x ^ 2 =
          (W1p.value u x / ‖x - x₀‖) ^ 2 := by
        rw [zero_pow two_ne_zero, add_zero, div_pow]; field_simp [hp.ne']
      rwa [hval] at h1
  have htend_t2 : Tendsto (fun k ↦ εseq k ^ 2 * ∫ x in Omega,
      W1p.value u x ^ 2 / (‖x - x₀‖ ^ 2 + εseq k ^ 2) ^ 2 ∂mu) atTop (𝓝 0) := by
    simp_rw [← integral_const_mul]
    have h0_int : (0 : ℝ) = ∫ _ in Omega, (0 : ℝ) ∂mu := by simp
    rw [h0_int]
    refine tendsto_integral_of_dominated_convergence _ (fun k ↦ ?_) hint_div_sq (fun k ↦ ?_) ?_
    · have hq_m : Measurable (fun x : E ↦ ((‖x - x₀‖ ^ 2 + εseq k ^ 2) ^ 2)⁻¹) :=
        ((((measurable_id.sub measurable_const).norm.pow_const 2).add measurable_const).pow_const
          2).inv
      have hm1 : AEStronglyMeasurable (fun x ↦
          εseq k ^ 2 * (W1p.value u x ^ 2 * ((‖x - x₀‖ ^ 2 + εseq k ^ 2) ^ 2)⁻¹))
          (mu.restrict Omega) :=
        aestronglyMeasurable_const.mul
          (((Lp.aestronglyMeasurable (W1p.value u)).pow 2).mul hq_m.aestronglyMeasurable)
      exact hm1.congr (Eventually.of_forall fun x ↦ by dsimp; rw [div_eq_mul_inv])
    · filter_upwards [hnull] with x hx
      have hp : 0 < ‖x - x₀‖ := norm_sub_pos_iff.2 hx
      rw [Real.norm_of_nonneg (by positivity), div_pow]
      have h1 : εseq k ^ 2 / (‖x - x₀‖ ^ 2 + εseq k ^ 2) ^ 2 ≤ (‖x - x₀‖ ^ 2)⁻¹ := by
        rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity)]
        nlinarith [sq_nonneg (‖x - x₀‖ - εseq k), sq_nonneg ‖x - x₀‖, sq_nonneg (εseq k)]
      calc εseq k ^ 2 * (W1p.value u x ^ 2 / (‖x - x₀‖ ^ 2 + εseq k ^ 2) ^ 2)
          = (εseq k ^ 2 / (‖x - x₀‖ ^ 2 + εseq k ^ 2) ^ 2) * W1p.value u x ^ 2 := by ring
        _ ≤ (‖x - x₀‖ ^ 2)⁻¹ * W1p.value u x ^ 2 :=
            mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
        _ = W1p.value u x ^ 2 / ‖x - x₀‖ ^ 2 := by ring
    · filter_upwards [hnull] with x hx
      have hp : 0 < ‖x - x₀‖ := norm_sub_pos_iff.2 hx
      have h1 : Tendsto (fun k ↦
            εseq k ^ 2 * (W1p.value u x ^ 2 / (‖x - x₀‖ ^ 2 + εseq k ^ 2) ^ 2)) atTop
          (𝓝 (0 ^ 2 * (W1p.value u x ^ 2 / (‖x - x₀‖ ^ 2 + 0 ^ 2) ^ 2))) :=
        (hεlim.pow 2).mul (tendsto_const_nhds.div
          ((tendsto_const_nhds.add (hεlim.pow 2)).pow 2) (by positivity))
      simpa using h1
  have htend_rhs :
      Tendsto (fun k ↦ (∫ x in Omega, ‖W1p.gradient u x‖ ^ 2 ∂mu) -
          α ^ 2 * (∫ x in Omega, ‖x - x₀‖ ^ 2 / (‖x - x₀‖ ^ 2 + εseq k ^ 2) ^ 2 *
            W1p.value u x ^ 2 ∂mu) -
          n * (n - 2) / 2 * (εseq k ^ 2 * ∫ x in Omega,
            W1p.value u x ^ 2 / (‖x - x₀‖ ^ 2 + εseq k ^ 2) ^ 2 ∂mu)) atTop
        (𝓝 ((∫ x in Omega, ‖W1p.gradient u x‖ ^ 2 ∂mu) -
          α ^ 2 * (∫ x in Omega, (W1p.value u x / ‖x - x₀‖) ^ 2 ∂mu) -
          n * (n - 2) / 2 * 0)) :=
    (tendsto_const_nhds.sub (tendsto_const_nhds.mul htend_t1)).sub
      (tendsto_const_nhds.mul htend_t2)
  have heq_seq (k : ℕ) := reg_hilbert_remainder_w1p0 x₀ (hεpos k) hu
  have htend_rhs' :
      Tendsto (fun k ↦ ∫ x in Omega, ‖W1p.gradient u x +
          (α * W1p.value u x) • regRadialField x₀ 2 (εseq k) x‖ ^ 2 ∂mu) atTop
        (𝓝 ((∫ x in Omega, ‖W1p.gradient u x‖ ^ 2 ∂mu) -
          α ^ 2 * ∫ x in Omega, (W1p.value u x / ‖x - x₀‖) ^ 2 ∂mu)) := by
    rw [mul_zero, sub_zero] at htend_rhs
    exact htend_rhs.congr' (Eventually.of_forall fun k ↦ by
      have hk := heq_seq k
      dsimp [α, n] at hk ⊢; linarith)
  exact tendsto_nhds_unique htend_rhs' htend_lhs

end HilbertRemainder

end TauCeti
