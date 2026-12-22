/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Fourier.BesselHankel.Bridge

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Unitary Hankel Transform, Plancherel Theorem, and Integral Representation

Constructs the canonical unitary Hankel transform in 1D (`hankelTransform1D`) and `N` dimensions
(`besselHankelTransform`) as self-adjoint involutive linear isometric equivalences on
`Lp ℂ 2 (besselMeasure1DSub α)` and `Lp ℂ 2 (besselMeasure α)` by conjugating the diagonal sign
operator `signDiagEquiv` (`(-1)^n` in 1D, `(-1)^{∑_j n_j}` in `N` dimensions) with the
Laguerre–Bessel Hilbert bases `laguerreBesselBasis` and `laguerreBesselBasisPi`.

Proves exact agreement with the integral transforms `hankelIntegral1D` and `hankelIntegral`:
* on all Laguerre–Bessel basis vectors and their dense linear span (both 1D and `N`-D),
* on all bounded-support `L¹ ∩ L²` functions for every `-1 < α` (both 1D and `N`-D), and
* on **all** `L¹ ∩ L²` functions in 1D for `0 ≤ α`,
via the `L²` uniqueness bridges `eq_ae_of_integral_laguerreBesselFun_eq` and
`eq_ae_of_integral_laguerreBesselFunPi_eq`.

Also records the non-unitarity witness (`unnormalizedHankelFactor`,
`integral_exp_neg_half_sq_mul_cos`, `unnormalizedHankel_not_isometry_zero`): omitting the
normalization factor `2^{(α - 1)/2} Γ((α + 1)/2)` yields an operator that at `α = 0` scales
`L²` norms by `√(π / 2) ≠ 1`.

## Main declarations

* `MeasureTheory.hankelTransform1D`, `MeasureTheory.hankelTransform1D_laguerreBesselBasis`,
  `MeasureTheory.hankelTransform1D_involutive`, `MeasureTheory.hankelTransform1D_symm_eq`,
  `MeasureTheory.norm_hankelTransform1D`, `MeasureTheory.inner_hankelTransform1D`.
* `MeasureTheory.hankelTransform1D_eq_hankelIntegral1D_basis`,
  `MeasureTheory.hankelTransform1D_eq_hankelIntegral1D_finset_sum`,
  `MeasureTheory.hankelTransform1D_eq_hankelIntegral1D_of_boundedSupport`,
  `MeasureTheory.hankelTransform1D_eq_hankelIntegral1D_of_nonneg`.
* `MeasureTheory.besselHankelTransform`, `MeasureTheory.besselHankelTransform_basis`,
  `MeasureTheory.besselHankelTransform_involutive`, `MeasureTheory.besselHankelTransform_symm_eq`,
  `MeasureTheory.norm_besselHankelTransform`, `MeasureTheory.inner_besselHankelTransform`,
  `MeasureTheory.besselHankelTransform_eq_hankelIntegral_basis`,
  `MeasureTheory.besselHankelTransform_eq_hankelIntegral_finset_sum`,
  `MeasureTheory.besselHankelTransform_eq_hankelIntegral_of_boundedSupport`,
  `MeasureTheory.besselHankelTransform_eq_hankelIntegral_of_boundedNorm`.
* `MeasureTheory.unnormalizedHankelFactor`, `MeasureTheory.unnormalizedHankelFactor_def`,
  `MeasureTheory.unnormalizedHankelFactor_zero`,
  `MeasureTheory.unnormalizedHankelFactor_zero_ne_one`,
  `MeasureTheory.integral_exp_neg_half_sq_mul_cos`,
  `MeasureTheory.unnormalizedHankel_not_isometry_zero`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Nat Real ComplexInnerProductSpace

namespace MeasureTheory

private lemma lp_coeFn_sum {X : Type*} [MeasurableSpace X] {μ : Measure X} {ι : Type*}
    (s : Finset ι) (f : ι → Lp ℂ 2 μ) :
    ⇑(∑ i ∈ s, f i) =ᵐ[μ] fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    filter_upwards [Lp.coeFn_zero ℂ 2 μ] with x hx
    simpa using hx
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with x hadd hsum
    rw [hadd, Pi.add_apply, hsum, Finset.sum_insert ha]

/-! ### 1. 1D Unitary Hankel Transform -/

/-- Canonical **1D unitary Hankel transform** on `Lp ℂ 2 (besselMeasure1DSub α)` for `-1 < α`,
diagonalizing in `laguerreBesselBasis α hα` with eigenvalues `(-1)^n`. -/
def hankelTransform1D (α : ℝ) (hα : -1 < α) :
    Lp ℂ 2 (besselMeasure1DSub α) ≃ₗᵢ[ℂ] Lp ℂ 2 (besselMeasure1DSub α) :=
  (laguerreBesselBasis α hα).repr.trans
    ((signDiagEquiv id).trans (laguerreBesselBasis α hα).repr.symm)

/-- Action of `hankelTransform1D` on the `n`-th Laguerre–Bessel basis vector. -/
theorem hankelTransform1D_laguerreBesselBasis {α : ℝ} (hα : -1 < α) (n : ℕ) :
    hankelTransform1D α hα (laguerreBesselBasis α hα n) =
      (-1 : ℂ) ^ n • laguerreBesselBasis α hα n := by
  classical
  simp only [hankelTransform1D, LinearIsometryEquiv.trans_apply, HilbertBasis.repr_self]
  rw [signDiagEquiv_single, id_eq, map_smul, HilbertBasis.repr_symm_single]

/-- `hankelTransform1D α hα` is an involution (`H_α (H_α f) = f`). -/
@[simp] theorem hankelTransform1D_involutive {α : ℝ} (hα : -1 < α)
    (f : Lp ℂ 2 (besselMeasure1DSub α)) :
    hankelTransform1D α hα (hankelTransform1D α hα f) = f := by
  simp [hankelTransform1D, signDiagEquiv_involutive]

/-- `(hankelTransform1D α hα).symm = hankelTransform1D α hα`. -/
@[simp] theorem hankelTransform1D_symm_eq {α : ℝ} (hα : -1 < α) :
    (hankelTransform1D α hα).symm = hankelTransform1D α hα := by
  refine LinearIsometryEquiv.ext fun f ↦ ?_
  apply (hankelTransform1D α hα).injective
  rw [LinearIsometryEquiv.apply_symm_apply, hankelTransform1D_involutive]

/-- **1D Plancherel identity**: `hankelTransform1D α hα` preserves `L²` norms. -/
theorem norm_hankelTransform1D {α : ℝ} (hα : -1 < α) (f : Lp ℂ 2 (besselMeasure1DSub α)) :
    ‖hankelTransform1D α hα f‖ = ‖f‖ :=
  (hankelTransform1D α hα).norm_map f

/-- Self-adjointness of `hankelTransform1D α hα`: `⟪H_α f, g⟫ = ⟪f, H_α g⟫`. -/
theorem inner_hankelTransform1D {α : ℝ} (hα : -1 < α) (f g : Lp ℂ 2 (besselMeasure1DSub α)) :
    ⟪hankelTransform1D α hα f, g⟫ = ⟪f, hankelTransform1D α hα g⟫ := by
  calc ⟪hankelTransform1D α hα f, g⟫
      = ⟪hankelTransform1D α hα f, hankelTransform1D α hα (hankelTransform1D α hα g)⟫ := by
        rw [hankelTransform1D_involutive]
    _ = ⟪f, hankelTransform1D α hα g⟫ :=
        (hankelTransform1D α hα).inner_map_map f (hankelTransform1D α hα g)

/-- On the `n`-th Laguerre–Bessel basis vector, `hankelTransform1D` agrees a.e. with
`hankelIntegral1D`. -/
theorem hankelTransform1D_eq_hankelIntegral1D_basis {α : ℝ} (hα : -1 < α) (n : ℕ) :
    ⇑(hankelTransform1D α hα (laguerreBesselBasis α hα n)) =ᵐ[besselMeasure1DSub α]
      fun ξ : PosHalfLine ↦
        hankelIntegral1D α (fun x ↦ (laguerreBesselFun α n x : ℂ)) ξ.val := by
  rw [hankelTransform1D_laguerreBesselBasis hα n]
  filter_upwards [Lp.coeFn_smul ((-1 : ℂ) ^ n) (laguerreBesselBasis α hα n),
    coeFn_laguerreBesselBasis hα n] with ξ h1 h2
  rw [h1, Pi.smul_apply, smul_eq_mul, h2,
    hankelIntegral1D_laguerreBesselFun hα n (Set.mem_Ioi.mp ξ.prop).le]

/-- On finite linear combinations of Laguerre–Bessel basis vectors (a dense subspace of
`Lp ℂ 2 (besselMeasure1DSub α)`), `hankelTransform1D` agrees a.e. with `hankelIntegral1D`. -/
theorem hankelTransform1D_eq_hankelIntegral1D_finset_sum {α : ℝ} (hα : -1 < α)
    (s : Finset ℕ) (c : ℕ → ℂ) :
    ⇑(hankelTransform1D α hα (∑ n ∈ s, c n • laguerreBesselBasis α hα n)) =ᵐ[
        besselMeasure1DSub α]
      fun ξ : PosHalfLine ↦
        hankelIntegral1D α (fun x ↦ ∑ n ∈ s, c n * (laguerreBesselFun α n x : ℂ)) ξ.val := by
  have hlin : hankelTransform1D α hα (∑ n ∈ s, c n • laguerreBesselBasis α hα n) =
      ∑ n ∈ s, c n • hankelTransform1D α hα (laguerreBesselBasis α hα n) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun n _ ↦ map_smul _ _ _
  rw [hlin]
  have hae_sum : ⇑(∑ n ∈ s, c n • hankelTransform1D α hα (laguerreBesselBasis α hα n)) =ᵐ[
      besselMeasure1DSub α]
      fun ξ : PosHalfLine ↦ ∑ n ∈ s, c n *
        hankelIntegral1D α (fun x ↦ (laguerreBesselFun α n x : ℂ)) ξ.val := by
    have h1 := lp_coeFn_sum s (fun n ↦ c n • hankelTransform1D α hα (laguerreBesselBasis α hα n))
    have h2 : ∀ n ∈ s, ⇑(c n • hankelTransform1D α hα (laguerreBesselBasis α hα n)) =ᵐ[
        besselMeasure1DSub α]
        fun ξ : PosHalfLine ↦ c n *
          hankelIntegral1D α (fun x ↦ (laguerreBesselFun α n x : ℂ)) ξ.val := fun n _ ↦ by
      filter_upwards [Lp.coeFn_smul (c n) (hankelTransform1D α hα (laguerreBesselBasis α hα n)),
        hankelTransform1D_eq_hankelIntegral1D_basis hα n] with ξ hsm hbas
      rw [hsm, Pi.smul_apply, smul_eq_mul, hbas]
    filter_upwards [h1, (Filter.eventually_all_finset s).mpr h2] with ξ hsum hall
    rw [hsum]
    exact Finset.sum_congr rfl fun n hn ↦ hall n hn
  filter_upwards [hae_sum] with ξ hξ
  rw [hξ, hankelIntegral1D_def]
  have hint (n : ℕ) : IntegrableOn
      (fun x : ℝ ↦ c n * ((laguerreBesselFun α n x : ℂ) *
        (hankelKernel1D α (x * ξ.val) : ℂ) * ((x ^ α : ℝ) : ℂ)))
      (Set.Ioi 0) volume := by
    have hr := (integrableOn_laguerreBesselFun_mul_hankelKernel1D hα n
      (Set.mem_Ioi.mp ξ.prop).le).ofReal (𝕜 := ℂ)
    have hr' : IntegrableOn (fun x : ℝ ↦ (laguerreBesselFun α n x : ℂ) *
        (hankelKernel1D α (x * ξ.val) : ℂ) * ((x ^ α : ℝ) : ℂ)) (Set.Ioi 0) volume := by
      refine hr.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
      simp [Complex.ofReal_mul]
    exact hr'.const_mul (c n)
  have hfun : (fun x : ℝ ↦ (∑ n ∈ s, c n * (laguerreBesselFun α n x : ℂ)) *
      (hankelKernel1D α (x * ξ.val) : ℂ) * ((x ^ α : ℝ) : ℂ)) =
      fun x : ℝ ↦ ∑ n ∈ s, c n * ((laguerreBesselFun α n x : ℂ) *
        (hankelKernel1D α (x * ξ.val) : ℂ) * ((x ^ α : ℝ) : ℂ)) := by
    ext x
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ ↦ by ring
  rw [hfun, integral_finsetSum _ fun n _ ↦ hint n]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [hankelIntegral1D_def, integral_const_mul]

/-! ### 2. 1D `L¹ ∩ L²` Integral Representation -/

private lemma hankelIntegral1D_eq_besselMeasure1DSub_integral {α : ℝ}
    (f : PosHalfLine → ℂ) (ξ : PosHalfLine) :
    hankelIntegral1D α (fun x ↦ if hx : 0 < x then f ⟨x, hx⟩ else 0) ξ.val =
      ∫ x : PosHalfLine, f x * (hankelKernel1D α (x.val * ξ.val) : ℂ)
        ∂(besselMeasure1DSub α) := by
  let hex : ℝ → ℂ := fun x ↦ if hx : 0 < x then f ⟨x, hx⟩ else 0
  have heq1 : (fun x : PosHalfLine ↦ f x * (hankelKernel1D α (x.val * ξ.val) : ℂ)) =
      fun x : PosHalfLine ↦ hex x.val * (hankelKernel1D α (x.val * ξ.val) : ℂ) := by
    ext x; simp [hex, dite_eq_left (Set.mem_Ioi.mp x.prop)]
  have heq2 : (fun x : ℝ ↦ (x ^ α) • (hex x * (hankelKernel1D α (x * ξ.val) : ℂ))) =
      fun x : ℝ ↦ hex x * (hankelKernel1D α (x * ξ.val) : ℂ) * ((x ^ α : ℝ) : ℂ) := by
    ext x; rw [Complex.real_smul]; ring
  rw [heq1, integral_besselMeasure1DSub_eq_setIntegral α
    (fun x ↦ hex x * (hankelKernel1D α (x * ξ.val) : ℂ)), heq2, ← hankelIntegral1D_def]

private lemma inner_laguerreBesselBasis_hankelTransform1D {α : ℝ} (hα : -1 < α)
    (f : Lp ℂ 2 (besselMeasure1DSub α)) (n : ℕ) :
    ∫ ξ : PosHalfLine, (laguerreBesselFun α n ξ.val : ℂ) * (hankelTransform1D α hα f) ξ
        ∂(besselMeasure1DSub α) =
      ∫ x : PosHalfLine, f x * ((-1 : ℂ) ^ n * (laguerreBesselFun α n x.val : ℂ))
        ∂(besselMeasure1DSub α) := by
  have hL2 := inner_hankelTransform1D hα (laguerreBesselBasis α hα n) f
  rw [hankelTransform1D_laguerreBesselBasis hα n, L2.inner_def, L2.inner_def] at hL2
  have hlhs_l2 : ∫ x : PosHalfLine,
        ⟪((-1 : ℂ) ^ n • laguerreBesselBasis α hα n) x, f x⟫ ∂(besselMeasure1DSub α) =
      ∫ x : PosHalfLine, f x * ((-1 : ℂ) ^ n * (laguerreBesselFun α n x.val : ℂ))
        ∂(besselMeasure1DSub α) := by
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul ((-1 : ℂ) ^ n) (laguerreBesselBasis α hα n),
      coeFn_laguerreBesselBasis hα n] with x h1 h2
    have hconj : (starRingEnd ℂ) ((-1 : ℂ) ^ n) = (-1 : ℂ) ^ n := by
      have : (-1 : ℂ) ^ n = (((-1 : ℝ) ^ n : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.conj_ofReal]
    rw [h1, Pi.smul_apply, smul_eq_mul, h2, RCLike.inner_apply, map_mul,
      Complex.conj_ofReal, hconj]
  have hrhs_l2 : ∫ ξ : PosHalfLine,
        ⟪(laguerreBesselBasis α hα n) ξ, (hankelTransform1D α hα f) ξ⟫
        ∂(besselMeasure1DSub α) =
      ∫ ξ : PosHalfLine, (laguerreBesselFun α n ξ.val : ℂ) * (hankelTransform1D α hα f) ξ
        ∂(besselMeasure1DSub α) := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_laguerreBesselBasis hα n] with ξ h1
    rw [h1, RCLike.inner_apply, Complex.conj_ofReal, mul_comm]
  rw [hlhs_l2, hrhs_l2] at hL2
  exact hL2.symm

private lemma laguerreBesselFun_zero_ne_zero {α : ℝ} (hα : -1 < α) (ξ : ℝ) :
    (laguerreBesselFun α 0 ξ : ℂ) ≠ 0 := by
  rw [Complex.ofReal_ne_zero, laguerreBesselFun_zero]
  have hΓ : 0 < Real.Gamma ((α + 1) / 2) := Real.Gamma_pos_of_pos (by linarith)
  exact mul_ne_zero (Real.sqrt_pos.mpr (div_pos two_pos hΓ)).ne' (Real.exp_ne_zero _)

/-- For all `-1 < α`, if `f : Lp ℂ 2 (besselMeasure1DSub α)` is also in `L¹` and vanishes a.e.
above some `R ≥ 0`, then `hankelTransform1D α hα f` agrees a.e. with `hankelIntegral1D α`. -/
theorem hankelTransform1D_eq_hankelIntegral1D_of_boundedSupport {α : ℝ} (hα : -1 < α)
    (f : Lp ℂ 2 (besselMeasure1DSub α))
    (hf1 : Integrable (f : PosHalfLine → ℂ) (besselMeasure1DSub α))
    {R : ℝ}
    (hsupp : ∀ᵐ x : PosHalfLine ∂(besselMeasure1DSub α), R < x.val → f x = 0) :
    ⇑(hankelTransform1D α hα f) =ᵐ[besselMeasure1DSub α]
      fun ξ : PosHalfLine ↦
        hankelIntegral1D α (fun x ↦ if hx : 0 < x then f ⟨x, hx⟩ else 0) ξ.val := by
  set r : ℝ := (α + 1) / 2
  have hr : 0 < r := by dsimp [r]; linarith
  set Ck : ℝ := (2 : ℝ) ^ (-((α - 1) / 2)) / Real.Gamma r
  have hCk : 0 ≤ Ck := div_nonneg (Real.rpow_nonneg two_pos.le _) (Real.Gamma_pos_of_pos hr).le
  set δ : ℝ := Real.sqrt (min r 1)
  have hδ : 0 < δ := Real.sqrt_pos.mpr (lt_min hr zero_lt_one)
  let g : PosHalfLine → ℂ := fun ξ ↦
    hankelIntegral1D α (fun x ↦ if hx : 0 < x then f ⟨x, hx⟩ else 0) ξ.val
  have hsf : SigmaFinite (besselMeasure1DSub α) := sigmaFinite_besselMeasure1DSub hα
  set N1 : ℝ := ∫ x : PosHalfLine, ‖f x‖ ∂(besselMeasure1DSub α)
  have hpt_bd (x ξ : PosHalfLine) (hleR : x.val ≤ R) :
      ‖f x * (hankelKernel1D α (x.val * ξ.val) : ℂ)‖ ≤
        (Ck * Real.exp ((R / δ) * ξ.val)) * ‖f x‖ := by
    have hx0 : 0 ≤ x.val := (Set.mem_Ioi.mp x.prop).le
    have hξ0 : 0 ≤ ξ.val := (Set.mem_Ioi.mp ξ.prop).le
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hbd := abs_hankelKernel1D_le_exp hα (mul_nonneg hx0 hξ0)
    have hexp_le : Real.exp (x.val * ξ.val / δ) ≤ Real.exp ((R / δ) * ξ.val) := by
      refine Real.exp_le_exp.mpr ?_
      rw [mul_div_right_comm]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hleR hδ.le) hξ0
    calc ‖f x‖ * |hankelKernel1D α (x.val * ξ.val)|
        ≤ ‖f x‖ * (Ck * Real.exp (x.val * ξ.val / δ)) :=
          mul_le_mul_of_nonneg_left hbd (norm_nonneg _)
      _ ≤ ‖f x‖ * (Ck * Real.exp ((R / δ) * ξ.val)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_le hCk) (norm_nonneg _)
      _ = Ck * Real.exp ((R / δ) * ξ.val) * ‖f x‖ := by ring
  have hg_bound : ∀ ξ : PosHalfLine, ‖g ξ‖ ≤ (Ck * N1) * Real.exp ((R / δ) * ξ.val) := by
    intro ξ
    rw [show g ξ = ∫ x : PosHalfLine, f x * (hankelKernel1D α (x.val * ξ.val) : ℂ)
        ∂(besselMeasure1DSub α) from hankelIntegral1D_eq_besselMeasure1DSub_integral f ξ]
    have hae_le : ∀ᵐ x : PosHalfLine ∂(besselMeasure1DSub α),
        ‖f x * (hankelKernel1D α (x.val * ξ.val) : ℂ)‖ ≤
          (Ck * Real.exp ((R / δ) * ξ.val)) * ‖f x‖ := by
      filter_upwards [hsupp] with x hx
      by_cases hxR : R < x.val
      · simp [hx hxR]
      · exact hpt_bd x ξ (not_lt.mp hxR)
    have hint_n : Integrable (fun x : PosHalfLine ↦
        ‖f x * (hankelKernel1D α (x.val * ξ.val) : ℂ)‖) (besselMeasure1DSub α) := by
      refine (hf1.norm.const_mul (Ck * Real.exp ((R / δ) * ξ.val))).mono'
        (((Lp.aestronglyMeasurable f).mul
          ((Complex.continuous_ofReal.measurable.comp ((measurable_hankelKernel1D α).comp
            (continuous_subtypeVal.measurable.mul_const ξ.val))).aestronglyMeasurable)).norm) ?_
      filter_upwards [hae_le] with x hx
      rwa [Real.norm_of_nonneg (norm_nonneg _)]
    calc ‖∫ x : PosHalfLine, f x * (hankelKernel1D α (x.val * ξ.val) : ℂ)
            ∂(besselMeasure1DSub α)‖
        ≤ ∫ x : PosHalfLine, ‖f x * (hankelKernel1D α (x.val * ξ.val) : ℂ)‖
            ∂(besselMeasure1DSub α) := norm_integral_le_integral_norm _
      _ ≤ ∫ x : PosHalfLine, (Ck * Real.exp ((R / δ) * ξ.val)) * ‖f x‖
            ∂(besselMeasure1DSub α) := integral_mono_ae hint_n (hf1.norm.const_mul _) hae_le
      _ = Ck * N1 * Real.exp ((R / δ) * ξ.val) := by rw [integral_const_mul]; ring
  have hf_prod_int (n : ℕ) : Integrable (fun p : PosHalfLine × PosHalfLine ↦
      (laguerreBesselFun α n p.1.val : ℂ) *
        (f p.2 * (hankelKernel1D α (p.2.val * p.1.val) : ℂ)))
      ((besselMeasure1DSub α).prod (besselMeasure1DSub α)) := by
    have hsm : AEStronglyMeasurable (fun p : PosHalfLine × PosHalfLine ↦
        (laguerreBesselFun α n p.1.val : ℂ) *
          (f p.2 * (hankelKernel1D α (p.2.val * p.1.val) : ℂ)))
        ((besselMeasure1DSub α).prod (besselMeasure1DSub α)) :=
      ((Complex.continuous_ofReal.comp ((continuous_laguerreBesselFun α n).comp
        (continuous_subtypeVal.comp continuous_fst))).aestronglyMeasurable).mul
        (((Lp.aestronglyMeasurable f).comp_quasiMeasurePreserving
            Measure.quasiMeasurePreserving_snd).mul
          ((Complex.continuous_ofReal.measurable.comp ((measurable_hankelKernel1D α).comp
            ((continuous_subtypeVal.comp continuous_snd).measurable.mul
              (continuous_subtypeVal.comp continuous_fst).measurable))).aestronglyMeasurable))
    have hdom_ξ := integrable_abs_laguerreBesselFun_mul_exp hα n (R / δ)
    have hbd_prod (x ξ : PosHalfLine) (hleR : x.val ≤ R) :
        ‖(laguerreBesselFun α n ξ.val : ℂ) *
            (f x * (hankelKernel1D α (x.val * ξ.val) : ℂ))‖ ≤
          (Ck * ‖f x‖) * (|laguerreBesselFun α n ξ.val| * Real.exp ((R / δ) * ξ.val)) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc |laguerreBesselFun α n ξ.val| * ‖f x * (hankelKernel1D α (x.val * ξ.val) : ℂ)‖
          ≤ |laguerreBesselFun α n ξ.val| * ((Ck * Real.exp ((R / δ) * ξ.val)) * ‖f x‖) :=
            mul_le_mul_of_nonneg_left (hpt_bd x ξ hleR) (abs_nonneg _)
        _ = Ck * ‖f x‖ * (|laguerreBesselFun α n ξ.val| * Real.exp ((R / δ) * ξ.val)) := by ring
    have hsm_sl (x : PosHalfLine) : AEStronglyMeasurable (fun ξ : PosHalfLine ↦
        (laguerreBesselFun α n ξ.val : ℂ) *
          (f x * (hankelKernel1D α (x.val * ξ.val) : ℂ))) (besselMeasure1DSub α) :=
      ((Complex.continuous_ofReal.comp ((continuous_laguerreBesselFun α n).comp
        continuous_subtypeVal)).aestronglyMeasurable).mul
        (aestronglyMeasurable_const.mul (Complex.continuous_ofReal.measurable.comp
          ((measurable_hankelKernel1D α).comp
            (measurable_const.mul continuous_subtypeVal.measurable))).aestronglyMeasurable)
    rw [integrable_prod_iff' hsm]
    refine ⟨?_, ?_⟩
    · filter_upwards [hsupp] with x hx
      by_cases hxR : R < x.val
      · have h0 : (fun ξ : PosHalfLine ↦ (laguerreBesselFun α n ξ.val : ℂ) *
            (f x * (hankelKernel1D α (x.val * ξ.val) : ℂ))) = 0 := by
          ext ξ; simp [hx hxR]
        rw [h0]; exact integrable_zero _ _ _
      · exact (hdom_ξ.const_mul (Ck * ‖f x‖)).mono' (hsm_sl x)
          (ae_of_all _ fun ξ ↦ hbd_prod x ξ (not_lt.mp hxR))
    · set B : ℝ := Ck * ∫ ξ : PosHalfLine,
          |laguerreBesselFun α n ξ.val| * Real.exp ((R / δ) * ξ.val) ∂(besselMeasure1DSub α)
      refine (hf1.norm.const_mul B).mono'
        (hsm.norm.comp_measurePreserving Measure.measurePreserving_swap).integral_prod_right' ?_
      filter_upwards [hsupp] with x hx
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      by_cases hxR : R < x.val
      · simp [hx hxR]
      · have hint_x : Integrable (fun ξ : PosHalfLine ↦
            ‖(laguerreBesselFun α n ξ.val : ℂ) *
              (f x * (hankelKernel1D α (x.val * ξ.val) : ℂ))‖) (besselMeasure1DSub α) :=
          (hdom_ξ.const_mul (Ck * ‖f x‖)).mono' (hsm_sl x).norm
            (ae_of_all _ fun ξ ↦ by
              rw [Real.norm_of_nonneg (norm_nonneg _)]
              exact hbd_prod x ξ (not_lt.mp hxR))
        calc ∫ ξ : PosHalfLine, ‖(laguerreBesselFun α n ξ.val : ℂ) *
              (f x * (hankelKernel1D α (x.val * ξ.val) : ℂ))‖ ∂(besselMeasure1DSub α)
            ≤ ∫ ξ : PosHalfLine, (Ck * ‖f x‖) *
                (|laguerreBesselFun α n ξ.val| * Real.exp ((R / δ) * ξ.val))
                ∂(besselMeasure1DSub α) :=
              integral_mono hint_x (hdom_ξ.const_mul _) fun ξ ↦ hbd_prod x ξ (not_lt.mp hxR)
          _ = B * ‖f x‖ := by rw [integral_const_mul]; dsimp [B]; ring
  have hg_meas : AEStronglyMeasurable g (besselMeasure1DSub α) := by
    have hm := (hf_prod_int 0).aestronglyMeasurable.integral_prod_right'
    have hinv : AEStronglyMeasurable (fun ξ : PosHalfLine ↦
        (laguerreBesselFun α 0 ξ.val : ℂ)⁻¹) (besselMeasure1DSub α) :=
      ((Complex.continuous_ofReal.measurable.comp ((measurable_laguerreBesselFun α 0).comp
        continuous_subtypeVal.measurable)).inv).aestronglyMeasurable
    refine (hinv.mul hm).congr (ae_of_all _ fun ξ ↦ ?_)
    dsimp only [Pi.mul_apply]
    rw [integral_const_mul, ← mul_assoc, inv_mul_cancel₀ (laguerreBesselFun_zero_ne_zero hα ξ.val),
      one_mul]
    exact (hankelIntegral1D_eq_besselMeasure1DSub_integral f ξ).symm
  have heq (n : ℕ) :
      ∫ ξ : PosHalfLine, (laguerreBesselFun α n ξ.val : ℂ) * g ξ ∂(besselMeasure1DSub α) =
        ∫ ξ : PosHalfLine, (laguerreBesselFun α n ξ.val : ℂ) * (hankelTransform1D α hα f) ξ
          ∂(besselMeasure1DSub α) := by
    have hfub := integral_prod_symm _ (hf_prod_int n)
    rw [integral_prod _ (hf_prod_int n)] at hfub
    have hlhs : ∫ ξ : PosHalfLine, (laguerreBesselFun α n ξ.val : ℂ) * g ξ
          ∂(besselMeasure1DSub α) =
        ∫ ξ : PosHalfLine, ∫ x : PosHalfLine, (laguerreBesselFun α n ξ.val : ℂ) *
          (f x * (hankelKernel1D α (x.val * ξ.val) : ℂ)) ∂(besselMeasure1DSub α)
          ∂(besselMeasure1DSub α) :=
      integral_congr_ae (ae_of_all _ fun ξ ↦ by
        dsimp only
        rw [show g ξ = _ from hankelIntegral1D_eq_besselMeasure1DSub_integral f ξ,
          ← integral_const_mul])
    rw [hlhs, hfub, inner_laguerreBesselBasis_hankelTransform1D hα f n]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    have hcomm : (fun ξ : PosHalfLine ↦ (laguerreBesselFun α n ξ.val : ℂ) *
          (f x * (hankelKernel1D α (x.val * ξ.val) : ℂ))) =
        fun ξ : PosHalfLine ↦ f x * ((laguerreBesselFun α n ξ.val : ℂ) *
          (hankelKernel1D α (ξ.val * x.val) : ℂ)) := by
      ext ξ; rw [mul_comm x.val ξ.val]; ring
    rw [hcomm, integral_const_mul, integral_besselMeasure1DSub_eq_setIntegral α
      (fun ξ ↦ (laguerreBesselFun α n ξ : ℂ) * (hankelKernel1D α (ξ * x.val) : ℂ))]
    have hre : (fun ξ : ℝ ↦ (ξ ^ α) • ((laguerreBesselFun α n ξ : ℂ) *
        (hankelKernel1D α (ξ * x.val) : ℂ))) =
        fun ξ : ℝ ↦ (laguerreBesselFun α n ξ : ℂ) * (hankelKernel1D α (ξ * x.val) : ℂ) *
          ((ξ ^ α : ℝ) : ℂ) := by
      ext ξ; rw [Complex.real_smul]; ring
    rw [hre, ← hankelIntegral1D_def,
      hankelIntegral1D_laguerreBesselFun hα n (Set.mem_Ioi.mp x.prop).le]
  exact (eq_ae_of_integral_laguerreBesselFun_eq hα hg_meas (ae_of_all _ hg_bound)
    (hankelTransform1D α hα f) heq).symm

/-- For `0 ≤ α`, for **every** `f : Lp ℂ 2 (besselMeasure1DSub α)` that is also in `L¹`,
`hankelTransform1D α hα f` agrees a.e. with `hankelIntegral1D α`. -/
theorem hankelTransform1D_eq_hankelIntegral1D_of_nonneg {α : ℝ} (hα : 0 ≤ α)
    (f : Lp ℂ 2 (besselMeasure1DSub α))
    (hf1 : Integrable (f : PosHalfLine → ℂ) (besselMeasure1DSub α)) :
    ⇑(hankelTransform1D α (by linarith) f) =ᵐ[besselMeasure1DSub α]
      fun ξ : PosHalfLine ↦
        hankelIntegral1D α (fun x ↦ if hx : 0 < x then f ⟨x, hx⟩ else 0) ξ.val := by
  have hα' : -1 < α := by linarith
  have hΓpos : 0 < Real.Gamma ((α + 1) / 2) := Real.Gamma_pos_of_pos (by linarith)
  set Ck : ℝ := (2 ^ ((α - 1) / 2) * Real.Gamma ((α + 1) / 2))⁻¹
  have hCk : 0 ≤ Ck := inv_nonneg.mpr (mul_nonneg (Real.rpow_nonneg two_pos.le _) hΓpos.le)
  let g : PosHalfLine → ℂ := fun ξ ↦
    hankelIntegral1D α (fun x ↦ if hx : 0 < x then f ⟨x, hx⟩ else 0) ξ.val
  have hsf : SigmaFinite (besselMeasure1DSub α) := sigmaFinite_besselMeasure1DSub hα'
  set N1 : ℝ := ∫ x : PosHalfLine, ‖f x‖ ∂(besselMeasure1DSub α)
  have hpt_bd (x ξ : PosHalfLine) :
      ‖f x * (hankelKernel1D α (x.val * ξ.val) : ℂ)‖ ≤ Ck * ‖f x‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm Ck]
    exact mul_le_mul_of_nonneg_left
      (abs_hankelKernel1D_le_const hα
        (mul_nonneg (Set.mem_Ioi.mp x.prop).le (Set.mem_Ioi.mp ξ.prop).le)) (norm_nonneg _)
  have hg_bound : ∀ ξ : PosHalfLine, ‖g ξ‖ ≤ (Ck * N1) * Real.exp (0 * ξ.val) := by
    intro ξ
    rw [show g ξ = ∫ x : PosHalfLine, f x * (hankelKernel1D α (x.val * ξ.val) : ℂ)
        ∂(besselMeasure1DSub α) from hankelIntegral1D_eq_besselMeasure1DSub_integral f ξ,
      zero_mul, Real.exp_zero, mul_one]
    have hint_n : Integrable (fun x : PosHalfLine ↦
        ‖f x * (hankelKernel1D α (x.val * ξ.val) : ℂ)‖) (besselMeasure1DSub α) :=
      (hf1.norm.const_mul Ck).mono'
        (((Lp.aestronglyMeasurable f).mul
          ((Complex.continuous_ofReal.measurable.comp ((measurable_hankelKernel1D α).comp
            (continuous_subtypeVal.measurable.mul_const ξ.val))).aestronglyMeasurable)).norm)
        (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hpt_bd x ξ)
    calc ‖∫ x : PosHalfLine, f x * (hankelKernel1D α (x.val * ξ.val) : ℂ)
            ∂(besselMeasure1DSub α)‖
        ≤ ∫ x : PosHalfLine, ‖f x * (hankelKernel1D α (x.val * ξ.val) : ℂ)‖
            ∂(besselMeasure1DSub α) := norm_integral_le_integral_norm _
      _ ≤ ∫ x : PosHalfLine, Ck * ‖f x‖ ∂(besselMeasure1DSub α) :=
          integral_mono hint_n (hf1.norm.const_mul Ck) fun x ↦ hpt_bd x ξ
      _ = Ck * N1 := integral_const_mul Ck _
  have hf_prod_int (n : ℕ) : Integrable (fun p : PosHalfLine × PosHalfLine ↦
      (laguerreBesselFun α n p.1.val : ℂ) *
        (f p.2 * (hankelKernel1D α (p.2.val * p.1.val) : ℂ)))
      ((besselMeasure1DSub α).prod (besselMeasure1DSub α)) := by
    have hsm : AEStronglyMeasurable (fun p : PosHalfLine × PosHalfLine ↦
        (laguerreBesselFun α n p.1.val : ℂ) *
          (f p.2 * (hankelKernel1D α (p.2.val * p.1.val) : ℂ)))
        ((besselMeasure1DSub α).prod (besselMeasure1DSub α)) :=
      ((Complex.continuous_ofReal.comp ((continuous_laguerreBesselFun α n).comp
        (continuous_subtypeVal.comp continuous_fst))).aestronglyMeasurable).mul
        (((Lp.aestronglyMeasurable f).comp_quasiMeasurePreserving
            Measure.quasiMeasurePreserving_snd).mul
          ((Complex.continuous_ofReal.measurable.comp ((measurable_hankelKernel1D α).comp
            ((continuous_subtypeVal.comp continuous_snd).measurable.mul
              (continuous_subtypeVal.comp continuous_fst).measurable))).aestronglyMeasurable))
    have hL1_norm : Integrable (fun ξ : PosHalfLine ↦ |laguerreBesselFun α n ξ.val|)
        (besselMeasure1DSub α) := by
      simpa using integrable_abs_laguerreBesselFun_mul_exp hα' n 0
    have hbd_prod (x ξ : PosHalfLine) :
        ‖(laguerreBesselFun α n ξ.val : ℂ) *
            (f x * (hankelKernel1D α (x.val * ξ.val) : ℂ))‖ ≤
          (Ck * ‖f x‖) * |laguerreBesselFun α n ξ.val| := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc |laguerreBesselFun α n ξ.val| * ‖f x * (hankelKernel1D α (x.val * ξ.val) : ℂ)‖
          ≤ |laguerreBesselFun α n ξ.val| * (Ck * ‖f x‖) :=
            mul_le_mul_of_nonneg_left (hpt_bd x ξ) (abs_nonneg _)
        _ = Ck * ‖f x‖ * |laguerreBesselFun α n ξ.val| := by ring
    have hsm_sl (x : PosHalfLine) : AEStronglyMeasurable (fun ξ : PosHalfLine ↦
        (laguerreBesselFun α n ξ.val : ℂ) *
          (f x * (hankelKernel1D α (x.val * ξ.val) : ℂ))) (besselMeasure1DSub α) :=
      ((Complex.continuous_ofReal.comp ((continuous_laguerreBesselFun α n).comp
        continuous_subtypeVal)).aestronglyMeasurable).mul
        (aestronglyMeasurable_const.mul (Complex.continuous_ofReal.measurable.comp
          ((measurable_hankelKernel1D α).comp
            (measurable_const.mul continuous_subtypeVal.measurable))).aestronglyMeasurable)
    rw [integrable_prod_iff' hsm]
    refine ⟨ae_of_all _ fun x ↦
      (hL1_norm.const_mul (Ck * ‖f x‖)).mono' (hsm_sl x) (ae_of_all _ fun ξ ↦ hbd_prod x ξ), ?_⟩
    set B : ℝ := Ck * ∫ ξ : PosHalfLine, |laguerreBesselFun α n ξ.val| ∂(besselMeasure1DSub α)
    refine (hf1.norm.const_mul B).mono'
      (hsm.norm.comp_measurePreserving Measure.measurePreserving_swap).integral_prod_right'
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    have hint_x : Integrable (fun ξ : PosHalfLine ↦
        ‖(laguerreBesselFun α n ξ.val : ℂ) *
          (f x * (hankelKernel1D α (x.val * ξ.val) : ℂ))‖) (besselMeasure1DSub α) :=
      (hL1_norm.const_mul (Ck * ‖f x‖)).mono' (hsm_sl x).norm
        (ae_of_all _ fun ξ ↦ by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hbd_prod x ξ)
    calc ∫ ξ : PosHalfLine, ‖(laguerreBesselFun α n ξ.val : ℂ) *
          (f x * (hankelKernel1D α (x.val * ξ.val) : ℂ))‖ ∂(besselMeasure1DSub α)
        ≤ ∫ ξ : PosHalfLine, (Ck * ‖f x‖) * |laguerreBesselFun α n ξ.val|
            ∂(besselMeasure1DSub α) :=
          integral_mono hint_x (hL1_norm.const_mul _) fun ξ ↦ hbd_prod x ξ
      _ = B * ‖f x‖ := by rw [integral_const_mul]; dsimp [B]; ring
  have hg_meas : AEStronglyMeasurable g (besselMeasure1DSub α) := by
    have hm := (hf_prod_int 0).aestronglyMeasurable.integral_prod_right'
    have hinv : AEStronglyMeasurable (fun ξ : PosHalfLine ↦
        (laguerreBesselFun α 0 ξ.val : ℂ)⁻¹) (besselMeasure1DSub α) :=
      ((Complex.continuous_ofReal.measurable.comp ((measurable_laguerreBesselFun α 0).comp
        continuous_subtypeVal.measurable)).inv).aestronglyMeasurable
    refine (hinv.mul hm).congr (ae_of_all _ fun ξ ↦ ?_)
    dsimp only [Pi.mul_apply]
    rw [integral_const_mul, ← mul_assoc, inv_mul_cancel₀ (laguerreBesselFun_zero_ne_zero hα' ξ.val),
      one_mul]
    exact (hankelIntegral1D_eq_besselMeasure1DSub_integral f ξ).symm
  have heq (n : ℕ) :
      ∫ ξ : PosHalfLine, (laguerreBesselFun α n ξ.val : ℂ) * g ξ ∂(besselMeasure1DSub α) =
        ∫ ξ : PosHalfLine, (laguerreBesselFun α n ξ.val : ℂ) * (hankelTransform1D α hα' f) ξ
          ∂(besselMeasure1DSub α) := by
    have hfub := integral_prod_symm _ (hf_prod_int n)
    rw [integral_prod _ (hf_prod_int n)] at hfub
    have hlhs : ∫ ξ : PosHalfLine, (laguerreBesselFun α n ξ.val : ℂ) * g ξ
          ∂(besselMeasure1DSub α) =
        ∫ ξ : PosHalfLine, ∫ x : PosHalfLine, (laguerreBesselFun α n ξ.val : ℂ) *
          (f x * (hankelKernel1D α (x.val * ξ.val) : ℂ)) ∂(besselMeasure1DSub α)
          ∂(besselMeasure1DSub α) :=
      integral_congr_ae (ae_of_all _ fun ξ ↦ by
        dsimp only
        rw [show g ξ = _ from hankelIntegral1D_eq_besselMeasure1DSub_integral f ξ,
          ← integral_const_mul])
    rw [hlhs, hfub, inner_laguerreBesselBasis_hankelTransform1D hα' f n]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    have hcomm : (fun ξ : PosHalfLine ↦ (laguerreBesselFun α n ξ.val : ℂ) *
          (f x * (hankelKernel1D α (x.val * ξ.val) : ℂ))) =
        fun ξ : PosHalfLine ↦ f x * ((laguerreBesselFun α n ξ.val : ℂ) *
          (hankelKernel1D α (ξ.val * x.val) : ℂ)) := by
      ext ξ; rw [mul_comm x.val ξ.val]; ring
    rw [hcomm, integral_const_mul, integral_besselMeasure1DSub_eq_setIntegral α
      (fun ξ ↦ (laguerreBesselFun α n ξ : ℂ) * (hankelKernel1D α (ξ * x.val) : ℂ))]
    have hre : (fun ξ : ℝ ↦ (ξ ^ α) • ((laguerreBesselFun α n ξ : ℂ) *
        (hankelKernel1D α (ξ * x.val) : ℂ))) =
        fun ξ : ℝ ↦ (laguerreBesselFun α n ξ : ℂ) * (hankelKernel1D α (ξ * x.val) : ℂ) *
          ((ξ ^ α : ℝ) : ℂ) := by
      ext ξ; rw [Complex.real_smul]; ring
    rw [hre, ← hankelIntegral1D_def,
      hankelIntegral1D_laguerreBesselFun hα' n (Set.mem_Ioi.mp x.prop).le]
  exact (eq_ae_of_integral_laguerreBesselFun_eq hα' hg_meas (ae_of_all _ hg_bound)
    (hankelTransform1D α hα' f) heq).symm

/-! ### 3. `N`-Dimensional Unitary Hankel Transform -/

/-- Canonical **`N`-dimensional unitary Hankel transform** on `Lp ℂ 2 (besselMeasure α)` for
`∀ j, -1 < α j`, diagonalizing in `laguerreBesselBasisPi α hα` with eigenvalues
`(-1)^{∑ j, n j}`. -/
def besselHankelTransform {N : ℕ} (α : Fin N → ℝ) (hα : ∀ j, -1 < α j) :
    Lp ℂ 2 (besselMeasure α) ≃ₗᵢ[ℂ] Lp ℂ 2 (besselMeasure α) :=
  (laguerreBesselBasisPi α hα).repr.trans
    ((signDiagEquiv (fun n : Fin N → ℕ ↦ ∑ j : Fin N, n j)).trans
      (laguerreBesselBasisPi α hα).repr.symm)

/-- Action of `besselHankelTransform` on the `n`-th product Laguerre–Bessel basis vector. -/
theorem besselHankelTransform_basis {N : ℕ} {α : Fin N → ℝ} (hα : ∀ j, -1 < α j) (n : Fin N → ℕ) :
    besselHankelTransform α hα (laguerreBesselBasisPi α hα n) =
      (-1 : ℂ) ^ (∑ j : Fin N, n j) • laguerreBesselBasisPi α hα n := by
  classical
  simp only [besselHankelTransform, LinearIsometryEquiv.trans_apply, HilbertBasis.repr_self]
  rw [signDiagEquiv_single, map_smul, HilbertBasis.repr_symm_single]

/-- `besselHankelTransform α hα` is an involution (`H_α (H_α f) = f`). -/
@[simp] theorem besselHankelTransform_involutive {N : ℕ} {α : Fin N → ℝ} (hα : ∀ j, -1 < α j)
    (f : Lp ℂ 2 (besselMeasure α)) :
    besselHankelTransform α hα (besselHankelTransform α hα f) = f := by
  simp [besselHankelTransform, signDiagEquiv_involutive]

/-- `(besselHankelTransform α hα).symm = besselHankelTransform α hα`. -/
@[simp] theorem besselHankelTransform_symm_eq {N : ℕ} {α : Fin N → ℝ} (hα : ∀ j, -1 < α j) :
    (besselHankelTransform α hα).symm = besselHankelTransform α hα := by
  refine LinearIsometryEquiv.ext fun f ↦ ?_
  apply (besselHankelTransform α hα).injective
  rw [LinearIsometryEquiv.apply_symm_apply, besselHankelTransform_involutive]

/-- **`N`-dimensional Plancherel identity**: `besselHankelTransform α hα` preserves `L²` norms. -/
theorem norm_besselHankelTransform {N : ℕ} {α : Fin N → ℝ} (hα : ∀ j, -1 < α j)
    (f : Lp ℂ 2 (besselMeasure α)) :
    ‖besselHankelTransform α hα f‖ = ‖f‖ :=
  (besselHankelTransform α hα).norm_map f

/-- Self-adjointness of `besselHankelTransform α hα`: `⟪H_α f, g⟫ = ⟪f, H_α g⟫`. -/
theorem inner_besselHankelTransform {N : ℕ} {α : Fin N → ℝ} (hα : ∀ j, -1 < α j)
    (f g : Lp ℂ 2 (besselMeasure α)) :
    ⟪besselHankelTransform α hα f, g⟫ = ⟪f, besselHankelTransform α hα g⟫ := by
  calc ⟪besselHankelTransform α hα f, g⟫
      = ⟪besselHankelTransform α hα f,
          besselHankelTransform α hα (besselHankelTransform α hα g)⟫ := by
        rw [besselHankelTransform_involutive]
    _ = ⟪f, besselHankelTransform α hα g⟫ :=
        (besselHankelTransform α hα).inner_map_map f (besselHankelTransform α hα g)

/-- On every product Laguerre–Bessel basis vector `laguerreBesselBasisPi α hα n`,
`besselHankelTransform` agrees a.e. with `hankelIntegral`. -/
theorem besselHankelTransform_eq_hankelIntegral_basis {N : ℕ} {α : Fin N → ℝ} (hα : ∀ j, -1 < α j)
    (n : Fin N → ℕ) :
    ⇑(besselHankelTransform α hα (laguerreBesselBasisPi α hα n)) =ᵐ[besselMeasure α]
      fun ξ : PosOrthant N ↦ hankelIntegral α (fun x ↦ (laguerreBesselFunPi α n x : ℂ)) ξ := by
  rw [besselHankelTransform_basis hα n]
  filter_upwards [Lp.coeFn_smul ((-1 : ℂ) ^ (∑ j : Fin N, n j)) (laguerreBesselBasisPi α hα n),
    coeFn_laguerreBesselBasisPi hα n] with ξ h1 h2
  rw [h1, Pi.smul_apply, smul_eq_mul, h2, hankelIntegral_laguerreBesselFunPi hα n ξ]

/-- On finite linear combinations of product Laguerre–Bessel basis vectors (a dense subspace of
`Lp ℂ 2 (besselMeasure α)`), `besselHankelTransform` agrees a.e. with `hankelIntegral`. -/
theorem besselHankelTransform_eq_hankelIntegral_finset_sum {N : ℕ} {α : Fin N → ℝ}
    (hα : ∀ j, -1 < α j) (s : Finset (Fin N → ℕ)) (c : (Fin N → ℕ) → ℂ) :
    ⇑(besselHankelTransform α hα (∑ n ∈ s, c n • laguerreBesselBasisPi α hα n)) =ᵐ[besselMeasure α]
      fun ξ : PosOrthant N ↦
        hankelIntegral α (fun x ↦ ∑ n ∈ s, c n * (laguerreBesselFunPi α n x : ℂ)) ξ := by
  have hlin : besselHankelTransform α hα (∑ n ∈ s, c n • laguerreBesselBasisPi α hα n) =
      ∑ n ∈ s, c n • besselHankelTransform α hα (laguerreBesselBasisPi α hα n) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun n _ ↦ map_smul _ _ _
  rw [hlin]
  have hae_sum : ⇑(∑ n ∈ s, c n • besselHankelTransform α hα (laguerreBesselBasisPi α hα n)) =ᵐ[
      besselMeasure α]
      fun ξ : PosOrthant N ↦ ∑ n ∈ s, c n *
        hankelIntegral α (fun x ↦ (laguerreBesselFunPi α n x : ℂ)) ξ := by
    have h1 := lp_coeFn_sum s
      (fun n ↦ c n • besselHankelTransform α hα (laguerreBesselBasisPi α hα n))
    have h2 : ∀ n ∈ s, ⇑(c n • besselHankelTransform α hα (laguerreBesselBasisPi α hα n)) =ᵐ[
        besselMeasure α]
        fun ξ : PosOrthant N ↦ c n *
          hankelIntegral α (fun x ↦ (laguerreBesselFunPi α n x : ℂ)) ξ := fun n _ ↦ by
      filter_upwards
        [Lp.coeFn_smul (c n) (besselHankelTransform α hα (laguerreBesselBasisPi α hα n)),
        besselHankelTransform_eq_hankelIntegral_basis hα n] with ξ hsm hbas
      rw [hsm, Pi.smul_apply, smul_eq_mul, hbas]
    filter_upwards [h1, (Filter.eventually_all_finset s).mpr h2] with ξ hsum hall
    rw [hsum]
    exact Finset.sum_congr rfl fun n hn ↦ hall n hn
  filter_upwards [hae_sum] with ξ hξ
  rw [hξ, hankelIntegral_def]
  have hint (n : Fin N → ℕ) : Integrable
      (fun x : PosOrthant N ↦ c n * ((laguerreBesselFunPi α n x : ℂ) * (hankelKernel α x ξ : ℂ)))
      (besselMeasure α) :=
    (integrable_laguerreBesselFunPi_mul_hankelKernel hα n ξ).const_mul (c n)
  have hfun : (fun x : PosOrthant N ↦
      (∑ n ∈ s, c n * (laguerreBesselFunPi α n x : ℂ)) * (hankelKernel α x ξ : ℂ)) =
      fun x : PosOrthant N ↦ ∑ n ∈ s, c n * ((laguerreBesselFunPi α n x : ℂ) *
        (hankelKernel α x ξ : ℂ)) := by
    ext x
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ ↦ by ring
  rw [hfun, integral_finsetSum _ fun n _ ↦ hint n]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [hankelIntegral_def, integral_const_mul]

/-- For **all** `∀ j, -1 < α j`, if `f : Lp ℂ 2 (besselMeasure α)` is also in `L¹` and vanishes
a.e. outside the box `{x | ∀ j, x_j ≤ R}`, then `besselHankelTransform α hα f` agrees a.e. with
`hankelIntegral α f`. -/
theorem besselHankelTransform_eq_hankelIntegral_of_boundedSupport {N : ℕ} {α : Fin N → ℝ}
    (hα : ∀ j, -1 < α j) (f : Lp ℂ 2 (besselMeasure α))
    (hf1 : Integrable (f : PosOrthant N → ℂ) (besselMeasure α))
    {R : ℝ}
    (hsupp : ∀ᵐ x : PosOrthant N ∂(besselMeasure α), (∃ j : Fin N, R < x.val j) → f x = 0) :
    ⇑(besselHankelTransform α hα f) =ᵐ[besselMeasure α]
      fun ξ : PosOrthant N ↦ hankelIntegral α (f : PosOrthant N → ℂ) ξ := by
  have hsf : SigmaFinite (besselMeasure α) := sigmaFinite_besselMeasure hα
  let Cj : Fin N → ℝ := fun j ↦
    (2 : ℝ) ^ (-((α j - 1) / 2)) / Real.Gamma ((α j + 1) / 2)
  have hCj (j : Fin N) : 0 ≤ Cj j :=
    div_nonneg (Real.rpow_nonneg two_pos.le _) (Real.Gamma_pos_of_pos (by linarith [hα j])).le
  let δj : Fin N → ℝ := fun j ↦ Real.sqrt (min ((α j + 1) / 2) 1)
  have hδj (j : Fin N) : 0 < δj j := Real.sqrt_pos.mpr (lt_min (by linarith [hα j]) zero_lt_one)
  set Ck : ℝ := ∏ j : Fin N, Cj j
  have hCk : 0 ≤ Ck := Finset.prod_nonneg fun j _ ↦ hCj j
  let A : Fin N → ℝ := fun j ↦ R / δj j
  set N1 : ℝ := ∫ x : PosOrthant N, ‖f x‖ ∂(besselMeasure α)
  let g : PosOrthant N → ℂ := fun ξ ↦ hankelIntegral α (f : PosOrthant N → ℂ) ξ
  have hkern_meas : Measurable (fun p : PosOrthant N × PosOrthant N ↦ hankelKernel α p.2 p.1) :=
    (measurable_hankelKernel α).comp measurable_swap
  have hpt_bd (x ξ : PosOrthant N) (hleR : ∀ j : Fin N, x.val j ≤ R) :
      ‖f x * (hankelKernel α x ξ : ℂ)‖ ≤ (Ck * ∏ j : Fin N, Real.exp (A j * ξ.val j)) * ‖f x‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hankelKernel_def, Finset.abs_prod]
    have hprod_le : ∏ j : Fin N, |hankelKernel1D (α j) (x.val j * ξ.val j)| ≤
        ∏ j : Fin N, (Cj j * Real.exp (A j * ξ.val j)) := by
      refine Finset.prod_le_prod₀ (fun j _ ↦ abs_nonneg _) fun j _ ↦ ?_
      have hx0 : 0 ≤ x.val j := (x.prop j).le
      have hξ0 : 0 ≤ ξ.val j := (ξ.prop j).le
      have hbd := abs_hankelKernel1D_le_exp (hα j) (mul_nonneg hx0 hξ0)
      have hexp_le : Real.exp (x.val j * ξ.val j / δj j) ≤ Real.exp (A j * ξ.val j) := by
        refine Real.exp_le_exp.mpr ?_
        rw [mul_div_right_comm]
        exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hleR j) (hδj j).le) hξ0
      exact hbd.trans (mul_le_mul_of_nonneg_left hexp_le (hCj j))
    calc ‖f x‖ * ∏ j : Fin N, |hankelKernel1D (α j) (x.val j * ξ.val j)|
        ≤ ‖f x‖ * ∏ j : Fin N, (Cj j * Real.exp (A j * ξ.val j)) :=
          mul_le_mul_of_nonneg_left hprod_le (norm_nonneg _)
      _ = (Ck * ∏ j : Fin N, Real.exp (A j * ξ.val j)) * ‖f x‖ := by
          rw [Finset.prod_mul_distrib]; ring
  have hg_bound : ∀ ξ : PosOrthant N,
      ‖g ξ‖ ≤ (Ck * N1) * ∏ j : Fin N, Real.exp (A j * ξ.val j) := by
    intro ξ
    have hae_le : ∀ᵐ x : PosOrthant N ∂(besselMeasure α),
        ‖f x * (hankelKernel α x ξ : ℂ)‖ ≤
          (Ck * ∏ j : Fin N, Real.exp (A j * ξ.val j)) * ‖f x‖ := by
      filter_upwards [hsupp] with x hx
      by_cases hex : ∃ j : Fin N, R < x.val j
      · simp [hx hex]
      · push Not at hex
        exact hpt_bd x ξ hex
    have hint_n : Integrable (fun x : PosOrthant N ↦ ‖f x * (hankelKernel α x ξ : ℂ)‖)
        (besselMeasure α) := by
      refine (hf1.norm.const_mul (Ck * ∏ j : Fin N, Real.exp (A j * ξ.val j))).mono'
        (((Lp.aestronglyMeasurable f).mul
          (Complex.continuous_ofReal.measurable.comp
            (hkern_meas.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable).norm)
        ?_
      filter_upwards [hae_le] with x hx
      rwa [Real.norm_of_nonneg (norm_nonneg _)]
    calc ‖g ξ‖ ≤ ∫ x : PosOrthant N, ‖f x * (hankelKernel α x ξ : ℂ)‖ ∂(besselMeasure α) :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ x : PosOrthant N, (Ck * ∏ j : Fin N, Real.exp (A j * ξ.val j)) * ‖f x‖
            ∂(besselMeasure α) := integral_mono_ae hint_n (hf1.norm.const_mul _) hae_le
      _ = (Ck * N1) * ∏ j : Fin N, Real.exp (A j * ξ.val j) := by rw [integral_const_mul]; ring
  have hf_prod_int (n : Fin N → ℕ) : Integrable (fun p : PosOrthant N × PosOrthant N ↦
      (laguerreBesselFunPi α n p.1 : ℂ) * (f p.2 * (hankelKernel α p.2 p.1 : ℂ)))
      ((besselMeasure α).prod (besselMeasure α)) := by
    have hsm : AEStronglyMeasurable (fun p : PosOrthant N × PosOrthant N ↦
        (laguerreBesselFunPi α n p.1 : ℂ) * (f p.2 * (hankelKernel α p.2 p.1 : ℂ)))
        ((besselMeasure α).prod (besselMeasure α)) :=
      ((Complex.continuous_ofReal.measurable.comp
        ((measurable_laguerreBesselFunPi α n).comp measurable_fst)).aestronglyMeasurable).mul
        (((Lp.aestronglyMeasurable f).comp_quasiMeasurePreserving
            Measure.quasiMeasurePreserving_snd).mul
          (Complex.continuous_ofReal.measurable.comp hkern_meas).aestronglyMeasurable)
    have hdom_ξ := integrable_abs_laguerreBesselFunPi_mul_exp hα n A
    have hbd_prod (x ξ : PosOrthant N) (hleR : ∀ j : Fin N, x.val j ≤ R) :
        ‖(laguerreBesselFunPi α n ξ : ℂ) * (f x * (hankelKernel α x ξ : ℂ))‖ ≤
          (Ck * ‖f x‖) *
            (|laguerreBesselFunPi α n ξ| * ∏ j : Fin N, Real.exp (A j * ξ.val j)) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc |laguerreBesselFunPi α n ξ| * ‖f x * (hankelKernel α x ξ : ℂ)‖
          ≤ |laguerreBesselFunPi α n ξ| *
              ((Ck * ∏ j : Fin N, Real.exp (A j * ξ.val j)) * ‖f x‖) :=
            mul_le_mul_of_nonneg_left (hpt_bd x ξ hleR) (abs_nonneg _)
        _ = Ck * ‖f x‖ * (|laguerreBesselFunPi α n ξ| * ∏ j : Fin N, Real.exp (A j * ξ.val j)) := by
            ring
    have hsm_sl (x : PosOrthant N) : AEStronglyMeasurable (fun ξ : PosOrthant N ↦
        (laguerreBesselFunPi α n ξ : ℂ) * (f x * (hankelKernel α x ξ : ℂ)))
        (besselMeasure α) :=
      ((Complex.continuous_ofReal.measurable.comp
        (measurable_laguerreBesselFunPi α n)).aestronglyMeasurable).mul
        (aestronglyMeasurable_const.mul (Complex.continuous_ofReal.measurable.comp
          (hkern_meas.comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable)
    rw [integrable_prod_iff' hsm]
    refine ⟨?_, ?_⟩
    · filter_upwards [hsupp] with x hx
      by_cases hex : ∃ j : Fin N, R < x.val j
      · have h0 : (fun ξ : PosOrthant N ↦
            (laguerreBesselFunPi α n ξ : ℂ) * (f x * (hankelKernel α x ξ : ℂ))) = 0 := by
          ext ξ; simp [hx hex]
        rw [h0]; exact integrable_zero _ _ _
      · push Not at hex
        exact (hdom_ξ.const_mul (Ck * ‖f x‖)).mono' (hsm_sl x)
          (ae_of_all _ fun ξ ↦ hbd_prod x ξ hex)
    · set B : ℝ := Ck * ∫ ξ : PosOrthant N,
          |laguerreBesselFunPi α n ξ| * ∏ j : Fin N, Real.exp (A j * ξ.val j) ∂(besselMeasure α)
      refine (hf1.norm.const_mul B).mono'
        (hsm.norm.comp_measurePreserving Measure.measurePreserving_swap).integral_prod_right' ?_
      filter_upwards [hsupp] with x hx
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      by_cases hex : ∃ j : Fin N, R < x.val j
      · simp [hx hex]
      · push Not at hex
        have hint_x : Integrable (fun ξ : PosOrthant N ↦
            ‖(laguerreBesselFunPi α n ξ : ℂ) * (f x * (hankelKernel α x ξ : ℂ))‖)
            (besselMeasure α) :=
          (hdom_ξ.const_mul (Ck * ‖f x‖)).mono' (hsm_sl x).norm
            (ae_of_all _ fun ξ ↦ by
              rw [Real.norm_of_nonneg (norm_nonneg _)]
              exact hbd_prod x ξ hex)
        calc ∫ ξ : PosOrthant N,
              ‖(laguerreBesselFunPi α n ξ : ℂ) * (f x * (hankelKernel α x ξ : ℂ))‖
              ∂(besselMeasure α)
            ≤ ∫ ξ : PosOrthant N, (Ck * ‖f x‖) *
                (|laguerreBesselFunPi α n ξ| * ∏ j : Fin N, Real.exp (A j * ξ.val j))
                ∂(besselMeasure α) :=
              integral_mono hint_x (hdom_ξ.const_mul _) fun ξ ↦ hbd_prod x ξ hex
          _ = B * ‖f x‖ := by rw [integral_const_mul]; dsimp [B]; ring
  have hg_meas : AEStronglyMeasurable g (besselMeasure α) := by
    have hm := (hf_prod_int 0).aestronglyMeasurable.integral_prod_right'
    have hinv : AEStronglyMeasurable (fun ξ : PosOrthant N ↦
        (laguerreBesselFunPi α 0 ξ : ℂ)⁻¹) (besselMeasure α) :=
      ((Complex.continuous_ofReal.measurable.comp
        (measurable_laguerreBesselFunPi α 0)).inv).aestronglyMeasurable
    refine (hinv.mul hm).congr (ae_of_all _ fun ξ ↦ ?_)
    have hne : (laguerreBesselFunPi α 0 ξ : ℂ) ≠ 0 := by
      rw [laguerreBesselFunPi_def, Complex.ofReal_prod]
      exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ laguerreBesselFun_zero_ne_zero (hα j) (ξ.val j)
    dsimp only [Pi.mul_apply, g]
    rw [integral_const_mul, ← mul_assoc, inv_mul_cancel₀ hne, one_mul, hankelIntegral_def]
  have heq (n : Fin N → ℕ) :
      ∫ ξ : PosOrthant N, (laguerreBesselFunPi α n ξ : ℂ) * g ξ ∂(besselMeasure α) =
        ∫ ξ : PosOrthant N, (laguerreBesselFunPi α n ξ : ℂ) * (besselHankelTransform α hα f) ξ
          ∂(besselMeasure α) := by
    have hfub := integral_prod_symm _ (hf_prod_int n)
    rw [integral_prod _ (hf_prod_int n)] at hfub
    have hlhs : ∫ ξ : PosOrthant N, (laguerreBesselFunPi α n ξ : ℂ) * g ξ ∂(besselMeasure α) =
        ∫ ξ : PosOrthant N, ∫ x : PosOrthant N,
          (laguerreBesselFunPi α n ξ : ℂ) * (f x * (hankelKernel α x ξ : ℂ))
          ∂(besselMeasure α) ∂(besselMeasure α) :=
      integral_congr_ae (ae_of_all _ fun ξ ↦ by
        dsimp only [g]; rw [hankelIntegral_def, ← integral_const_mul])
    have hL2 := inner_besselHankelTransform hα (laguerreBesselBasisPi α hα n) f
    rw [besselHankelTransform_basis hα n, L2.inner_def, L2.inner_def] at hL2
    have hlhs_l2 : ∫ x : PosOrthant N,
          ⟪((-1 : ℂ) ^ (∑ j : Fin N, n j) • laguerreBesselBasisPi α hα n) x, f x⟫
          ∂(besselMeasure α) =
        ∫ x : PosOrthant N, f x *
          ((-1 : ℂ) ^ (∑ j : Fin N, n j) * (laguerreBesselFunPi α n x : ℂ))
          ∂(besselMeasure α) := by
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_smul ((-1 : ℂ) ^ (∑ j : Fin N, n j))
        (laguerreBesselBasisPi α hα n), coeFn_laguerreBesselBasisPi hα n] with x h1 h2
      have hconj : (starRingEnd ℂ) ((-1 : ℂ) ^ (∑ j : Fin N, n j)) =
          (-1 : ℂ) ^ (∑ j : Fin N, n j) := by
        have : (-1 : ℂ) ^ (∑ j : Fin N, n j) = (((-1 : ℝ) ^ (∑ j : Fin N, n j) : ℝ) : ℂ) := by
          push_cast; rfl
        rw [this, Complex.conj_ofReal]
      rw [h1, Pi.smul_apply, smul_eq_mul, h2, RCLike.inner_apply, map_mul,
        Complex.conj_ofReal, hconj]
    have hrhs_l2 : ∫ ξ : PosOrthant N,
          ⟪(laguerreBesselBasisPi α hα n) ξ, (besselHankelTransform α hα f) ξ⟫ ∂(besselMeasure α) =
        ∫ ξ : PosOrthant N, (laguerreBesselFunPi α n ξ : ℂ) * (besselHankelTransform α hα f) ξ
          ∂(besselMeasure α) := by
      refine integral_congr_ae ?_
      filter_upwards [coeFn_laguerreBesselBasisPi hα n] with ξ h1
      rw [h1, RCLike.inner_apply, Complex.conj_ofReal, mul_comm]
    rw [hlhs_l2, hrhs_l2] at hL2
    rw [hlhs, hfub, ← hL2]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    have hcomm : (fun ξ : PosOrthant N ↦
          (laguerreBesselFunPi α n ξ : ℂ) * (f x * (hankelKernel α x ξ : ℂ))) =
        fun ξ : PosOrthant N ↦
          f x * ((laguerreBesselFunPi α n ξ : ℂ) * (hankelKernel α ξ x : ℂ)) := by
      ext ξ; rw [hankelKernel_comm]; ring
    rw [hcomm, integral_const_mul, ← hankelIntegral_def, hankelIntegral_laguerreBesselFunPi hα n x]
  exact (eq_ae_of_integral_laguerreBesselFunPi_eq hα hg_meas (ae_of_all _ hg_bound)
    (besselHankelTransform α hα f) heq).symm

/-- Euclidean-ball corollary of `besselHankelTransform_eq_hankelIntegral_of_boundedSupport`: if
`f ∈ L¹ ∩ L²` vanishes a.e. where `R < ‖x.val‖`, then `besselHankelTransform α hα f` agrees a.e.
with `hankelIntegral α f`. -/
theorem besselHankelTransform_eq_hankelIntegral_of_boundedNorm {N : ℕ} {α : Fin N → ℝ}
    (hα : ∀ j, -1 < α j) (f : Lp ℂ 2 (besselMeasure α))
    (hf1 : Integrable (f : PosOrthant N → ℂ) (besselMeasure α))
    {R : ℝ}
    (hsupp : ∀ᵐ x : PosOrthant N ∂(besselMeasure α), R < ‖x.val‖ → f x = 0) :
    ⇑(besselHankelTransform α hα f) =ᵐ[besselMeasure α]
      fun ξ : PosOrthant N ↦ hankelIntegral α (f : PosOrthant N → ℂ) ξ := by
  refine besselHankelTransform_eq_hankelIntegral_of_boundedSupport hα f hf1 (R := R) ?_
  filter_upwards [hsupp] with x hx hex
  rcases hex with ⟨j, hj⟩
  have hle : x.val j ≤ ‖x.val‖ := by
    have h := PiLp.norm_apply_le x.val j
    rwa [Real.norm_of_nonneg (x.prop j).le] at h
  exact hx (lt_of_lt_of_le hj hle)

/-! ### 4. Unnormalized Hankel Factor Witness -/

/-- Normalization factor `2^{(α - 1)/2} Γ((α + 1)/2)` relating the unnormalized Bessel–Hankel
integral kernel to the unitary Hankel kernel `hankelKernel1D`. -/
def unnormalizedHankelFactor (α : ℝ) : ℝ :=
  2 ^ ((α - 1) / 2) * Real.Gamma ((α + 1) / 2)

/-- Definitional unfolding of `unnormalizedHankelFactor`. -/
theorem unnormalizedHankelFactor_def (α : ℝ) :
    unnormalizedHankelFactor α = 2 ^ ((α - 1) / 2) * Real.Gamma ((α + 1) / 2) := rfl

/-- At `α = 0`, `unnormalizedHankelFactor 0 = √(π / 2)`. -/
@[simp] theorem unnormalizedHankelFactor_zero :
    unnormalizedHankelFactor 0 = Real.sqrt (Real.pi / 2) := by
  rw [unnormalizedHankelFactor_def]
  norm_num [Real.Gamma_one_half_eq]
  rw [Real.rpow_neg two_pos.le, ← Real.sqrt_eq_rpow]
  ring

/-- `unnormalizedHankelFactor 0 ≠ 1`. -/
theorem unnormalizedHankelFactor_zero_ne_one : unnormalizedHankelFactor 0 ≠ 1 := by
  rw [unnormalizedHankelFactor_zero]
  intro h
  have hsq : Real.sqrt (Real.pi / 2) ^ 2 = 1 ^ 2 := by rw [h]
  rw [Real.sq_sqrt (by positivity), one_pow] at hsq
  linarith [Real.pi_gt_three]

/-- Explicit unnormalized cosine integral at `α = 0`:
`∫ x in Ioi 0, exp (-x^2 / 2) * cos (x * ξ) = √(π / 2) * exp (-ξ^2 / 2)`. -/
theorem integral_exp_neg_half_sq_mul_cos {ξ : ℝ} (hξ : 0 ≤ ξ) :
    ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x ^ 2 / 2) * Real.cos (x * ξ) =
      Real.sqrt (Real.pi / 2) * Real.exp (-ξ ^ 2 / 2) := by
  have h := integral_exp_neg_mul_sq_mul_hankelKernel1D (α := 0) (a := 1 / 2) (ξ := ξ)
    (by norm_num) (by norm_num) hξ
  have hlhs : ∫ x in Set.Ioi (0 : ℝ),
        Real.exp (-(1 / 2) * x ^ 2) * hankelKernel1D 0 (x * ξ) * x ^ (0 : ℝ) =
      Real.sqrt (2 / Real.pi) *
        ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x ^ 2 / 2) * Real.cos (x * ξ) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    have hx0 : 0 ≤ x := (Set.mem_Ioi.mp hx).le
    rw [hankelKernel1D_zero_param (mul_nonneg hx0 hξ), Real.rpow_zero, mul_one,
      show -(1 / 2 : ℝ) * x ^ 2 = -x ^ 2 / 2 by ring]
    ring
  rw [hlhs] at h
  have hrhs : (2 * (1 / 2 : ℝ)) ^ (-(0 + 1 : ℝ) / 2) *
        Real.exp (-ξ ^ 2 / (4 * (1 / 2 : ℝ))) = Real.exp (-ξ ^ 2 / 2) := by
    have h1 : (2 * (1 / 2 : ℝ)) = 1 := by norm_num
    have h2 : -ξ ^ 2 / (4 * (1 / 2 : ℝ)) = -ξ ^ 2 / 2 := by ring
    rw [h1, Real.one_rpow, one_mul, h2]
  rw [hrhs] at h
  have hinv : Real.sqrt (Real.pi / 2) * Real.sqrt (2 / Real.pi) = 1 := by
    rw [← Real.sqrt_mul (by positivity)]
    have : Real.pi / 2 * (2 / Real.pi) = 1 := by field_simp
    rw [this, Real.sqrt_one]
  calc ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x ^ 2 / 2) * Real.cos (x * ξ)
      = Real.sqrt (Real.pi / 2) * (Real.sqrt (2 / Real.pi) *
          ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x ^ 2 / 2) * Real.cos (x * ξ)) := by
        rw [← mul_assoc, hinv, one_mul]
    _ = Real.sqrt (Real.pi / 2) * Real.exp (-ξ ^ 2 / 2) := by rw [h]

/-- Non-unitarity witness at `α = 0`: the unnormalized cosine transform `f ↦ ∫₀^∞ f(x) cos(x ξ) dx`
scales the `L²(Ioi 0)` norm squared of `f(x) = exp (-x^2 / 2)` by `π / 2 ≠ 1`, proving that the
unitary normalization factor `(unnormalizedHankelFactor α)⁻¹` is strictly necessary for Plancherel
isometry. -/
theorem unnormalizedHankel_not_isometry_zero :
    ∫ ξ in Set.Ioi (0 : ℝ),
        (∫ x in Set.Ioi (0 : ℝ), Real.exp (-x ^ 2 / 2) * Real.cos (x * ξ)) ^ 2 ≠
      ∫ x in Set.Ioi (0 : ℝ), (Real.exp (-x ^ 2 / 2)) ^ 2 := by
  have hcongr : ∫ ξ in Set.Ioi (0 : ℝ),
        (∫ x in Set.Ioi (0 : ℝ), Real.exp (-x ^ 2 / 2) * Real.cos (x * ξ)) ^ 2 =
      (Real.pi / 2) * ∫ ξ in Set.Ioi (0 : ℝ), (Real.exp (-ξ ^ 2 / 2)) ^ 2 := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun ξ hξ ↦ ?_
    rw [integral_exp_neg_half_sq_mul_cos (Set.mem_Ioi.mp hξ).le, mul_pow,
      Real.sq_sqrt (by positivity)]
  rw [hcongr]
  have hI_pos : 0 < ∫ x in Set.Ioi (0 : ℝ), (Real.exp (-x ^ 2 / 2)) ^ 2 := by
    have heq : (fun x : ℝ ↦ (Real.exp (-x ^ 2 / 2)) ^ 2) =
        fun x ↦ x ^ (0 : ℝ) * Real.exp (-(1 : ℝ) * x ^ 2) := by
      ext x; rw [Real.rpow_zero, one_mul, ← Real.exp_natCast_mul]; congr 1; ring
    rw [heq, integral_rpow_mul_exp_neg_mul_sq_Ioi (by norm_num : (-1 : ℝ) < 0) zero_lt_one]
    simp only [zero_add, Real.Gamma_one_half_eq, Real.one_rpow]
    positivity
  intro heq
  have hpi : Real.pi / 2 = 1 := mul_right_cancel₀ hI_pos.ne' (by simpa using heq)
  linarith [Real.pi_gt_three]

end MeasureTheory
