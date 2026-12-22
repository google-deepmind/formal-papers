module

public import PaperLib.Analysis.Sobolev.AddCircle.Basic
public import TauCeti.Analysis.Sobolev.Circle.Rotation

import Mathlib.MeasureTheory.Function.Holder
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.Sobolev.Circle.Algebra

/-!
# Continuous Representatives, Calculus, Symmetries, and Algebra on `AddCircle.Sobolev`

This module develops continuous representatives, classical `C^k` regularity, spatial means,
constant and trigonometric modes, isometric circle symmetries, and Sobolev multiplication on the
real integer-order periodic Hilbert Sobolev space `AddCircle.Sobolev T m` (`[Fact (0 < T)]`):

1. **Continuous representatives and classical `C^k` regularity (`1 ≤ m`)**:
   Every `u : Sobolev T m` with `1 ≤ m` has a real-valued continuous representative
   `toContinuousMap T hm u : C(AddCircle T, ℝ)` coinciding almost everywhere with `toLp T m u`,
   differentiable along `ℝ → AddCircle T` when `u : Sobolev T (m + 1)`, and `ContDiff ℝ k`
   whenever `k + 1 ≤ m`.
2. **Spatial mean, constants, fluctuations, and trigonometric modes**:
   `meanCLM T m`, `constCLM T m`, `fluctCLM T m`, and the real cosine/sine modes
   `cosMode T m l`, `sinMode T m l` (`l : ℕ`) with exact norms, orthogonality, and derivative
   formulas.
3. **Translations, reflections, and Sobolev products**:
   Isometric circle translations `shift T m θ` (with `C^1` flow differentiability along
   `t ↦ shift T m (c * t) u` for `u : Sobolev T (m + 1)`), isometric reflection `reflect T m`,
   continuous bilinear multiplication `mulCLM T hm` on `Sobolev T m` (`1 ≤ m`) satisfying the
   Leibniz rule, and bounded `H^1 × H^0 → H^0` multiplication `mulL2CLM T`.

## Main declarations

* Continuous representatives and `C^k` lifts:
  `AddCircle.Sobolev.toContinuousMap`, `AddCircle.Sobolev.toContinuousMap_apply`,
  `AddCircle.Sobolev.ofReal_toContinuousMap_apply`,
  `AddCircle.Sobolev.toContinuousMap_injective`, `AddCircle.Sobolev.toContinuousMap_inclusion`,
  `AddCircle.Sobolev.ae_toLp_eq_toContinuousMap`,
  `AddCircle.Sobolev.integral_toLp_eq_integral_toContinuousMap`,
  `AddCircle.Sobolev.hasDerivAt_toContinuousMap`,
  `AddCircle.Sobolev.contDiff_toContinuousMap_coe`.
* Mean, constants, fluctuations, and trigonometric modes:
  `AddCircle.Sobolev.meanCLM`, `AddCircle.Sobolev.meanCLM_def`,
  `AddCircle.Sobolev.meanCLM_eq_integral_toLp`,
  `AddCircle.Sobolev.meanCLM_eq_integral_toContinuousMap`,
  `AddCircle.Sobolev.meanCLM_inclusion`, `AddCircle.Sobolev.meanCLM_derivCLM`,
  `AddCircle.Sobolev.constCLM`, `AddCircle.Sobolev.fluctCLM`,
  `AddCircle.Sobolev.cosMode`, `AddCircle.Sobolev.sinMode`,
  `AddCircle.Sobolev.inner_cosMode_cosMode`, `AddCircle.Sobolev.inner_sinMode_sinMode`,
  `AddCircle.Sobolev.inner_cosMode_sinMode`.
* Symmetries and products:
  `AddCircle.Sobolev.shift`, `AddCircle.Sobolev.hasDerivAt_shift_line`,
  `AddCircle.Sobolev.reflect`, `AddCircle.Sobolev.mulCLM`,
  `AddCircle.Sobolev.derivCLM_mulCLM`, `AddCircle.Sobolev.mulL2CLM`,
  `AddCircle.Sobolev.toLp_mulL2CLM_ae`, `AddCircle.Sobolev.mulL2CLM_inclusion_right`,
  `AddCircle.Sobolev.shift_mulL2CLM`.

## References

* Masashi Aiki, Mitsuo Higaki, *Lyapunov Unstable Motion Bifurcating from a Circular Vortex
  Filament*, arXiv:2604.15655 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Topology
open scoped ENNReal InnerProductSpace Real

namespace AddCircle

namespace Sobolev

/-! ### Continuous Representatives (`1 ≤ m`) and Classical `C^k` Regularity -/

section Continuous

private theorem half_lt_natCast {m : ℕ} (hm : 1 ≤ m) : (1 : ℝ) / 2 < (m : ℝ) := by
  have h : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm; linarith

private theorem star_fourier_apply (T : ℝ) (n : ℤ) (x : AddCircle T) :
    star (fourier n x) = fourier (-n) x := by
  rw [RCLike.star_def, fourier_neg]

/-- For `1 ≤ m`, the complex continuous representative of `u : Sobolev T m` is real-valued
everywhere on `AddCircle T`. -/
theorem im_toContinuousMap_toCircleSobolev_eq_zero (T : ℝ) [Fact (0 < T)] {m : ℕ}
    (hm : 1 ≤ m) (u : Sobolev T m) (x : AddCircle T) :
    (TauCeti.CircleSobolev.toContinuousMap T
      (by have : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm; linarith)
      u.toCircleSobolev x).im = 0 := by
  have hs : (1 : ℝ) / 2 < (m : ℝ) := half_lt_natCast hm
  have hstar :
      star (TauCeti.CircleSobolev.toContinuousMap T hs u.toCircleSobolev x) =
        TauCeti.CircleSobolev.toContinuousMap T hs u.toCircleSobolev x := by
    rw [TauCeti.CircleSobolev.toContinuousMap_apply]
    change Complex.conjCLE (∑' n : ℤ, fourier n x • u.toCircleSobolev.coeff n) = _
    rw [Complex.conjCLE.map_tsum]
    have hcongr :
        (∑' n : ℤ, Complex.conjCLE (fourier n x • u.toCircleSobolev.coeff n)) =
          ∑' n : ℤ, fourier ((Equiv.neg ℤ) n) x • u.toCircleSobolev.coeff ((Equiv.neg ℤ) n) := by
      refine tsum_congr fun n ↦ ?_
      change star (fourier n x * u.toCircleSobolev.coeff n) =
        fourier (-n) x * u.toCircleSobolev.coeff (-n)
      rw [star_mul', mul_comm, star_fourier_apply, u.coeff_neg_eq_conj n, mul_comm]
    rw [hcongr]
    exact (Equiv.neg ℤ).tsum_eq fun n ↦ fourier n x • u.toCircleSobolev.coeff n
  have him := congrArg Complex.im hstar
  simp only [RCLike.star_def, Complex.conj_im] at him; linarith

private def reContinuousMapLM (T : ℝ) : C(AddCircle T, ℂ) →ₗ[ℝ] C(AddCircle T, ℝ) where
  toFun F := ⟨fun x ↦ (F x).re, Complex.continuous_re.comp F.continuous⟩
  map_add' F G := by ext x; simp
  map_smul' r F := by ext x; simp

private def reContinuousMapCLM (T : ℝ) [Fact (0 < T)] :
    C(AddCircle T, ℂ) →L[ℝ] C(AddCircle T, ℝ) :=
  (reContinuousMapLM T).mkContinuous 1 fun F ↦ by
    rw [one_mul]
    refine (ContinuousMap.norm_le (reContinuousMapLM T F) (norm_nonneg F)).2 fun x ↦ ?_
    exact (Complex.abs_re_le_norm (F x)).trans (ContinuousMap.norm_coe_le_norm F x)

/-- Continuous real-valued representative of `u : Sobolev T m` for `1 ≤ m`, obtained as the
real part of `TauCeti.CircleSobolev.toContinuousMap`. -/
def toContinuousMap (T : ℝ) [Fact (0 < T)] {m : ℕ} (hm : 1 ≤ m) :
    Sobolev T m →L[ℝ] C(AddCircle T, ℝ) :=
  (reContinuousMapCLM T).comp
    (((TauCeti.CircleSobolev.toContinuousMap T (half_lt_natCast hm)).restrictScalars ℝ).comp
      (toCircleSobolevCLM T m))

/-- Pointwise evaluation of `toContinuousMap` as the real part of the complex Fourier series. -/
theorem toContinuousMap_apply (T : ℝ) [Fact (0 < T)] {m : ℕ} (hm : 1 ≤ m) (u : Sobolev T m)
    (x : AddCircle T) :
    toContinuousMap T hm u x =
      (TauCeti.CircleSobolev.toContinuousMap T
        (by have : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm; linarith)
        u.toCircleSobolev x).re := by
  simp [toContinuousMap, reContinuousMapCLM, reContinuousMapLM]

/-- Coercing `toContinuousMap T hm u x : ℝ` to `ℂ` recovers
`TauCeti.CircleSobolev.toContinuousMap` at `u.toCircleSobolev`. -/
theorem ofReal_toContinuousMap_apply (T : ℝ) [Fact (0 < T)] {m : ℕ} (hm : 1 ≤ m)
    (u : Sobolev T m) (x : AddCircle T) :
    ((toContinuousMap T hm u x : ℝ) : ℂ) =
      TauCeti.CircleSobolev.toContinuousMap T
        (by have : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm; linarith)
        u.toCircleSobolev x := by
  rw [toContinuousMap_apply]
  exact Complex.ext rfl (im_toContinuousMap_toCircleSobolev_eq_zero T hm u x).symm

/-- `toContinuousMap T hm` is injective for `1 ≤ m`. -/
theorem toContinuousMap_injective (T : ℝ) [Fact (0 < T)] {m : ℕ} (hm : 1 ≤ m) :
    Function.Injective (toContinuousMap T hm : Sobolev T m → C(AddCircle T, ℝ)) := by
  intro u v huv; apply toCircleSobolev_injective
  refine TauCeti.CircleSobolev.toContinuousMap_injective T (half_lt_natCast hm) ?_
  ext x
  rw [← ofReal_toContinuousMap_apply T hm u x, ← ofReal_toContinuousMap_apply T hm v x, huv]

@[simp]
theorem toContinuousMap_inclusion (T : ℝ) [Fact (0 < T)] {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁)
    (h : m₁ ≤ m₂) (u : Sobolev T m₂) :
    toContinuousMap T hm₁ (inclusion h u) = toContinuousMap T (hm₁.trans h) u := by
  ext x
  rw [toContinuousMap_apply, toContinuousMap_apply, toCircleSobolev_inclusion,
    TauCeti.CircleSobolev.toContinuousMap_inclusion]

/-- Fourier coefficients of `(equivLpZero T).symm g` equal the complex Fourier coefficients of
`x ↦ (g x : ℂ)`. -/
theorem coeff_equivLpZero_symm (T : ℝ) [Fact (0 < T)]
    (g : Lp ℝ 2 (volume : Measure (AddCircle T))) (n : ℤ) :
    ((equivLpZero T).symm g).coeff n =
      fourierCoeff (fun x : AddCircle T ↦ (g x : ℂ)) n := by
  let gHaar : Lp ℝ 2 (AddCircle.haarAddCircle (T := T)) :=
    (memLp_haar_of_volume T (Lp.memLp g)).toLp (⇑g)
  let F : Lp ℂ 2 (AddCircle.haarAddCircle (T := T)) :=
    Complex.ofRealCLM.compLpL 2 AddCircle.haarAddCircle gHaar
  have hcoeff : ((equivLpZero T).symm g).coeff n =
      ((TauCeti.CircleSobolev.toLpₗᵢ T).symm F).coeff n := rfl
  rw [hcoeff, TauCeti.CircleSobolev.coeff_toLpₗᵢ_symm]
  have hae : (F : AddCircle T → ℂ) =ᵐ[AddCircle.haarAddCircle] fun x ↦ (g x : ℂ) := by
    filter_upwards [ContinuousLinearMap.coeFn_compLpL Complex.ofRealCLM gHaar,
      MemLp.coeFn_toLp (memLp_haar_of_volume T (Lp.memLp g))] with x h1 h2
    rw [h1, Complex.ofRealCLM_apply, h2]
  exact congrFun (fourierCoeff_congr_ae hae) n

/-- The complex Fourier coefficients of `toLp T m u` match `u.coeff`. -/
theorem fourierCoeff_toLp (T : ℝ) [Fact (0 < T)] (m : ℕ) (u : Sobolev T m) (n : ℤ) :
    fourierCoeff (fun x : AddCircle T ↦ (toLp T m u x : ℂ)) n = u.coeff n := by
  rw [← coeff_equivLpZero_symm T (toLp T m u) n, toLp_def, ContinuousLinearMap.comp_apply]
  have hsymm :
      (equivLpZero T).symm (((equivLpZero T).toContinuousLinearEquiv : Sobolev T 0 →L[ℝ] _)
        (inclusion (Nat.zero_le m) u)) = inclusion (Nat.zero_le m) u :=
    (equivLpZero T).symm_apply_apply _
  rw [hsymm, coeff_inclusion]

private theorem ae_haar_of_ae_volume (T : ℝ) [hT : Fact (0 < T)] {P : AddCircle T → Prop}
    (h : ∀ᵐ x ∂(volume : Measure (AddCircle T)), P x) :
    ∀ᵐ x ∂AddCircle.haarAddCircle (T := T), P x := by
  rw [AddCircle.volume_eq_smul_haarAddCircle] at h
  exact (Measure.ae_ennreal_smul_measure_iff (ENNReal.ofReal_pos.2 hT.out).ne').1 h

/-- For `1 ≤ m`, `toLp T m u` coincides in `Lp ℝ 2 volume` with `ContinuousMap.toLp` applied to
`toContinuousMap T hm u`. -/
theorem toLp_eq_continuousMap_toLp (T : ℝ) [Fact (0 < T)] {m : ℕ} (hm : 1 ≤ m)
    (u : Sobolev T m) :
    toLp T m u =
      ContinuousMap.toLp 2 (volume : Measure (AddCircle T)) ℝ (toContinuousMap T hm u) := by
  set g : Lp ℝ 2 (volume : Measure (AddCircle T)) :=
    ContinuousMap.toLp 2 (volume : Measure (AddCircle T)) ℝ (toContinuousMap T hm u)
  apply (equivLpZero T).symm.injective; apply ext_coeff; intro n
  rw [coeff_equivLpZero_symm, fourierCoeff_toLp, coeff_equivLpZero_symm]
  have hae : (fun x : AddCircle T ↦ (g x : ℂ)) =ᵐ[AddCircle.haarAddCircle]
      ⇑(TauCeti.CircleSobolev.toContinuousMap T (half_lt_natCast hm) u.toCircleSobolev) := by
    filter_upwards [ae_haar_of_ae_volume T (ContinuousMap.coeFn_toLp (E := ℝ) (p := 2)
      (μ := (volume : Measure (AddCircle T))) (𝕜 := ℝ) (toContinuousMap T hm u))] with x hx
    rw [hx, ofReal_toContinuousMap_apply T hm u x]
  rw [fourierCoeff_congr_ae hae, TauCeti.CircleSobolev.fourierCoeff_toContinuousMap, coeff_def]

/-- For `1 ≤ m`, `toLp T m u` agrees almost everywhere with `toContinuousMap T hm u`. -/
theorem ae_toLp_eq_toContinuousMap (T : ℝ) [Fact (0 < T)] {m : ℕ} (hm : 1 ≤ m)
    (u : Sobolev T m) :
    (toLp T m u : AddCircle T → ℝ) =ᵐ[volume] toContinuousMap T hm u := by
  rw [toLp_eq_continuousMap_toLp T hm u]; exact ContinuousMap.coeFn_toLp _ _

/-- For `1 ≤ m`, the `volume`-integral of `toLp T m u` equals that of `toContinuousMap T hm u`.
-/
theorem integral_toLp_eq_integral_toContinuousMap (T : ℝ) [Fact (0 < T)] {m : ℕ} (hm : 1 ≤ m)
    (u : Sobolev T m) :
    ∫ s : AddCircle T, toLp T m u s = ∫ s : AddCircle T, toContinuousMap T hm u s :=
  integral_congr_ae (ae_toLp_eq_toContinuousMap T hm u)

/-- For `1 ≤ m` and `u : Sobolev T (m + 1)`, `y ↦ toContinuousMap T _ u (y : AddCircle T)` is
differentiable at every `x : ℝ` with derivative `toContinuousMap T hm (derivCLM T u) x`. -/
theorem hasDerivAt_toContinuousMap (T : ℝ) [Fact (0 < T)] {m : ℕ} (hm : 1 ≤ m)
    (u : Sobolev T (m + 1)) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ toContinuousMap T (by omega) u (y : AddCircle T))
      (toContinuousMap T hm (derivCLM T u) (x : AddCircle T)) x := by
  have hm1 : (1 : ℝ) / 2 < (m : ℝ) := half_lt_natCast hm
  have hst : (m : ℝ) + 1 ≤ ((m + 1 : ℕ) : ℝ) := by push_cast; rfl
  have hder := TauCeti.CircleSobolev.hasDerivAt_toContinuousMap T hm1 hst u.toCircleSobolev x
  simpa only [Function.comp_def, Complex.reCLM_apply, toCircleSobolev_derivCLM,
    toContinuousMap_apply] using Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hder

/-- For `k + 1 ≤ m`, the lift of `toContinuousMap T _ u` to `ℝ` is `C^k`. -/
theorem contDiff_toContinuousMap_coe (T : ℝ) [Fact (0 < T)] :
    ∀ {k m : ℕ} (hk : k + 1 ≤ m) (u : Sobolev T m),
      ContDiff ℝ k (fun y : ℝ ↦ toContinuousMap T (by omega) u (y : AddCircle T))
  | 0, m, hk, u => by
    rw [Nat.cast_zero, contDiff_zero]
    exact (toContinuousMap T (by omega) u).continuous.comp continuous_quotient_mk'
  | k + 1, m, hk, u => by
    let u' : Sobolev T (k + 2) := inclusion hk u
    have hfun : (fun y : ℝ ↦ toContinuousMap T (by omega) u (y : AddCircle T)) =
        fun y : ℝ ↦ toContinuousMap T (by omega) u' (y : AddCircle T) := by
      ext y; exact congrArg (fun f : C(AddCircle T, ℝ) ↦ f (y : AddCircle T))
        (toContinuousMap_inclusion T (by omega) hk u).symm
    rw [hfun, Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
    have hder (y : ℝ) :
        HasDerivAt (fun z : ℝ ↦ toContinuousMap T (by omega) u' (z : AddCircle T))
          (toContinuousMap T (by omega) (derivCLM T u') (y : AddCircle T)) y :=
      hasDerivAt_toContinuousMap T (by omega) u' y
    refine ⟨fun y ↦ (hder y).differentiableAt, fun h_eq ↦ False.elim (by simp at h_eq), ?_⟩
    rw [show deriv (fun z : ℝ ↦ toContinuousMap T (by omega) u' (z : AddCircle T)) =
      fun y : ℝ ↦ toContinuousMap T (by omega) (derivCLM T u') (y : AddCircle T) from
        funext fun y ↦ (hder y).deriv]
    exact contDiff_toContinuousMap_coe T le_rfl (derivCLM T u')

end Continuous

/-! ### Spatial Mean, Constants, Fluctuation Projection, and Trigonometric Modes -/

section Harmonics

private def meanLM (T : ℝ) (m : ℕ) : Sobolev T m →ₗ[ℝ] ℝ where
  toFun u := (u.coeff 0).re
  map_add' u v := by simp
  map_smul' r u := by simp

/-- Continuous spatial-mean functional `u ↦ (u.coeff 0).re` on `Sobolev T m`. -/
def meanCLM (T : ℝ) [hT : Fact (0 < T)] (m : ℕ) : Sobolev T m →L[ℝ] ℝ :=
  (meanLM T m).mkContinuous (Real.sqrt T)⁻¹ fun u ↦ by
    have hsqrt : 0 < Real.sqrt T := Real.sqrt_pos.2 hT.out
    have h0 := lp.norm_apply_le_norm (by norm_num) (toRealℓ2 T m u) 0
    rw [toRealℓ2_apply_zero, norm_toRealℓ2, Real.norm_eq_abs, abs_mul, abs_of_pos hsqrt] at h0
    change |(u.coeff 0).re| ≤ (Real.sqrt T)⁻¹ * ‖u‖
    rw [inv_mul_eq_div, le_div_iff₀ hsqrt, mul_comm]; exact h0

/-- Definitional unfolding of `meanCLM`. -/
theorem meanCLM_def (T : ℝ) [Fact (0 < T)] (m : ℕ) (u : Sobolev T m) :
    meanCLM T m u = (u.coeff 0).re := by
  rw [meanCLM, LinearMap.mkContinuous_apply]; rfl

/-- Bound on `|meanCLM T m u|` in terms of `‖u‖`. -/
theorem abs_meanCLM_le (T : ℝ) [Fact (0 < T)] (m : ℕ) (u : Sobolev T m) :
    |meanCLM T m u| ≤ (Real.sqrt T)⁻¹ * ‖u‖ :=
  (meanCLM T m).le_opNorm u |>.trans
    (mul_le_mul_of_nonneg_right
      (LinearMap.mkContinuous_norm_le _ (by positivity) _) (norm_nonneg u))

private theorem coeff_single_zero_neg {m : ℕ} (c : ℂ) (hc : star c = c) (n : ℤ) :
    (TauCeti.CircleSobolev.single (s := (m : ℝ)) 0 c).coeff (-n) =
      star ((TauCeti.CircleSobolev.single (s := (m : ℝ)) 0 c).coeff n) := by
  by_cases hn : n = 0
  · subst hn; simp [hc]
  · simp [hn]

private def constLM (T : ℝ) (m : ℕ) : ℝ →ₗ[ℝ] Sobolev T m where
  toFun c :=
    ⟨TauCeti.CircleSobolev.single 0 (c : ℂ),
      coeff_single_zero_neg (c : ℂ) (Complex.conj_ofReal c)⟩
  map_add' c₁ c₂ := by
    apply ext_coeff; intro n
    change (TauCeti.CircleSobolev.single (s := (m : ℝ)) 0 ((c₁ + c₂ : ℝ) : ℂ)).coeff n =
      (TauCeti.CircleSobolev.single (s := (m : ℝ)) 0 (c₁ : ℂ)).coeff n +
        (TauCeti.CircleSobolev.single (s := (m : ℝ)) 0 (c₂ : ℂ)).coeff n
    simp only [TauCeti.CircleSobolev.coeff_single, Pi.single_apply]
    split_ifs <;> simp
  map_smul' r c := by
    apply ext_coeff; intro n; rw [RingHom.id_apply, coeff_smul]
    change (TauCeti.CircleSobolev.single (s := (m : ℝ)) 0 ((r * c : ℝ) : ℂ)).coeff n =
      r • (TauCeti.CircleSobolev.single (s := (m : ℝ)) 0 (c : ℂ)).coeff n
    simp only [TauCeti.CircleSobolev.coeff_single, Pi.single_apply, Complex.real_smul]
    split_ifs <;> simp

/-- Constant function embedding `c ↦ (x ↦ c)` from `ℝ` into `Sobolev T m`. -/
def constCLM (T : ℝ) [hT : Fact (0 < T)] (m : ℕ) : ℝ →L[ℝ] Sobolev T m :=
  (constLM T m).mkContinuous (Real.sqrt T) fun c ↦ by
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
    have hw : HasSum (fun n : ℤ ↦ (T * derivWeightSq T m n) * ‖(constLM T m c).coeff n‖ ^ 2)
        (T * |c| ^ 2) := by
      convert hasSum_ite_eq (0 : ℤ) (T * |c| ^ 2) using 1
      ext n; by_cases hn : n = 0
      · subst hn
        have h0 : (constLM T m c).coeff 0 = (c : ℂ) := by
          change (TauCeti.CircleSobolev.single (s := (m : ℝ)) 0 (c : ℂ)).coeff 0 = _; simp
        simp [h0]
      · have hn0 : (constLM T m c).coeff n = 0 := by
          change (TauCeti.CircleSobolev.single (s := (m : ℝ)) 0 (c : ℂ)).coeff n = 0; simp [hn]
        simp [hn, hn0]
    rw [(hasSum_norm_sq (constLM T m c)).unique hw, mul_pow, Real.sq_sqrt hT.out.le,
      Real.norm_eq_abs]

@[simp]
theorem coeff_constCLM (T : ℝ) [Fact (0 < T)] (m : ℕ) (c : ℝ) (n : ℤ) :
    (constCLM T m c).coeff n = if n = 0 then (c : ℂ) else 0 := by
  change (TauCeti.CircleSobolev.single (s := (m : ℝ)) 0 (c : ℂ)).coeff n = _
  rw [TauCeti.CircleSobolev.coeff_single, Pi.single_apply]

@[simp]
theorem toContinuousMap_constCLM_apply (T : ℝ) [Fact (0 < T)] {m : ℕ} (hm : 1 ≤ m) (c : ℝ)
    (x : AddCircle T) : toContinuousMap T hm (constCLM T m c) x = c := by
  rw [toContinuousMap_apply]
  have hs : (constCLM T m c).toCircleSobolev = TauCeti.CircleSobolev.single 0 (c : ℂ) := by
    simp [constCLM, constLM]
  rw [hs, TauCeti.CircleSobolev.toContinuousMap_single]; simp

@[simp]
theorem derivCLM_constCLM (T : ℝ) [Fact (0 < T)] (m : ℕ) (c : ℝ) :
    derivCLM T (constCLM T (m + 1) c) = 0 := by
  apply ext_coeff; intro n; rw [coeff_derivCLM, coeff_constCLM, coeff_zero]
  split_ifs with hn <;> simp [hn]

@[simp]
theorem inclusion_constCLM (T : ℝ) [Fact (0 < T)] {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) (c : ℝ) :
    inclusion h (constCLM T m₂ c) = constCLM T m₁ c := by
  apply ext_coeff; intro n; simp

@[simp]
theorem meanCLM_constCLM (T : ℝ) [Fact (0 < T)] (m : ℕ) (c : ℝ) :
    meanCLM T m (constCLM T m c) = c := by simp [meanCLM_def]

/-- Exact Sobolev norm of a constant function: `‖constCLM T m c‖ = √T * |c|`. -/
theorem norm_constCLM (T : ℝ) [hT : Fact (0 < T)] (m : ℕ) (c : ℝ) :
    ‖constCLM T m c‖ = Real.sqrt T * |c| := by
  refine (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, Real.sq_sqrt hT.out.le, norm_sq_eq_tsum, tsum_eq_single (0 : ℤ)]
  · simp
  · intro n hn; simp [hn]

/-- Inner product of a constant function on the left with any Sobolev element. -/
theorem inner_constCLM_left (T : ℝ) [Fact (0 < T)] (m : ℕ) (c : ℝ) (u : Sobolev T m) :
    ⟪constCLM T m c, u⟫_ℝ = T * c * meanCLM T m u := by
  rw [inner_eq_tsum, tsum_eq_single (0 : ℤ)]
  · simp [meanCLM_def]; ring
  · intro n hn; simp [hn]

/-- Inner product of any Sobolev element with a constant function on the right. -/
theorem inner_constCLM_right (T : ℝ) [Fact (0 < T)] (m : ℕ) (u : Sobolev T m) (c : ℝ) :
    ⟪u, constCLM T m c⟫_ℝ = T * meanCLM T m u * c := by
  rw [real_inner_comm, inner_constCLM_left]; ring

/-- Physical-space integral formula for the spatial mean:
`meanCLM T m u = T⁻¹ * ∫ s : AddCircle T, toLp T m u s`. -/
theorem meanCLM_eq_integral_toLp (T : ℝ) [hT : Fact (0 < T)] (m : ℕ) (u : Sobolev T m) :
    meanCLM T m u = T⁻¹ * ∫ s : AddCircle T, toLp T m u s := by
  have hinner : ⟪constCLM T 0 1, inclusion (Nat.zero_le m) u⟫_ℝ = T * meanCLM T m u := by
    rw [inner_constCLM_left, mul_one, meanCLM_def, coeff_inclusion, ← meanCLM_def]
  have hint_inner :
      ⟪constCLM T 0 1, inclusion (Nat.zero_le m) u⟫_ℝ =
        ∫ s : AddCircle T, toLp T 0 (constCLM T 0 1) s * toLp T m u s := by
    have h0 := inner_eq_sum_integral_iterDeriv T (constCLM T 0 1) (inclusion (Nat.zero_le m) u)
    rw [Fin.sum_univ_one] at h0; dsimp only [Fin.val_zero] at h0
    change ⟪constCLM T 0 1, inclusion (Nat.zero_le m) u⟫_ℝ =
      ∫ s : AddCircle T,
        toLp T 0 (iterDerivCLM T 0 (Nat.zero_le 0) (constCLM T 0 1)) s *
          toLp T 0 (iterDerivCLM T 0 (Nat.zero_le 0) (inclusion (Nat.zero_le m) u)) s at h0
    rwa [iterDerivCLM_zero, iterDerivCLM_zero, toLp_inclusion] at h0
  have hae : (toLp T 0 (constCLM T 0 1) : AddCircle T → ℝ) =ᵐ[volume] fun _ ↦ (1 : ℝ) := by
    rw [show constCLM T 0 1 = inclusion (Nat.zero_le 1) (constCLM T 1 1) by simp, toLp_inclusion]
    filter_upwards [ae_toLp_eq_toContinuousMap T le_rfl (constCLM T 1 1)] with s hs
    rw [hs, toContinuousMap_constCLM_apply]
  have hint_eq : (∫ s : AddCircle T, toLp T 0 (constCLM T 0 1) s * toLp T m u s) =
      ∫ s : AddCircle T, toLp T m u s :=
    integral_congr_ae (hae.mono fun s hs ↦ by dsimp only; rw [hs, one_mul])
  rw [← hint_eq, ← hint_inner, hinner, ← mul_assoc, inv_mul_cancel₀ hT.out.ne', one_mul]

/-- For `1 ≤ m`, `meanCLM T m u` is the normalized integral of `toContinuousMap T hm u`. -/
theorem meanCLM_eq_integral_toContinuousMap (T : ℝ) [Fact (0 < T)] {m : ℕ} (hm : 1 ≤ m)
    (u : Sobolev T m) :
    meanCLM T m u = T⁻¹ * ∫ s : AddCircle T, toContinuousMap T hm u s := by
  rw [meanCLM_eq_integral_toLp, integral_toLp_eq_integral_toContinuousMap T hm u]

@[simp]
theorem meanCLM_inclusion (T : ℝ) [Fact (0 < T)] {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) (u : Sobolev T m₂) :
    meanCLM T m₁ (inclusion h u) = meanCLM T m₂ u := by simp [meanCLM_def]

@[simp]
theorem meanCLM_derivCLM (T : ℝ) [Fact (0 < T)] (m : ℕ) (u : Sobolev T (m + 1)) :
    meanCLM T m (derivCLM T u) = 0 := by simp [meanCLM_def]

/-- Zero-mean (fluctuation) projection `u ↦ u - constCLM T m (meanCLM T m u)`. -/
def fluctCLM (T : ℝ) [Fact (0 < T)] (m : ℕ) : Sobolev T m →L[ℝ] Sobolev T m :=
  ContinuousLinearMap.id ℝ _ - (constCLM T m).comp (meanCLM T m)

/-- Definitional unfolding of `fluctCLM`. -/
theorem fluctCLM_def (T : ℝ) [Fact (0 < T)] (m : ℕ) :
    fluctCLM T m = ContinuousLinearMap.id ℝ _ - (constCLM T m).comp (meanCLM T m) := by
  simp [fluctCLM]

/-- Evaluation of `fluctCLM` on an element `u : Sobolev T m`. -/
theorem fluctCLM_apply (T : ℝ) [Fact (0 < T)] (m : ℕ) (u : Sobolev T m) :
    fluctCLM T m u = u - constCLM T m (meanCLM T m u) := by simp [fluctCLM]

@[simp]
theorem meanCLM_fluctCLM (T : ℝ) [Fact (0 < T)] (m : ℕ) (u : Sobolev T m) :
    meanCLM T m (fluctCLM T m u) = 0 := by
  rw [fluctCLM_apply, map_sub, meanCLM_constCLM, sub_self]

@[simp]
theorem fluctCLM_idem (T : ℝ) [Fact (0 < T)] (m : ℕ) (u : Sobolev T m) :
    fluctCLM T m (fluctCLM T m u) = fluctCLM T m u := by
  rw [fluctCLM_apply, meanCLM_fluctCLM, map_zero, sub_zero]

@[simp]
theorem derivCLM_fluctCLM (T : ℝ) [Fact (0 < T)] (m : ℕ) (u : Sobolev T (m + 1)) :
    derivCLM T (fluctCLM T (m + 1) u) = derivCLM T u := by
  rw [fluctCLM_apply, map_sub, derivCLM_constCLM, sub_zero]

@[simp]
theorem inclusion_fluctCLM (T : ℝ) [Fact (0 < T)] {m₁ m₂ : ℕ} (h : m₁ ≤ m₂)
    (u : Sobolev T m₂) :
    inclusion h (fluctCLM T m₂ u) = fluctCLM T m₁ (inclusion h u) := by
  rw [fluctCLM_apply, fluctCLM_apply, map_sub, inclusion_constCLM, meanCLM_inclusion]

@[simp]
theorem fluctCLM_constCLM (T : ℝ) [Fact (0 < T)] (m : ℕ) (c : ℝ) :
    fluctCLM T m (constCLM T m c) = 0 := by
  rw [fluctCLM_apply, meanCLM_constCLM, sub_self]

/-- Every constant function is orthogonal to every zero-mean fluctuation in `Sobolev T m`. -/
theorem inner_constCLM_fluctCLM (T : ℝ) [Fact (0 < T)] (m : ℕ) (c : ℝ) (u : Sobolev T m) :
    ⟪constCLM T m c, fluctCLM T m u⟫_ℝ = 0 := by
  rw [inner_constCLM_left, meanCLM_fluctCLM, mul_zero]

private theorem coeff_cosModeAux_neg (m l : ℕ) (n : ℤ) :
    (TauCeti.CircleSobolev.single (s := (m : ℝ)) (l : ℤ) (1 : ℂ) +
        TauCeti.CircleSobolev.single (s := (m : ℝ)) (-(l : ℤ)) (1 : ℂ)).coeff (-n) =
      star ((TauCeti.CircleSobolev.single (s := (m : ℝ)) (l : ℤ) (1 : ℂ) +
        TauCeti.CircleSobolev.single (s := (m : ℝ)) (-(l : ℤ)) (1 : ℂ)).coeff n) := by
  have h1 : (-n = (l : ℤ)) ↔ (n = -(l : ℤ)) := neg_eq_iff_eq_neg
  have h2 : (-n = -(l : ℤ)) ↔ (n = (l : ℤ)) := neg_inj
  simp only [TauCeti.CircleSobolev.coeff_add, Pi.add_apply, TauCeti.CircleSobolev.coeff_single,
    Pi.single_apply, star_add, h1, h2]
  by_cases ha : n = (l : ℤ) <;> by_cases hb : n = -(l : ℤ) <;> simp [ha, hb, add_comm]

private theorem coeff_sinModeAux_neg (m l : ℕ) (n : ℤ) :
    (((1 : ℂ) / (2 * Complex.I)) •
        (TauCeti.CircleSobolev.single (s := (m : ℝ)) (l : ℤ) (1 : ℂ) -
          TauCeti.CircleSobolev.single (s := (m : ℝ)) (-(l : ℤ)) (1 : ℂ))).coeff (-n) =
      star ((((1 : ℂ) / (2 * Complex.I)) •
        (TauCeti.CircleSobolev.single (s := (m : ℝ)) (l : ℤ) (1 : ℂ) -
          TauCeti.CircleSobolev.single (s := (m : ℝ)) (-(l : ℤ)) (1 : ℂ))).coeff n) := by
  have h1 : (-n = (l : ℤ)) ↔ (n = -(l : ℤ)) := neg_eq_iff_eq_neg
  have h2 : (-n = -(l : ℤ)) ↔ (n = (l : ℤ)) := neg_inj
  have hstar : star ((1 : ℂ) / (2 * Complex.I)) = -((1 : ℂ) / (2 * Complex.I)) := by
    simp [RCLike.star_def, div_eq_mul_inv]
  simp only [TauCeti.CircleSobolev.coeff_smul, Pi.smul_apply, TauCeti.CircleSobolev.coeff_sub,
    Pi.sub_apply, TauCeti.CircleSobolev.coeff_single, Pi.single_apply, smul_eq_mul, star_mul',
    star_sub, h1, h2, hstar]
  by_cases ha : n = (l : ℤ) <;> by_cases hb : n = -(l : ℤ) <;> simp [ha, hb] <;> ring

/-- The `l`-th real cosine harmonic `x ↦ cos (2π l x / T)` in `Sobolev T m`
(returning the constant `1` at `l = 0`). -/
def cosMode (T : ℝ) (m : ℕ) (l : ℕ) : Sobolev T m :=
  (1 / 2 : ℝ) •
    ⟨TauCeti.CircleSobolev.single (l : ℤ) (1 : ℂ) +
        TauCeti.CircleSobolev.single (-(l : ℤ)) (1 : ℂ),
      coeff_cosModeAux_neg m l⟩

/-- The `l`-th real sine harmonic `x ↦ sin (2π l x / T)` in `Sobolev T m`
(returning `0` at `l = 0`). -/
def sinMode (T : ℝ) (m : ℕ) (l : ℕ) : Sobolev T m :=
  ⟨((1 : ℂ) / (2 * Complex.I)) •
      (TauCeti.CircleSobolev.single (l : ℤ) (1 : ℂ) -
        TauCeti.CircleSobolev.single (-(l : ℤ)) (1 : ℂ)),
    coeff_sinModeAux_neg m l⟩

/-- Fourier coefficients of `cosMode T m l`. -/
theorem coeff_cosMode (T : ℝ) (m l : ℕ) (n : ℤ) :
    (cosMode T m l).coeff n =
      (1 / 2 : ℂ) * ((if n = (l : ℤ) then 1 else 0) + (if n = -(l : ℤ) then 1 else 0)) := by
  rw [cosMode, coeff_smul, Complex.real_smul, coeff_def]
  change ((1 / 2 : ℝ) : ℂ) *
      (TauCeti.CircleSobolev.single (s := (m : ℝ)) (l : ℤ) (1 : ℂ) +
        TauCeti.CircleSobolev.single (s := (m : ℝ)) (-(l : ℤ)) (1 : ℂ)).coeff n = _
  simp only [TauCeti.CircleSobolev.coeff_add, Pi.add_apply, TauCeti.CircleSobolev.coeff_single,
    Pi.single_apply, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]

/-- Fourier coefficients of `sinMode T m l`. -/
theorem coeff_sinMode (T : ℝ) (m l : ℕ) (n : ℤ) :
    (sinMode T m l).coeff n =
      ((1 : ℂ) / (2 * Complex.I)) *
        ((if n = (l : ℤ) then 1 else 0) - (if n = -(l : ℤ) then 1 else 0)) := by
  rw [sinMode, coeff_def]
  simp only [TauCeti.CircleSobolev.coeff_smul, Pi.smul_apply, TauCeti.CircleSobolev.coeff_sub,
    Pi.sub_apply, TauCeti.CircleSobolev.coeff_single, Pi.single_apply, smul_eq_mul]

private theorem toContinuousMap_cosMode_eval (T : ℝ) [Fact (0 < T)] {m : ℕ} (hm : 1 ≤ m)
    (l : ℕ) (x : AddCircle T) :
    toContinuousMap T hm (cosMode T m l) x =
      ((1 / 2 : ℂ) * (fourier (l : ℤ) x + fourier (-(l : ℤ)) x)).re := by
  rw [toContinuousMap_apply]
  have hsingle : (cosMode T m l).toCircleSobolev =
      (1 / 2 : ℂ) • (TauCeti.CircleSobolev.single (l : ℤ) (1 : ℂ) +
        TauCeti.CircleSobolev.single (-(l : ℤ)) (1 : ℂ)) := by
    apply TauCeti.CircleSobolev.ext; ext n; rw [← coeff_def, coeff_cosMode]
    simp only [TauCeti.CircleSobolev.coeff_smul, Pi.smul_apply, TauCeti.CircleSobolev.coeff_add,
      Pi.add_apply, TauCeti.CircleSobolev.coeff_single, Pi.single_apply, smul_eq_mul]
  rw [hsingle, map_smul, map_add, TauCeti.CircleSobolev.toContinuousMap_single,
    TauCeti.CircleSobolev.toContinuousMap_single]
  simp [mul_add]

private theorem toContinuousMap_sinMode_eval (T : ℝ) [Fact (0 < T)] {m : ℕ} (hm : 1 ≤ m)
    (l : ℕ) (x : AddCircle T) :
    toContinuousMap T hm (sinMode T m l) x =
      (((1 : ℂ) / (2 * Complex.I)) * (fourier (l : ℤ) x - fourier (-(l : ℤ)) x)).re := by
  rw [toContinuousMap_apply]
  have hsingle : (sinMode T m l).toCircleSobolev =
      ((1 : ℂ) / (2 * Complex.I)) • (TauCeti.CircleSobolev.single (l : ℤ) (1 : ℂ) -
        TauCeti.CircleSobolev.single (-(l : ℤ)) (1 : ℂ)) := by simp [sinMode]
  rw [hsingle, map_smul, map_sub, TauCeti.CircleSobolev.toContinuousMap_single,
    TauCeti.CircleSobolev.toContinuousMap_single]
  simp

/-- Pointwise evaluation of `cosMode T m l` at `(x : AddCircle T)` is `cos (2π l x / T)`. -/
theorem toContinuousMap_cosMode_apply (T : ℝ) [Fact (0 < T)] {m : ℕ} (hm : 1 ≤ m) (l : ℕ)
    (x : ℝ) :
    toContinuousMap T hm (cosMode T m l) (x : AddCircle T) =
      Real.cos (2 * Real.pi * l * x / T) := by
  rw [toContinuousMap_cosMode_eval, fourier_coe_apply, fourier_coe_apply]
  set θ : ℝ := 2 * Real.pi * l * x / T
  have hpos : (2 * Real.pi * Complex.I * ((l : ℤ) : ℂ) * x / T : ℂ) = (θ : ℂ) * Complex.I := by
    simp only [θ]; push_cast; ring
  have hneg :
      (2 * Real.pi * Complex.I * ((-(l : ℤ) : ℤ) : ℂ) * x / T : ℂ) = (-θ : ℝ) * Complex.I := by
    simp only [θ]; push_cast; ring
  rw [hpos, hneg, Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg,
    Real.sin_neg, Complex.ofReal_neg]
  rw [show (1 / 2 : ℂ) * ((Real.cos θ + Real.sin θ * Complex.I) +
      (Real.cos θ + -(Real.sin θ : ℂ) * Complex.I)) = (Real.cos θ : ℂ) by ring]
  exact Complex.ofReal_re _

/-- Pointwise evaluation of `sinMode T m l` at `(x : AddCircle T)` is `sin (2π l x / T)`. -/
theorem toContinuousMap_sinMode_apply (T : ℝ) [Fact (0 < T)] {m : ℕ} (hm : 1 ≤ m) (l : ℕ)
    (x : ℝ) :
    toContinuousMap T hm (sinMode T m l) (x : AddCircle T) =
      Real.sin (2 * Real.pi * l * x / T) := by
  rw [toContinuousMap_sinMode_eval, fourier_coe_apply, fourier_coe_apply]
  set θ : ℝ := 2 * Real.pi * l * x / T
  have hpos : (2 * Real.pi * Complex.I * ((l : ℤ) : ℂ) * x / T : ℂ) = (θ : ℂ) * Complex.I := by
    simp only [θ]; push_cast; ring
  have hneg :
      (2 * Real.pi * Complex.I * ((-(l : ℤ) : ℤ) : ℂ) * x / T : ℂ) = (-θ : ℝ) * Complex.I := by
    simp only [θ]; push_cast; ring
  rw [hpos, hneg, Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg,
    Real.sin_neg, Complex.ofReal_neg]
  rw [show ((1 : ℂ) / (2 * Complex.I)) * ((Real.cos θ + Real.sin θ * Complex.I) -
      (Real.cos θ + -(Real.sin θ : ℂ) * Complex.I)) = (Real.sin θ : ℂ) by
    calc _ = (Real.sin θ : ℂ) * (2 * Complex.I / (2 * Complex.I)) := by ring
      _ = (Real.sin θ : ℂ) := by rw [div_self (by simp), mul_one]]
  exact Complex.ofReal_re _

@[simp]
theorem cosMode_zero (T : ℝ) [Fact (0 < T)] (m : ℕ) : cosMode T m 0 = constCLM T m 1 := by
  apply ext_coeff; intro n; rw [coeff_cosMode, coeff_constCLM]
  simp only [Nat.cast_zero, neg_zero]; split_ifs <;> norm_num

@[simp]
theorem sinMode_zero (T : ℝ) (m : ℕ) : sinMode T m 0 = 0 := by
  apply ext_coeff; intro n; rw [coeff_sinMode, coeff_zero]; simp

@[simp]
theorem inclusion_cosMode (T : ℝ) [Fact (0 < T)] {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) (l : ℕ) :
    inclusion h (cosMode T m₂ l) = cosMode T m₁ l := by
  apply ext_coeff; intro n; rw [coeff_inclusion, coeff_cosMode, coeff_cosMode]

@[simp]
theorem inclusion_sinMode (T : ℝ) [Fact (0 < T)] {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) (l : ℕ) :
    inclusion h (sinMode T m₂ l) = sinMode T m₁ l := by
  apply ext_coeff; intro n; rw [coeff_inclusion, coeff_sinMode, coeff_sinMode]

@[simp]
theorem derivCLM_cosMode (T : ℝ) [Fact (0 < T)] (m l : ℕ) :
    derivCLM T (cosMode T (m + 1) l) = -(2 * Real.pi * l / T) • sinMode T m l := by
  apply ext_coeff; intro n
  rw [coeff_derivCLM, coeff_cosMode, coeff_smul, coeff_sinMode, Complex.real_smul]
  have hpos :
      (2 * Real.pi * Complex.I * (l : ℤ) / T : ℂ) * (1 / 2) =
        (-(2 * Real.pi * (l : ℝ) / T : ℝ) : ℂ) * ((1 : ℂ) / (2 * Complex.I)) := by
    conv_lhs => rw [show Complex.I = -(1 / Complex.I) by simp]
    push_cast; ring
  rcases eq_or_ne l 0 with rfl | hl
  · by_cases hn : n = 0 <;> simp [hn]
  · by_cases hnl : n = (l : ℤ)
    · subst hnl; have hne : (l : ℤ) ≠ -(l : ℤ) := by omega
      simp only [↓reduceIte, hne, add_zero, sub_zero, mul_one]
      push_cast at hpos ⊢; exact hpos
    · by_cases hnl' : n = -(l : ℤ)
      · subst hnl'; have hne : -(l : ℤ) ≠ (l : ℤ) := by omega
        simp only [hne, ↓reduceIte, zero_add, zero_sub, mul_one, mul_neg]
        push_cast at hpos ⊢; linear_combination -hpos
      · simp [hnl, hnl']

@[simp]
theorem derivCLM_sinMode (T : ℝ) [Fact (0 < T)] (m l : ℕ) :
    derivCLM T (sinMode T (m + 1) l) = (2 * Real.pi * l / T) • cosMode T m l := by
  apply ext_coeff; intro n
  rw [coeff_derivCLM, coeff_sinMode, coeff_smul, coeff_cosMode, Complex.real_smul]
  have hpos :
      (2 * Real.pi * Complex.I * (l : ℤ) / T : ℂ) * ((1 : ℂ) / (2 * Complex.I)) =
        ((2 * Real.pi * (l : ℝ) / T : ℝ) : ℂ) * (1 / 2) := by
    push_cast
    calc (2 * (Real.pi : ℂ) * Complex.I * l / T) * (1 / (2 * Complex.I))
        = (2 * (Real.pi : ℂ) * l / T) * (1 / 2) * (Complex.I / Complex.I) := by ring
      _ = (2 * (Real.pi : ℂ) * l / T) * (1 / 2) := by rw [div_self Complex.I_ne_zero, mul_one]
  rcases eq_or_ne l 0 with rfl | hl
  · by_cases hn : n = 0 <;> simp [hn]
  · by_cases hnl : n = (l : ℤ)
    · subst hnl; have hne : (l : ℤ) ≠ -(l : ℤ) := by omega
      simp only [↓reduceIte, hne, sub_zero, add_zero, mul_one]
      push_cast at hpos ⊢; exact hpos
    · by_cases hnl' : n = -(l : ℤ)
      · subst hnl'; have hne : -(l : ℤ) ≠ (l : ℤ) := by omega
        simp only [hne, ↓reduceIte, zero_sub, zero_add, mul_one, mul_neg]
        push_cast at hpos ⊢; linear_combination hpos
      · simp [hnl, hnl']

@[simp]
theorem meanCLM_cosMode (T : ℝ) [Fact (0 < T)] (m l : ℕ) :
    meanCLM T m (cosMode T m l) = if l = 0 then 1 else 0 := by
  rw [meanCLM_def, coeff_cosMode]
  by_cases hl : l = 0
  · subst hl; norm_num
  · have h1 : (0 : ℤ) ≠ (l : ℤ) := by omega
    have h2 : (0 : ℤ) ≠ -(l : ℤ) := by omega
    simp [hl, h1, h2]

@[simp]
theorem meanCLM_sinMode (T : ℝ) [Fact (0 < T)] (m l : ℕ) :
    meanCLM T m (sinMode T m l) = 0 := by
  rw [meanCLM_def, coeff_sinMode]
  by_cases hl : l = 0
  · subst hl; simp
  · have h1 : (0 : ℤ) ≠ (l : ℤ) := by omega
    have h2 : (0 : ℤ) ≠ -(l : ℤ) := by omega
    simp [h1, h2]

private theorem sum_pair_eq_tsum_of_support {f : ℤ → ℝ} {l : ℕ} (hl : 1 ≤ l)
    (hf : ∀ n : ℤ, n ≠ (l : ℤ) → n ≠ -(l : ℤ) → f n = 0) :
    ∑' n : ℤ, f n = f (l : ℤ) + f (-(l : ℤ)) := by
  have hne : (l : ℤ) ≠ -(l : ℤ) := by omega
  rw [tsum_eq_sum (s := {(l : ℤ), -(l : ℤ)}) fun n hn ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    exact hf n hn.1 hn.2, Finset.sum_pair hne]

private theorem inner_eq_zero_of_ne_mode {T : ℝ} [Fact (0 < T)] {m : ℕ} {u v : Sobolev T m}
    {l k : ℕ} (hlk : l ≠ k) (hu : ∀ n : ℤ, n ≠ (l : ℤ) → n ≠ -(l : ℤ) → u.coeff n = 0)
    (hv : ∀ n : ℤ, n ≠ (k : ℤ) → n ≠ -(k : ℤ) → v.coeff n = 0) :
    ⟪u, v⟫_ℝ = 0 := by
  rw [inner_eq_tsum]; refine (tsum_congr fun n ↦ ?_).trans tsum_zero
  have hdisj : (n = (l : ℤ) ∨ n = -(l : ℤ)) → (n = (k : ℤ) ∨ n = -(k : ℤ)) → False := by
    rintro (rfl | rfl) (hk | hk) <;> omega
  by_cases h1 : n = (l : ℤ) ∨ n = -(l : ℤ)
  · have h2 := mt (hdisj h1) not_false; rw [not_or] at h2; simp [hv n h2.1 h2.2]
  · rw [not_or] at h1; simp [hu n h1.1 h1.2]

/-- Exact `Sobolev T m` inner product between cosine harmonics `cosMode T m l` and
`cosMode T m k`. -/
theorem inner_cosMode_cosMode (T : ℝ) [Fact (0 < T)] (m l k : ℕ) :
    ⟪cosMode T m l, cosMode T m k⟫_ℝ =
      if l = k then (if l = 0 then T else (T / 2) * derivWeightSq T m l) else 0 := by
  by_cases hlk : l = k
  · subst hlk; rcases eq_or_ne l 0 with rfl | hl
    · simp only [↓reduceIte, cosMode_zero, inner_constCLM_left, meanCLM_constCLM, mul_one]
    · have hl1 : 1 ≤ l := Nat.one_le_iff_ne_zero.2 hl
      have hne : (l : ℤ) ≠ -(l : ℤ) := by omega
      simp only [hl, ↓reduceIte]; rw [inner_eq_tsum, sum_pair_eq_tsum_of_support hl1]
      · simp [coeff_cosMode, hne, derivWeightSq_neg]; ring
      · intro n hn1 hn2; simp [coeff_cosMode, hn1, hn2]
  · simp only [hlk, ↓reduceIte]
    exact inner_eq_zero_of_ne_mode hlk
      (fun n h1 h2 ↦ by simp [coeff_cosMode, h1, h2])
      (fun n h1 h2 ↦ by simp [coeff_cosMode, h1, h2])

/-- Exact `Sobolev T m` inner product between sine harmonics `sinMode T m l` and
`sinMode T m k`. -/
theorem inner_sinMode_sinMode (T : ℝ) [Fact (0 < T)] (m l k : ℕ) :
    ⟪sinMode T m l, sinMode T m k⟫_ℝ =
      if l = k then (if l = 0 then 0 else (T / 2) * derivWeightSq T m l) else 0 := by
  by_cases hlk : l = k
  · subst hlk; rcases eq_or_ne l 0 with rfl | hl
    · simp
    · have hl1 : 1 ≤ l := Nat.one_le_iff_ne_zero.2 hl
      have hne : (l : ℤ) ≠ -(l : ℤ) := by omega
      simp only [hl, ↓reduceIte]; rw [inner_eq_tsum, sum_pair_eq_tsum_of_support hl1]
      · have hre : (((1 : ℂ) / (2 * Complex.I)) * star ((1 : ℂ) / (2 * Complex.I))).re =
            1 / 4 := by
          have hstar : star ((1 : ℂ) / (2 * Complex.I)) = -((1 : ℂ) / (2 * Complex.I)) := by
            simp [RCLike.star_def, div_eq_mul_inv]
          rw [hstar, show ((1 : ℂ) / (2 * Complex.I)) * -((1 : ℂ) / (2 * Complex.I)) =
              ((1 / 4 : ℝ) : ℂ) by
            calc _ = -((1 : ℂ) / (4 * Complex.I ^ 2)) := by ring
              _ = ((1 / 4 : ℝ) : ℂ) := by rw [Complex.I_sq]; norm_num]
          exact Complex.ofReal_re _
        rw [coeff_sinMode, coeff_sinMode]
        simp only [↓reduceIte, hne, sub_zero, hne.symm, zero_sub, mul_one, mul_neg, star_neg,
          neg_mul, neg_neg, hre, derivWeightSq_neg]
        ring
      · intro n hn1 hn2; simp [coeff_sinMode, hn1, hn2]
  · simp only [hlk, ↓reduceIte]
    exact inner_eq_zero_of_ne_mode hlk
      (fun n h1 h2 ↦ by simp [coeff_sinMode, h1, h2])
      (fun n h1 h2 ↦ by simp [coeff_sinMode, h1, h2])

/-- Cosine and sine harmonics are mutually orthogonal in `Sobolev T m`. -/
theorem inner_cosMode_sinMode (T : ℝ) [Fact (0 < T)] (m l k : ℕ) :
    ⟪cosMode T m l, sinMode T m k⟫_ℝ = 0 := by
  rw [inner_eq_tsum]; refine (tsum_congr fun n ↦ ?_).trans tsum_zero
  have h1 :
      (((1 / 2 : ℂ) * ((if n = (l : ℤ) then 1 else 0) + (if n = -(l : ℤ) then 1 else 0))) *
        star (((1 : ℂ) / (2 * Complex.I)) *
          ((if n = (k : ℤ) then 1 else 0) - (if n = -(k : ℤ) then 1 else 0)))).re = 0 := by
    split_ifs <;> simp [RCLike.star_def, div_eq_mul_inv]
  rw [coeff_cosMode, coeff_sinMode, h1, mul_zero]

/-- Exact self-inner-product of `cosMode T m l` for `1 ≤ l`. -/
theorem inner_cosMode_self_of_pos (T : ℝ) [Fact (0 < T)] (m : ℕ) {l : ℕ} (hl : 1 ≤ l) :
    ⟪cosMode T m l, cosMode T m l⟫_ℝ = (T / 2) * derivWeightSq T m l := by
  have hne : l ≠ 0 := by omega
  rw [inner_cosMode_cosMode]; simp [hne]

/-- Exact self-inner-product of `sinMode T m l` for `1 ≤ l`. -/
theorem inner_sinMode_self_of_pos (T : ℝ) [Fact (0 < T)] (m : ℕ) {l : ℕ} (hl : 1 ≤ l) :
    ⟪sinMode T m l, sinMode T m l⟫_ℝ = (T / 2) * derivWeightSq T m l := by
  have hne : l ≠ 0 := by omega
  rw [inner_sinMode_sinMode]; simp [hne]

/-- Exact squared norm of `cosMode T m l` for `1 ≤ l`. -/
theorem norm_sq_cosMode_of_pos (T : ℝ) [Fact (0 < T)] (m : ℕ) {l : ℕ} (hl : 1 ≤ l) :
    ‖cosMode T m l‖ ^ 2 = (T / 2) * derivWeightSq T m l := by
  rw [← real_inner_self_eq_norm_sq, inner_cosMode_self_of_pos T m hl]

/-- Exact squared norm of `sinMode T m l` for `1 ≤ l`. -/
theorem norm_sq_sinMode_of_pos (T : ℝ) [Fact (0 < T)] (m : ℕ) {l : ℕ} (hl : 1 ≤ l) :
    ‖sinMode T m l‖ ^ 2 = (T / 2) * derivWeightSq T m l := by
  rw [← real_inner_self_eq_norm_sq, inner_sinMode_self_of_pos T m hl]

/-- Inner product with a positive-frequency cosine mode extracts `(u.coeff l).re`. -/
theorem inner_cosMode_right (T : ℝ) [Fact (0 < T)] (m : ℕ) (u : Sobolev T m) {l : ℕ}
    (hl : 1 ≤ l) :
    ⟪u, cosMode T m l⟫_ℝ = T * derivWeightSq T m l * (u.coeff l).re := by
  have hne : (l : ℤ) ≠ -(l : ℤ) := by omega
  rw [inner_eq_tsum, sum_pair_eq_tsum_of_support hl]
  · rw [coeff_cosMode, coeff_cosMode]
    simp only [↓reduceIte, hne, add_zero, hne.symm, zero_add, mul_one, derivWeightSq_neg,
      coeff_neg_index]
    have hs : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by norm_num
    rw [hs]
    have hre1 : (u.coeff l * (1 / 2 : ℂ)).re = (u.coeff l).re / 2 := by simp [div_eq_mul_inv]
    have hre2 : (star (u.coeff l) * (1 / 2 : ℂ)).re = (u.coeff l).re / 2 := by
      simp [RCLike.star_def, div_eq_mul_inv]
    rw [hre1, hre2]; ring
  · intro n hn1 hn2; simp [coeff_cosMode, hn1, hn2]

/-- Inner product with a positive-frequency sine mode extracts `-(u.coeff l).im`. -/
theorem inner_sinMode_right (T : ℝ) [Fact (0 < T)] (m : ℕ) (u : Sobolev T m) {l : ℕ}
    (hl : 1 ≤ l) :
    ⟪u, sinMode T m l⟫_ℝ = -(T * derivWeightSq T m l * (u.coeff l).im) := by
  have hne : (l : ℤ) ≠ -(l : ℤ) := by omega
  rw [inner_eq_tsum, sum_pair_eq_tsum_of_support hl]
  · rw [coeff_sinMode, coeff_sinMode]
    have hstar : star ((1 : ℂ) / (2 * Complex.I)) = Complex.I / 2 := by
      simp [RCLike.star_def, div_eq_mul_inv]
    simp only [↓reduceIte, hne, sub_zero, hne.symm, zero_sub, mul_one, mul_neg, star_neg, hstar,
      derivWeightSq_neg, coeff_neg_index]
    have hre1 : (u.coeff l * (Complex.I / 2)).re = -(u.coeff l).im / 2 := by
      simp [Complex.mul_re, div_eq_mul_inv]
    have hre2 : (-(star (u.coeff l) * (Complex.I / 2))).re = -(u.coeff l).im / 2 := by
      simp [RCLike.star_def, Complex.mul_re, div_eq_mul_inv]
    rw [hre1, hre2]; ring
  · intro n hn1 hn2; simp [coeff_sinMode, hn1, hn2]

end Harmonics

/-! ### Circle Translations, Reflections, and Sobolev Products -/

section SymmetriesAndAlgebra

private theorem coeff_rotate_neg {T : ℝ} {m : ℕ} (θ : AddCircle T) (u : Sobolev T m) (n : ℤ) :
    (TauCeti.CircleSobolev.rotate θ u.toCircleSobolev).coeff (-n) =
      star ((TauCeti.CircleSobolev.rotate θ u.toCircleSobolev).coeff n) := by
  rw [TauCeti.CircleSobolev.coeff_rotate, TauCeti.CircleSobolev.coeff_rotate, smul_eq_mul,
    smul_eq_mul, star_mul', ← star_fourier_apply T n θ, u.coeff_neg_eq_conj n]

private def shiftFun (T : ℝ) {m : ℕ} (θ : AddCircle T) (u : Sobolev T m) : Sobolev T m :=
  ⟨TauCeti.CircleSobolev.rotate θ u.toCircleSobolev, coeff_rotate_neg θ u⟩

/-- Isometric circle translation `(shift T m θ u)(x) = u(x + θ)` on `Sobolev T m`, delegating
to `TauCeti.CircleSobolev.rotate`. -/
def shift (T : ℝ) [Fact (0 < T)] (m : ℕ) (θ : AddCircle T) : Sobolev T m ≃ₗᵢ[ℝ] Sobolev T m where
  toFun := shiftFun T θ
  invFun := shiftFun T (-θ)
  map_add' u v := by
    apply toCircleSobolev_injective
    change TauCeti.CircleSobolev.rotate θ (u + v).toCircleSobolev =
      TauCeti.CircleSobolev.rotate θ u.toCircleSobolev +
        TauCeti.CircleSobolev.rotate θ v.toCircleSobolev
    rw [toCircleSobolev_add, map_add]
  map_smul' r u := by
    apply toCircleSobolev_injective
    change TauCeti.CircleSobolev.rotate θ (r • u).toCircleSobolev =
      (r • shiftFun T θ u).toCircleSobolev
    rw [toCircleSobolev_smul, toCircleSobolev_smul, ← Complex.coe_smul, map_smul,
      Complex.coe_smul]; rfl
  left_inv u := by
    apply toCircleSobolev_injective
    change TauCeti.CircleSobolev.rotate (-θ) (TauCeti.CircleSobolev.rotate θ u.toCircleSobolev) =
      u.toCircleSobolev
    rw [← TauCeti.CircleSobolev.rotate_add, neg_add_cancel, TauCeti.CircleSobolev.rotate_zero]
  right_inv u := by
    apply toCircleSobolev_injective
    change TauCeti.CircleSobolev.rotate θ (TauCeti.CircleSobolev.rotate (-θ) u.toCircleSobolev) =
      u.toCircleSobolev
    rw [← TauCeti.CircleSobolev.rotate_add, add_neg_cancel, TauCeti.CircleSobolev.rotate_zero]
  norm_map' u := by
    refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
    refine (hasSum_norm_sq (shiftFun T θ u)).unique ?_
    convert hasSum_norm_sq u using 2 with n
    have hcoeff : (shiftFun T θ u).coeff n = fourier n θ * u.coeff n := by
      change (TauCeti.CircleSobolev.rotate θ u.toCircleSobolev).coeff n = _
      rw [TauCeti.CircleSobolev.coeff_rotate, smul_eq_mul, coeff_def]
    rw [hcoeff, norm_mul, fourier_apply, Circle.norm_coe, one_mul]

@[simp]
theorem toCircleSobolev_shift (T : ℝ) [Fact (0 < T)] (m : ℕ) (θ : AddCircle T)
    (u : Sobolev T m) :
    (shift T m θ u).toCircleSobolev = TauCeti.CircleSobolev.rotate θ u.toCircleSobolev := by
  simp [shift, shiftFun]

@[simp]
theorem coeff_shift (T : ℝ) [Fact (0 < T)] (m : ℕ) (θ : AddCircle T) (u : Sobolev T m)
    (n : ℤ) : (shift T m θ u).coeff n = fourier n θ * u.coeff n := by
  rw [coeff_def, toCircleSobolev_shift, TauCeti.CircleSobolev.coeff_rotate, smul_eq_mul,
    coeff_def]

@[simp]
theorem shift_zero (T : ℝ) [Fact (0 < T)] (m : ℕ) (u : Sobolev T m) : shift T m 0 u = u := by
  apply ext_coeff; intro n; simp

/-- Group action law for circle translations:
`shift T m (θ + φ) u = shift T m θ (shift T m φ u)`. -/
theorem shift_add (T : ℝ) [Fact (0 < T)] (m : ℕ) (θ φ : AddCircle T) (u : Sobolev T m) :
    shift T m (θ + φ) u = shift T m θ (shift T m φ u) := by
  apply toCircleSobolev_injective
  rw [toCircleSobolev_shift, toCircleSobolev_shift, toCircleSobolev_shift,
    TauCeti.CircleSobolev.rotate_add]

@[simp]
theorem shift_symm (T : ℝ) [Fact (0 < T)] (m : ℕ) (θ : AddCircle T) :
    (shift T m θ).symm = shift T m (-θ) := by
  refine LinearIsometryEquiv.ext fun u ↦ (shift T m θ).symm_apply_eq.2 ?_
  rw [← shift_add, add_neg_cancel, shift_zero]

@[simp]
theorem toContinuousMap_shift_apply (T : ℝ) [Fact (0 < T)] {m : ℕ} (hm : 1 ≤ m)
    (θ : AddCircle T) (u : Sobolev T m) (x : AddCircle T) :
    toContinuousMap T hm (shift T m θ u) x = toContinuousMap T hm u (x + θ) := by
  rw [toContinuousMap_apply, toContinuousMap_apply, toCircleSobolev_shift,
    TauCeti.CircleSobolev.toContinuousMap_rotate]

@[simp]
theorem derivCLM_shift (T : ℝ) [Fact (0 < T)] (m : ℕ) (θ : AddCircle T) (u : Sobolev T (m + 1)) :
    derivCLM T (shift T (m + 1) θ u) = shift T m θ (derivCLM T u) := by
  apply ext_coeff; intro n; rw [coeff_derivCLM, coeff_shift, coeff_shift, coeff_derivCLM]; ring

@[simp]
theorem inclusion_shift (T : ℝ) [Fact (0 < T)] {m₁ m₂ : ℕ} (h : m₁ ≤ m₂)
    (θ : AddCircle T) (u : Sobolev T m₂) :
    inclusion h (shift T m₂ θ u) = shift T m₁ θ (inclusion h u) := by
  apply ext_coeff; intro n; simp

@[simp]
theorem meanCLM_shift (T : ℝ) [Fact (0 < T)] (m : ℕ) (θ : AddCircle T) (u : Sobolev T m) :
    meanCLM T m (shift T m θ u) = meanCLM T m u := by simp [meanCLM_def]

@[simp]
theorem shift_constCLM (T : ℝ) [Fact (0 < T)] (m : ℕ) (θ : AddCircle T) (c : ℝ) :
    shift T m θ (constCLM T m c) = constCLM T m c := by
  apply ext_coeff; intro n; by_cases hn : n = 0
  · subst hn; simp
  · simp [hn]

/-- Strong continuity of the translation orbit map `θ ↦ shift T m θ u`. -/
theorem continuous_shift_apply (T : ℝ) [Fact (0 < T)] (m : ℕ) (u : Sobolev T m) :
    Continuous fun θ : AddCircle T ↦ shift T m θ u := by
  rw [continuous_iff_continuousAt]; intro θ₀
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hnorm :
      Tendsto (fun θ : AddCircle T ↦ weightUpperConst T m *
        ‖TauCeti.CircleSobolev.rotate θ u.toCircleSobolev -
          TauCeti.CircleSobolev.rotate θ₀ u.toCircleSobolev‖) (𝓝 θ₀) (𝓝 0) := by
    have hrot := (TauCeti.CircleSobolev.continuous_rotate_apply u.toCircleSobolev).tendsto θ₀
    simpa only [mul_zero] using
      (tendsto_iff_norm_sub_tendsto_zero.1 hrot).const_mul (weightUpperConst T m)
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun θ ↦ ?_) hnorm
  exact norm_le_mul_norm_toCircleSobolev T m (shift T m θ u - shift T m θ₀ u)

/-- Orbit differentiability in the unit-speed translation parameter: for `u : Sobolev T (m + 1)`,
`φ ↦ shift T m (φ : AddCircle T) (inclusion (Nat.le_succ m) u)` has derivative
`shift T m (θ : AddCircle T) (derivCLM T u)` at `θ : ℝ`. -/
theorem hasDerivAt_shift (T : ℝ) [Fact (0 < T)] {m : ℕ} (u : Sobolev T (m + 1)) (θ : ℝ) :
    HasDerivAt (fun φ : ℝ ↦ shift T m (φ : AddCircle T) (inclusion (Nat.le_succ m) u))
      (shift T m (θ : AddCircle T) (derivCLM T u)) θ := by
  rw [hasDerivAt_iff_tendsto_slope_zero, tendsto_iff_norm_sub_tendsto_zero]
  have hrot := hasDerivAt_iff_tendsto_slope_zero.1
    (TauCeti.CircleSobolev.hasDerivAt_rotate (T := T)
      (show (m : ℝ) + 1 ≤ ((m + 1 : ℕ) : ℝ) by push_cast; rfl) u.toCircleSobolev θ)
  have hrot' := by
    simpa only [mul_zero] using (tendsto_iff_norm_sub_tendsto_zero.1 hrot).const_mul
      (weightUpperConst T m)
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun τ ↦ ?_) hrot'
  have hle := norm_le_mul_norm_toCircleSobolev T m
    (τ⁻¹ • (shift T m ((θ + τ : ℝ) : AddCircle T) (inclusion (Nat.le_succ m) u) -
        shift T m (θ : AddCircle T) (inclusion (Nat.le_succ m) u)) -
      shift T m (θ : AddCircle T) (derivCLM T u))
  convert hle using 2
  rw [toCircleSobolev_sub, toCircleSobolev_smul, toCircleSobolev_sub, toCircleSobolev_shift,
    toCircleSobolev_shift, toCircleSobolev_shift, toCircleSobolev_inclusion,
    toCircleSobolev_derivCLM, ← Complex.coe_smul]

/-- Orbit differentiability along a constant-speed translation line `t' ↦ shift T m (c * t') u`
for `u : Sobolev T (m + 1)` and `c t : ℝ`. -/
theorem hasDerivAt_shift_line (T : ℝ) [Fact (0 < T)] {m : ℕ} (u : Sobolev T (m + 1)) (c t : ℝ) :
    HasDerivAt (fun t' : ℝ ↦ shift T m (c * t' : ℝ) (inclusion (Nat.le_succ m) u))
      (c • shift T m (c * t : ℝ) (derivCLM T u)) t := by
  have hline : HasDerivAt (fun t' : ℝ ↦ c * t') c t := by
    simpa [id_eq] using (hasDerivAt_id t).const_mul c
  exact (hasDerivAt_shift T u (c * t)).scomp t hline

private theorem coeff_reflect_neg {T : ℝ} {m : ℕ} (u : Sobolev T m) (n : ℤ) :
    (TauCeti.CircleSobolev.reflect u.toCircleSobolev).coeff (-n) =
      star ((TauCeti.CircleSobolev.reflect u.toCircleSobolev).coeff n) := by
  rw [TauCeti.CircleSobolev.coeff_reflect, TauCeti.CircleSobolev.coeff_reflect, neg_neg,
    u.coeff_neg_eq_conj n, star_star]

private def reflectFun (T : ℝ) {m : ℕ} (u : Sobolev T m) : Sobolev T m :=
  ⟨TauCeti.CircleSobolev.reflect u.toCircleSobolev, coeff_reflect_neg u⟩

/-- Isometric circle reflection `(reflect T m u)(x) = u(-x)` on `Sobolev T m`, delegating to
`TauCeti.CircleSobolev.reflect`. -/
def reflect (T : ℝ) [Fact (0 < T)] (m : ℕ) : Sobolev T m ≃ₗᵢ[ℝ] Sobolev T m where
  toFun := reflectFun T
  invFun := reflectFun T
  map_add' u v := by
    apply toCircleSobolev_injective
    change TauCeti.CircleSobolev.reflect (u + v).toCircleSobolev =
      TauCeti.CircleSobolev.reflect u.toCircleSobolev +
        TauCeti.CircleSobolev.reflect v.toCircleSobolev
    rw [toCircleSobolev_add, map_add]
  map_smul' r u := by
    apply toCircleSobolev_injective
    change TauCeti.CircleSobolev.reflect (r • u).toCircleSobolev =
      (r • reflectFun T u).toCircleSobolev
    rw [toCircleSobolev_smul, toCircleSobolev_smul, ← Complex.coe_smul, map_smul,
      Complex.coe_smul]; rfl
  left_inv u := by
    apply ext_coeff; intro n
    change (TauCeti.CircleSobolev.reflect (TauCeti.CircleSobolev.reflect u.toCircleSobolev)).coeff
      n = u.coeff n; simp [coeff_def]
  right_inv u := by
    apply ext_coeff; intro n
    change (TauCeti.CircleSobolev.reflect (TauCeti.CircleSobolev.reflect u.toCircleSobolev)).coeff
      n = u.coeff n; simp [coeff_def]
  norm_map' u := by
    refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
    refine (hasSum_norm_sq (reflectFun T u)).unique ?_
    refine ((Equiv.neg ℤ).hasSum_iff.2 (hasSum_norm_sq u)).congr_fun fun n ↦ ?_
    have hc : (reflectFun T u).coeff n = u.coeff (-n) := by
      change (TauCeti.CircleSobolev.reflect u.toCircleSobolev).coeff n = _
      rw [TauCeti.CircleSobolev.coeff_reflect, coeff_def]
    simp only [Function.comp_apply, Equiv.neg_apply, derivWeightSq_neg, hc]

@[simp]
theorem toCircleSobolev_reflect (T : ℝ) [Fact (0 < T)] (m : ℕ) (u : Sobolev T m) :
    (reflect T m u).toCircleSobolev = TauCeti.CircleSobolev.reflect u.toCircleSobolev := by
  simp [reflect, reflectFun]

@[simp]
theorem coeff_reflect (T : ℝ) [Fact (0 < T)] (m : ℕ) (u : Sobolev T m) (n : ℤ) :
    (reflect T m u).coeff n = u.coeff (-n) := by
  rw [coeff_def, toCircleSobolev_reflect, TauCeti.CircleSobolev.coeff_reflect, coeff_def]

@[simp]
theorem reflect_reflect (T : ℝ) [Fact (0 < T)] (m : ℕ) (u : Sobolev T m) :
    reflect T m (reflect T m u) = u := by apply ext_coeff; intro n; simp

@[simp]
theorem reflect_symm (T : ℝ) [Fact (0 < T)] (m : ℕ) : (reflect T m).symm = reflect T m := by
  refine LinearIsometryEquiv.ext fun u ↦ (reflect T m).symm_apply_eq.2 ?_; rw [reflect_reflect]

@[simp]
theorem toContinuousMap_reflect_apply (T : ℝ) [Fact (0 < T)] {m : ℕ} (hm : 1 ≤ m)
    (u : Sobolev T m) (x : AddCircle T) :
    toContinuousMap T hm (reflect T m u) x = toContinuousMap T hm u (-x) := by
  rw [toContinuousMap_apply, toContinuousMap_apply, TauCeti.CircleSobolev.toContinuousMap_apply,
    TauCeti.CircleSobolev.toContinuousMap_apply]
  congr 1; rw [← (Equiv.neg ℤ).tsum_eq]; refine tsum_congr fun n ↦ ?_
  simp only [Equiv.neg_apply, toCircleSobolev_reflect, TauCeti.CircleSobolev.coeff_reflect,
    smul_eq_mul, neg_neg]
  rw [show fourier (-n) x = fourier n (-x) by simp [fourier_apply]]

@[simp]
theorem derivCLM_reflect (T : ℝ) [Fact (0 < T)] (m : ℕ) (u : Sobolev T (m + 1)) :
    derivCLM T (reflect T (m + 1) u) = -reflect T m (derivCLM T u) := by
  apply ext_coeff; intro n
  rw [coeff_derivCLM, coeff_reflect, coeff_neg, coeff_reflect, coeff_derivCLM]; push_cast; ring

@[simp]
theorem inclusion_reflect (T : ℝ) [Fact (0 < T)] {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) (u : Sobolev T m₂) :
    inclusion h (reflect T m₂ u) = reflect T m₁ (inclusion h u) := by
  apply ext_coeff; intro n; simp

@[simp]
theorem meanCLM_reflect (T : ℝ) [Fact (0 < T)] (m : ℕ) (u : Sobolev T m) :
    meanCLM T m (reflect T m u) = meanCLM T m u := by simp [meanCLM_def]

@[simp]
theorem reflect_constCLM (T : ℝ) [Fact (0 < T)] (m : ℕ) (c : ℝ) :
    reflect T m (constCLM T m c) = constCLM T m c := by
  apply ext_coeff; intro n; by_cases hn : n = 0
  · subst hn; simp
  · simp [hn]

@[simp]
theorem reflect_cosMode (T : ℝ) [Fact (0 < T)] (m l : ℕ) :
    reflect T m (cosMode T m l) = cosMode T m l := by
  apply ext_coeff; intro n; rw [coeff_reflect, coeff_cosMode, coeff_cosMode]
  simp [neg_eq_iff_eq_neg, add_comm]

@[simp]
theorem reflect_sinMode (T : ℝ) [Fact (0 < T)] (m l : ℕ) :
    reflect T m (sinMode T m l) = -sinMode T m l := by
  apply ext_coeff; intro n; rw [coeff_reflect, coeff_neg, coeff_sinMode, coeff_sinMode]
  simp only [neg_eq_iff_eq_neg, neg_neg]; ring

/-- Commutation relation between circle reflection and translation:
`reflect T m (shift T m θ u) = shift T m (-θ) (reflect T m u)`. -/
theorem reflect_shift (T : ℝ) [Fact (0 < T)] (m : ℕ) (θ : AddCircle T) (u : Sobolev T m) :
    reflect T m (shift T m θ u) = shift T m (-θ) (reflect T m u) := by
  apply ext_coeff; intro n; rw [coeff_reflect, coeff_shift, coeff_shift, coeff_reflect]
  rw [show fourier (-n) θ = fourier n (-θ) by simp [fourier_apply]]

private theorem coeff_convolution_neg {T : ℝ} {m : ℕ} (hm : 1 ≤ m) (u v : Sobolev T m) (n : ℤ) :
    (TauCeti.CircleSobolev.convolution (half_lt_natCast hm) (ContinuousLinearMap.mul ℂ ℂ)
        u.toCircleSobolev v.toCircleSobolev).coeff (-n) =
      star ((TauCeti.CircleSobolev.convolution (half_lt_natCast hm)
        (ContinuousLinearMap.mul ℂ ℂ) u.toCircleSobolev v.toCircleSobolev).coeff n) := by
  have hs := TauCeti.CircleSobolev.hasSum_coeff_convolution (half_lt_natCast hm)
    (ContinuousLinearMap.mul ℂ ℂ) u.toCircleSobolev v.toCircleSobolev n
  have hs_star := hs.map Complex.conjCLE Complex.conjCLE.continuous
  have hs_congr :
      HasSum
        ((fun k : ℤ ↦
            u.toCircleSobolev.coeff (-n - k) * v.toCircleSobolev.coeff k) ∘ Equiv.neg ℤ)
        (Complex.conjCLE ((TauCeti.CircleSobolev.convolution (half_lt_natCast hm)
          (ContinuousLinearMap.mul ℂ ℂ) u.toCircleSobolev v.toCircleSobolev).coeff n)) := by
    refine hs_star.congr_fun fun k ↦ ?_
    dsimp only [Function.comp_apply, Equiv.neg_apply]
    change (u.toCircleSobolev.coeff (-n - -k) * v.toCircleSobolev.coeff (-k)) =
      star (u.toCircleSobolev.coeff (n - k) * v.toCircleSobolev.coeff k)
    rw [star_mul', ← u.coeff_neg_eq_conj (n - k), ← v.coeff_neg_eq_conj k,
      show (-n - -k : ℤ) = -(n - k) by ring, mul_comm]
  have hs_neg := (Equiv.neg ℤ).hasSum_iff.1 hs_congr
  exact (TauCeti.CircleSobolev.hasSum_coeff_convolution (half_lt_natCast hm)
    (ContinuousLinearMap.mul ℂ ℂ) u.toCircleSobolev v.toCircleSobolev (-n)).unique hs_neg

private def mulFun (T : ℝ) {m : ℕ} (hm : 1 ≤ m) (u v : Sobolev T m) : Sobolev T m :=
  ⟨TauCeti.CircleSobolev.convolution (half_lt_natCast hm) (ContinuousLinearMap.mul ℂ ℂ)
    u.toCircleSobolev v.toCircleSobolev, coeff_convolution_neg hm u v⟩

private def mulBilin (T : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    Sobolev T m →ₗ[ℝ] Sobolev T m →ₗ[ℝ] Sobolev T m :=
  LinearMap.mk₂ ℝ (mulFun T hm)
    (fun u₁ u₂ v ↦ by
      apply toCircleSobolev_injective
      change TauCeti.CircleSobolev.convolution (half_lt_natCast hm)
        (ContinuousLinearMap.mul ℂ ℂ) (u₁ + u₂).toCircleSobolev v.toCircleSobolev = _
      rw [toCircleSobolev_add, map_add, add_apply]; rfl)
    (fun r u v ↦ by
      apply toCircleSobolev_injective
      change TauCeti.CircleSobolev.convolution (half_lt_natCast hm)
        (ContinuousLinearMap.mul ℂ ℂ) (r • u).toCircleSobolev v.toCircleSobolev =
        (r • mulFun T hm u v).toCircleSobolev
      rw [toCircleSobolev_smul, toCircleSobolev_smul, ← Complex.coe_smul, map_smul,
        smul_apply, Complex.coe_smul]; rfl)
    (fun u v₁ v₂ ↦ by
      apply toCircleSobolev_injective
      change TauCeti.CircleSobolev.convolution (half_lt_natCast hm)
        (ContinuousLinearMap.mul ℂ ℂ) u.toCircleSobolev (v₁ + v₂).toCircleSobolev = _
      rw [toCircleSobolev_add, map_add]; rfl)
    (fun r u v ↦ by
      apply toCircleSobolev_injective
      change TauCeti.CircleSobolev.convolution (half_lt_natCast hm)
        (ContinuousLinearMap.mul ℂ ℂ) u.toCircleSobolev (r • v).toCircleSobolev =
        (r • mulFun T hm u v).toCircleSobolev
      rw [toCircleSobolev_smul, toCircleSobolev_smul, ← Complex.coe_smul, map_smul,
        Complex.coe_smul]; rfl)

/-- Continuous bilinear multiplication `(u, v) ↦ u * v` on `Sobolev T m` for `1 ≤ m`,
delegating to `TauCeti.CircleSobolev.convolution`. -/
def mulCLM (T : ℝ) [Fact (0 < T)] {m : ℕ} (hm : 1 ≤ m) :
    Sobolev T m →L[ℝ] Sobolev T m →L[ℝ] Sobolev T m :=
  (mulBilin T hm).mkContinuous₂
    (weightUpperConst T m *
      (2 ^ ((m : ℝ) + 1) * √(∑' n : ℤ, TauCeti.CircleSobolev.weight (-(2 * (m : ℝ))) n) *
        (weightLowerConst T m)⁻¹ * (weightLowerConst T m)⁻¹))
    fun u v ↦ by
      have h1 := norm_le_mul_norm_toCircleSobolev T m (mulFun T hm u v)
      have hconv := TauCeti.CircleSobolev.norm_convolution_le (half_lt_natCast hm)
        (ContinuousLinearMap.mul ℂ ℂ) u.toCircleSobolev v.toCircleSobolev
      have hmul : ‖ContinuousLinearMap.mul ℂ ℂ‖ ≤ 1 := ContinuousLinearMap.opNorm_mul_le ℂ ℂ
      have hu := norm_toCircleSobolev_le T m u; have hv := norm_toCircleSobolev_le T m v
      have hC0 : 0 ≤ 2 ^ ((m : ℝ) + 1) *
          √(∑' n : ℤ, TauCeti.CircleSobolev.weight (-(2 * (m : ℝ))) n) := by positivity
      have hwl : 0 ≤ (weightLowerConst T m)⁻¹ := inv_nonneg.2 (weightLowerConst_pos T m).le
      have hwu : 0 ≤ weightUpperConst T m := (weightUpperConst_pos T m).le
      calc ‖mulBilin T hm u v‖
          ≤ weightUpperConst T m * ‖(mulFun T hm u v).toCircleSobolev‖ := h1
        _ ≤ weightUpperConst T m * (2 ^ ((m : ℝ) + 1) *
              √(∑' n : ℤ, TauCeti.CircleSobolev.weight (-(2 * (m : ℝ))) n) *
              1 * ((weightLowerConst T m)⁻¹ * ‖u‖) * ((weightLowerConst T m)⁻¹ * ‖v‖)) :=
            mul_le_mul_of_nonneg_left (hconv.trans (by gcongr)) hwu
        _ = _ := by ring

/-- Fourier coefficients of the Sobolev product `mulCLM T hm u v` as a discrete convolution. -/
theorem coeff_mulCLM (T : ℝ) [Fact (0 < T)] {m : ℕ} (hm : 1 ≤ m) (u v : Sobolev T m)
    (n : ℤ) :
    (mulCLM T hm u v).coeff n = ∑' k : ℤ, u.coeff (n - k) * v.coeff k := by
  change (TauCeti.CircleSobolev.convolution (half_lt_natCast hm)
    (ContinuousLinearMap.mul ℂ ℂ) u.toCircleSobolev v.toCircleSobolev).coeff n = _
  rw [TauCeti.CircleSobolev.coeff_convolution_apply]; rfl

@[simp]
theorem toContinuousMap_mulCLM_apply (T : ℝ) [Fact (0 < T)] {m : ℕ} (hm : 1 ≤ m)
    (u v : Sobolev T m) (x : AddCircle T) :
    toContinuousMap T hm (mulCLM T hm u v) x =
      toContinuousMap T hm u x * toContinuousMap T hm v x := by
  rw [toContinuousMap_apply]
  have hconv :
      (mulCLM T hm u v).toCircleSobolev =
        TauCeti.CircleSobolev.convolution (half_lt_natCast hm)
          (ContinuousLinearMap.mul ℂ ℂ) u.toCircleSobolev v.toCircleSobolev := by
    rw [mulCLM]; rfl
  rw [hconv, TauCeti.CircleSobolev.toContinuousMap_convolution_apply,
    ContinuousLinearMap.mul_apply', ← ofReal_toContinuousMap_apply T hm u x,
    ← ofReal_toContinuousMap_apply T hm v x, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- Commutativity of `mulCLM`. -/
theorem mulCLM_comm (T : ℝ) [Fact (0 < T)] {m : ℕ} (hm : 1 ≤ m) (u v : Sobolev T m) :
    mulCLM T hm u v = mulCLM T hm v u := by
  apply toContinuousMap_injective T hm; ext x; simp [mul_comm]

/-- Associativity of `mulCLM`. -/
theorem mulCLM_assoc (T : ℝ) [Fact (0 < T)] {m : ℕ} (hm : 1 ≤ m) (u v w : Sobolev T m) :
    mulCLM T hm (mulCLM T hm u v) w = mulCLM T hm u (mulCLM T hm v w) := by
  apply toContinuousMap_injective T hm; ext x; simp [mul_assoc]

@[simp]
theorem mulCLM_constCLM_left (T : ℝ) [Fact (0 < T)] {m : ℕ} (hm : 1 ≤ m) (c : ℝ)
    (u : Sobolev T m) :
    mulCLM T hm (constCLM T m c) u = c • u := by
  apply toContinuousMap_injective T hm; ext x; simp

@[simp]
theorem mulCLM_constCLM_right (T : ℝ) [Fact (0 < T)] {m : ℕ} (hm : 1 ≤ m) (u : Sobolev T m)
    (c : ℝ) :
    mulCLM T hm u (constCLM T m c) = c • u := by
  rw [mulCLM_comm, mulCLM_constCLM_left]

@[simp]
theorem inclusion_mulCLM (T : ℝ) [Fact (0 < T)] {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (h : m₁ ≤ m₂)
    (u v : Sobolev T m₂) :
    inclusion h (mulCLM T (hm₁.trans h) u v) =
      mulCLM T hm₁ (inclusion h u) (inclusion h v) := by
  apply toContinuousMap_injective T hm₁; ext x; simp

@[simp]
theorem shift_mulCLM (T : ℝ) [Fact (0 < T)] {m : ℕ} (hm : 1 ≤ m) (θ : AddCircle T)
    (u v : Sobolev T m) :
    shift T m θ (mulCLM T hm u v) = mulCLM T hm (shift T m θ u) (shift T m θ v) := by
  apply toContinuousMap_injective T hm; ext x; simp

@[simp]
theorem reflect_mulCLM (T : ℝ) [Fact (0 < T)] {m : ℕ} (hm : 1 ≤ m) (u v : Sobolev T m) :
    reflect T m (mulCLM T hm u v) = mulCLM T hm (reflect T m u) (reflect T m v) := by
  apply toContinuousMap_injective T hm; ext x; simp

/-- Leibniz product rule for `derivCLM` and `mulCLM` on `Sobolev T (m + 1)` (`1 ≤ m`). -/
theorem derivCLM_mulCLM (T : ℝ) [Fact (0 < T)] {m : ℕ} (hm : 1 ≤ m)
    (u v : Sobolev T (m + 1)) :
    derivCLM T (mulCLM T (by omega) u v) =
      mulCLM T hm (derivCLM T u) (inclusion (Nat.le_succ m) v) +
        mulCLM T hm (inclusion (Nat.le_succ m) u) (derivCLM T v) := by
  apply toContinuousMap_injective T hm; ext x
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
  have hLHS := hasDerivAt_toContinuousMap T hm (mulCLM T (by omega) u v) x
  have hRHS := (hasDerivAt_toContinuousMap T hm u x).mul (hasDerivAt_toContinuousMap T hm v x)
  rw [show
      (fun y : ℝ ↦ toContinuousMap T (by omega) (mulCLM T (by omega) u v) (y : AddCircle T)) =
        fun y : ℝ ↦
          toContinuousMap T (by omega) u (y : AddCircle T) *
            toContinuousMap T (by omega) v (y : AddCircle T) from by ext y; simp] at hLHS
  simpa only [map_add, add_apply, toContinuousMap_mulCLM_apply,
    toContinuousMap_inclusion] using hLHS.unique hRHS

private def mulL2Fun (T : ℝ) [Fact (0 < T)] (u : Sobolev T 1) (v : Sobolev T 0) :
    Sobolev T 0 :=
  (equivLpZero T).symm
    (ContinuousMap.toLp ⊤ (volume : Measure (AddCircle T)) ℝ (toContinuousMap T le_rfl u) •
      equivLpZero T v)

private theorem lpSMul_smul_left (T : ℝ) [Fact (0 < T)] (r : ℝ)
    (f : Lp ℝ ⊤ (volume : Measure (AddCircle T)))
    (g : Lp ℝ 2 (volume : Measure (AddCircle T))) :
    (r • f) • g = r • (f • g) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_lpSMul (r := 2) (r • f) g, Lp.coeFn_smul r (f • g),
    Lp.coeFn_lpSMul (r := 2) f g, Lp.coeFn_smul r f] with x h1 h2 h3 h4
  rw [h1, h2, Pi.smul_apply', Pi.smul_apply, h3, h4, Pi.smul_apply, Pi.smul_apply', smul_eq_mul,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_assoc]

private theorem lpSMul_smul_right (T : ℝ) [Fact (0 < T)] (r : ℝ)
    (f : Lp ℝ ⊤ (volume : Measure (AddCircle T)))
    (g : Lp ℝ 2 (volume : Measure (AddCircle T))) :
    f • (r • g) = r • (f • g) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_lpSMul (r := 2) f (r • g), Lp.coeFn_smul r (f • g),
    Lp.coeFn_lpSMul (r := 2) f g, Lp.coeFn_smul r g] with x h1 h2 h3 h4
  rw [h1, h2, Pi.smul_apply', Pi.smul_apply, h3, h4, Pi.smul_apply, Pi.smul_apply', smul_eq_mul,
    smul_eq_mul, smul_eq_mul, smul_eq_mul]; ring

private def mulL2Bilin (T : ℝ) [Fact (0 < T)] :
    Sobolev T 1 →ₗ[ℝ] Sobolev T 0 →ₗ[ℝ] Sobolev T 0 :=
  LinearMap.mk₂ ℝ (mulL2Fun T)
    (fun u₁ u₂ v ↦ by simp only [mulL2Fun, map_add, Lp.smul_add])
    (fun r u v ↦ by simp only [mulL2Fun, map_smul, lpSMul_smul_left])
    (fun u v₁ v₂ ↦ by simp only [mulL2Fun, map_add, Lp.add_smul])
    (fun r u v ↦ by simp only [mulL2Fun, map_smul, lpSMul_smul_right])

/-- Continuous bilinear multiplication `Sobolev T 1 →L[ℝ] Sobolev T 0 →L[ℝ] Sobolev T 0`
extending `mulCLM` to `H¹ × L² → L²`. -/
def mulL2CLM (T : ℝ) [Fact (0 < T)] : Sobolev T 1 →L[ℝ] Sobolev T 0 →L[ℝ] Sobolev T 0 :=
  (mulL2Bilin T).mkContinuous₂
    ‖(toContinuousMap T le_rfl : Sobolev T 1 →L[ℝ] C(AddCircle T, ℝ))‖
    fun u v ↦ by
      change ‖mulL2Fun T u v‖ ≤ _
      rw [mulL2Fun, (equivLpZero T).symm.norm_map]
      have h1 := Lp.norm_smul_le (r := 2)
        (ContinuousMap.toLp ⊤ (volume : Measure (AddCircle T)) ℝ (toContinuousMap T le_rfl u))
        (equivLpZero T v)
      have htop :
          ‖ContinuousMap.toLp ⊤ (volume : Measure (AddCircle T)) ℝ (toContinuousMap T le_rfl u)‖ ≤
            ‖toContinuousMap T le_rfl u‖ := by
        have h := ContinuousMap.toLp_norm_le (E := ℝ) (p := ⊤) (𝕜 := ℝ)
          (volume : Measure (AddCircle T))
        have h1 : (measureUnivNNReal (volume : Measure (AddCircle T)) ^
            (⊤ : ℝ≥0∞).toReal⁻¹ : ℝ) = 1 := by simp
        simpa only [one_mul] using ContinuousLinearMap.le_of_opNorm_le _ (h.trans_eq h1) _
      have hu := (toContinuousMap T le_rfl).le_opNorm u
      have hv : ‖equivLpZero T v‖ = ‖v‖ := (equivLpZero T).norm_map v
      calc ‖ContinuousMap.toLp ⊤ (volume : Measure (AddCircle T)) ℝ (toContinuousMap T le_rfl u) •
              equivLpZero T v‖
          ≤ ‖ContinuousMap.toLp ⊤ (volume : Measure (AddCircle T)) ℝ
                (toContinuousMap T le_rfl u)‖ * ‖equivLpZero T v‖ := h1
        _ ≤ ‖toContinuousMap T le_rfl u‖ * ‖v‖ := by
            rw [hv]; exact mul_le_mul_of_nonneg_right htop (norm_nonneg v)
        _ ≤ ‖(toContinuousMap T le_rfl : Sobolev T 1 →L[ℝ] C(AddCircle T, ℝ))‖ * ‖u‖ * ‖v‖ :=
            mul_le_mul_of_nonneg_right hu (norm_nonneg v)

/-- Almost-everywhere pointwise characterization of `mulL2CLM`: `toLp T 0 (mulL2CLM T u v)`
equals `x ↦ toContinuousMap T le_rfl u x * toLp T 0 v x` almost everywhere. -/
theorem toLp_mulL2CLM_ae (T : ℝ) [Fact (0 < T)] (u : Sobolev T 1) (v : Sobolev T 0) :
    (toLp T 0 (mulL2CLM T u v) : AddCircle T → ℝ) =ᵐ[volume]
      fun x ↦ toContinuousMap T le_rfl u x * toLp T 0 v x := by
  have heq :
      toLp T 0 (mulL2CLM T u v) =
        ContinuousMap.toLp ⊤ (volume : Measure (AddCircle T)) ℝ (toContinuousMap T le_rfl u) •
          equivLpZero T v := by
    rw [toLp_zero]; exact (equivLpZero T).apply_symm_apply _
  rw [heq]
  filter_upwards [Lp.coeFn_lpSMul (r := 2)
      (ContinuousMap.toLp ⊤ (volume : Measure (AddCircle T)) ℝ (toContinuousMap T le_rfl u))
      (equivLpZero T v),
    ContinuousMap.coeFn_toLp (E := ℝ) (p := ⊤) (μ := (volume : Measure (AddCircle T))) (𝕜 := ℝ)
      (toContinuousMap T le_rfl u)] with x h1 h2
  rw [h1, Pi.smul_apply', h2, smul_eq_mul, toLp_zero]

/-- Compatibility of `mulL2CLM` with `mulCLM` along `inclusion : Sobolev T 1 →L[ℝ] Sobolev T 0`.
-/
theorem mulL2CLM_inclusion_right (T : ℝ) [Fact (0 < T)] (u w : Sobolev T 1) :
    mulL2CLM T u (inclusion (Nat.zero_le 1) w) =
      inclusion (Nat.zero_le 1) (mulCLM T le_rfl u w) := by
  apply (equivLpZero T).injective
  rw [← toLp_zero, ← toLp_zero, toLp_inclusion]
  apply Lp.ext
  filter_upwards [toLp_mulL2CLM_ae T u (inclusion (Nat.zero_le 1) w),
    ae_toLp_eq_toContinuousMap T le_rfl w,
    ae_toLp_eq_toContinuousMap T le_rfl (mulCLM T le_rfl u w)] with x h1 h2 h3
  rw [h1, toLp_inclusion, h2, h3, toContinuousMap_mulCLM_apply]

/-- Equivariance of `mulL2CLM` under circle translations `shift`. -/
theorem shift_mulL2CLM (T : ℝ) [Fact (0 < T)] (θ : AddCircle T) (u : Sobolev T 1)
    (v : Sobolev T 0) :
    shift T 0 θ (mulL2CLM T u v) = mulL2CLM T (shift T 1 θ u) (shift T 0 θ v) := by
  let L₁ : Sobolev T 0 →L[ℝ] Sobolev T 0 :=
    (shift T 0 θ).toContinuousLinearEquiv.toContinuousLinearMap.comp (mulL2CLM T u)
  let L₂ : Sobolev T 0 →L[ℝ] Sobolev T 0 :=
    (mulL2CLM T (shift T 1 θ u)).comp (shift T 0 θ).toContinuousLinearEquiv.toContinuousLinearMap
  have hagree :
      ∀ w : Sobolev T 1, L₁ (inclusion (Nat.zero_le 1) w) = L₂ (inclusion (Nat.zero_le 1) w) := by
    intro w
    change shift T 0 θ (mulL2CLM T u (inclusion (Nat.zero_le 1) w)) =
      mulL2CLM T (shift T 1 θ u) (shift T 0 θ (inclusion (Nat.zero_le 1) w))
    rw [mulL2CLM_inclusion_right, ← inclusion_shift, shift_mulCLM, ← mulL2CLM_inclusion_right,
      inclusion_shift]
  have hfun : (L₁ : Sobolev T 0 → Sobolev T 0) = L₂ :=
    (denseRange_inclusion (T := T) (Nat.zero_le 1)).equalizer L₁.continuous L₂.continuous
      (funext hagree)
  exact congrFun hfun v

end SymmetriesAndAlgebra

end Sobolev

end AddCircle
