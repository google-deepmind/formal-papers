module

public import Mathlib.Analysis.BoundedVariation
public import Mathlib.Analysis.Convolution
public import Mathlib.Topology.MetricSpace.Holder
public import TauCeti.Analysis.Fourier.AddCircle
public import TauCeti.Analysis.Normed.Group.AddCircle

import TauCeti.Analysis.Fourier.FourierCoeffOn
import TauCeti.MeasureTheory.Function.Lp.Translation

/-!
# Periodic Convolution, Moduli of Continuity, and Quantitative Fourier Decay

This module develops periodic scalar–vector convolution on `AddCircle T` (`[Fact (0 < T)]`) with
normalized Haar measure `haarAddCircle`, the $L^1$ and uniform moduli of continuity (on integrable
and bounded maps `AddCircle T → E`), the half-period translation difference identity, quantitative
$O(|n|^{-\alpha})$ Hölder Fourier decay, and the Tauber–Jordan $O(|n|^{-1})$ bounded-variation
Fourier decay bound on `[a, b]` with its sharp odd-harmonic step witness on `[0, 1]`.

## Main declarations

* `AddCircle.circleConv`, `AddCircle.ae_integrable_circleConv_slice`,
  `AddCircle.integrable_circleConv_slice_of_norm_le`, `AddCircle.integral_norm_circleConv_le`,
  `AddCircle.fourierCoeff_circleConv`: periodic convolution, Young bounds, and convolution theorem.
* `AddCircle.l1Modulus`, `AddCircle.supModulus`,
  `AddCircle.two_smul_fourierCoeff_eq_integral_sub_half_period`,
  `AddCircle.norm_fourierCoeff_le_half_l1Modulus`,
  `AddCircle.norm_fourierCoeff_le_half_supModulus`: moduli of continuity and half-period bounds.
* `AddCircle.norm_fourierCoeff_le_of_norm_sub_le_mul_dist_rpow`,
  `AddCircle.norm_fourierCoeff_le_of_holderWith`: quantitative Hölder Fourier decay.
* `MeasureTheory.norm_fourierCoeffOn_le_of_boundedVariationOn`,
  `AddCircle.halfPeriodStep`, `AddCircle.norm_fourierCoeffOn_halfPeriodStep_odd`: Tauber–Jordan
  bounded-variation decay and sharp odd-harmonic step witness.

## References

* Jessica Taylor, *Dice enterprises and polynomial approximation: uniform query tails*,
  arXiv:2610.38964 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ComplexConjugate Convolution ENNReal NNReal Real Topology

namespace AddCircle

/-! ### 1. Spatial Translation and Periodic Convolution on `AddCircle T` -/

private lemma fourier_apply_add_eq {T : ℝ} (n : ℤ) (x y : AddCircle T) :
    fourier n (x + y) = fourier n x * fourier n y := by
  rw [← TauCeti.fourierAddChar_apply, AddChar.map_add_eq_mul,
    TauCeti.fourierAddChar_apply, TauCeti.fourierAddChar_apply]

section TranslationAndConvolution

variable {T : ℝ} [hT : Fact (0 < T)]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Translating `f : AddCircle T → E` by `+ y` multiplies its `n`-th Fourier coefficient by
`fourier n y`. -/
theorem fourierCoeff_comp_add_right (f : AddCircle T → E) (y : AddCircle T) (n : ℤ) :
    fourierCoeff (fun x ↦ f (x + y)) n = fourier n y • fourierCoeff f n := by
  rw [fourierCoeff, fourierCoeff, ← integral_add_right_eq_self (μ := haarAddCircle) _ (-y),
    ← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  have hchar : fourier (-n) (x + -y) = fourier n y * fourier (-n) x := by
    rw [fourier_apply_add_eq, fourier_apply (x := -y), smul_neg, neg_smul, neg_neg,
      ← fourier_apply, mul_comm]
  rw [add_assoc, neg_add_cancel, add_zero, hchar, mul_smul]

/-- Translating `f : AddCircle T → E` by `- y` multiplies its `n`-th Fourier coefficient by
`fourier (-n) y`. -/
theorem fourierCoeff_comp_sub_right (f : AddCircle T → E) (y : AddCircle T) (n : ℤ) :
    fourierCoeff (fun x ↦ f (x - y)) n = fourier (-n) y • fourierCoeff f n := by
  simpa [sub_eq_add_neg, fourier_apply, smul_neg, neg_smul] using
    fourierCoeff_comp_add_right f (-y) n

/-- **Periodic convolution** of a scalar kernel `k : AddCircle T → ℂ` with `f : AddCircle T → E`
with respect to normalized Haar probability measure `haarAddCircle`. -/
def circleConv (k : AddCircle T → ℂ) (f : AddCircle T → E) (x : AddCircle T) : E :=
  ∫ y : AddCircle T, k y • f (x - y) ∂haarAddCircle

/-- Function-level definitional formula for `AddCircle.circleConv`. -/
theorem circleConv_def (k : AddCircle T → ℂ) (f : AddCircle T → E) :
    circleConv k f = fun x ↦ ∫ y : AddCircle T, k y • f (x - y) ∂haarAddCircle := by rfl

/-- Pointwise evaluation formula for `AddCircle.circleConv`. -/
@[simp, grind =] theorem circleConv_apply (k : AddCircle T → ℂ) (f : AddCircle T → E)
    (x : AddCircle T) : circleConv k f x = ∫ y : AddCircle T, k y • f (x - y) ∂haarAddCircle := by
  rfl

/-- `AddCircle.circleConv` agrees with `MeasureTheory.convolution` for
`ContinuousLinearMap.lsmul ℂ ℂ` and `haarAddCircle`. -/
theorem circleConv_eq_convolution (k : AddCircle T → ℂ) (f : AddCircle T → E) :
    circleConv k f = (k ⋆[ContinuousLinearMap.lsmul ℂ ℂ, haarAddCircle] f) := by rfl

/-- Symmetric form of `AddCircle.circleConv` via the Haar change of variables `y ↦ x - y`. -/
theorem circleConv_eq_swap (k : AddCircle T → ℂ) (f : AddCircle T → E) (x : AddCircle T) :
    circleConv k f x = ∫ y : AddCircle T, k (x - y) • f y ∂haarAddCircle := by
  rw [circleConv_eq_convolution, MeasureTheory.convolution_lsmul_swap]

/-- Periodic convolution with the zero kernel vanishes identically. -/
@[simp, grind =] theorem circleConv_zero_left (f : AddCircle T → E) :
    circleConv (0 : AddCircle T → ℂ) f = 0 := by ext x; simp [circleConv]

/-- Periodic convolution with the zero function vanishes identically. -/
@[simp, grind =] theorem circleConv_zero_right (k : AddCircle T → ℂ) :
    circleConv k (0 : AddCircle T → E) = 0 := by ext x; simp [circleConv]

/-- Convolution of a constant vector `c : E` against `k` scales `c` by `∫ k ∂haarAddCircle`. -/
theorem circleConv_const [CompleteSpace E] (k : AddCircle T → ℂ) (c : E) (x : AddCircle T) :
    circleConv k (fun _ ↦ c) x = (∫ y : AddCircle T, k y ∂haarAddCircle) • c := by
  rw [circleConv_apply, integral_smul_const]

/-- Periodic convolution against `fourier n` produces `fourier n x • fourierCoeff f n`. -/
theorem circleConv_fourier_left (n : ℤ) (f : AddCircle T → E) (x : AddCircle T) :
    circleConv (fourier n) f x = fourier n x • fourierCoeff f n := by
  rw [circleConv_eq_swap, fourierCoeff]
  have hterm (y : AddCircle T) :
      fourier n (x - y) • f y = fourier n x • (fourier (-n) y • f y) := by
    rw [sub_eq_add_neg, fourier_apply_add_eq, fourier_apply (x := -y), smul_neg,
      ← neg_smul, ← fourier_apply, mul_smul]
  simp_rw [hterm, integral_smul]

/-- **Commutativity of scalar periodic convolution** on `AddCircle T`. -/
theorem circleConv_comm (k g : AddCircle T → ℂ) : circleConv k g = circleConv g k := by
  ext x; rw [circleConv_eq_swap, circleConv_apply]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only; simp [smul_eq_mul, mul_comm]

/-- **Almost-everywhere slice integrability** of periodic convolution for Haar-integrable `k` and
`f` on `AddCircle T`. -/
theorem ae_integrable_circleConv_slice {k : AddCircle T → ℂ} {f : AddCircle T → E}
    (hk : Integrable k haarAddCircle) (hf : Integrable f haarAddCircle) :
    ∀ᵐ x ∂haarAddCircle, Integrable (fun y ↦ k y • f (x - y)) haarAddCircle :=
  hk.ae_convolution_exists (ContinuousLinearMap.lsmul ℂ ℂ) hf

/-- **Everywhere slice integrability** of periodic convolution when `k` is Haar-integrable and `f`
is Haar-a.e. strongly measurable and uniformly bounded by `M`. -/
theorem integrable_circleConv_slice_of_norm_le {k : AddCircle T → ℂ} {f : AddCircle T → E} {M : ℝ}
    (hk : Integrable k haarAddCircle) (hf : AEStronglyMeasurable f haarAddCircle)
    (hfM : ∀ z : AddCircle T, ‖f z‖ ≤ M) (x : AddCircle T) :
    Integrable (fun y ↦ k y • f (x - y)) haarAddCircle := by
  have hf_shift : AEStronglyMeasurable (fun y ↦ f (x - y)) haarAddCircle :=
    hf.comp_quasiMeasurePreserving
      (Measure.measurePreserving_sub_left haarAddCircle x).quasiMeasurePreserving
  refine (hk.norm.mul_const M).mono' (hk.aestronglyMeasurable.smul hf_shift)
    (Eventually.of_forall fun y ↦ ?_)
  rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hfM (x - y)) (norm_nonneg _)

/-- When `k : AddCircle T → ℂ` is continuous and `f : AddCircle T → E` is Haar-integrable, every
convolution slice `y ↦ k y • f (x - y)` is Haar-integrable. -/
theorem integrable_circleConv_slice_of_continuous_left {k : AddCircle T → ℂ} {f : AddCircle T → E}
    (hk : Continuous k) (hf : Integrable f haarAddCircle) (x : AddCircle T) :
    Integrable (fun y ↦ k y • f (x - y)) haarAddCircle := by
  have hf_shift : Integrable (fun y ↦ f (x - y)) haarAddCircle :=
    (Measure.measurePreserving_sub_left haarAddCircle x).integrable_comp_of_integrable hf
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hk.continuousOn
  refine (hf_shift.norm.const_mul M).mono'
    (hk.aestronglyMeasurable.smul hf_shift.aestronglyMeasurable) (Eventually.of_forall fun y ↦ ?_)
  rw [norm_smul]; exact mul_le_mul_of_nonneg_right (hM y (mem_univ y)) (norm_nonneg _)

/-- Periodic convolution against a continuous kernel is additive in Haar-integrable arguments. -/
theorem circleConv_add_right_of_continuous_left {k : AddCircle T → ℂ} {f₁ f₂ : AddCircle T → E}
    (hk : Continuous k) (hf₁ : Integrable f₁ haarAddCircle) (hf₂ : Integrable f₂ haarAddCircle) :
    circleConv k (f₁ + f₂) = circleConv k f₁ + circleConv k f₂ := by
  ext x; simp only [circleConv_apply, Pi.add_apply, smul_add]
  exact integral_add (integrable_circleConv_slice_of_continuous_left hk hf₁ x)
    (integrable_circleConv_slice_of_continuous_left hk hf₂ x)

/-- Periodic convolution against a continuous kernel is subtractive in Haar-integrable arguments. -/
theorem circleConv_sub_right_of_continuous_left {k : AddCircle T → ℂ} {f₁ f₂ : AddCircle T → E}
    (hk : Continuous k) (hf₁ : Integrable f₁ haarAddCircle) (hf₂ : Integrable f₂ haarAddCircle) :
    circleConv k (f₁ - f₂) = circleConv k f₁ - circleConv k f₂ := by
  ext x; simp only [circleConv_apply, Pi.sub_apply, smul_sub]
  exact integral_sub (integrable_circleConv_slice_of_continuous_left hk hf₁ x)
    (integrable_circleConv_slice_of_continuous_left hk hf₂ x)

/-- **Continuity of periodic convolution (right factor continuous)**. -/
theorem continuous_circleConv_right {k : AddCircle T → ℂ} {f : AddCircle T → E}
    (hk : Integrable k haarAddCircle) (hf : Continuous f) : Continuous (circleConv k f) := by
  rw [circleConv_eq_convolution]
  exact (HasCompactSupport.of_compactSpace f).continuous_convolution_right _
    hk.locallyIntegrable hf

/-- **Continuity of periodic convolution (left factor continuous)**. -/
theorem continuous_circleConv_left {k : AddCircle T → ℂ} {f : AddCircle T → E}
    (hk : Continuous k) (hf : Integrable f haarAddCircle) : Continuous (circleConv k f) := by
  rw [circleConv_eq_convolution]
  exact (HasCompactSupport.of_compactSpace k).continuous_convolution_left _ hk
    hf.locallyIntegrable

/-- **Pointwise $L^1$-$L^\infty$ bound** for periodic convolution. -/
theorem norm_circleConv_le_of_norm_le {k : AddCircle T → ℂ} {f : AddCircle T → E} {M : ℝ}
    (hk : Integrable k haarAddCircle) (hfM : ∀ z : AddCircle T, ‖f z‖ ≤ M) (x : AddCircle T) :
    ‖circleConv k f x‖ ≤ (∫ y : AddCircle T, ‖k y‖ ∂haarAddCircle) * M := by
  rw [circleConv_apply, ← integral_mul_const]
  refine norm_integral_le_of_norm_le (hk.norm.mul_const M) (Eventually.of_forall fun y ↦ ?_)
  rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hfM (x - y)) (norm_nonneg _)

/-- **Integrability of periodic convolution** for Haar-integrable `k` and `f` on `AddCircle T`. -/
theorem integrable_circleConv {k : AddCircle T → ℂ} {f : AddCircle T → E}
    (hk : Integrable k haarAddCircle) (hf : Integrable f haarAddCircle) :
    Integrable (circleConv k f) haarAddCircle := by
  rw [circleConv_eq_convolution]; exact hk.integrable_convolution _ hf

/-- **Young's $L^1$ inequality** for periodic convolution on `AddCircle T`. -/
theorem integral_norm_circleConv_le {k : AddCircle T → ℂ} {f : AddCircle T → E}
    (hk : Integrable k haarAddCircle) (hf : Integrable f haarAddCircle) :
    ∫ x : AddCircle T, ‖circleConv k f x‖ ∂haarAddCircle ≤
      (∫ y : AddCircle T, ‖k y‖ ∂haarAddCircle) * ∫ y : AddCircle T, ‖f y‖ ∂haarAddCircle := by
  have hprod : Integrable (fun p : AddCircle T × AddCircle T ↦ k p.2 • f (p.1 - p.2))
      (haarAddCircle.prod haarAddCircle) :=
    hk.convolution_integrand (ContinuousLinearMap.lsmul ℂ ℂ) hf
  calc
    ∫ x, ‖circleConv k f x‖ ∂haarAddCircle
        ≤ ∫ x, ∫ y, ‖k y • f (x - y)‖ ∂haarAddCircle ∂haarAddCircle :=
          integral_mono (integrable_circleConv hk hf).norm
            hprod.norm.integral_prod_left fun _ ↦ norm_integral_le_integral_norm _
    _ = ∫ y, ∫ x, ‖k y‖ * ‖f (x - y)‖ ∂haarAddCircle ∂haarAddCircle := by
          simp_rw [← norm_smul]; exact integral_integral_swap hprod.norm
    _ = (∫ y, ‖k y‖ ∂haarAddCircle) * ∫ y, ‖f y‖ ∂haarAddCircle := by
          simp_rw [integral_const_mul, integral_sub_right_eq_self (μ := haarAddCircle) (‖f ·‖),
            integral_mul_const]

/-- **Fourier Convolution Theorem** on `AddCircle T` (vector-valued form). -/
theorem fourierCoeff_circleConv [CompleteSpace E] {k : AddCircle T → ℂ} {f : AddCircle T → E}
    (hk : Integrable k haarAddCircle) (hf : Integrable f haarAddCircle) (n : ℤ) :
    fourierCoeff (circleConv k f) n = fourierCoeff k n • fourierCoeff f n := by
  have hprod : Integrable (fun p : AddCircle T × AddCircle T ↦ k p.2 • f (p.1 - p.2))
      (haarAddCircle.prod haarAddCircle) :=
    hk.convolution_integrand (ContinuousLinearMap.lsmul ℂ ℂ) hf
  have hprod_fourier : Integrable
      (fun p : AddCircle T × AddCircle T ↦ fourier (-n) p.1 • (k p.2 • f (p.1 - p.2)))
      (haarAddCircle.prod haarAddCircle) :=
    hprod.bdd_smul 1 ((fourier (-n)).continuous.comp continuous_fst).aestronglyMeasurable
      (Eventually.of_forall fun p ↦ by rw [fourier_apply, Circle.norm_coe])
  calc
    fourierCoeff (circleConv k f) n
        = ∫ x, ∫ y, fourier (-n) x • (k y • f (x - y)) ∂haarAddCircle ∂haarAddCircle :=
          integral_congr_ae ((ae_integrable_circleConv_slice hk hf).mono fun x _ ↦
            (integral_smul (fourier (-n) x) fun y ↦ k y • f (x - y)).symm)
    _ = ∫ y, ∫ x, fourier (-n) x • (k y • f (x - y)) ∂haarAddCircle ∂haarAddCircle :=
          integral_integral_swap hprod_fourier
    _ = ∫ y, (fourier (-n) y * k y) • fourierCoeff f n ∂haarAddCircle := by
          refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
          dsimp only
          have hshift (x : AddCircle T) :
              fourier (-n) x • (k y • f (x - y)) =
                (fourier (-n) y * k y) • (fourier (-n) (x - y) • f (x - y)) := by
            conv_lhs => rw [(add_sub_cancel y x).symm, fourier_apply_add_eq]
            rw [show y + (x - y) - y = x - y by abel, smul_smul, smul_smul]
            congr 1; ring
          simp_rw [hshift, integral_smul]
          rw [integral_sub_right_eq_self (μ := haarAddCircle) (fun z ↦ fourier (-n) z • f z) y]
          rfl
    _ = fourierCoeff k n • fourierCoeff f n := by simp_rw [← smul_eq_mul, integral_smul_const]; rfl

/-- **Fourier Convolution Theorem** on `AddCircle T` (scalar form). -/
theorem fourierCoeff_circleConv_mul {k g : AddCircle T → ℂ}
    (hk : Integrable k haarAddCircle) (hg : Integrable g haarAddCircle) (n : ℤ) :
    fourierCoeff (circleConv k g) n = fourierCoeff k n * fourierCoeff g n :=
  fourierCoeff_circleConv hk hg n

end TranslationAndConvolution

/-! ### 2. Moduli of Continuity and Half-Period Difference Identity -/

section L1Modulus

variable {T : ℝ} [hT : Fact (0 < T)]
variable {E : Type*} [NormedAddCommGroup E]

/-- **$L^1$ modulus of continuity** of `f : AddCircle T → E` at spatial shift `h : AddCircle T` with
respect to normalized Haar probability measure `haarAddCircle`. -/
def l1Modulus (f : AddCircle T → E) (h : AddCircle T) : ℝ :=
  ∫ x : AddCircle T, ‖f (x + h) - f x‖ ∂haarAddCircle

/-- Function-level definitional formula for `AddCircle.l1Modulus`. -/
theorem l1Modulus_def (f : AddCircle T → E) :
    l1Modulus f = fun h ↦ ∫ x : AddCircle T, ‖f (x + h) - f x‖ ∂haarAddCircle := by rfl

/-- Pointwise evaluation formula for `AddCircle.l1Modulus`. -/
@[grind =] theorem l1Modulus_apply (f : AddCircle T → E) (h : AddCircle T) :
    l1Modulus f h = ∫ x : AddCircle T, ‖f (x + h) - f x‖ ∂haarAddCircle := by rfl

/-- The $L^1$ modulus of continuity vanishes at zero shift. -/
@[simp, grind =] theorem l1Modulus_zero (f : AddCircle T → E) :
    l1Modulus f 0 = 0 := by simp [l1Modulus]

/-- The $L^1$ modulus of continuity of the zero function is zero. -/
@[simp, grind =] theorem l1Modulus_zero_fun (h : AddCircle T) :
    l1Modulus (0 : AddCircle T → E) h = 0 := by simp [l1Modulus]

/-- The $L^1$ modulus of continuity of a constant function is zero. -/
@[simp] theorem l1Modulus_const (c : E) (h : AddCircle T) :
    l1Modulus (fun _ : AddCircle T ↦ c) h = 0 := by simp [l1Modulus]

/-- The $L^1$ modulus of continuity is everywhere nonnegative. -/
theorem l1Modulus_nonneg (f : AddCircle T → E) (h : AddCircle T) : 0 ≤ l1Modulus f h :=
  integral_nonneg fun _ ↦ norm_nonneg _

/-- Evenness of `AddCircle.l1Modulus` in the shift argument. -/
@[simp, grind =]
theorem l1Modulus_neg (f : AddCircle T → E) (h : AddCircle T) :
    l1Modulus f (-h) = l1Modulus f h := by
  rw [l1Modulus_apply, l1Modulus_apply,
    ← integral_add_right_eq_self (μ := haarAddCircle) (fun x ↦ ‖f (x + -h) - f x‖) h]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [show x + h + -h = x by abel, norm_sub_rev]

/-- **Triangle subadditivity** of `AddCircle.l1Modulus` in the shift argument for Haar-integrable
functions. -/
theorem l1Modulus_add_le {f : AddCircle T → E} (hf : Integrable f haarAddCircle)
    (h₁ h₂ : AddCircle T) :
    l1Modulus f (h₁ + h₂) ≤ l1Modulus f h₁ + l1Modulus f h₂ := by
  have hs (u : AddCircle T) : Integrable (fun x ↦ f (x + u)) haarAddCircle := hf.comp_add_right u
  have h1 : Integrable (fun x ↦ ‖f (x + (h₁ + h₂)) - f x‖) haarAddCircle :=
    ((hs (h₁ + h₂)).sub hf).norm
  have h2 : Integrable (fun x ↦ ‖f (x + (h₁ + h₂)) - f (x + h₁)‖) haarAddCircle :=
    ((hs (h₁ + h₂)).sub (hs h₁)).norm
  have h3 : Integrable (fun x ↦ ‖f (x + h₁) - f x‖) haarAddCircle := ((hs h₁).sub hf).norm
  calc
    l1Modulus f (h₁ + h₂)
        ≤ ∫ x, (‖f (x + (h₁ + h₂)) - f (x + h₁)‖ + ‖f (x + h₁) - f x‖) ∂haarAddCircle :=
          integral_mono h1 (h2.add h3) fun x ↦ by
            simpa [sub_add_sub_cancel] using
              norm_add_le (f (x + (h₁ + h₂)) - f (x + h₁)) (f (x + h₁) - f x)
    _ = (∫ x, ‖f (x + h₁ + h₂) - f (x + h₁)‖ ∂haarAddCircle) + l1Modulus f h₁ := by
          rw [integral_add h2 h3]; simp_rw [add_assoc]; rfl
    _ = l1Modulus f h₁ + l1Modulus f h₂ := by
          rw [integral_add_right_eq_self (μ := haarAddCircle) (fun z ↦ ‖f (z + h₂) - f z‖) h₁,
            add_comm]
          rfl

/-- **Strong continuity of $L^1$ translation** on `AddCircle T`: for every Haar-integrable
`f : AddCircle T → E`, `l1Modulus f h → 0` as `h → 0`. -/
theorem tendsto_l1Modulus_nhds_zero {f : AddCircle T → E} (hf : Integrable f haarAddCircle) :
    Tendsto (l1Modulus f) (𝓝 0) (𝓝 0) := by
  have htr := (memLp_one_iff_integrable.mpr hf).tendsto_eLpNorm_comp_add_sub ENNReal.one_ne_top
  have htoReal := ((ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp htr)
  rw [ENNReal.toReal_zero] at htoReal
  refine htoReal.congr fun h ↦ ?_
  dsimp only [Function.comp_apply]
  have hint : Integrable (fun x ↦ f (x + h) - f x) haarAddCircle := (hf.comp_add_right h).sub hf
  rw [l1Modulus_apply, eLpNorm_one_eq_lintegral_eNorm,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ norm_nonneg _)
      hint.aestronglyMeasurable.norm]
  · simp_rw [ofReal_norm]
  · exact hint.aestronglyMeasurable

end L1Modulus

section SupModulusBasic

variable {T : ℝ} {E : Type*} [NormedAddCommGroup E]

/-- **Uniform modulus of continuity** of `f : AddCircle T → E` at scale `δ : ℝ`, guarded via
`max 0 δ` so `(0, 0)` always lies in the constraint set and negative scales evaluate to `0`. -/
def supModulus (f : AddCircle T → E) (δ : ℝ) : ℝ :=
  sSup ((fun p : AddCircle T × AddCircle T ↦ ‖f p.1 - f p.2‖) ''
    {p : AddCircle T × AddCircle T | dist p.1 p.2 ≤ max 0 δ})

/-- Explicit `sSup` formula for `AddCircle.supModulus`. -/
theorem supModulus_def (f : AddCircle T → E) (δ : ℝ) :
    supModulus f δ = sSup ((fun p : AddCircle T × AddCircle T ↦ ‖f p.1 - f p.2‖) ''
      {p : AddCircle T × AddCircle T | dist p.1 p.2 ≤ max 0 δ}) := by rfl

private lemma bddAbove_image_supModulus {f : AddCircle T → E}
    (hf : Bornology.IsBounded (Set.range f)) (r : ℝ) :
    BddAbove ((fun p : AddCircle T × AddCircle T ↦ ‖f p.1 - f p.2‖) ''
      {p : AddCircle T × AddCircle T | dist p.1 p.2 ≤ r}) := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hf
  refine ⟨2 * C, ?_⟩
  rintro _ ⟨⟨x, y⟩, -, rfl⟩
  exact (norm_sub_le _ _).trans
    ((add_le_add (hC _ (mem_range_self x)) (hC _ (mem_range_self y))).trans_eq (two_mul C).symm)

/-- `AddCircle.supModulus f δ` is nonnegative for all `f : AddCircle T → E` and `δ : ℝ`. -/
theorem supModulus_nonneg (f : AddCircle T → E) (δ : ℝ) : 0 ≤ supModulus f δ :=
  Real.sSup_nonneg <| by rintro _ ⟨_, -, rfl⟩; exact norm_nonneg _

/-- For `δ ≤ 0`, `AddCircle.supModulus f δ = 0`. -/
theorem supModulus_of_nonpos (f : AddCircle T → E) {δ : ℝ} (hδ : δ ≤ 0) :
    supModulus f δ = 0 := by
  refine le_antisymm (Real.sSup_le ?_ le_rfl) (supModulus_nonneg f δ)
  rintro _ ⟨⟨x, y⟩, hxy, rfl⟩
  change dist x y ≤ max 0 δ at hxy
  rw [max_eq_left hδ, dist_le_zero] at hxy; simp [hxy]

/-- The uniform modulus of continuity vanishes at scale `0`. -/
@[simp, grind =] theorem supModulus_zero (f : AddCircle T → E) : supModulus f 0 = 0 :=
  supModulus_of_nonpos f le_rfl

/-- The uniform modulus of continuity of the zero function is zero. -/
@[simp, grind =] theorem supModulus_zero_fun (δ : ℝ) : supModulus (0 : AddCircle T → E) δ = 0 :=
  le_antisymm (Real.sSup_le (by rintro _ ⟨⟨_, _⟩, -, rfl⟩; simp) le_rfl) (supModulus_nonneg _ δ)

/-- The uniform modulus of continuity of a constant function is zero. -/
@[simp] theorem supModulus_const (c : E) (δ : ℝ) : supModulus (fun _ : AddCircle T ↦ c) δ = 0 :=
  le_antisymm (Real.sSup_le (by rintro _ ⟨⟨_, _⟩, -, rfl⟩; simp) le_rfl) (supModulus_nonneg _ δ)

/-- Pointwise difference bound `‖f x - f y‖ ≤ supModulus f δ` for bounded `f : AddCircle T → E`
whenever `0 ≤ δ` and `dist x y ≤ δ`. -/
theorem norm_sub_le_supModulus {f : AddCircle T → E} (hf : Bornology.IsBounded (Set.range f))
    {δ : ℝ} (hδ : 0 ≤ δ) {x y : AddCircle T} (hxy : dist x y ≤ δ) :
    ‖f x - f y‖ ≤ supModulus f δ := by
  rw [supModulus_def, max_eq_right hδ]
  exact le_csSup (bddAbove_image_supModulus hf δ) ⟨(x, y), hxy, rfl⟩

/-- Pointwise shift bound `‖f (x + h) - f x‖ ≤ supModulus f ‖h‖` for bounded `f`. -/
theorem norm_add_sub_le_supModulus {f : AddCircle T → E} (hf : Bornology.IsBounded (Set.range f))
    (x h : AddCircle T) : ‖f (x + h) - f x‖ ≤ supModulus f ‖h‖ :=
  norm_sub_le_supModulus hf (norm_nonneg h) (by simp [dist_eq_norm])

/-- Monotonicity of `δ ↦ supModulus f δ` on `ℝ` for bounded `f : AddCircle T → E`. -/
theorem supModulus_mono {f : AddCircle T → E} (hf : Bornology.IsBounded (Set.range f)) :
    Monotone (supModulus f) := fun _ δ₂ h₁₂ ↦
  Real.sSup_le (by
    rintro _ ⟨⟨x, y⟩, hxy, rfl⟩
    exact le_csSup (bddAbove_image_supModulus hf (max 0 δ₂))
      ⟨(x, y), hxy.trans (max_le_max_left 0 h₁₂), rfl⟩) (supModulus_nonneg f δ₂)

/-- Subadditivity of `supModulus` in the function argument for bounded functions. -/
theorem supModulus_add_fun_le {f g : AddCircle T → E} (hf : Bornology.IsBounded (Set.range f))
    (hg : Bornology.IsBounded (Set.range g)) (δ : ℝ) :
    supModulus (f + g) δ ≤ supModulus f δ + supModulus g δ := by
  refine Real.sSup_le ?_ (add_nonneg (supModulus_nonneg f δ) (supModulus_nonneg g δ))
  rintro _ ⟨⟨x, y⟩, hxy, rfl⟩
  dsimp only
  have hf_le := le_csSup (bddAbove_image_supModulus hf (max 0 δ)) ⟨(x, y), hxy, rfl⟩
  have hg_le := le_csSup (bddAbove_image_supModulus hg (max 0 δ)) ⟨(x, y), hxy, rfl⟩
  rw [show (f + g) x - (f + g) y = (f x - f y) + (g x - g y) by simp only [Pi.add_apply]; abel]
  exact (norm_add_le _ _).trans (add_le_add hf_le hg_le)

/-- Uniform-modulus bound `supModulus f δ ≤ C * δ ^ α` for `0 ≤ δ` under a real-exponent Hölder
estimate `‖f x - f y‖ ≤ C * dist x y ^ α` (`α ≥ 0`, `C ≥ 0`). -/
theorem supModulus_le_of_norm_sub_le_mul_dist_rpow {α C : ℝ} (hα : 0 ≤ α) (hC : 0 ≤ C)
    {f : AddCircle T → E} (hH : ∀ x y : AddCircle T, ‖f x - f y‖ ≤ C * dist x y ^ α)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    supModulus f δ ≤ C * δ ^ α := by
  rw [supModulus_def, max_eq_right hδ]
  refine Real.sSup_le ?_ (mul_nonneg hC (Real.rpow_nonneg hδ α))
  rintro _ ⟨⟨x, y⟩, hxy, rfl⟩
  exact (hH x y).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hxy hα) hC)

end SupModulusBasic

section SupModulusCircle

variable {T : ℝ} [hT : Fact (0 < T)]
variable {E : Type*} [NormedAddCommGroup E]

private lemma norm_le_half_period_addCircle (x : AddCircle T) : ‖x‖ ≤ T / 2 := by
  simpa [abs_of_pos hT.out] using norm_le_half_period T hT.out.ne' (x := x)

/-- **Scale subadditivity** of `supModulus` on `AddCircle T` for bounded `f : AddCircle T → E` and
`0 ≤ δ₁`, `0 ≤ δ₂`. -/
theorem supModulus_add_le {f : AddCircle T → E} (hf : Bornology.IsBounded (Set.range f))
    {δ₁ δ₂ : ℝ} (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂) :
    supModulus f (δ₁ + δ₂) ≤ supModulus f δ₁ + supModulus f δ₂ := by
  rcases eq_or_lt_of_le (add_nonneg hδ₁ hδ₂) with hzero | hpos
  · simp [show δ₁ = 0 by linarith, show δ₂ = 0 by linarith]
  refine Real.sSup_le ?_ (add_nonneg (supModulus_nonneg f δ₁) (supModulus_nonneg f δ₂))
  rintro _ ⟨⟨x, y⟩, hxy, rfl⟩
  dsimp only
  change dist x y ≤ max 0 (δ₁ + δ₂) at hxy
  rw [max_eq_right hpos.le, dist_eq_norm] at hxy
  obtain ⟨u, hu_coe, hu_abs⟩ := exists_coe_eq_and_abs_eq_norm (x - y)
  have hu_half : |u| ≤ T / 2 := hu_abs.trans_le (norm_le_half_period_addCircle (x - y))
  set θ : ℝ := δ₁ / (δ₁ + δ₂)
  have hθ0 : 0 ≤ θ := div_nonneg hδ₁ hpos.le
  have hθ_le : θ ≤ 1 := (div_le_one hpos).mpr (by linarith)
  have hθ1 : 0 ≤ 1 - θ := sub_nonneg.mpr hθ_le
  set z : AddCircle T := y + ↑((1 - θ) * u)
  have hxz : x - z = ↑(θ * u) := by
    calc
      x - z = (u : AddCircle T) - ↑((1 - θ) * u) := by simp [z, hu_coe, sub_add_eq_sub_sub]
      _ = ↑(u - (1 - θ) * u) := (coe_sub (p := T) u ((1 - θ) * u)).symm
      _ = ↑(θ * u) := by congr 1; ring
  have hnorm_mul {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
      ‖(↑(α * u) : AddCircle T)‖ = α * |u| := by
    have habs : |α * u| ≤ |T| / 2 := by
      rw [abs_mul, abs_of_nonneg hα0, abs_of_pos hT.out]
      exact (mul_le_of_le_one_left (abs_nonneg u) hα1).trans hu_half
    rw [(norm_coe_eq_abs_iff (p := T) hT.out.ne').mpr habs, abs_mul, abs_of_nonneg hα0]
  have hd₁ : dist x z ≤ δ₁ := by
    rw [dist_eq_norm, hxz, hnorm_mul hθ0 hθ_le]
    exact (mul_le_mul_of_nonneg_left (hu_abs.trans_le hxy) hθ0).trans_eq
      (div_mul_cancel₀ δ₁ hpos.ne')
  have hd₂ : dist z y ≤ δ₂ := by
    rw [dist_eq_norm, add_sub_cancel_left, hnorm_mul hθ1 (by linarith)]
    refine (mul_le_mul_of_nonneg_left (hu_abs.trans_le hxy) hθ1).trans_eq ?_
    simp only [θ]; field_simp [hpos.ne']; ring
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add (norm_sub_le_supModulus hf hδ₁ hd₁) (norm_sub_le_supModulus hf hδ₂ hd₂))

/-- For any bounded Haar-integrable `f : AddCircle T → E`, `l1Modulus f h ≤ supModulus f ‖h‖`. -/
theorem l1Modulus_le_supModulus {f : AddCircle T → E} (hf : Integrable f haarAddCircle)
    (hbdd : Bornology.IsBounded (Set.range f)) (h : AddCircle T) :
    l1Modulus f h ≤ supModulus f ‖h‖ :=
  (integral_mono ((hf.comp_add_right h).sub hf).norm (integrable_const _) fun x ↦
    norm_add_sub_le_supModulus hbdd x h).trans_eq (by simp)

/-- **Uniform continuity on `AddCircle T`**: for every continuous `f : AddCircle T → E`,
`supModulus f δ → 0` as `δ → 0`. -/
theorem tendsto_supModulus_nhds_zero {f : AddCircle T → E} (hf : Continuous f) :
    Tendsto (supModulus f) (𝓝 0) (𝓝 0) := by
  have huc := Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous hf)
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hdist⟩ := huc (ε / 2) (half_pos hε)
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with r hr
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hr
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (supModulus_nonneg f r)]
  rcases le_or_gt r 0 with hr0 | hr0
  · rw [supModulus_of_nonpos f hr0]; exact hε
  · have hr_lt : r < δ := by rwa [abs_of_pos hr0] at hr
    have hle : supModulus f r ≤ ε / 2 := by
      rw [supModulus_def, max_eq_right hr0.le]
      refine Real.sSup_le ?_ (half_pos hε).le
      rintro _ ⟨⟨x, y⟩, hxy, rfl⟩
      dsimp only; rw [← dist_eq_norm]
      exact (hdist (lt_of_le_of_lt hxy hr_lt)).le
    linarith

/-- Right-sided vanishing `Tendsto (supModulus f) (𝓝[≥] 0) (𝓝 0)` for continuous
`f : AddCircle T → E`. -/
theorem tendsto_supModulus_nhdsWithin_zero {f : AddCircle T → E} (hf : Continuous f) :
    Tendsto (supModulus f) (𝓝[≥] 0) (𝓝 0) :=
  (tendsto_supModulus_nhds_zero hf).mono_left nhdsWithin_le_nhds

section HalfPeriodIdentity

variable [NormedSpace ℂ E]

/-- Translating `x : AddCircle T` by `↑(T / (2 * n))` (`n ≠ 0`) negates `fourier n`. -/
theorem fourier_add_half_period {n : ℤ} (hn : n ≠ 0) (x : AddCircle T) :
    fourier n (x + (↑(T / (2 * (n : ℝ))) : AddCircle T)) = -fourier n x := by
  have h := fourier_add_half_inv_index hn hT.out x
  rwa [div_div] at h

/-- Translating `x : AddCircle T` by `↑(T / (2 * n))` (`n ≠ 0`) negates `fourier (-n)`. -/
theorem fourier_neg_add_half_period {n : ℤ} (hn : n ≠ 0) (x : AddCircle T) :
    fourier (-n) (x + (↑(T / (2 * (n : ℝ))) : AddCircle T)) = -fourier (-n) x := by
  rw [fourier_neg, fourier_add_half_period hn x, map_neg, ← fourier_neg]

/-- **Half-period difference identity** for Fourier coefficients on `AddCircle T` (`n ≠ 0`). -/
theorem two_smul_fourierCoeff_eq_integral_sub_half_period {f : AddCircle T → E}
    (hf : Integrable f haarAddCircle) {n : ℤ} (hn : n ≠ 0) :
    (2 : ℂ) • fourierCoeff f n =
      ∫ x : AddCircle T,
        fourier (-n) x • (f x - f (x + (↑(T / (2 * (n : ℝ))) : AddCircle T))) ∂haarAddCircle := by
  set h : AddCircle T := ↑(T / (2 * (n : ℝ)))
  have hchar : fourier n h = -1 := by
    have h0 := fourier_add_half_period (T := T) hn 0
    rwa [zero_add, fourier_eval_zero] at h0
  have hshift : fourierCoeff (fun x ↦ f (x + h)) n = -fourierCoeff f n := by
    rw [fourierCoeff_comp_add_right, hchar, neg_one_smul]
  calc
    (2 : ℂ) • fourierCoeff f n
        = fourierCoeff f n - fourierCoeff (fun x ↦ f (x + h)) n := by
          rw [hshift, sub_neg_eq_add, two_smul]
    _ = ∫ x, (fourier (-n) x • f x - fourier (-n) x • f (x + h)) ∂haarAddCircle :=
          (integral_sub (hf.fourier_smul (-n)) ((hf.comp_add_right h).fourier_smul (-n))).symm
    _ = ∫ x, fourier (-n) x • (f x - f (x + h)) ∂haarAddCircle := by simp_rw [smul_sub]

/-- **$L^1$-modulus Fourier decay bound** on `AddCircle T` for `n ≠ 0`. -/
theorem norm_fourierCoeff_le_half_l1Modulus {f : AddCircle T → E}
    (hf : Integrable f haarAddCircle) {n : ℤ} (hn : n ≠ 0) :
    ‖fourierCoeff f n‖ ≤ (1 / 2 : ℝ) * l1Modulus f ↑(T / (2 * (n : ℝ))) := by
  set h : AddCircle T := ↑(T / (2 * (n : ℝ)))
  have hid := congrArg norm (two_smul_fourierCoeff_eq_integral_sub_half_period hf hn)
  have hlhs : ‖(2 : ℂ) • fourierCoeff f n‖ = 2 * ‖fourierCoeff f n‖ := by
    rw [norm_smul, Complex.norm_ofNat]
  have hrhs : ‖∫ x : AddCircle T, fourier (-n) x • (f x - f (x + h)) ∂haarAddCircle‖ ≤
      l1Modulus f h := by
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    rw [l1Modulus_apply]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only; rw [norm_smul, fourier_apply, Circle.norm_coe, one_mul, norm_sub_rev]
  linarith [hid.trans_le hrhs]

/-- Exact quotient norm of the half-frequency shift `↑(T / (2 * n))` on `AddCircle T` (`n ≠ 0`). -/
theorem norm_coe_div_two_mul_intCast {n : ℤ} (hn : n ≠ 0) :
    ‖(↑(T / (2 * (n : ℝ))) : AddCircle T)‖ = T / (2 * |(n : ℝ)|) := by
  have hn_one : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
  have habs : |T / (2 * (n : ℝ))| = T / (2 * |(n : ℝ)|) := by
    rw [abs_div, abs_mul, abs_of_pos hT.out, abs_of_pos (by positivity : (0 : ℝ) < 2)]
  have hle : |T / (2 * (n : ℝ))| ≤ |T| / 2 := by
    rw [habs, abs_of_pos hT.out]
    exact div_le_div_of_nonneg_left hT.out.le (by positivity) (by linarith)
  rw [(norm_coe_eq_abs_iff (p := T) hT.out.ne').mpr hle, habs]

/-- **Uniform-modulus Fourier decay bound** for bounded Haar-integrable `f` and `n ≠ 0`. -/
theorem norm_fourierCoeff_le_half_supModulus {f : AddCircle T → E}
    (hf : Integrable f haarAddCircle) (hbdd : Bornology.IsBounded (Set.range f))
    {n : ℤ} (hn : n ≠ 0) :
    ‖fourierCoeff f n‖ ≤ (1 / 2 : ℝ) * supModulus f (T / (2 * |(n : ℝ)|)) := by
  refine (norm_fourierCoeff_le_half_l1Modulus hf hn).trans ?_
  rw [← norm_coe_div_two_mul_intCast (T := T) hn]
  exact mul_le_mul_of_nonneg_left (l1Modulus_le_supModulus hf hbdd _) (by positivity)

end HalfPeriodIdentity

/-! ### 3. Quantitative Hölder Decay on `AddCircle T` -/

private lemma norm_le_of_norm_sub_le_mul_dist_rpow {α C : ℝ} (hα : 0 ≤ α) (hC : 0 ≤ C)
    {f : AddCircle T → E} (hH : ∀ x y : AddCircle T, ‖f x - f y‖ ≤ C * dist x y ^ α)
    (x : AddCircle T) : ‖f x‖ ≤ ‖f 0‖ + C * (T / 2) ^ α := by
  have hd : dist x 0 ^ α ≤ (T / 2) ^ α := by
    rw [dist_zero_right]
    exact Real.rpow_le_rpow (norm_nonneg x) (norm_le_half_period_addCircle x) hα
  calc
    ‖f x‖ ≤ ‖f 0‖ + ‖f x - f 0‖ := norm_le_norm_add_norm_sub' (f x) (f 0)
    _ ≤ ‖f 0‖ + C * dist x 0 ^ α := by gcongr; exact hH x 0
    _ ≤ ‖f 0‖ + C * (T / 2) ^ α := by gcongr

/-- Any Haar-a.e. strongly measurable map `f : AddCircle T → E` satisfying a real-exponent Hölder
bound `‖f x - f y‖ ≤ C * dist x y ^ α` (`α ≥ 0`, `C ≥ 0`) is Haar-integrable on `AddCircle T`. -/
theorem integrable_of_norm_sub_le_mul_dist_rpow {α C : ℝ} (hα : 0 ≤ α) (hC : 0 ≤ C)
    {f : AddCircle T → E} (hmeas : AEStronglyMeasurable f haarAddCircle)
    (hH : ∀ x y : AddCircle T, ‖f x - f y‖ ≤ C * dist x y ^ α) :
    Integrable f haarAddCircle :=
  (integrable_const _).mono' hmeas
    (Eventually.of_forall (norm_le_of_norm_sub_le_mul_dist_rpow hα hC hH))

/-- **Quantitative Hölder Fourier-coefficient decay** (real-exponent form): if `α ≥ 0`, `C ≥ 0`, and
`f : AddCircle T → E` is Haar-a.e. strongly measurable with `‖f x - f y‖ ≤ C * dist x y ^ α` for
all `x, y`, then `‖fourierCoeff f n‖ ≤ (C / 2) * (T / (2 * |n|)) ^ α` for every `n ≠ 0`. -/
theorem norm_fourierCoeff_le_of_norm_sub_le_mul_dist_rpow [NormedSpace ℂ E] {α C : ℝ}
    (hα : 0 ≤ α) (hC : 0 ≤ C) {f : AddCircle T → E}
    (hmeas : AEStronglyMeasurable f haarAddCircle)
    (hH : ∀ x y : AddCircle T, ‖f x - f y‖ ≤ C * dist x y ^ α) {n : ℤ} (hn : n ≠ 0) :
    ‖fourierCoeff f n‖ ≤ (C / 2) * (T / (2 * |(n : ℝ)|)) ^ α := by
  have hf := integrable_of_norm_sub_le_mul_dist_rpow hα hC hmeas hH
  have hbdd : Bornology.IsBounded (Set.range f) := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨‖f 0‖ + C * (T / 2) ^ α, ?_⟩
    rintro _ ⟨x, rfl⟩; exact norm_le_of_norm_sub_le_mul_dist_rpow hα hC hH x
  have hscale : 0 ≤ T / (2 * |(n : ℝ)|) := by
    have : 0 < |(n : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hn)
    have := hT.out; positivity
  refine (norm_fourierCoeff_le_half_supModulus hf hbdd hn).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (supModulus_le_of_norm_sub_le_mul_dist_rpow hα hC hH hscale) (by positivity)).trans_eq ?_
  ring

/-- **Quantitative Hölder Fourier-coefficient decay** (`HolderWith` form): if `0 < α` and
`HolderWith C α f`, then `‖fourierCoeff f n‖ ≤ (C / 2) * (T / (2 * |n|)) ^ (α : ℝ)` for `n ≠ 0`. -/
theorem norm_fourierCoeff_le_of_holderWith [NormedSpace ℂ E] {C α : ℝ≥0} (hα : 0 < α)
    {f : AddCircle T → E} (hf : HolderWith C α f) {n : ℤ} (hn : n ≠ 0) :
    ‖fourierCoeff f n‖ ≤ ((C : ℝ) / 2) * (T / (2 * |(n : ℝ)|)) ^ (α : ℝ) :=
  norm_fourierCoeff_le_of_norm_sub_le_mul_dist_rpow α.coe_nonneg C.coe_nonneg
    (hf.continuous hα).aestronglyMeasurable
    (fun x y ↦ by simpa only [dist_eq_norm] using hf.dist_le x y) hn

end SupModulusCircle

end AddCircle

/-! ### 4. Tauber–Jordan Bounded-Variation Decay and Odd-Harmonic Step Sharpness -/

namespace MeasureTheory

private lemma sum_sub_smul_eq {E : Type*} [AddCommGroup E] [Module ℂ E]
    (e : ℕ → ℂ) (v : ℕ → E) (N : ℕ) :
    ∑ j ∈ Finset.range N, (e (j + 1) - e j) • v j =
      e N • v N - e 0 • v 0 - ∑ j ∈ Finset.range N, e (j + 1) • (v (j + 1) - v j) := by
  induction N with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, sub_smul, smul_sub]; abel

/-- **Tauber–Jordan Bounded-Variation Fourier Decay**: for any Banach space `E` over `ℂ`,
compact interval `[a, b]` (`a < b`), function `f : ℝ → E` of bounded Jordan variation on `[a, b]`,
and nonzero frequency `n ≠ 0`,
`‖fourierCoeffOn hab f n‖ ≤ (‖f b - f a‖ + (eVariationOn f (Set.Icc a b)).toReal) / (2 * π * |n|)`.
Strong measurability and interval integrability on `[a, b]` hold automatically from
`BoundedVariationOn f (Set.Icc a b)`. -/
theorem norm_fourierCoeffOn_le_of_boundedVariationOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {a b : ℝ} (hab : a < b) {f : ℝ → E} (hbv : BoundedVariationOn f (Set.Icc a b))
    {n : ℤ} (hn : n ≠ 0) :
    ‖AddCircle.fourierCoeffOn hab f n‖ ≤
      (‖f b - f a‖ + (eVariationOn f (Set.Icc a b)).toReal) / (2 * Real.pi * |(n : ℝ)|) := by
  set T : ℝ := b - a
  have hT_pos : 0 < T := sub_pos.mpr hab
  let hT_fact : Fact (0 < T) := ⟨hT_pos⟩
  set V : ℝ := (eVariationOn f (Set.Icc a b)).toReal
  set B : ℝ := (‖f b - f a‖ + V) / (2 * Real.pi * |(n : ℝ)|)
  have hstep (m : ℕ) : ‖AddCircle.fourierCoeffOn hab f n‖ ≤ B + V / ((m : ℝ) + 1) := by
    set N : ℕ := m + 1
    have hN_pos : (0 : ℝ) < N := by exact_mod_cast Nat.succ_pos m
    set Δ : ℝ := T / N
    have hΔ_nonneg : 0 ≤ Δ := div_nonneg hT_pos.le hN_pos.le
    set u : ℕ → ℝ := fun j ↦ a + (j : ℝ) * Δ
    have hu0 : u 0 = a := by simp [u]
    have huN : u N = b := by simp only [u, Δ, T]; rw [mul_div_cancel₀ _ hN_pos.ne']; ring
    have hu_mono : Monotone u := fun i j hij ↦ by dsimp only [u]; gcongr
    have hu_sub (j : ℕ) (hj : j < N) : Set.Icc (u j) (u (j + 1)) ⊆ Set.Icc a b := fun t ht ↦
      ⟨hu0 ▸ (hu_mono (Nat.zero_le j)).trans ht.1,
       huN ▸ ht.2.trans (hu_mono (Nat.succ_le_of_lt hj))⟩
    set e : ℝ → ℂ := fun t ↦ AddCircle.fourier (-n) (t : AddCircle T)
    have he_norm (t : ℝ) : ‖e t‖ = 1 := by
      dsimp only [e]; rw [AddCircle.fourier_apply, Circle.norm_coe]
    have he_cont : Continuous e :=
      (AddCircle.fourier (-n)).continuous.comp (AddCircle.continuous_mk' T)
    have hint_ef (j : ℕ) (hj : j < N) :
        IntervalIntegrable (fun t ↦ e t • f t) volume (u j) (u (j + 1)) := by
      have hsub_u : Set.uIcc (u j) (u (j + 1)) ⊆ Set.Icc a b := by
        rw [Set.uIcc_of_le (hu_mono (Nat.le_succ j))]; exact hu_sub j hj
      exact (hbv.intervalIntegrable hsub_u).fourier_smul T (-n)
    set c : ℂ := (T : ℂ) / (-2 * Real.pi * Complex.I * n)
    have hsplit_j (j : ℕ) (hj : j < N) :
        ∫ t in u j..u (j + 1), e t • f t =
          c • ((e (u (j + 1)) - e (u j)) • f (u j)) +
            ∫ t in u j..u (j + 1), e t • (f t - f (u j)) := by
      have hconst : IntervalIntegrable (fun t ↦ e t • f (u j)) volume (u j) (u (j + 1)) :=
        (he_cont.smul continuous_const).intervalIntegrable _ _
      have hrem : IntervalIntegrable (fun t ↦ e t • (f t - f (u j))) volume (u j) (u (j + 1)) := by
        simpa only [smul_sub] using (hint_ef j hj).sub hconst
      rw [show (fun t ↦ e t • f t) = fun t ↦ e t • f (u j) + e t • (f t - f (u j)) by
          ext t; rw [← smul_add, add_sub_cancel],
        intervalIntegral.integral_add hconst hrem, intervalIntegral.integral_smul_const,
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun x _ ↦ AddCircle.hasDerivAt_div_mul_fourier_neg hT_fact hn x)
            (he_cont.intervalIntegrable _ _),
        ← mul_sub, mul_smul]
    have hsum_split : ∫ t in a..b, e t • f t =
        c • (e a • (f b - f a) -
            ∑ j ∈ Finset.range N, e (u (j + 1)) • (f (u (j + 1)) - f (u j))) +
          ∑ j ∈ Finset.range N, ∫ t in u j..u (j + 1), e t • (f t - f (u j)) := by
      have hadj : ∫ t in a..b, e t • f t =
          ∑ j ∈ Finset.range N, ∫ t in u j..u (j + 1), e t • f t := by
        rw [← hu0, ← huN]
        exact (intervalIntegral.sum_integral_adjacent_intervals fun j hj ↦ hint_ef j hj).symm
      rw [hadj, Finset.sum_congr rfl fun j hj ↦ hsplit_j j (Finset.mem_range.mp hj),
        Finset.sum_add_distrib, ← Finset.smul_sum,
        sum_sub_smul_eq (fun j ↦ e (u j)) (fun j ↦ f (u j)) N, hu0, huN]
      have heb : e b = e a := by
        have hper : (b : AddCircle T) = (a : AddCircle T) := by
          rw [show b = a + T by simp [T]]; exact AddCircle.coe_add_period T a
        simp only [e, hper]
      rw [heb, ← smul_sub]
    have hvar_sum :
        ∑ j ∈ Finset.range N, (eVariationOn f (Set.Icc (u j) (u (j + 1)))).toReal = V := by
      rw [← ENNReal.toReal_sum fun j hj ↦ hbv.mono (hu_sub j (Finset.mem_range.mp hj)),
        eVariationOn.sum' f hu_mono, hu0, huN]
    have hnorm_first :
        ‖e a • (f b - f a) -
            ∑ j ∈ Finset.range N, e (u (j + 1)) • (f (u (j + 1)) - f (u j))‖ ≤
          ‖f b - f a‖ + V := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, he_norm, one_mul, ← hvar_sum]
      refine add_le_add le_rfl ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_))
      have hle_j : u j ≤ u (j + 1) := hu_mono (Nat.le_succ j)
      rw [norm_smul, he_norm, one_mul, ← dist_eq_norm]
      exact (hbv.mono (hu_sub j (Finset.mem_range.mp hj))).dist_le
        (right_mem_Icc.mpr hle_j) (left_mem_Icc.mpr hle_j)
    have hnorm_rem :
        ‖∑ j ∈ Finset.range N, ∫ t in u j..u (j + 1), e t • (f t - f (u j))‖ ≤ Δ * V := by
      calc
        ‖∑ j ∈ Finset.range N, ∫ t in u j..u (j + 1), e t • (f t - f (u j))‖
            ≤ ∑ j ∈ Finset.range N, ‖∫ t in u j..u (j + 1), e t • (f t - f (u j))‖ :=
              norm_sum_le _ _
        _ ≤ ∑ j ∈ Finset.range N,
              (eVariationOn f (Set.Icc (u j) (u (j + 1)))).toReal * |u (j + 1) - u j| := by
              refine Finset.sum_le_sum fun j hj ↦ ?_
              have hle_j : u j ≤ u (j + 1) := hu_mono (Nat.le_succ j)
              refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_
              rw [Set.uIoc_of_le hle_j] at ht
              rw [norm_smul, he_norm, one_mul, ← dist_eq_norm]
              exact (hbv.mono (hu_sub j (Finset.mem_range.mp hj))).dist_le
                (Set.Ioc_subset_Icc_self ht) (left_mem_Icc.mpr hle_j)
        _ = Δ * V := by
              have hlen (j : ℕ) : |u (j + 1) - u j| = Δ := by
                rw [show u (j + 1) - u j = Δ by simp only [u, Nat.cast_add, Nat.cast_one]; ring,
                  abs_of_nonneg hΔ_nonneg]
              simp_rw [hlen, ← Finset.sum_mul, hvar_sum, mul_comm]
    have hnorm_c : ‖c‖ = T / (2 * Real.pi * |(n : ℝ)|) := by
      simp only [c, norm_div, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hT_pos, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one,
        Complex.norm_intCast]
    have hint_norm : ‖∫ t in a..b, e t • f t‖ ≤ T * B + T * V / N := by
      rw [hsum_split]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, hnorm_c]
      refine (add_le_add (mul_le_mul_of_nonneg_left hnorm_first (by rw [← hnorm_c]; positivity))
        hnorm_rem).trans_eq ?_
      simp only [B, Δ]; ring
    rw [AddCircle.fourierCoeffOn_eq_integral, norm_smul, norm_div, norm_one,
      Real.norm_of_nonneg hT_pos.le]
    refine (mul_le_mul_of_nonneg_left hint_norm (by positivity)).trans_eq ?_
    have hN_eq : (N : ℝ) = (m : ℝ) + 1 := by exact_mod_cast rfl
    rw [hN_eq]; field_simp [hT_pos.ne', hN_eq ▸ hN_pos.ne']
  have htend : Tendsto (fun m : ℕ ↦ B + V / ((m : ℝ) + 1)) atTop (𝓝 B) := by
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))
  exact ge_of_tendsto htend (Eventually.of_forall hstep)

/-- Periodic-endpoint specialization of `norm_fourierCoeffOn_le_of_boundedVariationOn`. -/
theorem norm_fourierCoeffOn_le_of_boundedVariationOn_of_eq_endpoints
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {a b : ℝ} (hab : a < b) {f : ℝ → E} (hbv : BoundedVariationOn f (Set.Icc a b))
    (hfab : f b = f a) {n : ℤ} (hn : n ≠ 0) :
    ‖AddCircle.fourierCoeffOn hab f n‖ ≤
      (eVariationOn f (Set.Icc a b)).toReal / (2 * Real.pi * |(n : ℝ)|) := by
  simpa [hfab] using norm_fourierCoeffOn_le_of_boundedVariationOn hab hbv hn

end MeasureTheory

namespace AddCircle

section BVAndSharpness

/-- **Tauber–Jordan Bounded-Variation Fourier Decay on `AddCircle T`** for `n ≠ 0`. -/
theorem norm_fourierCoeff_le_of_boundedVariationOn {T : ℝ} [hT : Fact (0 < T)]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (a : ℝ) {f : AddCircle T → E}
    (hbv : BoundedVariationOn (fun t : ℝ ↦ f t) (Set.Icc a (a + T)))
    {n : ℤ} (hn : n ≠ 0) :
    ‖fourierCoeff f n‖ ≤
      (eVariationOn (fun t : ℝ ↦ f t) (Set.Icc a (a + T))).toReal /
        (2 * Real.pi * |(n : ℝ)|) := by
  have hab : a < a + T := lt_add_of_pos_right a hT.out
  have hcoeff : fourierCoeff f n = fourierCoeffOn hab (fun t : ℝ ↦ f t) n := by
    rw [fourierCoeff_eq_intervalIntegral f n a, fourierCoeffOn_eq_integral, add_sub_cancel_left]
  rw [hcoeff]
  exact MeasureTheory.norm_fourierCoeffOn_le_of_boundedVariationOn_of_eq_endpoints hab hbv
    (by simp) hn

/-- The half-period step function `𝟏_{(-∞, 1/2]} : ℝ → ℂ` on `[0, 1]` witnessing exact saturation
of the Tauber–Jordan bounded-variation inequality at every odd frequency `n = 2 * k + 1`. -/
def halfPeriodStep : ℝ → ℂ := Set.indicator (Set.Iic (1 / 2 : ℝ)) 1

/-- Function-level definitional formula for `AddCircle.halfPeriodStep`. -/
theorem halfPeriodStep_def :
    halfPeriodStep = Set.indicator (Set.Iic (1 / 2 : ℝ)) (1 : ℝ → ℂ) := by rfl

/-- Evaluation of `AddCircle.halfPeriodStep` on `(-∞, 1 / 2]` equals `1`. -/
@[grind =] theorem halfPeriodStep_of_le {t : ℝ} (ht : t ≤ 1 / 2) : halfPeriodStep t = 1 :=
  Set.indicator_of_mem ht 1

/-- Evaluation of `AddCircle.halfPeriodStep` on `(1 / 2, ∞)` equals `0`. -/
@[grind =] theorem halfPeriodStep_of_gt {t : ℝ} (ht : 1 / 2 < t) : halfPeriodStep t = 0 :=
  Set.indicator_of_notMem (not_le.mpr ht) 1

/-- The Jordan total variation of `AddCircle.halfPeriodStep` on `[0, 1]` equals `1`. -/
@[simp, grind =]
theorem eVariationOn_halfPeriodStep : eVariationOn halfPeriodStep (Set.Icc 0 1) = 1 := by
  refine le_antisymm (iSup_le ?_) ?_
  · rintro ⟨m, u, hu_mono, -⟩
    set g : ℝ → ℝ := fun t ↦ if t ≤ 1 / 2 then 1 else 0
    have hg_anti : Antitone g := fun x y hxy ↦ by
      dsimp only [g]; split_ifs with hx hy hy
      · exact le_rfl
      · exact False.elim (hy (hxy.trans hx))
      · exact zero_le_one
      · exact le_rfl
    have hcast (t : ℝ) : halfPeriodStep t = (g t : ℂ) := by
      dsimp only [g]; split_ifs with ht
      · simp [halfPeriodStep_of_le ht]
      · simp [halfPeriodStep_of_gt (lt_of_not_ge ht)]
    have hterm (i : ℕ) :
        edist (halfPeriodStep (u (i + 1))) (halfPeriodStep (u i)) =
          ENNReal.ofReal (g (u i) - g (u (i + 1))) := by
      rw [hcast, hcast, edist_dist, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr (hg_anti (hu_mono (Nat.le_succ i))))]
    simp_rw [hterm]
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦
      sub_nonneg.mpr (hg_anti (hu_mono (Nat.le_succ i))),
      show ∑ i ∈ Finset.range m, (g (u i) - g (u (i + 1))) = g (u 0) - g (u m) by
        simpa only [sub_eq_neg_add] using Finset.sum_range_sub' (fun i ↦ g (u i)) m]
    have hg0 : g (u 0) ≤ 1 := by dsimp only [g]; split_ifs <;> norm_num
    have hgm : 0 ≤ g (u m) := by dsimp only [g]; split_ifs <;> norm_num
    exact (ENNReal.ofReal_le_ofReal (by linarith)).trans_eq ENNReal.ofReal_one
  · have hle := eVariationOn.edist_le halfPeriodStep
      (show (0 : ℝ) ∈ Set.Icc 0 1 by norm_num) (show (1 : ℝ) ∈ Set.Icc 0 1 by norm_num)
    have hed : edist (halfPeriodStep 0) (halfPeriodStep 1) = 1 := by
      rw [halfPeriodStep_of_le (by norm_num), halfPeriodStep_of_gt (by norm_num)]; simp
    exact hed ▸ hle

/-- `AddCircle.halfPeriodStep` has bounded variation on `[0, 1]`. -/
theorem boundedVariationOn_halfPeriodStep :
    BoundedVariationOn halfPeriodStep (Set.Icc 0 1) := by
  simp [BoundedVariationOn, eVariationOn_halfPeriodStep]

/-- `AddCircle.halfPeriodStep` is strongly measurable on `ℝ` (`Set.Iic (1 / 2)` is measurable). -/
theorem stronglyMeasurable_halfPeriodStep : StronglyMeasurable halfPeriodStep :=
  stronglyMeasurable_const.indicator measurableSet_Iic

/-- Exact odd-harmonic Fourier coefficients of `AddCircle.halfPeriodStep` on `[0, 1]`:
`fourierCoeffOn zero_lt_one halfPeriodStep (2 * k + 1) = 1 / (π * I * (2 * k + 1))`. -/
theorem fourierCoeffOn_halfPeriodStep_odd (k : ℤ) :
    fourierCoeffOn zero_lt_one halfPeriodStep (2 * k + 1) =
      1 / (Real.pi * Complex.I * (2 * (k : ℂ) + 1)) := by
  set n : ℤ := 2 * k + 1
  have hn : n ≠ 0 := by omega
  have h1_fact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have he_int (x y : ℝ) :
      IntervalIntegrable (fun t : ℝ ↦ fourier (-n) (t : UnitAddCircle)) volume x y :=
    ((fourier (-n)).continuous.comp (AddCircle.continuous_mk' 1)).intervalIntegrable x y
  have hint₁ : IntervalIntegrable
      (fun t : ℝ ↦ fourier (-n) (t : UnitAddCircle) • halfPeriodStep t) volume 0 (1 / 2) :=
    (he_int 0 (1 / 2)).congr fun t ht ↦ by
      rw [Set.uIoc_of_le (by norm_num)] at ht; simp [halfPeriodStep_of_le ht.2]
  have hint₂ : IntervalIntegrable
      (fun t : ℝ ↦ fourier (-n) (t : UnitAddCircle) • halfPeriodStep t) volume (1 / 2) 1 :=
    (intervalIntegrable_const (c := (0 : ℂ))).congr fun t ht ↦ by
      rw [Set.uIoc_of_le (by norm_num)] at ht; simp [halfPeriodStep_of_gt ht.1]
  have hsplit : fourierCoeffOn zero_lt_one halfPeriodStep n =
      ∫ t in (0 : ℝ)..(1 / 2), fourier (-n) (t : UnitAddCircle) := by
    rw [fourierCoeffOn_eq_integral, sub_zero, div_one, one_smul,
      ← intervalIntegral.integral_add_adjacent_intervals hint₁ hint₂]
    have hleft : (∫ t in (0 : ℝ)..(1 / 2), fourier (-n) (t : UnitAddCircle) • halfPeriodStep t) =
        ∫ t in (0 : ℝ)..(1 / 2), fourier (-n) (t : UnitAddCircle) :=
      intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht ↦ by
        rw [Set.uIoc_of_le (by norm_num)] at ht; simp [halfPeriodStep_of_le ht.2])
    have hright :
        (∫ t in (1 / 2 : ℝ)..1, fourier (-n) (t : UnitAddCircle) • halfPeriodStep t) = 0 := by
      trans ∫ _t in (1 / 2 : ℝ)..1, (0 : ℂ)
      · exact intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht ↦ by
          rw [Set.uIoc_of_le (by norm_num)] at ht; simp [halfPeriodStep_of_gt ht.1])
      · simp
    rw [hleft, hright, add_zero]
  rw [hsplit, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ ↦ hasDerivAt_div_mul_fourier_neg h1_fact hn x) (he_int 0 (1 / 2))]
  have hhalf : fourier (-n) ((1 / 2 : ℝ) : UnitAddCircle) = -1 := by
    rw [fourier_coe_apply, show
      2 * (Real.pi : ℂ) * Complex.I * ((-n : ℤ) : ℂ) * ((1 / 2 : ℝ) : ℂ) / ((1 : ℝ) : ℂ) =
        ((-(k + 1) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) + Real.pi * Complex.I by
      simp only [n]; push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, Complex.exp_pi_mul_I, one_mul]
  rw [hhalf, show fourier (-n) ((0 : ℝ) : UnitAddCircle) = 1 by simp]
  have hden : (Real.pi : ℂ) * Complex.I * (2 * (k : ℂ) + 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) Complex.I_ne_zero)
      (by exact_mod_cast hn)
  simp only [Complex.ofReal_one, show (n : ℂ) = 2 * (k : ℂ) + 1 by simp [n]]
  field_simp [hden]; ring

/-- **Odd-harmonic step sharpness** of the Tauber–Jordan bounded-variation bound on `[0, 1]`. -/
theorem norm_fourierCoeffOn_halfPeriodStep_odd (k : ℤ) :
    ‖fourierCoeffOn zero_lt_one halfPeriodStep (2 * k + 1)‖ =
      1 / (Real.pi * |2 * (k : ℝ) + 1|) ∧
    ‖fourierCoeffOn zero_lt_one halfPeriodStep (2 * k + 1)‖ =
      (‖halfPeriodStep 1 - halfPeriodStep 0‖ +
        (eVariationOn halfPeriodStep (Set.Icc 0 1)).toReal) /
        (2 * Real.pi * |2 * (k : ℝ) + 1|) := by
  have hval : ‖fourierCoeffOn zero_lt_one halfPeriodStep (2 * k + 1)‖ =
      1 / (Real.pi * |2 * (k : ℝ) + 1|) := by
    rw [fourierCoeffOn_halfPeriodStep_odd k,
      show (2 * (k : ℂ) + 1) = ((2 * (k : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
      norm_div, norm_one, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  refine ⟨hval, ?_⟩
  rw [hval, halfPeriodStep_of_gt (by norm_num), halfPeriodStep_of_le (by norm_num),
    eVariationOn_halfPeriodStep]
  simp only [zero_sub, norm_neg, norm_one, ENNReal.toReal_one]
  ring

end BVAndSharpness

end AddCircle
