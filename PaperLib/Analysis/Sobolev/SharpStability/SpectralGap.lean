module

public import PaperLib.Analysis.Sobolev.SharpStability.RadialSectors
public import PaperLib.Analysis.Sobolev.SharpStability.SphericalHarmonicGrad
public import PaperLib.Analysis.Sobolev.SharpStability.VectorTaylor

import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Expand
import TauCeti.RingTheory.MvPolynomial.Homogeneous.LinearForm
import TauCeti.RingTheory.MvPolynomial.Homogeneous.PDeriv
import TauCeti.RingTheory.MvPolynomial.Homogeneous.ProjectiveNullstellensatz
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Saturation

/-!
# Full `n`-Dimensional Strict Spectral Gap Around the Talenti Profile

This module proves the full `n`-dimensional strict spectral gap `Λ > sobolevConjugate n p - 1`
for the linearized critical `p`-Laplacian around `TauCeti.talentiProfile` on
`EuclideanSpace ℝ (Fin n)` (`1 < p < n`), combining the radial sector gaps
(`PaperLib.Analysis.Sobolev.SharpStability.RadialSectors`), spherical harmonic decomposition
(`PaperLib.Analysis.MvPolynomial.SphericalHarmonic`), and sphere Green's identity
(`PaperLib.Analysis.Sobolev.SharpStability.SphericalHarmonicGrad`).

## Main declarations

* Linearized Talenti forms, `(n + 2)`-dimensional tangent modes, and spectral gap constant
  (`TauCeti`):
  `TauCeti.gradient_talentiProfile`, `TauCeti.gradient_talentiProfile_of_ne`,
  `TauCeti.norm_gradient_talentiProfile`, `TauCeti.pLaplaceSecondVar_gradient_talentiProfile_of_ne`,
  `TauCeti.talentiLinStiffness`, `TauCeti.talentiLinStiffness_def`,
  `TauCeti.talentiLinStiffness_nonneg`,
  `TauCeti.integral_pLaplaceSecondVar_gradient_talentiProfile`,
  `TauCeti.talentiLinMass`, `TauCeti.talentiLinMass_def`, `TauCeti.talentiLinMass_nonneg`,
  `TauCeti.talentiAmpMode`, `TauCeti.talentiDilMode`, `TauCeti.talentiTransMode`,
  `TauCeti.talentiSpectralGap`, `TauCeti.sobolevConjugate_sub_one_lt_talentiSpectralGap`,
  `TauCeti.talentiSpectralGap_pos`.
* Full `n`-dimensional strict spectral gap theorems (`TauCeti`):
  `TauCeti.talenti_spectral_gap_of_compactSupport_contDiff`,
  `TauCeti.talenti_spectral_gap_of_compactSupport_contDiff_of_two_le`,
  `TauCeti.talenti_secondVar_spectral_gap_of_compactSupport_contDiff`,
  `TauCeti.talenti_secondVar_spectral_gap_of_compactSupport_contDiff_of_two_le`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Real Set Topology
open scoped ENNReal RealInnerProductSpace

private lemma norm_smul_sphere {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℝ} (hr : 0 ≤ r) (u : sphere (0 : E) 1) : ‖r • u.val‖ = r := by
  rw [norm_smul, Real.norm_of_nonneg hr, norm_eq_of_mem_sphere u, mul_one]

private lemma integrable_toSphere {σ : Type*} [Fintype σ] {F : Type*} [NormedAddCommGroup F]
    {f : sphere (0 : EuclideanSpace ℝ σ) 1 → F} (hf : Continuous f) :
    Integrable f (volume : Measure (EuclideanSpace ℝ σ)).toSphere :=
  hf.integrable_of_hasCompactSupport (.of_compactSpace _)

private lemma continuous_gradient_of_contDiff {σ : Type*} [Fintype σ]
    {v : EuclideanSpace ℝ σ → ℝ} (hv : ContDiff ℝ 1 v) : Continuous (gradient v) :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ σ)).symm.continuous.comp
    (hv.continuous_fderiv one_ne_zero)

private lemma rpow_neg_two_mul_sq {r : ℝ} (hr : 0 < r) : r ^ (-2 : ℝ) * r ^ 2 = 1 := by
  rw [← Real.rpow_natCast r 2, ← Real.rpow_add hr]; norm_num

private lemma finrank_rpow_eq {n : ℕ} (hn : 1 ≤ n) (r : ℝ) :
    r ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - 1) = r ^ ((n : ℝ) - 1) := by
  rw [finrank_euclideanSpace_fin, ← Real.rpow_natCast, Nat.cast_sub hn, Nat.cast_one]

/-! ### 1. Linearized Talenti forms, tangent modes, and spectral gap constant -/

namespace TauCeti

section LinearizedForms

/-- Exact gradient of `talentiProfile p` on `EuclideanSpace ℝ (Fin n)` (`1 < p`). -/
theorem gradient_talentiProfile {n : ℕ} {p : ℝ} (hp : 1 < p) (y : EuclideanSpace ℝ (Fin n)) :
    gradient (talentiProfile p) y =
      (-(talentiNormConst n p * (((n : ℝ) - p) / (p - 1)) * ‖y‖ ^ ((2 - p) / (p - 1)) *
        (1 + ‖y‖ ^ (p / (p - 1))) ^ (-(n : ℝ) / p))) • y := by
  apply ext_inner_right ℝ; intro w
  rw [inner_gradient_left, fderiv_talentiProfile hp y]; simp [real_inner_smul_left]

/-- On `y ≠ 0`, `gradient (talentiProfile p) y = talentiRadialDeriv n p ‖y‖ • (‖y‖⁻¹ • y)`. -/
theorem gradient_talentiProfile_of_ne {n : ℕ} {p : ℝ} (hp : 1 < p)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ≠ 0) :
    gradient (talentiProfile p) y = talentiRadialDeriv n p ‖y‖ • (‖y‖⁻¹ • y) := by
  have hp1 : p - 1 ≠ 0 := (sub_pos.mpr hp).ne'
  rw [gradient_talentiProfile hp y, talentiRadialDeriv_def, smul_smul]; congr 1
  have hpow : ‖y‖ ^ ((2 - p) / (p - 1)) = ‖y‖ ^ (1 / (p - 1)) * ‖y‖⁻¹ := by
    rw [← Real.rpow_neg_one ‖y‖, ← Real.rpow_add (norm_pos_iff.mpr hy)]
    congr 1; field_simp [hp1]; ring
  rw [hpow]; ring

/-- Norm of `gradient (talentiProfile p) y` equals `|talentiRadialDeriv n p ‖y‖|` everywhere. -/
theorem norm_gradient_talentiProfile {n : ℕ} {p : ℝ} (hp : 1 < p) (hpn : p < n)
    (y : EuclideanSpace ℝ (Fin n)) :
    ‖gradient (talentiProfile p) y‖ = |talentiRadialDeriv n p ‖y‖| := by
  rw [← (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).norm_map, toDual_gradient,
    norm_fderiv_talentiProfile hp hpn y, abs_talentiRadialDeriv_eq hp hpn (norm_nonneg y)]

/-- Exact pointwise identification of `PDE.pLaplaceSecondVar p (gradient (talentiProfile p) y) ξ`
for `y ≠ 0` (`1 < p < n`) in radial and tangential components. -/
theorem pLaplaceSecondVar_gradient_talentiProfile_of_ne {n : ℕ} {p : ℝ}
    (hp : 1 < p) (hpn : p < n) {y : EuclideanSpace ℝ (Fin n)} (hy : y ≠ 0)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    PDE.pLaplaceSecondVar p (gradient (talentiProfile p) y) ξ =
      (p / 2) * |talentiRadialDeriv n p ‖y‖| ^ (p - 2) *
        ((p - 1) * ⟪ξ, ‖y‖⁻¹ • y⟫ ^ 2 + (‖ξ‖ ^ 2 - ⟪ξ, ‖y‖⁻¹ • y⟫ ^ 2)) := by
  have hV'neg : talentiRadialDeriv n p ‖y‖ < 0 :=
    talentiRadialDeriv_neg hp hpn (norm_pos_iff.mpr hy)
  have hnorm_g := norm_gradient_talentiProfile hp hpn y
  have hne : gradient (talentiProfile p) y ≠ 0 := by
    rw [← norm_ne_zero_iff, hnorm_g]; exact abs_ne_zero.mpr hV'neg.ne
  rw [PDE.pLaplaceSecondVar_of_ne p hne, hnorm_g, gradient_talentiProfile_of_ne hp hy,
    real_inner_smul_left, real_inner_comm (‖y‖⁻¹ • y) ξ, mul_pow, sq_abs,
    mul_div_cancel_left₀ _ (pow_ne_zero 2 hV'neg.ne)]
  ring

/-- Normalized linearized stiffness quadratic form around `talentiProfile p` on
`EuclideanSpace ℝ (Fin n)`:
`∫ |V'(‖y‖)|^{p-2} ((p - 1) ⟪g y, e_r⟫² + (‖g y‖² - ⟪g y, e_r⟫²)) dy`. -/
def talentiLinStiffness (n : ℕ) (p : ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ y : EuclideanSpace ℝ (Fin n), |talentiRadialDeriv n p ‖y‖| ^ (p - 2) *
    ((p - 1) * ⟪g y, ‖y‖⁻¹ • y⟫ ^ 2 + (‖g y‖ ^ 2 - ⟪g y, ‖y‖⁻¹ • y⟫ ^ 2))

/-- Unfolding lemma for `TauCeti.talentiLinStiffness`. -/
theorem talentiLinStiffness_def (n : ℕ) (p : ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    talentiLinStiffness n p g =
      ∫ y : EuclideanSpace ℝ (Fin n), |talentiRadialDeriv n p ‖y‖| ^ (p - 2) *
        ((p - 1) * ⟪g y, ‖y‖⁻¹ • y⟫ ^ 2 + (‖g y‖ ^ 2 - ⟪g y, ‖y‖⁻¹ • y⟫ ^ 2)) := rfl

/-- Exact identity linking the integrated `p`-Laplacian second variation `PDE.pLaplaceSecondVar`
around `gradient (talentiProfile p)` to `(p / 2) * talentiLinStiffness`. -/
theorem integral_pLaplaceSecondVar_gradient_talentiProfile {n : ℕ} {p : ℝ}
    (hp : 1 < p) (hpn : p < n) (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    ∫ y : EuclideanSpace ℝ (Fin n),
        PDE.pLaplaceSecondVar p (gradient (talentiProfile p) y) (g y) =
      (p / 2) * talentiLinStiffness n p g := by
  have hn1 : 1 ≤ n := by exact_mod_cast (by linarith : (0 : ℝ) < n)
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  rw [talentiLinStiffness_def, ← integral_const_mul]; refine integral_congr_ae ?_
  filter_upwards [(by rw [ae_iff]; simp : ∀ᵐ y : EuclideanSpace ℝ (Fin n) ∂volume, y ≠ 0)] with y hy
  rw [pLaplaceSecondVar_gradient_talentiProfile_of_ne hp hpn hy (g y), mul_assoc]

/-- Nonnegativity of `talentiLinStiffness n p g` for `1 < p < n`. -/
theorem talentiLinStiffness_nonneg {n : ℕ} {p : ℝ} (hp : 1 < p) (hpn : p < n)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    0 ≤ talentiLinStiffness n p g := by
  have hnn : 0 ≤ (p / 2) * talentiLinStiffness n p g := by
    rw [← integral_pLaplaceSecondVar_gradient_talentiProfile hp hpn g]
    exact integral_nonneg fun y ↦ PDE.pLaplaceSecondVar_nonneg hp _ _
  exact nonneg_of_mul_nonneg_right hnn (by linarith)

/-- Linearized weighted mass quadratic form around `talentiProfile p`:
`S_{n,p}^{-p} ∫ V(y)^{p* - 2} v(y)² dy`. -/
def talentiLinMass (n : ℕ) (p : ℝ) (v : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ :=
  sharpSobolevConst n p ^ (-p) *
    ∫ y : EuclideanSpace ℝ (Fin n), talentiProfile p y ^ (sobolevConjugate n p - 2) * v y ^ 2

/-- Unfolding lemma for `TauCeti.talentiLinMass`. -/
theorem talentiLinMass_def (n : ℕ) (p : ℝ) (v : EuclideanSpace ℝ (Fin n) → ℝ) :
    talentiLinMass n p v = sharpSobolevConst n p ^ (-p) *
      ∫ y : EuclideanSpace ℝ (Fin n),
        talentiProfile p y ^ (sobolevConjugate n p - 2) * v y ^ 2 := rfl

/-- Nonnegativity of `talentiLinMass n p v` for `1 < p < n`. -/
theorem talentiLinMass_nonneg {n : ℕ} {p : ℝ} (hp : 1 < p) (hpn : p < n)
    (v : EuclideanSpace ℝ (Fin n) → ℝ) : 0 ≤ talentiLinMass n p v :=
  mul_nonneg (Real.rpow_nonneg (sharpSobolevConst_pos hp hpn).le _)
    (integral_nonneg fun y ↦ mul_nonneg (Real.rpow_nonneg (talentiProfile_nonneg hp hpn y) _)
      (sq_nonneg _))

/-- Amplitude tangent mode of the Talenti manifold: `y ↦ talentiProfile p y`. -/
def talentiAmpMode {n : ℕ} (p : ℝ) (y : EuclideanSpace ℝ (Fin n)) : ℝ := talentiProfile p y

/-- Unfolding lemma for `TauCeti.talentiAmpMode`. -/
theorem talentiAmpMode_def {n : ℕ} (p : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    talentiAmpMode p y = talentiProfile p y := rfl

/-- Dilation tangent mode of the Talenti manifold:
`y ↦ ((n - p) / p) * V(y) + ‖y‖ * V'(‖y‖)`. -/
def talentiDilMode {n : ℕ} (p : ℝ) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (((n : ℝ) - p) / p) * talentiProfile p y + ‖y‖ * talentiRadialDeriv n p ‖y‖

/-- Unfolding lemma for `TauCeti.talentiDilMode`. -/
theorem talentiDilMode_def {n : ℕ} (p : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    talentiDilMode p y =
      (((n : ℝ) - p) / p) * talentiProfile p y + ‖y‖ * talentiRadialDeriv n p ‖y‖ := rfl

@[simp]
theorem talentiDilMode_zero {n : ℕ} {p : ℝ} (hp : 1 < p) :
    talentiDilMode p (0 : EuclideanSpace ℝ (Fin n)) =
      (((n : ℝ) - p) / p) * talentiNormConst n p := by
  simp [talentiDilMode_def, talentiProfile_eq_talentiRadial, talentiRadial_zero n hp]

/-- Evaluation of `talentiDilMode` in polar coordinates (`0 < r`). -/
theorem talentiDilMode_smul_sphere {n : ℕ} (p : ℝ) {r : ℝ} (hr : 0 < r)
    (u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    talentiDilMode p (r • u.val) =
      (((n : ℝ) - p) / p) * talentiRadial n p r + r * talentiRadialDeriv n p r := by
  rw [talentiDilMode_def, talentiProfile_eq_talentiRadial, norm_smul_sphere hr.le u]

/-- Translation tangent mode in coordinate direction `i : Fin n`:
`y ↦ -V'(‖y‖) * (‖y‖⁻¹ * y i)` (which equals `-∂_i V(y)` everywhere). -/
def talentiTransMode {n : ℕ} (p : ℝ) (i : Fin n) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  -(talentiRadialDeriv n p ‖y‖) * (‖y‖⁻¹ * y i)

/-- Unfolding lemma for `TauCeti.talentiTransMode`. -/
theorem talentiTransMode_def {n : ℕ} (p : ℝ) (i : Fin n) (y : EuclideanSpace ℝ (Fin n)) :
    talentiTransMode p i y = -(talentiRadialDeriv n p ‖y‖) * (‖y‖⁻¹ * y i) := rfl

@[simp]
theorem talentiTransMode_zero {n : ℕ} {p : ℝ} (hp : 1 < p) (i : Fin n) :
    talentiTransMode p i (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  simp [talentiTransMode_def, talentiRadialDeriv_zero n hp]

/-- `talentiTransMode p i y` equals `-⟪gradient (talentiProfile p) y, e_i⟫` for all `y`. -/
theorem talentiTransMode_eq_neg_inner_gradient {n : ℕ} {p : ℝ} (hp : 1 < p) (i : Fin n)
    (y : EuclideanSpace ℝ (Fin n)) :
    talentiTransMode p i y = -⟪gradient (talentiProfile p) y, EuclideanSpace.single i 1⟫ := by
  by_cases hy : y = 0
  · subst hy
    rw [talentiTransMode_zero hp, gradient_talentiProfile hp 0, smul_zero, inner_zero_left,
      neg_zero]
  · rw [talentiTransMode_def, gradient_talentiProfile_of_ne hp hy, real_inner_smul_left,
      real_inner_smul_left, EuclideanSpace.inner_single_right]; simp

/-- Evaluation of `talentiTransMode` in polar coordinates (`0 < r`). -/
theorem talentiTransMode_smul_sphere {n : ℕ} (p : ℝ) (i : Fin n) {r : ℝ} (hr : 0 < r)
    (u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    talentiTransMode p i (r • u.val) = (-talentiRadialDeriv n p r) * u.val i := by
  rw [talentiTransMode_def, norm_smul_sphere hr.le u, PiLp.smul_apply, smul_eq_mul,
    ← mul_assoc r⁻¹, inv_mul_cancel₀ hr.ne', one_mul]

/-- Explicit `n`-dimensional strict spectral gap constant:
`min (talentiRadialGapZero n p) (min (talentiRadialGapOne n p) (talentiRadialGapTwo n p))`. -/
def talentiSpectralGap (n : ℕ) (p : ℝ) : ℝ :=
  min (talentiRadialGapZero n p) (min (talentiRadialGapOne n p) (talentiRadialGapTwo n p))

/-- Unfolding lemma for `TauCeti.talentiSpectralGap`. -/
theorem talentiSpectralGap_def (n : ℕ) (p : ℝ) :
    talentiSpectralGap n p =
      min (talentiRadialGapZero n p)
        (min (talentiRadialGapOne n p) (talentiRadialGapTwo n p)) := rfl

/-- Strict spectral gap: `sobolevConjugate n p - 1 < talentiSpectralGap n p` for `1 < p < n`. -/
theorem sobolevConjugate_sub_one_lt_talentiSpectralGap {n : ℕ} {p : ℝ}
    (hp : 1 < p) (hpn : p < n) : sobolevConjugate n p - 1 < talentiSpectralGap n p :=
  lt_min (sobolevConjugate_sub_one_lt_talentiRadialGapZero hp hpn)
    (lt_min (sobolevConjugate_sub_one_lt_talentiRadialGapOne hp hpn)
      (sobolevConjugate_sub_one_lt_talentiRadialGapTwo hp hpn))

/-- Positivity of `talentiSpectralGap n p` for `1 < p < n`. -/
theorem talentiSpectralGap_pos {n : ℕ} {p : ℝ} (hp : 1 < p) (hpn : p < n) :
    0 < talentiSpectralGap n p := by
  linarith [one_lt_sobolevConjugate hp hpn, sobolevConjugate_sub_one_lt_talentiSpectralGap hp hpn]

end LinearizedForms

/-! ### 2. Polar helpers, Bessel inequalities, and full `n`-dimensional spectral gap -/

section FullSpectralGap

private lemma continuous_talentiDilMode {n : ℕ} {p : ℝ} (hp : 1 < p) :
    Continuous (talentiDilMode p : EuclideanSpace ℝ (Fin n) → ℝ) := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hbase : Continuous (fun y : EuclideanSpace ℝ (Fin n) ↦ 1 + ‖y‖ ^ (p / (p - 1))) :=
    continuous_const.add (continuous_norm.rpow_const fun _ ↦ Or.inr (div_pos (by linarith) hp1).le)
  have hV' : Continuous (fun y : EuclideanSpace ℝ (Fin n) ↦ talentiRadialDeriv n p ‖y‖) :=
    (((continuous_const.mul (continuous_norm.rpow_const fun _ ↦
      Or.inr (one_div_pos.mpr hp1).le)).mul (hbase.rpow_const fun y ↦ Or.inl
        (add_pos_of_pos_of_nonneg one_pos (Real.rpow_nonneg (norm_nonneg y) _)).ne')).neg)
  exact (continuous_const.mul (contDiff_talentiProfile (n := n) hp).continuous).add
    (continuous_norm.mul hV')

private lemma continuous_talentiTransMode {n : ℕ} {p : ℝ} (hp : 1 < p) (i : Fin n) :
    Continuous (talentiTransMode p i : EuclideanSpace ℝ (Fin n) → ℝ) := by
  rw [show (talentiTransMode p i : EuclideanSpace ℝ (Fin n) → ℝ) =
      fun y ↦ -⟪gradient (talentiProfile p) y, EuclideanSpace.single i 1⟫ from
    funext (talentiTransMode_eq_neg_inner_gradient hp i)]
  have hV := continuous_gradient_of_contDiff (contDiff_talentiProfile (n := n) hp)
  fun_prop

private lemma inner_toLp_toSphere {n : ℕ}
    (f g : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ)) :
    ⟪ContinuousMap.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere ℝ f,
        ContinuousMap.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere ℝ g⟫ =
      ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        f u * g u ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  rw [L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [f.coeFn_toAEEqFun _, g.coeFn_toAEEqFun _] with u h1 h2
  simp [h1, h2, mul_comm]

private lemma integrableOn_Ioi_of_polar {n : ℕ} (hn : 1 ≤ n)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : Integrable g volume) :
    IntegrableOn (fun r : ℝ ↦ r ^ ((n : ℝ) - 1) * ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      g (r • u.val) ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) (Ioi 0) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  have h1 := (TauCeti.integrable_and_integral_eq_integral_prod_toSphere g hg).1.integral_prod_right
  rw [Measure.volumeIoiPow, integrable_withDensity_iff_integrable_smul₀' (by fun_prop)
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at h1
  have h2 : IntegrableOn (fun r : ℝ ↦ r ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - 1) •
      ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        g (r • u.val) ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) (Ioi 0) := by
    rw [integrableOn_iff_comap_subtypeVal measurableSet_Ioi]
    exact h1.congr (ae_of_all _ fun r ↦ by simp [ENNReal.toReal_ofReal
        (pow_nonneg r.property.le _)])
  exact h2.congr_fun (fun r _ ↦ by dsimp only; rw [smul_eq_mul, finrank_rpow_eq hn])
    measurableSet_Ioi

private lemma integral_radial_mass_eq_polar {n : ℕ} {p : ℝ} (hp : 1 < p) (hpn : p < n)
    {w v : EuclideanSpace ℝ (Fin n) → ℝ} (hw : Continuous w) (hv_cont : Continuous v)
    (hv_supp : HasCompactSupport v) :
    let μ := (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
    IntegrableOn (fun r : ℝ ↦ talentiRadialMassWeight n p r *
        ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, w (r • u.val) * v (r • u.val) ∂μ) (Ioi 0) ∧
      sharpSobolevConst n p ^ (-p) * (∫ y : EuclideanSpace ℝ (Fin n),
          talentiProfile p y ^ (sobolevConjugate n p - 2) * w y * v y) =
        ∫ r in Ioi (0 : ℝ), talentiRadialMassWeight n p r *
          ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, w (r • u.val) * v (r • u.val) ∂μ := by
  intro μ
  have hn1 : 1 ≤ n := by exact_mod_cast (by linarith : (0 : ℝ) < n)
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  have hVp : Continuous (fun y : EuclideanSpace ℝ (Fin n) ↦
      talentiProfile p y ^ (sobolevConjugate n p - 2)) :=
    (contDiff_talentiProfile (n := n) hp).continuous.rpow_const fun y ↦
      Or.inl (talentiProfile_pos hp hpn y).ne'
  have hint : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
      talentiProfile p y ^ (sobolevConjugate n p - 2) * w y * v y) volume :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) hv_supp.mul_left
  have hpt (r : ℝ) (hr : r ∈ Ioi (0 : ℝ)) : sharpSobolevConst n p ^ (-p) * (r ^ ((n : ℝ) - 1) *
        ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          talentiProfile p (r • u.val) ^ (sobolevConjugate n p -
              2) * w (r • u.val) * v (r • u.val) ∂μ) =
      talentiRadialMassWeight n p r *
        ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, w (r • u.val) * v (r • u.val) ∂μ := by
    simp_rw [talentiProfile_eq_talentiRadial, norm_smul_sphere (mem_Ioi.mp hr).le, mul_assoc,
      integral_const_mul, talentiRadialMassWeight_def]; ring
  refine ⟨IntegrableOn.congr_fun ((integrableOn_Ioi_of_polar hn1 hint).const_mul _) hpt
    measurableSet_Ioi, ?_⟩
  rw [TauCeti.integral_eq_integral_Ioi_integral_toSphere _ hint, ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ by
    rw [smul_eq_mul, finrank_rpow_eq hn1]; exact hpt r hr

private lemma polar_stiffness_eq {n : ℕ} {p : ℝ} (hp : 1 < p) (hpn : p < n)
    {v : EuclideanSpace ℝ (Fin n) → ℝ} (hv_diff : ContDiff ℝ 1 v)
    (hv_int : Integrable fun y : EuclideanSpace ℝ (Fin n) ↦
      |talentiRadialDeriv n p ‖y‖| ^ (p - 2) * ‖gradient v y‖ ^ 2) :
    let μ := (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
    IntegrableOn (fun r ↦ talentiRadialWeight n p r *
        ((p - 1) * (∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
            ⟪gradient v (r • u.val), u.val⟫ ^ 2 ∂μ) +
          (∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
            (‖gradient v (r • u.val)‖ ^ 2 - ⟪gradient v (r • u.val), u.val⟫ ^ 2) ∂μ))) (Ioi 0) ∧
      talentiLinStiffness n p (gradient v) =
        ∫ r in Ioi (0 : ℝ), talentiRadialWeight n p r *
          ((p - 1) * (∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
              ⟪gradient v (r • u.val), u.val⟫ ^ 2 ∂μ) +
            (∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
              (‖gradient v (r • u.val)‖ ^ 2 - ⟪gradient v (r • u.val), u.val⟫ ^ 2) ∂μ)) := by
  intro μ
  have hn1 : 1 ≤ n := by exact_mod_cast (by linarith : (0 : ℝ) < n)
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  have hgrad_cont : Continuous (gradient v) := continuous_gradient_of_contDiff hv_diff
  have hstiff_int : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
      |talentiRadialDeriv n p ‖y‖| ^ (p - 2) * ((p - 1) * ⟪gradient v y, ‖y‖⁻¹ • y⟫ ^ 2 +
        (‖gradient v y‖ ^ 2 - ⟪gradient v y, ‖y‖⁻¹ • y⟫ ^ 2))) volume := by
    refine (hv_int.const_mul (max 1 (p - 1))).mono' ?_ ?_
    · have hrc : (volume : Measure (EuclideanSpace ℝ (Fin n))).restrict ({0}ᶜ) = volume :=
        restrict_compl_singleton 0
      have h1 : AEStronglyMeasurable (fun y : EuclideanSpace ℝ (Fin n) ↦
            |talentiRadialDeriv n p ‖y‖| ^ (p - 2)) volume :=
        ((((continuousOn_talentiRadialDeriv n p).abs.rpow_const fun r hr ↦
            Or.inl (abs_talentiRadialDeriv_pos hp hpn hr).ne').comp
            continuous_norm.continuousOn fun y hy ↦ norm_pos_iff.mpr hy).aestronglyMeasurable
          isOpen_compl_singleton.measurableSet).mono_measure hrc.ge
      have h2 : AEStronglyMeasurable (fun y : EuclideanSpace ℝ (Fin n) ↦
            ⟪gradient v y, ‖y‖⁻¹ • y⟫) volume :=
        ((hgrad_cont.continuousOn.inner ((continuous_norm.continuousOn.inv₀ fun y hy ↦
            (norm_pos_iff.mpr hy).ne').smul continuousOn_id)).aestronglyMeasurable
          isOpen_compl_singleton.measurableSet).mono_measure hrc.ge
      exact h1.mul ((h2.pow 2 |>.const_mul (p - 1)).add
        ((by fun_prop : Continuous fun y ↦ ‖gradient v y‖ ^ 2).aestronglyMeasurable.sub (h2.pow 2)))
    · filter_upwards [(by rw [ae_iff]; simp :
        ∀ᵐ y : EuclideanSpace ℝ (Fin n) ∂volume, y ≠ 0)] with y hy
      have hunit_norm : ‖‖y‖⁻¹ • y‖ = 1 := by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]
      have hcs : ⟪gradient v y, ‖y‖⁻¹ • y⟫ ^ 2 ≤ ‖gradient v y‖ ^ 2 := by
        have h1 := pow_le_pow_left₀ (abs_nonneg _)
          (abs_real_inner_le_norm (gradient v y) (‖y‖⁻¹ • y)) 2
        rw [sq_abs, mul_pow, hunit_norm, one_pow, mul_one] at h1; exact h1
      have hnn : 0 ≤ (p - 1) * ⟪gradient v y, ‖y‖⁻¹ • y⟫ ^ 2 +
          (‖gradient v y‖ ^ 2 - ⟪gradient v y, ‖y‖⁻¹ • y⟫ ^ 2) := by
        have : 0 ≤ ‖gradient v y‖ ^ 2 - ⟪gradient v y, ‖y‖⁻¹ • y⟫ ^ 2 := sub_nonneg.mpr hcs
        have : 0 < p - 1 := sub_pos.mpr hp; positivity
      have hle : (p - 1) * ⟪gradient v y, ‖y‖⁻¹ • y⟫ ^ 2 +
          (‖gradient v y‖ ^ 2 - ⟪gradient v y, ‖y‖⁻¹ • y⟫ ^ 2) ≤
          max 1 (p - 1) * ‖gradient v y‖ ^ 2 := by
        rcases le_total p 2 with hp2 | hp2
        · rw [max_eq_left (by linarith)]; nlinarith [sq_nonneg ⟪gradient v y, ‖y‖⁻¹ • y⟫]
        · rw [max_eq_right (by linarith)]; nlinarith
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) hnn)]
      calc _ ≤ |talentiRadialDeriv n p ‖y‖| ^ (p - 2) * (max 1 (p - 1) * ‖gradient v y‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg (abs_nonneg _) _)
        _ = max 1 (p - 1) * (|talentiRadialDeriv n p ‖y‖| ^ (p - 2) * ‖gradient v y‖ ^ 2) := by ring
  have hpt (r : ℝ) (hr : r ∈ Ioi (0 : ℝ)) :
      r ^ ((n : ℝ) - 1) * ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          |talentiRadialDeriv n p ‖r • u.val‖| ^ (p - 2) *
            ((p - 1) * ⟪gradient v (r • u.val), ‖r • u.val‖⁻¹ • (r • u.val)⟫ ^ 2 +
              (‖gradient v (r • u.val)‖ ^ 2 -
                ⟪gradient v (r • u.val), ‖r • u.val‖⁻¹ • (r • u.val)⟫ ^ 2)) ∂μ =
        talentiRadialWeight n p r *
          ((p - 1) * (∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
              ⟪gradient v (r • u.val), u.val⟫ ^ 2 ∂μ) +
            (∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
              (‖gradient v (r • u.val)‖ ^ 2 - ⟪gradient v (r • u.val), u.val⟫ ^ 2) ∂μ)) := by
    have hr0 : 0 < r := hr
    have hunit (u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) : ‖r • u.val‖⁻¹ • (r • u.val) =
        u.val := by
      rw [norm_smul_sphere hr0.le u, smul_smul, inv_mul_cancel₀ hr0.ne', one_smul]
    simp_rw [hunit, norm_smul_sphere hr0.le, integral_const_mul]
    rw [integral_add (integrable_toSphere (by fun_prop)) (integrable_toSphere (by fun_prop)),
      integral_const_mul, talentiRadialWeight_def]; ring
  refine ⟨(integrableOn_Ioi_of_polar hn1 hstiff_int).congr_fun hpt measurableSet_Ioi, ?_⟩
  rw [talentiLinStiffness_def, TauCeti.integral_eq_integral_Ioi_integral_toSphere _ hstiff_int]
  exact setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ by
    rw [smul_eq_mul, finrank_rpow_eq hn1]; exact hpt r hr

private lemma hasSum_sq_integral_toSphere {n : ℕ} [Nonempty (Fin n)]
    {P : (Σ d : ℕ, Fin (Module.finrank ℝ
      (MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin n) d))) → MvPolynomial (Fin n) ℝ}
    (hP_toLp : ∀ α, ContinuousMap.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere ℝ
      (MvPolynomial.sphereEval (P α)) =
      MvPolynomial.sphericalHarmonicToSphereHilbertBasis (σ := Fin n) α)
    (g : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ)) :
    let μ := (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
    HasSum (fun α ↦ (∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        g u * MvPolynomial.sphereEval (P α) u ∂μ) ^ 2)
      (∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, g u ^ 2 ∂μ) := by
  intro μ
  set b := MvPolynomial.sphericalHarmonicToSphereHilbertBasis (σ := Fin n)
  have hhs := b.hasSum_inner_mul_inner (ContinuousMap.toLp 2 μ ℝ g) (ContinuousMap.toLp 2 μ ℝ g)
  have hself : ⟪ContinuousMap.toLp 2 μ ℝ g, ContinuousMap.toLp 2 μ ℝ g⟫ =
      ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, g u ^ 2 ∂μ := by
    rw [inner_toLp_toSphere]; exact integral_congr_ae (ae_of_all _ fun u ↦ by simp [sq])
  have hterm (α) : ⟪ContinuousMap.toLp 2 μ ℝ g, b α⟫ * ⟪b α, ContinuousMap.toLp 2 μ ℝ g⟫ =
      (∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        g u * MvPolynomial.sphereEval (P α) u ∂μ) ^ 2 := by
    rw [← hP_toLp α, real_inner_comm (ContinuousMap.toLp 2 μ ℝ (MvPolynomial.sphereEval (P α))),
      inner_toLp_toSphere, sq, integral_congr_ae (ae_of_all _ fun u ↦ mul_comm _ _)]
  simpa only [hterm, hself] using hhs

private lemma bessel_angular_toSphere {n : ℕ} [Nonempty (Fin n)] {I : Type*} [DecidableEq I]
    {deg : I → ℕ} {P : I → MvPolynomial (Fin n) ℝ}
    (hP_mem : ∀ α, P α ∈ MvPolynomial.harmonicSubmodule (Fin n) ℝ (deg α))
    (hP_grad_orth : ∀ α β, ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        ⟪MvPolynomial.sphereGrad (deg α) (P α) u, MvPolynomial.sphereGrad (deg β) (P β) u⟫
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere =
      if α = β then (deg α : ℝ) * ((deg α : ℝ) + (n : ℝ) - 2) else 0)
    {v : EuclideanSpace ℝ (Fin n) → ℝ} (hv : ContDiff ℝ 1 v) (F : Finset I) {r : ℝ} (hr : 0 < r) :
    let μ := (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
    ∑ α ∈ F, (deg α : ℝ) * ((deg α : ℝ) + (n : ℝ) - 2) *
        (∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          v (r • u.val) * MvPolynomial.sphereEval (P α) u ∂μ) ^ 2 ≤
      r ^ 2 * ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        (‖gradient v (r • u.val)‖ ^ 2 - ⟪gradient v (r • u.val), u.val⟫ ^ 2) ∂μ := by
  intro μ
  have hgrad_cont : Continuous (gradient v) := continuous_gradient_of_contDiff hv
  have hsg_cont (α : I) : Continuous (MvPolynomial.sphereGrad (deg α) (P α)) :=
    MvPolynomial.continuous_sphereGrad (deg α) (P α)
  set c : I → ℝ := fun α ↦ ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
    v (r • u.val) * MvPolynomial.sphereEval (P α) u ∂μ
  set g_tan : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → EuclideanSpace ℝ (Fin n) :=
    fun u ↦ r • (gradient v (r • u.val) - ⟪gradient v (r • u.val), u.val⟫ • u.val)
  set W : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → EuclideanSpace ℝ (Fin n) :=
    fun u ↦ ∑ α ∈ F, c α • MvPolynomial.sphereGrad (deg α) (P α) u
  have hg_cont : Continuous g_tan := by unfold g_tan; fun_prop
  have hW_cont : Continuous W := by unfold W; fun_prop
  have hnn : 0 ≤ ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ‖g_tan u - W u‖ ^ 2 ∂μ :=
    integral_nonneg fun _ ↦ sq_nonneg _
  simp_rw [norm_sub_sq_real] at hnn
  rw [integral_add (integrable_toSphere (by fun_prop)) (integrable_toSphere (by fun_prop)),
    integral_sub (integrable_toSphere (by fun_prop)) (integrable_toSphere (by fun_prop)),
    integral_const_mul] at hnn
  have hcross : ∫ u, ⟪g_tan u, W u⟫ ∂μ =
      ∑ α ∈ F, (deg α : ℝ) * ((deg α : ℝ) + (n : ℝ) - 2) * c α ^ 2 := by
    have hfn : (fun u ↦ ⟪g_tan u, W u⟫) =
        fun u ↦ ∑ α ∈ F, c α * ⟪g_tan u, MvPolynomial.sphereGrad (deg α) (P α) u⟫ :=
      funext fun u ↦ by simp only [W, inner_sum, real_inner_smul_right]
    rw [hfn, integral_finsetSum (f := fun α u ↦
        c α * ⟪g_tan u, MvPolynomial.sphereGrad (deg α) (P α) u⟫) _
      fun α _ ↦ integrable_toSphere (by fun_prop)]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [integral_const_mul,
      MvPolynomial.integral_inner_sphereGrad_toSphere_tangent hv (hP_mem α) hr, Fintype.card_fin]
    dsimp only [c]; ring
  have hWsq : ∫ u, ‖W u‖ ^ 2 ∂μ =
      ∑ α ∈ F, (deg α : ℝ) * ((deg α : ℝ) + (n : ℝ) - 2) * c α ^ 2 := by
    have hfn : (fun u ↦ ‖W u‖ ^ 2) = fun u ↦ ∑ α ∈ F, ∑ β ∈ F,
        (c α * c β) * ⟪MvPolynomial.sphereGrad (deg α) (P α) u,
          MvPolynomial.sphereGrad (deg β) (P β) u⟫ := funext fun u ↦ by
      rw [← real_inner_self_eq_norm_sq]
      simp only [W, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, mul_assoc]
      exact Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ by rw [real_inner_comm]
    rw [hfn, integral_finsetSum (f := fun α u ↦ ∑ β ∈ F, (c α * c β) *
        ⟪MvPolynomial.sphereGrad (deg α) (P α) u, MvPolynomial.sphereGrad (deg β) (P β) u⟫) _
      fun α _ ↦ integrable_toSphere (by fun_prop)]
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    rw [integral_finsetSum (f := fun β u ↦ (c α * c β) *
        ⟪MvPolynomial.sphereGrad (deg α) (P α) u, MvPolynomial.sphereGrad (deg β) (P β) u⟫) _
      fun β _ ↦ integrable_toSphere (by fun_prop)]
    have hinner : ∑ β ∈ F, ∫ u, (c α * c β) *
          ⟪MvPolynomial.sphereGrad (deg α) (P α) u, MvPolynomial.sphereGrad (deg β) (P β) u⟫ ∂μ =
        ∑ β ∈ F, if α = β then
          (c α * c β) * ((deg α : ℝ) * ((deg α : ℝ) + (n : ℝ) - 2)) else 0 :=
      Finset.sum_congr rfl fun β _ ↦ by
        rw [integral_const_mul, hP_grad_orth α β]; split_ifs <;> ring
    rw [hinner, Finset.sum_ite_eq F α, ite_eq_left hα]; ring
  have hgtan_sq : ∫ u, ‖g_tan u‖ ^ 2 ∂μ =
      r ^ 2 * ∫ u, (‖gradient v (r • u.val)‖ ^ 2 - ⟪gradient v (r • u.val), u.val⟫ ^ 2) ∂μ := by
    rw [← integral_const_mul]; refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    dsimp only [g_tan]; rw [norm_smul, Real.norm_of_nonneg hr.le, mul_pow, norm_sub_sq_real,
      real_inner_smul_right, norm_smul, Real.norm_eq_abs, norm_eq_of_mem_sphere u, mul_one, sq_abs]
    ring
  rw [hcross, hWsq, hgtan_sq] at hnn; linarith

private lemma mode_zero_orth_of_radial {n : ℕ} {p : ℝ} (hp : 1 < p) (hpn : p < n)
    {v w : EuclideanSpace ℝ (Fin n) → ℝ} {φ : ℝ → ℝ}
    (hv_cont : Continuous v) (hv_supp : HasCompactSupport v) (hw_cont : Continuous w)
    (hw_rad : ∀ {r : ℝ} (_ : 0 < r) (u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1),
      w (r • u.val) = φ r)
    {P : MvPolynomial (Fin n) ℝ} (hP : P ∈ MvPolynomial.harmonicSubmodule (Fin n) ℝ 0)
    (horth : ∫ y : EuclideanSpace ℝ (Fin n),
      talentiProfile p y ^ (sobolevConjugate n p - 2) * w y * v y = 0) :
    ∫ r in Ioi (0 : ℝ), talentiRadialMassWeight n p r * φ r *
      (∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, v (r • u.val) * MvPolynomial.sphereEval P u
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) = 0 := by
  set μ := (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
  have hC : P = MvPolynomial.C (P.coeff 0) := by
    have h0 := (MvPolynomial.mem_harmonicSubmodule_iff.mp hP).1
    rw [← MvPolynomial.totalDegree_zero_iff_isHomogeneous,
      MvPolynomial.totalDegree_eq_zero_iff_eq_C] at h0
    exact h0
  have hpol := (integral_radial_mass_eq_polar hp hpn hw_cont hv_cont hv_supp).2
  rw [horth, mul_zero] at hpol
  have hrew : (∫ r in Ioi (0 : ℝ), talentiRadialMassWeight n p r * φ r *
        ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          v (r • u.val) * MvPolynomial.sphereEval P u ∂μ) =
      P.coeff 0 * ∫ r in Ioi (0 : ℝ), talentiRadialMassWeight n p r *
        ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, w (r • u.val) * v (r • u.val) ∂μ := by
    rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    have h1 (u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
        v (r • u.val) * MvPolynomial.sphereEval P u = P.coeff 0 * v (r • u.val) := by
      conv_lhs => rw [MvPolynomial.sphereEval_apply, hC, MvPolynomial.eval_C, mul_comm]
    simp_rw [h1, hw_rad (mem_Ioi.mp hr), integral_const_mul]; ring
  rw [hrew, ← hpol, mul_zero]

private lemma mode_one_orth {n : ℕ} {p : ℝ} (hp : 1 < p) (hpn : p < n)
    {v : EuclideanSpace ℝ (Fin n) → ℝ} (hv_diff : ContDiff ℝ 1 v) (hv_supp : HasCompactSupport v)
    {P : MvPolynomial (Fin n) ℝ} (hP : P ∈ MvPolynomial.harmonicSubmodule (Fin n) ℝ 1)
    (horthTrans : ∀ i : Fin n, ∫ y : EuclideanSpace ℝ (Fin n),
      talentiProfile p y ^ (sobolevConjugate n p - 2) * talentiTransMode p i y * v y = 0) :
    ∫ r in Ioi (0 : ℝ), talentiRadialMassWeight n p r * (-talentiRadialDeriv n p r) *
      (∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, v (r • u.val) * MvPolynomial.sphereEval P u
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) = 0 := by
  set μ := (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
  have hv_cont : Continuous v := hv_diff.continuous
  have hlin : P = ∑ i : Fin n, P.coeff (Finsupp.single i 1) • MvPolynomial.X i := by
    rw [← MvPolynomial.homogeneousComponent_one_eq_sum P,
      MvPolynomial.homogeneousComponent_eq_self (MvPolynomial.mem_harmonicSubmodule_iff.mp hP).1]
  have hf_lin (r : ℝ) : (∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      v (r • u.val) * MvPolynomial.sphereEval P u ∂μ) =
      ∑ i : Fin n, P.coeff (Finsupp.single i 1) *
        ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, v (r • u.val) * u.val i ∂μ := by
    have hpt (u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
        v (r • u.val) * MvPolynomial.sphereEval P u =
          ∑ i : Fin n, P.coeff (Finsupp.single i 1) * (v (r • u.val) * u.val i) := by
      conv_lhs => rw [MvPolynomial.sphereEval_apply, hlin]
      rw [map_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
        Algebra.algebraMap_self, RingHom.id_apply]
      ring
    simp_rw [hpt]
    rw [integral_finsetSum (f := fun i (u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) ↦
        P.coeff (Finsupp.single i 1) * (v (r • u.val) * u.val i)) _
      fun i _ ↦ integrable_toSphere (by fun_prop)]
    exact Finset.sum_congr rfl fun i _ ↦ integral_const_mul _ _
  have hpol_i (i : Fin n) := integral_radial_mass_eq_polar hp hpn (continuous_talentiTransMode hp i)
    hv_cont hv_supp
  have hpt_i (i : Fin n) (r : ℝ) (hr : r ∈ Ioi (0 : ℝ)) :
      talentiRadialMassWeight n p r * (-talentiRadialDeriv n p r) *
        (∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, v (r • u.val) * u.val i ∂μ) =
      talentiRadialMassWeight n p r * ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        talentiTransMode p i (r • u.val) * v (r • u.val) ∂μ := by
    have h1 (u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
        talentiTransMode p i (r • u.val) * v (r • u.val) =
          (-talentiRadialDeriv n p r) * (v (r • u.val) * u.val i) := by
      rw [talentiTransMode_smul_sphere p i (mem_Ioi.mp hr) u]; ring
    simp_rw [h1, integral_const_mul]; ring
  have hfn : EqOn (fun r ↦ talentiRadialMassWeight n p r * (-talentiRadialDeriv n p r) *
        ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, v
            (r • u.val) * MvPolynomial.sphereEval P u ∂μ)
      (fun r ↦ ∑ i : Fin n, P.coeff (Finsupp.single i 1) *
        (talentiRadialMassWeight n p r * (-talentiRadialDeriv n p r) *
          ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, v (r • u.val) * u.val i ∂μ)) (Ioi 0) :=
    fun r _ ↦ by
      dsimp only; rw [hf_lin r, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [setIntegral_congr_fun measurableSet_Ioi hfn,
    integral_finsetSum (f := fun i r ↦ P.coeff (Finsupp.single i 1) *
      (talentiRadialMassWeight n p r * (-talentiRadialDeriv n p r) *
        ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, v (r • u.val) * u.val i ∂μ)) _
      fun i _ ↦ ((hpol_i i).1.congr_fun (fun r hr ↦ (hpt_i i r hr).symm)
        measurableSet_Ioi).const_mul _]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [integral_const_mul, setIntegral_congr_fun measurableSet_Ioi (hpt_i i), ← (hpol_i i).2,
    horthTrans i, mul_zero, mul_zero]

private lemma mode_integrability {n : ℕ} {p : ℝ} (hp : 1 < p) (hpn : p < n) {I : Type*}
    {deg : I → ℕ} {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hv_diff : ContDiff ℝ 1 v) (hv_supp : HasCompactSupport v)
    (hv_int : Integrable fun y : EuclideanSpace ℝ (Fin n) ↦
      |talentiRadialDeriv n p ‖y‖| ^ (p - 2) * ‖gradient v y‖ ^ 2)
    {f f' : I → ℝ → ℝ} (hf_cont : ∀ α, Continuous (f α)) (hf'_cont : ∀ α, Continuous (f' α))
    (hparseval : ∀ r : ℝ, HasSum (fun α ↦ f α r ^ 2)
      (∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, v (r • u.val) ^ 2
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere))
    (hbessel_rad : ∀ (α : I) (r : ℝ), f' α r ^ 2 ≤
      ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ⟪gradient v (r • u.val), u.val⟫ ^ 2
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere)
    (hbessel_ang : ∀ (α : I) {r : ℝ}, 0 < r →
      (deg α : ℝ) * ((deg α : ℝ) + (n : ℝ) - 2) * f α r ^ 2 ≤
        r ^ 2 * ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          (‖gradient v (r • u.val)‖ ^ 2 - ⟪gradient v (r • u.val), u.val⟫ ^ 2)
            ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) :
    (∀ α, IntegrableOn (fun r ↦ talentiRadialWeight n p r * f' α r ^ 2) (Ioi 0)) ∧
      (∀ α, 1 ≤ deg α →
        IntegrableOn (fun r ↦ r ^ (-2 : ℝ) * talentiRadialWeight n p r * f α r ^ 2) (Ioi 0)) ∧
      (∀ α, IntegrableOn (fun r ↦ talentiRadialMassWeight n p r * f α r ^ 2) (Ioi 0)) := by
  have hn2 : 2 ≤ n := by
    have h1n : 1 < n := by exact_mod_cast (hp.trans hpn : (1 : ℝ) < n)
    omega
  have hgrad_cont : Continuous (gradient v) := continuous_gradient_of_contDiff hv_diff
  set μ := (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
  have hrad_grad_int : IntegrableOn (fun r : ℝ ↦ talentiRadialWeight n p r *
      ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ‖gradient v (r • u.val)‖ ^ 2 ∂μ) (Ioi 0) :=
    (integrableOn_Ioi_of_polar (by omega) hv_int).congr_fun (fun r hr ↦ by
      dsimp only [μ]; simp_rw [norm_smul_sphere (mem_Ioi.mp hr).le, integral_const_mul,
        talentiRadialWeight_def]; ring) measurableSet_Ioi
  have hrad_mass_int : IntegrableOn (fun r : ℝ ↦ talentiRadialMassWeight n p r *
      ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, v (r • u.val) ^ 2 ∂μ) (Ioi 0) :=
    (integral_radial_mass_eq_polar hp hpn hv_diff.continuous hv_diff.continuous hv_supp).1.congr_fun
      (fun _ _ ↦ by dsimp only [μ]; simp_rw [sq]) measurableSet_Ioi
  refine ⟨fun α ↦ ?_, fun α hα1 ↦ ?_, fun α ↦ ?_⟩
  · refine hrad_grad_int.mono' (((continuousOn_talentiRadialWeight n hp hpn).mul
      ((hf'_cont α).continuousOn.pow 2)).aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun r hr ↦ ?_))
    have hw_nn : 0 ≤ talentiRadialWeight n p r := (talentiRadialWeight_pos hp hpn hr).le
    have hle2 : (∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          ⟪gradient v (r • u.val), u.val⟫ ^ 2 ∂μ) ≤
        ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ‖gradient v (r • u.val)‖ ^ 2 ∂μ :=
      integral_mono (integrable_toSphere (by fun_prop)) (integrable_toSphere (by fun_prop))
        fun u ↦ by
        have h1 := pow_le_pow_left₀ (abs_nonneg _)
          (abs_real_inner_le_norm (gradient v (r • u.val)) u.val) 2
        rw [sq_abs, mul_pow, norm_eq_of_mem_sphere u, one_pow, mul_one] at h1; exact h1
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hw_nn (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_left ((hbessel_rad α r).trans hle2) hw_nn
  · set c : ℝ := (deg α : ℝ) * ((deg α : ℝ) + (n : ℝ) - 2)
    have hc_pos : 0 < c := by
      have h1 : (1 : ℝ) ≤ deg α := by exact_mod_cast hα1
      have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn2
      dsimp [c]; nlinarith
    refine (hrad_grad_int.const_mul c⁻¹).mono' ((((continuousOn_id.rpow_const fun _ (hr : 0 < _) ↦
      Or.inl hr.ne').mul (continuousOn_talentiRadialWeight n hp hpn)).mul
      ((hf_cont α).continuousOn.pow 2)).aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun r hr ↦ ?_))
    have hr0 : 0 < r := hr
    have hw_nn : 0 ≤ talentiRadialWeight n p r := (talentiRadialWeight_pos hp hpn hr0).le
    have hle_grad : (∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          (‖gradient v (r • u.val)‖ ^ 2 - ⟪gradient v (r • u.val), u.val⟫ ^ 2) ∂μ) ≤
        ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ‖gradient v (r • u.val)‖ ^ 2 ∂μ :=
      integral_mono (integrable_toSphere (by fun_prop)) (integrable_toSphere (by fun_prop))
        fun _ ↦ sub_le_self _ (sq_nonneg _)
    have h1 : c * (r ^ (-2 : ℝ) * f α r ^ 2) ≤
        ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ‖gradient v (r • u.val)‖ ^ 2 ∂μ := by
      calc c * (r ^ (-2 : ℝ) * f α r ^ 2) = r ^ (-2 : ℝ) * (c * f α r ^ 2) := by ring
        _ ≤ r ^ (-2 : ℝ) * (r ^ 2 * ∫ u, (‖gradient v (r • u.val)‖ ^ 2 -
              ⟪gradient v (r • u.val), u.val⟫ ^ 2) ∂μ) :=
            mul_le_mul_of_nonneg_left (hbessel_ang α hr0) (Real.rpow_nonneg hr0.le _)
        _ = (r ^ (-2 : ℝ) * r ^ 2) * ∫ u, (‖gradient v (r • u.val)‖ ^ 2 -
              ⟪gradient v (r • u.val), u.val⟫ ^ 2) ∂μ := by ring
        _ ≤ _ := by rw [rpow_neg_two_mul_sq hr0, one_mul]; exact hle_grad
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg hr0.le _) hw_nn)
      (sq_nonneg _))]
    calc r ^ (-2 : ℝ) * talentiRadialWeight n p r * f α r ^ 2
        = talentiRadialWeight n p r * (c⁻¹ * (c * (r ^ (-2 : ℝ) * f α r ^ 2))) := by
            field_simp [hc_pos.ne']
      _ ≤ talentiRadialWeight n p r * (c⁻¹ * ∫ u, ‖gradient v (r • u.val)‖ ^ 2 ∂μ) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hc_pos.le)) hw_nn
      _ = c⁻¹ * (talentiRadialWeight n p r * ∫ u, ‖gradient v (r • u.val)‖ ^ 2 ∂μ) := by ring
  · refine hrad_mass_int.mono' (((continuousOn_talentiRadialMassWeight n hp hpn).mul
      ((hf_cont α).continuousOn.pow 2)).aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun r hr ↦ ?_))
    have hM_nn : 0 ≤ talentiRadialMassWeight n p r := (talentiRadialMassWeight_pos hp hpn hr).le
    have hle : f α r ^ 2 ≤ ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, v (r • u.val) ^ 2 ∂μ := by
      classical
      simpa [(hparseval r).tsum_eq] using
        (hparseval r).summable.sum_le_tsum {α} (fun _ _ ↦ sq_nonneg _)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hM_nn (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_left hle hM_nn

private lemma tsum_mode_mass_eq {n : ℕ} {p : ℝ} (hp : 1 < p) (hpn : p < n) {I : Type*} [Countable I]
    {v : EuclideanSpace ℝ (Fin n) → ℝ} (hv_cont : Continuous v) (hv_supp : HasCompactSupport v)
    {f : I → ℝ → ℝ} (hf_cont : ∀ α, Continuous (f α))
    (hparseval : ∀ r : ℝ, HasSum (fun α ↦ f α r ^ 2)
      (∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, v (r • u.val) ^ 2
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere))
    (hM_int : ∀ α, IntegrableOn (fun r ↦ talentiRadialMassWeight n p r * f α r ^ 2) (Ioi 0))
    (hsummable : Summable (fun α ↦ ∫ r in Ioi (0 : ℝ), talentiRadialMassWeight n p r * f α r ^ 2)) :
    ∑' α, (∫ r in Ioi (0 : ℝ), talentiRadialMassWeight n p r * f α r ^ 2) =
      talentiLinMass n p v := by
  set μ := (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
  have hmass_pol := integral_radial_mass_eq_polar hp hpn hv_cont hv_cont hv_supp
  have hrad_mass_int : IntegrableOn (fun r : ℝ ↦ talentiRadialMassWeight n p r *
      ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, v (r • u.val) ^ 2 ∂μ) (Ioi 0) :=
    hmass_pol.1.congr_fun (fun _ _ ↦ by dsimp only [μ]; simp_rw [sq]) measurableSet_Ioi
  have hmass_polar : talentiLinMass n p v = ∫ r in Ioi (0 : ℝ), talentiRadialMassWeight n p r *
      ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, v (r • u.val) ^ 2 ∂μ := by
    have hsq_eq : (fun y ↦ talentiProfile p y ^ (sobolevConjugate n p - 2) * v y ^ 2) =
        fun y ↦ talentiProfile p y ^ (sobolevConjugate n p - 2) * v y * v y :=
      funext fun y ↦ by ring
    rw [talentiLinMass_def, hsq_eq, hmass_pol.2]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by dsimp only [μ]; simp_rw [sq]
  have hterm_nn (α) : 0 ≤ ∫ r in Ioi (0 : ℝ), talentiRadialMassWeight n p r * f α r ^ 2 :=
    setIntegral_nonneg measurableSet_Ioi fun r hr ↦
      mul_nonneg (talentiRadialMassWeight_pos hp hpn hr).le (sq_nonneg _)
  rw [← ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg hterm_nn) (talentiLinMass_nonneg hp hpn v),
    ENNReal.ofReal_tsum_of_nonneg hterm_nn hsummable]
  have hlint (α) : ENNReal.ofReal
      (∫ r in Ioi (0 : ℝ), talentiRadialMassWeight n p r * f α r ^ 2) =
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (talentiRadialMassWeight n p r * f α r ^ 2) :=
    ofReal_integral_eq_lintegral_ofReal (hM_int α) ((ae_restrict_iff' measurableSet_Ioi).mpr
      (ae_of_all _ fun r hr ↦ mul_nonneg (talentiRadialMassWeight_pos hp hpn hr).le (sq_nonneg _)))
  simp_rw [hlint]
  rw [← lintegral_tsum (f := fun α r ↦ ENNReal.ofReal (talentiRadialMassWeight n p r * f α r ^ 2))
    fun α ↦ (((continuousOn_talentiRadialMassWeight n hp hpn).mul
      ((hf_cont α).continuousOn.pow 2)).aestronglyMeasurable
      measurableSet_Ioi).aemeasurable.ennreal_ofReal]
  have hlhs_pt : ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)),
      (∑' α, ENNReal.ofReal (talentiRadialMassWeight n p r * f α r ^ 2)) =
        ENNReal.ofReal (talentiRadialMassWeight n p r *
          ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, v (r • u.val) ^ 2 ∂μ) :=
    (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun r hr ↦ by
      have hM_nn : 0 ≤ talentiRadialMassWeight n p r := (talentiRadialMassWeight_pos hp hpn hr).le
      have hhs := (hparseval r).mul_left (talentiRadialMassWeight n p r)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ mul_nonneg hM_nn (sq_nonneg _)) hhs.summable,
        hhs.tsum_eq])
  rw [lintegral_congr_ae hlhs_pt, ← ofReal_integral_eq_lintegral_ofReal hrad_mass_int
    ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun r hr ↦
      mul_nonneg (talentiRadialMassWeight_pos hp hpn hr).le
        (integral_nonneg fun _ ↦ sq_nonneg _))), ← hmass_polar]

private lemma finite_sum_spectral_bound {n : ℕ} {p : ℝ} (hp : 1 < p) (hpn : p < n)
    {I : Type*} {deg : I → ℕ} {v : EuclideanSpace ℝ (Fin n) → ℝ} (hv_diff : ContDiff ℝ 1 v)
    (hv_int : Integrable fun y : EuclideanSpace ℝ (Fin n) ↦
      |talentiRadialDeriv n p ‖y‖| ^ (p - 2) * ‖gradient v y‖ ^ 2)
    {f f' : I → ℝ → ℝ}
    (hQ_int : ∀ α, IntegrableOn (fun r ↦ talentiRadialWeight n p r * f' α r ^ 2) (Ioi 0))
    (hAng_int : ∀ α, 1 ≤ deg α →
      IntegrableOn (fun r ↦ r ^ (-2 : ℝ) * talentiRadialWeight n p r * f α r ^ 2) (Ioi 0))
    (hbessel_rad : ∀ (F : Finset I) (r : ℝ), ∑ α ∈ F, f' α r ^ 2 ≤
      ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ⟪gradient v (r • u.val), u.val⟫ ^ 2
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere)
    (hbessel_ang : ∀ (F : Finset I) {r : ℝ}, 0 < r →
      ∑ α ∈ F, (deg α : ℝ) * ((deg α : ℝ) + (n : ℝ) - 2) * f α r ^ 2 ≤
        r ^ 2 * ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          (‖gradient v (r • u.val)‖ ^ 2 - ⟪gradient v (r • u.val), u.val⟫ ^ 2)
            ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere)
    (hmode_gap : ∀ α, talentiSpectralGap n p *
        (∫ r in Ioi (0 : ℝ), talentiRadialMassWeight n p r * f α r ^ 2) ≤
      (p - 1) * (∫ r in Ioi (0 : ℝ), talentiRadialWeight n p r * f' α r ^ 2) +
        ((deg α : ℝ) * ((deg α : ℝ) + (n : ℝ) - 2)) *
          (∫ r in Ioi (0 : ℝ), r ^ (-2 : ℝ) * talentiRadialWeight n p r * f α r ^ 2))
    (F : Finset I) :
    talentiSpectralGap n p *
        ∑ α ∈ F, (∫ r in Ioi (0 : ℝ), talentiRadialMassWeight n p r * f α r ^ 2) ≤
      talentiLinStiffness n p (gradient v) := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  obtain ⟨hrhs_int, hstiff_polar⟩ := polar_stiffness_eq hp hpn hv_diff hv_int
  have hsum_le := Finset.sum_le_sum fun α (_ : α ∈ F) ↦ hmode_gap α
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_le
  refine hsum_le.trans ?_
  have hint_ang_t (α : I) : IntegrableOn (fun r ↦ ((deg α : ℝ) * ((deg α : ℝ) + (n : ℝ) - 2)) *
      (r ^ (-2 : ℝ) * talentiRadialWeight n p r * f α r ^ 2)) (Ioi 0) := by
    rcases Nat.eq_zero_or_pos (deg α) with h0 | hpos
    · simp [h0]
    · exact (hAng_int α hpos).const_mul _
  have hrad_int_F : IntegrableOn (fun r ↦
      (p - 1) * talentiRadialWeight n p r * (∑ α ∈ F, f' α r ^ 2)) (Ioi 0) :=
    IntegrableOn.congr_fun (integrable_finsetSum F fun α _ ↦ (hQ_int α).const_mul (p - 1))
      (fun r _ ↦ by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring)
      measurableSet_Ioi
  have hang_int_F : IntegrableOn (fun r ↦ r ^ (-2 : ℝ) * talentiRadialWeight n p r *
      (∑ α ∈ F, (deg α : ℝ) * ((deg α : ℝ) + (n : ℝ) - 2) * f α r ^ 2)) (Ioi 0) :=
    IntegrableOn.congr_fun (integrable_finsetSum F fun α _ ↦ hint_ang_t α)
      (fun r _ ↦ by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring)
      measurableSet_Ioi
  have hrad_sum : (p - 1) * ∑ α ∈ F, (∫ r in Ioi (0 : ℝ), talentiRadialWeight n p r * f' α r ^ 2) =
      ∫ r in Ioi (0 : ℝ), (p - 1) * talentiRadialWeight n p r * (∑ α ∈ F, f' α r ^ 2) := by
    rw [← integral_finsetSum _ fun α _ ↦ hQ_int α, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ by
      rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hang_sum : ∑ α ∈ F, ((deg α : ℝ) * ((deg α : ℝ) + (n : ℝ) - 2)) *
        (∫ r in Ioi (0 : ℝ), r ^ (-2 : ℝ) * talentiRadialWeight n p r * f α r ^ 2) =
      ∫ r in Ioi (0 : ℝ), r ^ (-2 : ℝ) * talentiRadialWeight n p r *
        (∑ α ∈ F, (deg α : ℝ) * ((deg α : ℝ) + (n : ℝ) - 2) * f α r ^ 2) := by
    rw [Finset.sum_congr rfl (fun α _ ↦ (integral_const_mul _ _).symm),
      ← integral_finsetSum _ fun α _ ↦ hint_ang_t α]
    exact setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hrad_sum, hang_sum, ← integral_add hrad_int_F hang_int_F, hstiff_polar]
  refine setIntegral_mono_on (hrad_int_F.add hang_int_F) hrhs_int measurableSet_Ioi fun r hr ↦ ?_
  have hr0 : 0 < r := hr
  have hw_nn : 0 ≤ talentiRadialWeight n p r := (talentiRadialWeight_pos hp hpn hr0).le
  have h1 := mul_le_mul_of_nonneg_left (hbessel_rad F r) (mul_nonneg hp1.le hw_nn)
  have h2 : r ^ (-2 : ℝ) * talentiRadialWeight n p r *
        (∑ α ∈ F, (deg α : ℝ) * ((deg α : ℝ) + (n : ℝ) - 2) * f α r ^ 2) ≤
      talentiRadialWeight n p r * ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        (‖gradient v (r • u.val)‖ ^ 2 - ⟪gradient v (r • u.val), u.val⟫ ^ 2)
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
    calc _ ≤ r ^ (-2 : ℝ) * talentiRadialWeight n p r * (r ^ 2 *
              ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
                (‖gradient v (r • u.val)‖ ^ 2 - ⟪gradient v (r • u.val), u.val⟫ ^ 2)
                ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) :=
            mul_le_mul_of_nonneg_left (hbessel_ang F hr0)
              (mul_nonneg (Real.rpow_nonneg hr0.le _) hw_nn)
      _ = (r ^ (-2 : ℝ) * r ^ 2) * (talentiRadialWeight n p r *
            ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
              (‖gradient v (r • u.val)‖ ^ 2 - ⟪gradient v (r • u.val), u.val⟫ ^ 2)
              ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) := by ring
      _ = _ := by rw [rpow_neg_two_mul_sq hr0, one_mul]
  linarith

private lemma mode_spectral_gap {n : ℕ} {p : ℝ} (hp : 1 < p) (hpn : p < n)
    {v : EuclideanSpace ℝ (Fin n) → ℝ} (hv_diff : ContDiff ℝ 1 v) (hv_supp : HasCompactSupport v)
    (horthAmp : ∫ y : EuclideanSpace ℝ (Fin n),
      talentiProfile p y ^ (sobolevConjugate n p - 2) * talentiAmpMode p y * v y = 0)
    (horthDil : ∫ y : EuclideanSpace ℝ (Fin n),
      talentiProfile p y ^ (sobolevConjugate n p - 2) * talentiDilMode p y * v y = 0)
    (horthTrans : ∀ i : Fin n, ∫ y : EuclideanSpace ℝ (Fin n),
      talentiProfile p y ^ (sobolevConjugate n p - 2) * talentiTransMode p i y * v y = 0)
    {d : ℕ} {P : MvPolynomial (Fin n) ℝ} (hP : P ∈ MvPolynomial.harmonicSubmodule (Fin n) ℝ d)
    (hQ_int : IntegrableOn (fun r ↦ talentiRadialWeight n p r *
      (∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ⟪gradient v (r • u.val), u.val⟫ *
        MvPolynomial.sphereEval P u ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) ^ 2)
      (Ioi 0))
    (hAng_int : 1 ≤ d → IntegrableOn (fun r ↦ r ^ (-2 : ℝ) * talentiRadialWeight n p r *
      (∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, v (r • u.val) * MvPolynomial.sphereEval P u
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) ^ 2) (Ioi 0))
    (hM_int : IntegrableOn (fun r ↦ talentiRadialMassWeight n p r *
      (∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, v (r • u.val) * MvPolynomial.sphereEval P u
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) ^ 2) (Ioi 0)) :
    let μ := (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
    let f : ℝ → ℝ := fun r ↦ ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      v (r • u.val) * MvPolynomial.sphereEval P u ∂μ
    let f' : ℝ → ℝ := fun r ↦ ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      ⟪gradient v (r • u.val), u.val⟫ * MvPolynomial.sphereEval P u ∂μ
    talentiSpectralGap n p * (∫ r in Ioi (0 : ℝ), talentiRadialMassWeight n p r * f r ^ 2) ≤
      (p - 1) * (∫ r in Ioi (0 : ℝ), talentiRadialWeight n p r * f' r ^ 2) +
        ((d : ℝ) * ((d : ℝ) + (n : ℝ) - 2)) *
          (∫ r in Ioi (0 : ℝ), r ^ (-2 : ℝ) * talentiRadialWeight n p r * f r ^ 2) := by
  intro μ f f'
  have hgrad_cont : Continuous (gradient v) := continuous_gradient_of_contDiff hv_diff
  have hf_deriv (r : ℝ) : HasDerivAt f (f' r) r :=
    MvPolynomial.hasDerivAt_sphere_integral hv_diff (MvPolynomial.sphereEval P) r
  have hf_cont : Continuous f := continuous_iff_continuousAt.mpr fun r ↦ (hf_deriv r).continuousAt
  have hf'_cont : Continuous f' :=
    MvPolynomial.continuous_integral_toSphere_of_continuous (by fun_prop)
  have hf_zero : Tendsto f atTop (𝓝 0) := by
    obtain ⟨R₀, hR₀⟩ := hv_supp.isBounded.subset_closedBall 0
    refine tendsto_const_nhds.congr'
      (Filter.eventually_of_mem (Ioi_mem_atTop (max R₀ 1)) fun r hr ↦ ?_)
    have h0 (u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) : v (r • u.val) = 0 := by
      by_contra hne
      have hm := mem_closedBall_zero_iff.mp (hR₀ (subset_tsupport _ hne))
      rw [norm_smul_sphere (lt_trans (by positivity : (0 : ℝ) < max R₀ 1) hr).le u] at hm
      linarith [le_max_left R₀ 1, mem_Ioi.mp hr]
    simp [f, h0]
  have hM_nn : 0 ≤ ∫ r in Ioi (0 : ℝ), talentiRadialMassWeight n p r * f r ^ 2 :=
    setIntegral_nonneg measurableSet_Ioi fun r hr ↦
      mul_nonneg (talentiRadialMassWeight_pos hp hpn hr).le (sq_nonneg _)
  match d with
  | 0 =>
    have hf_bdd : ∃ C : ℝ, ∀ r ∈ Ioo (0 : ℝ) 1, |f r| ≤ C := by
      obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
        hf_cont.continuousOn
      exact ⟨C, fun r hr ↦ by simpa [Real.norm_eq_abs] using hC r ⟨hr.1.le, hr.2.le⟩⟩
    have h0 := mode_zero_orth_of_radial hp hpn hv_diff.continuous hv_supp
      (contDiff_talentiProfile (n := n) hp).continuous
      (fun hr u ↦ by rw [talentiProfile_eq_talentiRadial, norm_smul_sphere hr.le u]) hP horthAmp
    have hdil := mode_zero_orth_of_radial hp hpn hv_diff.continuous hv_supp
      (continuous_talentiDilMode hp) (fun hr u ↦ talentiDilMode_smul_sphere p hr u) hP horthDil
    have hle : talentiSpectralGap n p ≤ talentiRadialGapZero n p := min_le_left _ _
    simpa using (mul_le_mul_of_nonneg_right hle hM_nn).trans <|
      talenti_radial_sector_zero_gap hp hpn (fun r _ ↦ hf_deriv r)
        hf'_cont.continuousOn hf_bdd hf_zero hQ_int hM_int h0 hdil
  | 1 =>
    have hcoeff : ((1 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) + (n : ℝ) - 2) = (n : ℝ) - 1 := by
      push_cast; ring
    rw [hcoeff]
    exact (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) hM_nn).trans <|
      talenti_radial_sector_one_gap hp hpn (fun r _ ↦ hf_deriv r) hf'_cont.continuousOn hf_zero
        hQ_int (hAng_int le_rfl) hM_int (mode_one_orth hp hpn hv_diff hv_supp hP horthTrans)
  | k + 2 =>
    exact (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) hM_nn).trans <|
      talenti_radial_sector_ge_two_gap hp hpn (by omega : 2 ≤ k + 2)
        (fun r _ ↦ hf_deriv r) hf'_cont.continuousOn hf_zero hQ_int (hAng_int (by omega)) hM_int

/-- **Full `n`-dimensional strict spectral gap (`1 < p < n`)**: for any `v ∈ C_c^1(ℝ^n)` with
integrable weighted gradient energy `∫ |V'(‖y‖)|^{p-2} ‖∇v(y)‖² < ∞` that is orthogonal in
`L²(V^{p* - 2})` to the `(n + 2)`-dimensional Talenti tangent space
`{talentiAmpMode, talentiDilMode, talentiTransMode i}`,
`talentiSpectralGap n p * talentiLinMass n p v ≤ talentiLinStiffness n p (gradient v)`. -/
theorem talenti_spectral_gap_of_compactSupport_contDiff {n : ℕ} {p : ℝ} (hp : 1 < p) (hpn : p < n)
    {v : EuclideanSpace ℝ (Fin n) → ℝ} (hv_diff : ContDiff ℝ 1 v) (hv_supp : HasCompactSupport v)
    (hv_int : Integrable fun y : EuclideanSpace ℝ (Fin n) ↦
      |talentiRadialDeriv n p ‖y‖| ^ (p - 2) * ‖gradient v y‖ ^ 2)
    (horthAmp : ∫ y : EuclideanSpace ℝ (Fin n),
      talentiProfile p y ^ (sobolevConjugate n p - 2) * talentiAmpMode p y * v y = 0)
    (horthDil : ∫ y : EuclideanSpace ℝ (Fin n),
      talentiProfile p y ^ (sobolevConjugate n p - 2) * talentiDilMode p y * v y = 0)
    (horthTrans : ∀ i : Fin n, ∫ y : EuclideanSpace ℝ (Fin n),
      talentiProfile p y ^ (sobolevConjugate n p - 2) * talentiTransMode p i y * v y = 0) :
    talentiSpectralGap n p * talentiLinMass n p v ≤ talentiLinStiffness n p (gradient v) := by
  classical
  have hn1 : 1 ≤ n := by exact_mod_cast (by linarith : (0 : ℝ) < n)
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  set μ := (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
  set b := MvPolynomial.sphericalHarmonicToSphereHilbertBasis (σ := Fin n)
  have hrep : ∀ α : Σ d : ℕ, Fin (Module.finrank ℝ
      (MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin n) d)),
      ∃ P ∈ MvPolynomial.harmonicSubmodule (Fin n) ℝ α.1,
        ContinuousMap.toLp 2 μ ℝ (MvPolynomial.sphereEval P) = b α := fun α ↦ by
    obtain ⟨Y, hY, hYeq⟩ := MvPolynomial.mem_sphericalHarmonicToSphereLpSubmodule_iff.mp
      (MvPolynomial.sphericalHarmonicToSphereHilbertBasis_mem α)
    obtain ⟨P, hP, rfl⟩ := MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mp hY
    exact ⟨P, hP, hYeq⟩
  choose P hP_mem hP_toLp using hrep
  have hP_grad_orth : ∀ α β, ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        ⟪MvPolynomial.sphereGrad α.1 (P α) u, MvPolynomial.sphereGrad β.1 (P β) u⟫ ∂μ =
      if α = β then (α.1 : ℝ) * ((α.1 : ℝ) + (n : ℝ) - 2) else 0 := fun α β ↦ by
    by_cases hdeg : α.1 = β.1
    · have hβ' : P β ∈ MvPolynomial.harmonicSubmodule (Fin n) ℝ α.1 := hdeg ▸ hP_mem β
      have hgrad_eq : MvPolynomial.sphereGrad β.1 (P β) = MvPolynomial.sphereGrad α.1 (P β) := by
        rw [hdeg]
      rw [hgrad_eq, MvPolynomial.integral_inner_sphereGrad_toSphere (hP_mem α) hβ',
        Fintype.card_fin, ← inner_toLp_toSphere, hP_toLp α, hP_toLp β]
      by_cases hαβ : α = β
      · subst hαβ; simp [b.orthonormal.1 α]
      · simp [hαβ, b.orthonormal.2 hαβ]
    · rw [ite_eq_right fun h ↦ hdeg (congrArg Sigma.fst h)]
      exact MvPolynomial.integral_inner_sphereGrad_toSphere_eq_zero_of_ne (hP_mem α) (hP_mem β) hdeg
  have hv_cont : Continuous v := hv_diff.continuous
  have hgrad_cont : Continuous (gradient v) := continuous_gradient_of_contDiff hv_diff
  let f := fun α (r : ℝ) ↦ ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
    v (r • u.val) * MvPolynomial.sphereEval (P α) u ∂μ
  let f' := fun α (r : ℝ) ↦ ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
    ⟪gradient v (r • u.val), u.val⟫ * MvPolynomial.sphereEval (P α) u ∂μ
  have hf_cont (α) : Continuous (f α) :=
    MvPolynomial.continuous_integral_toSphere_of_continuous (by fun_prop)
  have hf'_cont (α) : Continuous (f' α) :=
    MvPolynomial.continuous_integral_toSphere_of_continuous (by fun_prop)
  have hparseval (r : ℝ) : HasSum (fun α ↦ f α r ^ 2)
      (∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, v (r • u.val) ^ 2 ∂μ) :=
    hasSum_sq_integral_toSphere hP_toLp ⟨fun u ↦ v (r • u.val), by fun_prop⟩
  have hbessel_rad (F : Finset _) (r : ℝ) : ∑ α ∈ F, f' α r ^ 2 ≤
      ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ⟪gradient v (r • u.val), u.val⟫ ^ 2 ∂μ := by
    have hhs := hasSum_sq_integral_toSphere hP_toLp
      ⟨fun u ↦ ⟪gradient v (r • u.val), u.val⟫, by fun_prop⟩
    exact (hhs.summable.sum_le_tsum F fun _ _ ↦ sq_nonneg _).trans_eq hhs.tsum_eq
  have hbessel_ang (F : Finset _) {r : ℝ} (hr : 0 < r) :=
    bessel_angular_toSphere (deg := Sigma.fst) hP_mem hP_grad_orth hv_diff F hr
  obtain ⟨hQ_int, hAng_int, hM_int⟩ := mode_integrability (deg := Sigma.fst) (f := f) (f' := f')
    hp hpn hv_diff hv_supp hv_int hf_cont hf'_cont hparseval
    (fun α r ↦ by simpa only [Finset.sum_singleton] using hbessel_rad {α} r)
    (fun α {r} hr ↦ by simpa only [Finset.sum_singleton] using hbessel_ang {α} hr)
  have hmode_gap (α) := mode_spectral_gap hp hpn hv_diff hv_supp horthAmp horthDil horthTrans
    (hP_mem α) (hQ_int α) (hAng_int α) (hM_int α)
  have hfin_bound (F : Finset _) :=
    finite_sum_spectral_bound (deg := Sigma.fst) (f := f) (f' := f') hp hpn hv_diff hv_int
      hQ_int hAng_int hbessel_rad hbessel_ang hmode_gap F
  have hΛ_pos : 0 < talentiSpectralGap n p := talentiSpectralGap_pos hp hpn
  have hterm_nn (α) : 0 ≤ ∫ r in Ioi (0 : ℝ), talentiRadialMassWeight n p r * f α r ^ 2 :=
    setIntegral_nonneg measurableSet_Ioi fun r hr ↦
      mul_nonneg (talentiRadialMassWeight_pos hp hpn hr).le (sq_nonneg _)
  have hsummable : Summable (fun α ↦ ∫ r in Ioi (0 : ℝ),
      talentiRadialMassWeight n p r * f α r ^ 2) :=
    summable_of_sum_le hterm_nn fun F ↦ by
      calc ∑ α ∈ F, ∫ r in Ioi (0 : ℝ), talentiRadialMassWeight n p r * f α r ^ 2
          = (talentiSpectralGap n p)⁻¹ * (talentiSpectralGap n p *
              ∑ α ∈ F, ∫ r in Ioi (0 : ℝ), talentiRadialMassWeight n p r * f α r ^ 2) := by
            field_simp [hΛ_pos.ne']
        _ ≤ (talentiSpectralGap n p)⁻¹ * talentiLinStiffness n p (gradient v) :=
            mul_le_mul_of_nonneg_left (hfin_bound F) (inv_nonneg.mpr hΛ_pos.le)
  have htsum_eq := tsum_mode_mass_eq hp hpn hv_cont hv_supp hf_cont hparseval hM_int hsummable
  have htsum_le : ∑' α, (talentiSpectralGap n p *
      ∫ r in Ioi (0 : ℝ), talentiRadialMassWeight n p r * f α r ^ 2) ≤
      talentiLinStiffness n p (gradient v) :=
    Real.tsum_le_of_sum_le (fun α ↦ mul_nonneg hΛ_pos.le (hterm_nn α)) fun F ↦ by
      rw [← Finset.mul_sum]; exact hfin_bound F
  rw [tsum_mul_left, htsum_eq] at htsum_le; exact htsum_le

/-- For `2 ≤ p < n`, `|V'(‖y‖)|^{p-2} ‖∇v(y)‖²` is automatically integrable for every
`v ∈ C_c^1(ℝ^n)`. -/
theorem integrable_abs_talentiRadialDeriv_rpow_mul_norm_gradient_sq_of_two_le
    {n : ℕ} {p : ℝ} (hp2 : 2 ≤ p) (hpn : p < n)
    {v : EuclideanSpace ℝ (Fin n) → ℝ} (hv_diff : ContDiff ℝ 1 v) (hv_supp : HasCompactSupport v) :
    Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
      |talentiRadialDeriv n p ‖y‖| ^ (p - 2) * ‖gradient v y‖ ^ 2) := by
  have hp : 1 < p := by linarith
  have hV'cont : Continuous (fun y : EuclideanSpace ℝ (Fin n) ↦
      |talentiRadialDeriv n p ‖y‖| ^ (p - 2)) := by
    have h1 : Continuous (fun y : EuclideanSpace ℝ (Fin n) ↦ |talentiRadialDeriv n p ‖y‖|) :=
      (funext fun y ↦ (norm_gradient_talentiProfile hp hpn y).symm) ▸
        (continuous_gradient_of_contDiff (contDiff_talentiProfile (n := n) hp)).norm
    exact h1.rpow_const fun _ ↦ Or.inr (sub_nonneg.mpr hp2)
  have hgrad_cont : Continuous (gradient v) := continuous_gradient_of_contDiff hv_diff
  have hgrad_supp : HasCompactSupport (gradient v) :=
    HasCompactSupport.of_support_subset_isCompact hv_supp fun y hy ↦ by
      by_contra hnot
      have heq : v =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) :=
        Filter.eventually_of_mem ((isClosed_tsupport v).isOpen_compl.mem_nhds hnot)
          fun z hz ↦ image_eq_zero_of_notMem_tsupport hz
      exact hy (by simp [gradient, heq.fderiv_eq])
  exact Continuous.integrable_of_hasCompactSupport (by fun_prop)
    (HasCompactSupport.of_support_subset_isCompact hgrad_supp fun y hy ↦ by
      by_contra hnot; exact hy (by simp [image_eq_zero_of_notMem_tsupport hnot]))

/-- **Full `n`-dimensional strict spectral gap (`2 ≤ p < n`)** without an extra integrability
hypothesis: holds for every `v ∈ C_c^1(ℝ^n)` orthogonal to the `(n + 2)` Talenti tangent modes. -/
theorem talenti_spectral_gap_of_compactSupport_contDiff_of_two_le
    {n : ℕ} {p : ℝ} (hp2 : 2 ≤ p) (hpn : p < n)
    {v : EuclideanSpace ℝ (Fin n) → ℝ} (hv_diff : ContDiff ℝ 1 v) (hv_supp : HasCompactSupport v)
    (horthAmp : ∫ y : EuclideanSpace ℝ (Fin n),
      talentiProfile p y ^ (sobolevConjugate n p - 2) * talentiAmpMode p y * v y = 0)
    (horthDil : ∫ y : EuclideanSpace ℝ (Fin n),
      talentiProfile p y ^ (sobolevConjugate n p - 2) * talentiDilMode p y * v y = 0)
    (horthTrans : ∀ i : Fin n, ∫ y : EuclideanSpace ℝ (Fin n),
      talentiProfile p y ^ (sobolevConjugate n p - 2) * talentiTransMode p i y * v y = 0) :
    talentiSpectralGap n p * talentiLinMass n p v ≤ talentiLinStiffness n p (gradient v) :=
  talenti_spectral_gap_of_compactSupport_contDiff (by linarith) hpn hv_diff hv_supp
    (integrable_abs_talentiRadialDeriv_rpow_mul_norm_gradient_sq_of_two_le hp2 hpn hv_diff hv_supp)
    horthAmp horthDil horthTrans

/-- **Second-variation form of the full `n`-dimensional strict spectral gap (`1 < p < n`)**:
`(p / 2) * talentiSpectralGap n p * talentiLinMass n p v ≤ ∫ PDE.pLaplaceSecondVar p (∇V) (∇v)`. -/
theorem talenti_secondVar_spectral_gap_of_compactSupport_contDiff
    {n : ℕ} {p : ℝ} (hp : 1 < p) (hpn : p < n)
    {v : EuclideanSpace ℝ (Fin n) → ℝ} (hv_diff : ContDiff ℝ 1 v) (hv_supp : HasCompactSupport v)
    (hv_int : Integrable fun y : EuclideanSpace ℝ (Fin n) ↦
      |talentiRadialDeriv n p ‖y‖| ^ (p - 2) * ‖gradient v y‖ ^ 2)
    (horthAmp : ∫ y : EuclideanSpace ℝ (Fin n),
      talentiProfile p y ^ (sobolevConjugate n p - 2) * talentiAmpMode p y * v y = 0)
    (horthDil : ∫ y : EuclideanSpace ℝ (Fin n),
      talentiProfile p y ^ (sobolevConjugate n p - 2) * talentiDilMode p y * v y = 0)
    (horthTrans : ∀ i : Fin n, ∫ y : EuclideanSpace ℝ (Fin n),
      talentiProfile p y ^ (sobolevConjugate n p - 2) * talentiTransMode p i y * v y = 0) :
    (p / 2) * talentiSpectralGap n p * talentiLinMass n p v ≤
      ∫ y : EuclideanSpace ℝ (Fin n),
        PDE.pLaplaceSecondVar p (gradient (talentiProfile p) y) (gradient v y) := by
  rw [integral_pLaplaceSecondVar_gradient_talentiProfile hp hpn (gradient v), mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (talenti_spectral_gap_of_compactSupport_contDiff hp hpn hv_diff hv_supp hv_int
      horthAmp horthDil horthTrans) (by linarith)

/-- **Second-variation form of the full `n`-dimensional strict spectral gap (`2 ≤ p < n`)**
without an extra integrability hypothesis. -/
theorem talenti_secondVar_spectral_gap_of_compactSupport_contDiff_of_two_le
    {n : ℕ} {p : ℝ} (hp2 : 2 ≤ p) (hpn : p < n)
    {v : EuclideanSpace ℝ (Fin n) → ℝ} (hv_diff : ContDiff ℝ 1 v) (hv_supp : HasCompactSupport v)
    (horthAmp : ∫ y : EuclideanSpace ℝ (Fin n),
      talentiProfile p y ^ (sobolevConjugate n p - 2) * talentiAmpMode p y * v y = 0)
    (horthDil : ∫ y : EuclideanSpace ℝ (Fin n),
      talentiProfile p y ^ (sobolevConjugate n p - 2) * talentiDilMode p y * v y = 0)
    (horthTrans : ∀ i : Fin n, ∫ y : EuclideanSpace ℝ (Fin n),
      talentiProfile p y ^ (sobolevConjugate n p - 2) * talentiTransMode p i y * v y = 0) :
    (p / 2) * talentiSpectralGap n p * talentiLinMass n p v ≤
      ∫ y : EuclideanSpace ℝ (Fin n),
        PDE.pLaplaceSecondVar p (gradient (talentiProfile p) y) (gradient v y) :=
  talenti_secondVar_spectral_gap_of_compactSupport_contDiff (by linarith) hpn hv_diff hv_supp
    (integrable_abs_talentiRadialDeriv_rpow_mul_norm_gradient_sq_of_two_le hp2 hpn hv_diff hv_supp)
    horthAmp horthDil horthTrans

/-- Non-vacuity witness: in dimension `n = 3` and exponent `p = 2` (`p* = 6`),
`5 < talentiSpectralGap 3 2`. -/
theorem five_lt_talentiSpectralGap_three_two : (5 : ℝ) < talentiSpectralGap 3 2 := by
  have h := sobolevConjugate_sub_one_lt_talentiSpectralGap (n := 3) (p := 2)
    (by norm_num) (by norm_num)
  have h6 : sobolevConjugate 3 2 = 6 := by rw [sobolevConjugate_def]; norm_num
  linarith

end FullSpectralGap

end TauCeti
