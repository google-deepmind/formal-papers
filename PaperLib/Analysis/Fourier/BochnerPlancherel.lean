module

public import TauCeti.Analysis.Fourier.LpSpace

/-!
# Hilbert-Space-Valued Bochner–Plancherel Theorem

On a finite-dimensional real inner product space $E$ of dimension $d = \dim_{\mathbb{R}} E$ and a
complex Hilbert space $H$, the unitary angular-frequency Bochner–Fourier transform is defined on
$L^1(E; H)$ by
$$(\mathcal{F}_B f)(\xi) = (2\pi)^{-d/2} \int_E e^{-i\langle x, \xi\rangle} f(x)\,\mathrm{d}x.$$

This module builds directly on Mathlib's `MeasureTheory.Lp.fourierTransformₗᵢ` and TauCeti's
$L^1 \cap L^2$ agreement (`MeasureTheory.Integrable.coeFn_fourier_toLp`), conjugating by the
unitary $L^2$ dilation `MeasureTheory.Lp.dilateLinearIsometryEquiv` to construct the unitary
Bochner–Plancherel equivalence `MeasureTheory.Lp.bochnerPlancherelEquiv E H`. We establish the
reflection-inversion law $\mathcal{F}_B^{-1} = R \circ \mathcal{F}_B$, $L^1 \cap L^2$ agreement for
both forward and inverse transforms, the $L^2$ Plancherel norm and Parseval inner-product integral
identities, uniqueness of the continuous extension from $L^1 \cap L^2$, specializations to
$\mathbb{R}^d$ and $\mathbb{R}$, an explicit Gaussian fixed-point witness on every nontrivial
complex Hilbert space $H$, and an $L^1 \setminus L^2$ sharpness witness.

## Main declarations

* `MeasureTheory.bochnerFourier`, `MeasureTheory.bochnerFourierInv`: pointwise angular-frequency
  forward and inverse Bochner–Fourier integrals for functions $E \to H$.
* `MeasureTheory.Lp.dilateLinearIsometryEquiv`,
  `MeasureTheory.Lp.dilateLinearIsometryEquiv_one`,
  `MeasureTheory.Lp.dilateLinearIsometryEquiv_trans`: unitary $L^2$ dilation
  $(D_c g)(\xi) = |c|^{d/2} g(c\xi)$ for $c \ne 0$, together with identity and composition laws.
* `MeasureTheory.Lp.bochnerPlancherelEquiv`: the unitary Bochner–Plancherel isometry equivalence
  `Lp H 2 volume ≃ₗᵢ[ℂ] Lp H 2 volume`.
* `MeasureTheory.Lp.bochnerPlancherelEquiv_symm_eq`: reflection-inversion identity
  $\mathcal{F}_B^{-1} = D_{-1} \circ \mathcal{F}_B$.
* `MeasureTheory.Integrable.coeFn_bochnerPlancherelEquiv_toLp`,
  `MeasureTheory.Integrable.coeFn_bochnerPlancherelEquiv_symm_toLp`: almost-everywhere agreement of
  the $L^2$ Bochner–Plancherel operator and its inverse with `bochnerFourier` and
  `bochnerFourierInv` on $L^1(E; H) \cap L^2(E; H)$.
* `MeasureTheory.Integrable.memLp_bochnerFourier_two`,
  `MeasureTheory.Integrable.eLpNorm_bochnerFourier_two_eq`,
  `MeasureTheory.Integrable.integral_norm_sq_bochnerFourier_eq`,
  `MeasureTheory.Integrable.integral_inner_bochnerFourier_eq`: $L^2$ membership, Plancherel norm
  identity, and Parseval inner-product identity on $L^1 \cap L^2$.
* `MeasureTheory.Lp.existsUnique_linearIsometry_bochnerFourier`: existence and uniqueness of the
  unitary $L^2$ extension of `bochnerFourier`.
* `MeasureTheory.Lp.bochnerPlancherelEquivEuclideanSpace`,
  `MeasureTheory.Lp.bochnerPlancherelEquivReal`: specializations to $\mathbb{R}^d$ and
  $\mathbb{R}$.
* `MeasureTheory.bochnerFourier_gaussian_real`,
  `MeasureTheory.Lp.exists_nonzero_fixed_point_bochnerPlancherelEquiv_real`,
  `MeasureTheory.exists_integrable_not_memLp_two`: nontrivial Gaussian fixed-point witness and
  $L^1 \setminus L^2$ sharpness witness.
-/

public section
noncomputable section

open MeasureTheory Real Set Filter
open scoped ENNReal FourierTransform InnerProductSpace

namespace MeasureTheory

section PointwiseTransform

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- The unitary angular-frequency Bochner–Fourier integral on a finite-dimensional real inner
product space `E` valued in a complex normed space `H`:
`bochnerFourier f ξ = (2π)^{-d/2} • ∫ x, exp (-i ⟪x, ξ⟫) • f x`. -/
@[expose]
def bochnerFourier (f : E → H) (ξ : E) : H :=
  ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) : ℝ) •
    ∫ x : E, Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) • f x

/-- Definitional unfolding of `bochnerFourier`. -/
theorem bochnerFourier_def (f : E → H) (ξ : E) :
    bochnerFourier f ξ =
      ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) : ℝ) •
        ∫ x : E, Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) • f x :=
  rfl

/-- Evaluation formula for `bochnerFourier`. -/
@[simp, grind =]
theorem bochnerFourier_apply (f : E → H) (ξ : E) :
    bochnerFourier f ξ =
      ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) : ℝ) •
        ∫ x : E, Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) • f x :=
  rfl

/-- The unitary angular-frequency inverse Bochner–Fourier integral:
`bochnerFourierInv f ξ = (2π)^{-d/2} • ∫ x, exp (i ⟪x, ξ⟫) • f x`. -/
@[expose]
def bochnerFourierInv (f : E → H) (ξ : E) : H :=
  ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) : ℝ) •
    ∫ x : E, Complex.exp ((⟪x, ξ⟫_ℝ : ℂ) * Complex.I) • f x

/-- Definitional unfolding of `bochnerFourierInv`. -/
theorem bochnerFourierInv_def (f : E → H) (ξ : E) :
    bochnerFourierInv f ξ =
      ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) : ℝ) •
        ∫ x : E, Complex.exp ((⟪x, ξ⟫_ℝ : ℂ) * Complex.I) • f x :=
  rfl

/-- Evaluation formula for `bochnerFourierInv`. -/
@[simp, grind =]
theorem bochnerFourierInv_apply (f : E → H) (ξ : E) :
    bochnerFourierInv f ξ =
      ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) : ℝ) •
        ∫ x : E, Complex.exp ((⟪x, ξ⟫_ℝ : ℂ) * Complex.I) • f x :=
  rfl

/-- `bochnerFourier` sends the zero function to zero. -/
theorem bochnerFourier_zero (ξ : E) : bochnerFourier (0 : E → H) ξ = 0 := by
  simp [bochnerFourier]

/-- `bochnerFourierInv` sends the zero function to zero. -/
theorem bochnerFourierInv_zero (ξ : E) : bochnerFourierInv (0 : E → H) ξ = 0 := by
  simp [bochnerFourierInv]

/-- Pointwise reflection symmetry: `bochnerFourierInv f ξ = bochnerFourier f (-ξ)`. -/
theorem bochnerFourierInv_eq_bochnerFourier_neg (f : E → H) (ξ : E) :
    bochnerFourierInv f ξ = bochnerFourier f (-ξ) := by
  rw [bochnerFourierInv_def, bochnerFourier_def]
  congr 1
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  simp [inner_neg_right]

/-- Exact rescaling relation between `bochnerFourier` and Mathlib's `𝓕` (`Real.fourierIntegral`):
`bochnerFourier f ξ = (2π)^{-d/2} • 𝓕 f ((2π)⁻¹ • ξ)`. -/
theorem bochnerFourier_eq_smul_fourier (f : E → H) (ξ : E) :
    bochnerFourier f ξ =
      ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) : ℝ) •
        (𝓕 f ((2 * Real.pi)⁻¹ • ξ)) := by
  rw [bochnerFourier_def, Real.fourier_eq']
  congr 1
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  congr 2
  have hinner : ⟪x, (2 * Real.pi)⁻¹ • ξ⟫_ℝ = (2 * Real.pi)⁻¹ * ⟪x, ξ⟫_ℝ :=
    real_inner_smul_right x ξ (2 * Real.pi)⁻¹
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  rw [hinner]
  push_cast
  field_simp [show (2 : ℂ) * (Real.pi : ℂ) ≠ 0 by exact_mod_cast hpi]

/-- Exact rescaling relation between `bochnerFourierInv` and Mathlib's `𝓕⁻`:
`bochnerFourierInv f ξ = (2π)^{-d/2} • 𝓕⁻ f ((2π)⁻¹ • ξ)`. -/
theorem bochnerFourierInv_eq_smul_fourierInv (f : E → H) (ξ : E) :
    bochnerFourierInv f ξ =
      ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) : ℝ) •
        (𝓕⁻ f ((2 * Real.pi)⁻¹ • ξ)) := by
  rw [bochnerFourierInv_def, Real.fourierInv_eq']
  congr 1
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  congr 2
  have hinner : ⟪x, (2 * Real.pi)⁻¹ • ξ⟫_ℝ = (2 * Real.pi)⁻¹ * ⟪x, ξ⟫_ℝ :=
    real_inner_smul_right x ξ (2 * Real.pi)⁻¹
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  rw [hinner]
  push_cast
  field_simp [show (2 : ℂ) * (Real.pi : ℂ) ≠ 0 by exact_mod_cast hpi]

end PointwiseTransform

section DilationReal

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

omit [NormedSpace ℝ H] in
/-- Auxiliary scaling formula for the `eLpNorm` of a dilated function on a finite-dimensional real
inner product space with Lebesgue measure. -/
theorem eLpNorm_comp_smul_two {g : E → H} (hg : AEStronglyMeasurable g volume)
    {c : ℝ} (hc : c ≠ 0) :
    eLpNorm (fun x : E ↦ g (c • x)) 2 (volume : Measure E) =
      ENNReal.ofReal (|c| ^ (-(Module.finrank ℝ E : ℝ) / 2)) * eLpNorm g 2 volume := by
  have hmeas_smul : Measurable (fun x : E ↦ c • x) := measurable_const_smul c
  have hqmp : QuasiMeasurePreserving (fun x : E ↦ c • x) volume volume :=
    Measure.quasiMeasurePreserving_smul volume hc
  have hcomp_meas : AEStronglyMeasurable (fun x : E ↦ g (c • x)) volume :=
    hg.comp_quasiMeasurePreserving hqmp
  rw [eLpNorm_eq_eLpNorm' (by norm_num) ENNReal.ofNat_ne_top hcomp_meas,
    eLpNorm_eq_eLpNorm' (by norm_num) ENNReal.ofNat_ne_top hg,
    eLpNorm', eLpNorm']
  simp only [ENNReal.toReal_ofNat]
  have hlint : ∫⁻ x : E, ‖g (c • x)‖ₑ ^ (2 : ℝ) ∂volume =
      ENNReal.ofReal |c ^ Module.finrank ℝ E|⁻¹ * ∫⁻ y : E, ‖g y‖ₑ ^ (2 : ℝ) ∂volume := by
    have hmap : ∫⁻ y : E, ‖g y‖ₑ ^ (2 : ℝ) ∂(Measure.map (fun x : E ↦ c • x) volume) =
        ∫⁻ x : E, ‖g (c • x)‖ₑ ^ (2 : ℝ) ∂volume := by
      refine lintegral_map' ?_ hmeas_smul.aemeasurable
      exact (hg.eNorm.pow_const (2 : ℝ)).mono_ac (by
        rw [Measure.map_addHaar_smul volume hc]
        exact Measure.smul_absolutelyContinuous)
    rw [← hmap, Measure.map_addHaar_smul volume hc, lintegral_smul_measure, smul_eq_mul]
    congr 1
    rw [abs_inv]
  rw [hlint, ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
  congr 1
  rw [ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.mpr (abs_nonneg _)) (by positivity)]
  congr 1
  have habs : 0 < |c| := abs_pos.mpr hc
  rw [abs_pow, ← Real.rpow_natCast |c|, ← Real.rpow_neg habs.le, ← Real.rpow_mul habs.le]
  congr 1
  ring

/-- The unitary $L^2$ dilation `(c • ·)` preserves `eLpNorm · 2 volume` when scaled by
`|c| ^ (finrank ℝ E / 2)`. -/
theorem eLpNorm_unitaryDilate_two {g : E → H} (hg : AEStronglyMeasurable g volume)
    {c : ℝ} (hc : c ≠ 0) :
    eLpNorm (fun x : E ↦ (|c| ^ ((Module.finrank ℝ E : ℝ) / 2) : ℝ) • g (c • x)) 2
        (volume : Measure E) =
      eLpNorm g 2 volume := by
  have hscale : (fun x : E ↦ (|c| ^ ((Module.finrank ℝ E : ℝ) / 2) : ℝ) • g (c • x)) =
      (|c| ^ ((Module.finrank ℝ E : ℝ) / 2) : ℝ) • (fun x : E ↦ g (c • x)) := rfl
  rw [hscale, eLpNorm_const_smul, eLpNorm_comp_smul_two hg hc, ← mul_assoc]
  have habs : 0 < |c| := abs_pos.mpr hc
  have hpos : 0 < |c| ^ ((Module.finrank ℝ E : ℝ) / 2) := Real.rpow_pos_of_pos habs _
  have hen : ‖(|c| ^ ((Module.finrank ℝ E : ℝ) / 2) : ℝ)‖ₑ =
      ENNReal.ofReal (|c| ^ ((Module.finrank ℝ E : ℝ) / 2)) := by
    rw [Real.eNorm_eq_ofReal hpos.le]
  rw [hen, ← ENNReal.ofReal_mul hpos.le, ← Real.rpow_add habs]
  have hzero : (Module.finrank ℝ E : ℝ) / 2 + -(Module.finrank ℝ E : ℝ) / 2 = 0 := by ring
  rw [hzero, Real.rpow_zero, ENNReal.ofReal_one, one_mul]

/-- The unitary $L^2$ dilation preserves `MemLp _ 2 volume`. -/
theorem MemLp.unitaryDilate {g : E → H} (hg : MemLp g 2 volume) {c : ℝ} (hc : c ≠ 0) :
    MemLp (fun x : E ↦ (|c| ^ ((Module.finrank ℝ E : ℝ) / 2) : ℝ) • g (c • x)) 2 volume := by
  rw [memLp_iff_eLpNorm_of_ne_zero (by norm_num),
    eLpNorm_unitaryDilate_two hg.aestronglyMeasurable hc]
  exact hg.eLpNorm_lt_top

end DilationReal

section DilationOperator

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup H] [NormedSpace ℂ H]

namespace Lp

variable (E H) in
/-- Auxiliary linear isometry for unitary $L^2$ dilation `g ↦ |c|^{d/2} • (g ∘ (c • ·))`. -/
private def dilateLinearIsometry (c : ℝ) (hc : c ≠ 0) :
    Lp (α := E) H 2 volume →ₗᵢ[ℂ] Lp (α := E) H 2 volume where
  toFun g := ((Lp.memLp g).unitaryDilate hc).toLp
    (fun x : E ↦ (|c| ^ ((Module.finrank ℝ E : ℝ) / 2) : ℝ) • g (c • x))
  map_add' f g := by
    apply Lp.ext_iff.mpr
    have hqmp : QuasiMeasurePreserving (fun x : E ↦ c • x) volume volume :=
      Measure.quasiMeasurePreserving_smul volume hc
    have hfg : (⇑(f + g) : E → H) =ᵐ[volume] fun x ↦ f x + g x := Lp.coeFn_add f g
    have hfg_c := hqmp.ae_eq_comp hfg
    have h1 := ((Lp.memLp (f + g)).unitaryDilate hc).coeFn_toLp
    have h2 := Lp.coeFn_add
      (((Lp.memLp f).unitaryDilate hc).toLp
        (fun x : E ↦ (|c| ^ ((Module.finrank ℝ E : ℝ) / 2) : ℝ) • f (c • x)))
      (((Lp.memLp g).unitaryDilate hc).toLp
        (fun x : E ↦ (|c| ^ ((Module.finrank ℝ E : ℝ) / 2) : ℝ) • g (c • x)))
    have h3 := ((Lp.memLp f).unitaryDilate hc).coeFn_toLp
    have h4 := ((Lp.memLp g).unitaryDilate hc).coeFn_toLp
    filter_upwards [h1, h2, h3, h4, hfg_c] with x hx1 hx2 hx3 hx4 hx5
    dsimp only [Function.comp_apply] at hx5
    rw [hx1, hx2, Pi.add_apply, hx3, hx4, hx5, smul_add]
  map_smul' a g := by
    apply Lp.ext_iff.mpr
    have hqmp : QuasiMeasurePreserving (fun x : E ↦ c • x) volume volume :=
      Measure.quasiMeasurePreserving_smul volume hc
    have hag : (⇑(a • g) : E → H) =ᵐ[volume] fun x ↦ a • g x := Lp.coeFn_smul a g
    have hag_c := hqmp.ae_eq_comp hag
    have h1 := ((Lp.memLp (a • g)).unitaryDilate hc).coeFn_toLp
    have h2 := Lp.coeFn_smul a
      (((Lp.memLp g).unitaryDilate hc).toLp
        (fun x : E ↦ (|c| ^ ((Module.finrank ℝ E : ℝ) / 2) : ℝ) • g (c • x)))
    have h3 := ((Lp.memLp g).unitaryDilate hc).coeFn_toLp
    filter_upwards [h1, h2, h3, hag_c] with x hx1 hx2 hx3 hx4
    dsimp only [Function.comp_apply] at hx4
    rw [RingHom.id_apply, hx1, hx2, Pi.smul_apply, hx3, hx4, smul_comm]
  norm_map' g := by
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [Lp.norm_def, Lp.norm_def,
      eLpNorm_congr_ae (((Lp.memLp g).unitaryDilate hc).coeFn_toLp),
      eLpNorm_unitaryDilate_two (Lp.aestronglyMeasurable g) hc]

/-- Almost-everywhere formula for `dilateLinearIsometry`. -/
private theorem coeFn_dilateLinearIsometry (c : ℝ) (hc : c ≠ 0) (g : Lp (α := E) H 2 volume) :
    (⇑(dilateLinearIsometry E H c hc g) : E → H) =ᵐ[volume]
      fun x : E ↦ (|c| ^ ((Module.finrank ℝ E : ℝ) / 2) : ℝ) • g (c • x) :=
  ((Lp.memLp g).unitaryDilate hc).coeFn_toLp

/-- Composition law for `dilateLinearIsometry` with `c` and `c⁻¹` is the identity. -/
private theorem dilateLinearIsometry_inv_comp (c : ℝ) (hc : c ≠ 0) (g : Lp (α := E) H 2 volume) :
    dilateLinearIsometry E H c⁻¹ (inv_ne_zero hc) (dilateLinearIsometry E H c hc g) = g := by
  apply Lp.ext_iff.mpr
  have hqmp : QuasiMeasurePreserving (fun x : E ↦ c⁻¹ • x) volume volume :=
    Measure.quasiMeasurePreserving_smul volume (inv_ne_zero hc)
  have h1 := coeFn_dilateLinearIsometry c⁻¹ (inv_ne_zero hc) (dilateLinearIsometry E H c hc g)
  have h2 := hqmp.ae_eq_comp (coeFn_dilateLinearIsometry c hc g)
  filter_upwards [h1, h2] with x hx1 hx2
  dsimp only [Function.comp_apply] at hx2
  rw [hx1, hx2, smul_smul, ← mul_smul, mul_inv_cancel₀ hc, one_smul]
  have habs : 0 < |c| := abs_pos.mpr hc
  rw [abs_inv, Real.inv_rpow habs.le, inv_mul_cancel₀ (Real.rpow_pos_of_pos habs _).ne', one_smul]

variable (E H) in
/-- The unitary $L^2$ dilation equivalence `g ↦ |c|^{d/2} • (g ∘ (c • ·))` on `L²(E; H)` for
any nonzero real scalar `c`. -/
def dilateLinearIsometryEquiv (c : ℝ) (hc : c ≠ 0) :
    Lp (α := E) H 2 volume ≃ₗᵢ[ℂ] Lp (α := E) H 2 volume where
  toFun := dilateLinearIsometry E H c hc
  invFun := dilateLinearIsometry E H c⁻¹ (inv_ne_zero hc)
  left_inv := dilateLinearIsometry_inv_comp c hc
  right_inv g := by
    have h := dilateLinearIsometry_inv_comp c⁻¹ (inv_ne_zero hc) g
    simpa [inv_inv] using h
  map_add' := (dilateLinearIsometry E H c hc).map_add
  map_smul' := (dilateLinearIsometry E H c hc).map_smul
  norm_map' := (dilateLinearIsometry E H c hc).norm_map

/-- Almost-everywhere evaluation formula for `dilateLinearIsometryEquiv`. -/
theorem coeFn_dilateLinearIsometryEquiv (c : ℝ) (hc : c ≠ 0) (g : Lp (α := E) H 2 volume) :
    (⇑(dilateLinearIsometryEquiv E H c hc g) : E → H) =ᵐ[volume]
      fun x : E ↦ (|c| ^ ((Module.finrank ℝ E : ℝ) / 2) : ℝ) • g (c • x) :=
  coeFn_dilateLinearIsometry c hc g

/-- The inverse of `dilateLinearIsometryEquiv E H c hc` is
`dilateLinearIsometryEquiv E H c⁻¹ (inv_ne_zero hc)`. -/
@[simp, grind =]
theorem dilateLinearIsometryEquiv_symm (c : ℝ) (hc : c ≠ 0) :
    (dilateLinearIsometryEquiv E H c hc).symm =
      dilateLinearIsometryEquiv E H c⁻¹ (inv_ne_zero hc) := by
  apply LinearIsometryEquiv.ext
  intro g
  rfl

/-- Dilation by `1` is the identity equivalence on `L²(E; H)`. -/
@[simp, grind =]
theorem dilateLinearIsometryEquiv_one :
    dilateLinearIsometryEquiv E H 1 one_ne_zero = LinearIsometryEquiv.refl ℂ _ := by
  apply LinearIsometryEquiv.ext
  intro g
  apply Lp.ext_iff.mpr
  filter_upwards [coeFn_dilateLinearIsometryEquiv 1 one_ne_zero g] with x hx
  simpa using hx

/-- Composition of unitary $L^2$ dilations multiplies the scaling factors. -/
@[simp, grind =]
theorem dilateLinearIsometryEquiv_trans (c₁ c₂ : ℝ) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) :
    (dilateLinearIsometryEquiv E H c₁ hc₁).trans (dilateLinearIsometryEquiv E H c₂ hc₂) =
      dilateLinearIsometryEquiv E H (c₁ * c₂) (mul_ne_zero hc₁ hc₂) := by
  apply LinearIsometryEquiv.ext
  intro g
  apply Lp.ext_iff.mpr
  have hqmp : QuasiMeasurePreserving (fun x : E ↦ c₂ • x) volume volume :=
    Measure.quasiMeasurePreserving_smul volume hc₂
  have h1 := coeFn_dilateLinearIsometryEquiv c₂ hc₂ (dilateLinearIsometryEquiv E H c₁ hc₁ g)
  have h2 := hqmp.ae_eq_comp (coeFn_dilateLinearIsometryEquiv c₁ hc₁ g)
  have h3 := coeFn_dilateLinearIsometryEquiv (c₁ * c₂) (mul_ne_zero hc₁ hc₂) g
  filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
  dsimp only [LinearIsometryEquiv.trans_apply, Function.comp_apply] at hx1 hx2 ⊢
  rw [hx1, hx2, hx3, smul_smul, smul_smul, abs_mul,
    Real.mul_rpow (abs_nonneg c₁) (abs_nonneg c₂), mul_comm (|c₂| ^ _) (|c₁| ^ _)]

end Lp

end DilationOperator

section BochnerPlancherel

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace Lp

variable (E H) in
/-- **Hilbert-Space-Valued Bochner–Plancherel Equivalence**: the unitary angular-frequency Fourier
transform on `L²(E; H)` obtained by composing Mathlib's `Lp.fourierTransformₗᵢ E H` with the
unitary dilation `dilateLinearIsometryEquiv E H (2π)⁻¹`. -/
def bochnerPlancherelEquiv :
    Lp (α := E) H 2 volume ≃ₗᵢ[ℂ] Lp (α := E) H 2 volume :=
  (Lp.fourierTransformₗᵢ E H).trans
    (Lp.dilateLinearIsometryEquiv E H (2 * Real.pi)⁻¹ (by positivity))

/-- Definitional unfolding of `bochnerPlancherelEquiv`. -/
theorem bochnerPlancherelEquiv_def :
    bochnerPlancherelEquiv E H =
      (Lp.fourierTransformₗᵢ E H).trans
        (Lp.dilateLinearIsometryEquiv E H (2 * Real.pi)⁻¹ (by positivity)) := by
  unfold bochnerPlancherelEquiv
  rfl

/-- Plancherel $L^2$ norm preservation for `bochnerPlancherelEquiv`. -/
theorem norm_bochnerPlancherelEquiv (f : Lp (α := E) H 2 volume) :
    ‖bochnerPlancherelEquiv E H f‖ = ‖f‖ :=
  (bochnerPlancherelEquiv E H).norm_map f

/-- Parseval $L^2$ inner-product preservation for `bochnerPlancherelEquiv`. -/
theorem inner_bochnerPlancherelEquiv (f g : Lp (α := E) H 2 volume) :
    ⟪bochnerPlancherelEquiv E H f, bochnerPlancherelEquiv E H g⟫_ℂ = ⟪f, g⟫_ℂ :=
  (bochnerPlancherelEquiv E H).inner_map_map f g

end Lp

namespace Integrable

/-- On `L¹(E; H) ∩ L²(E; H)`, the unitary Bochner–Plancherel operator `Lp.bochnerPlancherelEquiv`
agrees almost everywhere with the angular-frequency Bochner–Fourier integral `bochnerFourier`. -/
theorem coeFn_bochnerPlancherelEquiv_toLp {f : E → H} (hf : Integrable f) (hf₂ : MemLp f 2) :
    (⇑(Lp.bochnerPlancherelEquiv E H (hf₂.toLp f)) : E → H) =ᵐ[volume] bochnerFourier f := by
  have hc : (2 * Real.pi)⁻¹ ≠ (0 : ℝ) := by positivity
  have hqmp : QuasiMeasurePreserving (fun ξ : E ↦ (2 * Real.pi)⁻¹ • ξ) volume volume :=
    Measure.quasiMeasurePreserving_smul volume hc
  have h1 := Lp.coeFn_dilateLinearIsometryEquiv (2 * Real.pi)⁻¹ hc (𝓕 (hf₂.toLp f))
  have h2 := hqmp.ae_eq_comp (hf.coeFn_fourier_toLp hf₂)
  filter_upwards [h1, h2] with ξ hξ1 hξ2
  dsimp only [Function.comp_apply] at hξ2
  rw [Lp.bochnerPlancherelEquiv_def, LinearIsometryEquiv.trans_apply]
  change (⇑(Lp.dilateLinearIsometryEquiv E H (2 * Real.pi)⁻¹ hc (𝓕 (hf₂.toLp f)))) ξ =
    bochnerFourier f ξ
  rw [hξ1, hξ2, bochnerFourier_eq_smul_fourier]
  congr 1
  have hpos : 0 < 2 * Real.pi := by positivity
  rw [abs_of_pos (inv_pos.mpr hpos), Real.inv_rpow hpos.le, ← Real.rpow_neg hpos.le]
  congr 1
  ring

/-- The angular-frequency Bochner–Fourier transform of an `L¹ ∩ L²` function preserves `eLpNorm`
at exponent `2`. -/
theorem eLpNorm_bochnerFourier_two_eq {f : E → H} (hf : Integrable f) (hf₂ : MemLp f 2) :
    eLpNorm (bochnerFourier f) 2 volume = eLpNorm f 2 volume := by
  rw [← eLpNorm_congr_ae (hf.coeFn_bochnerPlancherelEquiv_toLp hf₂),
    ← eLpNorm_congr_ae hf₂.coeFn_toLp,
    ← ENNReal.toReal_eq_toReal_iff' (Lp.eLpNorm_ne_top _) (Lp.eLpNorm_ne_top _),
    ← Lp.norm_def, ← Lp.norm_def, Lp.norm_bochnerPlancherelEquiv]

/-- The angular-frequency Bochner–Fourier transform of an `L¹ ∩ L²` function belongs to `L²`. -/
theorem memLp_bochnerFourier_two {f : E → H} (hf : Integrable f) (hf₂ : MemLp f 2) :
    MemLp (bochnerFourier f) 2 volume := by
  rw [memLp_iff_eLpNorm_of_ne_zero (by norm_num), hf.eLpNorm_bochnerFourier_two_eq hf₂]
  exact hf₂.eLpNorm_lt_top

/-- **Plancherel Integral Identity** on `L¹(E; H) ∩ L²(E; H)`:
`∫ ξ, ‖bochnerFourier f ξ‖ ^ 2 = ∫ x, ‖f x‖ ^ 2`. -/
theorem integral_norm_sq_bochnerFourier_eq {f : E → H} (hf : Integrable f) (hf₂ : MemLp f 2) :
    ∫ ξ : E, ‖bochnerFourier f ξ‖ ^ 2 = ∫ x : E, ‖f x‖ ^ 2 := by
  have hnorm_sq_eq : ∀ g : Lp (α := E) H 2 volume, ‖g‖ ^ 2 = ∫ x : E, ‖g x‖ ^ 2 := by
    intro g
    have hre : ‖g‖ ^ 2 = RCLike.re ⟪g, g⟫_ℂ := (inner_self_eq_norm_sq (𝕜 := ℂ) g).symm
    rw [hre, L2.inner_def, ← integral_re (L2.integrable_inner g g)]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    exact inner_self_eq_norm_sq (𝕜 := ℂ) (g x)
  have hnorm_sq : ‖Lp.bochnerPlancherelEquiv E H (hf₂.toLp f)‖ ^ 2 = ‖hf₂.toLp f‖ ^ 2 := by
    rw [Lp.norm_bochnerPlancherelEquiv]
  have h1 : ‖Lp.bochnerPlancherelEquiv E H (hf₂.toLp f)‖ ^ 2 =
      ∫ ξ : E, ‖bochnerFourier f ξ‖ ^ 2 := by
    rw [hnorm_sq_eq]
    exact integral_congr_ae
      ((hf.coeFn_bochnerPlancherelEquiv_toLp hf₂).mono fun ξ hξ ↦ by dsimp only; rw [hξ])
  have h2 : ‖hf₂.toLp f‖ ^ 2 = ∫ x : E, ‖f x‖ ^ 2 := by
    rw [hnorm_sq_eq]
    exact integral_congr_ae (hf₂.coeFn_toLp.mono fun x hx ↦ by dsimp only; rw [hx])
  linarith

/-- **Parseval Inner-Product Identity** on `L¹(E; H) ∩ L²(E; H)`:
`∫ ξ, ⟪bochnerFourier f ξ, bochnerFourier g ξ⟫_ℂ = ∫ x, ⟪f x, g x⟫_ℂ`. -/
theorem integral_inner_bochnerFourier_eq {f g : E → H}
    (hf : Integrable f) (hf₂ : MemLp f 2) (hg : Integrable g) (hg₂ : MemLp g 2) :
    ∫ ξ : E, ⟪bochnerFourier f ξ, bochnerFourier g ξ⟫_ℂ = ∫ x : E, ⟪f x, g x⟫_ℂ := by
  have hinner : ⟪Lp.bochnerPlancherelEquiv E H (hf₂.toLp f),
      Lp.bochnerPlancherelEquiv E H (hg₂.toLp g)⟫_ℂ = ⟪hf₂.toLp f, hg₂.toLp g⟫_ℂ :=
    Lp.inner_bochnerPlancherelEquiv _ _
  rw [L2.inner_def, L2.inner_def] at hinner
  have hL : ∫ ξ : E, ⟪(Lp.bochnerPlancherelEquiv E H (hf₂.toLp f)) ξ,
        (Lp.bochnerPlancherelEquiv E H (hg₂.toLp g)) ξ⟫_ℂ =
      ∫ ξ : E, ⟪bochnerFourier f ξ, bochnerFourier g ξ⟫_ℂ := by
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_bochnerPlancherelEquiv_toLp hf₂,
      hg.coeFn_bochnerPlancherelEquiv_toLp hg₂] with ξ hξ1 hξ2
    rw [hξ1, hξ2]
  have hR : ∫ x : E, ⟪(hf₂.toLp f) x, (hg₂.toLp g) x⟫_ℂ = ∫ x : E, ⟪f x, g x⟫_ℂ := by
    refine integral_congr_ae ?_
    filter_upwards [hf₂.coeFn_toLp, hg₂.coeFn_toLp] with x hx1 hx2
    rw [hx1, hx2]
  rw [← hL, ← hR]
  exact hinner

end Integrable

namespace Lp

/-- Pointwise Bochner–Fourier inversion on Schwartz functions: applying `bochnerFourier` to
`ξ ↦ bochnerFourier φ (-ξ)` recovers `φ` everywhere. -/
theorem bochnerFourier_bochnerFourier_neg_schwartz (φ : SchwartzMap E H) (x : E) :
    bochnerFourier (fun ξ : E ↦ bochnerFourier (φ : E → H) (-ξ)) x = φ x := by
  let Fφ : SchwartzMap E H := 𝓕 φ
  have hpi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hpi_ne : (2 * Real.pi : ℝ) ≠ 0 := hpi_pos.ne'
  have hψ_eq : (fun ξ : E ↦ bochnerFourier (φ : E → H) (-ξ)) = fun ξ ↦
      ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) : ℝ) •
        (Fφ : E → H) ((-(2 * Real.pi)⁻¹) • ξ) := by
    ext ξ
    rw [bochnerFourier_eq_smul_fourier]
    have hneg : (2 * Real.pi)⁻¹ • (-ξ) = (-(2 * Real.pi)⁻¹) • ξ := by rw [smul_neg, neg_smul]
    rw [hneg]
    rfl
  rw [hψ_eq, bochnerFourier_def]
  have hpull : (∫ ξ : E, Complex.exp (-(⟪ξ, x⟫_ℝ : ℂ) * Complex.I) •
        (((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) : ℝ) •
          (Fφ : E → H) ((-(2 * Real.pi)⁻¹) • ξ))) =
      ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) : ℝ) •
        ∫ ξ : E, Complex.exp (-(⟪ξ, x⟫_ℝ : ℂ) * Complex.I) •
          (Fφ : E → H) ((-(2 * Real.pi)⁻¹) • ξ) := by
    rw [← integral_smul]
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [smul_comm]
  rw [hpull, smul_smul]
  have hchg := Measure.integral_comp_smul (volume : Measure E)
    (fun ξ : E ↦ Complex.exp (-(⟪ξ, x⟫_ℝ : ℂ) * Complex.I) •
      (Fφ : E → H) ((-(2 * Real.pi)⁻¹) • ξ))
    (-(2 * Real.pi))
  have hchg' : ∫ ξ : E, Complex.exp (-(⟪ξ, x⟫_ℝ : ℂ) * Complex.I) •
        (Fφ : E → H) ((-(2 * Real.pi)⁻¹) • ξ) =
      |(-(2 * Real.pi)) ^ Module.finrank ℝ E| •
        ∫ η : E, Complex.exp (-(⟪(-(2 * Real.pi)) • η, x⟫_ℝ : ℂ) * Complex.I) •
          (Fφ : E → H) η := by
    have hsimp : (fun η : E ↦ Complex.exp (-(⟪(-(2 * Real.pi)) • η, x⟫_ℝ : ℂ) * Complex.I) •
        (Fφ : E → H) ((-(2 * Real.pi)⁻¹) • ((-(2 * Real.pi)) • η))) =
        (fun η : E ↦ Complex.exp (-(⟪(-(2 * Real.pi)) • η, x⟫_ℝ : ℂ) * Complex.I) •
          (Fφ : E → H) η) := by
      ext η
      rw [smul_smul, neg_mul_neg, inv_mul_cancel₀ hpi_ne, one_smul]
    rw [hsimp] at hchg
    have hnz : |(-(2 * Real.pi)) ^ Module.finrank ℝ E| ≠ 0 :=
      abs_ne_zero.mpr (pow_ne_zero _ (neg_ne_zero.mpr hpi_ne))
    have hmul := congrArg (|(-(2 * Real.pi)) ^ Module.finrank ℝ E| • ·) hchg
    simpa [smul_smul, abs_inv, mul_inv_cancel₀ hnz] using hmul.symm
  rw [hchg', smul_smul]
  have hcoeff : ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2)) *
      ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2)) *
      |(-(2 * Real.pi)) ^ Module.finrank ℝ E| = 1 := by
    rw [← Real.rpow_add hpi_pos, abs_pow, abs_neg, abs_of_pos hpi_pos,
      ← Real.rpow_natCast (2 * Real.pi), ← Real.rpow_add hpi_pos]
    have hexp : -(Module.finrank ℝ E : ℝ) / 2 + -(Module.finrank ℝ E : ℝ) / 2 +
        (Module.finrank ℝ E : ℝ) = 0 := by ring
    rw [hexp, Real.rpow_zero]
  rw [hcoeff, one_smul]
  have hinv : (∫ η : E, Complex.exp (-(⟪(-(2 * Real.pi)) • η, x⟫_ℝ : ℂ) * Complex.I) •
        (Fφ : E → H) η) = 𝓕⁻ (Fφ : E → H) x := by
    rw [Real.fourierInv_eq']
    refine integral_congr_ae (.of_forall fun η ↦ ?_)
    dsimp only
    congr 2
    rw [real_inner_smul_left]
    push_cast
    ring
  rw [hinv, ← congrFun (SchwartzMap.fourierInv_coe Fφ) x]
  exact congrFun (congrArg DFunLike.coe (FourierPair.fourierInv_fourier_eq φ)) x

/-- On Schwartz functions, `bochnerPlancherelEquiv ∘ dilate(-1) ∘ bochnerPlancherelEquiv` is the
identity in `L²(E; H)`. -/
private theorem bochnerPlancherelEquiv_reflection_schwartz (φ : SchwartzMap E H) :
    bochnerPlancherelEquiv E H
      (dilateLinearIsometryEquiv E H (-1) (by norm_num)
        (bochnerPlancherelEquiv E H (φ.toLp 2))) = φ.toLp 2 := by
  have hφ_int : Integrable (φ : E → H) := φ.integrable
  have hφ₂ : MemLp (φ : E → H) 2 := φ.memLp 2 (by norm_num) volume
  let Fφ : SchwartzMap E H := 𝓕 φ
  have hFφ_int : Integrable (Fφ : E → H) := Fφ.integrable
  have hFφ₂ : MemLp (Fφ : E → H) 2 := Fφ.memLp 2 (by norm_num) volume
  have htoLp : φ.toLp 2 = hφ₂.toLp (φ : E → H) :=
    Lp.ext_iff.mpr ((φ.coeFn_toLp (p := 2) (by norm_num) volume).trans hφ₂.coeFn_toLp.symm)
  let ψ : E → H := fun ξ ↦ bochnerFourier (φ : E → H) (-ξ)
  have hψ_eq : ψ = fun ξ ↦
      ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) : ℝ) •
        (Fφ : E → H) ((-(2 * Real.pi)⁻¹) • ξ) := by
    ext ξ
    dsimp only [ψ, Fφ]
    rw [bochnerFourier_eq_smul_fourier]
    have hneg : (2 * Real.pi)⁻¹ • (-ξ) = (-(2 * Real.pi)⁻¹) • ξ := by rw [smul_neg, neg_smul]
    rw [hneg]
    rfl
  have hc_neg : -(2 * Real.pi)⁻¹ ≠ (0 : ℝ) := by
    have : (0 : ℝ) < (2 * Real.pi)⁻¹ := by positivity
    linarith
  have hψ_int : Integrable ψ := by
    rw [hψ_eq]
    exact (hFφ_int.comp_smul hc_neg).smul _
  have hψ₂ : MemLp ψ 2 := by
    rw [hψ_eq]
    have hdil := hFφ₂.unitaryDilate hc_neg
    have habs : |-(2 * Real.pi)⁻¹| ^ ((Module.finrank ℝ E : ℝ) / 2) =
        (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) := by
      have hpos : 0 < 2 * Real.pi := by positivity
      rw [abs_neg, abs_of_pos (inv_pos.mpr hpos), Real.inv_rpow hpos.le,
        ← Real.rpow_neg hpos.le]
      congr 1
      ring
    simpa only [habs] using hdil
  have hmid : dilateLinearIsometryEquiv E H (-1) (by norm_num)
      (bochnerPlancherelEquiv E H (φ.toLp 2)) = hψ₂.toLp ψ := by
    apply Lp.ext_iff.mpr
    have hqmp : QuasiMeasurePreserving (fun x : E ↦ (-1 : ℝ) • x) volume volume :=
      Measure.quasiMeasurePreserving_smul volume (show (-1 : ℝ) ≠ 0 by norm_num)
    have h1 := coeFn_dilateLinearIsometryEquiv (-1) (by norm_num)
      (bochnerPlancherelEquiv E H (φ.toLp 2))
    have h2 := hqmp.ae_eq_comp (hφ_int.coeFn_bochnerPlancherelEquiv_toLp hφ₂)
    filter_upwards [h1, h2, hψ₂.coeFn_toLp] with ξ hξ1 hξ2 hξ3
    dsimp only [Function.comp_apply] at hξ2
    rw [hξ1, htoLp, hξ2, hξ3]
    simp [ψ]
  rw [hmid, htoLp]
  apply Lp.ext_iff.mpr
  filter_upwards [hψ_int.coeFn_bochnerPlancherelEquiv_toLp hψ₂, hφ₂.coeFn_toLp] with x hx1 hx2
  rw [hx1, hx2]
  exact bochnerFourier_bochnerFourier_neg_schwartz φ x

/-- **Reflection-Inversion Identity**: the inverse of `bochnerPlancherelEquiv E H` equals the
reflection `dilateLinearIsometryEquiv E H (-1)` composed with `bochnerPlancherelEquiv E H`. -/
theorem bochnerPlancherelEquiv_symm_eq :
    (bochnerPlancherelEquiv E H).symm =
      (bochnerPlancherelEquiv E H).trans
        (dilateLinearIsometryEquiv E H (-1) (by norm_num)) := by
  have h_eq : ∀ f : Lp (α := E) H 2 volume,
      bochnerPlancherelEquiv E H
        (dilateLinearIsometryEquiv E H (-1) (by norm_num) (bochnerPlancherelEquiv E H f)) = f := by
    intro f
    let P : Lp (α := E) H 2 volume → Prop := fun g ↦
      bochnerPlancherelEquiv E H
        (dilateLinearIsometryEquiv E H (-1) (by norm_num) (bochnerPlancherelEquiv E H g)) = g
    refine DenseRange.induction_on (p := P)
      (SchwartzMap.denseRange_toLpCLM (p := 2) ENNReal.ofNat_ne_top) f ?_ ?_
    · exact isClosed_eq
        ((bochnerPlancherelEquiv E H).continuous.comp
          ((dilateLinearIsometryEquiv E H (-1) (by norm_num)).continuous.comp
            (bochnerPlancherelEquiv E H).continuous))
        continuous_id
    · intro φ
      exact bochnerPlancherelEquiv_reflection_schwartz φ
  apply LinearIsometryEquiv.ext
  intro f
  apply (bochnerPlancherelEquiv E H).injective
  rw [(bochnerPlancherelEquiv E H).apply_symm_apply]
  exact (h_eq f).symm

end Lp

namespace Integrable

/-- On `L¹(E; H) ∩ L²(E; H)`, the inverse Bochner–Plancherel operator agrees almost everywhere
with `bochnerFourierInv`. -/
theorem coeFn_bochnerPlancherelEquiv_symm_toLp {f : E → H} (hf : Integrable f) (hf₂ : MemLp f 2) :
    (⇑((Lp.bochnerPlancherelEquiv E H).symm (hf₂.toLp f)) : E → H) =ᵐ[volume]
      bochnerFourierInv f := by
  rw [Lp.bochnerPlancherelEquiv_symm_eq, LinearIsometryEquiv.trans_apply]
  have hqmp : QuasiMeasurePreserving (fun x : E ↦ (-1 : ℝ) • x) volume volume :=
    Measure.quasiMeasurePreserving_smul volume (show (-1 : ℝ) ≠ 0 by norm_num)
  have h1 := Lp.coeFn_dilateLinearIsometryEquiv (-1) (by norm_num)
    (Lp.bochnerPlancherelEquiv E H (hf₂.toLp f))
  have h2 := hqmp.ae_eq_comp (hf.coeFn_bochnerPlancherelEquiv_toLp hf₂)
  filter_upwards [h1, h2] with ξ hξ1 hξ2
  dsimp only [Function.comp_apply] at hξ2
  rw [hξ1, hξ2, bochnerFourierInv_eq_bochnerFourier_neg]
  simp

end Integrable

namespace Lp

/-- **Existence and uniqueness of the Bochner–Plancherel extension**: there exists a unique
linear isometry equivalence `U : Lp H 2 ≃ₗᵢ[ℂ] Lp H 2` that agrees almost everywhere with
`bochnerFourier f` for every `f ∈ L¹(E; H) ∩ L²(E; H)`. -/
theorem existsUnique_linearIsometry_bochnerFourier :
    ∃! U : Lp (α := E) H 2 volume ≃ₗᵢ[ℂ] Lp (α := E) H 2 volume,
      ∀ (f : E → H) (_ : Integrable f) (hf₂ : MemLp f 2),
        (⇑(U (hf₂.toLp f)) : E → H) =ᵐ[volume] bochnerFourier f := by
  refine ⟨bochnerPlancherelEquiv E H,
    fun f hf hf₂ ↦ hf.coeFn_bochnerPlancherelEquiv_toLp hf₂, ?_⟩
  intro U hU
  apply LinearIsometryEquiv.ext
  intro f
  let P : Lp (α := E) H 2 volume → Prop := fun g ↦ U g = bochnerPlancherelEquiv E H g
  refine DenseRange.induction_on (p := P)
    (SchwartzMap.denseRange_toLpCLM (p := 2) ENNReal.ofNat_ne_top) f
    (isClosed_eq U.continuous (bochnerPlancherelEquiv E H).continuous) ?_
  intro φ
  rw [SchwartzMap.toLpCLM_apply, SchwartzMap.toLp_of_ne_zero _ (by norm_num)]
  apply Lp.ext_iff.mpr
  have h1 := hU (φ : E → H) φ.integrable (φ.memLp 2 (by norm_num) volume)
  have h2 := φ.integrable.coeFn_bochnerPlancherelEquiv_toLp (φ.memLp 2 (by norm_num) volume)
  exact h1.trans h2.symm

variable (H) in
/-- Specialization of `bochnerPlancherelEquiv` to `EuclideanSpace ℝ (Fin d)`. -/
abbrev bochnerPlancherelEquivEuclideanSpace (d : ℕ) :
    Lp (α := EuclideanSpace ℝ (Fin d)) H 2 volume ≃ₗᵢ[ℂ]
      Lp (α := EuclideanSpace ℝ (Fin d)) H 2 volume :=
  bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin d)) H

/-- Definitional unfolding of `bochnerPlancherelEquivEuclideanSpace`. -/
theorem bochnerPlancherelEquivEuclideanSpace_def (d : ℕ) :
    bochnerPlancherelEquivEuclideanSpace H d =
      bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin d)) H :=
  rfl

variable (H) in
/-- Specialization of `bochnerPlancherelEquiv` to `ℝ`. -/
abbrev bochnerPlancherelEquivReal :
    Lp (α := ℝ) H 2 volume ≃ₗᵢ[ℂ] Lp (α := ℝ) H 2 volume :=
  bochnerPlancherelEquiv ℝ H

/-- Definitional unfolding of `bochnerPlancherelEquivReal`. -/
theorem bochnerPlancherelEquivReal_def :
    bochnerPlancherelEquivReal H = bochnerPlancherelEquiv ℝ H :=
  rfl

end Lp

end BochnerPlancherel

section GaussianWitness

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]

/-- **Gaussian fixed-point witness**: on `ℝ`, the Banach-space-valued standard Gaussian
`x ↦ exp (-x^2 / 2) • v` is an exact fixed point of `bochnerFourier` for every `v : H`. -/
theorem bochnerFourier_gaussian_real (v : H) (ξ : ℝ) :
    bochnerFourier (fun x : ℝ ↦ Real.exp (-(x ^ 2) / 2) • v) ξ =
      Real.exp (-(ξ ^ 2) / 2) • v := by
  rw [bochnerFourier_def]
  have hfin : Module.finrank ℝ ℝ = 1 := Module.finrank_self ℝ
  rw [hfin]
  have hscalar : ∫ x : ℝ, Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) •
      (Real.exp (-(x ^ 2) / 2) • v) =
      (∫ x : ℝ, Complex.exp (-(x * ξ : ℂ) * Complex.I) *
        Complex.exp (-(1 / 2 : ℂ) * (x : ℂ) ^ 2)) • v := by
    rw [← integral_smul_const]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [show (Real.exp (-(x ^ 2) / 2) • v : H) = (Complex.ofReal (Real.exp (-(x ^ 2) / 2))) • v by
        exact (Complex.coe_smul _ _).symm,
      smul_smul, Complex.ofReal_exp]
    congr 1
    congr 1
    · congr 1
      rw [RCLike.inner_apply, conj_trivial]
      push_cast
      ring
    · congr 1
      push_cast
      ring
  rw [hscalar]
  have hgauss : ∫ x : ℝ, Complex.exp (-(x * ξ : ℂ) * Complex.I) *
        Complex.exp (-(1 / 2 : ℂ) * (x : ℂ) ^ 2) =
      ((2 * Real.pi) ^ (1 / 2 : ℝ) : ℝ) * Complex.exp ((-(ξ ^ 2 / 2) : ℝ) : ℂ) := by
    have hre : (0 : ℝ) < (1 / 2 : ℂ).re := by norm_num
    have hfg := fourierIntegral_gaussian hre (-(ξ : ℂ))
    have hrew : (∫ x : ℝ, Complex.exp (Complex.I * (-(ξ : ℂ)) * (x : ℂ)) *
          Complex.exp (-(1 / 2 : ℂ) * (x : ℂ) ^ 2)) =
        ∫ x : ℝ, Complex.exp (-(x * ξ : ℂ) * Complex.I) *
          Complex.exp (-(1 / 2 : ℂ) * (x : ℂ) ^ 2) := by
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only
      congr 2
      ring
    rw [← hrew, hfg]
    congr 1
    · have hdiv : (Real.pi : ℂ) / (1 / 2 : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by
        push_cast
        ring
      rw [hdiv, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_cpow (by positivity)]
    · congr 1
      push_cast
      ring
  rw [hgauss, ← Complex.ofReal_exp, ← Complex.ofReal_mul, Complex.coe_smul, smul_smul]
  congr 1
  have hpi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [← mul_assoc, ← Real.rpow_add hpi_pos]
  have hexp : -((1 : ℕ) : ℝ) / 2 + 1 / 2 = 0 := by norm_num
  rw [hexp, Real.rpow_zero, one_mul]
  congr 1
  ring

end GaussianWitness

section Witnesses

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Nontriviality witness: for any nontrivial complex Hilbert space `H`,
`bochnerPlancherelEquiv ℝ H` has a nonzero fixed point in `L²(ℝ; H)`. -/
theorem Lp.exists_nonzero_fixed_point_bochnerPlancherelEquiv_real [Nontrivial H] :
    ∃ g : Lp (α := ℝ) H 2 volume, g ≠ 0 ∧ Lp.bochnerPlancherelEquiv ℝ H g = g := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  let f : ℝ → H := fun x ↦ Real.exp (-(x ^ 2) / 2) • v
  have hf_int : Integrable f := by
    have h1 : Integrable (fun x : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * x ^ 2)) :=
      integrable_exp_neg_mul_sq (by positivity)
    exact (h1.smul_const v).congr (.of_forall fun x ↦ by
      dsimp [f]
      congr 2
      ring)
  have hf₂ : MemLp f 2 := by
    have hsq : Integrable (fun x : ℝ ↦ ‖f x‖ ^ 2) := by
      have h1 : Integrable (fun x : ℝ ↦ Real.exp (-(1 : ℝ) * x ^ 2) * ‖v‖ ^ 2) :=
        (integrable_exp_neg_mul_sq zero_lt_one).mul_const _
      refine h1.congr (.of_forall fun x ↦ ?_)
      dsimp only [f]
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _), mul_pow, ← exp_natCast_mul]
      congr 2
      ring
    exact (memLp_two_iff_integrable_sq_norm hf_int.aestronglyMeasurable).mpr hsq
  refine ⟨hf₂.toLp f, ?_, ?_⟩
  · intro hzero
    have hae : f =ᵐ[volume] 0 :=
      hf₂.coeFn_toLp.symm.trans (by rw [hzero]; exact Lp.coeFn_zero H 2 _)
    have hcont : Continuous f := by
      dsimp [f]
      fun_prop
    have hf0 : f 0 = 0 := by
      have hEq : f = 0 := Measure.eq_of_ae_eq hae hcont continuous_const
      exact congrFun hEq 0
    have hne : f 0 ≠ 0 := by
      simp [f, hv]
    exact hne hf0
  · apply Lp.ext_iff.mpr
    filter_upwards [hf_int.coeFn_bochnerPlancherelEquiv_toLp hf₂, hf₂.coeFn_toLp] with ξ hξ1 hξ2
    rw [hξ1, hξ2]
    exact bochnerFourier_gaussian_real v ξ

end Witnesses

section Sharpness

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Sharpness witness for the `MemLp f 2` hypothesis: for any nontrivial real normed space `H`,
there exists an `L¹(ℝ; H)` function that does NOT belong to `L²(ℝ; H)`, witnessed by
`x ↦ 1_{(0, 1)}(x) * x^{-1/2} • v`. -/
theorem exists_integrable_not_memLp_two [Nontrivial H] :
    ∃ f : ℝ → H, Integrable f volume ∧ ¬ MemLp f 2 volume := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  let s : Set ℝ := Set.Ioo (0 : ℝ) 1
  let f : ℝ → H := s.indicator fun x : ℝ ↦ (x ^ (-(1 / 2 : ℝ))) • v
  refine ⟨f, ?_, ?_⟩
  · have hint_Ioo : IntegrableOn (fun x : ℝ ↦ x ^ (-(1 / 2 : ℝ))) (Set.Ioo (0 : ℝ) 1) volume := by
      have h := intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 1)
        (r := -(1 / 2 : ℝ)) (by norm_num)
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at h
      exact h
    have hsmul : IntegrableOn (fun x : ℝ ↦ (x ^ (-(1 / 2 : ℝ))) • v) s volume :=
      hint_Ioo.smul_const v
    exact hsmul.integrable_indicator measurableSet_Ioo
  · intro hf₂
    have hsq : Integrable (fun x : ℝ ↦ ‖f x‖ ^ 2) volume :=
      (memLp_two_iff_integrable_sq_norm hf₂.aestronglyMeasurable).mp hf₂
    have hsq_on : IntegrableOn (fun x : ℝ ↦ x⁻¹ * ‖v‖ ^ 2) (Set.Ioo (0 : ℝ) 1) volume := by
      refine hsq.integrableOn.congr_fun (fun x hx ↦ ?_) measurableSet_Ioo
      simp only [f, s, Set.indicator_of_mem hx, norm_smul, Real.norm_eq_abs,
        abs_of_pos (Real.rpow_pos_of_pos hx.1 _), mul_pow, ← Real.rpow_natCast,
        ← Real.rpow_mul hx.1.le]
      have hpow : -(1 / 2 : ℝ) * (2 : ℕ) = -1 := by norm_num
      rw [hpow, Real.rpow_neg_one]
    have hinv_on : IntegrableOn (fun x : ℝ ↦ x⁻¹) (Set.Ioo (0 : ℝ) 1) volume := by
      have hv2 : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
      have hdiv : IntegrableOn (fun x : ℝ ↦ x⁻¹ * ‖v‖ ^ 2 / ‖v‖ ^ 2) (Set.Ioo (0 : ℝ) 1) volume :=
        hsq_on.div_const (‖v‖ ^ 2)
      refine hdiv.congr_fun (fun x _ ↦ ?_) measurableSet_Ioo
      field_simp [hv2]
    let M : ℝ := ∫ x in Set.Ioo (0 : ℝ) 1, x⁻¹
    let a : ℝ := Real.exp (-(max M 0 + 1))
    have ha_pos : 0 < a := Real.exp_pos _
    have ha_lt_one : a < 1 := by
      rw [Real.exp_lt_one_iff]
      linarith [le_max_right M 0]
    have hsub_oo : Set.Ioo a 1 ⊆ Set.Ioo (0 : ℝ) 1 :=
      fun _ hx ↦ ⟨ha_pos.trans hx.1, hx.2⟩
    have hlog_eq : ∫ x in Set.Ioo a 1, x⁻¹ = max M 0 + 1 := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ha_lt_one.le,
        integral_inv_of_pos ha_pos zero_lt_one, one_div, Real.log_inv, Real.log_exp]
      ring
    have hle : ∫ x in Set.Ioo a 1, x⁻¹ ≤ M := by
      refine setIntegral_mono_set hinv_on ?_ (.of_forall hsub_oo)
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      exact inv_nonneg.mpr hx.1.le
    linarith [le_max_left M 0]

end Sharpness

end MeasureTheory
