module

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
public import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
public import TauCeti.Analysis.Fourier.MihlinHormander
public import TauCeti.Analysis.Sobolev.Wkp.Basic
public import TauCeti.Analysis.Sobolev.Wkp.Zero

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.MetricSpace.ProperSpace
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompContinuousLinearEquiv
import TauCeti.Analysis.Calculus.IteratedFDeriv.Homogeneous
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Trace
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Multilinear
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.Analysis.Sobolev.Wkp.Density
import TauCeti.Analysis.Sobolev.Wkp.Interpolation
import TauCeti.Analysis.Sobolev.Wkp.Laplacian
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Topology.Algebra.Module.Trace

/-!
# Biharmonic Calderón–Zygmund, Sectorial Resolvent, and Agmon Multiplier Estimates

This module establishes fourth-order `Lᵖ` Calderón–Zygmund estimates (`1 < p < ∞`) for the
biharmonic operator `Δ²`, the sectorial resolvent `Δ² + λ`, and the constant-coefficient Agmon
`(d + 1)`-dimensional operator `Δ_x² + e^{iθ} ∂_t⁴`, using the Mihlin–Hörmander multiplier theorem
(`TauCeti.exists_eLpNorm_fourierMultiplierCLM_le_of_norm_iteratedFDeriv_le`) and homogeneous
symbol bounds (`TauCeti.exists_norm_iteratedFDeriv_le_div_pow_of_smul_eq`,
`TauCeti.exists_norm_iteratedFDeriv_le_of_smul_snd_eq`).

## Main declarations

- `TauCeti.PDE.biharmonicDerivativeSymbol`, `TauCeti.PDE.biharmonicDerivativeSymbolLp`,
  `TauCeti.PDE.fourier_iteratedLineDerivOp_four_eq_biharmonicDerivativeSymbol_smul`,
  `TauCeti.PDE.exists_eLpNorm_iteratedFDeriv_four_le_eLpNorm_laplacian_laplacian`,
  `TauCeti.PDE.exists_eLpNorm_iteratedFDeriv_four_le_eLpNorm_biharmonic_real`:
  fourth-order Calderón–Zygmund multiplier estimates on complex and real Schwartz spaces.
- `TauCeti.PDE.biharmonicContraction`, `TauCeti.PDE.biharmonicWeakLp`,
  `TauCeti.PDE.exists_norm_iteratedGradient_three_le_biharmonicWeakLp`,
  `TauCeti.PDE.exists_norm_wkp_four_le_mul_add_biharmonic`:
  lifting of the biharmonic `Lᵖ` estimate to whole-space `W^{4,p}(V)` (`1 < p < ∞`),
  controlling the full `W^{4,p}` graph norm by `‖u‖_{Lᵖ} + ‖Δ² u‖_{Lᵖ}`.
- `TauCeti.PDE.norm_add_sectorial_ge`, `TauCeti.PDE.biharmonicResolventSymbol`,
  `TauCeti.PDE.exists_eLpNorm_biharmonic_resolvent_le`:
  uniform sectorial resolvent multiplier bounds for `Δ² + λ` with `0 ≤ λ.re`, `λ ≠ 0`, with
  constant independent of `λ`.
- `TauCeti.PDE.agmonPrincipalSymbol`, `TauCeti.PDE.agmonSpaceTimeOperator`,
  `TauCeti.PDE.exists_eLpNorm_iteratedFDeriv_four_le_agmon`:
  uniform constant-coefficient Agmon `(d + 1)`-dimensional `Lᵖ` estimate for
  `Δ_x² + e^{iθ} ∂_t⁴` over `θ ∈ [-π / 2, π / 2]`.
- `TauCeti.PDE.gaussian_biharmonic_eLpNorm_pos`, `TauCeti.PDE.agmonPrincipalSymbol_pi_eq_zero`:
  nontrivial positive Gaussian witness and angle `θ = π` ellipticity-failure witness.
-/

@[expose] public section

noncomputable section

namespace TauCeti.PDE

open Filter FourierTransform InnerProductSpace Laplacian MeasureTheory Metric Module Set
  TopologicalSpace
open scoped ContDiff Distributions ENNReal LineDeriv NNReal Real RealInnerProductSpace
  SchwartzMap Topology

/-! ### Shared Calculus and Multiplier Helpers -/

section SharedHelpers

/-- Real-smooth quotient of `ℂ`-valued functions where the denominator is nonzero. -/
private lemma contDiffAt_complex_div {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℂ} {x : E} (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) (hg0 : g x ≠ 0) :
    ContDiffAt ℝ ∞ (fun y ↦ f y / g y) x := by
  have h1 : ContDiffAt ℝ ∞ (fun y ↦ (g y)⁻¹) x := by
    exact (contDiffAt_inv (𝕜 := ℝ) (𝕜' := ℂ) hg0).comp x hg
  simpa only [div_eq_mul_inv] using hf.mul h1

/-- Computing the `m`-th derivative of a slice `y ↦ f (a + ι y)` on an open domain `U`. -/
private lemma iteratedFDeriv_slice_comp_open {E W G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {U : Set W} (hU : IsOpen U) {f : W → G}
    (hf : ContDiffOn ℝ ∞ f U) (ι : E →L[ℝ] W) (a : W) {y : E} (hy : a + ι y ∈ U) (m : ℕ)
    (w : Fin m → E) :
    iteratedFDeriv ℝ m (fun z : E ↦ f (a + ι z)) y w =
      iteratedFDeriv ℝ m f (a + ι y) (fun i ↦ ι (w i)) := by
  set Vset : Set E := (fun z ↦ a + ι z) ⁻¹' U
  have hVopen : IsOpen Vset := hU.preimage (continuous_const.add ι.continuous)
  have hshift_U : IsOpen ((fun z : W ↦ a + z) ⁻¹' U) :=
    hU.preimage (continuous_const.add continuous_id)
  have hf_shift : ContDiffOn ℝ ∞ (fun z : W ↦ f (a + z)) ((fun z : W ↦ a + z) ⁻¹' U) :=
    hf.comp (contDiff_const.add contDiff_id).contDiffOn fun _ hz ↦ hz
  have key := ι.iteratedFDerivWithin_comp_right hf_shift hshift_U.uniqueDiffOn hVopen.uniqueDiffOn
    (x := y) hy (i := m) (mod_cast le_top)
  rw [show ι ⁻¹' ((fun z : W ↦ a + z) ⁻¹' U) = Vset from rfl,
    iteratedFDerivWithin_of_isOpen m hVopen hy,
    iteratedFDerivWithin_of_isOpen (x := ι y) m hshift_U hy] at key
  simpa [Function.comp_def, iteratedFDeriv_comp_add_left (f := f) m a (ι y)] using
    congrArg (fun M ↦ M w) key

/-- Cauchy–Schwarz product bound for `∏ j : Fin k, ‖(2π i) ⟪ξ, v j⟫‖`. -/
private lemma norm_prod_fourier_inner_le {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {k : ℕ} (v : Fin k → V) (ξ : V) :
    ∏ j : Fin k, ‖(2 * π * Complex.I) * (⟪ξ, v j⟫ : ℂ)‖ ≤
      (2 * π * ‖ξ‖) ^ k * ∏ j : Fin k, ‖v j‖ := by
  have hstep : ∏ j : Fin k, ‖(2 * π * Complex.I) * (⟪ξ, v j⟫ : ℂ)‖ ≤
      ∏ j : Fin k, (2 * π * ‖ξ‖ * ‖v j‖) := by
    gcongr with j
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
    nlinarith [abs_real_inner_le_norm ξ (v j), Real.pi_pos]
  exact hstep.trans_eq (by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin])

/-- Scaling of `∏ j : Fin k, (2π i) ⟪s • ξ, v j⟫` under `ξ ↦ s • ξ`. -/
private lemma prod_fourier_inner_smul {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {k : ℕ} (v : Fin k → V) (s : ℝ) (ξ : V) :
    ∏ j : Fin k, (2 * π * Complex.I) * (⟪s • ξ, v j⟫ : ℂ) =
      ((s ^ k : ℝ) : ℂ) * ∏ j : Fin k, (2 * π * Complex.I) * (⟪ξ, v j⟫ : ℂ) := by
  have hterm : ∀ j : Fin k, (2 * π * Complex.I) * (⟪s • ξ, v j⟫ : ℂ) =
      (s : ℂ) * ((2 * π * Complex.I) * (⟪ξ, v j⟫ : ℂ)) := fun j ↦ by
    rw [real_inner_smul_left, Complex.ofReal_mul]; ring
  simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Complex.ofReal_pow]

/-- Smooth global surjection `ℝ → [-π / 2, π / 2]`, mapping `[-π / 2, π / 2]` onto itself. -/
private def sectorialAngle (s : ℝ) : ℝ := π / 2 * Real.sin s

private lemma sectorialAngle_mem_Icc (s : ℝ) : sectorialAngle s ∈ Icc (-(π / 2)) (π / 2) :=
  ⟨by dsimp only [sectorialAngle]; nlinarith [Real.neg_one_le_sin s, Real.pi_pos],
   by dsimp only [sectorialAngle]; nlinarith [Real.sin_le_one s, Real.pi_pos]⟩

private lemma sectorialAngle_surj {θ : ℝ} (hθ : θ ∈ Icc (-(π / 2)) (π / 2)) :
    ∃ s ∈ Icc (-(π / 2)) (π / 2), sectorialAngle s = θ := by
  have hrat : θ / (π / 2) ∈ Icc (-1 : ℝ) 1 :=
    ⟨(le_div_iff₀ (by positivity)).2 (by linarith [hθ.1]),
     (div_le_iff₀ (by positivity)).2 (by linarith [hθ.2])⟩
  refine ⟨Real.arcsin (θ / (π / 2)),
    ⟨Real.neg_pi_div_two_le_arcsin _, Real.arcsin_le_pi_div_two _⟩, ?_⟩
  simp only [sectorialAngle, Real.sin_arcsin hrat.1 hrat.2]; field_simp [Real.pi_ne_zero]

/-- Smooth global map `ℝ → {u : ℂ | ‖u‖ = 1 ∧ 0 ≤ u.re}`, surjective on `[-π / 2, π / 2]`. -/
private def sectorialUnit (s : ℝ) : ℂ := Complex.exp ((sectorialAngle s : ℂ) * Complex.I)

private lemma contDiff_sectorialUnit : ContDiff ℝ ∞ sectorialUnit :=
  Complex.contDiff_exp.comp
    ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul Real.contDiff_sin)).mul contDiff_const)

private lemma sectorialUnit_re_nonneg (s : ℝ) : 0 ≤ (sectorialUnit s).re := by
  simpa only [sectorialUnit, Complex.exp_ofReal_mul_I_re] using
    Real.cos_nonneg_of_mem_Icc (sectorialAngle_mem_Icc s)

private lemma norm_sectorialUnit (s : ℝ) : ‖sectorialUnit s‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I (sectorialAngle s)

private lemma sectorialUnit_ne_zero (s : ℝ) : sectorialUnit s ≠ 0 := fun h ↦ by
  have := norm_sectorialUnit s; rw [h, norm_zero] at this; norm_num at this

private lemma sectorialUnit_surj {u : ℂ} (hu : ‖u‖ = 1) (hre : 0 ≤ u.re) :
    ∃ s ∈ Icc (-(π / 2)) (π / 2), sectorialUnit s = u := by
  have hsq : u.re ^ 2 + u.im ^ 2 = 1 := by
    have := congrArg (· ^ 2) hu; rw [Complex.sq_norm, Complex.normSq_apply] at this; linarith
  have him : u.im ∈ Icc (-1 : ℝ) 1 := ⟨by nlinarith [sq_nonneg u.re], by nlinarith [sq_nonneg u.re]⟩
  obtain ⟨s, hs, hs_eq⟩ := sectorialAngle_surj
    ⟨Real.neg_pi_div_two_le_arcsin u.im, Real.arcsin_le_pi_div_two u.im⟩
  refine ⟨s, hs, Complex.ext ?_ ?_⟩
  · rw [sectorialUnit, hs_eq, Complex.exp_ofReal_mul_I_re, Real.cos_arcsin,
      show 1 - u.im ^ 2 = u.re ^ 2 by linarith, Real.sqrt_sq hre]
  · rw [sectorialUnit, hs_eq, Complex.exp_ofReal_mul_I_im, Real.sin_arcsin him.1 him.2]

/-- Bounding `eLpNorm (iteratedFDeriv ℝ k u)` by the sum of `eLpNorm` of basis iterated
directional derivatives `∂^{b ∘ r} u`. -/
private lemma eLpNorm_iteratedFDeriv_le_sum_basis {V F : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) (u : 𝓢(V, F)) :
    eLpNorm (iteratedFDeriv ℝ k ⇑u) p volume ≤
      ∑ r : Fin k → Fin (finrank ℝ V),
        eLpNorm (⇑(∂^{fun j ↦ stdOrthonormalBasis ℝ V (r j)} u : 𝓢(V, F))) p volume := by
  set b := stdOrthonormalBasis ℝ V
  set D : (Fin k → Fin (finrank ℝ V)) → 𝓢(V, F) := fun r ↦ ∂^{fun j ↦ b (r j)} u
  calc eLpNorm (iteratedFDeriv ℝ k ⇑u) p volume
      ≤ eLpNorm (∑ r, fun x ↦ ‖D r x‖) p volume := by
        refine eLpNorm_mono_real
          ((u.smooth ⊤).continuous_iteratedFDeriv (by simp)).aestronglyMeasurable fun x ↦ ?_
        rw [Finset.sum_apply]
        refine ((iteratedFDeriv ℝ k ⇑u x).opNorm_le_sum_norm_apply_orthonormalBasis
          (fun _ ↦ b)).trans_eq (Finset.sum_congr (by ext; simp) fun r _ ↦ ?_)
        rw [← SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv]
    _ ≤ ∑ r, eLpNorm (fun x ↦ ‖D r x‖) p volume := eLpNorm_sum_le hp
    _ = ∑ r, eLpNorm (⇑(D r)) p volume :=
        Finset.sum_congr rfl fun r _ ↦ eLpNorm_norm _ (D r).continuous.aestronglyMeasurable

end SharedHelpers

/-! ### Part 1: Fourth-Order Biharmonic Calderón–Zygmund Symbol and Schwartz Estimates -/

section BiharmonicSymbol

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The homogeneous degree-zero Fourier symbol
`ξ ↦ ⟪ξ, v₁⟫ ⟪ξ, v₂⟫ ⟪ξ, v₃⟫ ⟪ξ, v₄⟫ / ‖ξ‖⁴` of `∂_{v₁} ∂_{v₂} ∂_{v₃} ∂_{v₄} Δ⁻²`,
taking the totalized value `0` at the origin. -/
def biharmonicDerivativeSymbol (v₁ v₂ v₃ v₄ : V) (ξ : V) : ℂ :=
  ((⟪ξ, v₁⟫ * ⟪ξ, v₂⟫ * ⟪ξ, v₃⟫ * ⟪ξ, v₄⟫ / ‖ξ‖ ^ 4 : ℝ) : ℂ)

theorem biharmonicDerivativeSymbol_def (v₁ v₂ v₃ v₄ ξ : V) :
    biharmonicDerivativeSymbol v₁ v₂ v₃ v₄ ξ =
      ((⟪ξ, v₁⟫ * ⟪ξ, v₂⟫ * ⟪ξ, v₃⟫ * ⟪ξ, v₄⟫ / ‖ξ‖ ^ 4 : ℝ) : ℂ) := rfl

@[simp]
theorem biharmonicDerivativeSymbol_zero_right (v₁ v₂ v₃ v₄ : V) :
    biharmonicDerivativeSymbol v₁ v₂ v₃ v₄ 0 = 0 := by simp [biharmonicDerivativeSymbol]

/-- Multiplying `biharmonicDerivativeSymbol` by `‖ξ‖⁴` recovers the numerator everywhere. -/
theorem biharmonicDerivativeSymbol_mul_norm_pow_four (v₁ v₂ v₃ v₄ ξ : V) :
    biharmonicDerivativeSymbol v₁ v₂ v₃ v₄ ξ * ((‖ξ‖ ^ 4 : ℝ) : ℂ) =
      ((⟪ξ, v₁⟫ * ⟪ξ, v₂⟫ * ⟪ξ, v₃⟫ * ⟪ξ, v₄⟫ : ℝ) : ℂ) := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp [biharmonicDerivativeSymbol]
  · rw [biharmonicDerivativeSymbol, ← Complex.ofReal_mul, div_mul_cancel₀ _ (by positivity)]

/-- Positive homogeneity of degree `0` for `biharmonicDerivativeSymbol`. -/
@[simp]
theorem biharmonicDerivativeSymbol_smul_right {t : ℝ} (ht : 0 < t) (v₁ v₂ v₃ v₄ ξ : V) :
    biharmonicDerivativeSymbol v₁ v₂ v₃ v₄ (t • ξ) =
      biharmonicDerivativeSymbol v₁ v₂ v₃ v₄ ξ := by
  rw [biharmonicDerivativeSymbol, biharmonicDerivativeSymbol]; congr 1
  simp only [real_inner_smul_left, norm_smul, Real.norm_of_nonneg ht.le, mul_pow]
  rw [show t * ⟪ξ, v₁⟫ * (t * ⟪ξ, v₂⟫) * (t * ⟪ξ, v₃⟫) * (t * ⟪ξ, v₄⟫) =
    t ^ 4 * (⟪ξ, v₁⟫ * ⟪ξ, v₂⟫ * ⟪ξ, v₃⟫ * ⟪ξ, v₄⟫) by ring,
    mul_div_mul_left _ _ (pow_ne_zero 4 ht.ne')]

/-- Cauchy–Schwarz pointwise bound `‖biharmonicDerivativeSymbol v₁ v₂ v₃ v₄ ξ‖ ≤ ∏ ‖vᵢ‖`. -/
theorem norm_biharmonicDerivativeSymbol_le (v₁ v₂ v₃ v₄ ξ : V) :
    ‖biharmonicDerivativeSymbol v₁ v₂ v₃ v₄ ξ‖ ≤ ‖v₁‖ * ‖v₂‖ * ‖v₃‖ * ‖v₄‖ := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simpa [biharmonicDerivativeSymbol] using by positivity
  rw [biharmonicDerivativeSymbol, Complex.norm_real, Real.norm_eq_abs, abs_div,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ ‖ξ‖ ^ 4), div_le_iff₀ (by positivity)]
  simp only [abs_mul]
  calc |⟪ξ, v₁⟫| * |⟪ξ, v₂⟫| * |⟪ξ, v₃⟫| * |⟪ξ, v₄⟫|
      ≤ (‖ξ‖ * ‖v₁‖) * (‖ξ‖ * ‖v₂‖) * (‖ξ‖ * ‖v₃‖) * (‖ξ‖ * ‖v₄‖) := by
        gcongr <;> exact abs_real_inner_le_norm _ _
    _ = ‖v₁‖ * ‖v₂‖ * ‖v₃‖ * ‖v₄‖ * ‖ξ‖ ^ 4 := by ring

/-- `biharmonicDerivativeSymbol` is smooth away from the origin. -/
theorem contDiffOn_biharmonicDerivativeSymbol (v₁ v₂ v₃ v₄ : V) :
    ContDiffOn ℝ ∞ (biharmonicDerivativeSymbol v₁ v₂ v₃ v₄) {0}ᶜ := fun ξ hξ ↦ by
  have hnorm : ContDiffAt ℝ ∞ (fun η : V ↦ ‖η‖ ^ 4) ξ := by
    simpa [← pow_mul] using ((contDiff_norm_sq ℝ).contDiffAt (x := ξ)).pow 2
  have hnum : ContDiffAt ℝ ∞ (fun η : V ↦ ⟪η, v₁⟫ * ⟪η, v₂⟫ * ⟪η, v₃⟫ * ⟪η, v₄⟫) ξ :=
    (((contDiffAt_id.inner ℝ contDiffAt_const).mul
      (contDiffAt_id.inner ℝ contDiffAt_const)).mul
      (contDiffAt_id.inner ℝ contDiffAt_const)).mul
      (contDiffAt_id.inner ℝ contDiffAt_const)
  exact (Complex.ofRealCLM.contDiff.contDiffAt.comp ξ
    (hnum.div hnorm (pow_ne_zero 4 (norm_ne_zero_iff.2 hξ)))).contDiffWithinAt

variable [MeasurableSpace V]

@[fun_prop]
theorem measurable_biharmonicDerivativeSymbol [OpensMeasurableSpace V] (v₁ v₂ v₃ v₄ : V) :
    Measurable (biharmonicDerivativeSymbol v₁ v₂ v₃ v₄) := by
  unfold biharmonicDerivativeSymbol; fun_prop

/-- `biharmonicDerivativeSymbol` lies in `L^∞` for every measure. -/
theorem memLp_biharmonicDerivativeSymbol [OpensMeasurableSpace V] (v₁ v₂ v₃ v₄ : V)
    (μ : Measure V) : MemLp (biharmonicDerivativeSymbol v₁ v₂ v₃ v₄) ∞ μ :=
  memLp_top_of_bound (measurable_biharmonicDerivativeSymbol v₁ v₂ v₃ v₄).aestronglyMeasurable _
    (.of_forall (norm_biharmonicDerivativeSymbol_le v₁ v₂ v₃ v₄))

variable [BorelSpace V] [FiniteDimensional ℝ V]

/-- The biharmonic fourth-derivative symbol as an element of `L^∞(V, ℂ)`. -/
def biharmonicDerivativeSymbolLp (v₁ v₂ v₃ v₄ : V) : Lp ℂ ∞ (volume : Measure V) :=
  (memLp_biharmonicDerivativeSymbol v₁ v₂ v₃ v₄ volume).toLp _

theorem coeFn_biharmonicDerivativeSymbolLp (v₁ v₂ v₃ v₄ : V) :
    biharmonicDerivativeSymbolLp v₁ v₂ v₃ v₄ =ᵐ[volume]
      biharmonicDerivativeSymbol v₁ v₂ v₃ v₄ :=
  (memLp_biharmonicDerivativeSymbol v₁ v₂ v₃ v₄ volume).coeFn_toLp

end BiharmonicSymbol

section BiharmonicSchwartz

variable {V F : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup F]

/-- On the Fourier side, `𝓕 (Δ (Δ u)) ξ = (2π)⁴ ‖ξ‖⁴ • 𝓕 u ξ` for any Schwartz function `u`. -/
theorem fourier_laplacian_laplacian_apply [NormedSpace ℂ F] (u : 𝓢(V, F)) (ξ : V) :
    𝓕 (Δ (Δ u)) ξ = ((2 * π) ^ 4 * ‖ξ‖ ^ 4 : ℝ) • 𝓕 u ξ := by
  rw [SchwartzMap.fourier_laplacian_apply, SchwartzMap.fourier_laplacian_apply, smul_smul]
  congr 1; ring

/-- On the Fourier side, every fourth directional derivative of a Schwartz function is the
biharmonic derivative symbol times the Fourier transform of `Δ (Δ u)`. -/
theorem fourier_iteratedLineDerivOp_four_eq_biharmonicDerivativeSymbol_smul [NormedSpace ℂ F]
    (u : 𝓢(V, F)) (v₁ v₂ v₃ v₄ ξ : V) :
    𝓕 (∂_{v₁} (∂_{v₂} (∂_{v₃} (∂_{v₄} u)))) ξ =
      biharmonicDerivativeSymbol v₁ v₂ v₃ v₄ ξ • 𝓕 (Δ (Δ u)) ξ := by
  rw [SchwartzMap.fourier_lineDerivOp_lineDerivOp_apply,
    SchwartzMap.fourier_lineDerivOp_lineDerivOp_apply, fourier_laplacian_laplacian_apply,
    smul_smul, RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.real_smul_eq_coe_smul (K := ℂ),
    smul_smul]
  congr 1
  have h := biharmonicDerivativeSymbol_mul_norm_pow_four v₁ v₂ v₃ v₄ ξ
  push_cast at h ⊢; linear_combination -((2 * π) ^ 4 : ℂ) * h

variable [InnerProductSpace ℂ F] [CompleteSpace F]

/-- In `L²`, `∂_{v₁} ∂_{v₂} ∂_{v₃} ∂_{v₄} u` equals the Fourier multiplier with symbol
`biharmonicDerivativeSymbol v₁ v₂ v₃ v₄` applied to `Δ (Δ u)`. -/
theorem toLp_lineDerivOp_four_eq_fourierMultiplierCLM (u : 𝓢(V, F)) (v₁ v₂ v₃ v₄ : V) :
    (∂_{v₁} (∂_{v₂} (∂_{v₃} (∂_{v₄} u)))).toLp 2 =
      Lp.fourierMultiplierCLM F (biharmonicDerivativeSymbolLp v₁ v₂ v₃ v₄) ((Δ (Δ u)).toLp 2) :=
  SchwartzMap.toLp_eq_fourierMultiplierCLM_of_fourier_eq_smul _
    (coeFn_biharmonicDerivativeSymbolLp v₁ v₂ v₃ v₄)
    (fourier_iteratedLineDerivOp_four_eq_biharmonicDerivativeSymbol_smul u v₁ v₂ v₃ v₄)

/-- **Fourth-order directional Calderón–Zygmund estimate.** For `1 < p < ∞` on a nontrivial
finite-dimensional real inner product space `V`, every fourth directional derivative of a complex
Hilbert-space-valued Schwartz function is controlled in `Lᵖ` by `Δ (Δ u)`. -/
theorem exists_eLpNorm_lineDerivOp_four_le_eLpNorm_laplacian_laplacian [Nontrivial V]
    (v₁ v₂ v₃ v₄ : V) {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) :
    ∃ C : ℝ≥0, ∀ u : 𝓢(V, F),
      eLpNorm (⇑(∂_{v₁} (∂_{v₂} (∂_{v₃} (∂_{v₄} u))) : 𝓢(V, F))) p volume ≤
        C * eLpNorm (⇑(Δ (Δ u) : 𝓢(V, F))) p volume := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_fourierMultiplierCLM_le_of_norm_iteratedFDeriv_le
    (V := V) (F := F) (N := finrank ℝ V + 1) (by omega) hp hp_top
  obtain ⟨A, hA⟩ := exists_norm_iteratedFDeriv_le_div_pow_of_smul_eq (N := finrank ℝ V + 1)
    ((contDiffOn_biharmonicDerivativeSymbol v₁ v₂ v₃ v₄).of_le (by exact_mod_cast le_top))
    (fun t ht ξ ↦ biharmonicDerivativeSymbol_smul_right ht v₁ v₂ v₃ v₄ ξ)
  refine ⟨C * A, fun u ↦ ?_⟩
  have h := hC
    ((contDiffOn_biharmonicDerivativeSymbol v₁ v₂ v₃ v₄).of_le (by exact_mod_cast le_top))
    hA (biharmonicDerivativeSymbolLp v₁ v₂ v₃ v₄) (coeFn_biharmonicDerivativeSymbolLp v₁ v₂ v₃ v₄)
    ((Δ (Δ u)).toLp 2)
  rw [← toLp_lineDerivOp_four_eq_fourierMultiplierCLM,
    eLpNorm_congr_ae (SchwartzMap.coeFn_toLp _ two_ne_zero volume),
    eLpNorm_congr_ae (SchwartzMap.coeFn_toLp _ two_ne_zero volume)] at h
  simpa [ENNReal.coe_mul] using h

/-- **Fourth-order Calderón–Zygmund estimate on Schwartz functions.** For `1 < p < ∞` and any
nontrivial finite-dimensional real inner product space `V`, there exists `C : ℝ≥0` such that
`‖D⁴ u‖_{Lᵖ} ≤ C ‖Δ² u‖_{Lᵖ}` for every complex Hilbert-space-valued Schwartz function `u`. -/
theorem exists_eLpNorm_iteratedFDeriv_four_le_eLpNorm_laplacian_laplacian [Nontrivial V]
    {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) :
    ∃ C : ℝ≥0, ∀ u : 𝓢(V, F),
      eLpNorm (iteratedFDeriv ℝ 4 ⇑u) p volume ≤
        C * eLpNorm (⇑(Δ (Δ u) : 𝓢(V, F))) p volume := by
  set b := stdOrthonormalBasis ℝ V
  choose C hC using fun r : Fin 4 → Fin (finrank ℝ V) ↦
    exists_eLpNorm_lineDerivOp_four_le_eLpNorm_laplacian_laplacian (F := F)
      (b (r 0)) (b (r 1)) (b (r 2)) (b (r 3)) hp hp_top
  refine ⟨∑ r, C r, fun u ↦ (eLpNorm_iteratedFDeriv_le_sum_basis (k := 4) hp.le u).trans ?_⟩
  calc ∑ r : Fin 4 → Fin (finrank ℝ V), eLpNorm (⇑(∂^{fun j ↦ b (r j)} u : 𝓢(V, F))) p volume
      ≤ ∑ r, C r * eLpNorm (⇑(Δ (Δ u) : 𝓢(V, F))) p volume := Finset.sum_le_sum fun r _ ↦ by
        have hstep : ∂^{fun j ↦ b (r j)} u =
            ∂_{b (r 0)} (∂_{b (r 1)} (∂_{b (r 2)} (∂_{b (r 3)} u))) := by
          rw [LineDeriv.iteratedLineDerivOp_succ_left, LineDeriv.iteratedLineDerivOp_succ_left,
            LineDeriv.iteratedLineDerivOp_succ_left, LineDeriv.iteratedLineDerivOp_one]; rfl
        rw [hstep]; exact hC r u
    _ = (∑ r, C r : ℝ≥0) * eLpNorm (⇑(Δ (Δ u) : 𝓢(V, F))) p volume := by
        rw [ENNReal.ofNNReal_finsetSum, Finset.sum_mul]

/-- **Fourth-order Calderón–Zygmund estimate on real-valued Schwartz functions.** For `1 < p < ∞`
and any nontrivial finite-dimensional real inner product space `V`, there exists `C : ℝ≥0` such
that `‖D⁴ u‖_{Lᵖ} ≤ C ‖Δ² u‖_{Lᵖ}` for every real Schwartz function `u : 𝓢(V, ℝ)`. -/
theorem exists_eLpNorm_iteratedFDeriv_four_le_eLpNorm_laplacian_laplacian_real [Nontrivial V]
    {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) :
    ∃ C : ℝ≥0, ∀ u : 𝓢(V, ℝ),
      eLpNorm (iteratedFDeriv ℝ 4 ⇑u) p volume ≤
        C * eLpNorm (⇑(Δ (Δ u) : 𝓢(V, ℝ))) p volume := by
  obtain ⟨C, hC⟩ :=
    exists_eLpNorm_iteratedFDeriv_four_le_eLpNorm_laplacian_laplacian (V := V) (F := ℂ) hp hp_top
  refine ⟨C, fun u ↦ ?_⟩
  set ψ := u.postcompCLM Complex.ofRealCLM
  have hψ : ⇑ψ = Complex.ofRealCLM ∘ ⇑u := funext (SchwartzMap.postcompCLM_apply _ u)
  have hu4 : ContDiff ℝ 4 ⇑u := (u.smooth ⊤).of_le (by simp)
  have h₁ : eLpNorm (iteratedFDeriv ℝ 4 ⇑ψ) p volume = eLpNorm (iteratedFDeriv ℝ 4 ⇑u) p volume :=
    eLpNorm_congr_norm_ae ((ψ.smooth ⊤).continuous_iteratedFDeriv (by simp)).aestronglyMeasurable
      ((u.smooth ⊤).continuous_iteratedFDeriv (by simp)).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        rw [show ⇑ψ = Complex.ofRealLI ∘ ⇑u from funext fun y ↦ by simp [hψ]]
        exact Complex.ofRealLI.norm_iteratedFDeriv_comp_left hu4.contDiffAt le_rfl)
  have hΔψ : ⇑(Δ ψ : 𝓢(V, ℂ)) = Complex.ofRealCLM ∘ ⇑(Δ u : 𝓢(V, ℝ)) := funext fun x ↦ by
    rw [SchwartzMap.laplacian_apply, Function.comp_apply, SchwartzMap.laplacian_apply, hψ]
    exact (hu4.of_le (by norm_num)).contDiffAt.laplacian_CLM_comp_left
  have h₂ : eLpNorm (⇑(Δ (Δ ψ) : 𝓢(V, ℂ))) p volume = eLpNorm (⇑(Δ (Δ u) : 𝓢(V, ℝ))) p volume :=
    eLpNorm_congr_norm_ae (Δ (Δ ψ) : 𝓢(V, ℂ)).continuous.aestronglyMeasurable
      (Δ (Δ u) : 𝓢(V, ℝ)).continuous.aestronglyMeasurable (ae_of_all _ fun x ↦ by
        rw [SchwartzMap.laplacian_apply, SchwartzMap.laplacian_apply, hΔψ,
          show ⇑(Δ u : 𝓢(V, ℝ)) = Δ ⇑u from funext (SchwartzMap.laplacian_apply u),
          ((u.smooth ⊤).laplacian (m := 2) (by simp)).contDiffAt.laplacian_CLM_comp_left]; simp)
  rw [← h₁, ← h₂]; exact hC ψ

/-- **Biharmonic Calderón–Zygmund estimate on `EuclideanSpace ℝ (Fin d)`** for the pointwise
iterated Laplacian `Δ (Δ u)` (which is definitionally `TauCeti.PDE.biharmonic u`), for `0 < d`
and `1 < p < ∞`. -/
theorem exists_eLpNorm_iteratedFDeriv_four_le_eLpNorm_biharmonic_real {d : ℕ} (hd : 0 < d)
    {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) :
    ∃ C : ℝ≥0, ∀ u : 𝓢(EuclideanSpace ℝ (Fin d), ℝ),
      eLpNorm (iteratedFDeriv ℝ 4 ⇑u) p volume ≤
        C * eLpNorm (Δ (Δ (u : EuclideanSpace ℝ (Fin d) → ℝ))) p volume := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨C, hC⟩ := exists_eLpNorm_iteratedFDeriv_four_le_eLpNorm_laplacian_laplacian_real
    (V := EuclideanSpace ℝ (Fin d)) hp hp_top
  refine ⟨C, fun u ↦ ?_⟩
  have hbih : ⇑(Δ (Δ u) : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) = Δ (Δ ⇑u) := funext fun x ↦ by
    rw [SchwartzMap.laplacian_apply,
      show ⇑(Δ u : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) = Δ ⇑u from
        funext (SchwartzMap.laplacian_apply u)]
  rw [← hbih]; exact hC u

end BiharmonicSchwartz

/-! ### Part 2: Lifting to Whole-Space `W^{4,p}` -/

section BiharmonicContraction

/-- The continuous linear functional contracting a fourth-order iterated-gradient tensor
`T : IteratedGradient V 3 = V →L[ℝ] V →L[ℝ] V →L[ℝ] V` to the double trace
`∑ i, ∑ j, ⟪T (b i) (b i) (b j), b j⟫`, where `b = stdOrthonormalBasis ℝ V`.
For a `C⁴` function `u`, `biharmonicContraction V (iteratedGradientChain u 3 x) = Δ (Δ u) x`. -/
def biharmonicContraction (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] : IteratedGradient V 3 →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun T ↦
        let b := stdOrthonormalBasis ℝ V
        ∑ i, ∑ j, ⟪T (b i) (b i) (b j), b j⟫_ℝ
      map_add' := fun _ _ ↦ by simp [inner_add_left, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by simp [inner_smul_left, Finset.mul_sum] }

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

theorem biharmonicContraction_apply (T : IteratedGradient V 3) :
    biharmonicContraction V T =
      ∑ i, ∑ j, ⟪T (stdOrthonormalBasis ℝ V i) (stdOrthonormalBasis ℝ V i)
        (stdOrthonormalBasis ℝ V j), stdOrthonormalBasis ℝ V j⟫_ℝ := rfl

private lemma biharmonicContraction_iteratedGradientChain_three {f : V → ℝ}
    (hf : ContDiff ℝ 4 f) (x : V) :
    biharmonicContraction V (iteratedGradientChain f 3 x) = Δ (Δ f) x := by
  set b := stdOrthonormalBasis ℝ V
  have hΔ : Δ f = fun y ↦ traceCLM ℝ V (iteratedGradientChain f 1 y) := funext fun y ↦
    (laplacian_eq_trace_iteratedGradientChain_one f y).trans (traceCLM_apply _).symm
  have h1 : ContDiff ℝ 2 (iteratedGradientChain f 1) := contDiff_iff_contDiffAt.mpr fun y ↦
    contDiffAt_iteratedGradientChain hf.contDiffAt 1 (by norm_num)
  have h2 : ContDiff ℝ 1 (iteratedGradientChain f 2) := contDiff_iff_contDiffAt.mpr fun y ↦
    contDiffAt_iteratedGradientChain hf.contDiffAt 2 (by norm_num)
  let compL : (V →L[ℝ] IteratedGradient V 1) →L[ℝ] (V →L[ℝ] ℝ) :=
    ContinuousLinearMap.compL ℝ V (IteratedGradient V 1) ℝ (traceCLM ℝ V)
  have hfd1 : fderiv ℝ (fun y ↦ traceCLM ℝ V (iteratedGradientChain f 1 y)) =
      fun y ↦ (traceCLM ℝ V).comp (iteratedGradientChain f 2 y) := funext fun y ↦ by
    simpa [Function.comp_def, iteratedGradientChain_succ] using
      ((traceCLM ℝ V).hasFDerivAt.comp y (h1.differentiable (by norm_num) y).hasFDerivAt).fderiv
  have hfd2 : fderiv ℝ (fun y ↦ (traceCLM ℝ V).comp (iteratedGradientChain f 2 y)) x =
      compL.comp (iteratedGradientChain f 3 x) := by
    simpa [compL, Function.comp_def, iteratedGradientChain_succ] using
      (compL.hasFDerivAt.comp x (h2.differentiable (by norm_num) x).hasFDerivAt).fderiv
  have hΔ_diff : DifferentiableAt ℝ (fderiv ℝ (Δ f)) x := by
    rw [hΔ, hfd1]; exact compL.differentiableAt.comp x (h2.differentiable (by norm_num) x)
  rw [laplacian_eq_sum_fderiv_fderiv_apply b hΔ_diff, biharmonicContraction_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hinner : fderiv ℝ (fun y ↦ fderiv ℝ (Δ f) y (b i)) x (b i) =
      fderiv ℝ (fderiv ℝ (Δ f)) x (b i) (b i) := by
    rw [fderiv_clm_apply hΔ_diff (differentiableAt_const _)]; simp
  rw [hinner, hΔ, hfd1, hfd2, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.comp_apply,
    traceCLM_apply, LinearMap.trace_eq_sum_inner _ b]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [real_inner_comm]; rfl

end BiharmonicContraction

section BiharmonicW4p

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The strong biharmonic operator `Δ² : W^{4,p}(V) →L[ℝ] Lᵖ(V)` obtained by applying
`biharmonicContraction V` pointwise to the fourth weak derivative `Wkp.iteratedGradient 3 u`. -/
def biharmonicWeakLp (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Wkp (volume : Measure V) ⊤ p 4 →L[ℝ]
      Lp ℝ p ((volume : Measure V).restrict ((⊤ : Opens V) : Set V)) :=
  ((biharmonicContraction V).compLpL p _).comp
    (Wkp.iteratedGradientL (mu := (volume : Measure V)) (Omega := ⊤) (p := p) 3)

theorem biharmonicWeakLp_apply {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : Wkp (volume : Measure V) ⊤ p 4) :
    biharmonicWeakLp p u = (biharmonicContraction V).compLpL p _ (Wkp.iteratedGradient 3 u) := by
  rw [biharmonicWeakLp, ContinuousLinearMap.comp_apply, Wkp.iteratedGradientL_apply]

/-- For a test function `φ`, `biharmonicWeakLp p (Wkp.ofTestFunctionₗ 4 φ)` equals `Δ (Δ φ)`
almost everywhere. -/
theorem biharmonicWeakLp_ofTestFunctionₗ_ae_eq {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (φ : 𝓓((⊤ : Opens V), ℝ)) :
    (biharmonicWeakLp p (Wkp.ofTestFunctionₗ (mu := volume) (p := p) 4 φ) : V → ℝ)
      =ᵐ[(volume : Measure V).restrict ((⊤ : Opens V) : Set V)] Δ (Δ (φ : V → ℝ)) := by
  rw [biharmonicWeakLp_apply]
  filter_upwards [(biharmonicContraction V).coeFn_compLpL
      (Wkp.iteratedGradient 3 (Wkp.ofTestFunctionₗ (mu := volume) (p := p) 4 φ)),
    iteratedGradientTestFunctionLp_apply_ae (mu := volume) p 3 φ] with x hx h3
  rw [hx, Wkp.iteratedGradient_ofTestFunctionₗ 3 φ, h3, iteratedGradientTestFunction_def]
  exact biharmonicContraction_iteratedGradientChain_three (φ.contDiff.of_le (by simp)) x

/-- **Fourth-order Calderón–Zygmund estimate on `W^{4,p}(V)`.** For `1 < p < ∞` on any nontrivial
finite-dimensional real inner product space `V`, there exists `C : ℝ≥0` such that every
`u ∈ W^{4,p}(V)` satisfies `‖D⁴ u‖_{Lᵖ} ≤ C ‖Δ² u‖_{Lᵖ}`. -/
theorem exists_norm_iteratedGradient_three_le_biharmonicWeakLp [Nontrivial V]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) :
    ∃ C : ℝ≥0, ∀ u : Wkp (volume : Measure V) ⊤ p 4,
      ‖Wkp.iteratedGradient 3 u‖ ≤ C * ‖biharmonicWeakLp p u‖ := by
  obtain ⟨C, hC⟩ :=
    exists_eLpNorm_iteratedFDeriv_four_le_eLpNorm_laplacian_laplacian_real (V := V) hp hp_top
  refine ⟨C, fun u ↦ (Wkp.denseRange_ofTestFunctionₗ_top hp_top 4).induction_on u
    (isClosed_le ?_ ?_) fun φ ↦ ?_⟩
  · simp only [← Wkp.iteratedGradientL_apply]
    exact (Wkp.iteratedGradientL (mu := (volume : Measure V)) (Omega := ⊤) (p := p) 3
      ).continuous.norm
  · exact continuous_const.mul (biharmonicWeakLp (V := V) p).continuous.norm
  have hvol : (volume : Measure V).restrict ((⊤ : Opens V) : Set V) = volume := by
    rw [Opens.coe_top, Measure.restrict_univ]
  have hae := biharmonicWeakLp_ofTestFunctionₗ_ae_eq (V := V) (p := p) φ
  have hLfin : eLpNorm (Δ (Δ (φ : V → ℝ))) p volume ≠ (∞ : ℝ≥0∞) := by
    rw [← hvol, ← eLpNorm_congr_ae hae]; exact Lp.eLpNorm_ne_top _
  have hsch : eLpNorm (iteratedFDeriv ℝ 4 (φ : V → ℝ)) p volume ≤
      C * eLpNorm (Δ (Δ (φ : V → ℝ))) p volume := by
    set ψ := φ.hasCompactSupport.toSchwartzMap φ.contDiff
    have hcoe : ⇑ψ = φ := funext (HasCompactSupport.toSchwartzMap_toFun _ _)
    have hΔ1 : ⇑(Δ ψ : 𝓢(V, ℝ)) = Δ (φ : V → ℝ) := funext fun x ↦ by
      rw [SchwartzMap.laplacian_apply, hcoe]
    have hΔ2 : ⇑(Δ (Δ ψ) : 𝓢(V, ℝ)) = Δ (Δ (φ : V → ℝ)) := funext fun x ↦ by
      rw [SchwartzMap.laplacian_apply, hΔ1]
    have h := hC ψ; rwa [hcoe, hΔ2] at h
  rw [Wkp.norm_iteratedGradient_eq_lpNorm_of_contDiffOn 3 _ (φ.contDiff.of_le (by simp)).contDiffOn
      (by rw [Wkp.value_ofTestFunctionₗ]; exact testFunctionLp_apply_ae p φ),
    Lp.norm_eq_lpNorm_of_ae_eq hae, hvol, lpNorm, lpNorm]
  calc (eLpNorm (iteratedFDeriv ℝ 4 (φ : V → ℝ)) p volume).toReal
      ≤ ((C : ℝ≥0∞) * eLpNorm (Δ (Δ (φ : V → ℝ))) p volume).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hLfin) hsch
    _ = C * (eLpNorm (Δ (Δ (φ : V → ℝ))) p volume).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.coe_toReal]

private lemma lpNorm_iteratedFDeriv_interp_step {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (φ : 𝓓((⊤ : Opens V), ℝ)) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    lpNorm (iteratedFDeriv ℝ (k + 1) (φ : V → ℝ)) p volume ≤
      ε * lpNorm (iteratedFDeriv ℝ (k + 2) (φ : V → ℝ)) p volume +
        (finrank ℝ V : ℝ) ^ 2 / ε * lpNorm (iteratedFDeriv ℝ k (φ : V → ℝ)) p volume := by
  have hcd : ContDiff ℝ 2 (iteratedFDeriv ℝ k (φ : V → ℝ)) :=
    φ.contDiff.iteratedFDeriv_right (m := (2 : ℕ)) (by simp)
  have hraw := hcd.eLpNorm_fderiv_le (p := p) (mu := volume) Fact.out hε
  have h_eq1 : eLpNorm (fderiv ℝ (iteratedFDeriv ℝ k (φ : V → ℝ))) p volume =
      eLpNorm (iteratedFDeriv ℝ (k + 1) (φ : V → ℝ)) p volume :=
    eLpNorm_congr_norm_ae (hcd.continuous_fderiv (by norm_num)).aestronglyMeasurable
      (φ.contDiff.continuous_iteratedFDeriv (by simp)).aestronglyMeasurable (ae_of_all _ fun x ↦ by
        rw [← norm_iteratedFDeriv_one (f := iteratedFDeriv ℝ k (φ : V → ℝ)),
          norm_iteratedFDeriv_iteratedFDeriv, add_comm])
  have h_eq2 : eLpNorm (fderiv ℝ (fderiv ℝ (iteratedFDeriv ℝ k (φ : V → ℝ)))) p volume =
      eLpNorm (iteratedFDeriv ℝ (k + 2) (φ : V → ℝ)) p volume :=
    eLpNorm_congr_norm_ae
      ((hcd.fderiv_right (m := 1) (by norm_num)).continuous_fderiv
        (by norm_num)).aestronglyMeasurable
      (φ.contDiff.continuous_iteratedFDeriv (by simp)).aestronglyMeasurable (ae_of_all _ fun x ↦ by
        rw [← norm_iteratedFDeriv_one (f := fderiv ℝ (iteratedFDeriv ℝ k (φ : V → ℝ))),
          norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_iteratedFDeriv, add_comm])
  rw [h_eq1, h_eq2] at hraw
  have hfin : ∀ m : ℕ, eLpNorm (iteratedFDeriv ℝ m (φ : V → ℝ)) p volume ≠ (∞ : ℝ≥0∞) := fun m ↦
    ((φ.contDiff.continuous_iteratedFDeriv (by simp)).memLp_of_hasCompactSupport
      (φ.hasCompactSupport.iteratedFDeriv m)).eLpNorm_ne_top
  have hf2 := hfin (k + 2); have hf0 := hfin k
  calc lpNorm (iteratedFDeriv ℝ (k + 1) (φ : V → ℝ)) p volume
      ≤ (ENNReal.ofReal ε * eLpNorm (iteratedFDeriv ℝ (k + 2) (φ : V → ℝ)) p volume +
          ENNReal.ofReal ((finrank ℝ V : ℝ) ^ 2 / ε) *
            eLpNorm (iteratedFDeriv ℝ k (φ : V → ℝ)) p volume).toReal :=
        ENNReal.toReal_mono (by finiteness) hraw
    _ = ε * lpNorm (iteratedFDeriv ℝ (k + 2) (φ : V → ℝ)) p volume +
          (finrank ℝ V : ℝ) ^ 2 / ε * lpNorm (iteratedFDeriv ℝ k (φ : V → ℝ)) p volume := by
        rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul,
          ENNReal.toReal_mul, ENNReal.toReal_ofReal hε.le,
          ENNReal.toReal_ofReal (by positivity), lpNorm, lpNorm]

private lemma sum_five_le_of_interp {K M0 M1 M2 M3 M4 : ℝ}
    (hK : 1 ≤ K) (hM0 : 0 ≤ M0) (hM4 : 0 ≤ M4)
    (h34 : M3 ≤ M4 + K * M2) (h23 : M2 ≤ (1 / (2 * K)) * M3 + (2 * K ^ 2) * M1)
    (h12 : M1 ≤ (1 / (8 * K ^ 2)) * M2 + (8 * K ^ 3) * M0) :
    M0 + M1 + M2 + M3 + M4 ≤ 150 * K ^ 6 * M0 + (10 + 4 * K) * M4 := by
  have hKpos : 0 < K := by linarith
  have hM2_step : M2 ≤ (1 / (2 * K)) * (M4 + K * M2) +
      (2 * K ^ 2) * ((1 / (8 * K ^ 2)) * M2 + 8 * K ^ 3 * M0) :=
    h23.trans (add_le_add (mul_le_mul_of_nonneg_left h34 (by positivity))
      (mul_le_mul_of_nonneg_left h12 (by positivity)))
  have hsimp1 : (1 / (2 * K)) * (M4 + K * M2) = (1 / (2 * K)) * M4 + (1 / 2) * M2 := by field_simp
  have hsimp2 : (2 * K ^ 2) * ((1 / (8 * K ^ 2)) * M2 + 8 * K ^ 3 * M0) =
      (1 / 4) * M2 + 16 * K ^ 5 * M0 := by field_simp; ring
  rw [hsimp1, hsimp2] at hM2_step
  have h12K : (1 / (2 * K)) * M4 ≤ (1 / 2) * M4 := by
    have : 1 / (2 * K) ≤ 1 / 2 := (div_le_div_iff₀ (by positivity) (by norm_num)).2 (by linarith)
    nlinarith
  have hM2 : M2 ≤ 2 * M4 + 64 * K ^ 5 * M0 := by linarith
  have hM3 : M3 ≤ (1 + 2 * K) * M4 + 64 * K ^ 6 * M0 := by nlinarith
  have hM1_step : M1 ≤ (1 / (8 * K ^ 2)) * (2 * M4 + 64 * K ^ 5 * M0) + 8 * K ^ 3 * M0 :=
    h12.trans (by gcongr)
  rw [show (1 / (8 * K ^ 2)) * (2 * M4 + 64 * K ^ 5 * M0) + 8 * K ^ 3 * M0 =
      (1 / (4 * K ^ 2)) * M4 + 16 * K ^ 3 * M0 by field_simp; ring] at hM1_step
  have h14K : (1 / (4 * K ^ 2)) * M4 ≤ (1 / 4) * M4 := by
    have : 1 / (4 * K ^ 2) ≤ 1 / 4 :=
      (div_le_div_iff₀ (by positivity) (by norm_num)).2 (by nlinarith)
    nlinarith
  have hM1 : M1 ≤ (1 / 4) * M4 + 16 * K ^ 3 * M0 := by linarith
  have hK1 : 1 ≤ K ^ 6 := one_le_pow₀ hK
  have hK3 : K ^ 3 ≤ K ^ 6 := by nlinarith [one_le_pow₀ (n := 3) hK]
  have hK5 : K ^ 5 ≤ K ^ 6 := by nlinarith [one_le_pow₀ (n := 5) hK]
  nlinarith

/-- **Full `W^{4,p}(V)` biharmonic a priori estimate.** For `1 < p < ∞` on any nontrivial
finite-dimensional real inner product space `V`, there exists `C > 0` such that every
`u ∈ W^{4,p}(V)` satisfies `‖u‖_{W^{4,p}} ≤ C * (‖u‖_{Lᵖ} + ‖Δ² u‖_{Lᵖ})`. -/
theorem exists_norm_wkp_four_le_mul_add_biharmonic [Nontrivial V]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : Wkp (volume : Measure V) ⊤ p 4,
      ‖u‖ ≤ C * (‖Wkp.value 4 u‖ + ‖biharmonicWeakLp p u‖) := by
  obtain ⟨C₄, hC₄⟩ :=
    exists_norm_iteratedGradient_three_le_biharmonicWeakLp (V := V) (p := p) hp hp_top
  set n : ℝ := (finrank ℝ V : ℝ); set K : ℝ := 1 + n ^ 2
  have hK : 1 ≤ K := by linarith [sq_nonneg n]
  have hKpos : 0 < K := by linarith
  set C : ℝ := 150 * K ^ 6 * (1 + C₄)
  refine ⟨C, by positivity, fun u ↦ (Wkp.denseRange_ofTestFunctionₗ_top hp_top 4).induction_on u
    (isClosed_le continuous_norm ?_) fun φ ↦ ?_⟩
  · simp only [← Wkp.valueL_apply]
    exact continuous_const.mul
      ((Wkp.valueL (mu := (volume : Measure V)) (Omega := ⊤) (p := p) 4).continuous.norm.add
        (biharmonicWeakLp (V := V) p).continuous.norm)
  set u := Wkp.ofTestFunctionₗ (mu := volume) (p := p) 4 φ
  have hvol : (volume : Measure V).restrict ((⊤ : Opens V) : Set V) = volume := by
    rw [Opens.coe_top, Measure.restrict_univ]
  have hφ4 : ContDiff ℝ 4 (φ : V → ℝ) := φ.contDiff.of_le (by simp)
  have hval : (Wkp.value 4 u : V → ℝ) =ᵐ[(volume : Measure V).restrict ((⊤ : Opens V) : Set V)]
      (φ : V → ℝ) := by rw [Wkp.value_ofTestFunctionₗ]; exact testFunctionLp_apply_ae p φ
  set M0 := lpNorm (φ : V → ℝ) p volume; set M1 := lpNorm (iteratedFDeriv ℝ 1 (φ : V → ℝ)) p volume
  set M2 := lpNorm (iteratedFDeriv ℝ 2 (φ : V → ℝ)) p volume
  set M3 := lpNorm (iteratedFDeriv ℝ 3 (φ : V → ℝ)) p volume
  set M4 := lpNorm (iteratedFDeriv ℝ 4 (φ : V → ℝ)) p volume
  have hM0_nn : 0 ≤ M0 := ENNReal.toReal_nonneg; have hM1_nn : 0 ≤ M1 := ENNReal.toReal_nonneg
  have hM2_nn : 0 ≤ M2 := ENNReal.toReal_nonneg; have hM4_nn : 0 ≤ M4 := ENNReal.toReal_nonneg
  have hM0_eq : ‖Wkp.value 4 u‖ = M0 := by rw [Lp.norm_eq_lpNorm_of_ae_eq hval, hvol]
  have hM0_iter : lpNorm (iteratedFDeriv ℝ 0 (φ : V → ℝ)) p volume = M0 := by
    simp only [M0, lpNorm]; congr 1
    exact eLpNorm_congr_norm_ae (hφ4.continuous_iteratedFDeriv (by simp)).aestronglyMeasurable
      φ.contDiff.continuous.aestronglyMeasurable (ae_of_all _ fun _ ↦ norm_iteratedFDeriv_zero)
  have h34 : M3 ≤ M4 + K * M2 := by
    have := lpNorm_iteratedFDeriv_interp_step (p := p) φ 2 one_pos; nlinarith
  have h23 : M2 ≤ (1 / (2 * K)) * M3 + (2 * K ^ 2) * M1 := by
    have := lpNorm_iteratedFDeriv_interp_step (p := p) φ 1 (ε := 1 / (2 * K)) (by positivity)
    have hdiv : n ^ 2 / (1 / (2 * K)) ≤ 2 * K ^ 2 := by rw [div_div_eq_mul_div, div_one]; nlinarith
    nlinarith
  have h12 : M1 ≤ (1 / (8 * K ^ 2)) * M2 + (8 * K ^ 3) * M0 := by
    have := lpNorm_iteratedFDeriv_interp_step (p := p) φ 0 (ε := 1 / (8 * K ^ 2)) (by positivity)
    rw [hM0_iter] at this
    have hdiv : n ^ 2 / (1 / (8 * K ^ 2)) ≤ 8 * K ^ 3 := by
      rw [div_div_eq_mul_div, div_one]; nlinarith [sq_nonneg K]
    nlinarith
  have hsum := Wkp.norm_le_sum_lpNorm_iteratedFDeriv_of_contDiffOn 4 u hφ4.contDiffOn hval
  rw [hvol, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one, hM0_iter] at hsum
  have hM4_eq : ‖Wkp.iteratedGradient 3 u‖ = M4 := by
    rw [Wkp.norm_iteratedGradient_eq_lpNorm_of_contDiffOn 3 u hφ4.contDiffOn hval, hvol]
  have hM4_bih : M4 ≤ C₄ * ‖biharmonicWeakLp p u‖ := hM4_eq ▸ hC₄ u
  have hK6 : 10 + 4 * K ≤ 150 * K ^ 6 := by
    have := one_le_pow₀ (n := 6) hK; have : K ≤ K ^ 6 := by nlinarith [one_le_pow₀ (n := 5) hK]
    linarith
  have hC_ge1 : 150 * K ^ 6 ≤ C := by dsimp only [C]; nlinarith [C₄.coe_nonneg, pow_pos hKpos 6]
  have hC_ge2 : (10 + 4 * K) * C₄ ≤ C := by
    dsimp only [C]; nlinarith [C₄.coe_nonneg, pow_pos hKpos 6]
  have hbih_nn : 0 ≤ ‖biharmonicWeakLp p u‖ := norm_nonneg _
  calc ‖u‖ ≤ M0 + M1 + M2 + M3 + M4 := hsum
    _ ≤ 150 * K ^ 6 * M0 + (10 + 4 * K) * M4 := sum_five_le_of_interp hK hM0_nn hM4_nn h34 h23 h12
    _ ≤ C * M0 + (10 + 4 * K) * (C₄ * ‖biharmonicWeakLp p u‖) := by gcongr
    _ ≤ C * (‖Wkp.value 4 u‖ + ‖biharmonicWeakLp p u‖) := by rw [hM0_eq, mul_add]; nlinarith

end BiharmonicW4p

/-! ### Part 3: Sectorial Resolvent Multiplier Estimates for `Δ² + λ` -/

section SectorialResolvent

/-- **Elementary sectorial lower bound.** If `a ≥ 0` and `0 ≤ λ.re`, then
`(1 / √2) * (a + ‖λ‖) ≤ ‖(a : ℂ) + λ‖`. -/
theorem norm_add_sectorial_ge {a : ℝ} (ha : 0 ≤ a) {lam : ℂ} (hre : 0 ≤ lam.re) :
    (1 / Real.sqrt 2) * (a + ‖lam‖) ≤ ‖(a : ℂ) + lam‖ := by
  have hsq : (a + ‖lam‖) ^ 2 ≤ 2 * ‖(a : ℂ) + lam‖ ^ 2 := by
    have hnorm : ‖(a : ℂ) + lam‖ ^ 2 = a ^ 2 + 2 * a * lam.re + ‖lam‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im, zero_add]
      ring
    nlinarith [sq_nonneg (a - ‖lam‖), mul_nonneg (by positivity : 0 ≤ 2 * a) hre]
  rw [one_div, inv_mul_le_iff₀ (Real.sqrt_pos.2 (by norm_num)),
    ← Real.sqrt_sq (by positivity : 0 ≤ a + ‖lam‖),
    ← Real.sqrt_sq (norm_nonneg ((a : ℂ) + lam)), ← Real.sqrt_mul (by norm_num)]
  exact Real.sqrt_le_sqrt hsq

/-- Nonvanishing of `(a : ℂ) + lam` whenever `a ≥ 0`, `0 ≤ lam.re`, and `a ≠ 0 ∨ lam ≠ 0`. -/
theorem add_sectorial_ne_zero {a : ℝ} (ha : 0 ≤ a) {lam : ℂ} (hre : 0 ≤ lam.re)
    (hne : a ≠ 0 ∨ lam ≠ 0) : (a : ℂ) + lam ≠ 0 := fun h0 ↦ by
  have h := norm_add_sectorial_ge ha hre; rw [h0, norm_zero] at h
  have hpos : 0 < a + ‖lam‖ := hne.elim
    (fun ha' ↦ by linarith [lt_of_le_of_ne ha ha'.symm, norm_nonneg lam])
    (fun hl' ↦ by linarith [norm_pos_iff.2 hl'])
  linarith [show 0 < (1 / Real.sqrt 2) * (a + ‖lam‖) by positivity]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The Mihlin symbol of `‖λ‖ ^ (1 - k / 4) • ∂^{v} (Δ² + λ)⁻¹`, defined for `k ≤ 4`,
`v : Fin k → V`, and `λ : ℂ`:
`ξ ↦ (‖λ‖ ^ (1 - k / 4) : ℝ) * (∏ j, 2π i ⟪ξ, v j⟫) / ((2π ‖ξ‖)⁴ + λ)`. -/
def biharmonicResolventSymbol {k : ℕ} (v : Fin k → V) (lam : ℂ) (ξ : V) : ℂ :=
  ((‖lam‖ ^ ((1 : ℝ) - (k : ℝ) / 4) : ℝ) : ℂ) *
    (∏ j : Fin k, (2 * π * Complex.I) * (⟪ξ, v j⟫ : ℂ)) /
      ((((2 * π * ‖ξ‖) ^ 4 : ℝ) : ℂ) + lam)

theorem biharmonicResolventSymbol_def {k : ℕ} (v : Fin k → V) (lam : ℂ) (ξ : V) :
    biharmonicResolventSymbol v lam ξ =
      ((‖lam‖ ^ ((1 : ℝ) - (k : ℝ) / 4) : ℝ) : ℂ) *
        (∏ j : Fin k, (2 * π * Complex.I) * (⟪ξ, v j⟫ : ℂ)) /
          ((((2 * π * ‖ξ‖) ^ 4 : ℝ) : ℂ) + lam) := rfl

/-- Rescaling identity: writing `λ = ‖λ‖ • u₀` with `‖u₀‖ = 1` and `s = ‖λ‖ ^ (-1 / 4)`, we have
`biharmonicResolventSymbol v λ ξ = biharmonicResolventSymbol v u₀ (s • ξ)`. -/
theorem biharmonicResolventSymbol_eq_rescaled {k : ℕ} (v : Fin k → V) {lam : ℂ} (hlam : lam ≠ 0)
    (ξ : V) :
    biharmonicResolventSymbol v lam ξ =
      biharmonicResolventSymbol v (((‖lam‖ : ℝ)⁻¹ : ℝ) • lam)
        ((‖lam‖ ^ (-(1 / 4 : ℝ))) • ξ) := by
  have hr : 0 < ‖lam‖ := norm_pos_iff.2 hlam
  set r : ℝ := ‖lam‖; set u₀ : ℂ := (r⁻¹ : ℝ) • lam; set s : ℝ := r ^ (-(1 / 4 : ℝ))
  have hs_pos : 0 < s := Real.rpow_pos_of_pos hr _
  have hu0_norm : ‖u₀‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le), inv_mul_cancel₀ hr.ne']
  have hlam_eq : lam = (r : ℂ) * u₀ := by
    simp only [u₀, Complex.real_smul, Complex.ofReal_inv]
    field_simp [Complex.ofReal_ne_zero.2 hr.ne']
  have hs4 : s ^ 4 = r⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]; norm_num [Real.rpow_neg_one]
  have hsk : (r ^ ((1 : ℝ) - (k : ℝ) / 4) : ℝ) * r⁻¹ = s ^ k := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hr, ← Real.rpow_natCast s, ← Real.rpow_mul hr.le]
    congr 1; ring
  rw [biharmonicResolventSymbol_def, biharmonicResolventSymbol_def, hu0_norm, Real.one_rpow,
    Complex.ofReal_one, one_mul, prod_fourier_inner_smul]
  have hden : (((2 * π * ‖s • ξ‖) ^ 4 : ℝ) : ℂ) + u₀ =
      ((r⁻¹ : ℝ) : ℂ) * ((((2 * π * ‖ξ‖) ^ 4 : ℝ) : ℂ) + lam) := by
    rw [norm_smul, Real.norm_of_nonneg hs_pos.le,
      show (2 * π * (s * ‖ξ‖)) ^ 4 = r⁻¹ * (2 * π * ‖ξ‖) ^ 4 by rw [← hs4]; ring,
      Complex.ofReal_mul, hlam_eq]
    simp only [Complex.ofReal_inv]; field_simp [Complex.ofReal_ne_zero.2 hr.ne']
  rw [hden, show ((s ^ k : ℝ) : ℂ) = ((r ^ ((1 : ℝ) - (k : ℝ) / 4) : ℝ) : ℂ) * ((r⁻¹ : ℝ) : ℂ)
      by exact_mod_cast hsk.symm,
    show ((r ^ ((1 : ℝ) - (k : ℝ) / 4) : ℝ) : ℂ) * ((r⁻¹ : ℝ) : ℂ) *
      ∏ j : Fin k, (2 * π * Complex.I) * (⟪ξ, v j⟫ : ℂ) =
      ((r⁻¹ : ℝ) : ℂ) * (((r ^ ((1 : ℝ) - (k : ℝ) / 4) : ℝ) : ℂ) *
        ∏ j : Fin k, (2 * π * Complex.I) * (⟪ξ, v j⟫ : ℂ)) by ring,
    mul_div_mul_left _ _ (Complex.ofReal_ne_zero.2 (inv_ne_zero hr.ne'))]

/-- Pointwise bound on `biharmonicResolventSymbol` for `k ≤ 4`, `0 ≤ lam.re`, `lam ≠ 0`,
independent of `lam` and `ξ`. -/
theorem norm_biharmonicResolventSymbol_le {k : ℕ} (hk : k ≤ 4) (v : Fin k → V) {lam : ℂ}
    (hre : 0 ≤ lam.re) (hlam : lam ≠ 0) (ξ : V) :
    ‖biharmonicResolventSymbol v lam ξ‖ ≤ Real.sqrt 2 * ∏ j : Fin k, ‖v j‖ := by
  have hr : 0 < ‖lam‖ := norm_pos_iff.2 hlam
  set a : ℝ := (2 * π * ‖ξ‖) ^ 4
  have ha : 0 ≤ a := by positivity
  have hden := norm_add_sectorial_ge ha hre
  have hden_pos : 0 < ‖(a : ℂ) + lam‖ := norm_pos_iff.2 (add_sectorial_ne_zero ha hre (Or.inr hlam))
  rw [biharmonicResolventSymbol_def, norm_div, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg hr.le _), norm_prod, div_le_iff₀ hden_pos]
  have ham : ‖lam‖ ^ ((1 : ℝ) - (k : ℝ) / 4) * (2 * π * ‖ξ‖) ^ k ≤ a + ‖lam‖ := by
    set M : ℝ := max a ‖lam‖
    have hMpos : 0 < M := lt_of_lt_of_le hr (le_max_right _ _)
    have h1 : ‖lam‖ ^ ((1 : ℝ) - (k : ℝ) / 4) ≤ M ^ ((1 : ℝ) - (k : ℝ) / 4) :=
      Real.rpow_le_rpow hr.le (le_max_right _ _) (by
        have hk4 : (k : ℝ) ≤ 4 := by exact_mod_cast hk
        linarith)
    have h2 : (2 * π * ‖ξ‖) ^ k ≤ M ^ ((k : ℝ) / 4) := by
      have hpow : (2 * π * ‖ξ‖) ^ k = a ^ ((k : ℝ) / 4) := by
        dsimp only [a]
        rw [← Real.rpow_natCast (2 * π * ‖ξ‖) 4, ← Real.rpow_mul (by positivity),
          ← Real.rpow_natCast]; congr 1; ring
      rw [hpow]; exact Real.rpow_le_rpow ha (le_max_left _ _) (by positivity)
    calc ‖lam‖ ^ ((1 : ℝ) - (k : ℝ) / 4) * (2 * π * ‖ξ‖) ^ k
        ≤ M ^ ((1 : ℝ) - (k : ℝ) / 4) * M ^ ((k : ℝ) / 4) := by gcongr
      _ = M ^ (((1 : ℝ) - (k : ℝ) / 4) + (k : ℝ) / 4) := (Real.rpow_add hMpos _ _).symm
      _ = M := by ring_nf; exact Real.rpow_one M
      _ ≤ a + ‖lam‖ := max_le (by linarith) (by linarith)
  have hsqrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hvp : 0 ≤ ∏ j : Fin k, ‖v j‖ := Finset.prod_nonneg fun _ _ ↦ norm_nonneg _
  calc ‖lam‖ ^ ((1 : ℝ) - (k : ℝ) / 4) * ∏ j : Fin k, ‖(2 * π * Complex.I) * (⟪ξ, v j⟫ : ℂ)‖
      ≤ ‖lam‖ ^ ((1 : ℝ) - (k : ℝ) / 4) * ((2 * π * ‖ξ‖) ^ k * ∏ j : Fin k, ‖v j‖) := by
        gcongr; exact norm_prod_fourier_inner_le v ξ
    _ = (‖lam‖ ^ ((1 : ℝ) - (k : ℝ) / 4) * (2 * π * ‖ξ‖) ^ k) * ∏ j : Fin k, ‖v j‖ := by ring
    _ ≤ (a + ‖lam‖) * ∏ j : Fin k, ‖v j‖ := by gcongr
    _ = Real.sqrt 2 * ((1 / Real.sqrt 2) * (a + ‖lam‖)) * ∏ j : Fin k, ‖v j‖ := by
        field_simp [hsqrt2.ne']
    _ ≤ Real.sqrt 2 * ‖(a : ℂ) + lam‖ * ∏ j : Fin k, ‖v j‖ := by gcongr
    _ = Real.sqrt 2 * (∏ j : Fin k, ‖v j‖) * ‖(a : ℂ) + lam‖ := by ring

/-- Smoothness of `biharmonicResolventSymbol v lam` on all of `V` for `0 ≤ lam.re`, `lam ≠ 0`. -/
theorem contDiff_biharmonicResolventSymbol {k : ℕ} (v : Fin k → V) {lam : ℂ}
    (hre : 0 ≤ lam.re) (hlam : lam ≠ 0) :
    ContDiff ℝ ∞ (biharmonicResolventSymbol v lam) := by
  have hnorm4 : ContDiff ℝ ∞ (fun ξ : V ↦ (((2 * π * ‖ξ‖) ^ 4 : ℝ) : ℂ)) := by
    rw [show (fun ξ : V ↦ (((2 * π * ‖ξ‖) ^ 4 : ℝ) : ℂ)) =
        fun ξ : V ↦ (((2 * π) ^ 4 * (‖ξ‖ ^ 2) ^ 2 : ℝ) : ℂ) by ext ξ; congr 1; ring]
    exact Complex.ofRealCLM.contDiff.comp (contDiff_const.mul ((contDiff_norm_sq ℝ).pow 2))
  have hnum : ContDiff ℝ ∞ (fun ξ : V ↦ ((‖lam‖ ^ ((1 : ℝ) - (k : ℝ) / 4) : ℝ) : ℂ) *
      ∏ j : Fin k, (2 * π * Complex.I) * (⟪ξ, v j⟫ : ℂ)) :=
    contDiff_const.mul (contDiff_prod fun j _ ↦
      contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_id.inner ℝ contDiff_const)))
  exact contDiff_iff_contDiffAt.2 fun ξ ↦
    contDiffAt_complex_div hnum.contDiffAt (hnorm4.add contDiff_const).contDiffAt
      (add_sectorial_ne_zero (by positivity) hre (Or.inr hlam))

private def homogenizedResolventSymbol {k : ℕ} (v : Fin k → V) (p : ℝ × (ℝ × V)) : ℂ :=
  ((p.2.1 ^ (4 - k) : ℝ) : ℂ) *
    (∏ j : Fin k, (2 * π * Complex.I) * (⟪p.2.2, v j⟫ : ℂ)) /
      ((((2 * π * ‖p.2.2‖) ^ 4 : ℝ) : ℂ) + ((p.2.1 ^ 4 : ℝ) : ℂ) * sectorialUnit p.1)

private lemma contDiffOn_homogenizedResolventSymbol {k : ℕ} (v : Fin k → V) :
    ContDiffOn ℝ ∞ (homogenizedResolventSymbol v) {p | p.2 ≠ 0} := by
  have hnum : ContDiff ℝ ∞ (fun p : ℝ × (ℝ × V) ↦ ((p.2.1 ^ (4 - k) : ℝ) : ℂ) *
      (∏ j : Fin k, (2 * π * Complex.I) * (⟪p.2.2, v j⟫ : ℂ))) :=
    (Complex.ofRealCLM.contDiff.comp ((contDiff_fst.comp contDiff_snd).pow (4 - k))).mul
      (contDiff_prod fun j _ ↦ contDiff_const.mul
        (Complex.ofRealCLM.contDiff.comp ((contDiff_snd.comp contDiff_snd).inner ℝ contDiff_const)))
  have hden : ContDiff ℝ ∞ (fun p : ℝ × (ℝ × V) ↦
      ((((2 * π * ‖p.2.2‖) ^ 4 : ℝ) : ℂ) + ((p.2.1 ^ 4 : ℝ) : ℂ) * sectorialUnit p.1)) := by
    have hnorm4 : ContDiff ℝ ∞ (fun p : ℝ × (ℝ × V) ↦ (((2 * π * ‖p.2.2‖) ^ 4 : ℝ) : ℂ)) := by
      rw [show (fun p : ℝ × (ℝ × V) ↦ (((2 * π * ‖p.2.2‖) ^ 4 : ℝ) : ℂ)) =
          fun p ↦ (((2 * π) ^ 4 * (‖p.2.2‖ ^ 2) ^ 2 : ℝ) : ℂ) by ext p; congr 1; ring]
      exact Complex.ofRealCLM.contDiff.comp
        (contDiff_const.mul (((contDiff_norm_sq ℝ).comp (contDiff_snd.comp contDiff_snd)).pow 2))
    exact hnorm4.add ((Complex.ofRealCLM.contDiff.comp ((contDiff_fst.comp contDiff_snd).pow 4)).mul
      (contDiff_sectorialUnit.comp contDiff_fst))
  intro ⟨θ, t, ξ⟩ hp
  have hre' : 0 ≤ (((t ^ 4 : ℝ) : ℂ) * sectorialUnit θ).re := by
    rw [Complex.re_ofReal_mul]; exact mul_nonneg (by positivity) (sectorialUnit_re_nonneg θ)
  have hne : (2 * π * ‖ξ‖) ^ 4 ≠ 0 ∨ ((t ^ 4 : ℝ) : ℂ) * sectorialUnit θ ≠ 0 := by
    by_cases hξ : ξ = 0
    · exact Or.inr (mul_ne_zero (Complex.ofReal_ne_zero.2
        (pow_ne_zero 4 fun ht0 ↦ hp (Prod.ext ht0 hξ))) (sectorialUnit_ne_zero θ))
    · exact Or.inl (pow_ne_zero 4 (by positivity))
  exact (contDiffAt_complex_div hnum.contDiffAt hden.contDiffAt
    (add_sectorial_ne_zero (by positivity) hre' hne)).contDiffWithinAt

private lemma homogenizedResolventSymbol_smul {k : ℕ} (hk : k ≤ 4) (v : Fin k → V)
    (θ : ℝ) (z : ℝ × V) {s : ℝ} (hs : 0 < s) :
    homogenizedResolventSymbol v (θ, s • z) =
      s ^ (0 : ℝ) • homogenizedResolventSymbol v (θ, z) := by
  rcases z with ⟨t, ξ⟩
  simp only [Real.rpow_zero, one_smul, homogenizedResolventSymbol, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul]
  have hnum_eq : (((s * t) ^ (4 - k) : ℝ) : ℂ) *
      ∏ j : Fin k, (2 * π * Complex.I) * (⟪s • ξ, v j⟫ : ℂ) =
      ((s ^ 4 : ℝ) : ℂ) * (((t ^ (4 - k) : ℝ) : ℂ) *
        ∏ j : Fin k, (2 * π * Complex.I) * (⟪ξ, v j⟫ : ℂ)) := by
    rw [prod_fourier_inner_smul, mul_pow, Complex.ofReal_mul]
    have hpow : (s : ℂ) ^ (4 - k) * (s : ℂ) ^ k = (s : ℂ) ^ 4 := by
      rw [← pow_add, Nat.sub_add_cancel hk]
    simp only [Complex.ofReal_pow]
    linear_combination (t : ℂ) ^ (4 - k) *
      (∏ j : Fin k, (2 * π * Complex.I) * (⟪ξ, v j⟫ : ℂ)) * hpow
  have hden_eq : (((2 * π * ‖s • ξ‖) ^ 4 : ℝ) : ℂ) + (((s * t) ^ 4 : ℝ) : ℂ) * sectorialUnit θ =
      ((s ^ 4 : ℝ) : ℂ) *
        ((((2 * π * ‖ξ‖) ^ 4 : ℝ) : ℂ) + ((t ^ 4 : ℝ) : ℂ) * sectorialUnit θ) := by
    rw [norm_smul, Real.norm_of_nonneg hs.le]; push_cast; ring
  rw [hnum_eq, hden_eq, mul_div_mul_left _ _ (Complex.ofReal_ne_zero.2 (pow_ne_zero 4 hs.ne'))]

/-- **Uniform Mihlin derivative bound for `biharmonicResolventSymbol`.** For `k ≤ 4` and any order
`N`, there exists `A : ℝ≥0` independent of `λ` (`0 ≤ λ.re`, `λ ≠ 0`) such that
`‖Dᵐ (biharmonicResolventSymbol v λ) ξ‖ ≤ A / ‖ξ‖ᵐ` for all `m ≤ N` and `ξ ≠ 0`. -/
theorem exists_norm_iteratedFDeriv_biharmonicResolventSymbol_le [FiniteDimensional ℝ V]
    {k : ℕ} (hk : k ≤ 4) (v : Fin k → V) (N : ℕ) :
    ∃ A : ℝ≥0, ∀ {lam : ℂ}, 0 ≤ lam.re → lam ≠ 0 →
      ∀ m ≤ N, ∀ ξ : V, ξ ≠ 0 →
        ‖iteratedFDeriv ℝ m (biharmonicResolventSymbol v lam) ξ‖ ≤ A / ‖ξ‖ ^ m := by
  have hH_cd := contDiffOn_homogenizedResolventSymbol v
  have hbd : ∀ m ≤ N, ∃ C : ℝ, 0 ≤ C ∧ ∀ θ ∈ Icc (-(π / 2)) (π / 2), ∀ η : V, η ≠ 0 →
      ‖iteratedFDeriv ℝ m (biharmonicResolventSymbol v (sectorialUnit θ)) η‖ ≤ C / ‖η‖ ^ m := by
    intro m _
    obtain ⟨C, hC0, hC⟩ := exists_norm_iteratedFDeriv_le_of_smul_snd_eq
      (K := Icc (-(π / 2)) (π / 2)) isCompact_Icc hH_cd
      (fun θ z _ s hs ↦ homogenizedResolventSymbol_smul hk v θ z hs) (k := m) (mod_cast le_top)
    refine ⟨C, hC0, fun θ hθ η hη ↦ ?_⟩
    have hU : IsOpen {p : ℝ × (ℝ × V) | p.2 ≠ 0} := isOpen_ne_fun continuous_snd continuous_const
    let ι : V →L[ℝ] ℝ × (ℝ × V) :=
      (ContinuousLinearMap.inr ℝ ℝ (ℝ × V)).comp (ContinuousLinearMap.inr ℝ ℝ V)
    have heq_fun : biharmonicResolventSymbol v (sectorialUnit θ) =
        fun y : V ↦ homogenizedResolventSymbol v ((θ, ((1 : ℝ), (0 : V))) + ι y) := by
      ext y; simp [biharmonicResolventSymbol_def, homogenizedResolventSymbol, norm_sectorialUnit, ι]
    have hnorm_pos : 0 < ‖η‖ := norm_pos_iff.2 hη
    have hnorm_ge : ‖η‖ ≤ ‖((1 : ℝ), η)‖ := le_max_right _ _
    have hnorm_pair_pos : 0 < ‖((1 : ℝ), η)‖ := lt_of_lt_of_le hnorm_pos hnorm_ge
    rw [heq_fun, div_eq_mul_inv, ← inv_pow]
    refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun w ↦ ?_
    have hmem : (θ, ((1 : ℝ), (0 : V))) + ι η ∈ {p : ℝ × (ℝ × V) | p.2 ≠ 0} := by simp [ι]
    rw [iteratedFDeriv_slice_comp_open hU hH_cd ι (θ, ((1 : ℝ), (0 : V))) hmem m w,
      show (θ, ((1 : ℝ), (0 : V))) + ι η = (θ, ((1 : ℝ), η)) by simp [ι]]
    have hstep := hC θ hθ ((1 : ℝ), η) (fun h ↦ one_ne_zero (congrArg Prod.fst h)) (fun i ↦ ι (w i))
    simp only [Real.rpow_zero, mul_one] at hstep
    have hprod_le : ∏ i : Fin m, ‖((ι (w i)).1, ‖((1 : ℝ), η)‖⁻¹ • (ι (w i)).2)‖ ≤
        ‖η‖⁻¹ ^ m * ∏ i : Fin m, ‖w i‖ := by
      have hinv : ‖((1 : ℝ), η)‖⁻¹ ≤ ‖η‖⁻¹ := inv_anti₀ hnorm_pos hnorm_ge
      calc ∏ i : Fin m, ‖((ι (w i)).1, ‖((1 : ℝ), η)‖⁻¹ • (ι (w i)).2)‖
          = ∏ i : Fin m, (‖((1 : ℝ), η)‖⁻¹ * ‖w i‖) := Finset.prod_congr rfl fun i _ ↦ by
            have h0 : 0 ≤ ‖((1 : ℝ), η)‖⁻¹ * ‖w i‖ := by positivity
            have hpair : ‖((0 : ℝ), w i)‖ = ‖w i‖ := by
              rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
            change max ‖(0 : ℝ)‖ ‖‖((1 : ℝ), η)‖⁻¹ • ((0 : ℝ), w i)‖ = _
            rw [norm_zero, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hnorm_pair_pos.le),
              hpair, max_eq_right h0]
        _ = ‖((1 : ℝ), η)‖⁻¹ ^ m * ∏ i : Fin m, ‖w i‖ := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ ≤ ‖η‖⁻¹ ^ m * ∏ i : Fin m, ‖w i‖ := by
            have : 0 ≤ ∏ i : Fin m, ‖w i‖ := Finset.prod_nonneg fun _ _ ↦ norm_nonneg _; gcongr
    calc ‖iteratedFDeriv ℝ m (homogenizedResolventSymbol v) (θ, ((1 : ℝ), η)) (fun i ↦ ι (w i))‖
        ≤ C * ∏ i : Fin m, ‖((ι (w i)).1, ‖((1 : ℝ), η)‖⁻¹ • (ι (w i)).2)‖ := hstep
      _ ≤ C * (‖η‖⁻¹ ^ m * ∏ i : Fin m, ‖w i‖) := by gcongr
      _ = C * ‖η‖⁻¹ ^ m * ∏ i : Fin m, ‖w i‖ := by ring
  choose! C hC0 hC using hbd
  refine ⟨∑ m ∈ Finset.range (N + 1), (C m).toNNReal, fun {lam} hre hlam m hm ξ hξ ↦ ?_⟩
  have hr : 0 < ‖lam‖ := norm_pos_iff.2 hlam
  set u₀ : ℂ := ((‖lam‖ : ℝ)⁻¹ : ℝ) • lam
  have hu0_norm : ‖u₀‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le), inv_mul_cancel₀ hr.ne']
  have hu0_re : 0 ≤ u₀.re := by
    simp only [u₀, Complex.real_smul, Complex.re_ofReal_mul]
    exact mul_nonneg (inv_nonneg.2 hr.le) hre
  obtain ⟨θ, hθ, hθ_eq⟩ := sectorialUnit_surj hu0_norm hu0_re
  set s : ℝ := ‖lam‖ ^ (-(1 / 4 : ℝ))
  have hs : 0 < s := Real.rpow_pos_of_pos hr _
  rw [show biharmonicResolventSymbol v lam =
      fun ζ ↦ biharmonicResolventSymbol v (sectorialUnit θ) (s • ζ)
      from funext fun ζ ↦ by rw [hθ_eq]; exact biharmonicResolventSymbol_eq_rescaled v hlam ζ,
    norm_iteratedFDeriv_comp_const_smul, Real.norm_of_nonneg hs.le]
  have hCm : C m ≤ ∑ j ∈ Finset.range (N + 1), ((C j).toNNReal : ℝ) :=
    (Real.le_coe_toNNReal _).trans (Finset.single_le_sum (f := fun j ↦ ((C j).toNNReal : ℝ))
      (fun _ _ ↦ NNReal.coe_nonneg _) (Finset.mem_range.2 (Nat.lt_succ_of_le hm)))
  calc s ^ m * ‖iteratedFDeriv ℝ m (biharmonicResolventSymbol v (sectorialUnit θ)) (s • ξ)‖
      ≤ s ^ m * (C m / ‖s • ξ‖ ^ m) := by
        gcongr; exact hC m hm θ hθ (s • ξ) (smul_ne_zero hs.ne' hξ)
    _ = C m / ‖ξ‖ ^ m := by
        rw [norm_smul, Real.norm_of_nonneg hs.le, mul_pow]; field_simp [pow_ne_zero m hs.ne']
    _ ≤ (∑ j ∈ Finset.range (N + 1), (C j).toNNReal : ℝ≥0) / ‖ξ‖ ^ m := by
        rw [NNReal.coe_sum]; gcongr

section SectorialSchwartz

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {F : Type*} [NormedAddCommGroup F]

/-- On the Fourier side, `‖λ‖ ^ (1 - k / 4) • ∂^{v} u` equals
`biharmonicResolventSymbol v λ • 𝓕 (Δ² u + λ • u)`. -/
theorem fourier_smul_iteratedLineDerivOp_eq_biharmonicResolventSymbol [NormedSpace ℂ F]
    {k : ℕ} (v : Fin k → V) {lam : ℂ} (hre : 0 ≤ lam.re) (hlam : lam ≠ 0)
    (u : 𝓢(V, F)) (ξ : V) :
    ((‖lam‖ ^ ((1 : ℝ) - (k : ℝ) / 4) : ℝ) : ℂ) • 𝓕 (∂^{v} u) ξ =
      biharmonicResolventSymbol v lam ξ • 𝓕 (Δ (Δ u) + lam • u) ξ := by
  rw [SchwartzMap.fourier_iteratedLineDerivOp_apply, FourierTransform.fourier_add,
    FourierTransform.fourier_smul, add_apply, smul_apply, fourier_laplacian_laplacian_apply,
    RCLike.real_smul_eq_coe_smul (K := ℂ), ← add_smul, smul_smul, smul_smul]
  congr 1
  rw [biharmonicResolventSymbol_def, show (2 * π) ^ 4 * ‖ξ‖ ^ 4 = (2 * π * ‖ξ‖) ^ 4 by ring]
  exact (div_mul_cancel₀ _ (add_sectorial_ne_zero (by positivity) hre (Or.inr hlam))).symm

variable [InnerProductSpace ℂ F] [CompleteSpace F]

/-- Directional uniform sectorial resolvent multiplier estimate for fixed `v : Fin k → V`. -/
private lemma exists_eLpNorm_lineDerivOp_biharmonic_resolvent_le [Nontrivial V]
    {k : ℕ} (hk : k ≤ 4) (v : Fin k → V) {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) :
    ∃ C : ℝ≥0, ∀ {lam : ℂ}, 0 ≤ lam.re → lam ≠ 0 → ∀ u : 𝓢(V, F),
      ENNReal.ofReal (‖lam‖ ^ ((1 : ℝ) - (k : ℝ) / 4)) * eLpNorm (⇑(∂^{v} u : 𝓢(V, F))) p volume ≤
        C * eLpNorm (⇑(Δ (Δ u) + lam • u : 𝓢(V, F))) p volume := by
  obtain ⟨C₀, hC₀⟩ := exists_eLpNorm_fourierMultiplierCLM_le_of_norm_iteratedFDeriv_le
    (V := V) (F := F) (N := finrank ℝ V + 1) (by omega) hp hp_top
  obtain ⟨A, hA⟩ := exists_norm_iteratedFDeriv_biharmonicResolventSymbol_le hk v (finrank ℝ V + 1)
  refine ⟨C₀ * A, fun {lam} hre hlam u ↦ ?_⟩
  set w : ℝ := ‖lam‖ ^ ((1 : ℝ) - (k : ℝ) / 4)
  set m : V → ℂ := biharmonicResolventSymbol v lam
  have hm_cd : ContDiff ℝ ∞ m := contDiff_biharmonicResolventSymbol v hre hlam
  have hm_lp : MemLp m ∞ volume := memLp_top_of_bound hm_cd.continuous.aestronglyMeasurable _
    (.of_forall (norm_biharmonicResolventSymbol_le hk v hre hlam))
  set g : 𝓢(V, F) := (w : ℂ) • ∂^{v} u
  have hmul : g.toLp 2 = Lp.fourierMultiplierCLM F (hm_lp.toLp m) ((Δ (Δ u) + lam • u).toLp 2) :=
    SchwartzMap.toLp_eq_fourierMultiplierCLM_of_fourier_eq_smul _ hm_lp.coeFn_toLp fun ξ ↦ by
      rw [show g = (w : ℂ) • ∂^{v} u from rfl, FourierTransform.fourier_smul, smul_apply]
      exact fourier_smul_iteratedLineDerivOp_eq_biharmonicResolventSymbol v hre hlam u ξ
  have hstep := hC₀ (hm_cd.contDiffOn.of_le (by exact_mod_cast le_top)) (hA hre hlam)
    (hm_lp.toLp m) hm_lp.coeFn_toLp ((Δ (Δ u) + lam • u).toLp 2)
  rw [← hmul, eLpNorm_congr_ae (SchwartzMap.coeFn_toLp _ two_ne_zero volume),
    eLpNorm_congr_ae (SchwartzMap.coeFn_toLp _ two_ne_zero volume),
    show eLpNorm (⇑g) p volume = ENNReal.ofReal w * eLpNorm (⇑(∂^{v} u : 𝓢(V, F))) p volume by
      change eLpNorm ((w : ℂ) • ⇑(∂^{v} u : 𝓢(V, F))) p volume = _
      rw [eLpNorm_const_smul, ← ofReal_norm, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg lam) _)]] at hstep
  simpa [ENNReal.coe_mul] using hstep

/-- **Uniform sectorial resolvent multiplier estimate for a single order `k ∈ {0, 1, 2, 3, 4}`.**
For `1 < p < ∞` on a nontrivial finite-dimensional real inner product space `V`, there exists
`C : ℝ≥0` independent of `λ` (`0 ≤ λ.re`, `λ ≠ 0`) such that
`‖λ‖ ^ (1 - k / 4) * ‖Dᵏ u‖_{Lᵖ} ≤ C * ‖Δ² u + λ • u‖_{Lᵖ}` for every `u : 𝓢(V, F)`. -/
theorem exists_eLpNorm_iteratedFDeriv_biharmonic_resolvent_le [Nontrivial V]
    {k : ℕ} (hk : k ≤ 4) {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) :
    ∃ C : ℝ≥0, ∀ {lam : ℂ}, 0 ≤ lam.re → lam ≠ 0 → ∀ u : 𝓢(V, F),
      ENNReal.ofReal (‖lam‖ ^ ((1 : ℝ) - (k : ℝ) / 4)) *
          eLpNorm (iteratedFDeriv ℝ k ⇑u) p volume ≤
        C * eLpNorm (⇑(Δ (Δ u) + lam • u : 𝓢(V, F))) p volume := by
  set b := stdOrthonormalBasis ℝ V
  choose C hC using fun r : Fin k → Fin (finrank ℝ V) ↦
    exists_eLpNorm_lineDerivOp_biharmonic_resolvent_le (F := F) hk (fun j ↦ b (r j)) hp hp_top
  refine ⟨∑ r, C r, fun {lam} hre hlam u ↦ ?_⟩
  set w : ℝ := ‖lam‖ ^ ((1 : ℝ) - (k : ℝ) / 4)
  have h1 : ENNReal.ofReal w * eLpNorm (iteratedFDeriv ℝ k ⇑u) p volume ≤
      ENNReal.ofReal w * ∑ r : Fin k → Fin (finrank ℝ V),
        eLpNorm (⇑(∂^{fun j ↦ b (r j)} u : 𝓢(V, F))) p volume :=
    mul_le_mul_right (eLpNorm_iteratedFDeriv_le_sum_basis (V := V) (F := F) hp.le u) _
  have h2 : ∑ r : Fin k → Fin (finrank ℝ V),
        ENNReal.ofReal w * eLpNorm (⇑(∂^{fun j ↦ b (r j)} u : 𝓢(V, F))) p volume ≤
      ∑ r, (C r : ℝ≥0∞) * eLpNorm (⇑(Δ (Δ u) + lam • u : 𝓢(V, F))) p volume :=
    Finset.sum_le_sum fun r _ ↦ hC r hre hlam u
  rw [Finset.mul_sum] at h1
  refine (h1.trans h2).trans_eq ?_; rw [ENNReal.ofNNReal_finsetSum, Finset.sum_mul]

/-- **Full sectorial resolvent estimate for `Δ² + λ`.** For `1 < p < ∞` on a nontrivial
finite-dimensional real inner product space `V`, there exists `C > 0` independent of `λ`
(`0 ≤ λ.re`, `λ ≠ 0`) such that for every `u : 𝓢(V, F)`,
`‖λ‖ ‖u‖_p + ‖λ‖^{3/4} ‖D¹ u‖_p + ‖λ‖^{1/2} ‖D² u‖_p + ‖λ‖^{1/4} ‖D³ u‖_p + ‖D⁴ u‖_p ≤
C ‖Δ² u + λ u‖_p`. -/
theorem exists_eLpNorm_biharmonic_resolvent_le [Nontrivial V]
    {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ {lam : ℂ}, 0 ≤ lam.re → lam ≠ 0 → ∀ u : 𝓢(V, F),
      ENNReal.ofReal ‖lam‖ * eLpNorm (⇑u) p volume +
        ENNReal.ofReal (‖lam‖ ^ (3 / 4 : ℝ)) * eLpNorm (iteratedFDeriv ℝ 1 ⇑u) p volume +
        ENNReal.ofReal (‖lam‖ ^ (1 / 2 : ℝ)) * eLpNorm (iteratedFDeriv ℝ 2 ⇑u) p volume +
        ENNReal.ofReal (‖lam‖ ^ (1 / 4 : ℝ)) * eLpNorm (iteratedFDeriv ℝ 3 ⇑u) p volume +
        eLpNorm (iteratedFDeriv ℝ 4 ⇑u) p volume ≤
      C * eLpNorm (⇑(Δ (Δ u) + lam • u : 𝓢(V, F))) p volume := by
  obtain ⟨C0, hC0⟩ := exists_eLpNorm_iteratedFDeriv_biharmonic_resolvent_le
    (V := V) (F := F) (k := 0) (by omega) hp hp_top
  obtain ⟨C1, hC1⟩ := exists_eLpNorm_iteratedFDeriv_biharmonic_resolvent_le
    (V := V) (F := F) (k := 1) (by omega) hp hp_top
  obtain ⟨C2, hC2⟩ := exists_eLpNorm_iteratedFDeriv_biharmonic_resolvent_le
    (V := V) (F := F) (k := 2) (by omega) hp hp_top
  obtain ⟨C3, hC3⟩ := exists_eLpNorm_iteratedFDeriv_biharmonic_resolvent_le
    (V := V) (F := F) (k := 3) (by omega) hp hp_top
  obtain ⟨C4, hC4⟩ := exists_eLpNorm_iteratedFDeriv_biharmonic_resolvent_le
    (V := V) (F := F) (k := 4) (by omega) hp hp_top
  refine ⟨C0 + C1 + C2 + C3 + C4 + 1, by positivity, fun {lam} hre hlam u ↦ ?_⟩
  set R := eLpNorm (⇑(Δ (Δ u) + lam • u : 𝓢(V, F))) p volume
  have h0 : ENNReal.ofReal ‖lam‖ * eLpNorm (⇑u) p volume ≤ C0 * R := by
    have heq : eLpNorm (iteratedFDeriv ℝ 0 ⇑u) p volume = eLpNorm (⇑u) p volume :=
      eLpNorm_congr_norm_ae ((u.smooth ⊤).continuous_iteratedFDeriv (by simp)).aestronglyMeasurable
        u.continuous.aestronglyMeasurable (ae_of_all _ fun _ ↦ norm_iteratedFDeriv_zero)
    have h := hC0 hre hlam u
    rw [Nat.cast_zero, zero_div, sub_zero, Real.rpow_one, heq] at h
    exact h
  have h1 : ENNReal.ofReal (‖lam‖ ^ (3 / 4 : ℝ)) * eLpNorm (iteratedFDeriv ℝ 1 ⇑u) p volume ≤
      C1 * R := by have h := hC1 hre hlam u; norm_num at h; exact h
  have h2 : ENNReal.ofReal (‖lam‖ ^ (1 / 2 : ℝ)) * eLpNorm (iteratedFDeriv ℝ 2 ⇑u) p volume ≤
      C2 * R := by have h := hC2 hre hlam u; norm_num at h; exact h
  have h3 : ENNReal.ofReal (‖lam‖ ^ (1 / 4 : ℝ)) * eLpNorm (iteratedFDeriv ℝ 3 ⇑u) p volume ≤
      C3 * R := by have h := hC3 hre hlam u; norm_num at h; exact h
  have h4 : eLpNorm (iteratedFDeriv ℝ 4 ⇑u) p volume ≤ C4 * R := by
    have h := hC4 hre hlam u; norm_num at h; exact h
  calc ENNReal.ofReal ‖lam‖ * eLpNorm (⇑u) p volume +
        ENNReal.ofReal (‖lam‖ ^ (3 / 4 : ℝ)) * eLpNorm (iteratedFDeriv ℝ 1 ⇑u) p volume +
        ENNReal.ofReal (‖lam‖ ^ (1 / 2 : ℝ)) * eLpNorm (iteratedFDeriv ℝ 2 ⇑u) p volume +
        ENNReal.ofReal (‖lam‖ ^ (1 / 4 : ℝ)) * eLpNorm (iteratedFDeriv ℝ 3 ⇑u) p volume +
        eLpNorm (iteratedFDeriv ℝ 4 ⇑u) p volume
      ≤ C0 * R + C1 * R + C2 * R + C3 * R + C4 * R := by gcongr
    _ = ((C0 + C1 + C2 + C3 + C4 : ℝ≥0) : ℝ≥0∞) * R := by push_cast; ring
    _ ≤ ((C0 + C1 + C2 + C3 + C4 + 1 : ℝ≥0) : ℝ≥0∞) * R :=
        mul_le_mul_left (ENNReal.coe_le_coe.2 le_self_add) R

end SectorialSchwartz

end SectorialResolvent

/-! ### Part 4: Constant-Coefficient Agmon `(d + 1)`-Dimensional Multiplier Estimate -/

section AgmonSpaceTime

section AgmonSymbol

variable {V : Type*} [NormedAddCommGroup V]

/-- The principal Fourier symbol of the Agmon `(d + 1)`-dimensional fourth-order operator
`Δ_x² + e^{iθ} ∂_t⁴` on `WithLp 2 (ℝ × V)`:
`P_θ(τ, ξ) = (2π ‖ξ‖)⁴ + e^{iθ} (2π τ)⁴`. -/
def agmonPrincipalSymbol (θ : ℝ) (ζ : WithLp 2 (ℝ × V)) : ℂ :=
  (((2 * π * ‖(WithLp.ofLp ζ).2‖) ^ 4 : ℝ) : ℂ) +
    Complex.exp ((θ : ℂ) * Complex.I) * (((2 * π * (WithLp.ofLp ζ).1) ^ 4 : ℝ) : ℂ)

theorem agmonPrincipalSymbol_def (θ : ℝ) (ζ : WithLp 2 (ℝ × V)) :
    agmonPrincipalSymbol θ ζ =
      (((2 * π * ‖(WithLp.ofLp ζ).2‖) ^ 4 : ℝ) : ℂ) +
        Complex.exp ((θ : ℂ) * Complex.I) * (((2 * π * (WithLp.ofLp ζ).1) ^ 4 : ℝ) : ℂ) := rfl

/-- For `θ ∈ [-π / 2, π / 2]`, the Agmon principal symbol satisfies the elliptic lower bound
`‖agmonPrincipalSymbol θ ζ‖ ≥ (1 / √2) * ((2π ‖ξ‖)⁴ + (2π τ)⁴)`. -/
theorem norm_agmonPrincipalSymbol_ge {θ : ℝ} (hθ : θ ∈ Icc (-(π / 2)) (π / 2))
    (ζ : WithLp 2 (ℝ × V)) :
    (1 / Real.sqrt 2) * ((2 * π * ‖(WithLp.ofLp ζ).2‖) ^ 4 + (2 * π * (WithLp.ofLp ζ).1) ^ 4) ≤
      ‖agmonPrincipalSymbol θ ζ‖ := by
  have hre : 0 ≤ (Complex.exp ((θ : ℂ) * Complex.I) *
      (((2 * π * (WithLp.ofLp ζ).1) ^ 4 : ℝ) : ℂ)).re := by
    rw [mul_comm, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    exact mul_nonneg (by positivity) (Real.cos_nonneg_of_mem_Icc hθ)
  have hnorm : ‖Complex.exp ((θ : ℂ) * Complex.I) *
      (((2 * π * (WithLp.ofLp ζ).1) ^ 4 : ℝ) : ℂ)‖ = (2 * π * (WithLp.ofLp ζ).1) ^ 4 := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  have h := norm_add_sectorial_ge (a := (2 * π * ‖(WithLp.ofLp ζ).2‖) ^ 4) (by positivity) hre
  rwa [hnorm] at h

/-- Nonvanishing of `agmonPrincipalSymbol θ ζ` for `θ ∈ [-π / 2, π / 2]` and `ζ ≠ 0`. -/
theorem agmonPrincipalSymbol_ne_zero {θ : ℝ} (hθ : θ ∈ Icc (-(π / 2)) (π / 2))
    {ζ : WithLp 2 (ℝ × V)} (hζ : ζ ≠ 0) : agmonPrincipalSymbol θ ζ ≠ 0 := fun h0 ↦ by
  have h := norm_agmonPrincipalSymbol_ge hθ ζ; rw [h0, norm_zero] at h
  have hpos : 0 < (2 * π * ‖(WithLp.ofLp ζ).2‖) ^ 4 + (2 * π * (WithLp.ofLp ζ).1) ^ 4 := by
    by_cases h1 : (WithLp.ofLp ζ).1 = 0
    · have h2 : (WithLp.ofLp ζ).2 ≠ 0 := fun h2 ↦
        hζ ((WithLp.equiv 2 (ℝ × V)).injective (Prod.ext h1 h2))
      have : 0 < (2 * π * ‖(WithLp.ofLp ζ).2‖) ^ 4 := by have := norm_pos_iff.2 h2; positivity
      linarith [show 0 ≤ (2 * π * (WithLp.ofLp ζ).1) ^ 4 by positivity]
    · have h4 : 0 < (2 * π * (WithLp.ofLp ζ).1) ^ 4 := by
        have := sq_pos_of_ne_zero (mul_ne_zero (by positivity : 2 * π ≠ 0) h1); nlinarith
      linarith [show 0 ≤ (2 * π * ‖(WithLp.ofLp ζ).2‖) ^ 4 by positivity]
  linarith [show 0 < (1 / Real.sqrt 2) *
    ((2 * π * ‖(WithLp.ofLp ζ).2‖) ^ 4 + (2 * π * (WithLp.ofLp ζ).1) ^ 4) by positivity]

end AgmonSymbol

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The Agmon principal symbol is positively homogeneous of degree `4`. -/
theorem agmonPrincipalSymbol_smul (θ : ℝ) {t : ℝ} (ht : 0 < t) (ζ : WithLp 2 (ℝ × V)) :
    agmonPrincipalSymbol θ (t • ζ) = ((t ^ 4 : ℝ) : ℂ) * agmonPrincipalSymbol θ ζ := by
  simp only [agmonPrincipalSymbol_def, WithLp.ofLp_smul, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul, norm_smul, Real.norm_of_nonneg ht.le]
  push_cast; ring

/-- The degree-zero Agmon fourth-derivative Fourier multiplier symbol
`ζ ↦ (∏ j, 2π i ⟪ζ, v j⟫) / agmonPrincipalSymbol θ ζ`. -/
def agmonDerivativeSymbol (θ : ℝ) (v : Fin 4 → WithLp 2 (ℝ × V)) (ζ : WithLp 2 (ℝ × V)) : ℂ :=
  (∏ j : Fin 4, (2 * π * Complex.I) * (⟪ζ, v j⟫ : ℂ)) / agmonPrincipalSymbol θ ζ

theorem agmonDerivativeSymbol_def (θ : ℝ) (v : Fin 4 → WithLp 2 (ℝ × V))
    (ζ : WithLp 2 (ℝ × V)) :
    agmonDerivativeSymbol θ v ζ =
      (∏ j : Fin 4, (2 * π * Complex.I) * (⟪ζ, v j⟫ : ℂ)) / agmonPrincipalSymbol θ ζ := rfl

/-- Positive homogeneity of degree `0` for `agmonDerivativeSymbol`. -/
theorem agmonDerivativeSymbol_smul (θ : ℝ) (v : Fin 4 → WithLp 2 (ℝ × V))
    {t : ℝ} (ht : 0 < t) (ζ : WithLp 2 (ℝ × V)) :
    agmonDerivativeSymbol θ v (t • ζ) = agmonDerivativeSymbol θ v ζ := by
  rw [agmonDerivativeSymbol_def, agmonDerivativeSymbol_def, agmonPrincipalSymbol_smul θ ht,
    prod_fourier_inner_smul, mul_div_mul_left _ _ (Complex.ofReal_ne_zero.2 (pow_ne_zero 4 ht.ne'))]

/-- Pointwise bound on `agmonDerivativeSymbol` for `θ ∈ [-π / 2, π / 2]`. -/
theorem norm_agmonDerivativeSymbol_le {θ : ℝ} (hθ : θ ∈ Icc (-(π / 2)) (π / 2))
    (v : Fin 4 → WithLp 2 (ℝ × V)) (ζ : WithLp 2 (ℝ × V)) :
    ‖agmonDerivativeSymbol θ v ζ‖ ≤ 2 * Real.sqrt 2 * ∏ j : Fin 4, ‖v j‖ := by
  have hvp : 0 ≤ ∏ j : Fin 4, ‖v j‖ := Finset.prod_nonneg fun _ _ ↦ norm_nonneg _
  rcases eq_or_ne ζ 0 with rfl | hζ
  · simp only [agmonDerivativeSymbol_def, inner_zero_left, Complex.ofReal_zero, mul_zero,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_div, norm_zero]
    positivity
  have hden := norm_agmonPrincipalSymbol_ge hθ ζ
  have hden_pos : 0 < ‖agmonPrincipalSymbol θ ζ‖ :=
    norm_pos_iff.2 (agmonPrincipalSymbol_ne_zero hθ hζ)
  rw [agmonDerivativeSymbol_def, norm_div, norm_prod, div_le_iff₀ hden_pos]
  have hnorm4 : (2 * π * ‖ζ‖) ^ 4 ≤
      2 * ((2 * π * ‖(WithLp.ofLp ζ).2‖) ^ 4 + (2 * π * (WithLp.ofLp ζ).1) ^ 4) := by
    have hsq : ‖ζ‖ ^ 2 = (WithLp.ofLp ζ).1 ^ 2 + ‖(WithLp.ofLp ζ).2‖ ^ 2 := by
      simpa [Real.norm_eq_abs, sq_abs] using WithLp.prod_norm_sq_eq_of_L2 ζ
    have h4 : ‖ζ‖ ^ 4 ≤ 2 * (‖(WithLp.ofLp ζ).2‖ ^ 4 + (WithLp.ofLp ζ).1 ^ 4) := by
      rw [show ‖ζ‖ ^ 4 = ((WithLp.ofLp ζ).1 ^ 2 + ‖(WithLp.ofLp ζ).2‖ ^ 2) ^ 2 by rw [← hsq]; ring]
      nlinarith [sq_nonneg ((WithLp.ofLp ζ).1 ^ 2 - ‖(WithLp.ofLp ζ).2‖ ^ 2)]
    calc (2 * π * ‖ζ‖) ^ 4 = (2 * π) ^ 4 * ‖ζ‖ ^ 4 := by ring
      _ ≤ (2 * π) ^ 4 * (2 * (‖(WithLp.ofLp ζ).2‖ ^ 4 + (WithLp.ofLp ζ).1 ^ 4)) := by gcongr
      _ = 2 * ((2 * π * ‖(WithLp.ofLp ζ).2‖) ^ 4 + (2 * π * (WithLp.ofLp ζ).1) ^ 4) := by ring
  have hsqrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  calc ∏ j : Fin 4, ‖(2 * π * Complex.I) * (⟪ζ, v j⟫ : ℂ)‖
      ≤ (2 * π * ‖ζ‖) ^ 4 * ∏ j : Fin 4, ‖v j‖ := norm_prod_fourier_inner_le v ζ
    _ ≤ (2 * ((2 * π * ‖(WithLp.ofLp ζ).2‖) ^ 4 + (2 * π * (WithLp.ofLp ζ).1) ^ 4)) *
          ∏ j : Fin 4, ‖v j‖ := by gcongr
    _ = 2 * Real.sqrt 2 * ((1 / Real.sqrt 2) *
          ((2 * π * ‖(WithLp.ofLp ζ).2‖) ^ 4 + (2 * π * (WithLp.ofLp ζ).1) ^ 4)) *
          ∏ j : Fin 4, ‖v j‖ := by field_simp [hsqrt2.ne']
    _ ≤ 2 * Real.sqrt 2 * ‖agmonPrincipalSymbol θ ζ‖ * ∏ j : Fin 4, ‖v j‖ := by gcongr
    _ = 2 * Real.sqrt 2 * (∏ j : Fin 4, ‖v j‖) * ‖agmonPrincipalSymbol θ ζ‖ := by ring

/-- Smoothness of `agmonDerivativeSymbol θ v` away from the origin for `θ ∈ [-π / 2, π / 2]`. -/
theorem contDiffOn_agmonDerivativeSymbol {θ : ℝ} (hθ : θ ∈ Icc (-(π / 2)) (π / 2))
    (v : Fin 4 → WithLp 2 (ℝ × V)) : ContDiffOn ℝ ∞ (agmonDerivativeSymbol θ v) {0}ᶜ := by
  have hnum : ContDiff ℝ ∞ (fun ζ : WithLp 2 (ℝ × V) ↦
      ∏ j : Fin 4, (2 * π * Complex.I) * (⟪ζ, v j⟫ : ℂ)) :=
    contDiff_prod fun j _ ↦ contDiff_const.mul
      (Complex.ofRealCLM.contDiff.comp (contDiff_id.inner ℝ contDiff_const))
  have hden : ContDiff ℝ ∞ (agmonPrincipalSymbol (V := V) θ) := by
    have h1 : ContDiff ℝ ∞ (fun ζ : WithLp 2 (ℝ × V) ↦
        (((2 * π * ‖(WithLp.ofLp ζ).2‖) ^ 4 : ℝ) : ℂ)) := by
      rw [show (fun ζ : WithLp 2 (ℝ × V) ↦ (((2 * π * ‖(WithLp.ofLp ζ).2‖) ^ 4 : ℝ) : ℂ)) =
          fun ζ ↦ (((2 * π) ^ 4 * (‖(WithLp.ofLp ζ).2‖ ^ 2) ^ 2 : ℝ) : ℂ) by ext ζ; congr 1; ring]
      exact Complex.ofRealCLM.contDiff.comp
        (contDiff_const.mul (((contDiff_norm_sq ℝ).comp (WithLp.sndL 2 ℝ ℝ V).contDiff).pow 2))
    exact h1.add (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
      ((contDiff_const.mul (WithLp.fstL 2 ℝ ℝ V).contDiff).pow 4)))
  exact fun ζ hζ ↦ (contDiffAt_complex_div hnum.contDiffAt hden.contDiffAt
    (agmonPrincipalSymbol_ne_zero hθ hζ)).contDiffWithinAt

private lemma contDiffOn_agmonDerivativeSymbol_param (v : Fin 4 → WithLp 2 (ℝ × V)) :
    ContDiffOn ℝ ∞ (fun p : ℝ × WithLp 2 (ℝ × V) ↦
      agmonDerivativeSymbol (sectorialAngle p.1) v p.2) {p | p.2 ≠ 0} := by
  have hnum : ContDiff ℝ ∞ (fun p : ℝ × WithLp 2 (ℝ × V) ↦
      ∏ j : Fin 4, (2 * π * Complex.I) * (⟪p.2, v j⟫ : ℂ)) :=
    contDiff_prod fun j _ ↦ contDiff_const.mul
      (Complex.ofRealCLM.contDiff.comp (contDiff_snd.inner ℝ contDiff_const))
  have hden : ContDiff ℝ ∞ (fun p : ℝ × WithLp 2 (ℝ × V) ↦
      agmonPrincipalSymbol (sectorialAngle p.1) p.2) := by
    have h1 : ContDiff ℝ ∞ (fun p : ℝ × WithLp 2 (ℝ × V) ↦
        (((2 * π * ‖(WithLp.ofLp p.2).2‖) ^ 4 : ℝ) : ℂ)) := by
      rw [show (fun p : ℝ × WithLp 2 (ℝ × V) ↦ (((2 * π * ‖(WithLp.ofLp p.2).2‖) ^ 4 : ℝ) : ℂ)) =
          fun p ↦ (((2 * π) ^ 4 * (‖(WithLp.ofLp p.2).2‖ ^ 2) ^ 2 : ℝ) : ℂ) by ext p; congr 1; ring]
      exact Complex.ofRealCLM.contDiff.comp (contDiff_const.mul
        (((contDiff_norm_sq ℝ).comp ((WithLp.sndL 2 ℝ ℝ V).contDiff.comp contDiff_snd)).pow 2))
    exact h1.add ((contDiff_sectorialUnit.comp contDiff_fst).mul (Complex.ofRealCLM.contDiff.comp
      ((contDiff_const.mul ((WithLp.fstL 2 ℝ ℝ V).contDiff.comp contDiff_snd)).pow 4)))
  exact fun p hp ↦ (contDiffAt_complex_div hnum.contDiffAt hden.contDiffAt
    (agmonPrincipalSymbol_ne_zero (sectorialAngle_mem_Icc p.1) hp)).contDiffWithinAt

/-- **Uniform Mihlin derivative bound for `agmonDerivativeSymbol`** over `θ ∈ [-π / 2, π / 2]`. -/
theorem exists_norm_iteratedFDeriv_agmonDerivativeSymbol_le [FiniteDimensional ℝ V]
    (v : Fin 4 → WithLp 2 (ℝ × V)) (N : ℕ) :
    ∃ A : ℝ≥0, ∀ {θ : ℝ}, θ ∈ Icc (-(π / 2)) (π / 2) →
      ∀ m ≤ N, ∀ ζ : WithLp 2 (ℝ × V), ζ ≠ 0 →
        ‖iteratedFDeriv ℝ m (agmonDerivativeSymbol θ v) ζ‖ ≤ A / ‖ζ‖ ^ m := by
  set G : ℝ × WithLp 2 (ℝ × V) → ℂ := fun p ↦ agmonDerivativeSymbol (sectorialAngle p.1) v p.2
  have hG_cd : ContDiffOn ℝ ∞ G {p | p.2 ≠ 0} := contDiffOn_agmonDerivativeSymbol_param v
  have hG_hom : ∀ (s : ℝ) (ζ : WithLp 2 (ℝ × V)), ζ ≠ 0 → ∀ t : ℝ, 0 < t →
      G (s, t • ζ) = t ^ (0 : ℝ) • G (s, ζ) := fun s ζ _ t ht ↦ by
    simpa [G] using agmonDerivativeSymbol_smul (sectorialAngle s) v ht ζ
  have hbd : ∀ m ≤ N, ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Icc (-(π / 2)) (π / 2),
      ∀ ζ : WithLp 2 (ℝ × V), ζ ≠ 0 →
        ‖iteratedFDeriv ℝ m (agmonDerivativeSymbol (sectorialAngle s) v) ζ‖ ≤ C / ‖ζ‖ ^ m := by
    intro m _
    obtain ⟨C, hC0, hC⟩ := exists_norm_iteratedFDeriv_le_of_smul_snd_eq
      (K := Icc (-(π / 2)) (π / 2)) isCompact_Icc hG_cd hG_hom (k := m) (mod_cast le_top)
    refine ⟨C, hC0, fun s hs ζ hζ ↦ ?_⟩
    have hU : IsOpen {p : ℝ × WithLp 2 (ℝ × V) | p.2 ≠ 0} :=
      isOpen_ne_fun continuous_snd continuous_const
    let ι : WithLp 2 (ℝ × V) →L[ℝ] ℝ × WithLp 2 (ℝ × V) :=
      ContinuousLinearMap.inr ℝ ℝ (WithLp 2 (ℝ × V))
    have heq_fun : agmonDerivativeSymbol (sectorialAngle s) v =
        fun y : WithLp 2 (ℝ × V) ↦ G ((s, (0 : WithLp 2 (ℝ × V))) + ι y) := by ext y; simp [G, ι]
    have hmem : (s, (0 : WithLp 2 (ℝ × V))) + ι ζ ∈ {p : ℝ × WithLp 2 (ℝ × V) | p.2 ≠ 0} := by
      simpa [ι] using hζ
    rw [heq_fun, div_eq_mul_inv, ← inv_pow]
    refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun w ↦ ?_
    rw [iteratedFDeriv_slice_comp_open hU hG_cd ι (s, (0 : WithLp 2 (ℝ × V))) hmem m w,
      show (s, (0 : WithLp 2 (ℝ × V))) + ι ζ = (s, ζ) by simp [ι]]
    have hstep := hC s hs ζ hζ (fun i ↦ ι (w i))
    simp only [Real.rpow_zero, mul_one] at hstep
    refine hstep.trans_eq ?_
    have hnorm_pos : 0 < ‖ζ‖ := norm_pos_iff.2 hζ
    have hprod : ∏ i : Fin m, ‖((ι (w i)).1, ‖ζ‖⁻¹ • (ι (w i)).2)‖ =
        ‖ζ‖⁻¹ ^ m * ∏ i : Fin m, ‖w i‖ := by
      calc ∏ i : Fin m, ‖((ι (w i)).1, ‖ζ‖⁻¹ • (ι (w i)).2)‖
          = ∏ i : Fin m, (‖ζ‖⁻¹ * ‖w i‖) := Finset.prod_congr rfl fun i _ ↦ by
            have h0 : 0 ≤ ‖ζ‖⁻¹ * ‖w i‖ := by positivity
            simp only [ι, ContinuousLinearMap.inr_apply, Prod.norm_def, norm_zero, norm_smul,
              Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 hnorm_pos.le), max_eq_right h0]
        _ = ‖ζ‖⁻¹ ^ m * ∏ i : Fin m, ‖w i‖ := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hprod]; ring
  choose! C hC0 hC using hbd
  refine ⟨∑ m ∈ Finset.range (N + 1), (C m).toNNReal, fun {θ} hθ m hm ζ hζ ↦ ?_⟩
  obtain ⟨s, hs, rfl⟩ := sectorialAngle_surj hθ
  have hCm : C m ≤ ∑ j ∈ Finset.range (N + 1), ((C j).toNNReal : ℝ) :=
    (Real.le_coe_toNNReal _).trans (Finset.single_le_sum (f := fun j ↦ ((C j).toNNReal : ℝ))
      (fun _ _ ↦ NNReal.coe_nonneg _) (Finset.mem_range.2 (Nat.lt_succ_of_le hm)))
  exact (hC m hm s hs ζ hζ).trans (by rw [NNReal.coe_sum]; gcongr)

section AgmonSchwartz

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {F : Type*} [NormedAddCommGroup F]

/-- The spatial Laplacian `Δ_x u = ∑ᵢ ∂_{(0, bᵢ)}² u` on `𝓢(WithLp 2 (ℝ × V), F)` where
`b = stdOrthonormalBasis ℝ V`. -/
def spatialLaplacianSchwartz [NormedSpace ℝ F] (u : 𝓢(WithLp 2 (ℝ × V), F)) :
    𝓢(WithLp 2 (ℝ × V), F) :=
  let b := stdOrthonormalBasis ℝ V
  ∑ i, ∂_{WithLp.toLp 2 ((0 : ℝ), b i)} (∂_{WithLp.toLp 2 ((0 : ℝ), b i)} u)

/-- The constant-coefficient Agmon `(d + 1)`-dimensional fourth-order operator
`Δ_x² u + e^{iθ} ∂_t⁴ u` on `𝓢(WithLp 2 (ℝ × V), F)`. -/
def agmonSpaceTimeOperator [NormedSpace ℂ F] (θ : ℝ) (u : 𝓢(WithLp 2 (ℝ × V), F)) :
    𝓢(WithLp 2 (ℝ × V), F) :=
  let e₀ : WithLp 2 (ℝ × V) := WithLp.toLp 2 ((1 : ℝ), (0 : V))
  spatialLaplacianSchwartz (spatialLaplacianSchwartz u) +
    Complex.exp ((θ : ℂ) * Complex.I) • (∂_{e₀} (∂_{e₀} (∂_{e₀} (∂_{e₀} u))))

/-- On the Fourier side, `spatialLaplacianSchwartz u` multiplies by `-(2π)² ‖ξ‖²`. -/
theorem fourier_spatialLaplacianSchwartz_apply [NormedSpace ℂ F] (u : 𝓢(WithLp 2 (ℝ × V), F))
    (ζ : WithLp 2 (ℝ × V)) :
    𝓕 (spatialLaplacianSchwartz u) ζ =
      (-(2 * π) ^ 2 * ‖(WithLp.ofLp ζ).2‖ ^ 2 : ℝ) • 𝓕 u ζ := by
  set b := stdOrthonormalBasis ℝ V
  rw [spatialLaplacianSchwartz, FourierTransform.fourier_sum, sum_apply]
  have hterm : ∀ i : Fin (finrank ℝ V),
      𝓕 (∂_{WithLp.toLp 2 ((0 : ℝ), b i)} (∂_{WithLp.toLp 2 ((0 : ℝ), b i)} u)) ζ =
        (-(2 * π) ^ 2 * ⟪(WithLp.ofLp ζ).2, b i⟫_ℝ ^ 2 : ℝ) • 𝓕 u ζ := fun i ↦ by
    rw [SchwartzMap.fourier_lineDerivOp_lineDerivOp_apply]
    congr 1; rw [WithLp.prod_inner_apply]; simp [sq]
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, ← Finset.sum_smul, ← Finset.mul_sum,
    b.sum_sq_inner_left]

/-- On the Fourier side, `agmonSpaceTimeOperator θ u` multiplies by `agmonPrincipalSymbol θ ζ`. -/
theorem fourier_agmonSpaceTimeOperator_apply [NormedSpace ℂ F] (θ : ℝ)
    (u : 𝓢(WithLp 2 (ℝ × V), F)) (ζ : WithLp 2 (ℝ × V)) :
    𝓕 (agmonSpaceTimeOperator θ u) ζ = agmonPrincipalSymbol θ ζ • 𝓕 u ζ := by
  set e₀ : WithLp 2 (ℝ × V) := WithLp.toLp 2 ((1 : ℝ), (0 : V))
  rw [agmonSpaceTimeOperator, FourierTransform.fourier_add, FourierTransform.fourier_smul,
    add_apply, smul_apply,
    fourier_spatialLaplacianSchwartz_apply, fourier_spatialLaplacianSchwartz_apply, smul_smul,
    SchwartzMap.fourier_lineDerivOp_lineDerivOp_apply,
    SchwartzMap.fourier_lineDerivOp_lineDerivOp_apply, smul_smul,
    RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.real_smul_eq_coe_smul (K := ℂ),
    smul_smul, ← add_smul]
  congr 1
  have he0 : ⟪ζ, e₀⟫_ℝ = (WithLp.ofLp ζ).1 := by simp [e₀, WithLp.prod_inner_apply]
  rw [he0, agmonPrincipalSymbol_def]
  have h1 : (-(2 * π) ^ 2 * ‖(WithLp.ofLp ζ).2‖ ^ 2) * (-(2 * π) ^ 2 * ‖(WithLp.ofLp ζ).2‖ ^ 2) =
      (2 * π * ‖(WithLp.ofLp ζ).2‖) ^ 4 := by ring
  have h2 : (-(2 * π) ^ 2 * ((WithLp.ofLp ζ).1 * (WithLp.ofLp ζ).1)) *
      (-(2 * π) ^ 2 * ((WithLp.ofLp ζ).1 * (WithLp.ofLp ζ).1)) =
      (2 * π * (WithLp.ofLp ζ).1) ^ 4 := by ring
  rw [h1, h2]
  rfl

variable [InnerProductSpace ℂ F] [CompleteSpace F]

/-- Directional uniform Agmon `(d + 1)`-dimensional fourth-order estimate for fixed `v`. -/
private lemma exists_eLpNorm_lineDerivOp_four_le_agmon
    (v : Fin 4 → WithLp 2 (ℝ × V)) {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) :
    ∃ C : ℝ≥0, ∀ {θ : ℝ}, θ ∈ Icc (-(π / 2)) (π / 2) → ∀ u : 𝓢(WithLp 2 (ℝ × V), F),
      eLpNorm (⇑(∂^{v} u : 𝓢(WithLp 2 (ℝ × V), F))) p volume ≤
        C * eLpNorm (⇑(agmonSpaceTimeOperator θ u : 𝓢(WithLp 2 (ℝ × V), F))) p volume := by
  have : Nontrivial (WithLp 2 (ℝ × V)) :=
    ⟨⟨WithLp.toLp 2 (0, 0), WithLp.toLp 2 (1, 0),
      fun h ↦ zero_ne_one (congrArg (fun z ↦ (WithLp.ofLp z).1) h)⟩⟩
  obtain ⟨C₀, hC₀⟩ := exists_eLpNorm_fourierMultiplierCLM_le_of_norm_iteratedFDeriv_le
    (V := WithLp 2 (ℝ × V)) (F := F) (N := finrank ℝ (WithLp 2 (ℝ × V)) + 1) (by omega) hp hp_top
  obtain ⟨A, hA⟩ := exists_norm_iteratedFDeriv_agmonDerivativeSymbol_le v
    (finrank ℝ (WithLp 2 (ℝ × V)) + 1)
  refine ⟨C₀ * A, fun {θ} hθ u ↦ ?_⟩
  set m : WithLp 2 (ℝ × V) → ℂ := agmonDerivativeSymbol θ v
  have hm_meas : Measurable m := by
    unfold m agmonDerivativeSymbol agmonPrincipalSymbol
    have hnum : Measurable (fun ζ : WithLp 2 (ℝ × V) ↦
        ∏ j : Fin 4, (2 * π * Complex.I) * (⟪ζ, v j⟫ : ℂ)) :=
      Finset.measurable_prod _ fun j _ ↦ measurable_const.mul
        (Complex.continuous_ofReal.measurable.comp
          (continuous_id.inner continuous_const).measurable)
    have hden : Measurable (fun ζ : WithLp 2 (ℝ × V) ↦
        (((2 * π * ‖(WithLp.ofLp ζ).2‖) ^ 4 : ℝ) : ℂ) +
          Complex.exp ((θ : ℂ) * Complex.I) *
            (((2 * π * (WithLp.ofLp ζ).1) ^ 4 : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.measurable.comp
        ((measurable_const.mul (WithLp.sndL 2 ℝ ℝ V).continuous.measurable.norm).pow_const 4)
      ).add (measurable_const.mul (Complex.continuous_ofReal.measurable.comp
        ((measurable_const.mul (WithLp.fstL 2 ℝ ℝ V).continuous.measurable).pow_const 4)))
    exact hnum.div hden
  have hm_lp : MemLp m ∞ volume := memLp_top_of_bound hm_meas.aestronglyMeasurable _
    (.of_forall (norm_agmonDerivativeSymbol_le hθ v))
  have hmul : (∂^{v} u).toLp 2 =
      Lp.fourierMultiplierCLM F (hm_lp.toLp m) ((agmonSpaceTimeOperator θ u).toLp 2) :=
    SchwartzMap.toLp_eq_fourierMultiplierCLM_of_fourier_eq_smul _ hm_lp.coeFn_toLp fun ζ ↦ by
      rw [SchwartzMap.fourier_iteratedLineDerivOp_apply, fourier_agmonSpaceTimeOperator_apply,
        smul_smul]; congr 1
      rcases eq_or_ne ζ 0 with rfl | hζ
      · simp [m, agmonDerivativeSymbol_def, agmonPrincipalSymbol_def]
      · exact (div_mul_cancel₀ _ (agmonPrincipalSymbol_ne_zero hθ hζ)).symm
  have hstep := hC₀ ((contDiffOn_agmonDerivativeSymbol hθ v).of_le (by exact_mod_cast le_top))
    (hA hθ) (hm_lp.toLp m) hm_lp.coeFn_toLp ((agmonSpaceTimeOperator θ u).toLp 2)
  rw [← hmul, eLpNorm_congr_ae (SchwartzMap.coeFn_toLp _ two_ne_zero volume),
    eLpNorm_congr_ae (SchwartzMap.coeFn_toLp _ two_ne_zero volume)] at hstep
  simpa [ENNReal.coe_mul] using hstep

/-- **Uniform constant-coefficient Agmon `(d + 1)`-dimensional `Lᵖ` estimate.**
For `1 < p < ∞` and any finite-dimensional real inner product space `V` (so `WithLp 2 (ℝ × V)` is
nontrivial of dimension `dim V + 1`), there exists `C : ℝ≥0` independent of `θ ∈ [-π / 2, π / 2]`
such that every `u : 𝓢(WithLp 2 (ℝ × V), F)` satisfies
`‖D⁴ u‖_{Lᵖ} ≤ C * ‖Δ_x² u + e^{iθ} ∂_t⁴ u‖_{Lᵖ}`. -/
theorem exists_eLpNorm_iteratedFDeriv_four_le_agmon
    {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) :
    ∃ C : ℝ≥0, ∀ {θ : ℝ}, θ ∈ Icc (-(π / 2)) (π / 2) → ∀ u : 𝓢(WithLp 2 (ℝ × V), F),
      eLpNorm (iteratedFDeriv ℝ 4 ⇑u) p volume ≤
        C * eLpNorm (⇑(agmonSpaceTimeOperator θ u : 𝓢(WithLp 2 (ℝ × V), F))) p volume := by
  set W := WithLp 2 (ℝ × V)
  set b := stdOrthonormalBasis ℝ W
  choose C hC using fun r : Fin 4 → Fin (finrank ℝ W) ↦
    exists_eLpNorm_lineDerivOp_four_le_agmon (V := V) (F := F) (fun j ↦ b (r j)) hp hp_top
  refine ⟨∑ r, C r, fun {θ} hθ u ↦
    (eLpNorm_iteratedFDeriv_le_sum_basis (V := W) (k := 4) hp.le u).trans ?_⟩
  calc ∑ r : Fin 4 → Fin (finrank ℝ W), eLpNorm (⇑(∂^{fun j ↦ b (r j)} u : 𝓢(W, F))) p volume
      ≤ ∑ r, (C r : ℝ≥0∞) * eLpNorm (⇑(agmonSpaceTimeOperator θ u : 𝓢(W, F))) p volume :=
        Finset.sum_le_sum fun r _ ↦ hC r hθ u
    _ = ((∑ r, C r : ℝ≥0) : ℝ≥0∞) * eLpNorm (⇑(agmonSpaceTimeOperator θ u : 𝓢(W, F))) p volume := by
        rw [ENNReal.ofNNReal_finsetSum, Finset.sum_mul]

end AgmonSchwartz

end AgmonSpaceTime

/-! ### Part 5: Positive and Negative Witnesses -/

section Witnesses

/-- **Positive Gaussian witness.** The 1D Gaussian `g(x) = exp (-x²)` on `ℝ` has strictly positive
`Lᵖ` norm for `1 < p < ∞` and satisfies `g 0 = 1`, witnessing non-vacuity of the biharmonic
Calderón–Zygmund and sectorial resolvent estimates. -/
theorem gaussian_biharmonic_eLpNorm_pos {p : ℝ≥0∞} (hp : 1 < p) :
    let g : 𝓢(ℝ, ℂ) := SchwartzMap.gaussian (V := ℝ) (b := (1 : ℂ)) (by simp)
    0 < eLpNorm (⇑g) p volume ∧ g 0 = 1 := by
  intro g
  refine ⟨?_, by simp [g]⟩
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  refine pos_iff_ne_zero.2 fun h0 ↦ ?_
  rw [eLpNorm_eq_zero_iff hp0] at h0
  have hpt := congrFun ((g.continuous.ae_eq_iff_eq volume continuous_zero).1 h0) 0
  simp [g] at hpt

/-- **Negative Agmon ellipticity-failure witness at `θ = π`.** Outside the sector `[-π / 2, π / 2]`,
at `θ = π`, `agmonPrincipalSymbol π` vanishes at the nonzero space-time frequency `ζ = (1, 1)` on
`WithLp 2 (ℝ × ℝ)`, because `(2π · 1)⁴ + e^{iπ} (2π · 1)⁴ = 0`. -/
theorem agmonPrincipalSymbol_pi_eq_zero :
    let ζ : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (1, 1)
    ζ ≠ 0 ∧ agmonPrincipalSymbol π ζ = 0 := by
  refine ⟨fun h ↦ one_ne_zero (congrArg (fun z ↦ (WithLp.ofLp z).1) h), ?_⟩
  simp [agmonPrincipalSymbol_def, Complex.exp_pi_mul_I]

end Witnesses

end TauCeti.PDE
