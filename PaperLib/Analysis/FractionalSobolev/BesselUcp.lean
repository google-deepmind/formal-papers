module

public import PaperLib.Analysis.FractionalSobolev.UniqueContinuation
public import Mathlib.Analysis.Distribution.Support
public import Mathlib.Analysis.FunctionalSpaces.BesselPotentialSpace
public import TauCeti.Analysis.Sobolev.BesselPotential.ComplexOrder
public import TauCeti.Analysis.Sobolev.BesselPotential.Schwartz

import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
import TauCeti.Analysis.Convolution.Young
import TauCeti.Analysis.Distribution.SchwartzSpace.Convolution
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Distribution.TemperedDistribution.Convolution
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Sobolev.BesselPotential.Duality
import TauCeti.Analysis.Sobolev.BesselPotential.Inclusion
import TauCeti.Analysis.Sobolev.BesselPotential.Multiplication
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Unique Continuation in Bessel Potential Spaces

For a nontrivial finite-dimensional real inner product space `E`, fractional order `0 < s < 1`,
and arbitrary Bessel regularity `r ∈ ℝ` and integrability exponent `1 ≤ p ≤ ∞`, this module
develops the distributional fractional Laplacian on Mathlib's Bessel potential spaces
`H^{r, p}(E, ℂ)` and proves the Unique Continuation Principle across the full Bessel potential
scale `H^{r, p}(E, ℂ)` (`r ∈ ℝ`, `1 ≤ p ≤ ∞`) and Hilbert energy scale `H^r(E)` via smooth radial
mollification reduced to `UniqueContinuation.ae_eq_zero_of_memWeightedLs_of_isFracLaplacianZeroOn`.

## Main declarations

* `TauCeti.RealFracSobolev.isVanishingOn_toDistr_iff_hasCompactSupport`,
  `TauCeti.RealFracSobolev.besselFracLaplacianPairing`,
  `TauCeti.RealFracSobolev.IsBesselFracLaplacianZeroOn`:
  distributional vanishing (via `Distribution.IsVanishingOn`) and fractional Laplacian pairing on
  `H^{r, p}(E, ℂ)` (`r ∈ ℝ`, `1 ≤ p ≤ ∞`, via `SchwartzMap.besselPotentialCLM`), with
  compatibility at `r = 0`, on Schwartz embeddings, and on `RealFracSobolev E s`, together with
  `[Nontrivial E]` positive and negative witnesses.
* `TauCeti.RealFracSobolev.eq_zero_of_bessel_ucp`,
  `TauCeti.RealFracSobolev.eq_zero_of_energy_ucp`:
  unconditional Unique Continuation Principle across the Bessel potential scale `H^{r, p}(E, ℂ)`
  (`r ∈ ℝ`, `1 ≤ p ≤ ∞`) and fractional Sobolev energy spaces `H^r(E)`.

## References

* Gunther Uhlmann, Philipp Zimmermann, *Fractional Calderón problem with
  $L^{\infty}$-conductivities*, arXiv:2610.17524 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open PaperLib (RealFracSobolev)
open PaperLib.RealFracSobolev

namespace TauCeti.RealFracSobolev

open Filter FourierTransform MeasureTheory Metric Set TemperedDistribution TopologicalSpace
open scoped BesselPotentialSpace Convolution ENNReal FourierTransform InnerProductSpace NNReal
  Pointwise Real RealInnerProductSpace SchwartzMap Topology

/-! ### Part 1: Bessel-Potential Distributional Vanishing and Fractional Laplacian -/

section BesselDistributionalPairing

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Distributional vanishing `Distribution.IsVanishingOn u.toDistr V` on `H^{r, p}(E, ℂ)` is
equivalent to vanishing on all smooth compactly supported complex test functions with support in
`V`. -/
theorem isVanishingOn_toDistr_iff_hasCompactSupport {r : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : H^{r, p}(E, ℂ)) (V : Set E) :
    Distribution.IsVanishingOn u.toDistr V ↔
      ∀ (φ : E → ℂ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ),
        tsupport φ ⊆ V → u.toDistr (hc.toSchwartzMap hφ) = 0 := by
  refine ⟨fun h φ hφ hc hsupp ↦ h (hc.toSchwartzMap hφ) hsupp, fun hc f hf ↦ ?_⟩
  set b : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩
  have ht := SchwartzMap.tendsto_smulLeftCLM_comp_smul (𝕜 := ℝ) f
    (g := b.hasCompactSupport.toSchwartzMap b.contDiff)
    (b.one_of_mem_closedBall (mem_closedBall_self b.rIn_pos.le))
  have hT := (u.toDistr.continuous.tendsto f).comp
    (ht.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ)))
  refine tendsto_nhds_unique hT (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hcs : HasCompactSupport (fun x ↦ b (ε • x)) := b.hasCompactSupport.comp_smul hε
  have hg := hcs.hasTemperateGrowth (b.contDiff.comp (contDiff_const_smul _))
  set g : 𝓢(E, ℂ) := SchwartzMap.smulLeftCLM ℂ (fun x ↦ b (ε • x)) f
  have hg_cs : HasCompactSupport (g : E → ℂ) := by
    rw [SchwartzMap.smulLeftCLM_apply hg]; exact hcs.smul_right
  have hg_supp : tsupport (g : E → ℂ) ⊆ V := by
    rw [SchwartzMap.smulLeftCLM_apply hg]; exact (tsupport_smul_subset_right _ _).trans hf
  have h0 := hc g (g.smooth ⊤) hg_cs hg_supp
  refine h0.symm.trans (congrArg u.toDistr ?_)
  ext x
  rfl

/-- Explicit integral representation `u.toDistr ψ = ∫ x, u.toLp x * (J^{-r} ψ) x` for any
`u ∈ H^{r, p}(E, ℂ)` (`1 ≤ p ≤ ∞`) and `ψ ∈ 𝓢(E, ℂ)`. -/
theorem toDistr_apply_eq_integral_besselPotentialCLM {r : ℝ} {p : ℝ≥0∞} [hp : Fact (1 ≤ p)]
    (u : H^{r, p}(E, ℂ)) (ψ : 𝓢(E, ℂ)) :
    u.toDistr ψ = ∫ x : E, u.toLp x * SchwartzMap.besselPotentialCLM (-(r : ℂ)) ψ x := by
  have hconj := ENNReal.HolderConjugate.conjExponent hp.out
  have : Fact (1 ≤ p.conjExponent) := ⟨ENNReal.HolderConjugate.symm.one_le p.conjExponent p⟩
  rw [BesselPotentialSpace.toDistr_apply_eq_besselPotentialPairing p.conjExponent u ψ,
    ContinuousLinearMap.besselPotentialPairing_apply]
  refine integral_congr_ae ?_
  filter_upwards [SchwartzMap.coeFn_toLp_toBesselPotentialSpaceCLM (s := -r)
    (p := p.conjExponent) ψ] with x hx
  rw [hx, ContinuousLinearMap.flip_apply, ContinuousLinearMap.lsmul_apply, smul_eq_mul, mul_comm,
    ← Complex.ofReal_neg, SchwartzMap.besselPotentialCLM_ofReal]

private theorem aestronglyMeasurable_fracLaplacianPointwise_real (s : ℝ) {φ : E → ℝ}
    (hφ : Continuous φ) : AEStronglyMeasurable (fracLaplacianPointwise s φ) volume := by
  rw [funext (fracLaplacianPointwise_def s φ)]
  have hm1 : Continuous (fun p : E × E ↦ φ (p.1 + p.2) + φ (p.1 - p.2) - 2 * φ p.1) := by fun_prop
  have hm2 : Measurable (fun p : E × E ↦ (‖p.2‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s))⁻¹) :=
    ((measurable_norm.comp measurable_snd).pow_const _).inv
  exact ((hm1.aestronglyMeasurable.mul hm2.aestronglyMeasurable).congr
    (.of_forall fun _ ↦ (div_eq_mul_inv _ _).symm)).integral_prod_right'.const_mul _

private theorem aestronglyMeasurable_fracLaplacianPointwiseC' (s : ℝ) {φ : E → ℂ}
    (hφ : Continuous φ) : AEStronglyMeasurable (fracLaplacianPointwiseC s φ) volume := by
  rw [funext (fracLaplacianPointwiseC_def s φ)]
  have hm1 : Continuous (fun p : E × E ↦ φ (p.1 + p.2) + φ (p.1 - p.2) - 2 * φ p.1) := by fun_prop
  have hm2 : Measurable (fun p : E × E ↦
      (((‖p.2‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s) : ℝ) : ℂ))⁻¹) :=
    (Complex.continuous_ofReal.measurable.comp
      ((measurable_norm.comp measurable_snd).pow_const _)).inv
  exact ((hm1.aestronglyMeasurable.mul hm2.aestronglyMeasurable).congr
    (.of_forall fun _ ↦ (div_eq_mul_inv _ _).symm)).integral_prod_right'.const_mul _

/-- For every `r ∈ ℝ`, `1 ≤ p ≤ ∞`, `0 < s < 1`, `u ∈ H^{r, p}(E, ℂ)`, and `φ ∈ 𝓢(E, ℂ)`,
`x ↦ u.toLp x * (-Δ)^s (J^{-r} φ) x` is Bochner integrable on `E`. -/
theorem integrable_toLp_mul_fracLaplacianPointwiseC_besselPotentialCLM [Nontrivial E]
    {s r : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) {p : ℝ≥0∞} [hp : Fact (1 ≤ p)]
    (u : H^{r, p}(E, ℂ)) (φ : 𝓢(E, ℂ)) :
    Integrable (fun x : E ↦
      u.toLp x * fracLaplacianPointwiseC s (SchwartzMap.besselPotentialCLM (-(r : ℂ)) φ) x)
      volume := by
  set ψ : 𝓢(E, ℂ) := SchwartzMap.besselPotentialCLM (-(r : ℂ)) φ
  obtain ⟨C, _, hbd⟩ := exists_bound_fracLaplacianPointwiseC_schwartz hs₀ hs₁ ψ
  have hu_Ls := memWeightedLs_of_memLp hs₀ hp.out (Lp.memLp u.toLp).norm
  refine (hu_Ls.integrable_weighted.norm.const_mul C).mono' ((Lp.aestronglyMeasurable u.toLp).mul
    (aestronglyMeasurable_fracLaplacianPointwiseC' s ψ.continuous)) (.of_forall fun x ↦ ?_)
  have hden : 0 < 1 + ‖x‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s) :=
    lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg x) _))
  rw [norm_mul, Real.norm_eq_abs, abs_div, abs_norm, abs_of_pos hden]
  exact (mul_le_mul_of_nonneg_left (hbd x) (norm_nonneg _)).trans_eq (by ring)

/-- Distributional fractional Laplacian pairing `⟨(-Δ)^s u, φ⟩` for `u ∈ H^{r, p}(E, ℂ)` and
`φ ∈ 𝓢(E, ℂ)`, defined by `∫ x, (J^r u)(x) * (-Δ)^s (J^{-r} φ)(x)`. -/
def besselFracLaplacianPairing (s : ℝ) {r : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : H^{r, p}(E, ℂ)) (φ : 𝓢(E, ℂ)) : ℂ :=
  ∫ x : E, u.toLp x * fracLaplacianPointwiseC s (SchwartzMap.besselPotentialCLM (-(r : ℂ)) φ) x

/-- Definitional formula for `besselFracLaplacianPairing`. -/
theorem besselFracLaplacianPairing_def (s : ℝ) {r : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : H^{r, p}(E, ℂ)) (φ : 𝓢(E, ℂ)) : besselFracLaplacianPairing s u φ =
      ∫ x : E, u.toLp x *
        fracLaplacianPointwiseC s (SchwartzMap.besselPotentialCLM (-(r : ℂ)) φ) x := by rfl

@[simp, grind =]
theorem besselFracLaplacianPairing_zero_left (s : ℝ) {r : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (φ : 𝓢(E, ℂ)) : besselFracLaplacianPairing s (0 : H^{r, p}(E, ℂ)) φ = 0 := by
  rw [besselFracLaplacianPairing_def]; refine integral_eq_zero_of_ae ?_
  filter_upwards [Lp.coeFn_zero ℂ p (volume : Measure E)] with x hx
  rw [BesselPotentialSpace.toLp_zero, hx, Pi.zero_apply, zero_mul]

@[simp, grind =]
theorem besselFracLaplacianPairing_zero_right (s : ℝ) {r : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : H^{r, p}(E, ℂ)) : besselFracLaplacianPairing s u (0 : 𝓢(E, ℂ)) = 0 := by
  simp [besselFracLaplacianPairing_def]

/-- Distributional vanishing `(-Δ)^s u = 0` in `𝒟'(V)` for `u ∈ H^{r, p}(E, ℂ)`: the pairing
`besselFracLaplacianPairing s u (hc.toSchwartzMap hφ)` vanishes for every smooth compactly
supported complex test function `φ : E → ℂ` with `tsupport φ ⊆ V`. -/
def IsBesselFracLaplacianZeroOn (s : ℝ) {r : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : H^{r, p}(E, ℂ)) (V : Set E) : Prop :=
  ∀ (φ : E → ℂ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ),
    tsupport φ ⊆ V → besselFracLaplacianPairing s u (hc.toSchwartzMap hφ) = 0

/-- Definitional expansion of `IsBesselFracLaplacianZeroOn`. -/
theorem isBesselFracLaplacianZeroOn_def (s : ℝ) {r : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : H^{r, p}(E, ℂ)) (V : Set E) : IsBesselFracLaplacianZeroOn s u V =
      (∀ (φ : E → ℂ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ),
        tsupport φ ⊆ V → besselFracLaplacianPairing s u (hc.toSchwartzMap hφ) = 0) := by rfl

/-- Characterization of `IsBesselFracLaplacianZeroOn`. -/
@[simp, grind =]
theorem isBesselFracLaplacianZeroOn_iff (s : ℝ) {r : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : H^{r, p}(E, ℂ)) (V : Set E) : IsBesselFracLaplacianZeroOn s u V ↔
      ∀ (φ : E → ℂ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ),
        tsupport φ ⊆ V → besselFracLaplacianPairing s u (hc.toSchwartzMap hφ) = 0 := Iff.rfl

/-- Monotonicity of `IsBesselFracLaplacianZeroOn` under domain shrinking. -/
theorem IsBesselFracLaplacianZeroOn.mono {s r : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {u : H^{r, p}(E, ℂ)} {V₁ V₂ : Set E} (hV : V₁ ⊆ V₂)
    (hu : IsBesselFracLaplacianZeroOn s u V₂) : IsBesselFracLaplacianZeroOn s u V₁ :=
  fun φ hφ hc hsupp ↦ hu φ hφ hc (hsupp.trans hV)

/-- The zero element satisfies `IsBesselFracLaplacianZeroOn s 0 V` on every set `V`. -/
theorem isBesselFracLaplacianZeroOn_zero (s r : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (V : Set E) :
    IsBesselFracLaplacianZeroOn s (0 : H^{r, p}(E, ℂ)) V := fun _ _ _ _ ↦ by simp

/-- At `r = 0`, `besselFracLaplacianPairing` on real `L^p` functions and real test functions
agrees with `fracLaplacianPairing`. -/
theorem besselFracLaplacianPairing_zero_ofReal (s : ℝ) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (g : Lp ℝ p (volume : Measure E)) (φ : 𝓢(E, ℝ)) :
    besselFracLaplacianPairing s (BesselPotentialSpace.ofLp 0 (Complex.ofRealCLM.compLp g))
        (φ.postcompCLM Complex.ofRealCLM) = (fracLaplacianPairing s g φ : ℂ) := by
  rw [besselFracLaplacianPairing_def, BesselPotentialSpace.toLp_ofLp, Complex.ofReal_zero, neg_zero,
    SchwartzMap.besselPotentialCLM_zero, ContinuousLinearMap.id_apply, fracLaplacianPairing_def,
    ← integral_complex_ofReal]
  have hfn : ⇑(φ.postcompCLM Complex.ofRealCLM) = fun y : E ↦ (φ y : ℂ) := funext fun _ ↦ rfl
  rw [hfn]; refine integral_congr_ae ?_
  filter_upwards [Complex.ofRealCLM.coeFn_compLp g] with x hx
  rw [hx, Complex.ofRealCLM_apply, fracLaplacianPointwiseC_ofReal, Complex.ofReal_mul]

private theorem besselPotentialCLM_compSubConstCLM (t : ℝ) (a : E) (φ : 𝓢(E, ℂ)) :
    SchwartzMap.besselPotentialCLM (t : ℂ) (φ.compSubConstCLM ℂ a) =
      (SchwartzMap.besselPotentialCLM (t : ℂ) φ).compSubConstCLM ℂ a := by
  rw [SchwartzMap.besselPotentialCLM_ofReal]
  exact SchwartzMap.fourierMultiplierCLM_compSubConstCLM (by fun_prop) φ a

private theorem integrable_second_diff_schwartz_prod [Nontrivial E] {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) {f : E → ℂ} (hf : Integrable f volume) (ψ : 𝓢(E, ℂ)) :
    Integrable (Function.uncurry fun x h : E ↦ f x * ((ψ (x + h) + ψ (x - h) - 2 * ψ x) /
        ((‖h‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s) : ℝ) : ℂ)))
      ((volume : Measure E).prod volume) := by
  set α : ℝ := (Module.finrank ℝ E : ℝ) + 2 * s
  have hα_pos : 0 < α := by have := Module.finrank_pos (R := ℝ) (M := E); positivity
  have hm1 : Continuous (fun p : E × E ↦ ψ (p.1 + p.2) + ψ (p.1 - p.2) - 2 * ψ p.1) := by fun_prop
  have hm2 : Measurable (fun p : E × E ↦ (((‖p.2‖ ^ α : ℝ) : ℂ))⁻¹) :=
    (Complex.continuous_ofReal.measurable.comp
      ((measurable_norm.comp measurable_snd).pow_const _)).inv
  have hmeas_prod : AEStronglyMeasurable (Function.uncurry fun x h : E ↦
      f x * ((ψ (x + h) + ψ (x - h) - 2 * ψ x) / ((‖h‖ ^ α : ℝ) : ℂ)))
      ((volume : Measure E).prod volume) :=
    (hf.aestronglyMeasurable.comp_fst.mul
      (hm1.aestronglyMeasurable.mul hm2.aestronglyMeasurable)).congr
      (.of_forall fun p ↦ by simp [Function.uncurry, div_eq_mul_inv])
  have hball_int : IntegrableOn (fun h : E ↦ ‖h‖ ^ (2 - α)) (ball (0 : E) 1) volume :=
    integrableOn_ball_of_norm_le_rpow Module.finrank_pos (C := 1) (α := α - 2)
      (by dsimp [α]; linarith) (.of_forall fun h ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg h) _), one_mul]
        exact le_of_eq (by congr 1; ring)) (measurable_norm.pow_const _).aestronglyMeasurable
  have hcompl_int : IntegrableOn (fun h : E ↦ ‖h‖ ^ (-α)) (ball (0 : E) 1)ᶜ volume := by
    refine (((integrable_one_add_norm (μ := (volume : Measure E)) (r := α)
        (by dsimp [α]; linarith)).const_mul (2 ^ α)).integrableOn).mono'
      (measurable_norm.pow_const _).aestronglyMeasurable.restrict
      ((ae_restrict_iff' isOpen_ball.isClosed_compl.measurableSet).mpr (.of_forall fun h hh ↦ ?_))
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg h) _)]
    have hge1 : 1 ≤ ‖h‖ := by simpa [mem_ball, dist_zero_right] using hh
    have h1 := Real.rpow_le_rpow_of_nonpos (by linarith : 0 < 1 + ‖h‖)
      (by linarith : 1 + ‖h‖ ≤ 2 * ‖h‖) (neg_nonpos.mpr hα_pos.le)
    rw [Real.mul_rpow zero_le_two (by linarith), Real.rpow_neg zero_le_two] at h1
    calc ‖h‖ ^ (-α) = 2 ^ α * ((2 ^ α)⁻¹ * ‖h‖ ^ (-α)) := by
          rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
      _ ≤ 2 ^ α * (1 + ‖h‖) ^ (-α) := mul_le_mul_of_nonneg_left h1 (by positivity)
  set S₀ : ℝ := SchwartzMap.seminorm ℝ 0 0 ψ
  set S₂ : ℝ := SchwartzMap.seminorm ℝ 0 2 ψ
  have hsec_le : ∀ x h : E, ‖ψ (x + h) + ψ (x - h) - 2 * ψ x‖ ≤ 2 * S₂ * ‖h‖ ^ 2 := fun x h ↦ by
    let g : ℝ → ℂ := fun t ↦ ψ (x + t • h) + ψ (x - t • h) - 2 * ψ x
    let g' : ℝ → ℂ := fun t ↦ (fderiv ℝ ψ (x + t • h) - fderiv ℝ ψ (x - t • h)) h
    have hψ_d : Differentiable ℝ ψ := (ψ.smooth ⊤).differentiable (by simp)
    have hfd_d : Differentiable ℝ (fderiv ℝ ψ) :=
      ((ψ.smooth ⊤).fderiv_right (m := (1 : ℕ∞)) (by simp)).differentiable (by simp)
    have hdiff : ∀ t : ℝ, HasDerivAt g (g' t) t := fun t ↦ by
      have h1 : HasDerivAt (fun u : ℝ ↦ x + u • h) h t := by
        simpa using ((hasDerivAt_id t).smul_const h).const_add x
      have h2 : HasDerivAt (fun u : ℝ ↦ x - u • h) (-h) t := by
        simpa using ((hasDerivAt_id t).smul_const h).const_sub x
      have hf1 : HasDerivAt (fun u : ℝ ↦ ψ (x + u • h)) (fderiv ℝ ψ (x + t • h) h) t :=
        hψ_d.differentiableAt.hasFDerivAt.comp_hasDerivAt t h1
      have hf2 : HasDerivAt (fun u : ℝ ↦ ψ (x - u • h)) (-(fderiv ℝ ψ (x - t • h) h)) t := by
        simpa [Function.comp_def] using hψ_d.differentiableAt.hasFDerivAt.comp_hasDerivAt t h2
      convert (hf1.add hf2).sub_const (2 * ψ x) using 1
    have hbd_g : ∀ t ∈ Icc (0 : ℝ) 1, ‖g' t‖ ≤ 2 * S₂ * ‖h‖ ^ 2 := fun t ht ↦ by
      have hseg : ∀ y ∈ closedBall x ‖h‖, ‖fderiv ℝ (fderiv ℝ ψ) y‖ ≤ S₂ := fun y _ ↦ by
        have hn := norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (f := (ψ : E → ℂ)) (x := y) (n := 1)
        rw [norm_iteratedFDeriv_one] at hn
        exact hn ▸ SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ ψ 2 y
      have hmem1 : x + t • h ∈ closedBall x ‖h‖ := by
        rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
        exact mul_le_of_le_one_left (norm_nonneg h) ht.2
      have hmem2 : x - t • h ∈ closedBall x ‖h‖ := by
        rw [mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
          Real.norm_of_nonneg ht.1]
        exact mul_le_of_le_one_left (norm_nonneg h) ht.2
      have hmv := (convex_closedBall x ‖h‖).norm_image_sub_le_of_norm_fderiv_le
        (fun y _ ↦ hfd_d.differentiableAt) hseg hmem2 hmem1
      have hdist : ‖(x + t • h) - (x - t • h)‖ ≤ 2 * ‖h‖ := by
        rw [show (x + t • h) - (x - t • h) = (2 * t) • h by
          calc (x + t • h) - (x - t • h) = t • h + t • h := by abel
            _ = (2 * t) • h := by rw [← add_smul]; ring_nf]
        rw [norm_smul, Real.norm_of_nonneg (by linarith [ht.1])]; nlinarith [ht.2, norm_nonneg h]
      have hS₂_nn : 0 ≤ S₂ := apply_nonneg _ _
      exact (ContinuousLinearMap.le_opNorm _ h).trans <|
        (mul_le_mul_of_nonneg_right hmv (norm_nonneg h)).trans <|
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdist hS₂_nn)
            (norm_nonneg h)).trans_eq (by ring)
    have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t _ ↦ (hdiff t).hasDerivWithinAt) hbd_g
      (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    have hg0 : g 0 = 0 := by simp [g]; ring
    have hg1 : g 1 = ψ (x + h) + ψ (x - h) - 2 * ψ x := by simp [g]
    rw [hg1, hg0, sub_zero] at hmvt; simpa using hmvt
  set M : E → ℝ := fun h ↦ (ball (0 : E) 1).indicator (fun h ↦ 2 * S₂ * ‖h‖ ^ (2 - α)) h +
    (ball (0 : E) 1)ᶜ.indicator (fun h ↦ 4 * S₀ * ‖h‖ ^ (-α)) h
  have hM_int : Integrable M volume :=
    ((integrable_indicator_iff isOpen_ball.measurableSet).mpr (hball_int.const_mul (2 * S₂))).add
      ((integrable_indicator_iff isOpen_ball.isClosed_compl.measurableSet).mpr
        (hcompl_int.const_mul (4 * S₀)))
  refine (hf.norm.mul_prod hM_int).mono' hmeas_prod (.of_forall fun p ↦ ?_)
  dsimp only [Function.uncurry, M]
  rw [norm_mul, norm_div, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg p.2) _)]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  by_cases hp2 : p.2 ∈ ball (0 : E) 1
  · rw [indicator_of_mem hp2, indicator_of_notMem (by simpa using hp2), add_zero]
    by_cases h0 : p.2 = 0
    · have hS₂_nn : 0 ≤ S₂ := apply_nonneg _ _
      rw [h0]; simp only [norm_zero, Real.zero_rpow hα_pos.ne', div_zero]; positivity
    · exact (div_le_div_of_nonneg_right (hsec_le p.1 p.2) (by positivity)).trans_eq
        (by rw [mul_div_assoc, ← Real.rpow_two, ← Real.rpow_sub (norm_pos_iff.mpr h0)])
  · rw [indicator_of_notMem hp2, indicator_of_mem hp2, zero_add,
      Real.rpow_neg (norm_nonneg p.2), ← div_eq_mul_inv]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have h1 := ψ.norm_le_seminorm ℝ (p.1 + p.2)
    have h2 := ψ.norm_le_seminorm ℝ (p.1 - p.2)
    have h3 := ψ.norm_le_seminorm ℝ p.1
    calc ‖ψ (p.1 + p.2) + ψ (p.1 - p.2) - 2 * ψ p.1‖
        ≤ ‖ψ (p.1 + p.2) + ψ (p.1 - p.2)‖ + ‖2 * ψ p.1‖ := norm_sub_le _ _
      _ ≤ ‖ψ (p.1 + p.2)‖ + ‖ψ (p.1 - p.2)‖ + 2 * ‖ψ p.1‖ := by
          rw [norm_mul, Complex.norm_ofNat]; linarith [norm_add_le (ψ (p.1 + p.2)) (ψ (p.1 - p.2))]
      _ ≤ 4 * S₀ := by linarith

/-- **Bessel-multiplier invariance of the fractional Laplacian pairing on Schwartz functions**:
for `0 < s < 1`, any `t : ℝ`, and `θ, ψ ∈ 𝓢(E, ℂ)`,
`∫ x, (J^t θ)(x) * (-Δ)^s (J^{-t} ψ)(x) = ∫ x, θ(x) * (-Δ)^s ψ(x)`. -/
theorem integral_besselPotentialCLM_mul_fracLaplacianPointwiseC [Nontrivial E]
    {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (t : ℝ) (θ ψ : 𝓢(E, ℂ)) :
    ∫ x : E, SchwartzMap.besselPotentialCLM (t : ℂ) θ x *
        fracLaplacianPointwiseC s (SchwartzMap.besselPotentialCLM (-(t : ℂ)) ψ) x =
      ∫ x : E, θ x * fracLaplacianPointwiseC s ψ x := by
  set α : ℝ := (Module.finrank ℝ E : ℝ) + 2 * s
  set c : ℂ := -(((MeasureTheory.fractionalKernelConst (Module.finrank ℝ E) (2 * s) / 2 : ℝ) : ℂ))
  have hrewrite : ∀ (f φ : 𝓢(E, ℂ)), ∫ x : E, f x * fracLaplacianPointwiseC s φ x =
      c * ∫ h : E, ((‖h‖ ^ α : ℝ) : ℂ)⁻¹ *
        ∫ x : E, f x * (φ (x + h) + φ (x - h) - 2 * φ x) := fun f φ ↦ by
    have hprod := integrable_second_diff_schwartz_prod hs₀ hs₁ f.integrable φ
    have hlhs : ∫ x : E, f x * fracLaplacianPointwiseC s φ x = c * ∫ x : E, ∫ h : E,
        f x * ((φ (x + h) + φ (x - h) - 2 * φ x) / ((‖h‖ ^ α : ℝ) : ℂ)) := by
      rw [← integral_const_mul]; exact integral_congr_ae (.of_forall fun x ↦ by
        dsimp only; rw [fracLaplacianPointwiseC_def]
        dsimp only [c, α]; rw [mul_left_comm (f x), ← integral_const_mul (f x)])
    rw [hlhs, integral_integral_swap hprod]; congr 1
    exact integral_congr_ae (.of_forall fun h ↦ by
      dsimp only; rw [← integral_const_mul]
      exact integral_congr_ae (.of_forall fun x ↦ by dsimp only; ring))
  rw [hrewrite (SchwartzMap.besselPotentialCLM (t : ℂ) θ)
      (SchwartzMap.besselPotentialCLM (-(t : ℂ)) ψ), hrewrite θ ψ]
  congr 1; refine integral_congr_ae (.of_forall fun h ↦ ?_); dsimp only; congr 1
  set Sψ : 𝓢(E, ℂ) := ψ.compSubConstCLM ℂ (-h) + ψ.compSubConstCLM ℂ h - (2 : ℂ) • ψ
  have hS_comm : SchwartzMap.besselPotentialCLM (-(t : ℂ)) Sψ =
      (SchwartzMap.besselPotentialCLM (-(t : ℂ)) ψ).compSubConstCLM ℂ (-h) +
      (SchwartzMap.besselPotentialCLM (-(t : ℂ)) ψ).compSubConstCLM ℂ h -
      (2 : ℂ) • SchwartzMap.besselPotentialCLM (-(t : ℂ)) ψ := by
    simp only [Sψ, map_sub, map_add, map_smul, ← Complex.ofReal_neg,
      besselPotentialCLM_compSubConstCLM]
  have hinner_lhs : ∀ x : E, SchwartzMap.besselPotentialCLM (t : ℂ) θ x *
        (SchwartzMap.besselPotentialCLM (-(t : ℂ)) ψ (x + h) +
          SchwartzMap.besselPotentialCLM (-(t : ℂ)) ψ (x - h) -
          2 * SchwartzMap.besselPotentialCLM (-(t : ℂ)) ψ x) =
      ContinuousLinearMap.mul ℂ ℂ (SchwartzMap.besselPotentialCLM (t : ℂ) θ x)
        (SchwartzMap.besselPotentialCLM (-(t : ℂ)) Sψ x) :=
    fun x ↦ by rw [hS_comm]; simp [sub_neg_eq_add]
  have hinner_rhs : ∀ x : E, θ x * (ψ (x + h) + ψ (x - h) - 2 * ψ x) =
      ContinuousLinearMap.mul ℂ ℂ (θ x) (Sψ x) := fun x ↦ by simp [Sψ, sub_neg_eq_add]
  simp_rw [hinner_lhs, hinner_rhs, SchwartzMap.besselPotentialCLM_ofReal]
  rw [SchwartzMap.integral_bilin_fourierMultiplierCLM_eq (by fun_prop) θ _
    (ContinuousLinearMap.mul ℂ ℂ)]
  have heven : (fun ξ : E ↦ (((1 + ‖-ξ‖ ^ 2) ^ (t / 2) : ℝ) : ℂ)) =
      fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (t / 2) : ℝ) : ℂ) := funext fun ξ ↦ by simp
  rw [heven, ← SchwartzMap.besselPotentialCLM_ofReal,
    SchwartzMap.besselPotentialCLM_besselPotentialCLM_apply, neg_add_cancel,
    SchwartzMap.besselPotentialCLM_zero, ContinuousLinearMap.id_apply]

/-- On Schwartz elements embedded in `H^{r, p}(E, ℂ)`, `besselFracLaplacianPairing` agrees with
the standard Schwartz pairing `∫ x, θ x * (-Δ)^s ψ x`. -/
theorem besselFracLaplacianPairing_toBesselPotentialSpaceCLM [Nontrivial E]
    {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (r : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (θ ψ : 𝓢(E, ℂ)) :
    besselFracLaplacianPairing s (SchwartzMap.toBesselPotentialSpaceCLM r p θ) ψ =
      ∫ x : E, θ x * fracLaplacianPointwiseC s ψ x := by
  rw [besselFracLaplacianPairing_def]
  have hcongr : ∫ x : E, (SchwartzMap.toBesselPotentialSpaceCLM r p θ).toLp x *
        fracLaplacianPointwiseC s (SchwartzMap.besselPotentialCLM (-(r : ℂ)) ψ) x =
      ∫ x : E, SchwartzMap.besselPotentialCLM (r : ℂ) θ x *
        fracLaplacianPointwiseC s (SchwartzMap.besselPotentialCLM (-(r : ℂ)) ψ) x := by
    refine integral_congr_ae ?_
    filter_upwards [SchwartzMap.coeFn_toLp_toBesselPotentialSpaceCLM (s := r) (p := p) θ] with x hx
    rw [hx, ← SchwartzMap.besselPotentialCLM_ofReal]
  rw [hcongr, integral_besselPotentialCLM_mul_fracLaplacianPointwiseC hs₀ hs₁ r θ ψ]

private theorem memLp_fracLaplacianPointwiseC_schwartz [Nontrivial E]
    {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (q : ℝ≥0∞) (hq : 1 ≤ q) (φ : 𝓢(E, ℂ)) :
    MemLp (fracLaplacianPointwiseC s φ) q volume := by
  obtain ⟨C, hC_nn, hbd⟩ := exists_bound_fracLaplacianPointwiseC_schwartz hs₀ hs₁ φ
  have hm := aestronglyMeasurable_fracLaplacianPointwiseC' s φ.continuous
  have h1 := (memWeightedLs_const (E := E) hs₀ 1).integrable_weighted
  by_cases hq_top : q = ⊤
  · subst hq_top
    exact memLp_top_of_bound hm C (.of_forall fun x ↦ (hbd x).trans
      (div_le_self hC_nn (le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg x) _))))
  · have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
    have hq_ge1 : (1 : ℝ) ≤ q.toReal := by simpa using ENNReal.toReal_mono hq_top hq
    have hdom_int := h1.const_mul (C ^ q.toReal)
    have hle : ∀ x : E, ‖fracLaplacianPointwiseC s φ x‖ₑ ^ q.toReal ≤ ENNReal.ofReal
        (C ^ q.toReal * ((1 : ℝ) / (1 + ‖x‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)))) := fun x ↦ by
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      set t : ℝ := 1 / (1 + ‖x‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s))
      have ht0 : 0 ≤ t := by positivity
      have ht1 : t ≤ 1 := div_le_one_of_le₀
        (le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg x) _)) (by positivity)
      calc ‖fracLaplacianPointwiseC s φ x‖ ^ q.toReal
          ≤ (C * t) ^ q.toReal := Real.rpow_le_rpow (norm_nonneg _)
            (by simpa [t, div_eq_mul_inv] using hbd x) (by positivity)
        _ = C ^ q.toReal * t ^ q.toReal := Real.mul_rpow hC_nn ht0
        _ ≤ C ^ q.toReal * t ^ (1 : ℝ) := mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_ge' ht0 ht1 zero_le_one hq_ge1) (by positivity)
        _ = C ^ q.toReal * t := by rw [Real.rpow_one]
    refine (memLp_iff_lintegral_rpow_eNorm_lt_top hq0 hq_top hm).mpr ?_
    exact (lintegral_mono hle).trans_lt <| (ofReal_integral_eq_lintegral_ofReal hdom_int
      (.of_forall fun _ ↦ by positivity)).symm.trans_lt ENNReal.ofReal_lt_top

/-- Compatibility on `RealFracSobolev E s`: for `0 < s < 1`, `u : RealFracSobolev E s`, and
`φ : 𝓢(E, ℂ)`, `besselFracLaplacianPairing s u.toBessel φ` equals
`∫ x, (u.toLp x : ℂ) * (-Δ)^s φ x`. -/
theorem besselFracLaplacianPairing_toBessel [Nontrivial E]
    {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (u : RealFracSobolev E s) (φ : 𝓢(E, ℂ)) :
    besselFracLaplacianPairing s u.toBessel φ =
      ∫ x : E, (u.toLp x : ℂ) * fracLaplacianPointwiseC s φ x := by
  set ψ : 𝓢(E, ℂ) := SchwartzMap.besselPotentialCLM (-(s : ℂ)) φ
  have hψ_L2 := memLp_fracLaplacianPointwiseC_schwartz hs₀ hs₁ 2 one_le_two ψ
  have hφ_L2 := memLp_fracLaplacianPointwiseC_schwartz hs₀ hs₁ 2 one_le_two φ
  let conjL : ℂ →L[ℝ] ℂ := Complex.conjCLE.toContinuousLinearMap
  let L₁ : H^{s}(E) →L[ℂ] ℂ := (innerSL ℂ (conjL.compLp (hψ_L2.toLp _))).comp
    (BesselPotentialSpace.toLpₗᵢ E ℂ s 2).toLinearIsometry.toContinuousLinearMap
  let L₂ : H^{s}(E) →L[ℂ] ℂ := (innerSL ℂ (conjL.compLp (hφ_L2.toLp _))).comp
    ((BesselPotentialSpace.toLpₗᵢ E ℂ 0 2).toLinearIsometry.toContinuousLinearMap.comp
      (BesselPotentialSpace.inclusion hs₀.le))
  have hinner_eq : ∀ (f : Lp ℂ 2 (volume : Measure E)) {F : E → ℂ} (hF : MemLp F 2 volume),
      ⟪conjL.compLp (hF.toLp _), f⟫_ℂ = ∫ x : E, f x * F x := fun f _ hF ↦ by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [conjL.coeFn_compLp (hF.toLp _), hF.coeFn_toLp] with x hx1 hx2
    simp [conjL, hx1, hx2, RCLike.inner_apply, mul_comm]
  have hL₁_val : ∀ w : H^{s}(E), L₁ w = besselFracLaplacianPairing s w φ := fun w ↦ by
    simp only [L₁, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, BesselPotentialSpace.toLpₗᵢ_apply,
      innerSL_apply_apply, besselFracLaplacianPairing_def]
    exact hinner_eq w.toLp hψ_L2
  have hL₂_val : ∀ w : H^{s}(E), L₂ w = ∫ x : E, (BesselPotentialSpace.inclusion hs₀.le w).toLp x *
      fracLaplacianPointwiseC s φ x := fun w ↦ by
    simp only [L₂, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, BesselPotentialSpace.toLpₗᵢ_apply,
      innerSL_apply_apply]
    exact hinner_eq (BesselPotentialSpace.inclusion hs₀.le w).toLp hφ_L2
  have hL_eq : L₁ = L₂ :=
    BesselPotentialSpace.continuousLinearMap_ext ENNReal.ofNat_ne_top fun θ ↦ by
      rw [hL₁_val, hL₂_val, besselFracLaplacianPairing_toBesselPotentialSpaceCLM hs₀ hs₁ s 2 θ φ,
        BesselPotentialSpace.inclusion_toBesselPotentialSpaceCLM]
      refine integral_congr_ae ?_
      filter_upwards [SchwartzMap.coeFn_toLp_toBesselPotentialSpaceCLM (s := 0) (p := 2) θ]
        with x hx
      rw [hx, ← SchwartzMap.besselPotentialCLM_ofReal, Complex.ofReal_zero,
        SchwartzMap.besselPotentialCLM_zero, ContinuousLinearMap.id_apply]
  have hu_inc : (BesselPotentialSpace.inclusion hs₀.le u.toBessel).toLp =
      Complex.ofRealCLM.compLp u.toLp := by
    have h0 : BesselPotentialSpace.inclusion hs₀.le u.toBessel =
        (BesselPotentialSpace.toLpₗᵢ E ℂ 0 2).symm (Complex.ofRealCLM.compLp u.toLp) := by
      refine BesselPotentialSpace.ext ?_
      rw [BesselPotentialSpace.toDistr_inclusion, toDistr_toBessel,
        BesselPotentialSpace.toDistr_toLpₗᵢ_zero_symm_apply]
    rw [h0, ← BesselPotentialSpace.toLpₗᵢ_apply, LinearIsometryEquiv.apply_symm_apply]
  have happly := congrArg (fun T : H^{s}(E) →L[ℂ] ℂ ↦ T u.toBessel) hL_eq
  rw [hL₁_val, hL₂_val, hu_inc] at happly; rw [happly]; refine integral_congr_ae ?_
  filter_upwards [Complex.ofRealCLM.coeFn_compLp u.toLp] with x hx
  rw [hx, Complex.ofRealCLM_apply]

/-- Compatibility of `besselFracLaplacianPairing` on `RealFracSobolev E s` with
`fracLaplacianPairing` against real Schwartz test functions. -/
theorem besselFracLaplacianPairing_toBessel_ofReal [Nontrivial E]
    {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (u : RealFracSobolev E s) (φ : 𝓢(E, ℝ)) :
    besselFracLaplacianPairing s u.toBessel (φ.postcompCLM Complex.ofRealCLM) =
      (fracLaplacianPairing s u.toLp φ : ℂ) := by
  rw [besselFracLaplacianPairing_toBessel hs₀ hs₁ u, fracLaplacianPairing_def,
    ← integral_complex_ofReal]
  have hfn : ⇑(φ.postcompCLM Complex.ofRealCLM) = fun y : E ↦ (φ y : ℂ) := funext fun _ ↦ rfl
  rw [hfn]; exact integral_congr_ae (.of_forall fun x ↦ by
    dsimp only; rw [fracLaplacianPointwiseC_ofReal, Complex.ofReal_mul])

/-- Compatibility of `besselFracLaplacianPairing` on `RealFracSobolev E s` with
`RealFracSobolev.fracDirichletForm` against real smooth compactly supported test functions. -/
theorem besselFracLaplacianPairing_toBessel_ofCompactSupport [Nontrivial E]
    {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (u : RealFracSobolev E s)
    {φ : E → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) :
    besselFracLaplacianPairing s u.toBessel
        ((hc.toSchwartzMap hφ).postcompCLM Complex.ofRealCLM) =
      (u.fracDirichletForm (ofCompactSupport hφ hc) : ℂ) := by
  rw [besselFracLaplacianPairing_toBessel_ofReal hs₀ hs₁ u]
  have hcoe : ⇑(hc.toSchwartzMap hφ) = φ := rfl
  rw [hcoe, fracLaplacianPairing_eq_fracDirichletForm hs₀ hs₁ u hφ hc]

private theorem bump_sq_integral_pos {c : E} (b : ContDiffBump c) : 0 < ∫ x : E, (b x) ^ 2 := by
  have hcs_sq := b.hasCompactSupport.comp_left (g := fun t : ℝ ↦ t ^ 2) (by norm_num)
  refine (integral_pos_iff_support_of_nonneg (fun x ↦ sq_nonneg _)
    ((b.continuous.pow 2).integrable_of_hasCompactSupport hcs_sq)).mpr ?_
  exact lt_of_lt_of_le (measure_ball_pos volume c b.rIn_pos)
    (measure_mono fun x hx ↦ by simp [b.one_of_mem_closedBall (ball_subset_closedBall hx)])

/-- Positive non-vacuity witness for `Distribution.IsVanishingOn u.toDistr`: for every `r ∈ ℝ` and
`1 ≤ p ≤ ∞` on a nontrivial space `E`, there exists a nonzero `u ∈ H^{r, p}(E, ℂ)` satisfying
`Distribution.IsVanishingOn u.toDistr (ball 0 1)`. -/
theorem exists_nonzero_isVanishingOn_toDistr_ball [Nontrivial E] (r : ℝ) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] :
    ∃ u : H^{r, p}(E, ℂ), u ≠ 0 ∧ Distribution.IsVanishingOn u.toDistr (ball (0 : E) 1) := by
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
  set c : E := (3 : ℝ) • (‖v₀‖⁻¹ • v₀)
  have hc_norm : ‖c‖ = 3 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3), norm_smul, Real.norm_eq_abs,
      abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₀), mul_one]
  let b : ContDiffBump c :=
    { rIn := 1 / 2, rOut := 1, rIn_pos := by norm_num, rIn_lt_rOut := by norm_num }
  set ψ : 𝓢(E, ℂ) :=
    (b.hasCompactSupport.toSchwartzMap b.contDiff).postcompCLM Complex.ofRealCLM
  set u : H^{r, p}(E, ℂ) := SchwartzMap.toBesselPotentialSpaceCLM r p ψ
  refine ⟨u, fun h0 ↦ ?_, fun φ hsupp ↦ ?_⟩
  · have hev : ∫ x : E, ψ x • ψ x = 0 := by
      have h := congrArg (fun T : 𝓢'(E, ℂ) ↦ T ψ) (congrArg BesselPotentialSpace.toDistr h0)
      simpa [u, SchwartzMap.toTemperedDistributionCLM_apply_apply (μ := (volume : Measure E))]
        using h
    have hre : (∫ x : E, ψ x • ψ x).re = 0 := by simpa using congrArg Complex.re hev
    have hre_eq : (∫ x : E, ψ x • ψ x).re = ∫ x : E, (b x) ^ 2 := by
      rw [show (fun x : E ↦ ψ x • ψ x) = fun x : E ↦ (((b x) ^ 2 : ℝ) : ℂ) by
        ext x; simp [ψ, Complex.ofRealCLM_apply, sq], integral_complex_ofReal, Complex.ofReal_re]
    linarith [bump_sq_integral_pos b, hre_eq ▸ hre]
  · rw [SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
      SchwartzMap.toTemperedDistributionCLM_apply_apply (μ := (volume : Measure E))]
    refine integral_eq_zero_of_ae (.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ ball (0 : E) 1
    · have hdist : 1 ≤ dist x c := by
        rw [dist_eq_norm]; have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
        have htri : ‖c‖ - ‖x‖ ≤ ‖x - c‖ := by
          have := norm_sub_norm_le c x; rwa [norm_sub_rev] at this
        linarith
      simp [ψ, Complex.ofRealCLM_apply, b.zero_of_le_dist hdist]
    · simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hsupp hm)]

/-- Negative non-vacuity witness for `Distribution.IsVanishingOn u.toDistr`: for every `r ∈ ℝ` and
`1 ≤ p ≤ ∞` on any finite-dimensional real inner product space `E`, there exists
`u ∈ H^{r, p}(E, ℂ)` violating `Distribution.IsVanishingOn u.toDistr univ`. -/
theorem exists_not_isVanishingOn_toDistr_univ (r : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ∃ u : H^{r, p}(E, ℂ), ¬ Distribution.IsVanishingOn u.toDistr univ := by
  let b : ContDiffBump (0 : E) :=
    { rIn := 1 / 2, rOut := 1, rIn_pos := by norm_num, rIn_lt_rOut := by norm_num }
  set φ : E → ℂ := fun x ↦ (b x : ℂ)
  have hφ : ContDiff ℝ (⊤ : ℕ∞) φ := Complex.ofRealCLM.contDiff.comp b.contDiff
  have hc : HasCompactSupport φ := b.hasCompactSupport.comp_left Complex.ofReal_zero
  set ψ : 𝓢(E, ℂ) := hc.toSchwartzMap hφ
  refine ⟨SchwartzMap.toBesselPotentialSpaceCLM r p ψ, fun hzero ↦ ?_⟩
  have hev : ∫ x : E, ψ x • ψ x = 0 := by
    have h := hzero ψ (subset_univ _)
    rwa [SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
      SchwartzMap.toTemperedDistributionCLM_apply_apply (μ := (volume : Measure E))] at h
  have hre : (∫ x : E, ψ x • ψ x).re = 0 := by simpa using congrArg Complex.re hev
  have hre_eq : (∫ x : E, ψ x • ψ x).re = ∫ x : E, (b x) ^ 2 := by
    rw [show (fun x : E ↦ ψ x • ψ x) = fun x : E ↦ (((b x) ^ 2 : ℝ) : ℂ) by ext x; simp [ψ, φ, sq],
      integral_complex_ofReal, Complex.ofReal_re]
  linarith [bump_sq_integral_pos b, hre_eq ▸ hre]

/-- Positive non-vacuity witness for `IsBesselFracLaplacianZeroOn`: for every `0 < s < 1` and
every set `V ⊆ E` on a nontrivial space `E`, there exists a nonzero element
`u ∈ H^{0, ⊤}(E, ℂ)` satisfying `IsBesselFracLaplacianZeroOn s u V`. -/
theorem exists_nonzero_isBesselFracLaplacianZeroOn [Nontrivial E]
    {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (V : Set E) :
    ∃ u : H^{0, ⊤}(E, ℂ), u ≠ 0 ∧ IsBesselFracLaplacianZeroOn s u V := by
  have h1 : MemLp (fun _ : E ↦ (1 : ℝ)) ⊤ volume := memLp_top_const 1
  set g : Lp ℝ ⊤ (volume : Measure E) := h1.toLp _
  set u : H^{0, ⊤}(E, ℂ) := BesselPotentialSpace.ofLp 0 (Complex.ofRealCLM.compLp g)
  refine ⟨u, fun hu0 ↦ ?_, fun φ hφ hc _ ↦ ?_⟩
  · have hg0 : g = 0 := by
      have hlp0 : Complex.ofRealCLM.compLp g = 0 := by
        simpa [u] using congrArg BesselPotentialSpace.toLp hu0
      refine Lp.ext (EventuallyEq.trans ?_ (Lp.coeFn_zero ℝ ⊤ (volume : Measure E)).symm)
      filter_upwards [Complex.ofRealCLM.coeFn_compLp g,
        Lp.coeFn_zero ℂ ⊤ (volume : Measure E)] with x hx hz
      exact Complex.ofReal_eq_zero.mp (hx.symm.trans (by rw [hlp0, hz, Pi.zero_apply]))
    have hnull : ∀ᵐ x : E ∂volume, False := by
      filter_upwards [h1.coeFn_toLp, Lp.coeFn_zero ℝ ⊤ (volume : Measure E)] with x hx hz
      have hgx : g x = 1 := hx
      exact one_ne_zero (hgx.symm.trans (by rw [hg0, hz, Pi.zero_apply]))
    exact (measure_ball_pos volume (0 : E) zero_lt_one).ne'
      (measure_mono_null (subset_univ _) (by simpa using ae_iff.mp hnull))
  · set ψ : 𝓢(E, ℂ) := hc.toSchwartzMap hφ
    have hu_ae : (u.toLp : E → ℂ) =ᵐ[volume] fun _ ↦ (1 : ℂ) := by
      filter_upwards [Complex.ofRealCLM.coeFn_compLp g, h1.coeFn_toLp] with x hx1 hx2
      have hgx : g x = 1 := hx2; simp [u, hx1, hgx]
    have hcongr1 : besselFracLaplacianPairing s u ψ = ∫ x : E, fracLaplacianPointwiseC s ψ x := by
      rw [besselFracLaplacianPairing_def, Complex.ofReal_zero, neg_zero,
        SchwartzMap.besselPotentialCLM_zero, ContinuousLinearMap.id_apply]
      exact integral_congr_ae (hu_ae.mono fun x hx ↦ by dsimp only; rw [hx, one_mul])
    have hint_ψ : Integrable (fracLaplacianPointwiseC s ψ) volume := by
      have := integrable_toLp_mul_fracLaplacianPointwiseC_besselPotentialCLM hs₀ hs₁ u ψ
      rw [Complex.ofReal_zero, neg_zero, SchwartzMap.besselPotentialCLM_zero,
        ContinuousLinearMap.id_apply] at this
      exact this.congr (hu_ae.mono fun x hx ↦ by dsimp only; rw [hx, one_mul])
    have hint_h := integrable_second_diff_div_rpow_schwartzC hs₀ hs₁ ψ
    have hproj : ∀ (L : ℂ →L[ℝ] ℝ), L 0 = 0 →
        (∀ x : E, L (fracLaplacianPointwiseC s ψ x) =
          fracLaplacianPointwise s (ψ.postcompCLM L) x) →
        L (∫ x : E, fracLaplacianPointwiseC s ψ x) = 0 := fun L hL0 hLpt ↦ by
      rw [← L.integral_comp_comm hint_ψ]
      have hpt : (fun x : E ↦ L (fracLaplacianPointwiseC s ψ x)) =
          fun x : E ↦ (1 : ℝ) * fracLaplacianPointwise s (ψ.postcompCLM L) x :=
        funext fun x ↦ by rw [one_mul]; exact hLpt x
      change ∫ x : E, L (fracLaplacianPointwiseC s ψ x) = 0
      rw [hpt, ← fracLaplacianPairing_def]
      exact (isFracLaplacianZeroOn_iff s _ univ).mp (isFracLaplacianZeroOn_const hs₀ hs₁ 1 univ)
        (ψ.postcompCLM L) ((ψ.postcompCLM L).smooth ⊤) (hc.comp_left hL0) (subset_univ _)
    rw [hcongr1]
    exact Complex.ext
      (hproj Complex.reCLM Complex.zero_re fun x ↦ re_fracLaplacianPointwiseC s ψ x (hint_h x))
      (hproj Complex.imCLM Complex.zero_im fun x ↦ im_fracLaplacianPointwiseC s ψ x (hint_h x))

/-- Negative non-vacuity witness for `IsBesselFracLaplacianZeroOn`: for every `0 < s < 1`,
`r ∈ ℝ`, and `1 ≤ p ≤ ∞` on a nontrivial space `E`, there exists `u ∈ H^{r, p}(E, ℂ)`
violating `IsBesselFracLaplacianZeroOn s u univ`. -/
theorem exists_not_isBesselFracLaplacianZeroOn_univ [Nontrivial E]
    {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (r : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ∃ u : H^{r, p}(E, ℂ), ¬ IsBesselFracLaplacianZeroOn s u univ := by
  let b : ContDiffBump (0 : E) :=
    { rIn := 1 / 2, rOut := 1, rIn_pos := by norm_num, rIn_lt_rOut := by norm_num }
  set φ : E → ℂ := fun x ↦ (b x : ℂ)
  have hφ : ContDiff ℝ (⊤ : ℕ∞) φ := Complex.ofRealCLM.contDiff.comp b.contDiff
  have hc : HasCompactSupport φ := b.hasCompactSupport.comp_left Complex.ofReal_zero
  set ψ : 𝓢(E, ℂ) := hc.toSchwartzMap hφ
  refine ⟨SchwartzMap.toBesselPotentialSpaceCLM r p ψ, fun hzero ↦ ?_⟩
  have hreal_zero : ∀ {V : Set E}, IsFracLaplacianZeroOn s (b : E → ℝ) V := fun {_} ↦ by
    rw [isFracLaplacianZeroOn_iff]
    intro χ hχ hχc _
    set χC : E → ℂ := fun x ↦ (χ x : ℂ)
    have hχC : ContDiff ℝ (⊤ : ℕ∞) χC := Complex.ofRealCLM.contDiff.comp hχ
    have hχCc : HasCompactSupport χC := hχc.comp_left Complex.ofReal_zero
    have hpair := hzero χC hχC hχCc (subset_univ _)
    rw [besselFracLaplacianPairing_toBesselPotentialSpaceCLM hs₀ hs₁ r p ψ
      (hχCc.toSchwartzMap hχC)] at hpair
    have heq : ∫ x : E, ψ x * fracLaplacianPointwiseC s (hχCc.toSchwartzMap hχC) x =
        (fracLaplacianPairing s (b : E → ℝ) χ : ℂ) := by
      rw [fracLaplacianPairing_def, ← integral_complex_ofReal]
      have hψfn : (ψ : E → ℂ) = fun x ↦ (b x : ℂ) := rfl
      have hχfn : ((hχCc.toSchwartzMap hχC : 𝓢(E, ℂ)) : E → ℂ) = fun x ↦ (χ x : ℂ) := rfl
      rw [hψfn, hχfn]; exact integral_congr_ae (.of_forall fun x ↦ by
        dsimp only; rw [fracLaplacianPointwiseC_ofReal, Complex.ofReal_mul])
    exact Complex.ofReal_eq_zero.mp (heq.symm.trans hpair)
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
  set x₁ : E := (3 / ‖v₀‖) • v₀
  have hb_zero_ball : ∀ᵐ x ∂volume, x ∈ ball x₁ 1 → (b : E → ℝ) x = 0 := .of_forall fun x hx ↦ by
    refine b.zero_of_le_dist ?_
    rw [dist_zero_right]
    have hx₁ : ‖x₁‖ = 3 := by
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3),
        abs_norm, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hv₀)]
    have hd : ‖x - x₁‖ < 1 := by simpa [mem_ball, dist_eq_norm] using hx
    have htr : ‖x₁‖ ≤ ‖x‖ + ‖x - x₁‖ := by
      calc ‖x₁‖ = ‖x - (x - x₁)‖ := by abel_nf
        _ ≤ ‖x‖ + ‖x - x₁‖ := norm_sub_le _ _
    linarith
  set u₀ : RealFracSobolev E s := ofCompactSupport b.contDiff b.hasCompactSupport
  have hb_Ls : MemWeightedLs s (b : E → ℝ) :=
    (memWeightedLs_of_memLp hs₀ one_le_two (Lp.memLp u₀.toLp)).congr_ae
      (ofCompactSupport_toLp_ae b.contDiff b.hasCompactSupport)
  have hb_ae0 := ae_eq_zero_of_memWeightedLs_of_isFracLaplacianZeroOn hs₀ hs₁
    isOpen_ball ⟨x₁, mem_ball_self zero_lt_one⟩ hb_Ls hb_zero_ball hreal_zero
  have hnull : ∀ᵐ x ∂volume, x ∉ ball (0 : E) (1 / 2) :=
    hb_ae0.mono fun x hx hx_in ↦ by
      rw [Pi.zero_apply] at hx
      linarith [b.one_of_mem_closedBall (ball_subset_closedBall hx_in), hx]
  exact (measure_ball_pos volume (0 : E) (by norm_num : (0 : ℝ) < 1 / 2)).ne'
    (by simpa only [not_not, Set.ofPred_mem_eq] using ae_iff.mp hnull)

end BesselDistributionalPairing

/-! ### Part 2: Mollification Reduction of Bessel-Potential UCP to `L_s(E)` UCP -/

section BesselUCP

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem fourier_even_of_even {ψ : 𝓢(E, ℂ)} (heven : ∀ x : E, ψ (-x) = ψ x) (ξ : E) :
    (𝓕 ψ : 𝓢(E, ℂ)) (-ξ) = (𝓕 ψ : 𝓢(E, ℂ)) ξ := by
  rw [← SchwartzMap.fourierInv_apply_eq_fourier_neg, SchwartzMap.fourierInv_coe,
    SchwartzMap.fourier_coe, Real.fourierInv_eq_fourier_comp_neg]
  exact congrFun (congrArg 𝓕 (funext heven)) ξ

private theorem besselPotentialCLM_even_of_even (t : ℝ) {ψ : 𝓢(E, ℂ)}
    (heven : ∀ x : E, ψ (-x) = ψ x) (x : E) :
    SchwartzMap.besselPotentialCLM (t : ℂ) ψ (-x) =
      SchwartzMap.besselPotentialCLM (t : ℂ) ψ x := by
  rw [SchwartzMap.besselPotentialCLM_ofReal]
  set w : E → ℂ := fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (t / 2) : ℝ) : ℂ)
  have hw : w.HasTemperateGrowth := by fun_prop
  set Φ : 𝓢(E, ℂ) := SchwartzMap.smulLeftCLM ℂ w (𝓕 ψ)
  have hΦ_even : ∀ ξ : E, Φ (-ξ) = Φ ξ := fun ξ ↦ by
    simp only [Φ, SchwartzMap.smulLeftCLM_apply_apply hw, fourier_even_of_even heven ξ, w,
      norm_neg, smul_eq_mul]
  change (𝓕⁻ Φ) (-x) = (𝓕⁻ Φ) x
  rw [SchwartzMap.fourierInv_apply_eq_fourier_neg, neg_neg, SchwartzMap.fourierInv_coe,
    SchwartzMap.fourier_coe, Real.fourierInv_eq_fourier_comp_neg]
  exact (congrFun (congrArg 𝓕 (funext hΦ_even)) x).symm

private theorem besselPotentialCLM_convolution_comm (t : ℝ) (ψ φ : 𝓢(E, ℂ)) :
    SchwartzMap.convolution (ContinuousLinearMap.lsmul ℂ ℂ)
        (SchwartzMap.besselPotentialCLM (t : ℂ) ψ) φ =
      SchwartzMap.besselPotentialCLM (t : ℂ)
        (SchwartzMap.convolution (ContinuousLinearMap.lsmul ℂ ℂ) ψ φ) := by
  set w : E → ℂ := fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (t / 2) : ℝ) : ℂ)
  have hw : w.HasTemperateGrowth := by fun_prop
  rw [← FourierPair.fourierInv_fourier_eq (F := 𝓢(E, ℂ))
      (SchwartzMap.convolution (ContinuousLinearMap.lsmul ℂ ℂ)
        (SchwartzMap.besselPotentialCLM (t : ℂ) ψ) φ),
    SchwartzMap.fourier_convolution, SchwartzMap.besselPotentialCLM_ofReal,
    SchwartzMap.fourierMultiplierCLM_apply, SchwartzMap.fourierMultiplierCLM_apply,
    FourierTransform.fourier_fourierInv_eq, SchwartzMap.fourier_convolution]
  congr 1; ext ξ
  change (SchwartzMap.smulLeftCLM ℂ w (𝓕 ψ)) ξ * (𝓕 φ) ξ =
    (SchwartzMap.smulLeftCLM ℂ w
      (SchwartzMap.pairing (ContinuousLinearMap.lsmul ℂ ℂ) (𝓕 ψ) (𝓕 φ))) ξ
  rw [SchwartzMap.smulLeftCLM_apply_apply hw, SchwartzMap.smulLeftCLM_apply_apply hw,
    SchwartzMap.pairing_apply_apply, ContinuousLinearMap.lsmul_apply, smul_eq_mul, smul_eq_mul,
    smul_eq_mul, mul_assoc]

private theorem fracLaplacianPointwiseC_convolution_eq [Nontrivial E]
    {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) {K : 𝓢(E, ℂ)} (hK_even : ∀ x : E, K (-x) = K x)
    (φ : 𝓢(E, ℂ)) (y : E) :
    fracLaplacianPointwiseC s (SchwartzMap.convolution (ContinuousLinearMap.lsmul ℂ ℂ) K φ) y =
      ∫ x : E, K (x - y) * fracLaplacianPointwiseC s φ x := by
  set α : ℝ := (Module.finrank ℝ E : ℝ) + 2 * s
  set c : ℂ := -(((MeasureTheory.fractionalKernelConst (Module.finrank ℝ E) (2 * s) / 2 : ℝ) : ℂ))
  have hKy_int : Integrable (fun x : E ↦ K (y - x)) volume :=
    (Measure.measurePreserving_sub_left volume y).integrable_comp_of_integrable K.integrable
  have hconv_val : ∀ z : E, SchwartzMap.convolution (ContinuousLinearMap.lsmul ℂ ℂ) K φ z =
      ∫ x : E, K (z - x) * φ x := fun z ↦ by
    rw [SchwartzMap.convolution_apply, MeasureTheory.convolution_eq_swap]; rfl
  have hdiff_conv : ∀ h : E,
      SchwartzMap.convolution (ContinuousLinearMap.lsmul ℂ ℂ) K φ (y + h) +
        SchwartzMap.convolution (ContinuousLinearMap.lsmul ℂ ℂ) K φ (y - h) -
        2 * SchwartzMap.convolution (ContinuousLinearMap.lsmul ℂ ℂ) K φ y =
        ∫ x : E, K (y - x) * (φ (x + h) + φ (x - h) - 2 * φ x) := fun h ↦ by
    have hi : ∀ a : E, Integrable (fun x : E ↦ K (y - x) * φ (x + a)) volume := fun a ↦
      (hKy_int.norm.mul_const (SchwartzMap.seminorm ℝ 0 0 φ)).mono'
        ((K.continuous.comp (continuous_const.sub continuous_id)).mul
          (φ.continuous.comp (continuous_id.add continuous_const))).aestronglyMeasurable
        (.of_forall fun x ↦ by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (φ.norm_le_seminorm ℝ (x + a)) (norm_nonneg _))
    have hshift_plus : ∫ x : E, K (y + h - x) * φ x = ∫ x : E, K (y - x) * φ (x + h) := by
      rw [← integral_add_right_eq_self (μ := (volume : Measure E))
        (fun x : E ↦ K (y + h - x) * φ x) h]
      exact integral_congr_ae (.of_forall fun x ↦ by
        dsimp only; rw [show y + h - (x + h) = y - x by abel])
    have hshift_minus : ∫ x : E, K (y - h - x) * φ x = ∫ x : E, K (y - x) * φ (x - h) := by
      rw [← integral_sub_right_eq_self (μ := (volume : Measure E))
        (fun x : E ↦ K (y - h - x) * φ x) h]
      exact integral_congr_ae (.of_forall fun x ↦ by
        dsimp only; rw [show y - h - (x - h) = y - x by abel])
    have hi0 : Integrable (fun x : E ↦ K (y - x) * φ x) volume := by simpa using hi 0
    have him : Integrable (fun x : E ↦ K (y - x) * φ (x - h)) volume := by
      simpa [sub_eq_add_neg] using hi (-h)
    have hsum1 := integral_add (hi h) him
    have hsum2 := (integral_sub ((hi h).add him) (hi0.const_mul 2)).trans
      (by rw [integral_const_mul])
    simp only [Pi.add_apply] at hsum1 hsum2
    rw [hconv_val (y + h), hconv_val (y - h), hconv_val y, hshift_plus, hshift_minus,
      ← hsum1, ← hsum2]
    exact integral_congr_ae (.of_forall fun x ↦ by dsimp only; ring)
  have hprod := integrable_second_diff_schwartz_prod hs₀ hs₁ hKy_int φ
  rw [fracLaplacianPointwiseC_def]
  change c * ∫ h : E, (SchwartzMap.convolution (ContinuousLinearMap.lsmul ℂ ℂ) K φ (y + h) +
      SchwartzMap.convolution (ContinuousLinearMap.lsmul ℂ ℂ) K φ (y - h) -
      2 * SchwartzMap.convolution (ContinuousLinearMap.lsmul ℂ ℂ) K φ y) /
      ((‖h‖ ^ α : ℝ) : ℂ) = _
  have hlhs : ∫ h : E, (SchwartzMap.convolution (ContinuousLinearMap.lsmul ℂ ℂ) K φ (y + h) +
        SchwartzMap.convolution (ContinuousLinearMap.lsmul ℂ ℂ) K φ (y - h) -
        2 * SchwartzMap.convolution (ContinuousLinearMap.lsmul ℂ ℂ) K φ y) /
        ((‖h‖ ^ α : ℝ) : ℂ) =
      ∫ h : E, ∫ x : E,
        K (y - x) * ((φ (x + h) + φ (x - h) - 2 * φ x) / ((‖h‖ ^ α : ℝ) : ℂ)) :=
    integral_congr_ae (.of_forall fun h ↦ by
      dsimp only; rw [hdiff_conv h, div_eq_mul_inv, ← integral_mul_const]
      exact integral_congr_ae (.of_forall fun x ↦ by dsimp only [div_eq_mul_inv]; ring))
  rw [hlhs, (integral_integral_swap hprod).symm, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x ↦ ?_); dsimp only
  rw [integral_const_mul (K (y - x)), fracLaplacianPointwiseC_def,
    show K (y - x) = K (x - y) by rw [← hK_even (x - y), neg_sub]]
  dsimp only [c, α]; ring

private theorem integrable_kernel_toLp_fracLaplacianPointwiseC [Nontrivial E]
    {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) {p : ℝ≥0∞} [hp : Fact (1 ≤ p)]
    (K φ : 𝓢(E, ℂ)) (f : Lp ℂ p (volume : Measure E)) :
    Integrable (Function.uncurry fun x y : E ↦
        (K (x - y) * f y) * fracLaplacianPointwiseC s φ x)
      ((volume : Measure E).prod volume) := by
  set Fφ : E → ℂ := fracLaplacianPointwiseC s φ
  have hFφ_meas := aestronglyMeasurable_fracLaplacianPointwiseC' s φ.continuous
  have hmeas_swap : AEStronglyMeasurable (Function.uncurry fun y x : E ↦
      (K (x - y) * f y) * Fφ x) ((volume : Measure E).prod volume) :=
    (((K.continuous.comp (continuous_snd.sub continuous_fst)).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable f).comp_fst).mul hFφ_meas.comp_snd)
  set p' : ℝ≥0∞ := (1 - p⁻¹)⁻¹
  have hpp' : p.HolderConjugate p' := ENNReal.HolderConjugate.inv_one_sub_inv' hp.out
  have hp' : 1 ≤ p' := ENNReal.one_le_inv.2 tsub_le_self
  have hFφ_Lp := memLp_fracLaplacianPointwiseC_schwartz hs₀ hs₁ p' hp' φ
  set H : E → ℝ≥0∞ := (fun x ↦ ‖Fφ x‖ₑ) ⋆ₗ[volume] fun z ↦ ‖K (-z)‖ₑ
  have hKneg_meas : Continuous (fun z : E ↦ K (-z)) := K.continuous.comp continuous_neg
  have hKneg_eLp : eLpNorm (fun z : E ↦ K (-z)) 1 volume < ⊤ := by
    rw [show (fun z : E ↦ K (-z)) = ⇑K ∘ Neg.neg from rfl,
      eLpNorm_comp_measurePreserving K.continuous.aestronglyMeasurable
        (Measure.measurePreserving_neg volume)]
    exact K.eLpNorm_lt_top 1 volume
  have hinner : ∀ y : E, ∫⁻ x : E, ‖(K (x - y) * f y) * Fφ x‖ₑ = ‖f y‖ₑ * H y := fun y ↦ by
    simp only [H, lconvolution_def]; rw [← lintegral_const_mul' _ _ eNorm_ne_top]
    exact lintegral_congr fun x ↦ by
      rw [eNorm_mul, eNorm_mul, show -(-x + y) = x - y by abel]; ring
  refine Integrable.swap ⟨hmeas_swap, ?_⟩
  rw [HasFiniteIntegral, lintegral_prod _ hmeas_swap.eNorm]
  simp only [Function.uncurry_apply_pair, hinner]
  have hHm := aemeasurable_lconvolution hFφ_meas.eNorm hKneg_meas.eNorm.aemeasurable
  have hfH : AEStronglyMeasurable (fun y ↦ ‖f y‖ₑ * H y) volume :=
    ((Lp.aestronglyMeasurable f).eNorm.mul hHm).aestronglyMeasurable
  have hl1 : ∫⁻ y, ‖f y‖ₑ * H y = eLpNorm (fun y ↦ ‖f y‖ₑ * H y) 1 volume := by
    rw [eLpNorm_one_eq_lintegral_eNorm hfH]; simp
  have hl2 : eLpNorm (fun y ↦ ‖f y‖ₑ * H y) 1 volume ≤
      1 * eLpNorm f p volume * eLpNorm H p' volume :=
    eLpNorm_le_eLpNorm_mul_eLpNorm_of_eNorm (fun v h ↦ ‖v‖ₑ * h) 1
      (fun hf hH ↦ (hf.eNorm.mul hH.aemeasurable).aestronglyMeasurable)
      (Lp.aestronglyMeasurable f) hHm.aestronglyMeasurable (.of_forall fun _ ↦ by simp)
  have hl3 : eLpNorm H p' volume ≤
      eLpNorm (fun x ↦ ‖Fφ x‖ₑ) p' volume * eLpNorm (fun z ↦ ‖K (-z)‖ₑ) 1 volume :=
    MeasureTheory.eLpNorm_lconvolution_le hp' le_rfl (by rw [inv_one, add_comm])
      hFφ_meas.eNorm hKneg_meas.eNorm.aemeasurable
  refine (hl1.trans_le (hl2.trans (mul_le_mul_of_nonneg_left hl3 (by positivity)))).trans_lt ?_
  rw [eLpNorm_eNorm _ hFφ_meas, eLpNorm_eNorm _ hKneg_meas.aestronglyMeasurable, one_mul]
  exact ENNReal.mul_lt_top (Lp.eLpNorm_lt_top f)
    (ENNReal.mul_lt_top hFφ_Lp.eLpNorm_lt_top hKneg_eLp)

private theorem fourierMultiplier_fourier_eq_besselPotential_toLp
    {r : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (σ : 𝓢(E, ℂ)) (u : H^{r, p}(E, ℂ)) :
    TemperedDistribution.fourierMultiplierCLM ℂ σ u.toDistr =
      TemperedDistribution.fourierMultiplierCLM ℂ
        (SchwartzMap.smulLeftCLM ℂ (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (-r / 2) : ℝ) : ℂ)) σ)
        (u.toLp : 𝓢'(E, ℂ)) := by
  set w : E → ℂ := fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (-r / 2) : ℝ) : ℂ)
  have hw : w.HasTemperateGrowth := by fun_prop
  set τ : 𝓢(E, ℂ) := SchwartzMap.smulLeftCLM ℂ w σ
  have hτ_fn : (τ : E → ℂ) = w * σ := funext fun ξ ↦ by
    simp [τ, SchwartzMap.smulLeftCLM_apply_apply hw]
  rw [← BesselPotentialSpace.besselPotential_neg_toLp_eq (f := u),
    TemperedDistribution.besselPotential,
    show (fun x : E ↦ (((1 + ‖x‖ ^ 2) ^ (-r / 2) : ℝ) : ℂ)) = w from rfl,
    TemperedDistribution.fourierMultiplierCLM_fourierMultiplierCLM_apply hw σ.hasTemperateGrowth,
    ← hτ_fn]

private theorem tsupport_convolution_subset_closedBall {x₀ : E} {r₀ ε : ℝ} {ψ φ : E → ℂ}
    (hψ : tsupport ψ ⊆ closedBall (0 : E) ε) (hφ : tsupport φ ⊆ ball x₀ r₀) :
    tsupport (ψ ⋆[ContinuousLinearMap.lsmul ℂ ℂ, volume] φ) ⊆ closedBall x₀ (r₀ + ε) := by
  refine closure_minimal ((MeasureTheory.support_convolution_subset _).trans ?_) isClosed_closedBall
  rintro _ ⟨a, ha, b, hb, rfl⟩
  have ha' : ‖a‖ ≤ ε := by simpa [mem_closedBall, dist_zero_right] using hψ (subset_tsupport _ ha)
  have hb' : ‖b - x₀‖ < r₀ := by simpa [mem_ball, dist_eq_norm] using hφ (subset_tsupport _ hb)
  rw [mem_closedBall, dist_eq_norm]
  calc ‖a + b - x₀‖ = ‖a + (b - x₀)‖ := by abel_nf
    _ ≤ ‖a‖ + ‖b - x₀‖ := norm_add_le _ _
    _ ≤ r₀ + ε := by linarith

/-- **Unique Continuation Principle in Bessel potential spaces (`H^{r, p}(E, ℂ)`)**: for any
`0 < s < 1`, `r ∈ ℝ`, `1 ≤ p ≤ ∞`, and nonempty open `V ⊆ E`, if `u ∈ H^{r, p}(E, ℂ)`
satisfies `Distribution.IsVanishingOn u.toDistr V` and `IsBesselFracLaplacianZeroOn s u V`,
then `u = 0`. -/
theorem eq_zero_of_bessel_ucp [Nontrivial E]
    {s r : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) {p : ℝ≥0∞} [hp : Fact (1 ≤ p)]
    {V : Set E} (hV_open : IsOpen V) (hV_ne : V.Nonempty) {u : H^{r, p}(E, ℂ)}
    (hu_V : Distribution.IsVanishingOn u.toDistr V)
    (hΔu_V : IsBesselFracLaplacianZeroOn s u V) : u = 0 := by
  obtain ⟨x₀, hx₀⟩ := hV_ne
  obtain ⟨rad, hrad_pos, hrad_sub⟩ := Metric.isOpen_iff.mp hV_open x₀ hx₀
  set r₀ : ℝ := rad / 3
  have hr₀_pos : 0 < r₀ := by positivity
  have hcb_V : closedBall x₀ (2 * r₀) ⊆ V :=
    (closedBall_subset_ball (by dsimp [r₀]; linarith)).trans hrad_sub
  set V' : Set E := ball x₀ r₀
  have hV'_open : IsOpen V' := isOpen_ball
  have hV'_ne : V'.Nonempty := ⟨x₀, mem_ball_self hr₀_pos⟩
  let b₀ : ContDiffBump (0 : E) :=
    { rIn := 1 / 2, rOut := 1, rIn_pos := by norm_num, rIn_lt_rOut := by norm_num }
  set ψ₁_fn : E → ℂ := fun x ↦ (b₀ x : ℂ)
  have hψ₁_cd : ContDiff ℝ (⊤ : ℕ∞) ψ₁_fn := Complex.ofRealCLM.contDiff.comp b₀.contDiff
  have hψ₁_cs : HasCompactSupport ψ₁_fn := b₀.hasCompactSupport.comp_left Complex.ofReal_zero
  set ψ₁ : 𝓢(E, ℂ) := hψ₁_cs.toSchwartzMap hψ₁_cd
  set σ₁ : 𝓢(E, ℂ) := 𝓕 ψ₁
  have hσ₁_zero_ne : σ₁ 0 ≠ 0 := by
    intro h0
    have hre : (σ₁ 0).re = ∫ x : E, b₀ x := by
      rw [SchwartzMap.fourier_coe, Real.fourier_eq]
      simp only [inner_zero_right, neg_zero, AddChar.map_zero_eq_one, one_smul]
      rw [show (ψ₁ : E → ℂ) = fun x : E ↦ (b₀ x : ℂ) from rfl, integral_complex_ofReal,
        Complex.ofReal_re]
    have h0re : (σ₁ 0).re = 0 := by simpa using congrArg Complex.re h0
    linarith [b₀.integral_pos (μ := (volume : Measure E))]
  obtain ⟨δ₀, hδ₀_pos, hδ₀_ne⟩ :=
    Metric.isOpen_iff.mp (isOpen_compl_singleton.preimage σ₁.continuous) 0 hσ₁_zero_ne
  have hmoll_zero : ∀ {ε : ℝ} (hε_pos : 0 < ε) (hε_lt : ε < r₀),
      let hfn : E → ℂ := fun x ↦ (((ε ^ Module.finrank ℝ E)⁻¹ * b₀ (ε⁻¹ • x) : ℝ) : ℂ)
      ∀ (hh_cd : ContDiff ℝ (⊤ : ℕ∞) hfn) (hh_cs : HasCompactSupport hfn),
        TemperedDistribution.fourierMultiplierCLM ℂ
          ((𝓕 (hh_cs.toSchwartzMap hh_cd) : 𝓢(E, ℂ)) : E → ℂ) u.toDistr = 0 := by
    intro ε hε_pos hε_lt hfn hh_cd hh_cs
    set ψ_ε : 𝓢(E, ℂ) := hh_cs.toSchwartzMap hh_cd
    have hψ_even : ∀ x : E, ψ_ε (-x) = ψ_ε x := fun x ↦ by
      change hfn (-x) = hfn x; simp only [hfn, smul_neg, b₀.neg]
    have hψ_tsupp : tsupport (ψ_ε : E → ℂ) ⊆ closedBall (0 : E) ε := by
      refine closure_minimal (fun x hx ↦ ?_) isClosed_closedBall
      rw [Function.mem_support] at hx; change hfn x ≠ 0 at hx
      rw [mem_closedBall, dist_zero_right]; by_contra hgt; push Not at hgt
      have hdist : 1 ≤ dist (ε⁻¹ • x) 0 := by
        rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hε_pos]
        exact (one_le_inv_mul₀ hε_pos).mpr hgt.le
      exact hx (by simp [hfn, b₀.zero_of_le_dist hdist])
    set σ_ε : 𝓢(E, ℂ) := 𝓕 ψ_ε
    set w : E → ℂ := fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (-r / 2) : ℝ) : ℂ)
    set τ_ε : 𝓢(E, ℂ) := SchwartzMap.smulLeftCLM ℂ w σ_ε
    set K : 𝓢(E, ℂ) := SchwartzMap.besselPotentialCLM (-(r : ℂ)) ψ_ε
    have hK_even : ∀ x : E, K (-x) = K x := fun x ↦ by
      simpa only [K, ← Complex.ofReal_neg] using besselPotentialCLM_even_of_even (-r) hψ_even x
    set p' : ℝ≥0∞ := (1 - p⁻¹)⁻¹
    have hp' : 1 ≤ p' := ENNReal.one_le_inv.2 tsub_le_self
    have hpqr : p⁻¹ + p'⁻¹ = 1 + (⊤ : ℝ≥0∞)⁻¹ := by
      have hconj : p.HolderConjugate p' := ENNReal.HolderConjugate.inv_one_sub_inv' hp.out
      rw [ENNReal.inv_top, add_zero, hconj.inv_add_inv_eq_one]
    obtain ⟨g, hg_dist, hg_ae, -⟩ :=
      TemperedDistribution.exists_fourierMultiplierCLM_toTemperedDistribution_eq τ_ε u.toLp hp' hpqr
    set G : E → ℂ := (K : E → ℂ) ⋆[ContinuousLinearMap.lsmul ℂ ℂ, volume] (u.toLp : E → ℂ)
    have hg_G : (g : E → ℂ) =ᵐ[volume] G := by
      have hK_eq : K = 𝓕⁻ τ_ε := by
        rw [show K = SchwartzMap.besselPotentialCLM ((-r : ℝ) : ℂ) ψ_ε by
              simp only [K, Complex.ofReal_neg],
          SchwartzMap.besselPotentialCLM_ofReal, SchwartzMap.fourierMultiplierCLM_apply]
      have hcoe : 𝓕⁻ (τ_ε : E → ℂ) = (K : E → ℂ) := by
        rw [hK_eq, SchwartzMap.fourierInv_coe]
      simpa only [G, hcoe] using hg_ae
    have hg_mem : MemLp (g : E → ℂ) ⊤ volume := Lp.memLp g
    have hconv_supp : ∀ (Φ : 𝓢(E, ℂ)) {φ_S : 𝓢(E, ℂ)},
        HasCompactSupport (φ_S : E → ℂ) → tsupport (φ_S : E → ℂ) ⊆ V' →
        Φ = SchwartzMap.convolution (ContinuousLinearMap.lsmul ℂ ℂ) ψ_ε φ_S →
        ∃ hΦ_cs : HasCompactSupport (Φ : E → ℂ),
          tsupport (Φ : E → ℂ) ⊆ V ∧ hΦ_cs.toSchwartzMap (Φ.smooth ⊤) = Φ := by
      intro Φ φ_S hφ_cs hφ_tsupp hΦ_eq
      have hΦ_coe : (Φ : E → ℂ) = ψ_ε ⋆[ContinuousLinearMap.lsmul ℂ ℂ, volume] (φ_S : E → ℂ) := by
        rw [hΦ_eq]; exact funext (SchwartzMap.convolution_apply _ ψ_ε φ_S)
      have hΦ_cs : HasCompactSupport (Φ : E → ℂ) := by
        rw [hΦ_coe]
        exact hh_cs.convolution (L := ContinuousLinearMap.lsmul ℂ ℂ) (μ := volume) hφ_cs
      refine ⟨hΦ_cs, ?_, by ext x; rfl⟩
      rw [hΦ_coe]
      exact (tsupport_convolution_subset_closedBall hψ_tsupp hφ_tsupp).trans
        ((closedBall_subset_closedBall (by linarith)).trans hcb_V)
    have hg_V' : ∀ᵐ x ∂volume, x ∈ V' → g x = 0 := by
      refine hV'_open.ae_eq_zero_of_integral_contDiff_smul_eq_zero
        ((hg_mem.locallyIntegrable le_top).locallyIntegrableOn V') fun φ_r hφ_r hφc_r hsupp_r ↦ ?_
      have hφ_cs : HasCompactSupport (fun x ↦ (φ_r x : ℂ)) := hφc_r.comp_left Complex.ofReal_zero
      set φ_S : 𝓢(E, ℂ) := hφ_cs.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hφ_r)
      set Φ : 𝓢(E, ℂ) := SchwartzMap.convolution (ContinuousLinearMap.lsmul ℂ ℂ) ψ_ε φ_S
      obtain ⟨_, hΦ_tsupp, _⟩ := hconv_supp Φ hφ_cs
        ((tsupport_comp_subset Complex.ofReal_zero φ_r).trans hsupp_r) rfl
      have hpair0 : u.toDistr Φ = 0 := hu_V Φ hΦ_tsupp
      have hmult_eq : (g : 𝓢'(E, ℂ)) φ_S = u.toDistr Φ := by
        rw [← hg_dist, ← fourierMultiplier_fourier_eq_besselPotential_toLp σ_ε u,
          TemperedDistribution.fourierMultiplierCLM_apply_apply,
          SchwartzMap.fourier_smulLeftCLM_fourierInv_eq σ_ε.hasTemperateGrowth,
          show (fun ξ : E ↦ σ_ε (-ξ)) = ⇑σ_ε from funext (fourier_even_of_even hψ_even),
          SchwartzMap.fourierMultiplierCLM_eq_convolution, FourierTransform.fourierInv_fourier_eq]
      rw [Lp.toTemperedDistribution_apply] at hmult_eq
      have hint_eq : ∫ x : E, φ_r x • g x = ∫ x : E, φ_S x • g x :=
        integral_congr_ae (.of_forall fun x ↦ by dsimp only [φ_S]; rw [Complex.real_smul]; rfl)
      rw [hint_eq, hmult_eq, hpair0]
    have hΔG_V' : ∀ (φ_r : E → ℝ) (hφ_r : ContDiff ℝ (⊤ : ℕ∞) φ_r)
        (hφc_r : HasCompactSupport φ_r), tsupport φ_r ⊆ V' →
        ∫ x : E, g x * (fracLaplacianPointwise s φ_r x : ℂ) = 0 := by
      intro φ_r hφ_r hφc_r hsupp_r
      have hφ_cs : HasCompactSupport (fun x ↦ (φ_r x : ℂ)) := hφc_r.comp_left Complex.ofReal_zero
      set φ_S : 𝓢(E, ℂ) := hφ_cs.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hφ_r)
      set Φ : 𝓢(E, ℂ) := SchwartzMap.convolution (ContinuousLinearMap.lsmul ℂ ℂ) ψ_ε φ_S
      obtain ⟨hΦ_cs, hΦ_tsupp, hΦ_sch⟩ := hconv_supp Φ hφ_cs
        ((tsupport_comp_subset Complex.ofReal_zero φ_r).trans hsupp_r) rfl
      have hΔ0 : besselFracLaplacianPairing s u Φ = 0 := by
        rw [← hΦ_sch]; exact hΔu_V Φ (Φ.smooth ⊤) hΦ_cs hΦ_tsupp
      have hG_val : ∀ x : E, G x = ∫ y : E, K (x - y) * u.toLp y := fun x ↦ by
        simp only [G, MeasureTheory.convolution_eq_swap, ContinuousLinearMap.lsmul_apply,
          smul_eq_mul]
      have hcongr_g : ∫ x : E, g x * (fracLaplacianPointwise s φ_r x : ℂ) =
          ∫ x : E, G x * fracLaplacianPointwiseC s φ_S x :=
        integral_congr_ae (hg_G.mono fun x hx ↦ by
          dsimp only; rw [hx, show (φ_S : E → ℂ) = fun y ↦ (φ_r y : ℂ) from rfl,
            fracLaplacianPointwiseC_ofReal])
      have hprod := integrable_kernel_toLp_fracLaplacianPointwiseC hs₀ hs₁ K φ_S u.toLp
      have hfub : ∫ x : E, G x * fracLaplacianPointwiseC s φ_S x =
          besselFracLaplacianPairing s u Φ := by
        calc ∫ x : E, G x * fracLaplacianPointwiseC s φ_S x
            = ∫ x : E, ∫ y : E, (K (x - y) * u.toLp y) * fracLaplacianPointwiseC s φ_S x :=
                integral_congr_ae (.of_forall fun x ↦ by
                  dsimp only; rw [hG_val x, ← integral_mul_const])
          _ = ∫ y : E, ∫ x : E, (K (x - y) * u.toLp y) * fracLaplacianPointwiseC s φ_S x :=
                integral_integral_swap hprod
          _ = ∫ y : E, u.toLp y * ∫ x : E, K (x - y) * fracLaplacianPointwiseC s φ_S x :=
                integral_congr_ae (.of_forall fun y ↦ by
                  dsimp only; rw [← integral_const_mul]
                  exact integral_congr_ae (.of_forall fun x ↦ by dsimp only; ring))
          _ = ∫ y : E, u.toLp y * fracLaplacianPointwiseC s
                (SchwartzMap.convolution (ContinuousLinearMap.lsmul ℂ ℂ) K φ_S) y :=
                integral_congr_ae (.of_forall fun y ↦ by
                  dsimp only; rw [fracLaplacianPointwiseC_convolution_eq hs₀ hs₁ hK_even φ_S y])
          _ = besselFracLaplacianPairing s u Φ := by
                have hconv : SchwartzMap.convolution (ContinuousLinearMap.lsmul ℂ ℂ) K φ_S =
                    SchwartzMap.besselPotentialCLM (-(r : ℂ)) Φ := by
                  simpa only [K, Φ, ← Complex.ofReal_neg] using
                    besselPotentialCLM_convolution_comm (-r) ψ_ε φ_S
                rw [hconv, ← besselFracLaplacianPairing_def]
      rw [hcongr_g, hfub, hΔ0]
    have hg_proj : ∀ (L : ℂ →L[ℝ] ℝ), (∀ z : ℂ, ∀ c : ℝ, L (z * (c : ℂ)) = L z * c) →
        (fun x : E ↦ L (g x)) =ᵐ[volume] 0 := fun L hL_mul ↦ by
      have hLs := memWeightedLs_of_memLp hs₀ le_top (L.comp_memLp' hg_mem)
      have hV0 : ∀ᵐ x ∂volume, x ∈ V' → L (g x) = 0 :=
        hg_V'.mono fun x hx hxV ↦ by rw [hx hxV, map_zero]
      have hΔ0 : IsFracLaplacianZeroOn s (fun x : E ↦ L (g x)) V' :=
        (isFracLaplacianZeroOn_iff s _ V').mpr fun φ_r hφ_r hφc_r hsupp_r ↦ by
          rw [fracLaplacianPairing_def]
          have hg_Ls := memWeightedLs_of_memLp hs₀ le_top hg_mem.norm
          have hdom := (integrable_mul_fracLaplacianPointwise hs₀ hs₁ hg_Ls hφ_r hφc_r).norm
          have hint_c : Integrable (fun x : E ↦ g x * (fracLaplacianPointwise s φ_r x : ℂ))
              volume :=
            hdom.mono' (hg_mem.aestronglyMeasurable.mul
              (Complex.continuous_ofReal.comp_aestronglyMeasurable
                (aestronglyMeasurable_fracLaplacianPointwise_real s hφ_r.continuous)))
              (.of_forall fun x ↦ by simp [norm_mul])
          have h0 := congrArg L (hΔG_V' φ_r hφ_r hφc_r hsupp_r)
          rw [map_zero, ← L.integral_comp_comm hint_c] at h0
          exact (integral_congr_ae (.of_forall fun x ↦ (hL_mul _ _).symm)).trans h0
      exact ae_eq_zero_of_memWeightedLs_of_isFracLaplacianZeroOn hs₀ hs₁ hV'_open hV'_ne hLs hV0 hΔ0
    have hRe0 := hg_proj Complex.reCLM fun _ _ ↦ by simp [Complex.reCLM_apply]
    have hIm0 := hg_proj Complex.imCLM fun _ _ ↦ by simp [Complex.imCLM_apply]
    have hg_eq0 : g = 0 := by
      refine Lp.ext ?_
      filter_upwards [hRe0, hIm0, Lp.coeFn_zero ℂ ⊤ (volume : Measure E)] with x hre him hz
      rw [hz, Pi.zero_apply]; exact Complex.ext hre him
    change TemperedDistribution.fourierMultiplierCLM ℂ (σ_ε : E → ℂ) u.toDistr = 0
    rw [fourierMultiplier_fourier_eq_besselPotential_toLp σ_ε u, hg_dist, hg_eq0,
      Lp.toTemperedDistribution_zero]
  have hFu_zero : 𝓕 u.toDistr = 0 := by
    have hvan : ∀ θ : 𝓢(E, ℂ), (𝓕 u.toDistr) θ = 0 :=
      (SchwartzMap.dense_hasCompactSupport (E := E) (F := ℂ)).induction
        (fun θ hθ_cs ↦ by
          obtain ⟨R₀, hR₀_sub⟩ := hθ_cs.isCompact.isBounded.subset_ball (0 : E)
          set R : ℝ := max R₀ 1
          have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
          have hθ_ball : tsupport (θ : E → ℂ) ⊆ ball (0 : E) R :=
            hR₀_sub.trans (ball_subset_ball (le_max_left R₀ 1))
          set ε : ℝ := min (r₀ / 2) (δ₀ / (2 * (R + 2)))
          have hε_pos : 0 < ε := by positivity
          have hε_lt_r₀ : ε < r₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
          set hfn : E → ℂ := fun x ↦ (((ε ^ Module.finrank ℝ E)⁻¹ * b₀ (ε⁻¹ • x) : ℝ) : ℂ)
          have hh_cd : ContDiff ℝ (⊤ : ℕ∞) hfn := Complex.ofRealCLM.contDiff.comp
            (contDiff_const.mul (b₀.contDiff.comp (contDiff_id.const_smul ε⁻¹)))
          have hh_cs : HasCompactSupport hfn :=
            HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) ε)
              fun x hx ↦ by
                rw [Function.mem_support] at hx; rw [mem_closedBall, dist_zero_right]
                by_contra hgt; push Not at hgt
                have hdist : 1 ≤ dist (ε⁻¹ • x) 0 := by
                  rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hε_pos]
                  exact (one_le_inv_mul₀ hε_pos).mpr hgt.le
                exact hx (by simp [hfn, b₀.zero_of_le_dist hdist])
          set ψ_ε : 𝓢(E, ℂ) := hh_cs.toSchwartzMap hh_cd
          set σ_ε : 𝓢(E, ℂ) := 𝓕 ψ_ε
          have hσ_scale : ∀ ξ : E, σ_ε ξ = σ₁ (ε • ξ) := fun ξ ↦ by
            rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_eq, Real.fourier_eq]
            have hchg := Measure.integral_comp_smul (volume : Measure E)
              (fun x : E ↦ 𝐞 (-⟪x, ε • ξ⟫) • ψ₁ x) ε⁻¹
            simp only [inv_pow, abs_of_pos (pow_pos hε_pos _), inv_inv] at hchg
            have h1 : ∫ v : E, 𝐞 (-⟪v, ξ⟫) • ψ_ε v = (ε ^ Module.finrank ℝ E)⁻¹ •
                ∫ v : E, 𝐞 (-⟪ε⁻¹ • v, ε • ξ⟫) • ψ₁ (ε⁻¹ • v) := by
              rw [← integral_smul]; refine integral_congr_ae (.of_forall fun v ↦ ?_)
              dsimp only [ψ_ε, ψ₁, hfn, ψ₁_fn]
              have hinn : ⟪ε⁻¹ • v, ε • ξ⟫ = ⟪v, ξ⟫ := by
                rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc,
                  inv_mul_cancel₀ hε_pos.ne', one_mul]
              rw [hinn]; simp [Circle.smul_def, Complex.real_smul, mul_left_comm]
            rw [h1, hchg, smul_smul, inv_mul_cancel₀ (pow_pos hε_pos _).ne', one_smul]
          have hσ_nz : ∀ ξ ∈ ball (0 : E) (R + 2), σ_ε ξ ≠ 0 := fun ξ hξ ↦ by
            rw [hσ_scale ξ]; refine hδ₀_ne ?_
            rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hε_pos.le]
            have hξ_lt : ‖ξ‖ < R + 2 := mem_ball_zero_iff.mp hξ
            have hε_le : ε ≤ δ₀ / (2 * (R + 2)) := min_le_right _ _
            have hprod : ε * ‖ξ‖ < (δ₀ / (2 * (R + 2))) * (R + 2) :=
              lt_of_le_of_lt (mul_le_mul_of_nonneg_right hε_le (norm_nonneg ξ))
                (mul_lt_mul_of_pos_left hξ_lt (by positivity))
            have hsimp : (δ₀ / (2 * (R + 2))) * (R + 2) = δ₀ / 2 := by field_simp
            linarith
          let χ : ContDiffBump (0 : E) :=
            { rIn := R, rOut := R + 1, rIn_pos := hR_pos, rIn_lt_rOut := by linarith }
          set q_fn : E → ℂ := fun ξ ↦ (χ ξ : ℝ) • ((σ_ε ξ)⁻¹ • θ ξ)
          have hq_cd : ContDiff ℝ (⊤ : ℕ∞) q_fn := by
            rw [contDiff_iff_contDiffAt]; intro ξ
            by_cases hξ : ξ ∈ ball (0 : E) (R + 2)
            · have hinv_σ : ContDiffAt ℝ (⊤ : ℕ∞) (fun η ↦ (σ_ε η)⁻¹) ξ :=
                (contDiffAt_inv (𝕜 := ℝ) (𝕜' := ℂ) (hσ_nz ξ hξ)).comp ξ (σ_ε.smooth ⊤).contDiffAt
              exact χ.contDiff.contDiffAt.smul (hinv_σ.smul (θ.smooth ⊤).contDiffAt)
            · have hout : ξ ∈ (closedBall (0 : E) (R + 1))ᶜ := fun hm ↦
                hξ (closedBall_subset_ball (by linarith) hm)
              refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
              filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hout] with η hη
              have hdist : R + 1 ≤ dist η 0 := by
                rw [mem_compl_iff, mem_closedBall, not_le] at hη; exact hη.le
              simp [q_fn, χ.zero_of_le_dist hdist]
          have hq_cs : HasCompactSupport q_fn :=
            HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) (R + 1))
              fun ξ hξ ↦ by
                rw [Function.mem_support] at hξ; by_contra hout
                have hdist : R + 1 ≤ dist ξ 0 := by
                  rw [mem_closedBall, not_le] at hout; exact hout.le
                exact hξ (by simp [q_fn, χ.zero_of_le_dist hdist])
          set η : 𝓢(E, ℂ) := hq_cs.toSchwartzMap hq_cd
          have hsmul_eq : SchwartzMap.smulLeftCLM ℂ (σ_ε : E → ℂ) η = θ := by
            ext ξ; rw [SchwartzMap.smulLeftCLM_apply_apply σ_ε.hasTemperateGrowth]
            change σ_ε ξ • ((χ ξ : ℝ) • ((σ_ε ξ)⁻¹ • θ ξ)) = θ ξ
            by_cases hξ : ξ ∈ tsupport (θ : E → ℂ)
            · have hball : ξ ∈ ball (0 : E) R := hθ_ball hξ
              rw [χ.one_of_mem_closedBall (ball_subset_closedBall hball), one_smul, smul_smul,
                mul_inv_cancel₀ (hσ_nz ξ (ball_subset_ball (by linarith) hball)), one_smul]
            · simp [image_eq_zero_of_notMem_tsupport hξ]
          have hm0 := hmoll_zero hε_pos hε_lt_r₀ hh_cd hh_cs
          have hF0 :
              𝓕 (TemperedDistribution.fourierMultiplierCLM ℂ (σ_ε : E → ℂ) u.toDistr) = 0 := by
            rw [hm0, FourierTransform.fourier_zero]
          have heval := congrArg (fun T : 𝓢'(E, ℂ) ↦ T η) hF0
          rw [TemperedDistribution.fourierMultiplierCLM_apply,
            FourierTransform.fourier_fourierInv_eq, TemperedDistribution.smulLeftCLM_apply_apply,
            hsmul_eq] at heval
          simpa using heval)
        (isClosed_eq (𝓕 u.toDistr).continuous continuous_const)
    ext θ; exact hvan θ
  refine BesselPotentialSpace.ext ?_
  calc u.toDistr = 𝓕⁻ (𝓕 u.toDistr) := (FourierTransform.fourierInv_fourier_eq u.toDistr).symm
    _ = 0 := by rw [hFu_zero, FourierTransform.fourierInv_zero]

/-- **Unique Continuation Principle in fractional Sobolev energy spaces (`H^{r}(E)`)**: for any
`0 < s < 1`, `r ∈ ℝ`, and nonempty open set `V ⊆ E`, if `u ∈ H^{r}(E)` satisfies
`Distribution.IsVanishingOn u.toDistr V` and `IsBesselFracLaplacianZeroOn s u V`,
then `u = 0`. -/
theorem eq_zero_of_energy_ucp [Nontrivial E] {s r : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {V : Set E} (hV_open : IsOpen V) (hV_ne : V.Nonempty) {u : H^{r}(E)}
    (hu_V : Distribution.IsVanishingOn u.toDistr V)
    (hΔu_V : IsBesselFracLaplacianZeroOn s u V) : u = 0 :=
  eq_zero_of_bessel_ucp hs₀ hs₁ hV_open hV_ne hu_V hΔu_V

end BesselUCP

end TauCeti.RealFracSobolev
