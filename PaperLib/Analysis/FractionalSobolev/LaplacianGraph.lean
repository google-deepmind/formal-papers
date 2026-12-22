module

public import PaperLib.Analysis.FractionalSobolev.SpectralLaplacian

import TauCeti.Analysis.Distribution.SchwartzSpace.Deriv
import TauCeti.Analysis.Distribution.TemperedDistribution.LaplacianResolvent
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Distribution.TemperedDistribution.TestFunction
import TauCeti.Analysis.Fourier.L2Multiplier.Basic
import TauCeti.Analysis.Fourier.L2Multiplier.DilationLimit
import TauCeti.Analysis.Fourier.L2Multiplier.L1
import TauCeti.Analysis.Fourier.L2Multiplier.Operator
import TauCeti.Analysis.Fourier.L2Multiplier.SquareIntegrableSymbol
import TauCeti.Analysis.Sobolev.BesselPotential.Laplacian.Power
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian

/-!
# Order-Two Laplacian Graph Norm, Shifted Resolvent, and Kernel Convolution

For a finite-dimensional real inner product space `E` equipped with Lebesgue measure, this module
develops the whole-space distributional Laplacian `TauCeti.HasWeakLaplacianWhole`, the exact
Laplacian graph norm and membership characterization of `PaperLib.RealFracSobolev E 2`, the shifted
Laplacian resolvent `(-Δ + c)⁻¹` (`c > 0`), and convolution smoothing from `L²(E)` into
`PaperLib.RealFracSobolev E 2` by integrable kernels with integrable weak Laplacian (`W̃^{2,1}(E)`):

1. **Whole-space distributional Laplacian**: `TauCeti.HasWeakLaplacianWhole` pairs locally
   integrable functions `f, g : E → ℝ` against compactly supported smooth test functions
   `φ : 𝓓((⊤ : Opens E), ℝ)` via `∫ Δφ · f = ∫ φ · g`, agrees with classical `Δ f` on `C²`
   functions, determines `g` uniquely almost everywhere, and bridges `Lᵖ`--`L^q` weak Laplacians
   to `TemperedDistribution` Laplacians.
2. **Order-two Laplacian graph norm and characterization**: `laplacianCLM` sends each
   `u : RealFracSobolev E 2` to its `L²` weak Laplacian with Fourier transform
   `-((2π‖ξ‖)²) 𝓕 u(ξ)` and exact Plancherel identity `‖laplacianCLM u‖² = u.fracSeminormSq`,
   yielding `‖u‖² = ‖u.toLp‖² + ‖laplacianCLM u‖²` and the exact characterization
   `u ∈ realSobolevSubmodule E 2 2 ↔ ∃ w : Lp ℝ 2 volume, HasWeakLaplacianWhole u w`
   (`ofWeakLaplacian`).
3. **Shifted Laplacian resolvent `(-Δ + c)⁻¹`**: for `0 < c`, `shiftedLaplacianResolventCLM hc`
   inverts `-Δ + c` on `RealFracSobolev E 2`, is injective, and satisfies
   `0 < ‖shiftedLaplacianResolventCLM hc‖ ≤ c⁻¹`.
4. **Integrable-Laplacian kernels and `L² → H²` convolution**: `TauCeti.MemLaplacianL1`,
   `TauCeti.weakLaplacianL1`, and `TauCeti.laplacianL1Norm` model kernels `K ∈ L¹(E)` whose
   distributional Laplacian belongs to `L¹(E)`. Convolution `kernelConvCLM` maps `L²(E)` boundedly
   into `RealFracSobolev E 2` with operator norm at most `laplacianL1Norm K`, differentiates under
   convolution via `laplacianCLM (kernelConvCLM hK f) = weakLaplacianL1 K ⋆ f`, and evaluates
   pointwise in `C₀(E, ℝ)` as `∫ y, K (x - y) * ψ y` when `dim E < 2 * 2` and `f =ᵐ ψ`.

## Main declarations

* Whole-space distributional Laplacian: `TauCeti.HasWeakLaplacianWhole`,
  `TauCeti.HasWeakLaplacianWhole.ae_eq`, `TauCeti.HasWeakLaplacianWhole.congr_ae`,
  `TauCeti.hasWeakLaplacianWhole_of_contDiff_two`,
  `TauCeti.hasWeakLaplacianWhole_iff_laplacian_toTemperedDistribution_ofReal_eq`.
* Order-two Laplacian graph characterization: `TauCeti.RealFracSobolev.laplacianCLM`,
  `TauCeti.RealFracSobolev.hasWeakLaplacianWhole_toLp_laplacianCLM`,
  `TauCeti.RealFracSobolev.laplacian_toTemperedDistribution_toLp`,
  `TauCeti.RealFracSobolev.norm_laplacianCLM_sq`,
  `TauCeti.RealFracSobolev.norm_two_sq_eq_toLp_sq_add_laplacianCLM_sq`,
  `TauCeti.RealFracSobolev.mem_realSobolevSubmodule_two_iff_exists_hasWeakLaplacianWhole`,
  `TauCeti.RealFracSobolev.ofWeakLaplacian`,
  `TauCeti.RealFracSobolev.laplacianCLM_ofCompactSupport_ae`.
* Shifted Laplacian resolvent: `TauCeti.RealFracSobolev.shiftedLaplacianResolventCLM`,
  `TauCeti.RealFracSobolev.neg_laplacianCLM_shiftedLaplacianResolventCLM_add_smul`,
  `TauCeti.RealFracSobolev.shiftedLaplacianResolventCLM_injective`,
  `TauCeti.RealFracSobolev.norm_shiftedLaplacianResolventCLM_le`,
  `TauCeti.RealFracSobolev.norm_shiftedLaplacianResolventCLM_pos`.
* Integrable-Laplacian kernels and convolution into `H²(E)`: `TauCeti.MemLaplacianL1`,
  `TauCeti.weakLaplacianL1`, `TauCeti.weakLaplacianL1_eq_toL1`, `TauCeti.laplacianL1Norm`,
  `TauCeti.laplacianL1Norm_pos_of_not_ae_eq_zero`, `TauCeti.memLaplacianL1_of_contDiff_two`,
  `TauCeti.laplacianL1Norm_of_contDiff_two`, `TauCeti.memLaplacianL1_of_hasCompactSupport`,
  `TauCeti.RealFracSobolev.kernelConvCLM`,
  `TauCeti.RealFracSobolev.toLp_kernelConvCLM_ae_eq_integral`,
  `TauCeti.RealFracSobolev.laplacianCLM_kernelConvCLM_eq`,
  `TauCeti.RealFracSobolev.norm_kernelConvCLM_le`,
  `TauCeti.RealFracSobolev.toZeroAtInftyCLM_kernelConvCLM_apply`.

## References

* Vitali Vougalter, *On the solvability of some systems of quadratic integral equations in
  dimensions two and three*, arXiv:2506.15069 (2025) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set TemperedDistribution
  TopologicalSpace
open scoped BesselPotentialSpace ContDiff Convolution Distributions ENNReal FourierTransform
  InnerProductSpace NNReal Real SchwartzMap Topology ZeroAtInfty

open PaperLib (RealFracSobolev)
open PaperLib.RealFracSobolev

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ### 1. Whole-Space Distributional Laplacian -/

section WeakLaplacianWhole

/-- Whole-space distributional Laplacian predicate: locally integrable functions `f, g : E → ℝ`
satisfy `Δ f = g` in the sense of distributions on `E` when `∫ Δφ · f = ∫ φ · g` for every
smooth compactly supported test function `φ : 𝓓((⊤ : Opens E), ℝ)`. -/
def HasWeakLaplacianWhole (f g : E → ℝ) : Prop :=
  LocallyIntegrable f volume ∧ LocallyIntegrable g volume ∧
    ∀ φ : 𝓓((⊤ : Opens E), ℝ),
      ∫ x, Δ (φ : E → ℝ) x * f x = ∫ x, (φ : E → ℝ) x * g x

/-- Definitional formula for `TauCeti.HasWeakLaplacianWhole`. -/
theorem hasWeakLaplacianWhole_def (f g : E → ℝ) :
    HasWeakLaplacianWhole f g =
      (LocallyIntegrable f volume ∧ LocallyIntegrable g volume ∧
        ∀ φ : 𝓓((⊤ : Opens E), ℝ),
          ∫ x, Δ (φ : E → ℝ) x * f x = ∫ x, (φ : E → ℝ) x * g x) := by rfl

@[simp, grind =]
theorem hasWeakLaplacianWhole_iff {f g : E → ℝ} :
    HasWeakLaplacianWhole f g ↔
      LocallyIntegrable f volume ∧ LocallyIntegrable g volume ∧
        ∀ φ : 𝓓((⊤ : Opens E), ℝ),
          ∫ x, Δ (φ : E → ℝ) x * f x = ∫ x, (φ : E → ℝ) x * g x := by rfl

/-- Local integrability of the base function in `HasWeakLaplacianWhole`. -/
theorem HasWeakLaplacianWhole.locallyIntegrable_left {f g : E → ℝ}
    (h : HasWeakLaplacianWhole f g) : LocallyIntegrable f volume := h.1

/-- Local integrability of the weak Laplacian in `HasWeakLaplacianWhole`. -/
theorem HasWeakLaplacianWhole.locallyIntegrable_right {f g : E → ℝ}
    (h : HasWeakLaplacianWhole f g) : LocallyIntegrable g volume := h.2.1

/-- Distributional pairing identity for `HasWeakLaplacianWhole`. -/
theorem HasWeakLaplacianWhole.integral_laplacian_testFunction_mul {f g : E → ℝ}
    (h : HasWeakLaplacianWhole f g) (φ : 𝓓((⊤ : Opens E), ℝ)) :
    ∫ x, Δ (φ : E → ℝ) x * f x = ∫ x, (φ : E → ℝ) x * g x := h.2.2 φ

private lemma integrable_testFunction_mul_of_locallyIntegrable {f : E → ℝ}
    (hf : LocallyIntegrable f volume) (φ : 𝓓((⊤ : Opens E), ℝ)) :
    Integrable (fun x ↦ (φ : E → ℝ) x * f x) volume :=
  hf.integrable_smul_left_of_hasCompactSupport φ.contDiff.continuous φ.hasCompactSupport

private lemma integrable_laplacian_testFunction_mul_of_locallyIntegrable {f : E → ℝ}
    (hf : LocallyIntegrable f volume) (φ : 𝓓((⊤ : Opens E), ℝ)) :
    Integrable (fun x ↦ Δ (φ : E → ℝ) x * f x) volume :=
  hf.integrable_smul_left_of_hasCompactSupport
    ((φ.contDiff.of_le (by simp)).continuous_laplacian) φ.hasCompactSupport.laplacian

/-- Almost-everywhere uniqueness of the whole-space weak Laplacian. -/
theorem HasWeakLaplacianWhole.ae_eq {f g₁ g₂ : E → ℝ}
    (h₁ : HasWeakLaplacianWhole f g₁) (h₂ : HasWeakLaplacianWhole f g₂) :
    g₁ =ᵐ[volume] g₂ := by
  have hzero := isOpen_univ.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    ((h₁.2.1.sub h₂.2.1).locallyIntegrableOn univ) fun ψ hψ hψc _ ↦ by
      let φ : 𝓓((⊤ : Opens E), ℝ) := ⟨ψ, hψ, hψc, fun _ _ ↦ trivial⟩
      have hi₁ := integrable_testFunction_mul_of_locallyIntegrable h₁.2.1 φ
      have hi₂ := integrable_testFunction_mul_of_locallyIntegrable h₂.2.1 φ
      have hsub : (fun x ↦ ψ x • (g₁ - g₂) x) =
          fun x ↦ (φ : E → ℝ) x * g₁ x - (φ : E → ℝ) x * g₂ x :=
        funext fun x ↦ mul_sub (ψ x) (g₁ x) (g₂ x)
      rw [hsub, integral_sub hi₁ hi₂, sub_eq_zero]
      exact (h₁.2.2 φ).symm.trans (h₂.2.2 φ)
  filter_upwards [hzero] with x hx
  exact sub_eq_zero.mp (hx trivial)

/-- Almost-everywhere congruence for `HasWeakLaplacianWhole` in both arguments. -/
theorem HasWeakLaplacianWhole.congr_ae {f f' g g' : E → ℝ}
    (h : HasWeakLaplacianWhole f g) (hf : f =ᵐ[volume] f') (hg : g =ᵐ[volume] g') :
    HasWeakLaplacianWhole f' g' := by
  refine ⟨h.1.congr hf, h.2.1.congr hg, fun φ ↦ ?_⟩
  calc ∫ x, Δ (φ : E → ℝ) x * f' x
      = ∫ x, Δ (φ : E → ℝ) x * f x :=
        integral_congr_ae (hf.symm.mono fun x hx ↦ congrArg (Δ (φ : E → ℝ) x * ·) hx)
    _ = ∫ x, (φ : E → ℝ) x * g x := h.2.2 φ
    _ = ∫ x, (φ : E → ℝ) x * g' x :=
        integral_congr_ae (hg.mono fun x hx ↦ congrArg ((φ : E → ℝ) x * ·) hx)

/-- The zero function has weak Laplacian zero on `E`. -/
theorem HasWeakLaplacianWhole.zero : HasWeakLaplacianWhole (0 : E → ℝ) 0 :=
  ⟨locallyIntegrable_const 0, locallyIntegrable_const 0, fun _ ↦ by simp⟩

/-- Addition of functions with whole-space weak Laplacians. -/
theorem HasWeakLaplacianWhole.add {f₁ f₂ g₁ g₂ : E → ℝ}
    (h₁ : HasWeakLaplacianWhole f₁ g₁) (h₂ : HasWeakLaplacianWhole f₂ g₂) :
    HasWeakLaplacianWhole (f₁ + f₂) (g₁ + g₂) := by
  refine ⟨h₁.1.add h₂.1, h₁.2.1.add h₂.2.1, fun φ ↦ ?_⟩
  simp only [Pi.add_apply, mul_add]
  rw [integral_add (integrable_laplacian_testFunction_mul_of_locallyIntegrable h₁.1 φ)
      (integrable_laplacian_testFunction_mul_of_locallyIntegrable h₂.1 φ),
    integral_add (integrable_testFunction_mul_of_locallyIntegrable h₁.2.1 φ)
      (integrable_testFunction_mul_of_locallyIntegrable h₂.2.1 φ),
    h₁.2.2 φ, h₂.2.2 φ]

/-- Negation of a function with a whole-space weak Laplacian. -/
theorem HasWeakLaplacianWhole.neg {f g : E → ℝ} (h : HasWeakLaplacianWhole f g) :
    HasWeakLaplacianWhole (-f) (-g) :=
  ⟨h.1.neg, h.2.1.neg, fun φ ↦ by simp only [Pi.neg_apply, mul_neg, integral_neg, h.2.2 φ]⟩

/-- Subtraction of functions with whole-space weak Laplacians. -/
theorem HasWeakLaplacianWhole.sub {f₁ f₂ g₁ g₂ : E → ℝ}
    (h₁ : HasWeakLaplacianWhole f₁ g₁) (h₂ : HasWeakLaplacianWhole f₂ g₂) :
    HasWeakLaplacianWhole (f₁ - f₂) (g₁ - g₂) := by
  simpa only [sub_eq_add_neg] using h₁.add h₂.neg

/-- Real scalar multiplication on `HasWeakLaplacianWhole`. -/
theorem HasWeakLaplacianWhole.smul (c : ℝ) {f g : E → ℝ} (h : HasWeakLaplacianWhole f g) :
    HasWeakLaplacianWhole (c • f) (c • g) := by
  refine ⟨h.1.smul c, h.2.1.smul c, fun φ ↦ ?_⟩
  have hl : (fun x ↦ Δ (φ : E → ℝ) x * (c • f) x) = fun x ↦ c * (Δ (φ : E → ℝ) x * f x) := by
    ext x; simp [Pi.smul_apply, mul_left_comm]
  have hr : (fun x ↦ (φ : E → ℝ) x * (c • g) x) = fun x ↦ c * ((φ : E → ℝ) x * g x) := by
    ext x; simp [Pi.smul_apply, mul_left_comm]
  rw [hl, hr, integral_const_mul, integral_const_mul, h.2.2 φ]

/-- Every classical `C²` function `f : E → ℝ` has whole-space weak Laplacian equal to `Δ f`. -/
theorem hasWeakLaplacianWhole_of_contDiff_two {f : E → ℝ} (hf : ContDiff ℝ 2 f) :
    HasWeakLaplacianWhole f (Δ f) :=
  ⟨hf.continuous.locallyIntegrable, hf.continuous_laplacian.locallyIntegrable, fun φ ↦ by
    simpa only [smul_eq_mul] using
      hf.contDiffOn.integral_laplacian_smul_eq_integral_smul_laplacian
        (Ω := (⊤ : Opens E)) (μ := volume) φ⟩

/-- Equivalence between `HasWeakLaplacianWhole` on real `Lᵖ`--`L^q` functions (`1 ≤ p, q ≤ ∞`)
and equality of the complexified tempered-distribution Laplacian. -/
theorem hasWeakLaplacianWhole_iff_laplacian_toTemperedDistribution_ofReal_eq
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (u : Lp ℝ p (volume : Measure E)) (w : Lp ℝ q (volume : Measure E)) :
    HasWeakLaplacianWhole u w ↔
      Δ (Lp.toTemperedDistribution (Complex.ofRealCLM.compLp u)) =
        Lp.toTemperedDistribution (Complex.ofRealCLM.compLp w) := by
  constructor
  · intro h
    apply TemperedDistribution.ext_real
    intro φ hφ
    let ψ : 𝓓((⊤ : Opens E), ℝ) := ⟨φ, φ.smooth ⊤, hφ, fun _ _ ↦ trivial⟩
    rw [TemperedDistribution.laplacian_apply_apply, SchwartzMap.laplacian_postcompCLM,
      Lp.toTemperedDistribution_ofRealCLM_compLp_apply_postcompCLM,
      Lp.toTemperedDistribution_ofRealCLM_compLp_apply_postcompCLM]
    congr 1
    have hlap : (fun x ↦ (Δ φ) x * u x) = fun x ↦ Δ (ψ : E → ℝ) x * u x := by
      ext x; rw [SchwartzMap.laplacian_apply]; rfl
    rw [hlap, h.2.2 ψ]; rfl
  · intro h
    refine ⟨(Lp.memLp u).locallyIntegrable Fact.out,
      (Lp.memLp w).locallyIntegrable Fact.out, fun φ ↦ ?_⟩
    let ψ : 𝓢(E, ℝ) := φ.hasCompactSupport.toSchwartzMap φ.contDiff
    have heq := congrArg (fun T : 𝓢'(E, ℂ) ↦ T (ψ.postcompCLM Complex.ofRealCLM)) h
    rw [TemperedDistribution.laplacian_apply_apply, SchwartzMap.laplacian_postcompCLM,
      Lp.toTemperedDistribution_ofRealCLM_compLp_apply_postcompCLM,
      Lp.toTemperedDistribution_ofRealCLM_compLp_apply_postcompCLM] at heq
    have hinj := Complex.ofReal_injective heq
    have hlap : (fun x ↦ (Δ ψ) x * u x) = fun x ↦ Δ (φ : E → ℝ) x * u x := by
      ext x; rw [SchwartzMap.laplacian_apply]; rfl
    have hrhs : (fun x ↦ ψ x * w x) = fun x ↦ (φ : E → ℝ) x * w x := rfl
    rwa [hlap, hrhs] at hinj

end WeakLaplacianWhole

/-! ### 2. Order-Two Laplacian Graph Characterization and Norm Identity on `RealFracSobolev E 2` -/

namespace RealFracSobolev

section OrderTwoGraph

private lemma norm_ofRealLp' (f : Lp ℝ 2 (volume : Measure E)) :
    ‖Complex.ofRealCLM.compLp f‖ = ‖f‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  congr 1
  refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
  filter_upwards [Complex.ofRealCLM.coeFn_compLp f] with x hx
  simp [hx]

private lemma exists_hasWeakLaplacianWhole_of_realFracSobolev_two (u : RealFracSobolev E 2) :
    ∃ w : Lp ℝ 2 (volume : Measure E), HasWeakLaplacianWhole u.toLp w := by
  have hmem : MemSobolev 0 2
      (Δ (Lp.toTemperedDistribution (Complex.ofRealCLM.compLp u.toLp))) := by
    simpa using u.mem_sobolev.laplacian
  obtain ⟨W, hW⟩ := memSobolev_zero_iff.mp hmem
  let w : Lp ℝ 2 (volume : Measure E) := Complex.reCLM.compLp W
  refine ⟨w, (Lp.memLp u.toLp).locallyIntegrable one_le_two,
    (Lp.memLp w).locallyIntegrable one_le_two, fun φ ↦ ?_⟩
  let ψ : 𝓢(E, ℝ) := φ.hasCompactSupport.toSchwartzMap φ.contDiff
  have heq := congrArg (fun T : 𝓢'(E, ℂ) ↦ T (ψ.postcompCLM Complex.ofRealCLM)) hW
  rw [TemperedDistribution.laplacian_apply_apply, SchwartzMap.laplacian_postcompCLM,
    Lp.toTemperedDistribution_ofRealCLM_compLp_apply_postcompCLM,
    Lp.toTemperedDistribution_apply] at heq
  have hre := congrArg Complex.re heq
  simp only [Complex.ofReal_re] at hre
  have hlap : (fun x ↦ (Δ ψ) x * u.toLp x) = fun x ↦ Δ (φ : E → ℝ) x * u.toLp x := by
    ext x; rw [SchwartzMap.laplacian_apply]; rfl
  rw [hlap] at hre
  rw [hre]
  have hint : Integrable (fun x : E ↦ (ψ.postcompCLM Complex.ofRealCLM) x • W x) volume :=
    memLp_one_iff_integrable.mp
      (((ψ.postcompCLM Complex.ofRealCLM).memLp 2 two_ne_zero volume).smul (Lp.memLp W))
  change Complex.reCLM (∫ x : E, (ψ.postcompCLM Complex.ofRealCLM) x • W x) = _
  rw [← Complex.reCLM.integral_comp_comm hint]
  refine integral_congr_ae ?_
  filter_upwards [Complex.reCLM.coeFn_compLp W] with x hx
  simp only [w, hx, Complex.reCLM_apply, SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply,
    smul_eq_mul, Complex.re_ofReal_mul]
  rfl

private def laplacianAux (u : RealFracSobolev E 2) : Lp ℝ 2 (volume : Measure E) :=
  (exists_hasWeakLaplacianWhole_of_realFracSobolev_two u).choose

private lemma hasWeakLaplacianWhole_laplacianAux (u : RealFracSobolev E 2) :
    HasWeakLaplacianWhole u.toLp (laplacianAux u) :=
  (exists_hasWeakLaplacianWhole_of_realFracSobolev_two u).choose_spec

private lemma laplacian_toTemperedDistribution_laplacianAux (u : RealFracSobolev E 2) :
    Δ (Lp.toTemperedDistribution (Complex.ofRealCLM.compLp u.toLp)) =
      Lp.toTemperedDistribution (Complex.ofRealCLM.compLp (laplacianAux u)) :=
  (hasWeakLaplacianWhole_iff_laplacian_toTemperedDistribution_ofReal_eq u.toLp
    (laplacianAux u)).mp (hasWeakLaplacianWhole_laplacianAux u)

private lemma fourier_ofReal_laplacianAux_ae (u : RealFracSobolev E 2) :
    (𝓕 (Complex.ofRealCLM.compLp (laplacianAux u)) : Lp ℂ 2 (volume : Measure E)) =ᵐ[volume]
      fun ξ : E ↦ -(((2 * π * ‖ξ‖) ^ 2 : ℝ) : ℂ) * u.fourierLp ξ := by
  set sym : E → ℂ := fun ξ ↦ ((‖ξ‖ ^ 2 : ℝ) : ℂ)
  have hsym : sym.HasTemperateGrowth := by fun_prop
  have hloc : LocallyIntegrable
      (fun ξ : E ↦ -(((2 * π * ‖ξ‖) ^ 2 : ℝ) : ℂ) * u.fourierLp ξ) volume := by
    have hc : Continuous (fun ξ : E ↦ -(((2 * π * ‖ξ‖) ^ 2 : ℝ) : ℂ)) := by fun_prop
    exact ((Lp.memLp u.fourierLp).locallyIntegrable one_le_two).continuous_mul hc
  refine Lp.ae_eq_of_toTemperedDistribution_apply_eq
    (𝓕 (Complex.ofRealCLM.compLp (laplacianAux u))) hloc fun φ ↦ ?_
  have hdist : ((𝓕 (Complex.ofRealCLM.compLp (laplacianAux u)) :
        Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ)) =
      ((-(2 * π) ^ 2 : ℝ) : ℂ) •
        TemperedDistribution.smulLeftCLM ℂ sym (u.fourierLp : 𝓢'(E, ℂ)) := by
    rw [← Lp.fourier_toTemperedDistribution_eq, ← laplacian_toTemperedDistribution_laplacianAux,
      TemperedDistribution.laplacian_eq_fourierMultiplierCLM, ← Complex.coe_smul,
      FourierTransform.fourier_smul, TemperedDistribution.fourierMultiplierCLM_apply,
      FourierTransform.fourier_fourierInv_eq, Lp.fourier_toTemperedDistribution_eq,
      u.fourierLp_def]
  rw [hdist, smul_apply,
    Lp.smulLeftCLM_toTemperedDistribution_apply hsym u.fourierLp φ, ← integral_smul]
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  simp only [sym, smul_eq_mul]
  push_cast
  ring

private lemma fourier_ofReal_laplacianAux_eq (u : RealFracSobolev E 2) :
    𝓕 (Complex.ofRealCLM.compLp (laplacianAux u)) = -u.weightedFourier := by
  refine Lp.ext ?_
  filter_upwards [fourier_ofReal_laplacianAux_ae u,
    u.weightedFourier_ae (by norm_num : (0 : ℝ) ≤ 2),
    Lp.coeFn_neg u.weightedFourier] with ξ h1 h2 hneg
  rw [h1, hneg, Pi.neg_apply, h2, Real.rpow_two, Complex.real_smul, neg_mul]

private lemma norm_laplacianAux_eq (u : RealFracSobolev E 2) :
    ‖laplacianAux u‖ = ‖u.weightedFourier‖ := by
  rw [← norm_ofRealLp' (laplacianAux u), ← Lp.norm_fourier_eq,
    fourier_ofReal_laplacianAux_eq, norm_neg]

/-- Continuous real-linear Laplacian operator `Δ : RealFracSobolev E 2 →L[ℝ] Lp ℝ 2 volume`. -/
def laplacianCLM : RealFracSobolev E 2 →L[ℝ] Lp ℝ 2 (volume : Measure E) :=
  LinearMap.mkContinuous
    { toFun := laplacianAux (E := E)
      map_add' := fun u v ↦ Lp.ext <| by
        have hsum : HasWeakLaplacianWhole (u + v).toLp
            ((laplacianAux u + laplacianAux v : Lp ℝ 2 (volume : Measure E)) : E → ℝ) :=
          ((hasWeakLaplacianWhole_laplacianAux u).add
            (hasWeakLaplacianWhole_laplacianAux v)).congr_ae
            (Lp.coeFn_add u.toLp v.toLp).symm
            (Lp.coeFn_add (laplacianAux u) (laplacianAux v)).symm
        exact (hasWeakLaplacianWhole_laplacianAux (u + v)).ae_eq hsum
      map_smul' := fun c u ↦ Lp.ext <| by
        have hsmul : HasWeakLaplacianWhole (c • u).toLp
            ((c • laplacianAux u : Lp ℝ 2 (volume : Measure E)) : E → ℝ) :=
          ((hasWeakLaplacianWhole_laplacianAux u).smul c).congr_ae
            (Lp.coeFn_smul c u.toLp).symm
            (Lp.coeFn_smul c (laplacianAux u)).symm
        exact (hasWeakLaplacianWhole_laplacianAux (c • u)).ae_eq hsmul }
    1 (fun u ↦ by simpa [norm_laplacianAux_eq u] using u.norm_weightedFourier_le)

/-- For every `u : RealFracSobolev E 2`, `laplacianCLM u` is the whole-space weak Laplacian of
`u.toLp`. -/
theorem hasWeakLaplacianWhole_toLp_laplacianCLM (u : RealFracSobolev E 2) :
    HasWeakLaplacianWhole u.toLp (laplacianCLM u) :=
  hasWeakLaplacianWhole_laplacianAux u

/-- Distributional integration-by-parts identity `∫ Δφ · u = ∫ φ · laplacianCLM u` against every
test function `φ : 𝓓((⊤ : Opens E), ℝ)`. -/
theorem integral_laplacian_testFunction_mul_toLp (u : RealFracSobolev E 2)
    (φ : 𝓓((⊤ : Opens E), ℝ)) :
    ∫ x, Δ (φ : E → ℝ) x * u.toLp x = ∫ x, (φ : E → ℝ) x * laplacianCLM u x :=
  (hasWeakLaplacianWhole_toLp_laplacianCLM u).integral_laplacian_testFunction_mul φ

/-- On tempered distributions, the Laplacian of `u.toLp` equals `laplacianCLM u`. -/
theorem laplacian_toTemperedDistribution_toLp (u : RealFracSobolev E 2) :
    Δ (Lp.toTemperedDistribution (Complex.ofRealCLM.compLp u.toLp)) =
      Lp.toTemperedDistribution (Complex.ofRealCLM.compLp (laplacianCLM u)) :=
  laplacian_toTemperedDistribution_laplacianAux u

/-- In `L²(E; ℂ)`, the Fourier transform of `laplacianCLM u` equals `-u.weightedFourier`. -/
theorem fourier_ofReal_laplacianCLM_eq (u : RealFracSobolev E 2) :
    𝓕 (Complex.ofRealCLM.compLp (laplacianCLM u)) = -u.weightedFourier :=
  fourier_ofReal_laplacianAux_eq u

/-- Almost-everywhere Fourier formula `𝓕 (laplacianCLM u) ξ = -(2π‖ξ‖)² 𝓕 u(ξ)`. -/
theorem fourier_ofReal_laplacianCLM_ae (u : RealFracSobolev E 2) :
    (𝓕 (Complex.ofRealCLM.compLp (laplacianCLM u)) : Lp ℂ 2 (volume : Measure E)) =ᵐ[volume]
      fun ξ : E ↦ -(((2 * π * ‖ξ‖) ^ 2 : ℝ) : ℂ) * u.fourierLp ξ :=
  fourier_ofReal_laplacianAux_ae u

/-- Plancherel identity identifying the squared `L²` norm of `laplacianCLM u` with the order-two
homogeneous fractional seminorm squared `u.fracSeminormSq`. -/
theorem norm_laplacianCLM_sq (u : RealFracSobolev E 2) :
    ‖laplacianCLM u‖ ^ 2 = u.fracSeminormSq := by
  have heq : ‖laplacianCLM u‖ = ‖u.weightedFourier‖ := norm_laplacianAux_eq u
  rw [heq, u.fracSeminormSq_eq_norm_sq]

/-- Exact Laplacian graph-norm identity on `RealFracSobolev E 2`:
`‖u‖² = ‖u.toLp‖² + ‖laplacianCLM u‖²`. -/
theorem norm_two_sq_eq_toLp_sq_add_laplacianCLM_sq (u : RealFracSobolev E 2) :
    ‖u‖ ^ 2 = ‖u.toLp‖ ^ 2 + ‖laplacianCLM u‖ ^ 2 := by
  rw [u.norm_sq_eq, ← norm_laplacianCLM_sq u, add_comm]

/-- Exact weak-Laplacian characterization of `realSobolevSubmodule E 2 2`: an element
`u : Lp ℝ 2 volume` belongs to `H²(E; ℝ)` if and only if it admits an `L²` weak Laplacian on `E`. -/
theorem mem_realSobolevSubmodule_two_iff_exists_hasWeakLaplacianWhole
    (u : Lp ℝ 2 (volume : Measure E)) :
    u ∈ TemperedDistribution.realSobolevSubmodule E 2 2 ↔
      ∃ w : Lp ℝ 2 (volume : Measure E), HasWeakLaplacianWhole u w := by
  constructor
  · intro hu
    let u₀ : RealFracSobolev E 2 := ⟨u, TemperedDistribution.mem_realSobolevSubmodule.mp hu⟩
    exact ⟨laplacianCLM u₀, hasWeakLaplacianWhole_toLp_laplacianCLM u₀⟩
  · rintro ⟨w, hw⟩
    rw [TemperedDistribution.mem_realSobolevSubmodule,
      show (2 : ℝ) = 0 + 2 by ring,
      TemperedDistribution.memSobolev_add_two_iff_neg_laplacian_add_smul (c := 1) zero_lt_one,
      (hasWeakLaplacianWhole_iff_laplacian_toTemperedDistribution_ofReal_eq u w).mp hw,
      one_smul, ← Lp.toTemperedDistribution_neg, ← Lp.toTemperedDistribution_add]
    exact memSobolev_zero_iff.mpr ⟨_, rfl⟩

/-- Construct an element of `RealFracSobolev E 2` from `u, w : Lp ℝ 2 volume` satisfying
`HasWeakLaplacianWhole u w`. -/
def ofWeakLaplacian (u w : Lp ℝ 2 (volume : Measure E)) (h : HasWeakLaplacianWhole u w) :
    RealFracSobolev E 2 :=
  ⟨u, TemperedDistribution.mem_realSobolevSubmodule.mp
    ((mem_realSobolevSubmodule_two_iff_exists_hasWeakLaplacianWhole u).mpr ⟨w, h⟩)⟩

/-- Definitional formula for `RealFracSobolev.ofWeakLaplacian`. -/
theorem ofWeakLaplacian_def (u w : Lp ℝ 2 (volume : Measure E)) (h : HasWeakLaplacianWhole u w) :
    ofWeakLaplacian u w h =
      ⟨u, TemperedDistribution.mem_realSobolevSubmodule.mp
        ((mem_realSobolevSubmodule_two_iff_exists_hasWeakLaplacianWhole u).mpr ⟨w, h⟩)⟩ := by rfl

@[simp, grind =]
theorem toLp_ofWeakLaplacian (u w : Lp ℝ 2 (volume : Measure E))
    (h : HasWeakLaplacianWhole u w) :
    (ofWeakLaplacian u w h).toLp = u := by rfl

@[simp, grind =]
theorem laplacianCLM_ofWeakLaplacian (u w : Lp ℝ 2 (volume : Measure E))
    (h : HasWeakLaplacianWhole u w) :
    laplacianCLM (ofWeakLaplacian u w h) = w :=
  Lp.ext ((hasWeakLaplacianWhole_toLp_laplacianCLM (ofWeakLaplacian u w h)).ae_eq h)

/-- For any smooth compactly supported function `f : E → ℝ`, `laplacianCLM (ofCompactSupport hf hc)`
agrees almost everywhere with the classical Laplacian `Δ f`. -/
theorem laplacianCLM_ofCompactSupport_ae {f : E → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hc : HasCompactSupport f) :
    laplacianCLM (ofCompactSupport (s := 2) hf hc) =ᵐ[volume] Δ f := by
  have hw : HasWeakLaplacianWhole f (laplacianCLM (ofCompactSupport (s := 2) hf hc)) :=
    (hasWeakLaplacianWhole_toLp_laplacianCLM _).congr_ae (ofCompactSupport_toLp_ae hf hc) .rfl
  exact hw.ae_eq (hasWeakLaplacianWhole_of_contDiff_two (hf.of_le (by simp)))

end OrderTwoGraph

/-! ### 3. Shifted Laplacian Resolvent `(-Δ + c)⁻¹` on `RealFracSobolev E 2` -/

section ShiftedResolvent

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma resolventSymbol_hasTemperateGrowth {c : ℝ} (hc : 0 < c) :
    (fun ξ : E ↦ ((((2 * π) ^ 2 * ‖ξ‖ ^ 2 + c)⁻¹ : ℝ) : ℂ)).HasTemperateGrowth := by
  have h := TauCeti.hasTemperateGrowth_inv_mul_norm_sq_add (E := E) (a := (2 * π) ^ 2)
    (by positivity) hc
  fun_prop

private lemma resolventSymbol_memLp_top {c : ℝ} (hc : 0 < c) :
    MemLp (fun ξ : E ↦ ((((2 * π) ^ 2 * ‖ξ‖ ^ 2 + c)⁻¹ : ℝ) : ℂ)) (∞ : ℝ≥0∞) volume := by
  refine memLp_top_of_bound
    (resolventSymbol_hasTemperateGrowth (E := E) hc).1.continuous.aestronglyMeasurable c⁻¹
    (.of_forall fun ξ ↦ ?_)
  have hd : c ≤ (2 * π) ^ 2 * ‖ξ‖ ^ 2 + c := le_add_of_nonneg_left (by positivity)
  rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (hc.trans_le hd).le)]
  exact inv_anti₀ hc hd

private def resolventLpAux {c : ℝ} (hc : 0 < c) (f : Lp ℝ 2 (volume : Measure E)) :
    Lp ℝ 2 (volume : Measure E) :=
  Complex.reCLM.compLp
    (Lp.fourierMultiplierCLM ℂ ((resolventSymbol_memLp_top (E := E) hc).toLp _)
      (Complex.ofRealCLM.compLp f))

private lemma hasWeakLaplacianWhole_resolventLpAux {c : ℝ} (hc : 0 < c)
    (f : Lp ℝ 2 (volume : Measure E)) :
    HasWeakLaplacianWhole (resolventLpAux hc f)
      ((c • resolventLpAux hc f - f : Lp ℝ 2 (volume : Measure E)) : E → ℝ) := by
  set V : Lp ℂ 2 (volume : Measure E) :=
    Lp.fourierMultiplierCLM ℂ ((resolventSymbol_memLp_top (E := E) hc).toLp _)
      (Complex.ofRealCLM.compLp f)
  set v : Lp ℝ 2 (volume : Measure E) := resolventLpAux hc f
  have hV_dist : (V : 𝓢'(E, ℂ)) =
      TemperedDistribution.laplacianResolvent ℂ c
        (Lp.toTemperedDistribution (Complex.ofRealCLM.compLp f)) := by
    rw [TemperedDistribution.laplacianResolvent_eq_fourierMultiplierCLM,
      Lp.fourierMultiplierCLM_toTemperedDistribution_eq _
        (resolventSymbol_hasTemperateGrowth hc) (resolventSymbol_memLp_top hc)]
  have hpde : -Δ (V : 𝓢'(E, ℂ)) + c • (V : 𝓢'(E, ℂ)) =
      Lp.toTemperedDistribution (Complex.ofRealCLM.compLp f) := by
    rw [hV_dist]
    exact TemperedDistribution.neg_laplacian_laplacianResolvent_add_smul hc _
  let W : Lp ℂ 2 (volume : Measure E) := c • V - Complex.ofRealCLM.compLp f
  have hW : Δ (V : 𝓢'(E, ℂ)) = (W : 𝓢'(E, ℂ)) := by
    have hsm : c • V = (c : ℂ) • V := (Complex.coe_smul c V).symm
    rw [show W = (c : ℂ) • V - Complex.ofRealCLM.compLp f by rw [← hsm],
      Lp.toTemperedDistribution_sub, Lp.toTemperedDistribution_smul, Complex.coe_smul]
    exact eq_sub_of_add_eq (hpde ▸ by abel)
  have hre_W : Complex.reCLM.compLp W = c • v - f := by
    have hsub := map_sub (Complex.reCLM.compLpL 2 (volume : Measure E))
      (c • V) (Complex.ofRealCLM.compLp f)
    have hsmul := map_smul (Complex.reCLM.compLpL 2 (volume : Measure E)) c V
    have hof : Complex.reCLM.compLp (Complex.ofRealCLM.compLp f) = f := by
      refine Lp.ext ?_
      filter_upwards [Complex.reCLM.coeFn_compLp (Complex.ofRealCLM.compLp f),
        Complex.ofRealCLM.coeFn_compLp f] with x h1 h2
      rw [h1, h2]
      simp
    change Complex.reCLM.compLp W =
      Complex.reCLM.compLp (c • V) - Complex.reCLM.compLp (Complex.ofRealCLM.compLp f) at hsub
    change Complex.reCLM.compLp (c • V) = c • v at hsmul
    rw [hsub, hsmul, hof]
  refine ⟨(Lp.memLp v).locallyIntegrable one_le_two,
    (Lp.memLp (c • v - f)).locallyIntegrable one_le_two, fun φ ↦ ?_⟩
  let ψ : 𝓢(E, ℝ) := φ.hasCompactSupport.toSchwartzMap φ.contDiff
  have heq := congrArg (fun T : 𝓢'(E, ℂ) ↦ T (ψ.postcompCLM Complex.ofRealCLM)) hW
  rw [TemperedDistribution.laplacian_apply_apply, SchwartzMap.laplacian_postcompCLM,
    Lp.toTemperedDistribution_apply, Lp.toTemperedDistribution_apply] at heq
  have hre := congrArg Complex.reCLM heq
  have hint₁ : Integrable (fun x : E ↦ ((Δ ψ).postcompCLM Complex.ofRealCLM) x • V x) volume :=
    memLp_one_iff_integrable.mp
      ((((Δ ψ).postcompCLM Complex.ofRealCLM).memLp 2 two_ne_zero volume).smul (Lp.memLp V))
  have hint₂ : Integrable (fun x : E ↦ (ψ.postcompCLM Complex.ofRealCLM) x • W x) volume :=
    memLp_one_iff_integrable.mp
      (((ψ.postcompCLM Complex.ofRealCLM).memLp 2 two_ne_zero volume).smul (Lp.memLp W))
  rw [← Complex.reCLM.integral_comp_comm hint₁, ← Complex.reCLM.integral_comp_comm hint₂] at hre
  have hl : ∫ x : E, Complex.reCLM (((Δ ψ).postcompCLM Complex.ofRealCLM) x • V x) =
      ∫ x : E, Δ (φ : E → ℝ) x * v x := by
    refine integral_congr_ae ?_
    filter_upwards [Complex.reCLM.coeFn_compLp V] with x hx
    simp only [v, resolventLpAux, V, hx, Complex.reCLM_apply, SchwartzMap.postcompCLM_apply,
      Complex.ofRealCLM_apply, smul_eq_mul, Complex.re_ofReal_mul, SchwartzMap.laplacian_apply]
    rfl
  have hr : ∫ x : E, Complex.reCLM ((ψ.postcompCLM Complex.ofRealCLM) x • W x) =
      ∫ x : E, (φ : E → ℝ) x * ((c • v - f : Lp ℝ 2 (volume : Measure E)) : E → ℝ) x := by
    rw [← hre_W]
    refine integral_congr_ae ?_
    filter_upwards [Complex.reCLM.coeFn_compLp W] with x hx
    simp only [hx, Complex.reCLM_apply, SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply,
      smul_eq_mul, Complex.re_ofReal_mul]
    rfl
  exact hl.symm.trans (hre.trans hr)

private def shiftedLaplacianResolventAux {c : ℝ} (hc : 0 < c) (u : RealFracSobolev E 2) :
    RealFracSobolev E 2 :=
  ofWeakLaplacian (resolventLpAux hc u.toLp) (c • resolventLpAux hc u.toLp - u.toLp)
    (hasWeakLaplacianWhole_resolventLpAux hc u.toLp)

private lemma ofReal_toLp_shiftedLaplacianResolventAux {c : ℝ} (hc : 0 < c)
    (u : RealFracSobolev E 2) :
    Complex.ofRealCLM.compLp (shiftedLaplacianResolventAux hc u).toLp =
      Lp.fourierMultiplierCLM ℂ ((resolventSymbol_memLp_top (E := E) hc).toLp _)
        (Complex.ofRealCLM.compLp u.toLp) := by
  set V : Lp ℂ 2 (volume : Measure E) :=
    Lp.fourierMultiplierCLM ℂ ((resolventSymbol_memLp_top (E := E) hc).toLp _)
      (Complex.ofRealCLM.compLp u.toLp)
  set w := shiftedLaplacianResolventAux hc u
  have hw_lap : Δ (Lp.toTemperedDistribution (Complex.ofRealCLM.compLp w.toLp)) =
      Lp.toTemperedDistribution (Complex.ofRealCLM.compLp (c • w.toLp - u.toLp)) := by
    simpa [w, shiftedLaplacianResolventAux] using laplacian_toTemperedDistribution_toLp w
  have hw_pde : -Δ (Lp.toTemperedDistribution (Complex.ofRealCLM.compLp w.toLp)) +
      c • Lp.toTemperedDistribution (Complex.ofRealCLM.compLp w.toLp) =
      Lp.toTemperedDistribution (Complex.ofRealCLM.compLp u.toLp) := by
    have hlin : Complex.ofRealCLM.compLp (c • w.toLp - u.toLp) =
        (c : ℂ) • Complex.ofRealCLM.compLp w.toLp - Complex.ofRealCLM.compLp u.toLp := by
      have hsub := map_sub (Complex.ofRealCLM.compLpL 2 (volume : Measure E)) (c • w.toLp) u.toLp
      have hsmul := map_smul (Complex.ofRealCLM.compLpL 2 (volume : Measure E)) c w.toLp
      change Complex.ofRealCLM.compLp (c • w.toLp - u.toLp) =
        Complex.ofRealCLM.compLp (c • w.toLp) - Complex.ofRealCLM.compLp u.toLp at hsub
      change Complex.ofRealCLM.compLp (c • w.toLp) =
        c • Complex.ofRealCLM.compLp w.toLp at hsmul
      rw [hsub, hsmul, Complex.coe_smul]
      rfl
    rw [hw_lap, hlin, Lp.toTemperedDistribution_sub, Lp.toTemperedDistribution_smul,
      Complex.coe_smul]
    abel
  have hV_pde : -Δ (V : 𝓢'(E, ℂ)) + c • (V : 𝓢'(E, ℂ)) =
      Lp.toTemperedDistribution (Complex.ofRealCLM.compLp u.toLp) := by
    have hV_dist : (V : 𝓢'(E, ℂ)) =
        TemperedDistribution.laplacianResolvent ℂ c
          (Lp.toTemperedDistribution (Complex.ofRealCLM.compLp u.toLp)) := by
      rw [TemperedDistribution.laplacianResolvent_eq_fourierMultiplierCLM,
        Lp.fourierMultiplierCLM_toTemperedDistribution_eq _
          (resolventSymbol_hasTemperateGrowth hc) (resolventSymbol_memLp_top hc)]
    rw [hV_dist]
    exact TemperedDistribution.neg_laplacian_laplacianResolvent_add_smul hc _
  have hdiff : -Δ ((Complex.ofRealCLM.compLp w.toLp - V : Lp ℂ 2 (volume : Measure E)) :
        𝓢'(E, ℂ)) +
      c • ((Complex.ofRealCLM.compLp w.toLp - V : Lp ℂ 2 (volume : Measure E)) :
        𝓢'(E, ℂ)) = 0 := by
    have hΔ_sub : Δ ((Complex.ofRealCLM.compLp w.toLp - V : Lp ℂ 2 (volume : Measure E)) :
          𝓢'(E, ℂ)) =
        Δ (Lp.toTemperedDistribution (Complex.ofRealCLM.compLp w.toLp)) - Δ (V : 𝓢'(E, ℂ)) := by
      ext φ; simp
    rw [hΔ_sub, Lp.toTemperedDistribution_sub, smul_sub]
    calc -(Δ (Lp.toTemperedDistribution (Complex.ofRealCLM.compLp w.toLp)) - Δ (V : 𝓢'(E, ℂ))) +
          (c • Lp.toTemperedDistribution (Complex.ofRealCLM.compLp w.toLp) - c • (V : 𝓢'(E, ℂ)))
        = (-Δ (Lp.toTemperedDistribution (Complex.ofRealCLM.compLp w.toLp)) +
            c • Lp.toTemperedDistribution (Complex.ofRealCLM.compLp w.toLp)) -
          (-Δ (V : 𝓢'(E, ℂ)) + c • (V : 𝓢'(E, ℂ))) := by abel
      _ = 0 := by rw [hw_pde, hV_pde, sub_self]
  have hdist_zero := TemperedDistribution.eq_zero_of_neg_laplacian_add_smul_eq_zero hc hdiff
  have hinj : Complex.ofRealCLM.compLp w.toLp - V = 0 :=
    (LinearMap.ker_eq_bot.mp
      (Lp.ker_toTemperedDistributionCLM_eq_bot (E := E) (F := ℂ) (μ := volume) (p := 2)))
      (by simpa using hdist_zero)
  exact sub_eq_zero.mp hinj

private lemma fourierLp_shiftedLaplacianResolventAux_ae {c : ℝ} (hc : 0 < c)
    (u : RealFracSobolev E 2) :
    (shiftedLaplacianResolventAux hc u).fourierLp =ᵐ[volume]
      fun ξ : E ↦ (((2 * π) ^ 2 * ‖ξ‖ ^ 2 + c)⁻¹ : ℝ) • u.fourierLp ξ := by
  rw [fourierLp_def, ofReal_toLp_shiftedLaplacianResolventAux hc u,
    Lp.fourier_fourierMultiplierCLM, ← u.fourierLp_def]
  set m := (resolventSymbol_memLp_top (E := E) hc).toLp
    (fun ξ : E ↦ ((((2 * π) ^ 2 * ‖ξ‖ ^ 2 + c)⁻¹ : ℝ) : ℂ))
  filter_upwards [Lp.coeFn_lpSMul (r := 2) m u.fourierLp,
    (resolventSymbol_memLp_top (E := E) hc).coeFn_toLp] with ξ h1 h2
  rw [h1, Pi.smul_apply', h2, Complex.coe_smul]

private lemma integrable_weighted_fourierLp_sq_two (v : RealFracSobolev E 2) :
    Integrable (fun ξ : E ↦ (2 * π * ‖ξ‖) ^ (2 * (2 : ℝ)) * ‖v.fourierLp ξ‖ ^ 2) volume := by
  refine ((Lp.memLp v.weightedFourier).integrable_norm_rpow two_ne_zero
    ENNReal.ofNat_ne_top).congr ?_
  filter_upwards [v.weightedFourier_ae (by norm_num : (0 : ℝ) ≤ 2)] with ξ hξ
  rw [hξ, ENNReal.toReal_ofNat, Real.rpow_two, norm_smul, Real.norm_of_nonneg (by positivity),
    mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  congr 2

private lemma norm_shiftedLaplacianResolventAux_le {c : ℝ} (hc : 0 < c)
    (u : RealFracSobolev E 2) :
    ‖shiftedLaplacianResolventAux hc u‖ ≤ c⁻¹ * ‖u‖ := by
  set w := shiftedLaplacianResolventAux hc u
  have hm_le : ∀ ξ : E, (((2 * π) ^ 2 * ‖ξ‖ ^ 2 + c)⁻¹) ^ 2 ≤ (c⁻¹) ^ 2 := fun ξ ↦ by
    have hd : c ≤ (2 * π) ^ 2 * ‖ξ‖ ^ 2 + c := le_add_of_nonneg_left (by positivity)
    exact sq_le_sq' (by linarith [inv_nonneg.mpr hc.le, inv_nonneg.mpr (hc.trans_le hd).le])
      (inv_anti₀ hc hd)
  have hlp_sq : ∀ g : Lp ℂ 2 (volume : Measure E), ‖g‖ ^ 2 = ∫ ξ : E, ‖g ξ‖ ^ 2 := fun g ↦ by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def, RCLike.re_to_complex]
    change Complex.reCLM (∫ ξ : E, ⟪g ξ, g ξ⟫_ℂ) = _
    rw [← Complex.reCLM.integral_comp_comm (L2.integrable_inner g g)]
    exact integral_congr_ae (.of_forall fun ξ ↦ by simp [Complex.reCLM_apply, ← Complex.ofReal_pow])
  have hint_u : Integrable (fun ξ : E ↦ ‖u.fourierLp ξ‖ ^ 2) volume := by
    simpa [ENNReal.toReal_ofNat, Real.rpow_two] using
      (Lp.memLp u.fourierLp).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
  have htoLp_sq : ‖w.toLp‖ ^ 2 ≤ (c⁻¹) ^ 2 * ‖u.toLp‖ ^ 2 := by
    rw [← w.norm_fourierLp, ← u.norm_fourierLp, hlp_sq w.fourierLp, hlp_sq u.fourierLp,
      ← integral_const_mul]
    have hint_w : Integrable (fun ξ : E ↦ ‖w.fourierLp ξ‖ ^ 2) volume := by
      simpa [ENNReal.toReal_ofNat, Real.rpow_two] using
        (Lp.memLp w.fourierLp).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
    refine integral_mono_ae hint_w (hint_u.const_mul _) ?_
    filter_upwards [fourierLp_shiftedLaplacianResolventAux_ae hc u] with ξ hξ
    rw [hξ, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by positivity)), mul_pow]
    exact mul_le_mul_of_nonneg_right (hm_le ξ) (sq_nonneg _)
  have hsemi_sq : w.fracSeminormSq ≤ (c⁻¹) ^ 2 * u.fracSeminormSq := by
    have hs2 : (0 : ℝ) ≤ 2 := by norm_num
    rw [w.fracSeminormSq_eq_integral hs2, u.fracSeminormSq_eq_integral hs2, ← integral_const_mul]
    refine integral_mono_ae (integrable_weighted_fourierLp_sq_two w)
      ((integrable_weighted_fourierLp_sq_two u).const_mul _) ?_
    filter_upwards [fourierLp_shiftedLaplacianResolventAux_ae hc u] with ξ hξ
    rw [hξ, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by positivity)), mul_pow]
    calc (2 * π * ‖ξ‖) ^ (2 * (2 : ℝ)) * ((((2 * π) ^ 2 * ‖ξ‖ ^ 2 + c)⁻¹) ^ 2 * ‖u.fourierLp ξ‖ ^ 2)
        ≤ (2 * π * ‖ξ‖) ^ (2 * (2 : ℝ)) * ((c⁻¹) ^ 2 * ‖u.fourierLp ξ‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hm_le ξ) (sq_nonneg _))
            (by positivity)
      _ = (c⁻¹) ^ 2 * ((2 * π * ‖ξ‖) ^ (2 * (2 : ℝ)) * ‖u.fourierLp ξ‖ ^ 2) := by ring
  have hsq : ‖w‖ ^ 2 ≤ (c⁻¹ * ‖u‖) ^ 2 := by
    rw [w.norm_sq_eq, mul_pow, u.norm_sq_eq, mul_add]
    exact add_le_add hsemi_sq htoLp_sq
  exact le_of_sq_le_sq hsq (mul_nonneg (inv_nonneg.mpr hc.le) (norm_nonneg u))

/-- Shifted Laplacian resolvent `(-Δ + c)⁻¹ : RealFracSobolev E 2 →L[ℝ] RealFracSobolev E 2` for
`0 < c`. -/
def shiftedLaplacianResolventCLM {c : ℝ} (hc : 0 < c) :
    RealFracSobolev E 2 →L[ℝ] RealFracSobolev E 2 :=
  LinearMap.mkContinuous
    { toFun := shiftedLaplacianResolventAux hc
      map_add' := fun u v ↦ toLp_injective <| by
        simp only [shiftedLaplacianResolventAux, toLp_ofWeakLaplacian, toLp_add, resolventLpAux]
        have hlin : Complex.ofRealCLM.compLp (u.toLp + v.toLp) =
            Complex.ofRealCLM.compLp u.toLp + Complex.ofRealCLM.compLp v.toLp :=
          map_add (Complex.ofRealCLM.compLpL 2 (volume : Measure E)) u.toLp v.toLp
        rw [hlin, map_add]
        exact map_add (Complex.reCLM.compLpL 2 (volume : Measure E)) _ _
      map_smul' := fun r u ↦ toLp_injective <| by
        simp only [shiftedLaplacianResolventAux, toLp_ofWeakLaplacian, toLp_smul, resolventLpAux,
          RingHom.id_apply]
        have hlin : Complex.ofRealCLM.compLp (r • u.toLp) =
            (r : ℂ) • Complex.ofRealCLM.compLp u.toLp :=
          (map_smul (Complex.ofRealCLM.compLpL 2 (volume : Measure E)) r u.toLp).trans
            (Complex.coe_smul _ _).symm
        rw [hlin, map_smul, Complex.coe_smul]
        exact map_smul (Complex.reCLM.compLpL 2 (volume : Measure E)) r _ }
    c⁻¹ (norm_shiftedLaplacianResolventAux_le hc)

/-- Right-inverse PDE identity: `(-Δ + c) (shiftedLaplacianResolventCLM hc u) = u` in `L²(E)`. -/
@[simp]
theorem neg_laplacianCLM_shiftedLaplacianResolventCLM_add_smul {c : ℝ} (hc : 0 < c)
    (u : RealFracSobolev E 2) :
    -laplacianCLM (shiftedLaplacianResolventCLM hc u) +
      c • (shiftedLaplacianResolventCLM hc u).toLp = u.toLp := by
  change -laplacianCLM (shiftedLaplacianResolventAux hc u) +
    c • (shiftedLaplacianResolventAux hc u).toLp = u.toLp
  simp only [shiftedLaplacianResolventAux, laplacianCLM_ofWeakLaplacian, toLp_ofWeakLaplacian]
  abel

/-- Almost-everywhere Fourier multiplier formula for `shiftedLaplacianResolventCLM hc u`. -/
theorem fourierLp_shiftedLaplacianResolventCLM_ae {c : ℝ} (hc : 0 < c)
    (u : RealFracSobolev E 2) :
    (shiftedLaplacianResolventCLM hc u).fourierLp =ᵐ[volume]
      fun ξ : E ↦ (((2 * π) ^ 2 * ‖ξ‖ ^ 2 + c)⁻¹ : ℝ) • u.fourierLp ξ :=
  fourierLp_shiftedLaplacianResolventAux_ae hc u

/-- The shifted Laplacian resolvent `(-Δ + c)⁻¹` (`0 < c`) is injective on `RealFracSobolev E 2`. -/
theorem shiftedLaplacianResolventCLM_injective {c : ℝ} (hc : 0 < c) :
    Function.Injective (shiftedLaplacianResolventCLM (E := E) hc) := by
  intro u v huv
  apply toLp_injective
  rw [← neg_laplacianCLM_shiftedLaplacianResolventCLM_add_smul hc u,
    ← neg_laplacianCLM_shiftedLaplacianResolventCLM_add_smul hc v, huv]

/-- Pointwise norm bound `‖shiftedLaplacianResolventCLM hc u‖ ≤ c⁻¹ * ‖u‖` on
`RealFracSobolev E 2`. -/
theorem norm_shiftedLaplacianResolventCLM_apply_le {c : ℝ} (hc : 0 < c)
    (u : RealFracSobolev E 2) :
    ‖shiftedLaplacianResolventCLM hc u‖ ≤ c⁻¹ * ‖u‖ :=
  norm_shiftedLaplacianResolventAux_le hc u

/-- Operator norm bound `‖shiftedLaplacianResolventCLM hc‖ ≤ c⁻¹` for `0 < c`. -/
theorem norm_shiftedLaplacianResolventCLM_le {c : ℝ} (hc : 0 < c) :
    ‖shiftedLaplacianResolventCLM (E := E) hc‖ ≤ c⁻¹ :=
  LinearMap.mkContinuous_norm_le _ (inv_nonneg.mpr hc.le) _

/-- Strict positivity of the operator norm `0 < ‖shiftedLaplacianResolventCLM hc‖` for `0 < c`. -/
theorem norm_shiftedLaplacianResolventCLM_pos {c : ℝ} (hc : 0 < c) :
    0 < ‖shiftedLaplacianResolventCLM (E := E) hc‖ := by
  obtain ⟨u, hu⟩ := exists_ne (0 : RealFracSobolev E 2)
  have hRu_ne : shiftedLaplacianResolventCLM hc u ≠ 0 := fun h0 ↦
    hu (shiftedLaplacianResolventCLM_injective hc (h0.trans (map_zero _).symm))
  have hpos : 0 < ‖shiftedLaplacianResolventCLM hc u‖ := norm_pos_iff.mpr hRu_ne
  have hle := (shiftedLaplacianResolventCLM hc).le_opNorm u
  by_contra hnp
  have hop0 : ‖shiftedLaplacianResolventCLM (E := E) hc‖ = 0 :=
    le_antisymm (not_lt.mp hnp) (norm_nonneg (shiftedLaplacianResolventCLM (E := E) hc))
  rw [hop0, zero_mul] at hle
  linarith

end ShiftedResolvent

end RealFracSobolev

/-! ### 4. Integrable-Laplacian Kernel Space `W̃^{2,1}(E)` and Convolution into `H²(E)` -/

section LaplacianL1Space

/-- Integrable-Laplacian kernel predicate `W̃^{2,1}(E)`: `K : E → ℝ` is Lebesgue-integrable and
admits a Lebesgue-integrable whole-space weak Laplacian `L : E → ℝ`. -/
def MemLaplacianL1 (K : E → ℝ) : Prop :=
  Integrable K volume ∧ ∃ L : E → ℝ, Integrable L volume ∧ HasWeakLaplacianWhole K L

/-- Definitional formula for `TauCeti.MemLaplacianL1`. -/
theorem memLaplacianL1_def (K : E → ℝ) :
    MemLaplacianL1 K =
      (Integrable K volume ∧ ∃ L : E → ℝ, Integrable L volume ∧ HasWeakLaplacianWhole K L) := by
  rfl

@[simp, grind =]
theorem memLaplacianL1_iff {K : E → ℝ} :
    MemLaplacianL1 K ↔
      Integrable K volume ∧ ∃ L : E → ℝ, Integrable L volume ∧ HasWeakLaplacianWhole K L := by
  rfl

/-- Every kernel in `MemLaplacianL1` is Lebesgue-integrable on `E`. -/
theorem MemLaplacianL1.integrable {K : E → ℝ} (hK : MemLaplacianL1 K) : Integrable K volume :=
  hK.1

/-- Canonical `L¹(E)` weak Laplacian associated to `K : E → ℝ` (defaulting to `0` when
`¬ MemLaplacianL1 K`). -/
def weakLaplacianL1 (K : E → ℝ) : Lp ℝ 1 (volume : Measure E) := by
  classical
  exact if h : MemLaplacianL1 K then h.2.choose_spec.1.toL1 h.2.choose else 0

/-- Outside `MemLaplacianL1`, `weakLaplacianL1` defaults to `0`. -/
theorem weakLaplacianL1_of_not_memLaplacianL1 {K : E → ℝ} (hK : ¬ MemLaplacianL1 K) :
    weakLaplacianL1 K = 0 := by
  classical
  simp only [weakLaplacianL1, hK, ↓reduceDIte]

/-- Uniqueness of `weakLaplacianL1 K` in `Lp ℝ 1 volume`: for any integrable weak Laplacian `L`
of an integrable kernel `K`, `weakLaplacianL1 K = hL.toL1 L`. -/
theorem weakLaplacianL1_eq_toL1 {K L : E → ℝ} (hK : Integrable K volume)
    (hL : Integrable L volume) (hKL : HasWeakLaplacianWhole K L) :
    weakLaplacianL1 K = hL.toL1 L := by
  classical
  have hmem : MemLaplacianL1 K := ⟨hK, L, hL, hKL⟩
  simp only [weakLaplacianL1, hmem, ↓reduceDIte]
  exact Lp.ext ((hmem.2.choose_spec.1.coeFn_toL1.trans (hmem.2.choose_spec.2.ae_eq hKL)).trans
    hL.coeFn_toL1.symm)

/-- When `MemLaplacianL1 K`, `weakLaplacianL1 K` is a whole-space weak Laplacian of `K`. -/
theorem hasWeakLaplacianWhole_weakLaplacianL1 {K : E → ℝ} (hK : MemLaplacianL1 K) :
    HasWeakLaplacianWhole K (weakLaplacianL1 K) := by
  obtain ⟨L, hL, hKL⟩ := hK.2
  rw [weakLaplacianL1_eq_toL1 hK.1 hL hKL]
  exact hKL.congr_ae .rfl hL.coeFn_toL1.symm

/-- For any integrable weak Laplacian `L` of an integrable kernel `K`,
`‖weakLaplacianL1 K‖ = ∫ x, |L x|`. -/
theorem norm_weakLaplacianL1_eq_integral_abs {K L : E → ℝ} (hK : Integrable K volume)
    (hL : Integrable L volume) (hKL : HasWeakLaplacianWhole K L) :
    ‖weakLaplacianL1 K‖ = ∫ x, |L x| := by
  rw [weakLaplacianL1_eq_toL1 hK hL hKL, L1.norm_eq_integral_norm]
  refine integral_congr_ae (hL.coeFn_toL1.mono fun x hx ↦ ?_)
  dsimp only
  rw [hx, Real.norm_eq_abs]

/-- The `W̃^{2,1}(E)` kernel norm `√((∫ |K|)² + ‖weakLaplacianL1 K‖²)`. -/
def laplacianL1Norm (K : E → ℝ) : ℝ :=
  Real.sqrt ((∫ x, |K x|) ^ 2 + ‖weakLaplacianL1 K‖ ^ 2)

/-- Definitional formula for `TauCeti.laplacianL1Norm`. -/
theorem laplacianL1Norm_def (K : E → ℝ) :
    laplacianL1Norm K = Real.sqrt ((∫ x, |K x|) ^ 2 + ‖weakLaplacianL1 K‖ ^ 2) := by rfl

/-- `laplacianL1Norm K` is nonnegative for every `K : E → ℝ`. -/
theorem laplacianL1Norm_nonneg (K : E → ℝ) : 0 ≤ laplacianL1Norm K :=
  Real.sqrt_nonneg _

/-- Strict positivity of `laplacianL1Norm K` for any integrable kernel `K` not vanishing almost
everywhere. -/
theorem laplacianL1Norm_pos_of_not_ae_eq_zero {K : E → ℝ} (hK : Integrable K volume)
    (hK0 : ¬ (K =ᵐ[volume] 0)) : 0 < laplacianL1Norm K := by
  have hint_pos : 0 < ∫ x, |K x| := by
    have hnn : 0 ≤ ∫ x, |K x| := integral_nonneg fun _ ↦ abs_nonneg _
    refine lt_of_le_of_ne hnn fun h0 ↦ hK0 ?_
    have hae := (integral_eq_zero_iff_of_nonneg (fun _ ↦ abs_nonneg _) hK.abs).mp h0.symm
    exact hae.mono fun x hx ↦ abs_eq_zero.mp hx
  rw [laplacianL1Norm_def]
  exact Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_pos hint_pos) (sq_nonneg _))

/-- Classical `C²` constructor for `MemLaplacianL1`: a `C²` integrable kernel `K` with integrable
classical Laplacian `Δ K` belongs to `MemLaplacianL1`. -/
theorem memLaplacianL1_of_contDiff_two {K : E → ℝ} (hK2 : ContDiff ℝ 2 K)
    (hK : Integrable K volume) (hΔK : Integrable (Δ K) volume) :
    MemLaplacianL1 K :=
  ⟨hK, Δ K, hΔK, hasWeakLaplacianWhole_of_contDiff_two hK2⟩

/-- Explicit formula for `laplacianL1Norm K` when `K` is `C²` with `K, Δ K ∈ L¹(E)`. -/
theorem laplacianL1Norm_of_contDiff_two {K : E → ℝ} (hK2 : ContDiff ℝ 2 K)
    (hK : Integrable K volume) (hΔK : Integrable (Δ K) volume) :
    laplacianL1Norm K = Real.sqrt ((∫ x, |K x|) ^ 2 + (∫ x, |Δ K x|) ^ 2) := by
  rw [laplacianL1Norm_def,
    norm_weakLaplacianL1_eq_integral_abs hK hΔK (hasWeakLaplacianWhole_of_contDiff_two hK2)]

/-- Every compactly supported `C²` kernel `K : E → ℝ` belongs to `MemLaplacianL1`. -/
theorem memLaplacianL1_of_hasCompactSupport {K : E → ℝ} (hK2 : ContDiff ℝ 2 K)
    (hc : HasCompactSupport K) : MemLaplacianL1 K :=
  memLaplacianL1_of_contDiff_two hK2
    (hK2.continuous.integrable_of_hasCompactSupport hc)
    (hK2.continuous_laplacian.integrable_of_hasCompactSupport hc.laplacian)

end LaplacianL1Space

namespace RealFracSobolev

section KernelConvolution

private lemma integral_compactSupport_mul_convolutionLp {ψ M : E → ℝ} (hψ : Continuous ψ)
    (hc : HasCompactSupport ψ) (hM : Integrable M volume) (f : Lp ℝ 2 (volume : Measure E)) :
    ∫ x, ψ x * (TauCeti.convolutionLp ENNReal.ofNat_ne_top M volume f) x =
      ∫ z, f z * ∫ y, ψ (z + y) * M y := by
  let hψ_mem : MemLp ψ 2 volume := hψ.memLp_of_hasCompactSupport hc
  let ψ₂ : Lp ℝ 2 (volume : Measure E) := hψ_mem.toLp ψ
  let Φ : Lp ℝ 2 (volume : Measure E) →L[ℝ] ℝ := innerSL ℝ ψ₂
  have hΦ_apply : ∀ g : Lp ℝ 2 (volume : Measure E), Φ g = ∫ x, ψ x * g x := fun g ↦ by
    rw [innerSL_apply_apply, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hψ_mem.coeFn_toLp] with x hx
    dsimp only [ψ₂]
    rw [RCLike.inner_apply, conj_trivial, hx, mul_comm]
  rw [← hΦ_apply, TauCeti.convolutionLp_apply ENNReal.ofNat_ne_top hM f,
    ← Φ.integral_comp_comm (TauCeti.integrable_smul_translateLp ENNReal.ofNat_ne_top hM f)]
  have hstep1 : ∫ y, Φ (M y • volume.translateLp 2 (-y) f) ∂volume =
      ∫ y, ∫ z, ψ (z + y) * (M y * f z) ∂volume ∂volume := by
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only
    rw [map_smul, smul_eq_mul, hΦ_apply, ← integral_const_mul]
    have hae : (fun x ↦ M y * (ψ x * (volume.translateLp 2 (-y) f) x)) =ᵐ[volume]
        fun x ↦ ψ x * (M y * f (x - y)) := by
      have hf_eq : (Lp.memLp f).toLp f = f := Lp.toLp_coeFn f (Lp.memLp f)
      filter_upwards [(Lp.memLp f).coeFn_translateLp_toLp (-y)] with x hx
      rw [hf_eq] at hx
      rw [hx, sub_eq_add_neg]; ring
    rw [integral_congr_ae hae,
      ← integral_add_right_eq_self (fun x ↦ ψ x * (M y * f (x - y))) y]
    exact integral_congr_ae (.of_forall fun z ↦ by simp only [add_sub_cancel_right])
  rw [hstep1]
  set s : Set E := tsupport ψ
  have hs_meas : MeasurableSet s := hc.isClosed.measurableSet
  have hμs : volume s < (∞ : ℝ≥0∞) := hc.measure_lt_top
  have hconv_int := hM.convolution_integrand_restrict (Lp.memLp f) hμs
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn hψ.continuousOn
  set B : ℝ := max C 0
  have hψ_le : ∀ x : E, ‖ψ x‖ ≤ B := fun x ↦ by
    by_cases hx : x ∈ s
    · exact (hC x hx).trans (le_max_left C 0)
    · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]; exact le_max_right C 0
  set H : E × E → ℝ := fun p ↦ ψ p.1 * (M p.2 * f (p.1 - p.2))
  have hH_meas : AEStronglyMeasurable H (volume.prod volume) := by
    have hm2 : AEStronglyMeasurable (fun p : E × E ↦ M p.2 * f (p.1 - p.2))
        (volume.prod volume) := by
      simpa only [ContinuousLinearMap.lsmul_apply, smul_eq_mul] using
        hM.aestronglyMeasurable.convolution_integrand (ContinuousLinearMap.lsmul ℝ ℝ)
          (Lp.aestronglyMeasurable f)
    exact (hψ.comp continuous_fst).aestronglyMeasurable.mul hm2
  have hH_restr : Integrable H ((volume.restrict s).prod volume) := by
    refine (hconv_int.norm.const_mul B).mono'
      (hH_meas.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl))
      (.of_forall fun p ↦ ?_)
    dsimp only [H, Function.uncurry]
    simp only [smul_eq_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right (hψ_le p.1)
      (mul_nonneg (norm_nonneg (M p.2)) (norm_nonneg (f (p.1 - p.2))))
  have hH_int : Integrable H (volume.prod volume) := by
    obtain ⟨hH_y_s, hH_x_s⟩ := (integrable_prod_iff
      (hH_meas.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl))).mp hH_restr
    refine (integrable_prod_iff hH_meas).mpr ⟨?_, ?_⟩
    · filter_upwards [(ae_restrict_iff' hs_meas).mp hH_y_s] with x hx
      by_cases hxs : x ∈ s
      · exact hx hxs
      · have h0 : (fun y ↦ H (x, y)) = 0 := by
          ext y; simp [H, image_eq_zero_of_notMem_tsupport hxs]
        rw [h0]; exact integrable_zero _ _ _
    · refine (integrableOn_iff_integrable_of_support_subset ?_).mp hH_x_s
      intro x hx
      by_contra hxs
      exact hx (by simp [H, image_eq_zero_of_notMem_tsupport hxs])
  have hmp : MeasurePreserving (fun p : E × E ↦ (p.1 + p.2, p.1))
      (volume.prod volume) (volume.prod volume) :=
    Measure.measurePreserving_swap.comp
      ((measurePreserving_prod_add_swap volume volume).comp Measure.measurePreserving_swap)
  have hK_int : Integrable (Function.uncurry fun y z ↦ ψ (z + y) * (M y * f z))
      (volume.prod volume) := by
    have hcomp : Integrable (H ∘ fun p : E × E ↦ (p.1 + p.2, p.1)) (volume.prod volume) :=
      memLp_one_iff_integrable.mp ((memLp_one_iff_integrable.mpr hH_int).comp_measurePreserving hmp)
    refine hcomp.congr (.of_forall fun p ↦ ?_)
    dsimp only [Function.comp_apply, Function.uncurry, H]
    rw [add_comm p.1 p.2, add_sub_cancel_right]
  rw [integral_integral_swap hK_int]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  dsimp only
  change ∫ y, ψ (z + y) * (M y * f z) ∂volume = f z * ∫ y, ψ (z + y) * M y ∂volume
  rw [← integral_const_mul]
  exact integral_congr_ae (.of_forall fun y ↦ by dsimp only; ring)

private lemma hasWeakLaplacianWhole_convolutionLp {K L : E → ℝ}
    (hK : Integrable K volume) (hL : Integrable L volume)
    (hKL : TauCeti.HasWeakLaplacianWhole K L) (f : Lp ℝ 2 (volume : Measure E)) :
    TauCeti.HasWeakLaplacianWhole
      (TauCeti.convolutionLp ENNReal.ofNat_ne_top K volume f)
      (TauCeti.convolutionLp ENNReal.ofNat_ne_top L volume f) := by
  set u₀ := TauCeti.convolutionLp ENNReal.ofNat_ne_top K volume f
  set w₀ := TauCeti.convolutionLp ENNReal.ofNat_ne_top L volume f
  refine ⟨(Lp.memLp u₀).locallyIntegrable one_le_two,
    (Lp.memLp w₀).locallyIntegrable one_le_two, fun φ ↦ ?_⟩
  rw [integral_compactSupport_mul_convolutionLp
      ((φ.contDiff.of_le (by simp)).continuous_laplacian) φ.hasCompactSupport.laplacian hK f,
    integral_compactSupport_mul_convolutionLp
      φ.contDiff.continuous φ.hasCompactSupport hL f]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  dsimp only
  refine congrArg (f z * ·) ?_
  let φ_z : 𝓓((⊤ : Opens E), ℝ) :=
    ⟨fun y ↦ (φ : E → ℝ) (y + z), φ.contDiff.comp (contDiff_id.add contDiff_const),
      φ.hasCompactSupport.comp_homeomorph (Homeomorph.addRight z), fun _ _ ↦ trivial⟩
  have hφ_z_val : (φ_z : E → ℝ) = fun y ↦ (φ : E → ℝ) (y + z) := rfl
  have hlap_z : ∀ y : E, Δ (φ : E → ℝ) (z + y) = Δ (φ_z : E → ℝ) y := fun y ↦ by
    rw [hφ_z_val, TauCeti.laplacian_comp_add_right, add_comm]
  have hval_z : ∀ y : E, (φ : E → ℝ) (z + y) = (φ_z : E → ℝ) y := fun y ↦ by
    rw [hφ_z_val, add_comm]
  simp_rw [hlap_z, hval_z]
  exact hKL.integral_laplacian_testFunction_mul φ_z

private def kernelConvAux {K : E → ℝ} (hK : TauCeti.MemLaplacianL1 K)
    (f : Lp ℝ 2 (volume : Measure E)) : RealFracSobolev E 2 :=
  ofWeakLaplacian
    (TauCeti.convolutionLp ENNReal.ofNat_ne_top K volume f)
    (TauCeti.convolutionLp ENNReal.ofNat_ne_top (TauCeti.weakLaplacianL1 K) volume f)
    (hasWeakLaplacianWhole_convolutionLp hK.1
      (L1.integrable_coeFn (TauCeti.weakLaplacianL1 K))
      (TauCeti.hasWeakLaplacianWhole_weakLaplacianL1 hK) f)

private lemma norm_convolutionLp_weakLaplacianL1_le (K : E → ℝ)
    (f : Lp ℝ 2 (volume : Measure E)) :
    ‖TauCeti.convolutionLp ENNReal.ofNat_ne_top (TauCeti.weakLaplacianL1 K) volume f‖ ≤
      ‖TauCeti.weakLaplacianL1 K‖ * ‖f‖ := by
  calc ‖TauCeti.convolutionLp ENNReal.ofNat_ne_top (TauCeti.weakLaplacianL1 K) volume f‖
      ≤ ‖TauCeti.convolutionLp (F := ℝ) (p := 2) ENNReal.ofNat_ne_top
          (TauCeti.weakLaplacianL1 K) volume‖ * ‖f‖ :=
        ContinuousLinearMap.le_opNorm _ f
    _ ≤ (∫ y, ‖(TauCeti.weakLaplacianL1 K : E → ℝ) y‖) * ‖f‖ :=
        mul_le_mul_of_nonneg_right
          (TauCeti.norm_convolutionLp_le ENNReal.ofNat_ne_top (TauCeti.weakLaplacianL1 K))
          (norm_nonneg f)
    _ = ‖TauCeti.weakLaplacianL1 K‖ * ‖f‖ := by rw [L1.norm_eq_integral_norm]

private lemma norm_kernelConvAux_le {K : E → ℝ} (hK : TauCeti.MemLaplacianL1 K)
    (f : Lp ℝ 2 (volume : Measure E)) :
    ‖kernelConvAux hK f‖ ≤ TauCeti.laplacianL1Norm K * ‖f‖ := by
  set u₀ := TauCeti.convolutionLp ENNReal.ofNat_ne_top K volume f
  set w₀ := TauCeti.convolutionLp ENNReal.ofNat_ne_top (TauCeti.weakLaplacianL1 K) volume f
  have hu : ‖u₀‖ ≤ (∫ y, |K y|) * ‖f‖ := by
    calc ‖u₀‖
        ≤ ‖TauCeti.convolutionLp (F := ℝ) (p := 2) ENNReal.ofNat_ne_top K volume‖ * ‖f‖ :=
          ContinuousLinearMap.le_opNorm _ f
      _ ≤ (∫ y, ‖K y‖) * ‖f‖ :=
          mul_le_mul_of_nonneg_right (TauCeti.norm_convolutionLp_le ENNReal.ofNat_ne_top K)
            (norm_nonneg f)
      _ = (∫ y, |K y|) * ‖f‖ := by simp_rw [Real.norm_eq_abs]
  have hw : ‖w₀‖ ≤ ‖TauCeti.weakLaplacianL1 K‖ * ‖f‖ := norm_convolutionLp_weakLaplacianL1_le K f
  have hsq : ‖kernelConvAux hK f‖ ^ 2 ≤ (TauCeti.laplacianL1Norm K * ‖f‖) ^ 2 := by
    rw [norm_two_sq_eq_toLp_sq_add_laplacianCLM_sq, kernelConvAux, toLp_ofWeakLaplacian,
      laplacianCLM_ofWeakLaplacian, mul_pow, TauCeti.laplacianL1Norm_def,
      Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _)), add_mul]
    have hnn_u : 0 ≤ (∫ y, |K y|) * ‖f‖ :=
      mul_nonneg (integral_nonneg fun _ ↦ abs_nonneg _) (norm_nonneg f)
    have hnn_w : 0 ≤ ‖TauCeti.weakLaplacianL1 K‖ * ‖f‖ :=
      mul_nonneg (norm_nonneg (TauCeti.weakLaplacianL1 K)) (norm_nonneg f)
    have hu2 : ‖u₀‖ ^ 2 ≤ (∫ y, |K y|) ^ 2 * ‖f‖ ^ 2 := by
      rw [← mul_pow]; exact sq_le_sq' (by linarith [norm_nonneg u₀]) hu
    have hw2 : ‖w₀‖ ^ 2 ≤ ‖TauCeti.weakLaplacianL1 K‖ ^ 2 * ‖f‖ ^ 2 := by
      rw [← mul_pow]; exact sq_le_sq' (by linarith [norm_nonneg w₀]) hw
    exact add_le_add hu2 hw2
  exact le_of_sq_le_sq hsq
    (mul_nonneg (TauCeti.laplacianL1Norm_nonneg K) (norm_nonneg f))

/-- Continuous linear convolution operator `f ↦ K ⋆ f` from `L²(E; ℝ)` into
`RealFracSobolev E 2` for any kernel `K` satisfying `TauCeti.MemLaplacianL1 K`. -/
def kernelConvCLM {K : E → ℝ} (hK : TauCeti.MemLaplacianL1 K) :
    Lp ℝ 2 (volume : Measure E) →L[ℝ] RealFracSobolev E 2 :=
  LinearMap.mkContinuous
    { toFun := kernelConvAux hK
      map_add' := fun f g ↦ toLp_injective (by simp [kernelConvAux])
      map_smul' := fun c f ↦ toLp_injective (by simp [kernelConvAux]) }
    (TauCeti.laplacianL1Norm K) (norm_kernelConvAux_le hK)

@[simp, grind =]
theorem toLp_kernelConvCLM {K : E → ℝ} (hK : TauCeti.MemLaplacianL1 K)
    (f : Lp ℝ 2 (volume : Measure E)) :
    (kernelConvCLM hK f).toLp = TauCeti.convolutionLp ENNReal.ofNat_ne_top K volume f := by rfl

/-- Almost-everywhere pointwise convolution integral formula for
`kernelConvCLM hK (hg.toLp g)`. -/
theorem toLp_kernelConvCLM_ae_eq_integral {K : E → ℝ} (hK : TauCeti.MemLaplacianL1 K)
    {g : E → ℝ} (hg : MemLp g 2 volume) :
    (kernelConvCLM hK (hg.toLp g)).toLp =ᵐ[volume] fun x ↦ ∫ y, K (x - y) * g y := by
  rw [toLp_kernelConvCLM]
  filter_upwards [TauCeti.convolutionLp_ae_eq_convolution ENNReal.ofNat_ne_top hK.1 hg] with x hx
  rw [hx, convolution_lsmul]
  simp only [smul_eq_mul]
  have hsub := integral_sub_left_eq_self (fun y ↦ K (x - y) * g y) volume x
  simp only [sub_sub_cancel] at hsub
  exact hsub

/-- Differentiation under convolution: for any integrable weak Laplacian `L` of `K`,
`laplacianCLM (kernelConvCLM hK f)` equals `convolutionLp L f` in `L²(E)`. -/
theorem laplacianCLM_kernelConvCLM_eq {K L : E → ℝ} (hK : TauCeti.MemLaplacianL1 K)
    (hL : Integrable L volume) (hKL : TauCeti.HasWeakLaplacianWhole K L)
    (f : Lp ℝ 2 (volume : Measure E)) :
    laplacianCLM (kernelConvCLM hK f) =
      TauCeti.convolutionLp ENNReal.ofNat_ne_top L volume f := by
  have hw₁ : TauCeti.HasWeakLaplacianWhole (kernelConvCLM hK f).toLp
      (laplacianCLM (kernelConvCLM hK f)) :=
    hasWeakLaplacianWhole_toLp_laplacianCLM (kernelConvCLM hK f)
  have hw₂ : TauCeti.HasWeakLaplacianWhole (kernelConvCLM hK f).toLp
      (TauCeti.convolutionLp ENNReal.ofNat_ne_top L volume f) := by
    rw [toLp_kernelConvCLM]
    exact hasWeakLaplacianWhole_convolutionLp hK.1 hL hKL f
  exact Lp.ext (hw₁.ae_eq hw₂)

/-- `L²` bound on the weak Laplacian of `kernelConvCLM hK f`. -/
theorem norm_laplacianCLM_kernelConvCLM_le {K : E → ℝ} (hK : TauCeti.MemLaplacianL1 K)
    (f : Lp ℝ 2 (volume : Measure E)) :
    ‖laplacianCLM (kernelConvCLM hK f)‖ ≤ ‖TauCeti.weakLaplacianL1 K‖ * ‖f‖ := by
  change ‖laplacianCLM (kernelConvAux hK f)‖ ≤ _
  rw [kernelConvAux, laplacianCLM_ofWeakLaplacian]
  exact norm_convolutionLp_weakLaplacianL1_le K f

/-- `H²` norm bound `‖kernelConvCLM hK f‖ ≤ laplacianL1Norm K * ‖f‖`. -/
theorem norm_kernelConvCLM_apply_le {K : E → ℝ} (hK : TauCeti.MemLaplacianL1 K)
    (f : Lp ℝ 2 (volume : Measure E)) :
    ‖kernelConvCLM hK f‖ ≤ TauCeti.laplacianL1Norm K * ‖f‖ :=
  norm_kernelConvAux_le hK f

/-- Operator norm bound `‖kernelConvCLM hK‖ ≤ laplacianL1Norm K`. -/
theorem norm_kernelConvCLM_le {K : E → ℝ} (hK : TauCeti.MemLaplacianL1 K) :
    ‖kernelConvCLM hK‖ ≤ TauCeti.laplacianL1Norm K :=
  LinearMap.mkContinuous_norm_le _ (TauCeti.laplacianL1Norm_nonneg K) _

/-- Pointwise `C₀(E, ℝ)` evaluation of `kernelConvCLM hK f`: when `dim E < 2 * 2` and
`f : Lp ℝ 2 volume` agrees almost everywhere with `ψ : C₀(E, ℝ)`, the continuous representative
`toZeroAtInftyCLM hs (kernelConvCLM hK f)` evaluates at every `x : E` to
`∫ y, K (x - y) * ψ y`. -/
theorem toZeroAtInftyCLM_kernelConvCLM_apply {K : E → ℝ} (hK : TauCeti.MemLaplacianL1 K)
    (hs : (Module.finrank ℝ E : ℝ) < 2 * 2)
    {f : Lp ℝ 2 (volume : Measure E)} {ψ : C₀(E, ℝ)}
    (hf : (f : E → ℝ) =ᵐ[volume] ψ) (x : E) :
    toZeroAtInftyCLM hs (kernelConvCLM hK f) x = ∫ y, K (x - y) * ψ y := by
  have hswap : (fun z : E ↦ ∫ y, K (z - y) * ψ y) = fun z ↦ ∫ y, K y * ψ (z - y) := by
    ext z
    have hsub := (integral_sub_left_eq_self (fun y ↦ K (z - y) * ψ y) volume z).symm
    simp only [sub_sub_cancel] at hsub
    exact hsub
  have hcont : Continuous (fun z : E ↦ ∫ y, K (z - y) * ψ y) := by
    rw [hswap]
    refine continuous_of_dominated
      (fun z ↦ hK.1.aestronglyMeasurable.mul
        (ψ.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
      (fun z ↦ .of_forall fun y ↦ ?_)
      (hK.1.norm.const_mul ‖ψ.toBCF‖)
      (.of_forall fun y ↦ continuous_const.mul
        (ψ.continuous.comp (continuous_id.sub continuous_const)))
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right
      (BoundedContinuousFunction.norm_coe_le_norm ψ.toBCF (z - y)) (norm_nonneg _)
  have hzero : Tendsto (fun z : E ↦ ∫ y, K (z - y) * ψ y) (cocompact E) (𝓝 0) := by
    have : (cocompact E).IsCountablyGenerated :=
      comap_dist_left_atTop_eq_cocompact (0 : E) ▸ inferInstance
    rw [hswap, show (0 : ℝ) = ∫ _ : E, (0 : ℝ) by simp]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun y ↦ ‖ψ.toBCF‖ * ‖K y‖)
      (.of_forall fun z ↦ hK.1.aestronglyMeasurable.mul
        (ψ.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
      (.of_forall fun z ↦ .of_forall fun y ↦ ?_)
      (hK.1.norm.const_mul ‖ψ.toBCF‖)
      (.of_forall fun y ↦ ?_)
    · rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right
        (BoundedContinuousFunction.norm_coe_le_norm ψ.toBCF (z - y)) (norm_nonneg _)
    · have h1 : Tendsto (Homeomorph.addRight (-y)) (cocompact E) (cocompact E) :=
        (Homeomorph.addRight (-y)).map_cocompact.le
      have hsub_cocompact : Tendsto (fun z : E ↦ z - y) (cocompact E) (cocompact E) := by
        simpa only [Homeomorph.coe_addRight, sub_eq_add_neg] using h1
      have hψ0 : Tendsto (fun z : E ↦ ψ (z - y)) (cocompact E) (𝓝 0) :=
        (zero_at_infty ψ).comp hsub_cocompact
      simpa only [mul_zero] using tendsto_const_nhds.mul hψ0
  let g_conv : C₀(E, ℝ) := ⟨⟨fun z ↦ ∫ y, K (z - y) * ψ y, hcont⟩, hzero⟩
  have hψ_L2 : MemLp (ψ : E → ℝ) 2 volume := (Lp.memLp f).ae_eq hf
  have hf_eq : hψ_L2.toLp ψ = f := Lp.ext (hψ_L2.coeFn_toLp.trans hf.symm)
  have hae : (kernelConvCLM hK f).toLp =ᵐ[volume] g_conv := by
    rw [← hf_eq]
    exact toLp_kernelConvCLM_ae_eq_integral hK hψ_L2
  have heq : toZeroAtInftyCLM hs (kernelConvCLM hK f) = g_conv :=
    (toZeroAtInftyCLM_eq_iff hs (kernelConvCLM hK f) g_conv).mpr hae.symm
  exact congrArg (fun g : C₀(E, ℝ) ↦ g x) heq

end KernelConvolution

end RealFracSobolev

end TauCeti
