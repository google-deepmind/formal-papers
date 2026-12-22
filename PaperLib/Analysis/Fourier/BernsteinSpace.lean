module

public import Mathlib.Analysis.Distribution.TemperedDistribution
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Topology.Sequences
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-!
# Distributional Bernstein Spaces of Bounded Band-Limited Functions

For a spectral set $I \subseteq \mathbb{R}$, a bounded continuous function
$f \in C_b(\mathbb{R}, \mathbb{C})$ is distributionally band-limited to $I$ if its distributional
Fourier transform $\mathcal{F} f \in \mathcal{S}'(\mathbb{R}, \mathbb{C})$ vanishes on every
Schwartz test function whose topological support is disjoint from $I$. Equipping the unit-norm
ball of $I$-band-limited bounded continuous functions with the Fréchet–Beurling metric
$D(f, g) = \sum_{n=0}^{\infty} 2^{-(n+1)} \sup_{x \in [-(n+1), n+1]} |f(x) - g(x)|$ yields the
distributional Bernstein space $\mathcal{B}(I)$ and its real-valued counterpart
$\mathcal{B}_{\mathbb{R}}(I)$.

Under standard Lean axioms, this module develops:
1. The canonical continuous linear embedding of `ℝ →ᵇ ℂ` into `𝓢'(ℝ, ℂ)` via `L^∞(ℝ)`, together
   with real lift, complex conjugation, real-part projection, and spatial translation on bounded
   continuous functions.
2. Distributional spectral support predicates `IsBandLimitedOn` and `IsRealBandLimitedOn`, the
   equivalence with classical Fourier support on Schwartz functions, spectral reflection under
   conjugation, translation invariance, pure complex exponentials, closure under bounded pointwise
   limits and summable series, and uniqueness under disjoint compact/closed spectral supports.
3. The local-uniform metric `bernsteinDist`, the metric spaces `BernsteinSpace I` and
   `RealBernsteinSpace I`, uniform Lipschitz regularity and compactness when $I$ is compact, and
   unit-shift homeomorphisms `bernsteinShift` and `realBernsteinShift`.

## Main declarations

* `BoundedContinuousFunction.toTemperedDistribution`, `BoundedContinuousFunction.ofReal`,
  `BoundedContinuousFunction.conj`, `BoundedContinuousFunction.re`,
  `BoundedContinuousFunction.translate`, `BoundedContinuousFunction.realTranslate`
* `BoundedContinuousFunction.IsBandLimitedOn`, `BoundedContinuousFunction.IsRealBandLimitedOn`,
  `BoundedContinuousFunction.schwartz_isBandLimitedOn_iff`,
  `BoundedContinuousFunction.expModulate`,
  `BoundedContinuousFunction.isBandLimitedOn_of_tendsto`,
  `BoundedContinuousFunction.IsBandLimitedOn.eq_zero_of_disjoint`
* `BoundedContinuousFunction.localSupDist`, `BoundedContinuousFunction.bernsteinDist`,
  `BoundedContinuousFunction.BernsteinSpace`, `BoundedContinuousFunction.RealBernsteinSpace`,
  `BoundedContinuousFunction.exists_lipschitzWith_bernsteinSpace`,
  `BoundedContinuousFunction.compactSpace_bernsteinSpace_of_isCompact`,
  `BoundedContinuousFunction.compactSpace_realBernsteinSpace_of_isCompact`,
  `BoundedContinuousFunction.bernsteinShift`, `BoundedContinuousFunction.realBernsteinShift`

## References

* Jianjie Zhao, *Minimal subsystems of given mean dimension in Bernstein spaces*,
  arXiv:2204.03902 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Filter Topology Complex
open scoped ENNReal NNReal ContDiff FourierTransform Pointwise RealInnerProductSpace SchwartzMap

namespace BoundedContinuousFunction

/-! ### 1. Embedding into tempered distributions and algebraic operations -/

/-- Canonical embedding of a bounded continuous function `f : ℝ →ᵇ ℂ` into the space of tempered
distributions `𝓢'(ℝ, ℂ)` via its equivalence class in `L^∞(ℝ, ℂ)`. -/
def toTemperedDistribution (f : ℝ →ᵇ ℂ) : 𝓢'(ℝ, ℂ) :=
  MeasureTheory.Lp.toTemperedDistribution ((f.memLp_top (μ := (volume : Measure ℝ))).toLp f)

theorem toTemperedDistribution_def (f : ℝ →ᵇ ℂ) :
    f.toTemperedDistribution =
      MeasureTheory.Lp.toTemperedDistribution
        ((f.memLp_top (μ := (volume : Measure ℝ))).toLp f) := by rfl

@[simp, grind =]
theorem toTemperedDistribution_apply (f : ℝ →ᵇ ℂ) (g : 𝓢(ℝ, ℂ)) :
    f.toTemperedDistribution g = ∫ x : ℝ, g x * f x := by
  rw [toTemperedDistribution_def, MeasureTheory.Lp.toTemperedDistribution_apply]
  refine integral_congr_ae ?_
  filter_upwards [(f.memLp_top (μ := (volume : Measure ℝ))).coeFn_toLp] with x hx
  rw [hx, smul_eq_mul]

@[simp]
theorem toTemperedDistribution_zero : (0 : ℝ →ᵇ ℂ).toTemperedDistribution = 0 := by ext g; simp

@[simp]
theorem toTemperedDistribution_add (f₁ f₂ : ℝ →ᵇ ℂ) :
    (f₁ + f₂).toTemperedDistribution =
      f₁.toTemperedDistribution + f₂.toTemperedDistribution := by
  have hadd : ((f₁ + f₂).memLp_top (μ := (volume : Measure ℝ))).toLp (f₁ + f₂) =
      (f₁.memLp_top (μ := (volume : Measure ℝ))).toLp f₁ +
        (f₂.memLp_top (μ := (volume : Measure ℝ))).toLp f₂ :=
    MemLp.toLp_add (f₁.memLp_top (μ := (volume : Measure ℝ)))
      (f₂.memLp_top (μ := (volume : Measure ℝ)))
  rw [toTemperedDistribution_def, toTemperedDistribution_def, toTemperedDistribution_def, hadd]
  exact (MeasureTheory.Lp.toTemperedDistributionCLM ℂ (volume : Measure ℝ) ⊤).map_add _ _

@[simp]
theorem toTemperedDistribution_neg (f : ℝ →ᵇ ℂ) :
    (-f).toTemperedDistribution = -f.toTemperedDistribution := by ext g; simp [integral_neg]

@[simp]
theorem toTemperedDistribution_sub (f₁ f₂ : ℝ →ᵇ ℂ) :
    (f₁ - f₂).toTemperedDistribution =
      f₁.toTemperedDistribution - f₂.toTemperedDistribution := by
  rw [sub_eq_add_neg, toTemperedDistribution_add, toTemperedDistribution_neg, sub_eq_add_neg]

@[simp]
theorem toTemperedDistribution_smul (c : ℂ) (f : ℝ →ᵇ ℂ) :
    (c • f).toTemperedDistribution = c • f.toTemperedDistribution := by
  have hsmul : ((c • f).memLp_top (μ := (volume : Measure ℝ))).toLp (c • f) =
      c • (f.memLp_top (μ := (volume : Measure ℝ))).toLp f :=
    MemLp.toLp_const_smul c (f.memLp_top (μ := (volume : Measure ℝ)))
  rw [toTemperedDistribution_def, toTemperedDistribution_def, hsmul]
  exact (MeasureTheory.Lp.toTemperedDistributionCLM ℂ (volume : Measure ℝ) ⊤).map_smul c _

/-- The embedding `toTemperedDistribution : (ℝ →ᵇ ℂ) → 𝓢'(ℝ, ℂ)` is injective. -/
theorem toTemperedDistribution_injective : Function.Injective toTemperedDistribution := by
  intro f₁ f₂ h
  have hker : Function.Injective
      (MeasureTheory.Lp.toTemperedDistributionCLM ℂ (volume : Measure ℝ) ⊤) :=
    LinearMap.ker_eq_bot.mp (MeasureTheory.Lp.ker_toTemperedDistributionCLM_eq_bot
      (E := ℝ) (F := ℂ) (μ := volume) (p := ⊤))
  have hlp : (f₁.memLp_top (μ := (volume : Measure ℝ))).toLp f₁ =
      (f₂.memLp_top (μ := (volume : Measure ℝ))).toLp f₂ :=
    hker (by simpa [toTemperedDistribution_def] using h)
  have hae : (f₁ : ℝ → ℂ) =ᵐ[volume] (f₂ : ℝ → ℂ) :=
    (f₁.memLp_top (μ := (volume : Measure ℝ))).coeFn_toLp.symm.trans
      (hlp ▸ (f₂.memLp_top (μ := (volume : Measure ℝ))).coeFn_toLp)
  ext x
  exact congrFun (f₁.continuous.ae_eq_iff_eq volume f₂.continuous |>.mp hae) x

@[simp]
theorem toTemperedDistribution_inj {f₁ f₂ : ℝ →ᵇ ℂ} :
    f₁.toTemperedDistribution = f₂.toTemperedDistribution ↔ f₁ = f₂ :=
  toTemperedDistribution_injective.eq_iff

@[simp]
theorem toTemperedDistribution_eq_zero {f : ℝ →ᵇ ℂ} :
    f.toTemperedDistribution = 0 ↔ f = 0 := by
  rw [← toTemperedDistribution_zero, toTemperedDistribution_inj]

/-- Embedding a Schwartz function via `ℝ →ᵇ ℂ` agrees with its direct coercion to `𝓢'(ℝ, ℂ)`. -/
@[simp]
theorem schwartz_toBoundedContinuousFunction_toTemperedDistribution (φ : 𝓢(ℝ, ℂ)) :
    φ.toBoundedContinuousFunction.toTemperedDistribution = (φ : 𝓢'(ℝ, ℂ)) := by ext g; simp

/-- Canonical lift of a real-valued bounded continuous function `f : ℝ →ᵇ ℝ` to `ℝ →ᵇ ℂ`. -/
def ofReal (f : ℝ →ᵇ ℝ) : ℝ →ᵇ ℂ := Complex.ofRealCLM.compLeftContinuousBounded ℝ f

theorem ofReal_def (f : ℝ →ᵇ ℝ) :
    ofReal f = Complex.ofRealCLM.compLeftContinuousBounded ℝ f := by rfl

@[simp, grind =]
theorem ofReal_apply (f : ℝ →ᵇ ℝ) (x : ℝ) : ofReal f x = (f x : ℂ) := by rfl

@[simp]
theorem norm_ofReal (f : ℝ →ᵇ ℝ) : ‖ofReal f‖ = ‖f‖ := by
  refine le_antisymm ?_ ?_
  · rw [norm_le (norm_nonneg f)]; intro x; simpa using norm_coe_le_norm f x
  · rw [norm_le (norm_nonneg (ofReal f))]; intro x; simpa using norm_coe_le_norm (ofReal f) x

@[simp] theorem ofReal_zero : ofReal 0 = 0 := by ext x; simp

@[simp] theorem ofReal_add (f g : ℝ →ᵇ ℝ) : ofReal (f + g) = ofReal f + ofReal g := by ext x; simp

@[simp] theorem ofReal_sub (f g : ℝ →ᵇ ℝ) : ofReal (f - g) = ofReal f - ofReal g := by ext x; simp

@[simp] theorem ofReal_neg (f : ℝ →ᵇ ℝ) : ofReal (-f) = -ofReal f := by ext x; simp

@[simp]
theorem ofReal_smul (c : ℝ) (f : ℝ →ᵇ ℝ) : ofReal (c • f) = (c : ℂ) • ofReal f := by
  ext x; simp [Complex.real_smul]

@[simp]
theorem dist_ofReal (f g : ℝ →ᵇ ℝ) : dist (ofReal f) (ofReal g) = dist f g := by
  rw [dist_eq_norm, dist_eq_norm, ← ofReal_sub, norm_ofReal]

/-- The real-to-complex lift `ofReal : (ℝ →ᵇ ℝ) → (ℝ →ᵇ ℂ)` is injective. -/
theorem ofReal_injective : Function.Injective ofReal := fun _ _ h ↦ by
  ext x; simpa using congrFun (congrArg DFunLike.coe h) x

@[simp]
theorem ofReal_inj {f g : ℝ →ᵇ ℝ} : ofReal f = ofReal g ↔ f = g := ofReal_injective.eq_iff

@[simp]
theorem ofReal_eq_zero {f : ℝ →ᵇ ℝ} : ofReal f = 0 ↔ f = 0 := by rw [← ofReal_zero, ofReal_inj]

/-- Pointwise complex conjugation on `ℝ →ᵇ ℂ`. -/
def conj (f : ℝ →ᵇ ℂ) : ℝ →ᵇ ℂ :=
  Complex.conjCLE.toContinuousLinearMap.compLeftContinuousBounded ℝ f

theorem conj_def (f : ℝ →ᵇ ℂ) :
    f.conj = Complex.conjCLE.toContinuousLinearMap.compLeftContinuousBounded ℝ f := by rfl

@[simp, grind =]
theorem conj_apply (f : ℝ →ᵇ ℂ) (x : ℝ) : f.conj x = starRingEnd ℂ (f x) := by rfl

@[simp]
theorem norm_conj (f : ℝ →ᵇ ℂ) : ‖f.conj‖ = ‖f‖ := by
  refine le_antisymm ?_ ?_
  · rw [norm_le (norm_nonneg f)]; intro x; simpa using norm_coe_le_norm f x
  · rw [norm_le (norm_nonneg f.conj)]; intro x; simpa using norm_coe_le_norm f.conj x

@[simp] theorem conj_conj (f : ℝ →ᵇ ℂ) : f.conj.conj = f := by ext x; simp

@[simp] theorem conj_zero : (0 : ℝ →ᵇ ℂ).conj = 0 := by ext x; simp

@[simp] theorem conj_add (f g : ℝ →ᵇ ℂ) : (f + g).conj = f.conj + g.conj := by ext x; simp

@[simp] theorem conj_sub (f g : ℝ →ᵇ ℂ) : (f - g).conj = f.conj - g.conj := by ext x; simp

@[simp] theorem conj_neg (f : ℝ →ᵇ ℂ) : (-f).conj = -f.conj := by ext x; simp

@[simp]
theorem conj_smul (c : ℂ) (f : ℝ →ᵇ ℂ) : (c • f).conj = starRingEnd ℂ c • f.conj := by ext x; simp

@[simp] theorem conj_ofReal (f : ℝ →ᵇ ℝ) : (ofReal f).conj = ofReal f := by ext x; simp

/-- Pointwise real-part projection from `ℝ →ᵇ ℂ` to `ℝ →ᵇ ℝ`. -/
def re (f : ℝ →ᵇ ℂ) : ℝ →ᵇ ℝ := Complex.reCLM.compLeftContinuousBounded ℝ f

theorem re_def (f : ℝ →ᵇ ℂ) : f.re = Complex.reCLM.compLeftContinuousBounded ℝ f := by rfl

@[simp, grind =]
theorem re_apply (f : ℝ →ᵇ ℂ) (x : ℝ) : f.re x = (f x).re := by rfl

/-- Decomposition of the real part in `ℝ →ᵇ ℂ` as `(1 / 2) • (f + f.conj)`. -/
theorem ofReal_re_eq_half_add_conj (f : ℝ →ᵇ ℂ) :
    ofReal f.re = (1 / 2 : ℂ) • (f + f.conj) := by
  ext x; apply Complex.ext <;> simp; ring

/-- The uniform norm of the real part is bounded by the uniform norm of `f`. -/
theorem norm_re_le (f : ℝ →ᵇ ℂ) : ‖f.re‖ ≤ ‖f‖ := by
  rw [norm_le (norm_nonneg f)]; intro x; rw [re_apply, Real.norm_eq_abs]
  exact (Complex.abs_re_le_norm (f x)).trans (norm_coe_le_norm f x)

@[simp] theorem re_ofReal (f : ℝ →ᵇ ℝ) : (ofReal f).re = f := by ext x; simp

@[simp] theorem re_zero : (0 : ℝ →ᵇ ℂ).re = 0 := by ext x; simp

@[simp] theorem re_add (f g : ℝ →ᵇ ℂ) : (f + g).re = f.re + g.re := by ext x; simp

@[simp] theorem re_sub (f g : ℝ →ᵇ ℂ) : (f - g).re = f.re - g.re := by ext x; simp

@[simp] theorem re_neg (f : ℝ →ᵇ ℂ) : (-f).re = -f.re := by ext x; simp

@[simp] theorem re_smul (c : ℝ) (f : ℝ →ᵇ ℂ) : (c • f).re = c • f.re := by ext x; simp

/-- Spatial translation `(translate τ f) x = f (x + τ)` on `ℝ →ᵇ ℂ`. -/
def translate (τ : ℝ) (f : ℝ →ᵇ ℂ) : ℝ →ᵇ ℂ :=
  f.compContinuous ⟨fun x : ℝ ↦ x + τ, by fun_prop⟩

theorem translate_def (τ : ℝ) (f : ℝ →ᵇ ℂ) :
    f.translate τ = f.compContinuous ⟨fun x : ℝ ↦ x + τ, by fun_prop⟩ := by rfl

@[simp, grind =]
theorem translate_apply (τ : ℝ) (f : ℝ →ᵇ ℂ) (x : ℝ) : f.translate τ x = f (x + τ) := by rfl

@[simp]
theorem norm_translate (τ : ℝ) (f : ℝ →ᵇ ℂ) : ‖f.translate τ‖ = ‖f‖ := by
  refine le_antisymm ?_ ?_
  · rw [norm_le (norm_nonneg f)]; intro x; exact norm_coe_le_norm f (x + τ)
  · rw [norm_le (norm_nonneg (f.translate τ))]
    intro x; simpa using norm_coe_le_norm (f.translate τ) (x - τ)

@[simp] theorem translate_zero (f : ℝ →ᵇ ℂ) : f.translate 0 = f := by ext x; simp

/-- Additivity of spatial translation on `ℝ →ᵇ ℂ`. -/
theorem translate_add (τ₁ τ₂ : ℝ) (f : ℝ →ᵇ ℂ) :
    (f.translate τ₁).translate τ₂ = f.translate (τ₁ + τ₂) := by
  ext x; simp [add_assoc, add_comm τ₁ τ₂]

/-- Spatial translation `(realTranslate τ f) x = f (x + τ)` on `ℝ →ᵇ ℝ`. -/
def realTranslate (τ : ℝ) (f : ℝ →ᵇ ℝ) : ℝ →ᵇ ℝ :=
  f.compContinuous ⟨fun x : ℝ ↦ x + τ, by fun_prop⟩

theorem realTranslate_def (τ : ℝ) (f : ℝ →ᵇ ℝ) :
    f.realTranslate τ = f.compContinuous ⟨fun x : ℝ ↦ x + τ, by fun_prop⟩ := by rfl

@[simp, grind =]
theorem realTranslate_apply (τ : ℝ) (f : ℝ →ᵇ ℝ) (x : ℝ) : f.realTranslate τ x = f (x + τ) := by
  rfl

@[simp]
theorem ofReal_realTranslate (τ : ℝ) (f : ℝ →ᵇ ℝ) :
    ofReal (f.realTranslate τ) = (ofReal f).translate τ := by ext x; simp

@[simp]
theorem norm_realTranslate (τ : ℝ) (f : ℝ →ᵇ ℝ) : ‖f.realTranslate τ‖ = ‖f‖ := by
  rw [← norm_ofReal, ← norm_ofReal f, ofReal_realTranslate, norm_translate]

@[simp] theorem realTranslate_zero (f : ℝ →ᵇ ℝ) : f.realTranslate 0 = f := by ext x; simp

/-- Additivity of spatial translation on `ℝ →ᵇ ℝ`. -/
theorem realTranslate_add (τ₁ τ₂ : ℝ) (f : ℝ →ᵇ ℝ) :
    (f.realTranslate τ₁).realTranslate τ₂ = f.realTranslate (τ₁ + τ₂) := by
  ext x; simp [add_assoc, add_comm τ₁ τ₂]

/-! ### 2. Distributional band-limited functions -/

/-- A bounded continuous function `f : ℝ →ᵇ ℂ` is distributionally band-limited to `I ⊆ ℝ` if its
distributional Fourier transform `𝓕 f.toTemperedDistribution` vanishes on every Schwartz test
function whose topological support is disjoint from `I`. -/
def IsBandLimitedOn (I : Set ℝ) (f : ℝ →ᵇ ℂ) : Prop :=
  ∀ g : 𝓢(ℝ, ℂ), Disjoint (tsupport (g : ℝ → ℂ)) I → (𝓕 f.toTemperedDistribution) g = 0

theorem isBandLimitedOn_def (I : Set ℝ) (f : ℝ →ᵇ ℂ) :
    f.IsBandLimitedOn I =
      (∀ g : 𝓢(ℝ, ℂ), Disjoint (tsupport (g : ℝ → ℂ)) I → (𝓕 f.toTemperedDistribution) g = 0) := by
  rfl

@[simp, grind =]
theorem isBandLimitedOn_iff {I : Set ℝ} {f : ℝ →ᵇ ℂ} :
    f.IsBandLimitedOn I ↔
      ∀ g : 𝓢(ℝ, ℂ), Disjoint (tsupport (g : ℝ → ℂ)) I → (𝓕 f.toTemperedDistribution) g = 0 := by
  rfl

/-- A real-valued bounded continuous function `f : ℝ →ᵇ ℝ` is distributionally band-limited to
`I ⊆ ℝ` if its complexification `ofReal f` is distributionally band-limited to `I`. -/
def IsRealBandLimitedOn (I : Set ℝ) (f : ℝ →ᵇ ℝ) : Prop := (ofReal f).IsBandLimitedOn I

theorem isRealBandLimitedOn_def (I : Set ℝ) (f : ℝ →ᵇ ℝ) :
    f.IsRealBandLimitedOn I = (ofReal f).IsBandLimitedOn I := by rfl

@[simp, grind =]
theorem isRealBandLimitedOn_iff {I : Set ℝ} {f : ℝ →ᵇ ℝ} :
    f.IsRealBandLimitedOn I ↔ (ofReal f).IsBandLimitedOn I := by rfl

/-- Zero is distributionally band-limited to any set `I`. -/
theorem isBandLimitedOn_zero (I : Set ℝ) : (0 : ℝ →ᵇ ℂ).IsBandLimitedOn I := by intro g _; simp

/-- Distributional band-limitation is closed under addition. -/
theorem IsBandLimitedOn.add {I : Set ℝ} {f₁ f₂ : ℝ →ᵇ ℂ}
    (hf₁ : f₁.IsBandLimitedOn I) (hf₂ : f₂.IsBandLimitedOn I) :
    (f₁ + f₂).IsBandLimitedOn I := by
  rw [isBandLimitedOn_iff] at hf₁ hf₂ ⊢
  intro g hdj; rw [toTemperedDistribution_add, FourierAdd.fourier_add]; simp [hf₁ g hdj, hf₂ g hdj]

/-- Distributional band-limitation is closed under negation. -/
theorem IsBandLimitedOn.neg {I : Set ℝ} {f : ℝ →ᵇ ℂ} (hf : f.IsBandLimitedOn I) :
    (-f).IsBandLimitedOn I := by
  rw [isBandLimitedOn_iff] at hf ⊢
  intro g hdj; rw [toTemperedDistribution_neg, FourierTransform.fourier_neg]; simp [hf g hdj]

/-- Distributional band-limitation is closed under subtraction. -/
theorem IsBandLimitedOn.sub {I : Set ℝ} {f₁ f₂ : ℝ →ᵇ ℂ}
    (hf₁ : f₁.IsBandLimitedOn I) (hf₂ : f₂.IsBandLimitedOn I) :
    (f₁ - f₂).IsBandLimitedOn I := by rw [sub_eq_add_neg]; exact hf₁.add hf₂.neg

/-- Distributional band-limitation is closed under complex scalar multiplication. -/
theorem IsBandLimitedOn.smul {I : Set ℝ} (c : ℂ) {f : ℝ →ᵇ ℂ} (hf : f.IsBandLimitedOn I) :
    (c • f).IsBandLimitedOn I := by
  rw [isBandLimitedOn_iff] at hf ⊢
  intro g hdj; rw [toTemperedDistribution_smul, FourierSMul.fourier_smul]; simp [hf g hdj]

/-- Monotonicity of distributional band-limitation in the spectral support set. -/
theorem IsBandLimitedOn.mono {I J : Set ℝ} (hIJ : I ⊆ J) {f : ℝ →ᵇ ℂ}
    (hf : f.IsBandLimitedOn I) : f.IsBandLimitedOn J := by
  rw [isBandLimitedOn_iff] at hf ⊢; exact fun g hdj ↦ hf g (hdj.mono_right hIJ)

/-- Real zero is distributionally band-limited to any set `I`. -/
theorem isRealBandLimitedOn_zero (I : Set ℝ) : (0 : ℝ →ᵇ ℝ).IsRealBandLimitedOn I := by
  rw [isRealBandLimitedOn_iff, ofReal_zero]; exact isBandLimitedOn_zero I

/-- Real distributional band-limitation is closed under addition. -/
theorem IsRealBandLimitedOn.add {I : Set ℝ} {f₁ f₂ : ℝ →ᵇ ℝ}
    (hf₁ : f₁.IsRealBandLimitedOn I) (hf₂ : f₂.IsRealBandLimitedOn I) :
    (f₁ + f₂).IsRealBandLimitedOn I := by
  rw [isRealBandLimitedOn_iff, ofReal_add]; exact IsBandLimitedOn.add hf₁ hf₂

/-- Real distributional band-limitation is closed under negation. -/
theorem IsRealBandLimitedOn.neg {I : Set ℝ} {f : ℝ →ᵇ ℝ} (hf : f.IsRealBandLimitedOn I) :
    (-f).IsRealBandLimitedOn I := by
  rw [isRealBandLimitedOn_iff, ofReal_neg]; exact IsBandLimitedOn.neg hf

/-- Real distributional band-limitation is closed under subtraction. -/
theorem IsRealBandLimitedOn.sub {I : Set ℝ} {f₁ f₂ : ℝ →ᵇ ℝ}
    (hf₁ : f₁.IsRealBandLimitedOn I) (hf₂ : f₂.IsRealBandLimitedOn I) :
    (f₁ - f₂).IsRealBandLimitedOn I := by
  rw [isRealBandLimitedOn_iff, ofReal_sub]; exact IsBandLimitedOn.sub hf₁ hf₂

/-- Real distributional band-limitation is closed under real scalar multiplication. -/
theorem IsRealBandLimitedOn.smul {I : Set ℝ} (c : ℝ) {f : ℝ →ᵇ ℝ}
    (hf : f.IsRealBandLimitedOn I) : (c • f).IsRealBandLimitedOn I := by
  rw [isRealBandLimitedOn_iff, ofReal_smul]; exact IsBandLimitedOn.smul (c : ℂ) hf

/-- Monotonicity of real distributional band-limitation in the spectral support set. -/
theorem IsRealBandLimitedOn.mono {I J : Set ℝ} (hIJ : I ⊆ J) {f : ℝ →ᵇ ℝ}
    (hf : f.IsRealBandLimitedOn I) : f.IsRealBandLimitedOn J :=
  IsBandLimitedOn.mono hIJ hf

private theorem integrable_schwartz_mul (g : 𝓢(ℝ, ℂ)) (f : ℝ →ᵇ ℂ) :
    Integrable (fun x : ℝ ↦ g x * f x) volume :=
  (g.integrable.norm.mul_const ‖f‖).mono' (by fun_prop) (Filter.Eventually.of_forall fun x ↦ by
    change ‖g x * f x‖ ≤ ‖g x‖ * ‖f‖; rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_coe_le_norm f x) (norm_nonneg (g x)))

private def schwartzRealCutoff {ψ₀ : ℝ → ℝ}
    (hψ₀_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ₀) (hψ₀_cpt : HasCompactSupport ψ₀) : 𝓢(ℝ, ℂ) :=
  (hψ₀_cpt.comp_left Complex.ofRealCLM.map_zero).toSchwartzMap
    (by simpa using (Complex.ofRealCLM.contDiff (n := (⊤ : ℕ∞))).comp hψ₀_smooth)

/-- For a closed set `I ⊆ ℝ` and a Schwartz function `φ : 𝓢(ℝ, ℂ)`, distributional
band-limitation of `φ.toBoundedContinuousFunction` on `I` is equivalent to classical spectral
support `tsupport ((𝓕 φ : 𝓢(ℝ, ℂ)) : ℝ → ℂ) ⊆ I`. -/
theorem schwartz_isBandLimitedOn_iff {I : Set ℝ} (hI : IsClosed I) (φ : 𝓢(ℝ, ℂ)) :
    φ.toBoundedContinuousFunction.IsBandLimitedOn I ↔
      tsupport ((𝓕 φ : 𝓢(ℝ, ℂ)) : ℝ → ℂ) ⊆ I := by
  constructor
  · intro h
    rw [isBandLimitedOn_iff] at h
    refine closure_minimal ?_ hI
    intro x₀ hx₀
    by_contra hxI
    have hne : (𝓕 φ : 𝓢(ℝ, ℂ)) x₀ ≠ 0 := Function.mem_support.mp hx₀
    set w₀ : ℂ := starRingEnd ℂ ((𝓕 φ : 𝓢(ℝ, ℂ)) x₀)
    have hw₀_pos : 0 < ((𝓕 φ : 𝓢(ℝ, ℂ)) x₀ * w₀).re := by
      have hre : ((𝓕 φ : 𝓢(ℝ, ℂ)) x₀ * w₀).re =
          ((𝓕 φ : 𝓢(ℝ, ℂ)) x₀).re ^ 2 + ((𝓕 φ : 𝓢(ℝ, ℂ)) x₀).im ^ 2 := by simp [w₀, sq]
      rw [hre]
      have hnorm : ((𝓕 φ : 𝓢(ℝ, ℂ)) x₀).re ≠ 0 ∨ ((𝓕 φ : 𝓢(ℝ, ℂ)) x₀).im ≠ 0 := by
        by_contra hboth; push Not at hboth; exact hne (Complex.ext hboth.1 hboth.2)
      rcases hnorm with h1 | h2 <;> positivity
    let V : Set ℝ := Iᶜ ∩ {x : ℝ | 0 < ((𝓕 φ : 𝓢(ℝ, ℂ)) x * w₀).re}
    have hV_open : IsOpen V :=
      hI.isOpen_compl.inter (isOpen_lt continuous_const (by fun_prop))
    obtain ⟨χ, hχ_supp, hχ_cpt, hχ_smooth, hχ_range, hχ_x₀⟩ :=
      exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞)) (hV_open.mem_nhds ⟨hxI, hw₀_pos⟩)
    let g : 𝓢(ℝ, ℂ) := w₀ • schwartzRealCutoff hχ_smooth hχ_cpt
    have hg_apply : ∀ x : ℝ, g x = w₀ * (χ x : ℂ) := fun _ ↦ rfl
    have hts : tsupport (g : ℝ → ℂ) ⊆ Iᶜ := by
      refine (closure_minimal ?_ (isClosed_tsupport χ)).trans (hχ_supp.trans Set.inter_subset_left)
      intro x hx; exact subset_tsupport χ fun h0 ↦ hx (by simp [hg_apply, h0])
    have hg0 : (𝓕 φ.toBoundedContinuousFunction.toTemperedDistribution) g = 0 :=
      h g (Disjoint.mono_left hts disjoint_compl_left)
    rw [schwartz_toBoundedContinuousFunction_toTemperedDistribution,
      TemperedDistribution.fourier_toTemperedDistributionCLM_eq, SchwartzMap.coe_apply] at hg0
    have hg0' : (∫ x : ℝ, g x * (𝓕 φ : 𝓢(ℝ, ℂ)) x) = 0 := by simpa [smul_eq_mul] using hg0
    have hint_prod : Integrable (fun x : ℝ ↦ g x * (𝓕 φ : 𝓢(ℝ, ℂ)) x) volume :=
      integrable_schwartz_mul g (𝓕 φ : 𝓢(ℝ, ℂ)).toBoundedContinuousFunction
    have hre_int : ∫ x : ℝ, (g x * (𝓕 φ : 𝓢(ℝ, ℂ)) x).re = 0 := by
      have h1 := congrArg (⇑Complex.reCLM) hg0'
      rw [← Complex.reCLM.integral_comp_comm hint_prod] at h1; simpa using h1
    let P : ℝ → ℝ := fun x ↦ (g x * (𝓕 φ : 𝓢(ℝ, ℂ)) x).re
    have hP_eq : ∀ x : ℝ, P x = χ x * ((𝓕 φ : 𝓢(ℝ, ℂ)) x * w₀).re := fun x ↦ by
      change (g x * (𝓕 φ : 𝓢(ℝ, ℂ)) x).re = χ x * ((𝓕 φ : 𝓢(ℝ, ℂ)) x * w₀).re
      have hmul : w₀ * (χ x : ℂ) * (𝓕 φ : 𝓢(ℝ, ℂ)) x =
          (χ x : ℂ) * ((𝓕 φ : 𝓢(ℝ, ℂ)) x * w₀) := by ring
      rw [hg_apply, hmul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hP_nonneg : ∀ x : ℝ, 0 ≤ P x := fun x ↦ by
      rw [hP_eq x]
      by_cases hx_supp : x ∈ Function.support χ
      · exact mul_nonneg (hχ_range (Set.mem_range_self x)).1
          (hχ_supp (subset_tsupport χ hx_supp)).2.le
      · simp only [Function.mem_support, not_not] at hx_supp; simp [hx_supp]
    have hP_ae_zero : P =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall hP_nonneg)
        (Complex.reCLM.integrable_comp hint_prod)).mp hre_int
    have hP_zero : P x₀ = 0 :=
      congrFun ((by fun_prop : Continuous P).ae_eq_iff_eq volume continuous_zero |>.mp hP_ae_zero)
        x₀
    rw [hP_eq x₀, hχ_x₀, one_mul] at hP_zero
    exact hw₀_pos.ne' hP_zero
  · intro hsub
    rw [isBandLimitedOn_iff]; intro g hdj
    rw [schwartz_toBoundedContinuousFunction_toTemperedDistribution,
      TemperedDistribution.fourier_toTemperedDistributionCLM_eq, SchwartzMap.coe_apply]
    have hzero : ∀ x : ℝ, g x * (𝓕 φ : 𝓢(ℝ, ℂ)) x = 0 := fun x ↦ by
      by_cases hx : x ∈ tsupport (g : ℝ → ℂ)
      · rw [image_eq_zero_of_notMem_tsupport (Set.disjoint_left.mp (hdj.mono_right hsub) hx),
          mul_zero]
      · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
    simp [smul_eq_mul, hzero]

/-- Complex conjugation reflects the distributional spectral support: if `f` is band-limited to
`I`, then `f.conj` is band-limited to `-I`. -/
theorem IsBandLimitedOn.conj {I : Set ℝ} {f : ℝ →ᵇ ℂ} (hf : f.IsBandLimitedOn I) :
    f.conj.IsBandLimitedOn (-I) := by
  rw [isBandLimitedOn_iff] at hf ⊢
  intro g hdj; rw [TemperedDistribution.fourier_apply, toTemperedDistribution_apply]
  let negCLE : ℝ ≃L[ℝ] ℝ := (LinearIsometryEquiv.neg ℝ (E := ℝ)).toContinuousLinearEquiv
  let gRefl : 𝓢(ℝ, ℂ) :=
    SchwartzMap.postcompCLM Complex.conjCLE.toContinuousLinearMap
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ negCLE g)
  have hgRefl_apply : ∀ ξ : ℝ, gRefl ξ = starRingEnd ℂ (g (-ξ)) := fun ξ ↦ by
    simp [gRefl, negCLE, SchwartzMap.compCLMOfContinuousLinearEquiv_apply]
  have hts : tsupport (gRefl : ℝ → ℂ) ⊆ -(tsupport (g : ℝ → ℂ)) := by
    refine closure_minimal ?_ (isClosed_tsupport (g : ℝ → ℂ)).neg
    intro ξ hξ; rw [Set.mem_neg]
    exact subset_tsupport (g : ℝ → ℂ) fun hg0 ↦ hξ (by simp [hgRefl_apply, hg0])
  have hdj' : Disjoint (tsupport (gRefl : ℝ → ℂ)) I :=
    Set.disjoint_left.mpr fun ξ hξ1 hξI ↦
      Set.disjoint_left.mp hdj (Set.mem_neg.mp (hts hξ1)) (Set.mem_neg.mpr (by simpa))
  have hfourier_conj : ∀ x : ℝ, starRingEnd ℂ ((𝓕 g) x) = (𝓕 gRefl) x := fun x ↦ by
    rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe,
      Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul]
    simp only [smul_eq_mul]; rw [← integral_conj]
    rw [← MeasureTheory.integral_neg_eq_self
      (fun v : ℝ ↦ Complex.exp (↑(-2 * Real.pi * v * x) * Complex.I) * gRefl v) volume]
    congr 1 with v
    rw [hgRefl_apply (-v), neg_neg, map_mul, ← Complex.exp_conj]
    congr 2; apply Complex.ext <;> simp
  have hkey : (𝓕 f.toTemperedDistribution) gRefl = 0 := hf gRefl hdj'
  rw [TemperedDistribution.fourier_apply, toTemperedDistribution_apply] at hkey
  have hconj_int :
      starRingEnd ℂ (∫ x : ℝ, (𝓕 g) x * f.conj x) = ∫ x : ℝ, (𝓕 gRefl) x * f x := by
    rw [← integral_conj]; congr 1 with x
    rw [conj_apply, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, hfourier_conj]
  exact (RingHom.injective (starRingEnd ℂ)) (by simpa [hkey] using hconj_int)

/-- Spatial translation preserves distributional spectral support. -/
theorem IsBandLimitedOn.translate {I : Set ℝ} {f : ℝ →ᵇ ℂ} (hf : f.IsBandLimitedOn I) (τ : ℝ) :
    (f.translate τ).IsBandLimitedOn I := by
  rw [isBandLimitedOn_iff] at hf ⊢
  intro g hdj; rw [TemperedDistribution.fourier_apply, toTemperedDistribution_apply]
  let modLin : ℝ →L[ℝ] ℝ := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (2 * Real.pi * τ)
  let modFn : ℝ → ℂ := (fun u : ℝ ↦ Complex.exp (u * Complex.I)) ∘ modLin
  have hmod_temp : modFn.HasTemperateGrowth :=
    Complex.hasTemperateGrowth_exp_mul_I.comp modLin.hasTemperateGrowth
  let gMod : 𝓢(ℝ, ℂ) := SchwartzMap.smulLeftCLM ℂ modFn g
  have hts : tsupport (gMod : ℝ → ℂ) ⊆ tsupport (g : ℝ → ℂ) := by
    refine closure_minimal ?_ (isClosed_tsupport (g : ℝ → ℂ))
    intro ξ hξ; exact subset_tsupport (g : ℝ → ℂ) fun hg0 ↦ hξ (by simp [gMod, hmod_temp, hg0])
  have hfourier_shift : ∀ y : ℝ, (𝓕 g) (y - τ) = (𝓕 gMod) y := fun y ↦ by
    rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe,
      Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul]
    congr 1 with ξ
    simp only [gMod, SchwartzMap.smulLeftCLM_apply_apply hmod_temp, modFn, modLin,
      Function.comp_apply, ContinuousLinearMap.smulRight_apply, one_apply_eq_self,
      smul_eq_mul, ← mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  have h1 : ∫ x : ℝ, (𝓕 g) x * f.translate τ x = ∫ y : ℝ, (𝓕 gMod) y * f y := by
    calc
      ∫ x : ℝ, (𝓕 g) x * f.translate τ x =
          ∫ x : ℝ, (fun y : ℝ ↦ (𝓕 g) (y - τ) * f y) (x + τ) := by
        congr 1 with x; simp [translate_apply]
      _ = ∫ y : ℝ, (𝓕 g) (y - τ) * f y :=
        MeasureTheory.integral_add_right_eq_self
          (fun y : ℝ ↦ (𝓕 g) (y - τ) * f y) τ (μ := volume)
      _ = ∫ y : ℝ, (𝓕 gMod) y * f y := by congr 1 with y; rw [hfourier_shift]
  rw [h1]
  have hkey := hf gMod (hdj.mono_left hts)
  rwa [TemperedDistribution.fourier_apply, toTemperedDistribution_apply] at hkey

/-- Spatial translation preserves real distributional spectral support. -/
theorem IsRealBandLimitedOn.realTranslate {I : Set ℝ} {f : ℝ →ᵇ ℝ}
    (hf : f.IsRealBandLimitedOn I) (τ : ℝ) : (f.realTranslate τ).IsRealBandLimitedOn I := by
  rw [isRealBandLimitedOn_iff, ofReal_realTranslate]; exact IsBandLimitedOn.translate hf τ

private theorem norm_exp_two_pi_I (c τ x : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * c * (x + τ))‖ = 1 := by
  have hrew : 2 * (Real.pi : ℂ) * Complex.I * (c : ℂ) * ((x : ℂ) + (τ : ℂ)) =
      ((2 * Real.pi * c * (x + τ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [hrew, Complex.norm_exp_ofReal_mul_I]

/-- Pure complex exponential `x ↦ exp(2π i c (x + τ))` as an element of `ℝ →ᵇ ℂ`. -/
def expModulate (c τ : ℝ) : ℝ →ᵇ ℂ :=
  ofNormedAddCommGroup (fun x : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * c * (x + τ)))
    (by fun_prop) 1 (fun x ↦ by
      have h : 2 * (Real.pi : ℂ) * Complex.I * (c : ℂ) * ((x : ℂ) + (τ : ℂ)) =
          ((2 * Real.pi * c * (x + τ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [h, Complex.norm_exp_ofReal_mul_I])

theorem expModulate_def (c τ : ℝ) :
    expModulate c τ =
      ofNormedAddCommGroup (fun x : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * c * (x + τ)))
        (by fun_prop) 1 (fun x ↦ by
          have h : 2 * (Real.pi : ℂ) * Complex.I * (c : ℂ) * ((x : ℂ) + (τ : ℂ)) =
              ((2 * Real.pi * c * (x + τ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
          rw [h, Complex.norm_exp_ofReal_mul_I]) := by rfl

@[simp, grind =]
theorem expModulate_apply (c τ x : ℝ) :
    expModulate c τ x = Complex.exp (2 * Real.pi * Complex.I * c * (x + τ)) := by rfl

/-- Every pure complex exponential has uniform norm at most `1` (in fact equal to `1`). -/
theorem norm_expModulate_le_one (c τ : ℝ) : ‖expModulate c τ‖ ≤ 1 :=
  (norm_le zero_le_one).mpr fun x ↦ (norm_exp_two_pi_I c τ x).le

@[simp]
theorem norm_expModulate (c τ : ℝ) : ‖expModulate c τ‖ = 1 := by
  refine le_antisymm (norm_expModulate_le_one c τ) ?_
  have h0 := norm_coe_le_norm (expModulate c τ) 0
  rwa [expModulate_apply, norm_exp_two_pi_I] at h0

@[simp]
theorem expModulate_translate (c τ σ : ℝ) :
    (expModulate c τ).translate σ = expModulate c (τ + σ) := by
  ext x; simp only [translate_apply, expModulate_apply]; congr 1; push_cast; ring

/-- A pure complex exponential of frequency `c ∈ I` is distributionally band-limited to `I`. -/
theorem isBandLimitedOn_expModulate {I : Set ℝ} {c : ℝ} (hc : c ∈ I) (τ : ℝ) :
    (expModulate c τ).IsBandLimitedOn I := by
  rw [isBandLimitedOn_iff]; intro g hdj
  rw [TemperedDistribution.fourier_apply, toTemperedDistribution_apply]
  have hcalc : (∫ x : ℝ, (𝓕 g) x * expModulate c τ x) =
      Complex.exp (2 * Real.pi * Complex.I * c * τ) * (𝓕⁻ (𝓕 g)) c := by
    rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq', ← integral_const_mul]
    congr 1 with x; rw [expModulate_apply, smul_eq_mul]
    have hsplit : 2 * (Real.pi : ℂ) * Complex.I * (c : ℂ) * ((x : ℂ) + (τ : ℂ)) =
        2 * (Real.pi : ℂ) * Complex.I * (c : ℂ) * (τ : ℂ) +
          ((2 * Real.pi * ⟪x, c⟫ : ℝ) : ℂ) * Complex.I := by
      simp only [inner, star_trivial, RCLike.re_to_real]; push_cast; ring
    rw [hsplit, Complex.exp_add]; ring
  rw [hcalc, FourierPair.fourierInv_fourier_eq g,
    image_eq_zero_of_notMem_tsupport (fun hmem ↦ Set.disjoint_left.mp hdj hmem hc), mul_zero]

/-- Distributional band-limitation is closed under pointwise limits of uniformly norm-bounded
sequences in `ℝ →ᵇ ℂ`. -/
theorem isBandLimitedOn_of_tendsto {I : Set ℝ} {F : ℕ → ℝ →ᵇ ℂ} {f : ℝ →ᵇ ℂ} {M : ℝ}
    (hnorm : ∀ n, ‖F n‖ ≤ M) (hbl : ∀ n, (F n).IsBandLimitedOn I)
    (htend : ∀ x, Filter.Tendsto (fun n ↦ F n x) Filter.atTop (𝓝 (f x))) :
    f.IsBandLimitedOn I := by
  rw [isBandLimitedOn_iff]; intro g hdj
  rw [TemperedDistribution.fourier_apply, toTemperedDistribution_apply]
  have hlim : Filter.Tendsto (fun n ↦ ∫ x : ℝ, (𝓕 g) x * F n x) Filter.atTop
      (𝓝 (∫ x : ℝ, (𝓕 g) x * f x)) := by
    refine tendsto_integral_of_dominated_convergence (fun x : ℝ ↦ ‖(𝓕 g) x‖ * M)
      (fun n ↦ (by fun_prop : Continuous fun x : ℝ ↦ (𝓕 g) x * F n x).aestronglyMeasurable)
      ((𝓕 g).integrable.norm.mul_const M)
      (fun n ↦ Filter.Eventually.of_forall fun x ↦ ?_)
      (Filter.Eventually.of_forall fun x ↦ (htend x).const_mul ((𝓕 g) x))
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left ((norm_coe_le_norm (F n) x).trans (hnorm n)) (norm_nonneg _)
  have hzero : ∀ n, (∫ x : ℝ, (𝓕 g) x * F n x) = 0 := fun n ↦ by
    have hn := (isBandLimitedOn_iff.mp (hbl n)) g hdj
    simpa [TemperedDistribution.fourier_apply, toTemperedDistribution_apply] using hn
  exact tendsto_nhds_unique hlim (by simp [hzero])

/-- Real distributional band-limitation is closed under pointwise limits of uniformly
norm-bounded sequences in `ℝ →ᵇ ℝ`. -/
theorem isRealBandLimitedOn_of_tendsto {I : Set ℝ} {F : ℕ → ℝ →ᵇ ℝ} {f : ℝ →ᵇ ℝ} {M : ℝ}
    (hnorm : ∀ n, ‖F n‖ ≤ M) (hbl : ∀ n, (F n).IsRealBandLimitedOn I)
    (htend : ∀ x, Filter.Tendsto (fun n ↦ F n x) Filter.atTop (𝓝 (f x))) :
    f.IsRealBandLimitedOn I :=
  isBandLimitedOn_of_tendsto (F := fun n ↦ ofReal (F n)) (M := M)
    (fun n ↦ by simpa using hnorm n) hbl fun x ↦
      Complex.continuous_ofReal.continuousAt.tendsto.comp (htend x)

/-- Finite sums of `I`-band-limited bounded continuous functions are `I`-band-limited. -/
theorem isBandLimitedOn_sum {ι : Type*} {I : Set ℝ} (s : Finset ι) {φ : ι → ℝ →ᵇ ℂ}
    (hbl : ∀ i ∈ s, (φ i).IsBandLimitedOn I) :
    (∑ i ∈ s, φ i).IsBandLimitedOn I := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (hbl a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hbl i (Finset.mem_insert_of_mem hi))

/-- Infinite uniformly summable series of `I`-band-limited functions in `ℝ →ᵇ ℂ` remain
`I`-band-limited. -/
theorem isBandLimitedOn_tsum {ι : Type*} {I : Set ℝ} {φ : ι → ℝ →ᵇ ℂ}
    (hsum : Summable φ) (hbl : ∀ i, (φ i).IsBandLimitedOn I) :
    (∑' i, φ i).IsBandLimitedOn I := by
  rw [isBandLimitedOn_iff]; intro g hdj
  rw [TemperedDistribution.fourier_apply, toTemperedDistribution_apply]
  let L : (ℝ →ᵇ ℂ) →L[ℂ] ℂ :=
    LinearMap.mkContinuous
      { toFun := fun h ↦ ∫ x : ℝ, (𝓕 g) x * h x
        map_add' := fun h₁ h₂ ↦ by
          simpa [mul_add] using
            integral_add (integrable_schwartz_mul (𝓕 g) h₁) (integrable_schwartz_mul (𝓕 g) h₂)
        map_smul' := fun c h ↦ by
          simp only [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
          congr 1 with x; change (𝓕 g) x * (c * h x) = c * ((𝓕 g) x * h x); ring }
      (∫ x : ℝ, ‖(𝓕 g) x‖) fun h ↦ by
        calc
          ‖∫ x : ℝ, (𝓕 g) x * h x‖ ≤ ∫ x : ℝ, ‖(𝓕 g) x * h x‖ := norm_integral_le_integral_norm _
          _ ≤ ∫ x : ℝ, ‖(𝓕 g) x‖ * ‖h‖ :=
            integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
              ((𝓕 g).integrable.norm.mul_const ‖h‖) (Filter.Eventually.of_forall fun x ↦ by
                change ‖(𝓕 g) x * h x‖ ≤ ‖(𝓕 g) x‖ * ‖h‖; rw [norm_mul]
                exact mul_le_mul_of_nonneg_left (norm_coe_le_norm h x) (norm_nonneg _))
          _ = (∫ x : ℝ, ‖(𝓕 g) x‖) * ‖h‖ := integral_mul_const _ _
  have hhas : HasSum (fun i ↦ L (φ i)) (L (∑' i, φ i)) := L.hasSum hsum.hasSum
  have hterm : ∀ i, L (φ i) = 0 := fun i ↦ by
    have hi := (isBandLimitedOn_iff.mp (hbl i)) g hdj
    simpa [L, TemperedDistribution.fourier_apply, toTemperedDistribution_apply] using hi
  simpa [L, hterm] using hhas.tsum_eq.symm

/-- If `f : ℝ →ᵇ ℂ` is distributionally band-limited both to a compact set `I` and to a disjoint
closed set `J`, then `f = 0`. -/
theorem IsBandLimitedOn.eq_zero_of_disjoint {I J : Set ℝ} (hI : IsCompact I) (hJ : IsClosed J)
    (hdj : Disjoint I J) {f : ℝ →ᵇ ℂ}
    (hfI : f.IsBandLimitedOn I) (hfJ : f.IsBandLimitedOn J) : f = 0 := by
  obtain ⟨χ, hχ_smooth, _, hχ_one, hχ_cpt, hχ_supp⟩ :=
    hI.exists_contDiff_cutoff hJ.isOpen_compl (Disjoint.subset_compl_right hdj)
  let χC : ℝ → ℂ := ⇑Complex.ofRealCLM ∘ χ
  have hχC_temp : χC.HasTemperateGrowth :=
    (hχ_cpt.comp_left Complex.ofRealCLM.map_zero).hasTemperateGrowth
      (by simpa using (Complex.ofRealCLM.contDiff (n := (⊤ : ℕ∞))).comp hχ_smooth)
  have h1_sub_temp : (1 - χC).HasTemperateGrowth :=
    (Function.HasTemperateGrowth.const (1 : ℂ)).sub hχC_temp
  have hfourier_zero : 𝓕 f.toTemperedDistribution = 0 := by
    ext g; change (𝓕 f.toTemperedDistribution) g = 0
    let g₁ : 𝓢(ℝ, ℂ) := SchwartzMap.smulLeftCLM ℂ χC g
    let g₂ : 𝓢(ℝ, ℂ) := SchwartzMap.smulLeftCLM ℂ (1 - χC) g
    have hg₁ : ∀ ξ : ℝ, g₁ ξ = χC ξ * g ξ := fun ξ ↦ by simp [g₁, hχC_temp]
    have hg₂ : ∀ ξ : ℝ, g₂ ξ = (1 - χC ξ) * g ξ := fun ξ ↦ by simp [g₂, h1_sub_temp]
    have hg_split : g = g₁ + g₂ := by ext ξ; simp [hg₁, hg₂, sub_mul, one_mul]
    have hts₁ : tsupport (g₁ : ℝ → ℂ) ⊆ Jᶜ := by
      refine (closure_minimal ?_ (isClosed_tsupport χ)).trans hχ_supp
      intro ξ hξ; exact subset_tsupport χ fun h0 ↦ hξ (by simp [hg₁, χC, h0])
    have hts₂ : tsupport (g₂ : ℝ → ℂ) ⊆ (interior (χ ⁻¹' {1}))ᶜ := by
      refine closure_minimal ?_ isOpen_interior.isClosed_compl
      intro ξ hξ hmem; have hχ1 : χ ξ = 1 := interior_subset hmem; exact hξ (by simp [hg₂, χC, hχ1])
    rw [isBandLimitedOn_iff] at hfI hfJ
    rw [hg_split, map_add, hfJ g₁ (Disjoint.mono_left hts₁ disjoint_compl_left),
      hfI g₂ ((Disjoint.mono_left hts₂ disjoint_compl_left).mono_right hχ_one), add_zero]
  have htd_zero : f.toTemperedDistribution = 0 := by
    have := congrArg (𝓕⁻ : 𝓢'(ℝ, ℂ) → 𝓢'(ℝ, ℂ)) hfourier_zero
    rwa [FourierPair.fourierInv_fourier_eq, FourierTransform.fourierInv_zero] at this
  exact toTemperedDistribution_eq_zero.mp htd_zero

/-- A real-valued bounded continuous function band-limited to a compact set `I` disjoint from `-I`
must vanish identically. -/
theorem IsRealBandLimitedOn.eq_zero_of_disjoint_neg {I : Set ℝ} (hI : IsCompact I)
    (hdj : Disjoint I (-I)) {f : ℝ →ᵇ ℝ} (hf : f.IsRealBandLimitedOn I) : f = 0 := by
  have hfC : (ofReal f).IsBandLimitedOn I := hf
  have hf_neg : (ofReal f).IsBandLimitedOn (-I) := by simpa [conj_ofReal] using hfC.conj
  exact ofReal_eq_zero.mp (hfC.eq_zero_of_disjoint hI hI.neg.isClosed hdj hf_neg)

/-- If `f : ℝ →ᵇ ℂ` is band-limited to `[a, b]` with `-c ≤ a` and `b ≤ c`, then its real part
`f.re` is real band-limited to `[-c, c]`. -/
theorem IsBandLimitedOn.re_isRealBandLimitedOn {a b c : ℝ} (ha : -c ≤ a) (hb : b ≤ c)
    {f : ℝ →ᵇ ℂ} (hf : f.IsBandLimitedOn (Set.Icc a b)) :
    f.re.IsRealBandLimitedOn (Set.Icc (-c) c) := by
  rw [isRealBandLimitedOn_iff, ofReal_re_eq_half_add_conj]
  have hsub₁ : Set.Icc a b ⊆ Set.Icc (-c) c := fun x hx ↦ ⟨ha.trans hx.1, hx.2.trans hb⟩
  have hsub₂ : -(Set.Icc a b) ⊆ Set.Icc (-c) c := fun x hx ↦ by
    rw [Set.mem_neg, Set.mem_Icc] at hx; exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
  exact ((hf.mono hsub₁).add (hf.conj.mono hsub₂)).smul (1 / 2 : ℂ)

/-! ### 3. Bernstein spaces, local-uniform metric, compactness, and shift homeomorphisms -/

/-- Local uniform distance on `[-(n + 1), n + 1]` between `f, g : ℝ →ᵇ ℂ`. -/
def localSupDist (n : ℕ) (f g : ℝ →ᵇ ℂ) : ℝ :=
  sSup ((fun x : ℝ ↦ dist (f x) (g x)) '' Set.Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1))

theorem localSupDist_def (n : ℕ) (f g : ℝ →ᵇ ℂ) :
    localSupDist n f g =
      sSup ((fun x : ℝ ↦ dist (f x) (g x)) '' Set.Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1)) := by rfl

private theorem zero_mem_window (n : ℕ) :
    (0 : ℝ) ∈ Set.Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1) :=
  ⟨by linarith [Nat.cast_nonneg (α := ℝ) n], by positivity⟩

private theorem bddAbove_dist_window (n : ℕ) (f g : ℝ →ᵇ ℂ) :
    BddAbove ((fun x : ℝ ↦ dist (f x) (g x)) '' Set.Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1)) :=
  ⟨dist f g, by rintro _ ⟨x, _, rfl⟩; exact dist_coe_le_dist x⟩

/-- Pointwise distance on `[-(n + 1), n + 1]` is bounded by `localSupDist n f g`. -/
theorem dist_apply_le_localSupDist {n : ℕ} {f g : ℝ →ᵇ ℂ} {x : ℝ}
    (hx : x ∈ Set.Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1)) :
    dist (f x) (g x) ≤ localSupDist n f g := by
  rw [localSupDist_def]; exact le_csSup (bddAbove_dist_window n f g) (Set.mem_image_of_mem _ hx)

/-- `localSupDist` is nonnegative. -/
theorem localSupDist_nonneg (n : ℕ) (f g : ℝ →ᵇ ℂ) : 0 ≤ localSupDist n f g :=
  dist_nonneg.trans (dist_apply_le_localSupDist (zero_mem_window n))

/-- `localSupDist` is bounded above by the global uniform distance on `ℝ →ᵇ ℂ`. -/
theorem localSupDist_le_dist (n : ℕ) (f g : ℝ →ᵇ ℂ) : localSupDist n f g ≤ dist f g := by
  rw [localSupDist_def]
  refine csSup_le ⟨_, Set.mem_image_of_mem _ (zero_mem_window n)⟩ ?_
  rintro _ ⟨x, _, rfl⟩; exact dist_coe_le_dist x

@[simp]
theorem localSupDist_self (n : ℕ) (f : ℝ →ᵇ ℂ) : localSupDist n f f = 0 :=
  le_antisymm (by simpa using localSupDist_le_dist n f f) (localSupDist_nonneg n f f)

/-- Symmetry of `localSupDist`. -/
theorem localSupDist_comm (n : ℕ) (f g : ℝ →ᵇ ℂ) : localSupDist n f g = localSupDist n g f := by
  rw [localSupDist_def, localSupDist_def]; congr 1; ext y; simp [dist_comm]

/-- Triangle inequality for `localSupDist`. -/
theorem localSupDist_triangle (n : ℕ) (f g h : ℝ →ᵇ ℂ) :
    localSupDist n f h ≤ localSupDist n f g + localSupDist n g h := by
  rw [localSupDist_def]
  refine csSup_le ⟨_, Set.mem_image_of_mem _ (zero_mem_window n)⟩ ?_
  rintro _ ⟨x, hx, rfl⟩
  exact (dist_triangle (f x) (g x) (h x)).trans
    (add_le_add (dist_apply_le_localSupDist hx) (dist_apply_le_localSupDist hx))

/-- Monotonicity of `localSupDist` in the window radius `n`. -/
theorem localSupDist_mono {m n : ℕ} (hmn : m ≤ n) (f g : ℝ →ᵇ ℂ) :
    localSupDist m f g ≤ localSupDist n f g := by
  rw [localSupDist_def]
  refine csSup_le ⟨_, Set.mem_image_of_mem _ (zero_mem_window m)⟩ ?_
  rintro _ ⟨x, hx, rfl⟩
  have hcast : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
  exact dist_apply_le_localSupDist ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- Fréchet–Beurling metric `D(f, g) = ∑_{n=0}^∞ 2^{-(n+1)} localSupDist n f g` inducing
local-uniform convergence on bounded subsets of `ℝ →ᵇ ℂ`. -/
def bernsteinDist (f g : ℝ →ᵇ ℂ) : ℝ :=
  ∑' n : ℕ, localSupDist n f g / (2 : ℝ) ^ (n + 1)

theorem bernsteinDist_def (f g : ℝ →ᵇ ℂ) :
    bernsteinDist f g = ∑' n : ℕ, localSupDist n f g / (2 : ℝ) ^ (n + 1) := by rfl

private theorem hasSum_const_div_two_pow (a : ℝ) :
    HasSum (fun n : ℕ ↦ a / (2 : ℝ) ^ (n + 1)) a :=
  (hasSum_geometric_two' a).congr_fun fun n ↦ by ring

/-- Summability of the weighted local-supremum series defining `bernsteinDist`. -/
theorem bernsteinDist_summable (f g : ℝ →ᵇ ℂ) :
    Summable (fun n : ℕ ↦ localSupDist n f g / (2 : ℝ) ^ (n + 1)) :=
  Summable.of_nonneg_of_le (fun n ↦ div_nonneg (localSupDist_nonneg n f g) (by positivity))
    (fun n ↦ div_le_div_of_nonneg_right (localSupDist_le_dist n f g) (by positivity))
    (hasSum_const_div_two_pow (dist f g)).summable

/-- `bernsteinDist` is nonnegative. -/
theorem bernsteinDist_nonneg (f g : ℝ →ᵇ ℂ) : 0 ≤ bernsteinDist f g := by
  rw [bernsteinDist_def]
  exact tsum_nonneg fun n ↦ div_nonneg (localSupDist_nonneg n f g) (by positivity)

/-- `bernsteinDist` is dominated by the uniform distance on `ℝ →ᵇ ℂ`. -/
theorem bernsteinDist_le_dist (f g : ℝ →ᵇ ℂ) : bernsteinDist f g ≤ dist f g := by
  rw [bernsteinDist_def, ← (hasSum_const_div_two_pow (dist f g)).tsum_eq]
  exact (bernsteinDist_summable f g).tsum_le_tsum
    (fun n ↦ div_le_div_of_nonneg_right (localSupDist_le_dist n f g) (by positivity))
    (hasSum_const_div_two_pow (dist f g)).summable

/-- On the unit ball of `ℝ →ᵇ ℂ`, `bernsteinDist` is bounded by `2`. -/
theorem bernsteinDist_le_two_of_norm_le_one {f g : ℝ →ᵇ ℂ} (hf : ‖f‖ ≤ 1) (hg : ‖g‖ ≤ 1) :
    bernsteinDist f g ≤ 2 :=
  (bernsteinDist_le_dist f g).trans ((dist_le_norm_add_norm f g).trans (by linarith))

@[simp]
theorem bernsteinDist_self (f : ℝ →ᵇ ℂ) : bernsteinDist f f = 0 := by simp [bernsteinDist_def]

/-- Symmetry of `bernsteinDist`. -/
theorem bernsteinDist_comm (f g : ℝ →ᵇ ℂ) : bernsteinDist f g = bernsteinDist g f := by
  simp only [bernsteinDist_def, localSupDist_comm _ f g]

/-- Triangle inequality for `bernsteinDist`. -/
theorem bernsteinDist_triangle (f g h : ℝ →ᵇ ℂ) :
    bernsteinDist f h ≤ bernsteinDist f g + bernsteinDist g h := by
  rw [bernsteinDist_def, bernsteinDist_def, bernsteinDist_def,
    ← (bernsteinDist_summable f g).tsum_add (bernsteinDist_summable g h)]
  refine (bernsteinDist_summable f h).tsum_le_tsum (fun n ↦ ?_)
    ((bernsteinDist_summable f g).add (bernsteinDist_summable g h))
  rw [← add_div]; exact div_le_div_of_nonneg_right (localSupDist_triangle n f g h) (by positivity)

/-- Quantitative control of `localSupDist n f g` by `bernsteinDist f g`. -/
theorem localSupDist_le_pow_mul_bernsteinDist (n : ℕ) (f g : ℝ →ᵇ ℂ) :
    localSupDist n f g ≤ (2 : ℝ) ^ (n + 1) * bernsteinDist f g := by
  have hle : localSupDist n f g / (2 : ℝ) ^ (n + 1) ≤ bernsteinDist f g := by
    rw [bernsteinDist_def]
    exact (bernsteinDist_summable f g).le_tsum n fun j _ ↦
      div_nonneg (localSupDist_nonneg j f g) (by positivity)
  linarith [(div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (n + 1))).mp hle]

/-- Pointwise evaluation bound in terms of `bernsteinDist`. -/
theorem dist_apply_le_pow_mul_bernsteinDist {n : ℕ} {f g : ℝ →ᵇ ℂ} {x : ℝ}
    (hx : x ∈ Set.Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1)) :
    dist (f x) (g x) ≤ (2 : ℝ) ^ (n + 1) * bernsteinDist f g :=
  (dist_apply_le_localSupDist hx).trans (localSupDist_le_pow_mul_bernsteinDist n f g)

@[simp]
theorem bernsteinDist_eq_zero_iff {f g : ℝ →ᵇ ℂ} : bernsteinDist f g = 0 ↔ f = g := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ bernsteinDist_self f⟩
  ext x; obtain ⟨n, hn⟩ := exists_nat_ge |x|
  have hx : x ∈ Set.Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1) :=
    ⟨by linarith [(abs_le.mp hn).1], by linarith [(abs_le.mp hn).2]⟩
  have hle := dist_apply_le_pow_mul_bernsteinDist (f := f) (g := g) hx
  rw [h0, mul_zero] at hle; exact dist_le_zero.mp hle

/-- On uniformly norm-bounded sequences in `ℝ →ᵇ ℂ`, convergence in `bernsteinDist` is equivalent
to uniform convergence on every compact window `[-(N + 1), N + 1]`. -/
theorem tendsto_bernsteinDist_zero_iff {F : ℕ → ℝ →ᵇ ℂ} {f : ℝ →ᵇ ℂ} {M : ℝ}
    (hF : ∀ m, ‖F m‖ ≤ M) (hf : ‖f‖ ≤ M) :
    Filter.Tendsto (fun m ↦ bernsteinDist (F m) f) Filter.atTop (𝓝 0) ↔
      ∀ N : ℕ, TendstoUniformlyOn (fun m x ↦ F m x) f Filter.atTop
        (Set.Icc (-((N : ℝ) + 1)) ((N : ℝ) + 1)) := by
  constructor
  · intro htend N
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    have hlim : Filter.Tendsto (fun m ↦ (2 : ℝ) ^ (N + 1) * bernsteinDist (F m) f) Filter.atTop
        (𝓝 0) := by simpa using htend.const_mul ((2 : ℝ) ^ (N + 1))
    filter_upwards [(tendsto_order.mp hlim).2 ε hε] with m hm x hx
    rw [dist_comm]; exact (dist_apply_le_pow_mul_bernsteinDist hx).trans_lt hm
  · intro hunif
    have hloc : ∀ n : ℕ, Filter.Tendsto (fun m ↦ localSupDist n (F m) f / (2 : ℝ) ^ (n + 1))
        Filter.atTop (𝓝 0) := fun n ↦ by
      have hsup : Filter.Tendsto (fun m ↦ localSupDist n (F m) f) Filter.atTop (𝓝 0) := by
        rw [Metric.tendsto_nhds]; intro ε hε
        filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hunif n) (ε / 2) (half_pos hε)] with m hm
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (localSupDist_nonneg n (F m) f)]
        have hle : localSupDist n (F m) f ≤ ε / 2 := by
          rw [localSupDist_def]
          refine csSup_le ⟨_, Set.mem_image_of_mem _ (zero_mem_window n)⟩ ?_
          rintro _ ⟨x, hx, rfl⟩; dsimp only; rw [dist_comm]; exact (hm x hx).le
        linarith
      simpa using hsup.div_const ((2 : ℝ) ^ (n + 1))
    have hbd : ∀ m n, localSupDist n (F m) f ≤ 2 * M := fun m n ↦
      (localSupDist_le_dist n (F m) f).trans
        ((dist_le_norm_add_norm (F m) f).trans (by linarith [hF m, hf]))
    rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_gt ((2 * M) / (ε / 2))
    have hpow : (K : ℝ) < (2 : ℝ) ^ K := by exact_mod_cast Nat.lt_two_pow_self
    have htail_lt : (2 * M) / (2 : ℝ) ^ K < ε / 2 := by
      have h1 : 2 * M < (2 : ℝ) ^ K * (ε / 2) := (div_lt_iff₀ (half_pos hε)).mp (hK.trans hpow)
      exact (div_lt_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ K)).mpr (by linarith)
    have hfin : Filter.Tendsto
        (fun m ↦ ∑ i ∈ Finset.range K, localSupDist i (F m) f / (2 : ℝ) ^ (i + 1))
        Filter.atTop (𝓝 0) := by
      clear hK hpow htail_lt
      induction K with
      | zero => simp
      | succ K ih => simp_rw [Finset.sum_range_succ]; simpa using ih.add (hloc K)
    filter_upwards [(tendsto_order.mp hfin).2 (ε / 2) (half_pos hε)] with m hm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (bernsteinDist_nonneg (F m) f), bernsteinDist_def,
      ← (bernsteinDist_summable (F m) f).sum_add_tsum_nat_add K]
    have htail_le :
        (∑' n : ℕ, localSupDist (n + K) (F m) f / (2 : ℝ) ^ (n + K + 1)) ≤
          (2 * M) / (2 : ℝ) ^ K := by
      rw [← (hasSum_const_div_two_pow ((2 * M) / (2 : ℝ) ^ K)).tsum_eq]
      refine ((summable_nat_add_iff K).mpr (bernsteinDist_summable (F m) f)).tsum_le_tsum
        (fun n ↦ ?_) (hasSum_const_div_two_pow ((2 * M) / (2 : ℝ) ^ K)).summable
      have hrew : ((2 * M) / (2 : ℝ) ^ K) / (2 : ℝ) ^ (n + 1) =
          (2 * M) / (2 : ℝ) ^ (n + K + 1) := by rw [div_div, ← pow_add]; ring_nf
      rw [hrew]; exact div_le_div_of_nonneg_right (hbd m (n + K)) (by positivity)
    linarith

/-- Distributional Bernstein space `𝓑(I)` of complex-valued bounded continuous functions `f`
with `‖f‖ ≤ 1` and distributional spectral support in `I`, equipped with the local-uniform metric
`bernsteinDist`. -/
@[expose]
def BernsteinSpace (I : Set ℝ) : Type :=
  {f : ℝ →ᵇ ℂ // ‖f‖ ≤ 1 ∧ f.IsBandLimitedOn I}

/-- Real distributional Bernstein space `𝓑_ℝ(I)` of real-valued bounded continuous functions `f`
with `‖f‖ ≤ 1` and distributional spectral support in `I`, equipped with the local-uniform metric
`bernsteinDist`. -/
@[expose]
def RealBernsteinSpace (I : Set ℝ) : Type :=
  {f : ℝ →ᵇ ℝ // ‖f‖ ≤ 1 ∧ f.IsRealBandLimitedOn I}

@[ext]
theorem BernsteinSpace.ext {I : Set ℝ} {f g : BernsteinSpace I} (h : f.val = g.val) : f = g :=
  Subtype.ext h

@[ext]
theorem RealBernsteinSpace.ext {I : Set ℝ} {f g : RealBernsteinSpace I} (h : f.val = g.val) :
    f = g := Subtype.ext h

/-- Zero element of `BernsteinSpace I`. -/
instance instZeroBernsteinSpace (I : Set ℝ) : Zero (BernsteinSpace I) :=
  ⟨⟨0, by simp, isBandLimitedOn_zero I⟩⟩

/-- Inhabited instance on `BernsteinSpace I` via `0`. -/
instance instInhabitedBernsteinSpace (I : Set ℝ) : Inhabited (BernsteinSpace I) := ⟨0⟩

@[simp]
theorem BernsteinSpace.coe_zero (I : Set ℝ) : ((0 : BernsteinSpace I).val : ℝ →ᵇ ℂ) = 0 := by rfl

/-- Zero element of `RealBernsteinSpace I`. -/
instance instZeroRealBernsteinSpace (I : Set ℝ) : Zero (RealBernsteinSpace I) :=
  ⟨⟨0, by simp, isRealBandLimitedOn_zero I⟩⟩

/-- Inhabited instance on `RealBernsteinSpace I` via `0`. -/
instance instInhabitedRealBernsteinSpace (I : Set ℝ) : Inhabited (RealBernsteinSpace I) := ⟨0⟩

@[simp]
theorem RealBernsteinSpace.coe_zero (I : Set ℝ) : ((0 : RealBernsteinSpace I).val : ℝ →ᵇ ℝ) =
    0 := by
  rfl

/-- Metric space structure on `BernsteinSpace I` induced by `bernsteinDist`. -/
instance instMetricSpaceBernsteinSpace (I : Set ℝ) : MetricSpace (BernsteinSpace I) where
  dist f g := bernsteinDist f.val g.val
  dist_self f := bernsteinDist_self f.val
  dist_comm f g := bernsteinDist_comm f.val g.val
  dist_triangle f g h := bernsteinDist_triangle f.val g.val h.val
  eq_of_dist_eq_zero h := BernsteinSpace.ext (bernsteinDist_eq_zero_iff.mp h)

/-- Formula for the metric on `BernsteinSpace I` via `bernsteinDist`. -/
theorem BernsteinSpace.dist_eq {I : Set ℝ} (f g : BernsteinSpace I) :
    dist f g = bernsteinDist f.val g.val := by rfl

/-- Every element of `BernsteinSpace I` has uniform norm at most `1`. -/
theorem BernsteinSpace.norm_le_one {I : Set ℝ} (f : BernsteinSpace I) : ‖f.val‖ ≤ 1 := f.property.1

/-- Pointwise modulus bound `‖f.1 x‖ ≤ 1` for `f : BernsteinSpace I`. -/
theorem BernsteinSpace.apply_norm_le_one {I : Set ℝ} (f : BernsteinSpace I) (x : ℝ) :
    ‖f.val x‖ ≤ 1 := (norm_coe_le_norm f.val x).trans f.property.1

/-- Spectral support property of `f : BernsteinSpace I`. -/
theorem BernsteinSpace.isBandLimitedOn {I : Set ℝ} (f : BernsteinSpace I) :
    f.val.IsBandLimitedOn I := f.property.2

/-- Diameter bound `dist f g ≤ 2` on `BernsteinSpace I`. -/
theorem BernsteinSpace.dist_le_two {I : Set ℝ} (f g : BernsteinSpace I) : dist f g ≤ 2 :=
  bernsteinDist_le_two_of_norm_le_one f.property.1 g.property.1

/-- Metric space structure on `RealBernsteinSpace I` induced by `bernsteinDist` via `ofReal`. -/
instance instMetricSpaceRealBernsteinSpace (I : Set ℝ) : MetricSpace (RealBernsteinSpace I) where
  dist f g := bernsteinDist (ofReal f.val) (ofReal g.val)
  dist_self f := bernsteinDist_self (ofReal f.val)
  dist_comm f g := bernsteinDist_comm (ofReal f.val) (ofReal g.val)
  dist_triangle f g h := bernsteinDist_triangle (ofReal f.val) (ofReal g.val) (ofReal h.val)
  eq_of_dist_eq_zero h := RealBernsteinSpace.ext (ofReal_injective (bernsteinDist_eq_zero_iff.mp h))

/-- Formula for the metric on `RealBernsteinSpace I` via `bernsteinDist`. -/
theorem RealBernsteinSpace.dist_eq {I : Set ℝ} (f g : RealBernsteinSpace I) :
    dist f g = bernsteinDist (ofReal f.val) (ofReal g.val) := by rfl

/-- Every element of `RealBernsteinSpace I` has uniform norm at most `1`. -/
theorem RealBernsteinSpace.norm_le_one {I : Set ℝ} (f : RealBernsteinSpace I) : ‖f.val‖ ≤ 1 :=
    f.property.1

/-- Pointwise range `f.1 x ∈ [-1, 1]` for `f : RealBernsteinSpace I`. -/
theorem RealBernsteinSpace.apply_mem_Icc {I : Set ℝ} (f : RealBernsteinSpace I) (x : ℝ) :
    f.val x ∈ Set.Icc (-1 : ℝ) 1 :=
  abs_le.mp (by simpa [Real.norm_eq_abs] using (norm_coe_le_norm f.val x).trans f.property.1)

/-- Spectral support property of `f : RealBernsteinSpace I`. -/
theorem RealBernsteinSpace.isRealBandLimitedOn {I : Set ℝ} (f : RealBernsteinSpace I) :
    f.val.IsRealBandLimitedOn I := f.property.2

/-- Diameter bound `dist f g ≤ 2` on `RealBernsteinSpace I`. -/
theorem RealBernsteinSpace.dist_le_two {I : Set ℝ} (f g : RealBernsteinSpace I) : dist f g ≤ 2 :=
  bernsteinDist_le_two_of_norm_le_one (by simpa using f.property.1) (by simpa using g.property.1)

/-- Canonical isometric embedding of `RealBernsteinSpace I` into `BernsteinSpace I`. -/
def RealBernsteinSpace.toBernsteinSpace {I : Set ℝ} (f : RealBernsteinSpace I) :
    BernsteinSpace I :=
  ⟨ofReal f.val, by simpa using f.property.1, f.property.2⟩

@[simp]
theorem RealBernsteinSpace.coe_toBernsteinSpace {I : Set ℝ} (f : RealBernsteinSpace I) :
    (f.toBernsteinSpace.val : ℝ →ᵇ ℂ) = ofReal f.val := by rfl

/-- `RealBernsteinSpace.toBernsteinSpace` is an isometry. -/
theorem RealBernsteinSpace.isometry_toBernsteinSpace (I : Set ℝ) :
    Isometry (RealBernsteinSpace.toBernsteinSpace (I := I)) :=
  Isometry.of_dist_eq fun _ _ ↦ rfl

private theorem schwartz_deriv_quad_bound (K' : 𝓢(ℝ, ℂ)) (t : ℝ) :
    (1 + t ^ 2) * ‖K' t‖ ≤ SchwartzMap.seminorm ℝ 0 0 K' + SchwartzMap.seminorm ℝ 2 0 K' := by
  have h0 : ‖K' t‖ ≤ SchwartzMap.seminorm ℝ 0 0 K' := K'.norm_le_seminorm ℝ t
  have h2 : t ^ 2 * ‖K' t‖ ≤ SchwartzMap.seminorm ℝ 2 0 K' := by
    simpa [Real.norm_eq_abs, sq_abs] using K'.norm_pow_mul_le_seminorm ℝ 2 t
  linarith

private theorem norm_integral_mul_schwartz_sub_le (f : ℝ →ᵇ ℂ) (K : 𝓢(ℝ, ℂ)) (x : ℝ) :
    ‖∫ y : ℝ, f y * K (x - y)‖ ≤ ‖f‖ * ∫ u : ℝ, ‖K u‖ := by
  calc
    ‖∫ y : ℝ, f y * K (x - y)‖ ≤ ∫ y : ℝ, ‖f y * K (x - y)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y : ℝ, ‖f‖ * ‖K (x - y)‖ :=
      integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
        ((K.integrable.comp_sub_left x).norm.const_mul ‖f‖)
        (Filter.Eventually.of_forall fun y ↦ by
          change ‖f y * K (x - y)‖ ≤ ‖f‖ * ‖K (x - y)‖; rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (norm_coe_le_norm f y) (norm_nonneg (K (x - y))))
    _ = ‖f‖ * ∫ u : ℝ, ‖K u‖ := by
      rw [integral_const_mul, MeasureTheory.integral_sub_left_eq_self (fun u ↦ ‖K u‖) volume x]

private theorem convolution_kernel_lipschitz (K : 𝓢(ℝ, ℂ)) :
    ∃ L : ℝ≥0, ∀ f : ℝ →ᵇ ℂ, ‖f‖ ≤ 1 →
      LipschitzWith L (fun x : ℝ ↦ ∫ y : ℝ, f y * K (x - y)) := by
  let K' : 𝓢(ℝ, ℂ) := SchwartzMap.derivCLM ℂ ℂ K
  set C₀ : ℝ := SchwartzMap.seminorm ℝ 0 0 K' + SchwartzMap.seminorm ℝ 2 0 K'
  set L₀ : ℝ := max (3 * C₀ * ∫ u : ℝ, (1 + u ^ 2)⁻¹) (2 * ∫ u : ℝ, ‖K u‖)
  have hL₀ : 0 ≤ L₀ :=
    le_max_of_le_right (mul_nonneg zero_le_two (integral_nonneg fun _ ↦ norm_nonneg _))
  refine ⟨⟨L₀, hL₀⟩, fun f hf ↦ LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_⟩
  simp only [dist_eq_norm, Real.norm_eq_abs]
  change ‖(∫ y : ℝ, f y * K (x₁ - y)) - ∫ y : ℝ, f y * K (x₂ - y)‖ ≤ L₀ * |x₁ - x₂|
  have hint_shift : ∀ x : ℝ, Integrable (fun y : ℝ ↦ f y * K (x - y)) volume := fun x ↦
    (K.integrable.comp_sub_left x).norm.mono' (by fun_prop) (Filter.Eventually.of_forall fun y ↦ by
      change ‖f y * K (x - y)‖ ≤ ‖K (x - y)‖; rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg (K (x - y))) ((norm_coe_le_norm f y).trans hf))
  by_cases hsmall : |x₁ - x₂| ≤ 1
  · set h : ℝ := x₁ - x₂
    have hsub_int : (∫ y : ℝ, f y * K (x₁ - y)) - ∫ y : ℝ, f y * K (x₂ - y) =
        ∫ u : ℝ, f (x₂ - u) * (K (u + h) - K u) := by
      rw [← integral_sub (hint_shift x₁) (hint_shift x₂),
        ← MeasureTheory.integral_sub_left_eq_self
          (fun u : ℝ ↦ f (x₂ - u) * (K (u + h) - K u)) volume x₂]
      congr 1 with y
      have hx₁ : x₂ - (x₂ - y) = y := by ring
      have hx₂ : x₂ - y + h = x₁ - y := by dsimp [h]; ring
      rw [hx₁, hx₂, mul_sub]
    have hK_diff : ∀ u : ℝ, ‖K (u + h) - K u‖ ≤ 3 * C₀ * (1 + u ^ 2)⁻¹ * |h| := fun u ↦ by
      have hderiv : ∀ t ∈ Set.uIcc u (u + h),
          HasDerivWithinAt K (K' t) (Set.uIcc u (u + h)) t := fun t _ ↦ by
        simpa [K', SchwartzMap.derivCLM_apply] using (K.hasDerivAt t).hasDerivWithinAt
      have hbound : ∀ t ∈ Set.uIcc u (u + h), ‖K' t‖ ≤ 3 * C₀ * (1 + u ^ 2)⁻¹ := fun t ht ↦ by
        have htu : |t - u| ≤ 1 := by
          rcases Set.mem_uIcc.mp ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
            (rw [abs_le]; constructor <;> linarith [abs_le.mp hsmall])
        have hu_le : |u| ≤ |t| + 1 := by
          have := abs_sub_abs_le_abs_sub u t; rw [abs_sub_comm] at this; linarith
        have hquad : 1 + u ^ 2 ≤ 3 * (1 + t ^ 2) := by
          have hsq : u ^ 2 ≤ (|t| + 1) ^ 2 := by
            rw [← sq_abs u]; nlinarith [abs_nonneg u, abs_nonneg t]
          nlinarith [sq_abs t, sq_nonneg (|t| - 1)]
        rw [le_mul_inv_iff₀ (by positivity : 0 < 1 + u ^ 2)]
        calc
          ‖K' t‖ * (1 + u ^ 2) ≤ 3 * ((1 + t ^ 2) * ‖K' t‖) := by nlinarith [norm_nonneg (K' t)]
          _ ≤ 3 * C₀ := mul_le_mul_of_nonneg_left (schwartz_deriv_quad_bound K' t) (by positivity)
      simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv
        hbound (convex_uIcc u (u + h)) Set.left_mem_uIcc Set.right_mem_uIcc
    rw [hsub_int]
    calc
      ‖∫ u : ℝ, f (x₂ - u) * (K (u + h) - K u)‖ ≤
          ∫ u : ℝ, ‖f (x₂ - u) * (K (u + h) - K u)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ u : ℝ, (3 * C₀ * |h|) * (1 + u ^ 2)⁻¹ := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
          (integrable_inv_one_add_sq.const_mul (3 * C₀ * |h|))
          (Filter.Eventually.of_forall fun u ↦ ?_)
        change ‖f (x₂ - u) * (K (u + h) - K u)‖ ≤ 3 * C₀ * |h| * (1 + u ^ 2)⁻¹
        rw [norm_mul]
        calc
          ‖f (x₂ - u)‖ * ‖K (u + h) - K u‖ ≤ 1 * (3 * C₀ * (1 + u ^ 2)⁻¹ * |h|) :=
            mul_le_mul ((norm_coe_le_norm f (x₂ - u)).trans hf) (hK_diff u)
              (norm_nonneg (K (u + h) - K u)) zero_le_one
          _ = 3 * C₀ * |h| * (1 + u ^ 2)⁻¹ := by ring
      _ = (3 * C₀ * ∫ u : ℝ, (1 + u ^ 2)⁻¹) * |h| := by rw [integral_const_mul]; ring
      _ ≤ L₀ * |h| := mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg h)
  · push Not at hsmall
    have hK_int_nonneg : 0 ≤ ∫ u : ℝ, ‖K u‖ := integral_nonneg fun _ ↦ norm_nonneg _
    have hbound_each : ∀ x : ℝ, ‖∫ y : ℝ, f y * K (x - y)‖ ≤ ∫ u : ℝ, ‖K u‖ := fun x ↦
      (norm_integral_mul_schwartz_sub_le f K x).trans
        (by simpa using mul_le_mul_of_nonneg_right hf hK_int_nonneg)
    calc
      ‖(∫ y : ℝ, f y * K (x₁ - y)) - ∫ y : ℝ, f y * K (x₂ - y)‖ ≤
          ‖∫ y : ℝ, f y * K (x₁ - y)‖ + ‖∫ y : ℝ, f y * K (x₂ - y)‖ := norm_sub_le _ _
      _ ≤ 2 * ∫ u : ℝ, ‖K u‖ := by linarith [hbound_each x₁, hbound_each x₂]
      _ ≤ (2 * ∫ u : ℝ, ‖K u‖) * |x₁ - x₂| :=
        le_mul_of_one_le_right (mul_nonneg zero_le_two hK_int_nonneg) hsmall.le
      _ ≤ L₀ * |x₁ - x₂| := mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)

private theorem bandLimited_eq_convolution {I : Set ℝ} {ψ₀ : ℝ → ℝ}
    (hψ₀_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ₀) (hψ₀_cpt : HasCompactSupport ψ₀)
    (hψ₀_one : I ⊆ interior (ψ₀ ⁻¹' {1})) {f : ℝ →ᵇ ℂ} (hf : f.IsBandLimitedOn I) (x : ℝ) :
    f x = ∫ y : ℝ, f y * (𝓕⁻ (schwartzRealCutoff hψ₀_smooth hψ₀_cpt) : 𝓢(ℝ, ℂ)) (x - y) := by
  let ψC : ℝ → ℂ := ⇑Complex.ofRealCLM ∘ ψ₀
  let ψ : 𝓢(ℝ, ℂ) := schwartzRealCutoff hψ₀_smooth hψ₀_cpt
  let K : 𝓢(ℝ, ℂ) := 𝓕⁻ ψ
  have hψC_temp : ψC.HasTemperateGrowth :=
    (hψ₀_cpt.comp_left Complex.ofRealCLM.map_zero).hasTemperateGrowth
      (by simpa using (Complex.ofRealCLM.contDiff (n := (⊤ : ℕ∞))).comp hψ₀_smooth)
  have h1_sub_temp : (1 - ψC).HasTemperateGrowth :=
    (Function.HasTemperateGrowth.const (1 : ℂ)).sub hψC_temp
  have hconv_cont : Continuous (fun z : ℝ ↦ ∫ y : ℝ, f y * K (z - y)) := by
    by_cases hf0 : ‖f‖ = 0
    · simp [norm_eq_zero.mp hf0, continuous_const]
    · obtain ⟨L, hL⟩ := convolution_kernel_lipschitz K
      let fn : ℝ →ᵇ ℂ := (‖f‖⁻¹ : ℂ) • f
      have hfn_norm : ‖fn‖ ≤ 1 := by
        rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (norm_nonneg f), inv_mul_cancel₀ hf0]
      have hscale : (fun z : ℝ ↦ ∫ y : ℝ, f y * K (z - y)) =
          fun z : ℝ ↦ (‖f‖ : ℂ) * ∫ y : ℝ, fn y * K (z - y) := by
        ext z; rw [← integral_const_mul]; congr 1 with y
        have hneC : (‖f‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hf0
        change f y * K (z - y) = (‖f‖ : ℂ) * ((‖f‖ : ℂ)⁻¹ * f y * K (z - y)); field_simp [hneC]
      rw [hscale]; exact continuous_const.mul (hL fn hfn_norm).continuous
  let gConv : ℝ →ᵇ ℂ :=
    ofNormedAddCommGroup (fun z : ℝ ↦ ∫ y : ℝ, f y * K (z - y)) hconv_cont
      (‖f‖ * ∫ u : ℝ, ‖K u‖) (norm_integral_mul_schwartz_sub_le f K)
  suffices heq : f = gConv from congrFun (congrArg DFunLike.coe heq) x
  apply toTemperedDistribution_injective; ext φ
  rw [toTemperedDistribution_apply, toTemperedDistribution_apply]
  have hmeas : AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ φ p.1 * (f p.2 * K (p.1 - p.2))) (volume.prod volume) :=
    (by fun_prop : Continuous fun p : ℝ × ℝ ↦ φ p.1 * (f p.2 * K (p.1 - p.2))).aestronglyMeasurable
  have hmeas_norm : AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ ‖φ p.1 * (f p.2 * K (p.1 - p.2))‖) (volume.prod volume) :=
    (by fun_prop : Continuous fun p : ℝ × ℝ ↦
      ‖φ p.1 * (f p.2 * K (p.1 - p.2))‖).aestronglyMeasurable
  have hprod_int : Integrable (fun p : ℝ × ℝ ↦ φ p.1 * (f p.2 * K (p.1 - p.2)))
      (volume.prod volume) := by
    rw [MeasureTheory.integrable_prod_iff hmeas]
    refine ⟨Filter.Eventually.of_forall fun z ↦ ?_, ?_⟩
    · refine (((K.integrable.comp_sub_left z).norm.const_mul (‖φ z‖ * ‖f‖)).mono' (by fun_prop)
        (Filter.Eventually.of_forall fun y ↦ ?_))
      change ‖φ z * (f y * K (z - y))‖ ≤ ‖φ z‖ * ‖f‖ * ‖K (z - y)‖
      rw [norm_mul, norm_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (norm_coe_le_norm f y) (norm_nonneg (φ z)))
        (norm_nonneg (K (z - y)))
    · refine ((φ.integrable.norm.mul_const (‖f‖ * ∫ u : ℝ, ‖K u‖)).mono'
        hmeas_norm.integral_prod_right' (Filter.Eventually.of_forall fun z ↦ ?_))
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      calc
        ∫ y : ℝ, ‖φ z * (f y * K (z - y))‖ ≤ ∫ y : ℝ, ‖φ z‖ * (‖f‖ * ‖K (z - y)‖) :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
            (((K.integrable.comp_sub_left z).norm.const_mul ‖f‖).const_mul ‖φ z‖)
            (Filter.Eventually.of_forall fun y ↦ by
              change ‖φ z * (f y * K (z - y))‖ ≤ ‖φ z‖ * (‖f‖ * ‖K (z - y)‖)
              rw [norm_mul, norm_mul]
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right (norm_coe_le_norm f y) (norm_nonneg (K (z - y))))
                (norm_nonneg (φ z)))
        _ = ‖φ z‖ * (‖f‖ * ∫ u : ℝ, ‖K u‖) := by
          rw [integral_const_mul, integral_const_mul,
            MeasureTheory.integral_sub_left_eq_self (fun u ↦ ‖K u‖) volume z]
  have hswap : ∫ z : ℝ, φ z * gConv z = ∫ y : ℝ, f y * ∫ z : ℝ, φ z * K (z - y) := by
    calc
      ∫ z : ℝ, φ z * gConv z = ∫ z : ℝ, ∫ y : ℝ, φ z * (f y * K (z - y)) := by
        congr 1 with z; change φ z * (∫ y : ℝ, f y * K (z - y)) = _; rw [← integral_const_mul]
      _ = ∫ y : ℝ, ∫ z : ℝ, φ z * (f y * K (z - y)) :=
        MeasureTheory.integral_integral_swap hprod_int
      _ = ∫ y : ℝ, f y * ∫ z : ℝ, φ z * K (z - y) := by
        congr 1 with y; rw [← integral_const_mul]; congr 1 with z; ring
  have hinner : ∀ y : ℝ,
      (∫ z : ℝ, φ z * K (z - y)) = (𝓕 (SchwartzMap.smulLeftCLM ℂ ψC (𝓕⁻ φ))) y := fun y ↦ by
    let modLin : ℝ →L[ℝ] ℝ := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (-2 * Real.pi * y)
    let ey : ℝ → ℂ := (fun u : ℝ ↦ Complex.exp (u * Complex.I)) ∘ modLin
    have hey_temp : ey.HasTemperateGrowth :=
      Complex.hasTemperateGrowth_exp_mul_I.comp modLin.hasTemperateGrowth
    let ψy : 𝓢(ℝ, ℂ) := SchwartzMap.smulLeftCLM ℂ ey ψ
    have hK_shift : ∀ z : ℝ, K (z - y) = (𝓕⁻ ψy) z := fun z ↦ by
      change (𝓕⁻ ψ) (z - y) = (𝓕⁻ ψy) z
      rw [SchwartzMap.fourierInv_coe, SchwartzMap.fourierInv_coe,
        Real.fourierInv_eq', Real.fourierInv_eq']
      congr 1 with ξ
      simp only [ψy, SchwartzMap.smulLeftCLM_apply_apply hey_temp, ey, modLin,
        Function.comp_apply, ContinuousLinearMap.smulRight_apply, one_apply_eq_self,
        smul_eq_mul, ← mul_assoc, ← Complex.exp_add, inner, star_trivial, RCLike.re_to_real]
      congr 2; push_cast; ring
    have hstep1 : (∫ z : ℝ, φ z * K (z - y)) = ∫ ξ : ℝ, (𝓕⁻ φ) ξ * ψy ξ :=
      (MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by rw [hK_shift])).trans
        (SchwartzMap.integral_fourierInv_mul_eq φ ψy).symm
    rw [hstep1, SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul]
    congr 1 with ξ; have hψ_apply : ψ ξ = ψC ξ := rfl
    simp only [ψy, SchwartzMap.smulLeftCLM_apply_apply hey_temp,
      SchwartzMap.smulLeftCLM_apply_apply hψC_temp, hψ_apply, ey, modLin,
      Function.comp_apply, ContinuousLinearMap.smulRight_apply, one_apply_eq_self, smul_eq_mul]
    have hexp : Complex.exp (↑(ξ * (-2 * Real.pi * y)) * Complex.I) =
        Complex.exp (↑(-2 * Real.pi * ξ * y) * Complex.I) := by congr 2; push_cast; ring
    rw [hexp]; ring
  rw [hswap]
  have h1 : (∫ y : ℝ, f y * ∫ z : ℝ, φ z * K (z - y)) =
      (𝓕 f.toTemperedDistribution) (SchwartzMap.smulLeftCLM ℂ ψC (𝓕⁻ φ)) := by
    rw [TemperedDistribution.fourier_apply, toTemperedDistribution_apply]
    congr 1 with y; rw [hinner, mul_comm]
  rw [h1]
  let rem : 𝓢(ℝ, ℂ) := SchwartzMap.smulLeftCLM ℂ (1 - ψC) (𝓕⁻ φ)
  have hrem : ∀ ξ : ℝ, rem ξ = (1 - ψC ξ) * (𝓕⁻ φ) ξ := fun ξ ↦ by simp [rem, h1_sub_temp]
  have hts_rem : tsupport (rem : ℝ → ℂ) ⊆ (interior (ψ₀ ⁻¹' {1}))ᶜ := by
    refine closure_minimal ?_ isOpen_interior.isClosed_compl
    intro ξ hξ hmem; have hψ1 : ψ₀ ξ = 1 := interior_subset hmem; exact hξ (by simp [hrem, ψC, hψ1])
  have hdj_rem : Disjoint (tsupport (rem : ℝ → ℂ)) I :=
    (Disjoint.mono_left hts_rem disjoint_compl_left).mono_right hψ₀_one
  have hsplit : (𝓕⁻ φ : 𝓢(ℝ, ℂ)) = SchwartzMap.smulLeftCLM ℂ ψC (𝓕⁻ φ) + rem := by
    ext ξ; have h1a : (SchwartzMap.smulLeftCLM ℂ ψC (𝓕⁻ φ)) ξ = ψC ξ * (𝓕⁻ φ) ξ := by
      simp [hψC_temp]
    simp [h1a, hrem, sub_mul, one_mul]
  rw [isBandLimitedOn_iff] at hf
  have hsum_eq : (𝓕 f.toTemperedDistribution) (SchwartzMap.smulLeftCLM ℂ ψC (𝓕⁻ φ)) =
      (𝓕 f.toTemperedDistribution) (𝓕⁻ φ) := by
    symm
    exact (congrArg _ hsplit).trans (by rw [map_add, hf rem hdj_rem, add_zero])
  rw [hsum_eq, TemperedDistribution.fourier_apply, FourierInvPair.fourier_fourierInv_eq φ,
    toTemperedDistribution_apply]

/-- Every element of `BernsteinSpace I` for a compact spectral set `I` satisfies a uniform
Lipschitz bound depending only on `I`. -/
theorem exists_lipschitzWith_bernsteinSpace {I : Set ℝ} (hI : IsCompact I) :
    ∃ L : ℝ≥0, ∀ f : BernsteinSpace I, LipschitzWith L (f.val : ℝ → ℂ) := by
  obtain ⟨ψ₀, hψ₀_smooth, _, hψ₀_one, hψ₀_cpt, _⟩ :=
    hI.exists_contDiff_cutoff isOpen_univ (Set.subset_univ I)
  have hsm : ContDiff ℝ (⊤ : ℕ∞) ψ₀ := by simpa using hψ₀_smooth
  let K : 𝓢(ℝ, ℂ) := 𝓕⁻ (schwartzRealCutoff hsm hψ₀_cpt)
  obtain ⟨L, hL⟩ := convolution_kernel_lipschitz K
  refine ⟨L, fun f ↦ ?_⟩
  rw [funext
    (bandLimited_eq_convolution hsm hψ₀_cpt hψ₀_one f.property.2)]; exact hL f.val f.property.1

/-- For a compact spectral set `I ⊆ ℝ`, `BernsteinSpace I` is compact in the local-uniform metric
`bernsteinDist`. -/
theorem compactSpace_bernsteinSpace_of_isCompact {I : Set ℝ} (hI : IsCompact I) :
    CompactSpace (BernsteinSpace I) := by
  rw [compactSpace_iff_seqCompactSpace]; refine ⟨fun u _ ↦ ?_⟩
  obtain ⟨L, hL⟩ := exists_lipschitzWith_bernsteinSpace hI
  let v : ℕ → ℚ → Metric.closedBall (0 : ℂ) 1 := fun k q ↦
    ⟨(u k).val (q : ℝ), by simp [BernsteinSpace.apply_norm_le_one (u k) (q : ℝ)]⟩
  obtain ⟨gQ, _, φ, hφ_mono, hv_tend⟩ :=
    isSeqCompact_univ.subseq_of_frequently_in (x := v) (Filter.Frequently.of_forall fun _ ↦ trivial)
  have hQ_conv : ∀ q : ℚ,
      Filter.Tendsto (fun k ↦ (u (φ k)).val (q : ℝ)) Filter.atTop (𝓝 (gQ q).val) := fun q ↦
    (continuous_subtypeVal.tendsto _).comp ((tendsto_pi_nhds.mp hv_tend) q)
  have hcauchy : ∀ x : ℝ, CauchySeq (fun k ↦ (u (φ k)).val x) := fun x ↦ by
    rw [Metric.cauchySeq_iff]; intro ε hε
    have hden : (0 : ℝ) < 3 * ((L : ℝ) + 1) := by positivity
    obtain ⟨q, hq⟩ := Metric.denseRange_iff.mp Rat.denseRange_cast x (ε / (3 * ((L : ℝ) + 1)))
      (div_pos hε hden)
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp (hQ_conv q).cauchySeq (ε / 3) (by positivity)
    refine ⟨N, fun j hj k hk ↦ ?_⟩
    have hL_bound : (L : ℝ) * dist x (q : ℝ) ≤ ε / 3 := by
      calc (L : ℝ) * dist x (q : ℝ) ≤ ((L : ℝ) + 1) * (ε / (3 * ((L : ℝ) + 1))) :=
            mul_le_mul (by linarith [NNReal.coe_nonneg L]) hq.le dist_nonneg (by positivity)
        _ = ε / 3 := by field_simp [hden.ne']
    have h1 : dist ((u (φ j)).val x) ((u (φ j)).val (q : ℝ)) ≤ ε / 3 :=
      ((hL (u (φ j))).dist_le_mul x (q : ℝ)).trans hL_bound
    have h2 : dist ((u (φ k)).val (q : ℝ)) ((u (φ k)).val x) ≤ ε / 3 :=
      (((hL (u (φ k))).dist_le_mul (q : ℝ) x).trans_eq (by rw [dist_comm])).trans hL_bound
    exact (dist_triangle4 _ ((u (φ j)).val (q : ℝ)) ((u (φ k)).val (q : ℝ)) _).trans_lt
      (by linarith [hN j hj k hk])
  choose f₀ hf₀_tend using fun x : ℝ ↦ cauchySeq_tendsto_of_complete (hcauchy x)
  have hf₀_lip : LipschitzWith L f₀ := LipschitzWith.of_dist_le_mul fun x y ↦
    le_of_tendsto ((hf₀_tend x).dist (hf₀_tend y))
      (Filter.Eventually.of_forall fun k ↦ (hL (u (φ k))).dist_le_mul x y)
  have hf₀_norm : ∀ x : ℝ, ‖f₀ x‖ ≤ 1 := fun x ↦
    le_of_tendsto (hf₀_tend x).norm
      (Filter.Eventually.of_forall fun k ↦ BernsteinSpace.apply_norm_le_one (u (φ k)) x)
  let f : ℝ →ᵇ ℂ := ofNormedAddCommGroup f₀ hf₀_lip.continuous 1 hf₀_norm
  have hf_norm_le : ‖f‖ ≤ 1 := (norm_le zero_le_one).mpr hf₀_norm
  have hf_bl : f.IsBandLimitedOn I :=
    isBandLimitedOn_of_tendsto (F := fun k ↦ (u (φ k)).val) (M := 1)
      (fun k ↦ (u (φ k)).property.1) (fun k ↦ (u (φ k)).property.2) hf₀_tend
  refine ⟨⟨f, hf_norm_le, hf_bl⟩, trivial, φ, hφ_mono, ?_⟩
  have hunif : ∀ N : ℕ, TendstoUniformlyOn (fun k x ↦ (u (φ k)).val x) f Filter.atTop
      (Set.Icc (-((N : ℝ) + 1)) ((N : ℝ) + 1)) := fun N ↦ by
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    have hden : (0 : ℝ) < 2 * ((L : ℝ) + 1) := by positivity
    let δ : ℝ := (ε / 2) / (2 * ((L : ℝ) + 1))
    obtain ⟨t, ht_fin, ht_cov⟩ := Metric.totallyBounded_iff.mp
      (isCompact_Icc (a := -((N : ℝ) + 1)) (b := (N : ℝ) + 1)).totallyBounded δ
      (div_pos (half_pos hε) hden)
    have ht_ev : ∀ᶠ k in Filter.atTop, ∀ y ∈ t, dist (f y) ((u (φ k)).val y) < ε / 2 := by
      rw [ht_fin.eventually_all]
      exact fun y _ ↦ ((Metric.tendsto_nhds.mp (hf₀_tend y)) (ε / 2) (half_pos hε)).mono
        fun k hk ↦ by simpa [f, dist_comm] using hk
    filter_upwards [ht_ev] with k hk x hx
    rcases Set.mem_iUnion₂.mp (ht_cov hx) with ⟨y, hy_t, hxy⟩
    have h2L : 2 * (L : ℝ) * dist x y ≤ ε / 2 := by
      calc 2 * (L : ℝ) * dist x y ≤ (2 * ((L : ℝ) + 1)) * δ :=
            mul_le_mul (by linarith [NNReal.coe_nonneg L]) (Metric.mem_ball.mp hxy).le dist_nonneg
              (by positivity)
        _ = ε / 2 := by dsimp [δ]; field_simp [hden.ne']
    have hfk : dist ((u (φ k)).val y) ((u (φ k)).val x) ≤ (L : ℝ) * dist x y :=
      ((hL (u (φ k))).dist_le_mul y x).trans_eq (by rw [dist_comm])
    have hff : dist (f x) (f y) ≤ (L : ℝ) * dist x y := hf₀_lip.dist_le_mul x y
    exact (dist_triangle4 _ (f y) ((u (φ k)).val y) _).trans_lt (by linarith [hk y hy_t])
  exact tendsto_iff_dist_tendsto_zero.mpr
    ((tendsto_bernsteinDist_zero_iff (F := fun k ↦ (u (φ k)).val) (f := f) (M := 1)
      (fun k ↦ (u (φ k)).property.1) hf_norm_le).mpr hunif)

/-- Automatic compactness of `BernsteinSpace (Set.Icc a b)`. -/
instance instCompactSpaceBernsteinSpaceIcc (a b : ℝ) :
    CompactSpace (BernsteinSpace (Set.Icc a b)) :=
  compactSpace_bernsteinSpace_of_isCompact isCompact_Icc

/-- For a compact spectral set `I ⊆ ℝ`, `RealBernsteinSpace I` is compact in the local-uniform
metric `bernsteinDist`. -/
theorem compactSpace_realBernsteinSpace_of_isCompact {I : Set ℝ} (hI : IsCompact I) :
    CompactSpace (RealBernsteinSpace I) := by
  have : CompactSpace (BernsteinSpace I) := compactSpace_bernsteinSpace_of_isCompact hI
  have hclosed : IsClosed (Set.range (RealBernsteinSpace.toBernsteinSpace (I := I))) := by
    have hrange_eq : Set.range (RealBernsteinSpace.toBernsteinSpace (I := I)) =
        ⋂ x : ℝ, {g : BernsteinSpace I | (g.val x).im = 0} := by
      ext g; simp only [Set.mem_range, Set.mem_iInter, Set.mem_ofPred_eq]
      refine ⟨fun ⟨f, hf⟩ x ↦ by simp [← hf, RealBernsteinSpace.coe_toBernsteinSpace], fun him ↦ ?_⟩
      have h_ofReal : ofReal g.val.re = g.val := by ext x; apply Complex.ext <;> simp [him x]
      refine ⟨⟨g.val.re, (norm_re_le g.val).trans g.property.1, ?_⟩, BernsteinSpace.ext h_ofReal⟩
      rw [isRealBandLimitedOn_iff, h_ofReal]; exact g.property.2
    rw [hrange_eq]; refine isClosed_iInter fun x ↦ isClosed_eq ?_ continuous_const
    obtain ⟨n, hn⟩ := exists_nat_ge |x|
    have hx : x ∈ Set.Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1) :=
      ⟨by linarith [(abs_le.mp hn).1], by linarith [(abs_le.mp hn).2]⟩
    exact Complex.continuous_im.comp
      (LipschitzWith.of_dist_le_mul (K := ⟨(2 : ℝ) ^ (n + 1), by positivity⟩) fun g₁ g₂ ↦
        dist_apply_le_pow_mul_bernsteinDist hx).continuous
  rw [← isCompact_univ_iff]
  exact (RealBernsteinSpace.isometry_toBernsteinSpace I).isUniformInducing.isInducing.isCompact_iff
    |>.mpr (by simpa using hclosed.isCompact)

/-- Automatic compactness of `RealBernsteinSpace (Set.Icc a b)`. -/
instance instCompactSpaceRealBernsteinSpaceIcc (a b : ℝ) :
    CompactSpace (RealBernsteinSpace (Set.Icc a b)) :=
  compactSpace_realBernsteinSpace_of_isCompact isCompact_Icc

private theorem bernsteinDist_translate_le_two_mul {τ : ℝ} (hτ : |τ| ≤ 1) (f g : ℝ →ᵇ ℂ) :
    bernsteinDist (f.translate τ) (g.translate τ) ≤ 2 * bernsteinDist f g := by
  have hloc : ∀ n : ℕ,
      localSupDist n (f.translate τ) (g.translate τ) ≤ localSupDist (n + 1) f g := fun n ↦ by
    rw [localSupDist_def]
    refine csSup_le ⟨_, Set.mem_image_of_mem _ (zero_mem_window n)⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    have hxτ : x + τ ∈ Set.Icc (-(((n + 1 : ℕ) : ℝ) + 1)) (((n + 1 : ℕ) : ℝ) + 1) := by
      push_cast; exact ⟨by linarith [hx.1, (abs_le.mp hτ).1], by linarith [hx.2, (abs_le.mp hτ).2]⟩
    exact dist_apply_le_localSupDist hxτ
  have hsum_two : Summable (fun n : ℕ ↦ 2 * (localSupDist (n + 1) f g / (2 : ℝ) ^ (n + 2))) :=
    ((summable_nat_add_iff 1).mpr (bernsteinDist_summable f g)).mul_left 2
  calc
    bernsteinDist (f.translate τ) (g.translate τ)
        ≤ ∑' n : ℕ, 2 * (localSupDist (n + 1) f g / (2 : ℝ) ^ (n + 2)) := by
      rw [bernsteinDist_def]
      refine (bernsteinDist_summable _ _).tsum_le_tsum (fun n ↦ ?_) hsum_two
      have hrew : 2 * (localSupDist (n + 1) f g / (2 : ℝ) ^ (n + 2)) =
          localSupDist (n + 1) f g / (2 : ℝ) ^ (n + 1) := by ring
      rw [hrew]; exact div_le_div_of_nonneg_right (hloc n) (by positivity)
    _ = 2 * ∑' n : ℕ, localSupDist (n + 1) f g / (2 : ℝ) ^ (n + 2) := tsum_mul_left
    _ ≤ 2 * bernsteinDist f g := by
      refine mul_le_mul_of_nonneg_left ?_ zero_le_two
      have hsplit := ((bernsteinDist_summable f g).sum_add_tsum_nat_add 1).symm
      have h0 : 0 ≤ ∑ i ∈ Finset.range 1, localSupDist i f g / (2 : ℝ) ^ (i + 1) :=
        Finset.sum_nonneg fun i _ ↦ div_nonneg (localSupDist_nonneg i f g) (by positivity)
      rw [bernsteinDist_def, hsplit]; linarith

/-- Unit spatial translation `(bernsteinShift I f) x = f (x + 1)` as a homeomorphism on
`BernsteinSpace I`. -/
def bernsteinShift (I : Set ℝ) : BernsteinSpace I ≃ₜ BernsteinSpace I where
  toFun g := ⟨g.val.translate 1, by simpa using g.property.1, g.property.2.translate 1⟩
  invFun g := ⟨g.val.translate (-1), by simpa using g.property.1, g.property.2.translate (-1)⟩
  left_inv g := BernsteinSpace.ext (by ext x; simp [translate_add])
  right_inv g := BernsteinSpace.ext (by ext x; simp [translate_add])
  continuous_toFun := (LipschitzWith.of_dist_le_mul (K := 2) fun g₁ g₂ ↦
    bernsteinDist_translate_le_two_mul (by simp) g₁.val g₂.val).continuous
  continuous_invFun := (LipschitzWith.of_dist_le_mul (K := 2) fun g₁ g₂ ↦
    bernsteinDist_translate_le_two_mul (by simp) g₁.val g₂.val).continuous

@[simp, grind =]
theorem bernsteinShift_coe_apply {I : Set ℝ} (g : BernsteinSpace I) (x : ℝ) :
    (bernsteinShift I g).val x = g.val (x + 1) := by rfl

@[simp, grind =]
theorem bernsteinShift_symm_coe_apply {I : Set ℝ} (g : BernsteinSpace I) (x : ℝ) :
    ((bernsteinShift I).symm g).val x = g.val (x - 1) := by
  change (g.val.translate (-1)) x = g.val (x - 1); simp [sub_eq_add_neg]

@[simp]
theorem bernsteinShift_iterate_coe_apply {I : Set ℝ} (n : ℕ) (g : BernsteinSpace I) (x : ℝ) :
    ((bernsteinShift I)^[n] g).val x = g.val (x + (n : ℝ)) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
      exact (congrArg (fun h : BernsteinSpace I ↦ h.val x)
        (Function.iterate_succ_apply' (bernsteinShift I) n g)).trans
        ((ih (x + 1)).trans (by congr 1; push_cast; ring))

/-- Unit spatial translation `(realBernsteinShift I f) x = f (x + 1)` as a homeomorphism on
`RealBernsteinSpace I`. -/
def realBernsteinShift (I : Set ℝ) : RealBernsteinSpace I ≃ₜ RealBernsteinSpace I where
  toFun g := ⟨g.val.realTranslate 1, by simpa using g.property.1, g.property.2.realTranslate 1⟩
  invFun g := ⟨g.val.realTranslate (-1), by simpa using g.property.1,
    g.property.2.realTranslate (-1)⟩
  left_inv g := RealBernsteinSpace.ext (by ext x; simp [realTranslate_add])
  right_inv g := RealBernsteinSpace.ext (by ext x; simp [realTranslate_add])
  continuous_toFun := (LipschitzWith.of_dist_le_mul (K := 2) fun g₁ g₂ ↦ by
    change bernsteinDist (ofReal (g₁.val.realTranslate 1)) (ofReal (g₂.val.realTranslate 1)) ≤
      2 * bernsteinDist (ofReal g₁.val) (ofReal g₂.val)
    rw [ofReal_realTranslate, ofReal_realTranslate]
    exact bernsteinDist_translate_le_two_mul (by simp) (ofReal g₁.val) (ofReal g₂.val)).continuous
  continuous_invFun := (LipschitzWith.of_dist_le_mul (K := 2) fun g₁ g₂ ↦ by
    change bernsteinDist (ofReal (g₁.val.realTranslate (-1))) (ofReal (g₂.val.realTranslate (-1))) ≤
      2 * bernsteinDist (ofReal g₁.val) (ofReal g₂.val)
    rw [ofReal_realTranslate, ofReal_realTranslate]
    exact bernsteinDist_translate_le_two_mul (by simp) (ofReal g₁.val) (ofReal g₂.val)).continuous

@[simp, grind =]
theorem realBernsteinShift_coe_apply {I : Set ℝ} (g : RealBernsteinSpace I) (x : ℝ) :
    (realBernsteinShift I g).val x = g.val (x + 1) := by rfl

@[simp, grind =]
theorem realBernsteinShift_symm_coe_apply {I : Set ℝ} (g : RealBernsteinSpace I) (x : ℝ) :
    ((realBernsteinShift I).symm g).val x = g.val (x - 1) := by
  change (g.val.realTranslate (-1)) x = g.val (x - 1); simp [sub_eq_add_neg]

@[simp]
theorem realBernsteinShift_iterate_coe_apply {I : Set ℝ} (n : ℕ) (g : RealBernsteinSpace I)
    (x : ℝ) : ((realBernsteinShift I)^[n] g).val x = g.val (x + (n : ℝ)) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
      exact (congrArg (fun h : RealBernsteinSpace I ↦ h.val x)
        (Function.iterate_succ_apply' (realBernsteinShift I) n g)).trans
        ((ih (x + 1)).trans (by congr 1; push_cast; ring))

end BoundedContinuousFunction
