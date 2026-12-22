module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.Density
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.Uniform.AddCircle

import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.MetricSpace.UniformConvergence
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Map
import TauCeti.Probability.Distributions.Gaussian.PDF

/-!
# Multivariate Torus Fourier Criteria and High-Dispersion Equidistribution

This module develops Fourier weak-convergence criteria on the multivariate unit additive torus
`UnitAddTorus d`, the almost-everywhere continuous box-chart pushforward to half-open boxes
`[0, p)^d`, and high-dispersion random-scaling equidistribution theorems (Engel; Billingsley)
for real random variables whose characteristic functions vanish at infinity:

1. **Multivariate torus Haar probability and Fourier weak convergence**: the product Haar
   probability measure `ProbabilityTheory.unitTorusHaar` on `UnitAddTorus d` (`[Fintype d]`), its
   Fourier monomial moments `ProbabilityTheory.integral_mFourier_unitTorusHaar`, the Stone–
   Weierstrass characterization
   `MeasureTheory.ProbabilityMeasure.tendsto_iff_forall_integral_mFourier_tendsto` of weak
   convergence along arbitrary filters via `UnitAddTorus.mFourier`, convergence to Haar probability
   `MeasureTheory.ProbabilityMeasure.tendsto_unitTorusHaar_iff`, and moment uniqueness
   `MeasureTheory.ProbabilityMeasure.ext_of_forall_integral_mFourier_eq`.
2. **Positive-period modular reduction and torus-to-box chart transport**: the positive-period
   fractional-part reduction `Real.modPos p x = p * Int.fract (x / p)` on `[0, p)`, the measurable
   box chart `ProbabilityTheory.unitTorusToBox` mapping `UnitAddTorus d` onto `[0, p)^d`, the
   pushforward uniform box law `ProbabilityTheory.uniformBoxProbabilityMeasure`, pushforward
   identification
   `(unitTorusHaar d).map (unitTorusToBox d p) = Measure.pi (fun _ ↦ uniformMeasure 0 p)`, seam
   discontinuity locus control and `unitTorusHaar d`-almost-everywhere continuity, weak-limit
   pushforward along arbitrary filters (`ProbabilityMeasure.tendsto_map_unitTorusToBox`), and
   Weyl's criterion in distribution on `[0, p)^d` and `[0, 1)^d`.
3. **Vanishing characteristic functions and high-dispersion random scaling**: equivalence between
   `cocompact ℝ`, `comap abs atTop`, and `atTop`/`atBot` decay of `charFun μ`; Riemann–Lebesgue
   vanishing for `HasPDF` laws and nonnegative normalized `SchwartzMap ℝ ℝ` densities; and the
   multivariate random-scaling equidistribution theorem showing that
   `fun ω i ↦ Real.modPos p (x₀ t i + g i t * X ω)` (and `Int.fract (x₀ t i + g i t * X ω)`)
   converges in distribution to `(uniformMeasure 0 p)^d` whenever `charFun (P.map X) → 0` at
   infinity and `|∑ i, (m i : ℝ) * g i t| → ∞` for every nonzero integer frequency `m : d → ℤ`.
4. **Domain-authentic positive and hypothesis-sharpness witnesses**: planar equidistribution of
   `(Int.fract (t * x), Int.fract (t ^ 2 * x))` and `(Int.fract (t * x), Int.fract (√2 * t * x))`
   under standard Gaussian and normalized Gaussian Schwartz laws, failure for degenerate `X = 0`
   (necessity of vanishing characteristic function), and failure for collinear scaling `(t, t)`
   supported on the diagonal of `ℝ²` for every random variable `X` (necessity of frequency
   divergence).

## Main declarations

* `ProbabilityTheory.unitTorusHaar`, `ProbabilityTheory.integral_mFourier_unitTorusHaar`:
  canonical Haar probability measure on `UnitAddTorus d` and its Fourier monomial integrals.
* `MeasureTheory.ProbabilityMeasure.tendsto_iff_forall_integral_mFourier_tendsto`,
  `MeasureTheory.ProbabilityMeasure.tendsto_unitTorusHaar_iff`,
  `MeasureTheory.ProbabilityMeasure.ext_of_forall_integral_mFourier_eq`:
  multivariate torus Fourier weak-convergence criterion and uniqueness.
* `Real.modPos`, `ProbabilityTheory.unitTorusToBox`,
  `ProbabilityTheory.uniformBoxProbabilityMeasure`,
  `ProbabilityTheory.map_unitTorusToBox_unitTorusHaar`,
  `ProbabilityTheory.ae_continuousAt_unitTorusToBox`,
  `MeasureTheory.ProbabilityMeasure.tendsto_map_unitTorusToBox`,
  `ProbabilityTheory.tendsto_modPos_of_weyl`,
  `ProbabilityTheory.tendstoInDistribution_modPos_of_weyl`,
  `ProbabilityTheory.tendsto_fract_of_weyl`,
  `ProbabilityTheory.tendstoInDistribution_fract_of_weyl`:
  modular reduction on `[0, p)`, torus-to-box chart pushforward, and Weyl's criterion in
  distribution.
* `ProbabilityTheory.tendsto_charFun_cocompact_iff_comap_abs`,
  `ProbabilityTheory.tendsto_charFun_cocompact_iff_atBot_and_atTop`,
  `ProbabilityTheory.tendsto_charFun_cocompact_of_hasPDF`,
  `ProbabilityTheory.isProbabilityMeasure_withDensity_schwartz`,
  `ProbabilityTheory.tendsto_charFun_withDensity_schwartz_cocompact`,
  `ProbabilityTheory.tendsto_modPos_add_mul_of_tendsto_charFun_zero`,
  `ProbabilityTheory.tendstoInDistribution_modPos_add_mul_of_tendsto_charFun_zero`,
  `ProbabilityTheory.tendsto_fract_add_mul_of_tendsto_charFun_zero`,
  `ProbabilityTheory.tendstoInDistribution_fract_add_mul_of_tendsto_charFun_zero`,
  `ProbabilityTheory.tendstoInDistribution_fract_add_mul_atTop_of_hasPDF`:
  Riemann–Lebesgue vanishing for `HasPDF` and Schwartz densities, and high-dispersion
  random-scaling equidistribution.
* `ProbabilityTheory.tendstoInDistribution_fract_gaussian_linear_sq`,
  `ProbabilityTheory.tendstoInDistribution_fract_gaussian_irrational_pair`,
  `ProbabilityTheory.schwartzGaussianPDF`,
  `ProbabilityTheory.tendstoInDistribution_fract_schwartzGaussian_linear_sq`,
  `ProbabilityTheory.not_tendsto_fract_mul_zero_uniformMeasure`,
  `ProbabilityTheory.not_tendsto_fract_diagonal_pi_uniformMeasure`:
  positive Gaussian/Schwartz witnesses and sharpness counterexamples.

## References

* Shilun Li, *Dynamics and Probability in the Toss of a Coin with Symmetric Inhomogeneous
  Density*, arXiv:2310.02662 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open BoundedContinuousFunction Filter Function MeasureTheory ProbabilityTheory Set
open TauCeti.Probability
open scoped ENNReal FourierTransform NNReal Real SchwartzMap Topology

/-! ### 1. Multivariate Torus Haar Measure and Fourier Weak-Convergence Criteria -/

namespace ProbabilityTheory

/-- Canonical Haar probability measure on the `d`-dimensional unit additive torus
`UnitAddTorus d = (d → AddCircle (1 : ℝ))`, defined as the finite product of normalized circle Haar
measures `AddCircle.haarAddCircle`. Defining this measure explicitly avoids polluting public scopes
with a `MeasureSpace UnitAddCircle` instance. -/
noncomputable def unitTorusHaar (d : Type*) [Fintype d] : Measure (UnitAddTorus d) :=
  Measure.pi fun _ : d ↦ AddCircle.haarAddCircle

/-- Definitional unfolding of `ProbabilityTheory.unitTorusHaar`. -/
theorem unitTorusHaar_def (d : Type*) [Fintype d] :
    unitTorusHaar d = Measure.pi fun _ : d ↦ AddCircle.haarAddCircle := rfl

/-- `ProbabilityTheory.unitTorusHaar d` is a probability measure for every finite index type `d`. -/
instance isProbabilityMeasure_unitTorusHaar (d : Type*) [Fintype d] :
    IsProbabilityMeasure (unitTorusHaar d) := by
  rw [unitTorusHaar_def]
  infer_instance

private lemma integral_fourier_haarAddCircle_unit (k : ℤ) :
    ∫ x : UnitAddCircle, AddCircle.fourier (T := (1 : ℝ)) k x ∂AddCircle.haarAddCircle =
      if k = 0 then 1 else 0 := by
  have h := (orthonormal_iff_ite.mp (AddCircle.orthonormal_fourier (T := (1 : ℝ)))) 0 k
  rw [AddCircle.fourierLp, AddCircle.fourierLp] at h
  simpa [ContinuousMap.inner_toLp, AddCircle.fourier_zero, map_one, mul_one,
    eq_comm (a := (0 : ℤ))] using h

/-- The integral of the multivariate Fourier monomial `UnitAddTorus.mFourier m` against
`unitTorusHaar d` equals `1` at the zero frequency `m = 0` and `0` at every nonzero frequency
`m ≠ 0`. -/
@[simp, grind =]
theorem integral_mFourier_unitTorusHaar {d : Type*} [Fintype d] (m : d → ℤ) :
    ∫ x : UnitAddTorus d, UnitAddTorus.mFourier m x ∂unitTorusHaar d =
      if m = 0 then 1 else 0 := by
  rw [unitTorusHaar_def]
  change ∫ x : d → UnitAddCircle, (∏ i : d, AddCircle.fourier (T := (1 : ℝ)) (m i) (x i))
      ∂Measure.pi (fun _ : d ↦ AddCircle.haarAddCircle) =
    if m = 0 then 1 else 0
  rw [integral_fintype_prod_eq_prod (fun i (x : UnitAddCircle) ↦ AddCircle.fourier (T :=
    (1 : ℝ)) (m i) x)]
  simp_rw [integral_fourier_haarAddCircle_unit]
  by_cases hm : m = 0
  · subst hm
    simp
  · simp only [hm, ite_false]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hm
    have hi0 : m i ≠ 0 := hi
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi0)

end ProbabilityTheory

namespace MeasureTheory.ProbabilityMeasure

section TorusFourier

variable {d ι : Type*} [Fintype d] {L : Filter ι}
  {μs : ι → ProbabilityMeasure (UnitAddTorus d)} {μ : ProbabilityMeasure (UnitAddTorus d)}

/-- **Multivariate torus Fourier weak-convergence criterion**: probability measures `μs` on
`UnitAddTorus d` converge weakly to `μ` along an arbitrary filter `L` if and only if all integer
lattice Fourier moments `∫ x, UnitAddTorus.mFourier m x ∂(μs k)` converge to
`∫ x, UnitAddTorus.mFourier m x ∂μ`. -/
theorem tendsto_iff_forall_integral_mFourier_tendsto :
    Tendsto μs L (𝓝 μ) ↔ ∀ m : d → ℤ,
      Tendsto (fun k ↦ ∫ x, UnitAddTorus.mFourier m x ∂(μs k : Measure (UnitAddTorus d))) L
        (𝓝 (∫ x, UnitAddTorus.mFourier m x ∂(μ : Measure (UnitAddTorus d)))) := by
  constructor
  · intro h m
    exact (tendsto_iff_forall_integral_rclike_tendsto ℂ).1 h
      (BoundedContinuousFunction.mkOfCompact (UnitAddTorus.mFourier m))
  · intro h
    have hint (f : C(UnitAddTorus d, ℂ)) (ρ : ProbabilityMeasure (UnitAddTorus d)) :
        Integrable (fun x ↦ f x) (ρ : Measure (UnitAddTorus d)) :=
      Integrable.of_bound f.continuous.aestronglyMeasurable ‖f‖
        (ae_of_all _ f.norm_coe_le_norm)
    have hLip (ρ : ProbabilityMeasure (UnitAddTorus d)) :
        LipschitzWith 1
          (fun f : C(UnitAddTorus d, ℂ) ↦ ∫ x, f x ∂(ρ : Measure (UnitAddTorus d))) := by
      apply LipschitzWith.of_dist_le_mul
      intro f g
      rw [dist_eq_norm, ← integral_sub (hint f ρ) (hint g ρ)]
      simpa only [NNReal.coe_one, one_mul, dist_eq_norm, probReal_univ, mul_one,
        sub_apply] using
        norm_integral_le_of_norm_le_const (μ := (ρ : Measure (UnitAddTorus d)))
          (ae_of_all _ fun x ↦ (f - g).norm_coe_le_norm x)
    let S : Submodule ℂ C(UnitAddTorus d, ℂ) :=
      { carrier := {f | Tendsto (fun k ↦ ∫ x, f x ∂(μs k : Measure (UnitAddTorus d))) L
          (𝓝 (∫ x, f x ∂(μ : Measure (UnitAddTorus d))))}
        zero_mem' := by simpa using (tendsto_const_nhds : Tendsto (fun _ : ι ↦ (0 : ℂ)) L (𝓝 0))
        add_mem' := by
          intro f g hf hg
          simpa only [mem_ofPred_eq, FunLike.coe_add, Pi.add_apply,
            integral_add (hint f _) (hint g _)] using hf.add hg
        smul_mem' := by
          intro c f hf
          simpa only [mem_ofPred_eq, FunLike.coe_smul, Pi.smul_apply, integral_smul] using
            hf.const_smul c }
    have hclosed : IsClosed (S : Set C(UnitAddTorus d, ℂ)) :=
      (LipschitzWith.uniformEquicontinuous _ 1 (fun k ↦ hLip (μs k))).equicontinuous
        |>.isClosed_setOfPred_tendsto (hLip μ).continuous
    have hspan : Submodule.span ℂ (range (UnitAddTorus.mFourier (d := d))) ≤ S := by
      apply Submodule.span_le.mpr
      rintro _ ⟨m, rfl⟩
      exact h m
    have htop := (Submodule.span ℂ (range (UnitAddTorus.mFourier (d := d))))
      |>.topologicalClosure_minimal hspan hclosed
    rw [UnitAddTorus.span_mFourier_closure_eq_top] at htop
    apply (tendsto_iff_forall_integral_rclike_tendsto ℂ).2
    intro f
    exact htop (Submodule.mem_top : f.toContinuousMap ∈ (⊤ : Submodule ℂ C(UnitAddTorus d, ℂ)))

/-- **Weyl weak-convergence criterion on `UnitAddTorus d`**: probability measures `μs` on
`UnitAddTorus d` converge weakly along `L` to the normalized Haar probability measure
`(unitTorusHaar d).toProbabilityMeasure` if and only if every nonzero Fourier moment `m ≠ 0`
converges to `0`. -/
theorem tendsto_unitTorusHaar_iff :
    Tendsto μs L (𝓝 (unitTorusHaar d).toProbabilityMeasure) ↔ ∀ m : d → ℤ, m ≠ 0 →
      Tendsto (fun k ↦ ∫ x, UnitAddTorus.mFourier m x ∂(μs k : Measure (UnitAddTorus d))) L
        (𝓝 0) := by
  rw [tendsto_iff_forall_integral_mFourier_tendsto]
  simp only [Measure.coe_toProbabilityMeasure, integral_mFourier_unitTorusHaar]
  constructor
  · intro h m hm
    simpa [hm] using h m
  · intro h m
    by_cases hm : m = 0
    · subst m
      simpa [UnitAddTorus.mFourier_zero] using
        (tendsto_const_nhds : Tendsto (fun _ : ι ↦ (1 : ℂ)) L (𝓝 1))
    · simpa [hm] using h m hm

/-- **Fourier uniqueness on `UnitAddTorus d`**: a Borel probability measure on `UnitAddTorus d` is
uniquely determined by its multivariate integer Fourier moments. -/
theorem ext_of_forall_integral_mFourier_eq {ν : ProbabilityMeasure (UnitAddTorus d)}
    (h : ∀ m : d → ℤ, ∫ x, UnitAddTorus.mFourier m x ∂(μ : Measure (UnitAddTorus d)) =
      ∫ x, UnitAddTorus.mFourier m x ∂(ν : Measure (UnitAddTorus d))) :
    μ = ν := by
  have hlim : Tendsto (fun _ : ℕ ↦ μ) atTop (𝓝 ν) :=
    tendsto_iff_forall_integral_mFourier_tendsto.2 fun m ↦ by
      simpa only [h m] using tendsto_const_nhds
  exact tendsto_nhds_unique tendsto_const_nhds hlim

end TorusFourier

end MeasureTheory.ProbabilityMeasure

/-! ### 2. Positive-Period Modular Reduction and Torus-to-Box Chart Bridge -/

namespace Real

/-- Positive-period canonical representative in `[0, p)` modulo `p`, defined as
`p * Int.fract (x / p)`. At `p = 1` this reduces to `Int.fract x`; at `p = 0` it evaluates to
`0`. -/
noncomputable def modPos (p x : ℝ) : ℝ :=
  p * Int.fract (x / p)

/-- Definitional unfolding of `Real.modPos`. -/
theorem modPos_def (p x : ℝ) : modPos p x = p * Int.fract (x / p) := rfl

@[simp, grind =]
theorem modPos_one (x : ℝ) : modPos 1 x = Int.fract x := by
  simp [modPos_def]

@[simp, grind =]
theorem modPos_zero_left (x : ℝ) : modPos 0 x = 0 := by
  simp [modPos_def]

@[simp, grind =]
theorem modPos_zero_right (p : ℝ) : modPos p 0 = 0 := by
  simp [modPos_def]

/-- For `0 ≤ p`, `Real.modPos p x` is nonnegative. -/
theorem modPos_nonneg {p : ℝ} (hp : 0 ≤ p) (x : ℝ) : 0 ≤ modPos p x :=
  mul_nonneg hp (Int.fract_nonneg (x / p))

/-- For `0 < p`, `Real.modPos p x < p`. -/
theorem modPos_lt {p : ℝ} (hp : 0 < p) (x : ℝ) : modPos p x < p := by
  simpa only [modPos_def, mul_one] using mul_lt_mul_of_pos_left (Int.fract_lt_one (x / p)) hp

/-- For `0 < p`, `Real.modPos p x` belongs to the half-open interval `[0, p)`. -/
theorem modPos_mem_Ico {p : ℝ} (hp : 0 < p) (x : ℝ) : modPos p x ∈ Ico 0 p :=
  ⟨modPos_nonneg hp.le x, modPos_lt hp x⟩

/-- If `x ∈ [0, p)` (which implicitly forces `0 < p`), `Real.modPos p x = x`. -/
theorem modPos_eq_self {p x : ℝ} (hx : x ∈ Ico 0 p) : modPos p x = x := by
  have hp : 0 < p := lt_of_le_of_lt hx.1 hx.2
  have hdiv : x / p ∈ Ico (0 : ℝ) 1 :=
    ⟨div_nonneg hx.1 hp.le, (div_lt_one hp).2 hx.2⟩
  rw [modPos_def, Int.fract_eq_self.2 hdiv, mul_div_cancel₀ x hp.ne']

@[simp, grind =]
theorem modPos_modPos {p : ℝ} (hp : 0 < p) (x : ℝ) : modPos p (modPos p x) = modPos p x :=
  modPos_eq_self (modPos_mem_Ico hp x)

/-- Translation invariance of `Real.modPos p` by integer multiples of `p` (`0 < p`). -/
@[simp, grind =]
theorem modPos_add_int_mul {p : ℝ} (hp : 0 < p) (x : ℝ) (k : ℤ) :
    modPos p (x + (k : ℝ) * p) = modPos p x := by
  have hdiv : (x + (k : ℝ) * p) / p = x / p + k := by field_simp [hp.ne']
  rw [modPos_def, modPos_def, hdiv, Int.fract_add_intCast]

/-- Dividing `Real.modPos p x` by `p > 0` recovers `Int.fract (x / p)`. -/
@[simp, grind =]
theorem modPos_div {p : ℝ} (hp : 0 < p) (x : ℝ) :
    modPos p x / p = Int.fract (x / p) :=
  mul_div_cancel_left₀ (Int.fract (x / p)) hp.ne'

/-- Quotient projection of `Real.modPos p x / p` to `UnitAddCircle` coincides with `(x / p : ℝ)`
whenever `0 < p`. -/
@[grind =]
theorem coe_modPos_div_unitAddCircle {p : ℝ} (hp : 0 < p) (x : ℝ) :
    ((modPos p x / p : ℝ) : UnitAddCircle) = ((x / p : ℝ) : UnitAddCircle) := by
  rw [modPos_div hp, AddCircle.coe_fract]

/-- Borel measurability of `Real.modPos p` for every real period parameter `p`. -/
@[fun_prop]
theorem measurable_modPos (p : ℝ) : Measurable (modPos p) := by
  unfold modPos
  exact measurable_const.mul (measurable_fract.comp (measurable_id.div_const p))

/-- Bridge between `fourier` on `UnitAddCircle` and the `p`-periodic complex exponential evaluated
at `Real.modPos p x`. -/
theorem fourier_modPos {p : ℝ} (hp : 0 < p) (m : ℤ) (x : ℝ) :
    AddCircle.fourier (T := (1 : ℝ)) m ((modPos p x / p : ℝ) : UnitAddCircle) =
      Complex.exp (2 * Real.pi * Complex.I * (m : ℝ) * (x / p)) := by
  rw [coe_modPos_div_unitAddCircle hp, AddCircle.fourier_coe_apply]
  congr 1
  push_cast
  ring

/-- Complex exponential periodicity of `Real.modPos p`: for `0 < p` and `m : ℤ`, replacing `x` by
`Real.modPos p x` leaves `exp (2 * π * I * m * (x / p))` unchanged. -/
theorem exp_two_pi_I_div_modPos {p : ℝ} (hp : 0 < p) (m : ℤ) (x : ℝ) :
    Complex.exp (2 * Real.pi * Complex.I * (m : ℝ) * (modPos p x / p)) =
      Complex.exp (2 * Real.pi * Complex.I * (m : ℝ) * (x / p)) := by
  have h1 : AddCircle.fourier (T := (1 : ℝ)) m ((modPos p x / p : ℝ) : UnitAddCircle) =
      Complex.exp (2 * Real.pi * Complex.I * (m : ℝ) * (modPos p x / p)) := by
    rw [AddCircle.fourier_coe_apply]
    congr 1
    push_cast
    ring
  rw [← h1, fourier_modPos hp]

end Real

namespace ProbabilityTheory

/-- Coordinatewise half-open box chart mapping `z : UnitAddTorus d` into `[0, p)^d ⊆ (d → ℝ)` by
scaling each canonical `[0, 1)` representative `AddCircle.equivIco 1 0 (z i)` by `p`. -/
noncomputable def unitTorusToBox (d : Type*) (p : ℝ) (z : UnitAddTorus d) : d → ℝ :=
  fun i ↦ p * (AddCircle.equivIco (1 : ℝ) 0 (z i) : ℝ)

/-- Definitional unfolding of `ProbabilityTheory.unitTorusToBox`. -/
theorem unitTorusToBox_def (d : Type*) (p : ℝ) (z : UnitAddTorus d) :
    unitTorusToBox d p z = fun i ↦ p * (AddCircle.equivIco (1 : ℝ) 0 (z i) : ℝ) := rfl

@[simp, grind =]
theorem unitTorusToBox_apply (d : Type*) (p : ℝ) (z : UnitAddTorus d) (i : d) :
    unitTorusToBox d p z i = p * (AddCircle.equivIco (1 : ℝ) 0 (z i) : ℝ) := rfl

/-- For `0 < p`, every coordinate of `unitTorusToBox d p z` lies in `[0, p)`. -/
theorem unitTorusToBox_mem_Ico {d : Type*} {p : ℝ} (hp : 0 < p) (z : UnitAddTorus d) (i : d) :
    unitTorusToBox d p z i ∈ Ico 0 p := by
  have hz : (AddCircle.equivIco (1 : ℝ) 0 (z i) : ℝ) ∈ Ico 0 (0 + 1) :=
    (AddCircle.equivIco (1 : ℝ) 0 (z i)).property
  have hz0 : 0 ≤ (AddCircle.equivIco (1 : ℝ) 0 (z i) : ℝ) := hz.1
  have hz1 : (AddCircle.equivIco (1 : ℝ) 0 (z i) : ℝ) < 1 := by linarith [hz.2]
  rw [unitTorusToBox_apply]
  exact ⟨mul_nonneg hp.le hz0, by simpa only [mul_one] using mul_lt_mul_of_pos_left hz1 hp⟩

/-- Evaluating `unitTorusToBox d p` on the scaled torus projection
`i ↦ ((x i / p : ℝ) : UnitAddCircle)` recovers coordinatewise `Real.modPos p (x i)` (valid for all
`p : ℝ`, since at `p = 0` both sides vanish). -/
@[simp]
theorem unitTorusToBox_coe_div (d : Type*) (p : ℝ) (x : d → ℝ) :
    unitTorusToBox d p (fun i ↦ ((x i / p : ℝ) : UnitAddCircle)) =
      fun i ↦ Real.modPos p (x i) := by
  ext i
  rw [unitTorusToBox_apply, Real.modPos_def]
  have h := AddCircle.coe_equivIco_mk_apply (p := (1 : ℝ)) (x i / p)
  simp only [div_one, mul_one] at h
  exact congrArg (p * ·) h

/-- Evaluating `unitTorusToBox d 1` on `i ↦ (x i : UnitAddCircle)` recovers
`i ↦ Int.fract (x i)`. -/
@[simp]
theorem unitTorusToBox_one_coe (d : Type*) (x : d → ℝ) :
    unitTorusToBox d 1 (fun i ↦ (x i : UnitAddCircle)) = fun i ↦ Int.fract (x i) := by
  simpa only [div_one, Real.modPos_one] using unitTorusToBox_coe_div d 1 x

/-- Borel measurability of `ProbabilityTheory.unitTorusToBox d p`. -/
@[fun_prop]
theorem measurable_unitTorusToBox (d : Type*) (p : ℝ) : Measurable (unitTorusToBox d p) := by
  refine Measurable.of_eval fun i ↦ measurable_const.mul ?_
  exact measurable_subtypeVal.comp
    ((AddCircle.measurableEquivIco (1 : ℝ) 0).measurable.comp (measurable_pi_apply i))

private lemma map_coe_equivIco_unit_zero :
    (AddCircle.haarAddCircle : Measure UnitAddCircle).map
        (fun θ : UnitAddCircle ↦ (AddCircle.equivIco (1 : ℝ) 0 θ : ℝ)) =
      uniformMeasure 0 1 := by
  have h01 : (0 : ℝ) + 1 = 1 := zero_add 1
  exact (map_coe_equivIco_haarAddCircle (T := (1 : ℝ)) 0).trans (congrArg (uniformMeasure 0) h01)

private lemma map_scale_haarAddCircle_unit {p : ℝ} (hp : 0 < p) :
    (AddCircle.haarAddCircle : Measure UnitAddCircle).map
        (fun θ : UnitAddCircle ↦ p * (AddCircle.equivIco (1 : ℝ) 0 θ : ℝ)) =
      uniformMeasure 0 p := by
  have hm_ico : Measurable (fun θ : UnitAddCircle ↦ (AddCircle.equivIco (1 : ℝ) 0 θ : ℝ)) :=
    measurable_subtypeVal.comp (AddCircle.measurableEquivIco (1 : ℝ) 0).measurable
  have hm_mul : Measurable (fun u : ℝ ↦ p * u) := measurable_const_mul p
  calc
    (AddCircle.haarAddCircle : Measure UnitAddCircle).map
        (fun θ : UnitAddCircle ↦ p * (AddCircle.equivIco (1 : ℝ) 0 θ : ℝ))
      = ((AddCircle.haarAddCircle : Measure UnitAddCircle).map
          (fun θ : UnitAddCircle ↦ (AddCircle.equivIco (1 : ℝ) 0 θ : ℝ))).map (fun u ↦ p * u) :=
        (Measure.map_map hm_mul hm_ico).symm
    _ = (uniformMeasure 0 1).map (fun u ↦ 0 + (p - 0) * u) := by
        rw [map_coe_equivIco_unit_zero]
        simp [zero_add, sub_zero]
    _ = uniformMeasure 0 p := map_uniformMeasure_affine hp

/-- For `0 < p`, `Measure.pi (fun _ : d ↦ uniformMeasure 0 p)` is a probability measure on
`d → ℝ`. -/
theorem isProbabilityMeasure_pi_uniformMeasure (d : Type*) [Fintype d] {p : ℝ} (hp : 0 < p) :
    IsProbabilityMeasure (Measure.pi fun _ : d ↦ uniformMeasure 0 p) := by
  have : IsProbabilityMeasure (uniformMeasure 0 p) := isProbabilityMeasure_uniformMeasure hp
  infer_instance

/-- Bundled `ProbabilityMeasure (d → ℝ)` for the product uniform law `(uniformMeasure 0 p)^d` with
`0 < p`. -/
noncomputable def uniformBoxProbabilityMeasure (d : Type*) [Fintype d] {p : ℝ} (hp : 0 < p) :
    ProbabilityMeasure (d → ℝ) :=
  ⟨Measure.pi fun _ : d ↦ uniformMeasure 0 p, isProbabilityMeasure_pi_uniformMeasure d hp⟩

/-- Definitional unfolding of `ProbabilityTheory.uniformBoxProbabilityMeasure`. -/
theorem uniformBoxProbabilityMeasure_def (d : Type*) [Fintype d] {p : ℝ} (hp : 0 < p) :
    uniformBoxProbabilityMeasure d hp =
      ⟨Measure.pi fun _ : d ↦ uniformMeasure 0 p,
        isProbabilityMeasure_pi_uniformMeasure d hp⟩ := rfl

@[simp, grind =]
theorem coe_uniformBoxProbabilityMeasure (d : Type*) [Fintype d] {p : ℝ} (hp : 0 < p) :
    ((uniformBoxProbabilityMeasure d hp : ProbabilityMeasure (d → ℝ)) : Measure (d → ℝ)) =
      Measure.pi fun _ : d ↦ uniformMeasure 0 p := rfl

/-- For `0 < p`, pushing `unitTorusHaar d` forward by `unitTorusToBox d p` yields the product
uniform probability law `Measure.pi (fun _ : d ↦ uniformMeasure 0 p)` on `d → ℝ`. -/
theorem map_unitTorusToBox_unitTorusHaar (d : Type*) [Fintype d] {p : ℝ} (hp : 0 < p) :
    (unitTorusHaar d).map (unitTorusToBox d p) =
      Measure.pi fun _ : d ↦ uniformMeasure 0 p := by
  let g : UnitAddCircle → ℝ := fun θ ↦ p * (AddCircle.equivIco (1 : ℝ) 0 θ : ℝ)
  have hm_coord : Measurable g :=
    measurable_const.mul
      (measurable_subtypeVal.comp (AddCircle.measurableEquivIco (1 : ℝ) 0).measurable)
  have : SigmaFinite ((AddCircle.haarAddCircle : Measure UnitAddCircle).map g) := by
    rw [map_scale_haarAddCircle_unit hp]
    infer_instance
  rw [unitTorusHaar_def]
  change (Measure.pi fun _ : d ↦ AddCircle.haarAddCircle).map (fun z i ↦ g (z i)) =
    Measure.pi fun _ : d ↦ uniformMeasure 0 p
  rw [Measure.pi_map_pi (fun _ : d ↦ hm_coord.aemeasurable)]
  simp_rw [g, map_scale_haarAddCircle_unit hp]

/-- Away from the coordinate seam hyperplanes `{z | ∃ i, z i = 0}`, the chart `unitTorusToBox d p`
is continuous at `z`. -/
theorem continuousAt_unitTorusToBox {d : Type*} {p : ℝ} {z : UnitAddTorus d}
    (hz : ∀ i : d, z i ≠ 0) :
    ContinuousAt (unitTorusToBox d p) z := by
  rw [continuousAt_pi]
  intro i
  have hne : z i ≠ ((0 : ℝ) : UnitAddCircle) := by simpa using hz i
  have h1 : ContinuousAt (AddCircle.equivIco (1 : ℝ) 0) (z i) :=
    AddCircle.continuousAt_equivIco (1 : ℝ) 0 hne
  have h2 : ContinuousAt (fun θ : UnitAddCircle ↦ (AddCircle.equivIco (1 : ℝ) 0 θ : ℝ)) (z i) :=
    continuous_subtypeVal.continuousAt.comp h1
  have heval : ContinuousAt (Function.eval i : UnitAddTorus d → UnitAddCircle) z :=
    (continuous_apply i).continuousAt
  have h3 : ContinuousAt (fun w : UnitAddTorus d ↦ (AddCircle.equivIco (1 : ℝ) 0 (w i) : ℝ)) z :=
    ContinuousAt.comp (g := fun θ : UnitAddCircle ↦ (AddCircle.equivIco (1 : ℝ) 0 θ : ℝ))
      (f := (Function.eval i : UnitAddTorus d → UnitAddCircle)) h2 heval
  exact continuousAt_const.mul h3

/-- The discontinuity locus of `unitTorusToBox d p` is contained in the finite union of coordinate
seam hyperplanes `⋃ i : d, {z | z i = 0}`. -/
theorem compl_continuousAt_unitTorusToBox_subset (d : Type*) (p : ℝ) :
    {z : UnitAddTorus d | ¬ ContinuousAt (unitTorusToBox d p) z} ⊆
      ⋃ i : d, {z : UnitAddTorus d | z i = 0} := by
  intro z hz
  by_contra hnot
  simp only [mem_iUnion, mem_ofPred_eq, not_exists] at hnot
  exact hz (continuousAt_unitTorusToBox hnot)

private lemma haarAddCircle_singleton_zero :
    (AddCircle.haarAddCircle : Measure UnitAddCircle) {0} = 0 := by
  have hm : Measurable (fun θ : UnitAddCircle ↦ (AddCircle.equivIco (1 : ℝ) 0 θ : ℝ)) :=
    measurable_subtypeVal.comp (AddCircle.measurableEquivIco (1 : ℝ) 0).measurable
  have hsub : ({(0 : UnitAddCircle)} : Set UnitAddCircle) ⊆
      (fun θ : UnitAddCircle ↦ (AddCircle.equivIco (1 : ℝ) 0 θ : ℝ)) ⁻¹' {(0 : ℝ)} := by
    intro θ hθ
    rw [mem_singleton_iff] at hθ
    subst hθ
    rw [mem_preimage, mem_singleton_iff, ← AddCircle.coe_zero (1 : ℝ)]
    exact AddCircle.equivIco_coe_of_mem (by simp)
  refine measure_mono_null hsub ?_
  rw [← Measure.map_apply hm (measurableSet_singleton 0), map_coe_equivIco_unit_zero,
    uniformMeasure_apply]
  have hempty : ({(0 : ℝ)} : Set ℝ) ∩ Ioc 0 1 = ∅ := by ext x; simp
  rw [hempty, measure_empty, mul_zero]

/-- The coordinate seam union `⋃ i : d, {z | z i = 0}` has `unitTorusHaar d`-measure zero. -/
theorem unitTorusHaar_iUnion_coord_eq_zero (d : Type*) [Fintype d] :
    unitTorusHaar d (⋃ i : d, {z : UnitAddTorus d | z i = 0}) = 0 := by
  have : Countable d := Finite.to_countable
  refine measure_iUnion_null fun i ↦ ?_
  rw [unitTorusHaar_def]
  exact Measure.pi_eval_preimage_null (fun _ : d ↦ AddCircle.haarAddCircle)
    haarAddCircle_singleton_zero

/-- The box chart `unitTorusToBox d p` is continuous at `unitTorusHaar d`-almost every point of
`UnitAddTorus d`. -/
theorem ae_continuousAt_unitTorusToBox (d : Type*) [Fintype d] (p : ℝ) :
    ∀ᵐ z ∂unitTorusHaar d, ContinuousAt (unitTorusToBox d p) z := by
  rw [ae_iff]
  exact measure_mono_null (compl_continuousAt_unitTorusToBox_subset d p)
    (unitTorusHaar_iUnion_coord_eq_zero d)

end ProbabilityTheory

namespace MeasureTheory.ProbabilityMeasure

/-- Pushing forward a family of probability measures on `UnitAddTorus d` that converges weakly to
`unitTorusHaar d` along *any* filter `L` by the a.e.-continuous chart `unitTorusToBox d p` (`0 < p`)
yields weak convergence to `uniformBoxProbabilityMeasure d hp` on `d → ℝ`.

Because `ProbabilityMeasure (UnitAddTorus d)` is metrizable (hence Fréchet–Urysohn), the sequential
Mann–Wald–Rubin continuous mapping theorem promotes to continuity of the pushforward map
`ν ↦ ν.map (unitTorusToBox d p)` at `(unitTorusHaar d).toProbabilityMeasure`, requiring no
countability assumption on the index filter `L`. -/
theorem tendsto_map_unitTorusToBox {d ι : Type*} [Fintype d] {p : ℝ} (hp : 0 < p)
    {L : Filter ι} {μs : ι → ProbabilityMeasure (UnitAddTorus d)}
    (hlim : Tendsto μs L (𝓝 (unitTorusHaar d).toProbabilityMeasure)) :
    Tendsto (fun k ↦ (μs k).map (unitTorusToBox d p)) L
      (𝓝 (uniformBoxProbabilityMeasure d hp)) := by
  let μ₀ : ProbabilityMeasure (UnitAddTorus d) := (unitTorusHaar d).toProbabilityMeasure
  have hcontAt : ContinuousAt
      (fun ν : ProbabilityMeasure (UnitAddTorus d) ↦ ν.map (unitTorusToBox d p)) μ₀ := by
    rw [ContinuousAt, tendsto_nhds_iff_seq_tendsto]
    intro u hu
    exact ProbabilityMeasure.tendsto_map_of_ae_continuousAt hu
      (fun _ ↦ (measurable_unitTorusToBox d p).aemeasurable)
      (by simpa [μ₀] using ae_continuousAt_unitTorusToBox d p)
  have hmap_eq : μ₀.map (unitTorusToBox d p) = uniformBoxProbabilityMeasure d hp := by
    apply ProbabilityMeasure.toMeasure_injective
    simpa [μ₀] using map_unitTorusToBox_unitTorusHaar d hp
  rw [← hmap_eq]
  exact hcontAt.tendsto.comp hlim

end MeasureTheory.ProbabilityMeasure

namespace ProbabilityTheory

section WeylBox

variable {d ι Ω : Type*} [Fintype d] [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {L : Filter ι}

private lemma mFourier_coe_div_eq_exp_sum {p : ℝ} (m : d → ℤ) (y : d → ℝ) :
    UnitAddTorus.mFourier m (fun i ↦ ((y i / p : ℝ) : UnitAddCircle)) =
      Complex.exp (2 * Real.pi * Complex.I * ∑ i : d, (m i : ℝ) * (y i / p)) := by
  change (∏ i : d, AddCircle.fourier (T := (1 : ℝ)) (m i) ((y i / p : ℝ) : UnitAddCircle)) = _
  simp_rw [AddCircle.fourier_coe_apply]
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- **Weyl's criterion for modular reduction in `[0, p)^d` (`ProbabilityMeasure` form)**: if
`Y : ι → Ω → d → ℝ` is `P`-almost-everywhere measurable for each index, `0 < p`, and for every
nonzero `m : d → ℤ` the exponential moments
`∫ ω, exp (2 * π * I * ∑ i, (m i : ℝ) * (Y k ω i / p)) ∂P` converge to `0` along `L`, then the laws
of `fun ω i ↦ Real.modPos p (Y k ω i)` converge weakly to `uniformBoxProbabilityMeasure d hp`. -/
theorem tendsto_modPos_of_weyl {Y : ι → Ω → d → ℝ} {p : ℝ} (hp : 0 < p)
    (hY : ∀ k, AEMeasurable (Y k) P)
    (hweyl : ∀ m : d → ℤ, m ≠ 0 →
      Tendsto (fun k ↦ ∫ ω,
        Complex.exp (2 * Real.pi * Complex.I * ∑ i : d, (m i : ℝ) * (Y k ω i / p)) ∂P) L (𝓝 0)) :
    Tendsto (fun k ↦ (P.map fun ω i ↦ Real.modPos p (Y k ω i)).toProbabilityMeasure) L
      (𝓝 (uniformBoxProbabilityMeasure d hp)) := by
  let proj : (d → ℝ) → UnitAddTorus d := fun y i ↦ ((y i / p : ℝ) : UnitAddCircle)
  have hproj : Measurable proj :=
    Measurable.of_eval fun i ↦
      AddCircle.measurable_mk'.comp
        ((measurable_id.div_const p).comp (measurable_pi_apply i))
  have hZ (k : ι) : AEMeasurable (proj ∘ Y k) P := hproj.comp_aemeasurable (hY k)
  let μs : ι → ProbabilityMeasure (UnitAddTorus d) := fun k ↦
    (P.map (proj ∘ Y k)).toProbabilityMeasure
  have htorus : Tendsto μs L (𝓝 (unitTorusHaar d).toProbabilityMeasure) := by
    rw [ProbabilityMeasure.tendsto_unitTorusHaar_iff]
    intro m hm
    refine (hweyl m hm).congr fun k ↦ ?_
    have hint := integral_map (hZ k) (UnitAddTorus.mFourier m).continuous.aestronglyMeasurable
    simpa only [μs, Measure.coe_toProbabilityMeasure, Function.comp_apply, proj,
      mFourier_coe_div_eq_exp_sum] using hint.symm
  have hbox := ProbabilityMeasure.tendsto_map_unitTorusToBox hp htorus
  refine hbox.congr fun k ↦ ?_
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map, μs, Measure.coe_toProbabilityMeasure]
  rw [AEMeasurable.map_map_of_aemeasurable (measurable_unitTorusToBox d p).aemeasurable (hZ k)]
  refine congrArg (P.map ·) (funext fun ω ↦ ?_)
  simpa only [Function.comp_apply, proj] using unitTorusToBox_coe_div d p (Y k ω)

/-- **Weyl's criterion in distribution on `[0, p)^d` (`TendstoInDistribution` form)**: under the
hypotheses of `tendsto_modPos_of_weyl`, `fun ω i ↦ Real.modPos p (Y k ω i)` converges in
distribution along `L` to the identity random vector under
`uniformBoxProbabilityMeasure d hp`. -/
theorem tendstoInDistribution_modPos_of_weyl {Y : ι → Ω → d → ℝ} {p : ℝ} (hp : 0 < p)
    (hY : ∀ k, AEMeasurable (Y k) P)
    (hweyl : ∀ m : d → ℤ, m ≠ 0 →
      Tendsto (fun k ↦ ∫ ω,
        Complex.exp (2 * Real.pi * Complex.I * ∑ i : d, (m i : ℝ) * (Y k ω i / p)) ∂P) L (𝓝 0)) :
    TendstoInDistribution (fun k ω i ↦ Real.modPos p (Y k ω i)) L id
      (fun _ ↦ P) (uniformBoxProbabilityMeasure d hp : Measure (d → ℝ)) := by
  have hm_mod : Measurable (fun y : d → ℝ ↦ fun i ↦ Real.modPos p (y i)) :=
    Measurable.of_eval fun i ↦ (Real.measurable_modPos p).comp (measurable_pi_apply i)
  refine ⟨fun k ↦ hm_mod.comp_aemeasurable (hY k), measurable_id.aemeasurable, ?_⟩
  have hlim := tendsto_modPos_of_weyl hp hY hweyl
  have hid : ((uniformBoxProbabilityMeasure d hp : Measure (d → ℝ)).map id).toProbabilityMeasure =
      uniformBoxProbabilityMeasure d hp :=
    ProbabilityMeasure.toMeasure_injective Measure.map_id
  change Tendsto (fun k ↦ (P.map fun ω i ↦ Real.modPos p (Y k ω i)).toProbabilityMeasure) L
    (𝓝 ((uniformBoxProbabilityMeasure d hp : Measure (d → ℝ)).map id).toProbabilityMeasure)
  rwa [hid]

/-- **Weyl's criterion for fractional parts in `[0, 1)^d` (`ProbabilityMeasure` form)**. -/
theorem tendsto_fract_of_weyl {Y : ι → Ω → d → ℝ} (hY : ∀ k, AEMeasurable (Y k) P)
    (hweyl : ∀ m : d → ℤ, m ≠ 0 →
      Tendsto (fun k ↦ ∫ ω,
        Complex.exp (2 * Real.pi * Complex.I * ∑ i : d, (m i : ℝ) * Y k ω i) ∂P) L (𝓝 0)) :
    Tendsto (fun k ↦ (P.map fun ω i ↦ Int.fract (Y k ω i)).toProbabilityMeasure) L
      (𝓝 (Measure.pi fun _ : d ↦ uniformMeasure 0 1).toProbabilityMeasure) := by
  have h := tendsto_modPos_of_weyl (p := 1) zero_lt_one hY (by simpa only [div_one] using hweyl)
  have heq : uniformBoxProbabilityMeasure d zero_lt_one =
      (Measure.pi fun _ : d ↦ uniformMeasure 0 1).toProbabilityMeasure :=
    ProbabilityMeasure.toMeasure_injective rfl
  rw [heq] at h
  simpa only [Real.modPos_one] using h

/-- **Weyl's criterion in distribution on `[0, 1)^d` (`TendstoInDistribution` form)**. -/
theorem tendstoInDistribution_fract_of_weyl {Y : ι → Ω → d → ℝ} (hY : ∀ k, AEMeasurable (Y k) P)
    (hweyl : ∀ m : d → ℤ, m ≠ 0 →
      Tendsto (fun k ↦ ∫ ω,
        Complex.exp (2 * Real.pi * Complex.I * ∑ i : d, (m i : ℝ) * Y k ω i) ∂P) L (𝓝 0)) :
    TendstoInDistribution (fun k ω i ↦ Int.fract (Y k ω i)) L id
      (fun _ ↦ P) (Measure.pi fun _ : d ↦ uniformMeasure 0 1) := by
  have h := tendstoInDistribution_modPos_of_weyl (p := 1) zero_lt_one hY
    (by simpa only [div_one] using hweyl)
  simpa only [Real.modPos_one, coe_uniformBoxProbabilityMeasure] using h

end WeylBox

/-! ### 3. Vanishing Characteristic Functions and High-Dispersion Equidistribution -/

section CharFunAtInfty

/-- For any measure `μ` on `ℝ`, `charFun μ` tends to `0` along `cocompact ℝ` if and only if it tends
to `0` along `comap abs atTop` (i.e. as `|u| → ∞`). -/
theorem tendsto_charFun_cocompact_iff_comap_abs (μ : Measure ℝ) :
    Tendsto (charFun μ) (cocompact ℝ) (𝓝 0) ↔
      Tendsto (charFun μ) (comap abs atTop) (𝓝 0) := by
  rw [cocompact_eq_atBot_atTop, ← comap_abs_atTop]

/-- For any measure `μ` on `ℝ`, `charFun μ` tends to `0` along `cocompact ℝ` if and only if it tends
to `0` along both `atBot` and `atTop`. -/
theorem tendsto_charFun_cocompact_iff_atBot_and_atTop (μ : Measure ℝ) :
    Tendsto (charFun μ) (cocompact ℝ) (𝓝 0) ↔
      Tendsto (charFun μ) atBot (𝓝 0) ∧ Tendsto (charFun μ) atTop (𝓝 0) := by
  rw [cocompact_eq_atBot_atTop, tendsto_sup]

private lemma charFun_real_eq_fourier_smul (f : ℝ → ℝ) (u : ℝ)
    (hchar : charFun (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) u =
      ∫ x : ℝ, f x • Complex.exp (u * x * Complex.I)) :
    charFun (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) u =
      ∫ x : ℝ, 𝐞 (-(x * (-((2 * Real.pi)⁻¹ * u)))) • (f x : ℂ) := by
  rw [hchar]
  refine integral_congr_ae <| .of_forall fun x ↦ ?_
  dsimp only
  rw [Circle.smul_def, Real.fourierChar_apply, Complex.real_smul, smul_eq_mul]
  have hexp : Complex.exp (↑(2 * Real.pi * -(x * (-((2 * Real.pi)⁻¹ * u)))) * Complex.I) =
      Complex.exp (u * x * Complex.I) := by
    congr 1
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
    push_cast
    field_simp [h2pi]
  rw [hexp, mul_comm]

/-- **Riemann–Lebesgue vanishing for real densities**: for any measurable nonnegative real function
`f : ℝ → ℝ`, the characteristic function of `volume.withDensity (fun x ↦ ENNReal.ofReal (f x))`
tends to `0` along `cocompact ℝ`. -/
theorem tendsto_charFun_withDensity_ofReal_cocompact {f : ℝ → ℝ}
    (hf_meas : AEMeasurable f volume) (hf_nn : 0 ≤ᵐ[volume] f) :
    Tendsto (charFun (volume.withDensity fun x ↦ ENNReal.ofReal (f x))) (cocompact ℝ) (𝓝 0) := by
  let φ : ℝ ≃ₜ ℝ := Homeomorph.mulLeft₀ (-((2 * Real.pi)⁻¹))
    (neg_ne_zero.mpr (inv_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero)))
  have hident (u : ℝ) :
      charFun (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) u =
        (fun w : ℝ ↦ ∫ x : ℝ, 𝐞 (-(x * w)) • (f x : ℂ)) (φ u) := by
    have hφu : φ u = -((2 * Real.pi)⁻¹) * u := rfl
    rw [hφu, neg_mul]
    refine charFun_real_eq_fourier_smul f u ?_
    rw [charFun_apply_real]
    exact TauCeti.MeasureTheory.integral_withDensity_ofReal hf_meas hf_nn
      (fun x : ℝ ↦ Complex.exp (u * x * Complex.I))
  have hfn : charFun (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) =
      (fun w : ℝ ↦ ∫ x : ℝ, 𝐞 (-(x * w)) • (f x : ℂ)) ∘ φ :=
    funext hident
  rw [hfn]
  exact (Real.tendsto_integral_exp_smul_cocompact (fun x : ℝ ↦ (f x : ℂ))).comp
    φ.toCocompactMap.cocompact_tendsto'

/-- **Riemann–Lebesgue lemma for `HasPDF` random variables**: if `X : Ω → ℝ` admits a probability
density function with respect to Lebesgue measure on a finite measure space `(Ω, P)`, then the
characteristic function `charFun (P.map X)` vanishes along `cocompact ℝ`. -/
theorem tendsto_charFun_cocompact_of_hasPDF {Ω : Type*} [MeasurableSpace Ω]
    (X : Ω → ℝ) (P : Measure Ω) [IsFiniteMeasure P] [HasPDF X P] :
    Tendsto (charFun (P.map X)) (cocompact ℝ) (𝓝 0) := by
  have hpdf : P.map X = volume.withDensity (fun x ↦ ENNReal.ofReal (pdf X P volume x).toReal) := by
    rw [map_eq_withDensity_pdf X P volume]
    exact (withDensity_congr_ae pdf.ofReal_toReal_ae_eq).symm
  rw [hpdf]
  exact tendsto_charFun_withDensity_ofReal_cocompact
    (measurable_pdf X P volume).ennreal_toReal.aemeasurable
    (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg)

/-- A nonnegative `SchwartzMap ℝ ℝ` with unit integral defines a Borel probability measure
`volume.withDensity (fun x ↦ ENNReal.ofReal (f x))` on `ℝ`. -/
theorem isProbabilityMeasure_withDensity_schwartz (f : SchwartzMap ℝ ℝ)
    (hf_nn : ∀ x, 0 ≤ f x) (hf_int : ∫ x, f x = 1) :
    IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) where
  measure_univ := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal f.integrable (ae_of_all _ hf_nn), hf_int,
      ENNReal.ofReal_one]

/-- **Riemann–Lebesgue vanishing for Schwartz densities**: for any `f : SchwartzMap ℝ ℝ` satisfying
`0 ≤ f x` everywhere, the characteristic function of
`volume.withDensity (fun x ↦ ENNReal.ofReal (f x))` tends to `0` along `cocompact ℝ`. -/
theorem tendsto_charFun_withDensity_schwartz_cocompact (f : SchwartzMap ℝ ℝ)
    (hf_nn : ∀ x, 0 ≤ f x) :
    Tendsto (charFun (volume.withDensity fun x ↦ ENNReal.ofReal (f x))) (cocompact ℝ) (𝓝 0) :=
  tendsto_charFun_withDensity_ofReal_cocompact f.continuous.measurable.aemeasurable
    (ae_of_all _ hf_nn)

end CharFunAtInfty

private lemma integral_exp_phase_add_mul_eq_mul_charFun
    {d Ω : Type*} [Fintype d] [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : AEMeasurable X P)
    {p : ℝ} (m : d → ℤ) (x₀ : d → ℝ) (γ : d → ℝ) :
    ∫ ω, Complex.exp
        (2 * Real.pi * Complex.I * ∑ i : d, (m i : ℝ) * ((x₀ i + γ i * X ω) / p)) ∂P =
      Complex.exp (2 * Real.pi * Complex.I * ∑ i : d, (m i : ℝ) * (x₀ i / p)) *
        charFun (P.map X) ((2 * Real.pi / p) * ∑ i : d, (m i : ℝ) * γ i) := by
  set u : ℝ := (2 * Real.pi / p) * ∑ i : d, (m i : ℝ) * γ i
  have hchar : charFun (P.map X) u = ∫ ω, Complex.exp (u * X ω * Complex.I) ∂P := by
    rw [charFun_apply_real, integral_map hX (by fun_prop)]
  rw [hchar, ← integral_const_mul]
  refine integral_congr_ae <| .of_forall fun ω ↦ ?_
  dsimp only
  rw [← Complex.exp_add]
  congr 1
  have hsum : (∑ i : d, (m i : ℝ) * ((x₀ i + γ i * X ω) / p)) =
      (∑ i : d, (m i : ℝ) * (x₀ i / p)) + (∑ i : d, (m i : ℝ) * γ i) * X ω / p := by
    calc
      (∑ i : d, (m i : ℝ) * ((x₀ i + γ i * X ω) / p))
        = ∑ i : d, ((m i : ℝ) * (x₀ i / p) + ((m i : ℝ) * γ i) * X ω / p) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            ring
      _ = (∑ i : d, (m i : ℝ) * (x₀ i / p)) + ∑ i : d, ((m i : ℝ) * γ i) * X ω / p :=
            Finset.sum_add_distrib
      _ = (∑ i : d, (m i : ℝ) * (x₀ i / p)) + (∑ i : d, (m i : ℝ) * γ i) * X ω / p := by
            simp_rw [← Finset.sum_div, ← Finset.sum_mul]
  rw [hsum]
  simp only [u]
  push_cast
  ring

private lemma tendsto_mul_charFun_zero_of_abs_tendsto_atTop {ι : Type*} {L : Filter ι}
    {μ : Measure ℝ} (hchar : Tendsto (charFun μ) (cocompact ℝ) (𝓝 0))
    {θ : ι → ℝ} {v : ι → ℝ} {c : ℝ} (hc : 0 < c)
    (hv : Tendsto (fun t ↦ |v t|) L atTop) :
    Tendsto (fun t ↦ Complex.exp (2 * Real.pi * Complex.I * θ t) * charFun μ (c * v t)) L
      (𝓝 0) := by
  have hchar_abs : Tendsto (charFun μ) (comap abs atTop) (𝓝 0) :=
    (tendsto_charFun_cocompact_iff_comap_abs μ).mp hchar
  have hcv : Tendsto (fun t ↦ |c * v t|) L atTop := by
    simp_rw [abs_mul, abs_of_pos hc]
    exact hv.const_mul_atTop hc
  have hcomap : Tendsto (fun t ↦ c * v t) L (comap abs atTop) :=
    tendsto_comap_iff.mpr hcv
  have hvanish : Tendsto (fun t ↦ charFun μ (c * v t)) L (𝓝 0) :=
    hchar_abs.comp hcomap
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  have hnorm : ∀ t, ‖Complex.exp (2 * Real.pi * Complex.I * θ t) * charFun μ (c * v t)‖ =
      ‖charFun μ (c * v t)‖ := by
    intro t
    have hexp : (2 * Real.pi * Complex.I * θ t : ℂ) = ↑(2 * Real.pi * θ t) * Complex.I := by
      push_cast; ring
    rw [norm_mul, hexp, Complex.norm_exp_ofReal_mul_I, one_mul]
  simp_rw [hnorm]
  exact tendsto_zero_iff_norm_tendsto_zero.mp hvanish

section HighDispersionScaling

variable {d ι Ω : Type*} [Fintype d] [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {L : Filter ι}

/-- **High-dispersion random-scaling equidistribution on `[0, p)^d` (`ProbabilityMeasure` form)**:
let `X : Ω → ℝ` be `P`-almost-everywhere measurable with
`Tendsto (charFun (P.map X)) (cocompact ℝ) (𝓝 0)`, let `g : d → ι → ℝ` and `x₀ : ι → d → ℝ` be
deterministic scaling and phase functions, and let `0 < p`. If `|∑ i, (m i : ℝ) * g i t| → ∞` along
`L` for every nonzero integer vector `m : d → ℤ`, then the laws of
`fun ω i ↦ Real.modPos p (x₀ t i + g i t * X ω)` converge weakly along `L` to
`uniformBoxProbabilityMeasure d hp`. -/
theorem tendsto_modPos_add_mul_of_tendsto_charFun_zero
    {X : Ω → ℝ} (hX : AEMeasurable X P)
    (hchar : Tendsto (charFun (P.map X)) (cocompact ℝ) (𝓝 0))
    {g : d → ι → ℝ} (x₀ : ι → d → ℝ) {p : ℝ} (hp : 0 < p)
    (hdiv : ∀ m : d → ℤ, m ≠ 0 → Tendsto (fun t ↦ |∑ i : d, (m i : ℝ) * g i t|) L atTop) :
    Tendsto (fun t ↦ (P.map fun ω i ↦ Real.modPos p (x₀ t i + g i t * X ω)).toProbabilityMeasure)
      L (𝓝 (uniformBoxProbabilityMeasure d hp)) := by
  have hY (t : ι) : AEMeasurable (fun ω (i : d) ↦ x₀ t i + g i t * X ω) P :=
    AEMeasurable.of_eval fun i ↦ aemeasurable_const.add (hX.const_mul (g i t))
  refine tendsto_modPos_of_weyl hp hY fun m hm ↦ ?_
  have hc : 0 < 2 * Real.pi / p := div_pos Real.two_pi_pos hp
  have hlim := tendsto_mul_charFun_zero_of_abs_tendsto_atTop hchar
    (θ := fun t ↦ ∑ i : d, (m i : ℝ) * (x₀ t i / p)) hc (hdiv m hm)
  refine hlim.congr fun t ↦ ?_
  exact (integral_exp_phase_add_mul_eq_mul_charFun hX m (x₀ t) (fun i ↦ g i t)).symm

/-- **High-dispersion random-scaling equidistribution on `[0, p)^d` (`TendstoInDistribution`
form)**. -/
theorem tendstoInDistribution_modPos_add_mul_of_tendsto_charFun_zero
    {X : Ω → ℝ} (hX : AEMeasurable X P)
    (hchar : Tendsto (charFun (P.map X)) (cocompact ℝ) (𝓝 0))
    {g : d → ι → ℝ} (x₀ : ι → d → ℝ) {p : ℝ} (hp : 0 < p)
    (hdiv : ∀ m : d → ℤ, m ≠ 0 → Tendsto (fun t ↦ |∑ i : d, (m i : ℝ) * g i t|) L atTop) :
    TendstoInDistribution (fun t ω i ↦ Real.modPos p (x₀ t i + g i t * X ω)) L id
      (fun _ ↦ P) (uniformBoxProbabilityMeasure d hp : Measure (d → ℝ)) := by
  have hY (t : ι) : AEMeasurable (fun ω (i : d) ↦ x₀ t i + g i t * X ω) P :=
    AEMeasurable.of_eval fun i ↦ aemeasurable_const.add (hX.const_mul (g i t))
  refine tendstoInDistribution_modPos_of_weyl hp hY fun m hm ↦ ?_
  have hc : 0 < 2 * Real.pi / p := div_pos Real.two_pi_pos hp
  have hlim := tendsto_mul_charFun_zero_of_abs_tendsto_atTop hchar
    (θ := fun t ↦ ∑ i : d, (m i : ℝ) * (x₀ t i / p)) hc (hdiv m hm)
  refine hlim.congr fun t ↦ ?_
  exact (integral_exp_phase_add_mul_eq_mul_charFun hX m (x₀ t) (fun i ↦ g i t)).symm

/-- **High-dispersion random-scaling equidistribution on `[0, 1)^d` (`ProbabilityMeasure` form)**:
for `X` with `charFun (P.map X) → 0` at infinity and `|∑ i, (m i : ℝ) * g i t| → ∞` for every
`m ≠ 0`, the fractional-part vectors `fun ω i ↦ Int.fract (x₀ t i + g i t * X ω)` converge weakly
along `L` to `(uniformMeasure 0 1)^d`. -/
theorem tendsto_fract_add_mul_of_tendsto_charFun_zero
    {X : Ω → ℝ} (hX : AEMeasurable X P)
    (hchar : Tendsto (charFun (P.map X)) (cocompact ℝ) (𝓝 0))
    {g : d → ι → ℝ} (x₀ : ι → d → ℝ)
    (hdiv : ∀ m : d → ℤ, m ≠ 0 → Tendsto (fun t ↦ |∑ i : d, (m i : ℝ) * g i t|) L atTop) :
    Tendsto (fun t ↦ (P.map fun ω i ↦ Int.fract (x₀ t i + g i t * X ω)).toProbabilityMeasure)
      L (𝓝 (Measure.pi fun _ : d ↦ uniformMeasure 0 1).toProbabilityMeasure) := by
  have h := tendsto_modPos_add_mul_of_tendsto_charFun_zero hX hchar x₀ zero_lt_one hdiv
  have heq : uniformBoxProbabilityMeasure d zero_lt_one =
      (Measure.pi fun _ : d ↦ uniformMeasure 0 1).toProbabilityMeasure :=
    ProbabilityMeasure.toMeasure_injective rfl
  rw [heq] at h
  simpa only [Real.modPos_one] using h

/-- **High-dispersion random-scaling equidistribution on `[0, 1)^d` (`TendstoInDistribution`
form)**. -/
theorem tendstoInDistribution_fract_add_mul_of_tendsto_charFun_zero
    {X : Ω → ℝ} (hX : AEMeasurable X P)
    (hchar : Tendsto (charFun (P.map X)) (cocompact ℝ) (𝓝 0))
    {g : d → ι → ℝ} (x₀ : ι → d → ℝ)
    (hdiv : ∀ m : d → ℤ, m ≠ 0 → Tendsto (fun t ↦ |∑ i : d, (m i : ℝ) * g i t|) L atTop) :
    TendstoInDistribution (fun t ω i ↦ Int.fract (x₀ t i + g i t * X ω)) L id
      (fun _ ↦ P) (Measure.pi fun _ : d ↦ uniformMeasure 0 1) := by
  have h := tendstoInDistribution_modPos_add_mul_of_tendsto_charFun_zero hX hchar x₀
    zero_lt_one hdiv
  simpa only [Real.modPos_one, coe_uniformBoxProbabilityMeasure] using h

/-- Continuous-time `t → +∞` specialization for `HasPDF` real random variables: if `HasPDF X P` and
`|∑ i, (m i : ℝ) * g i t| → ∞` as `t → +∞` (`t : ℝ`) for every nonzero `m : d → ℤ`, then
`fun ω i ↦ Int.fract (x₀ t i + g i t * X ω)` converges in distribution as `t → +∞` to
`(uniformMeasure 0 1)^d`. -/
theorem tendstoInDistribution_fract_add_mul_atTop_of_hasPDF
    (X : Ω → ℝ) [HasPDF X P] {g : d → ℝ → ℝ} (x₀ : ℝ → d → ℝ)
    (hdiv : ∀ m : d → ℤ, m ≠ 0 →
      Tendsto (fun t : ℝ ↦ |∑ i : d, (m i : ℝ) * g i t|) atTop atTop) :
    TendstoInDistribution (fun (t : ℝ) ω i ↦ Int.fract (x₀ t i + g i t * X ω)) atTop id
      (fun _ ↦ P) (Measure.pi fun _ : d ↦ uniformMeasure 0 1) :=
  tendstoInDistribution_fract_add_mul_of_tendsto_charFun_zero
    (HasPDF.aemeasurable X P volume) (tendsto_charFun_cocompact_of_hasPDF X P) x₀ hdiv

end HighDispersionScaling

/-! ### 4. Domain-Authentic Positive and Sharpness Witnesses -/

section Witnesses

private lemma tendsto_abs_linear_sq_fin_two {m : Fin 2 → ℤ} (hm : m ≠ 0) :
    Tendsto (fun t : ℝ ↦ |(m 0 : ℝ) * t + (m 1 : ℝ) * t ^ 2|) atTop atTop := by
  by_cases hm1 : m 1 = 0
  · have hm0 : m 0 ≠ 0 := fun h0 ↦ hm (funext fun i ↦ by fin_cases i <;> assumption)
    have hm0' : (0 : ℝ) < |(m 0 : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hm0)
    have hrew : (fun t : ℝ ↦ |(m 0 : ℝ) * t + (m 1 : ℝ) * t ^ 2|) =ᶠ[atTop]
        fun t : ℝ ↦ |(m 0 : ℝ)| * t := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      rw [hm1, Int.cast_zero, zero_mul, add_zero, abs_mul, abs_of_nonneg ht]
    exact (tendsto_id.const_mul_atTop hm0').congr' hrew.symm
  · have hm1' : (0 : ℝ) < |(m 1 : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hm1)
    have hinner : Tendsto (fun t : ℝ ↦ |(m 1 : ℝ)| * t - |(m 0 : ℝ)|) atTop atTop :=
      tendsto_atTop_add_const_right atTop (-|(m 0 : ℝ)|) (tendsto_id.const_mul_atTop hm1')
    have hprod : Tendsto (fun t : ℝ ↦ t * (|(m 1 : ℝ)| * t - |(m 0 : ℝ)|)) atTop atTop :=
      tendsto_id.atTop_mul_atTop₀ hinner
    refine tendsto_atTop_mono' atTop ?_ hprod
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have htri : |(m 1 : ℝ) * t ^ 2| - |(m 0 : ℝ) * t| ≤
        |(m 0 : ℝ) * t + (m 1 : ℝ) * t ^ 2| := by
      have h := abs_sub_abs_le_abs_sub ((m 1 : ℝ) * t ^ 2) (-((m 0 : ℝ) * t))
      simpa only [abs_neg, sub_neg_eq_add, add_comm] using h
    have hexpand : t * (|(m 1 : ℝ)| * t - |(m 0 : ℝ)|) =
        |(m 1 : ℝ) * t ^ 2| - |(m 0 : ℝ) * t| := by
      rw [abs_mul, abs_pow, abs_of_nonneg ht, abs_mul, abs_of_nonneg ht]
      ring
    exact hexpand.trans_le htri

private lemma tendsto_abs_irrational_pair_fin_two {m : Fin 2 → ℤ} (hm : m ≠ 0) :
    Tendsto (fun t : ℝ ↦ |(m 0 : ℝ) * t + (m 1 : ℝ) * (√2 * t)|) atTop atTop := by
  have hne : (m 0 : ℝ) + (m 1 : ℝ) * √2 ≠ 0 := by
    intro hzero
    by_cases hm1 : m 1 = 0
    · rw [hm1, Int.cast_zero, zero_mul, add_zero, Int.cast_eq_zero] at hzero
      exact hm (funext fun i ↦ by fin_cases i <;> assumption)
    · have hrat : √2 = (-(m 0) : ℚ) / (m 1 : ℚ) := by
        have hm1R : (m 1 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm1
        push_cast
        linarith [(eq_div_iff hm1R).mpr (show √2 * (m 1 : ℝ) = -(m 0 : ℝ) by linarith)]
      exact irrational_sqrt_two ⟨(-(m 0) : ℚ) / (m 1 : ℚ), by simpa using hrat.symm⟩
  have hpos : 0 < |(m 0 : ℝ) + (m 1 : ℝ) * √2| := abs_pos.mpr hne
  have hrew : (fun t : ℝ ↦ |(m 0 : ℝ) * t + (m 1 : ℝ) * (√2 * t)|) =ᶠ[atTop]
      fun t : ℝ ↦ |(m 0 : ℝ) + (m 1 : ℝ) * √2| * t := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    calc
      |(m 0 : ℝ) * t + (m 1 : ℝ) * (√2 * t)|
        = |((m 0 : ℝ) + (m 1 : ℝ) * √2) * t| := by congr 1; ring
      _ = |(m 0 : ℝ) + (m 1 : ℝ) * √2| * t := by rw [abs_mul, abs_of_nonneg ht]
  exact (tendsto_id.const_mul_atTop hpos).congr' hrew.symm

/-- **Positive witness 1 (polynomial-scale planar equidistribution under standard Gaussian law)**:
for `X = id` under `gaussianReal 0 1`, the planar fractional-part vector
`(Int.fract (t * x), Int.fract (t ^ 2 * x))` converges in distribution as `t → +∞` to the planar
uniform distribution `(uniformMeasure 0 1)^2`. -/
theorem tendstoInDistribution_fract_gaussian_linear_sq :
    TendstoInDistribution
      (fun (t : ℝ) (x : ℝ) (i : Fin 2) ↦ Int.fract ((if i = 0 then t else t ^ 2) * x))
      atTop id (fun _ ↦ gaussianReal 0 1)
      (Measure.pi fun _ : Fin 2 ↦ uniformMeasure 0 1) := by
  have : HasPDF (id : ℝ → ℝ) (gaussianReal 0 1) :=
    hasPDF_of_hasLaw_gaussianReal one_ne_zero
      ⟨measurable_id.aemeasurable, Measure.map_id⟩
  have h := tendstoInDistribution_fract_add_mul_atTop_of_hasPDF
    (P := gaussianReal 0 1) (X := id)
    (g := fun (i : Fin 2) (t : ℝ) ↦ if i = 0 then t else t ^ 2)
    (fun _ _ ↦ 0) fun m hm ↦ by
      simpa [Fin.sum_univ_two] using tendsto_abs_linear_sq_fin_two hm
  simpa only [zero_add, id_eq] using h

/-- **Positive witness 2 (irrational-slope linear scaling under standard Gaussian law)**: under
`gaussianReal 0 1`, `(Int.fract (t * x), Int.fract (√2 * t * x))` converges in distribution as
`t → +∞` to `(uniformMeasure 0 1)^2`. -/
theorem tendstoInDistribution_fract_gaussian_irrational_pair :
    TendstoInDistribution
      (fun (t : ℝ) (x : ℝ) (i : Fin 2) ↦ Int.fract ((if i = 0 then t else √2 * t) * x))
      atTop id (fun _ ↦ gaussianReal 0 1)
      (Measure.pi fun _ : Fin 2 ↦ uniformMeasure 0 1) := by
  have : HasPDF (id : ℝ → ℝ) (gaussianReal 0 1) :=
    hasPDF_of_hasLaw_gaussianReal one_ne_zero
      ⟨measurable_id.aemeasurable, Measure.map_id⟩
  have h := tendstoInDistribution_fract_add_mul_atTop_of_hasPDF
    (P := gaussianReal 0 1) (X := id)
    (g := fun (i : Fin 2) (t : ℝ) ↦ if i = 0 then t else √2 * t)
    (fun _ _ ↦ 0) fun m hm ↦ by
      simpa [Fin.sum_univ_two] using tendsto_abs_irrational_pair_fin_two hm
  simpa only [zero_add, id_eq] using h

/-- Normalized real Gaussian `x ↦ (√π)⁻¹ * exp (-x ^ 2)` packaged as an element of
`SchwartzMap ℝ ℝ`. -/
noncomputable def schwartzGaussianPDF : SchwartzMap ℝ ℝ where
  toFun x := (Real.pi⁻¹).sqrt * Real.exp (-x ^ 2)
  smooth' := by fun_prop
  decay' k n := by
    let ψ : SchwartzMap ℝ ℝ :=
      (Real.pi⁻¹).sqrt • (SchwartzMap.postcompCLM (𝕜 := ℝ) Complex.reCLM
        (SchwartzMap.gaussian (V := ℝ) (b := 1) (by simp)))
    have hfn : (fun x : ℝ ↦ (Real.pi⁻¹).sqrt * Real.exp (-x ^ 2)) = (ψ : ℝ → ℝ) := by
      ext x
      dsimp only [ψ]
      rw [smul_apply, SchwartzMap.postcompCLM_apply, SchwartzMap.gaussian_apply,
        Complex.reCLM_apply, smul_eq_mul]
      have hsq : (‖x‖ : ℂ) ^ 2 = ((x ^ 2 : ℝ) : ℂ) := by
        norm_cast
        rw [Real.norm_eq_abs, sq_abs]
      have hexp : (-1 * (‖x‖ : ℂ) ^ 2) = ((-x ^ 2 : ℝ) : ℂ) := by
        rw [hsq]
        push_cast
        ring
      rw [hexp, Complex.exp_ofReal_re]
    rw [hfn]
    exact ψ.decay' k n

/-- Definitional unfolding of `ProbabilityTheory.schwartzGaussianPDF`. -/
theorem schwartzGaussianPDF_def (x : ℝ) :
    schwartzGaussianPDF x = (Real.pi⁻¹).sqrt * Real.exp (-x ^ 2) := rfl

@[simp, grind =]
theorem schwartzGaussianPDF_apply (x : ℝ) :
    schwartzGaussianPDF x = (Real.pi⁻¹).sqrt * Real.exp (-x ^ 2) := rfl

/-- Pointwise nonnegativity of `ProbabilityTheory.schwartzGaussianPDF`. -/
theorem schwartzGaussianPDF_nonneg (x : ℝ) : 0 ≤ schwartzGaussianPDF x := by
  rw [schwartzGaussianPDF_apply]
  positivity

/-- `ProbabilityTheory.schwartzGaussianPDF` integrates to `1` over `ℝ`. -/
theorem integral_schwartzGaussianPDF_eq_one : ∫ x : ℝ, schwartzGaussianPDF x = 1 := by
  simp_rw [schwartzGaussianPDF_apply]
  rw [integral_const_mul]
  have hgauss : ∫ x : ℝ, Real.exp (-x ^ 2) = √Real.pi := by
    simpa only [neg_one_mul, div_one] using integral_gaussian (1 : ℝ)
  rw [hgauss, Real.sqrt_inv, inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr Real.pi_pos)]

/-- **Positive witness 3 (explicit `SchwartzMap ℝ ℝ` Gaussian density)**: under the probability
measure with Schwartz density `schwartzGaussianPDF x = (√π)⁻¹ * exp (-x ^ 2)`,
`(Int.fract (t * x), Int.fract (t ^ 2 * x))` converges in distribution as `t → +∞` to
`(uniformMeasure 0 1)^2`. -/
theorem tendstoInDistribution_fract_schwartzGaussian_linear_sq :
    have : IsProbabilityMeasure
        (volume.withDensity fun x ↦ ENNReal.ofReal (schwartzGaussianPDF x)) :=
      isProbabilityMeasure_withDensity_schwartz schwartzGaussianPDF
        schwartzGaussianPDF_nonneg integral_schwartzGaussianPDF_eq_one
    TendstoInDistribution
      (fun (t : ℝ) (x : ℝ) (i : Fin 2) ↦ Int.fract ((if i = 0 then t else t ^ 2) * x))
      atTop id
      (fun _ ↦ volume.withDensity fun x ↦ ENNReal.ofReal (schwartzGaussianPDF x))
      (Measure.pi fun _ : Fin 2 ↦ uniformMeasure 0 1) := by
  let μS : Measure ℝ := volume.withDensity fun x ↦ ENNReal.ofReal (schwartzGaussianPDF x)
  have : IsProbabilityMeasure μS :=
    isProbabilityMeasure_withDensity_schwartz schwartzGaussianPDF
      schwartzGaussianPDF_nonneg integral_schwartzGaussianPDF_eq_one
  have hchar : Tendsto (charFun (μS.map id)) (cocompact ℝ) (𝓝 0) := by
    rw [Measure.map_id]
    exact tendsto_charFun_withDensity_schwartz_cocompact schwartzGaussianPDF
      schwartzGaussianPDF_nonneg
  have h := tendstoInDistribution_fract_add_mul_of_tendsto_charFun_zero
    (P := μS) (L := atTop) measurable_id.aemeasurable hchar
    (g := fun (i : Fin 2) (t : ℝ) ↦ if i = 0 then t else t ^ 2)
    (fun _ _ ↦ 0) fun m hm ↦ by
      simpa [Fin.sum_univ_two] using tendsto_abs_linear_sq_fin_two hm
  simpa only [zero_add, id_eq] using h

/-- **Sharpness witness 1 (necessity of vanishing characteristic function)**: for the constant zero
random variable `X = 0` (whose law `Measure.dirac 0` has constant characteristic function `1`),
`Int.fract (t * X ω) = 0` for all `t`, so its law equals `Measure.dirac 0 ≠ uniformMeasure 0 1` and
fails to converge weakly to `uniformMeasure 0 1` as `t → +∞`. -/
theorem not_tendsto_fract_mul_zero_uniformMeasure {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] :
    charFun (P.map (fun _ : Ω ↦ (0 : ℝ))) = (fun _ ↦ 1) ∧
    (Measure.dirac (0 : ℝ) : Measure ℝ) ≠ uniformMeasure 0 1 ∧
    ¬ Tendsto
      (fun t : ℝ ↦ (P.map fun _ : Ω ↦ Int.fract (t * (0 : ℝ))).toProbabilityMeasure)
      atTop (𝓝 (uniformMeasure 0 1).toProbabilityMeasure) := by
  have hmap0 : P.map (fun _ : Ω ↦ (0 : ℝ)) = Measure.dirac 0 := by
    simp
  refine ⟨?_, ?_, ?_⟩
  · ext u
    rw [hmap0, charFun_dirac]
    simp
  · intro heq
    have hval := congrArg (fun ν : Measure ℝ ↦ ν {0}) heq
    have hd : (Measure.dirac (0 : ℝ) : Measure ℝ) {0} = 1 := by simp
    have hu : uniformMeasure 0 1 {(0 : ℝ)} = 0 := by
      rw [uniformMeasure_apply]
      have hempty : ({(0 : ℝ)} : Set ℝ) ∩ Ioc 0 1 = ∅ := by
        ext x; simp
      rw [hempty, measure_empty, mul_zero]
    rw [hd, hu] at hval
    exact one_ne_zero hval
  · intro hlim
    have hconst : (fun t : ℝ ↦ (P.map fun _ : Ω ↦ Int.fract (t * (0 : ℝ))).toProbabilityMeasure) =
        fun _ ↦ (Measure.dirac (0 : ℝ)).toProbabilityMeasure := by
      ext1 t
      apply ProbabilityMeasure.toMeasure_injective
      simp
    rw [hconst] at hlim
    have heq : (Measure.dirac (0 : ℝ)).toProbabilityMeasure =
        (uniformMeasure 0 1).toProbabilityMeasure :=
      tendsto_nhds_unique tendsto_const_nhds hlim
    have hmeas : (Measure.dirac (0 : ℝ) : Measure ℝ) = uniformMeasure 0 1 := by
      simpa using congrArg ProbabilityMeasure.toMeasure heq
    have hval := congrArg (fun ν : Measure ℝ ↦ ν {0}) hmeas
    have hu : uniformMeasure 0 1 {(0 : ℝ)} = 0 := by
      rw [uniformMeasure_apply]
      have hempty : ({(0 : ℝ)} : Set ℝ) ∩ Ioc 0 1 = ∅ := by ext x; simp
      rw [hempty, measure_empty, mul_zero]
    simp [hu] at hval

/-- **Sharpness witness 2 (necessity of frequency divergence for every nonzero `m`)**: when
`d = Fin 2` and `g 0 t = t`, `g 1 t = t` (which violates `|∑ i, (m i : ℝ) * g i t| → ∞` at the
nonzero integer vector `m = ![1, -1]`), the planar fractional-part vector
`(Int.fract (t * X ω), Int.fract (t * X ω))` is supported on the closed diagonal `{y | y 0 = y 1}`
and NEVER converges weakly to `(uniformMeasure 0 1)^2` as `t → +∞`, for ANY random variable `X`
(including random variables with `HasPDF`). -/
theorem not_tendsto_fract_diagonal_pi_uniformMeasure {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P) :
    (![(1 : ℤ), -1] : Fin 2 → ℤ) ≠ 0 ∧
    (∀ t : ℝ, ∑ i : Fin 2, ((![(1 : ℤ), -1] : Fin 2 → ℤ) i : ℝ) * t = 0) ∧
    ¬ Tendsto
      (fun t : ℝ ↦ (P.map fun ω (_ : Fin 2) ↦ Int.fract (t * X ω)).toProbabilityMeasure)
      atTop (𝓝 (Measure.pi fun _ : Fin 2 ↦ uniformMeasure 0 1).toProbabilityMeasure) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    have := congrFun h0 0
    norm_num at this
  · intro t
    simp [Fin.sum_univ_two]
  · intro hlim
    let Δ : Set (Fin 2 → ℝ) := {y | y 0 = y 1}
    have hΔ_closed : IsClosed Δ := isClosed_eq (continuous_apply 0) (continuous_apply 1)
    have hlimsup := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hlim hΔ_closed
    have hmap_one (t : ℝ) :
        (P.map fun ω (_ : Fin 2) ↦ Int.fract (t * X ω)) Δ = 1 := by
      have hm : AEMeasurable (fun ω (_ : Fin 2) ↦ Int.fract (t * X ω)) P :=
        AEMeasurable.of_eval fun _ ↦ measurable_fract.comp_aemeasurable (hX.const_mul t)
      rw [Measure.map_apply_of_aemeasurable hm hΔ_closed.measurableSet]
      have hpre : (fun ω (_ : Fin 2) ↦ Int.fract (t * X ω)) ⁻¹' Δ = univ := by
        ext ω; simp [Δ]
      rw [hpre, measure_univ]
    simp only [Measure.coe_toProbabilityMeasure, hmap_one, limsup_const] at hlimsup
    let R₀ : Set (Fin 2 → ℝ) := univ.pi fun _ ↦ Iic (1 / 2 : ℝ)
    let R₁ : Set (Fin 2 → ℝ) := univ.pi fun _ ↦ Ioi (1 / 2 : ℝ)
    have hsub : Δ ⊆ R₀ ∪ R₁ := by
      intro y hy
      simp only [Δ, mem_ofPred_eq] at hy
      rcases le_or_gt (y 0) (1 / 2 : ℝ) with hle | hgt
      · exact Or.inl fun i _ ↦ by fin_cases i <;> [exact hle; exact hy ▸ hle]
      · exact Or.inr fun i _ ↦ by fin_cases i <;> [exact hgt; exact hy ▸ hgt]
    let U2 : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ uniformMeasure 0 1
    have hU0 : uniformMeasure 0 1 (Iic (1 / 2 : ℝ)) = ENNReal.ofReal (1 / 2) := by
      rw [uniformMeasure_apply]
      have hinter : Iic (1 / 2 : ℝ) ∩ Ioc 0 1 = Ioc 0 (1 / 2) := by
        ext x; simp only [mem_inter_iff, mem_Iic, mem_Ioc]; constructor <;> intro h <;>
          [exact ⟨h.2.1, h.1⟩; exact ⟨h.2, h.1, by linarith [h.2]⟩]
      rw [hinter, Real.volume_Ioc]
      norm_num
    have hU1 : uniformMeasure 0 1 (Ioi (1 / 2 : ℝ)) = ENNReal.ofReal (1 / 2) := by
      rw [uniformMeasure_apply]
      have hinter : Ioi (1 / 2 : ℝ) ∩ Ioc 0 1 = Ioc (1 / 2) 1 := by
        ext x; simp only [mem_inter_iff, mem_Ioi, mem_Ioc]; constructor <;> intro h <;>
          [exact ⟨h.1, h.2.2⟩; exact ⟨h.1, by linarith [h.1], h.2⟩]
      rw [hinter, Real.volume_Ioc]
      norm_num
    have hR0 : U2 R₀ = ENNReal.ofReal (1 / 4) := by
      rw [Measure.pi_pi, Fin.prod_univ_two, hU0, ← ENNReal.ofReal_mul (by norm_num)]
      norm_num
    have hR1 : U2 R₁ = ENNReal.ofReal (1 / 4) := by
      rw [Measure.pi_pi, Fin.prod_univ_two, hU1, ← ENNReal.ofReal_mul (by norm_num)]
      norm_num
    have hle : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (1 / 2) :=
      calc
        (1 : ℝ≥0∞) ≤ U2 Δ := hlimsup
        _ ≤ U2 (R₀ ∪ R₁) := measure_mono hsub
        _ ≤ U2 R₀ + U2 R₁ := measure_union_le R₀ R₁
        _ = ENNReal.ofReal (1 / 4) + ENNReal.ofReal (1 / 4) := by rw [hR0, hR1]
        _ = ENNReal.ofReal (1 / 2) := by
            rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
            norm_num
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff (by norm_num)] at hle
    linarith

end Witnesses

end ProbabilityTheory
