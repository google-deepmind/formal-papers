module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import TauCeti.Analysis.Complex.Poisson.Integral
public import TauCeti.Topology.Circle.Degree

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.Harmonic.Poisson
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Complex Planar Poisson Extension, Real Blaschke Factors, and Circle Diffeomorphisms

This module develops three reusable complex-analytic and topological ingredients for planar
harmonic mappings on the unit disk $\mathbb{D} = \{z \in \mathbb{C} : |z| < 1\}$:

1. **Complex planar Poisson extension (`Complex.complexPoissonIntegral`)**: extending a
   complex-valued function $\gamma : \mathbb{C} \to \mathbb{C}$ from the unit circle
   $S(0, 1) = \{\zeta \in \mathbb{C} : |\zeta| = 1\}$ into the open unit disk $\mathbb{D}$ via
   componentwise planar Poisson averages (`TauCeti.planarPoissonIntegral`), keeping $\gamma$
   unchanged outside $\mathbb{D}$. For continuous boundary data on $S(0, 1)$, the extension is
   harmonic on $\mathbb{D}$, continuous on $\overline{B}(0, 1)$, unique among functions harmonic on
   $\mathbb{D}$ and continuous on $\overline{B}(0, 1)$, and expands absolutely summable Laurent
   series $\sum_{n \in \mathbb{Z}} c_n \zeta^n$ on $S(0, 1)$ into the harmonic power series
   $c_0 + \sum_{n \ge 1} c_n z^n + \sum_{n \ge 1} c_{-n} \overline{z}^n$ on $\mathbb{D}$.
2. **Real Blaschke factors (`Complex.realBlaschke`)**: the disk automorphisms
   $b_r(z) = (z - r) / (1 - r z)$ for $r \in (-1, 1)$, their unit-circle unimodularity, complex
   derivative $b_r'(z) = (1 - r^2) / (1 - r z)^2$, angular derivative
   $e^{it} b_r'(e^{it}) / b_r(e^{it}) = (1 - r^2) / (1 - 2 r \cos t + r^2)$, and smooth
   strictly increasing $2\pi$-equivariant angle lift $\vartheta : \mathbb{R} \to \mathbb{R}$.
3. **Orientation-preserving $C^\infty$ circle diffeomorphisms
   (`Complex.IsOrientationPreservingCircleDiffeo`)**: maps $\Gamma : \mathrm{Circle} \to
   \mathrm{Circle}$ admitting a $C^\infty$ lift $\theta : \mathbb{R} \to \mathbb{R}$ with
   $\theta'(t) > 0$ and $\theta(t + 2\pi) = \theta(t) + 2\pi$, together with continuity,
   bijectivity, homeomorphism realization, loop degree $1$, positive/negative witnesses, and a
   smooth degree-one positive-angular-velocity criterion.

## Main declarations

* `Complex.complexPoissonIntegral`, `Complex.complexPoissonIntegral_def`,
  `Complex.complexPoissonIntegral_apply_of_mem_ball`,
  `Complex.complexPoissonIntegral_apply_of_not_mem_ball`,
  `Complex.complexPoissonIntegral_eq_self_of_mem_sphere`,
  `Complex.re_complexPoissonIntegral_of_mem_ball`,
  `Complex.im_complexPoissonIntegral_of_mem_ball`: complex planar Poisson extension on the unit
  disk and pointwise evaluation lemmas.
* `Complex.complexPoissonIntegral_congr_sphere`, `Complex.eqOn_closedBall_complexPoissonIntegral`,
  `Complex.complexPoissonIntegral_const`, `Complex.re_mul_complexPoissonIntegral`: congruence,
  preservation of constants, and complex-rotation real-part formula.
* `Complex.harmonicOnNhd_complexPoissonIntegral`, `Complex.continuousOn_complexPoissonIntegral`,
  `Complex.eqOn_closedBall_of_harmonicOnNhd_of_continuousOn`: existence and uniqueness of the
  complex Dirichlet problem on the unit disk.
* `Complex.complexPoissonIntegral_zpow`, `Complex.complexPoissonIntegral_eq_tsum_of_hasSum_laurent`:
  Poisson extension of integer powers on $S(0, 1)$ and absolutely summable Laurent series.
* `Complex.realBlaschke`, `Complex.realBlaschke_def`, `Complex.realBlaschke_apply`,
  `Complex.one_sub_ofReal_mul_ne_zero`, `Complex.norm_realBlaschke_eq_one`,
  `Complex.differentiableAt_realBlaschke`, `Complex.deriv_realBlaschke`,
  `Complex.exp_mul_deriv_div_realBlaschke`, `Complex.exists_contDiff_lift_realBlaschke`: real
  Blaschke factors, unimodularity, derivative formulas, and smooth $2\pi$-equivariant lifts.
* `Complex.IsOrientationPreservingCircleDiffeo`, `Complex.isOrientationPreservingCircleDiffeo_def`,
  `Complex.isOrientationPreservingCircleDiffeo_iff`,
  `Complex.IsOrientationPreservingCircleDiffeo.continuous`,
  `Complex.IsOrientationPreservingCircleDiffeo.bijective`,
  `Complex.IsOrientationPreservingCircleDiffeo.toHomeomorph`,
  `Complex.IsOrientationPreservingCircleDiffeo.degree_expLoop`,
  `Complex.isOrientationPreservingCircleDiffeo_id`,
  `Complex.not_isOrientationPreservingCircleDiffeo_const`,
  `Complex.continuous_of_contDiff_comp_circleExp`,
  `Complex.isOrientationPreservingCircleDiffeo_of_degree_one_of_angularVelocity_pos`:
  orientation-preserving smooth circle diffeomorphisms and degree-one angular-velocity criterion.

## References

* Zhi-Gang Wang, Deguang Zhong, *A counterexample to an open problem of Dorff*, arXiv:2609.11556
  (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Complex

open Filter InnerProductSpace Metric Real Set Topology
open scoped ComplexConjugate ContDiff unitInterval

/-! ### Complex planar Poisson extension on the unit disk -/

section ComplexPoisson

/-- The complex planar Poisson extension of `γ : ℂ → ℂ` on the unit disk: inside
`Metric.ball (0 : ℂ) 1` it takes the real and imaginary parts of `γ` to their planar Poisson
integrals on `Metric.sphere (0 : ℂ) 1`, and outside `Metric.ball (0 : ℂ) 1` it agrees with `γ`. -/
noncomputable def complexPoissonIntegral (γ : ℂ → ℂ) (z : ℂ) : ℂ := by
  classical
  exact if z ∈ Metric.ball (0 : ℂ) 1 then
    ((TauCeti.planarPoissonIntegral (fun ζ ↦ (γ ζ).re) 0 1 z : ℝ) : ℂ) +
      Complex.I * ((TauCeti.planarPoissonIntegral (fun ζ ↦ (γ ζ).im) 0 1 z : ℝ) : ℂ)
  else
    γ z

/-- Function-level unfolding of `Complex.complexPoissonIntegral`. -/
theorem complexPoissonIntegral_def (γ : ℂ → ℂ) :
    complexPoissonIntegral γ = fun z ↦ by
      classical
      exact if z ∈ Metric.ball (0 : ℂ) 1 then
        ((TauCeti.planarPoissonIntegral (fun ζ ↦ (γ ζ).re) 0 1 z : ℝ) : ℂ) +
          Complex.I * ((TauCeti.planarPoissonIntegral (fun ζ ↦ (γ ζ).im) 0 1 z : ℝ) : ℂ)
      else
        γ z := rfl

/-- Pointwise evaluation of `Complex.complexPoissonIntegral` inside the open unit disk. -/
@[simp, grind =]
theorem complexPoissonIntegral_apply_of_mem_ball {γ : ℂ → ℂ} {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    complexPoissonIntegral γ z =
      ((TauCeti.planarPoissonIntegral (fun ζ ↦ (γ ζ).re) 0 1 z : ℝ) : ℂ) +
        Complex.I * ((TauCeti.planarPoissonIntegral (fun ζ ↦ (γ ζ).im) 0 1 z : ℝ) : ℂ) := by
  classical
  simp [complexPoissonIntegral, hz]

/-- Pointwise evaluation of `Complex.complexPoissonIntegral` outside the open unit disk. -/
@[simp, grind =]
theorem complexPoissonIntegral_apply_of_not_mem_ball {γ : ℂ → ℂ} {z : ℂ}
    (hz : z ∉ Metric.ball (0 : ℂ) 1) :
    complexPoissonIntegral γ z = γ z := by
  classical
  simp [complexPoissonIntegral, hz]

/-- On the unit circle `Metric.sphere (0 : ℂ) 1`, `Complex.complexPoissonIntegral γ` equals `γ`. -/
theorem complexPoissonIntegral_eq_self_of_mem_sphere {γ : ℂ → ℂ} {z : ℂ}
    (hz : z ∈ Metric.sphere (0 : ℂ) 1) :
    complexPoissonIntegral γ z = γ z := by
  refine complexPoissonIntegral_apply_of_not_mem_ball ?_
  have hdisj : Disjoint (Metric.sphere (0 : ℂ) |(1 : ℝ)|) (Metric.ball (0 : ℂ) |(1 : ℝ)|) :=
    Metric.sphere_disjoint_ball
  rw [abs_one] at hdisj
  exact Set.disjoint_left.mp hdisj hz

/-- Inside the open unit disk, the real part of `Complex.complexPoissonIntegral γ` is the planar
Poisson integral of `fun ζ ↦ (γ ζ).re`. -/
theorem re_complexPoissonIntegral_of_mem_ball {γ : ℂ → ℂ} {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (complexPoissonIntegral γ z).re =
      TauCeti.planarPoissonIntegral (fun ζ ↦ (γ ζ).re) 0 1 z := by
  simp [hz]

/-- Inside the open unit disk, the imaginary part of `Complex.complexPoissonIntegral γ` is the
planar Poisson integral of `fun ζ ↦ (γ ζ).im`. -/
theorem im_complexPoissonIntegral_of_mem_ball {γ : ℂ → ℂ} {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (complexPoissonIntegral γ z).im =
      TauCeti.planarPoissonIntegral (fun ζ ↦ (γ ζ).im) 0 1 z := by
  simp [hz]

/-- Boundary data agreeing on the unit circle produce the same complex Poisson integral inside the
open unit disk. -/
theorem complexPoissonIntegral_congr_sphere {γ₁ γ₂ : ℂ → ℂ}
    (h : Set.EqOn γ₁ γ₂ (Metric.sphere (0 : ℂ) 1)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    complexPoissonIntegral γ₁ z = complexPoissonIntegral γ₂ z := by
  rw [complexPoissonIntegral_apply_of_mem_ball hz, complexPoissonIntegral_apply_of_mem_ball hz]
  have hre : TauCeti.planarPoissonIntegral (fun ζ ↦ (γ₁ ζ).re) 0 1 z =
      TauCeti.planarPoissonIntegral (fun ζ ↦ (γ₂ ζ).re) 0 1 z :=
    TauCeti.planarPoissonIntegral_congr_sphere fun ζ hζ ↦ by
      rw [abs_one] at hζ
      rw [h hζ]
  have him : TauCeti.planarPoissonIntegral (fun ζ ↦ (γ₁ ζ).im) 0 1 z =
      TauCeti.planarPoissonIntegral (fun ζ ↦ (γ₂ ζ).im) 0 1 z :=
    TauCeti.planarPoissonIntegral_congr_sphere fun ζ hζ ↦ by
      rw [abs_one] at hζ
      rw [h hζ]
  rw [hre, him]

/-- Functions agreeing on the closed unit disk have equal complex Poisson extensions on the
closed unit disk. -/
theorem eqOn_closedBall_complexPoissonIntegral {γ₁ γ₂ : ℂ → ℂ}
    (h : Set.EqOn γ₁ γ₂ (Metric.closedBall (0 : ℂ) 1)) :
    Set.EqOn (complexPoissonIntegral γ₁) (complexPoissonIntegral γ₂)
      (Metric.closedBall (0 : ℂ) 1) := by
  intro z hz
  by_cases hball : z ∈ Metric.ball (0 : ℂ) 1
  · exact complexPoissonIntegral_congr_sphere (h.mono Metric.sphere_subset_closedBall) hball
  · rw [complexPoissonIntegral_apply_of_not_mem_ball hball,
      complexPoissonIntegral_apply_of_not_mem_ball hball]
    exact h hz

/-- Inside the open unit disk, the complex Poisson extension of a constant function equals that
constant. -/
theorem complexPoissonIntegral_const (c : ℂ) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    complexPoissonIntegral (fun _ ↦ c) z = c := by
  have hz' : z ∈ Metric.ball (0 : ℂ) |(1 : ℝ)| := by rwa [abs_one]
  rw [complexPoissonIntegral_apply_of_mem_ball hz, TauCeti.planarPoissonIntegral_const hz',
    TauCeti.planarPoissonIntegral_const hz', mul_comm Complex.I, Complex.re_add_im]

/-- Multiplying the complex Poisson extension by a complex constant `α` and taking the real part
agrees inside the open unit disk with the planar Poisson integral of `fun ζ ↦ (α * γ ζ).re`. -/
theorem re_mul_complexPoissonIntegral (α : ℂ) {γ : ℂ → ℂ}
    (hγ : ContinuousOn γ (Metric.sphere (0 : ℂ) 1)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (α * complexPoissonIntegral γ z).re =
      TauCeti.planarPoissonIntegral (fun ζ ↦ (α * γ ζ).re) 0 1 z := by
  have hre_ci : CircleIntegrable (α.re • fun ζ ↦ (γ ζ).re) 0 1 := by
    have hcont : ContinuousOn (α.re • fun ζ ↦ (γ ζ).re) (Metric.sphere (0 : ℂ) |(1 : ℝ)|) := by
      rw [abs_one]
      exact (Complex.continuous_re.comp_continuousOn hγ).const_smul α.re
    exact hcont.circleIntegrable'
  have him_ci : CircleIntegrable ((-α.im) • fun ζ ↦ (γ ζ).im) 0 1 := by
    have hcont : ContinuousOn ((-α.im) • fun ζ ↦ (γ ζ).im) (Metric.sphere (0 : ℂ) |(1 : ℝ)|) := by
      rw [abs_one]
      exact (Complex.continuous_im.comp_continuousOn hγ).const_smul (-α.im)
    exact hcont.circleIntegrable'
  have hz_not_sph : z ∉ Metric.sphere (0 : ℂ) |(1 : ℝ)| := by
    rw [abs_one]
    exact Set.disjoint_right.mp Metric.sphere_disjoint_ball hz
  have hfun : (fun ζ ↦ (α * γ ζ).re) =
      α.re • (fun ζ ↦ (γ ζ).re) + (-α.im) • (fun ζ ↦ (γ ζ).im) := by
    ext ζ
    simp [Complex.mul_re, sub_eq_add_neg]
  rw [hfun, TauCeti.planarPoissonIntegral_add hre_ci him_ci hz_not_sph,
    TauCeti.planarPoissonIntegral_smul, TauCeti.planarPoissonIntegral_smul]
  simp [Complex.mul_re, hz, sub_eq_add_neg]

/-- For boundary data continuous on the unit circle, `Complex.complexPoissonIntegral γ` is
harmonic on the open unit disk `Metric.ball (0 : ℂ) 1`. -/
theorem harmonicOnNhd_complexPoissonIntegral {γ : ℂ → ℂ}
    (hγ : ContinuousOn γ (Metric.sphere (0 : ℂ) 1)) :
    InnerProductSpace.HarmonicOnNhd (complexPoissonIntegral γ) (Metric.ball (0 : ℂ) 1) := by
  have hre_ci : CircleIntegrable (fun ζ ↦ (γ ζ).re) 0 1 := by
    have hcont : ContinuousOn (fun ζ ↦ (γ ζ).re) (Metric.sphere (0 : ℂ) |(1 : ℝ)|) := by
      rw [abs_one]
      exact Complex.continuous_re.comp_continuousOn hγ
    exact hcont.circleIntegrable'
  have him_ci : CircleIntegrable (fun ζ ↦ (γ ζ).im) 0 1 := by
    have hcont : ContinuousOn (fun ζ ↦ (γ ζ).im) (Metric.sphere (0 : ℂ) |(1 : ℝ)|) := by
      rw [abs_one]
      exact Complex.continuous_im.comp_continuousOn hγ
    exact hcont.circleIntegrable'
  have hre_harm : InnerProductSpace.HarmonicOnNhd
      (TauCeti.planarPoissonIntegral (fun ζ ↦ (γ ζ).re) 0 1) (Metric.ball (0 : ℂ) 1) := by
    refine (TauCeti.harmonicOnNhd_planarPoissonIntegral hre_ci).mono fun z hz ↦ ?_
    rw [abs_one]
    exact Set.disjoint_right.mp Metric.sphere_disjoint_ball hz
  have him_harm : InnerProductSpace.HarmonicOnNhd
      (TauCeti.planarPoissonIntegral (fun ζ ↦ (γ ζ).im) 0 1) (Metric.ball (0 : ℂ) 1) := by
    refine (TauCeti.harmonicOnNhd_planarPoissonIntegral him_ci).mono fun z hz ↦ ?_
    rw [abs_one]
    exact Set.disjoint_right.mp Metric.sphere_disjoint_ball hz
  let F : ℂ → ℂ := fun z ↦
    ((TauCeti.planarPoissonIntegral (fun ζ ↦ (γ ζ).re) 0 1 z : ℝ) : ℂ) +
      Complex.I * ((TauCeti.planarPoissonIntegral (fun ζ ↦ (γ ζ).im) 0 1 z : ℝ) : ℂ)
  have hF_harm : InnerProductSpace.HarmonicOnNhd F (Metric.ball (0 : ℂ) 1) := by
    have h1 : InnerProductSpace.HarmonicOnNhd
        (Complex.ofRealCLM ∘ TauCeti.planarPoissonIntegral (fun ζ ↦ (γ ζ).re) 0 1)
        (Metric.ball (0 : ℂ) 1) :=
      hre_harm.comp_CLM Complex.ofRealCLM
    have h2 : InnerProductSpace.HarmonicOnNhd
        (Complex.I • (Complex.ofRealCLM ∘ TauCeti.planarPoissonIntegral (fun ζ ↦ (γ ζ).im) 0 1))
        (Metric.ball (0 : ℂ) 1) :=
      (him_harm.comp_CLM Complex.ofRealCLM).comp_CLM (ContinuousLinearMap.mul ℝ ℂ Complex.I)
    exact h1.add h2
  intro z hz
  have heq : complexPoissonIntegral γ =ᶠ[nhds z] F := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
    exact complexPoissonIntegral_apply_of_mem_ball hw
  exact (harmonicAt_congr_nhds heq).2 (hF_harm z hz)

/-- For boundary data continuous on the unit circle, `Complex.complexPoissonIntegral γ` is
continuous on the closed unit disk `Metric.closedBall (0 : ℂ) 1`. -/
theorem continuousOn_complexPoissonIntegral {γ : ℂ → ℂ}
    (hγ : ContinuousOn γ (Metric.sphere (0 : ℂ) 1)) :
    ContinuousOn (complexPoissonIntegral γ) (Metric.closedBall (0 : ℂ) 1) := by
  intro z hz
  rcases eq_or_lt_of_le (Metric.mem_closedBall.mp hz) with hdist_eq | hdist_lt
  · have hzsph : z ∈ Metric.sphere (0 : ℂ) 1 := Metric.mem_sphere.mpr hdist_eq
    have hzsph' : z ∈ Metric.sphere (0 : ℂ) |(1 : ℝ)| := by rwa [abs_one]
    have hre_cont : ContinuousOn (fun ζ ↦ (γ ζ).re) (Metric.sphere (0 : ℂ) |(1 : ℝ)|) := by
      rw [abs_one]
      exact Complex.continuous_re.comp_continuousOn hγ
    have him_cont : ContinuousOn (fun ζ ↦ (γ ζ).im) (Metric.sphere (0 : ℂ) |(1 : ℝ)|) := by
      rw [abs_one]
      exact Complex.continuous_im.comp_continuousOn hγ
    have hre_lim : Tendsto (TauCeti.planarPoissonIntegral (fun ζ ↦ (γ ζ).re) 0 1)
        (nhdsWithin z (Metric.ball (0 : ℂ) 1)) (nhds (γ z).re) := by
      simpa only [abs_one] using TauCeti.tendsto_planarPoissonIntegral hre_cont hzsph'
    have him_lim : Tendsto (TauCeti.planarPoissonIntegral (fun ζ ↦ (γ ζ).im) 0 1)
        (nhdsWithin z (Metric.ball (0 : ℂ) 1)) (nhds (γ z).im) := by
      simpa only [abs_one] using TauCeti.tendsto_planarPoissonIntegral him_cont hzsph'
    have hball_lim : Tendsto (complexPoissonIntegral γ)
        (nhdsWithin z (Metric.ball (0 : ℂ) 1)) (nhds (complexPoissonIntegral γ z)) := by
      rw [complexPoissonIntegral_eq_self_of_mem_sphere hzsph]
      have hcomb : Tendsto (fun w ↦
          ((TauCeti.planarPoissonIntegral (fun ζ ↦ (γ ζ).re) 0 1 w : ℝ) : ℂ) +
            Complex.I * ((TauCeti.planarPoissonIntegral (fun ζ ↦ (γ ζ).im) 0 1 w : ℝ) : ℂ))
          (nhdsWithin z (Metric.ball (0 : ℂ) 1))
          (nhds (((γ z).re : ℂ) + Complex.I * ((γ z).im : ℂ))) :=
        (Complex.continuous_ofReal.tendsto _ |>.comp hre_lim).add
          (tendsto_const_nhds.mul (Complex.continuous_ofReal.tendsto _ |>.comp him_lim))
      rw [mul_comm Complex.I, Complex.re_add_im] at hcomb
      refine hcomb.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with w hw
      exact (complexPoissonIntegral_apply_of_mem_ball hw).symm
    have hsph_lim : Tendsto (complexPoissonIntegral γ)
        (nhdsWithin z (Metric.sphere (0 : ℂ) 1)) (nhds (complexPoissonIntegral γ z)) := by
      rw [complexPoissonIntegral_eq_self_of_mem_sphere hzsph]
      refine (hγ z hzsph).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with w hw
      exact (complexPoissonIntegral_eq_self_of_mem_sphere hw).symm
    have hunion : Metric.closedBall (0 : ℂ) 1 =
        Metric.ball (0 : ℂ) 1 ∪ Metric.sphere (0 : ℂ) 1 := by
      ext w
      simp only [Metric.mem_closedBall, Metric.mem_ball, Metric.mem_sphere, Set.mem_union]
      exact le_iff_lt_or_eq
    change Tendsto (complexPoissonIntegral γ)
      (nhdsWithin z (Metric.closedBall (0 : ℂ) 1)) (nhds (complexPoissonIntegral γ z))
    rw [hunion, nhdsWithin_union]
    exact hball_lim.sup hsph_lim
  · have hzball : z ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball.mpr hdist_lt
    exact (((harmonicOnNhd_complexPoissonIntegral hγ).continuousOn z hzball).continuousAt
      (Metric.isOpen_ball.mem_nhds hzball)).continuousWithinAt

/-- Uniqueness of the complex Dirichlet problem on the unit disk: two complex-valued functions
that are harmonic on `Metric.ball (0 : ℂ) 1`, continuous on `Metric.closedBall (0 : ℂ) 1`, and
agree on `Metric.sphere (0 : ℂ) 1` must agree on all of `Metric.closedBall (0 : ℂ) 1`. -/
theorem eqOn_closedBall_of_harmonicOnNhd_of_continuousOn {f₁ f₂ : ℂ → ℂ}
    (hf₁ : InnerProductSpace.HarmonicOnNhd f₁ (Metric.ball (0 : ℂ) 1))
    (hc₁ : ContinuousOn f₁ (Metric.closedBall (0 : ℂ) 1))
    (hf₂ : InnerProductSpace.HarmonicOnNhd f₂ (Metric.ball (0 : ℂ) 1))
    (hc₂ : ContinuousOn f₂ (Metric.closedBall (0 : ℂ) 1))
    (hsphere : Set.EqOn f₁ f₂ (Metric.sphere (0 : ℂ) 1)) :
    Set.EqOn f₁ f₂ (Metric.closedBall (0 : ℂ) 1) := by
  intro z hz
  by_cases hball : z ∈ Metric.ball (0 : ℂ) 1
  · have hre₁ : InnerProductSpace.HarmonicContOnCl (fun x ↦ (f₁ x).re) (Metric.ball (0 : ℂ) 1) :=
      InnerProductSpace.HarmonicContOnCl.mk_ball (hf₁.comp_CLM Complex.reCLM)
        (Complex.continuous_re.comp_continuousOn hc₁)
    have hre₂ : InnerProductSpace.HarmonicContOnCl (fun x ↦ (f₂ x).re) (Metric.ball (0 : ℂ) 1) :=
      InnerProductSpace.HarmonicContOnCl.mk_ball (hf₂.comp_CLM Complex.reCLM)
        (Complex.continuous_re.comp_continuousOn hc₂)
    have him₁ : InnerProductSpace.HarmonicContOnCl (fun x ↦ (f₁ x).im) (Metric.ball (0 : ℂ) 1) :=
      InnerProductSpace.HarmonicContOnCl.mk_ball (hf₁.comp_CLM Complex.imCLM)
        (Complex.continuous_im.comp_continuousOn hc₁)
    have him₂ : InnerProductSpace.HarmonicContOnCl (fun x ↦ (f₂ x).im) (Metric.ball (0 : ℂ) 1) :=
      InnerProductSpace.HarmonicContOnCl.mk_ball (hf₂.comp_CLM Complex.imCLM)
        (Complex.continuous_im.comp_continuousOn hc₂)
    have hre_eq : (f₁ z).re = (f₂ z).re := by
      rw [← hre₁.circleAverage_poissonKernel_smul hball,
        ← hre₂.circleAverage_poissonKernel_smul hball]
      refine Real.circleAverage_congr_sphere fun ζ hζ ↦ ?_
      rw [abs_one] at hζ
      simp [hsphere hζ]
    have him_eq : (f₁ z).im = (f₂ z).im := by
      rw [← him₁.circleAverage_poissonKernel_smul hball,
        ← him₂.circleAverage_poissonKernel_smul hball]
      refine Real.circleAverage_congr_sphere fun ζ hζ ↦ ?_
      rw [abs_one] at hζ
      simp [hsphere hζ]
    exact Complex.ext hre_eq him_eq
  · have hzsph : z ∈ Metric.sphere (0 : ℂ) 1 := by
      rw [Metric.mem_sphere]
      exact le_antisymm (Metric.mem_closedBall.mp hz)
        (not_lt.mp (by simpa [Metric.mem_ball] using hball))
    exact hsphere hzsph

private theorem complexPoissonIntegral_npow (k : ℕ) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    complexPoissonIntegral (fun ζ : ℂ ↦ ζ ^ k) z = z ^ k := by
  have hhol : Differentiable ℂ (fun ζ : ℂ ↦ ζ ^ k) := differentiable_id.pow k
  have hre : InnerProductSpace.HarmonicOnNhd (fun ζ : ℂ ↦ (ζ ^ k).re)
      (Metric.closedBall (0 : ℂ) 1) :=
    fun w _ ↦ (hhol.analyticAt w).harmonicAt_re
  have him : InnerProductSpace.HarmonicOnNhd (fun ζ : ℂ ↦ (ζ ^ k).im)
      (Metric.closedBall (0 : ℂ) 1) :=
    fun w _ ↦ (hhol.analyticAt w).harmonicAt_im
  rw [complexPoissonIntegral_apply_of_mem_ball hz, TauCeti.planarPoissonIntegral_def,
    TauCeti.planarPoissonIntegral_def, hre.circleAverage_poissonKernel_smul hz,
    him.circleAverage_poissonKernel_smul hz, mul_comm Complex.I, Complex.re_add_im]

/-- Inside the open unit disk, the complex Poisson extension of `ζ ↦ ζ ^ n` (`n : ℤ`) is `z ^ n`
for `0 ≤ n` and `(starRingEnd ℂ z) ^ (-n).toNat` for `n < 0`. -/
theorem complexPoissonIntegral_zpow (n : ℤ) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    complexPoissonIntegral (fun ζ : ℂ ↦ ζ ^ n) z =
      if 0 ≤ n then z ^ n.toNat else starRingEnd ℂ z ^ (-n).toNat := by
  split_ifs with hn
  · have hcongr : Set.EqOn (fun ζ : ℂ ↦ ζ ^ n) (fun ζ : ℂ ↦ ζ ^ n.toNat)
        (Metric.sphere (0 : ℂ) 1) := by
      intro ζ _
      dsimp only
      conv_lhs => rw [← Int.toNat_of_nonneg hn, zpow_natCast]
    rw [complexPoissonIntegral_congr_sphere hcongr hz, complexPoissonIntegral_npow n.toNat hz]
  · set k : ℕ := (-n).toNat
    have hk : n = -(k : ℤ) := by
      have hneg : 0 ≤ -n := by linarith
      have hcast : ((-n).toNat : ℤ) = -n := Int.toNat_of_nonneg hneg
      linarith
    have hcongr : Set.EqOn (fun ζ : ℂ ↦ ζ ^ n) (fun ζ : ℂ ↦ starRingEnd ℂ (ζ ^ k))
        (Metric.sphere (0 : ℂ) 1) := by
      intro ζ hζ
      dsimp only
      have hnorm : ‖ζ‖ = 1 := by simpa [Metric.mem_sphere] using hζ
      have hmul : ζ * starRingEnd ℂ ζ = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]
        norm_num
      have hinv : ζ⁻¹ = starRingEnd ℂ ζ := inv_eq_of_mul_eq_one_right hmul
      rw [hk, zpow_neg, zpow_natCast, ← inv_pow, hinv, map_pow]
    have hconj_eq : complexPoissonIntegral (fun ζ : ℂ ↦ starRingEnd ℂ (ζ ^ k)) z =
        starRingEnd ℂ (complexPoissonIntegral (fun ζ : ℂ ↦ ζ ^ k) z) := by
      have hre_fun : (fun ζ : ℂ ↦ (starRingEnd ℂ (ζ ^ k)).re) = fun ζ : ℂ ↦ (ζ ^ k).re := by
        ext ζ
        exact Complex.conj_re (ζ ^ k)
      have him : TauCeti.planarPoissonIntegral (fun ζ : ℂ ↦ (starRingEnd ℂ (ζ ^ k)).im) 0 1 z =
          -TauCeti.planarPoissonIntegral (fun ζ : ℂ ↦ (ζ ^ k).im) 0 1 z := by
        have hnegfun : (fun ζ : ℂ ↦ (starRingEnd ℂ (ζ ^ k)).im) =
            (-1 : ℝ) • (fun ζ : ℂ ↦ (ζ ^ k).im) := by
          ext ζ
          rw [Pi.smul_apply, smul_eq_mul, neg_one_mul, Complex.conj_im]
        rw [hnegfun, TauCeti.planarPoissonIntegral_smul, neg_one_smul]
      rw [complexPoissonIntegral_apply_of_mem_ball hz, complexPoissonIntegral_apply_of_mem_ball hz,
        hre_fun, him]
      apply Complex.ext <;> simp
    rw [complexPoissonIntegral_congr_sphere hcongr hz, hconj_eq,
      complexPoissonIntegral_npow k hz, map_pow]

private lemma planarPoissonIntegral_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℝ) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) (hci : ∀ i ∈ s, CircleIntegrable (f i) 0 1) :
    TauCeti.planarPoissonIntegral (∑ i ∈ s, f i) 0 1 z =
      ∑ i ∈ s, TauCeti.planarPoissonIntegral (f i) 0 1 z := by
  classical
  have hz_not_sph : z ∉ Metric.sphere (0 : ℂ) |(1 : ℝ)| := by
    rw [abs_one]
    exact Set.disjoint_right.mp Metric.sphere_disjoint_ball hz
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    exact TauCeti.planarPoissonIntegral_zero 0 1 z
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      TauCeti.planarPoissonIntegral_add (hci a (Finset.mem_insert_self a s))
        (CircleIntegrable.sum s fun i hi ↦ hci i (Finset.mem_insert_of_mem hi)) hz_not_sph,
      ih fun i hi ↦ hci i (Finset.mem_insert_of_mem hi)]

/-- Inside the open unit disk, the complex Poisson extension of an absolutely summable Laurent
series $\sum_{n \in \mathbb{Z}} c_n \zeta^n$ on the unit circle equals the harmonic power series
$c_0 + \sum_{n \ge 1} c_n z^n + \sum_{n \ge 1} c_{-n} \overline{z}^n$. -/
theorem complexPoissonIntegral_eq_tsum_of_hasSum_laurent {γ : ℂ → ℂ} {c : ℤ → ℂ}
    (hc : Summable (fun n : ℤ ↦ ‖c n‖))
    (hγ : ∀ ζ ∈ Metric.sphere (0 : ℂ) 1, HasSum (fun n : ℤ ↦ c n * ζ ^ n) (γ ζ))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    complexPoissonIntegral γ z =
      c 0 + (∑' n : ℕ, c (n + 1 : ℕ) * z ^ (n + 1)) +
        ∑' n : ℕ, c (-(n + 1 : ℕ)) * starRingEnd ℂ z ^ (n + 1) := by
  have hz1 : ‖z‖ ≤ 1 := by simpa [Metric.mem_ball] using (Metric.mem_ball.mp hz).le
  have hc_pos : Summable (fun n : ℕ ↦ ‖c (n + 1 : ℕ)‖) :=
    hc.comp_injective fun m n h ↦ by omega
  have hc_neg : Summable (fun n : ℕ ↦ ‖c (-(n + 1 : ℕ))‖) :=
    hc.comp_injective fun m n h ↦ by omega
  have hsum_pos_z : Summable (fun n : ℕ ↦ c (n + 1 : ℕ) * z ^ (n + 1)) := by
    refine Summable.of_norm_bounded hc_pos fun n ↦ ?_
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz1)
  have hsum_neg_z : Summable (fun n : ℕ ↦ c (-(n + 1 : ℕ)) * starRingEnd ℂ z ^ (n + 1)) := by
    refine Summable.of_norm_bounded hc_neg fun n ↦ ?_
    rw [norm_mul, norm_pow, Complex.norm_conj]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz1)
  have hsphere_ne : ∀ ζ ∈ Metric.sphere (0 : ℂ) 1, ζ ≠ 0 := by
    intro ζ hζ h0
    simp [h0] at hζ
  let S : ℕ → ℂ → ℂ := fun N ζ ↦
    c 0 + (∑ n ∈ Finset.range N, c (n + 1 : ℕ) * ζ ^ (n + 1)) +
      ∑ n ∈ Finset.range N, c (-(n + 1 : ℕ)) * ζ ^ (-(n + 1 : ℕ) : ℤ)
  have hci_pos (n : ℕ) : CircleIntegrable (fun ζ : ℂ ↦ (c (n + 1 : ℕ) * ζ ^ (n + 1)).re) 0 1 := by
    have hc_cont : Continuous (fun ζ : ℂ ↦ (c (n + 1 : ℕ) * ζ ^ (n + 1)).re) := by fun_prop
    exact hc_cont.continuousOn.circleIntegrable'
  have hci_neg (n : ℕ) :
      CircleIntegrable (fun ζ : ℂ ↦ (c (-(n + 1 : ℕ)) * ζ ^ (-(n + 1 : ℕ) : ℤ)).re) 0 1 := by
    have hcont : ContinuousOn (fun ζ : ℂ ↦ (c (-(n + 1 : ℕ)) * ζ ^ (-(n + 1 : ℕ) : ℤ)).re)
        (Metric.sphere (0 : ℂ) |(1 : ℝ)|) := by
      rw [abs_one]
      exact Complex.continuous_re.comp_continuousOn
        (ContinuousOn.mul continuousOn_const
          (ContinuousOn.zpow₀ continuousOn_id _ fun ζ hζ ↦ Or.inl (hsphere_ne ζ hζ)))
    exact hcont.circleIntegrable'
  have hci_pos_im (n : ℕ) :
      CircleIntegrable (fun ζ : ℂ ↦ (c (n + 1 : ℕ) * ζ ^ (n + 1)).im) 0 1 := by
    have hc_cont : Continuous (fun ζ : ℂ ↦ (c (n + 1 : ℕ) * ζ ^ (n + 1)).im) := by fun_prop
    exact hc_cont.continuousOn.circleIntegrable'
  have hci_neg_im (n : ℕ) :
      CircleIntegrable (fun ζ : ℂ ↦ (c (-(n + 1 : ℕ)) * ζ ^ (-(n + 1 : ℕ) : ℤ)).im) 0 1 := by
    have hcont : ContinuousOn (fun ζ : ℂ ↦ (c (-(n + 1 : ℕ)) * ζ ^ (-(n + 1 : ℕ) : ℤ)).im)
        (Metric.sphere (0 : ℂ) |(1 : ℝ)|) := by
      rw [abs_one]
      exact Complex.continuous_im.comp_continuousOn
        (ContinuousOn.mul continuousOn_const
          (ContinuousOn.zpow₀ continuousOn_id _ fun ζ hζ ↦ Or.inl (hsphere_ne ζ hζ)))
    exact hcont.circleIntegrable'
  have hS_eval (N : ℕ) : complexPoissonIntegral (S N) z =
      c 0 + (∑ n ∈ Finset.range N, c (n + 1 : ℕ) * z ^ (n + 1)) +
        ∑ n ∈ Finset.range N, c (-(n + 1 : ℕ)) * starRingEnd ℂ z ^ (n + 1) := by
    have hz_not_sph : z ∉ Metric.sphere (0 : ℂ) |(1 : ℝ)| := by
      rw [abs_one]
      exact Set.disjoint_right.mp Metric.sphere_disjoint_ball hz
    have hz' : z ∈ Metric.ball (0 : ℂ) |(1 : ℝ)| := by rwa [abs_one]
    have hre_eq : TauCeti.planarPoissonIntegral (fun ζ ↦ (S N ζ).re) 0 1 z =
        (c 0 + (∑ n ∈ Finset.range N, c (n + 1 : ℕ) * z ^ (n + 1)) +
          ∑ n ∈ Finset.range N, c (-(n + 1 : ℕ)) * starRingEnd ℂ z ^ (n + 1)).re := by
      have hdecomp : (fun ζ ↦ (S N ζ).re) =
          (fun _ ↦ (c 0).re) +
            ((∑ n ∈ Finset.range N, fun ζ ↦ (c (n + 1 : ℕ) * ζ ^ (n + 1)).re) +
              ∑ n ∈ Finset.range N, fun ζ ↦ (c (-(n + 1 : ℕ)) * ζ ^ (-(n + 1 : ℕ) : ℤ)).re) := by
        ext ζ
        simp only [S, Pi.add_apply, Finset.sum_apply, Complex.add_re, Complex.re_sum]
        ring
      rw [hdecomp, TauCeti.planarPoissonIntegral_add
          (circleIntegrable_const _ 0 1)
          ((CircleIntegrable.sum _ fun n _ ↦ hci_pos n).add
            (CircleIntegrable.sum _ fun n _ ↦ hci_neg n))
          hz_not_sph,
        TauCeti.planarPoissonIntegral_add
          (CircleIntegrable.sum _ fun n _ ↦ hci_pos n)
          (CircleIntegrable.sum _ fun n _ ↦ hci_neg n)
          hz_not_sph,
        TauCeti.planarPoissonIntegral_const hz',
        planarPoissonIntegral_sum (Finset.range N) _ hz fun n _ ↦ hci_pos n,
        planarPoissonIntegral_sum (Finset.range N) _ hz fun n _ ↦ hci_neg n]
      have hterm1 : ∀ n : ℕ,
          TauCeti.planarPoissonIntegral (fun ζ : ℂ ↦ (c (n + 1 : ℕ) * ζ ^ (n + 1)).re) 0 1 z =
            (c (n + 1 : ℕ) * z ^ (n + 1)).re := by
        intro n
        have hrot := re_mul_complexPoissonIntegral (c (n + 1 : ℕ))
          (by fun_prop : ContinuousOn (fun ζ : ℂ ↦ ζ ^ (n + 1)) (Metric.sphere (0 : ℂ) 1)) hz
        rw [complexPoissonIntegral_npow (n + 1) hz] at hrot
        exact hrot.symm
      have hterm2 : ∀ n : ℕ,
          TauCeti.planarPoissonIntegral
              (fun ζ : ℂ ↦ (c (-(n + 1 : ℕ)) * ζ ^ (-(n + 1 : ℕ) : ℤ)).re) 0 1 z =
            (c (-(n + 1 : ℕ)) * starRingEnd ℂ z ^ (n + 1)).re := by
        intro n
        have hrot := re_mul_complexPoissonIntegral (c (-(n + 1 : ℕ)))
          (ContinuousOn.zpow₀ continuousOn_id (-(n + 1 : ℕ) : ℤ)
            fun ζ hζ ↦ Or.inl (hsphere_ne ζ hζ) :
              ContinuousOn (fun ζ : ℂ ↦ ζ ^ (-(n + 1 : ℕ) : ℤ)) (Metric.sphere (0 : ℂ) 1)) hz
        have hzpow := complexPoissonIntegral_zpow (-(n + 1 : ℕ) : ℤ) hz
        have hnotle : ¬ (0 : ℤ) ≤ -(n + 1 : ℕ) := by omega
        have htonat : (-(-(n + 1 : ℕ) : ℤ)).toNat = n + 1 := by simp
        rw [ite_eq_right hnotle, htonat] at hzpow
        dsimp only [id_eq] at hrot
        rw [hzpow] at hrot
        exact hrot.symm
      simp_rw [hterm1, hterm2, Complex.add_re, Complex.re_sum]
      ring
    have him_eq : TauCeti.planarPoissonIntegral (fun ζ ↦ (S N ζ).im) 0 1 z =
        (c 0 + (∑ n ∈ Finset.range N, c (n + 1 : ℕ) * z ^ (n + 1)) +
          ∑ n ∈ Finset.range N, c (-(n + 1 : ℕ)) * starRingEnd ℂ z ^ (n + 1)).im := by
      have hdecomp : (fun ζ ↦ (S N ζ).im) =
          (fun _ ↦ (c 0).im) +
            ((∑ n ∈ Finset.range N, fun ζ ↦ (c (n + 1 : ℕ) * ζ ^ (n + 1)).im) +
              ∑ n ∈ Finset.range N, fun ζ ↦ (c (-(n + 1 : ℕ)) * ζ ^ (-(n + 1 : ℕ) : ℤ)).im) := by
        ext ζ
        simp only [S, Pi.add_apply, Finset.sum_apply, Complex.add_im, Complex.im_sum]
        ring
      rw [hdecomp, TauCeti.planarPoissonIntegral_add
          (circleIntegrable_const _ 0 1)
          ((CircleIntegrable.sum _ fun n _ ↦ hci_pos_im n).add
            (CircleIntegrable.sum _ fun n _ ↦ hci_neg_im n))
          hz_not_sph,
        TauCeti.planarPoissonIntegral_add
          (CircleIntegrable.sum _ fun n _ ↦ hci_pos_im n)
          (CircleIntegrable.sum _ fun n _ ↦ hci_neg_im n)
          hz_not_sph,
        TauCeti.planarPoissonIntegral_const hz',
        planarPoissonIntegral_sum (Finset.range N) _ hz fun n _ ↦ hci_pos_im n,
        planarPoissonIntegral_sum (Finset.range N) _ hz fun n _ ↦ hci_neg_im n]
      have hterm1 : ∀ n : ℕ,
          TauCeti.planarPoissonIntegral (fun ζ : ℂ ↦ (c (n + 1 : ℕ) * ζ ^ (n + 1)).im) 0 1 z =
            (c (n + 1 : ℕ) * z ^ (n + 1)).im := by
        intro n
        have hrot := re_mul_complexPoissonIntegral (-Complex.I * c (n + 1 : ℕ))
          (by fun_prop : ContinuousOn (fun ζ : ℂ ↦ ζ ^ (n + 1)) (Metric.sphere (0 : ℂ) 1)) hz
        rw [complexPoissonIntegral_npow (n + 1) hz] at hrot
        have hmul_im (w : ℂ) : (-Complex.I * c (n + 1 : ℕ) * w).re = (c (n + 1 : ℕ) * w).im := by
          simp [mul_assoc, Complex.mul_re, Complex.mul_im]
        simpa only [hmul_im] using hrot.symm
      have hterm2 : ∀ n : ℕ,
          TauCeti.planarPoissonIntegral
              (fun ζ : ℂ ↦ (c (-(n + 1 : ℕ)) * ζ ^ (-(n + 1 : ℕ) : ℤ)).im) 0 1 z =
            (c (-(n + 1 : ℕ)) * starRingEnd ℂ z ^ (n + 1)).im := by
        intro n
        have hrot := re_mul_complexPoissonIntegral (-Complex.I * c (-(n + 1 : ℕ)))
          (ContinuousOn.zpow₀ continuousOn_id (-(n + 1 : ℕ) : ℤ)
            fun ζ hζ ↦ Or.inl (hsphere_ne ζ hζ) :
              ContinuousOn (fun ζ : ℂ ↦ ζ ^ (-(n + 1 : ℕ) : ℤ)) (Metric.sphere (0 : ℂ) 1)) hz
        have hzpow := complexPoissonIntegral_zpow (-(n + 1 : ℕ) : ℤ) hz
        have hnotle : ¬ (0 : ℤ) ≤ -(n + 1 : ℕ) := by omega
        have htonat : (-(-(n + 1 : ℕ) : ℤ)).toNat = n + 1 := by simp
        rw [ite_eq_right hnotle, htonat] at hzpow
        dsimp only [id_eq] at hrot
        rw [hzpow] at hrot
        have hmul_im (w : ℂ) :
            (-Complex.I * c (-(n + 1 : ℕ)) * w).re = (c (-(n + 1 : ℕ)) * w).im := by
          simp [mul_assoc, Complex.mul_re, Complex.mul_im]
        simpa only [hmul_im] using hrot.symm
      simp_rw [hterm1, hterm2, Complex.add_im, Complex.im_sum]
      ring
    rw [complexPoissonIntegral_apply_of_mem_ball hz, hre_eq, him_eq, mul_comm Complex.I,
      Complex.re_add_im]
  have hS_tendsto_sphere : ∀ ζ ∈ Metric.sphere (0 : ℂ) 1,
      Tendsto (fun N ↦ S N ζ) atTop (nhds (γ ζ)) := by
    intro ζ hζ
    have hsum_ζ : Summable (fun n : ℤ ↦ c n * ζ ^ n) := (hγ ζ hζ).summable
    have hsum_nat_ζ : Summable (fun n : ℕ ↦ c (n : ℤ) * ζ ^ (n : ℤ)) :=
      hsum_ζ.comp_injective Nat.cast_injective
    have hsum_pos_ζ : Summable (fun n : ℕ ↦ c (n + 1 : ℕ) * ζ ^ (n + 1)) := by
      have h1 := hsum_nat_ζ.comp_injective (add_left_injective 1)
      simpa [Function.comp_def, zpow_natCast] using h1
    have hsum_neg_ζ : Summable (fun n : ℕ ↦ c (-(n + 1 : ℕ)) * ζ ^ (-(n + 1 : ℕ) : ℤ)) :=
      hsum_ζ.comp_injective fun m n (h : (-(m + 1 : ℕ) : ℤ) = -(n + 1 : ℕ)) ↦ by omega
    have hγ_split : γ ζ = c 0 + (∑' n : ℕ, c (n + 1 : ℕ) * ζ ^ (n + 1)) +
        ∑' n : ℕ, c (-(n + 1 : ℕ)) * ζ ^ (-(n + 1 : ℕ) : ℤ) := by
      rw [← (hγ ζ hζ).tsum_eq, tsum_of_nat_of_neg_add_one hsum_nat_ζ hsum_neg_ζ,
        hsum_nat_ζ.tsum_eq_zero_add]
      simp [Nat.cast_add_one, zpow_add₀ (hsphere_ne ζ hζ), zpow_natCast, pow_succ, add_assoc]
    rw [hγ_split]
    exact (tendsto_const_nhds.add hsum_pos_ζ.hasSum.tendsto_sum_nat).add
      hsum_neg_ζ.hasSum.tendsto_sum_nat
  obtain ⟨K, hK⟩ := (isCompact_sphere (0 : ℂ) 1).exists_bound_of_continuousOn
    (TauCeti.continuousOn_poissonKernel (c := 0)
      (Set.disjoint_right.mp Metric.sphere_disjoint_ball hz))
  set M : ℝ := max K 0 * (‖c 0‖ + (∑' n : ℕ, ‖c (n + 1 : ℕ)‖) + ∑' n : ℕ, ‖c (-(n + 1 : ℕ))‖)
  have hS_bound (N : ℕ) (ζ : ℂ) (hζ : ζ ∈ Metric.sphere (0 : ℂ) 1) :
      ‖S N ζ‖ ≤ ‖c 0‖ + (∑' n : ℕ, ‖c (n + 1 : ℕ)‖) + ∑' n : ℕ, ‖c (-(n + 1 : ℕ))‖ := by
    have hnorm : ‖ζ‖ = 1 := by simpa [Metric.mem_sphere] using hζ
    have h1 : ‖∑ n ∈ Finset.range N, c (n + 1 : ℕ) * ζ ^ (n + 1)‖ ≤
        ∑' n : ℕ, ‖c (n + 1 : ℕ)‖ := by
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∑ n ∈ Finset.range N, ‖c (n + 1 : ℕ) * ζ ^ (n + 1)‖ =
          ∑ n ∈ Finset.range N, ‖c (n + 1 : ℕ)‖ := by
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        simp [norm_pow, hnorm]
      rw [hterm]
      exact hc_pos.sum_le_tsum (Finset.range N) fun _ _ ↦ norm_nonneg _
    have h2 : ‖∑ n ∈ Finset.range N, c (-(n + 1 : ℕ)) * ζ ^ (-(n + 1 : ℕ) : ℤ)‖ ≤
        ∑' n : ℕ, ‖c (-(n + 1 : ℕ))‖ := by
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∑ n ∈ Finset.range N, ‖c (-(n + 1 : ℕ)) * ζ ^ (-(n + 1 : ℕ) : ℤ)‖ =
          ∑ n ∈ Finset.range N, ‖c (-(n + 1 : ℕ))‖ := by
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        simp [norm_zpow, hnorm]
      rw [hterm]
      exact hc_neg.sum_le_tsum (Finset.range N) fun _ _ ↦ norm_nonneg _
    calc
      ‖S N ζ‖ ≤ ‖c 0 + ∑ n ∈ Finset.range N, c (n + 1 : ℕ) * ζ ^ (n + 1)‖ +
          ‖∑ n ∈ Finset.range N, c (-(n + 1 : ℕ)) * ζ ^ (-(n + 1 : ℕ) : ℤ)‖ := norm_add_le _ _
      _ ≤ ‖c 0‖ + ‖∑ n ∈ Finset.range N, c (n + 1 : ℕ) * ζ ^ (n + 1)‖ +
          ‖∑ n ∈ Finset.range N, c (-(n + 1 : ℕ)) * ζ ^ (-(n + 1 : ℕ) : ℤ)‖ := by
        gcongr
        exact norm_add_le _ _
      _ ≤ ‖c 0‖ + (∑' n : ℕ, ‖c (n + 1 : ℕ)‖) + ∑' n : ℕ, ‖c (-(n + 1 : ℕ))‖ := by linarith
  have hre_dct : Tendsto (fun N ↦ TauCeti.planarPoissonIntegral (fun ζ ↦ (S N ζ).re) 0 1 z)
      atTop (nhds (TauCeti.planarPoissonIntegral (fun ζ ↦ (γ ζ).re) 0 1 z)) := by
    simp only [TauCeti.planarPoissonIntegral_def, Real.circleAverage_def, smul_eq_mul]
    refine tendsto_const_nhds.mul ?_
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ M)
      (Eventually.of_forall fun N ↦ ?_) (Eventually.of_forall fun N ↦ ?_)
      intervalIntegrable_const (Eventually.of_forall fun t _ ↦ ?_)
    · refine Continuous.aestronglyMeasurable ?_
      have hK_cont : Continuous (fun t : ℝ ↦ poissonKernel 0 z (circleMap 0 1 t)) :=
        (TauCeti.continuousOn_poissonKernel (c := 0)
          (Set.disjoint_right.mp Metric.sphere_disjoint_ball hz)).comp_continuous
          (continuous_circleMap 0 1) fun t ↦ circleMap_mem_sphere 0 one_pos.le t
      have hS_cont : Continuous (fun t : ℝ ↦ (S N (circleMap 0 1 t)).re) := by
        refine Complex.continuous_re.comp ?_
        have h1 : Continuous (fun t : ℝ ↦
            ∑ n ∈ Finset.range N, c (n + 1 : ℕ) * (circleMap 0 1 t) ^ (n + 1)) := by
          fun_prop
        have h2 : Continuous (fun t : ℝ ↦
            ∑ n ∈ Finset.range N, c (-(n + 1 : ℕ)) * (circleMap 0 1 t) ^ (-(n + 1 : ℕ) : ℤ)) := by
          have hzpow : ∀ n : ℕ, Continuous (fun t : ℝ ↦
              c (-(n + 1 : ℕ)) * (circleMap 0 1 t) ^ (-(n + 1 : ℕ) : ℤ)) := fun n ↦
            continuous_const.mul (Continuous.zpow₀ (continuous_circleMap 0 1) _ fun t ↦
              Or.inl (hsphere_ne _ (circleMap_mem_sphere 0 one_pos.le t)))
          fun_prop
        exact (continuous_const.add h1).add h2
      exact hK_cont.mul hS_cont
    · refine Eventually.of_forall fun t _ ↦ ?_
      have hmem : circleMap 0 1 t ∈ Metric.sphere (0 : ℂ) 1 := circleMap_mem_sphere 0 one_pos.le t
      rw [Pi.mul_apply, Real.norm_eq_abs, abs_mul]
      have hK_le : |poissonKernel 0 z (circleMap 0 1 t)| ≤ max K 0 :=
        (hK (circleMap 0 1 t) hmem).trans (le_max_left _ _)
      have hS_le : |(S N (circleMap 0 1 t)).re| ≤
          ‖c 0‖ + (∑' n : ℕ, ‖c (n + 1 : ℕ)‖) + ∑' n : ℕ, ‖c (-(n + 1 : ℕ))‖ :=
        (Complex.abs_re_le_norm _).trans (hS_bound N _ hmem)
      exact mul_le_mul hK_le hS_le (abs_nonneg _) (le_max_right _ _)
    · exact tendsto_const_nhds.mul
        (Complex.continuous_re.tendsto _ |>.comp
          (hS_tendsto_sphere _ (circleMap_mem_sphere 0 one_pos.le t)))
  have him_dct : Tendsto (fun N ↦ TauCeti.planarPoissonIntegral (fun ζ ↦ (S N ζ).im) 0 1 z)
      atTop (nhds (TauCeti.planarPoissonIntegral (fun ζ ↦ (γ ζ).im) 0 1 z)) := by
    simp only [TauCeti.planarPoissonIntegral_def, Real.circleAverage_def, smul_eq_mul]
    refine tendsto_const_nhds.mul ?_
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ M)
      (Eventually.of_forall fun N ↦ ?_) (Eventually.of_forall fun N ↦ ?_)
      intervalIntegrable_const (Eventually.of_forall fun t _ ↦ ?_)
    · refine Continuous.aestronglyMeasurable ?_
      have hK_cont : Continuous (fun t : ℝ ↦ poissonKernel 0 z (circleMap 0 1 t)) :=
        (TauCeti.continuousOn_poissonKernel (c := 0)
          (Set.disjoint_right.mp Metric.sphere_disjoint_ball hz)).comp_continuous
          (continuous_circleMap 0 1) fun t ↦ circleMap_mem_sphere 0 one_pos.le t
      have hS_cont : Continuous (fun t : ℝ ↦ (S N (circleMap 0 1 t)).im) := by
        refine Complex.continuous_im.comp ?_
        have h1 : Continuous (fun t : ℝ ↦
            ∑ n ∈ Finset.range N, c (n + 1 : ℕ) * (circleMap 0 1 t) ^ (n + 1)) := by
          fun_prop
        have h2 : Continuous (fun t : ℝ ↦
            ∑ n ∈ Finset.range N, c (-(n + 1 : ℕ)) * (circleMap 0 1 t) ^ (-(n + 1 : ℕ) : ℤ)) := by
          have hzpow : ∀ n : ℕ, Continuous (fun t : ℝ ↦
              c (-(n + 1 : ℕ)) * (circleMap 0 1 t) ^ (-(n + 1 : ℕ) : ℤ)) := fun n ↦
            continuous_const.mul (Continuous.zpow₀ (continuous_circleMap 0 1) _ fun t ↦
              Or.inl (hsphere_ne _ (circleMap_mem_sphere 0 one_pos.le t)))
          fun_prop
        exact (continuous_const.add h1).add h2
      exact hK_cont.mul hS_cont
    · refine Eventually.of_forall fun t _ ↦ ?_
      have hmem : circleMap 0 1 t ∈ Metric.sphere (0 : ℂ) 1 := circleMap_mem_sphere 0 one_pos.le t
      rw [Pi.mul_apply, Real.norm_eq_abs, abs_mul]
      have hK_le : |poissonKernel 0 z (circleMap 0 1 t)| ≤ max K 0 :=
        (hK (circleMap 0 1 t) hmem).trans (le_max_left _ _)
      have hS_le : |(S N (circleMap 0 1 t)).im| ≤
          ‖c 0‖ + (∑' n : ℕ, ‖c (n + 1 : ℕ)‖) + ∑' n : ℕ, ‖c (-(n + 1 : ℕ))‖ :=
        (Complex.abs_im_le_norm _).trans (hS_bound N _ hmem)
      exact mul_le_mul hK_le hS_le (abs_nonneg _) (le_max_right _ _)
    · exact tendsto_const_nhds.mul
        (Complex.continuous_im.tendsto _ |>.comp
          (hS_tendsto_sphere _ (circleMap_mem_sphere 0 one_pos.le t)))
  have hlim1 : Tendsto (fun N ↦ complexPoissonIntegral (S N) z) atTop
      (nhds (complexPoissonIntegral γ z)) := by
    simp_rw [complexPoissonIntegral_apply_of_mem_ball hz]
    exact (Complex.continuous_ofReal.tendsto _ |>.comp hre_dct).add
      (tendsto_const_nhds.mul (Complex.continuous_ofReal.tendsto _ |>.comp him_dct))
  have hlim2 : Tendsto (fun N ↦ complexPoissonIntegral (S N) z) atTop
      (nhds (c 0 + (∑' n : ℕ, c (n + 1 : ℕ) * z ^ (n + 1)) +
        ∑' n : ℕ, c (-(n + 1 : ℕ)) * starRingEnd ℂ z ^ (n + 1))) := by
    simp_rw [hS_eval]
    exact (tendsto_const_nhds.add hsum_pos_z.hasSum.tendsto_sum_nat).add
      hsum_neg_z.hasSum.tendsto_sum_nat
  exact tendsto_nhds_unique hlim1 hlim2

end ComplexPoisson

/-! ### Real Blaschke factors and smooth circle lifts -/

section RealBlaschke

/-- The real Blaschke factor $b_r(z) = (z - r) / (1 - r z)$ for $r \in \mathbb{R}$. -/
noncomputable def realBlaschke (r : ℝ) (z : ℂ) : ℂ :=
  (z - (r : ℂ)) / (1 - (r : ℂ) * z)

/-- Function-level unfolding of `Complex.realBlaschke`. -/
theorem realBlaschke_def (r : ℝ) :
    realBlaschke r = fun z ↦ (z - (r : ℂ)) / (1 - (r : ℂ) * z) := rfl

/-- Pointwise evaluation of `Complex.realBlaschke`. -/
@[simp, grind =]
theorem realBlaschke_apply (r : ℝ) (z : ℂ) :
    realBlaschke r z = (z - (r : ℂ)) / (1 - (r : ℂ) * z) := rfl

/-- For `|r| < 1` and `‖z‖ ≤ 1`, the denominator `1 - r * z` of `Complex.realBlaschke r z` does not
vanish. -/
theorem one_sub_ofReal_mul_ne_zero {r : ℝ} (hr : |r| < 1) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    1 - (r : ℂ) * z ≠ 0 := by
  intro h0
  have h1 : (r : ℂ) * z = 1 := (sub_eq_zero.mp h0).symm
  have hnorm : ‖(r : ℂ) * z‖ = 1 := by rw [h1, norm_one]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs] at hnorm
  have hle : |r| * ‖z‖ ≤ |r| * 1 := mul_le_mul_of_nonneg_left hz (abs_nonneg r)
  linarith

/-- On the unit circle `Metric.sphere (0 : ℂ) 1`, every real Blaschke factor with `|r| < 1` has
modulus `1`. -/
theorem norm_realBlaschke_eq_one {r : ℝ} (hr : |r| < 1) {z : ℂ}
    (hz : z ∈ Metric.sphere (0 : ℂ) 1) :
    ‖realBlaschke r z‖ = 1 := by
  have hznorm : ‖z‖ = 1 := by simpa [Metric.mem_sphere] using hz
  have hden : 1 - (r : ℂ) * z ≠ 0 := one_sub_ofReal_mul_ne_zero hr hznorm.le
  rw [realBlaschke_apply, norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.mpr hden)]
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  apply Complex.ofReal_inj.mp
  rw [Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_conj_mul_self]
  have hconj_z : starRingEnd ℂ z * z = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hznorm]
    norm_num
  simp only [map_sub, map_one, map_mul, Complex.conj_ofReal]
  calc
    (starRingEnd ℂ z - (r : ℂ)) * (z - (r : ℂ))
        = starRingEnd ℂ z * z - (r : ℂ) * starRingEnd ℂ z - (r : ℂ) * z + (r : ℂ) ^ 2 := by
      ring
    _ = 1 - (r : ℂ) * starRingEnd ℂ z - (r : ℂ) * z + (r : ℂ) ^ 2 * (starRingEnd ℂ z * z) := by
      rw [hconj_z]
      ring
    _ = (1 - (r : ℂ) * starRingEnd ℂ z) * (1 - (r : ℂ) * z) := by ring

/-- For `|r| < 1`, `Complex.realBlaschke r` is complex-differentiable at every point of the closed
unit disk. -/
theorem differentiableAt_realBlaschke {r : ℝ} (hr : |r| < 1) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    DifferentiableAt ℂ (realBlaschke r) z := by
  rw [realBlaschke_def]
  exact (differentiableAt_id.sub (differentiableAt_const _)).div
    ((differentiableAt_const _).sub ((differentiableAt_const _).mul differentiableAt_id))
    (one_sub_ofReal_mul_ne_zero hr hz)

/-- Complex derivative of `Complex.realBlaschke r` on the closed unit disk:
$b_r'(z) = (1 - r^2) / (1 - r z)^2$. -/
theorem deriv_realBlaschke {r : ℝ} (hr : |r| < 1) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    deriv (realBlaschke r) z = ((1 - r ^ 2 : ℝ) : ℂ) / (1 - (r : ℂ) * z) ^ 2 := by
  have hnum : HasDerivAt (fun w : ℂ ↦ w - (r : ℂ)) 1 z :=
    (hasDerivAt_id z).sub_const (r : ℂ)
  have hden : HasDerivAt (fun w : ℂ ↦ 1 - (r : ℂ) * w) (-(r : ℂ)) z :=
    ((hasDerivAt_const z (1 : ℂ)).sub ((hasDerivAt_id z).const_mul (r : ℂ))).congr_deriv
      (by ring)
  have hquot := hnum.div hden (one_sub_ofReal_mul_ne_zero hr hz)
  change deriv ((fun w : ℂ ↦ w - (r : ℂ)) / fun w : ℂ ↦ 1 - (r : ℂ) * w) z = _
  rw [hquot.deriv]
  push_cast
  ring

private theorem one_sub_two_mul_cos_add_sq_pos {r : ℝ} (hr : |r| < 1) (t : ℝ) :
    0 < 1 - 2 * r * Real.cos t + r ^ 2 := by
  have habs : |r * Real.cos t| ≤ |r| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg r) (Real.abs_cos_le_one t)
  have hle : r * Real.cos t ≤ |r| := (le_abs_self _).trans habs
  have hsq : |r| ^ 2 = r ^ 2 := sq_abs r
  nlinarith [abs_lt.mp hr]

/-- Angular logarithmic derivative of `Complex.realBlaschke r` along the unit circle
$t \mapsto e^{it}$:
$e^{it} b_r'(e^{it}) / b_r(e^{it}) = (1 - r^2) / (1 - 2 r \cos t + r^2)$. -/
theorem exp_mul_deriv_div_realBlaschke {r : ℝ} (hr : |r| < 1) (t : ℝ) :
    let z := Complex.exp ((t : ℂ) * Complex.I)
    z * deriv (realBlaschke r) z / realBlaschke r z =
      (((1 - r ^ 2) / (1 - 2 * r * Real.cos t + r ^ 2) : ℝ) : ℂ) := by
  intro z
  have hznorm : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I t
  have hzsph : z ∈ Metric.sphere (0 : ℂ) 1 := by simpa [Metric.mem_sphere] using hznorm
  have hz_ne : z ≠ 0 := Complex.exp_ne_zero _
  have hden1 : 1 - (r : ℂ) * z ≠ 0 := one_sub_ofReal_mul_ne_zero hr hznorm.le
  have hnum1 : z - (r : ℂ) ≠ 0 := by
    intro h0
    have hb0 : realBlaschke r z = 0 := by simp [realBlaschke_apply, h0]
    have h1 := norm_realBlaschke_eq_one hr hzsph
    rw [hb0, norm_zero] at h1
    norm_num at h1
  have hz_add_inv : z + z⁻¹ = 2 * (Real.cos t : ℂ) := by
    have hinv : z⁻¹ = Complex.exp (-(t : ℂ) * Complex.I) := by
      rw [← Complex.exp_neg, neg_mul]
    have hcos : (Real.cos t : ℂ) =
        (Complex.exp ((t : ℂ) * Complex.I) + Complex.exp (-(t : ℂ) * Complex.I)) / 2 := by
      have h1 : Complex.exp ((t : ℂ) * Complex.I) =
          (Real.cos t : ℂ) + (Real.sin t : ℂ) * Complex.I := by
        rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
      have h2 : Complex.exp (-(t : ℂ) * Complex.I) =
          (Real.cos t : ℂ) - (Real.sin t : ℂ) * Complex.I := by
        have hneg : -(t : ℂ) * Complex.I = ((-t : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [hneg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          Real.cos_neg, Real.sin_neg]
        push_cast
        ring
      rw [h1, h2]
      ring
    rw [hinv, hcos]
    dsimp only [z]
    ring
  have hprod : (1 - (r : ℂ) * z) * (z - (r : ℂ)) =
      z * ((1 - 2 * r * Real.cos t + r ^ 2 : ℝ) : ℂ) := by
    calc
      (1 - (r : ℂ) * z) * (z - (r : ℂ))
          = z * (1 + (r : ℂ) ^ 2 - (r : ℂ) * (z + z⁻¹)) := by
        field_simp [hz_ne]
        ring
      _ = z * ((1 - 2 * r * Real.cos t + r ^ 2 : ℝ) : ℂ) := by
        rw [hz_add_inv]
        push_cast
        ring
  rw [deriv_realBlaschke hr hznorm.le, realBlaschke_apply]
  have hdiv :
      z * (((1 - r ^ 2 : ℝ) : ℂ) / (1 - (r : ℂ) * z) ^ 2) / ((z - (r : ℂ)) / (1 - (r : ℂ) * z)) =
        (z * ((1 - r ^ 2 : ℝ) : ℂ)) / ((1 - (r : ℂ) * z) * (z - (r : ℂ))) := by
    field_simp [hden1, hnum1]
  rw [hdiv, hprod, mul_div_mul_left _ _ hz_ne, Complex.ofReal_div]

/-- Every real Blaschke factor $b_r$ (`|r| < 1`) admits a $C^\infty$ strictly increasing
$2\pi$-equivariant lift $\vartheta : \mathbb{R} \to \mathbb{R}$ with
$\vartheta'(t) = (1 - r^2) / (1 - 2 r \cos t + r^2)$ and $\exp(i \vartheta(t)) = b_r(e^{it})$. -/
theorem exists_contDiff_lift_realBlaschke {r : ℝ} (hr : |r| < 1) :
    ∃ ϑ : ℝ → ℝ, ContDiff ℝ ∞ ϑ ∧
      (∀ t : ℝ, deriv ϑ t = (1 - r ^ 2) / (1 - 2 * r * Real.cos t + r ^ 2)) ∧
      (∀ t : ℝ, 0 < deriv ϑ t) ∧
      (∀ t : ℝ, ϑ (t + 2 * Real.pi) = ϑ t + 2 * Real.pi) ∧
      (∀ t : ℝ, (Circle.exp (ϑ t) : ℂ) = realBlaschke r (Circle.exp t)) := by
  let f : ℝ → ℝ := fun s ↦ (1 - r ^ 2) / (1 - 2 * r * Real.cos s + r ^ 2)
  have hf_smooth : ContDiff ℝ ∞ f :=
    contDiff_const.div (by fun_prop) fun s ↦ (one_sub_two_mul_cos_add_sq_pos hr s).ne'
  have hf_cont : Continuous f := hf_smooth.continuous
  have hf_pos (s : ℝ) : 0 < f s := by
    have hnum : 0 < 1 - r ^ 2 := by nlinarith [abs_lt.mp hr]
    exact div_pos hnum (one_sub_two_mul_cos_add_sq_pos hr s)
  let ϑ : ℝ → ℝ := fun t ↦ Complex.arg (realBlaschke r 1) + ∫ s in (0 : ℝ)..t, f s
  have hϑ_hasDeriv (t : ℝ) : HasDerivAt ϑ (f t) t := by
    have hint := intervalIntegral.integral_hasDerivAt_right
      (hf_cont.intervalIntegrable 0 t) (hf_cont.stronglyMeasurableAtFilter _ _) hf_cont.continuousAt
    simpa [ϑ] using hint.const_add (Complex.arg (realBlaschke r 1))
  have hϑ_deriv (t : ℝ) : deriv ϑ t = f t := (hϑ_hasDeriv t).deriv
  have hϑ_smooth : ContDiff ℝ ∞ ϑ :=
    contDiff_infty_iff_deriv.mpr ⟨fun t ↦ (hϑ_hasDeriv t).differentiableAt, by
      convert hf_smooth using 1
      ext t
      exact hϑ_deriv t⟩
  let g : ℝ → ℂ := fun t ↦ realBlaschke r (Circle.exp t) * Complex.exp (-(ϑ t : ℂ) * Complex.I)
  have hg0 : g 0 = 1 := by
    have h1sph : (1 : ℂ) ∈ Metric.sphere (0 : ℂ) 1 := by simp
    have hnorm1 : ‖realBlaschke r 1‖ = 1 := norm_realBlaschke_eq_one hr h1sph
    have hϑ0 : ϑ 0 = Complex.arg (realBlaschke r 1) := by simp [ϑ]
    have hexp_arg : Complex.exp ((Complex.arg (realBlaschke r 1) : ℂ) * Complex.I) =
        realBlaschke r 1 := by
      have h := Complex.norm_mul_exp_arg_mul_I (realBlaschke r 1)
      rwa [hnorm1, Complex.ofReal_one, one_mul] at h
    have harg0 : (Complex.arg (realBlaschke r 1) : ℂ) * Complex.I +
        -(Complex.arg (realBlaschke r 1) : ℂ) * Complex.I = 0 := by ring
    simp only [g, Circle.exp_zero, Circle.coe_one, hϑ0]
    nth_rw 1 [← hexp_arg]
    rw [← Complex.exp_add, harg0, Complex.exp_zero]
  have hg_deriv (t : ℝ) : HasDerivAt g 0 t := by
    have hexp_t : HasDerivAt (fun s : ℝ ↦ Complex.exp ((s : ℂ) * Complex.I))
        (Complex.exp ((t : ℂ) * Complex.I) * Complex.I) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * Complex.I) (1 * Complex.I) t :=
        (Complex.ofRealCLM.hasDerivAt).mul_const Complex.I
      exact ((Complex.hasDerivAt_exp ((t : ℂ) * Complex.I)).scomp t h1).congr_deriv
        (by rw [smul_eq_mul]; ring)
    have hznorm : ‖Complex.exp ((t : ℂ) * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I t
    have hb_at : HasDerivAt (realBlaschke r)
        (deriv (realBlaschke r) (Complex.exp ((t : ℂ) * Complex.I)))
        (Complex.exp ((t : ℂ) * Complex.I)) :=
      (differentiableAt_realBlaschke hr hznorm.le).hasDerivAt
    have hb_comp : HasDerivAt (fun s : ℝ ↦ realBlaschke r (Circle.exp s))
        (deriv (realBlaschke r) (Complex.exp ((t : ℂ) * Complex.I)) *
          (Complex.exp ((t : ℂ) * Complex.I) * Complex.I)) t := by
      simp_rw [Circle.coe_exp]
      exact (hb_at.scomp t hexp_t).congr_deriv (by rw [smul_eq_mul, mul_comm])
    have he_comp : HasDerivAt (fun s : ℝ ↦ Complex.exp (-(ϑ s : ℂ) * Complex.I))
        (Complex.exp (-(ϑ t : ℂ) * Complex.I) * (-((f t : ℂ) * Complex.I))) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ -(ϑ s : ℂ) * Complex.I)
          (-((f t : ℂ) * Complex.I)) t :=
        (((Complex.ofRealCLM.hasDerivAt).scomp t (hϑ_hasDeriv t)).neg.mul_const
          Complex.I).congr_deriv (by simp)
      exact ((Complex.hasDerivAt_exp (-(ϑ t : ℂ) * Complex.I)).scomp t h1).congr_deriv
        (by rw [smul_eq_mul, mul_comm])
    have hmul := hb_comp.mul he_comp
    have hlog := exp_mul_deriv_div_realBlaschke hr t
    dsimp only at hlog
    have hb_ne : realBlaschke r (Complex.exp ((t : ℂ) * Complex.I)) ≠ 0 := by
      intro h0
      have h1 := norm_realBlaschke_eq_one hr
        (Metric.mem_sphere.mpr (by rw [dist_zero_right]; exact hznorm))
      rw [h0, norm_zero] at h1
      norm_num at h1
    have hcross : Complex.exp ((t : ℂ) * Complex.I) *
        deriv (realBlaschke r) (Complex.exp ((t : ℂ) * Complex.I)) =
        (f t : ℂ) * realBlaschke r (Complex.exp ((t : ℂ) * Complex.I)) := by
      have h := div_eq_iff hb_ne |>.mp hlog
      simpa [f] using h
    have hzero : deriv (realBlaschke r) (Complex.exp ((t : ℂ) * Complex.I)) *
        (Complex.exp ((t : ℂ) * Complex.I) * Complex.I) *
        Complex.exp (-(ϑ t : ℂ) * Complex.I) +
        realBlaschke r (Complex.exp ((t : ℂ) * Complex.I)) *
          (Complex.exp (-(ϑ t : ℂ) * Complex.I) * (-((f t : ℂ) * Complex.I))) = 0 := by
      calc
        deriv (realBlaschke r) (Complex.exp ((t : ℂ) * Complex.I)) *
            (Complex.exp ((t : ℂ) * Complex.I) * Complex.I) *
            Complex.exp (-(ϑ t : ℂ) * Complex.I) +
            realBlaschke r (Complex.exp ((t : ℂ) * Complex.I)) *
              (Complex.exp (-(ϑ t : ℂ) * Complex.I) * (-((f t : ℂ) * Complex.I)))
            = (Complex.exp ((t : ℂ) * Complex.I) *
                deriv (realBlaschke r) (Complex.exp ((t : ℂ) * Complex.I)) -
                (f t : ℂ) * realBlaschke r (Complex.exp ((t : ℂ) * Complex.I))) *
              (Complex.I * Complex.exp (-(ϑ t : ℂ) * Complex.I)) := by ring
        _ = 0 := by rw [hcross, sub_self, zero_mul]
    rw [Circle.coe_exp] at hmul
    rwa [hzero] at hmul
  have hg_const : ∀ t : ℝ, g t = 1 := fun t ↦ by
    rw [← hg0]
    exact is_const_of_deriv_eq_zero (fun s ↦ (hg_deriv s).differentiableAt)
      (fun s ↦ (hg_deriv s).deriv) t 0
  have hlift (t : ℝ) : (Circle.exp (ϑ t) : ℂ) = realBlaschke r (Circle.exp t) := by
    have h1 := hg_const t
    dsimp only [g] at h1
    rw [Circle.coe_exp]
    calc
      Complex.exp ((ϑ t : ℂ) * Complex.I)
          = 1 * Complex.exp ((ϑ t : ℂ) * Complex.I) := (one_mul _).symm
      _ = (realBlaschke r (Circle.exp t) * Complex.exp (-(ϑ t : ℂ) * Complex.I)) *
            Complex.exp ((ϑ t : ℂ) * Complex.I) := by rw [h1]
      _ = realBlaschke r (Circle.exp t) *
            (Complex.exp (-(ϑ t : ℂ) * Complex.I) * Complex.exp ((ϑ t : ℂ) * Complex.I)) := by ring
      _ = realBlaschke r (Circle.exp t) := by
        rw [← Complex.exp_add, neg_mul, neg_add_cancel, Complex.exp_zero, mul_one]
  have hf_per : Function.Periodic f (2 * Real.pi) := fun s ↦ by
    simp [f, Real.cos_add_two_pi]
  have hint_2pi : ∫ s in (0 : ℝ)..(2 * Real.pi), f s = 2 * Real.pi := by
    have hw : (r : ℂ) ∈ Metric.ball (0 : ℂ) |(1 : ℝ)| := by
      rw [abs_one, Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
      exact hr
    have havg := TauCeti.circleAverage_poissonKernel hw
    rw [Real.circleAverage_def] at havg
    have hker : ∀ s : ℝ, poissonKernel 0 (r : ℂ) (circleMap 0 1 s) = f s := by
      intro s
      rw [poissonKernel_def, sub_zero, sub_zero, Complex.norm_real, Real.norm_eq_abs,
        sq_abs, norm_circleMap_zero, abs_one, one_pow]
      have hdist_sq : ‖circleMap 0 1 s - (r : ℂ)‖ ^ 2 = 1 - 2 * r * Real.cos s + r ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        have hre : (circleMap 0 1 s - (r : ℂ)).re = Real.cos s - r := by
          simp [circleMap, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        have him : (circleMap 0 1 s - (r : ℂ)).im = Real.sin s := by
          simp [circleMap, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        rw [hre, him]
        have hsc := Real.sin_sq_add_cos_sq s
        nlinarith
      rw [hdist_sq]
    simp_rw [hker] at havg
    have h2pi : (2 * Real.pi) ≠ 0 := by positivity
    exact ((inv_mul_eq_iff_eq_mul₀ h2pi).mp havg).trans (mul_one _)
  have hϑ_per (t : ℝ) : ϑ (t + 2 * Real.pi) = ϑ t + 2 * Real.pi := by
    have hsplit : (∫ s in (0 : ℝ)..t, f s) + (∫ s in t..(t + 2 * Real.pi), f s) =
        ∫ s in (0 : ℝ)..(t + 2 * Real.pi), f s :=
      intervalIntegral.integral_add_adjacent_intervals
        (hf_cont.intervalIntegrable 0 t) (hf_cont.intervalIntegrable t (t + 2 * Real.pi))
    have hshift : ∫ s in t..(t + 2 * Real.pi), f s = ∫ s in (0 : ℝ)..(2 * Real.pi), f s := by
      have h1 : ∫ s in t..(t + 2 * Real.pi), f s = ∫ s in (0 : ℝ)..(0 + 2 * Real.pi), f s :=
        hf_per.intervalIntegral_add_eq t 0
      simpa using h1
    dsimp only [ϑ]
    rw [← hsplit, hshift, hint_2pi]
    ring
  exact ⟨ϑ, hϑ_smooth, hϑ_deriv, fun t ↦ hϑ_deriv t ▸ hf_pos t, hϑ_per, hlift⟩

end RealBlaschke

/-! ### Orientation-preserving smooth circle diffeomorphisms -/

section CircleDiffeo

/-- A map $\Gamma : \mathrm{Circle} \to \mathrm{Circle}$ is an *orientation-preserving $C^\infty$
circle diffeomorphism* if it admits a $C^\infty$ angle lift $\theta : \mathbb{R} \to \mathbb{R}$
with strictly positive derivative $\theta'(t) > 0$ and $2\pi$-equivariance
$\theta(t + 2\pi) = \theta(t) + 2\pi$. -/
def IsOrientationPreservingCircleDiffeo (Γ : Circle → Circle) : Prop :=
  ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ (∀ t : ℝ, 0 < deriv θ t) ∧
    (∀ t : ℝ, θ (t + 2 * Real.pi) = θ t + 2 * Real.pi) ∧
    (∀ t : ℝ, Circle.exp (θ t) = Γ (Circle.exp t))

/-- Unfolding lemma for `Complex.IsOrientationPreservingCircleDiffeo`. -/
theorem isOrientationPreservingCircleDiffeo_def (Γ : Circle → Circle) :
    IsOrientationPreservingCircleDiffeo Γ ↔
      ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ (∀ t : ℝ, 0 < deriv θ t) ∧
        (∀ t : ℝ, θ (t + 2 * Real.pi) = θ t + 2 * Real.pi) ∧
        (∀ t : ℝ, Circle.exp (θ t) = Γ (Circle.exp t)) := Iff.rfl

/-- Characterization of `Complex.IsOrientationPreservingCircleDiffeo`. -/
@[simp, grind =]
theorem isOrientationPreservingCircleDiffeo_iff (Γ : Circle → Circle) :
    IsOrientationPreservingCircleDiffeo Γ ↔
      ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ (∀ t : ℝ, 0 < deriv θ t) ∧
        (∀ t : ℝ, θ (t + 2 * Real.pi) = θ t + 2 * Real.pi) ∧
        (∀ t : ℝ, Circle.exp (θ t) = Γ (Circle.exp t)) := Iff.rfl

/-- Every orientation-preserving $C^\infty$ circle diffeomorphism is continuous. -/
theorem IsOrientationPreservingCircleDiffeo.continuous {Γ : Circle → Circle}
    (h : IsOrientationPreservingCircleDiffeo Γ) : Continuous Γ := by
  obtain ⟨θ, hθ_diff, _, _, hθ_lift⟩ := h
  refine (Circle.isCoveringMap_exp.isQuotientMap Circle.exp_surjective).continuous_iff.mpr ?_
  have heq : Γ ∘ Circle.exp = Circle.exp ∘ θ := funext fun t ↦ (hθ_lift t).symm
  rw [heq]
  exact Circle.exp.continuous.comp hθ_diff.continuous

private theorem periodic_shift_zsmul {θ : ℝ → ℝ}
    (hθ_per : ∀ t : ℝ, θ (t + 2 * Real.pi) = θ t + 2 * Real.pi) (t : ℝ) (m : ℤ) :
    θ (t + m * (2 * Real.pi)) = θ t + m * (2 * Real.pi) := by
  have hnat (k : ℕ) (s : ℝ) : θ (s + k * (2 * Real.pi)) = θ s + k * (2 * Real.pi) := by
    induction k generalizing s with
    | zero => simp
    | succ k ih =>
      have h1 : s + (k + 1 : ℕ) * (2 * Real.pi) = (s + 2 * Real.pi) + k * (2 * Real.pi) := by
        push_cast
        ring
      rw [h1, ih, hθ_per]
      push_cast
      ring
  rcases Int.eq_nat_or_neg m with ⟨k, rfl | rfl⟩
  · exact hnat k t
  · have h := hnat k (t - k * (2 * Real.pi))
    have h1 : t - (k : ℝ) * (2 * Real.pi) + (k : ℝ) * (2 * Real.pi) = t := sub_add_cancel _ _
    rw [h1, sub_eq_add_neg, ← neg_mul] at h
    push_cast
    linarith

/-- Every orientation-preserving $C^\infty$ circle diffeomorphism is bijective. -/
theorem IsOrientationPreservingCircleDiffeo.bijective {Γ : Circle → Circle}
    (h : IsOrientationPreservingCircleDiffeo Γ) : Function.Bijective Γ := by
  obtain ⟨θ, hθ_diff, hθ_pos, hθ_per, hθ_lift⟩ := h
  have hθ_mono : StrictMono θ :=
    strictMono_of_deriv_pos hθ_pos
  have hθ_surj : Function.Surjective θ := by
    intro y
    obtain ⟨n, hn⟩ := exists_nat_gt ((|y - θ 0|) / (2 * Real.pi))
    have h2pi : 0 < 2 * Real.pi := by positivity
    have hbound : |y - θ 0| < n * (2 * Real.pi) := (div_lt_iff₀ h2pi).mp hn
    have hlow : θ (-(n : ℝ) * (2 * Real.pi)) ≤ y := by
      have h1 := periodic_shift_zsmul hθ_per 0 (-(n : ℤ))
      rw [zero_add, Int.cast_neg, Int.cast_natCast] at h1
      rw [h1]
      have habs := neg_abs_le (y - θ 0)
      linarith
    have hhigh : y ≤ θ ((n : ℝ) * (2 * Real.pi)) := by
      have h1 := periodic_shift_zsmul hθ_per 0 (n : ℤ)
      rw [zero_add, Int.cast_natCast] at h1
      rw [h1]
      have habs := le_abs_self (y - θ 0)
      linarith
    have hle_dom : -(n : ℝ) * (2 * Real.pi) ≤ (n : ℝ) * (2 * Real.pi) := by
      nlinarith
    obtain ⟨t, _, ht⟩ :=
      intermediate_value_Icc hle_dom hθ_diff.continuous.continuousOn ⟨hlow, hhigh⟩
    exact ⟨t, ht⟩
  refine ⟨?_, ?_⟩
  · intro z₁ z₂ heq
    obtain ⟨t₁, rfl⟩ := Circle.exp_surjective z₁
    obtain ⟨t₂, rfl⟩ := Circle.exp_surjective z₂
    have hexp : Circle.exp (θ t₁) = Circle.exp (θ t₂) := by
      rw [hθ_lift t₁, hθ_lift t₂, heq]
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp hexp
    rw [← periodic_shift_zsmul hθ_per t₂ m] at hm
    have ht_eq : t₁ = t₂ + m * (2 * Real.pi) := hθ_mono.injective hm
    exact Circle.exp_eq_exp.mpr ⟨m, ht_eq⟩
  · intro w
    obtain ⟨s, rfl⟩ := Circle.exp_surjective w
    obtain ⟨t, rfl⟩ := hθ_surj s
    exact ⟨Circle.exp t, (hθ_lift t).symm⟩

/-- Homeomorphism `Circle ≃ₜ Circle` induced by an orientation-preserving $C^\infty$ circle
diffeomorphism. -/
noncomputable def IsOrientationPreservingCircleDiffeo.toHomeomorph {Γ : Circle → Circle}
    (h : IsOrientationPreservingCircleDiffeo Γ) : Circle ≃ₜ Circle :=
  h.continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective Γ h.bijective)

/-- Pointwise evaluation of `Complex.IsOrientationPreservingCircleDiffeo.toHomeomorph`. -/
@[simp]
theorem IsOrientationPreservingCircleDiffeo.toHomeomorph_apply {Γ : Circle → Circle}
    (h : IsOrientationPreservingCircleDiffeo Γ) (z : Circle) :
    h.toHomeomorph z = Γ z := rfl

/-- The pushforward of the standard counterclockwise loop `Circle.expLoop` by an
orientation-preserving $C^\infty$ circle diffeomorphism has degree `1`. -/
theorem IsOrientationPreservingCircleDiffeo.degree_expLoop {Γ : Circle → Circle}
    (h : IsOrientationPreservingCircleDiffeo Γ) :
    Circle.degree (Circle.expLoop.map h.continuous) = 1 := by
  have hcont := h.continuous
  obtain ⟨θ, hθ_diff, _, hθ_per, hθ_lift⟩ := h
  refine Circle.degree_eq_of_sub_eq
    (Circle.expLoop.map hcont)
    (θ := fun t : I ↦ θ (2 * Real.pi * (t : ℝ))) (by fun_prop) (fun t ↦ ?_) ?_
  · simp only [Path.map_coe, Function.comp_apply, Circle.expLoop_apply, hθ_lift]
  · simp only [Set.Icc.coe_one, mul_one, Set.Icc.coe_zero, mul_zero, Int.cast_one, one_mul]
    have h0 : θ (2 * Real.pi) = θ 0 + 2 * Real.pi := by
      simpa using hθ_per 0
    linarith

/-- The identity map on `Circle` is an orientation-preserving $C^\infty$ circle diffeomorphism. -/
theorem isOrientationPreservingCircleDiffeo_id :
    IsOrientationPreservingCircleDiffeo id :=
  ⟨id, contDiff_id, fun _ ↦ by simp, fun t ↦ by simp, fun _ ↦ rfl⟩

/-- No constant map on `Circle` is an orientation-preserving $C^\infty$ circle diffeomorphism. -/
theorem not_isOrientationPreservingCircleDiffeo_const (z₀ : Circle) :
    ¬ IsOrientationPreservingCircleDiffeo (fun _ ↦ z₀) := by
  intro h
  have hinj := h.bijective.injective
  have h1 : (1 : Circle) = -1 := hinj rfl
  exact Circle.neg_ne_self (1 : Circle) h1.symm

/-- Continuity of `Γ : Circle → Circle` deduced from smoothness of `t ↦ (Γ (Circle.exp t) : ℂ)`. -/
theorem continuous_of_contDiff_comp_circleExp {Γ : Circle → Circle}
    (hsmooth : ContDiff ℝ ∞ (fun t : ℝ ↦ (Γ (Circle.exp t) : ℂ))) : Continuous Γ := by
  have hcont : Continuous (fun t : ℝ ↦ Γ (Circle.exp t)) :=
    continuous_induced_rng.mpr hsmooth.continuous
  exact (Circle.isCoveringMap_exp.isQuotientMap Circle.exp_surjective).continuous_iff.mpr hcont

/-- **Smooth degree-one criterion for circle diffeomorphisms**: if $t \mapsto \Gamma(e^{it})$ is
$C^\infty$ in $\mathbb{C}$, the loop $\Gamma \circ \mathrm{expLoop}$ has degree $1$, and the
angular velocity $\mathrm{Im}\bigl(\Gamma(e^{it})^{-1} \frac{d}{dt}\Gamma(e^{it})\bigr)$ is
strictly positive for every $t \in \mathbb{R}$, then $\Gamma$ is an orientation-preserving
$C^\infty$ circle diffeomorphism. -/
theorem isOrientationPreservingCircleDiffeo_of_degree_one_of_angularVelocity_pos
    {Γ : Circle → Circle}
    (hsmooth : ContDiff ℝ ∞ (fun t : ℝ ↦ (Γ (Circle.exp t) : ℂ)))
    (hdeg : Circle.degree (Circle.expLoop.map (continuous_of_contDiff_comp_circleExp hsmooth)) = 1)
    (hvel : ∀ t : ℝ,
      0 < (((Γ (Circle.exp t) : ℂ)⁻¹) * deriv (fun s : ℝ ↦ (Γ (Circle.exp s) : ℂ)) t).im) :
    IsOrientationPreservingCircleDiffeo Γ := by
  let γ : ℝ → ℂ := fun t ↦ (Γ (Circle.exp t) : ℂ)
  have hγ_unit (t : ℝ) : γ t * starRingEnd ℂ (γ t) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Circle.norm_coe]
    norm_num
  have hγ_ne (t : ℝ) : γ t ≠ 0 := Circle.coe_ne_zero _
  have hγ_inv (t : ℝ) : (γ t)⁻¹ = starRingEnd ℂ (γ t) :=
    inv_eq_of_mul_eq_one_right (hγ_unit t)
  have hre_zero (t : ℝ) : (((γ t)⁻¹ * deriv γ t).re) = 0 := by
    have hd1 : HasDerivAt γ (deriv γ t) t :=
      (hsmooth.differentiable (by simp) t).hasDerivAt
    have hd2 : HasDerivAt (fun s : ℝ ↦ starRingEnd ℂ (γ s)) (starRingEnd ℂ (deriv γ t)) t :=
      (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t hd1).congr_deriv (by simp)
    have hmul := hd1.mul hd2
    have hconst : (γ * fun s : ℝ ↦ starRingEnd ℂ (γ s)) = fun _ ↦ (1 : ℂ) :=
      funext hγ_unit
    rw [hconst] at hmul
    have h0 : deriv γ t * starRingEnd ℂ (γ t) + γ t * starRingEnd ℂ (deriv γ t) = 0 :=
      hmul.unique (hasDerivAt_const t (1 : ℂ))
    have hre := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.zero_re, Complex.mul_re, Complex.conj_re,
      Complex.conj_im] at hre
    rw [hγ_inv t]
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    linarith
  let vel : ℝ → ℝ := fun t ↦ ((γ t)⁻¹ * deriv γ t).im
  have hvel_smooth : ContDiff ℝ ∞ vel := by
    have hinv_smooth : ContDiff ℝ ∞ (fun t : ℝ ↦ (γ t)⁻¹) := by
      have heq : (fun t : ℝ ↦ (γ t)⁻¹) = Complex.conjCLE ∘ γ := funext hγ_inv
      rw [heq]
      exact Complex.conjCLE.contDiff.comp hsmooth
    have hderiv_smooth : ContDiff ℝ ∞ (deriv γ) :=
      (contDiff_infty_iff_deriv.mp hsmooth).2
    exact Complex.imCLM.contDiff.comp (hinv_smooth.mul hderiv_smooth)
  have hvel_cont : Continuous vel := hvel_smooth.continuous
  have hderiv_γ (t : ℝ) : deriv γ t = γ t * ((vel t : ℂ) * Complex.I) := by
    have hq : (γ t)⁻¹ * deriv γ t = (vel t : ℂ) * Complex.I := by
      apply Complex.ext
      · simp [hre_zero t]
      · simp [vel]
    calc
      deriv γ t = γ t * ((γ t)⁻¹ * deriv γ t) := (mul_inv_cancel_left₀ (hγ_ne t) _).symm
      _ = γ t * ((vel t : ℂ) * Complex.I) := by rw [hq]
  let θ : ℝ → ℝ := fun t ↦ Complex.arg (Γ 1) + ∫ s in (0 : ℝ)..t, vel s
  have hθ_hasDeriv (t : ℝ) : HasDerivAt θ (vel t) t := by
    have hint := intervalIntegral.integral_hasDerivAt_right
      (hvel_cont.intervalIntegrable 0 t) (hvel_cont.stronglyMeasurableAtFilter _ _)
      hvel_cont.continuousAt
    simpa [θ] using hint.const_add (Complex.arg (Γ 1))
  have hθ_deriv (t : ℝ) : deriv θ t = vel t := (hθ_hasDeriv t).deriv
  have hθ_smooth : ContDiff ℝ ∞ θ :=
    contDiff_infty_iff_deriv.mpr ⟨fun t ↦ (hθ_hasDeriv t).differentiableAt, by
      convert hvel_smooth using 1
      ext t
      exact hθ_deriv t⟩
  let h : ℝ → ℂ := fun t ↦ γ t * Complex.exp (-(θ t : ℂ) * Complex.I)
  have hh0 : h 0 = 1 := by
    have hθ0 : θ 0 = Complex.arg (Γ 1) := by simp [θ]
    have hγ0 : γ 0 = (Γ 1 : ℂ) := by simp [γ]
    have hexp_arg : Complex.exp ((Complex.arg (Γ 1) : ℂ) * Complex.I) = (Γ 1 : ℂ) := by
      have h1 := Complex.norm_mul_exp_arg_mul_I (Γ 1 : ℂ)
      rwa [Circle.norm_coe, Complex.ofReal_one, one_mul] at h1
    have harg0 : (Complex.arg (Γ 1) : ℂ) * Complex.I +
        -(Complex.arg (Γ 1) : ℂ) * Complex.I = 0 := by ring
    simp only [h, hγ0, hθ0]
    nth_rw 1 [← hexp_arg]
    rw [← Complex.exp_add, harg0, Complex.exp_zero]
  have hh_deriv (t : ℝ) : HasDerivAt h 0 t := by
    have hdγ : HasDerivAt γ (γ t * ((vel t : ℂ) * Complex.I)) t := by
      rw [← hderiv_γ t]
      exact (hsmooth.differentiable (by simp) t).hasDerivAt
    have hde : HasDerivAt (fun s : ℝ ↦ Complex.exp (-(θ s : ℂ) * Complex.I))
        (Complex.exp (-(θ t : ℂ) * Complex.I) * (-((vel t : ℂ) * Complex.I))) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ -(θ s : ℂ) * Complex.I)
          (-((vel t : ℂ) * Complex.I)) t :=
        (((Complex.ofRealCLM.hasDerivAt).scomp t (hθ_hasDeriv t)).neg.mul_const
          Complex.I).congr_deriv (by simp)
      exact ((Complex.hasDerivAt_exp (-(θ t : ℂ) * Complex.I)).scomp t h1).congr_deriv
        (by rw [smul_eq_mul, mul_comm])
    have hmul := hdγ.mul hde
    have hzero : γ t * ((vel t : ℂ) * Complex.I) * Complex.exp (-(θ t : ℂ) * Complex.I) +
        γ t * (Complex.exp (-(θ t : ℂ) * Complex.I) * (-((vel t : ℂ) * Complex.I))) = 0 := by ring
    rwa [hzero] at hmul
  have hh_const : ∀ t : ℝ, h t = 1 := fun t ↦ by
    rw [← hh0]
    exact is_const_of_deriv_eq_zero (fun s ↦ (hh_deriv s).differentiableAt)
      (fun s ↦ (hh_deriv s).deriv) t 0
  have hlift (t : ℝ) : Circle.exp (θ t) = Γ (Circle.exp t) := by
    apply Subtype.ext
    have h1 := hh_const t
    dsimp only [h] at h1
    rw [Circle.coe_exp]
    calc
      Complex.exp ((θ t : ℂ) * Complex.I)
          = 1 * Complex.exp ((θ t : ℂ) * Complex.I) := (one_mul _).symm
      _ = (γ t * Complex.exp (-(θ t : ℂ) * Complex.I)) *
            Complex.exp ((θ t : ℂ) * Complex.I) := by rw [h1]
      _ = γ t * (Complex.exp (-(θ t : ℂ) * Complex.I) *
            Complex.exp ((θ t : ℂ) * Complex.I)) := by ring
      _ = γ t := by
        rw [← Complex.exp_add, neg_mul, neg_add_cancel, Complex.exp_zero, mul_one]
  have hγ_per : Function.Periodic γ (2 * Real.pi) := fun s ↦ by
    simp [γ]
  have hvel_per : Function.Periodic vel (2 * Real.pi) := fun s ↦ by
    have hd_per : deriv γ (s + 2 * Real.pi) = deriv γ s := by
      rw [← deriv_comp_add_const]
      exact congrArg (fun g ↦ deriv g s) (funext hγ_per)
    simp [vel, hγ_per s, hd_per]
  have hint_2pi : ∫ s in (0 : ℝ)..(2 * Real.pi), vel s = 2 * Real.pi := by
    have hsub := Circle.sub_eq_degree_mul
      (Circle.expLoop.map (continuous_of_contDiff_comp_circleExp hsmooth))
      (θ := fun u : I ↦ θ (2 * Real.pi * (u : ℝ))) (by fun_prop) fun u ↦ by
        simp only [Path.map_coe, Function.comp_apply, Circle.expLoop_apply, hlift]
    rw [hdeg, Int.cast_one, one_mul] at hsub
    simp only [Set.Icc.coe_one, mul_one, Set.Icc.coe_zero, mul_zero,
      intervalIntegral.integral_same, θ] at hsub
    linarith
  have hθ_per (t : ℝ) : θ (t + 2 * Real.pi) = θ t + 2 * Real.pi := by
    have hsplit : (∫ s in (0 : ℝ)..t, vel s) + (∫ s in t..(t + 2 * Real.pi), vel s) =
        ∫ s in (0 : ℝ)..(t + 2 * Real.pi), vel s :=
      intervalIntegral.integral_add_adjacent_intervals
        (hvel_cont.intervalIntegrable 0 t) (hvel_cont.intervalIntegrable t (t + 2 * Real.pi))
    have hshift : ∫ s in t..(t + 2 * Real.pi), vel s = ∫ s in (0 : ℝ)..(2 * Real.pi), vel s := by
      have h1 : ∫ s in t..(t + 2 * Real.pi), vel s = ∫ s in (0 : ℝ)..(0 + 2 * Real.pi), vel s :=
        hvel_per.intervalIntegral_add_eq t 0
      simpa using h1
    dsimp only [θ]
    rw [← hsplit, hshift, hint_2pi]
    ring
  exact ⟨θ, hθ_smooth, fun t ↦ hθ_deriv t ▸ hvel t, hθ_per, hlift⟩

end CircleDiffeo

end Complex

end
