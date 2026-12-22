module

public import PaperLib.Analysis.HyperbolicHarmonic.Mobius
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Topology.TietzeExtension
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Hyperbolic Laplacian, Invariant Poisson Kernel, and Boundary Möbius Measure

Theory of the Möbius-invariant hyperbolic Laplace–Beltrami operator `Real.hyperbolicLaplacian`
(`Δ_h`), hyperbolic harmonic functions `Real.IsHyperbolicHarmonic`, the invariant (hyperbolic)
Poisson kernel `Real.hyperbolicPoissonKernel` on the Euclidean unit ball `Metric.ball 0 1` in
`EuclideanSpace ℝ (Fin n)`, and the boundary surface-measure pushforward law under the
Ahlfors–Stoll Möbius automorphisms `Real.unitBallMobiusSphere`.

## Main declarations

* `Real.hyperbolicLaplacian`, `Real.hyperbolicLaplacian_def`,
  `Real.hyperbolicLaplacian_zero_apply`, `Real.hyperbolicLaplacian_fin_two`,
  `Real.hyperbolicLaplacian_const`, `Real.hyperbolicLaplacian_add`,
  `Real.hyperbolicLaplacian_sub`, `Real.hyperbolicLaplacian_neg`,
  `Real.hyperbolicLaplacian_smul`, `Real.hyperbolicLaplacian_congr_of_eventuallyEq`,
  `Real.hyperbolicLaplacian_norm_sq`: the hyperbolic Laplacian `Δ_h`, its linearity, locality,
  planar specialization, and action on `‖x‖²`.
* `Real.IsHyperbolicHarmonic`, `Real.isHyperbolicHarmonic_def`, `Real.isHyperbolicHarmonic_iff`,
  `Real.isHyperbolicHarmonic_const`, `Real.IsHyperbolicHarmonic.contDiffOn`,
  `Real.IsHyperbolicHarmonic.hyperbolicLaplacian_eq_zero`, `Real.IsHyperbolicHarmonic.add`,
  `Real.IsHyperbolicHarmonic.sub`, `Real.IsHyperbolicHarmonic.neg`,
  `Real.IsHyperbolicHarmonic.smul`, `Real.isHyperbolicHarmonic_fin_two_iff_harmonicOnNhd`:
  hyperbolic harmonic functions on `Metric.ball 0 1`, their real vector-space structure, and
  equivalence with Euclidean harmonicity in dimension `2`.
* `Real.hyperbolicLaplacian_comp_linearIsometryEquiv`,
  `Real.laplacian_comp_unitBallMobius_zero`, `Real.hyperbolicLaplacian_comp_unitBallMobius`,
  `Real.IsHyperbolicHarmonic.comp_linearIsometryEquiv`,
  `Real.IsHyperbolicHarmonic.comp_unitBallMobius`: orthogonal and Möbius invariance of `Δ_h` and
  hyperbolic harmonicity, together with the origin-pullback characterization
  `Δ (u ∘ φ_a) 0 = Δ_h u a`.
* `Real.hyperbolicPoissonKernel`, `Real.hyperbolicPoissonKernel_def`,
  `Real.hyperbolicPoissonKernel_zero_left`, `Real.hyperbolicPoissonKernel_pos`,
  `Real.hyperbolicPoissonKernel_nonneg`, `Real.hyperbolicPoissonKernel_linearIsometryEquiv`,
  `Real.hyperbolicPoissonKernel_unitBallMobius`,
  `Real.hyperbolicPoissonKernel_unitBallMobius_self`,
  `Real.contDiffAt_hyperbolicPoissonKernel_left`,
  `Real.continuous_hyperbolicPoissonKernel_sphere`: the invariant Poisson kernel
  `P_h(x, ζ) = ((1 - ‖x‖²) / ‖x - ζ‖²) ^ (n - 1)`, its orthogonal and Möbius transformation laws,
  positivity, and regularity.
* `Real.hasGradientAt_hyperbolicPoissonKernel_zero`,
  `Real.gradient_hyperbolicPoissonKernel_zero`,
  `Real.gradient_hyperbolicPoissonKernel_zero_of_one_le`,
  `Real.laplacian_hyperbolicPoissonKernel_zero`,
  `Real.hyperbolicLaplacian_hyperbolicPoissonKernel`,
  `Real.isHyperbolicHarmonic_hyperbolicPoissonKernel`: origin gradient and Laplacian of `P_h(·, ζ)`
  and full `Δ_h`-harmonicity on `Metric.ball 0 1`.
* `Real.map_withDensity_hyperbolicPoissonKernel_toSphere_volume`,
  `Real.map_withDensity_hyperbolicPoissonKernel_unitBallMobius`,
  `Real.integral_hyperbolicPoissonKernel`,
  `Real.integrable_comp_unitBallMobiusSphere_mul_hyperbolicPoissonKernel_iff`,
  `Real.integral_comp_unitBallMobiusSphere_mul_hyperbolicPoissonKernel`,
  `Real.integral_comp_unitBallMobiusSphere`: boundary surface-measure pushforward under
  `unitBallMobiusSphere`, unit mass of `P_h(a, ·)` against `uniformSphereMeasure`, and spherical
  change-of-variables formulas.
* `Real.isHyperbolicHarmonic_hyperbolicPoissonKernel_witness`,
  `Real.not_isHyperbolicHarmonic_norm_sq_fin_three`: three-dimensional non-vacuity and negative
  witnesses.

## References

* Adel Khalfallah, Fathi Haggui, Miodrag Mateljević, *Khavinson conjecture for hyperbolic
  harmonic functions on the unit ball*, arXiv:2103.00638 (2021) (source licensed under CC BY
  4.0).
-/

public section

open Filter Function InnerProductSpace Laplacian MeasureTheory Metric Set
open scoped ContDiff ENNReal Gradient Topology

namespace Real

/-! ### Part 1: Hyperbolic Laplacian and hyperbolic harmonic functions -/

section HyperbolicLaplacian

/-- The Möbius-invariant hyperbolic (Poincaré Laplace–Beltrami) Laplacian `Δ_h` on
`EuclideanSpace ℝ (Fin n)`:
`Δ_h u(x) = (1 - ‖x‖²)² Δu(x) + 2(n - 2)(1 - ‖x‖²) ⟪x, ∇u(x)⟫_ℝ`. -/
noncomputable def hyperbolicLaplacian {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 - ‖x‖ ^ 2) ^ 2 * Δ u x + 2 * ((n : ℝ) - 2) * (1 - ‖x‖ ^ 2) * inner ℝ x (gradient u x)

/-- Unfolding equation for `Real.hyperbolicLaplacian`. -/
theorem hyperbolicLaplacian_def {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    hyperbolicLaplacian u x =
      (1 - ‖x‖ ^ 2) ^ 2 * Δ u x +
        2 * ((n : ℝ) - 2) * (1 - ‖x‖ ^ 2) * inner ℝ x (gradient u x) := by
  rfl

/-- At the origin `0`, the hyperbolic Laplacian coincides with the Euclidean Laplacian `Δ`. -/
@[simp] theorem hyperbolicLaplacian_zero_apply {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    hyperbolicLaplacian u 0 = Δ u 0 := by
  simp [hyperbolicLaplacian_def]

/-- In dimension `2`, the first-order radial drift vanishes and
`hyperbolicLaplacian u x = (1 - ‖x‖²)² Δu(x)`. -/
theorem hyperbolicLaplacian_fin_two (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    hyperbolicLaplacian u x = (1 - ‖x‖ ^ 2) ^ 2 * Δ u x := by
  rw [hyperbolicLaplacian_def]; norm_num

/-- The hyperbolic Laplacian of a constant function vanishes everywhere. -/
@[simp] theorem hyperbolicLaplacian_const {n : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    hyperbolicLaplacian (fun _ ↦ c) x = 0 := by
  simp [hyperbolicLaplacian_def, gradient_fun_const]

/-- Additivity of `Real.hyperbolicLaplacian` on `C²` functions at `x`. -/
theorem hyperbolicLaplacian_add {n : ℕ} {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    hyperbolicLaplacian (u + v) x = hyperbolicLaplacian u x + hyperbolicLaplacian v x := by
  simp only [hyperbolicLaplacian_def, hu.laplacian_add hv, inner_gradient_right,
    RCLike.conj_to_real, fderiv_add (hu.differentiableAt (by norm_num))
      (hv.differentiableAt (by norm_num)), add_apply]
  ring

/-- Subtraction law for `Real.hyperbolicLaplacian` on `C²` functions at `x`. -/
theorem hyperbolicLaplacian_sub {n : ℕ} {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    hyperbolicLaplacian (u - v) x = hyperbolicLaplacian u x - hyperbolicLaplacian v x := by
  simp only [hyperbolicLaplacian_def, hu.laplacian_sub hv, inner_gradient_right,
    RCLike.conj_to_real, fderiv_sub (hu.differentiableAt (by norm_num))
      (hv.differentiableAt (by norm_num)), sub_apply]
  ring

/-- Negation law for `Real.hyperbolicLaplacian`. -/
@[simp] theorem hyperbolicLaplacian_neg {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    hyperbolicLaplacian (-u) x = -hyperbolicLaplacian u x := by
  simp only [hyperbolicLaplacian_def, laplacian_neg, Pi.neg_apply, inner_gradient_right,
    RCLike.conj_to_real, fderiv_neg, neg_apply]
  ring

/-- Real scalar homogeneity of `Real.hyperbolicLaplacian` on `C²` functions at `x`. -/
theorem hyperbolicLaplacian_smul {n : ℕ} (c : ℝ) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ 2 u x) :
    hyperbolicLaplacian (c • u) x = c * hyperbolicLaplacian u x := by
  simp only [hyperbolicLaplacian_def, laplacian_smul c hu, smul_eq_mul, inner_gradient_right,
    RCLike.conj_to_real, fderiv_const_smul (hu.differentiableAt (by norm_num)) c, smul_apply]
  ring

/-- Locality of `Real.hyperbolicLaplacian`: functions agreeing in a neighborhood of `x` have the
same hyperbolic Laplacian at `x`. -/
theorem hyperbolicLaplacian_congr_of_eventuallyEq {n : ℕ} {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (huv : u =ᶠ[𝓝 x] v) :
    hyperbolicLaplacian u x = hyperbolicLaplacian v x := by
  rw [hyperbolicLaplacian_def, hyperbolicLaplacian_def, (laplacian_congr_nhds huv).eq_of_nhds,
    huv.gradient_eq]

/-- Explicit action of `Real.hyperbolicLaplacian` on the squared Euclidean norm `y ↦ ‖y‖²`. -/
theorem hyperbolicLaplacian_norm_sq {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    hyperbolicLaplacian (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2) x =
      2 * (1 - ‖x‖ ^ 2) * ((n : ℝ) + ((n : ℝ) - 4) * ‖x‖ ^ 2) := by
  have hgrad : inner ℝ x (gradient (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2) x) =
      2 * ‖x‖ ^ 2 := by
    simp only [inner_gradient_right, RCLike.conj_to_real]
    rw [(hasStrictFDerivAt_norm_sq x).hasFDerivAt.fderiv]; simp
  rw [hyperbolicLaplacian_def, TauCeti.laplacian_norm_sq, finrank_euclideanSpace_fin, hgrad]
  ring

/-- A function `u : EuclideanSpace ℝ (Fin n) → ℝ` is hyperbolic harmonic (`Δ_h`-harmonic) if it is
`C²` on `Metric.ball 0 1` and satisfies `hyperbolicLaplacian u x = 0` for every
`x ∈ Metric.ball 0 1`. -/
def IsHyperbolicHarmonic {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ContDiffOn ℝ 2 u (Metric.ball 0 1) ∧ ∀ x ∈ Metric.ball 0 1, hyperbolicLaplacian u x = 0

/-- Unfolding equation for `Real.IsHyperbolicHarmonic`. -/
theorem isHyperbolicHarmonic_def {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsHyperbolicHarmonic u =
      (ContDiffOn ℝ 2 u (Metric.ball 0 1) ∧
        ∀ x ∈ Metric.ball 0 1, hyperbolicLaplacian u x = 0) := by
  rfl

/-- Characterization of `Real.IsHyperbolicHarmonic`. -/
@[simp] theorem isHyperbolicHarmonic_iff {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsHyperbolicHarmonic u ↔
      ContDiffOn ℝ 2 u (Metric.ball 0 1) ∧ ∀ x ∈ Metric.ball 0 1, hyperbolicLaplacian u x = 0 :=
  Iff.rfl

/-- Every constant function is hyperbolic harmonic. -/
theorem isHyperbolicHarmonic_const {n : ℕ} (c : ℝ) :
    IsHyperbolicHarmonic (fun _ : EuclideanSpace ℝ (Fin n) ↦ c) :=
  ⟨contDiffOn_const, fun x _ ↦ hyperbolicLaplacian_const c x⟩

/-- Every hyperbolic harmonic function is `C²` on `Metric.ball 0 1`. -/
theorem IsHyperbolicHarmonic.contDiffOn {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsHyperbolicHarmonic u) : ContDiffOn ℝ 2 u (Metric.ball 0 1) :=
  hu.1

/-- A hyperbolic harmonic function has vanishing hyperbolic Laplacian at every point of
`Metric.ball 0 1`. -/
theorem IsHyperbolicHarmonic.hyperbolicLaplacian_eq_zero {n : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsHyperbolicHarmonic u)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.ball 0 1) :
    hyperbolicLaplacian u x = 0 :=
  hu.2 x hx

/-- Sums of hyperbolic harmonic functions are hyperbolic harmonic. -/
theorem IsHyperbolicHarmonic.add {n : ℕ} {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsHyperbolicHarmonic u) (hv : IsHyperbolicHarmonic v) :
    IsHyperbolicHarmonic (u + v) :=
  ⟨hu.1.add hv.1, fun x hx ↦ by
    rw [hyperbolicLaplacian_add (hu.1.contDiffAt (isOpen_ball.mem_nhds hx))
      (hv.1.contDiffAt (isOpen_ball.mem_nhds hx)), hu.2 x hx, hv.2 x hx, add_zero]⟩

/-- Negations of hyperbolic harmonic functions are hyperbolic harmonic. -/
theorem IsHyperbolicHarmonic.neg {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsHyperbolicHarmonic u) : IsHyperbolicHarmonic (-u) :=
  ⟨hu.1.neg, fun x hx ↦ by rw [hyperbolicLaplacian_neg, hu.2 x hx, neg_zero]⟩

/-- Differences of hyperbolic harmonic functions are hyperbolic harmonic. -/
theorem IsHyperbolicHarmonic.sub {n : ℕ} {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsHyperbolicHarmonic u) (hv : IsHyperbolicHarmonic v) :
    IsHyperbolicHarmonic (u - v) := by
  rw [sub_eq_add_neg]; exact hu.add hv.neg

/-- Real scalar multiples of hyperbolic harmonic functions are hyperbolic harmonic. -/
theorem IsHyperbolicHarmonic.smul {n : ℕ} (c : ℝ) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsHyperbolicHarmonic u) : IsHyperbolicHarmonic (c • u) :=
  ⟨contDiffOn_const.smul hu.1, fun x hx ↦ by
    rw [hyperbolicLaplacian_smul c (hu.1.contDiffAt (isOpen_ball.mem_nhds hx)), hu.2 x hx,
      mul_zero]⟩

/-- On the planar unit disk (`EuclideanSpace ℝ (Fin 2)`), hyperbolic harmonicity coincides with
Euclidean harmonicity `InnerProductSpace.HarmonicOnNhd u (Metric.ball 0 1)`. -/
theorem isHyperbolicHarmonic_fin_two_iff_harmonicOnNhd {u : EuclideanSpace ℝ (Fin 2) → ℝ} :
    IsHyperbolicHarmonic u ↔ InnerProductSpace.HarmonicOnNhd u (Metric.ball 0 1) := by
  constructor
  · intro hu x hx
    refine ⟨hu.1.contDiffAt (isOpen_ball.mem_nhds hx), ?_⟩
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    have h0 := hu.2 y hy
    rw [hyperbolicLaplacian_fin_two] at h0
    have hy1 : 0 < 1 - ‖y‖ ^ 2 := by rw [mem_ball_zero_iff] at hy; nlinarith [norm_nonneg y]
    exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero 2 hy1.ne')
  · intro hu
    refine ⟨hu.contDiffOn, fun x hx ↦ ?_⟩
    rw [hyperbolicLaplacian_fin_two, (hu x hx).2.eq_of_nhds, Pi.zero_apply, mul_zero]

/-! #### Orthogonal and Möbius invariance of `Δ_h` -/

/-- Orthogonal invariance of `Real.hyperbolicLaplacian`: for every surjective linear isometry
`U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)`,
`hyperbolicLaplacian (u ∘ U) x = hyperbolicLaplacian u (U x)`. -/
theorem hyperbolicLaplacian_comp_linearIsometryEquiv {n : ℕ}
    (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    hyperbolicLaplacian (u ∘ U) x = hyperbolicLaplacian u (U x) := by
  have hlap : Δ (u ∘ U) x = Δ u (U x) :=
    congrFun (TauCeti.laplacian_comp_linearIsometryEquiv_right U u) x
  have hgrad : inner ℝ x (gradient (u ∘ U) x) = inner ℝ (U x) (gradient u (U x)) := by
    simp only [inner_gradient_right, RCLike.conj_to_real]
    by_cases hd : DifferentiableAt ℝ u (U x)
    · rw [(hd.hasFDerivAt.comp x U.toContinuousLinearMap.hasFDerivAt).fderiv]; rfl
    · have hnd : ¬ DifferentiableAt ℝ (u ∘ U) x := fun h ↦ hd <| by
        have h' : DifferentiableAt ℝ (u ∘ U) (U.symm (U x)) := by simpa using h
        simpa [Function.comp_def] using
          h'.comp (U x) U.symm.toContinuousLinearMap.differentiableAt
      rw [fderiv_zero_of_not_differentiableAt hnd, fderiv_zero_of_not_differentiableAt hd]; rfl
  rw [hyperbolicLaplacian_def, hyperbolicLaplacian_def, U.norm_map, hlap, hgrad]

private lemma iteratedFDeriv_two_diag_eq_deriv_deriv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℝ} (hf : ContDiffAt ℝ 2 f 0) (v : E) :
    iteratedFDeriv ℝ 2 f 0 ![v, v] = deriv (deriv (fun t : ℝ ↦ f (t • v))) 0 := by
  have hfd_nhds : ∀ᶠ y in 𝓝 (0 : E), DifferentiableAt ℝ f y :=
    (hf.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by norm_num)
  have hline_cont : Continuous (fun t : ℝ ↦ t • v) := continuous_id.smul continuous_const
  have ht_nhds : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), DifferentiableAt ℝ f (t • v) :=
    (hline_cont.tendsto 0).eventually (by simpa using hfd_nhds)
  have hderiv_eq : deriv (fun s : ℝ ↦ f (s • v)) =ᶠ[𝓝 (0 : ℝ)]
      fun t : ℝ ↦ fderiv ℝ f (t • v) v := by
    filter_upwards [ht_nhds] with t ht
    exact (ht.hasFDerivAt.comp_hasDerivAt t (by simpa using (hasDerivAt_id t).smul_const v)).deriv
  have hf' : DifferentiableAt ℝ (fderiv ℝ f) 0 :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hcomp' : HasDerivAt (fun t : ℝ ↦ fderiv ℝ f (t • v)) (fderiv ℝ (fderiv ℝ f) 0 v) 0 := by
    have h0 : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) 0) ((0 : ℝ) • v) := by
      simpa using hf'.hasFDerivAt
    exact h0.comp_hasDerivAt 0 (by simpa using (hasDerivAt_id (0 : ℝ)).smul_const v)
  have happly : HasDerivAt (fun t : ℝ ↦ fderiv ℝ f (t • v) v)
      (fderiv ℝ (fderiv ℝ f) 0 v v) 0 := by
    simpa using hcomp'.clm_apply (hasDerivAt_const (0 : ℝ) v)
  rw [iteratedFDeriv_two_apply, hderiv_eq.deriv_eq, happly.deriv]; rfl

private lemma hasDerivAt_unitBallMobius_ray {n : ℕ} (a v : EuclideanSpace ℝ (Fin n)) :
    ∃ ψ' : ℝ → EuclideanSpace ℝ (Fin n),
      (∀ᶠ t : ℝ in 𝓝 (0 : ℝ), HasDerivAt (fun s : ℝ ↦ unitBallMobius a (s • v)) (ψ' t) t) ∧
      ψ' 0 = -(1 - ‖a‖ ^ 2) • v ∧
      HasDerivAt ψ'
        ((2 * (1 - ‖a‖ ^ 2) * ‖v‖ ^ 2) • a - (4 * (1 - ‖a‖ ^ 2) * inner ℝ a v) • v) 0 := by
  let c : ℝ := inner ℝ a v
  let A : ℝ := ‖a‖ ^ 2
  let V : ℝ := ‖v‖ ^ 2
  let b : ℝ → ℝ := fun t ↦ 1 - 2 * c * t + A * V * t ^ 2
  let b' : ℝ → ℝ := fun t ↦ -2 * c + 2 * A * V * t
  let N : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦
    (1 - 2 * c * t + V * t ^ 2) • a - ((1 - A) * t) • v
  let N' : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦
    (-2 * c + 2 * V * t) • a - (1 - A) • v
  let ψ' : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦
    (-(b' t) / (b t) ^ 2) • N t + (b t)⁻¹ • N' t
  have hray_eq : ∀ t : ℝ, unitBallMobius a (t • v) = (b t)⁻¹ • N t := fun t ↦ by
    have hnorm : ‖t • v‖ ^ 2 = V * t ^ 2 := by
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]; dsimp only [V]; ring
    have hmob : mobiusBracketSq a (t • v) = b t := by
      rw [mobiusBracketSq_def, inner_smul_right, hnorm]; dsimp only [b, c, A]; ring
    rw [unitBallMobius_def, hmob, inner_smul_right, hnorm, smul_smul]
    dsimp only [N, c, A]; congr 2; congr 1; ring
  have hb_deriv : ∀ t : ℝ, HasDerivAt b (b' t) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 - 2 * c * s) (-(2 * c)) t := by
      simpa using ((hasDerivAt_id t).const_mul (2 * c)).const_sub 1
    have h2 : HasDerivAt (fun s : ℝ ↦ A * V * s ^ 2) (A * V * (2 * t)) t := by
      simpa using (hasDerivAt_pow 2 t).const_mul (A * V)
    exact (h1.add h2).congr_deriv (by dsimp only [b']; ring)
  have hN_deriv : ∀ t : ℝ, HasDerivAt N (N' t) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 - 2 * c * s + V * s ^ 2) (-2 * c + 2 * V * t) t := by
      have ha : HasDerivAt (fun s : ℝ ↦ 1 - 2 * c * s) (-(2 * c)) t := by
        simpa using ((hasDerivAt_id t).const_mul (2 * c)).const_sub 1
      have hb : HasDerivAt (fun s : ℝ ↦ V * s ^ 2) (V * (2 * t)) t := by
        simpa using (hasDerivAt_pow 2 t).const_mul V
      exact (ha.add hb).congr_deriv (by ring)
    have h2 : HasDerivAt (fun s : ℝ ↦ (1 - A) * s) (1 - A) t := by
      simpa using (hasDerivAt_id t).const_mul (1 - A)
    exact (h1.smul_const a).sub (h2.smul_const v)
  have hb_ne : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), b t ≠ 0 :=
    ((by fun_prop : Continuous b).tendsto 0).eventually_ne (by simp [b])
  refine ⟨ψ', ?_, ?_, ?_⟩
  · filter_upwards [hb_ne] with t hbt
    have hinv : HasDerivAt (fun s : ℝ ↦ (b s)⁻¹) (-(b' t) / (b t) ^ 2) t :=
      ((hasDerivAt_inv hbt).comp t (hb_deriv t)).congr_deriv (by field_simp [hbt])
    exact ((hinv.smul (hN_deriv t)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ hray_eq s)).congr_deriv (add_comm _ _)
  · ext i; simp [ψ', b, b', N, N']; ring
  · have hb'_deriv : HasDerivAt b' (2 * A * V) 0 := by
      have h := ((hasDerivAt_id (0 : ℝ)).const_mul (2 * A * V)).const_add (-2 * c)
      exact (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv
        (by ring)
    have hN'_deriv : HasDerivAt N' ((2 * V) • a) 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ -2 * c + 2 * V * t) (2 * V) 0 :=
        (((hasDerivAt_id (0 : ℝ)).const_mul (2 * V)).const_add (-2 * c)).congr_deriv (by ring)
      exact (((h1.smul_const a).sub (hasDerivAt_const (0 : ℝ) ((1 - A) • v))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by simp)
    have hbsq_deriv : HasDerivAt (fun t : ℝ ↦ (b t) ^ 2) (-4 * c) 0 :=
      ((hb_deriv 0).pow 2).congr_deriv (by simp [b, b']; ring)
    have hs1_deriv : HasDerivAt (fun t : ℝ ↦ -(b' t) / (b t) ^ 2) (8 * c ^ 2 - 2 * A * V) 0 :=
      (hb'_deriv.neg.div hbsq_deriv (by simp [b])).congr_deriv (by simp [b, b']; ring)
    have hs2_deriv : HasDerivAt (fun t : ℝ ↦ (b t)⁻¹) (2 * c) 0 :=
      ((hasDerivAt_inv (by simp [b] : b 0 ≠ 0)).comp 0 (hb_deriv 0)).congr_deriv (by simp [b, b'])
    have htot := (hs1_deriv.smul (hN_deriv 0)).add (hs2_deriv.smul hN'_deriv)
    refine (htot.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    ext i; simp [b, b', N, N']; ring

/-- **Origin-pullback formula for the hyperbolic Laplacian**: for `a ∈ Metric.ball 0 1` and a `C²`
function `u` at `a`, the Euclidean Laplacian of `u ∘ unitBallMobius a` at `0` equals
`hyperbolicLaplacian u a`. -/
theorem laplacian_comp_unitBallMobius_zero {n : ℕ} {a : EuclideanSpace ℝ (Fin n)}
    (ha : a ∈ Metric.ball 0 1) {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiffAt ℝ 2 u a) :
    Δ (u ∘ unitBallMobius a) 0 = hyperbolicLaplacian u a := by
  have hφ_cd : ContDiffAt ℝ 2 (unitBallMobius a) 0 :=
    contDiffAt_unitBallMobius_closedBall ha (mem_closedBall_self zero_le_one)
  have hcomp_cd : ContDiffAt ℝ 2 (u ∘ unitBallMobius a) 0 :=
    (by rwa [unitBallMobius_zero_right] : ContDiffAt ℝ 2 u (unitBallMobius a 0)).comp 0 hφ_cd
  have hud_nhds : ∀ᶠ y in 𝓝 a, DifferentiableAt ℝ u y :=
    (hu.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by norm_num)
  have hu' : DifferentiableAt ℝ (fderiv ℝ u) a :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hterm : ∀ v : EuclideanSpace ℝ (Fin n),
      iteratedFDeriv ℝ 2 (u ∘ unitBallMobius a) 0 ![v, v] =
        (1 - ‖a‖ ^ 2) ^ 2 * iteratedFDeriv ℝ 2 u a ![v, v] +
          2 * (1 - ‖a‖ ^ 2) * ‖v‖ ^ 2 * fderiv ℝ u a a -
          4 * (1 - ‖a‖ ^ 2) * inner ℝ a v * fderiv ℝ u a v := fun v ↦ by
    obtain ⟨ψ', hψ_deriv, hψ'0, hψ''0⟩ := hasDerivAt_unitBallMobius_ray a v
    let ψ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ unitBallMobius a (t • v)
    have hψ_cont : ContinuousAt ψ 0 :=
      ContinuousAt.comp (g := unitBallMobius a) (f := fun t : ℝ ↦ t • v)
        (by simpa using hφ_cd.continuousAt) (continuous_id.smul continuous_const).continuousAt
    have hψ0 : ψ 0 = a := by simp [ψ]
    have hud_t : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), DifferentiableAt ℝ u (ψ t) :=
      hψ_cont.tendsto.eventually (by rwa [hψ0])
    have h1 : deriv (fun t : ℝ ↦ (u ∘ unitBallMobius a) (t • v)) =ᶠ[𝓝 (0 : ℝ)]
        fun t : ℝ ↦ fderiv ℝ u (ψ t) (ψ' t) := by
      filter_upwards [hψ_deriv, hud_t] with t hψt hut
      exact (hut.hasFDerivAt.comp_hasDerivAt t hψt).deriv
    have hdu_t : HasDerivAt (fun t : ℝ ↦ fderiv ℝ u (ψ t))
        (fderiv ℝ (fderiv ℝ u) a (ψ' 0)) 0 := by
      have h0 : HasFDerivAt (fderiv ℝ u) (fderiv ℝ (fderiv ℝ u) a) (ψ 0) := by
        rw [hψ0]; exact hu'.hasFDerivAt
      exact h0.comp_hasDerivAt 0 hψ_deriv.self_of_nhds
    have h2 : HasDerivAt (fun t : ℝ ↦ fderiv ℝ u (ψ t) (ψ' t))
        (fderiv ℝ (fderiv ℝ u) a (ψ' 0) (ψ' 0) +
          fderiv ℝ u a ((2 * (1 - ‖a‖ ^ 2) * ‖v‖ ^ 2) • a -
            (4 * (1 - ‖a‖ ^ 2) * inner ℝ a v) • v)) 0 := by
      simpa only [hψ0] using hdu_t.clm_apply hψ''0
    rw [iteratedFDeriv_two_diag_eq_deriv_deriv hcomp_cd v, h1.deriv_eq, h2.deriv, hψ'0,
      iteratedFDeriv_two_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_smul, map_sub, smul_apply,
      smul_eq_mul]
    ring
  rw [congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis (u ∘ unitBallMobius a) b) 0,
    hyperbolicLaplacian_def, congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis u b) a]
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hnorm_sum : ∑ i : Fin n, 2 * (1 - ‖a‖ ^ 2) * ‖b i‖ ^ 2 * fderiv ℝ u a a =
      2 * (n : ℝ) * (1 - ‖a‖ ^ 2) * inner ℝ a (gradient u a) := by
    have h1 : ∀ i : Fin n, ‖b i‖ ^ 2 = 1 := fun i ↦ by rw [b.orthonormal.norm_eq_one i, one_pow]
    simp_rw [h1, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      inner_gradient_right, RCLike.conj_to_real]
    ring
  have hinner_sum : ∑ i : Fin n, 4 * (1 - ‖a‖ ^ 2) * inner ℝ a (b i) * fderiv ℝ u a (b i) =
      4 * (1 - ‖a‖ ^ 2) * inner ℝ a (gradient u a) := by
    have hrew : ∀ i : Fin n, 4 * (1 - ‖a‖ ^ 2) * inner ℝ a (b i) * fderiv ℝ u a (b i) =
        4 * (1 - ‖a‖ ^ 2) * (inner ℝ a (b i) * inner ℝ (b i) (gradient u a)) := fun i ↦ by
      rw [inner_gradient_right, RCLike.conj_to_real]; ring
    simp_rw [hrew, ← Finset.mul_sum, b.sum_inner_mul_inner a (gradient u a)]
  rw [hnorm_sum, hinner_sum]; ring

/-- **Full Möbius invariance of the hyperbolic Laplacian**: for `a, x ∈ Metric.ball 0 1` and
`u` of class `C²` at `unitBallMobius a x`,
`hyperbolicLaplacian (u ∘ unitBallMobius a) x = hyperbolicLaplacian u (unitBallMobius a x)`. -/
theorem hyperbolicLaplacian_comp_unitBallMobius {n : ℕ}
    {a x : EuclideanSpace ℝ (Fin n)} (ha : a ∈ Metric.ball 0 1) (hx : x ∈ Metric.ball 0 1)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiffAt ℝ 2 u (unitBallMobius a x)) :
    hyperbolicLaplacian (u ∘ unitBallMobius a) x = hyperbolicLaplacian u (unitBallMobius a x) := by
  set b : EuclideanSpace ℝ (Fin n) := unitBallMobius a x
  have hb : b ∈ Metric.ball 0 1 := mapsTo_ball_unitBallMobius ha hx
  have hux_cd : ContDiffAt ℝ 2 (u ∘ unitBallMobius a) x :=
    hu.comp x (contDiffAt_unitBallMobius_closedBall ha (ball_subset_closedBall hx))
  obtain ⟨U, hU⟩ := exists_linearIsometryEquiv_unitBallMobius_comp ha hx
  have hev : (u ∘ unitBallMobius a) ∘ unitBallMobius x =ᶠ[𝓝 (0 : EuclideanSpace ℝ (Fin n))]
      (u ∘ unitBallMobius b) ∘ U := by
    filter_upwards [ball_mem_nhds (0 : EuclideanSpace ℝ (Fin n)) zero_lt_one] with w hw
    exact congrArg u (hU w (ball_subset_closedBall hw))
  calc
    hyperbolicLaplacian (u ∘ unitBallMobius a) x
        = Δ ((u ∘ unitBallMobius a) ∘ unitBallMobius x) 0 :=
          (laplacian_comp_unitBallMobius_zero hx hux_cd).symm
    _ = Δ ((u ∘ unitBallMobius b) ∘ U) 0 := (laplacian_congr_nhds hev).eq_of_nhds
    _ = Δ (u ∘ unitBallMobius b) (U 0) :=
          congrFun (TauCeti.laplacian_comp_linearIsometryEquiv_right U (u ∘ unitBallMobius b)) 0
    _ = Δ (u ∘ unitBallMobius b) 0 := by rw [U.map_zero]
    _ = hyperbolicLaplacian u b := laplacian_comp_unitBallMobius_zero hb hu

/-- Hyperbolic harmonicity is preserved under orthogonal transformations. -/
theorem IsHyperbolicHarmonic.comp_linearIsometryEquiv {n : ℕ}
    (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsHyperbolicHarmonic u) :
    IsHyperbolicHarmonic (u ∘ U) := by
  have hmaps : MapsTo U (Metric.ball 0 1) (Metric.ball 0 1) := fun x hx ↦ by
    rw [mem_ball_zero_iff, U.norm_map]; exact mem_ball_zero_iff.mp hx
  refine ⟨hu.1.comp U.toContinuousLinearMap.contDiff.contDiffOn hmaps, fun x hx ↦ ?_⟩
  rw [hyperbolicLaplacian_comp_linearIsometryEquiv, hu.2 (U x) (hmaps hx)]

/-- Hyperbolic harmonicity is preserved under Ahlfors–Stoll Möbius automorphisms. -/
theorem IsHyperbolicHarmonic.comp_unitBallMobius {n : ℕ}
    {a : EuclideanSpace ℝ (Fin n)} (ha : a ∈ Metric.ball 0 1)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsHyperbolicHarmonic u) :
    IsHyperbolicHarmonic (u ∘ unitBallMobius a) := by
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hφ : ContDiffAt ℝ 2 (unitBallMobius a) x :=
      contDiffAt_unitBallMobius_closedBall ha (ball_subset_closedBall hx)
    have hux : ContDiffAt ℝ 2 u (unitBallMobius a x) :=
      hu.1.contDiffAt (isOpen_ball.mem_nhds (mapsTo_ball_unitBallMobius ha hx))
    exact (hux.comp x hφ).contDiffWithinAt
  · have hux : ContDiffAt ℝ 2 u (unitBallMobius a x) :=
      hu.1.contDiffAt (isOpen_ball.mem_nhds (mapsTo_ball_unitBallMobius ha hx))
    rw [hyperbolicLaplacian_comp_unitBallMobius ha hx hux,
      hu.2 (unitBallMobius a x) (mapsTo_ball_unitBallMobius ha hx)]

end HyperbolicLaplacian

/-! ### Part 2: Invariant (hyperbolic) Poisson kernel and hyperbolic harmonicity -/

section HyperbolicPoissonKernel

/-- The invariant (hyperbolic) Poisson kernel on `EuclideanSpace ℝ (Fin n)`:
`P_h(x, ζ) = ((1 - ‖x‖²) / ‖x - ζ‖²) ^ (n - 1)`. -/
noncomputable def hyperbolicPoissonKernel {n : ℕ}
    (x ζ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ((1 - ‖x‖ ^ 2) / ‖x - ζ‖ ^ 2) ^ (n - 1)

/-- Unfolding equation for `Real.hyperbolicPoissonKernel`. -/
theorem hyperbolicPoissonKernel_def {n : ℕ} (x ζ : EuclideanSpace ℝ (Fin n)) :
    hyperbolicPoissonKernel x ζ = ((1 - ‖x‖ ^ 2) / ‖x - ζ‖ ^ 2) ^ (n - 1) := by
  rfl

/-- Normalization at the origin: `hyperbolicPoissonKernel 0 ζ = 1` for `ζ ∈ Metric.sphere 0 1`. -/
theorem hyperbolicPoissonKernel_zero_left {n : ℕ}
    {ζ : EuclideanSpace ℝ (Fin n)} (hζ : ζ ∈ Metric.sphere 0 1) :
    hyperbolicPoissonKernel 0 ζ = 1 := by
  rw [hyperbolicPoissonKernel_def, norm_zero, zero_sub, norm_neg, mem_sphere_zero_iff_norm.mp hζ]
  simp

/-- Strict positivity of `hyperbolicPoissonKernel x ζ` for `x ∈ Metric.ball 0 1` and
`ζ ∈ Metric.sphere 0 1`. -/
theorem hyperbolicPoissonKernel_pos {n : ℕ} {x ζ : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Metric.ball 0 1) (hζ : ζ ∈ Metric.sphere 0 1) :
    0 < hyperbolicPoissonKernel x ζ := by
  rw [mem_ball_zero_iff] at hx; rw [mem_sphere_zero_iff_norm] at hζ
  have hnum : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  have hne : x - ζ ≠ 0 := fun h ↦ by linarith [sub_eq_zero.mp h ▸ hζ]
  have hden : 0 < ‖x - ζ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
  rw [hyperbolicPoissonKernel_def]; positivity

/-- Nonnegativity of `hyperbolicPoissonKernel x ζ` for `x ∈ Metric.closedBall 0 1`. -/
theorem hyperbolicPoissonKernel_nonneg {n : ℕ} {x ζ : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Metric.closedBall 0 1) :
    0 ≤ hyperbolicPoissonKernel x ζ := by
  rw [mem_closedBall_zero_iff] at hx
  have hnum : 0 ≤ 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  rw [hyperbolicPoissonKernel_def]; positivity

/-- Orthogonal invariance of `Real.hyperbolicPoissonKernel`. -/
@[simp] theorem hyperbolicPoissonKernel_linearIsometryEquiv {n : ℕ}
    (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (x ζ : EuclideanSpace ℝ (Fin n)) :
    hyperbolicPoissonKernel (U x) (U ζ) = hyperbolicPoissonKernel x ζ := by
  rw [hyperbolicPoissonKernel_def, hyperbolicPoissonKernel_def, U.norm_map, ← map_sub, U.norm_map]

private lemma mobiusBracketSq_eq_norm_sub_sq_of_mem_sphere {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (a : E) {ζ : E} (hζ : ζ ∈ Metric.sphere (0 : E) 1) :
    mobiusBracketSq a ζ = ‖a - ζ‖ ^ 2 := by
  rw [mobiusBracketSq_eq, mem_sphere_zero_iff_norm.mp hζ, one_pow, sub_self, mul_zero, zero_add,
    norm_sub_rev]

/-- Möbius transformation law for the hyperbolic Poisson kernel:
`P_h(φ_a(x), φ_a(ζ)) * P_h(a, ζ) = P_h(x, ζ)` for `a ∈ Metric.ball 0 1`,
`x ∈ Metric.closedBall 0 1`, and `ζ ∈ Metric.sphere 0 1`. -/
theorem hyperbolicPoissonKernel_unitBallMobius {n : ℕ}
    {a x ζ : EuclideanSpace ℝ (Fin n)} (ha : a ∈ Metric.ball 0 1)
    (hx : x ∈ Metric.closedBall 0 1) (hζ : ζ ∈ Metric.sphere 0 1) :
    hyperbolicPoissonKernel (unitBallMobius a x) (unitBallMobius a ζ) *
        hyperbolicPoissonKernel a ζ =
      hyperbolicPoissonKernel x ζ := by
  have hζ_cl : ζ ∈ Metric.closedBall 0 1 := sphere_subset_closedBall hζ
  by_cases hxz : x = ζ
  · subst hxz
    have hφζ : unitBallMobius a x ∈ Metric.sphere 0 1 := mapsTo_sphere_unitBallMobius ha hζ
    rcases Nat.eq_zero_or_pos (n - 1) with hn | hn
    · simp [hyperbolicPoissonKernel_def, hn]
    · simp [hyperbolicPoissonKernel_def, mem_sphere_zero_iff_norm.mp hζ,
        mem_sphere_zero_iff_norm.mp hφζ, zero_pow hn.ne']
  · have ha1 : 1 - ‖a‖ ^ 2 ≠ 0 := by rw [mem_ball_zero_iff] at ha; nlinarith [norm_nonneg a]
    have hBx : mobiusBracketSq a x ≠ 0 := mobiusBracketSq_ne_zero ha hx
    have hBζ : mobiusBracketSq a ζ ≠ 0 := mobiusBracketSq_ne_zero ha hζ_cl
    have hsub : ‖x - ζ‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxz))
    rw [hyperbolicPoissonKernel_def, hyperbolicPoissonKernel_def, hyperbolicPoissonKernel_def,
      ← mul_pow]
    congr 1
    rw [one_sub_norm_unitBallMobius_sq ha hx, norm_sub_unitBallMobius_sq ha hx hζ_cl,
      ← mobiusBracketSq_eq_norm_sub_sq_of_mem_sphere a hζ]
    field_simp [ha1, hBx, hBζ, hsub]

/-- Reciprocal Möbius identity `P_h(a, φ_a(ζ)) * P_h(a, ζ) = 1` for `a ∈ Metric.ball 0 1` and
`ζ ∈ Metric.sphere 0 1`. -/
theorem hyperbolicPoissonKernel_unitBallMobius_self {n : ℕ}
    {a ζ : EuclideanSpace ℝ (Fin n)} (ha : a ∈ Metric.ball 0 1) (hζ : ζ ∈ Metric.sphere 0 1) :
    hyperbolicPoissonKernel a (unitBallMobius a ζ) * hyperbolicPoissonKernel a ζ = 1 := by
  simpa [unitBallMobius_zero_right, hyperbolicPoissonKernel_zero_left hζ] using
    hyperbolicPoissonKernel_unitBallMobius ha (mem_closedBall_self zero_le_one) hζ

/-- Smoothness of `y ↦ hyperbolicPoissonKernel y ζ` at every `x ∈ Metric.ball 0 1` for
`ζ ∈ Metric.sphere 0 1`. -/
theorem contDiffAt_hyperbolicPoissonKernel_left {n : ℕ} {x ζ : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Metric.ball 0 1) (hζ : ζ ∈ Metric.sphere 0 1) {m : WithTop ℕ∞} :
    ContDiffAt ℝ m (fun y ↦ hyperbolicPoissonKernel y ζ) x := by
  have hne : ‖x - ζ‖ ^ 2 ≠ 0 := by
    rw [mem_ball_zero_iff] at hx; rw [mem_sphere_zero_iff_norm] at hζ
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr fun h ↦ by linarith [sub_eq_zero.mp h ▸ hζ])
  exact ((contDiffAt_const.sub (contDiff_norm_sq ℝ).contDiffAt).div
    ((contDiffAt_id.sub contDiffAt_const).norm_sq ℝ) hne).pow (n - 1)

/-- Continuity of `ζ ↦ hyperbolicPoissonKernel a ζ` on `Metric.sphere 0 1` for
`a ∈ Metric.ball 0 1`. -/
theorem continuous_hyperbolicPoissonKernel_sphere {n : ℕ}
    {a : EuclideanSpace ℝ (Fin n)} (ha : a ∈ Metric.ball 0 1) :
    Continuous (fun ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      hyperbolicPoissonKernel a ζ) := by
  have hne : ∀ ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ‖a - (ζ : _)‖ ^ 2 ≠ 0 :=
    fun ζ ↦ by
      rw [← mobiusBracketSq_eq_norm_sub_sq_of_mem_sphere a ζ.property]
      exact mobiusBracketSq_ne_zero ha (sphere_subset_closedBall ζ.property)
  exact (continuous_const.div
    ((continuous_const.sub continuous_subtypeVal).norm.pow 2) hne).pow (n - 1)

private lemma hasFDerivAt_norm_sub_sq_zero {n : ℕ} (ζ : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x - ζ‖ ^ 2)
      (toDual ℝ (EuclideanSpace ℝ (Fin n)) ((-2 : ℝ) • ζ)) 0 := by
  have h0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2)
      (2 • innerSL ℝ (-ζ)) (id (0 : EuclideanSpace ℝ (Fin n)) - ζ) := by
    simpa using (hasStrictFDerivAt_norm_sq (-ζ)).hasFDerivAt
  refine (h0.comp 0 ((hasFDerivAt_id (0 : EuclideanSpace ℝ (Fin n))).sub_const ζ)).congr_fderiv ?_
  ext v; simp [toDual_apply_apply]

private lemma hasGradientAt_poissonBase_zero {n : ℕ} {ζ : EuclideanSpace ℝ (Fin n)}
    (hζ : ζ ∈ Metric.sphere 0 1) :
    HasGradientAt (fun x : EuclideanSpace ℝ (Fin n) ↦ (1 - ‖x‖ ^ 2) / ‖x - ζ‖ ^ 2)
      ((2 : ℝ) • ζ) 0 := by
  have hζ1 : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.mp hζ
  have hp : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n) ↦ 1 - ‖x‖ ^ 2)
      (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) 0 := by
    simpa using (hasStrictFDerivAt_norm_sq (0 : EuclideanSpace ℝ (Fin n))).hasFDerivAt.const_sub 1
  have hq0 : ‖(0 : EuclideanSpace ℝ (Fin n)) - ζ‖ ^ 2 = 1 := by simp [hζ1]
  have hq_inv := (hasDerivAt_inv (by rw [hq0]; exact one_ne_zero)).comp_hasFDerivAt
    (0 : EuclideanSpace ℝ (Fin n)) (hasFDerivAt_norm_sub_sq_zero ζ)
  have hmul := (hp.mul hq_inv).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x ↦ div_eq_mul_inv _ _)
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hmul.congr_fderiv ?_
  ext v
  simp only [smul_apply, norm_zero, zero_pow two_ne_zero, sub_zero, zero_sub, norm_neg,
    hζ1, one_pow, inv_one, one_smul, smul_zero, add_zero, toDual_apply_apply, inner_smul_left,
    RCLike.conj_to_real, smul_eq_mul]
  ring

/-- The gradient of `x ↦ hyperbolicPoissonKernel x ζ` at `0` equals
`(2 * ((n - 1 : ℕ) : ℝ)) • ζ` for every `ζ ∈ Metric.sphere 0 1`. -/
theorem hasGradientAt_hyperbolicPoissonKernel_zero {n : ℕ}
    {ζ : EuclideanSpace ℝ (Fin n)} (hζ : ζ ∈ Metric.sphere 0 1) :
    HasGradientAt (fun x ↦ hyperbolicPoissonKernel x ζ) ((2 * ((n - 1 : ℕ) : ℝ)) • ζ) 0 := by
  have hg := (hasGradientAt_poissonBase_zero hζ).hasFDerivAt
  have hg0 : (1 - ‖(0 : EuclideanSpace ℝ (Fin n))‖ ^ 2) /
      ‖(0 : EuclideanSpace ℝ (Fin n)) - ζ‖ ^ 2 = 1 := by
    simp [mem_sphere_zero_iff_norm.mp hζ]
  have hpow := (hasDerivAt_pow (n - 1) ((1 - ‖(0 : EuclideanSpace ℝ (Fin n))‖ ^ 2) /
      ‖(0 : EuclideanSpace ℝ (Fin n)) - ζ‖ ^ 2)).comp_hasFDerivAt
    (0 : EuclideanSpace ℝ (Fin n)) hg
  rw [hg0] at hpow
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hpow.congr_fderiv ?_
  ext v
  simp only [smul_apply, toDual_apply_apply, inner_smul_left, RCLike.conj_to_real, smul_eq_mul,
    one_pow, mul_one]
  ring

/-- Explicit gradient at `0`:
`gradient (fun x ↦ hyperbolicPoissonKernel x ζ) 0 = (2 * ((n - 1 : ℕ) : ℝ)) • ζ`
for `ζ ∈ Metric.sphere 0 1`. -/
theorem gradient_hyperbolicPoissonKernel_zero {n : ℕ}
    {ζ : EuclideanSpace ℝ (Fin n)} (hζ : ζ ∈ Metric.sphere 0 1) :
    gradient (fun x ↦ hyperbolicPoissonKernel x ζ) 0 = (2 * ((n - 1 : ℕ) : ℝ)) • ζ :=
  (hasGradientAt_hyperbolicPoissonKernel_zero hζ).gradient

/-- Explicit gradient at `0` written with real subtraction `(2 * ((n : ℝ) - 1)) • ζ` when
`1 ≤ n`. -/
theorem gradient_hyperbolicPoissonKernel_zero_of_one_le {n : ℕ} (hn : 1 ≤ n)
    {ζ : EuclideanSpace ℝ (Fin n)} (hζ : ζ ∈ Metric.sphere 0 1) :
    gradient (fun x ↦ hyperbolicPoissonKernel x ζ) 0 = (2 * ((n : ℝ) - 1)) • ζ := by
  rw [gradient_hyperbolicPoissonKernel_zero hζ, Nat.cast_sub hn, Nat.cast_one]

private lemma deriv_deriv_inv_one : deriv (deriv (fun t : ℝ ↦ t⁻¹)) 1 = 2 := by
  have h1 : deriv (fun t : ℝ ↦ t⁻¹) =ᶠ[𝓝 (1 : ℝ)] fun t : ℝ ↦ -(t ^ 2)⁻¹ := by
    filter_upwards [isOpen_compl_singleton.mem_nhds (one_ne_zero : (1 : ℝ) ≠ 0)] with t ht
    exact (hasDerivAt_inv ht).deriv
  rw [h1.deriv_eq]
  exact (((hasDerivAt_pow 2 (1 : ℝ)).inv (by norm_num)).neg.congr_deriv (by norm_num)).deriv

private lemma deriv_deriv_pow_one (k : ℕ) :
    deriv (deriv (fun t : ℝ ↦ t ^ k)) 1 = (k : ℝ) * ((k : ℝ) - 1) := by
  rw [show deriv (fun t : ℝ ↦ t ^ k) = fun t : ℝ ↦ (k : ℝ) * t ^ (k - 1) from
    funext fun t ↦ (hasDerivAt_pow k t).deriv,
    ((hasDerivAt_pow (k - 1) (1 : ℝ)).const_mul (k : ℝ)).deriv, one_pow, mul_one]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · rw [Nat.cast_sub hk, Nat.cast_one]

/-- The Euclidean Laplacian of `x ↦ hyperbolicPoissonKernel x ζ` vanishes at the origin `0` for
every `ζ ∈ Metric.sphere 0 1`. -/
theorem laplacian_hyperbolicPoissonKernel_zero {n : ℕ}
    {ζ : EuclideanSpace ℝ (Fin n)} (hζ : ζ ∈ Metric.sphere 0 1) :
    Δ (fun x ↦ hyperbolicPoissonKernel x ζ) 0 = 0 := by
  let E := EuclideanSpace ℝ (Fin n)
  let p : E → ℝ := fun x ↦ 1 - ‖x‖ ^ 2
  let q : E → ℝ := fun x ↦ ‖x - ζ‖ ^ 2
  let r : E → ℝ := fun x ↦ (q x)⁻¹
  let g : E → ℝ := fun x ↦ p x * r x
  have hζ1 : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.mp hζ
  have hp0 : p 0 = 1 := by simp [p]
  have hq0 : q 0 = 1 := by simp [q, hζ1]
  have hr0 : r 0 = 1 := by simp [r, hq0]
  have hg0 : g 0 = 1 := by simp [g, hp0, hr0]
  have hp_cd : ContDiffAt ℝ 2 p 0 := contDiffAt_const.sub (contDiff_norm_sq ℝ).contDiffAt
  have hq_cd : ContDiffAt ℝ 2 q 0 := (contDiffAt_id.sub contDiffAt_const).norm_sq ℝ
  have hr_cd : ContDiffAt ℝ 2 r 0 := hq_cd.inv (by rw [hq0]; exact one_ne_zero)
  have hg_cd : ContDiffAt ℝ 2 g 0 := hp_cd.mul hr_cd
  have hp_grad : gradient p 0 = 0 := by
    have h : HasFDerivAt p (0 : E →L[ℝ] ℝ) 0 := by
      simpa [p] using (hasStrictFDerivAt_norm_sq (0 : E)).hasFDerivAt.const_sub 1
    exact (by simpa [hasGradientAt_iff_hasFDerivAt] using h : HasGradientAt p 0 0).gradient
  have hq_grad : gradient q 0 = (-2 : ℝ) • ζ :=
    ((hasGradientAt_iff_hasFDerivAt.mpr (hasFDerivAt_norm_sub_sq_zero ζ)) :
      HasGradientAt q ((-2 : ℝ) • ζ) 0).gradient
  have hp_lap : Δ p 0 = -2 * (n : ℝ) := by
    change Δ ((fun _ : E ↦ (1 : ℝ)) - fun y : E ↦ ‖y‖ ^ 2) 0 = _
    rw [contDiffAt_const.laplacian_sub (contDiff_norm_sq ℝ).contDiffAt,
      laplacian_const, Pi.zero_apply, TauCeti.laplacian_norm_sq, finrank_euclideanSpace_fin]
    ring
  have hq_lap : Δ q 0 = 2 * (n : ℝ) := by
    have hq_eq : q = fun y : E ↦ (fun z : E ↦ ‖z‖ ^ 2) (y + (-ζ)) := funext fun y ↦ by
      simp [q, sub_eq_add_neg]
    rw [hq_eq, congrFun (TauCeti.laplacian_comp_add_right (fun z : E ↦ ‖z‖ ^ 2) (-ζ)) 0,
      TauCeti.laplacian_norm_sq, finrank_euclideanSpace_fin]
  have hr_lap : Δ r 0 = 8 - 2 * (n : ℝ) := by
    have h := (contDiffAt_id.inv (by rw [hq0]; exact one_ne_zero) :
      ContDiffAt ℝ 2 (fun t : ℝ ↦ t⁻¹) (q 0)).laplacian_comp hq_cd
    change Δ r 0 = deriv (deriv (fun t : ℝ ↦ t⁻¹)) (q 0) * ‖∇ q 0‖ ^ 2 +
      deriv (fun t : ℝ ↦ t⁻¹) (q 0) * Δ q 0 at h
    rw [h, hq0, deriv_deriv_inv_one, (hasDerivAt_inv one_ne_zero).deriv, hq_grad, hq_lap,
      norm_smul, Real.norm_eq_abs, hζ1]
    norm_num; ring
  have hg_lap : Δ g 0 = 8 - 4 * (n : ℝ) := by
    have h := hp_cd.laplacian_fun_mul hr_cd
    change Δ g 0 = _ at h
    rw [h, hp0, hr0, hp_grad, inner_zero_left, hp_lap, hr_lap]; ring
  have hg_grad : gradient g 0 = (2 : ℝ) • ζ := by
    rw [show g = fun x : E ↦ (1 - ‖x‖ ^ 2) / ‖x - ζ‖ ^ 2 from
      funext fun x ↦ by simp [g, p, r, q, div_eq_mul_inv]]
    exact (hasGradientAt_poissonBase_zero hζ).gradient
  have hpow_cd : ContDiffAt ℝ 2 (fun t : ℝ ↦ t ^ (n - 1)) (g 0) :=
    (contDiff_id.pow (n - 1)).contDiffAt
  have hf_eq : (fun x : E ↦ hyperbolicPoissonKernel x ζ) = (fun t : ℝ ↦ t ^ (n - 1)) ∘ g :=
    funext fun x ↦ by simp [hyperbolicPoissonKernel_def, g, p, r, q, div_eq_mul_inv]
  rw [hf_eq, hpow_cd.laplacian_comp hg_cd, hg0, deriv_deriv_pow_one (n - 1),
    (hasDerivAt_pow (n - 1) (1 : ℝ)).deriv, hg_grad, hg_lap, norm_smul, Real.norm_eq_abs, hζ1]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [Nat.cast_sub hn, Nat.cast_one]; norm_num; ring

/-- The hyperbolic Laplacian of `y ↦ hyperbolicPoissonKernel y ζ` vanishes at every
`x ∈ Metric.ball 0 1` for every `ζ ∈ Metric.sphere 0 1`. -/
theorem hyperbolicLaplacian_hyperbolicPoissonKernel {n : ℕ}
    {x ζ : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.ball 0 1) (hζ : ζ ∈ Metric.sphere 0 1) :
    hyperbolicLaplacian (fun y ↦ hyperbolicPoissonKernel y ζ) x = 0 := by
  let η : EuclideanSpace ℝ (Fin n) := unitBallMobius x ζ
  have hη : η ∈ Metric.sphere 0 1 := mapsTo_sphere_unitBallMobius hx hζ
  have hη_pos : 0 < hyperbolicPoissonKernel x η := hyperbolicPoissonKernel_pos hx hη
  have hcd : ContDiffAt ℝ 2 (fun y ↦ hyperbolicPoissonKernel y ζ) x :=
    contDiffAt_hyperbolicPoissonKernel_left hx hζ
  have hev : (fun y ↦ hyperbolicPoissonKernel y ζ) ∘ unitBallMobius x =ᶠ[𝓝 (0 : _)]
      (hyperbolicPoissonKernel x η)⁻¹ • fun w ↦ hyperbolicPoissonKernel w η := by
    filter_upwards [ball_mem_nhds (0 : EuclideanSpace ℝ (Fin n)) zero_lt_one] with w hw
    have hmob := hyperbolicPoissonKernel_unitBallMobius hx (ball_subset_closedBall hw) hη
    rw [unitBallMobius_unitBallMobius hx (sphere_subset_closedBall hζ)] at hmob
    simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul]
    rw [← hmob]; field_simp [hη_pos.ne']
  rw [← laplacian_comp_unitBallMobius_zero hx hcd, (laplacian_congr_nhds hev).eq_of_nhds,
    laplacian_smul _ (contDiffAt_hyperbolicPoissonKernel_left (mem_ball_self zero_lt_one) hη),
    laplacian_hyperbolicPoissonKernel_zero hη, smul_zero]

/-- For every boundary point `ζ ∈ Metric.sphere 0 1`, the invariant Poisson kernel
`y ↦ hyperbolicPoissonKernel y ζ` is hyperbolic harmonic on `Metric.ball 0 1`. -/
theorem isHyperbolicHarmonic_hyperbolicPoissonKernel {n : ℕ}
    {ζ : EuclideanSpace ℝ (Fin n)} (hζ : ζ ∈ Metric.sphere 0 1) :
    IsHyperbolicHarmonic (fun y ↦ hyperbolicPoissonKernel y ζ) :=
  ⟨fun _ hx ↦ (contDiffAt_hyperbolicPoissonKernel_left hx hζ).contDiffWithinAt,
    fun _ hx ↦ hyperbolicLaplacian_hyperbolicPoissonKernel hx hζ⟩

end HyperbolicPoissonKernel

/-! ### Part 3: Boundary surface-measure transformation and unit mass -/

section BoundaryMeasureTransformation

private lemma intervalIntegrable_one_sub_rpow {α : ℝ} (hα : 0 < α) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    IntervalIntegrable (fun r : ℝ ↦ α * (1 - r) ^ (α - 1)) volume a b := by
  have h1 : IntervalIntegrable (fun u : ℝ ↦ u ^ (α - 1)) volume (1 - 1) (1 - 0) := by
    simpa using intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (r := α - 1)
      (by linarith)
  have h01 : IntervalIntegrable (fun r : ℝ ↦ α * (1 - r) ^ (α - 1)) volume 0 1 :=
    (by simpa using (h1.comp_sub_left 1).symm :
      IntervalIntegrable (fun r : ℝ ↦ (1 - r) ^ (α - 1)) volume 0 1).const_mul α
  exact h01.mono_set (uIcc_subset_uIcc (by simp [ha, hab.trans hb]) (by simp [ha.trans hab, hb]))

private lemma integral_Ioo_one_sub_rpow {α : ℝ} (hα : 0 < α) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ∫ r in Ioo a b, α * (1 - r) ^ (α - 1) = (1 - a) ^ α - (1 - b) ^ α := by
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab.le]
  let F : ℝ → ℝ := fun r ↦ -((1 - r) ^ α)
  have hderiv : ∀ r ∈ Ioo a b, HasDerivAt F (α * (1 - r) ^ (α - 1)) r := fun r hr ↦ by
    have hpos : 0 < 1 - r := by linarith [hr.2, hb]
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) r := by
      simpa using (hasDerivAt_id r).const_sub 1
    exact ((h1.rpow_const (p := α) (Or.inl hpos.ne')).neg).congr_deriv (by ring)
  have hcont : ContinuousOn F (Icc 0 1) :=
    ((continuousOn_const.sub continuousOn_id).rpow_const fun _ _ ↦ Or.inr hα.le).neg
  have hsub : Ioo a b ⊆ Icc 0 1 := fun x hx ↦ ⟨ha.trans hx.1.le, hx.2.le.trans hb⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hab hderiv
    (intervalIntegrable_one_sub_rpow hα ha hab.le hb)
    (((hcont a ⟨ha, hab.le.trans hb⟩).tendsto.mono_left (nhdsWithin_mono a hsub)).mono_left
      (nhdsWithin_le_iff.mpr (Ioo_mem_nhdsGT hab)))
    (((hcont b ⟨ha.trans hab.le, hb⟩).tendsto.mono_left (nhdsWithin_mono b hsub)).mono_left
      (nhdsWithin_le_iff.mpr (Ioo_mem_nhdsLT hab)))]
  dsimp only [F]; ring

private lemma integrableOn_mul_of_bound {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {s : Set X} (hs : MeasurableSet s) {w g : X → ℝ} (hw : IntegrableOn w s μ)
    (hw_nn : ∀ x ∈ s, 0 ≤ w x) (hg_meas : AEStronglyMeasurable g (μ.restrict s))
    {C : ℝ} (hg_le : ∀ x ∈ s, ‖g x‖ ≤ C) :
    IntegrableOn (fun x ↦ w x * g x) s μ := by
  refine (hw.const_mul C).mono' (hw.aestronglyMeasurable.mul hg_meas) ?_
  filter_upwards [ae_restrict_mem hs] with x hx
  rw [norm_mul, Real.norm_of_nonneg (hw_nn x hx), mul_comm C]
  exact mul_le_mul_of_nonneg_left (hg_le x hx) (hw_nn x hx)

private lemma tendsto_rpow_sub_one_abs {c : ℝ} (hc : 0 < c) :
    Tendsto (fun α : ℝ ↦ |c ^ α - 1|) (𝓝[>] 0) (𝓝 0) := by
  have hc0 : Tendsto (fun α : ℝ ↦ c ^ α) (𝓝[>] 0) (𝓝 1) := by
    simpa [Real.rpow_zero] using
      (Real.continuousAt_const_rpow (b := (0 : ℝ)) hc.ne').tendsto.mono_left nhdsWithin_le_nhds
  simpa using (hc0.sub (tendsto_const_nhds (x := (1 : ℝ)))).abs

private lemma tendsto_integral_Ioo_one_sub_rpow_mul {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc 0 1)) :
    Tendsto (fun α : ℝ ↦ ∫ r in Ioo (0 : ℝ) 1, (α * (1 - r) ^ (α - 1)) * φ r)
      (𝓝[>] 0) (𝓝 (φ 1)) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ
  have hM_nn : 0 ≤ M := (norm_nonneg (φ 1)).trans (hM 1 ⟨zero_le_one, le_rfl⟩)
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨η, hη_pos, hη⟩ := Metric.continuousWithinAt_iff.mp (hφ 1 ⟨zero_le_one, le_rfl⟩)
    (ε / 2) (half_pos hε)
  let δ : ℝ := max (1 / 2) (1 - η / 2)
  have hδ0 : 0 < δ := lt_max_of_lt_left (by norm_num)
  have hδ1 : δ < 1 := max_lt (by norm_num) (by linarith)
  have hφ_close : ∀ r ∈ Icc δ 1, |φ r - φ 1| ≤ ε / 2 := fun r hr ↦ by
    have hdist : dist r 1 < η := by
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hr.2)]
      linarith [le_max_right (1 / 2 : ℝ) (1 - η / 2), hr.1]
    exact Real.dist_eq (φ r) (φ 1) ▸ (hη ⟨hδ0.le.trans hr.1, hr.2⟩ hdist).le
  have hbase_pos : 0 < 1 - δ := sub_pos.mpr hδ1
  have hev : ∀ᶠ α in 𝓝[>] (0 : ℝ), (2 * M + 1) * |(1 - δ) ^ α - 1| < ε / 2 := by
    have hlim : Tendsto (fun α : ℝ ↦ (2 * M + 1) * |(1 - δ) ^ α - 1|) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_rpow_sub_one_abs hbase_pos).const_mul (2 * M + 1)
    exact (Metric.tendsto_nhds.mp hlim (ε / 2) (half_pos hε)).mono fun α hα ↦ by
      rw [Real.dist_eq, sub_zero] at hα; exact (le_abs_self _).trans_lt hα
  filter_upwards [self_mem_nhdsWithin, hev] with α hα hα_small
  have hα_pos : 0 < α := hα
  set w : ℝ → ℝ := fun r ↦ α * (1 - r) ^ (α - 1)
  have hw_nn : ∀ r ∈ Ioo (0 : ℝ) 1, 0 ≤ w r := fun r hr ↦
    mul_nonneg hα_pos.le (Real.rpow_nonneg (by linarith [hr.2]) _)
  have hw_int : ∀ a b, 0 ≤ a → a ≤ b → b ≤ 1 → IntegrableOn w (Ioo a b) volume :=
    fun a b ha hab hb ↦
      (intervalIntegrable_one_sub_rpow hα_pos ha hab hb).1.mono_set Ioo_subset_Ioc_self
  have hφ_sub_le : ∀ r ∈ Icc (0 : ℝ) 1, ‖φ r - φ 1‖ ≤ 2 * M := fun r hr ↦
    (norm_sub_le _ _).trans (by linarith [hM r hr, hM 1 ⟨zero_le_one, le_rfl⟩])
  have hwφ_int : ∀ a b, 0 ≤ a → a ≤ b → b ≤ 1 →
      IntegrableOn (fun r ↦ w r * (φ r - φ 1)) (Ioo a b) volume := fun a b ha hab hb ↦
    integrableOn_mul_of_bound measurableSet_Ioo (hw_int a b ha hab hb)
      (fun r hr ↦ hw_nn r ⟨ha.trans_lt hr.1, hr.2.trans_le hb⟩)
      (((hφ.mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc ha hb))).aestronglyMeasurable
        measurableSet_Ioo).sub aestronglyMeasurable_const)
      fun r hr ↦ hφ_sub_le r ⟨ha.trans hr.1.le, hr.2.le.trans hb⟩
  have hw_tot : ∫ r in Ioo (0 : ℝ) 1, w r = 1 := by
    simpa [w, Real.one_rpow, Real.zero_rpow hα_pos.ne'] using
      integral_Ioo_one_sub_rpow hα_pos le_rfl zero_lt_one le_rfl
  have hsub : (∫ r in Ioo (0 : ℝ) 1, w r * φ r) - φ 1 =
      ∫ r in Ioo (0 : ℝ) 1, w r * (φ r - φ 1) := by
    have hint1 := integrableOn_mul_of_bound measurableSet_Ioo (hw_int 0 1 le_rfl zero_le_one le_rfl)
      hw_nn ((hφ.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)
      fun r hr ↦ hM r (Ioo_subset_Icc_self hr)
    rw [show ∫ r in Ioo (0 : ℝ) 1, w r * (φ r - φ 1) =
        (∫ r in Ioo (0 : ℝ) 1, w r * φ r) - ∫ r in Ioo (0 : ℝ) 1, w r * φ 1 by
      rw [← integral_sub hint1 ((hw_int 0 1 le_rfl zero_le_one le_rfl).mul_const (φ 1))]
      congr 1; ext r; ring, integral_mul_const, hw_tot, one_mul]
  have hsplit : ∫ r in Ioo (0 : ℝ) 1, w r * (φ r - φ 1) =
      (∫ r in Ioo (0 : ℝ) δ, w r * (φ r - φ 1)) + ∫ r in Ioo δ 1, w r * (φ r - φ 1) := by
    have h1 : Ioo (0 : ℝ) 1 =ᵐ[volume] Ioo 0 δ ∪ Ioo δ 1 := by
      rw [show Ioo (0 : ℝ) δ ∪ Ioo δ 1 = Ioo 0 1 \ {δ} by
        ext x; simp only [mem_union, mem_Ioo, Set.mem_sdiff, mem_singleton_iff]
        exact ⟨fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.trans hδ1⟩, h2.ne⟩)
            (fun ⟨h1, h2⟩ ↦ ⟨⟨hδ0.trans h1, h2⟩, h1.ne'⟩),
          fun ⟨⟨h1, h2⟩, hne⟩ ↦ (lt_or_gt_of_ne hne).imp (⟨h1, ·⟩) (⟨·, h2⟩)⟩]
      exact (MeasureTheory.sdiff_ae_eq_self.mpr
        (measure_mono_null inter_subset_right (measure_singleton δ))).symm
    rw [setIntegral_congr_set h1, setIntegral_union (disjoint_left.mpr fun _ h1 h2 ↦
        (h1.2.trans h2.1).false) measurableSet_Ioo
      (hwφ_int 0 δ le_rfl hδ0.le hδ1.le) (hwφ_int δ 1 hδ0.le hδ1.le le_rfl)]
  have hpow_le : (1 - δ) ^ α ≤ 1 := Real.rpow_le_one hbase_pos.le (by linarith) hα_pos.le
  have hleft : |∫ r in Ioo (0 : ℝ) δ, w r * (φ r - φ 1)| < ε / 2 := by
    have hw_left : ∫ r in Ioo (0 : ℝ) δ, w r = 1 - (1 - δ) ^ α := by
      simpa [w, Real.one_rpow] using integral_Ioo_one_sub_rpow hα_pos le_rfl hδ0 hδ1.le
    refine ((Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans
      ((setIntegral_mono_on (hwφ_int 0 δ le_rfl hδ0.le hδ1.le).norm
        ((hw_int 0 δ le_rfl hδ0.le hδ1.le).const_mul (2 * M + 1)) measurableSet_Ioo fun r hr ↦ ?_
        ).trans (by rw [integral_const_mul, hw_left]))).trans_lt ?_
    · have hwn := hw_nn r ⟨hr.1, hr.2.trans hδ1⟩
      rw [norm_mul, Real.norm_of_nonneg hwn, mul_comm (2 * M + 1)]
      exact mul_le_mul_of_nonneg_left
        ((hφ_sub_le r ⟨hr.1.le, (hr.2.trans hδ1).le⟩).trans (by linarith)) hwn
    · rwa [abs_of_nonpos (sub_nonpos.mpr hpow_le), neg_sub] at hα_small
  have hright : |∫ r in Ioo δ 1, w r * (φ r - φ 1)| ≤ ε / 2 := by
    have hw_right : ∫ r in Ioo δ 1, w r = (1 - δ) ^ α := by
      simpa [w, Real.zero_rpow hα_pos.ne'] using integral_Ioo_one_sub_rpow hα_pos hδ0.le hδ1 le_rfl
    refine (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans
      ((setIntegral_mono_on (hwφ_int δ 1 hδ0.le hδ1.le le_rfl).norm
        ((hw_int δ 1 hδ0.le hδ1.le le_rfl).const_mul (ε / 2)) measurableSet_Ioo fun r hr ↦ ?_
        ).trans (by rw [integral_const_mul, hw_right]; nlinarith))
    have hwn := hw_nn r ⟨hδ0.trans hr.1, hr.2⟩
    rw [norm_mul, Real.norm_of_nonneg hwn, Real.norm_eq_abs, mul_comm (ε / 2)]
    exact mul_le_mul_of_nonneg_left (hφ_close r ⟨hr.1.le, hr.2.le⟩) hwn
  rw [Real.dist_eq, hsub, hsplit]; exact (abs_add_le _ _).trans_lt (by linarith)

private lemma nontrivial_euclideanSpace_real {n : ℕ} [NeZero n] :
    Nontrivial (EuclideanSpace ℝ (Fin n)) :=
  Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; exact NeZero.pos n)

private lemma integrableOn_ball_one_sub_norm_sq_rpow {n : ℕ} [NeZero n] {α : ℝ} (hα : 0 < α) :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦ (1 - ‖x‖ ^ 2) ^ (α - 1))
      (Metric.ball 0 1) volume := by
  have := nontrivial_euclideanSpace_real (n := n)
  rw [MeasureTheory.integrableOn_fun_norm_addHaar volume (f := fun r : ℝ ↦ (1 - r ^ 2) ^ (α - 1)),
    finrank_euclideanSpace_fin]
  have hw :=
    (intervalIntegrable_one_sub_rpow hα le_rfl zero_le_one le_rfl).1.mono_set Ioo_subset_Ioc_self
  refine (hw.const_mul (α⁻¹ * max 1 (2 ^ (α - 1)))).mono'
    (((measurable_id.pow_const _).smul
      ((measurable_const.sub (measurable_id.pow_const 2)).pow_const
        (α - 1))).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  have h1r : 0 ≤ 1 - r := by linarith [hr.2]
  have h1pr : 0 < 1 + r := by linarith [hr.1]
  have h1r2 : 0 ≤ 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
  have hrpow : r ^ (n - 1) ≤ 1 := pow_le_one₀ hr.1.le hr.2.le
  have h1pr_le : (1 + r) ^ (α - 1) ≤ max 1 (2 ^ (α - 1)) := by
    by_cases hα1 : 0 ≤ α - 1
    · exact (Real.rpow_le_rpow h1pr.le (by linarith [hr.2]) hα1).trans (le_max_right _ _)
    · push Not at hα1
      have hle : (1 + r) ^ (α - 1) ≤ (1 : ℝ) ^ (α - 1) :=
        Real.rpow_le_rpow_of_nonpos zero_lt_one (by linarith [hr.1]) hα1.le
      rw [Real.one_rpow] at hle; exact hle.trans (le_max_left _ _)
  rw [smul_eq_mul,
    Real.norm_of_nonneg (mul_nonneg (pow_nonneg hr.1.le _) (Real.rpow_nonneg h1r2 _)),
    show (1 - r ^ 2) ^ (α - 1) = (1 - r) ^ (α - 1) * (1 + r) ^ (α - 1) by
      rw [← Real.mul_rpow h1r h1pr.le]; congr 1; ring]
  calc
    r ^ (n - 1) * ((1 - r) ^ (α - 1) * (1 + r) ^ (α - 1))
        ≤ 1 * ((1 - r) ^ (α - 1) * max 1 (2 ^ (α - 1))) :=
          mul_le_mul hrpow
            (mul_le_mul_of_nonneg_left h1pr_le (Real.rpow_nonneg h1r _))
            (mul_nonneg (Real.rpow_nonneg h1r _) (Real.rpow_nonneg h1pr.le _)) zero_le_one
    _ = α⁻¹ * max 1 (2 ^ (α - 1)) * (α * (1 - r) ^ (α - 1)) := by field_simp [hα.ne']

private lemma tendsto_ball_radial_limit {n : ℕ} [NeZero n]
    {H : EuclideanSpace ℝ (Fin n) → ℝ} (hH : ContinuousOn H (Metric.closedBall 0 1)) :
    Tendsto (fun α : ℝ ↦ 2 * α *
        ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, (1 - ‖x‖ ^ 2) ^ (α - 1) * H x)
      (𝓝[>] 0) (𝓝 (∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        H u ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere)) := by
  have := nontrivial_euclideanSpace_real (n := n)
  let ψ : ℝ → ℝ := fun r ↦ ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
    H (r • (u : EuclideanSpace ℝ (Fin n))) ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
  let φ : ℝ → ℝ := fun r ↦ (2 / (1 + r)) * r ^ (n - 1) * ψ r
  obtain ⟨M, hM⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1).exists_bound_of_continuousOn hH
  have hφ_cont : ContinuousOn φ (Icc 0 1) :=
    ((continuousOn_const.div (continuousOn_const.add continuousOn_id)
      fun r hr ↦ by change (1 : ℝ) + r ≠ 0; linarith [hr.1]).mul
        (continuousOn_id.pow (n - 1))).mul hH.integral_toSphere_smul
  obtain ⟨Mφ, hMφ⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ_cont
  have hmain : Tendsto (fun α : ℝ ↦ ∫ r in Ioo (0 : ℝ) 1, (α * (1 - r) ^ (α - 1)) * φ r)
      (𝓝[>] 0) (𝓝 (∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        H u ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere)) := by
    have hφ1 : φ 1 = ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        H u ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by simp [φ, ψ]; norm_num
    simpa only [hφ1] using tendsto_integral_Ioo_one_sub_rpow_mul hφ_cont
  have hdiff : Tendsto (fun α : ℝ ↦
      (∫ r in Ioo (0 : ℝ) 1, (α * (1 - r) ^ (α - 1)) * ((1 + r) ^ α * φ r)) -
        (∫ r in Ioo (0 : ℝ) 1, (α * (1 - r) ^ (α - 1)) * φ r))
      (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_
      (by simpa using (tendsto_rpow_sub_one_abs (by norm_num : (0 : ℝ) < 2)).const_mul Mφ)
    filter_upwards [self_mem_nhdsWithin] with α hα
    have hα_pos : 0 < α := hα
    set w : ℝ → ℝ := fun r ↦ α * (1 - r) ^ (α - 1)
    have hw_nn : ∀ r ∈ Ioo (0 : ℝ) 1, 0 ≤ w r := fun r hr ↦
      mul_nonneg hα_pos.le (Real.rpow_nonneg (by linarith [hr.2]) _)
    have hw_int : IntegrableOn w (Ioo 0 1) volume :=
      (intervalIntegrable_one_sub_rpow hα_pos le_rfl zero_le_one le_rfl).1.mono_set
        Ioo_subset_Ioc_self
    have hint1 : IntegrableOn (fun r ↦ w r * ((1 + r) ^ α * φ r)) (Ioo 0 1) volume :=
      integrableOn_mul_of_bound measurableSet_Ioo hw_int hw_nn
        ((((continuousOn_const.add continuousOn_id).rpow_const fun _ _ ↦ Or.inr hα_pos.le).mul
          hφ_cont).mono Ioo_subset_Icc_self |>.aestronglyMeasurable measurableSet_Ioo)
        (C := (2 : ℝ) ^ α * Mφ) fun r hr ↦ by
          rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith [hr.1]) _)]
          exact mul_le_mul (Real.rpow_le_rpow (by linarith [hr.1]) (by linarith [hr.2]) hα_pos.le)
            (hMφ r (Ioo_subset_Icc_self hr)) (norm_nonneg _) (Real.rpow_nonneg (by norm_num) _)
    have hint2 : IntegrableOn (fun r ↦ w r * φ r) (Ioo 0 1) volume :=
      integrableOn_mul_of_bound measurableSet_Ioo hw_int hw_nn
        ((hφ_cont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)
        fun r hr ↦ hMφ r (Ioo_subset_Icc_self hr)
    have hw_tot : ∫ r in Ioo (0 : ℝ) 1, w r = 1 := by
      simpa [w, Real.one_rpow, Real.zero_rpow hα_pos.ne'] using
        integral_Ioo_one_sub_rpow hα_pos le_rfl zero_lt_one le_rfl
    rw [← integral_sub hint1 hint2]
    refine (norm_integral_le_integral_norm _).trans ((setIntegral_mono_on (hint1.sub hint2).norm
      (hw_int.const_mul (Mφ * |(2 : ℝ) ^ α - 1|)) measurableSet_Ioo fun r hr ↦ ?_).trans
      (by rw [integral_const_mul, hw_tot, mul_one]))
    have h1pr_ge : (1 : ℝ) ≤ (1 + r) ^ α := Real.one_le_rpow (by linarith [hr.1]) hα_pos.le
    have h1pr_le : (1 + r) ^ α ≤ (2 : ℝ) ^ α :=
      Real.rpow_le_rpow (by linarith [hr.1]) (by linarith [hr.2]) hα_pos.le
    have habs : |(1 + r) ^ α - 1| ≤ |(2 : ℝ) ^ α - 1| := by
      rw [abs_of_nonneg (sub_nonneg.mpr h1pr_ge),
        abs_of_nonneg (sub_nonneg.mpr (h1pr_ge.trans h1pr_le))]; linarith
    rw [Pi.sub_apply, show w r * ((1 + r) ^ α * φ r) - w r * φ r = w r * (((1 + r) ^ α - 1) * φ r)
      by ring, norm_mul, Real.norm_of_nonneg (hw_nn r hr), norm_mul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left
      (mul_le_mul habs (hMφ r (Ioo_subset_Icc_self hr)) (norm_nonneg _) (abs_nonneg _))
      (hw_nn r hr)).trans_eq (by ring)
  have hcomb : Tendsto (fun α : ℝ ↦
      ∫ r in Ioo (0 : ℝ) 1, (α * (1 - r) ^ (α - 1)) * ((1 + r) ^ α * φ r))
      (𝓝[>] 0) (𝓝 (∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        H u ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere)) := by
    have hadd := hdiff.add hmain; rw [zero_add] at hadd; exact hadd.congr fun α ↦ sub_add_cancel _ _
  refine hcomb.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with α hα
  have hα_pos : 0 < α := hα
  have hint := integrableOn_mul_of_bound measurableSet_ball
    (integrableOn_ball_one_sub_norm_sq_rpow (n := n) hα_pos)
    (fun x hx ↦ Real.rpow_nonneg (by rw [mem_ball_zero_iff] at hx; nlinarith [norm_nonneg x]) _)
    ((hH.mono ball_subset_closedBall).aestronglyMeasurable measurableSet_ball)
    fun x hx ↦ hM x (ball_subset_closedBall hx)
  rw [TauCeti.setIntegral_ball_zero_eq_integral_Ioo hint, finrank_euclideanSpace_fin,
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
  have hnorm_smul : ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      ‖r • (u : EuclideanSpace ℝ (Fin n))‖ = r := fun u ↦ by
    rw [norm_smul, norm_eq_of_mem_sphere u, mul_one, Real.norm_of_nonneg hr.1.le]
  have hinner : ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      (1 - ‖r • (u : EuclideanSpace ℝ (Fin n))‖ ^ 2) ^ (α - 1) * H (r • (u : _))
      ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere =
      (1 - r ^ 2) ^ (α - 1) * ψ r := by simp_rw [hnorm_smul, integral_const_mul]; rfl
  have hfac : (1 - r ^ 2) ^ (α - 1) = (1 - r) ^ (α - 1) * ((1 + r) ^ α / (1 + r)) := by
    rw [show 1 - r ^ 2 = (1 - r) * (1 + r) by ring,
      Real.mul_rpow (by linarith [hr.2]) (by linarith [hr.1]),
      Real.rpow_sub (x := 1 + r) (by linarith [hr.1]), Real.rpow_one]
  rw [smul_eq_mul, hinner, hfac]; dsimp only [φ]; ring

private lemma integral_toSphere_eq_integral_comp_unitBallMobiusSphere {n : ℕ} [NeZero n]
    {a : EuclideanSpace ℝ (Fin n)} (ha : a ∈ Metric.ball 0 1)
    (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ) (hf : Continuous f) :
    ∫ ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      f ζ ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere =
      ∫ η : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        hyperbolicPoissonKernel a η * f (unitBallMobiusSphere ha η)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  let E := EuclideanSpace ℝ (Fin n)
  let σ := (volume : Measure E).toSphere
  obtain ⟨G, -, hG_eq⟩ :=
    (⟨f, hf⟩ : C(Metric.sphere (0 : E) 1, ℝ)).exists_restrict_eq_forall_mem_of_closed
      (fun _ ↦ mem_univ _) univ_nonempty isClosed_sphere
  have hG_sphere : ∀ u : Metric.sphere (0 : E) 1, G u = f u := fun u ↦ DFunLike.congr_fun hG_eq u
  let Q : E → ℝ := fun z ↦ (1 - ‖a‖ ^ 2) / mobiusBracketSq a z
  have hQ_pos : ∀ z ∈ Metric.closedBall (0 : E) 1, 0 < Q z := fun z hz ↦ by
    have ha1 : 0 < 1 - ‖a‖ ^ 2 := by rw [mem_ball_zero_iff] at ha; nlinarith [norm_nonneg a]
    have hB : 0 < mobiusBracketSq a z := mobiusBracketSq_pos ha hz
    dsimp only [Q]; positivity
  have hQ_cont : ContinuousOn Q (Metric.closedBall 0 1) := by
    have hB_cont : Continuous (mobiusBracketSq a) := by
      rw [show mobiusBracketSq a = fun z : E ↦ 1 - 2 * inner ℝ a z + ‖a‖ ^ 2 * ‖z‖ ^ 2 from
        funext fun z ↦ mobiusBracketSq_def a z]
      exact (continuous_const.sub (continuous_const.mul (innerSL ℝ a).continuous)).add
        (continuous_const.mul (continuous_norm.pow 2))
    exact continuousOn_const.div hB_cont.continuousOn fun z hz ↦ mobiusBracketSq_ne_zero ha hz
  let H : E → ℝ := fun z ↦ Q z ^ (n - 1) * G (unitBallMobius a z)
  have hH_cont : ContinuousOn H (Metric.closedBall 0 1) :=
    (hQ_cont.pow (n - 1)).mul
      (G.continuous.comp_continuousOn (continuousOn_unitBallMobius_closedBall ha))
  have hLHS_lim : Tendsto (fun α : ℝ ↦ 2 * α *
      ∫ w in Metric.ball (0 : E) 1, (1 - ‖w‖ ^ 2) ^ (α - 1) * G w)
      (𝓝[>] 0) (𝓝 (∫ ζ : Metric.sphere (0 : E) 1, f ζ ∂σ)) := by
    simpa only [hG_sphere] using tendsto_ball_radial_limit G.continuous.continuousOn
  have hH_lim : Tendsto (fun α : ℝ ↦ 2 * α *
      ∫ z in Metric.ball (0 : E) 1, (1 - ‖z‖ ^ 2) ^ (α - 1) * H z)
      (𝓝[>] 0) (𝓝 (∫ η : Metric.sphere (0 : E) 1,
        hyperbolicPoissonKernel a η * f (unitBallMobiusSphere ha η) ∂σ)) := by
    have hH_sph : ∀ η : Metric.sphere (0 : E) 1,
        H η = hyperbolicPoissonKernel a η * f (unitBallMobiusSphere ha η) := fun η ↦ by
      dsimp only [H, Q]
      rw [mobiusBracketSq_eq_norm_sub_sq_of_mem_sphere a η.property, ← hyperbolicPoissonKernel_def,
        ← coe_unitBallMobiusSphere ha η, hG_sphere]
    simpa only [hH_sph] using tendsto_ball_radial_limit hH_cont
  have hcov : ∀ α : ℝ, 0 < α →
      ∫ w in Metric.ball (0 : E) 1, (1 - ‖w‖ ^ 2) ^ (α - 1) * G w =
        ∫ z in Metric.ball (0 : E) 1, (1 - ‖z‖ ^ 2) ^ (α - 1) * (Q z ^ α * H z) := fun α _ ↦ by
    have himg : unitBallMobius a '' Metric.ball (0 : E) 1 = Metric.ball (0 : E) 1 := by
      ext w
      exact ⟨fun ⟨z, hz, hw⟩ ↦ hw ▸ mapsTo_ball_unitBallMobius ha hz,
        fun hw ↦ ⟨unitBallMobius a w, mapsTo_ball_unitBallMobius ha hw,
          unitBallMobius_unitBallMobius ha (ball_subset_closedBall hw)⟩⟩
    have hinj : InjOn (unitBallMobius a) (Metric.ball (0 : E) 1) := fun z₁ hz₁ z₂ hz₂ h ↦ by
      have := congrArg (unitBallMobius a) h
      rwa [unitBallMobius_unitBallMobius ha (ball_subset_closedBall hz₁),
        unitBallMobius_unitBallMobius ha (ball_subset_closedBall hz₂)] at this
    have hfd : ∀ z ∈ Metric.ball (0 : E) 1,
        HasFDerivWithinAt (unitBallMobius a) (fderiv ℝ (unitBallMobius a) z)
          (Metric.ball (0 : E) 1) z := fun z hz ↦
      ((contDiffAt_unitBallMobius_closedBall ha (ball_subset_closedBall hz)
        (k := 1)).differentiableAt one_ne_zero).hasFDerivAt.hasFDerivWithinAt
    conv_lhs => rw [← himg]
    rw [MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume measurableSet_ball
      hfd hinj]
    refine setIntegral_congr_fun measurableSet_ball fun z hz ↦ ?_
    have hz_cl := ball_subset_closedBall hz
    have hQz : 0 < Q z := hQ_pos z hz_cl
    have h1z : 0 ≤ 1 - ‖z‖ ^ 2 := by rw [mem_ball_zero_iff] at hz; nlinarith [norm_nonneg z]
    rw [smul_eq_mul, abs_det_fderiv_unitBallMobius ha hz_cl,
      one_sub_norm_unitBallMobius_sq ha hz_cl,
      show (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) / mobiusBracketSq a z = Q z * (1 - ‖z‖ ^ 2) by
        dsimp only [Q]; ring, Real.mul_rpow hQz.le h1z]
    change Q z ^ n * (Q z ^ (α - 1) * (1 - ‖z‖ ^ 2) ^ (α - 1) * G (unitBallMobius a z)) =
      (1 - ‖z‖ ^ 2) ^ (α - 1) * (Q z ^ α * (Q z ^ (n - 1) * G (unitBallMobius a z)))
    have hpow_eq : Q z ^ n * Q z ^ (α - 1) = Q z ^ α * Q z ^ (n - 1) := by
      rw [← Real.rpow_natCast (Q z) n, ← Real.rpow_natCast (Q z) (n - 1),
        ← Real.rpow_add hQz, ← Real.rpow_add hQz, Nat.cast_sub (NeZero.pos n), Nat.cast_one]
      congr 1; ring
    rw [show Q z ^ n * (Q z ^ (α - 1) * (1 - ‖z‖ ^ 2) ^ (α - 1) * G (unitBallMobius a z)) =
      (Q z ^ n * Q z ^ (α - 1)) * (1 - ‖z‖ ^ 2) ^ (α - 1) * G (unitBallMobius a z) by ring,
      hpow_eq]; ring
  have hcomp_B : IsCompact (Metric.closedBall (0 : E) 1) := isCompact_closedBall 0 1
  have hB_ne : (Metric.closedBall (0 : E) 1).Nonempty := ⟨0, mem_closedBall_self zero_le_one⟩
  obtain ⟨z_min, hz_min, hmin⟩ := hcomp_B.exists_isMinOn hB_ne hQ_cont
  obtain ⟨z_max, hz_max, hmax⟩ := hcomp_B.exists_isMaxOn hB_ne hQ_cont
  obtain ⟨MH, hMH⟩ := hcomp_B.exists_bound_of_continuousOn hH_cont
  let mQ : ℝ := Q z_min; let MQ : ℝ := Q z_max
  have hmQ_pos : 0 < mQ := hQ_pos z_min hz_min
  have hMQ_pos : 0 < MQ := hQ_pos z_max hz_max
  let δQ : ℝ → ℝ := fun α ↦ max |mQ ^ α - 1| |MQ ^ α - 1|
  have hδQ_lim : Tendsto δQ (𝓝[>] 0) (𝓝 0) := by
    simpa [δQ] using (tendsto_rpow_sub_one_abs hmQ_pos).max (tendsto_rpow_sub_one_abs hMQ_pos)
  have h1_lim : Tendsto (fun α : ℝ ↦ 2 * α *
      ∫ z in Metric.ball (0 : E) 1, (1 - ‖z‖ ^ 2) ^ (α - 1))
      (𝓝[>] 0) (𝓝 (∫ _ : Metric.sphere (0 : E) 1, (1 : ℝ) ∂σ)) := by
    simpa only [mul_one] using
      tendsto_ball_radial_limit (n := n) (H := fun _ ↦ 1) continuousOn_const
  have hdiff_lim : Tendsto (fun α : ℝ ↦
      (2 * α * ∫ z in Metric.ball (0 : E) 1, (1 - ‖z‖ ^ 2) ^ (α - 1) * (Q z ^ α * H z)) -
        (2 * α * ∫ z in Metric.ball (0 : E) 1, (1 - ‖z‖ ^ 2) ^ (α - 1) * H z))
      (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using ((hδQ_lim.const_mul MH).mul h1_lim))
    filter_upwards [self_mem_nhdsWithin] with α hα
    have hα_pos : 0 < α := hα
    have hQ_unif : ∀ z ∈ Metric.closedBall (0 : E) 1, |Q z ^ α - 1| ≤ δQ α := fun z hz ↦ by
      have hlo : mQ ^ α ≤ Q z ^ α := Real.rpow_le_rpow hmQ_pos.le (hmin hz) hα_pos.le
      have hhi : Q z ^ α ≤ MQ ^ α := Real.rpow_le_rpow (hQ_pos z hz).le (hmax hz) hα_pos.le
      exact abs_le.mpr
        ⟨le_trans (neg_le_neg (le_max_left _ _)) (by linarith [neg_abs_le (mQ ^ α - 1)]),
          le_trans (by linarith [le_abs_self (MQ ^ α - 1)]) (le_max_right _ _)⟩
    have hint_base := integrableOn_ball_one_sub_norm_sq_rpow (n := n) hα_pos
    have hw_ball_nn : ∀ z ∈ Metric.ball (0 : E) 1, 0 ≤ (1 - ‖z‖ ^ 2) ^ (α - 1) := fun z hz ↦
      Real.rpow_nonneg (by rw [mem_ball_zero_iff] at hz; nlinarith [norm_nonneg z]) _
    have hint_H : IntegrableOn (fun z : E ↦ (1 - ‖z‖ ^ 2) ^ (α - 1) * H z)
        (Metric.ball 0 1) volume :=
      integrableOn_mul_of_bound measurableSet_ball hint_base hw_ball_nn
        ((hH_cont.mono ball_subset_closedBall).aestronglyMeasurable measurableSet_ball)
        fun z hz ↦ hMH z (ball_subset_closedBall hz)
    have hint_QH : IntegrableOn (fun z : E ↦ (1 - ‖z‖ ^ 2) ^ (α - 1) * (Q z ^ α * H z))
        (Metric.ball 0 1) volume :=
      integrableOn_mul_of_bound measurableSet_ball hint_base hw_ball_nn
        (g := fun z : E ↦ Q z ^ α * H z)
        ((((hQ_cont.mono ball_subset_closedBall).rpow_const fun _ _ ↦
          Or.inr hα_pos.le).aestronglyMeasurable measurableSet_ball).mul
          ((hH_cont.mono ball_subset_closedBall).aestronglyMeasurable measurableSet_ball))
        (C := MQ ^ α * MH) fun z hz ↦ by
          have hz_cl := ball_subset_closedBall hz
          rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (hQ_pos z hz_cl).le _)]
          exact mul_le_mul (Real.rpow_le_rpow (hQ_pos z hz_cl).le (hmax hz_cl) hα_pos.le)
            (hMH z hz_cl) (norm_nonneg _) (Real.rpow_nonneg hMQ_pos.le _)
    rw [← mul_sub, ← integral_sub hint_QH hint_H, norm_mul,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * α)]
    have hbound : ‖∫ z in Metric.ball (0 : E) 1,
        ((1 - ‖z‖ ^ 2) ^ (α - 1) * (Q z ^ α * H z) - (1 - ‖z‖ ^ 2) ^ (α - 1) * H z)‖ ≤
        (MH * δQ α) * ∫ z in Metric.ball (0 : E) 1, (1 - ‖z‖ ^ 2) ^ (α - 1) := by
      refine (norm_integral_le_integral_norm _).trans ((setIntegral_mono_on
        (hint_QH.sub hint_H).norm (hint_base.const_mul (MH * δQ α)) measurableSet_ball
        fun z hz ↦ ?_).trans (integral_const_mul _ _).le)
      have hz_cl := ball_subset_closedBall hz
      rw [Pi.sub_apply, show (1 - ‖z‖ ^ 2) ^ (α - 1) * (Q z ^ α * H z) -
          (1 - ‖z‖ ^ 2) ^ (α - 1) * H z =
          (1 - ‖z‖ ^ 2) ^ (α - 1) * ((Q z ^ α - 1) * H z) by ring,
        norm_mul, norm_mul, Real.norm_of_nonneg (hw_ball_nn z hz), Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left
        (mul_le_mul (hQ_unif z hz_cl) (hMH z hz_cl) (norm_nonneg _)
          (le_trans (abs_nonneg _) (le_max_left _ _))) (hw_ball_nn z hz)).trans_eq (by ring)
    exact (mul_le_mul_of_nonneg_left hbound (by positivity)).trans_eq (by ring)
  have hRHS_lim : Tendsto (fun α : ℝ ↦ 2 * α *
      ∫ z in Metric.ball (0 : E) 1, (1 - ‖z‖ ^ 2) ^ (α - 1) * (Q z ^ α * H z))
      (𝓝[>] 0) (𝓝 (∫ η : Metric.sphere (0 : E) 1,
        hyperbolicPoissonKernel a η * f (unitBallMobiusSphere ha η) ∂σ)) := by
    have hadd := hdiff_lim.add hH_lim
    rw [zero_add] at hadd
    exact hadd.congr fun α ↦ sub_add_cancel _ _
  have hLHS_eq : (fun α : ℝ ↦ 2 * α *
      ∫ w in Metric.ball (0 : E) 1, (1 - ‖w‖ ^ 2) ^ (α - 1) * G w) =ᶠ[𝓝[>] 0]
      (fun α : ℝ ↦ 2 * α *
        ∫ z in Metric.ball (0 : E) 1, (1 - ‖z‖ ^ 2) ^ (α - 1) * (Q z ^ α * H z)) := by
    filter_upwards [self_mem_nhdsWithin] with α hα; rw [hcov α hα]
  exact tendsto_nhds_unique hLHS_lim (hRHS_lim.congr' hLHS_eq.symm)

private noncomputable def unitBallMobiusSphereMeasurableEquiv {n : ℕ}
    {a : EuclideanSpace ℝ (Fin n)} (ha : a ∈ Metric.ball 0 1) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ≃ᵐ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 where
  toFun := unitBallMobiusSphere ha
  invFun := unitBallMobiusSphere ha
  left_inv := unitBallMobiusSphere_involutive ha
  right_inv := unitBallMobiusSphere_involutive ha
  measurable_toFun := measurable_unitBallMobiusSphere ha
  measurable_invFun := measurable_unitBallMobiusSphere ha

private lemma coe_unitBallMobiusSphereMeasurableEquiv {n : ℕ}
    {a : EuclideanSpace ℝ (Fin n)} (ha : a ∈ Metric.ball 0 1)
    (η : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    unitBallMobiusSphereMeasurableEquiv ha η = unitBallMobiusSphere ha η := rfl

/-- **Boundary Surface-Measure Transformation Theorem (unnormalized surface measure)**: for any
`a ∈ Metric.ball 0 1` in `EuclideanSpace ℝ (Fin n)` (`n ≥ 1`), the pushforward under
`unitBallMobiusSphere ha` of `volume.toSphere` weighted by `hyperbolicPoissonKernel a` equals
`volume.toSphere`. -/
theorem map_withDensity_hyperbolicPoissonKernel_toSphere_volume {n : ℕ} [NeZero n]
    {a : EuclideanSpace ℝ (Fin n)} (ha : a ∈ Metric.ball 0 1) :
    (((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere).withDensity
      (fun η ↦ ENNReal.ofReal (hyperbolicPoissonKernel a η))).map (unitBallMobiusSphere ha) =
      (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  let E := EuclideanSpace ℝ (Fin n)
  let σ : Measure (Metric.sphere (0 : E) 1) := (volume : Measure E).toSphere
  let w : Metric.sphere (0 : E) 1 → ℝ≥0∞ := fun η ↦ ENNReal.ofReal (hyperbolicPoissonKernel a η)
  have hw_meas : Measurable w :=
    (continuous_hyperbolicPoissonKernel_sphere ha).measurable.ennreal_ofReal
  have hw_lt : ∀ᵐ η ∂σ, w η < (⊤ : ℝ≥0∞) := ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_hyperbolicPoissonKernel_sphere ha).continuousOn
  have hfin_wd : IsFiniteMeasure (σ.withDensity w) := by
    constructor; rw [withDensity_apply _ MeasurableSet.univ]
    refine (setLIntegral_mono' MeasurableSet.univ fun η _ ↦ ENNReal.ofReal_le_ofReal
      ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hC η (mem_univ _)))).trans_lt ?_
    simp [ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top σ univ)]
  have hfin_map : IsFiniteMeasure ((σ.withDensity w).map (unitBallMobiusSphere ha)) :=
    Measure.isFiniteMeasure_map (σ.withDensity w) (unitBallMobiusSphere ha)
  refine Measure.ext_of_integral_eq_on_compactlySupported fun f ↦ ?_
  have he : unitBallMobiusSphere ha = ⇑(unitBallMobiusSphereMeasurableEquiv ha) := rfl
  rw [he, (unitBallMobiusSphereMeasurableEquiv ha).measurableEmbedding.integral_map,
    integral_withDensity_eq_integral_toReal_smul hw_meas hw_lt,
    show (fun η : Metric.sphere (0 : E) 1 ↦
        (w η).toReal • f (unitBallMobiusSphereMeasurableEquiv ha η)) =
      fun η : Metric.sphere (0 : E) 1 ↦
        hyperbolicPoissonKernel a (η : E) * f (unitBallMobiusSphere ha η) by
      ext η; simp only [w, smul_eq_mul, coe_unitBallMobiusSphereMeasurableEquiv,
        ENNReal.toReal_ofReal (hyperbolicPoissonKernel_nonneg (ball_subset_closedBall ha))]]
  exact (integral_toSphere_eq_integral_comp_unitBallMobiusSphere ha f f.continuous).symm

/-- **Boundary Surface-Measure Transformation Theorem (uniform sphere probability measure)**: for
`a ∈ Metric.ball 0 1` in `EuclideanSpace ℝ (Fin n)` (`n ≥ 1`), the pushforward under
`unitBallMobiusSphere ha` of `uniformSphereMeasure` weighted by `hyperbolicPoissonKernel a` equals
`uniformSphereMeasure`. -/
theorem map_withDensity_hyperbolicPoissonKernel_unitBallMobius {n : ℕ} [NeZero n]
    {a : EuclideanSpace ℝ (Fin n)} (ha : a ∈ Metric.ball 0 1) :
    ((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).withDensity
      (fun η ↦ ENNReal.ofReal (hyperbolicPoissonKernel a η))).map (unitBallMobiusSphere ha) =
      TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) := by
  rw [TauCeti.Probability.uniformSphereMeasure_def, withDensity_smul_measure,
    Measure.map_smul _ (measurable_unitBallMobiusSphere ha).aemeasurable,
    map_withDensity_hyperbolicPoissonKernel_toSphere_volume ha]

/-- The hyperbolic Poisson kernel has unit mass against `uniformSphereMeasure`. -/
theorem integral_hyperbolicPoissonKernel {n : ℕ} [NeZero n]
    {a : EuclideanSpace ℝ (Fin n)} (ha : a ∈ Metric.ball 0 1) :
    ∫ η : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, hyperbolicPoissonKernel a η
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) = 1 := by
  let E := EuclideanSpace ℝ (Fin n)
  have := nontrivial_euclideanSpace_real (n := n)
  have h1 := congrArg (fun μ : Measure (Metric.sphere (0 : E) 1) ↦ μ univ)
    (map_withDensity_hyperbolicPoissonKernel_unitBallMobius ha)
  rw [Measure.map_apply (measurable_unitBallMobiusSphere ha) MeasurableSet.univ, preimage_univ,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, measure_univ] at h1
  rw [integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun _ ↦ hyperbolicPoissonKernel_nonneg (ball_subset_closedBall ha))
    (continuous_hyperbolicPoissonKernel_sphere ha).aestronglyMeasurable, h1, ENNReal.toReal_one]

/-- Integrability transfer under `unitBallMobiusSphere` with hyperbolic Poisson kernel weight. -/
theorem integrable_comp_unitBallMobiusSphere_mul_hyperbolicPoissonKernel_iff {n : ℕ} [NeZero n]
    {a : EuclideanSpace ℝ (Fin n)} (ha : a ∈ Metric.ball 0 1)
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ} :
    Integrable (fun η ↦ f (unitBallMobiusSphere ha η) * hyperbolicPoissonKernel a η)
        (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) ↔
      Integrable f (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) := by
  let w : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ≥0∞ :=
    fun η ↦ ENNReal.ofReal (hyperbolicPoissonKernel a η)
  have hw_meas : Measurable w :=
    (continuous_hyperbolicPoissonKernel_sphere ha).measurable.ennreal_ofReal
  have hw_lt : ∀ᵐ η ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)),
      w η < (⊤ : ℝ≥0∞) := ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  conv_rhs => rw [← map_withDensity_hyperbolicPoissonKernel_unitBallMobius ha]
  have he : unitBallMobiusSphere ha = ⇑(unitBallMobiusSphereMeasurableEquiv ha) := rfl
  rw [he, (unitBallMobiusSphereMeasurableEquiv ha).measurableEmbedding.integrable_map_iff,
    integrable_withDensity_iff hw_meas hw_lt,
    show (fun η ↦ (f ∘ unitBallMobiusSphereMeasurableEquiv ha) η * (w η).toReal) =
      fun η ↦ f (unitBallMobiusSphereMeasurableEquiv ha η) * hyperbolicPoissonKernel a η by
      ext η; simp [w,
        ENNReal.toReal_ofReal (hyperbolicPoissonKernel_nonneg (ball_subset_closedBall ha))]]

/-- Change of variables on the unit sphere under `unitBallMobiusSphere`:
`∫ ζ, f ζ ∂σ = ∫ η, f (φ_a(η)) * P_h(a, η) ∂σ`. -/
theorem integral_comp_unitBallMobiusSphere_mul_hyperbolicPoissonKernel {n : ℕ} [NeZero n]
    {a : EuclideanSpace ℝ (Fin n)} (ha : a ∈ Metric.ball 0 1)
    (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ) :
    ∫ ζ, f ζ ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) =
      ∫ η, f (unitBallMobiusSphere ha η) * hyperbolicPoissonKernel a η
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) := by
  let w : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ≥0∞ :=
    fun η ↦ ENNReal.ofReal (hyperbolicPoissonKernel a η)
  have hw_meas : Measurable w :=
    (continuous_hyperbolicPoissonKernel_sphere ha).measurable.ennreal_ofReal
  have hw_lt : ∀ᵐ η ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)),
      w η < (⊤ : ℝ≥0∞) := ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  conv_lhs => rw [← map_withDensity_hyperbolicPoissonKernel_unitBallMobius ha]
  have he : unitBallMobiusSphere ha = ⇑(unitBallMobiusSphereMeasurableEquiv ha) := rfl
  rw [he, (unitBallMobiusSphereMeasurableEquiv ha).measurableEmbedding.integral_map,
    integral_withDensity_eq_integral_toReal_smul hw_meas hw_lt]
  congr 1; ext η
  simp only [w, smul_eq_mul, coe_unitBallMobiusSphereMeasurableEquiv,
    ENNReal.toReal_ofReal (hyperbolicPoissonKernel_nonneg (ball_subset_closedBall ha)), mul_comm]

/-- Symmetric spherical change of variables under the involution `unitBallMobiusSphere`:
`∫ η, f (φ_a(η)) ∂σ = ∫ ζ, f ζ * P_h(a, ζ) ∂σ`. -/
theorem integral_comp_unitBallMobiusSphere {n : ℕ} [NeZero n]
    {a : EuclideanSpace ℝ (Fin n)} (ha : a ∈ Metric.ball 0 1)
    (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ) :
    ∫ η, f (unitBallMobiusSphere ha η)
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) =
      ∫ ζ, f ζ * hyperbolicPoissonKernel a ζ
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) := by
  simpa only [unitBallMobiusSphere_unitBallMobiusSphere] using
    integral_comp_unitBallMobiusSphere_mul_hyperbolicPoissonKernel ha
      (fun ζ ↦ f (unitBallMobiusSphere ha ζ))

end BoundaryMeasureTransformation

/-! ### Part 4: Three-dimensional non-vacuity and negative witnesses -/

section Witnesses

/-- Three-dimensional non-vacuity witness on `EuclideanSpace ℝ (Fin 3)` with `e₀ = (1, 0, 0)` and
`a = (1/2, 0, 0)`: `P_h(·, e₀)` is hyperbolic harmonic and nonconstant (`P_h(a, e₀) = 9 ≠ 1`),
has origin gradient `4 • e₀`, and satisfies `∫ P_h(a, η) dσ(η) = 1`. -/
theorem isHyperbolicHarmonic_hyperbolicPoissonKernel_witness :
    let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
    let a : EuclideanSpace ℝ (Fin 3) := (1 / 2 : ℝ) • e₀
    e₀ ∈ Metric.sphere 0 1 ∧
      a ∈ Metric.ball 0 1 ∧
      IsHyperbolicHarmonic (fun x : EuclideanSpace ℝ (Fin 3) ↦ hyperbolicPoissonKernel x e₀) ∧
      hyperbolicPoissonKernel a e₀ = 9 ∧
      gradient (fun x : EuclideanSpace ℝ (Fin 3) ↦ hyperbolicPoissonKernel x e₀) 0 = (4 : ℝ) • e₀ ∧
      ∫ η : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, hyperbolicPoissonKernel a η
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)) = 1 := by
  intro e₀ a
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₀ : e₀ ∈ Metric.sphere 0 1 := by rw [mem_sphere_zero_iff_norm, he₀_norm]
  have ha_norm : ‖a‖ = 1 / 2 := by
    dsimp only [a]; rw [norm_smul, he₀_norm, mul_one, Real.norm_eq_abs]; norm_num
  have ha : a ∈ Metric.ball 0 1 := by rw [mem_ball_zero_iff, ha_norm]; norm_num
  have hsub_norm : ‖a - e₀‖ = 1 / 2 := by
    have hdiff : a - e₀ = (-(1 / 2 : ℝ)) • e₀ := by
      dsimp only [a]; nth_rw 2 [← one_smul ℝ e₀]; rw [← sub_smul]; norm_num
    rw [hdiff, norm_smul, he₀_norm, mul_one, Real.norm_eq_abs]; norm_num
  have hval : hyperbolicPoissonKernel a e₀ = 9 := by
    rw [hyperbolicPoissonKernel_def, ha_norm, hsub_norm]; norm_num
  have hgrad : gradient (fun x : EuclideanSpace ℝ (Fin 3) ↦ hyperbolicPoissonKernel x e₀) 0 =
      (4 : ℝ) • e₀ := by
    rw [gradient_hyperbolicPoissonKernel_zero he₀]; norm_num
  exact ⟨he₀, ha, isHyperbolicHarmonic_hyperbolicPoissonKernel he₀, hval, hgrad,
    integral_hyperbolicPoissonKernel ha⟩

/-- Three-dimensional negative witness: the squared norm `x ↦ ‖x‖²` on `EuclideanSpace ℝ (Fin 3)`
is not hyperbolic harmonic (`Δ_h (‖·‖²) 0 = 6 ≠ 0`). -/
theorem not_isHyperbolicHarmonic_norm_sq_fin_three :
    ¬ IsHyperbolicHarmonic (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x‖ ^ 2) := by
  intro h
  have h0 := h.2 0 (mem_ball_self zero_lt_one)
  rw [hyperbolicLaplacian_norm_sq] at h0
  norm_num at h0

end Witnesses

end Real

end
