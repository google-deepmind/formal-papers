module

public import PaperLib.Probability.Diffusion.MartingaleProblem
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.HopfRinow
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.Probability.Martingale.Basic
import TauCeti.Probability.Process.Progressive

/-!
# Riemannian Brownian Motion, Explosion Time, and Geodesic Ball Volume

This module develops the Stroock–Varadhan martingale-problem formulation of exploding and global
Riemannian Brownian motion on $C^2$ Riemannian manifolds, the explosion time on the Alexandroff
one-point compactification, stochastic completeness across sample-space universes, geodesic ball
Riemannian volume under Hopf–Rinow completeness, unconditional non-explosion on compact manifolds,
stochastic completeness of subsingleton manifolds, the realization of filtered real Brownian motion
as Riemannian Brownian motion on $\mathbb{R}$, and analytical sharpness and clamped-logarithm
reduction properties for Grigor'yan's volume-growth integral. Every result in this module is proved
under standard Lean axioms.

## Main declarations

* `ProbabilityTheory.onePointZeroExt`, `ProbabilityTheory.continuous_onePointZeroExt`,
  `ProbabilityTheory.exists_abs_onePointZeroExt_le`: zero-at-infinity extension on `OnePoint X`,
  continuity, and uniform boundedness for continuous compactly supported functions.
* `ProbabilityTheory.halfLaplaceBeltrami`, `ProbabilityTheory.smoothCompactSupportDomain`,
  `ProbabilityTheory.onePointHalfLaplaceBeltrami`: the Riemannian Brownian generator
  $\frac{1}{2}\Delta_M$, smooth compactly supported observable domain $C^\infty_{\mathrm{c}}(M)$,
  and its one-point extension.
* `ProbabilityTheory.explosionTime`, `ProbabilityTheory.IsExplodingRiemannianBrownianMotion`,
  `ProbabilityTheory.IsRiemannianBrownianMotion`,
  `ProbabilityTheory.IsRiemannianBrownianMotion.toIsExplodingRiemannianBrownianMotion`,
  `ProbabilityTheory.IsStochasticallyComplete`,
  `ProbabilityTheory.IsStochasticallyComplete.ae_explosionTime_eq_top`: explosion time on
  `OnePoint M`, exploding and global Riemannian Brownian motion predicates, stochastic
  completeness, and sample-space universe transfer.
* `ProbabilityTheory.geodesicBallVolume`,
  `ProbabilityTheory.riemannianVolume_ball_lt_top_of_isGeodesicallyCompleteAt`,
  `ProbabilityTheory.geodesicBallVolume_mono_of_isGeodesicallyCompleteAt`,
  `ProbabilityTheory.geodesicBallVolume_pos_of_isGeodesicallyCompleteAt`,
  `ProbabilityTheory.riemannianVolume_euclidean_eq_volume`,
  `ProbabilityTheory.geodesicBallVolume_euclidean`: geodesic ball Riemannian volume, Hopf–Rinow
  finiteness, monotonicity, positivity, and Euclidean identification.
* `ProbabilityTheory.ae_explosionTime_eq_top_of_compactSpace`,
  `ProbabilityTheory.isStochasticallyComplete_of_subsingleton`,
  `ProbabilityTheory.isStochasticallyComplete_euclidean_zero`,
  `ProbabilityTheory.isRiemannianBrownianMotion_add_preBrownian`,
  `ProbabilityTheory.isRiemannianBrownianMotion_real_of_preBrownian`: unconditional base cases on
  compact manifolds, subsingleton manifolds, and flat $\mathbb{R}$.
* `ProbabilityTheory.not_intervalIntegrable_grigoryan_pole`,
  `ProbabilityTheory.integral_div_max_log_exp_cube_le`,
  `ProbabilityTheory.not_tendsto_integral_div_max_log_exp_cube`,
  `ProbabilityTheory.tendsto_integral_div_max_log_one_of_tendsto_integral_div_log`: super-quadratic
  Azencott volume-profile sharpness and clamped-logarithm reduction for Grigor'yan's integral.

## References

* Karen Habermann, Emmanuel Hartman, *Brownian motion on spaces of discrete regular curves*,
  arXiv:2510.24593 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace ProbabilityTheory

open Bundle Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Manifold NNReal OnePoint Topology

section OnePointExtension

/-- Extends a real-valued function $f : X \to \mathbb{R}$ to the Alexandroff one-point
compactification `OnePoint X` by setting its value at $\infty$ to $0$. -/
def onePointZeroExt {X : Type*} (f : X → ℝ) : OnePoint X → ℝ :=
  fun z ↦ z.elim 0 f

theorem onePointZeroExt_def {X : Type*} (f : X → ℝ) :
    onePointZeroExt f = fun z ↦ z.elim 0 f := by rfl

@[simp, grind =]
theorem onePointZeroExt_coe {X : Type*} (f : X → ℝ) (x : X) :
    onePointZeroExt f (x : OnePoint X) = f x := by rfl

@[simp, grind =]
theorem onePointZeroExt_infty {X : Type*} (f : X → ℝ) :
    onePointZeroExt f OnePoint.infty = 0 := by rfl

/-- Restricting `ProbabilityTheory.onePointZeroExt` along the inclusion `X → OnePoint X` recovers
the original function. -/
theorem onePointZeroExt_comp_coe {X : Type*} (f : X → ℝ) :
    (fun x : X ↦ onePointZeroExt f (x : OnePoint X)) = f := by rfl

@[simp]
theorem onePointZeroExt_zero {X : Type*} :
    onePointZeroExt (0 : X → ℝ) = 0 := by
  ext z; induction z using OnePoint.rec <;> rfl

theorem onePointZeroExt_add {X : Type*} (f g : X → ℝ) :
    onePointZeroExt (f + g) = onePointZeroExt f + onePointZeroExt g := by
  ext z; induction z using OnePoint.rec <;> simp [onePointZeroExt_def]

theorem onePointZeroExt_smul {X : Type*} (c : ℝ) (f : X → ℝ) :
    onePointZeroExt (c • f) = c • onePointZeroExt f := by
  ext z; induction z using OnePoint.rec <;> simp [onePointZeroExt_def]

/-- If $f : X \to \mathbb{R}$ is continuous with compact topological support, then its
zero-at-infinity extension is continuous on `OnePoint X`. -/
theorem continuous_onePointZeroExt {X : Type*} [TopologicalSpace X] {f : X → ℝ}
    (hcont : Continuous f) (hsupp : HasCompactSupport f) :
    Continuous (onePointZeroExt f) := by
  rw [OnePoint.continuous_iff]
  refine ⟨?_, hcont⟩
  rw [onePointZeroExt_infty]
  have hmem : (tsupport f)ᶜ ∈ coclosedCompact X :=
    hasBasis_coclosedCompact.mem_iff.mpr ⟨tsupport f, ⟨isClosed_tsupport f, hsupp⟩, Subset.rfl⟩
  exact tendsto_const_nhds.congr'
    (Eventually.mono hmem fun x hx ↦ (image_eq_zero_of_notMem_tsupport hx).symm)

/-- Every continuous compactly supported function on $X$ extends to a uniformly bounded function on
`OnePoint X`. -/
theorem exists_abs_onePointZeroExt_le {X : Type*} [TopologicalSpace X] {f : X → ℝ}
    (hcont : Continuous f) (hsupp : HasCompactSupport f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : OnePoint X, |onePointZeroExt f z| ≤ C := by
  have hc : ContinuousOn (onePointZeroExt f) (univ : Set (OnePoint X)) :=
    (continuous_onePointZeroExt hcont hsupp).continuousOn
  obtain ⟨C, hC⟩ := IsCompact.exists_bound_of_continuousOn isCompact_univ hc
  refine ⟨max C 0, le_max_right C 0, fun z ↦ ?_⟩
  have hz : |onePointZeroExt f z| ≤ C := by simpa [Real.norm_eq_abs] using hC z (mem_univ z)
  exact hz.trans (le_max_left C 0)

end OnePointExtension

section HalfLaplaceBeltrami

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H]

/-- The Riemannian Brownian generator $\frac{1}{2}\Delta_M$ on a $C^2$ Riemannian manifold with
$C^1$ metric tensor. -/
noncomputable def halfLaplaceBeltrami (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    (f : M → ℝ) (x : M) : ℝ :=
  (1 / 2 : ℝ) * TauCeti.Manifold.laplaceBeltrami I f x

theorem halfLaplaceBeltrami_def (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    (f : M → ℝ) :
    halfLaplaceBeltrami I f = fun x ↦ (1 / 2 : ℝ) * TauCeti.Manifold.laplaceBeltrami I f x := by
  rfl

@[simp, grind =]
theorem halfLaplaceBeltrami_apply (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    (f : M → ℝ) (x : M) :
    halfLaplaceBeltrami I f x = (1 / 2 : ℝ) * TauCeti.Manifold.laplaceBeltrami I f x := by rfl

theorem halfLaplaceBeltrami_const (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    (c : ℝ) (x : M) :
    halfLaplaceBeltrami I (fun _ : M ↦ c) x = 0 := by
  simp [halfLaplaceBeltrami_apply, TauCeti.Manifold.laplaceBeltrami_const]

theorem halfLaplaceBeltrami_zero (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    (x : M) :
    halfLaplaceBeltrami I (0 : M → ℝ) x = 0 := by
  simp [halfLaplaceBeltrami_apply, TauCeti.Manifold.laplaceBeltrami_zero]

theorem halfLaplaceBeltrami_add {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    {f g : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 2 f) (hg : ContMDiff I 𝓘(ℝ) 2 g) (x : M) :
    halfLaplaceBeltrami I (f + g) x = halfLaplaceBeltrami I f x + halfLaplaceBeltrami I g x := by
  rw [halfLaplaceBeltrami_apply, TauCeti.Manifold.laplaceBeltrami_add I hf hg, mul_add]
  rfl

theorem halfLaplaceBeltrami_smul {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    (c : ℝ) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 2 f) (x : M) :
    halfLaplaceBeltrami I (c • f) x = c * halfLaplaceBeltrami I f x := by
  rw [halfLaplaceBeltrami_apply, TauCeti.Manifold.laplaceBeltrami_smul I c hf,
    halfLaplaceBeltrami_apply]
  ring

theorem halfLaplaceBeltrami_neg {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 2 f) (x : M) :
    halfLaplaceBeltrami I (-f) x = -halfLaplaceBeltrami I f x := by
  rw [halfLaplaceBeltrami_apply, TauCeti.Manifold.laplaceBeltrami_neg I hf, mul_neg]
  rfl

theorem halfLaplaceBeltrami_sub {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    {f g : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 2 f) (hg : ContMDiff I 𝓘(ℝ) 2 g) (x : M) :
    halfLaplaceBeltrami I (f - g) x = halfLaplaceBeltrami I f x - halfLaplaceBeltrami I g x := by
  rw [halfLaplaceBeltrami_apply, TauCeti.Manifold.laplaceBeltrami_sub I hf hg, mul_sub]
  rfl

/-- Continuity of $\frac{1}{2}\Delta_M f$ for $f \in C^2(M)$. -/
theorem continuous_halfLaplaceBeltrami {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 2 f) :
    Continuous (halfLaplaceBeltrami I f) :=
  continuous_const.mul (TauCeti.Manifold.continuous_laplaceBeltrami hf)

/-- Preservation of compact topological support under $\frac{1}{2}\Delta_M$. -/
theorem HasCompactSupport.halfLaplaceBeltrami {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    {f : M → ℝ} (hf : HasCompactSupport f) :
    HasCompactSupport (ProbabilityTheory.halfLaplaceBeltrami I f) := by
  rw [show ProbabilityTheory.halfLaplaceBeltrami I f =
    (1 / 2 : ℝ) • TauCeti.Manifold.laplaceBeltrami I f from rfl]
  exact (HasCompactSupport.laplaceBeltrami I hf).smul_left

/-- The test observable domain $C^\infty_{\mathrm{c}}(M)$ of smooth compactly supported real-valued
functions on a manifold $M$. -/
def smoothCompactSupportDomain {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] (I : ModelWithCorners ℝ E' H') (M : Type*)
    [TopologicalSpace M] [ChartedSpace H' M] : Set (M → ℝ) :=
  {f | ContMDiff I 𝓘(ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) f ∧ HasCompactSupport f}

theorem smoothCompactSupportDomain_def {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] (I : ModelWithCorners ℝ E' H') (M : Type*)
    [TopologicalSpace M] [ChartedSpace H' M] :
    smoothCompactSupportDomain I M =
      {f | ContMDiff I 𝓘(ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) f ∧ HasCompactSupport f} := by rfl

@[simp, grind =]
theorem mem_smoothCompactSupportDomain_iff {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I : ModelWithCorners ℝ E' H'} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H' M] {f : M → ℝ} :
    f ∈ smoothCompactSupportDomain I M ↔
      ContMDiff I 𝓘(ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) f ∧ HasCompactSupport f := by rfl

theorem zero_mem_smoothCompactSupportDomain {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H'] (I : ModelWithCorners ℝ E' H')
    (M : Type*) [TopologicalSpace M] [ChartedSpace H' M] :
    (0 : M → ℝ) ∈ smoothCompactSupportDomain I M :=
  mem_smoothCompactSupportDomain_iff.mpr ⟨contMDiff_const, HasCompactSupport.zero⟩

theorem add_mem_smoothCompactSupportDomain {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I : ModelWithCorners ℝ E' H'} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H' M] {f g : M → ℝ}
    (hf : f ∈ smoothCompactSupportDomain I M) (hg : g ∈ smoothCompactSupportDomain I M) :
    f + g ∈ smoothCompactSupportDomain I M := by
  rw [mem_smoothCompactSupportDomain_iff] at hf hg ⊢
  exact ⟨hf.1.add hg.1, hf.2.add hg.2⟩

theorem smul_mem_smoothCompactSupportDomain {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H'] {I : ModelWithCorners ℝ E' H'}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] (c : ℝ) {f : M → ℝ}
    (hf : f ∈ smoothCompactSupportDomain I M) :
    c • f ∈ smoothCompactSupportDomain I M := by
  rw [mem_smoothCompactSupportDomain_iff] at hf ⊢
  exact ⟨show ContMDiff I 𝓘(ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x ↦ c * f x) from
    contMDiff_const.mul hf.1, hf.2.smul_left⟩

theorem neg_mem_smoothCompactSupportDomain {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I : ModelWithCorners ℝ E' H'} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H' M] {f : M → ℝ}
    (hf : f ∈ smoothCompactSupportDomain I M) :
    -f ∈ smoothCompactSupportDomain I M := by
  simpa [neg_one_smul] using smul_mem_smoothCompactSupportDomain (-1) hf

theorem sub_mem_smoothCompactSupportDomain {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I : ModelWithCorners ℝ E' H'} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H' M] {f g : M → ℝ}
    (hf : f ∈ smoothCompactSupportDomain I M) (hg : g ∈ smoothCompactSupportDomain I M) :
    f - g ∈ smoothCompactSupportDomain I M :=
  sub_eq_add_neg f g ▸ add_mem_smoothCompactSupportDomain hf (neg_mem_smoothCompactSupportDomain hg)

/-- One-point compactification extension of $\frac{1}{2}\Delta_M$, acting on
$g : \mathrm{OnePoint}\,M \to \mathbb{R}$ by restricting to $M$, applying
`ProbabilityTheory.halfLaplaceBeltrami`, and extending by $0$ at $\infty$. -/
noncomputable def onePointHalfLaplaceBeltrami (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    (g : OnePoint M → ℝ) : OnePoint M → ℝ :=
  onePointZeroExt (halfLaplaceBeltrami I (fun x : M ↦ g (x : OnePoint M)))

theorem onePointHalfLaplaceBeltrami_def (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    (g : OnePoint M → ℝ) :
    onePointHalfLaplaceBeltrami I g =
      onePointZeroExt (halfLaplaceBeltrami I (fun x : M ↦ g (x : OnePoint M))) := by rfl

@[simp, grind =]
theorem onePointHalfLaplaceBeltrami_coe (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    (g : OnePoint M → ℝ) (x : M) :
    onePointHalfLaplaceBeltrami I g (x : OnePoint M) =
      halfLaplaceBeltrami I (fun y : M ↦ g (y : OnePoint M)) x := by rfl

@[simp, grind =]
theorem onePointHalfLaplaceBeltrami_infty (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    (g : OnePoint M → ℝ) :
    onePointHalfLaplaceBeltrami I g OnePoint.infty = 0 := by rfl

@[simp]
theorem onePointHalfLaplaceBeltrami_onePointZeroExt (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    (f : M → ℝ) :
    onePointHalfLaplaceBeltrami I (onePointZeroExt f) =
      onePointZeroExt (halfLaplaceBeltrami I f) := by
  rw [onePointHalfLaplaceBeltrami_def, onePointZeroExt_comp_coe]

end HalfLaplaceBeltrami

section ExplosionAndBrownianMotion

/-- Explosion time $\zeta^X(\omega) = \inf \{t \in [0, \infty) : X_t(\omega) = \infty\}$ in
$[0, \infty]$ of a trajectory taking values in `OnePoint M`. -/
noncomputable def explosionTime {M Ω : Type*} (X : ℝ≥0 → Ω → OnePoint M) (ω : Ω) : ℝ≥0∞ :=
  sInf {(t : ℝ≥0∞) | ∃ s : ℝ≥0, (s : ℝ≥0∞) = t ∧ X s ω = OnePoint.infty}

theorem explosionTime_def {M Ω : Type*} (X : ℝ≥0 → Ω → OnePoint M) :
    explosionTime X =
      fun ω ↦ sInf {(t : ℝ≥0∞) | ∃ s : ℝ≥0, (s : ℝ≥0∞) = t ∧ X s ω = OnePoint.infty} := by rfl

@[grind =]
theorem explosionTime_apply {M Ω : Type*} (X : ℝ≥0 → Ω → OnePoint M) (ω : Ω) :
    explosionTime X ω =
      sInf {(t : ℝ≥0∞) | ∃ s : ℝ≥0, (s : ℝ≥0∞) = t ∧ X s ω = OnePoint.infty} := by rfl

theorem explosionTime_le_of_eq_infty {M Ω : Type*} {X : ℝ≥0 → Ω → OnePoint M} {ω : Ω}
    {s : ℝ≥0} (h : X s ω = OnePoint.infty) :
    explosionTime X ω ≤ (s : ℝ≥0∞) :=
  sInf_le ⟨s, rfl, h⟩

/-- The explosion time equals $\infty$ if and only if the trajectory never visits the cemetery
point $\infty$. -/
@[simp]
theorem explosionTime_eq_top_iff {M Ω : Type*} {X : ℝ≥0 → Ω → OnePoint M} {ω : Ω} :
    explosionTime X ω = ⊤ ↔ ∀ t : ℝ≥0, X t ω ≠ OnePoint.infty := by
  rw [explosionTime_apply, sInf_eq_top]
  constructor
  · intro h t hX
    exact ENNReal.coe_ne_top (h (t : ℝ≥0∞) ⟨t, rfl, hX⟩)
  · rintro h _ ⟨t, rfl, hX⟩
    exact False.elim (h t hX)

/-- Strictly before the explosion time, the trajectory lies in $M$. -/
theorem ne_infty_of_lt_explosionTime {M Ω : Type*} {X : ℝ≥0 → Ω → OnePoint M} {ω : Ω}
    {t : ℝ≥0} (ht : (t : ℝ≥0∞) < explosionTime X ω) :
    X t ω ≠ OnePoint.infty :=
  fun h ↦ (explosionTime_le_of_eq_infty h).not_gt ht

/-- For a continuous trajectory absorbed at $\infty$, $X_t(\omega) = \infty$ holds at every finite
time $t \ge \zeta^X(\omega)$. -/
theorem eq_infty_of_explosionTime_le {M Ω : Type*} [TopologicalSpace M]
    {X : ℝ≥0 → Ω → OnePoint M} {ω : Ω} {t : ℝ≥0}
    (hcont : Continuous (fun u : ℝ≥0 ↦ X u ω))
    (habs : ∀ ⦃s u : ℝ≥0⦄, s ≤ u → X s ω = OnePoint.infty → X u ω = OnePoint.infty)
    (hle : explosionTime X ω ≤ (t : ℝ≥0∞)) :
    X t ω = OnePoint.infty := by
  let seq : ℕ → ℝ≥0 := fun n ↦ t + ⟨1 / (n + 1 : ℝ), by positivity⟩
  have hseq_infty : ∀ n : ℕ, X (seq n) ω = OnePoint.infty := fun n ↦ by
    have hlt : explosionTime X ω < (seq n : ℝ≥0∞) :=
      hle.trans_lt (ENNReal.coe_lt_coe.mpr (lt_add_of_pos_right t
        (Nonneg.mk_lt_mk.mpr (by positivity))))
    obtain ⟨_, ⟨s, rfl, hs⟩, hslt⟩ := sInf_lt_iff.mp hlt
    exact habs (ENNReal.coe_lt_coe.mp hslt).le hs
  have htend : Tendsto seq atTop (𝓝 t) := by
    rw [← NNReal.tendsto_coe]
    have hlim : Tendsto (fun n : ℕ ↦ (t : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 ((t : ℝ) + 0)) :=
      tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [add_zero] at hlim
    exact hlim
  have hclosed : IsClosed ((fun u : ℝ≥0 ↦ X u ω) ⁻¹' ({OnePoint.infty} : Set (OnePoint M))) :=
    OnePoint.isClosed_infty.preimage hcont
  exact hclosed.mem_of_tendsto htend (Eventually.of_forall hseq_infty)

/-- Any process taking values in $M$ (embedded into `OnePoint M`) has infinite explosion time
everywhere. -/
@[simp]
theorem explosionTime_coe {M Ω : Type*} (B : ℝ≥0 → Ω → M) (ω : Ω) :
    explosionTime (fun t ω ↦ (B t ω : OnePoint M)) ω = ⊤ :=
  explosionTime_eq_top_iff.mpr fun _ ↦ OnePoint.coe_ne_infty _

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H]

/-- An exploding Riemannian Brownian motion started at $x \in M$ is a `OnePoint M`-valued process
under a probability measure $P$ with almost surely continuous paths started at $x$ and absorbed at
$\infty$, adapted on $C^\infty_{\mathrm{c}}(M)$ and solving the Stroock–Varadhan martingale problem
for $(\frac{1}{2}\Delta_M, C^\infty_{\mathrm{c}}(M))$ on `OnePoint M`. -/
def IsExplodingRiemannianBrownianMotion (I : ModelWithCorners ℝ E H)
    {M : Type*} {Ω : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    {mΩ : MeasurableSpace Ω} (x : M) (ℱ : Filtration ℝ≥0 mΩ)
    (X : ℝ≥0 → Ω → OnePoint M) (P : Measure Ω) : Prop :=
  IsProbabilityMeasure P ∧
    (∀ᵐ ω ∂P, X 0 ω = (x : OnePoint M)) ∧
    (∀ᵐ ω ∂P, Continuous (fun t : ℝ≥0 ↦ X t ω)) ∧
    (∀ᵐ ω ∂P, ∀ ⦃s t : ℝ≥0⦄, s ≤ t → X s ω = OnePoint.infty → X t ω = OnePoint.infty) ∧
    (∀ ⦃f : M → ℝ⦄, f ∈ smoothCompactSupportDomain I M →
      StronglyAdapted ℱ (fun t ω ↦ onePointZeroExt f (X t ω))) ∧
    IsMartingaleProblemSolution (onePointHalfLaplaceBeltrami I)
      (onePointZeroExt '' smoothCompactSupportDomain I M) ℱ X P

@[simp, grind =]
theorem isExplodingRiemannianBrownianMotion_iff {I : ModelWithCorners ℝ E H}
    {M : Type*} {Ω : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    {mΩ : MeasurableSpace Ω} {x : M} {ℱ : Filtration ℝ≥0 mΩ}
    {X : ℝ≥0 → Ω → OnePoint M} {P : Measure Ω} :
    IsExplodingRiemannianBrownianMotion I x ℱ X P ↔
      IsProbabilityMeasure P ∧
        (∀ᵐ ω ∂P, X 0 ω = (x : OnePoint M)) ∧
        (∀ᵐ ω ∂P, Continuous (fun t : ℝ≥0 ↦ X t ω)) ∧
        (∀ᵐ ω ∂P, ∀ ⦃s t : ℝ≥0⦄, s ≤ t → X s ω = OnePoint.infty → X t ω = OnePoint.infty) ∧
        (∀ ⦃f : M → ℝ⦄, f ∈ smoothCompactSupportDomain I M →
          StronglyAdapted ℱ (fun t ω ↦ onePointZeroExt f (X t ω))) ∧
        IsMartingaleProblemSolution (onePointHalfLaplaceBeltrami I)
          (onePointZeroExt '' smoothCompactSupportDomain I M) ℱ X P := by rfl

/-- A global Riemannian Brownian motion started at $x \in M$ is an $M$-valued process under a
probability measure $P$ with almost surely continuous paths started at $x$, adapted on
$C^\infty_{\mathrm{c}}(M)$ and solving the Stroock–Varadhan martingale problem for
$(\frac{1}{2}\Delta_M, C^\infty_{\mathrm{c}}(M))$. -/
def IsRiemannianBrownianMotion (I : ModelWithCorners ℝ E H)
    {M : Type*} {Ω : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    {mΩ : MeasurableSpace Ω} (x : M) (ℱ : Filtration ℝ≥0 mΩ)
    (B : ℝ≥0 → Ω → M) (P : Measure Ω) : Prop :=
  IsProbabilityMeasure P ∧
    (∀ᵐ ω ∂P, B 0 ω = x) ∧
    (∀ᵐ ω ∂P, Continuous (fun t : ℝ≥0 ↦ B t ω)) ∧
    (∀ ⦃f : M → ℝ⦄, f ∈ smoothCompactSupportDomain I M →
      StronglyAdapted ℱ (fun t ω ↦ f (B t ω))) ∧
    IsMartingaleProblemSolution (halfLaplaceBeltrami I)
      (smoothCompactSupportDomain I M) ℱ B P

@[simp, grind =]
theorem isRiemannianBrownianMotion_iff {I : ModelWithCorners ℝ E H}
    {M : Type*} {Ω : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    {mΩ : MeasurableSpace Ω} {x : M} {ℱ : Filtration ℝ≥0 mΩ}
    {B : ℝ≥0 → Ω → M} {P : Measure Ω} :
    IsRiemannianBrownianMotion I x ℱ B P ↔
      IsProbabilityMeasure P ∧
        (∀ᵐ ω ∂P, B 0 ω = x) ∧
        (∀ᵐ ω ∂P, Continuous (fun t : ℝ≥0 ↦ B t ω)) ∧
        (∀ ⦃f : M → ℝ⦄, f ∈ smoothCompactSupportDomain I M →
          StronglyAdapted ℱ (fun t ω ↦ f (B t ω))) ∧
        IsMartingaleProblemSolution (halfLaplaceBeltrami I)
          (smoothCompactSupportDomain I M) ℱ B P := by rfl

/-- Every global `ProbabilityTheory.IsRiemannianBrownianMotion` lifts along the inclusion
`M → OnePoint M` to an `ProbabilityTheory.IsExplodingRiemannianBrownianMotion` with infinite
explosion time. -/
theorem IsRiemannianBrownianMotion.toIsExplodingRiemannianBrownianMotion
    {I : ModelWithCorners ℝ E H} {M : Type*} {Ω : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    {mΩ : MeasurableSpace Ω} {x : M} {ℱ : Filtration ℝ≥0 mΩ}
    {B : ℝ≥0 → Ω → M} {P : Measure Ω}
    (hB : IsRiemannianBrownianMotion I x ℱ B P) :
    IsExplodingRiemannianBrownianMotion I x ℱ (fun t ω ↦ (B t ω : OnePoint M)) P := by
  rcases hB with ⟨hP, h0, hcont, hadp, hsol⟩
  refine ⟨hP, h0.mono fun _ h ↦ congrArg OnePoint.some h,
    hcont.mono fun _ h ↦ OnePoint.continuous_coe.comp h,
    ae_of_all _ fun _ _ _ _ h ↦ False.elim (OnePoint.coe_ne_infty _ h),
    fun f hf ↦ hadp hf, ?_⟩
  refine hsol.map ((↑) : M → OnePoint M) ?_ ?_
  · rintro _ ⟨f, hf, rfl⟩
    exact hf
  · rintro _ ⟨f, _, rfl⟩
    ext y
    simp [Function.comp_apply]
    rfl

/-- A $C^2$ Riemannian manifold $(M, g)$ is stochastically complete if from every starting point
$x \in M$ there exists a global Riemannian Brownian motion on a probability space in $M$'s universe
and every exploding Riemannian Brownian motion started at $x$ has almost surely infinite explosion
time. -/
def IsStochasticallyComplete.{u} (I : ModelWithCorners ℝ E H) (M : Type u)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] : Prop :=
  ∀ x : M,
    (∃ (Ω : Type u) (mΩ : MeasurableSpace Ω) (P : Measure Ω)
      (ℱ : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → M),
      IsRiemannianBrownianMotion I x ℱ B P) ∧
    (∀ {Ω : Type u} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
      (ℱ : Filtration ℝ≥0 mΩ) (X : ℝ≥0 → Ω → OnePoint M),
      IsExplodingRiemannianBrownianMotion I x ℱ X P →
      ∀ᵐ ω ∂P, explosionTime X ω = ⊤)

@[simp, grind =]
theorem isStochasticallyComplete_iff.{u} {I : ModelWithCorners ℝ E H} {M : Type u}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] :
    IsStochasticallyComplete I M ↔
      ∀ x : M,
        (∃ (Ω : Type u) (mΩ : MeasurableSpace Ω) (P : Measure Ω)
          (ℱ : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → M),
          IsRiemannianBrownianMotion I x ℱ B P) ∧
        (∀ {Ω : Type u} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
          (ℱ : Filtration ℝ≥0 mΩ) (X : ℝ≥0 → Ω → OnePoint M),
          IsExplodingRiemannianBrownianMotion I x ℱ X P →
          ∀ᵐ ω ∂P, explosionTime X ω = ⊤) := by rfl

private lemma ae_map_completion_coinduced {Ω' Ω : Type*} {mΩ' : MeasurableSpace Ω'}
    (P' : Measure Ω') (Φ : Ω' → Ω) {Q : Ω → Prop}
    (hQ : ∀ᵐ ω' ∂P', Q (Φ ω')) :
    ∀ᵐ ω ∂(@Measure.map Ω' Ω (@NullMeasurableSpace.instMeasurableSpace Ω' mΩ' P')
      (MeasurableSpace.map Φ (@NullMeasurableSpace.instMeasurableSpace Ω' mΩ' P')) Φ
      P'.completion), Q ω := by
  let mComp : MeasurableSpace Ω' := @NullMeasurableSpace.instMeasurableSpace Ω' mΩ' P'
  let mΩ : MeasurableSpace Ω := MeasurableSpace.map Φ mComp
  let P : @Measure Ω mΩ := @Measure.map Ω' Ω mComp mΩ Φ P'.completion
  have hΦ : @Measurable Ω' Ω mComp mΩ Φ := fun _ hs ↦ hs
  have hnull : P' (Φ ⁻¹' {ω : Ω | ¬ Q ω}) = 0 := hQ
  have hmS : @MeasurableSet Ω mΩ {ω : Ω | ¬ Q ω} := NullMeasurableSet.of_null hnull
  change P {ω : Ω | ¬ Q ω} = 0
  rw [@Measure.map_apply Ω' Ω mComp mΩ P'.completion Φ hΦ _ hmS]
  exact hnull

/-- Universe-polymorphic non-explosion transfer: on a stochastically complete Riemannian manifold
`M : Type u`, every `ProbabilityTheory.IsExplodingRiemannianBrownianMotion` on a filtered sample
space `Ω' : Type v` in any universe `v` has almost surely infinite explosion time. -/
theorem IsStochasticallyComplete.ae_explosionTime_eq_top.{u, v}
    {I : ModelWithCorners ℝ E H} {M : Type u}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    (hSC : IsStochasticallyComplete I M)
    {Ω' : Type v} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'}
    {ℱ' : Filtration ℝ≥0 mΩ'} {X' : ℝ≥0 → Ω' → OnePoint M} {x : M}
    (hX' : IsExplodingRiemannianBrownianMotion I x ℱ' X' P') :
    ∀ᵐ ω' ∂P', explosionTime X' ω' = ⊤ := by
  rcases hX' with ⟨hP', h0', hcont', habs', hadp', hsol'⟩
  let Ω : Type u := ℝ≥0 → OnePoint M
  let Φ : Ω' → Ω := fun ω' t ↦ X' t ω'
  let mComp : MeasurableSpace Ω' := @NullMeasurableSpace.instMeasurableSpace Ω' mΩ' P'
  have hm_le : mΩ' ≤ mComp := fun _ hs ↦ hs.nullMeasurableSet
  let mΩ : MeasurableSpace Ω := MeasurableSpace.map Φ mComp
  let _ : MeasurableSpace Ω := mΩ
  let P_comp : @Measure Ω' mComp := P'.completion
  have htrim : P_comp.trim hm_le = P' :=
    @Measure.ext Ω' mΩ' _ _ fun s hs ↦ trim_measurableSet_eq hm_le hs
  have hΦ : @Measurable Ω' Ω mComp mΩ Φ := fun _ hs ↦ hs
  let P : Measure Ω := @Measure.map Ω' Ω mComp mΩ Φ P_comp
  have hP_prob : IsProbabilityMeasure P :=
    ⟨by
      rw [@Measure.map_apply Ω' Ω mComp mΩ P_comp Φ hΦ univ MeasurableSet.univ, preimage_univ]
      exact hP'.measure_univ⟩
  let ℱ : Filtration ℝ≥0 mΩ :=
    { seq := fun t ↦ MeasurableSpace.map Φ (ℱ' t)
      mono' := fun s t hst _ hA ↦ ℱ'.mono hst _ hA
      le' := fun t _ hA ↦ hm_le _ (ℱ'.le t _ hA) }
  let X : ℝ≥0 → Ω → OnePoint M := fun t ω ↦ ω t
  have hX_expl : IsExplodingRiemannianBrownianMotion I x ℱ X P := by
    refine ⟨hP_prob,
      ae_map_completion_coinduced P' Φ h0',
      ae_map_completion_coinduced P' Φ hcont',
      ae_map_completion_coinduced P' Φ habs', ?_, ?_⟩
    · intro f hf t
      have hm : Measurable[ℱ' t] (fun ω' ↦ onePointZeroExt f (X' t ω')) :=
        (hadp' hf t).measurable
      exact (show Measurable[ℱ t] (fun ω : Ω ↦ onePointZeroExt f (X t ω)) from
        fun _ hs ↦ hm hs).stronglyMeasurable
    · intro g hg
      refine ⟨fun t ↦ ae_map_completion_coinduced P' Φ (hsol'.intervalIntegrable hg t), ?_⟩
      have hM' := hsol'.martingale_dynkinProcess hg
      let D : ℝ≥0 → Ω → ℝ := dynkinProcess (onePointHalfLaplaceBeltrami I) X g
      let D' : ℝ≥0 → Ω' → ℝ := dynkinProcess (onePointHalfLaplaceBeltrami I) X' g
      have hD_comp : ∀ t, D t ∘ Φ = D' t := fun _ ↦ rfl
      have hD_adp : StronglyAdapted ℱ D := fun t ↦ by
        have hm : Measurable[ℱ' t] (D' t) := (hM'.stronglyMeasurable t).measurable
        exact (show Measurable[ℱ t] (D t) from fun _ hs ↦ hm hs).stronglyMeasurable
      have hD_int : ∀ t : ℝ≥0, Integrable (D t) P := fun t ↦ by
        have hD_meas : Measurable (D t) := ((hD_adp t).mono (ℱ.le t)).measurable
        rw [integrable_map_measure hD_meas.aestronglyMeasurable hΦ.aemeasurable, hD_comp t]
        have hsm : StronglyMeasurable[mΩ'] (D' t) := (hM'.stronglyMeasurable t).mono (ℱ'.le t)
        have hsm_enorm : Measurable[mΩ'] (fun ω' ↦ ‖D' t ω'‖ₑ) :=
          fun _ hs ↦ hsm.measurable (continuous_eNorm.measurable hs)
        have hfin : HasFiniteIntegral (D' t) P_comp := by
          rw [hasFiniteIntegral_iff_eNorm, ← lintegral_trim hm_le hsm_enorm, htrim]
          exact (hM'.integrable t).2
        exact ⟨(hsm.mono hm_le).aestronglyMeasurable, hfin⟩
      refine (hD_adp.martingale_iff_setIntegral_eq hD_int).mpr fun s t hst A hA ↦ ?_
      have hA' : MeasurableSet[ℱ' s] (Φ ⁻¹' A) := hA
      have hA_mΩ : MeasurableSet A := ℱ.le s A hA
      have hset_eq : ∀ r : ℝ≥0, ∫ ω in A, D r ω ∂P = ∫ ω' in Φ ⁻¹' A, D' r ω' ∂P' := fun r ↦ by
        have hmeas_r : Measurable (D r) := ((hD_adp r).mono (ℱ.le r)).measurable
        rw [setIntegral_map hA_mΩ hmeas_r.aestronglyMeasurable hΦ.aemeasurable]
        have hmA' : MeasurableSet[mΩ'] (Φ ⁻¹' A) := ℱ'.le s _ hA'
        have hsm_r : StronglyMeasurable[mΩ'] (D' r) := (hM'.stronglyMeasurable r).mono (ℱ'.le r)
        change ∫ ω' in Φ ⁻¹' A, D' r ω' ∂P_comp = ∫ ω' in Φ ⁻¹' A, D' r ω' ∂P'
        rw [setIntegral_trim hm_le hsm_r hmA', htrim]
      rw [hset_eq s, hset_eq t]
      exact hM'.setIntegral_eq hst hA'
  have hae_P : ∀ᵐ ω ∂P, explosionTime X ω = ⊤ := (hSC x).2 P ℱ X hX_expl
  let N : Set Ω := {ω : Ω | explosionTime X ω ≠ ⊤}
  have hPN : P N = 0 := hae_P
  let B : Set Ω := @toMeasurable Ω mΩ P N
  have hsub : Φ ⁻¹' N ⊆ Φ ⁻¹' B := preimage_mono (@subset_toMeasurable Ω mΩ P N)
  have hPB : P B = 0 := (@measure_toMeasurable Ω mΩ P N).trans hPN
  have hP'B : P' (Φ ⁻¹' B) = 0 := by
    have := @Measure.map_apply Ω' Ω mComp mΩ P_comp Φ hΦ B (@measurableSet_toMeasurable Ω mΩ P N)
    exact this.symm.trans hPB
  exact measure_mono_null hsub hP'B

end ExplosionAndBrownianMotion

section GeodesicBallVolume

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H]

/-- Real Riemannian volume $\mu_g(B(x, r)) \in [0, \infty)$ of the open metric ball of radius $r$
centered at $x$ on a $C^1$ Lindelöf Riemannian manifold with $C^0$ metric tensor. -/
noncomputable def geodesicBallVolume (I : ModelWithCorners ℝ E H)
    {M : Type*} [PseudoMetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x)]
    (x : M) (r : ℝ) : ℝ :=
  (@TauCeti.riemannianVolume E _ _ _ H _ I M _ _ _ _ _ _ _
    (IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := 0))
    (Metric.ball x r)).toReal

theorem geodesicBallVolume_def (I : ModelWithCorners ℝ E H)
    {M : Type*} [PseudoMetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x)]
    (x : M) :
    geodesicBallVolume I x = fun r ↦
      (@TauCeti.riemannianVolume E _ _ _ H _ I M _ _ _ _ _ _ _
        (IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := 0))
        (Metric.ball x r)).toReal := by
  rfl

@[simp, grind =]
theorem geodesicBallVolume_apply (I : ModelWithCorners ℝ E H)
    {M : Type*} [PseudoMetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x)]
    (x : M) (r : ℝ) :
    geodesicBallVolume I x r =
      (@TauCeti.riemannianVolume E _ _ _ H _ I M _ _ _ _ _ _ _
        (IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := 0))
        (Metric.ball x r)).toReal := by rfl

theorem geodesicBallVolume_eq_toReal_riemannianVolume (I : ModelWithCorners ℝ E H)
    {M : Type*} [PseudoMetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (x : M) (r : ℝ) :
    geodesicBallVolume I x r = (TauCeti.riemannianVolume I M (Metric.ball x r)).toReal := by rfl

theorem geodesicBallVolume_eq_zero_of_nonpos {I : ModelWithCorners ℝ E H}
    {M : Type*} [PseudoMetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x)]
    (x : M) {r : ℝ} (hr : r ≤ 0) :
    geodesicBallVolume I x r = 0 := by
  simp [geodesicBallVolume_apply, Metric.ball_eq_empty.mpr hr]

theorem geodesicBallVolume_nonneg (I : ModelWithCorners ℝ E H)
    {M : Type*} [PseudoMetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x)]
    (x : M) (r : ℝ) :
    0 ≤ geodesicBallVolume I x r :=
  ENNReal.toReal_nonneg

/-- On a proper pseudometric Riemannian manifold, every metric ball has finite Riemannian volume. -/
theorem riemannianVolume_ball_lt_top_of_properSpace (I : ModelWithCorners ℝ E H)
    {M : Type*} [PseudoMetricSpace M] [ProperSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (x : M) (r : ℝ) :
    TauCeti.riemannianVolume I M (Metric.ball x r) < ⊤ :=
  (measure_mono Metric.ball_subset_closedBall).trans_lt (isCompact_closedBall x r).measure_lt_top

/-- Hopf–Rinow properness consequence: geodesic completeness at a single point implies
`ProperSpace M`. -/
theorem properSpace_of_isGeodesicallyCompleteAt {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ((⊤ : ℕ∞) : WithTop ℕ∞) E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M] {p : M}
    (hp : TauCeti.Manifold.IsGeodesicallyCompleteAt I M p) :
    ProperSpace M :=
  TauCeti.Manifold.properSpace_of_expDomain_eq_univ
    (TauCeti.Manifold.expDomain_eq_univ_iff.mpr hp)

/-- Geodesic completeness at a point implies that $M$ is Lindelöf (via Hopf–Rinow properness and
$\sigma$-compactness). -/
theorem lindelofSpace_of_isGeodesicallyCompleteAt {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ((⊤ : ℕ∞) : WithTop ℕ∞) E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M] {p : M}
    (hp : TauCeti.Manifold.IsGeodesicallyCompleteAt I M p) :
    LindelofSpace M := by
  have := properSpace_of_isGeodesicallyCompleteAt hp
  infer_instance

/-- On a smooth boundaryless Riemannian manifold geodesically complete at a point $p$, every metric
ball has finite Riemannian volume. -/
theorem riemannianVolume_ball_lt_top_of_isGeodesicallyCompleteAt
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ((⊤ : ℕ∞) : WithTop ℕ∞) E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M] {p : M}
    (hp : TauCeti.Manifold.IsGeodesicallyCompleteAt I M p) (x : M) (r : ℝ) :
    @TauCeti.riemannianVolume E _ _ _ H _ I M _ _ _ _ _ _ _
      (IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
        (IB := I) (n := ((⊤ : ℕ∞) : WithTop ℕ∞)))
      (Metric.ball x r) < ⊤ := by
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := I) (n := ((⊤ : ℕ∞) : WithTop ℕ∞))
  have := properSpace_of_isGeodesicallyCompleteAt hp
  exact riemannianVolume_ball_lt_top_of_properSpace I x r

/-- Monotonicity of `ProbabilityTheory.geodesicBallVolume` when the larger ball has finite
Riemannian volume. -/
theorem geodesicBallVolume_mono {I : ModelWithCorners ℝ E H}
    {M : Type*} [PseudoMetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x)]
    {x : M} {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂)
    (hfin : @TauCeti.riemannianVolume E _ _ _ H _ I M _ _ _ _ _ _ _
      (IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := 0))
      (Metric.ball x r₂) ≠ ⊤) :
    geodesicBallVolume I x r₁ ≤ geodesicBallVolume I x r₂ := by
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := 0)
  exact ENNReal.toReal_mono hfin (measure_mono (Metric.ball_subset_ball hr))

/-- Monotonicity of `ProbabilityTheory.geodesicBallVolume` on a proper Riemannian manifold. -/
theorem geodesicBallVolume_mono_of_properSpace (I : ModelWithCorners ℝ E H)
    {M : Type*} [PseudoMetricSpace M] [ProperSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x)]
    (x : M) :
    Monotone (geodesicBallVolume I x) := fun _ _ hr ↦ by
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := 0)
  exact geodesicBallVolume_mono hr (riemannianVolume_ball_lt_top_of_properSpace I x _).ne

/-- Monotonicity of `ProbabilityTheory.geodesicBallVolume` under geodesic completeness at a
point. -/
theorem geodesicBallVolume_mono_of_isGeodesicallyCompleteAt
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ((⊤ : ℕ∞) : WithTop ℕ∞) E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M] {p : M}
    (hp : TauCeti.Manifold.IsGeodesicallyCompleteAt I M p) (x : M) :
    Monotone (geodesicBallVolume I x) := by
  have := properSpace_of_isGeodesicallyCompleteAt hp
  exact geodesicBallVolume_mono_of_properSpace I x

/-- Strict positivity of `ProbabilityTheory.geodesicBallVolume` for $r > 0$ when the ball has
finite Riemannian volume. -/
theorem geodesicBallVolume_pos_of_ne_top {I : ModelWithCorners ℝ E H}
    {M : Type*} [PseudoMetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x)]
    {x : M} {r : ℝ} (hr : 0 < r)
    (hfin : @TauCeti.riemannianVolume E _ _ _ H _ I M _ _ _ _ _ _ _
      (IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := 0))
      (Metric.ball x r) ≠ ⊤) :
    0 < geodesicBallVolume I x r := by
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := 0)
  exact ENNReal.toReal_pos
    (Metric.isOpen_ball.measure_pos (TauCeti.riemannianVolume I M)
      (Metric.nonempty_ball.mpr hr)).ne' hfin

/-- Strict positivity of `ProbabilityTheory.geodesicBallVolume` for $r > 0$ on a proper Riemannian
manifold. -/
theorem geodesicBallVolume_pos (I : ModelWithCorners ℝ E H)
    {M : Type*} [PseudoMetricSpace M] [ProperSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x)]
    {x : M} {r : ℝ} (hr : 0 < r) :
    0 < geodesicBallVolume I x r := by
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := 0)
  exact geodesicBallVolume_pos_of_ne_top hr
    (riemannianVolume_ball_lt_top_of_properSpace I x r).ne

/-- Strict positivity of `ProbabilityTheory.geodesicBallVolume` for $r > 0$ under geodesic
completeness at a point. -/
theorem geodesicBallVolume_pos_of_isGeodesicallyCompleteAt
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ((⊤ : ℕ∞) : WithTop ℕ∞) E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M] {p : M}
    (hp : TauCeti.Manifold.IsGeodesicallyCompleteAt I M p) {x : M} {r : ℝ} (hr : 0 < r) :
    0 < geodesicBallVolume I x r := by
  have := properSpace_of_isGeodesicallyCompleteAt hp
  exact geodesicBallVolume_pos I hr

/-- On a finite-dimensional real inner product space $F$, the Riemannian volume measure of the
canonical flat metric equals Lebesgue–Haar measure `MeasureTheory.volume`. -/
theorem riemannianVolume_euclidean_eq_volume {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [mF : MeasurableSpace F] [hB : BorelSpace F] :
    @TauCeti.riemannianVolume F _ _ _ F _ 𝓘(ℝ, F) F _ _ _ _ _ _ _
      (IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, F)) (n := 0)) =
      volume := by
  have hmF : mF = @TauCeti.extChartAtMeasurableSpaceE F _ :=
    hB.measurable_eq.trans (@TauCeti.extChartAtBorelSpaceE F _).measurable_eq.symm
  subst hmF
  let _ : MeasurableSpace F := @TauCeti.extChartAtMeasurableSpaceE F _
  let _ : IsContinuousRiemannianBundle F (fun x : F ↦ TangentSpace 𝓘(ℝ, F) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, F)) (n := 0)
  have hmap := TauCeti.map_addHaar_eq_chartVolumeDensity_inv_smul_volume
    (I := 𝓘(ℝ, F)) (M := F) (F := F) (0 : F) (ContinuousLinearEquiv.refl ℝ F)
    (fun v w ↦ by simp; rfl)
  rw [show ⇑(ContinuousLinearEquiv.refl ℝ F) = id from rfl, Measure.map_id] at hmap
  have hρ_pos : 0 < TauCeti.chartVolumeDensity (I := 𝓘(ℝ, F)) (0 : F) (0 : F) :=
    TauCeti.chartVolumeDensity_pos (I := 𝓘(ℝ, F)) (0 : F) (by simp)
  have hρ_const : ∀ y : F,
      TauCeti.chartVolumeDensity (I := 𝓘(ℝ, F)) (0 : F) y =
        TauCeti.chartVolumeDensity (I := 𝓘(ℝ, F)) (0 : F) (0 : F) := fun y ↦ by
    have hg : Riemannian.Tensor.chartGramMatrix (I := 𝓘(ℝ, F)) (0 : F) y =
        Riemannian.Tensor.chartGramMatrix (I := 𝓘(ℝ, F)) (0 : F) (0 : F) := by
      ext i j
      simp [Riemannian.Tensor.chartGramMatrix_apply, Riemannian.Tensor.chartLocalFrame_eq_symmL]
      rfl
    rw [TauCeti.chartVolumeDensity_def, TauCeti.chartVolumeDensity_def, hg]
  ext s hs
  rw [TauCeti.riemannianVolume_apply_of_subset (α := (0 : F)) (subset_univ s),
    TauCeti.chartRiemannianVolume_apply (0 : F) hs]
  have himg : (extChartAt 𝓘(ℝ, F) (0 : F)) '' (s ∩ (extChartAt 𝓘(ℝ, F) (0 : F)).source) = s := by
    simp
  rw [himg]
  have hconst_int : ∫⁻ y in s,
      ENNReal.ofReal (TauCeti.chartVolumeDensity (I := 𝓘(ℝ, F)) (0 : F)
        ((extChartAt 𝓘(ℝ, F) (0 : F)).symm y)) ∂(Module.finBasis ℝ F).addHaar =
      ENNReal.ofReal (TauCeti.chartVolumeDensity (I := 𝓘(ℝ, F)) (0 : F) (0 : F)) *
        (Module.finBasis ℝ F).addHaar s := by
    simp_rw [hρ_const]
    rw [setLIntegral_const]
  rw [hconst_int, hmap, smul_apply, ENNReal.smul_def, smul_eq_mul, ← mul_assoc]
  change (ENNReal.ofReal (TauCeti.chartVolumeDensity (I := 𝓘(ℝ, F)) (0 : F) (0 : F)) *
    ENNReal.ofReal (TauCeti.chartVolumeDensity (I := 𝓘(ℝ, F)) (0 : F) (0 : F))⁻¹) *
    volume s = volume s
  rw [← ENNReal.ofReal_mul hρ_pos.le, mul_inv_cancel₀ hρ_pos.ne', ENNReal.ofReal_one, one_mul]

/-- Exact geodesic ball volume formula $V(x, r) = r^{\dim_{\mathbb{R}} F} \mathrm{vol}_F(B(0, 1))$
on a finite-dimensional real inner product space $F$ for $r > 0$. -/
theorem geodesicBallVolume_euclidean {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (x : F) {r : ℝ} (hr : 0 < r) :
    geodesicBallVolume 𝓘(ℝ, F) x r =
      r ^ Module.finrank ℝ F * (volume (Metric.ball (0 : F) 1)).toReal := by
  rw [geodesicBallVolume_apply, riemannianVolume_euclidean_eq_volume]
  rcases subsingleton_or_nontrivial F with hsub | hnt
  · have hbx : Metric.ball x r = univ :=
      eq_univ_of_forall fun y ↦ by simp [Subsingleton.elim y x, hr]
    have hb0 : Metric.ball (0 : F) 1 = univ :=
      eq_univ_of_forall fun y ↦ by simp [Subsingleton.elim y 0]
    simp [hbx, hb0, Module.finrank_zero_of_subsingleton]
  · rw [Measure.addHaar_ball (volume : Measure F) x hr.le, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)]

end GeodesicBallVolume

section UnconditionalBaseCases

/-- When $M$ is compact, the cemetery singleton $\{\infty\}$ is open in `OnePoint M`. -/
theorem isOpen_infty_of_compactSpace {M : Type*} [TopologicalSpace M] [CompactSpace M] :
    IsOpen ({OnePoint.infty} : Set (OnePoint M)) := by
  have heq : (((↑) : M → OnePoint M) '' (univ : Set M))ᶜ = {OnePoint.infty} := by
    rw [image_univ, OnePoint.compl_range_coe]
  rw [← heq, OnePoint.isOpen_compl_image_coe]
  exact ⟨isClosed_univ, isCompact_univ⟩

/-- When $M$ is compact, $\{\infty\}$ is clopen in `OnePoint M`. -/
theorem isClopen_infty_of_compactSpace {M : Type*} [TopologicalSpace M] [CompactSpace M] :
    IsClopen ({OnePoint.infty} : Set (OnePoint M)) :=
  ⟨OnePoint.isClosed_infty, isOpen_infty_of_compactSpace⟩

/-- On a compact space $M$, no continuous trajectory
$\gamma : \mathbb{R}_{\ge 0} \to \mathrm{OnePoint}\,M$ starting in $M$ can ever reach $\infty$. -/
theorem ne_infty_of_continuous_of_compactSpace {M : Type*} [TopologicalSpace M] [CompactSpace M]
    {γ : ℝ≥0 → OnePoint M} {x : M} (h0 : γ 0 = (x : OnePoint M)) (hcont : Continuous γ)
    (t : ℝ≥0) : γ t ≠ OnePoint.infty := by
  have hclopen : IsClopen (γ ⁻¹' ({OnePoint.infty} : Set (OnePoint M))) :=
    isClopen_infty_of_compactSpace.preimage hcont
  rcases isClopen_iff.mp hclopen with hempty | huniv
  · intro ht
    have hmem : t ∈ γ ⁻¹' ({OnePoint.infty} : Set (OnePoint M)) := ht
    rw [hempty] at hmem
    exact hmem
  · have hmem0 : (0 : ℝ≥0) ∈ γ ⁻¹' ({OnePoint.infty} : Set (OnePoint M)) := by
      rw [huniv]; trivial
    exact False.elim (OnePoint.coe_ne_infty x (h0.symm.trans hmem0))

/-- Unconditional non-explosion on compact manifolds: every
`ProbabilityTheory.IsExplodingRiemannianBrownianMotion` on a compact $C^2$ Riemannian manifold has
almost surely infinite explosion time. -/
theorem ae_explosionTime_eq_top_of_compactSpace
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} {Ω : Type*} [TopologicalSpace M] [CompactSpace M]
    [ChartedSpace H M] [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    {mΩ : MeasurableSpace Ω} {x : M} {ℱ : Filtration ℝ≥0 mΩ}
    {X : ℝ≥0 → Ω → OnePoint M} {P : Measure Ω}
    (hX : IsExplodingRiemannianBrownianMotion I x ℱ X P) :
    ∀ᵐ ω ∂P, explosionTime X ω = ⊤ := by
  rw [isExplodingRiemannianBrownianMotion_iff] at hX
  filter_upwards [hX.2.1, hX.2.2.1] with ω h0 hcont
  exact explosionTime_eq_top_iff.mpr (ne_infty_of_continuous_of_compactSpace h0 hcont)

/-- Unconditional stochastic completeness of any subsingleton $C^2$ Riemannian manifold (proved
purely under standard Lean axioms). -/
theorem isStochasticallyComplete_of_subsingleton.{u}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type u) [TopologicalSpace M] [Subsingleton M] [ChartedSpace H M] [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] :
    IsStochasticallyComplete I M := by
  rw [isStochasticallyComplete_iff]
  intro x
  refine ⟨?_, fun P ℱ X hX ↦ ae_explosionTime_eq_top_of_compactSpace hX⟩
  let _ : MeasurableSpace M := ⊤
  let P : Measure M := Measure.dirac x
  let ℱ : Filtration ℝ≥0 (⊤ : MeasurableSpace M) :=
    { seq := fun _ ↦ ⊤
      mono' := fun _ _ _ ↦ le_rfl
      le' := fun _ ↦ le_rfl }
  let B : ℝ≥0 → M → M := fun _ _ ↦ x
  refine ⟨M, ⊤, P, ℱ, B, ?_⟩
  rw [isRiemannianBrownianMotion_iff]
  refine ⟨Measure.dirac.isProbabilityMeasure,
    ae_of_all _ fun _ ↦ rfl, ae_of_all _ fun _ ↦ continuous_const,
    fun f _ t ↦ by
      change StronglyMeasurable[ℱ t] (fun _ : M ↦ f x)
      exact stronglyMeasurable_const, ?_⟩
  intro f _
  have hf_const : f = fun _ : M ↦ f x := funext fun y ↦ congrArg f (Subsingleton.elim y x)
  have hLB_pt : ∀ y : M, TauCeti.Manifold.laplaceBeltrami I f y = 0 := fun y ↦ by
    rw [hf_const]; exact TauCeti.Manifold.laplaceBeltrami_const I (f x) y
  refine ⟨fun t ↦ ae_of_all _ fun _ ↦ by
    simp only [halfLaplaceBeltrami_apply, hLB_pt, mul_zero]; exact intervalIntegrable_const, ?_⟩
  rw [show dynkinProcess (halfLaplaceBeltrami I) B f = 0 from funext₂ fun t ω ↦ by
    simp [dynkinProcess_apply, B, hLB_pt]]
  exact martingale_zero ℝ ℱ P

/-- Concrete unconditional stochastic completeness of $0$-dimensional Euclidean space
`EuclideanSpace ℝ (Fin 0)` under standard Lean axioms. -/
theorem isStochasticallyComplete_euclidean_zero :
    IsStochasticallyComplete 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) (EuclideanSpace ℝ (Fin 0)) :=
  isStochasticallyComplete_of_subsingleton
    𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) (EuclideanSpace ℝ (Fin 0))

private lemma isContDiffTwoBounded_of_mem_smoothCompactSupportDomain_real
    {f : ℝ → ℝ} (hf : f ∈ smoothCompactSupportDomain 𝓘(ℝ, ℝ) ℝ) :
    IsContDiffTwoBounded f := by
  obtain ⟨hmdiff, hsupp⟩ := mem_smoothCompactSupportDomain_iff.mp hf
  have hcd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f := contMDiff_iff_contDiff.mp hmdiff
  have hall : ∀ n : ℕ, ContDiff ℝ n f := contDiff_infty.mp hcd
  have hcd2 : ContDiff ℝ 2 f := hall 2
  have hdf_cont : Continuous (deriv f) := (hall 2).continuous_deriv one_le_two
  have hddf_cont : Continuous (deriv (deriv f)) := by
    have h2 : deriv (deriv f) = iteratedDeriv 2 f := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_succ,
        iteratedDeriv_zero]
    rw [h2]
    exact (hall 2).continuous_iteratedDeriv 2 le_rfl
  have hdf_supp : HasCompactSupport (deriv f) := hsupp.deriv
  have hddf_supp : HasCompactSupport (deriv (deriv f)) := hdf_supp.deriv
  obtain ⟨C₀, hC₀⟩ := hsupp.exists_bound_of_continuous hcd.continuous
  obtain ⟨C₁, hC₁⟩ := hdf_supp.exists_bound_of_continuous hdf_cont
  obtain ⟨C₂, hC₂⟩ := hddf_supp.exists_bound_of_continuous hddf_cont
  exact ⟨hcd2,
    ⟨C₀, fun y ↦ by simpa [Real.norm_eq_abs] using hC₀ y⟩,
    ⟨C₁, fun y ↦ by simpa [Real.norm_eq_abs] using hC₁ y⟩,
    ⟨C₂, fun y ↦ by simpa [Real.norm_eq_abs] using hC₂ y⟩⟩

private lemma halfLaplaceBeltrami_real_eq_diffusionGenerator
    {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    halfLaplaceBeltrami 𝓘(ℝ, ℝ) f = diffusionGenerator 0 1 f := by
  ext y
  rw [halfLaplaceBeltrami_apply, TauCeti.Manifold.laplaceBeltrami_eq_laplacian hf y,
    InnerProductSpace.laplacian_eq_iteratedDeriv_real f,
    show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero,
    diffusionGenerator_zero_drift, Pi.one_apply, mul_one]

/-- Displaced continuous filtered real pre-Brownian motion $x + W_t$ is a global
`ProbabilityTheory.IsRiemannianBrownianMotion` on flat $\mathbb{R}$ started at
$x \in \mathbb{R}$. -/
theorem isRiemannianBrownianMotion_add_preBrownian
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} (x : ℝ)
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (fun t ↦ W t ω)) :
    IsRiemannianBrownianMotion 𝓘(ℝ, ℝ) x ℱ (fun t ω ↦ x + W t ω) P := by
  have hP : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hprog : IsStronglyProgressive ℱ W :=
    hW.adapted.stronglyAdapted.isStronglyProgressive_of_continuous hcont
  have haff := isMartingaleProblemSolution_affine_preBrownian hW hprog x 0 1
  rw [show (fun (t : ℝ≥0) ω ↦ x + 0 * (t : ℝ) + 1 * W t ω) = fun t ω ↦ x + W t ω from
    funext₂ fun _ _ ↦ by ring] at haff
  have hsol_gen : IsMartingaleProblemSolution (diffusionGenerator 0 1)
      (smoothCompactSupportDomain 𝓘(ℝ, ℝ) ℝ) ℱ (fun t ω ↦ x + W t ω) P :=
    (haff.congr_op fun _ _ ↦ funext fun _ ↦ by simp).mono
      fun _ hf ↦ isContDiffTwoBounded_of_mem_smoothCompactSupportDomain_real hf
  rw [isRiemannianBrownianMotion_iff]
  refine ⟨hP,
    hW.eval_zero_ae_eq_zero.mono fun ω h0 ↦ by simp [h0],
    ae_of_all _ fun ω ↦ continuous_const.add (hcont ω),
    fun f hf t ↦ (contMDiff_iff_contDiff.mp
      (mem_smoothCompactSupportDomain_iff.mp hf).1).continuous.comp_stronglyMeasurable
      (stronglyMeasurable_const.add (hW.adapted.stronglyAdapted t)),
    hsol_gen.congr_op fun f hf ↦ (halfLaplaceBeltrami_real_eq_diffusionGenerator
      (isContDiffTwoBounded_of_mem_smoothCompactSupportDomain_real hf).contDiff).symm⟩

/-- Every continuous filtered real pre-Brownian motion is a global
`ProbabilityTheory.IsRiemannianBrownianMotion` on flat $\mathbb{R}$ started at $0$. -/
theorem isRiemannianBrownianMotion_real_of_preBrownian
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (fun t ↦ W t ω)) :
    IsRiemannianBrownianMotion 𝓘(ℝ, ℝ) (0 : ℝ) ℱ W P := by
  simpa [zero_add] using isRiemannianBrownianMotion_add_preBrownian 0 hW hcont

end UnconditionalBaseCases

section GrigoryanIntegralSharpness

/-- Unclamped pole obstruction: for the super-quadratic volume profile $V(r) = \exp(r^3 - 1)$ with
$V(1) = 1$, the unclamped integrand $r / \log V(r)$ fails to be interval-integrable on $[1, 2]$. -/
theorem not_intervalIntegrable_grigoryan_pole :
    ¬ IntervalIntegrable (fun r : ℝ ↦ r / Real.log (Real.exp (r ^ 3 - 1))) volume 1 2 := by
  intro hint
  have hon : IntegrableOn (fun r : ℝ ↦ r / (r ^ 3 - 1)) (Ioc 1 2) volume := by
    simpa [Real.log_exp] using
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (1 : ℝ) ≤ 2)).mp hint
  have hdom : IntegrableOn (fun r : ℝ ↦ (1 / 7 : ℝ) * (r - 1)⁻¹) (Ioc 1 2) volume := by
    refine hon.mono' ?_
      ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun r hr ↦ ?_))
    · exact (measurable_const.mul (measurable_id.sub measurable_const).inv).aestronglyMeasurable
    · have hr1 : 0 < r - 1 := sub_pos.mpr hr.1
      have hr2 : r ^ 2 + r + 1 ≤ 7 := by nlinarith [hr.1, hr.2]
      have hr3 : 0 < r ^ 3 - 1 := by nlinarith [hr1, sq_nonneg r]
      rw [Real.norm_eq_abs, abs_of_pos (by positivity : 0 < (1 / 7 : ℝ) * (r - 1)⁻¹)]
      have hrew : (1 / 7 : ℝ) * (r - 1)⁻¹ = 1 / (7 * (r - 1)) := by field_simp
      rw [hrew]
      exact div_le_div₀ (by linarith [hr.1]) (by linarith [hr.1]) (by positivity)
        (by nlinarith [hr1, hr2])
  have hinv12 : IntervalIntegrable (fun r : ℝ ↦ (r - 1)⁻¹) volume 1 2 := by
    have := (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (1 : ℝ) ≤ 2)).mpr hdom
    simpa [mul_assoc] using this.const_mul 7
  have hon_inv : IntegrableOn (fun r : ℝ ↦ (r - 1)⁻¹) (Ioc 1 2) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (1 : ℝ) ≤ 2)).mp hinv12
  let C : ℝ := ∫ r in (1 : ℝ)..2, (r - 1)⁻¹
  let ε : ℝ := Real.exp (-(max C 0 + 1))
  have hε_pos : 0 < ε := Real.exp_pos _
  have hε_le : ε ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [le_max_right C 0])
  have h1ε_le : 1 + ε ≤ 2 := by linarith
  have hint_left : IntervalIntegrable (fun r : ℝ ↦ (r - 1)⁻¹) volume 1 (1 + ε) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mpr
      (hon_inv.mono_set (Ioc_subset_Ioc_right h1ε_le))
  have hint_right : IntervalIntegrable (fun r : ℝ ↦ (r - 1)⁻¹) volume (1 + ε) 2 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le h1ε_le).mpr
      (hon_inv.mono_set (Ioc_subset_Ioc_left (by linarith)))
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hint_left hint_right
  have hpos_left : 0 ≤ ∫ r in (1 : ℝ)..(1 + ε), (r - 1)⁻¹ :=
    intervalIntegral.integral_nonneg (by linarith) fun r hr ↦ inv_nonneg.mpr (by linarith [hr.1])
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun r : ℝ ↦ Real.log (r - 1)) (f' := fun r : ℝ ↦ (r - 1)⁻¹)
    (fun r hr ↦ by
      rw [uIcc_of_le h1ε_le] at hr
      have hr1 : r - 1 ≠ 0 := by linarith [hr.1]
      simpa using ((hasDerivAt_id r).sub_const 1).log hr1)
    hint_right
  rw [show (2 : ℝ) - 1 = 1 by ring, show 1 + ε - 1 = ε by ring, Real.log_one, zero_sub,
    Real.log_exp, neg_neg] at hftc
  dsimp only [C] at hftc
  linarith [le_max_left C 0]

/-- Uniform upper bound $\int_a^R \frac{r}{\max(\log(\exp(r^3 - 1)), 1)}\,\mathrm{d}r \le 5$ for
all $a > 0$ and $R \ge a$, modeling Azencott's stochastically incomplete rapid-growth regime. -/
theorem integral_div_max_log_exp_cube_le {a R : ℝ} (ha : 0 < a) (haR : a ≤ R) :
    ∫ r in a..R, r / max (Real.log (Real.exp (r ^ 3 - 1))) 1 ≤ 5 := by
  let g : ℝ → ℝ := fun r ↦ r / max (r ^ 3 - 1) 1
  have hg_cont : Continuous g :=
    continuous_id.div ((continuous_id.pow 3 |>.sub continuous_const).max continuous_const)
      fun _ ↦ (lt_of_lt_of_le zero_lt_one (le_max_right _ 1)).ne'
  have hg_nonneg : ∀ r : ℝ, 0 ≤ r → 0 ≤ g r := fun r hr ↦
    div_nonneg hr (zero_lt_one.trans_le (le_max_right _ 1)).le
  let M : ℝ := max R 2
  have haM : a ≤ M := haR.trans (le_max_left R 2)
  have h2M : (2 : ℝ) ≤ M := le_max_right R 2
  have hle_0M : ∫ r in a..R, g r ≤ ∫ r in (0 : ℝ)..M, g r := by
    have hsplit1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hg_cont.intervalIntegrable 0 a) (hg_cont.intervalIntegrable a R)
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hg_cont.intervalIntegrable 0 R) (hg_cont.intervalIntegrable R M)
    have hpos1 : 0 ≤ ∫ r in (0 : ℝ)..a, g r :=
      intervalIntegral.integral_nonneg ha.le fun r hr ↦ hg_nonneg r hr.1
    have hpos2 : 0 ≤ ∫ r in R..M, g r :=
      intervalIntegral.integral_nonneg (le_max_left R 2) fun r hr ↦
        hg_nonneg r (ha.le.trans (haR.trans hr.1))
    linarith
  have hsplit_2 : ∫ r in (0 : ℝ)..M, g r =
      (∫ r in (0 : ℝ)..2, g r) + ∫ r in (2 : ℝ)..M, g r :=
    (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hg_cont.intervalIntegrable 0 2) (hg_cont.intervalIntegrable 2 M)).symm
  have hb1 : ∫ r in (0 : ℝ)..2, g r ≤ 4 := by
    calc ∫ r in (0 : ℝ)..2, g r
        ≤ ∫ _ in (0 : ℝ)..2, (2 : ℝ) :=
          intervalIntegral.integral_mono_on (by norm_num) (hg_cont.intervalIntegrable 0 2)
            intervalIntegrable_const fun r hr ↦
              (div_le_self hr.1 (le_max_right _ 1)).trans hr.2
      _ = 4 := by norm_num
  have hinv_cont : ContinuousOn (fun r : ℝ ↦ 2 * r ^ (-2 : ℤ)) (uIcc 2 M) := by
    rw [uIcc_of_le h2M]
    exact continuousOn_const.mul
      (continuousOn_id.zpow₀ (-2) fun r hr ↦ Or.inl (by dsimp; linarith [hr.1]))
  have hb2 : ∫ r in (2 : ℝ)..M, g r ≤ 1 := by
    calc ∫ r in (2 : ℝ)..M, g r
        ≤ ∫ r in (2 : ℝ)..M, 2 * r ^ (-2 : ℤ) := by
          refine intervalIntegral.integral_mono_on h2M (hg_cont.intervalIntegrable 2 M)
            hinv_cont.intervalIntegrable fun r hr ↦ ?_
          have hr_pos : 0 < r := by linarith [hr.1]
          have hr3 : (1 : ℝ) ≤ r ^ 3 - 1 := by nlinarith [hr.1, sq_nonneg (r - 2)]
          have hr3_half : (1 / 2 : ℝ) * r ^ 3 ≤ r ^ 3 - 1 := by
            have : (8 : ℝ) ≤ r ^ 3 := by nlinarith [hr.1, sq_nonneg (r - 2)]
            linarith
          have hrew : 2 * r ^ (-2 : ℤ) = r / ((1 / 2 : ℝ) * r ^ 3) := by
            rw [zpow_neg, zpow_two]; field_simp
          simp only [g, max_eq_left hr3, hrew]
          exact div_le_div_of_nonneg_left hr_pos.le (by positivity) hr3_half
      _ = 1 - 2 / M := by
          have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
            (f := fun r : ℝ ↦ -2 * r⁻¹) (f' := fun r : ℝ ↦ 2 * r ^ (-2 : ℤ))
            (fun r hr ↦ by
              rw [uIcc_of_le h2M] at hr
              have hr0 : r ≠ 0 := by linarith [hr.1]
              simpa [zpow_neg, zpow_two, mul_neg] using
                (hasDerivAt_inv hr0).const_mul (-2 : ℝ))
            hinv_cont.intervalIntegrable
          rw [hftc]; ring
      _ ≤ 1 := by
          have : 0 ≤ 2 / M := div_nonneg (by norm_num) (by linarith)
          linarith
  simpa [g, Real.log_exp] using hle_0M.trans (by linarith [hsplit_2, hb1, hb2])

/-- Sharpness of Grigor'yan's growth condition: for $V(r) = \exp(r^3 - 1)$ and any $a > 0$, the
clamped Grigor'yan integral does not tend to $+\infty$. -/
theorem not_tendsto_integral_div_max_log_exp_cube {a : ℝ} (ha : 0 < a) :
    ¬ Tendsto (fun R : ℝ ↦ ∫ r in a..R, r / max (Real.log (Real.exp (r ^ 3 - 1))) 1)
        atTop atTop := by
  intro htend
  obtain ⟨R, hR_ge, hR_gt⟩ :=
    ((eventually_ge_atTop a).and (htend.eventually_gt_atTop 5)).exists
  linarith [integral_div_max_log_exp_cube_le ha hR_ge]

/-- Clamped-logarithm reduction: for any function $V : \mathbb{R} \to \mathbb{R}$ that is positive
and nondecreasing on $(0, \infty)$, if $\int_a^R \frac{r}{\log V(r)}\,\mathrm{d}r \to +\infty$ for
some $a > 0$, then there exists $b > 0$ such that
$\int_b^R \frac{r}{\max(\log V(r), 1)}\,\mathrm{d}r \to +\infty$. -/
theorem tendsto_integral_div_max_log_one_of_tendsto_integral_div_log
    {V : ℝ → ℝ} (hpos : ∀ r > 0, 0 < V r) (hmono : MonotoneOn V (Ioi 0))
    {a : ℝ} (ha : 0 < a)
    (htend : Tendsto (fun R : ℝ ↦ ∫ r in a..R, r / Real.log (V r)) atTop atTop) :
    ∃ b > 0, Tendsto (fun R : ℝ ↦ ∫ r in b..R, r / max (Real.log (V r)) 1) atTop atTop := by
  by_cases hex : ∃ r₀ > 0, 1 ≤ Real.log (V r₀)
  · obtain ⟨r₀, hr₀_pos, hr₀_log⟩ := hex
    let b : ℝ := max a r₀
    have hb_pos : 0 < b := ha.trans_le (le_max_left a r₀)
    have hab : a ≤ b := le_max_left a r₀
    have hr₀b : r₀ ≤ b := le_max_right a r₀
    refine ⟨b, hb_pos, ?_⟩
    let Cab : ℝ := ∫ r in a..b, r / Real.log (V r)
    have hev : (fun R : ℝ ↦ (∫ r in a..R, r / Real.log (V r)) - Cab) =ᶠ[atTop]
        fun R : ℝ ↦ ∫ r in b..R, r / max (Real.log (V r)) 1 := by
      filter_upwards [eventually_ge_atTop b, htend.eventually_gt_atTop 0] with R hRb hR_pos
      have haR : a ≤ R := hab.trans hRb
      have hint_aR : IntegrableOn (fun r : ℝ ↦ r / Real.log (V r)) (Ioc a R) volume := by
        by_contra hnot
        rw [intervalIntegral.integral_of_le haR, integral_undef hnot] at hR_pos
        exact lt_irrefl 0 hR_pos
      have hint_ab : IntervalIntegrable (fun r : ℝ ↦ r / Real.log (V r)) volume a b :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
          (hint_aR.mono_set (Ioc_subset_Ioc_right hRb))
      have hint_bR : IntervalIntegrable (fun r : ℝ ↦ r / Real.log (V r)) volume b R :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hRb).mpr
          (hint_aR.mono_set (Ioc_subset_Ioc_left hab))
      have hsplit := intervalIntegral.integral_add_adjacent_intervals hint_ab hint_bR
      have hcongr : ∫ r in b..R, r / max (Real.log (V r)) 1 =
          ∫ r in b..R, r / Real.log (V r) := by
        refine intervalIntegral.integral_congr fun r hr ↦ ?_
        rw [uIcc_of_le hRb] at hr
        have hr_ge : r₀ ≤ r := hr₀b.trans hr.1
        have hV_le : V r₀ ≤ V r := hmono hr₀_pos (hr₀_pos.trans_le hr_ge) hr_ge
        have hlog : 1 ≤ Real.log (V r) :=
          hr₀_log.trans (Real.log_le_log (hpos r₀ hr₀_pos) hV_le)
        rw [max_eq_left hlog]
      dsimp only [Cab]
      linarith
    exact (tendsto_atTop_add_const_right atTop (-Cab) htend).congr'
      (hev.mono fun R hR ↦ by simpa [sub_eq_add_neg] using hR)
  · push Not at hex
    refine ⟨a, ha, ?_⟩
    have hev : (fun R : ℝ ↦ (R ^ 2 - a ^ 2) / 2) =ᶠ[atTop]
        fun R : ℝ ↦ ∫ r in a..R, r / max (Real.log (V r)) 1 := by
      filter_upwards [eventually_ge_atTop a] with R haR
      have hcongr : ∫ r in a..R, r / max (Real.log (V r)) 1 = ∫ r in a..R, r := by
        refine intervalIntegral.integral_congr fun r hr ↦ ?_
        rw [uIcc_of_le haR] at hr
        have hlog : Real.log (V r) ≤ 1 := (hex r (ha.trans_le hr.1)).le
        rw [max_eq_right hlog, div_one]
      rw [hcongr]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun r : ℝ ↦ r ^ 2 / 2) (f' := fun r : ℝ ↦ r)
        (fun r _ ↦ by simpa using (hasDerivAt_pow 2 r).div_const 2)
        (continuous_id.intervalIntegrable a R)
      linarith
    have hsq : Tendsto (fun R : ℝ ↦ (R ^ 2 - a ^ 2) / 2) atTop atTop := by
      have h1 : Tendsto (fun R : ℝ ↦ R ^ 2) atTop atTop := tendsto_pow_atTop (by norm_num)
      have h2 : Tendsto (fun R : ℝ ↦ R ^ 2 - a ^ 2) atTop atTop := by
        simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-(a ^ 2)) h1
      exact h2.atTop_div_const (by norm_num)
    exact hsq.congr' hev

end GrigoryanIntegralSharpness

end ProbabilityTheory
