module

public import PaperLib.Probability.BrownianPotential.HarmonicResolutivity
public import PaperLib.Probability.BrownianPotential.KatoGreen
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Weyl

import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Distribution
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.DistributionalLaplacian
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian

/-!
# Chung–Zhao Green Potential Regularity, Weak Schrödinger Operators, and Radial Eigenfunctions

This module establishes the Hunt–Doob stochastic Dirichlet representation of the killed Brownian
Green kernel, Chung–Zhao continuity, boundary vanishing, and the distributional Poisson equation
$\frac{1}{2}\Delta(G_D q) = -q$ for Green potentials of Green-tight weights on bounded regular open
sets $D \subseteq \mathbb{R}^d$ ($d \ge 3$), develops weak (distributional) solutions of the steady
Schrödinger equation $\frac{1}{2}\Delta u + q u = 0$ with Weyl Green-potential cancellation, and
proves exterior-sphere regularity of Euclidean balls together with the smooth three-dimensional
radial Dirichlet eigenfunction counterexample on $B(0, 1) \subset \mathbb{R}^3$, proved under
standard Lean axioms.

## Main declarations

* `ProbabilityTheory.brownianGreenFunction_eq_sub_brownianHarmonicOp`,
  `ProbabilityTheory.continuousOn_brownianGreenFunction_left_offDiag`,
  `ProbabilityTheory.tendsto_brownianGreenFunction_nhdsWithin_zero`: Hunt–Doob Green subtraction
  via `brownianHarmonicOp`, off-diagonal continuity, and boundary vanishing of $G_D(\cdot, y)$.
* `ProbabilityTheory.continuousOn_brownianGreenPotential_of_isGreenTight`,
  `ProbabilityTheory.tendsto_brownianGreenPotential_nhdsWithin_zero_of_isGreenTight`,
  `ProbabilityTheory.measurable_brownianGreenPotential_of_isGreenTight`,
  `ProbabilityTheory.integral_brownianGreenPotential_mul_laplacian_testFunction`,
  `ProbabilityTheory.integral_brownianGreenPotential_mul_laplacian_of_isGreenTight`: Chung–Zhao
  interior continuity, boundary vanishing, measurability, and distributional Poisson identity for
  Green potentials of Green-tight weights on bounded regular open sets.
* `ProbabilityTheory.IsWeakSchrodingerOn`,
  `ProbabilityTheory.isWeakSchrodingerOn_iff_testFunction`,
  `ProbabilityTheory.isWeakSchrodingerOn_brownianGreenPotential`,
  `ProbabilityTheory.isWeakSchrodingerOn_of_contDiffOn`,
  `ProbabilityTheory.harmonicOnNhd_sub_brownianGreenPotential_of_isWeakSchrodingerOn`:
  distributional solutions of $\frac{1}{2}\Delta u + q u = 0$, linearity, Duhamel and classical
  $C^2$ bridges, and Weyl harmonicity of $v - G_D(q v)$.
* `ProbabilityTheory.isBarrier_ball`, `ProbabilityTheory.radialSchrodingerEigenfun`,
  `ProbabilityTheory.contDiff_radialSchrodingerEigenfun`,
  `ProbabilityTheory.laplacian_radialSchrodingerEigenfun`,
  `ProbabilityTheory.radialSchrodingerEigenfun_counterexample_unitBall_three`: exterior-sphere
  barrier regularity of Euclidean balls ($d \ge 3$) and the smooth 3D radial eigenfunction showing
  failure of Schrödinger Dirichlet uniqueness for resonant positive Kato potentials.

## References

* Lucian Beznea, Alexandra Teodor, *Positive solutions to semilinear Dirichlet problems with
  general boundary data*, arXiv:2312.00126 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Bornology Filter InnerProductSpace Laplacian MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### 1. Hunt–Doob Stochastic Dirichlet Bridge and Chung–Zhao Green Potential Regularity -/

section GreenPotentialRegularity

/-- Hunt–Doob Green subtraction expressed via the stochastic Dirichlet operator: for $d \ge 3$, an
open set $D \subseteq \mathbb{R}^d$, and distinct interior points $x, y \in D$,
$G_D(x, y) = N_d(x - y) - (H_D N_d(\cdot - y))(x)$. -/
theorem brownianGreenFunction_eq_sub_brownianHarmonicOp {d : ℕ} (hd : 3 ≤ d)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D) (hy : y ∈ D) (hxy : x ≠ y) :
    brownianGreenFunction d D x y =
      brownianNewtonianKernel d (x - y) -
        brownianHarmonicOp d D (fun z ↦ brownianNewtonianKernel d (z - y)) x := by
  have hf : Measurable (fun z ↦ brownianNewtonianKernel d (z - y)) :=
    (measurable_brownianNewtonianKernel d).comp (measurable_id.sub measurable_const)
  rw [brownianGreenFunction_eq_sub hd hD hx hy hxy, ← brownianHarmonicOp_eq_setIntegral D hf x]

/-- Continuity of $x \mapsto N_d(x - y)$ away from the pole $y$. -/
theorem continuousAt_brownianNewtonianKernel_sub {d : ℕ}
    {x y : EuclideanSpace ℝ (Fin d)} (hxy : x ≠ y) :
    ContinuousAt (fun z ↦ brownianNewtonianKernel d (z - y)) x := by
  simp_rw [brownianNewtonianKernel_def]
  refine continuousAt_const.mul ?_
  exact ((continuous_id.sub continuous_const).norm.continuousAt).rpow_const
    (Or.inl (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy)))

/-- For an open set $D \subseteq \mathbb{R}^d$ and an interior point $y \in D$, the Newtonian
trace $z \mapsto N_d(z - y)$ is continuous on $\mathrm{frontier}\,D$. -/
theorem continuousOn_brownianNewtonianKernel_sub_frontier {d : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ D) :
    ContinuousOn (fun z ↦ brownianNewtonianKernel d (z - y)) (frontier D) := by
  intro z hz
  have hzy : z ≠ y := by
    intro rfl
    exact (hD.frontier_eq ▸ hz).2 hy
  exact (continuousAt_brownianNewtonianKernel_sub hzy).continuousWithinAt

/-- On a bounded regular open set $D \subseteq \mathbb{R}^d$ ($d \ge 3$) and for any $y \in D$,
the harmonic compensator $h_y = H_D(N_d(\cdot - y))$ is harmonic on $D$. -/
theorem harmonicOnNhd_brownianHarmonicOp_newtonianKernel_sub {d : ℕ} (hd : 3 ≤ d)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) (hbdd : IsBounded D)
    (hreg : ∀ ξ ∈ frontier D, ∃ w, TauCeti.IsBarrier D ξ w)
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ D) :
    HarmonicOnNhd (brownianHarmonicOp d D (fun z ↦ brownianNewtonianKernel d (z - y))) D :=
  harmonicOnNhd_brownianHarmonicOp_of_continuousOn (by omega) hD hbdd hreg
    (continuousOn_brownianNewtonianKernel_sub_frontier hD hy)

/-- On a bounded regular open set $D \subseteq \mathbb{R}^d$ ($d \ge 3$) and for any $y \in D$,
the harmonic compensator $H_D(N_d(\cdot - y))$ attains the boundary trace $N_d(z - y)$ at every
$z \in \mathrm{frontier}\,D$. -/
theorem tendsto_brownianHarmonicOp_newtonianKernel_sub_nhdsWithin {d : ℕ} (hd : 3 ≤ d)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) (hbdd : IsBounded D)
    (hreg : ∀ ξ ∈ frontier D, ∃ w, TauCeti.IsBarrier D ξ w)
    {y z : EuclideanSpace ℝ (Fin d)} (hy : y ∈ D) (hz : z ∈ frontier D) :
    Tendsto (brownianHarmonicOp d D (fun w ↦ brownianNewtonianKernel d (w - y)))
      (𝓝[D] z) (𝓝 (brownianNewtonianKernel d (z - y))) :=
  tendsto_brownianHarmonicOp_nhdsWithin_of_continuousOn (by omega) hD hbdd hreg
    (continuousOn_brownianNewtonianKernel_sub_frontier hD hy) hz

/-- Off-diagonal continuity of $x \mapsto G_D(x, y)$ on $D \setminus \{y\}$ for a bounded regular
open set $D \subseteq \mathbb{R}^d$ ($d \ge 3$) and $y \in D$. -/
theorem continuousOn_brownianGreenFunction_left_offDiag {d : ℕ} (hd : 3 ≤ d)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) (hbdd : IsBounded D)
    (hreg : ∀ ξ ∈ frontier D, ∃ w, TauCeti.IsBarrier D ξ w)
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ D) :
    ContinuousOn (fun x ↦ brownianGreenFunction d D x y) (D \ {y}) := by
  have hN : ContinuousOn (fun x ↦ brownianNewtonianKernel d (x - y)) (D \ {y}) :=
    fun x hx ↦ (continuousAt_brownianNewtonianKernel_sub hx.2).continuousWithinAt
  have hh : ContinuousOn
      (brownianHarmonicOp d D (fun z ↦ brownianNewtonianKernel d (z - y))) (D \ {y}) :=
    ((harmonicOnNhd_brownianHarmonicOp_newtonianKernel_sub hd hD hbdd hreg
      hy).contDiffOn.continuousOn).mono sdiff_subset
  exact (hN.sub hh).congr fun x hx ↦
    brownianGreenFunction_eq_sub_brownianHarmonicOp hd hD hx.1 hy hx.2

/-- Classical boundary vanishing of the killed Green kernel: on a bounded regular open set
$D \subseteq \mathbb{R}^d$ ($d \ge 3$), for every $y \in D$ and $z \in \mathrm{frontier}\,D$,
$\lim_{D \ni x \to z} G_D(x, y) = 0$. -/
theorem tendsto_brownianGreenFunction_nhdsWithin_zero {d : ℕ} (hd : 3 ≤ d)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) (hbdd : IsBounded D)
    (hreg : ∀ ξ ∈ frontier D, ∃ w, TauCeti.IsBarrier D ξ w)
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ D) :
    ∀ z ∈ frontier D, Tendsto (fun x ↦ brownianGreenFunction d D x y) (𝓝[D] z) (𝓝 0) := by
  intro z hz
  have hzy : z ≠ y := by
    intro rfl
    exact (hD.frontier_eq ▸ hz).2 hy
  have hN : Tendsto (fun x ↦ brownianNewtonianKernel d (x - y)) (𝓝[D] z)
      (𝓝 (brownianNewtonianKernel d (z - y))) :=
    (continuousAt_brownianNewtonianKernel_sub hzy).tendsto.mono_left nhdsWithin_le_nhds
  have hh := tendsto_brownianHarmonicOp_newtonianKernel_sub_nhdsWithin hd hD hbdd hreg hy hz
  have hdiff : Tendsto (fun x ↦ brownianNewtonianKernel d (x - y) -
      brownianHarmonicOp d D (fun w ↦ brownianNewtonianKernel d (w - y)) x) (𝓝[D] z) (𝓝 0) := by
    simpa only [sub_self] using hN.sub hh
  have hev_ne : ∀ᶠ x in 𝓝[D] z, x ≠ y :=
    nhdsWithin_le_nhds (isOpen_compl_singleton.mem_nhds hzy)
  refine hdiff.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hev_ne] with x hxD hxy
  exact (brownianGreenFunction_eq_sub_brownianHarmonicOp hd hD hxD hy hxy).symm

/-- Exterior vanishing of `brownianGreenPotential`: $(G_D f)(x) = 0$ for every $x \notin D$. -/
theorem brownianGreenPotential_of_notMem (d : ℕ)
    (D : Set (EuclideanSpace ℝ (Fin d))) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∉ D) :
    brownianGreenPotential d D f x = 0 := by
  rw [brownianGreenPotential_def]
  simp only [brownianGreenFunction_of_notMem d D (Or.inl hx), zero_mul, integral_zero]

/-- Because `brownianGreenPotential d D f` vanishes outside $D$, restricting by `D.indicator`
leaves it unchanged. -/
@[simp]
theorem indicator_brownianGreenPotential_eq_self (d : ℕ)
    (D : Set (EuclideanSpace ℝ (Fin d))) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    D.indicator (brownianGreenPotential d D f) = brownianGreenPotential d D f := by
  ext x
  by_cases hx : x ∈ D
  · exact indicator_of_mem hx _
  · rw [indicator_of_notMem hx, brownianGreenPotential_of_notMem d D f hx]

/-- Borel measurability of `brownianGreenPotential d D f` for every Borel measurable $f$. -/
theorem measurable_brownianGreenPotential {d : ℕ}
    (D : Set (EuclideanSpace ℝ (Fin d))) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Measurable f) :
    Measurable (brownianGreenPotential d D f) := by
  have hm : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      brownianGreenFunction d D p.1 p.2 * f p.2) :=
    (measurable_brownianGreenFunction d D).mul (hf.comp measurable_snd)
  rw [funext (brownianGreenPotential_def d D f)]
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := volume.restrict D)).measurable

/-- Borel measurability of `brownianGreenPotential d D q` for any Green-tight weight $q$ on $D$. -/
theorem measurable_brownianGreenPotential_of_isGreenTight {d : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} {q : EuclideanSpace ℝ (Fin d) → ℝ}
    (hq : IsGreenTight D q) :
    Measurable (brownianGreenPotential d D q) :=
  measurable_brownianGreenPotential D hq.1

private lemma abs_setIntegral_green_le_of_subset_ball {d : ℕ} (hd : 3 ≤ d)
    {D B₁ : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) (hB₁_m : MeasurableSet B₁)
    (hB₁D : B₁ ⊆ D) {q : EuclideanSpace ℝ (Fin d) → ℝ} (hq : IsGreenTight D q)
    {δ ε : ℝ} {x : EuclideanSpace ℝ (Fin d)} (hB₁_ball : B₁ ⊆ ball x δ)
    (hkato_int : IntegrableOn (fun y ↦ katoGreenProfile d (x - y) * |(D.indicator q) y|)
      (ball x δ) volume)
    (hkato_bd : (∫ y in ball x δ, katoGreenProfile d (x - y) * |(D.indicator q) y|) ≤
      ε / (4 * brownianNewtonianConst d)) :
    |∫ y in B₁, brownianGreenFunction d D x y * q y| ≤ ε / 4 := by
  have hc_pos : 0 < brownianNewtonianConst d := brownianNewtonianConst_pos hd
  have hint_D := (abs_brownianGreenPotential_le_greenTightNorm hd hD hq x).1
  have hint_B₁_abs : IntegrableOn (fun y ↦ brownianGreenFunction d D x y * |q y|) B₁ volume := by
    refine IntegrableOn.congr_fun (hint_D.mono_set hB₁D).norm (fun y _ ↦ ?_) hB₁_m
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (brownianGreenFunction_nonneg d D x y)]
  have hint_kato_c : IntegrableOn
      (fun y ↦ brownianNewtonianConst d * (katoGreenProfile d (x - y) * |(D.indicator q) y|))
      (ball x δ) volume :=
    hkato_int.const_mul (brownianNewtonianConst d)
  calc |∫ y in B₁, brownianGreenFunction d D x y * q y|
      ≤ ∫ y in B₁, |brownianGreenFunction d D x y * q y| := abs_integral_le_integral_abs
    _ = ∫ y in B₁, brownianGreenFunction d D x y * |q y| := by
        refine setIntegral_congr_fun hB₁_m fun y _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (brownianGreenFunction_nonneg d D x y)]
    _ ≤ ∫ y in B₁,
          brownianNewtonianConst d * (katoGreenProfile d (x - y) * |(D.indicator q) y|) := by
        refine setIntegral_mono_on hint_B₁_abs (hint_kato_c.mono_set hB₁_ball) hB₁_m fun y hy ↦ ?_
        rw [indicator_of_mem (hB₁D hy), katoGreenProfile_of_three_le hd, ← mul_assoc,
          ← brownianNewtonianKernel_def]
        exact mul_le_mul_of_nonneg_right (brownianGreenFunction_le_newtonian hd D x y)
          (abs_nonneg _)
    _ ≤ ∫ y in ball x δ,
          brownianNewtonianConst d * (katoGreenProfile d (x - y) * |(D.indicator q) y|) :=
        setIntegral_mono_set hint_kato_c
          (ae_of_all _ fun y ↦ mul_nonneg hc_pos.le
            (mul_nonneg (katoGreenProfile_nonneg d _) (abs_nonneg _)))
          (Eventually.of_forall hB₁_ball)
    _ = brownianNewtonianConst d *
          ∫ y in ball x δ, katoGreenProfile d (x - y) * |(D.indicator q) y| :=
        integral_const_mul _ _
    _ ≤ brownianNewtonianConst d * (ε / (4 * brownianNewtonianConst d)) :=
        mul_le_mul_of_nonneg_left hkato_bd hc_pos.le
    _ = ε / 4 := by
        field_simp [hc_pos.ne']

private lemma norm_green_mul_le_away {d : ℕ} (hd : 3 ≤ d)
    (D : Set (EuclideanSpace ℝ (Fin d))) (q : EuclideanSpace ℝ (Fin d) → ℝ)
    {x₀ x y : EuclideanSpace ℝ (Fin d)} {δ : ℝ} (hδ : 0 < δ)
    (hx : x ∈ ball x₀ (δ / 4)) (hy : y ∉ ball x₀ (δ / 2)) :
    ‖brownianGreenFunction d D x y * q y‖ ≤
      (brownianNewtonianConst d * (δ / 4) ^ (2 - (d : ℝ))) * |q y| := by
  have hdℝ : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hxy_ge : δ / 4 ≤ ‖x - y‖ := by
    rw [mem_ball] at hx
    rw [mem_ball, not_lt] at hy
    have htri := dist_triangle y x x₀
    rw [dist_comm y x] at htri
    rw [← dist_eq_norm]
    linarith
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (brownianGreenFunction_nonneg d D x y)]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  calc brownianGreenFunction d D x y
      ≤ brownianNewtonianKernel d (x - y) := brownianGreenFunction_le_newtonian hd D x y
    _ = brownianNewtonianConst d * ‖x - y‖ ^ (2 - (d : ℝ)) := brownianNewtonianKernel_def d _
    _ ≤ brownianNewtonianConst d * (δ / 4) ^ (2 - (d : ℝ)) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos (by positivity) hxy_ge (by linarith))
          (brownianNewtonianConst_pos hd).le

/-- **Chung–Zhao classical boundary vanishing of Green potentials**: on a bounded regular open set
$D \subseteq \mathbb{R}^d$ ($d \ge 3$), for every Green-tight weight $q$ on $D$ and every
$z \in \mathrm{frontier}\,D$, $\lim_{D \ni x \to z} (G_D q)(x) = 0$. -/
theorem tendsto_brownianGreenPotential_nhdsWithin_zero_of_isGreenTight {d : ℕ} (hd : 3 ≤ d)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) (hbdd : IsBounded D)
    (hreg : ∀ ξ ∈ frontier D, ∃ w, TauCeti.IsBarrier D ξ w)
    {q : EuclideanSpace ℝ (Fin d) → ℝ} (hq : IsGreenTight D q) :
    ∀ z ∈ frontier D, Tendsto (brownianGreenPotential d D q) (𝓝[D] z) (𝓝 0) := by
  intro z hz
  have hc_pos : 0 < brownianNewtonianConst d := brownianNewtonianConst_pos hd
  have hkato : IsKatoClass (D.indicator q) :=
    (isGreenTight_iff_isKatoClass_indicator hd hD hbdd hq.1).mp hq
  have hq_abs_L1 : IntegrableOn (fun y ↦ |q y|) D volume := (hq.integrableOn hd hD hbdd).norm
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ₀, hδ₀, hkato_bd⟩ := hkato.2 (ε / (4 * brownianNewtonianConst d)) (by positivity)
  set δ : ℝ := δ₀ / 2
  have hδ_pos : 0 < δ := half_pos hδ₀
  have hδ_lt : δ < δ₀ := half_lt_self hδ₀
  let D₁ : Set (EuclideanSpace ℝ (Fin d)) := D ∩ ball z (δ / 2)
  let D₂ : Set (EuclideanSpace ℝ (Fin d)) := D \ ball z (δ / 2)
  have hD₁_m : MeasurableSet D₁ := hD.measurableSet.inter isOpen_ball.measurableSet
  have hD₂_m : MeasurableSet D₂ := hD.measurableSet.diff isOpen_ball.measurableSet
  have hdisj : Disjoint D₁ D₂ := disjoint_sdiff_self_right.mono_left inter_subset_right
  have hunion : D₁ ∪ D₂ = D := inter_union_sdiff D (ball z (δ / 2))
  have hev_ball : ∀ᶠ x in 𝓝[D] z, x ∈ ball z (δ / 4) :=
    nhdsWithin_le_nhds (isOpen_ball.mem_nhds (mem_ball_self (by positivity)))
  let K : ℝ := brownianNewtonianConst d * (δ / 4) ^ (2 - (d : ℝ))
  have hdom_int : Integrable (fun y ↦ K * |q y|) (volume.restrict D₂) :=
    (hq_abs_L1.mono_set sdiff_subset).const_mul K
  have hlim_D₂ : Tendsto (fun x ↦ ∫ y in D₂, brownianGreenFunction d D x y * q y)
      (𝓝[D] z) (𝓝 0) := by
    simpa only [integral_zero] using
      tendsto_integral_filter_of_dominated_convergence (μ := volume.restrict D₂)
        (F := fun x y ↦ brownianGreenFunction d D x y * q y) (f := fun _ ↦ (0 : ℝ))
        (fun y ↦ K * |q y|)
        (Eventually.of_forall fun x ↦
          ((measurable_brownianGreenFunction_right d D x).mul hq.1).aestronglyMeasurable)
        (hev_ball.mono fun x hx ↦ by
          filter_upwards [ae_restrict_mem hD₂_m] with y hy
          exact norm_green_mul_le_away hd D q hδ_pos hx hy.2)
        hdom_int
        (by
          filter_upwards [ae_restrict_mem hD₂_m] with y hy
          simpa only [zero_mul] using
            (tendsto_brownianGreenFunction_nhdsWithin_zero hd hD hbdd hreg hy.1 z hz).mul_const
              (q y))
  have hev_D₂ : ∀ᶠ x in 𝓝[D] z, |∫ y in D₂, brownianGreenFunction d D x y * q y| < ε / 2 := by
    filter_upwards [Metric.tendsto_nhds.mp hlim_D₂ (ε / 2) (half_pos hε)] with x hx
    rwa [Real.dist_eq, sub_zero] at hx
  filter_upwards [self_mem_nhdsWithin, hev_ball, hev_D₂] with x hxD hx_ball hx_D₂
  have hD₁_sub : D₁ ⊆ ball x δ := fun y hy ↦ by
    have hyz : dist y z < δ / 2 := mem_ball.mp hy.2
    have hxz : dist x z < δ / 4 := mem_ball.mp hx_ball
    rw [mem_ball]
    calc dist y x ≤ dist y z + dist z x := dist_triangle y z x
      _ = dist y z + dist x z := by rw [dist_comm z x]
      _ < δ / 2 + δ / 4 := add_lt_add hyz hxz
      _ < δ := by linarith
  have hI₁ : |∫ y in D₁, brownianGreenFunction d D x y * q y| ≤ ε / 4 :=
    abs_setIntegral_green_le_of_subset_ball hd hD hD₁_m inter_subset_left hq hD₁_sub
      (hkato_bd δ hδ_pos hδ_lt x).1 (hkato_bd δ hδ_pos hδ_lt x).2
  have hint_x := (abs_brownianGreenPotential_le_greenTightNorm hd hD hq x).1
  have hsplit := setIntegral_union (f := fun y ↦ brownianGreenFunction d D x y * q y)
    hdisj hD₂_m (hint_x.mono_set inter_subset_left) (hint_x.mono_set sdiff_subset)
  rw [hunion, ← brownianGreenPotential_def] at hsplit
  rw [Real.dist_eq, sub_zero, hsplit]
  have htri := abs_add_le (∫ y in D₁, brownianGreenFunction d D x y * q y)
    (∫ y in D₂, brownianGreenFunction d D x y * q y)
  linarith

/-- **Chung–Zhao interior continuity of Green potentials**: on a bounded regular open set
$D \subseteq \mathbb{R}^d$ ($d \ge 3$), for every Green-tight weight $q$ on $D$, the Green
potential `brownianGreenPotential d D q` is continuous on $D$. -/
theorem continuousOn_brownianGreenPotential_of_isGreenTight {d : ℕ} (hd : 3 ≤ d)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) (hbdd : IsBounded D)
    (hreg : ∀ ξ ∈ frontier D, ∃ w, TauCeti.IsBarrier D ξ w)
    {q : EuclideanSpace ℝ (Fin d) → ℝ} (hq : IsGreenTight D q) :
    ContinuousOn (brownianGreenPotential d D q) D := by
  intro x₀ hx₀
  refine ContinuousAt.continuousWithinAt ?_
  have hkato : IsKatoClass (D.indicator q) :=
    (isGreenTight_iff_isKatoClass_indicator hd hD hbdd hq.1).mp hq
  have hq_abs_L1 : IntegrableOn (fun y ↦ |q y|) D volume := (hq.integrableOn hd hD hbdd).norm
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hc_pos : 0 < brownianNewtonianConst d := brownianNewtonianConst_pos hd
  obtain ⟨δ₀, hδ₀, hkato_bd⟩ := hkato.2 (ε / (4 * brownianNewtonianConst d)) (by positivity)
  set δ : ℝ := δ₀ / 2
  have hδ_pos : 0 < δ := half_pos hδ₀
  have hδ_lt : δ < δ₀ := half_lt_self hδ₀
  let B₁ : Set (EuclideanSpace ℝ (Fin d)) := D ∩ ball x₀ (δ / 2)
  let B₂ : Set (EuclideanSpace ℝ (Fin d)) := D \ ball x₀ (δ / 2)
  have hB₁_m : MeasurableSet B₁ := hD.measurableSet.inter isOpen_ball.measurableSet
  have hB₂_m : MeasurableSet B₂ := hD.measurableSet.diff isOpen_ball.measurableSet
  have hdisj : Disjoint B₁ B₂ := disjoint_sdiff_self_right.mono_left inter_subset_right
  have hunion : B₁ ∪ B₂ = D := inter_union_sdiff D (ball x₀ (δ / 2))
  let K : ℝ := brownianNewtonianConst d * (δ / 4) ^ (2 - (d : ℝ))
  have hdom_int : Integrable (fun y ↦ K * |q y|) (volume.restrict B₂) :=
    (hq_abs_L1.mono_set sdiff_subset).const_mul K
  have hlim_B₂ : Tendsto (fun x ↦ ∫ y in B₂, brownianGreenFunction d D x y * q y)
      (𝓝 x₀) (𝓝 (∫ y in B₂, brownianGreenFunction d D x₀ y * q y)) := by
    refine tendsto_integral_filter_of_dominated_convergence (μ := volume.restrict B₂)
      (F := fun x y ↦ brownianGreenFunction d D x y * q y)
      (f := fun y ↦ brownianGreenFunction d D x₀ y * q y)
      (fun y ↦ K * |q y|)
      (Eventually.of_forall fun x ↦
        ((measurable_brownianGreenFunction_right d D x).mul hq.1).aestronglyMeasurable)
      (eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self (by positivity : 0 < δ / 4)))
        fun x hx ↦ by
          filter_upwards [ae_restrict_mem hB₂_m] with y hy
          exact norm_green_mul_le_away hd D q hδ_pos hx hy.2)
      hdom_int ?_
    filter_upwards [ae_restrict_mem hB₂_m] with y hy
    have hx₀_ne : x₀ ≠ y := by
      intro rfl
      exact hy.2 (mem_ball_self (half_pos hδ_pos))
    have hcont_x₀ : ContinuousAt (fun x ↦ brownianGreenFunction d D x y) x₀ :=
      (continuousOn_brownianGreenFunction_left_offDiag hd hD hbdd hreg hy.1).continuousAt
        ((hD.sdiff isClosed_singleton).mem_nhds ⟨hx₀, hx₀_ne⟩)
    exact hcont_x₀.tendsto.mul_const (q y)
  obtain ⟨r₁, hr₁_pos, hr₁⟩ :=
    Metric.tendsto_nhds_nhds.mp hlim_B₂ (ε / 2) (half_pos hε)
  obtain ⟨r₂, hr₂_pos, hr₂⟩ := Metric.isOpen_iff.mp hD x₀ hx₀
  refine ⟨min (min r₁ r₂) (δ / 4), lt_min (lt_min hr₁_pos hr₂_pos) (by positivity),
    fun {x} hx_dist ↦ ?_⟩
  have hx_r₁ : dist x x₀ < r₁ :=
    hx_dist.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hx_ball : x ∈ ball x₀ (δ / 4) :=
    mem_ball.mpr (hx_dist.trans_le (min_le_right _ _))
  have hB₁_sub_x : B₁ ⊆ ball x δ := fun y hy ↦ by
    have hy0 : dist y x₀ < δ / 2 := mem_ball.mp hy.2
    have hx0 : dist x x₀ < δ / 4 := mem_ball.mp hx_ball
    rw [mem_ball]
    calc dist y x ≤ dist y x₀ + dist x₀ x := dist_triangle y x₀ x
      _ = dist y x₀ + dist x x₀ := by rw [dist_comm x₀ x]
      _ < δ / 2 + δ / 4 := add_lt_add hy0 hx0
      _ < δ := by linarith
  have hB₁_sub_0 : B₁ ⊆ ball x₀ δ :=
    inter_subset_right.trans (ball_subset_ball (by linarith))
  have hI₁_x : |∫ y in B₁, brownianGreenFunction d D x y * q y| ≤ ε / 4 :=
    abs_setIntegral_green_le_of_subset_ball hd hD hB₁_m inter_subset_left hq hB₁_sub_x
      (hkato_bd δ hδ_pos hδ_lt x).1 (hkato_bd δ hδ_pos hδ_lt x).2
  have hI₁_0 : |∫ y in B₁, brownianGreenFunction d D x₀ y * q y| ≤ ε / 4 :=
    abs_setIntegral_green_le_of_subset_ball hd hD hB₁_m inter_subset_left hq hB₁_sub_0
      (hkato_bd δ hδ_pos hδ_lt x₀).1 (hkato_bd δ hδ_pos hδ_lt x₀).2
  have hI₂_diff : |(∫ y in B₂, brownianGreenFunction d D x y * q y) -
      (∫ y in B₂, brownianGreenFunction d D x₀ y * q y)| < ε / 2 := by
    simpa only [Real.dist_eq] using hr₁ hx_r₁
  have hint_x := (abs_brownianGreenPotential_le_greenTightNorm hd hD hq x).1
  have hint_0 := (abs_brownianGreenPotential_le_greenTightNorm hd hD hq x₀).1
  have hsplit_x := setIntegral_union (f := fun y ↦ brownianGreenFunction d D x y * q y)
    hdisj hB₂_m (hint_x.mono_set inter_subset_left) (hint_x.mono_set sdiff_subset)
  rw [hunion, ← brownianGreenPotential_def] at hsplit_x
  have hsplit_0 := setIntegral_union (f := fun y ↦ brownianGreenFunction d D x₀ y * q y)
    hdisj hB₂_m (hint_0.mono_set inter_subset_left) (hint_0.mono_set sdiff_subset)
  rw [hunion, ← brownianGreenPotential_def] at hsplit_0
  rw [Real.dist_eq, hsplit_x, hsplit_0]
  set a₁ := ∫ y in B₁, brownianGreenFunction d D x y * q y
  set a₂ := ∫ y in B₂, brownianGreenFunction d D x y * q y
  set b₁ := ∫ y in B₁, brownianGreenFunction d D x₀ y * q y
  set b₂ := ∫ y in B₂, brownianGreenFunction d D x₀ y * q y
  calc |(a₁ + a₂) - (b₁ + b₂)|
      = |(a₁ - b₁) + (a₂ - b₂)| := by ring_nf
    _ ≤ |a₁ - b₁| + |a₂ - b₂| := abs_add_le _ _
    _ ≤ (|a₁| + |b₁|) + |a₂ - b₂| := add_le_add_left (abs_sub a₁ b₁) _
    _ < (ε / 4 + ε / 4) + ε / 2 := add_lt_add_of_le_of_lt (add_le_add hI₁_x hI₁_0) hI₂_diff
    _ = ε := by ring

private lemma integrable_mul_of_locallyIntegrableOn_hasCompactSupport {d : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : LocallyIntegrableOn f D volume) (hg : Continuous g)
    (hsupp : HasCompactSupport g) (hsub : tsupport g ⊆ D) :
    Integrable (fun x ↦ f x * g x) volume ∧
      (∫ x in D, f x * g x) = ∫ x, f x * g x := by
  have hf_K : IntegrableOn f (tsupport g) volume :=
    hf.integrableOn_compact_subset hsub hsupp
  obtain ⟨C, hC⟩ := hsupp.exists_bound_of_continuousOn hg.continuousOn
  have hdom : Integrable (fun x ↦ (tsupport g).indicator (fun y ↦ C * ‖f y‖) x) volume :=
    (integrable_indicator_iff (isClosed_tsupport g).measurableSet).mpr (hf_K.norm.const_mul C)
  have hasm_K : AEStronglyMeasurable (fun x ↦ f x * g x) (volume.restrict (tsupport g)) :=
    hf_K.aestronglyMeasurable.mul hg.aestronglyMeasurable.restrict
  have hasm : AEStronglyMeasurable (fun x ↦ f x * g x) volume := by
    have hind : (tsupport g).indicator (fun x ↦ f x * g x) = fun x ↦ f x * g x := by
      ext x
      by_cases hx : x ∈ tsupport g
      · exact indicator_of_mem hx _
      · rw [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx, mul_zero]
    rw [← hind]
    exact (aestronglyMeasurable_indicator_iff (isClosed_tsupport g).measurableSet).mpr hasm_K
  have hint : Integrable (fun x ↦ f x * g x) volume := by
    refine hdom.mono' hasm (ae_of_all _ fun x ↦ ?_)
    by_cases hx : x ∈ tsupport g
    · rw [indicator_of_mem hx, norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hC x hx) (norm_nonneg _)
    · rw [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx, mul_zero, norm_zero]
  refine ⟨hint, setIntegral_eq_integral_of_forall_compl_eq_zero fun x hxD ↦ ?_⟩
  rw [image_eq_zero_of_notMem_tsupport fun hxK ↦ hxD (hsub hxK), mul_zero]

/-- **Distributional Poisson identity for Green potentials (bundled test functions)**: on a bounded
regular open set $D \subseteq \mathbb{R}^d$ ($d \ge 3$), for every Green-tight weight $q$ on $D$
and every test function $\psi \in \mathcal{D}(D, \mathbb{R})$,
$\frac{1}{2} \int_D (G_D q)(x)\,\Delta\psi(x)\,\mathrm{d}x = -\int_D q(x)\,\psi(x)\,\mathrm{d}x$.
-/
theorem integral_brownianGreenPotential_mul_laplacian_testFunction {d : ℕ} (hd : 3 ≤ d)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) (hbdd : IsBounded D)
    (hreg : ∀ ξ ∈ frontier D, ∃ w, TauCeti.IsBarrier D ξ w)
    {q : EuclideanSpace ℝ (Fin d) → ℝ} (hq : IsGreenTight D q)
    (ψ : 𝓓(⟨D, hD⟩, ℝ)) :
    (1 / 2 : ℝ) * (∫ x in D, brownianGreenPotential d D q x *
        Δ (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x) =
      -∫ x in D, q x * ψ x := by
  let μD : Measure (EuclideanSpace ℝ (Fin d)) := volume.restrict D
  let φ : EuclideanSpace ℝ (Fin d) → ℝ := ψ
  have hΔ_cont : Continuous (Δ φ) := (ψ.contDiff.of_le (by simp)).continuous_laplacian
  have hΔ_supp : HasCompactSupport (Δ φ) := ψ.hasCompactSupport.laplacian
  have hΔ_sub : tsupport (Δ φ) ⊆ D := (TauCeti.tsupport_laplacian_subset φ).trans ψ.tsupport_subset
  have hΔ_int : Integrable (Δ φ) μD :=
    (hΔ_cont.integrable_of_hasCompactSupport hΔ_supp).integrableOn
  let H : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun p ↦ brownianGreenFunction d D p.1 p.2 * q p.2 * Δ φ p.1
  have hH_m : Measurable H :=
    (((measurable_brownianGreenFunction d D).mul (hq.1.comp measurable_snd)).mul
      (hΔ_cont.measurable.comp measurable_fst))
  have hH_int : Integrable H (μD.prod μD) := by
    rw [integrable_prod_iff hH_m.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun x ↦
      ((abs_brownianGreenPotential_le_greenTightNorm hd hD hq x).1).mul_const (Δ φ x), ?_⟩
    have hm_outer : Measurable (fun x ↦ ∫ y, ‖H (x, y)‖ ∂μD) :=
      hH_m.norm.stronglyMeasurable.integral_prod_right'.measurable
    let C : ℝ := brownianNewtonianConst d * greenTightNorm D q
    refine (hΔ_int.norm.const_mul C).mono' hm_outer.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    have hnn : 0 ≤ ∫ y, ‖H (x, y)‖ ∂μD := integral_nonneg fun _ ↦ norm_nonneg _
    rw [Real.norm_of_nonneg hnn]
    have heq : (∫ y, ‖H (x, y)‖ ∂μD) =
        brownianGreenPotential d D (fun y ↦ |q y|) x * ‖Δ φ x‖ := by
      rw [brownianGreenPotential_def, ← integral_mul_const]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      dsimp only [H]
      rw [norm_mul, norm_mul, Real.norm_of_nonneg (brownianGreenFunction_nonneg d D x y),
        Real.norm_eq_abs]
    rw [heq]
    exact mul_le_mul_of_nonneg_right
      (abs_brownianGreenPotential_le_greenTightNorm hd hD hq x).2.1 (norm_nonneg _)
  have hslice_y : ∀ y ∈ D,
      (∫ x, brownianGreenFunction d D x y * Δ φ x ∂μD) = -2 * φ y := by
    intro y hy
    let hy_harm := brownianHarmonicOp d D (fun z ↦ brownianNewtonianKernel d (z - y))
    have hhy_harm : HarmonicOnNhd hy_harm D :=
      harmonicOnNhd_brownianHarmonicOp_newtonianKernel_sub hd hD hbdd hreg hy
    have hnull : μD ({y} : Set (EuclideanSpace ℝ (Fin d))) = 0 := by
      rw [Measure.restrict_apply (MeasurableSet.singleton y)]
      exact measure_mono_null inter_subset_left
        (volume_singleton_euclideanSpace_eq_zero (by omega) y)
    have hae_sub : (fun x ↦ brownianGreenFunction d D x y * Δ φ x) =ᵐ[μD]
        fun x ↦ brownianNewtonianKernel d (x - y) * Δ φ x - hy_harm x * Δ φ x := by
      filter_upwards [ae_restrict_mem hD.measurableSet, compl_mem_ae_iff.mpr hnull]
        with x hxD hx_ne
      rw [brownianGreenFunction_eq_sub_brownianHarmonicOp hd hD hxD hy hx_ne, sub_mul]
    have hN_int : Integrable (fun x ↦ brownianNewtonianKernel d (x - y) * Δ φ x) volume := by
      have h1 : Integrable (fun z ↦ TauCeti.newtonianKernel d z * Δ φ (z + y)) volume :=
        (TauCeti.locallyIntegrable_newtonianKernel d).integrable_smul_right_of_hasCompactSupport
          (hΔ_cont.comp (continuous_id.add continuous_const))
          (hΔ_supp.comp_homeomorph (Homeomorph.addRight y))
      have h2 := (h1.comp_sub_right y).const_mul 2
      refine h2.congr (ae_of_all _ fun x ↦ ?_)
      dsimp only [Function.comp_apply]
      rw [sub_add_cancel, ← mul_assoc, ← brownianNewtonianKernel_eq_two_mul_newtonianKernel hd]
    obtain ⟨hh_int, hh_eq⟩ := integrable_mul_of_locallyIntegrableOn_hasCompactSupport
      (hhy_harm.contDiffOn.continuousOn.locallyIntegrableOn hD.measurableSet)
      hΔ_cont hΔ_supp hΔ_sub
    have hN_D_eq : (∫ x, brownianNewtonianKernel d (x - y) * Δ φ x ∂μD) =
        ∫ x, brownianNewtonianKernel d (x - y) * Δ φ x :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hxD ↦ by
        rw [image_eq_zero_of_notMem_tsupport fun hxK ↦ hxD (hΔ_sub hxK), mul_zero]
    have hh_zero : ∫ x, hy_harm x * Δ φ x = 0 := by
      have hwh : HarmonicOnNhd hy_harm (⟨D, hD⟩ : Opens (EuclideanSpace ℝ (Fin d))) := hhy_harm
      rw [← hwh.integral_laplacian_smul_eq_zero (μ := volume) ψ]
      exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only [φ]; rw [smul_eq_mul, mul_comm])
    have hN_val : ∫ x, brownianNewtonianKernel d (x - y) * Δ φ x = -2 * φ y := by
      calc ∫ x, brownianNewtonianKernel d (x - y) * Δ φ x
          = ∫ x, 2 * (Δ φ x * TauCeti.newtonianKernel d (x - y)) := by
            refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
            dsimp only
            rw [brownianNewtonianKernel_eq_two_mul_newtonianKernel hd]; ring
        _ = 2 * ∫ x, Δ φ x * TauCeti.newtonianKernel d (x - y) := integral_const_mul 2 _
        _ = 2 * (-φ y) := by
            rw [TauCeti.integral_laplacian_mul_newtonianKernel_sub (by omega) (by omega)
              (ψ.contDiff.of_le (by simp)) ψ.hasCompactSupport y]
        _ = -2 * φ y := by ring
    rw [integral_congr_ae hae_sub, integral_sub hN_int.integrableOn hh_int.integrableOn,
      hN_D_eq, hh_eq, hh_zero, sub_zero, hN_val]
  have hswap : (∫ x, brownianGreenPotential d D q x * Δ φ x ∂μD) =
      ∫ y, q y * (-2 * φ y) ∂μD := by
    calc ∫ x, brownianGreenPotential d D q x * Δ φ x ∂μD
        = ∫ x, (∫ y, H (x, y) ∂μD) ∂μD := by
          refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
          dsimp only [H]
          rw [brownianGreenPotential_def, integral_mul_const]
      _ = ∫ y, (∫ x, H (x, y) ∂μD) ∂μD := integral_integral_swap hH_int
      _ = ∫ y, q y * (∫ x, brownianGreenFunction d D x y * Δ φ x ∂μD) ∂μD := by
          refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
          dsimp only
          have heq : (fun x ↦ H (x, y)) =
              fun x ↦ q y * (brownianGreenFunction d D x y * Δ φ x) := by
            ext x; dsimp only [H]; ring
          rw [heq, integral_const_mul]
      _ = ∫ y, q y * (-2 * φ y) ∂μD := by
          refine setIntegral_congr_fun hD.measurableSet fun y hy ↦ ?_
          rw [hslice_y y hy]
  change (1 / 2 : ℝ) * (∫ x, brownianGreenPotential d D q x * Δ φ x ∂μD) =
    -∫ y, q y * φ y ∂μD
  rw [hswap]
  have heq : (fun y ↦ q y * (-2 * φ y)) = fun y ↦ (-2 : ℝ) * (q y * φ y) := by ext y; ring
  rw [heq, integral_const_mul]
  ring

/-- **Distributional Poisson identity for Green potentials (unbundled smooth test functions)**: on
a bounded regular open set $D \subseteq \mathbb{R}^d$ ($d \ge 3$), for every Green-tight weight
$q$ on $D$ and every $\psi \in C_c^\infty(D)$,
$\frac{1}{2} \int_D (G_D q)(x)\,\Delta\psi(x)\,\mathrm{d}x = -\int_D q(x)\,\psi(x)\,\mathrm{d}x$.
-/
theorem integral_brownianGreenPotential_mul_laplacian_of_isGreenTight {d : ℕ} (hd : 3 ≤ d)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) (hbdd : IsBounded D)
    (hreg : ∀ ξ ∈ frontier D, ∃ w, TauCeti.IsBarrier D ξ w)
    {q : EuclideanSpace ℝ (Fin d) → ℝ} (hq : IsGreenTight D q)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hsupp : HasCompactSupport ψ) (hsub : tsupport ψ ⊆ D) :
    (1 / 2 : ℝ) * (∫ x in D, brownianGreenPotential d D q x * Δ ψ x) =
      -∫ x in D, q x * ψ x :=
  integral_brownianGreenPotential_mul_laplacian_testFunction hd hD hbdd hreg hq
    ⟨ψ, hψ, hsupp, hsub⟩

end GreenPotentialRegularity

/-! ### 2. Weak Schrödinger Equations and Weyl Green-Potential Cancellation -/

section WeakSchrodinger

/-- Weak (distributional) solution on an open set $D \subseteq \mathbb{R}^d$ to the steady
Schrödinger equation $\frac{1}{2}\Delta u + q u = 0$: $D$ is open, both $u$ and $q u$ are locally
integrable on $D$, and $\frac{1}{2}\int_D u\,\Delta\psi + \int_D q u\,\psi = 0$ for every smooth
test function $\psi$ compactly supported inside $D$. -/
def IsWeakSchrodingerOn {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    (q u : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  IsOpen D ∧ LocallyIntegrableOn u D volume ∧ LocallyIntegrableOn (q * u) D volume ∧
    ∀ ψ : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ D →
        (1 / 2 : ℝ) * (∫ x in D, u x * Δ ψ x) + ∫ x in D, q x * u x * ψ x = 0

/-- Explicit definitional unfolding of `IsWeakSchrodingerOn`. -/
lemma isWeakSchrodingerOn_def {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    (q u : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsWeakSchrodingerOn D q u =
      (IsOpen D ∧ LocallyIntegrableOn u D volume ∧ LocallyIntegrableOn (q * u) D volume ∧
        ∀ ψ : EuclideanSpace ℝ (Fin d) → ℝ,
          ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ D →
            (1 / 2 : ℝ) * (∫ x in D, u x * Δ ψ x) + ∫ x in D, q x * u x * ψ x = 0) := rfl

/-- Logical characterization of `IsWeakSchrodingerOn`. -/
@[simp, grind =]
lemma isWeakSchrodingerOn_iff {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    (q u : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsWeakSchrodingerOn D q u ↔
      IsOpen D ∧ LocallyIntegrableOn u D volume ∧ LocallyIntegrableOn (q * u) D volume ∧
        ∀ ψ : EuclideanSpace ℝ (Fin d) → ℝ,
          ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ D →
            (1 / 2 : ℝ) * (∫ x in D, u x * Δ ψ x) + ∫ x in D, q x * u x * ψ x = 0 := Iff.rfl

/-- Equivalence of `IsWeakSchrodingerOn D q u` on an open set $D$ with pairing against bundled
smooth test functions $\psi \in \mathcal{D}(D, \mathbb{R})$. -/
theorem isWeakSchrodingerOn_iff_testFunction {d : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    (q u : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsWeakSchrodingerOn D q u ↔
      LocallyIntegrableOn u D volume ∧ LocallyIntegrableOn (q * u) D volume ∧
        ∀ ψ : 𝓓(⟨D, hD⟩, ℝ),
          (1 / 2 : ℝ) * (∫ x in D, u x * Δ (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x) +
            ∫ x in D, q x * u x * ψ x = 0 := by
  refine ⟨fun ⟨_, hu, hqu, hpair⟩ ↦ ⟨hu, hqu, fun ψ ↦
      hpair ψ ψ.contDiff ψ.hasCompactSupport ψ.tsupport_subset⟩,
    fun ⟨hu, hqu, hpair⟩ ↦ ⟨hD, hu, hqu, fun ψ hψ hsupp hsub ↦
      hpair ⟨ψ, hψ, hsupp, hsub⟩⟩⟩

/-- Openness of $D$ extracted from `IsWeakSchrodingerOn D q u`. -/
theorem IsWeakSchrodingerOn.isOpen {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    {q u : EuclideanSpace ℝ (Fin d) → ℝ} (h : IsWeakSchrodingerOn D q u) :
    IsOpen D := h.1

/-- Local integrability of $u$ extracted from `IsWeakSchrodingerOn D q u`. -/
theorem IsWeakSchrodingerOn.locallyIntegrableOn {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    {q u : EuclideanSpace ℝ (Fin d) → ℝ} (h : IsWeakSchrodingerOn D q u) :
    LocallyIntegrableOn u D volume := h.2.1

/-- Local integrability of $q u$ extracted from `IsWeakSchrodingerOn D q u`. -/
theorem IsWeakSchrodingerOn.locallyIntegrableOn_mul {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    {q u : EuclideanSpace ℝ (Fin d) → ℝ} (h : IsWeakSchrodingerOn D q u) :
    LocallyIntegrableOn (q * u) D volume := h.2.2.1

/-- The zero function solves $\frac{1}{2}\Delta u + q u = 0$ weakly on every open set $D$. -/
theorem isWeakSchrodingerOn_zero {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD : IsOpen D) (q : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsWeakSchrodingerOn D q 0 := by
  refine ⟨hD, locallyIntegrableOn_zero, ?_, fun _ _ _ _ ↦ by simp⟩
  rw [mul_zero]
  exact locallyIntegrableOn_zero

/-- Weak Schrödinger solutions are closed under addition. -/
theorem IsWeakSchrodingerOn.add {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    {q u₁ u₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (h₁ : IsWeakSchrodingerOn D q u₁) (h₂ : IsWeakSchrodingerOn D q u₂) :
    IsWeakSchrodingerOn D q (u₁ + u₂) := by
  refine ⟨h₁.1, h₁.2.1.add h₂.2.1, ?_, fun ψ hψ hsupp hsub ↦ ?_⟩
  · rw [mul_add]
    exact h₁.2.2.1.add h₂.2.2.1
  · have hΔ_cont : Continuous (Δ ψ) := (hψ.of_le (by simp)).continuous_laplacian
    have hΔ_supp : HasCompactSupport (Δ ψ) := hsupp.laplacian
    have hΔ_sub : tsupport (Δ ψ) ⊆ D := (TauCeti.tsupport_laplacian_subset ψ).trans hsub
    have hi₁ := (integrable_mul_of_locallyIntegrableOn_hasCompactSupport
      h₁.2.1 hΔ_cont hΔ_supp hΔ_sub).1.integrableOn (s := D)
    have hi₂ := (integrable_mul_of_locallyIntegrableOn_hasCompactSupport
      h₂.2.1 hΔ_cont hΔ_supp hΔ_sub).1.integrableOn (s := D)
    have hqi₁ := (integrable_mul_of_locallyIntegrableOn_hasCompactSupport
      h₁.2.2.1 hψ.continuous hsupp hsub).1.integrableOn (s := D)
    have hqi₂ := (integrable_mul_of_locallyIntegrableOn_hasCompactSupport
      h₂.2.2.1 hψ.continuous hsupp hsub).1.integrableOn (s := D)
    have heq₁ : (fun x ↦ (u₁ + u₂) x * Δ ψ x) = fun x ↦ u₁ x * Δ ψ x + u₂ x * Δ ψ x := by
      ext x; simp [add_mul]
    have heq₂ : (fun x ↦ q x * (u₁ + u₂) x * ψ x) =
        fun x ↦ (q * u₁) x * ψ x + (q * u₂) x * ψ x := by
      ext x; simp [mul_add, add_mul]
    rw [heq₁, integral_add hi₁ hi₂, heq₂, integral_add hqi₁ hqi₂]
    have hp₁ := h₁.2.2.2 ψ hψ hsupp hsub
    have hp₂ := h₂.2.2.2 ψ hψ hsupp hsub
    dsimp only [Pi.mul_apply]
    linarith

/-- Weak Schrödinger solutions are closed under scalar multiplication. -/
theorem IsWeakSchrodingerOn.const_mul {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    {q u : EuclideanSpace ℝ (Fin d) → ℝ} (h : IsWeakSchrodingerOn D q u) (c : ℝ) :
    IsWeakSchrodingerOn D q (fun x ↦ c * u x) := by
  refine ⟨h.1, h.2.1.smul c, ?_, fun ψ hψ hsupp hsub ↦ ?_⟩
  · have heq : q * (fun x ↦ c * u x) = c • (q * u) := by ext x; dsimp; ring
    rw [heq]
    exact h.2.2.1.smul c
  · have heq₁ : (fun x ↦ c * u x * Δ ψ x) = fun x ↦ c * (u x * Δ ψ x) := by ext x; ring
    have heq₂ : (fun x ↦ q x * (c * u x) * ψ x) = fun x ↦ c * (q x * u x * ψ x) := by ext x; ring
    rw [heq₁, integral_const_mul, heq₂, integral_const_mul]
    have hp := h.2.2.2 ψ hψ hsupp hsub
    linear_combination c * hp

/-- Weak Schrödinger solutions are closed under negation. -/
theorem IsWeakSchrodingerOn.neg {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    {q u : EuclideanSpace ℝ (Fin d) → ℝ} (h : IsWeakSchrodingerOn D q u) :
    IsWeakSchrodingerOn D q (-u) := by
  have heq : (-u) = fun x ↦ (-1 : ℝ) * u x := by ext x; simp
  rw [heq]
  exact h.const_mul (-1)

/-- Weak Schrödinger solutions are closed under subtraction. -/
theorem IsWeakSchrodingerOn.sub {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    {q u₁ u₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (h₁ : IsWeakSchrodingerOn D q u₁) (h₂ : IsWeakSchrodingerOn D q u₂) :
    IsWeakSchrodingerOn D q (u₁ - u₂) := by
  rw [sub_eq_add_neg]
  exact h₁.add h₂.neg

/-- Congruence of `IsWeakSchrodingerOn` under replacing the potential $q_1$ by $q_2$ agreeing on
$D$. -/
theorem IsWeakSchrodingerOn.congr_potential {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    {q₁ q₂ u : EuclideanSpace ℝ (Fin d) → ℝ}
    (h : IsWeakSchrodingerOn D q₁ u) (hq : EqOn q₁ q₂ D) :
    IsWeakSchrodingerOn D q₂ u := by
  refine ⟨h.1, h.2.1, ?_, fun ψ hψ hsupp hsub ↦ ?_⟩
  · refine h.2.2.1.congr ?_
    filter_upwards [ae_restrict_mem h.1.measurableSet] with x hx
    simp [hq hx]
  · rw [← h.2.2.2 ψ hψ hsupp hsub]
    congr 1
    refine setIntegral_congr_fun h.1.measurableSet fun x hx ↦ ?_
    rw [hq hx]

/-- Every classical harmonic function on an open set $D$ solves $\frac{1}{2}\Delta u + 0 \cdot u =
0$ weakly on $D$. -/
theorem _root_.InnerProductSpace.HarmonicOnNhd.isWeakSchrodingerOn_zero {d : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : HarmonicOnNhd u D) (hD : IsOpen D) :
    IsWeakSchrodingerOn D 0 u := by
  rw [isWeakSchrodingerOn_iff_testFunction hD]
  refine ⟨hu.contDiffOn.continuousOn.locallyIntegrableOn hD.measurableSet, ?_, fun ψ ↦ ?_⟩
  · rw [zero_mul]; exact locallyIntegrableOn_zero
  · have hwh : HarmonicOnNhd u (⟨D, hD⟩ : Opens (EuclideanSpace ℝ (Fin d))) := hu
    have hz := hwh.integral_laplacian_smul_eq_zero (μ := volume) ψ
    have hΔ_sub : tsupport (Δ (ψ : EuclideanSpace ℝ (Fin d) → ℝ)) ⊆ D :=
      (TauCeti.tsupport_laplacian_subset (ψ : _ → ℝ)).trans ψ.tsupport_subset
    have hD_eq : (∫ x in D, u x * Δ (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x) =
        ∫ x, Δ (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x • u x := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hxD ↦ by
        rw [image_eq_zero_of_notMem_tsupport fun hxK ↦ hxD (hΔ_sub hxK), mul_zero]]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [smul_eq_mul, mul_comm]
    rw [hD_eq, hz]
    simp

/-- **Duhamel weak Schrödinger identity**: on a bounded regular open set $D \subseteq \mathbb{R}^d$
($d \ge 3$), if $h$ is harmonic on $D$, $q w$ is Green-tight on $D$, and $v = h + G_D(q w)$ on $D$
with $w = v$ on $D$, then $v$ solves $\frac{1}{2}\Delta v + q v = 0$ weakly on $D$. -/
theorem isWeakSchrodingerOn_brownianGreenPotential {d : ℕ} (hd : 3 ≤ d)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) (hbdd : IsBounded D)
    (hreg : ∀ ξ ∈ frontier D, ∃ u, TauCeti.IsBarrier D ξ u)
    {q h v w : EuclideanSpace ℝ (Fin d) → ℝ} (hh : HarmonicOnNhd h D)
    (hqw : IsGreenTight D (q * w))
    (hv : EqOn v (fun x ↦ h x + brownianGreenPotential d D (q * w) x) D)
    (hwv : EqOn w v D) :
    IsWeakSchrodingerOn D q v := by
  rw [isWeakSchrodingerOn_iff_testFunction hD]
  have hv_cont : ContinuousOn v D :=
    (hh.contDiffOn.continuousOn.add
      (continuousOn_brownianGreenPotential_of_isGreenTight hd hD hbdd hreg hqw)).congr hv
  have hqv_int : IntegrableOn (q * v) D volume :=
    (hqw.integrableOn hd hD hbdd).congr_fun
      (fun x hx ↦ by dsimp only [Pi.mul_apply]; rw [hwv hx]) hD.measurableSet
  refine ⟨hv_cont.locallyIntegrableOn hD.measurableSet, hqv_int.locallyIntegrableOn, fun ψ ↦ ?_⟩
  let φ : EuclideanSpace ℝ (Fin d) → ℝ := ψ
  have hΔ_cont : Continuous (Δ φ) := (ψ.contDiff.of_le (by simp)).continuous_laplacian
  have hΔ_supp : HasCompactSupport (Δ φ) := ψ.hasCompactSupport.laplacian
  have hΔ_sub : tsupport (Δ φ) ⊆ D := (TauCeti.tsupport_laplacian_subset φ).trans ψ.tsupport_subset
  have hh_int := (integrable_mul_of_locallyIntegrableOn_hasCompactSupport
    (hh.contDiffOn.continuousOn.locallyIntegrableOn hD.measurableSet)
    hΔ_cont hΔ_supp hΔ_sub).1.integrableOn (s := D)
  have hg_int := (integrable_mul_of_locallyIntegrableOn_hasCompactSupport
    ((continuousOn_brownianGreenPotential_of_isGreenTight hd hD hbdd hreg hqw).locallyIntegrableOn
      hD.measurableSet) hΔ_cont hΔ_supp hΔ_sub).1.integrableOn (s := D)
  have hv_split : (∫ x in D, v x * Δ φ x) =
      (∫ x in D, h x * Δ φ x) + ∫ x in D, brownianGreenPotential d D (q * w) x * Δ φ x := by
    rw [← integral_add hh_int hg_int]
    refine setIntegral_congr_fun hD.measurableSet fun x hx ↦ ?_
    rw [hv hx, add_mul]
  have hh_zero : ∫ x in D, h x * Δ φ x = 0 := by
    have hh0 := (hh.isWeakSchrodingerOn_zero hD).2.2.2 φ ψ.contDiff ψ.hasCompactSupport
      ψ.tsupport_subset
    simp only [Pi.zero_apply, zero_mul, integral_zero, add_zero] at hh0
    linarith
  have hpot := integral_brownianGreenPotential_mul_laplacian_testFunction hd hD hbdd hreg hqw ψ
  have hqw_eq : (∫ x in D, (q * w) x * φ x) = ∫ x in D, q x * v x * φ x :=
    setIntegral_congr_fun hD.measurableSet fun x hx ↦ by
      dsimp only [Pi.mul_apply]; rw [hwv hx]
  change (1 / 2 : ℝ) * (∫ x in D, v x * Δ φ x) + ∫ x in D, q x * v x * φ x = 0
  rw [hv_split, hh_zero, zero_add, hpot, hqw_eq]
  ring

/-- **Classical-to-weak Schrödinger bridge**: every function $u \in C^2(D)$ on an open set $D$
with $q u \in L^1_{\mathrm{loc}}(D)$ satisfying $\frac{1}{2}\Delta u + q u = 0$ pointwise on $D$
solves $\frac{1}{2}\Delta u + q u = 0$ in the weak sense on $D$. -/
theorem isWeakSchrodingerOn_of_contDiffOn {d : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {q u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiffOn ℝ 2 u D)
    (hqu : LocallyIntegrableOn (q * u) D volume)
    (hpde : ∀ x ∈ D, (1 / 2 : ℝ) * Δ u x + q x * u x = 0) :
    IsWeakSchrodingerOn D q u := by
  rw [isWeakSchrodingerOn_iff_testFunction hD]
  refine ⟨hu.continuousOn.locallyIntegrableOn hD.measurableSet, hqu, fun ψ ↦ ?_⟩
  let Ω : Opens (EuclideanSpace ℝ (Fin d)) := ⟨D, hD⟩
  have huΩ : ContDiffOn ℝ 2 u Ω := hu
  have hgreen := huΩ.integral_laplacian_smul_eq_integral_smul_laplacian (μ := volume) ψ
  have hΔ_sub : tsupport (Δ (ψ : EuclideanSpace ℝ (Fin d) → ℝ)) ⊆ D :=
    (TauCeti.tsupport_laplacian_subset (ψ : _ → ℝ)).trans ψ.tsupport_subset
  have hLHS : (∫ x in D, u x * Δ (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x) =
      ∫ x, Δ (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x • u x := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hxD ↦ by
      rw [image_eq_zero_of_notMem_tsupport fun hxK ↦ hxD (hΔ_sub hxK), mul_zero]]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [smul_eq_mul, mul_comm])
  have hRHS : (∫ x, (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x • Δ u x) =
      ∫ x in D, Δ u x * (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hxD ↦ by
      simp [ψ.zero_on_compl hxD]]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [smul_eq_mul, mul_comm])
  have hΔu_int := (integrable_mul_of_locallyIntegrableOn_hasCompactSupport
    ((hu.continuousOn_laplacian hD).locallyIntegrableOn hD.measurableSet)
    ψ.contDiff.continuous ψ.hasCompactSupport ψ.tsupport_subset).1.integrableOn (s := D)
  have hqu_int : IntegrableOn (fun x ↦ q x * u x * ψ x) D volume :=
    (integrable_mul_of_locallyIntegrableOn_hasCompactSupport
      hqu ψ.contDiff.continuous ψ.hasCompactSupport ψ.tsupport_subset).1.integrableOn (s := D)
  rw [hLHS, hgreen, hRHS, ← integral_const_mul, ← integral_add (hΔu_int.const_mul (1 / 2)) hqu_int]
  have hsum : (∫ x in D, (1 / 2 : ℝ) * (Δ u x * ψ x) + q x * u x * ψ x) =
      ∫ x in D, ((1 / 2 : ℝ) * Δ u x + q x * u x) * ψ x :=
    setIntegral_congr_fun hD.measurableSet fun x _ ↦ by ring
  rw [hsum]
  exact setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by rw [hpde x hx, zero_mul]

/-- **Weyl Green-potential cancellation**: on a bounded regular open set $D \subseteq \mathbb{R}^d$
($d \ge 3$), if $v$ is continuous on $D$, solves $\frac{1}{2}\Delta v + q v = 0$ weakly on $D$, and
$q v$ is Green-tight on $D$, then $v - G_D(q v)$ is classically harmonic on $D$. -/
theorem harmonicOnNhd_sub_brownianGreenPotential_of_isWeakSchrodingerOn {d : ℕ} (hd : 3 ≤ d)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) (hbdd : IsBounded D)
    (hreg : ∀ ξ ∈ frontier D, ∃ w, TauCeti.IsBarrier D ξ w)
    {q v : EuclideanSpace ℝ (Fin d) → ℝ} (hv_cont : ContinuousOn v D)
    (hv_weak : IsWeakSchrodingerOn D q v)
    (hqv : IsGreenTight D (fun x ↦ q x * v x)) :
    HarmonicOnNhd (fun x ↦ v x - brownianGreenPotential d D (fun y ↦ q y * v y) x) D := by
  let Ω : Opens (EuclideanSpace ℝ (Fin d)) := ⟨D, hD⟩
  let g : EuclideanSpace ℝ (Fin d) → ℝ := brownianGreenPotential d D (fun y ↦ q y * v y)
  let f₀ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ v x - g x
  have hg_cont : ContinuousOn g D :=
    continuousOn_brownianGreenPotential_of_isGreenTight hd hD hbdd hreg hqv
  have hf₀_cont : ContinuousOn f₀ Ω := hv_cont.sub hg_cont
  change HarmonicOnNhd f₀ (Ω : Set (EuclideanSpace ℝ (Fin d)))
  rw [TauCeti.harmonicOnNhd_iff_weaklyHarmonicOn (μ := volume) hf₀_cont,
    TauCeti.weaklyHarmonicOn_iff]
  refine ⟨hf₀_cont.locallyIntegrableOn hD.measurableSet, fun φ ↦ ?_⟩
  let ψ : EuclideanSpace ℝ (Fin d) → ℝ := φ
  have hΔ_cont : Continuous (Δ ψ) := (φ.contDiff.of_le (by simp)).continuous_laplacian
  have hΔ_supp : HasCompactSupport (Δ ψ) := φ.hasCompactSupport.laplacian
  have hΔ_sub : tsupport (Δ ψ) ⊆ D := (TauCeti.tsupport_laplacian_subset ψ).trans φ.tsupport_subset
  have hv_int := (integrable_mul_of_locallyIntegrableOn_hasCompactSupport
    hv_weak.2.1 hΔ_cont hΔ_supp hΔ_sub).1.integrableOn (s := D)
  have hg_int := (integrable_mul_of_locallyIntegrableOn_hasCompactSupport
    (hg_cont.locallyIntegrableOn hD.measurableSet) hΔ_cont hΔ_supp hΔ_sub).1.integrableOn (s := D)
  have hD_eq : (∫ x, Δ ψ x • f₀ x) = ∫ x in D, f₀ x * Δ ψ x := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hxD ↦ by
      rw [image_eq_zero_of_notMem_tsupport fun hxK ↦ hxD (hΔ_sub hxK), zero_smul]]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [smul_eq_mul, mul_comm])
  have hsub_int : (∫ x in D, f₀ x * Δ ψ x) =
      (∫ x in D, v x * Δ ψ x) - ∫ x in D, g x * Δ ψ x := by
    simp only [f₀, sub_mul]
    exact integral_sub hv_int hg_int
  have h1 := hv_weak.2.2.2 ψ φ.contDiff φ.hasCompactSupport φ.tsupport_subset
  have h2 := integral_brownianGreenPotential_mul_laplacian_testFunction hd hD hbdd hreg hqv φ
  change ∫ x, Δ ψ x • f₀ x = 0
  rw [hD_eq, hsub_int]
  linarith

end WeakSchrodinger

/-! ### 3. Exterior-Sphere Ball Regularity and 3D Radial Eigenfunction Counterexample -/

section BallRegularityAndEigenfunction

/-- **Perron–Wiener–Brelot barrier regularity of Euclidean balls** ($d \ge 3$): for any center
$c \in \mathbb{R}^d$, radius $R > 0$, and boundary point $\xi \in \mathrm{frontier}\,B(c, R)$,
$\xi$ admits an exterior-sphere Newtonian barrier on $B(c, R)$. -/
theorem isBarrier_ball {d : ℕ} (hd : 3 ≤ d) {c : EuclideanSpace ℝ (Fin d)}
    {R : ℝ} (hR : 0 < R) :
    ∀ ξ ∈ frontier (ball c R), ∃ w, TauCeti.IsBarrier (ball c R) ξ w := by
  intro ξ hξ
  have hd2 : d ≠ 2 := by omega
  have hξ_cl : ξ ∈ closedBall c R := closure_ball_subset_closedBall hξ.1
  have hξ_not : ξ ∉ ball c R := ((isOpen_ball (x := c) (ε := R)).frontier_eq ▸ hξ).2
  have hξ_norm : ‖ξ - c‖ = R :=
    le_antisymm (mem_closedBall.mp hξ_cl) (not_lt.mp (mem_ball.not.mp hξ_not))
  let y : EuclideanSpace ℝ (Fin d) := ξ + (ξ - c)
  have hξy_sub : ξ - y = -(ξ - c) := by dsimp only [y]; abel
  have hξy_norm : ‖ξ - y‖ = R := by rw [hξy_sub, norm_neg, hξ_norm]
  have hξy : ξ ≠ y := sub_ne_zero.mp (norm_ne_zero_iff.mp (by rw [hξy_norm]; exact hR.ne'))
  refine ⟨_, TauCeti.isBarrier_newtonianKernel_sub hd2 hξy fun x hx hxξ ↦ ?_⟩
  have hx_norm : ‖x - c‖ ≤ R := mem_closedBall.mp (closure_ball_subset_closedBall hx)
  let u : EuclideanSpace ℝ (Fin d) := x - c
  let v : EuclideanSpace ℝ (Fin d) := ξ - c
  have huv_pos : 0 < ‖u - v‖ ^ 2 := by
    have huv_ne : u - v ≠ 0 := by
      rw [show u - v = x - ξ by dsimp only [u, v]; abel]
      exact sub_ne_zero.mpr hxξ
    exact sq_pos_of_pos (norm_pos_iff.mpr huv_ne)
  have hxy_eq : x - y = u - (2 : ℝ) • v := by
    dsimp only [y, u, v]
    rw [two_smul]
    abel
  have hsq1 : ‖u - v‖ ^ 2 = ‖u‖ ^ 2 - 2 * ⟪u, v⟫ + ‖v‖ ^ 2 := norm_sub_sq_real u v
  have hsq2 : ‖u - (2 : ℝ) • v‖ ^ 2 = ‖u‖ ^ 2 - 2 * ⟪u, (2 : ℝ) • v⟫ + ‖(2 : ℝ) • v‖ ^ 2 :=
    norm_sub_sq_real u ((2 : ℝ) • v)
  rw [inner_smul_right, norm_smul, Real.norm_of_nonneg zero_le_two, mul_pow, hξ_norm] at hsq2
  rw [hξ_norm] at hsq1
  have hu_sq : ‖u‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg u) hx_norm 2
  have hgt_sq : R ^ 2 < ‖x - y‖ ^ 2 := by
    rw [hxy_eq]
    nlinarith
  rw [dist_eq_norm, dist_eq_norm, hξy_norm]
  nlinarith [norm_nonneg (x - y)]

/-- Three-dimensional radial Dirichlet eigenfunction
$u_1(x) = \pi$ at $x = 0$ and $\sin(\pi \|x\|) / \|x\|$ for $x \neq 0$, solving
$\frac{1}{2}\Delta u_1 + \frac{\pi^2}{2} u_1 = 0$ on $\mathbb{R}^3$ and vanishing on $S^2$. -/
noncomputable def radialSchrodingerEigenfun (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  if x = 0 then Real.pi else Real.sin (Real.pi * ‖x‖) / ‖x‖

/-- Definitional formula for `radialSchrodingerEigenfun`. -/
lemma radialSchrodingerEigenfun_def (x : EuclideanSpace ℝ (Fin 3)) :
    radialSchrodingerEigenfun x =
      if x = 0 then Real.pi else Real.sin (Real.pi * ‖x‖) / ‖x‖ := rfl

/-- Value of `radialSchrodingerEigenfun` at the origin. -/
@[simp]
theorem radialSchrodingerEigenfun_zero :
    radialSchrodingerEigenfun 0 = Real.pi := by
  simp [radialSchrodingerEigenfun_def]

/-- Off-origin formula for `radialSchrodingerEigenfun`. -/
theorem radialSchrodingerEigenfun_of_ne_zero {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    radialSchrodingerEigenfun x = Real.sin (Real.pi * ‖x‖) / ‖x‖ := by
  simp [radialSchrodingerEigenfun_def, hx]

/-- `radialSchrodingerEigenfun` vanishes identically on the unit sphere $S^2 \subset \mathbb{R}^3$.
-/
theorem radialSchrodingerEigenfun_of_mem_sphere {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    radialSchrodingerEigenfun x = 0 := by
  have hnorm : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx
  have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (by rw [hnorm]; exact one_ne_zero)
  rw [radialSchrodingerEigenfun_of_ne_zero hx0, hnorm, mul_one, Real.sin_pi, zero_div]

private noncomputable def radialEigenCoeff (n : ℕ) : ℝ :=
  (-1 : ℝ) ^ n * Real.pi ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ)

private noncomputable def radialEigenProfile (s : ℝ) : ℝ :=
  ∑' n : ℕ, radialEigenCoeff n * s ^ n

private lemma contDiff_radialEigenProfile :
    ContDiff ℝ (⊤ : ℕ∞) radialEigenProfile := by
  let p := FormalMultilinearSeries.ofScalars ℝ radialEigenCoeff
  have hc_ne : ∀ᶠ n in atTop, radialEigenCoeff n ≠ 0 :=
    Eventually.of_forall fun n ↦ div_ne_zero
      (mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ Real.pi_ne_zero))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  have hratio : Tendsto (fun n : ℕ ↦ ‖radialEigenCoeff (n + 1)‖ / ‖radialEigenCoeff n‖)
      atTop (𝓝 0) := by
    have heq : (fun n : ℕ ↦ ‖radialEigenCoeff (n + 1)‖ / ‖radialEigenCoeff n‖) =
        fun n : ℕ ↦ Real.pi ^ 2 / (((2 * n + 3) * (2 * n + 2) : ℕ) : ℝ) := by
      ext n
      dsimp only [radialEigenCoeff]
      have hf1 : (2 * (n + 1) + 1).factorial =
          (2 * n + 3) * ((2 * n + 2) * (2 * n + 1).factorial) := by
        rw [show 2 * (n + 1) + 1 = (2 * n + 2) + 1 by omega, Nat.factorial_succ,
          show 2 * n + 2 = (2 * n + 1) + 1 by omega, Nat.factorial_succ]
      have hp1 : Real.pi ^ (2 * (n + 1) + 1) = Real.pi ^ 2 * Real.pi ^ (2 * n + 1) := by
        rw [show 2 * (n + 1) + 1 = 2 + (2 * n + 1) by omega, pow_add]
      have hπ_pos : 0 < Real.pi ^ (2 * n + 1) := pow_pos Real.pi_pos _
      have hf_pos : 0 < ((2 * n + 1).factorial : ℝ) :=
        Nat.cast_pos.mpr (Nat.factorial_pos _)
      have h23_pos : 0 < ((2 * n + 3 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have h22_pos : 0 < ((2 * n + 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      simp only [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_pos Real.pi_pos, abs_of_pos hf_pos, hp1, hf1, Nat.cast_mul,
        abs_of_pos h23_pos, abs_of_pos h22_pos]
      field_simp [hπ_pos.ne', hf_pos.ne', h23_pos.ne', h22_pos.ne']
    rw [heq]
    have hden : Tendsto (fun n : ℕ ↦ (((2 * n + 3) * (2 * n + 2) : ℕ) : ℝ)) atTop atTop := by
      refine tendsto_natCast_atTop_atTop.comp ?_
      rw [Filter.tendsto_atTop]
      intro b
      exact eventually_atTop.mpr ⟨b, fun n hn ↦ by nlinarith⟩
    exact tendsto_const_nhds.div_atTop hden
  have hrad : p.radius = ⊤ :=
    FormalMultilinearSeries.ofScalars_radius_eq_top_of_tendsto ℝ radialEigenCoeff hc_ne hratio
  have hp : HasFPowerSeriesOnBall p.sum p 0 ⊤ :=
    hrad ▸ p.hasFPowerSeriesOnBall (by simp [hrad])
  have hsum_eq : radialEigenProfile = p.sum := by
    ext s
    have hs := hp.hasSum (y := s) (by simp)
    rw [zero_add, FormalMultilinearSeries.ofScalars_apply_eq'] at hs
    simpa only [radialEigenProfile, smul_eq_mul] using hs.tsum_eq
  rw [hsum_eq, contDiff_iff_contDiffAt]
  intro s
  have han : AnalyticAt ℝ p.sum s := hp.analyticAt_of_mem (by simp)
  simpa only [contDiffWithinAt_univ] using
    (han.analyticWithinAt (s := univ)).contDiffWithinAt

private lemma radialEigenProfile_zero : radialEigenProfile 0 = Real.pi := by
  rw [radialEigenProfile, tsum_eq_single 0 fun n hn ↦ by simp [zero_pow hn]]
  simp [radialEigenCoeff]

private lemma radialEigenProfile_sq_of_ne_zero {r : ℝ} (hr : r ≠ 0) :
    radialEigenProfile (r ^ 2) = Real.sin (Real.pi * r) / r := by
  have hsin := (Real.hasSum_sin (Real.pi * r)).div_const r
  have hterm : (fun n : ℕ ↦ ((-1 : ℝ) ^ n * (Real.pi * r) ^ (2 * n + 1) /
        ((2 * n + 1).factorial : ℝ)) / r) =
      fun n : ℕ ↦ radialEigenCoeff n * (r ^ 2) ^ n := by
    ext n
    dsimp only [radialEigenCoeff]
    rw [mul_pow, pow_add, pow_one, pow_mul]
    field_simp [hr]
    ring
  rw [hterm] at hsin
  exact hsin.tsum_eq

private lemma mul_radialEigenProfile_sq (r : ℝ) :
    r * radialEigenProfile (r ^ 2) = Real.sin (Real.pi * r) := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  · rw [radialEigenProfile_sq_of_ne_zero hr, mul_div_cancel₀ _ hr]

private lemma radialSchrodingerEigenfun_eq_profile (x : EuclideanSpace ℝ (Fin 3)) :
    radialSchrodingerEigenfun x = radialEigenProfile (‖x‖ ^ 2) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [radialEigenProfile_zero]
  · rw [radialSchrodingerEigenfun_of_ne_zero hx,
      radialEigenProfile_sq_of_ne_zero (norm_ne_zero_iff.mpr hx)]

private lemma radialEigenProfile_ode_of_nonneg {s : ℝ} (hs : 0 ≤ s) :
    4 * s * deriv (deriv radialEigenProfile) s + 6 * deriv radialEigenProfile s =
      -Real.pi ^ 2 * radialEigenProfile s := by
  let ρ := radialEigenProfile
  have hρ : ContDiff ℝ (⊤ : ℕ∞) ρ := contDiff_radialEigenProfile
  have hρ_diff : Differentiable ℝ ρ := hρ.differentiable (by simp)
  have hρ'_smooth : ContDiff ℝ (⊤ : ℕ∞) (deriv ρ) := (contDiff_infty_iff_deriv.mp hρ).2
  have hρ'_diff : Differentiable ℝ (deriv ρ) := hρ'_smooth.differentiable (by simp)
  have hρ''_cont : Continuous (deriv (deriv ρ)) :=
    ((contDiff_infty_iff_deriv.mp hρ'_smooth).2).continuous
  have hsq_deriv : ∀ r : ℝ, HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * r) r := fun r ↦ by
    simpa using hasDerivAt_pow 2 r
  have hd1 : ∀ r : ℝ, ρ (r ^ 2) + 2 * r ^ 2 * deriv ρ (r ^ 2) =
      Real.pi * Real.cos (Real.pi * r) := by
    intro r
    have h_ρsq := ((hρ_diff (r ^ 2)).hasDerivAt).comp r (hsq_deriv r)
    change HasDerivAt (fun t : ℝ ↦ ρ (t ^ 2)) (deriv ρ (r ^ 2) * (2 * r)) r at h_ρsq
    have hL : HasDerivAt (fun t : ℝ ↦ t * ρ (t ^ 2))
        (1 * ρ (r ^ 2) + r * (deriv ρ (r ^ 2) * (2 * r))) r :=
      (hasDerivAt_id r).mul h_ρsq
    have hR := (Real.hasDerivAt_sin (Real.pi * r)).comp r ((hasDerivAt_id r).const_mul Real.pi)
    change HasDerivAt (fun t : ℝ ↦ Real.sin (Real.pi * t))
      (Real.cos (Real.pi * r) * (Real.pi * 1)) r at hR
    rw [funext mul_radialEigenProfile_sq] at hL
    have heq := hL.unique hR
    linarith
  have hd2_pos : ∀ r : ℝ, 0 < r →
      4 * r ^ 2 * deriv (deriv ρ) (r ^ 2) + 6 * deriv ρ (r ^ 2) =
        -Real.pi ^ 2 * ρ (r ^ 2) := by
    intro r hr
    have h_ρsq := ((hρ_diff (r ^ 2)).hasDerivAt).comp r (hsq_deriv r)
    change HasDerivAt (fun t : ℝ ↦ ρ (t ^ 2)) (deriv ρ (r ^ 2) * (2 * r)) r at h_ρsq
    have h_2sq : HasDerivAt (fun t : ℝ ↦ 2 * t ^ 2) (2 * (2 * r)) r :=
      (hsq_deriv r).const_mul 2
    have h_ρ'sq := ((hρ'_diff (r ^ 2)).hasDerivAt).comp r (hsq_deriv r)
    change HasDerivAt (fun t : ℝ ↦ deriv ρ (t ^ 2))
      (deriv (deriv ρ) (r ^ 2) * (2 * r)) r at h_ρ'sq
    have hL : HasDerivAt (fun t : ℝ ↦ ρ (t ^ 2) + 2 * t ^ 2 * deriv ρ (t ^ 2))
        (deriv ρ (r ^ 2) * (2 * r) +
          ((2 * (2 * r)) * deriv ρ (r ^ 2) + (2 * r ^ 2) * (deriv (deriv ρ) (r ^ 2) * (2 * r))))
        r :=
      h_ρsq.add (h_2sq.mul h_ρ'sq)
    have hR := ((Real.hasDerivAt_cos (Real.pi * r)).comp r
      ((hasDerivAt_id r).const_mul Real.pi)).const_mul Real.pi
    change HasDerivAt (fun t : ℝ ↦ Real.pi * Real.cos (Real.pi * t))
      (Real.pi * (-Real.sin (Real.pi * r) * (Real.pi * 1))) r at hR
    rw [funext hd1] at hL
    have heq := hL.unique hR
    rw [← mul_radialEigenProfile_sq r] at heq
    have hmul : r * (4 * r ^ 2 * deriv (deriv ρ) (r ^ 2) + 6 * deriv ρ (r ^ 2)) =
        r * (-Real.pi ^ 2 * ρ (r ^ 2)) := by
      dsimp only [ρ] at heq ⊢
      linarith
    exact mul_left_cancel₀ hr.ne' hmul
  let F : ℝ → ℝ := fun t ↦ 4 * t * deriv (deriv ρ) t + 6 * deriv ρ t
  let G : ℝ → ℝ := fun t ↦ -Real.pi ^ 2 * ρ t
  have hFG_Ioi : EqOn F G (Ioi 0) := fun t ht ↦ by
    have ht0 : 0 < t := ht
    have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht0.le
    simpa only [F, G, hsq] using hd2_pos (Real.sqrt t) (Real.sqrt_pos.mpr ht0)
  have hF_cont : Continuous F :=
    (((continuous_const.mul continuous_id).mul hρ''_cont).add
      (continuous_const.mul hρ'_diff.continuous))
  have hG_cont : Continuous G := continuous_const.mul hρ_diff.continuous
  have hFG_Ici : EqOn F G (Ici 0) :=
    hFG_Ioi.of_subset_closure hF_cont.continuousOn hG_cont.continuousOn
      Ioi_subset_Ici_self (by rw [closure_Ioi])
  exact hFG_Ici hs

/-- `radialSchrodingerEigenfun` belongs to $C^\infty(\mathbb{R}^3)$. -/
theorem contDiff_radialSchrodingerEigenfun :
    ContDiff ℝ (⊤ : ℕ∞) radialSchrodingerEigenfun := by
  rw [funext radialSchrodingerEigenfun_eq_profile]
  exact contDiff_radialEigenProfile.comp (contDiff_norm_sq ℝ)

/-- Global classical eigenfunction equation on $\mathbb{R}^3$:
$\frac{1}{2}\Delta u_1(x) + \frac{\pi^2}{2} u_1(x) = 0$ for every $x \in \mathbb{R}^3$. -/
theorem laplacian_radialSchrodingerEigenfun (x : EuclideanSpace ℝ (Fin 3)) :
    (1 / 2 : ℝ) * Δ radialSchrodingerEigenfun x +
      (Real.pi ^ 2 / 2) * radialSchrodingerEigenfun x = 0 := by
  rw [funext radialSchrodingerEigenfun_eq_profile]
  dsimp only
  rw [(contDiff_radialEigenProfile.of_le (by simp)).contDiffAt.laplacian_comp_norm_sq (x := x),
    finrank_euclideanSpace_fin]
  have hode := radialEigenProfile_ode_of_nonneg (sq_nonneg ‖x‖)
  linarith

/-- **Resonant positive Kato eigenfunction counterexample on the unit ball in $\mathbb{R}^3$**:
on $D = B(0, 1) \subset \mathbb{R}^3$ with the positive bounded Kato potential
$q = \frac{\pi^2}{2}\mathbf{1}_{B(0, 1)}$, $q$ belongs to $K_3$ and is Green-tight on $D$, every
point of $\mathrm{frontier}\,D$ admits a barrier, and both `radialSchrodingerEigenfun` and $0$ are
bounded weak solutions on $D$ of $\frac{1}{2}\Delta u + q u = 0$ converging to $0$ controlled by
$0$, yet `radialSchrodingerEigenfun 0 = π ≠ 0`. -/
theorem radialSchrodingerEigenfun_counterexample_unitBall_three :
    let D : Set (EuclideanSpace ℝ (Fin 3)) := ball 0 1
    let q : EuclideanSpace ℝ (Fin 3) → ℝ := D.indicator (fun _ ↦ Real.pi ^ 2 / 2)
    IsKatoClass q ∧
      IsGreenTight D q ∧
      (∀ ξ ∈ frontier D, ∃ w, TauCeti.IsBarrier D ξ w) ∧
      ContDiff ℝ (⊤ : ℕ∞) radialSchrodingerEigenfun ∧
      IsBounded (radialSchrodingerEigenfun '' D) ∧
      IsWeakSchrodingerOn D q radialSchrodingerEigenfun ∧
      Filter.TendstoControlled D radialSchrodingerEigenfun 0 0 ∧
      IsWeakSchrodingerOn D q 0 ∧
      Filter.TendstoControlled D 0 0 0 ∧
      (radialSchrodingerEigenfun 0 = Real.pi ∧ radialSchrodingerEigenfun 0 ≠ 0) := by
  intro D q
  have hq_meas : Measurable q :=
    measurable_const.indicator isOpen_ball.measurableSet
  have hq_bdd : ∀ y : EuclideanSpace ℝ (Fin 3), |q y| ≤ Real.pi ^ 2 / 2 := fun y ↦ by
    by_cases hy : y ∈ D
    · simp only [q, indicator_of_mem hy, abs_of_pos (by positivity : 0 < Real.pi ^ 2 / 2), le_rfl]
    · simp only [q, indicator_of_notMem hy, abs_zero]
      positivity
  have hq_kato : IsKatoClass q := isKatoClass_of_bdd (by norm_num) hq_meas hq_bdd
  have hq_gt : IsGreenTight D q :=
    (isGreenTight_of_bddOn (by norm_num) isOpen_ball.measurableSet isBounded_ball hq_meas
      fun y _ ↦ hq_bdd y).1
  have hreg : ∀ ξ ∈ frontier D, ∃ w, TauCeti.IsBarrier D ξ w :=
    isBarrier_ball (by norm_num) zero_lt_one
  have hu_bdd : IsBounded (radialSchrodingerEigenfun '' D) :=
    ((isBounded_ball.isCompact_closure.image
      contDiff_radialSchrodingerEigenfun.continuous).isBounded).subset
      (image_mono subset_closure)
  have hu_weak : IsWeakSchrodingerOn D q radialSchrodingerEigenfun := by
    refine isWeakSchrodingerOn_of_contDiffOn isOpen_ball
      ((contDiff_radialSchrodingerEigenfun.of_le (by simp)).contDiffOn) ?_ fun x hx ↦ ?_
    · have hcont_qu : ContinuousOn (q * radialSchrodingerEigenfun) D :=
        ((continuousOn_const (c := Real.pi ^ 2 / 2)).mul
          contDiff_radialSchrodingerEigenfun.continuous.continuousOn).congr fun x hx ↦ by
            simp [q, indicator_of_mem hx]
      exact hcont_qu.locallyIntegrableOn isOpen_ball.measurableSet
    · dsimp only [q]
      rw [indicator_of_mem hx]
      exact laplacian_radialSchrodingerEigenfun x
  have hu_ctrl : Filter.TendstoControlled D radialSchrodingerEigenfun 0 0 := by
    refine Filter.tendstoControlled_of_tendsto_nhdsWithin (f := 0) (fun _ _ ↦ le_rfl)
      fun z hz ↦ ?_
    have hz_sp : z ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
      have hz_cl : z ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
        closure_ball_subset_closedBall hz.1
      have hz_not : z ∉ D := ((isOpen_ball (x := (0 : EuclideanSpace ℝ (Fin 3)))
        (ε := 1)).frontier_eq ▸ hz).2
      exact mem_sphere_zero_iff_norm.mpr
        (le_antisymm (mem_closedBall_zero_iff.mp hz_cl)
          (not_lt.mp (mem_ball_zero_iff.not.mp hz_not)))
    have hz0 : radialSchrodingerEigenfun z = 0 := radialSchrodingerEigenfun_of_mem_sphere hz_sp
    have htend : Tendsto radialSchrodingerEigenfun (𝓝[D] z) (𝓝 (radialSchrodingerEigenfun z)) :=
      (contDiff_radialSchrodingerEigenfun.continuous.continuousAt (x := z)).tendsto.mono_left
        nhdsWithin_le_nhds
    simpa only [Pi.zero_apply, hz0] using htend
  have h0_ctrl : Filter.TendstoControlled D 0 0 0 :=
    Filter.tendstoControlled_of_tendsto_nhdsWithin (f := 0) (fun _ _ ↦ le_rfl)
      fun _ _ ↦ tendsto_const_nhds
  exact ⟨hq_kato, hq_gt, hreg, contDiff_radialSchrodingerEigenfun, hu_bdd, hu_weak, hu_ctrl,
    isWeakSchrodingerOn_zero isOpen_ball q, h0_ctrl,
    ⟨radialSchrodingerEigenfun_zero, radialSchrodingerEigenfun_zero ▸ Real.pi_ne_zero⟩⟩

end BallRegularityAndEigenfunction

end ProbabilityTheory
