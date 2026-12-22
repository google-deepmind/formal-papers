module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import TauCeti.Analysis.ODE.Liouville.Green
public import TauCeti.Analysis.ODE.Liouville.Transformation

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Kerr Horizon Geometry, Tortoise Liouville Reduction, and Superradiant Flux Balance

For a Kerr black hole $(M, a)$, $\Delta_{M, a}(r) = r^2 - 2 M r + a^2$ governs the horizon radii
$r_\pm = M \pm \sqrt{M^2 - a^2}$ and Teukolsky's radial ODE. Rescaling $R$ to
`PaperLib.SpinTeukolsky.radialNormalProfile` eliminates $R'$ where $\Delta_{M, a} > 0$, composing
with `TauCeti.liouvilleTransform` via `PaperLib.SpinTeukolsky.complexLiouvilleTransform` yields
Teukolsky's tortoise Schrödinger ODE, and `PaperLib.SpinTeukolsky.complexWronskian` /
`PaperLib.SpinTeukolsky.waveFluxCurrent` yield superradiance under standard Lean axioms.

## Main definitions

* `PaperLib.SpinTeukolsky.kerrHorizonPoly`, `PaperLib.SpinTeukolsky.outerHorizonRadius`,
  `PaperLib.SpinTeukolsky.innerHorizonRadius`, `PaperLib.SpinTeukolsky.horizonAngularVelocity`,
  `PaperLib.SpinTeukolsky.outerSurfaceGravity`, `PaperLib.SpinTeukolsky.kerrTortoiseCoord`,
  `PaperLib.SpinTeukolsky.tortoiseMetricRatio`, `PaperLib.SpinTeukolsky.kerrRadialPhase`,
  `PaperLib.SpinTeukolsky.teukolskyRadialPotential`, `PaperLib.SpinTeukolsky.teukolskyRadialOp`.
* `PaperLib.SpinTeukolsky.radialNormalProfile`, `PaperLib.SpinTeukolsky.radialNormalPotential`,
  `PaperLib.SpinTeukolsky.complexLiouvilleTransform`,
  `PaperLib.SpinTeukolsky.teukolskyStretchingProfile`.
* `PaperLib.SpinTeukolsky.complexWronskian`, `PaperLib.SpinTeukolsky.waveFluxCurrent`,
  `PaperLib.SpinTeukolsky.scatteringInfinityWave`, `PaperLib.SpinTeukolsky.ingoingHorizonWave`.

## Main results

* `PaperLib.SpinTeukolsky.bijOn_kerrTortoiseCoord`,
  `PaperLib.SpinTeukolsky.hasDerivAt_kerrTortoiseCoord`,
  `PaperLib.SpinTeukolsky.strictMonoOn_kerrTortoiseCoord`: Kerr horizon factorization and tortoise
  diffeomorphism $(r_+(M, a), \infty) \to \mathbb{R}$.
* `PaperLib.SpinTeukolsky.radialNormalProfile_ode_iff`,
  `PaperLib.SpinTeukolsky.teukolskyRadialOp_eq_zero_iff`,
  `PaperLib.SpinTeukolsky.teukolsky_schwarzian_stretching_eq`,
  `PaperLib.SpinTeukolsky.deriv_deriv_complexLiouvilleTransform_radialNormalProfile`: normal-form
  elimination and tortoise Liouville reduction.
* `PaperLib.SpinTeukolsky.complexWronskian_eq_on_convex`,
  `PaperLib.SpinTeukolsky.waveFluxCurrent_eq_on_convex`,
  `PaperLib.SpinTeukolsky.zeldovich_starobinsky_flux_balance`,
  `PaperLib.SpinTeukolsky.superradiant_amplification_iff`: complex Wronskian conservation and
  Zel'dovich–Starobinsky superradiant flux balance.

## References

* R. H. Boyer, R. W. Lindquist, *Maximal Analytic Extension of the Kerr Metric*,
  J. Math. Phys. 8 (1967), DOI `10.1063/1.1705193`.
* J. M. Bardeen, B. Carter, S. W. Hawking, *The four laws of black hole mechanics*,
  Commun. Math. Phys. 31 (1973), DOI `10.1007/bf01645742`.
* P. P. Fiziev, *Classes of exact solutions to the Teukolsky master equation*,
  Class. Quant. Grav. 27 (2010), DOI `10.1088/0264-9381/27/13/135001`.
* M. Dafermos, I. Rodnianski, *A proof of the uniform boundedness of solutions to the wave equation
  on slowly rotating Kerr backgrounds*, Invent. Math. 185 (2011), DOI `10.1007/s00222-010-0309-0`.
* Y. Choquet-Bruhat, *General Relativity and the Einstein Equations*, Oxford Univ. Press (2008).
* R. Penrose, W. Rindler, *Spinors and Space-Time*, Cambridge University Press (1984).
* Elena Giorgi, Jingbo Wan, *Physical-space estimates for axisymmetric waves on extremal Kerr
  spacetime*, arXiv:2212.13164 (2022) (source licensed under CC BY 4.0).
-/

public section
open scoped Topology
namespace PaperLib.SpinTeukolsky

/-! ### Kerr Horizon Geometry and Radial Teukolsky Operators -/

/-- The Kerr metric horizon polynomial $\Delta_{M, a}(r) = r^2 - 2 M r + a^2$. -/
noncomputable def kerrHorizonPoly (M a r : ℝ) : ℝ := r ^ 2 - 2 * M * r + a ^ 2

/-- Function-level defining formula for `kerrHorizonPoly`. -/
theorem kerrHorizonPoly_def (M a : ℝ) :
    kerrHorizonPoly M a = fun r ↦ r ^ 2 - 2 * M * r + a ^ 2 := by rfl

/-- Pointwise evaluation of `kerrHorizonPoly M a` at $r$. -/
@[grind =] theorem kerrHorizonPoly_apply (M a r : ℝ) :
    kerrHorizonPoly M a r = r ^ 2 - 2 * M * r + a ^ 2 := by rfl

/-- The outer Kerr event horizon radius $r_+(M, a) = M + \sqrt{M^2 - a^2}$. -/
noncomputable def outerHorizonRadius (M a : ℝ) : ℝ := M + Real.sqrt (M ^ 2 - a ^ 2)

/-- Function-level defining formula for `outerHorizonRadius`. -/
theorem outerHorizonRadius_def (M : ℝ) :
    outerHorizonRadius M = fun a ↦ M + Real.sqrt (M ^ 2 - a ^ 2) := by rfl

/-- Evaluation of `outerHorizonRadius M a`. -/
@[grind =] theorem outerHorizonRadius_apply (M a : ℝ) :
    outerHorizonRadius M a = M + Real.sqrt (M ^ 2 - a ^ 2) := by rfl

/-- The inner Kerr Cauchy horizon radius $r_-(M, a) = M - \sqrt{M^2 - a^2}$. -/
noncomputable def innerHorizonRadius (M a : ℝ) : ℝ := M - Real.sqrt (M ^ 2 - a ^ 2)

/-- Function-level defining formula for `innerHorizonRadius`. -/
theorem innerHorizonRadius_def (M : ℝ) :
    innerHorizonRadius M = fun a ↦ M - Real.sqrt (M ^ 2 - a ^ 2) := by rfl

/-- Evaluation of `innerHorizonRadius M a`. -/
@[grind =] theorem innerHorizonRadius_apply (M a : ℝ) :
    innerHorizonRadius M a = M - Real.sqrt (M ^ 2 - a ^ 2) := by rfl

/-- The Kerr event horizon angular velocity $\Omega_{\mathrm{H}}(M, a) = a / (2 M r_+(M, a))$. -/
noncomputable def horizonAngularVelocity (M a : ℝ) : ℝ := a / (2 * M * outerHorizonRadius M a)

/-- Function-level defining formula for `horizonAngularVelocity`. -/
theorem horizonAngularVelocity_def (M : ℝ) :
    horizonAngularVelocity M = fun a ↦ a / (2 * M * outerHorizonRadius M a) := by rfl

/-- Evaluation of `horizonAngularVelocity M a`. -/
@[grind =] theorem horizonAngularVelocity_apply (M a : ℝ) :
    horizonAngularVelocity M a = a / (2 * M * outerHorizonRadius M a) := by rfl

/-- The Kerr outer surface gravity $\kappa_+(M, a) = (r_+ - r_-) / (2 (r_+^2 + a^2))$. -/
noncomputable def outerSurfaceGravity (M a : ℝ) : ℝ :=
  (outerHorizonRadius M a - innerHorizonRadius M a) / (2 * (outerHorizonRadius M a ^ 2 + a ^ 2))

/-- Function-level defining formula for `outerSurfaceGravity`. -/
theorem outerSurfaceGravity_def (M : ℝ) :
    outerSurfaceGravity M = fun a ↦ (outerHorizonRadius M a - innerHorizonRadius M a) /
      (2 * (outerHorizonRadius M a ^ 2 + a ^ 2)) := by rfl

/-- Evaluation of `outerSurfaceGravity M a`. -/
@[grind =] theorem outerSurfaceGravity_apply (M a : ℝ) :
    outerSurfaceGravity M a = (outerHorizonRadius M a - innerHorizonRadius M a) /
      (2 * (outerHorizonRadius M a ^ 2 + a ^ 2)) := by rfl

/-- The Kerr tortoise coordinate $r_*(M, a; r)$ on the exterior region $r > r_+(M, a)$. -/
noncomputable def kerrTortoiseCoord (M a r : ℝ) : ℝ :=
  r + 2 * M * outerHorizonRadius M a / (outerHorizonRadius M a - innerHorizonRadius M a) *
      Real.log (r - outerHorizonRadius M a) -
    2 * M * innerHorizonRadius M a / (outerHorizonRadius M a - innerHorizonRadius M a) *
      Real.log (r - innerHorizonRadius M a)

/-- Function-level defining formula for `kerrTortoiseCoord`. -/
theorem kerrTortoiseCoord_def (M a : ℝ) :
    kerrTortoiseCoord M a = fun r ↦
      r + 2 * M * outerHorizonRadius M a / (outerHorizonRadius M a - innerHorizonRadius M a) *
          Real.log (r - outerHorizonRadius M a) -
        2 * M * innerHorizonRadius M a / (outerHorizonRadius M a - innerHorizonRadius M a) *
          Real.log (r - innerHorizonRadius M a) := by rfl

/-- Pointwise evaluation of `kerrTortoiseCoord M a` at $r$. -/
@[grind =] theorem kerrTortoiseCoord_apply (M a r : ℝ) :
    kerrTortoiseCoord M a r =
      r + 2 * M * outerHorizonRadius M a / (outerHorizonRadius M a - innerHorizonRadius M a) *
          Real.log (r - outerHorizonRadius M a) -
        2 * M * innerHorizonRadius M a / (outerHorizonRadius M a - innerHorizonRadius M a) *
          Real.log (r - innerHorizonRadius M a) := by rfl

/-- The tortoise metric ratio $f^{\mathrm{tort}}_{M, a}(r) = \Delta_{M, a}(r) / (r^2 + a^2)$. -/
noncomputable def tortoiseMetricRatio (M a r : ℝ) : ℝ := kerrHorizonPoly M a r / (r ^ 2 + a ^ 2)

/-- Function-level defining formula for `tortoiseMetricRatio`. -/
theorem tortoiseMetricRatio_def (M a : ℝ) :
    tortoiseMetricRatio M a = fun r ↦ kerrHorizonPoly M a r / (r ^ 2 + a ^ 2) := by rfl

/-- Pointwise evaluation of `tortoiseMetricRatio M a` at $r$. -/
@[grind =] theorem tortoiseMetricRatio_apply (M a r : ℝ) :
    tortoiseMetricRatio M a r = kerrHorizonPoly M a r / (r ^ 2 + a ^ 2) := by rfl

/-- The Kerr radial phase polynomial $K_{a, m, \omega}(r) = (r^2 + a^2)\omega - a m$. -/
noncomputable def kerrRadialPhase (a m ω r : ℝ) : ℝ := (r ^ 2 + a ^ 2) * ω - a * m

/-- Function-level defining formula for `kerrRadialPhase`. -/
theorem kerrRadialPhase_def (a m ω : ℝ) :
    kerrRadialPhase a m ω = fun r ↦ (r ^ 2 + a ^ 2) * ω - a * m := by rfl

/-- Pointwise evaluation of `kerrRadialPhase a m ω` at $r$. -/
@[grind =] theorem kerrRadialPhase_apply (a m ω r : ℝ) :
    kerrRadialPhase a m ω r = (r ^ 2 + a ^ 2) * ω - a * m := by rfl

/-- The radial Teukolsky potential $V^{\mathrm{Teuk}}_{M, a, s, m, \omega, \lambda}(r)$. -/
noncomputable def teukolskyRadialPotential (M a s m ω : ℝ) (lam : ℂ) (r : ℝ) : ℂ :=
  (((kerrRadialPhase a m ω r : ℂ) ^ 2 -
      2 * Complex.I * s * (r - M) * (kerrRadialPhase a m ω r : ℂ)) /
    (kerrHorizonPoly M a r : ℂ)) + 4 * Complex.I * s * ω * r - lam

/-- Function-level defining formula for `teukolskyRadialPotential`. -/
theorem teukolskyRadialPotential_def (M a s m ω : ℝ) (lam : ℂ) :
    teukolskyRadialPotential M a s m ω lam = fun r ↦ (((kerrRadialPhase a m ω r : ℂ) ^ 2 -
      2 * Complex.I * s * (r - M) * (kerrRadialPhase a m ω r : ℂ)) /
      (kerrHorizonPoly M a r : ℂ)) + 4 * Complex.I * s * ω * r - lam := by rfl

/-- Pointwise evaluation of `teukolskyRadialPotential M a s m ω lam` at $r$. -/
@[grind =] theorem teukolskyRadialPotential_apply (M a s m ω : ℝ) (lam : ℂ) (r : ℝ) :
    teukolskyRadialPotential M a s m ω lam r = (((kerrRadialPhase a m ω r : ℂ) ^ 2 -
      2 * Complex.I * s * (r - M) * (kerrRadialPhase a m ω r : ℂ)) /
      (kerrHorizonPoly M a r : ℂ)) + 4 * Complex.I * s * ω * r - lam := by rfl

/-- The spin-weighted radial Teukolsky differential operator on $R : \mathbb{R} \to \mathbb{C}$. -/
noncomputable def teukolskyRadialOp (M a s m ω : ℝ) (lam : ℂ) (R : ℝ → ℂ) (r : ℝ) : ℂ :=
  (kerrHorizonPoly M a r : ℂ) * deriv (deriv R) r + (2 * (s + 1) * (r - M) : ℂ) * deriv R r +
    teukolskyRadialPotential M a s m ω lam r * R r

/-- Function-level defining formula for `teukolskyRadialOp`. -/
theorem teukolskyRadialOp_def (M a s m ω : ℝ) (lam : ℂ) (R : ℝ → ℂ) :
    teukolskyRadialOp M a s m ω lam R = fun r ↦ (kerrHorizonPoly M a r : ℂ) * deriv (deriv R) r +
      (2 * (s + 1) * (r - M) : ℂ) * deriv R r +
      teukolskyRadialPotential M a s m ω lam r * R r := by rfl

/-- Pointwise evaluation of `teukolskyRadialOp M a s m ω lam R` at $r$. -/
@[grind =] theorem teukolskyRadialOp_apply (M a s m ω : ℝ) (lam : ℂ) (R : ℝ → ℂ) (r : ℝ) :
    teukolskyRadialOp M a s m ω lam R r = (kerrHorizonPoly M a r : ℂ) * deriv (deriv R) r +
      (2 * (s + 1) * (r - M) : ℂ) * deriv R r +
      teukolskyRadialPotential M a s m ω lam r * R r := by rfl

/-- The bilinear complex Wronskian $\mathcal{W}(u, v)(x) = u(x) v'(x) - u'(x) v(x)$. -/
noncomputable def complexWronskian (u v : ℝ → ℂ) (x : ℝ) : ℂ := u x * deriv v x - deriv u x * v x

/-- Function-level defining formula for `complexWronskian`. -/
theorem complexWronskian_def (u v : ℝ → ℂ) :
    complexWronskian u v = fun x ↦ u x * deriv v x - deriv u x * v x := by rfl

/-- Pointwise evaluation of `complexWronskian u v` at $x$. -/
@[grind =] theorem complexWronskian_apply (u v : ℝ → ℂ) (x : ℝ) :
    complexWronskian u v x = u x * deriv v x - deriv u x * v x := by rfl

/-- The sesquilinear wave flux $\mathcal{J}[u](x) = \mathrm{Im}(\overline{u(x)}\, u'(x))$. -/
noncomputable def waveFluxCurrent (u : ℝ → ℂ) (x : ℝ) : ℝ := (starRingEnd ℂ (u x) * deriv u x).im

/-- Function-level defining formula for `waveFluxCurrent`. -/
theorem waveFluxCurrent_def (u : ℝ → ℂ) :
    waveFluxCurrent u = fun x ↦ (starRingEnd ℂ (u x) * deriv u x).im := by rfl

/-- Pointwise evaluation of `waveFluxCurrent u` at $x$. -/
@[grind =] theorem waveFluxCurrent_apply (u : ℝ → ℂ) (x : ℝ) :
    waveFluxCurrent u x = (starRingEnd ℂ (u x) * deriv u x).im := by rfl

/-! ### Horizon Factorization and Tortoise Coordinate Diffeomorphism -/

/-- The sum of the outer and inner Kerr horizon radii equals $2 M$. -/
theorem outerHorizonRadius_add_innerHorizonRadius (M a : ℝ) :
    outerHorizonRadius M a + innerHorizonRadius M a = 2 * M := by
  simp only [outerHorizonRadius_apply, innerHorizonRadius_apply]; ring

/-- The separation between outer and inner Kerr horizon radii equals $2 \sqrt{M^2 - a^2}$. -/
theorem outerHorizonRadius_sub_innerHorizonRadius (M a : ℝ) :
    outerHorizonRadius M a - innerHorizonRadius M a = 2 * Real.sqrt (M ^ 2 - a ^ 2) := by
  simp only [outerHorizonRadius_apply, innerHorizonRadius_apply]; ring

/-- The inner horizon radius never exceeds the outer horizon radius. -/
theorem innerHorizonRadius_le_outerHorizonRadius (M a : ℝ) :
    innerHorizonRadius M a ≤ outerHorizonRadius M a := by
  simp only [outerHorizonRadius_apply, innerHorizonRadius_apply]
  linarith [Real.sqrt_nonneg (M ^ 2 - a ^ 2)]

/-- Under $a^2 \le M^2$, the product of the outer and inner horizon radii equals $a^2$. -/
theorem outerHorizonRadius_mul_innerHorizonRadius {M a : ℝ} (ha : a ^ 2 ≤ M ^ 2) :
    outerHorizonRadius M a * innerHorizonRadius M a = a ^ 2 := by
  simp only [outerHorizonRadius_apply, innerHorizonRadius_apply]
  linear_combination -Real.sq_sqrt (sub_nonneg.mpr ha)

/-- Under $a^2 \le M^2$, $\Delta_{M, a}(r) = (r - r_+(M, a))(r - r_-(M, a))$ for all $r$. -/
theorem kerrHorizonPoly_eq_mul_roots {M a : ℝ} (ha : a ^ 2 ≤ M ^ 2) (r : ℝ) :
    kerrHorizonPoly M a r = (r - outerHorizonRadius M a) * (r - innerHorizonRadius M a) := by
  rw [kerrHorizonPoly_apply]
  linear_combination r * outerHorizonRadius_add_innerHorizonRadius M a -
    outerHorizonRadius_mul_innerHorizonRadius ha

/-- Under $a^2 \le M^2$, the outer horizon radius is a root of $\Delta_{M, a}$. -/
theorem kerrHorizonPoly_outerHorizonRadius {M a : ℝ} (ha : a ^ 2 ≤ M ^ 2) :
    kerrHorizonPoly M a (outerHorizonRadius M a) = 0 := by
  rw [kerrHorizonPoly_eq_mul_roots ha, sub_self, zero_mul]

/-- Under $a^2 \le M^2$, the inner horizon radius is a root of $\Delta_{M, a}$. -/
theorem kerrHorizonPoly_innerHorizonRadius {M a : ℝ} (ha : a ^ 2 ≤ M ^ 2) :
    kerrHorizonPoly M a (innerHorizonRadius M a) = 0 := by
  rw [kerrHorizonPoly_eq_mul_roots ha, sub_self, mul_zero]

/-- Under $a^2 \le M^2$, $r_+(M, a)^2 + a^2 = 2 M r_+(M, a)$. -/
theorem outerHorizonRadius_sq_add_sq {M a : ℝ} (ha : a ^ 2 ≤ M ^ 2) :
    outerHorizonRadius M a ^ 2 + a ^ 2 = 2 * M * outerHorizonRadius M a := by
  have h := kerrHorizonPoly_outerHorizonRadius ha; rw [kerrHorizonPoly_apply] at h; linarith

/-- Under $a^2 \le M^2$, $r_-(M, a)^2 + a^2 = 2 M r_-(M, a)$. -/
theorem innerHorizonRadius_sq_add_sq {M a : ℝ} (ha : a ^ 2 ≤ M ^ 2) :
    innerHorizonRadius M a ^ 2 + a ^ 2 = 2 * M * innerHorizonRadius M a := by
  have h := kerrHorizonPoly_innerHorizonRadius ha; rw [kerrHorizonPoly_apply] at h; linarith

/-- Under $a^2 \le M^2$, $\Delta_{M, a}(r) > 0$ at every exterior radius $r > r_+(M, a)$. -/
theorem kerrHorizonPoly_pos_of_gt_outerHorizonRadius {M a r : ℝ}
    (ha : a ^ 2 ≤ M ^ 2) (hr : outerHorizonRadius M a < r) : 0 < kerrHorizonPoly M a r := by
  rw [kerrHorizonPoly_eq_mul_roots ha]; exact mul_pos (sub_pos.mpr hr)
    (sub_pos.mpr ((innerHorizonRadius_le_outerHorizonRadius M a).trans_lt hr))

/-- Whenever $0 \le M$, the inner Kerr horizon radius $r_-(M, a)$ is nonnegative. -/
theorem innerHorizonRadius_nonneg {M : ℝ} (hM : 0 ≤ M) (a : ℝ) : 0 ≤ innerHorizonRadius M a := by
  rw [innerHorizonRadius_apply]; linarith [(Real.sqrt_le_sqrt
    (by linarith [sq_nonneg a] : M ^ 2 - a ^ 2 ≤ M ^ 2)).trans_eq (Real.sqrt_sq hM)]

/-- Whenever $0 < M$, the outer Kerr horizon radius $r_+(M, a)$ is strictly positive. -/
theorem outerHorizonRadius_pos {M : ℝ} (hM : 0 < M) (a : ℝ) : 0 < outerHorizonRadius M a := by
  rw [outerHorizonRadius_apply]; linarith [Real.sqrt_nonneg (M ^ 2 - a ^ 2)]

private lemma sq_lt_sq_of_abs_lt_pos {M a : ℝ} (hM : 0 < M) (ha : |a| < M) : a ^ 2 < M ^ 2 :=
  sq_lt_sq.mpr (by rwa [abs_of_pos hM])

/-- For $0 < M$ and $|a| < M$, the inner horizon radius satisfies $r_-(M, a) < M$. -/
theorem innerHorizonRadius_lt_mass {M a : ℝ} (hM : 0 < M) (ha : |a| < M) :
    innerHorizonRadius M a < M := by
  rw [innerHorizonRadius_apply]
  linarith [Real.sqrt_pos.mpr (sub_pos.mpr (sq_lt_sq_of_abs_lt_pos hM ha))]

/-- For $0 < M$ and $|a| < M$, the outer horizon radius satisfies $M < r_+(M, a)$. -/
theorem mass_lt_outerHorizonRadius {M a : ℝ} (hM : 0 < M) (ha : |a| < M) :
    M < outerHorizonRadius M a := by
  rw [outerHorizonRadius_apply]
  linarith [Real.sqrt_pos.mpr (sub_pos.mpr (sq_lt_sq_of_abs_lt_pos hM ha))]

/-- For $0 < M$ and $|a| < M$, $r_-(M, a) < r_+(M, a)$. -/
theorem innerHorizonRadius_lt_outerHorizonRadius {M a : ℝ} (hM : 0 < M) (ha : |a| < M) :
    innerHorizonRadius M a < outerHorizonRadius M a :=
  (innerHorizonRadius_lt_mass hM ha).trans (mass_lt_outerHorizonRadius hM ha)

/-- Under $a^2 \le M^2$, $\kappa_+(M, a) = \sqrt{M^2 - a^2} / (2 M r_+(M, a))$. -/
theorem outerSurfaceGravity_eq {M a : ℝ} (ha : a ^ 2 ≤ M ^ 2) :
    outerSurfaceGravity M a = Real.sqrt (M ^ 2 - a ^ 2) / (2 * M * outerHorizonRadius M a) := by
  rw [outerSurfaceGravity_apply, outerHorizonRadius_sub_innerHorizonRadius,
    outerHorizonRadius_sq_add_sq ha]
  exact mul_div_mul_left _ _ two_ne_zero

/-- For $0 < M$ and $|a| < M$, the outer horizon surface gravity $\kappa_+(M, a)$ is positive. -/
theorem outerSurfaceGravity_pos {M a : ℝ} (hM : 0 < M) (ha : |a| < M) :
    0 < outerSurfaceGravity M a := by
  rw [outerSurfaceGravity_eq (sq_lt_sq_of_abs_lt_pos hM ha).le]
  exact div_pos (Real.sqrt_pos.mpr (sub_pos.mpr (sq_lt_sq_of_abs_lt_pos hM ha)))
    (mul_pos (mul_pos two_pos hM) (outerHorizonRadius_pos hM a))

/-- Whenever $\Delta_{M, a}(y) > 0$, we necessarily have $y^2 + a^2 > 0$. -/
theorem sq_add_sq_pos_of_kerrHorizonPoly_pos {M a y : ℝ} (hΔ : 0 < kerrHorizonPoly M a y) :
    0 < y ^ 2 + a ^ 2 := by
  by_contra hle; have hy : y = 0 := by nlinarith [sq_nonneg y, sq_nonneg a]
  have ha : a = 0 := by nlinarith [sq_nonneg y, sq_nonneg a]
  rw [kerrHorizonPoly_apply, hy, ha] at hΔ; norm_num at hΔ

/-- Whenever $\Delta_{M, a}(y) > 0$, the tortoise metric ratio $f^{\mathrm{tort}}_{M, a}(y) >
0$. -/
theorem tortoiseMetricRatio_pos_of_kerrHorizonPoly_pos {M a y : ℝ}
    (hΔ : 0 < kerrHorizonPoly M a y) : 0 < tortoiseMetricRatio M a y :=
  div_pos hΔ (sq_add_sq_pos_of_kerrHorizonPoly_pos hΔ)

/-- For $0 < M$, $|a| < M$, and $r > r_+(M, a)$, `kerrTortoiseCoord` has derivative
$(r^2 + a^2) / \Delta_{M, a}(r)$ at $r$. -/
theorem hasDerivAt_kerrTortoiseCoord {M a r : ℝ}
    (hM : 0 < M) (ha : |a| < M) (hr : outerHorizonRadius M a < r) :
    HasDerivAt (kerrTortoiseCoord M a) ((r ^ 2 + a ^ 2) / kerrHorizonPoly M a r) r := by
  have ha_sq : a ^ 2 ≤ M ^ 2 := (sq_lt_sq_of_abs_lt_pos hM ha).le
  have hlt := innerHorizonRadius_lt_outerHorizonRadius hM ha
  have hp_ne := (sub_pos.mpr hr).ne'; have hm_ne := (sub_pos.mpr (hlt.trans hr)).ne'
  have hdiff := (sub_pos.mpr hlt).ne'
  have hd1 : HasDerivAt (fun y ↦ Real.log (y - outerHorizonRadius M a))
      (1 / (r - outerHorizonRadius M a)) r := ((hasDerivAt_id r).sub_const _).log hp_ne
  have hd2 : HasDerivAt (fun y ↦ Real.log (y - innerHorizonRadius M a))
      (1 / (r - innerHorizonRadius M a)) r := ((hasDerivAt_id r).sub_const _).log hm_ne
  refine (show HasDerivAt (kerrTortoiseCoord M a) _ r from
    ((hasDerivAt_id r).add (hd1.const_mul _)).sub (hd2.const_mul _)).congr_deriv ?_
  have hfac := kerrHorizonPoly_eq_mul_roots ha_sq r
  rw [hfac]; field_simp
  linear_combination (outerHorizonRadius M a - innerHorizonRadius M a) *
    (hfac.symm.trans (kerrHorizonPoly_apply M a r))

/-- For $0 < M$, $|a| < M$, and $r > r_+(M, a)$, `deriv (kerrTortoiseCoord M a) r` equals
$(f^{\mathrm{tort}}_{M, a}(r))^{-1}$ and is strictly positive. -/
theorem deriv_kerrTortoiseCoord {M a r : ℝ}
    (hM : 0 < M) (ha : |a| < M) (hr : outerHorizonRadius M a < r) :
    deriv (kerrTortoiseCoord M a) r = (tortoiseMetricRatio M a r)⁻¹ ∧
      0 < deriv (kerrTortoiseCoord M a) r := by
  have hΔ := kerrHorizonPoly_pos_of_gt_outerHorizonRadius (sq_lt_sq_of_abs_lt_pos hM ha).le hr
  rw [(hasDerivAt_kerrTortoiseCoord hM ha hr).deriv, tortoiseMetricRatio_apply, inv_div]
  exact ⟨rfl, div_pos (sq_add_sq_pos_of_kerrHorizonPoly_pos hΔ) hΔ⟩

/-- For $0 < M$ and $|a| < M$, `kerrTortoiseCoord M a` is smooth on $(r_+(M, a), \infty)$. -/
theorem contDiffOn_kerrTortoiseCoord {M a : ℝ} (hM : 0 < M) (ha : |a| < M) :
    ContDiffOn ℝ ⊤ (kerrTortoiseCoord M a) (Set.Ioi (outerHorizonRadius M a)) := fun r hr ↦ by
  have hlt := innerHorizonRadius_lt_outerHorizonRadius hM ha
  have hc1 : ContDiffAt ℝ ⊤ (fun y ↦ Real.log (y - outerHorizonRadius M a)) r :=
    (contDiffAt_id.sub contDiffAt_const).log (sub_pos.mpr hr).ne'
  have hc2 : ContDiffAt ℝ ⊤ (fun y ↦ Real.log (y - innerHorizonRadius M a)) r :=
    (contDiffAt_id.sub contDiffAt_const).log (sub_pos.mpr (hlt.trans hr)).ne'
  exact ((contDiffAt_id.add (contDiffAt_const.mul hc1)).sub
    (contDiffAt_const.mul hc2)).contDiffWithinAt

/-- For $0 < M$ and $|a| < M$, `kerrTortoiseCoord M a` is strictly increasing on $(r_+(M, a),
\infty)$. -/
theorem strictMonoOn_kerrTortoiseCoord {M a : ℝ} (hM : 0 < M) (ha : |a| < M) :
    StrictMonoOn (kerrTortoiseCoord M a) (Set.Ioi (outerHorizonRadius M a)) :=
  strictMonoOn_of_deriv_pos (convex_Ioi _) (contDiffOn_kerrTortoiseCoord hM ha).continuousOn
    fun _ hr ↦ (deriv_kerrTortoiseCoord hM ha (by rwa [interior_Ioi] at hr)).2

/-- As $r \to r_+(M, a)^+$ for $0 < M$ and $|a| < M$, `kerrTortoiseCoord M a` tends to $-\infty$. -/
theorem tendsto_kerrTortoiseCoord_nhdsWithin_outerHorizonRadius {M a : ℝ}
    (hM : 0 < M) (ha : |a| < M) : Filter.Tendsto (kerrTortoiseCoord M a)
      (nhdsWithin (outerHorizonRadius M a) (Set.Ioi (outerHorizonRadius M a))) Filter.atBot := by
  set rp := outerHorizonRadius M a; set rm := innerHorizonRadius M a
  set cp := 2 * M * rp / (rp - rm); set cm := 2 * M * rm / (rp - rm)
  have hlt : rm < rp := innerHorizonRadius_lt_outerHorizonRadius hM ha
  have hcp := div_pos (mul_pos (mul_pos two_pos hM) (outerHorizonRadius_pos hM a)) (sub_pos.mpr hlt)
  have hfin : Filter.Tendsto (fun r ↦ r - cm * Real.log (r - rm))
      (nhdsWithin rp (Set.Ioi rp)) (𝓝 (rp - cm * Real.log (rp - rm))) :=
    (continuousAt_id.sub (continuousAt_const.mul ((continuousAt_id.sub continuousAt_const).log
      (sub_pos.mpr hlt).ne'))).tendsto.mono_left nhdsWithin_le_nhds
  have hc : ContinuousAt (fun r : ℝ ↦ r - rp) rp := continuousAt_id.sub continuousAt_const
  have hsub : Filter.Tendsto (fun r ↦ r - rp) (nhdsWithin rp (Set.Ioi rp)) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa [sub_self] using hc.tendsto.mono_left nhdsWithin_le_nhds,
      by filter_upwards [self_mem_nhdsWithin] with r hr using sub_pos.mpr hr⟩
  refine (hfin.add_atBot (Filter.Tendsto.const_mul_atBot hcp
    (Real.tendsto_log_nhdsGT_zero.comp hsub))).congr fun r ↦ by
    change (r - cm * Real.log (r - rm)) + cp * Real.log (r - rp) = _
    rw [kerrTortoiseCoord_apply]; ring

/-- As $r \to +\infty$ with $0 < M$ and $|a| < M$, `kerrTortoiseCoord M a r` tends to $+\infty$. -/
theorem tendsto_kerrTortoiseCoord_atTop {M a : ℝ} (hM : 0 < M) (ha : |a| < M) :
    Filter.Tendsto (kerrTortoiseCoord M a) Filter.atTop Filter.atTop := by
  set r₀ := outerHorizonRadius M a + 1; have hr₀ : outerHorizonRadius M a < r₀ := lt_add_one _
  have hmono : StrictMonoOn (fun r ↦ kerrTortoiseCoord M a r - r)
      (Set.Ioi (outerHorizonRadius M a)) :=
    strictMonoOn_of_deriv_pos (convex_Ioi _)
      ((contDiffOn_kerrTortoiseCoord hM ha).continuousOn.sub continuousOn_id) fun r hr ↦ by
      rw [interior_Ioi] at hr
      have hd : HasDerivAt (fun y ↦ kerrTortoiseCoord M a y - y) _ r :=
        (hasDerivAt_kerrTortoiseCoord hM ha hr).sub (hasDerivAt_id r)
      have hΔ := kerrHorizonPoly_pos_of_gt_outerHorizonRadius (sq_lt_sq_of_abs_lt_pos hM ha).le hr
      have heq : (r ^ 2 + a ^ 2) / kerrHorizonPoly M a r - 1 = 2 * M * r / kerrHorizonPoly M a r :=
        by have hne := hΔ.ne'; field_simp; rw [kerrHorizonPoly_apply]; ring
      rw [hd.deriv, heq]
      exact div_pos (mul_pos (mul_pos two_pos hM) ((outerHorizonRadius_pos hM a).trans hr)) hΔ
  refine Filter.tendsto_atTop_mono' Filter.atTop
    (f₁ := fun r ↦ r + (kerrTortoiseCoord M a r₀ - r₀)) ?_
    (Filter.tendsto_id.atTop_add tendsto_const_nhds)
  filter_upwards [Filter.eventually_ge_atTop r₀] with r hr
  linarith [hmono.monotoneOn hr₀ (hr₀.trans_le hr) hr]

/-- For $0 < M$ and $|a| < M$, `kerrTortoiseCoord M a` maps $(r_+(M, a), \infty)$ bijectively onto
$\mathbb{R}$. -/
theorem bijOn_kerrTortoiseCoord {M a : ℝ} (hM : 0 < M) (ha : |a| < M) :
    Set.BijOn (kerrTortoiseCoord M a) (Set.Ioi (outerHorizonRadius M a)) Set.univ := by
  refine ⟨fun _ _ ↦ trivial, (strictMonoOn_kerrTortoiseCoord hM ha).injOn, fun y _ ↦ ?_⟩
  have hne_bot := nhdsWithin_Ioi_neBot (le_rfl : outerHorizonRadius M a ≤ outerHorizonRadius M a)
  obtain ⟨r₁, hr₁_lt, hr₁_mem⟩ := (((tendsto_kerrTortoiseCoord_nhdsWithin_outerHorizonRadius hM
    ha).eventually (Filter.eventually_lt_atBot y)).and self_mem_nhdsWithin).exists
  obtain ⟨r₂, hr₂_gt, hr₂_mem⟩ := (((tendsto_kerrTortoiseCoord_atTop hM ha).eventually
    (Filter.eventually_gt_atTop y)).and (Filter.eventually_gt_atTop _)).exists
  have hr₁₂ : r₁ ≤ r₂ := le_of_not_gt fun hlt ↦
    not_lt_of_gt (hr₁_lt.trans hr₂_gt) (strictMonoOn_kerrTortoiseCoord hM ha hr₂_mem hr₁_mem hlt)
  obtain ⟨r, hr_icc, hry⟩ := intermediate_value_Icc hr₁₂
    ((contDiffOn_kerrTortoiseCoord hM ha).continuousOn.mono fun r hr ↦ lt_of_lt_of_le hr₁_mem hr.1)
    ⟨hr₁_lt.le, hr₂_gt.le⟩
  exact ⟨r, lt_of_lt_of_le hr₁_mem hr_icc.1, hry⟩

/-! ### Normal-Form Elimination and Tortoise Liouville Reduction -/

/-- The normal-form radial profile $Y(r) = \Delta_{M, a}(r)^{(s + 1)/2} R(r)$. -/
noncomputable def radialNormalProfile (M a s : ℝ) (R : ℝ → ℂ) (r : ℝ) : ℂ :=
  ((kerrHorizonPoly M a r) ^ ((s + 1) / 2) : ℝ) * R r

/-- Function-level defining formula for `radialNormalProfile`. -/
theorem radialNormalProfile_def (M a s : ℝ) (R : ℝ → ℂ) :
    radialNormalProfile M a s R = fun r ↦ ((kerrHorizonPoly M a r) ^ ((s + 1) / 2) : ℝ) * R r := by
  rfl

/-- Pointwise evaluation of `radialNormalProfile M a s R` at $r$. -/
@[grind =] theorem radialNormalProfile_apply (M a s : ℝ) (R : ℝ → ℂ) (r : ℝ) :
    radialNormalProfile M a s R r = ((kerrHorizonPoly M a r) ^ ((s + 1) / 2) : ℝ) * R r := by rfl

/-- The normal-form radial potential $Q_{M, a, s, V}(r)$ for $V : \mathbb{R} \to \mathbb{C}$. -/
noncomputable def radialNormalPotential (M a s : ℝ) (V : ℝ → ℂ) (r : ℝ) : ℂ :=
  -V r / (kerrHorizonPoly M a r : ℂ) +
    ((s * (s + 1) * (r - M) ^ 2 - (s + 1) * (M ^ 2 - a ^ 2)) / kerrHorizonPoly M a r ^ 2 : ℝ)

/-- Function-level defining formula for `radialNormalPotential`. -/
theorem radialNormalPotential_def (M a s : ℝ) (V : ℝ → ℂ) :
    radialNormalPotential M a s V = fun r ↦ -V r / (kerrHorizonPoly M a r : ℂ) +
      ((s * (s + 1) * (r - M) ^ 2 - (s + 1) * (M ^ 2 - a ^ 2)) /
        kerrHorizonPoly M a r ^ 2 : ℝ) := by rfl

/-- Pointwise evaluation of `radialNormalPotential M a s V` at $r$. -/
@[grind =] theorem radialNormalPotential_apply (M a s : ℝ) (V : ℝ → ℂ) (r : ℝ) :
    radialNormalPotential M a s V r = -V r / (kerrHorizonPoly M a r : ℂ) +
      ((s * (s + 1) * (r - M) ^ 2 - (s + 1) * (M ^ 2 - a ^ 2)) /
        kerrHorizonPoly M a r ^ 2 : ℝ) := by rfl

private lemma contDiff_kerrHorizonPoly (M a : ℝ) (n : WithTop ℕ∞) :
    ContDiff ℝ n (kerrHorizonPoly M a) :=
  ((contDiff_id.pow 2).sub (contDiff_const.mul contDiff_id)).add contDiff_const

private lemma hasDerivAt_kerrHorizonPoly (M a y : ℝ) :
    HasDerivAt (kerrHorizonPoly M a) (2 * (y - M)) y :=
  (((hasDerivAt_pow 2 y).sub ((hasDerivAt_id y).const_mul (2 * M))).add
    (hasDerivAt_const y (a ^ 2))).congr_deriv (by ring)

private lemma hasDerivAt_kerrHorizonPoly_rpow {M a y : ℝ} (q : ℝ) (hΔ : 0 < kerrHorizonPoly M a y) :
    HasDerivAt (fun t ↦ kerrHorizonPoly M a t ^ q)
      (2 * q * (y - M) * kerrHorizonPoly M a y ^ (q - 1)) y :=
  ((hasDerivAt_kerrHorizonPoly M a y).rpow_const (Or.inl hΔ.ne')).congr_deriv (by ring)

private lemma deriv_deriv_ofReal_mul {φ : ℝ → ℝ} {R : ℝ → ℂ} {r : ℝ}
    (hφ : ContDiffAt ℝ 2 φ r) (hR : ContDiffAt ℝ 2 R r) :
    deriv (deriv (fun y ↦ ((φ y : ℝ) : ℂ) * R y)) r =
      ((deriv (deriv φ) r : ℝ) : ℂ) * R r + 2 * ((deriv φ r : ℝ) : ℂ) * deriv R r +
        ((φ r : ℝ) : ℂ) * deriv (deriv R) r := by
  have hφ' : ContDiffAt ℝ 1 (deriv φ) r := hφ.derivWithin (by norm_num)
  have hR' : ContDiffAt ℝ 1 (deriv R) r := hR.derivWithin (by norm_num)
  have heq : deriv (fun y ↦ ((φ y : ℝ) : ℂ) * R y) =ᶠ[𝓝 r]
      fun t ↦ ((deriv φ t : ℝ) : ℂ) * R t + ((φ t : ℝ) : ℂ) * deriv R t := by
    filter_upwards [hφ.eventually (by norm_num), hR.eventually (by norm_num)] with t hφt hRt
    exact ((hφt.differentiableAt (by norm_num)).hasDerivAt.ofReal_comp.mul
      (hRt.differentiableAt (by norm_num)).hasDerivAt).deriv
  have hd_sum : HasDerivAt (fun t ↦ ((deriv φ t : ℝ) : ℂ) * R t + ((φ t : ℝ) : ℂ) * deriv R t) _
      r :=
    ((hφ'.differentiableAt (by norm_num)).hasDerivAt.ofReal_comp.mul
      (hR.differentiableAt (by norm_num)).hasDerivAt).add
      ((hφ.differentiableAt (by norm_num)).hasDerivAt.ofReal_comp.mul
        (hR'.differentiableAt (by norm_num)).hasDerivAt)
  rw [heq.deriv_eq, hd_sum.deriv]; ring

/-- Where $\Delta_{M, a}(r) > 0$ and $R$ is $C^2$ at $r$, `radialNormalProfile M a s R` is $C^2$. -/
theorem contDiffAt_radialNormalProfile {M a s r : ℝ} {R : ℝ → ℂ}
    (hΔ : 0 < kerrHorizonPoly M a r) (hR : ContDiffAt ℝ 2 R r) :
    ContDiffAt ℝ 2 (radialNormalProfile M a s R) r :=
  (Complex.ofRealCLM.contDiff.contDiffAt.comp r
    ((contDiff_kerrHorizonPoly M a 2).contDiffAt.rpow_const_of_ne hΔ.ne')).mul hR

/-- Second-derivative normal-form identity for `radialNormalProfile` where $\Delta_{M, a}(r) >
0$. -/
theorem deriv_deriv_radialNormalProfile {M a s r : ℝ} {R : ℝ → ℂ} (V : ℝ → ℂ)
    (hΔ : 0 < kerrHorizonPoly M a r) (hR : ContDiffAt ℝ 2 R r) :
    deriv (deriv (radialNormalProfile M a s R)) r =
      ((kerrHorizonPoly M a r) ^ ((s - 1) / 2) : ℝ) *
        ((kerrHorizonPoly M a r : ℂ) * deriv (deriv R) r +
          (2 * (s + 1) * (r - M) : ℂ) * deriv R r + V r * R r) +
      radialNormalPotential M a s V r * radialNormalProfile M a s R r := by
  set φ : ℝ → ℝ := fun y ↦ kerrHorizonPoly M a y ^ ((s + 1) / 2)
  have hφ_cd : ContDiffAt ℝ 2 φ r :=
    (contDiff_kerrHorizonPoly M a 2).contDiffAt.rpow_const_of_ne hΔ.ne'
  have hdφ_near : deriv φ =ᶠ[𝓝 r]
      fun y ↦ (s + 1) * (y - M) * kerrHorizonPoly M a y ^ ((s - 1) / 2) := by
    filter_upwards [(contDiff_kerrHorizonPoly M a 0).continuous.continuousAt.eventually
      (lt_mem_nhds hΔ)] with y hy
    rw [(hasDerivAt_kerrHorizonPoly_rpow ((s + 1) / 2) hy).deriv,
      show (s + 1) / 2 - 1 = (s - 1) / 2 by ring]; ring
  have hdφ_r : deriv φ r = (s + 1) * (r - M) * kerrHorizonPoly M a r ^ ((s - 1) / 2) :=
    hdφ_near.self_of_nhds
  have hddφ_r : deriv (deriv φ) r = (s + 1) * kerrHorizonPoly M a r ^ ((s - 1) / 2) +
      (s + 1) * (r - M) * ((s - 1) * (r - M) * kerrHorizonPoly M a r ^ ((s - 3) / 2)) := by
    rw [hdφ_near.deriv_eq]
    exact ((((hasDerivAt_id r).sub_const M).const_mul (s + 1) |>.congr_deriv (by ring)).mul
      ((hasDerivAt_kerrHorizonPoly_rpow ((s - 1) / 2) hΔ).congr_deriv
        (by rw [show (s - 1) / 2 - 1 = (s - 3) / 2 by ring]; ring))).deriv
  rw [radialNormalProfile_apply, radialNormalPotential_apply]
  rw [show radialNormalProfile M a s R = fun y ↦ ((φ y : ℝ) : ℂ) * R y by rfl,
    deriv_deriv_ofReal_mul hφ_cd hR, hdφ_r, hddφ_r]
  set Δ := kerrHorizonPoly M a r; set P := Δ ^ ((s - 3) / 2)
  have hP1 : Δ ^ ((s - 1) / 2) = P * Δ := by
    rw [show (s - 1) / 2 = (s - 3) / 2 + 1 by ring, Real.rpow_add hΔ, Real.rpow_one]
  have hP2 : Δ ^ ((s + 1) / 2) = P * Δ ^ 2 := by
    rw [show (s + 1) / 2 = (s - 1) / 2 + 1 by ring, Real.rpow_add hΔ, Real.rpow_one, hP1]; ring
  have hφ_val : φ r = P * Δ ^ 2 := hP2; have hΔ_ne := Complex.ofReal_ne_zero.mpr hΔ.ne'
  rw [hφ_val, hP2, hP1]; push_cast; field_simp [hΔ_ne]; dsimp only [Δ]
  rw [kerrHorizonPoly_apply]; push_cast; ring

/-- Equivalence between $\Delta_{M, a}(r) R''(r) + 2(s + 1)(r - M) R'(r) + V(r) R(r) = 0$ and the
normal-form ODE $Y''(r) = Q_{M, a, s, V}(r) Y(r)$ where $\Delta_{M, a}(r) > 0$. -/
theorem radialNormalProfile_ode_iff {M a s r : ℝ} {R : ℝ → ℂ} (V : ℝ → ℂ)
    (hΔ : 0 < kerrHorizonPoly M a r) (hR : ContDiffAt ℝ 2 R r) :
    (kerrHorizonPoly M a r : ℂ) * deriv (deriv R) r +
        (2 * (s + 1) * (r - M) : ℂ) * deriv R r + V r * R r = 0 ↔
      deriv (deriv (radialNormalProfile M a s R)) r =
        radialNormalPotential M a s V r * radialNormalProfile M a s R r := by
  rw [deriv_deriv_radialNormalProfile V hΔ hR]
  refine ⟨fun h ↦ by rw [h, mul_zero, zero_add], fun heq ↦ (mul_eq_zero.mp
    (show (((kerrHorizonPoly M a r) ^ ((s - 1) / 2) : ℝ) : ℂ) * _ = 0 by linear_combination heq))
    |>.resolve_left (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hΔ _).ne')⟩

/-- Specialization of `radialNormalProfile_ode_iff` to `teukolskyRadialOp M a s m ω lam`. -/
theorem teukolskyRadialOp_eq_zero_iff {M a s m ω r : ℝ} {lam : ℂ} {R : ℝ → ℂ}
    (hΔ : 0 < kerrHorizonPoly M a r) (hR : ContDiffAt ℝ 2 R r) :
    teukolskyRadialOp M a s m ω lam R r = 0 ↔
      deriv (deriv (radialNormalProfile M a s R)) r =
        radialNormalPotential M a s (teukolskyRadialPotential M a s m ω lam) r *
          radialNormalProfile M a s R r := by
  rw [teukolskyRadialOp_apply]
  exact radialNormalProfile_ode_iff (teukolskyRadialPotential M a s m ω lam) hΔ hR

/-- Componentwise complex Liouville transformation built from `TauCeti.liouvilleTransform` on the
real and imaginary parts of $Y : \mathbb{R} \to \mathbb{C}$. -/
noncomputable def complexLiouvilleTransform (z : ℝ → ℝ) (Y : ℝ → ℂ) (ξ : ℝ) : ℂ :=
  ⟨TauCeti.liouvilleTransform z (fun y ↦ (Y y).re) ξ,
    TauCeti.liouvilleTransform z (fun y ↦ (Y y).im) ξ⟩

/-- Componentwise defining formula for `complexLiouvilleTransform`. -/
theorem complexLiouvilleTransform_def (z : ℝ → ℝ) (Y : ℝ → ℂ) (ξ : ℝ) :
    complexLiouvilleTransform z Y ξ = ⟨TauCeti.liouvilleTransform z (fun y ↦ (Y y).re) ξ,
      TauCeti.liouvilleTransform z (fun y ↦ (Y y).im) ξ⟩ := by rfl

/-- Pointwise evaluation of `complexLiouvilleTransform z Y` at $\xi$. -/
@[grind =] theorem complexLiouvilleTransform_apply (z : ℝ → ℝ) (Y : ℝ → ℂ) (ξ : ℝ) :
    complexLiouvilleTransform z Y ξ = Y (z ξ) / (Real.sqrt (deriv z ξ) : ℂ) := by
  apply Complex.ext <;>
    simp [complexLiouvilleTransform_def, Complex.div_ofReal_re, Complex.div_ofReal_im]

/-- The complex Liouville transformation along the identity coordinate change is the identity. -/
@[simp] theorem complexLiouvilleTransform_id (Y : ℝ → ℂ) : complexLiouvilleTransform id Y = Y := by
  ext ξ; simp [complexLiouvilleTransform_apply]

/-- When $\Delta_{M, a}(z(\xi)) > 0$ and $z'(\xi) = f^{\mathrm{tort}}_{M, a}(z(\xi))$,
`complexLiouvilleTransform` on `radialNormalProfile M a s R` recovers Teukolsky's tortoise
amplitude $\sqrt{z(\xi)^2 + a^2}\, \Delta_{M, a}(z(\xi))^{s/2} R(z(\xi))$. -/
theorem complexLiouvilleTransform_radialNormalProfile {M a s ξ : ℝ} {z : ℝ → ℝ} (R : ℝ → ℂ)
    (hΔ : 0 < kerrHorizonPoly M a (z ξ)) (hz' : deriv z ξ = tortoiseMetricRatio M a (z ξ)) :
    complexLiouvilleTransform z (radialNormalProfile M a s R) ξ =
      (Real.sqrt (z ξ ^ 2 + a ^ 2) * (kerrHorizonPoly M a (z ξ)) ^ (s / 2) : ℝ) * R (z ξ) := by
  rw [complexLiouvilleTransform_apply, radialNormalProfile_apply, hz', tortoiseMetricRatio_apply]
  set Δ := kerrHorizonPoly M a (z ξ); set S := z ξ ^ 2 + a ^ 2
  have hamp : Δ ^ ((s + 1) / 2) / Real.sqrt (Δ / S) = Real.sqrt S * Δ ^ (s / 2) := by
    have hp_ne := (Real.rpow_pos_of_pos hΔ ((1 : ℝ) / 2)).ne'
    have hSs_ne := (Real.sqrt_pos.mpr (sq_add_sq_pos_of_kerrHorizonPoly_pos hΔ)).ne'
    rw [Real.sqrt_div hΔ.le, Real.sqrt_eq_rpow, show (s + 1) / 2 = s / 2 + 1 / 2 by ring,
      Real.rpow_add hΔ]; field_simp [hp_ne, hSs_ne]
  rw [mul_div_right_comm, ← Complex.ofReal_div, hamp]

/-- Teukolsky's radial stretching profile $G_{M, a, s}(y) = \frac{s(y - M)}{y^2 + a^2} + \frac{y
\Delta_{M, a}(y)}{(y^2 + a^2)^2}$. -/
noncomputable def teukolskyStretchingProfile (M a s y : ℝ) : ℝ :=
  s * (y - M) / (y ^ 2 + a ^ 2) + y * kerrHorizonPoly M a y / (y ^ 2 + a ^ 2) ^ 2

/-- Function-level defining formula for `teukolskyStretchingProfile`. -/
theorem teukolskyStretchingProfile_def (M a s : ℝ) : teukolskyStretchingProfile M a s = fun y ↦
      s * (y - M) / (y ^ 2 + a ^ 2) + y * kerrHorizonPoly M a y / (y ^ 2 + a ^ 2) ^ 2 := by rfl

/-- Pointwise evaluation of `teukolskyStretchingProfile M a s` at $y$. -/
@[grind =] theorem teukolskyStretchingProfile_apply (M a s y : ℝ) :
    teukolskyStretchingProfile M a s y =
      s * (y - M) / (y ^ 2 + a ^ 2) + y * kerrHorizonPoly M a y / (y ^ 2 + a ^ 2) ^ 2 := by rfl

private lemma hasDerivAt_sq_add_sq (a y : ℝ) : HasDerivAt (fun t ↦ t ^ 2 + a ^ 2) (2 * y) y :=
  ((hasDerivAt_pow 2 y).add (hasDerivAt_const y (a ^ 2))).congr_deriv (by ring)

private lemma hasDerivAt_sq_add_sq_sq (a y : ℝ) :
    HasDerivAt (fun t ↦ (t ^ 2 + a ^ 2) ^ 2) (2 * (y ^ 2 + a ^ 2) * (2 * y)) y :=
  (show HasDerivAt (fun t ↦ (t ^ 2 + a ^ 2) ^ 2) _ y from (hasDerivAt_sq_add_sq a y).pow 2)
    |>.congr_deriv (by ring)

private lemma hasDerivAt_tortoiseMetricRatio {M a y : ℝ} (hS : y ^ 2 + a ^ 2 ≠ 0) :
    HasDerivAt (tortoiseMetricRatio M a) (2 * M * (y ^ 2 - a ^ 2) / (y ^ 2 + a ^ 2) ^ 2) y := by
  have hd := (hasDerivAt_kerrHorizonPoly M a y).div (hasDerivAt_sq_add_sq a y) hS
  refine (show HasDerivAt (tortoiseMetricRatio M a) _ y from hd).congr_deriv ?_
  rw [kerrHorizonPoly_apply]; field_simp [hS]; ring

private lemma deriv_deriv_tortoiseMetricRatio {M a r : ℝ} (hS : 0 < r ^ 2 + a ^ 2) :
    deriv (deriv (tortoiseMetricRatio M a)) r =
      4 * M * r * (3 * a ^ 2 - r ^ 2) / (r ^ 2 + a ^ 2) ^ 3 := by
  have hcont : Continuous (fun y : ℝ ↦ y ^ 2 + a ^ 2) := (continuous_pow 2).add continuous_const
  have hd_eq : deriv (tortoiseMetricRatio M a) =ᶠ[𝓝 r]
      fun y ↦ 2 * M * (y ^ 2 - a ^ 2) / (y ^ 2 + a ^ 2) ^ 2 := by
    filter_upwards [hcont.continuousAt.eventually (lt_mem_nhds hS)] with y hy
    exact (hasDerivAt_tortoiseMetricRatio hy.ne').deriv
  rw [hd_eq.deriv_eq]
  have hd_num : HasDerivAt (fun y ↦ 2 * M * (y ^ 2 - a ^ 2)) (2 * M * (2 * r)) r :=
    (((hasDerivAt_pow 2 r).sub_const (a ^ 2)).const_mul (2 * M)).congr_deriv (by ring)
  have hS_ne : r ^ 2 + a ^ 2 ≠ 0 := hS.ne'
  have hd_quot : HasDerivAt (fun y ↦ 2 * M * (y ^ 2 - a ^ 2) / (y ^ 2 + a ^ 2) ^ 2) _ r :=
    hd_num.div (hasDerivAt_sq_add_sq_sq a r) (pow_ne_zero 2 hS_ne)
  rw [hd_quot.deriv]; field_simp [hS_ne]; ring

private lemma deriv_teukolskyStretchingProfile {M a s r : ℝ} (hS : r ^ 2 + a ^ 2 ≠ 0) :
    deriv (teukolskyStretchingProfile M a s) r =
      (s * (r ^ 2 + a ^ 2) - s * (r - M) * (2 * r)) / (r ^ 2 + a ^ 2) ^ 2 +
        ((kerrHorizonPoly M a r + r * (2 * (r - M))) * (r ^ 2 + a ^ 2) ^ 2 -
          r * kerrHorizonPoly M a r * (2 * (r ^ 2 + a ^ 2) * (2 * r))) / (r ^ 2 + a ^ 2) ^ 4 := by
  have hd1_num : HasDerivAt (fun y ↦ s * (y - M)) s r :=
    (((hasDerivAt_id r).sub_const M).const_mul s).congr_deriv (by ring)
  have hd : HasDerivAt (fun y ↦ y * kerrHorizonPoly M a y)
      (1 * kerrHorizonPoly M a r + r * (2 * (r - M))) r :=
    (hasDerivAt_id r).mul (hasDerivAt_kerrHorizonPoly M a r)
  have hd_G : HasDerivAt (teukolskyStretchingProfile M a s) _ r :=
    (hd1_num.div (hasDerivAt_sq_add_sq a r) hS).add
      (hd.div (hasDerivAt_sq_add_sq_sq a r) (pow_ne_zero 2 hS))
  rw [hd_G.deriv]; ring

/-- **Schwarzian–Liouville stretching identity**: when $z$ is $C^3$ at $\xi$, $\Delta_{M,
a}(z(\xi)) > 0$, and $z' = f^{\mathrm{tort}}_{M, a} \circ z$ near $\xi$, the real normal-form
potential correction plus the Liouville–Schwarzian term equals $G_{M, a, s}(z(\xi))^2 +
f^{\mathrm{tort}}_{M, a}(z(\xi))\, G_{M, a, s}'(z(\xi))$. -/
theorem teukolsky_schwarzian_stretching_eq {M a s ξ : ℝ} {z : ℝ → ℝ}
    (hz : ContDiffAt ℝ 3 z ξ) (hΔ : 0 < kerrHorizonPoly M a (z ξ))
    (hz' : deriv z =ᶠ[𝓝 ξ] fun η ↦ tortoiseMetricRatio M a (z η)) :
    (deriv z ξ) ^ 2 *
        ((s * (s + 1) * (z ξ - M) ^ 2 - (s + 1) * (M ^ 2 - a ^ 2)) /
          kerrHorizonPoly M a (z ξ) ^ 2) +
      3 * (deriv (deriv z) ξ) ^ 2 / (4 * (deriv z ξ) ^ 2) -
      deriv (deriv (deriv z)) ξ / (2 * deriv z ξ) =
    teukolskyStretchingProfile M a s (z ξ) ^ 2 +
      tortoiseMetricRatio M a (z ξ) * deriv (teukolskyStretchingProfile M a s) (z ξ) := by
  set r := z ξ; set Δ := kerrHorizonPoly M a r; set S := r ^ 2 + a ^ 2
  set f := tortoiseMetricRatio M a; have hS_pos := sq_add_sq_pos_of_kerrHorizonPoly_pos hΔ
  have hS_ne := hS_pos.ne'; have hΔ_ne := hΔ.ne'; have hzp : deriv z ξ = f r := hz'.self_of_nhds
  have hf_ne : f r ≠ 0 := (tortoiseMetricRatio_pos_of_kerrHorizonPoly_pos hΔ).ne'
  have hS_near : ∀ᶠ η in 𝓝 ξ, z η ^ 2 + a ^ 2 ≠ 0 := by
    filter_upwards [((hz.continuousAt.pow 2).add continuousAt_const).eventually
      (lt_mem_nhds hS_pos)] with η hη using hη.ne'
  have hzz_near : deriv (deriv z) =ᶠ[𝓝 ξ] fun η ↦ deriv f (z η) * f (z η) := by
    filter_upwards [hz'.eventually_nhds, hz', hz.eventually (by norm_num), hS_near]
      with η hη_eq hη_val hη_cd hη_S
    have hη_ev : deriv z =ᶠ[𝓝 η] fun t ↦ f (z t) := hη_eq
    have hdf := hasDerivAt_tortoiseMetricRatio (M := M) hη_S
    have hcomp : HasDerivAt (fun t ↦ f (z t)) _ η :=
      (hdf.deriv ▸ hdf).comp η (hη_cd.differentiableAt (by norm_num)).hasDerivAt
    rw [hη_ev.deriv_eq, hcomp.deriv, hη_val]
  have hzppp : deriv (deriv (deriv z)) ξ = (deriv (deriv f) r * f r + (deriv f r) ^ 2) * f r := by
    rw [hzz_near.deriv_eq]
    have hdz_ξ : HasDerivAt z (f r) ξ := hzp ▸ (hz.differentiableAt (by norm_num)).hasDerivAt
    have hdf_cd : ContDiffAt ℝ 2 f r := (contDiff_kerrHorizonPoly M a 2).contDiffAt.div
        ((contDiff_id.pow 2).add contDiff_const).contDiffAt hS_ne
    have hdf'_cd : ContDiffAt ℝ 1 (deriv f) r := hdf_cd.derivWithin (by norm_num)
    have hd_prod : HasDerivAt (fun η ↦ deriv f (z η) * f (z η))
        (deriv (deriv f) r * f r * f r + deriv f r * (deriv f r * f r)) ξ :=
      ((hdf'_cd.differentiableAt (by norm_num)).hasDerivAt.comp ξ hdz_ξ).mul
        ((hdf_cd.differentiableAt (by norm_num)).hasDerivAt.comp ξ hdz_ξ)
    rw [hd_prod.deriv]; ring
  have hzpp : deriv (deriv z) ξ = deriv f r * f r := hzz_near.self_of_nhds
  have hschwarz : 3 * (deriv (deriv z) ξ) ^ 2 / (4 * (deriv z ξ) ^ 2) -
      deriv (deriv (deriv z)) ξ / (2 * deriv z ξ) = (deriv f r) ^ 2 / 4 - deriv (deriv f) r * f r /
      2 := by rw [hzp, hzpp, hzppp]; field_simp [hf_ne]; ring
  have hS_def : r ^ 2 + a ^ 2 = S := rfl; have hΔ_def : kerrHorizonPoly M a r = Δ := rfl
  have hpot_term : (deriv z ξ) ^ 2 * ((s * (s + 1) * (r - M) ^ 2 - (s + 1) * (M ^ 2 - a ^ 2)) /
      Δ ^ 2) = (s * (s + 1) * (r - M) ^ 2 - (s + 1) * (M ^ 2 - a ^ 2)) / S ^ 2 := by
    rw [hzp]; dsimp only [f]; rw [tortoiseMetricRatio_apply, hS_def, hΔ_def]; field_simp
  rw [add_sub_assoc, hschwarz, hpot_term, (hasDerivAt_tortoiseMetricRatio hS_ne).deriv,
    deriv_deriv_tortoiseMetricRatio hS_pos, deriv_teukolskyStretchingProfile hS_ne,
    teukolskyStretchingProfile_apply]
  dsimp only [f]; rw [tortoiseMetricRatio_apply, hS_def, hΔ_def]
  field_simp [hS_ne]; dsimp only [Δ, S]; rw [kerrHorizonPoly_apply]; ring

private lemma hasDerivAt_complex_mk {u v : ℝ → ℝ} {u' v' x : ℝ}
    (hu : HasDerivAt u u' x) (hv : HasDerivAt v v' x) :
    HasDerivAt (fun t ↦ (⟨u t, v t⟩ : ℂ)) ⟨u', v'⟩ x := by
  rw [show (fun t ↦ (⟨u t, v t⟩ : ℂ)) = fun t ↦ (u t : ℂ) + (v t : ℂ) * Complex.I by
    ext t; apply Complex.ext <;> simp]
  exact (hu.ofReal_comp.add
    (hv.ofReal_comp.mul_const Complex.I)).congr_deriv (by apply Complex.ext <;> simp)

private lemma deriv_deriv_complex_mk {u v : ℝ → ℝ} {x : ℝ}
    (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    deriv (deriv (fun t ↦ (⟨u t, v t⟩ : ℂ))) x = ⟨deriv (deriv u) x, deriv (deriv v) x⟩ := by
  have hu' : ContDiffAt ℝ 1 (deriv u) x := hu.derivWithin (by norm_num)
  have hv' : ContDiffAt ℝ 1 (deriv v) x := hv.derivWithin (by norm_num)
  have heq : deriv (fun t ↦ (⟨u t, v t⟩ : ℂ)) =ᶠ[𝓝 x] fun t ↦ ⟨deriv u t, deriv v t⟩ := by
    filter_upwards [hu.eventually (by norm_num), hv.eventually (by norm_num)] with t hut hvt
    exact (hasDerivAt_complex_mk (hut.differentiableAt (by norm_num)).hasDerivAt
      (hvt.differentiableAt (by norm_num)).hasDerivAt).deriv
  rw [heq.deriv_eq]; exact (hasDerivAt_complex_mk (hu'.differentiableAt (by norm_num)).hasDerivAt
    (hv'.differentiableAt (by norm_num)).hasDerivAt).deriv

/-- Second derivative of `complexLiouvilleTransform z Y`, extending
`TauCeti.deriv_deriv_liouvilleTransform` to complex profiles $Y : \mathbb{R} \to \mathbb{C}$. -/
theorem deriv_deriv_complexLiouvilleTransform (z : ℝ → ℝ) (Y : ℝ → ℂ) {ξ : ℝ}
    (hz : ContDiffAt ℝ 3 z ξ) (hY : ContDiffAt ℝ 2 Y (z ξ)) (hpos : 0 < deriv z ξ) :
    deriv (deriv (complexLiouvilleTransform z Y)) ξ =
      ((deriv z ξ) ^ 2 : ℝ) * deriv (deriv Y) (z ξ) / (Real.sqrt (deriv z ξ) : ℂ) +
        ((3 * (deriv (deriv z) ξ) ^ 2 / (4 * (deriv z ξ) ^ 2) -
          deriv (deriv (deriv z)) ξ / (2 * deriv z ξ) : ℝ) : ℂ) *
          complexLiouvilleTransform z Y ξ := by
  set w_re : ℝ → ℝ := fun y ↦ (Y y).re; set w_im : ℝ → ℝ := fun y ↦ (Y y).im
  have hw_re : ContDiffAt ℝ 2 w_re (z ξ) := Complex.reCLM.contDiff.contDiffAt.comp (z ξ) hY
  have hw_im : ContDiffAt ℝ 2 w_im (z ξ) := Complex.imCLM.contDiff.contDiffAt.comp (z ξ) hY
  have hL_re := TauCeti.contDiffAt_liouvilleTransform z w_re (n := 2) hz hw_re hpos
  have hL_im := TauCeti.contDiffAt_liouvilleTransform z w_im (n := 2) hz hw_im hpos
  have hddY : deriv (deriv Y) (z ξ) = ⟨deriv (deriv w_re) (z ξ), deriv (deriv w_im) (z ξ)⟩ := by
    conv_lhs => rw [show Y = fun y ↦ ⟨w_re y, w_im y⟩ from funext fun y ↦ (Complex.eta _).symm]
    exact deriv_deriv_complex_mk hw_re hw_im
  rw [show complexLiouvilleTransform z Y = fun t ↦ ⟨TauCeti.liouvilleTransform z w_re t,
      TauCeti.liouvilleTransform z w_im t⟩ from funext (complexLiouvilleTransform_def z Y),
    deriv_deriv_complex_mk hL_re hL_im, TauCeti.deriv_deriv_liouvilleTransform z w_re hz hw_re hpos,
    TauCeti.deriv_deriv_liouvilleTransform z w_im hz hw_im hpos, hddY]
  apply Complex.ext <;>
    simp only [Complex.add_re, Complex.add_im, Complex.div_ofReal_re, Complex.div_ofReal_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      add_zero]

/-- **Reduced tortoise Schrödinger equation**: if $z$ is $C^3$ at $\xi$ with $\Delta_{M, a}(z(\xi))
> 0$ and $z' = f^{\mathrm{tort}}_{M, a} \circ z$ near $\xi$, and $R$ is $C^2$ at $r = z(\xi)$
solving $\Delta_{M, a}(r) R''(r) + 2(s + 1)(r - M) R'(r) + V(r) R(r) = 0$, then
`complexLiouvilleTransform z (radialNormalProfile M a s R)` satisfies the reduced tortoise
Schrödinger ODE. -/
theorem deriv_deriv_complexLiouvilleTransform_radialNormalProfile {M a s ξ : ℝ} {z : ℝ → ℝ}
    {R V : ℝ → ℂ} (hz : ContDiffAt ℝ 3 z ξ) (hΔ : 0 < kerrHorizonPoly M a (z ξ))
    (hz' : deriv z =ᶠ[𝓝 ξ] fun η ↦ tortoiseMetricRatio M a (z η)) (hR : ContDiffAt ℝ 2 R (z ξ))
    (hode : (kerrHorizonPoly M a (z ξ) : ℂ) * deriv (deriv R) (z ξ) +
      (2 * (s + 1) * (z ξ - M) : ℂ) * deriv R (z ξ) + V (z ξ) * R (z ξ) = 0) :
    deriv (deriv (complexLiouvilleTransform z (radialNormalProfile M a s R))) ξ =
      (-((kerrHorizonPoly M a (z ξ) : ℂ) * V (z ξ) / ((z ξ ^ 2 + a ^ 2 : ℝ) : ℂ) ^ 2) +
        ((teukolskyStretchingProfile M a s (z ξ) ^ 2 + tortoiseMetricRatio M a (z ξ) *
          deriv (teukolskyStretchingProfile M a s) (z ξ) : ℝ) : ℂ)) *
      complexLiouvilleTransform z (radialNormalProfile M a s R) ξ := by
  have hzp_eq : deriv z ξ = tortoiseMetricRatio M a (z ξ) := hz'.self_of_nhds
  have hpos : 0 < deriv z ξ := hzp_eq ▸ tortoiseMetricRatio_pos_of_kerrHorizonPoly_pos hΔ
  rw [deriv_deriv_complexLiouvilleTransform z (radialNormalProfile M a s R) hz
      (contDiffAt_radialNormalProfile hΔ hR) hpos,
    (radialNormalProfile_ode_iff V hΔ hR).mp hode]
  have hdiv : ((deriv z ξ) ^ 2 : ℝ) * (radialNormalPotential M a s V (z ξ) *
      radialNormalProfile M a s R (z ξ)) / (Real.sqrt (deriv z ξ) : ℂ) =
      (((deriv z ξ) ^ 2 : ℝ) : ℂ) * radialNormalPotential M a s V (z ξ) *
        complexLiouvilleTransform z (radialNormalProfile M a s R) ξ := by
    rw [complexLiouvilleTransform_apply]; ring
  rw [hdiv, ← add_mul]; congr 1
  rw [radialNormalPotential_apply, ← teukolsky_schwarzian_stretching_eq (s := s) hz hΔ hz']
  set S : ℝ := z ξ ^ 2 + a ^ 2; set Δ : ℝ := kerrHorizonPoly M a (z ξ)
  have hS_ne := Complex.ofReal_ne_zero.mpr (sq_add_sq_pos_of_kerrHorizonPoly_pos hΔ).ne'
  have hΔ_ne := Complex.ofReal_ne_zero.mpr hΔ.ne'
  have hzp_c : ((deriv z ξ : ℝ) : ℂ) = (Δ : ℂ) / (S : ℂ) := by
    rw [hzp_eq, tortoiseMetricRatio_apply]; exact Complex.ofReal_div Δ S
  push_cast; rw [hzp_c]; field_simp [hS_ne, hΔ_ne]; ring

/-! ### Complex Wronskian Conservation and Zel'dovich–Starobinsky Superradiance -/
private lemma convex_const_of_hasDerivWithinAt_zero {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {I : Set ℝ} (hI : Convex ℝ I)
    {f : ℝ → E} (hf : ∀ t ∈ I, HasDerivWithinAt f 0 I t)
    {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) : f x = f y := by
  have aux : ∀ {a b : ℝ}, a ∈ I → b ∈ I → a < b → f a = f b := fun ha hb hab ↦ by
    have hsub := hI.ordConnected.out ha hb; have hf' := fun t ht ↦ (hf t (hsub ht)).mono hsub
    exact Convex.is_const_of_fderivWithin_eq_zero (convex_Icc _ _)
      (fun t ht ↦ (hf' t ht).differentiableWithinAt) (fun t ht ↦ by
        rw [(hf' t ht).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc hab t ht)]; ext; simp)
      (Set.left_mem_Icc.mpr hab.le) (Set.right_mem_Icc.mpr hab.le)
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · exact aux hx hy hxy
  · rfl
  · exact (aux hy hx hyx).symm

/-- For two solutions $u, v$ of $(u')' + V u = 0$ within $I$ at $x$, $u v' - u' v$ has zero
derivative within $I$ at $x$. -/
theorem hasDerivWithinAt_complexWronskian_zero {I : Set ℝ} {V u u' v v' : ℝ → ℂ} {x : ℝ}
    (hu : HasDerivWithinAt u (u' x) I x) (hu' : HasDerivWithinAt u' (-V x * u x) I x)
    (hv : HasDerivWithinAt v (v' x) I x) (hv' : HasDerivWithinAt v' (-V x * v x) I x) :
    HasDerivWithinAt (fun t ↦ u t * v' t - u' t * v t) 0 I x :=
  (((hu.mul hv').sub (hu'.mul hv))).congr_deriv (by ring)

/-- **Bilinear complex Wronskian conservation on convex sets**: if $u, v : \mathbb{R} \to
\mathbb{C}$ have derivatives $u', v'$ on a convex set $I \subseteq \mathbb{R}$ satisfying $(u')' =
-V u$ and $(v')' = -V v$ on $I$, then $u v' - u' v$ is constant across $x, y \in I$. -/
theorem complexWronskian_eq_on_convex {I : Set ℝ} (hI : Convex ℝ I) {V u u' v v' : ℝ → ℂ}
    (hu : ∀ x ∈ I, HasDerivWithinAt u (u' x) I x)
    (hu' : ∀ x ∈ I, HasDerivWithinAt u' (-V x * u x) I x)
    (hv : ∀ x ∈ I, HasDerivWithinAt v (v' x) I x)
    (hv' : ∀ x ∈ I, HasDerivWithinAt v' (-V x * v x) I x)
    {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) : u x * v' x - u' x * v x = u y * v' y - u' y * v y :=
  convex_const_of_hasDerivWithinAt_zero hI
    (fun t ht ↦ hasDerivWithinAt_complexWronskian_zero (hu t ht) (hu' t ht) (hv t ht) (hv' t ht))
    hx hy

private lemma hasDerivWithinAt_univ_of_schrodinger {V u : ℝ → ℂ}
    (hu' : Differentiable ℝ (deriv u)) (hode : ∀ x, deriv (deriv u) x + V x * u x = 0)
    (t : ℝ) : HasDerivWithinAt (deriv u) (-V t * u t) Set.univ t := by
  have h : HasDerivWithinAt (deriv u) (deriv (deriv u) t) Set.univ t :=
    (hu' t).hasDerivAt.hasDerivWithinAt
  rwa [show deriv (deriv u) t = -V t * u t by linear_combination hode t] at h

/-- Global complex Wronskian conservation on $\mathbb{R}$ for solutions of $u'' + V u = 0$. -/
theorem complexWronskian_eq_of_schrodinger {V u v : ℝ → ℂ}
    (hu : Differentiable ℝ u) (hu' : Differentiable ℝ (deriv u))
    (hv : Differentiable ℝ v) (hv' : Differentiable ℝ (deriv v))
    (hode_u : ∀ x, deriv (deriv u) x + V x * u x = 0)
    (hode_v : ∀ x, deriv (deriv v) x + V x * v x = 0) (x y : ℝ) :
    complexWronskian u v x = complexWronskian u v y := by
  simp only [complexWronskian_apply]; exact complexWronskian_eq_on_convex (V := V) convex_univ
    (fun t _ ↦ (hu t).hasDerivAt.hasDerivWithinAt)
    (fun t _ ↦ hasDerivWithinAt_univ_of_schrodinger hu' hode_u t)
    (fun t _ ↦ (hv t).hasDerivAt.hasDerivWithinAt)
    (fun t _ ↦ hasDerivWithinAt_univ_of_schrodinger hv' hode_v t) trivial trivial

/-- **Sesquilinear wave-flux balance**: if $u$ has derivative $u'$ within $I$ satisfying $(u')'(x)
= -V(x) u(x)$ at $x$, then $\mathrm{Im}(\overline{u}\, u')$ has derivative $-(\mathrm{Im}\,V(x))
\lVert u(x)\rVert^2$ within $I$ at $x$. -/
theorem hasDerivWithinAt_waveFluxCurrent {I : Set ℝ} {V u u' : ℝ → ℂ} {x : ℝ}
    (hu : HasDerivWithinAt u (u' x) I x) (hu' : HasDerivWithinAt u' (-V x * u x) I x) :
    HasDerivWithinAt (fun t ↦ (starRingEnd ℂ (u t) * u' t).im) (-(V x).im * ‖u x‖ ^ 2) I x := by
  have hconj : HasDerivWithinAt (fun t ↦ starRingEnd ℂ (u t)) (starRingEnd ℂ (u' x)) I x :=
    Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt x hu
  have him : HasDerivWithinAt (fun t ↦ (starRingEnd ℂ (u t) * u' t).im)
      (starRingEnd ℂ (u' x) * u' x + starRingEnd ℂ (u x) * (-V x * u x)).im I x :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivWithinAt x (hconj.mul hu')
  refine him.congr_deriv ?_
  rw [← Complex.normSq_eq_norm_sq]
  simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.neg_re, Complex.neg_im,
    Complex.conj_re, Complex.conj_im, Complex.normSq_apply]; ring

/-- Whenever $\mathrm{Im}\,V(x) = 0$ across a convex set $I \subseteq \mathbb{R}$, the wave flux
$\mathrm{Im}(\overline{u(x)}\, u'(x))$ is conserved across all $x, y \in I$. -/
theorem waveFluxCurrent_eq_on_convex {I : Set ℝ} (hI : Convex ℝ I) {V u u' : ℝ → ℂ}
    (hu : ∀ x ∈ I, HasDerivWithinAt u (u' x) I x)
    (hu' : ∀ x ∈ I, HasDerivWithinAt u' (-V x * u x) I x)
    (hV : ∀ x ∈ I, (V x).im = 0) {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) :
    (starRingEnd ℂ (u x) * u' x).im = (starRingEnd ℂ (u y) * u' y).im := by
  refine convex_const_of_hasDerivWithinAt_zero (E := ℝ)
    (f := fun t ↦ (starRingEnd ℂ (u t) * u' t).im) hI (fun t ht ↦ ?_) hx hy
  have hd := hasDerivWithinAt_waveFluxCurrent (hu t ht) (hu' t ht)
  rw [hV t ht, neg_zero, zero_mul] at hd; exact hd

/-- Global wave-flux conservation on $\mathbb{R}$ when $\mathrm{Im}\,V \equiv 0$. -/
theorem waveFluxCurrent_eq_of_real_potential {V u : ℝ → ℂ}
    (hu : Differentiable ℝ u) (hu' : Differentiable ℝ (deriv u))
    (hode : ∀ x, deriv (deriv u) x + V x * u x = 0)
    (hV : ∀ x, (V x).im = 0) (x y : ℝ) : waveFluxCurrent u x = waveFluxCurrent u y := by
  simp only [waveFluxCurrent_apply]; exact waveFluxCurrent_eq_on_convex convex_univ
    (fun t _ ↦ (hu t).hasDerivAt.hasDerivWithinAt)
    (fun t _ ↦ hasDerivWithinAt_univ_of_schrodinger hu' hode t)
    (fun t _ ↦ hV t) trivial trivial

/-- Spatial-infinity wave $A_{\mathrm{in}} e^{-i \omega x} + A_{\mathrm{out}} e^{i \omega x}$. -/
noncomputable def scatteringInfinityWave (ω : ℝ) (A_in A_out : ℂ) (x : ℝ) : ℂ :=
  A_in * Complex.exp (-Complex.I * ω * x) + A_out * Complex.exp (Complex.I * ω * x)

/-- Function-level defining formula for `scatteringInfinityWave`. -/
theorem scatteringInfinityWave_def (ω : ℝ) (A_in A_out : ℂ) :
    scatteringInfinityWave ω A_in A_out = fun (x : ℝ) ↦
      A_in * Complex.exp (-Complex.I * ω * x) + A_out * Complex.exp (Complex.I * ω * x) := by rfl

/-- Pointwise evaluation of `scatteringInfinityWave ω A_in A_out` at $x$. -/
@[grind =] theorem scatteringInfinityWave_apply (ω : ℝ) (A_in A_out : ℂ) (x : ℝ) :
    scatteringInfinityWave ω A_in A_out x =
      A_in * Complex.exp (-Complex.I * ω * x) + A_out * Complex.exp (Complex.I * ω * x) := by rfl

/-- Future-horizon ingoing wave $u_{\mathrm{H}}(x) = B_{\mathrm{tr}} e^{-i k_{\mathrm{H}} x}$. -/
noncomputable def ingoingHorizonWave (k_H : ℝ) (B_tr : ℂ) (x : ℝ) : ℂ :=
  B_tr * Complex.exp (-Complex.I * k_H * x)

/-- Function-level defining formula for `ingoingHorizonWave`. -/
theorem ingoingHorizonWave_def (k_H : ℝ) (B_tr : ℂ) :
    ingoingHorizonWave k_H B_tr = fun (x : ℝ) ↦ B_tr * Complex.exp (-Complex.I * k_H * x) := by rfl

/-- Pointwise evaluation of `ingoingHorizonWave k_H B_tr` at $x$. -/
@[grind =] theorem ingoingHorizonWave_apply (k_H : ℝ) (B_tr : ℂ) (x : ℝ) :
    ingoingHorizonWave k_H B_tr x = B_tr * Complex.exp (-Complex.I * k_H * x) := by rfl

private lemma hasDerivAt_cexp_phase (c : ℂ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.exp (c * t)) (c * Complex.exp (c * x)) x := by
  have hlin := ((hasDerivAt_id x).ofReal_comp.const_mul c).congr_deriv (mul_one c)
  exact hlin.cexp.congr_deriv (mul_comm _ _)

/-- Derivative of `scatteringInfinityWave ω A_in A_out` at $x \in \mathbb{R}$. -/
theorem hasDerivAt_scatteringInfinityWave (ω : ℝ) (A_in A_out : ℂ) (x : ℝ) :
    HasDerivAt (scatteringInfinityWave ω A_in A_out)
      (-Complex.I * ω * A_in * Complex.exp (-Complex.I * ω * x) +
        Complex.I * ω * A_out * Complex.exp (Complex.I * ω * x)) x := by
  have hd := ((hasDerivAt_cexp_phase (-Complex.I * ω) x).const_mul A_in).add
    ((hasDerivAt_cexp_phase (Complex.I * ω) x).const_mul A_out)
  exact (show HasDerivAt (scatteringInfinityWave ω A_in A_out) _ x from hd).congr_deriv (by ring)

/-- The wave flux of `scatteringInfinityWave ω A_in A_out` equals $\omega (\lVert
A_{\mathrm{out}}\rVert^2 - \lVert A_{\mathrm{in}}\rVert^2)$ for every $x$. -/
theorem waveFluxCurrent_scatteringInfinityWave (ω : ℝ) (A_in A_out : ℂ) (x : ℝ) :
    waveFluxCurrent (scatteringInfinityWave ω A_in A_out) x = ω * (‖A_out‖ ^ 2 - ‖A_in‖ ^ 2) := by
  rw [waveFluxCurrent_apply, (hasDerivAt_scatteringInfinityWave ω A_in A_out x).deriv,
    scatteringInfinityWave_apply]
  set E := Complex.exp (Complex.I * ω * x); set E_inv := Complex.exp (-Complex.I * ω * x)
  have hEE : E * E_inv = 1 := by
    dsimp only [E, E_inv]; rw [← Complex.exp_add,
      show Complex.I * (ω : ℂ) * x + -Complex.I * (ω : ℂ) * x = 0 by ring, Complex.exp_zero]
  have hconj_E : starRingEnd ℂ E = E_inv := by dsimp [E, E_inv]; rw [← Complex.exp_conj]; simp
  have hconj_Einv : starRingEnd ℂ E_inv = E := by dsimp [E, E_inv]; rw [← Complex.exp_conj]; simp
  rw [map_add, map_mul, map_mul, hconj_E, hconj_Einv]
  set z := A_in * starRingEnd ℂ A_out * E_inv ^ 2
  have hexpand : (starRingEnd ℂ A_in * E + starRingEnd ℂ A_out * E_inv) *
      (-Complex.I * (ω : ℂ) * A_in * E_inv + Complex.I * (ω : ℂ) * A_out * E) =
      Complex.I * (ω : ℂ) * (starRingEnd ℂ A_out * A_out - starRingEnd ℂ A_in * A_in) +
        Complex.I * (ω : ℂ) * (starRingEnd ℂ z - z) := by
    rw [show starRingEnd ℂ z = starRingEnd ℂ A_in * A_out * E ^ 2 by dsimp [z]; simp [hconj_Einv]]
    dsimp only [z]; linear_combination Complex.I * (ω : ℂ) *
      (starRingEnd ℂ A_out * A_out - starRingEnd ℂ A_in * A_in) * hEE
  have hcross : (Complex.I * (ω : ℂ) * (starRingEnd ℂ z - z)).im = 0 := by
    simp [Complex.mul_im, Complex.mul_re]
  rw [hexpand, Complex.add_im, hcross, add_zero, ← Complex.normSq_eq_norm_sq A_out,
    ← Complex.normSq_eq_norm_sq A_in]
  simp only [Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im,
    Complex.conj_re, Complex.conj_im, Complex.normSq_apply]; ring

/-- Wave flux of `ingoingHorizonWave k_H B_tr`: $-k_{\mathrm{H}} \lVert B_{\mathrm{tr}}\rVert^2$. -/
theorem waveFluxCurrent_ingoingHorizonWave (k_H : ℝ) (B_tr : ℂ) (x : ℝ) :
    waveFluxCurrent (ingoingHorizonWave k_H B_tr) x = -k_H * ‖B_tr‖ ^ 2 := by
  have heq : ingoingHorizonWave k_H B_tr = scatteringInfinityWave k_H B_tr 0 := by
    ext t; simp [ingoingHorizonWave_apply, scatteringInfinityWave_apply]
  rw [heq, waveFluxCurrent_scatteringInfinityWave, norm_zero]; ring

/-- **Zel'dovich–Starobinsky energy-flux conservation law**: equating the spatial-infinity wave
flux to the ingoing horizon wave flux at $k_{\mathrm{H}} = \omega - m \Omega_{\mathrm{H}}(M, a)$
yields $\omega (\lVert A_{\mathrm{out}}\rVert^2 - \lVert A_{\mathrm{in}}\rVert^2) = (m
\Omega_{\mathrm{H}}(M, a) - \omega) \lVert B_{\mathrm{tr}}\rVert^2$. -/
theorem zeldovich_starobinsky_flux_balance {M a m ω x_inf x_H : ℝ} {A_in A_out B_tr : ℂ}
    (hflux : waveFluxCurrent (scatteringInfinityWave ω A_in A_out) x_inf =
      waveFluxCurrent (ingoingHorizonWave (ω - m * horizonAngularVelocity M a) B_tr) x_H) :
    ω * (‖A_out‖ ^ 2 - ‖A_in‖ ^ 2) =
      (m * horizonAngularVelocity M a - ω) * ‖B_tr‖ ^ 2 := by
  rw [waveFluxCurrent_scatteringInfinityWave, waveFluxCurrent_ingoingHorizonWave] at hflux
  linarith

/-- **Sharp superradiant amplification equivalence**: under asymptotic flux balance with $\omega >
0$ and $B_{\mathrm{tr}} \neq 0$, $\lVert A_{\mathrm{in}}\rVert^2 < \lVert A_{\mathrm{out}}\rVert^2$
holds if and only if $\omega < m \Omega_{\mathrm{H}}(M, a)$. -/
theorem superradiant_amplification_iff {M a m ω x_inf x_H : ℝ} {A_in A_out B_tr : ℂ}
    (hflux : waveFluxCurrent (scatteringInfinityWave ω A_in A_out) x_inf =
      waveFluxCurrent (ingoingHorizonWave (ω - m * horizonAngularVelocity M a) B_tr) x_H)
    (hω : 0 < ω) (hB : B_tr ≠ 0) :
    ‖A_in‖ ^ 2 < ‖A_out‖ ^ 2 ↔ ω < m * horizonAngularVelocity M a := by
  have hB_pos : 0 < ‖B_tr‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hB)
  rw [← sub_pos (a := ‖A_out‖ ^ 2) (b := ‖A_in‖ ^ 2), ← mul_pos_iff_of_pos_left hω,
    zeldovich_starobinsky_flux_balance hflux, mul_pos_iff_of_pos_right hB_pos, sub_pos]

/-! ### Concrete Sub-Extremal Kerr, Wronskian, and Superradiance Witnesses -/

/-- Sub-extremal Kerr witness at $(M, a) = (5, 3)$: $r_+ = 9$, $r_- = 1$, $\Omega_{\mathrm{H}} =
1/30$, $\kappa_+ = 2/45$, $\Delta_{5, 3}(10) = 9$, and $\Delta_{5, 3}(5) = -16$. -/
private theorem kerr_five_three_witness : outerHorizonRadius 5 3 = 9 ∧ innerHorizonRadius 5 3 = 1 ∧
      horizonAngularVelocity 5 3 = 1 / 30 ∧ outerSurfaceGravity 5 3 = 2 / 45 ∧
      kerrHorizonPoly 5 3 10 = 9 ∧ kerrHorizonPoly 5 3 5 = -16 ∧
      deriv (kerrTortoiseCoord 5 3) 10 = 109 / 9 := by
  have hsqrt : Real.sqrt ((5 : ℝ) ^ 2 - 3 ^ 2) = 4 := by
    rw [show (5 : ℝ) ^ 2 - 3 ^ 2 = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hrp : outerHorizonRadius 5 3 = 9 := by rw [outerHorizonRadius_apply, hsqrt]; norm_num
  have hrm : innerHorizonRadius 5 3 = 1 := by rw [innerHorizonRadius_apply, hsqrt]; norm_num
  refine ⟨hrp, hrm, by rw [horizonAngularVelocity_apply, hrp]; norm_num,
    by rw [outerSurfaceGravity_apply, hrp, hrm]; norm_num, by rw [kerrHorizonPoly_apply]; norm_num,
    by rw [kerrHorizonPoly_apply]; norm_num, ?_⟩
  rw [(deriv_kerrTortoiseCoord (by norm_num) (by norm_num [abs_of_pos])
    (by linarith : outerHorizonRadius 5 3 < 10)).1, tortoiseMetricRatio_apply,
    kerrHorizonPoly_apply]; norm_num

/-- Non-vacuity witness for `complexWronskian`: counter-propagating waves $e^{i \omega x}$ and
$e^{-i \omega x}$ have Wronskian $-2 i \omega$, while identical waves have Wronskian $0$. -/
private theorem complexWronskian_plane_wave_witness (ω x : ℝ) :
    complexWronskian (fun t ↦ Complex.exp (Complex.I * ω * t))
        (fun t ↦ Complex.exp (-Complex.I * ω * t)) x = -2 * Complex.I * ω ∧
      complexWronskian (fun t ↦ Complex.exp (Complex.I * ω * t))
        (fun t ↦ Complex.exp (Complex.I * ω * t)) x = 0 := by
  refine ⟨?_, by rw [complexWronskian_apply]; ring⟩
  rw [complexWronskian_apply, (hasDerivAt_cexp_phase (Complex.I * ω) x).deriv,
    (hasDerivAt_cexp_phase (-Complex.I * ω) x).deriv]
  have hprod : Complex.exp ((Complex.I * (ω : ℂ)) * x) *
      Complex.exp ((-Complex.I * (ω : ℂ)) * x) = 1 := by
    rw [← Complex.exp_add, show (Complex.I * (ω : ℂ)) * x + (-Complex.I * (ω : ℂ)) * x = 0 by ring,
      Complex.exp_zero]
  linear_combination -2 * Complex.I * (ω : ℂ) * hprod

/-- Superradiance witnesses at $(M, a, m) = (5, 3, 2)$ ($m \Omega_{\mathrm{H}} = 1/15$):
amplification at $\omega = 1/30$ and absorption at $\omega = 1/10$. -/
private theorem superradiance_positive_and_negative_witnesses :
    (∃ (ω : ℝ) (A_in A_out B_tr : ℂ), 0 < ω ∧ B_tr ≠ 0 ∧
      waveFluxCurrent (scatteringInfinityWave ω A_in A_out) 0 =
        waveFluxCurrent (ingoingHorizonWave (ω - 2 * horizonAngularVelocity 5 3) B_tr) 0 ∧
      ‖A_in‖ ^ 2 < ‖A_out‖ ^ 2) ∧
    (∃ (ω : ℝ) (A_in A_out B_tr : ℂ), 0 < ω ∧ B_tr ≠ 0 ∧
      waveFluxCurrent (scatteringInfinityWave ω A_in A_out) 0 =
        waveFluxCurrent (ingoingHorizonWave (ω - 2 * horizonAngularVelocity 5 3) B_tr) 0 ∧
      ¬ (‖A_in‖ ^ 2 < ‖A_out‖ ^ 2)) := by
  have hΩ : horizonAngularVelocity 5 3 = 1 / 30 := kerr_five_three_witness.2.2.1
  refine ⟨⟨1 / 30, 1, 2, (Real.sqrt 3 : ℝ), by norm_num,
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne', ?_, by norm_num⟩,
    ⟨1 / 10, 2, 1, 3, by norm_num, by norm_num, ?_, by norm_num [Complex.norm_ofNat]⟩⟩
  · rw [waveFluxCurrent_scatteringInfinityWave, waveFluxCurrent_ingoingHorizonWave, hΩ,
      Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 3), Real.sq_sqrt (by norm_num)]
    norm_num
  · rw [waveFluxCurrent_scatteringInfinityWave, waveFluxCurrent_ingoingHorizonWave, hΩ]
    norm_num [Complex.norm_ofNat]

end PaperLib.SpinTeukolsky
