module

public import PaperLib.Analysis.GromovHyperbolicDomains.QuasihyperbolicSpace
public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Topology.EMetricSpace.Lipschitz

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Blow-Up Differentiability and $C^{1,1}$ Conformality of Quasihyperbolic Isometries

This module establishes the first two analytic stages of the Martin--Osgood conformality theorem
for quasihyperbolic isometries between proper connected open domains in finite-dimensional real
inner product spaces, without invoking quasihyperbolic geodesic regularity:

- **Rational Gehring--Palka lower bound and quantitative local distortion
  (`PaperLib.Metric.dist_div_add_le_quasihyperbolicDist`,
  `PaperLib.Metric.dist_map_bounds_of_quasihyperbolicIsometry`,
  `PaperLib.Metric.locallyLipschitzOn_of_quasihyperbolicIsometry`)**: combining the ball segment
  upper bound on `Metric.quasihyperbolicDist` with the Gehring--Palka distance-ratio lower bound
  and the $1$-Lipschitz continuity of `Metric.boundaryDist` yields explicit two-sided local
  Euclidean distortion bounds with $1 + O(r)$ relative error on balls of radius
  $r \le \delta_\Omega(x)/16$, implying that every quasihyperbolic isometric embedding is locally
  Lipschitz.
- **Dyadic Apollonius blow-up and $C^1$ conformality
  (`PaperLib.Metric.contDiffOn_one_and_conformalAt_of_quasihyperbolicIsometry`)**: applying
  Apollonius's midpoint identity in an inner product space to dyadic difference quotients
  constructs a Cauchy blow-up limit preserving inner products via polarization of the squared norm
  identity. Expanding along an orthonormal basis yields Fréchet differentiability everywhere on
  $\Omega$, exact conformal norm scaling
  $\|Df(x)v\| = (\delta_{\Omega'}(f(x))/\delta_\Omega(x))\|v\|$, and local $C^{1, 1/2}$ regularity
  (hence `ContDiffOn ℝ 1 f Ω`).
- **Quantitative orthogonal polarization and $C^{1,1}$ regularity
  (`PaperLib.Metric.locallyLipschitzOn_fderiv_of_quasihyperbolicIsometry`)**: plugging the
  $O(r^{1/2})$ derivative oscillation into the quadratic orthogonality defect bounds the symmetric
  strain of $Df(x + z) - Df(x)$ by $O(r)$, and a three-point braid polarization identity upgrades
  the Taylor remainder to $O(\|h\|^2)$, proving `LocallyLipschitzOn Ω (fderiv ℝ f)`.

## Main declarations

- `PaperLib.Metric.dist_div_add_le_quasihyperbolicDist`: rational Gehring--Palka lower bound
  $\mathrm{dist}(x, y) / (\delta_s(x) + \mathrm{dist}(x, y)) \le k_s(x, y)$.
- `PaperLib.Metric.dist_map_bounds_of_quasihyperbolicIsometry`: two-sided local Euclidean
  distortion bounds for maps preserving `Metric.quasihyperbolicDist`.
- `PaperLib.Metric.locallyLipschitzOn_of_quasihyperbolicIsometry`: local Lipschitz continuity of
  quasihyperbolic isometric maps.
- `PaperLib.Metric.contDiffOn_one_and_conformalAt_of_quasihyperbolicIsometry`: $C^1$ regularity,
  pointwise conformality, and boundary-distance scaling of `fderiv ℝ f`.
- `PaperLib.Metric.locallyLipschitzOn_fderiv_of_quasihyperbolicIsometry`: local Lipschitz continuity
  of `fderiv ℝ f` ($C^{1,1}$ regularity).

## References

* Abhishek Pandey, *A complete classification of isometries of quasihyperbolic domains*,
  arXiv:2611.24282 (2026) (source licensed under CC BY 4.0).
-/

namespace PaperLib.Metric

public section

open Filter InnerProductSpace _root_.Metric Set Topology
open scoped NNReal RealInnerProductSpace

/-! ### Rational Gehring--Palka bound and quantitative local distortion -/

section LocalDistortion

private lemma div_one_add_le_log_one_add {t : ℝ} (ht : 0 ≤ t) :
    t / (1 + t) ≤ Real.log (1 + t) := by
  have hpos : 0 < 1 + t := by linarith
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
  rw [Real.log_inv] at hlog
  have hsub : (1 + t)⁻¹ - 1 = -(t / (1 + t)) := by
    field_simp
    ring
  linarith

/-- **Rational Gehring--Palka lower bound**: on any open connected proper subset $s \subsetneq E$
of a real normed space $E$, every pair of points $x, y \in s$ satisfies
$\frac{\mathrm{dist}(x, y)}{\delta_s(x) + \mathrm{dist}(x, y)} \le k_s(x, y)$. -/
theorem dist_div_add_le_quasihyperbolicDist {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} (hs : IsOpen s) (hconn : IsConnected s) (hne : sᶜ.Nonempty)
    {x y : E} (hx : x ∈ s) (hy : y ∈ s) :
    dist x y / (boundaryDist s x + dist x y) ≤ quasihyperbolicDist s x y := by
  have hδx : 0 < boundaryDist s x := boundaryDist_pos_of_isOpen hs hne hx
  have hδy : 0 < boundaryDist s y := boundaryDist_pos_of_isOpen hs hne hy
  have hm : 0 < min (boundaryDist s x) (boundaryDist s y) := lt_min hδx hδy
  have hrat : dist x y / (boundaryDist s x + dist x y) =
      (dist x y / boundaryDist s x) / (1 + dist x y / boundaryDist s x) := by
    have hne0 : boundaryDist s x ≠ 0 := hδx.ne'
    field_simp
  have h1 : dist x y / (boundaryDist s x + dist x y) ≤
      Real.log (1 + dist x y / boundaryDist s x) :=
    hrat ▸ div_one_add_le_log_one_add (div_nonneg dist_nonneg hδx.le)
  have h2 : Real.log (1 + dist x y / boundaryDist s x) ≤ distRatio s x y :=
    Real.log_le_log (by positivity)
      (add_le_add_right (div_le_div_of_nonneg_left dist_nonneg hm (min_le_left _ _)) 1)
  exact (h1.trans h2).trans (distRatio_le_quasihyperbolicDist hs hconn hne hx hy)

/-- **Two-sided local Euclidean distortion of quasihyperbolic isometric maps**: let
$\Omega \subsetneq E$ and $\Omega' \subsetneq F$ be open connected proper subsets of real normed
spaces $E$ and $F$, and let $f : E \to F$ map $\Omega$ into $\Omega'$ while preserving
`Metric.quasihyperbolicDist`. Then for every $y \in \Omega$ and $z \in E$ with
$\mathrm{dist}(y, z) < \delta_\Omega(y) / 3$, one has $z \in \Omega$ and
$$\frac{\delta_{\Omega'}(f(y))}{\delta_\Omega(y) + 2\,\mathrm{dist}(y, z)}\,\mathrm{dist}(y, z)
  \le \mathrm{dist}(f(y), f(z))
  \le \frac{\delta_{\Omega'}(f(y))}{\delta_\Omega(y) - 2\,\mathrm{dist}(y, z)}\,
    \mathrm{dist}(y, z).$$ -/
theorem dist_map_bounds_of_quasihyperbolicIsometry
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω : Set E} {Ω' : Set F}
    (hΩo : IsOpen Ω) (hΩc : IsConnected Ω) (hΩne : Ωᶜ.Nonempty)
    (hΩ'o : IsOpen Ω') (hΩ'c : IsConnected Ω') (hΩ'ne : Ω'ᶜ.Nonempty)
    {f : E → F} (hmaps : MapsTo f Ω Ω')
    (hisom : ∀ x ∈ Ω, ∀ y ∈ Ω,
      quasihyperbolicDist Ω' (f x) (f y) = quasihyperbolicDist Ω x y)
    {y z : E} (hy : y ∈ Ω) (hdist : dist y z < boundaryDist Ω y / 3) :
    z ∈ Ω ∧
      boundaryDist Ω' (f y) * dist y z / (boundaryDist Ω y + 2 * dist y z) ≤
        dist (f y) (f z) ∧
      dist (f y) (f z) ≤
        boundaryDist Ω' (f y) * dist y z / (boundaryDist Ω y - 2 * dist y z) := by
  have hδ : 0 < boundaryDist Ω y := boundaryDist_pos_of_isOpen hΩo hΩne hy
  have hfy : f y ∈ Ω' := hmaps hy
  have hδ' : 0 < boundaryDist Ω' (f y) := boundaryDist_pos_of_isOpen hΩ'o hΩ'ne hfy
  have hd_lt : dist y z < boundaryDist Ω y := by linarith
  have hz : z ∈ Ω := by
    by_contra hz_not
    exact absurd (boundaryDist_le_dist_of_notMem hz_not) (not_le.mpr hd_lt)
  have hfz : f z ∈ Ω' := hmaps hz
  set d := dist y z
  set d' := dist (f y) (f z)
  have hd_nn : 0 ≤ d := dist_nonneg
  have hd'_nn : 0 ≤ d' := dist_nonneg
  have hden1 : 0 < boundaryDist Ω y - d := by linarith
  have hden2 : 0 < boundaryDist Ω y - 2 * d := by linarith
  have hden3 : 0 < boundaryDist Ω' (f y) + d' := by linarith
  have hk_up : quasihyperbolicDist Ω y z ≤ d / (boundaryDist Ω y - d) :=
    quasihyperbolicDist_le_div_of_dist_lt_boundaryDist hΩo hΩne hy hd_lt
  have hk_low' : d' / (boundaryDist Ω' (f y) + d') ≤ quasihyperbolicDist Ω' (f y) (f z) :=
    dist_div_add_le_quasihyperbolicDist hΩ'o hΩ'c hΩ'ne hfy hfz
  have hcomb1 : d' / (boundaryDist Ω' (f y) + d') ≤ d / (boundaryDist Ω y - d) :=
    (hk_low'.trans_eq (hisom y hy z hz)).trans hk_up
  have hmul1 : d' * (boundaryDist Ω y - d) ≤ d * (boundaryDist Ω' (f y) + d') := by
    rwa [div_le_div_iff₀ hden3 hden1] at hcomb1
  have hupper : d' ≤ boundaryDist Ω' (f y) * d / (boundaryDist Ω y - 2 * d) := by
    rw [le_div_iff₀ hden2]
    linarith
  have hd'_lt : d' < boundaryDist Ω' (f y) := by
    have hfrac_lt : d / (boundaryDist Ω y - 2 * d) < 1 := by
      rw [div_lt_one hden2]
      linarith
    calc d' ≤ boundaryDist Ω' (f y) * d / (boundaryDist Ω y - 2 * d) := hupper
      _ = boundaryDist Ω' (f y) * (d / (boundaryDist Ω y - 2 * d)) := by ring
      _ < boundaryDist Ω' (f y) * 1 := mul_lt_mul_of_pos_left hfrac_lt hδ'
      _ = boundaryDist Ω' (f y) := mul_one _
  have hden4 : 0 < boundaryDist Ω' (f y) - d' := sub_pos.mpr hd'_lt
  have hden5 : 0 < boundaryDist Ω y + d := by linarith
  have hden6 : 0 < boundaryDist Ω y + 2 * d := by linarith
  have hk_up' : quasihyperbolicDist Ω' (f y) (f z) ≤ d' / (boundaryDist Ω' (f y) - d') :=
    quasihyperbolicDist_le_div_of_dist_lt_boundaryDist hΩ'o hΩ'ne hfy hd'_lt
  have hk_low : d / (boundaryDist Ω y + d) ≤ quasihyperbolicDist Ω y z :=
    dist_div_add_le_quasihyperbolicDist hΩo hΩc hΩne hy hz
  have hcomb2 : d / (boundaryDist Ω y + d) ≤ d' / (boundaryDist Ω' (f y) - d') :=
    hk_low.trans ((hisom y hy z hz).symm.trans_le hk_up')
  have hmul2 : d * (boundaryDist Ω' (f y) - d') ≤ d' * (boundaryDist Ω y + d) := by
    rwa [div_le_div_iff₀ hden5 hden4] at hcomb2
  have hlower : boundaryDist Ω' (f y) * d / (boundaryDist Ω y + 2 * d) ≤ d' := by
    rw [div_le_iff₀ hden6]
    linarith
  exact ⟨hz, hlower, hupper⟩

private lemma uniform_ball_distortion
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω : Set E} {Ω' : Set F}
    (hΩo : IsOpen Ω) (hΩc : IsConnected Ω) (hΩne : Ωᶜ.Nonempty)
    (hΩ'o : IsOpen Ω') (hΩ'c : IsConnected Ω') (hΩ'ne : Ω'ᶜ.Nonempty)
    {f : E → F} (hmaps : MapsTo f Ω Ω')
    (hisom : ∀ x ∈ Ω, ∀ y ∈ Ω,
      quasihyperbolicDist Ω' (f x) (f y) = quasihyperbolicDist Ω x y)
    {x : E} (hx : x ∈ Ω) {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ boundaryDist Ω x / 16)
    {y z : E} (hy : y ∈ closedBall x r) (hz : z ∈ closedBall x r) :
    let δ := boundaryDist Ω x
    let lam := boundaryDist Ω' (f x) / δ
    y ∈ Ω ∧ z ∈ Ω ∧
      (1 - 13 * r / δ) * lam * ‖y - z‖ ≤ ‖f y - f z‖ ∧
      ‖f y - f z‖ ≤ (1 + 13 * r / δ) * lam * ‖y - z‖ := by
  intro δ lam
  have hδ : 0 < δ := boundaryDist_pos_of_isOpen hΩo hΩne hx
  have hδ' : 0 < boundaryDist Ω' (f x) := boundaryDist_pos_of_isOpen hΩ'o hΩ'ne (hmaps hx)
  have hlam : 0 < lam := div_pos hδ' hδ
  have hdxy : dist x y ≤ r := by simpa [dist_comm] using mem_closedBall.mp hy
  have hdxz : dist x z ≤ r := by simpa [dist_comm] using mem_closedBall.mp hz
  obtain ⟨hyΩ, -, hfx_fy⟩ := dist_map_bounds_of_quasihyperbolicIsometry
    hΩo hΩc hΩne hΩ'o hΩ'c hΩ'ne hmaps hisom hx (by linarith : dist x y < δ / 3)
  obtain ⟨hzΩ, -, -⟩ := dist_map_bounds_of_quasihyperbolicIsometry
    hΩo hΩc hΩne hΩ'o hΩ'c hΩ'ne hmaps hisom hx (by linarith : dist x z < δ / 3)
  have hdfxy : dist (f x) (f y) ≤ (4 / 3 : ℝ) * (r / δ) * boundaryDist Ω' (f x) := by
    have hden : 7 * δ / 8 ≤ δ - 2 * dist x y := by linarith
    have h1 : boundaryDist Ω' (f x) * dist x y / (δ - 2 * dist x y) ≤
        boundaryDist Ω' (f x) * r / (7 * δ / 8) :=
      div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hdxy hδ'.le) (by positivity) hden
    have h2 : boundaryDist Ω' (f x) * r / (7 * δ / 8) ≤
        (4 / 3 : ℝ) * (r / δ) * boundaryDist Ω' (f x) := by
      have hne : δ ≠ 0 := hδ.ne'
      field_simp
      nlinarith
    exact (hfx_fy.trans h1).trans h2
  have hδy_low : δ - r ≤ boundaryDist Ω y := by
    linarith [(le_abs_self _).trans (abs_boundaryDist_sub_le Ω x y)]
  have hδy_high : boundaryDist Ω y ≤ δ + r := by
    have h := (le_abs_self _).trans (abs_boundaryDist_sub_le Ω y x)
    linarith [dist_comm y x ▸ h]
  have hδ'fy_low : (1 - (4 / 3 : ℝ) * (r / δ)) * boundaryDist Ω' (f x) ≤ boundaryDist Ω' (f y) := by
    linarith [(le_abs_self _).trans (abs_boundaryDist_sub_le Ω' (f x) (f y))]
  have hδ'fy_high :
      boundaryDist Ω' (f y) ≤ (1 + (4 / 3 : ℝ) * (r / δ)) * boundaryDist Ω' (f x) := by
    have h := (le_abs_self _).trans (abs_boundaryDist_sub_le Ω' (f y) (f x))
    linarith [dist_comm (f y) (f x) ▸ h]
  have hdyz : dist y z ≤ 2 * r := by
    linarith [dist_triangle y x z, dist_comm y x]
  have hdyz_lt : dist y z < boundaryDist Ω y / 3 := by linarith
  obtain ⟨-, hlow_yz, hhigh_yz⟩ := dist_map_bounds_of_quasihyperbolicIsometry
    hΩo hΩc hΩne hΩ'o hΩ'c hΩ'ne hmaps hisom hyΩ hdyz_lt
  set s := r / δ
  have hs0 : 0 ≤ s := div_nonneg hr0 hδ.le
  have hs16 : s ≤ 1 / 16 := by
    dsimp only [s]
    rw [div_le_iff₀ hδ]
    linarith [hr]
  refine ⟨hyΩ, hzΩ, ?_, ?_⟩
  · rw [← dist_eq_norm, ← dist_eq_norm]
    refine le_trans ?_ hlow_yz
    have hden_pos : 0 < boundaryDist Ω y + 2 * dist y z := by
      linarith [dist_nonneg (x := y) (y := z)]
    have hden_le : boundaryDist Ω y + 2 * dist y z ≤ δ * (1 + 5 * s) := by
      have hrs : r = δ * s := by dsimp only [s]; field_simp
      linarith
    have halg : (1 - 13 * s) * (1 + 5 * s) ≤ 1 - (4 / 3 : ℝ) * s := by nlinarith
    have hpos13 : 0 ≤ 1 - 13 * s := by linarith
    have hstep1 : (1 - 13 * r / δ) * lam * dist y z =
        ((1 - 13 * s) * boundaryDist Ω' (f x) * dist y z) / δ := by
      dsimp only [lam, s]
      ring
    rw [hstep1, div_le_div_iff₀ hδ hden_pos]
    have hmul_den : ((1 - 13 * s) * boundaryDist Ω' (f x) * dist y z) *
        (boundaryDist Ω y + 2 * dist y z) ≤
        ((1 - 13 * s) * boundaryDist Ω' (f x) * dist y z) * (δ * (1 + 5 * s)) :=
      mul_le_mul_of_nonneg_left hden_le (by positivity)
    have hmul_num : ((1 - 13 * s) * (1 + 5 * s)) * boundaryDist Ω' (f x) ≤
        boundaryDist Ω' (f y) :=
      (mul_le_mul_of_nonneg_right halg hδ'.le).trans hδ'fy_low
    calc ((1 - 13 * s) * boundaryDist Ω' (f x) * dist y z) *
          (boundaryDist Ω y + 2 * dist y z)
        ≤ ((1 - 13 * s) * boundaryDist Ω' (f x) * dist y z) * (δ * (1 + 5 * s)) := hmul_den
      _ = (((1 - 13 * s) * (1 + 5 * s)) * boundaryDist Ω' (f x)) * dist y z * δ := by ring
      _ ≤ boundaryDist Ω' (f y) * dist y z * δ := by
          gcongr
  · rw [← dist_eq_norm, ← dist_eq_norm]
    refine hhigh_yz.trans ?_
    have hrs : r = δ * s := by dsimp only [s]; field_simp
    have hden_ge : δ * (1 - 5 * s) ≤ boundaryDist Ω y - 2 * dist y z := by linarith
    have hden_pos : 0 < δ * (1 - 5 * s) := by nlinarith
    have hden_pos' : 0 < boundaryDist Ω y - 2 * dist y z := hden_pos.trans_le hden_ge
    have halg : 1 + (4 / 3 : ℝ) * s ≤ (1 + 13 * s) * (1 - 5 * s) := by nlinarith
    have hstep1 : (1 + 13 * r / δ) * lam * dist y z =
        ((1 + 13 * s) * boundaryDist Ω' (f x) * dist y z) / δ := by
      dsimp only [lam, s]
      ring
    rw [hstep1, div_le_div_iff₀ hden_pos' hδ]
    have hmul_num : boundaryDist Ω' (f y) ≤
        ((1 + 13 * s) * (1 - 5 * s)) * boundaryDist Ω' (f x) :=
      hδ'fy_high.trans (mul_le_mul_of_nonneg_right halg hδ'.le)
    calc boundaryDist Ω' (f y) * dist y z * δ
        ≤ (((1 + 13 * s) * (1 - 5 * s)) * boundaryDist Ω' (f x)) * dist y z * δ := by
          gcongr
      _ = ((1 + 13 * s) * boundaryDist Ω' (f x) * dist y z) * (δ * (1 - 5 * s)) := by ring
      _ ≤ ((1 + 13 * s) * boundaryDist Ω' (f x) * dist y z) *
          (boundaryDist Ω y - 2 * dist y z) :=
          mul_le_mul_of_nonneg_left hden_ge (by positivity)

/-- **Local Lipschitz continuity of quasihyperbolic isometric maps**: any map $f : E \to F$ sending
an open connected proper subset $\Omega \subsetneq E$ into an open connected proper subset
$\Omega' \subsetneq F$ while preserving `Metric.quasihyperbolicDist` is locally Lipschitz on
$\Omega$. -/
theorem locallyLipschitzOn_of_quasihyperbolicIsometry
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω : Set E} {Ω' : Set F}
    (hΩo : IsOpen Ω) (hΩc : IsConnected Ω) (hΩne : Ωᶜ.Nonempty)
    (hΩ'o : IsOpen Ω') (hΩ'c : IsConnected Ω') (hΩ'ne : Ω'ᶜ.Nonempty)
    {f : E → F} (hmaps : MapsTo f Ω Ω')
    (hisom : ∀ x ∈ Ω, ∀ y ∈ Ω,
      quasihyperbolicDist Ω' (f x) (f y) = quasihyperbolicDist Ω x y) :
    LocallyLipschitzOn Ω f := by
  intro x hx
  set δ := boundaryDist Ω x
  have hδ : 0 < δ := boundaryDist_pos_of_isOpen hΩo hΩne hx
  set lam := boundaryDist Ω' (f x) / δ
  have hδ' : 0 < boundaryDist Ω' (f x) := boundaryDist_pos_of_isOpen hΩ'o hΩ'ne (hmaps hx)
  have hlam : 0 < lam := div_pos hδ' hδ
  set K_lip : ℝ≥0 := ⟨2 * lam, by positivity⟩
  refine ⟨K_lip, closedBall x (δ / 16),
    nhdsWithin_le_nhds (closedBall_mem_nhds x (by positivity)), ?_⟩
  refine LipschitzOnWith.of_dist_le_mul fun y hy z hz ↦ ?_
  obtain ⟨-, -, -, hup⟩ := uniform_ball_distortion hΩo hΩc hΩne hΩ'o hΩ'c hΩ'ne hmaps hisom
    hx (by positivity) le_rfl hy hz
  rw [show (K_lip : ℝ) = 2 * lam from rfl, dist_eq_norm, dist_eq_norm]
  refine hup.trans ?_
  have h13 : (1 + 13 * (δ / 16) / δ) ≤ 2 := by
    have hne : δ ≠ 0 := hδ.ne'
    field_simp
    norm_num
  gcongr

end LocalDistortion

/-! ### Stage 1: Dyadic Apollonius blow-up and $C^1$ conformality -/

section Stage1ConformalC1

private lemma apollonius_midpoint_sq {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (p m q : F) :
    ‖(m - p) - (2 : ℝ)⁻¹ • (q - p)‖ ^ 2 =
      2⁻¹ * ‖m - p‖ ^ 2 + 2⁻¹ * ‖q - m‖ ^ 2 - 4⁻¹ * ‖q - p‖ ^ 2 := by
  set u := m - p
  set v := q - m
  have hqp : q - p = u + v := by dsimp only [u, v]; abel
  have hmid : u - (2 : ℝ)⁻¹ • (u + v) = (2 : ℝ)⁻¹ • (u - v) := by
    rw [smul_add]
    module
  rw [hqp, hmid, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow,
    norm_sub_sq_real, norm_add_sq_real]
  ring

private lemma dyadic_midpoint_step
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Ω : Set E} {Ω' : Set F}
    (hΩo : IsOpen Ω) (hΩc : IsConnected Ω) (hΩne : Ωᶜ.Nonempty)
    (hΩ'o : IsOpen Ω') (hΩ'c : IsConnected Ω') (hΩ'ne : Ω'ᶜ.Nonempty)
    {f : E → F} (hmaps : MapsTo f Ω Ω')
    (hisom : ∀ x ∈ Ω, ∀ y ∈ Ω,
      quasihyperbolicDist Ω' (f x) (f y) = quasihyperbolicDist Ω x y)
    {x : E} (hx : x ∈ Ω) {h : E} (hh : ‖h‖ ≤ boundaryDist Ω x / 16) :
    let δ := boundaryDist Ω x
    let lam := boundaryDist Ω' (f x) / δ
    ‖(2 : ℝ) • (f (x + (2 : ℝ)⁻¹ • h) - f x) - (f (x + h) - f x)‖ ≤
      8 * lam / √δ * ‖h‖ * √‖h‖ := by
  intro δ lam
  rcases eq_or_ne h 0 with rfl | hh0
  · simp
  have hδ : 0 < δ := boundaryDist_pos_of_isOpen hΩo hΩne hx
  have hδ' : 0 < boundaryDist Ω' (f x) := boundaryDist_pos_of_isOpen hΩ'o hΩ'ne (hmaps hx)
  have hlam : 0 < lam := div_pos hδ' hδ
  set r := ‖h‖
  have hr_pos : 0 < r := norm_pos_iff.mpr hh0
  have hx_mem : x ∈ closedBall x r := mem_closedBall_self hr_pos.le
  have hxh_mem : x + h ∈ closedBall x r := by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
  have hxh2_mem : x + (2 : ℝ)⁻¹ • h ∈ closedBall x r := by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (by positivity)]
    linarith
  obtain ⟨-, -, -, hmp⟩ := uniform_ball_distortion hΩo hΩc hΩne hΩ'o hΩ'c hΩ'ne hmaps hisom
    hx hr_pos.le hh hxh2_mem hx_mem
  obtain ⟨-, -, -, hqm⟩ := uniform_ball_distortion hΩo hΩc hΩne hΩ'o hΩ'c hΩ'ne hmaps hisom
    hx hr_pos.le hh hxh_mem hxh2_mem
  obtain ⟨-, -, hqp, -⟩ := uniform_ball_distortion hΩo hΩc hΩne hΩ'o hΩ'c hΩ'ne hmaps hisom
    hx hr_pos.le hh hxh_mem hx_mem
  have hn1 : ‖x + (2 : ℝ)⁻¹ • h - x‖ = r / 2 := by
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity)]
    ring
  have hn2 : ‖x + h - (x + (2 : ℝ)⁻¹ • h)‖ = r / 2 := by
    have heq : x + h - (x + (2 : ℝ)⁻¹ • h) = (2 : ℝ)⁻¹ • h := by module
    rw [heq, norm_smul, Real.norm_of_nonneg (by positivity)]
    ring
  have hn3 : ‖x + h - x‖ = r := by rw [add_sub_cancel_left]
  rw [hn1] at hmp
  rw [hn2] at hqm
  rw [hn3] at hqp
  set ε := 13 * r / δ
  have hε0 : 0 ≤ ε := by positivity
  have h1ε : 0 ≤ 1 - ε := by
    have : 13 * r ≤ 13 * (δ / 16) := by linarith
    have : ε ≤ 13 / 16 := by
      dsimp only [ε]
      rw [div_le_iff₀ hδ]
      linarith
    linarith
  have hmp2 : ‖f (x + (2 : ℝ)⁻¹ • h) - f x‖ ^ 2 ≤ ((1 + ε) * lam * (r / 2)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hmp 2
  have hqm2 : ‖f (x + h) - f (x + (2 : ℝ)⁻¹ • h)‖ ^ 2 ≤ ((1 + ε) * lam * (r / 2)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hqm 2
  have hqp2 : ((1 - ε) * lam * r) ^ 2 ≤ ‖f (x + h) - f x‖ ^ 2 :=
    pow_le_pow_left₀ (by positivity) hqp 2
  have hap := apollonius_midpoint_sq (f x) (f (x + (2 : ℝ)⁻¹ • h)) (f (x + h))
  have hmid_sq : ‖(f (x + (2 : ℝ)⁻¹ • h) - f x) - (2 : ℝ)⁻¹ • (f (x + h) - f x)‖ ^ 2 ≤
      lam ^ 2 * r ^ 2 * ε := by
    calc ‖(f (x + (2 : ℝ)⁻¹ • h) - f x) - (2 : ℝ)⁻¹ • (f (x + h) - f x)‖ ^ 2
        = 2⁻¹ * ‖f (x + (2 : ℝ)⁻¹ • h) - f x‖ ^ 2 +
            2⁻¹ * ‖f (x + h) - f (x + (2 : ℝ)⁻¹ • h)‖ ^ 2 -
            4⁻¹ * ‖f (x + h) - f x‖ ^ 2 := hap
      _ ≤ 2⁻¹ * ((1 + ε) * lam * (r / 2)) ^ 2 + 2⁻¹ * ((1 + ε) * lam * (r / 2)) ^ 2 -
            4⁻¹ * ((1 - ε) * lam * r) ^ 2 := by linarith
      _ = lam ^ 2 * r ^ 2 * ε := by ring
  have hscale : (2 : ℝ) • (f (x + (2 : ℝ)⁻¹ • h) - f x) - (f (x + h) - f x) =
      (2 : ℝ) • ((f (x + (2 : ℝ)⁻¹ • h) - f x) - (2 : ℝ)⁻¹ • (f (x + h) - f x)) := by module
  have hsq_goal :
      ‖(2 : ℝ) • (f (x + (2 : ℝ)⁻¹ • h) - f x) - (f (x + h) - f x)‖ ^ 2 ≤
        (8 * lam / √δ * r * √r) ^ 2 := by
    rw [hscale, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
    have hrhs : (8 * lam / √δ * r * √r) ^ 2 = 64 * (lam ^ 2 * r ^ 3 / δ) := by
      have hsq_δ : √δ ^ 2 = δ := Real.sq_sqrt hδ.le
      have hsq_r : √r ^ 2 = r := Real.sq_sqrt hr_pos.le
      calc (8 * lam / √δ * r * √r) ^ 2
          = 64 * lam ^ 2 / (√δ ^ 2) * r ^ 2 * (√r ^ 2) := by ring
        _ = 64 * (lam ^ 2 * r ^ 3 / δ) := by rw [hsq_δ, hsq_r]; ring
    rw [hrhs]
    have hlhs : 2 ^ 2 * (lam ^ 2 * r ^ 2 * ε) = 52 * (lam ^ 2 * r ^ 3 / δ) := by
      dsimp only [ε]; ring
    calc (2 : ℝ) ^ 2 * ‖(f (x + (2 : ℝ)⁻¹ • h) - f x) - (2 : ℝ)⁻¹ • (f (x + h) - f x)‖ ^ 2
        ≤ (2 : ℝ) ^ 2 * (lam ^ 2 * r ^ 2 * ε) := by gcongr
      _ = 52 * (lam ^ 2 * r ^ 3 / δ) := hlhs
      _ ≤ 64 * (lam ^ 2 * r ^ 3 / δ) := by
          have : 0 ≤ lam ^ 2 * r ^ 3 / δ := by positivity
          linarith
  exact (abs_le_of_sq_le_sq' hsq_goal (by positivity)).2

private noncomputable def dyadicQuotient
    {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (f : E → F) (x h : E) (k : ℕ) : F :=
  (2 : ℝ) ^ k • (f (x + ((2 : ℝ) ^ k)⁻¹ • h) - f x)

private lemma dyadicQuotient_tendsto_and_bound
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {Ω : Set E} {Ω' : Set F}
    (hΩo : IsOpen Ω) (hΩc : IsConnected Ω) (hΩne : Ωᶜ.Nonempty)
    (hΩ'o : IsOpen Ω') (hΩ'c : IsConnected Ω') (hΩ'ne : Ω'ᶜ.Nonempty)
    {f : E → F} (hmaps : MapsTo f Ω Ω')
    (hisom : ∀ x ∈ Ω, ∀ y ∈ Ω,
      quasihyperbolicDist Ω' (f x) (f y) = quasihyperbolicDist Ω x y)
    {x : E} (hx : x ∈ Ω) {h : E} (hh : ‖h‖ ≤ boundaryDist Ω x / 16) :
    let δ := boundaryDist Ω x
    let lam := boundaryDist Ω' (f x) / δ
    let L := limUnder atTop (dyadicQuotient f x h)
    Tendsto (dyadicQuotient f x h) atTop (𝓝 L) ∧
      ‖f (x + h) - f x - L‖ ≤ 32 * lam / √δ * ‖h‖ * √‖h‖ := by
  intro δ lam L
  have hδ : 0 < δ := boundaryDist_pos_of_isOpen hΩo hΩne hx
  have hδ' : 0 < boundaryDist Ω' (f x) := boundaryDist_pos_of_isOpen hΩ'o hΩ'ne (hmaps hx)
  have hlam : 0 < lam := div_pos hδ' hδ
  set C := 8 * lam / √δ * ‖h‖ * √‖h‖
  have hC_nn : 0 ≤ C := by positivity
  set q := (√2)⁻¹
  have hsqrt2_pos : 0 < √2 := Real.sqrt_pos.mpr two_pos
  have hq_nn : 0 ≤ q := by positivity
  have hq_lt : q < 1 := inv_lt_one_of_one_lt₀ (by
    rw [Real.lt_sqrt zero_le_one]
    norm_num)
  have hsqrt_pow : ∀ m : ℕ, √((2 : ℝ) ^ m) = (√2) ^ m := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, pow_succ, Real.sqrt_mul (by positivity), ih]
  have hstep : ∀ k : ℕ, dist (dyadicQuotient f x h k) (dyadicQuotient f x h (k + 1)) ≤
      C * q ^ k := fun k ↦ by
    set hk := ((2 : ℝ) ^ k)⁻¹ • h
    have hhk_norm : ‖hk‖ = ((2 : ℝ) ^ k)⁻¹ * ‖h‖ := by
      dsimp only [hk]
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have hhk_le : ‖hk‖ ≤ δ / 16 := by
      rw [hhk_norm]
      have hle1 : ((2 : ℝ) ^ k)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
      calc ((2 : ℝ) ^ k)⁻¹ * ‖h‖ ≤ 1 * ‖h‖ :=
            mul_le_mul_of_nonneg_right hle1 (norm_nonneg h)
        _ = ‖h‖ := one_mul _
        _ ≤ δ / 16 := hh
    have hdiff : dyadicQuotient f x h (k + 1) - dyadicQuotient f x h k =
        (2 : ℝ) ^ k • ((2 : ℝ) • (f (x + (2 : ℝ)⁻¹ • hk) - f x) - (f (x + hk) - f x)) := by
      have harg : ((2 : ℝ) ^ (k + 1))⁻¹ • h = (2 : ℝ)⁻¹ • hk := by
        dsimp only [hk]
        rw [pow_succ, mul_inv, mul_comm, smul_smul]
      change (2 : ℝ) ^ (k + 1) • (f (x + ((2 : ℝ) ^ (k + 1))⁻¹ • h) - f x) -
          (2 : ℝ) ^ k • (f (x + hk) - f x) = _
      rw [harg, pow_succ, mul_smul, ← smul_sub]
    rw [dist_comm, dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hbd := dyadic_midpoint_step hΩo hΩc hΩne hΩ'o hΩ'c hΩ'ne hmaps hisom hx hhk_le
    refine (mul_le_mul_of_nonneg_left hbd (by positivity)).trans_eq ?_
    rw [hhk_norm, Real.sqrt_mul (by positivity), Real.sqrt_inv, hsqrt_pow k]
    dsimp only [C, δ, lam, q]
    have h2k : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero k two_ne_zero
    have hsq2k : (√2) ^ k ≠ 0 := pow_ne_zero k hsqrt2_pos.ne'
    rw [inv_pow]
    field_simp
  have hcauchy : CauchySeq (dyadicQuotient f x h) :=
    cauchySeq_of_le_geometric q C hq_lt hstep
  have htend : Tendsto (dyadicQuotient f x h) atTop (𝓝 L) := hcauchy.tendsto_limUnder
  refine ⟨htend, ?_⟩
  have hdist0 : dist (dyadicQuotient f x h 0) L ≤ C / (1 - q) :=
    dist_le_of_le_geometric_of_tendsto₀ q C hq_lt hstep htend
  have hq0 : dyadicQuotient f x h 0 = f (x + h) - f x := by simp [dyadicQuotient]
  rw [hq0, dist_eq_norm] at hdist0
  refine hdist0.trans ?_
  have h1q_pos : 0 < 1 - q := sub_pos.mpr hq_lt
  have h1q : 1 / 4 ≤ 1 - q := by
    have hsq : (4 : ℝ) ^ 2 ≤ (3 * √2) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt zero_le_two]
      norm_num
    have h4le : (4 : ℝ) ≤ 3 * √2 := (abs_le_of_sq_le_sq' hsq (by positivity)).2
    dsimp only [q]
    rw [le_sub_comm, inv_eq_one_div, div_le_iff₀ hsqrt2_pos]
    linarith
  calc C / (1 - q) ≤ C / (1 / 4 : ℝ) := div_le_div_of_nonneg_left hC_nn (by norm_num) h1q
    _ = 32 * lam / √δ * ‖h‖ * √‖h‖ := by dsimp only [C]; ring

private lemma blowup_fderiv_and_remainder
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {Ω Ω' : Set E}
    (hΩo : IsOpen Ω) (hΩc : IsConnected Ω) (hΩne : Ωᶜ.Nonempty)
    (hΩ'o : IsOpen Ω') (hΩ'c : IsConnected Ω') (hΩ'ne : Ω'ᶜ.Nonempty)
    {f : E → E} (hmaps : MapsTo f Ω Ω')
    (hisom : ∀ x ∈ Ω, ∀ y ∈ Ω,
      quasihyperbolicDist Ω' (f x) (f y) = quasihyperbolicDist Ω x y)
    {x : E} (hx : x ∈ Ω) :
    let δ := boundaryDist Ω x
    let lam := boundaryDist Ω' (f x) / δ
    DifferentiableAt ℝ f x ∧
      (∀ u v : E, ⟪fderiv ℝ f x u, fderiv ℝ f x v⟫ = lam ^ 2 * ⟪u, v⟫) ∧
      (∀ h : E, ‖h‖ ≤ δ / 16 →
        ‖f (x + h) - f x - fderiv ℝ f x h‖ ≤ 32 * lam / √δ * ‖h‖ * √‖h‖) := by
  intro δ lam
  have hδ : 0 < δ := boundaryDist_pos_of_isOpen hΩo hΩne hx
  have hδ' : 0 < boundaryDist Ω' (f x) := boundaryDist_pos_of_isOpen hΩ'o hΩ'ne (hmaps hx)
  have hlam : 0 < lam := div_pos hδ' hδ
  set s := δ / 16
  have hs : 0 < s := by positivity
  let L : E → E := fun h ↦ limUnder atTop (dyadicQuotient f x h)
  have hL0 : L 0 = 0 := by
    have hzero : dyadicQuotient f x 0 = fun _ ↦ 0 := by
      ext k
      simp [dyadicQuotient]
    dsimp only [L]
    rw [hzero]
    exact tendsto_const_nhds.limUnder_eq
  have hL_dist : ∀ u ∈ closedBall (0 : E) s, ∀ v ∈ closedBall (0 : E) s,
      dist (lam⁻¹ • L u) (lam⁻¹ • L v) = dist u v := by
    intro u hu v hv
    have hu_norm : ‖u‖ ≤ δ / 16 := by simpa [s] using mem_closedBall_zero_iff.mp hu
    have hv_norm : ‖v‖ ≤ δ / 16 := by simpa [s] using mem_closedBall_zero_iff.mp hv
    have htu := (dyadicQuotient_tendsto_and_bound hΩo hΩc hΩne hΩ'o hΩ'c hΩ'ne
      hmaps hisom hx hu_norm).1
    have htv := (dyadicQuotient_tendsto_and_bound hΩo hΩc hΩne hΩ'o hΩ'c hΩ'ne
      hmaps hisom hx hv_norm).1
    have hnorm_lim : Tendsto (fun k ↦ ‖dyadicQuotient f x u k - dyadicQuotient f x v k‖)
        atTop (𝓝 ‖L u - L v‖) :=
      (htu.sub htv).norm
    have hlow_ev : ∀ k : ℕ,
        (1 - 13 * (((2 : ℝ) ^ k)⁻¹ * s) / δ) * lam * ‖u - v‖ ≤
          ‖dyadicQuotient f x u k - dyadicQuotient f x v k‖ ∧
        ‖dyadicQuotient f x u k - dyadicQuotient f x v k‖ ≤
          (1 + 13 * (((2 : ℝ) ^ k)⁻¹ * s) / δ) * lam * ‖u - v‖ := fun k ↦ by
      set rk := ((2 : ℝ) ^ k)⁻¹ * s
      have hrk0 : 0 ≤ rk := by positivity
      have hrk_le : rk ≤ δ / 16 := by
        dsimp only [rk, s]
        have hle1 : ((2 : ℝ) ^ k)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
        nlinarith
      have huk : x + ((2 : ℝ) ^ k)⁻¹ • u ∈ closedBall x rk := by
        rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left hu_norm (by positivity)
      have hvk : x + ((2 : ℝ) ^ k)⁻¹ • v ∈ closedBall x rk := by
        rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left hv_norm (by positivity)
      obtain ⟨-, -, hlo, hhi⟩ := uniform_ball_distortion hΩo hΩc hΩne hΩ'o hΩ'c hΩ'ne
        hmaps hisom hx hrk0 hrk_le huk hvk
      have hsub_x : (x + ((2 : ℝ) ^ k)⁻¹ • u) - (x + ((2 : ℝ) ^ k)⁻¹ • v) =
          ((2 : ℝ) ^ k)⁻¹ • (u - v) := by module
      rw [hsub_x, norm_smul, Real.norm_of_nonneg (by positivity)] at hlo hhi
      have hdiff_q : dyadicQuotient f x u k - dyadicQuotient f x v k =
          (2 : ℝ) ^ k • (f (x + ((2 : ℝ) ^ k)⁻¹ • u) - f (x + ((2 : ℝ) ^ k)⁻¹ • v)) := by
        dsimp only [dyadicQuotient]
        rw [← smul_sub]
        congr 1
        abel
      rw [hdiff_q, norm_smul, Real.norm_of_nonneg (by positivity)]
      have h2k_ne : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero k two_ne_zero
      constructor
      · have hm := mul_le_mul_of_nonneg_left hlo (by positivity : 0 ≤ (2 : ℝ) ^ k)
        calc (1 - 13 * rk / δ) * lam * ‖u - v‖
            = (2 : ℝ) ^ k * ((1 - 13 * rk / δ) * lam * (((2 : ℝ) ^ k)⁻¹ * ‖u - v‖)) := by
                field_simp
          _ ≤ (2 : ℝ) ^ k * ‖f (x + ((2 : ℝ) ^ k)⁻¹ • u) - f (x + ((2 : ℝ) ^ k)⁻¹ • v)‖ := hm
      · have hm := mul_le_mul_of_nonneg_left hhi (by positivity : 0 ≤ (2 : ℝ) ^ k)
        calc (2 : ℝ) ^ k * ‖f (x + ((2 : ℝ) ^ k)⁻¹ • u) - f (x + ((2 : ℝ) ^ k)⁻¹ • v)‖
            ≤ (2 : ℝ) ^ k * ((1 + 13 * rk / δ) * lam * (((2 : ℝ) ^ k)⁻¹ * ‖u - v‖)) := hm
          _ = (1 + 13 * rk / δ) * lam * ‖u - v‖ := by field_simp
    have hpow0 : Tendsto (fun k : ℕ ↦ ((2 : ℝ) ^ k)⁻¹) atTop (𝓝 0) := by
      simp_rw [← inv_pow]
      exact tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
    have hlim_lo : Tendsto
        (fun k : ℕ ↦ (1 - 13 * (((2 : ℝ) ^ k)⁻¹ * s) / δ) * lam * ‖u - v‖)
        atTop (𝓝 (lam * ‖u - v‖)) := by
      have h := ((((tendsto_const_nhds (x := (1 : ℝ))).sub
        (((hpow0.mul_const s).const_mul 13).div_const δ)).mul_const lam).mul_const ‖u - v‖)
      simpa using h
    have hlim_hi : Tendsto
        (fun k : ℕ ↦ (1 + 13 * (((2 : ℝ) ^ k)⁻¹ * s) / δ) * lam * ‖u - v‖)
        atTop (𝓝 (lam * ‖u - v‖)) := by
      have h := ((((tendsto_const_nhds (x := (1 : ℝ))).add
        (((hpow0.mul_const s).const_mul 13).div_const δ)).mul_const lam).mul_const ‖u - v‖)
      simpa using h
    have heq_norm : ‖L u - L v‖ = lam * ‖u - v‖ :=
      le_antisymm
        (le_of_tendsto_of_tendsto hnorm_lim hlim_hi (Eventually.of_forall fun k ↦ (hlow_ev k).2))
        (le_of_tendsto_of_tendsto hlim_lo hnorm_lim (Eventually.of_forall fun k ↦ (hlow_ev k).1))
    rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hlam.le),
      heq_norm, inv_mul_cancel_left₀ hlam.ne', dist_eq_norm]
  have hL_inner : ∀ u ∈ closedBall (0 : E) s, ∀ v ∈ closedBall (0 : E) s,
      ⟪L u, L v⟫ = lam ^ 2 * ⟪u, v⟫ := by
    intro u hu v hv
    have h0_mem : (0 : E) ∈ closedBall (0 : E) s := mem_closedBall_self hs.le
    have hnu : ‖lam⁻¹ • L u‖ = ‖u‖ := by
      simpa [dist_eq_norm, hL0] using hL_dist u hu 0 h0_mem
    have hnv : ‖lam⁻¹ • L v‖ = ‖v‖ := by
      simpa [dist_eq_norm, hL0] using hL_dist v hv 0 h0_mem
    have hnuv : ‖lam⁻¹ • L u - lam⁻¹ • L v‖ = ‖u - v‖ := by
      simpa [dist_eq_norm] using hL_dist u hu v hv
    have hsq := norm_sub_sq_real (lam⁻¹ • L u) (lam⁻¹ • L v)
    have hsq0 := norm_sub_sq_real u v
    rw [hnu, hnv, hnuv] at hsq
    have hinner : ⟪lam⁻¹ • L u, lam⁻¹ • L v⟫ = ⟪u, v⟫ := by linarith
    rw [real_inner_smul_left, real_inner_smul_right] at hinner
    have hne : lam ≠ 0 := hlam.ne'
    field_simp at hinner
    linarith
  let b := stdOrthonormalBasis ℝ E
  let T : E →L[ℝ] E := ∑ i, (innerSL ℝ (b i)).smulRight (s⁻¹ • L (s • b i))
  have hT_apply : ∀ v : E, T v = ∑ i, ⟪b i, v⟫ • (s⁻¹ • L (s • b i)) := fun v ↦ by
    simp [T]
  have hsb_mem : ∀ i, s • b i ∈ closedBall (0 : E) s := fun i ↦ by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hs.le, b.norm_eq_one, mul_one]
  have hT_inner : ∀ u v : E, ⟪T u, T v⟫ = lam ^ 2 * ⟪u, v⟫ := fun u v ↦ by
    rw [hT_apply u, hT_apply v, sum_inner]
    have hrow : ∀ i, ⟪⟪b i, u⟫ • (s⁻¹ • L (s • b i)), ∑ j, ⟪b j, v⟫ • (s⁻¹ • L (s • b j))⟫ =
        lam ^ 2 * (⟪b i, u⟫ * ⟪b i, v⟫) := fun i ↦ by
      rw [real_inner_smul_left, real_inner_smul_left, inner_sum]
      have hcol : ∀ j, ⟪L (s • b i), ⟪b j, v⟫ • (s⁻¹ • L (s • b j))⟫ =
          if i = j then s * lam ^ 2 * ⟪b i, v⟫ else 0 := fun j ↦ by
        rw [real_inner_smul_right, real_inner_smul_right,
          hL_inner _ (hsb_mem i) _ (hsb_mem j), real_inner_smul_left,
          real_inner_smul_right, b.inner_eq_ite]
        split_ifs with hij
        · subst hij
          have hs_ne : s ≠ 0 := hs.ne'
          field_simp
        · ring
      simp_rw [hcol]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      have hs_ne : s ≠ 0 := hs.ne'
      field_simp
    rw [Finset.sum_congr rfl fun i _ ↦ hrow i, ← Finset.mul_sum]
    congr 1
    simpa only [real_inner_comm (b _)] using b.sum_inner_mul_inner u v
  have hLT_eq : ∀ h ∈ closedBall (0 : E) s, L h = T h := fun h hh ↦ by
    have hcross : ⟪L h, T h⟫ = lam ^ 2 * ⟪h, h⟫ := by
      rw [hT_apply h, inner_sum]
      have hterm : ∀ i, ⟪L h, ⟪b i, h⟫ • (s⁻¹ • L (s • b i))⟫ =
          lam ^ 2 * (⟪b i, h⟫ * ⟪h, b i⟫) := fun i ↦ by
        rw [real_inner_smul_right, real_inner_smul_right, hL_inner h hh _ (hsb_mem i),
          real_inner_smul_right]
        have hs_ne : s ≠ 0 := hs.ne'
        field_simp
      rw [Finset.sum_congr rfl fun i _ ↦ hterm i, ← Finset.mul_sum]
      congr 1
      have hp := b.sum_inner_mul_inner h h
      simpa only [real_inner_comm (b _) h] using hp
    have hsq : ‖L h - T h‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        hL_inner h hh h hh, hT_inner h h, hcross]
      ring
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
  have hrem : ∀ h : E, ‖h‖ ≤ δ / 16 →
      ‖f (x + h) - f x - T h‖ ≤ 32 * lam / √δ * ‖h‖ * √‖h‖ := fun h hh ↦ by
    have hh_mem : h ∈ closedBall (0 : E) s := mem_closedBall_zero_iff.mpr hh
    rw [← hLT_eq h hh_mem]
    exact (dyadicQuotient_tendsto_and_bound hΩo hΩc hΩne hΩ'o hΩ'c hΩ'ne hmaps hisom hx hh).2
  have hfderiv : HasFDerivAt f T x := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro ε hε
    set C := 32 * lam / √δ
    have hC_pos : 0 < C := by positivity
    set η := min (δ / 16) ((ε / C) ^ 2)
    have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
    filter_upwards [Metric.ball_mem_nhds (0 : E) hη_pos] with h hh
    rw [mem_ball_zero_iff] at hh
    have hh1 : ‖h‖ ≤ δ / 16 := hh.le.trans (min_le_left _ _)
    have hh2 : ‖h‖ ≤ (ε / C) ^ 2 := hh.le.trans (min_le_right _ _)
    have hsqrt_le : √‖h‖ ≤ ε / C := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ ε / C)]
      exact Real.sqrt_le_sqrt hh2
    calc ‖f (x + h) - f x - T h‖
        ≤ C * ‖h‖ * √‖h‖ := hrem h hh1
      _ = (C * √‖h‖) * ‖h‖ := by ring
      _ ≤ (C * (ε / C)) * ‖h‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt_le hC_pos.le) (norm_nonneg h)
      _ = ε * ‖h‖ := by rw [mul_div_cancel₀ _ hC_pos.ne']
  rw [hfderiv.fderiv]
  exact ⟨hfderiv.differentiableAt, hT_inner, hrem⟩

private lemma opNorm_fderiv_sub_le_of_remainder
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {x y : E} {r : ℝ} {p : ℝ → ℝ} (hp_nn : ∀ t, 0 ≤ t → 0 ≤ p t)
    (hp_mono : ∀ t₁ t₂, 0 ≤ t₁ → t₁ ≤ t₂ → p t₁ ≤ p t₂)
    (hx_rem : ∀ w : E, ‖w‖ ≤ 2 * r → ‖f (x + w) - f x - fderiv ℝ f x w‖ ≤ ‖w‖ * p ‖w‖)
    (hy_rem : ∀ v : E, ‖v‖ ≤ r → ‖f (y + v) - f y - fderiv ℝ f y v‖ ≤ ‖v‖ * p ‖v‖)
    (hxy : y ≠ x) (hr_eq : r = ‖y - x‖) :
    ‖fderiv ℝ f y - fderiv ℝ f x‖ ≤ 6 * p (2 * ‖y - x‖) := by
  have hr_pos : 0 < r := hr_eq ▸ norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (by norm_num)
    (hp_nn _ (by positivity))) fun ξ ↦ ?_
  rcases eq_or_ne ξ 0 with rfl | hξ0
  · simp
  have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ0
  set v : E := (r / ‖ξ‖) • ξ
  have hv_norm : ‖v‖ = r := by
    dsimp only [v]
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hξ_pos.ne']
  set w : E := (y - x) + v
  have hw_norm : ‖w‖ ≤ 2 * r := by
    calc ‖w‖ ≤ ‖y - x‖ + ‖v‖ := norm_add_le _ _
      _ = r + r := by rw [← hr_eq, hv_norm]
      _ = 2 * r := by ring
  have hid : (fderiv ℝ f y - fderiv ℝ f x) v =
      (f (x + w) - f x - fderiv ℝ f x w) -
        (f (x + (y - x)) - f x - fderiv ℝ f x (y - x)) -
        (f (y + v) - f y - fderiv ℝ f y v) := by
    have hxw : x + w = y + v := by dsimp only [w]; abel
    have hxy' : x + (y - x) = y := by abel
    rw [hxw, hxy', FunLike.coe_sub, Pi.sub_apply, map_add]
    abel
  have hp_r : p r ≤ p (2 * r) := hp_mono r (2 * r) hr_pos.le (by linarith)
  have hp_yx : p ‖y - x‖ ≤ p (2 * r) := hr_eq ▸ hp_r
  have hp_w : p ‖w‖ ≤ p (2 * r) := hp_mono ‖w‖ (2 * r) (norm_nonneg w) hw_norm
  have h1 : ‖f (x + w) - f x - fderiv ℝ f x w‖ ≤ 2 * r * p (2 * r) :=
    (hx_rem w hw_norm).trans (mul_le_mul hw_norm hp_w (hp_nn _ (norm_nonneg w)) (by positivity))
  have h2 : ‖f (x + (y - x)) - f x - fderiv ℝ f x (y - x)‖ ≤ r * p (2 * r) := by
    calc ‖f (x + (y - x)) - f x - fderiv ℝ f x (y - x)‖
        ≤ ‖y - x‖ * p ‖y - x‖ := hx_rem (y - x) (by linarith)
      _ = r * p ‖y - x‖ := by rw [← hr_eq]
      _ ≤ r * p (2 * r) := mul_le_mul_of_nonneg_left hp_yx hr_pos.le
  have h3 : ‖f (y + v) - f y - fderiv ℝ f y v‖ ≤ r * p (2 * r) := by
    calc ‖f (y + v) - f y - fderiv ℝ f y v‖
        ≤ ‖v‖ * p ‖v‖ := hy_rem v hv_norm.le
      _ = r * p r := by rw [hv_norm]
      _ ≤ r * p (2 * r) := mul_le_mul_of_nonneg_left hp_r hr_pos.le
  have hv_bd : ‖(fderiv ℝ f y - fderiv ℝ f x) v‖ ≤ 4 * r * p (2 * r) := by
    rw [hid]
    have htri : ‖(f (x + w) - f x - fderiv ℝ f x w) -
        (f (x + (y - x)) - f x - fderiv ℝ f x (y - x)) -
        (f (y + v) - f y - fderiv ℝ f y v)‖ ≤
        ‖f (x + w) - f x - fderiv ℝ f x w‖ +
          ‖f (x + (y - x)) - f x - fderiv ℝ f x (y - x)‖ +
          ‖f (y + v) - f y - fderiv ℝ f y v‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    linarith
  have hξ_eq : (fderiv ℝ f y - fderiv ℝ f x) ξ =
      (‖ξ‖ / r) • (fderiv ℝ f y - fderiv ℝ f x) v := by
    dsimp only [v]
    rw [map_smul, smul_smul]
    have h1 : (‖ξ‖ / r) * (r / ‖ξ‖) = 1 := by
      have hr_ne := hr_pos.ne'
      have hξ_ne := hξ_pos.ne'
      field_simp
    rw [h1, one_smul]
  rw [hξ_eq, norm_smul, Real.norm_of_nonneg (by positivity)]
  calc (‖ξ‖ / r) * ‖(fderiv ℝ f y - fderiv ℝ f x) v‖
      ≤ (‖ξ‖ / r) * (4 * r * p (2 * r)) := mul_le_mul_of_nonneg_left hv_bd (by positivity)
    _ = 4 * p (2 * ‖y - x‖) * ‖ξ‖ := by
        have hr_ne := hr_pos.ne'
        rw [← hr_eq]
        field_simp
    _ ≤ 6 * p (2 * ‖y - x‖) * ‖ξ‖ := by
        have : 0 ≤ p (2 * ‖y - x‖) * ‖ξ‖ :=
          mul_nonneg (hp_nn _ (by positivity)) (norm_nonneg ξ)
        linarith

private lemma fderiv_holder_half_on_ball
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {Ω Ω' : Set E}
    (hΩo : IsOpen Ω) (hΩc : IsConnected Ω) (hΩne : Ωᶜ.Nonempty)
    (hΩ'o : IsOpen Ω') (hΩ'c : IsConnected Ω') (hΩ'ne : Ω'ᶜ.Nonempty)
    {f : E → E} (hmaps : MapsTo f Ω Ω')
    (hisom : ∀ x ∈ Ω, ∀ y ∈ Ω,
      quasihyperbolicDist Ω' (f x) (f y) = quasihyperbolicDist Ω x y)
    {x₀ : E} (hx₀ : x₀ ∈ Ω) :
    ∃ (r₀ C₀ : ℝ), 0 < r₀ ∧ 0 < C₀ ∧ closedBall x₀ r₀ ⊆ Ω ∧
      ∀ y ∈ closedBall x₀ r₀, ∀ z ∈ closedBall x₀ r₀,
        ‖fderiv ℝ f z - fderiv ℝ f y‖ ≤ C₀ * √‖z - y‖ := by
  set δ₀ := boundaryDist Ω x₀
  have hδ₀ : 0 < δ₀ := boundaryDist_pos_of_isOpen hΩo hΩne hx₀
  have hδ'₀ : 0 < boundaryDist Ω' (f x₀) :=
    boundaryDist_pos_of_isOpen hΩ'o hΩ'ne (hmaps hx₀)
  set r₀ := δ₀ / 128
  have hr₀ : 0 < r₀ := by positivity
  have hsub : closedBall x₀ r₀ ⊆ Ω := fun y hy ↦ by
    obtain ⟨hyΩ, -, -, -⟩ := uniform_ball_distortion hΩo hΩc hΩne hΩ'o hΩ'c hΩ'ne
      hmaps hisom hx₀ (by positivity : (0 : ℝ) ≤ δ₀ / 16) le_rfl
      (closedBall_subset_closedBall (by dsimp [r₀]; linarith) hy)
      (mem_closedBall_self (by positivity))
    exact hyΩ
  set M_δ' := 2 * boundaryDist Ω' (f x₀)
  set m_δ := δ₀ / 2
  have hm_δ : 0 < m_δ := by positivity
  set K := 32 * (M_δ' / m_δ) / √m_δ
  have hK : 0 < K := by positivity
  refine ⟨r₀, 12 * K, hr₀, by positivity, hsub, fun y hy z hz ↦ ?_⟩
  rcases eq_or_ne z y with rfl | hzy
  · simp
  have hbd_all : ∀ q ∈ closedBall x₀ r₀,
      m_δ ≤ boundaryDist Ω q ∧ boundaryDist Ω' (f q) ≤ M_δ' := fun q hq ↦ by
    have hqx : dist x₀ q ≤ δ₀ / 16 := by
      have := mem_closedBall.mp hq
      rw [dist_comm] at this
      dsimp only [r₀] at this
      linarith
    have hδq : m_δ ≤ boundaryDist Ω q := by
      have h := (le_abs_self _).trans (abs_boundaryDist_sub_le Ω x₀ q)
      dsimp only [m_δ]
      linarith
    obtain ⟨-, -, -, hfq⟩ := uniform_ball_distortion hΩo hΩc hΩne hΩ'o hΩ'c hΩ'ne
      hmaps hisom hx₀ (by positivity) le_rfl
      (closedBall_subset_closedBall (by dsimp [r₀]; linarith) hq)
      (mem_closedBall_self (by positivity))
    have hfxq : dist (f q) (f x₀) ≤ boundaryDist Ω' (f x₀) := by
      rw [dist_eq_norm]
      refine hfq.trans ?_
      have hne : δ₀ ≠ 0 := hδ₀.ne'
      have hqx' : ‖q - x₀‖ ≤ δ₀ / 128 := by simpa [dist_eq_norm, r₀] using mem_closedBall.mp hq
      calc (1 + 13 * (δ₀ / 16) / δ₀) * (boundaryDist Ω' (f x₀) / δ₀) * ‖q - x₀‖
          ≤ (29 / 16 : ℝ) * (boundaryDist Ω' (f x₀) / δ₀) * (δ₀ / 128) := by
            have h29 : 1 + 13 * (δ₀ / 16) / δ₀ = 29 / 16 := by field_simp; ring
            rw [h29]
            gcongr
        _ = (29 / 2048 : ℝ) * boundaryDist Ω' (f x₀) := by field_simp; ring
        _ ≤ boundaryDist Ω' (f x₀) := by linarith
    have hδ'q : boundaryDist Ω' (f q) ≤ M_δ' := by
      have h := (le_abs_self _).trans (abs_boundaryDist_sub_le Ω' (f q) (f x₀))
      dsimp only [M_δ']
      linarith
    exact ⟨hδq, hδ'q⟩
  have hrem_pt : ∀ q ∈ closedBall x₀ r₀, ∀ u : E, ‖u‖ ≤ m_δ / 16 →
      ‖f (q + u) - f q - fderiv ℝ f q u‖ ≤ K * ‖u‖ * √‖u‖ := fun q hq u hu ↦ by
    obtain ⟨hδq, hδ'q⟩ := hbd_all q hq
    have hu' : ‖u‖ ≤ boundaryDist Ω q / 16 := hu.trans (by linarith)
    have hrem := (blowup_fderiv_and_remainder hΩo hΩc hΩne hΩ'o hΩ'c hΩ'ne
      hmaps hisom (hsub hq)).2.2 u hu'
    refine hrem.trans ?_
    have hlam_le : boundaryDist Ω' (f q) / boundaryDist Ω q ≤ M_δ' / m_δ :=
      div_le_div₀ (by positivity) hδ'q hm_δ hδq
    have hsqrt_le : √m_δ ≤ √(boundaryDist Ω q) := Real.sqrt_le_sqrt hδq
    have hK_le : 32 * (boundaryDist Ω' (f q) / boundaryDist Ω q) / √(boundaryDist Ω q) ≤ K := by
      dsimp only [K]
      exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hlam_le (by norm_num))
        (Real.sqrt_pos.mpr hm_δ) hsqrt_le
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hK_le (norm_nonneg u)) (Real.sqrt_nonneg _)
  have hzy_norm : 2 * ‖z - y‖ ≤ m_δ / 16 := by
    have h1 : ‖z - y‖ ≤ 2 * r₀ := by
      rw [← dist_eq_norm]
      calc dist z y ≤ dist z x₀ + dist x₀ y := dist_triangle z x₀ y
        _ = dist z x₀ + dist y x₀ := by rw [dist_comm x₀ y]
        _ ≤ r₀ + r₀ := add_le_add (mem_closedBall.mp hz) (mem_closedBall.mp hy)
        _ = 2 * r₀ := by ring
    dsimp only [r₀, m_δ] at h1 ⊢
    linarith
  have hop := opNorm_fderiv_sub_le_of_remainder
    (p := fun t ↦ K * √t)
    (fun t _ ↦ by positivity)
    (fun t₁ t₂ _ h12 ↦ mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h12) hK.le)
    (fun w hw ↦ by
      have := hrem_pt y hy w (hw.trans hzy_norm)
      calc ‖f (y + w) - f y - fderiv ℝ f y w‖ ≤ K * ‖w‖ * √‖w‖ := this
        _ = ‖w‖ * (K * √‖w‖) := by ring)
    (fun v hv ↦ by
      have hv' : ‖v‖ ≤ 2 * ‖z - y‖ := by linarith [norm_nonneg (z - y)]
      have := hrem_pt z hz v (hv'.trans hzy_norm)
      calc ‖f (z + v) - f z - fderiv ℝ f z v‖ ≤ K * ‖v‖ * √‖v‖ := this
        _ = ‖v‖ * (K * √‖v‖) := by ring)
    hzy rfl
  refine hop.trans ?_
  rw [Real.sqrt_mul zero_le_two]
  have hsqrt2 : √2 ≤ 2 := by
    rw [Real.sqrt_le_iff]
    norm_num
  calc 6 * (K * (√2 * √‖z - y‖))
      = (6 * √2) * K * √‖z - y‖ := by ring
    _ ≤ 12 * K * √‖z - y‖ := by
        have : 0 ≤ K * √‖z - y‖ := by positivity
        nlinarith

/-- **$C^1$ regularity and conformality of quasihyperbolic isometric maps**: let $E$ be a
finite-dimensional real inner product space, let $\Omega, \Omega' \subsetneq E$ be open connected
proper subsets, and let $f : E \to E$ map $\Omega$ into $\Omega'$ while preserving
`Metric.quasihyperbolicDist`. Then $f$ is $C^1$ on $\Omega$, conformal at every point
$x \in \Omega$, and satisfies
$$\langle Df(x)u, Df(x)v \rangle =
  \left(\frac{\delta_{\Omega'}(f(x))}{\delta_\Omega(x)}\right)^2 \langle u, v \rangle
  \quad\text{and}\quad
  \|Df(x)v\| = \frac{\delta_{\Omega'}(f(x))}{\delta_\Omega(x)} \|v\|$$
for all $x \in \Omega$ and $u, v \in E$. -/
theorem contDiffOn_one_and_conformalAt_of_quasihyperbolicIsometry
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {Ω Ω' : Set E}
    (hΩo : IsOpen Ω) (hΩc : IsConnected Ω) (hΩne : Ωᶜ.Nonempty)
    (hΩ'o : IsOpen Ω') (hΩ'c : IsConnected Ω') (hΩ'ne : Ω'ᶜ.Nonempty)
    {f : E → E} (hmaps : MapsTo f Ω Ω')
    (hisom : ∀ x ∈ Ω, ∀ y ∈ Ω,
      quasihyperbolicDist Ω' (f x) (f y) = quasihyperbolicDist Ω x y) :
    ContDiffOn ℝ 1 f Ω ∧
      (∀ x ∈ Ω, ConformalAt f x) ∧
      (∀ x ∈ Ω, ∀ u v : E,
        ⟪fderiv ℝ f x u, fderiv ℝ f x v⟫ =
          (boundaryDist Ω' (f x) / boundaryDist Ω x) ^ 2 * ⟪u, v⟫) ∧
      (∀ x ∈ Ω, ∀ v : E,
        ‖fderiv ℝ f x v‖ = (boundaryDist Ω' (f x) / boundaryDist Ω x) * ‖v‖) := by
  have hpt : ∀ x ∈ Ω, DifferentiableAt ℝ f x ∧
      ∀ u v : E, ⟪fderiv ℝ f x u, fderiv ℝ f x v⟫ =
        (boundaryDist Ω' (f x) / boundaryDist Ω x) ^ 2 * ⟪u, v⟫ := fun x hx ↦ by
    obtain ⟨hd, hinn, -⟩ := blowup_fderiv_and_remainder hΩo hΩc hΩne hΩ'o hΩ'c hΩ'ne
      hmaps hisom hx
    exact ⟨hd, hinn⟩
  have hcont_fd : ContinuousOn (fderiv ℝ f) Ω := by
    intro x hx
    obtain ⟨r₀, C₀, hr₀, hC₀, _, hhold⟩ :=
      fderiv_holder_half_on_ball hΩo hΩc hΩne hΩ'o hΩ'c hΩ'ne hmaps hisom hx
    refine ContinuousAt.continuousWithinAt ?_
    rw [Metric.continuousAt_iff]
    intro ε hε
    set η := min r₀ ((ε / (2 * C₀)) ^ 2)
    have hη : 0 < η := lt_min hr₀ (by positivity)
    refine ⟨η, hη, fun y hy ↦ ?_⟩
    have hy_cl : y ∈ closedBall x r₀ :=
      mem_closedBall.mpr (hy.le.trans (min_le_left _ _))
    have hy_sq : ‖y - x‖ ≤ (ε / (2 * C₀)) ^ 2 := by
      simpa only [dist_eq_norm] using hy.le.trans (min_le_right _ _)
    have hsqrt_le : √‖y - x‖ ≤ ε / (2 * C₀) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ ε / (2 * C₀))]
      exact Real.sqrt_le_sqrt hy_sq
    rw [dist_eq_norm]
    calc ‖fderiv ℝ f y - fderiv ℝ f x‖
        ≤ C₀ * √‖y - x‖ := hhold x (mem_closedBall_self hr₀.le) y hy_cl
      _ ≤ C₀ * (ε / (2 * C₀)) := mul_le_mul_of_nonneg_left hsqrt_le hC₀.le
      _ = ε / 2 := by field_simp
      _ < ε := half_lt_self hε
  have hc1 : ContDiffOn ℝ 1 f Ω := by
    rw [show (1 : WithTop ℕ∞) = (0 : ℕ∞) + 1 from rfl, contDiffOn_succ_iff_fderiv_of_isOpen hΩo]
    exact ⟨fun x hx ↦ (hpt x hx).1.differentiableWithinAt, by simp, contDiffOn_zero.mpr hcont_fd⟩
  refine ⟨hc1, fun x hx ↦ ?_, fun x hx ↦ (hpt x hx).2, fun x hx v ↦ ?_⟩
  · have hδ : 0 < boundaryDist Ω x := boundaryDist_pos_of_isOpen hΩo hΩne hx
    have hδ' : 0 < boundaryDist Ω' (f x) := boundaryDist_pos_of_isOpen hΩ'o hΩ'ne (hmaps hx)
    exact conformalAt_iff'.mpr ⟨(boundaryDist Ω' (f x) / boundaryDist Ω x) ^ 2,
      sq_pos_of_pos (div_pos hδ' hδ), (hpt x hx).2⟩
  · have hδ : 0 < boundaryDist Ω x := boundaryDist_pos_of_isOpen hΩo hΩne hx
    have hδ' : 0 < boundaryDist Ω' (f x) := boundaryDist_pos_of_isOpen hΩ'o hΩ'ne (hmaps hx)
    have hlam : 0 < boundaryDist Ω' (f x) / boundaryDist Ω x := div_pos hδ' hδ
    have hsq : ‖fderiv ℝ f x v‖ ^ 2 =
        ((boundaryDist Ω' (f x) / boundaryDist Ω x) * ‖v‖) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, (hpt x hx).2 v v, mul_pow, real_inner_self_eq_norm_sq]
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq

end Stage1ConformalC1

/-! ### Stage 2: Quantitative orthogonal polarization and $C^{1,1}$ regularity -/

section Stage2ConformalC11

private lemma braid_quadratic_defect
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {g : E → E} {B : E → E →L[ℝ] E} {T : E →L[ℝ] E} {lam M₁ r₀ : ℝ}
    (hlam : 0 < lam) (hM₁ : 0 < M₁) (hr₀ : 0 < r₀) (hg0 : g 0 = 0)
    (hT_norm : ∀ ξ : E, ‖T ξ‖ = lam * ‖ξ‖)
    (hg_deriv : ∀ w ∈ closedBall (0 : E) (3 * r₀), HasFDerivAt g (B w) w)
    (hB0 : B 0 = 0)
    (hstrain : ∀ r : ℝ, 0 < r → r ≤ r₀ → ∀ w ∈ closedBall (0 : E) (3 * r), ∀ ξ : E,
      |⟪B w ξ, T ξ⟫| ≤ M₁ * r * ‖ξ‖ ^ 2) :
    ∀ h : E, ‖h‖ ≤ r₀ → ‖g h‖ ≤ (144 * M₁ / lam) * ‖h‖ ^ 2 := by
  have hT_inj : Function.Injective (T : E →ₗ[ℝ] E) := by
    intro u v huv
    have huv0 : T (u - v) = 0 := by
      rw [map_sub]
      exact sub_eq_zero.mpr huv
    have h0 : ‖T (u - v)‖ = 0 := by rw [huv0, norm_zero]
    rw [hT_norm] at h0
    exact sub_eq_zero.mp (norm_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hlam.ne'))
  have hT_surj : Function.Surjective T := LinearMap.surjective_of_injective hT_inj
  have hseg : ∀ r : ℝ, 0 < r → r ≤ r₀ →
      ∀ p ∈ closedBall (0 : E) (3 * r), ∀ q ∈ closedBall (0 : E) (3 * r),
        |⟪g q - g p, T (q - p)⟫| ≤ M₁ * r * ‖q - p‖ ^ 2 := by
    intro r hr hr_le p hp q hq
    let φ : ℝ → ℝ := fun t ↦ ⟪T (q - p), g ((1 - t) • p + t • q)⟫
    have hseg_mem : ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • p + t • q ∈ closedBall (0 : E) (3 * r) :=
      fun t ht ↦ convex_closedBall (0 : E) (3 * r) hp hq (sub_nonneg.mpr ht.2) ht.1 (by ring)
    have hseg_r₀ : ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • p + t • q ∈ closedBall (0 : E) (3 * r₀) :=
      fun t ht ↦ closedBall_subset_closedBall (by linarith) (hseg_mem t ht)
    have hφ_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt φ ⟪T (q - p), B ((1 - t) • p + t • q) (q - p)⟫ (Icc 0 1) t := by
      intro t ht
      have hlin : HasDerivAt (fun s : ℝ ↦ (1 - s) • p + s • q) (q - p) t := by
        have h1 := ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).smul_const p
        have h2 := (hasDerivAt_id t).smul_const q
        exact (h1.add h2).congr_deriv (by simp [sub_eq_add_neg, add_comm])
      have hg_at := (hg_deriv _ (hseg_r₀ t ht)).comp_hasDerivAt t hlin
      exact ((innerSL ℝ (T (q - p))).hasFDerivAt.comp_hasDerivAt t hg_at).hasDerivWithinAt
    have hφ_bd : ∀ t ∈ Icc (0 : ℝ) 1,
        ‖⟪T (q - p), B ((1 - t) • p + t • q) (q - p)⟫‖ ≤ M₁ * r * ‖q - p‖ ^ 2 := by
      intro t ht
      rw [Real.norm_eq_abs, real_inner_comm]
      exact hstrain r hr hr_le _ (hseg_mem t ht) (q - p)
    have hmvi := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      hφ_deriv hφ_bd (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    have hφ01 : φ 1 - φ 0 = ⟪g q - g p, T (q - p)⟫ := by
      dsimp only [φ]
      simp only [sub_self, zero_smul, one_smul, zero_add, sub_zero, add_zero]
      rw [← inner_sub_right, real_inner_comm]
    rw [hφ01, Real.norm_eq_abs] at hmvi
    simpa using hmvi
  have hadd_err : ∀ r : ℝ, 0 < r → r ≤ r₀ →
      ∀ u ∈ closedBall (0 : E) r, ∀ w ∈ closedBall (0 : E) r,
        ‖g (u + w) - g u - g w‖ ≤ (72 * M₁ / lam) * r ^ 2 := by
    intro r hr hr_le u hu w hw
    let E_fn : E → E → E → ℝ := fun z a b ↦
      ⟪g (z + a) - g z, T b⟫ + ⟪g (z + b) - g z, T a⟫
    have hE_bd : ∀ z a b : E, ‖z‖ ≤ r → ‖a‖ ≤ 2 * r → ‖b‖ ≤ 2 * r →
        |E_fn z a b| ≤ 24 * M₁ * r ^ 3 := by
      intro z a b hz ha hb
      have hz_mem : z ∈ closedBall (0 : E) (3 * r) := mem_closedBall_zero_iff.mpr (by linarith)
      have hza_mem : z + a ∈ closedBall (0 : E) (3 * r) :=
        mem_closedBall_zero_iff.mpr ((norm_add_le z a).trans (by linarith))
      have hzb_mem : z + b ∈ closedBall (0 : E) (3 * r) :=
        mem_closedBall_zero_iff.mpr ((norm_add_le z b).trans (by linarith))
      have hpol : E_fn z a b =
          ⟪g (z + a) - g z, T a⟫ + ⟪g (z + b) - g z, T b⟫ -
            ⟪g (z + a) - g (z + b), T (a - b)⟫ := by
        dsimp only [E_fn]
        have h4 : g (z + a) - g (z + b) = (g (z + a) - g z) - (g (z + b) - g z) := by abel
        rw [h4, map_sub]
        simp only [inner_sub_left, inner_sub_right]
        ring
      have hb1 := hseg r hr hr_le z hz_mem (z + a) hza_mem
      have hb2 := hseg r hr hr_le z hz_mem (z + b) hzb_mem
      have hb3 := hseg r hr hr_le (z + b) hzb_mem (z + a) hza_mem
      rw [add_sub_cancel_left] at hb1 hb2
      have hsub_ab : (z + a) - (z + b) = a - b := by abel
      rw [hsub_ab] at hb3
      have ha2 : ‖a‖ ^ 2 ≤ 4 * r ^ 2 := by
        nlinarith [pow_le_pow_left₀ (norm_nonneg a) ha 2]
      have hb2' : ‖b‖ ^ 2 ≤ 4 * r ^ 2 := by
        nlinarith [pow_le_pow_left₀ (norm_nonneg b) hb 2]
      have hab2 : ‖a - b‖ ^ 2 ≤ 16 * r ^ 2 := by
        have hab : ‖a - b‖ ≤ 4 * r := (norm_sub_le a b).trans (by linarith)
        nlinarith [pow_le_pow_left₀ (norm_nonneg (a - b)) hab 2]
      rw [hpol]
      have htri : |⟪g (z + a) - g z, T a⟫ + ⟪g (z + b) - g z, T b⟫ -
          ⟪g (z + a) - g (z + b), T (a - b)⟫| ≤
          |⟪g (z + a) - g z, T a⟫| + |⟪g (z + b) - g z, T b⟫| +
            |⟪g (z + a) - g (z + b), T (a - b)⟫| :=
        (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      have hM₁r : 0 ≤ M₁ * r := by positivity
      have hc1 := mul_le_mul_of_nonneg_left ha2 hM₁r
      have hc2 := mul_le_mul_of_nonneg_left hb2' hM₁r
      have hc3 := mul_le_mul_of_nonneg_left hab2 hM₁r
      linarith
    set Δ := g (u + w) - g u - g w
    rcases eq_or_ne Δ 0 with hΔ0 | hΔ0
    · rw [hΔ0, norm_zero]
      positivity
    obtain ⟨v₀, hv₀⟩ := hT_surj Δ
    have hv₀_ne : v₀ ≠ 0 := by
      intro h0
      apply hΔ0
      rw [← hv₀, h0, map_zero]
    have hΔ_norm : ‖Δ‖ = lam * ‖v₀‖ := by rw [← hv₀, hT_norm]
    have hv₀_pos : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀_ne
    set v := (r / ‖v₀‖) • v₀
    have hv_norm : ‖v‖ = r := by
      dsimp only [v]
      rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hv₀_pos.ne']
    have hu_n : ‖u‖ ≤ r := mem_closedBall_zero_iff.mp hu
    have hw_n : ‖w‖ ≤ r := mem_closedBall_zero_iff.mp hw
    have hbraid : -⟪Δ, T v⟫ = E_fn 0 (u + v) w - E_fn 0 u w - E_fn u v w := by
      dsimp only [E_fn, Δ]
      simp only [zero_add, hg0, sub_zero, map_add, inner_add_right, inner_sub_left]
      ring
    have he1 := hE_bd 0 (u + v) w (by simp [hr.le])
      ((norm_add_le u v).trans (by linarith)) (by linarith)
    have he2 := hE_bd 0 u w (by simp [hr.le]) (by linarith) (by linarith)
    have he3 := hE_bd u v w hu_n (by linarith) (by linarith)
    have habs_inner : |⟪Δ, T v⟫| ≤ 72 * M₁ * r ^ 3 := by
      rw [← abs_neg, hbraid]
      have htri : |E_fn 0 (u + v) w - E_fn 0 u w - E_fn u v w| ≤
          |E_fn 0 (u + v) w| + |E_fn 0 u w| + |E_fn u v w| := by
        refine (abs_sub _ _).trans ?_
        gcongr
        exact abs_sub _ _
      linarith
    have hTv : T v = (r * lam / ‖Δ‖) • Δ := by
      dsimp only [v]
      rw [map_smul, hv₀, hΔ_norm]
      congr 1
      field_simp
    have hinner_val : ⟪Δ, T v⟫ = r * lam * ‖Δ‖ := by
      rw [hTv, real_inner_smul_right, real_inner_self_eq_norm_sq]
      have hΔ_ne : ‖Δ‖ ≠ 0 := norm_ne_zero_iff.mpr hΔ0
      field_simp
    have hle_prod : r * lam * ‖Δ‖ ≤ 72 * M₁ * r ^ 3 := by
      rw [← hinner_val]
      exact (le_abs_self _).trans habs_inner
    have hrlam_pos : 0 < r * lam := mul_pos hr hlam
    have hle_div : ‖Δ‖ ≤ (72 * M₁ / lam) * r ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlam]
      have : r * (‖Δ‖ * lam) ≤ r * (72 * M₁ * r ^ 2) := by linarith
      exact le_of_mul_le_mul_left this hr
    exact hle_div
  intro h hh
  rcases eq_or_ne h 0 with rfl | hh0
  · simp [hg0]
  have hh_pos : 0 < ‖h‖ := norm_pos_iff.mpr hh0
  let seq : ℕ → E := fun k ↦ (2 : ℝ) ^ k • g (((2 : ℝ) ^ k)⁻¹ • h)
  have hseq0 : seq 0 = g h := by simp [seq]
  have hseq_step : ∀ k : ℕ, dist (seq k) (seq (k + 1)) ≤
      ((72 * M₁ / lam) * ‖h‖ ^ 2) * (2⁻¹ : ℝ) ^ k := fun k ↦ by
    set rk := ((2 : ℝ) ^ k)⁻¹ * ‖h‖
    have hrk_pos : 0 < rk := by positivity
    have hrk_le : rk ≤ r₀ := by
      dsimp only [rk]
      have h1 : ((2 : ℝ) ^ k)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
      nlinarith
    set uk := ((2 : ℝ) ^ (k + 1))⁻¹ • h
    have huk_mem : uk ∈ closedBall (0 : E) rk := by
      rw [mem_closedBall_zero_iff]
      dsimp only [uk, rk]
      rw [norm_smul, Real.norm_of_nonneg (by positivity), pow_succ, mul_inv]
      have : ((2 : ℝ) ^ k)⁻¹ * 2⁻¹ * ‖h‖ = (((2 : ℝ) ^ k)⁻¹ * ‖h‖) / 2 := by ring
      linarith
    have h2uk : uk + uk = ((2 : ℝ) ^ k)⁻¹ • h := by
      dsimp only [uk]
      rw [pow_succ, mul_inv]
      module
    have hdiff_seq : seq k - seq (k + 1) = (2 : ℝ) ^ k • (g (uk + uk) - g uk - g uk) := by
      change (2 : ℝ) ^ k • g (((2 : ℝ) ^ k)⁻¹ • h) - (2 : ℝ) ^ (k + 1) • g uk =
        (2 : ℝ) ^ k • (g (uk + uk) - g uk - g uk)
      rw [← h2uk, pow_succ, mul_smul, two_smul, ← smul_sub, ← sub_sub]
    rw [dist_eq_norm, hdiff_seq, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hbd := hadd_err rk hrk_pos hrk_le uk huk_mem uk huk_mem
    refine (mul_le_mul_of_nonneg_left hbd (by positivity)).trans_eq ?_
    dsimp only [rk]
    have h2k : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero k two_ne_zero
    rw [inv_pow]
    field_simp
  have hseq_lim : Tendsto seq atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hg_at0 : HasFDerivAt g (0 : E →L[ℝ] E) 0 := by
      rw [← hB0]
      exact hg_deriv 0 (mem_closedBall_self (by positivity))
    have ho := (hasFDerivAt_iff_isLittleO_nhds_zero.mp hg_at0).def
      (div_pos hε (mul_pos two_pos hh_pos))
    obtain ⟨δ_o, hδ_o, hball_o⟩ := Metric.eventually_nhds_iff_ball.mp ho
    have hpow0 : Tendsto (fun k : ℕ ↦ ((2 : ℝ) ^ k)⁻¹ * ‖h‖) atTop (𝓝 0) := by
      have hp := (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by positivity : (0 : ℝ) ≤ 2⁻¹) (by norm_num)).mul_const ‖h‖
      simpa only [inv_pow, zero_mul] using hp
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hpow0 δ_o hδ_o
    refine ⟨N, fun k hk ↦ ?_⟩
    set wk := ((2 : ℝ) ^ k)⁻¹ • h
    have hwk_norm : ‖wk‖ = ((2 : ℝ) ^ k)⁻¹ * ‖h‖ := by
      dsimp only [wk]
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have hwk_ball : wk ∈ ball (0 : E) δ_o := by
      rw [mem_ball_zero_iff, hwk_norm]
      simpa [Real.dist_eq, abs_of_nonneg (by positivity : 0 ≤ ((2 : ℝ) ^ k)⁻¹ * ‖h‖)]
        using hN k hk
    have hbd_wk := hball_o wk hwk_ball
    simp only [zero_add, hg0, sub_zero, zero_apply] at hbd_wk
    rw [dist_zero_right]
    dsimp only [seq]
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have h2k_pos : 0 < (2 : ℝ) ^ k := by positivity
    calc (2 : ℝ) ^ k * ‖g wk‖
        ≤ (2 : ℝ) ^ k * ((ε / (2 * ‖h‖)) * ‖wk‖) :=
          mul_le_mul_of_nonneg_left hbd_wk h2k_pos.le
      _ = ε / 2 := by
          rw [hwk_norm]
          have h2k_ne : (2 : ℝ) ^ k ≠ 0 := h2k_pos.ne'
          have hh_ne : ‖h‖ ≠ 0 := hh_pos.ne'
          field_simp
      _ < ε := half_lt_self hε
  have hdist0 := dist_le_of_le_geometric_of_tendsto₀ (2⁻¹ : ℝ)
    ((72 * M₁ / lam) * ‖h‖ ^ 2) (by norm_num) hseq_step hseq_lim
  rw [hseq0, dist_zero_right] at hdist0
  refine hdist0.trans_eq ?_
  ring

/-- **$C^{1,1}$ regularity of quasihyperbolic isometric maps**: let $E$ be a finite-dimensional
real inner product space, let $\Omega, \Omega' \subsetneq E$ be open connected proper subsets, and
let $f : E \to E$ map $\Omega$ into $\Omega'$ while preserving `Metric.quasihyperbolicDist`. Then
the Fréchet derivative `fderiv ℝ f` is locally Lipschitz on $\Omega$
(`LocallyLipschitzOn Ω (fderiv ℝ f)`). -/
theorem locallyLipschitzOn_fderiv_of_quasihyperbolicIsometry
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {Ω Ω' : Set E}
    (hΩo : IsOpen Ω) (hΩc : IsConnected Ω) (hΩne : Ωᶜ.Nonempty)
    (hΩ'o : IsOpen Ω') (hΩ'c : IsConnected Ω') (hΩ'ne : Ω'ᶜ.Nonempty)
    {f : E → E} (hmaps : MapsTo f Ω Ω')
    (hisom : ∀ x ∈ Ω, ∀ y ∈ Ω,
      quasihyperbolicDist Ω' (f x) (f y) = quasihyperbolicDist Ω x y) :
    LocallyLipschitzOn Ω (fderiv ℝ f) := by
  obtain ⟨hf_c1, -, hf_inner, hf_norm⟩ :=
    contDiffOn_one_and_conformalAt_of_quasihyperbolicIsometry
      hΩo hΩc hΩne hΩ'o hΩ'c hΩ'ne hmaps hisom
  intro x₀ hx₀
  obtain ⟨r₀, C₀, hr₀, hC₀, hsub₀, hhold⟩ :=
    fderiv_holder_half_on_ball hΩo hΩc hΩne hΩ'o hΩ'c hΩ'ne hmaps hisom hx₀
  set δ₀ := boundaryDist Ω x₀
  have hδ₀ : 0 < δ₀ := boundaryDist_pos_of_isOpen hΩo hΩne hx₀
  set δ'₀ := boundaryDist Ω' (f x₀)
  have hδ'₀ : 0 < δ'₀ := boundaryDist_pos_of_isOpen hΩ'o hΩ'ne (hmaps hx₀)
  -- Shrink radius so both `boundaryDist Ω` and `boundaryDist Ω' ∘ f` stay strictly positive and
  -- uniformly bounded on `closedBall x₀ R`.
  set R := min r₀ (min (δ₀ / 16) (δ'₀ / (8 * (δ'₀ / δ₀ + 1))))
  have hR : 0 < R := lt_min hr₀ (lt_min (by positivity) (by positivity))
  have hR_r₀ : R ≤ r₀ := min_le_left _ _
  have hR_δ₀ : R ≤ δ₀ / 16 := (min_le_right _ _).trans (min_le_left _ _)
  have hR_δ'₀ : R ≤ δ'₀ / (8 * (δ'₀ / δ₀ + 1)) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hsubR : closedBall x₀ R ⊆ Ω :=
    (closedBall_subset_closedBall hR_r₀).trans hsub₀
  have hf_lip_R : ∀ y ∈ closedBall x₀ R, ∀ z ∈ closedBall x₀ R,
      ‖f y - f z‖ ≤ 2 * (δ'₀ / δ₀) * ‖y - z‖ := by
    intro y hy z hz
    have hy16 : y ∈ closedBall x₀ (δ₀ / 16) := closedBall_subset_closedBall hR_δ₀ hy
    have hz16 : z ∈ closedBall x₀ (δ₀ / 16) := closedBall_subset_closedBall hR_δ₀ hz
    obtain ⟨-, -, -, hup⟩ := uniform_ball_distortion hΩo hΩc hΩne hΩ'o hΩ'c hΩ'ne
      hmaps hisom hx₀ (by positivity) le_rfl hy16 hz16
    refine hup.trans ?_
    have h13 : 1 + 13 * (δ₀ / 16) / δ₀ ≤ 2 := by
      have hne : δ₀ ≠ 0 := hδ₀.ne'
      field_simp
      norm_num
    gcongr
  have hbd_bounds : ∀ y ∈ closedBall x₀ R,
      δ₀ / 2 ≤ boundaryDist Ω y ∧ boundaryDist Ω y ≤ 2 * δ₀ ∧
      δ'₀ / 2 ≤ boundaryDist Ω' (f y) ∧ boundaryDist Ω' (f y) ≤ 2 * δ'₀ := fun y hy ↦ by
    have hy_dist : dist y x₀ ≤ R := mem_closedBall.mp hy
    have h1 : |boundaryDist Ω y - δ₀| ≤ R := (abs_boundaryDist_sub_le Ω y x₀).trans hy_dist
    have hfy_dist : dist (f y) (f x₀) ≤ δ'₀ / 2 := by
      have hlip := hf_lip_R y hy x₀ (mem_closedBall_self hR.le)
      simp only [← dist_eq_norm] at hlip
      have hR_mul : 2 * (δ'₀ / δ₀) * R ≤ δ'₀ / 2 := by
        have hpos_den : 0 < 8 * (δ'₀ / δ₀ + 1) := by positivity
        have hmul := (le_div_iff₀ hpos_den).mp hR_δ'₀
        nlinarith [div_pos hδ'₀ hδ₀]
      exact hlip.trans ((mul_le_mul_of_nonneg_left hy_dist (by positivity)).trans hR_mul)
    have h2 : |boundaryDist Ω' (f y) - δ'₀| ≤ δ'₀ / 2 :=
      (abs_boundaryDist_sub_le Ω' (f y) (f x₀)).trans hfy_dist
    have habs1 := abs_le.mp h1
    have habs2 := abs_le.mp h2
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  set lam : E → ℝ := fun y ↦ boundaryDist Ω' (f y) / boundaryDist Ω y
  set m_lam := (δ'₀ / 2) / (2 * δ₀)
  set M_lam := (2 * δ'₀) / (δ₀ / 2)
  have hm_lam : 0 < m_lam := by positivity
  have hM_lam : 0 < M_lam := by positivity
  have hlam_bounds : ∀ y ∈ closedBall x₀ R, m_lam ≤ lam y ∧ lam y ≤ M_lam := fun y hy ↦ by
    obtain ⟨h1, h2, h3, h4⟩ := hbd_bounds y hy
    exact ⟨div_le_div₀ (by linarith) h3 (by linarith) h2,
      div_le_div₀ (by positivity) h4 (by positivity) h1⟩
  set L_lam := (2 * (δ'₀ / δ₀) * (2 * δ₀) + 2 * δ'₀) / ((δ₀ / 2) ^ 2)
  have hL_lam : 0 < L_lam := by positivity
  have hlam_lip : ∀ y ∈ closedBall x₀ R, ∀ z ∈ closedBall x₀ R,
      |lam y - lam z| ≤ L_lam * ‖y - z‖ := by
    intro y hy z hz
    obtain ⟨hy1, -, -, -⟩ := hbd_bounds y hy
    obtain ⟨hz1, hz2, -, hz4⟩ := hbd_bounds z hz
    have hδy_pos : 0 < boundaryDist Ω y := by linarith
    have hδz_pos : 0 < boundaryDist Ω z := by linarith
    have hsub_div : lam y - lam z =
        ((boundaryDist Ω' (f y) - boundaryDist Ω' (f z)) * boundaryDist Ω z +
          boundaryDist Ω' (f z) * (boundaryDist Ω z - boundaryDist Ω y)) /
          (boundaryDist Ω y * boundaryDist Ω z) := by
      dsimp only [lam]
      have hy_ne := hδy_pos.ne'
      have hz_ne := hδz_pos.ne'
      field_simp
      ring
    rw [hsub_div, abs_div, abs_of_pos (mul_pos hδy_pos hδz_pos)]
    have hnum1 : |boundaryDist Ω' (f y) - boundaryDist Ω' (f z)| ≤
        2 * (δ'₀ / δ₀) * ‖y - z‖ := by
      refine (abs_boundaryDist_sub_le Ω' (f y) (f z)).trans ?_
      rw [dist_eq_norm]
      exact hf_lip_R y hy z hz
    have hnum2 : |boundaryDist Ω z - boundaryDist Ω y| ≤ ‖y - z‖ := by
      simpa [dist_comm, dist_eq_norm] using abs_boundaryDist_sub_le Ω z y
    have hnum_all :
        |(boundaryDist Ω' (f y) - boundaryDist Ω' (f z)) * boundaryDist Ω z +
          boundaryDist Ω' (f z) * (boundaryDist Ω z - boundaryDist Ω y)| ≤
          (2 * (δ'₀ / δ₀) * (2 * δ₀) + 2 * δ'₀) * ‖y - z‖ := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos hδz_pos,
        abs_of_nonneg (boundaryDist_nonneg Ω' (f z))]
      have h_a : |boundaryDist Ω' (f y) - boundaryDist Ω' (f z)| * boundaryDist Ω z ≤
          (2 * (δ'₀ / δ₀) * ‖y - z‖) * (2 * δ₀) :=
        mul_le_mul hnum1 hz2 hδz_pos.le (by positivity)
      have h_b : boundaryDist Ω' (f z) * |boundaryDist Ω z - boundaryDist Ω y| ≤
          (2 * δ'₀) * ‖y - z‖ :=
        mul_le_mul hz4 hnum2 (abs_nonneg _) (by positivity)
      linarith
    have hden_ge : (δ₀ / 2) ^ 2 ≤ boundaryDist Ω y * boundaryDist Ω z := by
      rw [sq]
      exact mul_le_mul hy1 hz1 (by positivity) hδy_pos.le
    calc |(boundaryDist Ω' (f y) - boundaryDist Ω' (f z)) * boundaryDist Ω z +
            boundaryDist Ω' (f z) * (boundaryDist Ω z - boundaryDist Ω y)| /
            (boundaryDist Ω y * boundaryDist Ω z)
        ≤ ((2 * (δ'₀ / δ₀) * (2 * δ₀) + 2 * δ'₀) * ‖y - z‖) / ((δ₀ / 2) ^ 2) :=
          div_le_div₀ (by positivity) hnum_all (by positivity) hden_ge
      _ = L_lam * ‖y - z‖ := by dsimp only [L_lam]; ring
  set M₁ := (6 * M_lam * L_lam + 3 * C₀ ^ 2) / 2
  have hM₁ : 0 < M₁ := by positivity
  set C₂ := 144 * M₁ / m_lam
  have hC₂ : 0 < C₂ := by positivity
  have hquad_pt : ∀ x ∈ closedBall x₀ (R / 2), ∀ h : E, ‖h‖ ≤ R / 6 →
      ‖f (x + h) - f x - fderiv ℝ f x h‖ ≤ C₂ * ‖h‖ ^ 2 := by
    intro x hx h hh
    let g : E → E := fun w ↦ f (x + w) - f x - fderiv ℝ f x w
    let B : E → E →L[ℝ] E := fun w ↦ fderiv ℝ f (x + w) - fderiv ℝ f x
    have hmem_xw : ∀ w ∈ closedBall (0 : E) (3 * (R / 6)), x + w ∈ closedBall x₀ R := by
      intro w hw
      rw [mem_closedBall_zero_iff] at hw
      rw [mem_closedBall, dist_eq_norm]
      have hx' : ‖x - x₀‖ ≤ R / 2 := by simpa [dist_eq_norm] using mem_closedBall.mp hx
      calc ‖x + w - x₀‖ = ‖(x - x₀) + w‖ := by congr 1; abel
        _ ≤ ‖x - x₀‖ + ‖w‖ := norm_add_le _ _
        _ ≤ R / 2 + 3 * (R / 6) := add_le_add hx' hw
        _ = R := by ring
    have hg_deriv : ∀ w ∈ closedBall (0 : E) (3 * (R / 6)), HasFDerivAt g (B w) w := by
      intro w hw
      have hxwΩ : x + w ∈ Ω := hsubR (hmem_xw w hw)
      have hf_at : HasFDerivAt f (fderiv ℝ f (x + w)) (x + w) :=
        ((hf_c1.differentiableOn one_ne_zero).differentiableAt (hΩo.mem_nhds hxwΩ)).hasFDerivAt
      have hshift : HasFDerivAt (fun u : E ↦ f (x + u)) (fderiv ℝ f (x + w)) w :=
        hf_at.comp w ((hasFDerivAt_id w).const_add x)
      exact (hshift.sub_const (f x)).sub (fderiv ℝ f x).hasFDerivAt
    have hstrain : ∀ r : ℝ, 0 < r → r ≤ R / 6 → ∀ w ∈ closedBall (0 : E) (3 * r), ∀ ξ : E,
        |⟪B w ξ, fderiv ℝ f x ξ⟫| ≤ M₁ * r * ‖ξ‖ ^ 2 := by
      intro r hr hr_le w hw ξ
      have hw_r₀ : w ∈ closedBall (0 : E) (3 * (R / 6)) :=
        closedBall_subset_closedBall (by linarith) hw
      have hxR : x ∈ closedBall x₀ R :=
        closedBall_subset_closedBall (by linarith) hx
      have hxwR : x + w ∈ closedBall x₀ R := hmem_xw w hw_r₀
      have hw_norm : ‖w‖ ≤ 3 * r := mem_closedBall_zero_iff.mp hw
      have hident : 2 * ⟪B w ξ, fderiv ℝ f x ξ⟫ =
          (lam (x + w) ^ 2 - lam x ^ 2) * ‖ξ‖ ^ 2 - ‖B w ξ‖ ^ 2 := by
        have hsum_f : fderiv ℝ f (x + w) ξ = fderiv ℝ f x ξ + B w ξ := by simp [B]
        have hn1 : ‖fderiv ℝ f (x + w) ξ‖ ^ 2 = lam (x + w) ^ 2 * ‖ξ‖ ^ 2 := by
          rw [hf_norm (x + w) (hsubR hxwR) ξ, mul_pow]
        have hn2 : ‖fderiv ℝ f x ξ‖ ^ 2 = lam x ^ 2 * ‖ξ‖ ^ 2 := by
          rw [hf_norm x (hsubR hxR) ξ, mul_pow]
        rw [hsum_f, norm_add_sq_real, hn2, real_inner_comm (B w ξ)] at hn1
        linarith
      have hlam_sq : |lam (x + w) ^ 2 - lam x ^ 2| ≤ 6 * M_lam * L_lam * r := by
        have hfact : lam (x + w) ^ 2 - lam x ^ 2 =
            (lam (x + w) + lam x) * (lam (x + w) - lam x) := by ring
        rw [hfact, abs_mul]
        have hsum_le : |lam (x + w) + lam x| ≤ 2 * M_lam := by
          have h1 := hlam_bounds (x + w) hxwR
          have h2 := hlam_bounds x hxR
          rw [abs_of_nonneg (by linarith [hm_lam])]
          linarith
        have hdiff_le : |lam (x + w) - lam x| ≤ 3 * L_lam * r := by
          have hl := hlam_lip (x + w) hxwR x hxR
          rw [add_sub_cancel_left] at hl
          exact hl.trans (by nlinarith)
        calc |lam (x + w) + lam x| * |lam (x + w) - lam x|
            ≤ (2 * M_lam) * (3 * L_lam * r) :=
              mul_le_mul hsum_le hdiff_le (abs_nonneg _) (by positivity)
          _ = 6 * M_lam * L_lam * r := by ring
      have hBw_sq : ‖B w ξ‖ ^ 2 ≤ 3 * C₀ ^ 2 * r * ‖ξ‖ ^ 2 := by
        have hBw_op : ‖B w‖ ≤ C₀ * √‖w‖ := by
          simpa only [B, add_sub_cancel_left] using
            hhold x (closedBall_subset_closedBall hR_r₀ hxR)
              (x + w) (closedBall_subset_closedBall hR_r₀ hxwR)
        have hBw_ξ : ‖B w ξ‖ ≤ C₀ * √‖w‖ * ‖ξ‖ :=
          (ContinuousLinearMap.le_opNorm (B w) ξ).trans
            (mul_le_mul_of_nonneg_right hBw_op (norm_nonneg ξ))
        calc ‖B w ξ‖ ^ 2 ≤ (C₀ * √‖w‖ * ‖ξ‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hBw_ξ 2
          _ = C₀ ^ 2 * ‖w‖ * ‖ξ‖ ^ 2 := by
              rw [mul_pow, mul_pow, Real.sq_sqrt (norm_nonneg w)]
          _ ≤ 3 * C₀ ^ 2 * r * ‖ξ‖ ^ 2 :=
              mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg ‖ξ‖)
      have h2abs : 2 * |⟪B w ξ, fderiv ℝ f x ξ⟫| ≤
          (6 * M_lam * L_lam + 3 * C₀ ^ 2) * r * ‖ξ‖ ^ 2 := by
        have habs_eq : |2 * ⟪B w ξ, fderiv ℝ f x ξ⟫| = 2 * |⟪B w ξ, fderiv ℝ f x ξ⟫| := by
          rw [abs_mul, abs_of_pos two_pos]
        rw [← habs_eq, hident]
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_of_nonneg (sq_nonneg ‖ξ‖), abs_of_nonneg (sq_nonneg ‖B w ξ‖)]
        nlinarith [sq_nonneg ‖ξ‖]
      dsimp only [M₁]
      linarith
    have hxR : x ∈ closedBall x₀ R := closedBall_subset_closedBall (by linarith) hx
    have hlam_x_ge : m_lam ≤ lam x := (hlam_bounds x hxR).1
    have hlam_x_pos : 0 < lam x := hm_lam.trans_le hlam_x_ge
    have hbd_lam := braid_quadratic_defect hlam_x_pos hM₁ (by positivity : 0 < R / 6)
      (by simp [g]) (fun ξ ↦ hf_norm x (hsubR hxR) ξ) hg_deriv (by simp [B]) hstrain h hh
    exact hbd_lam.trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (by positivity) hm_lam hlam_x_ge) (sq_nonneg ‖h‖))
  set r_lip := R / 24
  have hr_lip : 0 < r_lip := by positivity
  set K_fd : ℝ≥0 := ⟨12 * C₂, by positivity⟩
  refine ⟨K_fd, closedBall x₀ r_lip,
    nhdsWithin_le_nhds (closedBall_mem_nhds x₀ hr_lip), ?_⟩
  refine LipschitzOnWith.of_dist_le_mul fun y hy z hz ↦ ?_
  rcases eq_or_ne y z with rfl | hyz
  · simp
  have hy_half : y ∈ closedBall x₀ (R / 2) :=
    closedBall_subset_closedBall (by dsimp [r_lip]; linarith) hy
  have hz_half : z ∈ closedBall x₀ (R / 2) :=
    closedBall_subset_closedBall (by dsimp [r_lip]; linarith) hz
  have hyz_le : 2 * ‖y - z‖ ≤ R / 6 := by
    have h1 : ‖y - z‖ ≤ 2 * r_lip := by
      rw [← dist_eq_norm]
      linarith [dist_triangle y x₀ z, dist_comm x₀ z, mem_closedBall.mp hy, mem_closedBall.mp hz]
    dsimp only [r_lip] at h1
    linarith
  have hop := opNorm_fderiv_sub_le_of_remainder
    (p := fun t ↦ C₂ * t) (fun t ht ↦ mul_nonneg hC₂.le ht)
    (fun t₁ t₂ _ h12 ↦ mul_le_mul_of_nonneg_left h12 hC₂.le)
    (fun w hw ↦ by linarith [hquad_pt z hz_half w (hw.trans hyz_le),
      show C₂ * ‖w‖ ^ 2 = ‖w‖ * (C₂ * ‖w‖) by ring])
    (fun v hv ↦ by
      have hv' : ‖v‖ ≤ 2 * ‖y - z‖ := by linarith [norm_nonneg (y - z)]
      linarith [hquad_pt y hy_half v (hv'.trans hyz_le),
        show C₂ * ‖v‖ ^ 2 = ‖v‖ * (C₂ * ‖v‖) by ring])
    hyz rfl
  rw [show (K_fd : ℝ) = 12 * C₂ from rfl, dist_eq_norm, dist_eq_norm]
  exact hop.trans_eq (by ring)

end Stage2ConformalC11

end

end PaperLib.Metric
