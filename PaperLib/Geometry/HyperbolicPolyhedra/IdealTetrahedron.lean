module

public import PaperLib.Analysis.SpecialFunctions.ComplexDilogarithm
public import PaperLib.Geometry.HyperbolicPolyhedra.PrismVolume
public import TauCeti.Topology.Compactification.OnePoint.CrossRatio.Basic
public import TauCeti.Topology.Compactification.OnePoint.CrossRatio.Scalar
public import TauCeti.Topology.Compactification.OnePoint.UnitCircleInversion

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Integrability.Log
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Ideal Hyperbolic Tetrahedra, Anharmonic Symmetries, and Milnor's Angle-Sum Formula

Analytic theory of the Lobachevsky function $\Lambda(\theta)$, sixfold anharmonic $S_3$ symmetries
and Milnor's angle-sum formula for the Bloch–Wigner dilogarithm $D(z)$, Gieseking's constant
$V_0 = 3\,\Lambda(\pi / 3) = 2\,\Lambda(\pi / 6)$, cyclic cross-ratio parameters $z' = (1-z)^{-1}$
and $z'' = 1 - z^{-1}$ ($z z' z'' = -1$), upper-half-plane positivity and unique maximization of
ideal tetrahedron volume at the regular ideal tetrahedron $e^{i\pi/3}$, and oriented volume
`HyperbolicSurface.idealTetraVolume` on `OnePoint ℂ` with $\mathrm{PGL}(2, \mathbb{C})$ /
$\mathrm{PSL}(2, \mathbb{C})$ invariance, inversion/conjugation reversal, and $S_4$ symmetry,
all proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `HyperbolicSurface.blochWignerOnePoint`: continuous extension of `TauCeti.Polylog.blochWigner`
  to `OnePoint ℂ`, vanishing at `∞`.
* `HyperbolicSurface.idealTetraVolume`: oriented hyperbolic volume of an ideal hyperbolic
  tetrahedron with ideal vertices on `OnePoint ℂ`.
* `PaperLib.Geometry.HyperbolicPolyhedra.giesekingConstant`: Gieseking's constant
  $3\,\Lambda(\pi / 3)$, the volume of the regular ideal hyperbolic tetrahedron.
* `PaperLib.Geometry.HyperbolicPolyhedra.idealTetraAngleVolume`: Milnor angle-sum hyperbolic
  volume $\Lambda(\arg z) + \Lambda(\arg(1 - z^{-1})) + \Lambda(\arg((1 - z)^{-1}))$.
* `PaperLib.Geometry.HyperbolicPolyhedra.crossRatioPrime`,
  `PaperLib.Geometry.HyperbolicPolyhedra.crossRatioDoublePrime`: cyclic anharmonic cross-ratio
  parameters $z' = (1 - z)^{-1}$ and $z'' = 1 - z^{-1}$.

## Main results

* `HyperbolicSurface.continuous_lobachevsky`, `HyperbolicSurface.blochWigner_exp_two_mul_I`,
  `HyperbolicSurface.lobachevsky_pi_div_two`, `HyperbolicSurface.lobachevsky_pi`,
  `HyperbolicSurface.lobachevsky_periodic`, `HyperbolicSurface.lobachevsky_pi_sub`,
  `HyperbolicSurface.lobachevsky_two_mul`, `HyperbolicSurface.strictConcaveOn_lobachevsky`,
  `HyperbolicSurface.lobachevsky_pos_of_mem_Ioo`, `HyperbolicSurface.lobachevsky_neg_of_mem_Ioo`,
  `HyperbolicSurface.lobachevsky_le_lobachevsky_pi_div_six`
* `TauCeti.Polylog.blochWigner_inv_one_sub`, `TauCeti.Polylog.blochWigner_one_sub_inv`,
  `TauCeti.Polylog.blochWigner_sub_one_div`, `TauCeti.Polylog.blochWigner_div_sub_one`,
  `TauCeti.Polylog.arg_add_arg_one_sub_inv_add_arg_inv_one_sub`,
  `TauCeti.Polylog.blochWigner_eq_lobachevsky_arg`, `TauCeti.Polylog.blochWigner_pos_iff`,
  `TauCeti.Polylog.blochWigner_neg_iff`, `TauCeti.Polylog.blochWigner_eq_zero_iff`,
  `TauCeti.Polylog.blochWigner_exp_pi_div_three_mul_I`,
  `TauCeti.Polylog.abs_blochWigner_le_three_mul_lobachevsky_pi_div_three`
* `HyperbolicSurface.continuous_blochWignerOnePoint`,
  `HyperbolicSurface.idealTetraVolume_coe_zero_one_infty`,
  `HyperbolicSurface.idealTetraVolume_coe_coe_infty`, `HyperbolicSurface.idealTetraVolume_coe`,
  `HyperbolicSurface.idealTetraVolume_eq_zero_of_not_injective`,
  `HyperbolicSurface.idealTetraVolume_smul`, `HyperbolicSurface.idealTetraVolume_gl_smul`,
  `HyperbolicSurface.idealTetraVolume_psl_smul`, `HyperbolicSurface.idealTetraVolume_conj`,
  `HyperbolicSurface.idealTetraVolume_unitCircleInversion`,
  `HyperbolicSurface.idealTetraVolume_perm`, `HyperbolicSurface.abs_idealTetraVolume_le`
* `PaperLib.Geometry.HyperbolicPolyhedra.giesekingConstant_pos`,
  `PaperLib.Geometry.HyperbolicPolyhedra.giesekingConstant_eq_two_mul_lobachevsky_pi_div_six`,
  `PaperLib.Geometry.HyperbolicPolyhedra.idealTetraAngleVolume_eq_blochWigner`,
  `PaperLib.Geometry.HyperbolicPolyhedra.idealTetrahedron_crossRatio_tripleProd`,
  `PaperLib.Geometry.HyperbolicPolyhedra.exp_pi_div_three_re`,
  `PaperLib.Geometry.HyperbolicPolyhedra.exp_pi_div_three_im`,
  `PaperLib.Geometry.HyperbolicPolyhedra.exp_pi_div_three_im_pos`,
  `PaperLib.Geometry.HyperbolicPolyhedra.exp_pi_div_three_sq_sub_add_one`,
  `PaperLib.Geometry.HyperbolicPolyhedra.arg_exp_pi_div_three`,
  `PaperLib.Geometry.HyperbolicPolyhedra.blochWigner_eq_three_mul_lobachevsky_pi_div_three_iff`,
  `PaperLib.Geometry.HyperbolicPolyhedra.idealTetraAngleVolume_pos_of_im_pos`,
  `PaperLib.Geometry.HyperbolicPolyhedra.idealTetraAngleVolume_le_giesekingConstant`,
  `PaperLib.Geometry.HyperbolicPolyhedra.idealTetraAngleVolume_eq_giesekingConstant_iff`,
  `PaperLib.Geometry.HyperbolicPolyhedra.idealTetraAngleVolume_exp_pi_div_three_mul_I`

## Implementation notes

Sections 1–3 develop the `HyperbolicSurface` and `TauCeti.Polylog` Lobachevsky, Bloch–Wigner, and
`OnePoint ℂ` volume theory, while Section 4 consolidates Gieseking's constant, cyclic cross-ratio
parameters, Milnor's angle-sum volume, and uniqueness of the regular maximizer via strict concavity
of `lobachevsky` on `[0, π / 2]`.

## References

* John Milnor, *Hyperbolic geometry: The first 150 years*, Bull. Amer. Math. Soc. (N.S.) 6 (1982),
  no. 1, 9–24, `doi:10.1090/s0273-0979-1982-14958-8`.
* William P. Thurston, *The Geometry and Topology of Three-Manifolds* (1980), Chapter 7, and
  *Three-Dimensional Geometry and Topology*, Vol. 1, Princeton Univ. Press (1997).
* Uffe Haagerup and Hans J. Munkholm, *Simplices of maximal volume in hyperbolic $n$-space*,
  Acta Math. 147 (1981), 1–11, `doi:10.1007/bf02392865`.
* Don Zagier, *The dilogarithm function*, in *Frontiers in Number Theory, Physics, and Geometry II*,
  Springer (2007), 3–65, `doi:10.1007/978-3-540-30308-4_1`.
* Alexander I. Bobenko, Nikolai Bobenko, *Dimers and M-Curves: Limit Shapes from Riemann
  Surfaces*, arXiv:2407.19462 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter Set Topology
open scoped MatrixGroups OnePoint Real

/-! ### 1. Analytic Properties of the Lobachevsky Function and Unit-Circle Bridge -/

namespace HyperbolicSurface

private lemma intervalIntegrable_log_two_sin (a b : ℝ) :
    IntervalIntegrable (fun t ↦ Real.log |2 * Real.sin t|) MeasureTheory.volume a b := by
  rw [show (fun t ↦ Real.log |2 * Real.sin t|) = fun t ↦ Real.log (2 * Real.sin t) from
    funext fun _ ↦ Real.log_abs _]
  exact ((analyticOnNhd_const (v := (2 : ℝ))).mul
    Real.analyticOnNhd_sin).meromorphicOn.intervalIntegrable_log

/-- Global continuity of the Lobachevsky function `Λ(θ)`. -/
theorem continuous_lobachevsky : Continuous lobachevsky :=
  funext lobachevsky_def ▸
    (intervalIntegral.continuous_primitive intervalIntegrable_log_two_sin 0).neg

private lemma exists_mem_Icc_add_int_mul {p : ℝ} (hp : 0 < p) (θ : ℝ) :
    ∃ (θ₀ : ℝ) (m : ℤ), θ₀ ∈ Set.Icc 0 p ∧ θ = θ₀ + m * p :=
  ⟨θ - ⌊θ / p⌋ * p, ⌊θ / p⌋, ⟨by linarith [(le_div_iff₀ hp).mp (Int.floor_le (θ / p))],
    by linarith [(div_lt_iff₀ hp).mp (Int.lt_floor_add_one (θ / p))]⟩, by ring⟩

private lemma eq_of_continuous_of_hasDerivAt_zero_Ioo {g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hg_cont : Continuous g) (hg_deriv : ∀ t ∈ Set.Ioo a b, HasDerivAt g 0 t)
    {θ : ℝ} (hθ : θ ∈ Set.Icc a b) : g θ = g a := by
  have hsub : Set.Icc a b ⊆ {t : ℝ | g t = g ((a + b) / 2)} := by
    rw [← closure_Ioo hab.ne]
    exact (isClosed_eq hg_cont continuous_const).closure_subset_iff.mpr fun s hs ↦
      isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
        (fun t ht ↦ (hg_deriv t ht).differentiableAt.differentiableWithinAt)
        (fun t ht ↦ (hg_deriv t ht).deriv) hs ⟨by linarith, by linarith⟩
  exact (hsub hθ).trans (hsub ⟨le_rfl, hab.le⟩).symm

private lemma blochWigner_exp_two_mul_I_Icc {θ : ℝ} (hθ : θ ∈ Set.Icc 0 Real.pi) :
    TauCeti.Polylog.blochWigner (Complex.exp (2 * (θ : ℂ) * Complex.I)) = 2 * lobachevsky θ := by
  let g : ℝ → ℝ := fun s ↦
    TauCeti.Polylog.blochWigner (Complex.exp (2 * (s : ℂ) * Complex.I)) - 2 * lobachevsky s
  have hg_cont : Continuous g :=
    (TauCeti.Polylog.continuous_blochWigner.comp (Complex.continuous_exp.comp
      ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))).sub
      (continuous_const.mul continuous_lobachevsky)
  have hg_deriv : ∀ s ∈ Set.Ioo 0 Real.pi, HasDerivAt g 0 s := fun s hs ↦ by
    let w : ℝ → ℂ := fun t ↦ Complex.exp (2 * (t : ℂ) * Complex.I)
    have hlin : HasDerivAt (fun t : ℝ ↦ 2 * (t : ℂ) * Complex.I) (2 * Complex.I) s := by
      simpa [mul_assoc] using (Complex.ofRealCLM.hasDerivAt.const_mul (2 : ℂ)).mul_const Complex.I
    have hw : HasDerivAt w (2 * Complex.I * w s) s := by simpa [w, mul_comm] using hlin.cexp
    have hw0 : w s ≠ 0 := Complex.exp_ne_zero _
    have hw1 : w s ≠ 1 := fun h ↦ by
      obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h
      have him : 2 * s = (k : ℝ) * (2 * Real.pi) := by
        simpa [mul_assoc] using congrArg Complex.im hk
      have h01 : 0 < k ∧ k < 1 :=
        ⟨by exact_mod_cast (by nlinarith [hs.1, Real.pi_pos] : (0 : ℝ) < k),
         by exact_mod_cast (by nlinarith [hs.2, Real.pi_pos] : (k : ℝ) < 1)⟩
      omega
    have hexp : 1 - w s =
        ((-2 * Real.sin s : ℝ) : ℂ) * Complex.I * Complex.exp ((s : ℂ) * Complex.I) := by
      rw [show (1 : ℂ) = Complex.exp ((-s : ℝ) * Complex.I) * Complex.exp ((s : ℂ) * Complex.I) by
          rw [← Complex.exp_add]; push_cast; simp,
        show w s = Complex.exp ((s : ℂ) * Complex.I) * Complex.exp ((s : ℂ) * Complex.I) by
          dsimp only [w]; rw [← Complex.exp_add]; congr 1; ring,
        ← sub_mul, Complex.exp_mul_I, Complex.exp_mul_I]
      push_cast; rw [Complex.cos_neg, Complex.sin_neg]; ring
    have hnorm_sub : ‖1 - w s‖ = 2 * Real.sin s := by
      rw [hexp, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_I,
        Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonpos (by linarith [Real.sin_pos_of_pos_of_lt_pi hs.1 hs.2])]; ring
    have hbw' : HasDerivAt (fun t ↦ TauCeti.Polylog.blochWigner (w t))
        (-2 * Real.log (2 * Real.sin s)) s :=
      (TauCeti.Polylog.hasDerivAt_blochWigner_comp hw hw0 hw1).congr_deriv <| by
        rw [show ‖w s‖ = 1 by simpa [w, mul_assoc] using Complex.norm_exp_ofReal_mul_I (2 * s),
          Real.log_one, zero_mul, zero_sub, hnorm_sub,
          show (2 * Complex.I * w s / w s).im = 2 by rw [mul_div_cancel_right₀ _ hw0]; simp]; ring
    exact (hbw'.sub ((hasDerivAt_lobachevsky hs).const_mul 2)).congr_deriv (by ring)
  have hconst := eq_of_continuous_of_hasDerivAt_zero_Ioo Real.pi_pos hg_cont hg_deriv hθ
  have hg0 : g 0 = 0 := by simp [g]
  linarith

/-- Special value of the Lobachevsky function at `π / 2`: `Λ(π / 2) = 0`. -/
@[simp, grind =]
theorem lobachevsky_pi_div_two : lobachevsky (Real.pi / 2) = 0 := by
  have h := blochWigner_exp_two_mul_I_Icc (θ := Real.pi / 2)
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hexp : Complex.exp (2 * ((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = ((-1 : ℝ) : ℂ) := by
    push_cast
    rw [show (2 : ℂ) * ((Real.pi : ℂ) / 2) * Complex.I = (Real.pi : ℂ) * Complex.I by ring,
      Complex.exp_pi_mul_I]
  rw [hexp, TauCeti.Polylog.blochWigner_ofReal] at h; linarith

/-- Special value of the Lobachevsky function at `π`: `Λ(π) = 0`. -/
@[simp, grind =]
theorem lobachevsky_pi : lobachevsky Real.pi = 0 := by
  have h := blochWigner_exp_two_mul_I_Icc ⟨Real.pi_pos.le, le_rfl⟩
  rw [show 2 * (Real.pi : ℂ) * Complex.I = 2 * Real.pi * Complex.I by rfl,
    Complex.exp_two_pi_mul_I, TauCeti.Polylog.blochWigner_one] at h; linarith

/-- Periodicity of the Lobachevsky function: `Λ(θ + π) = Λ(θ)` for all `θ : ℝ`. -/
theorem lobachevsky_periodic : Function.Periodic lobachevsky Real.pi := fun θ ↦ by
  have hper : Function.Periodic (fun t : ℝ ↦ Real.log |2 * Real.sin t|) Real.pi := fun t ↦ by
    dsimp only; rw [Real.sin_add_pi, mul_neg, abs_neg]
  have h1 : ∫ t in θ..(θ + Real.pi), Real.log |2 * Real.sin t| =
      ∫ t in (0 : ℝ)..Real.pi, Real.log |2 * Real.sin t| := by
    simpa [zero_add] using hper.intervalIntegral_add_eq θ 0
  have h2 : ∫ t in (0 : ℝ)..Real.pi, Real.log |2 * Real.sin t| = 0 := by
    have hpi := lobachevsky_pi; rw [lobachevsky_def] at hpi; linarith
  rw [lobachevsky_def, lobachevsky_def, ← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_log_two_sin 0 θ) (intervalIntegrable_log_two_sin θ (θ + Real.pi)),
    h1, h2, add_zero]

/-- Reflection identity for the Lobachevsky function: `Λ(π - θ) = -Λ(θ)`. -/
theorem lobachevsky_pi_sub (θ : ℝ) : lobachevsky (Real.pi - θ) = -lobachevsky θ := by
  rw [show Real.pi - θ = -θ + Real.pi by ring, lobachevsky_periodic, lobachevsky_neg]

/-- Unit-circle identity: $D(e^{2i\theta}) = 2\,\Lambda(\theta)$ for all $\theta \in \mathbb{R}$. -/
theorem blochWigner_exp_two_mul_I (θ : ℝ) :
    TauCeti.Polylog.blochWigner (Complex.exp (2 * (θ : ℂ) * Complex.I)) = 2 * lobachevsky θ := by
  obtain ⟨θ₀, m, hθ₀, hθ_eq⟩ := exists_mem_Icc_add_int_mul Real.pi_pos θ
  have hexp : Complex.exp (2 * (θ : ℂ) * Complex.I) = Complex.exp (2 * (θ₀ : ℂ) * Complex.I) := by
    rw [hθ_eq]; push_cast
    rw [show 2 * ((θ₀ : ℂ) + (m : ℂ) * (Real.pi : ℂ)) * Complex.I =
      2 * (θ₀ : ℂ) * Complex.I + (m : ℂ) * (2 * Real.pi * Complex.I) by ring,
      Complex.exp_add, Complex.exp_intCast_mul, Complex.exp_two_pi_mul_I, one_zpow, mul_one]
  rw [hexp, hθ_eq, (lobachevsky_periodic.int_mul m) θ₀, blochWigner_exp_two_mul_I_Icc hθ₀]

/-- Duplication identity: $\Lambda(2\theta) = 2\Lambda(\theta) + 2\Lambda(\theta + \pi/2)$. -/
theorem lobachevsky_two_mul (θ : ℝ) :
    lobachevsky (2 * θ) = 2 * lobachevsky θ + 2 * lobachevsky (θ + Real.pi / 2) := by
  let g : ℝ → ℝ := fun t ↦
    lobachevsky (2 * t) - 2 * lobachevsky t - 2 * lobachevsky (t + Real.pi / 2)
  have hg_cont : Continuous g :=
    (continuous_lobachevsky.comp (continuous_const.mul continuous_id)).sub
      (continuous_const.mul continuous_lobachevsky) |>.sub
      (continuous_const.mul (continuous_lobachevsky.comp (continuous_id.add continuous_const)))
  have hg_per : Function.Periodic g (Real.pi / 2) := fun t ↦ by
    dsimp only [g]
    rw [show 2 * (t + Real.pi / 2) = 2 * t + Real.pi by ring, lobachevsky_periodic,
      show t + Real.pi / 2 + Real.pi / 2 = t + Real.pi by ring, lobachevsky_periodic]; ring
  have hg_deriv : ∀ t ∈ Set.Ioo 0 (Real.pi / 2), HasDerivAt g 0 t := fun t ht ↦ by
    have ht1 : 2 * t ∈ Set.Ioo 0 Real.pi := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have ht2 : t ∈ Set.Ioo 0 Real.pi := ⟨ht.1, by linarith [ht.2, Real.pi_pos]⟩
    have ht3 : t + Real.pi / 2 ∈ Set.Ioo 0 Real.pi :=
      ⟨by linarith [ht.1, Real.pi_pos], by linarith [ht.2]⟩
    have hd := (((hasDerivAt_lobachevsky ht1).comp t ((hasDerivAt_id t).const_mul 2)).sub
      ((hasDerivAt_lobachevsky ht2).const_mul 2)).sub
      (((hasDerivAt_lobachevsky ht3).comp t ((hasDerivAt_id t).add_const (Real.pi / 2))).const_mul
        2)
    refine hd.congr_deriv ?_
    have hsin1 : 0 < 2 * Real.sin t := mul_pos two_pos (Real.sin_pos_of_pos_of_lt_pi ht2.1 ht2.2)
    have hsin2 : 0 < 2 * Real.cos t := mul_pos two_pos
      (Real.sin_add_pi_div_two t ▸ Real.sin_pos_of_pos_of_lt_pi ht3.1 ht3.2)
    rw [Real.sin_add_pi_div_two, Real.sin_two_mul,
      show 2 * (2 * Real.sin t * Real.cos t) = (2 * Real.sin t) * (2 * Real.cos t) by ring,
      Real.log_mul hsin1.ne' hsin2.ne']; ring
  obtain ⟨θ₀, m, hθ₀, hθ_eq⟩ := exists_mem_Icc_add_int_mul (half_pos Real.pi_pos) θ
  have hval : g θ = 0 := by
    rw [hθ_eq, (hg_per.int_mul m) θ₀,
      eq_of_continuous_of_hasDerivAt_zero_Ioo (half_pos Real.pi_pos) hg_cont hg_deriv hθ₀]; simp [g]
  dsimp only [g] at hval; linarith

/-- Strict concavity of the Lobachevsky function on `[0, π / 2]`. -/
theorem strictConcaveOn_lobachevsky :
    StrictConcaveOn ℝ (Set.Icc 0 (Real.pi / 2)) lobachevsky := by
  refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Icc 0 (Real.pi / 2))
    continuous_lobachevsky.continuousOn ?_
  rw [interior_Icc]; intro a ha b hb hab
  have ha' : a ∈ Set.Ioo 0 Real.pi := ⟨ha.1, by linarith [ha.2, Real.pi_pos]⟩
  have hb' : b ∈ Set.Ioo 0 Real.pi := ⟨hb.1, by linarith [hb.2, Real.pi_pos]⟩
  rw [(hasDerivAt_lobachevsky ha').deriv, (hasDerivAt_lobachevsky hb').deriv, neg_lt_neg_iff]
  exact Real.log_lt_log (mul_pos two_pos (Real.sin_pos_of_pos_of_lt_pi ha'.1 ha'.2))
    (mul_lt_mul_of_pos_left (Real.strictMonoOn_sin ⟨by linarith [ha.1, Real.pi_pos], ha.2.le⟩
      ⟨by linarith [hb.1, Real.pi_pos], hb.2.le⟩ hab) two_pos)

/-- Strict positivity of the Lobachevsky function on `(0, π / 2)`. -/
theorem lobachevsky_pos_of_mem_Ioo {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) :
    0 < lobachevsky θ := by
  have hp : 0 < Real.pi / 2 := half_pos Real.pi_pos
  have hconv := strictConcaveOn_lobachevsky.2 ⟨le_rfl, hp.le⟩ ⟨hp.le, le_rfl⟩ hp.ne
    (sub_pos.mpr ((div_lt_one hp).mpr hθ.2)) (div_pos hθ.1 hp) (sub_add_cancel 1 _)
  simp only [zero_add, smul_eq_mul, lobachevsky_zero, lobachevsky_pi_div_two, mul_zero] at hconv
  rwa [div_mul_cancel₀ _ hp.ne'] at hconv

/-- Strict negativity of the Lobachevsky function on `(π / 2, π)`. -/
theorem lobachevsky_neg_of_mem_Ioo {θ : ℝ} (hθ : θ ∈ Set.Ioo (Real.pi / 2) Real.pi) :
    lobachevsky θ < 0 := by
  rw [show θ = Real.pi - (Real.pi - θ) by ring, lobachevsky_pi_sub]
  exact neg_neg_of_pos (lobachevsky_pos_of_mem_Ioo ⟨by linarith [hθ.2], by linarith [hθ.1]⟩)

/-- Strict positivity at the global maximizer `π / 6`. -/
theorem lobachevsky_pi_div_six_pos : 0 < lobachevsky (Real.pi / 6) :=
  lobachevsky_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

/-- Strict positivity at the regular ideal-tetrahedron dihedral angle `π / 3`. -/
theorem lobachevsky_pi_div_three_pos : 0 < lobachevsky (Real.pi / 3) :=
  lobachevsky_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

/-- Exact relation `2 Λ(π / 6) = 3 Λ(π / 3)` connecting the global maximum of `Λ` and the
regular ideal tetrahedron volume `3 Λ(π / 3)`. -/
theorem two_mul_lobachevsky_pi_div_six_eq :
    2 * lobachevsky (Real.pi / 6) = 3 * lobachevsky (Real.pi / 3) := by
  have h := lobachevsky_two_mul (Real.pi / 6)
  rw [show 2 * (Real.pi / 6) = Real.pi / 3 by ring,
    show Real.pi / 6 + Real.pi / 2 = Real.pi - Real.pi / 3 by ring, lobachevsky_pi_sub] at h
  linarith

/-- Global sharp upper bound `Λ(θ) ≤ Λ(π / 6)` for all `θ : ℝ`. -/
theorem lobachevsky_le_lobachevsky_pi_div_six (θ : ℝ) :
    lobachevsky θ ≤ lobachevsky (Real.pi / 6) := by
  have hd0 : derivWithin (-lobachevsky) (Set.Ioi (Real.pi / 6)) (Real.pi / 6) = 0 :=
    (((hasDerivAt_lobachevsky ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩).neg
      ).hasDerivWithinAt).derivWithin (uniqueDiffWithinAt_Ioi _) |>.trans
        (by rw [Real.sin_pi_div_six]; norm_num)
  have hmax := strictConcaveOn_lobachevsky.concaveOn.neg.isMinOn_of_rightDeriv_eq_zero
    (by rw [interior_Icc]; exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩) hd0
  obtain ⟨θ₀, m, hθ₀, hθ_eq⟩ := exists_mem_Icc_add_int_mul Real.pi_pos θ
  rw [hθ_eq, (lobachevsky_periodic.int_mul m) θ₀]
  rcases le_or_gt θ₀ (Real.pi / 2) with ht2 | ht2
  · exact neg_le_neg_iff.mp (hmax ⟨hθ₀.1, ht2⟩)
  · rcases eq_or_lt_of_le hθ₀.2 with rfl | htpi
    · simpa using lobachevsky_pi_div_six_pos.le
    · exact (lobachevsky_neg_of_mem_Ioo ⟨ht2, htpi⟩).le.trans lobachevsky_pi_div_six_pos.le

end HyperbolicSurface

/-! ### 2. Anharmonic $S_3$ Symmetries, Milnor's Angle-Sum Formula, and Sign Characterization -/

namespace TauCeti.Polylog

/-- Even $S_3$ anharmonic symmetry: $D((1 - z)^{-1}) = D(z)$ for all $z \in \mathbb{C}$. -/
@[simp, grind =]
theorem blochWigner_inv_one_sub (z : ℂ) : blochWigner (1 - z)⁻¹ = blochWigner z := by
  rw [blochWigner_inv, blochWigner_one_sub, neg_neg]

/-- Even $S_3$ anharmonic symmetry: $D(1 - z^{-1}) = D(z)$ for all $z \in \mathbb{C}$. -/
@[simp, grind =]
theorem blochWigner_one_sub_inv (z : ℂ) : blochWigner (1 - z⁻¹) = blochWigner z := by
  rw [blochWigner_one_sub, blochWigner_inv, neg_neg]

/-- Companion even $S_3$ anharmonic symmetry: $D((z - 1) / z) = D(z)$ for all $z \in \mathbb{C}$. -/
theorem blochWigner_sub_one_div (z : ℂ) : blochWigner ((z - 1) / z) = blochWigner z := by
  rcases eq_or_ne z 0 with rfl | hz0
  · simp
  · rw [show (z - 1) / z = 1 - z⁻¹ by field_simp [hz0], blochWigner_one_sub_inv]

/-- Odd $S_3$ anharmonic symmetry: $D(z / (z - 1)) = -D(z)$ for all $z \in \mathbb{C}$. -/
theorem blochWigner_div_sub_one (z : ℂ) : blochWigner (z / (z - 1)) = -blochWigner z := by
  rcases eq_or_ne z 0 with rfl | hz0
  · simp
  rcases eq_or_ne z 1 with rfl | hz1
  · simp
  rw [show z / (z - 1) = (1 - z⁻¹)⁻¹ by field_simp [hz0, sub_ne_zero.mpr hz1],
    blochWigner_inv, blochWigner_one_sub_inv]

private lemma arg_pos_and_lt_pi_of_im_pos {z : ℂ} (hz : 0 < z.im) :
    0 < Complex.arg z ∧ Complex.arg z < Real.pi :=
  ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr hz.le) fun h ↦ by
    linarith [(Complex.arg_eq_zero_iff.mp h.symm).2], Complex.arg_lt_pi_iff.mpr (Or.inr hz.ne')⟩

private lemma im_one_sub_inv (z : ℂ) : (1 - z⁻¹).im = z.im / Complex.normSq z := by
  simp [Complex.inv_im]; ring

private lemma im_inv_one_sub (z : ℂ) : (1 - z)⁻¹.im = z.im / Complex.normSq (1 - z) := by
  simp [Complex.inv_im]

private lemma one_sub_inv_im_pos {z : ℂ} (hz : 0 < z.im) : 0 < (1 - z⁻¹).im :=
  im_one_sub_inv z ▸ div_pos hz (Complex.normSq_pos.mpr fun h ↦ by simp [h] at hz)

private lemma inv_one_sub_im_pos {z : ℂ} (hz : 0 < z.im) : 0 < ((1 - z)⁻¹).im :=
  im_inv_one_sub z ▸ div_pos hz (Complex.normSq_pos.mpr fun h ↦ by
    have := congrArg Complex.im (eq_of_sub_eq_zero h); simp at this; linarith)

private lemma arg_inv_one_sub_eq {z : ℂ} (hz : 0 < z.im) :
    Complex.arg (1 - z)⁻¹ = Real.pi - Complex.arg (z - 1) := by
  have h1z_im : 0 < (z - 1).im := by simpa using hz
  have harg_neg : Complex.arg (-(z - 1)) ≠ Real.pi := fun h ↦ by
    have him := (Complex.arg_eq_pi_iff.mp h).2; simp only [Complex.neg_im] at him; linarith
  rw [show 1 - z = -(z - 1) by ring, Complex.arg_inv,
    ite_eq_right_iff.mpr fun h ↦ absurd h harg_neg,
    Complex.arg_neg_eq_arg_sub_pi_of_im_pos h1z_im]; ring

/-- The three interior Euclidean angles $\alpha_1 = \arg z$, $\alpha_2 = \arg(1 - z^{-1})$, and
$\alpha_3 = \arg((1 - z)^{-1})$ of triangle $(0, 1, z)$ for $\mathrm{Im}\, z > 0$ sum to $\pi$. -/
theorem arg_add_arg_one_sub_inv_add_arg_inv_one_sub {z : ℂ} (hz : 0 < z.im) :
    Complex.arg z + Complex.arg (1 - z⁻¹) + Complex.arg (1 - z)⁻¹ = Real.pi := by
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
  have h1z_im : 0 < (z - 1).im := by simpa using hz
  have h2_im := one_sub_inv_im_pos hz
  have h_ang : (Complex.arg (z - 1) : Real.Angle) =
      ((Complex.arg z + Complex.arg (1 - z⁻¹) : ℝ) : Real.Angle) := by
    rw [← show z * (1 - z⁻¹) = z - 1 by field_simp [hz0],
      Complex.arg_mul_coe_angle hz0 (fun h ↦ by simp [h] at h2_im), Real.Angle.coe_add]
  have ha1 := arg_pos_and_lt_pi_of_im_pos hz
  have ha2 := arg_pos_and_lt_pi_of_im_pos h2_im
  have ha12 := arg_pos_and_lt_pi_of_im_pos h1z_im
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp h_ang
  have hk0 : k = 0 := by
    have h1 : -1 < k :=
      by exact_mod_cast (by nlinarith [Real.pi_pos, ha1.2, ha2.2, ha12.1] : (-1 : ℝ) < k)
    have h2 : k < 1 :=
      by exact_mod_cast (by nlinarith [Real.pi_pos, ha1.1, ha2.1, ha12.2] : (k : ℝ) < 1)
    omega
  rw [hk0, Int.cast_zero, mul_zero] at hk; linarith [arg_inv_one_sub_eq hz]

private lemma tendsto_arg_add_mul_I_atTop (x : ℝ) :
    Tendsto (fun y : ℝ ↦ Complex.arg ((x : ℂ) + (y : ℂ) * Complex.I)) atTop (𝓝 (Real.pi / 2)) := by
  have hlim : Tendsto (fun y : ℝ ↦ ((x / y : ℝ) : ℂ) + Complex.I) atTop (𝓝 Complex.I) := by
    simpa using (Complex.continuous_ofReal.tendsto 0 |>.comp
      (tendsto_const_nhds.div_atTop tendsto_id)).add tendsto_const_nhds
  refine ((by simpa only [Function.comp_def, Complex.arg_I] using
      (Complex.continuousAt_arg (Or.inr (Complex.I_im ▸ one_ne_zero))).tendsto.comp hlim) :
    Tendsto (fun y : ℝ ↦ Complex.arg (((x / y : ℝ) : ℂ) + Complex.I)) atTop (𝓝 (Real.pi / 2))
      ).congr' (eventually_gt_atTop (0 : ℝ) |>.mono fun y hy ↦ ?_)
  dsimp only; rw [← Complex.arg_ofReal_mul hy]; congr 2; push_cast; field_simp [hy.ne']

private lemma hasDerivAt_arg_of_im_pos {u : ℝ → ℂ} {u' : ℂ} {y : ℝ}
    (hu : HasDerivAt u u' y) (him : 0 < (u y).im) :
    HasDerivAt (fun s ↦ Complex.arg (u s)) (u' / u y).im y :=
  (funext fun s ↦ Complex.log_im (u s)) ▸
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt y (hu.clog_real (Or.inr him.ne'))

/-- **Milnor's angle-sum formula** on the upper half-plane: for $\mathrm{Im}\, z > 0$,
$D(z) = \Lambda(\arg z) + \Lambda(\arg(1 - z^{-1})) + \Lambda(\arg((1 - z)^{-1}))$. -/
theorem blochWigner_eq_lobachevsky_arg_of_im_pos {z : ℂ} (hz : 0 < z.im) :
    blochWigner z = HyperbolicSurface.lobachevsky (Complex.arg z) +
      HyperbolicSurface.lobachevsky (Complex.arg (1 - z⁻¹)) +
      HyperbolicSurface.lobachevsky (Complex.arg (1 - z)⁻¹) := by
  let w : ℝ → ℂ := fun y ↦ (z.re : ℂ) + (y : ℂ) * Complex.I
  let f : ℝ → ℝ := fun y ↦
    blochWigner (w y) - (HyperbolicSurface.lobachevsky (Complex.arg (w y)) +
      HyperbolicSurface.lobachevsky (Complex.arg (1 - (w y)⁻¹)) +
      HyperbolicSurface.lobachevsky (Complex.arg (1 - w y)⁻¹))
  have hw_im_eq : ∀ y : ℝ, (w y).im = y := fun y ↦ by simp [w]
  have hf_deriv : ∀ y ∈ Set.Ioi (0 : ℝ), HasDerivAt f 0 y := fun y (hy : 0 < y) ↦ by
    have hw_im : 0 < (w y).im := (hw_im_eq y).symm ▸ hy
    have hw0 : w y ≠ 0 := fun h ↦ by simp [h] at hw_im
    have hw1 : w y ≠ 1 := fun h ↦ by have := congrArg Complex.im h; simp [w] at this; linarith
    have h1w0 : 1 - w y ≠ 0 := sub_ne_zero.mpr hw1.symm
    have hw_deriv : HasDerivAt w Complex.I y := by
      simpa [w] using (Complex.ofRealCLM.hasDerivAt.mul_const Complex.I).const_add (z.re : ℂ)
    have hbw := hasDerivAt_blochWigner_comp hw_deriv hw0 hw1
    have hd_a1 := hasDerivAt_arg_of_im_pos hw_deriv hw_im
    have hd_a3 : HasDerivAt (fun s ↦ Complex.arg (1 - w s)⁻¹) (Complex.I / (1 - w y)).im y := by
      have hsub : HasDerivAt (fun s ↦ (1 - w s)⁻¹) (Complex.I / (1 - w y) ^ 2) y :=
        ((hw_deriv.const_sub 1).inv h1w0).congr_deriv (by ring)
      refine (hasDerivAt_arg_of_im_pos hsub (inv_one_sub_im_pos hw_im)).congr_deriv ?_
      congr 1; field_simp [h1w0]
    have hd_a2 : HasDerivAt (fun s ↦ Complex.arg (1 - (w s)⁻¹))
        (-((Complex.I / w y).im + (Complex.I / (1 - w y)).im)) y := by
      have hev : (fun s ↦ Complex.arg (1 - (w s)⁻¹)) =ᶠ[𝓝 y]
          fun s ↦ Real.pi - Complex.arg (w s) - Complex.arg (1 - w s)⁻¹ :=
        lt_mem_nhds hy |>.mono fun s hs ↦ by
          dsimp only
          linarith [arg_add_arg_one_sub_inv_add_arg_inv_one_sub ((hw_im_eq s).symm ▸ hs)]
      exact ((((hasDerivAt_const y Real.pi).sub hd_a1).sub hd_a3).congr_deriv
        (by ring)).congr_of_eventuallyEq hev
    have hL1 := (HyperbolicSurface.hasDerivAt_lobachevsky
      (arg_pos_and_lt_pi_of_im_pos hw_im)).comp y hd_a1
    have hL2 := (HyperbolicSurface.hasDerivAt_lobachevsky
      (arg_pos_and_lt_pi_of_im_pos (one_sub_inv_im_pos hw_im))).comp y hd_a2
    have hL3 := (HyperbolicSurface.hasDerivAt_lobachevsky
      (arg_pos_and_lt_pi_of_im_pos (inv_one_sub_im_pos hw_im))).comp y hd_a3
    have hn1 : 0 < ‖w y‖ := norm_pos_iff.mpr hw0
    have hn2 : 0 < ‖1 - w y‖ := norm_pos_iff.mpr h1w0
    have hsin1 : Real.sin (Complex.arg (w y)) = y / ‖w y‖ := by rw [Complex.sin_arg, hw_im_eq]
    have hsin3 : Real.sin (Complex.arg (1 - w y)⁻¹) = y / ‖1 - w y‖ := by
      rw [Complex.sin_arg, im_inv_one_sub, hw_im_eq, norm_inv, Complex.normSq_eq_norm_sq]
      field_simp [hn2.ne']
    have hsin2 : Real.sin (Complex.arg (1 - (w y)⁻¹)) = y / (‖w y‖ * ‖1 - w y‖) := by
      rw [Complex.sin_arg, show ‖1 - (w y)⁻¹‖ = ‖1 - w y‖ / ‖w y‖ by
        rw [show 1 - (w y)⁻¹ = -(1 - w y) / w y by field_simp [hw0]; ring, norm_div, norm_neg],
        im_one_sub_inv, hw_im_eq, Complex.normSq_eq_norm_sq]; field_simp [hn1.ne', hn2.ne']
    have hlog_div : ∀ a b : ℝ, 0 < a → 0 < b →
        Real.log (2 * (y / (a * b))) - Real.log (2 * (y / a)) = -Real.log b := fun a b ha hb ↦ by
      rw [← Real.log_div (by positivity) (by positivity),
        show (2 * (y / (a * b))) / (2 * (y / a)) = b⁻¹ by field_simp [hy.ne', ha.ne', hb.ne'],
        Real.log_inv]
    have hlog21 : Real.log (2 * Real.sin (Complex.arg (1 - (w y)⁻¹))) -
        Real.log (2 * Real.sin (Complex.arg (w y))) = -Real.log ‖1 - w y‖ :=
      hsin2 ▸ hsin1 ▸ hlog_div ‖w y‖ ‖1 - w y‖ hn1 hn2
    have hlog23 : Real.log (2 * Real.sin (Complex.arg (1 - (w y)⁻¹))) -
        Real.log (2 * Real.sin (Complex.arg (1 - w y)⁻¹)) = -Real.log ‖w y‖ := by
      rw [hsin2, hsin3, mul_comm ‖w y‖ ‖1 - w y‖]; exact hlog_div ‖1 - w y‖ ‖w y‖ hn2 hn1
    refine (hbw.sub ((hL1.add hL2).add hL3)).congr_deriv ?_
    rw [show (-(Complex.I / (1 - w y))).im = -(Complex.I / (1 - w y)).im by simp]
    linear_combination -(Complex.I / w y).im * hlog21 - (Complex.I / (1 - w y)).im * hlog23
  have hf_const : ∀ y ∈ Set.Ioi (0 : ℝ), f y = f z.im := fun y hy ↦
    isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun s hs ↦ (hf_deriv s hs).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ (hf_deriv s hs).deriv) hy hz
  have hlim_bw : Tendsto (fun y : ℝ ↦ blochWigner (w y)) atTop (𝓝 0) := by
    rw [show (fun y : ℝ ↦ blochWigner (w y)) = fun y ↦ -blochWigner (w y)⁻¹ from
      funext fun y ↦ by linarith [blochWigner_inv (w y)]]
    have hinv0 : Tendsto (fun y : ℝ ↦ (w y)⁻¹) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero' (Eventually.of_forall fun _ ↦
        norm_nonneg _) (eventually_gt_atTop 0 |>.mono fun y hy ↦ norm_inv (w y) ▸
          inv_anti₀ hy (by simpa [w, abs_of_pos hy] using Complex.abs_im_le_norm (w y)))
        tendsto_inv_atTop_zero
    simpa [blochWigner_zero] using ((continuous_blochWigner.tendsto 0).comp hinv0).neg
  have hlim_a1 := tendsto_arg_add_mul_I_atTop z.re
  have hlim_a3 : Tendsto (fun y : ℝ ↦ Complex.arg (1 - w y)⁻¹) atTop (𝓝 (Real.pi / 2)) := by
    have hsub : Tendsto (fun y : ℝ ↦ Complex.arg (w y - 1)) atTop (𝓝 (Real.pi / 2)) := by
      simpa [w, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
        tendsto_arg_add_mul_I_atTop (z.re - 1)
    have hlim' := (tendsto_const_nhds (x := Real.pi)).sub hsub
    rw [show Real.pi - Real.pi / 2 = Real.pi / 2 by ring] at hlim'
    exact hlim'.congr' (eventually_gt_atTop (0 : ℝ) |>.mono fun y hy ↦
      (arg_inv_one_sub_eq ((hw_im_eq y).symm ▸ hy)).symm)
  have hlim_a2 : Tendsto (fun y : ℝ ↦ Complex.arg (1 - (w y)⁻¹)) atTop (𝓝 0) := by
    have hlim' := ((tendsto_const_nhds (x := Real.pi)).sub hlim_a1).sub hlim_a3
    rw [show Real.pi - Real.pi / 2 - Real.pi / 2 = 0 by ring] at hlim'
    exact hlim'.congr' (eventually_gt_atTop (0 : ℝ) |>.mono fun y hy ↦ by
      linarith [arg_add_arg_one_sub_inv_add_arg_inv_one_sub ((hw_im_eq y).symm ▸ hy)])
  have hlim_rhs : Tendsto (fun y : ℝ ↦
      HyperbolicSurface.lobachevsky (Complex.arg (w y)) +
      HyperbolicSurface.lobachevsky (Complex.arg (1 - (w y)⁻¹)) +
      HyperbolicSurface.lobachevsky (Complex.arg (1 - w y)⁻¹)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (((HyperbolicSurface.continuous_lobachevsky.tendsto _).comp hlim_a1).add
      ((HyperbolicSurface.continuous_lobachevsky.tendsto _).comp hlim_a2)).add
      ((HyperbolicSurface.continuous_lobachevsky.tendsto _).comp hlim_a3)
  have hf_z : f z.im = 0 := tendsto_nhds_unique
    (tendsto_const_nhds.congr' (eventually_gt_atTop 0 |>.mono fun y hy ↦ (hf_const y hy).symm))
    (by simpa only [sub_zero] using hlim_bw.sub hlim_rhs)
  dsimp only [f] at hf_z
  rw [show w z.im = z from Complex.ext (by simp [w]) (by simp [w])] at hf_z; linarith

/-- Global **Milnor angle-sum formula** holding unconditionally for all $z \in \mathbb{C}$:
$D(z) = \Lambda(\arg z) + \Lambda(\arg(1 - z^{-1})) + \Lambda(\arg((1 - z)^{-1}))$. -/
theorem blochWigner_eq_lobachevsky_arg (z : ℂ) :
    blochWigner z = HyperbolicSurface.lobachevsky (Complex.arg z) +
      HyperbolicSurface.lobachevsky (Complex.arg (1 - z⁻¹)) +
      HyperbolicSurface.lobachevsky (Complex.arg (1 - z)⁻¹) := by
  rcases lt_trichotomy z.im 0 with him | him | him
  · have hm := blochWigner_eq_lobachevsky_arg_of_im_pos (z := starRingEnd ℂ z) (by simp [him])
    have hconj : ∀ u : ℂ, u.im < 0 →
        HyperbolicSurface.lobachevsky (Complex.arg (starRingEnd ℂ u)) =
          -HyperbolicSurface.lobachevsky (Complex.arg u) := fun u hu ↦ by
      rw [Complex.arg_conj, ite_eq_right_iff.mpr fun h ↦ absurd (Complex.arg_eq_pi_iff.mp h).2
        hu.ne, HyperbolicSurface.lobachevsky_neg]
    have h2 : (1 - z⁻¹).im < 0 := im_one_sub_inv z ▸ div_neg_of_neg_of_pos him
      (Complex.normSq_pos.mpr fun h ↦ by simp [h] at him)
    have h3 : ((1 - z)⁻¹).im < 0 := im_inv_one_sub z ▸ div_neg_of_neg_of_pos him
      (Complex.normSq_pos.mpr fun h ↦ by
        have := congrArg Complex.im (eq_of_sub_eq_zero h); simp at this; linarith)
    rw [blochWigner_conj, hconj z him,
      show 1 - (starRingEnd ℂ z)⁻¹ = starRingEnd ℂ (1 - z⁻¹) by simp, hconj _ h2,
      show (1 - starRingEnd ℂ z)⁻¹ = starRingEnd ℂ (1 - z)⁻¹ by simp, hconj _ h3] at hm
    linarith
  · rw [show z = (z.re : ℂ) from Complex.ext rfl (by simp [him]), blochWigner_ofReal]
    have harg_real : ∀ r : ℝ, HyperbolicSurface.lobachevsky (Complex.arg (r : ℂ)) = 0 := fun r ↦ by
      rcases lt_or_ge r 0 with hr | hr
      · rw [Complex.arg_ofReal_of_neg hr, HyperbolicSurface.lobachevsky_pi]
      · rw [Complex.arg_ofReal_of_nonneg hr, HyperbolicSurface.lobachevsky_zero]
    rw [harg_real z.re, show 1 - ((z.re : ℂ))⁻¹ = (((1 - z.re⁻¹ : ℝ) : ℂ)) by push_cast; rfl,
      harg_real, show (1 - (z.re : ℂ))⁻¹ = (((1 - z.re)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
      harg_real]; ring
  · exact blochWigner_eq_lobachevsky_arg_of_im_pos him

private lemma lobachevsky_subadditive_of_sum_le_pi_div_two {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a + b ≤ Real.pi / 2) :
    HyperbolicSurface.lobachevsky (a + b) <
      HyperbolicSurface.lobachevsky a + HyperbolicSurface.lobachevsky b := by
  have hp : 0 < a + b := add_pos ha hb
  have hpart : ∀ x y : ℝ, 0 < x → 0 < y → x + y = a + b →
      x / (a + b) * HyperbolicSurface.lobachevsky (a + b) < HyperbolicSurface.lobachevsky x :=
    fun x y hx hy hxy ↦ by
      have hc := HyperbolicSurface.strictConcaveOn_lobachevsky.2
        ⟨le_rfl, (half_pos Real.pi_pos).le⟩ ⟨hp.le, hab⟩ hp.ne (div_pos hy hp) (div_pos hx hp)
        (by rw [← add_div, add_comm y x, hxy, div_self hp.ne'])
      simp only [zero_add, smul_eq_mul, HyperbolicSurface.lobachevsky_zero, mul_zero] at hc
      rwa [div_mul_cancel₀ _ hp.ne'] at hc
  have hsum : (a / (a + b) + b / (a + b)) * HyperbolicSurface.lobachevsky (a + b) <
      HyperbolicSurface.lobachevsky a + HyperbolicSurface.lobachevsky b := by
    linarith [hpart a b ha hb rfl, hpart b a hb ha (add_comm b a)]
  rwa [← add_div, div_self hp.ne', one_mul] at hsum

private lemma lobachevsky_sum_pos_of_sum_eq_pi {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (habc : a + b + c = Real.pi) :
    0 < HyperbolicSurface.lobachevsky a + HyperbolicSurface.lobachevsky b +
      HyperbolicSurface.lobachevsky c := by
  have hpi2 : ∀ u v w : ℝ, 0 < u → 0 < v → u + v + w = Real.pi → Real.pi / 2 ≤ w →
      0 < HyperbolicSurface.lobachevsky u + HyperbolicSurface.lobachevsky v +
        HyperbolicSurface.lobachevsky w := fun u v w hu hv huvw hw_ge ↦ by
    rw [show w = Real.pi - (u + v) by linarith, HyperbolicSurface.lobachevsky_pi_sub]
    linarith [lobachevsky_subadditive_of_sum_le_pi_div_two hu hv (by linarith)]
  rcases le_or_gt (Real.pi / 2) a with ha_ge | ha_lt
  · linarith [hpi2 b c a hb hc (by linarith) ha_ge]
  rcases le_or_gt (Real.pi / 2) b with hb_ge | hb_lt
  · linarith [hpi2 a c b ha hc (by linarith) hb_ge]
  rcases le_or_gt (Real.pi / 2) c with hc_ge | hc_lt
  · exact hpi2 a b c ha hb habc hc_ge
  linarith [HyperbolicSurface.lobachevsky_pos_of_mem_Ioo ⟨ha, ha_lt⟩,
    HyperbolicSurface.lobachevsky_pos_of_mem_Ioo ⟨hb, hb_lt⟩,
    HyperbolicSurface.lobachevsky_pos_of_mem_Ioo ⟨hc, hc_lt⟩]

/-- Strict upper-half-plane positivity characterization: $D(z) > 0 \iff \mathrm{Im}\, z > 0$. -/
theorem blochWigner_pos_iff (z : ℂ) : 0 < blochWigner z ↔ 0 < z.im := by
  have him_pos : ∀ w : ℂ, 0 < w.im → 0 < blochWigner w := fun w hw ↦ by
    rw [blochWigner_eq_lobachevsky_arg_of_im_pos hw]
    exact lobachevsky_sum_pos_of_sum_eq_pi (arg_pos_and_lt_pi_of_im_pos hw).1
      (arg_pos_and_lt_pi_of_im_pos (one_sub_inv_im_pos hw)).1
      (arg_pos_and_lt_pi_of_im_pos (inv_one_sub_im_pos hw)).1
      (arg_add_arg_one_sub_inv_add_arg_inv_one_sub hw)
  refine ⟨fun hpos ↦ ?_, him_pos z⟩
  by_contra hle; push Not at hle
  rcases eq_or_lt_of_le hle with him | him
  · rw [show z = (z.re : ℂ) from Complex.ext rfl him, blochWigner_ofReal] at hpos
    exact lt_irrefl 0 hpos
  · linarith [him_pos (starRingEnd ℂ z) (by simp [him]), blochWigner_conj z]

/-- Strict lower-half-plane negativity characterization: $D(z) < 0 \iff \mathrm{Im}\, z < 0$. -/
theorem blochWigner_neg_iff (z : ℂ) : blochWigner z < 0 ↔ z.im < 0 := by
  simpa [blochWigner_conj, neg_pos] using blochWigner_pos_iff (starRingEnd ℂ z)

/-- Exact vanishing characterization: $D(z) = 0 \iff \mathrm{Im}\, z = 0$. -/
theorem blochWigner_eq_zero_iff (z : ℂ) : blochWigner z = 0 ↔ z.im = 0 := by
  refine ⟨fun hz ↦ ?_, fun him ↦ by
    rw [show z = (z.re : ℂ) from Complex.ext rfl him, blochWigner_ofReal]⟩
  rcases lt_trichotomy z.im 0 with him | him | him
  · linarith [(blochWigner_neg_iff z).mpr him]
  · exact him
  · linarith [(blochWigner_pos_iff z).mpr him]

/-- Regular ideal tetrahedron witness: $D(e^{i\pi/3}) = 3\,\Lambda(\pi/3)$. -/
theorem blochWigner_exp_pi_div_three_mul_I :
    blochWigner (Complex.exp ((Real.pi / 3 : ℝ) * Complex.I)) =
      3 * HyperbolicSurface.lobachevsky (Real.pi / 3) := by
  rw [show ((Real.pi / 3 : ℝ) * Complex.I) = 2 * ((Real.pi / 6 : ℝ) : ℂ) * Complex.I by
    push_cast; ring, HyperbolicSurface.blochWigner_exp_two_mul_I,
    HyperbolicSurface.two_mul_lobachevsky_pi_div_six_eq]

/-- Sharp upper bound $D(z) \le 3\,\Lambda(\pi/3)$ for all $z \in \mathbb{C}$. -/
theorem blochWigner_le_three_mul_lobachevsky_pi_div_three (z : ℂ) :
    blochWigner z ≤ 3 * HyperbolicSurface.lobachevsky (Real.pi / 3) := by
  rw [← HyperbolicSurface.two_mul_lobachevsky_pi_div_six_eq]
  rcases le_or_gt z.im 0 with him | him
  · have hle : blochWigner z ≤ 0 := (eq_or_lt_of_le him).elim
      (fun h0 ↦ ((blochWigner_eq_zero_iff z).mpr h0).le)
      (fun hneg ↦ ((blochWigner_neg_iff z).mpr hneg).le)
    linarith [HyperbolicSurface.lobachevsky_pi_div_six_pos]
  · rw [blochWigner_eq_lobachevsky_arg_of_im_pos him]
    set a := Complex.arg z; set b := Complex.arg (1 - z⁻¹); set c := Complex.arg (1 - z)⁻¹
    have ha := arg_pos_and_lt_pi_of_im_pos him
    have hb := arg_pos_and_lt_pi_of_im_pos (one_sub_inv_im_pos him)
    have hc := arg_pos_and_lt_pi_of_im_pos (inv_one_sub_im_pos him)
    have hsum := arg_add_arg_one_sub_inv_add_arg_inv_one_sub him
    have hpi2 : ∀ u v w : ℝ, 0 < u → 0 < v → u + v + w = Real.pi → Real.pi / 2 ≤ w →
        HyperbolicSurface.lobachevsky u + HyperbolicSurface.lobachevsky v +
          HyperbolicSurface.lobachevsky w ≤ 2 * HyperbolicSurface.lobachevsky (Real.pi / 6) :=
      fun u v w _ _ _ hw_ge ↦ by
        have hLw : HyperbolicSurface.lobachevsky w ≤ 0 := (eq_or_lt_of_le hw_ge).elim
          (fun h ↦ by simp [← h])
          (fun hgt ↦ (HyperbolicSurface.lobachevsky_neg_of_mem_Ioo ⟨hgt, by linarith⟩).le)
        linarith [HyperbolicSurface.lobachevsky_le_lobachevsky_pi_div_six u,
          HyperbolicSurface.lobachevsky_le_lobachevsky_pi_div_six v]
    rcases le_or_gt (Real.pi / 2) a with ha_ge | ha_lt
    · linarith [hpi2 b c a hb.1 hc.1 (by linarith) ha_ge]
    rcases le_or_gt (Real.pi / 2) b with hb_ge | hb_lt
    · linarith [hpi2 a c b ha.1 hc.1 (by linarith) hb_ge]
    rcases le_or_gt (Real.pi / 2) c with hc_ge | hc_lt
    · exact hpi2 a b c ha.1 hb.1 hsum hc_ge
    have hjensen := HyperbolicSurface.strictConcaveOn_lobachevsky.concaveOn.le_map_sum
      (t := Finset.univ) (w := fun _ : Fin 3 ↦ (1 / 3 : ℝ)) (p := ![a, b, c])
      (fun _ _ ↦ by positivity) (by norm_num) (fun i _ ↦ by
        fin_cases i <;> [exact ⟨ha.1.le, ha_lt.le⟩; exact ⟨hb.1.le, hb_lt.le⟩;
          exact ⟨hc.1.le, hc_lt.le⟩])
    simp only [Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, smul_eq_mul] at hjensen
    rw [show (1 / 3 : ℝ) * a + (1 / 3 : ℝ) * b + (1 / 3 : ℝ) * c = Real.pi / 3 by linarith]
      at hjensen
    rw [HyperbolicSurface.two_mul_lobachevsky_pi_div_six_eq]; linarith

/-- Global absolute volume bound $|D(z)| \le 3\,\Lambda(\pi/3)$ for all $z \in \mathbb{C}$. -/
theorem abs_blochWigner_le_three_mul_lobachevsky_pi_div_three (z : ℂ) :
    |blochWigner z| ≤ 3 * HyperbolicSurface.lobachevsky (Real.pi / 3) :=
  abs_le.mpr ⟨by linarith [blochWigner_le_three_mul_lobachevsky_pi_div_three (starRingEnd ℂ z),
    blochWigner_conj z], blochWigner_le_three_mul_lobachevsky_pi_div_three z⟩

end TauCeti.Polylog

/-! ### 3. Oriented Ideal Hyperbolic Tetrahedron Volume on `OnePoint ℂ` -/

namespace HyperbolicSurface

/-- Continuous extension of the Bloch–Wigner dilogarithm to `OnePoint ℂ`, vanishing at `∞`. -/
@[expose] noncomputable def blochWignerOnePoint (x : OnePoint ℂ) : ℝ :=
  Option.elim x 0 TauCeti.Polylog.blochWigner

theorem blochWignerOnePoint_def (x : OnePoint ℂ) :
    blochWignerOnePoint x = Option.elim x 0 TauCeti.Polylog.blochWigner := rfl

@[simp, grind =]
theorem blochWignerOnePoint_coe (z : ℂ) :
    blochWignerOnePoint (z : OnePoint ℂ) = TauCeti.Polylog.blochWigner z := rfl

@[simp, grind =]
theorem blochWignerOnePoint_infty : blochWignerOnePoint (∞ : OnePoint ℂ) = 0 := rfl

/-- Global continuity of `blochWignerOnePoint` on the Riemann sphere `OnePoint ℂ`. -/
theorem continuous_blochWignerOnePoint : Continuous blochWignerOnePoint := by
  rw [OnePoint.continuous_iff]; refine ⟨?_, TauCeti.Polylog.continuous_blochWigner⟩
  have hinv : Tendsto (fun z : ℂ ↦ z⁻¹) (coclosedCompact ℂ) (𝓝 0) := by
    rw [Filter.coclosedCompact_eq_cocompact, tendsto_zero_iff_norm_tendsto_zero]
    exact (tendsto_norm_cocompact_atTop (E := ℂ)).inv_tendsto_atTop.congr fun z ↦ (norm_inv z).symm
  exact (by simpa [TauCeti.Polylog.blochWigner_zero] using
    ((TauCeti.Polylog.continuous_blochWigner.tendsto 0).comp hinv).neg :
      Tendsto (fun z : ℂ ↦ -TauCeti.Polylog.blochWigner z⁻¹) (coclosedCompact ℂ) (𝓝 0)).congr
    fun z ↦ by simp [TauCeti.Polylog.blochWigner_inv]

/-- Conjugation antisymmetry of `blochWignerOnePoint` under `OnePoint.map (starRingEnd ℂ)`. -/
@[simp, grind =]
theorem blochWignerOnePoint_conj (x : OnePoint ℂ) :
    blochWignerOnePoint (OnePoint.map (starRingEnd ℂ) x) = -blochWignerOnePoint x := by
  induction x using OnePoint.rec <;> simp [TauCeti.Polylog.blochWigner_conj]

private noncomputable def conjGL (g : Matrix.GeneralLinearGroup (Fin 2) ℂ) :
    Matrix.GeneralLinearGroup (Fin 2) ℂ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero ((starRingEnd ℂ).mapMatrix g.val) <| by
    rw [← RingHom.map_det]; exact (map_ne_zero (starRingEnd ℂ)).mpr g.det_ne_zero

private lemma conjGL_smul_map_conj (g : Matrix.GeneralLinearGroup (Fin 2) ℂ) (x : OnePoint ℂ) :
    conjGL g • OnePoint.map (starRingEnd ℂ) x = OnePoint.map (starRingEnd ℂ) (g • x) := by
  induction x using OnePoint.rec with
  | infty =>
    simp only [OnePoint.map_infty, OnePoint.smul_infty_eq_ite, conjGL,
      Matrix.GeneralLinearGroup.val_mkOfDetNeZero, RingHom.mapMatrix_apply, Matrix.map_apply,
      map_eq_zero]
    split_ifs <;> simp [← map_div₀]
  | coe z =>
    simp only [OnePoint.map_some, OnePoint.smul_some_eq_ite, conjGL,
      Matrix.GeneralLinearGroup.val_mkOfDetNeZero, RingHom.mapMatrix_apply, Matrix.map_apply]
    simp_rw [show starRingEnd ℂ (g 1 0) * starRingEnd ℂ z + starRingEnd ℂ (g 1 1) =
      starRingEnd ℂ (g 1 0 * z + g 1 1) by simp, map_eq_zero]
    split_ifs <;> simp [← map_div₀, ← map_mul, ← map_add]

private lemma crossRatio_map_conj (a b c d : OnePoint ℂ) :
    OnePoint.crossRatio (OnePoint.map (starRingEnd ℂ) a) (OnePoint.map (starRingEnd ℂ) b)
        (OnePoint.map (starRingEnd ℂ) c) (OnePoint.map (starRingEnd ℂ) d) =
      OnePoint.map (starRingEnd ℂ) (OnePoint.crossRatio a b c d) := by
  have hinj : Function.Injective (OnePoint.map (starRingEnd ℂ)) :=
    Option.map_injective (starRingEnd ℂ).injective
  by_cases h : a ≠ b ∧ a ≠ c ∧ b ≠ c
  · obtain ⟨gP, ha, hb, hc⟩ := OnePoint.exists_pgl_smul_eq_zero_one_infty h.1 h.2.1 h.2.2
    obtain ⟨g, rfl⟩ := Matrix.ProjGenLinGroup.mk_surjective gP
    simp only [OnePoint.pglMk_smul] at ha hb hc
    rw [OnePoint.crossRatio_eq_gl_smul d ha hb hc, OnePoint.crossRatio_eq_gl_smul _
      (by rw [conjGL_smul_map_conj, ha]; simp) (by rw [conjGL_smul_map_conj, hb]; simp)
      (by rw [conjGL_smul_map_conj, hc, OnePoint.map_infty]), conjGL_smul_map_conj]
  · rw [OnePoint.crossRatio_of_not_pairwise_ne d h, OnePoint.crossRatio_of_not_pairwise_ne _
      (by simpa only [hinj.ne_iff] using h), OnePoint.map_infty]

/-- Oriented hyperbolic volume of an ideal hyperbolic tetrahedron with ideal vertices on
`OnePoint ℂ`, evaluated at `OnePoint.crossRatio z₂ z₃ z₄ z₁`. -/
@[expose] noncomputable def idealTetraVolume (z₁ z₂ z₃ z₄ : OnePoint ℂ) : ℝ :=
  blochWignerOnePoint (OnePoint.crossRatio z₂ z₃ z₄ z₁)

theorem idealTetraVolume_def (z₁ z₂ z₃ z₄ : OnePoint ℂ) :
    idealTetraVolume z₁ z₂ z₃ z₄ = blochWignerOnePoint (OnePoint.crossRatio z₂ z₃ z₄ z₁) := rfl

/-- Normalization at `(z, 0, 1, ∞)`: `idealTetraVolume z 0 1 ∞ = blochWigner z`. -/
@[grind =]
theorem idealTetraVolume_coe_zero_one_infty (z : ℂ) :
    idealTetraVolume (z : OnePoint ℂ) ((0 : ℂ) : OnePoint ℂ) ((1 : ℂ) : OnePoint ℂ) ∞ =
      TauCeti.Polylog.blochWigner z := by
  rw [idealTetraVolume_def, OnePoint.crossRatio_zero_one_infty, blochWignerOnePoint_coe]

/-- Affine specialization `idealTetraVolume z α β ∞ = blochWigner ((z - α) / (β - α))`
for all `z, α, β : ℂ`. -/
@[simp, grind =]
theorem idealTetraVolume_coe_coe_infty (z α β : ℂ) :
    idealTetraVolume (z : OnePoint ℂ) (α : OnePoint ℂ) (β : OnePoint ℂ) ∞ =
      TauCeti.Polylog.blochWigner ((z - α) / (β - α)) := by
  rw [idealTetraVolume_def]
  rcases eq_or_ne α β with rfl | hαβ
  · simp [OnePoint.crossRatio_of_not_pairwise_ne]
  · rw [OnePoint.crossRatio_coe_coe_infty_coe hαβ z, blochWignerOnePoint_coe]

/-- Alternative affine form `idealTetraVolume z α β ∞ = -blochWigner ((z - α) / (z - β))`
for all `z, α, β : ℂ`. -/
theorem idealTetraVolume_coe_coe_infty_eq_neg (z α β : ℂ) :
    idealTetraVolume (z : OnePoint ℂ) (α : OnePoint ℂ) (β : OnePoint ℂ) ∞ =
      -TauCeti.Polylog.blochWigner ((z - α) / (z - β)) := by
  rw [idealTetraVolume_coe_coe_infty]
  rcases eq_or_ne α β with rfl | hαβ
  · rcases eq_or_ne z α with rfl | hzα <;> simp [sub_ne_zero.mpr, *]
  · rcases eq_or_ne z β with rfl | hzβ
    · simp [div_self (sub_ne_zero.mpr (Ne.symm hαβ))]
    · rw [show (z - α) / (z - β) = ((z - α) / (β - α)) / (((z - α) / (β - α)) - 1) by
        field_simp [sub_ne_zero.mpr (Ne.symm hαβ), sub_ne_zero.mpr hzβ]; ring,
        TauCeti.Polylog.blochWigner_div_sub_one, neg_neg]

/-- Four-finite-point cross-ratio formula holding unconditionally on `ℂ`. -/
theorem idealTetraVolume_coe (z₁ z₂ z₃ z₄ : ℂ) :
    idealTetraVolume (z₁ : OnePoint ℂ) (z₂ : OnePoint ℂ) (z₃ : OnePoint ℂ) (z₄ : OnePoint ℂ) =
      TauCeti.Polylog.blochWigner ((z₁ - z₂) * (z₃ - z₄) / ((z₂ - z₃) * (z₄ - z₁))) := by
  rw [idealTetraVolume_def]
  rcases eq_or_ne z₂ z₃ with rfl | h23
  · simp [OnePoint.crossRatio_of_not_pairwise_ne]
  rcases eq_or_ne z₂ z₄ with rfl | h24
  · rw [OnePoint.crossRatio_of_not_pairwise_ne _ (by simp), blochWignerOnePoint_infty]
    rcases eq_or_ne z₁ z₂ with rfl | h12
    · simp
    · rw [show (z₁ - z₂) * (z₃ - z₂) / ((z₂ - z₃) * (z₂ - z₁)) = 1 by
        field_simp [sub_ne_zero.mpr h23, sub_ne_zero.mpr h12]; ring,
        TauCeti.Polylog.blochWigner_one]
  rcases eq_or_ne z₃ z₄ with rfl | h34
  · simp [OnePoint.crossRatio_of_not_pairwise_ne]
  rcases eq_or_ne z₁ z₄ with rfl | h14
  · simp [OnePoint.crossRatio_fourth_eq_third]
  rw [OnePoint.crossRatio_coe h23 h24 h34 h14, blochWignerOnePoint_coe]; congr 2; ring

/-- Degenerate tetrahedra have zero volume whenever the vertex map is not injective. -/
theorem idealTetraVolume_eq_zero_of_not_injective {z : Fin 4 → OnePoint ℂ}
    (hz : ¬ Function.Injective z) : idealTetraVolume (z 0) (z 1) (z 2) (z 3) = 0 := by
  rw [Function.Injective] at hz; push Not at hz; obtain ⟨i, j, hij, hne⟩ := hz
  rw [idealTetraVolume_def]
  by_cases h234 : z 1 ≠ z 2 ∧ z 1 ≠ z 3 ∧ z 2 ≠ z 3
  · fin_cases i <;> fin_cases j <;> simp_all [OnePoint.crossRatio_fourth_eq_first,
      OnePoint.crossRatio_fourth_eq_second, OnePoint.crossRatio_fourth_eq_third,
      TauCeti.Polylog.blochWigner_zero, TauCeti.Polylog.blochWigner_one]
  · rw [OnePoint.crossRatio_of_not_pairwise_ne _ h234, blochWignerOnePoint_infty]

private lemma idealTetraVolume_of_eq (z : Fin 4 → OnePoint ℂ) {i j : Fin 4} (hij : i ≠ j)
    (heq : z i = z j) : idealTetraVolume (z 0) (z 1) (z 2) (z 3) = 0 :=
  idealTetraVolume_eq_zero_of_not_injective fun h ↦ hij (h heq)

@[simp] theorem idealTetraVolume_self_fst_snd (a c d : OnePoint ℂ) : idealTetraVolume a a c d = 0 :=
  idealTetraVolume_of_eq ![a, a, c, d] (i := 0) (j := 1) (by decide) rfl

@[simp] theorem idealTetraVolume_self_fst_thd (a b d : OnePoint ℂ) : idealTetraVolume a b a d = 0 :=
  idealTetraVolume_of_eq ![a, b, a, d] (i := 0) (j := 2) (by decide) rfl

@[simp] theorem idealTetraVolume_self_fst_fth (a b c : OnePoint ℂ) : idealTetraVolume a b c a = 0 :=
  idealTetraVolume_of_eq ![a, b, c, a] (i := 0) (j := 3) (by decide) rfl

@[simp] theorem idealTetraVolume_self_snd_thd (a b d : OnePoint ℂ) : idealTetraVolume a b b d = 0 :=
  idealTetraVolume_of_eq ![a, b, b, d] (i := 1) (j := 2) (by decide) rfl

@[simp] theorem idealTetraVolume_self_snd_fth (a b c : OnePoint ℂ) : idealTetraVolume a b c b = 0 :=
  idealTetraVolume_of_eq ![a, b, c, b] (i := 1) (j := 3) (by decide) rfl

@[simp] theorem idealTetraVolume_self_thd_fth (a b c : OnePoint ℂ) : idealTetraVolume a b c c = 0 :=
  idealTetraVolume_of_eq ![a, b, c, c] (i := 2) (j := 3) (by decide) rfl

/-- Full `PGL(2, ℂ)` Möbius invariance of ideal hyperbolic tetrahedron volume. -/
@[simp, grind =]
theorem idealTetraVolume_smul (g : PGL(2, ℂ)) (z₁ z₂ z₃ z₄ : OnePoint ℂ) :
    idealTetraVolume (g • z₁) (g • z₂) (g • z₃) (g • z₄) = idealTetraVolume z₁ z₂ z₃ z₄ := by
  simp [idealTetraVolume_def]

/-- `GL(2, ℂ)` Möbius invariance of ideal hyperbolic tetrahedron volume. -/
@[simp, grind =]
theorem idealTetraVolume_gl_smul (g : Matrix.GeneralLinearGroup (Fin 2) ℂ)
    (z₁ z₂ z₃ z₄ : OnePoint ℂ) :
    idealTetraVolume (g • z₁) (g • z₂) (g • z₃) (g • z₄) = idealTetraVolume z₁ z₂ z₃ z₄ := by
  simp [idealTetraVolume_def]

/-- Full `PSL(2, ℂ)` orientation-preserving isometry invariance of ideal tetrahedron volume. -/
@[simp, grind =]
theorem idealTetraVolume_psl_smul (g : PSL(2, ℂ)) (z₁ z₂ z₃ z₄ : OnePoint ℂ) :
    idealTetraVolume (g • z₁) (g • z₂) (g • z₃) (g • z₄) = idealTetraVolume z₁ z₂ z₃ z₄ := by
  simp [idealTetraVolume_def]

/-- Orientation reversal under complex conjugation on the Riemann sphere `OnePoint ℂ`. -/
@[simp, grind =]
theorem idealTetraVolume_conj (z₁ z₂ z₃ z₄ : OnePoint ℂ) :
    idealTetraVolume (OnePoint.map (starRingEnd ℂ) z₁) (OnePoint.map (starRingEnd ℂ) z₂)
        (OnePoint.map (starRingEnd ℂ) z₃) (OnePoint.map (starRingEnd ℂ) z₄) =
      -idealTetraVolume z₁ z₂ z₃ z₄ := by simp [idealTetraVolume_def, crossRatio_map_conj]

/-- Orientation reversal under inversion in the unit circle (`OnePoint.unitCircleInversion`). -/
@[simp, grind =]
theorem idealTetraVolume_unitCircleInversion (z₁ z₂ z₃ z₄ : OnePoint ℂ) :
    idealTetraVolume (OnePoint.unitCircleInversion z₁) (OnePoint.unitCircleInversion z₂)
        (OnePoint.unitCircleInversion z₃) (OnePoint.unitCircleInversion z₄) =
      -idealTetraVolume z₁ z₂ z₃ z₄ := by
  let g : Matrix.GeneralLinearGroup (Fin 2) ℂ := Matrix.GeneralLinearGroup.mkOfDetNeZero
    (Matrix.of fun i j : Fin 2 ↦ if i = j then (0 : ℂ) else 1) (by simp [Matrix.det_fin_two])
  have hinv : ∀ x : OnePoint ℂ,
      OnePoint.unitCircleInversion x = g • OnePoint.map (starRingEnd ℂ) x := fun x ↦ by
    induction x using OnePoint.rec with
    | infty => rw [OnePoint.unitCircleInversion_infty, OnePoint.map_infty,
        OnePoint.smul_infty_eq_ite]; simp [g]
    | coe z =>
      rcases eq_or_ne z 0 with rfl | hz0
      · rw [OnePoint.unitCircleInversion_zero, OnePoint.map_some, OnePoint.smul_some_eq_ite]
        simp [g]
      · rw [OnePoint.unitCircleInversion_coe hz0, OnePoint.map_some, OnePoint.smul_some_eq_ite]
        simp [g, show starRingEnd ℂ z ≠ 0 by simpa using hz0]
  simp_rw [hinv]; rw [idealTetraVolume_gl_smul, idealTetraVolume_conj]

private lemma crossRatio_ne_zero_one_infty_of_pairwise {z₁ z₂ z₃ z₄ : OnePoint ℂ}
    (h : Function.Injective ![z₁, z₂, z₃, z₄]) :
    ∃ w : ℂ, w ≠ 0 ∧ w ≠ 1 ∧ OnePoint.crossRatio z₂ z₃ z₄ z₁ = (w : OnePoint ℂ) := by
  have hmem := OnePoint.crossRatio_mem_compl ⟨![z₂, z₃, z₄, z₁], fun i j hij ↦ by
    have hij' : (![z₁, z₂, z₃, z₄] (![1, 2, 3, 0] i)) =
        (![z₁, z₂, z₃, z₄] (![1, 2, 3, 0] j)) := by fin_cases i <;> fin_cases j <;> simp_all
    have := h hij'; fin_cases i <;> fin_cases j <;> simp_all⟩
  simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hmem
  rcases hmem with ⟨h0, h1, hinf⟩
  induction hcr : OnePoint.crossRatio z₂ z₃ z₄ z₁ using OnePoint.rec with
  | infty => exact absurd hcr hinf
  | coe w => exact ⟨w, fun hw ↦ by subst hw; exact h0 hcr, fun hw ↦ by subst hw; exact h1 hcr, rfl⟩

private lemma idealTetraVolume_swap_of_not_injective {z z' : Fin 4 → OnePoint ℂ}
    (σ : Equiv.Perm (Fin 4)) (heq : z' = z ∘ σ) (hinj : ¬ Function.Injective z) :
    idealTetraVolume (z' 0) (z' 1) (z' 2) (z' 3) = -idealTetraVolume (z 0) (z 1) (z 2) (z 3) := by
  rw [idealTetraVolume_eq_zero_of_not_injective hinj, idealTetraVolume_eq_zero_of_not_injective
    (heq ▸ fun hz ↦ hinj (by simpa [Function.comp_def] using hz.comp σ.symm.injective)), neg_zero]

/-- Swapping the first two ideal vertices negates `idealTetraVolume`. -/
theorem idealTetraVolume_swap₁₂ (z₁ z₂ z₃ z₄ : OnePoint ℂ) :
    idealTetraVolume z₂ z₁ z₃ z₄ = -idealTetraVolume z₁ z₂ z₃ z₄ := by
  by_cases hinj : Function.Injective ![z₁, z₂, z₃, z₄]
  · obtain ⟨w, _, hw1, hcr⟩ := crossRatio_ne_zero_one_infty_of_pairwise hinj
    rw [idealTetraVolume_def, idealTetraVolume_def, OnePoint.crossRatio_swap_first_fourth hcr hw1,
      hcr, blochWignerOnePoint_coe, blochWignerOnePoint_coe,
      TauCeti.Polylog.blochWigner_div_sub_one]
  · exact idealTetraVolume_swap_of_not_injective (z := ![z₁, z₂, z₃, z₄])
      (z' := ![z₂, z₁, z₃, z₄]) (Equiv.swap 0 1) (by ext i; fin_cases i <;> rfl) hinj

/-- Swapping the second and third ideal vertices negates `idealTetraVolume`. -/
theorem idealTetraVolume_swap₂₃ (z₁ z₂ z₃ z₄ : OnePoint ℂ) :
    idealTetraVolume z₁ z₃ z₂ z₄ = -idealTetraVolume z₁ z₂ z₃ z₄ := by
  by_cases hinj : Function.Injective ![z₁, z₂, z₃, z₄]
  · obtain ⟨w, _, _, hcr⟩ := crossRatio_ne_zero_one_infty_of_pairwise hinj
    rw [idealTetraVolume_def, idealTetraVolume_def, OnePoint.crossRatio_swap_first_second hcr,
      hcr, blochWignerOnePoint_coe, blochWignerOnePoint_coe, TauCeti.Polylog.blochWigner_one_sub]
  · exact idealTetraVolume_swap_of_not_injective (z := ![z₁, z₂, z₃, z₄])
      (z' := ![z₁, z₃, z₂, z₄]) (Equiv.swap 1 2) (by ext i; fin_cases i <;> rfl) hinj

/-- Swapping the third and fourth ideal vertices negates `idealTetraVolume`. -/
theorem idealTetraVolume_swap₃₄ (z₁ z₂ z₃ z₄ : OnePoint ℂ) :
    idealTetraVolume z₁ z₂ z₄ z₃ = -idealTetraVolume z₁ z₂ z₃ z₄ := by
  by_cases hinj : Function.Injective ![z₁, z₂, z₃, z₄]
  · obtain ⟨w, _, hw1, hcr⟩ := crossRatio_ne_zero_one_infty_of_pairwise hinj
    rw [idealTetraVolume_def, idealTetraVolume_def, OnePoint.crossRatio_swap_second_third hcr hw1,
      hcr, blochWignerOnePoint_coe, blochWignerOnePoint_coe,
      TauCeti.Polylog.blochWigner_div_sub_one]
  · exact idealTetraVolume_swap_of_not_injective (z := ![z₁, z₂, z₃, z₄])
      (z' := ![z₁, z₂, z₄, z₃]) (Equiv.swap 2 3) (by ext i; fin_cases i <;> rfl) hinj

private lemma idealTetraVolume_swap (z : Fin 4 → OnePoint ℂ) {i j : Fin 4} (hij : i ≠ j) :
    idealTetraVolume (z (Equiv.swap i j 0)) (z (Equiv.swap i j 1))
        (z (Equiv.swap i j 2)) (z (Equiv.swap i j 3)) =
      -idealTetraVolume (z 0) (z 1) (z 2) (z 3) := by
  have h13 : ∀ a b c d, idealTetraVolume c b a d = -idealTetraVolume a b c d := fun a b c d ↦ by
    rw [idealTetraVolume_swap₁₂, idealTetraVolume_swap₂₃, idealTetraVolume_swap₁₂]; ring
  have h14 : ∀ a b c d, idealTetraVolume d b c a = -idealTetraVolume a b c d := fun a b c d ↦ by
    rw [idealTetraVolume_swap₃₄, h13, idealTetraVolume_swap₃₄]; ring
  have h24 : ∀ a b c d, idealTetraVolume a d c b = -idealTetraVolume a b c d := fun a b c d ↦ by
    rw [idealTetraVolume_swap₂₃, idealTetraVolume_swap₃₄, idealTetraVolume_swap₂₃]; ring
  fin_cases i <;> fin_cases j <;> first
    | exact absurd rfl hij | exact idealTetraVolume_swap₁₂ _ _ _ _
    | exact idealTetraVolume_swap₂₃ _ _ _ _ | exact idealTetraVolume_swap₃₄ _ _ _ _
    | exact h13 _ _ _ _ | exact h14 _ _ _ _ | exact h24 _ _ _ _

/-- Full $S_4$ alternating symmetry of ideal hyperbolic tetrahedron volume for every
permutation `σ : Equiv.Perm (Fin 4)`. -/
theorem idealTetraVolume_perm (z : Fin 4 → OnePoint ℂ) (σ : Equiv.Perm (Fin 4)) :
    idealTetraVolume (z (σ 0)) (z (σ 1)) (z (σ 2)) (z (σ 3)) =
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * idealTetraVolume (z 0) (z 1) (z 2) (z 3) := by
  induction σ using Equiv.Perm.swap_induction_on' with
  | one => simp
  | mul_swap f x y hxy ih =>
    simp_rw [show ∀ k : Fin 4, z ((f * Equiv.swap x y) k) =
      (fun i ↦ z (f i)) (Equiv.swap x y k) from fun _ ↦ rfl]
    rw [idealTetraVolume_swap (fun i ↦ z (f i)) hxy, ih, Equiv.Perm.sign_mul,
      Equiv.Perm.sign_swap hxy]
    push_cast; ring

/-- Strict upper-half-plane positivity for normalized ideal tetrahedra `(z, 0, 1, ∞)`. -/
theorem idealTetraVolume_pos_iff_im_pos (z : ℂ) :
    0 < idealTetraVolume (z : OnePoint ℂ) ((0 : ℂ) : OnePoint ℂ) ((1 : ℂ) : OnePoint ℂ) ∞ ↔
      0 < z.im := by
  rw [idealTetraVolume_coe_zero_one_infty, TauCeti.Polylog.blochWigner_pos_iff]

/-- Strict lower-half-plane negativity for normalized ideal tetrahedra `(z, 0, 1, ∞)`. -/
theorem idealTetraVolume_neg_iff_im_neg (z : ℂ) :
    idealTetraVolume (z : OnePoint ℂ) ((0 : ℂ) : OnePoint ℂ) ((1 : ℂ) : OnePoint ℂ) ∞ < 0 ↔
      z.im < 0 := by
  rw [idealTetraVolume_coe_zero_one_infty, TauCeti.Polylog.blochWigner_neg_iff]

/-- Coplanarity / real-cross-ratio vanishing criterion for `(z, 0, 1, ∞)`. -/
theorem idealTetraVolume_eq_zero_iff_im_eq_zero (z : ℂ) :
    idealTetraVolume (z : OnePoint ℂ) ((0 : ℂ) : OnePoint ℂ) ((1 : ℂ) : OnePoint ℂ) ∞ = 0 ↔
      z.im = 0 := by
  rw [idealTetraVolume_coe_zero_one_infty, TauCeti.Polylog.blochWigner_eq_zero_iff]

/-- Sharp global bound $|V(z_1, z_2, z_3, z_4)| \le 3\,\Lambda(\pi/3)$ on any ideal tetrahedron. -/
theorem abs_idealTetraVolume_le (z₁ z₂ z₃ z₄ : OnePoint ℂ) :
    |idealTetraVolume z₁ z₂ z₃ z₄| ≤ 3 * lobachevsky (Real.pi / 3) := by
  rw [idealTetraVolume_def]
  induction OnePoint.crossRatio z₂ z₃ z₄ z₁ using OnePoint.rec with
  | infty => rw [blochWignerOnePoint_infty, abs_zero]; linarith [lobachevsky_pi_div_three_pos]
  | coe w => exact TauCeti.Polylog.abs_blochWigner_le_three_mul_lobachevsky_pi_div_three w

/-- Regular ideal tetrahedron volume achieved at `z = exp(iπ/3)`. -/
theorem idealTetraVolume_regular_eq :
    idealTetraVolume (Complex.exp ((Real.pi / 3 : ℝ) * Complex.I) : OnePoint ℂ)
      ((0 : ℂ) : OnePoint ℂ) ((1 : ℂ) : OnePoint ℂ) ∞ = 3 * lobachevsky (Real.pi / 3) := by
  rw [idealTetraVolume_coe_zero_one_infty, TauCeti.Polylog.blochWigner_exp_pi_div_three_mul_I]

/-- Concrete positive witness: the regular ideal tetrahedron has strictly positive volume. -/
theorem idealTetraVolume_regular_pos :
    0 < idealTetraVolume (Complex.exp ((Real.pi / 3 : ℝ) * Complex.I) : OnePoint ℂ)
      ((0 : ℂ) : OnePoint ℂ) ((1 : ℂ) : OnePoint ℂ) ∞ := by
  rw [idealTetraVolume_regular_eq]; exact mul_pos (by norm_num) lobachevsky_pi_div_three_pos

/-- Concrete positive witness at `(i, 0, 1, ∞)`. -/
theorem idealTetraVolume_I_pos :
    0 < idealTetraVolume (Complex.I : OnePoint ℂ) ((0 : ℂ) : OnePoint ℂ)
      ((1 : ℂ) : OnePoint ℂ) ∞ := by
  rw [idealTetraVolume_coe_zero_one_infty]; exact TauCeti.Polylog.blochWigner_I_pos

/-- Concrete negative witness at `(-i, 0, 1, ∞)`. -/
theorem idealTetraVolume_neg_I_neg :
    idealTetraVolume ((-Complex.I : ℂ) : OnePoint ℂ) ((0 : ℂ) : OnePoint ℂ)
      ((1 : ℂ) : OnePoint ℂ) ∞ < 0 := by
  rw [idealTetraVolume_coe_zero_one_infty]; exact TauCeti.Polylog.blochWigner_neg_I_neg

/-- Coplanar real vertices give zero ideal tetrahedron volume. -/
theorem idealTetraVolume_real_eq_zero (x₁ x₂ x₃ x₄ : ℝ) :
    idealTetraVolume ((x₁ : ℂ) : OnePoint ℂ) ((x₂ : ℂ) : OnePoint ℂ)
      ((x₃ : ℂ) : OnePoint ℂ) ((x₄ : ℂ) : OnePoint ℂ) = 0 := by
  rw [idealTetraVolume_coe, show (((x₁ : ℂ) - (x₂ : ℂ)) * ((x₃ : ℂ) - (x₄ : ℂ)) /
      (((x₂ : ℂ) - (x₃ : ℂ)) * ((x₄ : ℂ) - (x₁ : ℂ)))) =
      ((((x₁ - x₂) * (x₃ - x₄) / ((x₂ - x₃) * (x₄ - x₁)) : ℝ) : ℂ)) by push_cast; rfl,
    TauCeti.Polylog.blochWigner_ofReal]

end HyperbolicSurface

/-! ### 4. Gieseking's Constant, Cyclic Cross-Ratios, and Unique Maximizer -/

namespace PaperLib.Geometry.HyperbolicPolyhedra

open HyperbolicSurface TauCeti.Polylog

/-- **Gieseking's constant**, the volume `3 * Λ(π / 3)` of the regular ideal hyperbolic
tetrahedron. -/
@[expose] noncomputable def giesekingConstant : ℝ :=
  3 * lobachevsky (Real.pi / 3)

/-- Definitional unfolding of `giesekingConstant`. -/
theorem giesekingConstant_def :
    giesekingConstant = 3 * lobachevsky (Real.pi / 3) := rfl

/-- Strict positivity of Gieseking's constant: `0 < giesekingConstant`. -/
theorem giesekingConstant_pos : 0 < giesekingConstant :=
  mul_pos (by norm_num) lobachevsky_pi_div_three_pos

/-- Exact relation `giesekingConstant = 2 * Λ(π / 6)` connecting Gieseking's constant and the
global maximum of the Lobachevsky function. -/
theorem giesekingConstant_eq_two_mul_lobachevsky_pi_div_six :
    giesekingConstant = 2 * lobachevsky (Real.pi / 6) := by
  rw [giesekingConstant_def, two_mul_lobachevsky_pi_div_six_eq]

/-- Milnor angle-sum hyperbolic volume `Λ(arg z) + Λ(arg (1 - z⁻¹)) + Λ(arg ((1 - z)⁻¹))` of an
ideal tetrahedron with cross-ratio `z : ℂ`. -/
@[expose] noncomputable def idealTetraAngleVolume (z : ℂ) : ℝ :=
  lobachevsky (Complex.arg z) + lobachevsky (Complex.arg (1 - z⁻¹)) +
    lobachevsky (Complex.arg (1 - z)⁻¹)

/-- Definitional unfolding of `idealTetraAngleVolume`. -/
theorem idealTetraAngleVolume_def (z : ℂ) :
    idealTetraAngleVolume z =
      lobachevsky (Complex.arg z) + lobachevsky (Complex.arg (1 - z⁻¹)) +
        lobachevsky (Complex.arg (1 - z)⁻¹) := rfl

/-- Identification of the Milnor angle-sum volume `idealTetraAngleVolume z` with the
Bloch–Wigner dilogarithm `blochWigner z` for all `z : ℂ`. -/
theorem idealTetraAngleVolume_eq_blochWigner (z : ℂ) :
    idealTetraAngleVolume z = blochWigner z :=
  (blochWigner_eq_lobachevsky_arg z).symm

/-- Second cyclic cross-ratio parameter $z' = (1 - z)^{-1}$ of an ideal tetrahedron. -/
@[expose] noncomputable def crossRatioPrime (z : ℂ) : ℂ :=
  (1 - z)⁻¹

/-- Definitional unfolding of `crossRatioPrime`. -/
theorem crossRatioPrime_def (z : ℂ) : crossRatioPrime z = (1 - z)⁻¹ := rfl

/-- Third cyclic cross-ratio parameter $z'' = 1 - z^{-1}$ of an ideal tetrahedron. -/
@[expose] noncomputable def crossRatioDoublePrime (z : ℂ) : ℂ :=
  1 - z⁻¹

/-- Definitional unfolding of `crossRatioDoublePrime`. -/
theorem crossRatioDoublePrime_def (z : ℂ) : crossRatioDoublePrime z = 1 - z⁻¹ := rfl

/-- For `z ≠ 0`, `(z - 1) / z = crossRatioDoublePrime z`. -/
theorem sub_one_div_eq_crossRatioDoublePrime {z : ℂ} (hz : z ≠ 0) :
    (z - 1) / z = crossRatioDoublePrime z := by
  rw [crossRatioDoublePrime_def]; field_simp [hz]

private lemma one_sub_ne_zero_of_ne_one {z : ℂ} (hz1 : z ≠ 1) : 1 - z ≠ 0 :=
  sub_ne_zero.mpr hz1.symm

/-- Nonvanishing of `crossRatioPrime z` for `z ≠ 1`. -/
theorem crossRatioPrime_ne_zero {z : ℂ} (hz1 : z ≠ 1) : crossRatioPrime z ≠ 0 :=
  crossRatioPrime_def z ▸ inv_ne_zero (one_sub_ne_zero_of_ne_one hz1)

/-- Nonvanishing of `crossRatioDoublePrime z` for `z ≠ 0` and `z ≠ 1`. -/
theorem crossRatioDoublePrime_ne_zero {z : ℂ} (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    crossRatioDoublePrime z ≠ 0 := by
  rw [← sub_one_div_eq_crossRatioDoublePrime hz0]
  exact div_ne_zero (sub_ne_zero.mpr hz1) hz0

/-- Imaginary part formula `(crossRatioPrime z).im = z.im / Complex.normSq (1 - z)`. -/
theorem crossRatioPrime_im_eq (z : ℂ) :
    (crossRatioPrime z).im = z.im / Complex.normSq (1 - z) := by
  simp [crossRatioPrime_def, Complex.inv_im]

/-- Imaginary part formula `(crossRatioDoublePrime z).im = z.im / Complex.normSq z`. -/
theorem crossRatioDoublePrime_im_eq (z : ℂ) :
    (crossRatioDoublePrime z).im = z.im / Complex.normSq z := by
  simp [crossRatioDoublePrime_def, Complex.inv_im]; ring

private lemma arg_pos_and_lt_pi_of_im_pos {z : ℂ} (hz : 0 < z.im) :
    Complex.arg z ∈ Set.Ioo 0 Real.pi :=
  ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr hz.le) fun h ↦ by
      linarith [(Complex.arg_eq_zero_iff.mp h.symm).2],
    Complex.arg_lt_pi_iff.mpr (Or.inr hz.ne')⟩

/-- Algebraic triple product `z * z' * z'' = -1`, reciprocal-sum relations, upper-half-plane
preservation, Milnor angle-sum identity, and Lobachevsky decomposition for an ideal hyperbolic
tetrahedron with shape parameter `z ∈ ℂ \ {0, 1}`. -/
theorem idealTetrahedron_crossRatio_tripleProd {z : ℂ} (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    (z * crossRatioPrime z * crossRatioDoublePrime z = -1) ∧
    (z⁻¹ + crossRatioDoublePrime z = 1 ∧
      (crossRatioPrime z)⁻¹ + z = 1 ∧
      (crossRatioDoublePrime z)⁻¹ + crossRatioPrime z = 1) ∧
    ((0 < z.im ↔ 0 < (crossRatioPrime z).im) ∧
      (0 < z.im ↔ 0 < (crossRatioDoublePrime z).im)) ∧
    (0 < z.im →
      Complex.arg z + Complex.arg (crossRatioPrime z) +
          Complex.arg (crossRatioDoublePrime z) = Real.pi ∧
        Complex.arg z ∈ Set.Ioo 0 Real.pi ∧
        Complex.arg (crossRatioPrime z) ∈ Set.Ioo 0 Real.pi ∧
        Complex.arg (crossRatioDoublePrime z) ∈ Set.Ioo 0 Real.pi ∧
        HyperbolicSurface.idealTetraVolume (z : OnePoint ℂ) ((0 : ℂ) : OnePoint ℂ)
            ((1 : ℂ) : OnePoint ℂ) ∞ = TauCeti.Polylog.blochWigner z ∧
          idealTetraAngleVolume z =
            HyperbolicSurface.lobachevsky (Complex.arg z) +
              HyperbolicSurface.lobachevsky (Complex.arg (crossRatioDoublePrime z)) +
              HyperbolicSurface.lobachevsky (Complex.arg (crossRatioPrime z))) := by
  have h1z : 1 - z ≠ 0 := one_sub_ne_zero_of_ne_one hz1
  have hns1 : 0 < Complex.normSq (1 - z) := Complex.normSq_pos.mpr h1z
  have hns0 : 0 < Complex.normSq z := Complex.normSq_pos.mpr hz0
  refine ⟨?_, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, fun him ↦ ?_⟩
  · rw [crossRatioPrime_def, crossRatioDoublePrime_def]; field_simp [hz0, h1z]; ring
  · rw [crossRatioDoublePrime_def]; ring
  · rw [crossRatioPrime_def, inv_inv]; ring
  · rw [crossRatioPrime_def, crossRatioDoublePrime_def]; field_simp [hz0, h1z]; ring
  · rw [crossRatioPrime_im_eq, div_pos_iff]
    exact ⟨fun h ↦ Or.inl ⟨h, hns1⟩, fun h ↦ by rcases h with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith⟩
  · rw [crossRatioDoublePrime_im_eq, div_pos_iff]
    exact ⟨fun h ↦ Or.inl ⟨h, hns0⟩, fun h ↦ by rcases h with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith⟩
  · have him1 : 0 < (crossRatioPrime z).im := by
      rw [crossRatioPrime_im_eq]; exact div_pos him hns1
    have him2 : 0 < (crossRatioDoublePrime z).im := by
      rw [crossRatioDoublePrime_im_eq]; exact div_pos him hns0
    have harg := arg_add_arg_one_sub_inv_add_arg_inv_one_sub him
    refine ⟨?_, arg_pos_and_lt_pi_of_im_pos him, arg_pos_and_lt_pi_of_im_pos him1,
      arg_pos_and_lt_pi_of_im_pos him2, idealTetraVolume_coe_zero_one_infty z, ?_⟩
    · rw [crossRatioPrime_def, crossRatioDoublePrime_def]; linarith
    · rw [idealTetraAngleVolume_def, crossRatioPrime_def, crossRatioDoublePrime_def]

/-- Real part of `exp(i π / 3)` equals `1 / 2`. -/
theorem exp_pi_div_three_re :
    (Complex.exp ((Real.pi / 3 : ℝ) * Complex.I)).re = 1 / 2 := by
  rw [Complex.exp_ofReal_mul_I_re, Real.cos_pi_div_three]

/-- Imaginary part of `exp(i π / 3)` equals `√3 / 2`. -/
theorem exp_pi_div_three_im :
    (Complex.exp ((Real.pi / 3 : ℝ) * Complex.I)).im = Real.sqrt 3 / 2 := by
  rw [Complex.exp_ofReal_mul_I_im, Real.sin_pi_div_three]

/-- Positivity of the imaginary part of `exp(i π / 3)`. -/
theorem exp_pi_div_three_im_pos :
    0 < (Complex.exp ((Real.pi / 3 : ℝ) * Complex.I)).im := by
  rw [exp_pi_div_three_im]; exact div_pos (Real.sqrt_pos.mpr (by norm_num)) two_pos

/-- Minimal polynomial identity `(exp(i π / 3)) ^ 2 - exp(i π / 3) + 1 = 0`. -/
theorem exp_pi_div_three_sq_sub_add_one :
    let z₀ := Complex.exp ((Real.pi / 3 : ℝ) * Complex.I)
    z₀ ^ 2 - z₀ + 1 = 0 := by
  intro z₀; apply Complex.ext
  · simp only [z₀, sq, Complex.add_re, Complex.sub_re, Complex.mul_re,
      exp_pi_div_three_re, exp_pi_div_three_im, Complex.one_re, Complex.zero_re]
    have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num); nlinarith
  · simp only [z₀, sq, Complex.add_im, Complex.sub_im, Complex.mul_im,
      exp_pi_div_three_re, exp_pi_div_three_im, Complex.one_im, Complex.zero_im]; ring

/-- Principal argument of `exp(i π / 3)` equals `π / 3`. -/
theorem arg_exp_pi_div_three :
    Complex.arg (Complex.exp ((Real.pi / 3 : ℝ) * Complex.I)) = Real.pi / 3 := by
  rw [Complex.arg_exp_mul_I]
  exact toIocMod_eq_self Real.two_pi_pos |>.mpr
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

private lemma ne_zero_of_im_pos {z : ℂ} (hz : 0 < z.im) : z ≠ 0 :=
  fun h ↦ by simp [h] at hz

private lemma ne_one_of_im_pos {z : ℂ} (hz : 0 < z.im) : z ≠ 1 :=
  fun h ↦ by have him := congrArg Complex.im h; simp at him; linarith

private lemma eq_exp_pi_div_three_of_arg_eq {z : ℂ} (hz : 0 < z.im)
    (ha1 : Complex.arg z = Real.pi / 3)
    (ha2 : Complex.arg (crossRatioPrime z) = Real.pi / 3) :
    z = Complex.exp ((Real.pi / 3 : ℝ) * Complex.I) := by
  have him_re : ∀ v : ℂ, v ≠ 0 → Complex.arg v = Real.pi / 3 → v.im = Real.sqrt 3 * v.re :=
    fun v hv0 hva ↦ by
      have hre : v.re = (1 / 2 : ℝ) * ‖v‖ :=
        (div_eq_iff (norm_ne_zero_iff.mpr hv0)).mp
          (by rw [← Complex.cos_arg hv0, hva, Real.cos_pi_div_three])
      have him : v.im = (Real.sqrt 3 / 2) * ‖v‖ :=
        (div_eq_iff (norm_ne_zero_iff.mpr hv0)).mp
          (by rw [← Complex.sin_arg v, hva, Real.sin_pi_div_three])
      rw [him, hre]; ring
  have hz0 : z ≠ 0 := ne_zero_of_im_pos hz
  have hz1 : z ≠ 1 := ne_one_of_im_pos hz
  have hrel1 := him_re z hz0 ha1
  have hrel2 := him_re (crossRatioPrime z) (crossRatioPrime_ne_zero hz1) ha2
  have hns : Complex.normSq (1 - z) ≠ 0 :=
    (Complex.normSq_pos.mpr (one_sub_ne_zero_of_ne_one hz1)).ne'
  have hu_re : (crossRatioPrime z).re = (1 - z.re) / Complex.normSq (1 - z) := by
    simp [crossRatioPrime_def, Complex.inv_re]
  rw [crossRatioPrime_im_eq, hu_re, mul_div_assoc', div_eq_div_iff hns hns] at hrel2
  have hrel2' : z.im = Real.sqrt 3 * (1 - z.re) := mul_right_cancel₀ hns hrel2
  have hre_eq : z.re = 1 / 2 := by
    rcases mul_eq_zero.mp (by linarith : Real.sqrt 3 * (2 * z.re - 1) = 0) with h0 | h0
    · exact ((Real.sqrt_pos.mpr (by norm_num)).ne' h0).elim
    · linarith
  exact Complex.ext (hre_eq.trans exp_pi_div_three_re.symm)
    ((by rw [hrel1, hre_eq]; ring : z.im = Real.sqrt 3 / 2).trans exp_pi_div_three_im.symm)

private lemma lobachevsky_lt_pi_div_six_of_mem_Icc {θ : ℝ}
    (hθ : θ ∈ Set.Icc 0 (Real.pi / 2)) (hne : θ ≠ Real.pi / 6) :
    lobachevsky θ < lobachevsky (Real.pi / 6) := by
  refine lt_of_le_of_ne (lobachevsky_le_lobachevsky_pi_div_six θ) fun heq ↦ ?_
  have hsc := strictConcaveOn_lobachevsky.2 hθ
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hne
    (show (0 : ℝ) < 1 / 2 by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
  have hmid_le := lobachevsky_le_lobachevsky_pi_div_six
    ((1 / 2 : ℝ) • θ + (1 / 2 : ℝ) • (Real.pi / 6))
  simp only [smul_eq_mul] at hsc hmid_le
  linarith

private lemma lt_pi_div_two_of_lobachevsky_sum_eq {u v w : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hsum : u + v + w = Real.pi)
    (hL : lobachevsky u + lobachevsky v + lobachevsky w = 2 * lobachevsky (Real.pi / 6)) :
    w < Real.pi / 2 := by
  by_contra! hw
  have hu_le := lobachevsky_le_lobachevsky_pi_div_six u
  have hv_le := lobachevsky_le_lobachevsky_pi_div_six v
  have hw_le : lobachevsky w ≤ 0 := by
    rcases eq_or_lt_of_le hw with rfl | hgt
    · simp
    · exact (lobachevsky_neg_of_mem_Ioo ⟨hgt, by linarith⟩).le
  have hw_eq : w = Real.pi / 2 := by
    by_contra hne
    have hgt : Real.pi / 2 < w := lt_of_le_of_ne hw (Ne.symm hne)
    linarith [lobachevsky_neg_of_mem_Ioo ⟨hgt, by linarith⟩]
  have hu_eq : u = Real.pi / 6 := by
    by_contra hne
    linarith [lobachevsky_lt_pi_div_six_of_mem_Icc ⟨hu.le, by linarith⟩ hne]
  have hv_eq : v = Real.pi / 6 := by
    by_contra hne
    linarith [lobachevsky_lt_pi_div_six_of_mem_Icc ⟨hv.le, by linarith⟩ hne]
  linarith [Real.pi_pos]

/-- Uniqueness of the regular ideal tetrahedron as the global maximizer of the Bloch–Wigner
dilogarithm: `blochWigner z = 3 * Λ(π / 3) ↔ z = exp(i π / 3)`. -/
theorem blochWigner_eq_three_mul_lobachevsky_pi_div_three_iff (z : ℂ) :
    blochWigner z = 3 * lobachevsky (Real.pi / 3) ↔
      z = Complex.exp ((Real.pi / 3 : ℝ) * Complex.I) := by
  refine ⟨fun hbw ↦ ?_, fun h ↦ h ▸ blochWigner_exp_pi_div_three_mul_I⟩
  have hpos : 0 < blochWigner z := by
    rw [hbw]; exact mul_pos (by norm_num) lobachevsky_pi_div_three_pos
  have hz : 0 < z.im := (blochWigner_pos_iff z).mp hpos
  obtain ⟨_, _, _, hdata⟩ := idealTetrahedron_crossRatio_tripleProd
    (ne_zero_of_im_pos hz) (ne_one_of_im_pos hz)
  obtain ⟨hsum_arg, ha_ioo, hb_ioo, hc_ioo, _, _⟩ := hdata hz
  set a := Complex.arg z
  set b := Complex.arg (crossRatioPrime z)
  set c := Complex.arg (crossRatioDoublePrime z)
  have hsum : a + b + c = Real.pi := hsum_arg
  have hL : lobachevsky a + lobachevsky b + lobachevsky c = 2 * lobachevsky (Real.pi / 6) := by
    have hbw' := blochWigner_eq_lobachevsky_arg z
    rw [← crossRatioDoublePrime_def, ← crossRatioPrime_def] at hbw'
    linarith [two_mul_lobachevsky_pi_div_six_eq]
  have ha_mem : a ∈ Set.Icc 0 (Real.pi / 2) :=
    ⟨ha_ioo.1.le, (lt_pi_div_two_of_lobachevsky_sum_eq hb_ioo.1 hc_ioo.1 (by linarith)
      (by linarith)).le⟩
  have hb_mem : b ∈ Set.Icc 0 (Real.pi / 2) :=
    ⟨hb_ioo.1.le, (lt_pi_div_two_of_lobachevsky_sum_eq ha_ioo.1 hc_ioo.1 (by linarith)
      (by linarith)).le⟩
  have hc_mem : c ∈ Set.Icc 0 (Real.pi / 2) :=
    ⟨hc_ioo.1.le, (lt_pi_div_two_of_lobachevsky_sum_eq ha_ioo.1 hb_ioo.1 hsum hL).le⟩
  set m : ℝ := (a + c) / 2
  have hm_mem : m ∈ Set.Icc 0 (Real.pi / 2) :=
    ⟨by dsimp only [m]; linarith [ha_mem.1, hc_mem.1],
      by dsimp only [m]; linarith [ha_mem.2, hc_mem.2]⟩
  have hcomb_ac : lobachevsky a + lobachevsky c ≤ 2 * lobachevsky m := by
    have hc_ac := strictConcaveOn_lobachevsky.concaveOn.2 ha_mem hc_mem
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    rw [show (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • c = m by simp [m]; ring] at hc_ac
    simp only [smul_eq_mul] at hc_ac
    linarith
  have hcomb_mb : 2 * lobachevsky m + lobachevsky b ≤ 3 * lobachevsky (Real.pi / 3) := by
    have hc_mb := strictConcaveOn_lobachevsky.concaveOn.2 hm_mem hb_mem
      (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num)
    rw [show (2 / 3 : ℝ) • m + (1 / 3 : ℝ) • b = Real.pi / 3 by
      simp only [smul_eq_mul, m]; linarith] at hc_mb
    simp only [smul_eq_mul] at hc_mb
    linarith
  have hac_eq : a = c := by
    by_contra hne
    have hsc := strictConcaveOn_lobachevsky.2 ha_mem hc_mem hne
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    rw [show (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • c = m by simp [m]; ring] at hsc
    simp only [smul_eq_mul] at hsc
    linarith [two_mul_lobachevsky_pi_div_six_eq]
  have hmb_eq : m = b := by
    by_contra hne
    have hsc := strictConcaveOn_lobachevsky.2 hm_mem hb_mem hne
      (by norm_num : (0 : ℝ) < 2 / 3) (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num)
    rw [show (2 / 3 : ℝ) • m + (1 / 3 : ℝ) • b = Real.pi / 3 by
      simp only [smul_eq_mul, m]; linarith] at hsc
    simp only [smul_eq_mul] at hsc
    linarith [two_mul_lobachevsky_pi_div_six_eq]
  have ha_eq : a = Real.pi / 3 := by dsimp only [m] at hmb_eq; linarith
  have hb_eq : b = Real.pi / 3 := by dsimp only [m] at hmb_eq; linarith
  exact eq_exp_pi_div_three_of_arg_eq hz ha_eq hb_eq

/-- Strict positivity of `idealTetraAngleVolume z` for every `0 < z.im`. -/
theorem idealTetraAngleVolume_pos_of_im_pos {z : ℂ} (hz : 0 < z.im) :
    0 < idealTetraAngleVolume z := by
  rw [idealTetraAngleVolume_eq_blochWigner, blochWigner_pos_iff]; exact hz

/-- Global sharp upper bound `idealTetraAngleVolume z ≤ giesekingConstant` for all `z : ℂ`. -/
theorem idealTetraAngleVolume_le_giesekingConstant (z : ℂ) :
    idealTetraAngleVolume z ≤ giesekingConstant := by
  rw [idealTetraAngleVolume_eq_blochWigner, giesekingConstant_def]
  exact blochWigner_le_three_mul_lobachevsky_pi_div_three z

/-- Global unique maximizer characterization: `idealTetraAngleVolume z = giesekingConstant` if and
only if `z = Complex.exp ((Real.pi / 3 : ℝ) * Complex.I)`. -/
theorem idealTetraAngleVolume_eq_giesekingConstant_iff (z : ℂ) :
    idealTetraAngleVolume z = giesekingConstant ↔
      z = Complex.exp ((Real.pi / 3 : ℝ) * Complex.I) := by
  rw [idealTetraAngleVolume_eq_blochWigner, giesekingConstant_def]
  exact blochWigner_eq_three_mul_lobachevsky_pi_div_three_iff z

/-- Regular ideal tetrahedron evaluation of `idealTetraAngleVolume`:
`idealTetraAngleVolume (exp(i π / 3)) = giesekingConstant`. -/
theorem idealTetraAngleVolume_exp_pi_div_three_mul_I :
    idealTetraAngleVolume (Complex.exp ((Real.pi / 3 : ℝ) * Complex.I)) = giesekingConstant :=
  (idealTetraAngleVolume_eq_giesekingConstant_iff _).mpr rfl

end PaperLib.Geometry.HyperbolicPolyhedra
