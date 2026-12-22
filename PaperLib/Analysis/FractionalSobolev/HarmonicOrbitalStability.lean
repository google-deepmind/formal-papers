module

public import PaperLib.Analysis.FractionalSobolev.HarmonicActionTaylor

import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace.DiagonalNet
import TauCeti.Topology.Algebra.Module.WeakSpace.GammaConvergence
import TauCeti.Topology.Algebra.Module.WeakSpace.Semicontinuity

/-!
# Orbital Stability of Harmonic Fractional NLS Ground States

This module proves the Grillakis–Shatah–Strauss orbital stability criterion
(`d/dλ ‖u_λ‖_{L²}² < 0` implies orbital stability in `ComplexHarmonicFracSobolev E hs`) for all
`0 < s ≤ 1`, `2 < q < 2^*_s`, and `lam₀ < λ_{1,s}`, strictly under standard Lean axioms
`[propext, Classical.choice, Quot.sound]`.

## Main results

* `PaperLib.RealFracSobolev.complexHarmonicAction_coercive_near_orbit`:
  coercivity of the complex action functional `S_{λ₀}` near the `U(1)`-orbit of `u(λ₀)` when
  `d/dλ ‖u_λ‖_{L²}² < 0`.
* `PaperLib.RealFracSobolev.orbitalStable_of_neg_slope`:
  negative mass slope implies `IsHarmonicOrbitallyStable hs q (u lam₀)`.

## References

* M. Grillakis, J. Shatah, and W. Strauss, *Stability theory of solitary waves in the presence of
  symmetry, I*, J. Funct. Anal. **74** (1987), no. 1, 160–197, Theorem 2
  (doi:10.1016/0022-1236(87)90044-9).
* M. Stanislavova and A. G. Stefanov, *On the spectral stability of the harmonic-potential
  fractional Schrödinger equation*, J. Evol. Equ. **21** (2021), 671–697, Theorem 1.

*:
  * `orbitalStable_of_neg_slope`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Real Topology
open TauCeti TauCeti.RealFracSobolev

namespace PaperLib.RealFracSobolev

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ### 1. Phase Invariance and Action Coercivity Near the Ground-State Orbit -/

section ActionCoercivity

private lemma ofReal_re {s : ℝ} {hs : 0 < s} (u : HarmonicFracSobolev E hs) :
    (ComplexHarmonicFracSobolev.ofReal u).re = u := rfl

private lemma ofReal_im {s : ℝ} {hs : 0 < s} (u : HarmonicFracSobolev E hs) :
    (ComplexHarmonicFracSobolev.ofReal u).im = 0 := rfl

private lemma phaseRotate_re {s : ℝ} {hs : 0 < s} (θ : ℝ) (ψ : ComplexHarmonicFracSobolev E hs) :
    (ComplexHarmonicFracSobolev.phaseRotate θ ψ).re =
      Real.cos θ • ψ.re - Real.sin θ • ψ.im := rfl

private lemma phaseRotate_im {s : ℝ} {hs : 0 < s} (θ : ℝ) (ψ : ComplexHarmonicFracSobolev E hs) :
    (ComplexHarmonicFracSobolev.phaseRotate θ ψ).im =
      Real.sin θ • ψ.re + Real.cos θ • ψ.im := rfl

private lemma harmonicMass_le_norm_sq {s : ℝ} {hs : 0 < s} (v : HarmonicFracSobolev E hs) :
    harmonicMass v ≤ ‖v‖ ^ 2 := by
  rw [norm_sq_eq_harmonic]
  linarith [harmonicKineticEnergy_nonneg v, harmonicPotentialEnergy_nonneg v]

private lemma norm_toLp_le_norm {s : ℝ} {hs : 0 < s} (v : HarmonicFracSobolev E hs) :
    ‖v.toFracSobolev.toLp‖ ≤ ‖v‖ := by
  have hsq : ‖v.toFracSobolev.toLp‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [← harmonicMass_eq_norm_toLp_sq]
    exact harmonicMass_le_norm_sq v
  exact le_of_sq_le_sq hsq (norm_nonneg v)

private lemma complexMass_le_norm_sq {s : ℝ} {hs : 0 < s}
    (φ : ComplexHarmonicFracSobolev E hs) : φ.mass ≤ ‖φ‖ ^ 2 := by
  rw [ComplexHarmonicFracSobolev.mass_def, ComplexHarmonicFracSobolev.norm_sq_eq]
  exact add_le_add (harmonicMass_le_norm_sq φ.re) (harmonicMass_le_norm_sq φ.im)

/-- Continuity bound on the real linearized quadratic form `L_+(u₀, ·)`. -/
private lemma exists_linearizedForm_bound [Nontrivial E] {s q lam : ℝ} {hs : 0 < s}
    (hq : IsHarmonicSobolevSubcritical E s q) (u₀ : HarmonicFracSobolev E hs) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ v w : HarmonicFracSobolev E hs,
      |harmonicLinearizedForm q lam u₀ v w| ≤ K * ‖v‖ * ‖w‖ := by
  have : Fact (1 ≤ ENNReal.ofReal q) := fact_one_le_ofReal_q hq.1
  have : Fact (1 ≤ ENNReal.ofReal (conjPowerExp q)) := fact_one_le_conjPowerExp hq.1
  let B := harmonicShiftedFormCLM (E := E) hs lam
  let W := harmonicWeightPairCLM hs hq u₀
  refine ⟨‖B‖ + |q - 1| * ‖W‖, by positivity, fun v w ↦ ?_⟩
  have heq : harmonicLinearizedForm q lam u₀ v w = B v w - (q - 1) * W v w := by
    rw [harmonicLinearizedForm_def, harmonicShiftedFormCLM_apply, harmonicWeightPairCLM_apply]
  rw [heq]
  have h1 : |B v w| ≤ ‖B‖ * ‖v‖ * ‖w‖ := by
    calc |B v w| = ‖B v w‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖B v‖ * ‖w‖ := (B v).le_opNorm w
      _ ≤ (‖B‖ * ‖v‖) * ‖w‖ := mul_le_mul_of_nonneg_right (B.le_opNorm v) (norm_nonneg w)
  have h2 : |W v w| ≤ ‖W‖ * ‖v‖ * ‖w‖ := by
    calc |W v w| = ‖W v w‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖W v‖ * ‖w‖ := (W v).le_opNorm w
      _ ≤ (‖W‖ * ‖v‖) * ‖w‖ := mul_le_mul_of_nonneg_right (W.le_opNorm v) (norm_nonneg w)
  calc |B v w - (q - 1) * W v w|
      ≤ |B v w| + |(q - 1) * W v w| := abs_sub _ _
    _ = |B v w| + |q - 1| * |W v w| := by rw [abs_mul]
    _ ≤ ‖B‖ * ‖v‖ * ‖w‖ + |q - 1| * (‖W‖ * ‖v‖ * ‖w‖) :=
        add_le_add h1 (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
    _ = (‖B‖ + |q - 1| * ‖W‖) * ‖v‖ * ‖w‖ := by ring

/-- Continuity bound on the imaginary linearized quadratic form `L_-(u₀, ·)`. -/
private lemma exists_imagQuadForm_bound [Nontrivial E] {s q lam : ℝ} {hs : 0 < s}
    (hq : IsHarmonicSobolevSubcritical E s q) (u₀ : HarmonicFracSobolev E hs) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ v : HarmonicFracSobolev E hs,
      |harmonicImagQuadForm q lam u₀ v| ≤ K * ‖v‖ ^ 2 := by
  have : Fact (1 ≤ ENNReal.ofReal q) := fact_one_le_ofReal_q hq.1
  have : Fact (1 ≤ ENNReal.ofReal (conjPowerExp q)) := fact_one_le_conjPowerExp hq.1
  let B := harmonicShiftedFormCLM (E := E) hs lam
  let W := harmonicWeightPairCLM hs hq u₀
  refine ⟨‖B‖ + ‖W‖, by positivity, fun v ↦ ?_⟩
  have heq : harmonicImagQuadForm q lam u₀ v = B v v - W v v := by
    rw [harmonicImagQuadForm_def, harmonicShiftedFormCLM_apply, harmonicWeightPairCLM_apply,
      harmonicSchrodingerForm_self, harmonicMass_eq_inner_self]
    congr 1; exact integral_congr_ae (.of_forall fun x ↦ by ring)
  rw [heq]
  have h1 : |B v v| ≤ ‖B‖ * ‖v‖ ^ 2 := by
    calc |B v v| = ‖B v v‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖B v‖ * ‖v‖ := (B v).le_opNorm v
      _ ≤ (‖B‖ * ‖v‖) * ‖v‖ := mul_le_mul_of_nonneg_right (B.le_opNorm v) (norm_nonneg v)
      _ = ‖B‖ * ‖v‖ ^ 2 := by ring
  have h2 : |W v v| ≤ ‖W‖ * ‖v‖ ^ 2 := by
    calc |W v v| = ‖W v v‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖W v‖ * ‖v‖ := (W v).le_opNorm v
      _ ≤ (‖W‖ * ‖v‖) * ‖v‖ := mul_le_mul_of_nonneg_right (W.le_opNorm v) (norm_nonneg v)
      _ = ‖W‖ * ‖v‖ ^ 2 := by ring
  exact (abs_sub _ _).trans (by linarith)

/-- `L²`-phase alignment stays quantitatively close to `ofReal u₀` whenever `φ` is close to the
`U(1)`-orbit of `u₀`. -/
private lemma norm_sub_ofReal_le_of_L2_aligned {s : ℝ} {hs : 0 < s}
    {u₀ : HarmonicFracSobolev E hs} (hu₀ : u₀ ≠ 0)
    {φ : ComplexHarmonicFracSobolev E hs} {θ₀ θ : ℝ} {r : ℝ}
    (hr : r ≤ Real.sqrt (harmonicMass u₀) / 4)
    (hdist : ‖φ - ComplexHarmonicFracSobolev.phaseRotate θ₀
      (ComplexHarmonicFracSobolev.ofReal u₀)‖ ≤ r)
    (hre_nn : 0 ≤ ⟪(ComplexHarmonicFracSobolev.phaseRotate (-θ) φ).re.toFracSobolev.toLp,
      u₀.toFracSobolev.toLp⟫_ℝ)
    (him_eq : ⟪(ComplexHarmonicFracSobolev.phaseRotate (-θ) φ).im.toFracSobolev.toLp,
      u₀.toFracSobolev.toLp⟫_ℝ = 0) :
    ‖ComplexHarmonicFracSobolev.phaseRotate (-θ) φ - ComplexHarmonicFracSobolev.ofReal u₀‖ ≤
      (1 + 4 * ‖u₀‖ / Real.sqrt (harmonicMass u₀)) * r := by
  set M := harmonicMass u₀
  have hM_pos : 0 < M := harmonicMass_pos_of_ne_zero hu₀
  set sM := Real.sqrt M
  have hsM_pos : 0 < sM := Real.sqrt_pos.mpr hM_pos
  have hsM_sq : sM ^ 2 = M := Real.sq_sqrt hM_pos.le
  have hlu : ‖u₀.toFracSobolev.toLp‖ = sM := by
    have : ‖u₀.toFracSobolev.toLp‖ ^ 2 = M := (harmonicMass_eq_norm_toLp_sq u₀).symm
    rw [← Real.sqrt_sq (norm_nonneg _), this]
  set φ₀ := ComplexHarmonicFracSobolev.phaseRotate (-θ₀) φ
  set h₀ := φ₀ - ComplexHarmonicFracSobolev.ofReal u₀
  have hh₀_norm : ‖h₀‖ ≤ r := by
    have heq : h₀ = ComplexHarmonicFracSobolev.phaseRotate (-θ₀)
        (φ - ComplexHarmonicFracSobolev.phaseRotate θ₀
          (ComplexHarmonicFracSobolev.ofReal u₀)) := by
      dsimp only [h₀, φ₀]
      rw [phaseRotate_sub, phaseRotate_add_angle, neg_add_cancel, phaseRotate_zero]
    rw [heq, ComplexHarmonicFracSobolev.norm_phaseRotate]
    exact hdist
  have hr_nn : 0 ≤ r := (norm_nonneg h₀).trans hh₀_norm
  set α := θ - θ₀
  have hw_eq : ComplexHarmonicFracSobolev.phaseRotate (-θ) φ =
      ComplexHarmonicFracSobolev.phaseRotate (-α) φ₀ := by
    dsimp only [φ₀, α]
    rw [phaseRotate_add_angle]; congr 1; ring
  have hφ₀_re : φ₀.re = u₀ + h₀.re := by
    dsimp only [h₀]
    rw [ComplexHarmonicFracSobolev.re_sub, ofReal_re]; abel
  have hφ₀_im : φ₀.im = h₀.im := by
    dsimp only [h₀]
    rw [ComplexHarmonicFracSobolev.im_sub, ofReal_im, sub_zero]
  have hre_bd : |⟪h₀.re.toFracSobolev.toLp, u₀.toFracSobolev.toLp⟫_ℝ| ≤ r * sM := by
    calc |⟪h₀.re.toFracSobolev.toLp, u₀.toFracSobolev.toLp⟫_ℝ|
        ≤ ‖h₀.re.toFracSobolev.toLp‖ * ‖u₀.toFracSobolev.toLp‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖h₀‖ * sM := by
          rw [hlu]; exact mul_le_mul_of_nonneg_right
            ((norm_toLp_le_norm h₀.re).trans (norm_re_le h₀)) hsM_pos.le
      _ ≤ r * sM := mul_le_mul_of_nonneg_right hh₀_norm hsM_pos.le
  have him_bd : |⟪h₀.im.toFracSobolev.toLp, u₀.toFracSobolev.toLp⟫_ℝ| ≤ r * sM := by
    calc |⟪h₀.im.toFracSobolev.toLp, u₀.toFracSobolev.toLp⟫_ℝ|
        ≤ ‖h₀.im.toFracSobolev.toLp‖ * ‖u₀.toFracSobolev.toLp‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖h₀‖ * sM := by
          rw [hlu]; exact mul_le_mul_of_nonneg_right
            ((norm_toLp_le_norm h₀.im).trans (norm_im_le h₀)) hsM_pos.le
      _ ≤ r * sM := mul_le_mul_of_nonneg_right hh₀_norm hsM_pos.le
  have him_exp : ⟪(ComplexHarmonicFracSobolev.phaseRotate (-α) φ₀).im.toFracSobolev.toLp,
      u₀.toFracSobolev.toLp⟫_ℝ =
      -Real.sin α * M - Real.sin α * ⟪h₀.re.toFracSobolev.toLp, u₀.toFracSobolev.toLp⟫_ℝ +
        Real.cos α * ⟪h₀.im.toFracSobolev.toLp, u₀.toFracSobolev.toLp⟫_ℝ := by
    simp only [phaseRotate_im, Real.cos_neg, Real.sin_neg, neg_smul,
      hφ₀_re, hφ₀_im, smul_add, InhomogFracSobolev.toFracSobolev_add,
      InhomogFracSobolev.toFracSobolev_neg, InhomogFracSobolev.toFracSobolev_smul,
      RealFracSobolev.toLp_add, RealFracSobolev.toLp_neg, RealFracSobolev.toLp_smul,
      inner_add_left, inner_neg_left, inner_smul_left, conj_trivial, ← harmonicMass_eq_inner_self]
    ring
  have hre_exp : ⟪(ComplexHarmonicFracSobolev.phaseRotate (-α) φ₀).re.toFracSobolev.toLp,
      u₀.toFracSobolev.toLp⟫_ℝ =
      Real.cos α * M + Real.cos α * ⟪h₀.re.toFracSobolev.toLp, u₀.toFracSobolev.toLp⟫_ℝ +
        Real.sin α * ⟪h₀.im.toFracSobolev.toLp, u₀.toFracSobolev.toLp⟫_ℝ := by
    simp only [phaseRotate_re, Real.cos_neg, Real.sin_neg, neg_smul,
      sub_neg_eq_add, hφ₀_re, hφ₀_im, smul_add, InhomogFracSobolev.toFracSobolev_add,
      InhomogFracSobolev.toFracSobolev_smul, RealFracSobolev.toLp_add, RealFracSobolev.toLp_smul,
      inner_add_left, inner_smul_left, conj_trivial, ← harmonicMass_eq_inner_self]
    ring
  rw [hw_eq] at him_eq hre_nn
  rw [him_exp] at him_eq
  rw [hre_exp] at hre_nn
  have hsin_bd : |Real.sin α| ≤ 2 * r / sM := by
    have h1 : |Real.sin α| * M ≤ 2 * r * sM := by
      have heq : Real.sin α * M =
          -Real.sin α * ⟪h₀.re.toFracSobolev.toLp, u₀.toFracSobolev.toLp⟫_ℝ +
            Real.cos α * ⟪h₀.im.toFracSobolev.toLp, u₀.toFracSobolev.toLp⟫_ℝ := by linarith
      calc |Real.sin α| * M = |Real.sin α * M| := by
              rw [abs_mul, abs_of_pos hM_pos]
        _ ≤ |-Real.sin α * ⟪h₀.re.toFracSobolev.toLp, u₀.toFracSobolev.toLp⟫_ℝ| +
              |Real.cos α * ⟪h₀.im.toFracSobolev.toLp, u₀.toFracSobolev.toLp⟫_ℝ| := by
              rw [heq]; exact abs_add_le _ _
        _ = |Real.sin α| * |⟪h₀.re.toFracSobolev.toLp, u₀.toFracSobolev.toLp⟫_ℝ| +
              |Real.cos α| * |⟪h₀.im.toFracSobolev.toLp, u₀.toFracSobolev.toLp⟫_ℝ| := by
              rw [abs_mul, abs_neg, abs_mul]
        _ ≤ 1 * (r * sM) + 1 * (r * sM) :=
              add_le_add
                (mul_le_mul (Real.abs_sin_le_one α) hre_bd (abs_nonneg _) zero_le_one)
                (mul_le_mul (Real.abs_cos_le_one α) him_bd (abs_nonneg _) zero_le_one)
        _ = 2 * r * sM := by ring
    rw [le_div_iff₀ hsM_pos]
    nlinarith [hsM_sq]
  have hcos_nn : 0 ≤ Real.cos α := by
    have h1 : |Real.cos α * ⟪h₀.re.toFracSobolev.toLp, u₀.toFracSobolev.toLp⟫_ℝ +
        Real.sin α * ⟪h₀.im.toFracSobolev.toLp, u₀.toFracSobolev.toLp⟫_ℝ| ≤ 2 * r * sM := by
      calc _ ≤ |Real.cos α| * |⟪h₀.re.toFracSobolev.toLp, u₀.toFracSobolev.toLp⟫_ℝ| +
              |Real.sin α| * |⟪h₀.im.toFracSobolev.toLp, u₀.toFracSobolev.toLp⟫_ℝ| := by
              simpa [abs_mul] using abs_add_le
                (Real.cos α * ⟪h₀.re.toFracSobolev.toLp, u₀.toFracSobolev.toLp⟫_ℝ)
                (Real.sin α * ⟪h₀.im.toFracSobolev.toLp, u₀.toFracSobolev.toLp⟫_ℝ)
        _ ≤ 1 * (r * sM) + 1 * (r * sM) :=
              add_le_add
                (mul_le_mul (Real.abs_cos_le_one α) hre_bd (abs_nonneg _) zero_le_one)
                (mul_le_mul (Real.abs_sin_le_one α) him_bd (abs_nonneg _) zero_le_one)
        _ = 2 * r * sM := by ring
    have hlow : -(M / 2) ≤ Real.cos α * M := by
      have : 2 * r * sM ≤ M / 2 := by nlinarith [hr, hsM_sq, hsM_pos]
      linarith [(abs_le.mp h1).2]
    have hcos_gt : -(1 / 2 : ℝ) ≤ Real.cos α := by nlinarith [hM_pos]
    have hsin_le_half : |Real.sin α| ≤ 1 / 2 := by
      have : 2 * r / sM ≤ 1 / 2 := by rw [div_le_iff₀ hsM_pos]; linarith
      exact hsin_bd.trans this
    have hcs := Real.sin_sq_add_cos_sq α
    have hsin_sq : Real.sin α ^ 2 ≤ 1 / 4 := by
      nlinarith [sq_abs (Real.sin α), abs_nonneg (Real.sin α), hsin_le_half]
    nlinarith
  have h1mcos : |1 - Real.cos α| ≤ |Real.sin α| := by
    have h1mc_nn : 0 ≤ 1 - Real.cos α := sub_nonneg.mpr (Real.cos_le_one α)
    rw [abs_of_nonneg h1mc_nn]
    have h1 : 1 - Real.cos α ≤ Real.sin α ^ 2 := by
      have hsq : Real.sin α ^ 2 = (1 - Real.cos α) * (1 + Real.cos α) := by
        linarith [Real.sin_sq_add_cos_sq α]
      rw [hsq]
      exact le_mul_of_one_le_right h1mc_nn (by linarith)
    have h2 : Real.sin α ^ 2 ≤ |Real.sin α| := by
      rw [← sq_abs, sq]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one α)
    exact h1.trans h2
  have hrot_u₀ : ‖ComplexHarmonicFracSobolev.phaseRotate (-α)
      (ComplexHarmonicFracSobolev.ofReal u₀) - ComplexHarmonicFracSobolev.ofReal u₀‖ ≤
      (4 * ‖u₀‖ / sM) * r := by
    have hsq : ‖ComplexHarmonicFracSobolev.phaseRotate (-α)
        (ComplexHarmonicFracSobolev.ofReal u₀) - ComplexHarmonicFracSobolev.ofReal u₀‖ ^ 2 =
        ((Real.cos α - 1) ^ 2 + Real.sin α ^ 2) * ‖u₀‖ ^ 2 := by
      rw [ComplexHarmonicFracSobolev.norm_sq_eq]
      simp only [ComplexHarmonicFracSobolev.re_sub, ComplexHarmonicFracSobolev.im_sub,
        phaseRotate_re, phaseRotate_im, ofReal_re, ofReal_im,
        Real.cos_neg, Real.sin_neg, smul_zero, sub_zero, add_zero, neg_smul, norm_neg]
      have hre_sm : Real.cos α • u₀ - u₀ = (Real.cos α - 1) • u₀ := by rw [sub_smul, one_smul]
      rw [hre_sm, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow,
        sq_abs, sq_abs]
      ring
    have hfac : (Real.cos α - 1) ^ 2 + Real.sin α ^ 2 ≤ (4 * r / sM) ^ 2 := by
      have h1 : (Real.cos α - 1) ^ 2 ≤ Real.sin α ^ 2 := by
        have hab : |Real.cos α - 1| ≤ |Real.sin α| := by rw [abs_sub_comm]; exact h1mcos
        rw [← sq_abs (Real.cos α - 1), ← sq_abs (Real.sin α)]
        exact pow_le_pow_left₀ (abs_nonneg _) hab 2
      have h2 : Real.sin α ^ 2 ≤ (2 * r / sM) ^ 2 := by
        rw [← sq_abs (Real.sin α)]
        exact pow_le_pow_left₀ (abs_nonneg _) hsin_bd 2
      have h3 : (4 * r / sM) ^ 2 = 4 * (2 * r / sM) ^ 2 := by ring
      linarith [sq_nonneg (2 * r / sM)]
    have hle_sq : ‖ComplexHarmonicFracSobolev.phaseRotate (-α)
        (ComplexHarmonicFracSobolev.ofReal u₀) - ComplexHarmonicFracSobolev.ofReal u₀‖ ^ 2 ≤
        ((4 * ‖u₀‖ / sM) * r) ^ 2 := by
      rw [hsq]
      calc ((Real.cos α - 1) ^ 2 + Real.sin α ^ 2) * ‖u₀‖ ^ 2
          ≤ (4 * r / sM) ^ 2 * ‖u₀‖ ^ 2 := mul_le_mul_of_nonneg_right hfac (sq_nonneg _)
        _ = ((4 * ‖u₀‖ / sM) * r) ^ 2 := by ring
    exact le_of_sq_le_sq hle_sq (by positivity)
  rw [hw_eq]
  have hdecomp : ComplexHarmonicFracSobolev.phaseRotate (-α) φ₀ -
      ComplexHarmonicFracSobolev.ofReal u₀ =
      ComplexHarmonicFracSobolev.phaseRotate (-α) h₀ +
        (ComplexHarmonicFracSobolev.phaseRotate (-α) (ComplexHarmonicFracSobolev.ofReal u₀) -
          ComplexHarmonicFracSobolev.ofReal u₀) := by
    dsimp only [h₀]; rw [phaseRotate_sub]; abel
  rw [hdecomp]
  calc ‖ComplexHarmonicFracSobolev.phaseRotate (-α) h₀ +
          (ComplexHarmonicFracSobolev.phaseRotate (-α) (ComplexHarmonicFracSobolev.ofReal u₀) -
            ComplexHarmonicFracSobolev.ofReal u₀)‖
      ≤ ‖ComplexHarmonicFracSobolev.phaseRotate (-α) h₀‖ +
          ‖ComplexHarmonicFracSobolev.phaseRotate (-α) (ComplexHarmonicFracSobolev.ofReal u₀) -
            ComplexHarmonicFracSobolev.ofReal u₀‖ := norm_add_le _ _
    _ = ‖h₀‖ + ‖ComplexHarmonicFracSobolev.phaseRotate (-α) (ComplexHarmonicFracSobolev.ofReal u₀) -
          ComplexHarmonicFracSobolev.ofReal u₀‖ := by
        rw [ComplexHarmonicFracSobolev.norm_phaseRotate]
    _ ≤ r + (4 * ‖u₀‖ / sM) * r := add_le_add hh₀_norm hrot_u₀
    _ = (1 + 4 * ‖u₀‖ / sM) * r := by ring

/-- **Action coercivity near the ground-state orbit** under negative mass slope:
there exist `r₀ > 0`, `c₀ > 0`, `C₀ ≥ 0` such that whenever `φ` lies within `r₀` of the
`U(1)`-orbit of `u(lam₀)`,
`c₀ * d_orbit(φ)² ≤ S_{λ₀}(φ) - S_{λ₀}(u₀) + C₀ * |M(φ) - M(u₀)|`. -/
theorem complexHarmonicAction_coercive_near_orbit [Nontrivial E] {s q lam₀ : ℝ} {hs : 0 < s}
    (hs₁ : s ≤ 1) (hq : IsHarmonicSobolevSubcritical E s q)
    (hlam₀ : lam₀ < harmonicFirstEigenvalue E hs)
    {u : ℝ → HarmonicFracSobolev E hs}
    (hu_branch : ∀ lam < harmonicFirstEigenvalue E hs,
      IsPositiveHarmonicGroundState q lam (u lam))
    (hnd : IsHarmonicNondegenerate q lam₀ (u lam₀))
    (hu_diff : DifferentiableAt ℝ u lam₀)
    (hslope : deriv (fun lam ↦ harmonicMass (u lam)) lam₀ < 0) :
    ∃ r₀ c₀ C₀ : ℝ, 0 < r₀ ∧ 0 < c₀ ∧ 0 ≤ C₀ ∧
      ∀ φ : ComplexHarmonicFracSobolev E hs,
        (∃ θ : ℝ, ‖φ - ComplexHarmonicFracSobolev.phaseRotate θ
          (ComplexHarmonicFracSobolev.ofReal (u lam₀))‖ ≤ r₀) →
        c₀ * (‖φ‖ ^ 2 + ‖u lam₀‖ ^ 2 -
            2 * Real.sqrt (⟪φ.re, u lam₀⟫_ℝ ^ 2 + ⟪φ.im, u lam₀⟫_ℝ ^ 2)) ≤
          complexHarmonicAction q lam₀ φ -
            complexHarmonicAction q lam₀ (ComplexHarmonicFracSobolev.ofReal (u lam₀)) +
            C₀ * |φ.mass - (ComplexHarmonicFracSobolev.ofReal (u lam₀)).mass| := by
  set u₀ := u lam₀
  have hu₀_pos : IsPositiveHarmonicGroundState q lam₀ u₀ := hu_branch lam₀ hlam₀
  have hu₀_ne : u₀ ≠ 0 := hu₀_pos.1.1
  have hu₀_weak : IsHarmonicWeakSolution q lam₀ u₀ := hu₀_pos.1.2.1
  obtain ⟨c_re, hc_re_pos, hc_re⟩ :=
    exists_pos_coercive_realForm_of_neg_slope hq hlam₀ hu_branch hnd hu_diff hslope
  obtain ⟨c_im, hc_im_pos, hc_im⟩ :=
    exists_pos_coercive_imagForm hs₁ hq hlam₀ hu₀_pos
  set c_lin := min c_re c_im
  have hc_lin_pos : 0 < c_lin := lt_min hc_re_pos hc_im_pos
  obtain ⟨K_L, hKL_nn, hKL⟩ := exists_linearizedForm_bound (lam := lam₀) hq u₀
  obtain ⟨δ_tay, hδ_tay_pos, hδ_tay⟩ :=
    complexHarmonicAction_second_order_expansion hq hu₀_weak (c_lin / 16) (by positivity)
  set M := harmonicMass u₀
  have hM_pos : 0 < M := harmonicMass_pos_of_ne_zero hu₀_ne
  set sM := Real.sqrt M
  have hsM_pos : 0 < sM := Real.sqrt_pos.mpr hM_pos
  have hsM_sq : sM ^ 2 = M := Real.sq_sqrt hM_pos.le
  have hlu : ‖u₀.toFracSobolev.toLp‖ = sM := by
    have : ‖u₀.toFracSobolev.toLp‖ ^ 2 = M := (harmonicMass_eq_norm_toLp_sq u₀).symm
    rw [← Real.sqrt_sq (norm_nonneg _), this]
  set K_β : ℝ := (c_lin / 2) * ‖u₀‖ ^ 2 / sM +
    K_L * ‖u₀‖ * (1 + ‖u₀‖ / sM) + (1 / 2) * K_L * ‖u₀‖ ^ 2 / sM
  have hKβ_nn : 0 ≤ K_β := by positivity
  set C₀ : ℝ := K_β / (2 * M)
  have hC₀_nn : 0 ≤ C₀ := by positivity
  set δ_h : ℝ := min δ_tay (min 1 (c_lin / (16 * C₀ + 1)))
  have hδh_pos : 0 < δ_h := lt_min hδ_tay_pos (lt_min one_pos (by positivity))
  set K_L2 : ℝ := 1 + 4 * ‖u₀‖ / sM
  have hKL2_pos : 0 < K_L2 := by positivity
  set r₀ : ℝ := min (sM / 4) (δ_h / K_L2)
  have hr₀_pos : 0 < r₀ := lt_min (by positivity) (div_pos hδh_pos hKL2_pos)
  refine ⟨r₀, c_lin / 8, C₀, hr₀_pos, by positivity, hC₀_nn, fun φ ⟨θ₀, hθ₀⟩ ↦ ?_⟩
  obtain ⟨θ, hre_nn, him_eq⟩ := exists_phaseRotate_L2_aligned φ u₀
  set w := ComplexHarmonicFracSobolev.phaseRotate (-θ) φ
  set h := w - ComplexHarmonicFracSobolev.ofReal u₀
  have hh_norm : ‖h‖ ≤ δ_h := by
    have h1 := norm_sub_ofReal_le_of_L2_aligned hu₀_ne (min_le_left _ _) hθ₀ hre_nn him_eq
    have h2 : K_L2 * r₀ ≤ δ_h := by
      calc K_L2 * r₀ ≤ K_L2 * (δ_h / K_L2) :=
              mul_le_mul_of_nonneg_left (min_le_right _ _) hKL2_pos.le
        _ = δ_h := mul_div_cancel₀ _ hKL2_pos.ne'
    exact h1.trans h2
  have hh_le_tay : ‖h‖ ≤ δ_tay := hh_norm.trans (min_le_left _ _)
  have hh_le1 : ‖h‖ ≤ 1 := hh_norm.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hh_le_c : C₀ * ‖h‖ ≤ c_lin / 16 := by
    have h1 : ‖h‖ ≤ c_lin / (16 * C₀ + 1) :=
      hh_norm.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hden : 0 < 16 * C₀ + 1 := by positivity
    rw [le_div_iff₀ hden] at h1
    nlinarith [norm_nonneg h]
  -- Decompose `h.re = v + β • u₀` with `⟪u₀.toLp, v.toLp⟫_ℝ = 0`.
  set β : ℝ := ⟪h.re.toFracSobolev.toLp, u₀.toFracSobolev.toLp⟫_ℝ / M
  set v : HarmonicFracSobolev E hs := h.re - β • u₀
  have hv_orth : ⟪u₀.toFracSobolev.toLp, v.toFracSobolev.toLp⟫_ℝ = 0 := by
    dsimp only [v, β]
    rw [InhomogFracSobolev.toFracSobolev_sub, InhomogFracSobolev.toFracSobolev_smul,
      RealFracSobolev.toLp_sub, RealFracSobolev.toLp_smul, inner_sub_right, inner_smul_right,
      ← harmonicMass_eq_inner_self, real_inner_comm u₀.toFracSobolev.toLp,
      div_mul_cancel₀ _ hM_pos.ne', sub_self]
  have him_orth : ⟪u₀.toFracSobolev.toLp, h.im.toFracSobolev.toLp⟫_ℝ = 0 := by
    have : h.im = w.im := by
      dsimp only [h]; rw [ComplexHarmonicFracSobolev.im_sub, ofReal_im,
        sub_zero]
    rw [this, real_inner_comm]; exact him_eq
  have hβ_le_norm : |β| ≤ ‖h‖ / sM := by
    dsimp only [β]
    rw [abs_div, abs_of_pos hM_pos]
    have hcs : |⟪h.re.toFracSobolev.toLp, u₀.toFracSobolev.toLp⟫_ℝ| ≤ ‖h‖ * sM := by
      calc _ ≤ ‖h.re.toFracSobolev.toLp‖ * ‖u₀.toFracSobolev.toLp‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖h‖ * sM := by
            rw [hlu]; exact mul_le_mul_of_nonneg_right
              ((norm_toLp_le_norm h.re).trans (norm_re_le h)) hsM_pos.le
    rw [div_le_div_iff₀ hM_pos hsM_pos]
    nlinarith [hsM_sq]
  have hβ_le_mass : |β| ≤
      (|φ.mass - (ComplexHarmonicFracSobolev.ofReal u₀).mass| + ‖h‖ ^ 2) / (2 * M) := by
    have hw_mass : w.mass = φ.mass := ComplexHarmonicFracSobolev.mass_phaseRotate (-θ) φ
    have hu₀_mass : (ComplexHarmonicFracSobolev.ofReal u₀).mass = M := by
      rw [ComplexHarmonicFracSobolev.mass_def, ofReal_re, ofReal_im]
      simp [M, harmonicMass_eq_norm_toLp_sq, InhomogFracSobolev.toFracSobolev_zero,
        RealFracSobolev.toLp_zero]
    have hmass_exp : w.mass - M = 2 * β * M + h.mass := by
      have hw_re : w.re = u₀ + h.re := by
        dsimp only [h]; rw [ComplexHarmonicFracSobolev.re_sub, ofReal_re]
        abel
      have hw_im : w.im = h.im := by
        dsimp only [h]; rw [ComplexHarmonicFracSobolev.im_sub, ofReal_im,
          sub_zero]
      rw [ComplexHarmonicFracSobolev.mass_def, ComplexHarmonicFracSobolev.mass_def, hw_re, hw_im,
        harmonicMass_eq_norm_toLp_sq, harmonicMass_eq_norm_toLp_sq,
        InhomogFracSobolev.toFracSobolev_add, RealFracSobolev.toLp_add, norm_add_sq_real,
        ← harmonicMass_eq_norm_toLp_sq, ← harmonicMass_eq_norm_toLp_sq,
        real_inner_comm h.re.toFracSobolev.toLp]
      have hβM : β * M = ⟪h.re.toFracSobolev.toLp, u₀.toFracSobolev.toLp⟫_ℝ :=
        div_mul_cancel₀ _ hM_pos.ne'
      dsimp only [M] at hβM ⊢; linarith
    have h2Mβ : |2 * M * β| ≤ |φ.mass - (ComplexHarmonicFracSobolev.ofReal u₀).mass| + ‖h‖ ^ 2 := by
      have heq : 2 * M * β = (φ.mass - (ComplexHarmonicFracSobolev.ofReal u₀).mass) - h.mass := by
        rw [← hw_mass, hu₀_mass]; linarith
      rw [heq]
      calc |(φ.mass - (ComplexHarmonicFracSobolev.ofReal u₀).mass) - h.mass|
          ≤ |φ.mass - (ComplexHarmonicFracSobolev.ofReal u₀).mass| + |h.mass| := abs_sub _ _
        _ = |φ.mass - (ComplexHarmonicFracSobolev.ofReal u₀).mass| + h.mass := by
            have hmnn : 0 ≤ h.mass := by
              rw [ComplexHarmonicFracSobolev.mass_def]
              exact add_nonneg (harmonicMass_nonneg _) (harmonicMass_nonneg _)
            rw [abs_of_nonneg hmnn]
        _ ≤ |φ.mass - (ComplexHarmonicFracSobolev.ofReal u₀).mass| + ‖h‖ ^ 2 := by
            linarith [complexMass_le_norm_sq h]
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * M)] at h2Mβ
    rwa [le_div_iff₀ (by positivity : 0 < 2 * M), mul_comm]
  have hv_norm : ‖v‖ ≤ (1 + ‖u₀‖ / sM) * ‖h‖ := by
    calc ‖v‖ = ‖h.re - β • u₀‖ := rfl
      _ ≤ ‖h.re‖ + ‖β • u₀‖ := norm_sub_le _ _
      _ ≤ ‖h‖ + |β| * ‖u₀‖ := by
          rw [norm_smul, Real.norm_eq_abs]; linarith [norm_re_le h]
      _ ≤ ‖h‖ + (‖h‖ / sM) * ‖u₀‖ := by
          linarith [mul_le_mul_of_nonneg_right hβ_le_norm (norm_nonneg u₀)]
      _ = (1 + ‖u₀‖ / sM) * ‖h‖ := by ring
  -- Expand `L_+(h.re, h.re)` via `h.re = v + β • u₀`.
  have hre_split : h.re = v + β • u₀ := by dsimp only [v]; abel
  have hL_re_exp : harmonicLinearizedQuadForm q lam₀ u₀ h.re =
      harmonicLinearizedQuadForm q lam₀ u₀ v +
        2 * β * harmonicLinearizedForm q lam₀ u₀ u₀ v +
        β ^ 2 * harmonicLinearizedQuadForm q lam₀ u₀ u₀ := by
    rw [← harmonicLinearizedForm_self, ← harmonicLinearizedForm_self,
      ← harmonicLinearizedForm_self, hre_split]
    have hbilin : ∀ a b : HarmonicFracSobolev E hs,
        harmonicLinearizedForm q lam₀ u₀ (a + b) (a + b) =
          harmonicLinearizedForm q lam₀ u₀ a a +
            2 * harmonicLinearizedForm q lam₀ u₀ b a +
            harmonicLinearizedForm q lam₀ u₀ b b := fun a b ↦ by
      have : Fact (1 ≤ ENNReal.ofReal q) := fact_one_le_ofReal_q hq.1
      have : Fact (1 ≤ ENNReal.ofReal (conjPowerExp q)) := fact_one_le_conjPowerExp hq.1
      have hF : ∀ x y : HarmonicFracSobolev E hs,
          harmonicLinearizedForm q lam₀ u₀ x y =
            harmonicShiftedFormCLM hs lam₀ x y - (q - 1) * harmonicWeightPairCLM hs hq u₀ x y :=
        fun x y ↦ by rw [harmonicLinearizedForm_def, harmonicShiftedFormCLM_apply,
          harmonicWeightPairCLM_apply]
      rw [hF, hF, hF, hF]
      simp only [map_add, add_apply]
      have hs1 : harmonicShiftedFormCLM hs lam₀ a b = harmonicShiftedFormCLM hs lam₀ b a :=
        harmonicShiftedFormCLM_symm hs lam₀ a b
      have hs2 : harmonicWeightPairCLM hs hq u₀ a b = harmonicWeightPairCLM hs hq u₀ b a := by
        rw [harmonicWeightPairCLM_apply, harmonicWeightPairCLM_apply]
        exact integral_congr_ae (.of_forall fun x ↦ by ring)
      rw [hs1, hs2]; ring
    have hsm1 : harmonicLinearizedForm q lam₀ u₀ (β • u₀) v =
        β * harmonicLinearizedForm q lam₀ u₀ u₀ v := by
      have : Fact (1 ≤ ENNReal.ofReal q) := fact_one_le_ofReal_q hq.1
      have : Fact (1 ≤ ENNReal.ofReal (conjPowerExp q)) := fact_one_le_conjPowerExp hq.1
      rw [harmonicLinearizedForm_def, harmonicLinearizedForm_def, ← harmonicShiftedFormCLM_apply,
        ← harmonicShiftedFormCLM_apply, ← harmonicWeightPairCLM_apply (hq := hq),
        ← harmonicWeightPairCLM_apply (hq := hq)]
      simp only [map_smul, smul_apply, smul_eq_mul]; ring
    have hsm2 : harmonicLinearizedForm q lam₀ u₀ (β • u₀) (β • u₀) =
        β ^ 2 * harmonicLinearizedForm q lam₀ u₀ u₀ u₀ := by
      have : Fact (1 ≤ ENNReal.ofReal q) := fact_one_le_ofReal_q hq.1
      have : Fact (1 ≤ ENNReal.ofReal (conjPowerExp q)) := fact_one_le_conjPowerExp hq.1
      rw [harmonicLinearizedForm_def, harmonicLinearizedForm_def, ← harmonicShiftedFormCLM_apply,
        ← harmonicShiftedFormCLM_apply, ← harmonicWeightPairCLM_apply (hq := hq),
        ← harmonicWeightPairCLM_apply (hq := hq)]
      simp only [map_smul, smul_apply, smul_eq_mul]; ring
    rw [hbilin v (β • u₀), hsm1, hsm2]; ring
  have hcoer_re : c_lin * ‖v‖ ^ 2 ≤ harmonicLinearizedQuadForm q lam₀ u₀ v :=
    (mul_le_mul_of_nonneg_right (min_le_left c_re c_im) (sq_nonneg _)).trans (hc_re v hv_orth)
  have hcoer_im : c_lin * ‖h.im‖ ^ 2 ≤ harmonicImagQuadForm q lam₀ u₀ h.im :=
    (mul_le_mul_of_nonneg_right (min_le_right c_re c_im) (sq_nonneg _)).trans (hc_im h.im him_orth)
  have hnorm_v_lb : (1 / 2) * ‖h.re‖ ^ 2 - β ^ 2 * ‖u₀‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    have htri : ‖h.re‖ ≤ ‖v‖ + |β| * ‖u₀‖ := by
      rw [hre_split]
      calc ‖v + β • u₀‖ ≤ ‖v‖ + ‖β • u₀‖ := norm_add_le _ _
        _ = ‖v‖ + |β| * ‖u₀‖ := by rw [norm_smul, Real.norm_eq_abs]
    have hsq : ‖h.re‖ ^ 2 ≤ 2 * ‖v‖ ^ 2 + 2 * (|β| * ‖u₀‖) ^ 2 := by
      have h1 : ‖h.re‖ ^ 2 ≤ (‖v‖ + |β| * ‖u₀‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      have h2 : (‖v‖ + |β| * ‖u₀‖) ^ 2 ≤ 2 * ‖v‖ ^ 2 + 2 * (|β| * ‖u₀‖) ^ 2 := by
        linarith [sq_nonneg (‖v‖ - |β| * ‖u₀‖)]
      exact h1.trans h2
    rw [mul_pow, sq_abs] at hsq
    linarith
  have hquad_lb : (c_lin / 4) * ‖h‖ ^ 2 - K_β * |β| * ‖h‖ ≤
      (1 / 2) * harmonicLinearizedQuadForm q lam₀ u₀ h.re +
        (1 / 2) * harmonicImagQuadForm q lam₀ u₀ h.im := by
    have hterm1 : |β * harmonicLinearizedForm q lam₀ u₀ u₀ v| ≤
        K_L * ‖u₀‖ * (1 + ‖u₀‖ / sM) * |β| * ‖h‖ := by
      rw [abs_mul]
      calc |β| * |harmonicLinearizedForm q lam₀ u₀ u₀ v|
          ≤ |β| * (K_L * ‖u₀‖ * ‖v‖) := mul_le_mul_of_nonneg_left (hKL u₀ v) (abs_nonneg β)
        _ ≤ |β| * (K_L * ‖u₀‖ * ((1 + ‖u₀‖ / sM) * ‖h‖)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv_norm (by positivity))
              (abs_nonneg β)
        _ = K_L * ‖u₀‖ * (1 + ‖u₀‖ / sM) * |β| * ‖h‖ := by ring
    have hterm2 : |(1 / 2) * β ^ 2 * harmonicLinearizedQuadForm q lam₀ u₀ u₀| ≤
        ((1 / 2) * K_L * ‖u₀‖ ^ 2 / sM) * |β| * ‖h‖ := by
      rw [← harmonicLinearizedForm_self, abs_mul, abs_mul,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2), abs_pow, sq]
      calc (1 / 2) * (|β| * |β|) * |harmonicLinearizedForm q lam₀ u₀ u₀ u₀|
          ≤ (1 / 2) * (|β| * (‖h‖ / sM)) * (K_L * ‖u₀‖ * ‖u₀‖) := by
            gcongr; exact hKL u₀ u₀
        _ = ((1 / 2) * K_L * ‖u₀‖ ^ 2 / sM) * |β| * ‖h‖ := by ring
    have hβ_sq_bd : (c_lin / 2) * β ^ 2 * ‖u₀‖ ^ 2 ≤ ((c_lin / 2) * ‖u₀‖ ^ 2 / sM) * |β| * ‖h‖ := by
      have : β ^ 2 ≤ |β| * (‖h‖ / sM) := by
        rw [← sq_abs, sq]; exact mul_le_mul_of_nonneg_left hβ_le_norm (abs_nonneg β)
      have hfac : 0 ≤ (c_lin / 2) * ‖u₀‖ ^ 2 := by positivity
      calc (c_lin / 2) * β ^ 2 * ‖u₀‖ ^ 2 = ((c_lin / 2) * ‖u₀‖ ^ 2) * β ^ 2 := by ring
        _ ≤ ((c_lin / 2) * ‖u₀‖ ^ 2) * (|β| * (‖h‖ / sM)) := mul_le_mul_of_nonneg_left this hfac
        _ = ((c_lin / 2) * ‖u₀‖ ^ 2 / sM) * |β| * ‖h‖ := by ring
    have hnorm_h : ‖h‖ ^ 2 = ‖h.re‖ ^ 2 + ‖h.im‖ ^ 2 := ComplexHarmonicFracSobolev.norm_sq_eq h
    have h1 := (abs_le.mp hterm1).1
    have h2 := (abs_le.mp hterm2).1
    have hK_def : K_β * |β| * ‖h‖ = ((c_lin / 2) * ‖u₀‖ ^ 2 / sM) * |β| * ‖h‖ +
        K_L * ‖u₀‖ * (1 + ‖u₀‖ / sM) * |β| * ‖h‖ +
        ((1 / 2) * K_L * ‖u₀‖ ^ 2 / sM) * |β| * ‖h‖ := by dsimp only [K_β]; ring
    have hc_v : (c_lin / 2) * ((1 / 2) * ‖h.re‖ ^ 2 - β ^ 2 * ‖u₀‖ ^ 2) ≤ (c_lin / 2) * ‖v‖ ^ 2 :=
      mul_le_mul_of_nonneg_left hnorm_v_lb (by positivity)
    have him_nonneg : 0 ≤ (c_lin / 4) * ‖h.im‖ ^ 2 := by positivity
    rw [hL_re_exp, hnorm_h]
    linarith [hcoer_re, hcoer_im, hc_v, him_nonneg, hβ_sq_bd, h1, h2, hK_def]
  -- Combine with the second-order Taylor remainder bound.
  have htay := hδ_tay h hh_le_tay
  have hw_eq_add : w = ComplexHarmonicFracSobolev.ofReal u₀ + h := by dsimp only [h]; abel
  rw [← hw_eq_add, complexHarmonicAction_phaseRotate] at htay
  have hβ_h_bd : K_β * |β| * ‖h‖ ≤
      C₀ * |φ.mass - (ComplexHarmonicFracSobolev.ofReal u₀).mass| + (c_lin / 16) * ‖h‖ ^ 2 := by
    have h1 : K_β * |β| * ‖h‖ ≤
        C₀ * (|φ.mass - (ComplexHarmonicFracSobolev.ofReal u₀).mass| + ‖h‖ ^ 2) * ‖h‖ := by
      calc K_β * |β| * ‖h‖
          ≤ K_β * ((|φ.mass - (ComplexHarmonicFracSobolev.ofReal u₀).mass| + ‖h‖ ^ 2) /
              (2 * M)) * ‖h‖ := by gcongr
        _ = C₀ * (|φ.mass - (ComplexHarmonicFracSobolev.ofReal u₀).mass| + ‖h‖ ^ 2) * ‖h‖ := by
            dsimp only [C₀]; ring
    have h2 : C₀ * |φ.mass - (ComplexHarmonicFracSobolev.ofReal u₀).mass| * ‖h‖ ≤
        C₀ * |φ.mass - (ComplexHarmonicFracSobolev.ofReal u₀).mass| :=
      mul_le_of_le_one_right (by positivity) hh_le1
    have h3 : C₀ * ‖h‖ ^ 2 * ‖h‖ ≤ (c_lin / 16) * ‖h‖ ^ 2 := by
      have : C₀ * ‖h‖ ^ 2 * ‖h‖ = (C₀ * ‖h‖) * ‖h‖ ^ 2 := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right hh_le_c (sq_nonneg _)
    calc K_β * |β| * ‖h‖
        ≤ C₀ * (|φ.mass - (ComplexHarmonicFracSobolev.ofReal u₀).mass| + ‖h‖ ^ 2) * ‖h‖ := h1
      _ = C₀ * |φ.mass - (ComplexHarmonicFracSobolev.ofReal u₀).mass| * ‖h‖ +
            C₀ * ‖h‖ ^ 2 * ‖h‖ := by ring
      _ ≤ C₀ * |φ.mass - (ComplexHarmonicFracSobolev.ofReal u₀).mass| +
            (c_lin / 16) * ‖h‖ ^ 2 := add_le_add h2 h3
  have hS_lb : (c_lin / 8) * ‖h‖ ^ 2 ≤
      complexHarmonicAction q lam₀ φ -
        complexHarmonicAction q lam₀ (ComplexHarmonicFracSobolev.ofReal u₀) +
        C₀ * |φ.mass - (ComplexHarmonicFracSobolev.ofReal u₀).mass| := by
    linarith only [(abs_le.mp htay).1, hquad_lb, hβ_h_bd]
  have hd_le_h : ‖φ‖ ^ 2 + ‖u₀‖ ^ 2 -
      2 * Real.sqrt (⟪φ.re, u₀⟫_ℝ ^ 2 + ⟪φ.im, u₀⟫_ℝ ^ 2) ≤ ‖h‖ ^ 2 := by
    have hh_eq_rot : ‖h‖ = ‖φ - ComplexHarmonicFracSobolev.phaseRotate θ
        (ComplexHarmonicFracSobolev.ofReal u₀)‖ := by
      have : h = ComplexHarmonicFracSobolev.phaseRotate (-θ)
          (φ - ComplexHarmonicFracSobolev.phaseRotate θ
            (ComplexHarmonicFracSobolev.ofReal u₀)) := by
        dsimp only [h, w]
        rw [phaseRotate_sub, phaseRotate_add_angle, neg_add_cancel, phaseRotate_zero]
      rw [this, ComplexHarmonicFracSobolev.norm_phaseRotate]
    rw [hh_eq_rot]
    exact (exists_phaseRotate_dist_sq_eq φ u₀).1 θ
  exact (mul_le_mul_of_nonneg_left hd_le_h (by positivity)).trans hS_lb

end ActionCoercivity

/-! ### 2. Weak-Solution Continuity of the Energy-Deficit Barrier and Orbital Stability -/

section OrbitalStability

/-- Weak `ComplexHarmonicFracSobolev`-continuity on `I ⊆ ℝ` implies continuity of
`t ↦ ∫ ‖(ψ t).toLp x‖^q dx` on `I`, via the Uniform Boundedness Principle (`banach_steinhaus`)
and Rellich–Kondrachov weak-to-`L^q` compactness. -/
private lemma continuousOn_integral_norm_toLp_rpow_of_weak [Nontrivial E] {s q : ℝ} {hs : 0 < s}
    (hq : IsHarmonicSobolevSubcritical E s q) {I : Set ℝ}
    {ψ : ℝ → ComplexHarmonicFracSobolev E hs}
    (hweak : ContinuousOn (fun t ↦ toWeakSpace ℝ (ComplexHarmonicFracSobolev E hs) (ψ t)) I) :
    ContinuousOn (fun t ↦ ∫ x : E, ‖(ψ t).toLp x‖ ^ q) I := by
  have : Fact (1 ≤ ENNReal.ofReal q) := fact_one_le_ofReal_q hq.1
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_iff_seqContinuous.mpr fun t_seq t₀ ht ↦ ?_
  have hw : Tendsto (fun n ↦ toWeakSpace ℝ (ComplexHarmonicFracSobolev E hs) (ψ (t_seq n)))
      atTop (𝓝 (toWeakSpace ℝ (ComplexHarmonicFracSobolev E hs) (ψ t₀))) := by
    have hcont : Continuous (I.domRestrict
        (fun t ↦ toWeakSpace ℝ (ComplexHarmonicFracSobolev E hs) (ψ t))) :=
      continuousOn_iff_continuous_domRestrict.mp hweak
    exact (hcont.tendsto t₀).comp ht
  have hbd : ∃ M : ℝ, ∀ n, ‖ψ (t_seq n)‖ ≤ M := by
    let g : ℕ → ComplexHarmonicFracSobolev E hs →L[ℝ] ℝ := fun n ↦ innerSL ℝ (ψ (t_seq n))
    have hpt : ∀ v : ComplexHarmonicFracSobolev E hs, ∃ C : ℝ, ∀ n, ‖g n v‖ ≤ C := fun v ↦ by
      have hev : Tendsto (fun n ↦ (innerSL ℝ v) (ψ (t_seq n))) atTop
          (𝓝 ((innerSL ℝ v) (ψ t₀))) :=
        (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hw) (innerSL ℝ v)
      have heq : ∀ n, ‖g n v‖ = ‖(innerSL ℝ v) (ψ (t_seq n))‖ := fun n ↦ by
        dsimp only [g]; rw [innerSL_apply_apply, innerSL_apply_apply, real_inner_comm]
      simp_rw [heq]
      obtain ⟨C, hC⟩ := hev.norm.isBoundedUnder_le
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hC
      refine ⟨max C (Finset.sup' (Finset.range (N + 1)) ⟨0, by simp⟩
        fun k ↦ ‖(innerSL ℝ v) (ψ (t_seq k))‖), fun n ↦ ?_⟩
      by_cases hn : N ≤ n
      · exact (hN n hn).trans (le_max_left _ _)
      · push Not at hn
        exact (Finset.le_sup' (f := fun k ↦ ‖(innerSL ℝ v) (ψ (t_seq k))‖)
          (Finset.mem_range.mpr (Nat.lt_succ_of_lt hn))).trans (le_max_right _ _)
    obtain ⟨M, hM⟩ := banach_steinhaus hpt
    refine ⟨M, fun n ↦ ?_⟩
    simpa only [g, innerSL_apply_norm] using hM n
  exact tendsto_integral_norm_toLp_rpow_of_weak_tendsto hq hbd hw

/-- **Grillakis–Shatah–Strauss orbital stability criterion** under strictly standard Lean axioms:
negative mass slope `d/dλ ‖u_λ‖_{L²}² < 0` along a branch of positive nondegenerate harmonic
ground states implies orbital stability for all `0 < s ≤ 1` and `2 < q < 2^*_s`. -/
theorem orbitalStable_of_neg_slope [Nontrivial E] {s q lam₀ : ℝ} {hs : 0 < s}
    (hs₁ : s ≤ 1) (hq : IsHarmonicSobolevSubcritical E s q)
    (hlam₀ : lam₀ < harmonicFirstEigenvalue E hs)
    {u : ℝ → HarmonicFracSobolev E hs}
    (hu_branch : ∀ lam < harmonicFirstEigenvalue E hs,
      IsPositiveHarmonicGroundState q lam (u lam))
    (hnd : IsHarmonicNondegenerate q lam₀ (u lam₀))
    (hu_diff : DifferentiableAt ℝ u lam₀)
    (hslope : deriv (fun lam ↦ harmonicMass (u lam)) lam₀ < 0) :
    IsHarmonicOrbitallyStable hs q (u lam₀) := by
  set u₀ := u lam₀
  have hu₀_weak : IsHarmonicWeakSolution q lam₀ u₀ := (hu_branch lam₀ hlam₀).1.2.1
  obtain ⟨r₀, c₀, C₀, hr₀_pos, hc₀_pos, hC₀_nn, hcoer⟩ :=
    complexHarmonicAction_coercive_near_orbit hs₁ hq hlam₀ hu_branch hnd hu_diff hslope
  obtain ⟨K_L, hKL_nn, hKL⟩ := exists_linearizedForm_bound (lam := lam₀) hq u₀
  obtain ⟨K_I, hKI_nn, hKI⟩ := exists_imagQuadForm_bound (lam := lam₀) hq u₀
  obtain ⟨δ_tay, hδ_tay_pos, hδ_tay⟩ :=
    complexHarmonicAction_second_order_expansion hq hu₀_weak 1 one_pos
  have hq0 : 0 < q := by linarith [hq.1]
  rw [IsHarmonicOrbitallyStable_def]
  intro ε hε
  set r := min (ε / 2) (r₀ / 2)
  have hr_pos : 0 < r := lt_min (by positivity) (by positivity)
  have hr_lt_ε : r < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hr_le_r₀ : r ≤ r₀ := (min_le_right _ _).trans (by linarith)
  set c₁ := min c₀ (1 / 2)
  have hc₁_pos : 0 < c₁ := lt_min hc₀_pos (by norm_num)
  -- Choose `δ > 0` small enough that `d(ψ 0)² < r²` and the action/mass budget is `< c₁ r²`.
  set K_S : ℝ := (1 / 2) * K_L + (1 / 2) * K_I + 1
  have hKS_pos : 0 < K_S := by positivity
  set K_M : ℝ := C₀ * (2 * ‖u₀‖ + 1)
  have hKM_nn : 0 ≤ K_M := by positivity
  set δ : ℝ := min (min r (min δ_tay 1)) ((c₁ * r ^ 2) / (2 * (K_S + K_M + 1)))
  have hδ_pos : 0 < δ := lt_min (lt_min hr_pos (lt_min hδ_tay_pos one_pos)) (by positivity)
  refine ⟨δ, hδ_pos, fun T ψ hsol hinit t ht ↦ ?_⟩
  rcases hsol with ⟨hT_pos, _, hweak, _, hmass_cons, henergy_le⟩
  set I : Set ℝ := {τ : ℝ | 0 ≤ τ ∧ ENNReal.ofReal τ < T}
  have h0_mem : (0 : ℝ) ∈ I := ⟨le_rfl, by simpa using hT_pos⟩
  -- Define the energy-deficit barrier `g(τ) = d_orbit(ψ τ)² + 2 (E(ψ 0) - E(ψ τ))`.
  set d_sq : ComplexHarmonicFracSobolev E hs → ℝ := fun φ ↦
    ‖φ‖ ^ 2 + ‖u₀‖ ^ 2 - 2 * Real.sqrt (⟪φ.re, u₀⟫_ℝ ^ 2 + ⟪φ.im, u₀⟫_ℝ ^ 2)
  set g : ℝ → ℝ := fun τ ↦
    2 * (ψ 0).hamiltonianEnergy q + (2 / q) * (∫ x : E, ‖(ψ τ).toLp x‖ ^ q) +
      (ψ 0).mass + ‖u₀‖ ^ 2 -
      2 * Real.sqrt (⟪(ψ τ).re, u₀⟫_ℝ ^ 2 + ⟪(ψ τ).im, u₀⟫_ℝ ^ 2)
  have hg_eq : ∀ τ ∈ I,
      g τ = d_sq (ψ τ) + 2 * ((ψ 0).hamiltonianEnergy q - (ψ τ).hamiltonianEnergy q) := by
    intro τ hτ
    have hnorm_E : ‖ψ τ‖ ^ 2 =
        2 * (ψ τ).hamiltonianEnergy q + (2 / q) * (∫ x : E, ‖(ψ τ).toLp x‖ ^ q) + (ψ τ).mass := by
      rw [ComplexHarmonicFracSobolev.hamiltonianEnergy_def, ComplexHarmonicFracSobolev.norm_sq_eq,
        norm_sq_eq_harmonic, norm_sq_eq_harmonic, ComplexHarmonicFracSobolev.kineticEnergy_def,
        ComplexHarmonicFracSobolev.potentialEnergy_def, ComplexHarmonicFracSobolev.mass_def]
      field_simp [hq0.ne']; ring
    dsimp only [g, d_sq]
    rw [hnorm_E, hmass_cons τ hτ]
    ring
  have hg_ge_d : ∀ τ ∈ I, d_sq (ψ τ) ≤ g τ := fun τ hτ ↦ by
    rw [hg_eq τ hτ]; linarith [henergy_le τ hτ]
  have hd_nn : ∀ φ : ComplexHarmonicFracSobolev E hs, 0 ≤ d_sq φ := fun φ ↦ by
    obtain ⟨θ, hθ⟩ := (exists_phaseRotate_dist_sq_eq φ u₀).2
    dsimp only [d_sq]; rw [← hθ]; exact sq_nonneg _
  -- Show `g` is continuous on `I`.
  have hg_cont : ContinuousOn g I := by
    have hnl_cont : ContinuousOn (fun τ ↦ ∫ x : E, ‖(ψ τ).toLp x‖ ^ q) I :=
      continuousOn_integral_norm_toLp_rpow_of_weak hq hweak
    have hre_cont : ContinuousOn (fun τ ↦ ⟪(ψ τ).re, u₀⟫_ℝ) I := fun τ hτ ↦ by
      rw [ContinuousWithinAt]
      have h1 := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp (hweak τ hτ))
        ((innerSL ℝ u₀).comp (complexReCLM hs))
      simpa only [ContinuousLinearMap.comp_apply, complexReCLM_apply, innerSL_apply_apply,
        real_inner_comm u₀] using h1
    have him_cont : ContinuousOn (fun τ ↦ ⟪(ψ τ).im, u₀⟫_ℝ) I := fun τ hτ ↦ by
      rw [ContinuousWithinAt]
      have h1 := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp (hweak τ hτ))
        ((innerSL ℝ u₀).comp (complexImCLM hs))
      simpa only [ContinuousLinearMap.comp_apply, complexImCLM_apply, innerSL_apply_apply,
        real_inner_comm u₀] using h1
    have hsqrt_cont : ContinuousOn
        (fun τ ↦ Real.sqrt (⟪(ψ τ).re, u₀⟫_ℝ ^ 2 + ⟪(ψ τ).im, u₀⟫_ℝ ^ 2)) I :=
      Real.continuous_sqrt.comp_continuousOn ((hre_cont.pow 2).add (him_cont.pow 2))
    exact (((continuousOn_const.add (continuousOn_const.mul hnl_cont)).add
      continuousOn_const).add continuousOn_const).sub (continuousOn_const.mul hsqrt_cont)
  -- Initial bounds at `τ = 0`.
  have hg0_lt : g 0 < r ^ 2 := by
    rw [hg_eq 0 h0_mem, sub_self, mul_zero, add_zero]
    have h1 : d_sq (ψ 0) ≤ ‖ψ 0 - ComplexHarmonicFracSobolev.ofReal u₀‖ ^ 2 := by
      have h0 := (exists_phaseRotate_dist_sq_eq (ψ 0) u₀).1 0
      rw [phaseRotate_zero] at h0
      exact h0
    have h2 : ‖ψ 0 - ComplexHarmonicFracSobolev.ofReal u₀‖ < r :=
      hinit.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have h3 : ‖ψ 0 - ComplexHarmonicFracSobolev.ofReal u₀‖ ^ 2 < r ^ 2 := by
      nlinarith [norm_nonneg (ψ 0 - ComplexHarmonicFracSobolev.ofReal u₀), h2]
    exact h1.trans_lt h3
  have hbudget : complexHarmonicAction q lam₀ (ψ 0) -
      complexHarmonicAction q lam₀ (ComplexHarmonicFracSobolev.ofReal u₀) +
      C₀ * |(ψ 0).mass - (ComplexHarmonicFracSobolev.ofReal u₀).mass| < c₁ * r ^ 2 := by
    set h₀ := ψ 0 - ComplexHarmonicFracSobolev.ofReal u₀
    have hh₀_lt_δ : ‖h₀‖ < δ := hinit
    have hh₀_le_tay : ‖h₀‖ ≤ δ_tay :=
      hh₀_lt_δ.le.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hh₀_le1 : ‖h₀‖ ≤ 1 :=
      hh₀_lt_δ.le.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have hS0 : complexHarmonicAction q lam₀ (ψ 0) -
        complexHarmonicAction q lam₀ (ComplexHarmonicFracSobolev.ofReal u₀) ≤ K_S * ‖h₀‖ := by
      have htay := hδ_tay h₀ hh₀_le_tay
      have hψ0_eq : ψ 0 = ComplexHarmonicFracSobolev.ofReal u₀ + h₀ := by dsimp only [h₀]; abel
      rw [← hψ0_eq] at htay
      have hre_bd : |harmonicLinearizedQuadForm q lam₀ u₀ h₀.re| ≤ K_L * ‖h₀‖ ^ 2 := by
        rw [← harmonicLinearizedForm_self]
        calc |harmonicLinearizedForm q lam₀ u₀ h₀.re h₀.re|
            ≤ K_L * ‖h₀.re‖ * ‖h₀.re‖ := hKL h₀.re h₀.re
          _ ≤ K_L * ‖h₀‖ * ‖h₀‖ := by gcongr <;> exact norm_re_le h₀
          _ = K_L * ‖h₀‖ ^ 2 := by ring
      have him_bd : |harmonicImagQuadForm q lam₀ u₀ h₀.im| ≤ K_I * ‖h₀‖ ^ 2 :=
        (hKI h₀.im).trans (mul_le_mul_of_nonneg_left
          (sq_le_sq' (by linarith [norm_nonneg h₀.im, norm_nonneg h₀]) (norm_im_le h₀)) hKI_nn)
      have hsq_le : ‖h₀‖ ^ 2 ≤ ‖h₀‖ := by nlinarith [norm_nonneg h₀, hh₀_le1]
      have hKS_sq : complexHarmonicAction q lam₀ (ψ 0) -
          complexHarmonicAction q lam₀ (ComplexHarmonicFracSobolev.ofReal u₀) ≤ K_S * ‖h₀‖ ^ 2 := by
        dsimp only [K_S]
        linarith [(abs_le.mp htay).2, (abs_le.mp hre_bd).2, (abs_le.mp him_bd).2]
      exact hKS_sq.trans (mul_le_mul_of_nonneg_left hsq_le hKS_pos.le)
    have hM0 : C₀ * |(ψ 0).mass - (ComplexHarmonicFracSobolev.ofReal u₀).mass| ≤ K_M * ‖h₀‖ := by
      have hdiff : (ψ 0).mass - (ComplexHarmonicFracSobolev.ofReal u₀).mass =
          2 * ⟪h₀.re.toFracSobolev.toLp, u₀.toFracSobolev.toLp⟫_ℝ + h₀.mass := by
        have hre0 : (ψ 0).re = u₀ + h₀.re := by
          dsimp only [h₀]; rw [ComplexHarmonicFracSobolev.re_sub, ofReal_re]
          abel
        have him0 : (ψ 0).im = h₀.im := by
          dsimp only [h₀]; rw [ComplexHarmonicFracSobolev.im_sub, ofReal_im,
            sub_zero]
        rw [ComplexHarmonicFracSobolev.mass_def, ComplexHarmonicFracSobolev.mass_def,
          ComplexHarmonicFracSobolev.mass_def, ofReal_re, ofReal_im, hre0, him0,
          harmonicMass_eq_norm_toLp_sq, harmonicMass_eq_norm_toLp_sq,
          InhomogFracSobolev.toFracSobolev_add, RealFracSobolev.toLp_add, norm_add_sq_real,
          ← harmonicMass_eq_norm_toLp_sq, ← harmonicMass_eq_norm_toLp_sq,
          real_inner_comm u₀.toFracSobolev.toLp]
        simp [harmonicMass_eq_norm_toLp_sq, InhomogFracSobolev.toFracSobolev_zero,
          RealFracSobolev.toLp_zero]
        ring
      have h1 : |(ψ 0).mass - (ComplexHarmonicFracSobolev.ofReal u₀).mass| ≤
          (2 * ‖u₀‖ + 1) * ‖h₀‖ := by
        rw [hdiff]
        have hcs : |⟪h₀.re.toFracSobolev.toLp, u₀.toFracSobolev.toLp⟫_ℝ| ≤ ‖h₀‖ * ‖u₀‖ :=
          (abs_real_inner_le_norm _ _).trans
            (mul_le_mul ((norm_toLp_le_norm h₀.re).trans (norm_re_le h₀))
              (norm_toLp_le_norm u₀) (norm_nonneg _) (norm_nonneg _))
        have hms : h₀.mass ≤ ‖h₀‖ := (complexMass_le_norm_sq h₀).trans
          (by nlinarith [norm_nonneg h₀, hh₀_le1])
        have hm_nn : 0 ≤ h₀.mass := by
          rw [ComplexHarmonicFracSobolev.mass_def]
          exact add_nonneg (harmonicMass_nonneg _) (harmonicMass_nonneg _)
        calc |2 * ⟪h₀.re.toFracSobolev.toLp, u₀.toFracSobolev.toLp⟫_ℝ + h₀.mass|
            ≤ 2 * |⟪h₀.re.toFracSobolev.toLp, u₀.toFracSobolev.toLp⟫_ℝ| + |h₀.mass| := by
              simpa [abs_mul] using abs_add_le
                (2 * ⟪h₀.re.toFracSobolev.toLp, u₀.toFracSobolev.toLp⟫_ℝ) h₀.mass
          _ ≤ 2 * (‖h₀‖ * ‖u₀‖) + ‖h₀‖ := by
              rw [abs_of_nonneg hm_nn]
              linarith
          _ = (2 * ‖u₀‖ + 1) * ‖h₀‖ := by ring
      calc C₀ * |(ψ 0).mass - (ComplexHarmonicFracSobolev.ofReal u₀).mass|
          ≤ C₀ * ((2 * ‖u₀‖ + 1) * ‖h₀‖) := mul_le_mul_of_nonneg_left h1 hC₀_nn
        _ = K_M * ‖h₀‖ := by dsimp only [K_M]; ring
    have hlt : (K_S + K_M) * ‖h₀‖ < c₁ * r ^ 2 := by
      have hδ_le : δ ≤ (c₁ * r ^ 2) / (2 * (K_S + K_M + 1)) := min_le_right _ _
      have hden : 0 < 2 * (K_S + K_M + 1) := by positivity
      have hmul : (K_S + K_M) * ‖h₀‖ < (K_S + K_M + 1) * δ := by
        nlinarith [hh₀_lt_δ, hKS_pos, hKM_nn, hδ_pos]
      have h2 : (K_S + K_M + 1) * δ ≤ (c₁ * r ^ 2) / 2 := by
        calc (K_S + K_M + 1) * δ
            ≤ (K_S + K_M + 1) * ((c₁ * r ^ 2) / (2 * (K_S + K_M + 1))) :=
              mul_le_mul_of_nonneg_left hδ_le (by positivity)
          _ = (c₁ * r ^ 2) / 2 := by field_simp [(by positivity : (K_S + K_M + 1) ≠ 0)]
      nlinarith [hc₁_pos, sq_pos_of_pos hr_pos]
    linarith
  -- Prove `g t < r²` by IVT contradiction!
  have hgt_lt : g t < r ^ 2 := by
    by_contra hge
    push Not at hge
    have hIcc_sub : Icc (0 : ℝ) t ⊆ I := fun τ hτ ↦
      ⟨hτ.1, lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hτ.2) ht.2⟩
    have hmem : r ^ 2 ∈ g '' Icc (0 : ℝ) t :=
      intermediate_value_Icc ht.1 (hg_cont.mono hIcc_sub) ⟨hg0_lt.le, hge⟩
    obtain ⟨t₁, ht₁_Icc, hgt₁⟩ := hmem
    have ht₁_I : t₁ ∈ I := hIcc_sub ht₁_Icc
    have hd_t₁_le : d_sq (ψ t₁) ≤ r ^ 2 := (hg_ge_d t₁ ht₁_I).trans hgt₁.le
    obtain ⟨θ₁, hθ₁_eq⟩ := (exists_phaseRotate_dist_sq_eq (ψ t₁) u₀).2
    have hθ₁_r₀ : ‖ψ t₁ - ComplexHarmonicFracSobolev.phaseRotate θ₁
        (ComplexHarmonicFracSobolev.ofReal u₀)‖ ≤ r₀ := by
      have hsq : ‖ψ t₁ - ComplexHarmonicFracSobolev.phaseRotate θ₁
          (ComplexHarmonicFracSobolev.ofReal u₀)‖ ^ 2 ≤ r ^ 2 := by
        rw [hθ₁_eq]; exact hd_t₁_le
      exact (le_of_sq_le_sq hsq hr_pos.le).trans hr_le_r₀
    have hcoer_t₁ := hcoer (ψ t₁) ⟨θ₁, hθ₁_r₀⟩
    have hEdiff_nn : 0 ≤ (ψ 0).hamiltonianEnergy q - (ψ t₁).hamiltonianEnergy q :=
      sub_nonneg.mpr (henergy_le t₁ ht₁_I)
    have hS_diff : complexHarmonicAction q lam₀ (ψ t₁) +
        ((ψ 0).hamiltonianEnergy q - (ψ t₁).hamiltonianEnergy q) =
        complexHarmonicAction q lam₀ (ψ 0) := by
      rw [complexHarmonicAction_def, complexHarmonicAction_def, hmass_cons t₁ ht₁_I]; ring
    have hcontra : c₁ * g t₁ ≤
        complexHarmonicAction q lam₀ (ψ 0) -
          complexHarmonicAction q lam₀ (ComplexHarmonicFracSobolev.ofReal u₀) +
          C₀ * |(ψ 0).mass - (ComplexHarmonicFracSobolev.ofReal u₀).mass| := by
      calc c₁ * g t₁
          = c₁ * d_sq (ψ t₁) + (2 * c₁) *
              ((ψ 0).hamiltonianEnergy q - (ψ t₁).hamiltonianEnergy q) := by
            rw [hg_eq t₁ ht₁_I]; ring
        _ ≤ c₀ * d_sq (ψ t₁) + 1 * ((ψ 0).hamiltonianEnergy q - (ψ t₁).hamiltonianEnergy q) := by
            refine add_le_add
              (mul_le_mul_of_nonneg_right (min_le_left c₀ (1 / 2)) (hd_nn (ψ t₁)))
              (mul_le_mul_of_nonneg_right ?_ hEdiff_nn)
            have : c₁ ≤ 1 / 2 := min_le_right c₀ (1 / 2)
            linarith
        _ ≤ (complexHarmonicAction q lam₀ (ψ t₁) -
              complexHarmonicAction q lam₀ (ComplexHarmonicFracSobolev.ofReal u₀) +
              C₀ * |(ψ t₁).mass - (ComplexHarmonicFracSobolev.ofReal u₀).mass|) +
              ((ψ 0).hamiltonianEnergy q - (ψ t₁).hamiltonianEnergy q) := by linarith [hcoer_t₁]
        _ = complexHarmonicAction q lam₀ (ψ 0) -
              complexHarmonicAction q lam₀ (ComplexHarmonicFracSobolev.ofReal u₀) +
              C₀ * |(ψ 0).mass - (ComplexHarmonicFracSobolev.ofReal u₀).mass| := by
            rw [hmass_cons t₁ ht₁_I]; linarith [hS_diff]
    rw [hgt₁] at hcontra
    linarith
  -- Conclude `∃ θ, ‖ψ t - phaseRotate θ (ofReal u₀)‖ < ε`.
  obtain ⟨θ, hθ⟩ := (exists_phaseRotate_dist_sq_eq (ψ t) u₀).2
  refine ⟨θ, ?_⟩
  have hsq : ‖ψ t - ComplexHarmonicFracSobolev.phaseRotate θ
      (ComplexHarmonicFracSobolev.ofReal u₀)‖ ^ 2 < r ^ 2 := by
    rw [hθ]; exact (hg_ge_d t ht).trans_lt hgt_lt
  have hlt_r : ‖ψ t - ComplexHarmonicFracSobolev.phaseRotate θ
      (ComplexHarmonicFracSobolev.ofReal u₀)‖ < r := by
    by_contra hge
    push Not at hge
    nlinarith [hr_pos]
  exact lt_trans hlt_r hr_lt_ε

end OrbitalStability

end PaperLib.RealFracSobolev
