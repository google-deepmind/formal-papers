module

public import PaperLib.Analysis.FractionalSobolev.HarmonicActionTaylor

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# First-Order Expansion of the Complex Harmonic NLS Action Derivative

This module provides the first-order Fréchet derivative expansion of the complex harmonic action
functional `S_λ(ψ) = E(ψ) - (λ / 2) M(ψ)` around any stationary weak solution `u₀`, together with
`L²`-phase alignment and `L^q` pairing integrability estimates needed for Grillakis–Shatah–Strauss
orbital instability, strictly under standard Lean axioms `[propext, Classical.choice, Quot.sound]`.

## Main results

* `PaperLib.RealFracSobolev.realActionPairing`: real directional action derivative `dS_λ(φ)[w]`.
* `PaperLib.RealFracSobolev.integrable_complex_power_pair`: `L^1` integrability of
  `‖ψ‖^{q-2} w ψ.re` and `‖ψ‖^{q-2} w ψ.im`.
* `PaperLib.RealFracSobolev.realActionPairing_first_order_expansion`: first-order Taylor expansion
  `|dS_λ(u₀ + h)[w] - L_+(h.re, w)| ≤ ε ‖h‖ ‖w‖`.
* `PaperLib.RealFracSobolev.norm_sub_ofReal_le_of_L2_aligned`: quantitative proximity of the
  `L²`-aligned phase representative to `ofReal u₀`.

## References

* M. Grillakis, J. Shatah, and W. Strauss, *Stability theory of solitary waves in the presence of
  symmetry, I*, J. Funct. Anal. **74** (1987), no. 1, 160–197, Section 4
  (doi:10.1016/0022-1236(87)90044-9).

*:
  * `realActionPairing_first_order_expansion`.
* Hichem Hajaiej, Linjie Song, *Comment on the Uniqueness of the Ground State Solutions of a
  Fractional NLS with a Harmonic Potential*, arXiv:2209.05389 (2022) (source licensed under CC
  BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Real Topology
open TauCeti TauCeti.RealFracSobolev

namespace PaperLib.RealFracSobolev

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ### 1. Elementary Helpers and Hölder Inequalities -/

section Helpers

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

theorem harmonicMass_le_norm_sq {s : ℝ} {hs : 0 < s} (v : HarmonicFracSobolev E hs) :
    harmonicMass v ≤ ‖v‖ ^ 2 := by
  rw [norm_sq_eq_harmonic]
  linarith [harmonicKineticEnergy_nonneg v, harmonicPotentialEnergy_nonneg v]

theorem norm_toLp_le_norm {s : ℝ} {hs : 0 < s} (v : HarmonicFracSobolev E hs) :
    ‖v.toFracSobolev.toLp‖ ≤ ‖v‖ := by
  have hsq : ‖v.toFracSobolev.toLp‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [← harmonicMass_eq_norm_toLp_sq]
    exact harmonicMass_le_norm_sq v
  exact le_of_sq_le_sq hsq (norm_nonneg v)

theorem exists_linearizedForm_bound [Nontrivial E] {s q lam : ℝ} {hs : 0 < s}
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

/-- `L²`-phase alignment stays quantitatively close to `ofReal u₀` whenever `φ` is close to the
`U(1)`-orbit of `u₀`. -/
theorem norm_sub_ofReal_le_of_L2_aligned {s : ℝ} {hs : 0 < s}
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

private lemma integrable_and_integral_rpow_mul_rpow_le {q α β : ℝ}
    (hq : 0 < q) (hα : 0 < α) (hβ : 0 < β) (hsum : α + β = q)
    {f g : E → ℝ} (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
    (hf_m : AEStronglyMeasurable f volume) (hg_m : AEStronglyMeasurable g volume)
    (hf_int : Integrable (fun x ↦ f x ^ q) volume)
    (hg_int : Integrable (fun x ↦ g x ^ q) volume) :
    Integrable (fun x ↦ f x ^ α * g x ^ β) volume ∧
    ∫ x : E, f x ^ α * g x ^ β ≤
      (∫ x : E, f x ^ q) ^ (α / q) * (∫ x : E, g x ^ q) ^ (β / q) := by
  have hconj : α / q + β / q = 1 := by rw [← add_div, hsum, div_self hq.ne']
  have hpt_young : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      a ^ α * b ^ β ≤ (α / q) * a ^ q + (β / q) * b ^ q := fun a b ha hb ↦ by
    have hgm := Real.geom_mean_le_arith_mean2_weighted (div_nonneg hα.le hq.le)
      (div_nonneg hβ.le hq.le) (Real.rpow_nonneg ha q) (Real.rpow_nonneg hb q) hconj
    have hlhs : (a ^ q) ^ (α / q) * (b ^ q) ^ (β / q) = a ^ α * b ^ β := by
      rw [← Real.rpow_mul ha, ← Real.rpow_mul hb,
        mul_div_cancel₀ α hq.ne', mul_div_cancel₀ β hq.ne']
    rwa [hlhs] at hgm
  have hint : Integrable (fun x ↦ f x ^ α * g x ^ β) volume := by
    refine ((hf_int.const_mul (α / q)).add (hg_int.const_mul (β / q))).mono'
      ((hf_m.aemeasurable.pow_const α).aestronglyMeasurable.mul
        (hg_m.aemeasurable.pow_const β).aestronglyMeasurable) (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (hf_nn x) _)
      (Real.rpow_nonneg (hg_nn x) _))]
    exact hpt_young (f x) (g x) (hf_nn x) (hg_nn x)
  refine ⟨hint, ?_⟩
  set A := ∫ x : E, f x ^ q
  set B := ∫ x : E, g x ^ q
  have hA_nn : 0 ≤ A := integral_nonneg fun x ↦ Real.rpow_nonneg (hf_nn x) _
  have hB_nn : 0 ≤ B := integral_nonneg fun x ↦ Real.rpow_nonneg (hg_nn x) _
  by_cases hA0 : A = 0
  · have hf0 := (integral_eq_zero_iff_of_nonneg_ae
      (.of_forall fun x ↦ Real.rpow_nonneg (hf_nn x) _) hf_int).mp hA0
    have hI0 : ∫ x : E, f x ^ α * g x ^ β = 0 := by
      refine (integral_congr_ae ?_).trans (integral_zero E ℝ)
      filter_upwards [hf0] with x hx
      have hfx0 : f x = 0 := by
        by_contra hne
        exact (Real.rpow_pos_of_pos (lt_of_le_of_ne (hf_nn x) (Ne.symm hne)) q).ne' hx
      simp [hfx0, Real.zero_rpow hα.ne']
    rw [hI0, hA0, Real.zero_rpow (div_pos hα hq).ne', zero_mul]
  · by_cases hB0 : B = 0
    · have hg0 := (integral_eq_zero_iff_of_nonneg_ae
        (.of_forall fun x ↦ Real.rpow_nonneg (hg_nn x) _) hg_int).mp hB0
      have hI0 : ∫ x : E, f x ^ α * g x ^ β = 0 := by
        refine (integral_congr_ae ?_).trans (integral_zero E ℝ)
        filter_upwards [hg0] with x hx
        have hgx0 : g x = 0 := by
          by_contra hne
          exact (Real.rpow_pos_of_pos (lt_of_le_of_ne (hg_nn x) (Ne.symm hne)) q).ne' hx
        simp [hgx0, Real.zero_rpow hβ.ne']
      rw [hI0, hB0, Real.zero_rpow (div_pos hβ hq).ne', mul_zero]
    · have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
      have hB_pos : 0 < B := lt_of_le_of_ne hB_nn (Ne.symm hB0)
      set sA := A ^ (1 / q)
      set sB := B ^ (1 / q)
      have hsA_pos : 0 < sA := Real.rpow_pos_of_pos hA_pos _
      have hsB_pos : 0 < sB := Real.rpow_pos_of_pos hB_pos _
      have hdiv_le : ∀ x : E,
          (f x / sA) ^ α * (g x / sB) ^ β ≤ (α / q) * (f x ^ q / A) + (β / q) * (g x ^ q / B) :=
        fun x ↦ by
          have h := hpt_young (f x / sA) (g x / sB)
            (div_nonneg (hf_nn x) hsA_pos.le) (div_nonneg (hg_nn x) hsB_pos.le)
          have h1 : (f x / sA) ^ q = f x ^ q / A := by
            rw [Real.div_rpow (hf_nn x) hsA_pos.le, ← Real.rpow_mul hA_pos.le,
              one_div_mul_cancel hq.ne', Real.rpow_one]
          have h2 : (g x / sB) ^ q = g x ^ q / B := by
            rw [Real.div_rpow (hg_nn x) hsB_pos.le, ← Real.rpow_mul hB_pos.le,
              one_div_mul_cancel hq.ne', Real.rpow_one]
          rwa [h1, h2] at h
      have hscale : (∫ x : E, (f x / sA) ^ α * (g x / sB) ^ β) ≤ 1 := by
        have hint_lhs : Integrable (fun x : E ↦ (f x / sA) ^ α * (g x / sB) ^ β) volume := by
          refine (hint.const_mul (1 / (sA ^ α * sB ^ β))).congr (.of_forall fun x ↦ ?_)
          dsimp only
          rw [Real.div_rpow (hf_nn x) hsA_pos.le, Real.div_rpow (hg_nn x) hsB_pos.le]
          ring
        have hint_rhs : Integrable (fun x : E ↦
            (α / q) * (f x ^ q / A) + (β / q) * (g x ^ q / B)) volume :=
          ((hf_int.div_const A).const_mul (α / q)).add ((hg_int.div_const B).const_mul (β / q))
        calc ∫ x : E, (f x / sA) ^ α * (g x / sB) ^ β
            ≤ ∫ x : E, ((α / q) * (f x ^ q / A) + (β / q) * (g x ^ q / B)) :=
              integral_mono hint_lhs hint_rhs hdiv_le
          _ = (α / q) * (A / A) + (β / q) * (B / B) := by
              rw [integral_add ((hf_int.div_const A).const_mul _)
                ((hg_int.div_const B).const_mul _),
                integral_const_mul, integral_const_mul, integral_div, integral_div]
          _ = 1 := by rw [div_self hA_pos.ne', div_self hB_pos.ne', mul_one, mul_one, hconj]
      have hlhs_eq : ∫ x : E, (f x / sA) ^ α * (g x / sB) ^ β =
          (∫ x : E, f x ^ α * g x ^ β) / (A ^ (α / q) * B ^ (β / q)) := by
        have h1 : sA ^ α = A ^ (α / q) := by
          dsimp only [sA]; rw [← Real.rpow_mul hA_pos.le]; congr 1; ring
        have h2 : sB ^ β = B ^ (β / q) := by
          dsimp only [sB]; rw [← Real.rpow_mul hB_pos.le]; congr 1; ring
        rw [← integral_div]
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        dsimp only
        rw [Real.div_rpow (hf_nn x) hsA_pos.le, Real.div_rpow (hg_nn x) hsB_pos.le, h1, h2]
        ring
      rw [hlhs_eq, div_le_one (by positivity)] at hscale
      exact hscale

private lemma integrable_and_integral_rpow_mul3_le {q α β γ : ℝ}
    (hq : 0 < q) (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hsum : α + β + γ = q)
    {f g h : E → ℝ} (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x) (hh_nn : ∀ x, 0 ≤ h x)
    (hf_m : AEStronglyMeasurable f volume) (hg_m : AEStronglyMeasurable g volume)
    (hh_m : AEStronglyMeasurable h volume)
    (hf_int : Integrable (fun x ↦ f x ^ q) volume)
    (hg_int : Integrable (fun x ↦ g x ^ q) volume)
    (hh_int : Integrable (fun x ↦ h x ^ q) volume) :
    Integrable (fun x ↦ f x ^ α * g x ^ β * h x ^ γ) volume ∧
    ∫ x : E, f x ^ α * g x ^ β * h x ^ γ ≤
      (∫ x : E, f x ^ q) ^ (α / q) * (∫ x : E, g x ^ q) ^ (β / q) *
        (∫ x : E, h x ^ q) ^ (γ / q) := by
  have hαβ : 0 < α + β := by linarith
  set u : E → ℝ := fun x ↦ (f x ^ α * g x ^ β) ^ (1 / (α + β))
  have hu_nn : ∀ x, 0 ≤ u x := fun x ↦
    Real.rpow_nonneg (mul_nonneg (Real.rpow_nonneg (hf_nn x) _) (Real.rpow_nonneg (hg_nn x) _)) _
  have hu_m : AEStronglyMeasurable u volume :=
    (((hf_m.aemeasurable.pow_const α).mul
      (hg_m.aemeasurable.pow_const β)).pow_const (1 / (α + β))).aestronglyMeasurable
  have hu_pow : ∀ x, u x ^ (α + β) = f x ^ α * g x ^ β := fun x ↦ by
    dsimp only [u]
    rw [← Real.rpow_mul (mul_nonneg (Real.rpow_nonneg (hf_nn x) _) (Real.rpow_nonneg (hg_nn x) _)),
      one_div_mul_cancel hαβ.ne', Real.rpow_one]
  have hu_q : ∀ x, u x ^ q = f x ^ (α * q / (α + β)) * g x ^ (β * q / (α + β)) := fun x ↦ by
    dsimp only [u]
    rw [← Real.rpow_mul (mul_nonneg (Real.rpow_nonneg (hf_nn x) _) (Real.rpow_nonneg (hg_nn x) _)),
      Real.mul_rpow (Real.rpow_nonneg (hf_nn x) _) (Real.rpow_nonneg (hg_nn x) _),
      ← Real.rpow_mul (hf_nn x), ← Real.rpow_mul (hg_nn x)]
    congr 2 <;> ring
  have h1 := integrable_and_integral_rpow_mul_rpow_le hq
    (div_pos (mul_pos hα hq) hαβ) (div_pos (mul_pos hβ hq) hαβ)
    (by field_simp [hαβ.ne']) hf_nn hg_nn hf_m hg_m hf_int hg_int
  have hu_int : Integrable (fun x ↦ u x ^ q) volume :=
    h1.1.congr (.of_forall fun x ↦ (hu_q x).symm)
  have h2 := integrable_and_integral_rpow_mul_rpow_le hq hαβ hγ hsum
    hu_nn hh_nn hu_m hh_m hu_int hh_int
  refine ⟨h2.1.congr (.of_forall fun x ↦ by dsimp only; rw [hu_pow x]), ?_⟩
  have hEq : ∫ x : E, f x ^ α * g x ^ β * h x ^ γ = ∫ x : E, u x ^ (α + β) * h x ^ γ :=
    integral_congr_ae (.of_forall fun x ↦ by dsimp only; rw [hu_pow x])
  rw [hEq]
  have hA_nn : 0 ≤ ∫ x : E, f x ^ q := integral_nonneg fun x ↦ Real.rpow_nonneg (hf_nn x) _
  have hB_nn : 0 ≤ ∫ x : E, g x ^ q := integral_nonneg fun x ↦ Real.rpow_nonneg (hg_nn x) _
  have hC_nn : 0 ≤ ∫ x : E, h x ^ q := integral_nonneg fun x ↦ Real.rpow_nonneg (hh_nn x) _
  have hU_le : (∫ x : E, u x ^ q) ^ ((α + β) / q) ≤
      (∫ x : E, f x ^ q) ^ (α / q) * (∫ x : E, g x ^ q) ^ (β / q) := by
    have hUeq : ∫ x : E, u x ^ q =
        ∫ x : E, f x ^ (α * q / (α + β)) * g x ^ (β * q / (α + β)) :=
      integral_congr_ae (.of_forall hu_q)
    rw [hUeq]
    calc (∫ x : E, f x ^ (α * q / (α + β)) * g x ^ (β * q / (α + β))) ^ ((α + β) / q)
        ≤ ((∫ x : E, f x ^ q) ^ (α * q / (α + β) / q) *
            (∫ x : E, g x ^ q) ^ (β * q / (α + β) / q)) ^ ((α + β) / q) :=
          Real.rpow_le_rpow
            (integral_nonneg fun x ↦ mul_nonneg (Real.rpow_nonneg (hf_nn x) _)
              (Real.rpow_nonneg (hg_nn x) _))
            h1.2 (div_nonneg hαβ.le hq.le)
      _ = (∫ x : E, f x ^ q) ^ (α / q) * (∫ x : E, g x ^ q) ^ (β / q) := by
          rw [Real.mul_rpow (Real.rpow_nonneg hA_nn _) (Real.rpow_nonneg hB_nn _),
            ← Real.rpow_mul hA_nn, ← Real.rpow_mul hB_nn]
          congr 2 <;> field_simp [hq.ne', hαβ.ne']
  exact h2.2.trans (mul_le_mul_of_nonneg_right hU_le (Real.rpow_nonneg hC_nn _))

private lemma integral_abs_rpow_q_le [Nontrivial E] {s q : ℝ} {hs : 0 < s}
    (hq : IsHarmonicSobolevSubcritical E s q) [Fact (1 ≤ ENNReal.ofReal q)]
    (v : HarmonicFracSobolev E hs) :
    ∫ x : E, |v.toFracSobolev.toLp x| ^ q ≤
      (‖harmonicToLpQCLM (E := E) hs hq.1.le hq.2‖ * ‖v‖) ^ q := by
  have hq0 : 0 < q := by linarith [hq.1]
  rw [← norm_harmonicToLpQCLM_rpow_eq_integral hs hq.1.le hq.2 v]
  exact Real.rpow_le_rpow (norm_nonneg _) ((harmonicToLpQCLM (E := E) hs hq.1.le hq.2).le_opNorm v)
    hq0.le

private lemma integral_norm_toLp_rpow_q_le [Nontrivial E] {s q : ℝ} {hs : 0 < s}
    (hq : IsHarmonicSobolevSubcritical E s q) [Fact (1 ≤ ENNReal.ofReal q)]
    (ψ : ComplexHarmonicFracSobolev E hs) :
    ∫ x : E, ‖ψ.toLp x‖ ^ q ≤
      (4 * ‖harmonicToLpQCLM (E := E) hs hq.1.le hq.2‖ * ‖ψ‖) ^ q := by
  have hq0 : 0 < q := by linarith [hq.1]
  have hq_nn : 0 ≤ q := hq0.le
  let M_J := ‖harmonicToLpQCLM (E := E) hs hq.1.le hq.2‖
  have hMJ_nn : 0 ≤ M_J := norm_nonneg _
  have hpt : (fun x : E ↦ ‖ψ.toLp x‖ ^ q) ≤ᵐ[volume]
      fun x : E ↦ (2 : ℝ) ^ q * (|ψ.re.toFracSobolev.toLp x| ^ q +
        |ψ.im.toFracSobolev.toLp x| ^ q) := by
    filter_upwards [ComplexHarmonicFracSobolev.norm_toLp_sq_ae ψ] with x hx
    have hle : ‖ψ.toLp x‖ ≤ |ψ.re.toFracSobolev.toLp x| + |ψ.im.toFracSobolev.toLp x| := by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [hx]; nlinarith [sq_abs (ψ.re.toFracSobolev.toLp x), sq_abs (ψ.im.toFracSobolev.toLp x),
        abs_nonneg (ψ.re.toFracSobolev.toLp x), abs_nonneg (ψ.im.toFracSobolev.toLp x)]
    have hmax : |ψ.re.toFracSobolev.toLp x| + |ψ.im.toFracSobolev.toLp x| ≤
        2 * max |ψ.re.toFracSobolev.toLp x| |ψ.im.toFracSobolev.toLp x| := by
      linarith [le_max_left |ψ.re.toFracSobolev.toLp x| |ψ.im.toFracSobolev.toLp x|,
        le_max_right |ψ.re.toFracSobolev.toLp x| |ψ.im.toFracSobolev.toLp x|]
    have hpow := Real.rpow_le_rpow (norm_nonneg _) (hle.trans hmax) hq_nn
    rw [Real.mul_rpow (by positivity) (le_trans (abs_nonneg _) (le_max_left _ _))] at hpow
    have hmpow : (max |ψ.re.toFracSobolev.toLp x| |ψ.im.toFracSobolev.toLp x|) ^ q ≤
        |ψ.re.toFracSobolev.toLp x| ^ q + |ψ.im.toFracSobolev.toLp x| ^ q := by
      rcases le_total |ψ.re.toFracSobolev.toLp x| |ψ.im.toFracSobolev.toLp x| with h | h
      · rw [max_eq_right h]; linarith [Real.rpow_nonneg (abs_nonneg (ψ.re.toFracSobolev.toLp x)) q]
      · rw [max_eq_left h]; linarith [Real.rpow_nonneg (abs_nonneg (ψ.im.toFracSobolev.toLp x)) q]
    exact hpow.trans (mul_le_mul_of_nonneg_left hmpow (by positivity))
  have hint_rhs : Integrable (fun x : E ↦
      (2 : ℝ) ^ q * (|ψ.re.toFracSobolev.toLp x| ^ q + |ψ.im.toFracSobolev.toLp x| ^ q)) volume :=
    ((integrable_abs_rpow_q hq ψ.re).add (integrable_abs_rpow_q hq ψ.im)).const_mul _
  have h1 : ∫ x : E, ‖ψ.toLp x‖ ^ q ≤ (2 : ℝ) ^ q *
      ((M_J * ‖ψ‖) ^ q + (M_J * ‖ψ‖) ^ q) := by
    calc ∫ x : E, ‖ψ.toLp x‖ ^ q
        ≤ ∫ x : E, (2 : ℝ) ^ q * (|ψ.re.toFracSobolev.toLp x| ^ q +
            |ψ.im.toFracSobolev.toLp x| ^ q) :=
          integral_mono_ae (integrable_norm_toLp_rpow_q hq ψ) hint_rhs hpt
      _ = (2 : ℝ) ^ q * ((∫ x : E, |ψ.re.toFracSobolev.toLp x| ^ q) +
            (∫ x : E, |ψ.im.toFracSobolev.toLp x| ^ q)) := by
          rw [integral_const_mul, integral_add (integrable_abs_rpow_q hq ψ.re)
            (integrable_abs_rpow_q hq ψ.im)]
      _ ≤ (2 : ℝ) ^ q * ((M_J * ‖ψ.re‖) ^ q + (M_J * ‖ψ.im‖) ^ q) :=
          mul_le_mul_of_nonneg_left (add_le_add (integral_abs_rpow_q_le hq ψ.re)
            (integral_abs_rpow_q_le hq ψ.im)) (by positivity)
      _ ≤ (2 : ℝ) ^ q * ((M_J * ‖ψ‖) ^ q + (M_J * ‖ψ‖) ^ q) :=
          mul_le_mul_of_nonneg_left (add_le_add
            (Real.rpow_le_rpow (by positivity)
              (mul_le_mul_of_nonneg_left (norm_re_le ψ) hMJ_nn) hq_nn)
            (Real.rpow_le_rpow (by positivity)
              (mul_le_mul_of_nonneg_left (norm_im_le ψ) hMJ_nn) hq_nn)) (by positivity)
  have h2 : (2 : ℝ) ^ q * ((M_J * ‖ψ‖) ^ q + (M_J * ‖ψ‖) ^ q) ≤ (4 * M_J * ‖ψ‖) ^ q := by
    have h2le : (2 : ℝ) ≤ (2 : ℝ) ^ q := by
      have : (2 : ℝ) ^ (1 : ℝ) ≤ (2 : ℝ) ^ q :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [hq.1])
      simpa using this
    have heq : (4 * M_J * ‖ψ‖) ^ q = (2 : ℝ) ^ q * ((2 : ℝ) ^ q * (M_J * ‖ψ‖) ^ q) := by
      rw [show 4 * M_J * ‖ψ‖ = 2 * (2 * (M_J * ‖ψ‖)) by ring,
        Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity)]
    rw [heq, show (M_J * ‖ψ‖) ^ q + (M_J * ‖ψ‖) ^ q = 2 * (M_J * ‖ψ‖) ^ q by ring]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right h2le (Real.rpow_nonneg (by positivity) _)) (by positivity)
  exact h1.trans h2

end Helpers

/-! ### 2. First-Order Expansion of the Real Action Derivative -/

section FirstOrderPairing

/-- Real directional action pairing `dS_λ(φ)[w] = Re ⟨S'_λ(φ), w⟩` for a complex state `φ` and real
test direction `w`. -/
def realActionPairing {s : ℝ} {hs : 0 < s} (q lam : ℝ)
    (φ : ComplexHarmonicFracSobolev E hs) (w : HarmonicFracSobolev E hs) : ℝ :=
  harmonicSchrodingerForm w φ.re - lam * ⟪w.toFracSobolev.toLp, φ.re.toFracSobolev.toLp⟫_ℝ -
    ∫ x : E, ‖φ.toLp x‖ ^ (q - 2) * (w.toFracSobolev.toLp x * φ.re.toFracSobolev.toLp x)

theorem realActionPairing_def {s : ℝ} {hs : 0 < s} (q lam : ℝ)
    (φ : ComplexHarmonicFracSobolev E hs) (w : HarmonicFracSobolev E hs) :
    realActionPairing q lam φ w =
      harmonicSchrodingerForm w φ.re -
        lam * ⟪w.toFracSobolev.toLp, φ.re.toFracSobolev.toLp⟫_ℝ -
        ∫ x : E, ‖φ.toLp x‖ ^ (q - 2) * (w.toFracSobolev.toLp x * φ.re.toFracSobolev.toLp x) := by
  rw [realActionPairing]

private lemma abs_rpow_sub_rpow_le_on_Icc {p a b x y : ℝ} (ha : 0 < a)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    |x ^ p - y ^ p| ≤ |p| * max (a ^ (p - 1)) (b ^ (p - 1)) * |x - y| := by
  have hderiv : ∀ t ∈ Icc a b, HasDerivAt (fun s : ℝ ↦ s ^ p) (p * t ^ (p - 1)) t := fun t ht ↦
    Real.hasDerivAt_rpow_const (Or.inl (lt_of_lt_of_le ha ht.1).ne')
  have hbound : ∀ t ∈ Icc a b, ‖p * t ^ (p - 1)‖ ≤ |p| * max (a ^ (p - 1)) (b ^ (p - 1)) := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le ha ht.1
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg ht_pos.le _)]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg p)
    by_cases hp : 0 ≤ p - 1
    · exact (Real.rpow_le_rpow ht_pos.le ht.2 hp).trans (le_max_right _ _)
    · exact (Real.rpow_le_rpow_of_nonpos ha ht.1 (le_of_not_ge hp)).trans (le_max_left _ _)
  have hconv : Convex ℝ (Icc a b) := convex_Icc a b
  have hlip := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht ↦ (hderiv t ht).hasDerivWithinAt) hbound hy hx
  simpa only [Real.norm_eq_abs] using hlip

private lemma pointwise_deriv_remainder_small {q a b c : ℝ} (hq : 2 < q)
    (ha : |a| ≤ 2 * Real.sqrt (b ^ 2 + c ^ 2)) :
    |((a + b) ^ 2 + c ^ 2) ^ ((q - 2) / 2) * (a + b) - |a| ^ (q - 2) * a -
        (q - 1) * |a| ^ (q - 2) * b| ≤
      ((3 : ℝ) ^ (q - 1) + (2 : ℝ) ^ (q - 1) + (q - 1) * (2 : ℝ) ^ (q - 2)) *
        Real.sqrt (b ^ 2 + c ^ 2) ^ (q - 1) := by
  set ρ := Real.sqrt (b ^ 2 + c ^ 2)
  have hρ_nn : 0 ≤ ρ := Real.sqrt_nonneg _
  have hρ_sq : ρ ^ 2 = b ^ 2 + c ^ 2 := Real.sq_sqrt (by positivity)
  have hb_le : |b| ≤ ρ := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg c])
  have hab_le : |a + b| ≤ 3 * ρ := (abs_add_le a b).trans (by linarith)
  have hnorm_sq : (a + b) ^ 2 + c ^ 2 ≤ (3 * ρ) ^ 2 := by
    have h1 : (a + b) ^ 2 + c ^ 2 = a ^ 2 + 2 * a * b + ρ ^ 2 := by rw [hρ_sq]; ring
    have ha2 : a ^ 2 ≤ 4 * ρ ^ 2 := by nlinarith [sq_abs a, abs_nonneg a, ha, hρ_nn]
    have hab : 2 * a * b ≤ 4 * ρ ^ 2 := by
      have : |a * b| ≤ 2 * ρ ^ 2 := by
        rw [abs_mul]; nlinarith [ha, hb_le, abs_nonneg a, abs_nonneg b, hρ_nn]
      linarith [(abs_le.mp this).2]
    linarith
  have ht1 : |((a + b) ^ 2 + c ^ 2) ^ ((q - 2) / 2) * (a + b)| ≤
    (3 : ℝ) ^ (q - 1) * ρ ^ (q - 1) := by
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    have hp1 : ((a + b) ^ 2 + c ^ 2) ^ ((q - 2) / 2) ≤ (3 * ρ) ^ (q - 2) := by
      calc ((a + b) ^ 2 + c ^ 2) ^ ((q - 2) / 2)
          ≤ ((3 * ρ) ^ 2) ^ ((q - 2) / 2) :=
            Real.rpow_le_rpow (by positivity) hnorm_sq (by linarith)
        _ = (3 * ρ) ^ (q - 2) := by
            rw [← Real.rpow_natCast (3 * ρ) 2, ← Real.rpow_mul (by positivity)]
            congr 1; push_cast; ring
    calc ((a + b) ^ 2 + c ^ 2) ^ ((q - 2) / 2) * |a + b|
        ≤ (3 * ρ) ^ (q - 2) * (3 * ρ) :=
          mul_le_mul hp1 hab_le (abs_nonneg _) (Real.rpow_nonneg (by positivity) _)
      _ = (3 * ρ) ^ (q - 1) := by
          by_cases hρ0 : ρ = 0
          · simp [hρ0, Real.zero_rpow (show q - 1 ≠ 0 by linarith)]
          · rw [← Real.rpow_add_one (by positivity : (3 * ρ) ≠ 0)]; congr 1; ring
      _ = (3 : ℝ) ^ (q - 1) * ρ ^ (q - 1) := Real.mul_rpow (by positivity) hρ_nn
  have ht2 : |(|a| ^ (q - 2) * a)| ≤ (2 : ℝ) ^ (q - 1) * ρ ^ (q - 1) := by
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg a) _)]
    have h1 : |a| ^ (q - 2) * |a| = |a| ^ (q - 1) := by
      by_cases ha0 : a = 0
      · simp [ha0, Real.zero_rpow (show q - 1 ≠ 0 by linarith)]
      · rw [← Real.rpow_add_one (abs_ne_zero.mpr ha0)]; congr 1; ring
    rw [h1]
    calc |a| ^ (q - 1) ≤ (2 * ρ) ^ (q - 1) :=
          Real.rpow_le_rpow (abs_nonneg a) ha (by linarith)
      _ = (2 : ℝ) ^ (q - 1) * ρ ^ (q - 1) := Real.mul_rpow (by positivity) hρ_nn
  have ht3 : |(q - 1) * |a| ^ (q - 2) * b| ≤ (q - 1) * (2 : ℝ) ^ (q - 2) * ρ ^ (q - 1) := by
    rw [abs_mul, abs_mul, abs_of_pos (show 0 < q - 1 by linarith),
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg a) _)]
    have h1 : |a| ^ (q - 2) ≤ (2 * ρ) ^ (q - 2) :=
      Real.rpow_le_rpow (abs_nonneg a) ha (by linarith)
    calc (q - 1) * |a| ^ (q - 2) * |b|
        ≤ (q - 1) * (2 * ρ) ^ (q - 2) * ρ :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 (by linarith)) hb_le (abs_nonneg b)
            (mul_nonneg (by linarith) (Real.rpow_nonneg (by positivity) _))
      _ = (q - 1) * ((2 : ℝ) ^ (q - 2) * ρ ^ (q - 2)) * ρ := by
          rw [Real.mul_rpow (by positivity) hρ_nn]
      _ = (q - 1) * (2 : ℝ) ^ (q - 2) * (ρ ^ (q - 2) * ρ) := by ring
      _ = (q - 1) * (2 : ℝ) ^ (q - 2) * ρ ^ (q - 1) := by
          congr 1
          by_cases hρ0 : ρ = 0
          · simp [hρ0, Real.zero_rpow (show q - 1 ≠ 0 by linarith)]
          · rw [← Real.rpow_add_one hρ0]; congr 1; ring
  have htri : |((a + b) ^ 2 + c ^ 2) ^ ((q - 2) / 2) * (a + b) - |a| ^ (q - 2) * a -
      (q - 1) * |a| ^ (q - 2) * b| ≤
      |((a + b) ^ 2 + c ^ 2) ^ ((q - 2) / 2) * (a + b)| + |(|a| ^ (q - 2) * a)| +
        |(q - 1) * |a| ^ (q - 2) * b| :=
    (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
  linarith

private lemma pointwise_deriv_remainder_large {q a b c : ℝ} (hq : 2 < q)
    (ha : 2 * Real.sqrt (b ^ 2 + c ^ 2) < |a|) :
    |((a + b) ^ 2 + c ^ 2) ^ ((q - 2) / 2) * (a + b) - |a| ^ (q - 2) * a -
        (q - 1) * |a| ^ (q - 2) * b| ≤
      ((3 / 2) * |q - 2| * max (((1 : ℝ) / 4) ^ ((q - 4) / 2)) ((4 : ℝ) ^ ((q - 4) / 2)) +
        (q - 2) * ((15 / 2) * |q - 4| *
          max (((1 : ℝ) / 4) ^ ((q - 6) / 2)) ((4 : ℝ) ^ ((q - 6) / 2)) +
          5 * max (((1 : ℝ) / 4) ^ ((q - 4) / 2)) ((4 : ℝ) ^ ((q - 4) / 2)))) *
        |a| ^ (q - 3) * Real.sqrt (b ^ 2 + c ^ 2) ^ 2 := by
  set ρ := Real.sqrt (b ^ 2 + c ^ 2)
  have hρ_nn : 0 ≤ ρ := Real.sqrt_nonneg _
  have hρ_sq : ρ ^ 2 = b ^ 2 + c ^ 2 := Real.sq_sqrt (by positivity)
  have hb_le : |b| ≤ ρ := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg c])
  have ha_pos : 0 < |a| := lt_of_le_of_lt (by positivity) ha
  have ha2_pos : 0 < a ^ 2 := by rw [← sq_abs]; positivity
  set r : ℝ → ℝ := fun t ↦ (a + t * b) ^ 2 + (t * c) ^ 2
  have hr_bounds : ∀ t ∈ Icc (0 : ℝ) 1, r t ∈ Icc (a ^ 2 / 4) (4 * a ^ 2) := fun t ht ↦ by
    have htb : |t * b| ≤ |a| / 2 := by
      rw [abs_mul, abs_of_nonneg ht.1]
      calc t * |b| ≤ 1 * ρ := mul_le_mul ht.2 hb_le (abs_nonneg b) zero_le_one
        _ ≤ |a| / 2 := by linarith
    have hab_lb : |a| / 2 ≤ |a + t * b| := by
      have := abs_sub_abs_le_abs_sub a (-(t * b))
      rw [sub_neg_eq_add, abs_neg] at this; linarith
    have hab_ub : |a + t * b| ≤ (3 / 2) * |a| := (abs_add_le a (t * b)).trans (by linarith)
    have htc : |t * c| ≤ |a| / 2 := by
      rw [abs_mul, abs_of_nonneg ht.1]
      have hc_le : |c| ≤ ρ := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg b])
      calc t * |c| ≤ 1 * ρ := mul_le_mul ht.2 hc_le (abs_nonneg c) zero_le_one
        _ ≤ |a| / 2 := by linarith
    constructor
    · have hsq : a ^ 2 / 4 ≤ (a + t * b) ^ 2 := by
        nlinarith [sq_abs a, sq_abs (a + t * b), hab_lb, ha_pos]
      linarith [sq_nonneg (t * c)]
    · have h1 : (a + t * b) ^ 2 ≤ (9 / 4) * a ^ 2 := by
        nlinarith [sq_abs a, sq_abs (a + t * b), hab_ub, ha_pos]
      have h2 : (t * c) ^ 2 ≤ a ^ 2 / 4 := by
        nlinarith [sq_abs a, sq_abs (t * c), htc, ha_pos, abs_nonneg (t * c)]
      linarith
  set g : ℝ → ℝ := fun t ↦ r t ^ ((q - 2) / 2) * (a + t * b)
  set g' : ℝ → ℝ := fun t ↦
    (q - 2) * r t ^ ((q - 4) / 2) * ((a + t * b) * b + t * c ^ 2) * (a + t * b) +
      r t ^ ((q - 2) / 2) * b
  have hg_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g (g' t) t := fun t ht ↦ by
    have hrt_pos : 0 < r t := lt_of_lt_of_le (by positivity) (hr_bounds t ht).1
    have h1 : HasDerivAt (fun τ ↦ a + τ * b) b t := by
      simpa only [one_mul] using ((hasDerivAt_id' t).mul_const b).const_add a
    have h2 : HasDerivAt (fun τ ↦ τ * c) c t := by
      simpa only [one_mul] using (hasDerivAt_id' t).mul_const c
    have hr_d : HasDerivAt r (2 * ((a + t * b) * b + t * c ^ 2)) t := by
      have hd := (h1.pow 2).add (h2.pow 2)
      convert hd using 1; ring
    have hrp_d : HasDerivAt (fun τ ↦ r τ ^ ((q - 2) / 2))
        (((q - 2) / 2) * r t ^ ((q - 2) / 2 - 1) * (2 * ((a + t * b) * b + t * c ^ 2))) t :=
      (Real.hasDerivAt_rpow_const (Or.inl hrt_pos.ne')).comp t hr_d
    have hprod := hrp_d.mul h1
    convert hprod using 1
    rw [show (q - 2) / 2 - 1 = (q - 4) / 2 by ring]
    ring
  have hr0_pow : ∀ p : ℝ, r 0 ^ (p / 2) = |a| ^ p := fun p ↦ by
    rw [show r 0 = |a| ^ 2 by dsimp only [r]; rw [sq_abs]; ring,
      ← Real.rpow_natCast |a| 2, ← Real.rpow_mul (abs_nonneg a)]
    congr 1; push_cast; ring
  have hg0 : g 0 = |a| ^ (q - 2) * a := by
    dsimp only [g]; rw [hr0_pow (q - 2)]; ring
  have hg1 : g 1 = ((a + b) ^ 2 + c ^ 2) ^ ((q - 2) / 2) * (a + b) := by
    dsimp only [g, r]; ring_nf
  have hg'0 : g' 0 = (q - 1) * |a| ^ (q - 2) * b := by
    dsimp only [g']
    rw [hr0_pow (q - 4), hr0_pow (q - 2)]
    have hcomb : |a| ^ (q - 4) * a ^ 2 = |a| ^ (q - 2) := by
      rw [← sq_abs a, ← Real.rpow_natCast |a| 2, ← Real.rpow_add ha_pos]; congr 1; push_cast; ring
    calc (q - 2) * |a| ^ (q - 4) * ((a + 0 * b) * b + 0 * c ^ 2) * (a + 0 * b) +
          |a| ^ (q - 2) * b
        = (q - 2) * (|a| ^ (q - 4) * a ^ 2) * b + |a| ^ (q - 2) * b := by ring
      _ = (q - 2) * |a| ^ (q - 2) * b + |a| ^ (q - 2) * b := by rw [hcomb]
      _ = (q - 1) * |a| ^ (q - 2) * b := by ring
  set φ_mvt : ℝ → ℝ := fun t ↦ g t - g 0 - t * g' 0
  have hφ_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ_mvt (g' t - g' 0) t := fun t ht ↦ by
    simpa only [one_mul] using
      ((hg_deriv t ht).sub_const (g 0)).fun_sub ((hasDerivAt_id' t).mul_const (g' 0))
  obtain ⟨t₀, ht₀_mem, ht₀_eq⟩ := exists_hasDerivAt_eq_slope φ_mvt (fun t ↦ g' t - g' 0)
    zero_lt_one (fun t ht ↦ (hφ_deriv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ hφ_deriv t ⟨ht.1.le, ht.2.le⟩)
  have ht₀_icc : t₀ ∈ Icc (0 : ℝ) 1 := ⟨ht₀_mem.1.le, ht₀_mem.2.le⟩
  have hrem_eq : ((a + b) ^ 2 + c ^ 2) ^ ((q - 2) / 2) * (a + b) - |a| ^ (q - 2) * a -
      (q - 1) * |a| ^ (q - 2) * b = g' t₀ - g' 0 := by
    have h1 : φ_mvt 1 - φ_mvt 0 = g' t₀ - g' 0 := by
      have := ht₀_eq; simp only [sub_zero, div_one] at this; exact this.symm
    have h2 : φ_mvt 1 - φ_mvt 0 = g 1 - g 0 - g' 0 := by dsimp only [φ_mvt]; ring
    rw [← hg1, ← hg0, ← hg'0, ← h2, h1]
  rw [hrem_eq]
  set K1 : ℝ := max (((1 : ℝ) / 4) ^ ((q - 4) / 2)) ((4 : ℝ) ^ ((q - 4) / 2))
  set K2 : ℝ := max (((1 : ℝ) / 4) ^ ((q - 6) / 2)) ((4 : ℝ) ^ ((q - 6) / 2))
  have hK1_nn : 0 ≤ K1 := le_trans (Real.rpow_nonneg (by positivity) _) (le_max_left _ _)
  have hK2_nn : 0 ≤ K2 := le_trans (Real.rpow_nonneg (by positivity) _) (le_max_left _ _)
  have hpow_scale : ∀ p : ℝ,
      max ((a ^ 2 / 4) ^ p) ((4 * a ^ 2) ^ p) =
        max (((1 : ℝ) / 4) ^ p) ((4 : ℝ) ^ p) * |a| ^ (2 * p) := fun p ↦ by
    have h1 : (a ^ 2 / 4) ^ p = ((1 : ℝ) / 4) ^ p * |a| ^ (2 * p) := by
      rw [div_eq_mul_inv, mul_comm, ← one_div, Real.mul_rpow (by positivity) (sq_nonneg a),
        ← sq_abs a, ← Real.rpow_natCast |a| 2, ← Real.rpow_mul (abs_nonneg a)]
      congr 2
    have h2 : (4 * a ^ 2) ^ p = (4 : ℝ) ^ p * |a| ^ (2 * p) := by
      rw [Real.mul_rpow (by positivity) (sq_nonneg a), ← sq_abs a, ← Real.rpow_natCast |a| 2,
        ← Real.rpow_mul (abs_nonneg a)]
      congr 2
    rw [h1, h2, max_mul_of_nonneg _ _ (Real.rpow_nonneg (abs_nonneg a) _)]
  have hr_diff : |r t₀ - r 0| ≤ 3 * |a| * ρ := by
    rw [show r t₀ - r 0 = 2 * t₀ * a * b + t₀ ^ 2 * ρ ^ 2 by dsimp only [r]; rw [hρ_sq]; ring]
    have h1 : |2 * t₀ * a * b| ≤ 2 * |a| * ρ := by
      rw [abs_mul, abs_mul, abs_mul, show |(2 : ℝ)| = 2 by norm_num, abs_of_nonneg ht₀_icc.1]
      calc 2 * t₀ * |a| * |b| ≤ 2 * 1 * |a| * ρ := by gcongr; exact ht₀_icc.2
        _ = 2 * |a| * ρ := by ring
    have h2 : |t₀ ^ 2 * ρ ^ 2| ≤ |a| * ρ := by
      rw [abs_of_nonneg (by positivity)]
      have : t₀ ^ 2 ≤ 1 := by nlinarith [ht₀_icc.1, ht₀_icc.2]
      nlinarith [ha, hρ_nn]
    exact (abs_add_le _ _).trans (by linarith)
  have hrt_mem := hr_bounds t₀ ht₀_icc
  have hr0_mem := hr_bounds 0 ⟨le_rfl, zero_le_one⟩
  have hA_bd : |(r t₀ ^ ((q - 2) / 2) - r 0 ^ ((q - 2) / 2)) * b| ≤
      (3 / 2) * |q - 2| * K1 * |a| ^ (q - 3) * ρ ^ 2 := by
    rw [abs_mul]
    have hmvt := abs_rpow_sub_rpow_le_on_Icc (p := (q - 2) / 2) (by positivity) hrt_mem hr0_mem
    rw [show (q - 2) / 2 - 1 = (q - 4) / 2 by ring, hpow_scale ((q - 4) / 2), abs_div,
      show |(2 : ℝ)| = 2 by norm_num, show 2 * ((q - 4) / 2) = q - 4 by ring] at hmvt
    have hcomb : |a| ^ (q - 4) * |a| = |a| ^ (q - 3) := by
      rw [← Real.rpow_add_one ha_pos.ne']; congr 1; ring
    calc |r t₀ ^ ((q - 2) / 2) - r 0 ^ ((q - 2) / 2)| * |b|
        ≤ (|q - 2| / 2 * (K1 * |a| ^ (q - 4)) * (3 * |a| * ρ)) * ρ := by
          gcongr; exact hmvt.trans (mul_le_mul_of_nonneg_left hr_diff (by positivity))
      _ = (3 / 2) * |q - 2| * K1 * (|a| ^ (q - 4) * |a|) * ρ ^ 2 := by ring
      _ = (3 / 2) * |q - 2| * K1 * |a| ^ (q - 3) * ρ ^ 2 := by rw [hcomb]
  set X_t := ((a + t₀ * b) * b + t₀ * c ^ 2) * (a + t₀ * b)
  set X_0 := ((a + 0 * b) * b + 0 * c ^ 2) * (a + 0 * b)
  have hX_diff : |X_t - X_0| ≤ 5 * |a| * ρ ^ 2 := by
    have hEq : X_t - X_0 = 2 * t₀ * a * b ^ 2 + t₀ ^ 2 * b ^ 3 +
        t₀ * c ^ 2 * a + t₀ ^ 2 * c ^ 2 * b := by dsimp only [X_t, X_0]; ring
    rw [hEq]
    have hc2_le : c ^ 2 ≤ ρ ^ 2 := by linarith [hρ_sq, sq_nonneg b]
    have hb2_le : b ^ 2 ≤ ρ ^ 2 := by linarith [hρ_sq, sq_nonneg c]
    have ht2 : t₀ ^ 2 ≤ 1 := pow_le_one₀ ht₀_icc.1 ht₀_icc.2
    have h1 : |2 * t₀ * a * b ^ 2| ≤ 2 * |a| * ρ ^ 2 := by
      rw [abs_mul, abs_mul, abs_mul, show |(2 : ℝ)| = 2 by norm_num, abs_of_nonneg ht₀_icc.1,
        abs_of_nonneg (sq_nonneg b)]
      calc 2 * t₀ * |a| * b ^ 2 ≤ 2 * 1 * |a| * ρ ^ 2 := by gcongr; exact ht₀_icc.2
        _ = 2 * |a| * ρ ^ 2 := by ring
    have h2 : |t₀ ^ 2 * b ^ 3| ≤ |a| * ρ ^ 2 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg t₀), abs_pow]
      have hb3 : |b| ^ 3 ≤ ρ * ρ ^ 2 := by
        rw [show ρ * ρ ^ 2 = ρ ^ 3 by ring]
        exact pow_le_pow_left₀ (abs_nonneg b) hb_le 3
      have hle1 : t₀ ^ 2 * |b| ^ 3 ≤ ρ * ρ ^ 2 := by
        calc t₀ ^ 2 * |b| ^ 3 ≤ 1 * (ρ * ρ ^ 2) :=
              mul_le_mul ht2 hb3 (pow_nonneg (abs_nonneg b) 3) zero_le_one
          _ = ρ * ρ ^ 2 := one_mul _
      exact hle1.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg ρ))
    have h3 : |t₀ * c ^ 2 * a| ≤ |a| * ρ ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_nonneg ht₀_icc.1, abs_of_nonneg (sq_nonneg c)]
      calc t₀ * c ^ 2 * |a| ≤ 1 * ρ ^ 2 * |a| := by gcongr; exact ht₀_icc.2
        _ = |a| * ρ ^ 2 := by ring
    have h4 : |t₀ ^ 2 * c ^ 2 * b| ≤ |a| * ρ ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg t₀), abs_of_nonneg (sq_nonneg c)]
      have htc2 : t₀ ^ 2 * c ^ 2 ≤ ρ ^ 2 := by
        calc t₀ ^ 2 * c ^ 2 ≤ 1 * ρ ^ 2 := mul_le_mul ht2 hc2_le (sq_nonneg c) zero_le_one
          _ = ρ ^ 2 := one_mul _
      have hle1 : t₀ ^ 2 * c ^ 2 * |b| ≤ ρ ^ 2 * ρ :=
        mul_le_mul htc2 hb_le (abs_nonneg b) (sq_nonneg ρ)
      calc t₀ ^ 2 * c ^ 2 * |b| ≤ ρ * ρ ^ 2 := by linarith
        _ ≤ |a| * ρ ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg ρ)
    have htri : |2 * t₀ * a * b ^ 2 + t₀ ^ 2 * b ^ 3 + t₀ * c ^ 2 * a + t₀ ^ 2 * c ^ 2 * b| ≤
        |2 * t₀ * a * b ^ 2| + |t₀ ^ 2 * b ^ 3| + |t₀ * c ^ 2 * a| + |t₀ ^ 2 * c ^ 2 * b| :=
      (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
        (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
    linarith
  have hX0_bd : |X_0| ≤ a ^ 2 * ρ := by
    rw [show X_0 = a ^ 2 * b by dsimp only [X_0]; ring, abs_mul, abs_of_nonneg (sq_nonneg a)]
    exact mul_le_mul_of_nonneg_left hb_le (sq_nonneg a)
  have hrt_pow_bd : r t₀ ^ ((q - 4) / 2) ≤ K1 * |a| ^ (q - 4) := by
    have hrt_pos : 0 < r t₀ := lt_of_lt_of_le (by positivity) hrt_mem.1
    have hle : r t₀ ^ ((q - 4) / 2) ≤
      max ((a ^ 2 / 4) ^ ((q - 4) / 2)) ((4 * a ^ 2) ^ ((q - 4) / 2)) := by
      by_cases hq4 : 0 ≤ (q - 4) / 2
      · exact (Real.rpow_le_rpow hrt_pos.le hrt_mem.2 hq4).trans (le_max_right _ _)
      · exact (Real.rpow_le_rpow_of_nonpos (by positivity) hrt_mem.1 (le_of_not_ge hq4)).trans
          (le_max_left _ _)
    rw [hpow_scale ((q - 4) / 2), show 2 * ((q - 4) / 2) = q - 4 by ring] at hle
    exact hle
  have hB_bd : |r t₀ ^ ((q - 4) / 2) * X_t - r 0 ^ ((q - 4) / 2) * X_0| ≤
      ((15 / 2) * |q - 4| * K2 + 5 * K1) * |a| ^ (q - 3) * ρ ^ 2 := by
    rw [show r t₀ ^ ((q - 4) / 2) * X_t - r 0 ^ ((q - 4) / 2) * X_0 =
        r t₀ ^ ((q - 4) / 2) * (X_t - X_0) +
          (r t₀ ^ ((q - 4) / 2) - r 0 ^ ((q - 4) / 2)) * X_0 by ring]
    have hB1 : |r t₀ ^ ((q - 4) / 2) * (X_t - X_0)| ≤ 5 * K1 * |a| ^ (q - 3) * ρ ^ 2 := by
      rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg
        (lt_of_lt_of_le (by positivity) hrt_mem.1).le _)]
      have hcomb : |a| ^ (q - 4) * |a| = |a| ^ (q - 3) := by
        rw [← Real.rpow_add_one ha_pos.ne']; congr 1; ring
      calc r t₀ ^ ((q - 4) / 2) * |X_t - X_0|
          ≤ (K1 * |a| ^ (q - 4)) * (5 * |a| * ρ ^ 2) :=
            mul_le_mul hrt_pow_bd hX_diff (abs_nonneg _) (by positivity)
        _ = 5 * K1 * (|a| ^ (q - 4) * |a|) * ρ ^ 2 := by ring
        _ = 5 * K1 * |a| ^ (q - 3) * ρ ^ 2 := by rw [hcomb]
    have hB2 : |(r t₀ ^ ((q - 4) / 2) - r 0 ^ ((q - 4) / 2)) * X_0| ≤
        (15 / 2) * |q - 4| * K2 * |a| ^ (q - 3) * ρ ^ 2 := by
      rw [abs_mul]
      have hmvt := abs_rpow_sub_rpow_le_on_Icc (p := (q - 4) / 2) (by positivity) hrt_mem hr0_mem
      rw [show (q - 4) / 2 - 1 = (q - 6) / 2 by ring, hpow_scale ((q - 6) / 2), abs_div,
        show |(2 : ℝ)| = 2 by norm_num, show 2 * ((q - 6) / 2) = q - 6 by ring] at hmvt
      have hcomb : |a| ^ (q - 6) * |a| * a ^ 2 = |a| ^ (q - 3) := by
        rw [← sq_abs a, ← Real.rpow_add_one ha_pos.ne', ← Real.rpow_natCast |a| 2,
          ← Real.rpow_add ha_pos]
        congr 1; push_cast; ring
      have h3le15 : (3 / 2 : ℝ) ≤ 15 / 2 := by norm_num
      calc |r t₀ ^ ((q - 4) / 2) - r 0 ^ ((q - 4) / 2)| * |X_0|
          ≤ (|q - 4| / 2 * (K2 * |a| ^ (q - 6)) * (3 * |a| * ρ)) * (a ^ 2 * ρ) := by
            gcongr; exact hmvt.trans (mul_le_mul_of_nonneg_left hr_diff (by positivity))
        _ = (3 / 2) * |q - 4| * K2 * (|a| ^ (q - 6) * |a| * a ^ 2) * ρ ^ 2 := by ring
        _ = (3 / 2) * |q - 4| * K2 * |a| ^ (q - 3) * ρ ^ 2 := by rw [hcomb]
        _ ≤ (15 / 2) * |q - 4| * K2 * |a| ^ (q - 3) * ρ ^ 2 := by gcongr
    exact (abs_add_le _ _).trans (by linarith)
  have hsplit_g' : g' t₀ - g' 0 = (r t₀ ^ ((q - 2) / 2) - r 0 ^ ((q - 2) / 2)) * b +
      (q - 2) * (r t₀ ^ ((q - 4) / 2) * X_t - r 0 ^ ((q - 4) / 2) * X_0) := by
    dsimp only [g', X_t, X_0]; ring
  rw [hsplit_g']
  have hB_scaled : |(q - 2) * (r t₀ ^ ((q - 4) / 2) * X_t - r 0 ^ ((q - 4) / 2) * X_0)| ≤
      (q - 2) * (((15 / 2) * |q - 4| * K2 + 5 * K1) * |a| ^ (q - 3) * ρ ^ 2) := by
    rw [abs_mul, abs_of_pos (show 0 < q - 2 by linarith)]
    exact mul_le_mul_of_nonneg_left hB_bd (by linarith)
  exact (abs_add_le _ _).trans (by linarith)

private lemma pointwise_deriv_remainder_bound {q : ℝ} (hq : 2 < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ a b c : ℝ,
      |((a + b) ^ 2 + c ^ 2) ^ ((q - 2) / 2) * (a + b) - |a| ^ (q - 2) * a -
          (q - 1) * |a| ^ (q - 2) * b| ≤
        C * (if q ≤ 3 then (b ^ 2 + c ^ 2) ^ ((q - 1) / 2)
          else (b ^ 2 + c ^ 2) ^ ((q - 1) / 2) + |a| ^ (q - 3) * (b ^ 2 + c ^ 2)) := by
  set K1 : ℝ := max (((1 : ℝ) / 4) ^ ((q - 4) / 2)) ((4 : ℝ) ^ ((q - 4) / 2))
  set K2 : ℝ := max (((1 : ℝ) / 4) ^ ((q - 6) / 2)) ((4 : ℝ) ^ ((q - 6) / 2))
  set C1 : ℝ := (3 : ℝ) ^ (q - 1) + (2 : ℝ) ^ (q - 1) + (q - 1) * (2 : ℝ) ^ (q - 2)
  set C2 : ℝ := (3 / 2) * |q - 2| * K1 + (q - 2) * ((15 / 2) * |q - 4| * K2 + 5 * K1)
  have hK1_nn : 0 ≤ K1 := le_trans (Real.rpow_nonneg (by positivity) _) (le_max_left _ _)
  have hK2_nn : 0 ≤ K2 := le_trans (Real.rpow_nonneg (by positivity) _) (le_max_left _ _)
  have hC1_nn : 0 ≤ C1 := by
    have : 0 ≤ q - 1 := by linarith
    positivity
  have hC2_nn : 0 ≤ C2 := by
    have : 0 ≤ q - 2 := by linarith
    positivity
  set C : ℝ := max C1 C2 + 1
  refine ⟨C, by linarith [le_trans hC1_nn (le_max_left C1 C2)], fun a b c ↦ ?_⟩
  set ρ := Real.sqrt (b ^ 2 + c ^ 2)
  have hρ_nn : 0 ≤ ρ := Real.sqrt_nonneg _
  have hρ_sq : ρ ^ 2 = b ^ 2 + c ^ 2 := Real.sq_sqrt (by positivity)
  have hρ_pow : (b ^ 2 + c ^ 2) ^ ((q - 1) / 2) = ρ ^ (q - 1) := by
    rw [← hρ_sq, ← Real.rpow_natCast ρ 2, ← Real.rpow_mul hρ_nn]; congr 1; push_cast; ring
  have hC1_le : C1 ≤ C := (le_max_left C1 C2).trans (by linarith)
  have hC2_le : C2 ≤ C := (le_max_right C1 C2).trans (by linarith)
  by_cases ha : |a| ≤ 2 * ρ
  · have htot := pointwise_deriv_remainder_small hq ha
    split_ifs
    · rw [hρ_pow]
      exact htot.trans (mul_le_mul_of_nonneg_right hC1_le (Real.rpow_nonneg hρ_nn _))
    · rw [hρ_pow]
      have hnn2 : 0 ≤ |a| ^ (q - 3) * (b ^ 2 + c ^ 2) := by positivity
      calc _ ≤ C1 * ρ ^ (q - 1) := htot
        _ ≤ C * ρ ^ (q - 1) := mul_le_mul_of_nonneg_right hC1_le (Real.rpow_nonneg hρ_nn _)
        _ ≤ C * (ρ ^ (q - 1) + |a| ^ (q - 3) * (b ^ 2 + c ^ 2)) := by nlinarith
  · push Not at ha
    have hrem := pointwise_deriv_remainder_large hq ha
    split_ifs with hq3
    · rw [hρ_pow]
      have hle_ρ : |a| ^ (q - 3) * ρ ^ 2 ≤ ρ ^ (q - 1) := by
        by_cases hρ0 : ρ = 0
        · simp [hρ0, Real.zero_rpow (show q - 1 ≠ 0 by linarith)]
        · have hρ_pos : 0 < ρ := lt_of_le_of_ne hρ_nn (Ne.symm hρ0)
          have h1 : |a| ^ (q - 3) ≤ ρ ^ (q - 3) :=
            Real.rpow_le_rpow_of_nonpos hρ_pos (by linarith) (by linarith)
          calc |a| ^ (q - 3) * ρ ^ 2 ≤ ρ ^ (q - 3) * ρ ^ 2 :=
                mul_le_mul_of_nonneg_right h1 (by positivity)
            _ = ρ ^ (q - 1) := by
                rw [← Real.rpow_natCast ρ 2, ← Real.rpow_add hρ_pos]; congr 1; push_cast; ring
      calc _ ≤ C2 * |a| ^ (q - 3) * ρ ^ 2 := hrem
        _ ≤ C2 * ρ ^ (q - 1) := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hle_ρ hC2_nn
        _ ≤ C * ρ ^ (q - 1) := mul_le_mul_of_nonneg_right hC2_le (Real.rpow_nonneg hρ_nn _)
    · rw [hρ_pow, ← hρ_sq]
      have hnn1 : 0 ≤ ρ ^ (q - 1) := Real.rpow_nonneg hρ_nn _
      have hnn2 : 0 ≤ |a| ^ (q - 3) * ρ ^ 2 := by positivity
      calc _ ≤ C2 * (|a| ^ (q - 3) * ρ ^ 2) := by rw [← mul_assoc]; exact hrem
        _ ≤ C * (|a| ^ (q - 3) * ρ ^ 2) := mul_le_mul_of_nonneg_right hC2_le hnn2
        _ ≤ C * (ρ ^ (q - 1) + |a| ^ (q - 3) * ρ ^ 2) := by nlinarith

theorem integrable_complex_power_pair [Nontrivial E] {s q : ℝ} {hs : 0 < s}
    (hq : IsHarmonicSobolevSubcritical E s q) (ψ : ComplexHarmonicFracSobolev E hs)
    (w : HarmonicFracSobolev E hs) :
    Integrable (fun x : E ↦
      ‖ψ.toLp x‖ ^ (q - 2) * (w.toFracSobolev.toLp x * ψ.re.toFracSobolev.toLp x)) volume ∧
    Integrable (fun x : E ↦
      ‖ψ.toLp x‖ ^ (q - 2) * (w.toFracSobolev.toLp x * ψ.im.toFracSobolev.toLp x)) volume := by
  have hq0 : 0 < q := by linarith [hq.1]
  have hq1 : 0 < q - 1 := by linarith [hq.1]
  have hdom := (integrable_and_integral_rpow_mul_rpow_le hq0 hq1 one_pos (by ring)
    (fun x ↦ norm_nonneg (ψ.toLp x)) (fun x ↦ abs_nonneg (w.toFracSobolev.toLp x))
    (Lp.aestronglyMeasurable ψ.toLp).norm (Lp.aestronglyMeasurable w.toFracSobolev.toLp).norm
    (integrable_norm_toLp_rpow_q hq ψ) (integrable_abs_rpow_q hq w)).1
  have hre_le : ∀ᵐ x : E ∂volume, |ψ.re.toFracSobolev.toLp x| ≤ ‖ψ.toLp x‖ := by
    filter_upwards [ComplexHarmonicFracSobolev.norm_toLp_sq_ae ψ] with x hx
    exact le_of_sq_le_sq (by rw [hx, sq_abs]; linarith [sq_nonneg (ψ.im.toFracSobolev.toLp x)])
      (norm_nonneg _)
  have him_le : ∀ᵐ x : E ∂volume, |ψ.im.toFracSobolev.toLp x| ≤ ‖ψ.toLp x‖ := by
    filter_upwards [ComplexHarmonicFracSobolev.norm_toLp_sq_ae ψ] with x hx
    exact le_of_sq_le_sq (by rw [hx, sq_abs]; linarith [sq_nonneg (ψ.re.toFracSobolev.toLp x)])
      (norm_nonneg _)
  constructor
  · refine hdom.mono'
      (((Lp.aestronglyMeasurable ψ.toLp).norm.aemeasurable.pow_const
          (q - 2)).aestronglyMeasurable.mul
        ((Lp.aestronglyMeasurable w.toFracSobolev.toLp).mul
          (Lp.aestronglyMeasurable ψ.re.toFracSobolev.toLp))) ?_
    filter_upwards [hre_le] with x hx
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      Real.rpow_one]
    calc ‖ψ.toLp x‖ ^ (q - 2) * (|w.toFracSobolev.toLp x| * |ψ.re.toFracSobolev.toLp x|)
        ≤ ‖ψ.toLp x‖ ^ (q - 2) * (|w.toFracSobolev.toLp x| * ‖ψ.toLp x‖) := by gcongr
      _ = (‖ψ.toLp x‖ ^ (q - 2) * ‖ψ.toLp x‖) * |w.toFracSobolev.toLp x| := by ring
      _ = ‖ψ.toLp x‖ ^ (q - 1) * |w.toFracSobolev.toLp x| := by
          congr 1
          by_cases h0 : ‖ψ.toLp x‖ = 0
          · simp [h0, Real.zero_rpow hq1.ne']
          · rw [← Real.rpow_add_one h0]; congr 1; ring
  · refine hdom.mono'
      (((Lp.aestronglyMeasurable ψ.toLp).norm.aemeasurable.pow_const
          (q - 2)).aestronglyMeasurable.mul
        ((Lp.aestronglyMeasurable w.toFracSobolev.toLp).mul
          (Lp.aestronglyMeasurable ψ.im.toFracSobolev.toLp))) ?_
    filter_upwards [him_le] with x hx
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      Real.rpow_one]
    calc ‖ψ.toLp x‖ ^ (q - 2) * (|w.toFracSobolev.toLp x| * |ψ.im.toFracSobolev.toLp x|)
        ≤ ‖ψ.toLp x‖ ^ (q - 2) * (|w.toFracSobolev.toLp x| * ‖ψ.toLp x‖) := by gcongr
      _ = (‖ψ.toLp x‖ ^ (q - 2) * ‖ψ.toLp x‖) * |w.toFracSobolev.toLp x| := by ring
      _ = ‖ψ.toLp x‖ ^ (q - 1) * |w.toFracSobolev.toLp x| := by
          congr 1
          by_cases h0 : ‖ψ.toLp x‖ = 0
          · simp [h0, Real.zero_rpow hq1.ne']
          · rw [← Real.rpow_add_one h0]; congr 1; ring

/-- **First-order expansion of `realActionPairing`**: for every `ε > 0`, there exists `δ > 0` such
that `|dS_λ(u₀ + h)[w] - L_+(h.re, w)| ≤ ε ‖h‖ ‖w‖` for all `‖h‖ ≤ δ` and `w`. -/
theorem realActionPairing_first_order_expansion [Nontrivial E] {s q lam : ℝ} {hs : 0 < s}
    (hq : IsHarmonicSobolevSubcritical E s q) {u₀ : HarmonicFracSobolev E hs}
    (hu₀ : IsHarmonicWeakSolution q lam u₀) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ h : ComplexHarmonicFracSobolev E hs,
      ‖h‖ ≤ δ → ∀ w : HarmonicFracSobolev E hs,
        |realActionPairing q lam (ComplexHarmonicFracSobolev.ofReal u₀ + h) w -
          harmonicLinearizedForm q lam u₀ h.re w| ≤ ε * ‖h‖ * ‖w‖ := by
  have : Fact (1 ≤ ENNReal.ofReal q) := fact_one_le_ofReal_q hq.1
  have : Fact (1 ≤ ENNReal.ofReal (conjPowerExp q)) := fact_one_le_conjPowerExp hq.1
  have hq0 : 0 < q := by linarith [hq.1]
  have hq1 : 0 < q - 1 := by linarith [hq.1]
  let J := harmonicToLpQCLM (E := E) hs hq.1.le hq.2
  set M_J : ℝ := ‖J‖
  have hMJ_nn : 0 ≤ M_J := norm_nonneg J
  obtain ⟨C, hC_pos, hpt⟩ := pointwise_deriv_remainder_bound hq.1
  set B_u : ℝ := (∫ x : E, |u₀.toFracSobolev.toLp x| ^ q) ^ (1 / q)
  have hBu_nn : 0 ≤ B_u :=
    Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _
  set K_fac : ℝ := C * ((4 * M_J) ^ (q - 1) * M_J + B_u ^ (q - 3) * (4 * M_J) ^ 2 * M_J) + 1
  have hKf_pos : 0 < K_fac := by positivity
  set α_exp : ℝ := min (q - 2) 1
  have hα_pos : 0 < α_exp := lt_min (by linarith [hq.1]) one_pos
  intro ε hε
  set δ : ℝ := min 1 ((ε / K_fac) ^ (1 / α_exp))
  have hδ_pos : 0 < δ := lt_min one_pos (Real.rpow_pos_of_pos (div_pos hε hKf_pos) _)
  refine ⟨δ, hδ_pos, fun h hh w ↦ ?_⟩
  have hnorm_le1 : ‖h‖ ≤ 1 := hh.trans (min_le_left _ _)
  have hnorm_pow_le : ∀ p : ℝ, α_exp ≤ p → ‖h‖ ^ p ≤ ε / K_fac := fun p hp ↦ by
    have h1 : ‖h‖ ^ p ≤ ‖h‖ ^ α_exp := by
      by_cases h0 : ‖h‖ = 0
      · rw [h0, Real.zero_rpow (lt_of_lt_of_le hα_pos hp).ne', Real.zero_rpow hα_pos.ne']
      · exact Real.rpow_le_rpow_of_exponent_ge (norm_pos_iff.mpr (norm_ne_zero_iff.mp h0))
          hnorm_le1 hp
    have h2 : ‖h‖ ^ α_exp ≤ ((ε / K_fac) ^ (1 / α_exp)) ^ α_exp :=
      Real.rpow_le_rpow (norm_nonneg h) (hh.trans (min_le_right _ _)) hα_pos.le
    rw [← Real.rpow_mul (div_pos hε hKf_pos).le, one_div_mul_cancel hα_pos.ne', Real.rpow_one] at h2
    exact h1.trans h2
  -- Rewrite the difference as a single integral `- ∫ R_1(u₀, h.re, h.im) * w`.
  set φ := ComplexHarmonicFracSobolev.ofReal u₀ + h
  have hsum_ae : (fun x : E ↦ ‖φ.toLp x‖ ^ (q - 2) * (w.toFracSobolev.toLp x *
      φ.re.toFracSobolev.toLp x)) =ᵐ[volume]
      fun x : E ↦ ((u₀.toFracSobolev.toLp x + h.re.toFracSobolev.toLp x) ^ 2 +
        (h.im.toFracSobolev.toLp x) ^ 2) ^ ((q - 2) / 2) *
        (u₀.toFracSobolev.toLp x + h.re.toFracSobolev.toLp x) * w.toFracSobolev.toLp x := by
    filter_upwards [ComplexHarmonicFracSobolev.norm_toLp_sq_ae φ,
      Lp.coeFn_add u₀.toFracSobolev.toLp h.re.toFracSobolev.toLp] with x hnorm hadd
    have hre_x : φ.re.toFracSobolev.toLp x =
        u₀.toFracSobolev.toLp x + h.re.toFracSobolev.toLp x := by
      simpa [φ, ComplexHarmonicFracSobolev.re_add, ofReal_re, InhomogFracSobolev.toFracSobolev_add,
        RealFracSobolev.toLp_add] using hadd
    have him_x : φ.im.toFracSobolev.toLp x = h.im.toFracSobolev.toLp x := by
      simp [φ, ComplexHarmonicFracSobolev.im_add, ofReal_im]
    rw [hre_x, him_x] at hnorm
    rw [← hnorm, ← Real.rpow_natCast ‖φ.toLp x‖ 2, ← Real.rpow_mul (norm_nonneg _),
      show (2 : ℕ) * ((q - 2) / 2) = q - 2 by push_cast; ring, hre_x]
    ring
  have hint1 : Integrable (fun x : E ↦
      ((u₀.toFracSobolev.toLp x + h.re.toFracSobolev.toLp x) ^ 2 +
        (h.im.toFracSobolev.toLp x) ^ 2) ^ ((q - 2) / 2) *
        (u₀.toFracSobolev.toLp x + h.re.toFracSobolev.toLp x) * w.toFracSobolev.toLp x) volume :=
    (integrable_complex_power_pair hq φ w).1.congr hsum_ae
  have hint2 : Integrable (fun x : E ↦
      |u₀.toFracSobolev.toLp x| ^ (q - 2) * u₀.toFracSobolev.toLp x *
        w.toFracSobolev.toLp x) volume :=
    integrable_weight_mul_mul hs hq u₀ u₀ w
  have hint3 : Integrable (fun x : E ↦
      (q - 1) * |u₀.toFracSobolev.toLp x| ^ (q - 2) * h.re.toFracSobolev.toLp x *
        w.toFracSobolev.toLp x) volume :=
    ((integrable_weight_mul_mul hs hq u₀ h.re w).const_mul (q - 1)).congr
      (.of_forall fun _ ↦ by ring)
  set Rfun : E → ℝ := fun x ↦
    (((u₀.toFracSobolev.toLp x + h.re.toFracSobolev.toLp x) ^ 2 +
        (h.im.toFracSobolev.toLp x) ^ 2) ^ ((q - 2) / 2) *
        (u₀.toFracSobolev.toLp x + h.re.toFracSobolev.toLp x) -
      |u₀.toFracSobolev.toLp x| ^ (q - 2) * u₀.toFracSobolev.toLp x -
      (q - 1) * |u₀.toFracSobolev.toLp x| ^ (q - 2) * h.re.toFracSobolev.toLp x) *
      w.toFracSobolev.toLp x
  have hR_int : Integrable Rfun volume :=
    ((hint1.sub hint2).sub hint3).congr
      (.of_forall fun _ ↦ by dsimp only [Pi.sub_apply, Rfun]; ring)
  have hdiff_eq : realActionPairing q lam φ w - harmonicLinearizedForm q lam u₀ h.re w =
      -∫ x : E, Rfun x := by
    have hweak := hu₀ w
    have hlin : harmonicSchrodingerForm w (u₀ + h.re) -
        lam * ⟪w.toFracSobolev.toLp, (u₀ + h.re).toFracSobolev.toLp⟫_ℝ =
        (harmonicSchrodingerForm w u₀ - lam * ⟪w.toFracSobolev.toLp, u₀.toFracSobolev.toLp⟫_ℝ) +
        (harmonicSchrodingerForm w h.re -
          lam * ⟪w.toFracSobolev.toLp, h.re.toFracSobolev.toLp⟫_ℝ) := by
      have h1 := harmonicShiftedFormCLM_apply (E := E) hs lam
      have h2 : harmonicShiftedFormCLM hs lam w (u₀ + h.re) =
          harmonicShiftedFormCLM hs lam w u₀ + harmonicShiftedFormCLM hs lam w h.re :=
        map_add (harmonicShiftedFormCLM hs lam w) u₀ h.re
      simpa only [h1] using h2
    have hsch_symm : harmonicSchrodingerForm w u₀ = harmonicSchrodingerForm u₀ w := by
      have := harmonicShiftedFormCLM_symm (E := E) hs 0 w u₀
      simpa only [harmonicShiftedFormCLM_apply, zero_mul, sub_zero] using this
    have hsch_symm2 : harmonicSchrodingerForm w h.re = harmonicSchrodingerForm h.re w := by
      have := harmonicShiftedFormCLM_symm (E := E) hs 0 w h.re
      simpa only [harmonicShiftedFormCLM_apply, zero_mul, sub_zero] using this
    have hR_split : ∫ x : E, Rfun x =
        (∫ x : E, ‖φ.toLp x‖ ^ (q - 2) * (w.toFracSobolev.toLp x * φ.re.toFracSobolev.toLp x)) -
        (∫ x : E, |u₀.toFracSobolev.toLp x| ^ (q - 2) * u₀.toFracSobolev.toLp x *
          w.toFracSobolev.toLp x) -
        (q - 1) * (∫ x : E, |u₀.toFracSobolev.toLp x| ^ (q - 2) *
          h.re.toFracSobolev.toLp x * w.toFracSobolev.toLp x) := by
      have s1 := integral_sub (hint1.sub hint2) hint3
      have s2 := integral_sub hint1 hint2
      have i1 : ∫ x : E, ((u₀.toFracSobolev.toLp x + h.re.toFracSobolev.toLp x) ^ 2 +
            (h.im.toFracSobolev.toLp x) ^ 2) ^ ((q - 2) / 2) *
            (u₀.toFracSobolev.toLp x + h.re.toFracSobolev.toLp x) * w.toFracSobolev.toLp x =
          ∫ x : E, ‖φ.toLp x‖ ^ (q - 2) * (w.toFracSobolev.toLp x * φ.re.toFracSobolev.toLp x) :=
        integral_congr_ae hsum_ae.symm
      have i3 : ∫ x : E, (q - 1) * |u₀.toFracSobolev.toLp x| ^ (q - 2) *
            h.re.toFracSobolev.toLp x * w.toFracSobolev.toLp x =
          (q - 1) * ∫ x : E, |u₀.toFracSobolev.toLp x| ^ (q - 2) *
            h.re.toFracSobolev.toLp x * w.toFracSobolev.toLp x := by
        simp_rw [mul_assoc]; exact integral_const_mul _ _
      have heq_f : ∫ x : E, Rfun x =
          ∫ x : E, (((u₀.toFracSobolev.toLp x + h.re.toFracSobolev.toLp x) ^ 2 +
            (h.im.toFracSobolev.toLp x) ^ 2) ^ ((q - 2) / 2) *
            (u₀.toFracSobolev.toLp x + h.re.toFracSobolev.toLp x) * w.toFracSobolev.toLp x -
          |u₀.toFracSobolev.toLp x| ^ (q - 2) * u₀.toFracSobolev.toLp x * w.toFracSobolev.toLp x -
          (q - 1) * |u₀.toFracSobolev.toLp x| ^ (q - 2) * h.re.toFracSobolev.toLp x *
            w.toFracSobolev.toLp x) :=
        integral_congr_ae (.of_forall fun _ ↦ by dsimp only [Rfun]; ring)
      rw [heq_f]
      dsimp only [Pi.sub_apply] at s1 s2
      rw [s1, s2, i1, i3]
    rw [realActionPairing, harmonicLinearizedForm_def, hR_split]
    have hre_φ : φ.re = u₀ + h.re := rfl
    rw [hre_φ, hlin, hsch_symm, hsch_symm2,
      real_inner_comm u₀.toFracSobolev.toLp w.toFracSobolev.toLp,
      real_inner_comm h.re.toFracSobolev.toLp w.toFracSobolev.toLp]
    linarith
  rw [hdiff_eq, abs_neg]
  have habs_int : |∫ x : E, Rfun x| ≤ ∫ x : E, |Rfun x| := by
    simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm Rfun
  set ρf : E → ℝ := fun x ↦ ((h.re.toFracSobolev.toLp x) ^ 2 +
    (h.im.toFracSobolev.toLp x) ^ 2) ^ ((1 : ℝ) / 2)
  have hρf_nn : ∀ x, 0 ≤ ρf x := fun _ ↦ Real.rpow_nonneg (by positivity) _
  have hρf_m : AEStronglyMeasurable ρf volume :=
    ((((Lp.aestronglyMeasurable h.re.toFracSobolev.toLp).pow 2).add
      ((Lp.aestronglyMeasurable h.im.toFracSobolev.toLp).pow 2)).aemeasurable.pow_const
        ((1 : ℝ) / 2)).aestronglyMeasurable
  have hρf_q_ae : (fun x : E ↦ ρf x ^ q) =ᵐ[volume] fun x : E ↦ ‖h.toLp x‖ ^ q := by
    filter_upwards [ComplexHarmonicFracSobolev.norm_toLp_sq_ae h] with x hx
    dsimp only [ρf]
    rw [← hx, ← Real.rpow_mul (by positivity), ← Real.rpow_natCast ‖h.toLp x‖ 2,
      ← Real.rpow_mul (norm_nonneg _)]
    congr 1; push_cast; ring
  have hρf_int : Integrable (fun x : E ↦ ρf x ^ q) volume :=
    (integrable_norm_toLp_rpow_q hq h).congr hρf_q_ae.symm
  have hρf_Lq : ∫ x : E, ρf x ^ q ≤ (4 * M_J * ‖h‖) ^ q := by
    rw [integral_congr_ae hρf_q_ae]
    exact integral_norm_toLp_rpow_q_le hq h
  have hρf_q1 : ∀ x, ρf x ^ (q - 1) =
      ((h.re.toFracSobolev.toLp x) ^ 2 + (h.im.toFracSobolev.toLp x) ^ 2) ^ ((q - 1) / 2) :=
    fun x ↦ by dsimp only [ρf]; rw [← Real.rpow_mul (by positivity)]; congr 1; ring
  have hρf_2 : ∀ x, ρf x ^ (2 : ℝ) =
      (h.re.toFracSobolev.toLp x) ^ 2 + (h.im.toFracSobolev.toLp x) ^ 2 := fun x ↦ by
    dsimp only [ρf]; rw [← Real.rpow_mul (by positivity)]; norm_num
  have hterm1_hold := integrable_and_integral_rpow_mul_rpow_le hq0 hq1 one_pos (by ring)
    hρf_nn (fun x ↦ abs_nonneg (w.toFracSobolev.toLp x)) hρf_m
    (Lp.aestronglyMeasurable w.toFracSobolev.toLp).norm hρf_int (integrable_abs_rpow_q hq w)
  have hterm1_le : ∫ x : E, ρf x ^ (q - 1) * |w.toFracSobolev.toLp x| ^ (1 : ℝ) ≤
      (4 * M_J * ‖h‖) ^ (q - 1) * (M_J * ‖w‖) := by
    have h1 : (∫ x : E, ρf x ^ q) ^ ((q - 1) / q) ≤ (4 * M_J * ‖h‖) ^ (q - 1) := by
      calc (∫ x : E, ρf x ^ q) ^ ((q - 1) / q)
          ≤ ((4 * M_J * ‖h‖) ^ q) ^ ((q - 1) / q) :=
            Real.rpow_le_rpow (integral_nonneg fun x ↦ Real.rpow_nonneg (hρf_nn x) _)
              hρf_Lq (by positivity)
        _ = (4 * M_J * ‖h‖) ^ (q - 1) := by
            rw [← Real.rpow_mul (by positivity), mul_div_cancel₀ _ hq0.ne']
    have h2 : (∫ x : E, |w.toFracSobolev.toLp x| ^ q) ^ ((1 : ℝ) / q) ≤ M_J * ‖w‖ := by
      calc (∫ x : E, |w.toFracSobolev.toLp x| ^ q) ^ ((1 : ℝ) / q)
          ≤ ((M_J * ‖w‖) ^ q) ^ ((1 : ℝ) / q) :=
            Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
              (integral_abs_rpow_q_le hq w) (by positivity)
        _ = M_J * ‖w‖ := by
            rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hq0.ne', Real.rpow_one]
    exact hterm1_hold.2.trans (mul_le_mul h1 h2
      (Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _)
      (by positivity))
  have hsp1 : (4 * M_J * ‖h‖) ^ (q - 1) * (M_J * ‖w‖) =
      ((4 * M_J) ^ (q - 1) * M_J) * ‖h‖ ^ (q - 2) * ‖h‖ * ‖w‖ := by
    rw [Real.mul_rpow (by positivity) (norm_nonneg h)]
    by_cases h0 : ‖h‖ = 0
    · simp [h0, Real.zero_rpow hq1.ne']
    · have hpow : ‖h‖ ^ (q - 1) = ‖h‖ ^ (q - 2) * ‖h‖ := by
        rw [← Real.rpow_add_one h0]; congr 1; ring
      rw [hpow]; ring
  by_cases hq3 : q ≤ 3
  · have hbound : ∫ x : E, |Rfun x| ≤ C * ((4 * M_J * ‖h‖) ^ (q - 1) * (M_J * ‖w‖)) := by
      calc ∫ x : E, |Rfun x|
          ≤ ∫ x : E, C * (ρf x ^ (q - 1) * |w.toFracSobolev.toLp x| ^ (1 : ℝ)) :=
            integral_mono hR_int.abs (hterm1_hold.1.const_mul C) (fun x ↦ by
              dsimp only [Rfun]
              rw [abs_mul, Real.rpow_one, hρf_q1 x, ← mul_assoc]
              have hx := hpt (u₀.toFracSobolev.toLp x)
                (h.re.toFracSobolev.toLp x) (h.im.toFracSobolev.toLp x)
              simp only [hq3, ite_true] at hx
              exact mul_le_mul_of_nonneg_right hx (abs_nonneg _))
        _ = C * ∫ x : E, ρf x ^ (q - 1) * |w.toFracSobolev.toLp x| ^ (1 : ℝ) :=
            integral_const_mul C _
        _ ≤ C * ((4 * M_J * ‖h‖) ^ (q - 1) * (M_J * ‖w‖)) :=
            mul_le_mul_of_nonneg_left hterm1_le hC_pos.le
    have hp1 := hnorm_pow_le (q - 2) (min_le_left _ _)
    have hCK : C * ((4 * M_J) ^ (q - 1) * M_J) ≤ K_fac := by
      dsimp only [K_fac]
      nlinarith [show 0 ≤ C * (B_u ^ (q - 3) * (4 * M_J) ^ 2 * M_J) by positivity]
    calc |∫ x : E, Rfun x|
        ≤ C * ((4 * M_J * ‖h‖) ^ (q - 1) * (M_J * ‖w‖)) := habs_int.trans hbound
      _ = (C * ((4 * M_J) ^ (q - 1) * M_J)) * ‖h‖ ^ (q - 2) * ‖h‖ * ‖w‖ := by rw [hsp1]; ring
      _ ≤ K_fac * (ε / K_fac) * ‖h‖ * ‖w‖ := by gcongr
      _ = ε * ‖h‖ * ‖w‖ := by rw [mul_div_cancel₀ _ hKf_pos.ne']
  · push Not at hq3
    have hterm2_hold := integrable_and_integral_rpow_mul3_le hq0
      (show 0 < q - 3 by linarith) (by norm_num : (0 : ℝ) < 2) one_pos (by ring)
      (fun x ↦ abs_nonneg (u₀.toFracSobolev.toLp x)) hρf_nn
      (fun x ↦ abs_nonneg (w.toFracSobolev.toLp x))
      (Lp.aestronglyMeasurable u₀.toFracSobolev.toLp).norm hρf_m
      (Lp.aestronglyMeasurable w.toFracSobolev.toLp).norm
      (integrable_abs_rpow_q hq u₀) hρf_int (integrable_abs_rpow_q hq w)
    have hterm2_le : ∫ x : E, |u₀.toFracSobolev.toLp x| ^ (q - 3) * ρf x ^ (2 : ℝ) *
          |w.toFracSobolev.toLp x| ^ (1 : ℝ) ≤
        B_u ^ (q - 3) * (4 * M_J * ‖h‖) ^ 2 * (M_J * ‖w‖) := by
      have hA_eq : (∫ x : E, |u₀.toFracSobolev.toLp x| ^ q) ^ ((q - 3) / q) = B_u ^ (q - 3) := by
        dsimp only [B_u]
        rw [← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]
        congr 1; ring
      have hB_le : (∫ x : E, ρf x ^ q) ^ ((2 : ℝ) / q) ≤ (4 * M_J * ‖h‖) ^ 2 := by
        calc (∫ x : E, ρf x ^ q) ^ ((2 : ℝ) / q)
            ≤ ((4 * M_J * ‖h‖) ^ q) ^ ((2 : ℝ) / q) :=
              Real.rpow_le_rpow (integral_nonneg fun x ↦ Real.rpow_nonneg (hρf_nn x) _)
                hρf_Lq (by positivity)
          _ = (4 * M_J * ‖h‖) ^ (2 : ℝ) := by
              rw [← Real.rpow_mul (by positivity), mul_div_cancel₀ _ hq0.ne']
          _ = (4 * M_J * ‖h‖) ^ 2 := Real.rpow_natCast _ 2
      have hC_le : (∫ x : E, |w.toFracSobolev.toLp x| ^ q) ^ ((1 : ℝ) / q) ≤ M_J * ‖w‖ := by
        calc (∫ x : E, |w.toFracSobolev.toLp x| ^ q) ^ ((1 : ℝ) / q)
            ≤ ((M_J * ‖w‖) ^ q) ^ ((1 : ℝ) / q) :=
              Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
                (integral_abs_rpow_q_le hq w) (by positivity)
          _ = M_J * ‖w‖ := by
              rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hq0.ne', Real.rpow_one]
      have h1 := hterm2_hold.2
      rw [hA_eq] at h1
      exact h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left hB_le (by positivity)) hC_le
        (Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _)
        (by positivity))
    have hbound : ∫ x : E, |Rfun x| ≤
        C * ((4 * M_J * ‖h‖) ^ (q - 1) * (M_J * ‖w‖) +
          B_u ^ (q - 3) * (4 * M_J * ‖h‖) ^ 2 * (M_J * ‖w‖)) := by
      calc ∫ x : E, |Rfun x|
          ≤ ∫ x : E, C * (ρf x ^ (q - 1) * |w.toFracSobolev.toLp x| ^ (1 : ℝ) +
              |u₀.toFracSobolev.toLp x| ^ (q - 3) * ρf x ^ (2 : ℝ) *
                |w.toFracSobolev.toLp x| ^ (1 : ℝ)) :=
            integral_mono hR_int.abs ((hterm1_hold.1.add hterm2_hold.1).const_mul C) fun x ↦ by
              dsimp only [Rfun]
              have hx := hpt (u₀.toFracSobolev.toLp x)
                (h.re.toFracSobolev.toLp x) (h.im.toFracSobolev.toLp x)
              simp only [not_le.mpr hq3, ite_false] at hx
              rw [abs_mul, Real.rpow_one, hρf_q1 x, hρf_2 x]
              calc _ ≤ C * (((h.re.toFracSobolev.toLp x) ^ 2 +
                      (h.im.toFracSobolev.toLp x) ^ 2) ^ ((q - 1) / 2) +
                      |u₀.toFracSobolev.toLp x| ^ (q - 3) *
                        ((h.re.toFracSobolev.toLp x) ^ 2 + (h.im.toFracSobolev.toLp x) ^ 2)) *
                    |w.toFracSobolev.toLp x| :=
                    mul_le_mul_of_nonneg_right hx (abs_nonneg _)
                _ = _ := by ring
        _ = C * ((∫ x : E, ρf x ^ (q - 1) * |w.toFracSobolev.toLp x| ^ (1 : ℝ)) +
              ∫ x : E, |u₀.toFracSobolev.toLp x| ^ (q - 3) * ρf x ^ (2 : ℝ) *
                |w.toFracSobolev.toLp x| ^ (1 : ℝ)) := by
            rw [integral_const_mul, integral_add hterm1_hold.1 hterm2_hold.1]
        _ ≤ C * ((4 * M_J * ‖h‖) ^ (q - 1) * (M_J * ‖w‖) +
              B_u ^ (q - 3) * (4 * M_J * ‖h‖) ^ 2 * (M_J * ‖w‖)) :=
            mul_le_mul_of_nonneg_left (add_le_add hterm1_le hterm2_le) hC_pos.le
    have hp1 := hnorm_pow_le (q - 2) (min_le_left _ _)
    have hp2 : ‖h‖ ≤ ε / K_fac := by simpa using hnorm_pow_le 1 (min_le_right _ _)
    have hsp2 : B_u ^ (q - 3) * (4 * M_J * ‖h‖) ^ 2 * (M_J * ‖w‖) =
        (B_u ^ (q - 3) * (4 * M_J) ^ 2 * M_J) * ‖h‖ * ‖h‖ * ‖w‖ := by ring
    calc |∫ x : E, Rfun x|
        ≤ C * (((4 * M_J) ^ (q - 1) * M_J) * ‖h‖ ^ (q - 2) * ‖h‖ * ‖w‖ +
            (B_u ^ (q - 3) * (4 * M_J) ^ 2 * M_J) * ‖h‖ * ‖h‖ * ‖w‖) := by
          rw [← hsp1, ← hsp2]; exact habs_int.trans hbound
      _ ≤ C * (((4 * M_J) ^ (q - 1) * M_J) * (ε / K_fac) * ‖h‖ * ‖w‖ +
            (B_u ^ (q - 3) * (4 * M_J) ^ 2 * M_J) * (ε / K_fac) * ‖h‖ * ‖w‖) := by gcongr
      _ = (C * ((4 * M_J) ^ (q - 1) * M_J + B_u ^ (q - 3) * (4 * M_J) ^ 2 * M_J)) *
            (ε / K_fac) * ‖h‖ * ‖w‖ := by ring
      _ ≤ K_fac * (ε / K_fac) * ‖h‖ * ‖w‖ := by
          have hleK : C * ((4 * M_J) ^ (q - 1) * M_J +
              B_u ^ (q - 3) * (4 * M_J) ^ 2 * M_J) ≤ K_fac := by dsimp only [K_fac]; linarith
          gcongr
      _ = ε * ‖h‖ * ‖w‖ := by rw [mul_div_cancel₀ _ hKf_pos.ne']

end FirstOrderPairing


end PaperLib.RealFracSobolev
