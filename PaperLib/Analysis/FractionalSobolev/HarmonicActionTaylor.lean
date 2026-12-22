module

public import PaperLib.Analysis.FractionalSobolev.HarmonicLinearizedCoercivity

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace.DiagonalNet
import TauCeti.Topology.Algebra.Module.WeakSpace.GammaConvergence
import TauCeti.Topology.Algebra.Module.WeakSpace.Semicontinuity

/-!
# Complex Harmonic NLS Action: Phase Geometry, Second-Order Expansion, and Directional Derivatives

Analytic machinery on `ComplexHarmonicFracSobolev E hs` for Grillakis–Shatah–Strauss orbital
stability strictly under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`):
* `complexHarmonicAction`: gauge-invariant complex action `S_λ(ψ) = E(ψ) - (λ / 2) M(ψ)`.
* `exists_phaseRotate_dist_sq_eq`: exact phase-orbit distance identity.
* `tendsto_integral_norm_toLp_rpow_of_weak_tendsto`: weak continuity of `∫ ‖ψ(x)‖^q dx`.
* `complexHarmonicAction_second_order_expansion`: second-order Taylor expansion of `S_λ(u₀ + h)`.

## References
* M. Grillakis, J. Shatah, and W. Strauss, *Stability theory of solitary waves in the presence of
  symmetry, I*, J. Funct. Anal. **74** (1987), no. 1, 160–197, §§2–4
  (doi:10.1016/0022-1236(87)90044-9).

*
.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Real Topology
open TauCeti TauCeti.RealFracSobolev

namespace PaperLib.RealFracSobolev

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ### 1. Complex Action Functional, Projections, and Phase Geometry -/

section ComplexActionAndPhase

/-- Complex action functional `S_λ(ψ) = E(ψ) - (λ / 2) M(ψ)`. -/
def complexHarmonicAction {s : ℝ} {hs : 0 < s} (q lam : ℝ)
    (ψ : ComplexHarmonicFracSobolev E hs) : ℝ :=
  ψ.hamiltonianEnergy q - (lam / 2) * ψ.mass

theorem complexHarmonicAction_def {s : ℝ} {hs : 0 < s} (q lam : ℝ)
    (ψ : ComplexHarmonicFracSobolev E hs) :
    complexHarmonicAction q lam ψ = ψ.hamiltonianEnergy q - (lam / 2) * ψ.mass := by
  rw [complexHarmonicAction]

theorem complexHarmonicAction_eq_shifted {s : ℝ} {hs : 0 < s} (q lam : ℝ)
    (ψ : ComplexHarmonicFracSobolev E hs) :
    complexHarmonicAction q lam ψ =
      (1 / 2) * (harmonicShiftedFormCLM hs lam ψ.re ψ.re +
        harmonicShiftedFormCLM hs lam ψ.im ψ.im) -
      (1 / q) * ∫ x : E, ‖ψ.toLp x‖ ^ q := by
  rw [complexHarmonicAction_def, ComplexHarmonicFracSobolev.hamiltonianEnergy_def,
    ComplexHarmonicFracSobolev.kineticEnergy_def, ComplexHarmonicFracSobolev.potentialEnergy_def,
    ComplexHarmonicFracSobolev.mass_def, harmonicShiftedFormCLM_self, harmonicShiftedFormCLM_self,
    harmonicSchrodingerEnergy_def, harmonicSchrodingerEnergy_def]
  ring

@[simp] theorem complexHarmonicAction_phaseRotate {s : ℝ} {hs : 0 < s} (q lam θ : ℝ)
    (ψ : ComplexHarmonicFracSobolev E hs) :
    complexHarmonicAction q lam (ComplexHarmonicFracSobolev.phaseRotate θ ψ) =
      complexHarmonicAction q lam ψ := by
  rw [complexHarmonicAction_def, complexHarmonicAction_def,
    ComplexHarmonicFracSobolev.hamiltonianEnergy_phaseRotate,
    ComplexHarmonicFracSobolev.mass_phaseRotate]

theorem complexHarmonicAction_ofReal {s : ℝ} {hs : 0 < s} (q lam : ℝ)
    (u : HarmonicFracSobolev E hs) :
    complexHarmonicAction q lam (ComplexHarmonicFracSobolev.ofReal u) =
      harmonicActionFunctional q lam u := by
  rw [complexHarmonicAction_eq_shifted, harmonicActionFunctional_def,
    harmonicShiftedFormCLM_self, harmonicShiftedFormCLM_self]
  have h0 : harmonicSchrodingerEnergy (0 : HarmonicFracSobolev E hs) -
      lam * harmonicMass (0 : HarmonicFracSobolev E hs) = 0 := by
    rw [harmonicSchrodingerEnergy_def, harmonicKineticEnergy_zero, harmonicPotentialEnergy_zero,
      harmonicMass_zero]; ring
  have hnl : (∫ x : E, ‖(ComplexHarmonicFracSobolev.ofReal u).toLp x‖ ^ q) =
      ∫ x : E, |u.toFracSobolev.toLp x| ^ q := by
    refine integral_congr_ae ?_
    filter_upwards [ComplexHarmonicFracSobolev.coeFn_toLp_ae
        (ComplexHarmonicFracSobolev.ofReal u),
      Lp.coeFn_zero ℝ 2 volume] with x hx hz
    rw [hx]
    have him : (0 : HarmonicFracSobolev E hs).toFracSobolev.toLp x = 0 := by
      rw [InhomogFracSobolev.toFracSobolev_zero, RealFracSobolev.toLp_zero, hz, Pi.zero_apply]
    change ‖(u.toFracSobolev.toLp x : ℂ) +
      Complex.I * ((0 : HarmonicFracSobolev E hs).toFracSobolev.toLp x : ℂ)‖ ^ q = _
    rw [him, Complex.ofReal_zero, mul_zero, add_zero, Complex.norm_real, Real.norm_eq_abs]
  change (1 / 2) * ((harmonicSchrodingerEnergy u - lam * harmonicMass u) +
      (harmonicSchrodingerEnergy (0 : HarmonicFracSobolev E hs) -
        lam * harmonicMass (0 : HarmonicFracSobolev E hs))) -
    (1 / q) * ∫ x : E, ‖(ComplexHarmonicFracSobolev.ofReal u).toLp x‖ ^ q = _
  rw [h0, add_zero, hnl]

/-- Continuous real projection `ψ ↦ ψ.re` on `ComplexHarmonicFracSobolev E hs`. -/
def complexReCLM {s : ℝ} (hs : 0 < s) :
    ComplexHarmonicFracSobolev E hs →L[ℝ] HarmonicFracSobolev E hs :=
  LinearMap.mkContinuous
    { toFun := fun ψ ↦ ψ.re
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 (fun ψ ↦ by
      rw [one_mul]
      have hsq : ‖ψ.re‖ ^ 2 ≤ ‖ψ‖ ^ 2 := by
        rw [ComplexHarmonicFracSobolev.norm_sq_eq]; linarith [sq_nonneg ‖ψ.im‖]
      exact le_of_sq_le_sq hsq (norm_nonneg ψ))

/-- Continuous imaginary projection `ψ ↦ ψ.im` on `ComplexHarmonicFracSobolev E hs`. -/
def complexImCLM {s : ℝ} (hs : 0 < s) :
    ComplexHarmonicFracSobolev E hs →L[ℝ] HarmonicFracSobolev E hs :=
  LinearMap.mkContinuous
    { toFun := fun ψ ↦ ψ.im
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 (fun ψ ↦ by
      rw [one_mul]
      have hsq : ‖ψ.im‖ ^ 2 ≤ ‖ψ‖ ^ 2 := by
        rw [ComplexHarmonicFracSobolev.norm_sq_eq]; linarith [sq_nonneg ‖ψ.re‖]
      exact le_of_sq_le_sq hsq (norm_nonneg ψ))

@[simp] theorem complexReCLM_apply {s : ℝ} (hs : 0 < s) (ψ : ComplexHarmonicFracSobolev E hs) :
    complexReCLM hs ψ = ψ.re := by simp [complexReCLM]

@[simp] theorem complexImCLM_apply {s : ℝ} (hs : 0 < s) (ψ : ComplexHarmonicFracSobolev E hs) :
    complexImCLM hs ψ = ψ.im := by simp [complexImCLM]

theorem norm_re_le {s : ℝ} {hs : 0 < s} (ψ : ComplexHarmonicFracSobolev E hs) :
    ‖ψ.re‖ ≤ ‖ψ‖ := le_of_sq_le_sq
  (by rw [ComplexHarmonicFracSobolev.norm_sq_eq]; linarith [sq_nonneg ‖ψ.im‖]) (norm_nonneg ψ)

theorem norm_im_le {s : ℝ} {hs : 0 < s} (ψ : ComplexHarmonicFracSobolev E hs) :
    ‖ψ.im‖ ≤ ‖ψ‖ := le_of_sq_le_sq
  (by rw [ComplexHarmonicFracSobolev.norm_sq_eq]; linarith [sq_nonneg ‖ψ.re‖]) (norm_nonneg ψ)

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

theorem phaseRotate_add_angle {s : ℝ} {hs : 0 < s} (θ₁ θ₂ : ℝ)
    (ψ : ComplexHarmonicFracSobolev E hs) :
    ComplexHarmonicFracSobolev.phaseRotate θ₁ (ComplexHarmonicFracSobolev.phaseRotate θ₂ ψ) =
      ComplexHarmonicFracSobolev.phaseRotate (θ₁ + θ₂) ψ := by
  ext1
  · rw [phaseRotate_re, phaseRotate_re, phaseRotate_re, phaseRotate_im,
      Real.cos_add, Real.sin_add]; module
  · rw [phaseRotate_im, phaseRotate_im, phaseRotate_re, phaseRotate_im,
      Real.cos_add, Real.sin_add]; module

theorem phaseRotate_zero {s : ℝ} {hs : 0 < s} (ψ : ComplexHarmonicFracSobolev E hs) :
    ComplexHarmonicFracSobolev.phaseRotate 0 ψ = ψ := by
  ext1 <;> simp [phaseRotate_re, phaseRotate_im]

theorem phaseRotate_sub {s : ℝ} {hs : 0 < s} (θ : ℝ)
    (φ ψ : ComplexHarmonicFracSobolev E hs) :
    ComplexHarmonicFracSobolev.phaseRotate θ (φ - ψ) =
      ComplexHarmonicFracSobolev.phaseRotate θ φ - ComplexHarmonicFracSobolev.phaseRotate θ ψ := by
  ext1
  · simp only [phaseRotate_re, ComplexHarmonicFracSobolev.re_sub,
      ComplexHarmonicFracSobolev.im_sub]; module
  · simp only [phaseRotate_im, ComplexHarmonicFracSobolev.re_sub,
      ComplexHarmonicFracSobolev.im_sub]; module

theorem norm_sub_phaseRotate_ofReal_sq {s : ℝ} {hs : 0 < s} (θ : ℝ)
    (φ : ComplexHarmonicFracSobolev E hs) (u : HarmonicFracSobolev E hs) :
    ‖φ - ComplexHarmonicFracSobolev.phaseRotate θ (ComplexHarmonicFracSobolev.ofReal u)‖ ^ 2 =
      ‖φ‖ ^ 2 + ‖u‖ ^ 2 -
        2 * (Real.cos θ * ⟪φ.re, u⟫_ℝ + Real.sin θ * ⟪φ.im, u⟫_ℝ) := by
  rw [ComplexHarmonicFracSobolev.norm_sq_eq, ComplexHarmonicFracSobolev.norm_sq_eq]
  simp only [ComplexHarmonicFracSobolev.re_sub, ComplexHarmonicFracSobolev.im_sub,
    phaseRotate_re, phaseRotate_im, ofReal_re, ofReal_im,
    smul_zero, sub_zero, add_zero, norm_sub_sq_real, norm_smul, Real.norm_eq_abs,
    inner_smul_right, mul_pow, sq_abs]
  have hcs := Real.sin_sq_add_cos_sq θ
  nlinarith

/-- Exact Hilbert-space phase-orbit distance:
`inf_θ ‖φ - e^{iθ} u₀‖² = ‖φ‖² + ‖u₀‖² - 2 √(⟪φ.re, u₀⟫² + ⟪φ.im, u₀⟫²)`, attained at some `θ`. -/
theorem exists_phaseRotate_dist_sq_eq {s : ℝ} {hs : 0 < s}
    (φ : ComplexHarmonicFracSobolev E hs) (u : HarmonicFracSobolev E hs) :
    (∀ θ : ℝ, ‖φ‖ ^ 2 + ‖u‖ ^ 2 - 2 * Real.sqrt (⟪φ.re, u⟫_ℝ ^ 2 + ⟪φ.im, u⟫_ℝ ^ 2) ≤
      ‖φ - ComplexHarmonicFracSobolev.phaseRotate θ (ComplexHarmonicFracSobolev.ofReal u)‖ ^ 2) ∧
    (∃ θ : ℝ, ‖φ - ComplexHarmonicFracSobolev.phaseRotate θ
        (ComplexHarmonicFracSobolev.ofReal u)‖ ^ 2 =
      ‖φ‖ ^ 2 + ‖u‖ ^ 2 - 2 * Real.sqrt (⟪φ.re, u⟫_ℝ ^ 2 + ⟪φ.im, u⟫_ℝ ^ 2)) := by
  set a := ⟪φ.re, u⟫_ℝ
  set b := ⟪φ.im, u⟫_ℝ
  set R := Real.sqrt (a ^ 2 + b ^ 2)
  have hR_nn : 0 ≤ R := Real.sqrt_nonneg _
  have hR_sq : R ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
  constructor
  · intro θ
    rw [norm_sub_phaseRotate_ofReal_sq]
    have hcs : Real.cos θ * a + Real.sin θ * b ≤ R := by
      have hsq : (Real.cos θ * a + Real.sin θ * b) ^ 2 ≤ R ^ 2 := by
        rw [hR_sq]
        have h1 : 0 ≤ (Real.cos θ * b - Real.sin θ * a) ^ 2 := sq_nonneg _
        have h2 := Real.sin_sq_add_cos_sq θ
        nlinarith
      exact le_of_sq_le_sq hsq hR_nn
    linarith
  · by_cases hR0 : R = 0
    · refine ⟨0, ?_⟩
      rw [norm_sub_phaseRotate_ofReal_sq, Real.cos_zero, Real.sin_zero, hR0]
      have ha0 : ⟪φ.re, u⟫_ℝ = 0 := by nlinarith [hR_sq, sq_nonneg b]
      have hb0 : ⟪φ.im, u⟫_ℝ = 0 := by nlinarith [hR_sq, sq_nonneg a]
      rw [ha0, hb0]; ring
    · have hR_pos : 0 < R := lt_of_le_of_ne hR_nn (Ne.symm hR0)
      let z : ℂ := ⟨a, b⟩
      have hz_norm : ‖z‖ = R := by
        rw [Complex.norm_def, Complex.normSq_apply]
        dsimp only [z, R]; ring_nf
      have hz_ne : z ≠ 0 := by
        intro h0; apply hR0; rw [← hz_norm, h0, norm_zero]
      refine ⟨z.arg, ?_⟩
      rw [norm_sub_phaseRotate_ofReal_sq]
      have hcos : Real.cos z.arg = a / R := by rw [Complex.cos_arg hz_ne, hz_norm]
      have hsin : Real.sin z.arg = b / R := by rw [Complex.sin_arg, hz_norm]
      rw [hcos, hsin]
      have hlin : a / R * a + b / R * b = R := by
        field_simp [hR_pos.ne']
        linarith [hR_sq]
      change ‖φ‖ ^ 2 + ‖u‖ ^ 2 - 2 * (a / R * a + b / R * b) = ‖φ‖ ^ 2 + ‖u‖ ^ 2 - 2 * R
      rw [hlin]

/-- `L²`-phase alignment: for any `φ` and `u`, there exists `θ` such that
`⟪(e^{-iθ} φ).im, u⟫_{L²} = 0` and `0 ≤ ⟪(e^{-iθ} φ).re, u⟫_{L²}`. -/
theorem exists_phaseRotate_L2_aligned {s : ℝ} {hs : 0 < s}
    (φ : ComplexHarmonicFracSobolev E hs) (u : HarmonicFracSobolev E hs) :
    ∃ θ : ℝ,
      0 ≤ ⟪(ComplexHarmonicFracSobolev.phaseRotate (-θ) φ).re.toFracSobolev.toLp,
        u.toFracSobolev.toLp⟫_ℝ ∧
      ⟪(ComplexHarmonicFracSobolev.phaseRotate (-θ) φ).im.toFracSobolev.toLp,
        u.toFracSobolev.toLp⟫_ℝ = 0 := by
  set a := ⟪φ.re.toFracSobolev.toLp, u.toFracSobolev.toLp⟫_ℝ with ha_def
  set b := ⟪φ.im.toFracSobolev.toLp, u.toFracSobolev.toLp⟫_ℝ with hb_def
  let z : ℂ := ⟨a, b⟩
  by_cases hz0 : z = 0
  · refine ⟨0, ?_, ?_⟩
    · have ha : a = 0 := congrArg Complex.re hz0
      rw [neg_zero, phaseRotate_zero, ← ha_def, ha]
    · have hb : b = 0 := congrArg Complex.im hz0
      rw [neg_zero, phaseRotate_zero, ← hb_def, hb]
  · refine ⟨z.arg, ?_, ?_⟩
    · have hre : ⟪(ComplexHarmonicFracSobolev.phaseRotate (-z.arg) φ).re.toFracSobolev.toLp,
          u.toFracSobolev.toLp⟫_ℝ =
          Real.cos z.arg * a + Real.sin z.arg * b := by
        simp only [phaseRotate_re, Real.cos_neg, Real.sin_neg,
          neg_smul, sub_neg_eq_add, InhomogFracSobolev.toFracSobolev_add,
          InhomogFracSobolev.toFracSobolev_smul, RealFracSobolev.toLp_add,
          RealFracSobolev.toLp_smul, inner_add_left, inner_smul_left, conj_trivial,
          ha_def, hb_def]
      rw [hre, Complex.cos_arg hz0, Complex.sin_arg]
      have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      have hval : z.re / ‖z‖ * a + z.im / ‖z‖ * b = ‖z‖ := by
        have hsq : ‖z‖ ^ 2 = a ^ 2 + b ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]; dsimp only [z]; ring
        field_simp [hzn.ne']
        dsimp only [z]; linarith
      rw [hval]; exact hzn.le
    · have him : ⟪(ComplexHarmonicFracSobolev.phaseRotate (-z.arg) φ).im.toFracSobolev.toLp,
          u.toFracSobolev.toLp⟫_ℝ =
          -Real.sin z.arg * a + Real.cos z.arg * b := by
        simp only [phaseRotate_im, Real.cos_neg, Real.sin_neg,
          neg_smul, InhomogFracSobolev.toFracSobolev_add,
          InhomogFracSobolev.toFracSobolev_neg, InhomogFracSobolev.toFracSobolev_smul,
          RealFracSobolev.toLp_add, RealFracSobolev.toLp_neg, RealFracSobolev.toLp_smul,
          inner_add_left, inner_neg_left, inner_smul_left, conj_trivial,
          ha_def, hb_def]
        ring
      rw [him, Complex.cos_arg hz0, Complex.sin_arg]
      dsimp only [z]; ring

end ComplexActionAndPhase

/-! ### 2. Complex `L^q` Integrability and Weak-to-Strong Continuity -/

section ComplexLpQ

/-- Elementary power-sum bound `(a + b)^q ≤ 2^q * (a^q + b^q)` for `a, b ≥ 0` and `q > 0`. -/
private lemma add_rpow_le_two_rpow_mul {a b q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hq : 0 < q) :
    (a + b) ^ q ≤ (2 : ℝ) ^ q * (a ^ q + b ^ q) := by
  have hm_nn : 0 ≤ max a b := le_trans ha (le_max_left a b)
  calc (a + b) ^ q ≤ (2 * max a b) ^ q :=
        Real.rpow_le_rpow (add_nonneg ha hb) (by linarith [le_max_left a b, le_max_right a b]) hq.le
    _ = (2 : ℝ) ^ q * (max a b) ^ q := Real.mul_rpow zero_le_two hm_nn
    _ ≤ (2 : ℝ) ^ q * (a ^ q + b ^ q) := by
        gcongr
        rcases max_choice a b with h | h <;> rw [h]
        · linarith [Real.rpow_nonneg hb q]
        · linarith [Real.rpow_nonneg ha q]

/-- Elementary subadditivity `(a + b)^p ≤ a^p + b^p` for `a, b ≥ 0` and `0 < p ≤ 1`. -/
private lemma add_rpow_le_rpow_add_of_le_one {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp0 : 0 < p) (hp1 : p ≤ 1) : (a + b) ^ p ≤ a ^ p + b ^ p := by
  by_cases h0 : a + b = 0
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    simp [ha0, hb0, Real.zero_rpow hp0.ne']
  · have hab : 0 < a + b := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm h0)
    have h1 : a / (a + b) ≤ (a / (a + b)) ^ p := by
      by_cases ha0 : a = 0
      · simp [ha0, Real.zero_rpow hp0.ne']
      · exact Real.self_le_rpow_of_le_one (div_pos (lt_of_le_of_ne ha (Ne.symm ha0)) hab).le
          ((div_le_one hab).mpr (by linarith)) hp1
    have h2 : b / (a + b) ≤ (b / (a + b)) ^ p := by
      by_cases hb0 : b = 0
      · simp [hb0, Real.zero_rpow hp0.ne']
      · exact Real.self_le_rpow_of_le_one (div_pos (lt_of_le_of_ne hb (Ne.symm hb0)) hab).le
          ((div_le_one hab).mpr (by linarith)) hp1
    have hsum : (1 : ℝ) ≤ (a / (a + b)) ^ p + (b / (a + b)) ^ p := by
      have : a / (a + b) + b / (a + b) = 1 := by rw [← add_div, div_self hab.ne']
      linarith
    rw [Real.div_rpow ha hab.le, Real.div_rpow hb hab.le, ← add_div,
      le_div_iff₀ (Real.rpow_pos_of_pos hab p)] at hsum
    linarith

/-- Self-contained Hölder inequality via weighted AM-GM:
for `α, β > 0` with `α + β = q`, nonnegative `f, g` with `f^q, g^q` integrable and `f^α g^β`
a.e. strongly measurable, `f^α g^β` is integrable and
`∫ f^α g^β ≤ (∫ f^q)^{α/q} * (∫ g^q)^{β/q}`. -/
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
      set a := A ^ (1 / q)
      set b := B ^ (1 / q)
      have ha_pos : 0 < a := Real.rpow_pos_of_pos hA_pos _
      have hb_pos : 0 < b := Real.rpow_pos_of_pos hB_pos _
      have haq : a ^ q = A := by
        rw [← Real.rpow_mul hA_pos.le, one_div_mul_cancel hq.ne', Real.rpow_one]
      have hbq : b ^ q = B := by
        rw [← Real.rpow_mul hB_pos.le, one_div_mul_cancel hq.ne', Real.rpow_one]
      have h1i : Integrable (fun x ↦ (f x / a) ^ q) volume :=
        (hf_int.div_const (a ^ q)).congr (.of_forall fun x ↦
          (Real.div_rpow (hf_nn x) ha_pos.le q).symm)
      have h2i : Integrable (fun x ↦ (g x / b) ^ q) volume :=
        (hg_int.div_const (b ^ q)).congr (.of_forall fun x ↦
          (Real.div_rpow (hg_nn x) hb_pos.le q).symm)
      have hli : Integrable (fun x ↦ (f x / a) ^ α * (g x / b) ^ β) volume :=
        (hint.div_const (a ^ α * b ^ β)).congr (.of_forall fun x ↦ by
          dsimp only
          rw [Real.div_rpow (hf_nn x) ha_pos.le, Real.div_rpow (hg_nn x) hb_pos.le]; ring)
      have hle1 : ∫ x : E, (f x / a) ^ α * (g x / b) ^ β ≤ 1 := by
        calc _ ≤ ∫ x : E, ((α / q) * (f x / a) ^ q + (β / q) * (g x / b) ^ q) :=
              integral_mono hli ((h1i.const_mul _).add (h2i.const_mul _)) fun x ↦
                hpt_young (f x / a) (g x / b) (div_nonneg (hf_nn x) ha_pos.le)
                  (div_nonneg (hg_nn x) hb_pos.le)
          _ = (α / q) * (A / a ^ q) + (β / q) * (B / b ^ q) := by
              rw [integral_add (h1i.const_mul _) (h2i.const_mul _), integral_const_mul,
                integral_const_mul]
              have e1 : ∫ x : E, (f x / a) ^ q = A / a ^ q := by
                rw [← integral_div]
                exact integral_congr_ae (.of_forall fun x ↦ Real.div_rpow (hf_nn x) ha_pos.le q)
              have e2 : ∫ x : E, (g x / b) ^ q = B / b ^ q := by
                rw [← integral_div]
                exact integral_congr_ae (.of_forall fun x ↦ Real.div_rpow (hg_nn x) hb_pos.le q)
              rw [e1, e2]
          _ = 1 := by rw [haq, hbq, div_self hA_pos.ne', div_self hB_pos.ne']; linarith
      have hscale : ∫ x : E, f x ^ α * g x ^ β =
          a ^ α * b ^ β * ∫ x : E, (f x / a) ^ α * (g x / b) ^ β := by
        rw [← integral_const_mul]
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        change f x ^ α * g x ^ β = a ^ α * b ^ β * ((f x / a) ^ α * (g x / b) ^ β)
        rw [Real.div_rpow (hf_nn x) ha_pos.le, Real.div_rpow (hg_nn x) hb_pos.le]
        field_simp [(Real.rpow_pos_of_pos ha_pos α).ne', (Real.rpow_pos_of_pos hb_pos β).ne']
      have ha_eq : a ^ α = A ^ (α / q) := by
        dsimp only [a]; rw [← Real.rpow_mul hA_pos.le]; congr 1; ring
      have hb_eq : b ^ β = B ^ (β / q) := by
        dsimp only [b]; rw [← Real.rpow_mul hB_pos.le]; congr 1; ring
      rw [hscale, ha_eq, hb_eq]
      have hpos_ab : 0 ≤ A ^ (α / q) * B ^ (β / q) := by positivity
      nlinarith

/-- Real `L^q`-norm integral `∫ |u(x)|^q dx` is integrable for every `u ∈ HarmonicFracSobolev`. -/
theorem integrable_abs_rpow_q [Nontrivial E] {s q : ℝ} {hs : 0 < s}
    (hq : IsHarmonicSobolevSubcritical E s q) (u : HarmonicFracSobolev E hs) :
    Integrable (fun x : E ↦ |u.toFracSobolev.toLp x| ^ q) volume := by
  have hq0 : 0 < q := by linarith [hq.1]
  refine (integrable_weight_mul_mul hs hq u u u).congr (.of_forall fun x ↦ ?_)
  by_cases hx : u.toFracSobolev.toLp x = 0
  · simp [hx, Real.zero_rpow hq0.ne']
  · calc |u.toFracSobolev.toLp x| ^ (q - 2) * u.toFracSobolev.toLp x * u.toFracSobolev.toLp x
        = |u.toFracSobolev.toLp x| ^ (q - 2) * |u.toFracSobolev.toLp x| ^ (2 : ℝ) := by
          rw [Real.rpow_two, sq_abs]; ring
      _ = |u.toFracSobolev.toLp x| ^ q := by
          rw [← Real.rpow_add (abs_pos.mpr hx)]; congr 1; ring

/-- Complex `L^q`-norm integral `∫ ‖ψ(x)‖^q dx` is integrable for every
`ψ ∈ ComplexHarmonicFracSobolev E hs`. -/
theorem integrable_norm_toLp_rpow_q [Nontrivial E] {s q : ℝ} {hs : 0 < s}
    (hq : IsHarmonicSobolevSubcritical E s q) (ψ : ComplexHarmonicFracSobolev E hs) :
    Integrable (fun x : E ↦ ‖ψ.toLp x‖ ^ q) volume := by
  have hq0 : 0 < q := by linarith [hq.1]
  have hdom : Integrable (fun x : E ↦ (2 : ℝ) ^ q *
      (|ψ.re.toFracSobolev.toLp x| ^ q + |ψ.im.toFracSobolev.toLp x| ^ q)) volume :=
    ((integrable_abs_rpow_q hq ψ.re).add (integrable_abs_rpow_q hq ψ.im)).const_mul _
  refine hdom.mono'
    (((Lp.aestronglyMeasurable ψ.toLp).norm.aemeasurable.pow_const q).aestronglyMeasurable) ?_
  filter_upwards [ComplexHarmonicFracSobolev.coeFn_toLp_ae ψ] with x hx
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), hx]
  have htri : ‖(ψ.re.toFracSobolev.toLp x : ℂ) +
      Complex.I * (ψ.im.toFracSobolev.toLp x : ℂ)‖ ≤
      |ψ.re.toFracSobolev.toLp x| + |ψ.im.toFracSobolev.toLp x| := by
    calc ‖(ψ.re.toFracSobolev.toLp x : ℂ) + Complex.I * (ψ.im.toFracSobolev.toLp x : ℂ)‖
        ≤ ‖(ψ.re.toFracSobolev.toLp x : ℂ)‖ +
            ‖Complex.I * (ψ.im.toFracSobolev.toLp x : ℂ)‖ := norm_add_le _ _
      _ = |ψ.re.toFracSobolev.toLp x| + |ψ.im.toFracSobolev.toLp x| := by
          rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs]
  exact (Real.rpow_le_rpow (norm_nonneg _) htri hq0.le).trans
    (add_rpow_le_two_rpow_mul (abs_nonneg _) (abs_nonneg _) hq0)

/-- Bound `(∫ ‖φ.toLp x‖^q)^{1/q} ≤ 2 * (‖J φ.re‖ + ‖J φ.im‖)`. -/
private lemma integral_norm_toLp_rpow_le [Nontrivial E] {s q : ℝ} {hs : 0 < s}
    (hq : IsHarmonicSobolevSubcritical E s q) [Fact (1 ≤ ENNReal.ofReal q)]
    (φ : ComplexHarmonicFracSobolev E hs) :
    (∫ x : E, ‖φ.toLp x‖ ^ q) ^ (1 / q) ≤
      2 * (‖harmonicToLpQCLM hs hq.1.le hq.2 φ.re‖ + ‖harmonicToLpQCLM hs hq.1.le hq.2 φ.im‖) := by
  have hq0 : 0 < q := by linarith [hq.1]
  have hq1 : 1 ≤ q := by linarith [hq.1]
  let J := harmonicToLpQCLM (E := E) hs hq.1.le hq.2
  have hdom : ∀ᵐ x : E ∂volume, ‖φ.toLp x‖ ^ q ≤
      (2 : ℝ) ^ q * (|φ.re.toFracSobolev.toLp x| ^ q + |φ.im.toFracSobolev.toLp x| ^ q) := by
    filter_upwards [ComplexHarmonicFracSobolev.coeFn_toLp_ae φ] with x hx
    rw [hx]
    have htri : ‖(φ.re.toFracSobolev.toLp x : ℂ) +
        Complex.I * (φ.im.toFracSobolev.toLp x : ℂ)‖ ≤
        |φ.re.toFracSobolev.toLp x| + |φ.im.toFracSobolev.toLp x| := by
      calc ‖(φ.re.toFracSobolev.toLp x : ℂ) + Complex.I * (φ.im.toFracSobolev.toLp x : ℂ)‖
          ≤ ‖(φ.re.toFracSobolev.toLp x : ℂ)‖ +
              ‖Complex.I * (φ.im.toFracSobolev.toLp x : ℂ)‖ := norm_add_le _ _
        _ = |φ.re.toFracSobolev.toLp x| + |φ.im.toFracSobolev.toLp x| := by
            rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_eq_abs]
    exact (Real.rpow_le_rpow (norm_nonneg _) htri hq0.le).trans
      (add_rpow_le_two_rpow_mul (abs_nonneg _) (abs_nonneg _) hq0)
  have hint_le : ∫ x : E, ‖φ.toLp x‖ ^ q ≤ (2 : ℝ) ^ q * (‖J φ.re‖ ^ q + ‖J φ.im‖ ^ q) := by
    calc ∫ x : E, ‖φ.toLp x‖ ^ q
        ≤ ∫ x : E, (2 : ℝ) ^ q *
            (|φ.re.toFracSobolev.toLp x| ^ q + |φ.im.toFracSobolev.toLp x| ^ q) :=
          integral_mono_ae (integrable_norm_toLp_rpow_q hq φ)
            (((integrable_abs_rpow_q hq φ.re).add (integrable_abs_rpow_q hq φ.im)).const_mul _)
            hdom
      _ = (2 : ℝ) ^ q * ((∫ x : E, |φ.re.toFracSobolev.toLp x| ^ q) +
            ∫ x : E, |φ.im.toFracSobolev.toLp x| ^ q) := by
          rw [integral_const_mul,
            integral_add (integrable_abs_rpow_q hq φ.re) (integrable_abs_rpow_q hq φ.im)]
      _ = (2 : ℝ) ^ q * (‖J φ.re‖ ^ q + ‖J φ.im‖ ^ q) := by
          rw [norm_harmonicToLpQCLM_rpow_eq_integral hs hq.1.le hq.2 φ.re,
            norm_harmonicToLpQCLM_rpow_eq_integral hs hq.1.le hq.2 φ.im]
  calc (∫ x : E, ‖φ.toLp x‖ ^ q) ^ (1 / q)
      ≤ ((2 : ℝ) ^ q * (‖J φ.re‖ ^ q + ‖J φ.im‖ ^ q)) ^ (1 / q) :=
        Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
          hint_le (by positivity)
    _ = 2 * (‖J φ.re‖ ^ q + ‖J φ.im‖ ^ q) ^ (1 / q) := by
        rw [Real.mul_rpow (Real.rpow_nonneg zero_le_two _) (by positivity),
          ← Real.rpow_mul zero_le_two, mul_one_div_cancel hq0.ne', Real.rpow_one]
    _ ≤ 2 * ((‖J φ.re‖ ^ q) ^ (1 / q) + (‖J φ.im‖ ^ q) ^ (1 / q)) := by
        gcongr
        exact add_rpow_le_rpow_add_of_le_one (Real.rpow_nonneg (norm_nonneg _) _)
          (Real.rpow_nonneg (norm_nonneg _) _) (by positivity) ((div_le_one hq0).mpr hq1)
    _ = 2 * (‖J φ.re‖ + ‖J φ.im‖) := by
        rw [← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul (norm_nonneg _),
          mul_one_div_cancel hq0.ne', Real.rpow_one, Real.rpow_one]

/-- Pointwise Lipschitz bound `|‖z‖^q - ‖w‖^q| ≤ q * (‖z‖ + ‖w‖)^{q-1} * ‖z - w‖` for `q ≥ 1`. -/
private lemma abs_norm_rpow_sub_le {q : ℝ} (hq : 1 ≤ q) (z w : ℂ) :
    |‖z‖ ^ q - ‖w‖ ^ q| ≤ q * (‖z‖ + ‖w‖) ^ (q - 1) * ‖z - w‖ := by
  have h1 : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a ≤ b →
      b ^ q - a ^ q ≤ q * b ^ (q - 1) * (b - a) := fun a b ha _ hab ↦ by
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · have hcont : ContinuousOn (fun t : ℝ ↦ t ^ q) (Icc a b) :=
        fun t _ ↦ (Real.continuousAt_rpow_const t q (Or.inr (by linarith))).continuousWithinAt
      have hderiv : ∀ t ∈ Ioo a b, HasDerivAt (fun t : ℝ ↦ t ^ q) (q * t ^ (q - 1)) t :=
        fun t ht ↦ Real.hasDerivAt_rpow_const (Or.inl (lt_of_le_of_lt ha ht.1).ne')
      obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ q)
        (fun t ↦ q * t ^ (q - 1)) hlt hcont hderiv
      have hdiff : b ^ q - a ^ q = q * c ^ (q - 1) * (b - a) :=
        ((eq_div_iff (sub_pos.mpr hlt).ne').mp hceq).symm
      rw [hdiff]
      have hmono : c ^ (q - 1) ≤ b ^ (q - 1) :=
        Real.rpow_le_rpow (le_trans ha hc.1.le) hc.2.le (by linarith)
      have hba : 0 ≤ b - a := sub_nonneg.mpr hab
      have hq0 : 0 ≤ q := by linarith
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmono hq0) hba
  have hsym : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      |a ^ q - b ^ q| ≤ q * (a + b) ^ (q - 1) * |a - b| := fun a b ha hb ↦ by
    rcases le_total a b with hab | hba
    · rw [abs_of_nonpos (sub_nonpos.mpr (Real.rpow_le_rpow ha hab (by linarith))), neg_sub,
        abs_of_nonpos (sub_nonpos.mpr hab), neg_sub]
      calc b ^ q - a ^ q ≤ q * b ^ (q - 1) * (b - a) := h1 a b ha hb hab
        _ ≤ q * (a + b) ^ (q - 1) * (b - a) := by gcongr; linarith
    · rw [abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hb hba (by linarith))),
        abs_of_nonneg (sub_nonneg.mpr hba)]
      calc a ^ q - b ^ q ≤ q * a ^ (q - 1) * (a - b) := h1 b a hb ha hba
        _ ≤ q * (a + b) ^ (q - 1) * (a - b) := by gcongr; linarith
  calc |‖z‖ ^ q - ‖w‖ ^ q| ≤ q * (‖z‖ + ‖w‖) ^ (q - 1) * |‖z‖ - ‖w‖| :=
        hsym ‖z‖ ‖w‖ (norm_nonneg z) (norm_nonneg w)
    _ ≤ q * (‖z‖ + ‖w‖) ^ (q - 1) * ‖z - w‖ := by
        gcongr; exact abs_norm_sub_norm_le z w

/-- `L^q`-norm continuity of `ψ ↦ ∫ ‖ψ(x)‖^q dx`: if `re_n → re₀` and `im_n → im₀` in `L^q(E)`,
then `∫ ‖ψ_n(x)‖^q dx → ∫ ‖ψ₀(x)‖^q dx`. -/
theorem tendsto_integral_norm_toLp_rpow_of_tendsto_lpQ [Nontrivial E] {s q : ℝ} {hs : 0 < s}
    (hq : IsHarmonicSobolevSubcritical E s q) [Fact (1 ≤ ENNReal.ofReal q)]
    {ψ : ℕ → ComplexHarmonicFracSobolev E hs} {ψ₀ : ComplexHarmonicFracSobolev E hs}
    (hre : Tendsto (fun n ↦ harmonicToLpQCLM hs hq.1.le hq.2 (ψ n).re)
      atTop (𝓝 (harmonicToLpQCLM hs hq.1.le hq.2 ψ₀.re)))
    (him : Tendsto (fun n ↦ harmonicToLpQCLM hs hq.1.le hq.2 (ψ n).im)
      atTop (𝓝 (harmonicToLpQCLM hs hq.1.le hq.2 ψ₀.im))) :
    Tendsto (fun n ↦ ∫ x : E, ‖(ψ n).toLp x‖ ^ q) atTop (𝓝 (∫ x : E, ‖ψ₀.toLp x‖ ^ q)) := by
  have hq1 : 1 ≤ q := by linarith [hq.1]
  have hq0 : 0 < q := by linarith [hq.1]
  have hqm1 : 0 < q - 1 := by linarith [hq.1]
  let J := harmonicToLpQCLM (E := E) hs hq.1.le hq.2
  have hdiff_bound : ∀ n : ℕ,
      |(∫ x : E, ‖(ψ n).toLp x‖ ^ q) - ∫ x : E, ‖ψ₀.toLp x‖ ^ q| ≤
        q * (4 * (‖J (ψ n).re‖ + ‖J (ψ n).im‖ + ‖J ψ₀.re‖ + ‖J ψ₀.im‖)) ^ (q - 1) *
          (2 * (‖J (ψ n).re - J ψ₀.re‖ + ‖J (ψ n).im - J ψ₀.im‖)) := fun n ↦ by
    rw [← integral_sub (integrable_norm_toLp_rpow_q hq (ψ n)) (integrable_norm_toLp_rpow_q hq ψ₀)]
    set F : E → ℝ := fun x ↦ ‖(ψ n).toLp x‖ + ‖ψ₀.toLp x‖
    set G : E → ℝ := fun x ↦ ‖(ψ n).toLp x - ψ₀.toLp x‖
    have hF_m : AEStronglyMeasurable F volume :=
      (Lp.aestronglyMeasurable (ψ n).toLp).norm.add (Lp.aestronglyMeasurable ψ₀.toLp).norm
    have hG_m : AEStronglyMeasurable G volume :=
      ((Lp.aestronglyMeasurable (ψ n).toLp).sub (Lp.aestronglyMeasurable ψ₀.toLp)).norm
    have hF_int : Integrable (fun x : E ↦ F x ^ q) volume := by
      refine (((integrable_norm_toLp_rpow_q hq (ψ n)).add
        (integrable_norm_toLp_rpow_q hq ψ₀)).const_mul ((2 : ℝ) ^ q)).mono'
        (hF_m.aemeasurable.pow_const q).aestronglyMeasurable (.of_forall fun x ↦ ?_)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
      exact add_rpow_le_two_rpow_mul (norm_nonneg _) (norm_nonneg _) hq0
    have hG_ae : (fun x : E ↦ ‖(ψ n - ψ₀).toLp x‖ ^ q) =ᵐ[volume] fun x : E ↦ G x ^ q := by
      filter_upwards [ComplexHarmonicFracSobolev.coeFn_toLp_ae (ψ n - ψ₀),
        ComplexHarmonicFracSobolev.coeFn_toLp_ae (ψ n),
        ComplexHarmonicFracSobolev.coeFn_toLp_ae ψ₀,
        Lp.coeFn_sub (ψ n).re.toFracSobolev.toLp ψ₀.re.toFracSobolev.toLp,
        Lp.coeFn_sub (ψ n).im.toFracSobolev.toLp ψ₀.im.toFracSobolev.toLp]
        with x hsub hn h0 hre_s him_s
      dsimp only [G]
      rw [hsub, hn, h0]
      have hr : (ψ n - ψ₀).re.toFracSobolev.toLp x =
          (ψ n).re.toFracSobolev.toLp x - ψ₀.re.toFracSobolev.toLp x := by
        simpa [InhomogFracSobolev.toFracSobolev_sub, RealFracSobolev.toLp_sub] using hre_s
      have hi : (ψ n - ψ₀).im.toFracSobolev.toLp x =
          (ψ n).im.toFracSobolev.toLp x - ψ₀.im.toFracSobolev.toLp x := by
        simpa [InhomogFracSobolev.toFracSobolev_sub, RealFracSobolev.toLp_sub] using him_s
      rw [hr, hi]; congr 2; push_cast; ring
    have hG_int : Integrable (fun x : E ↦ G x ^ q) volume :=
      (integrable_norm_toLp_rpow_q hq (ψ n - ψ₀)).congr hG_ae
    have hF_norm : (∫ x : E, F x ^ q) ^ (1 / q) ≤
        4 * (‖J (ψ n).re‖ + ‖J (ψ n).im‖ + ‖J ψ₀.re‖ + ‖J ψ₀.im‖) := by
      have hF_le : ∫ x : E, F x ^ q ≤
          (2 : ℝ) ^ q * ((∫ x : E, ‖(ψ n).toLp x‖ ^ q) + ∫ x : E, ‖ψ₀.toLp x‖ ^ q) := by
        rw [← integral_add (integrable_norm_toLp_rpow_q hq (ψ n))
          (integrable_norm_toLp_rpow_q hq ψ₀), ← integral_const_mul]
        exact integral_mono hF_int
          (((integrable_norm_toLp_rpow_q hq (ψ n)).add
            (integrable_norm_toLp_rpow_q hq ψ₀)).const_mul _) fun x ↦
          add_rpow_le_two_rpow_mul (norm_nonneg _) (norm_nonneg _) hq0
      calc (∫ x : E, F x ^ q) ^ (1 / q)
          ≤ ((2 : ℝ) ^ q * ((∫ x : E, ‖(ψ n).toLp x‖ ^ q) +
              ∫ x : E, ‖ψ₀.toLp x‖ ^ q)) ^ (1 / q) :=
            Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (by positivity) _)
              hF_le (by positivity)
        _ = 2 * ((∫ x : E, ‖(ψ n).toLp x‖ ^ q) + ∫ x : E, ‖ψ₀.toLp x‖ ^ q) ^ (1 / q) := by
            rw [Real.mul_rpow (Real.rpow_nonneg zero_le_two _)
              (add_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
                (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)),
              ← Real.rpow_mul zero_le_two, mul_one_div_cancel hq0.ne', Real.rpow_one]
        _ ≤ 2 * ((∫ x : E, ‖(ψ n).toLp x‖ ^ q) ^ (1 / q) +
              (∫ x : E, ‖ψ₀.toLp x‖ ^ q) ^ (1 / q)) := by
            gcongr
            exact add_rpow_le_rpow_add_of_le_one
              (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
              (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
              (by positivity) ((div_le_one hq0).mpr hq1)
        _ ≤ 2 * (2 * (‖J (ψ n).re‖ + ‖J (ψ n).im‖) + 2 * (‖J ψ₀.re‖ + ‖J ψ₀.im‖)) := by
            gcongr
            · exact integral_norm_toLp_rpow_le hq (ψ n)
            · exact integral_norm_toLp_rpow_le hq ψ₀
        _ = 4 * (‖J (ψ n).re‖ + ‖J (ψ n).im‖ + ‖J ψ₀.re‖ + ‖J ψ₀.im‖) := by ring
    have hG_norm : (∫ x : E, G x ^ q) ^ (1 / q) ≤
        2 * (‖J (ψ n).re - J ψ₀.re‖ + ‖J (ψ n).im - J ψ₀.im‖) := by
      rw [← integral_congr_ae hG_ae]
      have h := integral_norm_toLp_rpow_le hq (ψ n - ψ₀)
      simpa only [ComplexHarmonicFracSobolev.re_sub, ComplexHarmonicFracSobolev.im_sub,
        map_sub] using h
    obtain ⟨hint_FG1, hHolder⟩ := integrable_and_integral_rpow_mul_rpow_le hq0 hqm1 one_pos
      (by ring) (fun _ ↦ by positivity) (fun _ ↦ norm_nonneg _) hF_m hG_m hF_int hG_int
    have hint_FG : Integrable (fun x : E ↦ q * F x ^ (q - 1) * G x) volume :=
      (hint_FG1.const_mul q).congr
        (.of_forall fun x ↦ by dsimp only [G]; rw [Real.rpow_one, mul_assoc])
    have hHolder' : ∫ x : E, F x ^ (q - 1) * G x ≤
        (∫ x : E, F x ^ q) ^ ((q - 1) / q) * (∫ x : E, G x ^ q) ^ (1 / q) := by
      simpa only [Real.rpow_one] using hHolder
    calc |∫ x : E, (‖(ψ n).toLp x‖ ^ q - ‖ψ₀.toLp x‖ ^ q)|
        ≤ ∫ x : E, |‖(ψ n).toLp x‖ ^ q - ‖ψ₀.toLp x‖ ^ q| := by
          simpa [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun x : E ↦ ‖(ψ n).toLp x‖ ^ q - ‖ψ₀.toLp x‖ ^ q)
      _ ≤ ∫ x : E, q * F x ^ (q - 1) * G x :=
          integral_mono
            ((integrable_norm_toLp_rpow_q hq (ψ n)).sub (integrable_norm_toLp_rpow_q hq ψ₀)).abs
            hint_FG fun x ↦ abs_norm_rpow_sub_le hq1 ((ψ n).toLp x) (ψ₀.toLp x)
      _ = q * ∫ x : E, F x ^ (q - 1) * G x := by
          simp_rw [mul_assoc]; exact integral_const_mul q _
      _ ≤ q * ((∫ x : E, F x ^ q) ^ ((q - 1) / q) * (∫ x : E, G x ^ q) ^ (1 / q)) :=
          mul_le_mul_of_nonneg_left hHolder' hq0.le
      _ = q * (((∫ x : E, F x ^ q) ^ (1 / q)) ^ (q - 1) * (∫ x : E, G x ^ q) ^ (1 / q)) := by
          rw [← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (by positivity) _)]
          congr 3; ring
      _ ≤ q * ((4 * (‖J (ψ n).re‖ + ‖J (ψ n).im‖ + ‖J ψ₀.re‖ + ‖J ψ₀.im‖)) ^ (q - 1) *
            (2 * (‖J (ψ n).re - J ψ₀.re‖ + ‖J (ψ n).im - J ψ₀.im‖))) := by
          gcongr
      _ = _ := by ring
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hre' : Tendsto (fun n ↦ J (ψ n).re) atTop (𝓝 (J ψ₀.re)) := hre
  have him' : Tendsto (fun n ↦ J (ψ n).im) atTop (𝓝 (J ψ₀.im)) := him
  have hre_n : Tendsto (fun n ↦ ‖J (ψ n).re‖) atTop (𝓝 ‖J ψ₀.re‖) := hre'.norm
  have him_n : Tendsto (fun n ↦ ‖J (ψ n).im‖) atTop (𝓝 ‖J ψ₀.im‖) := him'.norm
  have hre_d : Tendsto (fun n ↦ ‖J (ψ n).re - J ψ₀.re‖) atTop (𝓝 0) := by
    simpa [sub_self, norm_zero] using (hre'.sub_const (J ψ₀.re)).norm
  have him_d : Tendsto (fun n ↦ ‖J (ψ n).im - J ψ₀.im‖) atTop (𝓝 0) := by
    simpa [sub_self, norm_zero] using (him'.sub_const (J ψ₀.im)).norm
  have hprod : Tendsto (fun n ↦
      q * (4 * (‖J (ψ n).re‖ + ‖J (ψ n).im‖ + ‖J ψ₀.re‖ + ‖J ψ₀.im‖)) ^ (q - 1) *
        (2 * (‖J (ψ n).re - J ψ₀.re‖ + ‖J (ψ n).im - J ψ₀.im‖))) atTop (𝓝 0) := by
    have hsum_lim : Tendsto (fun n ↦ 4 * (‖J (ψ n).re‖ + ‖J (ψ n).im‖ + ‖J ψ₀.re‖ + ‖J ψ₀.im‖))
        atTop (𝓝 (4 * (‖J ψ₀.re‖ + ‖J ψ₀.im‖ + ‖J ψ₀.re‖ + ‖J ψ₀.im‖))) :=
      (((hre_n.add him_n).add_const _).add_const _).const_mul 4
    have hpow_lim : Tendsto (fun n ↦
        (4 * (‖J (ψ n).re‖ + ‖J (ψ n).im‖ + ‖J ψ₀.re‖ + ‖J ψ₀.im‖)) ^ (q - 1))
        atTop (𝓝 ((4 * (‖J ψ₀.re‖ + ‖J ψ₀.im‖ + ‖J ψ₀.re‖ + ‖J ψ₀.im‖)) ^ (q - 1))) :=
      (Real.continuousAt_rpow_const _ _ (Or.inr hqm1.le)).tendsto.comp hsum_lim
    have h0 := (hpow_lim.const_mul q).mul ((hre_d.add him_d).const_mul 2)
    simpa [add_zero, mul_zero] using h0
  rw [Metric.tendsto_atTop] at hprod
  obtain ⟨N, hN⟩ := hprod ε hε
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq]
  have hlt := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
  exact (hdiff_bound n).trans_lt hlt

/-- Weak convergence in `ComplexHarmonicFracSobolev E hs` (with uniform norm bound) preserves
`∫ ‖ψ(x)‖^q dx`. -/
theorem tendsto_integral_norm_toLp_rpow_of_weak_tendsto [Nontrivial E] {s q : ℝ} {hs : 0 < s}
    (hq : IsHarmonicSobolevSubcritical E s q) [Fact (1 ≤ ENNReal.ofReal q)]
    {ψ : ℕ → ComplexHarmonicFracSobolev E hs} {ψ₀ : ComplexHarmonicFracSobolev E hs}
    (hbd : ∃ M : ℝ, ∀ n, ‖ψ n‖ ≤ M)
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ (ComplexHarmonicFracSobolev E hs) (ψ n))
      atTop (𝓝 (toWeakSpace ℝ (ComplexHarmonicFracSobolev E hs) ψ₀))) :
    Tendsto (fun n ↦ ∫ x : E, ‖(ψ n).toLp x‖ ^ q) atTop (𝓝 (∫ x : E, ‖ψ₀.toLp x‖ ^ q)) := by
  obtain ⟨M, hM⟩ := hbd
  have hw_re : Tendsto (fun n ↦ toWeakSpace ℝ (HarmonicFracSobolev E hs) (ψ n).re)
      atTop (𝓝 (toWeakSpace ℝ (HarmonicFracSobolev E hs) ψ₀.re)) := by
    refine TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mpr fun ℓ ↦ ?_
    exact (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hw) (ℓ.comp (complexReCLM hs))
  have hw_im : Tendsto (fun n ↦ toWeakSpace ℝ (HarmonicFracSobolev E hs) (ψ n).im)
      atTop (𝓝 (toWeakSpace ℝ (HarmonicFracSobolev E hs) ψ₀.im)) := by
    refine TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mpr fun ℓ ↦ ?_
    exact (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hw) (ℓ.comp (complexImCLM hs))
  exact tendsto_integral_norm_toLp_rpow_of_tendsto_lpQ hq
    (tendsto_harmonicToLpQCLM_of_weak_tendsto hs hq ⟨M, fun n ↦ (norm_re_le _).trans (hM n)⟩ hw_re)
    (tendsto_harmonicToLpQCLM_of_weak_tendsto hs hq ⟨M, fun n ↦ (norm_im_le _).trans (hM n)⟩ hw_im)

end ComplexLpQ

/-! ### 3. Second-Order Taylor Expansion of the Complex Action Functional -/

section SecondOrderExpansion

/-- Pointwise 1D MVT power Lipschitz bound on `[m, M]` (`0 < m ≤ M`). -/
private lemma abs_rpow_sub_rpow_le_on_Icc {p m M x y : ℝ} (hm : 0 < m)
    (hx : x ∈ Icc m M) (hy : y ∈ Icc m M) :
    |x ^ p - y ^ p| ≤ |p| * max (m ^ (p - 1)) (M ^ (p - 1)) * |x - y| := by
  have h1 : ∀ u v : ℝ, u ∈ Icc m M → v ∈ Icc m M → u ≤ v →
      |v ^ p - u ^ p| ≤ |p| * max (m ^ (p - 1)) (M ^ (p - 1)) * (v - u) := fun u v hu hv huv ↦ by
    rcases eq_or_lt_of_le huv with rfl | hlt
    · simp
    · have hcont : ContinuousOn (fun t : ℝ ↦ t ^ p) (Icc u v) := fun t ht ↦
        (Real.continuousAt_rpow_const t p
          (Or.inl (lt_of_lt_of_le hm (hu.1.trans ht.1)).ne')).continuousWithinAt
      have hderiv : ∀ t ∈ Ioo u v, HasDerivAt (fun t : ℝ ↦ t ^ p) (p * t ^ (p - 1)) t :=
        fun t ht ↦ Real.hasDerivAt_rpow_const (Or.inl (lt_of_lt_of_le hm (hu.1.trans ht.1.le)).ne')
      obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ p)
        (fun t ↦ p * t ^ (p - 1)) hlt hcont hderiv
      have hdiff : v ^ p - u ^ p = p * c ^ (p - 1) * (v - u) :=
        ((eq_div_iff (sub_pos.mpr hlt).ne').mp hceq).symm
      rw [hdiff, abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr huv),
        abs_of_nonneg (Real.rpow_nonneg (le_trans hm.le (hu.1.trans hc.1.le)) _)]
      have hc_le : c ^ (p - 1) ≤ max (m ^ (p - 1)) (M ^ (p - 1)) := by
        rcases le_total 0 (p - 1) with hp | hp
        · exact (Real.rpow_le_rpow (le_trans hm.le (hu.1.trans hc.1.le))
            (hc.2.le.trans hv.2) hp).trans (le_max_right _ _)
        · exact (Real.rpow_le_rpow_of_nonpos hm (hu.1.trans hc.1.le) hp).trans (le_max_left _ _)
      gcongr
  rcases le_total x y with hxy | hyx
  · rw [abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy), abs_sub_comm (x ^ p) (y ^ p)]
    exact h1 x y hx hy hxy
  · rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact h1 y x hy hx hyx

/-- Pointwise second-order Taylor remainder for `(1/q)((a+b)² + c²)^{q/2}` around `(a, 0)`:
if `2 < q`, there exists `C > 0` (depending only on `q`) such that for all `a, b, c : ℝ`:
* when `q ≤ 3`: `|R_q(a, b, c)| ≤ C * (b² + c²)^{q/2}`;
* when `3 < q`: `|R_q(a, b, c)| ≤ C * ((b² + c²)^{q/2} + |a|^{q-3} * (b² + c²)^{3/2})`. -/
private lemma pointwise_complex_power_taylor_small {q a b c : ℝ} (hq : 2 < q)
    (ha_small : |a| ≤ 2 * Real.sqrt (b ^ 2 + c ^ 2)) :
    |(1 / q) * ((a + b) ^ 2 + c ^ 2) ^ (q / 2) - (1 / q) * |a| ^ q -
        |a| ^ (q - 2) * a * b - ((q - 1) / 2) * |a| ^ (q - 2) * b ^ 2 -
        (1 / 2) * |a| ^ (q - 2) * c ^ 2| ≤
      ((1 / q) * (10 : ℝ) ^ (q / 2) + (1 / q) * (2 : ℝ) ^ q + (2 : ℝ) ^ (q - 1) +
        ((q - 1) / 2) * (2 : ℝ) ^ (q - 2) + (1 / 2) * (2 : ℝ) ^ (q - 2)) *
        Real.sqrt (b ^ 2 + c ^ 2) ^ q := by
  have hq0 : 0 < q := by linarith
  set ρ : ℝ := Real.sqrt (b ^ 2 + c ^ 2)
  have hρ_nn : 0 ≤ ρ := Real.sqrt_nonneg _
  have hρ_sq : ρ ^ 2 = b ^ 2 + c ^ 2 := Real.sq_sqrt (by positivity)
  have hb_le : |b| ≤ ρ := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg c])
  have h1 : (a + b) ^ 2 + c ^ 2 ≤ 10 * ρ ^ 2 := by
    have hab : |a + b| ≤ 3 * ρ := (abs_add_le a b).trans (by linarith)
    have hsq : (a + b) ^ 2 ≤ 9 * ρ ^ 2 := by
      nlinarith [sq_abs (a + b), abs_nonneg (a + b), hab, hρ_nn]
    linarith [hρ_sq, sq_nonneg b]
  have ht1 : (1 / q) * ((a + b) ^ 2 + c ^ 2) ^ (q / 2) ≤ (1 / q) * (10 : ℝ) ^ (q / 2) * ρ ^ q := by
    have hp : ((a + b) ^ 2 + c ^ 2) ^ (q / 2) ≤ (10 : ℝ) ^ (q / 2) * ρ ^ q := by
      calc ((a + b) ^ 2 + c ^ 2) ^ (q / 2)
          ≤ (10 * ρ ^ 2) ^ (q / 2) := Real.rpow_le_rpow (by positivity) h1 (by positivity)
        _ = (10 : ℝ) ^ (q / 2) * (ρ ^ 2) ^ (q / 2) := Real.mul_rpow (by positivity) (sq_nonneg ρ)
        _ = (10 : ℝ) ^ (q / 2) * ρ ^ q := by
            rw [← Real.rpow_natCast ρ 2, ← Real.rpow_mul hρ_nn]; congr 2; push_cast; ring
    have : 0 ≤ 1 / q := by positivity
    nlinarith
  have ht2 : (1 / q) * |a| ^ q ≤ (1 / q) * (2 : ℝ) ^ q * ρ ^ q := by
    have hp : |a| ^ q ≤ (2 : ℝ) ^ q * ρ ^ q :=
      (Real.rpow_le_rpow (abs_nonneg a) ha_small hq0.le).trans_eq (Real.mul_rpow zero_le_two hρ_nn)
    have : 0 ≤ 1 / q := by positivity
    nlinarith
  have ht3 : |(|a| ^ (q - 2) * a * b)| ≤ (2 : ℝ) ^ (q - 1) * ρ ^ q := by
    rw [abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg a) _)]
    have hpow : |a| ^ (q - 2) * |a| = |a| ^ (q - 1) := by
      by_cases ha0 : a = 0
      · simp [ha0, Real.zero_rpow (show q - 1 ≠ 0 by linarith)]
      · rw [← Real.rpow_add_one (abs_pos.mpr ha0).ne']; congr 1; ring
    rw [hpow]
    calc |a| ^ (q - 1) * |b| ≤ (2 * ρ) ^ (q - 1) * ρ :=
          mul_le_mul (Real.rpow_le_rpow (abs_nonneg a) ha_small (show (0 : ℝ) ≤ q - 1 by linarith))
            hb_le (abs_nonneg b) (Real.rpow_nonneg (by positivity) _)
      _ = (2 : ℝ) ^ (q - 1) * (ρ ^ (q - 1) * ρ) := by rw [Real.mul_rpow zero_le_two hρ_nn]; ring
      _ = (2 : ℝ) ^ (q - 1) * ρ ^ q := by
          by_cases hρ0 : ρ = 0
          · simp [hρ0, Real.zero_rpow hq0.ne']
          · rw [← Real.rpow_add_one (lt_of_le_of_ne hρ_nn (Ne.symm hρ0)).ne']; congr 2; ring
  have h2ρ_pow : (2 * ρ) ^ (q - 2) * ρ ^ 2 = (2 : ℝ) ^ (q - 2) * ρ ^ q := by
    rw [Real.mul_rpow zero_le_two hρ_nn, mul_assoc]
    congr 1
    by_cases hρ0 : ρ = 0
    · simp [hρ0, Real.zero_rpow hq0.ne']
    · rw [← Real.rpow_natCast ρ 2, ← Real.rpow_add (lt_of_le_of_ne hρ_nn (Ne.symm hρ0))]
      congr 1; push_cast; ring
  have hq2_nn : (0 : ℝ) ≤ q - 2 := by linarith
  have ha_pow : |a| ^ (q - 2) ≤ (2 * ρ) ^ (q - 2) :=
    Real.rpow_le_rpow (abs_nonneg a) ha_small hq2_nn
  have ht4 : |((q - 1) / 2) * |a| ^ (q - 2) * b ^ 2| ≤
      ((q - 1) / 2) * (2 : ℝ) ^ (q - 2) * ρ ^ q := by
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg (abs_nonneg a) _))
      (sq_nonneg b))]
    have hmul := mul_le_mul ha_pow (show b ^ 2 ≤ ρ ^ 2 by linarith [hρ_sq, sq_nonneg c])
      (sq_nonneg b) (Real.rpow_nonneg (by positivity) _)
    have hq1 : (0 : ℝ) ≤ (q - 1) / 2 := by linarith
    calc ((q - 1) / 2) * |a| ^ (q - 2) * b ^ 2
        ≤ ((q - 1) / 2) * ((2 * ρ) ^ (q - 2) * ρ ^ 2) := by nlinarith
      _ = ((q - 1) / 2) * (2 : ℝ) ^ (q - 2) * ρ ^ q := by rw [h2ρ_pow]; ring
  have ht5 : |(1 / 2) * |a| ^ (q - 2) * c ^ 2| ≤ (1 / 2) * (2 : ℝ) ^ (q - 2) * ρ ^ q := by
    rw [abs_of_nonneg (by positivity)]
    have hmul := mul_le_mul ha_pow (show c ^ 2 ≤ ρ ^ 2 by linarith [hρ_sq, sq_nonneg b])
      (sq_nonneg c) (Real.rpow_nonneg (by positivity) _)
    calc (1 / 2) * |a| ^ (q - 2) * c ^ 2
        ≤ (1 / 2) * ((2 * ρ) ^ (q - 2) * ρ ^ 2) := by nlinarith
      _ = (1 / 2) * (2 : ℝ) ^ (q - 2) * ρ ^ q := by rw [h2ρ_pow]; ring
  have htri1 : |(1 / q) * ((a + b) ^ 2 + c ^ 2) ^ (q / 2) - (1 / q) * |a| ^ q -
      |a| ^ (q - 2) * a * b - ((q - 1) / 2) * |a| ^ (q - 2) * b ^ 2 -
      (1 / 2) * |a| ^ (q - 2) * c ^ 2| ≤
      |(1 / q) * ((a + b) ^ 2 + c ^ 2) ^ (q / 2)| + |(1 / q) * |a| ^ q| +
      |(|a| ^ (q - 2) * a * b)| + |((q - 1) / 2) * |a| ^ (q - 2) * b ^ 2| +
      |(1 / 2) * |a| ^ (q - 2) * c ^ 2| := by
    have e1 := abs_sub ((1 / q) * ((a + b) ^ 2 + c ^ 2) ^ (q / 2) - (1 / q) * |a| ^ q -
      |a| ^ (q - 2) * a * b - ((q - 1) / 2) * |a| ^ (q - 2) * b ^ 2)
      ((1 / 2) * |a| ^ (q - 2) * c ^ 2)
    have e2 := abs_sub ((1 / q) * ((a + b) ^ 2 + c ^ 2) ^ (q / 2) - (1 / q) * |a| ^ q -
      |a| ^ (q - 2) * a * b) (((q - 1) / 2) * |a| ^ (q - 2) * b ^ 2)
    have e3 := abs_sub ((1 / q) * ((a + b) ^ 2 + c ^ 2) ^ (q / 2) - (1 / q) * |a| ^ q)
      (|a| ^ (q - 2) * a * b)
    have e4 := abs_sub ((1 / q) * ((a + b) ^ 2 + c ^ 2) ^ (q / 2)) ((1 / q) * |a| ^ q)
    linarith
  rw [abs_of_nonneg (by positivity : 0 ≤ (1 / q) * ((a + b) ^ 2 + c ^ 2) ^ (q / 2)),
    abs_of_nonneg (by positivity : 0 ≤ (1 / q) * |a| ^ q)] at htri1
  linarith

private lemma pointwise_complex_power_taylor_large_mvt {q a b c : ℝ} (hq : 2 < q)
    (ha_large : 2 * Real.sqrt (b ^ 2 + c ^ 2) < |a|) :
    ∃ t₂ ∈ Icc (0 : ℝ) 1,
      (∀ t ∈ Icc (0 : ℝ) 1, (a + t * b) ^ 2 + (t * c) ^ 2 ∈ Icc (a ^ 2 / 4) (4 * a ^ 2)) ∧
      (1 / q) * ((a + b) ^ 2 + c ^ 2) ^ (q / 2) - (1 / q) * |a| ^ q -
          |a| ^ (q - 2) * a * b - ((q - 1) / 2) * |a| ^ (q - 2) * b ^ 2 -
          (1 / 2) * |a| ^ (q - 2) * c ^ 2 =
        (1 / 2) *
          ((((a + t₂ * b) ^ 2 + (t₂ * c) ^ 2) ^ ((q - 2) / 2) * (b ^ 2 + c ^ 2) +
            (q - 2) * ((a + t₂ * b) ^ 2 + (t₂ * c) ^ 2) ^ ((q - 4) / 2) *
              ((a + t₂ * b) * b + t₂ * c ^ 2) ^ 2) -
          (((a + 0 * b) ^ 2 + (0 * c) ^ 2) ^ ((q - 2) / 2) * (b ^ 2 + c ^ 2) +
            (q - 2) * ((a + 0 * b) ^ 2 + (0 * c) ^ 2) ^ ((q - 4) / 2) *
              ((a + 0 * b) * b + 0 * c ^ 2) ^ 2)) := by
  have hq0 : 0 < q := by linarith
  set ρ : ℝ := Real.sqrt (b ^ 2 + c ^ 2)
  have hρ_nn : 0 ≤ ρ := Real.sqrt_nonneg _
  have hb_le : |b| ≤ ρ := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg c])
  have hc_le : |c| ≤ ρ := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg b])
  have ha_pos : 0 < |a| := lt_of_le_of_lt (by positivity) ha_large
  have ha2_pos : 0 < a ^ 2 := by rw [← sq_abs]; positivity
  let r : ℝ → ℝ := fun t ↦ (a + t * b) ^ 2 + (t * c) ^ 2
  let r' : ℝ → ℝ := fun t ↦ 2 * ((a + t * b) * b + t * c ^ 2)
  have hr_bounds : ∀ t ∈ Icc (0 : ℝ) 1, r t ∈ Icc (a ^ 2 / 4) (4 * a ^ 2) := fun t ht ↦ by
    have htb : |t * b| ≤ ρ := by
      rw [abs_mul, abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (abs_nonneg b) ht.2).trans hb_le
    have hab_lo : |a| / 2 ≤ |a + t * b| := by
      have := abs_sub_abs_le_abs_sub a (-(t * b))
      simp only [sub_neg_eq_add, abs_neg] at this; linarith
    have hlo : a ^ 2 / 4 ≤ (a + t * b) ^ 2 := by
      nlinarith [sq_abs (a + t * b), sq_abs a, hab_lo, ha_pos]
    have hab_hi : |a + t * b| ≤ (3 / 2) * |a| := (abs_add_le a (t * b)).trans (by linarith)
    have hhi1 : (a + t * b) ^ 2 ≤ (9 / 4) * a ^ 2 := by
      nlinarith [sq_abs (a + t * b), abs_nonneg (a + t * b), sq_abs a, hab_hi, ha_pos]
    have hhi2 : (t * c) ^ 2 ≤ a ^ 2 / 4 := by
      have htc : |t * c| ≤ |a| / 2 := by
        rw [abs_mul, abs_of_nonneg ht.1]
        exact ((mul_le_of_le_one_left (abs_nonneg c) ht.2).trans hc_le).trans (by linarith)
      nlinarith [sq_abs (t * c), abs_nonneg (t * c), sq_abs a, htc, ha_pos]
    exact ⟨by dsimp only [r]; linarith [sq_nonneg (t * c)], by dsimp only [r]; linarith⟩
  have hr_pos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < r t := fun t ht ↦
    lt_of_lt_of_le (by positivity) (hr_bounds t ht).1
  have hdr : ∀ t : ℝ, HasDerivAt r (r' t) t := fun t ↦ by
    have h1 : HasDerivAt (fun τ ↦ a + τ * b) b t :=
      (((hasDerivAt_id' t).mul_const b).const_add a).congr_deriv (by ring)
    have h2 : HasDerivAt (fun τ ↦ τ * c) c t := by simpa using (hasDerivAt_id' t).mul_const c
    exact ((h1.pow 2).add (h2.pow 2)).congr_deriv (by dsimp only [r']; ring)
  let F : ℝ → ℝ := fun t ↦ (1 / q) * (r t) ^ (q / 2)
  let F' : ℝ → ℝ := fun t ↦ (r t) ^ ((q - 2) / 2) * ((a + t * b) * b + t * c ^ 2)
  let F'' : ℝ → ℝ := fun t ↦ (r t) ^ ((q - 2) / 2) * (b ^ 2 + c ^ 2) +
    (q - 2) * (r t) ^ ((q - 4) / 2) * ((a + t * b) * b + t * c ^ 2) ^ 2
  have hdF : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt F (F' t) t := fun t ht ↦ by
    have hp := (Real.hasDerivAt_rpow_const (p := q / 2) (Or.inl (hr_pos t ht).ne')).comp t (hdr t)
    exact (hp.const_mul (1 / q)).congr_deriv (by
      dsimp only [F', r']; rw [show q / 2 - 1 = (q - 2) / 2 by ring]; field_simp [hq0.ne'])
  have hdF' : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt F' (F'' t) t := fun t ht ↦ by
    have hp := (Real.hasDerivAt_rpow_const (p := (q - 2) / 2)
      (Or.inl (hr_pos t ht).ne')).comp t (hdr t)
    have hl : HasDerivAt (fun τ ↦ (a + τ * b) * b + τ * c ^ 2) (b ^ 2 + c ^ 2) t := by
      have h1 : HasDerivAt (fun τ ↦ (a + τ * b) * b) (b * b) t :=
        ((((hasDerivAt_id' t).mul_const b).const_add a).mul_const b).congr_deriv (by ring)
      have h2 : HasDerivAt (fun τ ↦ τ * c ^ 2) (c ^ 2) t := by
        simpa using (hasDerivAt_id' t).mul_const (c ^ 2)
      exact (h1.add h2).congr_deriv (by ring)
    exact (hp.mul hl).congr_deriv (by
      dsimp only [Function.comp_apply, F'', r']; rw [show (q - 2) / 2 - 1 = (q - 4) / 2 by ring]
      ring)
  let g : ℝ → ℝ := fun t ↦ F t - F 0 - t * F' 0 - (t ^ 2 / 2) * F'' 0
  let g' : ℝ → ℝ := fun t ↦ F' t - F' 0 - t * F'' 0
  have hdg : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g (g' t) t := fun t ht ↦
    (((hdF t ht).sub_const (F 0)).sub (by simpa using (hasDerivAt_id' t).mul_const (F' 0))).sub
      ((((hasDerivAt_pow 2 t).div_const 2).mul_const (F'' 0)).congr_deriv (by ring))
  have hdg' : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g' (F'' t - F'' 0) t := fun t ht ↦
    ((hdF' t ht).sub_const (F' 0)).sub (by simpa using (hasDerivAt_id' t).mul_const (F'' 0))
  obtain ⟨t₁, ht₁, hratio⟩ := exists_ratio_hasDerivAt_eq_ratio_slope g g' zero_lt_one
    (fun t ht ↦ (hdg t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ hdg t (Ioo_subset_Icc_self ht))
    (fun t : ℝ ↦ t ^ 2 / 2) (fun t : ℝ ↦ t) (by fun_prop)
    (fun t _ ↦ ((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by ring))
  have hg0 : g 0 = 0 := by dsimp only [g]; ring
  have hg'0 : g' 0 = 0 := by dsimp only [g']; ring
  obtain ⟨t₂, ht₂, hslp⟩ := exists_hasDerivAt_eq_slope g' (fun t ↦ F'' t - F'' 0) ht₁.1
    (fun t ht ↦ (hdg' t ⟨ht.1, ht.2.trans ht₁.2.le⟩).continuousAt.continuousWithinAt)
    (fun t ht ↦ hdg' t ⟨ht.1.le, ht.2.le.trans ht₁.2.le⟩)
  have hg1_eq : g 1 = (1 / 2) * (F'' t₂ - F'' 0) := by
    have h1 : g 1 = g' t₁ / (2 * t₁) := by
      rw [hg0, sub_zero, show (1 ^ 2 / 2 - 0 ^ 2 / 2 : ℝ) = 1 / 2 by ring] at hratio
      have ht₁_ne : t₁ ≠ 0 := ht₁.1.ne'
      field_simp [ht₁_ne] at hratio ⊢; linarith
    have h2 : g' t₁ / t₁ = F'' t₂ - F'' 0 := by
      rw [hg'0, sub_zero, sub_zero] at hslp; exact hslp.symm
    rw [h1, ← h2]; ring
  have hr0_pow : ∀ p : ℝ, (r 0) ^ (p / 2) = |a| ^ p := fun p ↦ by
    rw [show r 0 = |a| ^ 2 by dsimp only [r]; rw [sq_abs]; ring,
      ← Real.rpow_natCast |a| 2, ← Real.rpow_mul (abs_nonneg a)]
    congr 1; push_cast; ring
  have hg1_ident : g 1 = (1 / q) * ((a + b) ^ 2 + c ^ 2) ^ (q / 2) - (1 / q) * |a| ^ q -
      |a| ^ (q - 2) * a * b - ((q - 1) / 2) * |a| ^ (q - 2) * b ^ 2 -
      (1 / 2) * |a| ^ (q - 2) * c ^ 2 := by
    have hF1 : F 1 = (1 / q) * ((a + b) ^ 2 + c ^ 2) ^ (q / 2) := by dsimp only [F, r]; simp
    have hF0 : F 0 = (1 / q) * |a| ^ q := by dsimp only [F]; rw [hr0_pow q]
    have hF'0 : F' 0 = |a| ^ (q - 2) * a * b := by dsimp only [F']; rw [hr0_pow (q - 2)]; ring
    have hF''0 : F'' 0 = (q - 1) * |a| ^ (q - 2) * b ^ 2 + |a| ^ (q - 2) * c ^ 2 := by
      dsimp only [F'']; rw [hr0_pow (q - 2), hr0_pow (q - 4)]
      have hsq : |a| ^ (q - 4) * (a * b) ^ 2 = |a| ^ (q - 2) * b ^ 2 := by
        rw [mul_pow, ← sq_abs a, ← Real.rpow_natCast |a| 2, ← mul_assoc, ← Real.rpow_add ha_pos]
        congr 2; push_cast; ring
      rw [show ((a + 0 * b) * b + 0 * c ^ 2) ^ 2 = (a * b) ^ 2 by ring, mul_assoc, hsq]; ring
    dsimp only [g]; rw [hF1, hF0, hF'0, hF''0]; ring
  exact ⟨t₂, ⟨ht₂.1.le, ht₂.2.le.trans ht₁.2.le⟩, hr_bounds, hg1_ident.symm.trans hg1_eq⟩

private lemma pointwise_complex_power_taylor_large {q a b c : ℝ} (hq : 2 < q)
    (ha_large : 2 * Real.sqrt (b ^ 2 + c ^ 2) < |a|) :
    |(1 / q) * ((a + b) ^ 2 + c ^ 2) ^ (q / 2) - (1 / q) * |a| ^ q -
        |a| ^ (q - 2) * a * b - ((q - 1) / 2) * |a| ^ (q - 2) * b ^ 2 -
        (1 / 2) * |a| ^ (q - 2) * c ^ 2| ≤
      ((1 / 2) * ((3 / 2) * |q - 2| *
        max (((1 : ℝ) / 4) ^ ((q - 4) / 2)) ((4 : ℝ) ^ ((q - 4) / 2)) +
        (q - 2) * (6 * |q - 4| *
          max (((1 : ℝ) / 4) ^ ((q - 6) / 2)) ((4 : ℝ) ^ ((q - 6) / 2)) + 3))) *
        |a| ^ (q - 3) * Real.sqrt (b ^ 2 + c ^ 2) ^ 3 := by
  obtain ⟨t₂, ht₂_mem, hr_bounds, hrem_eq⟩ := pointwise_complex_power_taylor_large_mvt hq ha_large
  set K1 : ℝ := max (((1 : ℝ) / 4) ^ ((q - 4) / 2)) ((4 : ℝ) ^ ((q - 4) / 2))
  set K2 : ℝ := max (((1 : ℝ) / 4) ^ ((q - 6) / 2)) ((4 : ℝ) ^ ((q - 6) / 2))
  set C2 : ℝ := (1 / 2) * ((3 / 2) * |q - 2| * K1 + (q - 2) * (6 * |q - 4| * K2 + 3))
  set ρ : ℝ := Real.sqrt (b ^ 2 + c ^ 2)
  have hρ_nn : 0 ≤ ρ := Real.sqrt_nonneg _
  have hρ_sq : ρ ^ 2 = b ^ 2 + c ^ 2 := Real.sq_sqrt (by positivity)
  have hb_le : |b| ≤ ρ := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg c])
  have ha_pos : 0 < |a| := lt_of_le_of_lt (by positivity) ha_large
  have ha2_pos : 0 < a ^ 2 := by rw [← sq_abs]; positivity
  set r2 : ℝ := (a + t₂ * b) ^ 2 + (t₂ * c) ^ 2
  set r0 : ℝ := (a + 0 * b) ^ 2 + (0 * c) ^ 2
  have hr0_mem : r0 ∈ Icc (a ^ 2 / 4) (4 * a ^ 2) := hr_bounds 0 ⟨le_rfl, zero_le_one⟩
  have hrt₂_mem : r2 ∈ Icc (a ^ 2 / 4) (4 * a ^ 2) := hr_bounds t₂ ht₂_mem
  have hr0_pow : ∀ p : ℝ, r0 ^ (p / 2) = |a| ^ p := fun p ↦ by
    rw [show r0 = |a| ^ 2 by dsimp only [r0]; rw [sq_abs]; ring,
      ← Real.rpow_natCast |a| 2, ← Real.rpow_mul (abs_nonneg a)]
    congr 1; push_cast; ring
  have hr_diff : |r2 - r0| ≤ 3 * |a| * ρ := by
    rw [show r2 - r0 = 2 * t₂ * a * b + t₂ ^ 2 * ρ ^ 2 by dsimp only [r2, r0]; rw [hρ_sq]; ring]
    have h1 : |2 * t₂ * a * b| ≤ 2 * |a| * ρ := by
      rw [abs_mul, abs_mul, abs_mul, show |(2 : ℝ)| = 2 by norm_num, abs_of_nonneg ht₂_mem.1]
      calc 2 * t₂ * |a| * |b| ≤ 2 * 1 * |a| * ρ := by gcongr; exact ht₂_mem.2
        _ = 2 * |a| * ρ := by ring
    have h2 : |t₂ ^ 2 * ρ ^ 2| ≤ |a| * ρ := by
      rw [abs_of_nonneg (by positivity)]
      have ht2sq : t₂ ^ 2 ≤ 1 := by nlinarith [ht₂_mem.1, ht₂_mem.2]
      nlinarith [ha_large, hρ_nn]
    exact (abs_add_le _ _).trans (by linarith)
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
  have hterm1 : |(r2 ^ ((q - 2) / 2) - r0 ^ ((q - 2) / 2)) * (b ^ 2 + c ^ 2)| ≤
      (3 / 2) * |q - 2| * K1 * |a| ^ (q - 3) * ρ ^ 3 := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ b ^ 2 + c ^ 2), ← hρ_sq]
    have hmvt := abs_rpow_sub_rpow_le_on_Icc (p := (q - 2) / 2) (by positivity) hrt₂_mem hr0_mem
    rw [show (q - 2) / 2 - 1 = (q - 4) / 2 by ring, hpow_scale ((q - 4) / 2), abs_div,
      show |(2 : ℝ)| = 2 by norm_num, show 2 * ((q - 4) / 2) = q - 4 by ring] at hmvt
    have hK1_nn : 0 ≤ K1 := le_trans (Real.rpow_nonneg (by positivity) _) (le_max_left _ _)
    have hcomb : |a| ^ (q - 4) * |a| = |a| ^ (q - 3) := by
      rw [← Real.rpow_add_one ha_pos.ne']; congr 1; ring
    calc |r2 ^ ((q - 2) / 2) - r0 ^ ((q - 2) / 2)| * ρ ^ 2
        ≤ (|q - 2| / 2 * (K1 * |a| ^ (q - 4)) * (3 * |a| * ρ)) * ρ ^ 2 := by
          gcongr; exact hmvt.trans (mul_le_mul_of_nonneg_left hr_diff (by positivity))
      _ = (3 / 2) * |q - 2| * K1 * (|a| ^ (q - 4) * |a|) * ρ ^ 3 := by ring
      _ = (3 / 2) * |q - 2| * K1 * |a| ^ (q - 3) * ρ ^ 3 := by rw [hcomb]
  have hterm2 : |r2 ^ ((q - 4) / 2) * ((a + t₂ * b) * b + t₂ * c ^ 2) ^ 2 -
      r0 ^ ((q - 4) / 2) * ((a + 0 * b) * b + 0 * c ^ 2) ^ 2| ≤
      (6 * |q - 4| * K2 + 3) * |a| ^ (q - 3) * ρ ^ 3 := by
    set u1 := (a + t₂ * b) * b + t₂ * c ^ 2
    set u0 := (a + 0 * b) * b + 0 * c ^ 2
    rw [show r2 ^ ((q - 4) / 2) * u1 ^ 2 - r0 ^ ((q - 4) / 2) * u0 ^ 2 =
        (r2 ^ ((q - 4) / 2) - r0 ^ ((q - 4) / 2)) * u1 ^ 2 +
          r0 ^ ((q - 4) / 2) * (u1 ^ 2 - u0 ^ 2) by ring]
    have hu1_bd : |u1| ≤ 2 * |a| * ρ := by
      have h1 : |u1| ≤ |a| * |b| + t₂ * (b ^ 2 + c ^ 2) := by
        rw [show u1 = a * b + t₂ * (b ^ 2 + c ^ 2) by dsimp only [u1]; ring]
        exact (abs_add_le _ _).trans (by
          rw [abs_mul, abs_mul, abs_of_nonneg ht₂_mem.1,
            abs_of_nonneg (show 0 ≤ b ^ 2 + c ^ 2 by positivity)])
      have h2 : t₂ * (b ^ 2 + c ^ 2) ≤ |a| * ρ := by
        rw [← hρ_sq]; nlinarith [ht₂_mem.1, ht₂_mem.2, ha_large, hρ_nn]
      linarith [mul_le_mul_of_nonneg_left hb_le ha_pos.le]
    have hu1_sq : u1 ^ 2 ≤ 4 * |a| ^ 2 * ρ ^ 2 := by
      nlinarith [sq_abs u1, abs_nonneg u1, hu1_bd, ha_pos, hρ_nn]
    have ha_part : |(r2 ^ ((q - 4) / 2) - r0 ^ ((q - 4) / 2)) * u1 ^ 2| ≤
        6 * |q - 4| * K2 * |a| ^ (q - 3) * ρ ^ 3 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg u1)]
      have hmvt := abs_rpow_sub_rpow_le_on_Icc (p := (q - 4) / 2) (by positivity) hrt₂_mem hr0_mem
      rw [show (q - 4) / 2 - 1 = (q - 6) / 2 by ring, hpow_scale ((q - 6) / 2), abs_div,
        show |(2 : ℝ)| = 2 by norm_num, show 2 * ((q - 6) / 2) = q - 6 by ring] at hmvt
      have hK2_nn : 0 ≤ K2 := le_trans (Real.rpow_nonneg (by positivity) _) (le_max_left _ _)
      have hcomb : |a| ^ (q - 6) * |a| * |a| ^ 2 = |a| ^ (q - 3) := by
        rw [← Real.rpow_add_one ha_pos.ne', ← Real.rpow_natCast |a| 2, ← Real.rpow_add ha_pos]
        congr 1; push_cast; ring
      calc |r2 ^ ((q - 4) / 2) - r0 ^ ((q - 4) / 2)| * u1 ^ 2
          ≤ (|q - 4| / 2 * (K2 * |a| ^ (q - 6)) * (3 * |a| * ρ)) * (4 * |a| ^ 2 * ρ ^ 2) := by
            gcongr; exact hmvt.trans (mul_le_mul_of_nonneg_left hr_diff (by positivity))
        _ = 6 * |q - 4| * K2 * (|a| ^ (q - 6) * |a| * |a| ^ 2) * ρ ^ 3 := by ring
        _ = 6 * |q - 4| * K2 * |a| ^ (q - 3) * ρ ^ 3 := by rw [hcomb]
    have hb_part : |r0 ^ ((q - 4) / 2) * (u1 ^ 2 - u0 ^ 2)| ≤ 3 * |a| ^ (q - 3) * ρ ^ 3 := by
      have hr0_pos : 0 < r0 := lt_of_lt_of_le (by positivity) hr0_mem.1
      rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hr0_pos.le _), hr0_pow (q - 4)]
      have hdiff_u : |u1 - u0| ≤ ρ ^ 2 := by
        rw [show u1 - u0 = t₂ * ρ ^ 2 by dsimp only [u1, u0]; rw [hρ_sq]; ring,
          abs_of_nonneg (mul_nonneg ht₂_mem.1 (sq_nonneg ρ))]
        nlinarith [ht₂_mem.2, sq_nonneg ρ]
      have hsum_u : |u1 + u0| ≤ 3 * |a| * ρ := by
        have hu0_bd : |u0| ≤ |a| * ρ := by
          rw [show u0 = a * b by dsimp only [u0]; ring, abs_mul]
          exact mul_le_mul_of_nonneg_left hb_le ha_pos.le
        exact (abs_add_le u1 u0).trans (by linarith)
      have hsq_diff : |u1 ^ 2 - u0 ^ 2| ≤ 3 * |a| * ρ ^ 3 := by
        rw [show u1 ^ 2 - u0 ^ 2 = (u1 - u0) * (u1 + u0) by ring, abs_mul]
        calc |u1 - u0| * |u1 + u0| ≤ ρ ^ 2 * (3 * |a| * ρ) :=
              mul_le_mul hdiff_u hsum_u (abs_nonneg _) (sq_nonneg ρ)
          _ = 3 * |a| * ρ ^ 3 := by ring
      have hcomb : |a| ^ (q - 4) * |a| = |a| ^ (q - 3) := by
        rw [← Real.rpow_add_one ha_pos.ne']; congr 1; ring
      calc |a| ^ (q - 4) * |u1 ^ 2 - u0 ^ 2|
          ≤ |a| ^ (q - 4) * (3 * |a| * ρ ^ 3) :=
            mul_le_mul_of_nonneg_left hsq_diff (Real.rpow_nonneg ha_pos.le _)
        _ = 3 * (|a| ^ (q - 4) * |a|) * ρ ^ 3 := by ring
        _ = 3 * |a| ^ (q - 3) * ρ ^ 3 := by rw [hcomb]
    exact (abs_add_le _ _).trans (by linarith)
  rw [hrem_eq, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hring (x1 y1 x2 y2 w1 w2 z k : ℝ) :
      (x1 * z + k * x2 * w1) - (y1 * z + k * y2 * w2) =
        (x1 - y1) * z + k * (x2 * w1 - y2 * w2) := by ring
  change (1 / 2) * |(_ * _ + _ * _ * _) - (_ * _ + _ * _ * _)| ≤ C2 * |a| ^ (q - 3) * ρ ^ 3
  rw [hring]
  have hterm2' : |(q - 2) * (r2 ^ ((q - 4) / 2) * ((a + t₂ * b) * b + t₂ * c ^ 2) ^ 2 -
      r0 ^ ((q - 4) / 2) * ((a + 0 * b) * b + 0 * c ^ 2) ^ 2)| ≤
      (q - 2) * ((6 * |q - 4| * K2 + 3) * |a| ^ (q - 3) * ρ ^ 3) := by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hq.le)]
    exact mul_le_mul_of_nonneg_left hterm2 (sub_nonneg.mpr hq.le)
  have h2 := (abs_add_le _ _).trans (add_le_add hterm1 hterm2')
  have hC2 (x y z : ℝ) : (1 / 2) * (x * z + y * z) = ((1 / 2) * (x + y)) * z := by ring
  calc (1 / 2) * _ ≤ (1 / 2) * ((3 / 2) * |q - 2| * K1 * |a| ^ (q - 3) * ρ ^ 3 +
          (q - 2) * ((6 * |q - 4| * K2 + 3) * |a| ^ (q - 3) * ρ ^ 3)) :=
        mul_le_mul_of_nonneg_left h2 (by norm_num)
    _ = C2 * |a| ^ (q - 3) * ρ ^ 3 := by
        rw [show (3 / 2) * |q - 2| * K1 * |a| ^ (q - 3) * ρ ^ 3 =
              ((3 / 2) * |q - 2| * K1) * (|a| ^ (q - 3) * ρ ^ 3) by ring,
            show (q - 2) * ((6 * |q - 4| * K2 + 3) * |a| ^ (q - 3) * ρ ^ 3) =
              ((q - 2) * (6 * |q - 4| * K2 + 3)) * (|a| ^ (q - 3) * ρ ^ 3) by ring,
            hC2, ← mul_assoc]

/-- Pointwise second-order Taylor remainder bound for `(1/q) ((a + b)² + c²)^{q/2}` around `(a, 0)`
for all `q > 2` and `a, b, c ∈ ℝ`. -/
private lemma pointwise_complex_power_taylor_bound {q : ℝ} (hq : 2 < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ a b c : ℝ,
      |(1 / q) * ((a + b) ^ 2 + c ^ 2) ^ (q / 2) - (1 / q) * |a| ^ q -
          |a| ^ (q - 2) * a * b - ((q - 1) / 2) * |a| ^ (q - 2) * b ^ 2 -
          (1 / 2) * |a| ^ (q - 2) * c ^ 2| ≤
        if q ≤ 3 then C * (b ^ 2 + c ^ 2) ^ (q / 2)
        else C * ((b ^ 2 + c ^ 2) ^ (q / 2) + |a| ^ (q - 3) * (b ^ 2 + c ^ 2) ^ ((3 : ℝ) / 2)) := by
  have hq0 : 0 < q := by linarith
  set C1 : ℝ := (1 / q) * (10 : ℝ) ^ (q / 2) + (1 / q) * (2 : ℝ) ^ q + (2 : ℝ) ^ (q - 1) +
    ((q - 1) / 2) * (2 : ℝ) ^ (q - 2) + (1 / 2) * (2 : ℝ) ^ (q - 2)
  set C2 : ℝ := (1 / 2) * ((3 / 2) * |q - 2| *
      max (((1 : ℝ) / 4) ^ ((q - 4) / 2)) ((4 : ℝ) ^ ((q - 4) / 2)) +
    (q - 2) * (6 * |q - 4| *
      max (((1 : ℝ) / 4) ^ ((q - 6) / 2)) ((4 : ℝ) ^ ((q - 6) / 2)) + 3))
  set C : ℝ := max C1 C2 + 1
  have hC1_nn : 0 ≤ C1 := by
    have : 0 ≤ q - 1 := by linarith
    positivity
  have hC2_nn : 0 ≤ C2 := by
    have : 0 ≤ q - 2 := by linarith
    have : 0 ≤ max (((1 : ℝ) / 4) ^ ((q - 4) / 2)) ((4 : ℝ) ^ ((q - 4) / 2)) :=
      le_trans (Real.rpow_nonneg (by positivity) _) (le_max_left _ _)
    have : 0 ≤ max (((1 : ℝ) / 4) ^ ((q - 6) / 2)) ((4 : ℝ) ^ ((q - 6) / 2)) :=
      le_trans (Real.rpow_nonneg (by positivity) _) (le_max_left _ _)
    positivity
  refine ⟨C, by linarith [le_trans hC1_nn (le_max_left C1 C2)], fun a b c ↦ ?_⟩
  set ρ : ℝ := Real.sqrt (b ^ 2 + c ^ 2)
  have hρ_nn : 0 ≤ ρ := Real.sqrt_nonneg _
  have hρ_sq : ρ ^ 2 = b ^ 2 + c ^ 2 := Real.sq_sqrt (by positivity)
  have hρ_pow : ∀ p : ℝ, (b ^ 2 + c ^ 2) ^ (p / 2) = ρ ^ p := fun p ↦ by
    rw [← hρ_sq, ← Real.rpow_natCast ρ 2, ← Real.rpow_mul hρ_nn]; congr 1; push_cast; ring
  have hC1_le : C1 ≤ C := (le_max_left C1 C2).trans (by linarith)
  have hC2_le : C2 ≤ C := (le_max_right C1 C2).trans (by linarith)
  by_cases ha_small : |a| ≤ 2 * ρ
  · have htot := pointwise_complex_power_taylor_small hq ha_small
    split_ifs
    · rw [hρ_pow q]
      exact htot.trans (mul_le_mul_of_nonneg_right hC1_le (Real.rpow_nonneg hρ_nn q))
    · rw [hρ_pow q]
      have hnn2 : 0 ≤ |a| ^ (q - 3) * (b ^ 2 + c ^ 2) ^ ((3 : ℝ) / 2) := by positivity
      calc _ ≤ C1 * ρ ^ q := htot
        _ ≤ C * ρ ^ q := mul_le_mul_of_nonneg_right hC1_le (Real.rpow_nonneg hρ_nn q)
        _ ≤ C * (ρ ^ q + |a| ^ (q - 3) * (b ^ 2 + c ^ 2) ^ ((3 : ℝ) / 2)) := by nlinarith
  · push Not at ha_small
    have hrem := pointwise_complex_power_taylor_large hq ha_small
    split_ifs with hq3
    · rw [hρ_pow q]
      have hle_ρ : |a| ^ (q - 3) * ρ ^ 3 ≤ ρ ^ q := by
        by_cases hρ0 : ρ = 0
        · simp [hρ0, Real.zero_rpow hq0.ne']
        · have hρ_pos : 0 < ρ := lt_of_le_of_ne hρ_nn (Ne.symm hρ0)
          have h1 : |a| ^ (q - 3) ≤ ρ ^ (q - 3) :=
            Real.rpow_le_rpow_of_nonpos hρ_pos (by linarith) (by linarith)
          calc |a| ^ (q - 3) * ρ ^ 3 ≤ ρ ^ (q - 3) * ρ ^ 3 :=
                mul_le_mul_of_nonneg_right h1 (by positivity)
            _ = ρ ^ q := by
                rw [← Real.rpow_natCast ρ 3, ← Real.rpow_add hρ_pos]; congr 1; push_cast; ring
      calc _ ≤ C2 * |a| ^ (q - 3) * ρ ^ 3 := hrem
        _ ≤ C2 * ρ ^ q := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hle_ρ hC2_nn
        _ ≤ C * ρ ^ q := mul_le_mul_of_nonneg_right hC2_le (Real.rpow_nonneg hρ_nn q)
    · rw [hρ_pow q, hρ_pow 3, show ρ ^ (3 : ℝ) = ρ ^ (3 : ℕ) from Real.rpow_natCast ρ 3]
      have hnn1 : 0 ≤ ρ ^ q := Real.rpow_nonneg hρ_nn q
      have hnn2 : 0 ≤ |a| ^ (q - 3) * ρ ^ (3 : ℕ) := by positivity
      calc _ ≤ C2 * (|a| ^ (q - 3) * ρ ^ (3 : ℕ)) := by rw [← mul_assoc]; exact hrem
        _ ≤ C * (|a| ^ (q - 3) * ρ ^ (3 : ℕ)) := mul_le_mul_of_nonneg_right hC2_le hnn2
        _ ≤ C * (ρ ^ q + |a| ^ (q - 3) * ρ ^ (3 : ℕ)) := by nlinarith

/-- **Second-order Taylor expansion of `complexHarmonicAction`** around any stationary weak
solution `u₀`: for every `ε > 0`, there exists `δ > 0` such that whenever `‖h‖ ≤ δ`,
`|S_λ(u₀ + h) - S_λ(u₀) - (1/2) L_+(h.re, h.re) - (1/2) L_-(h.im, h.im)| ≤ ε ‖h‖²`. -/
theorem complexHarmonicAction_second_order_expansion [Nontrivial E] {s q lam : ℝ} {hs : 0 < s}
    (hq : IsHarmonicSobolevSubcritical E s q) {u₀ : HarmonicFracSobolev E hs}
    (hu₀ : IsHarmonicWeakSolution q lam u₀) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ h : ComplexHarmonicFracSobolev E hs,
      ‖h‖ ≤ δ →
      |complexHarmonicAction q lam (ComplexHarmonicFracSobolev.ofReal u₀ + h) -
          complexHarmonicAction q lam (ComplexHarmonicFracSobolev.ofReal u₀) -
          (1 / 2) * harmonicLinearizedQuadForm q lam u₀ h.re -
          (1 / 2) * harmonicImagQuadForm q lam u₀ h.im| ≤ ε * ‖h‖ ^ 2 := by
  have : Fact (1 ≤ ENNReal.ofReal q) := fact_one_le_ofReal_q hq.1
  have hq0 : 0 < q := by linarith [hq.1]
  let J := harmonicToLpQCLM (E := E) hs hq.1.le hq.2
  set M_J : ℝ := ‖J‖
  have hMJ_nn : 0 ≤ M_J := norm_nonneg J
  obtain ⟨C, hC_pos, hpt⟩ := pointwise_complex_power_taylor_bound hq.1
  -- Key `L^q` integral bound for `h`: `∫ (h.re² + h.im²)^{q/2} ≤ (4 M_J ‖h‖)^q`.
  have hρ_Lq : ∀ h : ComplexHarmonicFracSobolev E hs,
      Integrable (fun x : E ↦
        ((h.re.toFracSobolev.toLp x) ^ 2 + (h.im.toFracSobolev.toLp x) ^ 2) ^ (q / 2)) volume ∧
      ∫ x : E, ((h.re.toFracSobolev.toLp x) ^ 2 + (h.im.toFracSobolev.toLp x) ^ 2) ^ (q / 2) ≤
        (4 * M_J * ‖h‖) ^ q := fun h ↦ by
    have heq : (fun x : E ↦
        ((h.re.toFracSobolev.toLp x) ^ 2 + (h.im.toFracSobolev.toLp x) ^ 2) ^ (q / 2)) =ᵐ[volume]
        fun x : E ↦ ‖h.toLp x‖ ^ q := by
      filter_upwards [ComplexHarmonicFracSobolev.norm_toLp_sq_ae h] with x hx
      rw [← hx, ← Real.rpow_natCast ‖h.toLp x‖ 2, ← Real.rpow_mul (norm_nonneg _)]
      congr 1; push_cast; ring
    refine ⟨(integrable_norm_toLp_rpow_q hq h).congr heq.symm, ?_⟩
    rw [integral_congr_ae heq]
    have hnorm := integral_norm_toLp_rpow_le hq h
    have hle : (∫ x : E, ‖h.toLp x‖ ^ q) ^ (1 / q) ≤ 4 * M_J * ‖h‖ := by
      have h1 : ‖J h.re‖ ≤ M_J * ‖h‖ :=
        (J.le_opNorm h.re).trans (mul_le_mul_of_nonneg_left (norm_re_le h) hMJ_nn)
      have h2 : ‖J h.im‖ ≤ M_J * ‖h‖ :=
        (J.le_opNorm h.im).trans (mul_le_mul_of_nonneg_left (norm_im_le h) hMJ_nn)
      linarith
    have hr := Real.rpow_le_rpow
      (Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _) hle hq0.le
    rw [← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
      one_div_mul_cancel hq0.ne', Real.rpow_one] at hr
    exact hr
  -- Helper: a.e. equality for `‖(ofReal u₀ + h).toLp x‖^q`.
  have hsum_ae : ∀ h : ComplexHarmonicFracSobolev E hs,
      (fun x : E ↦ ‖(ComplexHarmonicFracSobolev.ofReal u₀ + h).toLp x‖ ^ q) =ᵐ[volume]
      fun x : E ↦ ((u₀.toFracSobolev.toLp x + h.re.toFracSobolev.toLp x) ^ 2 +
        (h.im.toFracSobolev.toLp x) ^ 2) ^ (q / 2) := fun h ↦ by
    filter_upwards [ComplexHarmonicFracSobolev.norm_toLp_sq_ae
        (ComplexHarmonicFracSobolev.ofReal u₀ + h),
      Lp.coeFn_add u₀.toFracSobolev.toLp h.re.toFracSobolev.toLp] with x hnorm hadd
    have hre_x : (ComplexHarmonicFracSobolev.ofReal u₀ + h).re.toFracSobolev.toLp x =
        u₀.toFracSobolev.toLp x + h.re.toFracSobolev.toLp x := by
      simpa [ComplexHarmonicFracSobolev.re_add, ofReal_re, InhomogFracSobolev.toFracSobolev_add,
        RealFracSobolev.toLp_add] using hadd
    have him_x : (ComplexHarmonicFracSobolev.ofReal u₀ + h).im.toFracSobolev.toLp x =
        h.im.toFracSobolev.toLp x := by simp [ComplexHarmonicFracSobolev.im_add, ofReal_im]
    rw [hre_x, him_x] at hnorm
    rw [← hnorm, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg _)]
    congr 1; push_cast; ring
  -- Exact identity for the difference of action minus quadratic terms.
  have hdiff_eq : ∀ h : ComplexHarmonicFracSobolev E hs,
      Integrable (fun x : E ↦
        (1 / q) * ((u₀.toFracSobolev.toLp x + h.re.toFracSobolev.toLp x) ^ 2 +
            (h.im.toFracSobolev.toLp x) ^ 2) ^ (q / 2) -
          (1 / q) * |u₀.toFracSobolev.toLp x| ^ q -
          |u₀.toFracSobolev.toLp x| ^ (q - 2) * u₀.toFracSobolev.toLp x *
            h.re.toFracSobolev.toLp x -
          ((q - 1) / 2) * |u₀.toFracSobolev.toLp x| ^ (q - 2) * (h.re.toFracSobolev.toLp x) ^ 2 -
          (1 / 2) * |u₀.toFracSobolev.toLp x| ^ (q - 2) * (h.im.toFracSobolev.toLp x) ^ 2) volume ∧
      complexHarmonicAction q lam (ComplexHarmonicFracSobolev.ofReal u₀ + h) -
        complexHarmonicAction q lam (ComplexHarmonicFracSobolev.ofReal u₀) -
        (1 / 2) * harmonicLinearizedQuadForm q lam u₀ h.re -
        (1 / 2) * harmonicImagQuadForm q lam u₀ h.im =
      -(∫ x : E, ((1 / q) * ((u₀.toFracSobolev.toLp x + h.re.toFracSobolev.toLp x) ^ 2 +
          (h.im.toFracSobolev.toLp x) ^ 2) ^ (q / 2) -
          (1 / q) * |u₀.toFracSobolev.toLp x| ^ q -
          |u₀.toFracSobolev.toLp x| ^ (q - 2) * u₀.toFracSobolev.toLp x *
            h.re.toFracSobolev.toLp x -
          ((q - 1) / 2) * |u₀.toFracSobolev.toLp x| ^ (q - 2) * (h.re.toFracSobolev.toLp x) ^ 2 -
          (1 / 2) * |u₀.toFracSobolev.toLp x| ^ (q - 2) * (h.im.toFracSobolev.toLp x) ^ 2)) := by
    intro h
    have hint1 : Integrable (fun x : E ↦ (1 / q) * ((u₀.toFracSobolev.toLp x +
        h.re.toFracSobolev.toLp x) ^ 2 + (h.im.toFracSobolev.toLp x) ^ 2) ^ (q / 2)) volume :=
      ((integrable_norm_toLp_rpow_q hq (ComplexHarmonicFracSobolev.ofReal u₀ + h)).congr
        (hsum_ae h)).const_mul (1 / q)
    have hint2 : Integrable (fun x : E ↦ (1 / q) * |u₀.toFracSobolev.toLp x| ^ q) volume :=
      (integrable_abs_rpow_q hq u₀).const_mul (1 / q)
    have hint3 : Integrable (fun x : E ↦ |u₀.toFracSobolev.toLp x| ^ (q - 2) *
        u₀.toFracSobolev.toLp x * h.re.toFracSobolev.toLp x) volume :=
      integrable_weight_mul_mul hs hq u₀ u₀ h.re
    have hint4 : Integrable (fun x : E ↦ ((q - 1) / 2) * |u₀.toFracSobolev.toLp x| ^ (q - 2) *
        (h.re.toFracSobolev.toLp x) ^ 2) volume :=
      ((integrable_weight_mul_mul hs hq u₀ h.re h.re).const_mul ((q - 1) / 2)).congr
        (.of_forall fun _ ↦ by ring)
    have hint5 : Integrable (fun x : E ↦ (1 / 2) * |u₀.toFracSobolev.toLp x| ^ (q - 2) *
        (h.im.toFracSobolev.toLp x) ^ 2) volume :=
      ((integrable_weight_mul_mul hs hq u₀ h.im h.im).const_mul (1 / 2)).congr
        (.of_forall fun _ ↦ by ring)
    refine ⟨(((hint1.sub hint2).sub hint3).sub hint4).sub hint5, ?_⟩
    have hweak := hu₀ h.re
    have hquad_re : harmonicShiftedFormCLM hs lam (u₀ + h.re) (u₀ + h.re) =
        harmonicShiftedFormCLM hs lam u₀ u₀ + 2 * harmonicShiftedFormCLM hs lam u₀ h.re +
          harmonicShiftedFormCLM hs lam h.re h.re := by
      simp only [map_add, add_apply]
      rw [harmonicShiftedFormCLM_symm hs lam h.re u₀]; ring
    have hsplit_int : ∫ x : E, ((1 / q) * ((u₀.toFracSobolev.toLp x +
          h.re.toFracSobolev.toLp x) ^ 2 + (h.im.toFracSobolev.toLp x) ^ 2) ^ (q / 2) -
          (1 / q) * |u₀.toFracSobolev.toLp x| ^ q -
          |u₀.toFracSobolev.toLp x| ^ (q - 2) * u₀.toFracSobolev.toLp x *
            h.re.toFracSobolev.toLp x -
          ((q - 1) / 2) * |u₀.toFracSobolev.toLp x| ^ (q - 2) * (h.re.toFracSobolev.toLp x) ^ 2 -
          (1 / 2) * |u₀.toFracSobolev.toLp x| ^ (q - 2) * (h.im.toFracSobolev.toLp x) ^ 2) =
        (1 / q) * (∫ x : E, ‖(ComplexHarmonicFracSobolev.ofReal u₀ + h).toLp x‖ ^ q) -
        (1 / q) * (∫ x : E, |u₀.toFracSobolev.toLp x| ^ q) -
        (∫ x : E, |u₀.toFracSobolev.toLp x| ^ (q - 2) * u₀.toFracSobolev.toLp x *
          h.re.toFracSobolev.toLp x) -
        ((q - 1) / 2) * (∫ x : E, |u₀.toFracSobolev.toLp x| ^ (q - 2) *
          (h.re.toFracSobolev.toLp x) ^ 2) -
        (1 / 2) * (∫ x : E, |u₀.toFracSobolev.toLp x| ^ (q - 2) *
          (h.im.toFracSobolev.toLp x) ^ 2) := by
      have s1 := integral_sub (((hint1.sub hint2).sub hint3).sub hint4) hint5
      have s2 := integral_sub ((hint1.sub hint2).sub hint3) hint4
      have s3 := integral_sub (hint1.sub hint2) hint3
      have s4 := integral_sub hint1 hint2
      have i1 : ∫ x : E, (1 / q) * ((u₀.toFracSobolev.toLp x + h.re.toFracSobolev.toLp x) ^ 2 +
          (h.im.toFracSobolev.toLp x) ^ 2) ^ (q / 2) =
          (1 / q) * ∫ x : E, ‖(ComplexHarmonicFracSobolev.ofReal u₀ + h).toLp x‖ ^ q := by
        rw [integral_const_mul, integral_congr_ae (hsum_ae h)]
      have i2 : ∫ x : E, (1 / q) * |u₀.toFracSobolev.toLp x| ^ q =
          (1 / q) * ∫ x : E, |u₀.toFracSobolev.toLp x| ^ q := integral_const_mul _ _
      have i4 : ∫ x : E, ((q - 1) / 2) * |u₀.toFracSobolev.toLp x| ^ (q - 2) *
          (h.re.toFracSobolev.toLp x) ^ 2 =
          ((q - 1) / 2) * ∫ x : E, |u₀.toFracSobolev.toLp x| ^ (q - 2) *
            (h.re.toFracSobolev.toLp x) ^ 2 := by
        simp_rw [mul_assoc]; exact integral_const_mul _ _
      have i5 : ∫ x : E, (1 / 2) * |u₀.toFracSobolev.toLp x| ^ (q - 2) *
          (h.im.toFracSobolev.toLp x) ^ 2 =
          (1 / 2) * ∫ x : E, |u₀.toFracSobolev.toLp x| ^ (q - 2) *
            (h.im.toFracSobolev.toLp x) ^ 2 := by
        simp_rw [mul_assoc]; exact integral_const_mul _ _
      dsimp only [Pi.sub_apply] at s1 s2 s3 s4
      rw [s1, s2, s3, s4, i1, i2, i4, i5]
    rw [hsplit_int, complexHarmonicAction_eq_shifted, complexHarmonicAction_ofReal,
      harmonicActionFunctional_def, harmonicLinearizedQuadForm_def, harmonicImagQuadForm_def,
      ComplexHarmonicFracSobolev.re_add, ComplexHarmonicFracSobolev.im_add,
      ofReal_re, ofReal_im, zero_add, hquad_re,
      harmonicShiftedFormCLM_self, harmonicShiftedFormCLM_self,
      harmonicShiftedFormCLM_self, harmonicShiftedFormCLM_apply]
    linarith
  -- Choose `δ > 0` depending on `ε`, `C`, `M_J`, and `‖J u₀‖`.
  intro ε hε
  set B_u : ℝ := (∫ x : E, |u₀.toFracSobolev.toLp x| ^ q) ^ (1 / q)
  have hBu_nn : 0 ≤ B_u :=
    Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _
  set K_fac : ℝ := C * ((4 * M_J) ^ q + B_u ^ (q - 3) * (4 * M_J) ^ (3 : ℝ)) + 1
  have hKf_pos : 0 < K_fac := by positivity
  set α_exp : ℝ := min (q - 2) 1
  have hα_pos : 0 < α_exp := lt_min (by linarith [hq.1]) one_pos
  set δ : ℝ := min 1 ((ε / K_fac) ^ (1 / α_exp))
  have hδ_pos : 0 < δ := lt_min one_pos (Real.rpow_pos_of_pos (div_pos hε hKf_pos) _)
  refine ⟨δ, hδ_pos, fun h hh ↦ ?_⟩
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
  rw [(hdiff_eq h).2, abs_neg]
  set Rfun : E → ℝ := fun x ↦
    (1 / q) * ((u₀.toFracSobolev.toLp x + h.re.toFracSobolev.toLp x) ^ 2 +
        (h.im.toFracSobolev.toLp x) ^ 2) ^ (q / 2) -
      (1 / q) * |u₀.toFracSobolev.toLp x| ^ q -
      |u₀.toFracSobolev.toLp x| ^ (q - 2) * u₀.toFracSobolev.toLp x *
        h.re.toFracSobolev.toLp x -
      ((q - 1) / 2) * |u₀.toFracSobolev.toLp x| ^ (q - 2) * (h.re.toFracSobolev.toLp x) ^ 2 -
      (1 / 2) * |u₀.toFracSobolev.toLp x| ^ (q - 2) * (h.im.toFracSobolev.toLp x) ^ 2
  have hR_int : Integrable Rfun volume := (hdiff_eq h).1
  have habs_int : |∫ x : E, Rfun x| ≤ ∫ x : E, |Rfun x| := by
    simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm Rfun
  have hsp1 : (4 * M_J * ‖h‖) ^ q = (4 * M_J) ^ q * ‖h‖ ^ (q - 2) * ‖h‖ ^ 2 := by
    rw [Real.mul_rpow (by positivity) (norm_nonneg h)]
    by_cases h0 : ‖h‖ = 0
    · simp [h0, Real.zero_rpow hq0.ne']
    · rw [mul_assoc, ← Real.rpow_natCast ‖h‖ 2,
        ← Real.rpow_add (norm_pos_iff.mpr (norm_ne_zero_iff.mp h0))]
      congr 2; push_cast; ring
  by_cases hq3 : q ≤ 3
  · have hbound : ∫ x : E, |Rfun x| ≤ C * (4 * M_J * ‖h‖) ^ q := by
      calc ∫ x : E, |Rfun x|
          ≤ ∫ x : E, C * ((h.re.toFracSobolev.toLp x) ^ 2 +
              (h.im.toFracSobolev.toLp x) ^ 2) ^ (q / 2) :=
            integral_mono hR_int.abs ((hρ_Lq h).1.const_mul C) fun x ↦ by
              simpa [Rfun, hq3] using hpt (u₀.toFracSobolev.toLp x)
                (h.re.toFracSobolev.toLp x) (h.im.toFracSobolev.toLp x)
        _ = C * ∫ x : E, ((h.re.toFracSobolev.toLp x) ^ 2 +
              (h.im.toFracSobolev.toLp x) ^ 2) ^ (q / 2) := integral_const_mul C _
        _ ≤ C * (4 * M_J * ‖h‖) ^ q := mul_le_mul_of_nonneg_left (hρ_Lq h).2 hC_pos.le
    have hpow := hnorm_pow_le (q - 2) (min_le_left _ _)
    have hCK : C * (4 * M_J) ^ q ≤ K_fac := by
      dsimp only [K_fac]
      nlinarith [show 0 ≤ C * (B_u ^ (q - 3) * (4 * M_J) ^ (3 : ℝ)) by positivity]
    calc |∫ x : E, Rfun x| ≤ C * (4 * M_J * ‖h‖) ^ q := habs_int.trans hbound
      _ = (C * (4 * M_J) ^ q) * ‖h‖ ^ (q - 2) * ‖h‖ ^ 2 := by rw [hsp1]; ring
      _ ≤ K_fac * (ε / K_fac) * ‖h‖ ^ 2 := by gcongr
      _ = ε * ‖h‖ ^ 2 := by rw [mul_div_cancel₀ _ hKf_pos.ne']
  · push Not at hq3
    set ρf : E → ℝ := fun x ↦ ((h.re.toFracSobolev.toLp x) ^ 2 +
      (h.im.toFracSobolev.toLp x) ^ 2) ^ ((1 : ℝ) / 2)
    have hρf_nn : ∀ x : E, 0 ≤ ρf x := fun _ ↦ Real.rpow_nonneg (by positivity) _
    have hρf_q : ∀ x : E, ρf x ^ q = ((h.re.toFracSobolev.toLp x) ^ 2 +
        (h.im.toFracSobolev.toLp x) ^ 2) ^ (q / 2) := fun x ↦ by
      dsimp only [ρf]; rw [← Real.rpow_mul (by positivity)]; congr 1; ring
    have hρf_3 : ∀ x : E, ρf x ^ (3 : ℝ) = ((h.re.toFracSobolev.toLp x) ^ 2 +
        (h.im.toFracSobolev.toLp x) ^ 2) ^ ((3 : ℝ) / 2) := fun x ↦ by
      dsimp only [ρf]; rw [← Real.rpow_mul (by positivity)]; congr 1; ring
    have hρf_m : AEStronglyMeasurable ρf volume :=
      ((((Lp.aestronglyMeasurable h.re.toFracSobolev.toLp).pow 2).add
        ((Lp.aestronglyMeasurable h.im.toFracSobolev.toLp).pow 2)).aemeasurable.pow_const
          ((1 : ℝ) / 2)).aestronglyMeasurable
    have hρf_int : Integrable (fun x : E ↦ ρf x ^ q) volume :=
      (hρ_Lq h).1.congr (.of_forall fun x ↦ (hρf_q x).symm)
    obtain ⟨hmix_int, hmix_hold⟩ := integrable_and_integral_rpow_mul_rpow_le hq0
      (show 0 < q - 3 by linarith) (by norm_num : (0 : ℝ) < 3) (by ring)
      (fun x ↦ abs_nonneg (u₀.toFracSobolev.toLp x)) hρf_nn
      (Lp.aestronglyMeasurable u₀.toFracSobolev.toLp).norm hρf_m
      (integrable_abs_rpow_q hq u₀) hρf_int
    have hmix_le : ∫ x : E, |u₀.toFracSobolev.toLp x| ^ (q - 3) * ρf x ^ (3 : ℝ) ≤
        B_u ^ (q - 3) * (4 * M_J * ‖h‖) ^ (3 : ℝ) := by
      have hA_eq : (∫ x : E, |u₀.toFracSobolev.toLp x| ^ q) ^ ((q - 3) / q) = B_u ^ (q - 3) := by
        dsimp only [B_u]
        rw [← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]
        congr 1; ring
      have hB_le : (∫ x : E, ρf x ^ q) ^ ((3 : ℝ) / q) ≤ (4 * M_J * ‖h‖) ^ (3 : ℝ) := by
        calc (∫ x : E, ρf x ^ q) ^ ((3 : ℝ) / q)
            ≤ ((4 * M_J * ‖h‖) ^ q) ^ ((3 : ℝ) / q) :=
              Real.rpow_le_rpow (integral_nonneg fun x ↦ Real.rpow_nonneg (hρf_nn x) _)
                (by simpa only [hρf_q] using (hρ_Lq h).2) (by positivity)
          _ = (4 * M_J * ‖h‖) ^ (3 : ℝ) := by
              rw [← Real.rpow_mul (by positivity), mul_div_cancel₀ _ hq0.ne']
      calc ∫ x : E, |u₀.toFracSobolev.toLp x| ^ (q - 3) * ρf x ^ (3 : ℝ)
          ≤ (∫ x : E, |u₀.toFracSobolev.toLp x| ^ q) ^ ((q - 3) / q) *
              (∫ x : E, ρf x ^ q) ^ ((3 : ℝ) / q) := hmix_hold
        _ ≤ B_u ^ (q - 3) * (4 * M_J * ‖h‖) ^ (3 : ℝ) := by
            rw [hA_eq]; exact mul_le_mul_of_nonneg_left hB_le (Real.rpow_nonneg hBu_nn _)
    have hbound : ∫ x : E, |Rfun x| ≤
        C * ((4 * M_J * ‖h‖) ^ q + B_u ^ (q - 3) * (4 * M_J * ‖h‖) ^ (3 : ℝ)) := by
      calc ∫ x : E, |Rfun x|
          ≤ ∫ x : E, C * (((h.re.toFracSobolev.toLp x) ^ 2 +
              (h.im.toFracSobolev.toLp x) ^ 2) ^ (q / 2) +
              |u₀.toFracSobolev.toLp x| ^ (q - 3) * ρf x ^ (3 : ℝ)) :=
            integral_mono hR_int.abs (((hρ_Lq h).1.add hmix_int).const_mul C) fun x ↦ by
              have hx := hpt (u₀.toFracSobolev.toLp x)
                (h.re.toFracSobolev.toLp x) (h.im.toFracSobolev.toLp x)
              simp only [not_le.mpr hq3, ite_false, ← hρf_3 x] at hx; exact hx
        _ = C * ((∫ x : E, ((h.re.toFracSobolev.toLp x) ^ 2 +
              (h.im.toFracSobolev.toLp x) ^ 2) ^ (q / 2)) +
              ∫ x : E, |u₀.toFracSobolev.toLp x| ^ (q - 3) * ρf x ^ (3 : ℝ)) := by
            rw [integral_const_mul, integral_add (hρ_Lq h).1 hmix_int]
        _ ≤ C * ((4 * M_J * ‖h‖) ^ q + B_u ^ (q - 3) * (4 * M_J * ‖h‖) ^ (3 : ℝ)) := by
            gcongr; exact (hρ_Lq h).2
    have hsp2 : (4 * M_J * ‖h‖) ^ (3 : ℝ) = (4 * M_J) ^ (3 : ℝ) * ‖h‖ ^ (1 : ℝ) * ‖h‖ ^ 2 := by
      rw [Real.mul_rpow (by positivity) (norm_nonneg h), Real.rpow_one,
        show ‖h‖ ^ (3 : ℝ) = ‖h‖ ^ (3 : ℕ) from Real.rpow_natCast ‖h‖ 3]
      ring
    have hp1 := hnorm_pow_le (q - 2) (min_le_left _ _)
    have hp2 := hnorm_pow_le 1 (min_le_right _ _)
    calc |∫ x : E, Rfun x|
        ≤ C * ((4 * M_J) ^ q * ‖h‖ ^ (q - 2) * ‖h‖ ^ 2 +
            B_u ^ (q - 3) * ((4 * M_J) ^ (3 : ℝ) * ‖h‖ ^ (1 : ℝ) * ‖h‖ ^ 2)) := by
          rw [← hsp1, ← hsp2]; exact habs_int.trans hbound
      _ ≤ C * ((4 * M_J) ^ q * (ε / K_fac) * ‖h‖ ^ 2 +
            B_u ^ (q - 3) * ((4 * M_J) ^ (3 : ℝ) * (ε / K_fac) * ‖h‖ ^ 2)) := by gcongr
      _ = (C * ((4 * M_J) ^ q + B_u ^ (q - 3) * (4 * M_J) ^ (3 : ℝ))) * (ε / K_fac) * ‖h‖ ^ 2 := by
          ring
      _ ≤ K_fac * (ε / K_fac) * ‖h‖ ^ 2 := by
          have hleK : C * ((4 * M_J) ^ q + B_u ^ (q - 3) * (4 * M_J) ^ (3 : ℝ)) ≤ K_fac := by
            dsimp only [K_fac]; linarith
          gcongr
      _ = ε * ‖h‖ ^ 2 := by rw [mul_div_cancel₀ _ hKf_pos.ne']

end SecondOrderExpansion

end PaperLib.RealFracSobolev
