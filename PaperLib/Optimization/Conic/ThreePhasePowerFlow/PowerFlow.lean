module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Basic.Complex.BigOperators

/-!
# Three-Phase Branch Power Flow, Loss Identities, and Operating Bounds

Domain-agnostic optimization infrastructure for unbalanced three-phase AC branch power flow,
rectangular active/reactive power flow decompositions, complex and real branch loss identities,
conductance positive-semidefiniteness loss nonnegativity, and operating bounds on `Fin 3 → ℂ` and
`Matrix (Fin 3) (Fin 3) ℝ` / `Matrix (Fin 3) (Fin 3) ℂ`.

## Main definitions

- `PaperLib.Optimization.ThreePhasePowerFlow.admittanceMatrix`: three-phase branch admittance
  matrix `Y = G + i B`.
- `PaperLib.Optimization.ThreePhasePowerFlow.branchCurrent`: three-phase branch current vector
  `Y *ᵥ (ui - uj)`.
- `PaperLib.Optimization.ThreePhasePowerFlow.branchComplexPower`: per-phase complex branch power
  `ui p * star (branchCurrent Y ui uj p)`.
- `PaperLib.Optimization.ThreePhasePowerFlow.rectActivePowerFlow`,
  `PaperLib.Optimization.ThreePhasePowerFlow.rectReactivePowerFlow`: expanded rectangular active
  and reactive power flow formulas.
- `PaperLib.Optimization.ThreePhasePowerFlow.IsVoltageBounded`,
  `PaperLib.Optimization.ThreePhasePowerFlow.IsApparentPowerBounded`: quadratic bus voltage
  magnitude and thermal apparent-power operating bounds.

## Main results

- `PaperLib.Optimization.ThreePhasePowerFlow.re_branchComplexPower_eq_rectActivePowerFlow`,
  `PaperLib.Optimization.ThreePhasePowerFlow.im_branchComplexPower_eq_rectReactivePowerFlow`:
  real and imaginary parts of complex branch power agree with the rectangular flow expressions.
- `PaperLib.Optimization.ThreePhasePowerFlow.sum_branchComplexPower_add_swap`,
  `PaperLib.Optimization.ThreePhasePowerFlow.sum_rectActivePowerFlow_add_swap`,
  `PaperLib.Optimization.ThreePhasePowerFlow.sum_rectActivePowerFlow_add_swap_nonneg`: complex
  and rectangular active power loss identities and nonnegativity under `G.PosSemidef` and `Bᵀ = B`.
- `PaperLib.Optimization.ThreePhasePowerFlow.isVoltageBounded_iff_norm`,
  `PaperLib.Optimization.ThreePhasePowerFlow.IsVoltageBounded.mono`,
  `PaperLib.Optimization.ThreePhasePowerFlow.isApparentPowerBounded_iff_sqrt`,
  `PaperLib.Optimization.ThreePhasePowerFlow.IsApparentPowerBounded.mono`,
  `PaperLib.Optimization.ThreePhasePowerFlow.isApparentPowerBounded_rect_iff_norm`: norm
  equivalences and monotonicity of voltage and apparent-power bounds (non-vacuity and sharpness
  witnesses are verified as `private` theorems).

## References

- S. H. Low, *Convex Relaxation of Optimal Power Flow: Part I: Formulations and Equivalence*,
  IEEE Trans. Control Netw. Syst. **1** (2014), 15–27, DOI `10.1109/tcns.2014.2309732`.
- J. Lavaei and S. H. Low, *Zero Duality Gap in Optimal Power Flow Problem*,
  IEEE Trans. Power Syst. **27** (2011), 92–107, DOI `10.1109/tpwrs.2011.2160974`.
- C. Coffrin, H. L. Hijazi, and P. Van Hentenryck, *The QC Relaxation: A Theoretical and
  Computational Study on Optimal Power Flow*, IEEE Trans. Power Syst. **31** (2015), 3008–3018,
  DOI `10.1109/tpwrs.2015.2463111`.
- S. P. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004,
  ISBN `978-0-521-83378-3`.
- R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2012,
  ISBN `978-0-521-54823-6`.
* Tomislav Antić, Andrew Keane, Tomislav Capuder, *Pp OPF -- Pandapower Implementation of
  Three-phase Optimal Power Flow Model*, arXiv:2211.11032 (2022) (source licensed under CC BY
  4.0).
-/

public section

open scoped Matrix

namespace PaperLib.Optimization.ThreePhasePowerFlow

/-! ### Admittance matrix, branch current, and complex branch power -/

section AdmittanceAndCurrent

/-- Three-phase branch admittance matrix `Y = G + i B` built from conductance matrix `G` and
susceptance matrix `B`. -/
@[expose]
def admittanceMatrix (G B : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun p q ↦ ⟨G p q, B p q⟩

lemma admittanceMatrix_def (G B : Matrix (Fin 3) (Fin 3) ℝ) :
    admittanceMatrix G B = Matrix.of fun p q ↦ ⟨G p q, B p q⟩ := rfl

@[simp, grind =]
lemma admittanceMatrix_apply (G B : Matrix (Fin 3) (Fin 3) ℝ) (p q : Fin 3) :
    admittanceMatrix G B p q = ⟨G p q, B p q⟩ := rfl

lemma admittanceMatrix_re (G B : Matrix (Fin 3) (Fin 3) ℝ) (p q : Fin 3) :
    (admittanceMatrix G B p q).re = G p q := rfl

lemma admittanceMatrix_im (G B : Matrix (Fin 3) (Fin 3) ℝ) (p q : Fin 3) :
    (admittanceMatrix G B p q).im = B p q := rfl

@[simp]
lemma admittanceMatrix_zero : admittanceMatrix 0 0 = 0 := by
  ext p q; rfl

@[simp]
lemma admittanceMatrix_add (G₁ G₂ B₁ B₂ : Matrix (Fin 3) (Fin 3) ℝ) :
    admittanceMatrix (G₁ + G₂) (B₁ + B₂) = admittanceMatrix G₁ B₁ + admittanceMatrix G₂ B₂ := by
  ext p q; rfl

@[simp]
lemma admittanceMatrix_neg (G B : Matrix (Fin 3) (Fin 3) ℝ) :
    admittanceMatrix (-G) (-B) = -admittanceMatrix G B := by
  ext p q; rfl

@[simp]
lemma admittanceMatrix_sub (G₁ G₂ B₁ B₂ : Matrix (Fin 3) (Fin 3) ℝ) :
    admittanceMatrix (G₁ - G₂) (B₁ - B₂) = admittanceMatrix G₁ B₁ - admittanceMatrix G₂ B₂ := by
  ext p q; rfl

/-- Transposing the three-phase admittance matrix transposes both `G` and `B`. -/
theorem admittanceMatrix_transpose (G B : Matrix (Fin 3) (Fin 3) ℝ) :
    (admittanceMatrix G B)ᵀ = admittanceMatrix Gᵀ Bᵀ := by
  ext p q; rfl

/-- Conjugate-transposing `admittanceMatrix G B` yields `admittanceMatrix Gᵀ (-Bᵀ)`. -/
theorem admittanceMatrix_conjTranspose (G B : Matrix (Fin 3) (Fin 3) ℝ) :
    (admittanceMatrix G B)ᴴ = admittanceMatrix Gᵀ (-Bᵀ) := by
  ext p q
  exact Complex.ext (by simp [Matrix.conjTranspose_apply]) (by simp [Matrix.conjTranspose_apply])

/-- `admittanceMatrix G B` is symmetric iff both `G` and `B` are symmetric. -/
theorem isSymm_admittanceMatrix_iff {G B : Matrix (Fin 3) (Fin 3) ℝ} :
    (admittanceMatrix G B).IsSymm ↔ G.IsSymm ∧ B.IsSymm := by
  constructor
  · intro h
    refine ⟨Matrix.ext fun p q ↦ ?_, Matrix.ext fun p q ↦ ?_⟩
    · have hpq := congrArg Complex.re (h.apply p q)
      simpa using hpq
    · have hpq := congrArg Complex.im (h.apply p q)
      simpa using hpq
  · rintro ⟨hG, hB⟩
    rw [Matrix.IsSymm, admittanceMatrix_transpose, hG.eq, hB.eq]

/-- Three-phase branch current vector `Y *ᵥ (ui - uj)` flowing from bus `i` (voltage `ui`) to
bus `j` (voltage `uj`) across a branch with admittance matrix `Y`. -/
@[expose]
def branchCurrent (Y : Matrix (Fin 3) (Fin 3) ℂ) (ui uj : Fin 3 → ℂ) : Fin 3 → ℂ :=
  Y *ᵥ (ui - uj)

lemma branchCurrent_def (Y : Matrix (Fin 3) (Fin 3) ℂ) (ui uj : Fin 3 → ℂ) :
    branchCurrent Y ui uj = Y *ᵥ (ui - uj) := rfl

@[simp, grind =]
lemma branchCurrent_apply (Y : Matrix (Fin 3) (Fin 3) ℂ) (ui uj : Fin 3 → ℂ) (p : Fin 3) :
    branchCurrent Y ui uj p = ∑ q : Fin 3, Y p q * (ui q - uj q) := rfl

@[simp]
lemma branchCurrent_self (Y : Matrix (Fin 3) (Fin 3) ℂ) (u : Fin 3 → ℂ) :
    branchCurrent Y u u = 0 := by
  ext p
  simp

/-- Swapping endpoints negates the three-phase branch current vector. -/
theorem branchCurrent_swap (Y : Matrix (Fin 3) (Fin 3) ℂ) (ui uj : Fin 3 → ℂ) :
    branchCurrent Y uj ui = -branchCurrent Y ui uj := by
  rw [branchCurrent_def, branchCurrent_def, ← Matrix.mulVec_neg, neg_sub]

@[simp]
lemma branchCurrent_zero_left (ui uj : Fin 3 → ℂ) :
    branchCurrent 0 ui uj = 0 := by
  ext p
  simp

/-- Additivity of branch currents with respect to the admittance matrix. -/
theorem branchCurrent_add_left (Y₁ Y₂ : Matrix (Fin 3) (Fin 3) ℂ) (ui uj : Fin 3 → ℂ) :
    branchCurrent (Y₁ + Y₂) ui uj = branchCurrent Y₁ ui uj + branchCurrent Y₂ ui uj := by
  ext p
  simp [add_mul, Finset.sum_add_distrib]

/-- Telescoping of branch currents along an intermediate bus voltage `uk`. -/
theorem branchCurrent_add_cancel (Y : Matrix (Fin 3) (Fin 3) ℂ) (ui uk uj : Fin 3 → ℂ) :
    branchCurrent Y ui uk + branchCurrent Y uk uj = branchCurrent Y ui uj := by
  rw [branchCurrent_def, branchCurrent_def, branchCurrent_def, ← Matrix.mulVec_add,
    sub_add_sub_cancel]

/-- Per-phase complex power `ui p * star (branchCurrent Y ui uj p)` flowing from bus `i` to
bus `j` at phase `p`. -/
@[expose]
def branchComplexPower (Y : Matrix (Fin 3) (Fin 3) ℂ) (ui uj : Fin 3 → ℂ) (p : Fin 3) : ℂ :=
  ui p * star (branchCurrent Y ui uj p)

lemma branchComplexPower_def (Y : Matrix (Fin 3) (Fin 3) ℂ) (ui uj : Fin 3 → ℂ) (p : Fin 3) :
    branchComplexPower Y ui uj p = ui p * star (branchCurrent Y ui uj p) := rfl

@[simp]
lemma branchComplexPower_self (Y : Matrix (Fin 3) (Fin 3) ℂ) (u : Fin 3 → ℂ) (p : Fin 3) :
    branchComplexPower Y u u p = 0 := by
  simp [branchComplexPower_def]

@[simp]
lemma branchComplexPower_zero_left (ui uj : Fin 3 → ℂ) (p : Fin 3) :
    branchComplexPower 0 ui uj p = 0 := by
  simp [branchComplexPower_def]

/-- Phasewise sum of opposite-direction complex branch powers equals the voltage drop multiplied by
the conjugated branch current. -/
theorem branchComplexPower_add_swap (Y : Matrix (Fin 3) (Fin 3) ℂ) (ui uj : Fin 3 → ℂ)
    (p : Fin 3) :
    branchComplexPower Y ui uj p + branchComplexPower Y uj ui p =
      (ui p - uj p) * star (branchCurrent Y ui uj p) := by
  rw [branchComplexPower_def, branchComplexPower_def, branchCurrent_swap, Pi.neg_apply,
    star_neg, mul_neg, sub_mul]
  ring

end AdmittanceAndCurrent

/-! ### Rectangular three-phase active and reactive power flows -/

section RectangularPowerFlow

/-- Expanded rectangular active power flow from bus `i` to bus `j` at phase `p`. -/
@[expose]
def rectActivePowerFlow (G B : Matrix (Fin 3) (Fin 3) ℝ) (ui uj : Fin 3 → ℂ) (p : Fin 3) : ℝ :=
  (∑ q : Fin 3, ((ui p).re * (ui q).re + (ui p).im * (ui q).im) * G p q) +
      (∑ q : Fin 3, ((ui p).im * (ui q).re - (ui p).re * (ui q).im) * B p q) -
    (∑ q : Fin 3, ((ui p).re * (uj q).re + (ui p).im * (uj q).im) * G p q) -
  (∑ q : Fin 3, ((ui p).im * (uj q).re - (ui p).re * (uj q).im) * B p q)

/-- Expanded rectangular reactive power flow from bus `i` to bus `j` at phase `p`. -/
@[expose]
def rectReactivePowerFlow (G B : Matrix (Fin 3) (Fin 3) ℝ) (ui uj : Fin 3 → ℂ) (p : Fin 3) : ℝ :=
  -(∑ q : Fin 3, ((ui p).re * (ui q).re + (ui p).im * (ui q).im) * B p q) +
      (∑ q : Fin 3, ((ui p).im * (ui q).re - (ui p).re * (ui q).im) * G p q) +
    (∑ q : Fin 3, ((ui p).re * (uj q).re + (ui p).im * (uj q).im) * B p q) -
  (∑ q : Fin 3, ((ui p).im * (uj q).re - (ui p).re * (uj q).im) * G p q)

lemma rectActivePowerFlow_def (G B : Matrix (Fin 3) (Fin 3) ℝ) (ui uj : Fin 3 → ℂ) (p : Fin 3) :
    rectActivePowerFlow G B ui uj p =
      (∑ q : Fin 3, ((ui p).re * (ui q).re + (ui p).im * (ui q).im) * G p q) +
          (∑ q : Fin 3, ((ui p).im * (ui q).re - (ui p).re * (ui q).im) * B p q) -
        (∑ q : Fin 3, ((ui p).re * (uj q).re + (ui p).im * (uj q).im) * G p q) -
      (∑ q : Fin 3, ((ui p).im * (uj q).re - (ui p).re * (uj q).im) * B p q) := rfl

lemma rectReactivePowerFlow_def (G B : Matrix (Fin 3) (Fin 3) ℝ) (ui uj : Fin 3 → ℂ)
    (p : Fin 3) :
    rectReactivePowerFlow G B ui uj p =
      -(∑ q : Fin 3, ((ui p).re * (ui q).re + (ui p).im * (ui q).im) * B p q) +
          (∑ q : Fin 3, ((ui p).im * (ui q).re - (ui p).re * (ui q).im) * G p q) +
        (∑ q : Fin 3, ((ui p).re * (uj q).re + (ui p).im * (uj q).im) * B p q) -
      (∑ q : Fin 3, ((ui p).im * (uj q).re - (ui p).re * (uj q).im) * G p q) := rfl

private lemma branchComplexPower_admittanceMatrix_eq_sum (G B : Matrix (Fin 3) (Fin 3) ℝ)
    (ui uj : Fin 3 → ℂ) (p : Fin 3) :
    branchComplexPower (admittanceMatrix G B) ui uj p =
      ∑ q : Fin 3, ui p * star (⟨G p q, B p q⟩ * (ui q - uj q)) := by
  rw [branchComplexPower_def, branchCurrent_apply, star_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [admittanceMatrix_apply]

/-- The real part of the complex three-phase branch power
`branchComplexPower (admittanceMatrix G B)` equals the expanded rectangular active power flow
`rectActivePowerFlow G B`. -/
theorem re_branchComplexPower_eq_rectActivePowerFlow (G B : Matrix (Fin 3) (Fin 3) ℝ)
    (ui uj : Fin 3 → ℂ) (p : Fin 3) :
    (branchComplexPower (admittanceMatrix G B) ui uj p).re =
      rectActivePowerFlow G B ui uj p := by
  rw [branchComplexPower_admittanceMatrix_eq_sum, Complex.re_sum, rectActivePowerFlow_def]
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
    Complex.mul_im, Complex.sub_re, Complex.sub_im]
  ring

/-- The imaginary part of the complex three-phase branch power
`branchComplexPower (admittanceMatrix G B)` equals the expanded rectangular reactive power flow
`rectReactivePowerFlow G B`. -/
theorem im_branchComplexPower_eq_rectReactivePowerFlow (G B : Matrix (Fin 3) (Fin 3) ℝ)
    (ui uj : Fin 3 → ℂ) (p : Fin 3) :
    (branchComplexPower (admittanceMatrix G B) ui uj p).im =
      rectReactivePowerFlow G B ui uj p := by
  rw [branchComplexPower_admittanceMatrix_eq_sum, Complex.im_sum, rectReactivePowerFlow_def]
  simp only [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  simp only [Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
    Complex.mul_re, Complex.sub_re, Complex.sub_im]
  ring

@[simp]
lemma rectActivePowerFlow_self (G B : Matrix (Fin 3) (Fin 3) ℝ) (u : Fin 3 → ℂ) (p : Fin 3) :
    rectActivePowerFlow G B u u p = 0 := by
  rw [← re_branchComplexPower_eq_rectActivePowerFlow, branchComplexPower_self, Complex.zero_re]

@[simp]
lemma rectReactivePowerFlow_self (G B : Matrix (Fin 3) (Fin 3) ℝ) (u : Fin 3 → ℂ) (p : Fin 3) :
    rectReactivePowerFlow G B u u p = 0 := by
  rw [← im_branchComplexPower_eq_rectReactivePowerFlow, branchComplexPower_self, Complex.zero_im]

end RectangularPowerFlow

/-! ### Branch complex and active power loss identities -/

section BranchLoss

/-- Total three-phase complex power loss on a branch `(i, j)` equals the inner product of
voltage drops `ui - uj` with conjugated branch currents. -/
theorem sum_branchComplexPower_add_swap (Y : Matrix (Fin 3) (Fin 3) ℂ) (ui uj : Fin 3 → ℂ) :
    ∑ p : Fin 3, (branchComplexPower Y ui uj p + branchComplexPower Y uj ui p) =
      ∑ p : Fin 3, (ui p - uj p) * star (branchCurrent Y ui uj p) :=
  Finset.sum_congr rfl fun p _ ↦ branchComplexPower_add_swap Y ui uj p

/-- Total three-phase active power loss across a branch with symmetric susceptance `Bᵀ = B` equals
the sum of the conductance quadratic forms on the real and imaginary parts of `ui - uj`. -/
theorem sum_rectActivePowerFlow_add_swap (G : Matrix (Fin 3) (Fin 3) ℝ)
    {B : Matrix (Fin 3) (Fin 3) ℝ} (hB : Bᵀ = B) (ui uj : Fin 3 → ℂ) :
    ∑ p : Fin 3, (rectActivePowerFlow G B ui uj p + rectActivePowerFlow G B uj ui p) =
      (fun p ↦ (ui p - uj p).re) ⬝ᵥ (G *ᵥ (fun p ↦ (ui p - uj p).re)) +
        (fun p ↦ (ui p - uj p).im) ⬝ᵥ (G *ᵥ (fun p ↦ (ui p - uj p).im)) := by
  have hre :
      ∑ p : Fin 3, (rectActivePowerFlow G B ui uj p + rectActivePowerFlow G B uj ui p) =
        (∑ p : Fin 3,
          ((ui p - uj p) * star (branchCurrent (admittanceMatrix G B) ui uj p))).re := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← re_branchComplexPower_eq_rectActivePowerFlow,
      ← re_branchComplexPower_eq_rectActivePowerFlow, ← Complex.add_re,
      branchComplexPower_add_swap]
  rw [hre]
  have hterm :
      (∑ p : Fin 3, ((ui p - uj p) * star (branchCurrent (admittanceMatrix G B) ui uj p))).re =
        ∑ p : Fin 3, ∑ q : Fin 3,
          (((ui p - uj p).re * (ui q - uj q).re + (ui p - uj p).im * (ui q - uj q).im) * G p q +
            ((ui p - uj p).im * (ui q - uj q).re - (ui p - uj p).re * (ui q - uj q).im) *
              B p q) := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [branchCurrent_apply, star_sum, Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [admittanceMatrix_apply]
    simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
      Complex.mul_im]
    ring
  have hBsym :
      ∑ p : Fin 3, ∑ q : Fin 3,
        ((ui p - uj p).im * (ui q - uj q).re - (ui p - uj p).re * (ui q - uj q).im) * B p q =
        0 := by
    have hsplit :
        ∑ p : Fin 3, ∑ q : Fin 3,
          ((ui p - uj p).im * (ui q - uj q).re - (ui p - uj p).re * (ui q - uj q).im) * B p q =
          (∑ p : Fin 3, ∑ q : Fin 3, (ui p - uj p).im * (ui q - uj q).re * B p q) -
            (∑ p : Fin 3, ∑ q : Fin 3, (ui p - uj p).re * (ui q - uj q).im * B p q) := by
      simp only [← Finset.sum_sub_distrib, sub_mul]
    rw [hsplit, sub_eq_zero]
    nth_rw 2 [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    have hBpq : B q p = B p q := congrFun (congrFun hB p) q
    rw [hBpq]
    ring
  rw [hterm]
  simp only [Finset.sum_add_distrib, hBsym, add_zero]
  have hdot :
      (fun p ↦ (ui p - uj p).re) ⬝ᵥ (G *ᵥ (fun p ↦ (ui p - uj p).re)) +
          (fun p ↦ (ui p - uj p).im) ⬝ᵥ (G *ᵥ (fun p ↦ (ui p - uj p).im)) =
        ∑ p : Fin 3, ∑ q : Fin 3,
          ((ui p - uj p).re * (ui q - uj q).re + (ui p - uj p).im * (ui q - uj q).im) * G p q := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    ring
  exact hdot.symm

/-- When `G` is positive semidefinite and `B` is symmetric (`Bᵀ = B`), the total three-phase active
power loss across a branch is nonnegative. -/
theorem sum_rectActivePowerFlow_add_swap_nonneg {G B : Matrix (Fin 3) (Fin 3) ℝ}
    (hG : G.PosSemidef) (hB : Bᵀ = B) (ui uj : Fin 3 → ℂ) :
    0 ≤ ∑ p : Fin 3, (rectActivePowerFlow G B ui uj p + rectActivePowerFlow G B uj ui p) := by
  rw [sum_rectActivePowerFlow_add_swap G hB ui uj]
  have hre := hG.dotProduct_mulVec_nonneg (fun p ↦ (ui p - uj p).re)
  have him := hG.dotProduct_mulVec_nonneg (fun p ↦ (ui p - uj p).im)
  simp only [star_trivial] at hre him
  exact add_nonneg hre him

end BranchLoss

/-! ### Operating bounds on three-phase bus voltages and branch apparent power -/

section OperatingBounds

/-- Three-phase bus voltage magnitude bounds `uMin ^ 2 ≤ (u p).re ^ 2 + (u p).im ^ 2 ≤ uMax ^ 2`
across all three phases `p : Fin 3`. -/
@[expose]
def IsVoltageBounded (uMin uMax : ℝ) (u : Fin 3 → ℂ) : Prop :=
  ∀ p : Fin 3, uMin ^ 2 ≤ (u p).re ^ 2 + (u p).im ^ 2 ∧
    (u p).re ^ 2 + (u p).im ^ 2 ≤ uMax ^ 2

lemma isVoltageBounded_def (uMin uMax : ℝ) (u : Fin 3 → ℂ) :
    IsVoltageBounded uMin uMax u =
      (∀ p : Fin 3, uMin ^ 2 ≤ (u p).re ^ 2 + (u p).im ^ 2 ∧
        (u p).re ^ 2 + (u p).im ^ 2 ≤ uMax ^ 2) := rfl

@[grind =]
lemma isVoltageBounded_iff (uMin uMax : ℝ) (u : Fin 3 → ℂ) :
    IsVoltageBounded uMin uMax u ↔
      ∀ p : Fin 3, uMin ^ 2 ≤ (u p).re ^ 2 + (u p).im ^ 2 ∧
        (u p).re ^ 2 + (u p).im ^ 2 ≤ uMax ^ 2 := Iff.rfl

/-- For nonnegative bounds `0 ≤ uMin` and `0 ≤ uMax`, `IsVoltageBounded uMin uMax u` is
equivalent to per-phase norm bounds `uMin ≤ ‖u p‖ ∧ ‖u p‖ ≤ uMax`. -/
theorem isVoltageBounded_iff_norm {uMin uMax : ℝ} (huMin : 0 ≤ uMin) (huMax : 0 ≤ uMax)
    (u : Fin 3 → ℂ) :
    IsVoltageBounded uMin uMax u ↔ ∀ p : Fin 3, uMin ≤ ‖u p‖ ∧ ‖u p‖ ≤ uMax := by
  rw [isVoltageBounded_iff]
  refine forall_congr' fun p ↦ ?_
  have hnorm : ‖u p‖ ^ 2 = (u p).re ^ 2 + (u p).im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
  rw [← hnorm, sq_le_sq₀ huMin (norm_nonneg _), sq_le_sq₀ (norm_nonneg _) huMax]

/-- Monotonicity of `IsVoltageBounded` under relaxing nonnegative lower and upper voltage limits. -/
theorem IsVoltageBounded.mono {uMin uMin' uMax uMax' : ℝ} {u : Fin 3 → ℂ}
    (hu : IsVoltageBounded uMin uMax u) (hMin0 : 0 ≤ uMin') (hMin : uMin' ≤ uMin)
    (hMax0 : 0 ≤ uMax) (hMax : uMax ≤ uMax') :
    IsVoltageBounded uMin' uMax' u := by
  have huMin' : uMin' ^ 2 ≤ uMin ^ 2 :=
    (sq_le_sq₀ hMin0 (le_trans hMin0 hMin)).mpr hMin
  have huMax' : uMax ^ 2 ≤ uMax' ^ 2 :=
    (sq_le_sq₀ hMax0 (le_trans hMax0 hMax)).mpr hMax
  intro p
  obtain ⟨hlo, hhi⟩ := (isVoltageBounded_iff uMin uMax u).mp hu p
  exact ⟨le_trans huMin' hlo, le_trans hhi huMax'⟩

/-- Thermal apparent-power bound `pFlow ^ 2 + qFlow ^ 2 ≤ sMax ^ 2` for active flow `pFlow`,
reactive flow `qFlow`, and rating `sMax`. -/
@[expose]
def IsApparentPowerBounded (sMax pFlow qFlow : ℝ) : Prop :=
  pFlow ^ 2 + qFlow ^ 2 ≤ sMax ^ 2

lemma isApparentPowerBounded_def (sMax pFlow qFlow : ℝ) :
    IsApparentPowerBounded sMax pFlow qFlow = (pFlow ^ 2 + qFlow ^ 2 ≤ sMax ^ 2) := rfl

@[grind =]
lemma isApparentPowerBounded_iff (sMax pFlow qFlow : ℝ) :
    IsApparentPowerBounded sMax pFlow qFlow ↔ pFlow ^ 2 + qFlow ^ 2 ≤ sMax ^ 2 := Iff.rfl

/-- For nonnegative apparent-power rating `0 ≤ sMax`, `IsApparentPowerBounded sMax pFlow qFlow` is
equivalent to `√(pFlow ^ 2 + qFlow ^ 2) ≤ sMax`. -/
theorem isApparentPowerBounded_iff_sqrt {sMax : ℝ} (hsMax : 0 ≤ sMax) (pFlow qFlow : ℝ) :
    IsApparentPowerBounded sMax pFlow qFlow ↔ √(pFlow ^ 2 + qFlow ^ 2) ≤ sMax := by
  rw [isApparentPowerBounded_iff, Real.sqrt_le_iff]
  exact ⟨fun h ↦ ⟨hsMax, h⟩, fun h ↦ h.2⟩

/-- Monotonicity of `IsApparentPowerBounded` with respect to nonnegative thermal ratings. -/
theorem IsApparentPowerBounded.mono {sMax sMax' pFlow qFlow : ℝ}
    (hs : IsApparentPowerBounded sMax pFlow qFlow) (hs0 : 0 ≤ sMax) (hsle : sMax ≤ sMax') :
    IsApparentPowerBounded sMax' pFlow qFlow := by
  have hsq : sMax ^ 2 ≤ sMax' ^ 2 :=
    (sq_le_sq₀ hs0 (le_trans hs0 hsle)).mpr hsle
  exact le_trans ((isApparentPowerBounded_iff sMax pFlow qFlow).mp hs) hsq

/-- For nonnegative rating `0 ≤ sMax`, the rectangular apparent-power bound on
`(rectActivePowerFlow G B ui uj p, rectReactivePowerFlow G B ui uj p)` is equivalent to the
complex apparent-power norm bound `‖branchComplexPower (admittanceMatrix G B) ui uj p‖ ≤ sMax`. -/
theorem isApparentPowerBounded_rect_iff_norm {sMax : ℝ} (hsMax : 0 ≤ sMax)
    (G B : Matrix (Fin 3) (Fin 3) ℝ) (ui uj : Fin 3 → ℂ) (p : Fin 3) :
    IsApparentPowerBounded sMax (rectActivePowerFlow G B ui uj p)
      (rectReactivePowerFlow G B ui uj p) ↔
      ‖branchComplexPower (admittanceMatrix G B) ui uj p‖ ≤ sMax := by
  rw [← re_branchComplexPower_eq_rectActivePowerFlow,
    ← im_branchComplexPower_eq_rectReactivePowerFlow, isApparentPowerBounded_iff_sqrt hsMax,
    ← Complex.norm_eq_sqrt_sq_add_sq]

end OperatingBounds

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Non-vacuity witness: with `G = 1` (positive semidefinite), symmetric `B`, and distinct
three-phase voltages `ui p = ⟨1, p⟩`, `uj = 0`, the branch active power loss is strictly positive
and `IsVoltageBounded 1 3 ui` holds. -/
private theorem branchLoss_nonneg_witness :
    let G : Matrix (Fin 3) (Fin 3) ℝ := 1
    let B : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun p q ↦ if p = q then (-2 : ℝ) else 1
    let ui : Fin 3 → ℂ := fun p ↦ ⟨1, (p : ℝ)⟩
    let uj : Fin 3 → ℂ := 0
    G.PosSemidef ∧ Bᵀ = B ∧ IsVoltageBounded 1 3 ui ∧
      0 < ∑ p : Fin 3, (rectActivePowerFlow G B ui uj p + rectActivePowerFlow G B uj ui p) := by
  intro G B ui uj
  refine ⟨Matrix.PosSemidef.one, ?_, ?_, ?_⟩
  · ext p q
    simp [B, eq_comm]
  · rw [isVoltageBounded_iff]
    intro p
    fin_cases p <;> norm_num [ui]
  · have hB : Bᵀ = B := by ext p q; simp [B, eq_comm]
    rw [sum_rectActivePowerFlow_add_swap G hB ui uj]
    simp only [G, ui, uj, dotProduct, Matrix.mulVec, Fin.sum_univ_three, Pi.zero_apply,
      sub_zero, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, Fin.isValue]
    norm_num

/-- Sharpness witness for `Bᵀ = B`: when `G = 0` and `B` is asymmetric, the three-phase active loss
sum can be strictly negative (`-1`), breaking both `sum_rectActivePowerFlow_add_swap` and
`sum_rectActivePowerFlow_add_swap_nonneg`. -/
private theorem sum_rectActivePowerFlow_add_swap_asymmetric_B_witness :
    let G : Matrix (Fin 3) (Fin 3) ℝ := 0
    let B : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun p q ↦ if p = 0 ∧ q = 1 then 1 else 0
    let ui : Fin 3 → ℂ := fun p ↦ if p = 0 then Complex.I else 0
    let uj : Fin 3 → ℂ := fun p ↦ if p = 1 then 1 else 0
    G.PosSemidef ∧ Bᵀ ≠ B ∧
      ∑ p : Fin 3, (rectActivePowerFlow G B ui uj p + rectActivePowerFlow G B uj ui p) = -1 := by
  intro G B ui uj
  refine ⟨Matrix.PosSemidef.zero, ?_, ?_⟩
  · intro h
    have h01 := congrFun (congrFun h 1) 0
    simp [B] at h01
  · simp [rectActivePowerFlow_def, G, B, ui, uj, Fin.sum_univ_three]

/-- Sharpness witness for `G.PosSemidef`: when `G = -1` and `B = 0`, the three-phase active loss
sum can be strictly negative (`-3`). -/
private theorem sum_rectActivePowerFlow_add_swap_neg_G_witness :
    let G : Matrix (Fin 3) (Fin 3) ℝ := -1
    let B : Matrix (Fin 3) (Fin 3) ℝ := 0
    let ui : Fin 3 → ℂ := fun _ ↦ 1
    let uj : Fin 3 → ℂ := 0
    ¬ G.PosSemidef ∧ Bᵀ = B ∧
      ∑ p : Fin 3, (rectActivePowerFlow G B ui uj p + rectActivePowerFlow G B uj ui p) = -3 := by
  intro G B ui uj
  refine ⟨?_, Matrix.transpose_zero, ?_⟩
  · intro hG
    have h00 := hG.diag_nonneg (i := (0 : Fin 3))
    norm_num [G] at h00
  · simp only [rectActivePowerFlow_def, G, B, ui, uj, Fin.sum_univ_three, Matrix.zero_apply,
      mul_zero, Finset.sum_const_zero, add_zero, sub_zero, Pi.zero_apply, Complex.zero_re,
      Complex.zero_im, Complex.one_re, Complex.one_im, mul_one, one_mul, Matrix.neg_apply,
      Matrix.one_apply, ↓reduceIte, Fin.isValue, Fin.reduceEq]
    norm_num

/-- Sharpness witness for `0 ≤ uMin` in `isVoltageBounded_iff_norm`: with `uMin = -2`, `u = 0`
satisfies `∀ p, uMin ≤ ‖u p‖ ∧ ‖u p‖ ≤ 1`, yet fails `IsVoltageBounded (-2) 1 u`. -/
private theorem isVoltageBounded_neg_uMin_witness :
    let u : Fin 3 → ℂ := 0
    (∀ p : Fin 3, (-2 : ℝ) ≤ ‖u p‖ ∧ ‖u p‖ ≤ 1) ∧ ¬ IsVoltageBounded (-2) 1 u := by
  intro u
  refine ⟨fun _ ↦ by norm_num [u], fun h ↦ ?_⟩
  have h0 := ((isVoltageBounded_iff (-2) 1 u).mp h 0).1
  norm_num [u] at h0

/-- Sharpness witness for `0 ≤ sMax` in `isApparentPowerBounded_iff_sqrt`: with `sMax = -1`,
`IsApparentPowerBounded (-1) 0 0` holds whereas `√(0 ^ 2 + 0 ^ 2) ≤ -1` fails. -/
private theorem isApparentPowerBounded_neg_sMax_witness :
    IsApparentPowerBounded (-1) 0 0 ∧ ¬ (√((0 : ℝ) ^ 2 + (0 : ℝ) ^ 2) ≤ -1) := by
  rw [isApparentPowerBounded_iff]
  constructor <;> norm_num

end Witnesses

end PaperLib.Optimization.ThreePhasePowerFlow
