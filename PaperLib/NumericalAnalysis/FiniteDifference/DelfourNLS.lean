module

public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Poisson
public import TauCeti.Analysis.Matrix.Cayley

/-!
# Conservative Crank–Nicolson Finite-Difference Scheme for the 1D Cubic NLS

Invariant-preserving 1D Crank–Nicolson finite-difference discretization of Delfour, Fortin, and
Payre (1981) for the focusing cubic nonlinear Schrödinger equation with arbitrary real potential
`V : ℝ → ℝ`: whole-line (`ℤ`) operators and invariants, multiplier identities, summation by parts,
sharp `ℓ²(ℤ)` mass and energy conservation, homogeneous Dirichlet (`Fin K`) matrix formulation,
Hermitian-shift invertibility, Cayley unitarity and norm preservation, Picard fixed-point
equivalence, zero-extension stencil equivalence, finite-domain conservation, and witnesses.

## Main declarations
* `NumericalAnalysis.delfourDiscreteLaplacian`, `NumericalAnalysis.ofReal_sq_eq_ofReal_abs_sq`,
  `NumericalAnalysis.delfourDiscreteGrad`, `NumericalAnalysis.IsDelfourNLSStep`,
  `NumericalAnalysis.IsDelfourNLSSolution`, `NumericalAnalysis.delfourMass`,
  `NumericalAnalysis.delfourKineticEnergy`, `NumericalAnalysis.delfourPotentialEnergy`,
  `NumericalAnalysis.delfourQuarticEnergy`, `NumericalAnalysis.delfourEnergy`.
* `NumericalAnalysis.im_delfourTimeDiff_mul_conj_add`, `NumericalAnalysis.delfourMassFlux`,
  `NumericalAnalysis.im_delfourPotNonlin_mul_conj_add`,
  `NumericalAnalysis.im_delfourDiscreteLaplacian_mul_conj`,
  `NumericalAnalysis.tsum_im_delfourDiscreteLaplacian_mul_conj_add`,
  `NumericalAnalysis.re_delfourTimeDiff_mul_conj_sub`,
  `NumericalAnalysis.re_delfourPotNonlin_mul_conj_sub`,
  `NumericalAnalysis.summable_norm_pow_four_of_summable_sq`,
  `NumericalAnalysis.summable_norm_delfourDiscreteGrad_sq`,
  `NumericalAnalysis.tsum_re_delfourDiscreteLaplacian_mul_conj_sub`.
* `NumericalAnalysis.tsum_norm_sq_eq_of_isDelfourNLSStep`, `NumericalAnalysis.delfourMass_step_eq`,
  `NumericalAnalysis.delfourMass_conserved`, `NumericalAnalysis.delfourEnergy_step_eq`,
  `NumericalAnalysis.delfourEnergy_conserved`, `NumericalAnalysis.delfourEnergy_step_eq_of_bdd`,
  `NumericalAnalysis.delfourEnergy_conserved_of_bdd`.
* `NumericalAnalysis.delfourDirichletLaplacian`, `NumericalAnalysis.delfourLinearLhs`,
  `NumericalAnalysis.delfourLinearRhs`, `NumericalAnalysis.delfourCubicNonlinearity`,
  `NumericalAnalysis.isUnit_I_div_smul_one_add_of_isHermitian`,
  `NumericalAnalysis.I_div_smul_one_add_inv_mul_sub_eq_cayley`,
  `NumericalAnalysis.I_div_smul_one_add_inv_mul_sub_mem_unitaryGroup`,
  `NumericalAnalysis.isUnit_delfourLinearLhs`, `NumericalAnalysis.delfourPicardStep`,
  `NumericalAnalysis.delfourPicardStep_fixedPoint_iff`, `NumericalAnalysis.zeroExtendDirichlet`,
  `NumericalAnalysis.sum_norm_sq_delfourLinearPropagator`, `NumericalAnalysis.delfourFiniteMass`,
  `NumericalAnalysis.delfourMatrixEq_iff_stencil`, `NumericalAnalysis.delfourFiniteEnergy`,
  `NumericalAnalysis.delfourFiniteMass_eq_of_matrixEq`,
  `NumericalAnalysis.delfourFiniteEnergy_eq_of_matrixEq`.
-/

@[expose] public section

open scoped ComplexConjugate Matrix

namespace NumericalAnalysis

/-! ### 1. Whole-Line (`ℤ`) Operators, Scheme Predicates, and Discrete Invariants -/

/-- Centered second-order discrete Laplacian `(u (m + 1) - 2 * u m + u (m - 1)) / (dx ^ 2 : ℂ)`. -/
noncomputable def delfourDiscreteLaplacian (dx : ℝ) (u : ℤ → ℂ) (m : ℤ) : ℂ :=
  (u (m + 1) - 2 * u m + u (m - 1)) / (dx ^ 2 : ℂ)

theorem delfourDiscreteLaplacian_def (dx : ℝ) (u : ℤ → ℂ) :
    delfourDiscreteLaplacian dx u = fun m ↦ (u (m + 1) - 2 * u m + u (m - 1)) / (dx ^ 2 : ℂ) := rfl

@[simp, grind =] theorem delfourDiscreteLaplacian_apply (dx : ℝ) (u : ℤ → ℂ) (m : ℤ) :
    delfourDiscreteLaplacian dx u m = (u (m + 1) - 2 * u m + u (m - 1)) / (dx ^ 2 : ℂ) := rfl

/-- For every real mesh step `dx`, `(dx ^ 2 : ℂ)` coincides with `((|dx| ^ 2 : ℝ) : ℂ)`. -/
theorem ofReal_sq_eq_ofReal_abs_sq (dx : ℝ) : (dx ^ 2 : ℂ) = ((|dx| ^ 2 : ℝ) : ℂ) := by
  rw [sq_abs, Complex.ofReal_pow]

/-- Equivalence of `delfourDiscreteLaplacian` with division by `|dx| ^ 2`. -/
theorem delfourDiscreteLaplacian_eq_div_abs_sq (dx : ℝ) (u : ℤ → ℂ) (m : ℤ) :
    delfourDiscreteLaplacian dx u m =
      (u (m + 1) - 2 * u m + u (m - 1)) / ((|dx| ^ 2 : ℝ) : ℂ) := by
  rw [delfourDiscreteLaplacian_apply, ofReal_sq_eq_ofReal_abs_sq]

/-- Forward discrete spatial gradient `(u (m + 1) - u m) / (dx : ℂ)` on `u : ℤ → ℂ`. -/
noncomputable def delfourDiscreteGrad (dx : ℝ) (u : ℤ → ℂ) (m : ℤ) : ℂ :=
  (u (m + 1) - u m) / (dx : ℂ)

theorem delfourDiscreteGrad_def (dx : ℝ) (u : ℤ → ℂ) :
    delfourDiscreteGrad dx u = fun m ↦ (u (m + 1) - u m) / (dx : ℂ) := rfl

@[simp, grind =] theorem delfourDiscreteGrad_apply (dx : ℝ) (u : ℤ → ℂ) (m : ℤ) :
    delfourDiscreteGrad dx u m = (u (m + 1) - u m) / (dx : ℂ) := rfl

/-- Single-step Crank–Nicolson / Delfour–Fortin–Payre relation on `ℤ` with potential `V : ℝ → ℝ`. -/
def IsDelfourNLSStep (V : ℝ → ℝ) (dt dx : ℝ) (u v : ℤ → ℂ) : Prop :=
  ∀ m : ℤ, Complex.I * ((v m - u m) / (dt : ℂ)) =
    -(1 / 4 : ℂ) * (delfourDiscreteLaplacian dx v m + delfourDiscreteLaplacian dx u m) +
    (((V ((m : ℝ) * dx) : ℝ) : ℂ) - (((‖v m‖ ^ 2 + ‖u m‖ ^ 2) / 2 : ℝ) : ℂ)) * ((v m + u m) / 2)

theorem isDelfourNLSStep_def (V : ℝ → ℝ) (dt dx : ℝ) (u v : ℤ → ℂ) :
    IsDelfourNLSStep V dt dx u v = ∀ m : ℤ, Complex.I * ((v m - u m) / (dt : ℂ)) =
      -(1 / 4 : ℂ) * (delfourDiscreteLaplacian dx v m + delfourDiscreteLaplacian dx u m) +
      (((V ((m : ℝ) * dx) : ℝ) : ℂ) - (((‖v m‖ ^ 2 + ‖u m‖ ^ 2) / 2 : ℝ) : ℂ)) *
        ((v m + u m) / 2) := rfl

@[simp, grind =] theorem isDelfourNLSStep_iff (V : ℝ → ℝ) (dt dx : ℝ) (u v : ℤ → ℂ) :
    IsDelfourNLSStep V dt dx u v ↔ ∀ m : ℤ, Complex.I * ((v m - u m) / (dt : ℂ)) =
      -(1 / 4 : ℂ) * (delfourDiscreteLaplacian dx v m + delfourDiscreteLaplacian dx u m) +
      (((V ((m : ℝ) * dx) : ℝ) : ℂ) - (((‖v m‖ ^ 2 + ‖u m‖ ^ 2) / 2 : ℝ) : ℂ)) *
        ((v m + u m) / 2) := Iff.rfl

/-- The identically zero profile satisfies `IsDelfourNLSStep`. -/
theorem isDelfourNLSStep_zero (V : ℝ → ℝ) (dt dx : ℝ) : IsDelfourNLSStep V dt dx 0 0 := by simp

/-- Multi-step trajectory predicate for the Delfour–Fortin–Payre Crank–Nicolson scheme on `ℤ`. -/
def IsDelfourNLSSolution (V : ℝ → ℝ) (dt dx : ℝ) (u : ℕ → ℤ → ℂ) : Prop :=
  ∀ n : ℕ, IsDelfourNLSStep V dt dx (u n) (u (n + 1))

theorem isDelfourNLSSolution_def (V : ℝ → ℝ) (dt dx : ℝ) (u : ℕ → ℤ → ℂ) :
    IsDelfourNLSSolution V dt dx u = ∀ n : ℕ, IsDelfourNLSStep V dt dx (u n) (u (n + 1)) := rfl

@[simp, grind =] theorem isDelfourNLSSolution_iff (V : ℝ → ℝ) (dt dx : ℝ) (u : ℕ → ℤ → ℂ) :
    IsDelfourNLSSolution V dt dx u ↔ ∀ n : ℕ, IsDelfourNLSStep V dt dx (u n) (u (n + 1)) := Iff.rfl

/-- The identically zero space-time trajectory satisfies `IsDelfourNLSSolution`. -/
theorem isDelfourNLSSolution_zero (V : ℝ → ℝ) (dt dx : ℝ) :
    IsDelfourNLSSolution V dt dx 0 := by simp

/-- Discrete `L²` mass `∑' m : ℤ, ‖u m‖ ^ 2 * dx` of a whole-line grid profile `u : ℤ → ℂ`. -/
noncomputable def delfourMass (dx : ℝ) (u : ℤ → ℂ) : ℝ := ∑' m : ℤ, ‖u m‖ ^ 2 * dx

theorem delfourMass_def (dx : ℝ) (u : ℤ → ℂ) : delfourMass dx u = ∑' m : ℤ, ‖u m‖ ^ 2 * dx := rfl

@[simp, grind =] theorem delfourMass_zero (dx : ℝ) : delfourMass dx 0 = 0 := by
  simp [delfourMass_def]

/-- Nonnegativity of `delfourMass dx u` whenever `0 ≤ dx`. -/
theorem delfourMass_nonneg {dx : ℝ} (hdx : 0 ≤ dx) (u : ℤ → ℂ) : 0 ≤ delfourMass dx u :=
  tsum_nonneg fun m ↦ mul_nonneg (sq_nonneg ‖u m‖) hdx

/-- Discrete kinetic energy `(1 / 4) * ∑' m : ℤ, ‖delfourDiscreteGrad dx u m‖ ^ 2 * dx`. -/
noncomputable def delfourKineticEnergy (dx : ℝ) (u : ℤ → ℂ) : ℝ :=
  (1 / 4) * ∑' m : ℤ, ‖delfourDiscreteGrad dx u m‖ ^ 2 * dx

theorem delfourKineticEnergy_def (dx : ℝ) (u : ℤ → ℂ) :
    delfourKineticEnergy dx u = (1 / 4) * ∑' m : ℤ, ‖delfourDiscreteGrad dx u m‖ ^ 2 * dx := rfl

@[simp, grind =] theorem delfourKineticEnergy_zero (dx : ℝ) : delfourKineticEnergy dx 0 = 0 := by
  simp [delfourKineticEnergy_def]

/-- Discrete external potential energy `(1 / 2) * ∑' m : ℤ, V (m * dx) * ‖u m‖ ^ 2 * dx`. -/
noncomputable def delfourPotentialEnergy (V : ℝ → ℝ) (dx : ℝ) (u : ℤ → ℂ) : ℝ :=
  (1 / 2) * ∑' m : ℤ, V ((m : ℝ) * dx) * ‖u m‖ ^ 2 * dx

theorem delfourPotentialEnergy_def (V : ℝ → ℝ) (dx : ℝ) (u : ℤ → ℂ) :
    delfourPotentialEnergy V dx u = (1 / 2) * ∑' m : ℤ, V ((m : ℝ) * dx) * ‖u m‖ ^ 2 * dx := rfl

@[simp, grind =] theorem delfourPotentialEnergy_zero (V : ℝ → ℝ) (dx : ℝ) :
    delfourPotentialEnergy V dx 0 = 0 := by simp [delfourPotentialEnergy_def]

/-- Discrete focusing quartic interaction energy `(1 / 4) * ∑' m : ℤ, ‖u m‖ ^ 4 * dx`. -/
noncomputable def delfourQuarticEnergy (dx : ℝ) (u : ℤ → ℂ) : ℝ :=
  (1 / 4) * ∑' m : ℤ, ‖u m‖ ^ 4 * dx

theorem delfourQuarticEnergy_def (dx : ℝ) (u : ℤ → ℂ) :
    delfourQuarticEnergy dx u = (1 / 4) * ∑' m : ℤ, ‖u m‖ ^ 4 * dx := rfl

@[simp, grind =] theorem delfourQuarticEnergy_zero (dx : ℝ) : delfourQuarticEnergy dx 0 = 0 := by
  simp [delfourQuarticEnergy_def]

/-- Total discrete energy `E_kin + E_pot - E_quart` for the focusing 1D cubic NLS on `ℤ`. -/
noncomputable def delfourEnergy (V : ℝ → ℝ) (dx : ℝ) (u : ℤ → ℂ) : ℝ :=
  delfourKineticEnergy dx u + delfourPotentialEnergy V dx u - delfourQuarticEnergy dx u

theorem delfourEnergy_def (V : ℝ → ℝ) (dx : ℝ) (u : ℤ → ℂ) :
    delfourEnergy V dx u =
      delfourKineticEnergy dx u + delfourPotentialEnergy V dx u - delfourQuarticEnergy dx u := rfl

@[simp, grind =] theorem delfourEnergy_zero (V : ℝ → ℝ) (dx : ℝ) : delfourEnergy V dx 0 = 0 := by
  simp [delfourEnergy_def]

/-! ### 2. Pointwise Multiplier Identities and Whole-Line Summation by Parts -/

private lemma norm_sq_eq_re_add_im (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

private lemma re_sub_mul_conj_add (z w : ℂ) : ((z - w) * conj (z + w)).re = ‖z‖ ^ 2 - ‖w‖ ^ 2 := by
  simp only [norm_sq_eq_re_add_im, Complex.mul_re, Complex.sub_re, Complex.sub_im, map_add,
    Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im]; ring

private lemma re_add_mul_conj_sub (z w : ℂ) : ((z + w) * conj (z - w)).re = ‖z‖ ^ 2 - ‖w‖ ^ 2 := by
  simp only [norm_sq_eq_re_add_im, Complex.mul_re, map_sub, Complex.sub_re, Complex.sub_im,
    Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im]; ring

/-- Pointwise imaginary part of the time-difference term tested against `conj (v m + u m)`. -/
theorem im_delfourTimeDiff_mul_conj_add (dt : ℝ) (u v : ℤ → ℂ) (m : ℤ) :
    (Complex.I * ((v m - u m) / (dt : ℂ)) * conj (v m + u m)).im = (‖v m‖ ^ 2 - ‖u m‖ ^ 2) / dt :=
  by rw [mul_div_assoc', div_mul_eq_mul_div, mul_assoc, Complex.div_ofReal_im, Complex.I_mul_im,
    re_sub_mul_conj_add]

/-- Pointwise vanishing of the imaginary part of the potential-nonlinearity mass multiplier. -/
theorem im_delfourPotNonlin_mul_conj_add (V : ℝ → ℝ) (dx : ℝ) (u v : ℤ → ℂ) (m : ℤ) :
    (((((V ((m : ℝ) * dx) : ℝ) : ℂ) - (((‖v m‖ ^ 2 + ‖u m‖ ^ 2) / 2 : ℝ) : ℂ)) *
      ((v m + u m) / 2)) * conj (v m + u m)).im = 0 := by
  set r : ℝ := (V ((m : ℝ) * dx) - (‖v m‖ ^ 2 + ‖u m‖ ^ 2) / 2) / 2
  rw [show ((((V ((m : ℝ) * dx) : ℝ) : ℂ) - (((‖v m‖ ^ 2 + ‖u m‖ ^ 2) / 2 : ℝ) : ℂ)) *
      ((v m + u m) / 2)) * conj (v m + u m) = ((r * Complex.normSq (v m + u m) : ℝ) : ℂ) by
        dsimp [r]; push_cast; rw [← Complex.mul_conj (v m + u m)]; ring, Complex.ofReal_im]

/-- Spatial mass-conservation flux `-(1 / (4 * dx ^ 2)) * Im (w (m + 1) * conj (w m))`. -/
noncomputable def delfourMassFlux (dx : ℝ) (w : ℤ → ℂ) (m : ℤ) : ℝ :=
  -(1 / (4 * dx ^ 2)) * (w (m + 1) * conj (w m)).im

theorem delfourMassFlux_def (dx : ℝ) (w : ℤ → ℂ) :
    delfourMassFlux dx w = fun m ↦ -(1 / (4 * dx ^ 2)) * (w (m + 1) * conj (w m)).im := rfl

@[simp, grind =] theorem delfourMassFlux_apply (dx : ℝ) (w : ℤ → ℂ) (m : ℤ) :
    delfourMassFlux dx w m = -(1 / (4 * dx ^ 2)) * (w (m + 1) * conj (w m)).im := rfl

/-- Pointwise telescoping identity for the imaginary part of the discrete Laplacian multiplier. -/
theorem im_delfourDiscreteLaplacian_mul_conj (dx : ℝ) (w : ℤ → ℂ) (m : ℤ) :
    (-(1 / 4 : ℂ) * delfourDiscreteLaplacian dx w m * conj (w m)).im =
      delfourMassFlux dx w m - delfourMassFlux dx w (m - 1) := by
  rw [delfourDiscreteLaplacian_apply, delfourMassFlux_apply, delfourMassFlux_apply, sub_add_cancel]
  have hrew : -(1 / 4 : ℂ) * ((w (m + 1) - 2 * w m + w (m - 1)) / (dx ^ 2 : ℂ)) * conj (w m) =
      ((-1 / 4 : ℝ) : ℂ) * (((w (m + 1) - 2 * w m + w (m - 1)) * conj (w m)) /
        ((dx ^ 2 : ℝ) : ℂ)) := by push_cast; ring
  have him : ((w (m + 1) - 2 * w m + w (m - 1)) * conj (w m)).im =
      (w (m + 1) * conj (w m)).im - (w m * conj (w (m - 1))).im := by
    simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.add_re,
      Complex.add_im, Complex.re_ofNat, Complex.im_ofNat, Complex.conj_re, Complex.conj_im]; ring
  rw [hrew, Complex.im_ofReal_mul, Complex.div_ofReal_im, him]; ring

private lemma summable_shift_add_one {f : ℤ → ℝ} (hf : Summable f) :
    Summable (fun m : ℤ ↦ f (m + 1)) := (Equiv.addRight (1 : ℤ)).summable_iff.mpr hf

private lemma summable_shift_sub_one {f : ℤ → ℝ} (hf : Summable f) :
    Summable (fun m : ℤ ↦ f (m - 1)) := (Equiv.subRight (1 : ℤ)).summable_iff.mpr hf

private lemma tsum_sub_shift_sub_one {F : ℤ → ℝ} (hF : Summable F) :
    (∑' m : ℤ, (F m - F (m - 1))) = 0 := by
  have hshift : (∑' m : ℤ, F (m - 1)) = ∑' m : ℤ, F m := (Equiv.subRight (1 : ℤ)).tsum_eq F
  rw [hF.tsum_sub (summable_shift_sub_one hF), hshift, sub_self]

private lemma summable_norm_add_sq {u v : ℤ → ℂ} (hu : Summable (fun m : ℤ ↦ ‖u m‖ ^ 2))
    (hv : Summable (fun m : ℤ ↦ ‖v m‖ ^ 2)) : Summable (fun m : ℤ ↦ ‖u m + v m‖ ^ 2) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun m ↦ ?_) ((hu.add hv).mul_left 2)
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (u m) (v m)) 2,
    sq_nonneg (‖u m‖ - ‖v m‖)]

private lemma summable_delfourMassFlux (dx : ℝ) {w : ℤ → ℂ}
    (hw : Summable (fun m : ℤ ↦ ‖w m‖ ^ 2)) : Summable (delfourMassFlux dx w) := by
  refine Summable.of_norm_bounded
    ((((summable_shift_add_one hw).add hw).div_const 2).mul_left |1 / (4 * dx ^ 2)|) fun m ↦ ?_
  rw [Real.norm_eq_abs, delfourMassFlux_apply, abs_mul, abs_neg]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have him : |(w (m + 1) * conj (w m)).im| ≤ ‖w (m + 1)‖ * ‖w m‖ :=
    (Complex.abs_im_le_norm _).trans_eq (by rw [norm_mul, Complex.norm_conj])
  linarith [sq_nonneg (‖w (m + 1)‖ - ‖w m‖)]

/-- For `u, v ∈ ℓ²(ℤ)`, the imaginary part of the Crank–Nicolson Laplacian sum vanishes on `ℤ`. -/
theorem tsum_im_delfourDiscreteLaplacian_mul_conj_add (dx : ℝ) {u v : ℤ → ℂ}
    (hu : Summable (fun m : ℤ ↦ ‖u m‖ ^ 2)) (hv : Summable (fun m : ℤ ↦ ‖v m‖ ^ 2)) :
    (∑' m : ℤ, (-(1 / 4 : ℂ) * (delfourDiscreteLaplacian dx v m +
      delfourDiscreteLaplacian dx u m) * conj (v m + u m)).im) = 0 := by
  let w : ℤ → ℂ := fun m ↦ v m + u m
  have hpt : ∀ m : ℤ, (-(1 / 4 : ℂ) * (delfourDiscreteLaplacian dx v m +
      delfourDiscreteLaplacian dx u m) * conj (v m + u m)).im =
      delfourMassFlux dx w m - delfourMassFlux dx w (m - 1) := fun m ↦ by
    rw [show delfourDiscreteLaplacian dx v m + delfourDiscreteLaplacian dx u m =
      delfourDiscreteLaplacian dx w m by
        simp only [delfourDiscreteLaplacian_apply, w, ← add_div]; congr 1; ring]
    exact im_delfourDiscreteLaplacian_mul_conj dx w m
  simp_rw [hpt]
  exact tsum_sub_shift_sub_one (summable_delfourMassFlux dx (summable_norm_add_sq hv hu))

/-- Pointwise vanishing of the real part of the time-difference term against `conj (v m - u m)`. -/
theorem re_delfourTimeDiff_mul_conj_sub (dt : ℝ) (u v : ℤ → ℂ) (m : ℤ) :
    (Complex.I * ((v m - u m) / (dt : ℂ)) * conj (v m - u m)).re = 0 := by
  rw [mul_div_assoc', div_mul_eq_mul_div, mul_assoc, Complex.div_ofReal_re, Complex.I_mul_re,
    Complex.mul_conj, Complex.ofReal_im, neg_zero, zero_div]

/-- Pointwise real part of the potential-nonlinearity term tested against `conj (v m - u m)`. -/
theorem re_delfourPotNonlin_mul_conj_sub (V : ℝ → ℝ) (dx : ℝ) (u v : ℤ → ℂ) (m : ℤ) :
    (((((V ((m : ℝ) * dx) : ℝ) : ℂ) - (((‖v m‖ ^ 2 + ‖u m‖ ^ 2) / 2 : ℝ) : ℂ)) *
      ((v m + u m) / 2)) * conj (v m - u m)).re =
      (1 / 2) * V ((m : ℝ) * dx) * (‖v m‖ ^ 2 - ‖u m‖ ^ 2) - (1 / 4) * (‖v m‖ ^ 4 - ‖u m‖ ^ 4) := by
  set r : ℝ := (V ((m : ℝ) * dx) - (‖v m‖ ^ 2 + ‖u m‖ ^ 2) / 2) / 2
  rw [show ((((V ((m : ℝ) * dx) : ℝ) : ℂ) - (((‖v m‖ ^ 2 + ‖u m‖ ^ 2) / 2 : ℝ) : ℂ)) *
      ((v m + u m) / 2)) * conj (v m - u m) = (r : ℂ) * ((v m + u m) * conj (v m - u m)) by
        dsimp [r]; push_cast; ring,
    Complex.re_ofReal_mul, re_add_mul_conj_sub]; dsimp [r]; ring

/-- Every `ℓ²(ℤ)` profile automatically belongs to `ℓ⁴(ℤ)`. -/
theorem summable_norm_pow_four_of_summable_sq {u : ℤ → ℂ}
    (hu : Summable (fun m : ℤ ↦ ‖u m‖ ^ 2)) : Summable (fun m : ℤ ↦ ‖u m‖ ^ 4) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_)
    (hu.mul_left (∑' k : ℤ, ‖u k‖ ^ 2))
  simpa only [show ‖u m‖ ^ 4 = ‖u m‖ ^ 2 * ‖u m‖ ^ 2 by ring] using
    mul_le_mul_of_nonneg_right (hu.le_tsum m fun k _ ↦ sq_nonneg ‖u k‖) (sq_nonneg _)

private lemma summable_norm_sub_sq {u v : ℤ → ℂ} (hu : Summable (fun m : ℤ ↦ ‖u m‖ ^ 2))
    (hv : Summable (fun m : ℤ ↦ ‖v m‖ ^ 2)) : Summable (fun m : ℤ ↦ ‖u m - v m‖ ^ 2) := by
  simpa only [sub_eq_add_neg] using
    summable_norm_add_sq hu (by simpa only [norm_neg] using hv : Summable fun m ↦ ‖-v m‖ ^ 2)

private lemma summable_norm_diff_sq {u : ℤ → ℂ} (hu : Summable (fun m : ℤ ↦ ‖u m‖ ^ 2)) :
    Summable (fun m : ℤ ↦ ‖u (m + 1) - u m‖ ^ 2) :=
  summable_norm_sub_sq (summable_shift_add_one hu) hu

/-- Every `ℓ²(ℤ)` profile has square-summable forward discrete gradient `delfourDiscreteGrad`. -/
theorem summable_norm_delfourDiscreteGrad_sq (dx : ℝ) {u : ℤ → ℂ}
    (hu : Summable (fun m : ℤ ↦ ‖u m‖ ^ 2)) :
    Summable (fun m : ℤ ↦ ‖delfourDiscreteGrad dx u m‖ ^ 2) := by
  refine ((summable_norm_diff_sq hu).div_const (dx ^ 2)).congr fun m ↦ ?_
  rw [delfourDiscreteGrad_apply, norm_div, Complex.norm_real, Real.norm_eq_abs, div_pow, sq_abs]

private noncomputable def delfourEnergyFlux (dx : ℝ) (u v : ℤ → ℂ) (m : ℤ) : ℝ :=
  -(1 / (4 * dx ^ 2)) *
    (((v (m + 1) - v m) + (u (m + 1) - u m)) * conj (v (m + 1) - u (m + 1))).re

private lemma re_delfourDiscreteLaplacian_mul_conj_sub_eq (dx : ℝ) (u v : ℤ → ℂ) (m : ℤ) :
    (-(1 / 4 : ℂ) * (delfourDiscreteLaplacian dx v m + delfourDiscreteLaplacian dx u m) *
      conj (v m - u m)).re = (delfourEnergyFlux dx u v m - delfourEnergyFlux dx u v (m - 1)) +
        (1 / 4) * (‖delfourDiscreteGrad dx v m‖ ^ 2 - ‖delfourDiscreteGrad dx u m‖ ^ 2) := by
  have hrew : -(1 / 4 : ℂ) * (delfourDiscreteLaplacian dx v m + delfourDiscreteLaplacian dx u m) *
      conj (v m - u m) = ((-1 / 4 : ℝ) : ℂ) * ((((v (m + 1) - 2 * v m + v (m - 1)) +
        (u (m + 1) - 2 * u m + u (m - 1))) * conj (v m - u m)) / ((dx ^ 2 : ℝ) : ℂ)) := by
    rw [delfourDiscreteLaplacian_apply, delfourDiscreteLaplacian_apply]; push_cast; ring
  have hgrad (w : ℤ → ℂ) : ‖delfourDiscreteGrad dx w m‖ ^ 2 = ‖w (m + 1) - w m‖ ^ 2 / dx ^ 2 := by
    rw [delfourDiscreteGrad_apply, norm_div, Complex.norm_real, Real.norm_eq_abs, div_pow, sq_abs]
  rw [hrew, Complex.re_ofReal_mul, Complex.div_ofReal_re, hgrad v, hgrad u, delfourEnergyFlux,
    delfourEnergyFlux, sub_add_cancel, norm_sq_eq_re_add_im, norm_sq_eq_re_add_im]
  have hnum : (((v (m + 1) - 2 * v m + v (m - 1)) + (u (m + 1) - 2 * u m + u (m - 1))) *
      conj (v m - u m)).re =
      (((v (m + 1) - v m + (u (m + 1) - u m)) * conj (v (m + 1) - u (m + 1))).re -
        ((v m - v (m - 1) + (u m - u (m - 1))) * conj (v m - u m)).re) -
      (((v (m + 1) - v m).re ^ 2 + (v (m + 1) - v m).im ^ 2) -
        ((u (m + 1) - u m).re ^ 2 + (u (m + 1) - u m).im ^ 2)) := by
    simp only [Complex.mul_re, Complex.mul_im, map_sub, Complex.sub_re, Complex.sub_im,
      Complex.add_re, Complex.add_im, Complex.re_ofNat, Complex.im_ofNat, Complex.conj_re,
      Complex.conj_im]; ring
  rw [hnum]; ring

private lemma summable_delfourEnergyFlux (dx : ℝ) {u v : ℤ → ℂ}
    (hu : Summable (fun m : ℤ ↦ ‖u m‖ ^ 2)) (hv : Summable (fun m : ℤ ↦ ‖v m‖ ^ 2)) :
    Summable (delfourEnergyFlux dx u v) := by
  have he := summable_shift_add_one (summable_norm_sub_sq hv hu)
  refine Summable.of_norm_bounded ((((summable_norm_add_sq (summable_norm_diff_sq hv)
    (summable_norm_diff_sq hu)).add he).div_const 2).mul_left |1 / (4 * dx ^ 2)|) fun m ↦ ?_
  rw [Real.norm_eq_abs, delfourEnergyFlux, abs_mul, abs_neg]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have hre : |(((v (m + 1) - v m) + (u (m + 1) - u m)) * conj (v (m + 1) - u (m + 1))).re| ≤
      ‖(v (m + 1) - v m) + (u (m + 1) - u m)‖ * ‖v (m + 1) - u (m + 1)‖ :=
    (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, Complex.norm_conj])
  linarith [sq_nonneg (‖(v (m + 1) - v m) + (u (m + 1) - u m)‖ - ‖v (m + 1) - u (m + 1)‖)]

/-- **Whole-line discrete summation by parts** for the real part of the Crank–Nicolson Laplacian. -/
theorem tsum_re_delfourDiscreteLaplacian_mul_conj_sub (dx : ℝ) {u v : ℤ → ℂ}
    (hu : Summable (fun m : ℤ ↦ ‖u m‖ ^ 2)) (hv : Summable (fun m : ℤ ↦ ‖v m‖ ^ 2)) :
    (∑' m : ℤ, (-(1 / 4 : ℂ) * (delfourDiscreteLaplacian dx v m +
      delfourDiscreteLaplacian dx u m) * conj (v m - u m)).re) =
      (1 / 4) * ∑' m : ℤ, (‖delfourDiscreteGrad dx v m‖ ^ 2 - ‖delfourDiscreteGrad dx u m‖ ^ 2) :=
  by simp_rw [re_delfourDiscreteLaplacian_mul_conj_sub_eq]
     have hF := summable_delfourEnergyFlux dx hu hv
     rw [(hF.sub (summable_shift_sub_one hF)).tsum_add (((summable_norm_delfourDiscreteGrad_sq dx
       hv).sub (summable_norm_delfourDiscreteGrad_sq dx hu)).mul_left (1 / 4 : ℝ)),
       tsum_sub_shift_sub_one hF, zero_add, tsum_mul_left]

/-! ### 3. Exact Whole-Line Mass and Energy Conservation -/

/-- Exact single-step unweighted `ℓ²(ℤ)` norm conservation for `IsDelfourNLSStep` when `dt ≠ 0`. -/
theorem tsum_norm_sq_eq_of_isDelfourNLSStep {V : ℝ → ℝ} {dt dx : ℝ} {u v : ℤ → ℂ}
    (hdt : dt ≠ 0) (hu : Summable (fun m : ℤ ↦ ‖u m‖ ^ 2))
    (hv : Summable (fun m : ℤ ↦ ‖v m‖ ^ 2)) (hstep : IsDelfourNLSStep V dt dx u v) :
    (∑' m : ℤ, ‖v m‖ ^ 2) = ∑' m : ℤ, ‖u m‖ ^ 2 := by
  have hsum0 : (∑' m : ℤ, (‖v m‖ ^ 2 - ‖u m‖ ^ 2) / dt) = 0 := by
    simp_rw [show ∀ m : ℤ, (‖v m‖ ^ 2 - ‖u m‖ ^ 2) / dt =
        (-(1 / 4 : ℂ) * (delfourDiscreteLaplacian dx v m + delfourDiscreteLaplacian dx u m) *
          conj (v m + u m)).im from fun m ↦ by
      simpa only [im_delfourTimeDiff_mul_conj_add, add_mul, Complex.add_im,
        im_delfourPotNonlin_mul_conj_add, add_zero] using
        congrArg (fun z ↦ (z * conj (v m + u m)).im) (hstep m)]
    exact tsum_im_delfourDiscreteLaplacian_mul_conj_add dx hu hv
  rw [tsum_div_const, div_eq_zero_iff] at hsum0
  exact hsum0.elim (fun hdiff ↦ by linarith [hv.tsum_sub hu]) (fun hdt0 ↦ (hdt hdt0).elim)

/-- **Exact single-step discrete mass conservation** on `ℤ` for `dt ≠ 0` and `u, v ∈ ℓ²(ℤ)`. -/
theorem delfourMass_step_eq {V : ℝ → ℝ} {dt dx : ℝ} {u v : ℤ → ℂ}
    (hdt : dt ≠ 0) (hu : Summable (fun m : ℤ ↦ ‖u m‖ ^ 2))
    (hv : Summable (fun m : ℤ ↦ ‖v m‖ ^ 2)) (hstep : IsDelfourNLSStep V dt dx u v) :
    delfourMass dx v = delfourMass dx u := by
  rw [delfourMass_def, delfourMass_def, tsum_mul_right, tsum_mul_right,
    tsum_norm_sq_eq_of_isDelfourNLSStep hdt hu hv hstep]

/-- **Exact multi-step discrete mass conservation** on `ℤ` for `ℓ²(ℤ)` trajectories (`dt ≠ 0`). -/
theorem delfourMass_conserved {V : ℝ → ℝ} {dt dx : ℝ} {u : ℕ → ℤ → ℂ}
    (hdt : dt ≠ 0) (hu : ∀ n : ℕ, Summable (fun m : ℤ ↦ ‖u n m‖ ^ 2))
    (hsol : IsDelfourNLSSolution V dt dx u) (n : ℕ) :
    delfourMass dx (u n) = delfourMass dx (u 0) :=
  Nat.rec rfl (fun k ih ↦ (delfourMass_step_eq hdt (hu k) (hu (k + 1)) (hsol k)).trans ih) n

/-- **Exact single-step energy conservation** on `ℤ` for `ℓ²(ℤ)` and summable `V * ‖u‖²`. -/
theorem delfourEnergy_step_eq {V : ℝ → ℝ} {dt dx : ℝ} {u v : ℤ → ℂ}
    (hu : Summable (fun m : ℤ ↦ ‖u m‖ ^ 2)) (hv : Summable (fun m : ℤ ↦ ‖v m‖ ^ 2))
    (hVu : Summable (fun m : ℤ ↦ V ((m : ℝ) * dx) * ‖u m‖ ^ 2))
    (hVv : Summable (fun m : ℤ ↦ V ((m : ℝ) * dx) * ‖v m‖ ^ 2))
    (hstep : IsDelfourNLSStep V dt dx u v) : delfourEnergy V dx v = delfourEnergy V dx u := by
  have hgu := summable_norm_delfourDiscreteGrad_sq dx hu
  have hgv := summable_norm_delfourDiscreteGrad_sq dx hv
  have hqu := summable_norm_pow_four_of_summable_sq hu
  have hqv := summable_norm_pow_four_of_summable_sq hv
  let fL : ℤ → ℝ := fun m ↦ (-(1 / 4 : ℂ) *
    (delfourDiscreteLaplacian dx v m + delfourDiscreteLaplacian dx u m) * conj (v m - u m)).re
  let fP : ℤ → ℝ := fun m ↦ (1 / 2) * (V ((m : ℝ) * dx) * ‖v m‖ ^ 2 -
    V ((m : ℝ) * dx) * ‖u m‖ ^ 2) - (1 / 4) * (‖v m‖ ^ 4 - ‖u m‖ ^ 4)
  have hF := summable_delfourEnergyFlux dx hu hv
  have hfL : Summable fL := ((hF.sub (summable_shift_sub_one hF)).add
    ((hgv.sub hgu).mul_left (1 / 4 : ℝ))).congr
    fun m ↦ (re_delfourDiscreteLaplacian_mul_conj_sub_eq dx u v m).symm
  have hfP : Summable fP := ((hVv.sub hVu).mul_left (1 / 2)).sub ((hqv.sub hqu).mul_left (1 / 4))
  have hpt0 : ∀ m : ℤ, fL m + fP m = 0 := fun m ↦ by
    have hm := congrArg (fun z ↦ (z * conj (v m - u m)).re) (hstep m)
    rw [re_delfourTimeDiff_mul_conj_sub, add_mul, Complex.add_re,
      re_delfourPotNonlin_mul_conj_sub, show (1 / 2) * V ((m : ℝ) * dx) * (‖v m‖ ^ 2 - ‖u m‖ ^ 2) -
        (1 / 4) * (‖v m‖ ^ 4 - ‖u m‖ ^ 4) = fP m by dsimp only [fP]; ring] at hm
    exact hm.symm
  have htsum0 : (∑' m : ℤ, fL m) + (∑' m : ℤ, fP m) = 0 := by
    rw [← hfL.tsum_add hfP]; simp [hpt0]
  have hfP_eq : (∑' m : ℤ, fP m) = (1 / 2) * ((∑' m : ℤ, V ((m : ℝ) * dx) * ‖v m‖ ^ 2) -
      ∑' m : ℤ, V ((m : ℝ) * dx) * ‖u m‖ ^ 2) -
      (1 / 4) * ((∑' m : ℤ, ‖v m‖ ^ 4) - ∑' m : ℤ, ‖u m‖ ^ 4) := by
    dsimp only [fP]; rw [((hVv.sub hVu).mul_left (1 / 2)).tsum_sub ((hqv.sub hqu).mul_left (1 / 4)),
      tsum_mul_left, tsum_mul_left, hVv.tsum_sub hVu, hqv.tsum_sub hqu]
  rw [tsum_re_delfourDiscreteLaplacian_mul_conj_sub dx hu hv, hgv.tsum_sub hgu, hfP_eq] at htsum0
  have hmul := congrArg (· * dx) htsum0
  simp only [delfourEnergy_def, delfourKineticEnergy_def, delfourPotentialEnergy_def,
    delfourQuarticEnergy_def, tsum_mul_right]; linarith

/-- **Exact multi-step discrete energy conservation** on `ℤ` for `ℓ²(ℤ)` and summable `V * ‖u‖²`. -/
theorem delfourEnergy_conserved {V : ℝ → ℝ} {dt dx : ℝ} {u : ℕ → ℤ → ℂ}
    (hu : ∀ n : ℕ, Summable (fun m : ℤ ↦ ‖u n m‖ ^ 2))
    (hVu : ∀ n : ℕ, Summable (fun m : ℤ ↦ V ((m : ℝ) * dx) * ‖u n m‖ ^ 2))
    (hsol : IsDelfourNLSSolution V dt dx u) (n : ℕ) :
    delfourEnergy V dx (u n) = delfourEnergy V dx (u 0) :=
  Nat.rec rfl (fun k ih ↦
    (delfourEnergy_step_eq (hu k) (hu (k + 1)) (hVu k) (hVu (k + 1)) (hsol k)).trans ih) n

private lemma summable_pot_mul_sq_of_bdd {V : ℝ → ℝ} {dx : ℝ} {u : ℤ → ℂ}
    (hbdd : ∃ C : ℝ, ∀ m : ℤ, |V ((m : ℝ) * dx)| ≤ C) (hu : Summable (fun m : ℤ ↦ ‖u m‖ ^ 2)) :
    Summable (fun m : ℤ ↦ V ((m : ℝ) * dx) * ‖u m‖ ^ 2) := by
  rcases hbdd with ⟨C, hC⟩
  refine Summable.of_norm_bounded (hu.mul_left (max C 0)) fun m ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖u m‖)]
  exact mul_le_mul_of_nonneg_right ((hC m).trans (le_max_left C 0)) (sq_nonneg _)

/-- Bounded-potential single-step discrete energy conservation on `ℤ` for `u, v ∈ ℓ²(ℤ)`. -/
theorem delfourEnergy_step_eq_of_bdd {V : ℝ → ℝ} {dt dx : ℝ} {u v : ℤ → ℂ}
    (hbdd : ∃ C : ℝ, ∀ m : ℤ, |V ((m : ℝ) * dx)| ≤ C)
    (hu : Summable (fun m : ℤ ↦ ‖u m‖ ^ 2)) (hv : Summable (fun m : ℤ ↦ ‖v m‖ ^ 2))
    (hstep : IsDelfourNLSStep V dt dx u v) : delfourEnergy V dx v = delfourEnergy V dx u :=
  delfourEnergy_step_eq hu hv (summable_pot_mul_sq_of_bdd hbdd hu)
    (summable_pot_mul_sq_of_bdd hbdd hv) hstep

/-- Bounded-potential multi-step discrete energy conservation on `ℤ` for `ℓ²(ℤ)` trajectories. -/
theorem delfourEnergy_conserved_of_bdd {V : ℝ → ℝ} {dt dx : ℝ} {u : ℕ → ℤ → ℂ}
    (hbdd : ∃ C : ℝ, ∀ m : ℤ, |V ((m : ℝ) * dx)| ≤ C)
    (hu : ∀ n : ℕ, Summable (fun m : ℤ ↦ ‖u n m‖ ^ 2))
    (hsol : IsDelfourNLSSolution V dt dx u) (n : ℕ) :
    delfourEnergy V dx (u n) = delfourEnergy V dx (u 0) :=
  delfourEnergy_conserved hu (fun k ↦ summable_pot_mul_sq_of_bdd hbdd (hu k)) hsol n

/-! ### 4. Homogeneous Dirichlet (`Fin K`) Matrix Formulation, Cayley Unitarity, and Picard Map -/

/-- Complex `K × K` homogeneous Dirichlet 1D discrete Laplacian matrix `-(1 / dx ^ 2) • T_K`. -/
noncomputable def delfourDirichletLaplacian (K : ℕ) (dx : ℝ) : Matrix (Fin K) (Fin K) ℂ :=
  (-(1 / (dx ^ 2 : ℂ))) • (Matrix.poissonTridiag K).map Complex.ofReal

theorem delfourDirichletLaplacian_def (K : ℕ) (dx : ℝ) : delfourDirichletLaplacian K dx =
    (-(1 / (dx ^ 2 : ℂ))) • (Matrix.poissonTridiag K).map Complex.ofReal := rfl

@[simp, grind =] theorem delfourDirichletLaplacian_apply (K : ℕ) (dx : ℝ) (i j : Fin K) :
    delfourDirichletLaplacian K dx i j =
      -(1 / (dx ^ 2 : ℂ)) * (Matrix.poissonTridiag K i j : ℂ) := rfl

/-- Explicit tridiagonal stencil formula for `delfourDirichletLaplacian`. -/
theorem delfourDirichletLaplacian_apply_ite (K : ℕ) (dx : ℝ) (i j : Fin K) :
    delfourDirichletLaplacian K dx i j = if i.val = j.val then -2 / (dx ^ 2 : ℂ)
      else if i.val + 1 = j.val ∨ j.val + 1 = i.val then 1 / (dx ^ 2 : ℂ) else 0 := by
  rw [delfourDirichletLaplacian_apply, Matrix.poissonTridiag_apply]
  split_ifs <;> push_cast <;> ring

/-- `delfourDirichletLaplacian K dx` is Hermitian for every `K : ℕ` and `dx : ℝ`. -/
theorem isHermitian_delfourDirichletLaplacian (K : ℕ) (dx : ℝ) :
    (delfourDirichletLaplacian K dx).IsHermitian := by
  ext i j; simp only [Matrix.conjTranspose_apply, delfourDirichletLaplacian_apply, Complex.star_def,
    map_mul, map_neg, map_div₀, map_one, map_pow, Complex.conj_ofReal,
    (Matrix.isSymm_poissonTridiag K).apply j i]

/-- Linear Crank–Nicolson left-hand matrix `(i / dt) I + (1 / 4) A - (1 / 2) diag(v)`. -/
noncomputable def delfourLinearLhs (K : ℕ) (dt dx : ℝ) (v : Fin K → ℝ) : Matrix (Fin K) (Fin K) ℂ :=
  (Complex.I / (dt : ℂ)) • (1 : Matrix (Fin K) (Fin K) ℂ) +
    (1 / 4 : ℂ) • delfourDirichletLaplacian K dx - (1 / 2 : ℂ) • Matrix.diagonal (fun k ↦ (v k : ℂ))

theorem delfourLinearLhs_def (K : ℕ) (dt dx : ℝ) (v : Fin K → ℝ) :
    delfourLinearLhs K dt dx v = (Complex.I / (dt : ℂ)) • (1 : Matrix (Fin K) (Fin K) ℂ) +
      (1 / 4 : ℂ) • delfourDirichletLaplacian K dx -
      (1 / 2 : ℂ) • Matrix.diagonal (fun k ↦ (v k : ℂ)) := rfl

@[simp, grind =] theorem delfourLinearLhs_apply (K : ℕ) (dt dx : ℝ) (v : Fin K → ℝ) (i j : Fin K) :
    delfourLinearLhs K dt dx v i j = (Complex.I / (dt : ℂ)) * (1 : Matrix (Fin K) (Fin K) ℂ) i j +
      (1 / 4 : ℂ) * delfourDirichletLaplacian K dx i j -
      (1 / 2 : ℂ) * Matrix.diagonal (fun k ↦ (v k : ℂ)) i j := rfl

/-- Linear Crank–Nicolson right-hand matrix `(i / dt) I - (1 / 4) A + (1 / 2) diag(v)`. -/
noncomputable def delfourLinearRhs (K : ℕ) (dt dx : ℝ) (v : Fin K → ℝ) : Matrix (Fin K) (Fin K) ℂ :=
  (Complex.I / (dt : ℂ)) • (1 : Matrix (Fin K) (Fin K) ℂ) -
    (1 / 4 : ℂ) • delfourDirichletLaplacian K dx + (1 / 2 : ℂ) • Matrix.diagonal (fun k ↦ (v k : ℂ))

theorem delfourLinearRhs_def (K : ℕ) (dt dx : ℝ) (v : Fin K → ℝ) :
    delfourLinearRhs K dt dx v = (Complex.I / (dt : ℂ)) • (1 : Matrix (Fin K) (Fin K) ℂ) -
      (1 / 4 : ℂ) • delfourDirichletLaplacian K dx +
      (1 / 2 : ℂ) • Matrix.diagonal (fun k ↦ (v k : ℂ)) := rfl

@[simp, grind =] theorem delfourLinearRhs_apply (K : ℕ) (dt dx : ℝ) (v : Fin K → ℝ) (i j : Fin K) :
    delfourLinearRhs K dt dx v i j = (Complex.I / (dt : ℂ)) * (1 : Matrix (Fin K) (Fin K) ℂ) i j -
      (1 / 4 : ℂ) * delfourDirichletLaplacian K dx i j +
      (1 / 2 : ℂ) * Matrix.diagonal (fun k ↦ (v k : ℂ)) i j := rfl

/-- Averaged focusing cubic nonlinearity `-(1 / 4) * (‖w k‖ ^ 2 + ‖u k‖ ^ 2) * (w k + u k)`. -/
noncomputable def delfourCubicNonlinearity {K : ℕ} (u w : Fin K → ℂ) (k : Fin K) : ℂ :=
  -(1 / 4 : ℂ) * (((‖w k‖ ^ 2 + ‖u k‖ ^ 2 : ℝ) : ℂ) * (w k + u k))

theorem delfourCubicNonlinearity_def {K : ℕ} (u w : Fin K → ℂ) : delfourCubicNonlinearity u w =
    fun k ↦ -(1 / 4 : ℂ) * (((‖w k‖ ^ 2 + ‖u k‖ ^ 2 : ℝ) : ℂ) * (w k + u k)) := rfl

@[simp, grind =] theorem delfourCubicNonlinearity_apply {K : ℕ} (u w : Fin K → ℂ) (k : Fin K) :
    delfourCubicNonlinearity u w k =
      -(1 / 4 : ℂ) * (((‖w k‖ ^ 2 + ‖u k‖ ^ 2 : ℝ) : ℂ) * (w k + u k)) := rfl

/-- At `w k = u k`, `delfourCubicNonlinearity u w k` reduces to `-((‖u k‖ ^ 2 : ℂ) * u k)`. -/
theorem delfourCubicNonlinearity_self {K : ℕ} {u w : Fin K → ℂ} {k : Fin K} (h : w k = u k) :
    delfourCubicNonlinearity u w k = -(((‖u k‖ ^ 2 : ℝ) : ℂ) * u k) := by
  rw [delfourCubicNonlinearity_apply, h]; push_cast; ring

private lemma isHermitian_ofReal_smul {ι : Type*} {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (r : ℝ) : ((r : ℂ) • H).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hH.eq]

private lemma I_div_smul_one_sub_I_smul {ι : Type*} [DecidableEq ι] {dt : ℝ} (hdt : dt ≠ 0)
    (H : Matrix ι ι ℂ) :
    (Complex.I / (dt : ℂ)) • ((1 : Matrix ι ι ℂ) - Complex.I • ((dt : ℂ) • H)) =
      (Complex.I / (dt : ℂ)) • (1 : Matrix ι ι ℂ) + H := by
  have hsc : Complex.I / (dt : ℂ) * Complex.I * (dt : ℂ) = -1 := by
    rw [show Complex.I / (dt : ℂ) * Complex.I * (dt : ℂ) =
      (Complex.I * Complex.I) * ((dt : ℂ) / (dt : ℂ)) by ring, Complex.I_mul_I,
      div_self (Complex.ofReal_ne_zero.mpr hdt), mul_one]
  rw [smul_sub, smul_smul, smul_smul, hsc, neg_one_smul, sub_neg_eq_add]

private lemma I_div_smul_one_add_I_smul {ι : Type*} [DecidableEq ι] {dt : ℝ} (hdt : dt ≠ 0)
    (H : Matrix ι ι ℂ) :
    (Complex.I / (dt : ℂ)) • ((1 : Matrix ι ι ℂ) + Complex.I • ((dt : ℂ) • H)) =
      (Complex.I / (dt : ℂ)) • (1 : Matrix ι ι ℂ) - H := by
  simpa only [smul_neg, sub_neg_eq_add, ← sub_eq_add_neg] using I_div_smul_one_sub_I_smul hdt (-H)

/-- **General Hermitian-shift invertibility**: `(i / dt) • 1 + H` is invertible (`dt ≠ 0`). -/
theorem isUnit_I_div_smul_one_add_of_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {dt : ℝ} (hdt : dt ≠ 0) {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    IsUnit ((Complex.I / (dt : ℂ)) • (1 : Matrix ι ι ℂ) + H) := by
  rw [← I_div_smul_one_sub_I_smul hdt H]
  have hc : Complex.I / (dt : ℂ) ≠ 0 :=
    div_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hdt)
  have hX : IsUnit ((1 : Matrix ι ι ℂ) - Complex.I • ((dt : ℂ) • H)) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isHermitian_ofReal_smul hH dt).isUnit_det_one_sub_I_smul
  have hsc : IsUnit ((Complex.I / (dt : ℂ)) • (1 : Matrix ι ι ℂ)) :=
    isUnit_iff_exists_inv.mpr ⟨(Complex.I / (dt : ℂ))⁻¹ • (1 : Matrix ι ι ℂ), by
      rw [smul_mul_smul_comm, mul_one, mul_inv_cancel₀ hc, one_smul]⟩
  simpa only [Matrix.smul_mul, Matrix.one_mul] using hsc.mul hX

/-- `((i / dt) • 1 + H)⁻¹ * ((i / dt) • 1 - H)` equals `Matrix.cayley ((dt : ℂ) • H)` (`dt ≠ 0`). -/
theorem I_div_smul_one_add_inv_mul_sub_eq_cayley {ι : Type*} [Fintype ι] [DecidableEq ι]
    {dt : ℝ} (hdt : dt ≠ 0) {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    ((Complex.I / (dt : ℂ)) • (1 : Matrix ι ι ℂ) + H)⁻¹ *
      ((Complex.I / (dt : ℂ)) • (1 : Matrix ι ι ℂ) - H) = Matrix.cayley ((dt : ℂ) • H) := by
  set c : ℂ := Complex.I / (dt : ℂ); set A : Matrix ι ι ℂ := (dt : ℂ) • H
  set X : Matrix ι ι ℂ := 1 - Complex.I • A
  have hc : c ≠ 0 := div_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hdt)
  have hcX_inv : (c • X)⁻¹ = c⁻¹ • X⁻¹ := Matrix.inv_eq_right_inv (by
    rw [smul_mul_smul_comm, mul_inv_cancel₀ hc,
      Matrix.mul_nonsing_inv X (isHermitian_ofReal_smul hH dt).isUnit_det_one_sub_I_smul, one_smul])
  rw [← I_div_smul_one_sub_I_smul hdt H, ← I_div_smul_one_add_I_smul hdt H]
  change (c • X)⁻¹ * (c • (1 + Complex.I • A)) = Matrix.cayley A
  rw [hcX_inv, smul_mul_smul_comm, inv_mul_cancel₀ hc, one_smul, ← Matrix.cayley_eq_inv_mul]

/-- Unitarity of `((i / dt) • 1 + H)⁻¹ * ((i / dt) • 1 - H)` for Hermitian `H` and `dt ≠ 0`. -/
theorem I_div_smul_one_add_inv_mul_sub_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {dt : ℝ} (hdt : dt ≠ 0) {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    ((Complex.I / (dt : ℂ)) • (1 : Matrix ι ι ℂ) + H)⁻¹ *
      ((Complex.I / (dt : ℂ)) • (1 : Matrix ι ι ℂ) - H) ∈ Matrix.unitaryGroup ι ℂ := by
  rw [I_div_smul_one_add_inv_mul_sub_eq_cayley hdt hH]
  exact (isHermitian_ofReal_smul hH dt).cayley_mem_unitaryGroup

private noncomputable def delfourSpatialHamiltonian (K : ℕ) (dx : ℝ) (v : Fin K → ℝ) :
    Matrix (Fin K) (Fin K) ℂ :=
  (1 / 4 : ℂ) • delfourDirichletLaplacian K dx - (1 / 2 : ℂ) • Matrix.diagonal (fun k ↦ (v k : ℂ))

private lemma isHermitian_delfourSpatialHamiltonian (K : ℕ) (dx : ℝ) (v : Fin K → ℝ) :
    (delfourSpatialHamiltonian K dx v).IsHermitian := by
  have h1 : ((1 / 4 : ℂ) • delfourDirichletLaplacian K dx).IsHermitian := by
    simpa using isHermitian_ofReal_smul (isHermitian_delfourDirichletLaplacian K dx) (1 / 4)
  have hdiag : (Matrix.diagonal (fun k : Fin K ↦ (v k : ℂ))).IsHermitian := by
    ext i j; by_cases hij : i = j <;> simp [hij, Ne.symm]
  exact h1.sub (by simpa using isHermitian_ofReal_smul hdiag (1 / 2))

private lemma delfourLinearLhs_eq_add_hamiltonian (K : ℕ) (dt dx : ℝ) (v : Fin K → ℝ) :
    delfourLinearLhs K dt dx v = (Complex.I / (dt : ℂ)) • (1 : Matrix (Fin K) (Fin K) ℂ) +
      delfourSpatialHamiltonian K dx v := by
  rw [delfourLinearLhs_def, delfourSpatialHamiltonian]; abel

private lemma delfourLinearRhs_eq_sub_hamiltonian (K : ℕ) (dt dx : ℝ) (v : Fin K → ℝ) :
    delfourLinearRhs K dt dx v = (Complex.I / (dt : ℂ)) • (1 : Matrix (Fin K) (Fin K) ℂ) -
      delfourSpatialHamiltonian K dx v := by
  rw [delfourLinearRhs_def, delfourSpatialHamiltonian]; abel

/-- Invertibility of `delfourLinearLhs K dt dx v` for every nonzero time step `dt ≠ 0`. -/
theorem isUnit_delfourLinearLhs (K : ℕ) {dt : ℝ} (hdt : dt ≠ 0) (dx : ℝ) (v : Fin K → ℝ) :
    IsUnit (delfourLinearLhs K dt dx v) := by
  rw [delfourLinearLhs_eq_add_hamiltonian]
  exact isUnit_I_div_smul_one_add_of_isHermitian hdt (isHermitian_delfourSpatialHamiltonian K dx v)

/-- Successive-approximation Picard map `w ↦ L_+⁻¹ *ᵥ (L_- *ᵥ u + F_u(w))`. -/
noncomputable def delfourPicardStep (K : ℕ) (dt dx : ℝ) (v : Fin K → ℝ)
    (u w : Fin K → ℂ) : Fin K → ℂ :=
  (delfourLinearLhs K dt dx v)⁻¹ *ᵥ (delfourLinearRhs K dt dx v *ᵥ u + delfourCubicNonlinearity u w)

theorem delfourPicardStep_def (K : ℕ) (dt dx : ℝ) (v : Fin K → ℝ) (u w : Fin K → ℂ) :
    delfourPicardStep K dt dx v u w = (delfourLinearLhs K dt dx v)⁻¹ *ᵥ
      (delfourLinearRhs K dt dx v *ᵥ u + delfourCubicNonlinearity u w) := rfl

@[simp, grind =] theorem delfourPicardStep_apply (K : ℕ) (dt dx : ℝ) (v : Fin K → ℝ)
    (u w : Fin K → ℂ) (k : Fin K) :
    delfourPicardStep K dt dx v u w k = ((delfourLinearLhs K dt dx v)⁻¹ *ᵥ
      (delfourLinearRhs K dt dx v *ᵥ u + delfourCubicNonlinearity u w)) k := rfl

/-- Fixed points of `delfourPicardStep` coincide with `L_+ *ᵥ w = L_- *ᵥ u + F_u(w)` (`dt ≠ 0`). -/
theorem delfourPicardStep_fixedPoint_iff (K : ℕ) {dt : ℝ} (hdt : dt ≠ 0) (dx : ℝ)
    (v : Fin K → ℝ) (u w : Fin K → ℂ) :
    delfourPicardStep K dt dx v u w = w ↔ delfourLinearLhs K dt dx v *ᵥ w =
      delfourLinearRhs K dt dx v *ᵥ u + delfourCubicNonlinearity u w := by
  rw [delfourPicardStep_def]
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_delfourLinearLhs K hdt dx v)
  refine ⟨fun hw ↦ ?_, fun hmat ↦ ?_⟩
  · simpa only [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec] using
      (congrArg (delfourLinearLhs K dt dx v *ᵥ ·) hw).symm
  · rw [← hmat, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

/-- For `dt ≠ 0`, the linear Crank–Nicolson propagator `L_+⁻¹ * L_-` is unitary. -/
theorem delfourLinearPropagator_mem_unitaryGroup (K : ℕ) {dt : ℝ} (hdt : dt ≠ 0) (dx : ℝ)
    (v : Fin K → ℝ) : (delfourLinearLhs K dt dx v)⁻¹ * delfourLinearRhs K dt dx v ∈
      Matrix.unitaryGroup (Fin K) ℂ := by
  rw [delfourLinearLhs_eq_add_hamiltonian, delfourLinearRhs_eq_sub_hamiltonian]
  exact I_div_smul_one_add_inv_mul_sub_mem_unitaryGroup hdt
    (isHermitian_delfourSpatialHamiltonian K dx v)

/-- **Cayley `ℓ²`-norm preservation** for the linear Crank–Nicolson propagator `L_+⁻¹ * L_-`. -/
theorem sum_norm_sq_delfourLinearPropagator (K : ℕ) {dt : ℝ} (hdt : dt ≠ 0) (dx : ℝ)
    (v : Fin K → ℝ) (u : Fin K → ℂ) :
    (∑ k : Fin K, ‖(((delfourLinearLhs K dt dx v)⁻¹ * delfourLinearRhs K dt dx v) *ᵥ u) k‖ ^ 2) =
      ∑ k : Fin K, ‖u k‖ ^ 2 := by
  set U := (delfourLinearLhs K dt dx v)⁻¹ * delfourLinearRhs K dt dx v
  have hU : Uᴴ * U = 1 := Matrix.star_eq_conjTranspose U ▸
    Matrix.mem_unitaryGroup_iff'.mp (delfourLinearPropagator_mem_unitaryGroup K hdt dx v)
  have hdot (x : Fin K → ℂ) : (star x ⬝ᵥ x).re = ∑ k : Fin K, ‖x k‖ ^ 2 := by
    simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.re_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [← hdot (U *ᵥ u), ← hdot u]
  exact congrArg Complex.re <| (by rw [Matrix.star_mulVec] :
    star (U *ᵥ u) ⬝ᵥ (U *ᵥ u) = (star u ᵥ* Uᴴ) ⬝ᵥ (U *ᵥ u)).trans <|
    (Matrix.dotProduct_mulVec _ _ _).trans (by rw [Matrix.vecMul_vecMul, hU, Matrix.vecMul_one])

/-! ### 5. Zero-Extension Stencil Equivalence and Exact Finite-Domain Conservation -/

/-- Homogeneous Dirichlet zero-extension of `u : Fin K → ℂ` to `ℤ → ℂ` (`0` outside `[0, K)`). -/
def zeroExtendDirichlet (K : ℕ) (u : Fin K → ℂ) (m : ℤ) : ℂ :=
  if hm : 0 ≤ m ∧ m < (K : ℤ) then u ⟨m.toNat, by omega⟩ else 0

theorem zeroExtendDirichlet_def (K : ℕ) (u : Fin K → ℂ) : zeroExtendDirichlet K u =
    fun m ↦ if hm : 0 ≤ m ∧ m < (K : ℤ) then u ⟨m.toNat, by omega⟩ else 0 := rfl

@[simp, grind =] theorem zeroExtendDirichlet_natCast (K : ℕ) (u : Fin K → ℂ) (k : Fin K) :
    zeroExtendDirichlet K u (k : ℤ) = u k := by
  simp [zeroExtendDirichlet_def, show 0 ≤ ((k : ℕ) : ℤ) ∧ ((k : ℕ) : ℤ) < (K : ℤ) from
    ⟨by positivity, by exact_mod_cast k.isLt⟩]

@[simp, grind =] theorem zeroExtendDirichlet_zero (K : ℕ) (m : ℤ) :
    zeroExtendDirichlet K 0 m = 0 := by simp [zeroExtendDirichlet_def]

/-- `zeroExtendDirichlet K u` vanishes at negative lattice indices `m < 0`. -/
theorem zeroExtendDirichlet_of_neg {K : ℕ} (u : Fin K → ℂ) {m : ℤ} (hm : m < 0) :
    zeroExtendDirichlet K u m = 0 := by
  simp [zeroExtendDirichlet_def, show ¬(0 ≤ m ∧ m < (K : ℤ)) by omega]

/-- `zeroExtendDirichlet K u` vanishes at lattice indices `m ≥ K`. -/
theorem zeroExtendDirichlet_of_le {K : ℕ} (u : Fin K → ℂ) {m : ℤ} (hm : (K : ℤ) ≤ m) :
    zeroExtendDirichlet K u m = 0 := by
  simp [zeroExtendDirichlet_def, show ¬(0 ≤ m ∧ m < (K : ℤ)) by omega]

private lemma zeroExtendDirichlet_eq_zero_of_not_mem {K : ℕ} (u : Fin K → ℂ) {m : ℤ}
    (hm : ¬(0 ≤ m ∧ m < (K : ℤ))) : zeroExtendDirichlet K u m = 0 :=
  (not_and_or.mp hm).elim (fun h0 ↦ zeroExtendDirichlet_of_neg u (not_le.mp h0))
    (fun hK ↦ zeroExtendDirichlet_of_le u (not_lt.mp hK))

private lemma summable_norm_sq_zeroExtendDirichlet (K : ℕ) (u : Fin K → ℂ) :
    Summable (fun m : ℤ ↦ ‖zeroExtendDirichlet K u m‖ ^ 2) :=
  summable_of_ne_finset_zero (s := Finset.Ico 0 (K : ℤ)) fun m hm ↦ by
    simp [zeroExtendDirichlet_eq_zero_of_not_mem u (by simpa [Finset.mem_Ico] using hm)]

private lemma tsum_support_fin (K : ℕ) (f : ℤ → ℝ)
    (hout : ∀ m : ℤ, ¬(0 ≤ m ∧ m < (K : ℤ)) → f m = 0) :
    (∑' m : ℤ, f m) = ∑ k : Fin K, f (k : ℤ) := by
  rw [tsum_eq_sum (s := Finset.Ico 0 (K : ℤ))
    fun m hm ↦ hout m (by simpa [Finset.mem_Ico] using hm)]
  refine Finset.sum_bij (fun m hm ↦ ⟨m.toNat, by rw [Finset.mem_Ico] at hm; omega⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun m₁ hm₁ m₂ hm₂ h ↦ ?_) (fun k _ ↦ ?_) (fun m hm ↦ ?_)
  · rw [Finset.mem_Ico] at hm₁ hm₂; have hval := congrArg Fin.val h; dsimp at hval; omega
  · exact ⟨(k : ℤ), Finset.mem_Ico.mpr ⟨by positivity, by exact_mod_cast k.isLt⟩, by simp⟩
  · rw [Finset.mem_Ico] at hm; exact congrArg f (Int.toNat_of_nonneg hm.1).symm

private lemma sum_ite_intCast_eq_zeroExtendDirichlet (K : ℕ) (u : Fin K → ℂ) (m : ℤ) :
    (∑ j : Fin K, if (j : ℤ) = m then u j else 0) = zeroExtendDirichlet K u m := by
  by_cases hm : 0 ≤ m ∧ m < (K : ℤ)
  · let j₀ : Fin K := ⟨m.toNat, by omega⟩
    have hj : ∀ j : Fin K, ((j : ℤ) = m) ↔ j = j₀ := fun j ↦
      ⟨fun h ↦ Fin.ext (by dsimp [j₀]; omega), fun h ↦ by subst h; dsimp [j₀]; omega⟩
    simp [zeroExtendDirichlet_def, hm, j₀, hj]
  · rw [zeroExtendDirichlet_eq_zero_of_not_mem u hm]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    split_ifs with h
    · exact (hm ⟨by omega, by omega⟩).elim
    · rfl

/-- Action of `delfourDirichletLaplacian K dx` at `k : Fin K` matches `delfourDiscreteLaplacian`
of `zeroExtendDirichlet K u` at `(k : ℤ)`. -/
theorem delfourDirichletLaplacian_mulVec_apply (K : ℕ) (dx : ℝ) (u : Fin K → ℂ) (k : Fin K) :
    (delfourDirichletLaplacian K dx *ᵥ u) k =
      delfourDiscreteLaplacian dx (zeroExtendDirichlet K u) (k : ℤ) := by
  simp only [Matrix.mulVec, dotProduct, delfourDirichletLaplacian_apply,
    Matrix.poissonTridiag_apply]
  have hterm : ∀ j : Fin K, -(1 / (dx ^ 2 : ℂ)) * ((if k.val = j.val then (2 : ℝ)
      else if k.val + 1 = j.val ∨ j.val + 1 = k.val then -1 else 0 : ℝ) : ℂ) * u j =
      -(1 / (dx ^ 2 : ℂ)) * (2 * (if (j : ℤ) = (k : ℤ) then u j else 0) -
        (if (j : ℤ) = (k : ℤ) + 1 then u j else 0) -
        (if (j : ℤ) = (k : ℤ) - 1 then u j else 0)) := fun j ↦ by
    split_ifs <;> first | omega | (push_cast; ring)
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_ite_intCast_eq_zeroExtendDirichlet, delfourDiscreteLaplacian_apply]; ring

/-- **Interior stencil equivalence**: `L_+ *ᵥ w = L_- *ᵥ u + F_u(w)` holds iff the zero-extended
profiles satisfy the Delfour–Fortin–Payre stencil equation at every interior node `k : Fin K`. -/
theorem delfourMatrixEq_iff_stencil (K : ℕ) (dt dx : ℝ) (v : Fin K → ℝ) (u w : Fin K → ℂ) :
    delfourLinearLhs K dt dx v *ᵥ w =
      delfourLinearRhs K dt dx v *ᵥ u + delfourCubicNonlinearity u w ↔
      ∀ k : Fin K,
        let U := zeroExtendDirichlet K u; let W := zeroExtendDirichlet K w
        Complex.I * ((W (k : ℤ) - U (k : ℤ)) / (dt : ℂ)) =
          -(1 / 4 : ℂ) *
            (delfourDiscreteLaplacian dx W (k : ℤ) + delfourDiscreteLaplacian dx U (k : ℤ)) +
          (((v k : ℝ) : ℂ) - (((‖W (k : ℤ)‖ ^ 2 + ‖U (k : ℤ)‖ ^ 2) / 2 : ℝ) : ℂ)) *
            ((W (k : ℤ) + U (k : ℤ)) / 2) := by
  rw [funext_iff]; refine forall_congr' fun k ↦ ?_
  simp only [delfourLinearLhs_def, delfourLinearRhs_def, Matrix.sub_mulVec, Matrix.add_mulVec,
    Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_diagonal, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, delfourDirichletLaplacian_mulVec_apply,
    delfourCubicNonlinearity_apply, zeroExtendDirichlet_natCast]
  rw [show Complex.I * ((w k - u k) / (dt : ℂ)) =
      (Complex.I / (dt : ℂ)) * w k - (Complex.I / (dt : ℂ)) * u k by
        rw [← mul_sub, div_mul_eq_mul_div, mul_div_assoc]]; push_cast
  exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩

/-- Finite-domain discrete mass `∑ k : Fin K, ‖u k‖ ^ 2 * dx`. -/
noncomputable def delfourFiniteMass {K : ℕ} (dx : ℝ) (u : Fin K → ℂ) : ℝ :=
  ∑ k : Fin K, ‖u k‖ ^ 2 * dx

theorem delfourFiniteMass_def {K : ℕ} (dx : ℝ) (u : Fin K → ℂ) :
    delfourFiniteMass dx u = ∑ k : Fin K, ‖u k‖ ^ 2 * dx := rfl

@[simp, grind =] theorem delfourFiniteMass_zero (K : ℕ) (dx : ℝ) :
    delfourFiniteMass dx (0 : Fin K → ℂ) = 0 := by simp [delfourFiniteMass_def]

/-- Finite-domain homogeneous Dirichlet interface gradient on `Fin (K + 1)`. -/
noncomputable def delfourFiniteGrad {K : ℕ} (dx : ℝ) (u : Fin K → ℂ) (j : Fin (K + 1)) : ℂ :=
  ((if h1 : j.val < K then u ⟨j.val, h1⟩ else 0) -
    (if h0 : 0 < j.val then u ⟨j.val - 1, by omega⟩ else 0)) / (dx : ℂ)

theorem delfourFiniteGrad_def {K : ℕ} (dx : ℝ) (u : Fin K → ℂ) :
    delfourFiniteGrad dx u = fun j : Fin (K + 1) ↦ ((if h1 : j.val < K then u ⟨j.val, h1⟩ else 0) -
      (if h0 : 0 < j.val then u ⟨j.val - 1, by omega⟩ else 0)) / (dx : ℂ) := rfl

@[simp, grind =] theorem delfourFiniteGrad_zero (K : ℕ) (dx : ℝ) (j : Fin (K + 1)) :
    delfourFiniteGrad dx (0 : Fin K → ℂ) j = 0 := by simp [delfourFiniteGrad_def]

private lemma delfourFiniteGrad_eq_discreteGrad_zeroExtend {K : ℕ} (dx : ℝ) (u : Fin K → ℂ)
    (j : Fin (K + 1)) :
    delfourFiniteGrad dx u j = delfourDiscreteGrad dx (zeroExtendDirichlet K u) ((j : ℤ) - 1) := by
  rw [delfourFiniteGrad_def, delfourDiscreteGrad_apply, sub_add_cancel]; dsimp only; congr 2
  · split_ifs with h1
    · exact (zeroExtendDirichlet_natCast K u ⟨j.val, h1⟩).symm
    · exact (zeroExtendDirichlet_of_le u (by omega)).symm
  · split_ifs with h0
    · rw [show ((j : ℕ) : ℤ) - 1 = ((⟨j.val - 1, by omega⟩ : Fin K) : ℤ) by dsimp; omega,
        zeroExtendDirichlet_natCast]
    · exact (zeroExtendDirichlet_of_neg u (by omega)).symm

/-- Finite-domain discrete kinetic energy `(1 / 4) * ∑ j : Fin (K + 1), ‖D^+ u_j‖ ^ 2 * dx`. -/
noncomputable def delfourFiniteKineticEnergy {K : ℕ} (dx : ℝ) (u : Fin K → ℂ) : ℝ :=
  (1 / 4) * ∑ j : Fin (K + 1), ‖delfourFiniteGrad dx u j‖ ^ 2 * dx

theorem delfourFiniteKineticEnergy_def {K : ℕ} (dx : ℝ) (u : Fin K → ℂ) :
    delfourFiniteKineticEnergy dx u =
      (1 / 4) * ∑ j : Fin (K + 1), ‖delfourFiniteGrad dx u j‖ ^ 2 * dx := rfl

@[simp, grind =] theorem delfourFiniteKineticEnergy_zero (K : ℕ) (dx : ℝ) :
    delfourFiniteKineticEnergy dx (0 : Fin K → ℂ) = 0 := by simp [delfourFiniteKineticEnergy_def]

/-- Finite-domain discrete potential energy `(1 / 2) * ∑ k : Fin K, v k * ‖u k‖ ^ 2 * dx`. -/
noncomputable def delfourFinitePotentialEnergy {K : ℕ} (v : Fin K → ℝ) (dx : ℝ)
    (u : Fin K → ℂ) : ℝ := (1 / 2) * ∑ k : Fin K, v k * ‖u k‖ ^ 2 * dx

theorem delfourFinitePotentialEnergy_def {K : ℕ} (v : Fin K → ℝ) (dx : ℝ) (u : Fin K → ℂ) :
    delfourFinitePotentialEnergy v dx u = (1 / 2) * ∑ k : Fin K, v k * ‖u k‖ ^ 2 * dx := rfl

@[simp, grind =] theorem delfourFinitePotentialEnergy_zero {K : ℕ} (v : Fin K → ℝ) (dx : ℝ) :
    delfourFinitePotentialEnergy v dx (0 : Fin K → ℂ) = 0 := by
  simp [delfourFinitePotentialEnergy_def]

/-- Finite-domain discrete quartic energy `(1 / 4) * ∑ k : Fin K, ‖u k‖ ^ 4 * dx`. -/
noncomputable def delfourFiniteQuarticEnergy {K : ℕ} (dx : ℝ) (u : Fin K → ℂ) : ℝ :=
  (1 / 4) * ∑ k : Fin K, ‖u k‖ ^ 4 * dx

theorem delfourFiniteQuarticEnergy_def {K : ℕ} (dx : ℝ) (u : Fin K → ℂ) :
    delfourFiniteQuarticEnergy dx u = (1 / 4) * ∑ k : Fin K, ‖u k‖ ^ 4 * dx := rfl

@[simp, grind =] theorem delfourFiniteQuarticEnergy_zero (K : ℕ) (dx : ℝ) :
    delfourFiniteQuarticEnergy dx (0 : Fin K → ℂ) = 0 := by simp [delfourFiniteQuarticEnergy_def]

/-- Finite-domain total discrete energy matching `delfourEnergy` of `zeroExtendDirichlet K u`. -/
noncomputable def delfourFiniteEnergy {K : ℕ} (v : Fin K → ℝ) (dx : ℝ) (u : Fin K → ℂ) : ℝ :=
  delfourFiniteKineticEnergy dx u + delfourFinitePotentialEnergy v dx u -
    delfourFiniteQuarticEnergy dx u

theorem delfourFiniteEnergy_def {K : ℕ} (v : Fin K → ℝ) (dx : ℝ) (u : Fin K → ℂ) :
    delfourFiniteEnergy v dx u = delfourFiniteKineticEnergy dx u +
      delfourFinitePotentialEnergy v dx u - delfourFiniteQuarticEnergy dx u := rfl

@[simp, grind =] theorem delfourFiniteEnergy_zero {K : ℕ} (v : Fin K → ℝ) (dx : ℝ) :
    delfourFiniteEnergy v dx (0 : Fin K → ℂ) = 0 := by simp [delfourFiniteEnergy_def]

/-- Compatibility of `delfourMass` on `zeroExtendDirichlet K u` with `delfourFiniteMass`. -/
theorem delfourMass_zeroExtendDirichlet (K : ℕ) (dx : ℝ) (u : Fin K → ℂ) :
    delfourMass dx (zeroExtendDirichlet K u) = delfourFiniteMass dx u := by
  rw [delfourMass_def, delfourFiniteMass_def,
    tsum_support_fin K _ fun m hm ↦ by simp [zeroExtendDirichlet_eq_zero_of_not_mem u hm]]
  exact Finset.sum_congr rfl fun k _ ↦ by simp

private lemma sum_norm_delfourFiniteGrad_sq_eq_tsum (K : ℕ) (dx : ℝ) (u : Fin K → ℂ) :
    (∑ j : Fin (K + 1), ‖delfourFiniteGrad dx u j‖ ^ 2) =
      ∑' m : ℤ, ‖delfourDiscreteGrad dx (zeroExtendDirichlet K u) m‖ ^ 2 := by
  symm; rw [← (Equiv.subRight (1 : ℤ)).tsum_eq]
  change (∑' n : ℤ, ‖delfourDiscreteGrad dx (zeroExtendDirichlet K u) (n - 1)‖ ^ 2) = _
  rw [tsum_support_fin (K + 1) _ fun n hn ↦ by
    rcases not_and_or.mp hn with h0 | hK1
    · rw [delfourDiscreteGrad_apply, sub_add_cancel, zeroExtendDirichlet_of_neg u (not_le.mp h0),
        zeroExtendDirichlet_of_neg u (by omega)]; simp
    · rw [delfourDiscreteGrad_apply, sub_add_cancel, zeroExtendDirichlet_of_le u (by omega),
        zeroExtendDirichlet_of_le u (by omega)]; simp]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [delfourFiniteGrad_eq_discreteGrad_zeroExtend]

/-- `delfourKineticEnergy` of `zeroExtendDirichlet K u` equals `delfourFiniteKineticEnergy dx u`. -/
theorem delfourKineticEnergy_zeroExtendDirichlet (K : ℕ) (dx : ℝ) (u : Fin K → ℂ) :
    delfourKineticEnergy dx (zeroExtendDirichlet K u) = delfourFiniteKineticEnergy dx u := by
  rw [delfourKineticEnergy_def, delfourFiniteKineticEnergy_def, tsum_mul_right,
    ← Finset.sum_mul, sum_norm_delfourFiniteGrad_sq_eq_tsum]

/-- `delfourEnergy` on `zeroExtendDirichlet K u` matches `delfourFiniteEnergy` on `V (k * dx)`. -/
theorem delfourEnergy_zeroExtendDirichlet (K : ℕ) (V : ℝ → ℝ) (dx : ℝ) (u : Fin K → ℂ) :
    delfourEnergy V dx (zeroExtendDirichlet K u) =
      delfourFiniteEnergy (fun k : Fin K ↦ V (((k : ℤ) : ℝ) * dx)) dx u := by
  rw [delfourEnergy_def, delfourFiniteEnergy_def, delfourKineticEnergy_zeroExtendDirichlet,
    delfourPotentialEnergy_def, delfourFinitePotentialEnergy_def,
    tsum_support_fin K _ fun m hm ↦ by simp [zeroExtendDirichlet_eq_zero_of_not_mem u hm],
    delfourQuarticEnergy_def, delfourFiniteQuarticEnergy_def,
    tsum_support_fin K _ fun m hm ↦ by simp [zeroExtendDirichlet_eq_zero_of_not_mem u hm]]
  simp

/-- **Exact finite-domain mass conservation** for Dirichlet Crank–Nicolson steps (`dt ≠ 0`). -/
theorem delfourFiniteMass_eq_of_matrixEq {K : ℕ} {dt dx : ℝ} {v : Fin K → ℝ} {u w : Fin K → ℂ}
    (hdt : dt ≠ 0) (hmat : delfourLinearLhs K dt dx v *ᵥ w =
      delfourLinearRhs K dt dx v *ᵥ u + delfourCubicNonlinearity u w) :
    delfourFiniteMass dx w = delfourFiniteMass dx u := by
  let U := zeroExtendDirichlet K u; let W := zeroExtendDirichlet K w
  have hst := (delfourMatrixEq_iff_stencil K dt dx v u w).mp hmat
  have hts := tsum_support_fin K (fun m : ℤ ↦ (-(1 / 4 : ℂ) * (delfourDiscreteLaplacian dx W m +
    delfourDiscreteLaplacian dx U m) * conj (W m + U m)).im) fun m hm ↦ by
      simp only [U, W, zeroExtendDirichlet_eq_zero_of_not_mem w hm,
        zeroExtendDirichlet_eq_zero_of_not_mem u hm, add_zero, map_zero, mul_zero, Complex.zero_im]
  have hsum_fin : (∑ k : Fin K, (‖w k‖ ^ 2 - ‖u k‖ ^ 2) / dt) = 0 := by
    simp_rw [show ∀ k : Fin K, (‖w k‖ ^ 2 - ‖u k‖ ^ 2) / dt =
        (-(1 / 4 : ℂ) * (delfourDiscreteLaplacian dx W (k : ℤ) +
          delfourDiscreteLaplacian dx U (k : ℤ)) * conj (W (k : ℤ) + U (k : ℤ))).im from fun k ↦ by
      have hk := congrArg (fun z ↦ (z * conj (W (k : ℤ) + U (k : ℤ))).im) (hst k)
      rw [show (Complex.I * ((W (k : ℤ) - U (k : ℤ)) / (dt : ℂ)) *
          conj (W (k : ℤ) + U (k : ℤ))).im = (‖w k‖ ^ 2 - ‖u k‖ ^ 2) / dt by
            simpa [U, W] using im_delfourTimeDiff_mul_conj_add dt U W (k : ℤ),
        add_mul, Complex.add_im, im_delfourPotNonlin_mul_conj_add (fun _ ↦ v k) dx U W (k : ℤ),
        add_zero] at hk
      exact hk, ← hts]
    exact tsum_im_delfourDiscreteLaplacian_mul_conj_add dx
      (summable_norm_sq_zeroExtendDirichlet K u) (summable_norm_sq_zeroExtendDirichlet K w)
  rw [← Finset.sum_div, div_eq_zero_iff] at hsum_fin
  refine hsum_fin.elim (fun hdiff ↦ ?_) (fun hdt0 ↦ (hdt hdt0).elim)
  rw [Finset.sum_sub_distrib] at hdiff
  rw [delfourFiniteMass_def, delfourFiniteMass_def, ← Finset.sum_mul, ← Finset.sum_mul,
    sub_eq_zero.mp hdiff]

/-- **Exact finite-domain energy conservation** for homogeneous Dirichlet Crank–Nicolson steps. -/
theorem delfourFiniteEnergy_eq_of_matrixEq {K : ℕ} {dt dx : ℝ} {v : Fin K → ℝ} {u w : Fin K → ℂ}
    (hmat : delfourLinearLhs K dt dx v *ᵥ w =
      delfourLinearRhs K dt dx v *ᵥ u + delfourCubicNonlinearity u w) :
    delfourFiniteEnergy v dx w = delfourFiniteEnergy v dx u := by
  let U := zeroExtendDirichlet K u; let W := zeroExtendDirichlet K w
  have hst := (delfourMatrixEq_iff_stencil K dt dx v u w).mp hmat
  have hsum0 : (∑ k : Fin K, (-(1 / 4 : ℂ) * (delfourDiscreteLaplacian dx W (k : ℤ) +
        delfourDiscreteLaplacian dx U (k : ℤ)) * conj (W (k : ℤ) - U (k : ℤ))).re) +
      (∑ k : Fin K, ((1 / 2) * v k * (‖w k‖ ^ 2 - ‖u k‖ ^ 2) -
        (1 / 4) * (‖w k‖ ^ 4 - ‖u k‖ ^ 4))) = 0 := by
    rw [← Finset.sum_add_distrib, Finset.sum_eq_zero fun k _ ↦ ?_]
    have hk := congrArg (fun z ↦ (z * conj (W (k : ℤ) - U (k : ℤ))).re)
      (hst k : Complex.I * ((W (k : ℤ) - U (k : ℤ)) / (dt : ℂ)) = _)
    rw [re_delfourTimeDiff_mul_conj_sub dt U W (k : ℤ), add_mul, Complex.add_re,
      re_delfourPotNonlin_mul_conj_sub (fun _ ↦ v k) dx U W (k : ℤ)] at hk
    simpa only [U, W, zeroExtendDirichlet_natCast] using hk.symm
  have hts := tsum_support_fin K (fun m : ℤ ↦ (-(1 / 4 : ℂ) * (delfourDiscreteLaplacian dx W m +
    delfourDiscreteLaplacian dx U m) * conj (W m - U m)).re) fun m hm ↦ by
      simp only [U, W, zeroExtendDirichlet_eq_zero_of_not_mem w hm,
        zeroExtendDirichlet_eq_zero_of_not_mem u hm, sub_self, map_zero, mul_zero, Complex.zero_re]
  have hU := summable_norm_sq_zeroExtendDirichlet K u
  have hW := summable_norm_sq_zeroExtendDirichlet K w
  rw [← hts, tsum_re_delfourDiscreteLaplacian_mul_conj_sub dx hU hW,
    (summable_norm_delfourDiscreteGrad_sq dx hW).tsum_sub
      (summable_norm_delfourDiscreteGrad_sq dx hU),
    ← sum_norm_delfourFiniteGrad_sq_eq_tsum, ← sum_norm_delfourFiniteGrad_sq_eq_tsum,
    show (∑ k : Fin K, ((1 / 2) * v k * (‖w k‖ ^ 2 - ‖u k‖ ^ 2) -
        (1 / 4) * (‖w k‖ ^ 4 - ‖u k‖ ^ 4))) =
      (1 / 2) * ((∑ k : Fin K, v k * ‖w k‖ ^ 2) - ∑ k : Fin K, v k * ‖u k‖ ^ 2) -
      (1 / 4) * ((∑ k : Fin K, ‖w k‖ ^ 4) - ∑ k : Fin K, ‖u k‖ ^ 4) by
        simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring] at hsum0
  have hmul := congrArg (· * dx) hsum0
  simp only [delfourFiniteEnergy_def, delfourFiniteKineticEnergy_def,
    delfourFinitePotentialEnergy_def, delfourFiniteQuarticEnergy_def, ← Finset.sum_mul]; linarith

/-! ### 6. Non-Vacuity and Hypothesis-Sharpness Witnesses -/

/-- Nontrivial stationary plane-wave positive witness on `ℤ` (`u = v = 1` with `V = 1`). -/
theorem isDelfourNLSStep_const_one (dt dx : ℝ) :
    IsDelfourNLSStep (fun _ ↦ 1) dt dx (fun _ ↦ 1) (fun _ ↦ 1) := fun _ ↦ by
  simp only [delfourDiscreteLaplacian_apply, norm_one]; ring_nf

/-- Negative witness on `ℤ`: `u = v = 1` fails `IsDelfourNLSStep` when `V = 0` and `dt = dx = 1`. -/
theorem not_isDelfourNLSStep_zero_pot_const_one :
    ¬ IsDelfourNLSStep 0 1 1 (fun _ ↦ 1) (fun _ ↦ 1) := fun h ↦ by
  have h0 := h 0; simp only [Pi.zero_apply, delfourDiscreteLaplacian_apply, norm_one] at h0
  have hre := congrArg Complex.re h0; norm_num at hre

/-- Active compactly supported non-stationary `ℓ²(ℤ)` witness `(u, v)` with `u ≠ v`,
`delfourMass 1 u = delfourMass 1 v = 9 / 8`, and `IsDelfourNLSStep 0 1 1 u v`. -/
theorem exists_nontrivial_l2_isDelfourNLSStep :
    ∃ u v : ℤ → ℂ, u ≠ v ∧ Summable (fun m : ℤ ↦ ‖u m‖ ^ 2) ∧ Summable (fun m : ℤ ↦ ‖v m‖ ^ 2) ∧
      IsDelfourNLSStep 0 1 1 u v ∧ delfourMass 1 u = 9 / 8 ∧ delfourMass 1 v = 9 / 8 := by
  let u : ℤ → ℂ := fun m ↦ if m = 0 then 1 else if m = 1 ∨ m = -1 then -(Complex.I / 4) else 0
  let v : ℤ → ℂ := fun m ↦ if m = 0 then 1 else if m = 1 ∨ m = -1 then Complex.I / 4 else 0
  have hout : ∀ (w : ℤ → ℂ) (c : ℂ),
      (∀ m, w m = if m = 0 then 1 else if m = 1 ∨ m = -1 then c else 0) →
      ∀ m ∉ ({-1, 0, 1} : Finset ℤ), w m = 0 := fun w c hw m hm ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
    rw [hw]; simp [hm.2.1, hm.2.2, hm.1]
  have hne : u ≠ v := fun huv ↦ by
    have h1 := congrArg Complex.im (congr_fun huv 1); simp [u, v] at h1; norm_num at h1
  have hsum_u : Summable (fun m : ℤ ↦ ‖u m‖ ^ 2) :=
    summable_of_ne_finset_zero (s := {-1, 0, 1}) fun m hm ↦ by simp [hout u _ (fun _ ↦ rfl) m hm]
  have hsum_v : Summable (fun m : ℤ ↦ ‖v m‖ ^ 2) :=
    summable_of_ne_finset_zero (s := {-1, 0, 1}) fun m hm ↦ by simp [hout v _ (fun _ ↦ rfl) m hm]
  have hstep : IsDelfourNLSStep 0 1 1 u v := fun m ↦ by
    have hw : ∀ k : ℤ, v k + u k = if k = 0 then 2 else 0 := fun k ↦ by
      dsimp [u, v]; rcases eq_or_ne k 0 with rfl | hk0
      · norm_num
      · by_cases hk1 : k = 1 ∨ k = -1 <;> simp [hk0, hk1]
    have hd : v m - u m = if m = 1 ∨ m = -1 then Complex.I / 2 else 0 := by
      dsimp [u, v]; rcases eq_or_ne m 0 with rfl | hm0
      · simp
      · by_cases hm1 : m = 1 ∨ m = -1
        · simp [hm0, hm1]; ring
        · simp [hm0, hm1]
    rw [Pi.zero_apply, delfourDiscreteLaplacian_apply, delfourDiscreteLaplacian_apply,
      Complex.ofReal_one, one_pow, div_one, div_one, div_one,
      show (v (m + 1) - 2 * v m + v (m - 1)) + (u (m + 1) - 2 * u m + u (m - 1)) =
        (v (m + 1) + u (m + 1)) - 2 * (v m + u m) + (v (m - 1) + u (m - 1)) by ring,
      hw (m + 1), hw m, hw (m - 1), hd]
    rcases eq_or_ne m 0 with rfl | hm0
    · simp [u, v]; norm_num
    · by_cases hm1 : m = 1 ∨ m = -1
      · rcases hm1 with rfl | rfl <;> (simp; ring_nf; rw [Complex.I_sq]; norm_num)
      · simp [hm0, show m ≠ 1 by omega, show m ≠ -1 by omega,
          show m + 1 ≠ 0 by omega, show m - 1 ≠ 0 by omega]
  have hmass_u : delfourMass 1 u = 9 / 8 := by
    rw [delfourMass_def, tsum_eq_sum (s := ({-1, 0, 1} : Finset ℤ))
      fun m hm ↦ by simp [hout u _ (fun _ ↦ rfl) m hm],
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    have hnI : ‖-(Complex.I / 4)‖ = 1 / 4 := by rw [norm_neg, norm_div, Complex.norm_I]; norm_num
    change ‖-(Complex.I / 4)‖ ^ 2 * 1 + (‖(1 : ℂ)‖ ^ 2 * 1 + ‖-(Complex.I / 4)‖ ^ 2 * 1) = 9 / 8
    rw [hnI, norm_one]; norm_num
  exact ⟨u, v, hne, hsum_u, hsum_v, hstep, hmass_u,
    (delfourMass_step_eq one_ne_zero hsum_u hsum_v hstep).trans hmass_u⟩

/-- Positive matrix-invertibility witness on `Fin 2`. -/
theorem isUnit_delfourLinearLhs_two : IsUnit (delfourLinearLhs 2 1 1 0) :=
  isUnit_delfourLinearLhs 2 one_ne_zero 1 0

/-- Negative matrix-invertibility witness on `Fin 2` when the imaginary shift vanishes. -/
theorem not_isUnit_zero_smul_one_add_zero_fin2 :
    ¬ IsUnit ((0 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + 0) := by
  rw [zero_smul, zero_add, Matrix.isUnit_iff_isUnit_det, Matrix.det_zero]; exact not_isUnit_zero

/-- Nontrivial stationary fixed-point witness on `Fin 2` (`u = (1, 1)` at `v = 1 / 2`). -/
theorem delfourPicardStep_two_const_one :
    delfourPicardStep 2 1 1 (fun _ ↦ 1 / 2) (fun _ ↦ 1) (fun _ ↦ 1) = (fun _ ↦ 1) := by
  rw [delfourPicardStep_fixedPoint_iff 2 one_ne_zero, delfourMatrixEq_iff_stencil]; intro k
  fin_cases k <;> (simp [delfourDiscreteLaplacian_apply, zeroExtendDirichlet_def]; norm_num)

end NumericalAnalysis
