module

public import PaperLib.Analysis.NonlinearKineticDecoupling.VelocityDispersion
public import PaperLib.Analysis.ParabolicCauchyRegularity.WeightedSobolev
public import Mathlib.Algebra.Order.Ring.WithTop
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Relativistic Velocity Map, Jacobian Asymptotics, and Interpolated Determinant Bounds

Relativistic momentum-to-velocity map $v_c(p) = p / \gamma_c(p)$ for speed of light
$c \in [1, \infty]$ modeled via `WithTop ℝ` ($c = \infty$ as `⊤`), Lorentz factor
$\gamma_c(p) = \sqrt{1 + c^{-2} \|p\|^2}$, inverse map $v_c^{-1}$ on the open ball $B_c(0)$,
compatibility bridges at $c = 1$ with `MeasureTheory.lorentzFactor`,
`MeasureTheory.relativisticVelocity`, and `MeasureTheory.relativisticVelocityEquivBall`,
Fréchet derivative $\mathbb{A}_c(p) = D v_c(p)$ and second derivative $D \mathbb{A}_c(p)$,
uniform non-relativistic and large-momentum asymptotic bounds, interpolated velocity map
$v_{c,\theta}(p) = \theta v_c(p) + (1 - \theta) p$ with spectral symmetry, general-$d$ and
$\mathbb{R}^3$ determinant identities and lower bounds
$\det D v_{c,\theta}(p) \ge \gamma_c(p)^{-(d+2)}$, strict monotonicity and global injectivity
for $\theta \in [0, 1]$, and concrete witnesses for $c = 1$, $c = 2$, and $c = \infty$.

## Main declarations

- Speed and Lorentz factor: `invSpeedSq`, `invSpeedSq_coe`, `invSpeedSq_top`, `invSpeedSq_one`,
  `invSpeedSq_nonneg`, `invSpeedSq_le_one`, `lorentzFactor`, `one_le_lorentzFactor`,
  `lorentzFactor_pos`, `lorentzFactor_sq`, `lorentzFactor_top`, `lorentzFactor_le_japaneseBracket`,
  `lorentzFactor_one_eq_measureTheory`.
- Velocity, range, and inverse: `relativisticVelocity`, `velocityRange`, `relativisticVelocityInv`,
  `isOpen_velocityRange`, `relativisticVelocity_mem_velocityRange`,
  `relativisticVelocityInv_relativisticVelocity`, `relativisticVelocity_relativisticVelocityInv`,
  `relativisticVelocity_one_eq_measureTheory`, `velocityRange_one_eq_ball`,
  `relativisticVelocityInv_one_eq_measureTheory`, `relativisticJacobian_one_eq_fderiv`.
- Jacobian and smoothness: `relativisticJacobian`, `hasFDerivAt_relativisticVelocity`,
  `contDiff_lorentzFactor`, `contDiff_relativisticVelocity`, `contDiff_relativisticJacobian`,
  `fderiv_relativisticJacobian_apply`.
- Asymptotic bounds: `norm_relativisticVelocity_sub_le`,
  `norm_relativisticJacobian_sub_inv_lorentz_le`, `norm_relativisticJacobian_sub_id_le`,
  `norm_relativisticJacobian_le`, `norm_fderiv_relativisticJacobian_le`,
  `abs_lorentzFactor_sub_le`, `norm_relativisticJacobian_sub_le`.
- Interpolated velocity, determinant, and injectivity: `interpVelocity`, `interpVelocityDeriv`,
  `hasFDerivAt_interpVelocity`, `contDiff_interpVelocity`, `isSymmetric_interpVelocityDeriv`,
  `interpVelocityDeriv_apply_self`, `interpVelocityDeriv_apply_ortho`,
  `det_interpVelocityDeriv_eq_of_finrank_pos`, `det_interpVelocityDeriv_eq`,
  `inv_lorentzFactor_pow_le_det_interpVelocityDeriv`,
  `inv_lorentzFactor_pow_five_le_det_interpVelocityDeriv`,
  `strictMono_inner_interpVelocity`, `injective_interpVelocity`,
  `hasFDerivAt_relativisticVelocityInv`, `det_fderiv_relativisticVelocityInv_eq_of_finrank_pos`,
  `det_fderiv_relativisticVelocityInv_eq`.
- Witnesses: `relativisticVelocity_witness_one`, `relativisticVelocity_witness_two`,
  `relativisticVelocity_witness_top`.

## References

* Younghun Hong, Stephen Pankavich, *The non-relativistic limit of scattering states for the
  Vlasov equation with short-range interaction potentials*, arXiv:2509.08072 (2025) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

namespace KineticTransport

open Filter Metric Set Topology
open scoped ContDiff InnerProductSpace RealInnerProductSpace

/-! ### 1. Inverse Speed Squared and Lorentz Factor -/

section LorentzFactor

/-- Inverse squared speed of light $c^{-2}$ for $c \in \mathbb{R} \cup \{\infty\}$, vanishing at
$c = \infty$ (`⊤`). -/
def invSpeedSq (c : WithTop ℝ) : ℝ := match c with | ⊤ => 0 | (r : ℝ) => r⁻¹ ^ 2

/-- Definitional unfolding of `invSpeedSq`. -/
lemma invSpeedSq_def (c : WithTop ℝ) :
    invSpeedSq c = match c with | ⊤ => 0 | (r : ℝ) => r⁻¹ ^ 2 := rfl

@[simp, grind =] lemma invSpeedSq_coe (r : ℝ) : invSpeedSq (r : WithTop ℝ) = r⁻¹ ^ 2 := rfl

@[simp, grind =] lemma invSpeedSq_top : invSpeedSq ⊤ = 0 := rfl

@[simp, grind =] lemma invSpeedSq_one : invSpeedSq (1 : WithTop ℝ) = 1 := by
  rw [← WithTop.coe_one, invSpeedSq_coe, inv_one, one_pow]

/-- Nonnegativity of $c^{-2}$ for every $c \in \mathbb{R} \cup \{\infty\}$. -/
lemma invSpeedSq_nonneg (c : WithTop ℝ) : 0 ≤ invSpeedSq c := by
  cases c with | top => simp | coe r => simp only [invSpeedSq_coe]; positivity

/-- Unit upper bound $c^{-2} \le 1$ when $1 \le c$. -/
lemma invSpeedSq_le_one {c : WithTop ℝ} (hc : (1 : WithTop ℝ) ≤ c) : invSpeedSq c ≤ 1 := by
  cases c with
  | top => simp
  | coe r =>
    rw [← WithTop.coe_one, WithTop.coe_le_coe] at hc; rw [invSpeedSq_coe]
    have hr0 : 0 < r := zero_lt_one.trans_le hc; have hinv : r⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hc
    nlinarith [inv_nonneg.mpr hr0.le]

private lemma sqrt_invSpeedSq_le_one {c : WithTop ℝ} (hc : (1 : WithTop ℝ) ≤ c) :
    Real.sqrt (invSpeedSq c) ≤ 1 := Real.sqrt_le_one.mpr (invSpeedSq_le_one hc)

variable {E : Type*} [NormedAddCommGroup E]

/-- Relativistic Lorentz factor $\gamma_c(p) = \sqrt{1 + c^{-2} \|p\|^2}$. -/
def lorentzFactor (c : WithTop ℝ) (p : E) : ℝ := Real.sqrt (1 + invSpeedSq c * ‖p‖ ^ 2)

/-- Functional definition of `lorentzFactor`. -/
lemma lorentzFactor_def (c : WithTop ℝ) :
    lorentzFactor (E := E) c = fun p ↦ Real.sqrt (1 + invSpeedSq c * ‖p‖ ^ 2) := rfl

@[simp, grind =] lemma lorentzFactor_apply (c : WithTop ℝ) (p : E) :
    lorentzFactor c p = Real.sqrt (1 + invSpeedSq c * ‖p‖ ^ 2) := rfl

@[grind =] lemma lorentzFactor_zero (c : WithTop ℝ) : lorentzFactor c (0 : E) = 1 := by simp

@[grind =] lemma lorentzFactor_top (p : E) : lorentzFactor ⊤ p = 1 := by simp

@[grind =] lemma lorentzFactor_neg (c : WithTop ℝ) (p : E) :
    lorentzFactor c (-p) = lorentzFactor c p := by simp

/-- Bridge at $c = 1$ with `MeasureTheory.lorentzFactor`. -/
theorem lorentzFactor_one_eq_measureTheory (p : E) :
    lorentzFactor (1 : WithTop ℝ) p = MeasureTheory.lorentzFactor p := by
  simp [lorentzFactor_apply, MeasureTheory.lorentzFactor_def]

/-- Lower bound $1 \le \gamma_c(p)$. -/
lemma one_le_lorentzFactor (c : WithTop ℝ) (p : E) : 1 ≤ lorentzFactor c p := by
  rw [lorentzFactor_apply, Real.one_le_sqrt]
  exact le_add_of_nonneg_right (mul_nonneg (invSpeedSq_nonneg c) (sq_nonneg ‖p‖))

/-- Strict positivity $0 < \gamma_c(p)$. -/
lemma lorentzFactor_pos (c : WithTop ℝ) (p : E) : 0 < lorentzFactor c p :=
  zero_lt_one.trans_le (one_le_lorentzFactor c p)

/-- Squared Lorentz factor identity $\gamma_c(p)^2 = 1 + c^{-2} \|p\|^2$. -/
lemma lorentzFactor_sq (c : WithTop ℝ) (p : E) :
    lorentzFactor c p ^ 2 = 1 + invSpeedSq c * ‖p‖ ^ 2 :=
  Real.sq_sqrt (add_nonneg zero_le_one (mul_nonneg (invSpeedSq_nonneg c) (sq_nonneg ‖p‖)))

/-- Domination of the Lorentz factor by the Japanese bracket $\gamma_c(p) \le \langle p \rangle$
whenever $1 \le c$. -/
lemma lorentzFactor_le_japaneseBracket {c : WithTop ℝ} (hc : (1 : WithTop ℝ) ≤ c) (p : E) :
    lorentzFactor c p ≤ TauCeti.PDE.japaneseBracket p := by
  rw [lorentzFactor_apply, TauCeti.PDE.japaneseBracket_apply]
  refine Real.sqrt_le_sqrt ?_; have ha := invSpeedSq_le_one hc; nlinarith [sq_nonneg ‖p‖]

private lemma inv_lorentzFactor_le_one (c : WithTop ℝ) (p : E) : (lorentzFactor c p)⁻¹ ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_lorentzFactor c p)

private lemma sqrt_invSpeedSq_mul_norm_le_lorentzFactor (c : WithTop ℝ) (p : E) :
    Real.sqrt (invSpeedSq c) * ‖p‖ ≤ lorentzFactor c p := by
  have hsq : (Real.sqrt (invSpeedSq c) * ‖p‖) ^ 2 ≤ lorentzFactor c p ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (invSpeedSq_nonneg c), lorentzFactor_sq]
    exact le_add_of_nonneg_left zero_le_one
  exact (abs_le_of_sq_le_sq' hsq (lorentzFactor_pos c p).le).2

end LorentzFactor

/-! ### 2. Relativistic Velocity, Range Ball, and Inverse Map -/

section VelocityMap

variable {E : Type*} [NormedAddCommGroup E]

/-- Open velocity range $B_c(0) = \{q \in E : \|q\| < c\}$ for finite $c$, and $E$ for
$c = \infty$. -/
def velocityRange (c : WithTop ℝ) : Set E :=
  match c with | ⊤ => Set.univ | (r : ℝ) => Metric.ball 0 r

/-- Definitional unfolding of `velocityRange`. -/
lemma velocityRange_def (c : WithTop ℝ) :
    velocityRange (E := E) c = match c with | ⊤ => Set.univ | (r : ℝ) => Metric.ball 0 r := rfl

@[simp, grind =] lemma velocityRange_coe (r : ℝ) :
    velocityRange (E := E) (r : WithTop ℝ) = Metric.ball 0 r := rfl

@[simp, grind =] lemma velocityRange_top : velocityRange (E := E) ⊤ = Set.univ := rfl

/-- Bridge at $c = 1$: `velocityRange 1` is the open unit ball `Metric.ball 0 1`. -/
theorem velocityRange_one_eq_ball :
    velocityRange (E := E) (1 : WithTop ℝ) = Metric.ball (0 : E) 1 := by
  rw [← WithTop.coe_one, velocityRange_coe]

/-- Openness of `velocityRange c` for every $c \in \mathbb{R} \cup \{\infty\}$. -/
lemma isOpen_velocityRange (c : WithTop ℝ) : IsOpen (velocityRange (E := E) c) := by
  cases c with | top => simp [isOpen_univ] | coe r => simp [Metric.isOpen_ball]

private lemma one_sub_invSpeedSq_mul_norm_sq_pos {c : WithTop ℝ} {q : E}
    (hq : q ∈ velocityRange c) : 0 < 1 - invSpeedSq c * ‖q‖ ^ 2 := by
  cases c with
  | top => simp
  | coe r =>
    rw [velocityRange_coe, Metric.mem_ball, dist_zero_right] at hq
    have hr0 : 0 < r := (norm_nonneg q).trans_lt hq; rw [invSpeedSq_coe]
    have h1 : (r⁻¹ * ‖q‖) ^ 2 < 1 ^ 2 :=
      pow_lt_pow_left₀ (by rwa [inv_mul_lt_iff₀ hr0, mul_one]) (by positivity) two_ne_zero
    linarith

variable [NormedSpace ℝ E]

/-- Relativistic velocity $v_c(p) = \gamma_c(p)^{-1} p$. -/
def relativisticVelocity (c : WithTop ℝ) (p : E) : E := (lorentzFactor c p)⁻¹ • p

/-- Functional definition of `relativisticVelocity`. -/
lemma relativisticVelocity_def (c : WithTop ℝ) :
    relativisticVelocity (E := E) c = fun p ↦ (lorentzFactor c p)⁻¹ • p := rfl

@[simp, grind =] lemma relativisticVelocity_apply (c : WithTop ℝ) (p : E) :
    relativisticVelocity c p = (lorentzFactor c p)⁻¹ • p := rfl

@[grind =] lemma relativisticVelocity_zero (c : WithTop ℝ) :
    relativisticVelocity c (0 : E) = 0 := by simp

@[grind =] lemma relativisticVelocity_top (p : E) : relativisticVelocity ⊤ p = p := by simp

@[grind =] lemma relativisticVelocity_neg (c : WithTop ℝ) (p : E) :
    relativisticVelocity c (-p) = -relativisticVelocity c p := by simp

/-- Bridge at $c = 1$ with `MeasureTheory.relativisticVelocity`. -/
theorem relativisticVelocity_one_eq_measureTheory (p : E) :
    relativisticVelocity (1 : WithTop ℝ) p = MeasureTheory.relativisticVelocity p := by
  simp [relativisticVelocity_apply, MeasureTheory.relativisticVelocity_def,
    MeasureTheory.lorentzFactor_def]

/-- Inverse relativistic velocity $v_c^{-1}(q) = (1 - c^{-2} \|q\|^2)^{-1/2} q$. -/
def relativisticVelocityInv (c : WithTop ℝ) (q : E) : E :=
  (Real.sqrt (1 - invSpeedSq c * ‖q‖ ^ 2))⁻¹ • q

/-- Functional definition of `relativisticVelocityInv`. -/
lemma relativisticVelocityInv_def (c : WithTop ℝ) :
    relativisticVelocityInv (E := E) c =
      fun q ↦ (Real.sqrt (1 - invSpeedSq c * ‖q‖ ^ 2))⁻¹ • q := rfl

@[simp, grind =] lemma relativisticVelocityInv_apply (c : WithTop ℝ) (q : E) :
    relativisticVelocityInv c q = (Real.sqrt (1 - invSpeedSq c * ‖q‖ ^ 2))⁻¹ • q := rfl

@[grind =] lemma relativisticVelocityInv_zero (c : WithTop ℝ) :
    relativisticVelocityInv c (0 : E) = 0 := by simp

@[grind =] lemma relativisticVelocityInv_top (q : E) :
    relativisticVelocityInv ⊤ q = q := by simp

@[grind =] lemma relativisticVelocityInv_neg (c : WithTop ℝ) (q : E) :
    relativisticVelocityInv c (-q) = -relativisticVelocityInv c q := by simp

/-- Bridge at $c = 1$ with `MeasureTheory.relativisticVelocityEquivBall.symm`. -/
theorem relativisticVelocityInv_one_eq_measureTheory {q : E} (hq : q ∈ Metric.ball (0 : E) 1) :
    relativisticVelocityInv (1 : WithTop ℝ) q =
      MeasureTheory.relativisticVelocityEquivBall.symm ⟨q, hq⟩ := by
  simp [relativisticVelocityInv_apply]

/-- Subluminality of the relativistic velocity: $v_c(p) \in B_c(0)$ for $1 \le c$. -/
theorem relativisticVelocity_mem_velocityRange {c : WithTop ℝ} (hc : (1 : WithTop ℝ) ≤ c)
    (p : E) : relativisticVelocity c p ∈ velocityRange c := by
  cases c with
  | top => simp
  | coe r =>
    rw [← WithTop.coe_one, WithTop.coe_le_coe] at hc
    have hr0 : 0 < r := zero_lt_one.trans_le hc; have hγ := lorentzFactor_pos (r : WithTop ℝ) p
    rw [velocityRange_coe, Metric.mem_ball, dist_zero_right, relativisticVelocity_apply,
      norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hγ.le), inv_mul_lt_iff₀ hγ]
    refine lt_of_pow_lt_pow_left₀ 2 (mul_nonneg hγ.le hr0.le) ?_
    rw [mul_pow, lorentzFactor_sq, invSpeedSq_coe]
    have hrr : r⁻¹ ^ 2 * r ^ 2 = 1 := by field_simp [hr0.ne']
    nlinarith [sq_pos_of_pos hr0]

/-- Left inverse identity $v_c^{-1}(v_c(p)) = p$ for all $c \in \mathbb{R} \cup \{\infty\}$ and
$p \in E$. -/
theorem relativisticVelocityInv_relativisticVelocity (c : WithTop ℝ) (p : E) :
    relativisticVelocityInv c (relativisticVelocity c p) = p := by
  set γ := lorentzFactor c p; have hγ : 0 < γ := lorentzFactor_pos c p
  have hinvsq : invSpeedSq c * ‖p‖ ^ 2 = γ ^ 2 - 1 := by linarith [lorentzFactor_sq c p]
  have hrad : 1 - invSpeedSq c * ‖relativisticVelocity c p‖ ^ 2 = γ⁻¹ ^ 2 := by
    rw [relativisticVelocity_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hγ.le), mul_pow,
      show invSpeedSq c * (γ⁻¹ ^ 2 * ‖p‖ ^ 2) = γ⁻¹ ^ 2 * (invSpeedSq c * ‖p‖ ^ 2) by ring, hinvsq]
    field_simp [hγ.ne']; ring
  rw [relativisticVelocityInv_apply, hrad, Real.sqrt_sq (inv_nonneg.mpr hγ.le), inv_inv,
    relativisticVelocity_apply, smul_smul, mul_inv_cancel₀ hγ.ne', one_smul]

/-- Right inverse identity $v_c(v_c^{-1}(q)) = q$ for all $q \in B_c(0)$. -/
theorem relativisticVelocity_relativisticVelocityInv {c : WithTop ℝ} {q : E}
    (hq : q ∈ velocityRange c) :
    relativisticVelocity c (relativisticVelocityInv c q) = q := by
  have hpos : 0 < 1 - invSpeedSq c * ‖q‖ ^ 2 := one_sub_invSpeedSq_mul_norm_sq_pos hq
  set s := Real.sqrt (1 - invSpeedSq c * ‖q‖ ^ 2); have hs : 0 < s := Real.sqrt_pos.mpr hpos
  have hs_sq : s ^ 2 = 1 - invSpeedSq c * ‖q‖ ^ 2 := Real.sq_sqrt hpos.le
  have hγ : lorentzFactor c (relativisticVelocityInv c q) = s⁻¹ := by
    rw [lorentzFactor_apply, relativisticVelocityInv_apply, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hs.le), mul_pow,
      show 1 + invSpeedSq c * ((s⁻¹) ^ 2 * ‖q‖ ^ 2) = s⁻¹ ^ 2 by field_simp [hs.ne']; linarith,
      Real.sqrt_sq (inv_nonneg.mpr hs.le)]
  rw [relativisticVelocity_apply, hγ, inv_inv, relativisticVelocityInv_apply, smul_smul,
    mul_inv_cancel₀ hs.ne', one_smul]

end VelocityMap

/-! ### 3. Relativistic Jacobian and Smoothness -/

section Jacobian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Fréchet derivative $\mathbb{A}_c(p) = D v_c(p) = \gamma_c(p)^{-1} I -
c^{-2} \gamma_c(p)^{-3} (p \otimes p)$. -/
def relativisticJacobian (c : WithTop ℝ) (p : E) : E →L[ℝ] E :=
  (lorentzFactor c p)⁻¹ • ContinuousLinearMap.id ℝ E -
    (invSpeedSq c / lorentzFactor c p ^ 3) • (innerSL ℝ p).smulRight p

/-- Definitional unfolding of `relativisticJacobian`. -/
lemma relativisticJacobian_def (c : WithTop ℝ) (p : E) :
    relativisticJacobian c p =
      (lorentzFactor c p)⁻¹ • ContinuousLinearMap.id ℝ E -
        (invSpeedSq c / lorentzFactor c p ^ 3) • (innerSL ℝ p).smulRight p := rfl

@[simp, grind =] lemma relativisticJacobian_apply (c : WithTop ℝ) (p h : E) :
    relativisticJacobian c p h =
      (lorentzFactor c p)⁻¹ • h - (invSpeedSq c / lorentzFactor c p ^ 3 * ⟪p, h⟫) • p := by
  simp [relativisticJacobian_def, smul_smul]

@[simp, grind =] lemma relativisticJacobian_zero (c : WithTop ℝ) :
    relativisticJacobian c (0 : E) = ContinuousLinearMap.id ℝ E := by ext h; simp

@[simp, grind =] lemma relativisticJacobian_top (p : E) :
    relativisticJacobian ⊤ p = ContinuousLinearMap.id ℝ E := by ext h; simp

@[simp, grind =] lemma relativisticJacobian_neg (c : WithTop ℝ) (p : E) :
    relativisticJacobian c (-p) = relativisticJacobian c p := by ext h; simp [smul_neg, neg_smul]

private lemma hasFDerivAt_inv_sqrt_one_add_mul_norm_sq {a : ℝ} {q : E}
    (hpos : 0 < 1 + a * ‖q‖ ^ 2) :
    HasFDerivAt (fun y : E ↦ (Real.sqrt (1 + a * ‖y‖ ^ 2))⁻¹)
      ((-(a / Real.sqrt (1 + a * ‖q‖ ^ 2) ^ 3)) • innerSL ℝ q) q := by
  rw [show (fun y : E ↦ (Real.sqrt (1 + a * ‖y‖ ^ 2))⁻¹) =
      fun y ↦ (Real.sqrt (1 + a * ⟪y, y⟫))⁻¹ from
      funext fun y ↦ by rw [real_inner_self_eq_norm_sq]]
  have hinner : HasFDerivAt (fun y : E ↦ 1 + a * ⟪y, y⟫) ((2 * a) • innerSL ℝ q) q := by
    refine ((hasFDerivAt_const (1 : ℝ) q).fun_add
      (((hasFDerivAt_id q).inner ℝ (hasFDerivAt_id q)).const_mul a)).congr_fderiv ?_
    ext h; simp only [add_apply, zero_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, fderivInnerCLM_apply,
      innerSL_apply_apply, id_eq, smul_eq_mul, real_inner_comm]; ring
  have hne : 1 + a * ⟪q, q⟫ ≠ 0 := by rw [real_inner_self_eq_norm_sq]; exact hpos.ne'
  have hs0 : Real.sqrt (1 + a * ‖q‖ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hs0' : Real.sqrt (1 + a * ⟪q, q⟫) ≠ 0 := by rw [real_inner_self_eq_norm_sq]; exact hs0
  refine ((hasFDerivAt_inv hs0').comp q (HasFDerivAt.sqrt hinner hne)).congr_fderiv ?_
  ext h; simp only [smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, innerSL_apply_apply, smul_eq_mul,
    show Real.sqrt (1 + a * ⟪q, q⟫) = Real.sqrt (1 + a * ‖q‖ ^ 2) by
      rw [real_inner_self_eq_norm_sq]]
  field_simp [hs0]

private lemma hasFDerivAt_inv_lorentzFactor (c : WithTop ℝ) (p : E) :
    HasFDerivAt (fun y : E ↦ (lorentzFactor c y)⁻¹)
      ((-(invSpeedSq c / lorentzFactor c p ^ 3)) • innerSL ℝ p) p := by
  have hpos : 0 < 1 + invSpeedSq c * ‖p‖ ^ 2 :=
    (sq_pos_of_pos (lorentzFactor_pos c p)).trans_eq (lorentzFactor_sq c p)
  simpa only [lorentzFactor_def] using hasFDerivAt_inv_sqrt_one_add_mul_norm_sq hpos

/-- Fréchet differentiability of `relativisticVelocity c` with derivative
`relativisticJacobian c p`. -/
theorem hasFDerivAt_relativisticVelocity (c : WithTop ℝ) (p : E) :
    HasFDerivAt (relativisticVelocity c) (relativisticJacobian c p) p := by
  refine ((hasFDerivAt_inv_lorentzFactor c p).smul (hasFDerivAt_id p)).congr_fderiv ?_
  ext h; simp only [relativisticJacobian_apply, add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, innerSL_apply_apply, id_eq]
  module

/-- Bridge at $c = 1$: `relativisticJacobian 1 p` equals the Fréchet derivative of
`MeasureTheory.relativisticVelocity`. -/
theorem relativisticJacobian_one_eq_fderiv (p : E) :
    relativisticJacobian (1 : WithTop ℝ) p =
      fderiv ℝ (MeasureTheory.relativisticVelocity (E := E)) p := by
  rw [← (hasFDerivAt_relativisticVelocity (1 : WithTop ℝ) p).fderiv]
  congr 1; ext q; exact relativisticVelocity_one_eq_measureTheory q

/-- Infinite smoothness of the Lorentz factor $\gamma_c$ on $E$. -/
lemma contDiff_lorentzFactor (c : WithTop ℝ) : ContDiff ℝ ∞ (lorentzFactor (E := E) c) := by
  rw [show lorentzFactor (E := E) c = fun y ↦ Real.sqrt (1 + invSpeedSq c * ⟪y, y⟫) from
    funext fun y ↦ by rw [lorentzFactor_apply, real_inner_self_eq_norm_sq]]
  refine (contDiff_const.add
    (contDiff_const.mul (ContDiff.inner ℝ contDiff_id contDiff_id))).sqrt fun y ↦ ?_
  rw [real_inner_self_eq_norm_sq, ← lorentzFactor_sq]
  exact pow_ne_zero 2 (lorentzFactor_pos c y).ne'

/-- Infinite smoothness of the relativistic velocity $v_c$ on $E$. -/
theorem contDiff_relativisticVelocity (c : WithTop ℝ) :
    ContDiff ℝ ∞ (relativisticVelocity (E := E) c) :=
  ((contDiff_lorentzFactor c).inv fun p ↦ (lorentzFactor_pos c p).ne').smul contDiff_id

/-- Infinite smoothness of the relativistic Jacobian $\mathbb{A}_c$ on $E$. -/
theorem contDiff_relativisticJacobian (c : WithTop ℝ) :
    ContDiff ℝ ∞ (relativisticJacobian (E := E) c) := by
  have h1 : ContDiff ℝ ∞ (fun p : E ↦ (lorentzFactor c p)⁻¹ • ContinuousLinearMap.id ℝ E) :=
    ((contDiff_lorentzFactor c).inv fun p ↦ (lorentzFactor_pos c p).ne').smul contDiff_const
  have hrank : ContDiff ℝ ∞ (fun p : E ↦ (innerSL ℝ p).smulRight p) :=
    ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ E E).comp (innerSL ℝ)).contDiff.clm_apply contDiff_id
  have h2 : ContDiff ℝ ∞
      (fun p : E ↦ (invSpeedSq c / lorentzFactor c p ^ 3) • (innerSL ℝ p).smulRight p) :=
    (contDiff_const.div ((contDiff_lorentzFactor c).pow 3) fun p ↦
      pow_ne_zero 3 (lorentzFactor_pos c p).ne').smul hrank
  exact h1.sub h2

/-- Explicit second Fréchet derivative formula $D \mathbb{A}_c(p)(h)$ for the relativistic
Jacobian. -/
theorem fderiv_relativisticJacobian_apply (c : WithTop ℝ) (p h : E) :
    fderiv ℝ (relativisticJacobian c) p h =
      -(invSpeedSq c / lorentzFactor c p ^ 3) •
        (⟪p, h⟫ • ContinuousLinearMap.id ℝ E +
          (innerSL ℝ p).smulRight h + (innerSL ℝ h).smulRight p) +
      (3 * invSpeedSq c ^ 2 / lorentzFactor c p ^ 5 * ⟪p, h⟫) •
        (innerSL ℝ p).smulRight p := by
  have hγ : lorentzFactor c p ≠ 0 := (lorentzFactor_pos c p).ne'
  have h1 :=
    (hasFDerivAt_inv_lorentzFactor c p).smul (hasFDerivAt_const (ContinuousLinearMap.id ℝ E) p)
  have hcoeff : HasFDerivAt (fun y : E ↦ invSpeedSq c / lorentzFactor c y ^ 3)
      ((-3 * invSpeedSq c ^ 2 / lorentzFactor c p ^ 5) • innerSL ℝ p) p := by
    rw [show (fun y : E ↦ invSpeedSq c / lorentzFactor c y ^ 3) =
        fun y ↦ invSpeedSq c * ((lorentzFactor c y)⁻¹ ^ 3) from
        funext fun y ↦ by rw [div_eq_mul_inv, inv_pow]]
    refine (((hasFDerivAt_inv_lorentzFactor c p).pow 3).const_mul (invSpeedSq c)).congr_fderiv ?_
    ext v; simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul]
    have hinv2 : lorentzFactor c p ^ 2 * (lorentzFactor c p)⁻¹ ^ 2 = 1 :=
      by rw [← mul_pow, mul_inv_cancel₀ hγ, one_pow]
    field_simp [hγ]; linear_combination -invSpeedSq c ^ 2 * ⟪p, v⟫ * 3 * hinv2
  let toDual : E →L[ℝ] StrongDual ℝ E :=
    { toFun := innerSL ℝ, map_add' := fun x y ↦ by ext z; simp
      map_smul' := fun r x ↦ by ext z; simp, cont := (innerSL ℝ).continuous }
  let B : E →L[ℝ] E →L[ℝ] E →L[ℝ] E := (ContinuousLinearMap.smulRightL ℝ ℝ ℝ E E).comp toDual
  have h2 := hcoeff.smul (B.hasFDerivAt.clm_apply (hasFDerivAt_id p))
  have hfn : relativisticJacobian (E := E) c =
      ((fun y : E ↦ (lorentzFactor c y)⁻¹) • fun _ : E ↦ ContinuousLinearMap.id ℝ E) -
        ((fun y : E ↦ invSpeedSq c / lorentzFactor c y ^ 3) • fun y : E ↦ (B y) (id y)) := rfl
  rw [hfn, (h1.sub h2).fderiv]; ext k
  simp only [B, toDual, sub_apply, add_apply, zero_apply, neg_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRightL_apply_apply, ContinuousLinearMap.coe_mk',
    LinearMap.coe_mk, AddHom.coe_mk, innerSL_apply_apply, id_eq, div_eq_mul_inv,
    smul_eq_mul, smul_add, smul_smul, neg_smul, real_inner_comm k p]; module

end Jacobian

/-! ### 4. Uniform Asymptotic Bounds -/

section Bounds

variable {E : Type*} [NormedAddCommGroup E]

private lemma one_sub_inv_lorentzFactor_le (c : WithTop ℝ) (p : E) :
    1 - (lorentzFactor c p)⁻¹ ≤ min 1 (invSpeedSq c * ‖p‖ ^ 2) := by
  set γ := lorentzFactor c p
  have hγ1 : 1 ≤ γ := one_le_lorentzFactor c p; have hγ0 : 0 < γ := lorentzFactor_pos c p
  refine le_min (by linarith [inv_nonneg.mpr hγ0.le]) ?_
  have hsq : (γ - 1) * (γ + 1) = invSpeedSq c * ‖p‖ ^ 2 := by linarith [lorentzFactor_sq c p]
  rw [show 1 - γ⁻¹ = (γ - 1) / γ by field_simp [hγ0.ne'], div_le_iff₀ hγ0]
  calc γ - 1 ≤ (γ - 1) * (γ + 1) := le_mul_of_one_le_right (sub_nonneg.mpr hγ1) (by linarith)
    _ = invSpeedSq c * ‖p‖ ^ 2 := hsq
    _ ≤ invSpeedSq c * ‖p‖ ^ 2 * γ :=
        le_mul_of_one_le_right (mul_nonneg (invSpeedSq_nonneg c) (sq_nonneg ‖p‖)) hγ1

/-- Asymptotic non-relativistic / large-momentum bound $\|v_c(p) - p\| \le
\|p\| \min(1, c^{-2} \|p\|^2)$. -/
theorem norm_relativisticVelocity_sub_le [NormedSpace ℝ E] (c : WithTop ℝ) (p : E) :
    ‖relativisticVelocity c p - p‖ ≤ ‖p‖ * min 1 (invSpeedSq c * ‖p‖ ^ 2) := by
  rw [show relativisticVelocity c p - p = ((lorentzFactor c p)⁻¹ - 1) • p by
      rw [relativisticVelocity_apply, sub_smul, one_smul], norm_smul, Real.norm_eq_abs,
    abs_of_nonpos (sub_nonpos.mpr (inv_lorentzFactor_le_one c p)), neg_sub, mul_comm]
  exact mul_le_mul_of_nonneg_left (one_sub_inv_lorentzFactor_le c p) (norm_nonneg p)

variable [InnerProductSpace ℝ E]

private lemma norm_rankOneSelf_le (p : E) : ‖(innerSL ℝ p).smulRight p‖ ≤ ‖p‖ ^ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (sq_nonneg ‖p‖) fun h ↦ ?_
  rw [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, norm_smul, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_right (abs_real_inner_le_norm p h) (norm_nonneg p)).trans_eq (by ring)

/-- Operator-norm bound $\|\mathbb{A}_c(p) - \gamma_c(p)^{-1} I\| \le
\gamma_c(p)^{-1} \min(1, c^{-2} \|p\|^2)$. -/
theorem norm_relativisticJacobian_sub_inv_lorentz_le (c : WithTop ℝ) (p : E) :
    ‖relativisticJacobian c p - (lorentzFactor c p)⁻¹ • ContinuousLinearMap.id ℝ E‖ ≤
      (lorentzFactor c p)⁻¹ * min 1 (invSpeedSq c * ‖p‖ ^ 2) := by
  set γ := lorentzFactor c p
  have hγ1 : 1 ≤ γ := one_le_lorentzFactor c p; have hγ0 : 0 < γ := lorentzFactor_pos c p
  have hsub : relativisticJacobian c p - γ⁻¹ • ContinuousLinearMap.id ℝ E =
      -(invSpeedSq c / γ ^ 3) • (innerSL ℝ p).smulRight p := by
    ext h; simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, relativisticJacobian_apply]; module
  have hcoeff_nn : 0 ≤ invSpeedSq c / γ ^ 3 := div_nonneg (invSpeedSq_nonneg c) (by positivity)
  rw [hsub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg hcoeff_nn]
  calc (invSpeedSq c / γ ^ 3) * ‖(innerSL ℝ p).smulRight p‖
      ≤ (invSpeedSq c / γ ^ 3) * ‖p‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (norm_rankOneSelf_le p) hcoeff_nn
    _ = γ⁻¹ * (invSpeedSq c * ‖p‖ ^ 2 / γ ^ 2) := by ring
    _ ≤ γ⁻¹ * min 1 (invSpeedSq c * ‖p‖ ^ 2) := by
        refine mul_le_mul_of_nonneg_left (le_min ?_ ?_) (inv_nonneg.mpr hγ0.le)
        · rw [div_le_one (sq_pos_of_pos hγ0), lorentzFactor_sq]; linarith
        · exact div_le_self (mul_nonneg (invSpeedSq_nonneg c) (sq_nonneg ‖p‖)) (by nlinarith)

/-- Operator-norm bound $\|\mathbb{A}_c(p) - I\| \le 2 \min(1, c^{-2} \|p\|^2)$. -/
theorem norm_relativisticJacobian_sub_id_le (c : WithTop ℝ) (p : E) :
    ‖relativisticJacobian c p - ContinuousLinearMap.id ℝ E‖ ≤
      2 * min 1 (invSpeedSq c * ‖p‖ ^ 2) := by
  set γ := lorentzFactor c p; set m := min 1 (invSpeedSq c * ‖p‖ ^ 2)
  have hm_nn : 0 ≤ m := le_min zero_le_one (mul_nonneg (invSpeedSq_nonneg c) (sq_nonneg ‖p‖))
  have hterm1 : ‖relativisticJacobian c p - γ⁻¹ • ContinuousLinearMap.id ℝ E‖ ≤ m :=
    (norm_relativisticJacobian_sub_inv_lorentz_le c p).trans
      (mul_le_of_le_one_left hm_nn (inv_lorentzFactor_le_one c p))
  have hterm2 : ‖(γ⁻¹ - 1) • ContinuousLinearMap.id ℝ E‖ ≤ m := by
    rw [norm_smul, Real.norm_eq_abs,
      abs_of_nonpos (sub_nonpos.mpr (inv_lorentzFactor_le_one c p)), neg_sub]
    exact (mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le
      (sub_nonneg.mpr (inv_lorentzFactor_le_one c p))).trans (by
      rw [mul_one]; exact one_sub_inv_lorentzFactor_le c p)
  have htri : ‖relativisticJacobian c p - ContinuousLinearMap.id ℝ E‖ ≤
      ‖relativisticJacobian c p - γ⁻¹ • ContinuousLinearMap.id ℝ E‖ +
        ‖(γ⁻¹ - 1) • ContinuousLinearMap.id ℝ E‖ := by
    simpa only [sub_smul, one_smul, sub_add_sub_cancel] using
      norm_add_le (relativisticJacobian c p - γ⁻¹ • ContinuousLinearMap.id ℝ E)
        ((γ⁻¹ - 1) • ContinuousLinearMap.id ℝ E)
  linarith

/-- Operator-norm bound $\|\mathbb{A}_c(p)\| \le 2 \gamma_c(p)^{-1}$. -/
theorem norm_relativisticJacobian_le (c : WithTop ℝ) (p : E) :
    ‖relativisticJacobian c p‖ ≤ 2 * (lorentzFactor c p)⁻¹ := by
  set γ := lorentzFactor c p; have hγ0 : 0 ≤ γ⁻¹ := inv_nonneg.mpr (lorentzFactor_pos c p).le
  have h1 : ‖γ⁻¹ • ContinuousLinearMap.id ℝ E‖ ≤ γ⁻¹ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hγ0]
    exact mul_le_of_le_one_right hγ0 ContinuousLinearMap.norm_id_le
  have h2 : ‖relativisticJacobian c p - γ⁻¹ • ContinuousLinearMap.id ℝ E‖ ≤ γ⁻¹ :=
    (norm_relativisticJacobian_sub_inv_lorentz_le c p).trans
      (mul_le_of_le_one_right hγ0 (min_le_left _ _))
  have htri : ‖relativisticJacobian c p‖ ≤ ‖γ⁻¹ • ContinuousLinearMap.id ℝ E‖ +
      ‖relativisticJacobian c p - γ⁻¹ • ContinuousLinearMap.id ℝ E‖ := by
    simpa only [add_sub_cancel] using norm_add_le (γ⁻¹ • ContinuousLinearMap.id ℝ E)
      (relativisticJacobian c p - γ⁻¹ • ContinuousLinearMap.id ℝ E)
  linarith

/-- Operator-norm bound on the second derivative $\|D \mathbb{A}_c(p)\| \le
6 c^{-1} \gamma_c(p)^{-2} \min(1, c^{-1} \|p\|)$. -/
theorem norm_fderiv_relativisticJacobian_le (c : WithTop ℝ) (p : E) :
    ‖fderiv ℝ (relativisticJacobian c) p‖ ≤
      6 * Real.sqrt (invSpeedSq c) * (lorentzFactor c p)⁻¹ ^ 2 *
        min 1 (Real.sqrt (invSpeedSq c) * ‖p‖) := by
  set s := Real.sqrt (invSpeedSq c); set γ := lorentzFactor c p
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = invSpeedSq c := Real.sq_sqrt (invSpeedSq_nonneg c)
  have hγ1 : 1 ≤ γ := one_le_lorentzFactor c p; have hγ0 : 0 < γ := lorentzFactor_pos c p
  have hc1 : 0 ≤ invSpeedSq c / γ ^ 3 := div_nonneg (invSpeedSq_nonneg c) (by positivity)
  have hc2 : 0 ≤ 3 * invSpeedSq c ^ 2 / γ ^ 5 :=
    div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (by positivity)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h ↦
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun k ↦ ?_
  have htri (x y z : E) : ‖⟪x, y⟫ • z‖ ≤ ‖x‖ * ‖y‖ * ‖z‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (abs_real_inner_le_norm x y) (norm_nonneg z)
  have hn1 : ‖-((invSpeedSq c / γ ^ 3) • (⟪p, h⟫ • k + ⟪p, k⟫ • h + ⟪h, k⟫ • p))‖ ≤
      3 * (invSpeedSq c / γ ^ 3) * ‖p‖ * ‖h‖ * ‖k‖ := by
    rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc1]
    have t1 := htri p h k
    have t2 : ‖⟪p, k⟫ • h‖ ≤ ‖p‖ * ‖h‖ * ‖k‖ := by rw [mul_right_comm]; exact htri p k h
    have t3 : ‖⟪h, k⟫ • p‖ ≤ ‖p‖ * ‖h‖ * ‖k‖ := by have := htri h k p; linarith
    have hsum : ‖⟪p, h⟫ • k + ⟪p, k⟫ • h + ⟪h, k⟫ • p‖ ≤ 3 * ‖p‖ * ‖h‖ * ‖k‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl) |>.trans (by linarith)
    exact (mul_le_mul_of_nonneg_left hsum hc1).trans_eq (by ring)
  have hn2 : ‖(3 * invSpeedSq c ^ 2 / γ ^ 5 * ⟪p, h⟫ * ⟪p, k⟫) • p‖ ≤
      3 * (invSpeedSq c ^ 2 / γ ^ 5) * ‖p‖ ^ 3 * ‖h‖ * ‖k‖ := by
    rw [norm_smul, Real.norm_eq_abs, show 3 * invSpeedSq c ^ 2 / γ ^ 5 * ⟪p, h⟫ * ⟪p, k⟫ =
        (3 * invSpeedSq c ^ 2 / γ ^ 5) * (⟪p, h⟫ * ⟪p, k⟫) by ring,
      abs_mul, abs_of_nonneg hc2, abs_mul]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul
      (abs_real_inner_le_norm p h) (abs_real_inner_le_norm p k) (abs_nonneg _)
      (by positivity)) hc2) (norm_nonneg p)).trans_eq (by ring)
  have hw_le_γ : s * ‖p‖ ≤ γ := sqrt_invSpeedSq_mul_norm_le_lorentzFactor c p
  have hw_div_le : s * ‖p‖ / γ ≤ min 1 (s * ‖p‖) :=
    le_min ((div_le_one hγ0).mpr hw_le_γ) (div_le_self (mul_nonneg hs0 (norm_nonneg p)) hγ1)
  have hw_cube_le : (s * ‖p‖ / γ) ^ 3 ≤ min 1 (s * ‖p‖) := by
    have h01 : 0 ≤ s * ‖p‖ / γ := div_nonneg (mul_nonneg hs0 (norm_nonneg p)) hγ0.le
    have hle1 : s * ‖p‖ / γ ≤ 1 := (div_le_one hγ0).mpr hw_le_γ
    exact (by nlinarith [sq_nonneg (s * ‖p‖ / γ)] :
      (s * ‖p‖ / γ) ^ 3 ≤ s * ‖p‖ / γ).trans hw_div_le
  have hscalar : 3 * (invSpeedSq c / γ ^ 3) * ‖p‖ + 3 * (invSpeedSq c ^ 2 / γ ^ 5) * ‖p‖ ^ 3 ≤
      6 * s * γ⁻¹ ^ 2 * min 1 (s * ‖p‖) := by
    rw [show 3 * (invSpeedSq c / γ ^ 3) * ‖p‖ + 3 * (invSpeedSq c ^ 2 / γ ^ 5) * ‖p‖ ^ 3 =
        3 * s * γ⁻¹ ^ 2 * (s * ‖p‖ / γ + (s * ‖p‖ / γ) ^ 3) by rw [← hs2]; ring]
    exact (mul_le_mul_of_nonneg_left (add_le_add hw_div_le hw_cube_le)
      (by positivity)).trans_eq (by ring)
  calc ‖(fderiv ℝ (relativisticJacobian c) p h) k‖
      = ‖-((invSpeedSq c / γ ^ 3) • (⟪p, h⟫ • k + ⟪p, k⟫ • h + ⟪h, k⟫ • p)) +
          (3 * invSpeedSq c ^ 2 / γ ^ 5 * ⟪p, h⟫ * ⟪p, k⟫) • p‖ := by
        rw [fderiv_relativisticJacobian_apply]
        simp only [add_apply, neg_apply, smul_apply, ContinuousLinearMap.id_apply,
          ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_smul, neg_smul]; rfl
    _ ≤ ‖-((invSpeedSq c / γ ^ 3) • (⟪p, h⟫ • k + ⟪p, k⟫ • h + ⟪h, k⟫ • p))‖ +
          ‖(3 * invSpeedSq c ^ 2 / γ ^ 5 * ⟪p, h⟫ * ⟪p, k⟫) • p‖ := norm_add_le _ _
    _ ≤ (3 * (invSpeedSq c / γ ^ 3) * ‖p‖ + 3 * (invSpeedSq c ^ 2 / γ ^ 5) * ‖p‖ ^ 3) *
          ‖h‖ * ‖k‖ := by linarith
    _ ≤ (6 * s * γ⁻¹ ^ 2 * min 1 (s * ‖p‖)) * ‖h‖ * ‖k‖ := by gcongr

omit [InnerProductSpace ℝ E] in
/-- Global Lipschitz bound $|\gamma_c(p') - \gamma_c(p)| \le c^{-1} \|p' - p\|$ for the
Lorentz factor. -/
theorem abs_lorentzFactor_sub_le (c : WithTop ℝ) (p' p : E) :
    |lorentzFactor c p' - lorentzFactor c p| ≤ Real.sqrt (invSpeedSq c) * ‖p' - p‖ := by
  set s := Real.sqrt (invSpeedSq c); set g1 := lorentzFactor c p'; set g2 := lorentzFactor c p
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = invSpeedSq c := Real.sq_sqrt (invSpeedSq_nonneg c)
  have hg_sum : 0 < g1 + g2 := add_pos (lorentzFactor_pos c p') (lorentzFactor_pos c p)
  have hsum_nn : 0 ≤ s * ‖p'‖ + s * ‖p‖ :=
    add_nonneg (mul_nonneg hs0 (norm_nonneg p')) (mul_nonneg hs0 (norm_nonneg p))
  have hdiff : (g1 - g2) * (g1 + g2) = (s * ‖p'‖ - s * ‖p‖) * (s * ‖p'‖ + s * ‖p‖) := by
    have hsq1 : g1 ^ 2 = 1 + s ^ 2 * ‖p'‖ ^ 2 := by rw [lorentzFactor_sq, hs2]
    have hsq2 : g2 ^ 2 = 1 + s ^ 2 * ‖p‖ ^ 2 := by rw [lorentzFactor_sq, hs2]
    nlinarith
  refine le_of_mul_le_mul_right ?_ hg_sum
  calc |g1 - g2| * (g1 + g2) = |(g1 - g2) * (g1 + g2)| := by rw [abs_mul, abs_of_pos hg_sum]
    _ = |s * ‖p'‖ - s * ‖p‖| * (s * ‖p'‖ + s * ‖p‖) := by rw [hdiff, abs_mul, abs_of_nonneg hsum_nn]
    _ ≤ (s * ‖p' - p‖) * (g1 + g2) := by
        refine mul_le_mul ?_ (add_le_add (sqrt_invSpeedSq_mul_norm_le_lorentzFactor c p')
          (sqrt_invSpeedSq_mul_norm_le_lorentzFactor c p)) hsum_nn
          (mul_nonneg hs0 (norm_nonneg _))
        rw [← mul_sub, abs_mul, abs_of_nonneg hs0]
        exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le p' p) hs0

/-- Local Lipschitz bound $\|\mathbb{A}_c(p') - \mathbb{A}_c(p)\| \le
24 c^{-1} \gamma_c(p)^{-2} \|p' - p\|$ for $1 \le c$ and $\|p' - p\| \le 1$. -/
theorem norm_relativisticJacobian_sub_le {c : WithTop ℝ} (hc : (1 : WithTop ℝ) ≤ c)
    {p p' : E} (hpp' : ‖p' - p‖ ≤ 1) :
    ‖relativisticJacobian c p' - relativisticJacobian c p‖ ≤
      24 * Real.sqrt (invSpeedSq c) * (lorentzFactor c p)⁻¹ ^ 2 * ‖p' - p‖ := by
  set C : ℝ := 24 * Real.sqrt (invSpeedSq c) * (lorentzFactor c p)⁻¹ ^ 2
  have hbound : ∀ q ∈ Metric.closedBall p 1,
      ‖fderiv ℝ (relativisticJacobian c) q‖ ≤ C := fun q hq ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm] at hq
    have hdiff : lorentzFactor c p - lorentzFactor c q ≤ 1 := by
      calc lorentzFactor c p - lorentzFactor c q
          ≤ |lorentzFactor c p - lorentzFactor c q| := le_abs_self _
        _ ≤ Real.sqrt (invSpeedSq c) * ‖p - q‖ := abs_lorentzFactor_sub_le c p q
        _ ≤ 1 * 1 := by
            rw [norm_sub_rev]
            exact mul_le_mul (sqrt_invSpeedSq_le_one hc) hq (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have hqp : 0 < lorentzFactor c q := lorentzFactor_pos c q
    have hpp : 0 < lorentzFactor c p := lorentzFactor_pos c p
    have hinv_le : (lorentzFactor c q)⁻¹ ≤ 2 * (lorentzFactor c p)⁻¹ := by
      rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ hqp hpp]
      linarith [one_le_lorentzFactor c q]
    have hinv_sq : (lorentzFactor c q)⁻¹ ^ 2 ≤ 4 * (lorentzFactor c p)⁻¹ ^ 2 :=
      (pow_le_pow_left₀ (inv_nonneg.mpr hqp.le) hinv_le 2).trans_eq (by ring)
    calc ‖fderiv ℝ (relativisticJacobian c) q‖
        ≤ 6 * Real.sqrt (invSpeedSq c) * (lorentzFactor c q)⁻¹ ^ 2 *
            min 1 (Real.sqrt (invSpeedSq c) * ‖q‖) := norm_fderiv_relativisticJacobian_le c q
      _ ≤ 6 * Real.sqrt (invSpeedSq c) * (4 * (lorentzFactor c p)⁻¹ ^ 2) * 1 := by
          gcongr; exact min_le_left _ _
      _ = C := by ring
  exact (convex_closedBall p 1).norm_image_sub_le_of_norm_fderiv_le
    (fun q _ ↦ (contDiff_relativisticJacobian c).differentiable (by simp) q) hbound
    (Metric.mem_closedBall_self zero_le_one) (by rwa [Metric.mem_closedBall, dist_eq_norm])

end Bounds

/-! ### 5. Interpolated Velocity, Spectrum, Determinant, and Injectivity -/

section InterpolatedVelocity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Interpolated velocity map $v_{c,\theta}(p) = \theta v_c(p) + (1 - \theta) p$. -/
def interpVelocity (c : WithTop ℝ) (θ : ℝ) (p : E) : E :=
  θ • relativisticVelocity c p + (1 - θ) • p

/-- Functional definition of `interpVelocity`. -/
lemma interpVelocity_def (c : WithTop ℝ) (θ : ℝ) :
    interpVelocity (E := E) c θ = fun p ↦ θ • relativisticVelocity c p + (1 - θ) • p := rfl

@[simp, grind =] lemma interpVelocity_apply (c : WithTop ℝ) (θ : ℝ) (p : E) :
    interpVelocity c θ p = θ • relativisticVelocity c p + (1 - θ) • p := rfl

@[grind =] lemma interpVelocity_zero (c : WithTop ℝ) (θ : ℝ) :
    interpVelocity c θ (0 : E) = 0 := by simp

@[grind =] lemma interpVelocity_top (θ : ℝ) (p : E) :
    interpVelocity ⊤ θ p = p := by simp [← add_smul]

@[grind =] lemma interpVelocity_one (c : WithTop ℝ) (p : E) :
    interpVelocity c 1 p = relativisticVelocity c p := by simp

@[grind =] lemma interpVelocity_zero_param (c : WithTop ℝ) (p : E) :
    interpVelocity c 0 p = p := by simp

/-- Derivative of the interpolated velocity map,
$D v_{c,\theta}(p) = \theta \mathbb{A}_c(p) + (1 - \theta) I$. -/
def interpVelocityDeriv (c : WithTop ℝ) (θ : ℝ) (p : E) : E →L[ℝ] E :=
  θ • relativisticJacobian c p + (1 - θ) • ContinuousLinearMap.id ℝ E

/-- Definitional unfolding of `interpVelocityDeriv`. -/
lemma interpVelocityDeriv_def (c : WithTop ℝ) (θ : ℝ) (p : E) :
    interpVelocityDeriv c θ p =
      θ • relativisticJacobian c p + (1 - θ) • ContinuousLinearMap.id ℝ E := rfl

@[simp, grind =] lemma interpVelocityDeriv_apply (c : WithTop ℝ) (θ : ℝ) (p h : E) :
    interpVelocityDeriv c θ p h = θ • relativisticJacobian c p h + (1 - θ) • h := rfl

@[simp, grind =] lemma interpVelocityDeriv_top (θ : ℝ) (p : E) :
    interpVelocityDeriv ⊤ θ p = ContinuousLinearMap.id ℝ E := by ext h; simp [← add_smul]

@[simp, grind =] lemma interpVelocityDeriv_one (c : WithTop ℝ) (p : E) :
    interpVelocityDeriv c 1 p = relativisticJacobian c p := by ext h; simp

@[simp, grind =] lemma interpVelocityDeriv_zero_param (c : WithTop ℝ) (p : E) :
    interpVelocityDeriv c 0 p = ContinuousLinearMap.id ℝ E := by ext h; simp

/-- Fréchet differentiability of `interpVelocity c θ` with derivative
`interpVelocityDeriv c θ p`. -/
theorem hasFDerivAt_interpVelocity (c : WithTop ℝ) (θ : ℝ) (p : E) :
    HasFDerivAt (interpVelocity c θ) (interpVelocityDeriv c θ p) p :=
  ((hasFDerivAt_relativisticVelocity c p).const_smul θ).add ((hasFDerivAt_id p).const_smul (1 - θ))

/-- Infinite smoothness of the interpolated velocity map `interpVelocity c θ`. -/
theorem contDiff_interpVelocity (c : WithTop ℝ) (θ : ℝ) :
    ContDiff ℝ ∞ (interpVelocity (E := E) c θ) :=
  ((contDiff_relativisticVelocity c).const_smul θ).add (contDiff_id.const_smul (1 - θ))

/-- Self-adjointness of `interpVelocityDeriv c θ p` on any real inner product space. -/
theorem isSymmetric_interpVelocityDeriv (c : WithTop ℝ) (θ : ℝ) (p : E) :
    LinearMap.IsSymmetric ((interpVelocityDeriv c θ p : E →L[ℝ] E) : E →ₗ[ℝ] E) := by
  intro u w
  simp only [ContinuousLinearMap.coe_coe, interpVelocityDeriv_apply, relativisticJacobian_apply,
    inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, inner_smul_left,
    inner_smul_right, conj_trivial, real_inner_comm p u]
  ring

/-- Radial eigenvector identity: $D v_{c,\theta}(p)(p) = (\theta \gamma_c(p)^{-3} + 1 - \theta) p$.
-/
theorem interpVelocityDeriv_apply_self (c : WithTop ℝ) (θ : ℝ) (p : E) :
    interpVelocityDeriv c θ p p = (θ / lorentzFactor c p ^ 3 + (1 - θ)) • p := by
  have hγ : lorentzFactor c p ≠ 0 := (lorentzFactor_pos c p).ne'
  rw [interpVelocityDeriv_apply, relativisticJacobian_apply, real_inner_self_eq_norm_sq, smul_sub,
    smul_smul, smul_smul, ← sub_smul, ← add_smul]
  congr 1
  rw [show θ * (lorentzFactor c p)⁻¹ - θ * (invSpeedSq c / lorentzFactor c p ^ 3 * ‖p‖ ^ 2) +
      (1 - θ) = θ * (lorentzFactor c p)⁻¹ - θ * (invSpeedSq c * ‖p‖ ^ 2) /
      lorentzFactor c p ^ 3 + (1 - θ) by ring,
    show invSpeedSq c * ‖p‖ ^ 2 = lorentzFactor c p ^ 2 - 1 by linarith [lorentzFactor_sq c p]]
  field_simp [hγ]; ring

/-- Orthogonal eigenspace identity: if $\langle p, u \rangle = 0$, then
$D v_{c,\theta}(p)(u) = (\theta \gamma_c(p)^{-1} + 1 - \theta) u$. -/
theorem interpVelocityDeriv_apply_ortho {c : WithTop ℝ} {θ : ℝ} {p u : E} (hu : ⟪p, u⟫ = 0) :
    interpVelocityDeriv c θ p u = (θ / lorentzFactor c p + (1 - θ)) • u := by
  rw [interpVelocityDeriv_apply, relativisticJacobian_apply, hu, mul_zero, zero_smul, sub_zero,
    smul_smul, div_eq_mul_inv, add_smul]

private lemma det_smul_id_add_smulRight_self [FiniteDimensional ℝ E]
    (hd : 0 < Module.finrank ℝ E) (β δ : ℝ) (p : E) :
    LinearMap.det ((β • ContinuousLinearMap.id ℝ E + δ • (innerSL ℝ p).smulRight p :
        E →L[ℝ] E) : E →ₗ[ℝ] E) =
      β ^ (Module.finrank ℝ E - 1) * (β + δ * ‖p‖ ^ 2) := by
  set d := Module.finrank ℝ E
  set L : E →ₗ[ℝ] E :=
    ((β • ContinuousLinearMap.id ℝ E + δ • (innerSL ℝ p).smulRight p : E →L[ℝ] E) : E →ₗ[ℝ] E)
  by_cases hp : p = 0
  · subst hp
    have hL : L = β • LinearMap.id := by
      ext v; simp [L]
    rw [hL, LinearMap.det_smul, LinearMap.det_id, mul_one, norm_zero, sq, mul_zero, mul_zero,
      add_zero]
    change β ^ d = β ^ (d - 1) * β
    rw [← pow_succ, Nat.sub_add_cancel hd]
  · set u : E := ‖p‖⁻¹ • p
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg p)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hp)]
    set i₀ : Fin d := ⟨0, hd⟩
    let v : Fin d → E := fun i ↦ if i = i₀ then u else 0
    have hv : Orthonormal ℝ (({i₀} : Set (Fin d)).domRestrict v) := by
      rw [orthonormal_iff_ite]
      rintro ⟨i, hi⟩ ⟨j, hj⟩
      simp only [Set.mem_singleton_iff] at hi hj
      subst hi hj
      simp [v, hu_norm]
    obtain ⟨b, hb⟩ :=
      hv.exists_orthonormalBasis_extension_of_card_eq (Fintype.card_fin d).symm
    have hb₀ : b i₀ = u := by simpa [v] using hb i₀ (Set.mem_singleton i₀)
    have hp_eq : p = ‖p‖ • b i₀ := by
      rw [hb₀, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hp), one_smul]
    have hdiag : LinearMap.toMatrix b.toBasis b.toBasis L =
        Matrix.diagonal (fun i : Fin d ↦ if i = i₀ then β + δ * ‖p‖ ^ 2 else β) := by
      ext i j
      rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
        OrthonormalBasis.coe_toBasis_repr_apply, b.repr_apply_apply]
      have hLj : L (b j) = β • b j + (δ * ⟪p, b j⟫) • p := by
        simp [L, smul_smul]
      have horth := orthonormal_iff_ite.mp b.orthonormal
      rw [hLj, inner_add_right, real_inner_smul_right, real_inner_smul_right, horth i j,
        hp_eq, real_inner_smul_left, real_inner_smul_right, horth i₀ j, horth i i₀,
        Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst hij; by_cases hi : i = i₀
        · subst hi
          simp [norm_smul, b.orthonormal.1]
          ring
        · simp [hi, Ne.symm hi]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij,
          ite_eq_right_iff.mpr fun h ↦ absurd h hij, mul_zero, zero_add]
        by_cases hj0 : i₀ = j
        · subst hj0; simp [hij]
        · simp [hj0]
    rw [← LinearMap.det_toMatrix b.toBasis, hdiag, Matrix.det_diagonal]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀), ite_eq_left rfl]
    have hprod :
        ∏ x ∈ Finset.univ.erase i₀, (if x = i₀ then β + δ * ‖p‖ ^ 2 else β) = β ^ (d - 1) := by
      rw [Finset.prod_congr rfl fun x hx ↦ ite_eq_right (Finset.ne_of_mem_erase hx),
        Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ,
        Fintype.card_fin]
    rw [hprod, mul_comm]

/-- General-$d$ determinant identity on any nontrivial finite-dimensional real inner product space:
$\det D v_{c,\theta}(p) = (\theta \gamma_c(p)^{-1} + 1 - \theta)^{d - 1}
(\theta \gamma_c(p)^{-3} + 1 - \theta)$ for $d = \dim_{\mathbb{R}} E \ge 1$. -/
theorem det_interpVelocityDeriv_eq_of_finrank_pos [FiniteDimensional ℝ E]
    (hd : 0 < Module.finrank ℝ E) (c : WithTop ℝ) (θ : ℝ) (p : E) :
    LinearMap.det ((interpVelocityDeriv c θ p : E →L[ℝ] E) : E →ₗ[ℝ] E) =
      (θ / lorentzFactor c p + (1 - θ)) ^ (Module.finrank ℝ E - 1) *
        (θ / lorentzFactor c p ^ 3 + (1 - θ)) := by
  set γ := lorentzFactor c p; have hγ : γ ≠ 0 := (lorentzFactor_pos c p).ne'
  have heq : interpVelocityDeriv c θ p =
      (θ / γ + (1 - θ)) • ContinuousLinearMap.id ℝ E +
        (-(θ * invSpeedSq c / γ ^ 3)) • (innerSL ℝ p).smulRight p := by
    ext h; simp only [interpVelocityDeriv_apply, relativisticJacobian_apply, add_apply, smul_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
    module
  rw [heq, det_smul_id_add_smulRight_self hd]; congr 1
  rw [show θ / γ + (1 - θ) + -(θ * invSpeedSq c / γ ^ 3) * ‖p‖ ^ 2 =
      θ / γ + (1 - θ) - θ * (invSpeedSq c * ‖p‖ ^ 2) / γ ^ 3 by ring,
    show invSpeedSq c * ‖p‖ ^ 2 = γ ^ 2 - 1 by linarith [lorentzFactor_sq c p]]
  field_simp [hγ]; ring

/-- Exact determinant formula on $\mathbb{R}^3$:
$\det D v_{c,\theta}(p) = (\theta \gamma_c(p)^{-1} + 1 - \theta)^2
(\theta \gamma_c(p)^{-3} + 1 - \theta)$. -/
theorem det_interpVelocityDeriv_eq (c : WithTop ℝ) (θ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    LinearMap.det ((interpVelocityDeriv c θ p :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :
      EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) =
      (θ / lorentzFactor c p + (1 - θ)) ^ 2 * (θ / lorentzFactor c p ^ 3 + (1 - θ)) := by
  simpa [finrank_euclideanSpace_fin] using
    det_interpVelocityDeriv_eq_of_finrank_pos (by simp) c θ p

/-- General-$d$ uniform positive lower bound
$\gamma_c(p)^{-(d + 2)} \le \det D v_{c,\theta}(p)$ for any finite-dimensional real inner
product space `E` ($d = \dim_{\mathbb{R}} E$) and $\theta \in [0, 1]$. -/
theorem inv_lorentzFactor_pow_le_det_interpVelocityDeriv [FiniteDimensional ℝ E]
    (c : WithTop ℝ) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (p : E) :
    (lorentzFactor c p)⁻¹ ^ (Module.finrank ℝ E + 2) ≤
      LinearMap.det ((interpVelocityDeriv c θ p : E →L[ℝ] E) : E →ₗ[ℝ] E) := by
  by_cases hd : Module.finrank ℝ E = 0
  · have hsub : Subsingleton E := Module.finrank_zero_iff.mp hd
    have hL : ((interpVelocityDeriv c θ p : E →L[ℝ] E) : E →ₗ[ℝ] E) = LinearMap.id := by
      ext x; exact Subsingleton.elim _ _
    rw [hd, zero_add, hL, LinearMap.det_id]
    exact pow_le_one₀ (inv_nonneg.mpr (lorentzFactor_pos c p).le) (inv_lorentzFactor_le_one c p)
  · have hdpos : 0 < Module.finrank ℝ E := Nat.pos_of_ne_zero hd
    rw [det_interpVelocityDeriv_eq_of_finrank_pos hdpos]; set γ := lorentzFactor c p
    have hγ0 : 0 < γ := lorentzFactor_pos c p
    have hinv1 : γ⁻¹ ≤ 1 := inv_lorentzFactor_le_one c p
    have hinv3 : γ⁻¹ ^ 3 ≤ 1 := pow_le_one₀ (inv_nonneg.mpr hγ0.le) hinv1
    have hpos1 : 0 ≤ θ / γ + (1 - θ) := add_nonneg (div_nonneg hθ0 hγ0.le) (sub_nonneg.mpr hθ1)
    have hb1 : γ⁻¹ ≤ θ / γ + (1 - θ) := by
      rw [div_eq_mul_inv]; nlinarith [sub_nonneg.mpr hθ1, sub_nonneg.mpr hinv1]
    have hb3 : γ⁻¹ ^ 3 ≤ θ / γ ^ 3 + (1 - θ) := by
      have hinv3' : (γ ^ 3)⁻¹ ≤ 1 := by rw [← inv_pow]; exact hinv3
      rw [div_eq_mul_inv, inv_pow]; nlinarith [sub_nonneg.mpr hθ1, sub_nonneg.mpr hinv3']
    have hexp : Module.finrank ℝ E + 2 = (Module.finrank ℝ E - 1) + 3 := by omega
    rw [hexp, pow_add]
    exact mul_le_mul (pow_le_pow_left₀ (inv_nonneg.mpr hγ0.le) hb1 _) hb3
      (by positivity) (pow_nonneg hpos1 _)

/-- Uniform positive lower bound $\gamma_c(p)^{-5} \le \det D v_{c,\theta}(p)$ on $\mathbb{R}^3$
for $\theta \in [0, 1]$. -/
theorem inv_lorentzFactor_pow_five_le_det_interpVelocityDeriv (c : WithTop ℝ) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (p : EuclideanSpace ℝ (Fin 3)) :
    (lorentzFactor c p)⁻¹ ^ 5 ≤
      LinearMap.det ((interpVelocityDeriv c θ p :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :
        EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) := by
  simpa [finrank_euclideanSpace_fin] using
    inv_lorentzFactor_pow_le_det_interpVelocityDeriv c hθ0 hθ1 p

private lemma strictMono_inner_relativisticVelocity (c : WithTop ℝ) :
    ∀ p₁ p₂ : E, p₁ ≠ p₂ →
      0 < ⟪relativisticVelocity c p₁ - relativisticVelocity c p₂, p₁ - p₂⟫ := by
  intro p₁ p₂ hp; set γ₁ := lorentzFactor c p₁; set γ₂ := lorentzFactor c p₂
  have hγ₁ : 0 < γ₁ := lorentzFactor_pos c p₁; have hγ₂ : 0 < γ₂ := lorentzFactor_pos c p₂
  rw [show ⟪relativisticVelocity c p₁ - relativisticVelocity c p₂, p₁ - p₂⟫ =
      γ₁⁻¹ * ‖p₁‖ ^ 2 + γ₂⁻¹ * ‖p₂‖ ^ 2 - (γ₁⁻¹ + γ₂⁻¹) * ⟪p₁, p₂⟫ by
    simp only [relativisticVelocity_apply, inner_sub_left, inner_sub_right, inner_smul_left,
      conj_trivial, real_inner_self_eq_norm_sq, real_inner_comm p₂ p₁]; ring]
  by_cases hnorm : ‖p₁‖ = ‖p₂‖
  · have hγeq : γ₁ = γ₂ := by simp only [γ₁, γ₂, lorentzFactor_apply, hnorm]
    rw [show γ₁⁻¹ * ‖p₁‖ ^ 2 + γ₂⁻¹ * ‖p₂‖ ^ 2 - (γ₁⁻¹ + γ₂⁻¹) * ⟪p₁, p₂⟫ =
        γ₁⁻¹ * ‖p₁ - p₂‖ ^ 2 by rw [hγeq, norm_sub_sq_real]; ring]
    exact mul_pos (inv_pos.mpr hγ₁) (sq_pos_of_pos (norm_sub_pos_iff.mpr hp))
  · set a := ‖p₁‖; set b := ‖p₂‖
    have hcs : (γ₁⁻¹ + γ₂⁻¹) * ⟪p₁, p₂⟫ ≤ (γ₁⁻¹ + γ₂⁻¹) * (a * b) :=
      mul_le_mul_of_nonneg_left (real_inner_le_norm p₁ p₂) (by positivity)
    have hsum2 : 0 < a + b := by
      rcases lt_or_gt_of_ne hnorm with h | h
      · have hb := (norm_nonneg p₁).trans_lt h; positivity
      · have ha := (norm_nonneg p₂).trans_lt h; positivity
    have hsum1 : 0 < γ₁⁻¹ * a + γ₂⁻¹ * b := by
      rcases lt_or_gt_of_ne hnorm with h | h
      · have hb := (norm_nonneg p₁).trans_lt h
        exact add_pos_of_nonneg_of_pos (by positivity) (mul_pos (inv_pos.mpr hγ₂) hb)
      · have ha := (norm_nonneg p₂).trans_lt h
        exact add_pos_of_pos_of_nonneg (mul_pos (inv_pos.mpr hγ₁) ha) (by positivity)
    have hsq_diff : (γ₁⁻¹ * a) ^ 2 - (γ₂⁻¹ * b) ^ 2 = (a ^ 2 - b ^ 2) / (γ₁ ^ 2 * γ₂ ^ 2) := by
      have hg₁ := lorentzFactor_sq c p₁; have hg₂ := lorentzFactor_sq c p₂
      field_simp [hγ₁.ne', hγ₂.ne']; linear_combination a ^ 2 * hg₂ - b ^ 2 * hg₁
    have hne_sq : a ^ 2 - b ^ 2 ≠ 0 :=
      fun h0 ↦ hnorm (by nlinarith [norm_nonneg p₁, norm_nonneg p₂])
    have hprod_pos : 0 < (γ₁⁻¹ * a - γ₂⁻¹ * b) * (a - b) *
        ((γ₁⁻¹ * a + γ₂⁻¹ * b) * (a + b)) := by
      rw [show (γ₁⁻¹ * a - γ₂⁻¹ * b) * (a - b) * ((γ₁⁻¹ * a + γ₂⁻¹ * b) * (a + b)) =
          ((γ₁⁻¹ * a) ^ 2 - (γ₂⁻¹ * b) ^ 2) * (a ^ 2 - b ^ 2) by ring, hsq_diff,
        show (a ^ 2 - b ^ 2) / (γ₁ ^ 2 * γ₂ ^ 2) * (a ^ 2 - b ^ 2) =
          (a ^ 2 - b ^ 2) ^ 2 / (γ₁ ^ 2 * γ₂ ^ 2) by ring]
      exact div_pos (sq_pos_of_ne_zero hne_sq) (by positivity)
    linarith [pos_of_mul_pos_left hprod_pos (mul_pos hsum1 hsum2).le]

/-- Strict monotonicity $\langle v_{c,\theta}(p_1) - v_{c,\theta}(p_2), p_1 - p_2 \rangle > 0$
for $p_1 \ne p_2$ and $\theta \in [0, 1]$. -/
theorem strictMono_inner_interpVelocity (c : WithTop ℝ)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    ∀ p₁ p₂ : E, p₁ ≠ p₂ →
      0 < ⟪interpVelocity c θ p₁ - interpVelocity c θ p₂, p₁ - p₂⟫ := by
  intro p₁ p₂ hp
  have hsub : interpVelocity c θ p₁ - interpVelocity c θ p₂ =
      θ • (relativisticVelocity c p₁ - relativisticVelocity c p₂) + (1 - θ) • (p₁ - p₂) := by
    simp only [interpVelocity_apply]; module
  rw [show ⟪interpVelocity c θ p₁ - interpVelocity c θ p₂, p₁ - p₂⟫ =
      θ * ⟪relativisticVelocity c p₁ - relativisticVelocity c p₂, p₁ - p₂⟫ +
        (1 - θ) * ‖p₁ - p₂‖ ^ 2 by
    simp only [hsub, inner_add_left, inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq]]
  have hv := strictMono_inner_relativisticVelocity c p₁ p₂ hp
  have hn : 0 < ‖p₁ - p₂‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.mpr hp)
  rcases eq_or_lt_of_le hθ0 with rfl | hθpos
  · simp [hn]
  · exact add_pos_of_pos_of_nonneg (mul_pos hθpos hv) (mul_nonneg (sub_nonneg.mpr hθ1) hn.le)

/-- Global injectivity of $p \mapsto v_{c,\theta}(p)$ for $\theta \in [0, 1]$. -/
theorem injective_interpVelocity (c : WithTop ℝ)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    Function.Injective (interpVelocity (E := E) c θ) := by
  intro p₁ p₂ heq; by_contra hp
  have hpos := strictMono_inner_interpVelocity c hθ0 hθ1 p₁ p₂ hp
  rw [heq, sub_self, inner_zero_left] at hpos; exact lt_irrefl 0 hpos

/-- Fréchet differentiability of the inverse relativistic velocity $v_c^{-1}$ on $B_c(0)$. -/
theorem hasFDerivAt_relativisticVelocityInv {c : WithTop ℝ} {q : E}
    (hq : q ∈ velocityRange c) :
    HasFDerivAt (relativisticVelocityInv c)
      ((Real.sqrt (1 - invSpeedSq c * ‖q‖ ^ 2))⁻¹ • ContinuousLinearMap.id ℝ E +
        (invSpeedSq c / Real.sqrt (1 - invSpeedSq c * ‖q‖ ^ 2) ^ 3) •
          (innerSL ℝ q).smulRight q) q := by
  have hpos : 0 < 1 + (-invSpeedSq c) * ‖q‖ ^ 2 := by
    linarith [one_sub_invSpeedSq_mul_norm_sq_pos hq]
  have hinv : HasFDerivAt (fun y : E ↦ (Real.sqrt (1 - invSpeedSq c * ‖y‖ ^ 2))⁻¹)
      ((invSpeedSq c / Real.sqrt (1 - invSpeedSq c * ‖q‖ ^ 2) ^ 3) • innerSL ℝ q) q := by
    rw [show (fun y : E ↦ (Real.sqrt (1 - invSpeedSq c * ‖y‖ ^ 2))⁻¹) =
        fun y ↦ (Real.sqrt (1 + (-invSpeedSq c) * ‖y‖ ^ 2))⁻¹ from
        funext fun y ↦ by simp [sub_eq_add_neg]]
    refine (hasFDerivAt_inv_sqrt_one_add_mul_norm_sq hpos).congr_fderiv ?_
    ext h; simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, sub_eq_add_neg, neg_mul]; ring
  rw [show relativisticVelocityInv (E := E) c =
      (fun y : E ↦ (Real.sqrt (1 - invSpeedSq c * ‖y‖ ^ 2))⁻¹) • id from rfl]
  refine (hinv.smul (hasFDerivAt_id q)).congr_fderiv ?_
  ext h; simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, id_eq, smul_smul, smul_eq_mul]

/-- General-$d$ Jacobian determinant of $v_c^{-1}$ on $B_c(0) \subseteq E$ ($d = \dim_{\mathbb{R}} E
\ge 1$): $\det D v_c^{-1}(q) = (1 - c^{-2} \|q\|^2)^{-(d + 2)/2}$. -/
theorem det_fderiv_relativisticVelocityInv_eq_of_finrank_pos [FiniteDimensional ℝ E]
    (hd : 0 < Module.finrank ℝ E) {c : WithTop ℝ} {q : E} (hq : q ∈ velocityRange c) :
    LinearMap.det ((fderiv ℝ (relativisticVelocityInv c) q : E →L[ℝ] E) : E →ₗ[ℝ] E) =
      (Real.sqrt (1 - invSpeedSq c * ‖q‖ ^ 2))⁻¹ ^ (Module.finrank ℝ E + 2) := by
  have hpos : 0 < 1 - invSpeedSq c * ‖q‖ ^ 2 := one_sub_invSpeedSq_mul_norm_sq_pos hq
  set s := Real.sqrt (1 - invSpeedSq c * ‖q‖ ^ 2); have hs : 0 < s := Real.sqrt_pos.mpr hpos
  have hsq : s ^ 2 = 1 - invSpeedSq c * ‖q‖ ^ 2 := Real.sq_sqrt hpos.le
  rw [(hasFDerivAt_relativisticVelocityInv hq).fderiv, det_smul_id_add_smulRight_self hd,
    show s⁻¹ + invSpeedSq c / s ^ 3 * ‖q‖ ^ 2 = s⁻¹ ^ 3 by field_simp [hs.ne']; linarith]
  have hexp : Module.finrank ℝ E + 2 = (Module.finrank ℝ E - 1) + 3 := by omega
  rw [hexp, pow_add]

/-- Exact Jacobian determinant of $v_c^{-1}$ on $B_c(0) \subseteq \mathbb{R}^3$:
$\det D v_c^{-1}(q) = (1 - c^{-2} \|q\|^2)^{-5/2}$. -/
theorem det_fderiv_relativisticVelocityInv_eq {c : WithTop ℝ}
    {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ velocityRange c) :
    LinearMap.det ((fderiv ℝ (relativisticVelocityInv c) q :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :
      EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) =
      (Real.sqrt (1 - invSpeedSq c * ‖q‖ ^ 2))⁻¹ ^ 5 := by
  simpa [finrank_euclideanSpace_fin] using
    det_fderiv_relativisticVelocityInv_eq_of_finrank_pos (by simp) hq

end InterpolatedVelocity

/-! ### 6. Non-Vacuity Witnesses (`c = 1`, `c = 2`, `c = ⊤`) -/

section Witnesses

/-- Non-vacuity witness at unit speed of light $c = 1$: at $p_0 = e_0$, $\gamma_1(p_0) = \sqrt{2}$,
$v_1(p_0) \in B_1(0)$, $v_1^{-1}(v_1(p_0)) = p_0$, $v_{1,\theta}$ is injective, and
$\det D v_{1,\theta}(p_0) \ge 2^{-5/2} > 0$ for every $\theta \in [0, 1]$. -/
theorem relativisticVelocity_witness_one {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    let p₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 (1 : ℝ)
    lorentzFactor (1 : WithTop ℝ) p₀ = Real.sqrt 2 ∧
      relativisticVelocity (1 : WithTop ℝ) p₀ ∈ velocityRange (1 : WithTop ℝ) ∧
      relativisticVelocityInv (1 : WithTop ℝ) (relativisticVelocity (1 : WithTop ℝ) p₀) = p₀ ∧
      Function.Injective (interpVelocity (E := EuclideanSpace ℝ (Fin 3)) (1 : WithTop ℝ) θ) ∧
      0 < LinearMap.det ((interpVelocityDeriv (1 : WithTop ℝ) θ p₀ :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :
        EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) := by
  intro p₀; have hp₀ : ‖p₀‖ = 1 := by simp [p₀]
  have hc : (1 : WithTop ℝ) ≤ 1 := le_rfl
  exact ⟨by simp [lorentzFactor_apply, hp₀]; norm_num, relativisticVelocity_mem_velocityRange hc p₀,
    relativisticVelocityInv_relativisticVelocity 1 p₀, injective_interpVelocity 1 hθ0 hθ1,
    (pow_pos (inv_pos.mpr (lorentzFactor_pos 1 p₀)) 5).trans_le
      (inv_lorentzFactor_pow_five_le_det_interpVelocityDeriv 1 hθ0 hθ1 p₀)⟩

/-- Non-vacuity witness at finite speed of light $c = 2$: at $p_0 = 2 e_0$,
$\gamma_2(p_0) = \sqrt{2}$, $v_2(p_0) \in B_2(0)$, $v_{2,\theta}$ is injective, and
$\det D v_{2,\theta}(p_0) > 0$ for every $\theta \in [0, 1]$. -/
theorem relativisticVelocity_witness_two {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    let c₂ : WithTop ℝ := ((2 : ℝ) : WithTop ℝ)
    let p₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 (2 : ℝ)
    lorentzFactor c₂ p₀ = Real.sqrt 2 ∧
      relativisticVelocity c₂ p₀ ∈ velocityRange c₂ ∧
      Function.Injective (interpVelocity (E := EuclideanSpace ℝ (Fin 3)) c₂ θ) ∧
      0 < LinearMap.det ((interpVelocityDeriv c₂ θ p₀ :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :
        EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) := by
  intro c₂ p₀; have hp₀ : ‖p₀‖ = 2 := by simp [p₀]
  have hc : (1 : WithTop ℝ) ≤ c₂ := by rw [← WithTop.coe_one, WithTop.coe_le_coe]; norm_num
  exact ⟨by simp only [c₂, lorentzFactor_apply, invSpeedSq_coe, hp₀]; norm_num,
    relativisticVelocity_mem_velocityRange hc p₀, injective_interpVelocity c₂ hθ0 hθ1,
    (pow_pos (inv_pos.mpr (lorentzFactor_pos c₂ p₀)) 5).trans_le
      (inv_lorentzFactor_pow_five_le_det_interpVelocityDeriv c₂ hθ0 hθ1 p₀)⟩

/-- Non-vacuity witness in the Newtonian limit $c = \infty$ (`⊤`): for all $p \in \mathbb{R}^3$ and
$\theta \in \mathbb{R}$, $\gamma_\infty(p) = 1$, $v_{\infty,\theta}(p) = p$,
$D v_{\infty,\theta}(p) = I$, and $\det D v_{\infty,\theta}(p) = 1$. -/
theorem relativisticVelocity_witness_top (θ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    lorentzFactor (⊤ : WithTop ℝ) p = 1 ∧ interpVelocity (⊤ : WithTop ℝ) θ p = p ∧
      interpVelocityDeriv (⊤ : WithTop ℝ) θ p =
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) ∧
      LinearMap.det ((interpVelocityDeriv (⊤ : WithTop ℝ) θ p :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :
        EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) = 1 :=
  ⟨lorentzFactor_top p, interpVelocity_top θ p, interpVelocityDeriv_top θ p, by simp⟩

end Witnesses

end KineticTransport
