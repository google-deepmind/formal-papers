module

public import PaperLib.Analysis.ODE.Wronskian
public import TauCeti.Analysis.ODE.Periodic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.LinearAlgebra.Matrix.Charpoly.FinTwo
import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo

/-!
# Floquet Theory, Monodromy Conjugacy, and Hill's Discriminant Trichotomy

This module develops Floquet theory for periodic linear differential equations in complete real
Banach algebras and on real Banach spaces, together with Hill's discriminant stability and
instability trichotomy for planar trace-free periodic matrix systems.

## Main declarations

* `TauCeti.monodromyOp`: the monodromy element `linearPropagator p (t₀ + T) t₀` anchored at `t₀`
  over period `T`, with `TauCeti.monodromyOp_def`, `TauCeti.monodromyOp_zero_right`,
  `TauCeti.monodromyOp_zero_left`, `TauCeti.linearPropagator_add_period`,
  `TauCeti.monodromyOp_conj`, `TauCeti.monodromyOp_natCast_mul`, `TauCeti.charpoly_monodromyOp_eq`,
  `TauCeti.trace_monodromyOp_eq`, and `TauCeti.det_monodromyOp_eq_exp_integral_trace`.
* `TauCeti.IsFloquetRepresentation`, `TauCeti.floquetPeriodicFactor`: Floquet representations and
  periodic factors, with `TauCeti.isFloquetRepresentation_floquetPeriodicFactor`,
  `TauCeti.hasDerivAt_floquetPeriodicFactor`, `TauCeti.hasDerivAt_floquetPeriodicFactor_apply_iff`,
  `TauCeti.isFloquetRepresentation_two_mul_of_sq_eq_exp`,
  `TauCeti.exists_ne_zero_hasDerivAt_and_add_eq_smul_iff`, and
  `TauCeti.ker_twistedLinearOperator_ne_bot_iff_exists_ne_zero`.
* `TauCeti.hillDiscriminant`, `Matrix.hillCompanionMatrix`: Hill's discriminant and companion
  matrix, with `TauCeti.exists_pos_forall_norm_le_of_abs_hillDiscriminant_lt_two`,
  `TauCeti.exists_eigenvalues_of_two_lt_abs_hillDiscriminant`,
  `TauCeti.exists_exp_growth_of_two_lt_abs_hillDiscriminant`,
  `TauCeti.hillDiscriminant_eq_two_iff`, `TauCeti.hillDiscriminant_eq_neg_two_iff`,
  `TauCeti.exists_fin_two_elliptic_and_hyperbolic_hillDiscriminant`, and
  `TauCeti.exists_fin_two_isFloquetRepresentation_and_not`.
-/

public section

open Set intervalIntegral Polynomial
open scoped Matrix Matrix.Norms.Operator Topology

namespace TauCeti

/-! ### Monodromy Operators, Floquet Representations, and Hill's Discriminant -/

section Defs

variable {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]

/-- The **monodromy element** of a path `p : ℝ → B` in a real normed algebra over period `T`
anchored at initial time `t₀`, defined as `linearPropagator p (t₀ + T) t₀`. -/
noncomputable def monodromyOp (p : ℝ → B) (T t₀ : ℝ) : B :=
  linearPropagator p (t₀ + T) t₀

/-- Unfolded propagator formula for `TauCeti.monodromyOp`. -/
theorem monodromyOp_def (p : ℝ → B) (T t₀ : ℝ) :
    monodromyOp p T t₀ = linearPropagator p (t₀ + T) t₀ := by rfl

/-- At basepoint `t₀ = 0`, `TauCeti.monodromyOp` reduces to `dysonSeriesLeft p T`. -/
@[simp, grind =] theorem monodromyOp_zero_right (p : ℝ → B) (T : ℝ) :
    monodromyOp p T 0 = dysonSeriesLeft p T := by
  rw [monodromyOp_def, zero_add, linearPropagator_zero_right]

/-- Over zero period `T = 0`, the monodromy element of a continuous path is `1`. -/
@[simp, grind =] theorem monodromyOp_zero_left [CompleteSpace B] {p : ℝ → B} (hp : Continuous p)
    (t₀ : ℝ) : monodromyOp p 0 t₀ = 1 := by
  rw [monodromyOp_def, add_zero, linearPropagator_self hp]

/-- A pair `(P, Q)` consisting of `P : ℝ → B` and `Q : B` is a **Floquet representation of period
`T`** for `p : ℝ → B` if `P` is `T`-periodic, `P t` is a unit at every `t : ℝ`, and
`dysonSeriesLeft p t = P t * NormedSpace.exp (t • Q)` for all `t : ℝ`. -/
def IsFloquetRepresentation (p : ℝ → B) (T : ℝ) (P : ℝ → B) (Q : B) : Prop :=
  Function.Periodic P T ∧ (∀ t, IsUnit (P t)) ∧
    ∀ t, dysonSeriesLeft p t = P t * NormedSpace.exp (t • Q)

/-- Unfolded conjunction defining `TauCeti.IsFloquetRepresentation`. -/
theorem isFloquetRepresentation_def (p : ℝ → B) (T : ℝ) (P : ℝ → B) (Q : B) :
    IsFloquetRepresentation p T P Q = (Function.Periodic P T ∧ (∀ t, IsUnit (P t)) ∧
      ∀ t, dysonSeriesLeft p t = P t * NormedSpace.exp (t • Q)) := by rfl

/-- Characterization of `TauCeti.IsFloquetRepresentation` by periodicity, pointwise invertibility,
and exponential factorization of `dysonSeriesLeft p`. -/
@[grind =] theorem isFloquetRepresentation_iff {p : ℝ → B} {T : ℝ} {P : ℝ → B} {Q : B} :
    IsFloquetRepresentation p T P Q ↔ Function.Periodic P T ∧ (∀ t, IsUnit (P t)) ∧
      ∀ t, dysonSeriesLeft p t = P t * NormedSpace.exp (t • Q) := by rfl

/-- Evaluating a Floquet representation `(P, Q)` at `t = 0` forces `P 0 = 1`. -/
theorem IsFloquetRepresentation.apply_zero {p : ℝ → B} {T : ℝ} {P : ℝ → B} {Q : B}
    (h : IsFloquetRepresentation p T P Q) : P 0 = 1 := by
  simpa only [dysonSeriesLeft_zero, zero_smul, NormedSpace.exp_zero, mul_one, eq_comm] using h.2.2 0

/-- Every Floquet representation `(P, Q)` of period `T` for `p` satisfies
`dysonSeriesLeft p T = NormedSpace.exp (T • Q)`. -/
theorem IsFloquetRepresentation.dysonSeriesLeft_period {p : ℝ → B} {T : ℝ} {P : ℝ → B} {Q : B}
    (h : IsFloquetRepresentation p T P Q) :
    dysonSeriesLeft p T = NormedSpace.exp (T • Q) := by
  have hT := h.2.2 T
  have hP : P T = 1 := by simpa only [zero_add] using (h.1 0).trans h.apply_zero
  rwa [hP, one_mul] at hT

/-- **Hill's discriminant** (or **Floquet trace**) of a planar matrix path
`A : ℝ → Matrix (Fin 2) (Fin 2) ℝ` over period `T`, defined as `(dysonSeriesLeft A T).trace`. -/
noncomputable def hillDiscriminant (A : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (T : ℝ) : ℝ :=
  (dysonSeriesLeft A T).trace

/-- Unfolded trace formula for `TauCeti.hillDiscriminant`. -/
theorem hillDiscriminant_def (A : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (T : ℝ) :
    hillDiscriminant A T = (dysonSeriesLeft A T).trace := by rfl

/-- At period `T = 0`, Hill's discriminant of any planar matrix path equals `2`. -/
@[simp, grind =] theorem hillDiscriminant_zero (A : ℝ → Matrix (Fin 2) (Fin 2) ℝ) :
    hillDiscriminant A 0 = 2 := by simp [hillDiscriminant_def]

end Defs

/-! ### Period Shift, Monodromy Basepoint Conjugacy, and Multiplier Product -/

section MonodromyConjugacy

variable {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B] {p : ℝ → B}

/-- **Simultaneous period-shift invariance of the propagator.** If `p : ℝ → B` is continuous and
`T`-periodic, shifting both times by `T` leaves `linearPropagator p` unchanged. -/
theorem linearPropagator_add_period (hp : Continuous p) {T : ℝ} (hper : Function.Periodic p T)
    (t s : ℝ) :
    linearPropagator p (t + T) (s + T) = linearPropagator p t s := by
  have hY (τ : ℝ) : HasDerivAt (fun u ↦ linearPropagator p (u + T) (s + T))
      (p τ * linearPropagator p (τ + T) (s + T)) τ := by
    simpa [hper τ] using (hasDerivAt_linearPropagator_left hp (τ + T) (s + T)).comp_add_const τ T
  simpa [linearPropagator_self hp] using eq_linearPropagator_mul hp hY t s

/-- Every monodromy element `monodromyOp p T t₀` of a continuous path is a unit in `B`. -/
theorem isUnit_monodromyOp (hp : Continuous p) (T t₀ : ℝ) : IsUnit (monodromyOp p T t₀) :=
  monodromyOp_def p T t₀ ▸ isUnit_linearPropagator hp (t₀ + T) t₀

/-- **Monodromy basepoint conjugacy.** For a continuous `T`-periodic path `p : ℝ → B`, the
monodromy element anchored at `t₀` is conjugate to `monodromyOp p T 0` via
`linearPropagator p t₀ 0` and its inverse `linearPropagator p 0 t₀`. -/
theorem monodromyOp_conj (hp : Continuous p) {T : ℝ} (hper : Function.Periodic p T) (t₀ : ℝ) :
    monodromyOp p T t₀ =
      linearPropagator p t₀ 0 * monodromyOp p T 0 * linearPropagator p 0 t₀ := by
  rw [monodromyOp_def, monodromyOp_zero_right, linearPropagator_zero_right,
    linearPropagator_zero_left, linearPropagator_def, dysonSeriesLeft_add_of_periodic hp hper t₀]

/-- **Iterated-period monodromy power law.** For a continuous `T`-periodic path `p : ℝ → B` and
every `k : ℕ`, `monodromyOp p (k * T) t₀ = monodromyOp p T t₀ ^ k`. -/
theorem monodromyOp_natCast_mul (hp : Continuous p) {T : ℝ} (hper : Function.Periodic p T)
    (k : ℕ) (t₀ : ℝ) : monodromyOp p (k * T) t₀ = monodromyOp p T t₀ ^ k := by
  induction k with
  | zero => simp [monodromyOp_zero_left hp]
  | succ n ih =>
    have hs : t₀ + ((n + 1 : ℕ) : ℝ) * T = (t₀ + (n : ℝ) * T) + T := by push_cast; ring
    rw [monodromyOp_def, hs,
      ← linearPropagator_mul_linearPropagator hp ((t₀ + (n : ℝ) * T) + T) (t₀ + T) t₀,
      linearPropagator_add_period hp hper (t₀ + (n : ℝ) * T) t₀, ← monodromyOp_def,
      ← monodromyOp_def, ih, pow_succ]

end MonodromyConjugacy

section MatrixMonodromyInvariants

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Basepoint invariance of the monodromy characteristic polynomial.** For a continuous
`T`-periodic matrix path `A : ℝ → Matrix n n ℝ`, `(monodromyOp A T t₀).charpoly` is independent of
the basepoint `t₀`. -/
theorem charpoly_monodromyOp_eq {A : ℝ → Matrix n n ℝ} (hA : Continuous A) {T : ℝ}
    (hper : Function.Periodic A T) (t₀ : ℝ) :
    (monodromyOp A T t₀).charpoly = (dysonSeriesLeft A T).charpoly := by
  rw [monodromyOp_conj hA hper t₀, monodromyOp_zero_right, Matrix.charpoly_mul_comm,
    ← Matrix.mul_assoc, linearPropagator_mul_swap hA 0 t₀, Matrix.one_mul]

/-- **Basepoint invariance of the monodromy trace.** For a continuous `T`-periodic matrix path
`A : ℝ → Matrix n n ℝ`, `(monodromyOp A T t₀).trace` is independent of `t₀`. -/
theorem trace_monodromyOp_eq {A : ℝ → Matrix n n ℝ} (hA : Continuous A) {T : ℝ}
    (hper : Function.Periodic A T) (t₀ : ℝ) :
    (monodromyOp A T t₀).trace = (dysonSeriesLeft A T).trace := by
  rw [monodromyOp_conj hA hper t₀, monodromyOp_zero_right, Matrix.trace_mul_comm,
    ← Matrix.mul_assoc, linearPropagator_mul_swap hA 0 t₀, Matrix.one_mul]

/-- **Floquet multiplier product formula.** For a continuous `T`-periodic matrix path
`A : ℝ → Matrix n n ℝ` and any basepoint `t₀ : ℝ`,
`(monodromyOp A T t₀).det = Real.exp (∫ s in 0..T, (A s).trace)`. -/
theorem det_monodromyOp_eq_exp_integral_trace {A : ℝ → Matrix n n ℝ} (hA : Continuous A) {T : ℝ}
    (hper : Function.Periodic A T) (t₀ : ℝ) :
    (monodromyOp A T t₀).det = Real.exp (∫ s in 0..T, (A s).trace) := by
  rw [monodromyOp_conj hA hper t₀, monodromyOp_zero_right, Matrix.det_mul, Matrix.det_mul,
    mul_right_comm, ← Matrix.det_mul, linearPropagator_mul_swap hA t₀ 0, Matrix.det_one, one_mul,
    det_dysonSeriesLeft_matrix hA T]

end MatrixMonodromyInvariants

/-! ### Floquet Decompositions and Kinematic Change of Variables -/

section FloquetDecomposition

variable {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]

/-- The **Floquet periodic factor** associated with `p : ℝ → B` and `Q : B`, defined at `t : ℝ` by
`dysonSeriesLeft p t * NormedSpace.exp ((-t) • Q)`. -/
noncomputable def floquetPeriodicFactor (p : ℝ → B) (Q : B) (t : ℝ) : B :=
  dysonSeriesLeft p t * NormedSpace.exp ((-t) • Q)

/-- Unfolded formula for `TauCeti.floquetPeriodicFactor`. -/
theorem floquetPeriodicFactor_def (p : ℝ → B) (Q : B) (t : ℝ) :
    floquetPeriodicFactor p Q t = dysonSeriesLeft p t * NormedSpace.exp ((-t) • Q) := by rfl

/-- At `t = 0`, `TauCeti.floquetPeriodicFactor` evaluates to `1`. -/
@[simp, grind =] theorem floquetPeriodicFactor_zero (p : ℝ → B) (Q : B) :
    floquetPeriodicFactor p Q 0 = 1 := by simp [floquetPeriodicFactor_def]

variable [CompleteSpace B]

private noncomputable def floquetPeriodicFactorInv (p : ℝ → B) (Q : B) (t : ℝ) : B :=
  NormedSpace.exp (t • Q) * dysonSeries (-p) t

private theorem floquetPeriodicFactor_mul_inv {p : ℝ → B} (hp : Continuous p) (Q : B) (t : ℝ) :
    floquetPeriodicFactor p Q t * floquetPeriodicFactorInv p Q t = 1 := by
  rw [floquetPeriodicFactor_def, floquetPeriodicFactorInv,
    mul_assoc (dysonSeriesLeft p t), ← mul_assoc (NormedSpace.exp ((-t) • Q)),
    ← NormedSpace.exp_add_smul Q (-t) t, neg_add_cancel, zero_smul, NormedSpace.exp_zero, one_mul,
    dysonSeriesLeft_mul_dysonSeries_neg hp t]

private theorem floquetPeriodicFactorInv_mul {p : ℝ → B} (hp : Continuous p) (Q : B) (t : ℝ) :
    floquetPeriodicFactorInv p Q t * floquetPeriodicFactor p Q t = 1 := by
  rw [floquetPeriodicFactor_def, floquetPeriodicFactorInv,
    mul_assoc (NormedSpace.exp (t • Q)), ← mul_assoc (dysonSeries (-p) t),
    dysonSeries_neg_mul_dysonSeriesLeft hp t, one_mul, ← NormedSpace.exp_add_smul Q t (-t),
    add_neg_cancel, zero_smul, NormedSpace.exp_zero]

/-- Pointwise invertibility of `TauCeti.floquetPeriodicFactor` for continuous `p : ℝ → B`. -/
theorem isUnit_floquetPeriodicFactor {p : ℝ → B} (hp : Continuous p) (Q : B) (t : ℝ) :
    IsUnit (floquetPeriodicFactor p Q t) :=
  ⟨⟨floquetPeriodicFactor p Q t, floquetPeriodicFactorInv p Q t,
    floquetPeriodicFactor_mul_inv hp Q t, floquetPeriodicFactorInv_mul hp Q t⟩, rfl⟩

/-- **Floquet's decomposition theorem from an exponential logarithm.** If `p : ℝ → B` is continuous
and `T`-periodic and `NormedSpace.exp (T • Q) = dysonSeriesLeft p T`, then
`(floquetPeriodicFactor p Q, Q)` is a Floquet representation of period `T` for `p`. -/
theorem isFloquetRepresentation_floquetPeriodicFactor {p : ℝ → B} (hp : Continuous p) {T : ℝ}
    (hper : Function.Periodic p T) {Q : B} (hQ : NormedSpace.exp (T • Q) = dysonSeriesLeft p T) :
    IsFloquetRepresentation p T (floquetPeriodicFactor p Q) Q := by
  refine ⟨fun t ↦ ?_, isUnit_floquetPeriodicFactor hp Q, fun t ↦ by
    rw [floquetPeriodicFactor_def, mul_assoc, ← NormedSpace.exp_add_smul Q (-t) t, neg_add_cancel,
      zero_smul, NormedSpace.exp_zero, mul_one]⟩
  have hcancel : dysonSeriesLeft p T * NormedSpace.exp ((-T) • Q) = 1 := by
    rw [← hQ, ← NormedSpace.exp_add_smul Q T (-T), add_neg_cancel, zero_smul, NormedSpace.exp_zero]
  calc floquetPeriodicFactor p Q (t + T)
      = dysonSeriesLeft p t * (dysonSeriesLeft p T * NormedSpace.exp ((-T) • Q)) *
          NormedSpace.exp ((-t) • Q) := by
          rw [floquetPeriodicFactor_def, dysonSeriesLeft_add_of_periodic hp hper t, neg_add_rev,
            NormedSpace.exp_add_smul Q (-T) (-t)]
          simp only [mul_assoc]
    _ = floquetPeriodicFactor p Q t := by rw [hcancel, mul_one, floquetPeriodicFactor_def]

/-- **Operator differential equation for the Floquet periodic factor.** For every continuous
`p : ℝ → B` and `Q : B`, `P = floquetPeriodicFactor p Q` has derivative `p t * P t - P t * Q` at
every `t : ℝ`. -/
theorem hasDerivAt_floquetPeriodicFactor {p : ℝ → B} (hp : Continuous p) (Q : B) (t : ℝ) :
    HasDerivAt (floquetPeriodicFactor p Q)
      (p t * floquetPeriodicFactor p Q t - floquetPeriodicFactor p Q t * Q) t := by
  have hexp : HasDerivAt (fun s ↦ NormedSpace.exp ((-s) • Q))
      (-(NormedSpace.exp ((-t) • Q) * Q)) t := by
    simpa only [smul_neg, ← neg_smul, mul_neg] using hasDerivAt_exp_smul_const (𝕂 := ℝ) (-Q) t
  refine ((hasDerivAt_dysonSeriesLeft hp t).mul hexp).congr_deriv ?_
  simp only [floquetPeriodicFactor_def, mul_neg, mul_assoc, sub_eq_add_neg]

private theorem hasDerivAt_floquetPeriodicFactorInv {p : ℝ → B} (hp : Continuous p) (Q : B)
    (t : ℝ) :
    HasDerivAt (floquetPeriodicFactorInv p Q)
      (Q * floquetPeriodicFactorInv p Q t - floquetPeriodicFactorInv p Q t * p t) t := by
  refine ((hasDerivAt_exp_smul_const' (𝕂 := ℝ) Q t).mul
    (hasDerivAt_dysonSeries hp.neg t)).congr_deriv ?_
  simp only [floquetPeriodicFactorInv, Pi.neg_apply, mul_neg, mul_assoc, sub_eq_add_neg]

/-- **Two-period real Floquet theorem.** If `p : ℝ → B` is continuous and `T`-periodic and
`dysonSeriesLeft p T ^ 2 = NormedSpace.exp ((2 * T) • Q)`, then `(floquetPeriodicFactor p Q, Q)` is
a Floquet representation of period `2 * T` for `p`. -/
theorem isFloquetRepresentation_two_mul_of_sq_eq_exp {p : ℝ → B} (hp : Continuous p) {T : ℝ}
    (hper : Function.Periodic p T) {Q : B}
    (hQ : dysonSeriesLeft p T ^ 2 = NormedSpace.exp ((2 * T) • Q)) :
    IsFloquetRepresentation p (2 * T) (floquetPeriodicFactor p Q) Q := by
  have hper2 : Function.Periodic p (2 * T) := by simpa [two_mul] using hper.nat_mul 2
  have hdyson2 : dysonSeriesLeft p (2 * T) = dysonSeriesLeft p T ^ 2 := by
    simpa using dysonSeriesLeft_natCast_mul_of_periodic hp hper 2
  exact isFloquetRepresentation_floquetPeriodicFactor hp hper2 (hQ.symm.trans hdyson2.symm)

end FloquetDecomposition

/-! ### Kinematic Reduction and Bloch–Floquet Multipliers on Banach Spaces -/

section BanachFloquet

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- **Floquet kinematic change-of-variables equivalence.** On a real Banach space `X`, for any
continuous operator path `M : ℝ → X →L[ℝ] X`, constant operator `Q : X →L[ℝ] X`, and curve
`y : ℝ → X`, the transformed curve `x s = floquetPeriodicFactor M Q s (y s)` solves
`x' t = M t (x t)` everywhere on `ℝ` if and only if `y` solves `y' t = Q (y t)` on `ℝ`. -/
theorem hasDerivAt_floquetPeriodicFactor_apply_iff {M : ℝ → X →L[ℝ] X} (hM : Continuous M)
    (Q : X →L[ℝ] X) (y : ℝ → X) :
    (∀ t, HasDerivAt (fun s ↦ floquetPeriodicFactor M Q s (y s))
      (M t (floquetPeriodicFactor M Q t (y t))) t) ↔
      ∀ t, HasDerivAt y (Q (y t)) t := by
  constructor
  · intro hx t
    have hy_eq :
        y = fun s ↦ floquetPeriodicFactorInv M Q s (floquetPeriodicFactor M Q s (y s)) := by
      ext s
      rw [← mul_apply_eq_comp, floquetPeriodicFactorInv_mul hM Q s, one_apply_eq_self]
    have hd := (hasDerivAt_floquetPeriodicFactorInv hM Q t).clm_apply (hx t)
    rw [← hy_eq] at hd
    refine hd.congr_deriv ?_
    have hcancel : floquetPeriodicFactorInv M Q t (floquetPeriodicFactor M Q t (y t)) = y t := by
      rw [← mul_apply_eq_comp, floquetPeriodicFactorInv_mul hM Q t, one_apply_eq_self]
    simp only [sub_apply, mul_apply_eq_comp, hcancel]
    abel
  · intro hy t
    refine ((hasDerivAt_floquetPeriodicFactor hM Q t).clm_apply (hy t)).congr_deriv ?_
    simp only [sub_apply, mul_apply_eq_comp]
    abel

/-- **Bloch–Floquet multiplier characterization on Banach spaces.** For a continuous `T`-periodic
operator path `M : ℝ → X →L[ℝ] X` on a real Banach space `X` and `μ : ℝ`, `w' t = M t (w t)` admits
a nonzero solution with `w (t + T) = μ • w t` for all `t : ℝ` if and only if `dysonSeriesLeft M T`
admits a nonzero eigenvector with eigenvalue `μ`. -/
theorem exists_ne_zero_hasDerivAt_and_add_eq_smul_iff {M : ℝ → X →L[ℝ] X} (hM : Continuous M)
    {T : ℝ} (hper : Function.Periodic M T) (μ : ℝ) :
    (∃ w : ℝ → X, w ≠ 0 ∧ (∀ t, HasDerivAt w (M t (w t)) t) ∧ ∀ t, w (t + T) = μ • w t) ↔
      ∃ x₀ : X, x₀ ≠ 0 ∧ dysonSeriesLeft M T x₀ = μ • x₀ := by
  constructor
  · rintro ⟨w, hw_ne, hw_deriv, hw_twist⟩
    refine ⟨w 0, fun h0 ↦ hw_ne (funext fun t ↦ by
      rw [eq_dysonSeriesLeft_apply hM hw_deriv t, h0, map_zero, Pi.zero_apply]), ?_⟩
    exact (eq_dysonSeriesLeft_apply hM hw_deriv T).symm.trans
      (by simpa only [zero_add] using hw_twist 0)
  · rintro ⟨x₀, hx₀, heig⟩
    refine ⟨fun t ↦ dysonSeriesLeft M t x₀, ?_, hasDerivAt_dysonSeriesLeft_apply hM x₀, fun t ↦ ?_⟩
    · intro hzero
      have h0 := congrFun hzero 0
      exact hx₀ (by simpa only [dysonSeriesLeft_zero, one_apply_eq_self, Pi.zero_apply] using h0)
    · dsimp only
      rw [dysonSeriesLeft_add_of_periodic hM hper t, mul_apply_eq_comp, heig, map_smul]

/-- Bridge to `TauCeti.twistedLinearOperator`: `LinearMap.ker (twistedLinearOperator hM hper μ)` is
nontrivial if and only if `μ` is an eigenvalue of `dysonSeriesLeft M T`. -/
theorem ker_twistedLinearOperator_ne_bot_iff_exists_ne_zero {M : ℝ → X →L[ℝ] X}
    (hM : Continuous M) {T : ℝ} (hper : Function.Periodic M T) (μ : ℝ) :
    LinearMap.ker (twistedLinearOperator hM hper μ) ≠ ⊥ ↔
      ∃ x₀ : X, x₀ ≠ 0 ∧ dysonSeriesLeft M T x₀ = μ • x₀ := by
  rw [Submodule.ne_bot_iff]
  constructor
  · rintro ⟨w, hw_ker, hw_ne⟩
    exact (exists_ne_zero_hasDerivAt_and_add_eq_smul_iff hM hper μ).1
      ⟨w, fun h ↦ hw_ne (Subtype.ext h),
        fun t ↦ by simpa only [Submodule.coe_zero, Pi.zero_apply, add_zero] using
          (twistedLinearOperator_eq_iff hM hper w 0).1 hw_ker t,
        (mem_twistedContDiff.1 w.property).2⟩
  · rintro ⟨x₀, hx₀, heig⟩
    have hx_ker : x₀ ∈ LinearMap.ker (μ • 1 - (↑(dysonSeriesLeft M T) : X →ₗ[ℝ] X)) := by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self,
        ContinuousLinearMap.coe_coe, heig, sub_self]
    let w := (kerTwistedLinearOperatorEquiv hM hper μ).symm ⟨x₀, hx_ker⟩
    exact ⟨w.val, w.property, fun hw0 ↦ hx₀ (by
      simpa [w, dysonSeriesLeft_zero] using
        congrArg (fun u : twistedContDiff X T μ ↦ (u : ℝ → X) 0) hw0)⟩

end BanachFloquet

end TauCeti

/-! ### Companion Matrix of Hill's Equation and Matrix Vector Trajectories -/

namespace Matrix

/-- The trace-free `2 × 2` **Hill companion matrix** associated with `u''(t) + q(t) u(t) = 0`,
converting `(u, u')` into `(u, u')' = hillCompanionMatrix q t *ᵥ (u, u')`. -/
def hillCompanionMatrix (q : ℝ → ℝ) (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 0 else 1) else (if j = 0 then -q t else 0)

/-- Unfolded `Matrix.of` formula for `Matrix.hillCompanionMatrix`. -/
theorem hillCompanionMatrix_def (q : ℝ → ℝ) (t : ℝ) :
    hillCompanionMatrix q t = Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then 0 else 1) else (if j = 0 then -q t else 0) := by rfl

/-- Entrywise evaluation of `Matrix.hillCompanionMatrix`. -/
@[simp, grind =] theorem hillCompanionMatrix_apply (q : ℝ → ℝ) (t : ℝ) (i j : Fin 2) :
    hillCompanionMatrix q t i j =
      if i = 0 then (if j = 0 then 0 else 1) else (if j = 0 then -q t else 0) := by rfl

/-- The companion matrix `Matrix.hillCompanionMatrix q t` has trace identically `0` at every `t`. -/
@[simp, grind =] theorem trace_hillCompanionMatrix (q : ℝ → ℝ) (t : ℝ) :
    (hillCompanionMatrix q t).trace = 0 := by simp [Matrix.trace_fin_two]

/-- Periodicity of `q` transfers directly to `Matrix.hillCompanionMatrix q`. -/
theorem periodic_hillCompanionMatrix {q : ℝ → ℝ} {T : ℝ} (hq : Function.Periodic q T) :
    Function.Periodic (hillCompanionMatrix q) T := fun t ↦ by
  ext i j; fin_cases i <;> fin_cases j <;> simp [hq t]

/-- Continuity of `q` transfers directly to `Matrix.hillCompanionMatrix q`. -/
theorem continuous_hillCompanionMatrix {q : ℝ → ℝ} (hq : Continuous q) :
    Continuous (hillCompanionMatrix q) := by
  refine continuous_matrix fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> first | simpa using continuous_const | simpa using hq.neg

end Matrix

namespace TauCeti

section MatrixVectorODE

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Applying `dysonSeriesLeft A t` to `v : n → ℝ` solves `x' t = A t *ᵥ x t`. -/
theorem hasDerivAt_dysonSeriesLeft_mulVec {A : ℝ → Matrix n n ℝ} (hA : Continuous A)
    (v : n → ℝ) (t : ℝ) :
    HasDerivAt (fun s ↦ dysonSeriesLeft A s *ᵥ v) (A t *ᵥ (dysonSeriesLeft A t *ᵥ v)) t := by
  let L : Matrix n n ℝ →L[ℝ] (n → ℝ) := ((Matrix.mulVecBilin ℝ ℝ).flip v).toContinuousLinearMap
  rw [Matrix.mulVec_mulVec]
  exact L.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_dysonSeriesLeft hA t)

/-- Every global solution `x : ℝ → n → ℝ` of `x' t = A t *ᵥ x t` for continuous `A` satisfies
`x t = dysonSeriesLeft A t *ᵥ x 0`. -/
theorem eq_dysonSeriesLeft_mulVec {A : ℝ → Matrix n n ℝ} (hA : Continuous A)
    {x : ℝ → n → ℝ} (hx : ∀ t, HasDerivAt x (A t *ᵥ x t) t) (t : ℝ) :
    x t = dysonSeriesLeft A t *ᵥ x 0 := by
  let L : Matrix n n ℝ →L[ℝ] ((n → ℝ) →L[ℝ] (n → ℝ)) :=
    (LinearMap.toContinuousLinearMap.toLinearMap.comp
      (Matrix.mulVecBilin ℝ ℝ : Matrix n n ℝ →ₗ[ℝ] (n → ℝ) →ₗ[ℝ] (n → ℝ))).toContinuousLinearMap
  have hM : Continuous fun s ↦ L (A s) := L.continuous.comp hA
  exact congrFun (hM.eq_of_hasDerivAt_clm_apply hx
    (fun s ↦ hasDerivAt_dysonSeriesLeft_mulVec hA (x 0) s) (t₀ := 0) (by simp)) t

/-- **Bloch–Floquet multiplier characterization for matrix systems on `ℝⁿ`.** For a continuous
`T`-periodic `A : ℝ → Matrix n n ℝ` and `μ : ℝ`, `x' t = A t *ᵥ x t` admits a nonzero solution with
`x (t + T) = μ • x t` on `ℝ` if and only if
`∃ v : n → ℝ, v ≠ 0 ∧ dysonSeriesLeft A T *ᵥ v = μ • v`. -/
theorem exists_ne_zero_hasDerivAt_mulVec_and_add_eq_smul_iff {A : ℝ → Matrix n n ℝ}
    (hA : Continuous A) {T : ℝ} (hper : Function.Periodic A T) (μ : ℝ) :
    (∃ x : ℝ → n → ℝ, x ≠ 0 ∧ (∀ t, HasDerivAt x (A t *ᵥ x t) t) ∧ ∀ t, x (t + T) = μ • x t) ↔
      ∃ v : n → ℝ, v ≠ 0 ∧ dysonSeriesLeft A T *ᵥ v = μ • v := by
  constructor
  · rintro ⟨x, hx_ne, hx_deriv, hx_twist⟩
    refine ⟨x 0, fun h0 ↦ hx_ne (funext fun t ↦ funext fun i ↦ by
      simp [eq_dysonSeriesLeft_mulVec hA hx_deriv t, h0]), ?_⟩
    exact (eq_dysonSeriesLeft_mulVec hA hx_deriv T).symm.trans
      (by simpa only [zero_add] using hx_twist 0)
  · rintro ⟨v, hv_ne, heig⟩
    refine ⟨fun t ↦ dysonSeriesLeft A t *ᵥ v, ?_, hasDerivAt_dysonSeriesLeft_mulVec hA v,
      fun t ↦ ?_⟩
    · intro hzero
      exact hv_ne (funext fun i ↦ by
        simpa only [dysonSeriesLeft_zero, Matrix.one_mulVec, Pi.zero_apply] using
          congrFun (congrFun hzero 0) i)
    · dsimp only
      rw [dysonSeriesLeft_add_of_periodic hA hper t, ← Matrix.mulVec_mulVec, heig,
        Matrix.mulVec_smul]

end MatrixVectorODE

/-! ### Hill's Discriminant Stability and Instability Trichotomy -/

section HillDiscriminant

/-- **Unimodularity of the planar monodromy matrix.** If `A : ℝ → Matrix (Fin 2) (Fin 2) ℝ` is
continuous and `∫ s in 0..T, (A s).trace = 0`, then `(dysonSeriesLeft A T).det = 1`. -/
theorem det_dysonSeriesLeft_eq_one_of_integral_trace_eq_zero
    {A : ℝ → Matrix (Fin 2) (Fin 2) ℝ} (hA : Continuous A) {T : ℝ}
    (htr : ∫ s in 0..T, (A s).trace = 0) :
    (dysonSeriesLeft A T).det = 1 := by
  rw [det_dysonSeriesLeft_matrix hA T, htr, Real.exp_zero]

/-- **Characteristic polynomial of planar unimodular monodromy.** If `A` is continuous and
`∫ s in 0..T, (A s).trace = 0`, then `(dysonSeriesLeft A T).charpoly =
X ^ 2 - C (hillDiscriminant A T) * X + 1`. -/
theorem charpoly_dysonSeriesLeft_eq_of_integral_trace_eq_zero
    {A : ℝ → Matrix (Fin 2) (Fin 2) ℝ} (hA : Continuous A) {T : ℝ}
    (htr : ∫ s in 0..T, (A s).trace = 0) :
    (dysonSeriesLeft A T).charpoly = X ^ 2 - C (hillDiscriminant A T) * X + 1 := by
  rw [Matrix.charpoly_fin_two, det_dysonSeriesLeft_eq_one_of_integral_trace_eq_zero hA htr, map_one,
    hillDiscriminant_def]

/-- **Cayley–Hamilton identity for planar unimodular monodromy.** If `A` is continuous and
`∫ s in 0..T, (A s).trace = 0`, then
`dysonSeriesLeft A T ^ 2 - hillDiscriminant A T • dysonSeriesLeft A T + 1 = 0`. -/
theorem sq_dysonSeriesLeft_sub_hillDiscriminant_smul_add_one
    {A : ℝ → Matrix (Fin 2) (Fin 2) ℝ} (hA : Continuous A) {T : ℝ}
    (htr : ∫ s in 0..T, (A s).trace = 0) :
    dysonSeriesLeft A T ^ 2 - hillDiscriminant A T • dysonSeriesLeft A T + 1 = 0 := by
  rw [Matrix.sq_eq_trace_smul_sub_det_smul_one_fin_two,
    det_dysonSeriesLeft_eq_one_of_integral_trace_eq_zero hA htr, one_smul, hillDiscriminant_def]
  abel

private theorem dysonSeriesLeft_add_intCast_mul_of_periodic {B : Type*} [NormedRing B]
    [NormedAlgebra ℝ B] [CompleteSpace B] {p : ℝ → B} (hp : Continuous p) {T : ℝ}
    (hper : Function.Periodic p T) (r : ℝ) (k : ℤ) :
    dysonSeriesLeft p (r + k * T) =
      dysonSeriesLeft p r * (((isUnit_dysonSeriesLeft hp T).unit ^ k : Bˣ) : B) := by
  let u := (isUnit_dysonSeriesLeft hp T).unit
  change dysonSeriesLeft p (r + k * T) = dysonSeriesLeft p r * ((u ^ k : Bˣ) : B)
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [show r + (((n : ℤ) + 1 : ℤ) : ℝ) * T = (r + ((n : ℤ) : ℝ) * T) + T by push_cast; ring,
      dysonSeriesLeft_add_of_periodic hp hper, ih, zpow_add_one, Units.val_mul, IsUnit.unit_spec,
      mul_assoc]
  | pred n ih =>
    have hmul := dysonSeriesLeft_add_of_periodic hp hper (r + ((-(n : ℤ) - 1 : ℤ) : ℝ) * T)
    have hs : r + ((-(n : ℤ) - 1 : ℤ) : ℝ) * T + T = r + ((-(n : ℤ) : ℤ) : ℝ) * T := by
      push_cast; ring
    rw [hs,
      ih] at hmul
    rw [zpow_sub_one, Units.val_mul, ← mul_assoc, hmul, mul_assoc,
      ← IsUnit.unit_spec (isUnit_dysonSeriesLeft hp T), ← Units.val_mul, mul_inv_cancel,
      Units.val_one, mul_one]

private theorem exists_elliptic_zpow_norm_bound {M : Matrix (Fin 2) (Fin 2) ℝ} (hdet : M.det = 1)
    (htr : |M.trace| < 2) (u : (Matrix (Fin 2) (Fin 2) ℝ)ˣ)
    (hu : (u : Matrix (Fin 2) (Fin 2) ℝ) = M) :
    ∃ B > 0, ∀ k : ℤ,
      ‖((u ^ k : (Matrix (Fin 2) (Fin 2) ℝ)ˣ) : Matrix (Fin 2) (Fin 2) ℝ)‖ ≤ B := by
  set θ := Real.arccos (M.trace / 2)
  have hdiv1 : -1 < M.trace / 2 := by linarith [(abs_lt.1 htr).1]
  have hdiv2 : M.trace / 2 < 1 := by linarith [(abs_lt.1 htr).2]
  have hcos : Real.cos θ = M.trace / 2 := Real.cos_arccos hdiv1.le hdiv2.le
  have hsin_ne : Real.sin θ ≠ 0 :=
    (Real.sin_arccos (M.trace / 2) ▸ Real.sqrt_pos.2 (by nlinarith)).ne'
  let J : Matrix (Fin 2) (Fin 2) ℝ := (Real.sin θ)⁻¹ • (M - Real.cos θ • 1)
  have hM_eq : M = Real.cos θ • 1 + Real.sin θ • J := by
    simp only [J, smul_smul, mul_inv_cancel₀ hsin_ne, one_smul]; abel
  have hM_sq : M ^ 2 = M.trace • M - 1 := by
    simpa [hdet] using Matrix.sq_eq_trace_smul_sub_det_smul_one_fin_two M
  have hJ_sq : J ^ 2 = -1 := by
    have htr2 : M.trace = 2 * Real.cos θ := by linarith
    have hc2 : Real.cos θ ^ 2 - 1 = -(Real.sin θ ^ 2) := by
      linear_combination Real.cos_sq_add_sin_sq θ
    have hexp : (M - Real.cos θ • 1) ^ 2 =
        M ^ 2 - (2 * Real.cos θ) • M + (Real.cos θ ^ 2) • 1 := by
      rw [sq, sub_mul, mul_sub, mul_sub, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, ← sq,
        smul_mul_smul_comm, one_mul, ← sq]; module
    have hsub_sq : (M - Real.cos θ • 1) ^ 2 =
        (-(Real.sin θ ^ 2)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [hexp, hM_sq, htr2, ← hc2]; module
    dsimp only [J]
    rw [smul_pow, hsub_sq, smul_smul, inv_pow, mul_neg, inv_mul_cancel₀ (pow_ne_zero 2 hsin_ne),
      neg_one_smul]
  have step (a b : ℝ) :
      (Real.cos a • (1 : Matrix (Fin 2) (Fin 2) ℝ) + Real.sin a • J) *
        (Real.cos b • 1 + Real.sin b • J) =
        Real.cos (a + b) • 1 + Real.sin (a + b) • J := by
    rw [add_mul, mul_add, mul_add, smul_mul_smul_comm, smul_mul_smul_comm, smul_mul_smul_comm,
      smul_mul_smul_comm, one_mul, one_mul, mul_one, ← sq, hJ_sq, smul_neg, Real.cos_add,
      Real.sin_add]
    module
  have hu_inv : (↑u⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) = Real.cos (-θ) • 1 + Real.sin (-θ) • J := by
    have hprod : M * (Real.cos (-θ) • 1 + Real.sin (-θ) • J) = 1 := by
      rw [hM_eq, step, add_neg_cancel, Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero]
    calc (↑u⁻¹ : Matrix (Fin 2) (Fin 2) ℝ)
        = ((↑u⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) * u) * (Real.cos (-θ) • 1 + Real.sin (-θ) • J) := by
            rw [Matrix.mul_assoc, hu, hprod, mul_one]
      _ = Real.cos (-θ) • 1 + Real.sin (-θ) • J := by rw [Units.inv_mul, one_mul]
  have hzpow (k : ℤ) : ((u ^ k : (Matrix (Fin 2) (Fin 2) ℝ)ˣ) : Matrix (Fin 2) (Fin 2) ℝ) =
      Real.cos (k * θ) • 1 + Real.sin (k * θ) • J := by
    induction k using Int.induction_on with
    | zero => simp
    | succ n ih =>
      rw [zpow_add_one, Units.val_mul, ih, hu, hM_eq, step,
        show (((n : ℤ) : ℝ) * θ + θ) = (((n : ℤ) + 1 : ℤ) : ℝ) * θ by push_cast; ring]
    | pred n ih =>
      rw [zpow_sub_one, Units.val_mul, ih, hu_inv, step,
        show (((-(n : ℤ) : ℤ) : ℝ) * θ + -θ) = (((-(n : ℤ) - 1 : ℤ) : ℝ) * θ) by push_cast; ring]
  refine ⟨‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ + ‖J‖ + 1, by positivity, fun k ↦ ?_⟩
  rw [hzpow k]
  have h1 := norm_add_le (Real.cos (k * θ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) (Real.sin (k * θ) • J)
  simp only [norm_smul, Real.norm_eq_abs] at h1
  nlinarith [Real.abs_cos_le_one (k * θ), Real.abs_sin_le_one (k * θ),
    norm_nonneg (1 : Matrix (Fin 2) (Fin 2) ℝ), norm_nonneg J]

/-- **Hill's elliptic stability theorem (`|Δ| < 2`).** Let `A : ℝ → Matrix (Fin 2) (Fin 2) ℝ` be
continuous and `T`-periodic with `0 < T` and `∫ s in 0..T, (A s).trace = 0`. If
`|hillDiscriminant A T| < 2`, then there exists `C > 0` depending only on `A` and `T` such that
every global solution `x : ℝ → Fin 2 → ℝ` of `x' t = A t *ᵥ x t` satisfies
`‖x t‖ ≤ C * ‖x 0‖` for all `t : ℝ`. -/
theorem exists_pos_forall_norm_le_of_abs_hillDiscriminant_lt_two
    {A : ℝ → Matrix (Fin 2) (Fin 2) ℝ} (hA : Continuous A) {T : ℝ} (hT : 0 < T)
    (hper : Function.Periodic A T) (htr : ∫ s in 0..T, (A s).trace = 0)
    (hΔ : |hillDiscriminant A T| < 2) :
    ∃ C > 0, ∀ x : ℝ → Fin 2 → ℝ, (∀ t, HasDerivAt x (A t *ᵥ x t) t) →
      ∀ t : ℝ, ‖x t‖ ≤ C * ‖x 0‖ := by
  have hdet := det_dysonSeriesLeft_eq_one_of_integral_trace_eq_zero hA htr
  let u := (isUnit_dysonSeriesLeft hA T).unit
  obtain ⟨B, hB_pos, hB⟩ := exists_elliptic_zpow_norm_bound hdet
    (by rwa [← hillDiscriminant_def]) u (IsUnit.unit_spec (isUnit_dysonSeriesLeft hA T))
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((continuous_dysonSeriesLeft hA).continuousOn (s := Icc 0 T))
  set K₀ := max K 1
  refine ⟨K₀ * B, mul_pos (lt_of_lt_of_le zero_lt_one (le_max_right K 1)) hB_pos, fun x hx t ↦ ?_⟩
  set k : ℤ := ⌊t / T⌋
  set r : ℝ := t - k * T
  have hr0 : 0 ≤ r := by
    have hle := mul_le_mul_of_nonneg_right (Int.floor_le (t / T)) hT.le
    rw [div_mul_cancel₀ t hT.ne'] at hle; linarith
  have hrT : r ≤ T := by
    have hmul := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (t / T)) hT
    rw [div_mul_cancel₀ t hT.ne'] at hmul; linarith
  have hnorm_r : ‖dysonSeriesLeft A r‖ ≤ K₀ := (hK r ⟨hr0, hrT⟩).trans (le_max_left K 1)
  rw [eq_dysonSeriesLeft_mulVec hA hx t, show t = r + k * T by simp [r],
    dysonSeriesLeft_add_intCast_mul_of_periodic hA hper r k]
  exact ((Matrix.linfty_opNorm_mulVec _ _).trans
    (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))).trans
    (by gcongr; exact hB k)

/-- **Hill's hyperbolic multiplier splitting (`2 < |Δ|`).** Let `A : ℝ → Matrix (Fin 2) (Fin 2) ℝ`
be continuous with `∫ s in 0..T, (A s).trace = 0` and `2 < |hillDiscriminant A T|`. Setting
`μ₊ = (Δ + √(Δ² - 4)) / 2` and `μ₋ = (Δ - √(Δ² - 4)) / 2`, `M = dysonSeriesLeft A T` has `μ₊` and
`μ₋` as distinct real eigenvalues with `1 < |μ₊|` and `|μ₋| < 1` when `2 < Δ`, and `1 < |μ₋|` and
`|μ₊| < 1` when `Δ < -2`. -/
theorem exists_eigenvalues_of_two_lt_abs_hillDiscriminant
    {A : ℝ → Matrix (Fin 2) (Fin 2) ℝ} (hA : Continuous A) {T : ℝ}
    (htr : ∫ s in 0..T, (A s).trace = 0) (hΔ : 2 < |hillDiscriminant A T|) :
    let Δ := hillDiscriminant A T
    let μplus := (Δ + Real.sqrt (Δ ^ 2 - 4)) / 2
    let μminus := (Δ - Real.sqrt (Δ ^ 2 - 4)) / 2
    μplus ≠ μminus ∧
      (∃ v : Fin 2 → ℝ, v ≠ 0 ∧ dysonSeriesLeft A T *ᵥ v = μplus • v) ∧
      (∃ w : Fin 2 → ℝ, w ≠ 0 ∧ dysonSeriesLeft A T *ᵥ w = μminus • w) ∧
      (2 < Δ → 1 < |μplus| ∧ |μminus| < 1) ∧
      (Δ < -2 → 1 < |μminus| ∧ |μplus| < 1) := by
  intro Δ μplus μminus
  set M := dysonSeriesLeft A T
  have hdet : M.det = 1 := det_dysonSeriesLeft_eq_one_of_integral_trace_eq_zero hA htr
  have hMtr : M.trace = Δ := (hillDiscriminant_def A T).symm
  have hsq : 4 < Δ ^ 2 := by
    have h2 : (2 : ℝ) ^ 2 < |Δ| ^ 2 := sq_lt_sq.2 (by simpa using hΔ)
    rw [sq_abs] at h2; linarith
  have hdisc_pos : 0 < Δ ^ 2 - 4 := sub_pos.2 hsq
  have hsqrt_pos : 0 < Real.sqrt (Δ ^ 2 - 4) := Real.sqrt_pos.2 hdisc_pos
  have hsqrt_sq : Real.sqrt (Δ ^ 2 - 4) ^ 2 = Δ ^ 2 - 4 := Real.sq_sqrt hdisc_pos.le
  have heig (μ : ℝ) (hquad : μ ^ 2 - Δ * μ + 1 = 0) :
      ∃ v : Fin 2 → ℝ, v ≠ 0 ∧ M *ᵥ v = μ • v := by
    have hdet0 : (M - μ • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = 0 := by
      have hp := TauCeti.Matrix.det_smul_sub_smul_one_fin_two M 1 μ
      simp only [one_smul, hdet, one_pow, one_mul, hMtr] at hp; linarith
    obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet0
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hv0
    exact ⟨v, hv, hv0⟩
  have hqp : μplus ^ 2 - Δ * μplus + 1 = 0 := by dsimp [μplus]; nlinarith [hsqrt_sq]
  have hqm : μminus ^ 2 - Δ * μminus + 1 = 0 := by dsimp [μminus]; nlinarith [hsqrt_sq]
  have hprod : μplus * μminus = 1 := by dsimp [μplus, μminus]; nlinarith [hsqrt_sq]
  refine ⟨fun h ↦ by dsimp [μplus, μminus] at h; linarith, heig μplus hqp, heig μminus hqm,
    fun h2 ↦ ?_, fun h2 ↦ ?_⟩
  · have hp1 : 1 < μplus := by dsimp [μplus]; linarith
    have hm_pos : 0 < μminus := by nlinarith [hprod, hp1]
    exact ⟨by rw [abs_of_pos (by linarith)]; exact hp1,
      by rw [abs_of_pos hm_pos]; nlinarith [hprod, hp1, hm_pos]⟩
  · have hm1 : μminus < -1 := by dsimp [μminus]; linarith
    have hp_neg : μplus < 0 := by nlinarith [hprod, hm1]
    exact ⟨by rw [abs_of_neg (by linarith)]; linarith,
      by rw [abs_of_neg hp_neg]; nlinarith [hprod, hm1, hp_neg]⟩

/-- **Hill's hyperbolic instability theorem (`2 < |Δ|`).** Let `A : ℝ → Matrix (Fin 2) (Fin 2) ℝ`
be continuous and `T`-periodic with `0 < T` and `∫ s in 0..T, (A s).trace = 0`. If
`2 < |hillDiscriminant A T|`, then there exist a global solution `x : ℝ → Fin 2 → ℝ` of
`x' t = A t *ᵥ x t` and constants `lam > 0` and `c > 0` such that
`c * Real.exp (lam * (k * T)) ≤ ‖x (k * T)‖` for every `k : ℕ`, and `x` is unbounded on `[0, ∞)`. -/
theorem exists_exp_growth_of_two_lt_abs_hillDiscriminant
    {A : ℝ → Matrix (Fin 2) (Fin 2) ℝ} (hA : Continuous A) {T : ℝ} (hT : 0 < T)
    (hper : Function.Periodic A T) (htr : ∫ s in 0..T, (A s).trace = 0)
    (hΔ : 2 < |hillDiscriminant A T|) :
    ∃ x : ℝ → Fin 2 → ℝ, (∀ t, HasDerivAt x (A t *ᵥ x t) t) ∧
      (∃ lam > 0, ∃ c > 0, ∀ k : ℕ, c * Real.exp (lam * (k * T)) ≤ ‖x (k * T)‖) ∧
      ∀ B : ℝ, ∃ t ≥ 0, B < ‖x t‖ := by
  have hsplit := exists_eigenvalues_of_two_lt_abs_hillDiscriminant hA htr hΔ
  obtain ⟨μ, hμ_gt, v, hv_ne, hv_eig⟩ :
      ∃ μ : ℝ, 1 < |μ| ∧ ∃ v : Fin 2 → ℝ, v ≠ 0 ∧ dysonSeriesLeft A T *ᵥ v = μ • v := by
    rcases lt_abs.1 hΔ with hpos | hneg
    · exact ⟨_, (hsplit.2.2.2.1 hpos).1, hsplit.2.1⟩
    · exact ⟨_, (hsplit.2.2.2.2 (by linarith)).1, hsplit.2.2.1⟩
  let x : ℝ → Fin 2 → ℝ := fun t ↦ dysonSeriesLeft A t *ᵥ v
  have hv_pow (k : ℕ) : (dysonSeriesLeft A T ^ k) *ᵥ v = (μ ^ k) • v := by
    induction k with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hv_eig, smul_smul, pow_succ]
  set lam := Real.log |μ| / T
  have hlam_pos : 0 < lam := div_pos (Real.log_pos hμ_gt) hT
  have hc_pos : 0 < ‖v‖ := norm_pos_iff.2 hv_ne
  have hexp_eq (k : ℕ) : ‖v‖ * Real.exp (lam * (k * T)) = ‖x (k * T)‖ := by
    have hexp_k : Real.exp (lam * (k * T)) = |μ| ^ k := by
      rw [show lam * (k * T) = Real.log |μ| * k by dsimp [lam]; field_simp [hT.ne'],
        Real.exp_mul, Real.exp_log (zero_lt_one.trans hμ_gt), Real.rpow_natCast]
    dsimp only [x]
    rw [dysonSeriesLeft_natCast_mul_of_periodic hA hper k, hv_pow k, norm_smul, Real.norm_eq_abs,
      abs_pow, hexp_k, mul_comm]
  refine ⟨x, hasDerivAt_dysonSeriesLeft_mulVec hA v,
    ⟨lam, hlam_pos, ‖v‖, hc_pos, fun k ↦ (hexp_eq k).le⟩, fun B ↦ ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_gt ((max B 0 / ‖v‖ + 1) / (lam * T))
  refine ⟨k * T, by positivity, ?_⟩
  rw [← hexp_eq k]
  have hk' : max B 0 / ‖v‖ + 1 < Real.exp (lam * (k * T)) := by
    have hm := (div_lt_iff₀ (mul_pos hlam_pos hT)).1 hk
    linarith [Real.add_one_le_exp (lam * (k * T)),
      show (k : ℝ) * (lam * T) = lam * ((k : ℝ) * T) by ring]
  have hmax : max B 0 < ‖v‖ * (max B 0 / ‖v‖ + 1) := by
    rw [mul_add, mul_div_cancel₀ _ hc_pos.ne', mul_one]; linarith
  exact (le_max_left B 0).trans_lt (hmax.trans (mul_lt_mul_of_pos_left hk' hc_pos))

/-- **Hill's parabolic periodic boundary (`Δ = 2`).** For a continuous `T`-periodic planar matrix
path `A` with `∫ s in 0..T, (A s).trace = 0`, `hillDiscriminant A T = 2` holds if and only if
`x' t = A t *ᵥ x t` admits a nonzero `T`-periodic solution on `ℝ`. -/
theorem hillDiscriminant_eq_two_iff {A : ℝ → Matrix (Fin 2) (Fin 2) ℝ} (hA : Continuous A) {T : ℝ}
    (hper : Function.Periodic A T) (htr : ∫ s in 0..T, (A s).trace = 0) :
    hillDiscriminant A T = 2 ↔
      ∃ x : ℝ → Fin 2 → ℝ, x ≠ 0 ∧ (∀ t, HasDerivAt x (A t *ᵥ x t) t) ∧
        Function.Periodic x T := by
  have hchar := Matrix.det_one_sub_eq_two_sub_trace_of_det_eq_one
    (det_dysonSeriesLeft_eq_one_of_integral_trace_eq_zero hA htr)
  have htw := exists_ne_zero_hasDerivAt_mulVec_and_add_eq_smul_iff hA hper 1
  simp only [one_smul] at htw
  change hillDiscriminant A T = 2 ↔
    ∃ x : ℝ → Fin 2 → ℝ, x ≠ 0 ∧ (∀ t, HasDerivAt x (A t *ᵥ x t) t) ∧ ∀ t, x (t + T) = x t
  rw [htw, show (∃ v : Fin 2 → ℝ, v ≠ 0 ∧ dysonSeriesLeft A T *ᵥ v = v) ↔
      (1 - dysonSeriesLeft A T).det = 0 from
    (exists_congr fun v ↦ and_congr_right fun _ ↦ by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero, eq_comm]).symm.trans
      Matrix.exists_mulVec_eq_zero_iff, hchar, hillDiscriminant_def]
  constructor <;> intro h <;> linarith

/-- **Hill's parabolic antiperiodic boundary (`Δ = -2`).** For a continuous `T`-periodic planar
matrix path `A` with `∫ s in 0..T, (A s).trace = 0`, `hillDiscriminant A T = -2` holds if and only
if `x' t = A t *ᵥ x t` admits a nonzero `T`-antiperiodic solution (`x (t + T) = -x t`) on `ℝ`. -/
theorem hillDiscriminant_eq_neg_two_iff {A : ℝ → Matrix (Fin 2) (Fin 2) ℝ} (hA : Continuous A)
    {T : ℝ} (hper : Function.Periodic A T) (htr : ∫ s in 0..T, (A s).trace = 0) :
    hillDiscriminant A T = -2 ↔
      ∃ x : ℝ → Fin 2 → ℝ, x ≠ 0 ∧ (∀ t, HasDerivAt x (A t *ᵥ x t) t) ∧
        ∀ t, x (t + T) = -x t := by
  have hchar := Matrix.det_one_add_eq_two_add_trace_of_det_eq_one
    (det_dysonSeriesLeft_eq_one_of_integral_trace_eq_zero hA htr)
  have htw := exists_ne_zero_hasDerivAt_mulVec_and_add_eq_smul_iff hA hper (-1)
  simp only [neg_one_smul] at htw
  rw [htw, show (∃ v : Fin 2 → ℝ, v ≠ 0 ∧ dysonSeriesLeft A T *ᵥ v = -v) ↔
      (1 + dysonSeriesLeft A T).det = 0 from
    (exists_congr fun v ↦ and_congr_right fun _ ↦ by
      rw [Matrix.add_mulVec, Matrix.one_mulVec, add_eq_zero_iff_neg_eq, eq_comm]).symm.trans
      Matrix.exists_mulVec_eq_zero_iff, hchar, hillDiscriminant_def]
  constructor <;> intro h <;> linarith

end HillDiscriminant

end TauCeti

/-! ### Nontrivial `2 × 2` Witnesses for Hill Systems and Floquet Obstructions -/

namespace TauCeti

section FloquetWitnesses

private def hillHypGen : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else 1

private noncomputable def hillRotFund (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Real.cos t • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
    Real.sin t • Matrix.hillCompanionMatrix (fun _ ↦ 1) 0

private noncomputable def hillSqueezeFund (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Real.cosh t • (1 : Matrix (Fin 2) (Fin 2) ℝ) + Real.sinh t • hillHypGen

private noncomputable def hillRotatingHypCoeff (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Real.pi • Matrix.hillCompanionMatrix (fun _ ↦ 1) 0 +
    hillRotFund (Real.pi * t) * hillHypGen * hillRotFund (-(Real.pi * t))

private theorem hillRotFund_zero : hillRotFund 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [hillRotFund]

private theorem hillRotFund_neg_mul (a : ℝ) : hillRotFund (-a) * hillRotFund a = 1 := by
  have hadd (x y : ℝ) : hillRotFund (x + y) = hillRotFund x * hillRotFund y := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [hillRotFund, Matrix.mul_apply, Fin.sum_univ_two, Real.cos_add, Real.sin_add] <;> ring
  rw [← hadd, neg_add_cancel, hillRotFund_zero]

private theorem hillSqueezeFund_zero : hillSqueezeFund 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [hillSqueezeFund, hillHypGen]

private theorem hasDerivAt_hillRotFund (t : ℝ) :
    HasDerivAt hillRotFund (Matrix.hillCompanionMatrix (fun _ ↦ 1) 0 * hillRotFund t) t := by
  refine (((Real.hasDerivAt_cos t).smul_const _).add
    ((Real.hasDerivAt_sin t).smul_const _)).congr_deriv ?_
  ext i j; fin_cases i <;> fin_cases j <;> simp [hillRotFund, Matrix.mul_apply, Fin.sum_univ_two]

private theorem hasDerivAt_hillSqueezeFund (t : ℝ) :
    HasDerivAt hillSqueezeFund (hillHypGen * hillSqueezeFund t) t := by
  refine (((Real.hasDerivAt_cosh t).smul_const _).add
    ((Real.hasDerivAt_sinh t).smul_const _)).congr_deriv ?_
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [hillSqueezeFund, hillHypGen, Matrix.mul_apply, Fin.sum_univ_two]

private theorem neg_two_le_trace_exp_of_det_eq_one {Q : Matrix (Fin 2) (Fin 2) ℝ} (T : ℝ)
    (hdet : (NormedSpace.exp (T • Q)).det = 1) :
    -2 ≤ (NormedSpace.exp (T • Q)).trace := by
  let B : Matrix (Fin 2) (Fin 2) ℝ := NormedSpace.exp ((T / 2) • Q)
  have hsq : B ^ 2 = NormedSpace.exp (T • Q) := by
    calc B ^ 2 = NormedSpace.exp ((T / 2) • Q) * NormedSpace.exp ((T / 2) • Q) := sq B
      _ = NormedSpace.exp ((T / 2 + T / 2) • Q) :=
            (NormedSpace.exp_add_smul (𝕂 := ℝ) Q (T / 2) (T / 2)).symm
      _ = NormedSpace.exp (T • Q) := by rw [add_halves]
  have hB_pos : 0 < B.det := by
    rw [show B = dysonSeriesLeft (fun _ ↦ Q) (T / 2) from (dysonSeriesLeft_const Q (T / 2)).symm,
      det_dysonSeriesLeft_matrix continuous_const]
    exact Real.exp_pos _
  have hB_det : B.det = 1 := by
    have hsq_det : B.det ^ 2 = 1 := by rw [← Matrix.det_pow, hsq, hdet]
    nlinarith [hB_pos]
  rw [← hsq, Matrix.sq_eq_trace_smul_sub_det_smul_one_fin_two, hB_det, one_smul, Matrix.trace_sub,
    Matrix.trace_smul, smul_eq_mul]
  simp only [Matrix.trace_fin_two, Matrix.one_apply_eq]
  nlinarith [sq_nonneg (B 0 0 + B 1 1)]

/-- Concrete `[Nontrivial]` `2 × 2` witnesses realizing both the elliptic regime `|Δ| < 2`
(at period `π / 2` for `u'' + u = 0`, where `Δ = 0`) and the hyperbolic regime `2 < |Δ|` (at period
`1` for `u'' - u = 0`, where `Δ = 2 cosh 1 > 2`) of Hill's discriminant theorem. -/
theorem exists_fin_two_elliptic_and_hyperbolic_hillDiscriminant :
    (∃ A : ℝ → Matrix (Fin 2) (Fin 2) ℝ, ∃ T > 0, Continuous A ∧ Function.Periodic A T ∧
      (∫ s in 0..T, (A s).trace = 0) ∧ |hillDiscriminant A T| < 2) ∧
    (∃ A : ℝ → Matrix (Fin 2) (Fin 2) ℝ, ∃ T > 0, Continuous A ∧ Function.Periodic A T ∧
      (∫ s in 0..T, (A s).trace = 0) ∧ 2 < |hillDiscriminant A T|) := by
  have hR_dyson (t : ℝ) :
      dysonSeriesLeft (Matrix.hillCompanionMatrix (fun _ ↦ 1)) t = hillRotFund t := by
    simpa only [hillRotFund_zero, mul_one] using (eq_dysonSeriesLeft_mul
      (Matrix.continuous_hillCompanionMatrix continuous_const) hasDerivAt_hillRotFund t).symm
  have hS_dyson (t : ℝ) : dysonSeriesLeft (fun _ ↦ hillHypGen) t = hillSqueezeFund t := by
    simpa only [hillSqueezeFund_zero, mul_one] using
      (eq_dysonSeriesLeft_mul continuous_const hasDerivAt_hillSqueezeFund t).symm
  refine ⟨⟨Matrix.hillCompanionMatrix (fun _ ↦ 1), Real.pi / 2, by positivity,
      Matrix.continuous_hillCompanionMatrix continuous_const,
      Matrix.periodic_hillCompanionMatrix (fun _ ↦ rfl), by simp, ?_⟩,
    ⟨fun _ ↦ hillHypGen, 1, zero_lt_one, continuous_const, fun _ ↦ rfl,
      by simp [hillHypGen, Matrix.trace_fin_two], ?_⟩⟩
  · rw [hillDiscriminant_def, hR_dyson]
    simp [hillRotFund, Matrix.trace_fin_two]
  · rw [hillDiscriminant_def, hS_dyson]
    have htr : (hillSqueezeFund 1).trace = 2 * Real.cosh 1 := by
      simp [hillSqueezeFund, hillHypGen, Matrix.trace_fin_two]; ring
    rw [htr, abs_of_pos (by linarith [Real.one_lt_cosh.2 one_ne_zero])]
    linarith [Real.one_lt_cosh.2 one_ne_zero]

/-- Concrete `[Nontrivial]` `2 × 2` positive and negative witnesses for
`TauCeti.IsFloquetRepresentation`: the harmonic companion system admits a real period-`1` Floquet
representation, whereas the `1`-periodic rotating hyperbolic system admits **no** real period-`1`
Floquet representation `(P, Q)`. -/
theorem exists_fin_two_isFloquetRepresentation_and_not :
    (∃ A : ℝ → Matrix (Fin 2) (Fin 2) ℝ, Continuous A ∧ Function.Periodic A 1 ∧
      ∃ P Q, IsFloquetRepresentation A 1 P Q) ∧
    (∃ A : ℝ → Matrix (Fin 2) (Fin 2) ℝ, Continuous A ∧ Function.Periodic A 1 ∧
      ¬ ∃ P Q, IsFloquetRepresentation A 1 P Q) := by
  let S₀ := Matrix.hillCompanionMatrix (fun _ ↦ 1) 0
  have hrot_cont : Continuous hillRotFund :=
    show Continuous fun t ↦
      Real.cos t • (1 : Matrix (Fin 2) (Fin 2) ℝ) + Real.sin t • S₀ by fun_prop
  have hcont : Continuous hillRotatingHypCoeff :=
    show Continuous fun t ↦
      Real.pi • S₀ + hillRotFund (Real.pi * t) * hillHypGen * hillRotFund (-(Real.pi * t)) by
      fun_prop
  have hper : Function.Periodic hillRotatingHypCoeff 1 := fun t ↦ by
    have h1 : hillRotFund (Real.pi * (t + 1)) = -hillRotFund (Real.pi * t) := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [hillRotFund, mul_add, Real.cos_add_pi, Real.sin_add_pi]
    have h2 : hillRotFund (-(Real.pi * (t + 1))) = -hillRotFund (-(Real.pi * t)) := by
      have harg : -(Real.pi * (t + 1)) = -(Real.pi * t) - Real.pi := by ring
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [hillRotFund, harg, Real.cos_sub_pi, Real.sin_sub_pi]
    simp only [hillRotatingHypCoeff, h1, h2, neg_mul, mul_neg, neg_neg]
  refine ⟨⟨fun _ ↦ S₀, continuous_const, fun _ ↦ rfl, floquetPeriodicFactor (fun _ ↦ S₀) S₀, S₀,
      isFloquetRepresentation_floquetPeriodicFactor continuous_const (fun _ ↦ rfl) (by simp)⟩,
    ⟨hillRotatingHypCoeff, hcont, hper, ?_⟩⟩
  rintro ⟨P, Q, hPQ⟩
  have htr_zero (t : ℝ) : (hillRotatingHypCoeff t).trace = 0 := by
    rw [hillRotatingHypCoeff, Matrix.trace_add, Matrix.trace_smul,
      Matrix.trace_mul_comm (hillRotFund (Real.pi * t) * hillHypGen), ← Matrix.mul_assoc,
      hillRotFund_neg_mul, Matrix.one_mul]
    simp [hillHypGen, Matrix.trace_fin_two]
  have hdyson : dysonSeriesLeft hillRotatingHypCoeff 1 =
      hillRotFund (Real.pi * 1) * hillSqueezeFund 1 := by
    have hd (s : ℝ) : HasDerivAt (fun τ ↦ hillRotFund (Real.pi * τ) * hillSqueezeFund τ)
        (hillRotatingHypCoeff s * (hillRotFund (Real.pi * s) * hillSqueezeFund s)) s := by
      have hlin := (hasDerivAt_id s).const_mul Real.pi
      have hc : HasDerivAt (fun τ ↦ Real.cos (Real.pi * τ))
          (-Real.sin (Real.pi * s) * Real.pi) s := by
        simpa [Function.comp_def] using (Real.hasDerivAt_cos (Real.pi * id s)).comp s hlin
      have hs : HasDerivAt (fun τ ↦ Real.sin (Real.pi * τ))
          (Real.cos (Real.pi * s) * Real.pi) s := by
        simpa [Function.comp_def] using (Real.hasDerivAt_sin (Real.pi * id s)).comp s hlin
      have h1 : HasDerivAt (fun τ ↦ hillRotFund (Real.pi * τ))
          ((Real.pi • S₀) * hillRotFund (Real.pi * s)) s :=
        (((hc.smul_const _).add (hs.smul_const _)).congr_deriv (by
          ext i j; fin_cases i <;> fin_cases j <;>
            simp [S₀, hillRotFund, Matrix.mul_apply, Fin.sum_univ_two] <;> ring))
      refine (h1.mul (hasDerivAt_hillSqueezeFund s)).congr_deriv ?_
      rw [hillRotatingHypCoeff, add_mul, Matrix.mul_assoc,
        show (hillRotFund (Real.pi * s) * hillHypGen * hillRotFund (-(Real.pi * s))) *
            (hillRotFund (Real.pi * s) * hillSqueezeFund s) =
            hillRotFund (Real.pi * s) * (hillHypGen * hillSqueezeFund s) by
          calc _ = hillRotFund (Real.pi * s) * hillHypGen *
                  (hillRotFund (-(Real.pi * s)) * hillRotFund (Real.pi * s)) *
                  hillSqueezeFund s := by simp only [Matrix.mul_assoc]
            _ = _ := by rw [hillRotFund_neg_mul, Matrix.mul_one, Matrix.mul_assoc]]
    simpa only [mul_zero, hillRotFund_zero, hillSqueezeFund_zero, mul_one] using
      (eq_dysonSeriesLeft_mul hcont hd 1).symm
  have hexp : dysonSeriesLeft hillRotatingHypCoeff 1 = NormedSpace.exp ((1 : ℝ) • Q) :=
    hPQ.dysonSeriesLeft_period
  have hdet1 : (NormedSpace.exp ((1 : ℝ) • Q)).det = 1 := by
    rw [← congrArg Matrix.det hexp]
    exact det_dysonSeriesLeft_eq_one_of_integral_trace_eq_zero hcont (by simp [htr_zero])
  have hge := neg_two_le_trace_exp_of_det_eq_one 1 hdet1
  rw [← congrArg Matrix.trace hexp, hdyson] at hge
  have htr : (hillRotFund (Real.pi * 1) * hillSqueezeFund 1).trace = -(2 * Real.cosh 1) := by
    have hpi : hillRotFund (Real.pi * 1) = -1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [hillRotFund]
    rw [hpi, neg_one_mul, Matrix.trace_neg]
    simp [hillSqueezeFund, hillHypGen, Matrix.trace_fin_two]; ring
  linarith [hge, htr, Real.one_lt_cosh.2 one_ne_zero]

end FloquetWitnesses

end TauCeti

end
