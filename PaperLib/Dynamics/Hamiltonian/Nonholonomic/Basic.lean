module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import PaperLib.Dynamics.Hamiltonian.NoncanonicalPoisson.Basic

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse

/-!
# Nonholonomic Mechanics: Transpositional Rule and Variation Geometry

Coordinate calculus, transpositional variation identities, and linear/affine variation geometry
for nonholonomic mechanical systems on $\mathbb{R}^n$ (`Fin n → ℝ`) with $\kappa$ kinematic
constraints (`Fin κ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ`).

## Main declarations

- **State–velocity–time partials**: `PaperLib.Dynamics.posPartial`, `PaperLib.Dynamics.velPartial`,
  `PaperLib.Dynamics.timePartial`, algebraic rules (`const`, `add`, `sub`, `neg`, `const_mul`,
  `mul`, `finset_sum`), Schwarz symmetries (`PaperLib.Dynamics.posPartial_velPartial_comm`,
  `PaperLib.Dynamics.posPartial_timePartial_comm`, `PaperLib.Dynamics.velPartial_timePartial_comm`),
  and curve differentiability (`PaperLib.Dynamics.differentiableAt_velPartial_along`,
  `PaperLib.Dynamics.differentiableAt_posPartial_along`).
- **Total and jet time derivatives**: `PaperLib.Dynamics.totalDeriv`,
  `PaperLib.Dynamics.totalDeriv_eq_sum`, `PaperLib.Dynamics.totalTimeJet`,
  `PaperLib.Dynamics.velPartial_totalTimeJet`,
  `PaperLib.Dynamics.deriv_posPartial_eq_posPartial_totalTimeJet`,
  `PaperLib.Dynamics.lagrangianDeriv_totalTimeJet_eq_zero`.
- **Lagrangian derivatives and transpositional rule**: `PaperLib.Dynamics.lagrangianDeriv`,
  linearity and Leibniz rules (`PaperLib.Dynamics.lagrangianDeriv_mul`,
  `PaperLib.Dynamics.lagrangianDeriv_stateTime_mul`), `PaperLib.Dynamics.cetaevVar`,
  `PaperLib.Dynamics.totalVar`, and `PaperLib.Dynamics.transpositionalRule`.
- **Constraint Jacobians and variation spaces**: `PaperLib.Dynamics.posJacobian`,
  `PaperLib.Dynamics.velJacobian`, `PaperLib.Dynamics.lagrangianDerivMatrix`,
  `PaperLib.Dynamics.lagrangianDerivMatrix_eq_deriv_velJacobian_sub_posJacobian`,
  `PaperLib.Dynamics.IsRegularConstraint`, `PaperLib.Dynamics.SatisfiesCetaev`,
  `PaperLib.Dynamics.SatisfiesTotalVar`, `PaperLib.Dynamics.SatisfiesCommutation`,
  `PaperLib.Dynamics.SatisfiesTranspositionalMatrix`,
  `PaperLib.Dynamics.SatisfiesPartialCommutation`, `PaperLib.Dynamics.cetaevSubspace`,
  `PaperLib.Dynamics.finrank_cetaevSubspace_eq`, `PaperLib.Dynamics.consistentVelAffine`,
  `PaperLib.Dynamics.consistentVelAffine_nonempty`,
  `PaperLib.Dynamics.consistentVelAffine_direction_eq`,
  `PaperLib.Dynamics.mem_consistentVelAffine_iff_exists_rightInverse`,
  `PaperLib.Dynamics.velJacobian_mulVec_commutationError_eq`,
  `PaperLib.Dynamics.lagrangianDerivMatrix_mulVec_eq_zero_of_commutation`,
  `PaperLib.Dynamics.commutationError_mem_cetaevSubspace`,
  `PaperLib.Dynamics.deriv_cetaev_mem_consistentVelAffine`,
  `PaperLib.Dynamics.disjoint_consistentVelAffine_of_lagrangianDerivMatrix_mulVec_ne_zero`,
  `PaperLib.Dynamics.forall_cetaev_sum_lagrangianDeriv_eq_zero_iff_exists_multipliers`, and
  `PaperLib.Dynamics.existsUnique_multipliers_of_isRegularConstraint`.

## References

* Federico Talamucci, *Transpositional rule for constrained systems*, arXiv:2601.00032 (2026)
  (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Dynamics

open scoped Matrix Topology

/-! ### State–velocity–time coordinate partial derivatives -/

section StateVelTimePartials

variable {n : ℕ}

private lemma deriv_add_fun {f g : ℝ → ℝ} {t : ℝ}
    (hf : DifferentiableAt ℝ f t) (hg : DifferentiableAt ℝ g t) :
    deriv (fun s ↦ f s + g s) t = deriv f t + deriv g t :=
  (hf.hasDerivAt.add hg.hasDerivAt).deriv

private lemma deriv_sub_fun {f g : ℝ → ℝ} {t : ℝ}
    (hf : DifferentiableAt ℝ f t) (hg : DifferentiableAt ℝ g t) :
    deriv (fun s ↦ f s - g s) t = deriv f t - deriv g t :=
  (hf.hasDerivAt.sub hg.hasDerivAt).deriv

private lemma deriv_mul_fun {f g : ℝ → ℝ} {t : ℝ}
    (hf : DifferentiableAt ℝ f t) (hg : DifferentiableAt ℝ g t) :
    deriv (fun s ↦ f s * g s) t = deriv f t * g t + f t * deriv g t :=
  (hf.hasDerivAt.mul hg.hasDerivAt).deriv

private lemma deriv_sum_fun {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {t : ℝ}
    (hf : ∀ k ∈ s, DifferentiableAt ℝ (f k) t) :
    deriv (fun τ ↦ ∑ k ∈ s, f k τ) t = ∑ k ∈ s, deriv (f k) t := by
  have h := (HasDerivAt.sum (u := s) fun k hk ↦ (hf k hk).hasDerivAt).deriv
  rwa [Finset.sum_fn] at h

/-- The `i`-th configuration partial derivative $\partial_{q_i} F(q, v, t)$. -/
noncomputable def posPartial (i : Fin n) (F : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ)
    (q v : Fin n → ℝ) (t : ℝ) : ℝ := partialDeriv i (fun q' ↦ F q' v t) q
theorem posPartial_def (i : Fin n) (F : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ) :
    posPartial i F = fun q v t ↦ partialDeriv i (fun q' ↦ F q' v t) q := by rfl
@[simp, grind =] theorem posPartial_apply (i : Fin n) (F : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ)
    (q v : Fin n → ℝ) (t : ℝ) : posPartial i F q v t = partialDeriv i (fun q' ↦ F q' v t) q := by
  rfl

/-- The `i`-th velocity partial derivative $\partial_{v_i} F(q, v, t)$. -/
noncomputable def velPartial (i : Fin n) (F : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ)
    (q v : Fin n → ℝ) (t : ℝ) : ℝ := partialDeriv i (fun v' ↦ F q v' t) v
theorem velPartial_def (i : Fin n) (F : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ) :
    velPartial i F = fun q v t ↦ partialDeriv i (fun v' ↦ F q v' t) v := by rfl
@[simp, grind =] theorem velPartial_apply (i : Fin n) (F : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ)
    (q v : Fin n → ℝ) (t : ℝ) : velPartial i F q v t = partialDeriv i (fun v' ↦ F q v' t) v := by
  rfl

/-- The explicit time partial derivative $\partial_t F(q, v, t)$. -/
noncomputable def timePartial (F : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ)
    (q v : Fin n → ℝ) (t : ℝ) : ℝ := deriv (fun s ↦ F q v s) t
theorem timePartial_def (F : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ) :
    timePartial F = fun q v t ↦ deriv (fun s ↦ F q v s) t := by rfl
@[simp, grind =] theorem timePartial_apply (F : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ)
    (q v : Fin n → ℝ) (t : ℝ) : timePartial F q v t = deriv (fun s ↦ F q v s) t := by rfl

/-- Configuration partial derivative of a constant vanishes. -/
theorem posPartial_const (i : Fin n) (c : ℝ) (q v : Fin n → ℝ) (t : ℝ) :
    posPartial i (fun _ _ _ ↦ c) q v t = 0 := partialDeriv_const i c q
/-- Additivity of `PaperLib.Dynamics.posPartial`. -/
theorem posPartial_add (i : Fin n) {F G : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ}
    {q v : Fin n → ℝ} {t : ℝ} (hF : DifferentiableAt ℝ (fun q' ↦ F q' v t) q)
    (hG : DifferentiableAt ℝ (fun q' ↦ G q' v t) q) :
    posPartial i (fun q' v' s ↦ F q' v' s + G q' v' s) q v t =
      posPartial i F q v t + posPartial i G q v t := partialDeriv_add i hF hG
/-- Subtraction rule for `PaperLib.Dynamics.posPartial`. -/
theorem posPartial_sub (i : Fin n) {F G : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ}
    {q v : Fin n → ℝ} {t : ℝ} (hF : DifferentiableAt ℝ (fun q' ↦ F q' v t) q)
    (hG : DifferentiableAt ℝ (fun q' ↦ G q' v t) q) :
    posPartial i (fun q' v' s ↦ F q' v' s - G q' v' s) q v t =
      posPartial i F q v t - posPartial i G q v t := partialDeriv_sub i hF hG
/-- Negation commutes unconditionally with `PaperLib.Dynamics.posPartial`. -/
theorem posPartial_neg (i : Fin n) (F : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ) (q v : Fin n → ℝ)
    (t : ℝ) : posPartial i (fun q' v' s ↦ -F q' v' s) q v t = -posPartial i F q v t :=
  partialDeriv_neg i (fun q' ↦ F q' v t) q
/-- Scalar multiplication commutes unconditionally with `PaperLib.Dynamics.posPartial`. -/
theorem posPartial_const_mul (i : Fin n) (c : ℝ) (F : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ)
    (q v : Fin n → ℝ) (t : ℝ) :
    posPartial i (fun q' v' s ↦ c * F q' v' s) q v t = c * posPartial i F q v t :=
  partialDeriv_const_mul i c (fun q' ↦ F q' v t) q
/-- Product rule for `PaperLib.Dynamics.posPartial`. -/
theorem posPartial_mul (i : Fin n) {F G : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ}
    {q v : Fin n → ℝ} {t : ℝ} (hF : DifferentiableAt ℝ (fun q' ↦ F q' v t) q)
    (hG : DifferentiableAt ℝ (fun q' ↦ G q' v t) q) :
    posPartial i (fun q' v' s ↦ F q' v' s * G q' v' s) q v t =
      posPartial i F q v t * G q v t + F q v t * posPartial i G q v t := partialDeriv_mul i hF hG
/-- Finite-sum linearity of `PaperLib.Dynamics.posPartial`. -/
theorem posPartial_finset_sum {ι : Type*} (s : Finset ι)
    {F : ι → (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ} {q v : Fin n → ℝ} {t : ℝ} (i : Fin n)
    (hF : ∀ k ∈ s, DifferentiableAt ℝ (fun q' ↦ F k q' v t) q) :
    posPartial i (fun q' v' τ ↦ ∑ k ∈ s, F k q' v' τ) q v t =
      ∑ k ∈ s, posPartial i (F k) q v t := partialDeriv_finset_sum s i hF

/-- Velocity partial derivative of a constant vanishes. -/
theorem velPartial_const (i : Fin n) (c : ℝ) (q v : Fin n → ℝ) (t : ℝ) :
    velPartial i (fun _ _ _ ↦ c) q v t = 0 := partialDeriv_const i c v
/-- Additivity of `PaperLib.Dynamics.velPartial`. -/
theorem velPartial_add (i : Fin n) {F G : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ}
    {q v : Fin n → ℝ} {t : ℝ} (hF : DifferentiableAt ℝ (fun v' ↦ F q v' t) v)
    (hG : DifferentiableAt ℝ (fun v' ↦ G q v' t) v) :
    velPartial i (fun q' v' s ↦ F q' v' s + G q' v' s) q v t =
      velPartial i F q v t + velPartial i G q v t := partialDeriv_add i hF hG
/-- Subtraction rule for `PaperLib.Dynamics.velPartial`. -/
theorem velPartial_sub (i : Fin n) {F G : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ}
    {q v : Fin n → ℝ} {t : ℝ} (hF : DifferentiableAt ℝ (fun v' ↦ F q v' t) v)
    (hG : DifferentiableAt ℝ (fun v' ↦ G q v' t) v) :
    velPartial i (fun q' v' s ↦ F q' v' s - G q' v' s) q v t =
      velPartial i F q v t - velPartial i G q v t := partialDeriv_sub i hF hG
/-- Negation commutes unconditionally with `PaperLib.Dynamics.velPartial`. -/
theorem velPartial_neg (i : Fin n) (F : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ) (q v : Fin n → ℝ)
    (t : ℝ) : velPartial i (fun q' v' s ↦ -F q' v' s) q v t = -velPartial i F q v t :=
  partialDeriv_neg i (fun v' ↦ F q v' t) v
/-- Scalar multiplication commutes unconditionally with `PaperLib.Dynamics.velPartial`. -/
theorem velPartial_const_mul (i : Fin n) (c : ℝ) (F : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ)
    (q v : Fin n → ℝ) (t : ℝ) :
    velPartial i (fun q' v' s ↦ c * F q' v' s) q v t = c * velPartial i F q v t :=
  partialDeriv_const_mul i c (fun v' ↦ F q v' t) v
/-- Product rule for `PaperLib.Dynamics.velPartial`. -/
theorem velPartial_mul (i : Fin n) {F G : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ}
    {q v : Fin n → ℝ} {t : ℝ} (hF : DifferentiableAt ℝ (fun v' ↦ F q v' t) v)
    (hG : DifferentiableAt ℝ (fun v' ↦ G q v' t) v) :
    velPartial i (fun q' v' s ↦ F q' v' s * G q' v' s) q v t =
      velPartial i F q v t * G q v t + F q v t * velPartial i G q v t := partialDeriv_mul i hF hG
/-- Finite-sum linearity of `PaperLib.Dynamics.velPartial`. -/
theorem velPartial_finset_sum {ι : Type*} (s : Finset ι)
    {F : ι → (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ} {q v : Fin n → ℝ} {t : ℝ} (i : Fin n)
    (hF : ∀ k ∈ s, DifferentiableAt ℝ (fun v' ↦ F k q v' t) v) :
    velPartial i (fun q' v' τ ↦ ∑ k ∈ s, F k q' v' τ) q v t =
      ∑ k ∈ s, velPartial i (F k) q v t := partialDeriv_finset_sum s i hF

/-- Time partial derivative of a constant vanishes. -/
theorem timePartial_const (c : ℝ) (q v : Fin n → ℝ) (t : ℝ) :
    timePartial (fun _ _ _ ↦ c) q v t = 0 := deriv_const t c
/-- Additivity of `PaperLib.Dynamics.timePartial`. -/
theorem timePartial_add {F G : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ} {q v : Fin n → ℝ} {t : ℝ}
    (hF : DifferentiableAt ℝ (fun s ↦ F q v s) t)
    (hG : DifferentiableAt ℝ (fun s ↦ G q v s) t) :
    timePartial (fun q' v' s ↦ F q' v' s + G q' v' s) q v t =
      timePartial F q v t + timePartial G q v t := deriv_add_fun hF hG
/-- Subtraction rule for `PaperLib.Dynamics.timePartial`. -/
theorem timePartial_sub {F G : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ} {q v : Fin n → ℝ} {t : ℝ}
    (hF : DifferentiableAt ℝ (fun s ↦ F q v s) t)
    (hG : DifferentiableAt ℝ (fun s ↦ G q v s) t) :
    timePartial (fun q' v' s ↦ F q' v' s - G q' v' s) q v t =
      timePartial F q v t - timePartial G q v t := deriv_sub_fun hF hG
/-- Negation commutes unconditionally with `PaperLib.Dynamics.timePartial`. -/
theorem timePartial_neg (F : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ) (q v : Fin n → ℝ) (t : ℝ) :
    timePartial (fun q' v' s ↦ -F q' v' s) q v t = -timePartial F q v t := by
  change deriv (-fun s ↦ F q v s) t = _; rw [deriv.neg]; rfl
/-- Scalar multiplication commutes unconditionally with `PaperLib.Dynamics.timePartial`. -/
theorem timePartial_const_mul (c : ℝ) (F : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ)
    (q v : Fin n → ℝ) (t : ℝ) :
    timePartial (fun q' v' s ↦ c * F q' v' s) q v t = c * timePartial F q v t :=
  deriv_const_mul_field c
/-- Product rule for `PaperLib.Dynamics.timePartial`. -/
theorem timePartial_mul {F G : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ} {q v : Fin n → ℝ} {t : ℝ}
    (hF : DifferentiableAt ℝ (fun s ↦ F q v s) t)
    (hG : DifferentiableAt ℝ (fun s ↦ G q v s) t) :
    timePartial (fun q' v' s ↦ F q' v' s * G q' v' s) q v t =
      timePartial F q v t * G q v t + F q v t * timePartial G q v t := deriv_mul_fun hF hG
/-- Finite-sum linearity of `PaperLib.Dynamics.timePartial`. -/
theorem timePartial_finset_sum {ι : Type*} (s : Finset ι)
    {F : ι → (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ} {q v : Fin n → ℝ} {t : ℝ}
    (hF : ∀ k ∈ s, DifferentiableAt ℝ (fun τ ↦ F k q v τ) t) :
    timePartial (fun q' v' τ ↦ ∑ k ∈ s, F k q' v' τ) q v t =
      ∑ k ∈ s, timePartial (F k) q v t := deriv_sum_fun s hF

private def posDir (i : Fin n) : (Fin n → ℝ) × (Fin n → ℝ) × ℝ := (Pi.single i 1, 0, 0)
private def velDir (i : Fin n) : (Fin n → ℝ) × (Fin n → ℝ) × ℝ := (0, Pi.single i 1, 0)
private def timeDir (n : ℕ) : (Fin n → ℝ) × (Fin n → ℝ) × ℝ := (0, 0, 1)

private lemma fst_sum {ι α β : Type*} [AddCommMonoid α] [AddCommMonoid β]
    (s : Finset ι) (f : ι → α × β) : (∑ i ∈ s, f i).1 = ∑ i ∈ s, (f i).1 :=
  map_sum (AddMonoidHom.fst α β) f s

private lemma snd_sum {ι α β : Type*} [AddCommMonoid α] [AddCommMonoid β]
    (s : Finset ι) (f : ι → α × β) : (∑ i ∈ s, f i).2 = ∑ i ∈ s, (f i).2 :=
  map_sum (AddMonoidHom.snd α β) f s

private lemma prod3_eq_sum (u w : Fin n → ℝ) (τ : ℝ) :
    (u, w, τ) =
      (∑ i : Fin n, u i • posDir i) + (∑ i : Fin n, w i • velDir i) + τ • timeDir n := by
  ext j
  · simp [posDir, velDir, timeDir, fst_sum, Finset.sum_apply, Pi.single_apply]
  · simp [posDir, velDir, timeDir, snd_sum, fst_sum, Finset.sum_apply, Pi.single_apply]
  · simp [posDir, velDir, timeDir, snd_sum]

private lemma posPartial_eq_fderiv {F : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ}
    {q v : Fin n → ℝ} {t : ℝ} (i : Fin n)
    (hF : DifferentiableAt ℝ (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ F p.1 p.2.1 p.2.2)
      (q, v, t)) :
    posPartial i F q v t =
      fderiv ℝ (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ F p.1 p.2.1 p.2.2)
        (q, v, t) (posDir i) := by
  rw [posPartial_apply, partialDeriv_apply,
    show (fun q' ↦ F q' v t) =
      (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ F p.1 p.2.1 p.2.2) ∘ (fun q' ↦ (q', v, t))
      from rfl,
    (HasFDerivAt.comp (f := fun q' : Fin n → ℝ ↦ (q', v, t)) q hF.hasFDerivAt
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) q (v, t))).fderiv]; rfl

private lemma velPartial_eq_fderiv {F : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ}
    {q v : Fin n → ℝ} {t : ℝ} (i : Fin n)
    (hF : DifferentiableAt ℝ (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ F p.1 p.2.1 p.2.2)
      (q, v, t)) :
    velPartial i F q v t =
      fderiv ℝ (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ F p.1 p.2.1 p.2.2)
        (q, v, t) (velDir i) := by
  have hs := (hasFDerivAt_const (𝕜 := ℝ) q v).prodMk
    ((hasFDerivAt_id (𝕜 := ℝ) v).prodMk (hasFDerivAt_const (𝕜 := ℝ) t v))
  rw [velPartial_apply, partialDeriv_apply,
    show (fun v' ↦ F q v' t) =
      (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ F p.1 p.2.1 p.2.2) ∘ (fun v' ↦ (q, v', t))
      from rfl,
    (HasFDerivAt.comp (f := fun v' : Fin n → ℝ ↦ (q, v', t)) v hF.hasFDerivAt hs).fderiv]; rfl

private lemma timePartial_eq_fderiv {F : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ}
    {q v : Fin n → ℝ} {t : ℝ}
    (hF : DifferentiableAt ℝ (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ F p.1 p.2.1 p.2.2)
      (q, v, t)) :
    timePartial F q v t =
      fderiv ℝ (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ F p.1 p.2.1 p.2.2)
        (q, v, t) (timeDir n) := by
  have hs := (hasFDerivAt_const (𝕜 := ℝ) q t).prodMk
    ((hasFDerivAt_const (𝕜 := ℝ) v t).prodMk (hasFDerivAt_id (𝕜 := ℝ) t))
  rw [timePartial_apply,
    show (fun s ↦ F q v s) =
      (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ F p.1 p.2.1 p.2.2) ∘ (fun s ↦ (q, v, s))
      from rfl,
    (HasFDerivAt.comp (f := fun s : ℝ ↦ (q, v, s)) t hF.hasFDerivAt hs).hasDerivAt.deriv]; rfl

private lemma eventually_differentiableAt_of_contDiffAt_two
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {G : E → ℝ} {x : E}
    (hG : ContDiffAt ℝ 2 G x) : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ G y :=
  (hG.eventually (by norm_num)).mono fun _ hy ↦ hy.differentiableAt (by norm_num)

private lemma differentiableAt_fderiv_apply_of_contDiffAt_two
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {G : E → ℝ} {x : E}
    (hG : ContDiffAt ℝ 2 G x) (e : E) : DifferentiableAt ℝ (fun y ↦ fderiv ℝ G y e) x :=
  ((hG.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
    (differentiableAt_const e)

private lemma differentiableAt_along_of_eventuallyEq
    {Φ : (Fin n → ℝ) × (Fin n → ℝ) × ℝ → ℝ}
    {F : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ} {q : ℝ → Fin n → ℝ} {t : ℝ}
    (hF : ContDiffAt ℝ 2 (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ F p.1 p.2.1 p.2.2)
      (q t, deriv q t, t))
    (hq : DifferentiableAt ℝ q t) (hdq : DifferentiableAt ℝ (deriv q) t)
    (e : (Fin n → ℝ) × (Fin n → ℝ) × ℝ)
    (hΦ : Φ =ᶠ[𝓝 (q t, deriv q t, t)]
      fun p ↦ fderiv ℝ (fun p' : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ F p'.1 p'.2.1 p'.2.2) p e) :
    DifferentiableAt ℝ (fun s ↦ Φ (q s, deriv q s, s)) t := by
  have hγ := hq.hasDerivAt.hasFDerivAt.prodMk
    (hdq.hasDerivAt.hasFDerivAt.prodMk (hasDerivAt_id t).hasFDerivAt)
  have hd : DifferentiableAt ℝ (fun s ↦
      fderiv ℝ (fun p' : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ F p'.1 p'.2.1 p'.2.2)
        (q s, deriv q s, s) e) t := by
    rw [show (fun s ↦
        fderiv ℝ (fun p' : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ F p'.1 p'.2.1 p'.2.2)
          (q s, deriv q s, s) e) =
      (fun p ↦ fderiv ℝ (fun p' : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ F p'.1 p'.2.1 p'.2.2) p e) ∘
        (fun s ↦ (q s, deriv q s, s)) from rfl]
    exact DifferentiableAt.comp (f := fun s : ℝ ↦ (q s, deriv q s, s)) t
      (differentiableAt_fderiv_apply_of_contDiffAt_two hF e) hγ.differentiableAt
  exact hd.congr_of_eventuallyEq
    ((hq.continuousAt.prodMk (hdq.continuousAt.prodMk continuousAt_id)).tendsto.eventually hΦ)

/-- Differentiability of `s ↦ velPartial i F (q s) (deriv q s) s` at `t` along a `C^2` curve. -/
theorem differentiableAt_velPartial_along (i : Fin n)
    {F : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ} {q : ℝ → Fin n → ℝ} {t : ℝ}
    (hF : ContDiffAt ℝ 2 (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ F p.1 p.2.1 p.2.2)
      (q t, deriv q t, t))
    (hq : DifferentiableAt ℝ q t) (hdq : DifferentiableAt ℝ (deriv q) t) :
    DifferentiableAt ℝ (fun s ↦ velPartial i F (q s) (deriv q s) s) t :=
  differentiableAt_along_of_eventuallyEq hF hq hdq (velDir i)
    ((eventually_differentiableAt_of_contDiffAt_two hF).mono fun _ hp ↦ velPartial_eq_fderiv i hp)

/-- Differentiability of `s ↦ posPartial i F (q s) (deriv q s) s` at `t` along a `C^2` curve. -/
theorem differentiableAt_posPartial_along (i : Fin n)
    {F : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ} {q : ℝ → Fin n → ℝ} {t : ℝ}
    (hF : ContDiffAt ℝ 2 (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ F p.1 p.2.1 p.2.2)
      (q t, deriv q t, t))
    (hq : DifferentiableAt ℝ q t) (hdq : DifferentiableAt ℝ (deriv q) t) :
    DifferentiableAt ℝ (fun s ↦ posPartial i F (q s) (deriv q s) s) t :=
  differentiableAt_along_of_eventuallyEq hF hq hdq (posDir i)
    ((eventually_differentiableAt_of_contDiffAt_two hF).mono fun _ hp ↦ posPartial_eq_fderiv i hp)

private lemma snd_fderiv_apply_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : E → ℝ} {x : E} (hG : ContDiffAt ℝ 2 G x) (d e : E) :
    fderiv ℝ (fun y ↦ fderiv ℝ G y e) x d = fderiv ℝ (fderiv ℝ G) x d e := by
  have hG' : DifferentiableAt ℝ (fderiv ℝ G) x :=
    (hG.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  simpa using congrArg (fun L ↦ L d) (fderiv_clm_apply hG' (differentiableAt_const e))

private lemma fderiv_comp_eventuallyEq_fderiv {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {Φ G : E₂ → ℝ} {γ : E₁ → E₂} {x : E₁} {L : E₁ →L[ℝ] E₂} {e : E₂}
    (hG : ContDiffAt ℝ 2 G (γ x)) (hγ : HasFDerivAt γ L x)
    (hΦ : Φ =ᶠ[𝓝 (γ x)] fun p ↦ fderiv ℝ G p e) (u : E₁) :
    fderiv ℝ (Φ ∘ γ) x u = fderiv ℝ (fderiv ℝ G) (γ x) (L u) e := by
  have hev : (Φ ∘ γ) =ᶠ[𝓝 x] (fun p ↦ fderiv ℝ G p e) ∘ γ :=
    hγ.continuousAt.tendsto.eventually hΦ
  rw [hev.fderiv_eq,
    (HasFDerivAt.comp x
      (differentiableAt_fderiv_apply_of_contDiffAt_two hG e).hasFDerivAt hγ).fderiv,
    ContinuousLinearMap.comp_apply, snd_fderiv_apply_eq hG (L u) e]

private lemma deriv_comp_eventuallyEq_fderiv {E₂ : Type*}
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {Φ G : E₂ → ℝ} {γ : ℝ → E₂} {t : ℝ} {L : ℝ →L[ℝ] E₂} {e : E₂}
    (hG : ContDiffAt ℝ 2 G (γ t)) (hγ : HasFDerivAt γ L t)
    (hΦ : Φ =ᶠ[𝓝 (γ t)] fun p ↦ fderiv ℝ G p e) :
    deriv (Φ ∘ γ) t = fderiv ℝ (fderiv ℝ G) (γ t) (L 1) e := by
  have hev : (Φ ∘ γ) =ᶠ[𝓝 t] (fun p ↦ fderiv ℝ G p e) ∘ γ :=
    hγ.continuousAt.tendsto.eventually hΦ
  rw [hev.deriv_eq,
    (HasFDerivAt.comp t
      (differentiableAt_fderiv_apply_of_contDiffAt_two hG e).hasFDerivAt hγ).hasDerivAt.deriv,
    ContinuousLinearMap.comp_apply, snd_fderiv_apply_eq hG (L 1) e]

private lemma partialDeriv_pos_of_eventuallyEq
    {Φ G : (Fin n → ℝ) × (Fin n → ℝ) × ℝ → ℝ} {q v : Fin n → ℝ} {t : ℝ}
    (hG : ContDiffAt ℝ 2 G (q, v, t)) (e : (Fin n → ℝ) × (Fin n → ℝ) × ℝ)
    (hΦ : Φ =ᶠ[𝓝 (q, v, t)] fun p ↦ fderiv ℝ G p e) (i : Fin n) :
    partialDeriv i (fun q' ↦ Φ (q', v, t)) q = fderiv ℝ (fderiv ℝ G) (q, v, t) (posDir i) e :=
  fderiv_comp_eventuallyEq_fderiv (γ := fun q' : Fin n → ℝ ↦ (q', v, t)) hG
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) q (v, t)) hΦ (Pi.single i 1)

private lemma partialDeriv_vel_of_eventuallyEq
    {Φ G : (Fin n → ℝ) × (Fin n → ℝ) × ℝ → ℝ} {q v : Fin n → ℝ} {t : ℝ}
    (hG : ContDiffAt ℝ 2 G (q, v, t)) (e : (Fin n → ℝ) × (Fin n → ℝ) × ℝ)
    (hΦ : Φ =ᶠ[𝓝 (q, v, t)] fun p ↦ fderiv ℝ G p e) (i : Fin n) :
    partialDeriv i (fun v' ↦ Φ (q, v', t)) v = fderiv ℝ (fderiv ℝ G) (q, v, t) (velDir i) e :=
  fderiv_comp_eventuallyEq_fderiv (γ := fun v' : Fin n → ℝ ↦ (q, v', t)) hG
    ((hasFDerivAt_const (𝕜 := ℝ) q v).prodMk
      ((hasFDerivAt_id (𝕜 := ℝ) v).prodMk (hasFDerivAt_const (𝕜 := ℝ) t v))) hΦ (Pi.single i 1)

private lemma deriv_time_of_eventuallyEq
    {Φ G : (Fin n → ℝ) × (Fin n → ℝ) × ℝ → ℝ} {q v : Fin n → ℝ} {t : ℝ}
    (hG : ContDiffAt ℝ 2 G (q, v, t)) (e : (Fin n → ℝ) × (Fin n → ℝ) × ℝ)
    (hΦ : Φ =ᶠ[𝓝 (q, v, t)] fun p ↦ fderiv ℝ G p e) :
    deriv (fun s ↦ Φ (q, v, s)) t = fderiv ℝ (fderiv ℝ G) (q, v, t) (timeDir n) e :=
  deriv_comp_eventuallyEq_fderiv (γ := fun s : ℝ ↦ (q, v, s)) hG
    ((hasFDerivAt_const (𝕜 := ℝ) q t).prodMk
      ((hasFDerivAt_const (𝕜 := ℝ) v t).prodMk (hasFDerivAt_id (𝕜 := ℝ) t))) hΦ

/-- Clairaut–Schwarz symmetry $\partial_{q_i}\partial_{v_j} F = \partial_{v_j}\partial_{q_i} F$. -/
theorem posPartial_velPartial_comm {F : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ}
    {q v : Fin n → ℝ} {t : ℝ}
    (hF : ContDiffAt ℝ 2 (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ F p.1 p.2.1 p.2.2)
      (q, v, t)) (i j : Fin n) :
    posPartial i (velPartial j F) q v t = velPartial j (posPartial i F) q v t := by
  have hv := (eventually_differentiableAt_of_contDiffAt_two hF).mono
    fun _ hp ↦ velPartial_eq_fderiv j hp
  have hp := (eventually_differentiableAt_of_contDiffAt_two hF).mono
    fun _ hp ↦ posPartial_eq_fderiv i hp
  rw [posPartial_apply, partialDeriv_pos_of_eventuallyEq hF (velDir j) hv i,
    velPartial_apply, partialDeriv_vel_of_eventuallyEq hF (posDir i) hp j]
  exact (hF.isSymmSndFDerivAt (by simp)).eq (posDir i) (velDir j)

/-- Clairaut–Schwarz symmetry $\partial_{q_i}\partial_t F = \partial_t\partial_{q_i} F$. -/
theorem posPartial_timePartial_comm {F : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ}
    {q v : Fin n → ℝ} {t : ℝ}
    (hF : ContDiffAt ℝ 2 (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ F p.1 p.2.1 p.2.2)
      (q, v, t)) (i : Fin n) :
    posPartial i (timePartial F) q v t = timePartial (posPartial i F) q v t := by
  have ht := (eventually_differentiableAt_of_contDiffAt_two hF).mono
    fun _ hp ↦ timePartial_eq_fderiv hp
  have hp := (eventually_differentiableAt_of_contDiffAt_two hF).mono
    fun _ hp ↦ posPartial_eq_fderiv i hp
  rw [posPartial_apply, partialDeriv_pos_of_eventuallyEq hF (timeDir n) ht i,
    timePartial_apply, deriv_time_of_eventuallyEq hF (posDir i) hp]
  exact (hF.isSymmSndFDerivAt (by simp)).eq (posDir i) (timeDir n)

/-- Clairaut–Schwarz symmetry $\partial_{v_i}\partial_t F = \partial_t\partial_{v_i} F$. -/
theorem velPartial_timePartial_comm {F : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ}
    {q v : Fin n → ℝ} {t : ℝ}
    (hF : ContDiffAt ℝ 2 (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ F p.1 p.2.1 p.2.2)
      (q, v, t)) (i : Fin n) :
    velPartial i (timePartial F) q v t = timePartial (velPartial i F) q v t := by
  have ht := (eventually_differentiableAt_of_contDiffAt_two hF).mono
    fun _ hp ↦ timePartial_eq_fderiv hp
  have hv := (eventually_differentiableAt_of_contDiffAt_two hF).mono
    fun _ hp ↦ velPartial_eq_fderiv i hp
  rw [velPartial_apply, partialDeriv_vel_of_eventuallyEq hF (timeDir n) ht i,
    timePartial_apply, deriv_time_of_eventuallyEq hF (velDir i) hv]
  exact (hF.isSymmSndFDerivAt (by simp)).eq (velDir i) (timeDir n)

end StateVelTimePartials

/-! ### Total time derivative and jet time derivative -/

section TotalAndJetDeriv

variable {n : ℕ}

/-- Total time derivative $\frac{d}{dt} F(q(t), \dot{q}(t), t)$ along `q`. -/
noncomputable def totalDeriv (F : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ)
    (q : ℝ → Fin n → ℝ) (t : ℝ) : ℝ := deriv (fun s ↦ F (q s) (deriv q s) s) t
theorem totalDeriv_def (F : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ) (q : ℝ → Fin n → ℝ) :
    totalDeriv F q = fun t ↦ deriv (fun s ↦ F (q s) (deriv q s) s) t := by rfl
@[simp, grind =] theorem totalDeriv_apply (F : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ)
    (q : ℝ → Fin n → ℝ) (t : ℝ) : totalDeriv F q t = deriv (fun s ↦ F (q s) (deriv q s) s) t := by
  rfl

/-- Chain rule for `PaperLib.Dynamics.totalDeriv` assuming `DifferentiableAt ℝ` of uncurried `F`. -/
theorem totalDeriv_eq_sum_of_differentiableAt
    {F : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ} {q : ℝ → Fin n → ℝ} {t : ℝ}
    (hF : DifferentiableAt ℝ (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ F p.1 p.2.1 p.2.2)
      (q t, deriv q t, t)) (hq : DifferentiableAt ℝ q t) (hdq : DifferentiableAt ℝ (deriv q) t) :
    totalDeriv F q t =
      ∑ i : Fin n, posPartial i F (q t) (deriv q t) t * deriv q t i +
      ∑ i : Fin n, velPartial i F (q t) (deriv q t) t * deriv (deriv q) t i +
      timePartial F (q t) (deriv q t) t := by
  have hc := HasFDerivAt.comp (f := fun s : ℝ ↦ (q s, deriv q s, s)) t hF.hasFDerivAt
    (hq.hasDerivAt.hasFDerivAt.prodMk
      (hdq.hasDerivAt.hasFDerivAt.prodMk (hasDerivAt_id t).hasFDerivAt))
  have hd : deriv (fun s ↦ F (q s) (deriv q s) s) t =
      fderiv ℝ (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ F p.1 p.2.1 p.2.2)
        (q t, deriv q t, t) (deriv q t, deriv (deriv q) t, 1) := by
    simpa [Function.comp_def] using hc.hasDerivAt.deriv
  rw [totalDeriv_apply, hd, prod3_eq_sum (deriv q t) (deriv (deriv q) t) 1]
  simp only [map_add, map_sum, map_smul, smul_eq_mul, one_mul,
    ← posPartial_eq_fderiv _ hF, ← velPartial_eq_fderiv _ hF, ← timePartial_eq_fderiv hF]
  refine congrArg (· + timePartial F (q t) (deriv q t) t) (congrArg₂ (· + ·) ?_ ?_) <;>
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Chain rule for `PaperLib.Dynamics.totalDeriv` for `ContDiffAt ℝ 1` uncurried `F`. -/
theorem totalDeriv_eq_sum
    {F : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ} {q : ℝ → Fin n → ℝ} {t : ℝ}
    (hF : ContDiffAt ℝ 1 (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ F p.1 p.2.1 p.2.2)
      (q t, deriv q t, t))
    (hq : DifferentiableAt ℝ q t) (hdq : DifferentiableAt ℝ (deriv q) t) :
    totalDeriv F q t =
      ∑ i : Fin n, posPartial i F (q t) (deriv q t) t * deriv q t i +
      ∑ i : Fin n, velPartial i F (q t) (deriv q t) t * deriv (deriv q) t i +
      timePartial F (q t) (deriv q t) t :=
  totalDeriv_eq_sum_of_differentiableAt hF.differentiableAt_one hq hdq

/-- First-order jet total time derivative
$\dot{f}(q, v, t) = \sum_j \partial_{q_j} f(q, t)\,v_j + \partial_t f(q, t)$. -/
noncomputable def totalTimeJet (f : (Fin n → ℝ) → ℝ → ℝ) (q v : Fin n → ℝ) (t : ℝ) : ℝ :=
  ∑ j : Fin n, partialDeriv j (fun q' ↦ f q' t) q * v j + deriv (fun s ↦ f q s) t
theorem totalTimeJet_def (f : (Fin n → ℝ) → ℝ → ℝ) (q v : Fin n → ℝ) (t : ℝ) :
    totalTimeJet f q v t =
      ∑ j : Fin n, partialDeriv j (fun q' ↦ f q' t) q * v j + deriv (fun s ↦ f q s) t := by rfl
@[simp, grind =] theorem totalTimeJet_apply (f : (Fin n → ℝ) → ℝ → ℝ) (q v : Fin n → ℝ) (t : ℝ) :
    totalTimeJet f q v t =
      ∑ j : Fin n, partialDeriv j (fun q' ↦ f q' t) q * v j + deriv (fun s ↦ f q s) t := by rfl

/-- Velocity partial derivative of `totalTimeJet f`:
$\partial_{v_i} \dot{f}(q, v, t) = \partial_{q_i} f(q, t)$. -/
theorem velPartial_totalTimeJet (i : Fin n) (f : (Fin n → ℝ) → ℝ → ℝ)
    (q v : Fin n → ℝ) (t : ℝ) :
    velPartial i (totalTimeJet f) q v t = partialDeriv i (fun q' ↦ f q' t) q := by
  let c : Fin n → ℝ := fun j ↦ partialDeriv j (fun q' ↦ f q' t) q
  let d : ℝ := deriv (fun s ↦ f q s) t
  have hterm : ∀ j : Fin n, DifferentiableAt ℝ (fun v' : Fin n → ℝ ↦ c j * v' j) v :=
    fun j ↦ (differentiableAt_pi.mp differentiableAt_id j).const_mul (c j)
  have hsum : DifferentiableAt ℝ (fun v' : Fin n → ℝ ↦ ∑ j : Fin n, c j * v' j) v :=
    DifferentiableAt.fun_sum fun j _ ↦ hterm j
  rw [velPartial_apply]
  change partialDeriv i (fun v' : Fin n → ℝ ↦ (∑ j : Fin n, c j * v' j) + d) v = c i
  rw [partialDeriv_add i hsum (differentiableAt_const d), partialDeriv_const, add_zero,
    partialDeriv_finset_sum Finset.univ i (fun j _ ↦ hterm j),
    Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun j _ hji ↦ by
      rw [partialDeriv_const_mul, partialDeriv_coord_of_ne hji.symm, mul_zero],
    partialDeriv_const_mul, partialDeriv_coord_self, mul_one]

private lemma deriv_curve_fderiv_eq {g : (Fin n → ℝ) × ℝ → ℝ} {q : ℝ → Fin n → ℝ} {t : ℝ}
    (hg : ContDiffAt ℝ 2 g (q t, t)) (hq : DifferentiableAt ℝ q t) (e : (Fin n → ℝ) × ℝ) :
    deriv (fun s ↦ fderiv ℝ g (q s, s) e) t =
      fderiv ℝ (fderiv ℝ g) (q t, t) (deriv q t, 1) e := by
  have h := deriv_comp_eventuallyEq_fderiv (γ := fun s : ℝ ↦ (q s, s)) hg
    (hq.hasDerivAt.hasFDerivAt.prodMk (hasDerivAt_id t).hasFDerivAt)
    (Filter.EventuallyEq.rfl : (fun p ↦ fderiv ℝ g p e) =ᶠ[𝓝 (q t, t)] _)
  simpa [Function.comp_def] using h

private lemma partialDeriv_pos_fderiv_eq {g : (Fin n → ℝ) × ℝ → ℝ} {q : Fin n → ℝ} {t : ℝ}
    (hg : ContDiffAt ℝ 2 g (q, t)) (i : Fin n) (e : (Fin n → ℝ) × ℝ) :
    partialDeriv i (fun q' ↦ fderiv ℝ g (q', t) e) q =
      fderiv ℝ (fderiv ℝ g) (q, t) (Pi.single i 1, 0) e := by
  rw [partialDeriv_apply]
  have h := fderiv_comp_eventuallyEq_fderiv (γ := fun q' : Fin n → ℝ ↦ (q', t)) hg
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) q t)
    (Filter.EventuallyEq.rfl : (fun p ↦ fderiv ℝ g p e) =ᶠ[𝓝 (q, t)] _) (Pi.single i 1)
  simpa [Function.comp_def, ContinuousLinearMap.inl_apply] using h

/-- Commutation $\frac{d}{dt}\bigl(\partial_{q_i} f(q(t), t)\bigr) =
\partial_{q_i} \dot{f}(q(t), \dot{q}(t), t)$ for `ContDiffAt ℝ 2` uncurried `f`. -/
theorem deriv_posPartial_eq_posPartial_totalTimeJet (i : Fin n)
    {f : (Fin n → ℝ) → ℝ → ℝ} {q : ℝ → Fin n → ℝ} {t : ℝ}
    (hf : ContDiffAt ℝ 2 (fun p : (Fin n → ℝ) × ℝ ↦ f p.1 p.2) (q t, t))
    (hq : DifferentiableAt ℝ q t) :
    deriv (fun s ↦ partialDeriv i (fun q' ↦ f q' s) (q s)) t =
      posPartial i (totalTimeJet f) (q t) (deriv q t) t := by
  let g : (Fin n → ℝ) × ℝ → ℝ := fun p ↦ f p.1 p.2
  have hgev := eventually_differentiableAt_of_contDiffAt_two hf
  have hpos_ev : ∀ j : Fin n,
      (fun p : (Fin n → ℝ) × ℝ ↦ partialDeriv j (fun q' ↦ f q' p.2) p.1) =ᶠ[𝓝 (q t, t)]
        fun p ↦ fderiv ℝ g p (Pi.single j 1, 0) := fun j ↦ hgev.mono fun ⟨q', s'⟩ hp ↦ by
    dsimp only; rw [partialDeriv_apply]
    simpa [Function.comp_def] using congrArg (fun L ↦ L (Pi.single j 1))
      (HasFDerivAt.comp (f := fun x : Fin n → ℝ ↦ (x, s')) q' hp.hasFDerivAt
        (hasFDerivAt_prodMk_left (𝕜 := ℝ) q' s')).fderiv
  have htime_ev : (fun p : (Fin n → ℝ) × ℝ ↦ deriv (fun s ↦ f p.1 s) p.2) =ᶠ[𝓝 (q t, t)]
      fun p ↦ fderiv ℝ g p (0, 1) := hgev.mono fun ⟨q', s'⟩ hp ↦ by
    dsimp only
    simpa [Function.comp_def] using (HasFDerivAt.comp (f := fun s : ℝ ↦ (q', s)) s' hp.hasFDerivAt
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) q' s')).hasDerivAt.deriv
  have hcurve_ev : (fun s ↦ partialDeriv i (fun q' ↦ f q' s) (q s)) =ᶠ[𝓝 t]
      fun s ↦ fderiv ℝ g (q s, s) (Pi.single i 1, 0) :=
    (hq.continuousAt.prodMk continuousAt_id).tendsto.eventually (hpos_ev i)
  have hpos_q_ev : ∀ j : Fin n, (fun q' ↦ partialDeriv j (fun x ↦ f x t) q') =ᶠ[𝓝 (q t)]
      fun q' ↦ fderiv ℝ g (q', t) (Pi.single j 1, 0) := fun j ↦
    (continuousAt_id.prodMk continuousAt_const).tendsto.eventually (hpos_ev j)
  have htime_q_ev : (fun q' ↦ deriv (fun s ↦ f q' s) t) =ᶠ[𝓝 (q t)]
      fun q' ↦ fderiv ℝ g (q', t) (0, 1) :=
    (continuousAt_id.prodMk continuousAt_const).tendsto.eventually htime_ev
  have hslice_diff : ∀ e : (Fin n → ℝ) × ℝ,
      DifferentiableAt ℝ (fun q' ↦ fderiv ℝ g (q', t) e) (q t) := fun e ↦ by
    rw [show (fun q' ↦ fderiv ℝ g (q', t) e) =
      (fun p ↦ fderiv ℝ g p e) ∘ (fun q' ↦ (q', t)) from rfl]
    exact DifferentiableAt.comp (f := fun q' : Fin n → ℝ ↦ (q', t)) (q t)
      (differentiableAt_fderiv_apply_of_contDiffAt_two hf e)
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) (q t) t).differentiableAt
  have hterm_diff : ∀ j : Fin n,
      DifferentiableAt ℝ (fun q' ↦ partialDeriv j (fun x ↦ f x t) q' * deriv q t j) (q t) :=
    fun j ↦ ((hslice_diff (Pi.single j 1, 0)).congr_of_eventuallyEq
      (hpos_q_ev j)).mul_const (deriv q t j)
  have htime_q_diff : DifferentiableAt ℝ (fun q' ↦ deriv (fun s ↦ f q' s) t) (q t) :=
    (hslice_diff (0, 1)).congr_of_eventuallyEq htime_q_ev
  rw [hcurve_ev.deriv_eq, deriv_curve_fderiv_eq hf hq, posPartial_apply]
  change _ = partialDeriv i
    (fun q' ↦ (∑ j : Fin n, partialDeriv j (fun x ↦ f x t) q' * deriv q t j) +
      deriv (fun s ↦ f q' s) t) (q t)
  rw [partialDeriv_add i (DifferentiableAt.fun_sum fun j _ ↦ hterm_diff j) htime_q_diff,
    partialDeriv_finset_sum Finset.univ i (fun j _ ↦ hterm_diff j)]
  have hq_decomp : (deriv q t, (1 : ℝ)) =
      (∑ j : Fin n, deriv q t j • ((Pi.single j (1 : ℝ) : Fin n → ℝ), (0 : ℝ))) +
        ((0 : Fin n → ℝ), (1 : ℝ)) := by
    ext j <;> simp [fst_sum, snd_sum, Finset.sum_apply, Pi.single_apply]
  rw [hq_decomp]
  simp only [map_add, map_sum, map_smul, FunLike.coe_add, FunLike.coe_sum, FunLike.coe_smul,
    Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ ↦ ?_) ?_
  · have hmul_ev : (fun q' ↦ partialDeriv j (fun x ↦ f x t) q' * deriv q t j) =ᶠ[𝓝 (q t)]
        fun q' ↦ deriv q t j * fderiv ℝ g (q', t) (Pi.single j 1, 0) :=
      (hpos_q_ev j).mono fun q' hq' ↦ by dsimp only at hq' ⊢; rw [hq', mul_comm]
    rw [partialDeriv_congr_eventuallyEq i hmul_ev, partialDeriv_const_mul,
      partialDeriv_pos_fderiv_eq hf i,
      (hf.isSymmSndFDerivAt (by simp)).eq (Pi.single i 1, 0) (Pi.single j 1, 0)]
  · rw [partialDeriv_congr_eventuallyEq i htime_q_ev, partialDeriv_pos_fderiv_eq hf i,
      (hf.isSymmSndFDerivAt (by simp)).eq (Pi.single i 1, 0) (0, 1)]

end TotalAndJetDeriv

/-! ### Lagrangian derivative, Četaev variation, total variation, and transpositional rule -/

section LagrangianDerivAndVariations

variable {n : ℕ}

/-- The `i`-th Lagrangian derivative
$\mathcal{D}_i F(q)(t) = \frac{d}{dt}\bigl(\partial_{v_i} F(q(t), \dot{q}(t), t)\bigr) -
\partial_{q_i} F(q(t), \dot{q}(t), t)$. -/
noncomputable def lagrangianDeriv (i : Fin n)
    (F : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ) (q : ℝ → Fin n → ℝ) (t : ℝ) : ℝ :=
  deriv (fun s ↦ velPartial i F (q s) (deriv q s) s) t - posPartial i F (q t) (deriv q t) t
theorem lagrangianDeriv_def (i : Fin n) (F : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ)
    (q : ℝ → Fin n → ℝ) : lagrangianDeriv i F q = fun t ↦
      deriv (fun s ↦ velPartial i F (q s) (deriv q s) s) t - posPartial i F (q t) (deriv q t) t :=
  by rfl
@[simp, grind =] theorem lagrangianDeriv_apply (i : Fin n)
    (F : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ) (q : ℝ → Fin n → ℝ) (t : ℝ) :
    lagrangianDeriv i F q t =
      deriv (fun s ↦ velPartial i F (q s) (deriv q s) s) t - posPartial i F (q t) (deriv q t) t :=
  by rfl

/-- Annihilation of total time derivatives: $\mathcal{D}_i \dot{f}(q)(t) = 0$. -/
theorem lagrangianDeriv_totalTimeJet_eq_zero (i : Fin n)
    {f : (Fin n → ℝ) → ℝ → ℝ} {q : ℝ → Fin n → ℝ} {t : ℝ}
    (hf : ContDiffAt ℝ 2 (fun p : (Fin n → ℝ) × ℝ ↦ f p.1 p.2) (q t, t))
    (hq : DifferentiableAt ℝ q t) :
    lagrangianDeriv i (totalTimeJet f) q t = 0 := by
  rw [lagrangianDeriv_apply]
  have hvel : (fun s ↦ velPartial i (totalTimeJet f) (q s) (deriv q s) s) =
      fun s ↦ partialDeriv i (fun q' ↦ f q' s) (q s) :=
    funext fun s ↦ velPartial_totalTimeJet i f (q s) (deriv q s) s
  rw [hvel, deriv_posPartial_eq_posPartial_totalTimeJet i hf hq, sub_self]

/-- The Lagrangian derivative of a constant vanishes. -/
theorem lagrangianDeriv_const (i : Fin n) (c : ℝ) (q : ℝ → Fin n → ℝ) (t : ℝ) :
    lagrangianDeriv i (fun _ _ _ ↦ c) q t = 0 := by simp [lagrangianDeriv_apply]

/-- Negation commutes unconditionally with `PaperLib.Dynamics.lagrangianDeriv`. -/
theorem lagrangianDeriv_neg (i : Fin n) (F : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ)
    (q : ℝ → Fin n → ℝ) (t : ℝ) :
    lagrangianDeriv i (fun q' v' s ↦ -F q' v' s) q t = -lagrangianDeriv i F q t := by
  simp only [lagrangianDeriv_apply, velPartial_neg, posPartial_neg]
  change deriv (-fun s ↦ velPartial i F (q s) (deriv q s) s) t -
    -posPartial i F (q t) (deriv q t) t = _
  rw [deriv.neg]; ring

/-- Constant scalar multiplication commutes unconditionally with
`PaperLib.Dynamics.lagrangianDeriv`. -/
theorem lagrangianDeriv_const_mul (i : Fin n) (c : ℝ)
    (F : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ) (q : ℝ → Fin n → ℝ) (t : ℝ) :
    lagrangianDeriv i (fun q' v' s ↦ c * F q' v' s) q t = c * lagrangianDeriv i F q t := by
  simp only [lagrangianDeriv_apply, velPartial_const_mul, posPartial_const_mul,
    deriv_const_mul_field]; ring

private lemma eventually_differentiableAt_along
    {F : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ} {q : ℝ → Fin n → ℝ} {t : ℝ}
    (hF : ContDiffAt ℝ 2 (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ F p.1 p.2.1 p.2.2)
      (q t, deriv q t, t)) (hq : DifferentiableAt ℝ q t) (hdq : DifferentiableAt ℝ (deriv q) t) :
    ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ
      (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ F p.1 p.2.1 p.2.2) (q s, deriv q s, s) :=
  (hq.continuousAt.prodMk (hdq.continuousAt.prodMk continuousAt_id)).tendsto.eventually
    (eventually_differentiableAt_of_contDiffAt_two hF)

private lemma differentiableAt_pos_slice
    {F : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ} {q v : Fin n → ℝ} {t : ℝ}
    (hF : DifferentiableAt ℝ (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ F p.1 p.2.1 p.2.2)
      (q, v, t)) : DifferentiableAt ℝ (fun q' ↦ F q' v t) q := by
  rw [show (fun q' ↦ F q' v t) =
    (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ F p.1 p.2.1 p.2.2) ∘ (fun q' ↦ (q', v, t)) from rfl]
  exact DifferentiableAt.comp (f := fun q' : Fin n → ℝ ↦ (q', v, t)) q hF
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) q (v, t)).differentiableAt

private lemma differentiableAt_vel_slice
    {F : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ} {q v : Fin n → ℝ} {t : ℝ}
    (hF : DifferentiableAt ℝ (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ F p.1 p.2.1 p.2.2)
      (q, v, t)) : DifferentiableAt ℝ (fun v' ↦ F q v' t) v := by
  rw [show (fun v' ↦ F q v' t) =
    (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ F p.1 p.2.1 p.2.2) ∘ (fun v' ↦ (q, v', t)) from rfl]
  exact DifferentiableAt.comp (f := fun v' : Fin n → ℝ ↦ (q, v', t)) v hF
    ((hasFDerivAt_const (𝕜 := ℝ) q v).prodMk
      ((hasFDerivAt_id (𝕜 := ℝ) v).prodMk (hasFDerivAt_const (𝕜 := ℝ) t v))).differentiableAt

private lemma differentiableAt_along_eval
    {F : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ} {q : ℝ → Fin n → ℝ} {t : ℝ}
    (hF : ContDiffAt ℝ 2 (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ F p.1 p.2.1 p.2.2)
      (q t, deriv q t, t)) (hq : DifferentiableAt ℝ q t) (hdq : DifferentiableAt ℝ (deriv q) t) :
    DifferentiableAt ℝ (fun s ↦ F (q s) (deriv q s) s) t := by
  rw [show (fun s ↦ F (q s) (deriv q s) s) =
    (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ F p.1 p.2.1 p.2.2) ∘
      (fun s ↦ (q s, deriv q s, s)) from rfl]
  exact DifferentiableAt.comp (f := fun s : ℝ ↦ (q s, deriv q s, s)) t
    (hF.differentiableAt (by norm_num))
    (hq.hasDerivAt.hasFDerivAt.prodMk
      (hdq.hasDerivAt.hasFDerivAt.prodMk (hasDerivAt_id t).hasFDerivAt)).differentiableAt

/-- Additivity of `PaperLib.Dynamics.lagrangianDeriv`. -/
theorem lagrangianDeriv_add (i : Fin n)
    {F G : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ} {q : ℝ → Fin n → ℝ} {t : ℝ}
    (hF : ContDiffAt ℝ 2 (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ F p.1 p.2.1 p.2.2)
      (q t, deriv q t, t))
    (hG : ContDiffAt ℝ 2 (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ G p.1 p.2.1 p.2.2)
      (q t, deriv q t, t))
    (hq : DifferentiableAt ℝ q t) (hdq : DifferentiableAt ℝ (deriv q) t) :
    lagrangianDeriv i (fun q' v' s ↦ F q' v' s + G q' v' s) q t =
      lagrangianDeriv i F q t + lagrangianDeriv i G q t := by
  have hev :
      (fun s ↦ velPartial i (fun q' v' τ ↦ F q' v' τ + G q' v' τ) (q s) (deriv q s) s) =ᶠ[𝓝 t]
      fun s ↦ velPartial i F (q s) (deriv q s) s + velPartial i G (q s) (deriv q s) s :=
    ((eventually_differentiableAt_along hF hq hdq).and
      (eventually_differentiableAt_along hG hq hdq)).mono fun _ ⟨hFs, hGs⟩ ↦
      velPartial_add i (differentiableAt_vel_slice hFs) (differentiableAt_vel_slice hGs)
  rw [lagrangianDeriv_apply, hev.deriv_eq,
    deriv_add_fun (differentiableAt_velPartial_along i hF hq hdq)
      (differentiableAt_velPartial_along i hG hq hdq),
    posPartial_add i (differentiableAt_pos_slice (hF.differentiableAt (by norm_num)))
      (differentiableAt_pos_slice (hG.differentiableAt (by norm_num)))]
  simp only [lagrangianDeriv_apply]; ring

/-- Subtraction rule for `PaperLib.Dynamics.lagrangianDeriv`. -/
theorem lagrangianDeriv_sub (i : Fin n)
    {F G : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ} {q : ℝ → Fin n → ℝ} {t : ℝ}
    (hF : ContDiffAt ℝ 2 (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ F p.1 p.2.1 p.2.2)
      (q t, deriv q t, t))
    (hG : ContDiffAt ℝ 2 (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ G p.1 p.2.1 p.2.2)
      (q t, deriv q t, t))
    (hq : DifferentiableAt ℝ q t) (hdq : DifferentiableAt ℝ (deriv q) t) :
    lagrangianDeriv i (fun q' v' s ↦ F q' v' s - G q' v' s) q t =
      lagrangianDeriv i F q t - lagrangianDeriv i G q t := by
  have hsub : (fun q' v' s ↦ F q' v' s - G q' v' s) = fun q' v' s ↦ F q' v' s + (-G q' v' s) :=
    funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ sub_eq_add_neg _ _
  rw [hsub, lagrangianDeriv_add i hF hG.neg hq hdq, lagrangianDeriv_neg, sub_eq_add_neg]

/-- Finite-sum linearity of `PaperLib.Dynamics.lagrangianDeriv`. -/
theorem lagrangianDeriv_finset_sum {ι : Type*} (s : Finset ι)
    {F : ι → (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ} {q : ℝ → Fin n → ℝ} {t : ℝ} (i : Fin n)
    (hF : ∀ k ∈ s, ContDiffAt ℝ 2
      (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ F k p.1 p.2.1 p.2.2) (q t, deriv q t, t))
    (hq : DifferentiableAt ℝ q t) (hdq : DifferentiableAt ℝ (deriv q) t) :
    lagrangianDeriv i (fun q' v' τ ↦ ∑ k ∈ s, F k q' v' τ) q t =
      ∑ k ∈ s, lagrangianDeriv i (F k) q t := by
  have hev : (fun τ ↦ velPartial i (fun q' v' u ↦ ∑ k ∈ s, F k q' v' u) (q τ) (deriv q τ) τ) =ᶠ[𝓝 t]
      fun τ ↦ ∑ k ∈ s, velPartial i (F k) (q τ) (deriv q τ) τ :=
    ((Filter.eventually_all_finset s).mpr fun k hk ↦
      eventually_differentiableAt_along (hF k hk) hq hdq).mono fun _ hτ ↦
      velPartial_finset_sum s i fun k hk ↦ differentiableAt_vel_slice (hτ k hk)
  rw [lagrangianDeriv_apply, hev.deriv_eq,
    deriv_sum_fun s fun k hk ↦ differentiableAt_velPartial_along i (hF k hk) hq hdq,
    posPartial_finset_sum s i fun k hk ↦
      differentiableAt_pos_slice ((hF k hk).differentiableAt (by norm_num)),
    ← Finset.sum_sub_distrib]; rfl

/-- General Leibniz (product) rule for `PaperLib.Dynamics.lagrangianDeriv`. -/
theorem lagrangianDeriv_mul (i : Fin n)
    {F G : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ} {q : ℝ → Fin n → ℝ} {t : ℝ}
    (hF : ContDiffAt ℝ 2 (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ F p.1 p.2.1 p.2.2)
      (q t, deriv q t, t))
    (hG : ContDiffAt ℝ 2 (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ G p.1 p.2.1 p.2.2)
      (q t, deriv q t, t))
    (hq : DifferentiableAt ℝ q t) (hdq : DifferentiableAt ℝ (deriv q) t) :
    lagrangianDeriv i (fun q' v' s ↦ F q' v' s * G q' v' s) q t =
      lagrangianDeriv i F q t * G (q t) (deriv q t) t +
      F (q t) (deriv q t) t * lagrangianDeriv i G q t +
      velPartial i F (q t) (deriv q t) t * totalDeriv G q t +
      totalDeriv F q t * velPartial i G (q t) (deriv q t) t := by
  have hev :
      (fun s ↦ velPartial i (fun q' v' τ ↦ F q' v' τ * G q' v' τ) (q s) (deriv q s) s) =ᶠ[𝓝 t]
      fun s ↦ velPartial i F (q s) (deriv q s) s * G (q s) (deriv q s) s +
        F (q s) (deriv q s) s * velPartial i G (q s) (deriv q s) s :=
    ((eventually_differentiableAt_along hF hq hdq).and
      (eventually_differentiableAt_along hG hq hdq)).mono fun _ ⟨hFs, hGs⟩ ↦
      velPartial_mul i (differentiableAt_vel_slice hFs) (differentiableAt_vel_slice hGs)
  have hFal := differentiableAt_along_eval hF hq hdq
  have hGal := differentiableAt_along_eval hG hq hdq
  have hvF := differentiableAt_velPartial_along i hF hq hdq
  have hvG := differentiableAt_velPartial_along i hG hq hdq
  rw [lagrangianDeriv_apply, hev.deriv_eq,
    deriv_add_fun
      (f := fun s ↦ velPartial i F (q s) (deriv q s) s * G (q s) (deriv q s) s)
      (g := fun s ↦ F (q s) (deriv q s) s * velPartial i G (q s) (deriv q s) s)
      (hvF.mul hGal) (hFal.mul hvG),
    deriv_mul_fun hvF hGal, deriv_mul_fun hFal hvG,
    posPartial_mul i (differentiableAt_pos_slice (hF.differentiableAt (by norm_num)))
      (differentiableAt_pos_slice (hG.differentiableAt (by norm_num)))]
  simp only [lagrangianDeriv_apply, totalDeriv_apply]; ring

/-- Product rule for `PaperLib.Dynamics.lagrangianDeriv` with a velocity-independent multiplier
$\phi(q, t) G(q, \dot{q}, t)$. -/
theorem lagrangianDeriv_stateTime_mul (i : Fin n)
    {φ : (Fin n → ℝ) → ℝ → ℝ} {G : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ} {q : ℝ → Fin n → ℝ} {t : ℝ}
    (hφ_q : DifferentiableAt ℝ (fun q' ↦ φ q' t) (q t))
    (hφ_t : DifferentiableAt ℝ (fun s ↦ φ (q s) s) t)
    (hG : ContDiffAt ℝ 2 (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ G p.1 p.2.1 p.2.2)
      (q t, deriv q t, t))
    (hq : DifferentiableAt ℝ q t) (hdq : DifferentiableAt ℝ (deriv q) t) :
    lagrangianDeriv i (fun q' v' s ↦ φ q' s * G q' v' s) q t =
      φ (q t) t * lagrangianDeriv i G q t +
      deriv (fun s ↦ φ (q s) s) t * velPartial i G (q t) (deriv q t) t -
      partialDeriv i (fun q' ↦ φ q' t) (q t) * G (q t) (deriv q t) t := by
  have hvel : (fun s ↦ velPartial i (fun q' v' τ ↦ φ q' τ * G q' v' τ) (q s) (deriv q s) s) =
      fun s ↦ φ (q s) s * velPartial i G (q s) (deriv q s) s :=
    funext fun s ↦ velPartial_const_mul i (φ (q s) s) G (q s) (deriv q s) s
  rw [lagrangianDeriv_apply, hvel,
    deriv_mul_fun hφ_t (differentiableAt_velPartial_along i hG hq hdq),
    posPartial_mul i hφ_q (differentiableAt_pos_slice (hG.differentiableAt (by norm_num)))]
  simp only [lagrangianDeriv_apply, posPartial_apply]; ring

/-- Along $G(q(t), \dot{q}(t), t) = 0$, rescaling by $\phi(q, t)$ satisfies
$\mathcal{D}_i(\phi G) = \phi\,\mathcal{D}_i G + \dot{\phi}\,\partial_{v_i} G$. -/
theorem lagrangianDeriv_stateTime_mul_of_eq_zero (i : Fin n)
    {φ : (Fin n → ℝ) → ℝ → ℝ} {G : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ} {q : ℝ → Fin n → ℝ} {t : ℝ}
    (hφ_q : DifferentiableAt ℝ (fun q' ↦ φ q' t) (q t))
    (hφ_t : DifferentiableAt ℝ (fun s ↦ φ (q s) s) t)
    (hG : ContDiffAt ℝ 2 (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ G p.1 p.2.1 p.2.2)
      (q t, deriv q t, t))
    (hq : DifferentiableAt ℝ q t) (hdq : DifferentiableAt ℝ (deriv q) t)
    (hG0 : G (q t) (deriv q t) t = 0) :
    lagrangianDeriv i (fun q' v' s ↦ φ q' s * G q' v' s) q t =
      φ (q t) t * lagrangianDeriv i G q t +
      deriv (fun s ↦ φ (q s) s) t * velPartial i G (q t) (deriv q t) t := by
  rw [lagrangianDeriv_stateTime_mul i hφ_q hφ_t hG hq hdq, hG0, mul_zero, sub_zero]

/-- The Četaev virtual variation $\sum_i \partial_{v_i} F(q(t), \dot{q}(t), t)\,\delta q_i(t)$. -/
noncomputable def cetaevVar (F : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ)
    (q dq : ℝ → Fin n → ℝ) (t : ℝ) : ℝ :=
  ∑ i : Fin n, velPartial i F (q t) (deriv q t) t * dq t i
theorem cetaevVar_def (F : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ) (q dq : ℝ → Fin n → ℝ) :
    cetaevVar F q dq = fun t ↦ ∑ i : Fin n, velPartial i F (q t) (deriv q t) t * dq t i := by rfl
@[simp, grind =] theorem cetaevVar_apply (F : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ)
    (q dq : ℝ → Fin n → ℝ) (t : ℝ) :
    cetaevVar F q dq t = ∑ i : Fin n, velPartial i F (q t) (deriv q t) t * dq t i := by rfl

/-- The isochronous total variation
$\sum_i \partial_{q_i} F\,\delta q_i + \sum_i \partial_{v_i} F\,\delta \dot{q}_i$. -/
noncomputable def totalVar (F : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ)
    (q dq ddq : ℝ → Fin n → ℝ) (t : ℝ) : ℝ :=
  ∑ i : Fin n, posPartial i F (q t) (deriv q t) t * dq t i +
    ∑ i : Fin n, velPartial i F (q t) (deriv q t) t * ddq t i
theorem totalVar_def (F : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ) (q dq ddq : ℝ → Fin n → ℝ) :
    totalVar F q dq ddq = fun t ↦
      ∑ i : Fin n, posPartial i F (q t) (deriv q t) t * dq t i +
        ∑ i : Fin n, velPartial i F (q t) (deriv q t) t * ddq t i := by rfl
@[simp, grind =] theorem totalVar_apply (F : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ)
    (q dq ddq : ℝ → Fin n → ℝ) (t : ℝ) : totalVar F q dq ddq t =
      ∑ i : Fin n, posPartial i F (q t) (deriv q t) t * dq t i +
        ∑ i : Fin n, velPartial i F (q t) (deriv q t) t * ddq t i := by rfl

/-- Coordinate version of the **Fundamental Transpositional Rule**. -/
theorem transpositionalRule_of_differentiableAt
    {F : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ} {q dq ddq : ℝ → Fin n → ℝ} {t : ℝ}
    (hv : ∀ i : Fin n, DifferentiableAt ℝ (fun s ↦ velPartial i F (q s) (deriv q s) s) t)
    (hdq : ∀ i : Fin n, DifferentiableAt ℝ (fun s ↦ dq s i) t) :
    totalVar F q dq ddq t - deriv (fun s ↦ cetaevVar F q dq s) t =
      ∑ i : Fin n, velPartial i F (q t) (deriv q t) t *
        (ddq t i - deriv (fun s ↦ dq s i) t) -
      ∑ i : Fin n, lagrangianDeriv i F q t * dq t i := by
  have hcet : (fun s ↦ cetaevVar F q dq s) =
      fun s ↦ ∑ i : Fin n, velPartial i F (q s) (deriv q s) s * dq s i :=
    funext fun s ↦ cetaevVar_apply F q dq s
  rw [totalVar_apply, hcet,
    deriv_sum_fun Finset.univ (f := fun i s ↦ velPartial i F (q s) (deriv q s) s * dq s i)
      fun i _ ↦ (hv i).mul (hdq i)]
  simp only [lagrangianDeriv_apply, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [deriv_mul_fun (hv i) (hdq i)]; ring

/-- **Fundamental Transpositional Rule** relating total variation, Četaev variation derivative,
transpositional defect $\delta\dot{q}_i - \frac{d}{dt}\delta q_i$, and $\mathcal{D}_i F$. -/
theorem transpositionalRule {F : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ}
    {q dq ddq : ℝ → Fin n → ℝ} {t : ℝ}
    (hF : ContDiffAt ℝ 2 (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ F p.1 p.2.1 p.2.2)
      (q t, deriv q t, t))
    (hq : DifferentiableAt ℝ q t) (hdq_q : DifferentiableAt ℝ (deriv q) t)
    (hdq : DifferentiableAt ℝ dq t) :
    totalVar F q dq ddq t - deriv (fun s ↦ cetaevVar F q dq s) t =
      ∑ i : Fin n, velPartial i F (q t) (deriv q t) t *
        (ddq t i - deriv (fun s ↦ dq s i) t) -
      ∑ i : Fin n, lagrangianDeriv i F q t * dq t i :=
  transpositionalRule_of_differentiableAt
    (fun i ↦ differentiableAt_velPartial_along i hF hq hdq_q)
    (differentiableAt_pi.mp hdq)

end LagrangianDerivAndVariations

/-! ### Constraint Jacobians, variation conditions, and geometric variation spaces -/

section ConstraintGeometry

variable {κ n : ℕ}

/-- The configuration Jacobian matrix $A(q, v, t) \in \mathrm{M}_{\kappa \times n}(\mathbb{R})$. -/
noncomputable def posJacobian (g : Fin κ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ)
    (q v : Fin n → ℝ) (t : ℝ) : Matrix (Fin κ) (Fin n) ℝ :=
  Matrix.of fun ν i ↦ posPartial i (g ν) q v t
theorem posJacobian_def (g : Fin κ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ) (q v : Fin n → ℝ)
    (t : ℝ) : posJacobian g q v t = Matrix.of fun ν i ↦ posPartial i (g ν) q v t := by rfl
@[simp, grind =] theorem posJacobian_apply (g : Fin κ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ)
    (q v : Fin n → ℝ) (t : ℝ) (ν : Fin κ) (i : Fin n) :
    posJacobian g q v t ν i = posPartial i (g ν) q v t := by rfl

/-- The velocity Jacobian matrix $B(q, v, t) \in \mathrm{M}_{\kappa \times n}(\mathbb{R})$. -/
noncomputable def velJacobian (g : Fin κ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ)
    (q v : Fin n → ℝ) (t : ℝ) : Matrix (Fin κ) (Fin n) ℝ :=
  Matrix.of fun ν i ↦ velPartial i (g ν) q v t
theorem velJacobian_def (g : Fin κ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ) (q v : Fin n → ℝ)
    (t : ℝ) : velJacobian g q v t = Matrix.of fun ν i ↦ velPartial i (g ν) q v t := by rfl
@[simp, grind =] theorem velJacobian_apply (g : Fin κ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ)
    (q v : Fin n → ℝ) (t : ℝ) (ν : Fin κ) (i : Fin n) :
    velJacobian g q v t ν i = velPartial i (g ν) q v t := by rfl

/-- The constraint Lagrangian derivative matrix
$D(q, t) \in \mathrm{M}_{\kappa \times n}(\mathbb{R})$. -/
noncomputable def lagrangianDerivMatrix
    (g : Fin κ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ) (q : ℝ → Fin n → ℝ) (t : ℝ) :
    Matrix (Fin κ) (Fin n) ℝ := Matrix.of fun ν i ↦ lagrangianDeriv i (g ν) q t
theorem lagrangianDerivMatrix_def (g : Fin κ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ)
    (q : ℝ → Fin n → ℝ) (t : ℝ) :
    lagrangianDerivMatrix g q t = Matrix.of fun ν i ↦ lagrangianDeriv i (g ν) q t := by rfl
@[simp, grind =] theorem lagrangianDerivMatrix_apply
    (g : Fin κ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ) (q : ℝ → Fin n → ℝ) (t : ℝ)
    (ν : Fin κ) (i : Fin n) :
    lagrangianDerivMatrix g q t ν i = lagrangianDeriv i (g ν) q t := by rfl

/-- Matrix identity $D = \dot{B} - A$. -/
theorem lagrangianDerivMatrix_eq_deriv_velJacobian_sub_posJacobian
    (g : Fin κ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ) (q : ℝ → Fin n → ℝ) (t : ℝ) :
    lagrangianDerivMatrix g q t =
      Matrix.of (fun ν i ↦ deriv (fun s ↦ velJacobian g (q s) (deriv q s) s ν i) t) -
        posJacobian g (q t) (deriv q t) t := by ext ν i; rfl

/-- Full-row-rank regularity condition $\mathrm{rank}\,B(q, v, t) = \kappa$. -/
def IsRegularConstraint (g : Fin κ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ)
    (q v : Fin n → ℝ) (t : ℝ) : Prop := (velJacobian g q v t).rank = κ
theorem isRegularConstraint_def (g : Fin κ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ)
    (q v : Fin n → ℝ) (t : ℝ) :
    IsRegularConstraint g q v t ↔ (velJacobian g q v t).rank = κ := Iff.rfl
@[simp, grind =] theorem isRegularConstraint_iff
    {g : Fin κ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ} {q v : Fin n → ℝ} {t : ℝ} :
    IsRegularConstraint g q v t ↔ (velJacobian g q v t).rank = κ := Iff.rfl

/-- Condition $(A)$ (Četaev condition): $\forall \nu$, `cetaevVar (g ν) q dq t = 0`. -/
def SatisfiesCetaev (g : Fin κ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ)
    (q dq : ℝ → Fin n → ℝ) (t : ℝ) : Prop := ∀ ν : Fin κ, cetaevVar (g ν) q dq t = 0
theorem satisfiesCetaev_def (g : Fin κ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ)
    (q dq : ℝ → Fin n → ℝ) (t : ℝ) :
    SatisfiesCetaev g q dq t ↔ ∀ ν : Fin κ, cetaevVar (g ν) q dq t = 0 := Iff.rfl
@[grind =] theorem satisfiesCetaev_iff
    {g : Fin κ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ} {q dq : ℝ → Fin n → ℝ} {t : ℝ} :
    SatisfiesCetaev g q dq t ↔ ∀ ν : Fin κ, cetaevVar (g ν) q dq t = 0 := Iff.rfl

/-- Condition $(B)$ (isochronous total variation compatibility):
$\forall \nu$, `totalVar (g ν) q dq ddq t = 0`. -/
def SatisfiesTotalVar (g : Fin κ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ)
    (q dq ddq : ℝ → Fin n → ℝ) (t : ℝ) : Prop := ∀ ν : Fin κ, totalVar (g ν) q dq ddq t = 0
theorem satisfiesTotalVar_def (g : Fin κ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ)
    (q dq ddq : ℝ → Fin n → ℝ) (t : ℝ) :
    SatisfiesTotalVar g q dq ddq t ↔ ∀ ν : Fin κ, totalVar (g ν) q dq ddq t = 0 := Iff.rfl
@[grind =] theorem satisfiesTotalVar_iff
    {g : Fin κ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ} {q dq ddq : ℝ → Fin n → ℝ} {t : ℝ} :
    SatisfiesTotalVar g q dq ddq t ↔ ∀ ν : Fin κ, totalVar (g ν) q dq ddq t = 0 := Iff.rfl

/-- Condition $(C_0)$ (Lagrange commutation): $\delta\dot{q}_i(t) = \frac{d}{dt}\delta q_i(t)$. -/
def SatisfiesCommutation (dq ddq : ℝ → Fin n → ℝ) (t : ℝ) : Prop :=
  ∀ i : Fin n, ddq t i = deriv (fun s ↦ dq s i) t
theorem satisfiesCommutation_def (dq ddq : ℝ → Fin n → ℝ) (t : ℝ) :
    SatisfiesCommutation dq ddq t ↔ ∀ i : Fin n, ddq t i = deriv (fun s ↦ dq s i) t := Iff.rfl
@[grind =] theorem satisfiesCommutation_iff {dq ddq : ℝ → Fin n → ℝ} {t : ℝ} :
    SatisfiesCommutation dq ddq t ↔ ∀ i : Fin n, ddq t i = deriv (fun s ↦ dq s i) t := Iff.rfl

/-- Condition $(C)$ (transpositional matrix relation):
$\delta\dot{q}_i(t) - \frac{d}{dt}\delta q_i(t) = \sum_j W_{ij}\,\delta q_j(t)$. -/
def SatisfiesTranspositionalMatrix (W : Matrix (Fin n) (Fin n) ℝ)
    (dq ddq : ℝ → Fin n → ℝ) (t : ℝ) : Prop :=
  ∀ i : Fin n, ddq t i - deriv (fun s ↦ dq s i) t = ∑ j : Fin n, W i j * dq t j
theorem satisfiesTranspositionalMatrix_def (W : Matrix (Fin n) (Fin n) ℝ)
    (dq ddq : ℝ → Fin n → ℝ) (t : ℝ) : SatisfiesTranspositionalMatrix W dq ddq t ↔
      ∀ i : Fin n, ddq t i - deriv (fun s ↦ dq s i) t = ∑ j : Fin n, W i j * dq t j := Iff.rfl
@[grind =] theorem satisfiesTranspositionalMatrix_iff
    {W : Matrix (Fin n) (Fin n) ℝ} {dq ddq : ℝ → Fin n → ℝ} {t : ℝ} :
    SatisfiesTranspositionalMatrix W dq ddq t ↔
      ∀ i : Fin n, ddq t i - deriv (fun s ↦ dq s i) t = ∑ j : Fin n, W i j * dq t j := Iff.rfl

/-- Condition $(C_1)$ (partial commutation on the first `m` independent coordinates). -/
def SatisfiesPartialCommutation {κ : ℕ} (m : ℕ)
    (dq ddq : ℝ → Fin (m + κ) → ℝ) (t : ℝ) : Prop :=
  ∀ r : Fin m, ddq t (Fin.castAdd κ r) = deriv (fun s ↦ dq s (Fin.castAdd κ r)) t
theorem satisfiesPartialCommutation_def {κ : ℕ} (m : ℕ)
    (dq ddq : ℝ → Fin (m + κ) → ℝ) (t : ℝ) : SatisfiesPartialCommutation m dq ddq t ↔
      ∀ r : Fin m, ddq t (Fin.castAdd κ r) = deriv (fun s ↦ dq s (Fin.castAdd κ r)) t :=
  Iff.rfl
@[grind =] theorem satisfiesPartialCommutation_iff {κ : ℕ} (m : ℕ)
    {dq ddq : ℝ → Fin (m + κ) → ℝ} {t : ℝ} : SatisfiesPartialCommutation m dq ddq t ↔
      ∀ r : Fin m, ddq t (Fin.castAdd κ r) = deriv (fun s ↦ dq s (Fin.castAdd κ r)) t :=
  Iff.rfl

/-- The Četaev virtual-displacement linear subspace
$\mathcal{D}(q, v, t) = \ker B(q, v, t) \subseteq \mathbb{R}^n$. -/
noncomputable def cetaevSubspace (g : Fin κ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ)
    (q v : Fin n → ℝ) (t : ℝ) : Submodule ℝ (Fin n → ℝ) :=
  LinearMap.ker (velJacobian g q v t).mulVecLin
theorem cetaevSubspace_def (g : Fin κ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ) (q v : Fin n → ℝ)
    (t : ℝ) : cetaevSubspace g q v t = LinearMap.ker (velJacobian g q v t).mulVecLin := by rfl
@[simp, grind =] theorem mem_cetaevSubspace_iff (g : Fin κ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ)
    (q v : Fin n → ℝ) (t : ℝ) (w : Fin n → ℝ) :
    w ∈ cetaevSubspace g q v t ↔ (velJacobian g q v t).mulVec w = 0 := LinearMap.mem_ker

/-- Entrywise dot-product characterization of `PaperLib.Dynamics.cetaevSubspace`. -/
theorem mem_cetaevSubspace_iff_dotProduct (g : Fin κ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ)
    (q v : Fin n → ℝ) (t : ℝ) (w : Fin n → ℝ) : w ∈ cetaevSubspace g q v t ↔
      ∀ ν : Fin κ, dotProduct (fun i ↦ velPartial i (g ν) q v t) w = 0 := by
  rw [mem_cetaevSubspace_iff, funext_iff]; exact forall_congr' fun _ ↦ Iff.rfl

/-- Dimension formula $\dim \mathcal{D}(q, v, t) = n - \kappa$ under full-row-rank regularity. -/
theorem finrank_cetaevSubspace_eq {g : Fin κ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ}
    {q v : Fin n → ℝ} {t : ℝ} (hκ : κ ≤ n) (hreg : IsRegularConstraint g q v t) :
    Module.finrank ℝ (cetaevSubspace g q v t) = n - κ := by
  have hsum := LinearMap.finrank_range_add_finrank_ker (velJacobian g q v t).mulVecLin
  have hrange : Module.finrank ℝ (LinearMap.range (velJacobian g q v t).mulVecLin) = κ := by
    rw [Matrix.finrank_range_mulVecLin, isRegularConstraint_iff.mp hreg]
  rw [← cetaevSubspace_def, hrange, Module.finrank_fin_fun] at hsum; omega

/-- The affine subspace of constraint-compatible velocity variations
$\mathcal{A}_{\delta q}(q, v, t) = \{u \in \mathbb{R}^n : A\,\delta q + B\,u = 0\}$. -/
noncomputable def consistentVelAffine (g : Fin κ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ)
    (q v : Fin n → ℝ) (t : ℝ) (dq : Fin n → ℝ) : AffineSubspace ℝ (Fin n → ℝ) where
  carrier := {u : Fin n → ℝ |
    (posJacobian g q v t).mulVec dq + (velJacobian g q v t).mulVec u = 0}
  smul_vsub_vadd_mem' c u₁ u₂ u₃ hu₁ hu₂ hu₃ := by
    change (posJacobian g q v t).mulVec dq +
      (velJacobian g q v t).mulVec (c • (u₁ - u₂) + u₃) = 0
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_sub]
    have h12 : (velJacobian g q v t).mulVec u₁ - (velJacobian g q v t).mulVec u₂ = 0 := by
      calc (velJacobian g q v t).mulVec u₁ - (velJacobian g q v t).mulVec u₂
          = ((posJacobian g q v t).mulVec dq + (velJacobian g q v t).mulVec u₁) -
            ((posJacobian g q v t).mulVec dq + (velJacobian g q v t).mulVec u₂) := by abel
        _ = 0 - 0 := by rw [hu₁, hu₂]
        _ = 0 := sub_zero 0
    rw [h12, smul_zero, zero_add]; exact hu₃

theorem consistentVelAffine_def (g : Fin κ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ) (q v : Fin n → ℝ)
    (t : ℝ) (dq : Fin n → ℝ) : (consistentVelAffine g q v t dq : Set (Fin n → ℝ)) =
      {u : Fin n → ℝ | (posJacobian g q v t).mulVec dq + (velJacobian g q v t).mulVec u = 0} := by
  rfl
@[simp, grind =] theorem mem_consistentVelAffine_iff
    (g : Fin κ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ) (q v : Fin n → ℝ) (t : ℝ)
    (dq u : Fin n → ℝ) : u ∈ consistentVelAffine g q v t dq ↔
      (posJacobian g q v t).mulVec dq + (velJacobian g q v t).mulVec u = 0 := Iff.rfl

private lemma velJacobian_vecMul_injective {g : Fin κ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ}
    {q v : Fin n → ℝ} {t : ℝ} (hreg : IsRegularConstraint g q v t) :
    Function.Injective (velJacobian g q v t).vecMul :=
  (Matrix.isUnit_self_mul_conjTranspose_iff_vecMul_injective _).mp
    ((Matrix.isUnit_self_mul_conjTranspose_iff_rank_eq_card _).mpr
      (by simpa [Fintype.card_fin] using hreg))

private lemma velJacobian_mul_pinv {g : Fin κ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ}
    {q v : Fin n → ℝ} {t : ℝ} (hreg : IsRegularConstraint g q v t) :
    velJacobian g q v t * (velJacobian g q v t).pinv = 1 := by
  let B : Matrix (Fin κ) (Fin n) ℝ := velJacobian g q v t
  have hvec : Function.Injective B.vecMul := velJacobian_vecMul_injective hreg
  have hunit : IsUnit (B * Bᴴ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp
      ((Matrix.isUnit_self_mul_conjTranspose_iff_vecMul_injective B).mpr hvec)
  change B * B.pinv = 1
  rw [Matrix.pinv_eq_of_vecMul_injective hvec, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hunit]

/-- Parametrization of `consistentVelAffine g q v t dq` via any right inverse `B_inv` satisfying
`velJacobian g q v t * B_inv = 1`. -/
theorem mem_consistentVelAffine_iff_exists_rightInverse
    {g : Fin κ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ}
    {q v : Fin n → ℝ} {t : ℝ} {B_inv : Matrix (Fin n) (Fin κ) ℝ}
    (hB : velJacobian g q v t * B_inv = 1) (dq u : Fin n → ℝ) :
    u ∈ consistentVelAffine g q v t dq ↔
      ∃ w ∈ cetaevSubspace g q v t, u = w - (B_inv * posJacobian g q v t).mulVec dq := by
  let A : Matrix (Fin κ) (Fin n) ℝ := posJacobian g q v t
  let B : Matrix (Fin κ) (Fin n) ℝ := velJacobian g q v t
  change A.mulVec dq + B.mulVec u = 0 ↔ ∃ w ∈ cetaevSubspace g q v t, u = w - (B_inv * A).mulVec dq
  constructor
  · intro hu
    refine ⟨u + (B_inv * A).mulVec dq, ?_, by abel⟩
    rw [mem_cetaevSubspace_iff]
    change B.mulVec (u + (B_inv * A).mulVec dq) = 0
    rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hB, Matrix.one_mul,
      add_comm, hu]
  · rintro ⟨w, hw, rfl⟩
    rw [mem_cetaevSubspace_iff] at hw
    change B.mulVec w = 0 at hw
    rw [Matrix.mulVec_sub, hw, zero_sub, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hB,
      Matrix.one_mul, add_neg_cancel]

/-- Nonemptiness of `consistentVelAffine g q v t dq` under `IsRegularConstraint`, constructed via
`(velJacobian g q v t).pinv`. -/
theorem consistentVelAffine_nonempty {g : Fin κ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ}
    {q v : Fin n → ℝ} {t : ℝ} (hreg : IsRegularConstraint g q v t) (dq : Fin n → ℝ) :
    (consistentVelAffine g q v t dq : Set (Fin n → ℝ)).Nonempty := by
  refine ⟨-((velJacobian g q v t).pinv * posJacobian g q v t).mulVec dq, ?_⟩
  rw [SetLike.mem_coe, mem_consistentVelAffine_iff_exists_rightInverse (velJacobian_mul_pinv hreg)]
  exact ⟨0, Submodule.zero_mem _, (zero_sub _).symm⟩

/-- Direction submodule of `consistentVelAffine g q v t dq` equals `cetaevSubspace g q v t`
when nonempty. -/
theorem consistentVelAffine_direction_eq_of_nonempty
    {g : Fin κ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ} {q v : Fin n → ℝ} {t : ℝ} {dq : Fin n → ℝ}
    (hne : (consistentVelAffine g q v t dq : Set (Fin n → ℝ)).Nonempty) :
    (consistentVelAffine g q v t dq).direction = cetaevSubspace g q v t := by
  obtain ⟨u₀, hu₀⟩ := hne; ext w
  rw [← AffineSubspace.vadd_mem_iff_mem_direction w hu₀, vadd_eq_add,
    mem_consistentVelAffine_iff, mem_cetaevSubspace_iff, Matrix.mulVec_add]
  have hu₀' : (posJacobian g q v t).mulVec dq + (velJacobian g q v t).mulVec u₀ = 0 := hu₀
  calc (posJacobian g q v t).mulVec dq +
        ((velJacobian g q v t).mulVec w + (velJacobian g q v t).mulVec u₀) = 0
      ↔ (velJacobian g q v t).mulVec w +
          ((posJacobian g q v t).mulVec dq + (velJacobian g q v t).mulVec u₀) = 0 := by
          rw [add_left_comm]
    _ ↔ (velJacobian g q v t).mulVec w = 0 := by rw [hu₀', add_zero]

/-- Direction submodule of `consistentVelAffine g q v t dq` equals `cetaevSubspace g q v t`
under `IsRegularConstraint`. -/
theorem consistentVelAffine_direction_eq {g : Fin κ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ}
    {q v : Fin n → ℝ} {t : ℝ} (hreg : IsRegularConstraint g q v t) (dq : Fin n → ℝ) :
    (consistentVelAffine g q v t dq).direction = cetaevSubspace g q v t :=
  consistentVelAffine_direction_eq_of_nonempty (consistentVelAffine_nonempty hreg dq)

private lemma deriv_pi_apply {f : ℝ → Fin n → ℝ} {t : ℝ}
    (hf : DifferentiableAt ℝ f t) (i : Fin n) : deriv (fun s ↦ f s i) t = deriv f t i :=
  ((hasFDerivAt_apply (𝕜 := ℝ) i (f t)).comp_hasDerivAt t hf.hasDerivAt).deriv

private lemma cetaevVar_deriv_eq_zero {g : Fin κ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ}
    {q dq : ℝ → Fin n → ℝ} {t : ℝ} (hcetaev : ∀ᶠ s in 𝓝 t, SatisfiesCetaev g q dq s)
    (ν : Fin κ) : deriv (fun s ↦ cetaevVar (g ν) q dq s) t = 0 := by
  have hev : (fun s ↦ cetaevVar (g ν) q dq s) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
    hcetaev.mono fun s hs ↦ hs ν
  rw [hev.deriv_eq, deriv_const]

/-- Coordinate form of the matrix transpositional identity:
$B *ᵥ (\delta\dot{q} - \frac{d}{dt}\delta q) = D *ᵥ \delta q$. -/
theorem velJacobian_mulVec_commutationError_coord_eq
    {g : Fin κ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ} {q dq ddq : ℝ → Fin n → ℝ} {t : ℝ}
    (hv : ∀ ν : Fin κ, ∀ i : Fin n,
      DifferentiableAt ℝ (fun s ↦ velPartial i (g ν) (q s) (deriv q s) s) t)
    (hdq : ∀ i : Fin n, DifferentiableAt ℝ (fun s ↦ dq s i) t)
    (hcetaev : ∀ᶠ s in 𝓝 t, SatisfiesCetaev g q dq s)
    (htot : SatisfiesTotalVar g q dq ddq t) :
    (velJacobian g (q t) (deriv q t) t).mulVec (fun i ↦ ddq t i - deriv (fun s ↦ dq s i) t) =
      (lagrangianDerivMatrix g q t).mulVec (dq t) := by
  ext ν
  have htr := transpositionalRule_of_differentiableAt (F := g ν) (ddq := ddq) (hv ν) hdq
  rw [htot ν, cetaevVar_deriv_eq_zero hcetaev ν, sub_zero] at htr
  exact sub_eq_zero.mp htr.symm

/-- Matrix transpositional identity: under $(A)$ on a neighborhood of `t` and $(B)$ at `t`,
$B *ᵥ (\delta\dot{q}(t) - \frac{d}{dt}\delta q(t)) = D *ᵥ \delta q(t)$. -/
theorem velJacobian_mulVec_commutationError_eq
    {g : Fin κ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ} {q dq ddq : ℝ → Fin n → ℝ} {t : ℝ}
    (hg : ∀ ν : Fin κ, ContDiffAt ℝ 2
      (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ g ν p.1 p.2.1 p.2.2) (q t, deriv q t, t))
    (hq : DifferentiableAt ℝ q t) (hdq_q : DifferentiableAt ℝ (deriv q) t)
    (hdq : DifferentiableAt ℝ dq t) (hcetaev : ∀ᶠ s in 𝓝 t, SatisfiesCetaev g q dq s)
    (htot : SatisfiesTotalVar g q dq ddq t) :
    (velJacobian g (q t) (deriv q t) t).mulVec (ddq t - deriv dq t) =
      (lagrangianDerivMatrix g q t).mulVec (dq t) := by
  have hsub : ddq t - deriv dq t = fun i ↦ ddq t i - deriv (fun s ↦ dq s i) t :=
    funext fun i ↦ by rw [Pi.sub_apply, deriv_pi_apply hdq i]
  rw [hsub]
  exact velJacobian_mulVec_commutationError_coord_eq
    (fun ν i ↦ differentiableAt_velPartial_along i (hg ν) hq hdq_q)
    (differentiableAt_pi.mp hdq) hcetaev htot

/-- Under $(A)$ on a neighborhood of `t`, $(B)$ at `t`, and Lagrange commutation $(C_0)$ at `t`,
$D *ᵥ \delta q(t) = 0$. -/
theorem lagrangianDerivMatrix_mulVec_eq_zero_of_commutation
    {g : Fin κ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ} {q dq ddq : ℝ → Fin n → ℝ} {t : ℝ}
    (hg : ∀ ν : Fin κ, ContDiffAt ℝ 2
      (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ g ν p.1 p.2.1 p.2.2) (q t, deriv q t, t))
    (hq : DifferentiableAt ℝ q t) (hdq_q : DifferentiableAt ℝ (deriv q) t)
    (hdq : DifferentiableAt ℝ dq t) (hcetaev : ∀ᶠ s in 𝓝 t, SatisfiesCetaev g q dq s)
    (htot : SatisfiesTotalVar g q dq ddq t) (hcomm : SatisfiesCommutation dq ddq t) :
    (lagrangianDerivMatrix g q t).mulVec (dq t) = 0 := by
  have herr : (fun i ↦ ddq t i - deriv (fun s ↦ dq s i) t) = 0 :=
    funext fun i ↦ sub_eq_zero.mpr (hcomm i)
  rw [← velJacobian_mulVec_commutationError_coord_eq
    (fun ν i ↦ differentiableAt_velPartial_along i (hg ν) hq hdq_q)
    (differentiableAt_pi.mp hdq) hcetaev htot, herr, Matrix.mulVec_zero]

/-- When $(A)$ holds on a neighborhood of `t`, $(B)$ holds at `t`, and $D *ᵥ \delta q(t) = 0$, the
commutation error $\delta\dot{q}(t) - \frac{d}{dt}\delta q(t)$ lies in `cetaevSubspace`. -/
theorem commutationError_mem_cetaevSubspace
    {g : Fin κ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ} {q dq ddq : ℝ → Fin n → ℝ} {t : ℝ}
    (hg : ∀ ν : Fin κ, ContDiffAt ℝ 2
      (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ g ν p.1 p.2.1 p.2.2) (q t, deriv q t, t))
    (hq : DifferentiableAt ℝ q t) (hdq_q : DifferentiableAt ℝ (deriv q) t)
    (hdq : DifferentiableAt ℝ dq t) (hcetaev : ∀ᶠ s in 𝓝 t, SatisfiesCetaev g q dq s)
    (htot : SatisfiesTotalVar g q dq ddq t) (hD : (lagrangianDerivMatrix g q t).mulVec (dq t) = 0) :
    ddq t - deriv dq t ∈ cetaevSubspace g (q t) (deriv q t) t := by
  rw [mem_cetaevSubspace_iff,
    velJacobian_mulVec_commutationError_eq hg hq hdq_q hdq hcetaev htot, hD]

private lemma add_mulVec_deriv_cetaev_eq
    {g : Fin κ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ} {q dq : ℝ → Fin n → ℝ} {t : ℝ}
    (hg : ∀ ν : Fin κ, ContDiffAt ℝ 2
      (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ g ν p.1 p.2.1 p.2.2) (q t, deriv q t, t))
    (hq : DifferentiableAt ℝ q t) (hdq_q : DifferentiableAt ℝ (deriv q) t)
    (hdq : DifferentiableAt ℝ dq t) (hcetaev : ∀ᶠ s in 𝓝 t, SatisfiesCetaev g q dq s) :
    (posJacobian g (q t) (deriv q t) t).mulVec (dq t) +
      (velJacobian g (q t) (deriv q t) t).mulVec (deriv dq t) =
      -(lagrangianDerivMatrix g q t).mulVec (dq t) := by
  ext ν
  have htr := transpositionalRule (F := g ν) (ddq := fun s ↦ deriv dq s) (hg ν) hq hdq_q hdq
  have herr0 : ∀ i : Fin n, deriv dq t i - deriv (fun s ↦ dq s i) t = 0 :=
    fun i ↦ sub_eq_zero.mpr (deriv_pi_apply hdq i).symm
  rw [cetaevVar_deriv_eq_zero hcetaev ν, sub_zero] at htr
  simp only [herr0, mul_zero, Finset.sum_const_zero, zero_sub] at htr; exact htr

/-- Along a Četaev variation field `dq` on a neighborhood of `t`, `deriv dq t` belongs to
`consistentVelAffine` when $D *ᵥ \delta q(t) = 0$. -/
theorem deriv_cetaev_mem_consistentVelAffine
    {g : Fin κ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ} {q dq : ℝ → Fin n → ℝ} {t : ℝ}
    (hg : ∀ ν : Fin κ, ContDiffAt ℝ 2
      (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ g ν p.1 p.2.1 p.2.2) (q t, deriv q t, t))
    (hq : DifferentiableAt ℝ q t) (hdq_q : DifferentiableAt ℝ (deriv q) t)
    (hdq : DifferentiableAt ℝ dq t) (hcetaev : ∀ᶠ s in 𝓝 t, SatisfiesCetaev g q dq s)
    (hD : (lagrangianDerivMatrix g q t).mulVec (dq t) = 0) :
    deriv dq t ∈ consistentVelAffine g (q t) (deriv q t) t (dq t) := by
  rw [mem_consistentVelAffine_iff, add_mulVec_deriv_cetaev_eq hg hq hdq_q hdq hcetaev, hD, neg_zero]

/-- When Četaev condition $(A)$ holds on a neighborhood of `t` and $D *ᵥ \delta q(t) \neq 0$,
`consistentVelAffine` is disjoint from `{deriv dq t}`. -/
theorem disjoint_consistentVelAffine_of_lagrangianDerivMatrix_mulVec_ne_zero
    {g : Fin κ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ} {q dq : ℝ → Fin n → ℝ} {t : ℝ}
    (hg : ∀ ν : Fin κ, ContDiffAt ℝ 2
      (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ g ν p.1 p.2.1 p.2.2) (q t, deriv q t, t))
    (hq : DifferentiableAt ℝ q t) (hdq_q : DifferentiableAt ℝ (deriv q) t)
    (hdq : DifferentiableAt ℝ dq t) (hcetaev : ∀ᶠ s in 𝓝 t, SatisfiesCetaev g q dq s)
    (hD : (lagrangianDerivMatrix g q t).mulVec (dq t) ≠ 0) :
    Disjoint (consistentVelAffine g (q t) (deriv q t) t (dq t) : Set (Fin n → ℝ))
      {deriv dq t} := by
  rw [Set.disjoint_singleton_right, SetLike.mem_coe, mem_consistentVelAffine_iff,
    add_mulVec_deriv_cetaev_eq hg hq hdq_q hdq hcetaev, neg_eq_zero]
  exact hD

/-- Under condition $(C)$ (`SatisfiesTranspositionalMatrix W dq ddq t`), $(A)$ on a neighborhood
of `t`, and $(B)$ at `t`, $(B W) *ᵥ \delta q(t) = D *ᵥ \delta q(t)$. -/
theorem velJacobian_mul_transpositionalMatrix_mulVec
    {g : Fin κ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ}
    {W : Matrix (Fin n) (Fin n) ℝ} {q dq ddq : ℝ → Fin n → ℝ} {t : ℝ}
    (hg : ∀ ν : Fin κ, ContDiffAt ℝ 2
      (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ g ν p.1 p.2.1 p.2.2) (q t, deriv q t, t))
    (hq : DifferentiableAt ℝ q t) (hdq_q : DifferentiableAt ℝ (deriv q) t)
    (hdq : DifferentiableAt ℝ dq t) (hcetaev : ∀ᶠ s in 𝓝 t, SatisfiesCetaev g q dq s)
    (htot : SatisfiesTotalVar g q dq ddq t) (hW : SatisfiesTranspositionalMatrix W dq ddq t) :
    (velJacobian g (q t) (deriv q t) t * W).mulVec (dq t) =
      (lagrangianDerivMatrix g q t).mulVec (dq t) := by
  have herr : ddq t - deriv dq t = W.mulVec (dq t) :=
    funext fun i ↦ by rw [Pi.sub_apply, ← deriv_pi_apply hdq i]; exact hW i
  rw [← Matrix.mulVec_mulVec, ← herr]
  exact velJacobian_mulVec_commutationError_eq hg hq hdq_q hdq hcetaev htot

/-! #### Orthogonal complement characterization and Lagrange multipliers -/

private noncomputable def cetaevEuclideanSubspace
    (g : Fin κ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ)
    (q v : Fin n → ℝ) (t : ℝ) : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  (cetaevSubspace g q v t).comap (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toLinearMap

private lemma inner_toLp_eq_sum (x y : Fin n → ℝ) :
    inner ℝ (WithLp.toLp 2 x) (WithLp.toLp 2 y) = ∑ i : Fin n, x i * y i := by
  rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [RCLike.inner_apply, conj_trivial, mul_comm]

private lemma orthogonal_cetaevEuclideanSubspace_eq_span
    (g : Fin κ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ) (q v : Fin n → ℝ) (t : ℝ) :
    (cetaevEuclideanSubspace g q v t)ᗮ =
      Submodule.span ℝ
        (Set.range fun μ : Fin κ ↦ WithLp.toLp 2 (fun i ↦ velJacobian g q v t μ i)) := by
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
    Submodule.span ℝ
      (Set.range fun μ : Fin κ ↦ WithLp.toLp 2 (fun i ↦ velJacobian g q v t μ i))
  have hS : Sᗮ = cetaevEuclideanSubspace g q v t := by
    ext w; rw [Submodule.mem_orthogonal]
    change (∀ u ∈ S, inner ℝ u w = 0) ↔ WithLp.ofLp w ∈ cetaevSubspace g q v t
    rw [mem_cetaevSubspace_iff_dotProduct]
    constructor
    · intro hw μ
      have h1 := hw _ (Submodule.subset_span ⟨μ, rfl⟩)
      exact (inner_toLp_eq_sum (fun i ↦ velJacobian g q v t μ i) (WithLp.ofLp w)).symm.trans h1
    · intro hw u hu
      rw [Submodule.mem_span_range_iff_exists_fun] at hu; obtain ⟨c, rfl⟩ := hu
      rw [sum_inner]
      refine Finset.sum_eq_zero fun μ _ ↦ ?_
      rw [inner_smul_left, conj_trivial,
        inner_toLp_eq_sum (fun i ↦ velJacobian g q v t μ i) (WithLp.ofLp w)]
      have h1 := hw μ
      simp only [dotProduct, velJacobian_apply] at h1 ⊢
      rw [h1, mul_zero]
  rw [← hS, Submodule.orthogonal_orthogonal]

/-- Orthogonal complement characterization of Lagrange multipliers for a constraint row:
$\mathcal{D} g_\nu$ annihilates every Četaev virtual displacement $\delta q$ if and only if
$\mathcal{D}_i g_\nu = \sum_\mu \varrho_\mu \partial_{v_i} g_\mu$ for some multipliers
$\varrho : \mathrm{Fin}\,\kappa \to \mathbb{R}$. -/
theorem forall_cetaev_sum_lagrangianDeriv_eq_zero_iff_exists_multipliers
    (g : Fin κ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ) (q : ℝ → Fin n → ℝ) (t : ℝ) (ν : Fin κ) :
    (∀ dq : Fin n → ℝ,
      (∀ μ : Fin κ, ∑ i : Fin n, velPartial i (g μ) (q t) (deriv q t) t * dq i = 0) →
        ∑ i : Fin n, lagrangianDeriv i (g ν) q t * dq i = 0) ↔
    ∃ ϱ : Fin κ → ℝ, ∀ i : Fin n, lagrangianDeriv i (g ν) q t =
      ∑ μ : Fin κ, ϱ μ * velPartial i (g μ) (q t) (deriv q t) t := by
  let d : Fin n → ℝ := fun i ↦ lagrangianDeriv i (g ν) q t
  have hin : ∀ x : Fin n → ℝ,
      inner ℝ (WithLp.toLp 2 x) (WithLp.toLp 2 d) = ∑ i : Fin n, d i * x i := fun x ↦ by
    rw [inner_toLp_eq_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have h1 : (∀ dq : Fin n → ℝ,
      (∀ μ : Fin κ, ∑ i : Fin n, velPartial i (g μ) (q t) (deriv q t) t * dq i = 0) →
        ∑ i : Fin n, d i * dq i = 0) ↔
      WithLp.toLp 2 d ∈ (cetaevEuclideanSubspace g (q t) (deriv q t) t)ᗮ := by
    rw [Submodule.mem_orthogonal]
    constructor
    · intro h w hw
      have hw' : WithLp.ofLp w ∈ cetaevSubspace g (q t) (deriv q t) t := hw
      rw [mem_cetaevSubspace_iff_dotProduct] at hw'
      simpa [hin (WithLp.ofLp w)] using h (WithLp.ofLp w) hw'
    · intro h dq hdq
      have hmem : WithLp.toLp 2 dq ∈ cetaevEuclideanSubspace g (q t) (deriv q t) t := by
        change WithLp.ofLp (WithLp.toLp 2 dq) ∈ cetaevSubspace g (q t) (deriv q t) t
        rw [mem_cetaevSubspace_iff_dotProduct]; exact hdq
      simpa [hin dq] using h _ hmem
  rw [h1, orthogonal_cetaevEuclideanSubspace_eq_span, Submodule.mem_span_range_iff_exists_fun]
  refine exists_congr fun ϱ ↦ ?_
  let e := WithLp.linearEquiv 2 ℝ (Fin n → ℝ)
  rw [← e.injective.eq_iff, map_sum, funext_iff]
  simp only [e, WithLp.linearEquiv_apply, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    velJacobian_apply, eq_comm]; rfl

/-- Uniqueness of Lagrange multipliers under `IsRegularConstraint`. -/
theorem multipliers_unique_of_isRegularConstraint
    {g : Fin κ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ} {q : ℝ → Fin n → ℝ} {t : ℝ}
    (hreg : IsRegularConstraint g (q t) (deriv q t) t)
    {d : Fin n → ℝ} {ϱ₁ ϱ₂ : Fin κ → ℝ}
    (h₁ : ∀ i : Fin n, d i = ∑ μ : Fin κ, ϱ₁ μ * velPartial i (g μ) (q t) (deriv q t) t)
    (h₂ : ∀ i : Fin n, d i = ∑ μ : Fin κ, ϱ₂ μ * velPartial i (g μ) (q t) (deriv q t) t) :
    ϱ₁ = ϱ₂ := by
  refine velJacobian_vecMul_injective hreg (funext fun i ↦ ?_)
  simp only [Matrix.vecMul, dotProduct, velJacobian_apply, ← h₁ i, ← h₂ i]

/-- Existence and uniqueness of Lagrange multipliers under `IsRegularConstraint`. -/
theorem existsUnique_multipliers_of_isRegularConstraint
    {g : Fin κ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ} {q : ℝ → Fin n → ℝ} {t : ℝ} (ν : Fin κ)
    (hreg : IsRegularConstraint g (q t) (deriv q t) t)
    (hperp : ∀ dq : Fin n → ℝ,
      (∀ μ : Fin κ, ∑ i : Fin n, velPartial i (g μ) (q t) (deriv q t) t * dq i = 0) →
        ∑ i : Fin n, lagrangianDeriv i (g ν) q t * dq i = 0) :
    ∃! ϱ : Fin κ → ℝ, ∀ i : Fin n, lagrangianDeriv i (g ν) q t =
      ∑ μ : Fin κ, ϱ μ * velPartial i (g μ) (q t) (deriv q t) t := by
  obtain ⟨ϱ, hϱ⟩ :=
    (forall_cetaev_sum_lagrangianDeriv_eq_zero_iff_exists_multipliers g q t ν).mp hperp
  exact ⟨ϱ, hϱ, fun ϱ' hϱ' ↦ multipliers_unique_of_isRegularConstraint hreg hϱ' hϱ⟩

end ConstraintGeometry

/-! ### Non-vacuity and non-commutation witnesses on the Heisenberg constraint -/

section Witnesses

private def heisenbergConstraint : Fin 1 → (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ → ℝ :=
  fun _ q v _ ↦ v 2 - q 0 * v 1

private lemma contDiff_heisenbergConstraint :
    ContDiff ℝ 2 (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) × ℝ ↦
      heisenbergConstraint 0 p.1 p.2.1 p.2.2) :=
  ((contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 2).comp (contDiff_fst.comp contDiff_snd)).sub
    (((contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 0).comp contDiff_fst).mul
      ((contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 1).comp (contDiff_fst.comp contDiff_snd)))

private lemma velPartial_heisenbergConstraint (i : Fin 3) (q v : Fin 3 → ℝ) (t : ℝ) :
    velPartial i (heisenbergConstraint 0) q v t =
      if i = 1 then -q 0 else if i = 2 then 1 else 0 := by
  rw [velPartial_apply]
  change partialDeriv i (fun v' : Fin 3 → ℝ ↦ v' 2 - q 0 * v' 1) v = _
  rw [partialDeriv_sub i (differentiableAt_pi.mp differentiableAt_id 2)
    ((differentiableAt_pi.mp differentiableAt_id 1).const_mul (q 0)), partialDeriv_const_mul]
  fin_cases i
  · change partialDeriv 0 _ v - q 0 * partialDeriv 0 _ v = _
    rw [partialDeriv_coord_of_ne (by decide), partialDeriv_coord_of_ne (by decide)]; norm_num
  · change partialDeriv 1 _ v - q 0 * partialDeriv 1 _ v = _
    rw [partialDeriv_coord_of_ne (by decide), partialDeriv_coord_self]; norm_num
  · change partialDeriv 2 _ v - q 0 * partialDeriv 2 _ v = _
    rw [partialDeriv_coord_self, partialDeriv_coord_of_ne (by decide)]; norm_num

private lemma posPartial_heisenbergConstraint (i : Fin 3) (q v : Fin 3 → ℝ) (t : ℝ) :
    posPartial i (heisenbergConstraint 0) q v t = if i = 0 then -v 1 else 0 := by
  rw [posPartial_apply]
  have hfun : (fun q' : Fin 3 → ℝ ↦ v 2 - q' 0 * v 1) = fun q' ↦ v 2 - v 1 * q' 0 :=
    funext fun q' ↦ by ring
  change partialDeriv i (fun q' : Fin 3 → ℝ ↦ v 2 - q' 0 * v 1) q = _
  rw [hfun, partialDeriv_sub i (differentiableAt_const (v 2))
    ((differentiableAt_pi.mp differentiableAt_id 0).const_mul (v 1)),
    partialDeriv_const, zero_sub, partialDeriv_const_mul]
  fin_cases i
  · change -(v 1 * partialDeriv 0 _ q) = _; rw [partialDeriv_coord_self]; norm_num
  · change -(v 1 * partialDeriv 1 _ q) = _; rw [partialDeriv_coord_of_ne (by decide)]; norm_num
  · change -(v 1 * partialDeriv 2 _ q) = _; rw [partialDeriv_coord_of_ne (by decide)]; norm_num

/-- Non-vacuity witness: the Heisenberg nonholonomic constraint
$g(q, \dot{q}) = \dot{q}_2 - q_0 \dot{q}_1$ is regular everywhere with a $2$-dimensional Četaev
subspace and nonempty consistent velocity variation affine subspace, and exhibits genuine
non-commutation `disjoint_consistentVelAffine_of_lagrangianDerivMatrix_mulVec_ne_zero`. -/
private theorem exists_nonholonomic_noncommutation_witness :
    ∃ (g : Fin 1 → (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ → ℝ)
      (q dq : ℝ → Fin 3 → ℝ) (t : ℝ),
      IsRegularConstraint g (q t) (deriv q t) t ∧
      Module.finrank ℝ (cetaevSubspace g (q t) (deriv q t) t) = 2 ∧
      (consistentVelAffine g (q t) (deriv q t) t (dq t) : Set (Fin 3 → ℝ)).Nonempty ∧
      Disjoint (consistentVelAffine g (q t) (deriv q t) t (dq t) : Set (Fin 3 → ℝ))
        {deriv dq t} := by
  let q : ℝ → Fin 3 → ℝ := fun s ↦ ![s, s, s ^ 2 / 2]
  let dq : ℝ → Fin 3 → ℝ := fun _ ↦ ![1, 0, 0]
  have hq_all : ∀ s : ℝ, DifferentiableAt ℝ q s := fun s ↦ differentiableAt_pi.mpr fun i ↦ by
    fin_cases i
    · exact differentiableAt_id
    · exact differentiableAt_id
    · exact (differentiableAt_id.pow 2).div_const 2
  have hdq_q : DifferentiableAt ℝ (deriv q) 0 := by
    have hq_eq : deriv q = fun s : ℝ ↦ ![1, 1, s] := funext fun s ↦ by
      ext i; rw [← deriv_pi_apply (hq_all s) i]; fin_cases i <;> simp [q]
    rw [hq_eq]; exact differentiableAt_pi.mpr fun i ↦ by fin_cases i <;> simp
  have hdq : DifferentiableAt ℝ dq 0 := differentiableAt_const _
  have hreg : IsRegularConstraint heisenbergConstraint (q 0) (deriv q 0) 0 := by
    rw [isRegularConstraint_iff]
    refine le_antisymm
      (velJacobian heisenbergConstraint (q 0) (deriv q 0) 0).rank_le_card_height ?_
    let G : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of ![![0], ![0], ![1]]
    have hmul : velJacobian heisenbergConstraint (q 0) (deriv q 0) 0 * G = 1 := by
      ext ν μ; obtain rfl := Subsingleton.elim ν 0; obtain rfl := Subsingleton.elim μ 0
      rw [Matrix.mul_apply, Fin.sum_univ_three, velJacobian_apply, velJacobian_apply,
        velJacobian_apply, velPartial_heisenbergConstraint, velPartial_heisenbergConstraint,
        velPartial_heisenbergConstraint, Matrix.one_apply_eq]; norm_num [G]
    calc 1 = Fintype.card (Fin 1) := (Fintype.card_fin 1).symm
      _ = (1 : Matrix (Fin 1) (Fin 1) ℝ).rank := Matrix.rank_one.symm
      _ = (velJacobian heisenbergConstraint (q 0) (deriv q 0) 0 * G).rank := by rw [hmul]
      _ ≤ (velJacobian heisenbergConstraint (q 0) (deriv q 0) 0).rank :=
          Matrix.rank_mul_le_left _ _
  have hcet : ∀ᶠ s in 𝓝 (0 : ℝ), SatisfiesCetaev heisenbergConstraint q dq s :=
    Filter.Eventually.of_forall fun s ν ↦ by
      obtain rfl := Subsingleton.elim ν 0
      rw [cetaevVar_apply, Fin.sum_univ_three, velPartial_heisenbergConstraint,
        velPartial_heisenbergConstraint, velPartial_heisenbergConstraint]; norm_num [dq]
  have hD : (lagrangianDerivMatrix heisenbergConstraint q 0).mulVec (dq 0) ≠ 0 := by
    intro hzero; have h0 := congrFun hzero 0
    have hvel0 : (fun s ↦ velPartial 0 (heisenbergConstraint 0) (q s) (deriv q s) s) =
        fun _ ↦ (0 : ℝ) := funext fun s ↦ by rw [velPartial_heisenbergConstraint]; norm_num
    have hdq0_val : deriv q 0 1 = 1 := by rw [← deriv_pi_apply (hq_all 0) 1]; simp [q]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, dq, lagrangianDerivMatrix_apply,
      lagrangianDeriv_apply, hvel0, deriv_const, posPartial_heisenbergConstraint, hdq0_val,
      Pi.zero_apply] at h0
    norm_num at h0
  refine ⟨heisenbergConstraint, q, dq, 0, hreg, finrank_cetaevSubspace_eq (by decide) hreg,
    consistentVelAffine_nonempty hreg (dq 0),
    disjoint_consistentVelAffine_of_lagrangianDerivMatrix_mulVec_ne_zero
      (fun ν ↦ by fin_cases ν; exact contDiff_heisenbergConstraint.contDiffAt)
      (hq_all 0) hdq_q hdq hcet hD⟩

end Witnesses

end PaperLib.Dynamics
