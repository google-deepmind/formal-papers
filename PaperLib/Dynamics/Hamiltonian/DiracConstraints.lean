/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Hamiltonian.DegenerateLagrangian
public import TauCeti.Geometry.Symplectic.Hamiltonian.Standard

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.WithLp

/-!
# Canonical Poisson Bracket and Dirac--Bergmann Constraint Consistency

In PaperLib under standard Lean axioms, this module develops the canonical cotangent Poisson
bracket on $(q, p) \in \mathbb{R}^m \times \mathbb{R}^m$ (including antisymmetry, the Leibniz and
Jacobi identities, and exact agreement with `TauCeti.stdSymplecticForm.poissonBracket`), weak
equality on constraint surfaces, the Dirac total Hamiltonian, and the Dirac--Bergmann consistency
dichotomy between second-class multiplier determination and first-class secondary constraints.

## Main definitions

- `Dynamics.phasePoissonBracket`: the canonical Poisson bracket $\{F, G\}(q, p)$ on
  `(Fin m → ℝ) × (Fin m → ℝ)`.
- `Dynamics.WeakEqOn`: Dirac weak equality $F \approx_C G$ on a constraint subset `C`.
- `Dynamics.constraintSurface`: the primary constraint surface
  $\{z \mid \forall s,\, \psi_s(z) = 0\}$.
- `Dynamics.diracTotalHamiltonian`: the Dirac total Hamiltonian
  $H_T(z) = H(z) + \sum_{s=1}^k \mu_s(z)\,\psi_s(z)$.
- `Dynamics.diracBracketMatrix`: the Dirac constraint bracket matrix
  $D_{rs}(z) = \{\psi_r, \psi_s\}(z)$.
- `Dynamics.secondClassConstraintPair`, `Dynamics.firstClassMomentumConstraint`: benchmark
  second-class and first-class constraint families.

## Main results

- **Canonical Poisson bracket & symplectic bridge**: `Dynamics.phasePoissonBracket_swap`,
  `Dynamics.phasePoissonBracket_self`, `Dynamics.phasePoissonBracket_mul_left`,
  `Dynamics.phasePoissonBracket_mul_right`, `Dynamics.phasePoissonBracket_coordPos_coordVel`,
  `Dynamics.phasePoissonBracket_jacobi`,
  `Dynamics.phasePoissonBracket_eq_stdSymplecticForm_poissonBracket`.
- **Weak equality & Dirac--Bergmann consistency**:
  `Dynamics.phasePoissonBracket_mul_of_weakEqOn_zero`,
  `Dynamics.coordPosPartial_diracTotalHamiltonian_on_constraintSurface`,
  `Dynamics.coordVelPartial_diracTotalHamiltonian_on_constraintSurface`,
  `Dynamics.phasePoissonBracket_diracTotalHamiltonian_on_constraintSurface`,
  `Dynamics.existsUnique_multipliers_of_det_diracBracketMatrix_ne_zero`,
  `Dynamics.secondaryConstraint_of_vecMul_diracBracketMatrix_eq_zero`,
  `Dynamics.exists_multipliers_of_orth_ker`, `Dynamics.hamilton_eqs_diracTotalHamiltonian`,
  `Dynamics.exists_multipliers_hamilton_eqs_on_constraintSurface`,
  `Dynamics.deriv_comp_eq_phasePoissonBracket_diracTotalHamiltonian`.
- **Benchmark evaluations**: `Dynamics.det_diracBracketMatrix_secondClassConstraintPair_ne_zero`,
  `Dynamics.diracBracketMatrix_firstClassMomentumConstraint_eq_zero`.

## References

* P. A. M. Dirac, *Generalized Hamiltonian Dynamics* (1950), Canadian Journal of Mathematics 2,
  129-148, Sections 1-3, doi:10.4153/cjm-1950-012-1.
* J. L. Anderson and P. G. Bergmann, *Constraints in Covariant Field Theories* (1951), Physical
  Review 83, 1018-1025, Section II, doi:10.1103/physrev.83.1018.
* V. I. Arnold, *Mathematical Methods of Classical Mechanics* (1989), Graduate Texts in Mathematics
  60, Sections 15, 40, doi:10.1007/978-1-4757-2063-1, ISBN 978-0-387-96890-2.
* M. Henneaux and C. Teitelboim, *Quantization of Gauge Systems* (1992), Princeton University Press,
  Princeton, NJ, Chapter 1, ISBN 978-0-691-03769-1.
* P. A. M. Dirac, *Lectures on Quantum Mechanics* (2001), Dover Publications, Mineola, NY, Lecture
  1, ISBN 978-0-486-41713-4.
* Eleonora Svanberg, *Theories with higher-order time derivatives and the Ostrogradsky ghost*,
  arXiv:2211.14319 (2022) (source licensed under CC BY 4.0).

## Tags

Poisson bracket, Dirac--Bergmann constraints, total Hamiltonian, constrained mechanics, symplectic
-/

public section

namespace Dynamics

open Filter Topology
open scoped InnerProductSpace Matrix

/-! ### Canonical Poisson bracket on `(Fin m → ℝ) × (Fin m → ℝ)` and symplectic bridge -/

section PhasePoissonBracket

variable {m : ℕ}

/-- The canonical Poisson bracket
$\{F, G\}(q, p) = \sum_{i=1}^m (\partial_{q_i} F\,\partial_{p_i} G -
\partial_{p_i} F\,\partial_{q_i} G)$ on `(Fin m → ℝ) × (Fin m → ℝ)`. -/
@[expose] noncomputable def phasePoissonBracket (F G : (Fin m → ℝ) × (Fin m → ℝ) → ℝ)
    (z : (Fin m → ℝ) × (Fin m → ℝ)) : ℝ :=
  ∑ i : Fin m, (coordPosPartial i F z * coordVelPartial i G z -
    coordVelPartial i F z * coordPosPartial i G z)

/-- Unfolding definition of `Dynamics.phasePoissonBracket`. -/
theorem phasePoissonBracket_def (F G : (Fin m → ℝ) × (Fin m → ℝ) → ℝ)
    (z : (Fin m → ℝ) × (Fin m → ℝ)) : phasePoissonBracket F G z =
      ∑ i : Fin m, (coordPosPartial i F z * coordVelPartial i G z -
        coordVelPartial i F z * coordPosPartial i G z) := rfl

/-- Antisymmetry of `Dynamics.phasePoissonBracket`: `{F, G} = -{G, F}`. -/
theorem phasePoissonBracket_swap (F G : (Fin m → ℝ) × (Fin m → ℝ) → ℝ)
    (z : (Fin m → ℝ) × (Fin m → ℝ)) :
    phasePoissonBracket F G z = -phasePoissonBracket G F z := by
  simp only [phasePoissonBracket_def, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Alternating property of `Dynamics.phasePoissonBracket`: `{F, F} = 0`. -/
@[simp]
theorem phasePoissonBracket_self (F : (Fin m → ℝ) × (Fin m → ℝ) → ℝ)
    (z : (Fin m → ℝ) × (Fin m → ℝ)) : phasePoissonBracket F F z = 0 := by
  rw [phasePoissonBracket_def]; exact Finset.sum_eq_zero fun _ _ ↦ by ring

/-- Constants Poisson-commute on the left with every observable. -/
@[simp]
theorem phasePoissonBracket_const_left (c : ℝ) (G : (Fin m → ℝ) × (Fin m → ℝ) → ℝ)
    (z : (Fin m → ℝ) × (Fin m → ℝ)) :
    phasePoissonBracket (fun _ ↦ c) G z = 0 := by simp [phasePoissonBracket_def]

/-- Constants Poisson-commute on the right with every observable. -/
@[simp]
theorem phasePoissonBracket_const_right (F : (Fin m → ℝ) × (Fin m → ℝ) → ℝ) (c : ℝ)
    (z : (Fin m → ℝ) × (Fin m → ℝ)) :
    phasePoissonBracket F (fun _ ↦ c) z = 0 := by simp [phasePoissonBracket_def]

/-- Scalar multiplication in the first argument pulls out of `Dynamics.phasePoissonBracket`. -/
@[simp]
theorem phasePoissonBracket_const_mul_left (c : ℝ) (F G : (Fin m → ℝ) × (Fin m → ℝ) → ℝ)
    (z : (Fin m → ℝ) × (Fin m → ℝ)) :
    phasePoissonBracket (fun w ↦ c * F w) G z = c * phasePoissonBracket F G z := by
  simp only [phasePoissonBracket_def, coordPosPartial_const_mul, coordVelPartial_const_mul,
    Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Scalar multiplication in the second argument pulls out of `Dynamics.phasePoissonBracket`. -/
@[simp]
theorem phasePoissonBracket_const_mul_right (F : (Fin m → ℝ) × (Fin m → ℝ) → ℝ) (c : ℝ)
    (G : (Fin m → ℝ) × (Fin m → ℝ) → ℝ) (z : (Fin m → ℝ) × (Fin m → ℝ)) :
    phasePoissonBracket F (fun w ↦ c * G w) z = c * phasePoissonBracket F G z := by
  rw [phasePoissonBracket_swap, phasePoissonBracket_const_mul_left,
    phasePoissonBracket_swap G F z]; ring

/-- Negation in the first argument pulls out of `Dynamics.phasePoissonBracket`. -/
@[simp]
theorem phasePoissonBracket_neg_left (F G : (Fin m → ℝ) × (Fin m → ℝ) → ℝ)
    (z : (Fin m → ℝ) × (Fin m → ℝ)) :
    phasePoissonBracket (fun w ↦ -F w) G z = -phasePoissonBracket F G z := by
  simpa using phasePoissonBracket_const_mul_left (-1) F G z

/-- Negation in the second argument pulls out of `Dynamics.phasePoissonBracket`. -/
@[simp]
theorem phasePoissonBracket_neg_right (F G : (Fin m → ℝ) × (Fin m → ℝ) → ℝ)
    (z : (Fin m → ℝ) × (Fin m → ℝ)) :
    phasePoissonBracket F (fun w ↦ -G w) z = -phasePoissonBracket F G z := by
  simpa using phasePoissonBracket_const_mul_right F (-1) G z

/-- Left additivity of `Dynamics.phasePoissonBracket` for differentiable observables at `z`. -/
theorem phasePoissonBracket_add_left {F₁ F₂ G : (Fin m → ℝ) × (Fin m → ℝ) → ℝ}
    {z : (Fin m → ℝ) × (Fin m → ℝ)}
    (hF₁ : DifferentiableAt ℝ F₁ z) (hF₂ : DifferentiableAt ℝ F₂ z) :
    phasePoissonBracket (fun w ↦ F₁ w + F₂ w) G z =
      phasePoissonBracket F₁ G z + phasePoissonBracket F₂ G z := by
  simp only [phasePoissonBracket_def, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [coordPosPartial_add i hF₁ hF₂, coordVelPartial_add i hF₁ hF₂]; ring

/-- Right additivity of `Dynamics.phasePoissonBracket` for differentiable observables at `z`. -/
theorem phasePoissonBracket_add_right (F : (Fin m → ℝ) × (Fin m → ℝ) → ℝ)
    {G₁ G₂ : (Fin m → ℝ) × (Fin m → ℝ) → ℝ} {z : (Fin m → ℝ) × (Fin m → ℝ)}
    (hG₁ : DifferentiableAt ℝ G₁ z) (hG₂ : DifferentiableAt ℝ G₂ z) :
    phasePoissonBracket F (fun w ↦ G₁ w + G₂ w) z =
      phasePoissonBracket F G₁ z + phasePoissonBracket F G₂ z := by
  rw [phasePoissonBracket_swap, phasePoissonBracket_add_left hG₁ hG₂,
    phasePoissonBracket_swap G₁ F z, phasePoissonBracket_swap G₂ F z]; ring

/-- Left subtraction rule for `Dynamics.phasePoissonBracket` for differentiable observables at
`z`. -/
theorem phasePoissonBracket_sub_left {F₁ F₂ G : (Fin m → ℝ) × (Fin m → ℝ) → ℝ}
    {z : (Fin m → ℝ) × (Fin m → ℝ)}
    (hF₁ : DifferentiableAt ℝ F₁ z) (hF₂ : DifferentiableAt ℝ F₂ z) :
    phasePoissonBracket (fun w ↦ F₁ w - F₂ w) G z =
      phasePoissonBracket F₁ G z - phasePoissonBracket F₂ G z := by
  simpa [sub_eq_add_neg] using phasePoissonBracket_add_left hF₁ hF₂.fun_neg

/-- Right subtraction rule for `Dynamics.phasePoissonBracket` for differentiable observables at
`z`. -/
theorem phasePoissonBracket_sub_right (F : (Fin m → ℝ) × (Fin m → ℝ) → ℝ)
    {G₁ G₂ : (Fin m → ℝ) × (Fin m → ℝ) → ℝ} {z : (Fin m → ℝ) × (Fin m → ℝ)}
    (hG₁ : DifferentiableAt ℝ G₁ z) (hG₂ : DifferentiableAt ℝ G₂ z) :
    phasePoissonBracket F (fun w ↦ G₁ w - G₂ w) z =
      phasePoissonBracket F G₁ z - phasePoissonBracket F G₂ z := by
  simpa [sub_eq_add_neg] using phasePoissonBracket_add_right F hG₁ hG₂.fun_neg

/-- Finite-sum linearity of `Dynamics.phasePoissonBracket` in the first argument. -/
theorem phasePoissonBracket_finset_sum_left {ι : Type*} (s : Finset ι)
    {F : ι → (Fin m → ℝ) × (Fin m → ℝ) → ℝ} (G : (Fin m → ℝ) × (Fin m → ℝ) → ℝ)
    {z : (Fin m → ℝ) × (Fin m → ℝ)} (hF : ∀ k ∈ s, DifferentiableAt ℝ (F k) z) :
    phasePoissonBracket (fun w ↦ ∑ k ∈ s, F k w) G z = ∑ k ∈ s, phasePoissonBracket (F k) G z := by
  simp only [phasePoissonBracket_def]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [coordPosPartial_finset_sum s i hF, coordVelPartial_finset_sum s i hF,
    Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]

/-- Finite-sum linearity of `Dynamics.phasePoissonBracket` in the second argument. -/
theorem phasePoissonBracket_finset_sum_right {ι : Type*} (s : Finset ι)
    (F : (Fin m → ℝ) × (Fin m → ℝ) → ℝ) {G : ι → (Fin m → ℝ) × (Fin m → ℝ) → ℝ}
    {z : (Fin m → ℝ) × (Fin m → ℝ)} (hG : ∀ k ∈ s, DifferentiableAt ℝ (G k) z) :
    phasePoissonBracket F (fun w ↦ ∑ k ∈ s, G k w) z = ∑ k ∈ s, phasePoissonBracket F (G k) z := by
  rw [phasePoissonBracket_swap, phasePoissonBracket_finset_sum_left s F hG,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ (phasePoissonBracket_swap F (G k) z).symm

/-- Left Leibniz rule for `Dynamics.phasePoissonBracket`: `{F₁ F₂, G} = {F₁, G} F₂ + F₁ {F₂, G}`. -/
theorem phasePoissonBracket_mul_left {F₁ F₂ G : (Fin m → ℝ) × (Fin m → ℝ) → ℝ}
    {z : (Fin m → ℝ) × (Fin m → ℝ)}
    (hF₁ : DifferentiableAt ℝ F₁ z) (hF₂ : DifferentiableAt ℝ F₂ z) :
    phasePoissonBracket (fun w ↦ F₁ w * F₂ w) G z =
      phasePoissonBracket F₁ G z * F₂ z + F₁ z * phasePoissonBracket F₂ G z := by
  simp only [phasePoissonBracket_def, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [coordPosPartial_mul i hF₁ hF₂, coordVelPartial_mul i hF₁ hF₂]; ring

/-- Right Leibniz rule for `Dynamics.phasePoissonBracket`:
`{F, G₁ G₂} = {F, G₁} G₂ + G₁ {F, G₂}`. -/
theorem phasePoissonBracket_mul_right (F : (Fin m → ℝ) × (Fin m → ℝ) → ℝ)
    {G₁ G₂ : (Fin m → ℝ) × (Fin m → ℝ) → ℝ} {z : (Fin m → ℝ) × (Fin m → ℝ)}
    (hG₁ : DifferentiableAt ℝ G₁ z) (hG₂ : DifferentiableAt ℝ G₂ z) :
    phasePoissonBracket F (fun w ↦ G₁ w * G₂ w) z =
      phasePoissonBracket F G₁ z * G₂ z + G₁ z * phasePoissonBracket F G₂ z := by
  rw [phasePoissonBracket_swap, phasePoissonBracket_mul_left hG₁ hG₂,
    phasePoissonBracket_swap G₁ F z, phasePoissonBracket_swap G₂ F z]; ring

/-- Canonical coordinate bracket `{q_i, q_j} = 0`. -/
@[simp]
theorem phasePoissonBracket_coordPos_coordPos (i j : Fin m) (z : (Fin m → ℝ) × (Fin m → ℝ)) :
    phasePoissonBracket (fun w ↦ w.1 i) (fun w ↦ w.1 j) z = 0 := by simp [phasePoissonBracket_def]

/-- Canonical coordinate bracket `{p_i, p_j} = 0`. -/
@[simp]
theorem phasePoissonBracket_coordVel_coordVel (i j : Fin m) (z : (Fin m → ℝ) × (Fin m → ℝ)) :
    phasePoissonBracket (fun w ↦ w.2 i) (fun w ↦ w.2 j) z = 0 := by simp [phasePoissonBracket_def]

/-- Canonical coordinate bracket `{q_i, p_j} = \delta_{ij}`. -/
@[simp]
theorem phasePoissonBracket_coordPos_coordVel (i j : Fin m) (z : (Fin m → ℝ) × (Fin m → ℝ)) :
    phasePoissonBracket (fun w ↦ w.1 i) (fun w ↦ w.2 j) z = if i = j then 1 else 0 := by
  simp only [phasePoissonBracket_def, coordPosPartial_coordPos, coordVelPartial_coordVel,
    coordVelPartial_coordPos, coordPosPartial_coordVel, mul_zero, sub_zero]
  by_cases hij : i = j
  · subst hij; simp [Finset.sum_ite_eq']
  · simp only [hij, ↓reduceIte]
    exact Finset.sum_eq_zero fun k _ ↦ by by_cases hki : k = i <;> simp [hki, hij]

/-- Canonical coordinate bracket `{p_i, q_j} = -\delta_{ij}`. -/
@[simp]
theorem phasePoissonBracket_coordVel_coordPos (i j : Fin m) (z : (Fin m → ℝ) × (Fin m → ℝ)) :
    phasePoissonBracket (fun w ↦ w.2 i) (fun w ↦ w.1 j) z = if i = j then -1 else 0 := by
  rw [phasePoissonBracket_swap, phasePoissonBracket_coordPos_coordVel]
  by_cases hij : i = j <;> simp [hij, Ne.symm]

private lemma derivOp_phasePoissonBracket
    {z : (Fin m → ℝ) × (Fin m → ℝ)} (D : ((Fin m → ℝ) × (Fin m → ℝ) → ℝ) → ℝ)
    (hsum : ∀ F : Fin m → (Fin m → ℝ) × (Fin m → ℝ) → ℝ,
      (∀ j, DifferentiableAt ℝ (F j) z) → D (fun w ↦ ∑ j, F j w) = ∑ j, D (F j))
    (hsub : ∀ f g, DifferentiableAt ℝ f z → DifferentiableAt ℝ g z →
      D (fun w ↦ f w - g w) = D f - D g)
    (hmul : ∀ f g, DifferentiableAt ℝ f z → DifferentiableAt ℝ g z →
      D (fun w ↦ f w * g w) = D f * g z + f z * D g)
    {G H : (Fin m → ℝ) × (Fin m → ℝ) → ℝ} (hG : ContDiffAt ℝ 2 G z) (hH : ContDiffAt ℝ 2 H z) :
    D (phasePoissonBracket G H) =
      ∑ j : Fin m, (D (coordPosPartial j G) * coordVelPartial j H z +
        coordPosPartial j G z * D (coordVelPartial j H) -
        D (coordVelPartial j G) * coordPosPartial j H z -
        coordVelPartial j G z * D (coordPosPartial j H)) := by
  have hpG := differentiableAt_coordPosPartial hG
  have hvG := differentiableAt_coordVelPartial hG
  have hpH := differentiableAt_coordPosPartial hH
  have hvH := differentiableAt_coordVelPartial hH
  rw [show phasePoissonBracket G H = fun w ↦ ∑ j : Fin m,
        (coordPosPartial j G w * coordVelPartial j H w -
          coordVelPartial j G w * coordPosPartial j H w) from rfl,
    hsum _ fun j ↦ ((hpG j).fun_mul (hvH j)).fun_sub ((hvG j).fun_mul (hpH j))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hsub _ _ ((hpG j).fun_mul (hvH j)) ((hvG j).fun_mul (hpH j)),
    hmul _ _ (hpG j) (hvH j), hmul _ _ (hvG j) (hpH j)]; ring

private noncomputable def jacobiBilinearTerm (A B C : (Fin m → ℝ) × (Fin m → ℝ) → ℝ)
    (z : (Fin m → ℝ) × (Fin m → ℝ)) (i j : Fin m) : ℝ :=
  coordPosPartial i A z * coordVelPartial i (coordPosPartial j B) z * coordVelPartial j C z -
    coordPosPartial i A z * coordVelPartial i (coordVelPartial j B) z * coordPosPartial j C z -
    coordVelPartial i A z * coordPosPartial i (coordPosPartial j B) z * coordVelPartial j C z +
    coordVelPartial i A z * coordPosPartial i (coordVelPartial j B) z * coordPosPartial j C z

private lemma jacobiBilinearTerm_symm {A B C : (Fin m → ℝ) × (Fin m → ℝ) → ℝ}
    {z : (Fin m → ℝ) × (Fin m → ℝ)} (hB : ContDiffAt ℝ 2 B z) (i j : Fin m) :
    jacobiBilinearTerm A B C z i j = jacobiBilinearTerm C B A z j i := by
  dsimp only [jacobiBilinearTerm]
  rw [coordPosPartial_comm hB j i, coordVelPartial_comm hB j i,
    coordPosPartial_coordVel_comm hB j i, coordPosPartial_coordVel_comm hB i j]; ring

/-- The Jacobi identity for `Dynamics.phasePoissonBracket` on `C^2` observables at `z`:
`{F, {G, H}}(z) + {G, {H, F}}(z) + {H, {F, G}}(z) = 0`. -/
theorem phasePoissonBracket_jacobi {F G H : (Fin m → ℝ) × (Fin m → ℝ) → ℝ}
    {z : (Fin m → ℝ) × (Fin m → ℝ)}
    (hF : ContDiffAt ℝ 2 F z) (hG : ContDiffAt ℝ 2 G z) (hH : ContDiffAt ℝ 2 H z) :
    phasePoissonBracket F (phasePoissonBracket G H) z +
      phasePoissonBracket G (phasePoissonBracket H F) z +
      phasePoissonBracket H (phasePoissonBracket F G) z = 0 := by
  have hexp : ∀ A B C : (Fin m → ℝ) × (Fin m → ℝ) → ℝ, ContDiffAt ℝ 2 B z → ContDiffAt ℝ 2 C z →
      phasePoissonBracket A (phasePoissonBracket B C) z =
        (∑ i, ∑ j, jacobiBilinearTerm A B C z i j) - (∑ i, ∑ j, jacobiBilinearTerm A C B z i j) :=
    fun A B C hB hC ↦ by
      have hp := fun i ↦ derivOp_phasePoissonBracket (fun K ↦ coordPosPartial i K z)
        (fun _ h ↦ coordPosPartial_finset_sum Finset.univ i fun j _ ↦ h j)
        (fun _ _ ↦ coordPosPartial_sub i) (fun _ _ ↦ coordPosPartial_mul i) hB hC
      have hv := fun i ↦ derivOp_phasePoissonBracket (fun K ↦ coordVelPartial i K z)
        (fun _ h ↦ coordVelPartial_finset_sum Finset.univ i fun j _ ↦ h j)
        (fun _ _ ↦ coordVelPartial_sub i) (fun _ _ ↦ coordVelPartial_mul i) hB hC
      simp only [phasePoissonBracket_def, hp, hv, jacobiBilinearTerm, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hcancel : ∀ A B C : (Fin m → ℝ) × (Fin m → ℝ) → ℝ, ContDiffAt ℝ 2 B z →
      (∑ i, ∑ j, jacobiBilinearTerm A B C z i j) - (∑ i, ∑ j, jacobiBilinearTerm C B A z i j) =
        0 := fun A B C hB ↦ by
    rw [Finset.sum_comm (f := fun i j ↦ jacobiBilinearTerm C B A z i j), ← Finset.sum_sub_distrib]
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_eq_zero fun j _ ↦ sub_eq_zero.mpr (jacobiBilinearTerm_symm hB i j)
  rw [hexp F G H hG hH, hexp G H F hH hF, hexp H F G hF hG]
  have h1 := hcancel F G H hG; have h2 := hcancel G H F hH; have h3 := hcancel H F G hF
  linarith

/-- Bridge between `Dynamics.phasePoissonBracket` on `(Fin m → ℝ) × (Fin m → ℝ)` and
`(TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin m))).poissonBracket`. -/
theorem phasePoissonBracket_eq_stdSymplecticForm_poissonBracket
    {F G : (Fin m → ℝ) × (Fin m → ℝ) → ℝ} {z : (Fin m → ℝ) × (Fin m → ℝ)}
    (hF : DifferentiableAt ℝ F z) (hG : DifferentiableAt ℝ G z) :
    phasePoissonBracket F G z =
      (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin m))).poissonBracket
        (fun w ↦ F (WithLp.ofLp w.1, WithLp.ofLp w.2))
        (fun w ↦ G (WithLp.ofLp w.1, WithLp.ofLp w.2))
        (WithLp.toLp 2 z.1, WithLp.toLp 2 z.2) := by
  let w₀ : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) :=
    (WithLp.toLp 2 z.1, WithLp.toLp 2 z.2)
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ)
  let p₁ := e.toContinuousLinearMap.comp
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m)))
  let p₂ := e.toContinuousLinearMap.comp
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m)))
  have h1 := (PiLp.hasFDerivAt_ofLp (p := 2) w₀.1).comp w₀ (hasFDerivAt_fst (𝕜 := ℝ))
  have h2 := (PiLp.hasFDerivAt_ofLp (p := 2) w₀.2).comp w₀ (hasFDerivAt_snd (𝕜 := ℝ))
  have hlift : ∀ K : (Fin m → ℝ) × (Fin m → ℝ) → ℝ, DifferentiableAt ℝ K z →
      HasFDerivAt (fun w : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦
          K (WithLp.ofLp w.1, WithLp.ofLp w.2))
        ((innerSL ℝ (WithLp.toLp 2 (fun i ↦ coordPosPartial i K z))).coprod
          (innerSL ℝ (WithLp.toLp 2 (fun i ↦ coordVelPartial i K z)))) w₀ := fun K hK ↦ by
    suffices heq : (innerSL ℝ (WithLp.toLp 2 (fun i ↦ coordPosPartial i K z))).coprod
        (innerSL ℝ (WithLp.toLp 2 (fun i ↦ coordVelPartial i K z))) =
        (fderiv ℝ K z).comp (p₁.prod p₂) by rw [heq]; exact hK.hasFDerivAt.comp w₀ (h1.prodMk h2)
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp only [ContinuousLinearMap.coprod_apply, innerSL_apply_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, p₁, p₂,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearEquiv.coe_coe,
      e, PiLp.coe_continuousLinearEquiv]
    rw [← WithLp.toLp_ofLp 2 v.1, ← WithLp.toLp_ofLp 2 v.2,
      EuclideanSpace.inner_toLp_toLp, EuclideanSpace.inner_toLp_toLp]
    simp only [star_trivial, dotProduct]; simp_rw [mul_comm]
    exact (fderiv_apply_eq_sum_coordPartials hK (WithLp.ofLp v.1, WithLp.ofLp v.2)).symm
  rw [TauCeti.stdSymplecticForm_poissonBracket (hlift F hF) (hlift G hG)]
  simp only [EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct, phasePoissonBracket_def,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

end PhasePoissonBracket

/-! ### Weak equality, constraint surfaces, and Dirac–Bergmann consistency -/

section DiracConsistency

variable {m k : ℕ}

/-- Dirac weak equality `F ≈ G` on a constraint subset `C ⊆ (Fin m → ℝ) × (Fin m → ℝ)`. -/
@[expose] def WeakEqOn (C : Set ((Fin m → ℝ) × (Fin m → ℝ)))
    (F G : (Fin m → ℝ) × (Fin m → ℝ) → ℝ) : Prop := ∀ z ∈ C, F z = G z

/-- Unfolding definition of `Dynamics.WeakEqOn`. -/
theorem weakEqOn_def (C : Set ((Fin m → ℝ) × (Fin m → ℝ)))
    (F G : (Fin m → ℝ) × (Fin m → ℝ) → ℝ) : WeakEqOn C F G = ∀ z ∈ C, F z = G z := rfl

/-- Characterization of `Dynamics.WeakEqOn`. -/
@[simp, grind =]
theorem weakEqOn_iff {C : Set ((Fin m → ℝ) × (Fin m → ℝ))}
    {F G : (Fin m → ℝ) × (Fin m → ℝ) → ℝ} : WeakEqOn C F G ↔ ∀ z ∈ C, F z = G z := Iff.rfl

/-- The primary constraint surface $C = \{z \mid \forall s,\, \psi_s(z) = 0\}$ defined by a
family of constraint functions $\psi_1, \dots, \psi_k$. -/
@[expose] def constraintSurface (ψ : Fin k → (Fin m → ℝ) × (Fin m → ℝ) → ℝ) :
    Set ((Fin m → ℝ) × (Fin m → ℝ)) := {z | ∀ s : Fin k, ψ s z = 0}

/-- Unfolding definition of `Dynamics.constraintSurface`. -/
theorem constraintSurface_def (ψ : Fin k → (Fin m → ℝ) × (Fin m → ℝ) → ℝ) :
    constraintSurface ψ = {z | ∀ s : Fin k, ψ s z = 0} := rfl

/-- Membership characterization for `Dynamics.constraintSurface`. -/
@[simp, grind =]
theorem mem_constraintSurface {ψ : Fin k → (Fin m → ℝ) × (Fin m → ℝ) → ℝ}
    {z : (Fin m → ℝ) × (Fin m → ℝ)} : z ∈ constraintSurface ψ ↔ ∀ s : Fin k, ψ s z = 0 := Iff.rfl

/-- The Dirac total Hamiltonian $H_T(z) = H(z) + \sum_{s=1}^k \mu_s(z)\,\psi_s(z)$. -/
@[expose] def diracTotalHamiltonian (H : (Fin m → ℝ) × (Fin m → ℝ) → ℝ)
    (μ ψ : Fin k → (Fin m → ℝ) × (Fin m → ℝ) → ℝ) (z : (Fin m → ℝ) × (Fin m → ℝ)) : ℝ :=
  H z + ∑ s : Fin k, μ s z * ψ s z

/-- Unfolding definition of `Dynamics.diracTotalHamiltonian`. -/
theorem diracTotalHamiltonian_def (H : (Fin m → ℝ) × (Fin m → ℝ) → ℝ)
    (μ ψ : Fin k → (Fin m → ℝ) × (Fin m → ℝ) → ℝ) (z : (Fin m → ℝ) × (Fin m → ℝ)) :
    diracTotalHamiltonian H μ ψ z = H z + ∑ s : Fin k, μ s z * ψ s z := rfl

/-- Evaluation formula for `Dynamics.diracTotalHamiltonian`. -/
@[simp, grind =]
theorem diracTotalHamiltonian_apply (H : (Fin m → ℝ) × (Fin m → ℝ) → ℝ)
    (μ ψ : Fin k → (Fin m → ℝ) × (Fin m → ℝ) → ℝ) (z : (Fin m → ℝ) × (Fin m → ℝ)) :
    diracTotalHamiltonian H μ ψ z = H z + ∑ s : Fin k, μ s z * ψ s z := rfl

/-- The Dirac constraint bracket matrix $D_{rs}(z) = \{\psi_r, \psi_s\}(z)$. -/
@[expose] noncomputable def diracBracketMatrix (ψ : Fin k → (Fin m → ℝ) × (Fin m → ℝ) → ℝ)
    (z : (Fin m → ℝ) × (Fin m → ℝ)) : Matrix (Fin k) (Fin k) ℝ :=
  fun r s ↦ phasePoissonBracket (ψ r) (ψ s) z

/-- Unfolding definition of `Dynamics.diracBracketMatrix`. -/
theorem diracBracketMatrix_def (ψ : Fin k → (Fin m → ℝ) × (Fin m → ℝ) → ℝ)
    (z : (Fin m → ℝ) × (Fin m → ℝ)) :
    diracBracketMatrix ψ z = fun r s ↦ phasePoissonBracket (ψ r) (ψ s) z := rfl

/-- Entrywise evaluation formula for `Dynamics.diracBracketMatrix`. -/
@[simp, grind =]
theorem diracBracketMatrix_apply (ψ : Fin k → (Fin m → ℝ) × (Fin m → ℝ) → ℝ)
    (z : (Fin m → ℝ) × (Fin m → ℝ)) (r s : Fin k) :
    diracBracketMatrix ψ z r s = phasePoissonBracket (ψ r) (ψ s) z := rfl

/-- On a constraint surface `C` where `G ≈ 0`, the derivatives of a multiplier `μ` drop out of
the Poisson bracket `{F, μ G}(z) = {F, G}(z) * μ(z)` at every `z ∈ C`. -/
theorem phasePoissonBracket_mul_of_weakEqOn_zero {C : Set ((Fin m → ℝ) × (Fin m → ℝ))}
    {F G μ : (Fin m → ℝ) × (Fin m → ℝ) → ℝ} {z : (Fin m → ℝ) × (Fin m → ℝ)}
    (hz : z ∈ C) (hG0 : WeakEqOn C G (fun _ ↦ 0))
    (hG : DifferentiableAt ℝ G z) (hμ : DifferentiableAt ℝ μ z) :
    phasePoissonBracket F (fun w ↦ μ w * G w) z = phasePoissonBracket F G z * μ z := by
  rw [phasePoissonBracket_mul_right F hμ hG, hG0 z hz, mul_zero, zero_add, mul_comm]

private lemma derivOp_diracTotalHamiltonian {H : (Fin m → ℝ) × (Fin m → ℝ) → ℝ}
    {μ ψ : Fin k → (Fin m → ℝ) × (Fin m → ℝ) → ℝ} {z : (Fin m → ℝ) × (Fin m → ℝ)}
    (D : ((Fin m → ℝ) × (Fin m → ℝ) → ℝ) → ℝ)
    (hadd : ∀ f g, DifferentiableAt ℝ f z → DifferentiableAt ℝ g z →
      D (fun w ↦ f w + g w) = D f + D g)
    (hsum : ∀ F : Fin k → (Fin m → ℝ) × (Fin m → ℝ) → ℝ,
      (∀ s, DifferentiableAt ℝ (F s) z) → D (fun w ↦ ∑ s, F s w) = ∑ s, D (F s))
    (hmul : ∀ f g, DifferentiableAt ℝ f z → DifferentiableAt ℝ g z →
      D (fun w ↦ f w * g w) = D f * g z + f z * D g)
    (hz : z ∈ constraintSurface ψ) (hH : DifferentiableAt ℝ H z)
    (hμ : ∀ s : Fin k, DifferentiableAt ℝ (μ s) z)
    (hψ : ∀ s : Fin k, DifferentiableAt ℝ (ψ s) z) :
    D (diracTotalHamiltonian H μ ψ) = D H + ∑ s : Fin k, μ s z * D (ψ s) := by
  rw [show diracTotalHamiltonian H μ ψ = fun w ↦ H w + ∑ s : Fin k, μ s w * ψ s w from rfl,
    hadd H _ hH (DifferentiableAt.fun_sum fun s _ ↦ (hμ s).fun_mul (hψ s)),
    hsum _ fun s ↦ (hμ s).fun_mul (hψ s)]
  refine congrArg (D H + ·) (Finset.sum_congr rfl fun s _ ↦ ?_)
  rw [hmul (μ s) (ψ s) (hμ s) (hψ s), mem_constraintSurface.mp hz s, mul_zero, zero_add]

/-- On `constraintSurface ψ`, position partial derivatives of `diracTotalHamiltonian H μ ψ` are
independent of the derivatives of the multipliers `μ`. -/
theorem coordPosPartial_diracTotalHamiltonian_on_constraintSurface
    {H : (Fin m → ℝ) × (Fin m → ℝ) → ℝ}
    {μ ψ : Fin k → (Fin m → ℝ) × (Fin m → ℝ) → ℝ} {z : (Fin m → ℝ) × (Fin m → ℝ)}
    (hz : z ∈ constraintSurface ψ) (hH : DifferentiableAt ℝ H z)
    (hμ : ∀ s : Fin k, DifferentiableAt ℝ (μ s) z)
    (hψ : ∀ s : Fin k, DifferentiableAt ℝ (ψ s) z) (i : Fin m) :
    coordPosPartial i (diracTotalHamiltonian H μ ψ) z =
      coordPosPartial i H z + ∑ s : Fin k, μ s z * coordPosPartial i (ψ s) z :=
  derivOp_diracTotalHamiltonian (fun K ↦ coordPosPartial i K z) (fun _ _ ↦ coordPosPartial_add i)
    (fun _ hF ↦ coordPosPartial_finset_sum Finset.univ i fun s _ ↦ hF s)
    (fun _ _ ↦ coordPosPartial_mul i) hz hH hμ hψ

/-- On `constraintSurface ψ`, velocity partial derivatives of `diracTotalHamiltonian H μ ψ` are
independent of the derivatives of the multipliers `μ`. -/
theorem coordVelPartial_diracTotalHamiltonian_on_constraintSurface
    {H : (Fin m → ℝ) × (Fin m → ℝ) → ℝ}
    {μ ψ : Fin k → (Fin m → ℝ) × (Fin m → ℝ) → ℝ} {z : (Fin m → ℝ) × (Fin m → ℝ)}
    (hz : z ∈ constraintSurface ψ) (hH : DifferentiableAt ℝ H z)
    (hμ : ∀ s : Fin k, DifferentiableAt ℝ (μ s) z)
    (hψ : ∀ s : Fin k, DifferentiableAt ℝ (ψ s) z) (i : Fin m) :
    coordVelPartial i (diracTotalHamiltonian H μ ψ) z =
      coordVelPartial i H z + ∑ s : Fin k, μ s z * coordVelPartial i (ψ s) z :=
  derivOp_diracTotalHamiltonian (fun K ↦ coordVelPartial i K z) (fun _ _ ↦ coordVelPartial_add i)
    (fun _ hF ↦ coordVelPartial_finset_sum Finset.univ i fun s _ ↦ hF s)
    (fun _ _ ↦ coordVelPartial_mul i) hz hH hμ hψ

/-- Dirac–Bergmann consistency formula: at any point `z ∈ constraintSurface ψ` where `H, μ s, ψ s`
are differentiable, $\{\psi_r, H_T\}(z) = \{\psi_r, H\}(z) + \sum_s D_{rs}(z)\,\mu_s(z)$. -/
theorem phasePoissonBracket_diracTotalHamiltonian_on_constraintSurface
    {H : (Fin m → ℝ) × (Fin m → ℝ) → ℝ}
    {μ ψ : Fin k → (Fin m → ℝ) × (Fin m → ℝ) → ℝ} {z : (Fin m → ℝ) × (Fin m → ℝ)}
    (hz : z ∈ constraintSurface ψ) (hH : DifferentiableAt ℝ H z)
    (hμ : ∀ s : Fin k, DifferentiableAt ℝ (μ s) z)
    (hψ : ∀ s : Fin k, DifferentiableAt ℝ (ψ s) z) (r : Fin k) :
    phasePoissonBracket (ψ r) (diracTotalHamiltonian H μ ψ) z =
      phasePoissonBracket (ψ r) H z + ∑ s : Fin k, diracBracketMatrix ψ z r s * μ s z := by
  simp only [diracBracketMatrix_apply]
  rw [show diracTotalHamiltonian H μ ψ = fun w ↦ H w + ∑ s : Fin k, μ s w * ψ s w from rfl,
    phasePoissonBracket_add_right (ψ r) hH
      (DifferentiableAt.fun_sum fun s _ ↦ (hμ s).fun_mul (hψ s)),
    phasePoissonBracket_finset_sum_right Finset.univ (ψ r) (G := fun s w ↦ μ s w * ψ s w)
      fun s _ ↦ (hμ s).fun_mul (hψ s)]
  refine congrArg (phasePoissonBracket (ψ r) H z + ·) (Finset.sum_congr rfl fun s _ ↦ ?_)
  exact phasePoissonBracket_mul_of_weakEqOn_zero hz
    (fun w hw ↦ mem_constraintSurface.mp hw s) (hψ s) (hμ s)

/-- Second-class multiplier determination: when $\det D(z) \neq 0$, the Dirac consistency
equations $\{\psi_r, H\}(z) + \sum_s D_{rs}(z)\,\mu_s = 0$ hold if and only if
$\mu = -D(z)^{-1}(\{\psi_\cdot, H\}(z))$. -/
theorem existsUnique_multipliers_of_det_diracBracketMatrix_ne_zero
    {ψ : Fin k → (Fin m → ℝ) × (Fin m → ℝ) → ℝ}
    {H : (Fin m → ℝ) × (Fin m → ℝ) → ℝ} {z : (Fin m → ℝ) × (Fin m → ℝ)}
    (hdet : (diracBracketMatrix ψ z).det ≠ 0) (μ_val : Fin k → ℝ) :
    (∀ r : Fin k, phasePoissonBracket (ψ r) H z +
      ∑ s : Fin k, diracBracketMatrix ψ z r s * μ_val s = 0) ↔
    μ_val = -(diracBracketMatrix ψ z)⁻¹.mulVec (fun r ↦ phasePoissonBracket (ψ r) H z) := by
  set D := diracBracketMatrix ψ z; set b : Fin k → ℝ := fun r ↦ phasePoissonBracket (ψ r) H z
  have hu : IsUnit D.det := isUnit_iff_ne_zero.mpr hdet
  refine ⟨fun h ↦ ?_, fun hμ r ↦ ?_⟩
  · have hvec : D.mulVec μ_val = -b := funext fun r ↦ by
      have hr := h r; simp only [Matrix.mulVec, dotProduct, Pi.neg_apply]; linarith
    rw [← Matrix.one_mulVec μ_val, ← Matrix.nonsing_inv_mul D hu,
      ← Matrix.mulVec_mulVec, hvec, Matrix.mulVec_neg (A := D⁻¹) b]
  · have hvec : D.mulVec μ_val = -b := by
      rw [hμ, Matrix.mulVec_neg (A := D), Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv D hu, Matrix.one_mulVec]
    have hr := congrFun hvec r; simp only [Matrix.mulVec, dotProduct, Pi.neg_apply] at hr; linarith

/-- Secondary constraint generation: for any left null vector `Y` of `diracBracketMatrix ψ z`,
Dirac consistency $\{\psi_r, H_T\}(z) = 0$ on `constraintSurface ψ` yields the multiplier-free
secondary constraint $\sum_r Y_r \{\psi_r, H\}(z) = 0$. -/
theorem secondaryConstraint_of_vecMul_diracBracketMatrix_eq_zero
    {H : (Fin m → ℝ) × (Fin m → ℝ) → ℝ}
    {μ ψ : Fin k → (Fin m → ℝ) × (Fin m → ℝ) → ℝ} {z : (Fin m → ℝ) × (Fin m → ℝ)}
    (hz : z ∈ constraintSurface ψ) (hH : DifferentiableAt ℝ H z)
    (hμ : ∀ s : Fin k, DifferentiableAt ℝ (μ s) z) (hψ : ∀ s : Fin k, DifferentiableAt ℝ (ψ s) z)
    {Y : Fin k → ℝ} (hY : Matrix.vecMul Y (diracBracketMatrix ψ z) = 0)
    (hcons : ∀ r : Fin k, phasePoissonBracket (ψ r) (diracTotalHamiltonian H μ ψ) z = 0) :
    ∑ r : Fin k, Y r * phasePoissonBracket (ψ r) H z = 0 := by
  have hsum : ∑ r, Y r * (phasePoissonBracket (ψ r) H z +
      ∑ s, diracBracketMatrix ψ z r s * μ s z) = 0 := Finset.sum_eq_zero fun r _ ↦ by
    rw [← phasePoissonBracket_diracTotalHamiltonian_on_constraintSurface hz hH hμ hψ r,
      hcons r, mul_zero]
  simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib] at hsum
  have hdouble : (∑ r, ∑ s, Y r * (diracBracketMatrix ψ z r s * μ s z)) = 0 := by
    rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun s _ ↦ ?_
    have hs := congrFun hY s; simp only [Matrix.vecMul, dotProduct, Pi.zero_apply] at hs
    rw [show ∑ r, Y r * (diracBracketMatrix ψ z r s * μ s z) =
      (∑ r, Y r * diracBracketMatrix ψ z r s) * μ s z by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun r _ ↦ by ring, hs, zero_mul]
  linarith

/-- Finite-dimensional Lagrange-multiplier lemma on `Fin N → ℝ`: if a covector `w` annihilates
the joint kernel $\bigcap_{s=1}^k \{v \mid g_s \cdot v = 0\}$, then $w = -\sum_{s=1}^k \mu_s g_s$
for some multipliers $\mu : \mathrm{Fin}\,k \to \mathbb{R}$. -/
theorem exists_multipliers_of_orth_ker {N : ℕ} {g : Fin k → Fin N → ℝ} {w : Fin N → ℝ}
    (hw : ∀ v ∈ ⋂ s : Fin k, {v : Fin N → ℝ | dotProduct (g s) v = 0}, dotProduct w v = 0) :
    ∃ μ : Fin k → ℝ, w = -∑ s : Fin k, μ s • g s := by
  let dotLin : (Fin N → ℝ) → (Fin N → ℝ) →ₗ[ℝ] ℝ := fun u ↦
    { toFun := fun v ↦ dotProduct u v, map_add' := dotProduct_add u,
      map_smul' := fun r v ↦ by simp [dotProduct_smul] }
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp
    (mem_span_of_iInf_ker_le_ker (L := fun s ↦ dotLin (g s)) (K := dotLin w) fun v hv ↦
      LinearMap.mem_ker.mpr (hw v (Set.mem_iInter.mpr fun s ↦
        LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp hv s))))
  refine ⟨fun s ↦ -c s, funext fun i ↦ ?_⟩
  have heval := congrArg (fun f : (Fin N → ℝ) →ₗ[ℝ] ℝ ↦ f (Pi.single i (1 : ℝ))) hc
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, dotLin,
    LinearMap.coe_mk, AddHom.coe_mk, dotProduct_single, mul_one] at heval
  rw [← heval]; simp only [Pi.neg_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, neg_mul,
    Finset.sum_neg_distrib, neg_neg]

/-- On `constraintSurface ψ`, Hamilton's equations for `diracTotalHamiltonian H μ ψ` simplify by
dropping all derivatives of the Lagrange multipliers `μ`. -/
theorem hamilton_eqs_diracTotalHamiltonian {H : (Fin m → ℝ) × (Fin m → ℝ) → ℝ}
    {μ ψ : Fin k → (Fin m → ℝ) × (Fin m → ℝ) → ℝ} {q p : ℝ → Fin m → ℝ} {t : ℝ}
    (hz : (q t, p t) ∈ constraintSurface ψ) (hH : DifferentiableAt ℝ H (q t, p t))
    (hμ : ∀ s : Fin k, DifferentiableAt ℝ (μ s) (q t, p t))
    (hψ : ∀ s : Fin k, DifferentiableAt ℝ (ψ s) (q t, p t)) : ((∀ i : Fin m,
        deriv q t i = coordVelPartial i (diracTotalHamiltonian H μ ψ) (q t, p t)) ∧
     (∀ i : Fin m,
        deriv p t i = -coordPosPartial i (diracTotalHamiltonian H μ ψ) (q t, p t))) ↔
    ((∀ i : Fin m, deriv q t i = coordVelPartial i H (q t, p t) +
          ∑ s : Fin k, μ s (q t, p t) * coordVelPartial i (ψ s) (q t, p t)) ∧
     (∀ i : Fin m, deriv p t i = -coordPosPartial i H (q t, p t) -
          ∑ s : Fin k, μ s (q t, p t) * coordPosPartial i (ψ s) (q t, p t))) :=
  and_congr
    (forall_congr' fun i ↦ by
      rw [coordVelPartial_diracTotalHamiltonian_on_constraintSurface hz hH hμ hψ i])
    (forall_congr' fun i ↦ by
      rw [coordPosPartial_diracTotalHamiltonian_on_constraintSurface hz hH hμ hψ i]; ring_nf)

/-- Constrained symplectic variational principle: at a point `z` with differentiable `H` and
`ψ s`, if a phase-space velocity `v` satisfies
$\sum_i (v_{2,i}\,\delta q_i - v_{1,i}\,\delta p_i) = -\mathrm{d}H_z(\delta q, \delta p)$ for all
variations $(\delta q, \delta p)$ tangent to the constraints, then there exist constant
multipliers $\mu : \mathrm{Fin}\,k \to \mathbb{R}$ realizing `v` as the Hamiltonian vector field
of `diracTotalHamiltonian H (fun s _ ↦ μ s) ψ` at `z`. -/
theorem exists_multipliers_hamilton_eqs_on_constraintSurface {H : (Fin m → ℝ) × (Fin m → ℝ) → ℝ}
    {ψ : Fin k → (Fin m → ℝ) × (Fin m → ℝ) → ℝ} {z v : (Fin m → ℝ) × (Fin m → ℝ)}
    (hz : z ∈ constraintSurface ψ) (hH : DifferentiableAt ℝ H z)
    (hψ : ∀ s : Fin k, DifferentiableAt ℝ (ψ s) z) (hvar : ∀ δ : (Fin m → ℝ) × (Fin m → ℝ),
      (∀ s : Fin k, ∑ i : Fin m,
        (coordPosPartial i (ψ s) z * δ.1 i + coordVelPartial i (ψ s) z * δ.2 i) = 0) →
      ∑ i : Fin m, (v.2 i * δ.1 i - v.1 i * δ.2 i) =
        -∑ i : Fin m, (coordPosPartial i H z * δ.1 i + coordVelPartial i H z * δ.2 i)) :
    ∃ μ : Fin k → ℝ,
      (∀ i : Fin m, v.1 i =
        coordVelPartial i (diracTotalHamiltonian H (fun s _ ↦ μ s) ψ) z) ∧
      (∀ i : Fin m, v.2 i =
        -coordPosPartial i (diracTotalHamiltonian H (fun s _ ↦ μ s) ψ) z) := by
  let g : Fin k → Fin (m + m) → ℝ := fun s ↦
    Fin.append (fun i ↦ coordPosPartial i (ψ s) z) (fun i ↦ coordVelPartial i (ψ s) z)
  let w : Fin (m + m) → ℝ :=
    Fin.append (fun i ↦ v.2 i + coordPosPartial i H z) (fun i ↦ -v.1 i + coordVelPartial i H z)
  have hw : ∀ u ∈ ⋂ s : Fin k, {u : Fin (m + m) → ℝ | dotProduct (g s) u = 0},
      dotProduct w u = 0 := by
    intro u hu; rw [Set.mem_iInter] at hu
    have hvar' := hvar (fun i ↦ u (Fin.castAdd m i), fun i ↦ u (Fin.natAdd m i)) fun s ↦ by
      have hs := hu s; rw [Set.mem_ofPred_eq, dotProduct, Fin.sum_univ_add] at hs
      simpa only [g, Fin.append_left, Fin.append_right, ← Finset.sum_add_distrib] using hs
    rw [dotProduct, Fin.sum_univ_add, ← Finset.sum_add_distrib,
      show (∑ i, (w (Fin.castAdd m i) * u (Fin.castAdd m i) +
        w (Fin.natAdd m i) * u (Fin.natAdd m i))) =
        (∑ i, (v.2 i * u (Fin.castAdd m i) - v.1 i * u (Fin.natAdd m i))) +
        (∑ i, (coordPosPartial i H z * u (Fin.castAdd m i) +
          coordVelPartial i H z * u (Fin.natAdd m i))) by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by
          simp only [w, Fin.append_left, Fin.append_right]; ring]
    linarith
  obtain ⟨μ, hμ⟩ := exists_multipliers_of_orth_ker hw
  have hμc : ∀ s : Fin k, DifferentiableAt ℝ (fun _ : (Fin m → ℝ) × (Fin m → ℝ) ↦ μ s) z :=
    fun s ↦ differentiableAt_const (c := μ s)
  refine ⟨μ, fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [coordVelPartial_diracTotalHamiltonian_on_constraintSurface hz hH hμc hψ i]
    have hi := congrFun hμ (Fin.natAdd m i)
    simp only [w, g, Pi.neg_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Fin.append_right] at hi
    linarith
  · rw [coordPosPartial_diracTotalHamiltonian_on_constraintSurface hz hH hμc hψ i]
    have hi := congrFun hμ (Fin.castAdd m i)
    simp only [w, g, Pi.neg_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Fin.append_left] at hi
    linarith

/-- Time derivative of a differentiable observable `F` along a trajectory `(q, p)` solving
Hamilton's equations for `diracTotalHamiltonian H μ ψ` equals `{F, H_T}(q(t), p(t))`. -/
theorem deriv_comp_eq_phasePoissonBracket_diracTotalHamiltonian {H : (Fin m → ℝ) × (Fin m → ℝ) → ℝ}
    {μ ψ : Fin k → (Fin m → ℝ) × (Fin m → ℝ) → ℝ}
    {F : (Fin m → ℝ) × (Fin m → ℝ) → ℝ} {q p : ℝ → Fin m → ℝ} {t : ℝ}
    (hq : DifferentiableAt ℝ q t) (hp : DifferentiableAt ℝ p t)
    (hF : DifferentiableAt ℝ F (q t, p t)) (hham :
      (∀ i : Fin m, deriv q t i = coordVelPartial i (diracTotalHamiltonian H μ ψ) (q t, p t)) ∧
      (∀ i : Fin m, deriv p t i = -coordPosPartial i (diracTotalHamiltonian H μ ψ) (q t, p t))) :
    deriv (fun s ↦ F (q s, p s)) t =
      phasePoissonBracket F (diracTotalHamiltonian H μ ψ) (q t, p t) := by
  have hcomp : HasDerivAt (fun s ↦ F (q s, p s))
      (fderiv ℝ F (q t, p t) (deriv q t, deriv p t)) t := by
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
      hF.hasFDerivAt.comp_hasDerivAt t (hq.hasDerivAt.prodMk hp.hasDerivAt)
  rw [hcomp.deriv, fderiv_apply_eq_sum_coordPartials hF, phasePoissonBracket_def,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by dsimp only; rw [hham.1 i, hham.2 i]; ring

end DiracConsistency

/-! ### Concrete benchmark witnesses -/

section Benchmarks

/-- Benchmark second-class primary constraint pair $\psi_0(q, p) = q_0$, $\psi_1(q, p) = p_0$ on
`(Fin 1 → ℝ) × (Fin 1 → ℝ)`. -/
@[expose] def secondClassConstraintPair : Fin 2 → (Fin 1 → ℝ) × (Fin 1 → ℝ) → ℝ
  | 0 => fun z ↦ z.1 0
  | 1 => fun z ↦ z.2 0

/-- The Dirac bracket matrix of `secondClassConstraintPair` has determinant $1 \neq 0$, so all
Lagrange multipliers are uniquely fixed. -/
theorem det_diracBracketMatrix_secondClassConstraintPair_ne_zero (z : (Fin 1 → ℝ) × (Fin 1 → ℝ)) :
    (diracBracketMatrix secondClassConstraintPair z).det ≠ 0 := by
  rw [Matrix.det_fin_two]; simp [diracBracketMatrix_apply, secondClassConstraintPair]

/-- Benchmark first-class primary momentum constraint $\psi_0(q, p) = p_0$ on
`(Fin 2 → ℝ) × (Fin 2 → ℝ)`. -/
@[expose] def firstClassMomentumConstraint : Fin 1 → (Fin 2 → ℝ) × (Fin 2 → ℝ) → ℝ
  | 0 => fun z ↦ z.2 0

/-- The Dirac bracket matrix of `firstClassMomentumConstraint` vanishes identically, generating the
secondary constraint $-\partial H / \partial q_0 = 0$. -/
theorem diracBracketMatrix_firstClassMomentumConstraint_eq_zero (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    diracBracketMatrix firstClassMomentumConstraint z = 0 := by
  ext r s; fin_cases r; fin_cases s; simp [diracBracketMatrix_apply, firstClassMomentumConstraint]

end Benchmarks

end Dynamics
