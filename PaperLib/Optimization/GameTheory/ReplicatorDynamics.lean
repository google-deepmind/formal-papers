module

public import PaperLib.Analysis.SpecialFunctions.Softmax
public import PaperLib.Optimization.GameTheory.BestResponseDynamics
public import PaperLib.Probability.ProbabilityMassFunction.Basic

import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Replicator Dynamics on the Probability Simplex and Softmax Pullbacks

This module develops the continuous-time replicator vector field for population games on the
probability simplex `ProbabilityTheory.IsProbDist`, mass conservation on the simplex tangent
hyperplane, Nash stationarity linking rest points to symmetric $0$-equilibria, and the exact
differential pullback of `Finset.univ.softmax` trajectories onto the replicator dynamics:

1. **Autonomous, time-varying, and parameter-driven replicator vector fields**:
   `GameTheory.replicatorField`, `GameTheory.replicatorTimeField`, and
   `GameTheory.replicatorParamField`, together with their coordinatewise evaluation lemmas and
   mass-conservation identities (`sum_replicatorField_eq_zero_of_sum_eq_one`,
   `sum_replicatorField_eq_zero_of_isProbDist`, `sum_replicatorTimeField_eq_zero_of_isProbDist`,
   `sum_replicatorParamField_eq_zero_of_isProbDist`) showing $\sum_{i \in \iota} \dot{p}_i = 0$
   whenever $\sum_{i \in \iota} p_i = 1$.
2. **Rest points and Nash stationarity**:
   coordinatewise equilibrium characterization (`replicatorField_eq_zero_iff`), proof that every
   symmetric $0$-Nash equilibrium of a population game $f$ is a rest point of `replicatorField f`
   (`replicatorField_eq_zero_of_isSymmEpsEquilibrium_zero`), and the converse for strictly positive
   interior rest points (`isSymmEpsEquilibrium_zero_of_replicatorField_eq_zero_of_pos`).
3. **Softmax-to-replicator differential identity**:
   for any differentiable curve $z : \mathbb{R} \to (\iota \to \mathbb{R})$ on a nonempty finite
   strategy space $\iota$, the Gibbs–Boltzmann softmax trajectory
   $y(t) := \mathrm{Finset.univ.softmax}(z(t))$ remains in the probability simplex
   (`isProbDist_softmax`) and satisfies the replicator differential equation with payoff vector
   $z'(t)$ (`hasDerivWithinAt_softmax_replicator`, `hasDerivAt_softmax_replicator`).
4. **Concrete finite-simplex witnesses**:
   explicit rest-point and non-rest-point calculations for two-strategy anti-coordination games on
   `Fin 2` (`replicatorField_antiCoordination_uniform`,
   `not_replicatorField_antiCoordination_three_quarters`).

## Main declarations

- `GameTheory.replicatorField`, `GameTheory.replicatorField_def`,
  `GameTheory.replicatorField_apply`, `GameTheory.sum_replicatorField_eq_zero_of_sum_eq_one`,
  `GameTheory.sum_replicatorField_eq_zero_of_isProbDist`
- `GameTheory.replicatorTimeField`, `GameTheory.replicatorTimeField_def`,
  `GameTheory.replicatorTimeField_apply`, `GameTheory.sum_replicatorTimeField_eq_zero_of_isProbDist`
- `GameTheory.replicatorParamField`, `GameTheory.replicatorParamField_def`,
  `GameTheory.replicatorParamField_apply`,
  `GameTheory.sum_replicatorParamField_eq_zero_of_isProbDist`
- `GameTheory.replicatorField_eq_zero_iff`,
  `GameTheory.replicatorField_eq_zero_of_isSymmEpsEquilibrium_zero`,
  `GameTheory.isSymmEpsEquilibrium_zero_of_replicatorField_eq_zero_of_pos`
- `GameTheory.hasDerivWithinAt_softmax_replicator`, `GameTheory.hasDerivAt_softmax_replicator`
- `GameTheory.replicatorField_antiCoordination_uniform`,
  `GameTheory.not_replicatorField_antiCoordination_three_quarters`

## References

* Julian Barreiro-Gomez, Jorge I. Poveda, *Recurrent Neural Network ODE Output for
  Classification Problems Follows the Replicator Dynamics*, arXiv:2312.03304 (2023) (source
  licensed under CC BY 4.0).
-/

public section

open scoped BigOperators

namespace GameTheory

/-! ### Autonomous, time-varying, and parameter-driven replicator vector fields -/

section ReplicatorFields

variable {ι : Type*} [Fintype ι]

/-- Autonomous replicator vector field on `ι → ℝ` induced by a state-dependent payoff map
`f : (ι → ℝ) → (ι → ℝ)`: coordinate `i` equals `p i * (f p i - ∑ j, p j * f p j)`. -/
@[expose] def replicatorField (f : (ι → ℝ) → (ι → ℝ)) (p : ι → ℝ) : ι → ℝ :=
  fun i ↦ p i * (f p i - ∑ j : ι, p j * f p j)

/-- Definitional unfolding of `GameTheory.replicatorField`. -/
lemma replicatorField_def (f : (ι → ℝ) → (ι → ℝ)) (p : ι → ℝ) :
    replicatorField f p = fun i ↦ p i * (f p i - ∑ j : ι, p j * f p j) :=
  rfl

/-- Coordinatewise evaluation formula for `GameTheory.replicatorField`. -/
@[simp, grind =]
lemma replicatorField_apply (f : (ι → ℝ) → (ι → ℝ)) (p : ι → ℝ) (i : ι) :
    replicatorField f p i = p i * (f p i - ∑ j : ι, p j * f p j) :=
  rfl

/-- Mass conservation on the unit-sum hyperplane: whenever `∑ i, p i = 1`, the coordinates of
`replicatorField f p` sum to `0`. -/
theorem sum_replicatorField_eq_zero_of_sum_eq_one (f : (ι → ℝ) → (ι → ℝ)) {p : ι → ℝ}
    (hp : ∑ i : ι, p i = 1) :
    ∑ i : ι, replicatorField f p i = 0 := by
  simp_rw [replicatorField_apply, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp, one_mul,
    sub_self]

/-- Mass conservation on the probability simplex: for every `p` satisfying
`ProbabilityTheory.IsProbDist p`, `∑ i, replicatorField f p i = 0`. -/
theorem sum_replicatorField_eq_zero_of_isProbDist (f : (ι → ℝ) → (ι → ℝ)) {p : ι → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) :
    ∑ i : ι, replicatorField f p i = 0 :=
  sum_replicatorField_eq_zero_of_sum_eq_one f hp.sum_eq_one

/-- Non-autonomous (time-varying) replicator vector field induced by a time-dependent payoff map
`f : (ι → ℝ) → ℝ → (ι → ℝ)`. -/
@[expose] def replicatorTimeField (f : (ι → ℝ) → ℝ → (ι → ℝ)) (p : ι → ℝ) (t : ℝ) : ι → ℝ :=
  fun i ↦ p i * (f p t i - ∑ j : ι, p j * f p t j)

/-- Definitional unfolding of `GameTheory.replicatorTimeField`. -/
lemma replicatorTimeField_def (f : (ι → ℝ) → ℝ → (ι → ℝ)) (p : ι → ℝ) (t : ℝ) :
    replicatorTimeField f p t = fun i ↦ p i * (f p t i - ∑ j : ι, p j * f p t j) :=
  rfl

/-- Coordinatewise evaluation formula for `GameTheory.replicatorTimeField`. -/
@[simp, grind =]
lemma replicatorTimeField_apply (f : (ι → ℝ) → ℝ → (ι → ℝ)) (p : ι → ℝ) (t : ℝ) (i : ι) :
    replicatorTimeField f p t i = p i * (f p t i - ∑ j : ι, p j * f p t j) :=
  rfl

/-- Mass conservation for `GameTheory.replicatorTimeField` on the probability simplex. -/
theorem sum_replicatorTimeField_eq_zero_of_isProbDist (f : (ι → ℝ) → ℝ → (ι → ℝ)) {p : ι → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) (t : ℝ) :
    ∑ i : ι, replicatorTimeField f p t i = 0 :=
  sum_replicatorField_eq_zero_of_isProbDist (fun q ↦ f q t) hp

/-- Parameter-driven replicator vector field induced by a payoff map `f : α → (ι → ℝ)` depending
on an exogenous state `a : α`. -/
@[expose] def replicatorParamField {α : Type*} (f : α → (ι → ℝ)) (a : α) (p : ι → ℝ) : ι → ℝ :=
  fun i ↦ p i * (f a i - ∑ j : ι, p j * f a j)

/-- Definitional unfolding of `GameTheory.replicatorParamField`. -/
lemma replicatorParamField_def {α : Type*} (f : α → (ι → ℝ)) (a : α) (p : ι → ℝ) :
    replicatorParamField f a p = fun i ↦ p i * (f a i - ∑ j : ι, p j * f a j) :=
  rfl

/-- Coordinatewise evaluation formula for `GameTheory.replicatorParamField`. -/
@[simp, grind =]
lemma replicatorParamField_apply {α : Type*} (f : α → (ι → ℝ)) (a : α) (p : ι → ℝ) (i : ι) :
    replicatorParamField f a p i = p i * (f a i - ∑ j : ι, p j * f a j) :=
  rfl

/-- Mass conservation for `GameTheory.replicatorParamField` on the probability simplex. -/
theorem sum_replicatorParamField_eq_zero_of_isProbDist {α : Type*} (f : α → (ι → ℝ)) (a : α)
    {p : ι → ℝ} (hp : ProbabilityTheory.IsProbDist p) :
    ∑ i : ι, replicatorParamField f a p i = 0 :=
  sum_replicatorField_eq_zero_of_isProbDist (fun _ ↦ f a) hp

/-- A state `p : ι → ℝ` is a rest point of `replicatorField f` if and only if every strategy `i`
either has zero mass (`p i = 0`) or earns the population mean payoff `∑ j, p j * f p j`. -/
theorem replicatorField_eq_zero_iff (f : (ι → ℝ) → (ι → ℝ)) (p : ι → ℝ) :
    replicatorField f p = 0 ↔ ∀ i : ι, p i = 0 ∨ f p i = ∑ j : ι, p j * f p j := by
  simp only [funext_iff, Pi.zero_apply, replicatorField_apply, mul_eq_zero, sub_eq_zero]

end ReplicatorFields

/-! ### Rest points and Nash stationarity -/

section NashStationarity

variable {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]

/-- **Nash stationarity (forward direction)**: every symmetric $0$-Nash equilibrium `p` of the
population game with expected payoff `(x, y) ↦ ∑ i, x i * f y i` is a rest point of
`replicatorField f`. -/
theorem replicatorField_eq_zero_of_isSymmEpsEquilibrium_zero (f : (ι → ℝ) → (ι → ℝ)) {p : ι → ℝ}
    (hNash : IsSymmEpsEquilibrium (fun x y : ι → ℝ ↦ ∑ i : ι, x i * f y i) 0 p) :
    replicatorField f p = 0 := by
  have hp : ProbabilityTheory.IsProbDist p := hNash.isProbDist
  have hpure : ∀ i : ι, f p i ≤ ∑ j : ι, p j * f p j := by
    have hfor := (isSymmEpsEquilibrium_iff_forall_pure.mp hNash).2
    intro i
    have hi := hfor i
    simpa only [add_zero, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte] using hi
  have hdiff_nonneg : ∀ i : ι, 0 ≤ p i * ((∑ j : ι, p j * f p j) - f p i) := fun i ↦
    mul_nonneg (hp.nonneg i) (sub_nonneg.mpr (hpure i))
  have hsum_zero : ∑ i : ι, p i * ((∑ j : ι, p j * f p j) - f p i) = 0 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp.sum_eq_one, one_mul, sub_self]
  rw [replicatorField_eq_zero_iff]
  intro i
  have hi_zero : p i * ((∑ j : ι, p j * f p j) - f p i) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hdiff_nonneg j).mp hsum_zero i (Finset.mem_univ i)
  rcases mul_eq_zero.mp hi_zero with hpi | hdiff
  · exact Or.inl hpi
  · exact Or.inr (sub_eq_zero.mp hdiff).symm

/-- **Interior Nash stationarity (converse direction)**: every strictly positive rest point `p`
(`0 < p i` for all `i`) of `replicatorField f` on the probability simplex is a symmetric $0$-Nash
equilibrium of the population game `(x, y) ↦ ∑ i, x i * f y i`. -/
theorem isSymmEpsEquilibrium_zero_of_replicatorField_eq_zero_of_pos (f : (ι → ℝ) → (ι → ℝ))
    {p : ι → ℝ} (hp : ProbabilityTheory.IsProbDist p) (hpos : ∀ i : ι, 0 < p i)
    (hrest : replicatorField f p = 0) :
    IsSymmEpsEquilibrium (fun x y : ι → ℝ ↦ ∑ i : ι, x i * f y i) 0 p := by
  rw [isSymmEpsEquilibrium_iff_forall_pure]
  refine ⟨hp, fun i ↦ ?_⟩
  have hcoord := (replicatorField_eq_zero_iff f p).mp hrest i
  have heq : f p i = ∑ j : ι, p j * f p j := hcoord.resolve_left (hpos i).ne'
  simp only [add_zero, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, heq, le_rfl]

end NashStationarity

/-! ### Softmax pullback to replicator dynamics -/

section SoftmaxReplicator

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- **Softmax-to-replicator pullback (within a set `s : Set ℝ`)**: if `z : ℝ → (ι → ℝ)` has
derivative `z'` at `t` within `s`, then `y(t) := Finset.univ.softmax (z t)` has derivative
`replicatorParamField (fun v ↦ v) z' (y t)` at `t` within `s`. -/
theorem hasDerivWithinAt_softmax_replicator {z : ℝ → ι → ℝ} {z' : ι → ℝ} {s : Set ℝ} {t : ℝ}
    (hz : HasDerivWithinAt z z' s t) :
    HasDerivWithinAt (fun r ↦ (Finset.univ : Finset ι).softmax (z r))
      (replicatorParamField (fun v : ι → ℝ ↦ v) z' ((Finset.univ : Finset ι).softmax (z t)))
      s t := by
  have hpi : ∀ i : ι, HasDerivWithinAt (fun r ↦ z r i) (z' i) s t := hasDerivWithinAt_pi.mp hz
  have hsm := Finset.hasDerivWithinAt_softmax_pi Finset.univ_nonempty hpi
  have heq : (Finset.univ : Finset ι).softmaxJacobian (z t) z' =
      replicatorParamField (fun v : ι → ℝ ↦ v) z' ((Finset.univ : Finset ι).softmax (z t)) := by
    ext i
    simp only [Finset.softmaxJacobian_apply, replicatorParamField_apply]
  rwa [heq] at hsm

/-- **Softmax-to-replicator pullback (global derivative)**: if `z : ℝ → (ι → ℝ)` has derivative
`z'` at `t`, then `y(t) := Finset.univ.softmax (z t)` has derivative
`replicatorParamField (fun v ↦ v) z' (y t)` at `t`. -/
theorem hasDerivAt_softmax_replicator {z : ℝ → ι → ℝ} {z' : ι → ℝ} {t : ℝ}
    (hz : HasDerivAt z z' t) :
    HasDerivAt (fun r ↦ (Finset.univ : Finset ι).softmax (z r))
      (replicatorParamField (fun v : ι → ℝ ↦ v) z' ((Finset.univ : Finset ι).softmax (z t))) t := by
  rw [← hasDerivWithinAt_univ] at hz ⊢
  exact hasDerivWithinAt_softmax_replicator hz

end SoftmaxReplicator

/-! ### Two-strategy anti-coordination witnesses -/

section AntiCoordinationWitnesses

/-- In the two-strategy anti-coordination population game `f p = ![p 1, p 0]`, the uniform
distribution `![1 / 2, 1 / 2]` is a rest point of `replicatorField`. -/
theorem replicatorField_antiCoordination_uniform :
    replicatorField (fun p : Fin 2 → ℝ ↦ ![p 1, p 0]) ![1 / 2, 1 / 2] = 0 := by
  ext i
  fin_cases i <;>
    simp [replicatorField_apply, Fin.sum_univ_two] <;>
    norm_num

/-- In the two-strategy anti-coordination population game `f p = ![p 1, p 0]`, the non-uniform
distribution `![3 / 4, 1 / 4]` is not a rest point of `replicatorField`. -/
theorem not_replicatorField_antiCoordination_three_quarters :
    replicatorField (fun p : Fin 2 → ℝ ↦ ![p 1, p 0]) ![3 / 4, 1 / 4] ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  simp only [replicatorField_apply, Pi.zero_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0
  norm_num at h0

end AntiCoordinationWitnesses

end GameTheory
