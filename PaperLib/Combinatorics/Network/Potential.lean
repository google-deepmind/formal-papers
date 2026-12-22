/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Module.Defs
public import TauCeti.Combinatorics.Network.Augmentation

import Mathlib.Algebra.Module.BigOperators
import Mathlib.Tactic.FinCases

/-!
# Arrow Cost Pairings, Coboundary Potentials, Tensions, and Minty's Painting Lemma

This module develops bilinear module cost pairings between arrow assignments and arrow costs,
walk and residual cost calculus, node potentials, coboundary differences, reduced costs, the
discrete Stokes coboundary--excess identity, the exact zero-cycle characterization of tensions on
residual walks, and Minty's three-color arc-painting dichotomy on explicit arrow families
(`TauCeti.Assignment`, `TauCeti.ResidualHom`, `TauCeti.ArrowWalk`).

## Main declarations

* `TauCeti.assignmentCost`, `TauCeti.walkCost`, `TauCeti.residualCost`,
  `TauCeti.assignmentCost_walkAssignment`, `TauCeti.assignmentCost_residualNet`,
  `TauCeti.assignmentCost_residualUpdate`.
* `TauCeti.potentialDiff`, `TauCeti.Assignment.reducedCost`,
  `TauCeti.assignmentCost_potentialDiff`, `TauCeti.assignmentCost_reducedCost`,
  `TauCeti.isCirculation_iff_forall_assignmentCost_potentialDiff_eq_zero`.
* `TauCeti.IsTension`, `TauCeti.ResidualHom.symm`, `TauCeti.ArrowWalk.reverseResidual`,
  `TauCeti.ArrowWalk.exists_closed_split_of_not_isPath`,
  `TauCeti.isTension_iff_forall_closed_residual_walkCost_eq_zero`, `TauCeti.isTension_tfae`.
* `TauCeti.MintyColor`, `TauCeti.IsMintyCompatibleStep`, `TauCeti.MintyCompatibleHom`,
  `TauCeti.HasMintyCycle`, `TauCeti.IsMintyCut`, `TauCeti.HasMintyCut`,
  `TauCeti.hasMintyCycle_xor_hasMintyCut`.

## References

* Louis Bouvier, Guillaume Dalle, Axel Parmentier, Thibaut Vidal, *Solving a Continent-Scale
  Inventory Routing Problem at Renault*, arXiv:2209.00412 (2022) (source licensed under CC BY
  4.0).
-/

@[expose] public section

namespace TauCeti

open Finset

universe u v w z

/-! ### Arrow cost pairing, walk cost, and residual cost -/

section CostPairing

variable {V : Type u} {Q : V → V → Type v} {K : Type w} {L : Type z}
  [Fintype V] [∀ u v, Fintype (Q u v)]

section Semiring
variable [Semiring K] [AddCommMonoid L] [Module K L]

/-- The total module cost pairing `$\langle c, f \rangle = \sum_{u, v} \sum_{e : Q\,u\,v} f(e) \cdot
c(e)$` between an `L`-valued cost assignment `c` and a `K`-valued arrow assignment `f`. -/
def assignmentCost (c : Assignment Q L) (f : Assignment Q K) : L := ∑ u, ∑ v, ∑ e : Q u v, f e • c e

/-- Definitional unfolding of `TauCeti.assignmentCost`. -/
theorem assignmentCost_def (c : Assignment Q L) (f : Assignment Q K) :
    assignmentCost c f = ∑ u, ∑ v, ∑ e : Q u v, f e • c e := rfl

/-- Pairing the zero cost assignment with any arrow assignment yields `0`. -/
@[simp, grind =] theorem assignmentCost_zero_left (f : Assignment Q K) :
    assignmentCost (0 : Assignment Q L) f = 0 := by simp [assignmentCost_def]

/-- Pairing any cost assignment with the zero arrow assignment yields `0`. -/
@[simp, grind =] theorem assignmentCost_zero_right (c : Assignment Q L) :
    assignmentCost c (0 : Assignment Q K) = 0 := by simp [assignmentCost_def]

/-- Additivity of `TauCeti.assignmentCost` in the cost argument. -/
@[simp, grind =] theorem assignmentCost_add_left (c₁ c₂ : Assignment Q L) (f : Assignment Q K) :
    assignmentCost (c₁ + c₂) f = assignmentCost c₁ f + assignmentCost c₂ f := by
  simp [assignmentCost_def, smul_add, sum_add_distrib]

/-- Additivity of `TauCeti.assignmentCost` in the flow argument. -/
@[simp, grind =] theorem assignmentCost_add_right (c : Assignment Q L) (f₁ f₂ : Assignment Q K) :
    assignmentCost c (f₁ + f₂) = assignmentCost c f₁ + assignmentCost c f₂ := by
  simp [assignmentCost_def, add_smul, sum_add_distrib]

/-- Pairing a cost assignment `c` with `Assignment.single e q` evaluates to `q • c e`. -/
@[simp, grind =] theorem assignmentCost_single (c : Assignment Q L) {x y : V} (e : Q x y) (q : K) :
    assignmentCost c (Assignment.single e q) = q • c e := by
  classical
  rw [assignmentCost_def, Fintype.sum_eq_single x fun u hu ↦ sum_eq_zero fun v _ ↦
      sum_eq_zero fun e' _ ↦ by
        rw [Assignment.single_apply_of_ne e q fun h ↦ hu (congrArg Sigma.fst h), zero_smul],
    Fintype.sum_eq_single y fun v hv ↦ sum_eq_zero fun e' _ ↦ by
      rw [Assignment.single_apply_of_ne e q fun h ↦ hv (congrArg (fun a ↦ a.2.1) h), zero_smul],
    Fintype.sum_eq_single e fun e' he' ↦ by
      rw [Assignment.single_apply_of_ne e q (by simpa using he'), zero_smul],
    Assignment.single_apply_self]

end Semiring

/-- Scalar linearity of `TauCeti.assignmentCost` in its second argument over a commutative
semiring `K`: `⟨c, q • f⟩ = q • ⟨c, f⟩`. -/
@[simp, grind =] theorem assignmentCost_smul_right [CommSemiring K] [AddCommMonoid L] [Module K L]
    (c : Assignment Q L) (q : K) (f : Assignment Q K) :
    assignmentCost c (q • f) = q • assignmentCost c f := by
  simp [assignmentCost_def, mul_smul, smul_sum]

section NegLeft
variable [Semiring K] [AddCommGroup L] [Module K L]

/-- Negating the cost assignment negates `TauCeti.assignmentCost`. -/
@[simp, grind =] theorem assignmentCost_neg_left (c : Assignment Q L) (f : Assignment Q K) :
    assignmentCost (-c) f = -assignmentCost c f := by simp [assignmentCost_def]

/-- `TauCeti.assignmentCost` preserves subtraction in the cost argument. -/
@[simp, grind =] theorem assignmentCost_sub_left (c₁ c₂ : Assignment Q L) (f : Assignment Q K) :
    assignmentCost (c₁ - c₂) f = assignmentCost c₁ f - assignmentCost c₂ f := by
  simp [assignmentCost_def, smul_sub, sum_sub_distrib]

end NegLeft

section NegRight
variable [Ring K] [AddCommGroup L] [Module K L]

/-- Negating the arrow assignment negates `TauCeti.assignmentCost`. -/
@[simp, grind =] theorem assignmentCost_neg_right (c : Assignment Q L) (f : Assignment Q K) :
    assignmentCost c (-f) = -assignmentCost c f := by simp [assignmentCost_def]

/-- `TauCeti.assignmentCost` preserves subtraction in the arrow assignment argument. -/
@[simp, grind =] theorem assignmentCost_sub_right (c : Assignment Q L) (f₁ f₂ : Assignment Q K) :
    assignmentCost c (f₁ - f₂) = assignmentCost c f₁ - assignmentCost c f₂ := by
  simp [assignmentCost_def, sub_smul, sum_sub_distrib]

end NegRight

end CostPairing

section WalkCost

variable {V : Type u} {Q : V → V → Type v} {K : Type w} {L : Type z}

section AddCommMonoid
variable [AddCommMonoid L]

/-- The additive cost `walkCost c p` of a directed walk `p` in `Q`, summing `c e` along the
traversed arrows in order. -/
def walkCost (c : Assignment Q L) {u : V} : ∀ {v : V}, ArrowWalk Q u v → L
  | _, @Quiver.Path.nil _ .(_) _ => 0
  | _, @Quiver.Path.cons _ .(_) _ _ _ p e => walkCost c p + c e

/-- The walk cost of an empty walk is `0`. -/
@[simp, grind =] theorem walkCost_nil (c : Assignment Q L) (u : V) :
    walkCost c (ArrowWalk.nil u : ArrowWalk Q u u) = 0 := rfl

/-- Extending a walk by an arrow `e` adds `c e` to `TauCeti.walkCost`. -/
@[simp, grind =] theorem walkCost_cons (c : Assignment Q L) {u w v : V} (p : ArrowWalk Q u w)
    (e : Q w v) : walkCost c (p.cons e) = walkCost c p + c e := rfl

/-- Explicit list-sum characterization of `TauCeti.walkCost` over `p.arrows`. -/
theorem walkCost_def (c : Assignment Q L) {u v : V} (p : ArrowWalk Q u v) :
    walkCost c p = (p.arrows.map fun a ↦ c a.2.2).sum := by
  induction p with
  | nil =>
    change walkCost c (ArrowWalk.nil u) = ((ArrowWalk.nil u).arrows.map fun a ↦ c a.2.2).sum; simp
  | cons p e ih =>
    change walkCost c p + c e = (ArrowWalk.arrows (ArrowWalk.cons p e) |>.map fun a ↦ c a.2.2).sum
    rw [ArrowWalk.arrows_cons, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton, ih]

/-- Walk cost is additive across walk concatenation `p₁.comp p₂`. -/
@[simp, grind =] theorem walkCost_comp (c : Assignment Q L) {u w v : V} (p₁ : ArrowWalk Q u w)
    (p₂ : ArrowWalk Q w v) : walkCost c (p₁.comp p₂) = walkCost c p₁ + walkCost c p₂ := by
  induction p₂ with
  | nil => simp [ArrowWalk.comp]
  | cons p₂ e ih =>
    change walkCost c ((p₁.comp p₂).cons e) = walkCost c p₁ + (walkCost c p₂ + c e)
    rw [walkCost_cons, ih, add_assoc]

/-- The walk cost under the zero cost assignment is `0`. -/
@[simp, grind =] theorem walkCost_zero {u v : V} (p : ArrowWalk Q u v) :
    walkCost (0 : Assignment Q L) p = 0 := by
  induction p with
  | nil => rfl
  | cons p e ih => change walkCost (0 : Assignment Q L) p + 0 = 0; rw [ih, add_zero]

/-- Additivity of `TauCeti.walkCost` in the cost assignment. -/
@[simp, grind =] theorem walkCost_add (c₁ c₂ : Assignment Q L) {u v : V} (p : ArrowWalk Q u v) :
    walkCost (c₁ + c₂) p = walkCost c₁ p + walkCost c₂ p := by
  induction p with
  | nil => simp
  | cons p e ih =>
    change walkCost (c₁ + c₂) p + (c₁ e + c₂ e) = (walkCost c₁ p + c₁ e) + (walkCost c₂ p + c₂ e)
    rw [ih]; abel

/-- **Walk-assignment cost identity.** Pairing `c` with `walkAssignment p q` yields
`q • walkCost c p`. -/
@[simp, grind =] theorem assignmentCost_walkAssignment [Fintype V] [∀ u v, Fintype (Q u v)]
    [Semiring K] [Module K L] (c : Assignment Q L) {u v : V} (p : ArrowWalk Q u v) (q : K) :
    assignmentCost c (walkAssignment p q) = q • walkCost c p := by
  induction p with
  | nil => simp
  | cons p e ih =>
    change assignmentCost c (walkAssignment (ArrowWalk.cons p e) q) =
      q • walkCost c (ArrowWalk.cons p e)
    rw [walkAssignment_cons, assignmentCost_add_right, ih, assignmentCost_single, walkCost_cons,
      smul_add]

end AddCommMonoid

section AddCommGroup
variable [AddCommGroup L]

/-- Negating the cost assignment negates `TauCeti.walkCost`. -/
@[simp, grind =] theorem walkCost_neg (c : Assignment Q L) {u v : V} (p : ArrowWalk Q u v) :
    walkCost (-c) p = -walkCost c p := by
  induction p with
  | nil => simp
  | cons p e ih => change walkCost (-c) p + -c e = -(walkCost c p + c e); rw [ih]; abel

/-- `TauCeti.walkCost` preserves subtraction of cost assignments. -/
@[simp, grind =] theorem walkCost_sub (c₁ c₂ : Assignment Q L) {u v : V} (p : ArrowWalk Q u v) :
    walkCost (c₁ - c₂) p = walkCost c₁ p - walkCost c₂ p := by
  rw [sub_eq_add_neg, walkCost_add, walkCost_neg, ← sub_eq_add_neg]

end AddCommGroup

end WalkCost

section ResidualCost

variable {V : Type u} {Q : V → V → Type v} {K : Type w} {L : Type z}

/-- The signed *residual cost* `residualCost c` on `ResidualHom Q`, assigning `c e` to each forward
copy `Sum.inl e` and `-c e` to each reverse copy `Sum.inr e`. -/
def residualCost [Neg L] (c : Assignment Q L) : Assignment (ResidualHom Q) L :=
  fun _ _ a ↦ Sum.elim (fun e ↦ c e) (fun e ↦ -c e) a

/-- Definitional unfolding of `TauCeti.residualCost`. -/
theorem residualCost_def [Neg L] (c : Assignment Q L) :
    residualCost c = fun _ _ a ↦ Sum.elim (fun e ↦ c e) (fun e ↦ -c e) a := rfl

/-- On a forward residual arrow `Sum.inl e`, `residualCost c` evaluates to `c e`. -/
@[simp, grind =] theorem residualCost_inl [Neg L] (c : Assignment Q L) {u v : V} (e : Q u v) :
    residualCost c (Sum.inl e : ResidualHom Q u v) = c e := rfl

/-- On a reverse residual arrow `Sum.inr e`, `residualCost c` evaluates to `-c e`. -/
@[simp, grind =] theorem residualCost_inr [Neg L] (c : Assignment Q L) {u v : V} (e : Q v u) :
    residualCost c (Sum.inr e : ResidualHom Q u v) = -c e := rfl

/-- The residual cost of the zero cost assignment is `0`. -/
@[simp, grind =] theorem residualCost_zero [AddGroup L] :
    residualCost (0 : Assignment Q L) = 0 := by funext u v a; rcases a with e | e <;> simp

/-- `TauCeti.residualCost` preserves pointwise addition of cost assignments. -/
@[simp, grind =] theorem residualCost_add [AddCommGroup L] (c₁ c₂ : Assignment Q L) :
    residualCost (c₁ + c₂) = residualCost c₁ + residualCost c₂ := by
  funext u v a; rcases a with e | e; · simp
  simp only [residualCost_inr, Pi.add_apply]; abel

/-- `TauCeti.residualCost` commutes with pointwise negation. -/
@[simp, grind =] theorem residualCost_neg [InvolutiveNeg L] (c : Assignment Q L) :
    residualCost (-c) = -residualCost c := by funext u v a; rcases a with e | e <;> simp

/-- `TauCeti.residualCost` preserves pointwise subtraction of cost assignments. -/
@[simp, grind =] theorem residualCost_sub [AddCommGroup L] (c₁ c₂ : Assignment Q L) :
    residualCost (c₁ - c₂) = residualCost c₁ - residualCost c₂ := by
  funext u v a; rcases a with e | e; · simp
  simp only [residualCost_inr, Pi.sub_apply]; abel

/-- **Residual net-change cost identity.** Pairing `residualCost c` with `r` equals pairing `c`
with `residualNet r`. -/
theorem assignmentCost_residualNet [Fintype V] [∀ u v, Fintype (Q u v)] [Ring K]
    [AddCommGroup L] [Module K L] (c : Assignment Q L) (r : Assignment (ResidualHom Q) K) :
    assignmentCost (residualCost c) r = assignmentCost c (residualNet r) := by
  simp only [assignmentCost_def, Fintype.sum_sum_type, residualCost_inl, residualCost_inr,
    residualNet_apply, sub_smul, smul_neg, sum_add_distrib, sum_sub_distrib, sum_neg_distrib]
  rw [sum_comm (f := fun u v ↦ ∑ e : Q v u, r (Sum.inr e) • c e), ← sub_eq_add_neg]

/-- **Residual update cost identity.** Updating `f` by `r` adds `assignmentCost (residualCost c) r`
to `assignmentCost c f`. -/
theorem assignmentCost_residualUpdate [Fintype V] [∀ u v, Fintype (Q u v)] [Ring K]
    [AddCommGroup L] [Module K L] (c : Assignment Q L) (f : Assignment Q K)
    (r : Assignment (ResidualHom Q) K) :
    assignmentCost c (residualUpdate f r) =
      assignmentCost c f + assignmentCost (residualCost c) r := by
  rw [residualUpdate_def, assignmentCost_add_right, assignmentCost_residualNet]

end ResidualCost

/-! ### Coboundary potentials, reduced costs, and discrete Stokes orthogonality -/

section PotentialAndStokes

variable {V : Type u} {Q : V → V → Type v} {K : Type w} {L : Type z}

/-- The *coboundary* (or *potential difference*) `potentialDiff π` of a node potential
`π : V → L`, assigning `π v - π u` to each arrow `e : Q u v`. -/
def potentialDiff [Sub L] (π : V → L) : Assignment Q L := fun u v _ ↦ π v - π u

/-- Definitional unfolding of `TauCeti.potentialDiff`. -/
theorem potentialDiff_def [Sub L] (π : V → L) :
    potentialDiff (Q := Q) π = fun u v _ ↦ π v - π u := rfl

/-- Evaluation of `potentialDiff π` on an arrow `e : Q u v`. -/
@[simp, grind =] theorem potentialDiff_apply [Sub L] (π : V → L) {u v : V} (e : Q u v) :
    potentialDiff π e = π v - π u := rfl

/-- The coboundary of the zero potential is `0`. -/
@[simp, grind =] theorem potentialDiff_zero [AddGroup L] :
    potentialDiff (Q := Q) (0 : V → L) = 0 := by funext u v e; simp

/-- `TauCeti.potentialDiff` preserves pointwise addition of node potentials. -/
@[simp, grind =] theorem potentialDiff_add [AddCommGroup L] (π₁ π₂ : V → L) :
    potentialDiff (Q := Q) (π₁ + π₂) = potentialDiff π₁ + potentialDiff π₂ := by
  funext u v e; simp only [potentialDiff_apply, Pi.add_apply]; abel

/-- `TauCeti.potentialDiff` commutes with pointwise negation of node potentials. -/
@[simp, grind =] theorem potentialDiff_neg [AddCommGroup L] (π : V → L) :
    potentialDiff (Q := Q) (-π) = -potentialDiff π := by
  funext u v e; simp only [potentialDiff_apply, Pi.neg_apply]; abel

/-- `TauCeti.potentialDiff` preserves pointwise subtraction of node potentials. -/
@[simp, grind =] theorem potentialDiff_sub [AddCommGroup L] (π₁ π₂ : V → L) :
    potentialDiff (Q := Q) (π₁ - π₂) = potentialDiff π₁ - potentialDiff π₂ := by
  funext u v e; simp only [potentialDiff_apply, Pi.sub_apply]; abel

/-- Every constant potential has zero coboundary. -/
theorem potentialDiff_const [AddGroup L] (x : L) :
    potentialDiff (Q := Q) (fun _ ↦ x) = 0 := by funext u v e; simp

/-- The *reduced cost* `c.reducedCost π` of an arrow cost `c` with respect to a node potential
`π : V → L`, assigning `c e + π u - π v` to each arrow `e : Q u v`. -/
def Assignment.reducedCost [AddGroup L] (c : Assignment Q L) (π : V → L) : Assignment Q L :=
  fun u v e ↦ c e + π u - π v

/-- Definitional unfolding of `TauCeti.Assignment.reducedCost`. -/
theorem Assignment.reducedCost_def [AddGroup L] (c : Assignment Q L) (π : V → L) :
    c.reducedCost π = fun u v e ↦ c e + π u - π v := rfl

/-- Evaluation of `c.reducedCost π` on an arrow `e : Q u v`. -/
@[simp, grind =] theorem Assignment.reducedCost_apply [AddGroup L] (c : Assignment Q L) (π : V → L)
    {u v : V} (e : Q u v) : c.reducedCost π e = c e + π u - π v := rfl

/-- Over an additive abelian group `L`, the reduced cost equals `c - potentialDiff π`. -/
theorem Assignment.reducedCost_eq_sub_potentialDiff [AddCommGroup L] (c : Assignment Q L)
    (π : V → L) : c.reducedCost π = c - potentialDiff π := by
  funext u v e; simp only [Assignment.reducedCost_apply, Pi.sub_apply, potentialDiff_apply]; abel

/-- Reweighting by the zero potential leaves `c` unchanged. -/
@[simp, grind =] theorem Assignment.reducedCost_zero_right [AddGroup L] (c : Assignment Q L) :
    c.reducedCost 0 = c := by funext u v e; simp

/-- Iterated reduced-cost reweighting composes by adding node potentials. -/
@[simp, grind =] theorem Assignment.reducedCost_add_right [AddCommGroup L] (c : Assignment Q L)
    (π₁ π₂ : V → L) : (c.reducedCost π₁).reducedCost π₂ = c.reducedCost (π₁ + π₂) := by
  funext u v e; simp only [Assignment.reducedCost_apply, Pi.add_apply]; abel

/-- **Walk coboundary telescoping.** Along any walk `p` from `u` to `v`, `potentialDiff π` sums to
`π v - π u`. -/
@[simp, grind =] theorem walkCost_potentialDiff [AddCommGroup L] (π : V → L) {u v : V}
    (p : ArrowWalk Q u v) : walkCost (potentialDiff π) p = π v - π u := by
  induction p with
  | nil => simp
  | cons p e ih =>
    change walkCost (potentialDiff π) (ArrowWalk.cons p e) = _
    rw [walkCost_cons, ih, potentialDiff_apply]; abel

/-- Along any closed walk `p` at `u`, the coboundary `potentialDiff π` has zero walk cost. -/
theorem walkCost_potentialDiff_self [AddCommGroup L] (π : V → L) {u : V} (p : ArrowWalk Q u u) :
    walkCost (potentialDiff π) p = 0 := by rw [walkCost_potentialDiff, sub_self]

/-- **Walk reduced-cost telescoping.** Along any walk `p` from `u` to `v`, reduced costs sum to
`walkCost c p + π u - π v`. -/
@[simp, grind =] theorem walkCost_reducedCost [AddCommGroup L] (c : Assignment Q L) (π : V → L)
    {u v : V} (p : ArrowWalk Q u v) :
    walkCost (c.reducedCost π) p = walkCost c p + π u - π v := by
  rw [Assignment.reducedCost_eq_sub_potentialDiff, walkCost_sub, walkCost_potentialDiff]; abel

/-- Along any closed walk `p` at `u`, potential reweighting preserves walk cost. -/
theorem walkCost_reducedCost_self [AddCommGroup L] (c : Assignment Q L) (π : V → L) {u : V}
    (p : ArrowWalk Q u u) : walkCost (c.reducedCost π) p = walkCost c p := by
  rw [walkCost_reducedCost]; abel

/-- Taking residual costs commutes with coboundary formation: `(dπ)^res = dπ` on `ResidualHom Q`. -/
@[simp, grind =] theorem residualCost_potentialDiff [AddGroup L] (π : V → L) :
    residualCost (potentialDiff (Q := Q) π) = potentialDiff (Q := ResidualHom Q) π := by
  funext u v a; rcases a with e | e <;> simp

/-- Taking residual costs commutes with reduced-cost reweighting: `(c^π)^res = (c^res)^π`. -/
@[simp, grind =] theorem residualCost_reducedCost [AddCommGroup L] (c : Assignment Q L)
    (π : V → L) : residualCost (c.reducedCost π) = (residualCost c).reducedCost π := by
  funext u v a; rcases a with e | e; · simp
  simp only [residualCost_inr, Assignment.reducedCost_apply]; abel

section DiscreteStokes
variable [Fintype V] [∀ u v, Fintype (Q u v)] [Ring K] [AddCommGroup L] [Module K L]

/-- **Discrete Stokes identity.** Pairing `potentialDiff π` with `f` equals
`∑ v, excessAt f v • π v`. -/
theorem assignmentCost_potentialDiff (π : V → L) (f : Assignment Q K) :
    assignmentCost (potentialDiff π) f = ∑ v : V, excessAt f v • π v := by
  simp only [assignmentCost_def, potentialDiff_apply, smul_sub, sum_sub_distrib,
    excessAt_def, sub_smul]
  congr 1
  · rw [sum_comm]; exact sum_congr rfl fun v _ ↦ by simp [sum_smul]
  · exact sum_congr rfl fun u _ ↦ by simp [sum_smul]

/-- **Reduced-cost pairing identity.** Pairing `c.reducedCost π` with `f` subtracts
`∑ v, excessAt f v • π v` from `assignmentCost c f`. -/
theorem assignmentCost_reducedCost (c : Assignment Q L) (π : V → L) (f : Assignment Q K) :
    assignmentCost (c.reducedCost π) f =
      assignmentCost c f - ∑ v : V, excessAt f v • π v := by
  rw [Assignment.reducedCost_eq_sub_potentialDiff, assignmentCost_sub_left,
    assignmentCost_potentialDiff]

/-- **Circulation--coboundary orthogonality.** Every circulation pairs to zero against every
coboundary `potentialDiff π`. -/
theorem IsCirculation.assignmentCost_potentialDiff_eq_zero {f : Assignment Q K}
    (hf : IsCirculation f) (π : V → L) : assignmentCost (potentialDiff π) f = 0 := by
  rw [assignmentCost_potentialDiff]
  exact sum_eq_zero fun v _ ↦ by rw [(isCirculation_iff f).mp hf v, zero_smul]

/-- Potential reweighting leaves the total cost of every circulation invariant. -/
theorem IsCirculation.assignmentCost_reducedCost_eq {f : Assignment Q K}
    (hf : IsCirculation f) (c : Assignment Q L) (π : V → L) :
    assignmentCost (c.reducedCost π) f = assignmentCost c f := by
  rw [Assignment.reducedCost_eq_sub_potentialDiff, assignmentCost_sub_left,
    hf.assignmentCost_potentialDiff_eq_zero, sub_zero]

/-- **Equal-excess reduced-cost invariance.** Two assignments `f` and `g` with equal vertex
excesses have identical cost differences under `c.reducedCost π` and under `c`. -/
theorem assignmentCost_reducedCost_sub_eq_of_excessAt_eq (c : Assignment Q L) (π : V → L)
    {f g : Assignment Q K} (hfg : excessAt f = excessAt g) :
    assignmentCost (c.reducedCost π) f - assignmentCost (c.reducedCost π) g =
      assignmentCost c f - assignmentCost c g := by
  rw [assignmentCost_reducedCost, assignmentCost_reducedCost, hfg]; abel

end DiscreteStokes

/-- **Exact coboundary characterization of circulations.** Over a ring `K` with unity, `f` is a
circulation if and only if `assignmentCost (potentialDiff π) f = 0` for every `π : V → K`. -/
theorem isCirculation_iff_forall_assignmentCost_potentialDiff_eq_zero
    [Fintype V] [∀ u v, Fintype (Q u v)] [Ring K] (f : Assignment Q K) :
    IsCirculation f ↔ ∀ π : V → K, assignmentCost (potentialDiff π) f = 0 := by
  classical
  refine ⟨fun hf π ↦ hf.assignmentCost_potentialDiff_eq_zero π,
    fun h ↦ (isCirculation_iff f).mpr fun v₀ ↦ ?_⟩
  have hv₀ := h fun v ↦ if v = v₀ then (1 : K) else 0
  rw [assignmentCost_potentialDiff] at hv₀
  simpa [smul_ite] using hv₀

end PotentialAndStokes

/-! ### Exact tensions and residual zero-cycle characterization -/

section Tensions

variable {V : Type u} {Q : V → V → Type v} {L : Type z}

/-- An arrow assignment `δ` on `Q` is a *tension* (or *exact coboundary*) if `δ = potentialDiff π`
for some node potential `π : V → L`. -/
def IsTension [Sub L] (δ : Assignment Q L) : Prop := ∃ π : V → L, δ = potentialDiff π

/-- Definitional unfolding of `TauCeti.IsTension`. -/
theorem isTension_def [Sub L] (δ : Assignment Q L) :
    IsTension δ = ∃ π : V → L, δ = potentialDiff π := rfl

/-- Characterization of `TauCeti.IsTension` via existence of a node potential. -/
@[simp, grind =] theorem isTension_iff [Sub L] {δ : Assignment Q L} :
    IsTension δ ↔ ∃ π : V → L, δ = potentialDiff π := Iff.rfl

/-- Every coboundary `potentialDiff π` is a tension. -/
theorem isTension_potentialDiff [Sub L] (π : V → L) :
    IsTension (potentialDiff (Q := Q) π) := ⟨π, rfl⟩

/-- The zero assignment is a tension. -/
theorem isTension_zero [AddGroup L] : IsTension (0 : Assignment Q L) := ⟨0, potentialDiff_zero.symm⟩

/-- Pointwise addition of two tensions is a tension. -/
theorem IsTension.add [AddCommGroup L] {δ₁ δ₂ : Assignment Q L}
    (h₁ : IsTension δ₁) (h₂ : IsTension δ₂) : IsTension (δ₁ + δ₂) := by
  rcases h₁, h₂ with ⟨⟨π₁, rfl⟩, ⟨π₂, rfl⟩⟩; exact ⟨π₁ + π₂, (potentialDiff_add π₁ π₂).symm⟩

/-- Pointwise negation of a tension is a tension. -/
theorem IsTension.neg [AddCommGroup L] {δ : Assignment Q L} (h : IsTension δ) : IsTension (-δ) := by
  rcases h with ⟨π, rfl⟩; exact ⟨-π, (potentialDiff_neg π).symm⟩

/-- Pointwise difference of two tensions is a tension. -/
theorem IsTension.sub [AddCommGroup L] {δ₁ δ₂ : Assignment Q L}
    (h₁ : IsTension δ₁) (h₂ : IsTension δ₂) : IsTension (δ₁ - δ₂) := by
  rcases h₁, h₂ with ⟨⟨π₁, rfl⟩, ⟨π₂, rfl⟩⟩; exact ⟨π₁ - π₂, (potentialDiff_sub π₁ π₂).symm⟩

/-- Reversal of a residual arrow in `ResidualHom Q`, exchanging `Sum.inl` and `Sum.inr`. -/
def ResidualHom.symm {u v : V} (a : ResidualHom Q u v) : ResidualHom Q v u := a.swap

/-- Definitional unfolding of `TauCeti.ResidualHom.symm`. -/
theorem ResidualHom.symm_def {u v : V} (a : ResidualHom Q u v) :
    ResidualHom.symm a = a.swap := rfl

/-- Reversing a forward residual arrow `Sum.inl e` yields its reverse copy `Sum.inr e`. -/
@[simp, grind =] theorem ResidualHom.symm_inl {u v : V} (e : Q u v) :
    ResidualHom.symm (Sum.inl e : ResidualHom Q u v) = Sum.inr e := rfl

/-- Reversing a reverse residual arrow `Sum.inr e` yields its forward copy `Sum.inl e`. -/
@[simp, grind =] theorem ResidualHom.symm_inr {u v : V} (e : Q v u) :
    ResidualHom.symm (Sum.inr e : ResidualHom Q u v) = Sum.inl e := rfl

/-- `TauCeti.ResidualHom.symm` is an involution. -/
@[simp, grind =] theorem ResidualHom.symm_symm {u v : V} (a : ResidualHom Q u v) :
    ResidualHom.symm (ResidualHom.symm a) = a := Sum.swap_swap a

/-- Reversing a residual arrow negates its signed residual cost. -/
@[simp, grind =] theorem residualCost_symm [InvolutiveNeg L] (c : Assignment Q L) {u v : V}
    (a : ResidualHom Q u v) : residualCost c (ResidualHom.symm a) = -residualCost c a := by
  rcases a with e | e <;> simp

/-- Reversal of a directed walk in `ResidualHom Q`, reversing the order of steps and replacing each
residual arrow by its opposite `ResidualHom.symm`. -/
def ArrowWalk.reverseResidual {u : V} :
    ∀ {v : V}, ArrowWalk (ResidualHom Q) u v → ArrowWalk (ResidualHom Q) v u
  | _, @Quiver.Path.nil _ .(_) _ => ArrowWalk.nil u
  | _, @Quiver.Path.cons _ .(_) _ _ v p a =>
      (ArrowWalk.cons (ArrowWalk.nil v) (ResidualHom.symm a)).comp (ArrowWalk.reverseResidual p)

/-- Reversing the empty residual walk at `u` yields the empty walk at `u`. -/
@[simp, grind =] theorem ArrowWalk.reverseResidual_nil (u : V) :
    ArrowWalk.reverseResidual (ArrowWalk.nil u : ArrowWalk (ResidualHom Q) u u) = ArrowWalk.nil u :=
  rfl

/-- Reversing `p.cons a` prepends `ResidualHom.symm a` to `ArrowWalk.reverseResidual p`. -/
@[simp, grind =] theorem ArrowWalk.reverseResidual_cons {u w v : V}
    (p : ArrowWalk (ResidualHom Q) u w) (a : ResidualHom Q w v) :
    ArrowWalk.reverseResidual (p.cons a) =
      ((ArrowWalk.nil v).cons (ResidualHom.symm a)).comp (ArrowWalk.reverseResidual p) := rfl

/-- Reversing a concatenation of residual walks reverses the order of factors. -/
@[simp, grind =] theorem ArrowWalk.reverseResidual_comp {u w v : V}
    (p₁ : ArrowWalk (ResidualHom Q) u w) (p₂ : ArrowWalk (ResidualHom Q) w v) :
    ArrowWalk.reverseResidual (p₁.comp p₂) =
      (ArrowWalk.reverseResidual p₂).comp (ArrowWalk.reverseResidual p₁) := by
  induction p₂ with
  | nil =>
    change ArrowWalk.reverseResidual p₁ = (ArrowWalk.nil w).comp (ArrowWalk.reverseResidual p₁)
    exact (@Quiver.Path.nil_comp V ⟨ResidualHom Q⟩ w u (ArrowWalk.reverseResidual p₁)).symm
  | @cons x y p₂ a ih =>
    change ArrowWalk.reverseResidual ((p₁.comp p₂).cons a) =
      (ArrowWalk.reverseResidual (ArrowWalk.cons p₂ a)).comp (ArrowWalk.reverseResidual p₁)
    rw [ArrowWalk.reverseResidual_cons, ArrowWalk.reverseResidual_cons, ih]
    exact (@Quiver.Path.comp_assoc V ⟨ResidualHom Q⟩ y x w u
      ((ArrowWalk.nil y).cons (ResidualHom.symm a))
      (ArrowWalk.reverseResidual p₂) (ArrowWalk.reverseResidual p₁)).symm

/-- Reversing a residual walk negates its signed residual cost. -/
@[simp, grind =] theorem walkCost_residualCost_reverseResidual [AddCommGroup L]
    (δ : Assignment Q L) {u v : V} (p : ArrowWalk (ResidualHom Q) u v) :
    walkCost (residualCost δ) (ArrowWalk.reverseResidual p) = -walkCost (residualCost δ) p := by
  induction p with
  | nil => simp
  | cons p a ih =>
    change walkCost (residualCost δ) (ArrowWalk.reverseResidual (ArrowWalk.cons p a)) =
      -walkCost (residualCost δ) (ArrowWalk.cons p a)
    rw [ArrowWalk.reverseResidual_cons, walkCost_comp, walkCost_cons, walkCost_nil, zero_add,
      ih, walkCost_cons, residualCost_symm]; abel

private lemma walkCost_cast_source [AddCommMonoid L] (c : Assignment Q L) {x x' y : V}
    (hx : x = x') (p : ArrowWalk Q x y) :
    walkCost c (hx ▸ p : ArrowWalk Q x' y) = walkCost c p := by subst hx; rfl

private lemma residualReachable_equivalence (Q : V → V → Type v) :
    Equivalence (fun x y : V ↦ Nonempty (ArrowWalk (ResidualHom Q) x y)) :=
  ⟨fun x ↦ ⟨ArrowWalk.nil x⟩, fun ⟨p⟩ ↦ ⟨ArrowWalk.reverseResidual p⟩,
   fun ⟨p₁⟩ ⟨p₂⟩ ↦ ⟨p₁.comp p₂⟩⟩

/-- **Closed-walk characterization of network tensions.** Over any vertex type `V` and additive
abelian group `L`, an assignment `δ` is a tension if and only if every closed walk in
`ResidualHom Q` has zero signed residual walk cost. -/
theorem isTension_iff_forall_closed_residual_walkCost_eq_zero [AddCommGroup L]
    {δ : Assignment Q L} :
    IsTension δ ↔
      ∀ (v : V) (p : ArrowWalk (ResidualHom Q) v v), walkCost (residualCost δ) p = 0 := by
  refine ⟨?_, fun hclosed ↦ ?_⟩
  · rintro ⟨π, rfl⟩ v p
    rw [residualCost_potentialDiff, walkCost_potentialDiff_self]
  · let s : Setoid V := ⟨_, residualReachable_equivalence Q⟩
    let base : Quotient s → V := Quotient.out
    have hreach (v : V) : Nonempty (ArrowWalk (ResidualHom Q) (base (Quotient.mk s v)) v) :=
      Quotient.exact (Quotient.out_eq (Quotient.mk s v))
    let p_of (v : V) : ArrowWalk (ResidualHom Q) (base (Quotient.mk s v)) v := (hreach v).some
    refine ⟨fun v ↦ walkCost (residualCost δ) (p_of v), ?_⟩
    funext u v e
    have hbase : base (Quotient.mk s u) = base (Quotient.mk s v) :=
      congrArg base (Quotient.sound ⟨(ArrowWalk.nil u).cons (Sum.inl e)⟩)
    let p_u : ArrowWalk (ResidualHom Q) (base (Quotient.mk s v)) u := hbase ▸ p_of u
    have hpu_cost : walkCost (residualCost δ) p_u = walkCost (residualCost δ) (p_of u) :=
      walkCost_cast_source (residualCost δ) hbase (p_of u)
    have hzero := hclosed (base (Quotient.mk s v))
      ((p_u.cons (Sum.inl e)).comp (ArrowWalk.reverseResidual (p_of v)))
    rw [walkCost_comp, walkCost_cons, hpu_cost, residualCost_inl,
      walkCost_residualCost_reverseResidual] at hzero
    rw [potentialDiff_apply, ← sub_eq_zero]
    calc δ e - (walkCost (residualCost δ) (p_of v) - walkCost (residualCost δ) (p_of u))
        = walkCost (residualCost δ) (p_of u) + δ e + -walkCost (residualCost δ) (p_of v) := by abel
      _ = 0 := hzero

/-- Every directed walk `p : ArrowWalk Q u v` that is not a simple path splits at a repeated
vertex `w` as `(p₁.comp q).comp p₂` for a closed directed walk `q : ArrowWalk Q w w` of positive
length. -/
theorem ArrowWalk.exists_closed_split_of_not_isPath {u v : V} {p : ArrowWalk Q u v}
    (hnp : ¬ p.IsPath) :
    ∃ (w : V) (p₁ : ArrowWalk Q u w) (q : ArrowWalk Q w w) (p₂ : ArrowWalk Q w v),
      p = (p₁.comp q).comp p₂ ∧ 0 < q.length := by
  rw [ArrowWalk.isPath_def, List.nodup_iff_injective_get] at hnp
  simp only [Function.Injective, not_forall] at hnp
  rcases hnp with ⟨i₀, j₀, hij_eq, hij_ne⟩
  obtain ⟨i, j, hi, hj, hij, hveq⟩ :
      ∃ (i j : ℕ) (_ : i < p.vertices.length) (_ : j < p.vertices.length),
        i < j ∧ p.vertices[i] = p.vertices[j] :=
    (Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hij_ne)).elim
      (fun h ↦ ⟨i₀.val, j₀.val, i₀.isLt, j₀.isLt, h, hij_eq⟩)
      (fun h ↦ ⟨j₀.val, i₀.val, j₀.isLt, i₀.isLt, h, hij_eq.symm⟩)
  obtain ⟨w, p_j, p₂, hp_split, hp_j_len, hw⟩ :=
    @Quiver.Path.exists_eq_comp_and_length_eq_of_lt_length V ⟨Q⟩ u v p j hj
  change ArrowWalk Q u w at p_j; change ArrowWalk Q w v at p₂
  change p = p_j.comp p₂ at hp_split; change p_j.length = j at hp_j_len
  have hvl : p_j.vertices.length = j + 1 :=
    (@Quiver.Path.vertices_length V ⟨Q⟩ u w p_j).trans (congrArg (· + 1) hp_j_len)
  have hi_pj : i < p_j.vertices.length := by omega
  obtain ⟨w', p₁, q, hpj_split, hp₁_len, hw'⟩ :=
    @Quiver.Path.exists_eq_comp_and_length_eq_of_lt_length V ⟨Q⟩ u w p_j i hi_pj
  change ArrowWalk Q u w' at p₁; change ArrowWalk Q w' w at q
  change p_j = p₁.comp q at hpj_split; change p₁.length = i at hp₁_len
  have hi_dl : i < p_j.vertices.dropLast.length := by rw [List.length_dropLast, hvl]; exact hij
  have hcomp_v : p.vertices = p_j.vertices.dropLast ++ p₂.vertices := by
    rw [hp_split, ArrowWalk.vertices_comp]
  have hvi : p.vertices[i] = p_j.vertices[i] := by
    calc p.vertices[i] = (p_j.vertices.dropLast ++ p₂.vertices)[i]'(hcomp_v ▸ hi) := by congr 1
      _ = p_j.vertices[i] := by rw [List.getElem_append_left hi_dl, List.getElem_dropLast hi_dl]
  obtain rfl : w' = w := by rw [hw', ← hvi, hveq, ← hw]
  have hlen_add : j = i + q.length :=
    hp_j_len.symm.trans ((congrArg ArrowWalk.length hpj_split).trans
      ((@Quiver.Path.length_comp V ⟨Q⟩ u w' p₁ w' q).trans (congrArg (· + q.length) hp₁_len)))
  exact ⟨w', p₁, q, p₂, by rw [hp_split, hpj_split], by omega⟩

/-- If an `AddCommMonoid`-valued cost assignment vanishes on every simple directed cycle, then it
vanishes on every closed directed walk. -/
theorem walkCost_eq_zero_of_forall_isCycle_eq_zero [AddCommMonoid L] {c : Assignment Q L}
    (hcyc : ∀ (w : V) (γ : ArrowWalk Q w w), γ.IsCycle → walkCost c γ = 0)
    (v : V) (p : ArrowWalk Q v v) : walkCost c p = 0 := by
  induction hn : p.length using Nat.strong_induction_on generalizing v with
  | _ n ih =>
    cases p with
    | nil => exact walkCost_nil c v
    | @cons u _ q e =>
      change walkCost c (ArrowWalk.cons q e) = 0
      change ArrowWalk.length (ArrowWalk.cons q e) = n at hn
      change ArrowWalk Q v u at q; change Q u v at e
      by_cases hqp : q.IsPath
      · exact hcyc v (q.cons e) (hqp.isCycle_cons e)
      · obtain ⟨w, q₁, loop, q₂, hq_eq, hloop_pos⟩ :=
          ArrowWalk.exists_closed_split_of_not_isPath hqp
        have hlen_q : q.length = q₁.length + loop.length + q₂.length :=
          (congrArg ArrowWalk.length hq_eq).trans
            ((@Quiver.Path.length_comp V ⟨Q⟩ v w (q₁.comp loop) u q₂).trans
              (congrArg (· + q₂.length) (@Quiver.Path.length_comp V ⟨Q⟩ v w q₁ w loop)))
        have hlen_cons : (q.cons e).length = q.length + 1 := rfl
        have hrem_len : ((q₁.comp q₂).cons e).length = q₁.length + q₂.length + 1 :=
          congrArg (· + 1) (@Quiver.Path.length_comp V ⟨Q⟩ v w q₁ u q₂)
        have hloop0 : walkCost c loop = 0 := ih _ (by omega) w loop rfl
        have hrem0 : walkCost c ((q₁.comp q₂).cons e) = 0 :=
          ih _ (by omega) v ((q₁.comp q₂).cons e) rfl
        rw [hq_eq, walkCost_cons, walkCost_comp, walkCost_comp, hloop0, add_zero]
        rw [walkCost_cons, walkCost_comp] at hrem0
        exact hrem0

/-- **Simple-cycle characterization of network tensions.** An assignment `δ` is a tension if and
only if every simple directed cycle in `ResidualHom Q` has zero signed residual walk cost. -/
theorem isTension_iff_forall_isCycle_residual_walkCost_eq_zero [AddCommGroup L]
    {δ : Assignment Q L} :
    IsTension δ ↔ ∀ (v : V) (c : ArrowWalk (ResidualHom Q) v v),
      c.IsCycle → walkCost (residualCost δ) c = 0 :=
  isTension_iff_forall_closed_residual_walkCost_eq_zero.trans
    ⟨fun h v c _ ↦ h v c, walkCost_eq_zero_of_forall_isCycle_eq_zero⟩

/-- **Three-way zero-cycle characterization of network tensions (`List.TFAE`).** For an
`AddCommGroup`-valued assignment `δ`, being a tension, having zero signed residual cost on all
closed residual walks, and having zero signed residual cost on all simple directed residual cycles
are equivalent. -/
theorem isTension_tfae [AddCommGroup L] (δ : Assignment Q L) :
    [IsTension δ,
     ∀ (v : V) (p : ArrowWalk (ResidualHom Q) v v), walkCost (residualCost δ) p = 0,
     ∀ (v : V) (c : ArrowWalk (ResidualHom Q) v v),
       c.IsCycle → walkCost (residualCost δ) c = 0].TFAE := by
  tfae_have 1 ↔ 2 := isTension_iff_forall_closed_residual_walkCost_eq_zero
  tfae_have 2 ↔ 3 := ⟨fun h v c _ ↦ h v c, walkCost_eq_zero_of_forall_isCycle_eq_zero⟩
  tfae_finish

end Tensions

/-! ### Minty's three-color arc-painting lemma -/

section MintyPainting

/-- The three arc colors `{black, red, green}` in Minty's painting lemma. -/
inductive MintyColor : Type
  | /-- Black arc: forbidden in both forward and reverse directions. -/ black
  | /-- Red arc: traversable forward, forbidden in reverse. -/ red
  | /-- Green arc: traversable in both forward and reverse directions. -/ green
  deriving DecidableEq, Repr

/-- Explicit three-element `Fintype` instance on `TauCeti.MintyColor`. -/
instance instFintypeMintyColor : Fintype MintyColor :=
  ⟨{.black, .red, .green}, fun c ↦ by cases c <;> simp⟩

variable {V : Type u} {Q : V → V → Type v}

/-- A residual arrow in `ResidualHom Q` is compatible with `χ` if it is a forward copy of a red or
green arrow, or a reverse copy of a green arrow. -/
def IsMintyCompatibleStep (χ : Assignment Q MintyColor) {u v : V} : ResidualHom Q u v → Prop
  | .inl e => χ e = .red ∨ χ e = .green
  | .inr e => χ e = .green

/-- Definitional unfolding of `TauCeti.IsMintyCompatibleStep`. -/
theorem isMintyCompatibleStep_def (χ : Assignment Q MintyColor) {u v : V} (a : ResidualHom Q u v) :
    IsMintyCompatibleStep χ a =
      (match a with | .inl e => χ e = .red ∨ χ e = .green | .inr e => χ e = .green) := rfl

/-- A forward residual arrow `Sum.inl e` is `χ`-compatible iff `e` is red or green. -/
@[simp, grind =] theorem isMintyCompatibleStep_inl (χ : Assignment Q MintyColor) {u v : V}
    (e : Q u v) :
    IsMintyCompatibleStep χ (Sum.inl e : ResidualHom Q u v) ↔ χ e = .red ∨ χ e = .green := Iff.rfl

/-- A reverse residual arrow `Sum.inr e` is `χ`-compatible iff `e` is green. -/
@[simp, grind =] theorem isMintyCompatibleStep_inr (χ : Assignment Q MintyColor) {u v : V}
    (e : Q v u) : IsMintyCompatibleStep χ (Sum.inr e : ResidualHom Q u v) ↔ χ e = .green := Iff.rfl

/-- The arrow family of `χ`-compatible residual steps between vertices `u` and `v`. -/
abbrev MintyCompatibleHom (χ : Assignment Q MintyColor) (u v : V) : Type v :=
  {a : ResidualHom Q u v // IsMintyCompatibleStep χ a}

/-- A compatible Minty cycle through `e₀ : Q s₀ t₀` exists when there is a directed walk of
`χ`-compatible residual arrows from `t₀` back to `s₀`. -/
def HasMintyCycle (χ : Assignment Q MintyColor) {s₀ t₀ : V} : Q s₀ t₀ → Prop :=
  fun _ ↦ Nonempty (ArrowWalk (MintyCompatibleHom χ) t₀ s₀)

/-- Definitional unfolding of `TauCeti.HasMintyCycle`. -/
theorem hasMintyCycle_def (χ : Assignment Q MintyColor) {s₀ t₀ : V} (e₀ : Q s₀ t₀) :
    HasMintyCycle χ e₀ = Nonempty (ArrowWalk (MintyCompatibleHom χ) t₀ s₀) := rfl

/-- Characterization of `TauCeti.HasMintyCycle` via `MintyCompatibleHom` walks. -/
@[simp, grind =] theorem hasMintyCycle_iff (χ : Assignment Q MintyColor) {s₀ t₀ : V}
    (e₀ : Q s₀ t₀) :
    HasMintyCycle χ e₀ ↔ Nonempty (ArrowWalk (MintyCompatibleHom χ) t₀ s₀) := Iff.rfl

/-- `HasMintyCycle χ e₀` is witnessed by a simple directed path in `MintyCompatibleHom χ` from
`t₀` to `s₀`. -/
theorem hasMintyCycle_iff_exists_isPath (χ : Assignment Q MintyColor) {s₀ t₀ : V} (e₀ : Q s₀ t₀) :
    HasMintyCycle χ e₀ ↔ ∃ p : ArrowWalk (MintyCompatibleHom χ) t₀ s₀, p.IsPath :=
  ⟨fun ⟨p⟩ ↦ let ⟨p', hp', _⟩ := p.exists_isPath_arrows_subset; ⟨p', hp'⟩, fun ⟨p, _⟩ ↦ ⟨p⟩⟩

/-- `HasMintyCycle χ e₀` is equivalent to the existence of a simple directed path in
`ResidualHom Q` from `t₀` to `s₀` whose traversed arrows are all `χ`-compatible. -/
theorem hasMintyCycle_iff_exists_residual_isPath (χ : Assignment Q MintyColor) {s₀ t₀ : V}
    (e₀ : Q s₀ t₀) :
    HasMintyCycle χ e₀ ↔
      ∃ p : ArrowWalk (ResidualHom Q) t₀ s₀,
        p.IsPath ∧ ∀ a ∈ p.arrows, IsMintyCompatibleStep χ a.2.2 := by
  rw [hasMintyCycle_iff]
  constructor
  · rintro ⟨p⟩
    let φ := @Prefunctor.mk V ⟨MintyCompatibleHom χ⟩ V ⟨ResidualHom Q⟩ id fun a ↦ a.val
    let q : ArrowWalk (ResidualHom Q) t₀ s₀ :=
      @Prefunctor.mapPath V ⟨MintyCompatibleHom χ⟩ V ⟨ResidualHom Q⟩ φ t₀ s₀ p
    have hq : ∀ a ∈ q.arrows, IsMintyCompatibleStep χ a.2.2 := by
      clear e₀; induction p with
      | nil => simp [q]
      | cons p a ih =>
        intro b hb
        change b ∈ (ArrowWalk.cons (@Prefunctor.mapPath V ⟨MintyCompatibleHom χ⟩ V
          ⟨ResidualHom Q⟩ φ _ _ p) a.val).arrows at hb
        rw [ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton] at hb
        exact hb.elim (ih b) fun h ↦ h ▸ a.property
    obtain ⟨q', hq'p, hsub⟩ := q.exists_isPath_arrows_subset
    exact ⟨q', hq'p, fun a ha ↦ hq a (hsub ha)⟩
  · rintro ⟨p, -, hp⟩; refine ⟨?_⟩; clear e₀
    induction p with
    | nil => exact ArrowWalk.nil t₀
    | cons p a ih =>
      change ∀ b ∈ (ArrowWalk.cons p a).arrows, IsMintyCompatibleStep χ b.2.2 at hp
      simp only [ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton] at hp
      exact (ih fun b hb ↦ hp b (.inl hb)).cons ⟨a, hp _ (.inr rfl)⟩

/-- A finite vertex set `S : Finset V` is a *compatible Minty cut* separating `e₀ : Q s₀ t₀` if
`s₀ ∈ S`, `t₀ ∉ S`, no green arrow crosses `S`, and no red arrow enters `S`. -/
def IsMintyCut (χ : Assignment Q MintyColor) {s₀ t₀ : V} : Q s₀ t₀ → Finset V → Prop :=
  fun _ S ↦ s₀ ∈ S ∧ t₀ ∉ S ∧
    (∀ ⦃u v : V⦄ (e : Q u v), χ e = .green → (u ∈ S ↔ v ∈ S)) ∧
    (∀ ⦃u v : V⦄ (e : Q u v), u ∉ S → v ∈ S → χ e ≠ .red)

/-- Definitional unfolding of `TauCeti.IsMintyCut`. -/
theorem isMintyCut_def (χ : Assignment Q MintyColor) {s₀ t₀ : V} (e₀ : Q s₀ t₀) (S : Finset V) :
    IsMintyCut χ e₀ S = (s₀ ∈ S ∧ t₀ ∉ S ∧
      (∀ ⦃u v : V⦄ (e : Q u v), χ e = .green → (u ∈ S ↔ v ∈ S)) ∧
      ∀ ⦃u v : V⦄ (e : Q u v), u ∉ S → v ∈ S → χ e ≠ .red) := rfl

/-- Characterization of `TauCeti.IsMintyCut` by separation and color-crossing constraints. -/
@[simp, grind =] theorem isMintyCut_iff (χ : Assignment Q MintyColor) {s₀ t₀ : V} (e₀ : Q s₀ t₀)
    (S : Finset V) : IsMintyCut χ e₀ S ↔ s₀ ∈ S ∧ t₀ ∉ S ∧
      (∀ ⦃u v : V⦄ (e : Q u v), χ e = .green → (u ∈ S ↔ v ∈ S)) ∧
      ∀ ⦃u v : V⦄ (e : Q u v), u ∉ S → v ∈ S → χ e ≠ .red := Iff.rfl

/-- Existence of a compatible Minty cut `S : Finset V` separating `e₀ : Q s₀ t₀`. -/
def HasMintyCut (χ : Assignment Q MintyColor) {s₀ t₀ : V} (e₀ : Q s₀ t₀) : Prop :=
  ∃ S : Finset V, IsMintyCut χ e₀ S

/-- Definitional unfolding of `TauCeti.HasMintyCut`. -/
theorem hasMintyCut_def (χ : Assignment Q MintyColor) {s₀ t₀ : V} (e₀ : Q s₀ t₀) :
    HasMintyCut χ e₀ = ∃ S : Finset V, IsMintyCut χ e₀ S := rfl

/-- Characterization of `TauCeti.HasMintyCut` as existence of a `TauCeti.IsMintyCut` set. -/
@[simp, grind =] theorem hasMintyCut_iff (χ : Assignment Q MintyColor) {s₀ t₀ : V}
    (e₀ : Q s₀ t₀) : HasMintyCut χ e₀ ↔ ∃ S : Finset V, IsMintyCut χ e₀ S := Iff.rfl

/-- **Minty mutual exclusion.** No arrow `e₀` can simultaneously admit both a compatible Minty
cycle and a compatible Minty cut. -/
theorem not_hasMintyCycle_and_hasMintyCut (χ : Assignment Q MintyColor) {s₀ t₀ : V}
    (e₀ : Q s₀ t₀) : ¬ (HasMintyCycle χ e₀ ∧ HasMintyCut χ e₀) := by
  rintro ⟨⟨p⟩, S, hs₀, ht₀, hgreen, hred⟩
  suffices ∀ {w : V}, ArrowWalk (MintyCompatibleHom χ) t₀ w → w ∉ S from this p hs₀
  intro w q; induction q with
  | nil => exact ht₀
  | cons _ a ih =>
    intro hv; rcases a with ⟨e | e, ha⟩
    · exact ha.elim (hred e ih hv) fun hg ↦ ih ((hgreen e hg).mpr hv)
    · exact ih ((hgreen e ha).mp hv)

/-- **Minty existence.** On a finite vertex set `V`, every arrow `e₀ : Q s₀ t₀` admits either a
compatible Minty cycle or a compatible Minty cut. -/
theorem hasMintyCycle_or_hasMintyCut [Finite V] (χ : Assignment Q MintyColor) {s₀ t₀ : V}
    (e₀ : Q s₀ t₀) : HasMintyCycle χ e₀ ∨ HasMintyCut χ e₀ := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  by_cases hcyc : Nonempty (ArrowWalk (MintyCompatibleHom χ) t₀ s₀)
  · exact .inl hcyc
  · refine .inr ⟨Finset.univ.filter fun v ↦ ¬ Nonempty (ArrowWalk (MintyCompatibleHom χ) t₀ v),
      ?_, ?_, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hcyc
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not]; exact ⟨ArrowWalk.nil t₀⟩
    · intro u v e hge; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_iff_not]
      exact ⟨fun ⟨p⟩ ↦ ⟨p.cons ⟨Sum.inl e, .inr hge⟩⟩, fun ⟨p⟩ ↦ ⟨p.cons ⟨Sum.inr e, hge⟩⟩⟩
    · intro u v e hu hv hre
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hu hv
      exact hv ⟨hu.some.cons ⟨Sum.inl e, .inl hre⟩⟩

/-- On a finite vertex set `V`, a compatible Minty cycle through `e₀` exists iff no compatible
Minty cut separates `e₀`. -/
theorem hasMintyCycle_iff_not_hasMintyCut [Finite V] (χ : Assignment Q MintyColor) {s₀ t₀ : V}
    (e₀ : Q s₀ t₀) : HasMintyCycle χ e₀ ↔ ¬ HasMintyCut χ e₀ :=
  ⟨fun h hcut ↦ not_hasMintyCycle_and_hasMintyCut χ e₀ ⟨h, hcut⟩,
   fun h ↦ (hasMintyCycle_or_hasMintyCut χ e₀).resolve_right h⟩

/-- On a finite vertex set `V`, a compatible Minty cut separating `e₀` exists iff no compatible
Minty cycle passes through `e₀`. -/
theorem hasMintyCut_iff_not_hasMintyCycle [Finite V] (χ : Assignment Q MintyColor) {s₀ t₀ : V}
    (e₀ : Q s₀ t₀) : HasMintyCut χ e₀ ↔ ¬ HasMintyCycle χ e₀ :=
  ⟨fun h hcyc ↦ not_hasMintyCycle_and_hasMintyCut χ e₀ ⟨hcyc, h⟩,
   fun h ↦ (hasMintyCycle_or_hasMintyCut χ e₀).resolve_left h⟩

/-- **Minty's Three-Color Arc-Painting Dichotomy.** On a finite vertex set `V`, for any
three-coloring `χ` and distinguished arrow `e₀ : Q s₀ t₀`, *exactly one* of `HasMintyCycle χ e₀`
and `HasMintyCut χ e₀` holds. -/
theorem hasMintyCycle_xor_hasMintyCut [Finite V] (χ : Assignment Q MintyColor) {s₀ t₀ : V}
    (e₀ : Q s₀ t₀) : Xor (HasMintyCycle χ e₀) (HasMintyCut χ e₀) :=
  (hasMintyCycle_or_hasMintyCut χ e₀).imp
    (fun h ↦ ⟨h, fun hc ↦ not_hasMintyCycle_and_hasMintyCut χ e₀ ⟨h, hc⟩⟩)
    (fun h ↦ ⟨h, fun hc ↦ not_hasMintyCycle_and_hasMintyCut χ e₀ ⟨hc, h⟩⟩)

/-- **Simple-path refinement of Minty's Painting Lemma.** On a finite vertex set `V`, either there
exists a simple directed path of `χ`-compatible residual arrows from `t₀` to `s₀`, or there exists a
compatible Minty cut `S ⊆ V` separating `e₀`. -/
theorem exists_minty_isPath_or_isMintyCut [Finite V] (χ : Assignment Q MintyColor) {s₀ t₀ : V}
    (e₀ : Q s₀ t₀) : Xor (∃ p : ArrowWalk (ResidualHom Q) t₀ s₀,
      p.IsPath ∧ ∀ a ∈ p.arrows, IsMintyCompatibleStep χ a.2.2) (HasMintyCut χ e₀) :=
  (propext (hasMintyCycle_iff_exists_residual_isPath χ e₀)) ▸ hasMintyCycle_xor_hasMintyCut χ e₀

end MintyPainting

/-! ### Nontrivial `Fin 3` witnesses for tensions and Minty paintings -/

section Witnesses

/-- Directed `3`-cycle arrow family on `Fin 3`, with a single arrow `u → u + 1` at each vertex. -/
abbrev finThreeCycleHom (u v : Fin 3) : Type := PLift (v = u + 1)

/-- Scoped `Fintype` instance on the witness arrow family `TauCeti.finThreeCycleHom u v`. -/
scoped instance instFintypeFinThreeCycleHom (u v : Fin 3) : Fintype (finThreeCycleHom u v) :=
  if h : v = u + 1 then { elems := {⟨h⟩}, complete := fun ⟨_⟩ ↦ by simp }
  else { elems := ∅, complete := fun ⟨h'⟩ ↦ (h h').elim }

/-- Nonzero integer tension on the directed `3`-cycle generated by potential `v ↦ (v : ℤ)`. -/
def finThreeTension : Assignment finThreeCycleHom ℤ := potentialDiff fun v : Fin 3 ↦ (v : ℤ)

/-- Unit-cost integer assignment on the directed `3`-cycle, whose signed cycle sum is `3 ≠ 0`. -/
def finThreeNonTension : Assignment finThreeCycleHom ℤ := fun _ _ _ ↦ 1

/-- `finThreeTension` is a nonzero network tension on `Fin 3`. -/
theorem isTension_finThreeTension :
    IsTension finThreeTension ∧ finThreeTension (⟨rfl⟩ : finThreeCycleHom 0 1) ≠ 0 :=
  ⟨isTension_potentialDiff _, by simp [finThreeTension]⟩

/-- `finThreeNonTension` is not a tension on `Fin 3`, witnessed by the directed `3`-cycle. -/
theorem not_isTension_finThreeNonTension : ¬ IsTension finThreeNonTension := by
  rw [isTension_iff_forall_closed_residual_walkCost_eq_zero]; intro h
  let a01 : ResidualHom finThreeCycleHom 0 1 := Sum.inl ⟨rfl⟩
  let a12 : ResidualHom finThreeCycleHom 1 2 := Sum.inl ⟨rfl⟩
  let a20 : ResidualHom finThreeCycleHom 2 0 := Sum.inl ⟨rfl⟩
  have hp := h 0 ((((ArrowWalk.nil (0 : Fin 3)).cons a01).cons a12).cons a20)
  simp [a01, a12, a20, finThreeNonTension] at hp

/-- Non-vacuity witness on `Fin 3` separating `IsTension` from `¬ IsTension` over `ℤ`. -/
theorem exists_nontrivial_isTension_and_not_isTension :
    ∃ (V : Type) (_ : Fintype V) (_ : Nontrivial V) (Q : V → V → Type)
      (_ : ∀ u v, Fintype (Q u v)) (δ₁ δ₂ : Assignment Q ℤ),
      δ₁ ≠ 0 ∧ IsTension δ₁ ∧ ¬ IsTension δ₂ :=
  ⟨Fin 3, inferInstance, inferInstance, finThreeCycleHom, inferInstance,
    finThreeTension, finThreeNonTension,
    fun h0 ↦ isTension_finThreeTension.2 (by rw [h0]; rfl),
    isTension_finThreeTension.1, not_isTension_finThreeNonTension⟩

/-- All-red three-coloring of the directed `3`-cycle `0 → 1 → 2 → 0`. -/
def finThreeCyclePainting : Assignment finThreeCycleHom MintyColor := fun _ _ _ ↦ .red

/-- Three-coloring of `0 → 1 → 2 → 0` painting `0 → 1` red, `1 → 2` green, and `2 → 0` black. -/
def finThreeCutPainting : Assignment finThreeCycleHom MintyColor :=
  fun u _ _ ↦ if u = 0 then .red else if u = 1 then .green else .black

/-- Under `finThreeCyclePainting`, arrow `0 → 1` admits a compatible Minty cycle (`1 → 2 → 0`). -/
theorem hasMintyCycle_finThreeCyclePainting :
    HasMintyCycle finThreeCyclePainting (⟨rfl⟩ : finThreeCycleHom 0 1) := by
  rw [hasMintyCycle_iff]
  let s12 : MintyCompatibleHom finThreeCyclePainting 1 2 := ⟨Sum.inl ⟨rfl⟩, .inl rfl⟩
  let s20 : MintyCompatibleHom finThreeCyclePainting 2 0 := ⟨Sum.inl ⟨rfl⟩, .inl rfl⟩
  exact ⟨((ArrowWalk.nil (1 : Fin 3)).cons s12).cons s20⟩

/-- Under `finThreeCutPainting`, `{0}` is a compatible Minty cut separating arrow `0 → 1`. -/
theorem hasMintyCut_finThreeCutPainting :
    HasMintyCut finThreeCutPainting (⟨rfl⟩ : finThreeCycleHom 0 1) := by
  refine ⟨{0}, by simp, by simp, ?_, ?_⟩
  · intro u v e hgreen; rcases e with ⟨rfl⟩
    fin_cases u <;> simp [finThreeCutPainting] at hgreen ⊢
  · intro u v e hu hv hred; rcases e with ⟨rfl⟩
    fin_cases u <;> simp [finThreeCutPainting] at hu hv hred

/-- Non-vacuity witness on `Fin 3` exhibiting both branches (`HasMintyCycle` and `HasMintyCut`) of
Minty's painting dichotomy. -/
theorem exists_nontrivial_hasMintyCycle_and_hasMintyCut :
    ∃ (V : Type) (_ : Fintype V) (_ : Nontrivial V) (Q : V → V → Type)
      (s₀ t₀ : V) (e₀ : Q s₀ t₀) (χ₁ χ₂ : Assignment Q MintyColor),
      s₀ ≠ t₀ ∧ HasMintyCycle χ₁ e₀ ∧ HasMintyCut χ₂ e₀ :=
  ⟨Fin 3, inferInstance, inferInstance, finThreeCycleHom, 0, 1, ⟨rfl⟩,
    finThreeCyclePainting, finThreeCutPainting, by decide,
    hasMintyCycle_finThreeCyclePainting, hasMintyCut_finThreeCutPainting⟩

/-- Non-vacuity witness on `Fin 3` separating `IsMintyCompatibleStep` from
`¬ IsMintyCompatibleStep` on residual arrows under `finThreeCutPainting`. -/
theorem exists_nontrivial_isMintyCompatibleStep_and_not :
    ∃ (V : Type) (_ : Fintype V) (_ : Nontrivial V) (Q : V → V → Type)
      (χ : Assignment Q MintyColor) (u₁ v₁ u₂ v₂ : V)
      (a₁ : ResidualHom Q u₁ v₁) (a₂ : ResidualHom Q u₂ v₂),
      IsMintyCompatibleStep χ a₁ ∧ ¬ IsMintyCompatibleStep χ a₂ :=
  ⟨Fin 3, inferInstance, inferInstance, finThreeCycleHom, finThreeCutPainting,
    0, 1, 2, 0, Sum.inl ⟨rfl⟩, Sum.inl ⟨rfl⟩,
    by simp [finThreeCutPainting], by simp [finThreeCutPainting]⟩

/-- Non-vacuity witness on `Fin 3` separating `IsMintyCut` from `¬ IsMintyCut` among subsets
separating `0` and `1` under `finThreeCutPainting`. -/
theorem exists_nontrivial_isMintyCut_and_not :
    ∃ (V : Type) (_ : Fintype V) (_ : Nontrivial V) (Q : V → V → Type)
      (χ : Assignment Q MintyColor) (s₀ t₀ : V) (e₀ : Q s₀ t₀) (S₁ S₂ : Finset V),
      s₀ ∈ S₂ ∧ t₀ ∉ S₂ ∧ IsMintyCut χ e₀ S₁ ∧ ¬ IsMintyCut χ e₀ S₂ := by
  refine ⟨Fin 3, inferInstance, inferInstance, finThreeCycleHom, finThreeCutPainting,
    0, 1, ⟨rfl⟩, {0}, {0, 2}, by decide, by decide, ?_, ?_⟩
  · refine ⟨by simp, by simp, ?_, ?_⟩
    · intro u v e hgreen; rcases e with ⟨rfl⟩
      fin_cases u <;> simp [finThreeCutPainting] at hgreen ⊢
    · intro u v e hu hv hred; rcases e with ⟨rfl⟩
      fin_cases u <;> simp [finThreeCutPainting] at hu hv hred
  · intro hcut
    have h12 := hcut.2.2.1 (u := 1) (v := 2) ⟨rfl⟩ (by simp [finThreeCutPainting])
    simp at h12

end Witnesses

end TauCeti
