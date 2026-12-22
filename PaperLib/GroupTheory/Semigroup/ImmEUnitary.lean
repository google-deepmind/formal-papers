/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.Semigroup.SpecialInverseUnits
public import PaperLib.GroupTheory.Semigroup.Bicyclic
public import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced

import PaperLib.Meta.Megatheorem

/-!
# The Ivanov–Margolis–Meakin $E$-Unitarity Theorem for One-Relator Special Inverse Monoids

This module introduces the Ivanov–Margolis–Meakin $E$-unitarity theorem for cyclically reduced
one-relator special inverse monoids
(`PaperLib.SpecialInverseMonoid.isEUnitary_of_isCyclicallyReduced`),
derives its proper-power and maximal-group-quotient injectivity corollaries, and establishes
unconditional base cases (free inverse monoids and the bicyclic presentation) together with
sharpness counterexamples under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.SpecialInverseMonoid.singletonOneEquivFreeInverseMonoid`: canonical isomorphism
  `SpecialInverseMonoid {1} ≃* FreeInverseMonoid α`.
* `PaperLib.SpecialInverseMonoid.bicyclicSingletonRel`: singleton relator `{a a⁻¹}` for the
  one-relator inverse presentation of `Semigroup.BicyclicMonoid`.
* `PaperLib.SpecialInverseMonoid.bicyclicSingletonEquivBicyclic`: canonical isomorphism
  `SpecialInverseMonoid bicyclicSingletonRel ≃* Semigroup.BicyclicMonoid`.

## Main results

* `PaperLib.FreeMonoid.toList_pow`: list expansion of powers in `FreeMonoid`.
* `PaperLib.SpecialInverseMonoid.isEUnitary_of_isCyclicallyReduced`: Ivanov–Margolis–Meakin (2001,
  Theorem 2.4): if `r : FreeMonoid (α × Bool)` is cyclically reduced, then
  `SpecialInverseMonoid {r}` is $E$-unitary.
* `PaperLib.SpecialInverseMonoid.isEUnitary_pow_of_isCyclicallyReduced`,
  `PaperLib.SpecialInverseMonoid.toPresentedGroup_injOn_rightUnitSubmonoid_of_isCyclicallyReduced`,
  `PaperLib.SpecialInverseMonoid.toPresentedGroup_units_injective_of_isCyclicallyReduced`:
  corollaries for proper-power cyclically reduced relators and embeddings of right units and units
  into the one-relator group `PresentedGroup (PaperLib.FreeMonoid.toFreeGroup '' {r})`.
* `PaperLib.SpecialInverseMonoid.isEUnitary_singleton_one`,
  `PaperLib.SpecialInverseMonoid.isEUnitary_bicyclicSingleton`: unconditional base cases under
  standard Lean axioms.
* `PaperLib.SpecialInverseMonoid.exists_not_isEUnitary_oneRelator_nonCyclicallyReduced`,
  `PaperLib.SpecialInverseMonoid.exists_not_isEUnitary_twoRelator_cyclicallyReduced`: sharpness
  witnesses under standard Lean axioms showing that both cyclic reduction and the single-relator
  assumption are essential.

## References

* S. V. Ivanov, S. W. Margolis, and J. C. Meakin, *On one-relator inverse monoids and one-relator
  groups*, Journal of Pure and Applied Algebra **159** (2001), 83–111,
  `doi:10.1016/s0022-4049(00)00075-x` (Theorem 2.4).
* S. W. Margolis and J. C. Meakin, *E-unitary inverse monoids and the Cayley graph of a group
  presentation*, Journal of Pure and Applied Algebra (1989), `doi:10.1016/0022-4049(89)90052-2`.
* J. B. Stephen, *Presentations of inverse monoids*, Journal of Pure and Applied Algebra (1990),
  `doi:10.1016/0022-4049(90)90057-o`.
* M. V. Lawson, *Inverse Semigroups: The Theory of Partial Symmetries*, World Scientific Publishing
  Co., Singapore, 1998, ISBN `981-02-3316-7`, `doi:10.1142/3645`.
* J. M. Howie, *Fundamentals of Semigroup Theory*, Oxford University Press, 1995,
  ISBN `0-19-851194-9`, `doi:10.1093/oso/9780198511946.001.0001`.
* A. H. Clifford and G. B. Preston, *The Algebraic Theory of Semigroups, Volume I*, Mathematical
  Surveys 7, American Mathematical Society, 1961, ISBN `978-0-8218-0271-7`,
  `doi:10.1090/surv/007.1`.
* Robert D. Gray, Nik Ruškuc, *On groups of units of special and one-relator inverse monoids*,
  arXiv:2103.02995 (2023) (source licensed under CC BY 4.0).

## Tags

special inverse monoid, E-unitary inverse monoid, one-relator monoid, cyclically reduced word
-/

open FreeMonoid SpecialInverseMonoid

public section

namespace PaperLib

universe u

namespace FreeMonoid

/-- List representation of powers `w ^ m` in `FreeMonoid β`. -/
theorem toList_pow {β : Type*} (w : FreeMonoid β) (m : ℕ) :
    (w ^ m).toList = (List.replicate m w.toList).flatten := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ', toList_mul, ih, List.replicate_succ, List.flatten_cons]

end FreeMonoid

namespace SpecialInverseMonoid

section MegatheoremAndCorollaries

/-- **Ivanov–Margolis–Meakin $E$-Unitarity Theorem** (S. V. Ivanov, S. W. Margolis, and
J. C. Meakin, *On one-relator inverse monoids and one-relator groups*, J. Pure Appl. Algebra **159**
(2001), 83–111, `doi:10.1016/s0022-4049(00)00075-x`, Theorem 2.4): if `r : FreeMonoid (α × Bool)`
is cyclically reduced, then the one-relator special inverse monoid `SpecialInverseMonoid {r}` is
$E$-unitary. -/
megatheorem isEUnitary_of_isCyclicallyReduced {α : Type u} {r : FreeMonoid (α × Bool)}
    (hr : FreeGroup.IsCyclicallyReduced r.toList) :
    Semigroup.IsEUnitary (SpecialInverseMonoid ({r} : Set (FreeMonoid (α × Bool))))

/-- If `r : FreeMonoid (α × Bool)` is cyclically reduced, then for every `m : ℕ` the power relator
`r ^ m` yields an $E$-unitary one-relator special inverse monoid `SpecialInverseMonoid {r ^ m}`. -/
@[megatheorem_corollary]
theorem isEUnitary_pow_of_isCyclicallyReduced {α : Type u} {r : FreeMonoid (α × Bool)}
    (hr : FreeGroup.IsCyclicallyReduced r.toList) (m : ℕ) :
    Semigroup.IsEUnitary (SpecialInverseMonoid ({r ^ m} : Set (FreeMonoid (α × Bool)))) := by
  refine isEUnitary_of_isCyclicallyReduced (r := r ^ m) ?_
  rw [PaperLib.FreeMonoid.toList_pow]
  exact hr.flatten_replicate m

/-- For every cyclically reduced word `r : FreeMonoid (α × Bool)`, the maximal group quotient
homomorphism `SpecialInverseMonoid.toPresentedGroupHom {r}` is injective on the right-unit
submonoid of `SpecialInverseMonoid {r}`. -/
@[megatheorem_corollary]
theorem toPresentedGroup_injOn_rightUnitSubmonoid_of_isCyclicallyReduced {α : Type u}
    {r : FreeMonoid (α × Bool)} (hr : FreeGroup.IsCyclicallyReduced r.toList) :
    Set.InjOn (toPresentedGroupHom ({r} : Set (FreeMonoid (α × Bool))))
      (Monoid.rightUnitSubmonoid (SpecialInverseMonoid ({r} : Set (FreeMonoid (α × Bool)))) :
        Set (SpecialInverseMonoid ({r} : Set (FreeMonoid (α × Bool))))) :=
  toPresentedGroupHom_injOn_rightUnitSubmonoid (isEUnitary_of_isCyclicallyReduced hr)

/-- For every cyclically reduced word `r : FreeMonoid (α × Bool)`, the maximal group quotient
homomorphism restricts to an injective group homomorphism from the group of units
`(SpecialInverseMonoid {r})ˣ` into the one-relator group
`PresentedGroup (PaperLib.FreeMonoid.toFreeGroup '' {r})`. -/
@[megatheorem_corollary]
theorem toPresentedGroup_units_injective_of_isCyclicallyReduced {α : Type u}
    {r : FreeMonoid (α × Bool)} (hr : FreeGroup.IsCyclicallyReduced r.toList) :
    Function.Injective
      ((toPresentedGroupHom ({r} : Set (FreeMonoid (α × Bool)))).comp
        (Units.coeHom (SpecialInverseMonoid ({r} : Set (FreeMonoid (α × Bool)))))) :=
  toPresentedGroupHom_units_injective (isEUnitary_of_isCyclicallyReduced hr)

end MegatheoremAndCorollaries

section BaseCasesAndSharpness

private theorem isEUnitary_of_mulEquiv {M : Type*} {N : Type*} [InverseMonoid M]
    [InverseMonoid N] (e : M ≃* N) (hN : Semigroup.IsEUnitary N) : Semigroup.IsEUnitary M := by
  rw [Semigroup.isEUnitary_iff] at hN ⊢
  intro a b ha hab
  have ha' : IsIdempotentElem (e a) := ha.map e.toMonoidHom
  have hab' : IsIdempotentElem (e a * e b) := by
    rw [← map_mul]; exact hab.map e.toMonoidHom
  have hb' := hN ha' hab'
  change b * b = b
  apply e.injective
  rw [map_mul]
  exact hb'.eq

/-- Canonical isomorphism `SpecialInverseMonoid ({1} : Set (FreeMonoid (α × Bool))) ≃*
FreeInverseMonoid α`. -/
def singletonOneEquivFreeInverseMonoid (α : Type u) :
    SpecialInverseMonoid ({(1 : FreeMonoid (α × Bool))} : Set (FreeMonoid (α × Bool))) ≃*
      FreeInverseMonoid α := by
  let Q : Set (FreeMonoid (α × Bool)) := {1}
  let φ : SpecialInverseMonoid Q →* FreeInverseMonoid α :=
    lift Q (f := FreeInverseMonoid.of) fun r hr ↦ by
      rw [Set.mem_singleton_iff] at hr; subst hr; exact FreeInverseMonoid.evalSignedWord_one _
  let ψ : FreeInverseMonoid α →* SpecialInverseMonoid Q :=
    FreeInverseMonoid.lift (of Q)
  refine MonoidHom.toMulEquiv φ ψ ?_ ?_
  · exact hom_ext Q fun _ ↦ rfl
  · exact FreeInverseMonoid.hom_ext fun _ ↦ rfl

/-- Image of a generator under
`PaperLib.SpecialInverseMonoid.singletonOneEquivFreeInverseMonoid`. -/
@[simp, grind =] theorem singletonOneEquivFreeInverseMonoid_of (α : Type u) (a : α) :
    singletonOneEquivFreeInverseMonoid α
        (of ({(1 : FreeMonoid (α × Bool))} : Set (FreeMonoid (α × Bool))) a) =
      FreeInverseMonoid.of a := by
  simp [singletonOneEquivFreeInverseMonoid]

/-- Preimage of a free-inverse-monoid generator under
`PaperLib.SpecialInverseMonoid.singletonOneEquivFreeInverseMonoid`. -/
@[simp, grind =] theorem singletonOneEquivFreeInverseMonoid_symm_of (α : Type u) (a : α) :
    (singletonOneEquivFreeInverseMonoid α).symm (FreeInverseMonoid.of a) =
      of ({(1 : FreeMonoid (α × Bool))} : Set (FreeMonoid (α × Bool))) a := by
  simp [singletonOneEquivFreeInverseMonoid]

/-- Unconditional base case: `SpecialInverseMonoid {1}` is isomorphic to `FreeInverseMonoid α` and
hence is $E$-unitary under standard Lean axioms. -/
theorem isEUnitary_singleton_one (α : Type u) :
    Semigroup.IsEUnitary
      (SpecialInverseMonoid ({(1 : FreeMonoid (α × Bool))} : Set (FreeMonoid (α × Bool)))) :=
  isEUnitary_of_mulEquiv (singletonOneEquivFreeInverseMonoid α) (FreeInverseMonoid.isEUnitary α)

/-- Defining singleton relator `{a a⁻¹}` for the one-relator inverse presentation of the
bicyclic monoid. -/
@[expose] def bicyclicSingletonRel : Set (FreeMonoid (Unit × Bool)) :=
  {FreeMonoid.of ((), true) * FreeMonoid.of ((), false)}

/-- Definitional unfolding of `PaperLib.SpecialInverseMonoid.bicyclicSingletonRel`. -/
theorem bicyclicSingletonRel_def :
    bicyclicSingletonRel = {FreeMonoid.of ((), true) * FreeMonoid.of ((), false)} := rfl

/-- Canonical isomorphism between `Inv⟨a | a a⁻¹ = 1⟩` and `Semigroup.BicyclicMonoid`, sending
`a ↦ p` and `a⁻¹ ↦ q`. -/
def bicyclicSingletonEquivBicyclic :
    SpecialInverseMonoid bicyclicSingletonRel ≃* Semigroup.BicyclicMonoid := by
  let φ : SpecialInverseMonoid bicyclicSingletonRel →* Semigroup.BicyclicMonoid :=
    lift bicyclicSingletonRel (f := fun _ ↦ Semigroup.BicyclicMonoid.p) fun r hr ↦ by
      rw [bicyclicSingletonRel_def, Set.mem_singleton_iff] at hr; subst hr
      simp only [FreeInverseMonoid.evalSignedWord_mul, FreeInverseMonoid.evalSignedWord_of_true,
        FreeInverseMonoid.evalSignedWord_of_false, Semigroup.BicyclicMonoid.star_p,
        Semigroup.BicyclicMonoid.p_mul_q]
  have hpq : of bicyclicSingletonRel () * star (of bicyclicSingletonRel ()) = 1 := by
    have hrel := mkWord_eq_one_of_mem bicyclicSingletonRel (Set.mem_singleton _)
    simpa only [map_mul, mkWord_of_true, mkWord_of_false] using hrel
  let ψMul : Semigroup.BicyclicMonoid →ₙ* SpecialInverseMonoid bicyclicSingletonRel :=
    Semigroup.bicyclicEvalHom 1 (of bicyclicSingletonRel ()) (star (of bicyclicSingletonRel ()))
      (one_mul 1) (one_mul _) (mul_one _) (one_mul _) (mul_one _) hpq
  let ψ : Semigroup.BicyclicMonoid →* SpecialInverseMonoid bicyclicSingletonRel :=
    { toFun := ψMul, map_one' := one_mul 1, map_mul' := ψMul.map_mul' }
  refine MonoidHom.toMulEquiv φ ψ ?_ ?_
  · refine hom_ext bicyclicSingletonRel fun u ↦ ?_
    cases u
    change ψMul Semigroup.BicyclicMonoid.p = of bicyclicSingletonRel ()
    exact Semigroup.bicyclicEvalHom_p ..
  · refine MonoidHom.ext fun x ↦ ?_
    have hpow : ∀ (e : SpecialInverseMonoid bicyclicSingletonRel) (n : ℕ),
        φ (Semigroup.relPow 1 e n) = (φ e) ^ n := fun e n ↦ by
      induction n with
      | zero => rw [Semigroup.relPow_zero, pow_zero, map_one]
      | succ n ih => rw [Semigroup.relPow_succ, map_mul, ih, pow_succ]
    change φ (Semigroup.relPow 1 (star (of bicyclicSingletonRel ())) x.left *
      Semigroup.relPow 1 (of bicyclicSingletonRel ()) x.right) = x
    have hp_eq : φ (of bicyclicSingletonRel ()) = Semigroup.BicyclicMonoid.p := rfl
    have hq_eq : φ (star (of bicyclicSingletonRel ())) = Semigroup.BicyclicMonoid.q := by
      have : ∀ w, φ (mkWord bicyclicSingletonRel w) =
          FreeInverseMonoid.evalSignedWord (fun _ ↦ Semigroup.BicyclicMonoid.p) w := fun _ ↦ rfl
      rw [← mkWord_of_false, this]
      simp [Semigroup.BicyclicMonoid.star_p]
    rw [map_mul, hpow, hpow, hq_eq, hp_eq, Semigroup.BicyclicMonoid.q_pow_mul_p_pow]

/-- Image of the generator under `PaperLib.SpecialInverseMonoid.bicyclicSingletonEquivBicyclic`. -/
@[simp, grind =] theorem bicyclicSingletonEquivBicyclic_of :
    bicyclicSingletonEquivBicyclic (of bicyclicSingletonRel ()) =
      Semigroup.BicyclicMonoid.p := by
  simp [bicyclicSingletonEquivBicyclic]

/-- Preimage of `Semigroup.BicyclicMonoid.p` under
`PaperLib.SpecialInverseMonoid.bicyclicSingletonEquivBicyclic`. -/
@[simp, grind =] theorem bicyclicSingletonEquivBicyclic_symm_p :
    bicyclicSingletonEquivBicyclic.symm Semigroup.BicyclicMonoid.p =
      of bicyclicSingletonRel () :=
  bicyclicSingletonEquivBicyclic.symm_apply_eq.mpr bicyclicSingletonEquivBicyclic_of.symm

/-- Preimage of `Semigroup.BicyclicMonoid.q` under
`PaperLib.SpecialInverseMonoid.bicyclicSingletonEquivBicyclic`. -/
@[simp, grind =] theorem bicyclicSingletonEquivBicyclic_symm_q :
    bicyclicSingletonEquivBicyclic.symm Semigroup.BicyclicMonoid.q =
      star (of bicyclicSingletonRel ()) :=
  bicyclicSingletonEquivBicyclic.symm_apply_eq.mpr
    (by simp [← mkWord_of_false, bicyclicSingletonEquivBicyclic, Semigroup.BicyclicMonoid.star_p])

/-- Unconditional nontrivial one-relator base case: `Inv⟨a | a a⁻¹ = 1⟩` is $E$-unitary under
standard Lean axioms. -/
theorem isEUnitary_bicyclicSingleton :
    Semigroup.IsEUnitary (SpecialInverseMonoid bicyclicSingletonRel) :=
  isEUnitary_of_mulEquiv bicyclicSingletonEquivBicyclic Semigroup.BicyclicMonoid.isEUnitary

/-- Sharpness of cyclic reduction (proved under standard Lean axioms): there exists a freely
reduced signed word `r : FreeMonoid (Bool × Bool)` that is not cyclically reduced such that
`SpecialInverseMonoid {r}` is not $E$-unitary. -/
theorem exists_not_isEUnitary_oneRelator_nonCyclicallyReduced :
    ∃ r : FreeMonoid (Bool × Bool),
      FreeGroup.IsReduced r.toList ∧
      ¬ FreeGroup.IsCyclicallyReduced r.toList ∧
      ¬ Semigroup.IsEUnitary (SpecialInverseMonoid ({r} : Set (FreeMonoid (Bool × Bool)))) := by
  refine ⟨FreeMonoid.of (false, true) * FreeMonoid.of (true, true) *
    FreeMonoid.of (false, false), ?_, ?_, not_isEUnitary_abaInv⟩
  · simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.cons_append, List.nil_append]
    rw [FreeGroup.isReduced_cons_cons, FreeGroup.isReduced_cons_cons]
    refine ⟨by decide, by decide, FreeGroup.IsReduced.singleton⟩
  · intro hcr
    have h := hcr
    rw [FreeGroup.isCyclicallyReduced_iff] at h
    have himp := h.2 (false, false) rfl (false, true) rfl rfl
    cases himp

/-- Sharpness of single-relator hypothesis (proved under standard Lean axioms): there exists a
finite set `Q` of two cyclically reduced words such that `SpecialInverseMonoid Q` is not
$E$-unitary. -/
theorem exists_not_isEUnitary_twoRelator_cyclicallyReduced :
    ∃ r₁ r₂ : FreeMonoid (Fin 4 × Bool),
      r₁ ≠ r₂ ∧
      FreeGroup.IsCyclicallyReduced r₁.toList ∧
      FreeGroup.IsCyclicallyReduced r₂.toList ∧
      ¬ Semigroup.IsEUnitary
        (SpecialInverseMonoid ({r₁, r₂} : Set (FreeMonoid (Fin 4 × Bool)))) := by
  refine ⟨FreeMonoid.of ((0 : Fin 4), true) * FreeMonoid.of ((1 : Fin 4), true) *
      FreeMonoid.of ((2 : Fin 4), true),
    FreeMonoid.of ((2 : Fin 4), false) * FreeMonoid.of ((3 : Fin 4), true) *
      FreeMonoid.of ((0 : Fin 4), false), ?_, ?_, ?_, not_isEUnitary_twoRelator_cyclicallyReduced⟩
  · intro h
    have := congrArg FreeMonoid.toList h
    simp at this
  · rw [FreeGroup.isCyclicallyReduced_iff]
    simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.cons_append, List.nil_append]
    refine ⟨?_, by decide⟩
    rw [FreeGroup.isReduced_cons_cons, FreeGroup.isReduced_cons_cons]
    refine ⟨by decide, by decide, FreeGroup.IsReduced.singleton⟩
  · rw [FreeGroup.isCyclicallyReduced_iff]
    simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.cons_append, List.nil_append]
    refine ⟨?_, by decide⟩
    rw [FreeGroup.isReduced_cons_cons, FreeGroup.isReduced_cons_cons]
    refine ⟨by decide, by decide, FreeGroup.IsReduced.singleton⟩

end BaseCasesAndSharpness

end SpecialInverseMonoid

end PaperLib

end
