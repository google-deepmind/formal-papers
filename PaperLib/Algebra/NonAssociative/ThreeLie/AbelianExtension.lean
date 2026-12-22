/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.NonAssociative.ThreeLie.Cohomology

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-!
# Low-Degree Cocycles and Abelian Extensions of 3-Lie Algebras

This module develops alternating 1-coboundaries, alternating 2-cocycles, and `Φ`-twisted semidirect
product 3-Lie algebras (abelian extensions) over an arbitrary commutative ring `R`, proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Alternating degree-`0` coboundary (`ThreeLie.Cochain.dZeroAlt3`)**:
   for any Kasymov representation `ρ : ThreeLie.Rep R L V` and `f : L →ₗ[R] V`, `dZeroAlt3`
   packages `(x, y, z) ↦ ρ(x, y)(f z) + ρ(y, z)(f x) + ρ(z, x)(f y) - f ⦃x, y, z⦄` as an
   alternating trilinear map `L [⋀^Fin 3]→ₗ[R] V`, compatible with `ThreeLie.Cochain.d` and
   characterizing derivations in the adjoint representation.
2. **Alternating 2-cocycles (`ThreeLie.IsCocycle2`)**:
   we characterize the 8-term 2-cocycle condition via `ThreeLie.Cochain.d1` and
   `ThreeLie.Cochain.d`, prove closure under `R`-linear combinations, show that every alternating
   1-coboundary `dZeroAlt3 R L V ρ f` is a 2-cocycle, and verify that `ThreeLie.Algebra.bracketAlt`
   is a 2-cocycle with coefficients in `ThreeLie.Rep.adjoint`.
3. **`Φ`-twisted semidirect products (`ThreeLie.TwistedSemidirect`)**:
   we construct the abelian extension `L ⋉_Φ V` with bracket
   `⦃(x, u), (y, v), (z, w)⦄ = (⦃x, y, z⦄, ρ(x, y)w + ρ(y, z)u + ρ(z, x)v + Φ(x, y, z))`, together
   with its projection `fstHom` and coboundary equivalence `equivOfCoboundary` between extensions
   defined by cohomologous 2-cocycles `Φ + dZeroAlt3 f` and `Φ`.

## Main definitions

* `ThreeLie.Cochain.dZeroAlt3`: alternating degree-`0` coboundary `d₀ f` as an alternating
  trilinear map `L [⋀^Fin 3]→ₗ[R] V`.
* `ThreeLie.IsCocycle2`: the 8-term 2-cocycle condition for `Φ : L [⋀^Fin 3]→ₗ[R] V` with
  coefficients in `ρ : ThreeLie.Rep R L V`.
* `ThreeLie.TwistedSemidirect`: carrier `L ⊕ V` for the `Φ`-twisted semidirect product 3-Lie
  algebra `L ⋉_Φ V`.
* `ThreeLie.TwistedSemidirect.toProd`: canonical `R`-linear equivalence
  `TwistedSemidirect R L V ρ Φ ≃ₗ[R] L × V`.
* `ThreeLie.TwistedSemidirect.twistedSemidirectRing`,
  `ThreeLie.TwistedSemidirect.twistedSemidirectAlgebra`: explicit `ThreeLie.Ring` and
  `ThreeLie.Algebra R` constructors on `TwistedSemidirect R L V ρ Φ` from `IsCocycle2 R L V ρ Φ`.
* `ThreeLie.TwistedSemidirect.fstHom`, `ThreeLie.TwistedSemidirect.inlHom`: canonical projection
  `TwistedSemidirect R L V ρ Φ → L` and zero-section splitting for `Φ = 0`.
* `ThreeLie.TwistedSemidirect.equivOfCoboundary`: canonical 3-Lie algebra isomorphism
  `L ⋉_{Φ + d₀ f} V ≃ L ⋉_Φ V` for cohomologous 2-cocycles.

## Main results

* `ThreeLie.Cochain.alt3ToWedgeLM_dZeroAlt3`, `ThreeLie.Cochain.alt3ToCochain_dZeroAlt3`:
  compatibility of `dZeroAlt3` with `ThreeLie.Cochain.d0` and `ThreeLie.Cochain.d`.
* `ThreeLie.Cochain.dZeroAlt3_adjoint_eq_zero_iff`: `1`-cocycle characterization of derivations
  in the adjoint representation.
* `ThreeLie.isCocycle2_iff_d1_eq_zero`, `ThreeLie.isCocycle2_iff_d_eq_zero`: equivalence of
  `ThreeLie.IsCocycle2` with kernel membership for `ThreeLie.Cochain.d1` and `ThreeLie.Cochain.d`.
* `ThreeLie.isCocycle2_zero`, `ThreeLie.IsCocycle2.add`, `ThreeLie.IsCocycle2.neg`,
  `ThreeLie.IsCocycle2.sub`, `ThreeLie.IsCocycle2.smul`: `R`-submodule closure of 2-cocycles.
* `ThreeLie.isCocycle2_d_zero`, `ThreeLie.isCocycle2_bracketAlt`: every alternating 1-coboundary
  is a 2-cocycle, and `ThreeLie.Algebra.bracketAlt` is an adjoint 2-cocycle.
* `ThreeLie.TwistedSemidirect.instThreeLieRing`,
  `ThreeLie.TwistedSemidirect.instThreeLieAlgebra`,
  `ThreeLie.TwistedSemidirect.instThreeLieRingZero`,
  `ThreeLie.TwistedSemidirect.instThreeLieAlgebraZero`: `ThreeLie.Ring` and `ThreeLie.Algebra R`
  instances on `TwistedSemidirect R L V ρ Φ` under `[Fact (IsCocycle2 R L V ρ Φ)]` and
  unconditionally for `Φ = 0`.

## References

* V. T. Filippov, *n-Lie algebras*, Sibirsk. Mat. Zh. **26** (1985), no. 6, 126–140; English
  transl., Siberian Math. J. **26** (1985), 879–891, doi:10.1007/bf00969110.
* Sh. M. Kasymov, *Theory of n-Lie algebras*, Algebra i Logika **26** (1987), no. 3, 277–297;
  English transl., Algebra and Logic **26** (1987), 155–166, doi:10.1007/bf02009328.
* M. Rotkiewicz, *Cohomology ring of n-Lie algebras*, Extracta Math. **20** (2005), no. 3,
  219–232.
* J. A. de Azcárraga and J. M. Izquierdo, *n-ary algebras: a review with applications*, J. Phys. A:
  Math. Theor. **43** (2010), 293001, doi:10.1088/1751-8113/43/29/293001.
* Shuai Hou, Yunhe Sheng, *Twisted Rota-Baxter operators on 3-Lie algebras and NS-3-Lie
  algebras*, arXiv:2107.13950 (2021) (source licensed under CC BY 4.0).

## Tags

3-Lie algebra, Filippov algebra, Kasymov representation, 2-cocycle, abelian extension,
semidirect product
-/

public section

universe u v w

namespace ThreeLie

private lemma update_cons3_zero {M : Type*} (a b c d : M) :
    Function.update ![a, b, c] 0 d = ![d, b, c] := by ext i; fin_cases i <;> rfl

private lemma update_cons3_one {M : Type*} (a b c d : M) :
    Function.update ![a, b, c] 1 d = ![a, d, c] := by ext i; fin_cases i <;> rfl

private lemma update_cons3_two {M : Type*} (a b c d : M) :
    Function.update ![a, b, c] 2 d = ![a, b, d] := by ext i; fin_cases i <;> rfl

private lemma exterior2_ext {R : Type u} {L : Type v} {N : Type*}
    [CommRing R] [AddCommGroup L] [Module R L] [AddCommGroup N] [Module R N]
    {f g : ⋀[R]^2 L →ₗ[R] N}
    (h : ∀ x y : L, f (exteriorPower.ιMulti R 2 ![x, y]) =
      g (exteriorPower.ιMulti R 2 ![x, y])) : f = g := by
  apply exteriorPower.linearMap_ext
  ext v
  have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
  rw [LinearMap.compAlternatingMap_apply, LinearMap.compAlternatingMap_apply, hv]
  exact h (v 0) (v 1)

namespace Cochain

section DegreeZeroAlt

variable {R : Type u} {L : Type v} {V : Type w}
variable [CommRing R] [Ring L] [Algebra R L] [AddCommGroup V] [Module R V]

private lemma act_triple_eq_zero_of_eq_fst_snd
    (ρ : Rep R L V) (f : L →ₗ[R] V) {x y z : L} (h : x = y) :
    ρ.act x y (f z) + ρ.act y z (f x) + ρ.act z x (f y) = 0 := by
  subst h
  rw [ρ.act_self, LinearMap.zero_apply, zero_add, ρ.act_swap z x, LinearMap.neg_apply,
    add_neg_cancel]

variable (R L V) in
/-- Degree-`0` coboundary `d₀ f` packaged as an alternating trilinear map `L [⋀^Fin 3]→ₗ[R] V`,
sending `![x, y, z]` to `ρ.act x y (f z) + ρ.act y z (f x) + ρ.act z x (f y) - f ⦃x, y, z⦄`. -/
@[expose] def dZeroAlt3 (ρ : Rep R L V) : (L →ₗ[R] V) →ₗ[R] (L [⋀^Fin 3]→ₗ[R] V) where
  toFun f :=
    { toFun := fun v ↦
        ρ.act (v 0) (v 1) (f (v 2)) + ρ.act (v 1) (v 2) (f (v 0)) +
          ρ.act (v 2) (v 0) (f (v 1)) - f ⦃v 0, v 1, v 2⦄
      map_update_add' := by
        intro dec v i x y
        have hdec : dec = instDecidableEqFin 3 := Subsingleton.elim _ _
        subst hdec
        fin_cases i <;> dsimp [Function.update] <;>
          simp only [ρ.act_add_left, ρ.act_add_right, LinearMap.add_apply, map_add,
            Ring.add_bracket, Ring.bracket_add_mid, Ring.bracket_add_right] <;>
          abel
      map_update_smul' := by
        intro dec v i r x
        have hdec : dec = instDecidableEqFin 3 := Subsingleton.elim _ _
        subst hdec
        fin_cases i <;> dsimp [Function.update] <;> simp [smul_add, smul_sub]
      map_eq_zero_of_eq' := fun v i j h hij ↦ by
        rw [Ring.bracket_eq_zero_of_eq v h hij, map_zero, sub_zero]
        fin_cases i <;> fin_cases j <;> dsimp at h
        · exact absurd rfl hij
        · exact act_triple_eq_zero_of_eq_fst_snd ρ f h
        · rw [add_comm _ (ρ.act (v 2) (v 0) (f (v 1))), ← add_assoc]
          exact act_triple_eq_zero_of_eq_fst_snd ρ f h.symm
        · exact act_triple_eq_zero_of_eq_fst_snd ρ f h.symm
        · exact absurd rfl hij
        · rw [add_assoc, add_comm (ρ.act (v 0) (v 1) (f (v 2)))]
          exact act_triple_eq_zero_of_eq_fst_snd ρ f h
        · rw [add_comm _ (ρ.act (v 2) (v 0) (f (v 1))), ← add_assoc]
          exact act_triple_eq_zero_of_eq_fst_snd ρ f h
        · rw [add_assoc, add_comm (ρ.act (v 0) (v 1) (f (v 2)))]
          exact act_triple_eq_zero_of_eq_fst_snd ρ f h.symm
        · exact absurd rfl hij }
  map_add' f₁ f₂ := by
    ext v
    simp only [AlternatingMap.coe_mk, MultilinearMap.coe_mk, add_apply, LinearMap.add_apply,
      map_add]
    abel
  map_smul' r f := by ext v; simp [smul_add, smul_sub]

/-- Evaluation formula for `dZeroAlt3`. -/
@[simp, grind =] theorem dZeroAlt3_apply (ρ : Rep R L V) (f : L →ₗ[R] V) (v : Fin 3 → L) :
    dZeroAlt3 R L V ρ f v =
      ρ.act (v 0) (v 1) (f (v 2)) + ρ.act (v 1) (v 2) (f (v 0)) +
        ρ.act (v 2) (v 0) (f (v 1)) - f ⦃v 0, v 1, v 2⦄ := rfl

variable (R L V) in
/-- Embedding `dZeroAlt3 R L V ρ f` into `⋀[R]^2 L →ₗ[R] L →ₗ[R] V` recovers `d0 R L V ρ f`. -/
theorem alt3ToWedgeLM_dZeroAlt3 (ρ : Rep R L V) (f : L →ₗ[R] V) :
    alt3ToWedgeLM R L V (dZeroAlt3 R L V ρ f) = d0 R L V ρ f :=
  exterior2_ext fun x y ↦ LinearMap.ext fun z ↦ by
    rw [alt3ToWedgeLM_ιMulti, d0_ιMulti, dZeroAlt3_apply]; rfl

variable (R L V) in
/-- Embedding `dZeroAlt3 R L V ρ f` into `Cochain R L V 1` recovers
`Cochain.d R L V ρ 0 ((zeroEquiv R L V).symm f)`. -/
theorem alt3ToCochain_dZeroAlt3 (ρ : Rep R L V) (f : L →ₗ[R] V) :
    alt3ToCochain R L V (dZeroAlt3 R L V ρ f) = d R L V ρ 0 ((zeroEquiv R L V).symm f) := by
  apply (oneEquiv R L V).injective
  rw [alt3ToCochain_apply, (oneEquiv R L V).apply_symm_apply, alt3ToWedgeLM_dZeroAlt3, d0_apply]

/-- For the adjoint representation `Rep.adjoint R L`, `1`-cocycles (`dZeroAlt3 = 0`) are precisely
derivations of `L`. -/
theorem dZeroAlt3_adjoint_eq_zero_iff (f : L →ₗ[R] L) :
    dZeroAlt3 R L L (Rep.adjoint R L) f = 0 ↔
      ∀ x y z : L, f ⦃x, y, z⦄ = ⦃f x, y, z⦄ + ⦃x, f y, z⦄ + ⦃x, y, f z⦄ := by
  constructor
  · intro hf x y z
    have h := AlternatingMap.congr_fun hf ![x, y, z]
    have h2 : (![x, y, z] : Fin 3 → L) 2 = z := rfl
    have hz : (0 : L [⋀^Fin 3]→ₗ[R] L) ![x, y, z] = 0 := rfl
    rw [hz] at h
    simp only [dZeroAlt3_apply, Matrix.cons_val_zero, Matrix.cons_val_one, h2,
      Rep.adjoint_act_apply] at h
    rw [Ring.bracket_cycle y z (f x), Ring.bracket_cycle z (f x) y,
      Ring.bracket_cycle z x (f y)] at h
    rw [← eq_of_sub_eq_zero h]
    abel
  · intro hf
    ext v
    have hz : (0 : L [⋀^Fin 3]→ₗ[R] L) v = 0 := rfl
    rw [hz]
    simp only [dZeroAlt3_apply, Rep.adjoint_act_apply,
      hf (v 0) (v 1) (v 2), Ring.bracket_cycle (v 1) (v 2) (f (v 0)),
      Ring.bracket_cycle (v 2) (f (v 0)) (v 1), Ring.bracket_cycle (v 2) (v 0) (f (v 1))]
    abel

end DegreeZeroAlt

end Cochain

/-! ### Alternating 2-cocycles and `Φ`-twisted semidirect product 3-Lie algebras -/

/-- The 8-term 2-cocycle condition for an alternating trilinear map `Φ : L [⋀^Fin 3]→ₗ[R] V` with
coefficients in a Kasymov representation `ρ : Rep R L V`. -/
@[expose] def IsCocycle2 (R : Type u) (L : Type v) (V : Type w)
    [CommRing R] [Ring L] [Algebra R L] [AddCommGroup V] [Module R V]
    (ρ : Rep R L V) (Φ : L [⋀^Fin 3]→ₗ[R] V) : Prop :=
  ∀ x₁ x₂ x₃ x₄ x₅ : L,
    Φ ![x₁, x₂, ⦃x₃, x₄, x₅⦄] -
      Φ ![⦃x₁, x₂, x₃⦄, x₄, x₅] -
      Φ ![x₃, ⦃x₁, x₂, x₄⦄, x₅] -
      Φ ![x₃, x₄, ⦃x₁, x₂, x₅⦄] +
      ρ.act x₁ x₂ (Φ ![x₃, x₄, x₅]) -
      ρ.act x₃ x₄ (Φ ![x₁, x₂, x₅]) -
      ρ.act x₄ x₅ (Φ ![x₁, x₂, x₃]) -
      ρ.act x₅ x₃ (Φ ![x₁, x₂, x₄]) = 0

section Cocycle2API

variable {R : Type u} {L : Type v} {V : Type w}
variable [CommRing R] [Ring L] [Algebra R L] [AddCommGroup V] [Module R V]

/-- Definitional unfolding of `ThreeLie.IsCocycle2`. -/
theorem isCocycle2_def (ρ : Rep R L V) (Φ : L [⋀^Fin 3]→ₗ[R] V) :
    IsCocycle2 R L V ρ Φ =
      ∀ x₁ x₂ x₃ x₄ x₅ : L,
        Φ ![x₁, x₂, ⦃x₃, x₄, x₅⦄] - Φ ![⦃x₁, x₂, x₃⦄, x₄, x₅] -
          Φ ![x₃, ⦃x₁, x₂, x₄⦄, x₅] - Φ ![x₃, x₄, ⦃x₁, x₂, x₅⦄] +
          ρ.act x₁ x₂ (Φ ![x₃, x₄, x₅]) - ρ.act x₃ x₄ (Φ ![x₁, x₂, x₅]) -
          ρ.act x₄ x₅ (Φ ![x₁, x₂, x₃]) - ρ.act x₅ x₃ (Φ ![x₁, x₂, x₄]) = 0 := rfl

/-- Characterization of `ThreeLie.IsCocycle2` by the 8-term identity. -/
theorem isCocycle2_iff (ρ : Rep R L V) (Φ : L [⋀^Fin 3]→ₗ[R] V) :
    IsCocycle2 R L V ρ Φ ↔
      ∀ x₁ x₂ x₃ x₄ x₅ : L,
        Φ ![x₁, x₂, ⦃x₃, x₄, x₅⦄] - Φ ![⦃x₁, x₂, x₃⦄, x₄, x₅] -
          Φ ![x₃, ⦃x₁, x₂, x₄⦄, x₅] - Φ ![x₃, x₄, ⦃x₁, x₂, x₅⦄] +
          ρ.act x₁ x₂ (Φ ![x₃, x₄, x₅]) - ρ.act x₃ x₄ (Φ ![x₁, x₂, x₅]) -
          ρ.act x₄ x₅ (Φ ![x₁, x₂, x₃]) - ρ.act x₅ x₃ (Φ ![x₁, x₂, x₄]) = 0 := Iff.rfl

/-- An alternating trilinear map `Φ : L [⋀^Fin 3]→ₗ[R] V` satisfies `IsCocycle2 R L V ρ Φ` if and
only if its curried wedge cochain `alt3ToWedgeLM R L V Φ` lies in the kernel of `Cochain.d1`. -/
theorem isCocycle2_iff_d1_eq_zero (ρ : Rep R L V) (Φ : L [⋀^Fin 3]→ₗ[R] V) :
    IsCocycle2 R L V ρ Φ ↔ Cochain.d1 R L V ρ (alt3ToWedgeLM R L V Φ) = 0 := by
  constructor
  · intro hΦ
    refine exterior2_ext fun x₁ x₂ ↦ exterior2_ext fun x₃ x₄ ↦ LinearMap.ext fun x₅ ↦ ?_
    rw [Cochain.d1_ιMulti]
    simp only [alt3ToWedgeLM_ιMulti, LinearMap.zero_apply]
    exact hΦ x₁ x₂ x₃ x₄ x₅
  · intro hd x₁ x₂ x₃ x₄ x₅
    have h := LinearMap.congr_fun
      (LinearMap.congr_fun
        (LinearMap.congr_fun hd (exteriorPower.ιMulti R 2 ![x₁, x₂]))
        (exteriorPower.ιMulti R 2 ![x₃, x₄]))
      x₅
    rw [Cochain.d1_ιMulti] at h
    simpa only [alt3ToWedgeLM_ιMulti, LinearMap.zero_apply] using h

variable (R L V) in
/-- The zero alternating trilinear map is a 2-cocycle. -/
theorem isCocycle2_zero (ρ : Rep R L V) : IsCocycle2 R L V ρ 0 := by
  rw [isCocycle2_iff_d1_eq_zero, map_zero, map_zero]

/-- Sum of two 2-cocycles is a 2-cocycle. -/
theorem IsCocycle2.add {ρ : Rep R L V} {Φ Ψ : L [⋀^Fin 3]→ₗ[R] V}
    (hΦ : IsCocycle2 R L V ρ Φ) (hΨ : IsCocycle2 R L V ρ Ψ) :
    IsCocycle2 R L V ρ (Φ + Ψ) := by
  rw [isCocycle2_iff_d1_eq_zero, map_add, map_add,
    (isCocycle2_iff_d1_eq_zero ρ Φ).mp hΦ, (isCocycle2_iff_d1_eq_zero ρ Ψ).mp hΨ, add_zero]

/-- Negation of a 2-cocycle is a 2-cocycle. -/
theorem IsCocycle2.neg {ρ : Rep R L V} {Φ : L [⋀^Fin 3]→ₗ[R] V}
    (hΦ : IsCocycle2 R L V ρ Φ) : IsCocycle2 R L V ρ (-Φ) := by
  rw [isCocycle2_iff_d1_eq_zero, map_neg, map_neg, (isCocycle2_iff_d1_eq_zero ρ Φ).mp hΦ]
  simp

/-- Difference of two 2-cocycles is a 2-cocycle. -/
theorem IsCocycle2.sub {ρ : Rep R L V} {Φ Ψ : L [⋀^Fin 3]→ₗ[R] V}
    (hΦ : IsCocycle2 R L V ρ Φ) (hΨ : IsCocycle2 R L V ρ Ψ) :
    IsCocycle2 R L V ρ (Φ - Ψ) := by
  rw [isCocycle2_iff_d1_eq_zero, map_sub, map_sub,
    (isCocycle2_iff_d1_eq_zero ρ Φ).mp hΦ, (isCocycle2_iff_d1_eq_zero ρ Ψ).mp hΨ, sub_self]

/-- Scalar multiple of a 2-cocycle is a 2-cocycle. -/
theorem IsCocycle2.smul {ρ : Rep R L V} {Φ : L [⋀^Fin 3]→ₗ[R] V} (r : R)
    (hΦ : IsCocycle2 R L V ρ Φ) : IsCocycle2 R L V ρ (r • Φ) := by
  rw [isCocycle2_iff_d1_eq_zero, map_smul, map_smul,
    (isCocycle2_iff_d1_eq_zero ρ Φ).mp hΦ, smul_zero]

/-- An alternating trilinear map `Φ : L [⋀^Fin 3]→ₗ[R] V` satisfies `IsCocycle2 R L V ρ Φ` if and
only if its embedded cochain `(Cochain.oneEquiv R L V).symm (alt3ToWedgeLM R L V Φ)` is killed by
`Cochain.d R L V ρ 1`. -/
theorem isCocycle2_iff_d_eq_zero (ρ : Rep R L V) (Φ : L [⋀^Fin 3]→ₗ[R] V) :
    IsCocycle2 R L V ρ Φ ↔
      Cochain.d R L V ρ 1 ((Cochain.oneEquiv R L V).symm (alt3ToWedgeLM R L V Φ)) = 0 := by
  rw [isCocycle2_iff_d1_eq_zero, Cochain.d1_apply]
  exact ⟨fun h ↦ (Cochain.twoEquiv R L V).injective (h.trans (map_zero _).symm),
    fun h ↦ by rw [h, map_zero]⟩

/-- Every degree-`0` coboundary `Cochain.dZeroAlt3 R L V ρ f` is an alternating 2-cocycle. -/
theorem isCocycle2_d_zero (ρ : Rep R L V) (f : L →ₗ[R] V) :
    IsCocycle2 R L V ρ (Cochain.dZeroAlt3 R L V ρ f) := by
  rw [isCocycle2_iff_d_eq_zero, ← Cochain.alt3ToCochain_apply,
    Cochain.alt3ToCochain_dZeroAlt3, Cochain.d_d_apply]

/-- Adding a degree-`0` coboundary preserves the `Fact (IsCocycle2 ...)` instance. -/
instance instFactIsCocycle2AddDZero {ρ : Rep R L V} {Φ : L [⋀^Fin 3]→ₗ[R] V}
    [h : Fact (IsCocycle2 R L V ρ Φ)] {f : L →ₗ[R] V} :
    Fact (IsCocycle2 R L V ρ (Φ + Cochain.dZeroAlt3 R L V ρ f)) :=
  ⟨h.out.add (isCocycle2_d_zero ρ f)⟩

variable (R L) in
/-- For any 3-Lie `R`-algebra `L`, the ternary bracket `Algebra.bracketAlt R L` itself is a
2-cocycle with coefficients in the adjoint representation `Rep.adjoint R L`. -/
theorem isCocycle2_bracketAlt :
    IsCocycle2 R L L (Rep.adjoint R L) (Algebra.bracketAlt R L) := by
  intro x₁ x₂ x₃ x₄ x₅
  have h2 (a b c : L) : (![a, b, c] : Fin 3 → L) 2 = c := rfl
  simp only [Algebra.bracketAlt_apply, Matrix.cons_val_zero, Matrix.cons_val_one, h2,
    Rep.adjoint_act_apply]
  rw [Ring.bracket_cycle x₄ x₅ ⦃x₁, x₂, x₃⦄, Ring.bracket_cycle x₅ ⦃x₁, x₂, x₃⦄ x₄,
    Ring.bracket_cycle x₅ x₃ ⦃x₁, x₂, x₄⦄, Ring.fundamental_identity x₁ x₂ x₃ x₄ x₅]
  abel

end Cocycle2API

/-- The `Φ`-twisted semidirect product `L ⋉_Φ V` (abelian extension of `L` by `V`) associated to a
Kasymov representation `ρ : Rep R L V` and an alternating trilinear map `Φ : L [⋀^Fin 3]→ₗ[R] V`.
When `IsCocycle2 R L V ρ Φ` holds, `TwistedSemidirect R L V ρ Φ` carries a 3-Lie `R`-algebra
structure with bracket
`⦃(x, u), (y, v), (z, w)⦄ = (⦃x, y, z⦄, ρ.act x y w + ρ.act y z u + ρ.act z x v + Φ ![x, y, z])`.
-/
structure TwistedSemidirect (R : Type u) (L : Type v) (V : Type w)
    [CommRing R] [Ring L] [Algebra R L] [AddCommGroup V] [Module R V]
    (ρ : Rep R L V) (Φ : L [⋀^Fin 3]→ₗ[R] V) where
  /-- Base component in the 3-Lie algebra `L`. -/
  fst : L
  /-- Fiber component in the representation module `V`. -/
  snd : V

namespace TwistedSemidirect

/-- Two elements of `TwistedSemidirect R L V ρ Φ` are equal if both components coincide. -/
@[ext] theorem ext {R : Type u} {L : Type v} {V : Type w}
    [CommRing R] [Ring L] [Algebra R L] [AddCommGroup V] [Module R V]
    {ρ : Rep R L V} {Φ : L [⋀^Fin 3]→ₗ[R] V}
    {x y : TwistedSemidirect R L V ρ Φ} (h₁ : x.fst = y.fst) (h₂ : x.snd = y.snd) :
    x = y := by
  cases x; cases y; congr

section ModuleStructure

variable {R : Type u} {L : Type v} {V : Type w}
variable [CommRing R] [Ring L] [Algebra R L] [AddCommGroup V] [Module R V]
variable {ρ : Rep R L V} {Φ : L [⋀^Fin 3]→ₗ[R] V}

/-- Zero element `(0, 0)` of `TwistedSemidirect R L V ρ Φ`. -/
instance instZero : Zero (TwistedSemidirect R L V ρ Φ) := ⟨⟨0, 0⟩⟩

/-- Componentwise addition on `TwistedSemidirect R L V ρ Φ`. -/
instance instAdd : Add (TwistedSemidirect R L V ρ Φ) := ⟨fun x y ↦ ⟨x.fst + y.fst, x.snd + y.snd⟩⟩

/-- Componentwise negation on `TwistedSemidirect R L V ρ Φ`. -/
instance instNeg : Neg (TwistedSemidirect R L V ρ Φ) := ⟨fun x ↦ ⟨-x.fst, -x.snd⟩⟩

/-- Componentwise subtraction on `TwistedSemidirect R L V ρ Φ`. -/
instance instSub : Sub (TwistedSemidirect R L V ρ Φ) := ⟨fun x y ↦ ⟨x.fst - y.fst, x.snd - y.snd⟩⟩

/-- Componentwise `ℕ`-scalar multiplication on `TwistedSemidirect R L V ρ Φ`. -/
instance instSMulNat : SMul ℕ (TwistedSemidirect R L V ρ Φ) := ⟨fun n x ↦ ⟨n • x.fst, n • x.snd⟩⟩

/-- Componentwise `ℤ`-scalar multiplication on `TwistedSemidirect R L V ρ Φ`. -/
instance instSMulInt : SMul ℤ (TwistedSemidirect R L V ρ Φ) := ⟨fun k x ↦ ⟨k • x.fst, k • x.snd⟩⟩

/-- Componentwise `R`-scalar multiplication on `TwistedSemidirect R L V ρ Φ`. -/
instance instSMul : SMul R (TwistedSemidirect R L V ρ Φ) := ⟨fun r x ↦ ⟨r • x.fst, r • x.snd⟩⟩

/-- Default `Inhabited` instance on `TwistedSemidirect R L V ρ Φ`. -/
instance instInhabited : Inhabited (TwistedSemidirect R L V ρ Φ) := ⟨0⟩

/-- First projection of `0` in `TwistedSemidirect`. -/
@[simp] theorem zero_fst : (0 : TwistedSemidirect R L V ρ Φ).fst = 0 := rfl

/-- Second projection of `0` in `TwistedSemidirect`. -/
@[simp] theorem zero_snd : (0 : TwistedSemidirect R L V ρ Φ).snd = 0 := rfl

/-- First projection of addition in `TwistedSemidirect`. -/
@[simp] theorem add_fst (x y : TwistedSemidirect R L V ρ Φ) :
    (x + y).fst = x.fst + y.fst := rfl

/-- Second projection of addition in `TwistedSemidirect`. -/
@[simp] theorem add_snd (x y : TwistedSemidirect R L V ρ Φ) :
    (x + y).snd = x.snd + y.snd := rfl

/-- First projection of negation in `TwistedSemidirect`. -/
@[simp] theorem neg_fst (x : TwistedSemidirect R L V ρ Φ) : (-x).fst = -x.fst := rfl

/-- Second projection of negation in `TwistedSemidirect`. -/
@[simp] theorem neg_snd (x : TwistedSemidirect R L V ρ Φ) : (-x).snd = -x.snd := rfl

/-- First projection of subtraction in `TwistedSemidirect`. -/
@[simp] theorem sub_fst (x y : TwistedSemidirect R L V ρ Φ) :
    (x - y).fst = x.fst - y.fst := rfl

/-- Second projection of subtraction in `TwistedSemidirect`. -/
@[simp] theorem sub_snd (x y : TwistedSemidirect R L V ρ Φ) :
    (x - y).snd = x.snd - y.snd := rfl

/-- First projection of scalar multiplication in `TwistedSemidirect`. -/
@[simp] theorem smul_fst (r : R) (x : TwistedSemidirect R L V ρ Φ) :
    (r • x).fst = r • x.fst := rfl

/-- Second projection of scalar multiplication in `TwistedSemidirect`. -/
@[simp] theorem smul_snd (r : R) (x : TwistedSemidirect R L V ρ Φ) :
    (r • x).snd = r • x.snd := rfl

/-- Injectivity of the pair projection `x ↦ (x.fst, x.snd)`. -/
theorem toProdFun_injective :
    Function.Injective (fun x : TwistedSemidirect R L V ρ Φ ↦ (x.fst, x.snd)) :=
  fun _ _ h ↦ ext (congrArg Prod.fst h) (congrArg Prod.snd h)

/-- Componentwise additive commutative group structure on `TwistedSemidirect R L V ρ Φ`. -/
instance instAddCommGroup : AddCommGroup (TwistedSemidirect R L V ρ Φ) :=
  toProdFun_injective.addCommGroup (fun x ↦ (x.fst, x.snd)) rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Componentwise `R`-module structure on `TwistedSemidirect R L V ρ Φ`. -/
instance instModule : Module R (TwistedSemidirect R L V ρ Φ) :=
  toProdFun_injective.module R
    { toFun := fun x ↦ (x.fst, x.snd), map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ ↦ rfl)

/-- Canonical `R`-linear equivalence between `TwistedSemidirect R L V ρ Φ` and `L × V`. -/
@[expose] def toProd : TwistedSemidirect R L V ρ Φ ≃ₗ[R] L × V where
  toFun x := (x.fst, x.snd)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluation of `TwistedSemidirect.toProd`. -/
@[simp, grind =] theorem toProd_apply (x : TwistedSemidirect R L V ρ Φ) :
    toProd x = (x.fst, x.snd) := rfl

/-- First projection of `TwistedSemidirect.toProd.symm`. -/
@[simp, grind =] theorem toProd_symm_fst (p : L × V) :
    (toProd.symm p : TwistedSemidirect R L V ρ Φ).fst = p.1 := rfl

/-- Second projection of `TwistedSemidirect.toProd.symm`. -/
@[simp, grind =] theorem toProd_symm_snd (p : L × V) :
    (toProd.symm p : TwistedSemidirect R L V ρ Φ).snd = p.2 := rfl

end ModuleStructure

section ThreeLieStructure

variable {R : Type u} {L : Type v} {V : Type w}
variable [CommRing R] [Ring L] [Algebra R L] [AddCommGroup V] [Module R V]
variable {ρ : Rep R L V} {Φ : L [⋀^Fin 3]→ₗ[R] V}

/-- Explicit constructor equipping `TwistedSemidirect R L V ρ Φ` with its `Φ`-twisted
`ThreeLie.Ring` structure from a proof `hΦ : IsCocycle2 R L V ρ Φ`. -/
@[expose, instance_reducible]
def twistedSemidirectRing (hΦ : IsCocycle2 R L V ρ Φ) :
    Ring (TwistedSemidirect R L V ρ Φ) where
  toAddCommGroup := inferInstance
  bracket x y z :=
    ⟨⦃x.fst, y.fst, z.fst⦄,
      ρ.act x.fst y.fst z.snd + ρ.act y.fst z.fst x.snd +
        ρ.act z.fst x.fst y.snd + Φ ![x.fst, y.fst, z.fst]⟩
  add_bracket x₁ x₂ y z := by
    refine ext (Ring.add_bracket _ _ _ _) ?_
    have h := Φ.map_update_add ![x₁.fst, y.fst, z.fst] 0 x₁.fst x₂.fst
    rw [update_cons3_zero, update_cons3_zero, update_cons3_zero] at h
    simp only [add_fst, add_snd, ρ.act_add_left, ρ.act_add_right, LinearMap.add_apply, map_add, h]
    abel
  bracket_add_mid x y₁ y₂ z := by
    refine ext (Ring.bracket_add_mid _ _ _ _) ?_
    have h := Φ.map_update_add ![x.fst, y₁.fst, z.fst] 1 y₁.fst y₂.fst
    rw [update_cons3_one, update_cons3_one, update_cons3_one] at h
    simp only [add_fst, add_snd, ρ.act_add_left, ρ.act_add_right, LinearMap.add_apply, map_add, h]
    abel
  bracket_add_right x y z₁ z₂ := by
    refine ext (Ring.bracket_add_right _ _ _ _) ?_
    have h := Φ.map_update_add ![x.fst, y.fst, z₁.fst] 2 z₁.fst z₂.fst
    rw [update_cons3_two, update_cons3_two, update_cons3_two] at h
    simp only [add_fst, add_snd, ρ.act_add_left, ρ.act_add_right, LinearMap.add_apply, map_add, h]
    abel
  bracket_self_left x z := by
    refine ext (Ring.bracket_self_left _ _) ?_
    have hΦ0 : Φ ![x.fst, x.fst, z.fst] = 0 :=
      Φ.map_eq_zero_of_eq ![x.fst, x.fst, z.fst] (i := 0) (j := 1) rfl (by decide)
    simp only [zero_snd, ρ.act_self, LinearMap.zero_apply, hΦ0,
      ρ.act_swap x.fst z.fst, LinearMap.neg_apply]
    abel
  bracket_self_right x y := by
    refine ext (Ring.bracket_self_right _ _) ?_
    have hΦ0 : Φ ![x.fst, y.fst, y.fst] = 0 :=
      Φ.map_eq_zero_of_eq ![x.fst, y.fst, y.fst] (i := 1) (j := 2) rfl (by decide)
    simp only [zero_snd, ρ.act_self, LinearMap.zero_apply, hΦ0,
      ρ.act_swap x.fst y.fst, LinearMap.neg_apply]
    abel
  fundamental_identity x₁ x₂ x₃ x₄ x₅ := by
    refine ext (Ring.fundamental_identity _ _ _ _ _) ?_
    simp only [add_snd, map_add]
    rw [ρ.act_swap x₂.fst ⦃x₃.fst, x₄.fst, x₅.fst⦄,
      ρ.act_swap x₂.fst x₃.fst, ρ.act_swap x₂.fst x₄.fst, ρ.act_swap x₂.fst x₅.fst]
    simp only [LinearMap.neg_apply, map_neg]
    rw [eq_add_of_sub_eq (ρ.act_act_sub x₁.fst x₂.fst x₃.fst x₄.fst x₅.snd),
      eq_add_of_sub_eq (ρ.act_act_sub x₁.fst x₂.fst x₄.fst x₅.fst x₃.snd),
      eq_add_of_sub_eq (ρ.act_act_sub x₁.fst x₂.fst x₅.fst x₃.fst x₄.snd),
      ρ.act_bracket_apply x₃.fst x₄.fst x₅.fst x₂.fst x₁.snd,
      ρ.act_bracket_apply x₃.fst x₄.fst x₅.fst x₁.fst x₂.snd,
      ← eq_of_sub_eq_zero (hΦ x₁.fst x₂.fst x₃.fst x₄.fst x₅.fst)]
    abel

/-- Explicit constructor equipping `TwistedSemidirect R L V ρ Φ` with its `ThreeLie.Algebra R`
structure from `hΦ : IsCocycle2 R L V ρ Φ`. -/
@[expose, instance_reducible]
def twistedSemidirectAlgebra (hΦ : IsCocycle2 R L V ρ Φ) :
    @Algebra R (TwistedSemidirect R L V ρ Φ) _ (twistedSemidirectRing hΦ) :=
  let _ : Ring (TwistedSemidirect R L V ρ Φ) := twistedSemidirectRing hΦ
  { toModule := inferInstance
    smul_bracket := fun r x y z ↦ by
      refine ext (Algebra.smul_bracket r x.fst y.fst z.fst) ?_
      have h := Φ.map_update_smul ![x.fst, y.fst, z.fst] 0 r x.fst
      rw [update_cons3_zero, update_cons3_zero] at h
      dsimp [Ring.bracket]
      simp only [ρ.act_smul_left, ρ.act_smul_right,
        LinearMap.smul_apply, map_smul, h, smul_add] }

section FactInstances

variable [h : Fact (IsCocycle2 R L V ρ Φ)]

/-- `ThreeLie.Ring` instance on `TwistedSemidirect R L V ρ Φ` under `[Fact (IsCocycle2 R L V ρ Φ)]`.
-/
instance instThreeLieRing : Ring (TwistedSemidirect R L V ρ Φ) :=
  twistedSemidirectRing h.out

/-- `ThreeLie.Algebra R` instance on `TwistedSemidirect R L V ρ Φ` under
`[Fact (IsCocycle2 R L V ρ Φ)]`. -/
instance instThreeLieAlgebra : Algebra R (TwistedSemidirect R L V ρ Φ) :=
  twistedSemidirectAlgebra h.out

end FactInstances

/-- `ThreeLie.Ring` instance on the untwisted semidirect product `TwistedSemidirect R L V ρ 0`. -/
instance instThreeLieRingZero : Ring (TwistedSemidirect R L V ρ 0) :=
  twistedSemidirectRing (isCocycle2_zero R L V ρ)

/-- `ThreeLie.Algebra R` instance on the untwisted semidirect product
`TwistedSemidirect R L V ρ 0`. -/
instance instThreeLieAlgebraZero : Algebra R (TwistedSemidirect R L V ρ 0) :=
  twistedSemidirectAlgebra (isCocycle2_zero R L V ρ)

/-- First projection of the ternary bracket in `TwistedSemidirect`. -/
@[simp, grind =] theorem bracket_fst [Fact (IsCocycle2 R L V ρ Φ)]
    (x y z : TwistedSemidirect R L V ρ Φ) :
    ⦃x, y, z⦄.fst = ⦃x.fst, y.fst, z.fst⦄ := rfl

/-- Second projection of the ternary bracket in `TwistedSemidirect`. -/
@[simp, grind =] theorem bracket_snd [Fact (IsCocycle2 R L V ρ Φ)]
    (x y z : TwistedSemidirect R L V ρ Φ) :
    ⦃x, y, z⦄.snd =
      ρ.act x.fst y.fst z.snd + ρ.act y.fst z.fst x.snd +
        ρ.act z.fst x.fst y.snd + Φ ![x.fst, y.fst, z.fst] := rfl

/-- Explicit constructor evaluation of the ternary bracket on `TwistedSemidirect`. -/
@[simp] theorem bracket_mk [Fact (IsCocycle2 R L V ρ Φ)] (x y z : L) (u v w : V) :
    (⦃(⟨x, u⟩ : TwistedSemidirect R L V ρ Φ), ⟨y, v⟩, ⟨z, w⟩⦄) =
      ⟨⦃x, y, z⦄, ρ.act x y w + ρ.act y z u + ρ.act z x v + Φ ![x, y, z]⟩ := rfl

/-- Canonical 3-Lie algebra projection `(x, u) ↦ x` of the abelian extension
`TwistedSemidirect R L V ρ Φ → L`. -/
@[expose] def fstHom [Fact (IsCocycle2 R L V ρ Φ)] : Hom R (TwistedSemidirect R L V ρ Φ) L where
  toLinearMap := { toFun := fst, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  map_bracket' _ _ _ := rfl

/-- Evaluation of `TwistedSemidirect.fstHom`. -/
@[simp] theorem fstHom_apply [Fact (IsCocycle2 R L V ρ Φ)]
    (x : TwistedSemidirect R L V ρ Φ) : fstHom x = x.fst := rfl

/-- Zero-section 3-Lie algebra homomorphism `L → TwistedSemidirect R L V ρ 0` splitting `fstHom`
for the untwisted semidirect product (`Φ = 0`). -/
@[expose] def inlHom : Hom R L (TwistedSemidirect R L V ρ 0) where
  toLinearMap :=
    { toFun := fun x ↦ ⟨x, 0⟩
      map_add' := fun _ _ ↦ by ext <;> simp
      map_smul' := fun _ _ ↦ by ext <;> simp }
  map_bracket' _ _ _ := by
    refine ext rfl ?_
    dsimp [Ring.bracket]
    simp

/-- First projection of `TwistedSemidirect.inlHom`. -/
@[simp] theorem inlHom_fst (x : L) : (inlHom x : TwistedSemidirect R L V ρ 0).fst = x := rfl

/-- Second projection of `TwistedSemidirect.inlHom`. -/
@[simp] theorem inlHom_snd (x : L) : (inlHom x : TwistedSemidirect R L V ρ 0).snd = 0 := rfl

/-- Cohomologous 2-cocycles `Φ + dZeroAlt3 f` and `Φ` define canonically isomorphic abelian
extension 3-Lie algebras via `(x, u) ↦ (x, u + f x)`. -/
@[expose] def equivOfCoboundary (f : L →ₗ[R] V)
    [Fact (IsCocycle2 R L V ρ Φ)]
    [Fact (IsCocycle2 R L V ρ (Φ + Cochain.dZeroAlt3 R L V ρ f))] :
    Equiv R (TwistedSemidirect R L V ρ (Φ + Cochain.dZeroAlt3 R L V ρ f))
      (TwistedSemidirect R L V ρ Φ) where
  toLinearEquiv :=
    { toFun := fun x ↦ ⟨x.fst, x.snd + f x.fst⟩
      invFun := fun y ↦ ⟨y.fst, y.snd - f y.fst⟩
      left_inv := fun x ↦ ext rfl (add_sub_cancel_right x.snd (f x.fst))
      right_inv := fun y ↦ ext rfl (sub_add_cancel y.snd (f y.fst))
      map_add' := fun x y ↦ by refine ext rfl ?_; simp only [add_fst, add_snd, map_add]; abel
      map_smul' := fun r x ↦ by refine ext rfl ?_; simp [smul_add] }
  map_bracket' x y z := by
    refine ext rfl ?_
    have h2 : (![x.fst, y.fst, z.fst] : Fin 3 → L) 2 = z.fst := rfl
    have hadd : (Φ + Cochain.dZeroAlt3 R L V ρ f) ![x.fst, y.fst, z.fst] =
        Φ ![x.fst, y.fst, z.fst] + Cochain.dZeroAlt3 R L V ρ f ![x.fst, y.fst, z.fst] := rfl
    simp only [bracket_fst, bracket_snd, hadd, Cochain.dZeroAlt3_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, h2, map_add]
    abel

/-- First projection of `TwistedSemidirect.equivOfCoboundary`. -/
@[simp] theorem equivOfCoboundary_fst (f : L →ₗ[R] V)
    [Fact (IsCocycle2 R L V ρ Φ)]
    [Fact (IsCocycle2 R L V ρ (Φ + Cochain.dZeroAlt3 R L V ρ f))]
    (x : TwistedSemidirect R L V ρ (Φ + Cochain.dZeroAlt3 R L V ρ f)) :
    (equivOfCoboundary f x).fst = x.fst := rfl

/-- Second projection of `TwistedSemidirect.equivOfCoboundary`. -/
@[simp] theorem equivOfCoboundary_snd (f : L →ₗ[R] V)
    [Fact (IsCocycle2 R L V ρ Φ)]
    [Fact (IsCocycle2 R L V ρ (Φ + Cochain.dZeroAlt3 R L V ρ f))]
    (x : TwistedSemidirect R L V ρ (Φ + Cochain.dZeroAlt3 R L V ρ f)) :
    (equivOfCoboundary f x).snd = x.snd + f x.fst := rfl

end ThreeLieStructure

end TwistedSemidirect

end ThreeLie
