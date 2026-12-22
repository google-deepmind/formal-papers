module

public import PaperLib.AlgebraicTopology.Cohomology.Nilpotency
public import TauCeti.RingTheory.GradedAlgebra.DirectSum

import Mathlib.Algebra.CharP.Algebra
import TauCeti.AlgebraicTopology.Cohomology.GradedCommutativity

/-!
# Graded Singular Cohomology Ring and Mod-Two Cohomology Algebra

This module equips the external direct sum
`TopCat.SingularCohomologyRing X K = ⨁ n : ℕ, Hⁿ(X; K)` over any commutative ring `K` with its
canonical `ℕ`-graded `K`-algebra structure induced by the Alexander--Whitney cup product
`TopCat.singularCup` and unit `TopCat.singularCohomologyOne`, establishes Koszul graded
commutativity and strict commutativity in characteristic `2` (`DirectSum.GCommRing`), and develops
the specialized mod-`2` cohomology algebra `TopCat.ModTwoCohomologyRing X` together with its
internal `GradedAlgebra` decomposition `TopCat.modTwoCohomologyPiece`, contravariant functoriality,
homotopy invariance, and point / empty-space witnesses.

## Main declarations

- `TopCat.instGOneSingularCohomology`, `TopCat.instGMulSingularCohomology`,
  `TopCat.instGRingSingularCohomology`, `TopCat.instGAlgebraSingularCohomology`,
  `TopCat.instGCommRingSingularCohomology`: externally graded ring, `K`-algebra, and
  characteristic-`2` commutative graded ring instances on `n ↦ Hⁿ(X; K)`.
- `TopCat.SingularCohomologyRing`, `TopCat.singularCohomologyRing_one`,
  `TopCat.singularCohomologyRing_of_mul_of`,
  `TopCat.singularCohomologyRing_of_mul_of_gradedComm`: the graded singular cohomology `K`-algebra
  with cup-product multiplication and Koszul graded commutativity.
- `TopCat.singularCohomologyRingMap`, `TopCat.singularCohomologyRingMap_eq_of_homotopy`,
  `TopCat.singularCohomologyRingEquivOfHomotopyEquiv`: contravariant `K`-algebra pullback maps and
  homotopy invariance.
- `TopCat.modTwoCohomology`, `TopCat.ModTwoCohomologyRing`: the degree-`n` mod-`2` singular
  cohomology and the commutative graded `(ZMod 2)`-algebra `H^*(X; ℤ/2ℤ)`.
- `TopCat.modTwoCohomologyRing_add_self`, `TopCat.modTwoCohomologyRing_neg_eq_self`,
  `TopCat.modTwoCohomologyRing_two_eq_zero`, `TopCat.instCharPModTwoCohomologyRing`:
  characteristic-`2` identities on `X.ModTwoCohomologyRing`.
- `TopCat.modTwoCohomologyPiece`, `TopCat.modTwoCohomologyPieceEquiv`,
  `TopCat.instGradedAlgebraModTwoCohomologyPiece`: internal `ℕ`-graded `GradedAlgebra` submodule
  pieces of `X.ModTwoCohomologyRing` (compatible with `AlgebraicTopology.SteenrodSquares` and
  `AlgebraicTopology.IsSteenrodAlgebra`).
- `TopCat.modTwoCohomologyRingMap`, `TopCat.modTwoCohomologyRingMap_eq_of_homotopy`,
  `TopCat.modTwoCohomologyRingEquivOfHomotopyEquiv`: contravariant `(ZMod 2)`-algebra pullback
  homomorphisms, degree-piece preservation, and homotopy invariance.
- `TopCat.singularCohomologyRingPointAlgEquiv`, `TopCat.modTwoCohomologyRingPUnitAlgEquiv`,
  `TopCat.nontrivial_modTwoCohomologyRing_punit`, `TopCat.eq_zero_of_pos_modTwoCohomology_punit`,
  `TopCat.subsingleton_modTwoCohomologyRing_pempty`: point and empty-space witnesses.

## References

* Uroš A. Colović, Milica Jovanović, Branislav I. Prvulović, *Cohomology rings of oriented
  Grassmann manifolds $\widetilde G_{2^t,4}$*, arXiv:2410.09323 (2024) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory
open scoped DirectSum

universe u

namespace TopCat

/-! ### General graded singular cohomology ring over a commutative ring -/

section SingularCohomologyRing

variable (X : TopCat.{u}) (K : Type u) [CommRing K]

/-- On the tensor unit `ModuleCat.of K K = 𝟙_ (ModuleCat K)`, the singular cup product formed
with the right unitor `(ρ_ (ModuleCat.of K K)).hom` (as in `TauCeti.gysinCupEuler`) coincides with
the cup product formed with the left unitor `(λ_ (𝟙_ (ModuleCat K))).hom`. -/
theorem singularCup_rightUnitor_eq_leftUnitor (p q n : ℕ) (h : p + q = n) :
    X.singularCup K (λ_ (𝟙_ (ModuleCat.{u} K))).inv (ρ_ (ModuleCat.of K K)).hom p q n h =
      X.singularCup K (λ_ (𝟙_ (ModuleCat.{u} K))).inv (λ_ (𝟙_ (ModuleCat.{u} K))).hom p q n h := by
  have hunitor : (ρ_ (𝟙_ (ModuleCat.{u} K))).hom = (λ_ (𝟙_ (ModuleCat.{u} K))).hom := by
    rw [unitors_equal]
  exact congrArg (fun μ ↦ X.singularCup K (λ_ (𝟙_ (ModuleCat.{u} K))).inv μ p q n h) hunitor

private lemma cast_singularCup_eq {p q n₁ n₂ : ℕ} (h₁ : p + q = n₁) (h₂ : p + q = n₂)
    (a : X.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) p)
    (b : X.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) q) :
    HEq (X.singularCup K (λ_ (𝟙_ (ModuleCat.{u} K))).inv (λ_ (𝟙_ (ModuleCat.{u} K))).hom
        p q n₁ h₁ a b)
      (X.singularCup K (λ_ (𝟙_ (ModuleCat.{u} K))).inv (λ_ (𝟙_ (ModuleCat.{u} K))).hom
        p q n₂ h₂ a b) := by
  subst h₁; subst h₂; rfl

private lemma singularCup_unit_coassoc :
    (λ_ (𝟙_ (ModuleCat.{u} K))).inv ≫
        (λ_ (𝟙_ (ModuleCat.{u} K))).inv ▷ 𝟙_ (ModuleCat.{u} K) ≫
        (α_ (𝟙_ (ModuleCat.{u} K)) (𝟙_ (ModuleCat.{u} K)) (𝟙_ (ModuleCat.{u} K))).hom =
      (λ_ (𝟙_ (ModuleCat.{u} K))).inv ≫
        𝟙_ (ModuleCat.{u} K) ◁ (λ_ (𝟙_ (ModuleCat.{u} K))).inv := by
  monoidal

private lemma singularCup_unit_assoc :
    (λ_ (𝟙_ (ModuleCat.{u} K))).hom ▷ 𝟙_ (ModuleCat.{u} K) ≫
        (λ_ (𝟙_ (ModuleCat.{u} K))).hom =
      (α_ (𝟙_ (ModuleCat.{u} K)) (𝟙_ (ModuleCat.{u} K)) (𝟙_ (ModuleCat.{u} K))).hom ≫
        𝟙_ (ModuleCat.{u} K) ◁ (λ_ (𝟙_ (ModuleCat.{u} K))).hom ≫
        (λ_ (𝟙_ (ModuleCat.{u} K))).hom := by
  monoidal

private lemma singularCup_unit_comm :
    (β_ (𝟙_ (ModuleCat.{u} K)) (𝟙_ (ModuleCat.{u} K))).hom ≫ (λ_ (𝟙_ (ModuleCat.{u} K))).hom =
      (λ_ (𝟙_ (ModuleCat.{u} K))).hom := by
  rw [braiding_tensorUnit_left, ← unitors_inv_equal, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]

/-- Degree-zero graded identity `X.singularCohomologyOne K` for singular cohomology over `K`. -/
instance instGOneSingularCohomology :
    GradedMonoid.GOne fun n : ℕ ↦
      (X.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n : Type u) where
  one := X.singularCohomologyOne K

/-- Graded multiplication on `n ↦ Hⁿ(X; K)` induced by the Alexander--Whitney cup product
`TopCat.singularCup`. -/
instance instGMulSingularCohomology :
    GradedMonoid.GMul fun n : ℕ ↦
      (X.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n : Type u) where
  mul {p q} a b :=
    X.singularCup K (λ_ (𝟙_ (ModuleCat.{u} K))).inv (λ_ (𝟙_ (ModuleCat.{u} K))).hom
      p q (p + q) rfl a b

/-- Externally graded ring structure (`DirectSum.GRing`) on `n ↦ Hⁿ(X; K)`. -/
instance instGRingSingularCohomology :
    DirectSum.GRing fun n : ℕ ↦
      (X.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n : Type u) where
  one_mul := fun ⟨n, a⟩ ↦ by
    refine Sigma.ext (Nat.zero_add n) ?_
    exact (cast_singularCup_eq X K rfl (Nat.zero_add n) _ a).trans
      (heq_of_eq (X.singularCup_singularCohomologyOne_left K (Nat.zero_add n) a))
  mul_one := fun ⟨n, a⟩ ↦ by
    refine Sigma.ext (Nat.add_zero n) ?_
    have hr := X.singularCup_singularCohomologyOne_right K (Nat.add_zero n) a
    rw [eqToHom_refl, ModuleCat.id_apply] at hr
    exact (cast_singularCup_eq X K rfl (Nat.add_zero n) a _).trans (heq_of_eq hr)
  mul_assoc := fun ⟨p, a⟩ ⟨q, b⟩ ⟨r, c⟩ ↦ by
    refine Sigma.ext (Nat.add_assoc p q r) ?_
    have hassoc := TopCat.singularCup_assoc X K (singularCup_unit_coassoc K)
      (singularCup_unit_assoc K) rfl rfl rfl (Nat.add_assoc p q r).symm a b c
    exact (heq_of_eq hassoc).trans
      (cast_singularCup_eq X K (Nat.add_assoc p q r).symm rfl a _)
  mul_zero {p q} a :=
    (X.singularCup K (λ_ (𝟙_ (ModuleCat.{u} K))).inv (λ_ (𝟙_ (ModuleCat.{u} K))).hom
      p q (p + q) rfl a).map_zero
  zero_mul {p q} b :=
    LinearMap.congr_fun
      (map_zero (X.singularCup K (λ_ (𝟙_ (ModuleCat.{u} K))).inv (λ_ (𝟙_ (ModuleCat.{u} K))).hom
        p q (p + q) rfl)) b
  mul_add {p q} a b₁ b₂ :=
    (X.singularCup K (λ_ (𝟙_ (ModuleCat.{u} K))).inv (λ_ (𝟙_ (ModuleCat.{u} K))).hom
      p q (p + q) rfl a).map_add b₁ b₂
  add_mul {p q} a₁ a₂ b :=
    LinearMap.congr_fun
      ((X.singularCup K (λ_ (𝟙_ (ModuleCat.{u} K))).inv (λ_ (𝟙_ (ModuleCat.{u} K))).hom
        p q (p + q) rfl).map_add a₁ a₂) b
  natCast n := (n : K) • X.singularCohomologyOne K
  natCast_zero := by simp
  natCast_succ n := by
    change ((n + 1 : ℕ) : K) • X.singularCohomologyOne K =
      (n : K) • X.singularCohomologyOne K + X.singularCohomologyOne K
    rw [Nat.cast_succ, add_smul, one_smul]
  intCast n := (n : K) • X.singularCohomologyOne K
  intCast_ofNat n := by simp
  intCast_negSucc_ofNat n := by
    change (Int.negSucc n : K) • X.singularCohomologyOne K =
      -(((n + 1 : ℕ) : K) • X.singularCohomologyOne K)
    rw [Int.cast_negSucc, neg_smul]

/-- Externally graded `K`-algebra structure (`DirectSum.GAlgebra`) on `n ↦ Hⁿ(X; K)`. -/
instance instGAlgebraSingularCohomology :
    DirectSum.GAlgebra K fun n : ℕ ↦
      (X.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n : Type u) where
  toFun := (LinearMap.toSpanSingleton K _ (X.singularCohomologyOne K)).toAddMonoidHom
  map_one := one_smul K _
  map_mul r s := by
    refine Sigma.ext rfl (heq_of_eq ?_)
    change (r * s) • X.singularCohomologyOne K =
      X.singularCup K (λ_ (𝟙_ (ModuleCat.{u} K))).inv (λ_ (𝟙_ (ModuleCat.{u} K))).hom
        0 0 0 rfl (r • X.singularCohomologyOne K) (s • X.singularCohomologyOne K)
    rw [LinearMap.map_smul₂, map_smul, X.singularCup_singularCohomologyOne_left K rfl, smul_smul]
  commutes r := fun ⟨n, a⟩ ↦ by
    refine Sigma.ext ((Nat.zero_add n).trans (Nat.add_zero n).symm) ?_
    have hL : X.singularCup K (λ_ (𝟙_ (ModuleCat.{u} K))).inv (λ_ (𝟙_ (ModuleCat.{u} K))).hom
        0 n n (Nat.zero_add n) (r • X.singularCohomologyOne K) a = r • a := by
      rw [LinearMap.map_smul₂, X.singularCup_singularCohomologyOne_left K (Nat.zero_add n)]
    have hR : X.singularCup K (λ_ (𝟙_ (ModuleCat.{u} K))).inv (λ_ (𝟙_ (ModuleCat.{u} K))).hom
        n 0 n (Nat.add_zero n) a (r • X.singularCohomologyOne K) = r • a := by
      rw [map_smul, X.singularCup_singularCohomologyOne_right K (Nat.add_zero n), eqToHom_refl,
        ModuleCat.id_apply]
    exact (cast_singularCup_eq X K rfl (Nat.zero_add n) _ a).trans
      ((heq_of_eq (hL.trans hR.symm)).trans (cast_singularCup_eq X K (Nat.add_zero n) rfl a _))
  smul_def r := fun ⟨n, a⟩ ↦ by
    refine Sigma.ext (Nat.zero_add n).symm ?_
    have hL : X.singularCup K (λ_ (𝟙_ (ModuleCat.{u} K))).inv (λ_ (𝟙_ (ModuleCat.{u} K))).hom
        0 n n (Nat.zero_add n) (r • X.singularCohomologyOne K) a = r • a := by
      rw [LinearMap.map_smul₂, X.singularCup_singularCohomologyOne_left K (Nat.zero_add n)]
    exact (heq_of_eq hL.symm).trans (cast_singularCup_eq X K (Nat.zero_add n) rfl _ a)

/-- Over any commutative ring `K` of characteristic `2` (such as `ZMod 2`), Koszul signs collapse
to `1`, equipping `n ↦ Hⁿ(X; K)` with a strictly commutative graded ring structure
`DirectSum.GCommRing`. -/
instance instGCommRingSingularCohomology [CharP K 2] :
    DirectSum.GCommRing fun n : ℕ ↦
      (X.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n : Type u) :=
  { instGRingSingularCohomology X K with
    mul_comm := fun ⟨p, a⟩ ⟨q, b⟩ ↦ by
      refine Sigma.ext (Nat.add_comm p q) ?_
      have hcomm := TopCat.singularCup_gradedComm_tensorUnit X K (singularCup_unit_comm K)
        (Nat.add_comm q p) b a
      have hsign : ((-1 : ℤ) ^ (q * p)) •
          X.singularCup K (λ_ (𝟙_ (ModuleCat.{u} K))).inv (λ_ (𝟙_ (ModuleCat.{u} K))).hom
            q p (p + q) (Nat.add_comm q p) b a =
          X.singularCup K (λ_ (𝟙_ (ModuleCat.{u} K))).inv (λ_ (𝟙_ (ModuleCat.{u} K))).hom
            q p (p + q) (Nat.add_comm q p) b a := by
        rw [← Int.cast_smul_eq_zsmul K]
        have h1 : (((-1 : ℤ) ^ (q * p) : ℤ) : K) = 1 := by
          push_cast
          rw [CharTwo.neg_eq (1 : K), one_pow]
        rw [h1, one_smul]
      rw [hsign] at hcomm
      exact (heq_of_eq hcomm).trans (cast_singularCup_eq X K (Nat.add_comm q p) rfl b a) }

/-- The graded singular cohomology `K`-algebra `⨁ n : ℕ, Hⁿ(X; K)` of a topological space `X`
over a commutative ring `K`. Carries canonical `Ring` (and `CommRing` under `[CharP K 2]`),
`Algebra K`, and `GradedAlgebra (DirectSum.summand K _)` instances. -/
abbrev SingularCohomologyRing : Type u :=
  ⨁ n : ℕ, X.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n

/-- The multiplicative identity of `X.SingularCohomologyRing K` is `DirectSum.of _ 0` applied to
`X.singularCohomologyOne K`. -/
theorem singularCohomologyRing_one :
    (1 : X.SingularCohomologyRing K) =
      DirectSum.of (fun n : ℕ ↦
          (X.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n : Type u))
        0 (X.singularCohomologyOne K) :=
  rfl

/-- Multiplication of homogeneous classes in `X.SingularCohomologyRing K` is given by
`TopCat.singularCup`. -/
theorem singularCohomologyRing_of_mul_of (p q : ℕ)
    (a : X.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) p)
    (b : X.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) q) :
    DirectSum.of (fun n : ℕ ↦
        (X.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n : Type u)) p a *
      DirectSum.of (fun n : ℕ ↦
        (X.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n : Type u)) q b =
      DirectSum.of (fun n : ℕ ↦
        (X.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n : Type u)) (p + q)
        (X.singularCup K (λ_ (𝟙_ (ModuleCat.{u} K))).inv (λ_ (𝟙_ (ModuleCat.{u} K))).hom
          p q (p + q) rfl a b) :=
  DirectSum.of_mul_of (A := fun n : ℕ ↦
    (X.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n : Type u)) a b

/-- Homogeneous multiplication in `X.SingularCohomologyRing K` is Koszul graded-commutative:
`of q b * of p a = ((-1 : ℤ) ^ (p * q)) • (of p a * of q b)`. -/
theorem singularCohomologyRing_of_mul_of_gradedComm (p q : ℕ)
    (a : X.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) p)
    (b : X.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) q) :
    DirectSum.of (fun n : ℕ ↦
        (X.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n : Type u)) q b *
      DirectSum.of (fun n : ℕ ↦
        (X.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n : Type u)) p a =
      ((-1 : ℤ) ^ (p * q)) •
        (DirectSum.of (fun n : ℕ ↦
          (X.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n : Type u)) p a *
        DirectSum.of (fun n : ℕ ↦
          (X.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n : Type u)) q b) := by
  rw [singularCohomologyRing_of_mul_of, singularCohomologyRing_of_mul_of, ← map_zsmul]
  refine DirectSum.of_eq_of_gradedMonoid_eq (Sigma.ext (Nat.add_comm q p) ?_)
  have hcomm := TopCat.singularCup_gradedComm_tensorUnit X K (singularCup_unit_comm K)
    (rfl : p + q = p + q) a b
  exact (cast_singularCup_eq X K rfl (Nat.add_comm q p) b a).trans (heq_of_eq hcomm)

variable {X}

/-- Contravariant `K`-algebra homomorphism `f^* : H^*(Y; K) →ₐ[K] H^*(X; K)` induced by a
continuous map `f : X ⟶ Y`. -/
def singularCohomologyRingMap {Y : TopCat.{u}} (f : X ⟶ Y) :
    Y.SingularCohomologyRing K →ₐ[K] X.SingularCohomologyRing K :=
  DirectSum.toAlgebra K
    (fun n ↦ (Y.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n : Type u))
    (fun n ↦ (DirectSum.lof K ℕ
      (fun m ↦ (X.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) m : Type u)) n).comp
      (TopCat.singularCohomologyMap f n).hom)
    (by
      change DirectSum.of (fun n ↦
          (X.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n : Type u)) 0
          (TopCat.singularCohomologyMap f 0 (Y.singularCohomologyOne K)) =
        DirectSum.of (fun n ↦
          (X.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n : Type u)) 0
          (X.singularCohomologyOne K)
      rw [TopCat.singularCohomologyMap_singularCohomologyOne])
    (fun {p q} a b ↦ by
      change DirectSum.of (fun n ↦
          (X.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n : Type u)) (p + q)
          (TopCat.singularCohomologyMap f (p + q)
            (Y.singularCup K (λ_ (𝟙_ (ModuleCat.{u} K))).inv (λ_ (𝟙_ (ModuleCat.{u} K))).hom
              p q (p + q) rfl a b)) =
        DirectSum.of (fun n ↦
          (X.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n : Type u)) p
          (TopCat.singularCohomologyMap f p a) *
        DirectSum.of (fun n ↦
          (X.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n : Type u)) q
          (TopCat.singularCohomologyMap f q b)
      rw [singularCohomologyRing_of_mul_of]
      exact congrArg (DirectSum.of (fun n ↦
          (X.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n : Type u)) (p + q))
        (TopCat.singularCup_naturality f K (λ_ (𝟙_ (ModuleCat.{u} K))).inv
          (λ_ (𝟙_ (ModuleCat.{u} K))).hom p q (p + q) rfl a b).symm)

/-- Definitional unfolding of `TopCat.singularCohomologyRingMap`. -/
theorem singularCohomologyRingMap_def {Y : TopCat.{u}} (f : X ⟶ Y) :
    singularCohomologyRingMap K f =
      DirectSum.toAlgebra K
        (fun n ↦ (Y.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n : Type u))
        (fun n ↦ (DirectSum.lof K ℕ
          (fun m ↦
            (X.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) m : Type u)) n).comp
          (TopCat.singularCohomologyMap f n).hom)
        (by
          change DirectSum.of (fun n ↦
              (X.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n : Type u)) 0
              (TopCat.singularCohomologyMap f 0 (Y.singularCohomologyOne K)) =
            DirectSum.of (fun n ↦
              (X.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n : Type u)) 0
              (X.singularCohomologyOne K)
          rw [TopCat.singularCohomologyMap_singularCohomologyOne])
        (fun {p q} a b ↦ by
          change DirectSum.of (fun n ↦
              (X.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n : Type u)) (p + q)
              (TopCat.singularCohomologyMap f (p + q)
                (Y.singularCup K (λ_ (𝟙_ (ModuleCat.{u} K))).inv (λ_ (𝟙_ (ModuleCat.{u} K))).hom
                  p q (p + q) rfl a b)) =
            DirectSum.of (fun n ↦
              (X.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n : Type u)) p
              (TopCat.singularCohomologyMap f p a) *
            DirectSum.of (fun n ↦
              (X.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n : Type u)) q
              (TopCat.singularCohomologyMap f q b)
          rw [singularCohomologyRing_of_mul_of]
          exact congrArg (DirectSum.of (fun n ↦
              (X.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n : Type u)) (p + q))
            (TopCat.singularCup_naturality f K (λ_ (𝟙_ (ModuleCat.{u} K))).inv
              (λ_ (𝟙_ (ModuleCat.{u} K))).hom p q (p + q) rfl a b).symm) :=
  rfl

/-- Evaluation of `singularCohomologyRingMap K f` on a homogeneous class `DirectSum.of _ n a`. -/
@[simp, grind =]
theorem singularCohomologyRingMap_of {Y : TopCat.{u}} (f : X ⟶ Y) (n : ℕ)
    (a : Y.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n) :
    singularCohomologyRingMap K f
        (DirectSum.of (fun m ↦
          (Y.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) m : Type u)) n a) =
      DirectSum.of (fun m ↦
          (X.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) m : Type u)) n
        (TopCat.singularCohomologyMap f n a) := by
  simp only [singularCohomologyRingMap, DirectSum.toAlgebra_apply]
  exact DirectSum.toSemiring_of
    (fun m ↦ ((DirectSum.lof K ℕ
      (fun l ↦ (X.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) l : Type u)) m).comp
      (TopCat.singularCohomologyMap f m).hom).toAddMonoidHom) _ _ n a

/-- Pullback along `𝟙 X` is the identity `K`-algebra homomorphism on
`X.SingularCohomologyRing K`. -/
@[simp]
theorem singularCohomologyRingMap_id (X : TopCat.{u}) :
    singularCohomologyRingMap K (𝟙 X) = AlgHom.id K (X.SingularCohomologyRing K) := by
  apply DirectSum.algHom_ext
  intro n a
  rw [singularCohomologyRingMap_of, TopCat.singularCohomologyMap_id]
  rfl

/-- Contravariant functoriality `(f ≫ g)^* = f^* ∘ g^*` for `singularCohomologyRingMap`. -/
theorem singularCohomologyRingMap_comp {Y Z : TopCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    singularCohomologyRingMap K (f ≫ g) =
      (singularCohomologyRingMap K f).comp (singularCohomologyRingMap K g) := by
  apply DirectSum.algHom_ext
  intro n a
  rw [AlgHom.comp_apply, singularCohomologyRingMap_of, singularCohomologyRingMap_of,
    singularCohomologyRingMap_of, TopCat.singularCohomologyMap_comp, ConcreteCategory.comp_apply]

/-- Homotopy invariance of `singularCohomologyRingMap`: homotopic maps induce equal `K`-algebra
homomorphisms on `SingularCohomologyRing`. -/
theorem singularCohomologyRingMap_eq_of_homotopy {Y : TopCat.{u}} {f g : X ⟶ Y}
    (H : ContinuousMap.Homotopy f.hom g.hom) :
    singularCohomologyRingMap K f = singularCohomologyRingMap K g := by
  apply DirectSum.algHom_ext
  intro n a
  rw [singularCohomologyRingMap_of, singularCohomologyRingMap_of,
    TopCat.Homotopy.congr_singularCohomologyMap H (ModuleCat.of K K) K (ModuleCat.of K K) n]

/-- A homotopy equivalence `e : X ≃ₕ Y` induces a contravariant `K`-algebra equivalence
`H^*(Y; K) ≃ₐ[K] H^*(X; K)`. -/
def singularCohomologyRingEquivOfHomotopyEquiv {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] (e : ContinuousMap.HomotopyEquiv X Y) :
    (TopCat.of Y).SingularCohomologyRing K ≃ₐ[K] (TopCat.of X).SingularCohomologyRing K :=
  AlgEquiv.ofAlgHom
    (singularCohomologyRingMap K (TopCat.ofHom e.toFun))
    (singularCohomologyRingMap K (TopCat.ofHom e.invFun))
    (by
      rw [← singularCohomologyRingMap_comp,
        singularCohomologyRingMap_eq_of_homotopy K
          (f := TopCat.ofHom e.toFun ≫ TopCat.ofHom e.invFun) (g := 𝟙 (TopCat.of X))
          e.left_inv.some,
        singularCohomologyRingMap_id])
    (by
      rw [← singularCohomologyRingMap_comp,
        singularCohomologyRingMap_eq_of_homotopy K
          (f := TopCat.ofHom e.invFun ≫ TopCat.ofHom e.toFun) (g := 𝟙 (TopCat.of Y))
          e.right_inv.some,
        singularCohomologyRingMap_id])

/-- Forward action of `singularCohomologyRingEquivOfHomotopyEquiv`. -/
@[simp, grind =]
theorem singularCohomologyRingEquivOfHomotopyEquiv_apply {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] (e : ContinuousMap.HomotopyEquiv X Y)
    (y : (TopCat.of Y).SingularCohomologyRing K) :
    singularCohomologyRingEquivOfHomotopyEquiv K e y =
      singularCohomologyRingMap K (TopCat.ofHom e.toFun) y :=
  rfl

/-- Inverse action of `singularCohomologyRingEquivOfHomotopyEquiv`. -/
@[simp, grind =]
theorem singularCohomologyRingEquivOfHomotopyEquiv_symm_apply {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] (e : ContinuousMap.HomotopyEquiv X Y)
    (x : (TopCat.of X).SingularCohomologyRing K) :
    (singularCohomologyRingEquivOfHomotopyEquiv K e).symm x =
      singularCohomologyRingMap K (TopCat.ofHom e.invFun) x :=
  rfl

/-- Degreewise linear map evaluating degree-`0` classes of a point on its unique vertex at `1 : K`,
and sending positive degrees to `0`. -/
def singularCohomologyPointEval (X : TopCat.{u}) [Unique X] :
    (n : ℕ) →
      (X.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n : Type u) →ₗ[K] K
  | 0 =>
    ((LinearMap.ringLmapEquivSelf K K K).toLinearMap.comp
      (ModuleCat.homLinearEquiv (R := K)).toLinearMap).comp
      (TauCeti.singularCohomologyPointZeroIso (ModuleCat.of K K) K (ModuleCat.of K K) X).hom.hom
  | _ + 1 => 0

/-- Definitional unfolding of `TopCat.singularCohomologyPointEval`. -/
theorem singularCohomologyPointEval_def (X : TopCat.{u}) [Unique X] :
    ∀ n : ℕ, singularCohomologyPointEval K X n =
      match n with
      | 0 =>
        ((LinearMap.ringLmapEquivSelf K K K).toLinearMap.comp
          (ModuleCat.homLinearEquiv (R := K)).toLinearMap).comp
          (TauCeti.singularCohomologyPointZeroIso (ModuleCat.of K K) K (ModuleCat.of K K) X).hom.hom
      | _ + 1 => 0
  | 0 => rfl
  | _ + 1 => rfl

/-- Evaluation of `singularCohomologyPointEval` in positive degrees is identically zero. -/
theorem singularCohomologyPointEval_of_ne_zero (X : TopCat.{u}) [Unique X] {n : ℕ} (hn : n ≠ 0)
    (a : X.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n) :
    singularCohomologyPointEval K X n a = 0 := by
  cases n with
  | zero => exact absurd rfl hn
  | succ n => rfl

/-- `singularCohomologyPointEval` sends the unit class `X.singularCohomologyOne K` to `1 : K`. -/
@[simp, grind =]
theorem singularCohomologyPointEval_zero_one (X : TopCat.{u}) [Unique X] :
    singularCohomologyPointEval K X 0 (X.singularCohomologyOne K) = 1 := by
  change ((TauCeti.singularCohomologyPointZeroIso (𝟙_ (ModuleCat.{u} K)) K
    (𝟙_ (ModuleCat.{u} K)) X).hom (X.singularCohomologyOne K)) (1 : K) = 1
  rw [TopCat.singularCohomologyOne_def,
    TauCeti.singularCohomologyPointZeroIso_hom_constSingularCocycle]
  rfl

/-- Every degree-`0` singular cohomology class on a point `X` is a scalar multiple of the unit
class `X.singularCohomologyOne K`. -/
theorem singularCohomologyPointEval_zero_eq_smul (X : TopCat.{u}) [Unique X]
    (a : X.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) 0) :
    a = singularCohomologyPointEval K X 0 a • X.singularCohomologyOne K := by
  apply (ModuleCat.mono_iff_injective
    (TauCeti.singularCohomologyPointZeroIso (𝟙_ (ModuleCat.{u} K)) K
      (𝟙_ (ModuleCat.{u} K)) X).hom).1 inferInstance
  ext
  rw [map_smul, TopCat.singularCohomologyOne_def,
    TauCeti.singularCohomologyPointZeroIso_hom_constSingularCocycle]
  change ((TauCeti.singularCohomologyPointZeroIso (ModuleCat.of K K) K (ModuleCat.of K K) X).hom a)
      (1 : K) =
    (singularCohomologyPointEval K X 0 a • (𝟙 (ModuleCat.of K K))) (1 : K)
  simp only [ModuleCat.hom_smul, ModuleCat.hom_id, LinearMap.smul_apply, LinearMap.id_apply,
    smul_eq_mul, mul_one]
  rfl

/-- `singularCohomologyPointEval` is multiplicative with respect to the graded cup product. -/
theorem singularCohomologyPointEval_mul (X : TopCat.{u}) [Unique X] {p q : ℕ}
    (a : X.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) p)
    (b : X.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) q) :
    singularCohomologyPointEval K X (p + q)
        (GradedMonoid.GMul.mul (A := fun n ↦
          (X.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n : Type u)) a b) =
      singularCohomologyPointEval K X p a * singularCohomologyPointEval K X q b := by
  cases p with
  | zero =>
    cases q with
    | zero =>
      rw [singularCohomologyPointEval_zero_eq_smul K X a,
        singularCohomologyPointEval_zero_eq_smul K X b]
      change singularCohomologyPointEval K X 0
          (X.singularCup K (λ_ (𝟙_ (ModuleCat.{u} K))).inv (λ_ (𝟙_ (ModuleCat.{u} K))).hom
            0 0 0 rfl (singularCohomologyPointEval K X 0 a • X.singularCohomologyOne K)
            (singularCohomologyPointEval K X 0 b • X.singularCohomologyOne K)) =
        singularCohomologyPointEval K X 0
          (singularCohomologyPointEval K X 0 a • X.singularCohomologyOne K) *
        singularCohomologyPointEval K X 0
          (singularCohomologyPointEval K X 0 b • X.singularCohomologyOne K)
      rw [LinearMap.map_smul₂, map_smul, X.singularCup_singularCohomologyOne_left K (q := 0) rfl,
        map_smul, map_smul, singularCohomologyPointEval_zero_one K X,
        smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_one, mul_one]
    | succ q =>
      simp only [singularCohomologyPointEval, LinearMap.zero_apply, mul_zero]
  | succ p =>
    rw [singularCohomologyPointEval_of_ne_zero K X (by omega),
      singularCohomologyPointEval_of_ne_zero K X (Nat.succ_ne_zero p), zero_mul]

/-- For any one-point space `X` (`[Unique X]`), the graded singular cohomology `K`-algebra
`X.SingularCohomologyRing K` is canonically isomorphic as a `K`-algebra to `K`. -/
def singularCohomologyRingPointAlgEquiv (X : TopCat.{u}) [Unique X] :
    X.SingularCohomologyRing K ≃ₐ[K] K :=
  AlgEquiv.ofAlgHom
    (DirectSum.toAlgebra K
      (fun n ↦ (X.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n : Type u))
      (singularCohomologyPointEval K X)
      (singularCohomologyPointEval_zero_one K X)
      (fun a b ↦ singularCohomologyPointEval_mul K X a b))
    (Algebra.ofId K (X.SingularCohomologyRing K))
    (Subsingleton.elim _ _)
    (by
      apply DirectSum.algHom_ext
      intro n a
      cases n with
      | zero =>
        simp only [AlgHom.comp_apply, AlgHom.id_apply, Algebra.ofId_apply,
          DirectSum.toAlgebra_apply]
        refine (congrArg (algebraMap K (X.SingularCohomologyRing K))
          (DirectSum.toSemiring_of (fun i ↦ (singularCohomologyPointEval K X i).toAddMonoidHom)
            _ _ 0 a)).trans ?_
        rw [DirectSum.algebraMap_apply]
        congr 1
        exact (singularCohomologyPointEval_zero_eq_smul K X a).symm
      | succ n =>
        have hsub : Subsingleton
            (X.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) (n + 1)) :=
          ModuleCat.subsingleton_of_isZero
            (TauCeti.isZero_singularCohomology_point (ModuleCat.of K K) K (ModuleCat.of K K) X
              (Nat.succ_ne_zero n))
        have ha0 : a = 0 := Subsingleton.elim a 0
        rw [ha0, map_zero, map_zero, map_zero])

/-- On degree-`0` classes of a point, `singularCohomologyRingPointAlgEquiv` evaluates the cocycle
class on the unique vertex at `1 : K`. -/
@[simp, grind =]
theorem singularCohomologyRingPointAlgEquiv_apply_of_zero (X : TopCat.{u}) [Unique X]
    (a : X.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) 0) :
    singularCohomologyRingPointAlgEquiv K X
        (DirectSum.of (fun m ↦
          (X.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) m : Type u)) 0 a) =
      ((TauCeti.singularCohomologyPointZeroIso (ModuleCat.of K K) K (ModuleCat.of K K) X).hom a)
        (1 : K) := by
  simp only [singularCohomologyRingPointAlgEquiv, AlgEquiv.ofAlgHom_apply,
    DirectSum.toAlgebra_apply]
  exact DirectSum.toSemiring_of
    (fun i ↦ (singularCohomologyPointEval K X i).toAddMonoidHom) _ _ 0 a

/-- The inverse of `singularCohomologyRingPointAlgEquiv K X` is the structure map
`algebraMap K (X.SingularCohomologyRing K)`. -/
@[simp, grind =]
theorem singularCohomologyRingPointAlgEquiv_symm_apply (X : TopCat.{u}) [Unique X] (r : K) :
    (singularCohomologyRingPointAlgEquiv K X).symm r =
      algebraMap K (X.SingularCohomologyRing K) r :=
  rfl

/-- For every nonempty topological space `X` and nontrivial commutative ring `K`,
`X.SingularCohomologyRing K` is nontrivial (`(1 : X.SingularCohomologyRing K) ≠ 0`). -/
theorem nontrivial_singularCohomologyRing_of_nonempty (X : TopCat.{u}) [Nonempty X]
    [Nontrivial K] : Nontrivial (X.SingularCohomologyRing K) := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  let ι : TopCat.of PUnit.{u + 1} ⟶ X := TopCat.ofHom (ContinuousMap.const _ x₀)
  refine nontrivial_of_ne (1 : X.SingularCohomologyRing K) 0 fun h10 ↦ ?_
  have hpt := congrArg
    (fun z ↦ singularCohomologyRingPointAlgEquiv K (TopCat.of PUnit.{u + 1})
      (singularCohomologyRingMap K ι z)) h10
  rw [map_one, map_one, map_zero, map_zero] at hpt
  exact one_ne_zero hpt

/-- For every empty topological space `X`, `X.SingularCohomologyRing K` is a subsingleton. -/
theorem subsingleton_singularCohomologyRing_of_isEmpty (X : TopCat.{u}) [IsEmpty X] :
    Subsingleton (X.SingularCohomologyRing K) := by
  refine ⟨fun x y ↦ DirectSum.ext fun n ↦ ?_⟩
  have hsub : Subsingleton (X.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n) :=
    ModuleCat.subsingleton_of_isZero
      (TauCeti.isZero_singularCohomology_of_isEmpty (ModuleCat.of K K) K (ModuleCat.of K K) X n)
  exact Subsingleton.elim (x n) (y n)

end SingularCohomologyRing

/-! ### Mod-two graded commutative singular cohomology algebra -/

section ModTwoRing

/-- The degree-`n` singular cohomology `Hⁿ(X; ℤ/2ℤ)` of a topological space `X : TopCat.{0}`
with coefficients in `ZMod 2`. -/
abbrev modTwoCohomology (X : TopCat.{0}) (n : ℕ) : Type :=
  X.singularCohomology (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2)
    (ModuleCat.of (ZMod 2) (ZMod 2)) n

/-- The graded commutative `(ZMod 2)`-algebra `H^*(X; ℤ/2ℤ) = ⨁ n : ℕ, Hⁿ(X; ℤ/2ℤ)` of a
topological space `X : TopCat.{0}`. Carries canonical `CommRing`, `Algebra (ZMod 2)`, and
`GradedAlgebra X.modTwoCohomologyPiece` instances. -/
abbrev ModTwoCohomologyRing (X : TopCat.{0}) : Type :=
  ⨁ n : ℕ, X.modTwoCohomology n

/-- The multiplicative identity of `X.ModTwoCohomologyRing` is the degree-`0` class
`X.singularCohomologyOne (ZMod 2)`. -/
theorem modTwoCohomologyRing_one (X : TopCat.{0}) :
    (1 : X.ModTwoCohomologyRing) =
      DirectSum.of X.modTwoCohomology 0 (X.singularCohomologyOne (ZMod 2)) :=
  rfl

/-- Multiplication of homogeneous elements in `X.ModTwoCohomologyRing` is given by the
Alexander--Whitney singular cup product `TopCat.singularCup`. -/
theorem modTwoCohomologyRing_of_mul_of (X : TopCat.{0}) (p q : ℕ)
    (a : X.modTwoCohomology p) (b : X.modTwoCohomology q) :
    DirectSum.of X.modTwoCohomology p a * DirectSum.of X.modTwoCohomology q b =
      DirectSum.of X.modTwoCohomology (p + q)
        (X.singularCup (ZMod 2) (λ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).inv
          (λ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).hom p q (p + q) rfl a b) :=
  singularCohomologyRing_of_mul_of X (ZMod 2) p q a b

/-- Every element of `X.ModTwoCohomologyRing` satisfies `x + x = 0` unconditionally. -/
@[simp]
theorem modTwoCohomologyRing_add_self {X : TopCat.{0}} (x : X.ModTwoCohomologyRing) :
    x + x = 0 := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  calc x + x = (1 : ZMod 2) • x + (1 : ZMod 2) • x := by rw [one_smul]
    _ = ((1 : ZMod 2) + (1 : ZMod 2)) • x := (add_smul _ _ x).symm
    _ = (2 : ZMod 2) • x := by rw [one_add_one_eq_two]
    _ = 0 := by rw [h2, zero_smul]

/-- Negation is the identity on `X.ModTwoCohomologyRing`: `-x = x` unconditionally. -/
@[simp]
theorem modTwoCohomologyRing_neg_eq_self {X : TopCat.{0}} (x : X.ModTwoCohomologyRing) :
    -x = x := by
  rw [neg_eq_iff_add_eq_zero, modTwoCohomologyRing_add_self]

/-- In `X.ModTwoCohomologyRing`, `(2 : X.ModTwoCohomologyRing) = 0` unconditionally. -/
@[simp]
theorem modTwoCohomologyRing_two_eq_zero (X : TopCat.{0}) :
    (2 : X.ModTwoCohomologyRing) = 0 := by
  rw [← one_add_one_eq_two, modTwoCohomologyRing_add_self]

/-- Whenever `X.ModTwoCohomologyRing` is nontrivial (in particular for every nonempty space `X`),
it has characteristic `2`. -/
instance instCharPModTwoCohomologyRing (X : TopCat.{0}) [Nontrivial X.ModTwoCohomologyRing] :
    CharP X.ModTwoCohomologyRing 2 := by
  refine charP_of_injective_algebraMap (R := ZMod 2) (A := X.ModTwoCohomologyRing) ?_ 2
  intro a b hab
  have h2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases h2 a with rfl | rfl <;> rcases h2 b with rfl | rfl
  · rfl
  · rw [map_zero, map_one] at hab
    exact absurd hab zero_ne_one
  · rw [map_one, map_zero] at hab
    exact absurd hab one_ne_zero
  · rfl

/-! ### Internal degree-piece grading (`GradedAlgebra`) -/

/-- The degree-`n` homogeneous `(ZMod 2)`-submodule of `X.ModTwoCohomologyRing`, defined as
`DirectSum.summand (ZMod 2) X.modTwoCohomology n`. -/
def modTwoCohomologyPiece (X : TopCat.{0}) (n : ℕ) : Submodule (ZMod 2) X.ModTwoCohomologyRing :=
  DirectSum.summand (ZMod 2) X.modTwoCohomology n

/-- Definitional unfolding of `TopCat.modTwoCohomologyPiece`. -/
theorem modTwoCohomologyPiece_def (X : TopCat.{0}) (n : ℕ) :
    X.modTwoCohomologyPiece n = DirectSum.summand (ZMod 2) X.modTwoCohomology n :=
  rfl

/-- Membership characterization for `X.modTwoCohomologyPiece n`: an element lies in degree `n` if
and only if it is `DirectSum.of X.modTwoCohomology n a` for some `a : X.modTwoCohomology n`. -/
@[simp, grind =]
theorem mem_modTwoCohomologyPiece_iff {X : TopCat.{0}} {n : ℕ} {x : X.ModTwoCohomologyRing} :
    x ∈ X.modTwoCohomologyPiece n ↔
      ∃ a : X.modTwoCohomology n, DirectSum.of X.modTwoCohomology n a = x :=
  DirectSum.mem_summand

/-- Every homogeneous generator `DirectSum.of X.modTwoCohomology n a` lies in
`X.modTwoCohomologyPiece n`. -/
theorem of_mem_modTwoCohomologyPiece (X : TopCat.{0}) (n : ℕ) (a : X.modTwoCohomology n) :
    DirectSum.of X.modTwoCohomology n a ∈ X.modTwoCohomologyPiece n :=
  DirectSum.of_mem_summand n a

/-- Canonical `(ZMod 2)`-linear equivalence identifying the degree-`n` cohomology module
`X.modTwoCohomology n` with the internal homogeneous piece `X.modTwoCohomologyPiece n`. -/
def modTwoCohomologyPieceEquiv (X : TopCat.{0}) (n : ℕ) :
    X.modTwoCohomology n ≃ₗ[ZMod 2] X.modTwoCohomologyPiece n :=
  LinearEquiv.ofLinearMap
    ((DirectSum.lof (ZMod 2) ℕ X.modTwoCohomology n).codRestrict
      (X.modTwoCohomologyPiece n) (of_mem_modTwoCohomologyPiece X n))
    ((DirectSum.component (ZMod 2) ℕ X.modTwoCohomology n).comp
      (X.modTwoCohomologyPiece n).subtype)
    (LinearMap.ext fun ⟨x, hx⟩ ↦ Subtype.ext <| by
      obtain ⟨a, rfl⟩ := mem_modTwoCohomologyPiece_iff.mp hx
      change DirectSum.of X.modTwoCohomology n (DirectSum.of X.modTwoCohomology n a n) =
        DirectSum.of X.modTwoCohomology n a
      rw [DirectSum.of_eq_same])
    (LinearMap.ext fun a ↦ DirectSum.of_eq_same n a)

/-- Definitional unfolding of `TopCat.modTwoCohomologyPieceEquiv`. -/
theorem modTwoCohomologyPieceEquiv_def (X : TopCat.{0}) (n : ℕ) :
    X.modTwoCohomologyPieceEquiv n =
      LinearEquiv.ofLinearMap
        ((DirectSum.lof (ZMod 2) ℕ X.modTwoCohomology n).codRestrict
          (X.modTwoCohomologyPiece n) (of_mem_modTwoCohomologyPiece X n))
        ((DirectSum.component (ZMod 2) ℕ X.modTwoCohomology n).comp
          (X.modTwoCohomologyPiece n).subtype)
        (LinearMap.ext fun ⟨_, hx⟩ ↦ Subtype.ext <| by
          obtain ⟨a, rfl⟩ := mem_modTwoCohomologyPiece_iff.mp hx
          change DirectSum.of X.modTwoCohomology n (DirectSum.of X.modTwoCohomology n a n) =
            DirectSum.of X.modTwoCohomology n a
          rw [DirectSum.of_eq_same])
        (LinearMap.ext fun a ↦ DirectSum.of_eq_same n a) :=
  rfl

/-- Coercing `X.modTwoCohomologyPieceEquiv n a` to `X.ModTwoCohomologyRing` yields
`DirectSum.of X.modTwoCohomology n a`. -/
@[simp, grind =]
theorem coe_modTwoCohomologyPieceEquiv (X : TopCat.{0}) (n : ℕ) (a : X.modTwoCohomology n) :
    ((X.modTwoCohomologyPieceEquiv n a : X.modTwoCohomologyPiece n) : X.ModTwoCohomologyRing) =
      DirectSum.of X.modTwoCohomology n a :=
  rfl

/-- The inverse of `X.modTwoCohomologyPieceEquiv n` extracts the degree-`n` coordinate. -/
@[simp, grind =]
theorem modTwoCohomologyPieceEquiv_symm_apply (X : TopCat.{0}) (n : ℕ)
    (x : X.modTwoCohomologyPiece n) :
    (X.modTwoCohomologyPieceEquiv n).symm x = (x : X.ModTwoCohomologyRing) n :=
  rfl

/-- Multiplicative `SetLike.GradedMonoid` instance on `X.modTwoCohomologyPiece`. -/
instance instGradedMonoidModTwoCohomologyPiece (X : TopCat.{0}) :
    SetLike.GradedMonoid X.modTwoCohomologyPiece :=
  DirectSum.instGradedMonoidSummand

/-- Internal direct-sum decomposition `DirectSum.Decomposition X.modTwoCohomologyPiece`. -/
instance instDecompositionModTwoCohomologyPiece (X : TopCat.{0}) :
    DirectSum.Decomposition X.modTwoCohomologyPiece :=
  DirectSum.instDecompositionSummand

/-- Internal `GradedAlgebra` instance on `X.ModTwoCohomologyRing` graded by
`X.modTwoCohomologyPiece`, equipping `fun n ↦ X.modTwoCohomologyPiece n` with graded
multiplication compatible with `AlgebraicTopology.SteenrodSquares` and
`AlgebraicTopology.IsSteenrodAlgebra`. -/
instance instGradedAlgebraModTwoCohomologyPiece (X : TopCat.{0}) :
    GradedAlgebra X.modTwoCohomologyPiece :=
  DirectSum.instGradedAlgebraSummand

/-- Graded multiplication `GradedMonoid.GMul.mul` on `X.modTwoCohomologyPiece` intertwines the
singular cup product via `modTwoCohomologyPieceEquiv`. -/
@[simp, grind =]
theorem gMul_modTwoCohomologyPieceEquiv (X : TopCat.{0}) (p q : ℕ)
    (a : X.modTwoCohomology p) (b : X.modTwoCohomology q) :
    GradedMonoid.GMul.mul (A := fun m ↦ X.modTwoCohomologyPiece m)
        (X.modTwoCohomologyPieceEquiv p a) (X.modTwoCohomologyPieceEquiv q b) =
      X.modTwoCohomologyPieceEquiv (p + q)
        (X.singularCup (ZMod 2) (λ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).inv
          (λ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).hom p q (p + q) rfl a b) := by
  apply Subtype.ext
  exact modTwoCohomologyRing_of_mul_of X p q a b

/-! ### Contravariant functoriality and homotopy invariance on `ModTwoCohomologyRing` -/

/-- Contravariant `(ZMod 2)`-algebra homomorphism
`f^* : Y.ModTwoCohomologyRing →ₐ[ZMod 2] X.ModTwoCohomologyRing` induced by a continuous map
`f : X ⟶ Y`. -/
def modTwoCohomologyRingMap {X Y : TopCat.{0}} (f : X ⟶ Y) :
    Y.ModTwoCohomologyRing →ₐ[ZMod 2] X.ModTwoCohomologyRing :=
  singularCohomologyRingMap (ZMod 2) f

/-- Definitional unfolding of `TopCat.modTwoCohomologyRingMap`. -/
theorem modTwoCohomologyRingMap_def {X Y : TopCat.{0}} (f : X ⟶ Y) :
    modTwoCohomologyRingMap f = singularCohomologyRingMap (ZMod 2) f :=
  rfl

/-- Evaluation of `modTwoCohomologyRingMap f` on a homogeneous class
`DirectSum.of Y.modTwoCohomology n a`. -/
@[simp, grind =]
theorem modTwoCohomologyRingMap_of {X Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ)
    (a : Y.modTwoCohomology n) :
    modTwoCohomologyRingMap f (DirectSum.of Y.modTwoCohomology n a) =
      DirectSum.of X.modTwoCohomology n (TopCat.singularCohomologyMap f n a) :=
  singularCohomologyRingMap_of (ZMod 2) f n a

/-- Pullback along `𝟙 X` is the identity `(ZMod 2)`-algebra homomorphism on
`X.ModTwoCohomologyRing`. -/
@[simp]
theorem modTwoCohomologyRingMap_id (X : TopCat.{0}) :
    modTwoCohomologyRingMap (𝟙 X) = AlgHom.id (ZMod 2) X.ModTwoCohomologyRing :=
  singularCohomologyRingMap_id (ZMod 2) X

/-- Contravariant composition law `(f ≫ g)^* = f^* ∘ g^*` for `modTwoCohomologyRingMap`. -/
theorem modTwoCohomologyRingMap_comp {X Y Z : TopCat.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    modTwoCohomologyRingMap (f ≫ g) =
      (modTwoCohomologyRingMap f).comp (modTwoCohomologyRingMap g) :=
  singularCohomologyRingMap_comp (ZMod 2) f g

/-- `modTwoCohomologyRingMap f` preserves degree-`n` homogeneous elements. -/
theorem modTwoCohomologyRingMap_mem_piece {X Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ)
    {x : Y.ModTwoCohomologyRing} (hx : x ∈ Y.modTwoCohomologyPiece n) :
    modTwoCohomologyRingMap f x ∈ X.modTwoCohomologyPiece n := by
  obtain ⟨a, rfl⟩ := mem_modTwoCohomologyPiece_iff.mp hx
  rw [modTwoCohomologyRingMap_of]
  exact of_mem_modTwoCohomologyPiece X n _

/-- The submodule image of `Y.modTwoCohomologyPiece n` under `modTwoCohomologyRingMap f` is
contained in `X.modTwoCohomologyPiece n`. -/
theorem map_modTwoCohomologyPiece_le {X Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ) :
    (Y.modTwoCohomologyPiece n).map (modTwoCohomologyRingMap f).toLinearMap ≤
      X.modTwoCohomologyPiece n := by
  rintro _ ⟨x, hx, rfl⟩
  exact modTwoCohomologyRingMap_mem_piece f n hx

/-- Homotopy invariance of `modTwoCohomologyRingMap`: homotopic continuous maps induce equal
`(ZMod 2)`-algebra homomorphisms. -/
theorem modTwoCohomologyRingMap_eq_of_homotopy {X Y : TopCat.{0}} {f g : X ⟶ Y}
    (H : ContinuousMap.Homotopy f.hom g.hom) :
    modTwoCohomologyRingMap f = modTwoCohomologyRingMap g :=
  singularCohomologyRingMap_eq_of_homotopy (ZMod 2) H

/-- A homotopy equivalence `e : X ≃ₕ Y` induces a contravariant `(ZMod 2)`-algebra equivalence
`(TopCat.of Y).ModTwoCohomologyRing ≃ₐ[ZMod 2] (TopCat.of X).ModTwoCohomologyRing`. -/
def modTwoCohomologyRingEquivOfHomotopyEquiv {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] (e : ContinuousMap.HomotopyEquiv X Y) :
    (TopCat.of Y).ModTwoCohomologyRing ≃ₐ[ZMod 2] (TopCat.of X).ModTwoCohomologyRing :=
  singularCohomologyRingEquivOfHomotopyEquiv (ZMod 2) e

/-- Definitional unfolding of `TopCat.modTwoCohomologyRingEquivOfHomotopyEquiv`. -/
theorem modTwoCohomologyRingEquivOfHomotopyEquiv_def {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] (e : ContinuousMap.HomotopyEquiv X Y) :
    modTwoCohomologyRingEquivOfHomotopyEquiv e =
      singularCohomologyRingEquivOfHomotopyEquiv (ZMod 2) e :=
  rfl

/-- Forward action of `modTwoCohomologyRingEquivOfHomotopyEquiv`. -/
@[simp, grind =]
theorem modTwoCohomologyRingEquivOfHomotopyEquiv_apply {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] (e : ContinuousMap.HomotopyEquiv X Y)
    (y : (TopCat.of Y).ModTwoCohomologyRing) :
    modTwoCohomologyRingEquivOfHomotopyEquiv e y =
      modTwoCohomologyRingMap (TopCat.ofHom e.toFun) y :=
  rfl

/-- Inverse action of `modTwoCohomologyRingEquivOfHomotopyEquiv`. -/
@[simp, grind =]
theorem modTwoCohomologyRingEquivOfHomotopyEquiv_symm_apply {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] (e : ContinuousMap.HomotopyEquiv X Y)
    (x : (TopCat.of X).ModTwoCohomologyRing) :
    (modTwoCohomologyRingEquivOfHomotopyEquiv e).symm x =
      modTwoCohomologyRingMap (TopCat.ofHom e.invFun) x :=
  rfl

/-! ### Canonical point and empty-space witnesses -/

/-- For every nonempty topological space `X : TopCat.{0}`, `X.ModTwoCohomologyRing` is
nontrivial. -/
theorem nontrivial_modTwoCohomologyRing_of_nonempty (X : TopCat.{0}) [Nonempty X] :
    Nontrivial X.ModTwoCohomologyRing :=
  nontrivial_singularCohomologyRing_of_nonempty (ZMod 2) X

/-- Non-vacuity witness: the mod-`2` cohomology ring of a point `TopCat.of PUnit` is nontrivial. -/
theorem nontrivial_modTwoCohomologyRing_punit :
    Nontrivial (TopCat.of PUnit.{1}).ModTwoCohomologyRing :=
  nontrivial_modTwoCohomologyRing_of_nonempty (TopCat.of PUnit.{1})

/-- Positive-degree mod-`2` cohomology of a point is a subsingleton (`Hⁿ(PUnit; ℤ/2ℤ) = 0` for
`n ≥ 1`). -/
theorem subsingleton_modTwoCohomology_punit_of_pos {n : ℕ} (hn : 1 ≤ n) :
    Subsingleton ((TopCat.of PUnit.{1}).modTwoCohomology n) :=
  ModuleCat.subsingleton_of_isZero
    (TauCeti.isZero_singularCohomology_point (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2)
      (ModuleCat.of (ZMod 2) (ZMod 2)) (TopCat.of PUnit.{1}) (by omega))

/-- Positive-degree mod-`2` cohomology of a point vanishes: for every `n ≥ 1`, every class in
`Hⁿ(PUnit; ℤ/2ℤ)` is zero. -/
theorem eq_zero_of_pos_modTwoCohomology_punit {n : ℕ} (hn : 1 ≤ n)
    (a : (TopCat.of PUnit.{1}).modTwoCohomology n) : a = 0 :=
  have := subsingleton_modTwoCohomology_punit_of_pos hn
  Subsingleton.elim a 0

/-- The mod-`2` cohomology ring of a point is concentrated in degree `0`: every homogeneous piece
`(TopCat.of PUnit).modTwoCohomologyPiece n` with `n ≥ 1` is trivial (`⊥`). -/
theorem modTwoCohomologyPiece_punit_eq_bot_of_pos {n : ℕ} (hn : 1 ≤ n) :
    (TopCat.of PUnit.{1}).modTwoCohomologyPiece n = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  obtain ⟨a, rfl⟩ := mem_modTwoCohomologyPiece_iff.mp hx
  rw [eq_zero_of_pos_modTwoCohomology_punit hn a, map_zero]
  exact Submodule.zero_mem ⊥

/-- Canonical `(ZMod 2)`-algebra equivalence identifying the mod-`2` cohomology ring of a point
`(TopCat.of PUnit).ModTwoCohomologyRing` with `ZMod 2`. -/
def modTwoCohomologyRingPUnitAlgEquiv :
    (TopCat.of PUnit.{1}).ModTwoCohomologyRing ≃ₐ[ZMod 2] ZMod 2 :=
  singularCohomologyRingPointAlgEquiv (ZMod 2) (TopCat.of PUnit.{1})

/-- Definitional unfolding of `TopCat.modTwoCohomologyRingPUnitAlgEquiv`. -/
theorem modTwoCohomologyRingPUnitAlgEquiv_def :
    modTwoCohomologyRingPUnitAlgEquiv =
      singularCohomologyRingPointAlgEquiv (ZMod 2) (TopCat.of PUnit.{1}) :=
  rfl

/-- Evaluation of `modTwoCohomologyRingPUnitAlgEquiv` on a degree-`0` class of `PUnit`. -/
@[simp, grind =]
theorem modTwoCohomologyRingPUnitAlgEquiv_apply_of_zero
    (a : (TopCat.of PUnit.{1}).modTwoCohomology 0) :
    modTwoCohomologyRingPUnitAlgEquiv
        (DirectSum.of (TopCat.of PUnit.{1}).modTwoCohomology 0 a) =
      ((TauCeti.singularCohomologyPointZeroIso (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2)
        (ModuleCat.of (ZMod 2) (ZMod 2)) (TopCat.of PUnit.{1})).hom a) (1 : ZMod 2) :=
  singularCohomologyRingPointAlgEquiv_apply_of_zero (ZMod 2) (TopCat.of PUnit.{1}) a

/-- The inverse of `modTwoCohomologyRingPUnitAlgEquiv` is the `(ZMod 2)`-algebra structure map. -/
@[simp, grind =]
theorem modTwoCohomologyRingPUnitAlgEquiv_symm_apply (r : ZMod 2) :
    modTwoCohomologyRingPUnitAlgEquiv.symm r =
      algebraMap (ZMod 2) (TopCat.of PUnit.{1}).ModTwoCohomologyRing r :=
  rfl

/-- For every empty topological space `X : TopCat.{0}`, `X.ModTwoCohomologyRing` is a
subsingleton. -/
theorem subsingleton_modTwoCohomologyRing_of_isEmpty (X : TopCat.{0}) [IsEmpty X] :
    Subsingleton X.ModTwoCohomologyRing :=
  subsingleton_singularCohomologyRing_of_isEmpty (ZMod 2) X

/-- Boundary witness: the mod-`2` cohomology ring of the empty space `TopCat.of PEmpty` is a
subsingleton. -/
theorem subsingleton_modTwoCohomologyRing_pempty :
    Subsingleton (TopCat.of PEmpty.{1}).ModTwoCohomologyRing :=
  subsingleton_modTwoCohomologyRing_of_isEmpty (TopCat.of PEmpty.{1})

end ModTwoRing

end TopCat
