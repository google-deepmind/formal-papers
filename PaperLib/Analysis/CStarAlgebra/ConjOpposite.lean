/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Hom
public import PaperLib.Algebra.Category.StarAlgCat.Adjunction

/-!
# Conjugate-Opposite $C^*$-Algebras and the Anti-Linear Adjoint Isomorphism

This module equips the conjugate-opposite algebra `StarAlgCat.ConjOp ℂ A` of a complex
$C^*$-algebra $A$—having reversed multiplication $x \cdot_{\mathrm{op}} y = y x$ and conjugated
scalar action $\lambda \bullet x = \bar{\lambda} x$—with its canonical $C^*$-algebra structure,
spectral partial order, and `StarOrderedRing` instance, and constructs the canonical
$\mathbb{C}$-linear $\star$-algebra isomorphism $\overline{A^{\mathrm{op}}} \simeq_{\star} A$
sending $x \mapsto (x^{\mathrm{unop}})^*$. All results are proved unconditionally under standard
Lean axioms.

## Main definitions

* `StarAlgCat.ConjOp.instStarRing`, `StarAlgCat.ConjOp.instCStarAlgebra`,
  `StarAlgCat.ConjOp.instPartialOrder`, `StarAlgCat.ConjOp.instStarOrderedRing`: canonical
  $C^*$-algebra and spectral order instances on `StarAlgCat.ConjOp ℂ A`.
* `StarAlgCat.ConjOp.starStarAlgEquiv`: the canonical $\mathbb{C}$-linear $\star$-algebra
  isomorphism `StarAlgCat.ConjOp ℂ A ≃⋆ₐ[ℂ] A` given by $x \mapsto (x^{\mathrm{unop}})^*$.

## Main results

* `StarAlgCat.ConjOp.unconjOp_star`, `StarAlgCat.ConjOp.star_conjOp`, `StarAlgCat.ConjOp.norm_eq`,
  `StarAlgCat.ConjOp.unconjOp_le_unconjOp`: compatibility laws for the involution, norm, and
  spectral partial order on `StarAlgCat.ConjOp ℂ A`.
* `StarAlgCat.ConjOp.unconjOp_nonneg_iff`, `StarAlgCat.ConjOp.conjOp_nonneg_iff`: equivalence
  between positivity in `StarAlgCat.ConjOp ℂ A` and positivity in `A`.
* `StarAlgCat.ConjOp.starStarAlgEquiv_apply`, `StarAlgCat.ConjOp.starStarAlgEquiv_symm_apply`:
  evaluation formulas for `StarAlgCat.ConjOp.starStarAlgEquiv` and its inverse.

## References

* Masamichi Takesaki, *Theory of Operator Algebras I*, Springer, 1979,
  DOI: `10.1007/978-1-4612-6188-9`.
* Bruce Blackadar, *Operator Algebras*, Springer, 2006,
  DOI: `10.1007/3-540-28517-2`.
* I. E. Segal, *Irreducible representations of operator algebras*,
  Bull. Amer. Math. Soc. **53** (1947), no. 2, 73–88,
  DOI: `10.1090/s0002-9904-1947-08742-5`.
* Richard V. Kadison, *Isometries of operator algebras*,
  Ann. of Math. **54** (1951), no. 2, 325–338,
  DOI: `10.2307/1969534`.
* Markus Frembs, Eric G. Cavalcanti, *Variations on the Choi-Jamiolkowski isomorphism*,
  arXiv:2211.16533 (2022) (source licensed under CC BY 4.0).

## Tags

C*-algebra, conjugate-opposite, opposite algebra, star-ordered ring, star-algebra isomorphism
-/

public section

namespace StarAlgCat.ConjOp

section RingStar

variable {R : Type*} {A : Type*}

/-- `Star` operation on `ConjOp R A` inherited from `A` via `unconjOp`. -/
instance instStar [Star A] : Star (ConjOp R A) where
  star x := conjOp (star x.unconjOp)

/-- Evaluating `unconjOp` on `star x` gives `star x.unconjOp`. -/
@[simp, grind =]
theorem unconjOp_star [Star A] (x : ConjOp R A) : (star x).unconjOp = star x.unconjOp := rfl

/-- Applying `star` commutes with `conjOp`. -/
@[simp, grind =]
theorem star_conjOp [Star A] (a : A) : star (conjOp a : ConjOp R A) = conjOp (star a) := rfl

/-- Involutive star instance on `ConjOp R A`. -/
instance instInvolutiveStar [InvolutiveStar A] : InvolutiveStar (ConjOp R A) where
  star_involutive x := ext (star_star x.unconjOp)

/-- Star ring instance on `ConjOp R A`. -/
instance instStarRing [Ring A] [StarRing A] : StarRing (ConjOp R A) where
  star_mul x y := ext (by simp [star_mul])
  star_add x y := ext (by simp [star_add])

/-- Conjugated `StarModule` instance on `ConjOp R A` over a commutative `⋆`-ring `R`. -/
instance instStarModule [CommRing R] [StarRing R] [Ring A] [StarRing A] [Algebra R A]
    [StarModule R A] : StarModule R (ConjOp R A) where
  star_smul r x := ext (by simp [star_smul])

end RingStar

section CStar

variable {A : Type*}

/-- Norm on `ConjOp ℂ A` induced from `A` via `unconjOp`. -/
instance instNorm [Norm A] : Norm (ConjOp ℂ A) where
  norm x := ‖x.unconjOp‖

/-- Norm of `x : ConjOp ℂ A` equals `‖x.unconjOp‖`. -/
@[simp, grind =]
theorem norm_eq [Norm A] (x : ConjOp ℂ A) : ‖x‖ = ‖x.unconjOp‖ := rfl

/-- Normed additive commutative group structure on `ConjOp ℂ A` induced along `unconjOp`. -/
noncomputable instance instNormedAddCommGroup [NormedRing A] :
    NormedAddCommGroup (ConjOp ℂ A) :=
  NormedAddCommGroup.induced (ConjOp ℂ A) A
    ({ toFun := unconjOp, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } : ConjOp ℂ A →+ A)
    (fun _ _ h ↦ ext h)

/-- Normed ring structure on `ConjOp ℂ A`. -/
noncomputable instance instNormedRing [NormedRing A] : NormedRing (ConjOp ℂ A) where
  dist_eq x y := dist_eq_norm_neg_add x y
  norm_mul_le x y := by
    rw [norm_eq, unconjOp_mul, mul_comm]
    exact norm_mul_le y.unconjOp x.unconjOp

/-- Normed space structure on `ConjOp ℂ A` with conjugated complex scalar action. -/
noncomputable instance instNormedSpace [NormedRing A] [Algebra ℂ A] [IsBoundedSMul ℂ A] :
    NormedSpace ℂ (ConjOp ℂ A) where
  norm_smul_le c x := by
    change ‖star c • x.unconjOp‖ ≤ ‖c‖ * ‖x.unconjOp‖
    rw [← norm_star c]
    exact norm_smul_le (star c) x.unconjOp

/-- Normed algebra structure on `ConjOp ℂ A` with conjugated complex scalar action. -/
noncomputable instance instNormedAlgebra [NormedRing A] [Algebra ℂ A] [IsBoundedSMul ℂ A] :
    NormedAlgebra ℂ (ConjOp ℂ A) where
  norm_smul_le c x := norm_smul_le c x

/-- `CStarRing` structure on `ConjOp ℂ A`. -/
noncomputable instance instCStarRing [NormedRing A] [StarRing A] [CStarRing A] :
    CStarRing (ConjOp ℂ A) where
  norm_mul_self_le x := by
    change ‖x.unconjOp‖ * ‖x.unconjOp‖ ≤ ‖(star x * x).unconjOp‖
    rw [unconjOp_mul, unconjOp_star, CStarRing.norm_self_mul_star]

/-- Complete space instance on `ConjOp ℂ A`. -/
noncomputable instance instCompleteSpace [NormedRing A] [CompleteSpace A] :
    CompleteSpace (ConjOp ℂ A) :=
  Metric.complete_of_cauchySeq_tendsto fun f hf ↦ by
    have hf' : CauchySeq (fun n ↦ (f n).unconjOp) := by
      rw [Metric.cauchySeq_iff] at hf ⊢
      exact hf
    obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hf'
    refine ⟨conjOp a, ?_⟩
    rw [Metric.tendsto_nhds] at ha ⊢
    exact ha

/-- Unital $C^*$-algebra instance on `ConjOp ℂ A`. -/
noncomputable instance instCStarAlgebra [CStarAlgebra A] : CStarAlgebra (ConjOp ℂ A) where

/-- Spectral partial order on `ConjOp ℂ A` pulled back along `unconjOp`. -/
instance instPartialOrder [PartialOrder A] : PartialOrder (ConjOp ℂ A) :=
  PartialOrder.lift unconjOp (fun _ _ h ↦ ext h)

/-- Order comparison in `ConjOp ℂ A` reduces to `A` via `unconjOp`. -/
@[simp, grind =]
theorem unconjOp_le_unconjOp [PartialOrder A] {x y : ConjOp ℂ A} :
    x.unconjOp ≤ y.unconjOp ↔ x ≤ y := Iff.rfl

/-- `StarOrderedRing` structure on `ConjOp ℂ A`. -/
instance instStarOrderedRing [Ring A] [StarRing A] [PartialOrder A] [StarOrderedRing A] :
    StarOrderedRing (ConjOp ℂ A) :=
  StarOrderedRing.of_nonneg_iff
    (fun {x y} hxy z ↦ by
      have hxy' : x.unconjOp ≤ y.unconjOp := hxy
      change z.unconjOp + x.unconjOp ≤ z.unconjOp + y.unconjOp
      exact add_le_add_right hxy' z.unconjOp)
    (fun {x} ↦ by
      rw [← unconjOp_le_unconjOp, unconjOp_zero, StarOrderedRing.nonneg_iff]
      refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
      · generalize ha : x.unconjOp = a at hx
        induction hx using AddSubmonoid.closure_induction generalizing x with
        | mem _ h =>
          obtain ⟨s, rfl⟩ := h
          have hx_eq : x = star (conjOp (star s)) * conjOp (star s) := ext (by simp [ha])
          rw [hx_eq]
          exact AddSubmonoid.subset_closure ⟨conjOp (star s), rfl⟩
        | zero =>
          have hx0 : x = 0 := ext ha
          rw [hx0]
          exact zero_mem _
        | add u v _ _ ih₁ ih₂ =>
          have hx_eq : x = conjOp u + conjOp v := ext (by simp [ha])
          rw [hx_eq]
          exact add_mem (ih₁ rfl) (ih₂ rfl)
      · induction hx using AddSubmonoid.closure_induction with
        | mem _ h =>
          obtain ⟨s, rfl⟩ := h
          exact AddSubmonoid.subset_closure ⟨star s.unconjOp, by simp⟩
        | zero => exact zero_mem _
        | add _ _ _ _ ha hb => exact add_mem ha hb)

/-- An element `x : ConjOp ℂ A` is nonnegative iff `x.unconjOp` is nonnegative in `A`. -/
@[simp, grind =]
theorem unconjOp_nonneg_iff [Ring A] [PartialOrder A] {x : ConjOp ℂ A} :
    0 ≤ x.unconjOp ↔ 0 ≤ x := Iff.rfl

/-- `conjOp a` is nonnegative in `ConjOp ℂ A` iff `a` is nonnegative in `A`. -/
@[simp, grind =]
theorem conjOp_nonneg_iff [Ring A] [PartialOrder A] {a : A} :
    0 ≤ (conjOp a : ConjOp ℂ A) ↔ 0 ≤ a := Iff.rfl

/-- The canonical $\mathbb{C}$-linear unital $\star$-algebra isomorphism
`ConjOp ℂ A ≃⋆ₐ[ℂ] A` sending `x ↦ star x.unconjOp`. -/
@[expose] def starStarAlgEquiv [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] :
    ConjOp ℂ A ≃⋆ₐ[ℂ] A where
  toFun x := star x.unconjOp
  invFun a := conjOp (star a)
  left_inv x := ext (star_star x.unconjOp)
  right_inv a := star_star a
  map_mul' x y := by simp [star_mul]
  map_add' x y := by simp [star_add]
  map_smul' c x := by simp [star_smul]
  map_star' x := rfl

/-- Evaluation of `starStarAlgEquiv` at `x` is `star x.unconjOp`. -/
@[simp, grind =]
theorem starStarAlgEquiv_apply [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    (x : ConjOp ℂ A) :
    starStarAlgEquiv x = star x.unconjOp := rfl

/-- Evaluation of `starStarAlgEquiv.symm` at `a` is `conjOp (star a)`. -/
@[simp, grind =]
theorem starStarAlgEquiv_symm_apply [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    (a : A) :
    (starStarAlgEquiv (A := A)).symm a = conjOp (star a) := rfl

end CStar

end StarAlgCat.ConjOp
