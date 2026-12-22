module

public import PaperLib.Combinatorics.MenonDifferenceSet.PresentedGroups
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.OrderOfElement

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# Three-Generator Models and Structural Properties of Iiams' Groups of Order $4p^2$

This module develops the cyclic $\mathbb{Z}/4\mathbb{Z}$ semidirect-product models for the five
three-generator presented groups $G_{11}, G_{13}, G_{14}, G_{15}, G_{16}$ defined in
`PaperLib.Combinatorics.MenonDifferenceSet.PresentedGroups`, and proves the structural
consequences across all six Iiams groups $G_4, G_{11}, G_{13}, G_{14}, G_{15}, G_{16}$:
- finiteness and exact order $4p^2$ for prime $p$;
- exact generator order $\mathrm{ord}(z) = 4$ and existence of an element of order $4$;
- independence of $G_4(p, f)$, $G_{14}(p, f)$, $G_{15}(p, f)$, and $G_{16}(p, f)$ from the choice
  of modular square root $f$ of $-1$;
- explicit computation of the involution-generated subgroup in $G_4$, $G_{13}$, and $G_{16}$,
  showing that it has index $2$ and cardinality $2p^2$ (and in particular at least $2p^2$).

## Main declarations

- `PresentedGroup.SemidirectThreeGen`, `PresentedGroup.presentedThreeGenMulEquiv`: generic cyclic
  $\mathbb{Z}/4\mathbb{Z}$ three-generator semidirect-product equivalence.
- `PresentedGroup.iiamsG11Aut`, `PresentedGroup.SemidirectG11`, `PresentedGroup.iiamsG11MulEquiv`,
  `PresentedGroup.iiamsG13Aut`, `PresentedGroup.SemidirectG13`, `PresentedGroup.iiamsG13MulEquiv`,
  `PresentedGroup.iiamsG14Aut`, `PresentedGroup.SemidirectG14`, `PresentedGroup.iiamsG14MulEquiv`,
  `PresentedGroup.iiamsG15Aut`, `PresentedGroup.SemidirectG15`, `PresentedGroup.iiamsG15MulEquiv`,
  `PresentedGroup.iiamsG16Aut`, `PresentedGroup.SemidirectG16`, `PresentedGroup.iiamsG16MulEquiv`:
  concrete semidirect-product models and group isomorphisms for $G_{11}, G_{13}, G_{14}, G_{15},
  G_{16}$.
- `PresentedGroup.IiamsG4.finite`, `PresentedGroup.IiamsG4.natCard_eq`,
  `PresentedGroup.IiamsG4.orderOf_z`, `PresentedGroup.IiamsG4.exists_orderOf_eq_four`,
  `PresentedGroup.IiamsG11.finite`, `PresentedGroup.IiamsG11.natCard_eq`,
  `PresentedGroup.IiamsG11.orderOf_z`, `PresentedGroup.IiamsG11.exists_orderOf_eq_four`,
  `PresentedGroup.IiamsG13.finite`, `PresentedGroup.IiamsG13.natCard_eq`,
  `PresentedGroup.IiamsG13.orderOf_z`, `PresentedGroup.IiamsG13.exists_orderOf_eq_four`,
  `PresentedGroup.IiamsG14.finite`, `PresentedGroup.IiamsG14.natCard_eq`,
  `PresentedGroup.IiamsG14.orderOf_z`, `PresentedGroup.IiamsG14.exists_orderOf_eq_four`,
  `PresentedGroup.IiamsG15.finite`, `PresentedGroup.IiamsG15.natCard_eq`,
  `PresentedGroup.IiamsG15.orderOf_z`, `PresentedGroup.IiamsG15.exists_orderOf_eq_four`,
  `PresentedGroup.IiamsG16.finite`, `PresentedGroup.IiamsG16.natCard_eq`,
  `PresentedGroup.IiamsG16.orderOf_z`, `PresentedGroup.IiamsG16.exists_orderOf_eq_four`.
- `PresentedGroup.IiamsG4.nonempty_mulEquiv`, `PresentedGroup.IiamsG14.nonempty_mulEquiv`,
  `PresentedGroup.IiamsG15.nonempty_mulEquiv`, `PresentedGroup.IiamsG16.nonempty_mulEquiv`:
  independence of $f$.
- `PresentedGroup.IiamsG4.natCard_closure_involutions_eq`,
  `PresentedGroup.IiamsG4.two_mul_sq_le_natCard_closure_involutions`,
  `PresentedGroup.IiamsG13.natCard_closure_involutions_eq`,
  `PresentedGroup.IiamsG13.two_mul_sq_le_natCard_closure_involutions`,
  `PresentedGroup.IiamsG16.natCard_closure_involutions_eq`,
  `PresentedGroup.IiamsG16.two_mul_sq_le_natCard_closure_involutions`: involution-closure
  cardinalities and lower bounds.

## References

* Stephen P. Humphries, Nathan L. Nicholson, *Difference sets disjoint from a subgroup II:
  groups of order $4p^2$*, arXiv:2103.09892 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace PresentedGroup

open PaperLib.GroupTheory PaperLib.Combinatorics.MenonDifferenceSet

section ThreeGenModels

/-- Semidirect product model
$(\mathbb{Z}/p\mathbb{Z} \times \mathbb{Z}/p\mathbb{Z}) \rtimes_\varphi (\mathbb{Z}/4\mathbb{Z})$
associated to an additive automorphism $\alpha$ of `ZMod p × ZMod p` satisfying $\alpha^4 = 1$,
where `Multiplicative.ofAdd 1` acts as $\alpha^{-1}$. -/
abbrev SemidirectThreeGen (p : ℕ) (α : (ZMod p × ZMod p) ≃+ (ZMod p × ZMod p))
    (hα : ∀ v, α (α (α (α v))) = v) : Type :=
  Multiplicative (ZMod p × ZMod p) ⋊[zmodFourAction α hα] Multiplicative (ZMod 4)

/-- Conjugation compatibility for `threeGenOfModel`. -/
theorem threeGen_conj_compat {p : ℕ} (hp : p.Prime) {rels : Set (FreeGroup (Fin 3))}
    (α : (ZMod p × ZMod p) ≃+ (ZMod p × ZMod p)) (hα : ∀ v, α (α (α (α v))) = v)
    (hx : (PresentedGroup.of (rels := rels) 0) ^ p = 1)
    (hy : (PresentedGroup.of (rels := rels) 1) ^ p = 1)
    (hcomm : Commute (PresentedGroup.of (rels := rels) 0) (PresentedGroup.of (rels := rels) 1))
    (hz : (PresentedGroup.of (rels := rels) 2) ^ 4 = 1)
    (hconjx : (PresentedGroup.of (rels := rels) 2)⁻¹ * PresentedGroup.of 0 * PresentedGroup.of 2 =
      (PresentedGroup.of 0) ^ (α (1, 0)).1.val * (PresentedGroup.of 1) ^ (α (1, 0)).2.val)
    (hconjy : (PresentedGroup.of (rels := rels) 2)⁻¹ * PresentedGroup.of 1 * PresentedGroup.of 2 =
      (PresentedGroup.of 0) ^ (α (0, 1)).1.val * (PresentedGroup.of 1) ^ (α (0, 1)).2.val) :
    let instNeZero : NeZero p := ⟨hp.ne_zero⟩
    let fn := @zmodProdPowHom p p instNeZero instNeZero _ _ (PresentedGroup.of (rels := rels) 0)
      (PresentedGroup.of 1) hx hy hcomm
    let fg := zmodPowHom 4 (PresentedGroup.of (rels := rels) 2) hz
    ∀ w : Multiplicative (ZMod 4),
      fn.comp (zmodFourAction α hα w).toMonoidHom =
        (MulAut.conj (fg w)).toMonoidHom.comp fn := by
  let instNeZero : NeZero p := ⟨hp.ne_zero⟩; have hp1 : 1 < p := hp.one_lt
  let fn := @zmodProdPowHom p p instNeZero instNeZero _ _ (PresentedGroup.of (rels := rels) 0)
    (PresentedGroup.of 1) hx hy hcomm
  let fg := zmodPowHom 4 (PresentedGroup.of (rels := rels) 2) hz
  have hfn10 : fn (Multiplicative.ofAdd (1, 0)) = PresentedGroup.of 0 := by
    change @zmodProdPowHom p p instNeZero instNeZero _ _ _ _ hx hy hcomm
      (Multiplicative.ofAdd (1, 0)) = _
    rw [@zmodProdPowHom_ofAdd_fst p p instNeZero instNeZero,
      @zmodPowHom_ofAdd_one p instNeZero hp1]
  have hfn01 : fn (Multiplicative.ofAdd (0, 1)) = PresentedGroup.of 1 := by
    change @zmodProdPowHom p p instNeZero instNeZero _ _ _ _ hx hy hcomm
      (Multiplicative.ofAdd (0, 1)) = _
    rw [@zmodProdPowHom_ofAdd_snd p p instNeZero instNeZero,
      @zmodPowHom_ofAdd_one p instNeZero hp1]
  have hfg1 : fg (Multiplicative.ofAdd 1) = PresentedGroup.of 2 :=
    zmodPowHom_ofAdd_one (by decide) _ _
  refine semidirect_lift_compat_zmod fn fg ?_
  have hhom : (MulAut.conj (fg (Multiplicative.ofAdd 1))⁻¹).toMonoidHom.comp fn =
      fn.comp ((zmodFourAction α hα (Multiplicative.ofAdd 1))⁻¹).toMonoidHom := by
    refine @monoidHom_ext_zmodProd p p instNeZero instNeZero _ _ _ _ ?_ ?_
    · simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv,
        zmodFourAction_ofAdd_one, hfg1, hfn10]; exact hconjx
    · simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv,
        zmodFourAction_ofAdd_one, hfg1, hfn01]; exact hconjy
  intro v; simpa only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv]
    using DFunLike.congr_fun hhom v

/-- Backward homomorphism from `SemidirectThreeGen p α hα` into `PresentedGroup rels`. -/
def threeGenOfModel {p : ℕ} (hp : p.Prime) {rels : Set (FreeGroup (Fin 3))}
    (α : (ZMod p × ZMod p) ≃+ (ZMod p × ZMod p)) (hα : ∀ v, α (α (α (α v))) = v)
    (hx : (PresentedGroup.of (rels := rels) 0) ^ p = 1)
    (hy : (PresentedGroup.of (rels := rels) 1) ^ p = 1)
    (hcomm : Commute (PresentedGroup.of (rels := rels) 0) (PresentedGroup.of (rels := rels) 1))
    (hz : (PresentedGroup.of (rels := rels) 2) ^ 4 = 1)
    (hconjx : (PresentedGroup.of (rels := rels) 2)⁻¹ * PresentedGroup.of 0 * PresentedGroup.of 2 =
      (PresentedGroup.of 0) ^ (α (1, 0)).1.val * (PresentedGroup.of 1) ^ (α (1, 0)).2.val)
    (hconjy : (PresentedGroup.of (rels := rels) 2)⁻¹ * PresentedGroup.of 1 * PresentedGroup.of 2 =
      (PresentedGroup.of 0) ^ (α (0, 1)).1.val * (PresentedGroup.of 1) ^ (α (0, 1)).2.val) :
    SemidirectThreeGen p α hα →* PresentedGroup rels :=
  let instNeZero : NeZero p := ⟨hp.ne_zero⟩
  SemidirectProduct.lift
    (@zmodProdPowHom p p instNeZero instNeZero _ _ (PresentedGroup.of 0) (PresentedGroup.of 1)
      hx hy hcomm)
    (zmodPowHom 4 (PresentedGroup.of 2) hz)
    (threeGen_conj_compat hp α hα hx hy hcomm hz hconjx hconjy)

/-- General group isomorphism between a three-generator `PresentedGroup rels` on `Fin 3` and
`SemidirectThreeGen p α hα`. -/
def presentedThreeGenMulEquiv {p : ℕ} (hp : p.Prime) {rels : Set (FreeGroup (Fin 3))}
    (α : (ZMod p × ZMod p) ≃+ (ZMod p × ZMod p)) (hα : ∀ v, α (α (α (α v))) = v)
    (hrels : ∀ r ∈ rels,
      FreeGroup.lift ![(SemidirectProduct.inl (Multiplicative.ofAdd ((1 : ZMod p), (0 : ZMod p))) :
          SemidirectThreeGen p α hα),
        SemidirectProduct.inl (Multiplicative.ofAdd ((0 : ZMod p), (1 : ZMod p))),
        SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod 4))] r = 1)
    (hx : (PresentedGroup.of (rels := rels) 0) ^ p = 1)
    (hy : (PresentedGroup.of (rels := rels) 1) ^ p = 1)
    (hcomm : Commute (PresentedGroup.of (rels := rels) 0) (PresentedGroup.of (rels := rels) 1))
    (hz : (PresentedGroup.of (rels := rels) 2) ^ 4 = 1)
    (hconjx : (PresentedGroup.of (rels := rels) 2)⁻¹ * PresentedGroup.of 0 * PresentedGroup.of 2 =
      (PresentedGroup.of 0) ^ (α (1, 0)).1.val * (PresentedGroup.of 1) ^ (α (1, 0)).2.val)
    (hconjy : (PresentedGroup.of (rels := rels) 2)⁻¹ * PresentedGroup.of 1 * PresentedGroup.of 2 =
      (PresentedGroup.of 0) ^ (α (0, 1)).1.val * (PresentedGroup.of 1) ^ (α (0, 1)).2.val) :
    PresentedGroup rels ≃* SemidirectThreeGen p α hα :=
  let instNeZero : NeZero p := ⟨hp.ne_zero⟩; have hp1 : 1 < p := hp.one_lt
  let toModel : PresentedGroup rels →* SemidirectThreeGen p α hα := PresentedGroup.toGroup hrels
  let ofModel : SemidirectThreeGen p α hα →* PresentedGroup rels :=
    threeGenOfModel hp α hα hx hy hcomm hz hconjx hconjy
  have h10 : @zmodProdPowHom p p instNeZero instNeZero _ _ (PresentedGroup.of (rels := rels) 0)
      (PresentedGroup.of 1) hx hy hcomm (Multiplicative.ofAdd (1, 0)) = PresentedGroup.of 0 := by
    rw [@zmodProdPowHom_ofAdd_fst p p instNeZero instNeZero,
      @zmodPowHom_ofAdd_one p instNeZero hp1]
  have h01 : @zmodProdPowHom p p instNeZero instNeZero _ _ (PresentedGroup.of (rels := rels) 0)
      (PresentedGroup.of 1) hx hy hcomm (Multiplicative.ofAdd (0, 1)) = PresentedGroup.of 1 := by
    rw [@zmodProdPowHom_ofAdd_snd p p instNeZero instNeZero,
      @zmodPowHom_ofAdd_one p instNeZero hp1]
  have hz1 : zmodPowHom 4 (PresentedGroup.of (rels := rels) 2) hz (Multiplicative.ofAdd 1) =
      PresentedGroup.of 2 := zmodPowHom_ofAdd_one (by decide) _ _
  MonoidHom.toMulEquiv toModel ofModel
    (hom_ext_fin fun i ↦ by
      fin_cases i
      · change ofModel (toModel (PresentedGroup.of 0)) = PresentedGroup.of 0
        simp [toModel, ofModel, threeGenOfModel, h10]
      · change ofModel (toModel (PresentedGroup.of 1)) = PresentedGroup.of 1
        simp [toModel, ofModel, threeGenOfModel, h01]
      · change ofModel (toModel (PresentedGroup.of 2)) = PresentedGroup.of 2
        simp [toModel, ofModel, threeGenOfModel, hz1])
    (SemidirectProduct.hom_ext
      (@monoidHom_ext_zmodProd p p instNeZero instNeZero _ _ _ _
        (by
          simp [MonoidHom.comp_apply, ofModel, threeGenOfModel, h10, toModel])
        (by
          simp [MonoidHom.comp_apply, ofModel, threeGenOfModel, h01, toModel]))
      (monoidHom_ext_zmod (by
        simp [MonoidHom.comp_apply, ofModel, threeGenOfModel, hz1, toModel])))

@[simp, grind =] theorem presentedThreeGenMulEquiv_apply_zero {p : ℕ} (hp : p.Prime)
    {rels : Set (FreeGroup (Fin 3))}
    (α : (ZMod p × ZMod p) ≃+ (ZMod p × ZMod p)) (hα : ∀ v, α (α (α (α v))) = v)
    (hrels : ∀ r ∈ rels,
      FreeGroup.lift ![(SemidirectProduct.inl (Multiplicative.ofAdd ((1 : ZMod p), (0 : ZMod p))) :
          SemidirectThreeGen p α hα),
        SemidirectProduct.inl (Multiplicative.ofAdd ((0 : ZMod p), (1 : ZMod p))),
        SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod 4))] r = 1)
    (hx : (PresentedGroup.of (rels := rels) 0) ^ p = 1)
    (hy : (PresentedGroup.of (rels := rels) 1) ^ p = 1)
    (hcomm : Commute (PresentedGroup.of (rels := rels) 0) (PresentedGroup.of (rels := rels) 1))
    (hz : (PresentedGroup.of (rels := rels) 2) ^ 4 = 1)
    (hconjx : (PresentedGroup.of (rels := rels) 2)⁻¹ * PresentedGroup.of 0 * PresentedGroup.of 2 =
      (PresentedGroup.of 0) ^ (α (1, 0)).1.val * (PresentedGroup.of 1) ^ (α (1, 0)).2.val)
    (hconjy : (PresentedGroup.of (rels := rels) 2)⁻¹ * PresentedGroup.of 1 * PresentedGroup.of 2 =
      (PresentedGroup.of 0) ^ (α (0, 1)).1.val * (PresentedGroup.of 1) ^ (α (0, 1)).2.val) :
    presentedThreeGenMulEquiv hp α hα hrels hx hy hcomm hz hconjx hconjy (PresentedGroup.of 0) =
      SemidirectProduct.inl (Multiplicative.ofAdd (1, 0)) := by
  change PresentedGroup.toGroup hrels (PresentedGroup.of 0) = _; simp

@[simp, grind =] theorem presentedThreeGenMulEquiv_apply_one {p : ℕ} (hp : p.Prime)
    {rels : Set (FreeGroup (Fin 3))}
    (α : (ZMod p × ZMod p) ≃+ (ZMod p × ZMod p)) (hα : ∀ v, α (α (α (α v))) = v)
    (hrels : ∀ r ∈ rels,
      FreeGroup.lift ![(SemidirectProduct.inl (Multiplicative.ofAdd ((1 : ZMod p), (0 : ZMod p))) :
          SemidirectThreeGen p α hα),
        SemidirectProduct.inl (Multiplicative.ofAdd ((0 : ZMod p), (1 : ZMod p))),
        SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod 4))] r = 1)
    (hx : (PresentedGroup.of (rels := rels) 0) ^ p = 1)
    (hy : (PresentedGroup.of (rels := rels) 1) ^ p = 1)
    (hcomm : Commute (PresentedGroup.of (rels := rels) 0) (PresentedGroup.of (rels := rels) 1))
    (hz : (PresentedGroup.of (rels := rels) 2) ^ 4 = 1)
    (hconjx : (PresentedGroup.of (rels := rels) 2)⁻¹ * PresentedGroup.of 0 * PresentedGroup.of 2 =
      (PresentedGroup.of 0) ^ (α (1, 0)).1.val * (PresentedGroup.of 1) ^ (α (1, 0)).2.val)
    (hconjy : (PresentedGroup.of (rels := rels) 2)⁻¹ * PresentedGroup.of 1 * PresentedGroup.of 2 =
      (PresentedGroup.of 0) ^ (α (0, 1)).1.val * (PresentedGroup.of 1) ^ (α (0, 1)).2.val) :
    presentedThreeGenMulEquiv hp α hα hrels hx hy hcomm hz hconjx hconjy (PresentedGroup.of 1) =
      SemidirectProduct.inl (Multiplicative.ofAdd (0, 1)) := by
  change PresentedGroup.toGroup hrels (PresentedGroup.of 1) = _; simp

@[simp, grind =] theorem presentedThreeGenMulEquiv_apply_two {p : ℕ} (hp : p.Prime)
    {rels : Set (FreeGroup (Fin 3))}
    (α : (ZMod p × ZMod p) ≃+ (ZMod p × ZMod p)) (hα : ∀ v, α (α (α (α v))) = v)
    (hrels : ∀ r ∈ rels,
      FreeGroup.lift ![(SemidirectProduct.inl (Multiplicative.ofAdd ((1 : ZMod p), (0 : ZMod p))) :
          SemidirectThreeGen p α hα),
        SemidirectProduct.inl (Multiplicative.ofAdd ((0 : ZMod p), (1 : ZMod p))),
        SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod 4))] r = 1)
    (hx : (PresentedGroup.of (rels := rels) 0) ^ p = 1)
    (hy : (PresentedGroup.of (rels := rels) 1) ^ p = 1)
    (hcomm : Commute (PresentedGroup.of (rels := rels) 0) (PresentedGroup.of (rels := rels) 1))
    (hz : (PresentedGroup.of (rels := rels) 2) ^ 4 = 1)
    (hconjx : (PresentedGroup.of (rels := rels) 2)⁻¹ * PresentedGroup.of 0 * PresentedGroup.of 2 =
      (PresentedGroup.of 0) ^ (α (1, 0)).1.val * (PresentedGroup.of 1) ^ (α (1, 0)).2.val)
    (hconjy : (PresentedGroup.of (rels := rels) 2)⁻¹ * PresentedGroup.of 1 * PresentedGroup.of 2 =
      (PresentedGroup.of 0) ^ (α (0, 1)).1.val * (PresentedGroup.of 1) ^ (α (0, 1)).2.val) :
    presentedThreeGenMulEquiv hp α hα hrels hx hy hcomm hz hconjx hconjy (PresentedGroup.of 2) =
      SemidirectProduct.inr (Multiplicative.ofAdd 1) := by
  change PresentedGroup.toGroup hrels (PresentedGroup.of 2) = _; simp

@[simp, grind =] theorem presentedThreeGenMulEquiv_symm_apply {p : ℕ} (hp : p.Prime)
    {rels : Set (FreeGroup (Fin 3))}
    (α : (ZMod p × ZMod p) ≃+ (ZMod p × ZMod p)) (hα : ∀ v, α (α (α (α v))) = v)
    (hrels : ∀ r ∈ rels,
      FreeGroup.lift ![(SemidirectProduct.inl (Multiplicative.ofAdd ((1 : ZMod p), (0 : ZMod p))) :
          SemidirectThreeGen p α hα),
        SemidirectProduct.inl (Multiplicative.ofAdd ((0 : ZMod p), (1 : ZMod p))),
        SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod 4))] r = 1)
    (hx : (PresentedGroup.of (rels := rels) 0) ^ p = 1)
    (hy : (PresentedGroup.of (rels := rels) 1) ^ p = 1)
    (hcomm : Commute (PresentedGroup.of (rels := rels) 0) (PresentedGroup.of (rels := rels) 1))
    (hz : (PresentedGroup.of (rels := rels) 2) ^ 4 = 1)
    (hconjx : (PresentedGroup.of (rels := rels) 2)⁻¹ * PresentedGroup.of 0 * PresentedGroup.of 2 =
      (PresentedGroup.of 0) ^ (α (1, 0)).1.val * (PresentedGroup.of 1) ^ (α (1, 0)).2.val)
    (hconjy : (PresentedGroup.of (rels := rels) 2)⁻¹ * PresentedGroup.of 1 * PresentedGroup.of 2 =
      (PresentedGroup.of 0) ^ (α (0, 1)).1.val * (PresentedGroup.of 1) ^ (α (0, 1)).2.val)
    (g : SemidirectThreeGen p α hα) :
    (presentedThreeGenMulEquiv hp α hα hrels hx hy hcomm hz hconjx hconjy).symm g =
      (PresentedGroup.of 0) ^ (Multiplicative.toAdd g.left).1.val *
        (PresentedGroup.of 1) ^ (Multiplicative.toAdd g.left).2.val *
        (PresentedGroup.of 2) ^ (Multiplicative.toAdd g.right).val := rfl

private lemma semidirectThreeGen_base_rels (p : ℕ)
    (α : (ZMod p × ZMod p) ≃+ (ZMod p × ZMod p)) (hα : ∀ v, α (α (α (α v))) = v)
    {r : FreeGroup (Fin 3)}
    (hr : r = (FreeGroup.of 0) ^ p ∨ r = (FreeGroup.of 1) ^ p ∨
      r = (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹ * FreeGroup.of 0 * FreeGroup.of 1 ∨
      r = (FreeGroup.of 2) ^ 4) :
    FreeGroup.lift ![(SemidirectProduct.inl (Multiplicative.ofAdd ((1 : ZMod p), (0 : ZMod p))) :
        SemidirectThreeGen p α hα),
      SemidirectProduct.inl (Multiplicative.ofAdd ((0 : ZMod p), (1 : ZMod p))),
      SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod 4))] r = 1 := by
  rcases hr with rfl | rfl | rfl | rfl
  · rw [map_pow, FreeGroup.lift_apply_of]
    change (SemidirectProduct.inl (Multiplicative.ofAdd ((1 : ZMod p), (0 : ZMod p))) :
        SemidirectThreeGen p α hα) ^ p = 1
    rw [← map_pow, ← ofAdd_nsmul]
    have hp0 : p • ((1 : ZMod p), (0 : ZMod p)) = 0 := by ext <;> simp
    rw [hp0, ofAdd_zero, map_one]
  · rw [map_pow, FreeGroup.lift_apply_of]
    change (SemidirectProduct.inl (Multiplicative.ofAdd ((0 : ZMod p), (1 : ZMod p))) :
        SemidirectThreeGen p α hα) ^ p = 1
    rw [← map_pow, ← ofAdd_nsmul]
    have hp0 : p • ((0 : ZMod p), (1 : ZMod p)) = 0 := by ext <;> simp
    rw [hp0, ofAdd_zero, map_one]
  · simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
    change (SemidirectProduct.inl (Multiplicative.ofAdd ((1 : ZMod p), (0 : ZMod p))) :
        SemidirectThreeGen p α hα)⁻¹ *
      (SemidirectProduct.inl (Multiplicative.ofAdd ((0 : ZMod p), (1 : ZMod p))))⁻¹ *
      SemidirectProduct.inl (Multiplicative.ofAdd ((1 : ZMod p), (0 : ZMod p))) *
      SemidirectProduct.inl (Multiplicative.ofAdd ((0 : ZMod p), (1 : ZMod p))) = 1
    rw [← MonoidHom.map_inv, ← MonoidHom.map_inv, ← MonoidHom.map_mul, ← MonoidHom.map_mul,
      ← MonoidHom.map_mul, ← ofAdd_neg, ← ofAdd_neg, ← ofAdd_add, ← ofAdd_add, ← ofAdd_add]
    have hadd : -((1 : ZMod p), (0 : ZMod p)) + -(0, 1) + (1, 0) + (0, 1) = 0 := by ext <;> simp
    rw [hadd, ofAdd_zero, map_one]
  · rw [map_pow, FreeGroup.lift_apply_of]
    change (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod 4)) :
        SemidirectThreeGen p α hα) ^ 4 = 1
    rw [← map_pow, ← ofAdd_nsmul, nsmul_one]
    rfl

private lemma pow_val_one {G : Type*} [Group G] {p : ℕ} (hp : p.Prime) (g : G) :
    g ^ (1 : ZMod p).val = g := by
  have : NeZero p := ⟨hp.ne_zero⟩; rw [(ZMod.val_eq_one hp.one_lt 1).mpr rfl, pow_one]

private lemma pow_val_neg_one {G : Type*} [Group G] {p : ℕ} (hp : p.Prime) {g : G}
    (hg : g ^ p = 1) : g ^ (-1 : ZMod p).val = g⁻¹ := by
  have : NeZero p := ⟨hp.ne_zero⟩; exact zmodPowHom_ofAdd_neg_one hp.one_lt g hg

private lemma pow_val_natCast {G : Type*} [Group G] {p : ℕ} (hp : p.Prime) {g : G}
    (hg : g ^ p = 1) (f : ℕ) : g ^ (f : ZMod p).val = g ^ f := by
  have : NeZero p := ⟨hp.ne_zero⟩; exact zmodPowHom_ofAdd_natCast hp.one_lt g hg f

private lemma semidirect_conj_pow {p : ℕ}
    (α : (ZMod p × ZMod p) ≃+ (ZMod p × ZMod p)) (hα : ∀ v, α (α (α (α v))) = v)
    (v : ZMod p × ZMod p) (f : ℕ) (hf : α v = f • v) :
    (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod 4)) :
        SemidirectThreeGen p α hα)⁻¹ *
      SemidirectProduct.inl (Multiplicative.ofAdd v) *
      SemidirectProduct.inr (Multiplicative.ofAdd 1) *
      ((SemidirectProduct.inl (Multiplicative.ofAdd v)) ^ f)⁻¹ = 1 := by
  rw [inr_ofAdd_one_inv_mul_inl_mul_inr_ofAdd_one, hf, ofAdd_nsmul, map_pow, mul_inv_cancel]

private lemma semidirect_conj_neg {p : ℕ}
    (α : (ZMod p × ZMod p) ≃+ (ZMod p × ZMod p)) (hα : ∀ v, α (α (α (α v))) = v)
    (v w : ZMod p × ZMod p) (hw : α v = -w) :
    (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod 4)) :
        SemidirectThreeGen p α hα)⁻¹ *
      SemidirectProduct.inl (Multiplicative.ofAdd v) *
      SemidirectProduct.inr (Multiplicative.ofAdd 1) *
      SemidirectProduct.inl (Multiplicative.ofAdd w) = 1 := by
  rw [inr_ofAdd_one_inv_mul_inl_mul_inr_ofAdd_one, hw, ← map_mul, ← ofAdd_add, neg_add_cancel,
    ofAdd_zero, map_one]

/-- Additive automorphism $(a, b) \mapsto (a, -b)$ of `ZMod p × ZMod p` for $G_{11}$. -/
def iiamsG11Aut (p : ℕ) : (ZMod p × ZMod p) ≃+ (ZMod p × ZMod p) where
  toFun v := (v.1, -v.2)
  invFun v := (v.1, -v.2)
  left_inv v := by simp
  right_inv v := by simp
  map_add' u v := by ext <;> simp [add_comm]
theorem iiamsG11Aut_def (p : ℕ) (v : ZMod p × ZMod p) : iiamsG11Aut p v = (v.1, -v.2) := rfl
@[simp, grind =] theorem iiamsG11Aut_apply (p : ℕ) (v : ZMod p × ZMod p) :
    iiamsG11Aut p v = (v.1, -v.2) := rfl
@[simp, grind =] theorem iiamsG11Aut_symm_apply (p : ℕ) (v : ZMod p × ZMod p) :
    (iiamsG11Aut p).symm v = (v.1, -v.2) := rfl
theorem iiamsG11Aut_iter_four (p : ℕ) (v : ZMod p × ZMod p) :
    iiamsG11Aut p (iiamsG11Aut p (iiamsG11Aut p (iiamsG11Aut p v))) = v := by simp

/-- Concrete semidirect product model of `IiamsG11 p`. -/
abbrev SemidirectG11 (p : ℕ) : Type :=
  SemidirectThreeGen p (iiamsG11Aut p) (iiamsG11Aut_iter_four p)

/-- Explicit group isomorphism `IiamsG11 p ≃* SemidirectG11 p` for $p$ prime. -/
def iiamsG11MulEquiv {p : ℕ} (hp : p.Prime) : IiamsG11 p ≃* SemidirectG11 p :=
  presentedThreeGenMulEquiv hp (iiamsG11Aut p) (iiamsG11Aut_iter_four p)
    (by
      intro r hr; rcases (mem_iiamsG11Rels_iff p r).mp hr with h | h | h | h | rfl | rfl
      · exact semidirectThreeGen_base_rels p _ _ (Or.inl h)
      · exact semidirectThreeGen_base_rels p _ _ (Or.inr (Or.inl h))
      · exact semidirectThreeGen_base_rels p _ _ (Or.inr (Or.inr (Or.inl h)))
      · exact semidirectThreeGen_base_rels p _ _ (Or.inr (Or.inr (Or.inr h)))
      · simp [inr_ofAdd_one_inv_mul_inl_mul_inr_ofAdd_one]
      · simpa using semidirect_conj_neg (iiamsG11Aut p) (iiamsG11Aut_iter_four p) (0, 1) (0, 1)
          (by ext <;> simp))
    (IiamsG11.x_pow p) (IiamsG11.y_pow p) (IiamsG11.mul_comm_x_y p) (IiamsG11.z_pow_four p)
    (by
      have : NeZero p := ⟨hp.ne_zero⟩
      change (IiamsG11.z p)⁻¹ * IiamsG11.x p * IiamsG11.z p =
        (IiamsG11.x p) ^ ((iiamsG11Aut p) (1, 0)).1.val *
          (IiamsG11.y p) ^ ((iiamsG11Aut p) (1, 0)).2.val
      simp [pow_val_one hp])
    (by
      have : NeZero p := ⟨hp.ne_zero⟩
      change (IiamsG11.z p)⁻¹ * IiamsG11.y p * IiamsG11.z p =
        (IiamsG11.x p) ^ ((iiamsG11Aut p) (0, 1)).1.val *
          (IiamsG11.y p) ^ ((iiamsG11Aut p) (0, 1)).2.val
      simp [pow_val_neg_one hp (IiamsG11.y_pow p)])

@[simp, grind =] theorem iiamsG11MulEquiv_apply_x {p : ℕ} (hp : p.Prime) :
    iiamsG11MulEquiv hp (IiamsG11.x p) = SemidirectProduct.inl (Multiplicative.ofAdd (1, 0)) :=
  presentedThreeGenMulEquiv_apply_zero hp _ _ _ _ _ _ _ _ _
@[simp, grind =] theorem iiamsG11MulEquiv_apply_y {p : ℕ} (hp : p.Prime) :
    iiamsG11MulEquiv hp (IiamsG11.y p) = SemidirectProduct.inl (Multiplicative.ofAdd (0, 1)) :=
  presentedThreeGenMulEquiv_apply_one hp _ _ _ _ _ _ _ _ _
@[simp, grind =] theorem iiamsG11MulEquiv_apply_z {p : ℕ} (hp : p.Prime) :
    iiamsG11MulEquiv hp (IiamsG11.z p) = SemidirectProduct.inr (Multiplicative.ofAdd 1) :=
  presentedThreeGenMulEquiv_apply_two hp _ _ _ _ _ _ _ _ _
@[simp, grind =] theorem iiamsG11MulEquiv_symm_apply {p : ℕ} (hp : p.Prime)
    (g : SemidirectG11 p) : (iiamsG11MulEquiv hp).symm g =
      (IiamsG11.x p) ^ (Multiplicative.toAdd g.left).1.val *
        (IiamsG11.y p) ^ (Multiplicative.toAdd g.left).2.val *
        (IiamsG11.z p) ^ (Multiplicative.toAdd g.right).val := rfl

/-- Additive automorphism $(a, b) \mapsto (b, -a)$ of `ZMod p × ZMod p` for $G_{13}$. -/
def iiamsG13Aut (p : ℕ) : (ZMod p × ZMod p) ≃+ (ZMod p × ZMod p) where
  toFun v := (v.2, -v.1)
  invFun v := (-v.2, v.1)
  left_inv v := by simp
  right_inv v := by simp
  map_add' u v := by ext <;> simp [add_comm]
theorem iiamsG13Aut_def (p : ℕ) (v : ZMod p × ZMod p) : iiamsG13Aut p v = (v.2, -v.1) := rfl
@[simp, grind =] theorem iiamsG13Aut_apply (p : ℕ) (v : ZMod p × ZMod p) :
    iiamsG13Aut p v = (v.2, -v.1) := rfl
@[simp, grind =] theorem iiamsG13Aut_symm_apply (p : ℕ) (v : ZMod p × ZMod p) :
    (iiamsG13Aut p).symm v = (-v.2, v.1) := rfl
theorem iiamsG13Aut_iter_four (p : ℕ) (v : ZMod p × ZMod p) :
    iiamsG13Aut p (iiamsG13Aut p (iiamsG13Aut p (iiamsG13Aut p v))) = v := by simp

/-- Concrete semidirect product model of `IiamsG13 p`. -/
abbrev SemidirectG13 (p : ℕ) : Type :=
  SemidirectThreeGen p (iiamsG13Aut p) (iiamsG13Aut_iter_four p)

/-- Explicit group isomorphism `IiamsG13 p ≃* SemidirectG13 p` for $p$ prime. -/
def iiamsG13MulEquiv {p : ℕ} (hp : p.Prime) : IiamsG13 p ≃* SemidirectG13 p :=
  presentedThreeGenMulEquiv hp (iiamsG13Aut p) (iiamsG13Aut_iter_four p)
    (by
      intro r hr; rcases (mem_iiamsG13Rels_iff p r).mp hr with h | h | h | h | rfl | rfl
      · exact semidirectThreeGen_base_rels p _ _ (Or.inl h)
      · exact semidirectThreeGen_base_rels p _ _ (Or.inr (Or.inl h))
      · exact semidirectThreeGen_base_rels p _ _ (Or.inr (Or.inr (Or.inl h)))
      · exact semidirectThreeGen_base_rels p _ _ (Or.inr (Or.inr (Or.inr h)))
      · simpa using semidirect_conj_neg (iiamsG13Aut p) (iiamsG13Aut_iter_four p) (1, 0) (0, 1)
          (by ext <;> simp)
      · simp [inr_ofAdd_one_inv_mul_inl_mul_inr_ofAdd_one])
    (IiamsG13.x_pow p) (IiamsG13.y_pow p) (IiamsG13.mul_comm_x_y p) (IiamsG13.z_pow_four p)
    (by
      have : NeZero p := ⟨hp.ne_zero⟩
      change (IiamsG13.z p)⁻¹ * IiamsG13.x p * IiamsG13.z p =
        (IiamsG13.x p) ^ ((iiamsG13Aut p) (1, 0)).1.val *
          (IiamsG13.y p) ^ ((iiamsG13Aut p) (1, 0)).2.val
      simp [pow_val_neg_one hp (IiamsG13.y_pow p)])
    (by
      have : NeZero p := ⟨hp.ne_zero⟩
      change (IiamsG13.z p)⁻¹ * IiamsG13.y p * IiamsG13.z p =
        (IiamsG13.x p) ^ ((iiamsG13Aut p) (0, 1)).1.val *
          (IiamsG13.y p) ^ ((iiamsG13Aut p) (0, 1)).2.val
      simp [pow_val_one hp])

@[simp, grind =] theorem iiamsG13MulEquiv_apply_x {p : ℕ} (hp : p.Prime) :
    iiamsG13MulEquiv hp (IiamsG13.x p) = SemidirectProduct.inl (Multiplicative.ofAdd (1, 0)) :=
  presentedThreeGenMulEquiv_apply_zero hp _ _ _ _ _ _ _ _ _
@[simp, grind =] theorem iiamsG13MulEquiv_apply_y {p : ℕ} (hp : p.Prime) :
    iiamsG13MulEquiv hp (IiamsG13.y p) = SemidirectProduct.inl (Multiplicative.ofAdd (0, 1)) :=
  presentedThreeGenMulEquiv_apply_one hp _ _ _ _ _ _ _ _ _
@[simp, grind =] theorem iiamsG13MulEquiv_apply_z {p : ℕ} (hp : p.Prime) :
    iiamsG13MulEquiv hp (IiamsG13.z p) = SemidirectProduct.inr (Multiplicative.ofAdd 1) :=
  presentedThreeGenMulEquiv_apply_two hp _ _ _ _ _ _ _ _ _
@[simp, grind =] theorem iiamsG13MulEquiv_symm_apply {p : ℕ} (hp : p.Prime)
    (g : SemidirectG13 p) : (iiamsG13MulEquiv hp).symm g =
      (IiamsG13.x p) ^ (Multiplicative.toAdd g.left).1.val *
        (IiamsG13.y p) ^ (Multiplicative.toAdd g.left).2.val *
        (IiamsG13.z p) ^ (Multiplicative.toAdd g.right).val := rfl

/-- Additive automorphism $(a, b) \mapsto (a, f \cdot b)$ of `ZMod p × ZMod p` for $G_{14}$ when
$(f^2 + 1) \bmod p = 0$. -/
def iiamsG14Aut (p f : ℕ) (hf : (f ^ 2 + 1) % p = 0) : (ZMod p × ZMod p) ≃+ (ZMod p × ZMod p) where
  toFun v := (v.1, (f : ZMod p) * v.2)
  invFun v := (v.1, -(f : ZMod p) * v.2)
  left_inv v := by
    have hsq := zmod_sq_eq_neg_one hf; ext; · rfl
    calc -(f : ZMod p) * ((f : ZMod p) * v.2) = -((f : ZMod p) ^ 2) * v.2 := by ring
      _ = v.2 := by rw [hsq]; ring
  right_inv v := by
    have hsq := zmod_sq_eq_neg_one hf; ext; · rfl
    calc (f : ZMod p) * (-(f : ZMod p) * v.2) = -((f : ZMod p) ^ 2) * v.2 := by ring
      _ = v.2 := by rw [hsq]; ring
  map_add' u v := by ext <;> simp [mul_add]

theorem iiamsG14Aut_def (p f : ℕ) (hf : (f ^ 2 + 1) % p = 0) (v : ZMod p × ZMod p) :
    iiamsG14Aut p f hf v = (v.1, (f : ZMod p) * v.2) := rfl
@[simp, grind =] theorem iiamsG14Aut_apply (p f : ℕ) (hf : (f ^ 2 + 1) % p = 0)
    (v : ZMod p × ZMod p) : iiamsG14Aut p f hf v = (v.1, (f : ZMod p) * v.2) := rfl
@[simp, grind =] theorem iiamsG14Aut_symm_apply (p f : ℕ) (hf : (f ^ 2 + 1) % p = 0)
    (v : ZMod p × ZMod p) : (iiamsG14Aut p f hf).symm v = (v.1, -(f : ZMod p) * v.2) := rfl
theorem iiamsG14Aut_iter_four (p f : ℕ) (hf : (f ^ 2 + 1) % p = 0) (v : ZMod p × ZMod p) :
    iiamsG14Aut p f hf (iiamsG14Aut p f hf (iiamsG14Aut p f hf (iiamsG14Aut p f hf v))) = v := by
  have hsq := zmod_sq_eq_neg_one hf; ext; · rfl
  simp only [iiamsG14Aut_apply]
  calc (f : ZMod p) * ((f : ZMod p) * ((f : ZMod p) * ((f : ZMod p) * v.2)))
    _ = ((f : ZMod p) ^ 2) ^ 2 * v.2 := by ring
    _ = v.2 := by rw [hsq]; ring

/-- Concrete semidirect product model of `IiamsG14 p f` when $(f^2 + 1) \bmod p = 0$. -/
abbrev SemidirectG14 (p f : ℕ) (hf : (f ^ 2 + 1) % p = 0) : Type :=
  SemidirectThreeGen p (iiamsG14Aut p f hf) (iiamsG14Aut_iter_four p f hf)

/-- Explicit group isomorphism `IiamsG14 p f ≃* SemidirectG14 p f hf` for $p$ prime and
$(f^2 + 1) \bmod p = 0$. -/
def iiamsG14MulEquiv {p f : ℕ} (hp : p.Prime) (hf : (f ^ 2 + 1) % p = 0) :
    IiamsG14 p f ≃* SemidirectG14 p f hf :=
  presentedThreeGenMulEquiv hp (iiamsG14Aut p f hf) (iiamsG14Aut_iter_four p f hf)
    (by
      intro r hr; rcases (mem_iiamsG14Rels_iff p f r).mp hr with h | h | h | h | rfl | rfl
      · exact semidirectThreeGen_base_rels p _ _ (Or.inl h)
      · exact semidirectThreeGen_base_rels p _ _ (Or.inr (Or.inl h))
      · exact semidirectThreeGen_base_rels p _ _ (Or.inr (Or.inr (Or.inl h)))
      · exact semidirectThreeGen_base_rels p _ _ (Or.inr (Or.inr (Or.inr h)))
      · simp [inr_ofAdd_one_inv_mul_inl_mul_inr_ofAdd_one]
      · simpa using semidirect_conj_pow (iiamsG14Aut p f hf) (iiamsG14Aut_iter_four p f hf)
          (0, 1) f (by ext <;> simp))
    (IiamsG14.x_pow p f) (IiamsG14.y_pow p f) (IiamsG14.mul_comm_x_y p f) (IiamsG14.z_pow_four p f)
    (by
      have : NeZero p := ⟨hp.ne_zero⟩
      change (IiamsG14.z p f)⁻¹ * IiamsG14.x p f * IiamsG14.z p f =
        (IiamsG14.x p f) ^ ((iiamsG14Aut p f hf) (1, 0)).1.val *
          (IiamsG14.y p f) ^ ((iiamsG14Aut p f hf) (1, 0)).2.val
      simp [pow_val_one hp])
    (by
      have : NeZero p := ⟨hp.ne_zero⟩
      change (IiamsG14.z p f)⁻¹ * IiamsG14.y p f * IiamsG14.z p f =
        (IiamsG14.x p f) ^ ((iiamsG14Aut p f hf) (0, 1)).1.val *
          (IiamsG14.y p f) ^ ((iiamsG14Aut p f hf) (0, 1)).2.val
      simp only [iiamsG14Aut_apply, mul_one, ZMod.val_zero, pow_zero, one_mul]
      rw [IiamsG14.z_inv_mul_y_mul_z, pow_val_natCast hp (IiamsG14.y_pow p f)])

@[simp, grind =] theorem iiamsG14MulEquiv_apply_x {p f : ℕ} (hp : p.Prime)
    (hf : (f ^ 2 + 1) % p = 0) :
    iiamsG14MulEquiv hp hf (IiamsG14.x p f) = SemidirectProduct.inl (Multiplicative.ofAdd (1, 0)) :=
  presentedThreeGenMulEquiv_apply_zero hp _ _ _ _ _ _ _ _ _
@[simp, grind =] theorem iiamsG14MulEquiv_apply_y {p f : ℕ} (hp : p.Prime)
    (hf : (f ^ 2 + 1) % p = 0) :
    iiamsG14MulEquiv hp hf (IiamsG14.y p f) = SemidirectProduct.inl (Multiplicative.ofAdd (0, 1)) :=
  presentedThreeGenMulEquiv_apply_one hp _ _ _ _ _ _ _ _ _
@[simp, grind =] theorem iiamsG14MulEquiv_apply_z {p f : ℕ} (hp : p.Prime)
    (hf : (f ^ 2 + 1) % p = 0) :
    iiamsG14MulEquiv hp hf (IiamsG14.z p f) = SemidirectProduct.inr (Multiplicative.ofAdd 1) :=
  presentedThreeGenMulEquiv_apply_two hp _ _ _ _ _ _ _ _ _
@[simp, grind =] theorem iiamsG14MulEquiv_symm_apply {p f : ℕ} (hp : p.Prime)
    (hf : (f ^ 2 + 1) % p = 0) (g : SemidirectG14 p f hf) :
    (iiamsG14MulEquiv hp hf).symm g =
      (IiamsG14.x p f) ^ (Multiplicative.toAdd g.left).1.val *
        (IiamsG14.y p f) ^ (Multiplicative.toAdd g.left).2.val *
        (IiamsG14.z p f) ^ (Multiplicative.toAdd g.right).val := rfl

/-- Additive automorphism $(a, b) \mapsto (-a, f \cdot b)$ of `ZMod p × ZMod p` for $G_{15}$ when
$(f^2 + 1) \bmod p = 0$. -/
def iiamsG15Aut (p f : ℕ) (hf : (f ^ 2 + 1) % p = 0) : (ZMod p × ZMod p) ≃+ (ZMod p × ZMod p) where
  toFun v := (-v.1, (f : ZMod p) * v.2)
  invFun v := (-v.1, -(f : ZMod p) * v.2)
  left_inv v := by
    have hsq := zmod_sq_eq_neg_one hf; ext; · simp
    calc -(f : ZMod p) * ((f : ZMod p) * v.2) = -((f : ZMod p) ^ 2) * v.2 := by ring
      _ = v.2 := by rw [hsq]; ring
  right_inv v := by
    have hsq := zmod_sq_eq_neg_one hf; ext; · simp
    calc (f : ZMod p) * (-(f : ZMod p) * v.2) = -((f : ZMod p) ^ 2) * v.2 := by ring
      _ = v.2 := by rw [hsq]; ring
  map_add' u v := by ext <;> simp [add_comm, mul_add]

theorem iiamsG15Aut_def (p f : ℕ) (hf : (f ^ 2 + 1) % p = 0) (v : ZMod p × ZMod p) :
    iiamsG15Aut p f hf v = (-v.1, (f : ZMod p) * v.2) := rfl
@[simp, grind =] theorem iiamsG15Aut_apply (p f : ℕ) (hf : (f ^ 2 + 1) % p = 0)
    (v : ZMod p × ZMod p) : iiamsG15Aut p f hf v = (-v.1, (f : ZMod p) * v.2) := rfl
@[simp, grind =] theorem iiamsG15Aut_symm_apply (p f : ℕ) (hf : (f ^ 2 + 1) % p = 0)
    (v : ZMod p × ZMod p) : (iiamsG15Aut p f hf).symm v = (-v.1, -(f : ZMod p) * v.2) := rfl
theorem iiamsG15Aut_iter_four (p f : ℕ) (hf : (f ^ 2 + 1) % p = 0) (v : ZMod p × ZMod p) :
    iiamsG15Aut p f hf (iiamsG15Aut p f hf (iiamsG15Aut p f hf (iiamsG15Aut p f hf v))) = v := by
  have hsq := zmod_sq_eq_neg_one hf; ext; · simp
  simp only [iiamsG15Aut_apply]
  calc (f : ZMod p) * ((f : ZMod p) * ((f : ZMod p) * ((f : ZMod p) * v.2)))
    _ = ((f : ZMod p) ^ 2) ^ 2 * v.2 := by ring
    _ = v.2 := by rw [hsq]; ring

/-- Concrete semidirect product model of `IiamsG15 p f` when $(f^2 + 1) \bmod p = 0$. -/
abbrev SemidirectG15 (p f : ℕ) (hf : (f ^ 2 + 1) % p = 0) : Type :=
  SemidirectThreeGen p (iiamsG15Aut p f hf) (iiamsG15Aut_iter_four p f hf)

/-- Explicit group isomorphism `IiamsG15 p f ≃* SemidirectG15 p f hf` for $p$ prime and
$(f^2 + 1) \bmod p = 0$. -/
def iiamsG15MulEquiv {p f : ℕ} (hp : p.Prime) (hf : (f ^ 2 + 1) % p = 0) :
    IiamsG15 p f ≃* SemidirectG15 p f hf :=
  presentedThreeGenMulEquiv hp (iiamsG15Aut p f hf) (iiamsG15Aut_iter_four p f hf)
    (by
      intro r hr; rcases (mem_iiamsG15Rels_iff p f r).mp hr with h | h | h | h | rfl | rfl
      · exact semidirectThreeGen_base_rels p _ _ (Or.inl h)
      · exact semidirectThreeGen_base_rels p _ _ (Or.inr (Or.inl h))
      · exact semidirectThreeGen_base_rels p _ _ (Or.inr (Or.inr (Or.inl h)))
      · exact semidirectThreeGen_base_rels p _ _ (Or.inr (Or.inr (Or.inr h)))
      · simpa using semidirect_conj_neg (iiamsG15Aut p f hf) (iiamsG15Aut_iter_four p f hf)
          (1, 0) (1, 0) (by ext <;> simp)
      · simpa using semidirect_conj_pow (iiamsG15Aut p f hf) (iiamsG15Aut_iter_four p f hf)
          (0, 1) f (by ext <;> simp))
    (IiamsG15.x_pow p f) (IiamsG15.y_pow p f) (IiamsG15.mul_comm_x_y p f) (IiamsG15.z_pow_four p f)
    (by
      have : NeZero p := ⟨hp.ne_zero⟩
      change (IiamsG15.z p f)⁻¹ * IiamsG15.x p f * IiamsG15.z p f =
        (IiamsG15.x p f) ^ ((iiamsG15Aut p f hf) (1, 0)).1.val *
          (IiamsG15.y p f) ^ ((iiamsG15Aut p f hf) (1, 0)).2.val
      simp [pow_val_neg_one hp (IiamsG15.x_pow p f)])
    (by
      have : NeZero p := ⟨hp.ne_zero⟩
      change (IiamsG15.z p f)⁻¹ * IiamsG15.y p f * IiamsG15.z p f =
        (IiamsG15.x p f) ^ ((iiamsG15Aut p f hf) (0, 1)).1.val *
          (IiamsG15.y p f) ^ ((iiamsG15Aut p f hf) (0, 1)).2.val
      simp only [iiamsG15Aut_apply, neg_zero, mul_one, ZMod.val_zero, pow_zero, one_mul]
      rw [IiamsG15.z_inv_mul_y_mul_z, pow_val_natCast hp (IiamsG15.y_pow p f)])

@[simp, grind =] theorem iiamsG15MulEquiv_apply_x {p f : ℕ} (hp : p.Prime)
    (hf : (f ^ 2 + 1) % p = 0) :
    iiamsG15MulEquiv hp hf (IiamsG15.x p f) = SemidirectProduct.inl (Multiplicative.ofAdd (1, 0)) :=
  presentedThreeGenMulEquiv_apply_zero hp _ _ _ _ _ _ _ _ _
@[simp, grind =] theorem iiamsG15MulEquiv_apply_y {p f : ℕ} (hp : p.Prime)
    (hf : (f ^ 2 + 1) % p = 0) :
    iiamsG15MulEquiv hp hf (IiamsG15.y p f) = SemidirectProduct.inl (Multiplicative.ofAdd (0, 1)) :=
  presentedThreeGenMulEquiv_apply_one hp _ _ _ _ _ _ _ _ _
@[simp, grind =] theorem iiamsG15MulEquiv_apply_z {p f : ℕ} (hp : p.Prime)
    (hf : (f ^ 2 + 1) % p = 0) :
    iiamsG15MulEquiv hp hf (IiamsG15.z p f) = SemidirectProduct.inr (Multiplicative.ofAdd 1) :=
  presentedThreeGenMulEquiv_apply_two hp _ _ _ _ _ _ _ _ _
@[simp, grind =] theorem iiamsG15MulEquiv_symm_apply {p f : ℕ} (hp : p.Prime)
    (hf : (f ^ 2 + 1) % p = 0) (g : SemidirectG15 p f hf) :
    (iiamsG15MulEquiv hp hf).symm g =
      (IiamsG15.x p f) ^ (Multiplicative.toAdd g.left).1.val *
        (IiamsG15.y p f) ^ (Multiplicative.toAdd g.left).2.val *
        (IiamsG15.z p f) ^ (Multiplicative.toAdd g.right).val := rfl

/-- Additive automorphism $(a, b) \mapsto (f \cdot a, f \cdot b)$ of `ZMod p × ZMod p` for
$G_{16}$ when $(f^2 + 1) \bmod p = 0$. -/
def iiamsG16Aut (p f : ℕ) (hf : (f ^ 2 + 1) % p = 0) : (ZMod p × ZMod p) ≃+ (ZMod p × ZMod p) where
  toFun v := ((f : ZMod p) * v.1, (f : ZMod p) * v.2)
  invFun v := (-(f : ZMod p) * v.1, -(f : ZMod p) * v.2)
  left_inv v := by
    have hsq := zmod_sq_eq_neg_one hf; ext
    · calc -(f : ZMod p) * ((f : ZMod p) * v.1) = -((f : ZMod p) ^ 2) * v.1 := by ring
        _ = v.1 := by rw [hsq]; ring
    · calc -(f : ZMod p) * ((f : ZMod p) * v.2) = -((f : ZMod p) ^ 2) * v.2 := by ring
        _ = v.2 := by rw [hsq]; ring
  right_inv v := by
    have hsq := zmod_sq_eq_neg_one hf; ext
    · calc (f : ZMod p) * (-(f : ZMod p) * v.1) = -((f : ZMod p) ^ 2) * v.1 := by ring
        _ = v.1 := by rw [hsq]; ring
    · calc (f : ZMod p) * (-(f : ZMod p) * v.2) = -((f : ZMod p) ^ 2) * v.2 := by ring
        _ = v.2 := by rw [hsq]; ring
  map_add' u v := by ext <;> simp [mul_add]

theorem iiamsG16Aut_def (p f : ℕ) (hf : (f ^ 2 + 1) % p = 0) (v : ZMod p × ZMod p) :
    iiamsG16Aut p f hf v = ((f : ZMod p) * v.1, (f : ZMod p) * v.2) := rfl
@[simp, grind =] theorem iiamsG16Aut_apply (p f : ℕ) (hf : (f ^ 2 + 1) % p = 0)
    (v : ZMod p × ZMod p) : iiamsG16Aut p f hf v = ((f : ZMod p) * v.1, (f : ZMod p) * v.2) := rfl
@[simp, grind =] theorem iiamsG16Aut_symm_apply (p f : ℕ) (hf : (f ^ 2 + 1) % p = 0)
    (v : ZMod p × ZMod p) :
    (iiamsG16Aut p f hf).symm v = (-(f : ZMod p) * v.1, -(f : ZMod p) * v.2) := rfl
theorem iiamsG16Aut_iter_four (p f : ℕ) (hf : (f ^ 2 + 1) % p = 0) (v : ZMod p × ZMod p) :
    iiamsG16Aut p f hf (iiamsG16Aut p f hf (iiamsG16Aut p f hf (iiamsG16Aut p f hf v))) = v := by
  have hsq := zmod_sq_eq_neg_one hf; ext <;> simp only [iiamsG16Aut_apply]
  · calc (f : ZMod p) * ((f : ZMod p) * ((f : ZMod p) * ((f : ZMod p) * v.1)))
      _ = ((f : ZMod p) ^ 2) ^ 2 * v.1 := by ring
      _ = v.1 := by rw [hsq]; ring
  · calc (f : ZMod p) * ((f : ZMod p) * ((f : ZMod p) * ((f : ZMod p) * v.2)))
      _ = ((f : ZMod p) ^ 2) ^ 2 * v.2 := by ring
      _ = v.2 := by rw [hsq]; ring

/-- Concrete semidirect product model of `IiamsG16 p f` when $(f^2 + 1) \bmod p = 0$. -/
abbrev SemidirectG16 (p f : ℕ) (hf : (f ^ 2 + 1) % p = 0) : Type :=
  SemidirectThreeGen p (iiamsG16Aut p f hf) (iiamsG16Aut_iter_four p f hf)

/-- Explicit group isomorphism `IiamsG16 p f ≃* SemidirectG16 p f hf` for $p$ prime and
$(f^2 + 1) \bmod p = 0$. -/
def iiamsG16MulEquiv {p f : ℕ} (hp : p.Prime) (hf : (f ^ 2 + 1) % p = 0) :
    IiamsG16 p f ≃* SemidirectG16 p f hf :=
  presentedThreeGenMulEquiv hp (iiamsG16Aut p f hf) (iiamsG16Aut_iter_four p f hf)
    (by
      intro r hr; rcases (mem_iiamsG16Rels_iff p f r).mp hr with h | h | h | h | rfl | rfl
      · exact semidirectThreeGen_base_rels p _ _ (Or.inl h)
      · exact semidirectThreeGen_base_rels p _ _ (Or.inr (Or.inl h))
      · exact semidirectThreeGen_base_rels p _ _ (Or.inr (Or.inr (Or.inl h)))
      · exact semidirectThreeGen_base_rels p _ _ (Or.inr (Or.inr (Or.inr h)))
      · simpa using semidirect_conj_pow (iiamsG16Aut p f hf) (iiamsG16Aut_iter_four p f hf)
          (1, 0) f (by ext <;> simp)
      · simpa using semidirect_conj_pow (iiamsG16Aut p f hf) (iiamsG16Aut_iter_four p f hf)
          (0, 1) f (by ext <;> simp))
    (IiamsG16.x_pow p f) (IiamsG16.y_pow p f) (IiamsG16.mul_comm_x_y p f) (IiamsG16.z_pow_four p f)
    (by
      have : NeZero p := ⟨hp.ne_zero⟩
      change (IiamsG16.z p f)⁻¹ * IiamsG16.x p f * IiamsG16.z p f =
        (IiamsG16.x p f) ^ ((iiamsG16Aut p f hf) (1, 0)).1.val *
          (IiamsG16.y p f) ^ ((iiamsG16Aut p f hf) (1, 0)).2.val
      simp only [iiamsG16Aut_apply, mul_one, mul_zero, ZMod.val_zero, pow_zero]
      rw [IiamsG16.z_inv_mul_x_mul_z, pow_val_natCast hp (IiamsG16.x_pow p f)])
    (by
      have : NeZero p := ⟨hp.ne_zero⟩
      change (IiamsG16.z p f)⁻¹ * IiamsG16.y p f * IiamsG16.z p f =
        (IiamsG16.x p f) ^ ((iiamsG16Aut p f hf) (0, 1)).1.val *
          (IiamsG16.y p f) ^ ((iiamsG16Aut p f hf) (0, 1)).2.val
      simp only [iiamsG16Aut_apply, mul_zero, mul_one, ZMod.val_zero, pow_zero, one_mul]
      rw [IiamsG16.z_inv_mul_y_mul_z, pow_val_natCast hp (IiamsG16.y_pow p f)])

@[simp, grind =] theorem iiamsG16MulEquiv_apply_x {p f : ℕ} (hp : p.Prime)
    (hf : (f ^ 2 + 1) % p = 0) :
    iiamsG16MulEquiv hp hf (IiamsG16.x p f) = SemidirectProduct.inl (Multiplicative.ofAdd (1, 0)) :=
  presentedThreeGenMulEquiv_apply_zero hp _ _ _ _ _ _ _ _ _
@[simp, grind =] theorem iiamsG16MulEquiv_apply_y {p f : ℕ} (hp : p.Prime)
    (hf : (f ^ 2 + 1) % p = 0) :
    iiamsG16MulEquiv hp hf (IiamsG16.y p f) = SemidirectProduct.inl (Multiplicative.ofAdd (0, 1)) :=
  presentedThreeGenMulEquiv_apply_one hp _ _ _ _ _ _ _ _ _
@[simp, grind =] theorem iiamsG16MulEquiv_apply_z {p f : ℕ} (hp : p.Prime)
    (hf : (f ^ 2 + 1) % p = 0) :
    iiamsG16MulEquiv hp hf (IiamsG16.z p f) = SemidirectProduct.inr (Multiplicative.ofAdd 1) :=
  presentedThreeGenMulEquiv_apply_two hp _ _ _ _ _ _ _ _ _
@[simp, grind =] theorem iiamsG16MulEquiv_symm_apply {p f : ℕ} (hp : p.Prime)
    (hf : (f ^ 2 + 1) % p = 0) (g : SemidirectG16 p f hf) :
    (iiamsG16MulEquiv hp hf).symm g =
      (IiamsG16.x p f) ^ (Multiplicative.toAdd g.left).1.val *
        (IiamsG16.y p f) ^ (Multiplicative.toAdd g.left).2.val *
        (IiamsG16.z p f) ^ (Multiplicative.toAdd g.right).val := rfl

end ThreeGenModels

/-! ### Structural consequences: finiteness, cardinalities, element orders, `f`-independence, and
involution closures -/

section StructuralConsequences

private lemma zmodFour_orderOf_one : orderOf (Multiplicative.ofAdd (1 : ZMod 4)) = 4 := by
  have h4 : (Multiplicative.ofAdd (1 : ZMod 4)) ^ 4 = 1 := by
    rw [← ofAdd_nsmul, nsmul_one]; rfl
  refine orderOf_eq_of_pow_and_pow_div_prime h4 ?_
  intro q hq hdvd
  have hq2 : q = 2 := by
    have hle : q ≤ 4 := Nat.le_of_dvd (by decide) hdvd
    interval_cases q <;> first | rfl | exact absurd hq (by decide) | exact absurd hdvd (by decide)
  subst hq2; decide

private lemma semidirect_inr_orderOf_eq_four {A : Type*} [AddGroup A] (α : A ≃+ A)
    (hα : ∀ a : A, α (α (α (α a))) = a) :
    orderOf (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod 4)) :
      Multiplicative A ⋊[zmodFourAction α hα] Multiplicative (ZMod 4)) = 4 := by
  rw [orderOf_injective SemidirectProduct.inr SemidirectProduct.inr_injective]
  exact zmodFour_orderOf_one

private lemma semidirect_g4_finite (p f : ℕ) (hp : p.Prime) (hf : (f ^ 2 + 1) % (p ^ 2) = 0) :
    Finite (SemidirectG4 p f hf) := by
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  exact Finite.of_equiv (Multiplicative (ZMod (p ^ 2)) × Multiplicative (ZMod 4))
    SemidirectProduct.equivProd.symm

private lemma semidirect_g4_natCard (p f : ℕ) (hf : (f ^ 2 + 1) % (p ^ 2) = 0) :
    Nat.card (SemidirectG4 p f hf) = 4 * p ^ 2 := by
  rw [Nat.card_congr SemidirectProduct.equivProd, Nat.card_prod]
  have hc1 : Nat.card (Multiplicative (ZMod (p ^ 2))) = p ^ 2 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hc2 : Nat.card (Multiplicative (ZMod 4)) = 4 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  rw [hc1, hc2, mul_comm]

private lemma semidirect_threeGen_finite (p : ℕ) (hp : p.Prime)
    (α : (ZMod p × ZMod p) ≃+ (ZMod p × ZMod p)) (hα : ∀ v, α (α (α (α v))) = v) :
    Finite (SemidirectThreeGen p α hα) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  exact Finite.of_equiv (Multiplicative (ZMod p × ZMod p) × Multiplicative (ZMod 4))
    SemidirectProduct.equivProd.symm

private lemma semidirect_threeGen_natCard (p : ℕ)
    (α : (ZMod p × ZMod p) ≃+ (ZMod p × ZMod p)) (hα : ∀ v, α (α (α (α v))) = v) :
    Nat.card (SemidirectThreeGen p α hα) = 4 * p ^ 2 := by
  rw [Nat.card_congr SemidirectProduct.equivProd, Nat.card_prod]
  have hc1 : Nat.card (Multiplicative (ZMod p × ZMod p)) = p ^ 2 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod, sq]
  have hc2 : Nat.card (Multiplicative (ZMod 4)) = 4 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  rw [hc1, hc2, mul_comm]

namespace IiamsG4
open PaperLib.Combinatorics.MenonDifferenceSet.IiamsG4
theorem finite {p f : ℕ} (hp : p.Prime) (hf : (f ^ 2 + 1) % (p ^ 2) = 0) : Finite (IiamsG4 p f) :=
  @Finite.of_equiv _ _ (semidirect_g4_finite p f hp hf) (iiamsG4MulEquiv hp hf).toEquiv.symm
theorem natCard_eq {p f : ℕ} (hp : p.Prime) (hf : (f ^ 2 + 1) % (p ^ 2) = 0) :
    Nat.card (IiamsG4 p f) = 4 * p ^ 2 := by
  rw [Nat.card_congr (iiamsG4MulEquiv hp hf).toEquiv, semidirect_g4_natCard]
theorem orderOf_z {p f : ℕ} (hp : p.Prime) (hf : (f ^ 2 + 1) % (p ^ 2) = 0) :
    orderOf (z p f) = 4 := by
  rw [← (iiamsG4MulEquiv hp hf).orderOf_eq, iiamsG4MulEquiv_apply_z]
  exact semidirect_inr_orderOf_eq_four _ _
theorem exists_orderOf_eq_four {p f : ℕ} (hp : p.Prime) (hf : (f ^ 2 + 1) % (p ^ 2) = 0) :
    ∃ g : IiamsG4 p f, orderOf g = 4 := ⟨z p f, orderOf_z hp hf⟩
end IiamsG4

namespace IiamsG11
open PaperLib.Combinatorics.MenonDifferenceSet.IiamsG11
theorem finite {p : ℕ} (hp : p.Prime) : Finite (IiamsG11 p) :=
  @Finite.of_equiv _ _ (semidirect_threeGen_finite p hp (iiamsG11Aut p)
    (iiamsG11Aut_iter_four p)) (iiamsG11MulEquiv hp).toEquiv.symm
theorem natCard_eq {p : ℕ} (hp : p.Prime) : Nat.card (IiamsG11 p) = 4 * p ^ 2 := by
  rw [Nat.card_congr (iiamsG11MulEquiv hp).toEquiv, semidirect_threeGen_natCard]
theorem orderOf_z {p : ℕ} (hp : p.Prime) : orderOf (z p) = 4 := by
  rw [← (iiamsG11MulEquiv hp).orderOf_eq, iiamsG11MulEquiv_apply_z]
  exact semidirect_inr_orderOf_eq_four _ _
theorem exists_orderOf_eq_four {p : ℕ} (hp : p.Prime) : ∃ g : IiamsG11 p, orderOf g = 4 :=
  ⟨z p, orderOf_z hp⟩
end IiamsG11

namespace IiamsG13
open PaperLib.Combinatorics.MenonDifferenceSet.IiamsG13
theorem finite {p : ℕ} (hp : p.Prime) : Finite (IiamsG13 p) :=
  @Finite.of_equiv _ _ (semidirect_threeGen_finite p hp (iiamsG13Aut p)
    (iiamsG13Aut_iter_four p)) (iiamsG13MulEquiv hp).toEquiv.symm
theorem natCard_eq {p : ℕ} (hp : p.Prime) : Nat.card (IiamsG13 p) = 4 * p ^ 2 := by
  rw [Nat.card_congr (iiamsG13MulEquiv hp).toEquiv, semidirect_threeGen_natCard]
theorem orderOf_z {p : ℕ} (hp : p.Prime) : orderOf (z p) = 4 := by
  rw [← (iiamsG13MulEquiv hp).orderOf_eq, iiamsG13MulEquiv_apply_z]
  exact semidirect_inr_orderOf_eq_four _ _
theorem exists_orderOf_eq_four {p : ℕ} (hp : p.Prime) : ∃ g : IiamsG13 p, orderOf g = 4 :=
  ⟨z p, orderOf_z hp⟩
end IiamsG13

namespace IiamsG14
open PaperLib.Combinatorics.MenonDifferenceSet.IiamsG14
theorem finite {p f : ℕ} (hp : p.Prime) (hf : (f ^ 2 + 1) % p = 0) : Finite (IiamsG14 p f) :=
  @Finite.of_equiv _ _ (semidirect_threeGen_finite p hp (iiamsG14Aut p f hf)
    (iiamsG14Aut_iter_four p f hf)) (iiamsG14MulEquiv hp hf).toEquiv.symm
theorem natCard_eq {p f : ℕ} (hp : p.Prime) (hf : (f ^ 2 + 1) % p = 0) :
    Nat.card (IiamsG14 p f) = 4 * p ^ 2 := by
  rw [Nat.card_congr (iiamsG14MulEquiv hp hf).toEquiv, semidirect_threeGen_natCard]
theorem orderOf_z {p f : ℕ} (hp : p.Prime) (hf : (f ^ 2 + 1) % p = 0) : orderOf (z p f) = 4 := by
  rw [← (iiamsG14MulEquiv hp hf).orderOf_eq, iiamsG14MulEquiv_apply_z]
  exact semidirect_inr_orderOf_eq_four _ _
theorem exists_orderOf_eq_four {p f : ℕ} (hp : p.Prime) (hf : (f ^ 2 + 1) % p = 0) :
    ∃ g : IiamsG14 p f, orderOf g = 4 := ⟨z p f, orderOf_z hp hf⟩
end IiamsG14

namespace IiamsG15
open PaperLib.Combinatorics.MenonDifferenceSet.IiamsG15
theorem finite {p f : ℕ} (hp : p.Prime) (hf : (f ^ 2 + 1) % p = 0) : Finite (IiamsG15 p f) :=
  @Finite.of_equiv _ _ (semidirect_threeGen_finite p hp (iiamsG15Aut p f hf)
    (iiamsG15Aut_iter_four p f hf)) (iiamsG15MulEquiv hp hf).toEquiv.symm
theorem natCard_eq {p f : ℕ} (hp : p.Prime) (hf : (f ^ 2 + 1) % p = 0) :
    Nat.card (IiamsG15 p f) = 4 * p ^ 2 := by
  rw [Nat.card_congr (iiamsG15MulEquiv hp hf).toEquiv, semidirect_threeGen_natCard]
theorem orderOf_z {p f : ℕ} (hp : p.Prime) (hf : (f ^ 2 + 1) % p = 0) : orderOf (z p f) = 4 := by
  rw [← (iiamsG15MulEquiv hp hf).orderOf_eq, iiamsG15MulEquiv_apply_z]
  exact semidirect_inr_orderOf_eq_four _ _
theorem exists_orderOf_eq_four {p f : ℕ} (hp : p.Prime) (hf : (f ^ 2 + 1) % p = 0) :
    ∃ g : IiamsG15 p f, orderOf g = 4 := ⟨z p f, orderOf_z hp hf⟩
end IiamsG15

namespace IiamsG16
open PaperLib.Combinatorics.MenonDifferenceSet.IiamsG16
theorem finite {p f : ℕ} (hp : p.Prime) (hf : (f ^ 2 + 1) % p = 0) : Finite (IiamsG16 p f) :=
  @Finite.of_equiv _ _ (semidirect_threeGen_finite p hp (iiamsG16Aut p f hf)
    (iiamsG16Aut_iter_four p f hf)) (iiamsG16MulEquiv hp hf).toEquiv.symm
theorem natCard_eq {p f : ℕ} (hp : p.Prime) (hf : (f ^ 2 + 1) % p = 0) :
    Nat.card (IiamsG16 p f) = 4 * p ^ 2 := by
  rw [Nat.card_congr (iiamsG16MulEquiv hp hf).toEquiv, semidirect_threeGen_natCard]
theorem orderOf_z {p f : ℕ} (hp : p.Prime) (hf : (f ^ 2 + 1) % p = 0) : orderOf (z p f) = 4 := by
  rw [← (iiamsG16MulEquiv hp hf).orderOf_eq, iiamsG16MulEquiv_apply_z]
  exact semidirect_inr_orderOf_eq_four _ _
theorem exists_orderOf_eq_four {p f : ℕ} (hp : p.Prime) (hf : (f ^ 2 + 1) % p = 0) :
    ∃ g : IiamsG16 p f, orderOf g = 4 := ⟨z p f, orderOf_z hp hf⟩
end IiamsG16

/-! #### Parameter-independence in `f` -/

private lemma zmod_eq_or_eq_neg_of_sq_eq_neg_one_prime {p f₁ f₂ : ℕ} (hp : p.Prime)
    (hf₁ : (f₁ ^ 2 + 1) % p = 0) (hf₂ : (f₂ ^ 2 + 1) % p = 0) :
    (f₁ : ZMod p) = (f₂ : ZMod p) ∨ (f₁ : ZMod p) = -(f₂ : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  have hsq : (f₁ : ZMod p) ^ 2 = (f₂ : ZMod p) ^ 2 := by
    rw [zmod_sq_eq_neg_one hf₁, zmod_sq_eq_neg_one hf₂]
  exact eq_or_eq_neg_of_sq_eq_sq _ _ hsq

private lemma int_dvd_sq_mul_coprime {p : ℕ} {a b : ℤ} (hp : p.Prime)
    (hdvd : (p : ℤ) ^ 2 ∣ a * b) (hcop : ¬ ((p : ℤ) ∣ a ∧ (p : ℤ) ∣ b)) :
    (p : ℤ) ^ 2 ∣ a ∨ (p : ℤ) ^ 2 ∣ b := by
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have h1 : (p : ℤ) ∣ a * b := dvd_trans (dvd_pow_self (p : ℤ) (by decide)) hdvd
  have hgcd_one : ∀ c : ℤ, ¬ (p : ℤ) ∣ c → Int.gcd ((p : ℤ) ^ 2) c = 1 := by
    intro c hnc
    have hcop_nat : Nat.Coprime p c.natAbs := hp.coprime_iff_not_dvd.mpr
      fun hd ↦ hnc (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hd))
    simpa [Int.gcd, Int.natAbs_pow] using hcop_nat.pow_left 2
  rcases hp_int.dvd_or_dvd h1 with ha | hb
  · have hnb : ¬ (p : ℤ) ∣ b := fun hb ↦ hcop ⟨ha, hb⟩
    exact Or.inl (Int.dvd_of_dvd_mul_left_of_gcd_one hdvd (hgcd_one b hnb))
  · have hna : ¬ (p : ℤ) ∣ a := fun ha ↦ hcop ⟨ha, hb⟩
    exact Or.inr (Int.dvd_of_dvd_mul_right_of_gcd_one hdvd (hgcd_one a hna))

private lemma zmod_eq_or_eq_neg_of_sq_eq_neg_one_prime_sq {p f₁ f₂ : ℕ} (hp : p.Prime)
    (hf₁ : (f₁ ^ 2 + 1) % (p ^ 2) = 0) (hf₂ : (f₂ ^ 2 + 1) % (p ^ 2) = 0) :
    (f₁ : ZMod (p ^ 2)) = (f₂ : ZMod (p ^ 2)) ∨
      (f₁ : ZMod (p ^ 2)) = -(f₂ : ZMod (p ^ 2)) := by
  rcases hp.eq_two_or_odd with rfl | _
  · have hsq1 : 4 ∣ f₁ ^ 2 + 1 := Nat.dvd_of_mod_eq_zero hf₁
    have h4 : ¬ 4 ∣ f₁ ^ 2 + 1 := by
      have hm := Nat.mod_lt f₁ (by decide : 0 < 4)
      have hsq_mod : (f₁ ^ 2 + 1) % 4 = ((f₁ % 4) ^ 2 + 1) % 4 := by
        simp [Nat.add_mod, Nat.pow_mod]
      intro hd
      have h0 : ((f₁ % 4) ^ 2 + 1) % 4 = 0 := by rw [← hsq_mod]; exact Nat.mod_eq_zero_of_dvd hd
      interval_cases f₁ % 4 <;> contradiction
    exact absurd hsq1 h4
  have hd1 : (p : ℤ) ^ 2 ∣ (f₁ : ℤ) ^ 2 + 1 := by exact_mod_cast Nat.dvd_of_mod_eq_zero hf₁
  have hd2 : (p : ℤ) ^ 2 ∣ (f₂ : ℤ) ^ 2 + 1 := by exact_mod_cast Nat.dvd_of_mod_eq_zero hf₂
  have hdiff : (p : ℤ) ^ 2 ∣ ((f₁ : ℤ) - f₂) * (f₁ + f₂) := by
    have hsub := dvd_sub hd1 hd2
    have heq : ((f₁ : ℤ) ^ 2 + 1) - ((f₂ : ℤ) ^ 2 + 1) = (f₁ - f₂) * (f₁ + f₂) := by ring
    rwa [heq] at hsub
  have hnot_both : ¬ ((p : ℤ) ∣ (f₁ : ℤ) - f₂ ∧ (p : ℤ) ∣ (f₁ : ℤ) + f₂) := by
    rintro ⟨hm, hsum⟩
    have h2f1 : (p : ℤ) ∣ 2 * (f₁ : ℤ) := by
      have heq : 2 * (f₁ : ℤ) = (f₁ - f₂) + (f₁ + f₂) := by ring
      rw [heq]; exact dvd_add hm hsum
    have hgcd : Int.gcd (p : ℤ) 2 = 1 := by
      have hp_not_dvd_two : ¬ p ∣ 2 := by
        intro hd
        rcases (Nat.dvd_prime Nat.prime_two).mp hd with rfl | h2
        · exact absurd hp (by decide)
        · exact absurd h2 (by omega)
      simpa [Int.gcd] using hp.coprime_iff_not_dvd.mpr hp_not_dvd_two
    have hp_f1 : (p : ℤ) ∣ (f₁ : ℤ) :=
      Int.dvd_of_dvd_mul_right_of_gcd_one h2f1 hgcd
    have hp_one : (p : ℤ) ∣ 1 := by
      have hp_hd1 : (p : ℤ) ∣ (f₁ : ℤ) ^ 2 + 1 :=
        dvd_trans (dvd_pow_self (p : ℤ) (by decide)) hd1
      have heq : (1 : ℤ) = ((f₁ : ℤ) ^ 2 + 1) - (f₁ : ℤ) ^ 2 := by ring
      rw [heq]; exact dvd_sub hp_hd1 (dvd_pow hp_f1 (by decide))
    have : (p : ℤ) ≤ 1 := Int.le_of_dvd (by decide) hp_one
    have := hp.two_le; omega
  rcases int_dvd_sq_mul_coprime hp hdiff hnot_both with hsub | hadd
  · left
    have hcast : ((p ^ 2 : ℕ) : ℤ) ∣ ((f₁ : ℤ) - f₂) := by exact_mod_cast hsub
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd ((f₁ : ℤ) - f₂) (p ^ 2)).mpr hcast
    rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast] at hz
    exact sub_eq_zero.mp hz
  · right
    have hcast : ((p ^ 2 : ℕ) : ℤ) ∣ ((f₁ : ℤ) + f₂) := by exact_mod_cast hadd
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd ((f₁ : ℤ) + f₂) (p ^ 2)).mpr hcast
    rw [Int.cast_add, Int.cast_natCast, Int.cast_natCast] at hz
    exact eq_neg_of_add_eq_zero_left hz

private lemma zmod_neg_eq_pow_three {n f : ℕ} (hf : (f ^ 2 + 1) % n = 0) :
    (-(f : ZMod n)) = (f : ZMod n) ^ 3 := by
  have hsq := zmod_sq_eq_neg_one hf
  calc -(f : ZMod n) = (-1) * (f : ZMod n) := by ring
    _ = (f : ZMod n) ^ 2 * (f : ZMod n) := by rw [hsq]
    _ = (f : ZMod n) ^ 3 := by ring

private lemma zmod_eq_pow_three_of_eq_neg {n f₁ f₂ : ℕ} (hf₂ : (f₂ ^ 2 + 1) % n = 0)
    (heq : (f₁ : ZMod n) = -(f₂ : ZMod n)) : (f₁ : ZMod n) = (f₂ : ZMod n) ^ 3 := by
  rw [heq, zmod_neg_eq_pow_three hf₂]

private lemma inv_mul_pow_mul {G : Type*} [Group G] (z g : G) (k : ℕ) :
    z⁻¹ * g ^ k * z = (z⁻¹ * g * z) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc z⁻¹ * g ^ (k + 1) * z = (z⁻¹ * g ^ k * z) * (z⁻¹ * g * z) := by rw [pow_succ]; group
      _ = (z⁻¹ * g * z) ^ k * (z⁻¹ * g * z) := by rw [ih]
      _ = (z⁻¹ * g * z) ^ (k + 1) := (pow_succ _ _).symm

private lemma zpow_or_pow_three_conj {G : Type*} [Group G] {g z : G} {n f₁ f₂ : ℕ}
    (hg : g ^ n = 1) (hconj : z⁻¹ * g * z = g ^ f₂) (heq : (f₁ : ZMod n) = (f₂ : ZMod n) ^ 3) :
    (z ^ 3)⁻¹ * g * (z ^ 3) = g ^ f₁ := by
  have hstep1 : z⁻¹ * g ^ f₂ * z = g ^ (f₂ * f₂) := by
    calc z⁻¹ * g ^ f₂ * z = (z⁻¹ * g * z) ^ f₂ := inv_mul_pow_mul z g f₂
      _ = (g ^ f₂) ^ f₂ := by rw [hconj]
      _ = g ^ (f₂ * f₂) := (pow_mul _ _ _).symm
  have hstep2 : z⁻¹ * g ^ (f₂ * f₂) * z = g ^ (f₂ ^ 3) := by
    calc z⁻¹ * g ^ (f₂ * f₂) * z = (z⁻¹ * g * z) ^ (f₂ * f₂) := inv_mul_pow_mul z g (f₂ * f₂)
      _ = (g ^ f₂) ^ (f₂ * f₂) := by rw [hconj]
      _ = g ^ (f₂ ^ 3) := by rw [← pow_mul]; ring_nf
  have hconj3 : (z ^ 3)⁻¹ * g * (z ^ 3) = g ^ (f₂ ^ 3) := by
    have h3 : (z ^ 3)⁻¹ * g * (z ^ 3) = z⁻¹ * (z⁻¹ * (z⁻¹ * g * z) * z) * z := by
      have hp3 : z ^ 3 = z * (z * z) := by rw [pow_succ, pow_two, mul_assoc]
      rw [hp3]; group
    rw [h3, hconj, hstep1, hstep2]
  have hmod : g ^ f₁ = g ^ (f₂ ^ 3) := by
    by_cases hn0 : n = 0
    · subst hn0
      have hf1_eq : (f₁ : ℤ) = (f₂ : ℤ) ^ 3 := heq
      have hf1_nat : f₁ = f₂ ^ 3 := by exact_mod_cast hf1_eq
      rw [hf1_nat]
    · have : NeZero n := ⟨hn0⟩
      have hcast : ((f₁ : ℕ) : ZMod n) = ((f₂ ^ 3 : ℕ) : ZMod n) := by push_cast; exact heq
      have hmodeq : f₁ % n = (f₂ ^ 3) % n := by
        have hv := congrArg ZMod.val hcast
        simpa only [ZMod.val_natCast] using hv
      calc g ^ f₁ = g ^ (f₁ % n) := by
            conv_lhs => rw [← Nat.mod_add_div f₁ n]
            rw [pow_add, pow_mul, hg, one_pow, mul_one]
        _ = g ^ ((f₂ ^ 3) % n) := by rw [hmodeq]
        _ = g ^ (f₂ ^ 3) := by
            conv_rhs => rw [← Nat.mod_add_div (f₂ ^ 3) n]
            rw [pow_add, pow_mul, hg, one_pow, mul_one]
  exact hconj3.trans hmod.symm

private lemma pow_eq_of_zmod_eq {G : Type*} [Group G] {g : G} {n f₁ f₂ : ℕ} (hg : g ^ n = 1)
    (heq : (f₁ : ZMod n) = (f₂ : ZMod n)) : g ^ f₁ = g ^ f₂ := by
  by_cases hn0 : n = 0
  · subst hn0
    have hzeq : (f₁ : ℤ) = (f₂ : ℤ) := heq
    have hf_eq : f₁ = f₂ := Int.ofNat.inj hzeq
    rw [hf_eq]
  · have : NeZero n := ⟨hn0⟩
    have hmodeq : f₁ % n = f₂ % n := by
      have hv := congrArg ZMod.val heq
      simpa only [ZMod.val_natCast] using hv
    calc g ^ f₁ = g ^ (f₁ % n) := by
          conv_lhs => rw [← Nat.mod_add_div f₁ n]
          rw [pow_add, pow_mul, hg, one_pow, mul_one]
      _ = g ^ (f₂ % n) := by rw [hmodeq]
      _ = g ^ f₂ := by
          conv_rhs => rw [← Nat.mod_add_div f₂ n]
          rw [pow_add, pow_mul, hg, one_pow, mul_one]

private lemma zpow_three_pow_four {G : Type*} [Group G] {z : G} (hz : z ^ 4 = 1) :
    (z ^ 3) ^ 4 = 1 := by
  calc (z ^ 3) ^ 4 = (z ^ 4) ^ 3 := by rw [← pow_mul, ← pow_mul, mul_comm]
    _ = 1 := by rw [hz, one_pow]

private lemma pow_three_pow_three {G : Type*} [Group G] {g : G} (hg : g ^ 4 = 1) :
    (g ^ 3) ^ 3 = g := by
  calc (g ^ 3) ^ 3 = (g ^ 4) ^ 2 * g := by group
    _ = g := by rw [hg, one_pow, one_mul]

private lemma conj_pow_three_of_comm {G : Type*} [Group G] {g z : G} (hc : z⁻¹ * g * z = g) :
    (z ^ 3)⁻¹ * g * (z ^ 3) = g := by
  have h3 : (z ^ 3)⁻¹ * g * (z ^ 3) = z⁻¹ * (z⁻¹ * (z⁻¹ * g * z) * z) * z := by
    have hp3 : z ^ 3 = z * (z * z) := by rw [pow_succ, pow_two, mul_assoc]
    rw [hp3]; group
  rw [h3, hc, hc, hc]

private lemma conj_pow_three_of_inv {G : Type*} [Group G] {g z : G} (hc : z⁻¹ * g * z = g⁻¹) :
    (z ^ 3)⁻¹ * g * (z ^ 3) = g⁻¹ := by
  have hstep : z⁻¹ * g⁻¹ * z = g := by
    calc z⁻¹ * g⁻¹ * z = (z⁻¹ * g * z)⁻¹ := by group
      _ = g := by rw [hc, inv_inv]
  have h3 : (z ^ 3)⁻¹ * g * (z ^ 3) = z⁻¹ * (z⁻¹ * (z⁻¹ * g * z) * z) * z := by
    have hp3 : z ^ 3 = z * (z * z) := by rw [pow_succ, pow_two, mul_assoc]
    rw [hp3]; group
  rw [h3, hc, hstep, hc]

namespace IiamsG4
open PaperLib.Combinatorics.MenonDifferenceSet.IiamsG4

/-- Independence of `PresentedGroup.IiamsG4 p f` from the choice of $f$ satisfying
$(f^2 + 1) \bmod p^2 = 0$. -/
theorem nonempty_mulEquiv {p f₁ f₂ : ℕ} (hp : p.Prime)
    (hf₁ : (f₁ ^ 2 + 1) % (p ^ 2) = 0) (hf₂ : (f₂ ^ 2 + 1) % (p ^ 2) = 0) :
    Nonempty (IiamsG4 p f₁ ≃* IiamsG4 p f₂) := by
  rcases zmod_eq_or_eq_neg_of_sq_eq_neg_one_prime_sq hp hf₁ hf₂ with heq | heq
  · refine ⟨MonoidHom.toMulEquiv
      (lift (x p f₂) (z p f₂) (x_pow_sq p f₂) (z_pow_four p f₂)
        (by rw [z_inv_mul_x_mul_z, pow_eq_of_zmod_eq (x_pow_sq p f₂) heq]))
      (lift (x p f₁) (z p f₁) (x_pow_sq p f₁) (z_pow_four p f₁)
        (by rw [z_inv_mul_x_mul_z, pow_eq_of_zmod_eq (x_pow_sq p f₁) heq.symm]))
      (by ext <;> simp) (by ext <;> simp)⟩
  · have h31 : (f₁ : ZMod (p ^ 2)) = (f₂ : ZMod (p ^ 2)) ^ 3 :=
      zmod_eq_pow_three_of_eq_neg hf₂ heq
    have h32 : (f₂ : ZMod (p ^ 2)) = (f₁ : ZMod (p ^ 2)) ^ 3 :=
      zmod_eq_pow_three_of_eq_neg hf₁ (neg_eq_iff_eq_neg.mp heq.symm)
    refine ⟨MonoidHom.toMulEquiv
      (lift (x p f₂) ((z p f₂) ^ 3) (x_pow_sq p f₂) (zpow_three_pow_four (z_pow_four p f₂))
        (zpow_or_pow_three_conj (x_pow_sq p f₂) (z_inv_mul_x_mul_z p f₂) h31))
      (lift (x p f₁) ((z p f₁) ^ 3) (x_pow_sq p f₁) (zpow_three_pow_four (z_pow_four p f₁))
        (zpow_or_pow_three_conj (x_pow_sq p f₁) (z_inv_mul_x_mul_z p f₁) h32))
      (by ext <;> simp [pow_three_pow_three (z_pow_four p f₁)])
      (by ext <;> simp [pow_three_pow_three (z_pow_four p f₂)])⟩

end IiamsG4

private lemma threeGen_nonempty_mulEquiv_f {p f₁ f₂ : ℕ} (hp : p.Prime)
    (hf₁ : (f₁ ^ 2 + 1) % p = 0) (hf₂ : (f₂ ^ 2 + 1) % p = 0)
    {G₁ G₂ : Type} [Group G₁] [Group G₂]
    (x₁ y₁ z₁ : G₁) (x₂ y₂ z₂ : G₂)
    (hom_ext₁ : ∀ {φ₁ φ₂ : G₁ →* G₁},
      φ₁ x₁ = φ₂ x₁ → φ₁ y₁ = φ₂ y₁ → φ₁ z₁ = φ₂ z₁ → φ₁ = φ₂)
    (hom_ext₂ : ∀ {φ₁ φ₂ : G₂ →* G₂},
      φ₁ x₂ = φ₂ x₂ → φ₁ y₂ = φ₂ y₂ → φ₁ z₂ = φ₂ z₂ → φ₁ = φ₂)
    (hz₁ : z₁ ^ 4 = 1) (hz₂ : z₂ ^ 4 = 1)
    (h_eq : (f₁ : ZMod p) = (f₂ : ZMod p) →
      ∃ (φ₁ : G₁ →* G₂) (φ₂ : G₂ →* G₁),
        (φ₁ x₁ = x₂ ∧ φ₁ y₁ = y₂ ∧ φ₁ z₁ = z₂) ∧
        (φ₂ x₂ = x₁ ∧ φ₂ y₂ = y₁ ∧ φ₂ z₂ = z₁))
    (h_neg : (f₁ : ZMod p) = (f₂ : ZMod p) ^ 3 → (f₂ : ZMod p) = (f₁ : ZMod p) ^ 3 →
      ∃ (φ₁ : G₁ →* G₂) (φ₂ : G₂ →* G₁),
        (φ₁ x₁ = x₂ ∧ φ₁ y₁ = y₂ ∧ φ₁ z₁ = z₂ ^ 3) ∧
        (φ₂ x₂ = x₁ ∧ φ₂ y₂ = y₁ ∧ φ₂ z₂ = z₁ ^ 3)) :
    Nonempty (G₁ ≃* G₂) := by
  rcases zmod_eq_or_eq_neg_of_sq_eq_neg_one_prime hp hf₁ hf₂ with heq | heq
  · rcases h_eq heq with ⟨φ₁, φ₂, ⟨hx1, hy1, hz1⟩, ⟨hx2, hy2, hz2⟩⟩
    exact ⟨MonoidHom.toMulEquiv φ₁ φ₂
      (hom_ext₁ (by simp [hx1, hx2]) (by simp [hy1, hy2]) (by simp [hz1, hz2]))
      (hom_ext₂ (by simp [hx1, hx2]) (by simp [hy1, hy2]) (by simp [hz1, hz2]))⟩
  · have h31 : (f₁ : ZMod p) = (f₂ : ZMod p) ^ 3 := zmod_eq_pow_three_of_eq_neg hf₂ heq
    have h32 : (f₂ : ZMod p) = (f₁ : ZMod p) ^ 3 :=
      zmod_eq_pow_three_of_eq_neg hf₁ (neg_eq_iff_eq_neg.mp heq.symm)
    rcases h_neg h31 h32 with ⟨φ₁, φ₂, ⟨hx1, hy1, hz1⟩, ⟨hx2, hy2, hz2⟩⟩
    exact ⟨MonoidHom.toMulEquiv φ₁ φ₂
      (hom_ext₁ (by simp [hx1, hx2]) (by simp [hy1, hy2])
        (by simp [hz1, hz2, pow_three_pow_three hz₁]))
      (hom_ext₂ (by simp [hx1, hx2]) (by simp [hy1, hy2])
        (by simp [hz1, hz2, pow_three_pow_three hz₂]))⟩

namespace IiamsG14
open PaperLib.Combinatorics.MenonDifferenceSet.IiamsG14

/-- Independence of `PresentedGroup.IiamsG14 p f` from the choice of $f$ satisfying
$(f^2 + 1) \bmod p = 0$. -/
theorem nonempty_mulEquiv {p f₁ f₂ : ℕ} (hp : p.Prime)
    (hf₁ : (f₁ ^ 2 + 1) % p = 0) (hf₂ : (f₂ ^ 2 + 1) % p = 0) :
    Nonempty (IiamsG14 p f₁ ≃* IiamsG14 p f₂) :=
  threeGen_nonempty_mulEquiv_f hp hf₁ hf₂ (x p f₁) (y p f₁) (z p f₁) (x p f₂) (y p f₂) (z p f₂)
    hom_ext hom_ext (z_pow_four p f₁) (z_pow_four p f₂)
    (fun heq ↦ ⟨
      lift (x p f₂) (y p f₂) (z p f₂) (x_pow p f₂) (y_pow p f₂) (mul_comm_x_y p f₂)
        (z_pow_four p f₂) (z_inv_mul_x_mul_z p f₂)
        (by rw [z_inv_mul_y_mul_z, pow_eq_of_zmod_eq (y_pow p f₂) heq]),
      lift (x p f₁) (y p f₁) (z p f₁) (x_pow p f₁) (y_pow p f₁) (mul_comm_x_y p f₁)
        (z_pow_four p f₁) (z_inv_mul_x_mul_z p f₁)
        (by rw [z_inv_mul_y_mul_z, pow_eq_of_zmod_eq (y_pow p f₁) heq.symm]),
      by simp, by simp⟩)
    (fun h31 h32 ↦ ⟨
      lift (x p f₂) (y p f₂) ((z p f₂) ^ 3) (x_pow p f₂) (y_pow p f₂) (mul_comm_x_y p f₂)
        (zpow_three_pow_four (z_pow_four p f₂)) (conj_pow_three_of_comm (z_inv_mul_x_mul_z p f₂))
        (zpow_or_pow_three_conj (y_pow p f₂) (z_inv_mul_y_mul_z p f₂) h31),
      lift (x p f₁) (y p f₁) ((z p f₁) ^ 3) (x_pow p f₁) (y_pow p f₁) (mul_comm_x_y p f₁)
        (zpow_three_pow_four (z_pow_four p f₁)) (conj_pow_three_of_comm (z_inv_mul_x_mul_z p f₁))
        (zpow_or_pow_three_conj (y_pow p f₁) (z_inv_mul_y_mul_z p f₁) h32),
      by simp, by simp⟩)

end IiamsG14

namespace IiamsG15
open PaperLib.Combinatorics.MenonDifferenceSet.IiamsG15

/-- Independence of `PresentedGroup.IiamsG15 p f` from the choice of $f$ satisfying
$(f^2 + 1) \bmod p = 0$. -/
theorem nonempty_mulEquiv {p f₁ f₂ : ℕ} (hp : p.Prime)
    (hf₁ : (f₁ ^ 2 + 1) % p = 0) (hf₂ : (f₂ ^ 2 + 1) % p = 0) :
    Nonempty (IiamsG15 p f₁ ≃* IiamsG15 p f₂) :=
  threeGen_nonempty_mulEquiv_f hp hf₁ hf₂ (x p f₁) (y p f₁) (z p f₁) (x p f₂) (y p f₂) (z p f₂)
    hom_ext hom_ext (z_pow_four p f₁) (z_pow_four p f₂)
    (fun heq ↦ ⟨
      lift (x p f₂) (y p f₂) (z p f₂) (x_pow p f₂) (y_pow p f₂) (mul_comm_x_y p f₂)
        (z_pow_four p f₂) (z_inv_mul_x_mul_z p f₂)
        (by rw [z_inv_mul_y_mul_z, pow_eq_of_zmod_eq (y_pow p f₂) heq]),
      lift (x p f₁) (y p f₁) (z p f₁) (x_pow p f₁) (y_pow p f₁) (mul_comm_x_y p f₁)
        (z_pow_four p f₁) (z_inv_mul_x_mul_z p f₁)
        (by rw [z_inv_mul_y_mul_z, pow_eq_of_zmod_eq (y_pow p f₁) heq.symm]),
      by simp, by simp⟩)
    (fun h31 h32 ↦ ⟨
      lift (x p f₂) (y p f₂) ((z p f₂) ^ 3) (x_pow p f₂) (y_pow p f₂) (mul_comm_x_y p f₂)
        (zpow_three_pow_four (z_pow_four p f₂)) (conj_pow_three_of_inv (z_inv_mul_x_mul_z p f₂))
        (zpow_or_pow_three_conj (y_pow p f₂) (z_inv_mul_y_mul_z p f₂) h31),
      lift (x p f₁) (y p f₁) ((z p f₁) ^ 3) (x_pow p f₁) (y_pow p f₁) (mul_comm_x_y p f₁)
        (zpow_three_pow_four (z_pow_four p f₁)) (conj_pow_three_of_inv (z_inv_mul_x_mul_z p f₁))
        (zpow_or_pow_three_conj (y_pow p f₁) (z_inv_mul_y_mul_z p f₁) h32),
      by simp, by simp⟩)

end IiamsG15

namespace IiamsG16
open PaperLib.Combinatorics.MenonDifferenceSet.IiamsG16

/-- Independence of `PresentedGroup.IiamsG16 p f` from the choice of $f$ satisfying
$(f^2 + 1) \bmod p = 0$. -/
theorem nonempty_mulEquiv {p f₁ f₂ : ℕ} (hp : p.Prime)
    (hf₁ : (f₁ ^ 2 + 1) % p = 0) (hf₂ : (f₂ ^ 2 + 1) % p = 0) :
    Nonempty (IiamsG16 p f₁ ≃* IiamsG16 p f₂) :=
  threeGen_nonempty_mulEquiv_f hp hf₁ hf₂ (x p f₁) (y p f₁) (z p f₁) (x p f₂) (y p f₂) (z p f₂)
    hom_ext hom_ext (z_pow_four p f₁) (z_pow_four p f₂)
    (fun heq ↦ ⟨
      lift (x p f₂) (y p f₂) (z p f₂) (x_pow p f₂) (y_pow p f₂) (mul_comm_x_y p f₂)
        (z_pow_four p f₂) (by rw [z_inv_mul_x_mul_z, pow_eq_of_zmod_eq (x_pow p f₂) heq])
        (by rw [z_inv_mul_y_mul_z, pow_eq_of_zmod_eq (y_pow p f₂) heq]),
      lift (x p f₁) (y p f₁) (z p f₁) (x_pow p f₁) (y_pow p f₁) (mul_comm_x_y p f₁)
        (z_pow_four p f₁) (by rw [z_inv_mul_x_mul_z, pow_eq_of_zmod_eq (x_pow p f₁) heq.symm])
        (by rw [z_inv_mul_y_mul_z, pow_eq_of_zmod_eq (y_pow p f₁) heq.symm]),
      by simp, by simp⟩)
    (fun h31 h32 ↦ ⟨
      lift (x p f₂) (y p f₂) ((z p f₂) ^ 3) (x_pow p f₂) (y_pow p f₂) (mul_comm_x_y p f₂)
        (zpow_three_pow_four (z_pow_four p f₂))
        (zpow_or_pow_three_conj (x_pow p f₂) (z_inv_mul_x_mul_z p f₂) h31)
        (zpow_or_pow_three_conj (y_pow p f₂) (z_inv_mul_y_mul_z p f₂) h31),
      lift (x p f₁) (y p f₁) ((z p f₁) ^ 3) (x_pow p f₁) (y_pow p f₁) (mul_comm_x_y p f₁)
        (zpow_three_pow_four (z_pow_four p f₁))
        (zpow_or_pow_three_conj (x_pow p f₁) (z_inv_mul_x_mul_z p f₁) h32)
        (zpow_or_pow_three_conj (y_pow p f₁) (z_inv_mul_y_mul_z p f₁) h32),
      by simp, by simp⟩)

end IiamsG16

/-! #### Involution-closure subgroups of `IiamsG4`, `IiamsG13`, and `IiamsG16` -/

private lemma semidirect_even_subgroup_card {A : Type*} [AddGroup A] (α : A ≃+ A)
    (hα : ∀ a : A, α (α (α (α a))) = a)
    (hsq_inv : ∀ a : A, α (α a) = -a) (hodd : ∀ a : A, a + a = 0 → a = 0) :
    Nat.card (Subgroup.closure
        {g : Multiplicative A ⋊[zmodFourAction α hα] Multiplicative (ZMod 4) | g ^ 2 = 1}) =
      2 * Nat.card A := by
  let S := Multiplicative A ⋊[zmodFourAction α hα] Multiplicative (ZMod 4)
  let K : Subgroup S :=
    { carrier := {g : S | g.right = Multiplicative.ofAdd 0 ∨ g.right = Multiplicative.ofAdd 2}
      mul_mem' := by
        rintro ⟨a, u⟩ ⟨b, v⟩ hu hv
        change (u = Multiplicative.ofAdd 0 ∨ u = Multiplicative.ofAdd 2) at hu
        change (v = Multiplicative.ofAdd 0 ∨ v = Multiplicative.ofAdd 2) at hv
        change (u * v = Multiplicative.ofAdd 0 ∨ u * v = Multiplicative.ofAdd 2)
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
        · left; simp
        · right; simp
        · right; simp
        · left; rw [← ofAdd_add]; decide
      one_mem' := Or.inl rfl
      inv_mem' := by
        rintro ⟨a, u⟩ hu
        change (u = Multiplicative.ofAdd 0 ∨ u = Multiplicative.ofAdd 2) at hu
        change (u⁻¹ = Multiplicative.ofAdd 0 ∨ u⁻¹ = Multiplicative.ofAdd 2)
        rcases hu with rfl | rfl
        · left; simp
        · right; rw [← ofAdd_neg]; decide }
  have hsq_symm : ∀ a : A, α.symm (α.symm a) = -a := by
    intro a
    have h := hsq_inv (α.symm (α.symm a))
    simp only [AddEquiv.apply_symm_apply] at h
    exact neg_eq_iff_eq_neg.mp h.symm
  have hinv_iff : ∀ g : S, g ^ 2 = 1 ↔ (g = 1 ∨ g.right = Multiplicative.ofAdd 2) := by
    intro ⟨a, u⟩
    induction u using Multiplicative.rec with
    | ofAdd r =>
      have hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by
        fin_cases r <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) |
          exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inr rfl))
      rcases hr with rfl | rfl | rfl | rfl
      · constructor
        · intro h
          left
          have hleft : Multiplicative.toAdd a + Multiplicative.toAdd a = 0 := by
            have hL : ((⟨a, Multiplicative.ofAdd (0 : ZMod 4)⟩ : S) ^ 2).left = 1 :=
              congrArg SemidirectProduct.left h
            have hL' : a * zmodFourAction α hα (Multiplicative.ofAdd 0) a = 1 := by
              simpa [pow_two] using hL
            have hz0 : zmodFourAction α hα (Multiplicative.ofAdd 0) a = a := by
              have h0 : Multiplicative.ofAdd (0 : ZMod 4) = 1 := rfl
              rw [h0, map_one]; rfl
            rw [hz0] at hL'
            simpa [← toAdd_mul] using congrArg Multiplicative.toAdd hL'
          ext
          · exact hodd _ hleft
          · rfl
        · rintro (h1 | h2)
          · rw [h1, one_pow]
          · change Multiplicative.ofAdd (0 : ZMod 4) = Multiplicative.ofAdd 2 at h2
            exact absurd h2 (by decide)
      · constructor
        · intro h
          have hr1 : (Multiplicative.ofAdd (1 : ZMod 4)) * (Multiplicative.ofAdd (1 : ZMod 4)) =
              1 := congrArg SemidirectProduct.right h
          exact absurd hr1 (by decide)
        · rintro (h1 | h2)
          · have hr1 : Multiplicative.ofAdd (1 : ZMod 4) = 1 := congrArg SemidirectProduct.right h1
            exact absurd hr1 (by decide)
          · change Multiplicative.ofAdd (1 : ZMod 4) = Multiplicative.ofAdd 2 at h2
            exact absurd h2 (by decide)
      · constructor
        · intro _; right; rfl
        · intro _
          induction a using Multiplicative.rec with
          | ofAdd a₀ =>
            ext
            · have hL : ((⟨Multiplicative.ofAdd a₀, Multiplicative.ofAdd (2 : ZMod 4)⟩ : S) ^
                  2).left = Multiplicative.ofAdd a₀ *
                    zmodFourAction α hα (Multiplicative.ofAdd 2) (Multiplicative.ofAdd a₀) := by
                rw [pow_two]; rfl
              rw [hL, zmodFourAction_ofAdd_two_apply, hsq_symm, ← ofAdd_add, add_neg_cancel,
                ofAdd_zero]
              rfl
            · change Multiplicative.ofAdd (2 : ZMod 4) * Multiplicative.ofAdd (2 : ZMod 4) = 1
              rw [← ofAdd_add]; decide
      · constructor
        · intro h
          have hr3 : (Multiplicative.ofAdd (3 : ZMod 4)) * (Multiplicative.ofAdd (3 : ZMod 4)) =
              1 := congrArg SemidirectProduct.right h
          exact absurd hr3 (by decide)
        · rintro (h1 | h2)
          · have hr3 : Multiplicative.ofAdd (3 : ZMod 4) = 1 := congrArg SemidirectProduct.right h1
            exact absurd hr3 (by decide)
          · change Multiplicative.ofAdd (3 : ZMod 4) = Multiplicative.ofAdd 2 at h2
            exact absurd h2 (by decide)
  have hcl : Subgroup.closure {g : S | g ^ 2 = 1} = K := by
    refine le_antisymm ((Subgroup.closure_le K).mpr ?_) ?_
    · intro g hg
      rcases (hinv_iff g).mp hg with rfl | h2
      · exact K.one_mem
      · exact Or.inr h2
    · rintro ⟨a, u⟩ (h0 | h2)
      · have ha2 : (⟨a, Multiplicative.ofAdd (2 : ZMod 4)⟩ : S) ∈
            Subgroup.closure {g : S | g ^ 2 = 1} :=
          Subgroup.subset_closure ((hinv_iff _).mpr (Or.inr rfl))
        have h12 : (⟨1, Multiplicative.ofAdd (2 : ZMod 4)⟩ : S) ∈
            Subgroup.closure {g : S | g ^ 2 = 1} :=
          Subgroup.subset_closure ((hinv_iff _).mpr (Or.inr rfl))
        have hprod : (⟨a, Multiplicative.ofAdd (2 : ZMod 4)⟩ : S) *
            (⟨1, Multiplicative.ofAdd (2 : ZMod 4)⟩ : S) =
            ⟨a, Multiplicative.ofAdd 0⟩ := by
          ext
          · simp
          · change Multiplicative.ofAdd (2 : ZMod 4) * Multiplicative.ofAdd (2 : ZMod 4) =
              Multiplicative.ofAdd 0
            rw [← ofAdd_add]; decide
        have hmem := mul_mem ha2 h12
        rw [hprod] at hmem
        change u = Multiplicative.ofAdd 0 at h0
        simpa [h0] using hmem
      · exact Subgroup.subset_closure ((hinv_iff _).mpr (Or.inr h2))
  rw [hcl]
  let e : K ≃ A × Bool :=
    { toFun := fun ⟨⟨a, u⟩, _⟩ ↦ (Multiplicative.toAdd a, decide (u = Multiplicative.ofAdd 2))
      invFun := fun ⟨a₀, b⟩ ↦ ⟨⟨Multiplicative.ofAdd a₀,
        if b then Multiplicative.ofAdd 2 else Multiplicative.ofAdd 0⟩,
        by cases b <;> simp [K]⟩
      left_inv := by
        rintro ⟨⟨a, u⟩, hu⟩
        rcases hu with h0 | h2
        · change u = Multiplicative.ofAdd 0 at h0; subst h0
          have hne : decide (Multiplicative.ofAdd (0 : ZMod 4) = Multiplicative.ofAdd 2) =
              false := by decide
          ext
          · rfl
          · dsimp only
            rw [hne]
            rfl
        · change u = Multiplicative.ofAdd 2 at h2; subst h2
          ext
          · rfl
          · dsimp only
            rw [decide_eq_true rfl]
            rfl
      right_inv := by
        rintro ⟨a₀, b⟩
        cases b
        · have hne : Multiplicative.ofAdd (0 : ZMod 4) ≠ Multiplicative.ofAdd 2 := by decide
          dsimp only
          rw [toAdd_ofAdd]
          change (a₀, decide (Multiplicative.ofAdd (0 : ZMod 4) = Multiplicative.ofAdd 2)) =
            (a₀, false)
          rw [decide_eq_false hne]
        · dsimp only
          rw [toAdd_ofAdd]
          change (a₀, decide (Multiplicative.ofAdd (2 : ZMod 4) = Multiplicative.ofAdd 2)) =
            (a₀, true)
          rw [decide_eq_true rfl] }
  have hbool : Nat.card Bool = 2 := by rw [Nat.card_eq_fintype_card, Fintype.card_bool]
  rw [Nat.card_congr e, Nat.card_prod, hbool, mul_comm]

private lemma card_closure_involutions_mulEquiv {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    Nat.card (Subgroup.closure {g : G | g ^ 2 = 1}) =
      Nat.card (Subgroup.closure {h : H | h ^ 2 = 1}) := by
  have himg : (e : G →* H) '' {g : G | g ^ 2 = 1} = {h : H | h ^ 2 = 1} := by
    ext h
    refine ⟨?_, ?_⟩
    · rintro ⟨g, hg, rfl⟩
      simpa [← map_pow, hg]
    · intro hh
      refine ⟨e.symm h, ?_, e.apply_symm_apply h⟩
      change (e.symm h) ^ 2 = 1
      rw [← map_pow, hh, map_one]
  have hmap : (Subgroup.closure {g : G | g ^ 2 = 1}).map (e : G →* H) =
      Subgroup.closure {h : H | h ^ 2 = 1} := by
    rw [MonoidHom.map_closure, himg]
  rw [← hmap, Nat.card_congr (Subgroup.equivMapOfInjective _ (e : G →* H) e.injective).toEquiv]

namespace IiamsG4

/-- In `IiamsG4 p f`, for an odd prime $p$ with $(f^2 + 1) \bmod p^2 = 0$, the subgroup generated
by all involutions (solutions to $g^2 = 1$) has cardinality $2p^2$. -/
theorem natCard_closure_involutions_eq {p f : ℕ} (hp : p.Prime) (hodd : Odd p)
    (hf : (f ^ 2 + 1) % (p ^ 2) = 0) :
    Nat.card (Subgroup.closure {g : IiamsG4 p f | g ^ 2 = 1}) = 2 * p ^ 2 := by
  rw [card_closure_involutions_mulEquiv (iiamsG4MulEquiv hp hf)]
  have hsq : ∀ a : ZMod (p ^ 2), iiamsG4Aut p f hf (iiamsG4Aut p f hf a) = -a := by
    intro a
    have hz := zmod_sq_eq_neg_one hf
    simp only [iiamsG4Aut_apply]
    calc (f : ZMod (p ^ 2)) * ((f : ZMod (p ^ 2)) * a) = ((f : ZMod (p ^ 2)) ^ 2) * a := by ring
      _ = -a := by rw [hz]; ring
  have hodd_sq : Odd (p ^ 2) := hodd.pow
  have hc := semidirect_even_subgroup_card (iiamsG4Aut p f hf) (iiamsG4Aut_iter_four p f hf) hsq
    fun a ha ↦ (ZMod.add_self_eq_zero_iff_eq_zero hodd_sq).mp ha
  rwa [Nat.card_zmod] at hc

/-- In `IiamsG4 p f`, for an odd prime $p$ with $(f^2 + 1) \bmod p^2 = 0$, the subgroup generated
by all elements of order dividing $2$ has cardinality at least $2p^2$. -/
theorem two_mul_sq_le_natCard_closure_involutions {p f : ℕ} (hp : p.Prime) (hodd : Odd p)
    (hf : (f ^ 2 + 1) % (p ^ 2) = 0) :
    2 * p ^ 2 ≤ Nat.card (Subgroup.closure {g : IiamsG4 p f | g ^ 2 = 1}) :=
  (natCard_closure_involutions_eq hp hodd hf).ge

end IiamsG4

namespace IiamsG13

/-- In `IiamsG13 p`, for an odd prime $p$, the subgroup generated by all elements of order dividing
$2$ has cardinality $2p^2$. -/
theorem natCard_closure_involutions_eq {p : ℕ} (hp : p.Prime) (hodd : Odd p) :
    Nat.card (Subgroup.closure {g : IiamsG13 p | g ^ 2 = 1}) = 2 * p ^ 2 := by
  rw [card_closure_involutions_mulEquiv (iiamsG13MulEquiv hp)]
  have hsq : ∀ v : ZMod p × ZMod p, iiamsG13Aut p (iiamsG13Aut p v) = -v := by
    intro v; ext <;> simp
  have hodd_prod : ∀ v : ZMod p × ZMod p, v + v = 0 → v = 0 := by
    rintro ⟨a, b⟩ h
    have ha : a + a = 0 := congrArg Prod.fst h
    have hb : b + b = 0 := congrArg Prod.snd h
    ext <;> exact (ZMod.add_self_eq_zero_iff_eq_zero hodd).mp ‹_›
  have hc := semidirect_even_subgroup_card (iiamsG13Aut p) (iiamsG13Aut_iter_four p) hsq hodd_prod
  rwa [Nat.card_prod, Nat.card_zmod, ← sq] at hc

/-- In `IiamsG13 p`, for an odd prime $p$, the subgroup generated by all elements of order dividing
$2$ has cardinality at least $2p^2$. -/
theorem two_mul_sq_le_natCard_closure_involutions {p : ℕ} (hp : p.Prime) (hodd : Odd p) :
    2 * p ^ 2 ≤ Nat.card (Subgroup.closure {g : IiamsG13 p | g ^ 2 = 1}) :=
  (natCard_closure_involutions_eq hp hodd).ge

end IiamsG13

namespace IiamsG16

/-- In `IiamsG16 p f`, for an odd prime $p$ with $(f^2 + 1) \bmod p = 0$, the subgroup generated
by all elements of order dividing $2$ has cardinality $2p^2$. -/
theorem natCard_closure_involutions_eq {p f : ℕ} (hp : p.Prime) (hodd : Odd p)
    (hf : (f ^ 2 + 1) % p = 0) :
    Nat.card (Subgroup.closure {g : IiamsG16 p f | g ^ 2 = 1}) = 2 * p ^ 2 := by
  rw [card_closure_involutions_mulEquiv (iiamsG16MulEquiv hp hf)]
  have hsq : ∀ v : ZMod p × ZMod p, iiamsG16Aut p f hf (iiamsG16Aut p f hf v) = -v := by
    intro v
    have hz := zmod_sq_eq_neg_one hf
    ext <;> simp only [iiamsG16Aut_apply]
    · calc (f : ZMod p) * ((f : ZMod p) * v.1) = ((f : ZMod p) ^ 2) * v.1 := by ring
        _ = -v.1 := by rw [hz]; ring
    · calc (f : ZMod p) * ((f : ZMod p) * v.2) = ((f : ZMod p) ^ 2) * v.2 := by ring
        _ = -v.2 := by rw [hz]; ring
  have hodd_prod : ∀ v : ZMod p × ZMod p, v + v = 0 → v = 0 := by
    rintro ⟨a, b⟩ h
    have ha : a + a = 0 := congrArg Prod.fst h
    have hb : b + b = 0 := congrArg Prod.snd h
    ext <;> exact (ZMod.add_self_eq_zero_iff_eq_zero hodd).mp ‹_›
  have hc := semidirect_even_subgroup_card (iiamsG16Aut p f hf) (iiamsG16Aut_iter_four p f hf)
    hsq hodd_prod
  rwa [Nat.card_prod, Nat.card_zmod, ← sq] at hc

/-- In `IiamsG16 p f`, for an odd prime $p$ with $(f^2 + 1) \bmod p = 0$, the subgroup generated
by all elements of order dividing $2$ has cardinality at least $2p^2$. -/
theorem two_mul_sq_le_natCard_closure_involutions {p f : ℕ} (hp : p.Prime) (hodd : Odd p)
    (hf : (f ^ 2 + 1) % p = 0) :
    2 * p ^ 2 ≤ Nat.card (Subgroup.closure {g : IiamsG16 p f | g ^ 2 = 1}) :=
  (natCard_closure_involutions_eq hp hodd hf).ge

end IiamsG16

end StructuralConsequences

end PresentedGroup

