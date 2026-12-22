module

public import PaperLib.NumberTheory.LanglandsTrace.DeligneBound.HopfLieAlgebra
public import PaperLib.NumberTheory.LanglandsTrace.DeligneBound.WeylSemisimple
public import Mathlib.Algebra.Lie.TensorProduct
public import Mathlib.LinearAlgebra.Dual.Basis
public import Mathlib.LinearAlgebra.Dual.Defs

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Algebraic Representations of Affine Algebraic Groups and Semisimplicity Closure

This file develops algebraic representations (`Dwork.AlgGroupRep`) of commutative Hopf algebras
over an algebraically closed field `K` of characteristic zero:
1. Induced group representation (`toGroupHom`), Lie algebra action (`lieAct`), restriction to the
   identity component (`restrictIdComp`), tensor product (`tensor`), and dual (`dual`).
2. Connected invariance equivalence (`Dwork.AlgGroupRep.isGroupInv_iff_lieInv`) between
   `G°`-subrepresentations and `PointDeriv`-submodules.
3. Closure of semisimplicity under tensor products (`Dwork.algGroupRep_tensor_semisimple`) and
   duals (`Dwork.algGroupRep_dual_semisimple`) via Weyl semisimplicity.
-/

@[expose] public section

open scoped TensorProduct

namespace Dwork

section RepresentationsAndSemisimplicity

variable {K H : Type*} [Field K] [CommRing H] [Algebra K H]

/-- An algebraic representation (right `H`-comodule) of `Spec H` on a `K`-vector space `V`. -/
structure AlgGroupRep (hg : AffineGroupAlg K H) (V : Type*) [AddCommGroup V] [Module K V] where
  /-- Right `H`-comodule coaction `V →ₗ[K] V ⊗[K] H`. -/
  coact : V →ₗ[K] V ⊗[K] H
  counit_coact : ∀ v : V,
    TensorProduct.rid K V (LinearMap.lTensor V hg.counit.toLinearMap (coact v)) = v
  coassoc_coact : ∀ v : V,
    LinearMap.lTensor V hg.comul.toLinearMap (coact v) =
      TensorProduct.assoc K V H H (LinearMap.rTensor H coact (coact v))

namespace AlgGroupRep

variable {hg : AffineGroupAlg K H} {V : Type*} [AddCommGroup V] [Module K V]

/-- Induced `K`-linear endomorphism of `V` for a `K`-point `g : AffineGroupPt hg`. -/
noncomputable def actLin (rep : AlgGroupRep hg V) (g : AffineGroupPt hg) : V →ₗ[K] V :=
  (TensorProduct.rid K V).toLinearMap.comp
    ((LinearMap.lTensor V g.toAlgHom.toLinearMap).comp rep.coact)

lemma actLin_one (rep : AlgGroupRep hg V) (v : V) : rep.actLin 1 v = v :=
  rep.counit_coact v

lemma actLin_mul (rep : AlgGroupRep hg V) (g₁ g₂ : AffineGroupPt hg) (v : V) :
    rep.actLin (g₁ * g₂) v = rep.actLin g₁ (rep.actLin g₂ v) := by
  let ev (g : AffineGroupPt hg) : V ⊗[K] H →ₗ[K] V :=
    (TensorProduct.rid K V).toLinearMap.comp (LinearMap.lTensor V g.toAlgHom.toLinearMap)
  have hL : ∀ t : V ⊗[K] H,
      ev (g₁ * g₂) t =
      ev g₁ ((TensorProduct.rid K (V ⊗[K] H)).toLinearMap
        (LinearMap.lTensor (V ⊗[K] H) g₂.toAlgHom.toLinearMap
          ((TensorProduct.assoc K V H H).symm
            (LinearMap.lTensor V hg.comul.toLinearMap t)))) := fun t => by
    induction t using TensorProduct.inductionOn with
    | tmul w h =>
      change (Algebra.TensorProduct.lmul' K (S := K))
          (Algebra.TensorProduct.map g₁.toAlgHom g₂.toAlgHom (hg.comul h)) • w = _
      simp only [LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply]
      generalize hg.comul h = u
      induction u using TensorProduct.inductionOn with
      | tmul h₁ h₂ =>
        simp only [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.lmul'_apply_tmul,
          TensorProduct.assoc_symm_tmul, LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply,
          TensorProduct.rid_tmul, map_smul, ev, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
          mul_smul]
        rw [smul_comm]
      | add x y hx hy =>
        simp only [TensorProduct.tmul_add, map_add, add_smul] at hx hy ⊢
        rw [hx, hy]
    | add x y hx hy => simp only [map_add, hx, hy]
  have hR : ∀ t : V ⊗[K] H,
      rep.actLin g₁ (ev g₂ t) =
      ev g₁ ((TensorProduct.rid K (V ⊗[K] H)).toLinearMap
        (LinearMap.lTensor (V ⊗[K] H) g₂.toAlgHom.toLinearMap
          (LinearMap.rTensor H rep.coact t))) := fun t => by
    induction t using TensorProduct.inductionOn with
    | tmul w h =>
      change rep.actLin g₁ (g₂.toAlgHom h • w) = ev g₁ (g₂.toAlgHom h • rep.coact w)
      rw [map_smul, map_smul]; rfl
    | add x y hx hy => simp only [map_add, hx, hy]
  change ev (g₁ * g₂) (rep.coact v) = rep.actLin g₁ (ev g₂ (rep.coact v))
  rw [hL, hR, rep.coassoc_coact v, LinearEquiv.symm_apply_apply]

/-- Group representation `AffineGroupPt hg →* (V ≃ₗ[K] V)` induced by `rep`. -/
noncomputable def toGroupHom (rep : AlgGroupRep hg V) :
    AffineGroupPt hg →* (V ≃ₗ[K] V) where
  toFun g := LinearEquiv.ofLinearMap (rep.actLin g) (rep.actLin g⁻¹)
    (LinearMap.ext fun v => by
      rw [LinearMap.comp_apply, LinearMap.id_apply, ← rep.actLin_mul, mul_inv_cancel,
        rep.actLin_one])
    (LinearMap.ext fun v => by
      rw [LinearMap.comp_apply, LinearMap.id_apply, ← rep.actLin_mul, inv_mul_cancel,
        rep.actLin_one])
  map_one' := LinearEquiv.ext fun v => rep.actLin_one v
  map_mul' g₁ g₂ := LinearEquiv.ext fun v => rep.actLin_mul g₁ g₂ v

@[simp]
lemma toGroupHom_apply (rep : AlgGroupRep hg V) (g : AffineGroupPt hg) (v : V) :
    rep.toGroupHom g v = rep.actLin g v := rfl

/-- Lie algebra action `PointDeriv hg → (V →ₗ[K] V)` induced by `rep`. -/
noncomputable def lieAct (rep : AlgGroupRep hg V) (δ : PointDeriv hg) : V →ₗ[K] V :=
  (TensorProduct.rid K V).toLinearMap.comp
    ((LinearMap.lTensor V δ.toLinearMap).comp rep.coact)

lemma lieAct_comp (rep : AlgGroupRep hg V) (δ₁ δ₂ : PointDeriv hg) (v : V) :
    rep.lieAct δ₁ (rep.lieAct δ₂ v) =
    (TensorProduct.rid K V)
      (LinearMap.lTensor V (δ₁.toLinearMap.comp δ₂.toDeriv.toLinearMap) (rep.coact v)) := by
  let ev (f : H →ₗ[K] K) : V ⊗[K] H →ₗ[K] V :=
    (TensorProduct.rid K V).toLinearMap.comp (LinearMap.lTensor V f)
  have hL : ∀ t : V ⊗[K] H,
      rep.lieAct δ₁ (ev δ₂.toLinearMap t) =
      ev δ₁.toLinearMap ((TensorProduct.rid K (V ⊗[K] H)).toLinearMap
        (LinearMap.lTensor (V ⊗[K] H) δ₂.toLinearMap
          (LinearMap.rTensor H rep.coact t))) := fun t => by
    induction t using TensorProduct.inductionOn with
    | tmul w h =>
      change rep.lieAct δ₁ (δ₂.toLinearMap h • w) =
        ev δ₁.toLinearMap (δ₂.toLinearMap h • rep.coact w)
      rw [map_smul, map_smul]; rfl
    | add x y hx hy => simp only [map_add, hx, hy]
  have hR : ∀ t : V ⊗[K] H,
      ev (δ₁.toLinearMap.comp δ₂.toDeriv.toLinearMap) t =
      ev δ₁.toLinearMap ((TensorProduct.rid K (V ⊗[K] H)).toLinearMap
        (LinearMap.lTensor (V ⊗[K] H) δ₂.toLinearMap
          ((TensorProduct.assoc K V H H).symm
            (LinearMap.lTensor V hg.comul.toLinearMap t)))) := fun t => by
    induction t using TensorProduct.inductionOn with
    | tmul w h =>
      change δ₁.toLinearMap ((TensorProduct.rid K H)
          (LinearMap.lTensor H δ₂.toLinearMap (hg.comul h))) • w = _
      simp only [LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply]
      generalize hg.comul h = u
      induction u using TensorProduct.inductionOn with
      | tmul h₁ h₂ =>
        simp only [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, TensorProduct.assoc_symm_tmul,
          map_smul, ev, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, smul_eq_mul,
          mul_comm (δ₂.toLinearMap h₂), mul_smul]
        rw [smul_comm]
      | add x y hx hy =>
        simp only [TensorProduct.tmul_add, map_add, add_smul] at hx hy ⊢
        rw [hx, hy]
    | add x y hx hy => simp only [map_add, hx, hy]
  change rep.lieAct δ₁ (ev δ₂.toLinearMap (rep.coact v)) =
    ev (δ₁.toLinearMap.comp δ₂.toDeriv.toLinearMap) (rep.coact v)
  rw [hL, hR, rep.coassoc_coact v, LinearEquiv.symm_apply_apply]

lemma lieAct_bracket (rep : AlgGroupRep hg V) (δ₁ δ₂ : PointDeriv hg) (v : V) :
    rep.lieAct ⁅δ₁, δ₂⁆ v =
      rep.lieAct δ₁ (rep.lieAct δ₂ v) - rep.lieAct δ₂ (rep.lieAct δ₁ v) := by
  change (TensorProduct.rid K V)
    (LinearMap.lTensor V (δ₁.toLinearMap.comp δ₂.toDeriv.toLinearMap -
      δ₂.toLinearMap.comp δ₁.toDeriv.toLinearMap) (rep.coact v)) = _
  rw [LinearMap.lTensor_sub, LinearMap.sub_apply, map_sub, lieAct_comp, lieAct_comp]

/-- Matrix coefficient `c_{α, v} = (α ⊗ id)(coact v) ∈ H` for `α : V →ₗ[K] K`, `v : V`. -/
noncomputable def matCoeff (rep : AlgGroupRep hg V) (α : V →ₗ[K] K) (v : V) : H :=
  TensorProduct.lid K H (LinearMap.rTensor H α (rep.coact v))

lemma counit_matCoeff (rep : AlgGroupRep hg V) (α : V →ₗ[K] K) (v : V) :
    hg.counit (rep.matCoeff α v) = α v := by
  have h1 : ∀ t : V ⊗[K] H,
      hg.counit (TensorProduct.lid K H (LinearMap.rTensor H α t)) =
      α (TensorProduct.rid K V (LinearMap.lTensor V hg.counit.toLinearMap t)) := fun t => by
    induction t using TensorProduct.inductionOn with
    | tmul w h => simp [mul_comm]
    | add x y hx hy => simp only [map_add, hx, hy]
  exact (h1 (rep.coact v)).trans (congrArg α (rep.counit_coact v))

lemma eval_matCoeff (rep : AlgGroupRep hg V) (g : AffineGroupPt hg) (α : V →ₗ[K] K) (v : V) :
    g.toAlgHom (rep.matCoeff α v) = α (rep.actLin g v) := by
  have h1 : ∀ t : V ⊗[K] H,
      g.toAlgHom (TensorProduct.lid K H (LinearMap.rTensor H α t)) =
      α (TensorProduct.rid K V (LinearMap.lTensor V g.toAlgHom.toLinearMap t)) := fun t => by
    induction t using TensorProduct.inductionOn with
    | tmul w h => simp [mul_comm]
    | add x y hx hy => simp only [map_add, hx, hy]
  exact h1 (rep.coact v)

lemma toDeriv_matCoeff (rep : AlgGroupRep hg V) (δ : PointDeriv hg) (α : V →ₗ[K] K) (v : V) :
    δ.toDeriv (rep.matCoeff α v) = rep.matCoeff α (rep.lieAct δ v) := by
  have h1 : ∀ t : V ⊗[K] H,
      hg.comul (TensorProduct.lid K H (LinearMap.rTensor H α t)) =
      (TensorProduct.lid K (H ⊗[K] H))
        (LinearMap.rTensor (H ⊗[K] H) α (LinearMap.lTensor V hg.comul.toLinearMap t)) :=
    fun t => by
      induction t using TensorProduct.inductionOn with
      | tmul w h => simp
      | add x y hx hy => simp only [map_add, hx, hy]
  have h2 : ∀ t : V ⊗[K] H,
      rep.matCoeff α ((TensorProduct.rid K V) (LinearMap.lTensor V δ.toLinearMap t)) =
      (TensorProduct.rid K H)
        (LinearMap.lTensor H δ.toLinearMap
          (TensorProduct.lid K (H ⊗[K] H)
            (LinearMap.rTensor (H ⊗[K] H) α
              (TensorProduct.assoc K V H H (LinearMap.rTensor H rep.coact t))))) := fun t => by
    induction t using TensorProduct.inductionOn with
    | tmul w h =>
      change rep.matCoeff α (δ.toLinearMap h • w) = _
      have h3 : ∀ u : V ⊗[K] H,
          (TensorProduct.rid K H) (LinearMap.lTensor H δ.toLinearMap
            (TensorProduct.lid K (H ⊗[K] H)
              (LinearMap.rTensor (H ⊗[K] H) α (TensorProduct.assoc K V H H (u ⊗ₜ[K] h))))) =
          δ.toLinearMap h • TensorProduct.lid K H (LinearMap.rTensor H α u) := fun u => by
        induction u using TensorProduct.inductionOn with
        | tmul w' h' =>
          simp only [TensorProduct.assoc_tmul, LinearMap.rTensor_tmul, TensorProduct.lid_tmul,
            LinearMap.lTensor_tmul, TensorProduct.rid_tmul, map_smul]
          rw [smul_comm]
        | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, smul_add, hx, hy]
      rw [LinearMap.rTensor_tmul, h3 (rep.coact w)]
      simp only [matCoeff, map_smul]
    | add x y hx hy =>
      change rep.matCoeff α (TensorProduct.rid K V (LinearMap.lTensor V δ.toLinearMap (x + y))) = _
      have hmc : ∀ u₁ u₂ : V, rep.matCoeff α (u₁ + u₂) = rep.matCoeff α u₁ + rep.matCoeff α u₂ :=
        fun u₁ u₂ => by simp only [matCoeff, map_add]
      rw [map_add, map_add, hmc, map_add, map_add, map_add, map_add, map_add, map_add, hx, hy]
  change (TensorProduct.rid K H)
    (LinearMap.lTensor H δ.toLinearMap
      (hg.comul ((TensorProduct.lid K H) (LinearMap.rTensor H α (rep.coact v))))) = _
  rw [h1 (rep.coact v), rep.coassoc_coact v]
  exact (h2 (rep.coact v)).symm

/-- Restriction of an algebraic representation of `Spec H` to the identity component `Spec H°`. -/
noncomputable def restrictIdComp [IsAlgClosed K] [Algebra.FiniteType K H]
    (rep : AlgGroupRep hg V) : AlgGroupRep hg.idCompHopf V where
  coact := (LinearMap.lTensor V (Ideal.Quotient.mkₐ K hg.idCompIdeal).toLinearMap).comp rep.coact
  counit_coact v := by
    have h1 : ∀ t : V ⊗[K] H,
        TensorProduct.rid K V
          (LinearMap.lTensor V hg.idCompHopf.counit.toLinearMap
            (LinearMap.lTensor V (Ideal.Quotient.mkₐ K hg.idCompIdeal).toLinearMap t)) =
        TensorProduct.rid K V (LinearMap.lTensor V hg.counit.toLinearMap t) := fun t => by
      induction t using TensorProduct.inductionOn with
      | tmul w h => rfl
      | add x y hx hy => simp only [map_add, hx, hy]
    exact (h1 (rep.coact v)).trans (rep.counit_coact v)
  coassoc_coact v := by
    let π := Ideal.Quotient.mkₐ K hg.idCompIdeal
    have hL : ∀ t : V ⊗[K] H,
        LinearMap.lTensor V hg.idCompHopf.comul.toLinearMap
          (LinearMap.lTensor V π.toLinearMap t) =
        LinearMap.lTensor V (Algebra.TensorProduct.map π π).toLinearMap
          (LinearMap.lTensor V hg.comul.toLinearMap t) := fun t => by
      induction t using TensorProduct.inductionOn with
      | tmul w h => rfl
      | add x y hx hy => simp only [map_add, hx, hy]
    have hR : ∀ t : V ⊗[K] H,
        TensorProduct.assoc K V hg.IdCompRing hg.IdCompRing
          (LinearMap.rTensor hg.IdCompRing
            ((LinearMap.lTensor V π.toLinearMap).comp rep.coact)
            (LinearMap.lTensor V π.toLinearMap t)) =
        LinearMap.lTensor V (Algebra.TensorProduct.map π π).toLinearMap
          (TensorProduct.assoc K V H H (LinearMap.rTensor H rep.coact t)) := fun t => by
      induction t using TensorProduct.inductionOn with
      | tmul w h =>
        simp only [LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, LinearMap.comp_apply]
        generalize rep.coact w = u
        induction u using TensorProduct.inductionOn with
        | tmul w' h' => rfl
        | add x y hx hy => simp only [map_add, TensorProduct.add_tmul, hx, hy]
      | add x y hx hy => simp only [map_add, hx, hy]
    exact (hL (rep.coact v)).trans (by rw [rep.coassoc_coact v, ← hR (rep.coact v)]; rfl)

lemma restrictIdComp_toGroupHom [IsAlgClosed K] [Algebra.FiniteType K H]
    (rep : AlgGroupRep hg V) (g : AffineGroupPt hg.idCompHopf) (v : V) :
    rep.restrictIdComp.toGroupHom g v = rep.toGroupHom (hg.idCompPtEquiv g).val v := by
  have h1 : ∀ t : V ⊗[K] H,
      TensorProduct.rid K V
        (LinearMap.lTensor V g.toAlgHom.toLinearMap
          (LinearMap.lTensor V (Ideal.Quotient.mkₐ K hg.idCompIdeal).toLinearMap t)) =
      TensorProduct.rid K V
        (LinearMap.lTensor V (hg.idCompPtEquiv g).val.toAlgHom.toLinearMap t) := fun t => by
    induction t using TensorProduct.inductionOn with
    | tmul w h => rfl
    | add x y hx hy => simp only [map_add, hx, hy]
  exact h1 (rep.coact v)

/-- Bilinear merge `(V₁ ⊗ A) ⊗ (V₂ ⊗ A) →ₗ[K] (V₁ ⊗ V₂) ⊗ A` multiplying the `A`-factors. -/
noncomputable def tensorMerge {A V₁ V₂ : Type*} [CommRing A] [Algebra K A]
    [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂] :
    (V₁ ⊗[K] A) ⊗[K] (V₂ ⊗[K] A) →ₗ[K] (V₁ ⊗[K] V₂) ⊗[K] A :=
  TensorProduct.lift
    (LinearMap.mk₂ K (fun (t₁ : V₁ ⊗[K] A) (t₂ : V₂ ⊗[K] A) =>
      TensorProduct.lift
        (LinearMap.mk₂ K (fun (v₁ : V₁) (a₁ : A) =>
          TensorProduct.lift
            (LinearMap.mk₂ K (fun (v₂ : V₂) (a₂ : A) => (v₁ ⊗ₜ[K] v₂) ⊗ₜ[K] (a₁ * a₂))
              (fun _ _ _ => by rw [TensorProduct.tmul_add, TensorProduct.add_tmul])
              (fun _ _ _ => by rw [TensorProduct.tmul_smul, ← TensorProduct.smul_tmul'])
              (fun _ _ _ => by rw [mul_add, TensorProduct.tmul_add])
              (fun _ _ _ => by rw [mul_smul_comm, TensorProduct.tmul_smul])) t₂)
          (fun _ _ _ => by
            induction t₂ using TensorProduct.inductionOn with
            | tmul v₂ a₂ => simp [TensorProduct.add_tmul]
            | add x y hx hy => simp only [map_add, hx, hy]; abel)
          (fun _ _ _ => by
            induction t₂ using TensorProduct.inductionOn with
            | tmul v₂ a₂ =>
              simp only [TensorProduct.lift.tmul, LinearMap.mk₂_apply]
              rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul']
            | add x y hx hy => simp only [map_add, smul_add, hx, hy])
          (fun _ _ _ => by
            induction t₂ using TensorProduct.inductionOn with
            | tmul v₂ a₂ => simp [add_mul, TensorProduct.tmul_add]
            | add x y hx hy => simp only [map_add, hx, hy]; abel)
          (fun _ _ _ => by
            induction t₂ using TensorProduct.inductionOn with
            | tmul v₂ a₂ =>
              simp only [TensorProduct.lift.tmul, LinearMap.mk₂_apply, smul_mul_assoc,
                TensorProduct.tmul_smul]
            | add x y hx hy => simp only [map_add, smul_add, hx, hy])) t₁)
      (fun _ _ _ => by simp only [map_add])
      (fun _ _ _ => by simp only [map_smul])
      (fun t₁ _ _ => by
        induction t₁ using TensorProduct.inductionOn with
        | tmul v₁ a₁ => simp only [TensorProduct.lift.tmul, LinearMap.mk₂_apply, map_add]
        | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]; abel)
      (fun _ t₁ _ => by
        induction t₁ using TensorProduct.inductionOn with
        | tmul v₁ a₁ => simp only [TensorProduct.lift.tmul, LinearMap.mk₂_apply, map_smul]
        | add a b ha hb => rw [map_add, map_add, smul_add, ha, hb]))

/-- Tensor product of two algebraic representations of `Spec H`. -/
noncomputable def tensor {V₁ V₂ : Type*} [AddCommGroup V₁] [Module K V₁]
    [AddCommGroup V₂] [Module K V₂]
    (rep₁ : AlgGroupRep hg V₁) (rep₂ : AlgGroupRep hg V₂) :
    AlgGroupRep hg (V₁ ⊗[K] V₂) where
  coact := (tensorMerge (K := K) (A := H)).comp (TensorProduct.map rep₁.coact rep₂.coact)
  counit_coact t := by
    induction t using TensorProduct.inductionOn with
    | tmul v₁ v₂ =>
      have h1 : ∀ (u₁ : V₁ ⊗[K] H) (u₂ : V₂ ⊗[K] H),
          TensorProduct.rid K (V₁ ⊗[K] V₂)
            (LinearMap.lTensor (V₁ ⊗[K] V₂) hg.counit.toLinearMap
              (tensorMerge (K := K) (A := H) (u₁ ⊗ₜ[K] u₂))) =
          (TensorProduct.rid K V₁ (LinearMap.lTensor V₁ hg.counit.toLinearMap u₁)) ⊗ₜ[K]
            (TensorProduct.rid K V₂ (LinearMap.lTensor V₂ hg.counit.toLinearMap u₂)) :=
        fun u₁ u₂ => by
          induction u₁ using TensorProduct.inductionOn with
          | tmul w₁ h₁ =>
            induction u₂ using TensorProduct.inductionOn with
            | tmul w₂ h₂ =>
              change hg.counit (h₁ * h₂) • (w₁ ⊗ₜ[K] w₂) =
                (hg.counit h₁ • w₁) ⊗ₜ[K] (hg.counit h₂ • w₂)
              rw [map_mul, mul_smul, TensorProduct.smul_tmul', TensorProduct.tmul_smul,
                TensorProduct.smul_tmul', smul_comm, TensorProduct.smul_tmul']
            | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
          | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]
      exact (h1 (rep₁.coact v₁) (rep₂.coact v₂)).trans
        (by rw [rep₁.counit_coact, rep₂.counit_coact])
    | add x y hx hy => simp only [map_add, hx, hy]
  coassoc_coact t := by
    induction t using TensorProduct.inductionOn with
    | tmul v₁ v₂ =>
      have hL : ∀ (u₁ : V₁ ⊗[K] H) (u₂ : V₂ ⊗[K] H),
          LinearMap.lTensor (V₁ ⊗[K] V₂) hg.comul.toLinearMap
            (tensorMerge (K := K) (A := H) (u₁ ⊗ₜ[K] u₂)) =
          tensorMerge (K := K) (A := H ⊗[K] H)
            ((LinearMap.lTensor V₁ hg.comul.toLinearMap u₁) ⊗ₜ[K]
              (LinearMap.lTensor V₂ hg.comul.toLinearMap u₂)) := fun u₁ u₂ => by
        induction u₁ using TensorProduct.inductionOn with
        | tmul w₁ h₁ =>
          induction u₂ using TensorProduct.inductionOn with
          | tmul w₂ h₂ =>
            change (w₁ ⊗ₜ[K] w₂) ⊗ₜ[K] hg.comul (h₁ * h₂) =
              (w₁ ⊗ₜ[K] w₂) ⊗ₜ[K] (hg.comul h₁ * hg.comul h₂)
            rw [map_mul]
          | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
        | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]
      have hR : ∀ (u₁ : V₁ ⊗[K] H) (u₂ : V₂ ⊗[K] H),
          TensorProduct.assoc K (V₁ ⊗[K] V₂) H H
            (LinearMap.rTensor H ((tensorMerge (K := K) (A := H)).comp
              (TensorProduct.map rep₁.coact rep₂.coact))
              (tensorMerge (K := K) (A := H) (u₁ ⊗ₜ[K] u₂))) =
          tensorMerge (K := K) (A := H ⊗[K] H)
            ((TensorProduct.assoc K V₁ H H (LinearMap.rTensor H rep₁.coact u₁)) ⊗ₜ[K]
              (TensorProduct.assoc K V₂ H H (LinearMap.rTensor H rep₂.coact u₂))) :=
        fun u₁ u₂ => by
          induction u₁ using TensorProduct.inductionOn with
          | tmul w₁ h₁ =>
            induction u₂ using TensorProduct.inductionOn with
            | tmul w₂ h₂ =>
              change TensorProduct.assoc K (V₁ ⊗[K] V₂) H H
                  (tensorMerge (K := K) (A := H)
                    (rep₁.coact w₁ ⊗ₜ[K] rep₂.coact w₂) ⊗ₜ[K] (h₁ * h₂)) =
                tensorMerge (K := K) (A := H ⊗[K] H)
                  (TensorProduct.assoc K V₁ H H (rep₁.coact w₁ ⊗ₜ[K] h₁) ⊗ₜ[K]
                    TensorProduct.assoc K V₂ H H (rep₂.coact w₂ ⊗ₜ[K] h₂))
              generalize rep₁.coact w₁ = p₁
              generalize rep₂.coact w₂ = p₂
              induction p₁ using TensorProduct.inductionOn with
              | tmul a₁ k₁ =>
                induction p₂ using TensorProduct.inductionOn with
                | tmul a₂ k₂ =>
                  change (a₁ ⊗ₜ[K] a₂) ⊗ₜ[K] ((k₁ * k₂) ⊗ₜ[K] (h₁ * h₂)) =
                    (a₁ ⊗ₜ[K] a₂) ⊗ₜ[K] ((k₁ ⊗ₜ[K] h₁) * (k₂ ⊗ₜ[K] h₂))
                  rw [Algebra.TensorProduct.tmul_mul_tmul]
                | add x y hx hy =>
                  simp only [TensorProduct.tmul_add, TensorProduct.add_tmul, map_add, hx, hy]
              | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]
            | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
          | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]
      change LinearMap.lTensor (V₁ ⊗[K] V₂) hg.comul.toLinearMap
          (tensorMerge (K := K) (A := H) (rep₁.coact v₁ ⊗ₜ[K] rep₂.coact v₂)) =
        TensorProduct.assoc K (V₁ ⊗[K] V₂) H H
          (LinearMap.rTensor H ((tensorMerge (K := K) (A := H)).comp
            (TensorProduct.map rep₁.coact rep₂.coact))
            (tensorMerge (K := K) (A := H) (rep₁.coact v₁ ⊗ₜ[K] rep₂.coact v₂)))
      rw [hL, hR, rep₁.coassoc_coact v₁, rep₂.coassoc_coact v₂]
    | add x y hx hy => simp only [map_add, hx, hy]

lemma tensor_actLin {V₁ V₂ : Type*} [AddCommGroup V₁] [Module K V₁]
    [AddCommGroup V₂] [Module K V₂]
    (rep₁ : AlgGroupRep hg V₁) (rep₂ : AlgGroupRep hg V₂)
    (g : AffineGroupPt hg) (v₁ : V₁) (v₂ : V₂) :
    (rep₁.tensor rep₂).actLin g (v₁ ⊗ₜ[K] v₂) = rep₁.actLin g v₁ ⊗ₜ[K] rep₂.actLin g v₂ := by
  have h1 : ∀ (u₁ : V₁ ⊗[K] H) (u₂ : V₂ ⊗[K] H),
      TensorProduct.rid K (V₁ ⊗[K] V₂)
        (LinearMap.lTensor (V₁ ⊗[K] V₂) g.toAlgHom.toLinearMap
          (tensorMerge (K := K) (A := H) (u₁ ⊗ₜ[K] u₂))) =
      (TensorProduct.rid K V₁ (LinearMap.lTensor V₁ g.toAlgHom.toLinearMap u₁)) ⊗ₜ[K]
        (TensorProduct.rid K V₂ (LinearMap.lTensor V₂ g.toAlgHom.toLinearMap u₂)) :=
    fun u₁ u₂ => by
      induction u₁ using TensorProduct.inductionOn with
      | tmul w₁ h₁ =>
        induction u₂ using TensorProduct.inductionOn with
        | tmul w₂ h₂ =>
          change g.toAlgHom (h₁ * h₂) • (w₁ ⊗ₜ[K] w₂) =
            (g.toAlgHom h₁ • w₁) ⊗ₜ[K] (g.toAlgHom h₂ • w₂)
          rw [map_mul, mul_smul, TensorProduct.smul_tmul', TensorProduct.tmul_smul,
            TensorProduct.smul_tmul', smul_comm, TensorProduct.smul_tmul']
        | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
      | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]
  change TensorProduct.rid K (V₁ ⊗[K] V₂)
    (LinearMap.lTensor (V₁ ⊗[K] V₂) g.toAlgHom.toLinearMap
      (tensorMerge (K := K) (A := H) (rep₁.coact v₁ ⊗ₜ[K] rep₂.coact v₂))) = _
  exact h1 (rep₁.coact v₁) (rep₂.coact v₂)

lemma tensor_lieAct {V₁ V₂ : Type*} [AddCommGroup V₁] [Module K V₁]
    [AddCommGroup V₂] [Module K V₂]
    (rep₁ : AlgGroupRep hg V₁) (rep₂ : AlgGroupRep hg V₂)
    (δ : PointDeriv hg) (v₁ : V₁) (v₂ : V₂) :
    (rep₁.tensor rep₂).lieAct δ (v₁ ⊗ₜ[K] v₂) =
      rep₁.lieAct δ v₁ ⊗ₜ[K] v₂ + v₁ ⊗ₜ[K] rep₂.lieAct δ v₂ := by
  have h1 : ∀ (u₁ : V₁ ⊗[K] H) (u₂ : V₂ ⊗[K] H),
      TensorProduct.rid K (V₁ ⊗[K] V₂)
        (LinearMap.lTensor (V₁ ⊗[K] V₂) δ.toLinearMap
          (tensorMerge (K := K) (A := H) (u₁ ⊗ₜ[K] u₂))) =
      (TensorProduct.rid K V₁ (LinearMap.lTensor V₁ δ.toLinearMap u₁)) ⊗ₜ[K]
        (TensorProduct.rid K V₂ (LinearMap.lTensor V₂ hg.counit.toLinearMap u₂)) +
      (TensorProduct.rid K V₁ (LinearMap.lTensor V₁ hg.counit.toLinearMap u₁)) ⊗ₜ[K]
        (TensorProduct.rid K V₂ (LinearMap.lTensor V₂ δ.toLinearMap u₂)) := fun u₁ u₂ => by
    induction u₁ using TensorProduct.inductionOn with
    | tmul w₁ h₁ =>
      induction u₂ using TensorProduct.inductionOn with
      | tmul w₂ h₂ =>
        change δ.toLinearMap (h₁ * h₂) • (w₁ ⊗ₜ[K] w₂) =
          (δ.toLinearMap h₁ • w₁) ⊗ₜ[K] (hg.counit h₂ • w₂) +
          (hg.counit h₁ • w₁) ⊗ₜ[K] (δ.toLinearMap h₂ • w₂)
        rw [δ.leibniz', add_smul, mul_smul, mul_smul, TensorProduct.smul_tmul',
          TensorProduct.tmul_smul, TensorProduct.smul_tmul', TensorProduct.smul_tmul',
          TensorProduct.tmul_smul, TensorProduct.smul_tmul', add_comm]
        congr 1 <;> rw [smul_comm, TensorProduct.smul_tmul']
      | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]; abel
    | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]; abel
  change TensorProduct.rid K (V₁ ⊗[K] V₂)
    (LinearMap.lTensor (V₁ ⊗[K] V₂) δ.toLinearMap
      (tensorMerge (K := K) (A := H) (rep₁.coact v₁ ⊗ₜ[K] rep₂.coact v₂))) = _
  rw [h1, rep₁.counit_coact, rep₂.counit_coact]; rfl

/-- Dual algebraic representation on `Module.Dual K V` for finite-dimensional `V`. -/
noncomputable def dual [Module.Finite K V] (rep : AlgGroupRep hg V) :
    AlgGroupRep hg (Module.Dual K V) := by
  classical
  let b := Module.Basis.ofVectorSpace K V
  have : Finite (Module.Basis.ofVectorSpaceIndex K V) := Module.Finite.finite_basis b
  let : Fintype (Module.Basis.ofVectorSpaceIndex K V) := Fintype.ofFinite _
  let ι := Module.Basis.ofVectorSpaceIndex K V
  let c : ι → ι → H := fun i j => rep.matCoeff (b.coord i) (b j)
  have hcoact_eq : ∀ u : V ⊗[K] H,
      u = ∑ i : ι, b i ⊗ₜ[K] (TensorProduct.lid K H (LinearMap.rTensor H (b.coord i) u)) :=
    fun u => by
      induction u using TensorProduct.inductionOn with
      | tmul w h =>
        conv_lhs => rw [← b.sum_repr w, TensorProduct.sum_tmul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, Module.Basis.coord_apply,
          TensorProduct.smul_tmul]
      | add x y hx hy =>
        conv_lhs => rw [hx, hy]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by rw [map_add, map_add, TensorProduct.tmul_add]
  have hcoact_b : ∀ j : ι, rep.coact (b j) = ∑ i : ι, b i ⊗ₜ[K] c i j :=
    fun j => hcoact_eq (rep.coact (b j))
  have hΔc : ∀ i j : ι, hg.comul (c i j) = ∑ k : ι, c i k ⊗ₜ[K] c k j := fun i j => by
    have h1 := congrArg (fun z : V ⊗[K] (H ⊗[K] H) =>
        TensorProduct.lid K (H ⊗[K] H) (LinearMap.rTensor (H ⊗[K] H) (b.coord i) z))
      (rep.coassoc_coact (b j))
    have hL : TensorProduct.lid K (H ⊗[K] H)
        (LinearMap.rTensor (H ⊗[K] H) (b.coord i)
          (LinearMap.lTensor V hg.comul.toLinearMap (rep.coact (b j)))) = hg.comul (c i j) := by
      rw [hcoact_b j, map_sum, map_sum, map_sum]
      have ht : ∀ r : ι, TensorProduct.lid K (H ⊗[K] H)
          (LinearMap.rTensor (H ⊗[K] H) (b.coord i)
            (LinearMap.lTensor V hg.comul.toLinearMap (b r ⊗ₜ[K] c r j))) =
          if i = r then hg.comul (c r j) else 0 := fun r => by
        simp only [LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply, LinearMap.rTensor_tmul,
          TensorProduct.lid_tmul, Module.Basis.coord_apply, b.repr_self, Finsupp.single_apply]
        split_ifs <;> simp
      rw [Finset.sum_congr rfl fun r _ => ht r, Finset.sum_eq_single i
        (fun r _ hri => by simp [hri.symm]) (fun h => absurd (Finset.mem_univ i) h)]
      simp
    have hR : TensorProduct.lid K (H ⊗[K] H)
        (LinearMap.rTensor (H ⊗[K] H) (b.coord i)
          (TensorProduct.assoc K V H H (LinearMap.rTensor H rep.coact (rep.coact (b j))))) =
        ∑ k : ι, c i k ⊗ₜ[K] c k j := by
      rw [hcoact_b j, map_sum, map_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [LinearMap.rTensor_tmul, hcoact_b k, TensorProduct.sum_tmul, map_sum, map_sum, map_sum]
      have ht : ∀ r : ι, TensorProduct.lid K (H ⊗[K] H)
          (LinearMap.rTensor (H ⊗[K] H) (b.coord i)
            (TensorProduct.assoc K V H H ((b r ⊗ₜ[K] c r k) ⊗ₜ[K] c k j))) =
          if i = r then c r k ⊗ₜ[K] c k j else 0 := fun r => by
        simp only [TensorProduct.assoc_tmul, LinearMap.rTensor_tmul, TensorProduct.lid_tmul,
          Module.Basis.coord_apply, b.repr_self, Finsupp.single_apply]
        split_ifs <;> simp
      rw [Finset.sum_congr rfl fun r _ => ht r, Finset.sum_eq_single i
        (fun r _ hri => by simp [hri.symm]) (fun h => absurd (Finset.mem_univ i) h)]
      simp
    rw [← hL, h1, hR]
  let coactD : Module.Dual K V →ₗ[K] Module.Dual K V ⊗[K] H :=
    { toFun := fun φ => ∑ j : ι, b.dualBasis j ⊗ₜ[K] (∑ i : ι, φ (b i) • hg.antipode (c i j))
      map_add' := fun φ₁ φ₂ => by
        simp only [LinearMap.add_apply, add_smul, Finset.sum_add_distrib, TensorProduct.tmul_add]
      map_smul' := fun r φ => by
        simp only [LinearMap.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.smul_sum, TensorProduct.tmul_smul] }
  refine ⟨coactD, fun φ => ?_, fun φ => ?_⟩
  · apply b.ext; intro j
    have hlid : TensorProduct.rid K (Module.Dual K V)
        (LinearMap.lTensor (Module.Dual K V) hg.counit.toLinearMap (coactD φ)) =
        ∑ r : ι, hg.counit (∑ i : ι, φ (b i) • hg.antipode (c i r)) • b.dualBasis r := by
      simp only [coactD, LinearMap.coe_mk, AddHom.coe_mk, map_sum, LinearMap.lTensor_tmul,
        AlgHom.toLinearMap_apply, TensorProduct.rid_tmul]
    rw [hlid, LinearMap.sum_apply]
    have ht : ∀ r : ι,
        ((hg.counit (∑ i : ι, φ (b i) • hg.antipode (c i r))) • b.dualBasis r) (b j) =
        if j = r then ∑ i : ι, φ (b i) * hg.counit (c i r) else 0 := fun r => by
      rw [LinearMap.smul_apply, Module.Basis.dualBasis_apply_self, smul_eq_mul]
      split_ifs with h
      · simp [map_sum, map_smul, hg.counit_antipode]
      · simp
    rw [Finset.sum_congr rfl fun r _ => ht r, Finset.sum_eq_single j
      (fun r _ hrj => by simp [hrj.symm]) (fun h => absurd (Finset.mem_univ j) h)]
    simp only [↓reduceIte]
    have hεc : ∀ i : ι, hg.counit (c i j) = if i = j then 1 else 0 := fun i => by
      rw [rep.counit_matCoeff, Module.Basis.coord_apply, b.repr_self, Finsupp.single_apply]
    simp_rw [hεc]
    rw [Finset.sum_eq_single j (fun i _ hij => by simp [hij])
      (fun h => absurd (Finset.mem_univ j) h)]
    simp
  · change (LinearMap.lTensor (Module.Dual K V) hg.comul.toLinearMap) (coactD φ) =
      TensorProduct.assoc K (Module.Dual K V) H H
        ((LinearMap.rTensor H coactD) (coactD φ))
    have hLHS : (LinearMap.lTensor (Module.Dual K V) hg.comul.toLinearMap) (coactD φ) =
        ∑ j : ι, ∑ i : ι, ∑ k : ι, φ (b i) •
          (b.dualBasis j ⊗ₜ[K] (hg.antipode (c k j) ⊗ₜ[K] hg.antipode (c i k))) := by
      dsimp only [coactD, LinearMap.coe_mk, AddHom.coe_mk]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply, map_sum, TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, hg.comul_antipode, hΔc i j, map_sum, map_sum, Finset.smul_sum,
        TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [TensorProduct.tmul_smul]; rfl
    have hRHS : TensorProduct.assoc K (Module.Dual K V) H H
        ((LinearMap.rTensor H coactD) (coactD φ)) =
        ∑ k : ι, ∑ j : ι, ∑ i : ι, φ (b i) •
          (b.dualBasis j ⊗ₜ[K] (hg.antipode (c k j) ⊗ₜ[K] hg.antipode (c i k))) := by
      conv_lhs => arg 2; arg 2; dsimp only [coactD, LinearMap.coe_mk, AddHom.coe_mk]
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [LinearMap.rTensor_tmul]
      dsimp only [coactD, LinearMap.coe_mk, AddHom.coe_mk]
      rw [TensorProduct.sum_tmul, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hkr : ∑ r : ι, b.dualBasis k (b r) • hg.antipode (c r j) = hg.antipode (c k j) := by
        have ht : ∀ r : ι, b.dualBasis k (b r) • hg.antipode (c r j) =
            if r = k then hg.antipode (c r j) else 0 := fun r => by
          rw [Module.Basis.dualBasis_apply_self]; split_ifs <;> simp
        rw [Finset.sum_congr rfl fun r _ => ht r, Finset.sum_eq_single k
          (fun r _ hrk => by simp [hrk]) (fun h => absurd (Finset.mem_univ k) h)]
        simp
      rw [hkr, TensorProduct.tmul_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [TensorProduct.tmul_smul, map_smul, TensorProduct.assoc_tmul]
    rw [hLHS, hRHS]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_comm

lemma dual_actLin [Module.Finite K V] (rep : AlgGroupRep hg V) (g : AffineGroupPt hg)
    (φ : Module.Dual K V) (v : V) :
    rep.dual.actLin g φ v = φ (rep.actLin g⁻¹ v) := by
  classical
  let b := Module.Basis.ofVectorSpace K V
  have : Finite (Module.Basis.ofVectorSpaceIndex K V) := Module.Finite.finite_basis b
  let : Fintype (Module.Basis.ofVectorSpaceIndex K V) := Fintype.ofFinite _
  let ι := Module.Basis.ofVectorSpaceIndex K V
  suffices hbasis : ∀ j : ι, rep.dual.actLin g φ (b j) = φ (rep.actLin g⁻¹ (b j)) by
    conv_lhs => rw [← b.sum_repr v, map_sum]
    conv_rhs => rw [← b.sum_repr v, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => by rw [map_smul, map_smul, map_smul, hbasis j]
  intro j
  have hact : rep.dual.actLin g φ = ∑ r : ι, g.toAlgHom
      (∑ i : ι, φ (b i) • hg.antipode (rep.matCoeff (b.coord i) (b r))) • b.dualBasis r := by
    have hco : rep.dual.coact φ = ∑ r : ι, b.dualBasis r ⊗ₜ[K]
        (∑ i : ι, φ (b i) • hg.antipode (rep.matCoeff (b.coord i) (b r))) := rfl
    change TensorProduct.rid K (Module.Dual K V)
      (LinearMap.lTensor (Module.Dual K V) g.toAlgHom.toLinearMap (rep.dual.coact φ)) = _
    rw [hco, map_sum, map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply, TensorProduct.rid_tmul]
  rw [hact, LinearMap.sum_apply]
  have ht : ∀ r : ι, (g.toAlgHom
      (∑ i : ι, φ (b i) • hg.antipode (rep.matCoeff (b.coord i) (b r))) •
      b.dualBasis r) (b j) =
      if j = r then ∑ i : ι, φ (b i) * g⁻¹.toAlgHom (rep.matCoeff (b.coord i) (b r)) else 0 :=
    fun r => by
      rw [LinearMap.smul_apply, Module.Basis.dualBasis_apply_self, smul_eq_mul]
      split_ifs with h
      · simp [map_sum, map_smul]
      · simp
  rw [Finset.sum_congr rfl fun r _ => ht r, Finset.sum_eq_single j
    (fun r _ hrj => by simp [hrj.symm]) (fun h => absurd (Finset.mem_univ j) h)]
  simp only [↓reduceIte]
  conv_rhs => rw [← b.sum_repr (rep.actLin g⁻¹ (b j)), map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [rep.eval_matCoeff, Module.Basis.coord_apply, map_smul, smul_eq_mul, mul_comm]

lemma dual_lieAct [Module.Finite K V] (rep : AlgGroupRep hg V) (δ : PointDeriv hg)
    (φ : Module.Dual K V) (v : V) :
    rep.dual.lieAct δ φ v = - φ (rep.lieAct δ v) := by
  classical
  let b := Module.Basis.ofVectorSpace K V
  have : Finite (Module.Basis.ofVectorSpaceIndex K V) := Module.Finite.finite_basis b
  let : Fintype (Module.Basis.ofVectorSpaceIndex K V) := Fintype.ofFinite _
  let ι := Module.Basis.ofVectorSpaceIndex K V
  suffices hbasis : ∀ j : ι, rep.dual.lieAct δ φ (b j) = - φ (rep.lieAct δ (b j)) by
    conv_lhs => rw [← b.sum_repr v, map_sum]
    conv_rhs => rw [← b.sum_repr v, map_sum, map_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => by
      rw [map_smul, map_smul, map_smul, ← smul_neg, hbasis j]
  intro j
  have hact : rep.dual.lieAct δ φ = ∑ r : ι, δ.toLinearMap
      (∑ i : ι, φ (b i) • hg.antipode (rep.matCoeff (b.coord i) (b r))) • b.dualBasis r := by
    have hco : rep.dual.coact φ = ∑ r : ι, b.dualBasis r ⊗ₜ[K]
        (∑ i : ι, φ (b i) • hg.antipode (rep.matCoeff (b.coord i) (b r))) := rfl
    change TensorProduct.rid K (Module.Dual K V)
      (LinearMap.lTensor (Module.Dual K V) δ.toLinearMap (rep.dual.coact φ)) = _
    rw [hco, map_sum, map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [LinearMap.lTensor_tmul, TensorProduct.rid_tmul]
  rw [hact, LinearMap.sum_apply]
  have ht : ∀ r : ι, (δ.toLinearMap
      (∑ i : ι, φ (b i) • hg.antipode (rep.matCoeff (b.coord i) (b r))) •
      b.dualBasis r) (b j) =
      if j = r then
        - ∑ i : ι, φ (b i) * δ.toLinearMap (rep.matCoeff (b.coord i) (b r)) else 0 :=
    fun r => by
      rw [LinearMap.smul_apply, Module.Basis.dualBasis_apply_self, smul_eq_mul]
      split_ifs with h
      · simp only [mul_one, map_sum, map_smul, smul_eq_mul, δ.toLinearMap_antipode, mul_neg,
          Finset.sum_neg_distrib]
      · simp
  rw [Finset.sum_congr rfl fun r _ => ht r, Finset.sum_eq_single j
    (fun r _ hrj => by simp [hrj.symm]) (fun h => absurd (Finset.mem_univ j) h)]
  simp only [↓reduceIte]
  congr 1
  conv_rhs => rw [← b.sum_repr (rep.lieAct δ (b j)), map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hcoord : δ.toLinearMap (rep.matCoeff (b.coord i) (b j)) =
      b.coord i (rep.lieAct δ (b j)) := by
    have h1 : ∀ t : V ⊗[K] H,
        δ.toLinearMap (TensorProduct.lid K H (LinearMap.rTensor H (b.coord i) t)) =
        b.coord i (TensorProduct.rid K V (LinearMap.lTensor V δ.toLinearMap t)) := fun t => by
      induction t using TensorProduct.inductionOn with
      | tmul w h => simp [mul_comm]
      | add x y hx hy => simp only [map_add, hx, hy]
    exact h1 (rep.coact (b j))
  rw [hcoord, Module.Basis.coord_apply, map_smul, smul_eq_mul, mul_comm]

/-- **Connected Invariance Equivalence**: for an algebraic representation of a connected Hopf domain
`H` in characteristic zero over an algebraically closed field `K`, a subspace `W ≤ V` is
`AffineGroupPt hg`-invariant if and only if it is `PointDeriv hg`-invariant. -/
theorem isGroupInv_iff_lieInv [CharZero K] [IsAlgClosed K] [IsDomain H]
    [Algebra.FiniteType K H] (rep : AlgGroupRep hg V) (W : Submodule K V) :
    IsGroupInv rep.toGroupHom W ↔ ∀ δ : PointDeriv hg, ∀ w ∈ W, rep.lieAct δ w ∈ W := by
  have : IsNoetherianRing H := Algebra.FiniteType.isNoetherianRing K H
  have hmem_iff : ∀ u : V, u ∈ W ↔ ∀ α : V →ₗ[K] K, (∀ w ∈ W, α w = 0) → α u = 0 := fun u => by
    constructor
    · intro hu α hα; exact hα u hu
    · intro h
      by_contra hu
      let q : V ⧸ W := Submodule.Quotient.mk u
      have hq0 : q ≠ 0 := fun h0 => hu ((Submodule.Quotient.mk_eq_zero W).mp h0)
      let bQ := Module.Basis.ofVectorSpace K (V ⧸ W)
      have hne : bQ.repr q ≠ 0 := fun h0 => hq0 (bQ.repr.injective (by rwa [map_zero]))
      obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hne
      let α : V →ₗ[K] K := (bQ.coord i).comp W.mkQ
      have hαW : ∀ w ∈ W, α w = 0 := fun w hw => by
        change bQ.coord i (Submodule.Quotient.mk w) = 0
        rw [(Submodule.Quotient.mk_eq_zero W).mpr hw, map_zero]
      exact hi (h α hαW)
  constructor
  · intro hG δ w hw
    rw [hmem_iff]
    intro α hα
    have hc0 : rep.matCoeff α w = 0 := by
      by_contra hne
      obtain ⟨χ, hχ⟩ := exists_algHom_ne_zero_of_isReduced (K := K) hne
      have h0 : χ (rep.matCoeff α w) = 0 := by
        rw [rep.eval_matCoeff ⟨χ⟩ α w]
        exact hα _ (hG ⟨χ⟩ w hw)
      exact hχ h0
    have h1 : ∀ t : V ⊗[K] H,
        δ.toLinearMap (TensorProduct.lid K H (LinearMap.rTensor H α t)) =
        α (TensorProduct.rid K V (LinearMap.lTensor V δ.toLinearMap t)) := fun t => by
      induction t using TensorProduct.inductionOn with
      | tmul x h => simp [mul_comm]
      | add x y hx hy => simp only [map_add, hx, hy]
    change α (TensorProduct.rid K V (LinearMap.lTensor V δ.toLinearMap (rep.coact w))) = 0
    rw [← h1 (rep.coact w)]
    change δ.toLinearMap (rep.matCoeff α w) = 0
    rw [hc0, map_zero]
  · intro hL g w hw
    rw [hmem_iff]
    intro α hα
    have hc0 : rep.matCoeff α w = 0 := by
      refine eq_zero_of_iterated_leftInvDeriv_mem hg (rep.matCoeff α w) fun l => ?_
      have hfold : ∀ (l' : List (PointDeriv hg)) (x : V),
          l'.foldr (fun d' acc => d'.toDeriv acc) (rep.matCoeff α x) =
          rep.matCoeff α (l'.foldr (fun d' acc => rep.lieAct d' acc) x) := fun l' => by
        induction l' with
        | nil => intro _; rfl
        | cons d' l'' ih' =>
          intro x
          change d'.toDeriv (l''.foldr (fun d'' acc => d''.toDeriv acc) (rep.matCoeff α x)) = _
          rw [ih' x, rep.toDeriv_matCoeff]; rfl
      have hmemW : ∀ (l' : List (PointDeriv hg)) (x : V), x ∈ W →
          l'.foldr (fun d' acc => rep.lieAct d' acc) x ∈ W := fun l' => by
        induction l' with
        | nil => intro _ hx; exact hx
        | cons d' l'' ih' => intro x hx; exact hL d' _ (ih' x hx)
      rw [hfold l w, rep.counit_matCoeff]
      exact hα _ (hmemW l w hw)
    change α (rep.actLin g w) = 0
    rw [← rep.eval_matCoeff g α w, hc0, map_zero]

end AlgGroupRep

/-- Wrapper carrying the `LieModule K (PointDeriv hg)` instance associated to
`rep : AlgGroupRep hg V` without creating typeclass diamonds on `V`. -/
structure LieRepCarrier {hg : AffineGroupAlg K H} {V : Type*} [AddCommGroup V] [Module K V]
    (rep : AlgGroupRep hg V) where
  /-- Underlying vector in `V`. -/
  val : V

namespace LieRepCarrier

variable {hg : AffineGroupAlg K H} {V : Type*} [AddCommGroup V] [Module K V]
  {rep : AlgGroupRep hg V}

@[ext]
lemma ext {x y : LieRepCarrier rep} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

instance : AddCommGroup (LieRepCarrier rep) where
  add x y := ⟨x.val + y.val⟩
  zero := ⟨0⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  add_assoc _ _ _ := ext (add_assoc _ _ _)
  zero_add _ := ext (zero_add _)
  add_zero _ := ext (add_zero _)
  nsmul n x := ⟨n • x.val⟩
  nsmul_zero x := ext (zero_nsmul x.val)
  nsmul_succ n x := ext (succ_nsmul x.val n)
  zsmul n x := ⟨n • x.val⟩
  zsmul_zero' x := ext (zero_zsmul x.val)
  zsmul_succ' n x := ext (by
    change ((n + 1 : ℕ) : ℤ) • x.val = (n : ℤ) • x.val + x.val
    rw [Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul])
  zsmul_neg' n x := ext (by
    change Int.negSucc n • x.val = -(((n + 1 : ℕ) : ℤ) • x.val)
    rw [Int.negSucc_eq, neg_zsmul]; push_cast; rfl)
  neg_add_cancel x := ext (neg_add_cancel x.val)
  add_comm x y := ext (add_comm x.val y.val)
  sub_eq_add_neg x y := ext (sub_eq_add_neg x.val y.val)

instance : Module K (LieRepCarrier rep) where
  smul c x := ⟨c • x.val⟩
  one_smul x := ext (one_smul K x.val)
  mul_smul r s x := ext (mul_smul r s x.val)
  smul_zero c := ext (smul_zero c)
  smul_add c x y := ext (smul_add c x.val y.val)
  add_smul r s x := ext (add_smul r s x.val)
  zero_smul x := ext (zero_smul K x.val)

/-- Canonical `K`-linear equivalence `LieRepCarrier rep ≃ₗ[K] V`. -/
def equiv (rep : AlgGroupRep hg V) : LieRepCarrier rep ≃ₗ[K] V where
  toFun x := x.val
  invFun v := ⟨v⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
lemma equiv_apply (x : LieRepCarrier rep) : equiv rep x = x.val := rfl

instance [Module.Finite K V] : Module.Finite K (LieRepCarrier rep) :=
  Module.Finite.equiv (equiv rep).symm

noncomputable instance : Bracket (PointDeriv hg) (LieRepCarrier rep) where
  bracket δ x := ⟨rep.lieAct δ x.val⟩

noncomputable instance : LieRingModule (PointDeriv hg) (LieRepCarrier rep) where
  add_lie δ₁ δ₂ x := ext (by
    change (TensorProduct.rid K V)
      (LinearMap.lTensor V (δ₁.toLinearMap + δ₂.toLinearMap) (rep.coact x.val)) =
      rep.lieAct δ₁ x.val + rep.lieAct δ₂ x.val
    rw [LinearMap.lTensor_add, LinearMap.add_apply, map_add]; rfl)
  lie_add δ x y := ext (by
    change rep.lieAct δ (x.val + y.val) = rep.lieAct δ x.val + rep.lieAct δ y.val
    exact map_add (rep.lieAct δ) x.val y.val)
  leibniz_lie δ₁ δ₂ x := ext (by
    change rep.lieAct δ₁ (rep.lieAct δ₂ x.val) =
      rep.lieAct ⁅δ₁, δ₂⁆ x.val + rep.lieAct δ₂ (rep.lieAct δ₁ x.val)
    rw [rep.lieAct_bracket]; abel)

noncomputable instance : LieModule K (PointDeriv hg) (LieRepCarrier rep) where
  smul_lie c δ x := ext (by
    change (TensorProduct.rid K V)
      (LinearMap.lTensor V (c • δ.toLinearMap) (rep.coact x.val)) = c • rep.lieAct δ x.val
    rw [LinearMap.lTensor_smul, LinearMap.smul_apply, map_smul]; rfl)
  lie_smul c δ x := ext (by
    change rep.lieAct δ (c • x.val) = c • rep.lieAct δ x.val
    exact map_smul (rep.lieAct δ) c x.val)

private lemma isCompl_map_of_linearEquiv {M₁ M₂ : Type*} [AddCommGroup M₁] [Module K M₁]
    [AddCommGroup M₂] [Module K M₂] (e : M₁ ≃ₗ[K] M₂) {A B : Submodule K M₁} (h : IsCompl A B) :
    IsCompl (A.map e.toLinearMap) (B.map e.toLinearMap) := by
  refine isCompl_iff.mpr ⟨disjoint_iff.mpr (eq_bot_iff.mpr ?_),
    codisjoint_iff.mpr (eq_top_iff.mpr ?_)⟩
  · rintro y ⟨⟨a, ha, rfl⟩, ⟨b, hb, hba⟩⟩
    have hab : b = a := e.injective hba
    subst hab
    have h0 : b = 0 := by
      have hm : b ∈ (⊥ : Submodule K M₁) := (disjoint_iff.mp h.disjoint).le ⟨ha, hb⟩
      rwa [Submodule.mem_bot] at hm
    rw [Submodule.mem_bot, h0, map_zero]
  · intro y _
    have hmem : e.symm y ∈ A ⊔ B := h.codisjoint.eq_top ▸ Submodule.mem_top
    rcases Submodule.mem_sup.mp hmem with ⟨a, ha, b, hb, hab⟩
    have hy : y = e a + e b := by
      have := congrArg e hab
      simpa using this.symm
    rw [hy]
    exact Submodule.add_mem_sup ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩

lemma isLieSemisimple_iff_groupRepSemisimple [CharZero K] [IsAlgClosed K] [IsDomain H]
    [Algebra.FiniteType K H] (rep : AlgGroupRep hg V) :
    IsLieSemisimple K (PointDeriv hg) (LieRepCarrier rep) ↔
      IsGroupRepSemisimple rep.toGroupHom := by
  let e := equiv rep
  have hinv : ∀ W : Submodule K V,
      IsGroupInv rep.toGroupHom W ↔
        ∀ δ : PointDeriv hg, ∀ x ∈ W.comap e.toLinearMap, ⁅δ, x⁆ ∈ W.comap e.toLinearMap :=
    fun W => (rep.isGroupInv_iff_lieInv W).trans
      ⟨fun h δ x hx => h δ x.val hx, fun h δ v hv => h δ ⟨v⟩ hv⟩
  constructor
  · intro hL W hW
    let P : LieSubmodule K (PointDeriv hg) (LieRepCarrier rep) :=
      { toSubmodule := W.comap e.toLinearMap
        lie_mem := fun {δ x} hx => (hinv W).mp hW δ x hx }
    obtain ⟨Q, hPQ⟩ := hL P
    refine ⟨Q.toSubmodule.map e.toLinearMap, (hinv _).mpr fun δ x hx => ?_, ?_⟩
    · rcases hx with ⟨y, hy, hyx⟩
      have hxy : y = x := e.injective hyx
      subst hxy
      exact ⟨⁅δ, y⁆, Q.lie_mem hy, rfl⟩
    · have hsub : IsCompl P.toSubmodule Q.toSubmodule := LieSubmodule.isCompl_toSubmodule.mpr hPQ
      have hmap : IsCompl (P.toSubmodule.map e.toLinearMap) (Q.toSubmodule.map e.toLinearMap) :=
        isCompl_map_of_linearEquiv e hsub
      have hP_eq : P.toSubmodule.map e.toLinearMap = W :=
        Submodule.map_comap_eq_of_surjective e.surjective W
      rwa [hP_eq] at hmap
  · intro hG P
    let W : Submodule K V := P.toSubmodule.map e.toLinearMap
    have hW_inv : IsGroupInv rep.toGroupHom W := (hinv W).mpr fun δ x hx => by
      rcases hx with ⟨y, hy, hyx⟩
      have hxy : y = x := e.injective hyx
      subst hxy
      exact ⟨⁅δ, y⁆, P.lie_mem hy, rfl⟩
    obtain ⟨W', hW'_inv, hWW'⟩ := hG W hW_inv
    let Q : LieSubmodule K (PointDeriv hg) (LieRepCarrier rep) :=
      { toSubmodule := W'.comap e.toLinearMap
        lie_mem := fun {δ x} hx => (hinv W').mp hW'_inv δ x hx }
    refine ⟨Q, LieSubmodule.isCompl_toSubmodule.mp ?_⟩
    have hcomap := isCompl_map_of_linearEquiv e.symm hWW'
    have h1 : W.map e.symm.toLinearMap = P.toSubmodule := by
      ext x; simp [W, e]; rfl
    have h2 : W'.map e.symm.toLinearMap = Q.toSubmodule := by
      ext x; simp [Q, e]
    rwa [h1, h2] at hcomap

end LieRepCarrier

private lemma isGroupRepSemisimple_restrictIdComp_iff [CharZero K] [IsAlgClosed K]
    [Algebra.FiniteType K H] {hg : AffineGroupAlg K H}
    {W : Type*} [AddCommGroup W] [Module K W] [Module.Finite K W] (r : AlgGroupRep hg W) :
    IsGroupRepSemisimple r.toGroupHom ↔ IsGroupRepSemisimple r.restrictIdComp.toGroupHom := by
  have : hg.idCompSubgroup.Normal := hg.idCompSubgroup_normal
  have : Finite (AffineGroupPt hg ⧸ hg.idCompSubgroup) := hg.idCompSubgroup_finite_quotient
  rw [isRepSemisimple_iff_normal_finiteIndex r.toGroupHom hg.idCompSubgroup]
  constructor <;> intro hr U hU
  · obtain ⟨U', hU', hc⟩ := hr U fun g u hu => by
      have := hU (hg.idCompPtEquiv.symm g) u hu
      have hEq := r.restrictIdComp_toGroupHom (hg.idCompPtEquiv.symm g) u
      simpa [hEq] using this
    exact ⟨U', fun g u hu => by
      have hEq := r.restrictIdComp_toGroupHom g u
      rw [hEq]; exact hU' (hg.idCompPtEquiv g) u hu, hc⟩
  · obtain ⟨U', hU', hc⟩ := hr U fun g u hu => by
      rw [r.restrictIdComp_toGroupHom]; exact hU (hg.idCompPtEquiv g) u hu
    exact ⟨U', fun g u hu => by
      have := hU' (hg.idCompPtEquiv.symm g) u hu
      have hEq := r.restrictIdComp_toGroupHom (hg.idCompPtEquiv.symm g) u
      simpa [hEq] using this, hc⟩

private lemma isLieSemisimple_of_lieEquiv {L M₁ M₂ : Type*} [LieRing L]
    [AddCommGroup M₁] [Module K M₁] [LieRingModule L M₁]
    [AddCommGroup M₂] [Module K M₂] [LieRingModule L M₂]
    (e : M₁ ≃ₗ⁅K,L⁆ M₂) (h₁ : IsLieSemisimple K L M₁) : IsLieSemisimple K L M₂ := by
  intro P
  let P' : LieSubmodule K L M₁ :=
    { toSubmodule := P.toSubmodule.comap e.toLinearMap
      lie_mem := fun {x m} hm => by
        change e ⁅x, m⁆ ∈ P.toSubmodule
        have hmap : e ⁅x, m⁆ = ⁅x, e m⁆ := e.map_lie x m
        rw [hmap]; exact P.lie_mem hm }
  obtain ⟨Q', hPQ'⟩ := h₁ P'
  let Q : LieSubmodule K L M₂ :=
    { toSubmodule := Q'.toSubmodule.map e.toLinearMap
      lie_mem := fun {x y} hy => by
        rcases hy with ⟨m, hm, rfl⟩
        exact ⟨⁅x, m⁆, Q'.lie_mem hm, e.map_lie x m⟩ }
  refine ⟨Q, LieSubmodule.isCompl_toSubmodule.mp ?_⟩
  have hsub := LieRepCarrier.isCompl_map_of_linearEquiv e.toLinearEquiv
    (LieSubmodule.isCompl_toSubmodule.mpr hPQ')
  have hP_eq : P'.toSubmodule.map e.toLinearEquiv.toLinearMap = P.toSubmodule :=
    Submodule.map_comap_eq_of_surjective e.toLinearEquiv.surjective P.toSubmodule
  rwa [hP_eq] at hsub

/-- **Algebraic Group Tensor-Product Semisimplicity Theorem**: for a finitely generated
commutative Hopf algebra `H` over an algebraically closed field `K` of characteristic zero,
if a finite-dimensional semisimple algebraic representation `rep` of `Spec H` is faithful on the
Lie algebra `PointDeriv hg.idCompHopf`, then the tensor product of any two finite-dimensional
semisimple algebraic representations `rep₁`, `rep₂` is semisimple. -/
theorem algGroupRep_tensor_semisimple [CharZero K] [IsAlgClosed K] [Algebra.FiniteType K H]
    {hg : AffineGroupAlg K H}
    {V V₁ V₂ : Type*} [AddCommGroup V] [Module K V] [Module.Finite K V]
    [AddCommGroup V₁] [Module K V₁] [Module.Finite K V₁]
    [AddCommGroup V₂] [Module K V₂] [Module.Finite K V₂]
    (rep : AlgGroupRep hg V) (rep₁ : AlgGroupRep hg V₁) (rep₂ : AlgGroupRep hg V₂)
    (hfaith : ∀ δ : PointDeriv hg.idCompHopf, (∀ v : V, rep.restrictIdComp.lieAct δ v = 0) → δ = 0)
    (hV : IsGroupRepSemisimple rep.toGroupHom)
    (h₁ : IsGroupRepSemisimple rep₁.toGroupHom)
    (h₂ : IsGroupRepSemisimple rep₂.toGroupHom) :
    IsGroupRepSemisimple (rep₁.tensor rep₂).toGroupHom := by
  have : Algebra.FiniteType K hg.IdCompRing :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ K hg.idCompIdeal)
      Ideal.Quotient.mk_surjective
  have : IsNoetherianRing hg.IdCompRing := Algebra.FiniteType.isNoetherianRing K hg.IdCompRing
  have : Module.Finite K (PointDeriv hg.idCompHopf) := PointDeriv.finite hg.idCompHopf
  have hV_lie : IsLieSemisimple K (PointDeriv hg.idCompHopf) (LieRepCarrier rep.restrictIdComp) :=
    (LieRepCarrier.isLieSemisimple_iff_groupRepSemisimple rep.restrictIdComp).mpr
      ((isGroupRepSemisimple_restrictIdComp_iff rep).mp hV)
  have h₁_lie : IsLieSemisimple K (PointDeriv hg.idCompHopf) (LieRepCarrier rep₁.restrictIdComp) :=
    (LieRepCarrier.isLieSemisimple_iff_groupRepSemisimple rep₁.restrictIdComp).mpr
      ((isGroupRepSemisimple_restrictIdComp_iff rep₁).mp h₁)
  have h₂_lie : IsLieSemisimple K (PointDeriv hg.idCompHopf) (LieRepCarrier rep₂.restrictIdComp) :=
    (LieRepCarrier.isLieSemisimple_iff_groupRepSemisimple rep₂.restrictIdComp).mpr
      ((isGroupRepSemisimple_restrictIdComp_iff rep₂).mp h₂)
  have hfaith' : ∀ δ : PointDeriv hg.idCompHopf,
      (∀ x : LieRepCarrier rep.restrictIdComp, ⁅δ, x⁆ = 0) → δ = 0 := fun δ h =>
    hfaith δ fun v => congrArg LieRepCarrier.val (h ⟨v⟩)
  have htens_lie : IsLieSemisimple K (PointDeriv hg.idCompHopf)
      (LieRepCarrier rep₁.restrictIdComp ⊗[K] LieRepCarrier rep₂.restrictIdComp) :=
    isLieSemisimple_tensorProduct_of_faithful hfaith' hV_lie h₁_lie h₂_lie
  let eLin : LieRepCarrier rep₁.restrictIdComp ⊗[K] LieRepCarrier rep₂.restrictIdComp ≃ₗ[K]
      LieRepCarrier (rep₁.tensor rep₂).restrictIdComp :=
    (TensorProduct.congr (LieRepCarrier.equiv _) (LieRepCarrier.equiv _)).trans
      (LieRepCarrier.equiv _).symm
  let eLie : (LieRepCarrier rep₁.restrictIdComp ⊗[K] LieRepCarrier rep₂.restrictIdComp) ≃ₗ⁅K,
      PointDeriv hg.idCompHopf⁆ LieRepCarrier (rep₁.tensor rep₂).restrictIdComp :=
    { eLin with
      map_lie' := fun {δ x} => by
        induction x using TensorProduct.inductionOn with
        | tmul x₁ x₂ =>
          apply LieRepCarrier.ext
          change (eLin ⁅δ, x₁ ⊗ₜ[K] x₂⁆).val = (⁅δ, eLin (x₁ ⊗ₜ[K] x₂)⁆).val
          rw [TensorProduct.LieModule.lie_tmul_right, map_add]
          change rep₁.restrictIdComp.lieAct δ x₁.val ⊗ₜ[K] x₂.val +
              x₁.val ⊗ₜ[K] rep₂.restrictIdComp.lieAct δ x₂.val =
            (rep₁.tensor rep₂).restrictIdComp.lieAct δ (x₁.val ⊗ₜ[K] x₂.val)
          have hcomm : (rep₁.tensor rep₂).restrictIdComp.lieAct δ (x₁.val ⊗ₜ[K] x₂.val) =
              (rep₁.restrictIdComp.tensor rep₂.restrictIdComp).lieAct δ (x₁.val ⊗ₜ[K] x₂.val) := by
            let π := Ideal.Quotient.mkₐ K hg.idCompIdeal
            have hEq : (rep₁.tensor rep₂).restrictIdComp.coact (x₁.val ⊗ₜ[K] x₂.val) =
                (rep₁.restrictIdComp.tensor rep₂.restrictIdComp).coact (x₁.val ⊗ₜ[K] x₂.val) := by
              change LinearMap.lTensor (V₁ ⊗[K] V₂) π.toLinearMap
                  (AlgGroupRep.tensorMerge (K := K) (A := H)
                    (rep₁.coact x₁.val ⊗ₜ[K] rep₂.coact x₂.val)) =
                AlgGroupRep.tensorMerge (K := K) (A := hg.IdCompRing)
                  (LinearMap.lTensor V₁ π.toLinearMap (rep₁.coact x₁.val) ⊗ₜ[K]
                    LinearMap.lTensor V₂ π.toLinearMap (rep₂.coact x₂.val))
              generalize rep₁.coact x₁.val = u₁
              generalize rep₂.coact x₂.val = u₂
              induction u₁ using TensorProduct.inductionOn with
              | tmul w₁ h₁ =>
                induction u₂ using TensorProduct.inductionOn with
                | tmul w₂ h₂ =>
                  change (w₁ ⊗ₜ[K] w₂) ⊗ₜ[K] π (h₁ * h₂) = (w₁ ⊗ₜ[K] w₂) ⊗ₜ[K] (π h₁ * π h₂)
                  rw [map_mul]
                | add a b ha hb => simp only [TensorProduct.tmul_add, map_add, ha, hb]
              | add a b ha hb => simp only [TensorProduct.add_tmul, map_add, ha, hb]
            change (TensorProduct.rid K (V₁ ⊗[K] V₂))
                (LinearMap.lTensor (V₁ ⊗[K] V₂) δ.toLinearMap _) = _
            rw [hEq]; rfl
          rw [hcomm, AlgGroupRep.tensor_lieAct]
        | add a b ha hb =>
          change eLin ⁅δ, a + b⁆ = ⁅δ, eLin (a + b)⁆
          rw [lie_add, map_add, map_add, lie_add]
          exact congrArg₂ (· + ·) ha hb }
  exact (isGroupRepSemisimple_restrictIdComp_iff (rep₁.tensor rep₂)).mpr
    ((LieRepCarrier.isLieSemisimple_iff_groupRepSemisimple _).mp
      (isLieSemisimple_of_lieEquiv eLie htens_lie))

/-- **Algebraic Group Dual Semisimplicity Theorem**: under the same hypotheses, the dual of any
finite-dimensional semisimple algebraic representation is semisimple. -/
theorem algGroupRep_dual_semisimple [CharZero K] [IsAlgClosed K] [Algebra.FiniteType K H]
    {hg : AffineGroupAlg K H}
    {V W : Type*} [AddCommGroup V] [Module K V] [Module.Finite K V]
    [AddCommGroup W] [Module K W] [Module.Finite K W]
    (rep : AlgGroupRep hg V) (repW : AlgGroupRep hg W)
    (hfaith : ∀ δ : PointDeriv hg.idCompHopf, (∀ v : V, rep.restrictIdComp.lieAct δ v = 0) → δ = 0)
    (hV : IsGroupRepSemisimple rep.toGroupHom)
    (hW : IsGroupRepSemisimple repW.toGroupHom) :
    IsGroupRepSemisimple repW.dual.toGroupHom := by
  have : Algebra.FiniteType K hg.IdCompRing :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ K hg.idCompIdeal)
      Ideal.Quotient.mk_surjective
  have : IsNoetherianRing hg.IdCompRing := Algebra.FiniteType.isNoetherianRing K hg.IdCompRing
  have : Module.Finite K (PointDeriv hg.idCompHopf) := PointDeriv.finite hg.idCompHopf
  have hV_lie : IsLieSemisimple K (PointDeriv hg.idCompHopf) (LieRepCarrier rep.restrictIdComp) :=
    (LieRepCarrier.isLieSemisimple_iff_groupRepSemisimple rep.restrictIdComp).mpr
      ((isGroupRepSemisimple_restrictIdComp_iff rep).mp hV)
  have hW_lie : IsLieSemisimple K (PointDeriv hg.idCompHopf) (LieRepCarrier repW.restrictIdComp) :=
    (LieRepCarrier.isLieSemisimple_iff_groupRepSemisimple repW.restrictIdComp).mpr
      ((isGroupRepSemisimple_restrictIdComp_iff repW).mp hW)
  have hfaith' : ∀ δ : PointDeriv hg.idCompHopf,
      (∀ x : LieRepCarrier rep.restrictIdComp, ⁅δ, x⁆ = 0) → δ = 0 := fun δ h =>
    hfaith δ fun v => congrArg LieRepCarrier.val (h ⟨v⟩)
  have hdual_lie : IsLieSemisimple K (PointDeriv hg.idCompHopf)
      (Module.Dual K (LieRepCarrier repW.restrictIdComp)) :=
    isLieSemisimple_dual_of_faithful hfaith' hV_lie hW_lie
  let eLin : Module.Dual K (LieRepCarrier repW.restrictIdComp) ≃ₗ[K]
      LieRepCarrier repW.dual.restrictIdComp :=
    (LinearEquiv.dualMap (LieRepCarrier.equiv repW.restrictIdComp).symm).trans
      (LieRepCarrier.equiv repW.dual.restrictIdComp).symm
  let eLie : Module.Dual K (LieRepCarrier repW.restrictIdComp) ≃ₗ⁅K,
      PointDeriv hg.idCompHopf⁆ LieRepCarrier repW.dual.restrictIdComp :=
    { eLin with
      map_lie' := fun {δ φ} => by
        apply LieRepCarrier.ext
        ext w
        change (⁅δ, φ⁆ : Module.Dual K (LieRepCarrier repW.restrictIdComp)) ⟨w⟩ =
          repW.dual.restrictIdComp.lieAct δ
            (φ.comp (LieRepCarrier.equiv repW.restrictIdComp).symm.toLinearMap) w
        rw [Module.Dual.lie_apply]
        let δH : PointDeriv hg :=
          { toLinearMap := δ.toLinearMap.comp (Ideal.Quotient.mkₐ K hg.idCompIdeal).toLinearMap
            leibniz' := fun a b => by
              change δ.toLinearMap (Ideal.Quotient.mk hg.idCompIdeal (a * b)) = _
              rw [map_mul, δ.leibniz']; rfl }
        have h1 : repW.dual.restrictIdComp.lieAct δ
            (φ.comp (LieRepCarrier.equiv repW.restrictIdComp).symm.toLinearMap) w =
            repW.dual.lieAct δH
              (φ.comp (LieRepCarrier.equiv repW.restrictIdComp).symm.toLinearMap) w := by
          have ht : ∀ t : Module.Dual K W ⊗[K] H,
              TensorProduct.rid K (Module.Dual K W)
                (LinearMap.lTensor (Module.Dual K W) δ.toLinearMap
                  (LinearMap.lTensor (Module.Dual K W)
                    (Ideal.Quotient.mkₐ K hg.idCompIdeal).toLinearMap t)) =
              TensorProduct.rid K (Module.Dual K W)
                (LinearMap.lTensor (Module.Dual K W) δH.toLinearMap t) := fun t => by
            induction t using TensorProduct.inductionOn with
            | tmul ψ h => rfl
            | add x y hx hy => simp only [map_add, hx, hy]
          exact congrArg (fun ψ : Module.Dual K W => ψ w) (ht (repW.dual.coact _))
        have h2 : repW.lieAct δH w = repW.restrictIdComp.lieAct δ w := by
          have ht : ∀ t : W ⊗[K] H,
              TensorProduct.rid K W (LinearMap.lTensor W δH.toLinearMap t) =
              TensorProduct.rid K W (LinearMap.lTensor W δ.toLinearMap
                (LinearMap.lTensor W (Ideal.Quotient.mkₐ K hg.idCompIdeal).toLinearMap t)) :=
            fun t => by
              induction t using TensorProduct.inductionOn with
              | tmul x h => rfl
              | add x y hx hy => simp only [map_add, hx, hy]
          exact ht (repW.coact w)
        rw [h1, repW.dual_lieAct, h2]; rfl }
  exact (isGroupRepSemisimple_restrictIdComp_iff repW.dual).mpr
    ((LieRepCarrier.isLieSemisimple_iff_groupRepSemisimple _).mp
      (isLieSemisimple_of_lieEquiv eLie hdual_lie))

end RepresentationsAndSemisimplicity

end Dwork
