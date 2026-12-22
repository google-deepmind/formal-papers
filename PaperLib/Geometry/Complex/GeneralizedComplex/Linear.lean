/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Geometry.Symplectic.Standard.Compatible
public import TauCeti.LinearAlgebra.Complex.Conjugation

import TauCeti.Geometry.Symplectic.Finrank

/-!
# Linear Generalized Complex Geometry

Pointwise (linear) theory of generalized complex structures on a real vector space `V`,
built on `Mathlib` and `TauCeti.Geometry.Symplectic.AlmostComplex`.

## Main definitions

* `PaperLib.generalizedPairing`, `PaperLib.linearBFieldGauge`, `PaperLib.linearBFieldGaugeEquiv`:
  the split-signature neutral pairing on `V × Module.Dual ℝ V` and linear `B`-field gauge shears.
* `PaperLib.LinearGeneralizedComplexStructure`: linear generalized complex structures on `V`, with
  constructions `neg`, `bFieldTransform`, `prodDualEquiv`, `directSum`, `ofSymplectic`,
  `ofAlmostComplex`, `anchorCotangent`, `kerAlmostComplexStructure`, `type`,
  `complexPlusIEigenspace`, and `cotangentIntersection`.
* `PaperLib.stdSymplecticTwo`, `PaperLib.stdAlmostComplexTwo`: standard dimension-`2` witnesses.

## Main results

* `PaperLib.nondegenerate_generalizedPairing`, `PaperLib.generalizedPairing_linearBFieldGauge`.
* `PaperLib.LinearGeneralizedComplexStructure.two_mul_type_eq_finrank_ker`,
  `PaperLib.LinearGeneralizedComplexStructure.type_ofSymplectic`,
  `PaperLib.LinearGeneralizedComplexStructure.type_ofAlmostComplex`,
  `PaperLib.LinearGeneralizedComplexStructure.type_bFieldTransform`,
  `PaperLib.LinearGeneralizedComplexStructure.type_directSum`,
  `PaperLib.LinearGeneralizedComplexStructure.finrank_cotangentIntersection_eq_type`.
* `PaperLib.even_finrank_of_almostComplexStructure`,
  `PaperLib.type_directSum_symplectic_symplectic`,
  `PaperLib.type_directSum_almostComplex_symplectic`,
  `PaperLib.type_directSum_almostComplex_almostComplex`.

## References

* N. Hitchin, *Generalized Calabi-Yau manifolds*, Quart. J. Math. 54 (2003), 281--308,
  doi:10.1093/qmath/hag025.
* H. Bursztyn, G. R. Cavalcanti, and M. Gualtieri, *Reduction of Courant algebroids and
  generalized complex structures*, Adv. Math. 211 (2007), 726--765,
  doi:10.1016/j.aim.2006.09.008.
* M. Gualtieri, *Generalized complex geometry*, Ann. of Math. (2) 174 (2011), 75--123,
  doi:10.4007/annals.2011.174.1.3.
* Rafael Torres, *An observation on the existence of stable generalized complex structures on
  ruled surfaces*, arXiv:2501.09325 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

open LinearMap TauCeti
open scoped TensorProduct

section NeutralPairing

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The canonical split-signature neutral pairing `⟨(X, α), (Y, β)⟩ = α Y + β X` on
`V × Module.Dual ℝ V`. -/
@[expose] def generalizedPairing :
    (V × Module.Dual ℝ V) →ₗ[ℝ] (V × Module.Dual ℝ V) →ₗ[ℝ] ℝ :=
  have ha (a b c : V × Module.Dual ℝ V) :
      (a + b).2 c.1 + c.2 (a + b).1 = (a.2 c.1 + c.2 a.1) + (b.2 c.1 + c.2 b.1) := by
    simp only [Prod.fst_add, Prod.snd_add, LinearMap.add_apply, map_add]; ring
  have hs (r : ℝ) (a b : V × Module.Dual ℝ V) :
      (r • a).2 b.1 + b.2 (r • a).1 = r • (a.2 b.1 + b.2 a.1) := by
    simp only [Prod.smul_fst, Prod.smul_snd, LinearMap.smul_apply, smul_eq_mul, map_smul]; ring
  LinearMap.mk₂ ℝ (fun u v : V × Module.Dual ℝ V ↦ u.2 v.1 + v.2 u.1) ha hs
    (fun c a b ↦ by simpa [add_comm] using ha a b c)
    (fun r c a ↦ by simpa [add_comm] using hs r a c)

lemma generalizedPairing_def (X Y : V) (α β : Module.Dual ℝ V) :
    generalizedPairing (X, α) (Y, β) = α Y + β X := rfl

@[simp, grind =] lemma generalizedPairing_apply (u v : V × Module.Dual ℝ V) :
    generalizedPairing u v = u.2 v.1 + v.2 u.1 := rfl

/-- `generalizedPairing` is symmetric. -/
theorem generalizedPairing_symm (u v : V × Module.Dual ℝ V) :
    generalizedPairing u v = generalizedPairing v u := by simp only [generalizedPairing_apply]; ring

/-- `generalizedPairing` on the diagonal evaluates to `2 * u.2 u.1`. -/
theorem generalizedPairing_self (u : V × Module.Dual ℝ V) :
    generalizedPairing u u = 2 * u.2 u.1 := by simp only [generalizedPairing_apply]; ring

/-- On any real vector space `V`, `generalizedPairing` is nondegenerate. -/
theorem nondegenerate_generalizedPairing :
    (generalizedPairing (V := V)).Nondegenerate := by
  have hsep : (generalizedPairing (V := V)).SeparatingLeft := fun ⟨X, α⟩ h ↦
    Prod.ext ((Module.forall_dual_apply_eq_zero_iff ℝ X).mp fun β ↦ by simpa using h (0, β))
      (LinearMap.ext fun Y ↦ by simpa using h (Y, 0))
  exact ⟨hsep, fun v hv ↦ hsep v fun u ↦ by rw [generalizedPairing_symm]; exact hv u⟩

/-- The linear $B$-field gauge transformation $e^B(X, \alpha) = (X, \alpha + B(X, \cdot))$. -/
@[expose] def linearBFieldGauge (B : LinearMap.BilinForm ℝ V) :
    (V × Module.Dual ℝ V) →ₗ[ℝ] (V × Module.Dual ℝ V) where
  toFun u := (u.1, u.2 + B u.1)
  map_add' _ _ := by ext x <;> simp [add_assoc, add_left_comm, add_comm]
  map_smul' _ _ := by ext x <;> simp

lemma linearBFieldGauge_def (B : LinearMap.BilinForm ℝ V) (X : V) (α : Module.Dual ℝ V) :
    linearBFieldGauge B (X, α) = (X, α + B X) := rfl

@[simp, grind =] lemma linearBFieldGauge_apply (B : LinearMap.BilinForm ℝ V)
    (u : V × Module.Dual ℝ V) : linearBFieldGauge B u = (u.1, u.2 + B u.1) := rfl

@[simp] lemma linearBFieldGauge_zero :
    linearBFieldGauge (0 : LinearMap.BilinForm ℝ V) = LinearMap.id :=
  LinearMap.ext fun u ↦ by simp

@[simp] lemma linearBFieldGauge_comp (B₁ B₂ : LinearMap.BilinForm ℝ V) :
    (linearBFieldGauge B₁).comp (linearBFieldGauge B₂) = linearBFieldGauge (B₁ + B₂) :=
  LinearMap.ext fun _ ↦ Prod.ext rfl (by simp [add_left_comm, add_comm])

/-- The linear equivalence `linearBFieldGauge B` with explicit inverse `linearBFieldGauge (-B)`. -/
@[expose] def linearBFieldGaugeEquiv (B : LinearMap.BilinForm ℝ V) :
    (V × Module.Dual ℝ V) ≃ₗ[ℝ] (V × Module.Dual ℝ V) where
  toLinearMap := linearBFieldGauge B
  invFun := linearBFieldGauge (-B)
  left_inv u := by simp
  right_inv u := by simp

@[simp] lemma linearBFieldGaugeEquiv_apply (B : LinearMap.BilinForm ℝ V)
    (u : V × Module.Dual ℝ V) : linearBFieldGaugeEquiv B u = linearBFieldGauge B u := rfl

@[simp] lemma linearBFieldGaugeEquiv_symm_apply (B : LinearMap.BilinForm ℝ V)
    (u : V × Module.Dual ℝ V) : (linearBFieldGaugeEquiv B).symm u = linearBFieldGauge (-B) u := rfl

/-- When `B` is alternating, `linearBFieldGauge B` preserves `generalizedPairing`. -/
theorem generalizedPairing_linearBFieldGauge {B : LinearMap.BilinForm ℝ V} (hB : B.IsAlt)
    (u v : V × Module.Dual ℝ V) :
    generalizedPairing (linearBFieldGauge B u) (linearBFieldGauge B v) =
      generalizedPairing u v := by
  simp only [generalizedPairing_apply, linearBFieldGauge_apply, LinearMap.add_apply]
  linarith [hB.neg_eq u.1 v.1]

end NeutralPairing

/-- A linear generalized complex structure on a real vector space `V` is a real-linear
endomorphism `𝓙` of `V × Module.Dual ℝ V` satisfying `𝓙² = -id` and skew-symmetry with
respect to `generalizedPairing`. -/
structure LinearGeneralizedComplexStructure (V : Type*) [AddCommGroup V] [Module ℝ V] where
  /-- The underlying real-linear endomorphism of `V × Module.Dual ℝ V`. -/
  toLinearMap : (V × Module.Dual ℝ V) →ₗ[ℝ] (V × Module.Dual ℝ V)
  /-- The defining complex-structure identity `𝓙 ∘ 𝓙 = -id`. -/
  sq_eq_neg_id : toLinearMap.comp toLinearMap = -LinearMap.id
  /-- Skew-symmetry with respect to `generalizedPairing`. -/
  skew_pairing :
    ∀ u v, generalizedPairing (toLinearMap u) v + generalizedPairing u (toLinearMap v) = 0

namespace LinearGeneralizedComplexStructure

section BasicAPI

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The underlying linear map determines a linear generalized complex structure. -/
theorem toLinearMap_injective :
    Function.Injective (toLinearMap : LinearGeneralizedComplexStructure V →
      ((V × Module.Dual ℝ V) →ₗ[ℝ] (V × Module.Dual ℝ V))) := by
  rintro ⟨L, _, _⟩ ⟨L', _, _⟩ h; subst h; rfl

/-- Coercion from a linear generalized complex structure to its underlying function. -/
instance : CoeFun (LinearGeneralizedComplexStructure V)
    fun _ ↦ (V × Module.Dual ℝ V) → (V × Module.Dual ℝ V) := ⟨fun 𝓙 ↦ 𝓙.toLinearMap⟩

@[ext] lemma ext {𝓙₁ 𝓙₂ : LinearGeneralizedComplexStructure V} (h : ∀ u, 𝓙₁ u = 𝓙₂ u) :
    𝓙₁ = 𝓙₂ := toLinearMap_injective (LinearMap.ext h)

@[simp] lemma apply_add (𝓙 : LinearGeneralizedComplexStructure V) (u v : V × Module.Dual ℝ V) :
    𝓙 (u + v) = 𝓙 u + 𝓙 v := 𝓙.toLinearMap.map_add u v

@[simp] lemma apply_sub (𝓙 : LinearGeneralizedComplexStructure V) (u v : V × Module.Dual ℝ V) :
    𝓙 (u - v) = 𝓙 u - 𝓙 v := 𝓙.toLinearMap.map_sub u v

lemma apply_smul (𝓙 : LinearGeneralizedComplexStructure V) (c : ℝ) (u : V × Module.Dual ℝ V) :
    𝓙 (c • u) = c • 𝓙 u := 𝓙.toLinearMap.map_smul c u

@[simp] lemma apply_zero (𝓙 : LinearGeneralizedComplexStructure V) : 𝓙 0 = 0 :=
  𝓙.toLinearMap.map_zero

@[simp] lemma apply_apply (𝓙 : LinearGeneralizedComplexStructure V) (u : V × Module.Dual ℝ V) :
    𝓙 (𝓙 u) = -u := by simpa using LinearMap.congr_fun 𝓙.sq_eq_neg_id u

/-- A linear generalized complex structure is orthogonal with respect to `generalizedPairing`. -/
theorem generalizedPairing_apply_apply (𝓙 : LinearGeneralizedComplexStructure V)
    (u v : V × Module.Dual ℝ V) : generalizedPairing (𝓙 u) (𝓙 v) = generalizedPairing u v := by
  have h := 𝓙.skew_pairing (𝓙 u) v
  change generalizedPairing (𝓙 (𝓙 u)) v + generalizedPairing (𝓙 u) (𝓙 v) = 0 at h
  rw [𝓙.apply_apply, map_neg, LinearMap.neg_apply] at h; linarith

/-- The negation of a linear generalized complex structure. -/
@[expose] def neg (𝓙 : LinearGeneralizedComplexStructure V) :
    LinearGeneralizedComplexStructure V where
  toLinearMap := -𝓙.toLinearMap
  sq_eq_neg_id := LinearMap.ext fun u ↦ by simp
  skew_pairing u v := by
    have h := 𝓙.skew_pairing u v
    change generalizedPairing (𝓙 u) v + generalizedPairing u (𝓙 v) = 0 at h
    simp only [LinearMap.neg_apply, map_neg]; linarith

/-- Negation instance on `LinearGeneralizedComplexStructure V`. -/
instance : Neg (LinearGeneralizedComplexStructure V) := ⟨neg⟩

@[simp] lemma neg_toLinearMap (𝓙 : LinearGeneralizedComplexStructure V) :
    (-𝓙).toLinearMap = -𝓙.toLinearMap := rfl

@[simp] lemma neg_apply (𝓙 : LinearGeneralizedComplexStructure V) (u : V × Module.Dual ℝ V) :
    (-𝓙) u = -𝓙 u := rfl

/-- The $B$-field transform `e^B ∘ 𝓙 ∘ e^{-B}` of `𝓙` by an alternating bilinear form `B`. -/
@[expose] def bFieldTransform (𝓙 : LinearGeneralizedComplexStructure V)
    (B : LinearMap.BilinForm ℝ V) (hB : B.IsAlt) : LinearGeneralizedComplexStructure V where
  toLinearMap := (linearBFieldGauge B).comp (𝓙.toLinearMap.comp (linearBFieldGauge (-B)))
  sq_eq_neg_id := LinearMap.ext fun u ↦ by
    have h1 (w) : linearBFieldGauge (-B) (linearBFieldGauge B w) = w := by simp
    have h2 (w) : linearBFieldGauge B (linearBFieldGauge (-B) w) = w := by simp
    simp only [LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.id_apply]
    change linearBFieldGauge B (𝓙 (linearBFieldGauge (-B) (linearBFieldGauge B
      (𝓙 (linearBFieldGauge (-B) u))))) = -u
    rw [h1, 𝓙.apply_apply, map_neg, h2]
  skew_pairing u v := by
    have adj (x y) : generalizedPairing (linearBFieldGauge B x) y =
        generalizedPairing x (linearBFieldGauge (-B) y) := by
      have hy : linearBFieldGauge B (linearBFieldGauge (-B) y) = y := by simp
      conv_lhs => rw [← hy, generalizedPairing_linearBFieldGauge hB]
    have hv (x y) : generalizedPairing x (linearBFieldGauge B y) =
        generalizedPairing (linearBFieldGauge (-B) x) y := by
      rw [generalizedPairing_symm, adj, generalizedPairing_symm]
    simpa only [LinearMap.comp_apply, adj, hv] using
      𝓙.skew_pairing (linearBFieldGauge (-B) u) (linearBFieldGauge (-B) v)

lemma bFieldTransform_def (𝓙 : LinearGeneralizedComplexStructure V)
    (B : LinearMap.BilinForm ℝ V) (hB : B.IsAlt) :
    (𝓙.bFieldTransform B hB).toLinearMap =
      (linearBFieldGauge B).comp (𝓙.toLinearMap.comp (linearBFieldGauge (-B))) := rfl

@[simp] lemma bFieldTransform_apply (𝓙 : LinearGeneralizedComplexStructure V)
    (B : LinearMap.BilinForm ℝ V) (hB : B.IsAlt) (u : V × Module.Dual ℝ V) :
    𝓙.bFieldTransform B hB u = linearBFieldGauge B (𝓙 (linearBFieldGauge (-B) u)) := rfl

@[simp] lemma bFieldTransform_zero (𝓙 : LinearGeneralizedComplexStructure V) :
    𝓙.bFieldTransform 0 LinearMap.BilinForm.isAlt_zero = 𝓙 := ext fun u ↦ by simp

end BasicAPI

section DirectSum

/-- Canonical identification `(V₁ × V₂) × Dual ℝ (V₁ × V₂) ≃ₗ[ℝ]
(V₁ × Dual ℝ V₁) × (V₂ × Dual ℝ V₂)`. -/
@[expose] def prodDualEquiv (V₁ V₂ : Type*) [AddCommGroup V₁] [Module ℝ V₁]
    [AddCommGroup V₂] [Module ℝ V₂] :
    ((V₁ × V₂) × Module.Dual ℝ (V₁ × V₂)) ≃ₗ[ℝ]
      ((V₁ × Module.Dual ℝ V₁) × (V₂ × Module.Dual ℝ V₂)) where
  toFun u := ((u.1.1, u.2.comp (LinearMap.inl ℝ V₁ V₂)), (u.1.2, u.2.comp (LinearMap.inr ℝ V₁ V₂)))
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp
  invFun p := ((p.1.1, p.2.1), p.1.2.coprod p.2.2)
  left_inv _ := by ext x <;> simp
  right_inv _ := by ext x <;> simp

variable {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup V₂] [Module ℝ V₂]

@[simp] lemma prodDualEquiv_apply (u : (V₁ × V₂) × Module.Dual ℝ (V₁ × V₂)) :
    prodDualEquiv V₁ V₂ u = ((u.1.1, u.2.comp (LinearMap.inl ℝ V₁ V₂)),
      (u.1.2, u.2.comp (LinearMap.inr ℝ V₁ V₂))) := rfl

@[simp] lemma prodDualEquiv_symm_apply
    (p : (V₁ × Module.Dual ℝ V₁) × (V₂ × Module.Dual ℝ V₂)) :
    (prodDualEquiv V₁ V₂).symm p = ((p.1.1, p.2.1), p.1.2.coprod p.2.2) := rfl

/-- The direct sum of two linear generalized complex structures on `V₁` and `V₂`, yielding a
linear generalized complex structure on `V₁ × V₂`. -/
@[expose] def directSum (𝓙₁ : LinearGeneralizedComplexStructure V₁)
    (𝓙₂ : LinearGeneralizedComplexStructure V₂) :
    LinearGeneralizedComplexStructure (V₁ × V₂) where
  toLinearMap := (prodDualEquiv V₁ V₂).symm.toLinearMap.comp
    ((𝓙₁.toLinearMap.prodMap 𝓙₂.toLinearMap).comp (prodDualEquiv V₁ V₂).toLinearMap)
  sq_eq_neg_id := LinearMap.ext fun u ↦ by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, prodMap_apply,
      LinearEquiv.apply_symm_apply, apply_apply, LinearMap.neg_apply, LinearMap.id_apply]
    rw [← Prod.neg_mk, map_neg, LinearEquiv.symm_apply_apply]
  skew_pairing u v := by
    have gp (a b : (V₁ × V₂) × Module.Dual ℝ (V₁ × V₂)) : generalizedPairing a b =
        generalizedPairing (prodDualEquiv V₁ V₂ a).1 (prodDualEquiv V₁ V₂ b).1 +
          generalizedPairing (prodDualEquiv V₁ V₂ a).2 (prodDualEquiv V₁ V₂ b).2 := by
      simp only [generalizedPairing_apply, prodDualEquiv_apply, LinearMap.comp_apply,
        LinearMap.inl_apply, LinearMap.inr_apply]
      have split (f : Module.Dual ℝ (V₁ × V₂)) (x : V₁ × V₂) : f x = f (x.1, 0) + f (0, x.2) := by
        rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
      rw [split a.2 b.1, split b.2 a.1]; ring
    have h1 := 𝓙₁.skew_pairing (prodDualEquiv V₁ V₂ u).1 (prodDualEquiv V₁ V₂ v).1
    have h2 := 𝓙₂.skew_pairing (prodDualEquiv V₁ V₂ u).2 (prodDualEquiv V₁ V₂ v).2
    have hgu := gp ((prodDualEquiv V₁ V₂).symm
      (𝓙₁ (prodDualEquiv V₁ V₂ u).1, 𝓙₂ (prodDualEquiv V₁ V₂ u).2)) v
    have hgv := gp u ((prodDualEquiv V₁ V₂).symm
      (𝓙₁ (prodDualEquiv V₁ V₂ v).1, 𝓙₂ (prodDualEquiv V₁ V₂ v).2))
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, prodMap_apply,
      LinearEquiv.apply_symm_apply] at hgu hgv ⊢
    change generalizedPairing (𝓙₁ _) _ + generalizedPairing _ (𝓙₁ _) = 0 at h1
    change generalizedPairing (𝓙₂ _) _ + generalizedPairing _ (𝓙₂ _) = 0 at h2; linarith

lemma directSum_def (𝓙₁ : LinearGeneralizedComplexStructure V₁)
    (𝓙₂ : LinearGeneralizedComplexStructure V₂) :
    (𝓙₁.directSum 𝓙₂).toLinearMap = (prodDualEquiv V₁ V₂).symm.toLinearMap.comp
      ((𝓙₁.toLinearMap.prodMap 𝓙₂.toLinearMap).comp (prodDualEquiv V₁ V₂).toLinearMap) := rfl

@[simp] lemma directSum_apply (𝓙₁ : LinearGeneralizedComplexStructure V₁)
    (𝓙₂ : LinearGeneralizedComplexStructure V₂) (u : (V₁ × V₂) × Module.Dual ℝ (V₁ × V₂)) :
    𝓙₁.directSum 𝓙₂ u = (prodDualEquiv V₁ V₂).symm
      (𝓙₁ (prodDualEquiv V₁ V₂ u).1, 𝓙₂ (prodDualEquiv V₁ V₂ u).2) := rfl

end DirectSum

section EmbeddingsAndType

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The linear generalized complex structure induced by a symplectic form `ω` on a
finite-dimensional real vector space `V`, sending `(X, α) ↦ (-ω⁻¹(α), ω(X, ·))`. -/
@[expose] noncomputable def ofSymplectic [FiniteDimensional ℝ V] (ω : SymplecticForm V) :
    LinearGeneralizedComplexStructure V where
  toLinearMap :=
    { toFun := fun u ↦ (-(ω.toBilinForm.toDual ω.nondegenerate).symm u.2, ω.toBilinForm u.1)
      map_add' := fun _ _ ↦ Prod.ext (by simp [add_comm]) (LinearMap.ext fun _ ↦ by simp)
      map_smul' := fun _ _ ↦ by ext x <;> simp }
  sq_eq_neg_id := LinearMap.ext fun u ↦ Prod.ext
    (by simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, map_neg,
          LinearMap.neg_apply, Prod.fst_neg, neg_inj]
        exact (ω.toBilinForm.toDual ω.nondegenerate).symm_apply_apply u.1)
    (LinearMap.ext fun _ ↦ by simp [LinearMap.BilinForm.apply_toDual_symm_apply])
  skew_pairing u v := by
    simp only [generalizedPairing_apply, LinearMap.coe_mk, AddHom.coe_mk, map_neg]
    set e := ω.toBilinForm.toDual ω.nondegenerate
    have huv := ω.neg_eq u.1 v.1; have hdual := ω.neg_eq (e.symm u.2) (e.symm v.2)
    have h1 : u.2 (e.symm v.2) = ω (e.symm u.2) (e.symm v.2) := by simp [e]
    have h2 : v.2 (e.symm u.2) = ω (e.symm v.2) (e.symm u.2) := by simp [e]
    change ω u.1 v.1 + -(v.2 (e.symm u.2)) + (-(u.2 (e.symm v.2)) + ω v.1 u.1) = 0; linarith

@[simp] lemma ofSymplectic_apply [FiniteDimensional ℝ V] (ω : SymplecticForm V)
    (u : V × Module.Dual ℝ V) : ofSymplectic ω u =
      (-(ω.toBilinForm.toDual ω.nondegenerate).symm u.2, ω.toBilinForm u.1) := rfl

/-- The linear generalized complex structure induced by an almost complex structure `J` on `V`,
sending `(X, α) ↦ (-J X, α ∘ J)`. -/
@[expose] def ofAlmostComplex (J : AlmostComplexStructure V) :
    LinearGeneralizedComplexStructure V where
  toLinearMap :=
    { toFun := fun u ↦ (-J u.1, u.2.comp J.toLinearMap)
      map_add' := fun _ _ ↦ Prod.ext (by simp [add_comm]) (LinearMap.ext fun _ ↦ by simp)
      map_smul' := fun _ _ ↦ by ext x <;> simp [J.apply_smul] }
  sq_eq_neg_id := LinearMap.ext fun _ ↦ by ext x <;> simp
  skew_pairing u v := by simp only [generalizedPairing_apply, LinearMap.coe_mk, AddHom.coe_mk,
    LinearMap.comp_apply, map_neg]; ring

@[simp] lemma ofAlmostComplex_apply (J : AlmostComplexStructure V) (u : V × Module.Dual ℝ V) :
    ofAlmostComplex J u = (-J u.1, u.2.comp J.toLinearMap) := rfl

/-- The anchor-cotangent map $\pi_{\mathcal{J}} : V^* \to V$ sending
$\alpha \mapsto \mathrm{pr}_V(\mathcal{J}(0, \alpha))$. -/
@[expose] def anchorCotangent (𝓙 : LinearGeneralizedComplexStructure V) :
    Module.Dual ℝ V →ₗ[ℝ] V :=
  (LinearMap.fst ℝ V (Module.Dual ℝ V)).comp
    (𝓙.toLinearMap.comp (LinearMap.inr ℝ V (Module.Dual ℝ V)))

lemma anchorCotangent_def (𝓙 : LinearGeneralizedComplexStructure V) :
    𝓙.anchorCotangent = (LinearMap.fst ℝ V (Module.Dual ℝ V)).comp
      (𝓙.toLinearMap.comp (LinearMap.inr ℝ V (Module.Dual ℝ V))) := rfl

@[simp, grind =] lemma anchorCotangent_apply (𝓙 : LinearGeneralizedComplexStructure V)
    (α : Module.Dual ℝ V) : 𝓙.anchorCotangent α = (𝓙 (0, α)).1 := rfl

/-- The anchor-cotangent map is skew-symmetric:
`β (𝓙.anchorCotangent α) + α (𝓙.anchorCotangent β) = 0`. -/
theorem anchorCotangent_skew (𝓙 : LinearGeneralizedComplexStructure V)
    (α β : Module.Dual ℝ V) : β (𝓙.anchorCotangent α) + α (𝓙.anchorCotangent β) = 0 := by
  simpa using 𝓙.skew_pairing (0, α) (0, β)

private lemma apply_zero_snd {𝓙 : LinearGeneralizedComplexStructure V} {α : Module.Dual ℝ V}
    (hα : α ∈ LinearMap.ker 𝓙.anchorCotangent) : 𝓙 (0, (𝓙 (0, α)).2) = (0, -α) := by
  have hpair : 𝓙 (0, α) = (0, (𝓙 (0, α)).2) := Prod.ext (LinearMap.mem_ker.mp hα) rfl
  rw [← hpair, 𝓙.apply_apply, Prod.neg_mk, neg_zero]

/-- The kernel of `anchorCotangent` is invariant under the cotangent component of `𝓙 (0, ·)`. -/
theorem snd_mem_ker_anchorCotangent {𝓙 : LinearGeneralizedComplexStructure V}
    {α : Module.Dual ℝ V} (hα : α ∈ LinearMap.ker 𝓙.anchorCotangent) :
    (𝓙 (0, α)).2 ∈ LinearMap.ker 𝓙.anchorCotangent := by
  rw [LinearMap.mem_ker, anchorCotangent_apply, apply_zero_snd hα]

/-- Restriction of `𝓙` to `ker 𝓙.anchorCotangent`, inducing an `AlmostComplexStructure` on
`LinearMap.ker 𝓙.anchorCotangent`. -/
@[expose] def kerAlmostComplexStructure (𝓙 : LinearGeneralizedComplexStructure V) :
    AlmostComplexStructure (LinearMap.ker 𝓙.anchorCotangent) where
  toLinearMap := ((LinearMap.snd ℝ V (Module.Dual ℝ V)).comp
    (𝓙.toLinearMap.comp (LinearMap.inr ℝ V (Module.Dual ℝ V)))).restrict
      fun _ hα ↦ snd_mem_ker_anchorCotangent hα
  square_neg := by
    ext α x; change (𝓙 (0, (𝓙 (0, α.val)).2)).2 x = -α.val x; rw [apply_zero_snd α.property]; rfl

@[simp] lemma coe_kerAlmostComplexStructure_apply (𝓙 : LinearGeneralizedComplexStructure V)
    (α : LinearMap.ker 𝓙.anchorCotangent) :
    (𝓙.kerAlmostComplexStructure α : Module.Dual ℝ V) = (𝓙 (0, α.val)).2 := rfl

/-- The **type** of `𝓙`, defined as half the real dimension of `ker 𝓙.anchorCotangent`. -/
@[expose] noncomputable def type (𝓙 : LinearGeneralizedComplexStructure V) : ℕ :=
  Module.finrank ℝ (LinearMap.ker 𝓙.anchorCotangent) / 2

lemma type_def (𝓙 : LinearGeneralizedComplexStructure V) :
    𝓙.type = Module.finrank ℝ (LinearMap.ker 𝓙.anchorCotangent) / 2 := rfl

/-- Twice the type equals the real dimension of `ker 𝓙.anchorCotangent`. -/
theorem two_mul_type_eq_finrank_ker (𝓙 : LinearGeneralizedComplexStructure V) :
    2 * 𝓙.type = Module.finrank ℝ (LinearMap.ker 𝓙.anchorCotangent) := by
  obtain ⟨k, hk⟩ := 𝓙.kerAlmostComplexStructure.even_finrank_real; rw [type_def, hk]; omega

/-- Twice the type is bounded above by the real dimension of `V`. -/
theorem two_mul_type_le_finrank [FiniteDimensional ℝ V]
    (𝓙 : LinearGeneralizedComplexStructure V) : 2 * 𝓙.type ≤ Module.finrank ℝ V := by
  rw [𝓙.two_mul_type_eq_finrank_ker, ← Subspace.dual_finrank_eq (K := ℝ) (V := V)]
  exact Submodule.finrank_le (LinearMap.ker 𝓙.anchorCotangent)

/-- On a 4-dimensional real vector space, every linear generalized complex structure has type at
most `2`. -/
theorem type_le_two_of_finrank_eq_four [FiniteDimensional ℝ V]
    (𝓙 : LinearGeneralizedComplexStructure V) (hV : Module.finrank ℝ V = 4) : 𝓙.type ≤ 2 := by
  have := 𝓙.two_mul_type_le_finrank; omega

/-- On a 4-dimensional real vector space, every linear generalized complex structure has type `0`,
`1`, or `2`. -/
theorem type_eq_zero_or_one_or_two_of_finrank_eq_four [FiniteDimensional ℝ V]
    (𝓙 : LinearGeneralizedComplexStructure V) (hV : Module.finrank ℝ V = 4) :
    𝓙.type = 0 ∨ 𝓙.type = 1 ∨ 𝓙.type = 2 := by
  have := 𝓙.type_le_two_of_finrank_eq_four hV; omega

/-- Every symplectic generalized complex structure has type `0`. -/
theorem type_ofSymplectic [FiniteDimensional ℝ V] (ω : SymplecticForm V) :
    (ofSymplectic ω).type = 0 := by
  have hker : LinearMap.ker (ofSymplectic ω).anchorCotangent = ⊥ :=
    LinearMap.ker_eq_bot'.mpr fun α hα ↦
      (ω.toBilinForm.toDual ω.nondegenerate).symm.injective (by simpa using neg_eq_zero.mp hα)
  rw [type_def, hker, finrank_bot, Nat.zero_div]

/-- The generalized complex structure induced by an almost complex structure `J` on `V` has type
`Module.finrank ℝ V / 2`. -/
theorem type_ofAlmostComplex (J : AlmostComplexStructure V) :
    (ofAlmostComplex J).type = Module.finrank ℝ V / 2 := by
  have hker : LinearMap.ker (ofAlmostComplex J).anchorCotangent = ⊤ :=
    LinearMap.ker_eq_top.mpr (LinearMap.ext fun α ↦ by simp)
  rw [type_def, hker, finrank_top, Subspace.dual_finrank_eq]

/-- In dimension `4`, every generalized complex structure induced by an almost complex structure
has type `2`. -/
theorem type_ofAlmostComplex_of_finrank_eq_four
    (J : AlmostComplexStructure V) (hV : Module.finrank ℝ V = 4) :
    (ofAlmostComplex J).type = 2 := by rw [type_ofAlmostComplex, hV]

/-- $B$-field transforms preserve the anchor-cotangent map and hence preserve the type. -/
theorem type_bFieldTransform (𝓙 : LinearGeneralizedComplexStructure V)
    (B : LinearMap.BilinForm ℝ V) (hB : B.IsAlt) :
    (𝓙.bFieldTransform B hB).type = 𝓙.type := by
  have hank : (𝓙.bFieldTransform B hB).anchorCotangent = 𝓙.anchorCotangent :=
    LinearMap.ext fun α ↦ by simp
  rw [type_def, type_def, hank]

/-- The type of a direct sum of linear generalized complex structures is the sum of their types. -/
theorem type_directSum {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℝ V₁] [FiniteDimensional ℝ V₁]
    [AddCommGroup V₂] [Module ℝ V₂] [FiniteDimensional ℝ V₂]
    (𝓙₁ : LinearGeneralizedComplexStructure V₁) (𝓙₂ : LinearGeneralizedComplexStructure V₂) :
    (𝓙₁.directSum 𝓙₂).type = 𝓙₁.type + 𝓙₂.type := by
  let e := Module.dualProdDualEquivDual ℝ V₁ V₂
  have hcomp : (𝓙₁.directSum 𝓙₂).anchorCotangent.comp e.toLinearMap =
      𝓙₁.anchorCotangent.prodMap 𝓙₂.anchorCotangent := LinearMap.ext fun ⟨φ, ψ⟩ ↦ by
    have hp1 : (φ.coprod ψ).comp (LinearMap.inl ℝ V₁ V₂) = φ := by ext; simp
    have hp2 : (φ.coprod ψ).comp (LinearMap.inr ℝ V₁ V₂) = ψ := by ext; simp
    simp [e, hp1, hp2]
  have hker : (LinearMap.ker (𝓙₁.directSum 𝓙₂).anchorCotangent).map e.symm.toLinearMap =
      (LinearMap.ker 𝓙₁.anchorCotangent).prod (LinearMap.ker 𝓙₂.anchorCotangent) := by
    rw [← Submodule.comap_equiv_eq_map_symm, ← LinearMap.ker_comp, hcomp, LinearMap.ker_prodMap]
  have hfin : Module.finrank ℝ (LinearMap.ker (𝓙₁.directSum 𝓙₂).anchorCotangent) =
      Module.finrank ℝ (LinearMap.ker 𝓙₁.anchorCotangent) +
        Module.finrank ℝ (LinearMap.ker 𝓙₂.anchorCotangent) := by
    rw [← e.symm.finrank_map_eq, hker,
      (Submodule.prodEquiv (LinearMap.ker 𝓙₁.anchorCotangent)
        (LinearMap.ker 𝓙₂.anchorCotangent)).finrank_eq, Module.finrank_prod]
  have h1 := 𝓙₁.two_mul_type_eq_finrank_ker; have h2 := 𝓙₂.two_mul_type_eq_finrank_ker
  have h12 := (𝓙₁.directSum 𝓙₂).two_mul_type_eq_finrank_ker; omega

/-- A linear generalized complex structure has type `0` if and only if its anchor-cotangent map
is bijective. -/
theorem type_eq_zero_iff_bijective_anchorCotangent [FiniteDimensional ℝ V]
    (𝓙 : LinearGeneralizedComplexStructure V) :
    𝓙.type = 0 ↔ Function.Bijective 𝓙.anchorCotangent := by
  have hinj_bij : Function.Injective 𝓙.anchorCotangent ↔ Function.Bijective 𝓙.anchorCotangent :=
    ⟨fun h ↦ ⟨h, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (Subspace.dual_finrank_eq (K := ℝ) (V := V))).mp h⟩, fun h ↦ h.1⟩
  rw [← hinj_bij, ← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero,
    ← 𝓙.two_mul_type_eq_finrank_ker]; omega

/-- Twice the type equals `finrank ℝ V` if and only if `anchorCotangent = 0`. -/
theorem two_mul_type_eq_finrank_iff_anchorCotangent_eq_zero [FiniteDimensional ℝ V]
    (𝓙 : LinearGeneralizedComplexStructure V) :
    2 * 𝓙.type = Module.finrank ℝ V ↔ 𝓙.anchorCotangent = 0 := by
  rw [𝓙.two_mul_type_eq_finrank_ker, ← Subspace.dual_finrank_eq (K := ℝ) (V := V),
    ← LinearMap.ker_eq_top]
  exact ⟨Submodule.eq_top_of_finrank_eq, fun h ↦ by rw [h, finrank_top]⟩

/-- The $+i$-eigenspace of the complexification `𝓙_ℂ` inside `ℂ ⊗[ℝ] (V × Module.Dual ℝ V)`. -/
@[expose] noncomputable def complexPlusIEigenspace (𝓙 : LinearGeneralizedComplexStructure V) :
    Submodule ℂ (ℂ ⊗[ℝ] (V × Module.Dual ℝ V)) :=
  LinearMap.ker (𝓙.toLinearMap.baseChange ℂ - Complex.I • LinearMap.id)

lemma complexPlusIEigenspace_def (𝓙 : LinearGeneralizedComplexStructure V) :
    𝓙.complexPlusIEigenspace =
      LinearMap.ker (𝓙.toLinearMap.baseChange ℂ - Complex.I • LinearMap.id) := rfl

@[simp] lemma mem_complexPlusIEigenspace_iff (𝓙 : LinearGeneralizedComplexStructure V)
    (z : ℂ ⊗[ℝ] (V × Module.Dual ℝ V)) :
    z ∈ 𝓙.complexPlusIEigenspace ↔ 𝓙.toLinearMap.baseChange ℂ z = Complex.I • z := by
  rw [complexPlusIEigenspace, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.id_apply, sub_eq_zero]

/-- The intersection of the $+i$-eigenspace of `𝓙` with `ℂ ⊗[ℝ] V*`. -/
@[expose] noncomputable def cotangentIntersection (𝓙 : LinearGeneralizedComplexStructure V) :
    Submodule ℂ (ℂ ⊗[ℝ] (V × Module.Dual ℝ V)) :=
  𝓙.complexPlusIEigenspace ⊓
    LinearMap.range ((LinearMap.inr ℝ V (Module.Dual ℝ V)).baseChange ℂ)

lemma cotangentIntersection_def (𝓙 : LinearGeneralizedComplexStructure V) :
    𝓙.cotangentIntersection = 𝓙.complexPlusIEigenspace ⊓
      LinearMap.range ((LinearMap.inr ℝ V (Module.Dual ℝ V)).baseChange ℂ) := rfl

/-- The complex dimension of `cotangentIntersection 𝓙` equals the type of `𝓙`. -/
theorem finrank_cotangentIntersection_eq_type (𝓙 : LinearGeneralizedComplexStructure V) :
    Module.finrank ℂ 𝓙.cotangentIntersection = 𝓙.type := by
  let J := 𝓙.kerAlmostComplexStructure; let := J.complexModule
  have htower := J.complexModule_isScalarTower
  let inrC := (LinearMap.inr ℝ V (Module.Dual ℝ V)).baseChange ℂ
  let Φ_fun : LinearMap.ker 𝓙.anchorCotangent → 𝓙.cotangentIntersection := fun α ↦
    ⟨inrC (1 ⊗ₜ[ℝ] α.val + Complex.I ⊗ₜ[ℝ] (-(J α).val)), Submodule.mem_inf.mpr ⟨by
      simp only [inrC, map_add, LinearMap.baseChange_tmul, LinearMap.inr_apply,
        mem_complexPlusIEigenspace_iff, smul_add, TensorProduct.smul_tmul', smul_eq_mul, mul_one,
        Complex.I_mul_I]
      have h1 : 𝓙.toLinearMap ((0 : V), α.val) = ((0 : V), (J α).val) :=
        Prod.ext (LinearMap.mem_ker.mp α.property) rfl
      have h2 : 𝓙.toLinearMap ((0 : V), -(J α).val) = ((0 : V), α.val) := by
        have hneg : ((0 : V), -(J α).val) = -((0 : V), (J α).val) := by ext <;> simp
        have hJ2 : (J (J α)).val = -α.val := congrArg Subtype.val (J.apply_apply α)
        refine Prod.ext (by simpa using LinearMap.mem_ker.mp (-(J α)).property) ?_
        rw [hneg, 𝓙.toLinearMap.map_neg, Prod.snd_neg]
        change -(J (J α)).val = α.val; rw [hJ2, neg_neg]
      have hneg1 : (-1 : ℂ) ⊗ₜ[ℝ] ((0 : V), -(J α).val) = (1 : ℂ) ⊗ₜ[ℝ] ((0 : V), (J α).val) := by
        rw [TensorProduct.neg_tmul, ← TensorProduct.tmul_neg]; congr 1; ext <;> simp
      rw [h1, h2, hneg1, add_comm], ⟨1 ⊗ₜ[ℝ] α.val + Complex.I ⊗ₜ[ℝ] (-(J α).val), rfl⟩⟩⟩
  let Φ : LinearMap.ker 𝓙.anchorCotangent →ₗ[ℂ] 𝓙.cotangentIntersection :=
    { toFun := Φ_fun
      map_add' := fun α β ↦ Subtype.ext <| by
        change inrC _ = inrC _ + inrC _; rw [← map_add]; congr 1
        rw [Submodule.coe_add, J.apply_add, Submodule.coe_add, neg_add, TensorProduct.tmul_add,
          TensorProduct.tmul_add]; abel
      map_smul' := fun z α ↦ Subtype.ext <| by
        change inrC _ = z • inrC _; rw [← map_smul, TauCeti.smul_one_tmul_add_I_tmul]
        have hzα : (z • α).val = z.re • α.val + z.im • (J α).val := by
          rw [J.complexModule_smul_def z α]; rfl
        have hzJα : (J (z • α)).val = z.re • (J α).val - z.im • α.val := by
          rw [J.complexModule_smul_def z α, J.apply_add, J.apply_smul, J.apply_smul, J.apply_apply]
          change z.re • (J α).val + z.im • (-α.val) = z.re • (J α).val - z.im • α.val; module
        congr 1; congr 1
        · congr 1; rw [hzα]; ext x; simp [smul_eq_mul]
        · congr 1; rw [hzJα]; ext x; simp [smul_eq_mul]; ring }
  have hΦ_bij : Function.Bijective Φ := ⟨fun α β h ↦ by
      have h' := congrArg Subtype.val h; change inrC _ = inrC _ at h'
      simp only [inrC, map_add, LinearMap.baseChange_tmul, LinearMap.inr_apply,
        TauCeti.one_tmul_add_I_tmul_inj] at h'
      exact Subtype.ext (congrArg Prod.snd h'.1), fun ⟨z, hz⟩ ↦ by
      rw [cotangentIntersection_def, Submodule.mem_inf, mem_complexPlusIEigenspace_iff,
        LinearMap.mem_range] at hz
      rcases hz with ⟨heig, ⟨w, rfl⟩⟩; obtain ⟨α, β, rfl⟩ := TauCeti.exists_one_tmul_add_I_tmul w
      simp only [map_add, LinearMap.baseChange_tmul, LinearMap.inr_apply,
        TauCeti.I_smul_one_tmul_add_I_tmul, TauCeti.one_tmul_add_I_tmul_inj] at heig
      have hα : α ∈ LinearMap.ker 𝓙.anchorCotangent := by
        rw [LinearMap.mem_ker, anchorCotangent_apply]; simpa using congrArg Prod.fst heig.1
      have hβ : β = -(J ⟨α, hα⟩).val := by
        have h2 : (J ⟨α, hα⟩).val = -β := congrArg Prod.snd heig.1; rw [← neg_neg β, ← h2]
      exact ⟨⟨α, hα⟩, Subtype.ext (by
        change inrC (1 ⊗ₜ[ℝ] α + Complex.I ⊗ₜ[ℝ] (-(J ⟨α, hα⟩).val)) =
          inrC (1 ⊗ₜ[ℝ] α + Complex.I ⊗ₜ[ℝ] β); rw [hβ])⟩⟩
  have hfin := (LinearEquiv.ofBijective Φ hΦ_bij).finrank_eq
  have hreal := J.finrank_real_eq_two_mul_complexFinrank
  have htwo := 𝓙.two_mul_type_eq_finrank_ker; rw [J.complexFinrank_def] at hreal; omega

end EmbeddingsAndType

end LinearGeneralizedComplexStructure

/-- Every real vector space admitting an almost complex structure has even `finrank` over `ℝ`. -/
theorem even_finrank_of_almostComplexStructure {W : Type*} [AddCommGroup W] [Module ℝ W]
    (J : AlmostComplexStructure W) : Even (Module.finrank ℝ W) :=
  J.even_finrank_real

section Witnesses

/-- The standard symplectic form on `ℝ × ℝ`, defined as `TauCeti.stdSymplecticForm (V := ℝ)`. -/
@[expose] noncomputable def stdSymplecticTwo : SymplecticForm (ℝ × ℝ) := stdSymplecticForm

@[simp] lemma stdSymplecticTwo_apply (u v : ℝ × ℝ) :
    stdSymplecticTwo u v = u.1 * v.2 - u.2 * v.1 := by simp [stdSymplecticTwo, mul_comm]

/-- The standard almost complex structure on `ℝ × ℝ`, sending `(x, y) ↦ (-y, x)`. -/
@[expose] def stdAlmostComplexTwo : AlmostComplexStructure (ℝ × ℝ) :=
  AlmostComplexStructure.product ℝ

@[simp] lemma stdAlmostComplexTwo_apply (v : ℝ × ℝ) : stdAlmostComplexTwo v = (-v.2, v.1) := rfl

/-- On `ℝ × ℝ`, the symplectic generalized complex structure has type `0`. -/
theorem type_ofSymplectic_stdSymplecticTwo :
    (LinearGeneralizedComplexStructure.ofSymplectic stdSymplecticTwo).type = 0 :=
  LinearGeneralizedComplexStructure.type_ofSymplectic stdSymplecticTwo

/-- On `ℝ × ℝ`, the complex generalized complex structure has type `1`. -/
theorem type_ofAlmostComplex_stdAlmostComplexTwo :
    (LinearGeneralizedComplexStructure.ofAlmostComplex stdAlmostComplexTwo).type = 1 := by
  rw [LinearGeneralizedComplexStructure.type_ofAlmostComplex]; simp [Module.finrank_prod]

/-- On `(ℝ × ℝ) × (ℝ × ℝ)`, the direct sum of two symplectic structures has type `0`. -/
theorem type_directSum_symplectic_symplectic :
    ((LinearGeneralizedComplexStructure.ofSymplectic stdSymplecticTwo).directSum
      (LinearGeneralizedComplexStructure.ofSymplectic stdSymplecticTwo)).type = 0 := by
  rw [LinearGeneralizedComplexStructure.type_directSum, type_ofSymplectic_stdSymplecticTwo]

/-- On `(ℝ × ℝ) × (ℝ × ℝ)`, the direct sum of a complex structure and a symplectic structure has
type `1` (in particular neither `0` nor `2`). -/
theorem type_directSum_almostComplex_symplectic :
    let 𝓙 := (LinearGeneralizedComplexStructure.ofAlmostComplex stdAlmostComplexTwo).directSum
      (LinearGeneralizedComplexStructure.ofSymplectic stdSymplecticTwo)
    𝓙.type = 1 ∧ 𝓙.type ≠ 0 ∧ 𝓙.type ≠ 2 := by
  intro 𝓙
  have h : 𝓙.type = 1 := by
    rw [LinearGeneralizedComplexStructure.type_directSum,
      type_ofAlmostComplex_stdAlmostComplexTwo, type_ofSymplectic_stdSymplecticTwo]
  exact ⟨h, by omega, by omega⟩

/-- On `(ℝ × ℝ) × (ℝ × ℝ)`, the direct sum of two complex structures has type `2`. -/
theorem type_directSum_almostComplex_almostComplex :
    ((LinearGeneralizedComplexStructure.ofAlmostComplex stdAlmostComplexTwo).directSum
      (LinearGeneralizedComplexStructure.ofAlmostComplex stdAlmostComplexTwo)).type = 2 := by
  rw [LinearGeneralizedComplexStructure.type_directSum, type_ofAlmostComplex_stdAlmostComplexTwo]

end Witnesses

end PaperLib
