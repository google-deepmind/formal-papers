module

public import PaperLib.Algebra.Quaternion.DualQuaternion
public import Mathlib.GroupTheory.SemidirectProduct

/-!
# Rigid-Body Screw Actions and Semidirect-Product Structure of Unit Dual Quaternions

This module develops the twisted adjoint rigid-screw action of unit dual quaternions on pure
quaternions and the explicit semidirect-product decomposition over a commutative ring `R`, building
on `PaperLib.Algebra.Quaternion.DualQuaternion`:

1. **Affine point embedding and rigid-screw action (`QuaternionAlgebra.pointEmbed`,
   `QuaternionAlgebra.screwTranslation`, `QuaternionAlgebra.screwAct`)**:
   embedding pure vectors `v ∈ ker reₗ` as `1 + ε v` into `ℍ[R[ε],inl a,0,inl b]`, twisted
   conjugation `q * (1 + ε v) * screwStarTwoParams q = 1 + ε (q ▷ v)` where
   `q ▷ v = p * v * star p + (d * star p - p * star d)`, canonical `MulAction` of
   `unitary ℍ[R[ε],inl a,0,inl b]` on `ker (reₗ a 0 b)`, and preservation of the quadratic distance
   `pureNormForm a b (u - v)`.
2. **Semidirect-product isomorphism when `Invertible (2 : R)` (`QuaternionAlgebra.screwParamEquiv`,
   `QuaternionAlgebra.screwSemidirectMulEquiv`)**:
   unitary conjugation automorphisms `QuaternionAlgebra.unitaryConjLinearEquiv` and
   `QuaternionAlgebra.unitaryConjAut`, explicit bijection `(p, t) ↦ p + (1/2) ε t p` with inverse
   `p + ε d ↦ (p, 2 • (d * star p))`, action formula `Υ(p, t) ▷ v = p * v * star p + t`, and group
   isomorphism `(Multiplicative (ker reₗ) ⋊[unitaryConjAut a b] unitary ℍ[R,a,b]) ≃*
   unitary ℍ[R[ε],inl a,0,inl b]`.

## Main declarations

- `QuaternionAlgebra.pointEmbed`, `QuaternionAlgebra.screwTranslation`,
  `QuaternionAlgebra.screwAct`, `QuaternionAlgebra.instMulActionUnitaryDualQuaternionKerReₗ`.
- `QuaternionAlgebra.coe_screwAct_sub`, `QuaternionAlgebra.pureNormForm_screwAct_sub`.
- `QuaternionAlgebra.unitaryConjLinearEquiv`, `QuaternionAlgebra.unitaryConjAut`.
- `QuaternionAlgebra.mem_unitary_dualQuaternionTwoParams_iff_two_mul_snd_mul_star_mem_ker`,
  `QuaternionAlgebra.screwParamEquiv`, `QuaternionAlgebra.screwAct_screwParamEquiv`,
  `QuaternionAlgebra.screwParamEquiv_mul`, `QuaternionAlgebra.screwSemidirectMulEquiv`.
- `QuaternionAlgebra.screwAct_nontrivial_rat_witness`.
-/

public section

open TrivSqZeroExt DualNumber QuadraticMap Multiplicative
open scoped Quaternion

namespace QuaternionAlgebra

variable {R : Type*} [CommRing R]

/-! ### 1. Affine point embedding and twisted adjoint rigid-screw action -/

section ScrewAction

private theorem conj_mem_ker_reₗ {a b : R} (p : ℍ[R,a,b]) {v : ℍ[R,a,b]}
    (hv : v ∈ LinearMap.ker (reₗ a (0 : R) b)) :
    p * v * star p ∈ LinearMap.ker (reₗ a (0 : R) b) := by
  change (p * v * star p).re = 0
  have hv0 : v.re = 0 := hv
  calc (p * v * star p).re
      = (p * (v * star p)).re := by rw [mul_assoc]
    _ = ((v * star p) * p).re := re_mul_comm a b p (v * star p)
    _ = (v * (star p * p)).re := by rw [mul_assoc]
    _ = 0 := by rw [star_mul_self, mul_coe_eq_smul, re_smul, hv0, smul_zero]

private theorem snd_mul_star_sub_mem_ker_reₗ {a b : R} (p d : ℍ[R,a,b]) :
    d * star p - p * star d ∈ LinearMap.ker (reₗ a (0 : R) b) := by
  change (d * star p - p * star d).re = 0
  have hs : p * star d = star (d * star p) := by simp
  rw [hs]
  simp only [re_sub, re_star, zero_mul, add_zero, sub_self]

/-- Affine embedding `v ↦ 1 + ε v` of pure quaternions `LinearMap.ker (reₗ a (0 : R) b)` into
`ℍ[R[ε],inl a,0,inl b]`. -/
def pointEmbed (a b : R) (v : LinearMap.ker (reₗ a (0 : R) b)) : ℍ[R[ε],inl a,0,inl b] :=
  (dualNumberEquivTwoParams a b).symm (1 + inr (v : ℍ[R,a,b]))

/-- Explicit definition of `QuaternionAlgebra.pointEmbed`. -/
theorem pointEmbed_def (a b : R) (v : LinearMap.ker (reₗ a (0 : R) b)) :
    pointEmbed a b v = (dualNumberEquivTwoParams a b).symm (1 + inr (v : ℍ[R,a,b])) := by rfl

/-- Under `dualNumberEquivTwoParams`, `pointEmbed a b v` equals `1 + inr (v : ℍ[R,a,b])`. -/
@[simp, grind =] theorem dualNumberEquivTwoParams_pointEmbed {a b : R}
    (v : LinearMap.ker (reₗ a (0 : R) b)) :
    dualNumberEquivTwoParams a b (pointEmbed a b v) = 1 + inr (v : ℍ[R,a,b]) :=
  (dualNumberEquivTwoParams a b).apply_symm_apply _

/-- Primal quaternion part of `pointEmbed a b v` is `1`. -/
@[grind =] theorem fst_dualNumberEquivTwoParams_pointEmbed {a b : R}
    (v : LinearMap.ker (reₗ a (0 : R) b)) :
    (dualNumberEquivTwoParams a b (pointEmbed a b v)).fst = 1 := by
  rw [dualNumberEquivTwoParams_pointEmbed]; simp

/-- Dual quaternion part of `pointEmbed a b v` is `(v : ℍ[R,a,b])`. -/
@[grind =] theorem snd_dualNumberEquivTwoParams_pointEmbed {a b : R}
    (v : LinearMap.ker (reₗ a (0 : R) b)) :
    (dualNumberEquivTwoParams a b (pointEmbed a b v)).snd = (v : ℍ[R,a,b]) := by
  rw [dualNumberEquivTwoParams_pointEmbed]; simp

/-- `QuaternionAlgebra.pointEmbed a b` is injective. -/
theorem pointEmbed_injective (a b : R) : Function.Injective (pointEmbed a b) := by
  intro u v huv
  ext1
  have h := congrArg (fun q ↦ (dualNumberEquivTwoParams a b q).snd) huv
  simpa only [snd_dualNumberEquivTwoParams_pointEmbed] using h

/-- Pure translation component `d * star p - p * star d ∈ ker reₗ` of a unit dual quaternion
`q = p + ε d ∈ unitary ℍ[R[ε],inl a,0,inl b]`. -/
def screwTranslation (a b : R) (q : unitary ℍ[R[ε],inl a,0,inl b]) :
    LinearMap.ker (reₗ a (0 : R) b) :=
  ⟨(dualNumberEquivTwoParams a b q.val).snd * star (dualNumberEquivTwoParams a b q.val).fst -
      (dualNumberEquivTwoParams a b q.val).fst * star (dualNumberEquivTwoParams a b q.val).snd,
    snd_mul_star_sub_mem_ker_reₗ _ _⟩

/-- Underlying quaternion value of `QuaternionAlgebra.screwTranslation a b q`. -/
@[simp, grind =] theorem coe_screwTranslation {a b : R} (q : unitary ℍ[R[ε],inl a,0,inl b]) :
    (screwTranslation a b q : ℍ[R,a,b]) =
      (dualNumberEquivTwoParams a b q.val).snd * star (dualNumberEquivTwoParams a b q.val).fst -
        (dualNumberEquivTwoParams a b q.val).fst *
          star (dualNumberEquivTwoParams a b q.val).snd := by rfl

/-- Twisted adjoint rigid-screw action `q ▷ v = p * v * star p + (d * star p - p * star d)` of
`unitary ℍ[R[ε],inl a,0,inl b]` on the pure quaternions `LinearMap.ker (reₗ a (0 : R) b)`. -/
def screwAct (a b : R) (q : unitary ℍ[R[ε],inl a,0,inl b])
    (v : LinearMap.ker (reₗ a (0 : R) b)) : LinearMap.ker (reₗ a (0 : R) b) :=
  ⟨(dualNumberEquivTwoParams a b q.val).fst * (v : ℍ[R,a,b]) *
      star (dualNumberEquivTwoParams a b q.val).fst + (screwTranslation a b q : ℍ[R,a,b]),
    Submodule.add_mem _ (conj_mem_ker_reₗ _ v.property) (screwTranslation a b q).property⟩

/-- Underlying quaternion value of `QuaternionAlgebra.screwAct a b q v`. -/
@[simp, grind =] theorem coe_screwAct {a b : R} (q : unitary ℍ[R[ε],inl a,0,inl b])
    (v : LinearMap.ker (reₗ a (0 : R) b)) :
    (screwAct a b q v : ℍ[R,a,b]) =
      (dualNumberEquivTwoParams a b q.val).fst * (v : ℍ[R,a,b]) *
        star (dualNumberEquivTwoParams a b q.val).fst + (screwTranslation a b q : ℍ[R,a,b]) := by
  rfl

/-- Under `dualNumberEquivTwoParams`, twisted conjugation `q * (1 + ε v) * screwStar q` equals
`1 + ε (q ▷ v)`. -/
theorem dualNumberEquivTwoParams_mul_pointEmbed_mul_screwStarTwoParams {a b : R}
    (q : unitary ℍ[R[ε],inl a,0,inl b]) (v : LinearMap.ker (reₗ a (0 : R) b)) :
    dualNumberEquivTwoParams a b (q.val * pointEmbed a b v * screwStarTwoParams a b q.val) =
      1 + inr (screwAct a b q v : ℍ[R,a,b]) := by
  have hp : (dualNumberEquivTwoParams a b q.val).fst *
      star (dualNumberEquivTwoParams a b q.val).fst = 1 :=
    Unitary.mul_star_self_of_mem ((mem_unitary_dualQuaternionTwoParams_iff q.val).mp q.prop).1
  ext1
  · rw [map_mul, map_mul, fst_mul, fst_mul, fst_dualNumberEquivTwoParams_pointEmbed,
      fst_dualNumberEquivTwoParams_screwStarTwoParams, mul_one, hp]
    simp
  · rw [map_mul, DualNumber.snd_mul, map_mul, fst_mul, DualNumber.snd_mul,
      fst_dualNumberEquivTwoParams_pointEmbed, snd_dualNumberEquivTwoParams_pointEmbed,
      fst_dualNumberEquivTwoParams_screwStarTwoParams,
      snd_dualNumberEquivTwoParams_screwStarTwoParams]
    simp only [mul_one, mul_neg, add_mul, snd_add, snd_one, snd_inr, zero_add, coe_screwAct,
      coe_screwTranslation]
    abel

/-- Twisted conjugation compatibility `q * pointEmbed v * screwStar q = pointEmbed (q ▷ v)`. -/
theorem pointEmbed_screwAct {a b : R} (q : unitary ℍ[R[ε],inl a,0,inl b])
    (v : LinearMap.ker (reₗ a (0 : R) b)) :
    q.val * pointEmbed a b v * screwStarTwoParams a b q.val =
      pointEmbed a b (screwAct a b q v) := by
  apply (dualNumberEquivTwoParams a b).injective
  rw [dualNumberEquivTwoParams_mul_pointEmbed_mul_screwStarTwoParams,
    dualNumberEquivTwoParams_pointEmbed]

/-- Identity law `1 ▷ v = v` of the rigid-screw action. -/
@[simp, grind =] theorem screwAct_one {a b : R} (v : LinearMap.ker (reₗ a (0 : R) b)) :
    screwAct a b 1 v = v := by
  apply pointEmbed_injective a b
  have h1 := pointEmbed_screwAct (1 : unitary ℍ[R[ε],inl a,0,inl b]) v
  have hc1 : ((1 : unitary ℍ[R[ε],inl a,0,inl b]) : ℍ[R[ε],inl a,0,inl b]) = 1 := rfl
  rw [hc1, screwStarTwoParams_one, one_mul, mul_one] at h1
  exact h1.symm

/-- Associativity `(q₁ * q₂) ▷ v = q₁ ▷ (q₂ ▷ v)` of the rigid-screw action. -/
theorem screwAct_mul {a b : R} (q₁ q₂ : unitary ℍ[R[ε],inl a,0,inl b])
    (v : LinearMap.ker (reₗ a (0 : R) b)) :
    screwAct a b (q₁ * q₂) v = screwAct a b q₁ (screwAct a b q₂ v) := by
  apply pointEmbed_injective a b
  have hcm : ((q₁ * q₂ : unitary ℍ[R[ε],inl a,0,inl b]) : ℍ[R[ε],inl a,0,inl b]) =
      q₁.val * q₂.val := rfl
  have h1 := (pointEmbed_screwAct (q₁ * q₂) v).symm
  rw [hcm, screwStarTwoParams_mul] at h1
  calc pointEmbed a b (screwAct a b (q₁ * q₂) v)
      = (q₁.val * q₂.val) * pointEmbed a b v *
          (screwStarTwoParams a b q₂.val * screwStarTwoParams a b q₁.val) := h1
    _ = q₁.val * (q₂.val * pointEmbed a b v * screwStarTwoParams a b q₂.val) *
          screwStarTwoParams a b q₁.val := by simp only [mul_assoc]
    _ = pointEmbed a b (screwAct a b q₁ (screwAct a b q₂ v)) := by
        rw [pointEmbed_screwAct, pointEmbed_screwAct]

/-- Canonical `MulAction` of `unitary ℍ[R[ε],inl a,0,inl b]` on the pure quaternions
`LinearMap.ker (reₗ a (0 : R) b)` via `QuaternionAlgebra.screwAct`. -/
instance instMulActionUnitaryDualQuaternionKerReₗ (a b : R) :
    MulAction (unitary ℍ[R[ε],inl a,0,inl b]) (LinearMap.ker (reₗ a (0 : R) b)) where
  smul := screwAct a b
  one_smul := screwAct_one
  mul_smul := screwAct_mul

/-- Affine difference formula `q ▷ u - q ▷ v = p * (u - v) * star p`. -/
@[grind =] theorem coe_screwAct_sub {a b : R} (q : unitary ℍ[R[ε],inl a,0,inl b])
    (u v : LinearMap.ker (reₗ a (0 : R) b)) :
    ((screwAct a b q u - screwAct a b q v : LinearMap.ker (reₗ a (0 : R) b)) : ℍ[R,a,b]) =
      (dualNumberEquivTwoParams a b q.val).fst * ((u : ℍ[R,a,b]) - v) *
        star (dualNumberEquivTwoParams a b q.val).fst := by
  simp only [Submodule.coe_sub, coe_screwAct, add_sub_add_right_eq_sub, mul_sub, sub_mul]

/-- The rigid-screw action preserves the quadratic distance `pureNormForm a b (u - v)`. -/
@[grind =] theorem pureNormForm_screwAct_sub {a b : R}
    (q : unitary ℍ[R[ε],inl a,0,inl b]) (u v : LinearMap.ker (reₗ a (0 : R) b)) :
    pureNormForm a b (screwAct a b q u - screwAct a b q v) = pureNormForm a b (u - v) := by
  have hp : normForm a 0 b (dualNumberEquivTwoParams a b q.val).fst = 1 :=
    (mem_unitary_iff_normForm_eq_one a 0 b _).mp
      ((mem_unitary_dualQuaternionTwoParams_iff q.val).mp q.prop).1
  rw [pureNormForm_apply, coe_screwAct_sub, normForm_mul, normForm_mul, normForm_star, hp,
    one_mul, mul_one, ← Submodule.coe_sub, ← pureNormForm_apply]

/-! ### 2. Unitary conjugation automorphisms and semidirect-product isomorphism -/

/-- Adjoint `R`-linear automorphism `v ↦ p * v * star p` of `LinearMap.ker (reₗ a (0 : R) b)`
associated to `p ∈ unitary ℍ[R,a,b]`. -/
def unitaryConjLinearEquiv (a b : R) (p : unitary ℍ[R,a,b]) :
    LinearMap.ker (reₗ a (0 : R) b) ≃ₗ[R] LinearMap.ker (reₗ a (0 : R) b) where
  toFun v := ⟨p.val * v.val * star p.val, conj_mem_ker_reₗ p.val v.property⟩
  invFun v := ⟨star p.val * v.val * p.val,
    by simpa only [star_star] using conj_mem_ker_reₗ (star p.val) v.property⟩
  left_inv v := by
    apply Subtype.ext
    have hp : star p.val * p.val = 1 := Unitary.star_mul_self_of_mem p.prop
    calc star p.val * (p.val * v.val * star p.val) * p.val
        = (star p.val * p.val) * v.val * (star p.val * p.val) := by simp only [mul_assoc]
      _ = v.val := by rw [hp, one_mul, mul_one]
  right_inv v := by
    apply Subtype.ext
    have hp : p.val * star p.val = 1 := Unitary.mul_star_self_of_mem p.prop
    calc p.val * (star p.val * v.val * p.val) * star p.val
        = (p.val * star p.val) * v.val * (p.val * star p.val) := by simp only [mul_assoc]
      _ = v.val := by rw [hp, one_mul, mul_one]
  map_add' u v := Subtype.ext (by simp only [Submodule.coe_add, mul_add, add_mul])
  map_smul' r v := Subtype.ext
    (by simp only [SetLike.val_smul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
      RingHom.id_apply])

/-- Underlying quaternion formula `p * v * star p` for `unitaryConjLinearEquiv a b p v`. -/
@[simp, grind =] theorem coe_unitaryConjLinearEquiv {a b : R} (p : unitary ℍ[R,a,b])
    (v : LinearMap.ker (reₗ a (0 : R) b)) :
    (unitaryConjLinearEquiv a b p v : ℍ[R,a,b]) = p.val * v.val * star p.val := by rfl

/-- Unitary conjugation by `1` acts as the identity on pure quaternions. -/
@[simp, grind =] theorem unitaryConjLinearEquiv_one {a b : R}
    (v : LinearMap.ker (reₗ a (0 : R) b)) :
    unitaryConjLinearEquiv a b 1 v = v := by
  apply Subtype.ext
  have h1 : (1 : unitary ℍ[R,a,b]).val = 1 := rfl
  rw [coe_unitaryConjLinearEquiv, h1, star_one, one_mul, mul_one]

/-- Unitary conjugation by a product `p₁ * p₂` is the composite of the individual conjugations. -/
@[simp, grind =] theorem unitaryConjLinearEquiv_mul {a b : R} (p₁ p₂ : unitary ℍ[R,a,b])
    (v : LinearMap.ker (reₗ a (0 : R) b)) :
    unitaryConjLinearEquiv a b (p₁ * p₂) v =
      unitaryConjLinearEquiv a b p₁ (unitaryConjLinearEquiv a b p₂ v) := by
  apply Subtype.ext
  have hm : (p₁ * p₂).val = p₁.val * p₂.val := rfl
  rw [coe_unitaryConjLinearEquiv, coe_unitaryConjLinearEquiv, coe_unitaryConjLinearEquiv, hm,
    star_mul]
  simp only [mul_assoc]

/-- Group homomorphism from `unitary ℍ[R,a,b]` into `MulAut (Multiplicative (ker reₗ))` inducing
the semidirect product `Multiplicative (ker reₗ) ⋊[unitaryConjAut a b] unitary ℍ[R,a,b]`. -/
def unitaryConjAut (a b : R) :
    unitary ℍ[R,a,b] →* MulAut (Multiplicative (LinearMap.ker (reₗ a (0 : R) b))) where
  toFun p :=
    { toFun := fun v ↦ ofAdd (unitaryConjLinearEquiv a b p (toAdd v))
      invFun := fun v ↦ ofAdd ((unitaryConjLinearEquiv a b p).symm (toAdd v))
      left_inv := fun v ↦ by simp
      right_inv := fun v ↦ by simp
      map_mul' := fun u v ↦ by rw [toAdd_mul, map_add, ofAdd_add] }
  map_one' := by
    apply MulEquiv.ext; intro v; apply toAdd.injective; simp
  map_mul' p₁ p₂ := by
    apply MulEquiv.ext; intro v; apply toAdd.injective; simp [MulAut.mul_apply]

/-- Evaluation formula for `QuaternionAlgebra.unitaryConjAut` on `Multiplicative (ker reₗ)`. -/
@[simp, grind =] theorem toAdd_unitaryConjAut {a b : R} (p : unitary ℍ[R,a,b])
    (v : Multiplicative (LinearMap.ker (reₗ a (0 : R) b))) :
    toAdd (unitaryConjAut a b p v) = unitaryConjLinearEquiv a b p (toAdd v) := by rfl

private theorem polar_eq_re_two_smul_snd_mul_star {a b : R} (p d : ℍ[R,a,b]) :
    polar (normForm a 0 b) p d = ((2 : R) • (d * star p)).re := by
  have hs : p * star d = star (d * star p) := by simp
  rw [polar_normForm, hs]
  simp only [re_add, re_star, zero_mul, add_zero, re_smul, smul_eq_mul, two_mul]

/-- Characterization of unit dual quaternions on `ℍ[R[ε],inl a,0,inl b]` via purity of
`2 • (d * star p)`. -/
theorem mem_unitary_dualQuaternionTwoParams_iff_two_mul_snd_mul_star_mem_ker
    {a b : R} (q : ℍ[R[ε],inl a,0,inl b]) :
    q ∈ unitary ℍ[R[ε],inl a,0,inl b] ↔
      (dualNumberEquivTwoParams a b q).fst ∈ unitary ℍ[R,a,b] ∧
        (2 : R) • ((dualNumberEquivTwoParams a b q).snd *
          star (dualNumberEquivTwoParams a b q).fst) ∈ LinearMap.ker (reₗ a (0 : R) b) := by
  rw [mem_unitary_dualQuaternionTwoParams_iff, polar_eq_re_two_smul_snd_mul_star]
  rfl

/-- Bijection `(p, t) ↦ p + (1/2) ε t p` between `unitary ℍ[R,a,b] × ker reₗ` and
`unitary ℍ[R[ε],inl a,0,inl b]` when `2` is invertible in `R`, with inverse
`p + ε d ↦ (p, 2 • (d * star p))`. -/
def screwParamEquiv (a b : R) [Invertible (2 : R)] :
    unitary ℍ[R,a,b] × LinearMap.ker (reₗ a (0 : R) b) ≃
      unitary ℍ[R[ε],inl a,0,inl b] where
  toFun pt :=
    ⟨(dualNumberEquivTwoParams a b).symm
        (inl pt.1.val + inr (⅟(2 : R) • (pt.2.val * pt.1.val))),
      by
        rw [mem_unitary_dualQuaternionTwoParams_iff_two_mul_snd_mul_star_mem_ker,
          AlgEquiv.apply_symm_apply]
        have hf : (inl pt.1.val + inr (⅟(2 : R) • (pt.2.val * pt.1.val))).fst = pt.1.val := by simp
        have hs : (inl pt.1.val + inr (⅟(2 : R) • (pt.2.val * pt.1.val))).snd =
            ⅟(2 : R) • (pt.2.val * pt.1.val) := by simp
        have hp1 : pt.1.val * star pt.1.val = 1 := Unitary.mul_star_self_of_mem pt.1.prop
        rw [hf, hs]
        refine ⟨pt.1.property, ?_⟩
        rw [Algebra.smul_mul_assoc, mul_assoc, hp1, mul_one, smul_smul, mul_invOf_self, one_smul]
        exact pt.2.property⟩
  invFun q :=
    (⟨(dualNumberEquivTwoParams a b q.val).fst,
        ((mem_unitary_dualQuaternionTwoParams_iff q.val).mp q.property).1⟩,
      ⟨(2 : R) • ((dualNumberEquivTwoParams a b q.val).snd *
          star (dualNumberEquivTwoParams a b q.val).fst),
        ((mem_unitary_dualQuaternionTwoParams_iff_two_mul_snd_mul_star_mem_ker q.val).mp
            q.property).2⟩)
  left_inv pt := by
    rcases pt with ⟨p, t⟩
    have hp1 : p.val * star p.val = 1 := Unitary.mul_star_self_of_mem p.prop
    refine Prod.ext (Subtype.ext (by simp)) (Subtype.ext ?_)
    change (2 : R) • ((dualNumberEquivTwoParams a b
      ((dualNumberEquivTwoParams a b).symm
        (inl p.val + inr (⅟(2 : R) • (t.val * p.val))))).snd *
      star (dualNumberEquivTwoParams a b
        ((dualNumberEquivTwoParams a b).symm
          (inl p.val + inr (⅟(2 : R) • (t.val * p.val))))).fst) = t.val
    rw [AlgEquiv.apply_symm_apply]
    have hf : (inl p.val + inr (⅟(2 : R) • (t.val * p.val))).fst = p.val := by simp
    have hs : (inl p.val + inr (⅟(2 : R) • (t.val * p.val))).snd =
        ⅟(2 : R) • (t.val * p.val) := by simp
    rw [hf, hs, Algebra.smul_mul_assoc, mul_assoc, hp1, mul_one, smul_smul, mul_invOf_self,
      one_smul]
  right_inv q := by
    apply Subtype.ext
    apply (dualNumberEquivTwoParams a b).injective
    have hp : star (dualNumberEquivTwoParams a b q.val).fst *
        (dualNumberEquivTwoParams a b q.val).fst = 1 :=
      Unitary.star_mul_self_of_mem ((mem_unitary_dualQuaternionTwoParams_iff q.val).mp q.property).1
    rw [AlgEquiv.apply_symm_apply]
    ext1
    · simp
    · simp only [snd_add, snd_inl, snd_inr, zero_add, Algebra.smul_mul_assoc, mul_assoc, hp,
        mul_one, smul_smul, invOf_mul_self, one_smul]

/-- Explicit formula for `QuaternionAlgebra.screwParamEquiv`. -/
theorem screwParamEquiv_def (a b : R) [Invertible (2 : R)]
    (p : unitary ℍ[R,a,b]) (t : LinearMap.ker (reₗ a (0 : R) b)) :
    (screwParamEquiv a b (p, t) : ℍ[R[ε],inl a,0,inl b]) =
      (dualNumberEquivTwoParams a b).symm
        (inl p.val + inr (⅟(2 : R) • (t.val * p.val))) := by rfl

/-- Dual-number expansion `p + (1/2) ε (t * p)` of `screwParamEquiv a b (p, t)`. -/
@[simp, grind =] theorem dualNumberEquivTwoParams_screwParamEquiv {a b : R}
    [Invertible (2 : R)] (p : unitary ℍ[R,a,b]) (t : LinearMap.ker (reₗ a (0 : R) b)) :
    dualNumberEquivTwoParams a b (screwParamEquiv a b (p, t)).val =
      inl p.val + inr (⅟(2 : R) • (t.val * p.val)) :=
  (dualNumberEquivTwoParams a b).apply_symm_apply _

/-- Primal quaternion part of `QuaternionAlgebra.screwParamEquiv a b (p, t)` is `p`. -/
@[grind =] theorem fst_dualNumberEquivTwoParams_screwParamEquiv {a b : R}
    [Invertible (2 : R)] (p : unitary ℍ[R,a,b]) (t : LinearMap.ker (reₗ a (0 : R) b)) :
    (dualNumberEquivTwoParams a b (screwParamEquiv a b (p, t)).val).fst = p.val := by
  rw [screwParamEquiv_def, AlgEquiv.apply_symm_apply]; simp

/-- Dual quaternion part of `QuaternionAlgebra.screwParamEquiv a b (p, t)` is `(1/2) • (t * p)`. -/
@[grind =] theorem snd_dualNumberEquivTwoParams_screwParamEquiv {a b : R}
    [Invertible (2 : R)] (p : unitary ℍ[R,a,b]) (t : LinearMap.ker (reₗ a (0 : R) b)) :
    (dualNumberEquivTwoParams a b (screwParamEquiv a b (p, t)).val).snd =
      ⅟(2 : R) • (t.val * p.val) := by
  rw [screwParamEquiv_def, AlgEquiv.apply_symm_apply]; simp

/-- First (rotational) component of `(QuaternionAlgebra.screwParamEquiv a b).symm q`. -/
@[simp, grind =] theorem fst_screwParamEquiv_symm {a b : R} [Invertible (2 : R)]
    (q : unitary ℍ[R[ε],inl a,0,inl b]) :
    (((screwParamEquiv a b).symm q).1 : ℍ[R,a,b]) =
      (dualNumberEquivTwoParams a b q.val).fst := by rfl

/-- Second (translational) component of `(QuaternionAlgebra.screwParamEquiv a b).symm q`. -/
@[simp, grind =] theorem coe_snd_screwParamEquiv_symm {a b : R} [Invertible (2 : R)]
    (q : unitary ℍ[R[ε],inl a,0,inl b]) :
    (((screwParamEquiv a b).symm q).2 : ℍ[R,a,b]) =
      (2 : R) • ((dualNumberEquivTwoParams a b q.val).snd *
        star (dualNumberEquivTwoParams a b q.val).fst) := by rfl

/-- Under `screwParamEquiv a b (p, t)`, `screwAct` acts as `v ↦ p * v * star p + t`. -/
@[simp, grind =] theorem screwAct_screwParamEquiv {a b : R} [Invertible (2 : R)]
    (p : unitary ℍ[R,a,b]) (t v : LinearMap.ker (reₗ a (0 : R) b)) :
    screwAct a b (screwParamEquiv a b (p, t)) v =
      unitaryConjLinearEquiv a b p v + t := by
  apply Subtype.ext
  have ht : star t.val = -t.val := star_eq_neg_of_re_eq_zero t.property
  have hp1 : p.val * star p.val = 1 := Unitary.mul_star_self_of_mem p.prop
  have hhalf : ⅟(2 : R) + ⅟(2 : R) = 1 := by rw [← mul_two, invOf_mul_self]
  rw [Submodule.coe_add, coe_screwAct, coe_screwTranslation, coe_unitaryConjLinearEquiv,
    fst_dualNumberEquivTwoParams_screwParamEquiv, snd_dualNumberEquivTwoParams_screwParamEquiv]
  congr 1
  have hstar_smul : star (⅟(2 : R) • (t.val * p.val)) = ⅟(2 : R) • star (t.val * p.val) :=
    QuaternionAlgebra.star_smul (⅟(2 : R)) (t.val * p.val)
  rw [Algebra.smul_mul_assoc, mul_assoc, hp1, mul_one, hstar_smul, star_mul, ht, mul_neg,
    smul_neg, mul_neg, sub_neg_eq_add, Algebra.mul_smul_comm, ← mul_assoc, hp1, one_mul,
    ← add_smul, hhalf, one_smul]

/-- Semidirect multiplication law for `QuaternionAlgebra.screwParamEquiv`:
`Υ(p₁, t₁) * Υ(p₂, t₂) = Υ(p₁ * p₂, t₁ + p₁ * t₂ * star p₁)`. -/
theorem screwParamEquiv_mul {a b : R} [Invertible (2 : R)]
    (p₁ p₂ : unitary ℍ[R,a,b]) (t₁ t₂ : LinearMap.ker (reₗ a (0 : R) b)) :
    screwParamEquiv a b (p₁, t₁) * screwParamEquiv a b (p₂, t₂) =
      screwParamEquiv a b (p₁ * p₂, t₁ + unitaryConjLinearEquiv a b p₁ t₂) := by
  apply Subtype.ext
  apply (dualNumberEquivTwoParams a b).injective
  have hp1 : star p₁.val * p₁.val = 1 := Unitary.star_mul_self_of_mem p₁.prop
  have hmul_val : (screwParamEquiv a b (p₁, t₁) * screwParamEquiv a b (p₂, t₂)).val =
      (screwParamEquiv a b (p₁, t₁)).val * (screwParamEquiv a b (p₂, t₂)).val := rfl
  have hp_mul : (p₁ * p₂).val = p₁.val * p₂.val := rfl
  ext1
  · rw [hmul_val, map_mul, fst_mul, fst_dualNumberEquivTwoParams_screwParamEquiv,
      fst_dualNumberEquivTwoParams_screwParamEquiv, fst_dualNumberEquivTwoParams_screwParamEquiv,
      hp_mul]
  · rw [hmul_val, map_mul, DualNumber.snd_mul, fst_dualNumberEquivTwoParams_screwParamEquiv,
      fst_dualNumberEquivTwoParams_screwParamEquiv, snd_dualNumberEquivTwoParams_screwParamEquiv,
      snd_dualNumberEquivTwoParams_screwParamEquiv, snd_dualNumberEquivTwoParams_screwParamEquiv,
      hp_mul, Submodule.coe_add, coe_unitaryConjLinearEquiv, Algebra.mul_smul_comm,
      Algebra.smul_mul_assoc, ← smul_add]
    congr 1
    calc p₁.val * (t₂.val * p₂.val) + t₁.val * p₁.val * p₂.val
        = t₁.val * (p₁.val * p₂.val) + (p₁.val * t₂.val * (star p₁.val * p₁.val)) * p₂.val := by
          rw [hp1, mul_one, add_comm]; simp only [mul_assoc]
      _ = (t₁.val + p₁.val * t₂.val * star p₁.val) * (p₁.val * p₂.val) := by
          rw [add_mul]; simp only [mul_assoc]

/-- Explicit group isomorphism `(Multiplicative (ker reₗ) ⋊ unitary ℍ[R,a,b]) ≃*
unitary ℍ[R[ε],inl a,0,inl b]` when `2` is invertible in `R`. -/
def screwSemidirectMulEquiv (a b : R) [Invertible (2 : R)] :
    (Multiplicative (LinearMap.ker (reₗ a (0 : R) b)) ⋊[unitaryConjAut a b]
      unitary ℍ[R,a,b]) ≃* unitary ℍ[R[ε],inl a,0,inl b] where
  toFun s := screwParamEquiv a b (s.right, toAdd s.left)
  invFun q := ⟨ofAdd ((screwParamEquiv a b).symm q).2, ((screwParamEquiv a b).symm q).1⟩
  left_inv s := by
    have hpt : (screwParamEquiv a b).symm (screwParamEquiv a b (s.right, toAdd s.left)) =
        (s.right, toAdd s.left) := (screwParamEquiv a b).symm_apply_apply _
    refine SemidirectProduct.ext ?_ ?_
    · change ofAdd ((screwParamEquiv a b).symm (screwParamEquiv a b (s.right, toAdd s.left))).2 =
        s.left
      rw [congrArg Prod.snd hpt, ofAdd_toAdd]
    · exact congrArg Prod.fst hpt
  right_inv q := (screwParamEquiv a b).apply_symm_apply q
  map_mul' s₁ s₂ := by
    simp only [SemidirectProduct.mul_right, SemidirectProduct.mul_left, toAdd_mul,
      toAdd_unitaryConjAut, screwParamEquiv_mul]

/-- Evaluation formula for `QuaternionAlgebra.screwSemidirectMulEquiv`. -/
@[simp, grind =] theorem screwSemidirectMulEquiv_apply {a b : R} [Invertible (2 : R)]
    (s : Multiplicative (LinearMap.ker (reₗ a (0 : R) b)) ⋊[unitaryConjAut a b]
      unitary ℍ[R,a,b]) :
    screwSemidirectMulEquiv a b s = screwParamEquiv a b (s.right, toAdd s.left) := by rfl

/-- Translational component of `(QuaternionAlgebra.screwSemidirectMulEquiv a b).symm q`. -/
@[simp, grind =] theorem left_screwSemidirectMulEquiv_symm {a b : R} [Invertible (2 : R)]
    (q : unitary ℍ[R[ε],inl a,0,inl b]) :
    toAdd ((screwSemidirectMulEquiv a b).symm q).left = ((screwParamEquiv a b).symm q).2 := by rfl

/-- Rotational component of `(QuaternionAlgebra.screwSemidirectMulEquiv a b).symm q`. -/
@[simp, grind =] theorem right_screwSemidirectMulEquiv_symm {a b : R} [Invertible (2 : R)]
    (q : unitary ℍ[R[ε],inl a,0,inl b]) :
    ((screwSemidirectMulEquiv a b).symm q).right = ((screwParamEquiv a b).symm q).1 := by rfl

end ScrewAction

/-! ### 3. Domain-authentic `[Nontrivial]` screw-action witness over `ℚ` -/

/-- Active `[Nontrivial]` witness over `ℚ` exercising `screwParamEquiv` and `screwAct`:
the unit quaternion `i ∈ unitary ℍ[ℚ,-1,-1]` and pure translation `2 k ∈ ker reₗ` send the pure
vector `j` to `i * j * (-i) + 2 k = -j + 2 k ≠ j`. -/
theorem screwAct_nontrivial_rat_witness :
    let inv2 : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)
    let p : unitary ℍ[ℚ,(-1 : ℚ),(-1 : ℚ)] :=
      ⟨⟨0, 1, 0, 0⟩, by rw [mem_unitary_iff_normForm_eq_one]; norm_num [normForm_apply_coordinates]⟩
    let t : LinearMap.ker (reₗ (-1 : ℚ) (0 : ℚ) (-1)) := ⟨⟨0, 0, 0, 2⟩, rfl⟩
    let v : LinearMap.ker (reₗ (-1 : ℚ) (0 : ℚ) (-1)) := ⟨⟨0, 0, 1, 0⟩, rfl⟩
    (screwAct (-1 : ℚ) (-1) (@screwParamEquiv ℚ _ (-1) (-1) inv2 (p, t)) v :
        ℍ[ℚ,(-1 : ℚ),(-1 : ℚ)]) = ⟨0, 0, -1, 2⟩ := by
  intro inv2 p t v
  rw [@screwAct_screwParamEquiv ℚ _ (-1) (-1) inv2, Submodule.coe_add, coe_unitaryConjLinearEquiv]
  ext <;> norm_num [p, t, v]

end QuaternionAlgebra
