module

public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Order.Group.End
public import Mathlib.Data.Finset.BooleanAlgebra
public import Mathlib.Data.Finset.Interval
public import Mathlib.GroupTheory.Complement
public import Mathlib.GroupTheory.SemidirectProduct
public import PaperLib.Combinatorics.Enumerative.IncidenceAlgebra.Splitting

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Automorphism Group Decomposition of Incidence Algebras over a Field

This module develops the structure and semidirect product decompositions of the `F`-algebra
automorphism group `Aut(I(X, F))` of the incidence algebra of a locally finite partially ordered
set `X` over a field `F`, following Stanley (1970) and Krylov–Tuganbaev (2023):

1. **Inner automorphisms**: `innerAut`, `innerAutSubgroup` (`In(Aut A)`), `innerOneAutSubgroup`
   (`In₁(Aut A)`), `innerZeroAutSubgroup` (`In₀(Aut A)`), normality of `In(Aut A)` and
   `In₁(Aut A)`, and the semidirect product decomposition `In(Aut A) = In₁(Aut A) ⋊ In₀(Aut A)`.
2. **Multiplicative systems and automorphisms**: `MultiplicativeCocycle` (`{c_{xy} ∈ Fˣ | x < y}`
   with `c_{xz} c_{zy} = c_{xy}`), `multAutSubgroup` (`Mult A`), the group isomorphism
   `MultiplicativeCocycle.toMultAutEquiv : MultiplicativeCocycle Fˣ X ≃* multAutSubgroup F X`, and
   the inclusion `In₀(Aut A) ≤ Mult A`.
3. **Order automorphisms and full semidirect decomposition**: `orderAutEquiv`, `orderAutAntiHom`,
   `orderAutSubgroup` (`Aut_A X`), induced action `inducedPiAutHom` on `X → F`, normality of
   `In(Aut A) ⊔ Mult A`, complementary subgroup proofs `isComplement'_innerOne_mult` and
   `isComplement'_innerMult_order`, explicit `SemidirectProduct` group isomorphisms, and a concrete
   non-vacuity witness on the Boolean diamond `Finset (Fin 2)` over `ℚ`.

## Main declarations

- `IncidenceAlgebra.innerAut`, `IncidenceAlgebra.innerAutSubgroup`,
  `IncidenceAlgebra.innerOneAutSubgroup`, `IncidenceAlgebra.innerZeroAutSubgroup`,
  `IncidenceAlgebra.isComplement'_innerOne_innerZero_in_inner`.
- `IncidenceAlgebra.MultiplicativeCocycle`, `IncidenceAlgebra.multAutSubgroup`,
  `IncidenceAlgebra.MultiplicativeCocycle.toMultAutEquiv`,
  `IncidenceAlgebra.innerZeroAutSubgroup_le_multAutSubgroup`.
- `IncidenceAlgebra.orderAutEquiv`, `IncidenceAlgebra.orderAutAntiHom`,
  `IncidenceAlgebra.orderAutSubgroup`, `IncidenceAlgebra.exists_decomp_of_algEquiv`,
  `IncidenceAlgebra.innerAutSubgroup_sup_multAutSubgroup_normal`,
  `IncidenceAlgebra.isComplement'_innerOne_mult`, `IncidenceAlgebra.isComplement'_innerMult_order`,
  `IncidenceAlgebra.semidirectInnerOneMultEquiv`, `IncidenceAlgebra.semidirectAutEquiv`.

## References

* Piotr Krylov, Askar Tuganbaev, *Incidence Coalgebras: Automorphisms and Derivations*,
  arXiv:2312.05504 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset

namespace IncidenceAlgebra

/-! ### 1. Inner Automorphisms of `I(X, F)` -/

section InnerAutRing

variable {R X : Type*} [CommRing R] [PartialOrder X] [LocallyFiniteOrder X] [DecidableEq X]

/-- The inner automorphism `μ_v(f) = v⁻¹ * f * v` of `I(X, R)` determined by a unit `v`. -/
def innerAut (v : (IncidenceAlgebra R X)ˣ) : IncidenceAlgebra R X ≃ₐ[R] IncidenceAlgebra R X where
  toFun f := (v⁻¹ : (IncidenceAlgebra R X)ˣ) * f * v
  invFun f := v * f * (v⁻¹ : (IncidenceAlgebra R X)ˣ)
  left_inv f := by simp [mul_assoc]
  right_inv f := by simp [mul_assoc]
  map_mul' f g := by simp [mul_assoc]
  map_add' f g := by simp [mul_add, add_mul]
  map_smul' r f := by simp

@[simp, grind =]
theorem innerAut_apply (v : (IncidenceAlgebra R X)ˣ) (f : IncidenceAlgebra R X) :
    innerAut v f = (v⁻¹ : (IncidenceAlgebra R X)ˣ) * f * v := rfl

theorem innerAut_mul (u v : (IncidenceAlgebra R X)ˣ) :
    innerAut (u * v : (IncidenceAlgebra R X)ˣ) = innerAut v * innerAut u := by
  ext f a b
  simp [mul_assoc]

@[simp]
theorem innerAut_one : innerAut (1 : (IncidenceAlgebra R X)ˣ) = 1 := by
  ext f a b
  simp

@[simp]
theorem innerAut_inv (v : (IncidenceAlgebra R X)ˣ) : (innerAut v)⁻¹ = innerAut v⁻¹ := by
  ext f a b
  rfl

end InnerAutRing

section InnerAut

variable (F X : Type*) [Field F] [PartialOrder X] [LocallyFiniteOrder X] [DecidableEq X]

/-- The group `In(Aut A)` of all inner automorphisms of `I(X, F)`. -/
def innerAutSubgroup : Subgroup (IncidenceAlgebra F X ≃ₐ[F] IncidenceAlgebra F X) where
  carrier := {φ | ∃ v : (IncidenceAlgebra F X)ˣ, innerAut v = φ}
  mul_mem' := by
    rintro _ _ ⟨u, rfl⟩ ⟨v, rfl⟩
    exact ⟨v * u, innerAut_mul v u⟩
  one_mem' := ⟨1, innerAut_one⟩
  inv_mem' := by
    rintro _ ⟨v, rfl⟩
    exact ⟨v⁻¹, (innerAut_inv v).symm⟩

@[simp, grind =]
theorem mem_innerAutSubgroup {φ : IncidenceAlgebra F X ≃ₐ[F] IncidenceAlgebra F X} :
    φ ∈ innerAutSubgroup F X ↔ ∃ v : (IncidenceAlgebra F X)ˣ, innerAut v = φ := Iff.rfl

/-- The subgroup `In₁(Aut A)` of inner automorphisms determined by elements `1 + g` (`g ∈ M₁`). -/
def innerOneAutSubgroup : Subgroup (IncidenceAlgebra F X ≃ₐ[F] IncidenceAlgebra F X) where
  carrier := {φ | ∃ v : (IncidenceAlgebra F X)ˣ,
    (v : IncidenceAlgebra F X) - 1 ∈ strictNonUnitalSubalgebra F X ∧ innerAut v = φ}
  mul_mem' := by
    rintro _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
    refine ⟨v * u, ?_, innerAut_mul v u⟩
    intro x
    have hux : (u : IncidenceAlgebra F X) x x = 1 := by
      have := hu x; simp only [sub_apply, one_apply, ↓reduceIte, sub_eq_zero] at this; exact this
    have hvx : (v : IncidenceAlgebra F X) x x = 1 := by
      have := hv x; simp only [sub_apply, one_apply, ↓reduceIte, sub_eq_zero] at this; exact this
    simp [mul_apply, hux, hvx]
  one_mem' := ⟨1, by simp, innerAut_one⟩
  inv_mem' := by
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨v⁻¹, inv_mem_one_add_strictIdeal hv, (innerAut_inv v).symm⟩

@[simp, grind =]
theorem mem_innerOneAutSubgroup {φ : IncidenceAlgebra F X ≃ₐ[F] IncidenceAlgebra F X} :
    φ ∈ innerOneAutSubgroup F X ↔
      ∃ v : (IncidenceAlgebra F X)ˣ,
        (v : IncidenceAlgebra F X) - 1 ∈ strictNonUnitalSubalgebra F X ∧ innerAut v = φ :=
  Iff.rfl

/-- The subgroup `In₀(Aut A)` of inner automorphisms determined by invertible elements of `L₁`. -/
def innerZeroAutSubgroup : Subgroup (IncidenceAlgebra F X ≃ₐ[F] IncidenceAlgebra F X) where
  carrier := {φ | ∃ v : (IncidenceAlgebra F X)ˣ,
    (v : IncidenceAlgebra F X) ∈ diagSubalgebra F X ∧ innerAut v = φ}
  mul_mem' := by
    rintro _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
    exact ⟨v * u, (diagSubalgebra F X).mul_mem hv hu, innerAut_mul v u⟩
  one_mem' := ⟨1, (diagSubalgebra F X).one_mem, innerAut_one⟩
  inv_mem' := by
    rintro _ ⟨v, hv, rfl⟩
    refine ⟨v⁻¹, fun a b hab ↦ ?_, (innerAut_inv v).symm⟩
    have hmul1 : ((v⁻¹ : (IncidenceAlgebra F X)ˣ) : IncidenceAlgebra F X) *
        (v : IncidenceAlgebra F X) = 1 := v.inv_val
    have h := congrArg (fun g : IncidenceAlgebra F X ↦ g a b) hmul1
    simp only [mul_apply, one_apply, hab, ↓reduceIte] at h
    have hsum : ∑ x ∈ Icc a b, ((v⁻¹ : (IncidenceAlgebra F X)ˣ) : IncidenceAlgebra F X) a x *
        (v : IncidenceAlgebra F X) x b =
        ((v⁻¹ : (IncidenceAlgebra F X)ˣ) : IncidenceAlgebra F X) a b *
          (v : IncidenceAlgebra F X) b b := by
      by_cases hle : a ≤ b
      · rw [Finset.sum_eq_single b]
        · intro x _ hxb
          rw [hv x b hxb, mul_zero]
        · intro hnot
          exact (hnot (mem_Icc.mpr ⟨hle, le_rfl⟩)).elim
      · rw [Icc_eq_empty hle, sum_empty]
        have hz : ((v⁻¹ : (IncidenceAlgebra F X)ˣ) : IncidenceAlgebra F X) a b = 0 :=
          apply_eq_zero_of_not_le hle _
        rw [hz, zero_mul]
    rw [hsum] at h
    have hvb : (v : IncidenceAlgebra F X) b b ≠ 0 :=
      (isUnit_iff_forall_diag_ne_zero (v : IncidenceAlgebra F X)).mp v.isUnit b
    exact (mul_eq_zero.mp h).resolve_right hvb

@[simp, grind =]
theorem mem_innerZeroAutSubgroup {φ : IncidenceAlgebra F X ≃ₐ[F] IncidenceAlgebra F X} :
    φ ∈ innerZeroAutSubgroup F X ↔
      ∃ v : (IncidenceAlgebra F X)ˣ,
        (v : IncidenceAlgebra F X) ∈ diagSubalgebra F X ∧ innerAut v = φ :=
  Iff.rfl

theorem innerOneAutSubgroup_le_innerAutSubgroup :
    innerOneAutSubgroup F X ≤ innerAutSubgroup F X := by
  rintro _ ⟨v, _, rfl⟩
  exact ⟨v, rfl⟩

theorem innerZeroAutSubgroup_le_innerAutSubgroup :
    innerZeroAutSubgroup F X ≤ innerAutSubgroup F X := by
  rintro _ ⟨v, _, rfl⟩
  exact ⟨v, rfl⟩

instance innerAutSubgroup_normal : (innerAutSubgroup F X).Normal where
  conj_mem := by
    rintro _ ⟨v, rfl⟩ φ
    let w : (IncidenceAlgebra F X)ˣ := Units.map φ.toRingEquiv.toMonoidHom v
    refine ⟨w, ?_⟩
    ext f a b
    have hinv : ((w⁻¹ : (IncidenceAlgebra F X)ˣ) : IncidenceAlgebra F X) =
        φ ((v⁻¹ : (IncidenceAlgebra F X)ˣ) : IncidenceAlgebra F X) := by
      have hw : w⁻¹ = Units.map φ.toRingEquiv.toMonoidHom v⁻¹ := (map_inv _ v).symm
      rw [hw]
      rfl
    have hwval : (w : IncidenceAlgebra F X) = φ (v : IncidenceAlgebra F X) := rfl
    change ((w⁻¹ : (IncidenceAlgebra F X)ˣ) * f * w) a b =
      φ ((v⁻¹ : (IncidenceAlgebra F X)ˣ) * φ.symm f * v) a b
    rw [hinv, hwval]
    have hmap : φ ((v⁻¹ : (IncidenceAlgebra F X)ˣ) : IncidenceAlgebra F X) * f *
        φ (v : IncidenceAlgebra F X) =
        φ ((v⁻¹ : (IncidenceAlgebra F X)ˣ) * φ.symm f * v) := by
      rw [map_mul, map_mul, φ.apply_symm_apply]
    rw [hmap]

instance innerOneAutSubgroup_normal : (innerOneAutSubgroup F X).Normal where
  conj_mem := by
    rintro _ ⟨v, hv, rfl⟩ φ
    let w : (IncidenceAlgebra F X)ˣ := Units.map φ.toRingEquiv.toMonoidHom v
    refine ⟨w, ?_, ?_⟩
    · have hsub : (w : IncidenceAlgebra F X) - 1 = φ ((v : IncidenceAlgebra F X) - 1) := by
        change φ v - 1 = φ (v - 1)
        rw [map_sub, map_one]
      rw [hsub]
      exact (map_mem_strictNonUnitalSubalgebra_iff φ _).mpr hv
    · ext f a b
      have hinv : ((w⁻¹ : (IncidenceAlgebra F X)ˣ) : IncidenceAlgebra F X) =
          φ ((v⁻¹ : (IncidenceAlgebra F X)ˣ) : IncidenceAlgebra F X) := by
        have hw : w⁻¹ = Units.map φ.toRingEquiv.toMonoidHom v⁻¹ := (map_inv _ v).symm
        rw [hw]
        rfl
      have hwval : (w : IncidenceAlgebra F X) = φ (v : IncidenceAlgebra F X) := rfl
      change ((w⁻¹ : (IncidenceAlgebra F X)ˣ) * f * w) a b =
        φ ((v⁻¹ : (IncidenceAlgebra F X)ˣ) * φ.symm f * v) a b
      rw [hinv, hwval]
      have hmap : φ ((v⁻¹ : (IncidenceAlgebra F X)ˣ) : IncidenceAlgebra F X) * f *
          φ (v : IncidenceAlgebra F X) =
          φ ((v⁻¹ : (IncidenceAlgebra F X)ˣ) * φ.symm f * v) := by
        rw [map_mul, map_mul, φ.apply_symm_apply]
      rw [hmap]

/-- Any element of `In(Aut A)` factors uniquely as `In₁(Aut A) * In₀(Aut A)`. -/
theorem isComplement'_innerOne_innerZero_in_inner :
    (innerOneAutSubgroup F X |>.subgroupOf (innerAutSubgroup F X)).IsComplement'
      (innerZeroAutSubgroup F X |>.subgroupOf (innerAutSubgroup F X)) := by
  apply Subgroup.isComplement'_of_disjoint_and_mul_eq_univ
  · rw [disjoint_iff, Subgroup.eq_bot_iff_forall]
    rintro ⟨φ, hφ⟩ ⟨⟨v₁, hv₁, rfl⟩, ⟨v₀, hv₀, h0⟩⟩
    apply Subtype.ext
    ext f a b
    have hcomm : ∀ g : IncidenceAlgebra F X,
        ((v₁⁻¹ : (IncidenceAlgebra F X)ˣ) : IncidenceAlgebra F X) * g * v₁ =
          ((v₀⁻¹ : (IncidenceAlgebra F X)ˣ) : IncidenceAlgebra F X) * g * v₀ := fun g ↦
      (congrArg (fun ψ : IncidenceAlgebra F X ≃ₐ[F] IncidenceAlgebra F X ↦ ψ g) h0).symm
    have hcent : ∀ g, ((v₀ : IncidenceAlgebra F X) * (v₁⁻¹ : (IncidenceAlgebra F X)ˣ)) * g =
        g * ((v₀ : IncidenceAlgebra F X) * (v₁⁻¹ : (IncidenceAlgebra F X)ˣ)) := by
      intro g
      have hc := hcomm g
      have hc1 := congrArg ((v₀ : IncidenceAlgebra F X) * ·) hc
      have hc2 := congrArg (· * ((v₁⁻¹ : (IncidenceAlgebra F X)ˣ) : IncidenceAlgebra F X)) hc1
      simp only [mul_assoc, Units.mul_inv, mul_one, Units.mul_inv_cancel_left] at hc2
      rw [mul_assoc]
      exact hc2
    let z : IncidenceAlgebra F X :=
      (v₀ : IncidenceAlgebra F X) * (v₁⁻¹ : (IncidenceAlgebra F X)ˣ)
    have hzL : z ∈ diagSubalgebra F X := by
      intro x y hxy
      have hce := congrArg (fun g : IncidenceAlgebra F X ↦ g x y) (hcent (diagUnit F x))
      rw [mul_diagUnit_apply, diagUnit_mul_apply] at hce
      simp only [hxy.symm, ↓reduceIte] at hce
      exact hce.symm
    have hv₁inv_diag : ∀ x, ((v₁⁻¹ : (IncidenceAlgebra F X)ˣ) : IncidenceAlgebra F X) x x = 1 := by
      intro x
      have := inv_mem_one_add_strictIdeal hv₁ x
      simp only [sub_apply, one_apply, ↓reduceIte, sub_eq_zero] at this
      exact this
    have hv₁inv_eq : ∀ x y, x ≠ y →
        ((v₁⁻¹ : (IncidenceAlgebra F X)ˣ) : IncidenceAlgebra F X) x y = 0 := by
      intro x y hxy
      have hzxy := hzL x y hxy
      have hprod : z x y =
          (v₀ : IncidenceAlgebra F X) x x *
            ((v₁⁻¹ : (IncidenceAlgebra F X)ˣ) : IncidenceAlgebra F X) x y := by
        change ((v₀ : IncidenceAlgebra F X) * (v₁⁻¹ : (IncidenceAlgebra F X)ˣ)) x y = _
        rw [mul_apply]
        by_cases hle : x ≤ y
        · rw [Finset.sum_eq_single x]
          · intro w _ hwx
            rw [hv₀ x w hwx.symm, zero_mul]
          · intro hnot
            exact (hnot (mem_Icc.mpr ⟨le_rfl, hle⟩)).elim
        · rw [Icc_eq_empty hle, sum_empty]
          have h00 : ((v₁⁻¹ : (IncidenceAlgebra F X)ˣ) : IncidenceAlgebra F X) x y = 0 :=
            apply_eq_zero_of_not_le hle _
          rw [h00, mul_zero]
      rw [hzxy] at hprod
      have hv₀x : (v₀ : IncidenceAlgebra F X) x x ≠ 0 :=
        (isUnit_iff_forall_diag_ne_zero (v₀ : IncidenceAlgebra F X)).mp v₀.isUnit x
      exact (mul_eq_zero.mp hprod.symm).resolve_left hv₀x
    have hv₁inv_one : (v₁⁻¹ : (IncidenceAlgebra F X)ˣ) = 1 := by
      apply Units.ext
      ext x y _
      by_cases hxy : x = y
      · subst hxy; simp [hv₁inv_diag x]
      · simp [hv₁inv_eq x y hxy, hxy]
    have hv₁_one : v₁ = 1 := inv_inj.mp hv₁inv_one
    subst hv₁_one
    simp
  · rw [Set.eq_univ_iff_forall]
    rintro ⟨φ, v, rfl⟩
    let d : IncidenceAlgebra F X := diagPart (v : IncidenceAlgebra F X)
    have hd_unit : IsUnit d := by
      rw [isUnit_iff_forall_diag_ne_zero]
      intro x
      simpa [d] using (isUnit_iff_forall_diag_ne_zero (v : IncidenceAlgebra F X)).mp v.isUnit x
    let v₀ : (IncidenceAlgebra F X)ˣ := hd_unit.unit
    let v₁ : (IncidenceAlgebra F X)ˣ := v₀⁻¹ * v
    have hv₀_val : (v₀ : IncidenceAlgebra F X) = d := IsUnit.unit_spec hd_unit
    have hv₀_mem : (v₀ : IncidenceAlgebra F X) ∈ diagSubalgebra F X := by
      rw [hv₀_val]
      exact diagPart_mem_diagSubalgebra F X (v : IncidenceAlgebra F X)
    have hv₁_mem : (v₁ : IncidenceAlgebra F X) - 1 ∈ strictNonUnitalSubalgebra F X := by
      intro x
      have h0 : (v₀ : IncidenceAlgebra F X) x x = (v : IncidenceAlgebra F X) x x := by
        simp [hv₀_val, d]
      have hinv : ((v₀⁻¹ : (IncidenceAlgebra F X)ˣ) : IncidenceAlgebra F X) x x =
          ((v : IncidenceAlgebra F X) x x)⁻¹ := by
        have hm1 : ((v₀⁻¹ : (IncidenceAlgebra F X)ˣ) : IncidenceAlgebra F X) *
            (v₀ : IncidenceAlgebra F X) = 1 := v₀.inv_val
        have hm := congrArg (fun g : IncidenceAlgebra F X ↦ g x x) hm1
        simp only [mul_apply, Icc_self, sum_singleton, one_apply, ↓reduceIte, h0] at hm
        exact eq_inv_of_mul_eq_one_left hm
      have hvx : (v : IncidenceAlgebra F X) x x ≠ 0 :=
        (isUnit_iff_forall_diag_ne_zero (v : IncidenceAlgebra F X)).mp v.isUnit x
      simp [v₁, mul_apply, hinv, inv_mul_cancel₀ hvx]
    rw [Set.mem_mul]
    refine ⟨⟨innerAut v₁, ⟨v₁, rfl⟩⟩, ⟨v₁, hv₁_mem, rfl⟩,
      ⟨innerAut v₀, ⟨v₀, rfl⟩⟩, ⟨v₀, hv₀_mem, rfl⟩, ?_⟩
    apply Subtype.ext
    change innerAut v₁ * innerAut v₀ = innerAut v
    rw [← innerAut_mul, show v₀ * v₁ = v by simp [v₁]]

/-- Semidirect product isomorphism `In₁(Aut A) ⋊ In₀(Aut A) ≃* In(Aut A)`. -/
noncomputable def semidirectInnerEquiv :
    let H := (innerOneAutSubgroup F X).subgroupOf (innerAutSubgroup F X)
    let K := (innerZeroAutSubgroup F X).subgroupOf (innerAutSubgroup F X)
    have : H.Normal := Subgroup.normal_subgroupOf
    H ⋊[(H.normalizerMonoidHom).comp (Subgroup.inclusion (H.normalizer_eq_top ▸ le_top))] K ≃*
      innerAutSubgroup F X :=
  have : ((innerOneAutSubgroup F X).subgroupOf (innerAutSubgroup F X)).Normal :=
    Subgroup.normal_subgroupOf
  SemidirectProduct.mulEquivSubgroup (isComplement'_innerOne_innerZero_in_inner F X)

end InnerAut

/-! ### 2. Multiplicative Systems and `Mult(I(X, F))` -/

section Multiplicative

/-- A multiplicative system (1-cocycle) `{c_{xy} ∈ G | x < y}` with values in a commutative group
`G`, satisfying `c_{xz} * c_{zy} = c_{xy}` for `x < z < y`. -/
@[ext]
structure MultiplicativeCocycle (G X : Type*) [CommGroup G] [PartialOrder X] where
  /-- Scalar associated to a strict interval `x < y`. -/
  val : ∀ ⦃x y : X⦄, x < y → G
  /-- Cocycle multiplicativity `c_{xz} * c_{zy} = c_{xy}` for `x < z < y`. -/
  mul_lt : ∀ ⦃x z y : X⦄ (hxz : x < z) (hzy : z < y), val hxz * val hzy = val (hxz.trans hzy)

namespace MultiplicativeCocycle

instance instOne (G X : Type*) [CommGroup G] [PartialOrder X] :
    One (MultiplicativeCocycle G X) where
  one := ⟨fun _ _ _ ↦ 1, fun _ _ _ _ _ ↦ mul_one 1⟩

instance instMul (G X : Type*) [CommGroup G] [PartialOrder X] :
    Mul (MultiplicativeCocycle G X) where
  mul c d := ⟨fun _ _ h ↦ c.val h * d.val h, fun _ _ _ h1 h2 ↦ by
    rw [mul_mul_mul_comm, c.mul_lt, d.mul_lt]⟩

instance instInv (G X : Type*) [CommGroup G] [PartialOrder X] :
    Inv (MultiplicativeCocycle G X) where
  inv c := ⟨fun _ _ h ↦ (c.val h)⁻¹, fun _ _ _ h1 h2 ↦ by
    rw [mul_comm, ← mul_inv_rev, c.mul_lt]⟩

@[simp]
theorem one_val {G X : Type*} [CommGroup G] [PartialOrder X] {x y : X} (h : x < y) :
    (1 : MultiplicativeCocycle G X).val h = 1 := rfl

@[simp]
theorem mul_val {G X : Type*} [CommGroup G] [PartialOrder X] (c d : MultiplicativeCocycle G X)
    {x y : X} (h : x < y) : (c * d).val h = c.val h * d.val h := rfl

@[simp]
theorem inv_val {G X : Type*} [CommGroup G] [PartialOrder X] (c : MultiplicativeCocycle G X)
    {x y : X} (h : x < y) : c⁻¹.val h = (c.val h)⁻¹ := rfl

instance instCommGroup (G X : Type*) [CommGroup G] [PartialOrder X] :
    CommGroup (MultiplicativeCocycle G X) where
  mul_assoc _ _ _ := by ext; exact mul_assoc _ _ _
  one_mul _ := by ext; exact one_mul _
  mul_one _ := by ext; exact mul_one _
  inv_mul_cancel _ := by ext; exact inv_mul_cancel _
  mul_comm _ _ := by ext; exact mul_comm _ _

variable {F X : Type*} [Field F] [PartialOrder X] [DecidableEq X]

/-- Extension of a multiplicative system in `Fˣ` to all `x ≤ y` by setting `c_{xx} = 1`. -/
def evalLE (c : MultiplicativeCocycle Fˣ X) {x y : X} (h : x ≤ y) : F :=
  if heq : x = y then 1 else (c.val (lt_of_le_of_ne h heq) : F)

@[simp]
theorem evalLE_self (c : MultiplicativeCocycle Fˣ X) (x : X) :
    c.evalLE (le_refl x) = 1 := by
  simp [evalLE]

theorem evalLE_of_lt (c : MultiplicativeCocycle Fˣ X) {x y : X} (h : x < y) :
    c.evalLE h.le = (c.val h : F) := by
  simp [evalLE, h.ne]

theorem evalLE_ne_zero (c : MultiplicativeCocycle Fˣ X) {x y : X} (h : x ≤ y) :
    c.evalLE h ≠ 0 := by
  unfold evalLE
  split_ifs
  · exact one_ne_zero
  · exact Units.ne_zero _

theorem evalLE_mul (c : MultiplicativeCocycle Fˣ X) {x z y : X} (hxz : x ≤ z) (hzy : z ≤ y) :
    c.evalLE hxz * c.evalLE hzy = c.evalLE (hxz.trans hzy) := by
  rcases eq_or_lt_of_le hxz with rfl | h1 <;> rcases eq_or_lt_of_le hzy with rfl | h2
  · simp
  · simp [evalLE_of_lt, h2]
  · simp [evalLE_of_lt, h1]
  · simp only [evalLE_of_lt, h1, h2, h1.trans h2]
    exact_mod_cast congrArg Units.val (c.mul_lt h1 h2)

@[simp]
theorem evalLE_one {x y : X} (h : x ≤ y) :
    (1 : MultiplicativeCocycle Fˣ X).evalLE h = 1 := by
  unfold evalLE
  split_ifs <;> simp

theorem evalLE_mul_system (c d : MultiplicativeCocycle Fˣ X) {x y : X} (h : x ≤ y) :
    (c * d).evalLE h = c.evalLE h * d.evalLE h := by
  unfold evalLE
  split_ifs <;> simp

theorem evalLE_inv_mul (c : MultiplicativeCocycle Fˣ X) {x y : X} (h : x ≤ y) :
    c⁻¹.evalLE h * c.evalLE h = 1 := by
  rw [← evalLE_mul_system, inv_mul_cancel, evalLE_one]

theorem evalLE_mul_inv (c : MultiplicativeCocycle Fˣ X) {x y : X} (h : x ≤ y) :
    c.evalLE h * c⁻¹.evalLE h = 1 := by
  rw [← evalLE_mul_system, mul_inv_cancel, evalLE_one]

end MultiplicativeCocycle

variable (F X : Type*) [Field F] [PartialOrder X] [LocallyFiniteOrder X] [DecidableEq X]

/-- The subgroup `Mult A` of multiplicative automorphisms of `I(X, F)`, i.e., automorphisms
fixing `L₁` pointwise and preserving `M₁`. -/
def multAutSubgroup : Subgroup (IncidenceAlgebra F X ≃ₐ[F] IncidenceAlgebra F X) where
  carrier := {φ | (∀ f ∈ diagSubalgebra F X, φ f = f) ∧
    (∀ g ∈ strictNonUnitalSubalgebra F X, φ g ∈ strictNonUnitalSubalgebra F X)}
  mul_mem' := by
    rintro φ ψ ⟨hφ1, hφ2⟩ ⟨hψ1, hψ2⟩
    refine ⟨fun f hf ↦ ?_, fun g hg ↦ ?_⟩
    · simp [hψ1 f hf, hφ1 f hf]
    · exact hφ2 _ (hψ2 g hg)
  one_mem' := ⟨fun _ _ ↦ rfl, fun _ hg ↦ hg⟩
  inv_mem' := by
    rintro φ ⟨hφ1, _⟩
    refine ⟨fun f hf ↦ ?_, fun g hg ↦ ?_⟩
    · have h := congrArg φ.symm (hφ1 f hf)
      simpa using h.symm
    · exact (map_mem_strictNonUnitalSubalgebra_iff φ.symm g).mpr hg

@[simp, grind =]
theorem mem_multAutSubgroup {φ : IncidenceAlgebra F X ≃ₐ[F] IncidenceAlgebra F X} :
    φ ∈ multAutSubgroup F X ↔ (∀ f ∈ diagSubalgebra F X, φ f = f) ∧
      (∀ g ∈ strictNonUnitalSubalgebra F X, φ g ∈ strictNonUnitalSubalgebra F X) :=
  Iff.rfl

/-- An automorphism `φ` of `I(X, F)` lies in `Mult A` iff it fixes every `diagUnit F x`. -/
theorem mem_multAutSubgroup_iff_forall_diagUnit
    {φ : IncidenceAlgebra F X ≃ₐ[F] IncidenceAlgebra F X} :
    φ ∈ multAutSubgroup F X ↔ ∀ x : X, φ (diagUnit F x) = diagUnit F x := by
  constructor
  · intro h x
    exact h.1 (diagUnit F x) (diagUnit_mem_diagSubalgebra F X x)
  · intro h
    refine ⟨fun f hf ↦ ?_, fun g hg ↦ (map_mem_strictNonUnitalSubalgebra_iff φ g).mpr hg⟩
    ext a b _
    have heq := congrArg (fun u : IncidenceAlgebra F X ↦ u a b)
      (by calc
        diagUnit F a * φ f * diagUnit F b
            = φ (diagUnit F a) * φ f * φ (diagUnit F b) := by rw [h a, h b]
        _ = φ (diagUnit F a * f * diagUnit F b) := by rw [← map_mul, ← map_mul])
    rw [diagUnit_mul_apply_mul_diagUnit] at heq
    simp only [and_self, ↓reduceIte] at heq
    rw [heq]
    by_cases hne : a = b
    · subst hne
      have hmul : diagUnit F a * f * diagUnit F a = f a a • diagUnit F a := by
        ext s t _
        rw [diagUnit_mul_apply_mul_diagUnit, constSMul_apply, diagUnit_apply, smul_eq_mul]
        split_ifs <;> simp
      rw [hmul, map_smul, h a, constSMul_apply, diagUnit_apply]
      simp
    · have hmul : diagUnit F a * f * diagUnit F b = 0 := by
        ext s t _
        rw [diagUnit_mul_apply_mul_diagUnit]
        simp [hf a b hne]
      rw [hmul, map_zero, zero_apply, hf a b hne]

/-- Every inner automorphism from `In₀(Aut A)` fixes `L₁` pointwise and hence lies in `Mult A`. -/
theorem innerZeroAutSubgroup_le_multAutSubgroup :
    innerZeroAutSubgroup F X ≤ multAutSubgroup F X := by
  rintro _ ⟨v, hv, rfl⟩
  rw [mem_multAutSubgroup_iff_forall_diagUnit]
  intro x
  have hcomm : (v : IncidenceAlgebra F X) * diagUnit F x =
      diagUnit F x * (v : IncidenceAlgebra F X) := by
    ext a b _
    rw [mul_diagUnit_apply, diagUnit_mul_apply]
    by_cases hax : a = x
    · subst hax
      by_cases hxb : a = b
      · subst hxb; simp
      · simp [Ne.symm hxb, hv a b hxb]
    · by_cases hbx : b = x
      · subst hbx
        simp [hax, hv a b hax]
      · simp [hax, hbx]
  change (v⁻¹ : (IncidenceAlgebra F X)ˣ) * diagUnit F x * v = diagUnit F x
  rw [mul_assoc, ← hcomm, ← mul_assoc, Units.inv_mul, one_mul]

section MultCocycleEquiv

variable {F X}

omit [LocallyFiniteOrder X] in
/-- Underlying function of a multiplicative automorphism associated to `c`. -/
noncomputable def MultiplicativeCocycle.mulFun (c : MultiplicativeCocycle Fˣ X)
    (f : IncidenceAlgebra F X) : IncidenceAlgebra F X where
  toFun a b := @dite _ (a ≤ b) (Classical.decRel (· ≤ ·) a b) (fun hab ↦ c.evalLE hab * f a b)
    (fun _ ↦ 0)
  eq_zero_of_not_le' _ _ h := dite_eq_right_of_eq_false (eq_false h)

omit [LocallyFiniteOrder X] in
theorem MultiplicativeCocycle.mulFun_apply (c : MultiplicativeCocycle Fˣ X)
    (f : IncidenceAlgebra F X) {a b : X} (hab : a ≤ b) :
    c.mulFun f a b = c.evalLE hab * f a b := by
  change @dite _ (a ≤ b) (Classical.decRel (· ≤ ·) a b) _ _ = c.evalLE hab * f a b
  exact dite_eq_left_of_eq_true (eq_true hab)

/-- Construct a multiplicative automorphism of `I(X, F)` from a multiplicative system. -/
noncomputable def MultiplicativeCocycle.toAlgEquiv (c : MultiplicativeCocycle Fˣ X) :
    IncidenceAlgebra F X ≃ₐ[F] IncidenceAlgebra F X where
  toFun := c.mulFun
  invFun := c⁻¹.mulFun
  left_inv f := by
    ext a b hab
    rw [c⁻¹.mulFun_apply _ hab, c.mulFun_apply _ hab, ← mul_assoc, c.evalLE_inv_mul hab, one_mul]
  right_inv f := by
    ext a b hab
    rw [c.mulFun_apply _ hab, c⁻¹.mulFun_apply _ hab, ← mul_assoc, c.evalLE_mul_inv hab, one_mul]
  map_mul' f g := by
    ext a b hab
    rw [c.mulFun_apply _ hab, mul_apply, mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    obtain ⟨haz, hzb⟩ := mem_Icc.mp hz
    rw [c.mulFun_apply _ haz, c.mulFun_apply _ hzb, ← c.evalLE_mul haz hzb]
    ring
  map_add' f g := by
    ext a b hab
    rw [c.mulFun_apply _ hab, add_apply, add_apply, c.mulFun_apply _ hab, c.mulFun_apply _ hab,
      mul_add]
  map_smul' r f := by
    ext a b hab
    rw [c.mulFun_apply _ hab, constSMul_apply, constSMul_apply, c.mulFun_apply _ hab, smul_eq_mul,
      smul_eq_mul]
    ring

@[simp, grind =]
theorem MultiplicativeCocycle.toAlgEquiv_apply (c : MultiplicativeCocycle Fˣ X)
    (f : IncidenceAlgebra F X) {a b : X} (hab : a ≤ b) :
    c.toAlgEquiv f a b = c.evalLE hab * f a b :=
  c.mulFun_apply f hab

end MultCocycleEquiv

theorem MultiplicativeCocycle.toAlgEquiv_mem_multAutSubgroup
    (c : MultiplicativeCocycle Fˣ X) :
    c.toAlgEquiv ∈ multAutSubgroup F X := by
  rw [mem_multAutSubgroup_iff_forall_diagUnit]
  intro x
  ext a b hab
  rw [c.toAlgEquiv_apply _ hab, diagUnit_apply]
  by_cases h : a = x ∧ b = x
  · obtain ⟨rfl, rfl⟩ := h; simp
  · simp [h]

/-- Inverse map extracting the multiplicative system of `φ ∈ Mult A` on matrix units. -/
noncomputable def multAutToSystem (φ : multAutSubgroup F X) :
    MultiplicativeCocycle Fˣ X where
  val x y hxy :=
    have hne : (φ.val (@matrixUnit F X _ _ _ _ (Classical.decRel _) x y)) x y ≠ 0 := by
      let : DecidableLE X := Classical.decRel _
      intro h0
      have heq : φ.val (matrixUnit F x y) = 0 := by
        ext a b _
        have hd := congrArg (fun u : IncidenceAlgebra F X ↦ u a b)
          (by calc
            diagUnit F a * φ.val (matrixUnit F x y) * diagUnit F b
                = φ.val (diagUnit F a) * φ.val (matrixUnit F x y) * φ.val (diagUnit F b) := by
                  rw [(mem_multAutSubgroup_iff_forall_diagUnit F X).mp φ.property a,
                    (mem_multAutSubgroup_iff_forall_diagUnit F X).mp φ.property b]
            _ = φ.val (diagUnit F a * matrixUnit F x y * diagUnit F b) := by
                  rw [← map_mul, ← map_mul])
        rw [diagUnit_mul_apply_mul_diagUnit] at hd
        simp only [and_self, ↓reduceIte] at hd
        rw [hd]
        by_cases hax : a = x ∧ b = y
        · rw [hax.1, hax.2]
          have hmu : diagUnit F x * matrixUnit F x y * diagUnit F y = matrixUnit F x y := by
            ext s t _
            rw [diagUnit_mul_apply_mul_diagUnit, matrixUnit_apply]
            split_ifs <;> simp_all [hxy.le]
          rw [hmu, h0, zero_apply]
        · have hmu : diagUnit F a * matrixUnit F x y * diagUnit F b = 0 := by
            ext s t _
            rw [diagUnit_mul_apply_mul_diagUnit, matrixUnit_apply]
            split_ifs <;> simp_all
          rw [hmu, map_zero]
      have hinj := congrArg (fun u : IncidenceAlgebra F X ↦ (φ.val.symm u) x y) heq
      simp [hxy.le] at hinj
    Units.mk0 ((φ.val (@matrixUnit F X _ _ _ _ (Classical.decRel _) x y)) x y) hne
  mul_lt x z y hxz hzy := by
    let : DecidableLE X := Classical.decRel _
    apply Units.ext
    change (φ.val (matrixUnit F x z)) x z * (φ.val (matrixUnit F z y)) z y =
      (φ.val (matrixUnit F x y)) x y
    have hmul : matrixUnit F x z * matrixUnit F z y = matrixUnit F x y :=
      matrixUnit_mul_matrixUnit_of_le hxz.le hzy.le
    have hphi : φ.val (matrixUnit F x z) * φ.val (matrixUnit F z y) =
        φ.val (matrixUnit F x y) := by
      rw [← map_mul, hmul]
    have heval := congrArg (fun u : IncidenceAlgebra F X ↦ u x y) hphi
    rw [mul_apply] at heval
    have hsum : ∑ w ∈ Icc x y,
        (φ.val (matrixUnit F x z)) x w * (φ.val (matrixUnit F z y)) w y =
        (φ.val (matrixUnit F x z)) x z * (φ.val (matrixUnit F z y)) z y := by
      rw [Finset.sum_eq_single z]
      · intro w _ hwz
        have h0 : (φ.val (matrixUnit F x z)) x w = 0 := by
          have hd := congrArg (fun u : IncidenceAlgebra F X ↦ u x w)
            (by calc
              diagUnit F x * φ.val (matrixUnit F x z) * diagUnit F w
                  = φ.val (diagUnit F x * matrixUnit F x z * diagUnit F w) := by
                    rw [map_mul, map_mul,
                      (mem_multAutSubgroup_iff_forall_diagUnit F X).mp φ.property x,
                      (mem_multAutSubgroup_iff_forall_diagUnit F X).mp φ.property w])
          rw [diagUnit_mul_apply_mul_diagUnit] at hd
          simp only [and_self, ↓reduceIte] at hd
          rw [hd]
          have hzero : diagUnit F x * matrixUnit F x z * diagUnit F w = 0 := by
            ext s t _
            rw [diagUnit_mul_apply_mul_diagUnit, matrixUnit_apply]
            split_ifs <;> simp_all
          rw [hzero, map_zero, zero_apply]
        rw [h0, zero_mul]
      · intro hnot
        exact (hnot (mem_Icc.mpr ⟨hxz.le, hzy.le⟩)).elim
    rw [hsum] at heval
    exact heval

private lemma multAutToSystem_val_coe (φ : multAutSubgroup F X) {x y : X} (hxy : x < y) :
    ((multAutToSystem F X φ).val hxy : F) =
      (φ.val (@matrixUnit F X _ _ _ _ (Classical.decRel _) x y)) x y := rfl

/-- Group isomorphism between multiplicative systems `MultiplicativeCocycle Fˣ X` and `Mult A`. -/
noncomputable def MultiplicativeCocycle.toMultAutEquiv :
    MultiplicativeCocycle Fˣ X ≃* multAutSubgroup F X where
  toFun c := ⟨c.toAlgEquiv, c.toAlgEquiv_mem_multAutSubgroup F X⟩
  invFun φ := multAutToSystem F X φ
  left_inv c := by
    let : DecidableLE X := Classical.decRel _
    ext x y hxy
    rw [multAutToSystem_val_coe, c.toAlgEquiv_apply _ hxy.le, c.evalLE_of_lt hxy, matrixUnit_apply]
    simp [hxy.le]
  right_inv φ := by
    let : DecidableLE X := Classical.decRel _
    apply Subtype.ext
    ext f a b hab
    change (multAutToSystem F X φ).toAlgEquiv f a b = φ.val f a b
    rw [(multAutToSystem F X φ).toAlgEquiv_apply f hab]
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp only [MultiplicativeCocycle.evalLE_self, one_mul]
      have hd := congrArg (fun u : IncidenceAlgebra F X ↦ u a a)
        (by calc
          diagUnit F a * φ.val f * diagUnit F a
              = φ.val (diagUnit F a * f * diagUnit F a) := by
                rw [map_mul, map_mul,
                  (mem_multAutSubgroup_iff_forall_diagUnit F X).mp φ.property a])
      rw [diagUnit_mul_apply_mul_diagUnit] at hd
      simp only [and_self, ↓reduceIte] at hd
      rw [hd]
      have hmul : diagUnit F a * f * diagUnit F a = f a a • diagUnit F a := by
        ext s t _
        rw [diagUnit_mul_apply_mul_diagUnit, constSMul_apply, diagUnit_apply, smul_eq_mul]
        split_ifs <;> simp
      rw [hmul, map_smul, (mem_multAutSubgroup_iff_forall_diagUnit F X).mp φ.property a,
        constSMul_apply, diagUnit_apply]
      simp
    · rw [(multAutToSystem F X φ).evalLE_of_lt hlt, multAutToSystem_val_coe]
      have hd := congrArg (fun u : IncidenceAlgebra F X ↦ u a b)
        (by calc
          diagUnit F a * φ.val f * diagUnit F b
              = φ.val (diagUnit F a * f * diagUnit F b) := by
                rw [map_mul, map_mul,
                  (mem_multAutSubgroup_iff_forall_diagUnit F X).mp φ.property a,
                  (mem_multAutSubgroup_iff_forall_diagUnit F X).mp φ.property b])
      rw [diagUnit_mul_apply_mul_diagUnit] at hd
      simp only [and_self, ↓reduceIte] at hd
      rw [hd, diagUnit_mul_eq_smul_matrixUnit, map_smul, constSMul_apply, smul_eq_mul]
      exact mul_comm _ _
  map_mul' c d := by
    apply Subtype.ext
    ext f a b hab
    change (c * d).toAlgEquiv f a b = c.toAlgEquiv (d.toAlgEquiv f) a b
    rw [(c * d).toAlgEquiv_apply f hab, c.toAlgEquiv_apply _ hab, d.toAlgEquiv_apply f hab,
      MultiplicativeCocycle.evalLE_mul_system, mul_assoc]

end Multiplicative

/-! ### 3. Order Automorphisms and Full Decomposition of `Aut(I(X, F))` -/

section OrderAut

variable (F X : Type*) [Field F] [PartialOrder X] [LocallyFiniteOrder X] [DecidableEq X]

/-- Order automorphism `p(τ)(f)(x, y) = f (τ x) (τ y)` of `I(X, F)` induced by `τ : X ≃o X`. -/
def orderAutEquiv (τ : X ≃o X) : IncidenceAlgebra F X ≃ₐ[F] IncidenceAlgebra F X where
  toFun f := ⟨fun x y ↦ f (τ x) (τ y), fun _ _ h ↦
    apply_eq_zero_of_not_le (fun hle ↦ h (τ.map_rel_iff.mp hle)) f⟩
  invFun f := ⟨fun x y ↦ f (τ.symm x) (τ.symm y), fun _ _ h ↦
    apply_eq_zero_of_not_le (fun hle ↦ h (τ.symm.map_rel_iff.mp hle)) f⟩
  left_inv f := by ext x y _; simp
  right_inv f := by ext x y _; simp
  map_mul' f g := by
    ext x y _
    simp only [coe_mk, mul_apply]
    refine Finset.sum_equiv τ.symm.toEquiv (fun w ↦ ?_) (fun w _ ↦ ?_)
    · simp only [mem_Icc, OrderIso.coe_toEquiv]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨τ.le_symm_apply.mpr h1, τ.symm_apply_le.mpr h2⟩,
        fun ⟨h1, h2⟩ ↦ ⟨τ.le_symm_apply.mp h1, τ.symm_apply_le.mp h2⟩⟩
    · simp only [OrderIso.coe_toEquiv, OrderIso.apply_symm_apply]
  map_add' f g := by ext x y _; simp
  map_smul' r f := by ext x y _; simp [constSMul_apply]

@[simp, grind =]
theorem orderAutEquiv_apply (τ : X ≃o X) (f : IncidenceAlgebra F X) (x y : X) :
    orderAutEquiv F X τ f x y = f (τ x) (τ y) := rfl

@[simp]
theorem orderAutEquiv_diagUnit (τ : X ≃o X) (x : X) :
    orderAutEquiv F X τ (diagUnit F x) = diagUnit F (τ.symm x) := by
  ext a b _
  simp only [orderAutEquiv_apply, diagUnit_apply]
  have h1 : (τ a = x) ↔ (a = τ.symm x) := ⟨fun h ↦ by rw [← h, τ.symm_apply_apply],
    fun h ↦ by rw [h, τ.apply_symm_apply]⟩
  have h2 : (τ b = x) ↔ (b = τ.symm x) := ⟨fun h ↦ by rw [← h, τ.symm_apply_apply],
    fun h ↦ by rw [h, τ.apply_symm_apply]⟩
  simp [h1, h2]

/-- The group anti-monomorphism `p : Aut(X) → (Aut(I(X, F)))ᵐᵒᵖ`. -/
def orderAutAntiHom :
    (X ≃o X) →* (IncidenceAlgebra F X ≃ₐ[F] IncidenceAlgebra F X)ᵐᵒᵖ where
  toFun τ := MulOpposite.op (orderAutEquiv F X τ)
  map_one' := by
    apply MulOpposite.unop_injective
    ext f x y _
    rfl
  map_mul' τ₁ τ₂ := by
    apply MulOpposite.unop_injective
    ext f x y _
    rfl

theorem orderAutAntiHom_injective : Function.Injective (orderAutAntiHom F X) := by
  intro τ₁ τ₂ h
  ext x
  have heq := congrArg (fun e : (IncidenceAlgebra F X ≃ₐ[F] IncidenceAlgebra F X)ᵐᵒᵖ ↦
    e.unop (diagUnit F (τ₁ x)) x x) h
  simp only [orderAutAntiHom, MonoidHom.coe_mk, OneHom.coe_mk, MulOpposite.unop_op,
    orderAutEquiv_apply, diagUnit_apply, ↓reduceIte, and_self] at heq
  by_contra hne
  have hneq : τ₂ x ≠ τ₁ x := fun hk ↦ hne hk.symm
  simp only [hneq, ↓reduceIte] at heq
  exact one_ne_zero heq

/-- The subgroup `Aut_A X` of order automorphisms of `I(X, F)`. -/
def orderAutSubgroup : Subgroup (IncidenceAlgebra F X ≃ₐ[F] IncidenceAlgebra F X) where
  carrier := {φ | ∃ τ : X ≃o X, orderAutEquiv F X τ = φ}
  mul_mem' := by
    rintro _ _ ⟨τ₁, rfl⟩ ⟨τ₂, rfl⟩
    exact ⟨τ₂ * τ₁, by ext f x y _; rfl⟩
  one_mem' := ⟨1, by ext f x y _; rfl⟩
  inv_mem' := by
    rintro _ ⟨τ, rfl⟩
    exact ⟨τ⁻¹, by ext f x y _; rfl⟩

@[simp, grind =]
theorem mem_orderAutSubgroup {φ : IncidenceAlgebra F X ≃ₐ[F] IncidenceAlgebra F X} :
    φ ∈ orderAutSubgroup F X ↔ ∃ τ : X ≃o X, orderAutEquiv F X τ = φ := Iff.rfl

/-- Group isomorphism `(X ≃o X)ᵐᵒᵖ ≃* orderAutSubgroup F X`. -/
noncomputable def orderAutSubgroupEquiv :
    (X ≃o X)ᵐᵒᵖ ≃* orderAutSubgroup F X :=
  MulEquiv.ofBijective
    ({ toFun := fun τ ↦ ⟨orderAutEquiv F X τ.unop, ⟨τ.unop, rfl⟩⟩
       map_one' := by apply Subtype.ext; ext f x y _; rfl
       map_mul' := fun τ₁ τ₂ ↦ by apply Subtype.ext; ext f x y _; rfl } :
      (X ≃o X)ᵐᵒᵖ →* orderAutSubgroup F X)
    ⟨fun τ₁ τ₂ h ↦ MulOpposite.unop_injective <| orderAutAntiHom_injective F X <|
        MulOpposite.op_injective.eq_iff.mpr (Subtype.ext_iff.mp h),
      fun ⟨_, τ, rfl⟩ ↦ ⟨MulOpposite.op τ, rfl⟩⟩

/-- Canonical diagonal projection `π : I(X, F) →ₐ[F] (X → F)` sending `f` to `x ↦ f x x`. -/
def diagProjAlgHom : IncidenceAlgebra F X →ₐ[F] (X → F) where
  toFun f x := f x x
  map_one' := by ext x; simp
  map_mul' f g := by ext x; simp [mul_apply]
  map_zero' := by ext x; simp
  map_add' f g := by ext x; simp
  commutes' r := by ext x; simp [Algebra.algebraMap_eq_smul_one, constSMul_apply]

@[simp, grind =]
theorem diagProjAlgHom_apply (f : IncidenceAlgebra F X) (x : X) :
    diagProjAlgHom F X f x = f x x := rfl

@[simp]
theorem diagProjAlgHom_diagUnit (x : X) :
    diagProjAlgHom F X (diagUnit F x) = Pi.single x 1 := by
  ext y
  simp [Pi.single_apply, eq_comm]

theorem diagProjAlgHom_eq_zero_iff (f : IncidenceAlgebra F X) :
    diagProjAlgHom F X f = 0 ↔ f ∈ strictNonUnitalSubalgebra F X := by
  simp [funext_iff]

/-- Induced group homomorphism `Aut_F(I(X, F)) →* Aut_F(X → F)` obtained by passing to the
quotient `I(X, F) / M₁ ≅ X → F`. -/
def inducedPiAutHom :
    (IncidenceAlgebra F X ≃ₐ[F] IncidenceAlgebra F X) →* ((X → F) ≃ₐ[F] (X → F)) where
  toFun φ :=
    { toFun := fun g ↦ diagProjAlgHom F X (φ ((diagSubalgebraEquivPi F X).symm g))
      invFun := fun g ↦ diagProjAlgHom F X (φ.symm ((diagSubalgebraEquivPi F X).symm g))
      left_inv := fun g ↦ by
        let u := φ ((diagSubalgebraEquivPi F X).symm g)
        have hker : u - (diagSubalgebraEquivPi F X).symm (diagProjAlgHom F X u) ∈
            strictNonUnitalSubalgebra F X := fun x ↦ by simp
        have hker' := (map_mem_strictNonUnitalSubalgebra_iff φ.symm _).mpr hker
        rw [map_sub, φ.symm_apply_apply] at hker'
        ext x
        have hx := hker' x
        simp only [sub_apply, diagSubalgebraEquivPi_symm_apply, ↓reduceIte] at hx
        exact (sub_eq_zero.mp hx).symm
      right_inv := fun g ↦ by
        let u := φ.symm ((diagSubalgebraEquivPi F X).symm g)
        have hker : u - (diagSubalgebraEquivPi F X).symm (diagProjAlgHom F X u) ∈
            strictNonUnitalSubalgebra F X := fun x ↦ by simp
        have hker' := (map_mem_strictNonUnitalSubalgebra_iff φ _).mpr hker
        rw [map_sub, φ.apply_symm_apply] at hker'
        ext x
        have hx := hker' x
        simp only [sub_apply, diagSubalgebraEquivPi_symm_apply, ↓reduceIte] at hx
        exact (sub_eq_zero.mp hx).symm
      map_mul' := fun g₁ g₂ ↦ by simp [map_mul]
      map_add' := fun g₁ g₂ ↦ by simp [map_add]
      map_smul' := fun r g ↦ by
        ext x
        simp [map_smul] }
  map_one' := by
    apply AlgEquiv.ext
    intro g
    ext x
    simp
  map_mul' φ ψ := by
    apply AlgEquiv.ext
    intro g
    ext x
    let u := ψ ((diagSubalgebraEquivPi F X).symm g)
    have hker : u - (diagSubalgebraEquivPi F X).symm (diagProjAlgHom F X u) ∈
        strictNonUnitalSubalgebra F X := fun y ↦ by simp
    have hker' := (map_mem_strictNonUnitalSubalgebra_iff φ _).mpr hker
    have hx := hker' x
    simp only [map_sub, sub_apply, sub_eq_zero] at hx
    exact hx

@[simp]
theorem inducedPiAutHom_apply (φ : IncidenceAlgebra F X ≃ₐ[F] IncidenceAlgebra F X)
    (g : X → F) (x : X) :
    inducedPiAutHom F X φ g x = (φ ((diagSubalgebraEquivPi F X).symm g)) x x := rfl

@[simp]
theorem inducedPiAutHom_apply_single (φ : IncidenceAlgebra F X ≃ₐ[F] IncidenceAlgebra F X)
    (x : X) :
    inducedPiAutHom F X φ (Pi.single x 1) = diagProjAlgHom F X (φ (diagUnit F x)) := by
  have hdx : ((diagSubalgebraEquivPi F X).symm (Pi.single x 1) : IncidenceAlgebra F X) =
      diagUnit F x := by
    ext a b _
    by_cases hab : a = b
    · subst hab; simp [Pi.single_apply, eq_comm]
    · simp only [diagSubalgebraEquivPi_symm_apply, hab, ↓reduceIte, diagUnit_apply]
      symm
      simp only [ite_eq_right_iff]
      rintro ⟨rfl, rfl⟩
      exact (hab rfl).elim
  ext y
  rw [inducedPiAutHom_apply, hdx, diagProjAlgHom_apply]

variable {F X} in
omit [PartialOrder X] [LocallyFiniteOrder X] in
/-- Every `F`-algebra automorphism of `X → F` permutes the primitive idempotents `Pi.single x 1`.
-/
private lemma exists_perm_of_pi_algEquiv (α : (X → F) ≃ₐ[F] (X → F)) :
    ∃ σ : X ≃ X, ∀ x : X, α (Pi.single x 1) = Pi.single (σ x) 1 := by
  have hsingle_idem : ∀ x : X,
      (Pi.single x (1 : F) : X → F) * Pi.single x 1 = Pi.single x 1 := by
    intro x
    ext z
    by_cases hzx : z = x
    · subst hzx; simp
    · simp [hzx]
  have hprim : ∀ (β : (X → F) ≃ₐ[F] (X → F)) (x : X),
      ∃ y : X, β (Pi.single x 1) = Pi.single y 1 := by
    intro β x
    have hidem : (β (Pi.single x 1)) * (β (Pi.single x 1)) = β (Pi.single x 1) := by
      rw [← map_mul, hsingle_idem]
    have hne : β (Pi.single x 1) ≠ 0 := by
      intro h0
      have h1 : (Pi.single x (1 : F) : X → F) = 0 := β.injective (h0.trans (map_zero β).symm)
      have := congrFun h1 x
      simp at this
    obtain ⟨y, hy⟩ := Function.ne_iff.mp hne
    have hyval : β (Pi.single x 1) y = 1 := by
      have hid := congrFun hidem y
      simp only [Pi.mul_apply] at hid
      exact (mul_eq_left₀ hy).mp hid
    refine ⟨y, funext fun z ↦ ?_⟩
    by_cases hz : z = y
    · subst hz; simp [hyval]
    · simp only [Pi.single_eq_of_ne hz]
      by_contra hnz
      have hzval : β (Pi.single x 1) z = 1 := by
        have hid := congrFun hidem z
        simp only [Pi.mul_apply] at hid
        exact (mul_eq_left₀ hnz).mp hid
      let e₁ : X → F := Pi.single y 1
      let e₂ : X → F := β (Pi.single x 1) - Pi.single y 1
      have hmul1 : e₁ * β (Pi.single x 1) = e₁ := by
        ext w; by_cases hw : w = y <;> simp [e₁, hw, hyval]
      have hmul2 : e₂ * β (Pi.single x 1) = e₂ := by
        ext w
        simp only [e₂, Pi.mul_apply, Pi.sub_apply, sub_mul]
        by_cases hw : w = y
        · subst hw; simp [hyval]
        · simp only [Pi.single_eq_of_ne hw, zero_mul, sub_zero]
          exact congrFun hidem w
      have hmul12 : e₁ * e₂ = 0 := by
        ext w; by_cases hw : w = y <;> simp [e₁, e₂, hw, hyval]
      have hpre1 : β.symm e₁ * Pi.single x 1 = β.symm e₁ := by
        apply β.injective; simp [hmul1]
      have hpre2 : β.symm e₂ * Pi.single x 1 = β.symm e₂ := by
        apply β.injective; simp [hmul2]
      have hpre12 : β.symm e₁ * β.symm e₂ = 0 := by
        rw [← map_mul, hmul12, map_zero]
      have hc1 : β.symm e₁ = (β.symm e₁ x) • Pi.single x 1 := by
        ext w
        have hw := congrFun hpre1 w
        by_cases hwx : w = x
        · subst hwx; simp
        · simp only [Pi.mul_apply, Pi.single_eq_of_ne hwx, mul_zero, Pi.smul_apply,
            smul_eq_mul] at hw ⊢
          exact hw.symm
      have hc2 : β.symm e₂ = (β.symm e₂ x) • Pi.single x 1 := by
        ext w
        have hw := congrFun hpre2 w
        by_cases hwx : w = x
        · subst hwx; simp
        · simp only [Pi.mul_apply, Pi.single_eq_of_ne hwx, mul_zero, Pi.smul_apply,
            smul_eq_mul] at hw ⊢
          exact hw.symm
      have hc12 := congrFun hpre12 x
      rw [hc1, hc2] at hc12
      simp only [Pi.mul_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one,
        Pi.zero_apply] at hc12
      rcases mul_eq_zero.mp hc12 with h0 | h0
      · have he1 : e₁ = 0 := β.symm.injective (by simp [hc1, h0])
        have := congrFun he1 y; simp [e₁] at this
      · have he2 : e₂ = 0 := β.symm.injective (by simp [hc2, h0])
        have := congrFun he2 z; simp [e₂, hz, hzval] at this
  choose toFun hto using hprim α
  choose invFun hinv using hprim α.symm
  refine ⟨⟨toFun, invFun, ?_, ?_⟩, hto⟩
  · intro x
    have heq : (Pi.single (invFun (toFun x)) (1 : F) : X → F) = Pi.single x 1 := by
      rw [← hinv (toFun x), ← hto x, α.symm_apply_apply]
    by_contra hne
    have := congrFun heq x
    simp [hne] at this
  · intro y
    have heq : (Pi.single (toFun (invFun y)) (1 : F) : X → F) = Pi.single y 1 := by
      rw [← hto (invFun y), ← hinv y, α.apply_symm_apply]
    by_contra hne
    have := congrFun heq y
    simp [hne] at this

private lemma le_iff_exists_diagUnit_mul_ne_zero (x y : X) :
    x ≤ y ↔ ∃ f : IncidenceAlgebra F X, diagUnit F x * f * diagUnit F y ≠ 0 := by
  let : DecidableLE X := Classical.decRel _
  constructor
  · intro hxy
    refine ⟨matrixUnit F x y, fun h0 ↦ ?_⟩
    have := congrArg (fun g : IncidenceAlgebra F X ↦ g x y) h0
    rw [diagUnit_mul_apply_mul_diagUnit, matrixUnit_apply] at this
    simp [hxy] at this
  · rintro ⟨f, hf⟩
    by_contra hnot
    apply hf
    ext a b _
    rw [diagUnit_mul_apply_mul_diagUnit, zero_apply]
    split_ifs with h
    · rcases h with ⟨rfl, rfl⟩
      exact apply_eq_zero_of_not_le hnot f
    · rfl

/-- Every `φ ∈ Aut(I(X, F))` decomposes as `ν * ψ * σ` with `ν ∈ In₁(Aut A)`, `ψ ∈ Mult A`,
and `σ ∈ Aut_A X`. -/
theorem exists_decomp_of_algEquiv (φ : IncidenceAlgebra F X ≃ₐ[F] IncidenceAlgebra F X) :
    ∃ ν ∈ innerOneAutSubgroup F X, ∃ ψ ∈ multAutSubgroup F X,
      ∃ σ ∈ orderAutSubgroup F X, φ = ν * ψ * σ := by
  obtain ⟨σ₀, hσ₀⟩ := exists_perm_of_pi_algEquiv (inducedPiAutHom F X φ)
  let f : X → IncidenceAlgebra F X := fun x ↦ φ (diagUnit F x)
  have hf_diag (x z : X) : f x z z = if z = σ₀ x then 1 else 0 := by
    have h1 := congrFun (hσ₀ x) z
    rw [inducedPiAutHom_apply_single, diagProjAlgHom_apply] at h1
    simpa [f, Pi.single_apply] using h1
  let vFun : IncidenceAlgebra F X :=
    ⟨fun a b ↦ f (σ₀.symm a) a b, fun a b hab ↦ apply_eq_zero_of_not_le hab _⟩
  have hvFun_apply (a b : X) : vFun a b = f (σ₀.symm a) a b := rfl
  have hv_unit : IsUnit vFun := by
    rw [isUnit_iff_forall_diag_ne_zero]
    intro a
    rw [hvFun_apply, hf_diag]
    have hsymm : σ₀ (σ₀.symm a) = a := σ₀.apply_symm_apply a
    simp [hsymm]
  let v : (IncidenceAlgebra F X)ˣ := hv_unit.unit
  have hv_val : (v : IncidenceAlgebra F X) = vFun := IsUnit.unit_spec hv_unit
  have hv_mem : (v : IncidenceAlgebra F X) - 1 ∈ strictNonUnitalSubalgebra F X := by
    intro a
    rw [sub_apply, hv_val, hvFun_apply, hf_diag, one_apply]
    have hsymm : σ₀ (σ₀.symm a) = a := σ₀.apply_symm_apply a
    simp [hsymm]
  have hvf (x : X) : (v : IncidenceAlgebra F X) * f x = diagUnit F (σ₀ x) * v := by
    ext a b _
    rw [mul_apply, diagUnit_mul_apply]
    simp only [hv_val, hvFun_apply]
    have hprod : ∑ z ∈ Icc a b, f (σ₀.symm a) a z * f x z b =
        (f (σ₀.symm a) * f x) a b := (mul_apply _ _ a b).symm
    rw [hprod]
    have hfx : f (σ₀.symm a) * f x = if σ₀.symm a = x then f x else 0 := by
      rw [show f (σ₀.symm a) * f x = φ (diagUnit F (σ₀.symm a) * diagUnit F x) from
        (map_mul φ _ _).symm, diagUnit_mul_diagUnit]
      by_cases h : σ₀.symm a = x
      · simp [h, f]
      · simp [h]
    rw [hfx]
    have heq_iff : (σ₀.symm a = x) ↔ (a = σ₀ x) :=
      ⟨fun h ↦ by rw [← h, σ₀.apply_symm_apply], fun h ↦ by rw [h, σ₀.symm_apply_apply]⟩
    by_cases ha : a = σ₀ x
    · subst ha
      simp
    · have hsa : σ₀.symm a ≠ x := mt heq_iff.mp ha
      simp [hsa, ha]
  let ν : IncidenceAlgebra F X ≃ₐ[F] IncidenceAlgebra F X := innerAut v
  have hν_mem : ν ∈ innerOneAutSubgroup F X := ⟨v, hv_mem, rfl⟩
  let φ₁ : IncidenceAlgebra F X ≃ₐ[F] IncidenceAlgebra F X := ν⁻¹ * φ
  have hφ₁_diag (x : X) : φ₁ (diagUnit F x) = diagUnit F (σ₀ x) := by
    have hinv : ν⁻¹ = innerAut v⁻¹ := by simp [ν]
    change (ν⁻¹) (φ (diagUnit F x)) = diagUnit F (σ₀ x)
    rw [hinv, innerAut_apply, inv_inv]
    change (v : IncidenceAlgebra F X) * f x * (v⁻¹ : (IncidenceAlgebra F X)ˣ) = diagUnit F (σ₀ x)
    rw [hvf x, mul_assoc, Units.mul_inv, mul_one]
  have hσ₀_ord : ∀ {x y : X}, σ₀ x ≤ σ₀ y ↔ x ≤ y := by
    intro x y
    rw [le_iff_exists_diagUnit_mul_ne_zero F X (σ₀ x) (σ₀ y),
      le_iff_exists_diagUnit_mul_ne_zero F X x y]
    constructor
    · rintro ⟨g, hg⟩
      refine ⟨φ₁.symm g, fun h0 ↦ hg ?_⟩
      have hm : φ₁ (diagUnit F x * φ₁.symm g * diagUnit F y) =
          diagUnit F (σ₀ x) * g * diagUnit F (σ₀ y) := by
        simp [map_mul, hφ₁_diag]
      rw [← hm, h0, map_zero]
    · rintro ⟨g, hg⟩
      refine ⟨φ₁ g, fun h0 ↦ hg ?_⟩
      apply φ₁.injective
      rw [map_zero, map_mul, map_mul, hφ₁_diag, hφ₁_diag]
      exact h0
  let τ : X ≃o X := ⟨σ₀, hσ₀_ord⟩
  let σ : IncidenceAlgebra F X ≃ₐ[F] IncidenceAlgebra F X := orderAutEquiv F X τ.symm
  have hσ_mem : σ ∈ orderAutSubgroup F X := ⟨τ.symm, rfl⟩
  have hσ_diag (x : X) : σ (diagUnit F x) = diagUnit F (σ₀ x) := by
    simp [σ, τ]
  let ψ : IncidenceAlgebra F X ≃ₐ[F] IncidenceAlgebra F X := φ₁ * σ⁻¹
  have hψ_mem : ψ ∈ multAutSubgroup F X := by
    rw [mem_multAutSubgroup_iff_forall_diagUnit]
    intro x
    change φ₁ (σ⁻¹ (diagUnit F x)) = diagUnit F x
    have hsinv : σ⁻¹ (diagUnit F x) = diagUnit F (σ₀.symm x) := by
      apply σ.injective
      change σ (σ.symm (diagUnit F x)) = σ (diagUnit F (σ₀.symm x))
      rw [σ.apply_symm_apply, hσ_diag, σ₀.apply_symm_apply]
    rw [hsinv, hφ₁_diag, σ₀.apply_symm_apply]
  refine ⟨ν, hν_mem, ψ, hψ_mem, σ, hσ_mem, ?_⟩
  simp [ψ, φ₁, mul_assoc]

/-- `In₁(Aut A) ⊔ Mult A = In(Aut A) ⊔ Mult A`, because `In₀(Aut A) ≤ Mult A`. -/
theorem innerOne_sup_mult_eq_inner_sup_mult :
    innerOneAutSubgroup F X ⊔ multAutSubgroup F X =
      innerAutSubgroup F X ⊔ multAutSubgroup F X := by
  apply le_antisymm
  · exact sup_le_sup_right (innerOneAutSubgroup_le_innerAutSubgroup F X) _
  · refine sup_le ?_ le_sup_right
    rintro φ hφ
    have hcomp := (isComplement'_innerOne_innerZero_in_inner F X).mul_eq
    have hmem : (⟨φ, hφ⟩ : innerAutSubgroup F X) ∈ Set.univ := Set.mem_univ _
    rw [← hcomp, Set.mem_mul] at hmem
    rcases hmem with ⟨⟨ν, _⟩, hν, ⟨μ, _⟩, hμ, heq⟩
    have hval := congrArg Subtype.val heq
    change ν * μ = φ at hval
    rw [← hval]
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hν)
      (Subgroup.mem_sup_right (innerZeroAutSubgroup_le_multAutSubgroup F X hμ))

private lemma orderAutEquiv_eq_one_of_mem_ker_inducedPiAutHom {τ : X ≃o X}
    (hker : orderAutEquiv F X τ ∈ (inducedPiAutHom F X).ker) : τ = 1 := by
  ext x
  have hker' : inducedPiAutHom F X (orderAutEquiv F X τ) = 1 := hker
  have hx := congrFun (AlgEquiv.congr_fun hker' (Pi.single (τ x) 1)) x
  rw [inducedPiAutHom_apply_single, orderAutEquiv_diagUnit, OrderIso.symm_apply_apply,
    diagProjAlgHom_diagUnit] at hx
  have hx' : (Pi.single x (1 : F) : X → F) x = (Pi.single (τ x) (1 : F) : X → F) x := hx
  rw [Pi.single_eq_same] at hx'
  change τ x = x
  by_contra hne
  rw [Pi.single_eq_of_ne (Ne.symm hne)] at hx'
  exact one_ne_zero hx'

private lemma innerOneAutSubgroup_le_ker_inducedPiAutHom :
    innerOneAutSubgroup F X ≤ (inducedPiAutHom F X).ker := by
  rintro _ ⟨v, hv, rfl⟩
  rw [MonoidHom.mem_ker]
  apply AlgEquiv.ext
  intro g
  ext x
  rw [inducedPiAutHom_apply, innerAut_apply]
  have hvx : (v : IncidenceAlgebra F X) x x = 1 := by
    have := hv x; simp only [sub_apply, one_apply, ↓reduceIte, sub_eq_zero] at this; exact this
  have hvinvx : ((v⁻¹ : (IncidenceAlgebra F X)ˣ) : IncidenceAlgebra F X) x x = 1 := by
    have := inv_mem_one_add_strictIdeal hv x
    simp only [sub_apply, one_apply, ↓reduceIte, sub_eq_zero] at this; exact this
  simp [mul_apply, hvx, hvinvx]

private lemma multAutSubgroup_le_ker_inducedPiAutHom :
    multAutSubgroup F X ≤ (inducedPiAutHom F X).ker := by
  rintro φ hφ
  rw [MonoidHom.mem_ker]
  apply AlgEquiv.ext
  intro g
  ext x
  rw [inducedPiAutHom_apply]
  let u := (diagSubalgebraEquivPi F X).symm g
  rw [hφ.1 u.val u.property]
  simp [u]

/-- The subgroup `In(Aut A) ⊔ Mult A` equals the kernel of `inducedPiAutHom`. -/
theorem inner_sup_mult_eq_ker_inducedPiAutHom :
    innerAutSubgroup F X ⊔ multAutSubgroup F X = (inducedPiAutHom F X).ker := by
  rw [← innerOne_sup_mult_eq_inner_sup_mult]
  apply le_antisymm
  · exact sup_le (innerOneAutSubgroup_le_ker_inducedPiAutHom F X)
      (multAutSubgroup_le_ker_inducedPiAutHom F X)
  · intro φ hφ
    obtain ⟨ν, hν, ψ, hψ, σ, ⟨τ, rfl⟩, rfl⟩ := exists_decomp_of_algEquiv F X φ
    have hνker := innerOneAutSubgroup_le_ker_inducedPiAutHom F X hν
    have hψker := multAutSubgroup_le_ker_inducedPiAutHom F X hψ
    have hτker : orderAutEquiv F X τ ∈ (inducedPiAutHom F X).ker := by
      have hmul : ν * ψ ∈ (inducedPiAutHom F X).ker := Subgroup.mul_mem _ hνker hψker
      have := Subgroup.mul_mem _ (Subgroup.inv_mem _ hmul) hφ
      simpa [mul_assoc] using this
    have hτ1 : τ = 1 := orderAutEquiv_eq_one_of_mem_ker_inducedPiAutHom F X hτker
    subst hτ1
    have h1 : orderAutEquiv F X (1 : X ≃o X) = 1 := by ext f a b _; rfl
    rw [h1, mul_one]
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hν) (Subgroup.mem_sup_right hψ)

/-- `In(Aut A) ⊔ Mult A` is a normal subgroup of `Aut(I(X, F))`. -/
instance innerAutSubgroup_sup_multAutSubgroup_normal :
    (innerAutSubgroup F X ⊔ multAutSubgroup F X).Normal := by
  rw [inner_sup_mult_eq_ker_inducedPiAutHom]
  infer_instance

/-- `In₁(Aut A)` and `Mult A` are complementary inside `In(Aut A) ⊔ Mult A`. -/
theorem isComplement'_innerOne_mult :
    (innerOneAutSubgroup F X |>.subgroupOf
      (innerAutSubgroup F X ⊔ multAutSubgroup F X)).IsComplement'
    (multAutSubgroup F X |>.subgroupOf
      (innerAutSubgroup F X ⊔ multAutSubgroup F X)) := by
  apply Subgroup.isComplement'_of_disjoint_and_mul_eq_univ
  · rw [disjoint_iff, Subgroup.eq_bot_iff_forall]
    rintro ⟨φ, hφ⟩ ⟨⟨v, hv, rfl⟩, hmult⟩
    apply Subtype.ext
    have hmult' : innerAut v ∈ multAutSubgroup F X := hmult
    have hdiag := (mem_multAutSubgroup_iff_forall_diagUnit F X).mp hmult'
    have hv_diag : (v : IncidenceAlgebra F X) ∈ diagSubalgebra F X := by
      intro x y hxy
      have hx := hdiag x
      rw [innerAut_apply] at hx
      have hcomm : diagUnit F x * (v : IncidenceAlgebra F X) =
          (v : IncidenceAlgebra F X) * diagUnit F x := by
        have h1 := congrArg ((v : IncidenceAlgebra F X) * ·) hx
        simpa [← mul_assoc] using h1
      have heval := congrArg (fun g : IncidenceAlgebra F X ↦ g x y) hcomm
      rw [diagUnit_mul_apply, mul_diagUnit_apply] at heval
      simp only [↓reduceIte, hxy.symm] at heval
      exact heval
    have hv_eq_one : v = 1 := by
      apply Units.ext
      ext a b _
      by_cases hab : a = b
      · subst hab
        have h1 := hv a
        simp only [sub_apply, one_apply, ↓reduceIte, sub_eq_zero] at h1
        simp [h1]
      · simp [hv_diag a b hab, hab]
    subst hv_eq_one
    simp
  · rw [Set.eq_univ_iff_forall]
    rintro ⟨φ, hφ⟩
    obtain ⟨ν, hν, ψ, hψ, σ, ⟨τ, rfl⟩, rfl⟩ := exists_decomp_of_algEquiv F X φ
    have hνsup : ν ∈ innerAutSubgroup F X ⊔ multAutSubgroup F X :=
      Subgroup.mem_sup_left (innerOneAutSubgroup_le_innerAutSubgroup F X hν)
    have hψsup : ψ ∈ innerAutSubgroup F X ⊔ multAutSubgroup F X :=
      Subgroup.mem_sup_right hψ
    have hτsup : orderAutEquiv F X τ ∈ innerAutSubgroup F X ⊔ multAutSubgroup F X := by
      have hmul := Subgroup.mul_mem _ hνsup hψsup
      have := Subgroup.mul_mem _ (Subgroup.inv_mem _ hmul) hφ
      simpa [mul_assoc] using this
    rw [inner_sup_mult_eq_ker_inducedPiAutHom] at hτsup
    have hτ1 : τ = 1 := orderAutEquiv_eq_one_of_mem_ker_inducedPiAutHom F X hτsup
    subst hτ1
    have h1 : orderAutEquiv F X (1 : X ≃o X) = 1 := by ext f a b _; rfl
    rw [Set.mem_mul]
    refine ⟨⟨ν, hνsup⟩, hν, ⟨ψ, hψsup⟩, hψ, ?_⟩
    apply Subtype.ext
    change ν * ψ = ν * ψ * orderAutEquiv F X 1
    rw [h1, mul_one]

/-- `In(Aut A) ⊔ Mult A` and `Aut_A X` are complementary in `Aut(I(X, F))`. -/
theorem isComplement'_innerMult_order :
    (innerAutSubgroup F X ⊔ multAutSubgroup F X).IsComplement' (orderAutSubgroup F X) := by
  apply Subgroup.isComplement'_of_disjoint_and_mul_eq_univ
  · rw [disjoint_iff, Subgroup.eq_bot_iff_forall]
    rintro φ ⟨hker, ⟨τ, rfl⟩⟩
    have hker' : orderAutEquiv F X τ ∈ (inducedPiAutHom F X).ker := by
      rwa [← inner_sup_mult_eq_ker_inducedPiAutHom]
    have hτ1 : τ = 1 := orderAutEquiv_eq_one_of_mem_ker_inducedPiAutHom F X hker'
    subst hτ1
    ext f a b _
    rfl
  · rw [Set.eq_univ_iff_forall]
    intro φ
    obtain ⟨ν, hν, ψ, hψ, σ, hσ, rfl⟩ := exists_decomp_of_algEquiv F X φ
    rw [Set.mem_mul]
    refine ⟨ν * ψ, Subgroup.mul_mem _
      (Subgroup.mem_sup_left (innerOneAutSubgroup_le_innerAutSubgroup F X hν))
      (Subgroup.mem_sup_right hψ), σ, hσ, rfl⟩

/-- Semidirect product isomorphism `In₁(Aut A) ⋊ Mult A ≃* (In(Aut A) ⊔ Mult A)`. -/
noncomputable def semidirectInnerOneMultEquiv :
    let G₀ := innerAutSubgroup F X ⊔ multAutSubgroup F X
    let H := (innerOneAutSubgroup F X).subgroupOf G₀
    let K := (multAutSubgroup F X).subgroupOf G₀
    have : H.Normal := Subgroup.normal_subgroupOf
    H ⋊[(H.normalizerMonoidHom).comp (Subgroup.inclusion (H.normalizer_eq_top ▸ le_top))] K ≃*
      G₀ :=
  have : ((innerOneAutSubgroup F X).subgroupOf
    (innerAutSubgroup F X ⊔ multAutSubgroup F X)).Normal := Subgroup.normal_subgroupOf
  SemidirectProduct.mulEquivSubgroup (isComplement'_innerOne_mult F X)

/-- Semidirect product isomorphism `(In(Aut A) ⊔ Mult A) ⋊ Aut_A X ≃* Aut(I(X, F))`. -/
noncomputable def semidirectAutEquiv :
    let N := innerAutSubgroup F X ⊔ multAutSubgroup F X
    let K := orderAutSubgroup F X
    N ⋊[(N.normalizerMonoidHom).comp (Subgroup.inclusion (N.normalizer_eq_top ▸ le_top))] K ≃*
      (IncidenceAlgebra F X ≃ₐ[F] IncidenceAlgebra F X) :=
  SemidirectProduct.mulEquivSubgroup (isComplement'_innerMult_order F X)

end OrderAut

/-! ### 4. Concrete Non-Vacuity Witness on the Boolean Diamond `Finset (Fin 2)` over `ℚ` -/

section Witness

/-- Non-vacuity witness on the 4-element Boolean diamond `Finset (Fin 2)` over `ℚ`:
`innerOneAutSubgroup`, `multAutSubgroup`, and `orderAutSubgroup` are all nontrivial, and
`Aut(I(Finset (Fin 2), ℚ))` decomposes as `(In₁ ⋊ Mult) ⋊ Aut_A X`. -/
theorem fin2_automorphism_witness :
    Nontrivial (innerOneAutSubgroup ℚ (Finset (Fin 2))) ∧
    Nontrivial (multAutSubgroup ℚ (Finset (Fin 2))) ∧
    Nontrivial (orderAutSubgroup ℚ (Finset (Fin 2))) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Nontrivial innerOneAutSubgroup: conjugate by `1 + e_{∅, {0}}`
    let g : IncidenceAlgebra ℚ (Finset (Fin 2)) := matrixUnit ℚ ∅ {0}
    have hg : g ∈ strictNonUnitalSubalgebra ℚ (Finset (Fin 2)) := by
      intro x
      simp only [g, matrixUnit_apply]
      split_ifs with h
      · exfalso
        exact absurd (h.1.symm.trans h.2.1) (by decide)
      · rfl
    have hu : IsUnit (1 + g) := isUnit_one_add_of_mem_strictIdeal hg
    let u : (IncidenceAlgebra ℚ (Finset (Fin 2)))ˣ := hu.unit
    have hu_val : (u : IncidenceAlgebra ℚ (Finset (Fin 2))) = 1 + g := IsUnit.unit_spec hu
    have hu_mem : (u : IncidenceAlgebra ℚ (Finset (Fin 2))) - 1 ∈
        strictNonUnitalSubalgebra ℚ (Finset (Fin 2)) := by
      rw [hu_val, add_sub_cancel_left]
      exact hg
    refine ⟨⟨1, Subgroup.one_mem _⟩, ⟨innerAut u, ⟨u, hu_mem, rfl⟩⟩, ?_⟩
    intro heq
    let e0 : IncidenceAlgebra ℚ (Finset (Fin 2)) := diagUnit ℚ ∅
    have h1 := congrArg (fun φ : innerOneAutSubgroup ℚ (Finset (Fin 2)) ↦ φ.val e0 ∅ {0}) heq
    let uinv : IncidenceAlgebra ℚ (Finset (Fin 2)) := (u⁻¹ : (IncidenceAlgebra ℚ (Finset (Fin 2)))ˣ)
    change e0 ∅ {0} = (uinv * e0 * (u : IncidenceAlgebra ℚ (Finset (Fin 2)))) ∅ {0} at h1
    have huinv_empty : uinv ∅ ∅ = 1 := by
      have := inv_mem_one_add_strictIdeal hu_mem ∅
      simp only [sub_apply, one_apply, ↓reduceIte, sub_eq_zero] at this
      exact this
    have hrhs : (uinv * e0 * (u : IncidenceAlgebra ℚ (Finset (Fin 2)))) ∅ {0} = 1 := by
      rw [mul_apply]
      have hIcc : Icc (∅ : Finset (Fin 2)) {0} = {∅, {0}} := by decide
      rw [hIcc, sum_pair (by decide)]
      have hterm1 : (uinv * e0) ∅ ∅ = 1 := by
        rw [mul_diagUnit_apply]
        simp [huinv_empty]
      have hterm2 : (uinv * e0) ∅ {0} = 0 := by
        rw [mul_diagUnit_apply]
        have : ({0} : Finset (Fin 2)) ≠ ∅ := by decide
        simp [this]
      rw [hterm1, hterm2, zero_mul, add_zero, one_mul, hu_val]
      simp [g, matrixUnit_apply]
    have hlhs : e0 ∅ {0} = 0 := by
      simp [e0, diagUnit_apply]
    rw [hlhs, hrhs] at h1
    exact zero_ne_one h1
  · -- Nontrivial multAutSubgroup: scale strict intervals by `(2 : ℚˣ)^(|t| - |s|)`
    let c : MultiplicativeCocycle ℚˣ (Finset (Fin 2)) :=
      { val := fun s t _ ↦ (Units.mk0 2 (by norm_num)) ^ (#t - #s : ℕ)
        mul_lt := fun s z t hsz hzt ↦ by
          have h1 : #s ≤ #z := card_le_card hsz.le
          have h2 : #z ≤ #t := card_le_card hzt.le
          rw [← pow_add]
          congr 1
          omega }
    refine ⟨1, MultiplicativeCocycle.toMultAutEquiv ℚ (Finset (Fin 2)) c, ?_⟩
    intro heq
    have hc : (1 : MultiplicativeCocycle ℚˣ (Finset (Fin 2))) = c :=
      (MultiplicativeCocycle.toMultAutEquiv ℚ (Finset (Fin 2))).injective
        ((map_one (MultiplicativeCocycle.toMultAutEquiv ℚ (Finset (Fin 2)))).trans heq)
    have hlt : (∅ : Finset (Fin 2)) < {0} := by decide
    have hval := congrArg (fun d : MultiplicativeCocycle ℚˣ (Finset (Fin 2)) ↦
      (d.val hlt : ℚ)) hc
    change (1 : ℚ) =
      ((Units.mk0 (2 : ℚ) (by norm_num) ^ (#({0} : Finset (Fin 2)) - #(∅ : Finset (Fin 2)))) :
        ℚˣ) at hval
    norm_num at hval
  · -- Nontrivial orderAutSubgroup: swap `0` and `1` in `Fin 2`
    let swapIso : Finset (Fin 2) ≃o Finset (Fin 2) :=
      { toEquiv := Equiv.finsetCongr (Equiv.swap (0 : Fin 2) 1)
        map_rel_iff' := by
          intro s t
          simp only [Equiv.finsetCongr_apply, Finset.map_subset_map] }
    refine ⟨⟨1, Subgroup.one_mem _⟩,
      ⟨orderAutEquiv ℚ (Finset (Fin 2)) swapIso, ⟨swapIso, rfl⟩⟩, ?_⟩
    intro heq
    have hswap : (1 : Finset (Fin 2) ≃o Finset (Fin 2)) = swapIso :=
      orderAutAntiHom_injective ℚ (Finset (Fin 2))
        (MulOpposite.op_injective.eq_iff.mpr (Subtype.ext_iff.mp heq))
    have h0 := congrArg (fun τ : Finset (Fin 2) ≃o Finset (Fin 2) ↦ τ {0}) hswap
    change ({0} : Finset (Fin 2)) = Equiv.finsetCongr (Equiv.swap (0 : Fin 2) 1) {0} at h0
    revert h0
    decide

end Witness

end IncidenceAlgebra
