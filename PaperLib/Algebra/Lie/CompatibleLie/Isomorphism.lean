module

public import PaperLib.Algebra.Lie.CompatibleLie.Basic
public import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Isomorphism Theorems, Component Centers, and Ideal Commutators

This module develops subalgebra element wrappers, kernels and ranges of compatible Lie algebra
homomorphisms, quotients and the First/Second/Third Isomorphism Theorems for compatible Lie
algebras, characterization and morphism-preservation of component Lie centers, and subalgebra /
ideal closure of commutators of ideals.

## Main declarations

* `CompatibleLie.CompatibleLieSubalgebra.Elem`: wrapper equipping a compatible Lie subalgebra with
  its induced compatible Lie algebra structure without orphan instances on `Subtype`.
* `CompatibleLie.CompatibleLieHom.ker`, `CompatibleLie.CompatibleLieHom.range`,
  `CompatibleLie.CompatibleLieIdeal.Quotient.lift`: kernel ideal, range subalgebra, and universal
  quotient homomorphism.
* `CompatibleLie.CompatibleLieHom.quotKerEquivRange`,
  `CompatibleLie.CompatibleLieHom.quotKerEquivOfSurjective`,
  `CompatibleLie.CompatibleLieSubalgebra.quotientInfEquivSupQuotient`,
  `CompatibleLie.CompatibleLieIdeal.quotientInfEquivSupQuotient`,
  `CompatibleLie.CompatibleLieIdeal.quotientQuotientEquivQuotient`,
  `CompatibleLie.CompatibleLieIdeal.quotEquivOfEq`: First, Second, and Third Isomorphism Theorems
  for compatible Lie algebras.
* `CompatibleLie.CompatibleLieAlgebra.center_toSubmodule_eq_inf_centers`,
  `CompatibleLie.CompatibleLieEquiv.{toFirstLieEquiv, toSecondLieEquiv}`,
  `CompatibleLie.CompatibleLieEquiv.{map_firstLie_center, map_secondLie_center}`,
  `CompatibleLie.CompatibleLieSkewEquiv.{toFirstSecondLieEquiv, toSecondFirstLieEquiv}`,
  `CompatibleLie.CompatibleLieSkewEquiv.{map_firstSecond_center, map_secondFirst_center}`:
  component center decomposition `Z(L) = Z(FirstLie L) ∩ Z(SecondLie L)` and preservation under
  isomorphisms and skew-isomorphisms.
* `CompatibleLie.CompatibleLieAlgebra.commutatorSubalgebra`,
  `CompatibleLie.CompatibleLieAlgebra.commutatorIdeal`: subalgebra `⟦I, J⟧` for ideals `I, J` and
  ideal `⟦L, I⟧` for an ideal `I`.

## References

* Manuel Ladra, Bernardo Leite da Cunha, Samuel A. Lopes, *A classification of nilpotent
  compatible Lie algebras*, arXiv:2406.04036 (2024) (source licensed under CC BY 4.0).
-/

public section

universe u v w

namespace CompatibleLie

open scoped CompatibleLie

section SubalgebraElem

/-- Wrapper equipping a compatible Lie subalgebra `S` of `L` with its induced compatible Lie
algebra structure without creating orphan instances on `Subtype`. -/
@[ext]
structure CompatibleLieSubalgebra.Elem {R : Type u} {L : Type v} [CommRing R] [AddCommGroup L]
    [Module R L] [CompatibleLieRing L] [CompatibleLieAlgebra R L]
    (S : CompatibleLieSubalgebra R L) where
  /-- Underlying element of `L`. -/
  val : L
  /-- Membership witness in `S`. -/
  mem : val ∈ S.toSubmodule

namespace CompatibleLieSubalgebra.Elem

variable {R : Type u} {L : Type v} [CommRing R] [AddCommGroup L] [Module R L]
  [CompatibleLieRing L] [CompatibleLieAlgebra R L] (S : CompatibleLieSubalgebra R L)

instance : AddCommGroup (CompatibleLieSubalgebra.Elem S) where
  add a b := ⟨a.val + b.val, S.toSubmodule.add_mem a.mem b.mem⟩
  zero := ⟨0, S.toSubmodule.zero_mem⟩
  neg a := ⟨-a.val, S.toSubmodule.neg_mem a.mem⟩
  sub a b := ⟨a.val - b.val, S.toSubmodule.sub_mem a.mem b.mem⟩
  nsmul n a := ⟨n • a.val, S.toSubmodule.nsmul_mem a.mem n⟩
  zsmul n a :=
    ⟨n • a.val, by simpa [Int.cast_smul_eq_zsmul] using S.toSubmodule.smul_mem (n : R) a.mem⟩
  add_assoc _ _ _ := by ext; exact add_assoc _ _ _
  zero_add _ := by ext; exact zero_add _
  add_zero _ := by ext; exact add_zero _
  nsmul_zero _ := by ext; exact zero_nsmul _
  nsmul_succ _ _ := by ext; exact succ_nsmul _ _
  sub_eq_add_neg _ _ := by ext; exact sub_eq_add_neg _ _
  zsmul_zero' _ := by ext; exact zero_zsmul _
  zsmul_succ' n a := by ext; exact SubNegMonoid.zsmul_succ' n a.val
  zsmul_neg' n a := by ext; exact SubNegMonoid.zsmul_neg' n a.val
  neg_add_cancel _ := by ext; exact neg_add_cancel _
  add_comm _ _ := by ext; exact add_comm _ _

instance : Module R (CompatibleLieSubalgebra.Elem S) where
  smul r a := ⟨r • a.val, S.toSubmodule.smul_mem r a.mem⟩
  one_smul _ := by ext; exact one_smul R _
  mul_smul r s _ := by ext; exact mul_smul r s _
  smul_zero r := by ext; exact smul_zero r
  smul_add r _ _ := by ext; exact smul_add r _ _
  add_smul r s _ := by ext; exact add_smul r s _
  zero_smul _ := by ext; exact zero_smul R _

@[simp] theorem zero_val : (0 : CompatibleLieSubalgebra.Elem S).val = 0 := rfl

@[simp] theorem add_val (a b : CompatibleLieSubalgebra.Elem S) :
    (a + b).val = a.val + b.val := rfl

@[simp] theorem neg_val (a : CompatibleLieSubalgebra.Elem S) : (-a).val = -a.val := rfl

@[simp] theorem sub_val (a b : CompatibleLieSubalgebra.Elem S) :
    (a - b).val = a.val - b.val := rfl

@[simp] theorem smul_val (r : R) (a : CompatibleLieSubalgebra.Elem S) :
    (r • a).val = r • a.val := rfl

instance : CompatibleLieRing (CompatibleLieSubalgebra.Elem S) where
  bracket₁ :=
    { toFun := fun a ↦
        { toFun := fun b ↦ ⟨⁅a.val, b.val⁆₁, S.bracket₁_mem' a.mem b.mem⟩
          map_add' := fun _ _ ↦ by ext; exact map_add (CompatibleLieRing.bracket₁ a.val) _ _
          map_zero' := by ext; exact map_zero (CompatibleLieRing.bracket₁ a.val) }
      map_add' := fun x y ↦ by
        ext b; exact DFunLike.congr_fun (map_add CompatibleLieRing.bracket₁ x.val y.val) b.val
      map_zero' := by
        ext b; exact DFunLike.congr_fun (map_zero (CompatibleLieRing.bracket₁ (L := L))) b.val }
  bracket₂ :=
    { toFun := fun a ↦
        { toFun := fun b ↦ ⟨⁅a.val, b.val⁆₂, S.bracket₂_mem' a.mem b.mem⟩
          map_add' := fun _ _ ↦ by ext; exact map_add (CompatibleLieRing.bracket₂ a.val) _ _
          map_zero' := by ext; exact map_zero (CompatibleLieRing.bracket₂ a.val) }
      map_add' := fun x y ↦ by
        ext b; exact DFunLike.congr_fun (map_add CompatibleLieRing.bracket₂ x.val y.val) b.val
      map_zero' := by
        ext b; exact DFunLike.congr_fun (map_zero (CompatibleLieRing.bracket₂ (L := L))) b.val }
  bracket₁_self _ := by ext; exact CompatibleLieRing.bracket₁_self _
  leibniz₁ a b c := by ext; exact CompatibleLieRing.leibniz₁ a.val b.val c.val
  bracket₂_self _ := by ext; exact CompatibleLieRing.bracket₂_self _
  leibniz₂ a b c := by ext; exact CompatibleLieRing.leibniz₂ a.val b.val c.val
  mixed_jacobi a b c := by ext; exact CompatibleLieRing.mixed_jacobi a.val b.val c.val

instance : CompatibleLieAlgebra R (CompatibleLieSubalgebra.Elem S) where
  lie₁_smul r a b := by ext; exact CompatibleLieAlgebra.lie₁_smul r a.val b.val
  lie₂_smul r a b := by ext; exact CompatibleLieAlgebra.lie₂_smul r a.val b.val

@[simp] theorem bracket₁_val (a b : CompatibleLieSubalgebra.Elem S) :
    (⁅a, b⁆₁ : CompatibleLieSubalgebra.Elem S).val = ⁅a.val, b.val⁆₁ := rfl

@[simp] theorem bracket₂_val (a b : CompatibleLieSubalgebra.Elem S) :
    (⁅a, b⁆₂ : CompatibleLieSubalgebra.Elem S).val = ⁅a.val, b.val⁆₂ := rfl

/-- Inclusion homomorphism `S.Elem → L`. -/
def subtypeHom : CompatibleLieHom R (CompatibleLieSubalgebra.Elem S) L where
  toLinearMap :=
    { toFun := CompatibleLieSubalgebra.Elem.val
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  map_bracket₁' _ _ := rfl
  map_bracket₂' _ _ := rfl

@[simp]
theorem subtypeHom_apply (a : CompatibleLieSubalgebra.Elem S) : subtypeHom S a = a.val := by
  unfold subtypeHom; rfl

theorem subtypeHom_injective : Function.Injective (subtypeHom S) :=
  fun _ _ h ↦ CompatibleLieSubalgebra.Elem.ext h

theorem range_subtypeHom : LinearMap.range (subtypeHom S).toLinearMap = S.toSubmodule := by
  ext x
  exact ⟨fun ⟨a, ha⟩ ↦ ha ▸ a.mem, fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩

/-- Canonical `R`-linear equivalence `S.Elem ≃ₗ[R] S.toSubmodule`. -/
@[expose]
def linearEquiv : CompatibleLieSubalgebra.Elem S ≃ₗ[R] S.toSubmodule where
  toFun a := ⟨a.val, a.mem⟩
  invFun a := ⟨a.val, a.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end CompatibleLieSubalgebra.Elem

end SubalgebraElem

section IsomorphismTheorems

variable {R : Type u} {L : Type v} {L' : Type w} [CommRing R]
  [AddCommGroup L] [Module R L] [CompatibleLieRing L] [CompatibleLieAlgebra R L]
  [AddCommGroup L'] [Module R L'] [CompatibleLieRing L'] [CompatibleLieAlgebra R L']

namespace CompatibleLieHom

/-- The kernel of a compatible Lie algebra homomorphism as a compatible Lie ideal of `L`. -/
def ker (f : CompatibleLieHom R L L') : CompatibleLieIdeal R L where
  toSubmodule := LinearMap.ker f.toLinearMap
  bracket₁_mem_left' x {y} hy := by
    change f ⁅x, y⁆₁ = 0
    have hy0 : f y = 0 := hy
    rw [f.map_bracket₁, hy0, map_zero]
  bracket₂_mem_left' x {y} hy := by
    change f ⁅x, y⁆₂ = 0
    have hy0 : f y = 0 := hy
    rw [f.map_bracket₂, hy0, map_zero]

omit [CompatibleLieAlgebra R L] [CompatibleLieAlgebra R L'] in
@[simp]
theorem ker_toSubmodule (f : CompatibleLieHom R L L') :
    f.ker.toSubmodule = LinearMap.ker f.toLinearMap := by
  unfold ker; rfl

omit [CompatibleLieAlgebra R L] [CompatibleLieAlgebra R L'] in
theorem mem_ker (f : CompatibleLieHom R L L') (x : L) :
    x ∈ f.ker.toSubmodule ↔ f x = 0 := by
  rw [ker_toSubmodule]; rfl

omit [CompatibleLieAlgebra R L] [CompatibleLieAlgebra R L'] in
theorem ker_eq_bot_iff_injective (f : CompatibleLieHom R L L') :
    f.ker.toSubmodule = ⊥ ↔ Function.Injective f := by
  rw [ker_toSubmodule]; exact LinearMap.ker_eq_bot

/-- The range of a compatible Lie algebra homomorphism as a compatible Lie subalgebra of `L'`. -/
def range (f : CompatibleLieHom R L L') : CompatibleLieSubalgebra R L' where
  toSubmodule := LinearMap.range f.toLinearMap
  bracket₁_mem' := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨⁅x, y⁆₁, f.map_bracket₁ x y⟩
  bracket₂_mem' := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨⁅x, y⁆₂, f.map_bracket₂ x y⟩

omit [CompatibleLieAlgebra R L] [CompatibleLieAlgebra R L'] in
@[simp]
theorem range_toSubmodule (f : CompatibleLieHom R L L') :
    f.range.toSubmodule = LinearMap.range f.toLinearMap := by
  unfold range; rfl

omit [CompatibleLieAlgebra R L] [CompatibleLieAlgebra R L'] in
theorem mem_range (f : CompatibleLieHom R L L') (y : L') :
    y ∈ f.range.toSubmodule ↔ ∃ x : L, f x = y := by
  rw [range_toSubmodule]; rfl

omit [CompatibleLieAlgebra R L] [CompatibleLieAlgebra R L'] in
theorem range_eq_top_iff_surjective (f : CompatibleLieHom R L L') :
    f.range.toSubmodule = ⊤ ↔ Function.Surjective f := by
  rw [range_toSubmodule]; exact LinearMap.range_eq_top

/-- Corestriction of a compatible Lie algebra homomorphism `f : L → L'` to its range. -/
def rangeRestrict (f : CompatibleLieHom R L L') : CompatibleLieHom R L f.range.Elem where
  toLinearMap :=
    { toFun := fun x ↦ ⟨f x, by rw [range_toSubmodule]; exact ⟨x, rfl⟩⟩
      map_add' := fun x y ↦ by ext; exact map_add f x y
      map_smul' := fun r x ↦ by ext; exact map_smul f r x }
  map_bracket₁' x y := by ext; exact f.map_bracket₁ x y
  map_bracket₂' x y := by ext; exact f.map_bracket₂ x y

omit [CompatibleLieAlgebra R L] in
@[simp]
theorem rangeRestrict_apply_val (f : CompatibleLieHom R L L') (x : L) :
    (f.rangeRestrict x).val = f x := by
  unfold rangeRestrict; rfl

end CompatibleLieHom

namespace CompatibleLieIdeal

/-- Preimage of a compatible Lie ideal along a compatible Lie homomorphism. -/
def comap (f : CompatibleLieHom R L L') (I : CompatibleLieIdeal R L') :
    CompatibleLieIdeal R L where
  toSubmodule := I.toSubmodule.comap f.toLinearMap
  bracket₁_mem_left' x {y} hy := by
    change f ⁅x, y⁆₁ ∈ I.toSubmodule
    rw [f.map_bracket₁]
    exact I.bracket₁_mem_left' (f x) hy
  bracket₂_mem_left' x {y} hy := by
    change f ⁅x, y⁆₂ ∈ I.toSubmodule
    rw [f.map_bracket₂]
    exact I.bracket₂_mem_left' (f x) hy

omit [CompatibleLieAlgebra R L] [CompatibleLieAlgebra R L'] in
@[simp]
theorem comap_toSubmodule (f : CompatibleLieHom R L L') (I : CompatibleLieIdeal R L') :
    (I.comap f).toSubmodule = I.toSubmodule.comap f.toLinearMap := by
  unfold comap; rfl

omit [CompatibleLieAlgebra R L] [CompatibleLieAlgebra R L'] in
theorem mem_comap (f : CompatibleLieHom R L L') (I : CompatibleLieIdeal R L') (x : L) :
    x ∈ (I.comap f).toSubmodule ↔ f x ∈ I.toSubmodule := by
  rw [comap_toSubmodule]; rfl

/-- Sum of two compatible Lie ideals `I` and `J`, realized as a compatible Lie ideal. -/
def sup (I J : CompatibleLieIdeal R L) : CompatibleLieIdeal R L where
  toSubmodule := I.toSubmodule ⊔ J.toSubmodule
  bracket₁_mem_left' x {y} hy := by
    rcases Submodule.mem_sup.mp hy with ⟨a, ha, b, hb, rfl⟩
    rw [map_add]
    exact Submodule.add_mem _
      (Submodule.mem_sup_left (I.bracket₁_mem_left' x ha))
      (Submodule.mem_sup_right (J.bracket₁_mem_left' x hb))
  bracket₂_mem_left' x {y} hy := by
    rcases Submodule.mem_sup.mp hy with ⟨a, ha, b, hb, rfl⟩
    rw [map_add]
    exact Submodule.add_mem _
      (Submodule.mem_sup_left (I.bracket₂_mem_left' x ha))
      (Submodule.mem_sup_right (J.bracket₂_mem_left' x hb))

omit [CompatibleLieAlgebra R L] in
@[simp]
theorem sup_toSubmodule (I J : CompatibleLieIdeal R L) :
    (I.sup J).toSubmodule = I.toSubmodule ⊔ J.toSubmodule := by
  unfold sup; rfl

/-- Universal property of the compatible Lie quotient `L ⧸ I`. -/
def Quotient.lift (I : CompatibleLieIdeal R L) (f : CompatibleLieHom R L L')
    (h : I.toSubmodule ≤ f.ker.toSubmodule) :
    CompatibleLieHom R (L ⧸ I.toSubmodule) L' where
  toLinearMap := I.toSubmodule.liftQ f.toLinearMap h
  map_bracket₁' a b := by
    induction a using Submodule.Quotient.induction_on with
    | H x =>
      induction b using Submodule.Quotient.induction_on with
      | H y =>
        change f ⁅x, y⁆₁ = ⁅f x, f y⁆₁
        exact f.map_bracket₁ x y
  map_bracket₂' a b := by
    induction a using Submodule.Quotient.induction_on with
    | H x =>
      induction b using Submodule.Quotient.induction_on with
      | H y =>
        change f ⁅x, y⁆₂ = ⁅f x, f y⁆₂
        exact f.map_bracket₂ x y

omit [CompatibleLieAlgebra R L'] in
@[simp]
theorem Quotient.lift_mk (I : CompatibleLieIdeal R L) (f : CompatibleLieHom R L L')
    (h : I.toSubmodule ≤ f.ker.toSubmodule) (x : L) :
    Quotient.lift I f h (Submodule.Quotient.mk x) = f x := by
  unfold Quotient.lift; rfl

/-- Compatible Lie algebra equivalence between quotients by equal ideals. -/
noncomputable def quotEquivOfEq {I J : CompatibleLieIdeal R L}
    (h : I.toSubmodule = J.toSubmodule) :
    CompatibleLieEquiv R (L ⧸ I.toSubmodule) (L ⧸ J.toSubmodule) where
  toLinearEquiv := Submodule.quotEquivOfEq I.toSubmodule J.toSubmodule h
  map_bracket₁' a b := by
    induction a using Submodule.Quotient.induction_on with
    | H x =>
      induction b using Submodule.Quotient.induction_on with
      | H y => rfl
  map_bracket₂' a b := by
    induction a using Submodule.Quotient.induction_on with
    | H x =>
      induction b using Submodule.Quotient.induction_on with
      | H y => rfl

@[simp]
theorem quotEquivOfEq_mk {I J : CompatibleLieIdeal R L}
    (h : I.toSubmodule = J.toSubmodule) (x : L) :
    quotEquivOfEq h (Submodule.Quotient.mk x) = Submodule.Quotient.mk x := by
  unfold quotEquivOfEq; rfl

end CompatibleLieIdeal

/-- **First Isomorphism Theorem** for compatible Lie algebras: `L ⧸ f.ker ≃ f.range`. -/
noncomputable def CompatibleLieHom.quotKerEquivRange (f : CompatibleLieHom R L L') :
    CompatibleLieEquiv R (L ⧸ f.ker.toSubmodule) f.range.Elem where
  toLinearEquiv :=
    (f.toLinearMap.quotKerEquivRange).trans (CompatibleLieSubalgebra.Elem.linearEquiv f.range).symm
  map_bracket₁' a b := by
    induction a using Submodule.Quotient.induction_on with
    | H x =>
      induction b using Submodule.Quotient.induction_on with
      | H y =>
        ext
        change (f.toLinearMap.quotKerEquivRange (Submodule.Quotient.mk ⁅x, y⁆₁) : L') =
          ⁅(f.toLinearMap.quotKerEquivRange (Submodule.Quotient.mk x) : L'),
            (f.toLinearMap.quotKerEquivRange (Submodule.Quotient.mk y) : L')⁆₁
        simp only [LinearMap.quotKerEquivRange_apply_mk]
        exact f.map_bracket₁ x y
  map_bracket₂' a b := by
    induction a using Submodule.Quotient.induction_on with
    | H x =>
      induction b using Submodule.Quotient.induction_on with
      | H y =>
        ext
        change (f.toLinearMap.quotKerEquivRange (Submodule.Quotient.mk ⁅x, y⁆₂) : L') =
          ⁅(f.toLinearMap.quotKerEquivRange (Submodule.Quotient.mk x) : L'),
            (f.toLinearMap.quotKerEquivRange (Submodule.Quotient.mk y) : L')⁆₂
        simp only [LinearMap.quotKerEquivRange_apply_mk]
        exact f.map_bracket₂ x y

@[simp]
theorem CompatibleLieHom.quotKerEquivRange_apply_mk (f : CompatibleLieHom R L L') (x : L) :
    (f.quotKerEquivRange (Submodule.Quotient.mk x)).val = f x := by
  unfold CompatibleLieHom.quotKerEquivRange
  exact LinearMap.quotKerEquivRange_apply_mk f.toLinearMap x

/-- **First Isomorphism Theorem** (surjective form): if `f : L → L'` is surjective, then
`L ⧸ f.ker ≃ L'`. -/
noncomputable def CompatibleLieHom.quotKerEquivOfSurjective (f : CompatibleLieHom R L L')
    (hf : Function.Surjective f) :
    CompatibleLieEquiv R (L ⧸ f.ker.toSubmodule) L' where
  toLinearEquiv := f.toLinearMap.quotKerEquivOfSurjective hf
  map_bracket₁' a b := by
    induction a using Submodule.Quotient.induction_on with
    | H x =>
      induction b using Submodule.Quotient.induction_on with
      | H y =>
        change f ⁅x, y⁆₁ = ⁅f x, f y⁆₁
        exact f.map_bracket₁ x y
  map_bracket₂' a b := by
    induction a using Submodule.Quotient.induction_on with
    | H x =>
      induction b using Submodule.Quotient.induction_on with
      | H y =>
        change f ⁅x, y⁆₂ = ⁅f x, f y⁆₂
        exact f.map_bracket₂ x y

omit [CompatibleLieAlgebra R L'] in
@[simp]
theorem CompatibleLieHom.quotKerEquivOfSurjective_apply_mk (f : CompatibleLieHom R L L')
    (hf : Function.Surjective f) (x : L) :
    f.quotKerEquivOfSurjective hf (Submodule.Quotient.mk x) = f x := by
  unfold CompatibleLieHom.quotKerEquivOfSurjective
  exact LinearMap.quotKerEquivOfSurjective_apply_mk f.toLinearMap hf x

/-- Sum `S ⊔ I` of a compatible Lie subalgebra `S` and a compatible Lie ideal `I`, realized as a
compatible Lie subalgebra of `L`. -/
def CompatibleLieSubalgebra.supIdeal (S : CompatibleLieSubalgebra R L)
    (I : CompatibleLieIdeal R L) : CompatibleLieSubalgebra R L where
  toSubmodule := S.toSubmodule ⊔ I.toSubmodule
  bracket₁_mem' := by
    rintro x y hx hy
    rcases Submodule.mem_sup.mp hx with ⟨sx, hsx, ix, hix, rfl⟩
    rcases Submodule.mem_sup.mp hy with ⟨sy, hsy, iy, hiy, rfl⟩
    have hsplit : (⁅sx + ix, sy + iy⁆₁ : L) =
        ⁅sx, sy⁆₁ + (⁅sx, iy⁆₁ + (⁅ix, sy⁆₁ + ⁅ix, iy⁆₁)) := by
      simp only [map_add, AddMonoidHom.add_apply]; abel
    rw [hsplit]
    refine Submodule.add_mem _ (Submodule.mem_sup_left (S.bracket₁_mem' hsx hsy))
      (Submodule.mem_sup_right (Submodule.add_mem _ (I.bracket₁_mem_left' sx hiy)
        (Submodule.add_mem _ (I.bracket₁_mem_right hix sy) (I.bracket₁_mem_left' ix hiy))))
  bracket₂_mem' := by
    rintro x y hx hy
    rcases Submodule.mem_sup.mp hx with ⟨sx, hsx, ix, hix, rfl⟩
    rcases Submodule.mem_sup.mp hy with ⟨sy, hsy, iy, hiy, rfl⟩
    have hsplit : (⁅sx + ix, sy + iy⁆₂ : L) =
        ⁅sx, sy⁆₂ + (⁅sx, iy⁆₂ + (⁅ix, sy⁆₂ + ⁅ix, iy⁆₂)) := by
      simp only [map_add, AddMonoidHom.add_apply]; abel
    rw [hsplit]
    refine Submodule.add_mem _ (Submodule.mem_sup_left (S.bracket₂_mem' hsx hsy))
      (Submodule.mem_sup_right (Submodule.add_mem _ (I.bracket₂_mem_left' sx hiy)
        (Submodule.add_mem _ (I.bracket₂_mem_right hix sy) (I.bracket₂_mem_left' ix hiy))))

omit [CompatibleLieAlgebra R L] in
@[simp]
theorem CompatibleLieSubalgebra.supIdeal_toSubmodule (S : CompatibleLieSubalgebra R L)
    (I : CompatibleLieIdeal R L) :
    (S.supIdeal I).toSubmodule = S.toSubmodule ⊔ I.toSubmodule := by
  unfold supIdeal; rfl

private noncomputable def secondIsoHelper
    (S : CompatibleLieSubalgebra R L) (T : CompatibleLieSubalgebra R L)
    (I : CompatibleLieIdeal R L)
    (hT : T.toSubmodule = S.toSubmodule ⊔ I.toSubmodule) :
    CompatibleLieEquiv R
      (S.Elem ⧸ (I.comap (CompatibleLieSubalgebra.Elem.subtypeHom S)).toSubmodule)
      (T.Elem ⧸ (I.comap (CompatibleLieSubalgebra.Elem.subtypeHom T)).toSubmodule) :=
  let J₁ := (I.comap (CompatibleLieSubalgebra.Elem.subtypeHom S)).toSubmodule
  let J₂ := (I.comap (CompatibleLieSubalgebra.Elem.subtypeHom T)).toSubmodule
  let hle : S.toSubmodule ≤ T.toSubmodule := hT ▸ le_sup_left
  let incl : S.Elem →ₗ[R] T.Elem :=
    { toFun := fun s ↦ ⟨s.val, hle s.mem⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let qMap : S.Elem ⧸ J₁ →ₗ[R] T.Elem ⧸ J₂ :=
    Submodule.liftQ J₁ (J₂.mkQ.comp incl) fun s hs ↦ by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      exact hs
  have hbij : Function.Bijective qMap := by
    refine ⟨(LinearMap.ker_eq_bot.mp (eq_bot_iff.mpr fun a ha ↦ ?_)), fun b ↦ ?_⟩
    · induction a using Submodule.Quotient.induction_on with
      | H s =>
        rw [LinearMap.mem_ker] at ha
        change Submodule.Quotient.mk (incl s) = (0 : T.Elem ⧸ J₂) at ha
        rw [Submodule.Quotient.mk_eq_zero] at ha
        rw [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero]
        exact ha
    · induction b using Submodule.Quotient.induction_on with
      | H y =>
        have hy' : y.val ∈ S.toSubmodule ⊔ I.toSubmodule := hT ▸ y.mem
        rcases Submodule.mem_sup.mp hy' with ⟨s, hs, i, hi, hy⟩
        refine ⟨Submodule.Quotient.mk ⟨s, hs⟩, ?_⟩
        change Submodule.Quotient.mk (incl ⟨s, hs⟩) = Submodule.Quotient.mk y
        rw [Submodule.Quotient.eq]
        change s - y.val ∈ I.toSubmodule
        have hdiff : s - y.val = -i := by rw [← hy]; abel
        rw [hdiff]
        exact I.toSubmodule.neg_mem hi
  { toLinearEquiv := LinearEquiv.ofBijective qMap hbij
    map_bracket₁' := fun a b ↦ by
      induction a using Submodule.Quotient.induction_on with
      | H x =>
        induction b using Submodule.Quotient.induction_on with
        | H y => rfl
    map_bracket₂' := fun a b ↦ by
      induction a using Submodule.Quotient.induction_on with
      | H x =>
        induction b using Submodule.Quotient.induction_on with
        | H y => rfl }

/-- **Second Isomorphism Theorem** for compatible Lie algebras (subalgebra and ideal):
`S ⧸ (S ∩ I) ≃ (S + I) ⧸ I`. -/
noncomputable def CompatibleLieSubalgebra.quotientInfEquivSupQuotient
    (S : CompatibleLieSubalgebra R L) (I : CompatibleLieIdeal R L) :
    CompatibleLieEquiv R
      (S.Elem ⧸ (I.comap (CompatibleLieSubalgebra.Elem.subtypeHom S)).toSubmodule)
      ((S.supIdeal I).Elem ⧸
        (I.comap (CompatibleLieSubalgebra.Elem.subtypeHom (S.supIdeal I))).toSubmodule) :=
  secondIsoHelper S (S.supIdeal I) I (S.supIdeal_toSubmodule I)

@[simp]
theorem CompatibleLieSubalgebra.quotientInfEquivSupQuotient_apply_mk_val
    (S : CompatibleLieSubalgebra R L) (I : CompatibleLieIdeal R L) (s : S.Elem) :
    S.quotientInfEquivSupQuotient I (Submodule.Quotient.mk s) =
      Submodule.Quotient.mk
        ⟨s.val, by rw [S.supIdeal_toSubmodule]; exact Submodule.mem_sup_left s.mem⟩ := by
  unfold CompatibleLieSubalgebra.quotientInfEquivSupQuotient secondIsoHelper
  rfl

/-- **Second Isomorphism Theorem** for compatible Lie ideals:
`I ⧸ (I ∩ J) ≃ (I + J) ⧸ J`. -/
noncomputable def CompatibleLieIdeal.quotientInfEquivSupQuotient
    (I J : CompatibleLieIdeal R L) :
    CompatibleLieEquiv R
      (I.toSubalgebra.Elem ⧸
        (J.comap (CompatibleLieSubalgebra.Elem.subtypeHom I.toSubalgebra)).toSubmodule)
      ((I.sup J).toSubalgebra.Elem ⧸
        (J.comap (CompatibleLieSubalgebra.Elem.subtypeHom (I.sup J).toSubalgebra)).toSubmodule) :=
  secondIsoHelper I.toSubalgebra (I.sup J).toSubalgebra J
    (by rw [CompatibleLieIdeal.toSubalgebra_toSubmodule, I.sup_toSubmodule,
      CompatibleLieIdeal.toSubalgebra_toSubmodule])

/-- Image of a compatible Lie ideal `J` in the quotient `L ⧸ I`. -/
def CompatibleLieIdeal.mapQ (I J : CompatibleLieIdeal R L) :
    CompatibleLieIdeal R (L ⧸ I.toSubmodule) where
  toSubmodule := J.toSubmodule.map I.toSubmodule.mkQ
  bracket₁_mem_left' x {y} hy := by
    induction x using Submodule.Quotient.induction_on with
    | H x =>
      rcases Submodule.mem_map.mp hy with ⟨j, hj, rfl⟩
      exact ⟨⁅x, j⁆₁, J.bracket₁_mem_left' x hj, rfl⟩
  bracket₂_mem_left' x {y} hy := by
    induction x using Submodule.Quotient.induction_on with
    | H x =>
      rcases Submodule.mem_map.mp hy with ⟨j, hj, rfl⟩
      exact ⟨⁅x, j⁆₂, J.bracket₂_mem_left' x hj, rfl⟩

@[simp]
theorem CompatibleLieIdeal.mapQ_toSubmodule (I J : CompatibleLieIdeal R L) :
    (I.mapQ J).toSubmodule = J.toSubmodule.map I.toSubmodule.mkQ := by
  unfold CompatibleLieIdeal.mapQ; rfl

/-- **Third Isomorphism Theorem** for compatible Lie algebras: if `I ≤ J`, then
`(L ⧸ I) ⧸ (J / I) ≃ L ⧸ J`. -/
noncomputable def CompatibleLieIdeal.quotientQuotientEquivQuotient
    {I J : CompatibleLieIdeal R L} (h : I.toSubmodule ≤ J.toSubmodule) :
    CompatibleLieEquiv R ((L ⧸ I.toSubmodule) ⧸ (I.mapQ J).toSubmodule) (L ⧸ J.toSubmodule) where
  toLinearEquiv :=
    (Submodule.quotEquivOfEq _ _ (I.mapQ_toSubmodule J)).trans
      (Submodule.quotientQuotientEquivQuotient I.toSubmodule J.toSubmodule h)
  map_bracket₁' a b := by
    induction a using Submodule.Quotient.induction_on with
    | H a' =>
      induction a' using Submodule.Quotient.induction_on with
      | H x =>
        induction b using Submodule.Quotient.induction_on with
        | H b' =>
          induction b' using Submodule.Quotient.induction_on with
          | H y => rfl
  map_bracket₂' a b := by
    induction a using Submodule.Quotient.induction_on with
    | H a' =>
      induction a' using Submodule.Quotient.induction_on with
      | H x =>
        induction b using Submodule.Quotient.induction_on with
        | H b' =>
          induction b' using Submodule.Quotient.induction_on with
          | H y => rfl

@[simp]
theorem CompatibleLieIdeal.quotientQuotientEquivQuotient_apply_mk_mk
    {I J : CompatibleLieIdeal R L} (h : I.toSubmodule ≤ J.toSubmodule) (x : L) :
    CompatibleLieIdeal.quotientQuotientEquivQuotient h
        (Submodule.Quotient.mk (Submodule.Quotient.mk x)) =
      Submodule.Quotient.mk x := by
  unfold CompatibleLieIdeal.quotientQuotientEquivQuotient
  exact Submodule.quotientQuotientEquivQuotientAux_mk_mk I.toSubmodule J.toSubmodule h x

end IsomorphismTheorems

section ComponentCenters

variable {R : Type u} {L : Type v} {L' : Type w} [CommRing R]
  [AddCommGroup L] [Module R L] [CompatibleLieRing L] [CompatibleLieAlgebra R L]
  [AddCommGroup L'] [Module R L'] [CompatibleLieRing L'] [CompatibleLieAlgebra R L']

theorem CompatibleLieAlgebra.mem_center_iff_mem_component_centers (x : L) :
    x ∈ (CompatibleLieAlgebra.center R L).toSubmodule ↔
      (CompatibleLieAlgebra.FirstLie.linearEquiv (R := R)).symm x ∈
          LieAlgebra.center R (CompatibleLieAlgebra.FirstLie L) ∧
        (CompatibleLieAlgebra.SecondLie.linearEquiv (R := R)).symm x ∈
          LieAlgebra.center R (CompatibleLieAlgebra.SecondLie L) := by
  rw [CompatibleLieAlgebra.mem_center_iff]
  simp only [LieAlgebra.center, LieModule.mem_maxTrivSubmodule,
    CompatibleLieAlgebra.FirstLie.linearEquiv_symm_apply,
    CompatibleLieAlgebra.SecondLie.linearEquiv_symm_apply]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun y ↦ ?_, fun y ↦ ?_⟩
    · ext
      change ⁅y.val, x⁆₁ = 0
      rw [CompatibleLieAlgebra.bracket₁_skew, h1 y.val, neg_zero]
    · ext
      change ⁅y.val, x⁆₂ = 0
      rw [CompatibleLieAlgebra.bracket₂_skew, h2 y.val, neg_zero]
  · rintro ⟨h1, h2⟩
    refine ⟨fun y ↦ ?_, fun y ↦ ?_⟩
    · rw [CompatibleLieAlgebra.bracket₁_skew]
      have hy := congr_arg CompatibleLieAlgebra.FirstLie.val (h1 ⟨y⟩)
      change ⁅y, x⁆₁ = 0 at hy
      rw [hy, neg_zero]
    · rw [CompatibleLieAlgebra.bracket₂_skew]
      have hy := congr_arg CompatibleLieAlgebra.SecondLie.val (h2 ⟨y⟩)
      change ⁅y, x⁆₂ = 0 at hy
      rw [hy, neg_zero]

end ComponentCenters

section CenterInf

variable (R : Type u) (L : Type v) [CommRing R]
  [AddCommGroup L] [Module R L] [CompatibleLieRing L] [CompatibleLieAlgebra R L]

/-- `Z(L) = Z(FirstLie L) ∩ Z(SecondLie L)` inside `L`. -/
theorem CompatibleLieAlgebra.center_toSubmodule_eq_inf_centers :
    (CompatibleLieAlgebra.center R L).toSubmodule =
      (LieAlgebra.center R (CompatibleLieAlgebra.FirstLie L)).toSubmodule.map
          (CompatibleLieAlgebra.FirstLie.linearEquiv (R := R)).toLinearMap ⊓
        (LieAlgebra.center R (CompatibleLieAlgebra.SecondLie L)).toSubmodule.map
          (CompatibleLieAlgebra.SecondLie.linearEquiv (R := R)).toLinearMap := by
  ext x
  simp only [Submodule.mem_inf, Submodule.mem_map, LinearEquiv.coe_toLinearMap,
    LieSubmodule.mem_toSubmodule, CompatibleLieAlgebra.FirstLie.linearEquiv_apply,
    CompatibleLieAlgebra.SecondLie.linearEquiv_apply,
    CompatibleLieAlgebra.mem_center_iff_mem_component_centers]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨⟨x⟩, h1, rfl⟩, ⟨⟨x⟩, h2, rfl⟩⟩
  · rintro ⟨⟨a, ha, rfl⟩, ⟨b, hb, hba⟩⟩
    exact ⟨ha, by simpa [← hba] using hb⟩

end CenterInf

section ComponentCenters

variable {R : Type u} {L : Type v} {L' : Type w} [CommRing R]
  [AddCommGroup L] [Module R L] [CompatibleLieRing L] [CompatibleLieAlgebra R L]
  [AddCommGroup L'] [Module R L'] [CompatibleLieRing L'] [CompatibleLieAlgebra R L']

private theorem lieEquiv_map_center {M N : Type*} [LieRing M] [LieAlgebra R M]
    [LieRing N] [LieAlgebra R N] (e : M ≃ₗ⁅R⁆ N) :
    (LieAlgebra.center R M).toSubmodule.map (e : M →ₗ[R] N) =
      (LieAlgebra.center R N).toSubmodule := by
  ext y
  simp only [Submodule.mem_map, LieSubmodule.mem_toSubmodule, LieAlgebra.center,
    LieModule.mem_maxTrivSubmodule]
  constructor
  · rintro ⟨x, hx, rfl⟩ z
    have hz := e.toLieHom.map_lie (e.symm z) x
    change e ⁅e.symm z, x⁆ = ⁅e (e.symm z), e x⁆ at hz
    change ⁅z, e x⁆ = 0
    rw [← e.apply_symm_apply z, ← hz, hx (e.symm z), map_zero]
  · intro hy
    refine ⟨e.symm y, fun z ↦ e.injective ?_, e.apply_symm_apply y⟩
    have hz := e.toLieHom.map_lie z (e.symm y)
    change e ⁅z, e.symm y⁆ = ⁅e z, e (e.symm y)⁆ at hz
    change e ⁅z, e.symm y⁆ = e 0
    rw [hz, e.apply_symm_apply, hy (e z), map_zero]

/-- Underlying Lie algebra equivalence `FirstLie L ≃ₗ⁅R⁆ FirstLie L'` induced by a compatible Lie
isomorphism. -/
def CompatibleLieEquiv.toFirstLieEquiv (f : CompatibleLieEquiv R L L') :
    CompatibleLieAlgebra.FirstLie L ≃ₗ⁅R⁆ CompatibleLieAlgebra.FirstLie L' where
  toLinearMap :=
    ((CompatibleLieAlgebra.FirstLie.linearEquiv (R := R)).symm.toLinearMap.comp
      f.toLinearEquiv.toLinearMap).comp
      (CompatibleLieAlgebra.FirstLie.linearEquiv (R := R)).toLinearMap
  invFun := fun y ↦ ⟨f.symm y.val⟩
  left_inv x := by ext; exact f.symm_apply_apply x.val
  right_inv y := by ext; exact f.apply_symm_apply y.val
  map_lie' {x y} := by
    ext
    change f ⁅x.val, y.val⁆₁ = ⁅f x.val, f y.val⁆₁
    exact f.map_bracket₁ x.val y.val

/-- Underlying Lie algebra equivalence `SecondLie L ≃ₗ⁅R⁆ SecondLie L'` induced by a compatible
Lie isomorphism. -/
def CompatibleLieEquiv.toSecondLieEquiv (f : CompatibleLieEquiv R L L') :
    CompatibleLieAlgebra.SecondLie L ≃ₗ⁅R⁆ CompatibleLieAlgebra.SecondLie L' where
  toLinearMap :=
    ((CompatibleLieAlgebra.SecondLie.linearEquiv (R := R)).symm.toLinearMap.comp
      f.toLinearEquiv.toLinearMap).comp
      (CompatibleLieAlgebra.SecondLie.linearEquiv (R := R)).toLinearMap
  invFun := fun y ↦ ⟨f.symm y.val⟩
  left_inv x := by ext; exact f.symm_apply_apply x.val
  right_inv y := by ext; exact f.apply_symm_apply y.val
  map_lie' {x y} := by
    ext
    change f ⁅x.val, y.val⁆₂ = ⁅f x.val, f y.val⁆₂
    exact f.map_bracket₂ x.val y.val

/-- A compatible Lie isomorphism maps `Z(FirstLie L)` onto `Z(FirstLie L')`. -/
theorem CompatibleLieEquiv.map_firstLie_center (f : CompatibleLieEquiv R L L') :
    (LieAlgebra.center R (CompatibleLieAlgebra.FirstLie L)).toSubmodule.map
        (f.toFirstLieEquiv : CompatibleLieAlgebra.FirstLie L →ₗ[R]
          CompatibleLieAlgebra.FirstLie L') =
      (LieAlgebra.center R (CompatibleLieAlgebra.FirstLie L')).toSubmodule :=
  lieEquiv_map_center f.toFirstLieEquiv

/-- A compatible Lie isomorphism maps `Z(SecondLie L)` onto `Z(SecondLie L')`. -/
theorem CompatibleLieEquiv.map_secondLie_center (f : CompatibleLieEquiv R L L') :
    (LieAlgebra.center R (CompatibleLieAlgebra.SecondLie L)).toSubmodule.map
        (f.toSecondLieEquiv : CompatibleLieAlgebra.SecondLie L →ₗ[R]
          CompatibleLieAlgebra.SecondLie L') =
      (LieAlgebra.center R (CompatibleLieAlgebra.SecondLie L')).toSubmodule :=
  lieEquiv_map_center f.toSecondLieEquiv

/-- Underlying Lie algebra equivalence `FirstLie L ≃ₗ⁅R⁆ SecondLie L'` induced by a compatible Lie
skew-isomorphism. -/
def CompatibleLieSkewEquiv.toFirstSecondLieEquiv (f : CompatibleLieSkewEquiv R L L') :
    CompatibleLieAlgebra.FirstLie L ≃ₗ⁅R⁆ CompatibleLieAlgebra.SecondLie L' where
  toLinearMap :=
    ((CompatibleLieAlgebra.SecondLie.linearEquiv (R := R)).symm.toLinearMap.comp
      f.toLinearEquiv.toLinearMap).comp
      (CompatibleLieAlgebra.FirstLie.linearEquiv (R := R)).toLinearMap
  invFun := fun y ↦ ⟨f.symm y.val⟩
  left_inv x := by ext; exact f.symm_apply_apply x.val
  right_inv y := by ext; exact f.apply_symm_apply y.val
  map_lie' {x y} := by
    ext
    change f ⁅x.val, y.val⁆₁ = ⁅f x.val, f y.val⁆₂
    exact f.map_bracket₁₂ x.val y.val

/-- Underlying Lie algebra equivalence `SecondLie L ≃ₗ⁅R⁆ FirstLie L'` induced by a compatible
Lie skew-isomorphism. -/
def CompatibleLieSkewEquiv.toSecondFirstLieEquiv (f : CompatibleLieSkewEquiv R L L') :
    CompatibleLieAlgebra.SecondLie L ≃ₗ⁅R⁆ CompatibleLieAlgebra.FirstLie L' where
  toLinearMap :=
    ((CompatibleLieAlgebra.FirstLie.linearEquiv (R := R)).symm.toLinearMap.comp
      f.toLinearEquiv.toLinearMap).comp
      (CompatibleLieAlgebra.SecondLie.linearEquiv (R := R)).toLinearMap
  invFun := fun y ↦ ⟨f.symm y.val⟩
  left_inv x := by ext; exact f.symm_apply_apply x.val
  right_inv y := by ext; exact f.apply_symm_apply y.val
  map_lie' {x y} := by
    ext
    change f ⁅x.val, y.val⁆₂ = ⁅f x.val, f y.val⁆₁
    exact f.map_bracket₂₁ x.val y.val

/-- A compatible Lie skew-isomorphism maps `Z(FirstLie L)` onto `Z(SecondLie L')`. -/
theorem CompatibleLieSkewEquiv.map_firstSecond_center (f : CompatibleLieSkewEquiv R L L') :
    (LieAlgebra.center R (CompatibleLieAlgebra.FirstLie L)).toSubmodule.map
        (f.toFirstSecondLieEquiv : CompatibleLieAlgebra.FirstLie L →ₗ[R]
          CompatibleLieAlgebra.SecondLie L') =
      (LieAlgebra.center R (CompatibleLieAlgebra.SecondLie L')).toSubmodule :=
  lieEquiv_map_center f.toFirstSecondLieEquiv

/-- A compatible Lie skew-isomorphism maps `Z(SecondLie L)` onto `Z(FirstLie L')`. -/
theorem CompatibleLieSkewEquiv.map_secondFirst_center (f : CompatibleLieSkewEquiv R L L') :
    (LieAlgebra.center R (CompatibleLieAlgebra.SecondLie L)).toSubmodule.map
        (f.toSecondFirstLieEquiv : CompatibleLieAlgebra.SecondLie L →ₗ[R]
          CompatibleLieAlgebra.FirstLie L') =
      (LieAlgebra.center R (CompatibleLieAlgebra.FirstLie L')).toSubmodule :=
  lieEquiv_map_center f.toSecondFirstLieEquiv

end ComponentCenters

section CommutatorClosure

variable {R : Type u} {L : Type v} [CommRing R]
  [AddCommGroup L] [Module R L] [CompatibleLieRing L] [CompatibleLieAlgebra R L]

omit [CompatibleLieAlgebra R L] in
theorem CompatibleLieAlgebra.commutator_le_left (I : CompatibleLieIdeal R L)
    (T : Submodule R L) :
    CompatibleLieAlgebra.commutator R L I.toSubmodule T ≤ I.toSubmodule := by
  refine Submodule.span_le.mpr ?_
  rintro z ⟨s, hs, t, -, rfl | rfl⟩
  · exact I.bracket₁_mem_right hs t
  · exact I.bracket₂_mem_right hs t

omit [CompatibleLieAlgebra R L] in
theorem CompatibleLieAlgebra.commutator_le_right (S : Submodule R L)
    (I : CompatibleLieIdeal R L) :
    CompatibleLieAlgebra.commutator R L S I.toSubmodule ≤ I.toSubmodule := by
  refine Submodule.span_le.mpr ?_
  rintro z ⟨s, -, t, ht, rfl | rfl⟩
  · exact I.bracket₁_mem_left' s ht
  · exact I.bracket₂_mem_left' s ht

/-- For compatible Lie ideals `I` and `J`, the commutator `⟦I, J⟧` is a compatible Lie
subalgebra of `L`. -/
def CompatibleLieAlgebra.commutatorSubalgebra (I J : CompatibleLieIdeal R L) :
    CompatibleLieSubalgebra R L where
  toSubmodule := CompatibleLieAlgebra.commutator R L I.toSubmodule J.toSubmodule
  bracket₁_mem' hx hy :=
    Submodule.subset_span ⟨_, CompatibleLieAlgebra.commutator_le_left I J.toSubmodule hx,
      _, CompatibleLieAlgebra.commutator_le_right I.toSubmodule J hy, Or.inl rfl⟩
  bracket₂_mem' hx hy :=
    Submodule.subset_span ⟨_, CompatibleLieAlgebra.commutator_le_left I J.toSubmodule hx,
      _, CompatibleLieAlgebra.commutator_le_right I.toSubmodule J hy, Or.inr rfl⟩

omit [CompatibleLieAlgebra R L] in
@[simp]
theorem CompatibleLieAlgebra.commutatorSubalgebra_toSubmodule (I J : CompatibleLieIdeal R L) :
    (CompatibleLieAlgebra.commutatorSubalgebra I J).toSubmodule =
      CompatibleLieAlgebra.commutator R L I.toSubmodule J.toSubmodule := by
  unfold CompatibleLieAlgebra.commutatorSubalgebra; rfl

/-- For any compatible Lie ideal `I`, the commutator `⟦L, I⟧` is a compatible Lie ideal of `L`. -/
def CompatibleLieAlgebra.commutatorIdeal (I : CompatibleLieIdeal R L) :
    CompatibleLieIdeal R L where
  toSubmodule := CompatibleLieAlgebra.commutator R L ⊤ I.toSubmodule
  bracket₁_mem_left' x {y} hy :=
    Submodule.subset_span ⟨x, trivial, y,
      CompatibleLieAlgebra.commutator_le_right ⊤ I hy, Or.inl rfl⟩
  bracket₂_mem_left' x {y} hy :=
    Submodule.subset_span ⟨x, trivial, y,
      CompatibleLieAlgebra.commutator_le_right ⊤ I hy, Or.inr rfl⟩

omit [CompatibleLieAlgebra R L] in
@[simp]
theorem CompatibleLieAlgebra.commutatorIdeal_toSubmodule (I : CompatibleLieIdeal R L) :
    (CompatibleLieAlgebra.commutatorIdeal I).toSubmodule =
      CompatibleLieAlgebra.commutator R L ⊤ I.toSubmodule := by
  unfold CompatibleLieAlgebra.commutatorIdeal; rfl

end CommutatorClosure

end CompatibleLie

end
