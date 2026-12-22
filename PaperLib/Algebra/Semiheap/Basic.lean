module

public import PaperLib.Algebra.Semiheap.Defs
public import PaperLib.CategoryTheory.Dagger.Basic
public import Mathlib.Algebra.Star.MonoidHom

import Mathlib.Algebra.Group.Ext

/-!
# Retract Semigroups, Canonical Semiheaps, and Wagner's Theorem

This module develops the structural connection between semiheaps (resp. heaps) and involuted
monoids (resp. groups):
- **Retract semigroups (`Semiheap.retractSemigroup`)**: fixing any element `a` of a semiheap `S`
  turns `Ternar.retract a` (`(x, y) ↦ ⁅x, a, y⁆`) into an associative binary operation, and
  `TernarHom`/`TernarEquiv` descend to `MulHom`/`MulEquiv`.
- **Canonical semiheap and heap constructions**:
  - `Semiheap.ofStarMul`: every star semigroup `(S, *, star)` yields a semiheap via
    `⁅a, b, c⁆ = a * star b * c`, with `1` a biunit when `S` is a star monoid, and
    `StarMonoidHom.toTernarHom` / `StarMulEquiv.toTernarEquiv`.
  - `Heap.ofGroup`: every group `G` yields a heap via `⁅a, b, c⁆ = a * b⁻¹ * c`, which is abelian
    iff `G` is commutative, with `MonoidHom.toTernarHom` / `MulEquiv.toTernarEquiv`.
  - `Semiheap.ofAddCommGroupSum`: every additive commutative group `A` yields an abelian semiheap
    via `⁅a, b, c⁆ = a + b + c`, whose biunits are elements satisfying `e + e = 0`.
  - `CategoryTheory.DaggerCategory.homSemiheap`: every hom-set `A ⟶ B` in a dagger category forms
    a semiheap via `⁅f, g, h⁆ = h ≫ g† ≫ f`, functorial under `CategoryTheory.Functor.IsDagger`.
  - `SetRel.semiheap`: relations `SetRel α β` form a semiheap via `⁅R₁, R₂, R₃⁆ = R₃ ○ R₂.inv ○ R₁`.
- **Wagner's theorem (`Semiheap.biunitEquivStarMonoid`)**: choosing a biunit `e` in a semiheap `S`
  equips `S` with a monoid structure (`Semiheap.IsBiunit.monoid`, multiplication `Ternar.retract e`,
  identity `e`) and compatible `StarMul` involution (`Semiheap.IsBiunit.starMul`,
  `star = Ternar.middleShift e e`) recovering the bracket (`br_eq_retract_middleShift`). Different
  biunits `e, u` yield canonically isomorphic star monoids via `Ternar.rightShift e u`
  (`Semiheap.IsBiunit.starMulEquiv`). Together with `StarMul.ext`, this yields a canonical bijection
  `Semiheap.biunitEquivStarMonoid` between semiheaps with a chosen biunit and star monoids.
- **Specialization to heaps and groups (`Heap.toGroup`, `Heap.pointedEquivGroup`)**: every pointed
  heap `(H, e)` gives a group via `x * y = ⁅x, e, y⁆`, `1 = e`, `x⁻¹ = ⁅e, x, e⁆`, with
  basepoint-change isomorphisms `Heap.mulEquivOfPoint` and canonical bijection
  `Heap.pointedEquivGroup`.
- **Concrete witnesses**: evaluations of Wagner's construction on `SetRel.semiheap (Fin 2) (Fin 2)`
  at `SetRel.id`, on `Int.addSemiheap` at `0` (where `star x = x`), on `Int.subAddHeap` at `0`
  (where `star x = -x`), and of `Heap.toGroup` on `Int.subAddHeap` at `1` (`one = 1`,
  `mul x y = x - 1 + y`, `inv x = 2 - x`).

## Main declarations

- `Semiheap.retractSemigroup`, `Semiheap.retractSemigroup_mul`, `TernarHom.retractMulHom`,
  `TernarEquiv.retractMulEquiv`.
- `Semiheap.ofStarMul`, `Semiheap.ofStarMul_br`, `Semiheap.ofStarMul_isBiunit_one`,
  `StarMonoidHom.toTernarHom`, `StarMulEquiv.toTernarEquiv`.
- `Heap.ofGroup`, `Heap.ofGroup_br`, `Heap.ofGroup_isAbelian_iff`, `MonoidHom.toTernarHom`,
  `MulEquiv.toTernarEquiv`.
- `Semiheap.ofAddCommGroupSum`, `Semiheap.ofAddCommGroupSum_br`,
  `Semiheap.isAbelian_ofAddCommGroupSum`, `Semiheap.isBiunit_ofAddCommGroupSum_iff`,
  `Semiheap.not_isHeap_ofAddCommGroupSum_of_exists`.
- `CategoryTheory.DaggerCategory.homSemiheap`, `CategoryTheory.DaggerCategory.homSemiheap_br`,
  `CategoryTheory.Functor.IsDagger.mapTernarHom`.
- `SetRel.semiheap`, `SetRel.semiheap_br`, `SetRel.isBiunit_id`.
- `Semiheap.IsBiunit.monoid`, `Semiheap.IsBiunit.starMul`, `Semiheap.IsBiunit.star`,
  `Semiheap.IsBiunit.br_eq_retract_middleShift`, `Semiheap.IsBiunit.retract_eq_sandwich`,
  `Semiheap.IsBiunit.starMulEquiv`, `StarMul.ext`, `Semiheap.biunitEquivStarMonoid`.
- `Heap.toGroup`, `Heap.toGroup_mul`, `Heap.toGroup_one`, `Heap.toGroup_inv`,
  `Heap.br_eq_retract_inv`, `Heap.mulEquivOfPoint`, `Heap.pointedEquivGroup`.

## References

* Bernard Rybołowicz, Carlos Zapata-Carratalá, *Biunit pairs in semiheaps and associated
  semigroups*, arXiv:2209.07203 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### Section 1: Retract Semigroups -/

namespace Semiheap

/-- The binary retract operation `(x, y) ↦ ⁅x, a, y⁆` turns a semiheap `S` into a semigroup
for every fixed `a : S`. -/
@[instance_reducible]
def retractSemigroup (S : Type*) [Semiheap S] (a : S) : Semigroup S where
  mul := Ternar.retract a
  mul_assoc x y z := by
    change Ternar.br (Ternar.br x a y) a z = Ternar.br x a (Ternar.br y a z)
    exact br_assoc_right x a y a z

/-- Multiplication in `Semiheap.retractSemigroup S a` is `(x, y) ↦ ⁅x, a, y⁆`. -/
theorem retractSemigroup_mul {S : Type*} [Semiheap S] (a x y : S) :
    (@retractSemigroup S _ a).mul x y = Ternar.br x a y := rfl

end Semiheap

namespace TernarHom

/-- A `TernarHom` induces a semigroup homomorphism between the retract semigroups at `a` and
`f a`. -/
def retractMulHom {S T : Type*} [Semiheap S] [Semiheap T] (f : TernarHom S T) (a : S) :
    @MulHom S T (@Semiheap.retractSemigroup S _ a).toMul
      (@Semiheap.retractSemigroup T _ (f a)).toMul :=
  @MulHom.mk S T (@Semiheap.retractSemigroup S _ a).toMul
    (@Semiheap.retractSemigroup T _ (f a)).toMul f fun x y ↦ f.map_retract a x y

/-- Evaluation of `TernarHom.retractMulHom`. -/
@[simp]
theorem retractMulHom_apply {S T : Type*} [Semiheap S] [Semiheap T] (f : TernarHom S T)
    (a x : S) : f.retractMulHom a x = f x := rfl

end TernarHom

namespace TernarEquiv

/-- A `TernarEquiv` induces a semigroup isomorphism between the retract semigroups at `a` and
`e a`. -/
def retractMulEquiv {S T : Type*} [Semiheap S] [Semiheap T] (e : TernarEquiv S T) (a : S) :
    @MulEquiv S T (@Semiheap.retractSemigroup S _ a).toMul
      (@Semiheap.retractSemigroup T _ (e a)).toMul :=
  @MulEquiv.mk S T (@Semiheap.retractSemigroup S _ a).toMul
    (@Semiheap.retractSemigroup T _ (e a)).toMul e.toEquiv fun x y ↦ e.map_retract a x y

/-- Evaluation of `TernarEquiv.retractMulEquiv`. -/
@[simp]
theorem retractMulEquiv_apply {S T : Type*} [Semiheap S] [Semiheap T] (e : TernarEquiv S T)
    (a x : S) : e.retractMulEquiv a x = e x := rfl

/-- Inverse evaluation of `TernarEquiv.retractMulEquiv`. -/
@[simp]
theorem retractMulEquiv_symm_apply {S T : Type*} [Semiheap S] [Semiheap T] (e : TernarEquiv S T)
    (a : S) (y : T) :
    (@MulEquiv.symm S T (@Semiheap.retractSemigroup S _ a).toMul
      (@Semiheap.retractSemigroup T _ (e a)).toMul (e.retractMulEquiv a)) y = e.symm y := rfl

/-- Underlying `MulHom` of `TernarEquiv.retractMulEquiv` agrees with
`TernarHom.retractMulHom`. -/
theorem toMulHom_retractMulEquiv {S T : Type*} [Semiheap S] [Semiheap T] (e : TernarEquiv S T)
    (a : S) :
    (@MulEquiv.toMulHom S T (@Semiheap.retractSemigroup S _ a).toMul
      (@Semiheap.retractSemigroup T _ (e a)).toMul (e.retractMulEquiv a)) =
      e.toTernarHom.retractMulHom a := rfl

end TernarEquiv

/-! ### Section 2: Canonical Semiheap and Heap Constructions -/

section StarMul

/-- Every star semigroup `(S, *, star)` forms a semiheap via `⁅a, b, c⁆ = a * star b * c`. -/
@[instance_reducible]
def Semiheap.ofStarMul (S : Type*) [Semigroup S] [StarMul S] : Semiheap S where
  br a b c := a * star b * c
  br_assoc_left a b c d e := by
    simp only [star_mul, star_star, mul_assoc]
  br_assoc_right a b c d e := by
    simp only [mul_assoc]

section LocalStarMul

attribute [local instance] Semiheap.ofStarMul

/-- Evaluation of the bracket on `Semiheap.ofStarMul`. -/
theorem Semiheap.ofStarMul_br {S : Type*} [Semigroup S] [StarMul S] (a b c : S) :
    Ternar.br a b c = a * star b * c := rfl

/-- In a star monoid viewed as a semiheap via `Semiheap.ofStarMul`, `1` is a biunit. -/
theorem Semiheap.ofStarMul_isBiunit_one {S : Type*} [Monoid S] [StarMul S] :
    Semiheap.IsBiunit (1 : S) := by
  rw [Semiheap.isBiunit_iff]
  refine ⟨fun s ↦ ?_, fun s ↦ ?_⟩
  · change 1 * star 1 * s = s
    simp
  · change s * star 1 * 1 = s
    simp

/-- An element `e` of a star monoid `S` is a biunit in `Semiheap.ofStarMul S` iff it satisfies
`e * star e = 1` and `star e * e = 1`. -/
theorem Semiheap.ofStarMul_isBiunit_iff {S : Type*} [Monoid S] [StarMul S] (e : S) :
    Semiheap.IsBiunit e ↔ e * star e = 1 ∧ star e * e = 1 := by
  rw [Semiheap.isBiunit_iff]
  constructor
  · rintro ⟨hl, hr⟩
    have h1 : e * star e * 1 = 1 := hl 1
    have h2 : 1 * star e * e = 1 := hr 1
    simpa using And.intro h1 h2
  · rintro ⟨h1, h2⟩
    refine ⟨fun s ↦ ?_, fun s ↦ ?_⟩
    · change e * star e * s = s
      rw [h1, one_mul]
    · change s * star e * e = s
      rw [mul_assoc, h2, mul_one]

/-- Every star monoid homomorphism `f : S →⋆* T` induces a `TernarHom` between the associated
`Semiheap.ofStarMul` semiheaps. -/
def StarMonoidHom.toTernarHom {S T : Type*} [Monoid S] [StarMul S] [Monoid T] [StarMul T]
    (f : S →⋆* T) : TernarHom S T where
  toFun := f
  map_br' a b c := by
    change f (a * star b * c) = f a * star (f b) * f c
    simp [map_mul, map_star]

/-- Evaluation of `StarMonoidHom.toTernarHom`. -/
@[simp]
theorem StarMonoidHom.toTernarHom_apply {S T : Type*} [Monoid S] [StarMul S]
    [Monoid T] [StarMul T] (f : S →⋆* T) (x : S) : f.toTernarHom x = f x := rfl

/-- Every star multiplicative equivalence `e : S ≃⋆* T` induces a `TernarEquiv` between the
associated `Semiheap.ofStarMul` semiheaps. -/
def StarMulEquiv.toTernarEquiv {S T : Type*} [Semigroup S] [StarMul S] [Semigroup T] [StarMul T]
    (e : S ≃⋆* T) : TernarEquiv S T where
  toEquiv := e.toEquiv
  map_br' a b c := by
    change e (a * star b * c) = e a * star (e b) * e c
    simp [map_mul, map_star]

/-- Evaluation of `StarMulEquiv.toTernarEquiv`. -/
@[simp]
theorem StarMulEquiv.toTernarEquiv_apply {S T : Type*} [Semigroup S] [StarMul S]
    [Semigroup T] [StarMul T] (e : S ≃⋆* T) (x : S) : e.toTernarEquiv x = e x := rfl

/-- Inverse evaluation of `StarMulEquiv.toTernarEquiv`. -/
@[simp]
theorem StarMulEquiv.toTernarEquiv_symm_apply {S T : Type*} [Semigroup S] [StarMul S]
    [Semigroup T] [StarMul T] (e : S ≃⋆* T) (y : T) :
    e.toTernarEquiv.symm y = e.symm y := rfl

end LocalStarMul

end StarMul

section Group

/-- Every group `G` forms a heap via `⁅a, b, c⁆ = a * b⁻¹ * c`. -/
@[instance_reducible]
def Heap.ofGroup (G : Type*) [Group G] : Heap G where
  br a b c := a * b⁻¹ * c
  br_assoc_left a b c d e := by simp [mul_assoc, mul_inv_rev]
  br_assoc_right a b c d e := by simp [mul_assoc]
  br_self_left a x := by simp
  br_self_right a x := by simp

section LocalGroup

attribute [local instance] Heap.ofGroup

/-- Evaluation of the bracket on `Heap.ofGroup`. -/
theorem Heap.ofGroup_br {G : Type*} [Group G] (a b c : G) :
    Ternar.br a b c = a * b⁻¹ * c := rfl

/-- A group `G` viewed as a heap via `Heap.ofGroup` is abelian iff `G` is commutative. -/
theorem Heap.ofGroup_isAbelian_iff (G : Type*) [Group G] :
    Semiheap.IsAbelian G ↔ ∀ x y : G, x * y = y * x := by
  rw [Semiheap.isAbelian_def]
  constructor
  · intro h x y
    have hxy := h x 1 y
    simpa [Heap.ofGroup_br] using hxy
  · intro h a b c
    simp only [Heap.ofGroup_br]
    rw [h (a * b⁻¹) c, h a b⁻¹, mul_assoc]

/-- Every group homomorphism `f : G →* H` induces a `TernarHom` between the associated
`Heap.ofGroup` heaps. -/
def MonoidHom.toTernarHom {G H : Type*} [Group G] [Group H] (f : G →* H) : TernarHom G H where
  toFun := f
  map_br' a b c := by
    change f (a * b⁻¹ * c) = f a * (f b)⁻¹ * f c
    simp

/-- Evaluation of `MonoidHom.toTernarHom`. -/
@[simp]
theorem MonoidHom.toTernarHom_apply {G H : Type*} [Group G] [Group H] (f : G →* H) (x : G) :
    f.toTernarHom x = f x := rfl

/-- Every group isomorphism `e : G ≃* H` induces a `TernarEquiv` between the associated
`Heap.ofGroup` heaps. -/
def MulEquiv.toTernarEquiv {G H : Type*} [Group G] [Group H] (e : G ≃* H) : TernarEquiv G H where
  toEquiv := e.toEquiv
  map_br' a b c := by
    change e (a * b⁻¹ * c) = e a * (e b)⁻¹ * e c
    simp

/-- Evaluation of `MulEquiv.toTernarEquiv`. -/
@[simp]
theorem MulEquiv.toTernarEquiv_apply {G H : Type*} [Group G] [Group H] (e : G ≃* H) (x : G) :
    e.toTernarEquiv x = e x := rfl

/-- Inverse evaluation of `MulEquiv.toTernarEquiv`. -/
@[simp]
theorem MulEquiv.toTernarEquiv_symm_apply {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    (y : H) : e.toTernarEquiv.symm y = e.symm y := rfl

end LocalGroup

end Group

section AddCommGroupSum

/-- Every additive commutative group `A` forms an abelian semiheap via `⁅a, b, c⁆ = a + b + c`. -/
@[instance_reducible]
def Semiheap.ofAddCommGroupSum (A : Type*) [AddCommGroup A] : Semiheap A where
  br a b c := a + b + c
  br_assoc_left a b c d e := by simp only [add_left_comm, add_comm]
  br_assoc_right a b c d e := by simp only [add_assoc]

section LocalAddCommGroupSum

attribute [local instance] Semiheap.ofAddCommGroupSum

/-- Evaluation of the bracket on `Semiheap.ofAddCommGroupSum`. -/
theorem Semiheap.ofAddCommGroupSum_br {A : Type*} [AddCommGroup A] (a b c : A) :
    Ternar.br a b c = a + b + c := rfl

/-- `Semiheap.ofAddCommGroupSum A` is an abelian semiheap. -/
theorem Semiheap.isAbelian_ofAddCommGroupSum (A : Type*) [AddCommGroup A] :
    Semiheap.IsAbelian A :=
  ⟨fun a b c ↦ by
    change a + b + c = c + b + a
    simp only [add_left_comm, add_comm]⟩

/-- An element `e : A` is a biunit in `Semiheap.ofAddCommGroupSum A` iff `e + e = 0`. -/
theorem Semiheap.isBiunit_ofAddCommGroupSum_iff {A : Type*} [AddCommGroup A] (e : A) :
    Semiheap.IsBiunit e ↔ e + e = 0 := by
  rw [Semiheap.isBiunit_iff]
  refine ⟨fun ⟨hl, _⟩ ↦ ?_, fun he ↦ ⟨fun s ↦ ?_, fun s ↦ ?_⟩⟩
  · have h0 := hl 0
    change e + e + 0 = 0 at h0
    simpa using h0
  · change e + e + s = s
    rw [he, zero_add]
  · change s + e + e = s
    rw [add_assoc, he, add_zero]

end LocalAddCommGroupSum

/-- `Semiheap.ofAddCommGroupSum A` does not extend to a `Heap` structure on `A` whenever some
`x : A` satisfies `x + x ≠ 0`. -/
theorem Semiheap.not_isHeap_ofAddCommGroupSum_of_exists {A : Type*} [AddCommGroup A]
    (hx : ∃ x : A, x + x ≠ 0) :
    ¬ ∃ h : Heap A, h.toSemiheap = Semiheap.ofAddCommGroupSum A := by
  rintro ⟨h, hh⟩
  obtain ⟨x, hx⟩ := hx
  have hbi : @Semiheap.IsBiunit A (Semiheap.ofAddCommGroupSum A).toTernar x := by
    have hb := @Heap.isBiunit A h x
    rwa [hh] at hb
  exact hx ((Semiheap.isBiunit_ofAddCommGroupSum_iff x).1 hbi)

end AddCommGroupSum

section DaggerHom

open CategoryTheory
open scoped DaggerCategory

universe v v₁ v₂ u u₁ u₂

/-- In any dagger category `C`, each hom-set `A ⟶ B` carries a semiheap structure given by
`⁅f, g, h⁆ = h ≫ g† ≫ f`. -/
@[instance_reducible]
def CategoryTheory.DaggerCategory.homSemiheap (C : Type u) [DaggerCategory.{v} C] (A B : C) :
    Semiheap (A ⟶ B) where
  br f g h := h ≫ g† ≫ f
  br_assoc_left f₁ f₂ f₃ f₄ f₅ := by simp [Category.assoc]
  br_assoc_right f₁ f₂ f₃ f₄ f₅ := by simp [Category.assoc]

section LocalDaggerHom

attribute [local instance] CategoryTheory.DaggerCategory.homSemiheap

/-- Evaluation of the bracket on `CategoryTheory.DaggerCategory.homSemiheap`. -/
theorem CategoryTheory.DaggerCategory.homSemiheap_br {C : Type u} [DaggerCategory.{v} C]
    {A B : C} (f g h : A ⟶ B) :
    Ternar.br f g h = h ≫ g† ≫ f := rfl

/-- A dagger functor `F : C ⥤ D` induces a `TernarHom` on each hom-set
`(A ⟶ B) → (F.obj A ⟶ F.obj B)` for `CategoryTheory.DaggerCategory.homSemiheap`. -/
def CategoryTheory.Functor.IsDagger.mapTernarHom {C : Type u₁} [DaggerCategory.{v₁} C]
    {D : Type u₂} [DaggerCategory.{v₂} D] (F : C ⥤ D) [F.IsDagger] (A B : C) :
    TernarHom (A ⟶ B) (F.obj A ⟶ F.obj B) where
  toFun f := F.map f
  map_br' f g h := by
    change F.map (h ≫ g† ≫ f) = F.map h ≫ (F.map g)† ≫ F.map f
    simp

/-- Evaluation of `CategoryTheory.Functor.IsDagger.mapTernarHom`. -/
@[simp]
theorem CategoryTheory.Functor.IsDagger.mapTernarHom_apply {C : Type u₁} [DaggerCategory.{v₁} C]
    {D : Type u₂} [DaggerCategory.{v₂} D] (F : C ⥤ D) [F.IsDagger] (A B : C) (f : A ⟶ B) :
    Functor.IsDagger.mapTernarHom F A B f = F.map f := rfl

end LocalDaggerHom

end DaggerHom

section SetRelSection

open scoped SetRel

/-- Binary relations `SetRel α β` form a semiheap under `⁅R₁, R₂, R₃⁆ = R₃ ○ R₂.inv ○ R₁`. -/
@[instance_reducible]
def SetRel.semiheap (α β : Type*) : Semiheap (SetRel α β) where
  br R₁ R₂ R₃ := R₃ ○ R₂.inv ○ R₁
  br_assoc_left R₁ R₂ R₃ R₄ R₅ := by
    simp only [SetRel.inv_comp, SetRel.inv_inv, SetRel.comp_assoc]
  br_assoc_right R₁ R₂ R₃ R₄ R₅ := by
    simp only [SetRel.comp_assoc]

section LocalSetRel

attribute [local instance] SetRel.semiheap

/-- Evaluation of the bracket on `SetRel.semiheap`. -/
theorem SetRel.semiheap_br {α β : Type*} (R₁ R₂ R₃ : SetRel α β) :
    Ternar.br R₁ R₂ R₃ = R₃ ○ R₂.inv ○ R₁ := rfl

/-- The identity relation `SetRel.id` is a biunit in `SetRel.semiheap α α`. -/
theorem SetRel.isBiunit_id (α : Type*) : Semiheap.IsBiunit (SetRel.id : SetRel α α) := by
  rw [Semiheap.isBiunit_iff]
  refine ⟨fun R ↦ ?_, fun R ↦ ?_⟩
  · change R ○ SetRel.id.inv ○ SetRel.id = R
    rw [SetRel.inv_id, SetRel.comp_id, SetRel.comp_id]
  · change SetRel.id ○ SetRel.id.inv ○ R = R
    rw [SetRel.inv_id, SetRel.id_comp, SetRel.id_comp]

end LocalSetRel

end SetRelSection

/-! ### Section 3: Wagner's Theorem (Semiheap with Biunit ↔ Star Monoid) -/

/-- Two `StarMul` structures on the same magma agree iff their `star` operations agree
pointwise. -/
@[ext]
theorem StarMul.ext {M : Type*} [Mul M] {s₁ s₂ : @StarMul M _}
    (h : ∀ x, @Star.star M s₁.toStar x = @Star.star M s₂.toStar x) : s₁ = s₂ := by
  rcases s₁ with @⟨@⟨@⟨f₁⟩, _⟩, _⟩
  rcases s₂ with @⟨@⟨@⟨f₂⟩, _⟩, _⟩
  have hf : f₁ = f₂ := funext h
  subst hf
  rfl

namespace Semiheap

namespace IsBiunit

section BiunitMonoid

variable {S : Type*} [Semiheap S] {e : S} (he : IsBiunit e)

/-- A biunit `e` in a semiheap `S` induces a monoid structure on `S` with `x * y = ⁅x, e, y⁆`
and `1 = e`. -/
@[instance_reducible]
def monoid : Monoid S where
  mul := Ternar.retract e
  mul_assoc x y z := by
    change Ternar.br (Ternar.br x e y) e z = Ternar.br x e (Ternar.br y e z)
    exact br_assoc_right x e y e z
  one := e
  one_mul x := by
    change Ternar.br e e x = x
    exact he.1 x
  mul_one x := by
    change Ternar.br x e e = x
    exact he.2 x

/-- Multiplication in `Semiheap.IsBiunit.monoid` is `⁅x, e, y⁆`. -/
theorem monoid_mul (x y : S) : he.monoid.mul x y = Ternar.br x e y := rfl

/-- Identity element in `Semiheap.IsBiunit.monoid` is `e`. -/
theorem monoid_one : he.monoid.one = e := rfl

/-- A biunit `e` in a semiheap `S` equips `(S, he.monoid)` with the `StarMul` involution
`star x = ⁅e, x, e⁆`. -/
@[instance_reducible]
def starMul : @StarMul S he.monoid.toMul :=
  let instStar : Star S := ⟨Ternar.middleShift e e⟩
  let instInvStar : InvolutiveStar S :=
    @InvolutiveStar.mk S instStar fun x ↦ by
      change Ternar.br e (Ternar.br e x e) e = x
      calc Ternar.br e (Ternar.br e x e) e
        _ = Ternar.br e e (Ternar.br x e e) := br_assoc_mid_right e e x e e
        _ = Ternar.br e e x := by rw [he.2 x]
        _ = x := he.1 x
  @StarMul.mk S he.monoid.toMul instInvStar fun x y ↦ by
    change Ternar.br e (Ternar.br x e y) e =
      Ternar.br (Ternar.br e y e) e (Ternar.br e x e)
    calc Ternar.br e (Ternar.br x e y) e
      _ = Ternar.br e y (Ternar.br e x e) := br_assoc_mid_right e y e x e
      _ = Ternar.br e y (Ternar.br e e (Ternar.br e x e)) := by rw [he.1 _]
      _ = Ternar.br (Ternar.br e y e) e (Ternar.br e x e) :=
        (br_assoc_right e y e e (Ternar.br e x e)).symm

/-- The `Star` structure `x ↦ ⁅e, x, e⁆` extracted from `Semiheap.IsBiunit.starMul`. -/
@[instance_reducible]
def star : Star S := he.starMul.toStar

/-- Evaluation of `star` in `Semiheap.IsBiunit.star`. -/
theorem star_apply (x : S) : @Star.star S he.star x = Ternar.br e x e := rfl

section

include he

/-- Reconstruction of the semiheap bracket from the retract multiplication and middle-shift
involution at a biunit `e`: `⁅a, b, c⁆ = ⁅⁅a, e, ⁅e, b, e⁆⁆, e, c⁆`. -/
theorem br_eq_retract_middleShift (a b c : S) :
    Ternar.br a b c = Ternar.br (Ternar.br a e (Ternar.middleShift e e b)) e c := by
  have hinv : Ternar.br e (Ternar.middleShift e e b) e = b :=
    @star_star S he.starMul.toInvolutiveStar b
  rw [br_assoc_left, hinv]

/-- Every retract `Ternar.retract a` in a semiheap with a biunit `e` factors through
`Ternar.retract e` and the involution `Ternar.middleShift e e`. -/
theorem retract_eq_sandwich (a x y : S) :
    Ternar.retract a x y =
      Ternar.retract e (Ternar.retract e x (Ternar.middleShift e e a)) y := by
  simp only [Ternar.retract_apply]
  exact he.br_eq_retract_middleShift x a y

end

end BiunitMonoid

section BiunitEquiv

variable {S : Type*} [Semiheap S] {e u : S} (he : IsBiunit e) (hu : IsBiunit u)

/-- Any two biunits `e` and `u` of a semiheap `S` induce isomorphic star monoids via the right
shift `x ↦ ⁅x, e, u⁆` with inverse `y ↦ ⁅y, u, e⁆`. -/
def starMulEquiv :
    @StarMulEquiv S S he.monoid.toMul hu.monoid.toMul he.star hu.star :=
  let eqv : S ≃ S :=
    { toFun := Ternar.rightShift e u
      invFun := Ternar.rightShift u e
      left_inv := fun x ↦ by
        simp only [Ternar.rightShift_apply]
        calc Ternar.br (Ternar.br x e u) u e
          _ = Ternar.br x e (Ternar.br u u e) := br_assoc_right x e u u e
          _ = Ternar.br x e e := by rw [hu.1 e]
          _ = x := he.2 x
      right_inv := fun y ↦ by
        simp only [Ternar.rightShift_apply]
        calc Ternar.br (Ternar.br y u e) e u
          _ = Ternar.br y u (Ternar.br e e u) := br_assoc_right y u e e u
          _ = Ternar.br y u u := by rw [he.1 u]
          _ = y := hu.2 y }
  let mulEqv : @MulEquiv S S he.monoid.toMul hu.monoid.toMul :=
    @MulEquiv.mk S S he.monoid.toMul hu.monoid.toMul eqv fun x y ↦ by
      change Ternar.br (Ternar.br x e y) e u =
        Ternar.br (Ternar.br x e u) u (Ternar.br y e u)
      calc Ternar.br (Ternar.br x e y) e u
        _ = Ternar.br x e (Ternar.br y e u) := br_assoc_right x e y e u
        _ = Ternar.br x e (Ternar.br u u (Ternar.br y e u)) := by rw [hu.1 _]
        _ = Ternar.br (Ternar.br x e u) u (Ternar.br y e u) :=
          (br_assoc_right x e u u (Ternar.br y e u)).symm
  @StarMulEquiv.mk S S he.monoid.toMul hu.monoid.toMul he.star hu.star mulEqv fun x ↦ by
    change Ternar.br (Ternar.br e x e) e u = Ternar.br u (Ternar.br x e u) u
    calc Ternar.br (Ternar.br e x e) e u
      _ = Ternar.br e x (Ternar.br e e u) := br_assoc_right e x e e u
      _ = Ternar.br e x u := by rw [he.1 u]
      _ = Ternar.br u u (Ternar.br e x u) := (hu.1 _).symm
      _ = Ternar.br u (Ternar.br x e u) u := (br_assoc_mid_right u u e x u).symm

/-- Evaluation of `Semiheap.IsBiunit.starMulEquiv`. -/
@[simp]
theorem starMulEquiv_apply (x : S) : he.starMulEquiv hu x = Ternar.br x e u := rfl

/-- Inverse evaluation of `Semiheap.IsBiunit.starMulEquiv`. -/
@[simp]
theorem starMulEquiv_symm_apply (y : S) :
    (@StarMulEquiv.symm S S he.monoid.toMul hu.monoid.toMul he.star hu.star
      (he.starMulEquiv hu)) y = Ternar.br y u e := rfl

/-- `Semiheap.IsBiunit.starMulEquiv` maps the biunit `e` (the identity of `he.monoid`) to `u`
(the identity of `hu.monoid`). -/
theorem starMulEquiv_one : he.starMulEquiv hu e = u := by
  simp only [starMulEquiv_apply]
  exact he.1 u

/-- The inverse of `he.starMulEquiv hu` is `hu.starMulEquiv he`. -/
theorem starMulEquiv_symm :
    @StarMulEquiv.symm S S he.monoid.toMul hu.monoid.toMul he.star hu.star
      (he.starMulEquiv hu) = hu.starMulEquiv he := rfl

/-- `he.starMulEquiv he` is the identity star monoid automorphism. -/
theorem starMulEquiv_self :
    he.starMulEquiv he = @StarMulEquiv.refl S he.monoid.toMul he.star := by
  refine @StarMulEquiv.ext S S he.monoid.toMul he.monoid.toMul he.star he.star _ _ fun x ↦ ?_
  exact he.2 x

/-- Basepoint-change star monoid isomorphisms satisfy the cocycle law:
`(he.starMulEquiv hu).trans (hu.starMulEquiv hw) = he.starMulEquiv hw`. -/
theorem starMulEquiv_trans {w : S} (hw : IsBiunit w) :
    @StarMulEquiv.trans S S S he.monoid.toMul hu.monoid.toMul hw.monoid.toMul
      he.star hu.star hw.star (he.starMulEquiv hu) (hu.starMulEquiv hw) =
      he.starMulEquiv hw := by
  refine @StarMulEquiv.ext S S he.monoid.toMul hw.monoid.toMul he.star hw.star _ _ fun x ↦ ?_
  change Ternar.br (Ternar.br x e u) u w = Ternar.br x e w
  calc Ternar.br (Ternar.br x e u) u w
    _ = Ternar.br x e (Ternar.br u u w) := br_assoc_right x e u u w
    _ = Ternar.br x e w := by rw [hu.1 w]

end BiunitEquiv

end IsBiunit

/-- **Wagner's Theorem**: canonical bijection between semiheap structures on `S` equipped with a
chosen biunit and monoid structures on `S` equipped with a `StarMul` involution. -/
def biunitEquivStarMonoid (S : Type*) :
    ((s : Semiheap S) × { e : S // @IsBiunit S s.toTernar e }) ≃
      ((m : Monoid S) × (@StarMul S m.toMul)) where
  toFun p := ⟨@IsBiunit.monoid S p.1 p.2.val p.2.property, @IsBiunit.starMul S p.1 p.2.val
      p.2.property⟩
  invFun q :=
    ⟨@ofStarMul S q.1.toSemigroup q.2,
      ⟨q.1.one, @ofStarMul_isBiunit_one S q.1 q.2⟩⟩
  left_inv p := by
    rcases p with ⟨s, ⟨e, he⟩⟩
    have hs : @ofStarMul S (@IsBiunit.monoid S s e he).toSemigroup
        (@IsBiunit.starMul S s e he) = s := by
      refine Semiheap.ext fun a b c ↦ ?_
      change @Ternar.br S s.toTernar
        (@Ternar.br S s.toTernar a e (@Ternar.middleShift S s.toTernar e e b)) e c =
        @Ternar.br S s.toTernar a b c
      exact (@IsBiunit.br_eq_retract_middleShift S s e he a b c).symm
    have hsub : ∀ {s₁ s₂ : Semiheap S}, s₁ = s₂ →
        ∀ (h₁ : @IsBiunit S s₁.toTernar e) (h₂ : @IsBiunit S s₂.toTernar e),
        HEq (⟨e, h₁⟩ : { x // @IsBiunit S s₁.toTernar x })
          (⟨e, h₂⟩ : { x // @IsBiunit S s₂.toTernar x }) := by
      rintro s₁ _ rfl h₁ h₂
      rfl
    exact Sigma.ext hs (hsub hs _ he)
  right_inv q := by
    rcases q with ⟨m, sm⟩
    have hm : @IsBiunit.monoid S (@ofStarMul S m.toSemigroup sm) m.one
        (@ofStarMul_isBiunit_one S m sm) = m := by
      refine Monoid.ext (funext fun x ↦ funext fun y ↦ ?_)
      change m.mul (m.mul x (@Star.star S sm.toStar m.one)) y = m.mul x y
      have hone : @Star.star S sm.toStar m.one = m.one := @star_one S m.toMulOneClass sm
      have hmul1 : m.mul x m.one = x := @mul_one S m.toMulOneClass x
      rw [hone, hmul1]
    have hsm : ∀ {m₁ m₂ : Monoid S}, m₁ = m₂ →
        ∀ (s₁ : @StarMul S m₁.toMul) (s₂ : @StarMul S m₂.toMul),
        (∀ x : S, @Star.star S s₁.toStar x = @Star.star S s₂.toStar x) →
        HEq s₁ s₂ := by
      rintro m₁ _ rfl s₁ s₂ h
      exact heq_of_eq (StarMul.ext h)
    refine Sigma.ext hm (hsm hm _ sm fun x ↦ ?_)
    change m.mul (m.mul m.one (@Star.star S sm.toStar x)) m.one = @Star.star S sm.toStar x
    have h1 : m.mul m.one (@Star.star S sm.toStar x) = @Star.star S sm.toStar x :=
      @one_mul S m.toMulOneClass (@Star.star S sm.toStar x)
    have h2 : m.mul (@Star.star S sm.toStar x) m.one = @Star.star S sm.toStar x :=
      @mul_one S m.toMulOneClass (@Star.star S sm.toStar x)
    rw [h1, h2]

/-- Evaluation of `Semiheap.biunitEquivStarMonoid`. -/
@[simp]
theorem biunitEquivStarMonoid_apply (S : Type*) (s : Semiheap S) (e : S)
    (he : @IsBiunit S s.toTernar e) :
    biunitEquivStarMonoid S ⟨s, ⟨e, he⟩⟩ =
      ⟨@IsBiunit.monoid S s e he, @IsBiunit.starMul S s e he⟩ := rfl

/-- Inverse evaluation of `Semiheap.biunitEquivStarMonoid`. -/
@[simp]
theorem biunitEquivStarMonoid_symm_apply (S : Type*) (m : Monoid S) (sm : @StarMul S m.toMul) :
    (biunitEquivStarMonoid S).symm ⟨m, sm⟩ =
      ⟨@ofStarMul S m.toSemigroup sm, ⟨m.one, @ofStarMul_isBiunit_one S m sm⟩⟩ := rfl

end Semiheap

/-! ### Section 4: Specialization to Heaps and Groups -/

namespace Heap

section PointedGroup

variable {H : Type*} [Heap H]

/-- Fixing any basepoint `e : H` in a heap `H` equips `H` with a group structure having
`x * y = ⁅x, e, y⁆`, `1 = e`, and `x⁻¹ = ⁅e, x, e⁆`. -/
@[instance_reducible]
def toGroup (e : H) : Group H :=
  { (Heap.isBiunit e).monoid with
    inv := Ternar.middleShift e e
    inv_mul_cancel := fun x ↦ by
      change Ternar.br (Ternar.br e x e) e x = e
      rw [Semiheap.br_assoc_left, Heap.br_self_left, Heap.br_self_right] }

/-- Multiplication in `Heap.toGroup e` is `⁅x, e, y⁆`. -/
theorem toGroup_mul (e x y : H) : (toGroup e).mul x y = Ternar.br x e y := rfl

/-- Identity element in `Heap.toGroup e` is `e`. -/
theorem toGroup_one (e : H) : (toGroup e).one = e := rfl

/-- Inverse in `Heap.toGroup e` is `⁅e, x, e⁆`. -/
theorem toGroup_inv (e x : H) : (toGroup e).inv x = Ternar.br e x e := rfl

/-- Reconstruction of the heap bracket from `Heap.toGroup e`:
`⁅a, b, c⁆ = (a * b⁻¹) * c` in `Heap.toGroup e`. -/
theorem br_eq_retract_inv (e a b c : H) :
    Ternar.br a b c = (toGroup e).mul ((toGroup e).mul a ((toGroup e).inv b)) c :=
  (Heap.isBiunit e).br_eq_retract_middleShift a b c

/-- Basepoint-change group isomorphism `x ↦ ⁅x, e, u⁆` from `Heap.toGroup e` to
`Heap.toGroup u`. -/
def mulEquivOfPoint (e u : H) :
    @MulEquiv H H (toGroup e).toMul (toGroup u).toMul :=
  @StarMulEquiv.toMulEquiv H H (Heap.isBiunit e).monoid.toMul (Heap.isBiunit u).monoid.toMul
    (Heap.isBiunit e).star (Heap.isBiunit u).star
    ((Heap.isBiunit e).starMulEquiv (Heap.isBiunit u))

/-- Evaluation of `Heap.mulEquivOfPoint`. -/
@[simp]
theorem mulEquivOfPoint_apply (e u x : H) : mulEquivOfPoint e u x = Ternar.br x e u := rfl

/-- Inverse evaluation of `Heap.mulEquivOfPoint`. -/
@[simp]
theorem mulEquivOfPoint_symm_apply (e u y : H) :
    (@MulEquiv.symm H H (toGroup e).toMul (toGroup u).toMul (mulEquivOfPoint e u)) y =
      Ternar.br y u e := rfl

/-- `Heap.mulEquivOfPoint e u` maps the identity `e` of `Heap.toGroup e` to the identity `u` of
`Heap.toGroup u`. -/
theorem mulEquivOfPoint_one (e u : H) : mulEquivOfPoint e u e = u :=
  (Heap.isBiunit e).starMulEquiv_one (Heap.isBiunit u)

/-- `Heap.mulEquivOfPoint e e` is the identity group automorphism. -/
theorem mulEquivOfPoint_self (e : H) :
    mulEquivOfPoint e e = @MulEquiv.refl H (toGroup e).toMul := by
  refine @MulEquiv.ext H H (toGroup e).toMul (toGroup e).toMul _ _ fun x ↦ ?_
  exact Heap.br_self_right e x

/-- Basepoint-change group isomorphisms satisfy the cocycle law:
`(mulEquivOfPoint e u).trans (mulEquivOfPoint u w) = mulEquivOfPoint e w`. -/
theorem mulEquivOfPoint_trans (e u w : H) :
    @MulEquiv.trans H H H (toGroup e).toMul (toGroup u).toMul (toGroup w).toMul
      (mulEquivOfPoint e u) (mulEquivOfPoint u w) = mulEquivOfPoint e w := by
  refine @MulEquiv.ext H H (toGroup e).toMul (toGroup w).toMul _ _ fun x ↦ ?_
  change Ternar.br (Ternar.br x e u) u w = Ternar.br x e w
  calc Ternar.br (Ternar.br x e u) u w
    _ = Ternar.br x e (Ternar.br u u w) := Semiheap.br_assoc_right x e u u w
    _ = Ternar.br x e w := by rw [Heap.br_self_left]

end PointedGroup

/-- Canonical bijection between pointed heap structures `(h : Heap H) × H` and group structures
`Group H` (holding uniformly even when `H` is empty). -/
def pointedEquivGroup (H : Type*) : ((_ : Heap H) × H) ≃ Group H where
  toFun p := @toGroup H p.1 p.2
  invFun g := ⟨@ofGroup H g, g.one⟩
  left_inv p := by
    rcases p with ⟨h, e⟩
    have hh : @ofGroup H (@toGroup H h e) = h := by
      refine Heap.ext fun a b c ↦ ?_
      exact (@br_eq_retract_inv H h e a b c).symm
    exact Sigma.ext hh HEq.rfl
  right_inv g := by
    refine Group.ext (funext fun x ↦ funext fun y ↦ ?_)
    change g.mul (g.mul x (g.inv g.one)) y = g.mul x y
    have h1 : g.mul (g.inv g.one) g.one = g.inv g.one := @mul_one H g.toMulOneClass (g.inv g.one)
    have h2 : g.mul (g.inv g.one) g.one = g.one := @inv_mul_cancel H g g.one
    have hone : g.inv g.one = g.one := h1.symm.trans h2
    have hmul1 : g.mul x g.one = x := @mul_one H g.toMulOneClass x
    rw [hone, hmul1]

/-- Evaluation of `Heap.pointedEquivGroup`. -/
@[simp]
theorem pointedEquivGroup_apply (H : Type*) (h : Heap H) (e : H) :
    pointedEquivGroup H ⟨h, e⟩ = @toGroup H h e := rfl

/-- Inverse evaluation of `Heap.pointedEquivGroup`. -/
@[simp]
theorem pointedEquivGroup_symm_apply (H : Type*) (g : Group H) :
    (pointedEquivGroup H).symm g = ⟨@ofGroup H g, g.one⟩ := rfl

end Heap

/-! ### Section 5: Concrete Witnesses -/

section Witnesses

open scoped SetRel

/-- Under Wagner's monoid structure on `SetRel.semiheap (Fin 2) (Fin 2)` at `SetRel.id`, the
identity element is `SetRel.id`. -/
theorem SetRel.finTwo_biunit_monoid_one :
    (@Semiheap.IsBiunit.monoid (SetRel (Fin 2) (Fin 2)) (SetRel.semiheap (Fin 2) (Fin 2))
      SetRel.id (SetRel.isBiunit_id (Fin 2))).one = SetRel.id := rfl

/-- Under Wagner's monoid structure on `SetRel.semiheap (Fin 2) (Fin 2)` at `SetRel.id`,
multiplication reverses relational composition: `R₁ * R₂ = R₂ ○ R₁`. -/
theorem SetRel.finTwo_biunit_monoid_mul (R₁ R₂ : SetRel (Fin 2) (Fin 2)) :
    (@Semiheap.IsBiunit.monoid (SetRel (Fin 2) (Fin 2)) (SetRel.semiheap (Fin 2) (Fin 2))
      SetRel.id (SetRel.isBiunit_id (Fin 2))).mul R₁ R₂ = R₂ ○ R₁ := by
  change R₂ ○ SetRel.id.inv ○ R₁ = R₂ ○ R₁
  rw [SetRel.inv_id, SetRel.comp_id]

/-- Under Wagner's `StarMul` structure on `SetRel.semiheap (Fin 2) (Fin 2)` at `SetRel.id`,
`star R` is the relational converse `R.inv`. -/
theorem SetRel.finTwo_biunit_star (R : SetRel (Fin 2) (Fin 2)) :
    @Star.star (SetRel (Fin 2) (Fin 2))
      (@Semiheap.IsBiunit.star (SetRel (Fin 2) (Fin 2)) (SetRel.semiheap (Fin 2) (Fin 2))
        SetRel.id (SetRel.isBiunit_id (Fin 2))) R = R.inv := by
  change SetRel.id ○ R.inv ○ SetRel.id = R.inv
  rw [SetRel.id_comp, SetRel.comp_id]

/-- Concrete witness on `Fin 2` that Wagner's star monoid for `SetRel.semiheap (Fin 2) (Fin 2)`
at `SetRel.id` has non-trivial involution (`star {(0, 1)} ≠ {(0, 1)}`). -/
theorem SetRel.finTwo_asym_star_ne :
    let R : SetRel (Fin 2) (Fin 2) := {((0 : Fin 2), (1 : Fin 2))}
    @Star.star (SetRel (Fin 2) (Fin 2))
      (@Semiheap.IsBiunit.star (SetRel (Fin 2) (Fin 2)) (SetRel.semiheap (Fin 2) (Fin 2))
        SetRel.id (SetRel.isBiunit_id (Fin 2))) R ≠ R := by
  intro R h
  rw [SetRel.finTwo_biunit_star] at h
  have hmem : ((1 : Fin 2), (0 : Fin 2)) ∈ R.inv := Set.mem_singleton _
  rw [h] at hmem
  have h1 : (1 : Fin 2) = 0 := congrArg Prod.fst hmem
  exact absurd h1 (by decide)

/-- Concrete witness on `Fin 2` that Wagner's monoid for `SetRel.semiheap (Fin 2) (Fin 2)` at
`SetRel.id` is non-commutative. -/
theorem SetRel.finTwo_asym_mul_ne_comm :
    let R₁ : SetRel (Fin 2) (Fin 2) := {((0 : Fin 2), (1 : Fin 2))}
    let R₂ : SetRel (Fin 2) (Fin 2) := {((1 : Fin 2), (1 : Fin 2))}
    let m := @Semiheap.IsBiunit.monoid (SetRel (Fin 2) (Fin 2)) (SetRel.semiheap (Fin 2) (Fin 2))
      SetRel.id (SetRel.isBiunit_id (Fin 2))
    m.mul R₁ R₂ ≠ m.mul R₂ R₁ := by
  intro R₁ R₂ m h
  rw [SetRel.finTwo_biunit_monoid_mul, SetRel.finTwo_biunit_monoid_mul] at h
  have hmem : ((0 : Fin 2), (1 : Fin 2)) ∈ R₁ ○ R₂ :=
    ⟨(1 : Fin 2), Set.mem_singleton _, Set.mem_singleton _⟩
  rw [← h] at hmem
  obtain ⟨_, hy₂, _⟩ := hmem
  have h01 : (0 : Fin 2) = 1 := congrArg Prod.fst hy₂
  exact absurd h01 (by decide)

namespace Int

/-- Zero is a biunit in `Int.addSemiheap`. -/
theorem isBiunit_addSemiheap_zero :
    @Semiheap.IsBiunit ℤ Int.addSemiheap.toTernar 0 :=
  (Int.isBiunit_addSemiheap_iff 0).2 rfl

/-- Under `Semiheap.IsBiunit.monoid` on `Int.addSemiheap` at `0`, the identity element is `0`. -/
theorem addSemiheap_biunit_zero_one :
    (@Semiheap.IsBiunit.monoid ℤ Int.addSemiheap 0 isBiunit_addSemiheap_zero).one = 0 := rfl

/-- Under `Semiheap.IsBiunit.monoid` on `Int.addSemiheap` at `0`, multiplication is ordinary
addition `x + y`. -/
theorem addSemiheap_biunit_zero_mul (x y : ℤ) :
    (@Semiheap.IsBiunit.monoid ℤ Int.addSemiheap 0 isBiunit_addSemiheap_zero).mul x y = x + y := by
  change Int.addSemiheap.br x 0 y = x + y
  rw [Int.addSemiheap_br]
  omega

/-- Under `Semiheap.IsBiunit.star` on `Int.addSemiheap` at `0`, the involution is the identity
`star x = x` (matching `x * star y * z = x + y + z`). -/
theorem addSemiheap_biunit_zero_star (x : ℤ) :
    @Star.star ℤ (@Semiheap.IsBiunit.star ℤ Int.addSemiheap 0 isBiunit_addSemiheap_zero) x = x := by
  change Int.addSemiheap.br 0 x 0 = x
  rw [Int.addSemiheap_br]
  omega

/-- Under `Semiheap.IsBiunit.star` on `Int.subAddHeap` at `0`, the involution is negation
`star x = -x`. -/
theorem subAddHeap_biunit_zero_star (x : ℤ) :
    @Star.star ℤ
      (@Semiheap.IsBiunit.star ℤ Int.subAddHeap.toSemiheap 0
        (@Heap.isBiunit ℤ Int.subAddHeap 0)) x = -x := by
  change Int.subAddHeap.br 0 x 0 = -x
  rw [Int.subAddHeap_br]
  omega

/-- Under `Heap.toGroup` on `Int.subAddHeap` at basepoint `1`, the group identity is `(1 : ℤ)`. -/
theorem subAddHeap_toGroup_one_one :
    (@Heap.toGroup ℤ Int.subAddHeap 1).one = 1 := rfl

/-- Under `Heap.toGroup` on `Int.subAddHeap` at basepoint `1`, multiplication is `x - 1 + y`. -/
theorem subAddHeap_toGroup_one_mul (x y : ℤ) :
    (@Heap.toGroup ℤ Int.subAddHeap 1).mul x y = x - 1 + y := rfl

/-- Under `Heap.toGroup` on `Int.subAddHeap` at basepoint `1`, inversion is `2 - x`. -/
theorem subAddHeap_toGroup_one_inv (x : ℤ) :
    (@Heap.toGroup ℤ Int.subAddHeap 1).inv x = 2 - x := by
  change Int.subAddHeap.br 1 x 1 = 2 - x
  rw [Int.subAddHeap_br]
  omega

end Int

end Witnesses
