module

public import PaperLib.Algebra.Quandle.Basic
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.GroupTheory.Abelianization.Defs

import Mathlib.Tactic.Group

/-!
# Universal Enveloping Groups of Racks and Quandles

Building on `Mathlib.Algebra.Quandle` (`Rack.EnvelGroup`, `Rack.toEnvelGroup`, `Rack.envelAction`)
and `PaperLib.Algebra.Quandle.Basic`, this module develops the functoriality, generator
structure, canonical integer augmentation, inner automorphism comparison, orbit conjugacy,
connected-rack abelianization, and free-abelian trivial-quandle isomorphism of the universal
enveloping group `Rack.EnvelGroup R` of a rack `R`.

## Main declarations

- `Quandle.Conj.map_apply`, `Quandle.Conj.map_id`, `Quandle.Conj.map_comp`,
  `Rack.toEnvelGroup_act`, `Rack.toEnvelGroup_invAct`, `Rack.toEnvelGroup.map_toEnvelGroup`,
  `Rack.toEnvelGroup.map_symm_apply`, `Rack.EnvelGroup.hom_ext`, `Rack.EnvelGroup.hom_ext_iff`,
  `Rack.EnvelGroup.closure_range_toEnvelGroup`: conjugation functor APIs, generator relations,
  universal-property extensionality, and subgroup generation of `EnvelGroup R`.
- `Rack.EnvelGroup.mapHom`, `Rack.EnvelGroup.mapEquiv`: functorial group homomorphisms and group
  isomorphisms on `Rack.EnvelGroup` induced by shelf homomorphisms and rack equivalences.
- `Rack.envelAugmentation`, `Rack.envelAugmentation_comp_mapHom`, `Rack.toEnvelGroup_ne_one`,
  `Rack.toEnvelGroup_zpow_eq_one_iff`, `Rack.toEnvelGroup_pow_eq_one_iff`,
  `Rack.zpow_toEnvelGroup_injective`, `Rack.not_isOfFinOrder_toEnvelGroup`,
  `Rack.orderOf_toEnvelGroup`, `Rack.EnvelGroup.instNontrivial`, `Rack.EnvelGroup.instInfinite`,
  `Rack.EnvelGroup.instSubsingletonOfIsEmpty`, `Rack.nontrivial_envelGroup_iff`,
  `Rack.surjective_envelAugmentation_iff`: canonical augmentation into `Multiplicative ℤ`,
  naturality, infinite order of every generator `toEnvelGroup R x`, and empty vs nonempty criteria.
- `Rack.envelAutAction`, `Rack.toPermHom_comp_envelAutAction`,
  `Rack.envelAutAction_apply_eq_envelAction`, `Rack.range_envelAutAction`,
  `Rack.conj_toEnvelGroup`, `Rack.isConj_toEnvelGroup_of_mem_orbit`,
  `Rack.IsConnected.isConj_toEnvelGroup`, `Rack.IsConnected.apply_toEnvelGroup_eq`,
  `Rack.IsConnected.abelianizationEnvelGroupEquiv`, `Rack.IsConnected.liftAbelian`,
  `Rack.IsConnected.existsUnique_comp_envelAugmentation`: canonical action into `R ≃◃ R`, equality
  of its range with `Rack.innerAutSubgroup R`, generator conjugacy on `Inn(R)`-orbits, and
  isomorphism `Abelianization (EnvelGroup R) ≃* Multiplicative ℤ` for connected racks.
- `Rack.EnvelGroup.mul_comm_of_isTrivial`, `Rack.EnvelGroup.mul_comm_trivial`,
  `Rack.EnvelGroup.instCommGroupTrivial`, `Rack.EnvelGroup.trivialEquivFinsupp`,
  `Rack.toEnvelGroup_trivial_injective`,
  `Quandle.exists_nontrivial_all_isConj_toEnvelGroup_and_not`: commutativity of `EnvelGroup R` on
  trivial racks, explicit isomorphism `EnvelGroup (Shelf.Trivial X) ≃* Multiplicative (X →₀ ℤ)`,
  and `[Nontrivial]` generator-conjugacy witnesses.
-/

@[expose] public section

open scoped Quandles

/-! ### Conjugation Functor Helpers, Generators, and Universal Extensionality -/

namespace Quandle.Conj

section Group
variable {G H K : Type*} [Group G] [Group H] [Group K]

/-- Evaluation of `Quandle.Conj.map f` on an element `x : Conj G`. -/
@[simp, grind =]
theorem map_apply (f : G →* H) (x : Conj G) : Conj.map f x = f x :=
  rfl

variable (G) in
/-- `Quandle.Conj.map` sends `MonoidHom.id G` to `ShelfHom.id (Conj G)`. -/
@[simp]
theorem map_id : Conj.map (MonoidHom.id G) = ShelfHom.id (Conj G) := by
  ext x
  rfl

/-- Functoriality of `Quandle.Conj.map` under group homomorphism composition. -/
theorem map_comp (g : H →* K) (f : G →* H) :
    Conj.map (g.comp f) = (Conj.map g).comp (Conj.map f) := by
  ext x
  rfl

end Group

end Quandle.Conj

namespace Rack

section UniversalProperty
variable {R G : Type*} [Rack R] [Group G]

/-- The canonical rack homomorphism `toEnvelGroup R` intertwines `◃` with group conjugation in
`EnvelGroup R`. -/
theorem toEnvelGroup_act (x y : R) :
    toEnvelGroup R (x ◃ y) = toEnvelGroup R x * toEnvelGroup R y * (toEnvelGroup R x)⁻¹ :=
  (toEnvelGroup R).map_act

/-- The canonical rack homomorphism `toEnvelGroup R` intertwines the inverse action `◃⁻¹` with
inverse conjugation `(toEnvelGroup R x)⁻¹ * toEnvelGroup R y * toEnvelGroup R x`. -/
theorem toEnvelGroup_invAct (x y : R) :
    toEnvelGroup R (x ◃⁻¹ y) = (toEnvelGroup R x)⁻¹ * toEnvelGroup R y * toEnvelGroup R x := by
  simpa only [Quandle.conj_invAct_eq] using (toEnvelGroup R).map_invAct x y

/-- Evaluation of the universal lift `toEnvelGroup.map f` on a generator `toEnvelGroup R x`. -/
@[simp, grind =]
theorem toEnvelGroup.map_toEnvelGroup (f : R →◃ Quandle.Conj G) (x : R) :
    toEnvelGroup.map f (toEnvelGroup R x) = f x :=
  DFunLike.congr_fun (toEnvelGroup.univ R G f) x

/-- Evaluation of `toEnvelGroup.map.symm φ` at `x : R`. -/
@[simp, grind =]
theorem toEnvelGroup.map_symm_apply (φ : EnvelGroup R →* G) (x : R) :
    toEnvelGroup.map.symm φ x = φ (toEnvelGroup R x) :=
  rfl

/-- Two group homomorphisms out of `EnvelGroup R` are equal if they agree on every generator
`toEnvelGroup R x`. -/
@[ext]
theorem EnvelGroup.hom_ext {φ ψ : EnvelGroup R →* G}
    (h : ∀ x : R, φ (toEnvelGroup R x) = ψ (toEnvelGroup R x)) : φ = ψ :=
  toEnvelGroup.map.symm.injective (DFunLike.ext _ _ h)

variable (R) in
/-- The image of `toEnvelGroup R : R → EnvelGroup R` generates `EnvelGroup R` as a group. -/
@[simp]
theorem EnvelGroup.closure_range_toEnvelGroup :
    Subgroup.closure (Set.range (toEnvelGroup R)) = ⊤ := by
  let K : Subgroup (EnvelGroup R) := Subgroup.closure (Set.range (toEnvelGroup R))
  let f : R →◃ Quandle.Conj K :=
    { toFun := fun x ↦ ⟨toEnvelGroup R x, Subgroup.subset_closure ⟨x, rfl⟩⟩
      map_act' := fun {x y} ↦ Subtype.ext (toEnvelGroup_act x y) }
  have hsec : K.subtype.comp (toEnvelGroup.map f) = MonoidHom.id (EnvelGroup R) := by
    ext x
    change K.subtype (toEnvelGroup.map f (toEnvelGroup R x)) = toEnvelGroup R x
    rw [toEnvelGroup.map_toEnvelGroup]
    rfl
  rw [Subgroup.eq_top_iff']
  intro w
  have hw : K.subtype (toEnvelGroup.map f w) = w := DFunLike.congr_fun hsec w
  exact hw ▸ (toEnvelGroup.map f w).property

end UniversalProperty

/-! ### Functoriality on Shelf Homomorphisms and Rack Equivalences -/

namespace EnvelGroup

section Functoriality
variable {R₁ R₂ R₃ : Type*} [Rack R₁] [Rack R₂] [Rack R₃]

/-- Group homomorphism `EnvelGroup R₁ →* EnvelGroup R₂` induced by a shelf homomorphism
`f : R₁ →◃ R₂` between racks. -/
def mapHom (f : R₁ →◃ R₂) : EnvelGroup R₁ →* EnvelGroup R₂ :=
  toEnvelGroup.map ((toEnvelGroup R₂).comp f)

/-- Definitional unfolding of `Rack.EnvelGroup.mapHom`. -/
theorem mapHom_def (f : R₁ →◃ R₂) :
    mapHom f = toEnvelGroup.map ((toEnvelGroup R₂).comp f) :=
  rfl

/-- Action of `Rack.EnvelGroup.mapHom f` on a generator `toEnvelGroup R₁ x`. -/
@[simp, grind =]
theorem mapHom_toEnvelGroup (f : R₁ →◃ R₂) (x : R₁) :
    mapHom f (toEnvelGroup R₁ x) = toEnvelGroup R₂ (f x) := by
  simp [mapHom]

/-- Uniqueness characterization of `Rack.EnvelGroup.mapHom f` by its action on generators. -/
theorem eq_mapHom_iff {f : R₁ →◃ R₂} {φ : EnvelGroup R₁ →* EnvelGroup R₂} :
    φ = mapHom f ↔ ∀ x : R₁, φ (toEnvelGroup R₁ x) = toEnvelGroup R₂ (f x) := by
  rw [EnvelGroup.hom_ext_iff]
  simp only [mapHom_toEnvelGroup]

/-- `Rack.EnvelGroup.mapHom` preserves the identity shelf homomorphism. -/
@[simp]
theorem mapHom_id : mapHom (ShelfHom.id R₁) = MonoidHom.id (EnvelGroup R₁) := by
  ext x
  simp

/-- Functoriality of `Rack.EnvelGroup.mapHom` under composition of shelf homomorphisms. -/
theorem mapHom_comp (g : R₂ →◃ R₃) (f : R₁ →◃ R₂) :
    mapHom (g.comp f) = (mapHom g).comp (mapHom f) := by
  ext x
  simp

/-- Pointwise composition law for `Rack.EnvelGroup.mapHom`. -/
@[simp]
theorem mapHom_comp_apply (g : R₂ →◃ R₃) (f : R₁ →◃ R₂) (w : EnvelGroup R₁) :
    mapHom g (mapHom f w) = mapHom (g.comp f) w :=
  (DFunLike.congr_fun (mapHom_comp g f) w).symm

/-- Group isomorphism `EnvelGroup R₁ ≃* EnvelGroup R₂` induced by a rack equivalence
`e : R₁ ≃◃ R₂`. -/
def mapEquiv (e : R₁ ≃◃ R₂) : EnvelGroup R₁ ≃* EnvelGroup R₂ :=
  { mapHom e.toShelfHom with
    invFun := mapHom e.symm.toShelfHom
    left_inv := fun w ↦ by
      have h : (mapHom e.symm.toShelfHom).comp (mapHom e.toShelfHom) =
          MonoidHom.id (EnvelGroup R₁) := by
        ext x
        simp
      exact DFunLike.congr_fun h w
    right_inv := fun w ↦ by
      have h : (mapHom e.toShelfHom).comp (mapHom e.symm.toShelfHom) =
          MonoidHom.id (EnvelGroup R₂) := by
        ext x
        simp
      exact DFunLike.congr_fun h w }

/-- Definitional characterization of `Rack.EnvelGroup.mapEquiv` as a `MonoidHom`. -/
@[simp]
theorem toMonoidHom_mapEquiv (e : R₁ ≃◃ R₂) :
    (mapEquiv e : EnvelGroup R₁ →* EnvelGroup R₂) = mapHom e.toShelfHom :=
  rfl

/-- Evaluation of `Rack.EnvelGroup.mapEquiv e` as `mapHom e.toShelfHom`. -/
@[simp, grind =]
theorem mapEquiv_apply (e : R₁ ≃◃ R₂) (w : EnvelGroup R₁) :
    mapEquiv e w = mapHom e.toShelfHom w :=
  rfl

/-- Evaluation of `(Rack.EnvelGroup.mapEquiv e).symm` as `mapHom e.symm.toShelfHom`. -/
@[simp, grind =]
theorem mapEquiv_symm_apply (e : R₁ ≃◃ R₂) (w : EnvelGroup R₂) :
    (mapEquiv e).symm w = mapHom e.symm.toShelfHom w :=
  rfl

/-- Action of `Rack.EnvelGroup.mapEquiv` on generators `toEnvelGroup R₁ x`. -/
theorem mapEquiv_toEnvelGroup (e : R₁ ≃◃ R₂) (x : R₁) :
    mapEquiv e (toEnvelGroup R₁ x) = toEnvelGroup R₂ (e x) := by
  simp

/-- Compatibility of `Rack.EnvelGroup.mapEquiv` with `ShelfEquiv.symm`. -/
theorem mapEquiv_symm (e : R₁ ≃◃ R₂) : (mapEquiv e).symm = mapEquiv e.symm :=
  rfl

/-- `Rack.EnvelGroup.mapEquiv` preserves `ShelfEquiv.refl R₁`. -/
@[simp]
theorem mapEquiv_refl : mapEquiv (ShelfEquiv.refl R₁) = MulEquiv.refl (EnvelGroup R₁) := by
  ext w
  simp [ShelfEquiv.toShelfHom_refl]

/-- Compatibility of `Rack.EnvelGroup.mapEquiv` with diagram-order `ShelfEquiv.trans`. -/
theorem mapEquiv_trans (e₁ : R₁ ≃◃ R₂) (e₂ : R₂ ≃◃ R₃) :
    mapEquiv (e₁.trans e₂) = (mapEquiv e₁).trans (mapEquiv e₂) := by
  ext w
  simp

end Functoriality

end EnvelGroup

/-! ### Canonical Augmentation and Infinite Order of Generators -/

section Augmentation
variable {R R₁ R₂ : Type*} [Rack R] [Rack R₁] [Rack R₂]

variable (R) in
/-- Canonical augmentation homomorphism `EnvelGroup R →* Multiplicative ℤ` sending every generator
`toEnvelGroup R x` to `Multiplicative.ofAdd 1`. -/
def envelAugmentation : EnvelGroup R →* Multiplicative ℤ :=
  toEnvelGroup.map ⟨fun _ ↦ Multiplicative.ofAdd (1 : ℤ), by simp⟩

variable (R) in
/-- Definitional unfolding of `Rack.envelAugmentation`. -/
theorem envelAugmentation_def :
    envelAugmentation R = toEnvelGroup.map ⟨fun _ ↦ Multiplicative.ofAdd (1 : ℤ), by simp⟩ :=
  rfl

/-- Evaluation of `Rack.envelAugmentation R` on a generator `toEnvelGroup R x`. -/
@[simp, grind =]
theorem envelAugmentation_toEnvelGroup (x : R) :
    envelAugmentation R (toEnvelGroup R x) = Multiplicative.ofAdd (1 : ℤ) :=
  toEnvelGroup.map_toEnvelGroup _ x

/-- Additive evaluation `(envelAugmentation R (toEnvelGroup R x)).toAdd = 1` on any generator. -/
@[grind =]
theorem toAdd_envelAugmentation_toEnvelGroup (x : R) :
    (envelAugmentation R (toEnvelGroup R x)).toAdd = 1 := by
  simp

/-- Additive evaluation `(envelAugmentation R (toEnvelGroup R x ^ k)).toAdd = k` on integer powers
of any generator. -/
theorem envelAugmentation_toEnvelGroup_zpow (x : R) (k : ℤ) :
    (envelAugmentation R (toEnvelGroup R x ^ k)).toAdd = k := by
  simp

/-- Uniqueness characterization of `Rack.envelAugmentation R` on generators. -/
theorem eq_envelAugmentation_iff {φ : EnvelGroup R →* Multiplicative ℤ} :
    φ = envelAugmentation R ↔ ∀ x : R, φ (toEnvelGroup R x) = Multiplicative.ofAdd (1 : ℤ) := by
  rw [EnvelGroup.hom_ext_iff]
  simp only [envelAugmentation_toEnvelGroup]

/-- Naturality of `Rack.envelAugmentation` with respect to `Rack.EnvelGroup.mapHom`. -/
theorem envelAugmentation_comp_mapHom (f : R₁ →◃ R₂) :
    (envelAugmentation R₂).comp (EnvelGroup.mapHom f) = envelAugmentation R₁ := by
  ext x
  simp

/-- Pointwise naturality of `Rack.envelAugmentation` along `Rack.EnvelGroup.mapHom f`. -/
@[simp, grind =]
theorem envelAugmentation_mapHom (f : R₁ →◃ R₂) (w : EnvelGroup R₁) :
    envelAugmentation R₂ (EnvelGroup.mapHom f w) = envelAugmentation R₁ w :=
  DFunLike.congr_fun (envelAugmentation_comp_mapHom f) w

/-- Naturality of `Rack.envelAugmentation` across `Rack.EnvelGroup.mapEquiv`. -/
theorem envelAugmentation_mapEquiv (e : R₁ ≃◃ R₂) (w : EnvelGroup R₁) :
    envelAugmentation R₂ (EnvelGroup.mapEquiv e w) = envelAugmentation R₁ w := by
  simp

/-- Every generator `toEnvelGroup R x` is distinct from `1` in `EnvelGroup R`. -/
theorem toEnvelGroup_ne_one (x : R) : toEnvelGroup R x ≠ 1 := by
  intro h
  have h1 : (envelAugmentation R (toEnvelGroup R x)).toAdd = 0 := by
    rw [h, map_one, toAdd_one]
  rw [toAdd_envelAugmentation_toEnvelGroup] at h1
  exact one_ne_zero h1

/-- An integer power `toEnvelGroup R x ^ k` equals `1` if and only if `k = 0`. -/
@[simp]
theorem toEnvelGroup_zpow_eq_one_iff (x : R) (k : ℤ) :
    toEnvelGroup R x ^ k = 1 ↔ k = 0 := by
  refine ⟨fun h ↦ ?_, fun hk ↦ by rw [hk, zpow_zero]⟩
  have haug := congrArg (fun w ↦ (envelAugmentation R w).toAdd) h
  simpa only [envelAugmentation_toEnvelGroup_zpow, map_one, toAdd_one] using haug

/-- A natural-number power `toEnvelGroup R x ^ n` equals `1` if and only if `n = 0`. -/
@[simp]
theorem toEnvelGroup_pow_eq_one_iff (x : R) (n : ℕ) :
    toEnvelGroup R x ^ n = 1 ↔ n = 0 := by
  rw [← zpow_natCast, toEnvelGroup_zpow_eq_one_iff, Nat.cast_eq_zero]

/-- Integer powers `k ↦ toEnvelGroup R x ^ k` of any generator inject `ℤ` into `EnvelGroup R`. -/
theorem zpow_toEnvelGroup_injective (x : R) :
    Function.Injective (fun k : ℤ ↦ toEnvelGroup R x ^ k) := by
  intro k₁ k₂ h
  have haug := congrArg (fun w ↦ (envelAugmentation R w).toAdd) h
  simpa only [envelAugmentation_toEnvelGroup_zpow] using haug

/-- Every generator `toEnvelGroup R x` has infinite order in `EnvelGroup R`. -/
theorem not_isOfFinOrder_toEnvelGroup (x : R) : ¬ IsOfFinOrder (toEnvelGroup R x) := by
  rw [isOfFinOrder_iff_pow_eq_one]
  rintro ⟨n, hn, hpow⟩
  exact hn.ne' ((toEnvelGroup_pow_eq_one_iff x n).mp hpow)

/-- Every generator `toEnvelGroup R x` has `orderOf = 0` in `EnvelGroup R`. -/
@[simp]
theorem orderOf_toEnvelGroup (x : R) : orderOf (toEnvelGroup R x) = 0 :=
  orderOf_eq_zero_iff.mpr (not_isOfFinOrder_toEnvelGroup x)

namespace EnvelGroup

/-- Whenever `R` is nonempty, `EnvelGroup R` is nontrivial. -/
instance instNontrivial [Nonempty R] : Nontrivial (EnvelGroup R) := by
  obtain ⟨x⟩ := ‹Nonempty R›
  exact ⟨⟨toEnvelGroup R x, 1, toEnvelGroup_ne_one x⟩⟩

/-- Whenever `R` is nonempty, `EnvelGroup R` is infinite. -/
instance instInfinite [Nonempty R] : Infinite (EnvelGroup R) := by
  obtain ⟨x⟩ := ‹Nonempty R›
  exact Infinite.of_injective _ (zpow_toEnvelGroup_injective x)

/-- When `R` is empty, `EnvelGroup R` is the trivial subsingleton group. -/
instance instSubsingletonOfIsEmpty [IsEmpty R] : Subsingleton (EnvelGroup R) := by
  have hid : MonoidHom.id (EnvelGroup R) = (1 : EnvelGroup R →* EnvelGroup R) := by
    ext x
    exact IsEmpty.elim ‹IsEmpty R› x
  refine ⟨fun u v ↦ ?_⟩
  have hu : u = 1 := DFunLike.congr_fun hid u
  have hv : v = 1 := DFunLike.congr_fun hid v
  exact hu.trans hv.symm

end EnvelGroup

variable (R) in
/-- `EnvelGroup R` is nontrivial if and only if `R` is nonempty. -/
theorem nontrivial_envelGroup_iff : Nontrivial (EnvelGroup R) ↔ Nonempty R := by
  refine ⟨fun h ↦ ?_, fun _ ↦ inferInstance⟩
  by_contra hne
  have : IsEmpty R := not_nonempty_iff.mp hne
  exact not_subsingleton (EnvelGroup R) inferInstance

variable (R) in
/-- The canonical augmentation `envelAugmentation R : EnvelGroup R →* Multiplicative ℤ` is
surjective if and only if `R` is nonempty. -/
theorem surjective_envelAugmentation_iff :
    Function.Surjective (envelAugmentation R) ↔ Nonempty R := by
  refine ⟨fun hsurj ↦ ?_, fun ⟨x⟩ m ↦ ⟨toEnvelGroup R x ^ m.toAdd, ?_⟩⟩
  · have : Nontrivial (EnvelGroup R) := hsurj.nontrivial
    exact (nontrivial_envelGroup_iff R).mp this
  · apply Multiplicative.toAdd.injective
    exact envelAugmentation_toEnvelGroup_zpow x m.toAdd

end Augmentation

/-! ### Inner Automorphism Action, Orbit Conjugacy, and Connected Racks -/

section InnerAutAndConnected
variable {R : Type*} [Rack R]

variable (R) in
/-- Canonical group homomorphism `EnvelGroup R →* (R ≃◃ R)` induced by `Rack.innerAutHom R`. -/
def envelAutAction : EnvelGroup R →* (R ≃◃ R) :=
  toEnvelGroup.map (innerAutHom R)

variable (R) in
/-- Definitional unfolding of `Rack.envelAutAction`. -/
theorem envelAutAction_def : envelAutAction R = toEnvelGroup.map (innerAutHom R) :=
  rfl

/-- Action of `Rack.envelAutAction R` on a generator `toEnvelGroup R x`. -/
@[simp, grind =]
theorem envelAutAction_toEnvelGroup (x : R) :
    envelAutAction R (toEnvelGroup R x) = innerAut x := by
  simp [envelAutAction]

variable (R) in
/-- Composing `Rack.envelAutAction R` with `ShelfEquiv.toPermHom R` recovers `Rack.envelAction`. -/
theorem toPermHom_comp_envelAutAction :
    (ShelfEquiv.toPermHom R).comp (envelAutAction R) = envelAction := by
  ext x y
  simp

/-- Pointwise agreement of `Rack.envelAutAction R` and `Rack.envelAction` on `R`. -/
theorem envelAutAction_apply_eq_envelAction (w : EnvelGroup R) (y : R) :
    envelAutAction R w y = envelAction w y := by
  have h := DFunLike.congr_fun (toPermHom_comp_envelAutAction R) w
  exact Equiv.congr_fun h y

variable (R) in
/-- The subgroup range of `Rack.envelAutAction R` equals `Rack.innerAutSubgroup R`. -/
@[simp]
theorem range_envelAutAction : (envelAutAction R).range = innerAutSubgroup R := by
  rw [MonoidHom.range_eq_map, ← EnvelGroup.closure_range_toEnvelGroup, MonoidHom.map_closure,
    ← Set.range_comp]
  have hcomp : envelAutAction R ∘ toEnvelGroup R = innerAut := by
    ext x
    simp
  rw [hcomp, innerAutSubgroup_def]

/-- Conjugating any generator `toEnvelGroup R x` by `w : EnvelGroup R` applies `envelAutAction R w`
to `x`. -/
theorem conj_toEnvelGroup (w : EnvelGroup R) (x : R) :
    w * toEnvelGroup R x * w⁻¹ = toEnvelGroup R (envelAutAction R w x) := by
  have hw : w ∈ Subgroup.closure (Set.range (toEnvelGroup R)) := by
    rw [EnvelGroup.closure_range_toEnvelGroup]
    trivial
  revert x
  induction hw using Subgroup.closure_induction with
  | mem u hu =>
    obtain ⟨z, rfl⟩ := hu
    intro x
    simp
  | one =>
    intro x
    simp
  | mul u v _ _ ihu ihv =>
    intro x
    calc
      (u * v) * toEnvelGroup R x * (u * v)⁻¹
          = u * (v * toEnvelGroup R x * v⁻¹) * u⁻¹ := by group
      _ = u * toEnvelGroup R (envelAutAction R v x) * u⁻¹ := by rw [ihv x]
      _ = toEnvelGroup R (envelAutAction R u (envelAutAction R v x)) := ihu _
      _ = toEnvelGroup R (envelAutAction R (u * v) x) := by rw [map_mul, ShelfEquiv.mul_apply]
  | inv u _ ihu =>
    intro x
    have hpre : u * toEnvelGroup R (envelAutAction R u⁻¹ x) * u⁻¹ = toEnvelGroup R x := by
      rw [ihu, ← ShelfEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one, ShelfEquiv.one_apply]
    calc
      u⁻¹ * toEnvelGroup R x * (u⁻¹)⁻¹
          = u⁻¹ * (u * toEnvelGroup R (envelAutAction R u⁻¹ x) * u⁻¹) * (u⁻¹)⁻¹ := by rw [← hpre]
      _ = toEnvelGroup R (envelAutAction R u⁻¹ x) := by group

/-- Elements in the same `Rack.innerAutSubgroup R`-orbit map to conjugate generators in
`EnvelGroup R`. -/
theorem isConj_toEnvelGroup_of_mem_orbit {x y : R}
    (h : ∃ g : innerAutSubgroup R, g • x = y) :
    IsConj (toEnvelGroup R x) (toEnvelGroup R y) := by
  obtain ⟨⟨g, hg⟩, rfl⟩ := h
  rw [← range_envelAutAction] at hg
  obtain ⟨w, hw⟩ := hg
  refine isConj_iff.mpr ⟨w, ?_⟩
  rw [conj_toEnvelGroup, hw]
  rfl

/-- In a connected rack `R`, all generators `toEnvelGroup R x` lie in a single conjugacy class of
`EnvelGroup R`. -/
theorem IsConnected.isConj_toEnvelGroup (hR : IsConnected R) (x y : R) :
    IsConj (toEnvelGroup R x) (toEnvelGroup R y) :=
  isConj_toEnvelGroup_of_mem_orbit ((isConnected_iff.mp hR).2 x y)

/-- In a connected rack `R`, every group homomorphism `EnvelGroup R →* A` into a commutative group
`A` takes the same value on all generators `toEnvelGroup R x`. -/
theorem IsConnected.apply_toEnvelGroup_eq {A : Type*} [CommGroup A]
    (hR : IsConnected R) (ψ : EnvelGroup R →* A) (x y : R) :
    ψ (toEnvelGroup R x) = ψ (toEnvelGroup R y) := by
  obtain ⟨w, hw⟩ := isConj_iff.mp (hR.isConj_toEnvelGroup y x)
  calc
    ψ (toEnvelGroup R x) = ψ (w * toEnvelGroup R y * w⁻¹) := by rw [← hw]
    _ = ψ w * ψ (toEnvelGroup R y) * (ψ w)⁻¹ := by simp [mul_assoc]
    _ = ψ (toEnvelGroup R y) := by
      rw [mul_right_comm, mul_inv_cancel, one_mul]

/-- For a connected rack `R`, the abelianization of `EnvelGroup R` is canonically isomorphic to
`Multiplicative ℤ` via `envelAugmentation R`. -/
noncomputable def IsConnected.abelianizationEnvelGroupEquiv (hR : IsConnected R) :
    Group.Abelianization (EnvelGroup R) ≃* Multiplicative ℤ :=
  let x₀ : R := hR.1.some
  let fwd : Group.Abelianization (EnvelGroup R) →* Multiplicative ℤ :=
    Group.Abelianization.lift (envelAugmentation R)
  let inv : Multiplicative ℤ →* Group.Abelianization (EnvelGroup R) :=
    { toFun := fun m ↦ Group.Abelianization.of (toEnvelGroup R x₀) ^ m.toAdd
      map_one' := by simp
      map_mul' := fun m₁ m₂ ↦ zpow_add _ m₁.toAdd m₂.toAdd }
  { fwd with
    invFun := inv
    left_inv := fun z ↦ by
      have h : inv.comp fwd = MonoidHom.id (Group.Abelianization (EnvelGroup R)) := by
        apply Group.Abelianization.hom_ext
        ext y
        simp only [MonoidHom.comp_apply, MonoidHom.id_apply, fwd, inv]
        change Group.Abelianization.of (toEnvelGroup R x₀) ^
            (Group.Abelianization.lift (envelAugmentation R)
              (Group.Abelianization.of (toEnvelGroup R y))).toAdd =
          Group.Abelianization.of (toEnvelGroup R y)
        simp only [Group.Abelianization.lift_apply_of, envelAugmentation_toEnvelGroup, toAdd_ofAdd,
          zpow_one]
        exact hR.apply_toEnvelGroup_eq Group.Abelianization.of x₀ y
      exact DFunLike.congr_fun h z
    right_inv := fun m ↦ by
      apply Multiplicative.toAdd.injective
      change (Group.Abelianization.lift (envelAugmentation R)
        (Group.Abelianization.of (toEnvelGroup R x₀) ^ m.toAdd)).toAdd = m.toAdd
      rw [map_zpow, Group.Abelianization.lift_apply_of, envelAugmentation_toEnvelGroup, toAdd_zpow,
        toAdd_ofAdd, zsmul_eq_mul, Int.cast_id, mul_one] }

/-- Evaluation of `IsConnected.abelianizationEnvelGroupEquiv` on `Abelianization.of w`. -/
@[simp, grind =]
theorem IsConnected.abelianizationEnvelGroupEquiv_of (hR : IsConnected R) (w : EnvelGroup R) :
    hR.abelianizationEnvelGroupEquiv (Group.Abelianization.of w) = envelAugmentation R w :=
  Group.Abelianization.lift_apply_of (envelAugmentation R) w

/-- Explicit inverse formula for `IsConnected.abelianizationEnvelGroupEquiv` using any chosen
generator `x : R`. -/
theorem IsConnected.abelianizationEnvelGroupEquiv_symm_apply (hR : IsConnected R)
    (x : R) (m : Multiplicative ℤ) :
    hR.abelianizationEnvelGroupEquiv.symm m =
      Group.Abelianization.of (toEnvelGroup R x) ^ m.toAdd := by
  apply hR.abelianizationEnvelGroupEquiv.injective
  rw [MulEquiv.apply_symm_apply, map_zpow, abelianizationEnvelGroupEquiv_of,
    envelAugmentation_toEnvelGroup]
  apply Multiplicative.toAdd.injective
  simp

/-- Value of `IsConnected.abelianizationEnvelGroupEquiv.symm` on the generator
`Multiplicative.ofAdd 1`, equal to `Abelianization.of (toEnvelGroup R x)` for any `x : R`. -/
theorem IsConnected.abelianizationEnvelGroupEquiv_symm_ofAdd_one (hR : IsConnected R) (x : R) :
    hR.abelianizationEnvelGroupEquiv.symm (Multiplicative.ofAdd 1) =
      Group.Abelianization.of (toEnvelGroup R x) := by
  rw [hR.abelianizationEnvelGroupEquiv_symm_apply x, toAdd_ofAdd, zpow_one]

/-- Unique homomorphism `Multiplicative ℤ →* A` factoring `ψ : EnvelGroup R →* A` through
`envelAugmentation R` when `R` is connected and `A` is commutative. -/
noncomputable def IsConnected.liftAbelian {A : Type*} [CommGroup A]
    (hR : IsConnected R) (ψ : EnvelGroup R →* A) : Multiplicative ℤ →* A :=
  (Group.Abelianization.lift ψ).comp hR.abelianizationEnvelGroupEquiv.symm.toMonoidHom

/-- Composition of `IsConnected.liftAbelian ψ` with `Rack.envelAugmentation R` recovers `ψ`. -/
@[simp]
theorem IsConnected.liftAbelian_comp_envelAugmentation {A : Type*} [CommGroup A]
    (hR : IsConnected R) (ψ : EnvelGroup R →* A) :
    (hR.liftAbelian ψ).comp (envelAugmentation R) = ψ := by
  ext x
  simp only [MonoidHom.comp_apply, IsConnected.liftAbelian, envelAugmentation_toEnvelGroup,
    MulEquiv.coe_toMonoidHom, hR.abelianizationEnvelGroupEquiv_symm_ofAdd_one x,
    Group.Abelianization.lift_apply_of]

/-- Pointwise factorization `hR.liftAbelian ψ (envelAugmentation R w) = ψ w`. -/
@[simp, grind =]
theorem IsConnected.liftAbelian_envelAugmentation {A : Type*} [CommGroup A]
    (hR : IsConnected R) (ψ : EnvelGroup R →* A) (w : EnvelGroup R) :
    hR.liftAbelian ψ (envelAugmentation R w) = ψ w :=
  DFunLike.congr_fun (hR.liftAbelian_comp_envelAugmentation ψ) w

/-- Characterization of `IsConnected.liftAbelian` as the unique factorization through
`envelAugmentation R`. -/
theorem IsConnected.eq_liftAbelian_iff {A : Type*} [CommGroup A]
    (hR : IsConnected R) (ψ : EnvelGroup R →* A) {χ : Multiplicative ℤ →* A} :
    χ = hR.liftAbelian ψ ↔ χ.comp (envelAugmentation R) = ψ := by
  refine ⟨fun h ↦ h ▸ hR.liftAbelian_comp_envelAugmentation ψ, fun h ↦ ?_⟩
  have hsurj : Function.Surjective (envelAugmentation R) :=
    (surjective_envelAugmentation_iff R).mpr hR.1
  refine DFunLike.ext _ _ fun m ↦ ?_
  obtain ⟨w, rfl⟩ := hsurj m
  exact (DFunLike.congr_fun h w).trans (hR.liftAbelian_envelAugmentation ψ w).symm

/-- Universal factorization for connected racks: every group homomorphism from `EnvelGroup R` into a
commutative group `A` factors uniquely through `envelAugmentation R`. -/
theorem IsConnected.existsUnique_comp_envelAugmentation {A : Type*} [CommGroup A]
    (hR : IsConnected R) (ψ : EnvelGroup R →* A) :
    ∃! χ : Multiplicative ℤ →* A, χ.comp (envelAugmentation R) = ψ :=
  ⟨hR.liftAbelian ψ, hR.liftAbelian_comp_envelAugmentation ψ,
    fun _ hχ ↦ (hR.eq_liftAbelian_iff ψ).mpr hχ⟩

end InnerAutAndConnected

/-! ### Enveloping Group of a Trivial Quandle -/

namespace EnvelGroup

/-- For any trivial rack `R` (`Shelf.IsTrivial R`), multiplication in `EnvelGroup R` commutes. -/
theorem mul_comm_of_isTrivial {R : Type*} [Rack R] (hR : Shelf.IsTrivial R)
    (u v : EnvelGroup R) : u * v = v * u := by
  have hsub : Set.range (toEnvelGroup R) ⊆
      (Subgroup.centralizer (Set.range (toEnvelGroup R)) : Set (EnvelGroup R)) := by
    rintro _ ⟨y, rfl⟩ _ ⟨x, rfl⟩
    have hact := toEnvelGroup_act x y
    rw [hR x y] at hact
    exact (eq_mul_inv_iff_mul_eq.mp hact).symm
  have htop : (⊤ : Subgroup (EnvelGroup R)) ≤
      Subgroup.centralizer (⊤ : Subgroup (EnvelGroup R)) := by
    rw [← closure_range_toEnvelGroup R, Subgroup.centralizer_closure]
    exact (Subgroup.closure_le _).mpr hsub
  exact htop (Subgroup.mem_top v) u (Subgroup.mem_top u)

/-- Multiplication in `EnvelGroup (Shelf.Trivial X)` is commutative. -/
theorem mul_comm_trivial {X : Type*} (u v : EnvelGroup (Shelf.Trivial X)) : u * v = v * u :=
  mul_comm_of_isTrivial (Shelf.Trivial.isTrivial X) u v

/-- Commutative group structure on `EnvelGroup (Shelf.Trivial X)`. -/
instance instCommGroupTrivial (X : Type*) : CommGroup (EnvelGroup (Shelf.Trivial X)) :=
  { (inferInstance : Group (EnvelGroup (Shelf.Trivial X))) with mul_comm := mul_comm_trivial }

noncomputable section TrivialFinsupp

/-- Explicit group isomorphism `EnvelGroup (Shelf.Trivial X) ≃* Multiplicative (X →₀ ℤ)` identifying
each generator `toEnvelGroup (Shelf.Trivial X) (.ofVal x)` with the basis element
`Multiplicative.ofAdd (Finsupp.single x 1)`. -/
def trivialEquivFinsupp (X : Type*) :
    EnvelGroup (Shelf.Trivial X) ≃* Multiplicative (X →₀ ℤ) :=
  let fwd : EnvelGroup (Shelf.Trivial X) →* Multiplicative (X →₀ ℤ) :=
    toEnvelGroup.map ⟨fun x ↦ Multiplicative.ofAdd (Finsupp.single x.val (1 : ℤ)), by simp⟩
  let inv : Multiplicative (X →₀ ℤ) →* EnvelGroup (Shelf.Trivial X) :=
    { toFun := fun m ↦ m.toAdd.prod fun x k ↦ toEnvelGroup (Shelf.Trivial X) (.ofVal x) ^ k
      map_one' := by
        change ((0 : X →₀ ℤ).prod fun x k ↦ toEnvelGroup (Shelf.Trivial X) (.ofVal x) ^ k) = 1
        exact Finsupp.prod_zero_index
      map_mul' := fun m₁ m₂ ↦ by
        change ((m₁.toAdd + m₂.toAdd).prod
          fun x k ↦ toEnvelGroup (Shelf.Trivial X) (.ofVal x) ^ k) = _
        exact Finsupp.prod_add_index' (fun _ ↦ zpow_zero _) (fun _ _ _ ↦ zpow_add _ _ _) }
  { fwd with
    invFun := inv
    left_inv := fun w ↦ by
      have h : inv.comp fwd = MonoidHom.id (EnvelGroup (Shelf.Trivial X)) := by
        ext x
        change inv (fwd (toEnvelGroup (Shelf.Trivial X) x)) = toEnvelGroup (Shelf.Trivial X) x
        have hfwd : fwd (toEnvelGroup (Shelf.Trivial X) x) =
            Multiplicative.ofAdd (Finsupp.single x.val (1 : ℤ)) :=
          toEnvelGroup.map_toEnvelGroup _ x
        rw [hfwd]
        change (Finsupp.single x.val (1 : ℤ)).prod
          (fun y k ↦ toEnvelGroup (Shelf.Trivial X) (.ofVal y) ^ k) = _
        rw [Finsupp.prod_single_index (zpow_zero _), zpow_one]
      exact DFunLike.congr_fun h w
    right_inv := fun m ↦ by
      induction m using Multiplicative.rec with
      | ofAdd v =>
        change fwd ((v.prod fun x k ↦ toEnvelGroup (Shelf.Trivial X) (.ofVal x) ^ k)) =
          Multiplicative.ofAdd v
        induction v using Finsupp.induction_linear with
        | zero =>
          rw [Finsupp.prod_zero_index, map_one, ofAdd_zero]
        | add f g ihf ihg =>
          rw [Finsupp.prod_add_index' (fun _ ↦ zpow_zero _) (fun _ _ _ ↦ zpow_add _ _ _),
            map_mul, ihf, ihg, ofAdd_add]
        | single x k =>
          rw [Finsupp.prod_single_index (zpow_zero _), map_zpow]
          have hfwd : fwd (toEnvelGroup (Shelf.Trivial X) (.ofVal x)) =
              Multiplicative.ofAdd (Finsupp.single x (1 : ℤ)) :=
            toEnvelGroup.map_toEnvelGroup _ (Shelf.Trivial.ofVal x)
          rw [hfwd]
          apply Multiplicative.toAdd.injective
          rw [toAdd_zpow, toAdd_ofAdd, toAdd_ofAdd]
          classical
          ext y
          change FunLike.evalAddMonoidHom (X →₀ ℤ) y (k • Finsupp.single x (1 : ℤ)) =
            Finsupp.single x k y
          rw [map_zsmul, FunLike.evalAddMonoidHom_apply]
          by_cases hxy : x = y <;> simp [hxy] }

/-- Action of `Rack.EnvelGroup.trivialEquivFinsupp X` on a generator. -/
@[simp, grind =]
theorem trivialEquivFinsupp_toEnvelGroup {X : Type*} (x : Shelf.Trivial X) :
    trivialEquivFinsupp X (toEnvelGroup (Shelf.Trivial X) x) =
      Multiplicative.ofAdd (Finsupp.single x.val (1 : ℤ)) :=
  toEnvelGroup.map_toEnvelGroup
    ⟨fun y : Shelf.Trivial X ↦ Multiplicative.ofAdd (Finsupp.single y.val (1 : ℤ)), by simp⟩ x

/-- Explicit inverse formula for `Rack.EnvelGroup.trivialEquivFinsupp` on
`Multiplicative.ofAdd v`. -/
theorem trivialEquivFinsupp_symm_ofAdd {X : Type*} (v : X →₀ ℤ) :
    (trivialEquivFinsupp X).symm (Multiplicative.ofAdd v) =
      v.prod (fun x k ↦ toEnvelGroup (Shelf.Trivial X) (.ofVal x) ^ k) :=
  rfl

/-- Inverse of `Rack.EnvelGroup.trivialEquivFinsupp X` on a single basis element. -/
@[simp, grind =]
theorem trivialEquivFinsupp_symm_single {X : Type*} (x : X) (k : ℤ) :
    (trivialEquivFinsupp X).symm (Multiplicative.ofAdd (Finsupp.single x k)) =
      toEnvelGroup (Shelf.Trivial X) (.ofVal x) ^ k :=
  Finsupp.prod_single_index (zpow_zero _)

end TrivialFinsupp

end EnvelGroup

/-- The canonical map `toEnvelGroup (Shelf.Trivial X)` into the enveloping group of a trivial
quandle is injective. -/
theorem toEnvelGroup_trivial_injective (X : Type*) :
    Function.Injective (toEnvelGroup (Shelf.Trivial X)) := by
  intro x y hxy
  ext
  have hsingle : Finsupp.single x.val (1 : ℤ) = Finsupp.single y.val (1 : ℤ) := by
    simpa using congrArg (fun w ↦ (EnvelGroup.trivialEquivFinsupp X w).toAdd) hxy
  exact Finsupp.single_left_injective one_ne_zero hsingle

end Rack

/-! ### Non-Vacuity and Generator Conjugacy Witnesses -/

namespace Quandle

/-- On the nontrivial connected dihedral quandle `Quandle.Dihedral 3`, all enveloping-group
generators are mutually conjugate. -/
theorem isConj_toEnvelGroup_dihedral_three (x y : Dihedral 3) :
    IsConj (Rack.toEnvelGroup (Dihedral 3) x) (Rack.toEnvelGroup (Dihedral 3) y) :=
  (isConnected_dihedral_of_odd ⟨1, rfl⟩).isConj_toEnvelGroup x y

/-- On the nontrivial disconnected trivial quandle `Shelf.Trivial Bool`, the generators of `false`
and `true` are not conjugate in `EnvelGroup (Shelf.Trivial Bool)`. -/
theorem not_isConj_toEnvelGroup_trivial_bool :
    ¬ IsConj (Rack.toEnvelGroup (Shelf.Trivial Bool) (.ofVal false))
        (Rack.toEnvelGroup (Shelf.Trivial Bool) (.ofVal true)) := by
  rw [isConj_iff_eq]
  intro h
  have hval := congrArg Shelf.Trivial.val (Rack.toEnvelGroup_trivial_injective Bool h)
  exact Bool.false_ne_true hval

/-- Nontrivial positive and negative quandle witnesses for mutual conjugacy of all generators in
`Rack.EnvelGroup`. -/
theorem exists_nontrivial_all_isConj_toEnvelGroup_and_not :
    (∃ (Q : Type) (_ : Quandle Q) (_ : Nontrivial Q),
      ∀ x y : Q, IsConj (Rack.toEnvelGroup Q x) (Rack.toEnvelGroup Q y)) ∧
    (∃ (Q : Type) (_ : Quandle Q) (_ : Nontrivial Q),
      ¬ ∀ x y : Q, IsConj (Rack.toEnvelGroup Q x) (Rack.toEnvelGroup Q y)) :=
  ⟨⟨Dihedral 3, inferInstance, inferInstance, isConj_toEnvelGroup_dihedral_three⟩,
   ⟨Shelf.Trivial Bool, inferInstance, inferInstance, fun h ↦
     not_isConj_toEnvelGroup_trivial_bool (h (.ofVal false) (.ofVal true))⟩⟩

end Quandle

end
