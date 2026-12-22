module


public import TauCeti.RingTheory.GrothendieckRing
public import PaperLib.Algebra.AffineMonoid.Gordan
public import Mathlib.Algebra.Group.Submonoid.Saturation
public import TauCeti.Algebra.Group.Submonoid.GroupCompletion

/-!
# Normal and Seminormal Monoids, Asymptotic Saturation, and Permanence of Normality

This module defines normal and seminormal commutative monoids, asymptotic saturation of submonoids,
and seminormalization inside the Grothendieck group, establishes `MulEquiv`/`AddEquiv` and
`Additive`/`Multiplicative` invariance, and proves intrinsic cancellative, submonoid, product,
face, halfspace, and normalization permanence results for normal monoids.

## Main declarations

- `IsNormalAddMonoid`, `IsNormalMonoid`, `isNormalMonoid_iff`, `isNormalMonoid_iff_powSaturated`:
  normal additive and multiplicative commutative monoids.
- `IsSeminormalAddMonoid`, `IsSeminormalMonoid`, `isSeminormalMonoid_iff`: seminormal additive and
  multiplicative commutative monoids.
- `Submonoid.asymptoticSaturation`, `AddSubmonoid.asymptoticSaturation`,
  `CommMonoid.seminormalization`, `AddCommMonoid.seminormalization`: asymptotic saturation and
  seminormalization inside the Grothendieck group.
- `MulEquiv.isNormalMonoid_iff`, `MulEquiv.isSeminormalMonoid_iff`,
  `isNormalAddMonoid_additive_iff`, `isNormalMonoid_multiplicative_iff`,
  `isSeminormalAddMonoid_additive_iff`, `isSeminormalMonoid_multiplicative_iff`: equivalence and
  additive/multiplicative transport of normality and seminormality.
- `isNormalMonoid_iff_of_isCancelMul`, `AddSubmonoid.isNormalAddMonoid_iff`,
  `CommGroup.isNormalMonoid`, `Nat.isNormalAddMonoid`, `Pi.isNormalMonoid`, `Prod.isNormalMonoid`,
  `Submonoid.MulSaturated.isNormalMonoid`, `AddMonoidHom.isNormalAddMonoid_nonnegSubmonoid`,
  `AddCommMonoid.isNormalAddMonoid_normalization`: intrinsic characterizations and permanence of
  normality.
- `AddSubmonoid.grothendieckAddGroupEquiv`, `AddSubmonoid.grothendieckAddGroupEquiv_mem_mrange_iff`,
  `Algebra.GrothendieckGroup.piEquiv`, `Algebra.GrothendieckGroup.piEquiv_mem_mrange_iff`,
  `Algebra.GrothendieckGroup.prodEquiv`, `Algebra.GrothendieckGroup.prodEquiv_mem_mrange_iff`,
  `AddSubgroup.closure_eq_top_of_mrange_grothendieckOf_le`: Grothendieck-group structure maps for
  submonoids, indexed products, and binary products.
-/

@[expose] public section

open Algebra Function

/-! ### Normal Monoids, Seminormal Monoids, Asymptotic Saturation, and Seminormalization -/

section Definitions

/-- An additive commutative monoid `M` is *normal* if `AddMonoidHom.mrange GrothendieckAddGroup.of`
is saturated under positive natural multiples inside `GrothendieckAddGroup M`. -/
class IsNormalAddMonoid (M : Type*) [AddCommMonoid M] : Prop where
  /-- Membership in the Grothendieck image descends from positive natural multiples. -/
  mem_mrange_of_nsmul_mem : ∀ {x : GrothendieckAddGroup M} {n : ℕ}, 0 < n →
    n • x ∈ AddMonoidHom.mrange GrothendieckAddGroup.of →
      x ∈ AddMonoidHom.mrange GrothendieckAddGroup.of

/-- A commutative monoid `M` is *normal* if `MonoidHom.mrange GrothendieckGroup.of` is saturated
under positive natural powers inside `GrothendieckGroup M`. -/
@[to_additive]
class IsNormalMonoid (M : Type*) [CommMonoid M] : Prop where
  /-- Membership in the Grothendieck image descends from positive natural powers. -/
  mem_mrange_of_pow_mem : ∀ {x : GrothendieckGroup M} {n : ℕ}, 0 < n →
    x ^ n ∈ MonoidHom.mrange GrothendieckGroup.of → x ∈ MonoidHom.mrange GrothendieckGroup.of

/-- Explicit characterization of `IsNormalMonoid M` via positive powers in `GrothendieckGroup M`. -/
@[to_additive /-- Explicit characterization of `IsNormalAddMonoid M` via positive multiples in
`GrothendieckAddGroup M`. -/]
theorem isNormalMonoid_iff (M : Type*) [CommMonoid M] :
    IsNormalMonoid M ↔ ∀ (x : GrothendieckGroup M) (n : ℕ), 0 < n →
      x ^ n ∈ MonoidHom.mrange GrothendieckGroup.of → x ∈ MonoidHom.mrange GrothendieckGroup.of :=
  ⟨fun h _ _ hn hx ↦ h.mem_mrange_of_pow_mem hn hx, fun h ↦ ⟨fun {x n} ↦ h x n⟩⟩

/-- `M` is normal iff `MonoidHom.mrange GrothendieckGroup.of` satisfies `Submonoid.PowSaturated`. -/
@[to_additive /-- `M` is normal iff `AddMonoidHom.mrange GrothendieckAddGroup.of` satisfies
`AddSubmonoid.NSMulSaturated`. -/]
theorem isNormalMonoid_iff_powSaturated (M : Type*) [CommMonoid M] :
    IsNormalMonoid M ↔ (MonoidHom.mrange (GrothendieckGroup.of (M := M))).PowSaturated := by
  rw [isNormalMonoid_iff, Submonoid.powSaturated_iff_npow]
  refine ⟨fun h n x hx ↦ ?_, fun h x n hn hx ↦ (h n x hx).resolve_left hn.ne'⟩
  rcases eq_or_ne n 0 with rfl | hn
  · exact Or.inl rfl
  · exact Or.inr (h x n (Nat.pos_of_ne_zero hn) hx)

/-- An additive commutative monoid `M` is *seminormal* if `2 • x` and `3 • x` lying in
`AddMonoidHom.mrange GrothendieckAddGroup.of` implies `x` lies in that image. -/
class IsSeminormalAddMonoid (M : Type*) [AddCommMonoid M] : Prop where
  /-- Membership in the Grothendieck image descends from `2 • x` and `3 • x`. -/
  mem_mrange_of_two_and_three_nsmul_mem : ∀ {x : GrothendieckAddGroup M},
    2 • x ∈ AddMonoidHom.mrange GrothendieckAddGroup.of →
    3 • x ∈ AddMonoidHom.mrange GrothendieckAddGroup.of →
      x ∈ AddMonoidHom.mrange GrothendieckAddGroup.of

/-- A commutative monoid `M` is *seminormal* if `x ^ 2` and `x ^ 3` lying in
`MonoidHom.mrange GrothendieckGroup.of` implies `x` lies in that image. -/
@[to_additive]
class IsSeminormalMonoid (M : Type*) [CommMonoid M] : Prop where
  /-- Membership in the Grothendieck image descends from `x ^ 2` and `x ^ 3`. -/
  mem_mrange_of_sq_and_cube_mem : ∀ {x : GrothendieckGroup M},
    x ^ 2 ∈ MonoidHom.mrange GrothendieckGroup.of →
    x ^ 3 ∈ MonoidHom.mrange GrothendieckGroup.of → x ∈ MonoidHom.mrange GrothendieckGroup.of

/-- Explicit characterization of `IsSeminormalMonoid M` via squares and cubes. -/
@[to_additive /-- Explicit characterization of `IsSeminormalAddMonoid M` via `2 • x` and `3 • x`.
-/]
theorem isSeminormalMonoid_iff (M : Type*) [CommMonoid M] :
    IsSeminormalMonoid M ↔ ∀ x : GrothendieckGroup M,
      x ^ 2 ∈ MonoidHom.mrange GrothendieckGroup.of →
      x ^ 3 ∈ MonoidHom.mrange GrothendieckGroup.of → x ∈ MonoidHom.mrange GrothendieckGroup.of :=
  ⟨fun h _ ↦ h.mem_mrange_of_sq_and_cube_mem, fun h ↦ ⟨fun {x} ↦ h x⟩⟩

namespace Submonoid
variable {G : Type*} [CommMonoid G]

/-- The asymptotic saturation of `S : Submonoid G`, consisting of elements `x : G` whose
sufficiently large natural powers `x ^ n` (`n ≥ N`) belong to `S`. -/
@[to_additive /-- The asymptotic saturation of `S : AddSubmonoid G`, consisting of elements `x : G`
whose sufficiently large natural multiples `n • x` (`n ≥ N`) belong to `S`. -/]
def asymptoticSaturation (S : Submonoid G) : Submonoid G where
  carrier := {x : G | ∃ N : ℕ, ∀ n ≥ N, x ^ n ∈ S}
  one_mem' := ⟨0, fun n _ ↦ by rw [one_pow]; exact S.one_mem⟩
  mul_mem' := by
    rintro x y ⟨N₁, h₁⟩ ⟨N₂, h₂⟩
    exact ⟨max N₁ N₂, fun n hn ↦ by
      rw [mul_pow]; exact S.mul_mem (h₁ n (le_of_max_le_left hn)) (h₂ n (le_of_max_le_right hn))⟩

/-- Definitional unfolding of `Submonoid.asymptoticSaturation`. -/
@[to_additive /-- Definitional unfolding of `AddSubmonoid.asymptoticSaturation`. -/]
lemma asymptoticSaturation_def (S : Submonoid G) : S.asymptoticSaturation =
      { carrier := {x : G | ∃ N : ℕ, ∀ n ≥ N, x ^ n ∈ S}
        one_mem' := ⟨0, fun n _ ↦ by rw [one_pow]; exact S.one_mem⟩
        mul_mem' := by
          rintro x y ⟨N₁, h₁⟩ ⟨N₂, h₂⟩
          exact ⟨max N₁ N₂, fun n hn ↦ by
            rw [mul_pow]
            exact S.mul_mem (h₁ n (le_of_max_le_left hn)) (h₂ n (le_of_max_le_right hn))⟩ } := rfl

/-- An element `x` belongs to `S.asymptoticSaturation` if and only if all sufficiently large
natural powers `x ^ n` belong to `S`. -/
@[to_additive (attr := grind =) /-- An element `x` belongs to `S.asymptoticSaturation` if and
only if all sufficiently large natural multiples `n • x` belong to `S`. -/]
theorem mem_asymptoticSaturation_iff {S : Submonoid G} {x : G} :
    x ∈ S.asymptoticSaturation ↔ ∃ N : ℕ, ∀ n ≥ N, x ^ n ∈ S := Iff.rfl

/-- Every submonoid is contained in its asymptotic saturation. -/
@[to_additive (attr := simp) /-- Every additive submonoid is contained in its asymptotic
saturation. -/]
theorem le_asymptoticSaturation (S : Submonoid G) : S ≤ S.asymptoticSaturation :=
  fun _ hx ↦ ⟨1, fun _ _ ↦ pow_mem hx _⟩

/-- Asymptotic saturation is monotone with respect to submonoid inclusion. -/
@[to_additive (attr := gcongr) /-- Asymptotic saturation is monotone with respect to additive
submonoid inclusion. -/]
theorem asymptoticSaturation_mono {S T : Submonoid G} (h : S ≤ T) :
    S.asymptoticSaturation ≤ T.asymptoticSaturation :=
  fun _ ⟨N, hN⟩ ↦ ⟨N, fun n hn ↦ h (hN n hn)⟩

/-- The asymptotic saturation of a submonoid is contained in its positive-power saturation. -/
@[to_additive /-- The asymptotic saturation of an additive submonoid is contained in its
positive-multiple saturation `S.nsmulSaturation`. -/]
theorem asymptoticSaturation_le_powSaturation (S : Submonoid G) :
    S.asymptoticSaturation ≤ S.powSaturation := fun _ ⟨N, hN⟩ ↦
  Submonoid.mem_powSaturation.mpr ⟨max N 1, by omega, hN (max N 1) (le_max_left N 1)⟩

end Submonoid

namespace CommMonoid

/-- The seminormalization of a commutative monoid `M` inside `GrothendieckGroup M`. -/
@[to_additive /-- The seminormalization of an additive commutative monoid `M` inside
`GrothendieckAddGroup M`. -/]
def seminormalization (M : Type*) [CommMonoid M] : Submonoid (GrothendieckGroup M) :=
  (MonoidHom.mrange GrothendieckGroup.of).asymptoticSaturation

/-- Definitional unfolding of `CommMonoid.seminormalization`. -/
@[to_additive /-- Definitional unfolding of `AddCommMonoid.seminormalization`. -/]
lemma seminormalization_def (M : Type*) [CommMonoid M] :
    seminormalization M = (MonoidHom.mrange GrothendieckGroup.of).asymptoticSaturation := rfl

/-- An element `x : GrothendieckGroup M` belongs to `CommMonoid.seminormalization M` if and
only if all sufficiently large natural powers `x ^ n` lie in
`MonoidHom.mrange GrothendieckGroup.of`. -/
@[to_additive (attr := grind =) /-- An element `x : GrothendieckAddGroup M` belongs to
`AddCommMonoid.seminormalization M` if and only if all sufficiently large natural multiples
`n • x` lie in `AddMonoidHom.mrange GrothendieckAddGroup.of`. -/]
theorem mem_seminormalization_iff {M : Type*} [CommMonoid M] {x : GrothendieckGroup M} :
    x ∈ seminormalization M ↔
      ∃ N : ℕ, ∀ n ≥ N, x ^ n ∈ MonoidHom.mrange GrothendieckGroup.of := Iff.rfl

end CommMonoid

@[to_additive grothendieck_addLift_of]
private lemma grothendieck_lift_of {M G : Type*} [CommMonoid M] [CommGroup G]
    (f : M →* G) (m : M) : GrothendieckGroup.lift f (GrothendieckGroup.of m) = f m :=
  DFunLike.congr_fun ((GrothendieckGroup.lift_symm_apply _).symm.trans
    (GrothendieckGroup.lift.symm_apply_apply f)) m

@[to_additive grothendieck_addHom_ext]
private lemma grothendieck_hom_ext {M G : Type*} [CommMonoid M] [CommGroup G]
    {f g : GrothendieckGroup M →* G}
    (h : ∀ m : M, f (GrothendieckGroup.of m) = g (GrothendieckGroup.of m)) : f = g :=
  GrothendieckGroup.lift.symm.injective (MonoidHom.ext h)

@[to_additive]
private lemma grothendieck_exists_eq_of_div_of {M : Type*} [CommMonoid M]
    (x : GrothendieckGroup M) : ∃ a b : M, x = GrothendieckGroup.of a / GrothendieckGroup.of b := by
  induction x using Localization.induction_on with
  | H p =>
    refine ⟨p.1, p.2.val, ?_⟩
    change Localization.mk p.1 p.2 = Localization.mk p.1 1 / Localization.mk p.2.val 1
    rw [GrothendieckGroup.mk_div_mk]; simp

@[to_additive grothendieck_addOf_eq_iff]
private lemma grothendieck_of_eq_iff {M : Type*} [CommMonoid M] {a b : M} :
    GrothendieckGroup.of a = GrothendieckGroup.of b ↔ ∃ c : M, c * a = c * b :=
  ((Localization.monoidOf (⊤ : Submonoid M)).eq_iff_exists).trans
    ⟨fun ⟨c, hc⟩ ↦ ⟨c.val, hc⟩, fun ⟨c, hc⟩ ↦ ⟨⟨c, trivial⟩, hc⟩⟩

@[to_additive grothendieckAddCongr]
private noncomputable def grothendieckCongr {M N : Type*} [CommMonoid M] [CommMonoid N]
    (e : M ≃* N) : GrothendieckGroup M ≃* GrothendieckGroup N :=
  MonoidHom.toMulEquiv
    (GrothendieckGroup.lift (GrothendieckGroup.of.comp e.toMonoidHom))
    (GrothendieckGroup.lift (GrothendieckGroup.of.comp e.symm.toMonoidHom))
    (grothendieck_hom_ext fun m ↦ by
      rw [MonoidHom.comp_apply, grothendieck_lift_of, MonoidHom.comp_apply,
        MulEquiv.coe_toMonoidHom, grothendieck_lift_of, MonoidHom.comp_apply,
        MulEquiv.coe_toMonoidHom, e.symm_apply_apply, MonoidHom.id_apply])
    (grothendieck_hom_ext fun n ↦ by
      rw [MonoidHom.comp_apply, grothendieck_lift_of, MonoidHom.comp_apply,
        MulEquiv.coe_toMonoidHom, grothendieck_lift_of, MonoidHom.comp_apply,
        MulEquiv.coe_toMonoidHom, e.apply_symm_apply, MonoidHom.id_apply])

@[to_additive grothendieckAddCongr_mem_mrange_iff]
private lemma grothendieckCongr_mem_mrange_iff {M N : Type*} [CommMonoid M] [CommMonoid N]
    (e : M ≃* N) {x : GrothendieckGroup M} :
    grothendieckCongr e x ∈ MonoidHom.mrange GrothendieckGroup.of ↔
      x ∈ MonoidHom.mrange GrothendieckGroup.of := by
  constructor
  · rintro ⟨n, hn⟩; refine ⟨e.symm n, (grothendieckCongr e).injective ?_⟩; rw [← hn]
    change GrothendieckGroup.lift (GrothendieckGroup.of.comp e.toMonoidHom)
      (GrothendieckGroup.of (e.symm n)) = GrothendieckGroup.of n
    rw [grothendieck_lift_of, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, e.apply_symm_apply]
  · rintro ⟨m, rfl⟩; refine ⟨e m, ?_⟩
    change GrothendieckGroup.of (e m) =
      GrothendieckGroup.lift (GrothendieckGroup.of.comp e.toMonoidHom) (GrothendieckGroup.of m)
    rw [grothendieck_lift_of, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]

/-- Multiplicative monoid equivalences preserve normality. -/
@[to_additive /-- Additive monoid equivalences preserve normality. -/]
theorem MulEquiv.isNormalMonoid_iff {M N : Type*} [CommMonoid M] [CommMonoid N] (e : M ≃* N) :
    IsNormalMonoid M ↔ IsNormalMonoid N := by
  rw [_root_.isNormalMonoid_iff M, _root_.isNormalMonoid_iff N]
  refine ⟨fun h y n hn hy ↦ ?_, fun h x n hn hx ↦ ?_⟩
  · rw [← grothendieckCongr_mem_mrange_iff e.symm] at hy ⊢; rw [map_pow] at hy; exact h _ n hn hy
  · rw [← grothendieckCongr_mem_mrange_iff e] at hx ⊢; rw [map_pow] at hx; exact h _ n hn hx

/-- Multiplicative monoid equivalences preserve seminormality. -/
@[to_additive /-- Additive monoid equivalences preserve seminormality. -/]
theorem MulEquiv.isSeminormalMonoid_iff {M N : Type*} [CommMonoid M] [CommMonoid N] (e : M ≃* N) :
    IsSeminormalMonoid M ↔ IsSeminormalMonoid N := by
  rw [_root_.isSeminormalMonoid_iff M, _root_.isSeminormalMonoid_iff N]
  refine ⟨fun h y h2 h3 ↦ ?_, fun h x h2 h3 ↦ ?_⟩
  · rw [← grothendieckCongr_mem_mrange_iff e.symm] at h2 h3 ⊢
    rw [map_pow] at h2 h3; exact h _ h2 h3
  · rw [← grothendieckCongr_mem_mrange_iff e] at h2 h3 ⊢
    rw [map_pow] at h2 h3; exact h _ h2 h3

private noncomputable def grothendieckAdditiveHom (M : Type*) [CommMonoid M] :
    GrothendieckAddGroup (Additive M) →+ Additive (GrothendieckGroup M) :=
  GrothendieckAddGroup.lift
    { toFun := fun m ↦ Additive.ofMul (GrothendieckGroup.of (Additive.toMul m))
      map_zero' := by simp
      map_add' := fun a b ↦ by simp [← ofMul_mul] }

private noncomputable def grothendieckAdditiveEquiv (M : Type*) [CommMonoid M] :
    GrothendieckAddGroup (Additive M) ≃+ Additive (GrothendieckGroup M) :=
  AddEquiv.ofBijective (grothendieckAdditiveHom M) ⟨by
    rw [injective_iff_map_eq_zero]; intro x hx
    obtain ⟨a, b, rfl⟩ := GrothendieckAddGroup.exists_eq_of_sub_of x
    dsimp only [grothendieckAdditiveHom] at hx
    rw [map_sub, grothendieck_addLift_of, grothendieck_addLift_of, sub_eq_zero] at hx
    obtain ⟨c, hc⟩ := grothendieck_of_eq_iff.mp (Additive.ofMul.injective hx)
    have hab : Additive.ofMul c + a = Additive.ofMul c + b :=
      Additive.toMul.injective (by simpa only [toMul_add, toMul_ofMul] using hc)
    rw [grothendieck_addOf_eq_iff.mpr ⟨Additive.ofMul c, hab⟩, sub_self], fun y ↦ by
    obtain ⟨a, b, hab⟩ := grothendieck_exists_eq_of_div_of (Additive.toMul y)
    refine ⟨GrothendieckAddGroup.of (Additive.ofMul a) -
      GrothendieckAddGroup.of (Additive.ofMul b), ?_⟩
    dsimp only [grothendieckAdditiveHom]
    rw [map_sub, grothendieck_addLift_of, grothendieck_addLift_of]
    change Additive.ofMul (GrothendieckGroup.of a / GrothendieckGroup.of b) = y
    rw [← hab, ofMul_toMul]⟩

private lemma grothendieckAdditiveEquiv_mem_mrange_iff {M : Type*} [CommMonoid M]
    {x : GrothendieckAddGroup (Additive M)} :
    x ∈ AddMonoidHom.mrange GrothendieckAddGroup.of ↔
      Additive.toMul (grothendieckAdditiveEquiv M x) ∈ MonoidHom.mrange GrothendieckGroup.of := by
  constructor
  · rintro ⟨m, rfl⟩; refine ⟨Additive.toMul m, ?_⟩
    change GrothendieckGroup.of (Additive.toMul m) =
      Additive.toMul (grothendieckAdditiveHom M (GrothendieckAddGroup.of m))
    dsimp only [grothendieckAdditiveHom]; rw [grothendieck_addLift_of]; rfl
  · rintro ⟨m, hm⟩
    refine ⟨Additive.ofMul m, (grothendieckAdditiveEquiv M).injective (Additive.toMul.injective ?_)⟩
    rw [← hm]; change Additive.toMul (grothendieckAdditiveHom M
      (GrothendieckAddGroup.of (Additive.ofMul m))) = GrothendieckGroup.of m
    dsimp only [grothendieckAdditiveHom]; rw [grothendieck_addLift_of]; rfl

private def addEquivAdditiveMultiplicative (M : Type*) [AddCommMonoid M] :
    Additive (Multiplicative M) ≃+ M :=
  AddEquiv.mk' (Equiv.mk (fun x ↦ Multiplicative.toAdd (Additive.toMul x))
    (fun x ↦ Additive.ofMul (Multiplicative.ofAdd x)) (fun _ ↦ rfl) (fun _ ↦ rfl)) (fun _ _ ↦ rfl)

/-- Passage to `Additive` preserves normality of commutative monoids. -/
theorem isNormalAddMonoid_additive_iff {M : Type*} [CommMonoid M] :
    IsNormalAddMonoid (Additive M) ↔ IsNormalMonoid M := by
  rw [isNormalAddMonoid_iff, isNormalMonoid_iff]
  refine ⟨fun h y n hn hy ↦ ?_, fun h x n hn hx ↦ ?_⟩
  · let x := (grothendieckAdditiveEquiv M).symm (Additive.ofMul y)
    have hx : x ∈ AddMonoidHom.mrange GrothendieckAddGroup.of := h x n hn <| by
      rw [grothendieckAdditiveEquiv_mem_mrange_iff, map_nsmul]; simpa [x, toMul_nsmul] using hy
    simpa [x] using (grothendieckAdditiveEquiv_mem_mrange_iff (x := x)).mp hx
  · rw [grothendieckAdditiveEquiv_mem_mrange_iff] at hx ⊢
    rw [map_nsmul, toMul_nsmul] at hx; exact h _ n hn hx

/-- Passage to `Multiplicative` preserves normality of additive commutative monoids. -/
theorem isNormalMonoid_multiplicative_iff {M : Type*} [AddCommMonoid M] :
    IsNormalMonoid (Multiplicative M) ↔ IsNormalAddMonoid M :=
  (isNormalAddMonoid_additive_iff (M := Multiplicative M)).symm.trans
    (addEquivAdditiveMultiplicative M).isNormalAddMonoid_iff

/-- Passage to `Additive` preserves seminormality of commutative monoids. -/
theorem isSeminormalAddMonoid_additive_iff {M : Type*} [CommMonoid M] :
    IsSeminormalAddMonoid (Additive M) ↔ IsSeminormalMonoid M := by
  rw [isSeminormalAddMonoid_iff, isSeminormalMonoid_iff]
  refine ⟨fun h y h2 h3 ↦ ?_, fun h x h2 h3 ↦ ?_⟩
  · let x := (grothendieckAdditiveEquiv M).symm (Additive.ofMul y)
    have hx : x ∈ AddMonoidHom.mrange GrothendieckAddGroup.of := h x
      (by rw [grothendieckAdditiveEquiv_mem_mrange_iff, map_nsmul]; simpa [x, toMul_nsmul] using h2)
      (by rw [grothendieckAdditiveEquiv_mem_mrange_iff, map_nsmul]; simpa [x, toMul_nsmul] using h3)
    simpa [x] using (grothendieckAdditiveEquiv_mem_mrange_iff (x := x)).mp hx
  · rw [grothendieckAdditiveEquiv_mem_mrange_iff] at h2 h3 ⊢
    rw [map_nsmul, toMul_nsmul] at h2 h3; exact h _ h2 h3

/-- Passage to `Multiplicative` preserves seminormality of additive commutative monoids. -/
theorem isSeminormalMonoid_multiplicative_iff {M : Type*} [AddCommMonoid M] :
    IsSeminormalMonoid (Multiplicative M) ↔ IsSeminormalAddMonoid M :=
  (isSeminormalAddMonoid_additive_iff (M := Multiplicative M)).symm.trans
    (addEquivAdditiveMultiplicative M).isSeminormalAddMonoid_iff

end Definitions

/-! ### Intrinsic Characterizations and Permanence of Normal Monoids -/

section NormalPermanence

/-- Intrinsic divisibility characterization of normality on cancellative commutative monoids. -/
@[to_additive /-- Intrinsic divisibility characterization of normality on cancellative additive
commutative monoids. -/]
theorem isNormalMonoid_iff_of_isCancelMul {M : Type*} [CommMonoid M] [IsCancelMul M] :
    IsNormalMonoid M ↔
      ∀ (a b : M) (n : ℕ), 0 < n → (∃ c : M, a ^ n = b ^ n * c) → ∃ d : M, a = b * d := by
  rw [isNormalMonoid_iff]
  constructor
  · rintro h a b n hn ⟨c, hc⟩
    obtain ⟨d, hd⟩ := h (GrothendieckGroup.of a / GrothendieckGroup.of b) n hn
      ⟨c, by rw [div_pow, ← map_pow, ← map_pow, hc, map_mul, mul_div_cancel_left]⟩
    exact ⟨d, GrothendieckGroup.of_injective (by rw [map_mul, hd, mul_div_cancel])⟩
  · intro h x n hn ⟨c, hc⟩
    obtain ⟨a, b, rfl⟩ := grothendieck_exists_eq_of_div_of x
    have hab : a ^ n = b ^ n * c := GrothendieckGroup.of_injective <| by
      rw [map_pow, map_mul, map_pow, hc, div_pow, mul_comm, div_mul_cancel]
    obtain ⟨d, rfl⟩ := h a b n hn ⟨c, hab⟩
    exact ⟨d, by rw [map_mul, mul_div_cancel_left]⟩

/-- Canonical isomorphism between `GrothendieckAddGroup S` and the subgroup `AddSubgroup.closure S`
generated by an additive submonoid `S` of an abelian group `G`. -/
noncomputable def AddSubmonoid.grothendieckAddGroupEquiv {G : Type*} [AddCommGroup G]
    (S : AddSubmonoid G) : GrothendieckAddGroup S ≃+ AddSubgroup.closure (S : Set G) :=
  AddEquiv.ofBijective (GrothendieckAddGroup.lift S.toGroupClosure) ⟨by
    rw [injective_iff_map_eq_zero]; intro x hx
    obtain ⟨a, b, rfl⟩ := GrothendieckAddGroup.exists_eq_of_sub_of x
    rw [map_sub, grothendieck_addLift_of, grothendieck_addLift_of, sub_eq_zero] at hx
    rw [S.toGroupClosure_injective hx, sub_self], fun g ↦ by
    obtain ⟨a, b, hab⟩ := S.mem_groupClosure_iff.mp g.property
    refine ⟨GrothendieckAddGroup.of a - GrothendieckAddGroup.of b, Subtype.ext ?_⟩
    rw [map_sub, grothendieck_addLift_of, grothendieck_addLift_of]; simp [hab]⟩

/-- Evaluation of `AddSubmonoid.grothendieckAddGroupEquiv` on `GrothendieckAddGroup.of s`. -/
theorem AddSubmonoid.grothendieckAddGroupEquiv_of {G : Type*} [AddCommGroup G]
    (S : AddSubmonoid G) (s : S) :
    S.grothendieckAddGroupEquiv (GrothendieckAddGroup.of s) = S.toGroupClosure s := by
  change GrothendieckAddGroup.lift S.toGroupClosure (GrothendieckAddGroup.of s) = S.toGroupClosure s
  rw [grothendieck_addLift_of]

/-- An element of `GrothendieckAddGroup S` lies in the image of `S` if and only if its realization
in the ambient group `G` belongs to `S`. -/
theorem AddSubmonoid.grothendieckAddGroupEquiv_mem_mrange_iff {G : Type*} [AddCommGroup G]
    (S : AddSubmonoid G) {x : GrothendieckAddGroup S} :
    x ∈ AddMonoidHom.mrange GrothendieckAddGroup.of ↔
      ((S.grothendieckAddGroupEquiv x : AddSubgroup.closure (S : Set G)) : G) ∈ S := by
  constructor
  · rintro ⟨s, rfl⟩
    rw [grothendieckAddGroupEquiv_of, S.coe_toGroupClosure]; exact s.property
  · intro hx; refine ⟨⟨_, hx⟩, S.grothendieckAddGroupEquiv.injective (Subtype.ext ?_)⟩
    rw [grothendieckAddGroupEquiv_of, S.coe_toGroupClosure]

/-- An additive submonoid `S` of an abelian group `G` is normal if and only if
`S.nsmulSaturation ⊓ (AddSubgroup.closure (S : Set G)).toAddSubmonoid = S`. -/
theorem AddSubmonoid.isNormalAddMonoid_iff {G : Type*} [AddCommGroup G] (S : AddSubmonoid G) :
    IsNormalAddMonoid S ↔
      S.nsmulSaturation ⊓ (AddSubgroup.closure (S : Set G)).toAddSubmonoid = S := by
  rw [_root_.isNormalAddMonoid_iff]
  constructor
  · intro h; refine le_antisymm ?_ (le_inf AddSubmonoid.le_nsmulSaturation fun x hx ↦
      AddSubgroup.subset_closure hx)
    rintro g ⟨hg_sat, hg_cl⟩; obtain ⟨n, hn, hng⟩ := AddSubmonoid.mem_nsmulSaturation.mp hg_sat
    let x := S.grothendieckAddGroupEquiv.symm ⟨g, hg_cl⟩
    have hx : x ∈ AddMonoidHom.mrange GrothendieckAddGroup.of := h x n hn <| by
      rw [S.grothendieckAddGroupEquiv_mem_mrange_iff, map_nsmul]; simpa [x] using hng
    simpa [x] using S.grothendieckAddGroupEquiv_mem_mrange_iff.mp hx
  · intro h x n hn hnx; rw [S.grothendieckAddGroupEquiv_mem_mrange_iff] at hnx ⊢
    rw [map_nsmul] at hnx
    have hmem : ((S.grothendieckAddGroupEquiv x : AddSubgroup.closure (S : Set G)) : G) ∈
        S.nsmulSaturation ⊓ (AddSubgroup.closure (S : Set G)).toAddSubmonoid :=
      ⟨AddSubmonoid.mem_nsmulSaturation.mpr ⟨n, hn, hnx⟩, (S.grothendieckAddGroupEquiv x).property⟩
    rwa [h] at hmem

namespace CommGroup

/-- Every commutative group is a normal commutative monoid. -/
@[to_additive /-- Every additive commutative group is a normal additive commutative monoid. -/]
instance instIsNormalMonoid {G : Type*} [CommGroup G] : IsNormalMonoid G where
  mem_mrange_of_pow_mem {x _} _ _ := by
    obtain ⟨a, b, rfl⟩ := grothendieck_exists_eq_of_div_of x; exact ⟨a / b, by rw [map_div]⟩

end CommGroup

/-- Every commutative group is a normal monoid. -/
@[to_additive /-- Every additive commutative group is a normal additive monoid. -/]
theorem CommGroup.isNormalMonoid (G : Type*) [CommGroup G] : IsNormalMonoid G := inferInstance

namespace Nat

/-- The natural numbers `(ℕ, +, 0)` form a normal additive monoid. -/
instance instIsNormalAddMonoid : IsNormalAddMonoid ℕ := by
  rw [isNormalAddMonoid_iff_of_isCancelAdd]; intro a b n hn ⟨c, hc⟩
  have hle : b ≤ a :=
    le_of_mul_le_mul_left (show n * b ≤ n * a by change n • b ≤ n • a; omega) hn
  exact ⟨a - b, (add_sub_of_le hle).symm⟩

end Nat

/-- The natural numbers `ℕ` form a normal additive monoid. -/
theorem Nat.isNormalAddMonoid : IsNormalAddMonoid ℕ := inferInstance

/-- Canonical isomorphism between `GrothendieckGroup (∀ i, M i)` and
`∀ i, GrothendieckGroup (M i)`. -/
@[to_additive existing]
noncomputable def Algebra.GrothendieckGroup.piEquiv {ι : Type*} {M : ι → Type*}
    [∀ i, CommMonoid (M i)] : GrothendieckGroup (∀ i, M i) ≃* ∀ i, GrothendieckGroup (M i) :=
  let φ : GrothendieckGroup (∀ i, M i) →* ∀ i, GrothendieckGroup (M i) :=
    MonoidHom.pi fun i ↦ GrothendieckGroup.lift (GrothendieckGroup.of.comp (Pi.evalMonoidHom M i))
  MulEquiv.ofBijective φ ⟨by
    rw [injective_iff_map_eq_one]; intro x hx
    obtain ⟨a, b, rfl⟩ := grothendieck_exists_eq_of_div_of x
    have hcoord : ∀ i, ∃ c : M i, c * a i = c * b i := fun i ↦ by
      have hi := congr_fun hx i; dsimp only [φ] at hi
      rw [map_div, Pi.div_apply, Pi.one_apply, MonoidHom.pi_apply, MonoidHom.pi_apply,
        grothendieck_lift_of, grothendieck_lift_of, MonoidHom.comp_apply, MonoidHom.comp_apply,
        Pi.evalMonoidHom_apply, Pi.evalMonoidHom_apply, div_eq_one] at hi
      exact grothendieck_of_eq_iff.mp hi
    choose c hc using hcoord
    rw [grothendieck_of_eq_iff.mpr ⟨c, funext hc⟩, div_self'], fun g ↦ by
    choose a b hab using fun i ↦ grothendieck_exists_eq_of_div_of (g i)
    refine ⟨GrothendieckGroup.of a / GrothendieckGroup.of b, funext fun i ↦ ?_⟩
    dsimp only [φ]
    rw [map_div, Pi.div_apply, MonoidHom.pi_apply, MonoidHom.pi_apply, grothendieck_lift_of,
      grothendieck_lift_of, MonoidHom.comp_apply, MonoidHom.comp_apply, Pi.evalMonoidHom_apply,
      Pi.evalMonoidHom_apply, ← hab i]⟩

/-- Evaluation of `Algebra.GrothendieckGroup.piEquiv` on `GrothendieckGroup.of m`. -/
@[to_additive existing]
theorem Algebra.GrothendieckGroup.piEquiv_of {ι : Type*} {M : ι → Type*}
    [∀ i, CommMonoid (M i)] (m : ∀ i, M i) :
    Algebra.GrothendieckGroup.piEquiv (GrothendieckGroup.of m) =
      fun i ↦ GrothendieckGroup.of (m i) := by
  funext i
  change (MonoidHom.pi fun j ↦
    GrothendieckGroup.lift (GrothendieckGroup.of.comp (Pi.evalMonoidHom M j)))
      (GrothendieckGroup.of m) i = GrothendieckGroup.of (m i)
  rw [MonoidHom.pi_apply, grothendieck_lift_of, MonoidHom.comp_apply, Pi.evalMonoidHom_apply]

/-- An element of `GrothendieckGroup (∀ i, M i)` lies in the image of `∀ i, M i` if and only if
each coordinate under `Algebra.GrothendieckGroup.piEquiv` lies in the image of `M i`. -/
@[to_additive /-- An element of `GrothendieckAddGroup (∀ i, M i)` lies in the image of `∀ i, M i`
if and only if each coordinate under `Algebra.GrothendieckAddGroup.piEquiv` lies in the image of
`M i`. -/]
theorem Algebra.GrothendieckGroup.piEquiv_mem_mrange_iff {ι : Type*} {M : ι → Type*}
    [∀ i, CommMonoid (M i)] {x : GrothendieckGroup (∀ i, M i)} :
    x ∈ MonoidHom.mrange GrothendieckGroup.of ↔
      ∀ i, Algebra.GrothendieckGroup.piEquiv x i ∈ MonoidHom.mrange GrothendieckGroup.of := by
  constructor
  · rintro ⟨m, rfl⟩ i; exact ⟨m i, (congr_fun (piEquiv_of m) i).symm⟩
  · intro h; choose m hm using h
    refine ⟨m, piEquiv.injective (funext fun i ↦ ?_)⟩
    rw [congr_fun (piEquiv_of m) i, hm i]

namespace Pi

/-- Arbitrary indexed products of normal commutative monoids are normal. -/
@[to_additive /-- Arbitrary indexed products of normal additive commutative monoids are normal. -/]
instance instIsNormalMonoid {ι : Type*} {M : ι → Type*} [∀ i, CommMonoid (M i)]
    [∀ i, IsNormalMonoid (M i)] : IsNormalMonoid (∀ i, M i) where
  mem_mrange_of_pow_mem {x n} hn hx := by
    rw [Algebra.GrothendieckGroup.piEquiv_mem_mrange_iff] at hx ⊢
    intro i; have hi := hx i; rw [map_pow, Pi.pow_apply] at hi
    exact IsNormalMonoid.mem_mrange_of_pow_mem hn hi

end Pi

/-- Arbitrary indexed products of normal monoids are normal. -/
@[to_additive /-- Arbitrary indexed products of normal additive monoids are normal. -/]
theorem Pi.isNormalMonoid {ι : Type*} {M : ι → Type*} [∀ i, CommMonoid (M i)]
    [∀ i, IsNormalMonoid (M i)] : IsNormalMonoid (∀ i, M i) := inferInstance

/-- Canonical isomorphism between `GrothendieckGroup (M × N)` and
`GrothendieckGroup M × GrothendieckGroup N` across arbitrary universes. -/
@[to_additive existing prodEquiv]
noncomputable def Algebra.GrothendieckGroup.prodEquiv.{u, v} {M : Type u} {N : Type v}
    [CommMonoid M] [CommMonoid N] :
    GrothendieckGroup (M × N) ≃* GrothendieckGroup M × GrothendieckGroup N :=
  MonoidHom.toMulEquiv
    ((GrothendieckGroup.lift (GrothendieckGroup.of.comp (MonoidHom.fst M N))).prod
      (GrothendieckGroup.lift (GrothendieckGroup.of.comp (MonoidHom.snd M N))))
    ((GrothendieckGroup.lift (GrothendieckGroup.of.comp (MonoidHom.inl M N))).coprod
      (GrothendieckGroup.lift (GrothendieckGroup.of.comp (MonoidHom.inr M N))))
    (by
      apply grothendieck_hom_ext
      intro p
      rw [MonoidHom.comp_apply, MonoidHom.prod_apply, MonoidHom.coprod_apply, grothendieck_lift_of,
        grothendieck_lift_of, MonoidHom.comp_apply, MonoidHom.comp_apply, MonoidHom.coe_fst,
        MonoidHom.coe_snd, grothendieck_lift_of, grothendieck_lift_of, MonoidHom.comp_apply,
        MonoidHom.comp_apply, MonoidHom.inl_apply, MonoidHom.inr_apply, ← map_mul, Prod.mk_mul_mk,
        mul_one, one_mul, MonoidHom.id_apply])
    (by
      rw [MonoidHom.comp_coprod]
      have hinl : (((GrothendieckGroup.lift (GrothendieckGroup.of.comp (MonoidHom.fst M N))).prod
          (GrothendieckGroup.lift (GrothendieckGroup.of.comp (MonoidHom.snd M N)))).comp
          (GrothendieckGroup.lift (GrothendieckGroup.of.comp (MonoidHom.inl M N)))) =
          MonoidHom.inl (GrothendieckGroup M) (GrothendieckGroup N) := by
        apply grothendieck_hom_ext
        intro m
        rw [MonoidHom.comp_apply, grothendieck_lift_of, MonoidHom.comp_apply, MonoidHom.inl_apply,
          MonoidHom.prod_apply, grothendieck_lift_of, grothendieck_lift_of, MonoidHom.comp_apply,
          MonoidHom.comp_apply, MonoidHom.coe_fst, MonoidHom.coe_snd, map_one, MonoidHom.inl_apply]
      have hinr : (((GrothendieckGroup.lift (GrothendieckGroup.of.comp (MonoidHom.fst M N))).prod
          (GrothendieckGroup.lift (GrothendieckGroup.of.comp (MonoidHom.snd M N)))).comp
          (GrothendieckGroup.lift (GrothendieckGroup.of.comp (MonoidHom.inr M N)))) =
          MonoidHom.inr (GrothendieckGroup M) (GrothendieckGroup N) := by
        apply grothendieck_hom_ext
        intro n
        rw [MonoidHom.comp_apply, grothendieck_lift_of, MonoidHom.comp_apply, MonoidHom.inr_apply,
          MonoidHom.prod_apply, grothendieck_lift_of, grothendieck_lift_of, MonoidHom.comp_apply,
          MonoidHom.comp_apply, MonoidHom.coe_fst, MonoidHom.coe_snd, map_one, MonoidHom.inr_apply]
      rw [hinl, hinr, MonoidHom.coprod_inl_inr])

/-- Evaluation of `Algebra.GrothendieckGroup.prodEquiv` on `GrothendieckGroup.of (m, n)`. -/
@[to_additive existing prodEquiv_of]
theorem Algebra.GrothendieckGroup.prodEquiv_of.{u, v} {M : Type u} {N : Type v}
    [CommMonoid M] [CommMonoid N] (m : M) (n : N) :
    Algebra.GrothendieckGroup.prodEquiv (GrothendieckGroup.of (m, n)) =
      (GrothendieckGroup.of m, GrothendieckGroup.of n) := by
  change ((GrothendieckGroup.lift (GrothendieckGroup.of.comp (MonoidHom.fst M N))).prod
    (GrothendieckGroup.lift (GrothendieckGroup.of.comp (MonoidHom.snd M N))))
      (GrothendieckGroup.of (m, n)) = (GrothendieckGroup.of m, GrothendieckGroup.of n)
  rw [MonoidHom.prod_apply, grothendieck_lift_of, grothendieck_lift_of, MonoidHom.comp_apply,
    MonoidHom.comp_apply, MonoidHom.coe_fst, MonoidHom.coe_snd]

/-- An element of `GrothendieckGroup (M × N)` lies in the image of `M × N` if and only if both
components under `Algebra.GrothendieckGroup.prodEquiv` lie in the respective Grothendieck images.
-/
@[to_additive prodEquiv_mem_mrange_iff
/-- An element of `GrothendieckAddGroup (M × N)` lies in the image of `M × N` if and
only if both components under `Algebra.GrothendieckAddGroup.prodEquiv` lie in the respective
Grothendieck images. -/]
theorem Algebra.GrothendieckGroup.prodEquiv_mem_mrange_iff.{u, v} {M : Type u} {N : Type v}
    [CommMonoid M] [CommMonoid N] {x : GrothendieckGroup (M × N)} :
    x ∈ MonoidHom.mrange GrothendieckGroup.of ↔
      (Algebra.GrothendieckGroup.prodEquiv x).1 ∈ MonoidHom.mrange GrothendieckGroup.of ∧
        (Algebra.GrothendieckGroup.prodEquiv x).2 ∈ MonoidHom.mrange GrothendieckGroup.of := by
  constructor
  · rintro ⟨⟨m, n⟩, rfl⟩
    rw [prodEquiv_of]
    exact ⟨⟨m, rfl⟩, ⟨n, rfl⟩⟩
  · rintro ⟨⟨m, hm⟩, ⟨n, hn⟩⟩
    refine ⟨(m, n), prodEquiv.injective ?_⟩
    rw [prodEquiv_of]
    exact Prod.ext hm hn

namespace Prod

/-- Binary products of normal commutative monoids are normal. -/
@[to_additive /-- Binary products of normal additive commutative monoids are normal. -/]
instance instIsNormalMonoid.{u, v} {M : Type u} {N : Type v} [CommMonoid M] [CommMonoid N]
    [IsNormalMonoid M] [IsNormalMonoid N] : IsNormalMonoid (M × N) where
  mem_mrange_of_pow_mem {x n} hn hx := by
    rw [Algebra.GrothendieckGroup.prodEquiv_mem_mrange_iff] at hx ⊢
    rw [map_pow, pow_fst, pow_snd] at hx
    exact ⟨IsNormalMonoid.mem_mrange_of_pow_mem hn hx.1,
      IsNormalMonoid.mem_mrange_of_pow_mem hn hx.2⟩

end Prod

/-- Binary products of normal monoids are normal. -/
@[to_additive /-- Binary products of normal additive monoids are normal. -/]
theorem Prod.isNormalMonoid {M N : Type*} [CommMonoid M] [CommMonoid N]
    [IsNormalMonoid M] [IsNormalMonoid N] : IsNormalMonoid (M × N) := inferInstance

/-- Multiplicatively saturated submonoids (faces) of cancellative normal monoids are normal. -/
@[to_additive /-- Additively saturated submonoids (faces) of cancellative normal additive monoids
are normal. -/]
theorem Submonoid.MulSaturated.isNormalMonoid {M : Type*} [CommMonoid M] [IsCancelMul M]
    [IsNormalMonoid M] {F : Submonoid M} (hF : F.MulSaturated) : IsNormalMonoid F := by
  let _ : IsCancelMul F := F.subtype_injective.isCancelMul F.subtype (map_mul F.subtype)
  rw [isNormalMonoid_iff_of_isCancelMul]; rintro a b n hn ⟨c, hc⟩
  obtain ⟨d, hd⟩ := (isNormalMonoid_iff_of_isCancelMul (M := M)).mp inferInstance a b n hn
    ⟨c, congrArg Subtype.val hc⟩
  exact ⟨⟨d, (hF (hd ▸ a.property)).2⟩, Subtype.ext hd⟩

namespace AddMonoidHom

/-- Every nonnegativity submonoid `AddMonoidHom.nonnegSubmonoid ℓ` of a cancellative normal
additive commutative monoid is normal. -/
instance instIsNormalAddMonoidNonnegSubmonoid {M ι : Type*} [AddCommMonoid M]
    [IsCancelAdd M] [IsNormalAddMonoid M] (ℓ : ι → (M →+ ℤ)) :
    IsNormalAddMonoid (nonnegSubmonoid ℓ) := by
  let S := nonnegSubmonoid ℓ
  let _ : IsCancelAdd S := S.subtype_injective.isCancelAdd S.subtype (map_add S.subtype)
  rw [isNormalAddMonoid_iff_of_isCancelAdd]; rintro a b n hn ⟨c, hc⟩
  have hcM : n • (a : M) = n • (b : M) + (c : M) := congrArg Subtype.val hc
  obtain ⟨d, hd⟩ := (isNormalAddMonoid_iff_of_isCancelAdd (M := M)).mp inferInstance a b n hn
    ⟨c, hcM⟩
  have hnd : n • d = (c : M) := add_left_cancel (a := n • (b : M)) (by rw [← nsmul_add, ← hd, hcM])
  refine ⟨⟨d, fun i ↦ ?_⟩, Subtype.ext hd⟩
  have hmul : 0 ≤ (n : ℤ) * ℓ i d := by
    have hmap := congrArg (ℓ i) hnd; rw [map_nsmul, nsmul_eq_mul] at hmap; exact hmap ▸ c.property i
  exact nonneg_of_mul_nonneg_right hmul (Int.natCast_pos.mpr hn)

end AddMonoidHom

/-- Nonnegativity submonoids of cancellative normal additive commutative monoids are normal. -/
theorem AddMonoidHom.isNormalAddMonoid_nonnegSubmonoid {M ι : Type*} [AddCommMonoid M]
    [IsCancelAdd M] [IsNormalAddMonoid M] (ℓ : ι → (M →+ ℤ)) :
    IsNormalAddMonoid (AddMonoidHom.nonnegSubmonoid ℓ) :=
  inferInstance

/-- Any submonoid of `GrothendieckAddGroup M` containing the image of `GrothendieckAddGroup.of`
generates the entire Grothendieck group. -/
theorem AddSubgroup.closure_eq_top_of_mrange_grothendieckOf_le {M : Type*} [AddCommMonoid M]
    {S : AddSubmonoid (GrothendieckAddGroup M)}
    (hS : AddMonoidHom.mrange GrothendieckAddGroup.of ≤ S) :
    AddSubgroup.closure (S : Set (GrothendieckAddGroup M)) = ⊤ := by
  rw [_root_.eq_top_iff]; intro x _
  obtain ⟨a, b, rfl⟩ := GrothendieckAddGroup.exists_eq_of_sub_of x
  exact sub_mem (AddSubgroup.subset_closure (hS ⟨a, rfl⟩))
    (AddSubgroup.subset_closure (hS ⟨b, rfl⟩))

namespace AddCommMonoid

/-- The normalization `AddCommMonoid.normalization M` of any additive commutative monoid is
normal. -/
instance instIsNormalAddMonoidNormalization (M : Type*) [AddCommMonoid M] :
    IsNormalAddMonoid (normalization M) := by
  rw [AddSubmonoid.isNormalAddMonoid_iff,
    AddSubgroup.closure_eq_top_of_mrange_grothendieckOf_le (mrange_of_le_normalization M),
    AddSubgroup.top_toAddSubmonoid, inf_top_eq]
  exact nsmulSaturation_normalization M

end AddCommMonoid

/-- The normalization `AddCommMonoid.normalization M` of any additive commutative monoid is
normal. -/
theorem AddCommMonoid.isNormalAddMonoid_normalization (M : Type*) [AddCommMonoid M] :
    IsNormalAddMonoid (AddCommMonoid.normalization M) := inferInstance

end NormalPermanence
