module

public import PaperLib.Algebra.NonAssociative.LieYamaguti.Basic

/-!
# Lie-Yamaguti Subalgebras, Ideals, Quotients, Center, and Derived Ideal

This module develops the substructure theory of Lie-Yamaguti algebras `LY : LieYamaguti.Algebra R G`
over an arbitrary commutative ring `R`:

1. **Abelian Lie-Yamaguti algebras**: `LieYamaguti.Algebra.IsAbelian`, characterizing algebras whose
   binary and ternary brackets vanish identically, together with `Algebra.isAbelian_trivial` and
   projection lemmas.
2. **Subalgebras**: `LieYamaguti.Subalgebra`, `R`-submodules closed under both brackets, equipped
   with `SetLike`, `CompleteLattice`, induced algebra structure `Subalgebra.toAlgebra`, subtype
   inclusion homomorphism `Subalgebra.val`, `Subalgebra.IsAbelian`, and `map`/`comap`.
3. **Ideals, kernels, and quotients**: `LieYamaguti.Ideal`, `R`-submodules absorbing binary and
   ternary brackets in every position, with `CompleteLattice`, homomorphism kernels
   `LieYamaguti.Hom.ker`, quotient Lie-Yamaguti algebra `Ideal.quotientAlgebra` on
   `G ⧸ I.toSubmodule`, canonical projection `Ideal.mkQ`, and universal factorization `Ideal.liftQ`.
4. **Center and derived ideal**: `Algebra.center`, `Algebra.derived`, their characterizations of
   abelianity (`Algebra.isAbelian_iff_center_eq_top`, `Algebra.isAbelian_iff_derived_eq_bot`), and
   the abelianization quotient `Algebra.isAbelian_quotient_derived`.

All results are proved under standard Lean axioms.

## Main declarations

- `LieYamaguti.Algebra.IsAbelian`, `LieYamaguti.Algebra.isAbelian_def`,
  `LieYamaguti.Algebra.isAbelian_iff`, `LieYamaguti.Algebra.isAbelian_trivial`,
  `LieYamaguti.Algebra.IsAbelian.bracket_eq_zero`, `LieYamaguti.Algebra.IsAbelian.triple_eq_zero`.
- `LieYamaguti.Subalgebra`, `LieYamaguti.Subalgebra.toAlgebra`, `LieYamaguti.Subalgebra.val`,
  `LieYamaguti.Subalgebra.IsAbelian`, `LieYamaguti.Subalgebra.comap`, `LieYamaguti.Subalgebra.map`.
- `LieYamaguti.Ideal`, `LieYamaguti.Ideal.toSubalgebra`, `LieYamaguti.Ideal.comap`,
  `LieYamaguti.Hom.ker`, `LieYamaguti.Ideal.quotientAlgebra`, `LieYamaguti.Ideal.mkQ`,
  `LieYamaguti.Ideal.liftQ`.
- `LieYamaguti.Algebra.center`, `LieYamaguti.Algebra.derived`,
  `LieYamaguti.Algebra.isAbelian_iff_center_eq_top`,
  `LieYamaguti.Algebra.isAbelian_iff_derived_eq_bot`,
  `LieYamaguti.Algebra.isAbelian_quotient_iff`,
  `LieYamaguti.Algebra.isAbelian_quotient_derived`.

## References

* Jia Zhao, Senrong Xu, Yu Qiao, *Post Lie-Yamaguti algebras, relative Rota-Baxter operators of
  nonzero weights, and their deformations*, arXiv:2304.06324 (2023) (source licensed under CC BY
  4.0).
-/

public section

universe u v w

namespace LieYamaguti

/-! ### 1. Abelian Lie-Yamaguti algebras -/

namespace Algebra

section Abelian

variable {R : Type u} {G : Type v} [CommRing R] [AddCommGroup G] [Module R G]

/-- A Lie-Yamaguti algebra `LY` is *abelian* if both its binary and ternary brackets vanish
identically. -/
def IsAbelian (LY : Algebra R G) : Prop :=
  (∀ x y : G, LY.bracket x y = 0) ∧ (∀ x y z : G, LY.triple x y z = 0)

/-- Definitional characterization of `LieYamaguti.Algebra.IsAbelian`. -/
theorem isAbelian_def (LY : Algebra R G) :
    LY.IsAbelian ↔ (∀ x y : G, LY.bracket x y = 0) ∧ (∀ x y z : G, LY.triple x y z = 0) :=
  Iff.rfl

/-- Simplification characterization of `LieYamaguti.Algebra.IsAbelian`. -/
@[simp] theorem isAbelian_iff (LY : Algebra R G) :
    LY.IsAbelian ↔ (∀ x y : G, LY.bracket x y = 0) ∧ (∀ x y z : G, LY.triple x y z = 0) :=
  Iff.rfl

/-- The trivial Lie-Yamaguti algebra `Algebra.trivial R G` is abelian. -/
theorem isAbelian_trivial : (trivial R G).IsAbelian :=
  ⟨fun x y ↦ trivial_bracket_apply x y, fun x y z ↦ trivial_triple_apply x y z⟩

/-- The binary bracket of an abelian Lie-Yamaguti algebra vanishes identically. -/
theorem IsAbelian.bracket_eq_zero {LY : Algebra R G} (h : LY.IsAbelian) (x y : G) :
    LY.bracket x y = 0 := h.1 x y

/-- The ternary bracket of an abelian Lie-Yamaguti algebra vanishes identically. -/
theorem IsAbelian.triple_eq_zero {LY : Algebra R G} (h : LY.IsAbelian) (x y z : G) :
    LY.triple x y z = 0 := h.2 x y z

/-- A Lie-Yamaguti algebra is abelian if and only if it equals `Algebra.trivial R G`. -/
theorem isAbelian_iff_eq_trivial (LY : Algebra R G) : LY.IsAbelian ↔ LY = trivial R G := by
  rw [isAbelian_def, Algebra.ext_iff]
  constructor
  · rintro ⟨hb, ht⟩
    refine ⟨LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ by simp [hb],
      LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ LinearMap.ext fun z ↦ by simp [ht]⟩
  · rintro ⟨hb, ht⟩
    exact ⟨fun x y ↦ by simp [hb], fun x y z ↦ by simp [ht]⟩

end Abelian

end Algebra

/-! ### 2. Lie-Yamaguti subalgebras -/

/-- A *Lie-Yamaguti subalgebra* of `LY : Algebra R G` is an `R`-submodule of `G` closed under both
the binary bracket `LY.bracket` and the ternary bracket `LY.triple`. -/
structure Subalgebra {R : Type u} {G : Type v} [CommRing R] [AddCommGroup G] [Module R G]
    (LY : Algebra R G) extends Submodule R G where
  /-- Closure under the binary bracket. -/
  bracket_mem' : ∀ {x y : G}, x ∈ carrier → y ∈ carrier → LY.bracket x y ∈ carrier
  /-- Closure under the ternary bracket. -/
  triple_mem' : ∀ {x y z : G}, x ∈ carrier → y ∈ carrier → z ∈ carrier → LY.triple x y z ∈ carrier

namespace Subalgebra

section Basic

variable {R : Type u} {G : Type v} [CommRing R] [AddCommGroup G] [Module R G]
variable {LY : Algebra R G}

/-- `SetLike` instance for `LieYamaguti.Subalgebra`. -/
instance instSetLike : SetLike (Subalgebra LY) G where
  coe S := S.carrier
  coe_injective S₁ S₂ h := by
    rcases S₁ with ⟨⟨⟩⟩; rcases S₂ with ⟨⟨⟩⟩; congr; exact SetLike.coe_injective h

attribute [coe] Subalgebra.toSubmodule

/-- Coercion from a Lie-Yamaguti subalgebra to its underlying `R`-submodule. -/
instance instCoeOutSubmodule : CoeOut (Subalgebra LY) (Submodule R G) :=
  ⟨Subalgebra.toSubmodule⟩

/-- Partial order on `LieYamaguti.Subalgebra` induced by set inclusion. -/
instance instPartialOrder : PartialOrder (Subalgebra LY) :=
  .ofSetLike (Subalgebra LY)

/-- `AddSubgroupClass` instance for `LieYamaguti.Subalgebra`. -/
instance instAddSubgroupClass : AddSubgroupClass (Subalgebra LY) G where
  add_mem := Submodule.add_mem _
  zero_mem S := S.zero_mem'
  neg_mem {S} _ hx := show -_ ∈ S.toSubmodule from neg_mem hx

/-- `SMulMemClass` instance for `LieYamaguti.Subalgebra`. -/
instance instSMulMemClass : SMulMemClass (Subalgebra LY) R G where
  smul_mem {S} := SMulMemClass.smul_mem (s := S.toSubmodule)

/-- Membership in the underlying `R`-submodule agrees with membership in the subalgebra. -/
@[simp] theorem mem_toSubmodule (S : Subalgebra LY) {x : G} : x ∈ S.toSubmodule ↔ x ∈ S := Iff.rfl

/-- Extensionality for Lie-Yamaguti subalgebras. -/
@[ext] theorem ext {S₁ S₂ : Subalgebra LY} (h : ∀ x, x ∈ S₁ ↔ x ∈ S₂) : S₁ = S₂ :=
  SetLike.ext h

/-- Injectivity of `Subalgebra.toSubmodule`. -/
theorem toSubmodule_injective :
    Function.Injective (toSubmodule : Subalgebra LY → Submodule R G) :=
  fun _ _ h ↦ by ext x; rw [← mem_toSubmodule, ← mem_toSubmodule, h]

/-- Equality of subalgebras is equivalent to equality of their underlying submodules. -/
@[simp] theorem toSubmodule_inj {S₁ S₂ : Subalgebra LY} :
    S₁.toSubmodule = S₂.toSubmodule ↔ S₁ = S₂ := toSubmodule_injective.eq_iff

/-- Ordering characterization for Lie-Yamaguti subalgebras. -/
theorem le_def {S₁ S₂ : Subalgebra LY} : S₁ ≤ S₂ ↔ (S₁ : Set G) ⊆ S₂ := Iff.rfl

/-- Inclusion of subalgebras is equivalent to inclusion of their underlying submodules. -/
@[simp] theorem toSubmodule_le_toSubmodule {S₁ S₂ : Subalgebra LY} :
    S₁.toSubmodule ≤ S₂.toSubmodule ↔ S₁ ≤ S₂ := Iff.rfl

/-- Closure of a subalgebra under the binary bracket. -/
theorem bracket_mem (S : Subalgebra LY) {x y : G} (hx : x ∈ S) (hy : y ∈ S) :
    LY.bracket x y ∈ S := S.bracket_mem' hx hy

/-- Closure of a subalgebra under the ternary bracket. -/
theorem triple_mem (S : Subalgebra LY) {x y z : G} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) :
    LY.triple x y z ∈ S := S.triple_mem' hx hy hz

/-- The trivial zero subalgebra `⊥`. -/
instance instBot : Bot (Subalgebra LY) where
  bot :=
    { toSubmodule := ⊥
      bracket_mem' := fun hx _ ↦ by
        rw [(Submodule.mem_bot R).mp hx, map_zero, LinearMap.zero_apply]
        exact Submodule.zero_mem _
      triple_mem' := fun hx _ _ ↦ by
        rw [(Submodule.mem_bot R).mp hx, map_zero, LinearMap.zero_apply, LinearMap.zero_apply]
        exact Submodule.zero_mem _ }

/-- Zero instance for `LieYamaguti.Subalgebra` given by `⊥`. -/
instance instZero : Zero (Subalgebra LY) := ⟨⊥⟩

/-- Inhabited instance for `LieYamaguti.Subalgebra` given by `⊥`. -/
instance instInhabited : Inhabited (Subalgebra LY) := ⟨⊥⟩

/-- The full subalgebra `⊤`. -/
instance instTop : Top (Subalgebra LY) where
  top :=
    { toSubmodule := ⊤
      bracket_mem' := fun _ _ ↦ Set.mem_univ _
      triple_mem' := fun _ _ _ ↦ Set.mem_univ _ }

/-- Binary intersection of Lie-Yamaguti subalgebras. -/
instance instMin : Min (Subalgebra LY) where
  min S₁ S₂ :=
    { S₁.toSubmodule ⊓ S₂.toSubmodule with
      bracket_mem' := fun hx hy ↦ ⟨S₁.bracket_mem hx.1 hy.1, S₂.bracket_mem hx.2 hy.2⟩
      triple_mem' := fun hx hy hz ↦
        ⟨S₁.triple_mem hx.1 hy.1 hz.1, S₂.triple_mem hx.2 hy.2 hz.2⟩ }

/-- Arbitrary intersection of Lie-Yamaguti subalgebras. -/
instance instInfSet : InfSet (Subalgebra LY) where
  sInf T :=
    { sInf (toSubmodule '' T) with
      bracket_mem' := fun {x y} hx hy ↦ by
        simp only [Submodule.mem_carrier, Submodule.coe_sInf, Set.mem_iInter,
          Set.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at hx hy ⊢
        exact fun S hS ↦ S.bracket_mem (hx S hS) (hy S hS)
      triple_mem' := fun {x y z} hx hy hz ↦ by
        simp only [Submodule.mem_carrier, Submodule.coe_sInf, Set.mem_iInter,
          Set.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at hx hy hz ⊢
        exact fun S hS ↦ S.triple_mem (hx S hS) (hy S hS) (hz S hS) }

/-- Underlying submodule of `⊥ : Subalgebra LY`. -/
@[simp] theorem bot_toSubmodule : (⊥ : Subalgebra LY).toSubmodule = ⊥ := by rfl

/-- Membership in `⊥ : Subalgebra LY`. -/
@[simp] theorem mem_bot {x : G} : x ∈ (⊥ : Subalgebra LY) ↔ x = 0 := Submodule.mem_bot R

/-- Underlying submodule of `⊤ : Subalgebra LY`. -/
@[simp] theorem top_toSubmodule : (⊤ : Subalgebra LY).toSubmodule = ⊤ := by rfl

/-- Every element belongs to `⊤ : Subalgebra LY`. -/
@[simp] theorem mem_top (x : G) : x ∈ (⊤ : Subalgebra LY) := trivial

/-- Underlying submodule of `S₁ ⊓ S₂`. -/
@[simp] theorem inf_toSubmodule (S₁ S₂ : Subalgebra LY) :
    (S₁ ⊓ S₂).toSubmodule = S₁.toSubmodule ⊓ S₂.toSubmodule := by rfl

/-- Membership in the intersection of two subalgebras. -/
@[simp] theorem mem_inf {S₁ S₂ : Subalgebra LY} {x : G} : x ∈ S₁ ⊓ S₂ ↔ x ∈ S₁ ∧ x ∈ S₂ := Iff.rfl

/-- Underlying submodule of `sInf T`. -/
@[simp] theorem sInf_toSubmodule (T : Set (Subalgebra LY)) :
    (sInf T).toSubmodule = sInf (toSubmodule '' T) := by rfl

/-- Underlying set of `sInf T` as an indexed intersection. -/
@[simp] theorem coe_sInf (T : Set (Subalgebra LY)) :
    ((sInf T : Subalgebra LY) : Set G) = ⋂ S ∈ T, (S : Set G) := by
  ext x
  simp only [SetLike.mem_coe, ← mem_toSubmodule, sInf_toSubmodule, Submodule.mem_sInf,
    Set.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, Set.mem_iInter]

/-- Complete lattice structure on `LieYamaguti.Subalgebra LY`. -/
instance instCompleteLattice : CompleteLattice (Subalgebra LY) :=
  { completeLatticeOfInf _ (fun T ↦ by
      have h : ∀ S₁ S₂ : Subalgebra LY, (S₁ : Set G) ≤ S₂ ↔ S₁ ≤ S₂ := fun _ _ ↦ Iff.rfl
      apply IsGLB.of_image @h; simp only [coe_sInf]; exact isGLB_biInf) with
    bot := ⊥, bot_le := fun S _ hx ↦ by rw [mem_bot.mp hx]; exact zero_mem S
    top := ⊤, le_top := fun _ _ _ ↦ trivial
    inf := (· ⊓ ·), le_inf := fun _ _ _ h₁ h₂ _ hx ↦ ⟨h₁ hx, h₂ hx⟩
    inf_le_left := fun _ _ _ ↦ And.left, inf_le_right := fun _ _ _ ↦ And.right }

/-- Restricted Lie-Yamaguti algebra structure on a subalgebra `S`. -/
def toAlgebra (S : Subalgebra LY) : Algebra R S where
  bracket := LinearMap.mk₂ R (fun x y : S ↦
      (⟨LY.bracket x.val y.val, S.bracket_mem x.property y.property⟩ : S))
    (fun _ _ _ ↦ Subtype.ext (by simp))
    (fun _ _ _ ↦ Subtype.ext (by simp))
    (fun _ _ _ ↦ Subtype.ext (by simp))
    (fun _ _ _ ↦ Subtype.ext (by simp))
  triple := LinearMap.mk₂ R
    (fun x y : S ↦
      { toFun := fun z : S ↦ ⟨LY.triple x.val y.val z.val, S.triple_mem x.property y.property
          z.property⟩
        map_add' := fun _ _ ↦ Subtype.ext (by simp)
        map_smul' := fun _ _ ↦ Subtype.ext (by simp) })
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ Subtype.ext (by simp))
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ Subtype.ext (by simp))
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ Subtype.ext (by simp))
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ Subtype.ext (by simp))
  bracket_skew x y := Subtype.ext (LY.bracket_skew x.val y.val)
  triple_skew_left x y z := Subtype.ext (LY.triple_skew_left x.val y.val z.val)
  jacobi_add_triple x y z := Subtype.ext (LY.jacobi_add_triple x.val y.val z.val)
  triple_bracket_cycle x y z w := Subtype.ext (LY.triple_bracket_cycle x.val y.val z.val w.val)
  triple_bracket_right x y u v := Subtype.ext (LY.triple_bracket_right x.val y.val u.val v.val)
  triple_triple u v x y z := Subtype.ext (LY.triple_triple u.val v.val x.val y.val z.val)

/-- Evaluating the restricted binary bracket on a subalgebra `S`. -/
@[simp] theorem toAlgebra_bracket_apply (S : Subalgebra LY) (x y : S) :
    S.toAlgebra.bracket x y = ⟨LY.bracket x.val y.val, S.bracket_mem x.property y.property⟩ := by
        rfl

/-- Evaluating the restricted ternary bracket on a subalgebra `S`. -/
@[simp] theorem toAlgebra_triple_apply (S : Subalgebra LY) (x y z : S) :
    S.toAlgebra.triple x y z =
        ⟨LY.triple x.val y.val z.val, S.triple_mem x.property y.property z.property⟩ := by rfl

/-- Canonical subtype inclusion homomorphism `S → LY` of a Lie-Yamaguti subalgebra. -/
def val (S : Subalgebra LY) : Hom S.toAlgebra LY where
  toLinearMap :=
    { toFun := Subtype.val
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  map_bracket' _ _ := by rfl
  map_triple' _ _ _ := by rfl

/-- Evaluating the inclusion homomorphism `S.val` returns the underlying element of `G`. -/
@[simp, grind =] theorem val_apply (S : Subalgebra LY) (x : S) : S.val x = x := by rfl

/-- Injectivity of the inclusion homomorphism `S.val`. -/
theorem val_injective (S : Subalgebra LY) : Function.Injective S.val :=
  Subtype.coe_injective

/-- A Lie-Yamaguti subalgebra `S` is *abelian* if its restricted Lie-Yamaguti algebra `S.toAlgebra`
is abelian. -/
def IsAbelian (S : Subalgebra LY) : Prop :=
  S.toAlgebra.IsAbelian

/-- Definitional characterization of `Subalgebra.IsAbelian`. -/
theorem isAbelian_def (S : Subalgebra LY) : S.IsAbelian ↔ S.toAlgebra.IsAbelian := Iff.rfl

/-- Elementwise characterization of an abelian Lie-Yamaguti subalgebra. -/
@[simp] theorem isAbelian_iff (S : Subalgebra LY) :
    S.IsAbelian ↔
      (∀ x ∈ S, ∀ y ∈ S, LY.bracket x y = 0) ∧
      (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, LY.triple x y z = 0) := by
  rw [isAbelian_def, Algebra.isAbelian_iff]
  constructor
  · rintro ⟨hb, ht⟩
    exact ⟨fun x hx y hy ↦ congrArg Subtype.val (hb ⟨x, hx⟩ ⟨y, hy⟩),
      fun x hx y hy z hz ↦ congrArg Subtype.val (ht ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩)⟩
  · rintro ⟨hb, ht⟩
    exact ⟨fun x y ↦ Subtype.ext (hb x.val x.property y.val y.property),
      fun x y z ↦ Subtype.ext (ht x.val x.property y.val y.property z.val z.property)⟩

end Basic

section Hom

variable {R : Type u} {G₁ : Type v} {G₂ : Type w} [CommRing R]
variable [AddCommGroup G₁] [Module R G₁] [AddCommGroup G₂] [Module R G₂]
variable {LY₁ : Algebra R G₁} {LY₂ : Algebra R G₂}

/-- Preimage of a Lie-Yamaguti subalgebra under a homomorphism. -/
def comap (f : Hom LY₁ LY₂) (S₂ : Subalgebra LY₂) : Subalgebra LY₁ where
  toSubmodule := S₂.toSubmodule.comap f.toLinearMap
  bracket_mem' {x y} hx hy := by
    change f (LY₁.bracket x y) ∈ S₂; rw [f.map_bracket]; exact S₂.bracket_mem hx hy
  triple_mem' {x y z} hx hy hz := by
    change f (LY₁.triple x y z) ∈ S₂; rw [f.map_triple]; exact S₂.triple_mem hx hy hz

/-- Membership in `S₂.comap f`. -/
@[simp] theorem mem_comap (f : Hom LY₁ LY₂) (S₂ : Subalgebra LY₂) {x : G₁} :
    x ∈ S₂.comap f ↔ f x ∈ S₂ := Iff.rfl

/-- Underlying submodule of `S₂.comap f`. -/
@[simp] theorem comap_toSubmodule (f : Hom LY₁ LY₂) (S₂ : Subalgebra LY₂) :
    (S₂.comap f).toSubmodule = S₂.toSubmodule.comap f.toLinearMap := by rfl

/-- Forward image of a Lie-Yamaguti subalgebra under a homomorphism. -/
def map (f : Hom LY₁ LY₂) (S₁ : Subalgebra LY₁) : Subalgebra LY₂ where
  toSubmodule := S₁.toSubmodule.map f.toLinearMap
  bracket_mem' {x y} hx hy := by
    obtain ⟨x', hx', rfl⟩ := hx; obtain ⟨y', hy', rfl⟩ := hy
    exact ⟨LY₁.bracket x' y', S₁.bracket_mem hx' hy', f.map_bracket x' y'⟩
  triple_mem' {x y z} hx hy hz := by
    obtain ⟨x', hx', rfl⟩ := hx; obtain ⟨y', hy', rfl⟩ := hy; obtain ⟨z', hz', rfl⟩ := hz
    exact ⟨LY₁.triple x' y' z', S₁.triple_mem hx' hy' hz', f.map_triple x' y' z'⟩

/-- Membership in `S₁.map f`. -/
@[simp] theorem mem_map (f : Hom LY₁ LY₂) (S₁ : Subalgebra LY₁) {y : G₂} :
    y ∈ S₁.map f ↔ ∃ x ∈ S₁, f x = y := Submodule.mem_map

/-- Underlying submodule of `S₁.map f`. -/
@[simp] theorem map_toSubmodule (f : Hom LY₁ LY₂) (S₁ : Subalgebra LY₁) :
    (S₁.map f).toSubmodule = S₁.toSubmodule.map f.toLinearMap := by rfl

end Hom

end Subalgebra

/-! ### 3. Lie-Yamaguti ideals and homomorphism kernels -/

/-- An *ideal* of a Lie-Yamaguti algebra `LY : Algebra R G` is an `R`-submodule of `G` absorbing
binary and ternary brackets whenever at least one argument lies in the ideal. -/
structure Ideal {R : Type u} {G : Type v} [CommRing R] [AddCommGroup G] [Module R G]
    (LY : Algebra R G) extends Submodule R G where
  /-- Closure under binary bracket with first argument in the ideal. -/
  bracket_mem_left' : ∀ {x y : G}, x ∈ carrier → LY.bracket x y ∈ carrier
  /-- Closure under ternary bracket with first argument in the ideal. -/
  triple_mem_left' : ∀ {x y z : G}, x ∈ carrier → LY.triple x y z ∈ carrier
  /-- Closure under ternary bracket with third argument in the ideal. -/
  triple_mem_right' : ∀ {x y z : G}, z ∈ carrier → LY.triple x y z ∈ carrier

namespace Ideal

section Basic

variable {R : Type u} {G : Type v} [CommRing R] [AddCommGroup G] [Module R G]
variable {LY : Algebra R G}

/-- `SetLike` instance for `LieYamaguti.Ideal`. -/
instance instSetLike : SetLike (Ideal LY) G where
  coe I := I.carrier
  coe_injective I₁ I₂ h := by
    rcases I₁ with ⟨⟨⟩⟩; rcases I₂ with ⟨⟨⟩⟩; congr; exact SetLike.coe_injective h

attribute [coe] Ideal.toSubmodule

/-- Coercion from a Lie-Yamaguti ideal to its underlying `R`-submodule. -/
instance instCoeOutSubmodule : CoeOut (Ideal LY) (Submodule R G) :=
  ⟨Ideal.toSubmodule⟩

/-- View a Lie-Yamaguti ideal as a Lie-Yamaguti subalgebra. -/
@[coe]
def toSubalgebra (I : Ideal LY) : Subalgebra LY :=
  { I.toSubmodule with
    bracket_mem' := fun hx _ ↦ I.bracket_mem_left' hx
    triple_mem' := fun hx _ _ ↦ I.triple_mem_left' hx }

/-- Coercion from a Lie-Yamaguti ideal to a Lie-Yamaguti subalgebra. -/
instance instCoeOutSubalgebra : CoeOut (Ideal LY) (Subalgebra LY) :=
  ⟨toSubalgebra⟩

/-- Partial order on `LieYamaguti.Ideal` induced by set inclusion. -/
instance instPartialOrder : PartialOrder (Ideal LY) :=
  .ofSetLike (Ideal LY)

/-- `AddSubgroupClass` instance for `LieYamaguti.Ideal`. -/
instance instAddSubgroupClass : AddSubgroupClass (Ideal LY) G where
  add_mem := Submodule.add_mem _
  zero_mem I := I.zero_mem'
  neg_mem {I} _ hx := show -_ ∈ I.toSubmodule from neg_mem hx

/-- `SMulMemClass` instance for `LieYamaguti.Ideal`. -/
instance instSMulMemClass : SMulMemClass (Ideal LY) R G where
  smul_mem {I} := SMulMemClass.smul_mem (s := I.toSubmodule)

/-- Membership in the underlying `R`-submodule agrees with membership in the ideal. -/
@[simp] theorem mem_toSubmodule (I : Ideal LY) {x : G} : x ∈ I.toSubmodule ↔ x ∈ I := Iff.rfl

/-- Membership in `I.toSubalgebra` agrees with membership in `I`. -/
@[simp] theorem mem_toSubalgebra (I : Ideal LY) {x : G} : x ∈ I.toSubalgebra ↔ x ∈ I := Iff.rfl

/-- Underlying submodule of `I.toSubalgebra`. -/
@[simp] theorem toSubalgebra_toSubmodule (I : Ideal LY) :
    I.toSubalgebra.toSubmodule = I.toSubmodule := by rfl

/-- Extensionality for Lie-Yamaguti ideals. -/
@[ext] theorem ext {I₁ I₂ : Ideal LY} (h : ∀ x, x ∈ I₁ ↔ x ∈ I₂) : I₁ = I₂ :=
  SetLike.ext h

/-- Injectivity of `Ideal.toSubmodule`. -/
theorem toSubmodule_injective : Function.Injective (toSubmodule : Ideal LY → Submodule R G) :=
  fun _ _ h ↦ by ext x; rw [← mem_toSubmodule, ← mem_toSubmodule, h]

/-- Equality of ideals is equivalent to equality of their underlying submodules. -/
@[simp] theorem toSubmodule_inj {I₁ I₂ : Ideal LY} : I₁.toSubmodule = I₂.toSubmodule ↔ I₁ = I₂ :=
  toSubmodule_injective.eq_iff

/-- Ordering characterization for Lie-Yamaguti ideals. -/
theorem le_def {I₁ I₂ : Ideal LY} : I₁ ≤ I₂ ↔ (I₁ : Set G) ⊆ I₂ := Iff.rfl

/-- Inclusion of ideals is equivalent to inclusion of their underlying submodules. -/
@[simp] theorem toSubmodule_le_toSubmodule {I₁ I₂ : Ideal LY} :
    I₁.toSubmodule ≤ I₂.toSubmodule ↔ I₁ ≤ I₂ := Iff.rfl

/-- Ideal closure when the left binary argument lies in `I`. -/
theorem bracket_mem_left (I : Ideal LY) {x y : G} (hx : x ∈ I) : LY.bracket x y ∈ I :=
  I.bracket_mem_left' hx

/-- Ideal closure when the right binary argument lies in `I`. -/
theorem bracket_mem_right (I : Ideal LY) {x y : G} (hy : y ∈ I) : LY.bracket x y ∈ I := by
  rw [LY.bracket_skew x y]
  exact neg_mem (I.bracket_mem_left hy)

/-- Ideal closure when the first ternary argument lies in `I`. -/
theorem triple_mem_left (I : Ideal LY) {x y z : G} (hx : x ∈ I) : LY.triple x y z ∈ I :=
  I.triple_mem_left' hx

/-- Ideal closure when the second ternary argument lies in `I`. -/
theorem triple_mem_mid (I : Ideal LY) {x y z : G} (hy : y ∈ I) : LY.triple x y z ∈ I := by
  rw [LY.triple_skew_left x y z]
  exact neg_mem (I.triple_mem_left hy)

/-- Ideal closure when the third ternary argument lies in `I`. -/
theorem triple_mem_right (I : Ideal LY) {x y z : G} (hz : z ∈ I) : LY.triple x y z ∈ I :=
  I.triple_mem_right' hz

/-- The zero ideal `⊥`. -/
instance instBot : Bot (Ideal LY) where
  bot :=
    { toSubmodule := ⊥
      bracket_mem_left' := fun hx ↦ by
        rw [(Submodule.mem_bot R).mp hx, map_zero, LinearMap.zero_apply]
        exact Submodule.zero_mem _
      triple_mem_left' := fun hx ↦ by
        rw [(Submodule.mem_bot R).mp hx, map_zero, LinearMap.zero_apply, LinearMap.zero_apply]
        exact Submodule.zero_mem _
      triple_mem_right' := fun hz ↦ by
        rw [(Submodule.mem_bot R).mp hz, map_zero]
        exact Submodule.zero_mem _ }

/-- Zero instance for `LieYamaguti.Ideal` given by `⊥`. -/
instance instZero : Zero (Ideal LY) := ⟨⊥⟩

/-- Inhabited instance for `LieYamaguti.Ideal` given by `⊥`. -/
instance instInhabited : Inhabited (Ideal LY) := ⟨⊥⟩

/-- The full ideal `⊤`. -/
instance instTop : Top (Ideal LY) where
  top :=
    { toSubmodule := ⊤
      bracket_mem_left' := fun _ ↦ Set.mem_univ _
      triple_mem_left' := fun _ ↦ Set.mem_univ _
      triple_mem_right' := fun _ ↦ Set.mem_univ _ }

/-- Intersection of two Lie-Yamaguti ideals. -/
instance instMin : Min (Ideal LY) where
  min I J :=
    { toSubmodule := I.toSubmodule ⊓ J.toSubmodule
      bracket_mem_left' := fun hx ↦ ⟨I.bracket_mem_left hx.1, J.bracket_mem_left hx.2⟩
      triple_mem_left' := fun hx ↦ ⟨I.triple_mem_left hx.1, J.triple_mem_left hx.2⟩
      triple_mem_right' := fun hz ↦ ⟨I.triple_mem_right hz.1, J.triple_mem_right hz.2⟩ }

/-- Sum of two Lie-Yamaguti ideals. -/
instance instMax : Max (Ideal LY) where
  max I J :=
    { toSubmodule := I.toSubmodule ⊔ J.toSubmodule
      bracket_mem_left' := fun {x y} hx ↦ by
        obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
        change LY.bracket (a + b) y ∈ I.toSubmodule ⊔ J.toSubmodule
        rw [map_add, LinearMap.add_apply]
        exact Submodule.add_mem _ (Submodule.mem_sup_left (I.bracket_mem_left ha))
          (Submodule.mem_sup_right (J.bracket_mem_left hb))
      triple_mem_left' := fun {x y z} hx ↦ by
        obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
        change LY.triple (a + b) y z ∈ I.toSubmodule ⊔ J.toSubmodule
        rw [map_add, LinearMap.add_apply, LinearMap.add_apply]
        exact Submodule.add_mem _ (Submodule.mem_sup_left (I.triple_mem_left ha))
          (Submodule.mem_sup_right (J.triple_mem_left hb))
      triple_mem_right' := fun {x y z} hz ↦ by
        obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hz
        change LY.triple x y (a + b) ∈ I.toSubmodule ⊔ J.toSubmodule
        rw [map_add]
        exact Submodule.add_mem _ (Submodule.mem_sup_left (I.triple_mem_right ha))
          (Submodule.mem_sup_right (J.triple_mem_right hb)) }

/-- Arbitrary intersection of Lie-Yamaguti ideals. -/
instance instInfSet : InfSet (Ideal LY) where
  sInf S :=
    { toSubmodule := sInf (toSubmodule '' S)
      bracket_mem_left' := fun hx ↦ by
        simp only [Submodule.mem_carrier, Submodule.coe_sInf, Set.mem_iInter,
          Set.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at hx ⊢
        exact fun I hI ↦ I.bracket_mem_left (hx I hI)
      triple_mem_left' := fun hx ↦ by
        simp only [Submodule.mem_carrier, Submodule.coe_sInf, Set.mem_iInter,
          Set.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at hx ⊢
        exact fun I hI ↦ I.triple_mem_left (hx I hI)
      triple_mem_right' := fun hz ↦ by
        simp only [Submodule.mem_carrier, Submodule.coe_sInf, Set.mem_iInter,
          Set.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at hz ⊢
        exact fun I hI ↦ I.triple_mem_right (hz I hI) }

private lemma linearMap_mem_sSup_toSubmodule (S : Set (Ideal LY)) (f : G →ₗ[R] G)
    (hf : ∀ I ∈ S, ∀ a ∈ I, f a ∈ I) {x : G} (hx : x ∈ sSup (toSubmodule '' S)) :
    f x ∈ sSup (toSubmodule '' S) := by
  have hle : sSup (toSubmodule '' S) ≤ (sSup (toSubmodule '' S)).comap f := by
    refine sSup_le ?_
    rintro _ ⟨I, hI, rfl⟩ a ha
    exact (le_sSup (Set.mem_image_of_mem toSubmodule hI) : I.toSubmodule ≤ _) (hf I hI a ha)
  exact hle hx

/-- Arbitrary supremum of Lie-Yamaguti ideals. -/
instance instSupSet : SupSet (Ideal LY) where
  sSup S :=
    { toSubmodule := sSup (toSubmodule '' S)
      bracket_mem_left' := fun {x y} hx ↦ by
        exact linearMap_mem_sSup_toSubmodule S (LY.bracket.flip y)
          (fun I _ _ ha ↦ I.bracket_mem_left ha) hx
      triple_mem_left' := fun {x y z} hx ↦ by
        exact linearMap_mem_sSup_toSubmodule S
          { toFun := fun a ↦ LY.triple a y z
            map_add' := fun a b ↦ by simp
            map_smul' := fun r a ↦ by simp }
          (fun I _ _ ha ↦ I.triple_mem_left ha) hx
      triple_mem_right' := fun {x y z} hz ↦ by
        exact linearMap_mem_sSup_toSubmodule S (LY.triple x y)
          (fun I _ _ ha ↦ I.triple_mem_right ha) hz }

/-- Underlying submodule of `⊥ : Ideal LY`. -/
@[simp] theorem bot_toSubmodule : (⊥ : Ideal LY).toSubmodule = ⊥ := by rfl

/-- Membership in `⊥ : Ideal LY`. -/
@[simp] theorem mem_bot {x : G} : x ∈ (⊥ : Ideal LY) ↔ x = 0 := Submodule.mem_bot R

/-- Underlying submodule of `⊤ : Ideal LY`. -/
@[simp] theorem top_toSubmodule : (⊤ : Ideal LY).toSubmodule = ⊤ := by rfl

/-- Every element belongs to `⊤ : Ideal LY`. -/
@[simp] theorem mem_top (x : G) : x ∈ (⊤ : Ideal LY) := trivial

/-- Underlying submodule of `I ⊓ J`. -/
@[simp] theorem inf_toSubmodule (I J : Ideal LY) :
    (I ⊓ J).toSubmodule = I.toSubmodule ⊓ J.toSubmodule := by rfl

/-- Membership in the intersection of two ideals. -/
@[simp] theorem mem_inf {I J : Ideal LY} {x : G} : x ∈ I ⊓ J ↔ x ∈ I ∧ x ∈ J := Iff.rfl

/-- Underlying submodule of `I ⊔ J`. -/
@[simp] theorem sup_toSubmodule (I J : Ideal LY) :
    (I ⊔ J).toSubmodule = I.toSubmodule ⊔ J.toSubmodule := by rfl

/-- Underlying submodule of `sInf S`. -/
@[simp] theorem sInf_toSubmodule (S : Set (Ideal LY)) :
    (sInf S).toSubmodule = sInf (toSubmodule '' S) := by rfl

/-- Underlying submodule of `sSup S`. -/
@[simp] theorem sSup_toSubmodule (S : Set (Ideal LY)) :
    (sSup S).toSubmodule = sSup (toSubmodule '' S) := by rfl

/-- Characterization of `sSup` on underlying submodules. -/
theorem sSup_toSubmodule_eq_iSup (S : Set (Ideal LY)) :
    (sSup S).toSubmodule = ⨆ I ∈ S, I.toSubmodule := by rw [sSup_toSubmodule, sSup_image]

/-- Characterization of `sInf` on underlying submodules. -/
theorem sInf_toSubmodule_eq_iInf (S : Set (Ideal LY)) :
    (sInf S).toSubmodule = ⨅ I ∈ S, I.toSubmodule := by rw [sInf_toSubmodule, sInf_image]

/-- Complete lattice structure on `LieYamaguti.Ideal LY`. -/
instance instCompleteLattice : CompleteLattice (Ideal LY) :=
  toSubmodule_injective.completeLattice toSubmodule .rfl .rfl sup_toSubmodule inf_toSubmodule
    sSup_toSubmodule_eq_iSup sInf_toSubmodule_eq_iInf rfl rfl

/-- Preimage of a Lie-Yamaguti ideal under a homomorphism. -/
def comap {G₂ : Type w} [AddCommGroup G₂] [Module R G₂] {LY₂ : Algebra R G₂}
    (f : Hom LY LY₂) (J : Ideal LY₂) : Ideal LY where
  toSubmodule := J.toSubmodule.comap f.toLinearMap
  bracket_mem_left' {x y} hx := by
    change f (LY.bracket x y) ∈ J; rw [f.map_bracket]; exact J.bracket_mem_left hx
  triple_mem_left' {x y z} hx := by
    change f (LY.triple x y z) ∈ J; rw [f.map_triple]; exact J.triple_mem_left hx
  triple_mem_right' {x y z} hz := by
    change f (LY.triple x y z) ∈ J; rw [f.map_triple]; exact J.triple_mem_right hz

/-- Membership in `Ideal.comap f J`. -/
@[simp] theorem mem_comap {G₂ : Type w} [AddCommGroup G₂] [Module R G₂] {LY₂ : Algebra R G₂}
    (f : Hom LY LY₂) (J : Ideal LY₂) {x : G} : x ∈ comap f J ↔ f x ∈ J := Iff.rfl

/-- Underlying submodule of `Ideal.comap f J`. -/
@[simp] theorem comap_toSubmodule {G₂ : Type w} [AddCommGroup G₂] [Module R G₂]
    {LY₂ : Algebra R G₂} (f : Hom LY LY₂) (J : Ideal LY₂) :
    (comap f J).toSubmodule = J.toSubmodule.comap f.toLinearMap := by rfl

end Basic

end Ideal

namespace Hom

variable {R : Type u} {G₁ : Type v} {G₂ : Type w} [CommRing R]
variable [AddCommGroup G₁] [Module R G₁] [AddCommGroup G₂] [Module R G₂]
variable {LY₁ : Algebra R G₁} {LY₂ : Algebra R G₂}

/-- The kernel of a Lie-Yamaguti algebra homomorphism as an ideal of the domain. -/
def ker (f : Hom LY₁ LY₂) : Ideal LY₁ := Ideal.comap f ⊥

/-- The underlying submodule of `f.ker` is the linear kernel of `f`. -/
@[simp] theorem ker_toSubmodule (f : Hom LY₁ LY₂) :
    f.ker.toSubmodule = LinearMap.ker f.toLinearMap := by
  rw [ker, Ideal.comap_toSubmodule, Ideal.bot_toSubmodule, Submodule.comap_bot]

/-- Membership in `f.ker` is equivalent to `f x = 0`. -/
@[simp, grind =] theorem mem_ker (f : Hom LY₁ LY₂) {x : G₁} : x ∈ f.ker ↔ f x = 0 := by
  rw [← Ideal.mem_toSubmodule, ker_toSubmodule, LinearMap.mem_ker]; rfl

/-- A Lie-Yamaguti homomorphism is injective if and only if its kernel is `⊥`. -/
theorem ker_eq_bot (f : Hom LY₁ LY₂) : f.ker = ⊥ ↔ Function.Injective f := by
  rw [← Ideal.toSubmodule_inj, ker_toSubmodule, Ideal.bot_toSubmodule,
    LinearMap.ker_eq_bot, Hom.coe_toLinearMap]

end Hom

/-! ### 4. Quotient Lie-Yamaguti algebras -/

namespace Ideal

section Quotient

variable {R : Type u} {G : Type v} [CommRing R] [AddCommGroup G] [Module R G]
variable {LY : Algebra R G}

private def quotientBracket (I : Ideal LY) :
    (G ⧸ I.toSubmodule) →ₗ[R] (G ⧸ I.toSubmodule) →ₗ[R] (G ⧸ I.toSubmodule) :=
  let step1 : G →ₗ[R] (G ⧸ I.toSubmodule) →ₗ[R] (G ⧸ I.toSubmodule) :=
    { toFun := fun x ↦
        I.toSubmodule.liftQ (I.toSubmodule.mkQ.comp (LY.bracket x)) fun y hy ↦ by
          rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
            Submodule.Quotient.mk_eq_zero]
          exact I.bracket_mem_right hy
      map_add' := fun _ _ ↦ LinearMap.ext fun q ↦
        Submodule.Quotient.induction_on I.toSubmodule q fun _ ↦ by simp
      map_smul' := fun _ _ ↦ LinearMap.ext fun q ↦
        Submodule.Quotient.induction_on I.toSubmodule q fun _ ↦ by simp }
  I.toSubmodule.liftQ step1 fun x hx ↦ by
    rw [LinearMap.mem_ker]
    refine LinearMap.ext fun q ↦ Submodule.Quotient.induction_on I.toSubmodule q fun y ↦ ?_
    change (Submodule.Quotient.mk (LY.bracket x y) : G ⧸ I.toSubmodule) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    exact I.bracket_mem_left hx

private def quotientTriple (I : Ideal LY) :
    (G ⧸ I.toSubmodule) →ₗ[R] (G ⧸ I.toSubmodule) →ₗ[R]
      (G ⧸ I.toSubmodule) →ₗ[R] (G ⧸ I.toSubmodule) :=
  let step2 (x : G) : G →ₗ[R] (G ⧸ I.toSubmodule) →ₗ[R] (G ⧸ I.toSubmodule) :=
    { toFun := fun y ↦
        I.toSubmodule.liftQ (I.toSubmodule.mkQ.comp (LY.triple x y)) fun z hz ↦ by
          rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
            Submodule.Quotient.mk_eq_zero]
          exact I.triple_mem_right hz
      map_add' := fun _ _ ↦ LinearMap.ext fun q ↦
        Submodule.Quotient.induction_on I.toSubmodule q fun _ ↦ by simp
      map_smul' := fun _ _ ↦ LinearMap.ext fun q ↦
        Submodule.Quotient.induction_on I.toSubmodule q fun _ ↦ by simp }
  let lift2 (x : G) :
      (G ⧸ I.toSubmodule) →ₗ[R] (G ⧸ I.toSubmodule) →ₗ[R] (G ⧸ I.toSubmodule) :=
    I.toSubmodule.liftQ (step2 x) fun y hy ↦ by
      rw [LinearMap.mem_ker]
      refine LinearMap.ext fun q ↦ Submodule.Quotient.induction_on I.toSubmodule q fun z ↦ ?_
      change (Submodule.Quotient.mk (LY.triple x y z) : G ⧸ I.toSubmodule) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      exact I.triple_mem_mid hy
  { toFun := Quotient.lift lift2 fun a b hab ↦ by
      have hsub : a - b ∈ I :=
        (Submodule.Quotient.eq I.toSubmodule).mp (Quotient.sound hab)
      refine LinearMap.ext fun q₂ ↦ LinearMap.ext fun q₃ ↦
        Submodule.Quotient.induction_on I.toSubmodule q₂ fun y ↦
          Submodule.Quotient.induction_on I.toSubmodule q₃ fun z ↦ ?_
      change (Submodule.Quotient.mk (LY.triple a y z) : G ⧸ I.toSubmodule) =
        Submodule.Quotient.mk (LY.triple b y z)
      rw [Submodule.Quotient.eq]
      have h := I.triple_mem_left (y := y) (z := z) hsub
      simpa [map_sub] using h
    map_add' := fun q₁ q₂ ↦
      Submodule.Quotient.induction_on I.toSubmodule q₁ fun a ↦
        Submodule.Quotient.induction_on I.toSubmodule q₂ fun b ↦
          LinearMap.ext fun q₃ ↦ LinearMap.ext fun q₄ ↦
            Submodule.Quotient.induction_on I.toSubmodule q₃ fun c ↦
              Submodule.Quotient.induction_on I.toSubmodule q₄ fun d ↦ by
                change (Submodule.Quotient.mk (LY.triple (a + b) c d) : G ⧸ I.toSubmodule) =
                  Submodule.Quotient.mk (LY.triple a c d) +
                    Submodule.Quotient.mk (LY.triple b c d)
                simp [Submodule.Quotient.mk_add]
    map_smul' := fun r q₁ ↦
      Submodule.Quotient.induction_on I.toSubmodule q₁ fun a ↦
        LinearMap.ext fun q₂ ↦ LinearMap.ext fun q₃ ↦
          Submodule.Quotient.induction_on I.toSubmodule q₂ fun c ↦
            Submodule.Quotient.induction_on I.toSubmodule q₃ fun d ↦ by
              change (Submodule.Quotient.mk (LY.triple (r • a) c d) : G ⧸ I.toSubmodule) =
                r • (Submodule.Quotient.mk (LY.triple a c d) : G ⧸ I.toSubmodule)
              simp [Submodule.Quotient.mk_smul] }

/-- Induced Lie-Yamaguti algebra structure on the quotient module `G ⧸ I.toSubmodule`. -/
def quotientAlgebra (I : Ideal LY) : Algebra R (G ⧸ I.toSubmodule) where
  bracket := quotientBracket I
  triple := quotientTriple I
  bracket_skew x y := by
    induction x using Submodule.Quotient.induction_on with | _ a =>
    induction y using Submodule.Quotient.induction_on with | _ b =>
    exact congrArg (Submodule.Quotient.mk (p := I.toSubmodule)) (LY.bracket_skew a b)
  triple_skew_left x y z := by
    induction x using Submodule.Quotient.induction_on with | _ a =>
    induction y using Submodule.Quotient.induction_on with | _ b =>
    induction z using Submodule.Quotient.induction_on with | _ c =>
    exact congrArg (Submodule.Quotient.mk (p := I.toSubmodule)) (LY.triple_skew_left a b c)
  jacobi_add_triple x y z := by
    induction x using Submodule.Quotient.induction_on with | _ a =>
    induction y using Submodule.Quotient.induction_on with | _ b =>
    induction z using Submodule.Quotient.induction_on with | _ c =>
    exact congrArg (Submodule.Quotient.mk (p := I.toSubmodule)) (LY.jacobi_add_triple a b c)
  triple_bracket_cycle x y z w := by
    induction x using Submodule.Quotient.induction_on with | _ a =>
    induction y using Submodule.Quotient.induction_on with | _ b =>
    induction z using Submodule.Quotient.induction_on with | _ c =>
    induction w using Submodule.Quotient.induction_on with | _ d =>
    exact congrArg (Submodule.Quotient.mk (p := I.toSubmodule)) (LY.triple_bracket_cycle a b c d)
  triple_bracket_right x y u v := by
    induction x using Submodule.Quotient.induction_on with | _ a =>
    induction y using Submodule.Quotient.induction_on with | _ b =>
    induction u using Submodule.Quotient.induction_on with | _ c =>
    induction v using Submodule.Quotient.induction_on with | _ d =>
    exact congrArg (Submodule.Quotient.mk (p := I.toSubmodule)) (LY.triple_bracket_right a b c d)
  triple_triple u v x y z := by
    induction u using Submodule.Quotient.induction_on with | _ a =>
    induction v using Submodule.Quotient.induction_on with | _ b =>
    induction x using Submodule.Quotient.induction_on with | _ c =>
    induction y using Submodule.Quotient.induction_on with | _ d =>
    induction z using Submodule.Quotient.induction_on with | _ e =>
    exact congrArg (Submodule.Quotient.mk (p := I.toSubmodule)) (LY.triple_triple a b c d e)

/-- Evaluating the quotient binary bracket on coset representatives. -/
@[simp] theorem quotientAlgebra_bracket_mk (I : Ideal LY) (x y : G) :
    I.quotientAlgebra.bracket (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) =
      Submodule.Quotient.mk (LY.bracket x y) := by rfl

/-- Evaluating the quotient ternary bracket on coset representatives. -/
@[simp] theorem quotientAlgebra_triple_mk (I : Ideal LY) (x y z : G) :
    I.quotientAlgebra.triple (Submodule.Quotient.mk x) (Submodule.Quotient.mk y)
      (Submodule.Quotient.mk z) = Submodule.Quotient.mk (LY.triple x y z) := by rfl

/-- Canonical quotient homomorphism `LY → I.quotientAlgebra`. -/
def mkQ (I : Ideal LY) : Hom LY I.quotientAlgebra where
  toLinearMap := I.toSubmodule.mkQ
  map_bracket' _ _ := by rfl
  map_triple' _ _ _ := by rfl

/-- The underlying `R`-linear map of `I.mkQ` is `I.toSubmodule.mkQ`. -/
@[simp] theorem toLinearMap_mkQ (I : Ideal LY) :
    (I.mkQ : G →ₗ[R] (G ⧸ I.toSubmodule)) = I.toSubmodule.mkQ := by rfl

/-- Applying `I.mkQ` sends `x` to its coset `Submodule.Quotient.mk x`. -/
@[simp, grind =] theorem mkQ_apply (I : Ideal LY) (x : G) :
    I.mkQ x = Submodule.Quotient.mk x := by rfl

/-- The quotient homomorphism `I.mkQ` is surjective. -/
theorem mkQ_surjective (I : Ideal LY) : Function.Surjective I.mkQ :=
  Submodule.mkQ_surjective I.toSubmodule

/-- The kernel of the quotient homomorphism `I.mkQ` equals `I`. -/
@[simp] theorem ker_mkQ (I : Ideal LY) : I.mkQ.ker = I := by
  ext x
  simp [Submodule.Quotient.mk_eq_zero]

/-- Universal property of the quotient Lie-Yamaguti algebra: any homomorphism `f : Hom LY LY₂`
vanishing on `I` factors uniquely through `I.quotientAlgebra`. -/
def liftQ {G₂ : Type w} [AddCommGroup G₂] [Module R G₂] {LY₂ : Algebra R G₂}
    (I : Ideal LY) (f : Hom LY LY₂) (hf : I ≤ f.ker) : Hom I.quotientAlgebra LY₂ where
  toLinearMap := I.toSubmodule.liftQ f.toLinearMap fun x hx ↦ by simpa using hf hx
  map_bracket' x y := by
    induction x using Submodule.Quotient.induction_on with | _ a =>
    induction y using Submodule.Quotient.induction_on with | _ b =>
    change f (LY.bracket a b) = LY₂.bracket (f a) (f b)
    exact f.map_bracket a b
  map_triple' x y z := by
    induction x using Submodule.Quotient.induction_on with | _ a =>
    induction y using Submodule.Quotient.induction_on with | _ b =>
    induction z using Submodule.Quotient.induction_on with | _ c =>
    change f (LY.triple a b c) = LY₂.triple (f a) (f b) (f c)
    exact f.map_triple a b c

/-- Evaluating `I.liftQ f hf` on a coset representative `Submodule.Quotient.mk x` gives `f x`. -/
@[simp, grind =] theorem liftQ_mk {G₂ : Type w} [AddCommGroup G₂] [Module R G₂] {LY₂ : Algebra R G₂}
    (I : Ideal LY) (f : Hom LY LY₂) (hf : I ≤ f.ker) (x : G) :
    I.liftQ f hf (Submodule.Quotient.mk x) = f x := by rfl

/-- Composing `I.liftQ f hf` with `I.mkQ` recovers `f`. -/
@[simp] theorem liftQ_comp_mkQ {G₂ : Type w} [AddCommGroup G₂] [Module R G₂] {LY₂ : Algebra R G₂}
    (I : Ideal LY) (f : Hom LY LY₂) (hf : I ≤ f.ker) :
    (I.liftQ f hf).comp I.mkQ = f := by
  ext x; simp [Hom.comp_apply]

/-- Uniqueness in the universal property of `I.quotientAlgebra`. -/
theorem liftQ_unique {G₂ : Type w} [AddCommGroup G₂] [Module R G₂] {LY₂ : Algebra R G₂}
    (I : Ideal LY) (f : Hom LY LY₂) (hf : I ≤ f.ker) (g : Hom I.quotientAlgebra LY₂)
    (hg : g.comp I.mkQ = f) : g = I.liftQ f hf := by
  ext q
  induction q using Submodule.Quotient.induction_on with | _ x =>
  rw [liftQ_mk, ← hg, Hom.comp_apply, mkQ_apply]

end Quotient

end Ideal

/-! ### 5. Center, derived ideal, and abelianization quotient -/

namespace Algebra

section CenterAndDerived

variable {R : Type u} {G : Type v} [CommRing R] [AddCommGroup G] [Module R G]

/-- The *center* `Z(LY)` of a Lie-Yamaguti algebra `LY`, consisting of all elements annihilating
binary brackets and both outer slots (hence all slots) of the ternary bracket, bundled as an ideal
of `LY`. -/
def center (LY : Algebra R G) : Ideal LY where
  toSubmodule :=
    { carrier := {x : G |
        (∀ y : G, LY.bracket x y = 0) ∧
        (∀ y z : G, LY.triple x y z = 0) ∧
        (∀ y z : G, LY.triple y z x = 0)}
      zero_mem' := ⟨fun _ ↦ by simp, fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩
      add_mem' := fun hx hy ↦
        ⟨fun b ↦ by simp [hx.1 b, hy.1 b],
         fun b c ↦ by simp [hx.2.1 b c, hy.2.1 b c],
         fun a b ↦ by simp [hx.2.2 a b, hy.2.2 a b]⟩
      smul_mem' := fun r x hx ↦
        ⟨fun b ↦ by simp [hx.1 b],
         fun b c ↦ by simp [hx.2.1 b c],
         fun a b ↦ by simp [hx.2.2 a b]⟩ }
  bracket_mem_left' {x y} hx := by
    rw [hx.1 y]; exact ⟨fun _ ↦ by simp, fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩
  triple_mem_left' {x y z} hx := by
    rw [hx.2.1 y z]; exact ⟨fun _ ↦ by simp, fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩
  triple_mem_right' {x y z} hz := by
    rw [hz.2.2 x y]; exact ⟨fun _ ↦ by simp, fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩

/-- Definitional membership characterization for `Algebra.center`. -/
theorem center_def (LY : Algebra R G) (x : G) :
    x ∈ LY.center ↔
      (∀ y : G, LY.bracket x y = 0) ∧
      (∀ y z : G, LY.triple x y z = 0) ∧
      (∀ y z : G, LY.triple y z x = 0) :=
  Iff.rfl

/-- Membership characterization for `Algebra.center`. -/
@[simp, grind =] theorem mem_center_iff (LY : Algebra R G) {x : G} :
    x ∈ LY.center ↔
      (∀ y : G, LY.bracket x y = 0) ∧
      (∀ y z : G, LY.triple x y z = 0) ∧
      (∀ y z : G, LY.triple y z x = 0) :=
  Iff.rfl

/-- Central elements annihilate the left slot of the binary bracket. -/
theorem bracket_eq_zero_of_mem_center (LY : Algebra R G) {x : G} (hx : x ∈ LY.center) (y : G) :
    LY.bracket x y = 0 := hx.1 y

/-- Central elements annihilate the right slot of the binary bracket. -/
theorem bracket_eq_zero_right_of_mem_center (LY : Algebra R G) {x : G} (hx : x ∈ LY.center)
    (y : G) : LY.bracket y x = 0 := by
  rw [LY.bracket_skew y x, hx.1 y, neg_zero]

/-- Central elements annihilate the first slot of the ternary bracket. -/
theorem triple_eq_zero_left_of_mem_center (LY : Algebra R G) {x : G} (hx : x ∈ LY.center)
    (y z : G) : LY.triple x y z = 0 := hx.2.1 y z

/-- Central elements annihilate the middle slot of the ternary bracket. -/
theorem triple_eq_zero_mid_of_mem_center (LY : Algebra R G) {x : G} (hx : x ∈ LY.center)
    (y z : G) : LY.triple y x z = 0 := by
  rw [LY.triple_skew_left y x z, hx.2.1 y z, neg_zero]

/-- Central elements annihilate the third slot of the ternary bracket. -/
theorem triple_eq_zero_right_of_mem_center (LY : Algebra R G) {x : G} (hx : x ∈ LY.center)
    (y z : G) : LY.triple y z x = 0 := hx.2.2 y z

/-- The *derived ideal* of a Lie-Yamaguti algebra `LY`, generated as an `R`-submodule by all binary
brackets `LY.bracket x y` and all ternary brackets `LY.triple x y z`. -/
def derived (LY : Algebra R G) : Ideal LY where
  toSubmodule :=
    Submodule.span R (Set.range fun p : G × G ↦ LY.bracket p.1 p.2) ⊔
      Submodule.span R (Set.range fun p : G × G × G ↦ LY.triple p.1 p.2.1 p.2.2)
  bracket_mem_left' {x y} _ := Submodule.mem_sup_left (Submodule.subset_span ⟨(x, y), rfl⟩)
  triple_mem_left' {x y z} _ := Submodule.mem_sup_right (Submodule.subset_span ⟨(x, y, z), rfl⟩)
  triple_mem_right' {x y z} _ := Submodule.mem_sup_right (Submodule.subset_span ⟨(x, y, z), rfl⟩)

/-- Underlying submodule of `LY.derived`. -/
@[simp] theorem derived_toSubmodule (LY : Algebra R G) :
    LY.derived.toSubmodule =
      Submodule.span R (Set.range fun p : G × G ↦ LY.bracket p.1 p.2) ⊔
        Submodule.span R (Set.range fun p : G × G × G ↦ LY.triple p.1 p.2.1 p.2.2) := by rfl

/-- Every binary bracket lies in the derived ideal. -/
theorem bracket_mem_derived (LY : Algebra R G) (x y : G) : LY.bracket x y ∈ LY.derived :=
  Submodule.mem_sup_left (Submodule.subset_span ⟨(x, y), rfl⟩)

/-- Every ternary bracket lies in the derived ideal. -/
theorem triple_mem_derived (LY : Algebra R G) (x y z : G) : LY.triple x y z ∈ LY.derived :=
  Submodule.mem_sup_right (Submodule.subset_span ⟨(x, y, z), rfl⟩)

/-- An ideal `I` contains the derived ideal `LY.derived` if and only if `I` contains every binary
bracket and every ternary bracket. -/
theorem derived_le_iff (LY : Algebra R G) (I : Ideal LY) :
    LY.derived ≤ I ↔
      (∀ x y : G, LY.bracket x y ∈ I) ∧ (∀ x y z : G, LY.triple x y z ∈ I) := by
  rw [← Ideal.toSubmodule_le_toSubmodule, derived_toSubmodule, sup_le_iff,
    Submodule.span_le, Submodule.span_le, Set.range_subset_iff, Set.range_subset_iff]
  exact ⟨fun ⟨hb, ht⟩ ↦ ⟨fun x y ↦ hb (x, y), fun x y z ↦ ht (x, y, z)⟩,
    fun ⟨hb, ht⟩ ↦ ⟨fun p ↦ hb p.1 p.2, fun p ↦ ht p.1 p.2.1 p.2.2⟩⟩

/-- A Lie-Yamaguti algebra is abelian if and only if its center equals `⊤`. -/
theorem isAbelian_iff_center_eq_top (LY : Algebra R G) : LY.IsAbelian ↔ LY.center = ⊤ := by
  rw [isAbelian_iff, Ideal.ext_iff]
  refine ⟨fun ⟨h₁, h₂⟩ x ↦ ?_, fun h ↦ ?_⟩
  · simp [mem_center_iff, h₁ x, h₂ x, h₂]
  · exact ⟨fun x y ↦ ((h x).mpr (Ideal.mem_top x)).1 y,
      fun x y z ↦ ((h x).mpr (Ideal.mem_top x)).2.1 y z⟩

/-- A Lie-Yamaguti algebra is abelian if and only if its derived ideal equals `⊥`. -/
theorem isAbelian_iff_derived_eq_bot (LY : Algebra R G) : LY.IsAbelian ↔ LY.derived = ⊥ := by
  rw [isAbelian_iff, ← Ideal.toSubmodule_inj, derived_toSubmodule, Ideal.bot_toSubmodule,
    sup_eq_bot_iff, Submodule.span_eq_bot, Submodule.span_eq_bot,
    Set.forall_mem_range, Set.forall_mem_range]
  exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨fun p ↦ h₁ p.1 p.2, fun p ↦ h₂ p.1 p.2.1 p.2.2⟩,
    fun ⟨h₁, h₂⟩ ↦ ⟨fun x y ↦ h₁ (x, y), fun x y z ↦ h₂ (x, y, z)⟩⟩

/-- The quotient `I.quotientAlgebra` is abelian if and only if `I` contains `LY.derived`. -/
theorem isAbelian_quotient_iff (LY : Algebra R G) (I : Ideal LY) :
    I.quotientAlgebra.IsAbelian ↔ LY.derived ≤ I := by
  rw [isAbelian_iff, derived_le_iff]
  constructor
  · rintro ⟨hb, ht⟩
    refine ⟨fun x y ↦ ?_, fun x y z ↦ ?_⟩
    · rw [← Ideal.mem_toSubmodule, ← Submodule.Quotient.mk_eq_zero,
        ← I.quotientAlgebra_bracket_mk]
      exact hb _ _
    · rw [← Ideal.mem_toSubmodule, ← Submodule.Quotient.mk_eq_zero,
        ← I.quotientAlgebra_triple_mk]
      exact ht _ _ _
  · rintro ⟨hb, ht⟩
    constructor
    · intro x y
      induction x using Submodule.Quotient.induction_on with | _ a =>
      induction y using Submodule.Quotient.induction_on with | _ b =>
      rw [I.quotientAlgebra_bracket_mk, Submodule.Quotient.mk_eq_zero]
      exact hb a b
    · intro x y z
      induction x using Submodule.Quotient.induction_on with | _ a =>
      induction y using Submodule.Quotient.induction_on with | _ b =>
      induction z using Submodule.Quotient.induction_on with | _ c =>
      rw [I.quotientAlgebra_triple_mk, Submodule.Quotient.mk_eq_zero]
      exact ht a b c

/-- The abelianization quotient `LY.derived.quotientAlgebra` is always abelian. -/
theorem isAbelian_quotient_derived (LY : Algebra R G) :
    LY.derived.quotientAlgebra.IsAbelian :=
  (LY.isAbelian_quotient_iff LY.derived).mpr le_rfl

end CenterAndDerived

end Algebra

end LieYamaguti
