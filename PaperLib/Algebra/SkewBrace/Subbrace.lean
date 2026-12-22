module

public import PaperLib.Algebra.SkewBrace.Basic
public import PaperLib.GroupTheory.Finite.Hall.Basic

import Mathlib.GroupTheory.Perm.Fin

/-!
# Subbraces, Left Ideals, Ideals, Quotients, Isomorphism Theorems, and Hall $\pi$-Subbraces

This module develops subbraces, left ideals, strong left ideals, ideals, quotient skew left braces,
the four isomorphism theorems, and Hall $\pi$-subbraces / Sylow $p$-subbraces for skew left braces.

## Main declarations

- `PaperLib.SkewLeftBrace.Subbrace`, `PaperLib.SkewLeftBrace.Subbrace.closure`,
  `PaperLib.SkewLeftBrace.Subbrace.subtype`, `PaperLib.SkewLeftBrace.Subbrace.IsLeftIdeal`,
  `PaperLib.SkewLeftBrace.Subbrace.IsStrongLeftIdeal`, `PaperLib.SkewLeftBrace.Subbrace.IsIdeal`,
  `PaperLib.SkewLeftBrace.Subbrace.ofLambdaInvariant`,
  `PaperLib.SkewLeftBrace.Subbrace.ofCharacteristicAddSubgroup`,
  `PaperLib.SkewLeftBrace.Subbrace.coset_add_eq_mul`,
  `PaperLib.SkewLeftBrace.Subbrace.isIdeal_iff_exists_ker`,
  `PaperLib.SkewLeftBrace.Subbrace.quotientOrderIso`.
- `PaperLib.SkewLeftBrace.Ideal`, `PaperLib.SkewLeftBrace.Ideal.closure`,
  `PaperLib.SkewLeftBrace.Ideal.coe_sup_add`, `PaperLib.SkewLeftBrace.Ideal.coe_sup_mul`,
  `PaperLib.SkewLeftBrace.Ideal.instIsModularLatticeIdeal`,
  `PaperLib.SkewLeftBrace.Ideal.isIdeal_map_of_characteristic`,
  `PaperLib.SkewLeftBrace.Ideal.mapOfCharacteristic`.
- `PaperLib.SkewLeftBrace.instSkewLeftBraceQuotient`, `PaperLib.SkewLeftBrace.Ideal.Quotient.mk`,
  `PaperLib.SkewLeftBrace.Ideal.Quotient.lift`, `PaperLib.SkewLeftBrace.Ideal.quotientMulEquiv`,
  `PaperLib.SkewLeftBraceHom.ker`, `PaperLib.SkewLeftBraceHom.range`,
  `PaperLib.SkewLeftBrace.Ideal.comap`, `PaperLib.SkewLeftBrace.Ideal.map`,
  `PaperLib.SkewLeftBraceHom.quotientKerEquivRange`,
  `PaperLib.SkewLeftBraceHom.quotientKerEquivOfSurjective`,
  `PaperLib.SkewLeftBrace.Subbrace.quotientInfEquivSupQuotient`,
  `PaperLib.SkewLeftBrace.Ideal.quotientInfEquivSupQuotient`,
  `PaperLib.SkewLeftBrace.Ideal.quotientQuotientEquivQuotient`,
  `PaperLib.SkewLeftBrace.Ideal.quotientOrderIso`.
- `PaperLib.SkewLeftBrace.Subbrace.index`, `PaperLib.SkewLeftBrace.Subbrace.addIndex_eq_index`,
  `PaperLib.SkewLeftBrace.Subbrace.IsPiSubbrace`,
  `PaperLib.SkewLeftBrace.Subbrace.IsHallPiSubbrace`,
  `PaperLib.SkewLeftBrace.Subbrace.IsSylowSubbrace`, `PaperLib.SkewLeftBrace.Ideal.IsPiIdeal`,
  `PaperLib.SkewLeftBrace.Ideal.IsHallPiIdeal`.
- `PaperLib.SkewLeftBrace.exists_nontrivial_subbrace_not_leftIdeal`,
  `PaperLib.SkewLeftBrace.exists_nontrivial_strongLeftIdeal_not_ideal`,
  `PaperLib.SkewLeftBrace.exists_nontrivial_leftIdeal_not_strongLeftIdeal`,
  `PaperLib.SkewLeftBrace.exists_nontrivial_ideal_hallPiIdeal`.

## References

* Nishant, *Extensions and Well's type exact sequence of skew braces*, arXiv:2112.10343 (2021)
  (source licensed under CC BY 4.0).
-/

public section

open scoped Pointwise

namespace PaperLib

open _root_.SkewLeftBrace

namespace SkewLeftBrace

/-! ### 1. Subbraces and Complete Lattice Structure -/

/-- A **subbrace** of a skew left brace $A$ is a subset closed under both $(0, +, -)$ and
$(1, \cdot, {}^{-1})$. -/
structure Subbrace (A : Type*) [SkewLeftBrace A] where
  /-- Underlying carrier set of the subbrace. -/
  carrier : Set A
  /-- Additive identity belongs to the subbrace. -/
  zero_mem' : (0 : A) ∈ carrier
  /-- Closure under addition. -/
  add_mem' : ∀ {a b : A}, a ∈ carrier → b ∈ carrier → a + b ∈ carrier
  /-- Closure under additive negation. -/
  neg_mem' : ∀ {a : A}, a ∈ carrier → -a ∈ carrier
  /-- Closure under multiplication. -/
  mul_mem' : ∀ {a b : A}, a ∈ carrier → b ∈ carrier → a * b ∈ carrier
  /-- Closure under multiplicative inversion. -/
  inv_mem' : ∀ {a : A}, a ∈ carrier → a⁻¹ ∈ carrier

namespace Subbrace

variable {A : Type*} [SkewLeftBrace A]

/-- `SetLike` instance for subbraces of $A$. -/
instance instSetLikeSubbrace : SetLike (Subbrace A) A where
  coe S := S.carrier
  coe_injective S T h := by cases S; cases T; congr

/-- Inclusion partial order on `Subbrace A`. -/
instance instPartialOrderSubbrace : PartialOrder (Subbrace A) :=
  PartialOrder.ofSetLike (Subbrace A)
@[ext] theorem ext {S T : Subbrace A} (h : ∀ a : A, a ∈ S ↔ a ∈ T) : S = T := SetLike.ext h

/-- Underlying additive subgroup `S.toAddSubgroup : AddSubgroup A`. -/
@[expose] def toAddSubgroup (S : Subbrace A) : AddSubgroup A :=
  ⟨⟨⟨S.carrier, S.add_mem'⟩, S.zero_mem'⟩, S.neg_mem'⟩

/-- Underlying multiplicative subgroup `S.toSubgroup : Subgroup A`. -/
@[expose] def toSubgroup (S : Subbrace A) : Subgroup A :=
  ⟨⟨⟨S.carrier, S.mul_mem'⟩, (one_eq_zero (A := A)).symm ▸ S.zero_mem'⟩, S.inv_mem'⟩

/-- `AddSubgroupClass` instance for subbraces of $A$. -/
instance instAddSubgroupClassSubbrace : AddSubgroupClass (Subbrace A) A where
  zero_mem S := S.zero_mem'; add_mem {S} := S.add_mem'; neg_mem {S} := S.neg_mem'

/-- `SubgroupClass` instance for subbraces of $A$. -/
instance instSubgroupClassSubbrace : SubgroupClass (Subbrace A) A where
  one_mem S := S.toSubgroup.one_mem; mul_mem {S} := S.mul_mem'; inv_mem {S} := S.inv_mem'
@[simp, grind =] theorem mem_toAddSubgroup (S : Subbrace A) {a : A} :
    a ∈ S.toAddSubgroup ↔ a ∈ S := Iff.rfl
@[simp, grind =] theorem coe_toAddSubgroup (S : Subbrace A) :
    (S.toAddSubgroup : Set A) = (S : Set A) := rfl
@[simp, grind =] theorem mem_toSubgroup (S : Subbrace A) {a : A} :
    a ∈ S.toSubgroup ↔ a ∈ S := Iff.rfl
@[simp, grind =] theorem coe_toSubgroup (S : Subbrace A) :
    (S.toSubgroup : Set A) = (S : Set A) := rfl
theorem toAddSubgroup_injective : Function.Injective (toAddSubgroup : Subbrace A → AddSubgroup A) :=
  fun _ _ h ↦ ext fun a ↦ SetLike.ext_iff.mp h a
theorem toSubgroup_injective : Function.Injective (toSubgroup : Subbrace A → Subgroup A) :=
  fun _ _ h ↦ ext fun a ↦ SetLike.ext_iff.mp h a
theorem lambdaFun_mem {S : Subbrace A} {x y : A} (hx : x ∈ S) (hy : y ∈ S) : lambdaFun x y ∈ S :=
  lambdaFun_apply x y ▸ S.add_mem' (S.neg_mem' hx) (S.mul_mem' hx hy)
theorem star_mem {S : Subbrace A} {x y : A} (hx : x ∈ S) (hy : y ∈ S) : star x y ∈ S :=
  star_eq_lambdaFun_sub x y ▸ sub_mem (lambdaFun_mem hx hy) hy

/-- Every subbrace `S : Subbrace A` inherits a canonical `SkewLeftBrace` instance on `↥S`. -/
instance instSkewLeftBraceSubtype (S : Subbrace A) : SkewLeftBrace S where
  mul_add x y z := Subtype.ext (_root_.SkewLeftBrace.mul_add x.val y.val z.val)

/-- Canonical injective skew left brace homomorphism `S → A`. -/
@[expose] def subtype (S : Subbrace A) : SkewLeftBraceHom S A where
  toFun := Subtype.val; map_zero' := rfl; map_add' _ _ := rfl; map_one' := rfl; map_mul' _ _ := rfl
@[simp, grind =] theorem subtype_apply (S : Subbrace A) (x : S) : S.subtype x = x.val := rfl
theorem subtype_injective (S : Subbrace A) : Function.Injective S.subtype := Subtype.coe_injective

/-- Trivial subbrace `{0}` of $A$. -/
instance instBotSubbrace : Bot (Subbrace A) where
  bot :=
    { carrier := {(0 : A)}, zero_mem' := Set.mem_singleton (0 : A)
      add_mem' := fun hx hy ↦ by
        rw [Set.mem_singleton_iff.mp hx, Set.mem_singleton_iff.mp hy, add_zero]; rfl
      neg_mem' := fun hx ↦ by rw [Set.mem_singleton_iff.mp hx, neg_zero]; rfl
      mul_mem' := fun hx hy ↦ by
        rw [Set.mem_singleton_iff.mp hx, Set.mem_singleton_iff.mp hy,
          _root_.SkewLeftBrace.mul_zero]; rfl
      inv_mem' := fun hx ↦ by
        rw [Set.mem_singleton_iff.mp hx, ← one_eq_zero, inv_one, one_eq_zero]; rfl }

/-- Improper subbrace `Set.univ` of $A$. -/
instance instTopSubbrace : Top (Subbrace A) where
  top := ⟨Set.univ, Set.mem_univ 0, fun _ _ ↦ Set.mem_univ _, fun _ ↦ Set.mem_univ _,
    fun _ _ ↦ Set.mem_univ _, fun _ ↦ Set.mem_univ _⟩

/-- Binary intersection of subbraces. -/
instance instInfSubbrace : Min (Subbrace A) where
  min S T := ⟨S ∩ T, ⟨S.zero_mem', T.zero_mem'⟩,
    fun hx hy ↦ ⟨S.add_mem' hx.1 hy.1, T.add_mem' hx.2 hy.2⟩,
    fun hx ↦ ⟨S.neg_mem' hx.1, T.neg_mem' hx.2⟩,
    fun hx hy ↦ ⟨S.mul_mem' hx.1 hy.1, T.mul_mem' hx.2 hy.2⟩,
    fun hx ↦ ⟨S.inv_mem' hx.1, T.inv_mem' hx.2⟩⟩

/-- Arbitrary intersection of subbraces. -/
instance instInfSetSubbrace : InfSet (Subbrace A) where
  sInf 𝒮 :=
    { carrier := ⋂ S ∈ 𝒮, (S : Set A)
      zero_mem' := Set.mem_iInter₂.mpr fun S _ ↦ S.zero_mem'
      add_mem' := fun hx hy ↦ Set.mem_iInter₂.mpr fun S hS ↦
        S.add_mem' (Set.mem_iInter₂.mp hx S hS) (Set.mem_iInter₂.mp hy S hS)
      neg_mem' := fun hx ↦ Set.mem_iInter₂.mpr fun S hS ↦ S.neg_mem' (Set.mem_iInter₂.mp hx S hS)
      mul_mem' := fun hx hy ↦ Set.mem_iInter₂.mpr fun S hS ↦
        S.mul_mem' (Set.mem_iInter₂.mp hx S hS) (Set.mem_iInter₂.mp hy S hS)
      inv_mem' := fun hx ↦ Set.mem_iInter₂.mpr fun S hS ↦ S.inv_mem' (Set.mem_iInter₂.mp hx S hS) }

/-- Default inhabited instance on `Subbrace A` given by `⊥`. -/
instance instInhabitedSubbrace : Inhabited (Subbrace A) where default := ⊥
@[simp, grind =] theorem mem_bot {a : A} : a ∈ (⊥ : Subbrace A) ↔ a = 0 := Set.mem_singleton_iff
@[simp] theorem mem_top (a : A) : a ∈ (⊤ : Subbrace A) := Set.mem_univ a
@[simp, grind =] theorem mem_inf {S T : Subbrace A} {a : A} : a ∈ S ⊓ T ↔ a ∈ S ∧ a ∈ T := Iff.rfl
@[simp, grind =] theorem mem_sInf {𝒮 : Set (Subbrace A)} {a : A} :
    a ∈ sInf 𝒮 ↔ ∀ S ∈ 𝒮, a ∈ S := Set.mem_iInter₂
@[simp, grind =] theorem toAddSubgroup_bot : (⊥ : Subbrace A).toAddSubgroup = ⊥ :=
  SetLike.ext fun _ ↦ mem_bot
@[simp, grind =] theorem toAddSubgroup_top : (⊤ : Subbrace A).toAddSubgroup = ⊤ := rfl
@[simp, grind =] theorem toAddSubgroup_inf (S T : Subbrace A) :
    (S ⊓ T).toAddSubgroup = S.toAddSubgroup ⊓ T.toAddSubgroup := rfl
@[simp, grind =] theorem toSubgroup_bot : (⊥ : Subbrace A).toSubgroup = ⊥ :=
  SetLike.ext fun a ↦ by simp [one_eq_zero]
@[simp, grind =] theorem toSubgroup_top : (⊤ : Subbrace A).toSubgroup = ⊤ := rfl
@[simp, grind =] theorem toSubgroup_inf (S T : Subbrace A) :
    (S ⊓ T).toSubgroup = S.toSubgroup ⊓ T.toSubgroup := rfl

/-- Complete lattice structure on `Subbrace A`. -/
instance instCompleteLatticeSubbrace : CompleteLattice (Subbrace A) :=
  { completeLatticeOfInf (Subbrace A) fun _ ↦
      ⟨fun _ hS _ ha ↦ mem_sInf.mp ha _ hS, fun _ hT _ ha ↦ mem_sInf.mpr fun _ hS ↦ hT hS ha⟩ with
    bot := ⊥, bot_le := fun S _ hx ↦ (mem_bot.mp hx).symm ▸ S.zero_mem'
    top := ⊤, le_top := fun _ _ _ ↦ Set.mem_univ _
    inf := (· ⊓ ·), le_inf := fun _ _ _ h1 h2 _ hx ↦ ⟨h1 hx, h2 hx⟩
    inf_le_left := fun _ _ _ hx ↦ hx.1, inf_le_right := fun _ _ _ hx ↦ hx.2 }

/-- The **subbrace closure** `Subbrace.closure X` of a subset $X \subseteq A$. -/
@[expose] def closure (X : Set A) : Subbrace A := sInf {S : Subbrace A | X ⊆ S}
theorem closure_def (X : Set A) : closure X = sInf {S : Subbrace A | X ⊆ S} := rfl
theorem subset_closure {X : Set A} : X ⊆ closure X := fun _ hx ↦ mem_sInf.mpr fun _ hS ↦ hS hx
@[simp, grind =] theorem closure_le {X : Set A} {S : Subbrace A} : closure X ≤ S ↔ X ⊆ S :=
  ⟨fun h ↦ subset_closure.trans h, fun h ↦ sInf_le (s := {T : Subbrace A | X ⊆ T}) h⟩
theorem closure_mono {X Y : Set A} (h : X ⊆ Y) : closure X ≤ closure Y :=
  closure_le.mpr (h.trans subset_closure)

/-- Image of a subbrace `S : Subbrace A` under `f : SkewLeftBraceHom A B`. -/
@[expose] def map {B : Type*} [SkewLeftBrace B] (f : SkewLeftBraceHom A B) (S : Subbrace A) :
    Subbrace B where
  carrier := f '' S
  zero_mem' := ⟨0, S.zero_mem', f.map_zero⟩
  add_mem' := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩; exact ⟨x + y, S.add_mem' hx hy, f.map_add x y⟩
  neg_mem' := by rintro _ ⟨x, hx, rfl⟩; exact ⟨-x, S.neg_mem' hx, f.map_neg x⟩
  mul_mem' := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩; exact ⟨x * y, S.mul_mem' hx hy, f.map_mul x y⟩
  inv_mem' := by rintro _ ⟨x, hx, rfl⟩; exact ⟨x⁻¹, S.inv_mem' hx, f.map_inv x⟩
@[simp, grind =] theorem mem_map {B : Type*} [SkewLeftBrace B] {f : SkewLeftBraceHom A B}
    {S : Subbrace A} {b : B} : b ∈ S.map f ↔ ∃ a ∈ S, f a = b := Iff.rfl

/-- Preimage of a subbrace `T : Subbrace B` along `f : SkewLeftBraceHom A B`. -/
@[expose] def comap {B : Type*} [SkewLeftBrace B] (f : SkewLeftBraceHom A B) (T : Subbrace B) :
    Subbrace A where
  carrier := f ⁻¹' T
  zero_mem' := (f.map_zero.symm ▸ T.zero_mem' : f 0 ∈ T)
  add_mem' ha hb := (f.map_add _ _ ▸ T.add_mem' ha hb : f (_ + _) ∈ T)
  neg_mem' ha := (f.map_neg _ ▸ T.neg_mem' ha : f (-_) ∈ T)
  mul_mem' ha hb := (f.map_mul _ _ ▸ T.mul_mem' ha hb : f (_ * _) ∈ T)
  inv_mem' ha := (f.map_inv _ ▸ T.inv_mem' ha : f (_⁻¹) ∈ T)
@[simp, grind =] theorem mem_comap {B : Type*} [SkewLeftBrace B] {f : SkewLeftBraceHom A B}
    {T : Subbrace B} {a : A} : a ∈ T.comap f ↔ f a ∈ T := Iff.rfl

/-! ### 2. Left Ideals, Strong Left Ideals, and Ideals -/

/-- A subbrace $S$ of $A$ is a **left ideal** if $\lambda_a(x) \in S$ for all $a \in A, x \in S$. -/
@[expose] def IsLeftIdeal (S : Subbrace A) : Prop := ∀ a : A, ∀ x ∈ S, lambdaFun a x ∈ S
theorem isLeftIdeal_def (S : Subbrace A) :
    S.IsLeftIdeal = (∀ a : A, ∀ x ∈ S, lambdaFun a x ∈ S) := rfl
@[grind =] theorem isLeftIdeal_iff (S : Subbrace A) :
    S.IsLeftIdeal ↔ ∀ a : A, ∀ x ∈ S, lambdaFun a x ∈ S := Iff.rfl

/-- $S$ is a left ideal of $A$ if and only if $A \ast S \le S_+$. -/
theorem isLeftIdeal_iff_starSubgroup_le (S : Subbrace A) :
    S.IsLeftIdeal ↔ starSubgroup (Set.univ : Set A) S ≤ S.toAddSubgroup := by
  rw [isLeftIdeal_iff, starSubgroup_le_iff]
  refine ⟨fun h a _ x hx ↦ ?_, fun h a x hx ↦ ?_⟩
  · rw [mem_toAddSubgroup, star_eq_lambdaFun_sub]; exact S.toAddSubgroup.sub_mem (h a x hx) hx
  · exact lambdaFun_eq_star_add a x ▸ S.add_mem' (h a (Set.mem_univ a) x hx) hx

/-- Construct a subbrace of $A$ from a $\lambda$-invariant additive subgroup $L \le (A, +)$. -/
@[expose] def ofLambdaInvariant (L : AddSubgroup A)
    (hL : ∀ a : A, ∀ x ∈ L, lambdaFun a x ∈ L) : Subbrace A where
  carrier := L; zero_mem' := L.zero_mem; add_mem' := L.add_mem; neg_mem' := L.neg_mem
  mul_mem' {x y} hx hy := (mul_eq_add_lambdaFun x y).symm ▸ L.add_mem hx (hL x y hy)
  inv_mem' {x} hx := (inv_eq_lambdaFun_inv_neg x).symm ▸ hL x⁻¹ (-x) (L.neg_mem hx)
@[simp, grind =] theorem mem_ofLambdaInvariant (L : AddSubgroup A)
    (hL : ∀ a : A, ∀ x ∈ L, lambdaFun a x ∈ L) {x : A} :
    x ∈ ofLambdaInvariant L hL ↔ x ∈ L := Iff.rfl
@[simp, grind =] theorem toAddSubgroup_ofLambdaInvariant (L : AddSubgroup A)
    (hL : ∀ a : A, ∀ x ∈ L, lambdaFun a x ∈ L) : (ofLambdaInvariant L hL).toAddSubgroup = L := rfl
theorem isLeftIdeal_ofLambdaInvariant (L : AddSubgroup A)
    (hL : ∀ a : A, ∀ x ∈ L, lambdaFun a x ∈ L) : (ofLambdaInvariant L hL).IsLeftIdeal :=
  fun a _ hx ↦ hL a _ hx

/-- A subbrace $S$ of $A$ is a **strong left ideal** if it is a left ideal and
$S_+ \trianglelefteq (A, +)$. -/
@[expose] def IsStrongLeftIdeal (S : Subbrace A) : Prop :=
  S.IsLeftIdeal ∧ S.toAddSubgroup.Normal
theorem isStrongLeftIdeal_def (S : Subbrace A) :
    S.IsStrongLeftIdeal = (S.IsLeftIdeal ∧ S.toAddSubgroup.Normal) := rfl
@[grind =] theorem isStrongLeftIdeal_iff (S : Subbrace A) :
    S.IsStrongLeftIdeal ↔ S.IsLeftIdeal ∧ S.toAddSubgroup.Normal := Iff.rfl
theorem IsStrongLeftIdeal.isLeftIdeal {S : Subbrace A} (hS : S.IsStrongLeftIdeal) :
    S.IsLeftIdeal := hS.1
theorem IsStrongLeftIdeal.addNormal {S : Subbrace A} (hS : S.IsStrongLeftIdeal) :
    S.toAddSubgroup.Normal := hS.2

/-- Every characteristic additive subgroup $L \le (A, +)$ forms a subbrace. -/
@[expose] def ofCharacteristicAddSubgroup (L : AddSubgroup A) [hL : L.Characteristic] :
    Subbrace A :=
  ofLambdaInvariant L fun a x hx ↦ (SetLike.ext_iff.mp (hL.fixed (lambdaAddAut a)) x).mpr hx
@[simp, grind =] theorem mem_ofCharacteristicAddSubgroup (L : AddSubgroup A) [L.Characteristic]
    {x : A} : x ∈ ofCharacteristicAddSubgroup L ↔ x ∈ L := Iff.rfl
@[simp, grind =] theorem toAddSubgroup_ofCharacteristicAddSubgroup (L : AddSubgroup A)
    [L.Characteristic] : (ofCharacteristicAddSubgroup L).toAddSubgroup = L := rfl

/-- Every characteristic additive subgroup of $(A, +)$ defines a strong left ideal of $A$. -/
theorem isStrongLeftIdeal_ofCharacteristicAddSubgroup (L : AddSubgroup A) [L.Characteristic] :
    (ofCharacteristicAddSubgroup L).IsStrongLeftIdeal :=
  ⟨isLeftIdeal_ofLambdaInvariant L _, AddSubgroup.normal_of_characteristic (H := L)⟩

/-- A subbrace $S$ of $A$ is an **(two-sided) ideal** if it is a strong left ideal and
$S_\times \trianglelefteq (A, \cdot)$. -/
@[expose] def IsIdeal (S : Subbrace A) : Prop := S.IsStrongLeftIdeal ∧ S.toSubgroup.Normal
theorem isIdeal_def (S : Subbrace A) :
    S.IsIdeal = (S.IsStrongLeftIdeal ∧ S.toSubgroup.Normal) := rfl
@[grind =] theorem isIdeal_iff (S : Subbrace A) :
    S.IsIdeal ↔ S.IsStrongLeftIdeal ∧ S.toSubgroup.Normal := Iff.rfl

/-- A strong left ideal $S$ is an ideal if and only if $S \ast A \le S_+$. -/
theorem isIdeal_iff_starSubgroup_le (S : Subbrace A) :
    S.IsIdeal ↔ S.IsStrongLeftIdeal ∧ starSubgroup (S : Set A) Set.univ ≤ S.toAddSubgroup := by
  rw [isIdeal_iff, starSubgroup_le_iff]
  refine and_congr_right fun hstrong ↦ ?_
  have haddNorm := hstrong.addNormal
  constructor
  · intro hmulNorm u hu a _
    have hconj : a⁻¹ * u * a⁻¹⁻¹ ∈ S := hmulNorm.conj_mem u hu a⁻¹
    have hstar := star_inv_eq_neg_add_lambdaFun_inv_conj a⁻¹ u
    rw [inv_inv] at hconj hstar; rw [mem_toAddSubgroup, hstar]
    have hconj_eq : -a⁻¹ + a⁻¹ * u * a + a⁻¹ = -a⁻¹ + (a⁻¹ * u * a) + -(-a⁻¹) := by
      simp only [neg_neg, add_assoc]
    exact S.add_mem' (S.neg_mem' hu)
      (hstrong.isLeftIdeal a _ (hconj_eq ▸ haddNorm.conj_mem (a⁻¹ * u * a) hconj (-a⁻¹)))
  · intro hstar
    refine ⟨fun u hu a ↦ ?_⟩
    rw [conj_eq_add_lambdaFun_add_star a u, sub_eq_add_neg]
    exact haddNorm.conj_mem _
      (hstrong.isLeftIdeal a _ (S.add_mem' hu (hstar u hu a⁻¹ (Set.mem_univ a⁻¹)))) a

/-- Pointwise star-product characterization of ideals: $S$ is an ideal of $A$ if and only if $S$ is
a strong left ideal and $u \ast a \in S$ for all $u \in S$ and $a \in A$. -/
theorem isIdeal_iff_star_mem (S : Subbrace A) :
    S.IsIdeal ↔ S.IsStrongLeftIdeal ∧ ∀ u ∈ S, ∀ a : A, star u a ∈ S := by
  rw [isIdeal_iff_starSubgroup_le, starSubgroup_le_iff]
  exact and_congr_right fun _ ↦
    ⟨fun h u hu a ↦ h u hu a (Set.mem_univ a), fun h u hu a _ ↦ h u hu a⟩

/-- Complete star-subgroup characterization of ideals. -/
theorem isIdeal_iff_starSubgroup_both (S : Subbrace A) :
    S.IsIdeal ↔ S.toAddSubgroup.Normal ∧
      starSubgroup (Set.univ : Set A) S ≤ S.toAddSubgroup ∧
      starSubgroup (S : Set A) Set.univ ≤ S.toAddSubgroup := by
  rw [isIdeal_iff_starSubgroup_le, isStrongLeftIdeal_iff, isLeftIdeal_iff_starSubgroup_le]; tauto

end Subbrace

/-- A bundled **(two-sided) ideal** of a skew left brace $A$. -/
structure Ideal (A : Type*) [SkewLeftBrace A] extends Subbrace A where
  /-- Additive normality in $(A, +)$. -/
  add_normal' : ∀ n ∈ carrier, ∀ g : A, g + n + -g ∈ carrier
  /-- Closure under $\lambda_a$ for every $a \in A$. -/
  lambda_mem' : ∀ a : A, ∀ x ∈ carrier, lambdaFun a x ∈ carrier
  /-- Closure under right star products $u \ast a$ for $u \in I$ and $a \in A$. -/
  star_right_mem' : ∀ u ∈ carrier, ∀ a : A, star u a ∈ carrier

namespace Ideal

variable {A : Type*} [SkewLeftBrace A]
theorem toSubbrace_injective : Function.Injective (toSubbrace : Ideal A → Subbrace A) := by
  rintro ⟨S₁, _, _, _⟩ ⟨S₂, _, _, _⟩ h; cases h; rfl
@[simp, grind =] theorem toSubbrace_inj {I J : Ideal A} : I.toSubbrace = J.toSubbrace ↔ I = J :=
  toSubbrace_injective.eq_iff

/-- `SetLike` instance for ideals of $A$. -/
instance instSetLikeIdeal : SetLike (Ideal A) A where
  coe I := I.carrier
  coe_injective _ _ h := toSubbrace_injective (SetLike.coe_injective h)

/-- Inclusion partial order on `Ideal A`. -/
instance instPartialOrderIdeal : PartialOrder (Ideal A) := PartialOrder.ofSetLike (Ideal A)
@[ext] theorem ext {I J : Ideal A} (h : ∀ a : A, a ∈ I ↔ a ∈ J) : I = J := SetLike.ext h

/-- `AddSubgroupClass` instance for ideals of $A$. -/
instance instAddSubgroupClassIdeal : AddSubgroupClass (Ideal A) A where
  zero_mem I := I.zero_mem'; add_mem {I} := I.add_mem'; neg_mem {I} := I.neg_mem'

/-- `SubgroupClass` instance for ideals of $A$. -/
instance instSubgroupClassIdeal : SubgroupClass (Ideal A) A where
  one_mem I := I.toSubbrace.toSubgroup.one_mem; mul_mem {I} := I.mul_mem'; inv_mem {I} := I.inv_mem'

/-- Underlying additive subgroup of an ideal $I$. -/
@[expose] def toAddSubgroup (I : Ideal A) : AddSubgroup A := I.toSubbrace.toAddSubgroup
theorem toAddSubgroup_injective : Function.Injective (toAddSubgroup : Ideal A → AddSubgroup A) :=
  fun _ _ h ↦ ext fun a ↦ SetLike.ext_iff.mp h a
@[simp, grind =] theorem toAddSubgroup_inj {I J : Ideal A} :
    I.toAddSubgroup = J.toAddSubgroup ↔ I = J := toAddSubgroup_injective.eq_iff

/-- Underlying multiplicative subgroup of an ideal $I$. -/
@[expose] def toSubgroup (I : Ideal A) : Subgroup A := I.toSubbrace.toSubgroup
@[simp, grind =] theorem mem_toSubbrace (I : Ideal A) {a : A} : a ∈ I.toSubbrace ↔ a ∈ I := Iff.rfl
@[simp, grind =] theorem mem_toAddSubgroup (I : Ideal A) {a : A} :
    a ∈ I.toAddSubgroup ↔ a ∈ I := Iff.rfl
@[simp, grind =] theorem mem_toSubgroup (I : Ideal A) {a : A} : a ∈ I.toSubgroup ↔ a ∈ I := Iff.rfl
@[simp, grind =] theorem coe_toSubbrace (I : Ideal A) : (I.toSubbrace : Set A) = (I : Set A) := rfl
@[simp, grind =] theorem coe_toAddSubgroup (I : Ideal A) :
    (I.toAddSubgroup : Set A) = (I : Set A) := rfl
@[simp, grind =] theorem coe_toSubgroup (I : Ideal A) : (I.toSubgroup : Set A) = (I : Set A) := rfl

/-- Additive normality of `I.toAddSubgroup` in $(A, +)$. -/
instance instNormalToAddSubgroup (I : Ideal A) : I.toAddSubgroup.Normal where
  conj_mem _ hn g := I.add_normal' _ hn g
theorem isIdeal_toSubbrace (I : Ideal A) : I.toSubbrace.IsIdeal := by
  refine (Subbrace.isIdeal_iff_starSubgroup_both I.toSubbrace).mpr
    ⟨I.instNormalToAddSubgroup, starSubgroup_le_iff.mpr fun a _ x hx ↦ ?_,
      starSubgroup_le_iff.mpr fun u hu a _ ↦ I.star_right_mem' u hu a⟩
  rw [Subbrace.mem_toAddSubgroup, star_eq_lambdaFun_sub]
  exact sub_mem (I.lambda_mem' a x hx) hx

/-- Multiplicative normality of `I.toSubgroup` in $(A, \cdot)$. -/
instance instNormalToSubgroup (I : Ideal A) : I.toSubgroup.Normal := I.isIdeal_toSubbrace.2

/-- Inherited skew left brace structure on `↥I`. -/
instance instSkewLeftBraceSubtype (I : Ideal A) : SkewLeftBrace I :=
  I.toSubbrace.instSkewLeftBraceSubtype

/-- Canonical inclusion `I → A` of an ideal into $A$. -/
@[expose] def subtype (I : Ideal A) : SkewLeftBraceHom I A := I.toSubbrace.subtype
@[simp, grind =] theorem subtype_apply (I : Ideal A) (x : I) : I.subtype x = x.val := rfl

/-- Construct an `Ideal A` from a subbrace `S` satisfying `S.IsIdeal`. -/
@[expose] def ofSubbrace (S : Subbrace A) (hS : S.IsIdeal) : Ideal A where
  toSubbrace := S
  add_normal' _ hn g := hS.1.addNormal.conj_mem _ hn g
  lambda_mem' a x hx := hS.1.isLeftIdeal a x hx
  star_right_mem' u hu a :=
    (starSubgroup_le_iff.mp ((Subbrace.isIdeal_iff_starSubgroup_le S).mp hS).2)
      u hu a (Set.mem_univ a)
@[simp, grind =] theorem toSubbrace_ofSubbrace (S : Subbrace A) (hS : S.IsIdeal) :
    (ofSubbrace S hS).toSubbrace = S := rfl
@[simp, grind =] theorem mem_ofSubbrace (S : Subbrace A) (hS : S.IsIdeal) {a : A} :
    a ∈ ofSubbrace S hS ↔ a ∈ S := Iff.rfl

/-- Order isomorphism between `Ideal A` and `{ S : Subbrace A // S.IsIdeal }`. -/
@[expose] def orderIsoSubbrace : Ideal A ≃o { S : Subbrace A // S.IsIdeal } where
  toFun I := ⟨I.toSubbrace, I.isIdeal_toSubbrace⟩
  invFun S := ofSubbrace S.val S.property
  left_inv _ := rfl; right_inv _ := Subtype.ext rfl; map_rel_iff' := Iff.rfl
@[simp, grind =] theorem orderIsoSubbrace_apply (I : Ideal A) :
    (orderIsoSubbrace I : Subbrace A) = I.toSubbrace := rfl
theorem lambdaFun_mem {I : Ideal A} (a : A) {x : A} (hx : x ∈ I) : lambdaFun a x ∈ I :=
  I.lambda_mem' a x hx
theorem star_mem_right {I : Ideal A} {u : A} (hu : u ∈ I) (a : A) : star u a ∈ I :=
  I.star_right_mem' u hu a
theorem star_mem_left {I : Ideal A} (a : A) {x : A} (hx : x ∈ I) : star a x ∈ I :=
  star_eq_lambdaFun_sub a x ▸ sub_mem (I.lambdaFun_mem a hx) hx
theorem add_conj_mem {I : Ideal A} {n : A} (hn : n ∈ I) (g : A) : g + n + -g ∈ I :=
  I.add_normal' n hn g
theorem mul_conj_mem {I : Ideal A} {u : A} (hu : u ∈ I) (a : A) : a * u * a⁻¹ ∈ I :=
  I.instNormalToSubgroup.conj_mem u hu a

/-- Trivial ideal `{0}` of $A$. -/
instance instBotIdeal : Bot (Ideal A) where
  bot :=
    { toSubbrace := ⊥
      add_normal' := fun _ hn _ ↦ by
        rw [Subbrace.mem_bot.mp hn, add_zero, add_neg_cancel]; exact Subbrace.mem_bot.mpr rfl
      lambda_mem' := fun _ _ hx ↦ by
        rw [Subbrace.mem_bot.mp hx, lambdaFun_zero_right]; exact Subbrace.mem_bot.mpr rfl
      star_right_mem' := fun _ hu _ ↦ by
        rw [Subbrace.mem_bot.mp hu, star_zero_left]; exact Subbrace.mem_bot.mpr rfl }

/-- Improper ideal `⊤` of $A$. -/
instance instTopIdeal : Top (Ideal A) where
  top := ⟨⊤, fun _ _ _ ↦ Subbrace.mem_top _, fun _ _ _ ↦ Subbrace.mem_top _,
    fun _ _ _ ↦ Subbrace.mem_top _⟩

/-- Binary intersection of ideals. -/
instance instInfIdeal : Min (Ideal A) where
  min I J := ⟨I.toSubbrace ⊓ J.toSubbrace,
    fun _ hn g ↦ ⟨I.add_conj_mem hn.1 g, J.add_conj_mem hn.2 g⟩,
    fun a _ hx ↦ ⟨I.lambdaFun_mem a hx.1, J.lambdaFun_mem a hx.2⟩,
    fun _ hu a ↦ ⟨I.star_mem_right hu.1 a, J.star_mem_right hu.2 a⟩⟩

/-- Binary join `I ⊔ J` of two ideals, with carrier `I.toAddSubgroup ⊔ J.toAddSubgroup`. -/
instance instSupIdeal : Max (Ideal A) := by
  have star_mem_sup : ∀ (I J : Ideal A) {w a : A},
      w ∈ I.toAddSubgroup ⊔ J.toAddSubgroup → star w a ∈ I.toAddSubgroup ⊔ J.toAddSubgroup := by
    intro I J w a hw
    obtain ⟨u, hu, v, hv, rfl⟩ :=
      (AddSubgroup.mem_sup_of_normal_right (s := I.toAddSubgroup) (t := J.toAddSubgroup)).mp hw
    have hexp : star (u + v) a = star (u * lambdaFun u⁻¹ v) a := by rw [← add_eq_mul_lambdaFun_inv]
    rw [hexp, mul_star]
    exact (I.toAddSubgroup ⊔ J.toAddSubgroup).add_mem ((I.toAddSubgroup ⊔ J.toAddSubgroup).add_mem
      (AddSubgroup.mem_sup_left (I.star_mem_right hu _))
      (AddSubgroup.mem_sup_right (J.star_mem_right (J.lambdaFun_mem u⁻¹ hv) a)))
      (AddSubgroup.mem_sup_left (I.star_mem_right hu a))
  exact
    { max I J :=
        { carrier := (I.toAddSubgroup ⊔ J.toAddSubgroup : AddSubgroup A)
          zero_mem' := (I.toAddSubgroup ⊔ J.toAddSubgroup).zero_mem
          add_mem' := (I.toAddSubgroup ⊔ J.toAddSubgroup).add_mem
          neg_mem' := (I.toAddSubgroup ⊔ J.toAddSubgroup).neg_mem
          mul_mem' := fun {x y} hx hy ↦ mul_eq_add_star_add x y ▸
            (I.toAddSubgroup ⊔ J.toAddSubgroup).add_mem
              ((I.toAddSubgroup ⊔ J.toAddSubgroup).add_mem hx (star_mem_sup I J hx)) hy
          inv_mem' := fun {x} hx ↦ by
            obtain ⟨u, hu, v, hv, hneg⟩ := (AddSubgroup.mem_sup_of_normal_right
              (s := I.toAddSubgroup) (t := J.toAddSubgroup)).mp
                ((I.toAddSubgroup ⊔ J.toAddSubgroup).neg_mem hx)
            rw [inv_eq_lambdaFun_inv_neg, ← hneg, lambdaFun_add]
            exact (I.toAddSubgroup ⊔ J.toAddSubgroup).add_mem
              (AddSubgroup.mem_sup_left (I.lambdaFun_mem x⁻¹ hu))
              (AddSubgroup.mem_sup_right (J.lambdaFun_mem x⁻¹ hv))
          add_normal' := fun n hn g ↦
            (AddSubgroup.sup_normal I.toAddSubgroup J.toAddSubgroup).conj_mem n hn g
          lambda_mem' := fun a _ hx ↦ by
            obtain ⟨u, hu, v, hv, rfl⟩ := (AddSubgroup.mem_sup_of_normal_right
              (s := I.toAddSubgroup) (t := J.toAddSubgroup)).mp hx
            rw [lambdaFun_add]
            exact (I.toAddSubgroup ⊔ J.toAddSubgroup).add_mem
              (AddSubgroup.mem_sup_left (I.lambdaFun_mem a hu))
              (AddSubgroup.mem_sup_right (J.lambdaFun_mem a hv))
          star_right_mem' := fun _ hw _ ↦ star_mem_sup I J hw } }

/-- Arbitrary intersection of ideals. -/
instance instInfSetIdeal : InfSet (Ideal A) where
  sInf ℐ :=
    { toSubbrace := sInf (toSubbrace '' ℐ)
      add_normal' := fun _ hn g ↦ Subbrace.mem_sInf.mpr fun _ ⟨I, hI, hEq⟩ ↦
        hEq ▸ I.add_conj_mem (Subbrace.mem_sInf.mp hn I.toSubbrace ⟨I, hI, rfl⟩) g
      lambda_mem' := fun a _ hx ↦ Subbrace.mem_sInf.mpr fun _ ⟨I, hI, hEq⟩ ↦
        hEq ▸ I.lambdaFun_mem a (Subbrace.mem_sInf.mp hx I.toSubbrace ⟨I, hI, rfl⟩)
      star_right_mem' := fun _ hu a ↦ Subbrace.mem_sInf.mpr fun _ ⟨I, hI, hEq⟩ ↦
        hEq ▸ I.star_mem_right (Subbrace.mem_sInf.mp hu I.toSubbrace ⟨I, hI, rfl⟩) a }

/-- Default inhabited instance on `Ideal A` given by `⊥`. -/
instance instInhabitedIdeal : Inhabited (Ideal A) where default := ⊥
@[simp, grind =] theorem mem_bot {a : A} : a ∈ (⊥ : Ideal A) ↔ a = 0 := Set.mem_singleton_iff
@[simp] theorem mem_top (a : A) : a ∈ (⊤ : Ideal A) := Set.mem_univ a
@[simp, grind =] theorem mem_inf {I J : Ideal A} {a : A} : a ∈ I ⊓ J ↔ a ∈ I ∧ a ∈ J := Iff.rfl
@[simp, grind =] theorem mem_sInf {ℐ : Set (Ideal A)} {a : A} : a ∈ sInf ℐ ↔ ∀ I ∈ ℐ, a ∈ I := by
  change a ∈ sInf (toSubbrace '' ℐ) ↔ ∀ I ∈ ℐ, a ∈ I; rw [Subbrace.mem_sInf]
  exact ⟨fun h I hI ↦ h I.toSubbrace ⟨I, hI, rfl⟩, by rintro h _ ⟨I, hI, rfl⟩; exact h I hI⟩
@[simp, grind =] theorem toSubbrace_bot : (⊥ : Ideal A).toSubbrace = ⊥ := rfl
@[simp, grind =] theorem toSubbrace_top : (⊤ : Ideal A).toSubbrace = ⊤ := rfl
@[simp, grind =] theorem toSubbrace_inf (I J : Ideal A) :
    (I ⊓ J).toSubbrace = I.toSubbrace ⊓ J.toSubbrace := rfl
@[simp, grind =] theorem toAddSubgroup_bot : (⊥ : Ideal A).toAddSubgroup = ⊥ :=
  Subbrace.toAddSubgroup_bot
@[simp, grind =] theorem toAddSubgroup_top : (⊤ : Ideal A).toAddSubgroup = ⊤ := rfl
@[simp, grind =] theorem toAddSubgroup_inf (I J : Ideal A) :
    (I ⊓ J).toAddSubgroup = I.toAddSubgroup ⊓ J.toAddSubgroup := rfl
@[simp, grind =] theorem toAddSubgroup_sup (I J : Ideal A) :
    (I ⊔ J).toAddSubgroup = I.toAddSubgroup ⊔ J.toAddSubgroup := SetLike.ext fun _ ↦ Iff.rfl
@[simp, grind =] theorem toSubgroup_bot : (⊥ : Ideal A).toSubgroup = ⊥ := Subbrace.toSubgroup_bot
@[simp, grind =] theorem toSubgroup_top : (⊤ : Ideal A).toSubgroup = ⊤ := rfl
@[simp, grind =] theorem toSubgroup_inf (I J : Ideal A) :
    (I ⊓ J).toSubgroup = I.toSubgroup ⊓ J.toSubgroup := rfl

/-- Underlying set of `I ⊔ J : Ideal A` equals `(I : Set A) + (J : Set A)`. -/
theorem coe_sup_add (I J : Ideal A) : ((I ⊔ J : Ideal A) : Set A) = (I : Set A) + (J : Set A) :=
  AddSubgroup.add_normal I.toAddSubgroup J.toAddSubgroup

/-- Underlying multiplicative subgroup of `I ⊔ J : Ideal A` equals `I.toSubgroup ⊔ J.toSubgroup`. -/
@[simp, grind =] theorem toSubgroup_sup (I J : Ideal A) :
    (I ⊔ J).toSubgroup = I.toSubgroup ⊔ J.toSubgroup := by
  refine le_antisymm (fun x hx ↦ ?_) (sup_le
    (fun _ hx ↦ AddSubgroup.mem_sup_left (S := I.toAddSubgroup) hx)
    (fun _ hx ↦ AddSubgroup.mem_sup_right (T := J.toAddSubgroup) hx))
  have hadd : x ∈ (I : Set A) + (J : Set A) :=
    coe_sup_add I J ▸ (hx : x ∈ ((I ⊔ J : Ideal A) : Set A))
  obtain ⟨u, hu, v, hv, rfl⟩ := Set.mem_add.mp hadd
  rw [add_eq_mul_lambdaFun_inv]
  exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hu)
    (Subgroup.mem_sup_right (J.lambdaFun_mem u⁻¹ hv))

/-- Underlying set of `I ⊔ J : Ideal A` equals `(I : Set A) * (J : Set A)`. -/
theorem coe_sup_mul (I J : Ideal A) : ((I ⊔ J : Ideal A) : Set A) = (I : Set A) * (J : Set A) := by
  change ((I ⊔ J).toSubgroup : Set A) = (I.toSubgroup : Set A) * (J.toSubgroup : Set A)
  rw [toSubgroup_sup]; exact Subgroup.mul_normal I.toSubgroup J.toSubgroup

/-- Complete lattice structure on `Ideal A`. -/
noncomputable instance instCompleteLatticeIdeal : CompleteLattice (Ideal A) :=
  { completeLatticeOfInf (Ideal A) fun _ ↦
      ⟨fun _ hI _ ha ↦ mem_sInf.mp ha _ hI, fun _ hK _ ha ↦ mem_sInf.mpr fun _ hI ↦ hK hI ha⟩ with
    bot := ⊥, bot_le := fun I _ hx ↦ (mem_bot.mp hx).symm ▸ I.zero_mem'
    top := ⊤, le_top := fun _ _ _ ↦ Set.mem_univ _
    inf := (· ⊓ ·), le_inf := fun _ _ _ h1 h2 _ hx ↦ ⟨h1 hx, h2 hx⟩
    inf_le_left := fun _ _ _ hx ↦ hx.1, inf_le_right := fun _ _ _ hx ↦ hx.2
    sup := (· ⊔ ·)
    sup_le := fun I J K hIK hJK _ hx ↦ show _ ∈ K.toAddSubgroup from sup_le (α := AddSubgroup A)
      (show I.toAddSubgroup ≤ K.toAddSubgroup from hIK)
      (show J.toAddSubgroup ≤ K.toAddSubgroup from hJK) hx
    le_sup_left := fun I _ _ hx ↦ AddSubgroup.mem_sup_left (S := I.toAddSubgroup) hx
    le_sup_right := fun _ J _ hx ↦ AddSubgroup.mem_sup_right (T := J.toAddSubgroup) hx }

/-- `Ideal A` is a modular lattice. -/
instance instIsModularLatticeIdeal : IsModularLattice (Ideal A) where
  sup_inf_le_assoc_of_le {I} J {K} hIK x hx := by
    rcases hx with ⟨hxIJ, hxK⟩
    obtain ⟨u, hu, v, hv, rfl⟩ :=
      (AddSubgroup.mem_sup_of_normal_right (s := I.toAddSubgroup) (t := J.toAddSubgroup)).mp hxIJ
    have hvK : v ∈ K.toAddSubgroup := by
      have h1 := K.toAddSubgroup.add_mem (K.toAddSubgroup.neg_mem (hIK hu)) hxK
      rwa [neg_add_cancel_left] at h1
    exact (I.toAddSubgroup ⊔ (J.toAddSubgroup ⊓ K.toAddSubgroup)).add_mem
      (AddSubgroup.mem_sup_left hu) (AddSubgroup.mem_sup_right ⟨hv, hvK⟩)

/-- The **ideal closure** `Ideal.closure X` ($X^A$) of a subset $X \subseteq A$. -/
@[expose] def closure (X : Set A) : Ideal A := sInf {I : Ideal A | X ⊆ I}
theorem closure_def (X : Set A) : closure X = sInf {I : Ideal A | X ⊆ I} := rfl
theorem subset_closure {X : Set A} : X ⊆ closure X := fun _ hx ↦ mem_sInf.mpr fun _ hI ↦ hI hx
@[simp, grind =] theorem closure_le {X : Set A} {I : Ideal A} : closure X ≤ I ↔ X ⊆ I :=
  ⟨fun h ↦ subset_closure.trans h, fun h ↦ sInf_le (s := {K : Ideal A | X ⊆ K}) h⟩
theorem closure_mono {X Y : Set A} (h : X ⊆ Y) : closure X ≤ closure Y :=
  closure_le.mpr (h.trans subset_closure)

/-- **Characteristic transitivity for ideals**: if $I$ is an ideal of $A$ and $H \le I$ has
characteristic additive and multiplicative subgroups, then the image of $H$ in $A$ is an ideal. -/
theorem isIdeal_map_of_characteristic (I : Ideal A) (H : Subbrace I)
    [hHadd : H.toAddSubgroup.Characteristic] [hHmul : H.toSubgroup.Characteristic] :
    (H.map I.subtype).IsIdeal := by
  refine ⟨⟨fun a _ ⟨y, hy, hEq⟩ ↦ ?_, ⟨fun _ ⟨y, hy, hEq⟩ g ↦ ?_⟩⟩, ⟨fun _ ⟨y, hy, hEq⟩ a ↦ ?_⟩⟩
  · subst hEq
    let φ : AddAut I := ⟨⟨fun z ↦ ⟨lambdaFun a z.val, I.lambdaFun_mem a z.property⟩,
      fun z ↦ ⟨lambdaFun a⁻¹ z.val, I.lambdaFun_mem a⁻¹ z.property⟩,
      fun z ↦ Subtype.ext (lambdaFun_inv_self a z.val),
      fun z ↦ Subtype.ext (lambdaFun_self_inv a z.val)⟩,
      fun z w ↦ Subtype.ext (lambdaFun_add a z.val w.val)⟩
    exact ⟨φ y, (SetLike.ext_iff.mp (hHadd.fixed φ) y).mpr hy, rfl⟩
  · subst hEq
    let ψ : AddAut I := ⟨⟨fun z ↦ ⟨g + z.val + -g, I.add_conj_mem z.property g⟩,
      fun z ↦ ⟨-g + z.val + g, by have h := I.add_conj_mem z.property (-g); rwa [neg_neg] at h⟩,
      fun z ↦ Subtype.ext (by change -g + (g + z.val + -g) + g = z.val; simp [add_assoc]),
      fun z ↦ Subtype.ext (by change g + (-g + z.val + g) + -g = z.val; simp [add_assoc])⟩,
      fun z w ↦ Subtype.ext (by
        change g + (z.val + w.val) + -g = (g + z.val + -g) + (g + w.val + -g); simp [add_assoc])⟩
    exact ⟨ψ y, (SetLike.ext_iff.mp (hHadd.fixed ψ) y).mpr hy, rfl⟩
  · subst hEq
    let χ : MulAut I := ⟨⟨fun z ↦ ⟨a * z.val * a⁻¹, I.mul_conj_mem z.property a⟩,
      fun z ↦ ⟨a⁻¹ * z.val * a, by have h := I.mul_conj_mem z.property a⁻¹; rwa [inv_inv] at h⟩,
      fun z ↦ Subtype.ext (by change a⁻¹ * (a * z.val * a⁻¹) * a = z.val; group),
      fun z ↦ Subtype.ext (by change a * (a⁻¹ * z.val * a) * a⁻¹ = z.val; group)⟩,
      fun z w ↦ Subtype.ext (by
        change a * (z.val * w.val) * a⁻¹ = (a * z.val * a⁻¹) * (a * w.val * a⁻¹); group)⟩
    exact ⟨χ y, (SetLike.ext_iff.mp (hHmul.fixed χ) y).mpr hy, rfl⟩

/-- Bundled ideal `Ideal.mapOfCharacteristic I H` for a doubly characteristic subbrace $H \le I$.
-/
@[expose] def mapOfCharacteristic (I : Ideal A) (H : Subbrace I)
    [H.toAddSubgroup.Characteristic] [H.toSubgroup.Characteristic] : Ideal A :=
  ofSubbrace (H.map I.subtype) (isIdeal_map_of_characteristic I H)
@[simp, grind =] theorem mem_mapOfCharacteristic (I : Ideal A) (H : Subbrace I)
    [H.toAddSubgroup.Characteristic] [H.toSubgroup.Characteristic] {a : A} :
    a ∈ mapOfCharacteristic I H ↔ ∃ x ∈ H, (x : A) = a := Iff.rfl

end Ideal

/-! ### 3. Quotient Skew Left Braces and Isomorphism Theorems -/

section CosetsAndQuotient

variable {A : Type*} [SkewLeftBrace A]

/-- For a left ideal $S$ of $A$, $a^{-1} \cdot b \in S \iff -a + b \in S$. -/
theorem Subbrace.inv_mul_mem_iff_neg_add_mem {S : Subbrace A} (hS : S.IsLeftIdeal) {a b : A} :
    a⁻¹ * b ∈ S ↔ -a + b ∈ S :=
  ⟨fun h ↦ by have h1 := hS a _ h; rwa [inv_mul_eq_lambdaFun_inv_neg_add, lambdaFun_self_inv] at h1,
   fun h ↦ inv_mul_eq_lambdaFun_inv_neg_add a b ▸ hS a⁻¹ _ h⟩

/-- For a left ideal $S$ of $A$, the multiplicative and additive left-coset setoids coincide. -/
theorem Subbrace.leftRel_eq_addLeftRel {S : Subbrace A} (hS : S.IsLeftIdeal) :
    QuotientGroup.leftRel S.toSubgroup = QuotientAddGroup.leftRel S.toAddSubgroup := by
  ext a b; rw [QuotientGroup.leftRel_apply, QuotientAddGroup.leftRel_apply, Subbrace.mem_toSubgroup,
    Subbrace.mem_toAddSubgroup]; exact Subbrace.inv_mul_mem_iff_neg_add_mem hS

/-- For a left ideal $L$ of $A$ and any $a \in A$, the additive and multiplicative left cosets
coincide: $a + L = a \cdot L$. -/
theorem Subbrace.coset_add_eq_mul {L : Subbrace A} (hL : L.IsLeftIdeal) (a : A) :
    ({a} + (L : Set A) = {a} * (L : Set A)) := by
  ext x
  simp only [Set.mem_add, Set.mem_mul, Set.mem_singleton_iff, exists_eq_left, SetLike.mem_coe]
  exact ⟨fun ⟨u, hu, h⟩ ↦ ⟨lambdaFun a⁻¹ u, hL a⁻¹ u hu, h ▸ (add_eq_mul_lambdaFun_inv a u).symm⟩,
    fun ⟨u, hu, h⟩ ↦ ⟨lambdaFun a u, hL a u hu, h ▸ (mul_eq_add_lambdaFun a u).symm⟩⟩

/-- For an ideal $I$ of $A$, additive and multiplicative left/right cosets of $I$ coincide. -/
theorem Ideal.cosets_eq (I : Ideal A) (a : A) :
    ({a} + (I : Set A) = (I : Set A) + {a}) ∧ ((I : Set A) + {a} = {a} * (I : Set A)) ∧
      ({a} * (I : Set A) = (I : Set A) * {a}) := by
  have hadd : {a} + (I : Set A) = (I : Set A) + {a} := by
    ext x; simp only [Set.mem_add, Set.mem_singleton_iff, exists_eq_left, SetLike.mem_coe]
    exact ⟨fun ⟨u, hu, h⟩ ↦ ⟨a + u + -a, I.add_conj_mem hu a, by simp [← h, add_assoc]⟩,
      fun ⟨u, hu, h⟩ ↦ ⟨-a + u + -(-a), I.add_conj_mem hu (-a), by simp [← h, add_assoc]⟩⟩
  have hmix : {a} + (I : Set A) = {a} * (I : Set A) :=
    Subbrace.coset_add_eq_mul I.isIdeal_toSubbrace.1.1 a
  have hmul : {a} * (I : Set A) = (I : Set A) * {a} := by
    ext x; simp only [Set.mem_mul, Set.mem_singleton_iff, exists_eq_left]
    exact ⟨fun ⟨u, hu, h⟩ ↦ ⟨a * u * a⁻¹, I.mul_conj_mem hu a, h ▸ by group⟩,
      fun ⟨u, hu, h⟩ ↦ ⟨a⁻¹ * u * a⁻¹⁻¹, I.mul_conj_mem hu a⁻¹, h ▸ by group⟩⟩
  exact ⟨hadd, hadd.symm.trans hmix, hmul⟩

/-- Quotient skew left brace structure on `A ⧸ I.toAddSubgroup`. -/
instance instSkewLeftBraceQuotient (I : Ideal A) : SkewLeftBrace (A ⧸ I.toAddSubgroup) where
  one := (1 : A)
  mul := Quotient.map₂ (· * ·) fun a₁ a₂ ha b₁ b₂ hb ↦ by
    have ha' := (Subbrace.inv_mul_mem_iff_neg_add_mem I.isIdeal_toSubbrace.1.1).mpr
      (QuotientAddGroup.leftRel_apply.mp ha)
    have hb' := (Subbrace.inv_mul_mem_iff_neg_add_mem I.isIdeal_toSubbrace.1.1).mpr
      (QuotientAddGroup.leftRel_apply.mp hb)
    refine QuotientAddGroup.leftRel_apply.mpr
      ((Subbrace.inv_mul_mem_iff_neg_add_mem I.isIdeal_toSubbrace.1.1).mp ?_)
    have heq : (a₁ * b₁)⁻¹ * (a₂ * b₂) = b₁⁻¹ * (a₁⁻¹ * a₂) * b₁⁻¹⁻¹ * (b₁⁻¹ * b₂) := by group
    exact heq ▸ I.mul_mem' (I.mul_conj_mem ha' b₁⁻¹) hb'
  inv := Quotient.map (·⁻¹) fun a b hab ↦ by
    have hab' := (Subbrace.inv_mul_mem_iff_neg_add_mem I.isIdeal_toSubbrace.1.1).mpr
      (QuotientAddGroup.leftRel_apply.mp hab)
    refine QuotientAddGroup.leftRel_apply.mpr
      ((Subbrace.inv_mul_mem_iff_neg_add_mem I.isIdeal_toSubbrace.1.1).mp ?_)
    have heq : a⁻¹⁻¹ * b⁻¹ = b * (a⁻¹ * b)⁻¹ * b⁻¹ := by group
    exact heq ▸ I.mul_conj_mem (I.inv_mem' hab') b
  mul_assoc x y z := Quotient.inductionOn₃ x y z fun a b c ↦
    congr_arg QuotientAddGroup.mk (mul_assoc a b c)
  one_mul x := Quotient.inductionOn x fun a ↦ congr_arg QuotientAddGroup.mk (one_mul a)
  mul_one x := Quotient.inductionOn x fun a ↦ congr_arg QuotientAddGroup.mk (mul_one a)
  inv_mul_cancel x := Quotient.inductionOn x fun a ↦
    congr_arg QuotientAddGroup.mk (inv_mul_cancel a)
  mul_add x y z := Quotient.inductionOn₃ x y z fun a b c ↦
    congr_arg QuotientAddGroup.mk (_root_.SkewLeftBrace.mul_add a b c)

namespace Ideal
/-- Canonical surjective skew left brace homomorphism `A → A ⧸ I.toAddSubgroup`. -/
@[expose] def Quotient.mk (I : Ideal A) : SkewLeftBraceHom A (A ⧸ I.toAddSubgroup) where
  toFun := QuotientAddGroup.mk; map_zero' := rfl; map_add' _ _ := rfl
  map_one' := rfl; map_mul' _ _ := rfl
@[simp, grind =] theorem Quotient.mk_apply (I : Ideal A) (a : A) :
    Quotient.mk I a = (a : A ⧸ I.toAddSubgroup) := rfl
theorem Quotient.mk_surjective (I : Ideal A) : Function.Surjective (Quotient.mk I) :=
  QuotientAddGroup.mk_surjective
@[grind =] theorem Quotient.mk_eq_zero_iff (I : Ideal A) {a : A} :
    Quotient.mk I a = 0 ↔ a ∈ I := by
  rw [Quotient.mk_apply, QuotientAddGroup.eq_zero_iff, mem_toAddSubgroup]
@[grind =] theorem Quotient.mk_eq_one_iff (I : Ideal A) {a : A} :
    Quotient.mk I a = 1 ↔ a ∈ I := by rw [one_eq_zero, Quotient.mk_eq_zero_iff]

/-- Universal property of the quotient skew left brace. -/
@[expose] def Quotient.lift {B : Type*} [SkewLeftBrace B] (I : Ideal A) (f : SkewLeftBraceHom A B)
    (hf : ∀ a ∈ I, f a = 0) : SkewLeftBraceHom (A ⧸ I.toAddSubgroup) B where
  toFun := QuotientAddGroup.lift I.toAddSubgroup f.toAddMonoidHom hf
  map_zero' := map_zero (QuotientAddGroup.lift I.toAddSubgroup f.toAddMonoidHom hf)
  map_add' _ _ := map_add (QuotientAddGroup.lift I.toAddSubgroup f.toAddMonoidHom hf) _ _
  map_one' := f.map_one
  map_mul' x y := Quotient.inductionOn₂ x y fun a b ↦ f.map_mul a b
@[grind =] theorem Quotient.lift_mk {B : Type*} [SkewLeftBrace B] (I : Ideal A)
    (f : SkewLeftBraceHom A B) (hf : ∀ a ∈ I, f a = 0) (a : A) :
    Quotient.lift I f hf (Quotient.mk I a) = f a := rfl

/-- Canonical multiplicative group isomorphism `(A ⧸ I.toAddSubgroup) ≃* (A ⧸ I.toSubgroup)`. -/
@[expose] def quotientMulEquiv (I : Ideal A) : (A ⧸ I.toAddSubgroup) ≃* (A ⧸ I.toSubgroup) where
  toFun := Quotient.map' id fun _ _ h ↦
    (Subbrace.leftRel_eq_addLeftRel I.isIdeal_toSubbrace.1.1).symm ▸ h
  invFun := Quotient.map' id fun _ _ h ↦
    (Subbrace.leftRel_eq_addLeftRel I.isIdeal_toSubbrace.1.1) ▸ h
  left_inv x := Quotient.inductionOn x fun _ ↦ rfl
  right_inv x := Quotient.inductionOn x fun _ ↦ rfl
  map_mul' x y := Quotient.inductionOn₂ x y fun _ _ ↦ rfl
@[simp, grind =] theorem quotientMulEquiv_mk (I : Ideal A) (a : A) :
    quotientMulEquiv I (a : A ⧸ I.toAddSubgroup) = (a : A ⧸ I.toSubgroup) := rfl
@[simp, grind =] theorem natCard_quotient (I : Ideal A) :
    Nat.card (A ⧸ I.toAddSubgroup) = I.toSubgroup.index :=
  Nat.card_congr (quotientMulEquiv I).toEquiv
end Ideal
end CosetsAndQuotient
end SkewLeftBrace

section IsomorphismTheorems
variable {A B : Type*} [SkewLeftBrace A] [SkewLeftBrace B]

/-- The **kernel** `f.ker : SkewLeftBrace.Ideal A` of a `SkewLeftBraceHom A B`. -/
@[expose] def SkewLeftBraceHom.ker (f : SkewLeftBraceHom A B) : SkewLeftBrace.Ideal A where
  carrier := {a : A | f a = 0}
  zero_mem' := f.map_zero
  add_mem' {a b} ha hb := by change f (a + b) = 0; rw [f.map_add, ha, hb, add_zero]
  neg_mem' {a} ha := by change f (-a) = 0; rw [f.map_neg, ha, neg_zero]
  mul_mem' {a b} ha hb := by
    change f (a * b) = 0; rw [← one_eq_zero] at ha hb ⊢; rw [f.map_mul, ha, hb, mul_one]
  inv_mem' {a} ha := by change f a⁻¹ = 0; rw [← one_eq_zero] at ha ⊢; rw [f.map_inv, ha, inv_one]
  add_normal' n hn g := by
    change f (g + n + -g) = 0; rw [f.map_add, f.map_add, f.map_neg, hn, add_zero, add_neg_cancel]
  lambda_mem' a x hx := by
    change f (lambdaFun a x) = 0
    rw [f.map_lambdaFun, hx, PaperLib.SkewLeftBrace.lambdaFun_zero_right]
  star_right_mem' u hu a := by
    change f (SkewLeftBrace.star u a) = 0; rw [f.map_star, hu, SkewLeftBrace.star_zero_left]
@[simp, grind =] theorem SkewLeftBraceHom.mem_ker (f : SkewLeftBraceHom A B) {a : A} :
    a ∈ f.ker ↔ f a = 0 := Iff.rfl
@[simp, grind =] theorem SkewLeftBraceHom.toAddSubgroup_ker (f : SkewLeftBraceHom A B) :
    f.ker.toAddSubgroup = f.toAddMonoidHom.ker := rfl
@[simp, grind =] theorem SkewLeftBraceHom.toSubgroup_ker (f : SkewLeftBraceHom A B) :
    f.ker.toSubgroup = f.toMonoidHom.ker := by ext a; simp [one_eq_zero]
theorem SkewLeftBraceHom.ker_eq_bot_iff (f : SkewLeftBraceHom A B) :
    f.ker = ⊥ ↔ Function.Injective f := by
  rw [← SkewLeftBrace.Ideal.toAddSubgroup_inj, SkewLeftBrace.Ideal.toAddSubgroup_bot,
    SkewLeftBraceHom.toAddSubgroup_ker, AddMonoidHom.ker_eq_bot_iff]; rfl

/-- The **range** `f.range : SkewLeftBrace.Subbrace B` of a skew left brace homomorphism
`f : A → B`. -/
@[expose] def SkewLeftBraceHom.range (f : SkewLeftBraceHom A B) : SkewLeftBrace.Subbrace B :=
  (⊤ : SkewLeftBrace.Subbrace A).map f
@[simp, grind =] theorem SkewLeftBraceHom.mem_range (f : SkewLeftBraceHom A B) {b : B} :
    b ∈ f.range ↔ ∃ a : A, f a = b := by simp [SkewLeftBraceHom.range]

namespace SkewLeftBrace

/-- Kernel of the canonical quotient projection `Ideal.Quotient.mk I` equals `I`. -/
@[simp, grind =] theorem Ideal.ker_quotientMk (I : Ideal A) : (Ideal.Quotient.mk I).ker = I :=
  Ideal.ext fun _ ↦ Ideal.Quotient.mk_eq_zero_iff I

/-- Preimage of an ideal `J : Ideal B` along `f : SkewLeftBraceHom A B`. -/
@[expose] def Ideal.comap (f : SkewLeftBraceHom A B) (J : Ideal B) : Ideal A where
  toSubbrace := J.toSubbrace.comap f
  add_normal' n hn g := by
    change f (g + n + -g) ∈ J; rw [f.map_add, f.map_add, f.map_neg]; exact J.add_conj_mem hn (f g)
  lambda_mem' a x hx := by
    change f (lambdaFun a x) ∈ J; rw [f.map_lambdaFun]; exact J.lambdaFun_mem (f a) hx
  star_right_mem' u hu a := by
    change f (star u a) ∈ J; rw [f.map_star]; exact J.star_mem_right hu (f a)
@[simp, grind =] theorem Ideal.mem_comap (f : SkewLeftBraceHom A B) (J : Ideal B) {a : A} :
    a ∈ J.comap f ↔ f a ∈ J := Iff.rfl
@[simp, grind =] theorem Ideal.comap_bot (f : SkewLeftBraceHom A B) :
    (⊥ : Ideal B).comap f = f.ker := Ideal.ext fun _ ↦ Ideal.mem_bot

/-- Direct image `I.map hf : Ideal B` along a surjective homomorphism `f : A → B`. -/
@[expose] def Ideal.map {f : SkewLeftBraceHom A B} (hf : Function.Surjective f) (I : Ideal A) :
    Ideal B where
  toSubbrace := I.toSubbrace.map f
  add_normal' := by
    rintro _ ⟨n, hn, rfl⟩ g; obtain ⟨a, rfl⟩ := hf g
    exact ⟨a + n + -a, I.add_conj_mem hn a, by rw [f.map_add, f.map_add, f.map_neg]⟩
  lambda_mem' := by
    rintro b _ ⟨x, hx, rfl⟩; obtain ⟨a, rfl⟩ := hf b
    exact ⟨lambdaFun a x, I.lambdaFun_mem a hx, f.map_lambdaFun a x⟩
  star_right_mem' := by
    rintro _ ⟨u, hu, rfl⟩ b; obtain ⟨a, rfl⟩ := hf b
    exact ⟨star u a, I.star_mem_right hu a, f.map_star u a⟩
@[simp, grind =] theorem Ideal.mem_map {f : SkewLeftBraceHom A B} (hf : Function.Surjective f)
    (I : Ideal A) {b : B} : b ∈ I.map hf ↔ ∃ a ∈ I, f a = b := Iff.rfl

/-- Lift a surjective homomorphism with specified kernel to a `SkewLeftBraceEquiv`. -/
@[expose] noncomputable def Ideal.quotientEquivOfKerSurj
    (I : Ideal A) (f : SkewLeftBraceHom A B) (hker : ∀ x : A, f x = 0 ↔ x ∈ I)
    (hsurj : Function.Surjective f) : SkewLeftBraceEquiv (A ⧸ I.toAddSubgroup) B :=
  SkewLeftBraceEquiv.ofBijective (Ideal.Quotient.lift I f fun x hx ↦ (hker x).mpr hx)
    ⟨fun x y hxy ↦ Quotient.inductionOn₂ x y (fun a b hab ↦ Quotient.sound' (by
      rw [QuotientAddGroup.leftRel_apply]
      apply (hker _).mp; change f (-a + b) = 0; rw [f.map_add, f.map_neg, neg_add_eq_zero]
      have hab' : Ideal.Quotient.lift I f (fun x hx ↦ (hker x).mpr hx) (Ideal.Quotient.mk I a) =
          Ideal.Quotient.lift I f (fun x hx ↦ (hker x).mpr hx) (Ideal.Quotient.mk I b) := hab
      rwa [Ideal.Quotient.lift_mk, Ideal.Quotient.lift_mk] at hab')) hxy,
     fun y ↦ by obtain ⟨x, rfl⟩ := hsurj y; exact ⟨Ideal.Quotient.mk I x, rfl⟩⟩
@[grind =] theorem Ideal.quotientEquivOfKerSurj_mk
    (I : Ideal A) (f : SkewLeftBraceHom A B) (hker : ∀ x : A, f x = 0 ↔ x ∈ I)
    (hsurj : Function.Surjective f) (a : A) :
    Ideal.quotientEquivOfKerSurj I f hker hsurj (Ideal.Quotient.mk I a) = f a := rfl

end SkewLeftBrace

/-- **First Isomorphism Theorem (range form)**: `A ⧸ f.ker.toAddSubgroup ≃ f.range`. -/
@[expose] noncomputable def SkewLeftBraceHom.quotientKerEquivRange (f : SkewLeftBraceHom A B) :
    SkewLeftBraceEquiv (A ⧸ f.ker.toAddSubgroup) f.range :=
  SkewLeftBrace.Ideal.quotientEquivOfKerSurj f.ker
    { toFun := fun a ↦ ⟨f a, (SkewLeftBraceHom.mem_range f).mpr ⟨a, rfl⟩⟩
      map_zero' := Subtype.ext f.map_zero, map_add' := fun x y ↦ Subtype.ext (f.map_add x y)
      map_one' := Subtype.ext f.map_one, map_mul' := fun x y ↦ Subtype.ext (f.map_mul x y) }
    (fun _ ↦ ⟨fun h ↦ Subtype.ext_iff.mp h, fun h ↦ Subtype.ext h⟩)
    (fun ⟨_, hb⟩ ↦ by obtain ⟨a, rfl⟩ := (SkewLeftBraceHom.mem_range f).mp hb; exact ⟨a, rfl⟩)
@[grind =] theorem SkewLeftBraceHom.quotientKerEquivRange_mk
    (f : SkewLeftBraceHom A B) (a : A) :
    (f.quotientKerEquivRange (SkewLeftBrace.Ideal.Quotient.mk f.ker a) : B) = f a := rfl

/-- **First Isomorphism Theorem (surjective form)**: `A ⧸ f.ker.toAddSubgroup ≃ B`. -/
@[expose] noncomputable def SkewLeftBraceHom.quotientKerEquivOfSurjective
    (f : SkewLeftBraceHom A B) (hf : Function.Surjective f) :
    SkewLeftBraceEquiv (A ⧸ f.ker.toAddSubgroup) B :=
  SkewLeftBrace.Ideal.quotientEquivOfKerSurj f.ker f (fun _ ↦ Iff.rfl) hf
@[grind =] theorem SkewLeftBraceHom.quotientKerEquivOfSurjective_mk
    (f : SkewLeftBraceHom A B) (hf : Function.Surjective f) (a : A) :
    f.quotientKerEquivOfSurjective hf (SkewLeftBrace.Ideal.Quotient.mk f.ker a) = f a := rfl

namespace SkewLeftBrace

/-- The subbrace `S.supIdeal I` generated by a subbrace $S$ and an ideal $I$ of $A$. -/
@[expose] def Subbrace.supIdeal (S : Subbrace A) (I : Ideal A) : Subbrace A where
  carrier := (S.toAddSubgroup ⊔ I.toAddSubgroup : AddSubgroup A)
  zero_mem' := (S.toAddSubgroup ⊔ I.toAddSubgroup).zero_mem
  add_mem' := (S.toAddSubgroup ⊔ I.toAddSubgroup).add_mem
  neg_mem' := (S.toAddSubgroup ⊔ I.toAddSubgroup).neg_mem
  mul_mem' {x y} hx hy := by
    rw [mul_eq_add_star_add]
    obtain ⟨s, hs, u, hu, rfl⟩ :=
      (AddSubgroup.mem_sup_of_normal_right (s := S.toAddSubgroup) (t := I.toAddSubgroup)).mp hx
    obtain ⟨t, ht, v, hv, rfl⟩ :=
      (AddSubgroup.mem_sup_of_normal_right (s := S.toAddSubgroup) (t := I.toAddSubgroup)).mp hy
    have hexp : star (s + u) (t + v) = star (s * lambdaFun s⁻¹ u) (t + v) := by
      rw [← add_eq_mul_lambdaFun_inv]
    have hstar : star (s + u) (t + v) ∈ S.toAddSubgroup ⊔ I.toAddSubgroup := by
      rw [hexp, mul_star, star_add s t v, sub_eq_add_neg]
      exact (S.toAddSubgroup ⊔ I.toAddSubgroup).add_mem
        ((S.toAddSubgroup ⊔ I.toAddSubgroup).add_mem
          (AddSubgroup.mem_sup_right
            (I.star_mem_left s (I.star_mem_right (I.lambdaFun_mem s⁻¹ hu) (t + v))))
          (AddSubgroup.mem_sup_right (I.star_mem_right (I.lambdaFun_mem s⁻¹ hu) (t + v))))
        ((S.toAddSubgroup ⊔ I.toAddSubgroup).add_mem
          ((S.toAddSubgroup ⊔ I.toAddSubgroup).add_mem
            (AddSubgroup.mem_sup_left (S.add_mem' (S.star_mem hs ht) ht))
            (AddSubgroup.mem_sup_right (I.star_mem_left s hv)))
          (AddSubgroup.mem_sup_left (S.neg_mem' ht)))
    exact (S.toAddSubgroup ⊔ I.toAddSubgroup).add_mem
      ((S.toAddSubgroup ⊔ I.toAddSubgroup).add_mem hx hstar) hy
  inv_mem' {x} hx := by
    obtain ⟨s, hs, u, hu, rfl⟩ :=
      (AddSubgroup.mem_sup_of_normal_right (s := S.toAddSubgroup) (t := I.toAddSubgroup)).mp hx
    have hv' : s * (lambdaFun s⁻¹ u)⁻¹ * s⁻¹ ∈ I :=
      I.mul_conj_mem (I.inv_mem' (I.lambdaFun_mem s⁻¹ hu)) s
    have hmul : (s + u)⁻¹ = s⁻¹ * (s * (lambdaFun s⁻¹ u)⁻¹ * s⁻¹) := by
      rw [add_eq_mul_lambdaFun_inv]; group
    rw [hmul, mul_eq_add_lambdaFun]
    exact (S.toAddSubgroup ⊔ I.toAddSubgroup).add_mem (AddSubgroup.mem_sup_left (S.inv_mem' hs))
      (AddSubgroup.mem_sup_right (I.lambdaFun_mem s⁻¹ hv'))
@[simp, grind =] theorem Subbrace.mem_supIdeal (S : Subbrace A) (I : Ideal A) {a : A} :
    a ∈ S.supIdeal I ↔ a ∈ S.toAddSubgroup ⊔ I.toAddSubgroup := Iff.rfl

/-- Underlying set of `S.supIdeal I` equals `(S : Set A) + (I : Set A)`. -/
theorem Subbrace.coe_supIdeal_add (S : Subbrace A) (I : Ideal A) :
    ((S.supIdeal I : Subbrace A) : Set A) = (S : Set A) + (I : Set A) :=
  AddSubgroup.add_normal S.toAddSubgroup I.toAddSubgroup

/-- Underlying set of `S.supIdeal I` equals `(I : Set A) + (S : Set A)`. -/
theorem Subbrace.coe_supIdeal_add_comm (S : Subbrace A) (I : Ideal A) :
    ((S.supIdeal I : Subbrace A) : Set A) = (I : Set A) + (S : Set A) := by
  rw [S.coe_supIdeal_add I]; ext x; simp only [Set.mem_add, SetLike.mem_coe]
  exact ⟨fun ⟨s, hs, u, hu, h⟩ ↦ ⟨s + u + -s, I.add_conj_mem hu s, s, hs, by simp [← h, add_assoc]⟩,
    fun ⟨u, hu, s, hs, h⟩ ↦ ⟨s, hs, -s + u + s,
      by simpa [add_assoc] using I.add_conj_mem hu (-s), by simp [← h, add_assoc]⟩⟩

/-- Underlying multiplicative subgroup of `S.supIdeal I` equals `S.toSubgroup ⊔ I.toSubgroup`. -/
@[simp, grind =] theorem Subbrace.toSubgroup_supIdeal (S : Subbrace A) (I : Ideal A) :
    (S.supIdeal I).toSubgroup = S.toSubgroup ⊔ I.toSubgroup := by
  refine le_antisymm (fun x hx ↦ ?_) (sup_le
    (fun _ hx ↦ AddSubgroup.mem_sup_left (S := S.toAddSubgroup) hx)
    (fun _ hx ↦ AddSubgroup.mem_sup_right (T := I.toAddSubgroup) hx))
  have hadd : x ∈ (S : Set A) + (I : Set A) :=
    S.coe_supIdeal_add I ▸ (hx : x ∈ (S.supIdeal I : Set A))
  obtain ⟨s, hs, u, hu, rfl⟩ := Set.mem_add.mp hadd
  rw [add_eq_mul_lambdaFun_inv]
  exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hs)
    (Subgroup.mem_sup_right (I.lambdaFun_mem s⁻¹ hu))

/-- Underlying set of `S.supIdeal I` equals `(S : Set A) * (I : Set A)`. -/
theorem Subbrace.coe_supIdeal_mul (S : Subbrace A) (I : Ideal A) :
    ((S.supIdeal I : Subbrace A) : Set A) = (S : Set A) * (I : Set A) := by
  change ((S.supIdeal I).toSubgroup : Set A) = (S.toSubgroup : Set A) * (I.toSubgroup : Set A)
  rw [S.toSubgroup_supIdeal]; exact Subgroup.mul_normal S.toSubgroup I.toSubgroup

/-- Underlying set of `S.supIdeal I` equals `(I : Set A) * (S : Set A)`. -/
theorem Subbrace.coe_supIdeal_mul_comm (S : Subbrace A) (I : Ideal A) :
    ((S.supIdeal I : Subbrace A) : Set A) = (I : Set A) * (S : Set A) := by
  rw [S.coe_supIdeal_mul I]; ext x; simp only [Set.mem_mul, SetLike.mem_coe]
  exact ⟨fun ⟨s, hs, u, hu, h⟩ ↦ ⟨s * u * s⁻¹, I.mul_conj_mem hu s, s, hs, by rw [← h]; group⟩,
    fun ⟨u, hu, s, hs, h⟩ ↦ ⟨s, hs, s⁻¹ * u * s,
      by simpa using I.mul_conj_mem hu s⁻¹, by rw [← h]; group⟩⟩

/-- **Second Isomorphism Theorem (subbrace-ideal form)**:
`S ⧸ (I.comap S.subtype).toAddSubgroup` is isomorphic to
`S.supIdeal I ⧸ (I.comap (S.supIdeal I).subtype).toAddSubgroup`. -/
@[expose] noncomputable def Subbrace.quotientInfEquivSupQuotient (S : Subbrace A) (I : Ideal A) :
    SkewLeftBraceEquiv (S ⧸ (I.comap S.subtype).toAddSubgroup)
      (S.supIdeal I ⧸ (I.comap (S.supIdeal I).subtype).toAddSubgroup) :=
  Ideal.quotientEquivOfKerSurj (I.comap S.subtype)
    ((Ideal.Quotient.mk (I.comap (S.supIdeal I).subtype)).comp
      { toFun := fun s ↦ ⟨s.val, AddSubgroup.mem_sup_left s.property⟩, map_zero' := rfl
        map_add' := fun _ _ ↦ rfl, map_one' := rfl, map_mul' := fun _ _ ↦ rfl })
    (fun _ ↦ Ideal.Quotient.mk_eq_zero_iff _)
    (fun q ↦ Quotient.inductionOn q fun ⟨_, hx⟩ ↦ by
      obtain ⟨s, hs, u, hu, rfl⟩ :=
        (AddSubgroup.mem_sup_of_normal_right (s := S.toAddSubgroup) (t := I.toAddSubgroup)).mp hx
      refine ⟨⟨s, hs⟩, Quotient.sound' ?_⟩; rw [QuotientAddGroup.leftRel_apply]
      change -(⟨s, AddSubgroup.mem_sup_left hs⟩ : S.supIdeal I) + ⟨s + u, hx⟩ ∈
        I.comap (S.supIdeal I).subtype
      rw [Ideal.mem_comap, Subbrace.subtype_apply]; change -s + (s + u) ∈ I
      rwa [neg_add_cancel_left])
@[grind =] theorem Subbrace.quotientInfEquivSupQuotient_mk
    (S : Subbrace A) (I : Ideal A) (s : S) :
    Subbrace.quotientInfEquivSupQuotient S I (Ideal.Quotient.mk (I.comap S.subtype) s) =
      Ideal.Quotient.mk (I.comap
          (S.supIdeal I).subtype) ⟨s.val, AddSubgroup.mem_sup_left s.property⟩ := rfl

/-- **Second Isomorphism Theorem (ideal-ideal form)**:
`I ⧸ (J.comap I.subtype).toAddSubgroup ≃ (I ⊔ J) ⧸ (J.comap (I ⊔ J).subtype).toAddSubgroup`. -/
@[expose] noncomputable def Ideal.quotientInfEquivSupQuotient (I J : Ideal A) :
    SkewLeftBraceEquiv (I ⧸ (J.comap I.subtype).toAddSubgroup)
      ((I ⊔ J : Ideal A) ⧸ (J.comap (I ⊔ J : Ideal A).subtype).toAddSubgroup) :=
  Ideal.quotientEquivOfKerSurj (J.comap I.subtype)
    ((Ideal.Quotient.mk (J.comap (I ⊔ J : Ideal A).subtype)).comp
      { toFun := fun x ↦ ⟨x.val, AddSubgroup.mem_sup_left x.property⟩, map_zero' := rfl
        map_add' := fun _ _ ↦ rfl, map_one' := rfl, map_mul' := fun _ _ ↦ rfl })
    (fun _ ↦ Ideal.Quotient.mk_eq_zero_iff _)
    (fun q ↦ Quotient.inductionOn q fun ⟨_, hx⟩ ↦ by
      obtain ⟨u, hu, v, hv, rfl⟩ :=
        (AddSubgroup.mem_sup_of_normal_right (s := I.toAddSubgroup) (t := J.toAddSubgroup)).mp hx
      refine ⟨⟨u, hu⟩, Quotient.sound' ?_⟩; rw [QuotientAddGroup.leftRel_apply]
      change -(⟨u, AddSubgroup.mem_sup_left hu⟩ : (I ⊔ J : Ideal A)) + ⟨u + v, hx⟩ ∈
        J.comap (I ⊔ J : Ideal A).subtype
      rw [Ideal.mem_comap, Ideal.subtype_apply]; change -u + (u + v) ∈ J
      rwa [neg_add_cancel_left])
@[grind =] theorem Ideal.quotientInfEquivSupQuotient_mk (I J : Ideal A) (x : I) :
    Ideal.quotientInfEquivSupQuotient I J (Ideal.Quotient.mk (J.comap I.subtype) x) =
      Ideal.Quotient.mk (J.comap
          (I ⊔ J : Ideal A).subtype) ⟨x.val, AddSubgroup.mem_sup_left x.property⟩ :=
  rfl

/-- **Third Isomorphism Theorem**: for ideals $J \le I$ of $A$, `(A ⧸ J) ⧸ (I / J) ≃ A ⧸ I`. -/
@[expose] noncomputable def Ideal.quotientQuotientEquivQuotient {I J : Ideal A} (hJI : J ≤ I) :
    SkewLeftBraceEquiv
      ((A ⧸ J.toAddSubgroup) ⧸ (I.map (Ideal.Quotient.mk_surjective J)).toAddSubgroup)
      (A ⧸ I.toAddSubgroup) :=
  Ideal.quotientEquivOfKerSurj (I.map (Ideal.Quotient.mk_surjective J))
    (Ideal.Quotient.lift J (Ideal.Quotient.mk I) fun _ ha ↦
      (Ideal.Quotient.mk_eq_zero_iff I).mpr (hJI ha))
    (fun q ↦ Quotient.inductionOn q fun a ↦ by
      change Ideal.Quotient.lift J (Ideal.Quotient.mk I) _ (Ideal.Quotient.mk J a) = 0 ↔
        Ideal.Quotient.mk J a ∈ I.map (Ideal.Quotient.mk_surjective J)
      rw [Ideal.Quotient.lift_mk, Ideal.Quotient.mk_eq_zero_iff, Ideal.mem_map]
      refine ⟨fun ha ↦ ⟨a, ha, rfl⟩, fun ⟨b, hb, hab⟩ ↦ ?_⟩
      have hdiff : -b + a ∈ J := QuotientAddGroup.leftRel_apply.mp (Quotient.exact' hab)
      exact (show a = b + (-b + a) by simp) ▸ I.add_mem' hb (hJI hdiff))
    (fun q ↦ Quotient.inductionOn q fun a ↦ ⟨Ideal.Quotient.mk J a, rfl⟩)

@[grind =] theorem Ideal.quotientQuotientEquivQuotient_mk
    {I J : Ideal A} (hJI : J ≤ I) (a : A) :
    Ideal.quotientQuotientEquivQuotient hJI
      (Ideal.Quotient.mk (I.map (Ideal.Quotient.mk_surjective J)) (Ideal.Quotient.mk J a)) =
      Ideal.Quotient.mk I a := rfl

/-- **Fourth (Correspondence) Isomorphism Theorem (subbrace form)**:
`Subbrace (A ⧸ J.toAddSubgroup) ≃o Set.Ici J.toSubbrace`. -/
@[expose] def Subbrace.quotientOrderIso (J : Ideal A) :
    Subbrace (A ⧸ J.toAddSubgroup) ≃o Set.Ici J.toSubbrace where
  toFun S := ⟨S.comap (Ideal.Quotient.mk J), fun _ ha ↦
    Subbrace.mem_comap.mpr ((Ideal.Quotient.mk_eq_zero_iff J).mpr ha ▸ S.zero_mem')⟩
  invFun S := S.val.map (Ideal.Quotient.mk J)
  left_inv S := Subbrace.ext fun q ↦ Quotient.inductionOn q fun a ↦ by
    simp only [Subbrace.mem_map, Subbrace.mem_comap, Ideal.Quotient.mk_apply]
    exact ⟨fun ⟨_, hb, hab⟩ ↦ hab ▸ hb, fun ha ↦ ⟨a, ha, rfl⟩⟩
  right_inv S := Subtype.ext <| Subbrace.ext fun a ↦ by
    simp only [Subbrace.mem_comap, Subbrace.mem_map, Ideal.Quotient.mk_apply]
    refine ⟨fun ⟨b, hb, hab⟩ ↦ ?_, fun ha ↦ ⟨a, ha, rfl⟩⟩
    have hdiff : -b + a ∈ J := QuotientAddGroup.leftRel_apply.mp (Quotient.exact' hab)
    exact (show a = b + (-b + a) by simp) ▸ S.val.add_mem' hb (S.property hdiff)
  map_rel_iff' {S₁ S₂} := ⟨fun h q hq ↦ by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective J q; exact h hq, fun h _ ha ↦ h ha⟩

@[simp, grind =] theorem Subbrace.quotientOrderIso_apply (J : Ideal A)
    (S : Subbrace (A ⧸ J.toAddSubgroup)) :
    (Subbrace.quotientOrderIso J S : Subbrace A) = S.comap (Ideal.Quotient.mk J) := rfl
@[simp, grind =] theorem Subbrace.quotientOrderIso_symm_apply (J : Ideal A)
    (S : Set.Ici J.toSubbrace) :
    (Subbrace.quotientOrderIso J).symm S = S.val.map (Ideal.Quotient.mk J) := rfl

/-- Correspondence preserves and reflects left ideals under `comap (Ideal.Quotient.mk J)`. -/
theorem Subbrace.isLeftIdeal_comap_quotientMk_iff (J : Ideal A)
    (S : Subbrace (A ⧸ J.toAddSubgroup)) :
    (S.comap (Ideal.Quotient.mk J)).IsLeftIdeal ↔ S.IsLeftIdeal := by
  refine ⟨fun h q y hy ↦ ?_, fun h a x hx ↦ ?_⟩
  · obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective J q
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective J y
    have hmem : lambdaFun a x ∈ S.comap (Ideal.Quotient.mk J) := h a x hy
    rwa [Subbrace.mem_comap, (Ideal.Quotient.mk J).map_lambdaFun] at hmem
  · rw [Subbrace.mem_comap, (Ideal.Quotient.mk J).map_lambdaFun]
    exact h (Ideal.Quotient.mk J a) (Ideal.Quotient.mk J x) hx

/-- Correspondence preserves and reflects strong left ideals under `comap (Ideal.Quotient.mk J)`.
-/
theorem Subbrace.isStrongLeftIdeal_comap_quotientMk_iff (J : Ideal A)
    (S : Subbrace (A ⧸ J.toAddSubgroup)) :
    (S.comap (Ideal.Quotient.mk J)).IsStrongLeftIdeal ↔ S.IsStrongLeftIdeal := by
  rw [Subbrace.isStrongLeftIdeal_iff, Subbrace.isStrongLeftIdeal_iff,
    Subbrace.isLeftIdeal_comap_quotientMk_iff]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ⟨fun y hy q ↦ ?_⟩, fun h ↦ ⟨fun n hn g ↦ ?_⟩⟩
  · obtain ⟨n, rfl⟩ := Ideal.Quotient.mk_surjective J y
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective J q
    have hmem : g + n + -g ∈ S.comap (Ideal.Quotient.mk J) := h.conj_mem n hy g
    rwa [Subbrace.mem_comap, map_add, map_add, map_neg] at hmem
  · change Ideal.Quotient.mk J (g + n + -g) ∈ S; rw [map_add, map_add, map_neg]
    exact h.conj_mem (Ideal.Quotient.mk J n) hn (Ideal.Quotient.mk J g)

/-- Correspondence preserves and reflects left ideals under `map (Ideal.Quotient.mk J)` for
subbraces containing `J`. -/
theorem Subbrace.isLeftIdeal_map_quotientMk_iff (J : Ideal A) {S : Subbrace A}
    (hJS : J.toSubbrace ≤ S) : (S.map (Ideal.Quotient.mk J)).IsLeftIdeal ↔ S.IsLeftIdeal := by
  have hco : (S.map (Ideal.Quotient.mk J)).comap (Ideal.Quotient.mk J) = S :=
    congrArg Subtype.val ((Subbrace.quotientOrderIso J).right_inv ⟨S, hJS⟩)
  rw [← Subbrace.isLeftIdeal_comap_quotientMk_iff J, hco]

/-- Correspondence preserves and reflects strong left ideals under `map (Ideal.Quotient.mk J)` for
subbraces containing `J`. -/
theorem Subbrace.isStrongLeftIdeal_map_quotientMk_iff (J : Ideal A) {S : Subbrace A}
    (hJS : J.toSubbrace ≤ S) :
    (S.map (Ideal.Quotient.mk J)).IsStrongLeftIdeal ↔ S.IsStrongLeftIdeal := by
  have hco : (S.map (Ideal.Quotient.mk J)).comap (Ideal.Quotient.mk J) = S :=
    congrArg Subtype.val ((Subbrace.quotientOrderIso J).right_inv ⟨S, hJS⟩)
  rw [← Subbrace.isStrongLeftIdeal_comap_quotientMk_iff J, hco]

/-- **Fourth (Correspondence) Isomorphism Theorem**: `Ideal (A ⧸ J.toAddSubgroup) ≃o Set.Ici J`. -/
@[expose] def Ideal.quotientOrderIso (J : Ideal A) : Ideal (A ⧸ J.toAddSubgroup) ≃o Set.Ici J where
  toFun K := ⟨K.comap (Ideal.Quotient.mk J), fun _ ha ↦
    Ideal.mem_comap _ _ |>.mpr ((Ideal.Quotient.mk_eq_zero_iff J).mpr ha ▸ K.zero_mem')⟩
  invFun I := I.val.map (Ideal.Quotient.mk_surjective J)
  left_inv K := Ideal.ext fun q ↦ Quotient.inductionOn q fun a ↦ by
    simp only [Ideal.mem_map, Ideal.mem_comap, Ideal.Quotient.mk_apply]
    exact ⟨fun ⟨_, hb, hab⟩ ↦ hab ▸ hb, fun ha ↦ ⟨a, ha, rfl⟩⟩
  right_inv I := Subtype.ext <| Ideal.ext fun a ↦ by
    simp only [Ideal.mem_comap, Ideal.mem_map, Ideal.Quotient.mk_apply]
    refine ⟨fun ⟨b, hb, hab⟩ ↦ ?_, fun ha ↦ ⟨a, ha, rfl⟩⟩
    have hdiff : -b + a ∈ J := QuotientAddGroup.leftRel_apply.mp (Quotient.exact' hab)
    exact (show a = b + (-b + a) by simp) ▸ I.val.add_mem' hb (I.property hdiff)
  map_rel_iff' {K₁ K₂} := ⟨fun h q hq ↦ by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective J q; exact h hq, fun h _ ha ↦ h ha⟩

@[simp, grind =] theorem Ideal.quotientOrderIso_apply (J : Ideal A)
    (K : Ideal (A ⧸ J.toAddSubgroup)) :
    (Ideal.quotientOrderIso J K : Ideal A) = K.comap (Ideal.Quotient.mk J) := rfl
@[simp, grind =] theorem Ideal.quotientOrderIso_symm_apply (J : Ideal A) (I : Set.Ici J) :
    (Ideal.quotientOrderIso J).symm I = I.val.map (Ideal.Quotient.mk_surjective J) := rfl
end SkewLeftBrace
end IsomorphismTheorems

/-- A subbrace $S$ of $A$ is an ideal if and only if $S = \ker(f)$ for some skew left brace
homomorphism $f : A \to C$. -/
theorem SkewLeftBrace.Subbrace.isIdeal_iff_exists_ker.{u} {A : Type u} [SkewLeftBrace A]
    (S : SkewLeftBrace.Subbrace A) :
    S.IsIdeal ↔ ∃ (C : Type u) (_ : SkewLeftBrace C) (f : SkewLeftBraceHom A C),
      f.ker.toSubbrace = S := by
  refine ⟨fun hS ↦ ⟨A ⧸ (SkewLeftBrace.Ideal.ofSubbrace S hS).toAddSubgroup, inferInstance,
    SkewLeftBrace.Ideal.Quotient.mk (SkewLeftBrace.Ideal.ofSubbrace S hS), ?_⟩, ?_⟩
  · rw [SkewLeftBrace.Ideal.ker_quotientMk, SkewLeftBrace.Ideal.toSubbrace_ofSubbrace]
  · rintro ⟨C, _, f, rfl⟩; exact f.ker.isIdeal_toSubbrace

/-! ### 4. Index, $\pi$-Subbraces, Hall $\pi$-Subbraces, Sylow $p$-Subbraces, and Witnesses -/

namespace SkewLeftBrace
namespace Subbrace
variable {A : Type*} [SkewLeftBrace A]

/-- The **index** `S.index : ℕ` of a subbrace $S$ of $A$, defined as `S.toSubgroup.index`. -/
@[expose] noncomputable def index (S : Subbrace A) : ℕ := S.toSubgroup.index
theorem index_def (S : Subbrace A) : S.index = S.toSubgroup.index := rfl

@[simp, grind =] theorem addIndex_eq_index [Finite A] (S : Subbrace A) :
    S.toAddSubgroup.index = S.index := by
  have h1 := S.toAddSubgroup.card_mul_index; have h2 := S.toSubgroup.card_mul_index
  have hcard : Nat.card S.toAddSubgroup = Nat.card S.toSubgroup := rfl
  rw [hcard, ← h2] at h1; exact mul_left_cancel₀ Nat.card_pos.ne' h1

theorem IsLeftIdeal.addIndex_eq_index {S : Subbrace A} (hS : S.IsLeftIdeal) :
    S.toAddSubgroup.index = S.index :=
  Nat.card_congr (Quotient.congr (Equiv.refl A) fun a b ↦
    (Setoid.ext_iff.mp (Subbrace.leftRel_eq_addLeftRel hS) a b).symm)

/-- A subbrace $S$ of $A$ is a **$\pi$-subbrace** if both $S_\times$ and $(S_+, +)$ are
$\pi$-groups. -/
@[expose] def IsPiSubbrace (π : Set ℕ) (S : Subbrace A) : Prop :=
  IsPiGroup π S.toSubgroup ∧ IsPiGroup π (Multiplicative S.toAddSubgroup)
theorem isPiSubbrace_def (π : Set ℕ) (S : Subbrace A) : S.IsPiSubbrace π =
    (IsPiGroup π S.toSubgroup ∧ IsPiGroup π (Multiplicative S.toAddSubgroup)) := rfl
@[grind =] theorem isPiSubbrace_iff (π : Set ℕ) (S : Subbrace A) : S.IsPiSubbrace π ↔
    IsPiGroup π S.toSubgroup ∧ IsPiGroup π (Multiplicative S.toAddSubgroup) := Iff.rfl

theorem isPiSubbrace_iff_of_finite [Finite A] (π : Set ℕ) (S : Subbrace A) :
    S.IsPiSubbrace π ↔ ∀ p : ℕ, p.Prime → p ∣ Nat.card S → p ∈ π := by
  rw [isPiSubbrace_iff, isPiGroup_iff_prime_dvd_card, isPiGroup_iff_prime_dvd_card]
  have h1 : Nat.card S.toSubgroup = Nat.card S := rfl
  rw [h1, Nat.card_congr Multiplicative.ofAdd.symm]; exact and_self_iff

/-- A subbrace $S$ of $A$ is a **Hall $\pi$-subbrace** if it is a $\pi$-subbrace of finite
index (`S.index ≠ 0`) and no prime in $\pi$ divides `S.index`. -/
@[expose] def IsHallPiSubbrace (π : Set ℕ) (S : Subbrace A) : Prop :=
  S.IsPiSubbrace π ∧ S.index ≠ 0 ∧ ∀ p : ℕ, p.Prime → p ∈ π → ¬ p ∣ S.index
theorem isHallPiSubbrace_def (π : Set ℕ) (S : Subbrace A) : S.IsHallPiSubbrace π =
    (S.IsPiSubbrace π ∧ S.index ≠ 0 ∧ ∀ p : ℕ, p.Prime → p ∈ π → ¬ p ∣ S.index) := rfl
@[grind =] theorem isHallPiSubbrace_iff (π : Set ℕ) (S : Subbrace A) : S.IsHallPiSubbrace π ↔
    S.IsPiSubbrace π ∧ S.index ≠ 0 ∧ ∀ p : ℕ, p.Prime → p ∈ π → ¬ p ∣ S.index := Iff.rfl

/-- Characterization of Hall $\pi$-subbraces via `S.toSubgroup.IsHallPiSubgroup` on finite braces.
-/
theorem isHallPiSubbrace_iff_subgroup_of_finite [Finite A] (π : Set ℕ) (S : Subbrace A) :
    S.IsHallPiSubbrace π ↔ S.toSubgroup.IsHallPiSubgroup π := by
  rw [isHallPiSubbrace_iff, Subgroup.isHallPiSubgroup_iff_of_finite, isPiSubbrace_iff_of_finite,
    isPiGroup_iff_prime_dvd_card]
  have hcard : Nat.card S.toSubgroup = Nat.card S := rfl
  rw [hcard, index_def]
  exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, S.toSubgroup.index_ne_zero_of_finite, h2⟩⟩

/-- Characterization of Hall $\pi$-subbraces via `S.toAddSubgroup.toSubgroup.IsHallPiSubgroup`. -/
theorem isHallPiSubbrace_iff_addSubgroup_of_finite [Finite A] (π : Set ℕ) (S : Subbrace A) :
    S.IsHallPiSubbrace π ↔ S.toAddSubgroup.toSubgroup.IsHallPiSubgroup π := by
  rw [isHallPiSubbrace_iff_subgroup_of_finite, Subgroup.isHallPiSubgroup_iff_of_finite,
    Subgroup.isHallPiSubgroup_iff_of_finite, isPiGroup_iff_prime_dvd_card,
    isPiGroup_iff_prime_dvd_card]
  have hcard : Nat.card S.toAddSubgroup.toSubgroup = Nat.card S.toSubgroup :=
    Nat.card_congr Multiplicative.ofAdd.symm
  have hind : S.toAddSubgroup.toSubgroup.index = S.toSubgroup.index := by
    rw [AddSubgroup.index_toSubgroup, addIndex_eq_index, index_def]
  rw [hcard, hind]

/-- A subbrace $S$ of $A$ is a **Sylow $p$-subbrace** if it is a Hall $\{p\}$-subbrace. -/
@[expose] def IsSylowSubbrace (p : ℕ) (S : Subbrace A) : Prop := S.IsHallPiSubbrace {p}
theorem isSylowSubbrace_def (p : ℕ) (S : Subbrace A) :
    S.IsSylowSubbrace p = S.IsHallPiSubbrace {p} := rfl
@[simp, grind =] theorem isSylowSubbrace_iff (p : ℕ) (S : Subbrace A) :
    S.IsSylowSubbrace p ↔ S.IsHallPiSubbrace {p} := Iff.rfl
end Subbrace

namespace Ideal
variable {A : Type*} [SkewLeftBrace A]

/-- An ideal $I$ of $A$ is a **$\pi$-ideal** if `I.toSubbrace` is a $\pi$-subbrace. -/
@[expose] def IsPiIdeal (π : Set ℕ) (I : Ideal A) : Prop := I.toSubbrace.IsPiSubbrace π
theorem isPiIdeal_def (π : Set ℕ) (I : Ideal A) :
    I.IsPiIdeal π = I.toSubbrace.IsPiSubbrace π := rfl
@[simp, grind =] theorem isPiIdeal_iff (π : Set ℕ) (I : Ideal A) :
    I.IsPiIdeal π ↔ I.toSubbrace.IsPiSubbrace π := Iff.rfl

/-- An ideal $I$ of $A$ is a **Hall $\pi$-ideal** if `I.toSubbrace` is a Hall $\pi$-subbrace. -/
@[expose] def IsHallPiIdeal (π : Set ℕ) (I : Ideal A) : Prop := I.toSubbrace.IsHallPiSubbrace π
theorem isHallPiIdeal_def (π : Set ℕ) (I : Ideal A) :
    I.IsHallPiIdeal π = I.toSubbrace.IsHallPiSubbrace π := rfl
@[simp, grind =] theorem isHallPiIdeal_iff (π : Set ℕ) (I : Ideal A) :
    I.IsHallPiIdeal π ↔ I.toSubbrace.IsHallPiSubbrace π := Iff.rfl
end Ideal

section Witnesses
/-- **Separation witness (subbrace vs. left ideal)**: in `ZMod4LeftBrace × ZMod4LeftBrace`, the
diagonal $\Delta = \{(x, x) \mid x \in \mathbb{Z}/4\mathbb{Z}\}$ is a proper nontrivial subbrace
that is not a left ideal. -/
theorem exists_nontrivial_subbrace_not_leftIdeal :
    ∃ (A : Type) (_ : SkewLeftBrace A) (S : Subbrace A),
      Nontrivial A ∧ S ≠ ⊥ ∧ S ≠ ⊤ ∧ ¬ S.IsLeftIdeal := by
  let diag : SkewLeftBraceHom ZMod4LeftBrace (ZMod4LeftBrace × ZMod4LeftBrace) :=
    (SkewLeftBraceHom.id ZMod4LeftBrace).prod (SkewLeftBraceHom.id ZMod4LeftBrace)
  refine ⟨ZMod4LeftBrace × ZMod4LeftBrace, inferInstance, diag.range, inferInstance, ?_, ?_, ?_⟩
  · intro h
    have hmem : (ZMod4LeftBrace.mk 1, ZMod4LeftBrace.mk 1) ∈ diag.range :=
      (SkewLeftBraceHom.mem_range diag).mpr ⟨ZMod4LeftBrace.mk 1, rfl⟩
    rw [h, Subbrace.mem_bot] at hmem
    have hval : (1 : ZMod 4) = 0 := congrArg (fun p ↦ p.1.val) hmem
    revert hval; decide
  · intro h
    have hmem : (ZMod4LeftBrace.mk 1, ZMod4LeftBrace.mk 0) ∈ diag.range :=
      h ▸ Subbrace.mem_top _
    obtain ⟨a, ha⟩ := (SkewLeftBraceHom.mem_range diag).mp hmem
    have hval : (1 : ZMod 4) = 0 :=
      congrArg ZMod4LeftBrace.val ((congrArg Prod.fst ha).symm.trans (congrArg Prod.snd ha))
    revert hval; decide
  · intro hleft
    have hlam := hleft (ZMod4LeftBrace.mk 1, ZMod4LeftBrace.mk 0) _
      ((SkewLeftBraceHom.mem_range diag).mpr ⟨ZMod4LeftBrace.mk 1, rfl⟩)
    obtain ⟨a, ha⟩ := (SkewLeftBraceHom.mem_range diag).mp hlam
    have h1 : a = lambdaFun (ZMod4LeftBrace.mk 1) (ZMod4LeftBrace.mk 1) := congrArg Prod.fst ha
    have h2 : a = lambdaFun (ZMod4LeftBrace.mk 0) (ZMod4LeftBrace.mk 1) := congrArg Prod.snd ha
    rw [show (ZMod4LeftBrace.mk 0 : ZMod4LeftBrace) = 0 from rfl, lambdaFun_zero] at h2
    exact ZMod4LeftBrace.lambda_mk1_mk1_ne (h1.symm.trans h2)

private lemma isSylow2_of_card2_cardA6 {A : Type*} [SkewLeftBrace A] [Finite A]
    (S : Subbrace A) {x : A} (hx0 : x ≠ 0) (hmem : ∀ y : A, y ∈ S ↔ y = 0 ∨ y = x)
    (hA : Nat.card A = 6) : S.IsSylowSubbrace 2 := by
  classical
  have hcardS : Nat.card S = 2 := by
    let e : S ≃ Bool := ⟨fun y ↦ if y.val = 0 then false else true,
      fun b ↦ if b then ⟨x, (hmem x).mpr (Or.inr rfl)⟩ else ⟨0, (hmem 0).mpr (Or.inl rfl)⟩,
      fun ⟨y, hy⟩ ↦ by rcases (hmem y).mp hy with rfl | rfl <;> simp [hx0],
      fun b ↦ by cases b <;> simp [hx0]⟩
    rw [Nat.card_congr e, @Nat.card_eq_fintype_card Bool, Fintype.card_bool]
  have hind : S.index = 3 := by
    have hmul := S.toSubgroup.card_mul_index
    have hcard' : Nat.card S.toSubgroup = 2 := hcardS
    rw [hcard', hA] at hmul; change S.toSubgroup.index = 3; omega
  rw [Subbrace.isSylowSubbrace_iff, Subbrace.isHallPiSubbrace_iff,
    Subbrace.isPiSubbrace_iff_of_finite, hcardS, hind]
  refine ⟨fun p hp hdvd ↦ Set.mem_singleton_iff.mpr
    ((Nat.dvd_prime Nat.prime_two).mp hdvd |>.resolve_left hp.ne_one), by decide,
    fun p _ hp hdvd ↦ ?_⟩
  rw [Set.mem_singleton_iff.mp hp] at hdvd; revert hdvd; decide

private def ZMod6LeftBrace : Type := ZMod 6
private def z6mk (x : ZMod 6) : ZMod6LeftBrace := x
private def z6val (x : ZMod6LeftBrace) : ZMod 6 := x
private lemma z6ext {a b : ZMod6LeftBrace} (h : z6val a = z6val b) : a = b := h
private instance : DecidableEq ZMod6LeftBrace := inferInstanceAs (DecidableEq (ZMod 6))
private instance : Fintype ZMod6LeftBrace := inferInstanceAs (Fintype (ZMod 6))
private instance : Finite ZMod6LeftBrace := inferInstanceAs (Finite (ZMod 6))
private instance : Nontrivial ZMod6LeftBrace := ⟨⟨z6mk 0, z6mk 1, by decide⟩⟩
private instance : AddCommGroup ZMod6LeftBrace := inferInstanceAs (AddCommGroup (ZMod 6))
private lemma zmod6_mod2_add (x y : ZMod 6) : (x + y).val % 2 = (x.val + y.val) % 2 := by
  revert x y; decide
private lemma zmod6_mod2_sub (x y : ZMod 6) : (x - y).val % 2 = (x.val + y.val) % 2 := by
  revert x y; decide
private lemma zmod6_mod2_neg (x : ZMod 6) : (-x).val % 2 = x.val % 2 := by revert x; decide

private instance : Group ZMod6LeftBrace where
  one := z6mk 0
  mul a b := z6mk (if (z6val a).val % 2 = 0 then z6val a + z6val b else z6val a - z6val b)
  inv a := z6mk (if (z6val a).val % 2 = 0 then -z6val a else z6val a)
  mul_assoc a b c := z6ext (by
    change (if (if (z6val a).val % 2 = 0 then z6val a + z6val b else z6val a - z6val b).val % 2
        = 0 then (if (z6val a).val % 2 = 0 then z6val a + z6val b else z6val a - z6val b) +
          z6val c
        else (if (z6val a).val % 2 = 0 then z6val a + z6val b else z6val a - z6val b) - z6val c) =
      if (z6val a).val % 2 = 0 then
        z6val a + (if (z6val b).val % 2 = 0 then z6val b + z6val c else z6val b - z6val c)
      else z6val a - (if (z6val b).val % 2 = 0 then z6val b + z6val c else z6val b - z6val c)
    by_cases ha : (z6val a).val % 2 = 0 <;> by_cases hb : (z6val b).val % 2 = 0 <;>
      simp only [ha, hb, zmod6_mod2_add, zmod6_mod2_sub, ↓reduceIte]
    · simp [Nat.add_mod, ha, hb, add_assoc]
    · simp [show ((z6val a).val + (z6val b).val) % 2 ≠ 0 by omega, add_sub_assoc]
    · simp [show ((z6val a).val + (z6val b).val) % 2 ≠ 0 by omega, sub_add_eq_sub_sub]
    · simp [show ((z6val a).val + (z6val b).val) % 2 = 0 by omega]; ring)
  one_mul a := z6ext (by
    change (if (0 : ZMod 6).val % 2 = 0 then 0 + z6val a else 0 - z6val a) = z6val a; simp)
  mul_one a := z6ext (by
    change (if (z6val a).val % 2 = 0 then z6val a + 0 else z6val a - 0) = z6val a
    split_ifs <;> simp)
  inv_mul_cancel a := z6ext (by
    change (if (if (z6val a).val % 2 = 0 then -z6val a else z6val a).val % 2 = 0 then
        (if (z6val a).val % 2 = 0 then -z6val a else z6val a) + z6val a else
        (if (z6val a).val % 2 = 0 then -z6val a else z6val a) - z6val a) = 0
    by_cases ha : (z6val a).val % 2 = 0 <;> simp [ha, zmod6_mod2_neg])

private instance : SkewLeftBrace ZMod6LeftBrace where
  mul_add a b c := z6ext (by
    change (if (z6val a).val % 2 = 0 then z6val a + (z6val b + z6val c)
        else z6val a - (z6val b + z6val c)) =
      (if (z6val a).val % 2 = 0 then z6val a + z6val b else z6val a - z6val b) - z6val a +
        (if (z6val a).val % 2 = 0 then z6val a + z6val c else z6val a - z6val c)
    by_cases ha : (z6val a).val % 2 = 0 <;> simp [ha] <;> ring)

private def zmod6Order2Subbrace : Subbrace ZMod6LeftBrace where
  carrier := {0, z6mk 3}
  zero_mem' := Set.mem_insert _ _
  add_mem' := by rintro a b (rfl | rfl) (rfl | rfl) <;> [left; right; right; left] <;> decide
  neg_mem' := by rintro a (rfl | rfl) <;> [left; right] <;> decide
  mul_mem' := by rintro a b (rfl | rfl) (rfl | rfl) <;> [left; right; right; left] <;> decide
  inv_mem' := by rintro a (rfl | rfl) <;> [left; right] <;> decide

/-- **Positive & negative separation witness**: in the skew left brace on $\mathbb{Z}/6\mathbb{Z}$
with $a \cdot b = a + (-1)^a b \pmod 6$, the subgroup $L = \{0, 3\}$ is a strong left ideal and a
Sylow $2$-subbrace that is not an ideal. -/
theorem exists_nontrivial_strongLeftIdeal_not_ideal :
    ∃ (A : Type) (_ : SkewLeftBrace A) (S : Subbrace A),
      Nontrivial A ∧ S.IsStrongLeftIdeal ∧ S.IsSylowSubbrace 2 ∧ ¬ S.IsIdeal := by
  refine ⟨ZMod6LeftBrace, inferInstance, zmod6Order2Subbrace, inferInstance, ?_, ?_, ?_⟩
  · refine ⟨fun a x hx ↦ ?_, ⟨fun n hn g ↦ ?_⟩⟩
    · rcases hx with rfl | rfl
      · rw [lambdaFun_zero_right]; exact zmod6Order2Subbrace.zero_mem'
      · right; apply z6ext
        change -z6val a + (if (z6val a).val % 2 = 0 then z6val a + 3 else z6val a - 3) = 3
        by_cases ha : (z6val a).val % 2 = 0
        · simp [ha, neg_add_cancel_left]
        · simp only [ha, ↓reduceIte]; rw [sub_eq_add_neg, ← add_assoc, neg_add_cancel, zero_add]
          decide
    · rw [add_comm g n, add_assoc, add_neg_cancel, add_zero]; exact hn
  · exact isSylow2_of_card2_cardA6 zmod6Order2Subbrace (by decide) (fun _ ↦ Iff.rfl)
      (by change Nat.card (ZMod 6) = 6; exact Nat.card_zmod 6)
  · intro hid
    have hmem : star (z6mk 3) (z6mk 1) ∈ zmod6Order2Subbrace :=
      ((Subbrace.isIdeal_iff_star_mem zmod6Order2Subbrace).mp hid).2 (z6mk 3) (Or.inr rfl) (z6mk 1)
    rcases hmem with h0 | h3 <;> [exact absurd h0 (by decide); exact absurd h3 (by decide)]

private abbrev Sym3SkewBrace := TrivialSkewLeftBrace (Additive (Equiv.Perm (Fin 3)))
private def sym3Swap01 : Sym3SkewBrace :=
  TrivialSkewLeftBrace.ofAdd (Additive.ofMul (Equiv.swap 0 1))
private def sym3Cycle012 : Sym3SkewBrace :=
  TrivialSkewLeftBrace.ofAdd (Additive.ofMul (Equiv.swap 0 1 * Equiv.swap 1 2))

private def sym3Order2Subbrace : Subbrace Sym3SkewBrace where
  carrier := {0, sym3Swap01}
  zero_mem' := Set.mem_insert 0 _
  add_mem' := by
    rintro a b (rfl | rfl) (rfl | rfl) <;> [simp; simp; simp; (left; ext; simp [sym3Swap01])]
  neg_mem' := by rintro a (rfl | rfl) <;> [simp; (right; ext; simp [sym3Swap01])]
  mul_mem' := by
    rintro a b (rfl | rfl) (rfl | rfl) <;> [simp; simp; simp; (left; ext; simp [sym3Swap01])]
  inv_mem' := by rintro a (rfl | rfl) <;> [simp [← one_eq_zero]; (right; ext; simp [sym3Swap01])]

private theorem sym3_conj_ne_id :
    ((Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) * Equiv.swap 0 1 *
      (Equiv.swap 0 1 * Equiv.swap 1 2)⁻¹ : Equiv.Perm (Fin 3)) 1 ≠
      (1 : Equiv.Perm (Fin 3)) 1 := by decide
private theorem sym3_conj_ne_swap01 :
    ((Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) * Equiv.swap 0 1 *
      (Equiv.swap 0 1 * Equiv.swap 1 2)⁻¹ : Equiv.Perm (Fin 3)) 0 ≠
      (Equiv.swap (0 : Fin 3) 1) 0 := by decide
private theorem sym3_card_eq_six : Nat.card Sym3SkewBrace = 6 := by
  rw [Nat.card_congr (TrivialSkewLeftBrace.equiv _),
    Nat.card_congr (Additive.toMul (α := Equiv.Perm (Fin 3))), Nat.card_perm,
    Nat.card_eq_fintype_card, Fintype.card_fin]; decide
private theorem sym3_conj_not_mem (hnorm : sym3Order2Subbrace.toAddSubgroup.Normal) : False := by
  have hconj := hnorm.conj_mem sym3Swap01 (Or.inr rfl) sym3Cycle012
  have hval : Additive.toMul (sym3Cycle012 + sym3Swap01 + -sym3Cycle012).toAdd =
      (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) * Equiv.swap 0 1 *
        (Equiv.swap 0 1 * Equiv.swap 1 2)⁻¹ := rfl
  rcases hconj with h0 | h1
  · exact sym3_conj_ne_id (hval ▸ congrArg (fun σ : Equiv.Perm (Fin 3) ↦ σ 1)
      (Additive.ofMul.injective (congrArg TrivialSkewLeftBrace.toAdd h0)))
  · exact sym3_conj_ne_swap01 (hval ▸ congrArg (fun σ : Equiv.Perm (Fin 3) ↦ σ 0)
      (Additive.ofMul.injective (congrArg TrivialSkewLeftBrace.toAdd h1)))

/-- **Positive & negative separation witness**: in the nontrivial non-abelian trivial skew left
brace on $S_3$, the order-$2$ subgroup generated by $(0\,1)$ is a left ideal and a Sylow
$2$-subbrace, yet is neither a strong left ideal nor an ideal. -/
theorem exists_nontrivial_leftIdeal_not_strongLeftIdeal :
    ∃ (A : Type) (_ : SkewLeftBrace A) (S : Subbrace A),
      Nontrivial A ∧ S.IsLeftIdeal ∧ S.IsSylowSubbrace 2 ∧
        ¬ S.IsStrongLeftIdeal ∧ ¬ S.IsIdeal := by
  refine ⟨Sym3SkewBrace, inferInstance, sym3Order2Subbrace, inferInstance, ?_, ?_, ?_, ?_⟩
  · intro a x hx
    have hlam : lambdaFun a x = x := by
      rw [lambdaFun_apply, TrivialSkewLeftBrace.isTrivial a x, neg_add_cancel_left]
    rwa [hlam]
  · have hne : sym3Swap01 ≠ (0 : Sym3SkewBrace) := fun h ↦ by
      have h0 : (Equiv.swap (0 : Fin 3) 1) 0 = (1 : Equiv.Perm (Fin 3)) 0 :=
        congrArg (fun σ : Equiv.Perm (Fin 3) ↦ σ 0)
          (Additive.ofMul.injective (congrArg TrivialSkewLeftBrace.toAdd h))
      revert h0; decide
    exact isSylow2_of_card2_cardA6 sym3Order2Subbrace hne (fun _ ↦ Iff.rfl) sym3_card_eq_six
  · rintro ⟨_, hnorm⟩; exact sym3_conj_not_mem hnorm
  · rintro ⟨hstrong, _⟩; exact sym3_conj_not_mem hstrong.addNormal

private def sym3SignHom :
    SkewLeftBraceHom Sym3SkewBrace (TrivialSkewLeftBrace (Additive ℤˣ)) where
  toFun x := TrivialSkewLeftBrace.ofAdd (Additive.ofMul (Equiv.Perm.sign (Additive.toMul x.toAdd)))
  map_zero' := by
    apply TrivialSkewLeftBrace.ext; apply Additive.toMul.injective
    exact Equiv.Perm.sign.map_one (M := Equiv.Perm (Fin 3))
  map_add' x y := by
    apply TrivialSkewLeftBrace.ext; apply Additive.toMul.injective
    exact Equiv.Perm.sign.map_mul (Additive.toMul x.toAdd) (Additive.toMul y.toAdd)
  map_one' := by
    apply TrivialSkewLeftBrace.ext; apply Additive.toMul.injective
    change Equiv.Perm.sign (Additive.toMul (TrivialSkewLeftBrace.toAdd (1 : Sym3SkewBrace))) =
      Additive.toMul (TrivialSkewLeftBrace.toAdd (1 : TrivialSkewLeftBrace (Additive ℤˣ)))
    rw [TrivialSkewLeftBrace.toAdd_one, TrivialSkewLeftBrace.toAdd_one]
    exact Equiv.Perm.sign.map_one (M := Equiv.Perm (Fin 3))
  map_mul' x y := by
    apply TrivialSkewLeftBrace.ext; apply Additive.toMul.injective
    exact Equiv.Perm.sign.map_mul (Additive.toMul x.toAdd) (Additive.toMul y.toAdd)

/-- **Positive ideal & Hall $\pi$-ideal witness**: in the trivial skew left brace on $S_3$, the
kernel of the sign homomorphism (corresponding to $A_3$ of order $3$ and index $2$) is a proper
nontrivial ideal and a Hall $\{2\}^c$-ideal. -/
theorem exists_nontrivial_ideal_hallPiIdeal :
    ∃ (A : Type) (_ : SkewLeftBrace A) (I : Ideal A),
      Nontrivial A ∧ I ≠ ⊥ ∧ I ≠ ⊤ ∧ I.IsHallPiIdeal ({2}ᶜ : Set ℕ) := by
  refine ⟨Sym3SkewBrace, inferInstance, sym3SignHom.ker, inferInstance, ?_, ?_, ?_⟩
  · intro h
    have hmem : sym3Cycle012 ∈ sym3SignHom.ker := SkewLeftBraceHom.mem_ker _ |>.mpr <| by
      apply TrivialSkewLeftBrace.ext; apply Additive.toMul.injective
      change Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) = 1; decide
    rw [h, Ideal.mem_bot] at hmem
    have hval : (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 3)) 0 =
        (1 : Equiv.Perm (Fin 3)) 0 :=
      congrArg (fun σ : Equiv.Perm (Fin 3) ↦ σ 0)
        (Additive.ofMul.injective (congrArg TrivialSkewLeftBrace.toAdd hmem))
    revert hval; decide
  · intro h
    have hmem : sym3Swap01 ∈ sym3SignHom.ker := h ▸ Ideal.mem_top sym3Swap01
    have hval : Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1) = 1 :=
      Additive.ofMul.injective (congrArg TrivialSkewLeftBrace.toAdd hmem)
    revert hval; decide
  · have hsurj : Function.Surjective sym3SignHom := by
      rintro ⟨y⟩; rcases Int.units_eq_one_or (Additive.toMul y) with h1 | h1
      · refine ⟨0, ?_⟩; apply TrivialSkewLeftBrace.ext; apply Additive.toMul.injective
        rw [h1]; exact Equiv.Perm.sign.map_one (M := Equiv.Perm (Fin 3))
      · refine ⟨sym3Swap01, ?_⟩; apply TrivialSkewLeftBrace.ext; apply Additive.toMul.injective
        rw [h1]; change Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1) = -1; decide
    have hind : sym3SignHom.ker.toSubbrace.index = 2 := by
      rw [Subbrace.index_def]; change sym3SignHom.ker.toSubgroup.index = 2
      rw [← Ideal.natCard_quotient]
      have hcard := Nat.card_congr (sym3SignHom.quotientKerEquivOfSurjective hsurj).toEquiv
      have hcardU : Nat.card ℤˣ = 2 := by
        let e : ℤˣ ≃ Bool := ⟨fun u ↦ u == (1 : ℤˣ), fun b ↦ if b then 1 else -1,
          fun u ↦ by rcases Int.units_eq_one_or u with rfl | rfl <;> decide,
          fun b ↦ by cases b <;> decide⟩
        rw [Nat.card_congr e, @Nat.card_eq_fintype_card Bool, Fintype.card_bool]
      rw [hcard, Nat.card_congr (TrivialSkewLeftBrace.equiv _),
        Nat.card_congr (Additive.toMul (α := ℤˣ)), hcardU]
    have hcardI : Nat.card sym3SignHom.ker.toSubbrace = 3 := by
      have hmul := sym3SignHom.ker.toSubbrace.toSubgroup.card_mul_index
      have hind' : sym3SignHom.ker.toSubbrace.toSubgroup.index = 2 := hind
      have hcard' : Nat.card sym3SignHom.ker.toSubbrace.toSubgroup =
          Nat.card sym3SignHom.ker.toSubbrace := rfl
      rw [hcard', hind', sym3_card_eq_six] at hmul; omega
    rw [Ideal.isHallPiIdeal_iff, Subbrace.isHallPiSubbrace_iff,
      Subbrace.isPiSubbrace_iff_of_finite, hcardI, hind]
    refine ⟨fun p _ hdvd ↦ ?_, by decide, fun p hp hp2 hdvd ↦ ?_⟩
    · rw [Set.mem_compl_iff, Set.mem_singleton_iff]
      intro hpeq; rw [hpeq] at hdvd; revert hdvd; decide
    · rw [Set.mem_compl_iff, Set.mem_singleton_iff] at hp2
      exact hp2 ((Nat.dvd_prime Nat.prime_two).mp hdvd |>.resolve_left hp.ne_one)
end Witnesses
end SkewLeftBrace
end PaperLib
